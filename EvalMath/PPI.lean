import EvalMath.RoganGladen

/-!
# Prediction-Powered Inference (PPI and PPI++)

Exact rational formalization of Prediction-Powered Inference (Angelopoulos et al.,
2023) and tuned PPI++ for estimating an LLM system's mean score from `n`
human-labeled examples plus `N` unlabeled LLM-judge predictions:

`θ̂_PPI(λ) = λ * mean(f_unlabeled) + mean(Y_labeled - λ * f_labeled)`

Key results proved here:
1. Unbiased for *any* judge and *any* weight `λ` when there is no distribution
   shift, even when a binary judge is pure random guessing (`TPR = TNR = 1/2`)
   where Rogan-Gladen divides by zero.
2. Exact residual bias under distribution shift, and the exact invariance
   condition (`μ_f_prod - μ_Y_prod = μ_f_lab - μ_Y_lab`) for standard PPI.
3. Exact complete-the-square variance decomposition proving `λ* = cov / ((1 + n/N) * varF)`
   uniquely minimizes variance and is never worse than using human labels alone.
4. Exact criterion for when untuned PPI (`λ = 1`) is *worse* than ignoring the
   LLM judge completely (`2 * cov < (1 + n/N) * varF`), with concrete witnesses.
-/

namespace EvalMath

/-- Expected value of the tuned PPI estimator `λ * μ_f_unlab + (μ_Y_lab - λ * μ_f_lab)`. -/
def ppiMean (μYLab μFLab μFUnlab lam : Rat) : Rat :=
  lam * μFUnlab + (μYLab - lam * μFLab)

/-- Variance of the classical human-only sample mean on `n` labeled examples. -/
def classicalVar (varY n : Rat) : Rat :=
  varY / n

/-- Variance of the tuned PPI estimator on `n` labeled and `N` unlabeled examples. -/
def ppiVar (varY varF cov n N lam : Rat) : Rat :=
  (varY - 2 * lam * cov + lam * lam * (1 + n / N) * varF) / n

/-- PPI++ variance-minimizing tuning parameter `λ* = cov / ((1 + n/N) * varF)`. -/
def optimalLambda (varF cov n N : Rat) : Rat :=
  cov / ((1 + n / N) * varF)

/-- Setting `λ = 0` recovers the classical human-only estimator and its variance. -/
theorem ppi_zero_eq_classical (μYLab μFLab μFUnlab varY varF cov n N : Rat) :
    ppiMean μYLab μFLab μFUnlab 0 = μYLab ∧
    ppiVar varY varF cov n N 0 = classicalVar varY n := by
  unfold ppiMean ppiVar classicalVar
  constructor <;> grind

/--
When labeled and unlabeled data come from the same distribution (`μFUnlab = μFLab`),
PPI is unbiased for *any* judge and *any* tuning weight `λ`.
-/
theorem ppi_unbiased_for_any_judge (μY μF lam : Rat) :
    ppiMean μY μF μF lam = μY := by
  unfold ppiMean
  grind

/--
Unlike Rogan-Gladen (whose denominator `TPR + TNR - 1` vanishes at `TPR = TNR = 1/2`),
PPI remains unbiased even for a coin-flip judge.
-/
theorem ppi_unbiased_when_roganGladen_singular (θ lam : Rat) :
    (1 / 2 : Rat) + (1 / 2 : Rat) - 1 = 0 ∧
    ppiMean θ (observedRate θ (1 / 2) (1 / 2)) (observedRate θ (1 / 2) (1 / 2)) lam = θ := by
  unfold ppiMean observedRate
  constructor <;> grind

/-- Exact residual bias of PPI under distribution shift between labeled and production data. -/
theorem ppi_shift_bias_exact (μYLab μFLab μYProd μFProd lam : Rat) :
    ppiMean μYLab μFLab μFProd lam - μYProd =
      (μYLab - μYProd) + lam * (μFProd - μFLab) := by
  unfold ppiMean
  grind

/--
Standard PPI (`λ = 1`) stays unbiased under distribution shift if and only if
the judge's average bias (`E[f - Y]`) does not change between labeled and production data.
-/
theorem standard_ppi_shift_invariant_iff (μYLab μFLab μYProd μFProd : Rat) :
    ppiMean μYLab μFLab μFProd 1 = μYProd ↔
      μFProd - μYProd = μFLab - μYLab := by
  unfold ppiMean
  grind

/-- Closed-form variance of PPI++ at the optimal weight `λ*`. -/
theorem ppi_optimal_var_closed_form (varY varF cov n N : Rat)
    (hvarF : 0 < varF) (hn : 0 < n) (hN : 0 < N) :
    ppiVar varY varF cov n N (optimalLambda varF cov n N) =
      (varY - (cov * cov) / ((1 + n / N) * varF)) / n := by
  unfold ppiVar optimalLambda
  have hr : 0 < 1 + n / N := by
    have := div_pos hn hN
    grind
  have hden : 0 < (1 + n / N) * varF := Rat.mul_pos hr hvarF
  grind

/-- Complete-the-square decomposition of `ppiVar` around `λ*`. -/
theorem ppi_variance_completed_square (varY varF cov n N lam : Rat)
    (hvarF : 0 < varF) (hn : 0 < n) (hN : 0 < N) :
    ppiVar varY varF cov n N lam =
      ppiVar varY varF cov n N (optimalLambda varF cov n N) +
        ((1 + n / N) * varF / n) *
          (lam - optimalLambda varF cov n N) *
          (lam - optimalLambda varF cov n N) := by
  rw [ppi_optimal_var_closed_form varY varF cov n N hvarF hn hN]
  unfold ppiVar optimalLambda
  have hr : 0 < 1 + n / N := by
    have := div_pos hn hN
    grind
  have hden : 0 < (1 + n / N) * varF := Rat.mul_pos hr hvarF
  grind

/-- `λ*` minimizes `ppiVar` over all rational weights `λ`. -/
theorem ppi_pp_minimizes_variance (varY varF cov n N lam : Rat)
    (hvarF : 0 < varF) (hn : 0 < n) (hN : 0 < N) :
    ppiVar varY varF cov n N (optimalLambda varF cov n N) ≤
      ppiVar varY varF cov n N lam := by
  rw [ppi_variance_completed_square varY varF cov n N lam hvarF hn hN]
  have hr : 0 < 1 + n / N := by
    have := div_pos hn hN
    grind
  have hcoef : 0 < (1 + n / N) * varF / n := div_pos (Rat.mul_pos hr hvarF) hn
  have hsq : 0 ≤ (lam - optimalLambda varF cov n N) * (lam - optimalLambda varF cov n N) :=
    sq_nonneg _
  have hterm : 0 ≤ ((1 + n / N) * varF / n) *
      ((lam - optimalLambda varF cov n N) * (lam - optimalLambda varF cov n N)) :=
    Rat.mul_nonneg (Rat.le_of_lt hcoef) hsq
  have hassoc :
      ((1 + n / N) * varF / n) * (lam - optimalLambda varF cov n N) *
          (lam - optimalLambda varF cov n N) =
      ((1 + n / N) * varF / n) *
          ((lam - optimalLambda varF cov n N) * (lam - optimalLambda varF cov n N)) := by
    grind
  grind

/-- PPI++ is never worse than using human labels alone. -/
theorem ppi_pp_never_worse_than_classical (varY varF cov n N : Rat)
    (hvarF : 0 < varF) (hn : 0 < n) (hN : 0 < N) :
    ppiVar varY varF cov n N (optimalLambda varF cov n N) ≤ classicalVar varY n := by
  have h := ppi_pp_minimizes_variance varY varF cov n N 0 hvarF hn hN
  rw [(ppi_zero_eq_classical 0 0 0 varY varF cov n N).2] at h
  exact h

/-- Whenever the judge has any nonzero correlation with humans (`cov ≠ 0`), PPI++ strictly beats classical. -/
theorem ppi_pp_strictly_better_of_cov_ne_zero (varY varF cov n N : Rat)
    (hvarF : 0 < varF) (hn : 0 < n) (hN : 0 < N) (hcov : cov ≠ 0) :
    ppiVar varY varF cov n N (optimalLambda varF cov n N) < classicalVar varY n := by
  rw [ppi_optimal_var_closed_form varY varF cov n N hvarF hn hN]
  unfold classicalVar
  have hr : 0 < 1 + n / N := by
    have := div_pos hn hN
    grind
  have hden : 0 < (1 + n / N) * varF := Rat.mul_pos hr hvarF
  have hgain : 0 < (cov * cov) / ((1 + n / N) * varF) := div_pos (sq_pos hcov) hden
  exact div_lt_div_of_pos_right (by grind) hn

/--
Untuned PPI (`λ = 1`) has strictly *higher* variance than throwing away the LLM judge
and using human labels alone if and only if `2 * cov < (1 + n/N) * varF`.
-/
theorem standard_ppi_worse_than_classical_iff (varY varF cov n N : Rat) (hn : 0 < n) :
    classicalVar varY n < ppiVar varY varF cov n N 1 ↔
      2 * cov < (1 + n / N) * varF := by
  unfold classicalVar ppiVar
  rw [div_lt_div_iff_of_pos_right hn]
  grind

/--
Concrete witness 1 (noisy judge): with `varY = varF = 1/4`, `cov = 0`, `n = 100`, `N = 1000`,
untuned PPI (`λ = 1`) gives variance `21/4000` — 2.1× worse than ignoring the judge (`1/400`).
PPI++ automatically sets `λ* = 0` and recovers `1/400`.
-/
theorem uncorrelated_judge_hurts_untuned_ppi :
    classicalVar (1 / 4) 100 = 1 / 400 ∧
    ppiVar (1 / 4) (1 / 4) 0 100 1000 1 = 21 / 4000 ∧
    ppiVar (1 / 4) (1 / 4) 0 100 1000 1 = (21 / 10) * classicalVar (1 / 4) 100 ∧
    optimalLambda (1 / 4) 0 100 1000 = 0 ∧
    ppiVar (1 / 4) (1 / 4) 0 100 1000 (optimalLambda (1 / 4) 0 100 1000) = 1 / 400 := by
  unfold classicalVar ppiVar optimalLambda
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

/--
Concrete witness 2 (strong judge, `ρ = 0.80`): with `varY = varF = 1/4`, `cov = 1/5`,
`n = 100` human labels and `N = 1000` unlabeled judge calls:
- Classical variance is `1/400`.
- Untuned PPI (`λ = 1`) cuts variance in half to `1/800`.
- PPI++ (`λ* = 8/11`) cuts variance further to `23/22000` — strictly tighter than
  having 239 human labels with no LLM judge (`classicalVar (1/4) 239 = 1/956`).
-/
theorem strong_judge_ppi_pp_gain :
    optimalLambda (1 / 4) (1 / 5) 100 1000 = 8 / 11 ∧
    ppiVar (1 / 4) (1 / 4) (1 / 5) 100 1000 1 = 1 / 800 ∧
    ppiVar (1 / 4) (1 / 4) (1 / 5) 100 1000 (8 / 11) = 23 / 22000 ∧
    ppiVar (1 / 4) (1 / 4) (1 / 5) 100 1000 (8 / 11) <
      ppiVar (1 / 4) (1 / 4) (1 / 5) 100 1000 1 ∧
    ppiVar (1 / 4) (1 / 4) (1 / 5) 100 1000 (8 / 11) < classicalVar (1 / 4) 239 := by
  unfold classicalVar ppiVar optimalLambda
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

end EvalMath
