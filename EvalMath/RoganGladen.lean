import EvalMath.ConfusionMatrix

/-!
# Rogan-Gladen Bias Correction for Imperfect LLM Judges

Formalizes the Rogan-Gladen (1978) prevalence estimator applied to binary
LLM-as-a-Judge evaluation (`θ̂ = (p_obs + TNR - 1) / (TPR + TNR - 1)`), proving:

1. Exact recovery under `TPR + TNR > 1` and constant judge error rates.
2. Exact Pass/Fail symmetry and the regime boundary for when TPR vs. TNR
   dominates estimator sensitivity and confidence-interval width.
3. Exact residual bias under distribution shift between test and production.
4. Why test-set-only bootstrapping produces zero-width intervals for a perfect
   test-set judge even on small unlabeled batches.
5. Why clipping to `[0, 1]` introduces strict boundary bias.
-/

namespace EvalMath

/-- Expected raw Pass rate observed from a judge with rates `(tpr, tnr)` on true pass rate `θ`. -/
def observedRate (θ tpr tnr : Rat) : Rat :=
  θ * tpr + (1 - θ) * (1 - tnr)

/-- Unclipped Rogan-Gladen bias-corrected pass rate estimator. -/
def roganGladen (pObs tpr tnr : Rat) : Rat :=
  (pObs + tnr - 1) / (tpr + tnr - 1)

/-- Clipped Rogan-Gladen estimator constrained to `[0, 1]`. -/
def roganGladenClipped (pObs tpr tnr : Rat) : Rat :=
  clipUnit (roganGladen pObs tpr tnr)

/-- First-order sensitivity `|∂θ̂/∂TPR|` evaluated at `p_obs = observedRate θ tpr tnr`. -/
def sensitivityTPR (θ tpr tnr : Rat) : Rat :=
  θ / (tpr + tnr - 1)

/-- First-order sensitivity `|∂θ̂/∂TNR|` evaluated at `p_obs = observedRate θ tpr tnr`. -/
def sensitivityTNR (θ tpr tnr : Rat) : Rat :=
  (1 - θ) / (tpr + tnr - 1)

/-- Delta-method variance contribution from estimating `TPR` on `P` labeled passes. -/
def tprVarianceTerm (θ tpr tnr P : Rat) : Rat :=
  (θ * θ * (tpr * (1 - tpr)) / P) / ((tpr + tnr - 1) * (tpr + tnr - 1))

/-- Delta-method variance contribution from estimating `TNR` on `F` labeled fails. -/
def tnrVarianceTerm (θ tpr tnr F : Rat) : Rat :=
  ((1 - θ) * (1 - θ) * (tnr * (1 - tnr)) / F) / ((tpr + tnr - 1) * (tpr + tnr - 1))

/-- Delta-method variance contribution from sampling `m` unlabeled production traces. -/
def unlabeledVarianceTerm (pObs tpr tnr m : Rat) : Rat :=
  (pObs * (1 - pObs) / m) / ((tpr + tnr - 1) * (tpr + tnr - 1))

/-- Full delta-method variance combining test-set calibration noise and unlabeled-batch noise. -/
def totalDeltaVariance (θ tpr tnr P F m : Rat) : Rat :=
  tprVarianceTerm θ tpr tnr P +
  tnrVarianceTerm θ tpr tnr F +
  unlabeledVarianceTerm (observedRate θ tpr tnr) tpr tnr m

theorem observedRate_bounds {θ tpr tnr : Rat}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (htpr0 : 0 ≤ tpr) (htpr1 : tpr ≤ 1)
    (htnr0 : 0 ≤ tnr) (htnr1 : tnr ≤ 1) :
    0 ≤ observedRate θ tpr tnr ∧ observedRate θ tpr tnr ≤ 1 := by
  unfold observedRate
  have h1 : 0 ≤ θ * tpr := Rat.mul_nonneg hθ0 htpr0
  have h2 : 0 ≤ (1 - θ) * (1 - tnr) := Rat.mul_nonneg (by grind) (by grind)
  have h3 : θ * tpr ≤ θ * 1 := mul_le_mul_of_nonneg_left htpr1 hθ0
  have h4 : (1 - θ) * (1 - tnr) ≤ (1 - θ) * 1 := mul_le_mul_of_nonneg_left (by grind) (by grind)
  grind

/-- Exact bias of the raw (uncorrected) judge pass rate: false positives minus false negatives. -/
theorem raw_bias_exact (θ tpr tnr : Rat) :
    observedRate θ tpr tnr - θ = (1 - θ) * (1 - tnr) - θ * (1 - tpr) := by
  unfold observedRate
  grind

/-- Exact recovery: if the judge beats random guessing (`TPR + TNR > 1`) and there is no shift,
the Rogan-Gladen estimator recovers `θ` identically. -/
theorem roganGladen_exact_recovery (θ tpr tnr : Rat) (hJ : 1 < tpr + tnr) :
    roganGladen (observedRate θ tpr tnr) tpr tnr = θ := by
  unfold roganGladen observedRate
  grind

theorem roganGladenClipped_exact_recovery {θ tpr tnr : Rat}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hJ : 1 < tpr + tnr) :
    roganGladenClipped (observedRate θ tpr tnr) tpr tnr = θ := by
  unfold roganGladenClipped
  rw [roganGladen_exact_recovery θ tpr tnr hJ]
  exact clipUnit_of_mem_unit hθ0 hθ1

/-- Complete Pass/Fail symmetry: swapping Pass and Fail swaps `TPR` and `TNR`. -/
theorem roganGladen_pass_fail_symmetry (pObs tpr tnr : Rat) (hJ : tpr + tnr ≠ 1) :
    1 - roganGladen pObs tpr tnr = roganGladen (1 - pObs) tnr tpr := by
  unfold roganGladen
  grind

/-- Exact error in `θ̂` from a finite estimation error `δ` in `TPR`. -/
theorem perturbation_tpr_exact (θ tpr tnr δ : Rat) (hden : tpr + tnr - 1 + δ ≠ 0) :
    roganGladen (observedRate θ tpr tnr) (tpr + δ) tnr - θ =
      -(δ * θ) / (tpr + tnr - 1 + δ) := by
  unfold roganGladen observedRate
  grind

/-- Exact error in `θ̂` from a finite estimation error `δ` in `TNR`. -/
theorem perturbation_tnr_exact (θ tpr tnr δ : Rat) (hden : tpr + tnr - 1 + δ ≠ 0) :
    roganGladen (observedRate θ tpr tnr) tpr (tnr + δ) - θ =
      (δ * (1 - θ)) / (tpr + tnr - 1 + δ) := by
  unfold roganGladen observedRate
  grind

/--
Finding 1 (sensitivity): improving `TPR` affects `θ̂` more strongly than improving `TNR`
if and only if the true pass rate exceeds 50% (`θ > 1/2`).
-/
theorem sensitivityTPR_gt_sensitivityTNR_iff {θ tpr tnr : Rat} (hJ : 1 < tpr + tnr) :
    sensitivityTNR θ tpr tnr < sensitivityTPR θ tpr tnr ↔ 1 / 2 < θ := by
  unfold sensitivityTPR sensitivityTNR
  have hpos : 0 < tpr + tnr - 1 := by grind
  rw [div_lt_div_iff_of_pos_right hpos]
  grind

/--
Finding 1 (delta-method variance): at equal judge accuracy (`tpr = tnr ∈ (0, 1)`),
`TPR` estimation noise exceeds `TNR` estimation noise if and only if
`θ² / P > (1 - θ)² / F` (equivalently `(1 - θ)² * P < θ² * F`).
-/
theorem tprVariance_gt_tnrVariance_iff_of_eq_rates {θ r P F : Rat}
    (hr0 : 0 < r) (hr1 : r < 1) (hJ : 1 < r + r) (hP : 0 < P) (hF : 0 < F) :
    tnrVarianceTerm θ r r F < tprVarianceTerm θ r r P ↔
      (1 - θ) * (1 - θ) * P < θ * θ * F := by
  unfold tprVarianceTerm tnrVarianceTerm
  have hden : 0 < (r + r - 1) * (r + r - 1) := sq_pos (by grind)
  have hrr : 0 < r * (1 - r) := Rat.mul_pos hr0 (by grind)
  rw [div_lt_div_iff_of_pos_right hden]
  have hL : (1 - θ) * (1 - θ) * (r * (1 - r)) / F = ((1 - θ) * (1 - θ) / F) * (r * (1 - r)) := by
    grind
  have hR : θ * θ * (r * (1 - r)) / P = (θ * θ / P) * (r * (1 - r)) := by
    grind
  rw [hL, hR, mul_lt_mul_iff_of_pos_right hrr, div_lt_div_cross hF hP]

/--
Concrete counterexample 1 (low pass rate):
for a new agent with 20% true pass rate (`θ = 1/5`), equal calibration splits (`P = F = 50`),
and `TPR = TNR = 4/5`, `TNR` variance is 16× larger than `TPR` variance.
-/
theorem low_pass_rate_tnr_dominates :
    tnrVarianceTerm (1 / 5) (4 / 5) (4 / 5) 50 =
      16 * tprVarianceTerm (1 / 5) (4 / 5) (4 / 5) 50 ∧
    tprVarianceTerm (1 / 5) (4 / 5) (4 / 5) 50 <
      tnrVarianceTerm (1 / 5) (4 / 5) (4 / 5) 50 := by
  unfold tnrVarianceTerm tprVarianceTerm
  constructor <;> grind

/--
Concrete counterexample 2 (too few labeled failures):
even when the true pass rate exceeds 50% (`θ = 3/5`), if the calibration set has
90 labeled passes and only 10 labeled failures (`P = 90, F = 10`, `TPR = TNR = 4/5`),
`TNR` variance is still 4× larger than `TPR` variance.
-/
theorem scarce_failures_tnr_dominates :
    tnrVarianceTerm (3 / 5) (4 / 5) (4 / 5) 10 =
      4 * tprVarianceTerm (3 / 5) (4 / 5) (4 / 5) 90 ∧
    tprVarianceTerm (3 / 5) (4 / 5) (4 / 5) 90 <
      tnrVarianceTerm (3 / 5) (4 / 5) (4 / 5) 10 := by
  unfold tnrVarianceTerm tprVarianceTerm
  constructor <;> grind

/--
Finding 2 (distribution shift): if the judge's true production rates `(tprProd, tnrProd)`
drift from test-set rates `(tprTest, tnrTest)`, this is the exact residual bias of `θ̂`.
-/
theorem shift_bias_exact (θ tprTest tnrTest tprProd tnrProd : Rat)
    (hJ : 1 < tprTest + tnrTest) :
    roganGladen (observedRate θ tprProd tnrProd) tprTest tnrTest - θ =
      (θ * (tprProd - tprTest) - (1 - θ) * (tnrProd - tnrTest)) / (tprTest + tnrTest - 1) := by
  unfold roganGladen observedRate
  grind

/--
Concrete distribution-shift witness: at `θ = 80%`, `TPR = 90%`, `TNR_test = 90%`,
if a prompt change introduces a failure mode that drops `TNR_prod` to `60%`,
the bias-corrected estimate reports `87.5%` (+7.5 percentage points of hidden bias).
-/
theorem shift_bias_counterexample :
    roganGladen (observedRate (4 / 5) (9 / 10) (3 / 5)) (9 / 10) (9 / 10) = 7 / 8 ∧
    roganGladen (observedRate (4 / 5) (9 / 10) (3 / 5)) (9 / 10) (9 / 10) - 4 / 5 = 3 / 40 := by
  unfold roganGladen observedRate
  constructor <;> grind

/--
Finding 3 (test-set-only bootstrap collapse): every valid resample drawn from a
perfect test-set judge (`fp = 0, fn = 0`) has `TPR* = 1, TNR* = 1`, so `θ̂*`
evaluates to `p_obs` regardless of the resample counts.
-/
theorem perfect_judge_resample_invariant (cm : ConfusionMatrix) (pObs : Rat)
    (htp : 0 < cm.tp) (htn : 0 < cm.tn) (hfp : cm.fp = 0) (hfn : cm.fn = 0) :
    cm.tpr = 1 ∧
    cm.tnr = 1 ∧
    roganGladen pObs cm.tpr cm.tnr = pObs := by
  have htpR : (0 : Rat) < (cm.tp : Rat) := natCast_pos htp
  have htnR : (0 : Rat) < (cm.tn : Rat) := natCast_pos htn
  have h0 : ((0 : Nat) : Rat) = 0 := rfl
  simp only [ConfusionMatrix.tpr, ConfusionMatrix.tnr, ConfusionMatrix.positives,
    ConfusionMatrix.negatives, roganGladen, hfp, hfn, Nat.add_zero]
  refine ⟨?_, ?_, ?_⟩ <;> grind

/--
Any two valid test-set resamples from a perfect judge produce the exact same
clipped Rogan-Gladen point estimate — so a test-set-only bootstrap interval
has width 0, no matter how small the unlabeled batch `m` is.
-/
theorem testOnly_bootstrap_zero_spread (r₁ r₂ : ConfusionMatrix) (pObs : Rat)
    (htp₁ : 0 < r₁.tp) (htn₁ : 0 < r₁.tn) (hfp₁ : r₁.fp = 0) (hfn₁ : r₁.fn = 0)
    (htp₂ : 0 < r₂.tp) (htn₂ : 0 < r₂.tn) (hfp₂ : r₂.fp = 0) (hfn₂ : r₂.fn = 0) :
    roganGladenClipped pObs r₁.tpr r₁.tnr = roganGladenClipped pObs r₂.tpr r₂.tnr := by
  unfold roganGladenClipped
  have h1 := (perfect_judge_resample_invariant r₁ pObs htp₁ htn₁ hfp₁ hfn₁).2.2
  have h2 := (perfect_judge_resample_invariant r₂ pObs htp₂ htn₂ hfp₂ hfn₂).2.2
  rw [h1, h2]

/--
By contrast, the true finite-sample variance of a perfect judge (`TPR = TNR = 1`)
on an unlabeled batch of size `m` is `θ(1 - θ) / m > 0`, not zero.
-/
theorem perfect_judge_unlabeled_variance_pos {θ P F m : Rat}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hm : 0 < m) :
    totalDeltaVariance θ 1 1 P F m = θ * (1 - θ) / m ∧
    0 < totalDeltaVariance θ 1 1 P F m := by
  have heq : totalDeltaVariance θ 1 1 P F m = θ * (1 - θ) / m := by
    unfold totalDeltaVariance tprVarianceTerm tnrVarianceTerm unlabeledVarianceTerm observedRate
    grind
  refine ⟨heq, ?_⟩
  rw [heq]
  exact div_pos (Rat.mul_pos hθ0 (by grind)) hm

/-- Concrete small-CI batch witness: `θ = 80%`, `m = 30` traces, perfect judge -> variance `2/375 > 0`. -/
theorem perfect_judge_small_batch_example :
    totalDeltaVariance (4 / 5) 1 1 50 50 30 = 2 / 375 ∧
    (0 : Rat) < totalDeltaVariance (4 / 5) 1 1 50 50 30 := by
  unfold totalDeltaVariance tprVarianceTerm tnrVarianceTerm unlabeledVarianceTerm observedRate
  constructor <;> grind

/--
Finding 4 (clipping bias at boundaries): a symmetric unbiased perturbation `1 ± ε`
around `θ = 1` becomes strictly downward-biased (`1 - ε/2 < 1`) after clipping to `[0, 1]`.
-/
theorem clipping_biases_down_at_one {ε : Rat} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    ((1 + ε) + (1 - ε)) / 2 = 1 ∧
    (clipUnit (1 + ε) + clipUnit (1 - ε)) / 2 = 1 - ε / 2 ∧
    (clipUnit (1 + ε) + clipUnit (1 - ε)) / 2 < 1 := by
  rw [clipUnit_of_gt_one (by grind), clipUnit_of_mem_unit (by grind) (by grind)]
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- Symmetrically, around `θ = 0`, clipping a symmetric perturbation `±ε` biases strictly upward. -/
theorem clipping_biases_up_at_zero {ε : Rat} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    ((-ε) + ε) / 2 = 0 ∧
    (clipUnit (-ε) + clipUnit ε) / 2 = ε / 2 ∧
    0 < (clipUnit (-ε) + clipUnit ε) / 2 := by
  rw [clipUnit_of_lt_zero (by grind), clipUnit_of_mem_unit (by grind) (by grind)]
  refine ⟨?_, ?_, ?_⟩ <;> grind

end EvalMath
