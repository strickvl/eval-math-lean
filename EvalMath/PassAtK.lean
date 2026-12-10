import EvalMath.RatOrder

/-!
# Unbiased `pass@k` Estimator (Chen et al., 2021)

Exact formalization of the hypergeometric unbiased `pass@k` estimator
`1 - C(n - c, k) / C(n, k)` versus the biased naive plug-in formula
`1 - (1 - c/n)^k`.
-/

namespace EvalMath

/-- Exact binomial coefficient `C(n, k)`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Unbiased `pass@k` estimator from `n` total samples with `c` passing samples. -/
def passAtK (n c k : Nat) : Rat :=
  1 - (choose (n - c) k : Rat) / (choose n k : Rat)

/-- Biased naive plug-in estimator `1 - (1 - c/n)^k` (sampling with replacement). -/
def naivePassAtK (n c k : Nat) : Rat :=
  1 - (1 - (c : Rat) / (n : Rat)) ^ k

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_eq_zero_of_lt : ∀ n k : Nat, n < k → choose n k = 0
  | _, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    simp only [choose]
    rw [choose_eq_zero_of_lt n k (by omega), choose_eq_zero_of_lt n (k + 1) (by omega)]

theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [choose, choose_self n, choose_eq_zero_of_lt n (n + 1) (by omega), Nat.add_zero]

theorem choose_one : ∀ n : Nat, choose n 1 = n
  | 0 => rfl
  | n + 1 => by
    simp only [choose, choose_zero_right, choose_one n]
    omega

theorem choose_pos : ∀ n k : Nat, k ≤ n → 0 < choose n k
  | _, 0, _ => by rw [choose_zero_right]; omega
  | 0, _ + 1, h => by omega
  | n + 1, k + 1, h => by
    simp only [choose]
    have h1 := choose_pos n k (by omega)
    omega

theorem choose_le_choose_succ (n k : Nat) : choose n k ≤ choose (n + 1) k := by
  cases k with
  | zero => simp [choose_zero_right]
  | succ k =>
    simp only [choose]
    omega

theorem choose_mono_left {a b : Nat} (k : Nat) (h : a ≤ b) : choose a k ≤ choose b k := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (choose_le_choose_succ _ k)

/-- Absorption identity: `C(n, k + 1) * (k + 1) = (n - k) * C(n, k)`. -/
theorem choose_succ_mul (n k : Nat) :
    choose n (k + 1) * (k + 1) = (n - k) * choose n k := by
  induction n generalizing k with
  | zero =>
    simp [choose]
  | succ n ih =>
    cases k with
    | zero =>
      simp [choose_one, choose_zero_right]
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      by_cases hkn : k + 1 ≤ n
      · simp only [choose]
        have hsub1 : n + 1 - (k + 1) = n - k := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        rw [hsub1]
        have hmul : (choose n (k + 1) + choose n (k + 2)) * (k + 2) =
            choose n (k + 1) * (k + 1) + choose n (k + 1) + choose n (k + 2) * (k + 2) := by
          grind
        rw [hmul, h1, h2]
        grind
      · have hlt1 : n + 1 < k + 2 := by omega
        have hlt2 : n + 1 - (k + 1) = 0 := by omega
        rw [choose_eq_zero_of_lt (n + 1) (k + 2) hlt1, hlt2]
        simp

/-- If zero samples pass (`c = 0`), `pass@k = 0`. -/
theorem passAtK_zero_correct {n k : Nat} (hk : k ≤ n) :
    passAtK n 0 k = 0 := by
  unfold passAtK
  have hpos : (0 : Rat) < (choose n k : Rat) := natCast_pos (choose_pos n k hk)
  simp only [Nat.sub_zero]
  grind

/-- If fewer than `k` samples fail (`n - c < k`), every subset of size `k` contains a pass, so `pass@k = 1`. -/
theorem passAtK_eq_one_of_few_failures {n c k : Nat} (h : n - c < k) :
    passAtK n c k = 1 := by
  unfold passAtK
  rw [choose_eq_zero_of_lt (n - c) k h]
  have h0 : ((0 : Nat) : Rat) = 0 := rfl
  rw [h0]
  grind

/-- For `k = 1`, `pass@1` equals the ordinary empirical pass rate `c / n`. -/
theorem passAtK_one_eq_rate {n c : Nat} (hn : 0 < n) (hc : c ≤ n) :
    passAtK n c 1 = (c : Rat) / (n : Rat) := by
  unfold passAtK
  rw [choose_one (n - c), choose_one n]
  have hnR : (0 : Rat) < (n : Rat) := natCast_pos hn
  have hsub : ((n - c : Nat) : Rat) + (c : Rat) = (n : Rat) := by
    have : (n - c) + c = n := Nat.sub_add_cancel hc
    have hcast : (((n - c) + c : Nat) : Rat) = (n : Rat) := by rw [this]
    simpa [Rat.natCast_add] using hcast
  grind

/-- `pass@k` always lies in `[0, 1]` whenever `k ≤ n`. -/
theorem passAtK_bounds {n c k : Nat} (hk : k ≤ n) :
    0 ≤ passAtK n c k ∧ passAtK n c k ≤ 1 := by
  unfold passAtK
  have hden : (0 : Rat) < (choose n k : Rat) := natCast_pos (choose_pos n k hk)
  have hnum0 : (0 : Rat) ≤ (choose (n - c) k : Rat) := natCast_nonneg _
  have hle : (choose (n - c) k : Rat) ≤ (choose n k : Rat) :=
    natCast_le_natCast (choose_mono_left k (Nat.sub_le n c))
  have hdiv0 : 0 ≤ (choose (n - c) k : Rat) / (choose n k : Rat) := div_nonneg hnum0 hden
  have hdiv1 : (choose (n - c) k : Rat) / (choose n k : Rat) ≤ 1 := div_le_one_of_le hle hden
  grind

/-- Monotonicity in passing count `c`: more passing samples can never lower `pass@k`. -/
theorem passAtK_mono_c {n c₁ c₂ k : Nat} (hk : k ≤ n) (hc : c₁ ≤ c₂) :
    passAtK n c₁ k ≤ passAtK n c₂ k := by
  unfold passAtK
  have hden : (0 : Rat) < (choose n k : Rat) := natCast_pos (choose_pos n k hk)
  have hle : (choose (n - c₂) k : Rat) ≤ (choose (n - c₁) k : Rat) :=
    natCast_le_natCast (choose_mono_left k (by omega))
  have hdiv := div_le_div_of_pos_right hle hden
  grind

/-- Single-step monotonicity in `k`: `pass@k ≤ pass@(k + 1)` whenever `k + 1 ≤ n`. -/
theorem passAtK_le_succ_k {n c k : Nat} (hk : k + 1 ≤ n) :
    passAtK n c k ≤ passAtK n c (k + 1) := by
  unfold passAtK
  have hden1 : (0 : Rat) < (choose n k : Rat) := natCast_pos (choose_pos n k (by omega))
  have hden2 : (0 : Rat) < (choose n (k + 1) : Rat) := natCast_pos (choose_pos n (k + 1) hk)
  have hcrossNat : choose (n - c) (k + 1) * choose n k ≤ choose (n - c) k * choose n (k + 1) := by
    have hk1 : 0 < k + 1 := by omega
    have hmul :
        choose (n - c) (k + 1) * choose n k * (k + 1) ≤
        choose (n - c) k * choose n (k + 1) * (k + 1) := by
      have hL : choose (n - c) (k + 1) * choose n k * (k + 1) =
          (choose (n - c) (k + 1) * (k + 1)) * choose n k := by grind
      have hR : choose (n - c) k * choose n (k + 1) * (k + 1) =
          choose (n - c) k * (choose n (k + 1) * (k + 1)) := by grind
      rw [hL, hR, choose_succ_mul (n - c) k, choose_succ_mul n k]
      have hsub : n - c - k ≤ n - k := by omega
      have hprod : (n - c - k) * (choose (n - c) k * choose n k) ≤
          (n - k) * (choose (n - c) k * choose n k) :=
        Nat.mul_le_mul_right _ hsub
      have heq1 : (n - c - k) * choose (n - c) k * choose n k =
          (n - c - k) * (choose (n - c) k * choose n k) := by grind
      have heq2 : choose (n - c) k * ((n - k) * choose n k) =
          (n - k) * (choose (n - c) k * choose n k) := by grind
      omega
    exact Nat.le_of_mul_le_mul_right hmul hk1
  have hcrossRat :
      (choose (n - c) (k + 1) : Rat) * (choose n k : Rat) ≤
      (choose (n - c) k : Rat) * (choose n (k + 1) : Rat) := by
    simpa [Rat.natCast_mul] using natCast_le_natCast hcrossNat
  have hdiv :
      (choose (n - c) (k + 1) : Rat) / (choose n (k + 1) : Rat) ≤
      (choose (n - c) k : Rat) / (choose n k : Rat) := by
    have hprod : 0 < (choose n (k + 1) : Rat) * (choose n k : Rat) := Rat.mul_pos hden2 hden1
    have hsub : 0 ≤ ((choose (n - c) k : Rat) * (choose n (k + 1) : Rat) -
        (choose (n - c) (k + 1) : Rat) * (choose n k : Rat)) /
        ((choose n (k + 1) : Rat) * (choose n k : Rat)) :=
      div_nonneg (by grind) hprod
    have heq : (choose (n - c) k : Rat) / (choose n k : Rat) -
        (choose (n - c) (k + 1) : Rat) / (choose n (k + 1) : Rat) =
        ((choose (n - c) k : Rat) * (choose n (k + 1) : Rat) -
        (choose (n - c) (k + 1) : Rat) * (choose n k : Rat)) /
        ((choose n (k + 1) : Rat) * (choose n k : Rat)) := by
      grind
    grind
  grind

/-- Monotonicity in `k`: drawing more samples (`k₁ ≤ k₂ ≤ n`) can never lower `pass@k`. -/
theorem passAtK_mono_k {n c k₁ k₂ : Nat} (h12 : k₁ ≤ k₂) (h2n : k₂ ≤ n) :
    passAtK n c k₁ ≤ passAtK n c k₂ := by
  induction h12 with
  | refl => grind
  | @step m _ ih =>
    have h1 := ih (by omega)
    have h2 := passAtK_le_succ_k (n := n) (c := c) (k := m) h2n
    grind

/--
Why the naive plug-in formula `1 - (1 - c/n)^k` is biased:
- At `n = 2, c = 1, k = 2`, the true `pass@2` is `1` (100%), while the naive formula gives `3/4` (75%).
- At `n = 5, c = 1, k = 5`, the true `pass@5` is `1` (100%), while the naive formula gives `2101/3125` (~67.2%).
-/
theorem naivePassAtK_underestimates_examples :
    passAtK 2 1 2 = 1 ∧
    naivePassAtK 2 1 2 = 3 / 4 ∧
    passAtK 5 1 5 = 1 ∧
    naivePassAtK 5 1 5 = 2101 / 3125 := by
  simp only [passAtK, naivePassAtK, choose]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

end EvalMath
