/-!
# Rational Arithmetic and Order Helpers

Small, zero-dependency helpers over Lean 4's built-in exact rationals (`Rat`)
used across the evaluation math proofs.
-/

namespace EvalMath

/-- Clip a rational number into the closed unit interval `[0, 1]`. -/
def clipUnit (x : Rat) : Rat :=
  if x < 0 then 0 else if 1 < x then 1 else x

theorem clipUnit_nonneg (x : Rat) : 0 ≤ clipUnit x := by
  unfold clipUnit
  split
  · grind
  · split <;> grind

theorem clipUnit_le_one (x : Rat) : clipUnit x ≤ 1 := by
  unfold clipUnit
  split
  · grind
  · split <;> grind

theorem clipUnit_of_mem_unit {x : Rat} (h0 : 0 ≤ x) (h1 : x ≤ 1) : clipUnit x = x := by
  unfold clipUnit
  split
  · grind
  · split <;> grind

theorem clipUnit_of_gt_one {x : Rat} (h : 1 < x) : clipUnit x = 1 := by
  unfold clipUnit
  split <;> grind

theorem clipUnit_of_lt_zero {x : Rat} (h : x < 0) : clipUnit x = 0 := by
  unfold clipUnit
  split <;> grind

theorem inv_nonneg_of_pos {a : Rat} (ha : 0 < a) : 0 ≤ a⁻¹ :=
  Rat.le_of_lt (Rat.inv_pos.mpr ha)

theorem div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

theorem div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (inv_nonneg_of_pos hb)

theorem div_le_one_of_le {a b : Rat} (hab : a ≤ b) (hb : 0 < b) : a / b ≤ 1 := by
  have hsub : 0 ≤ (b - a) / b := div_nonneg (by grind) hb
  have heq : 1 - a / b = (b - a) / b := by grind
  grind

theorem div_lt_div_of_pos_right {a b c : Rat} (hab : a < b) (hc : 0 < c) : a / c < b / c := by
  have hsub : 0 < (b - a) / c := div_pos (by grind) hc
  have heq : b / c - a / c = (b - a) / c := by grind
  grind

theorem div_le_div_of_pos_right {a b c : Rat} (hab : a ≤ b) (hc : 0 < c) : a / c ≤ b / c := by
  have hsub : 0 ≤ (b - a) / c := div_nonneg (by grind) hc
  have heq : b / c - a / c = (b - a) / c := by grind
  grind

theorem div_lt_div_iff_of_pos_right {a b c : Rat} (hc : 0 < c) : a / c < b / c ↔ a < b := by
  constructor
  · intro h
    have hsub : 0 < (b - a) / c := by
      have : b / c - a / c = (b - a) / c := by grind
      grind
    have hmul : 0 < ((b - a) / c) * c := Rat.mul_pos hsub hc
    have heq : ((b - a) / c) * c = b - a := by grind
    grind
  · intro hab
    exact div_lt_div_of_pos_right hab hc

theorem mul_lt_mul_of_pos_right {a b c : Rat} (hab : a < b) (hc : 0 < c) : a * c < b * c := by
  have hsub : 0 < (b - a) * c := Rat.mul_pos (by grind) hc
  have heq : b * c - a * c = (b - a) * c := by grind
  grind

theorem mul_lt_mul_iff_of_pos_right {a b c : Rat} (hc : 0 < c) : a * c < b * c ↔ a < b := by
  constructor
  · intro h
    have hdiv := div_lt_div_of_pos_right h hc
    have ha : (a * c) / c = a := by grind
    have hb : (b * c) / c = b := by grind
    grind
  · intro hab
    exact mul_lt_mul_of_pos_right hab hc

theorem mul_le_mul_of_nonneg_right {a b c : Rat} (hab : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  have hsub : 0 ≤ (b - a) * c := Rat.mul_nonneg (by grind) hc
  have heq : b * c - a * c = (b - a) * c := by grind
  grind

theorem mul_le_mul_of_nonneg_left {a b c : Rat} (hab : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have h := mul_le_mul_of_nonneg_right hab hc
  grind

theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have hneg : 0 ≤ -x := by grind
    have hmul := Rat.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by grind
    grind

theorem sq_pos {x : Rat} (hx : x ≠ 0) : 0 < x * x := by
  by_cases h : 0 < x
  · exact Rat.mul_pos h h
  · have hneg : 0 < -x := by grind
    have hmul := Rat.mul_pos hneg hneg
    have heq : (-x) * (-x) = x * x := by grind
    grind

theorem natCast_nonneg (n : Nat) : (0 : Rat) ≤ (n : Rat) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by simp
    grind

theorem natCast_pos {n : Nat} (h : 0 < n) : (0 : Rat) < (n : Rat) := by
  cases n with
  | zero => contradiction
  | succ k =>
    have hk : (0 : Rat) ≤ (k : Rat) := natCast_nonneg k
    have : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by simp
    grind

theorem natCast_le_natCast {a b : Nat} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have hd : (0 : Rat) ≤ (d : Rat) := natCast_nonneg d
  have : ((a + d : Nat) : Rat) = (a : Rat) + (d : Rat) := by simp
  grind

theorem natCast_lt_natCast {a b : Nat} (h : a < b) : (a : Rat) < (b : Rat) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have hd : (0 : Rat) ≤ (d : Rat) := natCast_nonneg d
  have : ((a + 1 + d : Nat) : Rat) = (a : Rat) + 1 + (d : Rat) := by simp
  grind

theorem div_lt_div_cross {a b c d : Rat} (hb : 0 < b) (hd : 0 < d) :
    a / b < c / d ↔ a * d < c * b := by
  have hbd : 0 < b * d := Rat.mul_pos hb hd
  rw [← mul_lt_mul_iff_of_pos_right hbd]
  have hL : (a / b) * (b * d) = a * d := by grind
  have hR : (c / d) * (b * d) = c * b := by grind
  grind

theorem div_div_div_cancel_right {a b c : Rat} (hc : c ≠ 0) :
    (a / c) / (b / c) = a / b := by
  by_cases hb : b = 0
  · subst hb
    grind
  · grind

end EvalMath
