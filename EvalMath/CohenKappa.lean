import EvalMath.ConfusionMatrix

/-!
# Cohen's Kappa and the Prevalence Paradox

Exact formalization of Cohen's kappa (`κ = (p_o - p_e) / (1 - p_e)`) over a
confusion matrix, including why an always-Pass judge scores `κ = 0` and why
class imbalance can collapse `κ` even at 90% raw agreement.
-/

namespace EvalMath

open ConfusionMatrix

/-- Observed agreement rate `p_o = (tp + tn) / N`. -/
def observedAgreement (cm : ConfusionMatrix) : Rat :=
  cm.accuracy

/-- Chance agreement rate `p_e` under independent marginals. -/
def expectedAgreement (cm : ConfusionMatrix) : Rat :=
  ((cm.positives : Rat) / (cm.total : Rat)) * ((cm.judgePositives : Rat) / (cm.total : Rat)) +
  ((cm.negatives : Rat) / (cm.total : Rat)) * ((cm.judgeNegatives : Rat) / (cm.total : Rat))

/-- Cohen's kappa `κ = (p_o - p_e) / (1 - p_e)`. -/
def cohenKappa (cm : ConfusionMatrix) : Rat :=
  (observedAgreement cm - expectedAgreement cm) / (1 - expectedAgreement cm)

/-- Closed-form count identity for Cohen's kappa. -/
theorem cohenKappa_closed_form (cm : ConfusionMatrix) (ht : 0 < cm.total) :
    cohenKappa cm =
      (2 * ((cm.tp : Rat) * (cm.tn : Rat) - (cm.fp : Rat) * (cm.fn : Rat))) /
      (((cm.tp : Rat) + (cm.fp : Rat)) * ((cm.fp : Rat) + (cm.tn : Rat)) +
       ((cm.tp : Rat) + (cm.fn : Rat)) * ((cm.fn : Rat) + (cm.tn : Rat))) := by
  unfold cohenKappa observedAgreement expectedAgreement accuracy
    positives negatives judgePositives judgeNegatives total at *
  have htR : (0 : Rat) < ((cm.tp + cm.tn + cm.fp + cm.fn : Nat) : Rat) := natCast_pos ht
  simp only [Rat.natCast_add] at *
  let N : Rat := (cm.tp : Rat) + (cm.tn : Rat) + (cm.fp : Rat) + (cm.fn : Rat)
  have hN : N ≠ 0 := by grind
  have hN2 : N * N ≠ 0 := by
    have := sq_pos hN
    grind
  have hnum :
      ((cm.tp : Rat) + cm.tn) / N -
        (((cm.tp : Rat) + cm.fn) / N * (((cm.tp : Rat) + cm.fp) / N) +
         ((cm.tn : Rat) + cm.fp) / N * (((cm.tn : Rat) + cm.fn) / N)) =
      (2 * ((cm.tp : Rat) * cm.tn - (cm.fp : Rat) * cm.fn)) / (N * N) := by
    grind
  have hden :
      1 - (((cm.tp : Rat) + cm.fn) / N * (((cm.tp : Rat) + cm.fp) / N) +
           ((cm.tn : Rat) + cm.fp) / N * (((cm.tn : Rat) + cm.fn) / N)) =
      (((cm.tp : Rat) + cm.fp) * ((cm.fp : Rat) + cm.tn) +
       ((cm.tp : Rat) + cm.fn) * ((cm.fn : Rat) + cm.tn)) / (N * N) := by
    grind
  change (((cm.tp : Rat) + cm.tn) / N -
        (((cm.tp : Rat) + cm.fn) / N * (((cm.tp : Rat) + cm.fp) / N) +
         ((cm.tn : Rat) + cm.fp) / N * (((cm.tn : Rat) + cm.fn) / N))) /
      (1 - (((cm.tp : Rat) + cm.fn) / N * (((cm.tp : Rat) + cm.fp) / N) +
           ((cm.tn : Rat) + cm.fp) / N * (((cm.tn : Rat) + cm.fn) / N))) = _
  rw [hnum, hden]
  exact div_div_div_cancel_right hN2

theorem cohenKappa_le_one (cm : ConfusionMatrix) (ht : 0 < cm.total)
    (hden : 0 < 1 - expectedAgreement cm) :
    cohenKappa cm ≤ 1 := by
  unfold cohenKappa
  have hpo : observedAgreement cm ≤ 1 := (accuracy_bounds cm ht).2
  exact div_le_one_of_le (by grind) hden

theorem cohenKappa_eq_one_iff (cm : ConfusionMatrix) (ht : 0 < cm.total)
    (hden : 0 < 1 - expectedAgreement cm) :
    cohenKappa cm = 1 ↔ cm.fp = 0 ∧ cm.fn = 0 := by
  unfold cohenKappa observedAgreement accuracy total at *
  have htR : (0 : Rat) < ((cm.tp + cm.tn + cm.fp + cm.fn : Nat) : Rat) := natCast_pos ht
  have hfp : (0 : Rat) ≤ (cm.fp : Rat) := natCast_nonneg cm.fp
  have hfn : (0 : Rat) ≤ (cm.fn : Rat) := natCast_nonneg cm.fn
  simp only [Rat.natCast_add] at *
  constructor
  · intro hk
    have hpo : ((cm.tp : Rat) + cm.tn) / (cm.tp + cm.tn + cm.fp + cm.fn) = 1 := by grind
    have hsum : (cm.fp : Rat) + (cm.fn : Rat) = 0 := by grind
    have hfp0 : (cm.fp : Rat) = 0 := by grind
    have hfn0 : (cm.fn : Rat) = 0 := by grind
    exact ⟨Rat.natCast_inj.mp hfp0, Rat.natCast_inj.mp hfn0⟩
  · rintro ⟨hfp0, hfn0⟩
    have hfpR : (cm.fp : Rat) = 0 := by rw [hfp0]; rfl
    have hfnR : (cm.fn : Rat) = 0 := by rw [hfn0]; rfl
    have hpo : ((cm.tp : Rat) + cm.tn) / (cm.tp + cm.tn + cm.fp + cm.fn) = 1 := by grind
    grind

/-- An always-Pass judge matches chance agreement (`p_o = p_e`), so Cohen's kappa is 0. -/
theorem cohenKappa_alwaysPass_eq_zero (p f : Nat) (ht : 0 < p + f) :
    observedAgreement (alwaysPass p f) = expectedAgreement (alwaysPass p f) ∧
    cohenKappa (alwaysPass p f) = 0 := by
  have htR : (0 : Rat) < ((p + f : Nat) : Rat) := natCast_pos ht
  simp only [cohenKappa, observedAgreement, expectedAgreement, alwaysPass, accuracy,
    positives, negatives, judgePositives, judgeNegatives, total,
    Nat.add_zero, Nat.zero_add, Rat.natCast_add] at *
  have h0 : ((0 : Nat) : Rat) = 0 := rfl
  rw [h0]
  have hpo : (p : Rat) / ((p : Rat) + f) =
      (p : Rat) / ((p : Rat) + f) * (((p : Rat) + f) / ((p : Rat) + f)) +
      (f : Rat) / ((p : Rat) + f) * (0 / ((p : Rat) + f)) := by
    grind
  refine ⟨hpo, ?_⟩
  grind

/-- Balanced dataset with 90% raw agreement (`45 TP, 45 TN, 5 FP, 5 FN`). -/
def balanced90 : ConfusionMatrix := { tp := 45, tn := 45, fp := 5, fn := 5 }

/-- Skewed production dataset with the same 90% raw agreement (`89 TP, 1 TN, 5 FP, 5 FN`). -/
def skewed90 : ConfusionMatrix := { tp := 89, tn := 1, fp := 5, fn := 5 }

/--
The Prevalence Paradox: two judges both achieve 90% raw agreement on 100 examples,
yet Cohen's kappa drops from `4/5 = 0.80` on a balanced split to `16/141 ≈ 0.113` on a skewed split.
-/
theorem cohenKappa_prevalence_paradox :
    balanced90.total = 100 ∧
    skewed90.total = 100 ∧
    balanced90.accuracy = 9 / 10 ∧
    skewed90.accuracy = 9 / 10 ∧
    cohenKappa balanced90 = 4 / 5 ∧
    cohenKappa skewed90 = 16 / 141 := by
  simp only [balanced90, skewed90, cohenKappa, observedAgreement, expectedAgreement,
    accuracy, positives, negatives, judgePositives, judgeNegatives, total]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

end EvalMath
