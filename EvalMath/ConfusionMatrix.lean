import EvalMath.RatOrder

/-!
# Confusion Matrix Metrics for Binary LLM Judges

Exact rational definitions of True Positive Rate (TPR), True Negative Rate (TNR),
accuracy, and Youden's J from finite human-vs-judge counts.
-/

namespace EvalMath

/-- Ground-truth counts comparing a binary judge against human labels. -/
structure ConfusionMatrix where
  /-- Actual Pass, judged Pass. -/
  tp : Nat
  /-- Actual Fail, judged Fail. -/
  tn : Nat
  /-- Actual Fail, judged Pass (false positive). -/
  fp : Nat
  /-- Actual Pass, judged Fail (false negative). -/
  fn : Nat
  deriving Repr, DecidableEq

namespace ConfusionMatrix

def positives (cm : ConfusionMatrix) : Nat := cm.tp + cm.fn
def negatives (cm : ConfusionMatrix) : Nat := cm.tn + cm.fp
def judgePositives (cm : ConfusionMatrix) : Nat := cm.tp + cm.fp
def judgeNegatives (cm : ConfusionMatrix) : Nat := cm.tn + cm.fn
def total (cm : ConfusionMatrix) : Nat := cm.tp + cm.tn + cm.fp + cm.fn

def tpr (cm : ConfusionMatrix) : Rat := (cm.tp : Rat) / (cm.positives : Rat)
def tnr (cm : ConfusionMatrix) : Rat := (cm.tn : Rat) / (cm.negatives : Rat)
def fpr (cm : ConfusionMatrix) : Rat := (cm.fp : Rat) / (cm.negatives : Rat)
def fnr (cm : ConfusionMatrix) : Rat := (cm.fn : Rat) / (cm.positives : Rat)
def accuracy (cm : ConfusionMatrix) : Rat := ((cm.tp + cm.tn : Nat) : Rat) / (cm.total : Rat)
def truePassRate (cm : ConfusionMatrix) : Rat := (cm.positives : Rat) / (cm.total : Rat)
def observedPassRate (cm : ConfusionMatrix) : Rat := (cm.judgePositives : Rat) / (cm.total : Rat)

/-- Youden's J statistic (`TPR + TNR - 1`), the denominator of the Rogan-Gladen estimator. -/
def youdenJ (cm : ConfusionMatrix) : Rat := cm.tpr + cm.tnr - 1

/-- A trivial judge that predicts Pass on every example (`p` actual passes, `f` actual fails). -/
def alwaysPass (p f : Nat) : ConfusionMatrix :=
  { tp := p, tn := 0, fp := f, fn := 0 }

theorem total_eq_pos_add_neg (cm : ConfusionMatrix) :
    cm.total = cm.positives + cm.negatives := by
  unfold total positives negatives
  omega

theorem tpr_bounds (cm : ConfusionMatrix) (hp : 0 < cm.positives) :
    0 ≤ cm.tpr ∧ cm.tpr ≤ 1 := by
  unfold tpr
  have hpos : (0 : Rat) < (cm.positives : Rat) := natCast_pos hp
  have hle : (cm.tp : Rat) ≤ (cm.positives : Rat) := by
    apply natCast_le_natCast
    unfold positives
    omega
  exact ⟨div_nonneg (natCast_nonneg cm.tp) hpos, div_le_one_of_le hle hpos⟩

theorem tnr_bounds (cm : ConfusionMatrix) (hn : 0 < cm.negatives) :
    0 ≤ cm.tnr ∧ cm.tnr ≤ 1 := by
  unfold tnr
  have hpos : (0 : Rat) < (cm.negatives : Rat) := natCast_pos hn
  have hle : (cm.tn : Rat) ≤ (cm.negatives : Rat) := by
    apply natCast_le_natCast
    unfold negatives
    omega
  exact ⟨div_nonneg (natCast_nonneg cm.tn) hpos, div_le_one_of_le hle hpos⟩

theorem accuracy_bounds (cm : ConfusionMatrix) (ht : 0 < cm.total) :
    0 ≤ cm.accuracy ∧ cm.accuracy ≤ 1 := by
  unfold accuracy
  have hpos : (0 : Rat) < (cm.total : Rat) := natCast_pos ht
  have hle : ((cm.tp + cm.tn : Nat) : Rat) ≤ (cm.total : Rat) := by
    apply natCast_le_natCast
    unfold total
    omega
  exact ⟨div_nonneg (natCast_nonneg _) hpos, div_le_one_of_le hle hpos⟩

theorem fpr_eq_one_sub_tnr (cm : ConfusionMatrix) (hn : 0 < cm.negatives) :
    cm.fpr = 1 - cm.tnr := by
  unfold fpr tnr negatives at *
  have hpos : (0 : Rat) < ((cm.tn + cm.fp : Nat) : Rat) := natCast_pos hn
  have hcast : ((cm.tn + cm.fp : Nat) : Rat) = (cm.tn : Rat) + (cm.fp : Rat) := by simp
  grind

theorem fnr_eq_one_sub_tpr (cm : ConfusionMatrix) (hp : 0 < cm.positives) :
    cm.fnr = 1 - cm.tpr := by
  unfold fnr tpr positives at *
  have hpos : (0 : Rat) < ((cm.tp + cm.fn : Nat) : Rat) := natCast_pos hp
  have hcast : ((cm.tp + cm.fn : Nat) : Rat) = (cm.tp : Rat) + (cm.fn : Rat) := by simp
  grind

/--
Law of total probability on a finite confusion matrix: the judge's raw observed
pass rate equals `θ * TPR + (1 - θ) * (1 - TNR)` identically.
-/
theorem observedPassRate_eq_mixture (cm : ConfusionMatrix)
    (hp : 0 < cm.positives) (hn : 0 < cm.negatives) :
    cm.observedPassRate =
      cm.truePassRate * cm.tpr + (1 - cm.truePassRate) * (1 - cm.tnr) := by
  unfold observedPassRate truePassRate tpr tnr positives negatives judgePositives total at *
  have hpR : (0 : Rat) < ((cm.tp + cm.fn : Nat) : Rat) := natCast_pos hp
  have hnR : (0 : Rat) < ((cm.tn + cm.fp : Nat) : Rat) := natCast_pos hn
  have htNat : 0 < cm.tp + cm.tn + cm.fp + cm.fn := by omega
  have htR : (0 : Rat) < ((cm.tp + cm.tn + cm.fp + cm.fn : Nat) : Rat) := natCast_pos htNat
  simp only [Rat.natCast_add] at *
  grind

/--
A lazy judge that always predicts Pass achieves raw accuracy equal to the
true pass prevalence (`p / (p + f)`), while having zero TNR and zero Youden's J.
-/
theorem alwaysPass_metrics (p f : Nat) (hp : 0 < p) (hf : 0 < f) :
    (alwaysPass p f).accuracy = (p : Rat) / ((p + f : Nat) : Rat) ∧
    (alwaysPass p f).tpr = 1 ∧
    (alwaysPass p f).tnr = 0 ∧
    (alwaysPass p f).youdenJ = 0 := by
  have hpR : (0 : Rat) < (p : Rat) := natCast_pos hp
  have hfR : (0 : Rat) < (f : Rat) := natCast_pos hf
  simp only [alwaysPass, accuracy, tpr, tnr, youdenJ, positives, negatives, total,
    Nat.add_zero, Nat.zero_add, Rat.natCast_add]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Concrete witness: on 90 Passes and 10 Fails, an always-Pass judge hits 90% accuracy with 0 TNR. -/
theorem alwaysPass_ninety_percent_example :
    (alwaysPass 90 10).accuracy = 9 / 10 ∧
    (alwaysPass 90 10).tnr = 0 ∧
    (alwaysPass 90 10).youdenJ = 0 := by
  simp only [alwaysPass, accuracy, tpr, tnr, youdenJ, positives, negatives, total]
  refine ⟨?_, ?_, ?_⟩ <;> grind

end ConfusionMatrix
end EvalMath
