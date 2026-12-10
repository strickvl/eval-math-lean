import EvalMath

open EvalMath
open EvalMath.ConfusionMatrix

private def fmtPct (r : Rat) : String :=
  -- Exact rational formatted alongside a rounded percentage for readability.
  let scaled := (r.num * 1000) / (r.den : Int)
  let whole := scaled / 10
  let frac := Int.natAbs (scaled % 10)
  s!"{r} (~{whole}.{frac}%)"

def main : IO Unit := do
  IO.println "eval-math-lean — verified LLM evaluation theorems (concrete witnesses)"
  IO.println "======================================================================"

  IO.println "\n1. Always-Pass judge on 90 Passes, 10 Fails:"
  let ap := alwaysPass 90 10
  IO.println s!"   accuracy = {fmtPct ap.accuracy}, TPR = {ap.tpr}, TNR = {ap.tnr}, Youden's J = {ap.youdenJ}, kappa = {cohenKappa ap}"

  IO.println "\n2. Cohen's kappa Prevalence Paradox (both 90% raw agreement, N = 100):"
  IO.println s!"   balanced (45 TP, 45 TN, 5 FP, 5 FN): accuracy = {fmtPct balanced90.accuracy}, kappa = {fmtPct (cohenKappa balanced90)}"
  IO.println s!"   skewed   (89 TP,  1 TN, 5 FP, 5 FN): accuracy = {fmtPct skewed90.accuracy}, kappa = {fmtPct (cohenKappa skewed90)}"

  IO.println "\n3. Rogan-Gladen TPR vs TNR variance dominance (equal TPR = TNR = 4/5):"
  let vTprLow := tprVarianceTerm (1 / 5) (4 / 5) (4 / 5) 50
  let vTnrLow := tnrVarianceTerm (1 / 5) (4 / 5) (4 / 5) 50
  IO.println s!"   low pass rate (theta = 20%, P = F = 50):   Var_TPR = {vTprLow}, Var_TNR = {vTnrLow} (TNR is 16x larger)"
  let vTprScarce := tprVarianceTerm (3 / 5) (4 / 5) (4 / 5) 90
  let vTnrScarce := tnrVarianceTerm (3 / 5) (4 / 5) (4 / 5) 10
  IO.println s!"   scarce fails  (theta = 60%, P = 90, F = 10): Var_TPR = {vTprScarce}, Var_TNR = {vTnrScarce} (TNR is 4x larger)"

  IO.println "\n4. Distribution shift breaks Rogan-Gladen correction:"
  let shifted := roganGladen (observedRate (4 / 5) (9 / 10) (3 / 5)) (9 / 10) (9 / 10)
  IO.println s!"   true theta = 4/5 (80%), TNR drifts 90% -> 60% in prod: corrected estimate = {fmtPct shifted} (+{fmtPct (shifted - 4 / 5)} bias)"

  IO.println "\n5. Small unlabeled CI batch (m = 30, theta = 80%, perfect test-set judge):"
  let vTotal := totalDeltaVariance (4 / 5) 1 1 50 50 30
  IO.println s!"   test-set-only bootstrap spread = 0, true finite-sample variance = {vTotal}"

  IO.println "\n6. Prediction-Powered Inference (n = 100 human labels, N = 1000 judge calls):"
  let vClass := classicalVar (1 / 4) 100
  let vBadPpi := ppiVar (1 / 4) (1 / 4) 0 100 1000 1
  let vBadPpiPp := ppiVar (1 / 4) (1 / 4) 0 100 1000 (optimalLambda (1 / 4) 0 100 1000)
  IO.println s!"   uncorrelated judge (cov = 0): classical = {vClass}, untuned PPI = {vBadPpi} (2.1x worse), PPI++ = {vBadPpiPp}"
  let lamStar := optimalLambda (1 / 4) (1 / 5) 100 1000
  let vGoodPpi := ppiVar (1 / 4) (1 / 4) (1 / 5) 100 1000 1
  let vGoodPpiPp := ppiVar (1 / 4) (1 / 4) (1 / 5) 100 1000 lamStar
  IO.println s!"   strong judge (rho = 0.80):    classical = {vClass}, untuned PPI = {vGoodPpi}, PPI++ (lambda* = {lamStar}) = {vGoodPpiPp} (beats 239 human labels)"

  IO.println "\n7. Unbiased pass@k vs naive plug-in 1 - (1 - c/n)^k:"
  IO.println s!"   n = 2, c = 1, k = 2: unbiased pass@2 = {passAtK 2 1 2}, naive = {fmtPct (naivePassAtK 2 1 2)}"
  IO.println s!"   n = 5, c = 1, k = 5: unbiased pass@5 = {passAtK 5 1 5}, naive = {fmtPct (naivePassAtK 5 1 5)}"
