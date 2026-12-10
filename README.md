# eval-math-lean

Machine-checked Lean 4 proofs for the math behind LLM evaluation: confusion matrices, Cohen's kappa, Rogan-Gladen judge bias correction, Prediction-Powered Inference (PPI and PPI++), and `pass@k`.

## What this is (even if you have never used Lean)

People have been formalizing constitutions and tax codes in Lean 4 lately. I wanted to see what happens when you try the same thing on LLM evaluation.

Most writing about LLM evals is practical engineering advice ("look at your traces", "use binary Pass/Fail"). Translating advice into a theorem prover does not prove anything. You would just make up axioms and let the compiler rubber-stamp them.

The statistics underneath LLM evals are a different story. When teams use one LLM to grade another (an "LLM as a judge") or estimate multi-try success rates (`pass@k`), they rely on real mathematical formulas and shortcuts.

Lean 4 is a programming language with a strict mathematical proof checker built into the compiler. If you try to prove a claim in Lean and skip a hidden assumption, the code simply refuses to compile. Everything in this repo uses Lean's built-in exact rational numbers (`Rat`), has zero external dependencies (no Mathlib download), builds in a few seconds, and contains no `sorry`, no custom axioms, and no `native_decide`.

## What the proof checker actually turned up

Writing these proofs out forced a handful of unwritten assumptions into the open. None of this says existing eval guides are wrong in the situations they were written for. It just pins down the exact edges where common rules of thumb stop holding.

### 1. Improving TPR does not always shrink your confidence interval the most

When an LLM judge grades production outputs, it makes false positives and false negatives, so its raw pass rate is biased. The Rogan-Gladen formula uses the judge's True Positive Rate (TPR, how often it catches real passes) and True Negative Rate (TNR, how often it catches real failures) on a human-labeled test set to back out the true pass rate.

A common rule of thumb says that improving TPR narrows your confidence interval more than improving TNR. Try proving that in Lean and the proof stalls, because the formula is symmetric when you swap Pass and Fail (`roganGladen_pass_fail_symmetry`).

At equal judge accuracy (`TPR = TNR`), TPR calibration noise beats TNR calibration noise if and only if `θ² / P > (1 - θ)² / F`, where `θ` is the true pass rate and `P` and `F` are how many passes and failures you labeled (`tprVariance_gt_tnrVariance_iff_of_eq_rates`).

- On a brand-new agent passing 20% of the time (`θ = 1/5`, `P = F = 50`, `TPR = TNR = 80%`), TNR variance is 16 times larger than TPR variance (`low_pass_rate_tnr_dominates`).
- Even at a 60% pass rate, if your test set has 90 labeled passes and only 10 labeled failures, TNR variance is still 4 times larger (`scarce_failures_tnr_dominates`).

### 2. Bootstrapping only the test set gives zero-width intervals on small batches

A popular way to build a 95% confidence interval around the Rogan-Gladen estimate (for instance, in early versions of `judgy`) is to bootstrap the human-labeled test set while holding the unlabeled pass rate `p_obs` fixed.

That is fine when you score thousands of production traces. On a small CI run of 30 traces, it hides real sampling noise. If your judge happens to get every test-set example right (`fp = 0, fn = 0`), every valid resample of the test set still has `TPR = 1` and `TNR = 1`. Every bootstrap iteration returns the exact same number, so the reported interval has width zero (`testOnly_bootstrap_zero_spread`). Meanwhile, the actual binomial variance of 30 traces at an 80% pass rate is `2/375` (a standard error of about 7.3 percentage points, `perfect_judge_small_batch_example`).

### 3. Bias correction breaks quietly under distribution shift

Rogan-Gladen exact recovery (`roganGladen_exact_recovery`) only compiles if the judge's error rates on new production traces match its error rates on the test set you calibrated it on.

Suppose your app's true pass rate is 80%, and your judge scored 90% TPR and 90% TNR on the test set. You edit a prompt, introduce a new failure mode the judge misses, and its production TNR drops to 60%. The "bias-corrected" estimate now reports 87.5% (`shift_bias_counterexample`). That is +7.5 percentage points of error while your test-set confidence interval stays narrow.

### 4. Untuned Prediction-Powered Inference can be worse than ignoring the judge

Prediction-Powered Inference (PPI) is a newer alternative to Rogan-Gladen. Instead of dividing by `TPR + TNR - 1`, you take the judge's average on `N` unlabeled traces and subtract its average error on `n` human-labeled traces. Because there is no division by judge quality, PPI stays unbiased even for a coin-flip judge where Rogan-Gladen divides by zero (`ppi_unbiased_when_roganGladen_singular`).

Variance is where untuned PPI can bite you. Standard untuned PPI (`λ = 1`) has strictly higher variance than throwing the LLM judge away and using only your human labels whenever `2 * Cov(Y, f) < (1 + n/N) * Var(f)` (`standard_ppi_worse_than_classical_iff`).

With 100 human labels and 1,000 unlabeled traces, an uncorrelated judge makes untuned PPI variance 2.1 times worse than ignoring the judge completely (`uncorrelated_judge_hurts_untuned_ppi`). Tuned PPI++ picks the variance-minimizing weight `λ* = Cov(Y, f) / ((1 + n/N) * Var(f))` (`ppi_pp_minimizes_variance`):

- For the useless judge, `λ* = 0`, so it ignores the judge and never loses to human labels alone (`ppi_pp_never_worse_than_classical`).
- For a strong judge (`ρ = 0.80`), `λ* = 8/11` cuts variance from `1/400` down to `23/22000`. That gives tighter estimates from 100 human labels than you would get from 239 human labels with no LLM judge (`strong_judge_ppi_pp_gain`).

Like Rogan-Gladen, standard PPI also relies on a shift assumption: it stays unbiased under distribution shift if and only if the judge's average error `E[f - Y]` does not change (`standard_ppi_shift_invariant_iff`).

### 5. Clipping to `[0, 1]` introduces bias near 0% and 100%

Most implementations clip corrected pass rates into `[0, 1]`. Around `θ = 1`, a symmetric unbiased error (`1 + ε` half the time, `1 - ε` half the time) averages to `1` before clipping, and drops to `1 - ε/2` after clipping (`clipping_biases_down_at_one`). The mirror image happens at `θ = 0`, pushing the mean up to `+ε/2` (`clipping_biases_up_at_zero`).

### 6. Why accuracy and Cohen's kappa both mislead on skewed traces

A lazy judge that outputs Pass for everything gets 90% accuracy on a dataset with 90 passes and 10 fails, while catching zero failures (`TNR = 0`, `Youden's J = 0`, `κ = 0`; `alwaysPass_ninety_percent_example`, `cohenKappa_alwaysPass_eq_zero`).

Cohen's kappa catches that trap, which is why teams like it. Under heavy class skew, though, kappa runs into the Prevalence Paradox (`cohenKappa_prevalence_paradox`). Two judges both agree with humans 90% of the time on 100 examples:

- On a balanced split (`45 TP, 45 TN, 5 FP, 5 FN`), `κ = 4/5` (`0.80`).
- On a skewed production split (`89 TP, 1 TN, 5 FP, 5 FN`), `κ = 16/141` (about `0.113`).

Checking TPR and TNR separately tells you what is actually happening in both cases.

### 7. Naive `pass@k` undercounts small-sample success

For code generation or multi-try agents, the unbiased estimator from `n` samples with `c` passes is `1 - C(n - c, k) / C(n, k)` (`EvalMath/PassAtK.lean` proves its `[0, 1]` bounds, `pass@1 = c / n`, and monotonicity in both `c` and `k`).

If you use the naive plug-in formula `1 - (1 - c/n)^k` instead, finite samples look worse than they are (`naivePassAtK_underestimates_examples`). With `n = 2` samples and `c = 1` pass, drawing `k = 2` samples is guaranteed to contain the pass (`pass@2 = 100%`), while the naive formula reports `3/4` (`75%`). At `n = 5, c = 1, k = 5`, true `pass@5` is `100%` and the naive formula gives `2101/3125` (about `67.2%`).

## Repo layout

| File | What is inside |
| --- | --- |
| [`EvalMath/RatOrder.lean`](EvalMath/RatOrder.lean) | Exact rational inequality and `clipUnit` helper lemmas |
| [`EvalMath/ConfusionMatrix.lean`](EvalMath/ConfusionMatrix.lean) | Binary confusion matrix (`tp, tn, fp, fn`), TPR, TNR, accuracy, Youden's J, mixture identity |
| [`EvalMath/CohenKappa.lean`](EvalMath/CohenKappa.lean) | Cohen's kappa closed form, upper bound, always-Pass theorem, Prevalence Paradox |
| [`EvalMath/RoganGladen.lean`](EvalMath/RoganGladen.lean) | Rogan-Gladen recovery, Pass/Fail symmetry, TPR vs. TNR variance boundary, shift bias, bootstrap collapse, clipping bias |
| [`EvalMath/PPI.lean`](EvalMath/PPI.lean) | Prediction-Powered Inference and PPI++ unbiasedness, shift condition, variance minimization, noisy-judge and strong-judge witnesses |
| [`EvalMath/PassAtK.lean`](EvalMath/PassAtK.lean) | Exact binomial coefficients, unbiased `pass@k` properties, naive plug-in bias witnesses |
| [`Main.lean`](Main.lean) | Small executable that prints the concrete numbers behind each theorem |

## Running it yourself

Install Lean 4 via [`elan`](https://github.com/leanprover/elan). The toolchain version is pinned in [`lean-toolchain`](lean-toolchain).

```bash
# Check every proof with Lean's kernel
lake build

# Print the concrete numerical witnesses
lake exe eval-math-lean
```

Running `lake exe eval-math-lean` prints:

```text
1. Always-Pass judge on 90 Passes, 10 Fails:
   accuracy = 9/10 (~90.0%), TPR = 1, TNR = 0, Youden's J = 0, kappa = 0

2. Cohen's kappa Prevalence Paradox (both 90% raw agreement, N = 100):
   balanced (45 TP, 45 TN, 5 FP, 5 FN): accuracy = 9/10 (~90.0%), kappa = 4/5 (~80.0%)
   skewed   (89 TP,  1 TN, 5 FP, 5 FN): accuracy = 9/10 (~90.0%), kappa = 16/141 (~11.3%)

3. Rogan-Gladen TPR vs TNR variance dominance (equal TPR = TNR = 4/5):
   low pass rate (theta = 20%, P = F = 50):   Var_TPR = 2/5625, Var_TNR = 32/5625 (TNR is 16x larger)
   scarce fails  (theta = 60%, P = 90, F = 10): Var_TPR = 2/1125, Var_TNR = 8/1125 (TNR is 4x larger)

4. Distribution shift breaks Rogan-Gladen correction:
   true theta = 4/5 (80%), TNR drifts 90% -> 60% in prod: corrected estimate = 7/8 (~87.5%) (+3/40 (~7.5%) bias)

5. Small unlabeled CI batch (m = 30, theta = 80%, perfect test-set judge):
   test-set-only bootstrap spread = 0, true finite-sample variance = 2/375

6. Prediction-Powered Inference (n = 100 human labels, N = 1000 judge calls):
   uncorrelated judge (cov = 0): classical = 1/400, untuned PPI = 21/4000 (2.1x worse), PPI++ = 1/400
   strong judge (rho = 0.80):    classical = 1/400, untuned PPI = 1/800, PPI++ (lambda* = 8/11) = 23/22000 (beats 239 human labels)

7. Unbiased pass@k vs naive plug-in 1 - (1 - c/n)^k:
   n = 2, c = 1, k = 2: unbiased pass@2 = 1, naive = 3/4 (~75.0%)
   n = 5, c = 1, k = 5: unbiased pass@5 = 1, naive = 2101/3125 (~67.2%)
```

## References

- W. J. Rogan and B. Gladen (1978), *Estimating Prevalence from the Results of a Screening Test*, American Journal of Epidemiology 107(1):71-76.
- J. Cohen (1960), *A Coefficient of Agreement for Nominal Scales*, Educational and Psychological Measurement 20(1):37-46.
- A. N. Angelopoulos, S. Bates, C. Fannjiang, M. I. Jordan, and T. Zrnic (2023), *Prediction-Powered Inference*, Science 382(6671):669-674, and *PPI++: Efficient Prediction-Powered Inference* (arXiv:2311.01453).
- M. Chen et al. (2021), *Evaluating Large Language Models Trained on Code* (`pass@k` estimator).
- Practical LLM-as-a-Judge calibration workflows by Hamel Husain and Shreya Shankar ([`hamel.dev`](https://hamel.dev), [`ai-evals-course/judgy`](https://github.com/ai-evals-course/judgy)).
