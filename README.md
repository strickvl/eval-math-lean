# eval-math-lean

Zero-dependency Lean 4 formalization of core LLM evaluation mathematics: confusion-matrix metrics, Cohen's kappa, Rogan-Gladen bias correction for imperfect LLM judges, and unbiased `pass@k`.

All proofs run over Lean 4's built-in exact rationals (`Rat`), compile in a few seconds with `lake build`, and contain zero `sorry`, zero custom `axiom`, and zero `native_decide`.

## Why formalize LLM eval math in Lean 4?

Most LLM evaluation guidance is engineering advice ("look at your data", "start with binary Pass/Fail"). Translating prose advice into Lean proves nothing.

The statistical formulas behind LLM-as-a-Judge calibration and benchmark scoring are different. When you ask Lean's kernel to prove a rule of thumb, the proof refuses to compile until every hidden assumption is written down explicitly. Doing that on standard judge-calibration formulas surfaces exact boundaries and concrete edge cases that prose summaries often gloss over:

1. **When does improving TPR beat improving TNR?**
   The Rogan-Gladen estimator is symmetric if you swap Pass and Fail (`roganGladen_pass_fail_symmetry`). At equal judge accuracy (`TPR = TNR`), TPR calibration noise dominates TNR calibration noise **if and only if** `θ² / P > (1 - θ)² / F`, where `θ` is the true pass rate and `P, F` are the numbers of labeled passes and fails (`tprVariance_gt_tnrVariance_iff_of_eq_rates`).
   - For a new agent passing only 20% of the time (`θ = 1/5`, `P = F = 50`, `TPR = TNR = 4/5`), **TNR variance is 16× larger than TPR variance** (`low_pass_rate_tnr_dominates`).
   - Even when `θ = 60%`, if your test set has 90 labeled passes and only 10 labeled fails, **TNR variance is still 4× larger than TPR variance** (`scarce_failures_tnr_dominates`).

2. **Test-set-only bootstrapping collapses on small unlabeled batches.**
   When a judge scores perfectly on the human-labeled test set (`fp = 0, fn = 0`), every valid test-set resample has `TPR* = 1` and `TNR* = 1`. A bootstrap that resamples only the test set returns the exact same value (`p_obs`) on every iteration, giving a zero-width confidence interval (`testOnly_bootstrap_zero_spread`) — even on a 30-trace CI batch whose true binomial variance is `θ(1 - θ) / m > 0` (`perfect_judge_unlabeled_variance_pos`).

3. **Distribution shift breaks bias correction silently.**
   Exact recovery (`roganGladen_exact_recovery`) requires the judge's production error rates `(TPR_prod, TNR_prod)` to match its test-set rates `(TPR_test, TNR_test)`. If a prompt change introduces a new failure mode that drops `TNR_prod` from `90%` to `60%` at true pass rate `80%`, the "bias-corrected" estimate reports `87.5%` — `+7.5` percentage points of hidden bias (`shift_bias_counterexample`).

4. **Clipping to `[0, 1]` introduces strict boundary bias.**
   A symmetric unbiased perturbation `1 ± ε` around `θ = 1` has unclipped expectation `1`, but clipping to `[0, 1]` pulls the expectation strictly down to `1 - ε / 2` (`clipping_biases_down_at_one`), and symmetrically up to `+ε / 2` at `θ = 0` (`clipping_biases_up_at_zero`).

5. **Cohen's kappa collapses under class skew (Prevalence Paradox).**
   Two judges both achieve **90% raw agreement** on 100 traces (`balanced90` vs. `skewed90`), yet Cohen's kappa drops from `4/5` (`0.80`) on a balanced split to `16/141` (`≈ 0.113`) on a skewed split (`cohenKappa_prevalence_paradox`). Meanwhile, a trivial always-Pass judge hits `90%` raw accuracy at 90% prevalence while scoring `TNR = 0`, `Youden's J = 0`, and `κ = 0` (`alwaysPass_ninety_percent_example`, `cohenKappa_alwaysPass_eq_zero`).

6. **Naive plug-in `pass@k` underestimates finite-sample success.**
   Proves bounds, `pass@1 = c / n`, and monotonicity in both `c` and `k` for the hypergeometric unbiased estimator `1 - C(n - c, k) / C(n, k)` (`EvalMath/PassAtK.lean`), plus concrete gaps against the biased plug-in formula `1 - (1 - c/n)^k` (e.g., `100%` vs. `75%` at `n = 2, c = 1, k = 2`, and `100%` vs. `≈ 67.2%` at `n = 5, c = 1, k = 5`).

## Module Map

| Module | Contents | Key Theorems |
| --- | --- | --- |
| [`EvalMath/RatOrder.lean`](EvalMath/RatOrder.lean) | Exact rational inequality and `clipUnit` lemmas | `clipUnit_of_mem_unit`, `div_lt_div_cross`, `div_div_div_cancel_right` |
| [`EvalMath/ConfusionMatrix.lean`](EvalMath/ConfusionMatrix.lean) | Binary confusion matrix (`tp, tn, fp, fn`), `TPR`, `TNR`, `Youden's J` | `observedPassRate_eq_mixture`, `alwaysPass_metrics`, `alwaysPass_ninety_percent_example` |
| [`EvalMath/CohenKappa.lean`](EvalMath/CohenKappa.lean) | Chance-corrected agreement `κ = (p_o - p_e) / (1 - p_e)` | `cohenKappa_closed_form`, `cohenKappa_eq_one_iff`, `cohenKappa_alwaysPass_eq_zero`, `cohenKappa_prevalence_paradox` |
| [`EvalMath/RoganGladen.lean`](EvalMath/RoganGladen.lean) | Rogan-Gladen correction, sensitivity, delta-method variance, shift, bootstrap collapse, clipping bias | `roganGladen_exact_recovery`, `roganGladen_pass_fail_symmetry`, `sensitivityTPR_gt_sensitivityTNR_iff`, `tprVariance_gt_tnrVariance_iff_of_eq_rates`, `shift_bias_exact`, `testOnly_bootstrap_zero_spread`, `perfect_judge_unlabeled_variance_pos`, `clipping_biases_down_at_one` |
| [`EvalMath/PassAtK.lean`](EvalMath/PassAtK.lean) | Hypergeometric `pass@k` vs. naive plug-in | `passAtK_one_eq_rate`, `passAtK_bounds`, `passAtK_mono_c`, `passAtK_mono_k`, `naivePassAtK_underestimates_examples` |
| [`Main.lean`](Main.lean) | Executable printing concrete numerical witnesses | `lake exe eval-math-lean` |

## Build and Verify

Requires Lean 4 via [`elan`](https://github.com/leanprover/elan) (toolchain pinned in [`lean-toolchain`](lean-toolchain)).

```bash
# Build and kernel-check every proof (no external dependencies)
lake build

# Run the concrete numerical witness demo
lake exe eval-math-lean
```

## References

- W. J. Rogan and B. Gladen (1978), *Estimating Prevalence from the Results of a Screening Test*, American Journal of Epidemiology 107(1):71–76.
- J. Cohen (1960), *A Coefficient of Agreement for Nominal Scales*, Educational and Psychological Measurement 20(1):37–46.
- M. Chen et al. (2021), *Evaluating Large Language Models Trained on Code* (`pass@k` estimator).
- Practical LLM-as-a-Judge calibration workflows popularized by Hamel Husain and Shreya Shankar ([`hamel.dev`](https://hamel.dev), [`ai-evals-course/judgy`](https://github.com/ai-evals-course/judgy)).
