# Submitting this formalization to AFTS — step by step

AFTS ("Archive of Formalized Time Scales") is an overlay archive. You keep the formalization in
**your own public GitHub repository**. AFTS only lists it in `papers.yml` once its CI gate passes.
The gate (`scripts/verify_submission.py` in `timescales-lean/TimeScales`) checks:

1. every required metadata field is present (`id, title, authors, status, paper_url, repo_url,
   commit, blueprint_url, doi, code_license, text_license, notes`);
2. your repository clones at the pinned commit;
3. your Lake config depends on `timescales-lean/TimeScales`;
4. `lake exe cache get && lake build` succeeds;
5. there is no `sorry`, `admit`, or `axiom` in your sources, and `scripts/audit_axioms.lean`
   reports only `propext`, `Classical.choice`, and `Quot.sound`;
6. `blueprint_url` returns HTTP 200.

## Step 0: decisions (only you can make these)

- [ ] GitHub account or organization that will own `hilger-polar-lean`.
- [x] Name for the `Copyright` / `Authors:` headers: John M. Davis.
- [ ] If you are not one of the paper's authors, tell Jackson, Davis, and Poulsen. The submission
      form asks you to confirm copyright and opt-in.
- [ ] Scope (see "Scope" below). The proposed scope is the default.

## Step 1: local toolchain

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
```

Then, in this folder:

```bash
lake update
```

```bash
lake exe cache get
```

```bash
lake build
```

`lake update` writes `lake-manifest.json`, which pins the exact TimeScales, ErgodicPlane, and
Mathlib commits. **Commit that file.**

At first the build succeeds with `declaration uses 'sorry'` warnings (21 placeholders). If it
fails with a TimeScales version conflict from ErgodicPlane, see "Fallback" below.

## Step 2: fix the statements before proving anything

Read each statement in `HilgerPolar/*.lean` against the paper. Fix any that don't compile or say
the wrong thing *before* writing proofs. The statements are the part a referee actually reads.
Keep `blueprint/src/content.tex` in sync, and regenerate `blueprint/lean_decls` and
`scripts/audit_axioms.lean` if you rename anything.

## Step 3: prove, in dependency order

1. `Polar.lean`: `polar_re`, `polar_im`, `one_add_mul_polar`, `hasDerivAt_polar` (routine
   `simp [polar, circleMap]` / `ring` / `HasDerivAt.const_mul`). Then `hilgerRe_polar`,
   `hilgerIm_polar` (use `ErgodicPlane.hilgerRe_of_ne_zero`, `localFreq_of_ne_zero`,
   `Complex.arg_real_mul`, `Complex.arg_exp_mul_I`-style lemmas). Then `hilgerRe_eq_iff`,
   `setOf_hilgerRe_eq`.
2. `Shift.lean`: a few lines from `TimeScale.deltaExp_sigma` (proof plan in the file).
3. `Inversion.lean`: the `hℤ` exponential (copy the induction in
   `TimeScale.integers_deltaExp_const`), then the kernel (`circleIntegral.integral_sub_zpow_of_ne`,
   `circleIntegral.integral_sub_inv_of_mem_ball`), then the change of variables
   (`intervalIntegral.integral_comp_mul_right`, `Function.Periodic.intervalIntegral_add_eq`), then
   swap sum and integral (`intervalIntegral.hasSum_integral_of_dominated_convergence` with a
   geometric bound). This file is the main effort.
4. `ExamplePab.lean`: real analysis with `Real.exp`/`Real.log`. The last theorem needs the minimum
   of `w ↦ w e^w` (at `w = -1`) and the intermediate value theorem.

Each time a theorem becomes sorry-free, add `\leanok` to its blueprint entry.

## Step 4: publish the repository and its pages

1. Create the empty public GitHub repo `John-M-Davis-Baylor/hilger-polar-lean`, replace
   `John-M-Davis-Baylor` everywhere (`grep -rn John-M-Davis-Baylor .`), then push.
2. Settings → Pages → Source: **GitHub Actions**. The workflow `.github/workflows/ci-pages.yml`
   builds, audits, and deploys `/blueprint/` and `/docs/`.
3. Add the repository topic **`timescales-lean`** to appear in AFTS "Active Community Projects".
4. Optional: link the repo to Zenodo and cut a release to get a DOI. Otherwise use `TBD`.

## Step 5: final local check (same check the archive runs)

From a checkout of `timescales-lean/TimeScales`, with your entry pasted into `papers.yml`:

```bash
python3 scripts/verify_submission.py --papers papers.yml --paper-id AFTS-2026-007 --local-repo ../hilger-polar-lean --skip-http
```

## Step 6: submit

Either:

- open the issue form
  https://github.com/timescales-lean/TimeScales/issues/new?template=submit-paper.yml
  and copy the fields from `submission/papers-entry.yml`; or
- fork `timescales-lean/TimeScales`, append `submission/papers-entry.yml` to `papers.yml`, and
  open a PR. The "AFTS Submission Verification Gate" workflow comments its report on the PR.

Use the **full 40-character SHA** of the commit you want archived (`git rev-parse HEAD`), and
fill in `notes` with the formalization findings (listed below).

## Scope

| Paper | Formalized as | Status |
| --- | --- | --- |
| §1 Hilger Re/Im, decomposition | reused from AFTS-2026-001 | done upstream |
| (2.1) polar form | general `h > 0` | proved |
| (2.2) shift identity | any time scale, right-scattered `t` | proved |
| (2.3)–(2.7) inversion | discrete `T` with graininess at least `m > 0`, circle `Re_m(z) = R`; also `T = hℤ` separately | proved |
| Example 2.1 | algebra of the ROC curve and connectedness of the ROC; that the curve bounds the ROC is taken from [13] | proved |

## Findings so far (for the `notes` field)

1. **Scope of the inversion argument.** The change of variables fixes one graininess `μ`. For
   non-constant `μ`, the circle `Re_{μ(t)}(z) = R` need not enclose the poles `-1/μ(s)` of
   `e_z(t, σ(x))`, and it is not the ergodic contour `Re_m(z) = c` of [13]. The argument as
   written is rigorous on `hℤ`. With the circle for a lower bound `m` of the graininess it holds on
   every discrete `T`, and (2.7) gets the factor `(1 + m z_p)/(1 + μ(t) z_p)`
   (`DiscreteInversion.lean`).
2. **Kernel for `x > t`.** `e_z(t, σ(x))` is not analytic inside the contour: it has a pole of
   order ≥ 2 at `-1/μ`. The integral is still 0 because the residue is 0.
3. **Orientation.** With `1/(2πi)`, (2.3) holds counterclockwise, which is how the paper's own
   parametrization runs. The text says "clockwise".
4. **Typo in Example 2.1.** The denominator `(1+bx)² + (1+by)²` should be `(1+bx)² + (by)²`.
5. **Lambert W.** Mathlib has no Lambert W, so (2.9)-based formulas are stated through
   `v e^v = w`.
6. **"The ROC becomes disconnected."** The ROC on `P_{a,b}` is always connected
   (`isPreconnected_roc`). Below the threshold in `c`, its boundary and its complement disconnect.
7. **Sign in Example 2.1.** In the solutions for `R`, `-b W₀(±…)` should be `±b W₀(±…)`. With the
   printed sign the positive argument gives `R = -c - 2/b`, not `R = c`.

## Fallback: TimeScales version conflict

`ergodic-plane-lean` was built against an older TimeScales commit. If `lake build` fails inside
`ErgodicPlane`, either pin TimeScales in `lakefile.toml` to the `rev` in ErgodicPlane's
`lake-manifest.json`, or drop the `ErgodicPlane` requirement. In the second case, copy
`hilgerPlane`, `cylinderInv`, `localGrowthRate`, `localFreq`, `hilgerRe`, and `hilgerIm` (about
60 lines, Apache-2.0, with attribution) into `HilgerPolar/HilgerPlane.lean`.
