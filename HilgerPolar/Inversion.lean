/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import TimeScales.Examples
public import HilgerPolar.Shift

/-!
# Inversion of the Laplace transform via the polar form (eqs. (2.3)–(2.7))

We formalize the inversion argument of §2 on the uniform time scale `T = hℤ` (`h > 0`); see
`HilgerPolar.DiscreteInversion` for discrete time scales in general. On `hℤ`
the contour `Re_μ(z) = c` is the Hilger circle `|1 + h z| = 1 + h R` and every step of the
paper's argument is rigorous.

## Main definitions

* `HilgerPolar.laplaceH h f z`: the series `∑_{k ≥ 0} h (1 + h z)^{-(k+1)} f(k h)`. By
  `HilgerPolar.hasLaplaceH_laplaceH` it is the Bohner–Peterson Laplace transform (1.1) on `hℤ`,
  `L{f}(z) = ∫_0^∞ e_{⊖z}(σ(t), 0) f(t) Δt`.
* `HilgerPolar.HasLaplaceH hh f z X`: the improper delta integral (1.1) on `hℤ` converges to `X`.
* `HilgerPolar.HasExpOrder h c f`: `‖f(k h)‖ ≤ C (1 + h c)^k`.

## Main results

* `HilgerPolar.hIntegers_deltaExp_const_zpow`: `e_z(h n, h m) = (1 + h z)^(n - m)` on `hℤ`.
* `HilgerPolar.hIntegers_deltaExp_circleMinus_sigma`: the Laplace kernel `e_{⊖z}(σ(hk), 0)`.
* `HilgerPolar.circleIntegral_one_add_mul_zpow` (**eq. (2.6)**, the kernel computation).
* `HilgerPolar.circleIntegral_eq_integral_polar`: the change of variables `z = z_p(R, ω)`
  that turns the contour integral into a real integral (§2, p. 423).
* `HilgerPolar.laplaceH_inversion_contour` (**eq. (2.3)**).
* `HilgerPolar.laplaceH_inversion_polar` (**eq. (2.7)**), where the shift `σ(t)` appears.
* `HilgerPolar.hasLaplaceH_laplaceH` (**eq. (1.1)**): the series is the improper delta integral.
* `HilgerPolar.inversion_contour`, `HilgerPolar.inversion_polar`: (2.3) and (2.7) stated with the
  delta integral (1.1) and the time scale exponential `e_z`.

## Notes on the paper

* Mathlib's `∮ z in C(c, r)` is counterclockwise. With that orientation (2.3) holds with the
  factor `1/(2πi)`; the paper says "clockwise", which would flip the sign.
* For `x > t` the paper justifies `∮ e_z(t, σ(x)) dz = 0` by analyticity inside the contour.
  But `e_z(t, σ(x)) = (1 + h z)^{-(x - t)/h - 1}` has a pole at `-1/h`, inside the contour.
  The integral still vanishes because the exponent is `≤ -2` (zero residue), which is exactly
  `circleIntegral.integral_sub_zpow_of_ne`.
-/

@[expose] public section

open Complex Set Filter MeasureTheory TimeScale Topology

namespace HilgerPolar

variable {h : ℝ}

private lemma isRegressive_hIntegers_const (hh : 0 < h) {z : ℂ} (hz : 1 + (h : ℂ) * z ≠ 0) :
    (hIntegers h hh).IsRegressive (fun _ ↦ z) := by
  rw [isRegressive_const_iff]
  rintro t ⟨⟨j, rfl⟩, _⟩
  simpa [mu_hIntegers, Complex.real_smul] using hz

/-- On `hℤ`, `e_z(h n, h m) = (1 + h z)^(n - m)`
(generalizes `TimeScale.integers_deltaExp_const_zpow`). -/
theorem hIntegers_deltaExp_const_zpow (hh : 0 < h) {z : ℂ} (hz : 1 + (h : ℂ) * z ≠ 0)
    (m n : ℤ) :
    (hIntegers h hh).deltaExp (fun _ ↦ z) (h * n) (h * m) = (1 + (h : ℂ) * z) ^ (n - m) := by
  set T := hIntegers h hh
  have hreg : T.IsRegressive (fun _ ↦ z) := isRegressive_hIntegers_const hh hz
  have hmem : ∀ k : ℤ, h * (k : ℝ) ∈ T := fun k ↦ mul_intCast_mem_hIntegers hh k
  have hnat : ∀ (m : ℤ) (d : ℕ),
      T.deltaExp (fun _ ↦ z) (h * ((m + d : ℤ) : ℝ)) (h * m) = (1 + (h : ℂ) * z) ^ d := by
    intro m d
    induction d with
    | zero => simp
    | succ k ih =>
      have hσ : h * ((m + (k + 1 : ℕ) : ℤ) : ℝ) = T.σ (h * ((m + k : ℤ) : ℝ)) := by
        rw [sigma_hIntegers]; push_cast; ring
      rw [hσ, T.deltaExp_sigma hreg (hmem _) (hmem m), mu_hIntegers, ih, pow_succ',
        Complex.real_smul]
  rcases le_total m n with hmn | hnm
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = m + d := ⟨(n - m).toNat, by omega⟩
    rw [hnat, show m + (d : ℤ) - m = d by ring, zpow_natCast]
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = n + d := ⟨(m - n).toNat, by omega⟩
    rw [← T.deltaExp_inv, hnat, show n - (n + (d : ℤ)) = -d by ring, zpow_neg, zpow_natCast]

/-- The Laplace kernel on `hℤ`: `e_{⊖z}(σ(h k), 0) = (1 + h z)^{-(k+1)}`. -/
theorem hIntegers_deltaExp_circleMinus_sigma (hh : 0 < h) {z : ℂ} (hz : 1 + (h : ℂ) * z ≠ 0)
    (k : ℕ) :
    (hIntegers h hh).deltaExp ((hIntegers h hh).circleMinus (fun _ ↦ z))
        ((hIntegers h hh).σ (h * (k : ℤ))) 0 =
      (1 + (h : ℂ) * z) ^ (-((k : ℤ) + 1)) := by
  set T := hIntegers h hh
  have hreg : T.IsRegressive (fun _ ↦ z) := isRegressive_hIntegers_const hh hz
  have hσ : T.σ (h * ((k : ℤ) : ℝ)) = h * (((k : ℤ) + 1 : ℤ) : ℝ) := by
    rw [sigma_hIntegers]; push_cast; ring
  have h0 : (0 : ℝ) ∈ T := by simpa using mul_intCast_mem_hIntegers hh 0
  have hexp := hIntegers_deltaExp_const_zpow hh hz 0 ((k : ℤ) + 1)
  simp only [Int.cast_zero, mul_zero, sub_zero] at hexp
  rw [T.deltaExp_circleMinus hreg (by rw [hσ]; exact mul_intCast_mem_hIntegers hh _) h0, hσ,
    hexp, zpow_neg]

/-- The Laplace transform on `hℤ` as a series, with `f k` standing for `f(k h)`. It equals the
delta integral (1.1) by `hasLaplaceH_laplaceH`. -/
noncomputable def laplaceH (h : ℝ) (f : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, (h : ℂ) * (1 + (h : ℂ) * z) ^ (-((k : ℤ) + 1)) * f k

/-- `f` is of exponential order `c` on `hℤ`. -/
def HasExpOrder (h c : ℝ) (f : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ k : ℕ, ‖f k‖ ≤ C * (1 + h * c) ^ k

/-- **Eq. (2.6), the kernel.** On the Hilger circle `Re_h(z) = R` (`R > -1/h`),
`∮ (1 + h z)^m dz = 2πi/h` if `m = -1` and `0` otherwise. For `m ≤ -2` the integrand has a pole
inside the contour; the integral vanishes because the residue is zero. -/
theorem circleIntegral_one_add_mul_zpow (hh : 0 < h) {R : ℝ} (hR : -h⁻¹ < R) (m : ℤ) :
    (∮ z in C(-(h : ℂ)⁻¹, R + h⁻¹), (1 + (h : ℂ) * z) ^ m) =
      if m = -1 then 2 * Real.pi * I / h else 0 := by
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hr : 0 < R + h⁻¹ := by linarith
  have hfun : (fun z : ℂ ↦ (1 + (h : ℂ) * z) ^ m) =
      fun z ↦ (h : ℂ) ^ m * (z - -(h : ℂ)⁻¹) ^ m := by
    funext z
    rw [← mul_zpow]
    congr 1
    field_simp
    ring
  rw [hfun, circleIntegral.integral_const_mul]
  split_ifs with hm
  · subst hm
    simp only [zpow_neg_one]
    rw [circleIntegral.integral_sub_inv_of_mem_ball (Metric.mem_ball_self hr)]
    field_simp
  · rw [circleIntegral.integral_sub_zpow_of_ne hm, mul_zero]

/-- **Change of variables `z = z_p(R, ω)` (§2, p. 423).** With `dz_p = i(1 + hR)e^{iωh} dω`,
the contour integral over `Re_h(z) = R` becomes a real integral over `ω ∈ [-π/h, π/h]`. -/
theorem circleIntegral_eq_integral_polar (hh : 0 < h) (R : ℝ) (g : ℂ → ℂ) :
    (∮ z in C(-(h : ℂ)⁻¹, R + h⁻¹), g z) =
      ∫ ω in -(Real.pi / h)..(Real.pi / h),
        I * ((1 + h * R : ℝ) : ℂ) * exp ((ω * h : ℝ) * I) * g (polar h R ω) := by
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  set F : ℝ → ℂ := fun θ ↦ deriv (circleMap (-(h : ℂ)⁻¹) (R + h⁻¹)) θ •
    g (circleMap (-(h : ℂ)⁻¹) (R + h⁻¹) θ) with hF
  have hper : Function.Periodic F (2 * Real.pi) := by
    intro θ
    simp only [hF, deriv_circleMap, periodic_circleMap _ _ θ]
  have h1 : (∮ z in C(-(h : ℂ)⁻¹, R + h⁻¹), g z) = ∫ θ in (-Real.pi)..Real.pi, F θ := by
    change (∫ θ in (0 : ℝ)..2 * Real.pi, F θ) = _
    have := hper.intervalIntegral_add_eq 0 (-Real.pi)
    rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at this
    exact this
  have h2 : (∫ ω in -(Real.pi / h)..(Real.pi / h), F (ω * h)) =
      h⁻¹ • ∫ θ in (-Real.pi)..Real.pi, F θ := by
    rw [intervalIntegral.integral_comp_mul_right F hh.ne']
    congr 2 <;> field_simp
  have h3 : (fun ω : ℝ ↦ I * ((1 + h * R : ℝ) : ℂ) * exp ((ω * h : ℝ) * I) * g (polar h R ω)) =
      fun ω ↦ (h : ℂ) * F (ω * h) := by
    funext ω
    simp only [hF, deriv_circleMap, polar, circleMap, zero_add, smul_eq_mul]
    push_cast
    field_simp
    ring
  rw [h3, intervalIntegral.integral_const_mul, h2, h1, Complex.real_smul]
  push_cast
  field_simp

/-- `∫_{-π/h}^{π/h} e^{i j h ω} dω = 2π/h` if `j = 0`, and `0` otherwise. -/
private lemma integral_exp_int_mul (hh : 0 < h) (j : ℤ) :
    (∫ ω in -(Real.pi / h)..(Real.pi / h), exp ((j : ℂ) * h * I * ω)) =
      if j = 0 then (2 * Real.pi / h : ℂ) else 0 := by
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  split_ifs with hj
  · subst hj
    simp
    ring
  · have hc : (j : ℂ) * h * I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by exact_mod_cast hj) hhC) I_ne_zero
    rw [integral_exp_mul_complex hc]
    have : cexp ((j : ℂ) * h * I * ((Real.pi / h : ℝ) : ℂ)) =
        cexp ((j : ℂ) * h * I * ((-(Real.pi / h) : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨j, ?_⟩
      push_cast
      field_simp
      ring
    rw [this, sub_self, zero_div]

/-- The core computation behind (2.3) and (2.7):
`∫_{-π/h}^{π/h} (1 + h z_p)^{n+1} L{f}(z_p) dω = 2π f(nh)`. -/
private theorem integral_inversion_polar (hh : 0 < h) {c R : ℝ} (hc : -h⁻¹ < c) (hcR : c < R)
    {f : ℕ → ℂ} (hf : HasExpOrder h c f) (n : ℕ) :
    (∫ ω in -(Real.pi / h)..(Real.pi / h),
        (1 + (h : ℂ) * polar h R ω) ^ (n + 1) * laplaceH h f (polar h R ω)) =
      2 * Real.pi * f n := by
  obtain ⟨C, hC⟩ := hf
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hq : 0 < 1 + h * R := one_add_mul_pos_of_gt hh (hc.trans hcR)
  have hqc : 0 < 1 + h * c := one_add_mul_pos_of_gt hh hc
  have hlt : 1 + h * c < 1 + h * R := by nlinarith
  set q : ℝ := 1 + h * R with hq_def
  set r : ℝ := (1 + h * c) / q with hr_def
  have hr0 : 0 ≤ r := (div_pos hqc hq).le
  have hr1 : r < 1 := (div_lt_one hq).mpr hlt
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  -- The `k`-th term of `(1 + h z_p)^{n+1} L{f}(z_p)`, in closed form.
  set G : ℕ → ℝ → ℂ := fun k ω ↦
    (h : ℂ) * f k * (q : ℂ) ^ ((n : ℤ) - k) * exp ((((n : ℤ) - k : ℤ) : ℂ) * h * I * ω) with hG
  have hterm : ∀ (k : ℕ) (ω : ℝ), (1 + (h : ℂ) * polar h R ω) ^ (n + 1) *
      ((h : ℂ) * (1 + (h : ℂ) * polar h R ω) ^ (-((k : ℤ) + 1)) * f k) = G k ω := by
    intro k ω
    rw [one_add_mul_polar hh.ne']
    set e := cexp (((ω * h : ℝ) : ℂ) * I)
    have hqe : (q : ℂ) * e ≠ 0 := mul_ne_zero hqC (Complex.exp_ne_zero _)
    have step : ((q : ℂ) * e) ^ (n + 1) * ((h : ℂ) * ((q : ℂ) * e) ^ (-((k : ℤ) + 1)) * f k) =
        (h : ℂ) * f k * ((q : ℂ) * e) ^ ((n : ℤ) - k) := by
      rw [← zpow_natCast, show (n : ℤ) - k = ((n + 1 : ℕ) : ℤ) + (-((k : ℤ) + 1)) by
        push_cast; ring, zpow_add₀ hqe]
      ring
    rw [step, mul_zpow, ← Complex.exp_int_mul]
    have : cexp ((((n : ℤ) - k : ℤ) : ℂ) * (((ω * h : ℝ) : ℂ) * I)) =
        cexp ((((n : ℤ) - k : ℤ) : ℂ) * h * I * ω) := by
      congr 1; push_cast; ring
    rw [this, hG]
    ring
  -- A summable bound, uniform in `ω`.
  set B : ℕ → ℝ := fun k ↦ h * C * q ^ n * r ^ k with hB_def
  have hB : Summable B := (summable_geometric_of_lt_one hr0 hr1).mul_left (h * C * q ^ n)
  have hnormG : ∀ k ω, ‖G k ω‖ ≤ B k := by
    intro k ω
    have hzp : ‖(q : ℂ) ^ ((n : ℤ) - k)‖ = q ^ n * (q ^ k)⁻¹ := by
      rw [norm_zpow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq, zpow_sub₀ hq.ne',
        zpow_natCast, zpow_natCast, div_eq_mul_inv]
    have hexp : ‖cexp ((((n : ℤ) - k : ℤ) : ℂ) * h * I * ω)‖ = 1 := by
      rw [show (((n : ℤ) - k : ℤ) : ℂ) * h * I * ω = ((((n : ℤ) - k) * h * ω : ℝ) : ℂ) * I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hG, norm_mul, norm_mul, norm_mul, hzp, hexp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hh, mul_one]
    simp only [hB_def, hr_def, div_pow]
    rw [show h * C * q ^ n * ((1 + h * c) ^ k / q ^ k) =
        h * (C * (1 + h * c) ^ k) * (q ^ n * (q ^ k)⁻¹) by rw [div_eq_mul_inv]; ring]
    have hk := hC k
    have hpos : 0 ≤ q ^ n * (q ^ k)⁻¹ := by positivity
    gcongr
  -- Pointwise, the series of `G` sums to the integrand.
  have hlim : ∀ ω, HasSum (fun k ↦ G k ω)
      ((1 + (h : ℂ) * polar h R ω) ^ (n + 1) * laplaceH h f (polar h R ω)) := by
    intro ω
    have hs : Summable (fun k ↦ G k ω) := Summable.of_norm_bounded hB (fun k ↦ hnormG k ω)
    convert hs.hasSum using 1
    rw [laplaceH, ← tsum_mul_left]
    exact tsum_congr (fun k ↦ hterm k ω)
  -- Each `G k` integrates to `2π f(nh)` if `k = n`, else `0`.
  have hint : ∀ k, (∫ ω in -(Real.pi / h)..(Real.pi / h), G k ω) =
      if k = n then 2 * Real.pi * f n else 0 := by
    intro k
    simp only [hG]
    rw [intervalIntegral.integral_const_mul, integral_exp_int_mul hh]
    by_cases hk : k = n
    · subst hk
      simp
      field_simp
    · have : (n : ℤ) - k ≠ 0 := by omega
      simp [this, hk]
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := MeasureTheory.volume) (a := -(Real.pi / h)) (b := Real.pi / h) (F := G)
    (f := fun ω ↦ (1 + (h : ℂ) * polar h R ω) ^ (n + 1) * laplaceH h f (polar h R ω))
    (fun k _ ↦ B k)
    (fun k ↦ Continuous.aestronglyMeasurable (by rw [hG]; fun_prop))
    (fun k ↦ Filter.Eventually.of_forall (fun ω _ ↦ hnormG k ω))
    (Filter.Eventually.of_forall (fun _ _ ↦ hB))
    intervalIntegrable_const
    (Filter.Eventually.of_forall (fun ω _ ↦ hlim ω))
  have h2 : HasSum (fun k ↦ ∫ ω in -(Real.pi / h)..(Real.pi / h), G k ω)
      (2 * Real.pi * f n) := by
    simp_rw [hint]
    exact hasSum_ite_eq n _
  exact hsum.unique h2

/-- **Eq. (2.3), inversion as a contour integral.** For `f` of exponential order `c` and any
`R > c`, `f(n h) = (1/2πi) ∮_{Re_h(z) = R} e_z(n h, 0) L{f}(z) dz`. -/
theorem laplaceH_inversion_contour (hh : 0 < h) {c R : ℝ} (hc : -h⁻¹ < c) (hcR : c < R)
    {f : ℕ → ℂ} (hf : HasExpOrder h c f) (n : ℕ) :
    (2 * Real.pi * I)⁻¹ *
        (∮ z in C(-(h : ℂ)⁻¹, R + h⁻¹), (1 + (h : ℂ) * z) ^ n * laplaceH h f z) = f n := by
  have hcov := circleIntegral_eq_integral_polar hh R
    (fun z ↦ (1 + (h : ℂ) * z) ^ n * laplaceH h f z)
  have hfun : (fun ω : ℝ ↦ I * ((1 + h * R : ℝ) : ℂ) * cexp ((ω * h : ℝ) * I) *
      ((1 + (h : ℂ) * polar h R ω) ^ n * laplaceH h f (polar h R ω))) =
      fun ω ↦ I * ((1 + (h : ℂ) * polar h R ω) ^ (n + 1) * laplaceH h f (polar h R ω)) := by
    funext ω
    rw [one_add_mul_polar hh.ne']
    ring
  rw [hcov, hfun, intervalIntegral.integral_const_mul,
    integral_inversion_polar hh hc hcR hf n]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- **Eq. (2.7), inversion as a real integral.** With `z_p = z_p(R, ω)`,
`f(n h) = (1/2π) ∫_{-π/h}^{π/h} e_{z_p}(σ(n h), 0) L{f}(z_p) dω`. Note the shift
`e_{z_p}(σ(nh), 0) = (1 + h z_p)^{n+1}`, which comes from the Jacobian via (2.2). -/
theorem laplaceH_inversion_polar (hh : 0 < h) {c R : ℝ} (hc : -h⁻¹ < c) (hcR : c < R)
    {f : ℕ → ℂ} (hf : HasExpOrder h c f) (n : ℕ) :
    (2 * Real.pi : ℂ)⁻¹ *
        (∫ ω in -(Real.pi / h)..(Real.pi / h),
          (1 + (h : ℂ) * polar h R ω) ^ (n + 1) * laplaceH h f (polar h R ω)) = f n := by
  rw [integral_inversion_polar hh hc hcR hf n]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-! ### The link to the delta integral and the time scale exponential

`laplaceH` is a series and the two theorems above contain powers of `1 + h z`. Here we show that the
series is the improper delta integral (1.1), and restate (2.3) and (2.7) with (1.1) and `e_z`. -/

private lemma isRdContinuous_hIntegers (hh : 0 < h) (f : ℝ → ℂ) :
    (hIntegers h hh).IsRdContinuous f := by
  refine ⟨?_, ?_⟩
  · intro t ht hσ
    obtain ⟨k, rfl⟩ := ht
    have hrs : (hIntegers h hh).IsRightScattered (h * (k : ℝ)) :=
      ⟨mul_intCast_mem_hIntegers hh k, by rw [sigma_hIntegers hh k]; linarith⟩
    exact False.elim ((ne_of_lt hrs.lt_sigma) hσ.symm)
  · intro t hld
    obtain ⟨k, rfl⟩ := hld.mem
    have hls : (hIntegers h hh).IsLeftScattered (h * (k : ℝ)) :=
      ⟨mul_intCast_mem_hIntegers hh k, by rw [rho_hIntegers hh k]; linarith⟩
    exact absurd hld.rho_eq (ne_of_lt hls.rho_lt)

/-- The delta integral on `hℤ` is a finite sum: `∫_0^{hN} f(t) Δt = ∑_{k < N} h f(hk)`. -/
theorem hIntegers_deltaIntegral_zero_eq_sum (hh : 0 < h) (f : ℝ → ℂ) (N : ℕ) :
    (hIntegers h hh).deltaIntegral f 0 (h * ((N : ℤ) : ℝ)) =
      ∑ k ∈ Finset.range N, (h : ℂ) * f (h * ((k : ℤ) : ℝ)) := by
  induction N with
  | zero => simp
  | succ k ih =>
    have h0 : (0 : ℝ) ∈ hIntegers h hh := by simpa using mul_intCast_mem_hIntegers hh 0
    have hs : h * (((k + 1 : ℕ) : ℤ) : ℝ) = (hIntegers h hh).σ (h * ((k : ℤ) : ℝ)) := by
      rw [sigma_hIntegers]; push_cast; ring
    rw [Finset.sum_range_succ, ← ih,
      ← (hIntegers h hh).deltaIntegral_add_adjacent (isRdContinuous_hIntegers hh f) h0
      (mul_intCast_mem_hIntegers hh k) (mul_intCast_mem_hIntegers hh _), hs,
      (hIntegers h hh).deltaIntegral_sigma _ (mul_intCast_mem_hIntegers hh k), mu_hIntegers,
      Complex.real_smul]

/-- `L{f}(z) = X` on `hℤ` in the sense of (1.1): the delta integrals
`∫_0^b e_{⊖z}(σ(t), 0) f(t) Δt` tend to `X` as `b = hN → ∞`. -/
def HasLaplaceH (hh : 0 < h) (f : ℝ → ℂ) (z X : ℂ) : Prop :=
  Tendsto (fun N : ℕ ↦ (hIntegers h hh).deltaIntegral
    (fun t ↦ (hIntegers h hh).deltaExp ((hIntegers h hh).circleMinus (fun _ ↦ z))
      ((hIntegers h hh).σ t) 0 * f t) 0 (h * ((N : ℤ) : ℝ))) atTop (𝓝 X)

/-- **Eq. (1.1) on `hℤ`.** For `f` of exponential order `c` and `Re_h(z) > c`, that is
`|1 + h z| > 1 + h c`, the improper delta integral (1.1) converges to `laplaceH`. -/
theorem hasLaplaceH_laplaceH (hh : 0 < h) {c : ℝ} (hc : -h⁻¹ < c) {f : ℝ → ℂ}
    (hf : HasExpOrder h c (fun k ↦ f (h * ((k : ℤ) : ℝ)))) {z : ℂ}
    (hz : 1 + h * c < ‖1 + (h : ℂ) * z‖) :
    HasLaplaceH hh f z (laplaceH h (fun k ↦ f (h * ((k : ℤ) : ℝ))) z) := by
  have hq : 0 < 1 + h * c := one_add_mul_pos_of_gt hh hc
  have hn : 0 < ‖1 + (h : ℂ) * z‖ := hq.trans hz
  have hz0 : 1 + (h : ℂ) * z ≠ 0 := norm_pos_iff.mp hn
  obtain ⟨C, hC⟩ := hf
  have hsum : Summable (fun k : ℕ ↦ (h : ℂ) * (1 + (h : ℂ) * z) ^ (-((k : ℤ) + 1)) *
      f (h * ((k : ℤ) : ℝ))) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (div_pos hq hn).le ((div_lt_one hn).2 hz)).mul_left
        (h * C * ‖1 + (h : ℂ) * z‖⁻¹)) fun k ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh, norm_zpow,
      zpow_neg, zpow_add_one₀ hn.ne', zpow_natCast, div_pow]
    have := hC k
    calc _ ≤ h * (‖1 + (h : ℂ) * z‖ ^ k * ‖1 + (h : ℂ) * z‖)⁻¹ * (C * (1 + h * c) ^ k) := by
          gcongr
      _ = _ := by field_simp
  refine hsum.hasSum.tendsto_sum_nat.congr fun N ↦ ?_
  rw [hIntegers_deltaIntegral_zero_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hIntegers_deltaExp_circleMinus_sigma hh hz0, mul_assoc]

private lemma deltaExp_eq_pow (hh : 0 < h) {z : ℂ} (hz : 1 + (h : ℂ) * z ≠ 0) (n : ℕ) :
    (hIntegers h hh).deltaExp (fun _ ↦ z) (h * ((n : ℤ) : ℝ)) 0 = (1 + (h : ℂ) * z) ^ n ∧
    (hIntegers h hh).deltaExp (fun _ ↦ z) ((hIntegers h hh).σ (h * ((n : ℤ) : ℝ))) 0 =
      (1 + (h : ℂ) * z) ^ (n + 1) := by
  have e : ∀ n : ℕ, (hIntegers h hh).deltaExp (fun _ ↦ z) (h * ((n : ℤ) : ℝ)) 0 =
      (1 + (h : ℂ) * z) ^ n := fun n ↦ by
    simpa using hIntegers_deltaExp_const_zpow hh hz 0 n
  refine ⟨e n, ?_⟩
  rw [← e (n + 1), sigma_hIntegers]; congr 1; push_cast; ring

/-- On the circle `Re_h(z) = R` with `R > c`, `|1 + h z| > 1 + h c`. -/
private lemma one_add_mul_lt_norm_polar (hh : 0 < h) {c R : ℝ} (hc : -h⁻¹ < c) (hcR : c < R)
    (ω : ℝ) : 1 + h * c < ‖1 + (h : ℂ) * polar h R ω‖ := by
  have hq : 0 < 1 + h * R := one_add_mul_pos_of_gt hh (hc.trans hcR)
  rw [one_add_mul_polar hh.ne', norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
  gcongr

/-- **Eq. (2.3) for the transform (1.1).** If `F(z) = L{f}(z)` on the circle `Re_h(z) = R`, where
`R > c` and `f` has exponential order `c`, then
`f(t) = (1/2πi) ∮_{Re_h(z) = R} e_z(t, 0) F(z) dz` for `t = nh`. -/
theorem inversion_contour (hh : 0 < h) {c R : ℝ} (hc : -h⁻¹ < c) (hcR : c < R) {f : ℝ → ℂ}
    (hf : HasExpOrder h c (fun k ↦ f (h * ((k : ℤ) : ℝ)))) {F : ℂ → ℂ}
    (hF : ∀ z ∈ Metric.sphere (-(h : ℂ)⁻¹) (R + h⁻¹), HasLaplaceH hh f z (F z)) (n : ℕ) :
    (2 * Real.pi * I)⁻¹ *
        (∮ z in C(-(h : ℂ)⁻¹, R + h⁻¹),
          (hIntegers h hh).deltaExp (fun _ ↦ z) (h * ((n : ℤ) : ℝ)) 0 * F z) =
      f (h * ((n : ℤ) : ℝ)) := by
  have hR := hc.trans hcR
  rw [← laplaceH_inversion_contour hh hc hcR hf n]
  congr 1
  refine circleIntegral.integral_congr (by linarith) fun z hz ↦ ?_
  obtain ⟨ω, -, rfl⟩ := (hilgerRe_eq_iff hh hR).1 ((setOf_hilgerRe_eq hh hR).symm ▸ hz)
  have hlt := one_add_mul_lt_norm_polar hh hc hcR ω
  rw [(deltaExp_eq_pow hh (polar_mem_hilgerPlane hh hR ω) n).1,
    tendsto_nhds_unique (hF _ hz) (hasLaplaceH_laplaceH hh hc hf hlt)]

/-- **Eq. (2.7) for the transform (1.1).** If `F(z) = L{f}(z)` on the circle `Re_h(z) = R`, then
`f(t) = (1/2π) ∫_{-π/h}^{π/h} e_{z_p}(σ(t), 0) F(z_p) dω` for `t = nh`. -/
theorem inversion_polar (hh : 0 < h) {c R : ℝ} (hc : -h⁻¹ < c) (hcR : c < R) {f : ℝ → ℂ}
    (hf : HasExpOrder h c (fun k ↦ f (h * ((k : ℤ) : ℝ)))) {F : ℂ → ℂ}
    (hF : ∀ ω, HasLaplaceH hh f (polar h R ω) (F (polar h R ω))) (n : ℕ) :
    (2 * Real.pi : ℂ)⁻¹ *
        (∫ ω in -(Real.pi / h)..(Real.pi / h),
          (hIntegers h hh).deltaExp (fun _ ↦ polar h R ω)
            ((hIntegers h hh).σ (h * ((n : ℤ) : ℝ))) 0 * F (polar h R ω)) =
      f (h * ((n : ℤ) : ℝ)) := by
  have hR := hc.trans hcR
  rw [← laplaceH_inversion_polar hh hc hcR hf n]
  congr 1
  refine intervalIntegral.integral_congr fun ω _ ↦ ?_
  have hlt := one_add_mul_lt_norm_polar hh hc hcR ω
  rw [(deltaExp_eq_pow hh (polar_mem_hilgerPlane hh hR ω) n).2,
    tendsto_nhds_unique (hF ω) (hasLaplaceH_laplaceH hh hc hf hlt)]

end HilgerPolar
