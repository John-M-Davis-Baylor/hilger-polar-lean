/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import HilgerPolar.Inversion

/-!
# Inversion of the Laplace transform on a discrete time scale

Eqs. (2.3) and (2.7) for every time scale `T` with `0 ∈ T` whose graininess is bounded below by some
`m > 0` (such a `T` is discrete and unbounded above). No upper bound for the graininess is needed.
The contour is the circle `Re_m(z) = R`, that is `|1 + m z| = 1 + m R`, with `R > c ≥ 0`, where `c`
is the exponential order of `f`.

## Main definitions

* `HilgerPolar.HasLaplace T f z X`: the improper delta integral (1.1) converges to `X`.

## Main results

* `HilgerPolar.DiscreteAux.one_add_mul_le_norm`: `Re_u(z)` is nondecreasing in `u`. So on the circle
  `Re_m(z) = R` all the Hilger real parts `Re_{μ(t)}(z)` are at least `R`.
* `HilgerPolar.DiscreteAux.kernel` (**eq. (2.6)**): the integral of `e_z(t, σ(x))`. For `x > t`
  there are at least two poles `-1/μ(s)` (with multiplicity), all inside the circle, and the
  integral is `0`.
* `HilgerPolar.exists_hasLaplace`: (1.1) converges on and outside the circle.
* `HilgerPolar.discrete_inversion_contour` (**eq. (2.3)**).
* `HilgerPolar.discrete_inversion_polar` (**eq. (2.7)**): the shift `e_z(σ(t), 0)` appears with the
  factor `(1 + m z_p)/(1 + μ(t) z_p)`.
* `HilgerPolar.discrete_inversion_polar_of_mu_eq`: the factor is `1` where `μ(t) = m`.

## Notes on the paper

The paper uses one graininess `μ` for the circle and for all `t`. With `μ = μ(t)` the circle can
miss a pole `-1/μ(s)` with `μ(s) < μ(t)`, and then the integral for `x > t` need not vanish. The
circle for the lower bound `m` encloses all poles.
-/

@[expose] public section

open Complex Set Filter MeasureTheory TimeScale Topology Metric

namespace HilgerPolar

namespace DiscreteAux

/-! ### The computation along a sequence of graininesses -/

/-- `∏_{k < n} (1 + μ_k z)`. -/
noncomputable def P (μ : ℕ → ℝ) (n : ℕ) (z : ℂ) : ℂ := ∏ k ∈ Finset.range n, (1 + (μ k : ℂ) * z)

/-- `Re_u(z) ≥ r` whenever `Re_m(z) ≥ r` and `u ≥ m`. -/
theorem one_add_mul_le_norm {m u r : ℝ} (hm : 0 < m) (hu : m ≤ u) {z : ℂ}
    (hz : 1 + m * r ≤ ‖1 + (m : ℂ) * z‖) : 1 + u * r ≤ ‖1 + (u : ℂ) * z‖ := by
  have hu0 : 0 < u := hm.trans_le hu
  have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
  have e : 1 + (m : ℂ) * z = ((1 - m / u : ℝ) : ℂ) + ((m / u : ℝ) : ℂ) * (1 + (u : ℂ) * z) := by
    push_cast; field_simp; ring
  have h1 : ‖1 + (m : ℂ) * z‖ ≤ (1 - m / u) + m / u * ‖1 + (u : ℂ) * z‖ := by
    rw [e]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg
      (sub_nonneg.2 ((div_le_one hu0).2 hu)), Real.norm_of_nonneg (by positivity)]
  have h2 : m / u * (1 + u * r) ≤ m / u * ‖1 + (u : ℂ) * z‖ := by
    have : m / u * (1 + u * r) = m / u + m * r := by field_simp
    linarith
  exact le_of_mul_le_mul_left h2 (by positivity)

theorem norm_one_add_mul {m : ℝ} (hm : 0 < m) (z : ℂ) :
    ‖1 + (m : ℂ) * z‖ = m * dist z (-(m : ℂ)⁻¹) := by
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [show 1 + (m : ℂ) * z = (m : ℂ) * (z - -(m : ℂ)⁻¹) by field_simp; ring, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hm.le, dist_eq_norm]

theorem one_add_le_of_dist {m r : ℝ} (hm : 0 < m) {z : ℂ} (hz : r + m⁻¹ ≤ dist z (-(m : ℂ)⁻¹)) :
    1 + m * r ≤ ‖1 + (m : ℂ) * z‖ := by
  rw [norm_one_add_mul hm]
  calc 1 + m * r = m * (r + m⁻¹) := by field_simp; ring
    _ ≤ _ := by gcongr

section
variable {m R : ℝ} {μ : ℕ → ℝ} (hm : 0 < m) (hR : 0 < R) (hμ : ∀ k, m ≤ μ k)
include hm hR hμ

theorem factor_ne {z : ℂ} (hz : R + m⁻¹ ≤ dist z (-(m : ℂ)⁻¹)) (k : ℕ) :
    1 + (μ k : ℂ) * z ≠ 0 := by
  have h := one_add_mul_le_norm hm (hμ k) (one_add_le_of_dist hm hz)
  have : 0 < μ k * R := mul_pos (hm.trans_le (hμ k)) hR
  exact norm_pos_iff.1 (by linarith)

theorem P_ne {z : ℂ} (hz : R + m⁻¹ ≤ dist z (-(m : ℂ)⁻¹)) (n : ℕ) : P μ n z ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun k _ ↦ factor_ne hm hR hμ hz k

/-- At least two factors in the denominator, all poles inside the circle: the integral is `0`. -/
theorem integral_inv_prod_eq_zero (s : Finset ℕ) (hs : 2 ≤ s.card) :
    (∮ z in C(-(m : ℂ)⁻¹, R + m⁻¹), (∏ k ∈ s, (1 + (μ k : ℂ) * z))⁻¹) = 0 := by
  set Q : ℂ → ℂ := fun z ↦ (∏ k ∈ s, (1 + (μ k : ℂ) * z))⁻¹ with hQ
  have hd : ∀ z : ℂ, R + m⁻¹ ≤ dist z (-(m : ℂ)⁻¹) → DifferentiableAt ℂ Q z := fun z hz ↦
    DifferentiableAt.inv (by fun_prop)
      (Finset.prod_ne_zero_iff.2 fun k _ ↦ factor_ne hm hR hμ hz k)
  have hbound : ∀ r : ℝ, R ≤ r →
      ‖∮ z in C(-(m : ℂ)⁻¹, R + m⁻¹), Q z‖ ≤ 2 * Real.pi / m * (1 + m * r)⁻¹ := by
    intro r hr
    have h0 : 0 < R + m⁻¹ := by positivity
    have hr0 : 0 < 1 + m * r := by nlinarith
    rw [← circleIntegral_eq_of_differentiable_on_annulus_off_countable (R := r + m⁻¹) h0
      (by linarith) countable_empty
      (fun z hz ↦ (hd z (by simpa using hz.2)).continuousAt.continuousWithinAt)
      (fun z hz ↦ hd z (by simpa using (not_le.1 (fun h ↦ hz.1.2 (mem_closedBall.2 h))).le))]
    refine (circleIntegral.norm_integral_le_of_norm_le_const (C := ((1 + m * r) ^ 2)⁻¹)
      (by linarith) fun z hz ↦ ?_).trans (le_of_eq ?_)
    · have hz' : 1 + m * r ≤ ‖1 + (m : ℂ) * z‖ := one_add_le_of_dist hm (mem_sphere.1 hz).ge
      have h1 : 1 ≤ 1 + m * r := by nlinarith
      rw [hQ, norm_inv, norm_prod]
      gcongr
      calc (1 + m * r) ^ 2 ≤ (1 + m * r) ^ s.card := pow_le_pow_right₀ h1 hs
        _ = ∏ _k ∈ s, (1 + m * r) := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ hr0.le) fun k _ ↦
          (by nlinarith [hμ k] : 1 + m * r ≤ 1 + μ k * r).trans (one_add_mul_le_norm hm (hμ k) hz')
    · have : r + m⁻¹ = (1 + m * r) / m := by field_simp; ring
      rw [this]; field_simp
  have hlim : Tendsto (fun r : ℝ ↦ 2 * Real.pi / m * (1 + m * r)⁻¹) atTop (𝓝 0) := by
    have : Tendsto (fun r : ℝ ↦ 1 + m * r) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hm)
    simpa using this.inv_tendsto_atTop.const_mul (2 * Real.pi / m)
  exact norm_le_zero_iff.1 (ge_of_tendsto hlim ((eventually_ge_atTop R).mono hbound))

/-- `∮ e_z(t_n, σ(t_k)) dz` is `2πi/μ_n` for `k = n` and `0` otherwise. -/
theorem kernel (n k : ℕ) :
    (∮ z in C(-(m : ℂ)⁻¹, R + m⁻¹), P μ n z * (P μ (k + 1) z)⁻¹) =
      if k = n then 2 * Real.pi * I / μ n else 0 := by
  have h0 : 0 < R + m⁻¹ := by positivity
  have hsph : ∀ z ∈ sphere (-(m : ℂ)⁻¹) (R + m⁻¹), R + m⁻¹ ≤ dist z (-(m : ℂ)⁻¹) :=
    fun z hz ↦ (mem_sphere.1 hz).ge
  rcases lt_trichotomy k n with hk | rfl | hk
  · rw [ite_eq_right hk.ne, circleIntegral.integral_congr h0.le
      (g := fun z ↦ ∏ j ∈ Finset.Ico (k + 1) n, (1 + (μ j : ℂ) * z)) fun z hz ↦ ?_]
    · refine circleIntegral_eq_zero_of_differentiable_on_off_countable h0.le countable_empty
        (Continuous.continuousOn (by fun_prop)) fun z _ ↦ by fun_prop
    · have hne := P_ne hm hR hμ (hsph z hz) (k + 1)
      simp only [P] at hne ⊢
      rw [← Finset.prod_range_mul_prod_Ico _ (show k + 1 ≤ n from hk), mul_right_comm,
        mul_inv_cancel₀ hne, one_mul]
  · have hμ0 : 0 < μ k := hm.trans_le (hμ k)
    have hμC : (μ k : ℂ) ≠ 0 := by exact_mod_cast hμ0.ne'
    rw [ite_eq_left rfl, circleIntegral.integral_congr h0.le
      (g := fun z ↦ (μ k : ℂ)⁻¹ * (z - -(μ k : ℂ)⁻¹)⁻¹) fun z hz ↦ ?_]
    · rw [circleIntegral.integral_const_mul, circleIntegral.integral_sub_inv_of_mem_ball]
      · field_simp
      · rw [mem_ball, dist_eq_norm, show -(μ k : ℂ)⁻¹ - -(m : ℂ)⁻¹ = ((m⁻¹ - (μ k)⁻¹ : ℝ) : ℂ) by
          push_cast; ring, Complex.norm_real, Real.norm_of_nonneg
          (sub_nonneg.2 (inv_anti₀ hm (hμ k)))]
        have := inv_pos.2 hμ0
        linarith
    · have hne := P_ne hm hR hμ (hsph z hz) k
      have hf := factor_ne hm hR hμ (hsph z hz) k
      simp only [P] at hne ⊢
      rw [Finset.prod_range_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, ← mul_inv]
      congr 1; field_simp; ring
  · rw [ite_eq_right hk.ne', circleIntegral.integral_congr h0.le
      (g := fun z ↦ (∏ j ∈ Finset.Ico n (k + 1), (1 + (μ j : ℂ) * z))⁻¹) fun z hz ↦ ?_]
    · exact integral_inv_prod_eq_zero hm hR hμ _ (by simp; omega)
    · have hne := P_ne hm hR hμ (hsph z hz) n
      simp only [P] at hne ⊢
      rw [← Finset.prod_range_mul_prod_Ico _ (show n ≤ k + 1 by omega), mul_inv, ← mul_assoc,
        mul_inv_cancel₀ hne, one_mul]

variable {c K : ℝ} {f : ℕ → ℂ} (hc : 0 ≤ c) (hcR : c < R)
  (hf : ∀ k, ‖f k‖ ≤ K * ∏ j ∈ Finset.range k, (1 + μ j * c))
include hc hcR hf

/-- The terms of the Laplace series are bounded by a geometric sequence outside the circle. -/
theorem norm_term_le {z : ℂ} (hz : R + m⁻¹ ≤ dist z (-(m : ℂ)⁻¹)) (k : ℕ) :
    ‖(μ k : ℂ) * (P μ (k + 1) z)⁻¹ * f k‖ ≤ K / R * ((1 + m * c) / (1 + m * R)) ^ k := by
  have hK : 0 ≤ K := by simpa using (norm_nonneg _).trans (hf 0)
  have hpos : ∀ j, 0 < μ j := fun j ↦ hm.trans_le (hμ j)
  have hfac : ∀ j, 1 + μ j * R ≤ ‖1 + (μ j : ℂ) * z‖ := fun j ↦
    one_add_mul_le_norm hm (hμ j) (one_add_le_of_dist hm hz)
  have hR' : ∀ j, 0 < 1 + μ j * R := fun j ↦ by have := mul_pos (hpos j) hR; linarith
  have hc' : ∀ j, 0 ≤ 1 + μ j * c := fun j ↦ by have := mul_nonneg (hpos j).le hc; linarith
  have h1 : ∏ j ∈ Finset.range k, (1 + μ j * R) ≤ ‖P μ k z‖ := by
    rw [P, norm_prod]; exact Finset.prod_le_prod₀ (fun j _ ↦ (hR' j).le) fun j _ ↦ hfac j
  have hprod : 0 < ∏ j ∈ Finset.range k, (1 + μ j * R) := Finset.prod_pos fun j _ ↦ hR' j
  have h2 : (∏ j ∈ Finset.range k, (1 + μ j * c)) / ∏ j ∈ Finset.range k, (1 + μ j * R) ≤
      ((1 + m * c) / (1 + m * R)) ^ k := by
    rw [← Finset.prod_div_distrib]
    calc _ ≤ ∏ _j ∈ Finset.range k, (1 + m * c) / (1 + m * R) :=
          Finset.prod_le_prod₀ (fun j _ ↦ div_nonneg (hc' j) (hR' j).le) fun j _ ↦ by
            rw [div_le_div_iff₀ (hR' j) (by positivity)]
            nlinarith [mul_nonneg (sub_nonneg.2 (hμ j)) (sub_nonneg.2 hcR.le)]
      _ = _ := by rw [Finset.prod_const, Finset.card_range]
  have h3 : μ k / (1 + μ k * R) ≤ 1 / R := by
    rw [div_le_div_iff₀ (hR' k) hR]; linarith
  rw [norm_mul, norm_mul, norm_inv, P, Finset.prod_range_succ, norm_mul, ← P, Complex.norm_real,
    Real.norm_of_nonneg (hpos k).le]
  calc μ k * (‖P μ k z‖ * ‖1 + (μ k : ℂ) * z‖)⁻¹ * ‖f k‖
      ≤ μ k * ((∏ j ∈ Finset.range k, (1 + μ j * R)) * (1 + μ k * R))⁻¹ *
          (K * ∏ j ∈ Finset.range k, (1 + μ j * c)) := by
        have := hR' k
        have := hpos k
        gcongr
        · exact hfac k
        · exact hf k
    _ = μ k / (1 + μ k * R) * (K * ((∏ j ∈ Finset.range k, (1 + μ j * c)) /
          ∏ j ∈ Finset.range k, (1 + μ j * R))) := by
        rw [mul_inv]; ring
    _ ≤ 1 / R * (K * ((1 + m * c) / (1 + m * R)) ^ k) := by
        have := Finset.prod_nonneg fun j (_ : j ∈ Finset.range k) ↦ hc' j
        gcongr
    _ = _ := by ring

omit hμ hf in
theorem summable_bound : Summable fun k : ℕ ↦ K / R * ((1 + m * c) / (1 + m * R)) ^ k := by
  refine (summable_geometric_of_lt_one (by positivity) ?_).mul_left _
  rw [div_lt_one (by positivity)]
  nlinarith

theorem hasSum_series {z : ℂ} (hz : R + m⁻¹ ≤ dist z (-(m : ℂ)⁻¹)) :
    HasSum (fun k ↦ (μ k : ℂ) * (P μ (k + 1) z)⁻¹ * f k)
      (∑' k, (μ k : ℂ) * (P μ (k + 1) z)⁻¹ * f k) :=
  (Summable.of_norm_bounded (summable_bound (K := K) hm hR hc hcR)
    fun k ↦ norm_term_le hm hR hμ hc hcR hf hz k).hasSum

/-- Inversion at the `n`-th node. -/
theorem inversion (n : ℕ) :
    (∮ z in C(-(m : ℂ)⁻¹, R + m⁻¹),
      P μ n z * ∑' k, (μ k : ℂ) * (P μ (k + 1) z)⁻¹ * f k) = 2 * Real.pi * I * f n := by
  have h0 : 0 < R + m⁻¹ := by positivity
  set γ := circleMap (-(m : ℂ)⁻¹) (R + m⁻¹) with hγ
  have hmem : ∀ θ, γ θ ∈ sphere (-(m : ℂ)⁻¹) (R + m⁻¹) := fun θ ↦ circleMap_mem_sphere _ h0.le θ
  have hout : ∀ θ, R + m⁻¹ ≤ dist (γ θ) (-(m : ℂ)⁻¹) := fun θ ↦ (mem_sphere.1 (hmem θ)).ge
  have hPc : ∀ n, Continuous (P μ n) := fun n ↦ by unfold P; fun_prop
  have hγc : Continuous γ := continuous_circleMap _ _
  obtain ⟨M, hM⟩ := (isCompact_sphere (-(m : ℂ)⁻¹) (R + m⁻¹)).exists_bound_of_continuousOn
    (hPc n).continuousOn
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := MeasureTheory.volume) (a := 0) (b := 2 * Real.pi)
    (F := fun k θ ↦ deriv γ θ • (P μ n (γ θ) * ((μ k : ℂ) * (P μ (k + 1) (γ θ))⁻¹ * f k)))
    (f := fun θ ↦ deriv γ θ • (P μ n (γ θ) * ∑' k, (μ k : ℂ) * (P μ (k + 1) (γ θ))⁻¹ * f k))
    (fun k _ ↦ (R + m⁻¹) * (M * (K / R * ((1 + m * c) / (1 + m * R)) ^ k)))
    (fun k ↦ Continuous.aestronglyMeasurable (by
      have h1 : Continuous fun θ ↦ (P μ (k + 1) (γ θ))⁻¹ :=
        ((hPc _).comp hγc).inv₀ fun θ ↦ P_ne hm hR hμ (hout θ) _
      have h2 : Continuous (deriv γ) := by
        have : deriv γ = fun θ ↦ circleMap 0 (R + m⁻¹) θ * I := funext fun θ ↦ deriv_circleMap _ _ θ
        rw [this]; exact (continuous_circleMap _ _).mul continuous_const
      have h3 := (hPc n).comp hγc
      exact h2.smul (h3.mul ((continuous_const.mul h1).mul continuous_const))))
    (fun k ↦ Eventually.of_forall fun θ _ ↦ by
      have h1 := norm_term_le hm hR hμ hc hcR hf (hout θ) k
      have h2 := hM _ (hmem θ)
      have h3 : ‖deriv γ θ‖ = R + m⁻¹ := by
        rw [hγ, deriv_circleMap, norm_mul, norm_I, mul_one, norm_circleMap_zero, abs_of_pos h0]
      rw [norm_smul, h3, norm_mul]
      have := (norm_nonneg _).trans h2
      gcongr)
    (Eventually.of_forall fun _ _ ↦
      ((summable_bound (K := K) hm hR hc hcR).mul_left M).mul_left (R + m⁻¹))
    intervalIntegrable_const
    (Eventually.of_forall fun θ _ ↦
      ((hasSum_series hm hR hμ hc hcR hf (hout θ)).mul_left _).const_smul _)
  have hterm : ∀ k, (∫ θ in (0 : ℝ)..2 * Real.pi,
      deriv γ θ • (P μ n (γ θ) * ((μ k : ℂ) * (P μ (k + 1) (γ θ))⁻¹ * f k))) =
      if k = n then 2 * Real.pi * I * f n else 0 := by
    intro k
    change (∮ z in C(-(m : ℂ)⁻¹, R + m⁻¹), P μ n z * ((μ k : ℂ) * (P μ (k + 1) z)⁻¹ * f k)) = _
    have : (fun z ↦ P μ n z * ((μ k : ℂ) * (P μ (k + 1) z)⁻¹ * f k)) =
        fun z ↦ ((μ k : ℂ) * f k) * (P μ n z * (P μ (k + 1) z)⁻¹) := by funext z; ring
    rw [this, circleIntegral.integral_const_mul, kernel hm hR hμ]
    split_ifs with h
    · subst h
      have : (μ k : ℂ) ≠ 0 := by exact_mod_cast (hm.trans_le (hμ k)).ne'
      field_simp
    · simp
  simp_rw [hterm] at hsum
  exact hsum.unique (hasSum_ite_eq n _)

end
end DiscreteAux

/-! ### Discrete time scales -/

section Discrete

variable {T : TimeScale} {m : ℝ}

/-- `L{f}(z) = X` in the sense of (1.1): `∫_0^b e_{⊖z}(σ(t), 0) f(t) Δt → X` as `b → ∞` in `T`. -/
def HasLaplace (T : TimeScale) (f : ℝ → ℂ) (z X : ℂ) : Prop :=
  Tendsto (fun b ↦ T.deltaIntegral
    (fun t ↦ T.deltaExp (T.circleMinus (fun _ ↦ z)) (T.σ t) 0 * f t) 0 b)
    (atTop ⊓ 𝓟 (T : Set ℝ)) (𝓝 X)

/-- `f` is of exponential order `c`: `‖f(t)‖ ≤ K |e_c(t, 0)|` for `t ∈ T`, `t ≥ 0`. -/
def IsExpOrder (T : TimeScale) (c : ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ K : ℝ, ∀ t ∈ T, 0 ≤ t → ‖f t‖ ≤ K * ‖T.deltaExp (fun _ ↦ (c : ℂ)) t 0‖

namespace DiscreteAux

/-- The points `0, σ(0), σ(σ(0)), …`. -/
noncomputable def node (T : TimeScale) (n : ℕ) : ℝ := T.σ^[n] 0

theorem node_succ (n : ℕ) : node T (n + 1) = T.σ (node T n) := Function.iterate_succ_apply' _ _ _

variable (hm : 0 < m) (hμ : ∀ t ∈ T, m ≤ T.μ t) (h0 : (0 : ℝ) ∈ T)

include h0 in
theorem node_mem (n : ℕ) : node T n ∈ T := by
  induction n with
  | zero => exact h0
  | succ n ih => rw [node_succ]; exact T.sigma_mem ih

include hμ in
theorem add_le_sigma {t : ℝ} (ht : t ∈ T) : t + m ≤ T.σ t := by
  have := hμ t ht
  unfold TimeScale.μ at this
  linarith

include hμ h0 in
theorem le_node (n : ℕ) : n * m ≤ node T n := by
  induction n with
  | zero => simp [node]
  | succ n ih =>
    have := add_le_sigma hμ (node_mem h0 n)
    rw [node_succ]; push_cast; linarith

include hm hμ h0 in
theorem node_strictMono : StrictMono (node T) := strictMono_nat_of_lt_succ fun n ↦ by
  have := add_le_sigma hμ (node_mem h0 n)
  rw [node_succ]; linarith

include hm hμ h0 in
theorem exists_node {t : ℝ} (ht : t ∈ T) (ht0 : 0 ≤ t) : ∃ n, node T n = t := by
  by_contra! hne
  have hlt : ∀ n, node T n < t := by
    intro n
    induction n with
    | zero => exact lt_of_le_of_ne ht0 (hne 0)
    | succ n ih =>
      exact lt_of_le_of_ne (by rw [node_succ]; exact T.sigma_le_of_lt ht ih) (hne _)
  obtain ⟨n, hn⟩ := exists_nat_gt (t / m)
  rw [div_lt_iff₀ hm] at hn
  linarith [le_node hμ h0 n, hlt n]

include hm hμ in
theorem isRdContinuous (f : ℝ → ℂ) : T.IsRdContinuous f := by
  refine ⟨fun t ht hσ ↦ ?_, fun t hld ↦ ?_⟩
  · linarith [add_le_sigma hμ ht]
  · exfalso
    have hρ := hld.rho_eq
    obtain ⟨s₀, hs₀, hs₀t⟩ := hld.exists_lt
    have hex : ∃ s ∈ T, s < t := ⟨s₀, hs₀, hs₀t⟩
    rw [TimeScale.ρ, ite_eq_left hex] at hρ
    obtain ⟨s, ⟨hs, hst⟩, hs'⟩ := exists_lt_of_lt_csSup (s := {s : ℝ | s ∈ T ∧ s < t})
      ⟨s₀, hs₀, hs₀t⟩ (b := t - m) (by rw [hρ]; linarith)
    linarith [add_le_sigma hμ hs, T.sigma_le_of_lt hld.mem hst]

variable {z : ℂ}

include hm hμ h0 in
theorem deltaExp_node (hz : ∀ t ∈ T, 1 + (T.μ t : ℂ) * z ≠ 0) (n : ℕ) :
    T.deltaExp (fun _ ↦ z) (node T n) 0 = P (fun k ↦ T.μ (node T k)) n z := by
  have hreg : T.IsRegressive (fun _ ↦ z) := ⟨isRdContinuous hm hμ _, fun t ht ↦ by
    simpa [Complex.real_smul] using hz t ht.1⟩
  induction n with
  | zero => simp [P, node]
  | succ n ih =>
    rw [node_succ, T.deltaExp_sigma hreg (node_mem h0 n) h0, ih, Complex.real_smul]
    simp only [P, Finset.prod_range_succ]
    ring

include hm hμ h0 in
theorem deltaIntegral_node (g : ℝ → ℂ) (n : ℕ) :
    T.deltaIntegral g 0 (node T n) =
      ∑ k ∈ Finset.range n, (T.μ (node T k) : ℂ) * g (node T k) := by
  induction n with
  | zero => simp [node]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, ← T.deltaIntegral_add_adjacent (isRdContinuous hm hμ g) h0
      (node_mem h0 n) (node_mem h0 (n + 1)), node_succ, T.deltaIntegral_sigma _ (node_mem h0 n),
      Complex.real_smul]

include hm hμ h0 in
theorem deltaIntegral_kernel (hz : ∀ t ∈ T, 1 + (T.μ t : ℂ) * z ≠ 0) (f : ℝ → ℂ) (n : ℕ) :
    T.deltaIntegral (fun t ↦ T.deltaExp (T.circleMinus (fun _ ↦ z)) (T.σ t) 0 * f t) 0
      (node T n) = ∑ k ∈ Finset.range n, (T.μ (node T k) : ℂ) *
        (P (fun k ↦ T.μ (node T k)) (k + 1) z)⁻¹ * f (node T k) := by
  have hreg : T.IsRegressive (fun _ ↦ z) := ⟨isRdContinuous hm hμ _, fun t ht ↦ by
    simpa [Complex.real_smul] using hz t ht.1⟩
  rw [deltaIntegral_node hm hμ h0]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← node_succ, T.deltaExp_circleMinus hreg (node_mem h0 _) h0, deltaExp_node hm hμ h0 hz,
    mul_assoc]

include hm hμ h0 in
theorem tendsto_node : Tendsto (node T) atTop (atTop ⊓ 𝓟 (T : Set ℝ)) :=
  tendsto_inf.2 ⟨tendsto_atTop_mono (le_node hμ h0)
    (tendsto_natCast_atTop_atTop.atTop_mul_const hm),
    tendsto_principal.2 (Eventually.of_forall (node_mem h0))⟩

include hm hμ h0 in
/-- A limit along the nodes is a limit along `T`. -/
theorem tendsto_of_node {g : ℝ → ℂ} {X : ℂ} (h : Tendsto (fun n ↦ g (node T n)) atTop (𝓝 X)) :
    Tendsto g (atTop ⊓ 𝓟 (T : Set ℝ)) (𝓝 X) := by
  intro U hU
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h hU)
  rw [mem_map, mem_inf_principal]
  filter_upwards [eventually_ge_atTop (max 0 (node T N))] with b hb hbT
  obtain ⟨n, rfl⟩ := exists_node hm hμ h0 hbT ((le_max_left _ _).trans hb)
  exact hN n ((node_strictMono hm hμ h0).le_iff_le.1 ((le_max_right _ _).trans hb))

include hm hμ h0 in
theorem isExpOrder_node {c : ℝ} (hc : 0 ≤ c) {f : ℝ → ℂ} (hf : IsExpOrder T c f) :
    ∃ K : ℝ, ∀ k, ‖f (node T k)‖ ≤ K * ∏ j ∈ Finset.range k, (1 + T.μ (node T j) * c) := by
  obtain ⟨K, hK⟩ := hf
  have hpos : ∀ t ∈ T, 0 < 1 + T.μ t * c := fun t ht ↦ by
    have := mul_nonneg (hm.le.trans (hμ t ht)) hc
    linarith
  refine ⟨K, fun k ↦ (hK _ (node_mem h0 k) ((by positivity : 0 ≤ k * m).trans
    (le_node hμ h0 k))).trans (le_of_eq ?_)⟩
  rw [deltaExp_node hm hμ h0 (fun t ht ↦ by exact_mod_cast (hpos t ht).ne'), P, norm_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
    Real.norm_of_nonneg (hpos _ (node_mem h0 j)).le]

include hm hμ in
/-- On and outside the circle, `z` is regressive. -/
theorem regressive_of_dist {R : ℝ} (hR : 0 < R) (hz : R + m⁻¹ ≤ dist z (-(m : ℂ)⁻¹)) :
    ∀ t ∈ T, 1 + (T.μ t : ℂ) * z ≠ 0 := fun t ht ↦ by
  have h := one_add_mul_le_norm hm (hμ t ht) (one_add_le_of_dist hm hz)
  have : 0 < T.μ t * R := mul_pos (hm.trans_le (hμ t ht)) hR
  exact norm_pos_iff.1 (by linarith)

end DiscreteAux

open DiscreteAux

variable (hm : 0 < m) (hμ : ∀ t ∈ T, m ≤ T.μ t) (h0 : (0 : ℝ) ∈ T)
  {c R : ℝ} (hc : 0 ≤ c) (hcR : c < R) {f : ℝ → ℂ} (hf : IsExpOrder T c f)

include hm hμ h0 hc hcR hf in
/-- **Eq. (1.1) converges** on and outside the circle `Re_m(z) = R`, for `f` of exponential order
`c < R`. -/
theorem exists_hasLaplace {z : ℂ} (hz : R + m⁻¹ ≤ dist z (-(m : ℂ)⁻¹)) :
    ∃ X, HasLaplace T f z X := by
  have hR := hc.trans_lt hcR
  obtain ⟨K, hK⟩ := isExpOrder_node hm hμ h0 hc hf
  refine ⟨_, tendsto_of_node hm hμ h0 (((hasSum_series hm hR (fun k ↦ hμ _ (node_mem h0 k)) hc hcR
    hK hz).tendsto_sum_nat).congr fun n ↦ ?_)⟩
  exact (deltaIntegral_kernel hm hμ h0 (regressive_of_dist hm hμ hR hz) f n).symm

include hm hμ h0 hc hcR hf in
/-- **Eq. (2.3) on a discrete time scale.** Let the graininess of `T` be at least `m > 0`, let `f`
have exponential order `c ≥ 0`, let `R > c`, and let `F(z) = L{f}(z)` on the circle `Re_m(z) = R`.
Then `f(t) = (1/2πi) ∮_{Re_m(z) = R} e_z(t, 0) F(z) dz` for all `t ∈ T`, `t ≥ 0`. -/
theorem discrete_inversion_contour {F : ℂ → ℂ}
    (hF : ∀ z ∈ sphere (-(m : ℂ)⁻¹) (R + m⁻¹), HasLaplace T f z (F z)) {t : ℝ} (ht : t ∈ T)
    (ht0 : 0 ≤ t) :
    (2 * Real.pi * I)⁻¹ *
      (∮ z in C(-(m : ℂ)⁻¹, R + m⁻¹), T.deltaExp (fun _ ↦ z) t 0 * F z) = f t := by
  have hR := hc.trans_lt hcR
  obtain ⟨n, rfl⟩ := exists_node hm hμ h0 ht ht0
  obtain ⟨K, hK⟩ := isExpOrder_node hm hμ h0 hc hf
  have hμ' : ∀ k, m ≤ T.μ (node T k) := fun k ↦ hμ _ (node_mem h0 k)
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [circleIntegral.integral_congr (by positivity) (g := fun z ↦ P (fun k ↦ T.μ (node T k)) n z *
    ∑' k, (T.μ (node T k) : ℂ) * (P (fun k ↦ T.μ (node T k)) (k + 1) z)⁻¹ * f (node T k))
    fun z hz ↦ ?_, inversion hm hR hμ' hc hcR hK n]
  · field_simp
  · have hz' := (mem_sphere.1 hz).ge
    have hreg := regressive_of_dist hm hμ hR hz'
    have h1 := (hF z hz).comp (tendsto_node hm hμ h0)
    have h2 := (hasSum_series hm hR hμ' hc hcR hK hz').tendsto_sum_nat
    have h3 : F z = _ := tendsto_nhds_unique h1
      (h2.congr fun n ↦ (deltaIntegral_kernel hm hμ h0 hreg f n).symm)
    simp only
    rw [deltaExp_node hm hμ h0 hreg, h3]

include hm hμ h0 hc hcR hf in
/-- **Eq. (2.7) on a discrete time scale.** With `z_p = z_p(R, ω)` in polar form relative to the
lower bound `m` of the graininess,
`f(t) = (1/2π) ∫_{-π/m}^{π/m} (1 + m z_p)/(1 + μ(t) z_p) e_{z_p}(σ(t), 0) F(z_p) dω`. -/
theorem discrete_inversion_polar {F : ℂ → ℂ}
    (hF : ∀ z ∈ sphere (-(m : ℂ)⁻¹) (R + m⁻¹), HasLaplace T f z (F z)) {t : ℝ} (ht : t ∈ T)
    (ht0 : 0 ≤ t) :
    (2 * Real.pi : ℂ)⁻¹ * (∫ ω in -(Real.pi / m)..(Real.pi / m),
      (1 + (m : ℂ) * polar m R ω) / (1 + (T.μ t : ℂ) * polar m R ω) *
        T.deltaExp (fun _ ↦ polar m R ω) (T.σ t) 0 * F (polar m R ω)) = f t := by
  have hR := hc.trans_lt hcR
  rw [← discrete_inversion_contour hm hμ h0 hc hcR hf hF ht ht0,
    circleIntegral_eq_integral_polar hm R]
  have hint : ∀ ω : ℝ, I * ((1 + m * R : ℝ) : ℂ) * exp ((ω * m : ℝ) * I) *
      (T.deltaExp (fun _ ↦ polar m R ω) t 0 * F (polar m R ω)) =
      I * ((1 + (m : ℂ) * polar m R ω) / (1 + (T.μ t : ℂ) * polar m R ω) *
        T.deltaExp (fun _ ↦ polar m R ω) (T.σ t) 0 * F (polar m R ω)) := by
    intro ω
    have hz : R + m⁻¹ ≤ dist (polar m R ω) (-(m : ℂ)⁻¹) :=
      (mem_sphere.1 (circleMap_mem_sphere _ (by positivity) _)).ge
    have hreg := regressive_of_dist hm hμ hR hz
    have hne := hreg t ht
    rw [T.deltaExp_sigma ⟨isRdContinuous hm hμ _, fun t ht ↦ by
      simpa [Complex.real_smul] using hreg t ht.1⟩ ht h0, Complex.real_smul,
      one_add_mul_polar hm.ne']
    field_simp
  simp_rw [hint]
  rw [intervalIntegral.integral_const_mul]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [← mul_assoc]
  congr 1
  field_simp

include hm hμ h0 hc hcR hf in
/-- At a point `t` where `μ(t) = m`, (2.7) holds as printed:
`f(t) = (1/2π) ∫_{-π/m}^{π/m} e_{z_p}(σ(t), 0) F(z_p) dω`. -/
theorem discrete_inversion_polar_of_mu_eq {F : ℂ → ℂ}
    (hF : ∀ z ∈ sphere (-(m : ℂ)⁻¹) (R + m⁻¹), HasLaplace T f z (F z)) {t : ℝ} (ht : t ∈ T)
    (ht0 : 0 ≤ t) (hμt : T.μ t = m) :
    (2 * Real.pi : ℂ)⁻¹ * (∫ ω in -(Real.pi / m)..(Real.pi / m),
      T.deltaExp (fun _ ↦ polar m R ω) (T.σ t) 0 * F (polar m R ω)) = f t := by
  have hR := hc.trans_lt hcR
  rw [← discrete_inversion_polar hm hμ h0 hc hcR hf hF ht ht0]
  congr 1
  refine intervalIntegral.integral_congr fun ω _ ↦ ?_
  have hne := polar_mem_hilgerPlane hm (R := R) (by have := inv_pos.2 hm; linarith) ω
  simp only [hμt]
  rw [div_self hne, one_mul]

end Discrete

end HilgerPolar
