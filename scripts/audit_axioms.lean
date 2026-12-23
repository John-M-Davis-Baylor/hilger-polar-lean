/-
Axiom audit for HilgerPolar. Run via: lake env lean scripts/audit_axioms.lean
Every line must report only [propext, Classical.choice, Quot.sound].
-/
import HilgerPolar

#print axioms HilgerPolar.polar_re
#print axioms HilgerPolar.polar_im
#print axioms HilgerPolar.one_add_mul_polar
#print axioms HilgerPolar.polar_mem_hilgerPlane
#print axioms HilgerPolar.hilgerRe_polar
#print axioms HilgerPolar.hilgerIm_polar
#print axioms HilgerPolar.polar_hilgerRe_hilgerIm
#print axioms HilgerPolar.hilgerRe_eq_iff
#print axioms HilgerPolar.setOf_hilgerRe_eq
#print axioms HilgerPolar.hasDerivAt_polar
#print axioms HilgerPolar.deltaExp_sigma_polar
#print axioms HilgerPolar.hIntegers_deltaExp_const_zpow
#print axioms HilgerPolar.hIntegers_deltaExp_circleMinus_sigma
#print axioms HilgerPolar.circleIntegral_one_add_mul_zpow
#print axioms HilgerPolar.circleIntegral_eq_integral_polar
#print axioms HilgerPolar.laplaceH_inversion_contour
#print axioms HilgerPolar.laplaceH_inversion_polar
#print axioms HilgerPolar.hIntegers_deltaIntegral_zero_eq_sum
#print axioms HilgerPolar.hasLaplaceH_laplaceH
#print axioms HilgerPolar.inversion_contour
#print axioms HilgerPolar.inversion_polar
#print axioms HilgerPolar.DiscreteAux.one_add_mul_le_norm
#print axioms HilgerPolar.DiscreteAux.kernel
#print axioms HilgerPolar.exists_hasLaplace
#print axioms HilgerPolar.discrete_inversion_contour
#print axioms HilgerPolar.discrete_inversion_polar
#print axioms HilgerPolar.discrete_inversion_polar_of_mu_eq
#print axioms HilgerPolar.mem_rocBoundary_iff
#print axioms HilgerPolar.polar_mem_rocBoundary_iff
#print axioms HilgerPolar.real_mem_rocBoundary_of_gt
#print axioms HilgerPolar.exists_real_mem_rocBoundary_lt_iff
#print axioms HilgerPolar.isPreconnected_roc
