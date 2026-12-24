import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Constants.  Let `K = ℚ(T)` and `m` the minimal polynomial over `K` of `u`.  It divides a
monic polynomial over `ℚ[T]`, so its coefficients are integral over `ℚ[T]`, hence lie in
`ℚ[T]`.  Mapped by `σ : T ↦ 1/T` it divides a monic polynomial over `ℚ[T]` too, so its
coefficients also lie in `ℚ[1/T]`.  A rational function in `ℚ[T] ∩ ℚ[1/T]` is constant
(compare degrees after `reflect`).  So `m` comes from a monic polynomial over `ℚ`.
No domain hypothesis on `L` is needed.
-/

open Polynomial

namespace OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2

noncomputable abbrev ψi : ℚ[X] →+* RatFunc ℚ :=
  Polynomial.eval₂RingHom (algebraMap ℚ (RatFunc ℚ)) (RatFunc.X⁻¹)

theorem alg_eval (p : ℚ[X]) :
    algebraMap ℚ[X] (RatFunc ℚ) p = p.eval₂ (algebraMap ℚ (RatFunc ℚ)) RatFunc.X := by
  conv_lhs => rw [← Polynomial.eval₂_C_X (p := p)]
  rw [Polynomial.hom_eval₂, RatFunc.algebraMap_X]
  congr 1
  exact RingHom.ext_rat _ _

theorem refl_key (a : ℚ[X]) (D : ℕ) (h : a.natDegree ≤ D) :
    ψi a * RatFunc.X ^ D = algebraMap ℚ[X] (RatFunc ℚ) (reflect D a) := by
  have hX : (RatFunc.X : RatFunc ℚ)⁻¹ ≠ 0 := inv_ne_zero RatFunc.X_ne_zero
  let _ : Invertible ((RatFunc.X : RatFunc ℚ)⁻¹) := invertibleOfNonzero hX
  have e := eval₂_reflect_mul_pow (algebraMap ℚ (RatFunc ℚ)) ((RatFunc.X : RatFunc ℚ)⁻¹) D a h
  rw [invOf_eq_inv, inv_inv] at e
  simp only [ψi, coe_eval₂RingHom]
  rw [alg_eval, ← e, mul_assoc, ← mul_pow, inv_mul_cancel₀ RatFunc.X_ne_zero, one_pow, mul_one]

theorem ψi_ne (p : ℚ[X]) (hp : p ≠ 0) : ψi p ≠ 0 := by
  intro h
  have e := refl_key p p.natDegree le_rfl
  rw [h, zero_mul] at e
  have e2 : reflect p.natDegree p = 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mp e.symm
  exact hp ((reflect_eq_zero_iff).mp e2)

noncomputable def σ : RatFunc ℚ →+* RatFunc ℚ :=
  RatFunc.liftRingHom ψi (by
    intro p hp
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact ψi_ne p (nonZeroDivisors.ne_zero hp))

theorem σ_alg (p : ℚ[X]) : σ (algebraMap ℚ[X] (RatFunc ℚ) p) = ψi p := by
  have := RatFunc.liftRingHom_apply_div ψi (by
    intro p hp
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact ψi_ne p (nonZeroDivisors.ne_zero hp)) p 1
  rw [map_one, div_one, map_one, div_one] at this
  exact this

theorem σ_comp_rat : σ.comp (algebraMap ℚ (RatFunc ℚ)) = algebraMap ℚ (RatFunc ℚ) :=
  RingHom.ext_rat _ _

theorem σ_X : σ RatFunc.X = RatFunc.X⁻¹ := by
  rw [← RatFunc.algebraMap_X, σ_alg]; simp [ψi]

theorem σ_ψi (p : ℚ[X]) : σ (ψi p) = algebraMap ℚ[X] (RatFunc ℚ) p := by
  simp only [ψi, coe_eval₂RingHom]
  rw [Polynomial.hom_eval₂, σ_comp_rat, map_inv₀, σ_X, inv_inv, alg_eval]

theorem σσ (x : RatFunc ℚ) : σ (σ x) = x := by
  have : σ.comp σ = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors ℚ[X])
    ext p
    · simp
    · simp [σ_X, map_inv₀]
  exact congrArg (fun f => f x) this

theorem both_const (a b : ℚ[X]) (h : algebraMap ℚ[X] (RatFunc ℚ) a = ψi b) :
    ∃ r : ℚ, algebraMap ℚ (RatFunc ℚ) r = algebraMap ℚ[X] (RatFunc ℚ) a := by
  have e := refl_key b b.natDegree le_rfl
  rw [← h, ← RatFunc.algebraMap_X, ← map_pow, ← map_mul] at e
  have e2 : a * X ^ b.natDegree = reflect b.natDegree b :=
    IsFractionRing.injective ℚ[X] (RatFunc ℚ) e
  by_cases ha : a = 0
  · exact ⟨0, by simp [ha]⟩
  · have hd : (a * X ^ b.natDegree).natDegree = a.natDegree + b.natDegree :=
      natDegree_mul_X_pow _ ha
    have hr : (reflect b.natDegree b).natDegree ≤ max b.natDegree b.natDegree :=
      natDegree_reflect_le
    rw [e2] at hd
    have h0 : a.natDegree = 0 := by
      rw [max_self] at hr; omega
    refine ⟨a.coeff 0, ?_⟩
    rw [eq_C_of_natDegree_eq_zero h0, RatFunc.algebraMap_C]
    simp

theorem const_gen {L : Type*} [CommRing L] [Algebra (RatFunc ℚ) L] [Algebra ℚ[X] L]
    [IsScalarTower ℚ[X] (RatFunc ℚ) L] [Algebra ℚ L]
    (u : L) (hu : IsIntegral ℚ[X] u)
    (hv : RingHom.IsIntegralElem ((algebraMap (RatFunc ℚ) L).comp ψi) u) :
    IsIntegral ℚ u := by
  have hK : IsIntegral (RatFunc ℚ) u := hu.tower_top
  set m := minpoly (RatFunc ℚ) u with hm
  have hmm : m.Monic := minpoly.monic hK
  obtain ⟨p, hpm, hp⟩ := hu
  obtain ⟨q, hqm, hq⟩ := hv
  have hdp : m ∣ p.map (algebraMap ℚ[X] (RatFunc ℚ)) := by
    apply minpoly.dvd
    rw [aeval_map_algebraMap, aeval_def]
    exact hp
  have hdq : m ∣ q.map ψi := by
    apply minpoly.dvd
    rw [aeval_def, eval₂_map]
    exact hq
  have hσq : (q.map ψi).map σ = q.map (algebraMap ℚ[X] (RatFunc ℚ)) := by
    rw [Polynomial.map_map]
    congr 1
    exact RingHom.ext (fun x => σ_ψi x)
  have hdq' : m.map σ ∣ q.map (algebraMap ℚ[X] (RatFunc ℚ)) := by
    rw [← hσq]; exact Polynomial.map_dvd σ hdq
  have hcoef : ∀ i, m.coeff i ∈ Set.range (algebraMap ℚ (RatFunc ℚ)) := by
    intro i
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      (isIntegral_coeff_of_dvd p m hpm hmm hdp i)
    obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      (isIntegral_coeff_of_dvd q (m.map σ) hqm (hmm.map σ) hdq' i)
    rw [coeff_map] at hb
    have hb' : m.coeff i = ψi b := by
      rw [← σσ (m.coeff i), ← hb, σ_alg]
    obtain ⟨r, hr⟩ := both_const a b (ha.trans hb')
    exact ⟨r, hr.trans ha⟩
  have hl : m ∈ lifts (algebraMap ℚ (RatFunc ℚ)) := (lifts_iff_coeff_lifts m).mpr hcoef
  obtain ⟨m0, hm0, -, hm0m⟩ := lifts_and_natDegree_eq_and_monic hl hmm
  refine ⟨m0, hm0m, ?_⟩
  have hr : (algebraMap (RatFunc ℚ) L).comp (algebraMap ℚ (RatFunc ℚ)) = algebraMap ℚ L :=
    RingHom.ext_rat _ _
  have h0 := minpoly.aeval (RatFunc ℚ) u
  rw [← hm, ← hm0, aeval_def, eval₂_map, hr] at h0
  exact h0

end OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2

theorem OMA.solution : OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro P hP g u hu hv
  exact OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2.const_gen u hu hv
