import OMAStatements.S_mo_353119

open OMA.S_mo_353119
open MvPolynomial

namespace OMA.P_mo_353119

private noncomputable def equation {R : Type} [CommRing R] (a : R) :
    MvPolynomial (Fin 2) R :=
  X 1 * (X 1 - C a * X 0)

private noncomputable def collisionIdeal : Ideal (FamilyRing 2) :=
  Ideal.span {equation (Polynomial.X : Base)}

private noncomputable def coordinates (R : Type) [CommRing R] :
    MvPolynomial (Fin 2) R ≃ₐ[R] Polynomial (Polynomial R) :=
  (Polynomial.Bivariate.equivMvPolynomial R).symm

private noncomputable def secondRoot : Polynomial Base :=
  Polynomial.C Polynomial.X * Polynomial.X

private lemma secondRoot_ne_zero : secondRoot ≠ 0 :=
  mul_ne_zero (Polynomial.C_ne_zero.mpr Polynomial.X_ne_zero) Polynomial.X_ne_zero

private lemma product_dvd_iff_eval {D : Type} [CommRing D] [IsDomain D]
    {s : D} (hs : s ≠ 0) (p : Polynomial D) :
    Polynomial.X * (Polynomial.X - Polynomial.C s) ∣ p ↔
      p.eval 0 = 0 ∧ p.eval s = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    simp
  · rintro ⟨hzero, hsroot⟩
    obtain ⟨q, rfl⟩ : Polynomial.X ∣ p := by
      simpa only [Polynomial.C_0, sub_zero] using
        (Polynomial.dvd_iff_isRoot.mpr (show p.IsRoot 0 from hzero))
    have hs' : q.eval s = 0 := by
      simpa [Polynomial.eval_mul, hs] using hsroot
    obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr (show q.IsRoot s from hs')
    exact ⟨r, by rw [hr, mul_assoc]⟩

private lemma mem_collisionIdeal (p : FamilyRing 2) :
    p ∈ collisionIdeal ↔
      (coordinates Base p).eval 0 = 0 ∧ (coordinates Base p).eval secondRoot = 0 := by
  rw [collisionIdeal, Ideal.mem_span_singleton, ← map_dvd_iff (coordinates Base)]
  simpa [coordinates, equation, secondRoot] using
    product_dvd_iff_eval secondRoot_ne_zero (coordinates Base p)

private lemma collisionIdeal_radical : collisionIdeal.IsRadical := by
  rw [Ideal.isRadical_iff_pow_one_lt 2 (by decide)]
  intro p hp
  rw [mem_collisionIdeal] at hp ⊢
  simpa [map_pow, Polynomial.eval_pow] using hp

private lemma collisionIdeal_flat : Module.Flat Base (FamilyRing 2 ⧸ collisionIdeal) := by
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout,
    ← Submodule.isTorsionFree_iff_torsion_eq_bot, Module.isTorsionFree_iff_smul_eq_zero]
  intro a z hz
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hmul : Ideal.Quotient.mk collisionIdeal (C a * p) = 0 := by
    change Ideal.Quotient.mk collisionIdeal (a • p) = 0 at hz
    simpa only [Algebra.smul_def, MvPolynomial.algebraMap_eq] using hz
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_collisionIdeal] at hmul
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_collisionIdeal]
  simpa [coordinates, Polynomial.eval_mul, ha] using hmul

private lemma fiber_collisionIdeal (c : ℂ) :
    fiber collisionIdeal c = Ideal.span {equation c} := by
  simp [fiber, collisionIdeal, Ideal.map_span, equation, Polynomial.coe_evalRingHom]

private noncomputable def scaleHom (a : ℂ) : FiberRing 2 →ₐ[ℂ] FiberRing 2 :=
  aeval ![C a * X 0, X 1]

@[simp] private lemma scaleHom_zero (a : ℂ) : scaleHom a (X 0) = C a * X 0 := by
  simp [scaleHom]

@[simp] private lemma scaleHom_one (a : ℂ) : scaleHom a (X 1) = X 1 := by
  simp [scaleHom]

private lemma scaleHom_comp (a b : ℂ) (h : a * b = 1) :
    (scaleHom a).comp (scaleHom b) = AlgHom.id ℂ (FiberRing 2) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · change scaleHom a (scaleHom b (X 0)) = X 0
    simp only [scaleHom_zero, map_mul, algHom_C, MvPolynomial.algebraMap_eq]
    rw [← mul_assoc, ← map_mul, mul_comm b a, h, map_one, one_mul]
  · change scaleHom a (scaleHom b (X 1)) = X 1
    simp

private noncomputable def fiberEquivToOne (c : ℂ) (hc : c ≠ 0) :
    (FiberRing 2 ⧸ fiber collisionIdeal c) ≃ₐ[ℂ]
      (FiberRing 2 ⧸ fiber collisionIdeal 1) := by
  let e := AlgEquiv.ofAlgHom (scaleHom c⁻¹) (scaleHom c)
    (scaleHom_comp _ _ (inv_mul_cancel₀ hc)) (scaleHom_comp _ _ (mul_inv_cancel₀ hc))
  apply Ideal.quotientEquivAlg _ _ e
  rw [fiber_collisionIdeal, fiber_collisionIdeal, Ideal.map_span, Set.image_singleton]
  have he : e (equation c) = equation 1 := by
    change scaleHom c⁻¹ (equation c) = equation 1
    simp only [equation, map_mul, map_sub, scaleHom_one, scaleHom_zero, algHom_C,
      MvPolynomial.algebraMap_eq, map_one, one_mul]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  change Ideal.span {equation 1} = Ideal.span {e (equation c)}
  rw [he]

private lemma collisionIdeal_isFlatFamily : IsFlatFamily collisionIdeal := by
  refine ⟨?_, collisionIdeal_radical, collisionIdeal_flat, ?_⟩
  · let : GradedAlgebra (homogeneousSubmodule (Fin 2) Base) := MvPolynomial.gradedAlgebra
    apply Ideal.homogeneous_span
    intro p hp
    have hp' : p = equation (Polynomial.X : Base) := hp
    subst p
    exact ⟨2, (isHomogeneous_X Base 1).mul
      ((isHomogeneous_X Base 1).sub ((isHomogeneous_X Base 0).C_mul Polynomial.X))⟩
  · intro c d hc hd
    exact ⟨(fiberEquivToOne c hc).trans (fiberEquivToOne d hd).symm⟩

private lemma fiber_zero :
    fiber collisionIdeal 0 = Ideal.span {(X 1 : FiberRing 2) ^ 2} := by
  rw [fiber_collisionIdeal]
  simp [equation, pow_two]

private lemma variable_not_mem_fiber_zero : (X 1 : FiberRing 2) ∉ fiber collisionIdeal 0 := by
  rw [fiber_zero, Ideal.mem_span_singleton, ← map_dvd_iff (coordinates ℂ)]
  simp only [map_pow, coordinates, Polynomial.Bivariate.equivMvPolynomial_symm_X_1]
  intro h
  have hdeg := Polynomial.natDegree_le_of_dvd h Polynomial.X_ne_zero
  simp at hdeg

private lemma collisionIdeal_hasNoGroebnerFibers : ¬ HasGroebnerFibers collisionIdeal := by
  rintro ⟨J, K, _, hK, _, ⟨e⟩, _⟩
  let : IsReduced (FiberRing 2 ⧸ K) := (Ideal.isRadical_iff_quotient_reduced K).mp hK
  let z := Ideal.Quotient.mk (fiber collisionIdeal 0) (X 1)
  have hsq : z ^ 2 = 0 := by
    rw [show z = Ideal.Quotient.mk (fiber collisionIdeal 0) (X 1) from rfl,
      ← map_pow, Ideal.Quotient.eq_zero_iff_mem, fiber_zero]
    exact Ideal.mem_span_singleton_self _
  have hnil : IsNilpotent (e z) := ⟨2, by rw [← map_pow, hsq, map_zero]⟩
  have hzero : z = 0 := e.injective (by simpa only [map_zero] using hnil.eq_zero)
  exact variable_not_mem_fiber_zero (Ideal.Quotient.eq_zero_iff_mem.mp hzero)

end OMA.P_mo_353119

theorem OMA.solution : type_of% @OMA.S_mo_353119.main := by
  exact ⟨2, _, OMA.P_mo_353119.collisionIdeal_isFlatFamily,
    OMA.P_mo_353119.collisionIdeal_hasNoGroebnerFibers⟩
