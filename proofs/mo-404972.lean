import OMAStatements.S_mo_404972

open OMA.S_mo_404972
open scoped TensorProduct
open Algebra IsLocalRing Polynomial

namespace OMA.P_mo_404972

lemma unramified_of_element {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (e : B ⊗[A] B) (he : Algebra.TensorProduct.lmul' (S := B) A e = 1)
    (hc : ∀ b : B, (b ⊗ₜ[A] (1 : B)) * e = ((1 : B) ⊗ₜ[A] b) * e) :
    FormallyUnramified A B := by
  rw [FormallyUnramified.iff_comp_injective]
  intro C _ _ I hI f g hfg
  let t : B ⊗[A] B →ₐ[A] C := Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)
  let q := Ideal.Quotient.mkₐ A I
  have hq : q.comp t = (q.comp f).comp (Algebra.TensorProduct.lmul' A) := by
    ext b <;> simp [t]
    exact (DFunLike.congr_fun hfg b).symm
  have ht : q (t e) = 1 := by
    have hh := DFunLike.congr_fun hq e
    simpa [he, q] using hh
  have hu : IsUnit (t e) := (IsNilpotent.isUnit_quotient_mk_iff ⟨2, hI⟩).mp
    (by change IsUnit (q (t e)); rw [ht]; exact isUnit_one)
  ext b
  have hh := congrArg t (hc b)
  simp [t] at hh
  exact hu.mul_right_cancel hh

lemma lift_etale {A T k : Type} [CommRing A] [HenselianLocalRing A] [CommRing T]
    [Algebra A T] [Etale A T] [Field k] [Algebra A k]
    (hs : Function.Surjective (algebraMap A k)) (r : T →ₐ[A] k) :
    ∃ s : T →ₐ[A] A, (Algebra.ofId A k).comp s = r := by
  let P := RingHom.ker r.toRingHom
  have hp : P.IsPrime := RingHom.ker_isPrime _
  obtain ⟨x, hx, hstd⟩ := IsEtaleAt.exists_isStandardEtale (R := A) P
  have hrx : IsUnit (r x) := isUnit_iff_ne_zero.mpr hx
  let r' : Localization.Away x →ₐ[A] k := IsLocalization.Away.liftAlgHom x hrx
  let D : StandardEtalePresentation A (Localization.Away x) :=
    IsStandardEtale.nonempty_standardEtalePresentation.some
  let t := r'.comp D.equivRing.symm.toAlgHom
  have h := D.P.hasMap_X.map t
  have hl : IsLocalHom (algebraMap A k) := IsLocalHom.of_surjective _ hs
  obtain ⟨a₀, ha₀⟩ := hs (t D.P.X)
  have h0 : D.f.eval a₀ ∈ maximalIdeal A := by
    rw [← IsLocalRing.ker_eq_maximalIdeal (algebraMap A k) hs, RingHom.mem_ker,
      ← eval₂_at_apply, ha₀]
    exact h.1
  have hd : IsUnit (D.f.derivative.eval a₀) := by
    apply IsUnit.of_map (algebraMap A k) _
    rw [← eval₂_at_apply, ha₀]
    exact h.isUnit_derivative_f
  obtain ⟨a, ha, ham⟩ := HenselianLocalRing.is_henselian D.f D.monic_f a₀ h0 hd
  have ha' : algebraMap A k a = t D.P.X := by
    rw [← IsLocalRing.ker_eq_maximalIdeal (algebraMap A k) hs, RingHom.mem_ker,
      map_sub, sub_eq_zero, ha₀] at ham
    exact ham
  have hh : D.P.HasMap a := by
    refine ⟨by simpa [Polynomial.aeval_def] using ha, ?_⟩
    have hg := h.2
    have heq : algebraMap A k (aeval a D.g) = aeval (t D.P.X) D.g := by
      rw [← ha', aeval_algebraMap_apply]
    exact IsUnit.of_map (algebraMap A k) _ (by rw [heq]; exact hg)
  let s' := D.P.lift a hh
  have hr : (Algebra.ofId A k).comp s' = t := by
    apply D.P.hom_ext
    simpa [s'] using ha'
  let s := (s'.comp D.equivRing.toAlgHom).comp (IsScalarTower.toAlgHom A T (Localization.Away x))
  refine ⟨s, ?_⟩
  ext z
  have hz := DFunLike.congr_fun hr (D.equivRing (algebraMap T (Localization.Away x) z))
  simpa [s, t, r', IsLocalization.Away.liftAlgHom_apply] using hz

lemma connected_finite_local {A B : Type} [CommRing A] [HenselianLocalRing A]
    [CommRing B] [Algebra A B] [Module.Finite A B] [Nontrivial B]
    (hconn : ∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1) : IsLocalRing B := by
  obtain ⟨q, hq⟩ := Ideal.exists_maximal B
  let p := maximalIdeal A
  have hqp : q.LiesOver p := ⟨(IsLocalRing.eq_maximalIdeal
    (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal q)).symm⟩
  obtain ⟨T, _, _, _, P, _, _, e, he, Q, _, _, hQq, heQ, hP, _, huniq⟩ :=
    Algebra.exists_etale_isIdempotentElem_forall_liesOver_eq p q
  let E : p.ResidueField ≃ₐ[A] P.ResidueField := AlgEquiv.ofBijective _ hP
  let r : T →ₐ[A] p.ResidueField := E.symm.toAlgHom.comp (IsScalarTower.toAlgHom A T P.ResidueField)
  have hrker : RingHom.ker r.toRingHom = P := by
    ext z
    change E.symm (algebraMap T P.ResidueField z) = 0 ↔ z ∈ P
    rw [← map_zero E.symm, E.symm.injective.eq_iff, Ideal.algebraMap_residueField_eq_zero]
  obtain ⟨s, hs⟩ := lift_etale p.algebraMap_residueField_surjective r
  have hsp : p.comap s.toRingHom = P := by
    rw [← hrker]
    ext z
    have hz := DFunLike.congr_fun hs z
    change s z ∈ p ↔ r z = 0
    rw [← hz]
    exact Ideal.algebraMap_residueField_eq_zero.symm
  let f : T ⊗[A] B →ₐ[A] B :=
    Algebra.TensorProduct.lift ((Algebra.ofId A B).comp s) (AlgHom.id A B)
      (fun _ _ => Commute.all _ _)
  have pull (J : Ideal B) [J.IsMaximal] : (J.comap f.toRingHom).LiesOver P := by
    constructor
    symm
    change J.comap (f.toRingHom.comp (algebraMap T (T ⊗[A] B))) = P
    rw [show f.toRingHom.comp (algebraMap T (T ⊗[A] B)) =
      (algebraMap A B).comp s.toRingHom by ext z; simp [f]]
    rw [← Ideal.comap_comap, IsLocalRing.eq_maximalIdeal
      (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal J), hsp]
  have right (J : Ideal B) :
      (J.comap f.toRingHom).comap Algebra.TensorProduct.includeRight.toRingHom = J := by
    ext z
    simp [f, Ideal.mem_comap]
  have hQ : q.comap f.toRingHom = Q := by
    have := pull q
    exact Ideal.eq_of_comap_eq_comap_of_bijective_residueFieldMap hP _ _
      ((right q).trans hQq.symm)
  have he1 : f e = 1 := by
    rcases hconn (f e) (he.map f) with hz | ho
    · exfalso
      apply heQ
      rw [← hQ]
      exact show f e ∈ q from hz.symm ▸ q.zero_mem
    · exact ho
  apply IsLocalRing.of_unique_max_ideal
  refine ⟨q, hq, ?_⟩
  intro J hJ
  have := pull J
  have hh := huniq (J.comap f.toRingHom) inferInstance inferInstance
    (show f e ∉ J by rw [he1]; exact Ideal.one_notMem J)
  rw [← right J, hh, hQq]

end OMA.P_mo_404972

open OMA.P_mo_404972

theorem OMA.solution : type_of% @OMA.S_mo_404972.main := by
  intro A B _ _ _ _ _ _ ⟨e, he, hc⟩ hi hconn
  have : Nontrivial B := hi.nontrivial
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).2 hi
  have : FormallyUnramified A B := unramified_of_element e he hc
  have : IsLocalRing B := connected_finite_local (A := A) hconn
  have hsur := (IsSepClosed.algebraMap_bijective (ResidueField A) (ResidueField B)).2
  refine ⟨hi, ?_⟩
  change Function.Surjective (Algebra.linearMap A B)
  rw [← LinearMap.range_eq_top, ← top_le_iff]
  apply Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top (maximalIdeal_le_jacobson _)
  rw [Ideal.smul_top_eq_map, FormallyUnramified.map_maximalIdeal]
  rintro b -
  obtain ⟨a, ha⟩ := hsur (residue B b)
  obtain ⟨a, rfl⟩ := residue_surjective a
  rw [← ResidueField.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply A B, ResidueField.algebraMap_eq,
    ← sub_eq_zero, ← map_sub, residue_eq_zero_iff] at ha
  rw [← sub_sub_self (algebraMap A B a) b]
  exact sub_mem (Submodule.mem_sup_left ⟨_, rfl⟩) (Submodule.mem_sup_right ha)
