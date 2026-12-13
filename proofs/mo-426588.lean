import OMAStatements.S_mo_426588

open OMA.S_mo_426588
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped DualNumber

namespace OMA.P_mo_426588

lemma neg_one_ne : (-1 : K) ≠ 1 := by
  haveI : CharP K 3 := inferInstance
  exact Ring.neg_one_ne_one_of_char_ne_two (by rw [ringChar.eq K 3]; decide)

lemma sign_fst (x : R) : (signChange x).fst = x.fst := by
  exact TrivSqZeroExt.fst_map _ _

lemma sign_snd (x : R) : (signChange x).snd = -x.snd := by
  change (TrivSqZeroExt.map (-(LinearMap.id : K →ₗ[K] K)) x).snd = -x.snd
  simp

lemma no_poly (p : Polynomial R) (hp : ∀ x : R, p.eval x = signChange x) : False := by
  let φ : R →+* K := (TrivSqZeroExt.fstHom K K K).toRingHom
  have hmap : p.map φ = Polynomial.X := by
    apply Polynomial.funext
    intro a
    have h := congrArg φ (hp (TrivSqZeroExt.inl a))
    rw [← Polynomial.eval_map_apply] at h
    change (p.map φ).eval (TrivSqZeroExt.inl a : R).fst = (signChange (TrivSqZeroExt.inl a)).fst at h
    simpa only [sign_fst, TrivSqZeroExt.fst_inl, Polynomial.eval_X] using h
  have hd : φ (p.derivative.eval 0) = 1 := by
    rw [← Polynomial.eval_map_apply, ← Polynomial.derivative_map, hmap]
    simp
  have hz : p.eval 0 = 0 := by simpa using hp 0
  have he := Polynomial.eval_add_of_sq_eq_zero p 0 (ε : R)
    (by rw [pow_two, DualNumber.eps_mul_eps])
  rw [zero_add, hz, zero_add, hp] at he
  have hs := congrArg TrivSqZeroExt.snd he
  rw [sign_snd, DualNumber.snd_eps, TrivSqZeroExt.snd_mul] at hs
  have : (-1 : K) = 1 := by
    change (p.derivative.eval 0).fst = 1 at hd
    simpa [DualNumber.snd_eps, DualNumber.fst_eps, hd] using hs
  exact neg_one_ne this

end OMA.P_mo_426588

open OMA.P_mo_426588

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_426588.main := by
  classical
  refine ⟨?_, ?_, ?_, sign_fst, ?_, ?_, ?_⟩
  · haveI : Module.Finite K R := by
      change Module.Finite K (K × K)
      infer_instance
    exact IsArtinianRing.of_finite K R
  · let e := AffineSpace.SpecIso PUnit (CommRingCat.of R)
    haveI hfinite : LocallyOfFiniteType (e.inv ≫ projection) := by
      change LocallyOfFiniteType ((AffineSpace.SpecIso PUnit (CommRingCat.of R)).inv ≫ projection)
      rw [AffineSpace.SpecIso_inv_over]
      apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      exact (RingHom.finiteType_algebraMap (A := CommRingCat.of R)
        (B := MvPolynomial PUnit (CommRingCat.of R))).mpr inferInstance
    haveI : LocallyOfFiniteType (e.hom ≫ (e.inv ≫ projection)) := inferInstance
    simpa only [Iso.hom_inv_id_assoc] using this
  · let φ : R →+* K := (TrivSqZeroExt.fstHom K K K).toRingHom
    letI : IsLocalHom φ := ⟨fun x hx => TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr hx⟩
    let ψ := IsLocalRing.ResidueField.lift φ
    refine ⟨RingEquiv.ofBijective ψ ⟨ψ.injective, ?_⟩⟩
    intro a
    refine ⟨IsLocalRing.residue R (TrivSqZeroExt.inl a), ?_⟩
    rw [IsLocalRing.ResidueField.lift_residue_apply]
    rfl
  · intro x
    apply TrivSqZeroExt.ext
    · simp only [sign_fst]
    · simp only [sign_snd, neg_neg]
  · intro h
    have he := congrArg (fun f : R → R => (f (ε : R)).snd) h
    change (signChange (ε : R)).snd = (ε : R).snd at he
    rw [sign_snd, DualNumber.snd_eps] at he
    exact neg_one_ne he
  · rintro ⟨f, hf, h⟩
    let e := AffineSpace.SpecIso PUnit (CommRingCat.of R)
    let g := e.inv ≫ f ≫ pullback.fst projection signOnBase ≫ e.hom
    obtain ⟨φ, hφ⟩ := Spec.map_surjective g
    let q := φ.hom (MvPolynomial.X PUnit.unit)
    let p := MvPolynomial.uniqueAlgEquiv (R := R) PUnit q
    apply no_poly p
    intro x
    have hh := congrArg (fun z : base ⟶ twistedLine =>
      z ≫ pullback.fst projection signOnBase ≫ e.hom) (h x)
    change (linePoint x ≫ f) ≫ _ ≫ _ = _ at hh
    simp only [connectingPoint, Category.assoc, pullback.lift_fst_assoc] at hh
    have hcomp : Spec.map (CommRingCat.ofHom (MvPolynomial.eval (fun _ : PUnit => x))) ≫
        Spec.map φ = signOnBase ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.eval (fun _ : PUnit => x))) := by
      rw [hφ]
      simpa [g, e, linePoint, Category.assoc] using hh
    rw [← Spec.map_comp, ← Spec.map_comp] at hcomp
    have hring := Spec.map_injective hcomp
    have hv := congrArg (fun k => k.hom (MvPolynomial.X PUnit.unit)) hring
    change MvPolynomial.eval (fun _ : PUnit => x) q =
      signChange (MvPolynomial.eval (fun _ : PUnit => x) (MvPolynomial.X PUnit.unit)) at hv
    rw [MvPolynomial.eval_X] at hv
    rw [Polynomial.eval, MvPolynomial.eval₂_const_uniqueAlgEquiv]
    exact hv
