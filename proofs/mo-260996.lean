import OMAStatements.S_mo_260996

namespace Mo260996

universe u v

@[simp]
theorem regularAction_apply {G : Type u} [Group G] (g : G) (f : G → ℂ) (x : G) :
    regularAction G g f x = f (g⁻¹ * x) := rfl

theorem regular_scalarInvariants (G : Type u) [Group G] :
    ScalarInvariants (regularAction G) := by
  intro f h
  use f 1
  ext x
  change f 1 = f x
  simpa only [regularAction_apply, inv_mul_cancel] using congrFun (h x) x

theorem regular_etale (G : Type u) [Finite G] : Algebra.Etale ℂ (G → ℂ) := by
  infer_instance

section Spectrum

variable {G : Type u} {A : Type v} [Group G] [CommRing A] [Algebra ℂ A]

def spectrumMove (action : G →* (A ≃ₐ[ℂ] A)) (g : G) (p : PrimeSpectrum A) :
    PrimeSpectrum A :=
  p.comap (action g⁻¹).toAlgHom.toRingHom

@[simp]
theorem spectrumMove_one (action : G →* (A ≃ₐ[ℂ] A)) (p : PrimeSpectrum A) :
    spectrumMove action 1 p = p := by
  rw [spectrumMove, inv_one, map_one]
  rfl

theorem spectrumMove_mul (action : G →* (A ≃ₐ[ℂ] A)) (g h : G) (p : PrimeSpectrum A) :
    spectrumMove action (g * h) p = spectrumMove action g (spectrumMove action h p) := by
  unfold spectrumMove
  rw [← PrimeSpectrum.comap_comp_apply]
  congr 1
  ext a
  simp [mul_inv_rev, AlgEquiv.mul_apply]

variable [Algebra.EssFiniteType ℂ A] [Algebra.FormallyEtale ℂ A]

noncomputable def spectrumCoords : A ≃ₐ[ℂ] (PrimeSpectrum A → ℂ) :=
  Algebra.FormallyEtale.equivPiOfIsSepClosed ℂ A

theorem spectrumCoords_action (action : G →* (A ≃ₐ[ℂ] A))
    (g : G) (a : A) (p : PrimeSpectrum A) :
    spectrumCoords (action g a) p = spectrumCoords a (spectrumMove action g⁻¹ p) := by
  simpa [spectrumCoords, spectrumMove] using
    (Algebra.FormallyEtale.equivPiOfIsSepClosed_comap (action g).toAlgHom a p).symm

theorem spectrum_transitive (action : G →* (A ≃ₐ[ℂ] A))
    (h : ScalarInvariants action) (p : PrimeSpectrum A) :
    Function.Surjective (fun g : G => spectrumMove action g p) := by
  classical
  let f : PrimeSpectrum A → ℂ := fun q =>
    if ∃ g : G, spectrumMove action g p = q then 1 else 0
  have hshift (g : G) (q : PrimeSpectrum A) :
      (∃ k : G, spectrumMove action k p = spectrumMove action g q) ↔
        (∃ k : G, spectrumMove action k p = q) := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨g⁻¹ * k, ?_⟩
      rw [spectrumMove_mul, hk, ← spectrumMove_mul, inv_mul_cancel, spectrumMove_one]
    · rintro ⟨k, rfl⟩
      exact ⟨g * k, spectrumMove_mul action g k p⟩
  let a := (spectrumCoords (A := A)).symm f
  have ha : spectrumCoords a = f := AlgEquiv.apply_symm_apply _ _
  have hfixed (g : G) : action g a = a := by
    apply (spectrumCoords (A := A)).injective
    ext q
    rw [spectrumCoords_action, ha]
    simp only [f, hshift]
  obtain ⟨z, hz⟩ := h a hfixed
  have hconstant (q : PrimeSpectrum A) : f q = z := by
    rw [← ha, ← hz, AlgEquiv.commutes]
    rfl
  have hfp : f p = 1 := by
    have hp : ∃ g : G, spectrumMove action g p = p := ⟨1, spectrumMove_one action p⟩
    simp [f, hp]
  intro q
  by_contra hq
  have hfq : f q = 0 := by simp [f, hq]
  exact zero_ne_one (hfq.symm.trans ((hconstant q).trans ((hconstant p).symm.trans hfp)))

theorem finrank_le_card [Fintype G] [Nontrivial A]
    (action : G →* (A ≃ₐ[ℂ] A)) (h : ScalarInvariants action) :
    Module.finrank ℂ A ≤ Fintype.card G := by
  classical
  let finiteA : Module.Finite ℂ A := Algebra.FormallyUnramified.finite_of_free ℂ A
  let artinianA : IsArtinianRing A := isArtinian_of_tower ℂ inferInstance
  let finiteSpectrum := Fintype.ofFinite (PrimeSpectrum A)
  let p : PrimeSpectrum A := Classical.choice (PrimeSpectrum.nonempty_iff_nontrivial.mpr inferInstance)
  rw [(spectrumCoords (A := A)).toLinearEquiv.finrank_eq, Module.finrank_pi]
  exact Fintype.card_le_of_surjective _ (spectrum_transitive action h p)

theorem equivariantIso_regular [Fintype G] [Nontrivial A]
    (action : G →* (A ≃ₐ[ℂ] A)) (h : ScalarInvariants action)
    (hmax : Fintype.card G ≤ Module.finrank ℂ A) :
    ∃ e : A ≃ₐ[ℂ] (G → ℂ), ∀ g a, e (action g a) = regularAction G g (e a) := by
  classical
  let finiteA : Module.Finite ℂ A := Algebra.FormallyUnramified.finite_of_free ℂ A
  let artinianA : IsArtinianRing A := isArtinian_of_tower ℂ inferInstance
  let finiteSpectrum := Fintype.ofFinite (PrimeSpectrum A)
  let p : PrimeSpectrum A := Classical.choice (PrimeSpectrum.nonempty_iff_nontrivial.mpr inferInstance)
  let orbit : G → PrimeSpectrum A := fun g => spectrumMove action g p
  have hsurj : Function.Surjective orbit := spectrum_transitive action h p
  have hcard : Fintype.card G ≤ Fintype.card (PrimeSpectrum A) := by
    rw [(spectrumCoords (A := A)).toLinearEquiv.finrank_eq, Module.finrank_pi] at hmax
    exact hmax
  have hbij : Function.Bijective orbit :=
    ⟨(Fintype.bijective_iff_surjective_and_card orbit).mpr ⟨hsurj,
      le_antisymm hcard (Fintype.card_le_of_surjective _ hsurj)⟩ |>.1, hsurj⟩
  let index := Equiv.ofBijective orbit hbij
  refine ⟨spectrumCoords.trans (pullbackCoords index),
    ?_⟩
  intro g a
  funext x
  change spectrumCoords (action g a) (orbit x) = spectrumCoords a (orbit (g⁻¹ * x))
  rw [spectrumCoords_action]
  exact congrArg (spectrumCoords a) (spectrumMove_mul action g⁻¹ x p).symm

end Spectrum

section Diagonal

open scoped TensorProduct
open Algebra

variable {G : Type u} {A : Type v} [Group G] [CommRing A] [Algebra ℂ A]
/-- The tensor corresponding to a bimodule section of multiplication evaluated at one. -/
def IsSeparationTensor (e : A ⊗[ℂ] A) : Prop :=
  TensorProduct.lmul' ℂ e = 1 ∧
    ∀ a : A, (a ⊗ₜ[ℂ] (1 : A)) * e = ((1 : A) ⊗ₜ[ℂ] a) * e

/-- Equivariant separability of the commutative algebra object. -/
def HasEquivariantDiagonal (action : G →* (A ≃ₐ[ℂ] A)) : Prop :=
  ∃ e : A ⊗[ℂ] A, IsSeparationTensor e ∧
    ∀ g : G, Algebra.TensorProduct.map (action g).toAlgHom (action g).toAlgHom e = e

theorem hasEquivariantDiagonal_iff_hasEquivariantBimoduleSection
    (action : G →* (A ≃ₐ[ℂ] A)) :
    HasEquivariantDiagonal action ↔ HasEquivariantBimoduleSection action := by
  constructor
  · rintro ⟨e, he, hact⟩
    let left : A →ₐ[ℂ] A ⊗[ℂ] A := TensorProduct.includeLeft
    let lift := (LinearMap.mulRight ℂ e).comp left.toLinearMap
    refine ⟨lift, ?_, ?_, ?_, ?_⟩
    · intro a
      change TensorProduct.lmul' ℂ ((a ⊗ₜ[ℂ] (1 : A)) * e) = a
      simp [he.1]
    · intro a b
      change ((a * b) ⊗ₜ[ℂ] (1 : A)) * e = (a ⊗ₜ[ℂ] (1 : A)) * ((b ⊗ₜ[ℂ] (1 : A)) * e)
      rw [← mul_assoc, TensorProduct.tmul_mul_tmul, one_mul]
    · intro a b
      change ((a * b) ⊗ₜ[ℂ] (1 : A)) * e = ((1 : A) ⊗ₜ[ℂ] b) * ((a ⊗ₜ[ℂ] (1 : A)) * e)
      rw [mul_left_comm, ← he.2 b, ← mul_assoc, TensorProduct.tmul_mul_tmul, one_mul]
    · intro g a
      change Algebra.TensorProduct.map (action g).toAlgHom (action g).toAlgHom
        ((a ⊗ₜ[ℂ] (1 : A)) * e) = ((action g a) ⊗ₜ[ℂ] (1 : A)) * e
      rw [map_mul, Algebra.TensorProduct.map_tmul, map_one, hact g]
      rfl
  · rintro ⟨lift, hsection, hleft, hright, hact⟩
    refine ⟨lift 1, ⟨hsection 1, ?_⟩, ?_⟩
    · intro a
      rw [← hleft, ← hright, mul_one, one_mul]
    · intro g
      rw [hact, map_one]

theorem eq_of_separationTensor {e f : A ⊗[ℂ] A}
    (he : IsSeparationTensor e) (hf : IsSeparationTensor f) : e = f := by
  have absorb (d x : A ⊗[ℂ] A) (hd : IsSeparationTensor d) :
      x * d = (TensorProduct.lmul' ℂ x ⊗ₜ[ℂ] (1 : A)) * d := by
    induction x using _root_.TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      calc
        (a ⊗ₜ[ℂ] b) * d = (a ⊗ₜ[ℂ] (1 : A)) * (((1 : A) ⊗ₜ[ℂ] b) * d) := by
          rw [← mul_assoc, TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        _ = (TensorProduct.lmul' ℂ (a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] (1 : A)) * d := by
          rw [← hd.2 b, ← mul_assoc, TensorProduct.tmul_mul_tmul, mul_one,
            TensorProduct.lmul'_apply_tmul]
    | add a b ha hb =>
      simp only [add_mul, map_add, _root_.TensorProduct.add_tmul, ha, hb]
  calc
    e = f * e := by simpa [hf.1, ← TensorProduct.one_def] using (absorb e f he).symm
    _ = e * f := mul_comm f e
    _ = f := by simpa [he.1, ← TensorProduct.one_def] using absorb f e hf

theorem equivariant_of_separationTensor {e : A ⊗[ℂ] A} (he : IsSeparationTensor e)
    (s : A ≃ₐ[ℂ] A) : Algebra.TensorProduct.map s.toAlgHom s.toAlgHom e = e := by
  have hmap (x : A ⊗[ℂ] A) :
      TensorProduct.lmul' ℂ (Algebra.TensorProduct.map s.toAlgHom s.toAlgHom x) =
        s (TensorProduct.lmul' ℂ x) := by
    induction x using _root_.TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  apply eq_of_separationTensor _ he
  refine ⟨by rw [hmap, he.1, map_one], ?_⟩
  intro a
  have h := congrArg (Algebra.TensorProduct.map s.toAlgHom s.toAlgHom) (he.2 (s.symm a))
  have hs : s.toAlgHom (s.symm a) = a := s.apply_symm_apply a
  simpa only [map_mul, Algebra.TensorProduct.map_tmul, map_one, hs] using h

theorem formallyEtale_of_hasEquivariantDiagonal [EssFiniteType ℂ A]
    (action : G →* (A ≃ₐ[ℂ] A)) (h : HasEquivariantDiagonal action) :
    FormallyEtale ℂ A := by
  obtain ⟨e, he, _⟩ := h
  apply (FormallyEtale.iff_formallyUnramified_of_field (K := ℂ) (A := A)).mpr
  constructor
  let d := KaehlerDifferential.D ℂ A
  have hd (a : A) : d a = 0 := by
    have hcomp := congrArg d.tensorProductTo (he.2 a)
    simp only [Derivation.tensorProductTo_mul, TensorProduct.lmul'_apply_tmul,
      Derivation.tensorProductTo_tmul, he.1, mul_one, one_mul, Derivation.map_one_eq_zero,
      smul_zero, one_smul, add_zero] at hcomp
    exact add_left_cancel (hcomp.symm.trans (add_zero _).symm)
  apply (subsingleton_iff_forall_eq 0).mpr
  intro x
  suffices htop : (⊤ : Submodule A (KaehlerDifferential ℂ A)) ≤ ⊥ from htop trivial
  rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  exact hd a

theorem hasEquivariantDiagonal_of_formallyEtale [EssFiniteType ℂ A] [FormallyEtale ℂ A]
    (action : G →* (A ≃ₐ[ℂ] A)) : HasEquivariantDiagonal action := by
  classical
  let finiteA : Module.Finite ℂ A := FormallyUnramified.finite_of_free ℂ A
  let artinianA : IsArtinianRing A := isArtinian_of_tower ℂ inferInstance
  let finiteSpectrum := Fintype.ofFinite (PrimeSpectrum A)
  let chart := spectrumCoords (A := A)
  let coordinate (i : PrimeSpectrum A) : A := chart.symm (Pi.single i 1)
  have hchart (i : PrimeSpectrum A) : chart (coordinate i) = Pi.single i 1 :=
    chart.apply_symm_apply _
  let e : A ⊗[ℂ] A := ∑ i, coordinate i ⊗ₜ[ℂ] coordinate i
  have he : IsSeparationTensor e := by
    refine ⟨?_, ?_⟩
    · change TensorProduct.lmul' ℂ (∑ i, coordinate i ⊗ₜ[ℂ] coordinate i) = 1
      apply chart.injective
      rw [map_sum, map_sum, map_one]
      funext q
      simp [TensorProduct.lmul'_apply_tmul, map_mul, hchart, Pi.single_apply]
    · intro a
      have hm (i : PrimeSpectrum A) : a * coordinate i = chart a i • coordinate i := by
        apply chart.injective
        have hsmul : chart (chart a i • coordinate i) = chart a i • chart (coordinate i) :=
          chart.toLinearEquiv.map_smul _ _
        rw [map_mul, hsmul, hchart]
        funext q
        by_cases hi : q = i
        · subst q
          simp
        · simp [hi]
      change (_ : A ⊗[ℂ] A) * (∑ i, coordinate i ⊗ₜ[ℂ] coordinate i) = _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [TensorProduct.tmul_mul_tmul, one_mul, hm, _root_.TensorProduct.smul_tmul]
  exact ⟨e, he, fun g => equivariant_of_separationTensor he (action g)⟩

theorem regular_hasEquivariantDiagonal (G : Type u) [Group G] [Finite G] :
    HasEquivariantDiagonal (regularAction G) := by
  have : Etale ℂ (G → ℂ) := regular_etale G
  exact hasEquivariantDiagonal_of_formallyEtale (regularAction G)
end Diagonal
end Mo260996

namespace TensorSpectrum

open scoped TensorProduct
open Module
section TensorMaps

variable {I A S : Type*} [Fintype I] [CommRing A] [Algebra ℂ A]
  [CommRing S] [Algebra ℂ S]
@[simp]
theorem tensorProductMap_tprod (f : I → A →ₐ[ℂ] S) (a : I → A) :
    tensorProductMap f (PiTensorProduct.tprod ℂ a) = ∏ i, f i (a i) := by
  change PiTensorProduct.lift _ (PiTensorProduct.tprod ℂ a) = _
  rw [PiTensorProduct.lift.tprod]
  rfl

omit [Fintype I] in
private theorem tprod_algHom_ext {f g : TensorPower I A →ₐ[ℂ] S}
    (h : ∀ a : I → A, f (PiTensorProduct.tprod ℂ a) = g (PiTensorProduct.tprod ℂ a)) : f = g := by
  apply AlgHom.toLinearMap_injective
  exact PiTensorProduct.ext (MultilinearMap.ext h)

end TensorMaps
section Fixed

variable {G I A : Type*} [Group G] [Fintype I] [CommRing A] [Algebra ℂ A]
omit [Fintype I] in
@[simp]
theorem tensorAction_tprod (α : G →* (A ≃ₐ[ℂ] A)) (g : G) (a : I → A) :
    tensorAction α g (PiTensorProduct.tprod ℂ a) = PiTensorProduct.tprod ℂ (fun i => α g (a i)) := by
  change PiTensorProduct.lift _ (PiTensorProduct.tprod ℂ a) = _
  rw [PiTensorProduct.lift.tprod]
  rfl
@[simp]
theorem mem_fixedTensor (α : G →* (A ≃ₐ[ℂ] A)) {t : TensorPower I A} :
    t ∈ fixedTensor α I ↔ ∀ g : G, tensorAction α g t = t := Iff.rfl

variable {J : Type*} [Fintype J]
omit [Fintype J] in
@[simp]
theorem tensorInsert_tprod (j : I → J) (a : I → A) :
    tensorInsert j (PiTensorProduct.tprod ℂ a) = ∏ i, tensorSingle (j i) (a i) := by
  simp [tensorInsert]

omit [Fintype I] [Fintype J] in
private theorem tensorAction_single (α : G →* (A ≃ₐ[ℂ] A)) (g : G) (j : J) (a : A) :
    tensorAction α g (tensorSingle j a) = tensorSingle j (α g a) := by
  classical
  simp only [tensorSingle, PiTensorProduct.singleAlgHom_apply, tensorAction_tprod]
  congr 1
  funext k
  by_cases h : k = j
  · subst k
    simp
  · simp [MonoidHom.mulSingle_apply, Pi.mulSingle, h, Function.update_of_ne]

omit [Fintype J] in
theorem tensorInsert_equivariant (α : G →* (A ≃ₐ[ℂ] A)) (g : G) (j : I → J) :
    (tensorAction α g).comp (tensorInsert j) =
      (tensorInsert j).comp (tensorAction α g) := by
  classical
  apply tprod_algHom_ext
  intro a
  simp [tensorAction_single]

/-- Unit insertion restricts to the invariant subalgebras. -/
noncomputable def fixedInsert (α : G →* (A ≃ₐ[ℂ] A)) (j : I → J) :
    fixedTensor α I →ₐ[ℂ] fixedTensor α J :=
  ((tensorInsert j).comp (fixedTensor α I).val).codRestrict (fixedTensor α J) (by
    intro a
    change ∀ g, tensorAction α g (tensorInsert j a.val) = tensorInsert j a.val
    intro g
    have h := DFunLike.congr_fun (tensorInsert_equivariant α g j) a.val
    exact h.trans (congrArg (tensorInsert j) (a.property g)))

/-- The coface map inserts a unit in slot `i`. -/
noncomputable def fixedFace (α : G →* (A ≃ₐ[ℂ] A)) {n : ℕ} (i : Fin (n + 2)) :
    fixedTensor α (Fin (n + 1)) →ₐ[ℂ] fixedTensor α (Fin (n + 2)) :=
  fixedInsert α i.succAbove

end Fixed

section Coordinates

variable {I A X : Type*} [Fintype I] [Fintype X] [CommRing A] [Algebra ℂ A]

private noncomputable def tensorFunctionsHom (e : A ≃ₐ[ℂ] (X → ℂ)) :
    TensorPower I A →ₐ[ℂ] ((I → X) → ℂ) :=
  AlgHom.pi fun x => tensorProductMap fun i => (Pi.evalAlgHom ℂ (fun _ : X => ℂ) (x i)).comp e.toAlgHom

omit [Fintype X] in
@[simp]
private theorem tensorFunctionsHom_tprod (e : A ≃ₐ[ℂ] (X → ℂ)) (a : I → A) (x : I → X) :
    tensorFunctionsHom (I := I) e (PiTensorProduct.tprod ℂ a) x = ∏ i, e (a i) (x i) := by
  simp [tensorFunctionsHom]

/-- Tensor powers of a finite coordinate algebra are coordinate functions on tuples. -/
noncomputable def tensorFunctions (e : A ≃ₐ[ℂ] (X → ℂ)) :
    TensorPower I A ≃ₐ[ℂ] ((I → X) → ℂ) := by
  classical
  let b : Basis X ℂ A := (Pi.basisFun ℂ X).map e.symm.toLinearEquiv
  let L := (Basis.piTensorProduct (fun _ : I => b)).equivFun
  have heq : (tensorFunctionsHom (I := I) e).toLinearMap = L.toLinearMap := by
    apply PiTensorProduct.ext
    ext a x
    change tensorFunctionsHom (I := I) e (PiTensorProduct.tprod ℂ a) x = L (PiTensorProduct.tprod ℂ a) x
    simp [L, b, Basis.equivFun_apply]
  refine AlgEquiv.ofBijective (tensorFunctionsHom (I := I) e) ?_
  change Function.Bijective ((tensorFunctionsHom (I := I) e).toLinearMap)
  rw [heq]
  exact L.bijective

@[simp]
theorem tensorFunctions_tprod (e : A ≃ₐ[ℂ] (X → ℂ)) (a : I → A) (x : I → X) :
    tensorFunctions (I := I) e (PiTensorProduct.tprod ℂ a) x = ∏ i, e (a i) (x i) :=
  tensorFunctionsHom_tprod e a x

end Coordinates

section FunctionOrbits

variable {G Y : Type*} [Group G] [MulAction G Y]

abbrev OrbitSpace (G Y : Type*) [Group G] [MulAction G Y] :=
  MulAction.orbitRel.Quotient G Y

def orbitClass (y : Y) : OrbitSpace G Y :=
  Quotient.mk (MulAction.orbitRel G Y) y

/-- The finite coordinate algebra of functions that are constant along the orbits. -/
def invariantFunctions (G Y : Type*) [Group G] [MulAction G Y] :
    Subalgebra ℂ (Y → ℂ) where
  carrier := { f | ∀ g : G, ∀ y : Y, f (g • y) = f y }
  add_mem' := by
    intro a b ha hb g y
    change a (g • y) + b (g • y) = a y + b y
    rw [ha g y, hb g y]
  mul_mem' := by
    intro a b ha hb g y
    change a (g • y) * b (g • y) = a y * b y
    rw [ha g y, hb g y]
  algebraMap_mem' _ := fun _ _ => rfl

private noncomputable def quotientFunctionsHom :
    (OrbitSpace G Y → ℂ) →ₐ[ℂ] invariantFunctions G Y where
  toFun f := ⟨fun y => f (orbitClass y), by
    intro g y
    change f (orbitClass (g • y)) = f (orbitClass y)
    exact congrArg f (Quotient.sound (MulAction.mem_orbit y g))⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Functions on the quotient are exactly the invariant coordinate functions. -/
noncomputable def quotientFunctions :
    (OrbitSpace G Y → ℂ) ≃ₐ[ℂ] invariantFunctions G Y :=
  AlgEquiv.ofBijective quotientFunctionsHom (by
    constructor
    · intro f h he
      funext q
      refine Quotient.inductionOn q fun y => ?_
      exact congrArg (fun z : invariantFunctions G Y => z.val y) he
    · intro f
      let q : OrbitSpace G Y → ℂ := Quotient.lift f.val (by
        intro a b hab
        obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hab
        exact f.property g b)
      exact ⟨q, Subtype.ext (funext fun _ => rfl)⟩)

@[simp]
theorem quotientFunctions_apply (f : OrbitSpace G Y → ℂ) (y : Y) :
    (quotientFunctions f).val y = f (orbitClass y) :=
  rfl

private noncomputable def precomposeCharacters {B C : Type*}
    [CommRing B] [Algebra ℂ B] [CommRing C] [Algebra ℂ C]
    (E : B ≃ₐ[ℂ] C) : (C →ₐ[ℂ] ℂ) ≃ (B →ₐ[ℂ] ℂ) where
  toFun f := f.comp E.toAlgHom
  invFun f := f.comp E.symm.toAlgHom
  left_inv f := by ext; simp
  right_inv f := by ext; simp

/-- Every complex algebra character of the algebra of functions on a finite set is evaluation
at a unique point. -/
noncomputable def functionEvaluation (Z : Type*) [Fintype Z] :
    Z ≃ ((Z → ℂ) →ₐ[ℂ] ℂ) := by
  classical
  refine Equiv.ofBijective (fun z => Pi.evalAlgHom ℂ (fun _ : Z => ℂ) z) ⟨?_, ?_⟩
  · intro x y h
    by_contra hne
    have he := DFunLike.congr_fun h (Pi.single x (1 : ℂ))
    change Pi.single (M := fun _ : Z => ℂ) x 1 x =
      Pi.single (M := fun _ : Z => ℂ) x 1 y at he
    have hne' : y ≠ x := Ne.symm hne
    simp [hne'] at he
  · intro φ
    obtain ⟨z, hz⟩ : ∃ z, φ (Pi.single z (1 : ℂ)) ≠ 0 := by
      by_contra h
      push Not at h
      have hs : (∑ z : Z, Pi.single z (1 : ℂ)) = (1 : Z → ℂ) := by
        ext; simp
      have he := congrArg φ hs
      simp [map_sum, h] at he
    refine ⟨z, ?_⟩
    ext f
    change f z = φ f
    have hm : f * Pi.single z (1 : ℂ) =
        algebraMap ℂ (Z → ℂ) (f z) * Pi.single z (1 : ℂ) := by
      ext y
      by_cases h : y = z
      · subst y
        simp
      · simp [h]
    have he := congrArg φ hm
    simp only [map_mul, AlgHom.commutes, Algebra.algebraMap_self] at he
    exact (mul_right_cancel₀ hz he).symm

/-- Characters of the invariant coordinate algebra are the orbits of the action. -/
noncomputable def orbitEvaluation [Finite Y] :
    OrbitSpace G Y ≃ (invariantFunctions G Y →ₐ[ℂ] ℂ) := by
  letI := Fintype.ofFinite (OrbitSpace G Y)
  exact (functionEvaluation _).trans (precomposeCharacters quotientFunctions.symm)

@[simp]
theorem orbitEvaluation_apply [Finite Y] (y : Y) (f : invariantFunctions G Y) :
    orbitEvaluation (orbitClass y) f = f.val y := by
  change quotientFunctions.symm f (orbitClass y) = f.val y
  have h := congrFun (congrArg Subtype.val (quotientFunctions.apply_symm_apply f)) y
  simpa only [quotientFunctions_apply] using h

end FunctionOrbits

section InvariantCoordinates

variable {G I J A X : Type*} [Group G] [MulAction G X] [Fintype I] [Fintype X]
  [CommRing A] [Algebra ℂ A]

theorem tensorFunctions_action (α : G →* (A ≃ₐ[ℂ] A)) (e : A ≃ₐ[ℂ] (X → ℂ))
    (he : ∀ (g : G) (a : A) (x : X), e (α g a) x = e a (g⁻¹ • x))
    (g : G) (t : TensorPower I A) (x : I → X) :
    tensorFunctions e (tensorAction α g t) x = tensorFunctions e t (g⁻¹ • x) := by
  let ev (z : I → X) := Pi.evalAlgHom ℂ (fun _ : I → X => ℂ) z
  have h : ((ev x).comp (tensorFunctions e).toAlgHom).comp (tensorAction α g) =
      (ev (g⁻¹ • x)).comp (tensorFunctions e).toAlgHom := by
    apply tprod_algHom_ext
    intro a
    change tensorFunctions e (tensorAction α g (PiTensorProduct.tprod ℂ a)) x =
      tensorFunctions e (PiTensorProduct.tprod ℂ a) (g⁻¹ • x)
    simp [he, Pi.smul_apply]
  exact DFunLike.congr_fun h t

/-- Identify the invariant tensor algebra with invariant functions on coordinate tuples. -/
noncomputable def fixedFunctionsEquiv (α : G →* (A ≃ₐ[ℂ] A))
    (e : A ≃ₐ[ℂ] (X → ℂ))
    (he : ∀ (g : G) (a : A) (x : X), e (α g a) x = e a (g⁻¹ • x)) :
    fixedTensor α I ≃ₐ[ℂ] invariantFunctions G (I → X) := by
  let E : TensorPower I A ≃ₐ[ℂ] ((I → X) → ℂ) := tensorFunctions e
  let F := (E.toAlgHom.comp (fixedTensor α I).val).codRestrict
      (invariantFunctions G (I → X)) (by
    intro a
    change ∀ (g : G) (x : I → X), E a.val (g • x) = E a.val x
    intro g x
    have h := tensorFunctions_action α e he g⁻¹ a.val x
    rw [inv_inv, a.property g⁻¹] at h
    exact h.symm)
  refine AlgEquiv.ofBijective F ⟨?_, ?_⟩
  · intro a b h
    exact Subtype.ext (E.injective (congrArg Subtype.val h))
  · intro f
    let a := E.symm f.val
    have ha : a ∈ fixedTensor α I := by
      intro g
      apply E.injective
      funext x
      change tensorFunctions e (tensorAction α g a) x = tensorFunctions e a x
      rw [tensorFunctions_action α e he g]
      change E (E.symm f.val) (g⁻¹ • x) = E (E.symm f.val) x
      rw [E.apply_symm_apply]
      exact f.property g⁻¹ x
    exact ⟨⟨a, ha⟩, Subtype.ext (E.apply_symm_apply f.val)⟩

omit [Group G] [MulAction G X] in
private theorem tensorFunctions_single [Fintype J] (e : A ≃ₐ[ℂ] (X → ℂ))
    (j : J) (a : A) (x : J → X) :
    tensorFunctions e (tensorSingle j a) x = e a (x j) := by
  classical
  simp only [tensorSingle, PiTensorProduct.singleAlgHom_apply, tensorFunctions_tprod]
  rw [Finset.prod_eq_single j]
  · simp
  · intro k _ hk
    simp [MonoidHom.mulSingle_apply, Pi.mulSingle, hk]
  · simp

omit [Group G] [MulAction G X] in
theorem tensorFunctions_insert [Fintype J] (e : A ≃ₐ[ℂ] (X → ℂ))
    (j : I → J) (t : TensorPower I A) (x : J → X) :
    tensorFunctions e (tensorInsert j t) x = tensorFunctions e t (x ∘ j) := by
  let evJ := Pi.evalAlgHom ℂ (fun _ : J → X => ℂ) x
  let evI := Pi.evalAlgHom ℂ (fun _ : I → X => ℂ) (x ∘ j)
  have h : (evJ.comp (tensorFunctions e).toAlgHom).comp (tensorInsert j) =
      evI.comp (tensorFunctions e).toAlgHom := by
    apply tprod_algHom_ext
    intro a
    rw [AlgHom.comp_apply, tensorInsert_tprod, map_prod]
    change (∏ i, tensorFunctions e (tensorSingle (j i) (a i)) x) =
      tensorFunctions e (PiTensorProduct.tprod ℂ a) (x ∘ j)
    simp [tensorFunctions_single, Function.comp_def]
  exact DFunLike.congr_fun h t

omit [MulAction G X] in
/-- The character at a coordinate tuple of the invariant tensor algebra. -/
noncomputable def evalTensor (α : G →* (A ≃ₐ[ℂ] A)) (e : A ≃ₐ[ℂ] (X → ℂ)) (x : I → X) :
    fixedTensor α I →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ : I → X => ℂ) x).comp
    ((tensorFunctions e).toAlgHom.comp (fixedTensor α I).val)

omit [MulAction G X] in
theorem evalTensor_fixedFace {n : ℕ} (α : G →* (A ≃ₐ[ℂ] A))
    (e : A ≃ₐ[ℂ] (X → ℂ)) (i : Fin (n + 2)) (x : Fin (n + 2) → X) :
    (evalTensor α e x).comp (fixedFace α i) = evalTensor α e (x ∘ i.succAbove) := by
  apply AlgHom.ext
  intro a
  exact tensorFunctions_insert e i.succAbove a.val x

/-- The spectrum of the invariant tensor algebra is the orbit set of tuples. -/
noncomputable def tensorOrbitEvaluation (α : G →* (A ≃ₐ[ℂ] A)) (e : A ≃ₐ[ℂ] (X → ℂ))
    (he : ∀ (g : G) (a : A) (x : X), e (α g a) x = e a (g⁻¹ • x)) :
    OrbitSpace G (I → X) ≃ (fixedTensor α I →ₐ[ℂ] ℂ) :=
  orbitEvaluation.trans (precomposeCharacters (fixedFunctionsEquiv α e he))

@[simp]
theorem tensorOrbitEvaluation_apply (α : G →* (A ≃ₐ[ℂ] A)) (e : A ≃ₐ[ℂ] (X → ℂ))
    (he : ∀ (g : G) (a : A) (x : X), e (α g a) x = e a (g⁻¹ • x)) (x : I → X) :
    tensorOrbitEvaluation α e he (orbitClass x) = evalTensor α e x := by
  apply AlgHom.ext
  intro a
  change orbitEvaluation (orbitClass x) ((fixedFunctionsEquiv α e he) a) =
    tensorFunctions e a.val x
  rw [orbitEvaluation_apply]
  rfl

theorem evalTensor_surjective (α : G →* (A ≃ₐ[ℂ] A)) (e : A ≃ₐ[ℂ] (X → ℂ))
    (he : ∀ (g : G) (a : A) (x : X), e (α g a) x = e a (g⁻¹ • x)) :
    Function.Surjective (evalTensor (I := I) α e) := by
  intro χ
  obtain ⟨q, hq⟩ := (tensorOrbitEvaluation α e he).surjective χ
  refine Quotient.inductionOn q (fun x => ?_) hq
  intro hx
  exact ⟨x, (tensorOrbitEvaluation_apply α e he x).symm.trans hx⟩

theorem evalTensor_eq_iff (α : G →* (A ≃ₐ[ℂ] A)) (e : A ≃ₐ[ℂ] (X → ℂ))
    (he : ∀ (g : G) (a : A) (x : X), e (α g a) x = e a (g⁻¹ • x)) (x y : I → X) :
    evalTensor α e x = evalTensor α e y ↔ ∃ g : G, g • x = y := by
  rw [← tensorOrbitEvaluation_apply α e he x, ← tensorOrbitEvaluation_apply α e he y,
    (tensorOrbitEvaluation α e he).injective.eq_iff]
  constructor
  · intro h
    exact MulAction.mem_orbit_iff.mp (Quotient.exact h.symm)
  · intro h
    exact (Quotient.sound (MulAction.mem_orbit_iff.mpr h)).symm

end InvariantCoordinates
end TensorSpectrum

noncomputable section
open CategoryTheory Representation Finsupp

namespace Mo260996
variable {G : Type} [Group G]
variable (S : ℕ → Type) (face : ∀ n, Fin (n + 2) → S (n + 1) → S n)

variable (evaluate : ∀ n, (Fin (n+1) → G) → S n)
variable (hsurj : ∀ n, Function.Surjective (evaluate n))
variable (horbit : ∀ (n : ℕ) (x y : Fin (n+1) → G),
  evaluate n x = evaluate n y ↔ ∃ g : G, g • x = y)
variable (hface : ∀ (n : ℕ) (i : Fin (n+2)) (x : Fin (n+2) → G),
  face n i (evaluate (n+1) x) = evaluate n (x ∘ i.succAbove))

private abbrev barChains (G : Type) [Group G] : ChainComplex (ModuleCat ℤ) ℕ :=
  groupHomology.inhomogeneousChains (Rep.trivial ℤ G ℤ)

private def spectralIndex (n : ℕ) : (Fin n → G) ≃ S n := by
  refine Equiv.ofBijective (fun w => evaluate n (Fin.partialProd w)) ⟨?_, ?_⟩
  · intro u v huv
    obtain ⟨g, hg⟩ := (horbit n _ _).mp huv
    have hg₀ := congrFun hg 0
    have hg₁ : g = 1 := by simpa only [Pi.smul_apply, smul_eq_mul, Fin.partialProd_zero, mul_one] using hg₀
    rw [hg₁, one_smul] at hg
    funext j
    rw [← Fin.partialProd_right_inv u j, hg, Fin.partialProd_right_inv]
  · intro y
    obtain ⟨x, rfl⟩ := hsurj n y
    refine ⟨fun i => (x i.castSucc)⁻¹ * x i.succ, (horbit n _ _).mpr ?_⟩
    exact ⟨x 0, Fin.partialProd_left_inv x⟩

private theorem spectralIndex_apply (n : ℕ) (w : Fin n → G) :
    spectralIndex S evaluate hsurj horbit n w = evaluate n (Fin.partialProd w) := rfl

private def spectralIsoDegree (n : ℕ) : (barChains G).X n ≅ ModuleCat.of ℤ (S n →₀ ℤ) :=
  (Finsupp.lcongr (spectralIndex S evaluate hsurj horbit n) (LinearEquiv.refl ℤ ℤ)).toModuleIso

include hface in
private theorem spectralIndex_face_zero (n : ℕ) (w : Fin (n+1) → G) :
    face n 0 (spectralIndex S evaluate hsurj horbit (n+1) w) =
      spectralIndex S evaluate hsurj horbit n (fun i => w i.succ) := by
  rw [spectralIndex_apply, spectralIndex_apply, hface]
  symm
  refine (horbit n _ _).mpr ⟨w 0, ?_⟩
  funext i
  simpa only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, Fin.succAbove_zero, Fin.tail_def] using
    (Fin.partialProd_succ' w i).symm

include hface in
private theorem spectralIndex_face_succ (n : ℕ) (i : Fin (n+1)) (w : Fin (n+1) → G) :
    face n i.succ (spectralIndex S evaluate hsurj horbit (n+1) w) =
      spectralIndex S evaluate hsurj horbit n (Fin.contractNth i (· * ·) w) := by
  rw [spectralIndex_apply, spectralIndex_apply, hface, Fin.partialProd_contractNth]

set_option maxHeartbeats 600000 in
include hface in
private theorem boundary_naturality (n : ℕ) :
    (barChains G).d (n + 1) n ≫ (spectralIsoDegree S evaluate hsurj horbit n).hom =
      (spectralIsoDegree S evaluate hsurj horbit (n+1)).hom ≫ spectralBoundary S face n := by
  rw [groupHomology.inhomogeneousChains.d_def]
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext'
  intro w
  apply LinearMap.ext_ring
  change (Finsupp.lcongr (spectralIndex S evaluate hsurj horbit n) (LinearEquiv.refl ℤ ℤ))
      (groupHomology.inhomogeneousChains.d (Rep.trivial ℤ G ℤ) n (Finsupp.single w 1)) =
    Finsupp.linearCombination ℤ (fun y : S (n + 1) =>
      ∑ i : Fin (n + 2), Finsupp.single (face n i y) ((-1 : ℤ) ^ i.val))
      (Finsupp.lcongr (spectralIndex S evaluate hsurj horbit (n+1)) (LinearEquiv.refl ℤ ℤ)
        (Finsupp.single w 1))
  rw [groupHomology.inhomogeneousChains.d_single]
  simp only [Representation.trivial_apply, map_add, map_sum,
    Finsupp.lcongr_single, LinearEquiv.refl_apply, Finsupp.linearCombination_single,
    one_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ,
    spectralIndex_face_zero S face evaluate hsurj horbit hface,
    spectralIndex_face_succ S face evaluate hsurj horbit hface]

include evaluate hsurj horbit hface in
theorem spectralBoundary_square (n : ℕ) :
    spectralBoundary S face (n+1) ≫ spectralBoundary S face n = 0 := by
  apply (cancel_epi (spectralIsoDegree S evaluate hsurj horbit (n+2)).hom).mp
  rw [← Category.assoc, ← boundary_naturality S face evaluate hsurj horbit hface,
    Category.assoc, ← boundary_naturality S face evaluate hsurj horbit hface, ← Category.assoc,
    (barChains G).d_comp_d]
  simp

private def spectralIso (hsquare : ∀ n, spectralBoundary S face (n+1) ≫ spectralBoundary S face n = 0) :
    barChains G ≅ spectralComplex S face hsquare := by
  refine HomologicalComplex.Hom.isoOfComponents (spectralIsoDegree S evaluate hsurj horbit) ?_
  rintro _ n rfl
  have hd : (spectralComplex S face hsquare).d (n+1) n = spectralBoundary S face n := by
    simp [spectralComplex, ChainComplex.of.d]
  rw [hd]
  exact (boundary_naturality S face evaluate hsurj horbit hface n).symm

include evaluate hsurj horbit hface in
theorem spectralHomology (hsquare : ∀ n, spectralBoundary S face (n+1) ≫ spectralBoundary S face n = 0)
    (n : ℕ) : Nonempty ((spectralComplex S face hsquare).homology n ≅
      groupHomology (Rep.trivial ℤ G ℤ) n) := by
  let e := spectralIso S face evaluate hsurj horbit hface hsquare
  exact ⟨(HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n).mapIso e.symm⟩
end Mo260996

open CategoryTheory Mo260996 TensorSpectrum OMA.S_mo_260996

theorem OMA.solution : type_of% @OMA.S_mo_260996.main := by
  intro G _ _
  classical
  have hregularSection : HasEquivariantBimoduleSection (regularAction G) :=
    (hasEquivariantDiagonal_iff_hasEquivariantBimoduleSection _).mp (regular_hasEquivariantDiagonal G)
  have hregularScalar := regular_scalarInvariants G
  constructor
  · refine ⟨hregularScalar, hregularSection, ?_⟩
    intro B _ _ _ _ β hscalar hsection
    haveI := formallyEtale_of_hasEquivariantDiagonal β
      ((hasEquivariantDiagonal_iff_hasEquivariantBimoduleSection β).mpr hsection)
    simpa only [Module.finrank_pi] using finrank_le_card β hscalar
  · intro A _ _ _ _ α hmax
    haveI := formallyEtale_of_hasEquivariantDiagonal α
      ((hasEquivariantDiagonal_iff_hasEquivariantBimoduleSection α).mpr hmax.2.1)
    have hdim : Fintype.card G ≤ Module.finrank ℂ A := by
      simpa only [Module.finrank_pi] using
        hmax.2.2 (G → ℂ) (regularAction G) hregularScalar hregularSection
    obtain ⟨e, he⟩ := equivariantIso_regular α hmax.1 hdim
    have heval (g : G) (a : A) (x : G) : e (α g a) x = e a (g⁻¹ • x) := by
      simpa only [regularAction_apply, smul_eq_mul] using congrFun (he g a) x
    let coface : Cofaces α := fun _ i => fixedFace α i
    let evaluate (n : ℕ) (x : Fin (n+1) → G) : Simplex α n := evalTensor α e x
    have hsurj (n : ℕ) : Function.Surjective (evaluate n) := evalTensor_surjective α e heval
    have horbit (n : ℕ) (x y : Fin (n+1) → G) :
        evaluate n x = evaluate n y ↔ ∃ g : G, g • x = y := evalTensor_eq_iff α e heval x y
    have hface (n : ℕ) (i : Fin (n+2)) (x : Fin (n+2) → G) :
        face coface n i (evaluate (n+1) x) = evaluate n (x ∘ i.succAbove) := evalTensor_fixedFace α e i x
    let hsquare := spectralBoundary_square (Simplex α) (face coface) evaluate hsurj horbit hface
    exact ⟨coface, fun _ _ _ => rfl, hsquare, spectralHomology (Simplex α) (face coface) evaluate hsurj horbit hface hsquare⟩

end
