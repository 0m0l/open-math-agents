import OMAStatements.S_mo_328446

open scoped TensorProduct CategoryTheory.MonoidalCategory
open CategoryTheory
open OMA.S_mo_328446

namespace MO328446Proof

/-! ### Part 1: Monoidal associator endomorphism invariant and obstruction for Hopf algebras -/

/-- For an object `X` with an isomorphism `φ : X ⊗ X ≅ 𝟙_ C`, the canonical associator
endomorphism `X ⟶ X` is preserved by every strong monoidal functor. -/
noncomputable def assocEnd {C : Type*} [Category C] [MonoidalCategory C]
    (X : C) (φ : X ⊗ X ≅ 𝟙_ C) : X ⟶ X :=
  (ρ_ X).inv ≫ (X ◁ φ.inv) ≫ (α_ X X X).inv ≫ (φ.hom ▷ X) ≫ (λ_ X).hom

/-- Strong monoidal functors intertwine `assocEnd`. -/
lemma map_assocEnd {C D : Type*} [Category C] [MonoidalCategory C]
    [Category D] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] (X : C) (φ : X ⊗ X ≅ 𝟙_ C) :
    F.map (assocEnd X φ) =
      assocEnd (F.obj X)
        ((Functor.Monoidal.μIso F X X).trans
          ((F.mapIso φ).trans (Functor.Monoidal.εIso F).symm)) := by
  unfold assocEnd
  simp only [Functor.map_comp,
    Functor.Monoidal.map_rightUnitor_inv,
    Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_leftUnitor,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Functor.mapIso_hom, Functor.mapIso_inv,
    Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv,
    Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv,
    Category.assoc,
    Functor.Monoidal.μ_δ_assoc,
    MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.comp_whiskerRight]

/-- In `FdRep H'` for any finite-dimensional complex ordinary Hopf algebra `H'`, every
order-two invertible object has `assocEnd Y ψ = 𝟙 Y`. -/
lemma assocEnd_eq_id_of_hopfAlgebra (H' : Type) [Ring H'] [HopfAlgebra ℂ H'] [Module.Finite ℂ H']
    (Y : FdRep H') (ψ : Y ⊗ Y ≅ 𝟙_ (FdRep H')) :
    assocEnd Y ψ = 𝟙 Y := by
  rcases subsingleton_or_nontrivial H' with hsub | hnontriv
  · apply LinearMap.ext; intro y
    have hy0 : y = 0 := by
      have h10 : (1 : H') = 0 := Subsingleton.elim _ _
      calc y = (1 : H') • y := (one_smul H' y).symm
        _ = (0 : H') • y := by rw [h10]
        _ = 0 := zero_smul H' y
    subst hy0
    simp
  · have hcomul1 : Coalgebra.comul (R := ℂ) (1 : H') = (1 : H') ⊗ₜ[ℂ] (1 : H') :=
      Bialgebra.comul_one
    have hcounit1 : Coalgebra.counit (R := ℂ) (1 : H') = (1 : ℂ) :=
      Bialgebra.counit_one
    have hact1 : ∀ (U V : FdRep H') (t : U.carrier ⊗[ℂ] V.carrier),
        actDelta U V (1 : H') t = t := by
      intro U V t
      change actPair U V (Coalgebra.comul (R := ℂ) (1 : H')) t = t
      rw [hcomul1]
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul u v => simp [actPair, lsmulRep]
      | add x y hx hy => rw [map_add, hx, hy]
    have hproj_sub : ∀ (U V : FdRep H') (w : (tensorObj U V).carrier),
        projTensor U V (tensorSubtype U V w) = w := by
      intro U V w
      apply Subtype.ext
      exact hact1 U V w.1
    have hsub_proj : ∀ (U V : FdRep H') (t : U.carrier ⊗[ℂ] V.carrier),
        tensorSubtype U V (projTensor U V t) = t := by
      intro U V t
      exact hact1 U V t
    have htarg : ∀ x : H', targetCounit ℂ x = Coalgebra.counit (R := ℂ) x • (1 : H') := by
      intro x
      change TensorProduct.lid ℂ H'
        (((Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulRight ℂ x).rTensor H')
          (Coalgebra.comul (R := ℂ) (1 : H'))) = _
      rw [hcomul1]
      simp
    have h1mem : (1 : H') ∈ (targetCounit ℂ).range := by
      refine LinearMap.mem_range.mpr ⟨1, ?_⟩
      rw [htarg, hcounit1, one_smul]
    let oneAt : (tensorUnitObj H').carrier := ⟨1, h1mem⟩
    have honeAt_ne : oneAt ≠ 0 := by
      intro h
      have h10 : (1 : H') = 0 := congrArg Subtype.val h
      exact one_ne_zero h10
    have hunit_span : ∀ z : (tensorUnitObj H').carrier,
        z = Coalgebra.counit (R := ℂ) z.1 • oneAt := by
      intro z
      rcases LinearMap.mem_range.mp z.2 with ⟨a, ha⟩
      apply Subtype.ext
      change z.1 = Coalgebra.counit (R := ℂ) z.1 • (1 : H')
      rw [← ha, htarg, map_smul, hcounit1, smul_eq_mul, mul_one]
    let eUnit : (tensorUnitObj H').carrier ≃ₗ[ℂ] ℂ :=
      { toFun := fun z => Coalgebra.counit (R := ℂ) z.1
        map_add' := fun z₁ z₂ => map_add (Coalgebra.counit (R := ℂ)) z₁.1 z₂.1
        map_smul' := fun c z => map_smul (Coalgebra.counit (R := ℂ)) c z.1
        invFun := fun c => c • oneAt
        left_inv := fun z => (hunit_span z).symm
        right_inv := fun c => by
          change Coalgebra.counit (R := ℂ) (c • (1 : H')) = c
          rw [map_smul, hcounit1, smul_eq_mul, mul_one] }
    let eTens : (Y.carrier ⊗[ℂ] Y.carrier) ≃ₗ[ℂ] (tensorObj Y Y).carrier :=
      { toFun := projTensor Y Y
        map_add' := map_add (projTensor Y Y)
        map_smul' := map_smul (projTensor Y Y)
        invFun := tensorSubtype Y Y
        left_inv := hsub_proj Y Y
        right_inv := hproj_sub Y Y }
    let ePsi : (tensorObj Y Y).carrier ≃ₗ[ℂ] (tensorUnitObj H').carrier :=
      { toFun := FdRep.toLinearMap ψ.hom
        map_add' := map_add (FdRep.toLinearMap ψ.hom)
        map_smul' := fun c w => map_smul ((FdRep.toLinearMap ψ.hom).restrictScalars ℂ) c w
        invFun := FdRep.toLinearMap ψ.inv
        left_inv := fun w => LinearMap.congr_fun ψ.hom_inv_id w
        right_inv := fun z => LinearMap.congr_fun ψ.inv_hom_id z }
    have hfinYY : Module.finrank ℂ (Y.carrier ⊗[ℂ] Y.carrier) = 1 := by
      rw [(eTens.trans (ePsi.trans eUnit)).finrank_eq, Module.finrank_self]
    rw [Module.finrank_tensorProduct] at hfinYY
    have hfinY : Module.finrank ℂ Y.carrier = 1 := by
      have hmul := Nat.eq_one_of_mul_eq_one_left hfinYY
      exact hmul
    let b := Module.finBasisOfFinrankEq ℂ Y.carrier hfinY
    let y0 : Y.carrier := b 0
    have hY_span : ∀ y : Y.carrier, y = b.repr y 0 • y0 := by
      intro y
      have h := b.sum_repr y
      rw [Fin.sum_univ_one] at h
      exact h.symm
    have hYY_span : ∀ t : Y.carrier ⊗[ℂ] Y.carrier,
        ∃ d : ℂ, t = d • (y0 ⊗ₜ[ℂ] y0) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | tmul u v =>
        refine ⟨b.repr u 0 * b.repr v 0, ?_⟩
        conv_lhs => rw [hY_span u, hY_span v]
        rw [TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
          smul_smul, mul_comm, TensorProduct.smul_tmul']
      | add t₁ t₂ h₁ h₂ =>
        rcases h₁ with ⟨d₁, hd₁⟩
        rcases h₂ with ⟨d₂, hd₂⟩
        exact ⟨d₁ + d₂, by rw [hd₁, hd₂, add_smul]⟩
    rcases hYY_span (tensorSubtype Y Y (FdRep.toLinearMap ψ.inv oneAt)) with ⟨d, hd⟩
    have hpsi_inv : FdRep.toLinearMap ψ.inv oneAt = d • projTensor Y Y (y0 ⊗ₜ[ℂ] y0) := by
      rw [← hproj_sub Y Y (FdRep.toLinearMap ψ.inv oneAt), hd, map_smul]
    let c : ℂ := Coalgebra.counit (R := ℂ) (FdRep.toLinearMap ψ.hom (projTensor Y Y (y0 ⊗ₜ[ℂ] y0))).1
    have hpsi_hom : FdRep.toLinearMap ψ.hom (projTensor Y Y (y0 ⊗ₜ[ℂ] y0)) = c • oneAt :=
      hunit_span _
    have hdc : d * c = 1 := by
      have h1 : FdRep.toLinearMap ψ.hom (FdRep.toLinearMap ψ.inv oneAt) = oneAt :=
        LinearMap.congr_fun ψ.inv_hom_id oneAt
      rw [hpsi_inv] at h1
      have h2 : FdRep.toLinearMap ψ.hom (d • projTensor Y Y (y0 ⊗ₜ[ℂ] y0)) =
          d • FdRep.toLinearMap ψ.hom (projTensor Y Y (y0 ⊗ₜ[ℂ] y0)) :=
        map_smul ((FdRep.toLinearMap ψ.hom).restrictScalars ℂ) d _
      rw [h2, hpsi_hom, smul_smul] at h1
      have h3 : (d * c - 1) • oneAt = 0 := by
        rw [sub_smul, one_smul, h1, sub_self]
      rcases smul_eq_zero.mp h3 with h4 | h4
      · exact sub_eq_zero.mp h4
      · exact absurd h4 honeAt_ne
    have h_embL_proj : ∀ t : (Y.carrier ⊗[ℂ] Y.carrier) ⊗[ℂ] Y.carrier,
        embL Y Y Y (projL Y Y Y t) = t := by
      intro t
      change ((tensorSubtype Y Y).rTensor Y.carrier)
        (tensorSubtype (tensorObj Y Y) Y
          (projTensor (tensorObj Y Y) Y
            (((projTensor Y Y).rTensor Y.carrier) t))) = t
      rw [hsub_proj (tensorObj Y Y) Y, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
      have hcomp : tensorSubtype Y Y ∘ₗ projTensor Y Y = LinearMap.id := by
        apply TensorProduct.ext'; intro u v; exact hsub_proj Y Y (u ⊗ₜ[ℂ] v)
      rw [hcomp, LinearMap.rTensor_id, LinearMap.id_apply]
    have h_embR_proj : ∀ t : Y.carrier ⊗[ℂ] (Y.carrier ⊗[ℂ] Y.carrier),
        embR Y Y Y (projR Y Y Y t) = t := by
      intro t
      change ((tensorSubtype Y Y).lTensor Y.carrier)
        (tensorSubtype Y (tensorObj Y Y)
          (projTensor Y (tensorObj Y Y)
            (((projTensor Y Y).lTensor Y.carrier) t))) = t
      rw [hsub_proj Y (tensorObj Y Y), ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
      have hcomp : tensorSubtype Y Y ∘ₗ projTensor Y Y = LinearMap.id := by
        apply TensorProduct.ext'; intro u v; exact hsub_proj Y Y (u ⊗ₜ[ℂ] v)
      rw [hcomp, LinearMap.lTensor_id, LinearMap.id_apply]
    have hstep1 : FdRep.toLinearMap (ρ_ Y).inv y0 = projTensor Y (tensorUnitObj H') (y0 ⊗ₜ[ℂ] oneAt) := by
      rfl
    have hstep2 : FdRep.toLinearMap (Y ◁ ψ.inv) (projTensor Y (tensorUnitObj H') (y0 ⊗ₜ[ℂ] oneAt)) =
        d • projR Y Y Y (y0 ⊗ₜ[ℂ] (y0 ⊗ₜ[ℂ] y0)) := by
      have hw : (Y ◁ ψ.inv) = whiskerLeftRep Y ψ.inv := rfl
      rw [hw]
      apply Subtype.ext
      change (((FdRep.toLinearMap ψ.inv).restrictScalars ℂ).lTensor Y.carrier)
        (tensorSubtype Y (tensorUnitObj H') (projTensor Y (tensorUnitObj H') (y0 ⊗ₜ[ℂ] oneAt))) = _
      rw [hsub_proj Y (tensorUnitObj H'), LinearMap.lTensor_tmul]
      change y0 ⊗ₜ[ℂ] FdRep.toLinearMap ψ.inv oneAt = _
      rw [hpsi_inv, TensorProduct.tmul_smul]
      change d • (y0 ⊗ₜ[ℂ] projTensor Y Y (y0 ⊗ₜ[ℂ] y0)) =
        d • tensorSubtype Y (tensorObj Y Y) (projTensor Y (tensorObj Y Y)
          (((projTensor Y Y).lTensor Y.carrier) (y0 ⊗ₜ[ℂ] (y0 ⊗ₜ[ℂ] y0))))
      rw [LinearMap.lTensor_tmul, hsub_proj Y (tensorObj Y Y)]
    have hstep3 : FdRep.toLinearMap (α_ Y Y Y).inv (projR Y Y Y (y0 ⊗ₜ[ℂ] (y0 ⊗ₜ[ℂ] y0))) =
        projL Y Y Y ((y0 ⊗ₜ[ℂ] y0) ⊗ₜ[ℂ] y0) := by
      change projL Y Y Y
        ((TensorProduct.assoc ℂ Y.carrier Y.carrier Y.carrier).symm
          (embR Y Y Y (projR Y Y Y (y0 ⊗ₜ[ℂ] (y0 ⊗ₜ[ℂ] y0))))) = _
      rw [h_embR_proj]
      simp
    have hstep4 : FdRep.toLinearMap (ψ.hom ▷ Y) (projL Y Y Y ((y0 ⊗ₜ[ℂ] y0) ⊗ₜ[ℂ] y0)) =
        c • projTensor (tensorUnitObj H') Y (oneAt ⊗ₜ[ℂ] y0) := by
      have hw : (ψ.hom ▷ Y) = whiskerRightRep ψ.hom Y := rfl
      rw [hw]
      apply Subtype.ext
      change (((FdRep.toLinearMap ψ.hom).restrictScalars ℂ).rTensor Y.carrier)
        (tensorSubtype (tensorObj Y Y) Y (projTensor (tensorObj Y Y) Y
          (((projTensor Y Y).rTensor Y.carrier) ((y0 ⊗ₜ[ℂ] y0) ⊗ₜ[ℂ] y0)))) = _
      rw [hsub_proj (tensorObj Y Y) Y, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
      change FdRep.toLinearMap ψ.hom (projTensor Y Y (y0 ⊗ₜ[ℂ] y0)) ⊗ₜ[ℂ] y0 = _
      rw [hpsi_hom, ← TensorProduct.smul_tmul']
      change c • (oneAt ⊗ₜ[ℂ] y0) =
        c • tensorSubtype (tensorUnitObj H') Y (projTensor (tensorUnitObj H') Y (oneAt ⊗ₜ[ℂ] y0))
      rw [hsub_proj (tensorUnitObj H') Y]
    have hstep5 : FdRep.toLinearMap (λ_ Y).hom (projTensor (tensorUnitObj H') Y (oneAt ⊗ₜ[ℂ] y0)) = y0 := by
      change TensorProduct.lift
        (LinearMap.mk₂ ℂ (fun (z : (tensorUnitObj H').carrier) (y : Y.carrier) => z.1 • y)
          (fun z₁ z₂ y => add_smul z₁.1 z₂.1 y)
          (fun r z y => by
            show (r • z.1) • y = r • (z.1 • y)
            rw [smul_assoc])
          (fun z y₁ y₂ => smul_add z.1 y₁ y₂)
          (fun r z y => smul_comm z.1 r y))
        (tensorSubtype (tensorUnitObj H') Y (projTensor (tensorUnitObj H') Y (oneAt ⊗ₜ[ℂ] y0))) = y0
      rw [hsub_proj]
      change (1 : H') • y0 = y0
      exact one_smul H' y0
    have hy0_eq : FdRep.toLinearMap (assocEnd Y ψ) y0 = y0 := by
      change FdRep.toLinearMap (λ_ Y).hom
        (FdRep.toLinearMap (ψ.hom ▷ Y)
          (FdRep.toLinearMap (α_ Y Y Y).inv
            (FdRep.toLinearMap (Y ◁ ψ.inv)
              (FdRep.toLinearMap (ρ_ Y).inv y0)))) = y0
      rw [hstep1, hstep2]
      have hs3 : FdRep.toLinearMap (α_ Y Y Y).inv (d • projR Y Y Y (y0 ⊗ₜ[ℂ] (y0 ⊗ₜ[ℂ] y0))) =
          d • FdRep.toLinearMap (α_ Y Y Y).inv (projR Y Y Y (y0 ⊗ₜ[ℂ] (y0 ⊗ₜ[ℂ] y0))) :=
        map_smul ((FdRep.toLinearMap (α_ Y Y Y).inv).restrictScalars ℂ) d _
      rw [hs3, hstep3]
      have hs4 : FdRep.toLinearMap (ψ.hom ▷ Y) (d • projL Y Y Y ((y0 ⊗ₜ[ℂ] y0) ⊗ₜ[ℂ] y0)) =
          d • FdRep.toLinearMap (ψ.hom ▷ Y) (projL Y Y Y ((y0 ⊗ₜ[ℂ] y0) ⊗ₜ[ℂ] y0)) :=
        map_smul ((FdRep.toLinearMap (ψ.hom ▷ Y)).restrictScalars ℂ) d _
      rw [hs4, hstep4, smul_smul, hdc, one_smul, hstep5]
    apply LinearMap.ext; intro y
    rw [hY_span y]
    have hsm : FdRep.toLinearMap (assocEnd Y ψ) (b.repr y 0 • y0) =
        b.repr y 0 • FdRep.toLinearMap (assocEnd Y ψ) y0 :=
      map_smul ((FdRep.toLinearMap (assocEnd Y ψ)).restrictScalars ℂ) (b.repr y 0) y0
    change FdRep.toLinearMap (assocEnd Y ψ) (b.repr y 0 • y0) = b.repr y 0 • y0
    rw [hsm, hy0_eq]

/-! ### Part 2: Semisimple ordinary Hopf algebra `H2 = ℂ × ℂ` (dual of `ℂ[ℤ/2ℤ]`) -/

/-- The 2-dimensional complex semisimple Hopf algebra `ℂ^(ℤ/2ℤ) ≅ ℂ[ℤ/2ℤ]`. -/
abbrev H2 := ℂ × ℂ

def hE0 : H2 := (1, 0)
def hE1 : H2 := (0, 1)

noncomputable def comulH2 : H2 →ₗ[ℂ] H2 ⊗[ℂ] H2 where
  toFun p :=
    p.1 • (hE0 ⊗ₜ[ℂ] hE0 + hE1 ⊗ₜ[ℂ] hE1) +
    p.2 • (hE0 ⊗ₜ[ℂ] hE1 + hE1 ⊗ₜ[ℂ] hE0)
  map_add' p q := by simp [add_smul]; abel
  map_smul' c p := by simp [smul_add, smul_smul]

def counitH2 : H2 →ₗ[ℂ] ℂ where
  toFun p := p.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable instance instCoalgebraH2 : Coalgebra ℂ H2 where
  comul := comulH2
  counit := counitH2
  coassoc := by
    apply LinearMap.ext; intro p
    have hp : p = p.1 • hE0 + p.2 • hE1 := by
      ext <;> simp [hE0, hE1]
    rw [hp]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_add, map_smul,
      comulH2, LinearMap.coe_mk, AddHom.coe_mk, hE0, hE1,
      zero_smul, one_smul, add_zero, zero_add,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      TensorProduct.add_tmul, TensorProduct.tmul_add,
      TensorProduct.assoc_tmul]
    abel
  rTensor_counit_comp_comul := by
    apply LinearMap.ext; intro p
    have hp : p = p.1 • hE0 + p.2 • hE1 := by ext <;> simp [hE0, hE1]
    simp only [LinearMap.comp_apply, comulH2, LinearMap.coe_mk, AddHom.coe_mk,
      map_add, map_smul, LinearMap.rTensor_tmul, counitH2, hE0, hE1,
      TensorProduct.zero_tmul, add_zero]
    conv_rhs => rw [hp]
    simp only [map_add, map_smul, TensorProduct.mk_apply]
    rfl
  lTensor_counit_comp_comul := by
    apply LinearMap.ext; intro p
    have hp : p = p.1 • hE0 + p.2 • hE1 := by ext <;> simp [hE0, hE1]
    simp only [LinearMap.comp_apply, comulH2, LinearMap.coe_mk, AddHom.coe_mk,
      map_add, map_smul, LinearMap.lTensor_tmul, counitH2, hE0, hE1,
      TensorProduct.tmul_zero, add_zero, zero_add]
    conv_rhs => rw [hp]
    simp only [map_add, map_smul, LinearMap.flip_apply, TensorProduct.mk_apply]
    rfl

noncomputable instance instBialgebraH2 : Bialgebra ℂ H2 :=
  Bialgebra.mk' ℂ H2 rfl
    (fun {x y} => rfl)
    (by
      change (1 : ℂ) • (hE0 ⊗ₜ[ℂ] hE0 + hE1 ⊗ₜ[ℂ] hE1) +
        (1 : ℂ) • (hE0 ⊗ₜ[ℂ] hE1 + hE1 ⊗ₜ[ℂ] hE0) = (1 : H2 ⊗[ℂ] H2)
      rw [Algebra.TensorProduct.one_def]
      have h1 : (1 : H2) = hE0 + hE1 := by ext <;> simp [hE0, hE1]
      rw [h1, TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_add]
      simp only [one_smul]
      abel)
    (fun {x y} => by
      change comulH2 (x * y) = comulH2 x * comulH2 y
      have hmul00 : hE0 * hE0 = hE0 := by ext <;> simp [hE0]
      have hmul01 : hE0 * hE1 = 0 := by ext <;> simp [hE0, hE1]
      have hmul10 : hE1 * hE0 = 0 := by ext <;> simp [hE0, hE1]
      have hmul11 : hE1 * hE1 = hE1 := by ext <;> simp [hE1]
      simp only [comulH2, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_mul, Prod.snd_mul,
        smul_add, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        Algebra.TensorProduct.tmul_mul_tmul, hmul00, hmul01, hmul10, hmul11,
        TensorProduct.zero_tmul, TensorProduct.tmul_zero, smul_zero, add_zero, zero_add,
        smul_smul, mul_comm y.1, mul_comm y.2])

noncomputable instance instHopfAlgebraH2 : HopfAlgebra ℂ H2 where
  antipode := LinearMap.id
  mul_antipode_rTensor_comul := by
    apply LinearMap.ext; intro p
    have hmul00 : hE0 * hE0 = hE0 := by ext <;> simp [hE0]
    have hmul01 : hE0 * hE1 = 0 := by ext <;> simp [hE0, hE1]
    have hmul10 : hE1 * hE0 = 0 := by ext <;> simp [hE0, hE1]
    have hmul11 : hE1 * hE1 = hE1 := by ext <;> simp [hE1]
    have h1 : hE0 + hE1 = (1 : H2) := by ext <;> simp [hE0, hE1]
    simp only [LinearMap.comp_apply, LinearMap.rTensor_id, LinearMap.id_apply,
      Coalgebra.comul, comulH2, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
      LinearMap.mul'_apply, hmul00, hmul01, hmul10, hmul11, add_zero, smul_zero,
      Algebra.linearMap_apply, Coalgebra.counit, counitH2, Algebra.algebraMap_eq_smul_one]
    rw [h1]
  mul_antipode_lTensor_comul := by
    apply LinearMap.ext; intro p
    have hmul00 : hE0 * hE0 = hE0 := by ext <;> simp [hE0]
    have hmul01 : hE0 * hE1 = 0 := by ext <;> simp [hE0, hE1]
    have hmul10 : hE1 * hE0 = 0 := by ext <;> simp [hE0, hE1]
    have hmul11 : hE1 * hE1 = hE1 := by ext <;> simp [hE1]
    have h1 : hE0 + hE1 = (1 : H2) := by ext <;> simp [hE0, hE1]
    simp only [LinearMap.comp_apply, LinearMap.lTensor_id, LinearMap.id_apply,
      Coalgebra.comul, comulH2, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
      LinearMap.mul'_apply, hmul00, hmul01, hmul10, hmul11, add_zero, smul_zero,
      Algebra.linearMap_apply, Coalgebra.counit, counitH2, Algebra.algebraMap_eq_smul_one]
    rw [h1]

/-- The two 1-dimensional simple representations `H0` (`i = 0`) and `H1` (`i = 1`) of `H2`. -/
def repH (i : Fin 2) : FdRep H2 :=
  letI m : Module H2 ℂ :=
    { smul := fun p c => (if i = 0 then p.1 else p.2) * c
      one_smul := fun c => by show (if i = 0 then (1 : ℂ) else 1) * c = c; split_ifs <;> simp
      mul_smul := fun p q c => by
        show (if i = 0 then (p * q).1 else (p * q).2) * c =
          (if i = 0 then p.1 else p.2) * ((if i = 0 then q.1 else q.2) * c)
        split_ifs <;> simp [mul_assoc]
      smul_zero := fun p => by show (if i = 0 then p.1 else p.2) * (0 : ℂ) = 0; simp
      smul_add := fun p c₁ c₂ => by
        show (if i = 0 then p.1 else p.2) * (c₁ + c₂) =
          (if i = 0 then p.1 else p.2) * c₁ + (if i = 0 then p.1 else p.2) * c₂
        ring
      add_smul := fun p q c => by
        show (if i = 0 then (p + q).1 else (p + q).2) * c =
          (if i = 0 then p.1 else p.2) * c + (if i = 0 then q.1 else q.2) * c
        split_ifs <;> simp [add_mul]
      zero_smul := fun c => by show (if i = 0 then (0 : ℂ) else 0) * c = 0; simp }
  { carrier := ℂ
    addCommGroup := inferInstance
    moduleC := inferInstance
    moduleA := m
    scalarTower :=
      { smul_assoc := fun r p c => by
          show (if i = 0 then (r • p).1 else (r • p).2) * c =
            r * ((if i = 0 then p.1 else p.2) * c)
          split_ifs <;> simp [mul_assoc] }
    finite := inferInstance }

/-- Explicit `ℂ`-equiv identifying `(repH i).carrier` with `ℂ`. -/
def repHEquivC (i : Fin 2) : (repH i).carrier ≃ₗ[ℂ] ℂ := LinearEquiv.refl ℂ ℂ

lemma isSimple_repH (i : Fin 2) : IsSimpleModule H2 (repH i).carrier := by
  let _ : Module H2 (repH i).carrier := (repH i).moduleA
  have hbot_ne_top : (⊥ : Submodule H2 (repH i).carrier) ≠ ⊤ := by
    intro h
    have hmem : ((repHEquivC i).symm 1) ∈ (⊥ : Submodule H2 (repH i).carrier) :=
      h.symm ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at hmem
    have h01 : (1 : ℂ) = 0 := by
      have h1 := congrArg (repHEquivC i) hmem
      rw [LinearEquiv.apply_symm_apply, map_zero] at h1
      exact h1
    exact one_ne_zero h01
  have hnt : Nontrivial (Submodule H2 (repH i).carrier) := ⟨⟨⊥, ⊤, hbot_ne_top⟩⟩
  refine { eq_bot_or_eq_top := fun S => ?_ }
  by_cases hS : S = ⊥
  · exact Or.inl hS
  · right
    rw [eq_top_iff]
    intro x _
    have hne : ∃ y ∈ S, y ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hS
      rw [eq_bot_iff]
      intro y hy
      exact hall y hy
    rcases hne with ⟨y, hy, hy0⟩
    have hyc : repHEquivC i y ≠ 0 := hy0
    have hsm : ((repHEquivC i x * (repHEquivC i y)⁻¹,
        repHEquivC i x * (repHEquivC i y)⁻¹) : H2) • y = x := by
      change (if i = 0 then repHEquivC i x * (repHEquivC i y)⁻¹
        else repHEquivC i x * (repHEquivC i y)⁻¹) * repHEquivC i y = repHEquivC i x
      split_ifs <;> field_simp [hyc]
    rw [← hsm]
    exact S.smul_mem _ hy

noncomputable def repH_unit_iso : tensorUnitObj H2 ≅ repH 0 := by
  have htarg : ∀ p : H2, targetCounit ℂ p = p.1 • (1 : H2) := by
    intro p
    unfold targetCounit
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def]
    simp [Coalgebra.counit, counitH2]
  let homMap : (tensorUnitObj H2).carrier →ₗ[H2] (repH 0).carrier :=
    { toFun := fun z => (repHEquivC 0).symm z.1.1
      map_add' := fun _ _ => rfl
      map_smul' := fun p z => by
        change (targetCounit ℂ (p * z.1)).1 = p.1 * z.1.1
        rw [htarg]
        simp }
  let invMap : (repH 0).carrier →ₗ[H2] (tensorUnitObj H2).carrier :=
    { toFun := fun c => ⟨repHEquivC 0 c • (1 : H2), by
        refine LinearMap.mem_range.mpr ⟨(repHEquivC 0 c, 0), ?_⟩
        rw [htarg]⟩
      map_add' := fun c₁ c₂ => Subtype.ext (add_smul (repHEquivC 0 c₁) (repHEquivC 0 c₂) (1 : H2))
      map_smul' := fun p c => by
        apply Subtype.ext
        change (p.1 * repHEquivC 0 c) • (1 : H2) =
          targetCounit ℂ (p * (repHEquivC 0 c • (1 : H2)))
        rw [htarg]
        simp [mul_comm] }
  refine { hom := homMap, inv := invMap, hom_inv_id := ?_, inv_hom_id := ?_ }
  · apply LinearMap.ext; intro z
    rcases LinearMap.mem_range.mp z.2 with ⟨a, ha⟩
    apply Subtype.ext
    change z.1.1 • (1 : H2) = z.1
    rw [← ha, htarg]
    simp
  · apply LinearMap.ext; intro c
    change (repHEquivC 0 c • (1 : H2)).1 = repHEquivC 0 c
    simp

lemma isFusion_H2 : IsFusionWeakHopf H2 := by
  let _ : Module H2 (tensorUnitObj H2).carrier := (tensorUnitObj H2).moduleA
  let _ : Module H2 (repH 0).carrier := (repH 0).moduleA
  let e : (tensorUnitObj H2).carrier ≃ₗ[H2] (repH 0).carrier :=
    { toFun := FdRep.toLinearMap repH_unit_iso.hom
      map_add' := map_add _
      map_smul' := map_smul _
      invFun := FdRep.toLinearMap repH_unit_iso.inv
      left_inv := fun z => LinearMap.congr_fun repH_unit_iso.hom_inv_id z
      right_inv := fun c => LinearMap.congr_fun repH_unit_iso.inv_hom_id c }
  exact (e.isSimpleModule_iff).mpr (isSimple_repH 0)

lemma repH_not_iso : ¬ Nonempty (repH 0 ≅ repH 1) := by
  rintro ⟨e⟩
  let u0 : (repH 0).carrier := (repHEquivC 0).symm 1
  have h := map_smul (FdRep.toLinearMap e.hom) hE0 u0
  have h0 : hE0 • u0 = u0 := by
    change (1 : ℂ) * 1 = 1; ring
  have h1 : hE0 • (FdRep.toLinearMap e.hom u0) = 0 := by
    change (0 : ℂ) * repHEquivC 1 (FdRep.toLinearMap e.hom u0) = 0; ring
  rw [h0, h1] at h
  have hinv := LinearMap.congr_fun e.hom_inv_id u0
  change FdRep.toLinearMap e.inv (FdRep.toLinearMap e.hom u0) = u0 at hinv
  rw [h, map_zero] at hinv
  have h01 : (0 : ℂ) = 1 := by
    have h1 := congrArg (repHEquivC 0) hinv
    rw [map_zero, LinearEquiv.apply_symm_apply] at h1
    exact h1
  exact zero_ne_one h01

/-- Every simple `H2`-module is isomorphic to either `repH 0` or `repH 1`. -/
lemma simple_repH_dichotomy (V : FdRep H2) (hV : IsSimpleModule H2 V.carrier) :
    Nonempty (V ≅ repH 0) ∨ Nonempty (V ≅ repH 1) := by
  let _ : Module H2 V.carrier := V.moduleA
  have hne : Nontrivial V.carrier := hV.nontrivial
  rcases exists_ne (0 : V.carrier) with ⟨v, hv⟩
  have hsum : hE0 • v + hE1 • v = v := by
    rw [← add_smul]
    have h1 : hE0 + hE1 = (1 : H2) := by ext <;> simp [hE0, hE1]
    rw [h1, one_smul]
  by_cases h0 : hE0 • v ≠ 0
  · left
    let v0 : V.carrier := hE0 • v
    have hv0_0 : hE0 • v0 = v0 := by
      dsimp [v0]; rw [← mul_smul]
      have : hE0 * hE0 = hE0 := by ext <;> simp [hE0]
      rw [this]
    have hv0_1 : hE1 • v0 = 0 := by
      dsimp [v0]; rw [← mul_smul]
      have : hE1 * hE0 = 0 := by ext <;> simp [hE0, hE1]
      rw [this, zero_smul]
    let f : (repH 0).carrier →ₗ[H2] V.carrier :=
      { toFun := fun c => repHEquivC 0 c • v0
        map_add' := fun c₁ c₂ => add_smul (repHEquivC 0 c₁) (repHEquivC 0 c₂) v0
        map_smul' := fun p c => by
          have hp : p = p.1 • hE0 + p.2 • hE1 := by ext <;> simp [hE0, hE1]
          change (p.1 * repHEquivC 0 c) • v0 = p • (repHEquivC 0 c • v0)
          conv_rhs => rw [hp, add_smul, smul_assoc, smul_assoc,
            smul_comm hE0 (repHEquivC 0 c), smul_comm hE1 (repHEquivC 0 c),
            hv0_0, hv0_1, smul_zero, smul_zero, add_zero, smul_smul] }
    have hf_ne : f ≠ 0 := by
      intro hf0
      have h1 := LinearMap.congr_fun hf0 ((repHEquivC 0).symm 1)
      have h2 : v0 = 0 := by
        change repHEquivC 0 ((repHEquivC 0).symm 1) • v0 = 0 at h1
        simpa using h1
      exact h0 h2
    have hker : LinearMap.ker f = ⊥ := by
      rcases (isSimple_repH 0).eq_bot_or_eq_top (LinearMap.ker f) with hk | hk
      · exact hk
      · exfalso; apply hf_ne; ext x
        have : x ∈ LinearMap.ker f := hk.symm ▸ Submodule.mem_top
        exact this
    have hran : LinearMap.range f = ⊤ := by
      rcases hV.eq_bot_or_eq_top (LinearMap.range f) with hr | hr
      · exfalso; apply hf_ne; ext x
        have : f x ∈ (⊥ : Submodule H2 V.carrier) := hr ▸ LinearMap.mem_range_self f x
        exact this
      · exact hr
    let e := LinearEquiv.ofBijective f
      ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hran⟩
    refine ⟨{ hom := e.symm.toLinearMap, inv := e.toLinearMap, hom_inv_id := ?_, inv_hom_id := ?_ }⟩
    · apply LinearMap.ext; intro x; exact e.apply_symm_apply x
    · apply LinearMap.ext; intro x; exact e.symm_apply_apply x
  · right
    push Not at h0
    have h1 : hE1 • v ≠ 0 := by
      intro h1
      rw [h0, h1, add_zero] at hsum
      exact hv hsum.symm
    let v1 : V.carrier := hE1 • v
    have hv1_1 : hE1 • v1 = v1 := by
      dsimp [v1]; rw [← mul_smul]
      have : hE1 * hE1 = hE1 := by ext <;> simp [hE1]
      rw [this]
    have hv1_0 : hE0 • v1 = 0 := by
      dsimp [v1]; rw [← mul_smul]
      have : hE0 * hE1 = 0 := by ext <;> simp [hE0, hE1]
      rw [this, zero_smul]
    let f : (repH 1).carrier →ₗ[H2] V.carrier :=
      { toFun := fun c => repHEquivC 1 c • v1
        map_add' := fun c₁ c₂ => add_smul (repHEquivC 1 c₁) (repHEquivC 1 c₂) v1
        map_smul' := fun p c => by
          have hp : p = p.1 • hE0 + p.2 • hE1 := by ext <;> simp [hE0, hE1]
          change (p.2 * repHEquivC 1 c) • v1 = p • (repHEquivC 1 c • v1)
          conv_rhs => rw [hp, add_smul, smul_assoc, smul_assoc,
            smul_comm hE0 (repHEquivC 1 c), smul_comm hE1 (repHEquivC 1 c),
            hv1_0, hv1_1, smul_zero, smul_zero, zero_add, smul_smul] }
    have hf_ne : f ≠ 0 := by
      intro hf0
      have h2 := LinearMap.congr_fun hf0 ((repHEquivC 1).symm 1)
      have h3 : v1 = 0 := by
        change repHEquivC 1 ((repHEquivC 1).symm 1) • v1 = 0 at h2
        simpa using h2
      exact h1 h3
    have hker : LinearMap.ker f = ⊥ := by
      rcases (isSimple_repH 1).eq_bot_or_eq_top (LinearMap.ker f) with hk | hk
      · exact hk
      · exfalso; apply hf_ne; ext x
        have : x ∈ LinearMap.ker f := hk.symm ▸ Submodule.mem_top
        exact this
    have hran : LinearMap.range f = ⊤ := by
      rcases hV.eq_bot_or_eq_top (LinearMap.range f) with hr | hr
      · exfalso; apply hf_ne; ext x
        have : f x ∈ (⊥ : Submodule H2 V.carrier) := hr ▸ LinearMap.mem_range_self f x
        exact this
      · exact hr
    let e := LinearEquiv.ofBijective f
      ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hran⟩
    refine ⟨{ hom := e.symm.toLinearMap, inv := e.toLinearMap, hom_inv_id := ?_, inv_hom_id := ?_ }⟩
    · apply LinearMap.ext; intro x; exact e.apply_symm_apply x
    · apply LinearMap.ext; intro x; exact e.symm_apply_apply x

/-- Tensor product of simple `H2`-modules: `repH i ⊗̂ repH j ≅ repH (i + j)`. -/
noncomputable def repH_tensor_iso (i j : Fin 2) :
    tensorObj (repH i) (repH j) ≅ repH (i + j) := by
  have hact1 : ∀ t : (repH i).carrier ⊗[ℂ] (repH j).carrier,
      actDelta (repH i) (repH j) (1 : H2) t = t := by
    intro t
    unfold actDelta
    dsimp only [LinearMap.comp_apply]
    rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def]
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp [actPair, lsmulRep]
    | add x y hx hy => rw [map_add, hx, hy]
  let mulC : (repH i).carrier ⊗[ℂ] (repH j).carrier →ₗ[ℂ] (repH (i + j)).carrier :=
    TensorProduct.lift
      (((LinearMap.mul ℂ ℂ).compl₁₂ (repHEquivC i).toLinearMap (repHEquivC j).toLinearMap).compr₂
        (repHEquivC (i + j)).symm.toLinearMap)
  have hmul_smul : ∀ (p : H2) (t : (repH i).carrier ⊗[ℂ] (repH j).carrier),
      mulC (actDelta (repH i) (repH j) p t) = p • mulC t := by
    intro p t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      change mulC (actPair (repH i) (repH j) (comulH2 p) (u ⊗ₜ[ℂ] v)) = p • mulC (u ⊗ₜ[ℂ] v)
      simp only [comulH2, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
        LinearMap.add_apply, LinearMap.smul_apply, actPair, lsmulRep, TensorProduct.lift.tmul,
        LinearMap.mk₂_apply, TensorProduct.map_tmul]
      change p.1 * ((if i = 0 then (1 : ℂ) else 0) * repHEquivC i u * ((if j = 0 then 1 else 0) * repHEquivC j v) +
        (if i = 0 then 0 else 1) * repHEquivC i u * ((if j = 0 then 0 else 1) * repHEquivC j v)) +
        p.2 * ((if i = 0 then 1 else 0) * repHEquivC i u * ((if j = 0 then 0 else 1) * repHEquivC j v) +
        (if i = 0 then 0 else 1) * repHEquivC i u * ((if j = 0 then 1 else 0) * repHEquivC j v)) =
        (if i + j = 0 then p.1 else p.2) * (repHEquivC i u * repHEquivC j v)
      fin_cases i <;> fin_cases j <;> simp
    | add x y hx hy => rw [map_add, map_add, map_add, smul_add, hx, hy]
  let homMap : (tensorObj (repH i) (repH j)).carrier →ₗ[H2] (repH (i + j)).carrier :=
    { toFun := fun w => mulC w.1
      map_add' := fun w₁ w₂ => map_add mulC w₁.1 w₂.1
      map_smul' := fun p w => hmul_smul p w.1 }
  let u1j : (repH j).carrier := (repHEquivC j).symm 1
  let invMap : (repH (i + j)).carrier →ₗ[H2] (tensorObj (repH i) (repH j)).carrier :=
    { toFun := fun c => projTensor (repH i) (repH j) ((repHEquivC i).symm (repHEquivC (i + j) c) ⊗ₜ[ℂ] u1j)
      map_add' := fun c₁ c₂ => by
        rw [map_add, map_add, TensorProduct.add_tmul, map_add]
      map_smul' := fun p c => by
        apply Subtype.ext
        change actDelta (repH i) (repH j) 1 ((repHEquivC i).symm (repHEquivC (i + j) (p • c)) ⊗ₜ[ℂ] u1j) =
          actDelta (repH i) (repH j) p (actDelta (repH i) (repH j) 1
            ((repHEquivC i).symm (repHEquivC (i + j) c) ⊗ₜ[ℂ] u1j))
        rw [hact1, hact1]
        change (repHEquivC i).symm ((if i + j = 0 then p.1 else p.2) * repHEquivC (i + j) c) ⊗ₜ[ℂ] u1j =
          actPair (repH i) (repH j) (comulH2 p) ((repHEquivC i).symm (repHEquivC (i + j) c) ⊗ₜ[ℂ] u1j)
        simp only [comulH2, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
          LinearMap.add_apply, LinearMap.smul_apply, actPair, lsmulRep, TensorProduct.lift.tmul,
          LinearMap.mk₂_apply, TensorProduct.map_tmul]
        let cval : ℂ := repHEquivC (i + j) c
        let ci : (repH i).carrier := (repHEquivC i).symm cval
        fin_cases i <;> fin_cases j
        · change (p.1 • ci) ⊗ₜ[ℂ] u1j =
            p.1 • (((1 : ℂ) • ci) ⊗ₜ[ℂ] ((1 : ℂ) • u1j) + ((0 : ℂ) • ci) ⊗ₜ[ℂ] ((0 : ℂ) • u1j)) +
            p.2 • (((1 : ℂ) • ci) ⊗ₜ[ℂ] ((0 : ℂ) • u1j) + ((0 : ℂ) • ci) ⊗ₜ[ℂ] ((1 : ℂ) • u1j))
          simp [TensorProduct.smul_tmul']
        · change (p.2 • ci) ⊗ₜ[ℂ] u1j =
            p.1 • (((1 : ℂ) • ci) ⊗ₜ[ℂ] ((0 : ℂ) • u1j) + ((0 : ℂ) • ci) ⊗ₜ[ℂ] ((1 : ℂ) • u1j)) +
            p.2 • (((1 : ℂ) • ci) ⊗ₜ[ℂ] ((1 : ℂ) • u1j) + ((0 : ℂ) • ci) ⊗ₜ[ℂ] ((0 : ℂ) • u1j))
          simp [TensorProduct.smul_tmul']
        · change (p.2 • ci) ⊗ₜ[ℂ] u1j =
            p.1 • (((0 : ℂ) • ci) ⊗ₜ[ℂ] ((1 : ℂ) • u1j) + ((1 : ℂ) • ci) ⊗ₜ[ℂ] ((0 : ℂ) • u1j)) +
            p.2 • (((0 : ℂ) • ci) ⊗ₜ[ℂ] ((0 : ℂ) • u1j) + ((1 : ℂ) • ci) ⊗ₜ[ℂ] ((1 : ℂ) • u1j))
          simp [TensorProduct.smul_tmul']
        · change (p.1 • ci) ⊗ₜ[ℂ] u1j =
            p.1 • (((0 : ℂ) • ci) ⊗ₜ[ℂ] ((0 : ℂ) • u1j) + ((1 : ℂ) • ci) ⊗ₜ[ℂ] ((1 : ℂ) • u1j)) +
            p.2 • (((0 : ℂ) • ci) ⊗ₜ[ℂ] ((1 : ℂ) • u1j) + ((1 : ℂ) • ci) ⊗ₜ[ℂ] ((0 : ℂ) • u1j))
          simp [TensorProduct.smul_tmul'] }
  refine { hom := homMap, inv := invMap, hom_inv_id := ?_, inv_hom_id := ?_ }
  · apply LinearMap.ext; intro w
    apply Subtype.ext
    change actDelta (repH i) (repH j) 1
      ((repHEquivC i).symm (repHEquivC (i + j) (mulC w.1)) ⊗ₜ[ℂ] u1j) = w.1
    rw [hact1]
    have htmul : ∀ t : (repH i).carrier ⊗[ℂ] (repH j).carrier,
        (repHEquivC i).symm (repHEquivC (i + j) (mulC t)) ⊗ₜ[ℂ] u1j = t := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul u v =>
        have hv : v = repHEquivC j v • u1j := by
          apply (repHEquivC j).injective
          rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
        conv_rhs => rw [hv, ← TensorProduct.smul_tmul]
        congr 1
        apply (repHEquivC i).injective
        change repHEquivC i u * repHEquivC j v = repHEquivC j v * repHEquivC i u
        ring
      | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
    exact htmul w.1
  · apply LinearMap.ext; intro c
    change mulC (actDelta (repH i) (repH j) 1
      ((repHEquivC i).symm (repHEquivC (i + j) c) ⊗ₜ[ℂ] u1j)) = c
    rw [hact1]
    apply (repHEquivC (i + j)).injective
    change repHEquivC (i + j) c * 1 = repHEquivC (i + j) c
    ring

lemma finrank_hom_repH (k i : Fin 2) :
    Module.finrank ℂ ((repH k).carrier →ₗ[H2] (repH i).carrier) = if k = i then 1 else 0 := by
  let _ : Module H2 (repH k).carrier := (repH k).moduleA
  let _ : Module H2 (repH i).carrier := (repH i).moduleA
  by_cases hki : k = i
  · subst hki
    simp only [ite_true]
    let u1 : (repH k).carrier := (repHEquivC k).symm 1
    let e : ((repH k).carrier →ₗ[H2] (repH k).carrier) ≃ₗ[ℂ] ℂ :=
      { toFun := fun f => repHEquivC k (f u1)
        map_add' := fun f g => by simp
        map_smul' := fun c f => by simp
        invFun := fun c =>
          { toFun := fun x => c • x
            map_add' := fun x y => smul_add c x y
            map_smul' := fun p x => smul_comm c p x }
        left_inv := fun f => by
          apply LinearMap.ext; intro x
          have h := map_smul f ((repHEquivC k x, repHEquivC k x) : H2) u1
          have hL : ((repHEquivC k x, repHEquivC k x) : H2) • u1 = x := by
            apply (repHEquivC k).injective
            change (if k = 0 then repHEquivC k x else repHEquivC k x) * 1 = repHEquivC k x
            simp
          have hR : ((repHEquivC k x, repHEquivC k x) : H2) • f u1 = repHEquivC k (f u1) • x := by
            apply (repHEquivC k).injective
            change (if k = 0 then repHEquivC k x else repHEquivC k x) * repHEquivC k (f u1) =
              repHEquivC k (f u1) * repHEquivC k x
            simp [mul_comm]
          rw [hL, hR] at h
          exact h.symm
        right_inv := fun c => by
          change repHEquivC k (c • u1) = c
          rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one] }
    rw [e.finrank_eq, Module.finrank_self]
  · simp only [hki, ite_false]
    have hsub : Subsingleton ((repH k).carrier →ₗ[H2] (repH i).carrier) := by
      refine ⟨fun f g => ?_⟩
      apply LinearMap.ext; intro x
      have hzero : ∀ (φ : (repH k).carrier →ₗ[H2] (repH i).carrier), φ x = 0 := by
        intro φ
        fin_cases k <;> fin_cases i
        · exact absurd rfl hki
        · have h := map_smul φ hE0 x
          have h1 : hE0 • x = x := by
            apply (repHEquivC 0).injective
            change (1 : ℂ) * repHEquivC 0 x = repHEquivC 0 x; ring
          have h2 : hE0 • φ x = 0 := by
            apply (repHEquivC 1).injective
            change (0 : ℂ) * repHEquivC 1 (φ x) = 0; ring
          rw [h1, h2] at h; exact h
        · have h := map_smul φ hE1 x
          have h1 : hE1 • x = x := by
            apply (repHEquivC 1).injective
            change (1 : ℂ) * repHEquivC 1 x = repHEquivC 1 x; ring
          have h2 : hE1 • φ x = 0 := by
            apply (repHEquivC 0).injective
            change (0 : ℂ) * repHEquivC 0 (φ x) = 0; ring
          rw [h1, h2] at h; exact h
        · exact absurd rfl hki
      rw [hzero f, hzero g]
    exact Module.finrank_zero_of_subsingleton

/-! ### Part 3: Strictly weak semisimple 8-dimensional Hopf algebra `W8 = M_2(ℂ) × M_2(ℂ)` -/

/-- The 8-dimensional semisimple algebra `M_2(ℂ) × M_2(ℂ)` carrying the twisted
Hayashi-Ostrik weak Hopf algebra structure for `Vec_{ℤ/2ℤ}^ω`. -/
abbrev W8 := Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ

/-- Matrix unit `E^a_{x, y}` in `W8`. -/
def E (a x y : Fin 2) : W8 :=
  if a = 0 then (Matrix.single x y 1, 0) else (0, Matrix.single x y 1)

/-- Coordinate functional extracting the `(a, x, y)` entry of `w : W8`. -/
def coordW (a x y : Fin 2) : W8 →ₗ[ℂ] ℂ where
  toFun w := if a = 0 then w.1 x y else w.2 x y
  map_add' u v := by split_ifs <;> simp
  map_smul' c u := by split_ifs <;> simp

lemma coordW_E (a x y b z w : Fin 2) :
    coordW a x y (E b z w) = if a = b ∧ x = z ∧ y = w then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [coordW, E, Matrix.single_apply, eq_comm]

lemma w8_eq_sum (w : W8) :
    w = ∑ a : Fin 2, ∑ x : Fin 2, ∑ y : Fin 2, coordW a x y w • E a x y := by
  apply Prod.ext
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coordW, E, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coordW, E, Fin.sum_univ_two]

lemma w8_one_eq_sum : (1 : W8) = ∑ a : Fin 2, ∑ x : Fin 2, E a x x := by
  apply Prod.ext
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E, Fin.sum_univ_two]

lemma matrix_single_mul (x y z w : Fin 2) :
    Matrix.single x y (1 : ℂ) * Matrix.single z w (1 : ℂ) =
      if y = z then Matrix.single x w 1 else 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.single_apply]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single y]
    · simp only [Matrix.single_apply, true_and, and_true]
      by_cases hxi : x = i <;> by_cases hwj : w = j <;> simp [hxi, hwj]
    · intro k _ hky
      simp [Ne.symm hky]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  · simp only [Matrix.zero_apply]
    apply Finset.sum_eq_zero; intro k _
    by_cases hky : y = k
    · subst hky; simp [Ne.symm h]
    · simp [hky]

lemma E_mul (a x y b z w : Fin 2) :
    E a x y * E b z w = if a = b ∧ y = z then E a x w else 0 := by
  fin_cases a <;> fin_cases b
  · by_cases hyz : y = z <;> simp [E, hyz]
  · simp [E]
  · simp [E]
  · by_cases hyz : y = z <;> simp [E, hyz]

/-- The nontrivial normalized 3-cocycle `ω ∈ Z³(ℤ/2ℤ, ℂˣ)` with `ω(1, 1, 1) = -1`. -/
def omega (a b c : Fin 2) : ℂ :=
  if a = 1 ∧ b = 1 ∧ c = 1 then -1 else 1

lemma omega_sq (a b c : Fin 2) : omega a b c * omega a b c = 1 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [omega]

lemma omega_zero_left (b c : Fin 2) : omega 0 b c = 1 := by
  simp [omega]

lemma omega_zero_mid (a c : Fin 2) : omega a 0 c = 1 := by
  simp [omega]

lemma omega_cocycle (a b c d : Fin 2) :
    omega a b c * omega a (b + c) d * omega b c d =
      omega (a + b) c d * omega a b (c + d) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> norm_num [omega]

lemma omega_shift (d x y : Fin 2) :
    omega d d (d + x) * omega d d (d + y) = omega d d x * omega d d y := by
  fin_cases d <;> fin_cases x <;> fin_cases y <;> norm_num [omega]

lemma fin2_add_self (a : Fin 2) : a + a = 0 := by
  fin_cases a <;> rfl

lemma fin2_add_cancel (a b : Fin 2) : a + b + b = a := by
  fin_cases a <;> fin_cases b <;> rfl

/-- Linear map equality on `W8` checks on the 8 basis elements `E a x y`. -/
lemma linearMap_ext_W8 {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {f g : W8 →ₗ[ℂ] M} (h : ∀ a x y : Fin 2, f (E a x y) = g (E a x y)) : f = g := by
  apply LinearMap.ext; intro w
  rw [w8_eq_sum w]
  simp only [map_sum, map_smul, h]

/-- Twisted weak comultiplication on `W8`. -/
noncomputable def comulW : W8 →ₗ[ℂ] W8 ⊗[ℂ] W8 :=
  ∑ c : Fin 2, ∑ x : Fin 2, ∑ y : Fin 2, ∑ b : Fin 2,
    (omega (c + b) b y * omega (c + b) b x) •
      (coordW c x y).smulRight (E (c + b) (b + x) (b + y) ⊗ₜ[ℂ] E b x y)

/-- Weak counit on `W8`: sum of the entries of the first `M_2(ℂ)` block. -/
def counitW : W8 →ₗ[ℂ] ℂ :=
  ∑ x : Fin 2, ∑ y : Fin 2, coordW 0 x y

/-- Antipode on `W8`. -/
def antipodeW : W8 →ₗ[ℂ] W8 :=
  ∑ c : Fin 2, ∑ x : Fin 2, ∑ y : Fin 2,
    (omega c c x * omega c c y) • (coordW c x y).smulRight (E c (c + y) (c + x))

lemma comulW_E (c x y : Fin 2) :
    comulW (E c x y) =
      ∑ b : Fin 2, (omega (c + b) b y * omega (c + b) b x) •
        (E (c + b) (b + x) (b + y) ⊗ₜ[ℂ] E b x y) := by
  simp only [comulW, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    coordW_E]
  rw [Finset.sum_eq_single c]
  · rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp
      · intro y' _ hy'; simp [hy']
      · intro hy; exact absurd (Finset.mem_univ y) hy
    · intro x' _ hx'; simp [hx']
    · intro hx; exact absurd (Finset.mem_univ x) hx
  · intro c' _ hc'; simp [hc']
  · intro hc; exact absurd (Finset.mem_univ c) hc

lemma counitW_E (c x y : Fin 2) :
    counitW (E c x y) = if c = 0 then 1 else 0 := by
  simp only [counitW, LinearMap.sum_apply, coordW_E]
  by_cases hc : c = 0
  · subst hc
    simp only [ite_true]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp
      · intro y' _ hy'; simp [hy']
      · intro hy; exact absurd (Finset.mem_univ y) hy
    · intro x' _ hx'; simp [hx']
    · intro hx; exact absurd (Finset.mem_univ x) hx
  · simp only [hc, ite_false]
    apply Finset.sum_eq_zero; intro x' _
    apply Finset.sum_eq_zero; intro y' _
    simp [Ne.symm hc]

lemma antipodeW_E (c x y : Fin 2) :
    antipodeW (E c x y) = (omega c c x * omega c c y) • E c (c + y) (c + x) := by
  simp only [antipodeW, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    coordW_E]
  rw [Finset.sum_eq_single c]
  · rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp
      · intro y' _ hy'; simp [hy']
      · intro hy; exact absurd (Finset.mem_univ y) hy
    · intro x' _ hx'; simp [hx']
    · intro hx; exact absurd (Finset.mem_univ x) hx
  · intro c' _ hc'; simp [hc']
  · intro hc; exact absurd (Finset.mem_univ c) hc

lemma comulW_one :
    comulW (1 : W8) =
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ x : Fin 2, E a (b + x) (b + x) ⊗ₜ[ℂ] E b x x := by
  rw [w8_one_eq_sum]
  simp only [map_sum, comulW_E, omega_sq, one_smul]
  conv_lhs =>
    arg 2; ext c
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  fin_cases b <;> simp [Fin.sum_univ_two, add_comm]

noncomputable instance instCoalgebraW8 : Coalgebra ℂ W8 where
  comul := comulW
  counit := counitW
  coassoc := by
    apply linearMap_ext_W8; intro d x y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, comulW_E, map_sum, map_smul,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.tmul_sum,
      TensorProduct.smul_tmul']
    have h1x : (1 : Fin 2) + (1 + x) = x := by rw [← add_assoc, fin2_add_self, zero_add]
    have h1y : (1 : Fin 2) + (1 + y) = y := by rw [← add_assoc, fin2_add_self, zero_add]
    have h1 : omega 1 1 (1 + y) * omega 1 1 (1 + x) = omega 1 1 y * omega 1 1 x :=
      omega_shift 1 y x
    fin_cases d
    · dsimp only [Fin.zero_eta, Fin.isValue]
      simp only [Fin.sum_univ_two, Fin.isValue, Fin.reduceAdd, zero_add, add_zero,
        omega_zero_left, omega_zero_mid, mul_one, one_smul, h1x, h1y,
        TensorProduct.add_tmul, map_add, TensorProduct.assoc_tmul]
      simp only [TensorProduct.smul_tmul', TensorProduct.add_tmul, map_add,
        TensorProduct.assoc_tmul, smul_add]
      rw [TensorProduct.smul_tmul (omega 1 1 y * omega 1 1 x) (E 0 x y),
        TensorProduct.smul_tmul' (omega 1 1 y * omega 1 1 x)]
      abel
    · dsimp only [Fin.mk_one, Fin.isValue]
      simp only [Fin.sum_univ_two, Fin.isValue, Fin.reduceAdd, zero_add, add_zero,
        omega_zero_left, omega_zero_mid, mul_one, one_smul, h1x, h1y, h1,
        TensorProduct.add_tmul, map_add, TensorProduct.assoc_tmul]
      rw [TensorProduct.smul_tmul (omega 1 1 y * omega 1 1 x) (E 1 x y),
        TensorProduct.smul_tmul' (omega 1 1 y * omega 1 1 x)]
      abel
  rTensor_counit_comp_comul := by
    apply linearMap_ext_W8; intro c x y
    simp only [LinearMap.comp_apply, comulW_E, map_sum, map_smul, LinearMap.rTensor_tmul,
      counitW_E]
    fin_cases c <;> simp [Fin.sum_univ_two, omega_zero_left]
  lTensor_counit_comp_comul := by
    apply linearMap_ext_W8; intro c x y
    simp only [LinearMap.comp_apply, comulW_E, map_sum, map_smul, LinearMap.lTensor_tmul,
      counitW_E]
    fin_cases c <;> simp [Fin.sum_univ_two, omega_zero_mid]

lemma targetCounit_W8_E (c x y : Fin 2) :
    targetCounit ℂ (E c x y) =
      if c = 0 then E 0 x x + E 1 (1 + x) (1 + x) else 0 := by
  unfold targetCounit
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  have hc1 : Coalgebra.comul (R := ℂ) (1 : W8) = comulW (1 : W8) := rfl
  have hε : Coalgebra.counit (R := ℂ) (A := W8) = counitW := rfl
  rw [hc1, hε, comulW_one]
  simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearMap.mulRight_apply,
    E_mul, apply_ite counitW, map_zero, counitW_E, TensorProduct.lid_tmul]
  rw [Finset.sum_eq_single (0 : Fin 2)]
  · rw [Fin.sum_univ_two]
    by_cases hc : c = 0
    · subst hc
      simp only [ite_true, true_and, zero_add]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single (1 + x)]
        · have h1x : (1 : Fin 2) + (1 + x) = x := by rw [← add_assoc, fin2_add_self, zero_add]
          simp [h1x]
        · intro s _ hs
          have hne : 1 + s ≠ x := by
            intro heq; apply hs
            calc s = 1 + (1 + s) := by rw [← add_assoc, fin2_add_self, zero_add]
              _ = 1 + x := by rw [heq]
          simp [hne]
        · intro hx; exact absurd (Finset.mem_univ _) hx
      · intro s _ hs; simp [hs]
      · intro hx; exact absurd (Finset.mem_univ _) hx
    · simp only [hc, ite_false]
      have hne0 : (0 : Fin 2) ≠ c := Ne.symm hc
      simp [hne0]
  · intro a _ ha
    apply Finset.sum_eq_zero; intro b _
    apply Finset.sum_eq_zero; intro s _
    by_cases h : a = c ∧ b + s = x
    · rcases h with ⟨hac, _⟩; subst hac; simp [ha]
    · simp [h]
  · intro h0; exact absurd (Finset.mem_univ _) h0

lemma sourceCounit_W8_E (c x y : Fin 2) :
    sourceCounit ℂ (E c x y) =
      if c = 0 then E 0 y y + E 1 y y else 0 := by
  unfold sourceCounit
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  have hc1 : Coalgebra.comul (R := ℂ) (1 : W8) = comulW (1 : W8) := rfl
  have hε : Coalgebra.counit (R := ℂ) (A := W8) = counitW := rfl
  rw [hc1, hε, comulW_one]
  simp only [map_sum, LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    E_mul, apply_ite counitW, map_zero, counitW_E, TensorProduct.rid_tmul]
  by_cases hc : c = 0
  · subst hc
    simp only [ite_true]
    rw [Fin.sum_univ_two]
    congr 1
    · rw [Finset.sum_eq_single (0 : Fin 2)]
      · rw [Finset.sum_eq_single y]
        · simp
        · intro s _ hs; simp [Ne.symm hs]
        · intro hy; exact absurd (Finset.mem_univ _) hy
      · intro b _ hb
        apply Finset.sum_eq_zero; intro s _
        simp [Ne.symm hb]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · rw [Finset.sum_eq_single (0 : Fin 2)]
      · rw [Finset.sum_eq_single y]
        · simp
        · intro s _ hs; simp [Ne.symm hs]
        · intro hy; exact absurd (Finset.mem_univ _) hy
      · intro b _ hb
        apply Finset.sum_eq_zero; intro s _
        simp [Ne.symm hb]
      · intro h0; exact absurd (Finset.mem_univ _) h0
  · simp only [hc, ite_false]
    apply Finset.sum_eq_zero; intro a _
    apply Finset.sum_eq_zero; intro b _
    apply Finset.sum_eq_zero; intro s _
    split_ifs <;> simp_all

lemma targetCounitBar_W8_E (c x y : Fin 2) :
    targetCounitBar ℂ (E c x y) =
      if c = 0 then E 0 x x + E 1 x x else 0 := by
  unfold targetCounitBar
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  have hc1 : Coalgebra.comul (R := ℂ) (1 : W8) = comulW (1 : W8) := rfl
  have hε : Coalgebra.counit (R := ℂ) (A := W8) = counitW := rfl
  rw [hc1, hε, comulW_one]
  simp only [map_sum, LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearMap.mulRight_apply,
    E_mul, apply_ite counitW, map_zero, counitW_E, TensorProduct.rid_tmul]
  by_cases hc : c = 0
  · subst hc
    simp only [ite_true]
    rw [Fin.sum_univ_two]
    congr 1
    · rw [Finset.sum_eq_single (0 : Fin 2)]
      · rw [Finset.sum_eq_single x]
        · simp
        · intro s _ hs; simp [hs]
        · intro hx; exact absurd (Finset.mem_univ _) hx
      · intro b _ hb
        apply Finset.sum_eq_zero; intro s _
        simp [hb]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · rw [Finset.sum_eq_single (0 : Fin 2)]
      · rw [Finset.sum_eq_single x]
        · simp
        · intro s _ hs; simp [hs]
        · intro hx; exact absurd (Finset.mem_univ _) hx
      · intro b _ hb
        apply Finset.sum_eq_zero; intro s _
        simp [hb]
      · intro h0; exact absurd (Finset.mem_univ _) h0
  · simp only [hc, ite_false]
    apply Finset.sum_eq_zero; intro a _
    apply Finset.sum_eq_zero; intro b _
    apply Finset.sum_eq_zero; intro s _
    split_ifs <;> simp_all

lemma sum_mul_W3 {ι : Type*} (s : Finset ι) (f : ι → (W8 ⊗[ℂ] W8) ⊗[ℂ] W8)
    (b : (W8 ⊗[ℂ] W8) ⊗[ℂ] W8) :
    (∑ i ∈ s, f i) * b = ∑ i ∈ s, f i * b := by
  let inst : Semiring ((W8 ⊗[ℂ] W8) ⊗[ℂ] W8) := inferInstance
  exact @Finset.sum_mul _ _ inst.toNonUnitalNonAssocSemiring s f b

lemma mul_sum_W3 {ι : Type*} (s : Finset ι) (a : (W8 ⊗[ℂ] W8) ⊗[ℂ] W8)
    (f : ι → (W8 ⊗[ℂ] W8) ⊗[ℂ] W8) :
    a * (∑ i ∈ s, f i) = ∑ i ∈ s, a * f i := by
  let inst : Semiring ((W8 ⊗[ℂ] W8) ⊗[ℂ] W8) := inferInstance
  exact @Finset.mul_sum _ _ inst.toNonUnitalNonAssocSemiring s f a

lemma comulW_one_tmul_one :
    (comulW (1 : W8) ⊗ₜ[ℂ] (1 : W8)) =
      ∑ p : Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2,
        (E p.1 (p.2.1 + p.2.2.1) (p.2.1 + p.2.2.1) ⊗ₜ[ℂ] E p.2.1 p.2.2.1 p.2.2.1) ⊗ₜ[ℂ]
          E p.2.2.2.1 p.2.2.2.2 p.2.2.2.2 := by
  rw [comulW_one, w8_one_eq_sum]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, Fintype.sum_prod_type]
  trans ∑ u : Fin 2 × Fin 2, ∑ v : Fin 2 × Fin 2 × Fin 2,
      (E v.1 (v.2.1 + v.2.2) (v.2.1 + v.2.2) ⊗ₜ[ℂ] E v.2.1 v.2.2 v.2.2) ⊗ₜ[ℂ] E u.1 u.2 u.2
  · simp only [Fintype.sum_prod_type]
  · rw [Finset.sum_comm]; simp only [Fintype.sum_prod_type]

lemma one_tmul_comulW_one :
    (TensorProduct.assoc ℂ W8 W8 W8).symm ((1 : W8) ⊗ₜ[ℂ] comulW (1 : W8)) =
      ∑ q : Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2,
        (E q.1 q.2.1 q.2.1 ⊗ₜ[ℂ] E q.2.2.1 (q.2.2.2.1 + q.2.2.2.2) (q.2.2.2.1 + q.2.2.2.2)) ⊗ₜ[ℂ]
          E q.2.2.2.1 q.2.2.2.2 q.2.2.2.2 := by
  rw [comulW_one, w8_one_eq_sum]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum,
    TensorProduct.assoc_symm_tmul, Fintype.sum_prod_type]
  trans ∑ u : Fin 2 × Fin 2 × Fin 2, ∑ v : Fin 2 × Fin 2,
      (E v.1 v.2 v.2 ⊗ₜ[ℂ] E u.1 (u.2.1 + u.2.2) (u.2.1 + u.2.2)) ⊗ₜ[ℂ] E u.2.1 u.2.2 u.2.2
  · simp only [Fintype.sum_prod_type]
  · rw [Finset.sum_comm]; simp only [Fintype.sum_prod_type]

lemma comulW_one_mul_left :
    comulW.rTensor W8 (comulW (1 : W8)) =
      (comulW (1 : W8) ⊗ₜ[ℂ] (1 : W8)) *
        (TensorProduct.assoc ℂ W8 W8 W8).symm ((1 : W8) ⊗ₜ[ℂ] comulW (1 : W8)) := by
  rw [comulW_one_tmul_one, one_tmul_comulW_one, sum_mul_W3]
  simp_rw [mul_sum_W3, Algebra.TensorProduct.tmul_mul_tmul, E_mul]
  rw [comulW_one]
  have hLHS : comulW.rTensor W8
      (∑ a : Fin 2, ∑ b : Fin 2, ∑ x : Fin 2, E a (b + x) (b + x) ⊗ₜ[ℂ] E b x x) =
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ x : Fin 2,
        (E a (b + c + x) (b + c + x) ⊗ₜ[ℂ] E b (c + x) (c + x)) ⊗ₜ[ℂ] E c x x := by
    simp only [map_sum, LinearMap.rTensor_tmul, comulW_E, omega_sq, one_smul,
      TensorProduct.sum_tmul]
    conv_lhs =>
      arg 2; ext a
      arg 2; ext c
      rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext a
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    fin_cases b
    · dsimp only [Fin.zero_eta, Fin.isValue]
      simp only [Fin.sum_univ_two, Fin.isValue, zero_add, add_zero]
    · dsimp only [Fin.mk_one, Fin.isValue]
      simp only [Fin.sum_univ_two, Fin.isValue, zero_add, add_zero, add_assoc]
      have h11 : (1 : Fin 2) + 1 = 0 := rfl
      rw [h11]
      abel
  rw [hLHS]
  symm
  simp only [Fintype.sum_prod_type]
  have hinner : ∀ (a₁ b₁ x₁ c₁ z₁ : Fin 2),
      (∑ a₂ : Fin 2, ∑ w₂ : Fin 2, ∑ b₂ : Fin 2, ∑ c₂ : Fin 2, ∑ x₂ : Fin 2,
        ((if a₁ = a₂ ∧ b₁ + x₁ = w₂ then E a₁ (b₁ + x₁) w₂ else 0) ⊗ₜ[ℂ]
          (if b₁ = b₂ ∧ x₁ = c₂ + x₂ then E b₁ x₁ (c₂ + x₂) else 0)) ⊗ₜ[ℂ]
          (if c₁ = c₂ ∧ z₁ = x₂ then E c₁ z₁ x₂ else 0)) =
      if x₁ = c₁ + z₁ then
        (E a₁ (b₁ + c₁ + z₁) (b₁ + c₁ + z₁) ⊗ₜ[ℂ] E b₁ (c₁ + z₁) (c₁ + z₁)) ⊗ₜ[ℂ] E c₁ z₁ z₁
      else 0 := by
    intro a₁ b₁ x₁ c₁ z₁
    rw [Finset.sum_eq_single a₁]
    · rw [Finset.sum_eq_single (b₁ + x₁)]
      · rw [Finset.sum_eq_single b₁]
        · rw [Finset.sum_eq_single c₁]
          · rw [Finset.sum_eq_single z₁]
            · simp only [true_and, ite_true]
              by_cases h : x₁ = c₁ + z₁
              · subst h
                simp only [ite_true, add_assoc]
              · simp [h]
            · intro x₂ _ hx₂; simp [Ne.symm hx₂]
            · intro hz; exact absurd (Finset.mem_univ _) hz
          · intro c₂ _ hc₂; apply Finset.sum_eq_zero; intro x₂ _; simp [Ne.symm hc₂]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        · intro b₂ _ hb₂; apply Finset.sum_eq_zero; intro c₂ _
          apply Finset.sum_eq_zero; intro x₂ _; simp [Ne.symm hb₂]
        · intro hb; exact absurd (Finset.mem_univ _) hb
      · intro w₂ _ hw₂; apply Finset.sum_eq_zero; intro b₂ _
        apply Finset.sum_eq_zero; intro c₂ _; apply Finset.sum_eq_zero; intro x₂ _
        simp [Ne.symm hw₂]
      · intro hw; exact absurd (Finset.mem_univ _) hw
    · intro a₂ _ ha₂; apply Finset.sum_eq_zero; intro w₂ _
      apply Finset.sum_eq_zero; intro b₂ _; apply Finset.sum_eq_zero; intro c₂ _
      apply Finset.sum_eq_zero; intro x₂ _; simp [Ne.symm ha₂]
    · intro ha; exact absurd (Finset.mem_univ _) ha
  simp_rw [hinner]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z₁ _ => ?_
  rw [Finset.sum_eq_single (c₁ + z₁)]
  · simp
  · intro x₁ _ hx₁; simp [hx₁]
  · intro hx; exact absurd (Finset.mem_univ _) hx

lemma comulW_one_mul_right :
    comulW.rTensor W8 (comulW (1 : W8)) =
      (TensorProduct.assoc ℂ W8 W8 W8).symm ((1 : W8) ⊗ₜ[ℂ] comulW (1 : W8)) *
        (comulW (1 : W8) ⊗ₜ[ℂ] (1 : W8)) := by
  have hdiag : ∀ a₁ x₁ a₂ x₂ : Fin 2, E a₁ x₁ x₁ * E a₂ x₂ x₂ = E a₂ x₂ x₂ * E a₁ x₁ x₁ := by
    intro a₁ x₁ a₂ x₂
    rw [E_mul, E_mul]
    by_cases h : a₁ = a₂ ∧ x₁ = x₂
    · rcases h with ⟨ha, hx⟩; subst ha; subst hx; simp
    · have h' : ¬ (a₂ = a₁ ∧ x₂ = x₁) := fun ⟨ha, hx⟩ => h ⟨ha.symm, hx.symm⟩
      simp [h, h']
  have hcomm :
      (TensorProduct.assoc ℂ W8 W8 W8).symm ((1 : W8) ⊗ₜ[ℂ] comulW (1 : W8)) *
        (comulW (1 : W8) ⊗ₜ[ℂ] (1 : W8)) =
      (comulW (1 : W8) ⊗ₜ[ℂ] (1 : W8)) *
        (TensorProduct.assoc ℂ W8 W8 W8).symm ((1 : W8) ⊗ₜ[ℂ] comulW (1 : W8)) := by
    rw [comulW_one_tmul_one, one_tmul_comulW_one, sum_mul_W3, sum_mul_W3]
    simp_rw [mul_sum_W3, Algebra.TensorProduct.tmul_mul_tmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [hdiag q.1 q.2.1 p.1 (p.2.1 + p.2.2.1),
      hdiag q.2.2.1 (q.2.2.2.1 + q.2.2.2.2) p.2.1 p.2.2.1,
      hdiag q.2.2.2.1 q.2.2.2.2 p.2.2.2.1 p.2.2.2.2]
  exact comulW_one_mul_left.trans hcomm.symm

lemma comulW_mul (x y : W8) : comulW (x * y) = comulW x * comulW y := by
  have hbasis : ∀ (c₁ x₁ y₁ c₂ x₂ y₂ : Fin 2),
      comulW (E c₁ x₁ y₁ * E c₂ x₂ y₂) = comulW (E c₁ x₁ y₁) * comulW (E c₂ x₂ y₂) := by
    intro c₁ x₁ y₁ c₂ x₂ y₂
    rw [E_mul, comulW_E, comulW_E]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      Algebra.TensorProduct.tmul_mul_tmul, E_mul, smul_smul]
    split_ifs with h
    · rcases h with ⟨hc, hyx⟩
      subst hc; subst hyx
      rw [comulW_E]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.sum_eq_single b₁]
      · simp only [true_and, ite_true]
        congr 1
        calc omega (c₁ + b₁) b₁ y₂ * omega (c₁ + b₁) b₁ x₁
            = omega (c₁ + b₁) b₁ y₁ * omega (c₁ + b₁) b₁ y₁ *
              (omega (c₁ + b₁) b₁ y₂ * omega (c₁ + b₁) b₁ x₁) := by rw [omega_sq, one_mul]
          _ = omega (c₁ + b₁) b₁ y₁ * omega (c₁ + b₁) b₁ x₁ *
              (omega (c₁ + b₁) b₁ y₂ * omega (c₁ + b₁) b₁ y₁) := by ring
      · intro b₂ _ hb₂
        simp [Ne.symm hb₂]
      · intro hb; exact absurd (Finset.mem_univ _) hb
    · rw [map_zero]
      symm
      apply Finset.sum_eq_zero; intro b₁ _
      apply Finset.sum_eq_zero; intro b₂ _
      by_cases h1 : b₁ = b₂ ∧ y₁ = x₂
      · rcases h1 with ⟨hb, hyx⟩
        subst hb; subst hyx
        have hcne : c₁ + b₁ ≠ c₂ + b₁ := by
          intro heq; apply h; refine ⟨?_, rfl⟩
          calc c₁ = c₁ + b₁ + b₁ := (fin2_add_cancel c₁ b₁).symm
            _ = c₂ + b₁ + b₁ := by rw [heq]
            _ = c₂ := fin2_add_cancel c₂ b₁
        simp [hcne]
      · simp [h1]
  rw [w8_eq_sum x, w8_eq_sum y]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
    hbasis]

lemma counitW_mul_left (x y z : W8) :
    counitW (x * y * z) =
      TensorProduct.lift
        ((LinearMap.mul ℂ ℂ).compl₁₂
          (counitW ∘ₗ LinearMap.mulLeft ℂ x)
          (counitW ∘ₗ LinearMap.mulRight ℂ z))
        (comulW y) := by
  have hbasis : ∀ (a x₁ y₁ b z₁ w₁ c u₁ v₁ : Fin 2),
      counitW (E a x₁ y₁ * E b z₁ w₁ * E c u₁ v₁) =
        TensorProduct.lift
          ((LinearMap.mul ℂ ℂ).compl₁₂
            (counitW ∘ₗ LinearMap.mulLeft ℂ (E a x₁ y₁))
            (counitW ∘ₗ LinearMap.mulRight ℂ (E c u₁ v₁)))
          (comulW (E b z₁ w₁)) := by
    intro a x₁ y₁ b z₁ w₁ c u₁ v₁
    rw [comulW_E]
    simp only [map_sum, map_smul, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
      LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      LinearMap.mul_apply', smul_eq_mul, E_mul]
    rw [Finset.sum_eq_single (0 : Fin 2)]
    · simp only [add_zero, zero_add, omega_zero_mid, mul_one, one_mul]
      by_cases h1 : a = b ∧ y₁ = z₁
      · rcases h1 with ⟨hab, hyz⟩; subst hab; subst hyz
        by_cases h2 : a = c ∧ w₁ = u₁
        · rcases h2 with ⟨hac, hwu⟩; subst hac; subst hwu
          by_cases ha0 : a = 0
          · subst ha0; simp [E_mul, counitW_E]
          · simp [E_mul, counitW_E, ha0, Ne.symm ha0]
        · simp only [true_and, ite_true, E_mul, h2, ite_false, map_zero]
          by_cases h3 : (0 : Fin 2) = c ∧ w₁ = u₁
          · rcases h3 with ⟨hc0, hwu⟩; subst hc0; subst hwu
            have ha0 : a ≠ 0 := fun ha => h2 ⟨ha, rfl⟩
            simp [counitW_E, ha0]
          · simp [h3]
      · simp [h1]
    · intro d _ hd
      have h0 : counitW (if d = c ∧ w₁ = u₁ then E d z₁ v₁ else 0) = 0 := by
        split_ifs with h
        · simp [counitW_E, hd]
        · simp
      rw [h0, mul_zero, mul_zero]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have h1 : ∀ (x' : W8) (b z₁ w₁ c u₁ v₁ : Fin 2),
      counitW (x' * E b z₁ w₁ * E c u₁ v₁) =
        TensorProduct.lift
          ((LinearMap.mul ℂ ℂ).compl₁₂
            (counitW ∘ₗ LinearMap.mulLeft ℂ x')
            (counitW ∘ₗ LinearMap.mulRight ℂ (E c u₁ v₁)))
          (comulW (E b z₁ w₁)) := by
    intro x' b z₁ w₁ c u₁ v₁
    have hlin : ∀ (u : W8 ⊗[ℂ] W8),
        TensorProduct.lift
          ((LinearMap.mul ℂ ℂ).compl₁₂
            (counitW ∘ₗ LinearMap.mulLeft ℂ x')
            (counitW ∘ₗ LinearMap.mulRight ℂ (E c u₁ v₁))) u =
        ∑ a : Fin 2, ∑ x₁ : Fin 2, ∑ y₁ : Fin 2, coordW a x₁ y₁ x' *
          TensorProduct.lift
            ((LinearMap.mul ℂ ℂ).compl₁₂
              (counitW ∘ₗ LinearMap.mulLeft ℂ (E a x₁ y₁))
              (counitW ∘ₗ LinearMap.mulRight ℂ (E c u₁ v₁))) u := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul p q =>
        conv_lhs => rw [w8_eq_sum x']
        simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
          LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
          Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul,
          LinearMap.sum_apply, LinearMap.mul_apply', mul_assoc]
      | add u₁ u₂ hu₁ hu₂ => simp only [map_add, hu₁, hu₂, mul_add, Finset.sum_add_distrib]
    rw [hlin (comulW (E b z₁ w₁))]
    conv_lhs => rw [w8_eq_sum x']
    simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul, hbasis]
  have h2 : ∀ (x' z' : W8) (b z₁ w₁ : Fin 2),
      counitW (x' * E b z₁ w₁ * z') =
        TensorProduct.lift
          ((LinearMap.mul ℂ ℂ).compl₁₂
            (counitW ∘ₗ LinearMap.mulLeft ℂ x')
            (counitW ∘ₗ LinearMap.mulRight ℂ z'))
          (comulW (E b z₁ w₁)) := by
    intro x' z' b z₁ w₁
    have hlin : ∀ (u : W8 ⊗[ℂ] W8),
        TensorProduct.lift
          ((LinearMap.mul ℂ ℂ).compl₁₂
            (counitW ∘ₗ LinearMap.mulLeft ℂ x')
            (counitW ∘ₗ LinearMap.mulRight ℂ z')) u =
        ∑ c : Fin 2, ∑ u₁ : Fin 2, ∑ v₁ : Fin 2, coordW c u₁ v₁ z' *
          TensorProduct.lift
            ((LinearMap.mul ℂ ℂ).compl₁₂
              (counitW ∘ₗ LinearMap.mulLeft ℂ x')
              (counitW ∘ₗ LinearMap.mulRight ℂ (E c u₁ v₁))) u := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul p q =>
        conv_lhs => rw [w8_eq_sum z']
        simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
          LinearMap.mulLeft_apply, LinearMap.mulRight_apply, LinearMap.mul_apply',
          Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun u₁ _ =>
          Finset.sum_congr rfl fun v₁ _ => by ring
      | add u₁ u₂ hu₁ hu₂ => simp only [map_add, hu₁, hu₂, mul_add, Finset.sum_add_distrib]
    rw [hlin (comulW (E b z₁ w₁))]
    conv_lhs => rw [w8_eq_sum z']
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul, h1]
  conv_lhs => rw [w8_eq_sum y]
  conv_rhs => rw [w8_eq_sum y]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, map_sum, map_smul,
    smul_eq_mul, h2]

lemma counitW_mul_right (x y z : W8) :
    counitW (x * y * z) =
      TensorProduct.lift
        ((LinearMap.mul ℂ ℂ).compl₁₂
          (counitW ∘ₗ LinearMap.mulLeft ℂ x)
          (counitW ∘ₗ LinearMap.mulRight ℂ z))
        (TensorProduct.comm ℂ W8 W8 (comulW y)) := by
  have hbasis : ∀ (a x₁ y₁ b z₁ w₁ c u₁ v₁ : Fin 2),
      counitW (E a x₁ y₁ * E b z₁ w₁ * E c u₁ v₁) =
        TensorProduct.lift
          ((LinearMap.mul ℂ ℂ).compl₁₂
            (counitW ∘ₗ LinearMap.mulLeft ℂ (E a x₁ y₁))
            (counitW ∘ₗ LinearMap.mulRight ℂ (E c u₁ v₁)))
          (TensorProduct.comm ℂ W8 W8 (comulW (E b z₁ w₁))) := by
    intro a x₁ y₁ b z₁ w₁ c u₁ v₁
    rw [comulW_E]
    simp only [map_sum, map_smul, TensorProduct.comm_tmul, TensorProduct.lift.tmul,
      LinearMap.compl₁₂_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, LinearMap.mul_apply', smul_eq_mul, E_mul]
    rw [Finset.sum_eq_single (0 : Fin 2)]
    · simp only [add_zero, zero_add, omega_zero_mid, mul_one, one_mul]
      by_cases h1 : a = b ∧ y₁ = z₁
      · rcases h1 with ⟨hab, hyz⟩; subst hab; subst hyz
        by_cases h2 : a = c ∧ w₁ = u₁
        · rcases h2 with ⟨hac, hwu⟩; subst hac; subst hwu
          by_cases ha0 : a = 0
          · subst ha0; simp [E_mul, counitW_E]
          · simp [E_mul, counitW_E, ha0]
        · simp only [true_and, ite_true, E_mul, h2, ite_false, map_zero]
          by_cases ha0 : a = 0
          · subst ha0; simp
          · simp [ha0]
      · simp only [h1, ite_false, zero_mul, map_zero]
        by_cases h3 : a = 0 ∧ y₁ = z₁
        · rcases h3 with ⟨ha0, hyz⟩; subst ha0; subst hyz
          have hb0 : b ≠ 0 := fun hb => h1 ⟨hb.symm, rfl⟩
          by_cases h2 : b = c ∧ w₁ = u₁
          · rcases h2 with ⟨hbc, hwu⟩; subst hbc; subst hwu
            simp [counitW_E, hb0]
          · simp [h2]
        · simp [h3]
    · intro d _ hd
      have h0 : counitW (if a = d ∧ y₁ = z₁ then E a x₁ w₁ else 0) = 0 := by
        split_ifs with h
        · rcases h with ⟨ha, _⟩; subst ha; simp [counitW_E, hd]
        · simp
      rw [h0, zero_mul, mul_zero]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have h1 : ∀ (x' : W8) (b z₁ w₁ c u₁ v₁ : Fin 2),
      counitW (x' * E b z₁ w₁ * E c u₁ v₁) =
        TensorProduct.lift
          ((LinearMap.mul ℂ ℂ).compl₁₂
            (counitW ∘ₗ LinearMap.mulLeft ℂ x')
            (counitW ∘ₗ LinearMap.mulRight ℂ (E c u₁ v₁)))
          (TensorProduct.comm ℂ W8 W8 (comulW (E b z₁ w₁))) := by
    intro x' b z₁ w₁ c u₁ v₁
    have hlin : ∀ (u : W8 ⊗[ℂ] W8),
        TensorProduct.lift
          ((LinearMap.mul ℂ ℂ).compl₁₂
            (counitW ∘ₗ LinearMap.mulLeft ℂ x')
            (counitW ∘ₗ LinearMap.mulRight ℂ (E c u₁ v₁))) u =
        ∑ a : Fin 2, ∑ x₁ : Fin 2, ∑ y₁ : Fin 2, coordW a x₁ y₁ x' *
          TensorProduct.lift
            ((LinearMap.mul ℂ ℂ).compl₁₂
              (counitW ∘ₗ LinearMap.mulLeft ℂ (E a x₁ y₁))
              (counitW ∘ₗ LinearMap.mulRight ℂ (E c u₁ v₁))) u := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul p q =>
        conv_lhs => rw [w8_eq_sum x']
        simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
          LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
          Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul,
          LinearMap.sum_apply, LinearMap.mul_apply', mul_assoc]
      | add u₁ u₂ hu₁ hu₂ => simp only [map_add, hu₁, hu₂, mul_add, Finset.sum_add_distrib]
    rw [hlin (TensorProduct.comm ℂ W8 W8 (comulW (E b z₁ w₁)))]
    conv_lhs => rw [w8_eq_sum x']
    simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul, hbasis]
  have h2 : ∀ (x' z' : W8) (b z₁ w₁ : Fin 2),
      counitW (x' * E b z₁ w₁ * z') =
        TensorProduct.lift
          ((LinearMap.mul ℂ ℂ).compl₁₂
            (counitW ∘ₗ LinearMap.mulLeft ℂ x')
            (counitW ∘ₗ LinearMap.mulRight ℂ z'))
          (TensorProduct.comm ℂ W8 W8 (comulW (E b z₁ w₁))) := by
    intro x' z' b z₁ w₁
    have hlin : ∀ (u : W8 ⊗[ℂ] W8),
        TensorProduct.lift
          ((LinearMap.mul ℂ ℂ).compl₁₂
            (counitW ∘ₗ LinearMap.mulLeft ℂ x')
            (counitW ∘ₗ LinearMap.mulRight ℂ z')) u =
        ∑ c : Fin 2, ∑ u₁ : Fin 2, ∑ v₁ : Fin 2, coordW c u₁ v₁ z' *
          TensorProduct.lift
            ((LinearMap.mul ℂ ℂ).compl₁₂
              (counitW ∘ₗ LinearMap.mulLeft ℂ x')
              (counitW ∘ₗ LinearMap.mulRight ℂ (E c u₁ v₁))) u := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul p q =>
        conv_lhs => rw [w8_eq_sum z']
        simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
          LinearMap.mulLeft_apply, LinearMap.mulRight_apply, LinearMap.mul_apply',
          Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun u₁ _ =>
          Finset.sum_congr rfl fun v₁ _ => by ring
      | add u₁ u₂ hu₁ hu₂ => simp only [map_add, hu₁, hu₂, mul_add, Finset.sum_add_distrib]
    rw [hlin (TensorProduct.comm ℂ W8 W8 (comulW (E b z₁ w₁)))]
    conv_lhs => rw [w8_eq_sum z']
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul, h1]
  conv_lhs => rw [w8_eq_sum y]
  conv_rhs => rw [w8_eq_sum y]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, map_sum, map_smul,
    smul_eq_mul, h2]

lemma mul_id_antipode_comul_W8 (x : W8) :
    LinearMap.mul' ℂ W8 (antipodeW.lTensor W8 (comulW x)) = targetCounit ℂ x := by
  have h : LinearMap.mul' ℂ W8 ∘ₗ antipodeW.lTensor W8 ∘ₗ comulW = targetCounit ℂ := by
    apply linearMap_ext_W8; intro c x y
    simp only [LinearMap.comp_apply, comulW_E, map_sum, map_smul,
      LinearMap.lTensor_tmul, antipodeW_E, TensorProduct.tmul_smul, LinearMap.mul'_apply,
      E_mul, smul_smul, targetCounit_W8_E]
    by_cases hc : c = 0
    · subst hc
      simp only [zero_add, true_and, ite_true, Fin.sum_univ_two, omega_zero_left,
        mul_one, one_smul]
      have h1 : omega 1 1 y * omega 1 1 x * (omega 1 1 x * omega 1 1 y) = 1 := by
        calc omega 1 1 y * omega 1 1 x * (omega 1 1 x * omega 1 1 y)
            = (omega 1 1 y * omega 1 1 y) * (omega 1 1 x * omega 1 1 x) := by ring
          _ = 1 * 1 := by rw [omega_sq, omega_sq]
          _ = 1 := by ring
      rw [h1, one_smul]
    · simp only [hc, ite_false]
      apply Finset.sum_eq_zero; intro b _
      have hne : c + b ≠ b := by
        intro heq; apply hc
        calc c = c + b + b := (fin2_add_cancel c b).symm
          _ = b + b := by rw [heq]
          _ = 0 := fin2_add_self b
      simp [hne]
  have hx := LinearMap.congr_fun h x
  simp only [LinearMap.comp_apply] at hx
  exact hx

lemma mul_antipode_id_comul_W8 (x : W8) :
    LinearMap.mul' ℂ W8 (antipodeW.rTensor W8 (comulW x)) = sourceCounit ℂ x := by
  have h : LinearMap.mul' ℂ W8 ∘ₗ antipodeW.rTensor W8 ∘ₗ comulW = sourceCounit ℂ := by
    apply linearMap_ext_W8; intro c x y
    simp only [LinearMap.comp_apply, comulW_E, map_sum, map_smul,
      LinearMap.rTensor_tmul, antipodeW_E, TensorProduct.smul_tmul', LinearMap.mul'_apply,
      smul_mul_assoc, E_mul, smul_smul, sourceCounit_W8_E]
    by_cases hc : c = 0
    · subst hc
      have h1x : (1 : Fin 2) + (1 + x) = x := by rw [← add_assoc, fin2_add_self, zero_add]
      have h1y : (1 : Fin 2) + (1 + y) = y := by rw [← add_assoc, fin2_add_self, zero_add]
      simp only [zero_add, ite_true, Fin.sum_univ_two, omega_zero_left,
        mul_one, one_smul, h1x, h1y, true_and]
      have h1 : omega 1 1 y * omega 1 1 x * (omega 1 1 (1 + x) * omega 1 1 (1 + y)) = 1 := by
        rw [omega_shift 1 x y]
        calc omega 1 1 y * omega 1 1 x * (omega 1 1 x * omega 1 1 y)
            = (omega 1 1 y * omega 1 1 y) * (omega 1 1 x * omega 1 1 x) := by ring
          _ = 1 * 1 := by rw [omega_sq, omega_sq]
          _ = 1 := by ring
      rw [h1, one_smul]
    · simp only [hc, ite_false]
      apply Finset.sum_eq_zero; intro b _
      have hne : c + b ≠ b := by
        intro heq; apply hc
        calc c = c + b + b := (fin2_add_cancel c b).symm
          _ = b + b := by rw [heq]
          _ = 0 := fin2_add_self b
      simp [hne]
  have hx := LinearMap.congr_fun h x
  simp only [LinearMap.comp_apply] at hx
  exact hx

lemma antipode_conv_W8 (x : W8) :
    LinearMap.mul' ℂ W8
      ((LinearMap.mul' ℂ W8 ∘ₗ antipodeW.rTensor W8).rTensor W8
        (antipodeW.lTensor (W8 ⊗[ℂ] W8) (comulW.rTensor W8 (comulW x)))) =
    antipodeW x := by
  have h : LinearMap.mul' ℂ W8 ∘ₗ
      (LinearMap.mul' ℂ W8 ∘ₗ antipodeW.rTensor W8).rTensor W8 ∘ₗ
      antipodeW.lTensor (W8 ⊗[ℂ] W8) ∘ₗ comulW.rTensor W8 ∘ₗ comulW = antipodeW := by
    apply linearMap_ext_W8; intro d x y
    simp only [LinearMap.comp_apply, comulW_E, map_sum, map_smul,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, antipodeW_E,
      TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      LinearMap.mul'_apply, Finset.sum_mul, smul_mul_assoc, smul_smul]
    rw [Finset.sum_eq_single d]
    · rw [Finset.sum_eq_single d]
      · have hdx : d + (d + x) = x := by rw [← add_assoc, fin2_add_self, zero_add]
        have hdy : d + (d + y) = y := by rw [← add_assoc, fin2_add_self, zero_add]
        simp only [fin2_add_self, zero_add, hdx, hdy, E_mul, true_and, ite_true]
        have h1 : omega d d x * omega d d y * (omega 0 d y * omega 0 d x) *
            (omega d d (d + y) * omega d d (d + x) * (omega d d x * omega d d y)) =
            omega d d x * omega d d y := by
          rw [omega_zero_left, omega_zero_left, omega_shift d y x]
          calc omega d d x * omega d d y * (1 * 1) *
                (omega d d y * omega d d x * (omega d d x * omega d d y))
              = (omega d d y * omega d d y) * (omega d d x * omega d d x) *
                (omega d d x * omega d d y) := by ring
            _ = 1 * 1 * (omega d d x * omega d d y) := by rw [omega_sq, omega_sq]
            _ = omega d d x * omega d d y := by ring
        rw [smul_smul, h1]
      · intro b _ hb
        have h1 : d + d + b = b := by rw [fin2_add_self, zero_add]
        have hbx : b + (b + (d + x)) = d + x := by rw [← add_assoc, fin2_add_self, zero_add]
        have hby : b + (b + (d + y)) = d + y := by rw [← add_assoc, fin2_add_self, zero_add]
        rw [h1, hbx, hby, E_mul]
        simp only [true_and, ite_true, E_mul, hb, false_and, ite_false, smul_zero]
      · intro hd; exact absurd (Finset.mem_univ _) hd
    · intro c _ hc
      have hsum0 : (∑ b : Fin 2,
          (omega (d + c + b) b (c + y) * omega (d + c + b) b (c + x) *
            (omega (d + c + b) (d + c + b) (b + (c + x)) *
              omega (d + c + b) (d + c + b) (b + (c + y)))) •
          (E (d + c + b) (d + c + b + (b + (c + y))) (d + c + b + (b + (c + x))) *
            E b (c + x) (c + y) * E c (c + y) (c + x))) = 0 := by
        apply Finset.sum_eq_zero; intro b _
        have hne : d + c + b ≠ b := by
          intro heq; apply hc
          calc c = d + (d + c) := by rw [← add_assoc, fin2_add_self, zero_add]
            _ = d + 0 := by
              have h0 : d + c = 0 := by
                calc d + c = d + c + b + b := (fin2_add_cancel (d + c) b).symm
                  _ = b + b := by rw [heq]
                  _ = 0 := fin2_add_self b
              rw [h0]
            _ = d := add_zero d
        rw [E_mul]
        simp [hne]
      rw [hsum0, smul_zero]
    · intro hd; exact absurd (Finset.mem_univ _) hd
  have hx := LinearMap.congr_fun h x
  simp only [LinearMap.comp_apply] at hx
  exact hx

noncomputable instance instWeakHopfAlgebraW8 : WeakHopfAlgebra ℂ W8 where
  antipode := antipodeW
  comul_mul := comulW_mul
  comul_one_mul_left := comulW_one_mul_left
  comul_one_mul_right := comulW_one_mul_right
  counit_mul_left := counitW_mul_left
  counit_mul_right := counitW_mul_right
  mul_id_antipode_comul := mul_id_antipode_comul_W8
  mul_antipode_id_comul := mul_antipode_id_comul_W8
  antipode_conv := antipode_conv_W8

/-! ### Part 4: Simple representations of `W8`, fusion property, and Grothendieck equivalence -/

/-- `W8` is algebraically strictly weak: `Δ(1) ≠ 1 ⊗ 1`. -/
lemma comulW_one_ne_one_tmul_one :
    Coalgebra.comul (R := ℂ) (1 : W8) ≠ (1 : W8) ⊗ₜ[ℂ] (1 : W8) := by
  intro h
  let φ : W8 ⊗[ℂ] W8 →ₗ[ℂ] ℂ :=
    TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ (coordW 0 0 0) (coordW 0 1 1))
  have hL : φ (Coalgebra.comul (R := ℂ) (1 : W8)) = 0 := by
    change φ (comulW (1 : W8)) = 0
    rw [comulW_one]
    simp only [map_sum, φ, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      coordW_E]
    apply Finset.sum_eq_zero; intro a _
    apply Finset.sum_eq_zero; intro b _
    apply Finset.sum_eq_zero; intro x _
    by_cases hbx : 0 = b ∧ 1 = x
    · rcases hbx with ⟨hb, hx⟩; subst hb; subst hx; simp
    · split_ifs with h1 h2
      · exact absurd ⟨h2.1, h2.2.1⟩ hbx
      · simp
      · simp
      · simp
  have hR : φ ((1 : W8) ⊗ₜ[ℂ] (1 : W8)) = 1 := by
    simp [φ, coordW]
  have h01 : (0 : ℂ) = 1 := by rw [← hL, h, hR]
  exact zero_ne_one h01

/-- The two 2-dimensional simple representations `repW 0` and `repW 1` of `W8`. -/
def repW (a : Fin 2) : FdRep W8 :=
  letI m : Module W8 (Fin 2 → ℂ) :=
    { smul := fun w v => (if a = 0 then w.1 else w.2).mulVec v
      one_smul := fun v => by
        show (if a = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else 1).mulVec v = v
        split_ifs <;> simp
      mul_smul := fun w₁ w₂ v => by
        show (if a = 0 then w₁.1 * w₂.1 else w₁.2 * w₂.2).mulVec v =
          (if a = 0 then w₁.1 else w₁.2).mulVec ((if a = 0 then w₂.1 else w₂.2).mulVec v)
        split_ifs <;> rw [Matrix.mulVec_mulVec]
      smul_zero := fun w => by
        show (if a = 0 then w.1 else w.2).mulVec 0 = 0; simp
      smul_add := fun w v₁ v₂ => by
        show (if a = 0 then w.1 else w.2).mulVec (v₁ + v₂) =
          (if a = 0 then w.1 else w.2).mulVec v₁ + (if a = 0 then w.1 else w.2).mulVec v₂
        simp [Matrix.mulVec_add]
      add_smul := fun w₁ w₂ v => by
        show (if a = 0 then w₁.1 + w₂.1 else w₁.2 + w₂.2).mulVec v =
          (if a = 0 then w₁.1 else w₁.2).mulVec v + (if a = 0 then w₂.1 else w₂.2).mulVec v
        split_ifs <;> simp [Matrix.add_mulVec]
      zero_smul := fun v => by
        show (if a = 0 then (0 : Matrix (Fin 2) (Fin 2) ℂ) else 0).mulVec v = 0
        split_ifs <;> simp }
  { carrier := Fin 2 → ℂ
    addCommGroup := inferInstance
    moduleC := inferInstance
    moduleA := m
    scalarTower :=
      { smul_assoc := fun r w v => by
          show (if a = 0 then r • w.1 else r • w.2).mulVec v =
            r • (if a = 0 then w.1 else w.2).mulVec v
          split_ifs <;> simp [Matrix.smul_mulVec] }
    finite := inferInstance }

/-- Explicit `ℂ`-equiv identifying `(repW a).carrier` with `Fin 2 → ℂ`. -/
def repWEquiv (a : Fin 2) : (repW a).carrier ≃ₗ[ℂ] (Fin 2 → ℂ) := LinearEquiv.refl ℂ (Fin 2 → ℂ)

/-- Standard basis vector `v_x` in `repW a`. -/
def vW (a x : Fin 2) : (repW a).carrier :=
  (repWEquiv a).symm (Pi.single (M := fun _ : Fin 2 => ℂ) x (1 : ℂ))

lemma repWEquiv_vW (a x i : Fin 2) :
    repWEquiv a (vW a x) i = if i = x then 1 else 0 := by
  change Pi.single (M := fun _ : Fin 2 => ℂ) x (1 : ℂ) i = _
  simp [Pi.single_apply]

lemma repW_eq_sum (a : Fin 2) (v : (repW a).carrier) :
    v = repWEquiv a v 0 • vW a 0 + repWEquiv a v 1 • vW a 1 := by
  apply (repWEquiv a).injective
  ext i
  fin_cases i <;> simp [repWEquiv_vW]

lemma E_smul_vW (a c x y z : Fin 2) :
    E c x y • vW a z = if a = c ∧ y = z then vW a x else 0 := by
  apply (repWEquiv a).injective
  ext i
  have hmul : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ),
      M.mulVec (Pi.single (M := fun _ : Fin 2 => ℂ) z (1 : ℂ)) i = M i z := by
    intro M
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [Finset.sum_eq_single z]
    · simp
    · intro k _ hk; simp [hk]
    · intro hz; exact absurd (Finset.mem_univ _) hz
  fin_cases a <;> fin_cases c
  · change (Matrix.single x y (1 : ℂ)).mulVec (Pi.single (M := fun _ : Fin 2 => ℂ) z 1) i = _
    rw [hmul]
    by_cases hyz : y = z
    · subst hyz; simp [Matrix.single_apply, repWEquiv_vW, eq_comm]
    · simp [hyz]
  · change (0 : Matrix (Fin 2) (Fin 2) ℂ).mulVec (Pi.single (M := fun _ : Fin 2 => ℂ) z 1) i = _
    simp
  · change (0 : Matrix (Fin 2) (Fin 2) ℂ).mulVec (Pi.single (M := fun _ : Fin 2 => ℂ) z 1) i = _
    simp
  · change (Matrix.single x y (1 : ℂ)).mulVec (Pi.single (M := fun _ : Fin 2 => ℂ) z 1) i = _
    rw [hmul]
    by_cases hyz : y = z
    · subst hyz; simp [Matrix.single_apply, repWEquiv_vW, eq_comm]
    · simp [hyz]

lemma E_smul_repW (a c x y : Fin 2) (v : (repW a).carrier) :
    E c x y • v = if a = c then repWEquiv a v y • vW a x else 0 := by
  conv_lhs => rw [repW_eq_sum a v]
  rw [smul_add, smul_comm (E c x y), smul_comm (E c x y), E_smul_vW, E_smul_vW]
  fin_cases y <;> by_cases hac : a = c <;> simp [hac]

lemma isSimple_repW (a : Fin 2) : IsSimpleModule W8 (repW a).carrier := by
  let _ : Module W8 (repW a).carrier := (repW a).moduleA
  have hbot_ne_top : (⊥ : Submodule W8 (repW a).carrier) ≠ ⊤ := by
    intro h
    have hmem : vW a 0 ∈ (⊥ : Submodule W8 (repW a).carrier) := h.symm ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at hmem
    have h10 := congrArg (fun u => repWEquiv a u 0) hmem
    simp [repWEquiv_vW] at h10
  have hnt : Nontrivial (Submodule W8 (repW a).carrier) := ⟨⟨⊥, ⊤, hbot_ne_top⟩⟩
  refine { eq_bot_or_eq_top := fun S => ?_ }
  by_cases hS : S = ⊥
  · exact Or.inl hS
  · right
    rw [eq_top_iff]
    have hne : ∃ v ∈ S, v ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hS
      rw [eq_bot_iff]
      intro v hv
      exact hall v hv
    rcases hne with ⟨v, hv, hv0⟩
    have hex : ∃ y : Fin 2, repWEquiv a v y ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hv0
      rw [repW_eq_sum a v, hall 0, hall 1, zero_smul, zero_smul, add_zero]
    rcases hex with ⟨y, hy⟩
    have hvW_mem : ∀ x : Fin 2, vW a x ∈ S := by
      intro x
      have h1 : E a x y • v ∈ S := S.smul_mem (E a x y) hv
      rw [E_smul_repW, if_pos rfl] at h1
      have h2 : ((repWEquiv a v y)⁻¹ • (1 : W8)) • (repWEquiv a v y • vW a x) ∈ S :=
        S.smul_mem ((repWEquiv a v y)⁻¹ • (1 : W8)) h1
      rw [smul_assoc, one_smul, smul_smul, inv_mul_cancel₀ hy, one_smul] at h2
      exact h2
    intro u _
    rw [repW_eq_sum a u]
    refine S.add_mem ?_ ?_
    · have h0 : (repWEquiv a u 0 • (1 : W8)) • vW a 0 ∈ S := S.smul_mem _ (hvW_mem 0)
      simpa [smul_assoc] using h0
    · have h1 : (repWEquiv a u 1 • (1 : W8)) • vW a 1 ∈ S := S.smul_mem _ (hvW_mem 1)
      simpa [smul_assoc] using h1

lemma unitObj_W8_ext {z₁ z₂ : (tensorUnitObj W8).carrier} (h : z₁.1 = z₂.1) : z₁ = z₂ :=
  Subtype.ext h

lemma unitObj_W8_add_val (z₁ z₂ : (tensorUnitObj W8).carrier) : (z₁ + z₂).1 = z₁.1 + z₂.1 := rfl
lemma unitObj_W8_smul_val (r : ℂ) (z : (tensorUnitObj W8).carrier) : (r • z).1 = r • z.1 := rfl
lemma unitObj_W8_zero_val : (0 : (tensorUnitObj W8).carrier).1 = 0 := rfl

lemma tensorObj_ext {U V : FdRep W8} {p q : (tensorObj U V).carrier}
    (h : tensorSubtype U V p = tensorSubtype U V q) : p = q :=
  Subtype.ext h

lemma tensorSubtype_proj (U V : FdRep W8) (t : U.carrier ⊗[ℂ] V.carrier) :
    tensorSubtype U V (projTensor U V t) = actDelta U V 1 t := rfl

lemma tensorSubtype_smul_W8 (U V : FdRep W8) (w : W8) (p : (tensorObj U V).carrier) :
    tensorSubtype U V (w • p) = actDelta U V w (tensorSubtype U V p) := rfl

lemma tensorSubtype_zero (U V : FdRep W8) :
    tensorSubtype U V 0 = 0 := rfl

lemma tensorSubtype_smul_C (U V : FdRep W8) (r : ℂ) (p : (tensorObj U V).carrier) :
    tensorSubtype U V (r • p) = r • tensorSubtype U V p := rfl

/-- The two basis elements of `W8_t = (targetCounit ℂ).range`. -/
def eW (x : Fin 2) : W8 := E 0 x x + E 1 (1 + x) (1 + x)

lemma eW_mem_range (x : Fin 2) : eW x ∈ (targetCounit ℂ).range :=
  LinearMap.mem_range.mpr ⟨E 0 x x, by rw [targetCounit_W8_E]; simp [eW]⟩

def eWSub (x : Fin 2) : (tensorUnitObj W8).carrier := ⟨eW x, eW_mem_range x⟩

lemma targetCounit_W8_eq (w : W8) :
    targetCounit ℂ w =
      (coordW 0 0 0 w + coordW 0 0 1 w) • eW 0 + (coordW 0 1 0 w + coordW 0 1 1 w) • eW 1 := by
  have hL : targetCounit ℂ w =
      ∑ a : Fin 2, ∑ x : Fin 2, ∑ y : Fin 2, coordW a x y w • targetCounit ℂ (E a x y) := by
    conv_lhs => rw [w8_eq_sum w]
    simp only [map_sum, map_smul]
  rw [hL]
  simp_rw [targetCounit_W8_E]
  simp only [Fin.sum_univ_two, ite_true, Fin.reduceEq, ite_false, smul_zero, add_zero, add_smul]
  rfl

lemma eW_coord (x : Fin 2) :
    coordW 0 0 0 (eW x) = (if x = 0 then 1 else 0) ∧
    coordW 0 1 1 (eW x) = (if x = 1 then 1 else 0) := by
  fin_cases x <;> simp [eW, coordW_E]

lemma unitObj_W8_eq_sum (z : (tensorUnitObj W8).carrier) :
    z = coordW 0 0 0 z.1 • eWSub 0 + coordW 0 1 1 z.1 • eWSub 1 := by
  rcases LinearMap.mem_range.mp z.2 with ⟨w, hw⟩
  apply unitObj_W8_ext
  change z.1 = coordW 0 0 0 z.1 • eW 0 + coordW 0 1 1 z.1 • eW 1
  rw [← hw, targetCounit_W8_eq w]
  simp only [map_add, map_smul, (eW_coord 0).1, (eW_coord 0).2, (eW_coord 1).1, (eW_coord 1).2,
    ite_true, Fin.reduceEq, ite_false, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]

lemma eWSub_val (x : Fin 2) : (eWSub x).1 = eW x := rfl

lemma E_smul_eWSub (c x y z : Fin 2) :
    E c x y • eWSub z = if c = 0 ∧ y = z then eWSub x else 0 := by
  apply unitObj_W8_ext
  change targetCounit ℂ (E c x y * (E 0 z z + E 1 (1 + z) (1 + z))) = _
  rw [mul_add, map_add, E_mul, E_mul]
  fin_cases c
  · by_cases hyz : y = z
    · subst hyz; simp [targetCounit_W8_E, eWSub, eW]
    · simp [hyz, unitObj_W8_zero_val]
  · by_cases h : y = 1 + z
    · subst h; simp [targetCounit_W8_E, unitObj_W8_zero_val]
    · simp [h, unitObj_W8_zero_val]

lemma fdRep_comp_apply {A : Type} [Ring A] [Algebra ℂ A] {X Y Z : FdRep A}
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.carrier) :
    FdRep.toLinearMap (f ≫ g) x = FdRep.toLinearMap g (FdRep.toLinearMap f x) := rfl

lemma fdRep_id_apply {A : Type} [Ring A] [Algebra ℂ A] (X : FdRep A) (x : X.carrier) :
    FdRep.toLinearMap (𝟙 X) x = x := rfl

lemma repW_unit_hom_smul_aux (w : W8) (z : (tensorUnitObj W8).carrier) :
    coordW 0 0 0 (targetCounit ℂ (w * z.1)) • vW 0 0 +
      coordW 0 1 1 (targetCounit ℂ (w * z.1)) • vW 0 1 =
      w • (coordW 0 0 0 z.1 • vW 0 0 + coordW 0 1 1 z.1 • vW 0 1) := by
  have hz : z.1 = coordW 0 0 0 z.1 • eW 0 + coordW 0 1 1 z.1 • eW 1 := by
    have h := congrArg Subtype.val (unitObj_W8_eq_sum z)
    simpa only [unitObj_W8_add_val, unitObj_W8_smul_val, eWSub_val] using h
  have hz00 : z.1.1 0 0 = coordW 0 0 0 z.1 := rfl
  have hz11 : z.1.1 1 1 = coordW 0 1 1 z.1 := rfl
  have hz01 : z.1.1 0 1 = 0 := by
    change coordW 0 0 1 z.1 = 0
    rw [hz]; simp [eW, coordW_E]
  have hz10 : z.1.1 1 0 = 0 := by
    change coordW 0 1 0 z.1 = 0
    rw [hz]; simp [eW, coordW_E]
  have ht0 : coordW 0 0 0 (targetCounit ℂ (w * z.1)) =
      w.1 0 0 * coordW 0 0 0 z.1 + w.1 0 1 * coordW 0 1 1 z.1 := by
    rw [targetCounit_W8_eq (w * z.1)]
    simp only [map_add, map_smul, (eW_coord 0).1, (eW_coord 1).1,
      ite_true, Fin.reduceEq, ite_false, smul_eq_mul, mul_one, mul_zero, add_zero]
    change (w.1 * z.1.1) 0 0 + (w.1 * z.1.1) 0 1 = _
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hz00, hz01, hz10, hz11, mul_zero, add_zero, zero_add]
  have ht1 : coordW 0 1 1 (targetCounit ℂ (w * z.1)) =
      w.1 1 0 * coordW 0 0 0 z.1 + w.1 1 1 * coordW 0 1 1 z.1 := by
    rw [targetCounit_W8_eq (w * z.1)]
    simp only [map_add, map_smul, (eW_coord 0).2, (eW_coord 1).2,
      ite_true, Fin.reduceEq, ite_false, smul_eq_mul, mul_one, mul_zero, zero_add]
    change (w.1 * z.1.1) 1 0 + (w.1 * z.1.1) 1 1 = _
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hz00, hz01, hz10, hz11, mul_zero, add_zero, zero_add]
  rw [ht0, ht1]
  apply (repWEquiv 0).injective
  ext i
  change repWEquiv 0 _ i =
    Matrix.mulVec w.1 (repWEquiv 0 (coordW 0 0 0 z.1 • vW 0 0 + coordW 0 1 1 z.1 • vW 0 1)) i
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, repWEquiv_vW, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, ite_true, Fin.reduceEq, ite_false, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  fin_cases i <;> simp

noncomputable def repW_unit_hom : tensorUnitObj W8 ⟶ repW 0 where
  toFun z := coordW 0 0 0 z.1 • vW 0 0 + coordW 0 1 1 z.1 • vW 0 1
  map_add' z₁ z₂ := by
    rw [unitObj_W8_add_val, map_add, map_add, add_smul, add_smul]
    abel
  map_smul' w z := by
    have hsm : (w • z).1 = targetCounit ℂ (w * z.1) := rfl
    simp only [RingHom.id_apply, hsm]
    exact repW_unit_hom_smul_aux w z

noncomputable def repW_unit_inv : repW 0 ⟶ tensorUnitObj W8 where
  toFun v := repWEquiv 0 v 0 • eWSub 0 + repWEquiv 0 v 1 • eWSub 1
  map_add' v₁ v₂ := by
    simp only [map_add, Pi.add_apply, add_smul]; abel
  map_smul' w v := by
    let L₁ : W8 →ₗ[ℂ] (tensorUnitObj W8).carrier :=
      { toFun := fun w' => repWEquiv 0 (w' • v) 0 • eWSub 0 + repWEquiv 0 (w' • v) 1 • eWSub 1
        map_add' := fun w₁ w₂ => by
          simp only [add_smul, map_add, Pi.add_apply]; abel
        map_smul' := fun r w' => by
          simp only [smul_assoc, map_smul, Pi.smul_apply, smul_eq_mul, smul_add,
            smul_smul, RingHom.id_apply] }
    let L₂ : W8 →ₗ[ℂ] (tensorUnitObj W8).carrier :=
      { toFun := fun w' => w' • (repWEquiv 0 v 0 • eWSub 0 + repWEquiv 0 v 1 • eWSub 1)
        map_add' := fun w₁ w₂ => add_smul w₁ w₂ _
        map_smul' := fun r w' => by simp only [smul_assoc, RingHom.id_apply] }
    have hEq : L₁ = L₂ := by
      apply linearMap_ext_W8; intro c x y
      change repWEquiv 0 (E c x y • v) 0 • eWSub 0 + repWEquiv 0 (E c x y • v) 1 • eWSub 1 =
        E c x y • (repWEquiv 0 v 0 • eWSub 0 + repWEquiv 0 v 1 • eWSub 1)
      rw [E_smul_repW, smul_add, smul_comm (E c x y), smul_comm (E c x y),
        E_smul_eWSub, E_smul_eWSub]
      have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp
      have hx : x = 0 ∨ x = 1 := by fin_cases x <;> simp
      have hy : y = 0 ∨ y = 1 := by fin_cases y <;> simp
      rcases hc with rfl | rfl <;> rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp [repWEquiv_vW]
    exact LinearMap.congr_fun hEq w

/-- The monoidal unit representation `W8_t` is isomorphic to `repW 0`. -/
noncomputable def repW_unit_iso : tensorUnitObj W8 ≅ repW 0 where
  hom := repW_unit_hom
  inv := repW_unit_inv
  hom_inv_id := by
    apply LinearMap.ext; intro z
    change repWEquiv 0 (coordW 0 0 0 z.1 • vW 0 0 + coordW 0 1 1 z.1 • vW 0 1) 0 • eWSub 0 +
      repWEquiv 0 (coordW 0 0 0 z.1 • vW 0 0 + coordW 0 1 1 z.1 • vW 0 1) 1 • eWSub 1 = z
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, repWEquiv_vW, ite_true,
      Fin.reduceEq, ite_false, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
    exact (unitObj_W8_eq_sum z).symm
  inv_hom_id := by
    apply LinearMap.ext; intro v
    change coordW 0 0 0 (repWEquiv 0 v 0 • eWSub 0 + repWEquiv 0 v 1 • eWSub 1).1 • vW 0 0 +
      coordW 0 1 1 (repWEquiv 0 v 0 • eWSub 0 + repWEquiv 0 v 1 • eWSub 1).1 • vW 0 1 = v
    simp only [unitObj_W8_add_val, unitObj_W8_smul_val, eWSub_val, map_add, map_smul,
      (eW_coord 0).1, (eW_coord 0).2, (eW_coord 1).1, (eW_coord 1).2,
      ite_true, Fin.reduceEq, ite_false, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
    exact (repW_eq_sum 0 v).symm

lemma isFusion_W8 : IsFusionWeakHopf W8 := by
  let _ : Module W8 (tensorUnitObj W8).carrier := (tensorUnitObj W8).moduleA
  let _ : Module W8 (repW 0).carrier := (repW 0).moduleA
  let e : (tensorUnitObj W8).carrier ≃ₗ[W8] (repW 0).carrier :=
    { toFun := FdRep.toLinearMap repW_unit_iso.hom
      map_add' := map_add _
      map_smul' := map_smul _
      invFun := FdRep.toLinearMap repW_unit_iso.inv
      left_inv := fun z => LinearMap.congr_fun repW_unit_iso.hom_inv_id z
      right_inv := fun v => LinearMap.congr_fun repW_unit_iso.inv_hom_id v }
  exact (e.isSimpleModule_iff).mpr (isSimple_repW 0)

lemma repW_not_iso : ¬ Nonempty (repW 0 ≅ repW 1) := by
  rintro ⟨e⟩
  have h := map_smul (FdRep.toLinearMap e.hom) (E 0 0 0) (vW 0 0)
  rw [E_smul_vW, if_pos ⟨rfl, rfl⟩, E_smul_repW, if_neg (by decide)] at h
  have hinv := LinearMap.congr_fun e.hom_inv_id (vW 0 0)
  change FdRep.toLinearMap e.inv (FdRep.toLinearMap e.hom (vW 0 0)) = vW 0 0 at hinv
  rw [h, map_zero] at hinv
  have h01 := congrArg (fun u => repWEquiv 0 u 0) hinv
  simp [repWEquiv_vW] at h01

/-- Every simple `W8`-module is isomorphic to either `repW 0` or `repW 1`. -/
lemma simple_repW_dichotomy (V : FdRep W8) (hV : IsSimpleModule W8 V.carrier) :
    Nonempty (V ≅ repW 0) ∨ Nonempty (V ≅ repW 1) := by
  let _ : Module W8 V.carrier := V.moduleA
  have hne : Nontrivial V.carrier := hV.nontrivial
  rcases exists_ne (0 : V.carrier) with ⟨v, hv⟩
  have hsum : E 0 0 0 • v + E 0 1 1 • v + (E 1 0 0 • v + E 1 1 1 • v) = v := by
    rw [← add_smul, ← add_smul, ← add_smul]
    have h1 : E 0 0 0 + E 0 1 1 + (E 1 0 0 + E 1 1 1) = (1 : W8) := by
      rw [w8_one_eq_sum]; simp [Fin.sum_univ_two]
    rw [h1, one_smul]
  have hex : ∃ (a x : Fin 2), E a x x • v ≠ 0 := by
    by_contra hall
    push Not at hall
    rw [hall 0 0, hall 0 1, hall 1 0, hall 1 1] at hsum
    simp only [add_zero] at hsum
    exact hv hsum.symm
  rcases hex with ⟨a, x, hax⟩
  have hex0 : ∃ v0 : V.carrier, v0 ≠ 0 ∧ E a 0 0 • v0 = v0 := by
    refine ⟨E a 0 x • v, ?_, ?_⟩
    · intro h0
      apply hax
      have hmul : E a x 0 * E a 0 x = E a x x := by rw [E_mul]; simp
      calc E a x x • v = (E a x 0 * E a 0 x) • v := by rw [hmul]
        _ = E a x 0 • (E a 0 x • v) := mul_smul _ _ _
        _ = E a x 0 • 0 := by rw [h0]
        _ = 0 := smul_zero _
    · rw [← mul_smul, E_mul]; simp
  rcases hex0 with ⟨v0, hv0_ne, hv0_fix⟩
  let f : (repW a).carrier →ₗ[W8] V.carrier :=
    { toFun := fun u => repWEquiv a u 0 • v0 + repWEquiv a u 1 • (E a 1 0 • v0)
      map_add' := fun u₁ u₂ => by simp only [map_add, Pi.add_apply, add_smul]; abel
      map_smul' := fun w u => by
        let L₁ : W8 →ₗ[ℂ] V.carrier :=
          { toFun := fun w' =>
              repWEquiv a (w' • u) 0 • v0 + repWEquiv a (w' • u) 1 • (E a 1 0 • v0)
            map_add' := fun w₁ w₂ => by simp only [add_smul, map_add, Pi.add_apply]; abel
            map_smul' := fun r w' => by
              simp only [smul_assoc, map_smul, Pi.smul_apply, smul_eq_mul, smul_add,
                smul_smul, RingHom.id_apply] }
        let L₂ : W8 →ₗ[ℂ] V.carrier :=
          { toFun := fun w' => w' • (repWEquiv a u 0 • v0 + repWEquiv a u 1 • (E a 1 0 • v0))
            map_add' := fun w₁ w₂ => add_smul w₁ w₂ _
            map_smul' := fun r w' => by simp only [smul_assoc, RingHom.id_apply] }
        have hEq : L₁ = L₂ := by
          apply linearMap_ext_W8; intro c x y
          change repWEquiv a (E c x y • u) 0 • v0 + repWEquiv a (E c x y • u) 1 • (E a 1 0 • v0) =
            E c x y • (repWEquiv a u 0 • v0 + repWEquiv a u 1 • (E a 1 0 • v0))
          rw [E_smul_repW, smul_add, smul_comm (E c x y), smul_comm (E c x y)]
          have hact0 : E c x y • v0 = if c = a ∧ y = 0 then E a x 0 • v0 else 0 := by
            conv_lhs => rw [← hv0_fix]
            rw [← mul_smul, E_mul]
            split_ifs with h
            · rcases h with ⟨hca, hy0⟩; subst hca; subst hy0; rfl
            · exact zero_smul W8 v0
          have hact1 : E c x y • (E a 1 0 • v0) = if c = a ∧ y = 1 then E a x 0 • v0 else 0 := by
            rw [← mul_smul, E_mul]
            split_ifs with h
            · rcases h with ⟨hca, hy1⟩; subst hca; subst hy1; rfl
            · exact zero_smul W8 v0
          rw [hact0, hact1]
          by_cases hca : a = c
          · subst hca
            fin_cases x <;> fin_cases y <;> simp [repWEquiv_vW, hv0_fix]
          · have hne : c ≠ a := Ne.symm hca
            simp [hca, hne]
        exact LinearMap.congr_fun hEq w }
  have hf_ne : f ≠ 0 := by
    intro hf0
    have h1 := LinearMap.congr_fun hf0 (vW a 0)
    have h2 : v0 = 0 := by
      change repWEquiv a (vW a 0) 0 • v0 + repWEquiv a (vW a 0) 1 • (E a 1 0 • v0) = 0 at h1
      simpa [repWEquiv_vW] using h1
    exact hv0_ne h2
  have hker : LinearMap.ker f = ⊥ := by
    rcases (isSimple_repW a).eq_bot_or_eq_top (LinearMap.ker f) with hk | hk
    · exact hk
    · exfalso; apply hf_ne; ext u
      have : u ∈ LinearMap.ker f := hk.symm ▸ Submodule.mem_top
      exact this
  have hran : LinearMap.range f = ⊤ := by
    rcases hV.eq_bot_or_eq_top (LinearMap.range f) with hr | hr
    · exfalso; apply hf_ne; ext u
      have : f u ∈ (⊥ : Submodule W8 V.carrier) := hr ▸ LinearMap.mem_range_self f u
      exact this
    · exact hr
  let e := LinearEquiv.ofBijective f
    ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hran⟩
  have hiso : Nonempty (V ≅ repW a) := by
    refine ⟨{ hom := e.symm.toLinearMap, inv := e.toLinearMap, hom_inv_id := ?_, inv_hom_id := ?_ }⟩
    · apply LinearMap.ext; intro u; exact e.apply_symm_apply u
    · apply LinearMap.ext; intro u; exact e.symm_apply_apply u
  fin_cases a
  · exact Or.inl hiso
  · exact Or.inr hiso

lemma actDelta_W8_one_vW (a b r s : Fin 2) :
    actDelta (repW a) (repW b) (1 : W8) (vW a r ⊗ₜ[ℂ] vW b s) =
      if r = b + s then vW a r ⊗ₜ[ℂ] vW b s else 0 := by
  change actPair (repW a) (repW b) (comulW (1 : W8)) (vW a r ⊗ₜ[ℂ] vW b s) = _
  rw [comulW_one]
  simp only [map_sum, LinearMap.sum_apply, actPair, lsmulRep, TensorProduct.lift.tmul,
    LinearMap.mk₂_apply, TensorProduct.map_tmul]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [E_smul_vW]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single s]
      · by_cases h : b + s = r
        · subst h; simp
        · have h' : r ≠ b + s := Ne.symm h
          simp [h, h']
      · intro x _ hx; simp [hx]
      · intro hs; exact absurd (Finset.mem_univ _) hs
    · intro d _ hd
      apply Finset.sum_eq_zero; intro x _
      simp [Ne.symm hd]
    · intro hb; exact absurd (Finset.mem_univ _) hb
  · intro c _ hc
    apply Finset.sum_eq_zero; intro d _
    apply Finset.sum_eq_zero; intro x _
    simp [Ne.symm hc]
  · intro ha; exact absurd (Finset.mem_univ _) ha

lemma actDelta_W8_E_vW (a b c x y r s : Fin 2) :
    actDelta (repW a) (repW b) (E c x y) (vW a r ⊗ₜ[ℂ] vW b s) =
      if c = a + b ∧ r = b + y ∧ s = y then
        (omega a b y * omega a b x) • (vW a (b + x) ⊗ₜ[ℂ] vW b x)
      else 0 := by
  change actPair (repW a) (repW b) (comulW (E c x y)) (vW a r ⊗ₜ[ℂ] vW b s) = _
  rw [comulW_E]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    actPair, lsmulRep, TensorProduct.lift.tmul, LinearMap.mk₂_apply, TensorProduct.map_tmul]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [E_smul_vW]
  rw [Finset.sum_eq_single b]
  · by_cases hc : c = a + b
    · subst hc
      rw [fin2_add_cancel a b]
      by_cases hrs : r = b + y ∧ s = y
      · rcases hrs with ⟨hr, hs⟩; subst hr; subst hs; simp
      · have hne : ¬ (b + y = r ∧ y = s) := fun ⟨h1, h2⟩ => hrs ⟨h1.symm, h2.symm⟩
        by_cases h1 : b + y = r
        · have h2 : y ≠ s := fun h2 => hne ⟨h1, h2⟩
          simp [h1, h2, Ne.symm h2]
        · simp [h1, Ne.symm h1]
    · have hne : a ≠ c + b := by
        intro heq; apply hc
        calc c = c + b + b := (fin2_add_cancel c b).symm
          _ = a + b := by rw [← heq]
      simp [hc, hne]
  · intro d _ hd; simp [Ne.symm hd]
  · intro hb; exact absurd (Finset.mem_univ _) hb

noncomputable def evalW (a b : Fin 2) :
    (repW a).carrier ⊗[ℂ] (repW b).carrier →ₗ[ℂ] (repW (a + b)).carrier :=
  TensorProduct.lift
    (LinearMap.mk₂ ℂ
      (fun u v =>
        (omega a b 0 * repWEquiv a u (b + 0) * repWEquiv b v 0) • vW (a + b) 0 +
        (omega a b 1 * repWEquiv a u (b + 1) * repWEquiv b v 1) • vW (a + b) 1)
      (fun u₁ u₂ v => by simp only [map_add, Pi.add_apply, mul_add, add_mul, add_smul]; abel)
      (fun r u v => by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, smul_add, smul_smul]
        congr 1 <;> congr 1 <;> ring)
      (fun u v₁ v₂ => by simp only [map_add, Pi.add_apply, mul_add, add_smul]; abel)
      (fun r u v => by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, smul_add, smul_smul]
        congr 1 <;> congr 1 <;> ring))

lemma evalW_vW (a b r s : Fin 2) :
    evalW a b (vW a r ⊗ₜ[ℂ] vW b s) = if r = b + s then omega a b s • vW (a + b) s else 0 := by
  change (omega a b 0 * repWEquiv a (vW a r) (b + 0) * repWEquiv b (vW b s) 0) • vW (a + b) 0 +
    (omega a b 1 * repWEquiv a (vW a r) (b + 1) * repWEquiv b (vW b s) 1) • vW (a + b) 1 = _
  fin_cases s <;> by_cases hr : r = b + 0 <;> by_cases hr1 : r = b + 1 <;>
    simp_all [repWEquiv_vW, eq_comm]

lemma evalW_smul (a b : Fin 2) (w : W8) (t : (repW a).carrier ⊗[ℂ] (repW b).carrier) :
    evalW a b (actDelta (repW a) (repW b) w t) = w • evalW a b t := by
  let L₁ : W8 →ₗ[ℂ] (repW (a + b)).carrier :=
    evalW a b ∘ₗ (LinearMap.applyₗ t ∘ₗ actDelta (repW a) (repW b))
  let L₂ : W8 →ₗ[ℂ] (repW (a + b)).carrier :=
    { toFun := fun w' => w' • evalW a b t
      map_add' := fun w₁ w₂ => add_smul w₁ w₂ _
      map_smul' := fun r w' => by simp only [smul_assoc, RingHom.id_apply] }
  have hEq : L₁ = L₂ := by
    apply linearMap_ext_W8; intro c x y
    change evalW a b (actDelta (repW a) (repW b) (E c x y) t) = E c x y • evalW a b t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      rw [repW_eq_sum a u, repW_eq_sum b v]
      have hsmL : ∀ (r : ℂ) (u' : (repW a).carrier) (v' : (repW b).carrier),
          (r • u') ⊗ₜ[ℂ] v' = r • (u' ⊗ₜ[ℂ] v') := fun r u' v' => (TensorProduct.smul_tmul' r u' v').symm
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, hsmL,
        TensorProduct.tmul_smul, map_add, map_smul, smul_add]
      have hpt : ∀ r s : Fin 2,
          evalW a b (actDelta (repW a) (repW b) (E c x y) (vW a r ⊗ₜ[ℂ] vW b s)) =
            E c x y • evalW a b (vW a r ⊗ₜ[ℂ] vW b s) := by
        intro r s
        rw [actDelta_W8_E_vW, evalW_vW]
        by_cases h : c = a + b ∧ r = b + y ∧ s = y
        · rcases h with ⟨hc, hr, hs⟩; subst hc; subst hr; subst hs
          rw [if_pos ⟨rfl, rfl, rfl⟩, if_pos rfl, map_smul, evalW_vW, if_pos rfl,
            smul_comm (E (a + b) x s), E_smul_vW, if_pos ⟨rfl, rfl⟩, smul_smul]
          congr 1
          calc omega a b s * omega a b x * omega a b x
              = omega a b s * (omega a b x * omega a b x) := by ring
            _ = omega a b s * 1 := by rw [omega_sq]
            _ = omega a b s := mul_one _
        · rw [if_neg h, map_zero]
          by_cases hr : r = b + s
          · subst hr
            rw [if_pos rfl, smul_comm (E c x y), E_smul_vW]
            have hne : ¬ (a + b = c ∧ y = s) := fun ⟨hc, hy⟩ => h ⟨hc.symm, by rw [hy], hy.symm⟩
            simp [hne]
          · simp [hr]
      simp only [smul_comm (E c x y), hpt]
    | add t₁ t₂ h₁ h₂ => simp only [map_add, smul_add, h₁, h₂]
  exact LinearMap.congr_fun hEq w

noncomputable def liftInvW (a b : Fin 2) :
    (repW (a + b)).carrier →ₗ[ℂ] (repW a).carrier ⊗[ℂ] (repW b).carrier where
  toFun u :=
    (omega a b 0 * repWEquiv (a + b) u 0) • (vW a (b + 0) ⊗ₜ[ℂ] vW b 0) +
    (omega a b 1 * repWEquiv (a + b) u 1) • (vW a (b + 1) ⊗ₜ[ℂ] vW b 1)
  map_add' u₁ u₂ := by simp only [map_add, Pi.add_apply, mul_add, add_smul]; abel
  map_smul' r u := by
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, smul_add, smul_smul, RingHom.id_apply]
    congr 1 <;> congr 1 <;> ring

lemma liftInvW_fix (a b : Fin 2) (u : (repW (a + b)).carrier) :
    actDelta (repW a) (repW b) (1 : W8) (liftInvW a b u) = liftInvW a b u := by
  simp only [liftInvW, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, actDelta_W8_one_vW,
    ite_true]

lemma liftInvW_smul (a b : Fin 2) (w : W8) (u : (repW (a + b)).carrier) :
    projTensor (repW a) (repW b) (liftInvW a b (w • u)) =
      w • projTensor (repW a) (repW b) (liftInvW a b u) := by
  let L₁ : W8 →ₗ[ℂ] (tensorObj (repW a) (repW b)).carrier :=
    { toFun := fun w' => projTensor (repW a) (repW b) (liftInvW a b (w' • u))
      map_add' := fun w₁ w₂ => by simp only [add_smul, map_add]
      map_smul' := fun r w' => by simp only [smul_assoc, map_smul, RingHom.id_apply] }
  let L₂ : W8 →ₗ[ℂ] (tensorObj (repW a) (repW b)).carrier :=
    { toFun := fun w' => w' • projTensor (repW a) (repW b) (liftInvW a b u)
      map_add' := fun w₁ w₂ => add_smul w₁ w₂ _
      map_smul' := fun r w' => by simp only [smul_assoc, RingHom.id_apply] }
  have hEq : L₁ = L₂ := by
    apply linearMap_ext_W8; intro c x y
    dsimp only [L₁, L₂, LinearMap.coe_mk, AddHom.coe_mk]
    apply tensorObj_ext
    rw [tensorSubtype_proj, tensorSubtype_smul_W8, tensorSubtype_proj, liftInvW_fix, liftInvW_fix]
    change (omega a b 0 * repWEquiv (a + b) (E c x y • u) 0) • (vW a (b + 0) ⊗ₜ[ℂ] vW b 0) +
      (omega a b 1 * repWEquiv (a + b) (E c x y • u) 1) • (vW a (b + 1) ⊗ₜ[ℂ] vW b 1) =
      actDelta (repW a) (repW b) (E c x y)
        ((omega a b 0 * repWEquiv (a + b) u 0) • (vW a (b + 0) ⊗ₜ[ℂ] vW b 0) +
        (omega a b 1 * repWEquiv (a + b) u 1) • (vW a (b + 1) ⊗ₜ[ℂ] vW b 1))
    rw [E_smul_repW, map_add, map_smul, map_smul, actDelta_W8_E_vW, actDelta_W8_E_vW]
    by_cases hc : a + b = c
    · subst hc
      have hx : x = 0 ∨ x = 1 := by fin_cases x <;> simp
      have hy : y = 0 ∨ y = 1 := by fin_cases y <;> simp
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · simp only [ite_true, true_and, Fin.reduceEq, and_false, ite_false,
          smul_zero, add_zero, map_smul, Pi.smul_apply, repWEquiv_vW, smul_eq_mul,
          mul_one, mul_zero, zero_smul, smul_smul]
        congr 1
        calc omega a b 0 * repWEquiv (a + b) u 0
            = (omega a b 0 * omega a b 0) * (omega a b 0 * repWEquiv (a + b) u 0) := by
                rw [omega_sq, one_mul]
          _ = omega a b 0 * repWEquiv (a + b) u 0 * (omega a b 0 * omega a b 0) := by ring
      · simp only [ite_true, true_and, Fin.reduceEq, and_false, ite_false,
          smul_zero, zero_add, map_smul, Pi.smul_apply, repWEquiv_vW, smul_eq_mul,
          mul_one, mul_zero, zero_smul, smul_smul, add_zero]
        congr 1
        calc omega a b 0 * repWEquiv (a + b) u 1
            = (omega a b 1 * omega a b 1) * (omega a b 0 * repWEquiv (a + b) u 1) := by
                rw [omega_sq, one_mul]
          _ = omega a b 1 * repWEquiv (a + b) u 1 * (omega a b 1 * omega a b 0) := by ring
      · simp only [ite_true, true_and, Fin.reduceEq, and_false, ite_false,
          smul_zero, add_zero, map_smul, Pi.smul_apply, repWEquiv_vW, smul_eq_mul,
          mul_one, mul_zero, zero_smul, smul_smul, zero_add]
        congr 1
        calc omega a b 1 * repWEquiv (a + b) u 0
            = (omega a b 0 * omega a b 0) * (omega a b 1 * repWEquiv (a + b) u 0) := by
                rw [omega_sq, one_mul]
          _ = omega a b 0 * repWEquiv (a + b) u 0 * (omega a b 0 * omega a b 1) := by ring
      · simp only [ite_true, true_and, Fin.reduceEq, and_false, ite_false,
          smul_zero, zero_add, map_smul, Pi.smul_apply, repWEquiv_vW, smul_eq_mul,
          mul_one, mul_zero, zero_smul, smul_smul]
        congr 1
        calc omega a b 1 * repWEquiv (a + b) u 1
            = (omega a b 1 * omega a b 1) * (omega a b 1 * repWEquiv (a + b) u 1) := by
                rw [omega_sq, one_mul]
          _ = omega a b 1 * repWEquiv (a + b) u 1 * (omega a b 1 * omega a b 1) := by ring
    · have hne : c ≠ a + b := Ne.symm hc
      simp [hc, hne]
  exact LinearMap.congr_fun hEq w

lemma actPair_W8_mul (U V : FdRep W8) (p q : W8 ⊗[ℂ] W8) (s : U.carrier ⊗[ℂ] V.carrier) :
    actPair U V p (actPair U V q s) = actPair U V (p * q) s := by
  induction p using TensorProduct.induction_on with
  | zero => simp
  | tmul p₁ p₂ =>
    induction q using TensorProduct.induction_on with
    | zero => simp
    | tmul q₁ q₂ =>
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul u v =>
        simp [actPair, lsmulRep, Algebra.TensorProduct.tmul_mul_tmul, mul_smul]
      | add s₁ s₂ h₁ h₂ => simp [h₁, h₂]
    | add q₁ q₂ h₁ h₂ => simp [mul_add, h₁, h₂]
  | add p₁ p₂ h₁ h₂ => simp [add_mul, h₁, h₂]

lemma liftInvW_evalW_actDelta_one (a b : Fin 2) (t : (repW a).carrier ⊗[ℂ] (repW b).carrier) :
    liftInvW a b (evalW a b (actDelta (repW a) (repW b) (1 : W8) t)) =
      actDelta (repW a) (repW b) (1 : W8) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    rw [repW_eq_sum a u, repW_eq_sum b v]
    have hsmL : ∀ (c : ℂ) (x : (repW a).carrier) (y : (repW b).carrier),
        (c • x) ⊗ₜ[ℂ] y = c • (x ⊗ₜ[ℂ] y) := fun c x y => (TensorProduct.smul_tmul' c x y).symm
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, hsmL,
      TensorProduct.tmul_smul, map_add, map_smul]
    have hpt : ∀ r s : Fin 2,
        liftInvW a b (evalW a b (actDelta (repW a) (repW b) (1 : W8) (vW a r ⊗ₜ[ℂ] vW b s))) =
          actDelta (repW a) (repW b) (1 : W8) (vW a r ⊗ₜ[ℂ] vW b s) := by
      intro r s
      rw [actDelta_W8_one_vW]
      by_cases h : r = b + s
      · subst h
        rw [if_pos rfl, evalW_vW, if_pos rfl, map_smul]
        fin_cases s
        · change omega a b 0 • ((omega a b 0 * repWEquiv (a + b) (vW (a + b) 0) 0) •
              (vW a (b + 0) ⊗ₜ[ℂ] vW b 0) +
            (omega a b 1 * repWEquiv (a + b) (vW (a + b) 0) 1) • (vW a (b + 1) ⊗ₜ[ℂ] vW b 1)) = _
          simp [repWEquiv_vW, smul_smul, omega_sq]
        · change omega a b 1 • ((omega a b 0 * repWEquiv (a + b) (vW (a + b) 1) 0) •
              (vW a (b + 0) ⊗ₜ[ℂ] vW b 0) +
            (omega a b 1 * repWEquiv (a + b) (vW (a + b) 1) 1) • (vW a (b + 1) ⊗ₜ[ℂ] vW b 1)) = _
          simp [repWEquiv_vW, smul_smul, omega_sq]
      · simp [h]
    simp only [hpt]
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]

lemma evalW_liftInvW (a b : Fin 2) (u : (repW (a + b)).carrier) :
    evalW a b (liftInvW a b u) = u := by
  change evalW a b ((omega a b 0 * repWEquiv (a + b) u 0) • (vW a (b + 0) ⊗ₜ[ℂ] vW b 0) +
    (omega a b 1 * repWEquiv (a + b) u 1) • (vW a (b + 1) ⊗ₜ[ℂ] vW b 1)) = u
  simp only [map_add, map_smul, evalW_vW, ite_true, smul_smul]
  have h0 : omega a b 0 * repWEquiv (a + b) u 0 * omega a b 0 = repWEquiv (a + b) u 0 := by
    calc omega a b 0 * repWEquiv (a + b) u 0 * omega a b 0
        = (omega a b 0 * omega a b 0) * repWEquiv (a + b) u 0 := by ring
      _ = repWEquiv (a + b) u 0 := by rw [omega_sq, one_mul]
  have h1 : omega a b 1 * repWEquiv (a + b) u 1 * omega a b 1 = repWEquiv (a + b) u 1 := by
    calc omega a b 1 * repWEquiv (a + b) u 1 * omega a b 1
        = (omega a b 1 * omega a b 1) * repWEquiv (a + b) u 1 := by ring
      _ = repWEquiv (a + b) u 1 := by rw [omega_sq, one_mul]
  rw [h0, h1]
  exact (repW_eq_sum (a + b) u).symm

noncomputable def repW_tensor_hom (a b : Fin 2) : tensorObj (repW a) (repW b) ⟶ repW (a + b) where
  toFun z := evalW a b (tensorSubtype (repW a) (repW b) z)
  map_add' z₁ z₂ := by rw [map_add, map_add]
  map_smul' w z := by
    rw [tensorSubtype_smul_W8]
    exact evalW_smul a b w (tensorSubtype (repW a) (repW b) z)

noncomputable def repW_tensor_inv (a b : Fin 2) : repW (a + b) ⟶ tensorObj (repW a) (repW b) where
  toFun u := projTensor (repW a) (repW b) (liftInvW a b u)
  map_add' u₁ u₂ := by rw [map_add, map_add]
  map_smul' w u := liftInvW_smul a b w u

lemma repW_tensor_hom_inv (a b : Fin 2) :
    repW_tensor_hom a b ≫ repW_tensor_inv a b = 𝟙 (tensorObj (repW a) (repW b)) := by
  apply LinearMap.ext; intro z
  apply tensorObj_ext
  change tensorSubtype (repW a) (repW b)
    (projTensor (repW a) (repW b) (liftInvW a b (evalW a b (tensorSubtype (repW a) (repW b) z)))) =
    tensorSubtype (repW a) (repW b) z
  rw [tensorSubtype_proj, liftInvW_fix]
  have hfix : actDelta (repW a) (repW b) (1 : W8) (tensorSubtype (repW a) (repW b) z) =
      tensorSubtype (repW a) (repW b) z := by
    rcases LinearMap.mem_range.mp z.2 with ⟨t, ht⟩
    have hzt : tensorSubtype (repW a) (repW b) z = actDelta (repW a) (repW b) (1 : W8) t :=
      ht.symm
    rw [hzt]
    have hid : comulW (1 : W8) * comulW (1 : W8) = comulW (1 : W8) := by
      rw [← comulW_mul 1 1, one_mul]
    change actPair (repW a) (repW b) (comulW (1 : W8))
      (actPair (repW a) (repW b) (comulW (1 : W8)) t) =
      actPair (repW a) (repW b) (comulW (1 : W8)) t
    rw [actPair_W8_mul, hid]
  rw [← hfix]
  exact liftInvW_evalW_actDelta_one a b (tensorSubtype (repW a) (repW b) z)

lemma repW_tensor_hom_apply (a b : Fin 2) (z : (tensorObj (repW a) (repW b)).carrier) :
    FdRep.toLinearMap (repW_tensor_hom a b) z = evalW a b (tensorSubtype (repW a) (repW b) z) := rfl

lemma repW_tensor_inv_apply (a b : Fin 2) (u : (repW (a + b)).carrier) :
    FdRep.toLinearMap (repW_tensor_inv a b) u = projTensor (repW a) (repW b) (liftInvW a b u) := rfl

lemma repW_tensor_inv_hom (a b : Fin 2) :
    repW_tensor_inv a b ≫ repW_tensor_hom a b = 𝟙 (repW (a + b)) := by
  apply LinearMap.ext; intro u
  change FdRep.toLinearMap (repW_tensor_inv a b ≫ repW_tensor_hom a b) u =
    FdRep.toLinearMap (𝟙 (repW (a + b))) u
  rw [fdRep_comp_apply, fdRep_id_apply, repW_tensor_hom_apply, repW_tensor_inv_apply,
    tensorSubtype_proj, liftInvW_fix]
  exact evalW_liftInvW a b u

/-- Truncated tensor product of simple `W8`-modules: `repW a ⊗̂ repW b ≅ repW (a + b)`. -/
noncomputable def repW_tensor_iso (a b : Fin 2) :
    tensorObj (repW a) (repW b) ≅ repW (a + b) where
  hom := repW_tensor_hom a b
  inv := repW_tensor_inv a b
  hom_inv_id := repW_tensor_hom_inv a b
  inv_hom_id := repW_tensor_inv_hom a b

lemma finrank_hom_repW (k a : Fin 2) :
    Module.finrank ℂ ((repW k).carrier →ₗ[W8] (repW a).carrier) = if k = a then 1 else 0 := by
  let _ : Module W8 (repW k).carrier := (repW k).moduleA
  let _ : Module W8 (repW a).carrier := (repW a).moduleA
  by_cases hka : k = a
  · subst hka
    simp only [ite_true]
    let e : ((repW k).carrier →ₗ[W8] (repW k).carrier) ≃ₗ[ℂ] ℂ :=
      { toFun := fun f => repWEquiv k (f (vW k 0)) 0
        map_add' := fun f g => by simp
        map_smul' := fun c f => by simp
        invFun := fun c =>
          { toFun := fun u => c • u
            map_add' := fun u₁ u₂ => smul_add c u₁ u₂
            map_smul' := fun w u => smul_comm c w u }
        left_inv := fun f => by
          apply LinearMap.ext; intro u
          have hf0 : f (vW k 0) = repWEquiv k (f (vW k 0)) 0 • vW k 0 := by
            have h := map_smul f (E k 0 0) (vW k 0)
            rw [E_smul_vW, if_pos ⟨rfl, rfl⟩, E_smul_repW, if_pos rfl] at h
            exact h
          have hf1 : f (vW k 1) = repWEquiv k (f (vW k 0)) 0 • vW k 1 := by
            have h := map_smul f (E k 1 0) (vW k 0)
            rw [E_smul_vW, if_pos ⟨rfl, rfl⟩, E_smul_repW, if_pos rfl] at h
            exact h
          have hf_smul : ∀ (c : ℂ) (x : (repW k).carrier), f (c • x) = c • f x :=
            fun c x => map_smul (f.restrictScalars ℂ) c x
          change repWEquiv k (f (vW k 0)) 0 • u = f u
          conv_rhs => rw [repW_eq_sum k u, map_add, hf_smul, hf_smul, hf0, hf1]
          conv_lhs => rw [repW_eq_sum k u]
          simp only [smul_add, smul_smul, mul_comm]
        right_inv := fun c => by
          change repWEquiv k (c • vW k 0) 0 = c
          simp [repWEquiv_vW] }
    rw [e.finrank_eq, Module.finrank_self]
  · simp only [hka, ite_false]
    have hsub : Subsingleton ((repW k).carrier →ₗ[W8] (repW a).carrier) := by
      refine ⟨fun f g => ?_⟩
      apply LinearMap.ext; intro u
      have hzero : ∀ (φ : (repW k).carrier →ₗ[W8] (repW a).carrier), φ u = 0 := by
        intro φ
        have h1 : (E k 0 0 + E k 1 1) • u = u := by
          rw [add_smul, E_smul_repW, E_smul_repW, if_pos rfl, if_pos rfl]
          exact (repW_eq_sum k u).symm
        have h2 : (E k 0 0 + E k 1 1) • φ u = 0 := by
          rw [add_smul, E_smul_repW, E_smul_repW, if_neg (Ne.symm hka), if_neg (Ne.symm hka),
            add_zero]
        have h := map_smul φ (E k 0 0 + E k 1 1) u
        rw [h1, h2] at h
        exact h
      rw [hzero f, hzero g]
    exact Module.finrank_zero_of_subsingleton

lemma finrank_hom_congr {A : Type} [Ring A] [Algebra ℂ A]
    {U U' V V' : FdRep A} (eU : U ≅ U') (eV : V ≅ V') :
    Module.finrank ℂ (U.carrier →ₗ[A] V.carrier) =
      Module.finrank ℂ (U'.carrier →ₗ[A] V'.carrier) := by
  let _ : Module A U.carrier := U.moduleA
  let _ : Module A U'.carrier := U'.moduleA
  let _ : Module A V.carrier := V.moduleA
  let _ : Module A V'.carrier := V'.moduleA
  have hU1 : ∀ x : U.carrier, FdRep.toLinearMap eU.inv (FdRep.toLinearMap eU.hom x) = x :=
    fun x => LinearMap.congr_fun eU.hom_inv_id x
  have hU2 : ∀ x : U'.carrier, FdRep.toLinearMap eU.hom (FdRep.toLinearMap eU.inv x) = x :=
    fun x => LinearMap.congr_fun eU.inv_hom_id x
  have hV1 : ∀ y : V.carrier, FdRep.toLinearMap eV.inv (FdRep.toLinearMap eV.hom y) = y :=
    fun y => LinearMap.congr_fun eV.hom_inv_id y
  have hV2 : ∀ y : V'.carrier, FdRep.toLinearMap eV.hom (FdRep.toLinearMap eV.inv y) = y :=
    fun y => LinearMap.congr_fun eV.inv_hom_id y
  let eqv : (U.carrier →ₗ[A] V.carrier) ≃ₗ[ℂ] (U'.carrier →ₗ[A] V'.carrier) :=
    { toFun := fun f => (FdRep.toLinearMap eV.hom).comp (f.comp (FdRep.toLinearMap eU.inv))
      map_add' := fun f g => by ext x; simp
      map_smul' := fun c f => by
        ext x
        change FdRep.toLinearMap eV.hom (c • f (FdRep.toLinearMap eU.inv x)) =
          c • FdRep.toLinearMap eV.hom (f (FdRep.toLinearMap eU.inv x))
        exact map_smul ((FdRep.toLinearMap eV.hom).restrictScalars ℂ) c _
      invFun := fun g => (FdRep.toLinearMap eV.inv).comp (g.comp (FdRep.toLinearMap eU.hom))
      left_inv := fun f => by
        ext x
        change FdRep.toLinearMap eV.inv (FdRep.toLinearMap eV.hom
          (f (FdRep.toLinearMap eU.inv (FdRep.toLinearMap eU.hom x)))) = f x
        rw [hU1, hV1]
      right_inv := fun g => by
        ext x
        change FdRep.toLinearMap eV.hom (FdRep.toLinearMap eV.inv
          (g (FdRep.toLinearMap eU.hom (FdRep.toLinearMap eU.inv x)))) = g x
        rw [hU2, hV2] }
  exact eqv.finrank_eq

noncomputable def simpleClassH2Equiv : SimpleClass H2 ≃ Fin 2 where
  toFun := Quotient.lift
    (fun V => @ite _ (Nonempty (V.1 ≅ repH 0)) (Classical.propDecidable _) (0 : Fin 2) 1)
    (fun U V ⟨e⟩ => by
      have hiff : Nonempty (U.1 ≅ repH 0) ↔ Nonempty (V.1 ≅ repH 0) :=
        ⟨fun ⟨eU⟩ => ⟨e.symm.trans eU⟩, fun ⟨eV⟩ => ⟨e.trans eV⟩⟩
      by_cases hU : Nonempty (U.1 ≅ repH 0)
      · have hV : Nonempty (V.1 ≅ repH 0) := hiff.mp hU
        simp only [if_pos hU, if_pos hV]
      · have hV : ¬ Nonempty (V.1 ≅ repH 0) := fun hv => hU (hiff.mpr hv)
        simp only [if_neg hU, if_neg hV])
  invFun i := ⟦⟨repH i, isSimple_repH i⟩⟧
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h V =>
      apply Quotient.sound
      change Nonempty (repH (@ite _ (Nonempty (V.1 ≅ repH 0)) (Classical.propDecidable _) 0 1) ≅ V.1)
      by_cases h0 : Nonempty (V.1 ≅ repH 0)
      · rw [if_pos h0]; rcases h0 with ⟨e⟩; exact ⟨e.symm⟩
      · rw [if_neg h0]
        rcases simple_repH_dichotomy V.1 V.2 with h | h
        · exact absurd h h0
        · rcases h with ⟨e⟩; exact ⟨e.symm⟩
  right_inv i := by
    fin_cases i
    · change @ite _ (Nonempty (repH 0 ≅ repH 0)) (Classical.propDecidable _) (0 : Fin 2) 1 = 0
      rw [if_pos ⟨Iso.refl _⟩]
    · change @ite _ (Nonempty (repH 1 ≅ repH 0)) (Classical.propDecidable _) (0 : Fin 2) 1 = 1
      rw [if_neg (fun ⟨e⟩ => repH_not_iso ⟨e.symm⟩)]

noncomputable def simpleClassW8Equiv : SimpleClass W8 ≃ Fin 2 where
  toFun := Quotient.lift
    (fun V => @ite _ (Nonempty (V.1 ≅ repW 0)) (Classical.propDecidable _) (0 : Fin 2) 1)
    (fun U V ⟨e⟩ => by
      have hiff : Nonempty (U.1 ≅ repW 0) ↔ Nonempty (V.1 ≅ repW 0) :=
        ⟨fun ⟨eU⟩ => ⟨e.symm.trans eU⟩, fun ⟨eV⟩ => ⟨e.trans eV⟩⟩
      by_cases hU : Nonempty (U.1 ≅ repW 0)
      · have hV : Nonempty (V.1 ≅ repW 0) := hiff.mp hU
        simp only [if_pos hU, if_pos hV]
      · have hV : ¬ Nonempty (V.1 ≅ repW 0) := fun hv => hU (hiff.mpr hv)
        simp only [if_neg hU, if_neg hV])
  invFun i := ⟦⟨repW i, isSimple_repW i⟩⟧
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h V =>
      apply Quotient.sound
      change Nonempty (repW (@ite _ (Nonempty (V.1 ≅ repW 0)) (Classical.propDecidable _) 0 1) ≅ V.1)
      by_cases h0 : Nonempty (V.1 ≅ repW 0)
      · rw [if_pos h0]; rcases h0 with ⟨e⟩; exact ⟨e.symm⟩
      · rw [if_neg h0]
        rcases simple_repW_dichotomy V.1 V.2 with h | h
        · exact absurd h h0
        · rcases h with ⟨e⟩; exact ⟨e.symm⟩
  right_inv i := by
    fin_cases i
    · change @ite _ (Nonempty (repW 0 ≅ repW 0)) (Classical.propDecidable _) (0 : Fin 2) 1 = 0
      rw [if_pos ⟨Iso.refl _⟩]
    · change @ite _ (Nonempty (repW 1 ≅ repW 0)) (Classical.propDecidable _) (0 : Fin 2) 1 = 1
      rw [if_neg (fun ⟨e⟩ => repW_not_iso ⟨e.symm⟩)]

/-- `H2` and `W8` are Grothendieck equivalent: both have fusion ring `ℤ[ℤ/2ℤ]`. -/
lemma isGrothendieckEquiv_H2_W8 : IsGrothendieckEquiv H2 W8 := by
  refine ⟨simpleClassH2Equiv.trans simpleClassW8Equiv.symm, ?_, ?_⟩
  · intro hH hW
    have hH0 : simpleClassH2Equiv ⟦⟨tensorUnitObj H2, hH⟩⟧ = 0 := by
      change @ite _ (Nonempty (tensorUnitObj H2 ≅ repH 0)) (Classical.propDecidable _) (0 : Fin 2) 1 = 0
      rw [if_pos ⟨repH_unit_iso⟩]
    have hW0 : simpleClassW8Equiv ⟦⟨tensorUnitObj W8, hW⟩⟧ = 0 := by
      change @ite _ (Nonempty (tensorUnitObj W8 ≅ repW 0)) (Classical.propDecidable _) (0 : Fin 2) 1 = 0
      rw [if_pos ⟨repW_unit_iso⟩]
    simp only [Equiv.trans_apply, hH0, ← hW0, Equiv.symm_apply_apply]
  · intro X Y Z X' Y' Z' hX hY hZ
    let i := simpleClassH2Equiv ⟦X⟧
    let j := simpleClassH2Equiv ⟦Y⟧
    let k := simpleClassH2Equiv ⟦Z⟧
    have hXi : Nonempty (X.1 ≅ repH i) :=
      Quotient.exact (by simpa [i, simpleClassH2Equiv] using (simpleClassH2Equiv.symm_apply_apply ⟦X⟧).symm)
    have hYj : Nonempty (Y.1 ≅ repH j) :=
      Quotient.exact (by simpa [j, simpleClassH2Equiv] using (simpleClassH2Equiv.symm_apply_apply ⟦Y⟧).symm)
    have hZk : Nonempty (Z.1 ≅ repH k) :=
      Quotient.exact (by simpa [k, simpleClassH2Equiv] using (simpleClassH2Equiv.symm_apply_apply ⟦Z⟧).symm)
    have hX'i : Nonempty (X'.1 ≅ repW i) := by
      have h1 : (⟦X'⟧ : SimpleClass W8) = ⟦⟨repW i, isSimple_repW i⟩⟧ := hX.symm
      exact Quotient.exact h1
    have hY'j : Nonempty (Y'.1 ≅ repW j) := by
      have h1 : (⟦Y'⟧ : SimpleClass W8) = ⟦⟨repW j, isSimple_repW j⟩⟧ := hY.symm
      exact Quotient.exact h1
    have hZ'k : Nonempty (Z'.1 ≅ repW k) := by
      have h1 : (⟦Z'⟧ : SimpleClass W8) = ⟦⟨repW k, isSimple_repW k⟩⟧ := hZ.symm
      exact Quotient.exact h1
    rcases hXi with ⟨eX⟩; rcases hYj with ⟨eY⟩; rcases hZk with ⟨eZ⟩
    rcases hX'i with ⟨eX'⟩; rcases hY'j with ⟨eY'⟩; rcases hZ'k with ⟨eZ'⟩
    have hXY : tensorObj X.1 Y.1 ≅ repH (i + j) :=
      (MonoidalCategory.tensorIso eX eY).trans (repH_tensor_iso i j)
    have hX'Y' : tensorObj X'.1 Y'.1 ≅ repW (i + j) :=
      (MonoidalCategory.tensorIso eX' eY').trans (repW_tensor_iso i j)
    rw [finrank_hom_congr eZ hXY, finrank_hom_congr eZ' hX'Y', finrank_hom_repH, finrank_hom_repW]

/-! ### Part 5: Non-trivial associator endomorphism on `repW 1` and categorical strict weakness -/

lemma actDelta_repW1_unit (x y : Fin 2) :
    actDelta (repW 1) (tensorUnitObj W8) (1 : W8) (vW 1 x ⊗ₜ[ℂ] eWSub y) =
      if x = y then vW 1 x ⊗ₜ[ℂ] eWSub y else 0 := by
  change actPair (repW 1) (tensorUnitObj W8) (comulW (1 : W8)) (vW 1 x ⊗ₜ[ℂ] eWSub y) = _
  rw [comulW_one]
  simp only [map_sum, LinearMap.sum_apply, actPair, lsmulRep, TensorProduct.lift.tmul,
    LinearMap.mk₂_apply, TensorProduct.map_tmul]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [E_smul_vW, E_smul_eWSub]
  rw [Finset.sum_eq_single (1 : Fin 2)]
  · rw [Finset.sum_eq_single (0 : Fin 2)]
    · rw [Finset.sum_eq_single y]
      · by_cases h : x = y
        · subst h; simp
        · simp [h, Ne.symm h]
      · intro s _ hs; simp [hs]
      · intro hy; exact absurd (Finset.mem_univ _) hy
    · intro b _ hb; apply Finset.sum_eq_zero; intro s _; simp [hb]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  · intro a _ ha; apply Finset.sum_eq_zero; intro b _; apply Finset.sum_eq_zero; intro s _
    simp [Ne.symm ha]
  · intro h1; exact absurd (Finset.mem_univ _) h1

lemma actDelta_repW11_repW1_fix :
    actDelta (tensorObj (repW 1) (repW 1)) (repW 1) (1 : W8)
      (projTensor (repW 1) (repW 1) (vW 1 0 ⊗ₜ[ℂ] vW 1 1) ⊗ₜ[ℂ] vW 1 0) =
      projTensor (repW 1) (repW 1) (vW 1 0 ⊗ₜ[ℂ] vW 1 1) ⊗ₜ[ℂ] vW 1 0 := by
  have hactE : ∀ c x y : Fin 2,
      E c x y • projTensor (repW 1) (repW 1) (vW 1 0 ⊗ₜ[ℂ] vW 1 1) =
        if c = 0 ∧ y = 1 then
          (omega 1 1 1 * omega 1 1 x) • projTensor (repW 1) (repW 1) (vW 1 (1 + x) ⊗ₜ[ℂ] vW 1 x)
        else 0 := by
    intro c x y
    apply tensorObj_ext
    have hfix01 : actDelta (repW 1) (repW 1) (1 : W8) (vW 1 0 ⊗ₜ[ℂ] vW 1 1) =
        vW 1 0 ⊗ₜ[ℂ] vW 1 1 := by rw [actDelta_W8_one_vW]; simp
    rw [tensorSubtype_smul_W8, tensorSubtype_proj, hfix01, actDelta_W8_E_vW]
    by_cases h : c = 0 ∧ y = 1
    · rcases h with ⟨hc, hy⟩; subst hc; subst hy
      have h11 : (1 : Fin 2) + 1 = 0 := rfl
      rw [if_pos ⟨rfl, h11.symm, rfl⟩, if_pos ⟨rfl, rfl⟩,
        tensorSubtype_smul_C, tensorSubtype_proj, actDelta_W8_one_vW, if_pos rfl]
    · have hne : ¬ (c = 1 + 1 ∧ (0 : Fin 2) = 1 + y ∧ (1 : Fin 2) = y) := by
        rintro ⟨hc, _, hy⟩; exact h ⟨hc, hy.symm⟩
      rw [if_neg hne, if_neg h, tensorSubtype_zero]
  change actPair (tensorObj (repW 1) (repW 1)) (repW 1) (comulW (1 : W8))
    (projTensor (repW 1) (repW 1) (vW 1 0 ⊗ₜ[ℂ] vW 1 1) ⊗ₜ[ℂ] vW 1 0) = _
  rw [comulW_one]
  simp only [map_sum, LinearMap.sum_apply, actPair, lsmulRep, TensorProduct.lift.tmul,
    LinearMap.mk₂_apply, TensorProduct.map_tmul]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [hactE, E_smul_vW]
  rw [Finset.sum_eq_single (0 : Fin 2)]
  · rw [Finset.sum_eq_single (1 : Fin 2)]
    · rw [Finset.sum_eq_single (0 : Fin 2)]
      · simp [omega_sq]
      · intro s _ hs; simp [hs]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · intro b _ hb; apply Finset.sum_eq_zero; intro s _; simp [Ne.symm hb]
    · intro h1; exact absurd (Finset.mem_univ _) h1
  · intro a _ ha; apply Finset.sum_eq_zero; intro b _; apply Finset.sum_eq_zero; intro s _
    simp [ha]
  · intro h0; exact absurd (Finset.mem_univ _) h0

noncomputable def phiW1 : repW 1 ⊗ repW 1 ≅ 𝟙_ (FdRep W8) :=
  (repW_tensor_iso 1 1).trans repW_unit_iso.symm

lemma assocEnd_step1 :
    tensorSubtype (repW 1) (tensorUnitObj W8)
      (FdRep.toLinearMap (ρ_ (repW 1)).inv (vW 1 0)) = vW 1 0 ⊗ₜ[ℂ] eWSub 0 := by
  have h1mem : (1 : W8) ∈ (targetCounit ℂ).range := by
    have h1 : (1 : W8) = eW 0 + eW 1 := by
      rw [w8_one_eq_sum]; simp [eW, Fin.sum_univ_two]; abel
    rw [h1]
    exact Submodule.add_mem _ (eW_mem_range 0) (eW_mem_range 1)
  let oneAt : (tensorUnitObj W8).carrier := ⟨1, h1mem⟩
  have honeAt_eq : oneAt = eWSub 0 + eWSub 1 := by
    apply unitObj_W8_ext
    change (1 : W8) = eW 0 + eW 1
    rw [w8_one_eq_sum]; simp [eW, Fin.sum_univ_two]; abel
  change actDelta (repW 1) (tensorUnitObj W8) (1 : W8) (vW 1 0 ⊗ₜ[ℂ] oneAt) = _
  rw [honeAt_eq, TensorProduct.tmul_add, map_add, actDelta_repW1_unit, actDelta_repW1_unit]
  simp

lemma phiW1_inv_e0 :
    tensorSubtype (repW 1) (repW 1) (FdRep.toLinearMap phiW1.inv (eWSub 0)) =
      vW 1 1 ⊗ₜ[ℂ] vW 1 0 := by
  have hunit_e0 : FdRep.toLinearMap repW_unit_iso.hom (eWSub 0) = vW 0 0 := by
    change coordW 0 0 0 (eWSub 0).1 • vW 0 0 + coordW 0 1 1 (eWSub 0).1 • vW 0 1 = vW 0 0
    simp [eWSub_val, (eW_coord 0).1, (eW_coord 0).2]
  change tensorSubtype (repW 1) (repW 1)
    (FdRep.toLinearMap (repW_tensor_iso 1 1).inv
      (FdRep.toLinearMap repW_unit_iso.hom (eWSub 0))) = _
  rw [hunit_e0]
  change actDelta (repW 1) (repW 1) (1 : W8) (liftInvW 1 1 (vW 0 0)) = _
  rw [liftInvW_fix]
  change (omega 1 1 0 * repWEquiv 0 (vW 0 0) 0) • (vW 1 (1 + 0) ⊗ₜ[ℂ] vW 1 0) +
    (omega 1 1 1 * repWEquiv 0 (vW 0 0) 1) • (vW 1 (1 + 1) ⊗ₜ[ℂ] vW 1 1) = _
  simp [omega, repWEquiv_vW]

lemma phiW1_hom_01 :
    FdRep.toLinearMap phiW1.hom
      (projTensor (repW 1) (repW 1) (vW 1 0 ⊗ₜ[ℂ] vW 1 1)) = -eWSub 1 := by
  have hfix01 : actDelta (repW 1) (repW 1) (1 : W8) (vW 1 0 ⊗ₜ[ℂ] vW 1 1) =
      vW 1 0 ⊗ₜ[ℂ] vW 1 1 := by rw [actDelta_W8_one_vW]; simp
  have hev : FdRep.toLinearMap (repW_tensor_iso 1 1).hom
      (projTensor (repW 1) (repW 1) (vW 1 0 ⊗ₜ[ℂ] vW 1 1)) = -vW 0 1 := by
    change evalW 1 1 (actDelta (repW 1) (repW 1) (1 : W8) (vW 1 0 ⊗ₜ[ℂ] vW 1 1)) = -vW 0 1
    rw [hfix01, evalW_vW]
    simp [omega]
  change FdRep.toLinearMap repW_unit_iso.inv
    (FdRep.toLinearMap (repW_tensor_iso 1 1).hom
      (projTensor (repW 1) (repW 1) (vW 1 0 ⊗ₜ[ℂ] vW 1 1))) = -eWSub 1
  rw [hev]
  change repWEquiv 0 (-vW 0 1) 0 • eWSub 0 + repWEquiv 0 (-vW 0 1) 1 • eWSub 1 = -eWSub 1
  simp [repWEquiv_vW]

lemma assocEnd_step2 :
    embR (repW 1) (repW 1) (repW 1)
      (FdRep.toLinearMap (repW 1 ◁ phiW1.inv) (FdRep.toLinearMap (ρ_ (repW 1)).inv (vW 1 0))) =
      vW 1 0 ⊗ₜ[ℂ] (vW 1 1 ⊗ₜ[ℂ] vW 1 0) := by
  have hw : (repW 1 ◁ phiW1.inv) = whiskerLeftRep (repW 1) phiW1.inv := rfl
  rw [hw]
  change ((tensorSubtype (repW 1) (repW 1)).lTensor (repW 1).carrier)
    ((((FdRep.toLinearMap phiW1.inv).restrictScalars ℂ).lTensor (repW 1).carrier)
      (tensorSubtype (repW 1) (tensorUnitObj W8)
        (FdRep.toLinearMap (ρ_ (repW 1)).inv (vW 1 0)))) = _
  rw [assocEnd_step1, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
  change vW 1 0 ⊗ₜ[ℂ] tensorSubtype (repW 1) (repW 1) (FdRep.toLinearMap phiW1.inv (eWSub 0)) = _
  rw [phiW1_inv_e0]

lemma tensorSubtype_projL {A : Type} [Ring A] [Algebra ℂ A] [Coalgebra ℂ A] [WeakHopfAlgebra ℂ A]
    [Module.Finite ℂ A] (U V W : FdRep A) (t : (U.carrier ⊗[ℂ] V.carrier) ⊗[ℂ] W.carrier) :
    tensorSubtype (U ⊗ V) W (projL U V W t) =
      actDelta (tensorObj U V) W (1 : A) (((projTensor U V).rTensor W.carrier) t) := rfl

lemma tensorSubtype_whiskerRight {A : Type} [Ring A] [Algebra ℂ A] [Coalgebra ℂ A]
    [WeakHopfAlgebra ℂ A] {X₁ X₂ Y : FdRep A} (f : X₁ ⟶ X₂)
    (z : (tensorObj X₁ Y).carrier) :
    tensorSubtype X₂ Y (FdRep.toLinearMap (whiskerRightRep f Y) z) =
      ((FdRep.toLinearMap f).restrictScalars ℂ).rTensor Y.carrier (tensorSubtype X₁ Y z) := rfl

lemma leftUnitor_hom_tmul {A : Type} [Ring A] [Algebra ℂ A] [Coalgebra ℂ A] [WeakHopfAlgebra ℂ A]
    [Module.Finite ℂ A] (X : FdRep A) (z : (𝟙_ (FdRep A) ⊗ X).carrier)
    (a : (tensorUnitObj A).carrier) (x : X.carrier)
    (hz : tensorSubtype (tensorUnitObj A) X z = a ⊗ₜ[ℂ] x) :
    FdRep.toLinearMap (λ_ X).hom z = a.1 • x := by
  let a' : ↥(targetCounit ℂ (A := A)).range := a
  have hz' : tensorSubtype (tensorUnitObj A) X z = a' ⊗ₜ[ℂ] x := hz
  change TensorProduct.lift
    (LinearMap.mk₂ ℂ (fun (b : ↥(targetCounit ℂ (A := A)).range) (y : X.carrier) => b.1 • y)
      (fun b₁ b₂ y => add_smul b₁.1 b₂.1 y)
      (fun r b y => by change (r • b.1) • y = r • (b.1 • y); rw [smul_assoc])
      (fun b y₁ y₂ => smul_add b.1 y₁ y₂)
      (fun r b y => (lsmulRep X b.1).map_smul r y))
    (tensorSubtype (tensorUnitObj A) X z) = a'.1 • x
  rw [hz', TensorProduct.lift.tmul]
  rfl

lemma assocEnd_apply {A : Type} [Ring A] [Algebra ℂ A] [Coalgebra ℂ A] [WeakHopfAlgebra ℂ A]
    [Module.Finite ℂ A] (X : FdRep A) (φ : X ⊗ X ≅ 𝟙_ (FdRep A)) (x : X.carrier) :
    FdRep.toLinearMap (assocEnd X φ) x =
      FdRep.toLinearMap (λ_ X).hom
        (FdRep.toLinearMap (φ.hom ▷ X)
          (FdRep.toLinearMap (α_ X X X).inv
            (FdRep.toLinearMap (X ◁ φ.inv)
              (FdRep.toLinearMap (ρ_ X).inv x)))) := rfl

lemma associator_inv_apply {A : Type} [Ring A] [Algebra ℂ A] [Coalgebra ℂ A] [WeakHopfAlgebra ℂ A]
    [Module.Finite ℂ A] (X Y Z : FdRep A) (w : (tensorObj X (tensorObj Y Z)).carrier) :
    FdRep.toLinearMap (α_ X Y Z).inv w =
      projL X Y Z ((TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier).symm (embR X Y Z w)) := rfl

lemma assocEnd_step3 :
    tensorSubtype (repW 1 ⊗ repW 1) (repW 1)
      (FdRep.toLinearMap (α_ (repW 1) (repW 1) (repW 1)).inv
        (FdRep.toLinearMap (repW 1 ◁ phiW1.inv) (FdRep.toLinearMap (ρ_ (repW 1)).inv (vW 1 0)))) =
      projTensor (repW 1) (repW 1) (vW 1 0 ⊗ₜ[ℂ] vW 1 1) ⊗ₜ[ℂ] vW 1 0 := by
  rw [associator_inv_apply, assocEnd_step2, TensorProduct.assoc_symm_tmul, tensorSubtype_projL,
    LinearMap.rTensor_tmul, actDelta_repW11_repW1_fix]

/-- On the invertible object `repW 1` of `FdRep W8`, the associator endomorphism is `-1 ≠ 1`. -/
lemma assocEnd_repW1_ne_id :
    ∃ φ : repW 1 ⊗ repW 1 ≅ 𝟙_ (FdRep W8), assocEnd (repW 1) φ ≠ 𝟙 (repW 1) := by
  refine ⟨phiW1, fun heq => ?_⟩
  have hstep45 : FdRep.toLinearMap (assocEnd (repW 1) phiW1) (vW 1 0) = -vW 1 0 := by
    rw [assocEnd_apply]
    have hw : (phiW1.hom ▷ repW 1) = whiskerRightRep phiW1.hom (repW 1) := rfl
    have h4 : tensorSubtype (tensorUnitObj W8) (repW 1)
        (FdRep.toLinearMap (phiW1.hom ▷ repW 1)
          (FdRep.toLinearMap (α_ (repW 1) (repW 1) (repW 1)).inv
            (FdRep.toLinearMap (repW 1 ◁ phiW1.inv)
              (FdRep.toLinearMap (ρ_ (repW 1)).inv (vW 1 0))))) =
        (-eWSub 1) ⊗ₜ[ℂ] vW 1 0 := by
      rw [hw, tensorSubtype_whiskerRight, assocEnd_step3, LinearMap.rTensor_tmul]
      change FdRep.toLinearMap phiW1.hom (projTensor (repW 1) (repW 1) (vW 1 0 ⊗ₜ[ℂ] vW 1 1)) ⊗ₜ[ℂ] vW 1 0 = _
      rw [phiW1_hom_01]
    rw [leftUnitor_hom_tmul (repW 1) _ (-eWSub 1) (vW 1 0) h4]
    change (-(eW 1)) • vW 1 0 = -vW 1 0
    rw [neg_smul]
    apply congrArg Neg.neg
    change (E 0 1 1 + E 1 0 0) • vW 1 0 = vW 1 0
    rw [add_smul, E_smul_vW, E_smul_vW]
    simp
  have hval := LinearMap.congr_fun heq (vW 1 0)
  change FdRep.toLinearMap (assocEnd (repW 1) phiW1) (vW 1 0) = vW 1 0 at hval
  rw [hstep45] at hval
  have hneg : (-1 : ℂ) = 1 := by
    have := congrArg (fun u => repWEquiv 1 u 0) hval
    simpa [repWEquiv_vW] using this
  norm_num at hneg

/-- `FdRep W8` is not monoidally equivalent to `FdRep H'` for any finite-dimensional complex
ordinary Hopf algebra `H'`. -/
lemma not_monoidallyEquivalent_W8_hopf (H' : Type) [Ring H'] [HopfAlgebra ℂ H']
    [Module.Finite ℂ H'] : ¬ MonoidallyEquivalent W8 H' := by
  rintro ⟨E, ⟨hM⟩⟩
  rcases assocEnd_repW1_ne_id with ⟨φ, hne⟩
  apply hne
  apply E.functor.map_injective
  rw [map_assocEnd E.functor (repW 1) φ, assocEnd_eq_id_of_hopfAlgebra H', E.functor.map_id]

/-- Complete affirmative witness proving MathOverflow 328446. -/
theorem solution_proof :
    ∃ (H : Type) (_ : Ring H) (_ : HopfAlgebra ℂ H) (_ : Module.Finite ℂ H) (_ : IsSemisimpleRing H)
      (W : Type) (_ : Ring W) (_ : Algebra ℂ W) (_ : Coalgebra ℂ W) (_ : WeakHopfAlgebra ℂ W)
      (_ : Module.Finite ℂ W) (_ : IsSemisimpleRing W),
      IsFusionWeakHopf H ∧
      IsFusionWeakHopf W ∧
      Coalgebra.comul (R := ℂ) (1 : W) ≠ (1 : W) ⊗ₜ[ℂ] (1 : W) ∧
      IsGrothendieckEquiv H W ∧
      ∀ (H' : Type) [Ring H'] [HopfAlgebra ℂ H'] [Module.Finite ℂ H'],
        ¬ MonoidallyEquivalent W H' :=
  ⟨H2, inferInstance, instHopfAlgebraH2, inferInstance, inferInstance,
   W8, inferInstance, inferInstance, instCoalgebraW8, instWeakHopfAlgebraW8,
   inferInstance, inferInstance,
   isFusion_H2, isFusion_W8, comulW_one_ne_one_tmul_one,
   isGrothendieckEquiv_H2_W8, not_monoidallyEquivalent_W8_hopf⟩

end MO328446Proof

theorem OMA.solution : type_of% @OMA.S_mo_328446.main :=
  MO328446Proof.solution_proof
