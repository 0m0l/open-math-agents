import OMAStatements.S_mo_373013

namespace OMA.P_mo_373013

open OMA.S_mo_373013
open CategoryTheory
open scoped TensorProduct

private lemma cechHom_ext {C₀ C₁ C₂ : Type*} [Category C₀] [Category C₁] [Category C₂]
    {D : CechDiagram C₀ C₁ C₂} {X Y : CechObj D} {f g : CechHom D X Y}
    (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

private lemma pseudoConeHom_ext {C₀ C₁ C₂ : Type*} [Category C₀] [Category C₁] [Category C₂]
    {D : CechDiagram C₀ C₁ C₂} {T : Type*} [Category T] {P Q : PseudoConeObj D T}
    {f g : PseudoConeHom D T P Q} (h : f.natTrans = g.natTrans) : f = g := by
  cases f; cases g; cases h; rfl

private lemma hfpHom_ext {G C : Type*} [Group G] [Category C] {A : StrictCatAction G C}
    {X Y : HfpObj A} {f g : HfpHom X Y} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

private lemma bmu2Hom_ext {A : Type*} [CommRing A] {u v : BMu2 A} {f g : BMu2Hom u v}
    (h : f.val = g.val) : f = g := by
  cases f; cases g; cases h; rfl

@[simp]
private lemma bmu2Hom_id_val {A : Type*} [CommRing A] (u : BMu2 A) :
    (𝟙 u : BMu2Hom u u).val = 1 := rfl

@[simp]
private lemma bmu2Hom_comp_val {A : Type*} [CommRing A] {u v w : BMu2 A} (f : u ⟶ v) (g : v ⟶ w) :
    (f ≫ g).val = g.val * f.val := rfl

section Part1

private lemma galoisMapTwo_tmul (k l : Type*) [Field k] [Field l] [Algebra k l] (a b : l) :
    galoisMapTwo k l (a ⊗ₜ[k] b) = fun σ => a * σ b :=
  rfl

private lemma galoisMapThree_tmul (k l : Type*) [Field k] [Field l] [Algebra k l] (a b c : l) :
    galoisMapThree k l ((a ⊗ₜ[k] b) ⊗ₜ[k] c) = fun p => a * p.1 b * (p.1 * p.2) c :=
  rfl

private lemma galoisMapTwo_comp_cech0 (k l : Type*) [Field k] [Field l] [Algebra k l] :
    ((galoisMapTwo k l).restrictScalars k).comp (cech0 k l) = galoisFace0 k l := by
  ext x σ
  change 1 * σ x = σ x
  exact one_mul _

private lemma galoisMapTwo_comp_cech1 (k l : Type*) [Field k] [Field l] [Algebra k l] :
    ((galoisMapTwo k l).restrictScalars k).comp (cech1 k l) = galoisFace1 k l := by
  ext x σ
  change x * σ 1 = x
  rw [map_one, mul_one]

private lemma galoisMapThree_comp_cechThree0 (k l : Type*) [Field k] [Field l] [Algebra k l] :
    ((galoisMapThree k l).restrictScalars k).comp (cechThree0 k l) =
      (galoisFaceThree0 k l).comp ((galoisMapTwo k l).restrictScalars k) := by
  apply AlgHom.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    ext p
    change galoisMapThree k l (((1 ⊗ₜ[k] a) ⊗ₜ[k] 1) * ((1 ⊗ₜ[k] 1) ⊗ₜ[k] b)) p =
      p.1 (galoisMapTwo k l (a ⊗ₜ[k] b) p.2)
    rw [map_mul]
    change (1 * p.1 a * (p.1 * p.2) 1) * (1 * p.1 1 * (p.1 * p.2) b) = p.1 (a * p.2 b)
    rw [map_one, map_one, one_mul, mul_one, one_mul, one_mul, map_mul, AlgEquiv.mul_apply]
  | add x y hx hy => simp [map_add, hx, hy]

private lemma galoisMapThree_comp_cechThree1 (k l : Type*) [Field k] [Field l] [Algebra k l] :
    ((galoisMapThree k l).restrictScalars k).comp (cechThree1 k l) =
      (galoisFaceThree1 k l).comp ((galoisMapTwo k l).restrictScalars k) := by
  apply AlgHom.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    ext p
    change galoisMapThree k l (((a ⊗ₜ[k] 1) ⊗ₜ[k] 1) * ((1 ⊗ₜ[k] 1) ⊗ₜ[k] b)) p =
      galoisMapTwo k l (a ⊗ₜ[k] b) (p.1 * p.2)
    rw [map_mul]
    change (a * p.1 1 * (p.1 * p.2) 1) * (1 * p.1 1 * (p.1 * p.2) b) = a * (p.1 * p.2) b
    rw [map_one, map_one, mul_one, mul_one, one_mul, one_mul]
  | add x y hx hy => simp [map_add, hx, hy]

private lemma galoisMapThree_comp_cechThree2 (k l : Type*) [Field k] [Field l] [Algebra k l] :
    ((galoisMapThree k l).restrictScalars k).comp (cechThree2 k l) =
      (galoisFaceThree2 k l).comp ((galoisMapTwo k l).restrictScalars k) := by
  apply AlgHom.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    ext p
    change (a * p.1 b * (p.1 * p.2) 1) = a * p.1 b
    rw [map_one, mul_one]
  | add x y hx hy => simp [map_add, hx, hy]

private lemma galois_aut_linearIndependent (k l : Type*) [Field k] [Field l] [Algebra k l] :
    LinearIndependent l (fun σ : l ≃ₐ[k] l => (σ : l → l)) := by
  have hinj : Function.Injective (fun σ : l ≃ₐ[k] l => (σ : l →* l)) := by
    intro σ τ h
    ext x
    exact DFunLike.congr_fun h x
  exact (linearIndependent_monoidHom l l).comp _ hinj

private noncomputable def tensorThreeAssocL (k l : Type*) [Field k] [Field l] [Algebra k l] :
    TensorProduct k (TensorProduct k l l) l ≃ₗ[l]
      TensorProduct k l (TensorProduct k l l) :=
  { toFun := TensorProduct.assoc k l l l
    invFun := (TensorProduct.assoc k l l l).symm
    left_inv := (TensorProduct.assoc k l l l).left_inv
    right_inv := (TensorProduct.assoc k l l l).right_inv
    map_add' := fun x y => (TensorProduct.assoc k l l l).map_add x y
    map_smul' := fun r x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        induction a using TensorProduct.induction_on with
        | zero => simp
        | tmul a₁ a₂ =>
          change (TensorProduct.assoc k l l l) (((r • a₁) ⊗ₜ[k] a₂) ⊗ₜ[k] b) =
            r • (TensorProduct.assoc k l l l) ((a₁ ⊗ₜ[k] a₂) ⊗ₜ[k] b)
          rfl
        | add a₁ a₂ ha₁ ha₂ =>
          rw [TensorProduct.add_tmul, smul_add]
          change (TensorProduct.assoc k l l l) (r • (a₁ ⊗ₜ[k] b) + r • (a₂ ⊗ₜ[k] b)) =
            (RingHom.id l) r • (TensorProduct.assoc k l l l) (a₁ ⊗ₜ[k] b + a₂ ⊗ₜ[k] b)
          rw [LinearEquiv.map_add, LinearEquiv.map_add, ha₁, ha₂]
          simp [smul_add]
      | add x y hx hy =>
        rw [smul_add]
        change (TensorProduct.assoc k l l l) (r • x + r • y) =
          (RingHom.id l) r • (TensorProduct.assoc k l l l) (x + y)
        rw [LinearEquiv.map_add, LinearEquiv.map_add, hx, hy]
        simp [smul_add] }

private lemma exists_nonzero_annihilator_of_lt_top {G : Type*} [Fintype G] {l : Type*} [Field l]
    (W : Submodule l (G → l)) (hW : W ≠ ⊤) :
    ∃ c : G → l, c ≠ 0 ∧ ∀ x ∈ W, ∑ g : G, c g * x g = 0 := by
  classical
  let evalMap : (G → l) →ₗ[l] (W →ₗ[l] l) :=
    { toFun := fun c =>
        { toFun := fun x => ∑ g : G, c g * x.1 g
          map_add' := fun x y => by
            simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun r x => by
            simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun g _ => ?_
            ring }
      map_add' := fun c₁ c₂ => by
        ext x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply, add_mul,
          Finset.sum_add_distrib]
      map_smul' := fun r c => by
        ext x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        ring }
  have hfin_W : Module.finrank l W < Module.finrank l (G → l) := Submodule.finrank_lt hW
  have hfin_dual : Module.finrank l (W →ₗ[l] l) = Module.finrank l W := by
    rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
  have hker_pos : 0 < Module.finrank l (LinearMap.ker evalMap) := by
    have hsum := LinearMap.finrank_range_add_finrank_ker evalMap
    have hle : Module.finrank l (LinearMap.range evalMap) ≤ Module.finrank l (W →ₗ[l] l) :=
      Submodule.finrank_le _
    omega
  have hker_ne : LinearMap.ker evalMap ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨c, hc_ne, fun x hx => ?_⟩
  have h0 := LinearMap.congr_fun hc_mem ⟨x, hx⟩
  simpa [evalMap] using h0

private lemma card_galois_eq_finrank (k l : Type*) [Field k] [Field l] [Algebra k l]
    [FiniteDimensional k l] [IsGalois k l] :
    Fintype.card (l ≃ₐ[k] l) = Module.finrank k l := by
  rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]

private lemma galoisMapTwo_bijective (k l : Type*) [Field k] [Field l] [Algebra k l]
    [FiniteDimensional k l] [IsGalois k l] :
    Function.Bijective (galoisMapTwo k l) := by
  classical
  let b := Module.finBasis k l
  let b2 := b.baseChange l
  haveI : FiniteDimensional l (TensorProduct k l l) := Module.Finite.of_basis b2
  have hfin2 : Module.finrank l (TensorProduct k l l) = Module.finrank k l := by
    rw [Module.finrank_eq_card_basis b2, Fintype.card_fin]
  have hfinG : Module.finrank l ((l ≃ₐ[k] l) → l) = Module.finrank k l := by
    rw [Module.finrank_eq_card_basis (Pi.basisFun l (l ≃ₐ[k] l)), card_galois_eq_finrank]
  have hsurj : Function.Surjective (galoisMapTwo k l).toLinearMap := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨c, hc_ne, hc_van⟩ := exists_nonzero_annihilator_of_lt_top _ hne
    have hsum : ∀ x : l, ∑ σ : l ≃ₐ[k] l, c σ • σ x = 0 := fun x => by
      have hx : galoisMapTwo k l (1 ⊗ₜ[k] x) ∈ LinearMap.range (galoisMapTwo k l).toLinearMap :=
        ⟨1 ⊗ₜ[k] x, rfl⟩
      have hv := hc_van _ hx
      simpa [galoisMapTwo_tmul, smul_eq_mul] using hv
    have hli := linearIndependent_iff'.mp (galois_aut_linearIndependent k l) Finset.univ c
      (by ext x; simpa using hsum x)
    exact hc_ne (funext fun σ => hli σ (Finset.mem_univ σ))
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hfin2.trans hfinG.symm)).mpr
    hsurj |> fun hinj => ⟨hinj, hsurj⟩

private lemma galoisMapThree_bijective (k l : Type*) [Field k] [Field l] [Algebra k l]
    [FiniteDimensional k l] [IsGalois k l] :
    Function.Bijective (galoisMapThree k l) := by
  classical
  let b := Module.finBasis k l
  let b3 : Module.Basis (Fin (Module.finrank k l) × Fin (Module.finrank k l)) l
      (TensorProduct k (TensorProduct k l l) l) :=
    ((b.tensorProduct b).baseChange l).map (tensorThreeAssocL k l).symm
  haveI : FiniteDimensional l (TensorProduct k (TensorProduct k l l) l) :=
    Module.Finite.of_basis b3
  have hfin3 : Module.finrank l (TensorProduct k (TensorProduct k l l) l) =
      Module.finrank k l * Module.finrank k l := by
    rw [Module.finrank_eq_card_basis b3, Fintype.card_prod, Fintype.card_fin]
  have hfinG2 : Module.finrank l ((l ≃ₐ[k] l) × (l ≃ₐ[k] l) → l) =
      Module.finrank k l * Module.finrank k l := by
    rw [Module.finrank_eq_card_basis (Pi.basisFun l ((l ≃ₐ[k] l) × (l ≃ₐ[k] l))),
      Fintype.card_prod, card_galois_eq_finrank]
  have hsurj : Function.Surjective (galoisMapThree k l).toLinearMap := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨c, hc_ne, hc_van⟩ := exists_nonzero_annihilator_of_lt_top _ hne
    have hsum1 : ∀ (x y : l),
        ∑ σ : l ≃ₐ[k] l, (∑ τ : l ≃ₐ[k] l, c (σ, τ) * (σ * τ) y) • σ x = 0 := by
      intro x y
      have hxy : galoisMapThree k l ((1 ⊗ₜ[k] x) ⊗ₜ[k] y) ∈
          LinearMap.range (galoisMapThree k l).toLinearMap :=
        ⟨(1 ⊗ₜ[k] x) ⊗ₜ[k] y, rfl⟩
      have hv := hc_van _ hxy
      rw [Fintype.sum_prod_type] at hv
      rw [← hv]
      simp only [galoisMapThree_tmul, smul_eq_mul, Finset.sum_mul, AlgEquiv.mul_apply]
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
      ring
    have hmid : ∀ (σ : l ≃ₐ[k] l) (y : l), ∑ τ : l ≃ₐ[k] l, c (σ, τ) * (σ * τ) y = 0 := by
      intro σ y
      have hli := linearIndependent_iff'.mp (galois_aut_linearIndependent k l) Finset.univ
        (fun s => ∑ τ : l ≃ₐ[k] l, c (s, τ) * (s * τ) y)
        (by ext x; simpa using hsum1 x y)
      exact hli σ (Finset.mem_univ σ)
    have hzero : ∀ σ τ : l ≃ₐ[k] l, c (σ, τ) = 0 := by
      intro σ τ
      have hreindex : ∀ y : l, ∑ ρ : l ≃ₐ[k] l, c (σ, σ⁻¹ * ρ) • ρ y = 0 := by
        intro y
        have h1 : ∑ ρ : l ≃ₐ[k] l, c (σ, σ⁻¹ * ρ) • ρ y =
            ∑ τ' : l ≃ₐ[k] l, c (σ, τ') * (σ * τ') y := by
          refine Fintype.sum_equiv (Equiv.mulLeft σ⁻¹) _ _ fun ρ => ?_
          simp [smul_eq_mul]
        rw [h1, hmid σ y]
      have hli := linearIndependent_iff'.mp (galois_aut_linearIndependent k l) Finset.univ
        (fun ρ => c (σ, σ⁻¹ * ρ)) (by ext y; simpa using hreindex y)
      have hspec := hli (σ * τ) (Finset.mem_univ _)
      simpa using hspec
    exact hc_ne (funext fun p => hzero p.1 p.2)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hfin3.trans hfinG2.symm)).mpr
    hsurj |> fun hinj => ⟨hinj, hsurj⟩

end Part1

section Part2

@[simp]
private lemma cechHom_id_hom {C₀ C₁ C₂ : Type*}
    [Category C₀] [Category C₁] [Category C₂]
    (D : CechDiagram C₀ C₁ C₂) (X : CechObj D) :
    (𝟙 X : CechHom D X X).hom = 𝟙 X.obj := rfl

@[simp]
private lemma cechHom_comp_hom {C₀ C₁ C₂ : Type*}
    [Category C₀] [Category C₁] [Category C₂]
    (D : CechDiagram C₀ C₁ C₂) {X Y Z : CechObj D} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

@[simp]
private lemma pseudoConeHom_id_natTrans {C₀ C₁ C₂ : Type*}
    [Category C₀] [Category C₁] [Category C₂]
    (D : CechDiagram C₀ C₁ C₂) (T : Type*) [Category T] (P : PseudoConeObj D T) :
    (𝟙 P : PseudoConeHom D T P P).natTrans = 𝟙 P.functor := rfl

@[simp]
private lemma pseudoConeHom_comp_natTrans {C₀ C₁ C₂ : Type*}
    [Category C₀] [Category C₁] [Category C₂]
    (D : CechDiagram C₀ C₁ C₂) (T : Type*) [Category T] {P Q R : PseudoConeObj D T}
    (α : P ⟶ Q) (β : Q ⟶ R) :
    (α ≫ β).natTrans = α.natTrans ≫ β.natTrans := rfl

private def pseudoConeInvFunctor {C₀ C₁ C₂ : Type*}
    [Category C₀] [Category C₁] [Category C₂]
    (D : CechDiagram C₀ C₁ C₂) (T : Type*) [Category T] :
    PseudoConeObj D T ⥤ (T ⥤ CechObj D) where
  obj P :=
    { obj := fun t =>
        { obj := P.functor.obj t
          iso := P.natIso.app t
          cocycle := P.cocycle t }
      map := fun {t₁ t₂} u =>
        { hom := P.functor.map u
          comm := by
            have h := P.natIso.hom.naturality u
            simpa using h.symm }
      map_id := fun _ => by apply cechHom_ext; simp
      map_comp := fun _ _ => by apply cechHom_ext; simp }
  map {P Q} α :=
    { app := fun t =>
        { hom := α.natTrans.app t
          comm := α.comm t }
      naturality := fun _ _ u => by
        apply cechHom_ext
        exact α.natTrans.naturality u }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

private def pseudoConeEquiv {C₀ C₁ C₂ : Type*}
    [Category C₀] [Category C₁] [Category C₂]
    (D : CechDiagram C₀ C₁ C₂) (T : Type*) [Category T] :
    (T ⥤ CechObj D) ≌ PseudoConeObj D T :=
  CategoryTheory.Equivalence.mk (pseudoConeEquivFunctor D T) (pseudoConeInvFunctor D T)
    (NatIso.ofComponents
      (fun F => NatIso.ofComponents
        (fun t =>
          { hom := ⟨𝟙 (F.obj t).obj, by dsimp [pseudoConeEquivFunctor, pseudoConeInvFunctor]; simp⟩
            inv := ⟨𝟙 (F.obj t).obj, by dsimp [pseudoConeEquivFunctor, pseudoConeInvFunctor]; simp⟩
            hom_inv_id := by apply cechHom_ext; dsimp [pseudoConeEquivFunctor, pseudoConeInvFunctor]; simp
            inv_hom_id := by apply cechHom_ext; dsimp [pseudoConeEquivFunctor, pseudoConeInvFunctor]; simp })
        (fun u => by apply cechHom_ext; simp [pseudoConeEquivFunctor, pseudoConeInvFunctor]))
      (fun η => by
        apply CategoryTheory.NatTrans.ext
        funext t
        apply cechHom_ext
        dsimp [pseudoConeEquivFunctor, pseudoConeInvFunctor]
        change (η.app t).hom ≫ 𝟙 _ = 𝟙 _ ≫ (η.app t).hom
        simp))
    (NatIso.ofComponents
      (fun P =>
        { hom := ⟨𝟙 P.functor, fun _ => by simp [pseudoConeEquivFunctor, pseudoConeInvFunctor]⟩
          inv := ⟨𝟙 P.functor, fun _ => by simp [pseudoConeEquivFunctor, pseudoConeInvFunctor]⟩
          hom_inv_id := by
            apply pseudoConeHom_ext; ext t
            change 𝟙 (P.functor.obj t) ≫ 𝟙 (P.functor.obj t) = 𝟙 _
            simp
          inv_hom_id := by
            apply pseudoConeHom_ext; ext t
            change 𝟙 (P.functor.obj t) ≫ 𝟙 (P.functor.obj t) = 𝟙 _
            simp })
      (fun α => by
        apply pseudoConeHom_ext
        ext t
        dsimp [pseudoConeEquivFunctor, pseudoConeInvFunctor]
        simp))

end Part2

section Part3

@[simp]
private lemma hfpHom_id_hom {G C : Type*} [Group G] [Category C] {A : StrictCatAction G C}
    (X : HfpObj A) :
    (𝟙 X : HfpHom X X).hom = 𝟙 X.obj := rfl

@[simp]
private lemma hfpHom_comp_hom {G C : Type*} [Group G] [Category C] {A : StrictCatAction G C}
    {X Y Z : HfpObj A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

private lemma strictAct_mul_cancel_left' {C : Type*} [Category C] :
    ∀ {F₁ F₂ : C ⥤ C} (e : F₁ = F₂) (X : C) {Y : C} (k : F₁.obj X ⟶ Y),
      (eqToIso e).hom.app X ≫ ((eqToIso e.symm).hom.app X ≫ k) = k := by
  intro F₁ F₂ e X Y k
  subst e
  simp

private lemma strictAct_mul_cancel_right' {C : Type*} [Category C] :
    ∀ {F₁ F₂ : C ⥤ C} (e : F₁ = F₂) (X : C) {Y : C} (k : F₂.obj X ⟶ Y),
      (eqToIso e.symm).hom.app X ≫ ((eqToIso e).hom.app X ≫ k) = k := by
  intro F₁ F₂ e X Y k
  subst e
  simp

private def cechToHfp {G C : Type*} [Group G] [Category C] (A : StrictCatAction G C) :
    CechObj (galoisCechDiagram A) ⥤ HfpObj A where
  obj X :=
    { obj := X.obj
      iso := fun g =>
        { hom := X.iso.hom g
          inv := X.iso.inv g
          hom_inv_id := congrFun X.iso.hom_inv_id g
          inv_hom_id := congrFun X.iso.inv_hom_id g }
      cocycle := fun g h => by
        have hc := congrFun X.cocycle (g, h)
        dsimp only [galoisCechDiagram, Pi.isoMk, NatIso.ofComponents] at hc
        change (eqToIso (A.act_mul g h).symm).hom.app X.obj ≫ X.iso.hom (g * h) ≫ 𝟙 X.obj =
          (A.act g).map (X.iso.hom h) ≫ 𝟙 ((A.act g).obj X.obj) ≫ X.iso.hom g at hc
        erw [Category.comp_id, Category.id_comp] at hc
        have h1 : (eqToIso (A.act_mul g h)).hom.app X.obj ≫
            ((eqToIso (A.act_mul g h).symm).hom.app X.obj ≫ X.iso.hom (g * h)) =
            X.iso.hom (g * h) :=
          strictAct_mul_cancel_left' (A.act_mul g h) X.obj (X.iso.hom (g * h))
        dsimp only
        exact h1.symm.trans (congrArg ((eqToIso (A.act_mul g h)).hom.app X.obj ≫ ·) hc) }
  map f :=
    { hom := f.hom
      comm := fun g => congrFun f.comm g }
  map_id _ := by apply hfpHom_ext; rfl
  map_comp _ _ := by apply hfpHom_ext; rfl

private def hfpToCech {G C : Type*} [Group G] [Category C] (A : StrictCatAction G C) :
    HfpObj A ⥤ CechObj (galoisCechDiagram A) where
  obj X :=
    { obj := X.obj
      iso := Pi.isoMk X.iso
      cocycle := by
        ext ⟨g, h⟩
        dsimp only [galoisCechDiagram, Pi.isoMk, NatIso.ofComponents]
        change (eqToIso (A.act_mul g h).symm).hom.app X.obj ≫ (X.iso (g * h)).hom ≫ 𝟙 X.obj =
          (A.act g).map (X.iso h).hom ≫ 𝟙 ((A.act g).obj X.obj) ≫ (X.iso g).hom
        rw [Category.comp_id, Category.id_comp, X.cocycle g h]
        exact strictAct_mul_cancel_right' (A.act_mul g h) X.obj _ }
  map f :=
    { hom := f.hom
      comm := by ext g; exact f.comm g }
  map_id _ := by apply cechHom_ext; rfl
  map_comp _ _ := by apply cechHom_ext; rfl

private def galoisCechEquiv {G C : Type*} [Group G] [Category C] (A : StrictCatAction G C) :
    CechObj (galoisCechDiagram A) ≌ HfpObj A :=
  CategoryTheory.Equivalence.mk (cechToHfp A) (hfpToCech A)
    (NatIso.ofComponents
      (fun X =>
        { hom := ⟨𝟙 X.obj, by ext g; dsimp [cechToHfp, hfpToCech]; simp; rfl⟩
          inv := ⟨𝟙 X.obj, by ext g; dsimp [cechToHfp, hfpToCech]; simp; rfl⟩
          hom_inv_id := by apply cechHom_ext; dsimp [cechToHfp, hfpToCech]; exact Category.comp_id _
          inv_hom_id := by apply cechHom_ext; dsimp [cechToHfp, hfpToCech]; exact Category.comp_id _ })
      (fun f => by apply cechHom_ext; dsimp [cechToHfp, hfpToCech]; simp))
    (NatIso.ofComponents
      (fun X =>
        { hom := ⟨𝟙 X.obj, fun g => by
            dsimp [cechToHfp, hfpToCech, Pi.isoMk]
            erw [Category.comp_id, (A.act g).map_id, Category.id_comp]⟩
          inv := ⟨𝟙 X.obj, fun g => by
            dsimp [cechToHfp, hfpToCech, Pi.isoMk]
            erw [Category.comp_id, (A.act g).map_id, Category.id_comp]⟩
          hom_inv_id := by apply hfpHom_ext; dsimp [cechToHfp, hfpToCech]; exact Category.comp_id _
          inv_hom_id := by apply hfpHom_ext; dsimp [cechToHfp, hfpToCech]; exact Category.comp_id _ })
      (fun f => by apply hfpHom_ext; dsimp [cechToHfp, hfpToCech]; simp))

end Part3

section Part4

private lemma conjAe_apply_star (z : ℂ) : Complex.conjAe z = star z :=
  rfl

private lemma bmu2_natIso_val {F G : BMu2 ℂ ⥤ BMu2 ℂ} (h : F = G) (x : BMu2 ℂ) :
    ((eqToIso h).hom.app x).val = 1 := by
  subst h
  rfl

private lemma bmu2_hfp_cocycle_eq (X : HfpObj bmu2Action) {g h k : ℂ ≃ₐ[ℝ] ℂ} (e : g * h = k) :
    (X.iso k).hom.val =
      (X.iso g).hom.val * Units.map g.toRingHom.toMonoidHom (X.iso h).hom.val := by
  subst e
  have hc := congrArg BMu2Hom.val (X.cocycle g h)
  rw [bmu2Hom_comp_val, bmu2Hom_comp_val, bmu2_natIso_val] at hc
  simpa [bmu2Action, bmu2Map] using hc

private lemma complex_galois_dichotomy (σ : ℂ ≃ₐ[ℝ] ℂ) :
    σ = 1 ∨ σ = Complex.conjAe := by
  have hsq : σ Complex.I ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hfac : (σ Complex.I - Complex.I) * (σ Complex.I + Complex.I) = 0 := by
    linear_combination hsq - Complex.I_sq
  rcases mul_eq_zero.mp hfac with hpos | hneg
  · left
    refine AlgEquiv.ext fun z => Complex.ext ?_ ?_
    · have hz := Complex.re_add_im z
      have hs : σ z = σ (algebraMap ℝ ℂ z.re + algebraMap ℝ ℂ z.im * Complex.I) :=
        congrArg σ hz.symm
      rw [map_add, map_mul, σ.commutes, σ.commutes, sub_eq_zero.mp hpos] at hs
      simpa using congrArg Complex.re hs
    · have hz := Complex.re_add_im z
      have hs : σ z = σ (algebraMap ℝ ℂ z.re + algebraMap ℝ ℂ z.im * Complex.I) :=
        congrArg σ hz.symm
      rw [map_add, map_mul, σ.commutes, σ.commutes, sub_eq_zero.mp hpos] at hs
      simpa using congrArg Complex.im hs
  · right
    refine AlgEquiv.ext fun z => Complex.ext ?_ ?_
    · have hz := Complex.re_add_im z
      have hs : σ z = σ (algebraMap ℝ ℂ z.re + algebraMap ℝ ℂ z.im * Complex.I) :=
        congrArg σ hz.symm
      rw [map_add, map_mul, σ.commutes, σ.commutes, add_eq_zero_iff_eq_neg.mp hneg] at hs
      simpa [conjAe_apply_star] using congrArg Complex.re hs
    · have hz := Complex.re_add_im z
      have hs : σ z = σ (algebraMap ℝ ℂ z.re + algebraMap ℝ ℂ z.im * Complex.I) :=
        congrArg σ hz.symm
      rw [map_add, map_mul, σ.commutes, σ.commutes, add_eq_zero_iff_eq_neg.mp hneg] at hs
      simpa [conjAe_apply_star] using congrArg Complex.im hs

private lemma hfp_iso_one_eq_one (X : HfpObj bmu2Action) :
    (X.iso 1).hom.val = 1 := by
  have hc := bmu2_hfp_cocycle_eq X (mul_one (1 : ℂ ≃ₐ[ℝ] ℂ))
  have h1 : Units.map (1 : ℂ ≃ₐ[ℝ] ℂ).toRingHom.toMonoidHom (X.iso 1).hom.val = (X.iso 1).hom.val := by
    ext; rfl
  rw [h1] at hc
  have hc' : (X.iso 1).hom.val * 1 = (X.iso 1).hom.val * (X.iso 1).hom.val := by
    simpa [mul_one] using hc
  exact (mul_left_cancel hc').symm

private lemma bmu2Pullback_faithful : bmu2Pullback.Faithful where
  map_injective {r₁ r₂} a b h := by
    apply bmu2Hom_ext
    apply Units.ext
    have hval := congrArg (fun x => ((x.hom.val : ℂ))) h
    exact Complex.ofReal_injective hval

private lemma bmu2Pullback_full : bmu2Pullback.Full where
  map_surjective {r₁ r₂} f := by
    have hcomm := congrArg (Units.val ∘ BMu2Hom.val) (f.comm Complex.conjAe)
    simp only [Function.comp_apply, bmu2Pullback, bmu2Action, bmu2Map, bmu2Hom_comp_val,
      Units.val_mul, Units.coe_map] at hcomm
    have him : (f.hom.val : ℂ).im = 0 := by
      have hc : (f.hom.val : ℂ) = star (f.hom.val : ℂ) := by
        simpa [conjAe_apply_star] using hcomm
      have him2 := congrArg Complex.im hc
      simp only [Complex.star_def, Complex.conj_im] at him2
      linarith
    have hre_ne : (f.hom.val : ℂ).re ≠ 0 := by
      intro h0
      apply Units.ne_zero f.hom.val
      exact Complex.ext h0 him
    let a₀ : ℝˣ := Units.mk0 (f.hom.val : ℂ).re hre_ne
    have ha₀_sq : a₀ ^ 2 * r₁.val = r₂.val := by
      apply Units.ext
      apply Complex.ofReal_injective
      have hsq := congrArg (fun u : ℂˣ => (u : ℂ)) f.hom.sq_mul
      have ha_eq : ((a₀ : ℝ) : ℂ) = (f.hom.val : ℂ) := Complex.ext rfl him.symm
      have hC : ((a₀ : ℝ) : ℂ) ^ 2 * ((r₁.val : ℝ) : ℂ) = ((r₂.val : ℝ) : ℂ) := by
        calc ((a₀ : ℝ) : ℂ) ^ 2 * ((r₁.val : ℝ) : ℂ)
            = (f.hom.val : ℂ) ^ 2 * ((r₁.val : ℝ) : ℂ) := by rw [ha_eq]
          _ = ((r₂.val : ℝ) : ℂ) := by simpa [bmu2Pullback, bmu2Map] using hsq
      simpa using hC
    refine ⟨⟨a₀, ha₀_sq⟩, ?_⟩
    apply hfpHom_ext
    apply bmu2Hom_ext
    apply Units.ext
    exact Complex.ext rfl him.symm

private lemma bmu2Pullback_essSurj : bmu2Pullback.EssSurj where
  mem_essImage X := by
    let c : ℂˣ := (X.iso Complex.conjAe).hom.val
    have h1 : Complex.conjAe * Complex.conjAe = 1 := by
      ext z <;> simp [conjAe_apply_star]
    have hcoc := bmu2_hfp_cocycle_eq X h1
    rw [hfp_iso_one_eq_one X] at hcoc
    have hc_norm : star (c : ℂ) * (c : ℂ) = 1 := by
      have h0 : (1 : ℂ) = (c : ℂ) * star (c : ℂ) := by
        simpa [c, conjAe_apply_star] using congrArg (fun u : ℂˣ => (u : ℂ)) hcoc
      simpa [mul_comm] using h0.symm
    have hex_b : ∃ b : ℂˣ, (b : ℂ) = star (b : ℂ) * (c : ℂ) := by
      by_cases hc1 : (c : ℂ) = -1
      · refine ⟨Units.mk0 Complex.I Complex.I_ne_zero, ?_⟩
        rw [hc1]
        simp [Complex.star_def]
      · have hne : (1 + (c : ℂ)) ≠ 0 := fun h0 => hc1 (by linear_combination h0)
        refine ⟨Units.mk0 (1 + (c : ℂ)) hne, ?_⟩
        have hmul : (star (c : ℂ) + 1) * (c : ℂ) = 1 + (c : ℂ) := by
          calc (star (c : ℂ) + 1) * (c : ℂ) = star (c : ℂ) * (c : ℂ) + (c : ℂ) := by ring
          _ = 1 + (c : ℂ) := by rw [hc_norm]
        simpa [Complex.star_def, add_comm] using hmul.symm
    rcases hex_b with ⟨b, hb⟩
    let rC : ℂˣ := b⁻¹ ^ 2 * X.obj.val
    have hrC_conj : star (rC : ℂ) = (rC : ℂ) := by
      have hsq : c ^ 2 * Units.map Complex.conjAe.toRingHom.toMonoidHom X.obj.val = X.obj.val :=
        (X.iso Complex.conjAe).hom.sq_mul
      have hsqC : (c : ℂ) ^ 2 * star (X.obj.val : ℂ) = (X.obj.val : ℂ) := by
        simpa [conjAe_apply_star] using congrArg (fun u : ℂˣ => (u : ℂ)) hsq
      have hb_inv : (b : ℂ)⁻¹ * (c : ℂ) = (star (b : ℂ))⁻¹ := by
        have hb_ne : (b : ℂ) ≠ 0 := Units.ne_zero b
        have hsb_ne : star (b : ℂ) ≠ 0 := star_ne_zero.mpr hb_ne
        calc (b : ℂ)⁻¹ * (c : ℂ)
            = (b : ℂ)⁻¹ * ((star (b : ℂ))⁻¹ * (star (b : ℂ) * (c : ℂ))) := by
                have hcan : (star (b : ℂ))⁻¹ * (star (b : ℂ) * (c : ℂ)) = (c : ℂ) := by
                  rw [← mul_assoc, inv_mul_cancel₀ hsb_ne, one_mul]
                rw [hcan]
          _ = (b : ℂ)⁻¹ * ((star (b : ℂ))⁻¹ * (b : ℂ)) := by rw [← hb]
          _ = (star (b : ℂ))⁻¹ * ((b : ℂ)⁻¹ * (b : ℂ)) := by ring
          _ = (star (b : ℂ))⁻¹ := by rw [inv_mul_cancel₀ hb_ne, mul_one]
      have hcalc : star (rC : ℂ) = ((star (b : ℂ))⁻¹) ^ 2 * star (X.obj.val : ℂ) := by
        simp [rC]
      rw [hcalc, ← hb_inv]
      calc ((b : ℂ)⁻¹ * (c : ℂ)) ^ 2 * star (X.obj.val : ℂ)
          = ((b : ℂ)⁻¹) ^ 2 * ((c : ℂ) ^ 2 * star (X.obj.val : ℂ)) := by ring
        _ = ((b : ℂ)⁻¹) ^ 2 * (X.obj.val : ℂ) := by rw [hsqC]
        _ = (rC : ℂ) := by simp [rC]
    have hr_im : (rC : ℂ).im = 0 := by
      have him2 := congrArg Complex.im hrC_conj
      simp only [Complex.star_def, Complex.conj_im] at him2
      linarith
    have hr_re_ne : (rC : ℂ).re ≠ 0 := fun h0 => Units.ne_zero rC (Complex.ext h0 hr_im)
    let r : BMu2 ℝ := ⟨Units.mk0 (rC : ℂ).re hr_re_ne⟩
    have hr_eq : (bmu2Map (algebraMap ℝ ℂ)).obj r = ⟨rC⟩ := by
      apply congrArg BMu2.mk
      apply Units.ext
      exact Complex.ext rfl hr_im.symm
    have hb_sq : b ^ 2 * ((bmu2Map (algebraMap ℝ ℂ)).obj r).val = X.obj.val := by
      rw [hr_eq]
      simp [rC, ← mul_assoc]
    have hb_comm : ∀ σ : ℂ ≃ₐ[ℝ] ℂ,
        b * ((bmu2Pullback.obj r).iso σ).hom.val =
          (X.iso σ).hom.val * Units.map σ.toRingHom.toMonoidHom b := by
      intro σ
      rcases complex_galois_dichotomy σ with rfl | rfl
      · apply Units.ext
        rw [hfp_iso_one_eq_one X]
        simp [bmu2Pullback]
      · apply Units.ext
        simpa [bmu2Pullback, c, conjAe_apply_star, mul_comm] using hb
    let hb_hom : bmu2Pullback.obj r ⟶ X :=
      ⟨⟨b, hb_sq⟩, fun σ => bmu2Hom_ext (hb_comm σ)⟩
    have hb_inv_sq : b⁻¹ ^ 2 * X.obj.val = ((bmu2Map (algebraMap ℝ ℂ)).obj r).val := by
      rw [hr_eq]
    have hb_inv_comm : ∀ σ : ℂ ≃ₐ[ℝ] ℂ,
        b⁻¹ * (X.iso σ).hom.val =
          ((bmu2Pullback.obj r).iso σ).hom.val * Units.map σ.toRingHom.toMonoidHom b⁻¹ := by
      intro σ
      have hc0 := hb_comm σ
      apply Units.ext
      have h0 : (b : ℂ) = ((X.iso σ).hom.val : ℂ) * σ (b : ℂ) := by
        simpa [bmu2Pullback] using congrArg (fun u : ℂˣ => (u : ℂ)) hc0
      have h1 : (b : ℂ) ≠ 0 := Units.ne_zero b
      have h2 : σ (b : ℂ) ≠ 0 := (map_ne_zero_iff σ (AlgEquiv.injective σ)).mpr h1
      rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mul, Units.coe_map]
      simp only [bmu2Pullback, Units.val_one, one_mul, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe,
        Units.val_inv_eq_inv_val]
      rw [map_inv₀]
      calc (b : ℂ)⁻¹ * ((X.iso σ).hom.val : ℂ)
          = (b : ℂ)⁻¹ * (((X.iso σ).hom.val : ℂ) * σ (b : ℂ)) * (σ (b : ℂ))⁻¹ := by
              rw [mul_assoc, mul_assoc, mul_inv_cancel₀ h2, mul_one]
        _ = (b : ℂ)⁻¹ * (b : ℂ) * (σ (b : ℂ))⁻¹ := by rw [← h0]
        _ = (σ (b : ℂ))⁻¹ := by rw [inv_mul_cancel₀ h1, one_mul]
    refine ⟨r, ⟨{
      hom := hb_hom
      inv := ⟨⟨b⁻¹, hb_inv_sq⟩, fun σ => bmu2Hom_ext (hb_inv_comm σ)⟩
      hom_inv_id := by
        apply hfpHom_ext; apply bmu2Hom_ext
        dsimp [hb_hom]
        exact inv_mul_cancel b
      inv_hom_id := by
        apply hfpHom_ext; apply bmu2Hom_ext
        dsimp [hb_hom]
        exact mul_inv_cancel b }⟩⟩

private lemma bmu2PiFunctor_isEquivalence (ι A : Type*) [CommRing A] :
    (bmu2PiFunctor ι A).IsEquivalence := by
  let invF : (ι → BMu2 A) ⥤ BMu2 (ι → A) :=
    { obj := fun u =>
        ⟨⟨fun i => (u i).val.val, fun i => (u i).val.inv,
          funext fun i => (u i).val.val_inv, funext fun i => (u i).val.inv_val⟩⟩
      map := fun {u v} a =>
        ⟨⟨fun i => (a i).val.val, fun i => (a i).val.inv,
          funext fun i => (a i).val.val_inv, funext fun i => (a i).val.inv_val⟩,
          by ext i; simpa using congrArg (fun x : Aˣ => (x : A)) (a i).sq_mul⟩
      map_id := fun _ => by apply bmu2Hom_ext; apply Units.ext; rfl
      map_comp := fun _ _ => by apply bmu2Hom_ext; apply Units.ext; rfl }
  exact (CategoryTheory.Equivalence.mk (bmu2PiFunctor ι A) invF
    (NatIso.ofComponents
      (fun u =>
        { hom := ⟨1, by ext; simp; rfl⟩
          inv := ⟨1, by ext; simp; rfl⟩
          hom_inv_id := by apply bmu2Hom_ext; simp
          inv_hom_id := by apply bmu2Hom_ext; simp })
      (fun _ => by apply bmu2Hom_ext; apply Units.ext; funext i; simp [invF, bmu2PiFunctor]))
    (NatIso.ofComponents
      (fun u => Pi.isoMk fun i =>
        { hom := ⟨1, by ext; simp; rfl⟩
          inv := ⟨1, by ext; simp; rfl⟩
          hom_inv_id := by apply bmu2Hom_ext; simp
          inv_hom_id := by apply bmu2Hom_ext; simp })
      (fun _ => by funext i; apply bmu2Hom_ext; apply Units.ext; simp [invF, bmu2PiFunctor]))).isEquivalence_functor

private lemma bmu2_complex_connected (u v : BMu2 ℂ) : Nonempty (u ≅ v) := by
  let q : ℂ := (v.val : ℂ) / (u.val : ℂ)
  have hq : q ≠ 0 := div_ne_zero (Units.ne_zero v.val) (Units.ne_zero u.val)
  let aC : ℂ := Complex.exp (Complex.log q / 2)
  have haC_ne : aC ≠ 0 := Complex.exp_ne_zero _
  have haC_sq : aC ^ 2 = q := by
    dsimp [aC]
    rw [← Complex.exp_nat_mul]
    have hmul : (2 : ℂ) * (Complex.log q / 2) = Complex.log q := by ring
    simpa [hmul] using Complex.exp_log hq
  let a : ℂˣ := Units.mk0 aC haC_ne
  have ha_sq : a ^ 2 * u.val = v.val := by
    apply Units.ext
    change aC ^ 2 * (u.val : ℂ) = (v.val : ℂ)
    rw [haC_sq, div_mul_cancel₀ _ (Units.ne_zero u.val)]
  let aInv : ℂˣ := a⁻¹
  have haInv_sq : aInv ^ 2 * v.val = u.val := by
    rw [← ha_sq, inv_pow, ← mul_assoc, inv_mul_cancel, one_mul]
  exact ⟨{
    hom := ⟨a, ha_sq⟩
    inv := ⟨aInv, haInv_sq⟩
    hom_inv_id := by apply bmu2Hom_ext; simp [aInv]
    inv_hom_id := by apply bmu2Hom_ext; simp [aInv] }⟩

private lemma bmu2_not_iso_real :
    IsEmpty (bmu2Pullback.obj ⟨1⟩ ≅ bmu2Pullback.obj ⟨-1⟩) := by
  refine ⟨fun e => ?_⟩
  have hcomm := congrArg (Units.val ∘ BMu2Hom.val) (e.hom.comm Complex.conjAe)
  simp only [Function.comp_apply, bmu2Pullback, bmu2Action, bmu2Map, bmu2Hom_comp_val,
    Units.val_mul, Units.coe_map] at hcomm
  have him : (e.hom.hom.val : ℂ).im = 0 := by
    have hc : (e.hom.hom.val : ℂ) = star (e.hom.hom.val : ℂ) := by
      simpa [conjAe_apply_star] using hcomm
    have him2 := congrArg Complex.im hc
    simp only [Complex.star_def, Complex.conj_im] at him2
    linarith
  have hsq := congrArg (fun u : ℂˣ => (u : ℂ)) e.hom.hom.sq_mul
  simp only [bmu2Pullback, bmu2Map, Units.val_pow_eq_pow_val, Units.coe_map, Units.val_one,
    Units.val_neg, map_one, mul_one] at hsq
  have hre : (e.hom.hom.val : ℂ).re ^ 2 = -1 := by
    have hz : (e.hom.hom.val : ℂ) = ((e.hom.hom.val : ℂ).re : ℂ) := Complex.ext rfl him
    rw [hz] at hsq
    have hre0 := congrArg Complex.re hsq
    simpa [← Complex.ofReal_pow, Complex.ofReal_re] using hre0
  have hnn : 0 ≤ (e.hom.hom.val : ℂ).re ^ 2 := sq_nonneg _
  linarith

end Part4

section Part5

open Classical in
private noncomputable def z2TwistIso : (ℂ ≃ₐ[ℝ] ℂ) → Multiplicative (ZMod 2) :=
  fun σ => if σ = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2)

private lemma z2TwistIso_mul (σ τ : ℂ ≃ₐ[ℝ] ℂ) :
    z2TwistIso (σ * τ) = z2TwistIso σ * z2TwistIso τ := by
  have hne : Complex.conjAe ≠ (1 : ℂ ≃ₐ[ℝ] ℂ) := by
    intro h
    have hi := congrArg (fun f : ℂ ≃ₐ[ℝ] ℂ => (f Complex.I).im) h
    simp [conjAe_apply_star] at hi
    linarith
  rcases complex_galois_dichotomy σ with rfl | rfl <;>
    rcases complex_galois_dichotomy τ with rfl | rfl
  · simp [z2TwistIso]
  · simp [z2TwistIso, if_neg hne]
    exact fun h => absurd h hne
  · simp [z2TwistIso, if_neg hne]
    exact fun h => absurd h hne
  · have hcc : Complex.conjAe * Complex.conjAe = 1 := by
      ext z <;> simp [conjAe_apply_star]
    rw [hcc]
    simp only [z2TwistIso, ↓reduceIte, if_neg hne]
    rfl

private lemma trivial_act_eqToIso_id {G C : Type*} [Group G] [Category C]
    (σ τ : G) (x : C) :
    (eqToIso ((trivialCatAction G C).act_mul σ τ)).hom.app x = 𝟙 x := by
  have e : ((trivialCatAction G C).act_mul σ τ) = rfl := rfl
  rw [e]
  rfl

end Part5

end OMA.P_mo_373013

open OMA.S_mo_373013 OMA.P_mo_373013 CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_373013.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k l _ _ _ _ _
    exact ⟨galoisMapTwo_bijective k l, galoisMapThree_bijective k l,
      galoisMapTwo_comp_cech0 k l, galoisMapTwo_comp_cech1 k l,
      galoisMapThree_comp_cechThree0 k l, galoisMapThree_comp_cechThree1 k l,
      galoisMapThree_comp_cechThree2 k l⟩
  · intro C₀ C₁ C₂ _ _ _ D T _
    exact (pseudoConeEquiv D T).isEquivalence_functor
  · intro G C _ _ A
    exact ⟨galoisCechEquiv A⟩
  · haveI : bmu2Pullback.Faithful := bmu2Pullback_faithful
    haveI : bmu2Pullback.Full := bmu2Pullback_full
    haveI : bmu2Pullback.EssSurj := bmu2Pullback_essSurj
    let invObj (X : HfpObj bmu2Action) : BMu2 ℝ :=
      Classical.choose (bmu2Pullback_essSurj.mem_essImage X)
    let invIso (X : HfpObj bmu2Action) : bmu2Pullback.obj (invObj X) ≅ X :=
      Classical.choice (Classical.choose_spec (bmu2Pullback_essSurj.mem_essImage X))
    let invF : HfpObj bmu2Action ⥤ BMu2 ℝ :=
      { obj := invObj
        map := fun {X Y} f => bmu2Pullback.preimage ((invIso X).hom ≫ f ≫ (invIso Y).inv)
        map_id := fun X => bmu2Pullback.map_injective (by simp)
        map_comp := fun {X Y Z} f g => bmu2Pullback.map_injective (by simp) }
    have hpb : bmu2Pullback.IsEquivalence :=
      (CategoryTheory.Equivalence.mk bmu2Pullback invF
        (NatIso.ofComponents
          (fun r => bmu2Pullback.preimageIso (invIso (bmu2Pullback.obj r)).symm)
          (fun {r₁ r₂} a => bmu2Pullback.map_injective (by simp [invF])))
        (NatIso.ofComponents invIso (fun {X Y} f => by simp [invF]))).isEquivalence_functor
    refine ⟨hpb, ?_, bmu2_complex_connected, ?_, ?_, ?_, ?_, ?_⟩
    · intro ι A _
      exact bmu2PiFunctor_isEquivalence ι A
    · intro σ
      apply congrArg BMu2.mk
      apply Units.ext
      change σ 1 = 1
      exact map_one σ
    · intro hfull
      let X := bmu2Pullback.obj ⟨1⟩
      let Y := bmu2Pullback.obj ⟨-1⟩
      have ha_sq : (Units.mk0 Complex.I Complex.I_ne_zero) ^ 2 *
          ((hfpForget bmu2Action).obj X).val = ((hfpForget bmu2Action).obj Y).val := by
        ext
        simp [X, Y, hfpForget, bmu2Pullback, bmu2Map]
      let fC : (hfpForget bmu2Action).obj X ⟶ (hfpForget bmu2Action).obj Y :=
        ⟨Units.mk0 Complex.I Complex.I_ne_zero, ha_sq⟩
      obtain ⟨f, hf⟩ := hfull.map_surjective fC
      have hcomm := congrArg (Units.val ∘ BMu2Hom.val) (f.comm Complex.conjAe)
      simp only [Function.comp_apply, X, Y, bmu2Pullback, bmu2Action, bmu2Map, bmu2Hom_comp_val,
        Units.val_mul, Units.coe_map] at hcomm
      change f.hom = fC at hf
      have hfI : (f.hom.val : ℂ) = Complex.I :=
        congrArg (fun g : BMu2Hom _ _ => (g.val : ℂ)) hf
      rw [hfI] at hcomm
      have him := congrArg Complex.im hcomm
      simp [conjAe_apply_star] at him
      linarith
    · refine ⟨bmu2Pullback.obj ⟨1⟩, bmu2Pullback.obj ⟨-1⟩, ?_, bmu2_not_iso_real⟩
      exact bmu2_complex_connected _ _
    · refine ⟨fun E => ?_⟩
      let X := bmu2Pullback.obj ⟨1⟩
      let Y := bmu2Pullback.obj ⟨-1⟩
      obtain ⟨eC⟩ := bmu2_complex_connected (E.functor.obj X).1 (E.functor.obj Y).1
      let eSub : E.functor.obj X ≅ E.functor.obj Y :=
        { hom := eC.hom
          inv := eC.inv
          hom_inv_id := eC.hom_inv_id
          inv_hom_id := eC.inv_hom_id }
      exact bmu2_not_iso_real.false (E.functor.preimageIso eSub)
    · refine ⟨fun E => ?_⟩
      let X := bmu2Pullback.obj ⟨1⟩
      let Y := bmu2Pullback.obj ⟨-1⟩
      obtain ⟨eC⟩ := bmu2_complex_connected (E.functor.obj X).1 (E.functor.obj Y).1
      let eSub : E.functor.obj X ≅ E.functor.obj Y :=
        { hom := eC.hom
          inv := eC.inv
          hom_inv_id := eC.hom_inv_id
          inv_hom_id := eC.inv_hom_id }
      exact bmu2_not_iso_real.false (E.functor.preimageIso eSub)
  · intro S _ ι hinj
    refine ⟨fun E => ?_⟩
    let G := ℂ ≃ₐ[ℝ] ℂ
    let C := SingleObj (Multiplicative (ZMod 2))
    let X₀ : HfpObj (trivialCatAction G C) :=
      { obj := SingleObj.star _
        iso := fun _ => Iso.refl _
        cocycle := fun σ τ => by
          rw [trivial_act_eqToIso_id]
          simp [trivialCatAction] }
    let mkIso : Multiplicative (ZMod 2) → (SingleObj.star (Multiplicative (ZMod 2)) ≅
        SingleObj.star (Multiplicative (ZMod 2))) := fun m =>
      { hom := m
        inv := m⁻¹
        hom_inv_id := by
          change m⁻¹ * m = 1
          exact inv_mul_cancel m
        inv_hom_id := by
          change m * m⁻¹ = 1
          exact mul_inv_cancel m }
    let X₁ : HfpObj (trivialCatAction G C) :=
      { obj := SingleObj.star _
        iso := fun σ => mkIso (z2TwistIso σ)
        cocycle := fun σ τ => by
          rw [trivial_act_eqToIso_id]
          change z2TwistIso (σ * τ) = (z2TwistIso σ * z2TwistIso τ) * 1
          rw [mul_one]
          exact z2TwistIso_mul σ τ }
    have hsub : E.functor.obj X₀ = E.functor.obj X₁ :=
      hinj (Subsingleton.elim _ _)
    have eIso : X₀ ≅ X₁ := E.functor.preimageIso (eqToIso hsub)
    have hcomm := eIso.hom.comm Complex.conjAe
    have hne : Complex.conjAe ≠ (1 : ℂ ≃ₐ[ℝ] ℂ) := by
      intro h
      have hi := congrArg (fun f : ℂ ≃ₐ[ℝ] ℂ => (f Complex.I).im) h
      simp [conjAe_apply_star] at hi
      linarith
    have hval : z2TwistIso Complex.conjAe = (1 : Multiplicative (ZMod 2)) := by
      dsimp [X₀, X₁, mkIso, trivialCatAction] at hcomm
      rw [Category.id_comp] at hcomm
      have h_inv : eIso.inv.hom ≫ eIso.hom.hom =
          𝟙 (SingleObj.star (Multiplicative (ZMod 2))) :=
        congrArg HfpHom.hom eIso.inv_hom_id
      have h1 : 𝟙 (SingleObj.star (Multiplicative (ZMod 2))) = z2TwistIso Complex.conjAe := by
        calc 𝟙 (SingleObj.star (Multiplicative (ZMod 2)))
            = eIso.inv.hom ≫ eIso.hom.hom := h_inv.symm
          _ = eIso.inv.hom ≫ (eIso.hom.hom ≫ z2TwistIso Complex.conjAe) :=
              congrArg (eIso.inv.hom ≫ ·) hcomm
          _ = (eIso.inv.hom ≫ eIso.hom.hom) ≫ z2TwistIso Complex.conjAe :=
              (Category.assoc _ _ _).symm
          _ = 𝟙 (SingleObj.star (Multiplicative (ZMod 2))) ≫ z2TwistIso Complex.conjAe :=
              congrArg (· ≫ z2TwistIso Complex.conjAe) h_inv
          _ = z2TwistIso Complex.conjAe := Category.id_comp _
      exact h1.symm
    rw [z2TwistIso, if_neg hne] at hval
    have h01 : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd hval
    exact one_ne_zero h01
