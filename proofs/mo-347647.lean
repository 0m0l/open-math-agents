import OMAStatements.S_mo_347647

open OMA.S_mo_347647
open scoped TensorProduct

universe u

namespace OMA.P_mo_347647

section TensorBimodHelpers

variable {k A B X Y X' Y' X'' Y'' : Type*}
  [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  [AddCommGroup X] [AddCommGroup Y] [Module k X] [Module k Y]
  [Module A X] [Module B Y] [IsScalarTower k A X] [IsScalarTower k B Y]
  [AddCommGroup X'] [AddCommGroup Y'] [Module k X'] [Module k Y']
  [Module A X'] [Module B Y'] [IsScalarTower k A X'] [IsScalarTower k B Y']
  [AddCommGroup X''] [AddCommGroup Y''] [Module k X''] [Module k Y'']
  [Module A X''] [Module B Y''] [IsScalarTower k A X''] [IsScalarTower k B Y'']

lemma tensorBimod_ext {z w : TensorBimod k A B X Y} (h : z.toTensor = w.toTensor) : z = w := by
  cases z
  cases w
  cases h
  rfl

lemma tensorBimod_mk_zero :
    (⟨(0 : X ⊗[k] Y)⟩ : TensorBimod k A B X Y) = 0 := rfl

lemma tensorBimod_mk_add (u v : X ⊗[k] Y) :
    (⟨u + v⟩ : TensorBimod k A B X Y) = ⟨u⟩ + ⟨v⟩ := rfl

lemma tensorBimod_mk_smul_k (c : k) (u : X ⊗[k] Y) :
    (⟨c • u⟩ : TensorBimod k A B X Y) = c • (⟨u⟩ : TensorBimod k A B X Y) := rfl

lemma tensorBimod_tmul_smul (a : A) (b : B) (x : X) (y : Y) :
    ((a ⊗ₜ[k] b) : A ⊗[k] B) • (⟨x ⊗ₜ[k] y⟩ : TensorBimod k A B X Y) =
      ⟨(a • x) ⊗ₜ[k] (b • y)⟩ := by
  refine tensorBimod_ext ?_
  change bimodActionHom k A B X Y (a ⊗ₜ[k] b) (x ⊗ₜ[k] y) = (a • x) ⊗ₜ[k] (b • y)
  simp [bimodActionHom, leftActionHom, rightActionHom]

lemma tensorBimod_map_mk_tmul (f : X →ₗ[A] X') (g : Y →ₗ[B] Y') (x : X) (y : Y) :
    TensorBimod.map f g ⟨x ⊗ₜ[k] y⟩ = ⟨f x ⊗ₜ[k] g y⟩ := rfl

lemma tensorBimod_map_comp (f₁ : X' →ₗ[A] X'') (f₂ : X →ₗ[A] X')
    (g₁ : Y' →ₗ[B] Y'') (g₂ : Y →ₗ[B] Y') :
    (TensorBimod.map (k := k) f₁ g₁).comp (TensorBimod.map f₂ g₂) =
      TensorBimod.map (f₁.comp f₂) (g₁.comp g₂) := by
  ext ⟨t⟩
  induction t using TensorProduct.induction_on with
  | zero =>
    rw [tensorBimod_mk_zero, map_zero, map_zero]
  | tmul x y =>
    rfl
  | add u v ihu ihv =>
    rw [tensorBimod_mk_add, map_add, map_add, ihu, ihv]

lemma tensorBimod_map_id :
    TensorBimod.map (k := k) (LinearMap.id : X →ₗ[A] X) (LinearMap.id : Y →ₗ[B] Y) =
      LinearMap.id := by
  ext ⟨t⟩
  induction t using TensorProduct.induction_on with
  | zero =>
    rw [tensorBimod_mk_zero, map_zero, LinearMap.id_apply]
  | tmul x y =>
    rfl
  | add u v ihu ihv =>
    rw [tensorBimod_mk_add, map_add, LinearMap.id_apply, ihu, ihv, LinearMap.id_apply,
      LinearMap.id_apply]

noncomputable def tensorBimodMapK (f : X →ₗ[k] X') (g : Y →ₗ[k] Y') :
    TensorBimod k A B X Y →ₗ[k] TensorBimod k A B X' Y' where
  toFun z := ⟨TensorProduct.map f g z.toTensor⟩
  map_add' z w := tensorBimod_ext (map_add (TensorProduct.map f g) z.toTensor w.toTensor)
  map_smul' c z := tensorBimod_ext (map_smul (TensorProduct.map f g) c z.toTensor)

lemma tensorBimodMapK_mk_tmul (f : X →ₗ[k] X') (g : Y →ₗ[k] Y') (x : X) (y : Y) :
    tensorBimodMapK (A := A) (B := B) f g ⟨x ⊗ₜ[k] y⟩ = ⟨f x ⊗ₜ[k] g y⟩ := rfl

end TensorBimodHelpers

section InjectivePart

structure Coinduced (k R V : Type u) [CommRing k] [Ring R] [Algebra k R]
    [AddCommGroup V] [Module k V] where
  toFun : R →ₗ[k] V

namespace Coinduced

variable {k R V : Type u} [CommRing k] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V]

lemma ext {f g : Coinduced k R V} (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  cases h
  rfl

instance instZero : Zero (Coinduced k R V) := ⟨⟨0⟩⟩
instance instAdd : Add (Coinduced k R V) := ⟨fun f g => ⟨f.toFun + g.toFun⟩⟩
instance instNeg : Neg (Coinduced k R V) := ⟨fun f => ⟨-f.toFun⟩⟩
instance instSub : Sub (Coinduced k R V) := ⟨fun f g => ⟨f.toFun - g.toFun⟩⟩
instance instSMulNat : SMul ℕ (Coinduced k R V) := ⟨fun n f => ⟨n • f.toFun⟩⟩
instance instSMulInt : SMul ℤ (Coinduced k R V) := ⟨fun n f => ⟨n • f.toFun⟩⟩
instance instSMulK : SMul k (Coinduced k R V) := ⟨fun c f => ⟨c • f.toFun⟩⟩

instance instSMulR : SMul R (Coinduced k R V) where
  smul r f := ⟨{
    toFun := fun s => f.toFun (s * r)
    map_add' := fun s₁ s₂ => by rw [add_mul, map_add]
    map_smul' := fun c s => by rw [smul_mul_assoc, map_smul, RingHom.id_apply]
  }⟩

instance instAddCommGroup : AddCommGroup (Coinduced k R V) :=
  Function.Injective.addCommGroup Coinduced.toFun (fun _ _ h => ext h)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance instModuleK : Module k (Coinduced k R V) :=
  Function.Injective.module k
    { toFun := Coinduced.toFun, map_zero' := rfl, map_add' := fun _ _ => rfl }
    (fun _ _ h => ext h) (fun _ _ => rfl)

instance instModuleR : Module R (Coinduced k R V) where
  one_smul f := ext (LinearMap.ext fun s => by change f.toFun (s * 1) = f.toFun s; rw [mul_one])
  mul_smul r₁ r₂ f := ext (LinearMap.ext fun s => by
    change f.toFun (s * (r₁ * r₂)) = f.toFun (s * r₁ * r₂)
    rw [mul_assoc])
  smul_zero r := ext (LinearMap.ext fun _ => rfl)
  smul_add r f g := ext (LinearMap.ext fun _ => rfl)
  add_smul r₁ r₂ f := ext (LinearMap.ext fun s => by
    change f.toFun (s * (r₁ + r₂)) = f.toFun (s * r₁) + f.toFun (s * r₂)
    rw [mul_add, map_add])
  zero_smul f := ext (LinearMap.ext fun s => by
    change f.toFun (s * 0) = 0
    rw [mul_zero, map_zero])

instance instIsScalarTower : IsScalarTower k R (Coinduced k R V) where
  smul_assoc c r f := ext (LinearMap.ext fun s => by
    change f.toFun (s * (c • r)) = c • f.toFun (s * r)
    rw [mul_smul_comm, map_smul])

lemma smul_apply (r : R) (f : Coinduced k R V) (s : R) :
    (r • f).toFun s = f.toFun (s * r) := rfl

end Coinduced

lemma coinduced_injective {k R V : Type u} [Field k] [Ring R] [Algebra k R]
    [AddCommGroup V] [Module k V] :
    Module.Injective R (Coinduced k R V) := by
  apply Module.Baer.injective
  intro I g
  let IK : Submodule k R := I.restrictScalars k
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl IK
  let proj : R →ₗ[k] IK := IK.projectionOnto C hC
  let toI : IK → I := fun x => ⟨x.1, x.2⟩
  let g0 : IK →ₗ[k] V := {
    toFun := fun x => (g (toI x)).toFun 1
    map_add' := fun x y => by
      have h : toI (x + y) = toI x + toI y := rfl
      rw [h, map_add]
      rfl
    map_smul' := fun c x => by
      have h : toI (c • x) = (algebraMap k R c) • toI x :=
        Subtype.ext (Algebra.smul_def c x.1)
      rw [h, map_smul]
      change (g (toI x)).toFun (1 * algebraMap k R c) = c • (g (toI x)).toFun 1
      rw [one_mul, ← mul_one (algebraMap k R c), ← Algebra.smul_def, map_smul]
  }
  let p : R →ₗ[k] V := g0.comp proj
  refine ⟨{
    toFun := fun r => ⟨{
      toFun := fun s => p (s * r)
      map_add' := fun s₁ s₂ => by rw [add_mul, map_add]
      map_smul' := fun c s => by rw [smul_mul_assoc, map_smul, RingHom.id_apply]
    }⟩
    map_add' := fun r₁ r₂ => Coinduced.ext (LinearMap.ext fun s => by
      change p (s * (r₁ + r₂)) = p (s * r₁) + p (s * r₂)
      rw [mul_add, map_add])
    map_smul' := fun a r => Coinduced.ext (LinearMap.ext fun s => by
      change p (s * (a * r)) = p ((s * a) * r)
      rw [mul_assoc])
  }, ?_⟩
  intro x hx
  refine Coinduced.ext (LinearMap.ext fun s => ?_)
  change p (s * x) = (g ⟨x, hx⟩).toFun s
  have hmem : s * x ∈ IK := I.mul_mem_left s hx
  have hproj : proj (s * x) = ⟨s * x, hmem⟩ := Submodule.projectionOnto_apply_of_mem_left hC hmem
  change g0 (proj (s * x)) = (g ⟨x, hx⟩).toFun s
  rw [hproj]
  change (g ⟨s * x, hmem⟩).toFun 1 = (g ⟨x, hx⟩).toFun s
  have hsmul : (⟨s * x, hmem⟩ : I) = s • (⟨x, hx⟩ : I) := rfl
  rw [hsmul, map_smul, Coinduced.smul_apply, one_mul]

lemma injective_of_retract {R P Q : Type u} [Ring R]
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [hQ : Module.Injective R Q] (i : P →ₗ[R] Q) (r : Q →ₗ[R] P)
    (hri : r.comp i = LinearMap.id) :
    Module.Injective R P := by
  refine ⟨fun X Y _ _ _ _ f hf g => ?_⟩
  obtain ⟨h, hh⟩ := hQ.out f hf (i.comp g)
  refine ⟨r.comp h, fun x => ?_⟩
  rw [LinearMap.comp_apply, hh x, LinearMap.comp_apply, ← LinearMap.comp_apply, hri,
    LinearMap.id_apply]

def coinducedEmbed {k R E : Type u} [CommRing k] [Ring R] [Algebra k R]
    [AddCommGroup E] [Module k E] [Module R E] [IsScalarTower k R E] :
    E →ₗ[R] Coinduced k R E where
  toFun e := ⟨{
    toFun := fun a => a • e
    map_add' := fun a₁ a₂ => add_smul a₁ a₂ e
    map_smul' := fun c a => by rw [smul_assoc, RingHom.id_apply]
  }⟩
  map_add' e₁ e₂ := Coinduced.ext (LinearMap.ext fun a => smul_add a e₁ e₂)
  map_smul' r e := Coinduced.ext (LinearMap.ext fun a => by
    change a • (r • e) = (a * r) • e
    rw [mul_smul])

lemma coinducedEmbed_injective {k R E : Type u} [CommRing k] [Ring R] [Algebra k R]
    [AddCommGroup E] [Module k E] [Module R E] [IsScalarTower k R E] :
    Function.Injective (coinducedEmbed (k := k) (R := R) (E := E)) := by
  intro e₁ e₂ h
  have h1 := congrArg (fun f : Coinduced k R E => f.toFun 1) h
  simpa [coinducedEmbed] using h1

lemma coinduced_retract_of_injective {k R E : Type u} [CommRing k] [Ring R] [Algebra k R]
    [AddCommGroup E] [Module k E] [Module R E] [IsScalarTower k R E]
    (hE : Module.Injective R E) :
    ∃ r : Coinduced k R E →ₗ[R] E, r.comp coinducedEmbed = LinearMap.id := by
  obtain ⟨r, hr⟩ := hE.out (coinducedEmbed (k := k)) (coinducedEmbed_injective (k := k)) LinearMap.id
  exact ⟨r, LinearMap.ext hr⟩

noncomputable def coinducedTensorHom {k A B E₁ E₂ : Type u} [CommRing k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B]
    [AddCommGroup E₁] [AddCommGroup E₂] [Module k E₁] [Module k E₂] :
    TensorBimod k A B (Coinduced k A E₁) (Coinduced k B E₂) →ₗ[A ⊗[k] B]
      Coinduced k (A ⊗[k] B) (E₁ ⊗[k] E₂) :=
  let liftMap : (Coinduced k A E₁ ⊗[k] Coinduced k B E₂) →ₗ[k] (A ⊗[k] B →ₗ[k] E₁ ⊗[k] E₂) :=
    TensorProduct.lift {
      toFun := fun f => {
        toFun := fun g => TensorProduct.map f.toFun g.toFun
        map_add' := fun g₁ g₂ => by
          ext a b
          change f.toFun a ⊗ₜ[k] (g₁.toFun b + g₂.toFun b) =
            f.toFun a ⊗ₜ[k] g₁.toFun b + f.toFun a ⊗ₜ[k] g₂.toFun b
          rw [TensorProduct.tmul_add]
        map_smul' := fun c g => by
          ext a b
          change f.toFun a ⊗ₜ[k] (c • g.toFun b) = c • (f.toFun a ⊗ₜ[k] g.toFun b)
          rw [TensorProduct.tmul_smul]
      }
      map_add' := fun f₁ f₂ => by
        apply LinearMap.ext
        intro g
        ext a b
        change (f₁.toFun a + f₂.toFun a) ⊗ₜ[k] g.toFun b =
          f₁.toFun a ⊗ₜ[k] g.toFun b + f₂.toFun a ⊗ₜ[k] g.toFun b
        rw [TensorProduct.add_tmul]
      map_smul' := fun c f => by
        apply LinearMap.ext
        intro g
        ext a b
        change (c • f.toFun a) ⊗ₜ[k] g.toFun b = c • (f.toFun a ⊗ₜ[k] g.toFun b)
        rw [TensorProduct.smul_tmul']
    }
  let toK : TensorBimod k A B (Coinduced k A E₁) (Coinduced k B E₂) →ₗ[k]
      Coinduced k (A ⊗[k] B) (E₁ ⊗[k] E₂) := {
    toFun := fun z => ⟨liftMap z.toTensor⟩
    map_add' := fun z w => Coinduced.ext (map_add liftMap z.toTensor w.toTensor)
    map_smul' := fun c z => Coinduced.ext (map_smul liftMap c z.toTensor)
  }
  { toFun := toK
    map_add' := map_add toK
    map_smul' := fun r z => by
      dsimp only [RingHom.id_apply]
      have htmul : ∀ (a : A) (b : B) (w : TensorBimod k A B (Coinduced k A E₁) (Coinduced k B E₂)),
          toK ((a ⊗ₜ[k] b) • w) = (a ⊗ₜ[k] b) • toK w := by
        intro a b ⟨t⟩
        induction t using TensorProduct.induction_on with
        | zero =>
          rw [tensorBimod_mk_zero, smul_zero, map_zero, smul_zero]
        | tmul f g =>
          rw [tensorBimod_tmul_smul]
          refine Coinduced.ext ?_
          ext x y
          change (a • f).toFun x ⊗ₜ[k] (b • g).toFun y =
            (toK ⟨f ⊗ₜ[k] g⟩).toFun ((x ⊗ₜ[k] y) * (a ⊗ₜ[k] b))
          rw [Algebra.TensorProduct.tmul_mul_tmul]
          rfl
        | add u v ihu ihv =>
          rw [tensorBimod_mk_add, smul_add, map_add, map_add, smul_add, ihu, ihv]
      induction r using TensorProduct.induction_on with
      | zero => rw [zero_smul, map_zero, zero_smul]
      | tmul a b => exact htmul a b z
      | add r₁ r₂ ih₁ ih₂ => rw [add_smul, map_add, ih₁, ih₂, add_smul] }

lemma coinducedTensorHom_tmul {k A B E₁ E₂ : Type u} [CommRing k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B]
    [AddCommGroup E₁] [AddCommGroup E₂] [Module k E₁] [Module k E₂]
    (f : Coinduced k A E₁) (g : Coinduced k B E₂) (a : A) (b : B) :
    (coinducedTensorHom ⟨f ⊗ₜ[k] g⟩).toFun (a ⊗ₜ[k] b) = f.toFun a ⊗ₜ[k] g.toFun b := rfl

noncomputable def coinducedTensorEquiv {k A B E₁ E₂ : Type u} [Field k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] [FiniteDimensional k A] [FiniteDimensional k B]
    [AddCommGroup E₁] [AddCommGroup E₂] [Module k E₁] [Module k E₂] :
    TensorBimod k A B (Coinduced k A E₁) (Coinduced k B E₂) ≃ₗ[A ⊗[k] B]
      Coinduced k (A ⊗[k] B) (E₁ ⊗[k] E₂) := by
  let bA := Module.finBasis k A
  let bB := Module.finBasis k B
  let mkA : Fin (Module.finrank k A) → E₁ →ₗ[k] Coinduced k A E₁ := fun i => {
    toFun := fun x => ⟨{
      toFun := fun a => bA.coord i a • x
      map_add' := fun a₁ a₂ => by rw [map_add, add_smul]
      map_smul' := fun c a => by rw [map_smul, smul_eq_mul, mul_smul, RingHom.id_apply]
    }⟩
    map_add' := fun x₁ x₂ => Coinduced.ext (LinearMap.ext fun a => smul_add _ x₁ x₂)
    map_smul' := fun c x => Coinduced.ext (LinearMap.ext fun a => by
      change bA.coord i a • (c • x) = c • (bA.coord i a • x)
      rw [smul_comm])
  }
  let mkB : Fin (Module.finrank k B) → E₂ →ₗ[k] Coinduced k B E₂ := fun j => {
    toFun := fun y => ⟨{
      toFun := fun b => bB.coord j b • y
      map_add' := fun b₁ b₂ => by rw [map_add, add_smul]
      map_smul' := fun c b => by rw [map_smul, smul_eq_mul, mul_smul, RingHom.id_apply]
    }⟩
    map_add' := fun y₁ y₂ => Coinduced.ext (LinearMap.ext fun b => smul_add _ y₁ y₂)
    map_smul' := fun c y => Coinduced.ext (LinearMap.ext fun b => by
      change bB.coord j b • (c • y) = c • (bB.coord j b • y)
      rw [smul_comm])
  }
  let invFun : Coinduced k (A ⊗[k] B) (E₁ ⊗[k] E₂) →
      TensorBimod k A B (Coinduced k A E₁) (Coinduced k B E₂) := fun H =>
    ∑ i, ∑ j, ⟨TensorProduct.map (mkA i) (mkB j) (H.toFun (bA i ⊗ₜ[k] bB j))⟩
  have hleft : Function.LeftInverse invFun (coinducedTensorHom (k := k) (A := A) (B := B)
      (E₁ := E₁) (E₂ := E₂)) := by
    intro ⟨t⟩
    induction t using TensorProduct.induction_on with
    | zero =>
      rw [tensorBimod_mk_zero, map_zero]
      dsimp only [invFun]
      change (∑ i, ∑ j,
          (TensorBimod.mk (TensorProduct.map (mkA i) (mkB j)
            ((0 : A ⊗[k] B →ₗ[k] E₁ ⊗[k] E₂) (bA i ⊗ₜ[k] bB j))) :
            TensorBimod k A B (Coinduced k A E₁) (Coinduced k B E₂))) = 0
      simp only [LinearMap.zero_apply, map_zero, tensorBimod_mk_zero, Finset.sum_const_zero]
    | tmul f g =>
      dsimp only [invFun]
      have hterm : ∀ i j,
          (⟨TensorProduct.map (mkA i) (mkB j)
            ((coinducedTensorHom ⟨f ⊗ₜ[k] g⟩).toFun (bA i ⊗ₜ[k] bB j))⟩ :
            TensorBimod k A B (Coinduced k A E₁) (Coinduced k B E₂)) =
          ⟨mkA i (f.toFun (bA i)) ⊗ₜ[k] mkB j (g.toFun (bB j))⟩ := fun i j => by
        rw [coinducedTensorHom_tmul]
        rfl
      simp_rw [hterm]
      have hsum : (∑ i, ∑ j, (⟨mkA i (f.toFun (bA i)) ⊗ₜ[k] mkB j (g.toFun (bB j))⟩ :
          TensorBimod k A B (Coinduced k A E₁) (Coinduced k B E₂))) =
          ⟨(∑ i, mkA i (f.toFun (bA i))) ⊗ₜ[k] (∑ j, mkB j (g.toFun (bB j)))⟩ := by
        refine tensorBimod_ext ?_
        have hto : ∀ (s : Finset (Fin (Module.finrank k A)))
            (F : Fin (Module.finrank k A) →
              TensorBimod k A B (Coinduced k A E₁) (Coinduced k B E₂)),
            (∑ i ∈ s, F i).toTensor = ∑ i ∈ s, (F i).toTensor := by
          intro s F
          induction s using Finset.cons_induction with
          | empty => rfl
          | cons a s ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons]
            exact congrArg ((F a).toTensor + ·) ih
        have htoB : ∀ (s : Finset (Fin (Module.finrank k B)))
            (G : Fin (Module.finrank k B) →
              TensorBimod k A B (Coinduced k A E₁) (Coinduced k B E₂)),
            (∑ j ∈ s, G j).toTensor = ∑ j ∈ s, (G j).toTensor := by
          intro s G
          induction s using Finset.cons_induction with
          | empty => rfl
          | cons a s ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons]
            exact congrArg ((G a).toTensor + ·) ih
        rw [hto]
        simp_rw [htoB]
        rw [TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [TensorProduct.tmul_sum]
      rw [hsum]
      have hf : ∑ i, mkA i (f.toFun (bA i)) = f := by
        refine Coinduced.ext (LinearMap.ext fun a => ?_)
        have hsum_apply : ∀ (s : Finset (Fin (Module.finrank k A)))
            (F : Fin (Module.finrank k A) → Coinduced k A E₁),
            (∑ i ∈ s, F i).toFun a = ∑ i ∈ s, (F i).toFun a := by
          intro s F
          induction s using Finset.cons_induction with
          | empty => rfl
          | cons x s hx ih =>
            rw [Finset.sum_cons, Finset.sum_cons]
            exact congrArg ((F x).toFun a + ·) ih
        rw [hsum_apply]
        calc ∑ i, (mkA i (f.toFun (bA i))).toFun a
            = ∑ i, bA.coord i a • f.toFun (bA i) := rfl
          _ = f.toFun (∑ i, bA.coord i a • bA i) := by rw [map_sum]; simp [map_smul]
          _ = f.toFun a := by simp_rw [bA.coord_apply]; rw [bA.sum_repr a]
      have hg : ∑ j, mkB j (g.toFun (bB j)) = g := by
        refine Coinduced.ext (LinearMap.ext fun b => ?_)
        have hsum_apply : ∀ (s : Finset (Fin (Module.finrank k B)))
            (G : Fin (Module.finrank k B) → Coinduced k B E₂),
            (∑ j ∈ s, G j).toFun b = ∑ j ∈ s, (G j).toFun b := by
          intro s G
          induction s using Finset.cons_induction with
          | empty => rfl
          | cons x s hx ih =>
            rw [Finset.sum_cons, Finset.sum_cons]
            exact congrArg ((G x).toFun b + ·) ih
        rw [hsum_apply]
        calc ∑ j, (mkB j (g.toFun (bB j))).toFun b
            = ∑ j, bB.coord j b • g.toFun (bB j) := rfl
          _ = g.toFun (∑ j, bB.coord j b • bB j) := by rw [map_sum]; simp [map_smul]
          _ = g.toFun b := by simp_rw [bB.coord_apply]; rw [bB.sum_repr b]
      rw [hf, hg]
    | add u v ihu ihv =>
      rw [tensorBimod_mk_add, map_add]
      have hinv_add : ∀ H₁ H₂, invFun (H₁ + H₂) = invFun H₁ + invFun H₂ := by
        intro H₁ H₂
        dsimp only [invFun]
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        refine tensorBimod_ext ?_
        change TensorProduct.map (mkA i) (mkB j) (H₁.toFun _ + H₂.toFun _) = _
        rw [map_add]
        rfl
      rw [hinv_add, ihu, ihv]
  have hright : Function.RightInverse invFun (coinducedTensorHom (k := k) (A := A) (B := B)
      (E₁ := E₁) (E₂ := E₂)) := by
    intro H
    refine Coinduced.ext ?_
    ext a b
    have hbasis_eval : ∀ (i₀ : Fin (Module.finrank k A)) (j₀ : Fin (Module.finrank k B)),
        (coinducedTensorHom (invFun H)).toFun (bA i₀ ⊗ₜ[k] bB j₀) =
          H.toFun (bA i₀ ⊗ₜ[k] bB j₀) := by
      intro i₀ j₀
      dsimp only [invFun]
      rw [map_sum]
      have hsum_toFun : ∀ (s : Finset (Fin (Module.finrank k A)))
          (F : Fin (Module.finrank k A) → Coinduced k (A ⊗[k] B) (E₁ ⊗[k] E₂)),
          (∑ i ∈ s, F i).toFun (bA i₀ ⊗ₜ[k] bB j₀) =
            ∑ i ∈ s, (F i).toFun (bA i₀ ⊗ₜ[k] bB j₀) := by
        intro s F
        induction s using Finset.cons_induction with
        | empty => rfl
        | cons x s hx ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          exact congrArg ((F x).toFun (bA i₀ ⊗ₜ[k] bB j₀) + ·) ih
      have hsum_toFunB : ∀ (s : Finset (Fin (Module.finrank k B)))
          (G : Fin (Module.finrank k B) → Coinduced k (A ⊗[k] B) (E₁ ⊗[k] E₂)),
          (∑ j ∈ s, G j).toFun (bA i₀ ⊗ₜ[k] bB j₀) =
            ∑ j ∈ s, (G j).toFun (bA i₀ ⊗ₜ[k] bB j₀) := by
        intro s G
        induction s using Finset.cons_induction with
        | empty => rfl
        | cons x s hx ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          exact congrArg ((G x).toFun (bA i₀ ⊗ₜ[k] bB j₀) + ·) ih
      rw [hsum_toFun]
      simp_rw [map_sum, hsum_toFunB]
      have heval_ij : ∀ i j (z : E₁ ⊗[k] E₂),
          (coinducedTensorHom ⟨TensorProduct.map (mkA i) (mkB j) z⟩).toFun (bA i₀ ⊗ₜ[k] bB j₀) =
            if i = i₀ ∧ j = j₀ then z else 0 := by
        intro i j z
        induction z using TensorProduct.induction_on with
        | zero =>
          simp only [map_zero, tensorBimod_mk_zero, ite_self]
          rfl
        | tmul u v =>
          change (mkA i u).toFun (bA i₀) ⊗ₜ[k] (mkB j v).toFun (bB j₀) =
            if i = i₀ ∧ j = j₀ then u ⊗ₜ[k] v else 0
          change (bA.coord i (bA i₀) • u) ⊗ₜ[k] (bB.coord j (bB j₀) • v) = _
          rw [bA.coord_apply, bB.coord_apply, bA.repr_self, bB.repr_self,
            Finsupp.single_apply, Finsupp.single_apply]
          by_cases hi : i = i₀
          · by_cases hj : j = j₀
            · subst hi; subst hj; simp
            · have hj' : j₀ ≠ j := Ne.symm hj
              simp [hi, hj, hj']
          · have hi' : i₀ ≠ i := Ne.symm hi
            simp [hi, hi']
        | add z₁ z₂ ih₁ ih₂ =>
          rw [map_add, tensorBimod_mk_add, map_add]
          change (coinducedTensorHom ⟨TensorProduct.map (mkA i) (mkB j) z₁⟩).toFun
              (bA i₀ ⊗ₜ[k] bB j₀) +
            (coinducedTensorHom ⟨TensorProduct.map (mkA i) (mkB j) z₂⟩).toFun
              (bA i₀ ⊗ₜ[k] bB j₀) = _
          rw [ih₁, ih₂]
          split_ifs <;> simp
      simp_rw [heval_ij]
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single j₀]
        · simp
        · intro j _ hj; simp [hj]
        · intro hj; exact absurd (Finset.mem_univ j₀) hj
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [hi]
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    calc (coinducedTensorHom (invFun H)).toFun (a ⊗ₜ[k] b)
        = (coinducedTensorHom (invFun H)).toFun
            ((∑ i, bA.coord i a • bA i) ⊗ₜ[k] (∑ j, bB.coord j b • bB j)) := by
              simp_rw [bA.coord_apply, bB.coord_apply]; rw [bA.sum_repr a, bB.sum_repr b]
      _ = ∑ i, ∑ j, bA.coord i a • bB.coord j b •
            (coinducedTensorHom (invFun H)).toFun (bA i ⊗ₜ[k] bB j) := by
              rw [TensorProduct.sum_tmul, map_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [TensorProduct.tmul_sum, map_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← TensorProduct.smul_tmul', map_smul, TensorProduct.tmul_smul, map_smul]
      _ = ∑ i, ∑ j, bA.coord i a • bB.coord j b • H.toFun (bA i ⊗ₜ[k] bB j) := by
              simp_rw [hbasis_eval]
      _ = H.toFun ((∑ i, bA.coord i a • bA i) ⊗ₜ[k] (∑ j, bB.coord j b • bB j)) := by
              rw [TensorProduct.sum_tmul, map_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [TensorProduct.tmul_sum, map_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← TensorProduct.smul_tmul', map_smul, TensorProduct.tmul_smul, map_smul]
      _ = H.toFun (a ⊗ₜ[k] b) := by
            simp_rw [bA.coord_apply, bB.coord_apply]; rw [bA.sum_repr a, bB.sum_repr b]
  exact LinearEquiv.ofBijective coinducedTensorHom ⟨hleft.injective, hright.surjective⟩

lemma tensorBimod_injective {k A B E₁ E₂ : Type u} [Field k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] [FiniteDimensional k A] [FiniteDimensional k B]
    [AddCommGroup E₁] [AddCommGroup E₂] [Module k E₁] [Module k E₂]
    [Module A E₁] [Module B E₂] [IsScalarTower k A E₁] [IsScalarTower k B E₂]
    (hE₁ : Module.Injective A E₁) (hE₂ : Module.Injective B E₂) :
    Module.Injective (A ⊗[k] B) (TensorBimod k A B E₁ E₂) := by
  obtain ⟨r₁, hr₁⟩ := coinduced_retract_of_injective (k := k) hE₁
  obtain ⟨r₂, hr₂⟩ := coinduced_retract_of_injective (k := k) hE₂
  have hcoind : Module.Injective (A ⊗[k] B)
      (Coinduced k (A ⊗[k] B) (E₁ ⊗[k] E₂)) := coinduced_injective
  let e := coinducedTensorEquiv (k := k) (A := A) (B := B) (E₁ := E₁) (E₂ := E₂)
  have hmid : Module.Injective (A ⊗[k] B)
      (TensorBimod k A B (Coinduced k A E₁) (Coinduced k B E₂)) :=
    injective_of_retract e.toLinearMap e.symm.toLinearMap e.symm_comp
  refine injective_of_retract
    (TensorBimod.map (k := k) coinducedEmbed coinducedEmbed)
    (TensorBimod.map (k := k) r₁ r₂) ?_
  rw [tensorBimod_map_comp, hr₁, hr₂, tensorBimod_map_id]

noncomputable def totalCochainTermEquiv {k A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (E₁ : CochainComplex k A) (E₂ : CochainComplex k Aᵐᵒᵖ) (n : ℕ) :
    totalCochainTerm E₁ E₂ n ≃ₗ[A ⊗[k] Aᵐᵒᵖ]
      ∀ i : Fin (n + 1), TensorBimod k A Aᵐᵒᵖ (E₁.obj i.1) (E₂.obj (n - i.1)) where
  toFun x i := x.1 (i.1, n - i.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨∑ i : Fin (n + 1), DFinsupp.single (i.1, n - i.1) (f i), by
    intro pq hpq
    rw [DFinsupp.finset_sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    refine DFinsupp.single_eq_of_ne ?_
    intro heq
    apply hpq
    rw [heq]
    have hi : i.1 ≤ n := Nat.lt_succ_iff.mp i.2
    omega⟩
  left_inv x := by
    refine Subtype.ext (DFinsupp.ext fun pq => ?_)
    rw [DFinsupp.finset_sum_apply]
    rcases pq with ⟨p, q⟩
    by_cases hsum : p + q = n
    · have hp : p < n + 1 := by omega
      have hq : n - p = q := by omega
      subst hq
      let i₀ : Fin (n + 1) := ⟨p, hp⟩
      rw [Finset.sum_eq_single i₀]
      · rw [DFinsupp.single_eq_same]
      · intro i _ hi
        refine DFinsupp.single_eq_of_ne ?_
        intro heq
        apply hi
        apply Fin.ext
        exact (congrArg Prod.fst heq).symm
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    · rw [x.2 (p, q) hsum]
      refine Finset.sum_eq_zero fun i _ => ?_
      refine DFinsupp.single_eq_of_ne ?_
      intro heq
      apply hsum
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp only at h1 h2
      have hi : i.1 ≤ n := Nat.lt_succ_iff.mp i.2
      omega
  right_inv f := by
    funext i₀
    dsimp only
    rw [DFinsupp.finset_sum_apply]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hi
      refine DFinsupp.single_eq_of_ne ?_
      intro heq
      apply hi
      apply Fin.ext
      exact (congrArg Prod.fst heq).symm
    · intro hi; exact absurd (Finset.mem_univ i₀) hi

lemma totalCochainTerm_injective {k A : Type u} [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A]
    (E₁ : CochainComplex k A) (E₂ : CochainComplex k Aᵐᵒᵖ)
    (hE₁ : ∀ n, Module.Injective A (E₁.obj n))
    (hE₂ : ∀ n, Module.Injective Aᵐᵒᵖ (E₂.obj n)) (n : ℕ) :
    Module.Injective (A ⊗[k] Aᵐᵒᵖ) (totalCochainTerm E₁ E₂ n) := by
  haveI : FiniteDimensional k Aᵐᵒᵖ :=
    Module.Finite.equiv (MulOpposite.opLinearEquiv k : A ≃ₗ[k] Aᵐᵒᵖ)
  haveI : ∀ i : Fin (n + 1), Module.Injective (A ⊗[k] Aᵐᵒᵖ)
      (TensorBimod k A Aᵐᵒᵖ (E₁.obj i.1) (E₂.obj (n - i.1))) :=
    fun i => tensorBimod_injective (hE₁ i.1) (hE₂ (n - i.1))
  let e := totalCochainTermEquiv E₁ E₂ n
  exact injective_of_retract e.toLinearMap e.symm.toLinearMap e.symm_comp

end InjectivePart

section ProjectivePart

noncomputable def finsuppTensorBimodToFinsupp {k A B ι₁ ι₂ : Type u}
    [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B] :
    TensorBimod k A B (ι₁ →₀ A) (ι₂ →₀ B) →ₗ[A ⊗[k] B] ((ι₁ × ι₂) →₀ (A ⊗[k] B)) :=
  let liftMap : ((ι₁ →₀ A) ⊗[k] (ι₂ →₀ B)) →ₗ[k] ((ι₁ × ι₂) →₀ (A ⊗[k] B)) :=
    TensorProduct.lift {
      toFun := fun f => {
        toFun := fun g =>
          f.sum fun x a => g.sum fun y b => Finsupp.single (x, y) (a ⊗ₜ[k] b)
        map_add' := fun g₁ g₂ => by
          rw [← Finsupp.sum_add]
          refine Finsupp.sum_congr fun x _ => ?_
          rw [Finsupp.sum_add_index']
          · intro y; simp
          · intro y b₁ b₂; rw [TensorProduct.tmul_add, Finsupp.single_add]
        map_smul' := fun c g => by
          dsimp only [RingHom.id_apply]
          rw [Finsupp.smul_sum]
          refine Finsupp.sum_congr fun x _ => ?_
          rw [Finsupp.sum_smul_index', Finsupp.smul_sum]
          · refine Finsupp.sum_congr fun y _ => ?_
            rw [Finsupp.smul_single, TensorProduct.tmul_smul]
          · intro y; simp
      }
      map_add' := fun f₁ f₂ => by
        apply LinearMap.ext
        intro g
        change (f₁ + f₂).sum (fun x a => g.sum fun y b => Finsupp.single (x, y) (a ⊗ₜ[k] b)) =
          f₁.sum (fun x a => g.sum fun y b => Finsupp.single (x, y) (a ⊗ₜ[k] b)) +
          f₂.sum (fun x a => g.sum fun y b => Finsupp.single (x, y) (a ⊗ₜ[k] b))
        rw [Finsupp.sum_add_index']
        · intro x; simp
        · intro x a₁ a₂
          rw [← Finsupp.sum_add]
          refine Finsupp.sum_congr fun y _ => ?_
          rw [TensorProduct.add_tmul, Finsupp.single_add]
      map_smul' := fun c f => by
        apply LinearMap.ext
        intro g
        change (c • f).sum (fun x a => g.sum fun y b => Finsupp.single (x, y) (a ⊗ₜ[k] b)) =
          c • f.sum (fun x a => g.sum fun y b => Finsupp.single (x, y) (a ⊗ₜ[k] b))
        rw [Finsupp.sum_smul_index', Finsupp.smul_sum]
        · refine Finsupp.sum_congr fun x _ => ?_
          rw [Finsupp.smul_sum]
          refine Finsupp.sum_congr fun y _ => ?_
          rw [Finsupp.smul_single, TensorProduct.smul_tmul']
        · intro x; simp
    }
  let toK : TensorBimod k A B (ι₁ →₀ A) (ι₂ →₀ B) →ₗ[k] ((ι₁ × ι₂) →₀ (A ⊗[k] B)) := {
    toFun := fun z => liftMap z.toTensor
    map_add' := fun z w => map_add liftMap z.toTensor w.toTensor
    map_smul' := fun c z => map_smul liftMap c z.toTensor
  }
  { toFun := toK
    map_add' := map_add toK
    map_smul' := fun r z => by
      dsimp only [RingHom.id_apply]
      have htmul : ∀ (a' : A) (b' : B) (w : TensorBimod k A B (ι₁ →₀ A) (ι₂ →₀ B)),
          toK ((a' ⊗ₜ[k] b') • w) = (a' ⊗ₜ[k] b') • toK w := by
        intro a' b' ⟨t⟩
        induction t using TensorProduct.induction_on with
        | zero => rw [tensorBimod_mk_zero, smul_zero, map_zero, smul_zero]
        | tmul f g =>
          rw [tensorBimod_tmul_smul]
          change (a' • f).sum (fun x a => (b' • g).sum fun y b =>
              Finsupp.single (x, y) (a ⊗ₜ[k] b)) =
            (a' ⊗ₜ[k] b') • f.sum (fun x a => g.sum fun y b =>
              Finsupp.single (x, y) (a ⊗ₜ[k] b))
          rw [Finsupp.sum_smul_index', Finsupp.smul_sum]
          · refine Finsupp.sum_congr fun x _ => ?_
            rw [Finsupp.sum_smul_index', Finsupp.smul_sum]
            · refine Finsupp.sum_congr fun y _ => ?_
              rw [Finsupp.smul_single, smul_eq_mul, smul_eq_mul, smul_eq_mul,
                Algebra.TensorProduct.tmul_mul_tmul]
            · intro y; simp
          · intro x; simp
        | add u v ihu ihv =>
          rw [tensorBimod_mk_add, smul_add, map_add, map_add, smul_add, ihu, ihv]
      induction r using TensorProduct.induction_on with
      | zero => rw [zero_smul, map_zero, zero_smul]
      | tmul a' b' => exact htmul a' b' z
      | add r₁ r₂ ih₁ ih₂ => rw [add_smul, map_add, ih₁, ih₂, add_smul] }

noncomputable def finsuppToTensorBimod {k A B ι₁ ι₂ : Type u}
    [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B] :
    ((ι₁ × ι₂) →₀ (A ⊗[k] B)) →ₗ[A ⊗[k] B] TensorBimod k A B (ι₁ →₀ A) (ι₂ →₀ B) :=
  Finsupp.linearCombination (A ⊗[k] B) fun p =>
    ⟨Finsupp.single p.1 (1 : A) ⊗ₜ[k] Finsupp.single p.2 (1 : B)⟩

lemma finsuppTensorBimod_comp {k A B ι₁ ι₂ : Type u}
    [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B] :
    (finsuppToTensorBimod (k := k) (A := A) (B := B) (ι₁ := ι₁) (ι₂ := ι₂)).comp
      finsuppTensorBimodToFinsupp = LinearMap.id := by
  ext ⟨t⟩
  induction t using TensorProduct.induction_on with
  | zero =>
    rw [tensorBimod_mk_zero, map_zero, LinearMap.id_apply]
  | tmul f g =>
    change finsuppToTensorBimod
      (f.sum fun x a => g.sum fun y b => Finsupp.single (x, y) (a ⊗ₜ[k] b)) = ⟨f ⊗ₜ[k] g⟩
    rw [map_finsuppSum]
    have hstep : ∀ (x : ι₁) (a : A),
        finsuppToTensorBimod (k := k) (A := A) (B := B) (ι₁ := ι₁) (ι₂ := ι₂)
          (g.sum fun y b => Finsupp.single (x, y) (a ⊗ₜ[k] b)) =
          ⟨Finsupp.single x a ⊗ₜ[k] g⟩ := by
      intro x a
      rw [map_finsuppSum]
      have hinner : ∀ (y : ι₂) (b : B),
          finsuppToTensorBimod (k := k) (A := A) (B := B) (ι₁ := ι₁) (ι₂ := ι₂)
            (Finsupp.single (x, y) (a ⊗ₜ[k] b)) =
            ⟨Finsupp.single x a ⊗ₜ[k] Finsupp.single y b⟩ := by
        intro y b
        dsimp only [finsuppToTensorBimod]
        rw [Finsupp.linearCombination_single, tensorBimod_tmul_smul,
          Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
      simp_rw [hinner]
      refine tensorBimod_ext ?_
      have hto : ∀ (s : Finset ι₂) (G : ι₂ → TensorBimod k A B (ι₁ →₀ A) (ι₂ →₀ B)),
          (∑ y ∈ s, G y).toTensor = ∑ y ∈ s, (G y).toTensor := by
        intro s G
        induction s using Finset.cons_induction with
        | empty => rfl
        | cons u s hu ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          exact congrArg ((G u).toTensor + ·) ih
      change (∑ y ∈ g.support, (⟨Finsupp.single x a ⊗ₜ[k] Finsupp.single y (g y)⟩ :
          TensorBimod k A B (ι₁ →₀ A) (ι₂ →₀ B))).toTensor =
        Finsupp.single x a ⊗ₜ[k] g
      rw [hto, ← TensorProduct.tmul_sum]
      exact congrArg (Finsupp.single x a ⊗ₜ[k] ·) (Finsupp.sum_single g)
    simp_rw [hstep]
    refine tensorBimod_ext ?_
    have hto : ∀ (s : Finset ι₁) (F : ι₁ → TensorBimod k A B (ι₁ →₀ A) (ι₂ →₀ B)),
        (∑ x ∈ s, F x).toTensor = ∑ x ∈ s, (F x).toTensor := by
      intro s F
      induction s using Finset.cons_induction with
      | empty => rfl
      | cons u s hu ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        exact congrArg ((F u).toTensor + ·) ih
    change (∑ x ∈ f.support, (⟨Finsupp.single x (f x) ⊗ₜ[k] g⟩ :
        TensorBimod k A B (ι₁ →₀ A) (ι₂ →₀ B))).toTensor = f ⊗ₜ[k] g
    rw [hto, ← TensorProduct.sum_tmul]
    exact congrArg (· ⊗ₜ[k] g) (Finsupp.sum_single f)
  | add u v ihu ihv =>
    rw [tensorBimod_mk_add, map_add, LinearMap.id_apply, ihu, ihv, LinearMap.id_apply,
      LinearMap.id_apply]

lemma tensorBimod_projective {k A B P₁ P₂ : Type u} [CommRing k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B]
    [AddCommGroup P₁] [AddCommGroup P₂] [Module k P₁] [Module k P₂]
    [Module A P₁] [Module B P₂] [IsScalarTower k A P₁] [IsScalarTower k B P₂]
    (hP₁ : Module.Projective A P₁) (hP₂ : Module.Projective B P₂) :
    Module.Projective (A ⊗[k] B) (TensorBimod k A B P₁ P₂) := by
  obtain ⟨s₁, hs₁⟩ := hP₁
  obtain ⟨s₂, hs₂⟩ := hP₂
  have hfree : Module.Projective (A ⊗[k] B) ((P₁ × P₂) →₀ (A ⊗[k] B)) := inferInstance
  have hmid : Module.Projective (A ⊗[k] B) (TensorBimod k A B (P₁ →₀ A) (P₂ →₀ B)) :=
    Module.Projective.of_split finsuppTensorBimodToFinsupp finsuppToTensorBimod
      finsuppTensorBimod_comp
  refine Module.Projective.of_split
    (TensorBimod.map (k := k) s₁ s₂)
    (TensorBimod.map (k := k) (Finsupp.linearCombination A id) (Finsupp.linearCombination B id)) ?_
  rw [tensorBimod_map_comp]
  have h1 : (Finsupp.linearCombination A id).comp s₁ = LinearMap.id := LinearMap.ext hs₁
  have h2 : (Finsupp.linearCombination B id).comp s₂ = LinearMap.id := LinearMap.ext hs₂
  rw [h1, h2, tensorBimod_map_id]

noncomputable def totalChainTermEquiv {k A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (P₁ : ChainComplex k A) (P₂ : ChainComplex k Aᵐᵒᵖ) (n : ℕ) :
    totalChainTerm P₁ P₂ n ≃ₗ[A ⊗[k] Aᵐᵒᵖ]
      Π₀ i : Fin (n + 1), TensorBimod k A Aᵐᵒᵖ (P₁.obj i.1) (P₂.obj (n - i.1)) where
  toFun x := ∑ i : Fin (n + 1), DFinsupp.single i (x.1 (i.1, n - i.1))
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← DFinsupp.single_add]
    rfl
  map_smul' r x := by
    dsimp only [RingHom.id_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← DFinsupp.single_smul]
    rfl
  invFun f := ⟨∑ i : Fin (n + 1), DFinsupp.single (i.1, n - i.1) (f i), by
    intro pq hpq
    rw [DFinsupp.finset_sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    refine DFinsupp.single_eq_of_ne ?_
    intro heq
    apply hpq
    rw [heq]
    have hi : i.1 ≤ n := Nat.lt_succ_iff.mp i.2
    omega⟩
  left_inv x := by
    refine Subtype.ext (DFinsupp.ext fun pq => ?_)
    rw [DFinsupp.finset_sum_apply]
    rcases pq with ⟨p, q⟩
    by_cases hsum : p + q = n
    · have hp : p < n + 1 := by omega
      have hq : n - p = q := by omega
      subst hq
      let i₀ : Fin (n + 1) := ⟨p, hp⟩
      rw [Finset.sum_eq_single i₀]
      · rw [DFinsupp.single_eq_same, DFinsupp.finset_sum_apply, Finset.sum_eq_single i₀]
        · simp [i₀]
        · intro i _ hi
          exact DFinsupp.single_eq_of_ne (Ne.symm hi)
        · intro hi; exact absurd (Finset.mem_univ i₀) hi
      · intro i _ hi
        refine DFinsupp.single_eq_of_ne ?_
        intro heq
        apply hi
        apply Fin.ext
        exact (congrArg Prod.fst heq).symm
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    · rw [x.2 (p, q) hsum]
      refine Finset.sum_eq_zero fun i _ => ?_
      refine DFinsupp.single_eq_of_ne ?_
      intro heq
      apply hsum
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp only at h1 h2
      have hi : i.1 ≤ n := Nat.lt_succ_iff.mp i.2
      omega
  right_inv f := by
    refine DFinsupp.ext fun i₀ => ?_
    rw [DFinsupp.finset_sum_apply]
    rw [Finset.sum_eq_single i₀]
    · simp only [DFinsupp.single_eq_same]
      rw [DFinsupp.finset_sum_apply, Finset.sum_eq_single i₀]
      · simp
      · intro i _ hi
        refine DFinsupp.single_eq_of_ne ?_
        intro heq
        apply hi
        apply Fin.ext
        exact (congrArg Prod.fst heq).symm
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    · intro i _ hi
      exact DFinsupp.single_eq_of_ne (Ne.symm hi)
    · intro hi; exact absurd (Finset.mem_univ i₀) hi

lemma totalChainTerm_projective {k A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (P₁ : ChainComplex k A) (P₂ : ChainComplex k Aᵐᵒᵖ)
    (hP₁ : ∀ n, Module.Projective A (P₁.obj n))
    (hP₂ : ∀ n, Module.Projective Aᵐᵒᵖ (P₂.obj n)) (n : ℕ) :
    Module.Projective (A ⊗[k] Aᵐᵒᵖ) (totalChainTerm P₁ P₂ n) := by
  haveI : ∀ i : Fin (n + 1), Module.Projective (A ⊗[k] Aᵐᵒᵖ)
      (TensorBimod k A Aᵐᵒᵖ (P₁.obj i.1) (P₂.obj (n - i.1))) :=
    fun i => tensorBimod_projective (hP₁ i.1) (hP₂ (n - i.1))
  exact Module.Projective.of_equiv' (totalChainTermEquiv P₁ P₂ n).symm

end ProjectivePart

section CochainExactness

structure CochainContracting {k R M : Type u} [Field k] [Ring R] [Algebra k R]
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
    (E : CochainComplex k R) (ε : M →ₗ[R] E.obj 0) where
  r : E.obj 0 →ₗ[k] M
  s : ∀ n, E.obj (n + 1) →ₗ[k] E.obj n
  r_eps : ∀ m, r (ε m) = m
  d0_eps : ∀ m, E.d 0 (ε m) = 0
  h0 : ∀ x, ε (r x) + s 0 (E.d 0 x) = x
  hn : ∀ n x, E.d n (s n x) + s (n + 1) (E.d (n + 1) x) = x

lemma cochain_exists_contracting {k R M : Type u} [Field k] [Ring R] [Algebra k R]
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
    (E : CochainComplex k R) (ε : M →ₗ[R] E.obj 0)
    (hinj : Function.Injective ε)
    (h0 : LinearMap.range ε = LinearMap.ker (E.d 0))
    (hn : ∀ n, LinearMap.range (E.d n) = LinearMap.ker (E.d (n + 1))) :
    Nonempty (CochainContracting E ε) := by
  let K : ∀ n, Submodule k (E.obj n) := fun n => LinearMap.ker ((E.d n).restrictScalars k)
  choose C hC using fun n => Submodule.exists_isCompl (K n)
  let p : ∀ n, E.obj n →ₗ[k] K n := fun n => (K n).projectionOnto (C n) (hC n)
  let q : ∀ n, E.obj n →ₗ[k] C n := fun n =>
    (LinearMap.snd k (K n) (C n)).comp (Submodule.prodEquivOfIsCompl (K n) (C n) (hC n)).symm.toLinearMap
  have hdecomp : ∀ n (x : E.obj n), (p n x : E.obj n) + (q n x : E.obj n) = x := by
    intro n x
    exact (Submodule.prodEquivOfIsCompl (K n) (C n) (hC n)).apply_symm_apply x
  let εK : M →ₗ[k] K 0 := {
    toFun := fun m => ⟨ε m, by
      change E.d 0 (ε m) = 0
      have hmem : ε m ∈ LinearMap.ker (E.d 0) := h0 ▸ ⟨m, rfl⟩
      exact hmem⟩
    map_add' := fun m₁ m₂ => Subtype.ext (map_add ε m₁ m₂)
    map_smul' := fun c m => Subtype.ext (map_smul (ε.restrictScalars k) c m)
  }
  have hεK_bij : Function.Bijective εK := by
    refine ⟨fun m₁ m₂ h => hinj (congrArg Subtype.val h), fun ⟨y, hy⟩ => ?_⟩
    have hmem : y ∈ LinearMap.range ε := h0.symm ▸ hy
    obtain ⟨m, hm⟩ := hmem
    exact ⟨m, Subtype.ext hm⟩
  let eM : M ≃ₗ[k] K 0 := LinearEquiv.ofBijective εK hεK_bij
  let dC : ∀ n, C n →ₗ[k] K (n + 1) := fun n => {
    toFun := fun c => ⟨E.d n c.1, E.d_comp n c.1⟩
    map_add' := fun c₁ c₂ => Subtype.ext (map_add (E.d n) c₁.1 c₂.1)
    map_smul' := fun a c => Subtype.ext (map_smul ((E.d n).restrictScalars k) a c.1)
  }
  have hdC_bij : ∀ n, Function.Bijective (dC n) := by
    intro n
    refine ⟨fun c₁ c₂ h => ?_, fun ⟨y, hy⟩ => ?_⟩
    · have hsub : c₁.1 - c₂.1 ∈ K n := by
        change E.d n (c₁.1 - c₂.1) = 0
        rw [map_sub, sub_eq_zero]
        exact congrArg Subtype.val h
      have hmemC : c₁.1 - c₂.1 ∈ C n := Submodule.sub_mem _ c₁.2 c₂.2
      have hzero : c₁.1 - c₂.1 = 0 := by
        have hdisj : K n ⊓ C n = ⊥ := (hC n).inf_eq_bot
        have hmem : c₁.1 - c₂.1 ∈ (⊥ : Submodule k (E.obj n)) := hdisj ▸ ⟨hsub, hmemC⟩
        exact hmem
      exact Subtype.ext (sub_eq_zero.mp hzero)
    · have hmem : y ∈ LinearMap.range (E.d n) := (hn n).symm ▸ hy
      obtain ⟨x, hx⟩ := hmem
      refine ⟨q n x, Subtype.ext ?_⟩
      change E.d n (q n x : E.obj n) = y
      have hdx : E.d n x = E.d n (p n x : E.obj n) + E.d n (q n x : E.obj n) := by
        rw [← map_add]
        exact congrArg (E.d n) (hdecomp n x).symm
      have hdp : E.d n (p n x : E.obj n) = 0 := (p n x).2
      rw [hdp, zero_add] at hdx
      rw [← hdx, hx]
  let eD : ∀ n, C n ≃ₗ[k] K (n + 1) := fun n => LinearEquiv.ofBijective (dC n) (hdC_bij n)
  let r : E.obj 0 →ₗ[k] M := eM.symm.toLinearMap.comp (p 0)
  let s : ∀ n, E.obj (n + 1) →ₗ[k] E.obj n :=
    fun n => (C n).subtype.comp ((eD n).symm.toLinearMap.comp (p (n + 1)))
  refine ⟨{
    r := r
    s := s
    r_eps := fun m => by
      have hmem : ε m ∈ K 0 := (εK m).2
      change eM.symm (p 0 (ε m)) = m
      rw [Submodule.projectionOnto_apply_of_mem_left (hC 0) hmem]
      exact eM.symm_apply_apply m
    d0_eps := fun m => (εK m).2
    h0 := fun x => by
      have h1 : ε (r x) = (p 0 x : E.obj 0) := by
        have := congrArg Subtype.val (eM.apply_symm_apply (p 0 x))
        exact this
      have h2 : s 0 (E.d 0 x) = (q 0 x : E.obj 0) := by
        have hdx : E.d 0 x = (dC 0 (q 0 x) : E.obj 1) := by
          have := congrArg (E.d 0) (hdecomp 0 x)
          rw [map_add] at this
          have hdp : E.d 0 (p 0 x : E.obj 0) = 0 := (p 0 x).2
          rw [hdp] at this
          exact ((zero_add (E.d 0 (q 0 x : E.obj 0))).symm.trans this).symm
        change ((eD 0).symm (p 1 (E.d 0 x)) : E.obj 0) = (q 0 x : E.obj 0)
        rw [hdx, Submodule.projectionOnto_apply_of_mem_left (hC 1) (dC 0 (q 0 x)).2]
        exact congrArg Subtype.val ((eD 0).symm_apply_apply (q 0 x))
      rw [h1, h2, hdecomp]
    hn := fun n x => by
      have h1 : E.d n (s n x) = (p (n + 1) x : E.obj (n + 1)) := by
        have := congrArg Subtype.val ((eD n).apply_symm_apply (p (n + 1) x))
        exact this
      have h2 : s (n + 1) (E.d (n + 1) x) = (q (n + 1) x : E.obj (n + 1)) := by
        have hdx : E.d (n + 1) x = (dC (n + 1) (q (n + 1) x) : E.obj (n + 2)) := by
          have := congrArg (E.d (n + 1)) (hdecomp (n + 1) x)
          rw [map_add] at this
          have hdp : E.d (n + 1) (p (n + 1) x : E.obj (n + 1)) = 0 := (p (n + 1) x).2
          rw [hdp] at this
          exact ((zero_add (E.d (n + 1) (q (n + 1) x : E.obj (n + 1)))).symm.trans this).symm
        change ((eD (n + 1)).symm (p (n + 2) (E.d (n + 1) x)) : E.obj (n + 1)) =
          (q (n + 1) x : E.obj (n + 1))
        rw [hdx, Submodule.projectionOnto_apply_of_mem_left (hC (n + 2)) (dC (n + 1) (q (n + 1) x)).2]
        exact congrArg Subtype.val ((eD (n + 1)).symm_apply_apply (q (n + 1) x))
      rw [h1, h2, hdecomp]
  }⟩

noncomputable def cochainHomotopySingle {k A M N : Type u} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    [Module A M] [Module Aᵐᵒᵖ N] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ N]
    {E₁ : CochainComplex k A} {E₂ : CochainComplex k Aᵐᵒᵖ}
    {ε₁ : M →ₗ[A] E₁.obj 0} {ε₂ : N →ₗ[Aᵐᵒᵖ] E₂.obj 0}
    (h₁ : CochainContracting E₁ ε₁) (h₂ : CochainContracting E₂ ε₂) :
    ∀ pq : ℕ × ℕ,
      TensorBimod k A Aᵐᵒᵖ (E₁.obj pq.1) (E₂.obj pq.2) →ₗ[k] CochainAmbient E₁ E₂
  | (0, 0) => 0
  | (0, q + 1) =>
      (DFinsupp.lsingle (0, q)).comp
        (tensorBimodMapK ((ε₁.restrictScalars k).comp h₁.r) (h₂.s q))
  | (p + 1, q) =>
      (DFinsupp.lsingle (p, q)).comp
        (tensorBimodMapK (h₁.s p) LinearMap.id)

noncomputable def cochainHomotopyAmbient {k A M N : Type u} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    [Module A M] [Module Aᵐᵒᵖ N] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ N]
    {E₁ : CochainComplex k A} {E₂ : CochainComplex k Aᵐᵒᵖ}
    {ε₁ : M →ₗ[A] E₁.obj 0} {ε₂ : N →ₗ[Aᵐᵒᵖ] E₂.obj 0}
    (h₁ : CochainContracting E₁ ε₁) (h₂ : CochainContracting E₂ ε₂) :
    CochainAmbient E₁ E₂ →ₗ[k] CochainAmbient E₁ E₂ :=
  DFinsupp.lsum k (cochainHomotopySingle h₁ h₂)

lemma cochainHomotopyAmbient_mem {k A M N : Type u} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    [Module A M] [Module Aᵐᵒᵖ N] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ N]
    {E₁ : CochainComplex k A} {E₂ : CochainComplex k Aᵐᵒᵖ}
    {ε₁ : M →ₗ[A] E₁.obj 0} {ε₂ : N →ₗ[Aᵐᵒᵖ] E₂.obj 0}
    (h₁ : CochainContracting E₁ ε₁) (h₂ : CochainContracting E₂ ε₂)
    {n : ℕ} {y : CochainAmbient E₁ E₂}
    (hy : y ∈ totalCochainTerm E₁ E₂ (n + 1)) :
    cochainHomotopyAmbient h₁ h₂ y ∈ totalCochainTerm E₁ E₂ n := by
  induction y using DFinsupp.induction with
  | h0 => simp only [map_zero, Submodule.zero_mem]
  | ha pq z y₀ hne hzero ih =>
    have hsum : pq.1 + pq.2 = n + 1 := by
      by_contra hne_sum
      have h0 := hy pq hne_sum
      simp [hne] at h0
      exact hzero h0
    have hy₀ : y₀ ∈ totalCochainTerm E₁ E₂ (n + 1) := by
      intro pq' hpq'
      have hval := hy pq' hpq'
      by_cases heq : pq' = pq
      · subst heq; exact hne
      · rw [DFinsupp.add_apply, DFinsupp.single_eq_of_ne heq, zero_add] at hval
        exact hval
    rw [map_add]
    refine Submodule.add_mem _ ?_ (ih hy₀)
    simp only [cochainHomotopyAmbient, DFinsupp.lsum_single]
    rcases pq with ⟨p, q⟩
    cases p with
    | zero =>
      cases q with
      | zero => simp [cochainHomotopySingle]
      | succ q =>
        intro pq' hpq'
        simp only [cochainHomotopySingle, LinearMap.coe_comp, Function.comp_apply,
          DFinsupp.lsingle_apply]
        rw [DFinsupp.single_apply]
        split_ifs with heq
        · subst heq; omega
        · rfl
    | succ p =>
      intro pq' hpq'
      simp only [cochainHomotopySingle, LinearMap.coe_comp, Function.comp_apply,
        DFinsupp.lsingle_apply]
      rw [DFinsupp.single_apply]
      split_ifs with heq
      · subst heq; omega
      · rfl

set_option maxHeartbeats 800000 in
lemma cochain_exactness {k A M N : Type u} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    [Module A M] [Module Aᵐᵒᵖ N] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ N]
    (E₁ : CochainComplex k A) (ε₁ : M →ₗ[A] E₁.obj 0)
    (E₂ : CochainComplex k Aᵐᵒᵖ) (ε₂ : N →ₗ[Aᵐᵒᵖ] E₂.obj 0)
    (h₁ : CochainContracting E₁ ε₁) (h₂ : CochainContracting E₂ ε₂) :
    Function.Injective (tensorCochainAug E₁ E₂ ε₁ ε₂) ∧
    LinearMap.range (tensorCochainAug E₁ E₂ ε₁ ε₂) = LinearMap.ker ((tensorCochain E₁ E₂).d 0) ∧
    (∀ n, LinearMap.range ((tensorCochain E₁ E₂).d n) =
      LinearMap.ker ((tensorCochain E₁ E₂).d (n + 1))) := by
  let D := totalCochainDiffAmbient E₁ E₂
  let S := cochainHomotopyAmbient h₁ h₂
  have hD_single : ∀ (pq : ℕ × ℕ) (z : TensorBimod k A Aᵐᵒᵖ (E₁.obj pq.1) (E₂.obj pq.2)),
      D (DFinsupp.single pq z) =
        DFinsupp.single (pq.1 + 1, pq.2)
          (TensorBimod.map (E₁.d pq.1) (LinearMap.id : E₂.obj pq.2 →ₗ[Aᵐᵒᵖ] E₂.obj pq.2) z) +
        ((-1 : ℤ) ^ pq.1) •
          DFinsupp.single (pq.1, pq.2 + 1)
            (TensorBimod.map (LinearMap.id : E₁.obj pq.1 →ₗ[A] E₁.obj pq.1) (E₂.d pq.2) z) :=
    fun pq z => by simp [D, totalCochainDiffAmbient]
  have hS_single : ∀ (pq : ℕ × ℕ) (z : TensorBimod k A Aᵐᵒᵖ (E₁.obj pq.1) (E₂.obj pq.2)),
      S (DFinsupp.single pq z) = cochainHomotopySingle h₁ h₂ pq z :=
    fun pq z => by simp [S, cochainHomotopyAmbient]
  let R : CochainAmbient E₁ E₂ →ₗ[k] TensorBimod k A Aᵐᵒᵖ M N :=
    (tensorBimodMapK h₁.r h₂.r).comp (DFinsupp.lapply (0, 0))
  have hR_aug : ∀ z, R (tensorCochainAug E₁ E₂ ε₁ ε₂ z).1 = z := by
    intro ⟨t⟩
    induction t using TensorProduct.induction_on with
    | zero =>
      rw [tensorBimod_mk_zero, map_zero]
      change R 0 = 0
      rw [map_zero]
    | tmul m n =>
      change tensorBimodMapK h₁.r h₂.r
          ((DFinsupp.single (0, 0) (TensorBimod.mk (ε₁ m ⊗ₜ[k] ε₂ n)) :
            CochainAmbient E₁ E₂) (0, 0)) = ⟨m ⊗ₜ[k] n⟩
      rw [DFinsupp.single_eq_same, tensorBimodMapK_mk_tmul, h₁.r_eps, h₂.r_eps]
    | add u v ihu ihv =>
      rw [tensorBimod_mk_add, map_add]
      change R ((tensorCochainAug E₁ E₂ ε₁ ε₂ ⟨u⟩).1 + (tensorCochainAug E₁ E₂ ε₁ ε₂ ⟨v⟩).1) = _
      rw [map_add, ihu, ihv]
  have hinj : Function.Injective (tensorCochainAug E₁ E₂ ε₁ ε₂) := by
    intro z₁ z₂ h
    have := congrArg (fun w : (tensorCochain E₁ E₂).obj 0 => R w.1) h
    rw [hR_aug, hR_aug] at this
    exact this
  have hD_aug : ∀ z, D (tensorCochainAug E₁ E₂ ε₁ ε₂ z).1 = 0 := by
    intro ⟨t⟩
    induction t using TensorProduct.induction_on with
    | zero =>
      rw [tensorBimod_mk_zero, map_zero]
      change D 0 = 0
      rw [map_zero]
    | tmul m n =>
      change D (DFinsupp.single (0, 0) ⟨ε₁ m ⊗ₜ[k] ε₂ n⟩) = 0
      rw [hD_single]
      have h1 : TensorBimod.map (E₁.d 0) (LinearMap.id : E₂.obj 0 →ₗ[Aᵐᵒᵖ] E₂.obj 0)
          ⟨ε₁ m ⊗ₜ[k] ε₂ n⟩ = 0 := by
        rw [tensorBimod_map_mk_tmul, h₁.d0_eps]
        exact tensorBimod_ext (TensorProduct.zero_tmul _ _)
      have h2 : TensorBimod.map (LinearMap.id : E₁.obj 0 →ₗ[A] E₁.obj 0) (E₂.d 0)
          ⟨ε₁ m ⊗ₜ[k] ε₂ n⟩ = 0 := by
        rw [tensorBimod_map_mk_tmul, h₂.d0_eps]
        exact tensorBimod_ext (TensorProduct.tmul_zero _ _)
      rw [h1, h2, DFinsupp.single_zero, DFinsupp.single_zero, smul_zero, add_zero]
    | add u v ihu ihv =>
      rw [tensorBimod_mk_add, map_add]
      change D ((tensorCochainAug E₁ E₂ ε₁ ε₂ ⟨u⟩).1 + (tensorCochainAug E₁ E₂ ε₁ ε₂ ⟨v⟩).1) = 0
      rw [map_add, ihu, ihv, add_zero]
  have hdeg0_tmul : ∀ (u : E₁.obj 0) (v : E₂.obj 0),
      (tensorCochainAug E₁ E₂ ε₁ ε₂ (R (DFinsupp.single (0, 0) ⟨u ⊗ₜ[k] v⟩))).1 +
        S (D (DFinsupp.single (0, 0) ⟨u ⊗ₜ[k] v⟩)) =
      DFinsupp.single (0, 0) ⟨u ⊗ₜ[k] v⟩ := by
    intro u v
    rw [hD_single, map_add, map_zsmul, hS_single, hS_single]
    simp only [cochainHomotopySingle, LinearMap.coe_comp, Function.comp_apply,
      DFinsupp.lsingle_apply, pow_zero, one_zsmul]
    change (DFinsupp.single (0, 0) (TensorBimod.mk (ε₁ (h₁.r u) ⊗ₜ[k] ε₂ (h₂.r v))) +
      (DFinsupp.single (0, 0) (TensorBimod.mk (h₁.s 0 (E₁.d 0 u) ⊗ₜ[k] v)) +
        DFinsupp.single (0, 0) (TensorBimod.mk (ε₁ (h₁.r u) ⊗ₜ[k] h₂.s 0 (E₂.d 0 v)))) :
      CochainAmbient E₁ E₂) =
      DFinsupp.single (0, 0) (TensorBimod.mk (u ⊗ₜ[k] v))
    rw [← DFinsupp.single_add, ← DFinsupp.single_add]
    refine congrArg (DFinsupp.single (0, 0)) (tensorBimod_ext ?_)
    change ε₁ (h₁.r u) ⊗ₜ[k] ε₂ (h₂.r v) +
        (h₁.s 0 (E₁.d 0 u) ⊗ₜ[k] v + ε₁ (h₁.r u) ⊗ₜ[k] h₂.s 0 (E₂.d 0 v)) =
      u ⊗ₜ[k] v
    calc ε₁ (h₁.r u) ⊗ₜ[k] ε₂ (h₂.r v) +
          (h₁.s 0 (E₁.d 0 u) ⊗ₜ[k] v + ε₁ (h₁.r u) ⊗ₜ[k] h₂.s 0 (E₂.d 0 v))
        = (ε₁ (h₁.r u) ⊗ₜ[k] ε₂ (h₂.r v) + ε₁ (h₁.r u) ⊗ₜ[k] h₂.s 0 (E₂.d 0 v)) +
            h₁.s 0 (E₁.d 0 u) ⊗ₜ[k] v := by abel
      _ = ε₁ (h₁.r u) ⊗ₜ[k] (ε₂ (h₂.r v) + h₂.s 0 (E₂.d 0 v)) +
            h₁.s 0 (E₁.d 0 u) ⊗ₜ[k] v := by rw [← TensorProduct.tmul_add]
      _ = ε₁ (h₁.r u) ⊗ₜ[k] v + h₁.s 0 (E₁.d 0 u) ⊗ₜ[k] v := by rw [h₂.h0]
      _ = (ε₁ (h₁.r u) + h₁.s 0 (E₁.d 0 u)) ⊗ₜ[k] v := by rw [← TensorProduct.add_tmul]
      _ = u ⊗ₜ[k] v := by rw [h₁.h0]
  have hdeg0 : ∀ (y : CochainAmbient E₁ E₂), y ∈ totalCochainTerm E₁ E₂ 0 →
      (tensorCochainAug E₁ E₂ ε₁ ε₂ (R y)).1 + S (D y) = y := by
    intro y hy
    have hy0 : y = DFinsupp.single (0, 0) (y (0, 0)) := by
      refine DFinsupp.ext fun pq => ?_
      by_cases hpq : pq = (0, 0)
      · subst hpq; simp
      · rw [DFinsupp.single_eq_of_ne hpq]
        exact hy pq (fun h => hpq (by rcases pq with ⟨p, q⟩; ext <;> dsimp only at h ⊢ <;> omega))
    rw [hy0]
    generalize y (0, 0) = z
    obtain ⟨t⟩ := z
    induction t using TensorProduct.induction_on with
    | zero =>
      rw [tensorBimod_mk_zero, DFinsupp.single_zero, map_zero, map_zero, map_zero, map_zero]
      rfl
    | tmul u v => exact hdeg0_tmul u v
    | add a b iha ihb =>
      rw [tensorBimod_mk_add, DFinsupp.single_add, map_add, map_add, map_add, map_add]
      change ((tensorCochainAug E₁ E₂ ε₁ ε₂ (R (DFinsupp.single (0, 0) ⟨a⟩))).1 +
          (tensorCochainAug E₁ E₂ ε₁ ε₂ (R (DFinsupp.single (0, 0) ⟨b⟩))).1) +
        (S (D (DFinsupp.single (0, 0) ⟨a⟩)) + S (D (DFinsupp.single (0, 0) ⟨b⟩))) = _
      calc _ = ((tensorCochainAug E₁ E₂ ε₁ ε₂ (R (DFinsupp.single (0, 0) ⟨a⟩))).1 +
              S (D (DFinsupp.single (0, 0) ⟨a⟩))) +
            ((tensorCochainAug E₁ E₂ ε₁ ε₂ (R (DFinsupp.single (0, 0) ⟨b⟩))).1 +
              S (D (DFinsupp.single (0, 0) ⟨b⟩))) := by abel
        _ = DFinsupp.single (0, 0) ⟨a⟩ + DFinsupp.single (0, 0) ⟨b⟩ := by rw [iha, ihb]
  have hpos_tmul : ∀ (p q : ℕ) (hpq : p + q ≠ 0) (u : E₁.obj p) (v : E₂.obj q),
      D (S (DFinsupp.single (p, q) ⟨u ⊗ₜ[k] v⟩)) +
        S (D (DFinsupp.single (p, q) ⟨u ⊗ₜ[k] v⟩)) =
      DFinsupp.single (p, q) ⟨u ⊗ₜ[k] v⟩ := by
    intro p q hpq u v
    cases p with
    | zero =>
      cases q with
      | zero => exact absurd rfl hpq
      | succ q =>
        rw [hS_single, hD_single, map_add, map_zsmul, hS_single, hS_single]
        simp only [cochainHomotopySingle, LinearMap.coe_comp, Function.comp_apply,
          DFinsupp.lsingle_apply, pow_zero, one_zsmul]
        rw [hD_single]
        have hzero : TensorBimod.map (E₁.d 0) (LinearMap.id : E₂.obj q →ₗ[Aᵐᵒᵖ] E₂.obj q)
            (tensorBimodMapK ((ε₁.restrictScalars k).comp h₁.r) (h₂.s q) ⟨u ⊗ₜ[k] v⟩) = 0 := by
          change (⟨E₁.d 0 (ε₁ (h₁.r u)) ⊗ₜ[k] h₂.s q v⟩ :
            TensorBimod k A Aᵐᵒᵖ (E₁.obj 1) (E₂.obj q)) = 0
          rw [h₁.d0_eps]
          exact tensorBimod_ext (TensorProduct.zero_tmul _ _)
        rw [hzero, DFinsupp.single_zero, zero_add, pow_zero, one_zsmul]
        change (DFinsupp.single (0, q + 1) (TensorBimod.mk (ε₁ (h₁.r u) ⊗ₜ[k] E₂.d q (h₂.s q v))) +
          (DFinsupp.single (0, q + 1) (TensorBimod.mk (h₁.s 0 (E₁.d 0 u) ⊗ₜ[k] v)) +
            DFinsupp.single (0, q + 1)
              (TensorBimod.mk (ε₁ (h₁.r u) ⊗ₜ[k] h₂.s (q + 1) (E₂.d (q + 1) v)))) :
          CochainAmbient E₁ E₂) =
          DFinsupp.single (0, q + 1) (TensorBimod.mk (u ⊗ₜ[k] v))
        rw [← DFinsupp.single_add, ← DFinsupp.single_add]
        refine congrArg (DFinsupp.single (0, q + 1)) (tensorBimod_ext ?_)
        change ε₁ (h₁.r u) ⊗ₜ[k] E₂.d q (h₂.s q v) +
            (h₁.s 0 (E₁.d 0 u) ⊗ₜ[k] v + ε₁ (h₁.r u) ⊗ₜ[k] h₂.s (q + 1) (E₂.d (q + 1) v)) =
          u ⊗ₜ[k] v
        calc _ = (ε₁ (h₁.r u) ⊗ₜ[k] E₂.d q (h₂.s q v) +
              ε₁ (h₁.r u) ⊗ₜ[k] h₂.s (q + 1) (E₂.d (q + 1) v)) +
              h₁.s 0 (E₁.d 0 u) ⊗ₜ[k] v := by abel
          _ = ε₁ (h₁.r u) ⊗ₜ[k] (E₂.d q (h₂.s q v) + h₂.s (q + 1) (E₂.d (q + 1) v)) +
              h₁.s 0 (E₁.d 0 u) ⊗ₜ[k] v := by rw [← TensorProduct.tmul_add]
          _ = ε₁ (h₁.r u) ⊗ₜ[k] v + h₁.s 0 (E₁.d 0 u) ⊗ₜ[k] v := by rw [h₂.hn]
          _ = (ε₁ (h₁.r u) + h₁.s 0 (E₁.d 0 u)) ⊗ₜ[k] v := by rw [← TensorProduct.add_tmul]
          _ = u ⊗ₜ[k] v := by rw [h₁.h0]
    | succ p =>
      rw [hS_single, hD_single, map_add, map_zsmul, hS_single, hS_single]
      simp only [cochainHomotopySingle, LinearMap.coe_comp, Function.comp_apply,
        DFinsupp.lsingle_apply]
      rw [hD_single]
      change ((DFinsupp.single (p + 1, q) (TensorBimod.mk (E₁.d p (h₁.s p u) ⊗ₜ[k] v)) +
          ((-1 : ℤ) ^ p) • DFinsupp.single (p, q + 1) (TensorBimod.mk (h₁.s p u ⊗ₜ[k] E₂.d q v))) +
        (DFinsupp.single (p + 1, q) (TensorBimod.mk (h₁.s (p + 1) (E₁.d (p + 1) u) ⊗ₜ[k] v)) +
          ((-1 : ℤ) ^ (p + 1)) •
            DFinsupp.single (p, q + 1) (TensorBimod.mk (h₁.s p u ⊗ₜ[k] E₂.d q v))) :
        CochainAmbient E₁ E₂) =
        DFinsupp.single (p + 1, q) (TensorBimod.mk (u ⊗ₜ[k] v))
      have hsign : (-1 : ℤ) ^ p + (-1 : ℤ) ^ (p + 1) = 0 := by rw [pow_succ]; ring
      calc _ = (DFinsupp.single (p + 1, q) (TensorBimod.mk (E₁.d p (h₁.s p u) ⊗ₜ[k] v)) +
            DFinsupp.single (p + 1, q) (TensorBimod.mk (h₁.s (p + 1) (E₁.d (p + 1) u) ⊗ₜ[k] v))) +
          (((-1 : ℤ) ^ p) •
              DFinsupp.single (p, q + 1) (TensorBimod.mk (h₁.s p u ⊗ₜ[k] E₂.d q v)) +
            ((-1 : ℤ) ^ (p + 1)) •
              DFinsupp.single (p, q + 1) (TensorBimod.mk (h₁.s p u ⊗ₜ[k] E₂.d q v))) := by abel
        _ = DFinsupp.single (p + 1, q)
              (TensorBimod.mk (E₁.d p (h₁.s p u) ⊗ₜ[k] v) +
                TensorBimod.mk (h₁.s (p + 1) (E₁.d (p + 1) u) ⊗ₜ[k] v)) +
            (((-1 : ℤ) ^ p + (-1 : ℤ) ^ (p + 1)) •
              DFinsupp.single (p, q + 1) (TensorBimod.mk (h₁.s p u ⊗ₜ[k] E₂.d q v))) := by
            rw [← DFinsupp.single_add, ← add_zsmul]
        _ = DFinsupp.single (p + 1, q) (TensorBimod.mk (u ⊗ₜ[k] v)) := by
            rw [hsign, zero_zsmul, add_zero]
            refine congrArg (DFinsupp.single (p + 1, q)) (tensorBimod_ext ?_)
            change E₁.d p (h₁.s p u) ⊗ₜ[k] v + h₁.s (p + 1) (E₁.d (p + 1) u) ⊗ₜ[k] v = u ⊗ₜ[k] v
            rw [← TensorProduct.add_tmul, h₁.hn]
      rfl
  have hpos : ∀ {n : ℕ} (y : CochainAmbient E₁ E₂), y ∈ totalCochainTerm E₁ E₂ (n + 1) →
      D (S y) + S (D y) = y := by
    intro n y hy
    induction y using DFinsupp.induction with
    | h0 => simp only [map_zero, add_zero]
    | ha pq z y₀ hne hzero ih =>
      have hsum : pq.1 + pq.2 = n + 1 := by
        by_contra hne_sum
        have h0 := hy pq hne_sum
        simp [hne] at h0
        exact hzero h0
      have hy₀ : y₀ ∈ totalCochainTerm E₁ E₂ (n + 1) := by
        intro pq' hpq'
        have hval := hy pq' hpq'
        by_cases heq : pq' = pq
        · subst heq; exact hne
        · rw [DFinsupp.add_apply, DFinsupp.single_eq_of_ne heq, zero_add] at hval
          exact hval
      rw [map_add, map_add, map_add, map_add]
      have hsingle_eq : D (S (DFinsupp.single pq z)) + S (D (DFinsupp.single pq z)) =
          DFinsupp.single pq z := by
        rcases pq with ⟨p, q⟩
        have hpq : p + q ≠ 0 := by omega
        clear hzero hy hsum hy₀ hne ih
        obtain ⟨t⟩ := z
        induction t using TensorProduct.induction_on with
        | zero => simp only [tensorBimod_mk_zero, DFinsupp.single_zero, map_zero, add_zero]
        | tmul u v => exact hpos_tmul p q hpq u v
        | add a b iha ihb =>
          rw [tensorBimod_mk_add, DFinsupp.single_add, map_add, map_add, map_add, map_add]
          calc _ = (D (S (DFinsupp.single (p, q) ⟨a⟩)) + S (D (DFinsupp.single (p, q) ⟨a⟩))) +
                (D (S (DFinsupp.single (p, q) ⟨b⟩)) + S (D (DFinsupp.single (p, q) ⟨b⟩))) := by abel
            _ = DFinsupp.single (p, q) ⟨a⟩ + DFinsupp.single (p, q) ⟨b⟩ := by rw [iha, ihb]
      calc _ = (D (S (DFinsupp.single pq z)) + S (D (DFinsupp.single pq z))) +
            (D (S y₀) + S (D y₀)) := by abel
        _ = DFinsupp.single pq z + y₀ := by rw [hsingle_eq, ih hy₀]
  refine ⟨hinj, ?_, ?_⟩
  · ext x
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨z, rfl⟩
      exact Subtype.ext (hD_aug z)
    · intro hx
      refine ⟨R x.1, Subtype.ext ?_⟩
      have hDx : D x.1 = 0 := congrArg Subtype.val hx
      have h := hdeg0 x.1 x.2
      rw [hDx, map_zero, add_zero] at h
      exact h
  · intro n
    ext x
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨y, rfl⟩
      exact (tensorCochain E₁ E₂).d_comp n y
    · intro hx
      refine ⟨⟨S x.1, cochainHomotopyAmbient_mem h₁ h₂ x.2⟩, Subtype.ext ?_⟩
      have hDx : D x.1 = 0 := congrArg Subtype.val hx
      have h := hpos x.1 x.2
      rw [hDx, map_zero, add_zero] at h
      exact h

end CochainExactness

section ChainExactness

structure ChainContracting {k R M : Type u} [Field k] [Ring R] [Algebra k R]
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
    (P : ChainComplex k R) (π : P.obj 0 →ₗ[R] M) where
  σ : M →ₗ[k] P.obj 0
  s : ∀ n, P.obj n →ₗ[k] P.obj (n + 1)
  pi_sigma : ∀ m, π (σ m) = m
  pi_d0 : ∀ x, π (P.d 0 x) = 0
  h0 : ∀ x, σ (π x) + P.d 0 (s 0 x) = x
  hn : ∀ n x, s n (P.d n x) + P.d (n + 1) (s (n + 1) x) = x

lemma chain_exists_contracting {k R M : Type u} [Field k] [Ring R] [Algebra k R]
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
    (P : ChainComplex k R) (π : P.obj 0 →ₗ[R] M)
    (hsurj : Function.Surjective π)
    (h0 : LinearMap.range (P.d 0) = LinearMap.ker π)
    (hn : ∀ n, LinearMap.range (P.d (n + 1)) = LinearMap.ker (P.d n)) :
    Nonempty (ChainContracting P π) := by
  let K : ∀ n, Submodule k (P.obj n)
    | 0 => LinearMap.ker (π.restrictScalars k)
    | n + 1 => LinearMap.ker ((P.d n).restrictScalars k)
  choose C hC using fun n => Submodule.exists_isCompl (K n)
  let p : ∀ n, P.obj n →ₗ[k] K n := fun n => (K n).projectionOnto (C n) (hC n)
  let q : ∀ n, P.obj n →ₗ[k] C n := fun n =>
    (LinearMap.snd k (K n) (C n)).comp (Submodule.prodEquivOfIsCompl (K n) (C n) (hC n)).symm.toLinearMap
  have hdecomp : ∀ n (x : P.obj n), (p n x : P.obj n) + (q n x : P.obj n) = x := by
    intro n x
    exact (Submodule.prodEquivOfIsCompl (K n) (C n) (hC n)).apply_symm_apply x
  let πC : C 0 →ₗ[k] M := (π.restrictScalars k).comp (C 0).subtype
  have hπC_bij : Function.Bijective πC := by
    refine ⟨fun c₁ c₂ h => ?_, fun m => ?_⟩
    · have hsub : c₁.1 - c₂.1 ∈ K 0 := by
        change π (c₁.1 - c₂.1) = 0
        rw [map_sub, sub_eq_zero]
        exact h
      have hmemC : c₁.1 - c₂.1 ∈ C 0 := Submodule.sub_mem _ c₁.2 c₂.2
      have hzero : c₁.1 - c₂.1 = 0 := by
        have hdisj : K 0 ⊓ C 0 = ⊥ := (hC 0).inf_eq_bot
        have hmem : c₁.1 - c₂.1 ∈ (⊥ : Submodule k (P.obj 0)) := hdisj ▸ ⟨hsub, hmemC⟩
        exact hmem
      exact Subtype.ext (sub_eq_zero.mp hzero)
    · obtain ⟨x, hx⟩ := hsurj m
      refine ⟨q 0 x, ?_⟩
      change π (q 0 x : P.obj 0) = m
      have hpx : π x = π (p 0 x : P.obj 0) + π (q 0 x : P.obj 0) := by
        rw [← map_add]
        exact congrArg π (hdecomp 0 x).symm
      have hpk : π (p 0 x : P.obj 0) = 0 := (p 0 x).2
      rw [hpk, zero_add] at hpx
      rw [← hpx, hx]
  let eM : C 0 ≃ₗ[k] M := LinearEquiv.ofBijective πC hπC_bij
  have hd_mem : ∀ n (x : P.obj (n + 1)), P.d n x ∈ K n := by
    intro n x
    cases n with
    | zero =>
      change π (P.d 0 x) = 0
      have hmem : P.d 0 x ∈ LinearMap.ker π := h0 ▸ ⟨x, rfl⟩
      exact hmem
    | succ n =>
      exact P.d_comp n x
  let dC : ∀ n, C (n + 1) →ₗ[k] K n := fun n => {
    toFun := fun c => ⟨P.d n c.1, hd_mem n c.1⟩
    map_add' := fun c₁ c₂ => Subtype.ext (map_add (P.d n) c₁.1 c₂.1)
    map_smul' := fun a c => Subtype.ext (map_smul ((P.d n).restrictScalars k) a c.1)
  }
  have hdC_bij : ∀ n, Function.Bijective (dC n) := by
    intro n
    refine ⟨fun c₁ c₂ h => ?_, fun ⟨y, hy⟩ => ?_⟩
    · have hsub : c₁.1 - c₂.1 ∈ K (n + 1) := by
        change P.d n (c₁.1 - c₂.1) = 0
        rw [map_sub, sub_eq_zero]
        exact congrArg Subtype.val h
      have hmemC : c₁.1 - c₂.1 ∈ C (n + 1) := Submodule.sub_mem _ c₁.2 c₂.2
      have hzero : c₁.1 - c₂.1 = 0 := by
        have hdisj : K (n + 1) ⊓ C (n + 1) = ⊥ := (hC (n + 1)).inf_eq_bot
        have hmem : c₁.1 - c₂.1 ∈ (⊥ : Submodule k (P.obj (n + 1))) := hdisj ▸ ⟨hsub, hmemC⟩
        exact hmem
      exact Subtype.ext (sub_eq_zero.mp hzero)
    · have hmem : y ∈ LinearMap.range (P.d n) := by
        cases n with
        | zero => exact h0.symm ▸ hy
        | succ n => exact (hn n).symm ▸ hy
      obtain ⟨x, hx⟩ := hmem
      refine ⟨q (n + 1) x, Subtype.ext ?_⟩
      change P.d n (q (n + 1) x : P.obj (n + 1)) = y
      have hdx : P.d n x = P.d n (p (n + 1) x : P.obj (n + 1)) +
          P.d n (q (n + 1) x : P.obj (n + 1)) := by
        rw [← map_add]
        exact congrArg (P.d n) (hdecomp (n + 1) x).symm
      have hdp : P.d n (p (n + 1) x : P.obj (n + 1)) = 0 := (p (n + 1) x).2
      rw [hdp, zero_add] at hdx
      rw [← hdx, hx]
  let eD : ∀ n, C (n + 1) ≃ₗ[k] K n := fun n => LinearEquiv.ofBijective (dC n) (hdC_bij n)
  let σ : M →ₗ[k] P.obj 0 := (C 0).subtype.comp eM.symm.toLinearMap
  let s : ∀ n, P.obj n →ₗ[k] P.obj (n + 1) :=
    fun n => (C (n + 1)).subtype.comp ((eD n).symm.toLinearMap.comp (p n))
  refine ⟨{
    σ := σ
    s := s
    pi_sigma := fun m => eM.apply_symm_apply m
    pi_d0 := fun x => hd_mem 0 x
    h0 := fun x => by
      have h1 : σ (π x) = (q 0 x : P.obj 0) := by
        have hpx : π x = πC (q 0 x) := by
          have := congrArg π (hdecomp 0 x)
          rw [map_add] at this
          have hpk : π (p 0 x : P.obj 0) = 0 := (p 0 x).2
          rw [hpk, zero_add] at this
          exact this.symm
        change (eM.symm (π x) : P.obj 0) = (q 0 x : P.obj 0)
        rw [hpx]
        exact congrArg Subtype.val (eM.symm_apply_apply (q 0 x))
      have h2 : P.d 0 (s 0 x) = (p 0 x : P.obj 0) :=
        congrArg Subtype.val ((eD 0).apply_symm_apply (p 0 x))
      rw [h1, h2]
      exact (add_comm _ _).trans (hdecomp 0 x)
    hn := fun n x => by
      have h1 : s n (P.d n x) = (q (n + 1) x : P.obj (n + 1)) := by
        have hdx : P.d n x = (dC n (q (n + 1) x) : P.obj n) := by
          have := congrArg (P.d n) (hdecomp (n + 1) x)
          rw [map_add] at this
          have hdp : P.d n (p (n + 1) x : P.obj (n + 1)) = 0 := (p (n + 1) x).2
          rw [hdp, zero_add] at this
          exact this.symm
        change ((eD n).symm (p n (P.d n x)) : P.obj (n + 1)) = (q (n + 1) x : P.obj (n + 1))
        rw [hdx, Submodule.projectionOnto_apply_of_mem_left (hC n) (dC n (q (n + 1) x)).2]
        exact congrArg Subtype.val ((eD n).symm_apply_apply (q (n + 1) x))
      have h2 : P.d (n + 1) (s (n + 1) x) = (p (n + 1) x : P.obj (n + 1)) :=
        congrArg Subtype.val ((eD (n + 1)).apply_symm_apply (p (n + 1) x))
      rw [h1, h2]
      exact (add_comm _ _).trans (hdecomp (n + 1) x)
  }⟩

noncomputable def chainHomotopySingle {k A M N : Type u} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    [Module A M] [Module Aᵐᵒᵖ N] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ N]
    {P₁ : ChainComplex k A} {P₂ : ChainComplex k Aᵐᵒᵖ}
    {π₁ : P₁.obj 0 →ₗ[A] M} {π₂ : P₂.obj 0 →ₗ[Aᵐᵒᵖ] N}
    (h₁ : ChainContracting P₁ π₁) (h₂ : ChainContracting P₂ π₂) :
    ∀ pq : ℕ × ℕ,
      TensorBimod k A Aᵐᵒᵖ (P₁.obj pq.1) (P₂.obj pq.2) →ₗ[k] ChainAmbient P₁ P₂
  | (0, q) =>
      (DFinsupp.lsingle (1, q)).comp (tensorBimodMapK (h₁.s 0) LinearMap.id) +
      (DFinsupp.lsingle (0, q + 1)).comp
        (tensorBimodMapK (h₁.σ.comp (π₁.restrictScalars k)) (h₂.s q))
  | (p + 1, q) =>
      (DFinsupp.lsingle (p + 2, q)).comp (tensorBimodMapK (h₁.s (p + 1)) LinearMap.id)

noncomputable def chainHomotopyAmbient {k A M N : Type u} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    [Module A M] [Module Aᵐᵒᵖ N] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ N]
    {P₁ : ChainComplex k A} {P₂ : ChainComplex k Aᵐᵒᵖ}
    {π₁ : P₁.obj 0 →ₗ[A] M} {π₂ : P₂.obj 0 →ₗ[Aᵐᵒᵖ] N}
    (h₁ : ChainContracting P₁ π₁) (h₂ : ChainContracting P₂ π₂) :
    ChainAmbient P₁ P₂ →ₗ[k] ChainAmbient P₁ P₂ :=
  DFinsupp.lsum k (chainHomotopySingle h₁ h₂)

lemma chainHomotopyAmbient_mem {k A M N : Type u} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    [Module A M] [Module Aᵐᵒᵖ N] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ N]
    {P₁ : ChainComplex k A} {P₂ : ChainComplex k Aᵐᵒᵖ}
    {π₁ : P₁.obj 0 →ₗ[A] M} {π₂ : P₂.obj 0 →ₗ[Aᵐᵒᵖ] N}
    (h₁ : ChainContracting P₁ π₁) (h₂ : ChainContracting P₂ π₂)
    {n : ℕ} {y : ChainAmbient P₁ P₂}
    (hy : y ∈ totalChainTerm P₁ P₂ n) :
    chainHomotopyAmbient h₁ h₂ y ∈ totalChainTerm P₁ P₂ (n + 1) := by
  induction y using DFinsupp.induction with
  | h0 => simp only [map_zero, Submodule.zero_mem]
  | ha pq z y₀ hne hzero ih =>
    have hsum : pq.1 + pq.2 = n := by
      by_contra hne_sum
      have h0 := hy pq hne_sum
      simp [hne] at h0
      exact hzero h0
    have hy₀ : y₀ ∈ totalChainTerm P₁ P₂ n := by
      intro pq' hpq'
      have hval := hy pq' hpq'
      by_cases heq : pq' = pq
      · subst heq; exact hne
      · rw [DFinsupp.add_apply, DFinsupp.single_eq_of_ne heq, zero_add] at hval
        exact hval
    rw [map_add]
    refine Submodule.add_mem _ ?_ (ih hy₀)
    simp only [chainHomotopyAmbient, DFinsupp.lsum_single]
    rcases pq with ⟨p, q⟩
    cases p with
    | zero =>
      refine Submodule.add_mem _ ?_ ?_
      · intro pq' hpq'
        simp only [LinearMap.coe_comp, Function.comp_apply, DFinsupp.lsingle_apply]
        rw [DFinsupp.single_apply]
        split_ifs with heq
        · subst heq; omega
        · rfl
      · intro pq' hpq'
        simp only [LinearMap.coe_comp, Function.comp_apply, DFinsupp.lsingle_apply]
        rw [DFinsupp.single_apply]
        split_ifs with heq
        · subst heq; omega
        · rfl
    | succ p =>
      intro pq' hpq'
      simp only [chainHomotopySingle, LinearMap.coe_comp, Function.comp_apply,
        DFinsupp.lsingle_apply]
      rw [DFinsupp.single_apply]
      split_ifs with heq
      · subst heq; omega
      · rfl

set_option maxHeartbeats 800000 in
lemma chain_homotopy_pos_tmul {k A M N : Type u} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    [Module A M] [Module Aᵐᵒᵖ N] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ N]
    (P₁ : ChainComplex k A) (π₁ : P₁.obj 0 →ₗ[A] M)
    (P₂ : ChainComplex k Aᵐᵒᵖ) (π₂ : P₂.obj 0 →ₗ[Aᵐᵒᵖ] N)
    (h₁ : ChainContracting P₁ π₁) (h₂ : ChainContracting P₂ π₂)
    (p q : ℕ) (hpq : p + q ≠ 0) (u : P₁.obj p) (v : P₂.obj q) :
    chainHomotopyAmbient h₁ h₂
        (totalChainDiffAmbient P₁ P₂ (DFinsupp.single (p, q) (TensorBimod.mk (u ⊗ₜ[k] v)))) +
      totalChainDiffAmbient P₁ P₂
        (chainHomotopyAmbient h₁ h₂ (DFinsupp.single (p, q) (TensorBimod.mk (u ⊗ₜ[k] v)))) =
    DFinsupp.single (p, q) (TensorBimod.mk (u ⊗ₜ[k] v)) := by
  let D := totalChainDiffAmbient P₁ P₂
  let S := chainHomotopyAmbient h₁ h₂
  change S (D (DFinsupp.single (p, q) (TensorBimod.mk (u ⊗ₜ[k] v)))) +
    D (S (DFinsupp.single (p, q) (TensorBimod.mk (u ⊗ₜ[k] v)))) =
    DFinsupp.single (p, q) (TensorBimod.mk (u ⊗ₜ[k] v))
  have hD_single : ∀ (pq : ℕ × ℕ) (z : TensorBimod k A Aᵐᵒᵖ (P₁.obj pq.1) (P₂.obj pq.2)),
      D (DFinsupp.single pq z) =
        totalChainHorizSingle P₁ P₂ pq z + totalChainVertSingle P₁ P₂ pq z :=
    fun pq z => by simp [D, totalChainDiffAmbient]
  have hS_single : ∀ (pq : ℕ × ℕ) (z : TensorBimod k A Aᵐᵒᵖ (P₁.obj pq.1) (P₂.obj pq.2)),
      S (DFinsupp.single pq z) = chainHomotopySingle h₁ h₂ pq z :=
    fun pq z => by simp [S, chainHomotopyAmbient]
  cases p with
  | zero =>
    cases q with
    | zero => exact absurd rfl hpq
    | succ q =>
      rw [hD_single, hS_single]
      simp only [totalChainHorizSingle, totalChainVertSingle, LinearMap.zero_apply, zero_add,
        LinearMap.smul_apply, LinearMap.coe_comp, Function.comp_apply, DFinsupp.lsingle_apply,
        pow_zero, one_zsmul, chainHomotopySingle, LinearMap.add_apply]
      rw [hS_single, map_add, hD_single, hD_single]
      simp only [chainHomotopySingle, totalChainHorizSingle, totalChainVertSingle,
        LinearMap.add_apply, LinearMap.zero_apply, zero_add, LinearMap.smul_apply,
        LinearMap.coe_comp, Function.comp_apply, DFinsupp.lsingle_apply, pow_zero, one_zsmul,
        pow_one]
      change ((DFinsupp.single (1, q) (TensorBimod.mk (h₁.s 0 u ⊗ₜ[k] P₂.d q v)) +
          DFinsupp.single (0, q + 1) (TensorBimod.mk (h₁.σ (π₁ u) ⊗ₜ[k] h₂.s q (P₂.d q v)))) +
        ((DFinsupp.single (0, q + 1) (TensorBimod.mk (P₁.d 0 (h₁.s 0 u) ⊗ₜ[k] v)) +
            (-1 : ℤ) • DFinsupp.single (1, q) (TensorBimod.mk (h₁.s 0 u ⊗ₜ[k] P₂.d q v))) +
          DFinsupp.single (0, q + 1)
            (TensorBimod.mk (h₁.σ (π₁ u) ⊗ₜ[k] P₂.d (q + 1) (h₂.s (q + 1) v)))) :
          ChainAmbient P₁ P₂) =
        DFinsupp.single (0, q + 1) (TensorBimod.mk (u ⊗ₜ[k] v))
      have hcancel : (DFinsupp.single (1, q)
          (TensorBimod.mk (h₁.s 0 u ⊗ₜ[k] P₂.d q v) :
            TensorBimod k A Aᵐᵒᵖ (P₁.obj 1) (P₂.obj q)) +
          (-1 : ℤ) • DFinsupp.single (1, q)
            (TensorBimod.mk (h₁.s 0 u ⊗ₜ[k] P₂.d q v) :
              TensorBimod k A Aᵐᵒᵖ (P₁.obj 1) (P₂.obj q)) : ChainAmbient P₁ P₂) = 0 := by
        rw [neg_one_zsmul, add_neg_cancel]
      calc _ = (DFinsupp.single (1, q) (TensorBimod.mk (h₁.s 0 u ⊗ₜ[k] P₂.d q v)) +
            (-1 : ℤ) • DFinsupp.single (1, q) (TensorBimod.mk (h₁.s 0 u ⊗ₜ[k] P₂.d q v))) +
          ((DFinsupp.single (0, q + 1) (TensorBimod.mk (h₁.σ (π₁ u) ⊗ₜ[k] h₂.s q (P₂.d q v))) +
            DFinsupp.single (0, q + 1)
              (TensorBimod.mk (h₁.σ (π₁ u) ⊗ₜ[k] P₂.d (q + 1) (h₂.s (q + 1) v)))) +
            DFinsupp.single (0, q + 1) (TensorBimod.mk (P₁.d 0 (h₁.s 0 u) ⊗ₜ[k] v))) := by abel
        _ = DFinsupp.single (0, q + 1) (TensorBimod.mk (u ⊗ₜ[k] v)) := by
          rw [hcancel, zero_add, ← DFinsupp.single_add, ← DFinsupp.single_add]
          refine congrArg (DFinsupp.single (0, q + 1)) (tensorBimod_ext ?_)
          change (h₁.σ (π₁ u) ⊗ₜ[k] h₂.s q (P₂.d q v) +
              h₁.σ (π₁ u) ⊗ₜ[k] P₂.d (q + 1) (h₂.s (q + 1) v)) +
            P₁.d 0 (h₁.s 0 u) ⊗ₜ[k] v = u ⊗ₜ[k] v
          rw [← TensorProduct.tmul_add, h₂.hn, ← TensorProduct.add_tmul, h₁.h0]
      rfl
  | succ p =>
    cases p with
    | zero =>
      cases q with
      | zero =>
        rw [hD_single, hS_single]
        simp only [totalChainHorizSingle, totalChainVertSingle, LinearMap.zero_apply, add_zero,
          LinearMap.coe_comp, Function.comp_apply, DFinsupp.lsingle_apply, chainHomotopySingle]
        rw [hS_single, hD_single]
        simp only [chainHomotopySingle, totalChainHorizSingle, totalChainVertSingle,
          LinearMap.add_apply, LinearMap.zero_apply, add_zero, LinearMap.coe_comp,
          Function.comp_apply, DFinsupp.lsingle_apply]
        have hzero : tensorBimodMapK (A := A) (B := Aᵐᵒᵖ)
            (h₁.σ.comp (π₁.restrictScalars k)) (h₂.s 0)
            (TensorBimod.map (P₁.d 0) (LinearMap.id : P₂.obj 0 →ₗ[Aᵐᵒᵖ] P₂.obj 0)
              (TensorBimod.mk (u ⊗ₜ[k] v))) = 0 := by
          change (TensorBimod.mk (h₁.σ (π₁ (P₁.d 0 u)) ⊗ₜ[k] h₂.s 0 v) :
            TensorBimod k A Aᵐᵒᵖ (P₁.obj 0) (P₂.obj 1)) = 0
          rw [h₁.pi_d0, map_zero]
          exact tensorBimod_ext (TensorProduct.zero_tmul _ _)
        rw [hzero, DFinsupp.single_zero, add_zero]
        change (DFinsupp.single (1, 0) (TensorBimod.mk (h₁.s 0 (P₁.d 0 u) ⊗ₜ[k] v)) +
          DFinsupp.single (1, 0) (TensorBimod.mk (P₁.d 1 (h₁.s 1 u) ⊗ₜ[k] v)) :
          ChainAmbient P₁ P₂) =
          DFinsupp.single (1, 0) (TensorBimod.mk (u ⊗ₜ[k] v))
        rw [← DFinsupp.single_add]
        refine congrArg (DFinsupp.single (1, 0)) (tensorBimod_ext ?_)
        change h₁.s 0 (P₁.d 0 u) ⊗ₜ[k] v + P₁.d 1 (h₁.s 1 u) ⊗ₜ[k] v = u ⊗ₜ[k] v
        rw [← TensorProduct.add_tmul, h₁.hn]
      | succ q =>
        rw [hD_single, hS_single]
        simp only [totalChainHorizSingle, totalChainVertSingle, LinearMap.smul_apply,
          LinearMap.coe_comp, Function.comp_apply, DFinsupp.lsingle_apply, chainHomotopySingle]
        rw [map_add, map_zsmul, hS_single, hS_single, hD_single]
        simp only [chainHomotopySingle, totalChainHorizSingle, totalChainVertSingle,
          LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_comp, Function.comp_apply,
          DFinsupp.lsingle_apply]
        have hzero : tensorBimodMapK (A := A) (B := Aᵐᵒᵖ)
            (h₁.σ.comp (π₁.restrictScalars k)) (h₂.s (q + 1))
            (TensorBimod.map (P₁.d 0) (LinearMap.id : P₂.obj (q + 1) →ₗ[Aᵐᵒᵖ] P₂.obj (q + 1))
              (TensorBimod.mk (u ⊗ₜ[k] v))) = 0 := by
          change (TensorBimod.mk (h₁.σ (π₁ (P₁.d 0 u)) ⊗ₜ[k] h₂.s (q + 1) v) :
            TensorBimod k A Aᵐᵒᵖ (P₁.obj 0) (P₂.obj (q + 2))) = 0
          rw [h₁.pi_d0, map_zero]
          exact tensorBimod_ext (TensorProduct.zero_tmul _ _)
        rw [hzero, DFinsupp.single_zero, add_zero]
        change ((DFinsupp.single (1, q + 1) (TensorBimod.mk (h₁.s 0 (P₁.d 0 u) ⊗ₜ[k] v)) +
            ((-1 : ℤ) ^ 1) • DFinsupp.single (2, q) (TensorBimod.mk (h₁.s 1 u ⊗ₜ[k] P₂.d q v))) +
          (DFinsupp.single (1, q + 1) (TensorBimod.mk (P₁.d 1 (h₁.s 1 u) ⊗ₜ[k] v)) +
            ((-1 : ℤ) ^ 2) • DFinsupp.single (2, q) (TensorBimod.mk (h₁.s 1 u ⊗ₜ[k] P₂.d q v))) :
          ChainAmbient P₁ P₂) =
          DFinsupp.single (1, q + 1) (TensorBimod.mk (u ⊗ₜ[k] v))
        have hsign : (-1 : ℤ) ^ 1 + (-1 : ℤ) ^ 2 = 0 := by norm_num
        calc _ = (DFinsupp.single (1, q + 1) (TensorBimod.mk (h₁.s 0 (P₁.d 0 u) ⊗ₜ[k] v)) +
              DFinsupp.single (1, q + 1) (TensorBimod.mk (P₁.d 1 (h₁.s 1 u) ⊗ₜ[k] v))) +
            (((-1 : ℤ) ^ 1 + (-1 : ℤ) ^ 2) •
              DFinsupp.single (2, q) (TensorBimod.mk (h₁.s 1 u ⊗ₜ[k] P₂.d q v))) := by
              rw [add_zsmul]; abel
          _ = DFinsupp.single (1, q + 1) (TensorBimod.mk (u ⊗ₜ[k] v)) := by
            rw [hsign, zero_zsmul, add_zero, ← DFinsupp.single_add]
            refine congrArg (DFinsupp.single (1, q + 1)) (tensorBimod_ext ?_)
            change h₁.s 0 (P₁.d 0 u) ⊗ₜ[k] v + P₁.d 1 (h₁.s 1 u) ⊗ₜ[k] v = u ⊗ₜ[k] v
            rw [← TensorProduct.add_tmul, h₁.hn]
        rfl
    | succ p =>
      cases q with
      | zero =>
        rw [hD_single, hS_single]
        simp only [totalChainHorizSingle, totalChainVertSingle, LinearMap.zero_apply, add_zero,
          LinearMap.coe_comp, Function.comp_apply, DFinsupp.lsingle_apply, chainHomotopySingle]
        rw [hS_single, hD_single]
        simp only [chainHomotopySingle, totalChainHorizSingle, totalChainVertSingle,
          LinearMap.zero_apply, add_zero, LinearMap.coe_comp, Function.comp_apply,
          DFinsupp.lsingle_apply]
        change (DFinsupp.single (p + 2, 0) (TensorBimod.mk (h₁.s (p + 1) (P₁.d (p + 1) u) ⊗ₜ[k] v)) +
          DFinsupp.single (p + 2, 0) (TensorBimod.mk (P₁.d (p + 2) (h₁.s (p + 2) u) ⊗ₜ[k] v)) :
          ChainAmbient P₁ P₂) =
          DFinsupp.single (p + 2, 0) (TensorBimod.mk (u ⊗ₜ[k] v))
        rw [← DFinsupp.single_add]
        refine congrArg (DFinsupp.single (p + 2, 0)) (tensorBimod_ext ?_)
        change h₁.s (p + 1) (P₁.d (p + 1) u) ⊗ₜ[k] v +
            P₁.d (p + 2) (h₁.s (p + 2) u) ⊗ₜ[k] v = u ⊗ₜ[k] v
        rw [← TensorProduct.add_tmul, h₁.hn]
      | succ q =>
        rw [hD_single, hS_single]
        simp only [totalChainHorizSingle, totalChainVertSingle, LinearMap.smul_apply,
          LinearMap.coe_comp, Function.comp_apply, DFinsupp.lsingle_apply, chainHomotopySingle]
        rw [map_add, map_zsmul, hS_single, hS_single, hD_single]
        simp only [chainHomotopySingle, totalChainHorizSingle, totalChainVertSingle,
          LinearMap.smul_apply, LinearMap.coe_comp, Function.comp_apply, DFinsupp.lsingle_apply]
        change ((DFinsupp.single (p + 2, q + 1)
              (TensorBimod.mk (h₁.s (p + 1) (P₁.d (p + 1) u) ⊗ₜ[k] v)) +
            ((-1 : ℤ) ^ (p + 2)) •
              DFinsupp.single (p + 3, q) (TensorBimod.mk (h₁.s (p + 2) u ⊗ₜ[k] P₂.d q v))) +
          (DFinsupp.single (p + 2, q + 1)
              (TensorBimod.mk (P₁.d (p + 2) (h₁.s (p + 2) u) ⊗ₜ[k] v)) +
            ((-1 : ℤ) ^ (p + 3)) •
              DFinsupp.single (p + 3, q) (TensorBimod.mk (h₁.s (p + 2) u ⊗ₜ[k] P₂.d q v))) :
            ChainAmbient P₁ P₂) =
          DFinsupp.single (p + 2, q + 1) (TensorBimod.mk (u ⊗ₜ[k] v))
        have hsign : (-1 : ℤ) ^ (p + 2) + (-1 : ℤ) ^ (p + 3) = 0 := by rw [pow_succ]; ring
        calc _ = (DFinsupp.single (p + 2, q + 1)
                (TensorBimod.mk (h₁.s (p + 1) (P₁.d (p + 1) u) ⊗ₜ[k] v)) +
              DFinsupp.single (p + 2, q + 1)
                (TensorBimod.mk (P₁.d (p + 2) (h₁.s (p + 2) u) ⊗ₜ[k] v))) +
            (((-1 : ℤ) ^ (p + 2) + (-1 : ℤ) ^ (p + 3)) •
              DFinsupp.single (p + 3, q) (TensorBimod.mk (h₁.s (p + 2) u ⊗ₜ[k] P₂.d q v))) := by
              rw [add_zsmul]; abel
          _ = DFinsupp.single (p + 2, q + 1) (TensorBimod.mk (u ⊗ₜ[k] v)) := by
            rw [hsign, zero_zsmul, add_zero, ← DFinsupp.single_add]
            refine congrArg (DFinsupp.single (p + 2, q + 1)) (tensorBimod_ext ?_)
            change h₁.s (p + 1) (P₁.d (p + 1) u) ⊗ₜ[k] v +
                P₁.d (p + 2) (h₁.s (p + 2) u) ⊗ₜ[k] v = u ⊗ₜ[k] v
            rw [← TensorProduct.add_tmul, h₁.hn]
        rfl

lemma chain_exactness {k A M N : Type u} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    [Module A M] [Module Aᵐᵒᵖ N] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ N]
    (P₁ : ChainComplex k A) (π₁ : P₁.obj 0 →ₗ[A] M)
    (P₂ : ChainComplex k Aᵐᵒᵖ) (π₂ : P₂.obj 0 →ₗ[Aᵐᵒᵖ] N)
    (h₁ : ChainContracting P₁ π₁) (h₂ : ChainContracting P₂ π₂) :
    Function.Surjective (tensorChainAug P₁ P₂ π₁ π₂) ∧
    LinearMap.range ((tensorChain P₁ P₂).d 0) = LinearMap.ker (tensorChainAug P₁ P₂ π₁ π₂) ∧
    (∀ n, LinearMap.range ((tensorChain P₁ P₂).d (n + 1)) =
      LinearMap.ker ((tensorChain P₁ P₂).d n)) := by
  let D := totalChainDiffAmbient P₁ P₂
  let S := chainHomotopyAmbient h₁ h₂
  have hD_single : ∀ (pq : ℕ × ℕ) (z : TensorBimod k A Aᵐᵒᵖ (P₁.obj pq.1) (P₂.obj pq.2)),
      D (DFinsupp.single pq z) =
        totalChainHorizSingle P₁ P₂ pq z + totalChainVertSingle P₁ P₂ pq z :=
    fun pq z => by simp [D, totalChainDiffAmbient]
  have hS_single : ∀ (pq : ℕ × ℕ) (z : TensorBimod k A Aᵐᵒᵖ (P₁.obj pq.1) (P₂.obj pq.2)),
      S (DFinsupp.single pq z) = chainHomotopySingle h₁ h₂ pq z :=
    fun pq z => by simp [S, chainHomotopyAmbient]
  let sec0 : TensorBimod k A Aᵐᵒᵖ M N →ₗ[k] ChainAmbient P₁ P₂ :=
    (DFinsupp.lsingle (0, 0)).comp (tensorBimodMapK h₁.σ h₂.σ)
  have hsec0_mem : ∀ z, sec0 z ∈ totalChainTerm P₁ P₂ 0 := by
    intro z pq hpq
    exact DFinsupp.single_eq_of_ne fun h => hpq (by subst h; rfl)
  have haug_sec0 : ∀ z, tensorChainAug P₁ P₂ π₁ π₂ ⟨sec0 z, hsec0_mem z⟩ = z := by
    intro ⟨t⟩
    induction t using TensorProduct.induction_on with
    | zero =>
      rw [tensorBimod_mk_zero]
      change TensorBimod.map π₁ π₂ (sec0 0 (0, 0)) = 0
      rw [map_zero, DFinsupp.zero_apply, map_zero]
    | tmul m n =>
      change TensorBimod.map π₁ π₂
          ((DFinsupp.single (0, 0) (TensorBimod.mk (h₁.σ m ⊗ₜ[k] h₂.σ n)) :
            ChainAmbient P₁ P₂) (0, 0)) = ⟨m ⊗ₜ[k] n⟩
      rw [DFinsupp.single_eq_same, tensorBimod_map_mk_tmul, h₁.pi_sigma, h₂.pi_sigma]
    | add u v ihu ihv =>
      rw [tensorBimod_mk_add]
      change TensorBimod.map π₁ π₂ (sec0 (⟨u⟩ + ⟨v⟩) (0, 0)) = ⟨u⟩ + ⟨v⟩
      rw [map_add, DFinsupp.add_apply, map_add]
      exact congrArg₂ (· + ·) ihu ihv
  have hsurj : Function.Surjective (tensorChainAug P₁ P₂ π₁ π₂) :=
    fun z => ⟨⟨sec0 z, hsec0_mem z⟩, haug_sec0 z⟩
  have haug_D : ∀ (x : (tensorChain P₁ P₂).obj 1),
      tensorChainAug P₁ P₂ π₁ π₂ ((tensorChain P₁ P₂).d 0 x) = 0 := by
    intro x
    change TensorBimod.map π₁ π₂ (D x.1 (0, 0)) = 0
    have hD0 : ∀ (y : ChainAmbient P₁ P₂), TensorBimod.map π₁ π₂ (D y (0, 0)) = 0 := by
      intro y
      induction y using DFinsupp.induction with
      | h0 => simp only [map_zero, DFinsupp.zero_apply]
      | ha pq z _ _ hzero ih =>
        rw [map_add, DFinsupp.add_apply, map_add, ih, add_zero]
        rw [hD_single, DFinsupp.add_apply, map_add]
        clear hzero
        have h1 : TensorBimod.map π₁ π₂ (totalChainHorizSingle P₁ P₂ pq z (0, 0)) = 0 := by
          rcases pq with ⟨p, q⟩
          cases p with
          | zero => simp [totalChainHorizSingle]
          | succ p =>
            simp only [totalChainHorizSingle, LinearMap.coe_comp, Function.comp_apply,
              DFinsupp.lsingle_apply]
            by_cases hpq : (0, 0) = (p, q)
            · rcases Prod.mk.inj hpq with ⟨hp, hq⟩
              subst hp; subst hq
              rw [DFinsupp.single_eq_same]
              obtain ⟨t⟩ := z
              induction t using TensorProduct.induction_on with
              | zero => rw [tensorBimod_mk_zero, map_zero, map_zero]
              | tmul u v =>
                change (⟨π₁ (P₁.d 0 u) ⊗ₜ[k] π₂ v⟩ : TensorBimod k A Aᵐᵒᵖ M N) = 0
                rw [h₁.pi_d0]
                exact tensorBimod_ext (TensorProduct.zero_tmul _ _)
              | add a b iha ihb =>
                rw [tensorBimod_mk_add, map_add, map_add, iha, ihb, add_zero]
            · rw [DFinsupp.single_eq_of_ne hpq, map_zero]
        have h2 : TensorBimod.map π₁ π₂ (totalChainVertSingle P₁ P₂ pq z (0, 0)) = 0 := by
          clear h1
          rcases pq with ⟨p, q⟩
          cases q with
          | zero => simp [totalChainVertSingle]
          | succ q =>
            simp only [totalChainVertSingle, LinearMap.smul_apply, LinearMap.coe_comp,
              Function.comp_apply, DFinsupp.lsingle_apply, DFinsupp.coe_smul, Pi.smul_apply]
            by_cases hpq : (0, 0) = (p, q)
            · rcases Prod.mk.inj hpq with ⟨hp, hq⟩
              subst hp; subst hq
              rw [DFinsupp.single_eq_same, pow_zero, one_zsmul]
              obtain ⟨t⟩ := z
              induction t using TensorProduct.induction_on with
              | zero => rw [tensorBimod_mk_zero, map_zero, map_zero]
              | tmul u v =>
                change (⟨π₁ u ⊗ₜ[k] π₂ (P₂.d 0 v)⟩ : TensorBimod k A Aᵐᵒᵖ M N) = 0
                rw [h₂.pi_d0]
                exact tensorBimod_ext (TensorProduct.tmul_zero _ _)
              | add a b iha ihb =>
                rw [tensorBimod_mk_add, map_add, map_add, iha, ihb, add_zero]
            · rw [DFinsupp.single_eq_of_ne hpq, smul_zero, map_zero]
        rw [h1, h2, add_zero]
    exact hD0 x.1
  have hdeg0_tmul : ∀ (u : P₁.obj 0) (v : P₂.obj 0),
      sec0 (TensorBimod.map π₁ π₂ ⟨u ⊗ₜ[k] v⟩) + D (S (DFinsupp.single (0, 0) ⟨u ⊗ₜ[k] v⟩)) =
      DFinsupp.single (0, 0) ⟨u ⊗ₜ[k] v⟩ := by
    intro u v
    rw [hS_single]
    simp only [chainHomotopySingle, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
      DFinsupp.lsingle_apply]
    rw [map_add, hD_single, hD_single]
    simp only [totalChainHorizSingle, totalChainVertSingle, LinearMap.zero_apply, add_zero,
      zero_add, LinearMap.coe_comp, Function.comp_apply, DFinsupp.lsingle_apply,
      LinearMap.smul_apply, pow_zero, one_zsmul]
    change (DFinsupp.single (0, 0) (TensorBimod.mk (h₁.σ (π₁ u) ⊗ₜ[k] h₂.σ (π₂ v))) +
      (DFinsupp.single (0, 0) (TensorBimod.mk (P₁.d 0 (h₁.s 0 u) ⊗ₜ[k] v)) +
        DFinsupp.single (0, 0) (TensorBimod.mk (h₁.σ (π₁ u) ⊗ₜ[k] P₂.d 0 (h₂.s 0 v)))) :
      ChainAmbient P₁ P₂) =
      DFinsupp.single (0, 0) (TensorBimod.mk (u ⊗ₜ[k] v))
    rw [← DFinsupp.single_add, ← DFinsupp.single_add]
    refine congrArg (DFinsupp.single (0, 0)) (tensorBimod_ext ?_)
    change h₁.σ (π₁ u) ⊗ₜ[k] h₂.σ (π₂ v) +
        (P₁.d 0 (h₁.s 0 u) ⊗ₜ[k] v + h₁.σ (π₁ u) ⊗ₜ[k] P₂.d 0 (h₂.s 0 v)) =
      u ⊗ₜ[k] v
    calc _ = (h₁.σ (π₁ u) ⊗ₜ[k] h₂.σ (π₂ v) + h₁.σ (π₁ u) ⊗ₜ[k] P₂.d 0 (h₂.s 0 v)) +
          P₁.d 0 (h₁.s 0 u) ⊗ₜ[k] v := by abel
      _ = h₁.σ (π₁ u) ⊗ₜ[k] (h₂.σ (π₂ v) + P₂.d 0 (h₂.s 0 v)) +
          P₁.d 0 (h₁.s 0 u) ⊗ₜ[k] v := by rw [← TensorProduct.tmul_add]
      _ = h₁.σ (π₁ u) ⊗ₜ[k] v + P₁.d 0 (h₁.s 0 u) ⊗ₜ[k] v := by rw [h₂.h0]
      _ = (h₁.σ (π₁ u) + P₁.d 0 (h₁.s 0 u)) ⊗ₜ[k] v := by rw [← TensorProduct.add_tmul]
      _ = u ⊗ₜ[k] v := by rw [h₁.h0]
  have hdeg0 : ∀ (x : (tensorChain P₁ P₂).obj 0),
      sec0 (tensorChainAug P₁ P₂ π₁ π₂ x) + D (S x.1) = x.1 := by
    intro x
    have hx0 : x.1 = DFinsupp.single (0, 0) (x.1 (0, 0)) := by
      refine DFinsupp.ext fun pq => ?_
      by_cases hpq : pq = (0, 0)
      · subst hpq; simp
      · rw [DFinsupp.single_eq_of_ne hpq]
        exact x.2 pq (fun h => hpq (by rcases pq with ⟨p, q⟩; ext <;> dsimp only at h ⊢ <;> omega))
    change sec0 (TensorBimod.map π₁ π₂ (x.1 (0, 0))) + D (S x.1) = x.1
    rw [hx0, DFinsupp.single_eq_same]
    generalize x.1 (0, 0) = z
    obtain ⟨t⟩ := z
    induction t using TensorProduct.induction_on with
    | zero =>
      rw [tensorBimod_mk_zero, map_zero, map_zero, DFinsupp.single_zero, map_zero, map_zero,
        add_zero]
    | tmul u v => exact hdeg0_tmul u v
    | add a b iha ihb =>
      rw [tensorBimod_mk_add, map_add, map_add, DFinsupp.single_add, map_add, map_add]
      calc _ = (sec0 (TensorBimod.map π₁ π₂ ⟨a⟩) + D (S (DFinsupp.single (0, 0) ⟨a⟩))) +
            (sec0 (TensorBimod.map π₁ π₂ ⟨b⟩) + D (S (DFinsupp.single (0, 0) ⟨b⟩))) := by abel
        _ = DFinsupp.single (0, 0) ⟨a⟩ + DFinsupp.single (0, 0) ⟨b⟩ := by rw [iha, ihb]
  have hpos : ∀ {n : ℕ} (y : ChainAmbient P₁ P₂), y ∈ totalChainTerm P₁ P₂ (n + 1) →
      S (D y) + D (S y) = y := by
    intro n y hy
    induction y using DFinsupp.induction with
    | h0 => simp only [map_zero, add_zero]
    | ha pq z y₀ hne hzero ih =>
      have hsum : pq.1 + pq.2 = n + 1 := by
        by_contra hne_sum
        have h0 := hy pq hne_sum
        simp [hne] at h0
        exact hzero h0
      have hy₀ : y₀ ∈ totalChainTerm P₁ P₂ (n + 1) := by
        intro pq' hpq'
        have hval := hy pq' hpq'
        by_cases heq : pq' = pq
        · subst heq; exact hne
        · rw [DFinsupp.add_apply, DFinsupp.single_eq_of_ne heq, zero_add] at hval
          exact hval
      rw [map_add, map_add, map_add, map_add]
      have hsingle_eq : S (D (DFinsupp.single pq z)) + D (S (DFinsupp.single pq z)) =
          DFinsupp.single pq z := by
        rcases pq with ⟨p, q⟩
        have hpq : p + q ≠ 0 := by omega
        clear hzero hy hsum hy₀ hne ih
        obtain ⟨t⟩ := z
        induction t using TensorProduct.induction_on with
        | zero => simp only [tensorBimod_mk_zero, DFinsupp.single_zero, map_zero, add_zero]
        | tmul u v => exact chain_homotopy_pos_tmul P₁ π₁ P₂ π₂ h₁ h₂ p q hpq u v
        | add a b iha ihb =>
          rw [tensorBimod_mk_add, DFinsupp.single_add, map_add, map_add, map_add, map_add]
          calc _ = (S (D (DFinsupp.single (p, q) ⟨a⟩)) + D (S (DFinsupp.single (p, q) ⟨a⟩))) +
                (S (D (DFinsupp.single (p, q) ⟨b⟩)) + D (S (DFinsupp.single (p, q) ⟨b⟩))) := by abel
            _ = DFinsupp.single (p, q) ⟨a⟩ + DFinsupp.single (p, q) ⟨b⟩ := by rw [iha, ihb]
      calc _ = (S (D (DFinsupp.single pq z)) + D (S (DFinsupp.single pq z))) +
            (S (D y₀) + D (S y₀)) := by abel
        _ = DFinsupp.single pq z + y₀ := by rw [hsingle_eq, ih hy₀]
  refine ⟨hsurj, ?_, ?_⟩
  · ext x
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨y, rfl⟩
      exact haug_D y
    · intro hx
      refine ⟨⟨S x.1, chainHomotopyAmbient_mem h₁ h₂ x.2⟩, Subtype.ext ?_⟩
      have h := hdeg0 x
      rw [hx, map_zero, zero_add] at h
      exact h
  · intro n
    ext x
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨y, rfl⟩
      exact (tensorChain P₁ P₂).d_comp n y
    · intro hx
      refine ⟨⟨S x.1, chainHomotopyAmbient_mem h₁ h₂ x.2⟩, Subtype.ext ?_⟩
      have hDx : D x.1 = 0 := congrArg Subtype.val hx
      have h := hpos x.1 x.2
      rw [hDx, map_zero, zero_add] at h
      exact h

end ChainExactness

end OMA.P_mo_347647

theorem OMA.solution : type_of% @OMA.S_mo_347647.main := by
  intro k _ A _ _ _ M _ _ _ _ N _ _ _ _
  constructor
  · intro E₁ ε₁ E₂ ε₂ hE₁ hE₂
    obtain ⟨hE₁_inj, hε₁_inj, hE₁_0, hE₁_n⟩ := hE₁
    obtain ⟨hE₂_inj, hε₂_inj, hE₂_0, hE₂_n⟩ := hE₂
    obtain ⟨hc₁⟩ := OMA.P_mo_347647.cochain_exists_contracting E₁ ε₁ hε₁_inj hE₁_0 hE₁_n
    obtain ⟨hc₂⟩ := OMA.P_mo_347647.cochain_exists_contracting E₂ ε₂ hε₂_inj hE₂_0 hE₂_n
    obtain ⟨haug_inj, h0, hn⟩ := OMA.P_mo_347647.cochain_exactness E₁ ε₁ E₂ ε₂ hc₁ hc₂
    exact ⟨OMA.P_mo_347647.totalCochainTerm_injective E₁ E₂ hE₁_inj hE₂_inj, haug_inj, h0, hn⟩
  · intro P₁ π₁ P₂ π₂ hP₁ hP₂
    obtain ⟨hP₁_proj, hπ₁_surj, hP₁_0, hP₁_n⟩ := hP₁
    obtain ⟨hP₂_proj, hπ₂_surj, hP₂_0, hP₂_n⟩ := hP₂
    obtain ⟨hc₁⟩ := OMA.P_mo_347647.chain_exists_contracting P₁ π₁ hπ₁_surj hP₁_0 hP₁_n
    obtain ⟨hc₂⟩ := OMA.P_mo_347647.chain_exists_contracting P₂ π₂ hπ₂_surj hP₂_0 hP₂_n
    obtain ⟨haug_surj, h0, hn⟩ := OMA.P_mo_347647.chain_exactness P₁ π₁ P₂ π₂ hc₁ hc₂
    exact ⟨OMA.P_mo_347647.totalChainTerm_projective P₁ P₂ hP₁_proj hP₂_proj, haug_surj, h0, hn⟩
