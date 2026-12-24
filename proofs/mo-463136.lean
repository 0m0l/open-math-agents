import OMAStatements.S_mo_463136
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic

namespace OMA.Mo463136Helper
open OMA.S_mo_463136 CategoryTheory
open scoped MonoidalCategory

private instance cat (S : SymMonGroupoid) : Category S.Obj where
  Hom := S.Hom
  id := S.id
  comp f g := S.comp g f
  id_comp := S.comp_id
  comp_id := S.id_comp
  assoc f g h := S.comp_assoc h g f

private def asIso (S : SymMonGroupoid) {a b : S.Obj} (f : S.Hom a b) : a ≅ b :=
  ⟨f, S.inv f, S.inv_comp f, S.comp_inv f⟩

private instance mon (S : SymMonGroupoid) : MonoidalCategory S.Obj where
  tensorObj := S.tensorObj
  tensorHom := S.tensorHom
  whiskerLeft := fun x {_ _} f => S.tensorHom (S.id x) f
  whiskerRight f y := S.tensorHom f (S.id y)
  tensorUnit := S.unit
  associator a b c := asIso S (S.assoc a b c)
  leftUnitor a := asIso S (S.lunit a)
  rightUnitor a := asIso S (S.runit a)
  tensorHom_def := by
    intro _ _ _ _ f g
    change S.tensorHom f g = S.comp (S.tensorHom (S.id _) g) (S.tensorHom f (S.id _))
    rw [← S.tensorHom_comp, S.id_comp, S.comp_id]
  whiskerLeft_id := S.tensorHom_id
  id_whiskerRight := S.tensorHom_id
  id_tensorHom_id := S.tensorHom_id
  tensorHom_comp_tensorHom := by intros; symm; apply S.tensorHom_comp
  associator_naturality := by intros; exact S.assoc_nat _ _ _
  leftUnitor_naturality := by intros; exact S.lunit_nat _
  rightUnitor_naturality := by intros; exact S.runit_nat _
  pentagon := by
    intros
    simp only [← Category.assoc]
    exact S.pentagon _ _ _ _
  triangle := by intros; exact S.triangle _ _

private def braidIso (S : SymMonGroupoid) (a b : S.Obj) : a ⊗ b ≅ b ⊗ a :=
  ⟨S.braid a b, S.braid b a, S.braid_symm a b, S.braid_symm b a⟩

private instance br (S : SymMonGroupoid) : BraidedCategory S.Obj where
  braiding := braidIso S
  braiding_naturality_left := by
    intro x y f z
    exact S.braid_nat f (S.id z)
  braiding_naturality_right := by
    intro x y z f
    exact S.braid_nat (S.id x) f
  hexagon_forward := by
    intro x y z
    dsimp [braidIso]
    simp only [← Category.assoc]
    exact S.hexagon x y z
  hexagon_reverse := by
    intro x y z
    have e : (α_ z x y) ≪≫ braidIso S z (x ⊗ y) ≪≫ (α_ x y z) =
        (braidIso S z x ⊗ᵢ Iso.refl y) ≪≫ (α_ x z y) ≪≫
          (Iso.refl x ⊗ᵢ braidIso S z y) := by
      apply Iso.ext
      simp only [Iso.trans_hom, MonoidalCategory.tensorIso_hom, Iso.refl_hom, ← Category.assoc]
      exact S.hexagon z x y
    dsimp [braidIso] at ⊢
    simpa only [Iso.trans_inv, MonoidalCategory.tensorIso_inv, Iso.refl_inv, Category.assoc, braidIso,
      MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id]
      using congrArg Iso.inv e

private def step (S : SymMonGroupoid) {a b x y z : S.Obj}
    (g : S.Hom (S.tensorObj a y) z) (f : S.Hom (S.tensorObj b x) y) :
    S.Hom (S.tensorObj (S.tensorObj a b) x) z :=
  S.comp g (S.comp (S.tensorHom (S.id a) f) (S.assoc a b x))

private theorem step_left (S : SymMonGroupoid) {a x y : S.Obj}
    (f : S.Hom (S.tensorObj a x) y) :
    S.comp f (S.tensorHom (S.lunit a) (S.id x)) = step S (S.lunit y) f := by
  change (λ_ a).hom ▷ x ≫ f = ((α_ (𝟙_ S.Obj) a x).hom ≫ (𝟙_ S.Obj) ◁ f) ≫ (λ_ y).hom
  rw [Category.assoc, MonoidalCategory.leftUnitor_naturality, ← Category.assoc]
  simp only [MonoidalCategory.leftUnitor_tensor_hom, Iso.hom_inv_id_assoc]

private theorem step_right (S : SymMonGroupoid) {a x y : S.Obj}
    (f : S.Hom (S.tensorObj a x) y) :
    S.comp f (S.tensorHom (S.runit a) (S.id x)) = step S f (S.lunit x) :=
  congrArg (S.comp f) (S.triangle a x).symm

private theorem step_assoc (S : SymMonGroupoid) {a b c w x y z : S.Obj}
    (h : S.Hom (S.tensorObj a y) z) (g : S.Hom (S.tensorObj b x) y)
    (f : S.Hom (S.tensorObj c w) x) :
    S.comp (step S h (step S g f)) (S.tensorHom (S.assoc a b c) (S.id w)) =
      step S (step S h g) f := by
  change ((α_ a b c).hom ▷ w) ≫
      (((α_ a (b ⊗ c) w).hom ≫ a ◁ (((α_ b c w).hom ≫ b ◁ f) ≫ g)) ≫ h) =
    ((α_ (a ⊗ b) c w).hom ≫ (a ⊗ b) ◁ f) ≫ (((α_ a b x).hom ≫ a ◁ g) ≫ h)
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [MonoidalCategory.associator_naturality_right_assoc]
  simpa only [Category.assoc] using congrArg (fun k => k ≫ a ◁ b ◁ f ≫ a ◁ g ≫ h)
    (MonoidalCategory.pentagon a b c w)

private theorem from_unit (S : SymMonGroupoid) {a b x : S.Obj}
    (f : S.Hom (S.tensorObj a S.unit) x) (g : S.Hom (S.tensorObj b S.unit) x) :
    ∃ u : S.Hom a b, S.comp g (S.tensorHom u (S.id S.unit)) = f := by
  let k := S.comp (S.inv g) f
  let u := S.comp (S.runit b) (S.comp k (S.inv (S.runit a)))
  have e := S.runit_nat u
  have e' : S.comp (S.runit b) (S.tensorHom u (S.id S.unit)) = S.comp (S.runit b) k := by
    rw [e]
    dsimp [u]
    rw [← S.comp_assoc, ← S.comp_assoc, S.inv_comp, S.comp_id]
  have e'' := congrArg (S.comp (S.inv (S.runit b))) e'
  simp only [S.comp_assoc, S.inv_comp, S.id_comp] at e''
  refine ⟨u, ?_⟩
  rw [e'']
  dsimp [k]
  rw [S.comp_assoc, S.comp_inv, S.id_comp]

private theorem related_from_unit (S : SymMonGroupoid) {A B : S.Obj}
    (k : S.Hom A B)
    (r₁ r₂ : InvHomRep S (S.unit, S.unit) (A, B))
    (h₁ : r₁.sndHom = S.comp k r₁.fstHom)
    (h₂ : r₂.sndHom = S.comp k r₂.fstHom) :
    (Quot.mk _ r₁ : InvHom S (S.unit, S.unit) (A, B)) = Quot.mk _ r₂ := by
  obtain ⟨u, hu⟩ := from_unit S r₁.fstHom r₂.fstHom
  apply Quot.sound
  refine ⟨u, hu, ?_⟩
  rw [h₂, ← S.comp_assoc, hu, h₁]

open MonoidalCategory

private theorem unitCoord (S : SymMonGroupoid) (a b : S.Obj) :
    S.comp (S.tensorHom (S.lunit a) (S.lunit b)) (mid4 S S.unit S.unit a b) =
    S.comp (S.lunit (S.tensorObj a b))
      (S.tensorHom (S.lunit S.unit) (S.id (S.tensorObj a b))) := by
  let I : S.Obj := 𝟙_ S.Obj
  change (((((α_ I I (a ⊗ b)).hom ≫
    (I ◁ (α_ I a b).inv)) ≫
    (I ◁ ((β_ I a).hom ▷ b))) ≫
    (I ◁ (α_ a I b).hom)) ≫
    (α_ I a (I ⊗ b)).inv) ≫ ((λ_ a).hom ⊗ₘ (λ_ b).hom) =
    ((λ_ I).hom ▷ (a ⊗ b)) ≫ (λ_ (a ⊗ b)).hom
  rw [braiding_tensorUnit_left]
  monoidal

private theorem inclCoord (S : SymMonGroupoid) {a b a' b' : S.Obj}
    (f : S.Hom a a') (g : S.Hom b b') :
    S.comp (S.tensorHom (S.comp f (S.lunit a)) (S.comp g (S.lunit b)))
      (mid4 S S.unit S.unit a b) =
    S.comp (S.tensorHom f g)
      (S.comp (S.lunit (S.tensorObj a b))
        (S.tensorHom (S.lunit S.unit) (S.id (S.tensorObj a b)))) := by
  rw [S.tensorHom_comp, ← S.comp_assoc, unitCoord]

private theorem inclSquare (S : SymMonGroupoid) {a b a' b' : S.Obj}
    (f : S.Hom a a') (g : S.Hom b b') :
    S.comp
      (S.comp (S.tensorHom (S.comp g (S.lunit b)) (S.comp f (S.lunit a)))
        (mid4 S S.unit S.unit b a))
      (S.tensorHom (S.id (S.tensorObj S.unit S.unit)) (S.braid a b)) =
    S.comp (S.braid a' b')
      (S.comp (S.tensorHom (S.comp f (S.lunit a)) (S.comp g (S.lunit b)))
        (mid4 S S.unit S.unit a b)) := by
  rw [inclCoord, inclCoord]
  simp only [← S.comp_assoc]
  have slide : S.comp (S.tensorHom (S.lunit S.unit) (S.id (S.tensorObj b a)))
      (S.tensorHom (S.id (S.tensorObj S.unit S.unit)) (S.braid a b)) =
      S.comp (S.tensorHom (S.id S.unit) (S.braid a b))
        (S.tensorHom (S.lunit S.unit) (S.id (S.tensorObj a b))) := by
    simp only [← S.tensorHom_comp, S.comp_id, S.id_comp]
  rw [slide, S.comp_assoc (S.lunit _), S.lunit_nat, ← S.comp_assoc]
  rw [S.comp_assoc (S.tensorHom g f), ← S.braid_nat]
  simp only [S.comp_assoc]

private def epsilonRep (S : SymMonGroupoid) (a : S.Obj) :
    InvHomRep S (S.unit, S.unit) (invTensorObj S (a, S.unit) (invSwapObj S (a, S.unit))) :=
  ⟨S.tensorObj a S.unit, S.runit _, S.comp (S.braid a S.unit) (S.runit _)⟩

private theorem epsilon_nat (S : SymMonGroupoid) (a b : S.Obj) (f : S.Hom a b) :
    invComp S (invTensor S (incl1Hom S f) (invSwap S (incl1Hom S f)))
      (Quot.mk _ (epsilonRep S a)) = Quot.mk _ (epsilonRep S b) := by
  apply related_from_unit S (S.braid b S.unit) _ _ _ rfl
  change step S (S.comp (S.tensorHom (S.lunit S.unit) (S.comp f (S.lunit a)))
    (mid4 S S.unit S.unit S.unit a)) (S.comp (S.braid a S.unit) (S.runit _)) =
      S.comp (S.braid b S.unit)
        (step S (S.comp (S.tensorHom (S.comp f (S.lunit a)) (S.lunit S.unit))
          (mid4 S S.unit S.unit a S.unit)) (S.runit _))
  let t := S.tensorObj S.unit S.unit
  have ht : S.tensorHom (S.id t) (S.comp (S.braid a S.unit) (S.runit (S.tensorObj a S.unit))) =
      S.comp (S.tensorHom (S.id t) (S.braid a S.unit))
        (S.tensorHom (S.id t) (S.runit (S.tensorObj a S.unit))) := by
    rw [← S.tensorHom_comp, S.id_comp]
  have hs := inclSquare S f (S.id S.unit)
  simp only [S.id_comp] at hs
  unfold step
  rw [ht, ← S.comp_assoc (S.tensorHom (S.id t) (S.braid a S.unit)), S.comp_assoc _ _ (S.comp _ _), hs]
  exact (S.comp_assoc _ _ _).symm

private def isDiagonal (S : SymMonGroupoid) (a : S.Obj)
    (q : InvHom S (S.unit, S.unit) (a, a)) : Prop :=
  Quot.lift (fun r : InvHomRep S (S.unit, S.unit) (a, a) => r.fstHom = r.sndHom)
    (fun r t h => by
      obtain ⟨u, h₁, h₂⟩ := h
      let k := S.tensorHom u (S.id S.unit)
      apply propext
      constructor
      · intro e
        have E : S.comp t.fstHom k = S.comp t.sndHom k := h₁.trans (e.trans h₂.symm)
        have E' := congrArg (fun f => S.comp f (S.inv k)) E
        simpa only [← S.comp_assoc, S.comp_inv, S.comp_id] using E'
      · intro e
        exact h₁.symm.trans (h₂ ▸ congrArg (fun f => S.comp f k) e)) q

private abbrev F := finPermGroupoid

private theorem base_unique (q : InvHom F ((0 : Nat), (0 : Nat)) ((0 : Nat), (0 : Nat))) :
    q = invId F ((0 : Nat), (0 : Nat)) := by
  have empty_bij (a b : FinBij 0 0) : a = b := by
    cases a
    cases b
    congr <;> funext i <;> exact Fin.elim0 i
  induction q using Quot.ind with
  | _ r =>
    obtain ⟨s, f, g⟩ := r
    change FinBij (Nat.add s 0) 0 at f g
    cases s with
    | zero =>
      apply Quot.sound
      refine ⟨F.id (0 : Nat), ?_, ?_⟩
      all_goals exact empty_bij _ _
    | succ s =>
      exact Fin.elim0 (f.toFun ⟨0, Nat.zero_lt_succ s⟩)

private def finArrow (swap : Bool) : InvHom F ((0 : Nat), (0 : Nat)) ((2 : Nat), (2 : Nat)) :=
  Quot.mk _ ⟨(2 : Nat), F.id (2 : Nat),
    if swap then F.braid (1 : Nat) (1 : Nat) else F.id (2 : Nat)⟩

private theorem obstruction :
    ¬ ∃ η : (X : F.Obj × F.Obj) →
        InvHom F (F.unit, F.unit) (invTensorObj F X (invSwapObj F X)),
      ∀ (X Y : F.Obj × F.Obj) (φ : InvHom F X Y),
        invComp F (invTensor F φ (invSwap F φ)) (η X) = η Y := by
  rintro ⟨η, h⟩
  have e₀ := h ((0 : Nat), (0 : Nat)) ((2 : Nat), (2 : Nat)) (finArrow false)
  have e₁ := h ((0 : Nat), (0 : Nat)) ((2 : Nat), (2 : Nat)) (finArrow true)
  have eb : η ((0 : Nat), (0 : Nat)) = invId F ((0 : Nat), (0 : Nat)) :=
    base_unique (η ((0 : Nat), (0 : Nat)))
  rw [eb] at e₀ e₁
  have d₀ : isDiagonal F (4 : Nat)
      (invComp F (invTensor F (finArrow false) (invSwap F (finArrow false)))
        (invId F ((0 : Nat), (0 : Nat)))) :=
    rfl
  have d₁ : isDiagonal F (4 : Nat)
      (invComp F (invTensor F (finArrow true) (invSwap F (finArrow true)))
        (invId F ((0 : Nat), (0 : Nat)))) :=
    (congrArg (isDiagonal F (4 : Nat)) (e₀.trans e₁.symm)).mp d₀
  change (_ : FinBij 4 4) = _ at d₁
  have d := congrArg (fun p : FinBij 4 4 => (p.toFun 0).val) d₁
  change 0 = 1 at d
  omega

private def diagRep (S : SymMonGroupoid) (X : S.Obj × S.Obj) :
    InvHomRep S (S.unit, S.unit) (invDiagObj S X) :=
  ⟨S.tensorObj X.1 X.2, S.runit _, S.runit _⟩

private theorem group_inverse {M G : Type} (mul : G → G → G) (one : G) (inv : G → G)
    (assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (comm : ∀ x y, mul x y = mul y x)
    (unit : ∀ x, mul one x = x) (prod_inv : ∀ x, mul x (inv x) = one)
    (i : M → G) (j : G → G)
    (gen : ∀ x, ∃ a b, x = mul (i a) (inv (i b)))
    (map : ∀ x y, j (mul x y) = mul (j x) (j y))
    (map_one : j one = one) (hi : ∀ a, mul (i a) (j (i a)) = one)
    (x : G) : mul x (j x) = one ∧ j x = inv x := by
  let : Std.Associative mul := ⟨assoc⟩
  let : Std.Commutative mul := ⟨comm⟩
  have unique (p q r : G) (hq : mul p q = one) (hr : mul p r = one) : q = r := by
    calc
      q = mul (mul p r) q := by rw [hr, unit]
      _ = mul (mul p q) r := by ac_rfl
      _ = r := by rw [hq, unit]
  have goodInv (b : M) : mul (inv (i b)) (j (inv (i b))) = one := by
    have e : mul (j (i b)) (j (inv (i b))) = one := by rw [← map, prod_inv, map_one]
    rw [unique (i b) (j (i b)) (inv (i b)) (hi b) (prod_inv (i b))] at e
    exact e
  have hx : mul x (j x) = one := by
    obtain ⟨a, b, rfl⟩ := gen x
    rw [map]
    calc
      _ = mul (mul (i a) (j (i a))) (mul (inv (i b)) (j (inv (i b)))) := by ac_rfl
      _ = one := by rw [hi, goodInv, unit]
  exact ⟨hx, unique x (j x) (inv x) hx (prod_inv x)⟩

end OMA.Mo463136Helper

open OMA.Mo463136Helper OMA.S_mo_463136

theorem OMA.solution : type_of% @OMA.S_mo_463136.main := by
  refine ⟨?_, obstruction, ?_, ?_, group_inverse⟩
  · intro S
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro X Y φ
      induction φ using Quot.ind with
      | _ r =>
        apply Quot.sound
        exact ⟨S.lunit r.shift, step_left S r.fstHom, step_left S r.sndHom⟩
    · intro X Y φ
      induction φ using Quot.ind with
      | _ r =>
        apply Quot.sound
        exact ⟨S.runit r.shift, step_right S r.fstHom, step_right S r.sndHom⟩
    · intro W X Y Z χ ψ φ
      induction χ using Quot.ind with
      | _ h =>
        induction ψ using Quot.ind with
        | _ g =>
          induction φ using Quot.ind with
          | _ f =>
            symm
            apply Quot.sound
            exact ⟨S.assoc h.shift g.shift f.shift, step_assoc S h.fstHom g.fstHom f.fstHom,
              step_assoc S h.sndHom g.sndHom f.sndHom⟩
    · intro X
      rfl
    · intro X Y Z ψ φ
      induction ψ using Quot.ind with
      | _ g =>
        induction φ using Quot.ind with
        | _ f => rfl
    · intro X Y φ
      induction φ using Quot.ind with
      | _ r =>
        cases r
        rfl
    · intro X₁ Y₁ X₂ Y₂ φ₁ φ₂
      induction φ₁ using Quot.ind with
      | _ r =>
        induction φ₂ using Quot.ind with
        | _ t => rfl
  · intro S
    constructor
    · exact ⟨fun a => Quot.mk _ (epsilonRep S a), epsilon_nat S⟩
    · refine ⟨fun X => Quot.mk _ (diagRep S X), ?_⟩
      intro X Y φ
      induction φ using Quot.ind with
      | _ r =>
        apply related_from_unit S (S.id (S.tensorObj Y.1 Y.2))
        all_goals exact (S.id_comp _).symm
  · intro S X
    exact ⟨Quot.mk _ ⟨S.tensorObj X.1 X.2, S.runit _,
      S.comp (S.braid X.1 X.2) (S.runit _)⟩⟩
