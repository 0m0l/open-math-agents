import OMAStatements.S_mo_379176
import Mathlib
-- Credit: @pankajarm

namespace OMA.X90W1A
open OMA.S_mo_379176

theorem castHom_heq (C : StrictMonoidalCat) {A₁ A₂ B₁ B₂ : C.Obj}
    (h₁ : A₁ = A₂) (h₂ : B₁ = B₂) (f : C.Hom A₁ B₁) : HEq (castHom C h₁ h₂ f) f := by
  subst h₁; subst h₂; rfl

theorem comp_heq (C : StrictMonoidalCat) {X X' Y Y' Z Z' : C.Obj}
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    {g : C.Hom Y Z} {g' : C.Hom Y' Z'} {f : C.Hom X Y} {f' : C.Hom X' Y'}
    (hg : HEq g g') (hf : HEq f f') : HEq (C.comp g f) (C.comp g' f') := by
  subst hX hY hZ; cases hg; cases hf; rfl

theorem tensorHom_heq (C : StrictMonoidalCat) {X X' Y Y' Z Z' W W' : C.Obj}
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z') (hW : W = W')
    {f : C.Hom X Y} {f' : C.Hom X' Y'} {g : C.Hom Z W} {g' : C.Hom Z' W'}
    (hf : HEq f f') (hg : HEq g g') : HEq (C.tensorHom f g) (C.tensorHom f' g') := by
  subst hX hY hZ hW; cases hg; cases hf; rfl

theorem tensorHom_assoc_heq (C : StrictMonoidalCat) {X₁ Y₁ X₂ Y₂ X₃ Y₃ : C.Obj}
    (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) (h : C.Hom X₃ Y₃) :
    HEq (C.tensorHom (C.tensorHom f g) h) (C.tensorHom f (C.tensorHom g h)) := by
  rw [← C.tensorHom_assoc f g h]
  exact (castHom_heq C (C.tensorObj_assoc X₁ X₂ X₃) (C.tensorObj_assoc Y₁ Y₂ Y₃) _).symm

theorem part3 (C : BraidedStrictMonoidalCat) (X Y Z : C.base.Obj) :
      let step1 := C.base.tensorHom (C.base.id X) (C.braiding.braid Y Z)
      let step2 :=
        castHom C.base (C.base.tensorObj_assoc X Z Y) (C.base.tensorObj_assoc Z X Y)
          (C.base.tensorHom (C.braiding.braid X Z) (C.base.id Y))
      let step3 := C.base.tensorHom (C.base.id Z) (C.braiding.braid X Y)
      let alt1 :=
        castHom C.base (C.base.tensorObj_assoc X Y Z) (C.base.tensorObj_assoc Y X Z)
          (C.base.tensorHom (C.braiding.braid X Y) (C.base.id Z))
      let alt2 := C.base.tensorHom (C.base.id Y) (C.braiding.braid X Z)
      let alt3 :=
        castHom C.base (C.base.tensorObj_assoc Y Z X) (C.base.tensorObj_assoc Z Y X)
          (C.base.tensorHom (C.braiding.braid Y Z) (C.base.id X))
      C.base.comp step3 (C.base.comp step2 step1) =
        C.base.comp alt3 (C.base.comp alt2 alt1) := by
  intro step1 step2 step3 alt1 alt2 alt3
  have e1 : C.base.comp step3 step2 = castHom C.base rfl (C.base.tensorObj_assoc Z Y X)
      (C.braiding.braid X (C.base.tensorObj Z Y)) := C.braiding.hexagon_left X Z Y
  have e2 : C.base.comp alt2 alt1 = castHom C.base rfl (C.base.tensorObj_assoc Y Z X)
      (C.braiding.braid X (C.base.tensorObj Y Z)) := C.braiding.hexagon_left X Y Z
  rw [← C.base.comp_assoc, e1, e2]
  apply eq_of_heq
  have hn := C.braiding.naturality (C.base.id X) (C.braiding.braid Y Z)
  refine HEq.trans (comp_heq C.base rfl rfl (C.base.tensorObj_assoc Z Y X).symm
    (castHom_heq _ _ _ _) HEq.rfl) ?_
  rw [hn]
  exact comp_heq C.base rfl (C.base.tensorObj_assoc Y Z X) (C.base.tensorObj_assoc Z Y X)
    (castHom_heq _ _ _ _).symm (castHom_heq _ _ _ _).symm

end OMA.X90W1A

namespace OMA.X90W1A
open OMA.S_mo_379176

theorem ip_cast_val {A₁ A₂ B₁ B₂ : intPhaseBase.Obj} (h₁ : A₁ = A₂) (h₂ : B₁ = B₂)
    (f : intPhaseBase.Hom A₁ B₁) : (castHom intPhaseBase h₁ h₂ f).1 = f.1 := by
  subst h₁; subst h₂; rfl

theorem ip_ext {A B : intPhaseBase.Obj} (f g : intPhaseBase.Hom A B) (h : f.1 = g.1) : f = g :=
  Subtype.ext h

def ipb (m n : Nat) : intPhaseBase.Hom (m + n) (n + m) := ⟨(m : Int) * n, Nat.add_comm m n⟩

def ipbi (m n : Nat) : intPhaseBase.Hom (n + m) (m + n) := ⟨-((m : Int) * n), Nat.add_comm n m⟩

def ipBraid : Braiding intPhaseBase where
  braid := ipb
  braidInv := ipbi
  braid_inv_left := fun (m n : Nat) => ip_ext _ _ (by show -((m : Int) * n) + (m * n) = 0; ring)
  braid_inv_right := fun (m n : Nat) => ip_ext _ _ (by show ((m : Int) * n) + -(m * n) = 0; ring)
  naturality f g := by
    obtain ⟨a, ha⟩ := f; obtain ⟨b, hb⟩ := g
    subst ha; subst hb
    exact ip_ext _ _ (by show _ + (a + b) = (b + a) + _; ring)
  hexagon_left := fun (X Y Z : Nat) => ip_ext _ _
    ((congrArg (HAdd.hAdd (intPhaseBase.tensorHom (intPhaseBase.id Y) (ipb X Z)).1)
      (ip_cast_val _ _ _)).trans (Eq.trans (by
        show (0 + (X : Int) * Z) + ((X : Int) * Y + 0) = (X : Int) * ((Y + Z : Nat) : Int)
        push_cast; ring) (ip_cast_val _ _ _).symm))
  hexagon_right := fun (X Y Z : Nat) => ip_ext _ _
    ((congrArg (HAdd.hAdd (intPhaseBase.tensorHom (ipb X Z) (intPhaseBase.id Y)).1)
      (ip_cast_val _ _ _)).trans (Eq.trans (by
        show ((X : Int) * Z + 0) + (0 + (Y : Int) * Z) = ((X + Y : Nat) : Int) * Z
        push_cast; ring) (ip_cast_val _ _ _).symm))

theorem part5 : (∃ b : Braiding intPhaseBase,
      let u : intPhaseBase.Obj := (1 : Nat)
      intPhaseBase.comp (b.braid u u) (b.braid u u) ≠ intPhaseBase.id (intPhaseBase.tensorObj u u) ∧
      evalBraidWord ⟨intPhaseBase, b⟩ u 2 [BraidGen.pos 0 (by decide), BraidGen.pos 0 (by decide)] ≠
        evalBraidWord ⟨intPhaseBase, b⟩ u 2 []) := by
  refine ⟨ipBraid, ?_, ?_⟩
  · intro h
    have := congrArg Subtype.val h
    revert this
    show ((1 : Nat) : Int) * ((1 : Nat) : Int) + ((1 : Nat) : Int) * ((1 : Nat) : Int) = 0 → False
    norm_num
  · intro h
    have := congrArg Subtype.val h
    have hg : (evalBraidGen ⟨intPhaseBase, ipBraid⟩ (show intPhaseBase.Obj from (1 : Nat)) 2
        (BraidGen.pos 0 (by decide))).1 = 1 :=
      (ip_cast_val _ _ _).trans (by show ((1 : Nat) : Int) * ((1 : Nat) : Int) + 0 = 1; norm_num)
    change ((0 : Int) + (evalBraidGen ⟨intPhaseBase, ipBraid⟩ (show intPhaseBase.Obj from (1 : Nat)) 2
        (BraidGen.pos 0 (by decide))).1) + (evalBraidGen ⟨intPhaseBase, ipBraid⟩
        (show intPhaseBase.Obj from (1 : Nat)) 2 (BraidGen.pos 0 (by decide))).1 = 0 at this
    rw [hg] at this
    norm_num at this

theorem part6 : (∃ (c : (m n : intPhaseBase.Obj) →
          intPhaseBase.Hom (intPhaseBase.tensorObj m n) (intPhaseBase.tensorObj n m))
       (cInv : (m n : intPhaseBase.Obj) →
          intPhaseBase.Hom (intPhaseBase.tensorObj n m) (intPhaseBase.tensorObj m n)),
      let u : intPhaseBase.Obj := (1 : Nat)
      (∀ m n, intPhaseBase.comp (cInv m n) (c m n) = intPhaseBase.id (intPhaseBase.tensorObj m n)) ∧
      (∀ m n, intPhaseBase.comp (c m n) (cInv m n) = intPhaseBase.id (intPhaseBase.tensorObj n m)) ∧
      (∀ {m₁ n₁ m₂ n₂} (f : intPhaseBase.Hom m₁ n₁) (g : intPhaseBase.Hom m₂ n₂),
        intPhaseBase.comp (c n₁ n₂) (intPhaseBase.tensorHom f g) =
          intPhaseBase.comp (intPhaseBase.tensorHom g f) (c m₁ m₂)) ∧
      intPhaseBase.comp (intPhaseBase.tensorHom (intPhaseBase.id u) (c u u))
        (castHom intPhaseBase (intPhaseBase.tensorObj_assoc u u u)
          (intPhaseBase.tensorObj_assoc u u u)
          (intPhaseBase.tensorHom (c u u) (intPhaseBase.id u))) ≠
        castHom intPhaseBase rfl (intPhaseBase.tensorObj_assoc u u u)
          (c u (intPhaseBase.tensorObj u u))) := by
  refine ⟨fun m n => ⟨1, Nat.add_comm m n⟩, fun m n => ⟨-1, Nat.add_comm n m⟩, ?_, ?_, ?_, ?_⟩
  · intro m n; exact ip_ext _ _ (by show (-1 : Int) + 1 = 0; norm_num)
  · intro m n; exact ip_ext _ _ (by show (1 : Int) + -1 = 0; norm_num)
  · intro m₁ n₁ m₂ n₂ f g
    obtain ⟨a, ha⟩ := f; obtain ⟨b, hb⟩ := g
    subst ha; subst hb
    exact ip_ext _ _ (by show (1 : Int) + (a + b) = (b + a) + 1; ring)
  · intro h
    have := congrArg Subtype.val h
    exact absurd this (by decide)

end OMA.X90W1A

namespace OMA.X90W1A
open OMA.S_mo_379176

theorem castHom2_heq (G : GrayMonoid) {A B : G.Obj} {f₁ f₂ g₁ g₂ : G.Hom A B}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (α : G.Hom2 f₁ g₁) : HEq (castHom2 G hf hg α) α := by
  subst hf; subst hg; rfl

theorem vcomp_heq (G : GrayMonoid) {A B : G.Obj} {f f' g g' h h' : G.Hom A B}
    (hf : f = f') (hg : g = g') (hh : h = h') {β : G.Hom2 g h} {β' : G.Hom2 g' h'}
    {α : G.Hom2 f g} {α' : G.Hom2 f' g'} (hβ : HEq β β') (hα : HEq α α') :
    HEq (G.vcomp β α) (G.vcomp β' α') := by
  subst hf hg hh; cases hβ; cases hα; rfl

theorem part2 : (∀ (G : GrayMonoid) {A₁ A₂ B₁ B₂ C₁ C₂ : G.Obj}
      (f : G.Hom A₁ A₂) (g : G.Hom B₁ B₂) (h : G.Hom C₁ C₂),
      let p1_step1 :=
        G.whiskerR1 (G.interchanger f (G.tensorR1 g C₂)) (G.tensorL1 A₁ (G.tensorL1 B₁ h))
      let p1_step2 :=
        castHom2 G (G.comp1_assoc _ _ _).symm rfl
          (G.whiskerL1 (G.tensorL1 A₂ (G.tensorR1 g C₂)) (G.interchanger f (G.tensorL1 B₁ h)))
      let p1_step3 :=
        castHom2 G (by rw [G.tensorL1_comp, ← G.comp1_assoc]) (by rw [G.tensorL1_comp, ← G.comp1_assoc])
          (G.whiskerR1 (G.tensorL2 A₂ (G.interchanger g h)) (G.tensorR1 f (G.tensorObj B₁ C₁)))
      let p2_step1 :=
        castHom2 G (by rw [G.tensorL1_comp, G.comp1_assoc]) (by rw [G.tensorL1_comp, G.comp1_assoc])
          (G.whiskerL1 (G.tensorR1 f (G.tensorObj B₂ C₂)) (G.tensorL2 A₁ (G.interchanger g h)))
      let p2_step2 :=
        G.whiskerR1 (G.interchanger f (G.tensorL1 B₂ h)) (G.tensorL1 A₁ (G.tensorR1 g C₁))
      let p2_step3 :=
        castHom2 G (G.comp1_assoc _ _ _).symm rfl
          (G.whiskerL1 (G.tensorL1 A₂ (G.tensorL1 B₂ h)) (G.interchanger f (G.tensorR1 g C₁)))
      G.vcomp p1_step3 (G.vcomp p1_step2 p1_step1) =
        G.vcomp p2_step3 (G.vcomp p2_step2 p2_step1)) := by
  intro G A₁ A₂ B₁ B₂ C₁ C₂ f g h p1_step1 p1_step2 p1_step3 p2_step1 p2_step2 p2_step3
  have nr := G.interchanger_nat_right f (G.interchanger g h)
  have cr1 := G.interchanger_comp_right f (G.tensorR1 g C₂) (G.tensorL1 B₁ h)
  have cr2 := G.interchanger_comp_right f (G.tensorL1 B₂ h) (G.tensorR1 g C₁)
  have k1 : HEq (G.vcomp p1_step2 p1_step1)
      (G.interchanger f (G.comp1 (G.tensorR1 g C₂) (G.tensorL1 B₁ h))) := by
    rw [cr1]
    simp only [eqRec_heq_iff, heq_eqRec_iff]
    exact vcomp_heq G rfl rfl rfl ((castHom2_heq _ _ _ _).trans
      (by simp only [heq_eqRec_iff]; exact HEq.rfl)) HEq.rfl
  have k2 : HEq (G.vcomp p2_step3 p2_step2)
      (G.interchanger f (G.comp1 (G.tensorL1 B₂ h) (G.tensorR1 g C₁))) := by
    rw [cr2]
    simp only [eqRec_heq_iff, heq_eqRec_iff]
    exact vcomp_heq G rfl rfl rfl ((castHom2_heq _ _ _ _).trans
      (by simp only [heq_eqRec_iff]; exact HEq.rfl)) HEq.rfl
  apply eq_of_heq
  refine HEq.trans (vcomp_heq G ?_ ?_ ?_ (castHom2_heq _ _ _ _) k1) ?_
  all_goals try (simp only [G.tensorL1_comp, G.comp1_assoc]; done)
  rw [nr, ← G.vcomp_assoc]
  refine HEq.trans ?_ (vcomp_heq G ?_ ?_ ?_ k2.symm (castHom2_heq _ _ _ _).symm)
  all_goals try (simp only [G.tensorL1_comp, G.comp1_assoc]; done)
  all_goals try rfl

end OMA.X90W1A

namespace OMA.X90W1A
open OMA.S_mo_379176

def delo (C : BraidedStrictMonoidalCat) : GrayMonoid where
  Obj := PUnit
  Hom := fun _ _ => C.base.Obj
  Hom2 := fun {_ _} a b => C.base.Hom a b
  id1 := fun _ => C.base.unitObj
  comp1 := fun {_ _ _} g f => C.base.tensorObj g f
  comp1_id_left := fun {_ _} f => C.base.tensorObj_unit_left f
  comp1_id_right := fun {_ _} f => C.base.tensorObj_unit_right f
  comp1_assoc := fun {_ _ _ _} h g f => C.base.tensorObj_assoc h g f
  id2 := fun {_ _} f => C.base.id f
  vcomp := fun {_ _} {_ _ _} b a => C.base.comp b a
  vcomp_id_left := fun {_ _} {_ _} a => C.base.comp_id_left a
  vcomp_id_right := fun {_ _} {_ _} a => C.base.comp_id_right a
  vcomp_assoc := fun {_ _} {_ _ _ _} c b a => C.base.comp_assoc c b a
  whiskerL1 := fun {_ _ _} g {_ _} a => C.base.tensorHom (C.base.id g) a
  whiskerR1 := fun {_ _ _} {_ _} b f => C.base.tensorHom b (C.base.id f)
  whiskerL1_id2 := fun {_ _ _} g f => C.base.tensorHom_id g f
  whiskerR1_id2 := fun {_ _ _} g f => C.base.tensorHom_id g f
  whiskerL1_vcomp := fun {_ _ _} g {_ _ _} b a => by
    show C.base.tensorHom (C.base.id g) (C.base.comp b a) =
      C.base.comp (C.base.tensorHom (C.base.id g) b) (C.base.tensorHom (C.base.id g) a)
    rw [← C.base.tensorHom_comp, C.base.comp_id_left]
  whiskerR1_vcomp := fun {_ _ _} {_ _ _} b a f => by
    show C.base.tensorHom (C.base.comp b a) (C.base.id f) =
      C.base.comp (C.base.tensorHom b (C.base.id f)) (C.base.tensorHom a (C.base.id f))
    rw [← C.base.tensorHom_comp, C.base.comp_id_left]
  interchange2 := fun {_ _ _} {g₁ g₂} {f₁ f₂} b a => by
    show C.base.comp (C.base.tensorHom b (C.base.id f₂)) (C.base.tensorHom (C.base.id g₁) a) =
      C.base.comp (C.base.tensorHom (C.base.id g₂) a) (C.base.tensorHom b (C.base.id f₁))
    rw [← C.base.tensorHom_comp, ← C.base.tensorHom_comp, C.base.comp_id_left,
      C.base.comp_id_right, C.base.comp_id_left, C.base.comp_id_right]
  tensorObj := fun _ _ => PUnit.unit
  unitObj := PUnit.unit
  tensorL1 := fun _ {_ _} f => f
  tensorR1 := fun {_ _} f _ => f
  tensorL1_id := fun _ _ => rfl
  tensorR1_id := fun _ _ => rfl
  tensorL1_comp := fun _ {_ _ _} _ _ => rfl
  tensorR1_comp := fun {_ _ _} _ _ _ => rfl
  tensorL2 := fun _ {_ _} {_ _} a => a
  tensorR2 := fun {_ _} {_ _} a _ => a
  tensorL2_id2 := fun _ {_ _} _ => rfl
  tensorR2_id2 := fun {_ _} _ _ => rfl
  tensorL2_vcomp := fun _ {_ _} {_ _ _} _ _ => rfl
  tensorR2_vcomp := fun {_ _} {_ _ _} _ _ _ => rfl
  interchanger := fun {_ _ _ _} f g => C.braiding.braid f g
  interchangerInv := fun {_ _ _ _} f g => C.braiding.braidInv f g
  interchanger_inv_left := fun {_ _ _ _} f g => C.braiding.braid_inv_left f g
  interchanger_inv_right := fun {_ _ _ _} f g => C.braiding.braid_inv_right f g
  interchanger_nat_left := fun {_ _ _ _} {_ _} a g => (C.braiding.naturality a (C.base.id g)).symm
  interchanger_nat_right := fun {_ _ _ _} f {_ _} b => (C.braiding.naturality (C.base.id f) b).symm
  interchanger_comp_right := fun {_ _ _ _ _} f g₂ g₁ => by
    apply eq_of_heq
    have hx := C.braiding.hexagon_left f g₂ g₁
    refine HEq.trans (castHom_heq C.base rfl (C.base.tensorObj_assoc g₂ g₁ f) _).symm ?_
    rw [← hx]
    simp only [heq_eqRec_iff]
    refine comp_heq C.base ?_ ?_ ?_ ?_ ?_
    all_goals first | rfl | exact (C.base.tensorObj_assoc _ _ _) |
      exact (C.base.tensorObj_assoc _ _ _).symm | (simp only [heq_eqRec_iff]; exact HEq.rfl) |
      (simp only [eqRec_heq_iff]; exact HEq.rfl) |
      exact castHom_heq _ _ _ _ |
      exact (castHom_heq _ _ _ _).trans (by simp only [heq_eqRec_iff]; exact HEq.rfl)
  interchanger_comp_left := fun {_ _ _ _ _} f₂ f₁ g => by
    apply eq_of_heq
    have hx := C.braiding.hexagon_right f₂ f₁ g
    refine HEq.trans (castHom_heq C.base rfl (C.base.tensorObj_assoc g f₂ f₁).symm _).symm ?_
    rw [← hx]
    simp only [heq_eqRec_iff]
    refine comp_heq C.base ?_ ?_ ?_ ?_ ?_
    all_goals first | rfl | exact (C.base.tensorObj_assoc _ _ _) |
      exact (C.base.tensorObj_assoc _ _ _).symm | (simp only [heq_eqRec_iff]; exact HEq.rfl) |
      (simp only [eqRec_heq_iff]; exact HEq.rfl) |
      exact castHom_heq _ _ _ _ |
      exact (castHom_heq _ _ _ _).trans (by simp only [heq_eqRec_iff]; exact HEq.rfl)

def deloO (C : BraidedStrictMonoidalCat) : OneObjectGrayMonoid where
  toGrayMonoid := delo C
  obj_eq_unit := rfl
  tensorL1_eq := fun _ {_ _} _ => HEq.rfl
  tensorR1_eq := fun {_ _} _ _ => HEq.rfl

end OMA.X90W1A

namespace OMA.X90W1A
open OMA.S_mo_379176

section braid
variable (C : BraidedStrictMonoidalCat) (X : C.base.Obj)

theorem genP0 (k : Nat) (h : 0 + 1 < k + 2) : evalBraidGen C X (k + 2) (BraidGen.pos 0 h) =
    castHom C.base (C.base.tensorObj_assoc X X (tensorPow C.base X k))
      (C.base.tensorObj_assoc X X (tensorPow C.base X k))
      (C.base.tensorHom (C.braiding.braid X X) (C.base.id (tensorPow C.base X k))) := by
  rfl

theorem genN0 (k : Nat) (h : 0 + 1 < k + 2) : evalBraidGen C X (k + 2) (BraidGen.neg 0 h) =
    castHom C.base (C.base.tensorObj_assoc X X (tensorPow C.base X k))
      (C.base.tensorObj_assoc X X (tensorPow C.base X k))
      (C.base.tensorHom (C.braiding.braidInv X X) (C.base.id (tensorPow C.base X k))) := by
  rfl

theorem genPS (k i : Nat) (h : i + 1 + 1 < k + 2) : evalBraidGen C X (k + 2) (BraidGen.pos (i + 1) h) =
    C.base.tensorHom (C.base.id X) (evalBraidGen C X (k + 1) (BraidGen.pos i (by omega))) := by
  rfl

theorem genNS (k i : Nat) (h : i + 1 + 1 < k + 2) : evalBraidGen C X (k + 2) (BraidGen.neg (i + 1) h) =
    C.base.tensorHom (C.base.id X) (evalBraidGen C X (k + 1) (BraidGen.neg i (by omega))) := by
  rfl

theorem castHom_comp' (B : StrictMonoidalCat) {A₁ A₂ B₁ B₂ C₁ C₂ : B.Obj}
    (e₁ : A₁ = A₂) (e₂ : B₁ = B₂) (e₃ : C₁ = C₂) (g : B.Hom B₁ C₁) (f : B.Hom A₁ B₁) :
    B.comp (castHom B e₂ e₃ g) (castHom B e₁ e₂ f) = castHom B e₁ e₃ (B.comp g f) := by
  subst e₁ e₂ e₃; rfl

theorem castHom_id' (B : StrictMonoidalCat) {A₁ A₂ : B.Obj} (e : A₁ = A₂) :
    castHom B e e (B.id A₁) = B.id A₂ := by
  subst e; rfl

theorem tensor_id_comp (B : StrictMonoidalCat) {X Y Z : B.Obj} (W : B.Obj)
    (g : B.Hom Y Z) (f : B.Hom X Y) :
    B.comp (B.tensorHom (B.id W) g) (B.tensorHom (B.id W) f) = B.tensorHom (B.id W) (B.comp g f) := by
  rw [← B.tensorHom_comp, B.comp_id_left]

theorem inv1 : ∀ (i n : Nat) (hi : i + 1 < n),
    C.base.comp (evalBraidGen C X n (BraidGen.neg i hi)) (evalBraidGen C X n (BraidGen.pos i hi)) =
      C.base.id (tensorPow C.base X n) := by
  intro i
  induction i with
  | zero =>
    intro n hi
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [genP0, genN0]
    exact (castHom_comp' _ _ _ _ _ _).trans (by
      rw [← C.base.tensorHom_comp, C.braiding.braid_inv_left, C.base.comp_id_left, C.base.tensorHom_id]
      exact castHom_id' _ _)
  | succ i ih =>
    intro n hi
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [genPS, genNS]
    exact (tensor_id_comp _ _ _ _).trans (by rw [ih, C.base.tensorHom_id]; rfl)

theorem inv2 : ∀ (i n : Nat) (hi : i + 1 < n),
    C.base.comp (evalBraidGen C X n (BraidGen.pos i hi)) (evalBraidGen C X n (BraidGen.neg i hi)) =
      C.base.id (tensorPow C.base X n) := by
  intro i
  induction i with
  | zero =>
    intro n hi
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [genP0, genN0]
    exact (castHom_comp' _ _ _ _ _ _).trans (by
      rw [← C.base.tensorHom_comp, C.braiding.braid_inv_right, C.base.comp_id_left, C.base.tensorHom_id]
      exact castHom_id' _ _)
  | succ i ih =>
    intro n hi
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [genPS, genNS]
    exact (tensor_id_comp _ _ _ _).trans (by rw [ih, C.base.tensorHom_id]; rfl)

end braid
end OMA.X90W1A

namespace OMA.X90W1A
open OMA.S_mo_379176

section braid2
variable (C : BraidedStrictMonoidalCat) (X : C.base.Obj)

theorem farc : ∀ (i j n : Nat) (hi : i + 1 < n) (hj : j + 1 < n), i + 2 ≤ j →
    C.base.comp (evalBraidGen C X n (BraidGen.pos j hj)) (evalBraidGen C X n (BraidGen.pos i hi)) =
      C.base.comp (evalBraidGen C X n (BraidGen.pos i hi)) (evalBraidGen C X n (BraidGen.pos j hj)) := by
  intro i
  induction i with
  | zero =>
    intro j n hi hj hij
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    have e1 := genP0 C X (k + 1) hi
    have e2 := genPS C X (k + 1) (j + 1) hj
    have e3 := genPS C X k j (by omega)
    rw [e1, e2, e3]
    have eo : C.base.tensorObj (C.base.tensorObj X X) (tensorPow C.base X (k + 1)) =
        C.base.tensorObj X (C.base.tensorObj X (tensorPow C.base X (k + 1))) :=
      C.base.tensorObj_assoc _ _ _
    have H1 : HEq (C.base.tensorHom (C.base.id X) (C.base.tensorHom (C.base.id X)
        (evalBraidGen C X (k + 1) (BraidGen.pos j (by omega)))))
        (C.base.tensorHom (C.base.id (C.base.tensorObj X X))
          (evalBraidGen C X (k + 1) (BraidGen.pos j (by omega)))) := by
      rw [← C.base.tensorHom_id]
      exact (tensorHom_assoc_heq _ _ _ _).symm
    have L : C.base.comp (C.base.tensorHom (C.base.id (C.base.tensorObj X X))
          (evalBraidGen C X (k + 1) (BraidGen.pos j (by omega))))
        (C.base.tensorHom (C.braiding.braid X X) (C.base.id (tensorPow C.base X (k + 1)))) =
        C.base.tensorHom (C.braiding.braid X X) (evalBraidGen C X (k + 1) (BraidGen.pos j (by omega))) := by
      rw [← C.base.tensorHom_comp, C.base.comp_id_left, C.base.comp_id_right]
    have R : C.base.comp (C.base.tensorHom (C.braiding.braid X X) (C.base.id (tensorPow C.base X (k + 1))))
        (C.base.tensorHom (C.base.id (C.base.tensorObj X X))
          (evalBraidGen C X (k + 1) (BraidGen.pos j (by omega)))) =
        C.base.tensorHom (C.braiding.braid X X) (evalBraidGen C X (k + 1) (BraidGen.pos j (by omega))) := by
      rw [← C.base.tensorHom_comp, C.base.comp_id_left, C.base.comp_id_right]
    apply eq_of_heq
    exact ((comp_heq C.base eo.symm eo.symm eo.symm H1 (castHom_heq _ _ _ _)).trans (heq_of_eq L)).trans
      ((heq_of_eq R).symm.trans (comp_heq C.base eo eo eo (castHom_heq _ _ _ _).symm H1.symm))
  | succ i ih =>
    intro j n hi hj hij
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [genPS, genPS]
    exact (tensor_id_comp _ _ _ _).trans ((congrArg _ (ih j (k + 1) _ _ (by omega))).trans
      (tensor_id_comp _ _ _ _).symm)

theorem ybc : ∀ (i n : Nat) (h1 : i + 1 < n) (h2 : i + 1 + 1 < n),
    C.base.comp (evalBraidGen C X n (BraidGen.pos i h1))
      (C.base.comp (evalBraidGen C X n (BraidGen.pos (i + 1) h2)) (evalBraidGen C X n (BraidGen.pos i h1))) =
    C.base.comp (evalBraidGen C X n (BraidGen.pos (i + 1) h2))
      (C.base.comp (evalBraidGen C X n (BraidGen.pos i h1)) (evalBraidGen C X n (BraidGen.pos (i + 1) h2))) := by
  intro i
  induction i with
  | zero =>
    intro n h1 h2
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    have e1 := genP0 C X (k + 1) h1
    have e2 := genPS C X (k + 1) 0 h2
    have e3 := genP0 C X k (by omega)
    rw [e1, e2, e3]
    have Y3 := part3 C X X X
    simp only at Y3
    have eo : C.base.tensorObj (C.base.tensorObj X (C.base.tensorObj X X)) (tensorPow C.base X k) =
        C.base.tensorObj X (C.base.tensorObj X (C.base.tensorObj X (tensorPow C.base X k))) := by
      rw [C.base.tensorObj_assoc, C.base.tensorObj_assoc]
    have HA : HEq (castHom C.base (C.base.tensorObj_assoc X X (tensorPow C.base X (k + 1)))
        (C.base.tensorObj_assoc X X (tensorPow C.base X (k + 1)))
        (C.base.tensorHom (C.braiding.braid X X) (C.base.id (tensorPow C.base X (k + 1)))))
        (C.base.tensorHom (castHom C.base (C.base.tensorObj_assoc X X X) (C.base.tensorObj_assoc X X X)
          (C.base.tensorHom (C.braiding.braid X X) (C.base.id X))) (C.base.id (tensorPow C.base X k))) := by
      refine (castHom_heq _ _ _ _).trans ?_
      refine HEq.trans ?_ (tensorHom_heq C.base (C.base.tensorObj_assoc X X X)
        (C.base.tensorObj_assoc X X X) rfl rfl (castHom_heq C.base (C.base.tensorObj_assoc X X X)
        (C.base.tensorObj_assoc X X X) (C.base.tensorHom (C.braiding.braid X X) (C.base.id X))).symm
        (HEq.refl (C.base.id (tensorPow C.base X k))))
      refine HEq.trans ?_ (tensorHom_assoc_heq _ _ _ _).symm
      rw [C.base.tensorHom_id]
      rfl
    have HB : HEq (C.base.tensorHom (C.base.id X) (castHom C.base (C.base.tensorObj_assoc X X (tensorPow C.base X k))
        (C.base.tensorObj_assoc X X (tensorPow C.base X k))
        (C.base.tensorHom (C.braiding.braid X X) (C.base.id (tensorPow C.base X k)))))
        (C.base.tensorHom (C.base.tensorHom (C.base.id X) (C.braiding.braid X X))
          (C.base.id (tensorPow C.base X k))) := by
      refine HEq.trans ?_ (tensorHom_assoc_heq _ _ _ _).symm
      exact tensorHom_heq C.base rfl rfl (C.base.tensorObj_assoc X X (tensorPow C.base X k)).symm
        (C.base.tensorObj_assoc X X (tensorPow C.base X k)).symm HEq.rfl (castHom_heq _ _ _ _)
    apply eq_of_heq
    refine (comp_heq C.base eo.symm eo.symm eo.symm HA
      (comp_heq C.base eo.symm eo.symm eo.symm HB HA)).trans ?_
    refine HEq.trans ?_ (comp_heq C.base eo eo eo HB.symm
      (comp_heq C.base eo eo eo HA.symm HB.symm))
    apply heq_of_eq
    rw [← C.base.tensorHom_comp, ← C.base.tensorHom_comp, ← C.base.tensorHom_comp,
      ← C.base.tensorHom_comp, Y3]
  | succ i ih =>
    intro n h1 h2
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [genPS, genPS]
    erw [tensor_id_comp, tensor_id_comp, tensor_id_comp, tensor_id_comp, ih]

end braid2
end OMA.X90W1A

namespace OMA.X90W1A
open OMA.S_mo_379176

theorem eval_append (C : BraidedStrictMonoidalCat) (X : C.base.Obj) (n : Nat) :
    ∀ u v : BraidWord n, evalBraidWord C X n (u ++ v) =
      C.base.comp (evalBraidWord C X n v) (evalBraidWord C X n u) := by
  intro u v
  induction u with
  | nil => exact (C.base.comp_id_right _).symm
  | cons g u ih =>
    show C.base.comp (evalBraidWord C X n (u ++ v)) (evalBraidGen C X n g) =
      C.base.comp (evalBraidWord C X n v) (C.base.comp (evalBraidWord C X n u) (evalBraidGen C X n g))
    rw [ih, C.base.comp_assoc]

theorem part4 : (∀ (C : BraidedStrictMonoidalCat) (X : C.base.Obj) (n : Nat)
      (w₁ w₂ : BraidWord n),
      BraidEquiv n w₁ w₂ → evalBraidWord C X n w₁ = evalBraidWord C X n w₂) := by
  intro C X n w₁ w₂ h
  induction h with
  | refl w => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | append _ _ ih1 ih2 => rw [eval_append, eval_append, ih1, ih2]
  | inv_right i hi =>
    show C.base.comp (C.base.comp (C.base.id _) (evalBraidGen C X n _)) (evalBraidGen C X n _) = C.base.id _
    rw [C.base.comp_id_left]
    exact inv1 C X i n hi
  | inv_left i hi =>
    show C.base.comp (C.base.comp (C.base.id _) (evalBraidGen C X n _)) (evalBraidGen C X n _) = C.base.id _
    rw [C.base.comp_id_left]
    exact inv2 C X i n hi
  | far_comm i j hi hj hfar =>
    show C.base.comp (C.base.comp (C.base.id _) (evalBraidGen C X n _)) (evalBraidGen C X n _) =
      C.base.comp (C.base.comp (C.base.id _) (evalBraidGen C X n _)) (evalBraidGen C X n _)
    rw [C.base.comp_id_left, C.base.comp_id_left]
    exact farc C X i j n hi hj hfar
  | yang_baxter i h1 h2 =>
    show C.base.comp (C.base.comp (C.base.comp (C.base.id _) (evalBraidGen C X n _))
        (evalBraidGen C X n _)) (evalBraidGen C X n _) =
      C.base.comp (C.base.comp (C.base.comp (C.base.id _) (evalBraidGen C X n _))
        (evalBraidGen C X n _)) (evalBraidGen C X n _)
    rw [C.base.comp_id_left, C.base.comp_id_left, C.base.comp_assoc, C.base.comp_assoc]
    exact ybc C X i n h1 h2

theorem part1 : (∀ C : BraidedStrictMonoidalCat,
      ∃ G : OneObjectGrayMonoid,
        ∃ eObj : G.Obj ≃ PUnit,
        ∃ eHom : G.Hom (eObj.symm ()) (eObj.symm ()) ≃ C.base.Obj,
        (∀ X Y : C.base.Obj,
          eHom (G.comp1 (eHom.symm X) (eHom.symm Y)) = C.base.tensorObj X Y) ∧
        (eHom (G.id1 (eObj.symm ())) = C.base.unitObj) ∧
        (∀ X Y : C.base.Obj,
          Nonempty (G.Hom2 (eHom.symm (C.base.tensorObj X Y)) (eHom.symm (C.base.tensorObj Y X)) ≃
            C.base.Hom (C.base.tensorObj X Y) (C.base.tensorObj Y X)))) := by
  intro C
  exact ⟨deloO C, Equiv.refl _, Equiv.refl _, fun _ _ => rfl, rfl, fun _ _ => ⟨Equiv.refl _⟩⟩

end OMA.X90W1A

theorem OMA.solution : type_of% @OMA.S_mo_379176.main :=
  ⟨OMA.X90W1A.part1, OMA.X90W1A.part2, OMA.X90W1A.part3, OMA.X90W1A.part4, OMA.X90W1A.part5,
    OMA.X90W1A.part6⟩
