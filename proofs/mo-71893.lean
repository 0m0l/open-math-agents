import OMAStatements.S_mo_71893

open OMA.S_mo_71893
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

namespace OMA.P_mo_71893

inductive C : Type
  | bot | p0 | p1 | W | a0 | a1 | S1 | c0 | b0 | b1 | top
  deriving DecidableEq

def C.toSet : C → Finset (Fin 6)
  | .bot => ∅
  | .p0  => {0}
  | .p1  => {1}
  | .W   => {0, 1}
  | .a0  => {0, 1, 2}
  | .a1  => {0, 1, 3}
  | .S1  => {0, 1, 2, 3}
  | .c0  => {0, 1, 2, 4}
  | .b0  => {0, 1, 2, 3, 4}
  | .b1  => {0, 1, 2, 3, 5}
  | .top => {0, 1, 2, 3, 4, 5}

lemma C.toSet_injective : Function.Injective C.toSet := by
  intro x y h
  cases x <;> cases y <;> first | rfl | exact absurd h (by decide)

def C.infOp : C → C → C
  | .bot, _ => .bot
  | _, .bot => .bot
  | .top, y => y
  | x, .top => x
  | .p0, .p0 => .p0
  | .p0, .p1 => .bot
  | .p0, _ => .p0
  | .p1, .p0 => .bot
  | .p1, .p1 => .p1
  | .p1, _ => .p1
  | .W, .p0 => .p0
  | .W, .p1 => .p1
  | .W, _ => .W
  | .a0, .p0 => .p0
  | .a0, .p1 => .p1
  | .a0, .W => .W
  | .a0, .a1 => .W
  | .a0, _ => .a0
  | .a1, .p0 => .p0
  | .a1, .p1 => .p1
  | .a1, .W => .W
  | .a1, .a0 => .W
  | .a1, .c0 => .W
  | .a1, _ => .a1
  | .S1, .p0 => .p0
  | .S1, .p1 => .p1
  | .S1, .W => .W
  | .S1, .a0 => .a0
  | .S1, .a1 => .a1
  | .S1, .c0 => .a0
  | .S1, _ => .S1
  | .c0, .p0 => .p0
  | .c0, .p1 => .p1
  | .c0, .W => .W
  | .c0, .a0 => .a0
  | .c0, .a1 => .W
  | .c0, .S1 => .a0
  | .c0, .b1 => .a0
  | .c0, _ => .c0
  | .b0, .p0 => .p0
  | .b0, .p1 => .p1
  | .b0, .W => .W
  | .b0, .a0 => .a0
  | .b0, .a1 => .a1
  | .b0, .S1 => .S1
  | .b0, .c0 => .c0
  | .b0, .b0 => .b0
  | .b0, .b1 => .S1
  | .b1, .p0 => .p0
  | .b1, .p1 => .p1
  | .b1, .W => .W
  | .b1, .a0 => .a0
  | .b1, .a1 => .a1
  | .b1, .S1 => .S1
  | .b1, .c0 => .a0
  | .b1, .b0 => .S1
  | .b1, .b1 => .b1

lemma C.toSet_infOp (x y : C) : (C.infOp x y).toSet = x.toSet ∩ y.toSet := by
  cases x <;> cases y <;> decide

instance : LE C where
  le x y := x.toSet ⊆ y.toSet

instance : DecidableRel ((· ≤ ·) : C → C → Prop) :=
  fun x y => inferInstanceAs (Decidable (x.toSet ⊆ y.toSet))

instance : SemilatticeInf C where
  le_refl x := Finset.Subset.refl x.toSet
  le_trans _ _ _ h1 h2 := Finset.Subset.trans h1 h2
  le_antisymm _ _ h1 h2 := C.toSet_injective (Finset.Subset.antisymm h1 h2)
  inf := C.infOp
  inf_le_left x y := by
    change (C.infOp x y).toSet ⊆ x.toSet
    rw [C.toSet_infOp]
    exact Finset.inter_subset_left
  inf_le_right x y := by
    change (C.infOp x y).toSet ⊆ y.toSet
    rw [C.toSet_infOp]
    exact Finset.inter_subset_right
  le_inf x y z h1 h2 := by
    change x.toSet ⊆ (C.infOp y z).toSet
    rw [C.toSet_infOp]
    exact Finset.subset_inter h1 h2

instance : OrderTop C where
  top := .top
  le_top x := by cases x <;> decide

lemma C.bot_le (x : C) : C.bot ≤ x := by cases x <;> decide

instance {X Y : C} (f : X ⟶ Y) : Mono f where
  right_cancellation _ _ _ := Subsingleton.elim _ _

def mkSquare {X₁ X₂ X₃ X₄ : C}
    (h12 : X₁ ≤ X₂) (h13 : X₁ ≤ X₃) (h24 : X₂ ≤ X₄) (h34 : X₃ ≤ X₄) : Square C where
  X₁ := X₁
  X₂ := X₂
  X₃ := X₃
  X₄ := X₄
  f₁₂ := homOfLE h12
  f₁₃ := homOfLE h13
  f₂₄ := homOfLE h24
  f₃₄ := homOfLE h34
  fac := Subsingleton.elim _ _

lemma mkSquare_isPullback {X₁ X₂ X₃ X₄ : C}
    (h12 : X₁ ≤ X₂) (h13 : X₁ ≤ X₃) (h24 : X₂ ≤ X₄) (h34 : X₃ ≤ X₄)
    (hinf : X₂ ⊓ X₃ = X₁) :
    (mkSquare h12 h13 h24 h34).IsPullback := by
  apply Square.IsPullback.mk
  refine PullbackCone.IsLimit.mk _ (fun s => homOfLE ?_)
    (fun _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)
    (fun _ _ _ _ => Subsingleton.elim _ _)
  exact le_trans (le_inf (leOfHom s.fst) (leOfHom s.snd)) hinf.le

-- Grothendieck topologies J1 and J2 on C

def memJ1 : (X : C) → Sieve X → Prop
  | .bot, _ => True
  | .W, S => S (homOfLE (by decide : C.p0 ≤ C.W)) ∧ S (homOfLE (by decide : C.p1 ≤ C.W))
  | .S1, S => S (homOfLE (by decide : C.a0 ≤ C.S1)) ∧ S (homOfLE (by decide : C.a1 ≤ C.S1))
  | .top, S => S (homOfLE (by decide : C.b0 ≤ C.top)) ∧ S (homOfLE (by decide : C.b1 ≤ C.top))
  | X, S => S (𝟙 X)

def memJ2 : (X : C) → Sieve X → Prop
  | .bot, _ => True
  | .W, S => S (homOfLE (by decide : C.p0 ≤ C.W)) ∧ S (homOfLE (by decide : C.p1 ≤ C.W))
  | .S1, S => S (homOfLE (by decide : C.a0 ≤ C.S1)) ∧ S (homOfLE (by decide : C.a1 ≤ C.S1))
  | .b0, S => S (homOfLE (by decide : C.c0 ≤ C.b0)) ∧ S (homOfLE (by decide : C.a1 ≤ C.b0))
  | .top, S => S (homOfLE (by decide : C.c0 ≤ C.top)) ∧ S (homOfLE (by decide : C.b1 ≤ C.top))
  | X, S => S (𝟙 X)

lemma sieve_of_le {X Y Z : C} {S : Sieve X} {f : Y ⟶ X} (hf : S f)
    {g : Z ⟶ X} (h : Z ≤ Y) : S g := by
  have heq : homOfLE h ≫ f = g := Subsingleton.elim _ _
  rw [← heq]
  exact S.downward_closed hf (homOfLE h)

def J1 : GrothendieckTopology C where
  sieves X := { S | memJ1 X S }
  top_mem' X := by cases X <;> simp [memJ1]
  pullback_stable' X Y S f hS := by
    have hle : Y ≤ X := leOfHom f
    cases X <;> cases Y <;> try (exfalso; exact absurd hle (by decide))
    all_goals simp only [memJ1] at hS ⊢
    all_goals first
      | trivial
      | exact sieve_of_le hS (by decide)
      | exact sieve_of_le hS.1 (by decide)
      | exact sieve_of_le hS.2 (by decide)
      | exact ⟨sieve_of_le hS (by decide), sieve_of_le hS (by decide)⟩
      | exact ⟨sieve_of_le hS.1 (by decide), sieve_of_le hS.1 (by decide)⟩
      | exact ⟨sieve_of_le hS.2 (by decide), sieve_of_le hS.2 (by decide)⟩
      | exact ⟨sieve_of_le hS.1 (by decide), sieve_of_le hS.2 (by decide)⟩
      | exact ⟨sieve_of_le hS.2 (by decide), sieve_of_le hS.1 (by decide)⟩
  transitive' X S hS R hR := by
    cases X <;> simp only [memJ1] at hS ⊢ <;>
      first | trivial | simpa [memJ1] using hR hS |
        exact ⟨by simpa [memJ1] using hR hS.1, by simpa [memJ1] using hR hS.2⟩

def J2 : GrothendieckTopology C where
  sieves X := { S | memJ2 X S }
  top_mem' X := by cases X <;> simp [memJ2]
  pullback_stable' X Y S f hS := by
    have hle : Y ≤ X := leOfHom f
    cases X <;> cases Y <;> try (exfalso; exact absurd hle (by decide))
    all_goals simp only [memJ2] at hS ⊢
    all_goals first
      | trivial
      | exact sieve_of_le hS (by decide)
      | exact sieve_of_le hS.1 (by decide)
      | exact sieve_of_le hS.2 (by decide)
      | exact ⟨sieve_of_le hS (by decide), sieve_of_le hS (by decide)⟩
      | exact ⟨sieve_of_le hS.1 (by decide), sieve_of_le hS.1 (by decide)⟩
      | exact ⟨sieve_of_le hS.2 (by decide), sieve_of_le hS.2 (by decide)⟩
      | exact ⟨sieve_of_le hS.1 (by decide), sieve_of_le hS.2 (by decide)⟩
      | exact ⟨sieve_of_le hS.2 (by decide), sieve_of_le hS.1 (by decide)⟩
  transitive' X S hS R hR := by
    cases X <;> simp only [memJ2] at hS ⊢ <;>
      first | trivial | simpa [memJ2] using hR hS |
        exact ⟨by simpa [memJ2] using hR hS.1, by simpa [memJ2] using hR hS.2⟩

lemma hleJ : J1 ≤ J2 := by
  intro X S hS
  cases X <;> simp only [J1, J2, memJ1, memJ2] at hS ⊢
  · trivial
  · exact hS
  · exact hS
  · exact hS
  · exact hS
  · exact hS
  · exact hS
  · exact hS
  · exact ⟨S.downward_closed hS (homOfLE (by decide : C.c0 ≤ C.b0)),
           S.downward_closed hS (homOfLE (by decide : C.a1 ≤ C.b0))⟩
  · exact hS
  · exact ⟨by convert S.downward_closed hS.1 (homOfLE (by decide : C.c0 ≤ C.b0)); apply Subsingleton.elim, hS.2⟩

instance : J2.Subcanonical := by
  apply GrothendieckTopology.Subcanonical.of_isSheaf_yoneda_obj
  intro Z X S hS x _
  have hXZ : X ≤ Z := by
    cases X <;> simp only [J2, memJ2] at hS
    · exact C.bot_le Z
    · exact leOfHom (x (𝟙 C.p0) hS)
    · exact leOfHom (x (𝟙 C.p1) hS)
    · have h0 : C.p0 ≤ Z := leOfHom (x _ hS.1)
      have h1 : C.p1 ≤ Z := leOfHom (x _ hS.2)
      cases Z <;> first | decide | (exfalso; exact absurd h0 (by decide)) | (exfalso; exact absurd h1 (by decide))
    · exact leOfHom (x (𝟙 C.a0) hS)
    · exact leOfHom (x (𝟙 C.a1) hS)
    · have h0 : C.a0 ≤ Z := leOfHom (x _ hS.1)
      have h1 : C.a1 ≤ Z := leOfHom (x _ hS.2)
      cases Z <;> first | decide | (exfalso; exact absurd h0 (by decide)) | (exfalso; exact absurd h1 (by decide))
    · exact leOfHom (x (𝟙 C.c0) hS)
    · have h0 : C.c0 ≤ Z := leOfHom (x _ hS.1)
      have h1 : C.a1 ≤ Z := leOfHom (x _ hS.2)
      cases Z <;> first | decide | (exfalso; exact absurd h0 (by decide)) | (exfalso; exact absurd h1 (by decide))
    · exact leOfHom (x (𝟙 C.b1) hS)
    · have h0 : C.c0 ≤ Z := leOfHom (x _ hS.1)
      have h1 : C.b1 ≤ Z := leOfHom (x _ hS.2)
      cases Z <;> first | decide | (exfalso; exact absurd h0 (by decide)) | (exfalso; exact absurd h1 (by decide))
  refine ⟨homOfLE hXZ, fun _ _ _ => ?_, fun _ _ => ?_⟩
  · exact Subsingleton.elim (α := _ ⟶ Z) _ _
  · exact Subsingleton.elim (α := X ⟶ Z) _ _

instance : J1.Subcanonical := GrothendieckTopology.Subcanonical.of_le hleJ

-- The J2-sheaf F of abelian groups

inductive Kind
  | bot | W | Z
  deriving DecidableEq

def C.kind : C → Kind
  | .bot => .bot
  | .W   => .W
  | _    => .Z

def FObjKind : Kind → AddCommGrpCat.{0}
  | .bot => AddCommGrpCat.of PUnit
  | .W   => AddCommGrpCat.of (ℤ × ℤ)
  | .Z   => AddCommGrpCat.of ℤ

def FObj (X : C) : AddCommGrpCat.{0} := FObjKind X.kind

def diagHom : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of (ℤ × ℤ) :=
  AddCommGrpCat.ofHom { toFun := fun z => (z, z), map_zero' := rfl, map_add' := fun _ _ => rfl }

def fstHom : AddCommGrpCat.of (ℤ × ℤ) ⟶ AddCommGrpCat.of ℤ :=
  AddCommGrpCat.ofHom (AddMonoidHom.fst ℤ ℤ)

def sndHom : AddCommGrpCat.of (ℤ × ℤ) ⟶ AddCommGrpCat.of ℤ :=
  AddCommGrpCat.ofHom (AddMonoidHom.snd ℤ ℤ)

def FMapKind (isP0 isP1 : Bool) : (kX kY : Kind) → (FObjKind kY ⟶ FObjKind kX)
  | .bot, _ => 0
  | .W, .W => 𝟙 _
  | .W, .Z => diagHom
  | .Z, .W => if isP0 then fstHom else if isP1 then sndHom else 0
  | .Z, .Z => 𝟙 _
  | _, _ => 0

def C.isP0 : C → Bool
  | .p0 => true
  | _   => false

def C.isP1 : C → Bool
  | .p1 => true
  | _   => false

def FMap (X Y : C) : FObj Y ⟶ FObj X :=
  FMapKind X.isP0 X.isP1 X.kind Y.kind

lemma FMap_id (X : C) : FMap X X = 𝟙 (FObj X) := by
  cases X <;> first | rfl | (ext; rfl)

lemma diagHom_comp_fstHom : diagHom ≫ fstHom = 𝟙 (AddCommGrpCat.of ℤ) := by
  ext z; rfl

lemma diagHom_comp_sndHom : diagHom ≫ sndHom = 𝟙 (AddCommGrpCat.of ℤ) := by
  ext z; rfl

lemma FMapKind_comp (kX kY kZ : Kind) (p0X p1X p0Y p1Y : Bool)
    (h : (kX = .bot) ∨
         (kX = .W ∧ kY = .W ∧ kZ = .W) ∨
         (kX = .W ∧ kY = .W ∧ kZ = .Z) ∨
         (kX = .W ∧ kY = .Z ∧ kZ = .Z) ∨
         (kX = .Z ∧ kY = .W ∧ kZ = .W) ∨
         (kX = .Z ∧ kY = .W ∧ kZ = .Z ∧ (p0X = true ∨ p1X = true)) ∨
         (kX = .Z ∧ kY = .Z ∧ kZ = .W ∧ p0X = p0Y ∧ p1X = p1Y) ∨
         (kX = .Z ∧ kY = .Z ∧ kZ = .Z)) :
    FMapKind p0Y p1Y kY kZ ≫ FMapKind p0X p1X kX kY = FMapKind p0X p1X kX kZ := by
  rcases h with rfl | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, hp⟩ | ⟨rfl, rfl, rfl, hp0, hp1⟩ | ⟨rfl, rfl, rfl⟩
  · ext; exact Subsingleton.elim (α := PUnit) _ _
  · exact Category.id_comp _
  · exact Category.comp_id _
  · exact Category.id_comp _
  · exact Category.id_comp _
  · rcases hp with rfl | rfl
    · exact diagHom_comp_fstHom
    · cases p0X
      · exact diagHom_comp_sndHom
      · exact diagHom_comp_fstHom
  · subst hp0; subst hp1; exact Category.comp_id _
  · exact Category.id_comp _

lemma FMap_comp_valid (X Y Z : C) (h1 : X ≤ Y) (h2 : Y ≤ Z) :
    (X.kind = .bot) ∨
    (X.kind = .W ∧ Y.kind = .W ∧ Z.kind = .W) ∨
    (X.kind = .W ∧ Y.kind = .W ∧ Z.kind = .Z) ∨
    (X.kind = .W ∧ Y.kind = .Z ∧ Z.kind = .Z) ∨
    (X.kind = .Z ∧ Y.kind = .W ∧ Z.kind = .W) ∨
    (X.kind = .Z ∧ Y.kind = .W ∧ Z.kind = .Z ∧ (X.isP0 = true ∨ X.isP1 = true)) ∨
    (X.kind = .Z ∧ Y.kind = .Z ∧ Z.kind = .W ∧ X.isP0 = Y.isP0 ∧ X.isP1 = Y.isP1) ∨
    (X.kind = .Z ∧ Y.kind = .Z ∧ Z.kind = .Z) := by
  cases X <;> cases Y <;> cases Z <;>
    first | exact absurd h1 (by decide) | exact absurd h2 (by decide) | decide

lemma FMap_comp {X Y Z : C} (h1 : X ≤ Y) (h2 : Y ≤ Z) :
    FMap Y Z ≫ FMap X Y = FMap X Z :=
  FMapKind_comp X.kind Y.kind Z.kind X.isP0 X.isP1 Y.isP0 Y.isP1 (FMap_comp_valid X Y Z h1 h2)

def FPresheaf : Cᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj X := FObj X.unop
  map {X Y} _ := FMap Y.unop X.unop
  map_id X := FMap_id X.unop
  map_comp f g := (FMap_comp (leOfHom g.unop) (leOfHom f.unop)).symm

lemma isSheafFor_id {X : C} {S : Sieve X} (hS : S (𝟙 X)) :
    Presieve.IsSheafFor (FPresheaf ⋙ forget AddCommGrpCat.{0}) S.arrows := by
  intro x hx
  refine ⟨x (𝟙 X) hS, fun Y f hf => ?_, fun t ht => by simpa using ht (𝟙 X) hS⟩
  have h := hx f (𝟙 Y) hS hf (Subsingleton.elim _ _)
  simpa using h

lemma isSheafFor_Z_amalg {X U V : C} {S : Sieve X}
    (hX : X.kind = .Z) (hU : U.kind = .Z) (hV : V.kind = .Z)
    (hUX : U ≤ X) (hVX : V ≤ X)
    (hSU : S (homOfLE hUX)) (hSV : S (homOfLE hVX))
    (hcover : ∀ Y : C, Y ≤ X → Y = .bot ∨ Y ≤ U ∨ Y ≤ V ∨
      ∃ A : C, A.kind = .Z ∧ Y.kind = .Z ∧ A ≤ Y ∧ A ≤ U)
    (hUV : ∃ M : C, (M = .W ∨ M.kind = .Z) ∧ M ≤ U ∧ M ≤ V) :
    Presieve.IsSheafFor (FPresheaf ⋙ forget AddCommGrpCat.{0}) S.arrows := by
  intro x hx
  have hMap_id_Z : ∀ (A B : C) (hA : A.kind = .Z) (hB : B.kind = .Z) (f : A ⟶ B)
      (v : (FPresheaf ⋙ forget AddCommGrpCat.{0}).obj (op B)),
      (FPresheaf ⋙ forget AddCommGrpCat.{0}).map f.op v =
        cast (by simp [FPresheaf, FObj, hA, hB]) v := by
    intro A B hA hB f v
    cases A <;> cases B <;>
      first | (exfalso; exact absurd hA (by decide)) | (exfalso; exact absurd hB (by decide)) | rfl
  let t : (FPresheaf ⋙ forget AddCommGrpCat.{0}).obj (op X) :=
    cast (by simp [FPresheaf, FObj, hU, hX]) (x (homOfLE hUX) hSU)
  have htU : (FPresheaf ⋙ forget AddCommGrpCat.{0}).map (homOfLE hUX).op t = x (homOfLE hUX) hSU := by
    rw [hMap_id_Z U X hU hX]
    simp [t]
  have htV : (FPresheaf ⋙ forget AddCommGrpCat.{0}).map (homOfLE hVX).op t = x (homOfLE hVX) hSV := by
    obtain ⟨M, hM, hMU, hMV⟩ := hUV
    have hcomp := hx (homOfLE hMV) (homOfLE hMU) hSV hSU (Subsingleton.elim _ _)
    rw [← htU] at hcomp
    rcases hM with rfl | hMZ
    · have h1 : (FPresheaf ⋙ forget AddCommGrpCat.{0}).map (homOfLE hMU).op
          ((FPresheaf ⋙ forget AddCommGrpCat.{0}).map (homOfLE hUX).op t) =
          (FPresheaf ⋙ forget AddCommGrpCat.{0}).map (homOfLE hMV).op
          ((FPresheaf ⋙ forget AddCommGrpCat.{0}).map (homOfLE hVX).op t) := by
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
        have heq : homOfLE hMU ≫ homOfLE hUX = homOfLE hMV ≫ homOfLE hVX := Subsingleton.elim _ _
        rw [heq]
      rw [h1] at hcomp
      cases V <;> try (exfalso; exact absurd hV (by decide))
      all_goals exact congrArg Prod.fst hcomp.symm
    · have h1 : (FPresheaf ⋙ forget AddCommGrpCat.{0}).map (homOfLE hMU).op
          ((FPresheaf ⋙ forget AddCommGrpCat.{0}).map (homOfLE hUX).op t) =
          (FPresheaf ⋙ forget AddCommGrpCat.{0}).map (homOfLE hMV).op
          ((FPresheaf ⋙ forget AddCommGrpCat.{0}).map (homOfLE hVX).op t) := by
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
        have heq : homOfLE hMU ≫ homOfLE hUX = homOfLE hMV ≫ homOfLE hVX := Subsingleton.elim _ _
        rw [heq]
      rw [h1, hMap_id_Z M V hMZ hV, hMap_id_Z M V hMZ hV] at hcomp
      exact (cast_inj _).mp hcomp.symm
  refine ⟨t, fun Y f hf => ?_, fun t' ht' => ?_⟩
  · rcases hcover Y (leOfHom f) with rfl | hYU | hYV | ⟨A, hAZ, hYZ, hAY, hAU⟩
    · exact Subsingleton.elim (α := PUnit) _ _
    · have h := hx (homOfLE hYU) (𝟙 Y) hSU hf (Subsingleton.elim _ _)
      rw [← htU, ← Functor.map_comp_apply, ← op_comp] at h
      have heq : homOfLE hYU ≫ homOfLE hUX = f := Subsingleton.elim _ _
      rw [heq] at h
      simpa using h
    · have h := hx (homOfLE hYV) (𝟙 Y) hSV hf (Subsingleton.elim _ _)
      rw [← htV, ← Functor.map_comp_apply, ← op_comp] at h
      have heq : homOfLE hYV ≫ homOfLE hVX = f := Subsingleton.elim _ _
      rw [heq] at h
      simpa using h
    · have h := hx (homOfLE hAU) (homOfLE hAY) hSU hf (Subsingleton.elim _ _)
      rw [← htU, ← Functor.map_comp_apply, ← op_comp] at h
      have heq : homOfLE hAU ≫ homOfLE hUX = homOfLE hAY ≫ f := Subsingleton.elim _ _
      rw [heq, op_comp, Functor.map_comp_apply, hMap_id_Z A Y hAZ hYZ, hMap_id_Z A Y hAZ hYZ] at h
      exact (cast_inj _).mp h
  · have h := ht' (homOfLE hUX) hSU
    rw [← htU, hMap_id_Z U X hU hX, hMap_id_Z U X hU hX] at h
    exact (cast_inj _).mp h

lemma isSheaf_FPresheaf : Presheaf.IsSheaf J2 FPresheaf := by
  rw [Presheaf.isSheaf_iff_isSheaf_forget J2 FPresheaf (forget AddCommGrpCat.{0}),
    isSheaf_iff_isSheaf_of_type]
  intro X S hS
  cases X <;> simp only [J2, memJ2] at hS
  · intro x _
    refine ⟨PUnit.unit, fun Y f _ => ?_, fun _ _ => Subsingleton.elim (α := PUnit) _ _⟩
    have hY : Y = .bot := by
      have := leOfHom f; cases Y <;> first | rfl | exact absurd this (by decide)
    subst hY
    exact Subsingleton.elim (α := PUnit) _ _
  · exact isSheafFor_id hS
  · exact isSheafFor_id hS
  · intro x hx
    let t : ℤ × ℤ := (x (homOfLE (by decide : C.p0 ≤ C.W)) hS.1,
                      x (homOfLE (by decide : C.p1 ≤ C.W)) hS.2)
    refine ⟨t, fun Y f hf => ?_, fun t' ht' => ?_⟩
    · have hY : Y ≤ C.W := leOfHom f
      cases Y
      · exact Subsingleton.elim (α := PUnit) _ _
      · have hf' : f = homOfLE (by decide : C.p0 ≤ C.W) := Subsingleton.elim _ _
        subst hf'
        rfl
      · have hf' : f = homOfLE (by decide : C.p1 ≤ C.W) := Subsingleton.elim _ _
        subst hf'
        rfl
      · have h0 := hx (homOfLE (by decide : C.p0 ≤ C.W)) (𝟙 C.p0) hf hS.1 (Subsingleton.elim _ _)
        have h1 := hx (homOfLE (by decide : C.p1 ≤ C.W)) (𝟙 C.p1) hf hS.2 (Subsingleton.elim _ _)
        have hf' : f = 𝟙 C.W := Subsingleton.elim _ _
        subst hf'
        change t = x (𝟙 C.W) hf
        apply Prod.ext
        · exact h0.symm
        · exact h1.symm
      all_goals exact absurd hY (by decide)
    · have h0 := ht' (homOfLE (by decide : C.p0 ≤ C.W)) hS.1
      have h1 := ht' (homOfLE (by decide : C.p1 ≤ C.W)) hS.2
      apply Prod.ext
      · exact h0
      · exact h1
  · exact isSheafFor_id hS
  · exact isSheafFor_id hS
  · exact isSheafFor_Z_amalg rfl rfl rfl (by decide : C.a0 ≤ C.S1) (by decide : C.a1 ≤ C.S1)
      hS.1 hS.2
      (fun Y hY => by
        cases Y <;> first | (exfalso; exact absurd hY (by decide)) | left; rfl |
          (right; left; decide) | (right; right; left; decide) |
          (right; right; right; exact ⟨C.a0, rfl, rfl, by decide, by decide⟩))
      ⟨C.W, Or.inl rfl, by decide, by decide⟩
  · exact isSheafFor_id hS
  · exact isSheafFor_Z_amalg rfl rfl rfl (by decide : C.c0 ≤ C.b0) (by decide : C.a1 ≤ C.b0)
      hS.1 hS.2
      (fun Y hY => by
        cases Y <;> first | (exfalso; exact absurd hY (by decide)) | left; rfl |
          (right; left; decide) | (right; right; left; decide) |
          (right; right; right; exact ⟨C.a0, rfl, rfl, by decide, by decide⟩))
      ⟨C.W, Or.inl rfl, by decide, by decide⟩
  · exact isSheafFor_id hS
  · exact isSheafFor_Z_amalg rfl rfl rfl (by decide : C.c0 ≤ C.top) (by decide : C.b1 ≤ C.top)
      hS.1 hS.2
      (fun Y hY => by
        cases Y <;> first | (exfalso; exact absurd hY (by decide)) | left; rfl |
          (right; left; decide) | (right; right; left; decide) |
          (right; right; right; exact ⟨C.c0, rfl, rfl, by decide, by decide⟩))
      ⟨C.a0, Or.inr rfl, by decide, by decide⟩

def FSheaf : Sheaf J2 AddCommGrpCat.{0} := ⟨FPresheaf, isSheaf_FPresheaf⟩

-- General cohomology helpers on (C, J)

section CohomologyHelpers

variable (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{0}]

noncomputable abbrev freeSheaf (U : C) : Sheaf J AddCommGrpCat.{0} :=
  (yoneda ⋙ (Functor.whiskeringRight Cᵒᵖ (Type 0) AddCommGrpCat.{0}).obj AddCommGrpCat.free ⋙
    presheafToSheaf J AddCommGrpCat.{0}).obj U

noncomputable def freeSheafHomEquiv (U : C) (G : Sheaf J AddCommGrpCat.{0}) :
    (freeSheaf J U ⟶ G) ≃ G.obj.obj (op U) :=
  ((sheafificationAdjunction J AddCommGrpCat.{0}).homEquiv _ G).trans
    (((AddCommGrpCat.adj.whiskerRight Cᵒᵖ).homEquiv _ _).trans
      yonedaEquiv)

lemma freeSheafHomEquiv_comp {U : C} {G H : Sheaf J AddCommGrpCat.{0}}
    (f : freeSheaf J U ⟶ G) (e : G ⟶ H) :
    freeSheafHomEquiv J U H (f ≫ e) = e.hom.app (op U) (freeSheafHomEquiv J U G f) := by
  dsimp [freeSheafHomEquiv]
  rw [Adjunction.homEquiv_naturality_right]
  rw [Adjunction.homEquiv_naturality_right]
  rfl

lemma freeSheafHomEquiv_precomp {U V : C} (u : U ⟶ V) (G : Sheaf J AddCommGrpCat.{0})
    (f : freeSheaf J V ⟶ G) :
    freeSheafHomEquiv J U G ((yoneda ⋙ (Functor.whiskeringRight Cᵒᵖ (Type 0) AddCommGrpCat.{0}).obj
      AddCommGrpCat.free ⋙ presheafToSheaf J AddCommGrpCat.{0}).map u ≫ f) =
      G.obj.map u.op (freeSheafHomEquiv J V G f) := by
  dsimp [freeSheafHomEquiv]
  rw [Adjunction.homEquiv_naturality_left]
  change yonedaEquiv (((Adjunction.whiskerRight Cᵒᵖ AddCommGrpCat.adj).homEquiv (yoneda.obj U) G.obj)
    (((Functor.whiskeringRight Cᵒᵖ (Type 0) AddCommGrpCat.{0}).obj AddCommGrpCat.free).map
      (yoneda.map u) ≫ _)) = _
  rw [Adjunction.homEquiv_naturality_left]
  exact (yonedaEquiv_naturality _ u).symm

lemma projective_freeSheaf_of_only_top (U : C) (hU : ∀ S ∈ J U, S (𝟙 U)) :
    Projective (freeSheaf J U) := by
  refine ⟨fun {G H} f e _ => ?_⟩
  have hsurj : Sheaf.IsLocallySurjective e := (Sheaf.isLocallySurjective_iff_epi' (φ := e)).2 inferInstance
  have himg : Presheaf.imageSieve e.hom (freeSheafHomEquiv J U H f) ∈ J U :=
    hsurj.imageSieve_mem (freeSheafHomEquiv J U H f)
  obtain ⟨x, hx⟩ := hU _ himg
  refine ⟨(freeSheafHomEquiv J U G).symm x, (freeSheafHomEquiv J U H).injective ?_⟩
  rw [freeSheafHomEquiv_comp, Equiv.apply_symm_apply]
  simpa using hx

lemma subsingleton_H'_of_only_top (U : C) (hU : ∀ S ∈ J U, S (𝟙 U))
    (G : Sheaf J AddCommGrpCat.{0}) (k : ℕ) (hk : 0 < k) :
    letI := HasExt.standard (Sheaf J AddCommGrpCat.{0})
    Subsingleton (G.H' k U) := by
  let _ := HasExt.standard (Sheaf J AddCommGrpCat.{0})
  have : Projective (freeSheaf J U) := projective_freeSheaf_of_only_top J U hU
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  exact Ext.subsingleton_of_projective (freeSheaf J U) G m

lemma subsingleton_H'_of_bot_mem (U : C) (hbot : (⊥ : Sieve U) ∈ J U)
    (G : Sheaf J AddCommGrpCat.{0}) (k : ℕ) :
    letI := HasExt.standard (Sheaf J AddCommGrpCat.{0})
    Subsingleton (G.H' k U) := by
  let _ := HasExt.standard (Sheaf J AddCommGrpCat.{0})
  have hsub : Subsingleton (freeSheaf J U ⟶ freeSheaf J U) := by
    have hG : Subsingleton ((freeSheaf J U).obj.obj (op U)) := by
      refine ⟨fun a b => ?_⟩
      have hsh := (Presheaf.isSheaf_iff_isSheaf_forget J _ (forget AddCommGrpCat.{0})).1
        (freeSheaf J U).property
      exact (hsh.isSheafFor _ hbot).isSeparatedFor
        (fun _ _ hf => False.elim hf) a b (fun _ _ hf => False.elim hf) (fun _ _ hf => False.elim hf)
    exact (freeSheafHomEquiv J U (freeSheaf J U)).subsingleton
  have hid : (𝟙 (freeSheaf J U) : freeSheaf J U ⟶ freeSheaf J U) = 0 := Subsingleton.elim _ _
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have h1 : (Ext.mk₀ (𝟙 (freeSheaf J U))).comp (x : Ext (freeSheaf J U) G k) (zero_add k) = x :=
    Ext.mk₀_id_comp (x : Ext (freeSheaf J U) G k)
  rw [hid, Ext.mk₀_zero] at h1
  exact h1.symm.trans (Ext.zero_comp (freeSheaf J U) 0 (x : Ext (freeSheaf J U) G k) k (zero_add k))

lemma subsingleton_H'_of_mayerVietoris
    (S : J.MayerVietorisSquare) (G : Sheaf J AddCommGrpCat.{0})
    (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
    (h1 : letI := HasExt.standard (Sheaf J AddCommGrpCat.{0}); Subsingleton (G.H' n₀ S.X₁))
    (h2 : letI := HasExt.standard (Sheaf J AddCommGrpCat.{0}); Subsingleton (G.H' n₁ S.X₂))
    (h3 : letI := HasExt.standard (Sheaf J AddCommGrpCat.{0}); Subsingleton (G.H' n₁ S.X₃)) :
    letI := HasExt.standard (Sheaf J AddCommGrpCat.{0})
    Subsingleton (G.H' n₁ S.X₄) := by
  let _ := HasExt.standard (Sheaf J AddCommGrpCat.{0})
  have : Subsingleton (G.H' n₀ S.X₁) := h1
  have : Subsingleton (G.H' n₁ S.X₂) := h2
  have : Subsingleton (G.H' n₁ S.X₃) := h3
  have : Subsingleton (↑(G.H' n₁ S.X₂ ⊞ G.H' n₁ S.X₃ : AddCommGrpCat)) :=
    (AddCommGrpCat.biprodIsoProd _ _).addCommGroupIsoToAddEquiv.toEquiv.subsingleton
  have hex := (S.sequence_exact G n₀ n₁ h).exact 2 (by omega)
  rw [ShortComplex.ab_exact_iff] at hex
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have hgx : S.toBiprod G n₁ x = 0 := Subsingleton.elim _ _
  obtain ⟨y, hy⟩ := hex x hgx
  have hy0 : y = 0 := @Subsingleton.elim _ h1 y 0
  rw [hy0, map_zero] at hy
  exact hy.symm

end CohomologyHelpers

-- Mayer-Vietoris squares in J2 and proof of VanishesAbove J2 FSheaf 1

noncomputable def mvW_J2 : J2.MayerVietorisSquare :=
  GrothendieckTopology.MayerVietorisSquare.mk_of_isPullback
    (mkSquare (by decide : C.bot ≤ C.p0) (by decide : C.bot ≤ C.p1)
      (by decide : C.p0 ≤ C.W) (by decide : C.p1 ≤ C.W))
    (mkSquare_isPullback _ _ _ _ (by decide))
    (by
      change memJ2 C.W _
      exact ⟨Sieve.ofArrows_mk _ _ WalkingPair.left, Sieve.ofArrows_mk _ _ WalkingPair.right⟩)

noncomputable def mvS1_J2 : J2.MayerVietorisSquare :=
  GrothendieckTopology.MayerVietorisSquare.mk_of_isPullback
    (mkSquare (by decide : C.W ≤ C.a0) (by decide : C.W ≤ C.a1)
      (by decide : C.a0 ≤ C.S1) (by decide : C.a1 ≤ C.S1))
    (mkSquare_isPullback _ _ _ _ (by decide))
    (by
      change memJ2 C.S1 _
      exact ⟨Sieve.ofArrows_mk _ _ WalkingPair.left, Sieve.ofArrows_mk _ _ WalkingPair.right⟩)

noncomputable def mvb0_J2 : J2.MayerVietorisSquare :=
  GrothendieckTopology.MayerVietorisSquare.mk_of_isPullback
    (mkSquare (by decide : C.W ≤ C.c0) (by decide : C.W ≤ C.a1)
      (by decide : C.c0 ≤ C.b0) (by decide : C.a1 ≤ C.b0))
    (mkSquare_isPullback _ _ _ _ (by decide))
    (by
      change memJ2 C.b0 _
      exact ⟨Sieve.ofArrows_mk _ _ WalkingPair.left, Sieve.ofArrows_mk _ _ WalkingPair.right⟩)

noncomputable def mvtop_J2 : J2.MayerVietorisSquare :=
  GrothendieckTopology.MayerVietorisSquare.mk_of_isPullback
    (mkSquare (by decide : C.a0 ≤ C.c0) (by decide : C.a0 ≤ C.b1)
      (by decide : C.c0 ≤ C.top) (by decide : C.b1 ≤ C.top))
    (mkSquare_isPullback _ _ _ _ (by decide))
    (by
      change memJ2 C.top _
      exact ⟨Sieve.ofArrows_mk _ _ WalkingPair.left, Sieve.ofArrows_mk _ _ WalkingPair.right⟩)

lemma vanishesAbove_J2 : VanishesAbove J2 FSheaf 1 := by
  let _ := HasExt.standard (Sheaf J2 AddCommGrpCat.{0})
  have hbot : ∀ k, Subsingleton (FSheaf.H' k C.bot) :=
    fun k => subsingleton_H'_of_bot_mem J2 C.bot trivial FSheaf k
  have hp0 : ∀ k, 0 < k → Subsingleton (FSheaf.H' k C.p0) :=
    fun k hk => subsingleton_H'_of_only_top J2 C.p0 (fun _ h => h) FSheaf k hk
  have hp1 : ∀ k, 0 < k → Subsingleton (FSheaf.H' k C.p1) :=
    fun k hk => subsingleton_H'_of_only_top J2 C.p1 (fun _ h => h) FSheaf k hk
  have hW : ∀ k, 0 < k → Subsingleton (FSheaf.H' k C.W) := fun k hk => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
    exact subsingleton_H'_of_mayerVietoris J2 mvW_J2 FSheaf m (m + 1) rfl
      (hbot m) (hp0 (m + 1) (Nat.succ_pos m)) (hp1 (m + 1) (Nat.succ_pos m))
  have ha0 : ∀ k, 0 < k → Subsingleton (FSheaf.H' k C.a0) :=
    fun k hk => subsingleton_H'_of_only_top J2 C.a0 (fun _ h => h) FSheaf k hk
  have ha1 : ∀ k, 0 < k → Subsingleton (FSheaf.H' k C.a1) :=
    fun k hk => subsingleton_H'_of_only_top J2 C.a1 (fun _ h => h) FSheaf k hk
  have hc0 : ∀ k, 0 < k → Subsingleton (FSheaf.H' k C.c0) :=
    fun k hk => subsingleton_H'_of_only_top J2 C.c0 (fun _ h => h) FSheaf k hk
  have hb1 : ∀ k, 0 < k → Subsingleton (FSheaf.H' k C.b1) :=
    fun k hk => subsingleton_H'_of_only_top J2 C.b1 (fun _ h => h) FSheaf k hk
  intro U k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hm : 0 < m := by omega
  cases U
  · exact hbot (m + 1)
  · exact hp0 (m + 1) (by omega)
  · exact hp1 (m + 1) (by omega)
  · exact hW (m + 1) (by omega)
  · exact ha0 (m + 1) (by omega)
  · exact ha1 (m + 1) (by omega)
  · exact subsingleton_H'_of_mayerVietoris J2 mvS1_J2 FSheaf m (m + 1) rfl
      (hW m hm) (ha0 (m + 1) (by omega)) (ha1 (m + 1) (by omega))
  · exact hc0 (m + 1) (by omega)
  · exact subsingleton_H'_of_mayerVietoris J2 mvb0_J2 FSheaf m (m + 1) rfl
      (hW m hm) (hc0 (m + 1) (by omega)) (ha1 (m + 1) (by omega))
  · exact hb1 (m + 1) (by omega)
  · exact subsingleton_H'_of_mayerVietoris J2 mvtop_J2 FSheaf m (m + 1) rfl
      (ha0 m hm) (hc0 (m + 1) (by omega)) (hb1 (m + 1) (by omega))

-- Nonvanishing of H^2_{J1}(top, toCoarserSheaf hleJ FSheaf)

noncomputable def mvS1_J1 : J1.MayerVietorisSquare :=
  GrothendieckTopology.MayerVietorisSquare.mk_of_isPullback
    (mkSquare (by decide : C.W ≤ C.a0) (by decide : C.W ≤ C.a1)
      (by decide : C.a0 ≤ C.S1) (by decide : C.a1 ≤ C.S1))
    (mkSquare_isPullback _ _ _ _ (by decide))
    (by
      change memJ1 C.S1 _
      exact ⟨Sieve.ofArrows_mk _ _ WalkingPair.left, Sieve.ofArrows_mk _ _ WalkingPair.right⟩)

noncomputable def mvtop_J1 : J1.MayerVietorisSquare :=
  GrothendieckTopology.MayerVietorisSquare.mk_of_isPullback
    (mkSquare (by decide : C.S1 ≤ C.b0) (by decide : C.S1 ≤ C.b1)
      (by decide : C.b0 ≤ C.top) (by decide : C.b1 ≤ C.top))
    (mkSquare_isPullback _ _ _ _ (by decide))
    (by
      change memJ1 C.top _
      exact ⟨Sieve.ofArrows_mk _ _ WalkingPair.left, Sieve.ofArrows_mk _ _ WalkingPair.right⟩)

noncomputable def H0Equiv (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{0}]
    (G : Sheaf J AddCommGrpCat.{0}) (U : C) :
    letI := HasExt.standard (Sheaf J AddCommGrpCat.{0})
    G.H' 0 U ≃ G.obj.obj (op U) :=
  letI := HasExt.standard (Sheaf J AddCommGrpCat.{0})
  Ext.homEquiv₀.trans (freeSheafHomEquiv J U G)

lemma H0Equiv_map (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{0}]
    (G : Sheaf J AddCommGrpCat.{0}) {U V : C} (u : U ⟶ V)
    (x : letI := HasExt.standard (Sheaf J AddCommGrpCat.{0}); G.H' 0 V) :
    letI := HasExt.standard (Sheaf J AddCommGrpCat.{0})
    H0Equiv J G U ((G.cohomologyPresheaf 0).map u.op x) =
      G.obj.map u.op (H0Equiv J G V x) := by
  let _ := HasExt.standard (Sheaf J AddCommGrpCat.{0})
  change freeSheafHomEquiv J U G (Ext.homEquiv₀ ((G.cohomologyPresheaf 0).map u.op x)) =
    G.obj.map u.op (freeSheafHomEquiv J V G (Ext.homEquiv₀ x))
  rw [← freeSheafHomEquiv_precomp J u G (Ext.homEquiv₀ x)]
  congr 1
  apply (Ext.mk₀_bijective _ G).injective
  have hL : Ext.mk₀ (Ext.homEquiv₀ ((G.cohomologyPresheaf 0).map u.op x)) =
      (G.cohomologyPresheaf 0).map u.op x := Ext.mk₀_homEquiv₀_apply _
  have hR : Ext.mk₀ ((yoneda ⋙ (Functor.whiskeringRight Cᵒᵖ (Type 0) AddCommGrpCat.{0}).obj
        AddCommGrpCat.free ⋙ presheafToSheaf J AddCommGrpCat.{0}).map u ≫ Ext.homEquiv₀ x) =
      (Ext.mk₀ ((yoneda ⋙ (Functor.whiskeringRight Cᵒᵖ (Type 0) AddCommGrpCat.{0}).obj
        AddCommGrpCat.free ⋙ presheafToSheaf J AddCommGrpCat.{0}).map u)).comp x (zero_add 0) := by
    have hx : Ext.mk₀ (Ext.homEquiv₀ x) = x := Ext.mk₀_homEquiv₀_apply x
    rw [← Ext.mk₀_comp_mk₀, hx]
  rw [hL, hR]
  rfl

lemma H0Equiv_sub (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{0}]
    (G : Sheaf J AddCommGrpCat.{0}) (U : C)
    (x y : letI := HasExt.standard (Sheaf J AddCommGrpCat.{0}); G.H' 0 U) :
    letI := HasExt.standard (Sheaf J AddCommGrpCat.{0})
    H0Equiv J G U (x - y) = H0Equiv J G U x - H0Equiv J G U y := by
  let _ := HasExt.standard (Sheaf J AddCommGrpCat.{0})
  change freeSheafHomEquiv J U G (Ext.homEquiv₀ (x - y)) =
    freeSheafHomEquiv J U G (Ext.homEquiv₀ x) - freeSheafHomEquiv J U G (Ext.homEquiv₀ y)
  have h1 : Ext.homEquiv₀ (x - y) = Ext.homEquiv₀ x - Ext.homEquiv₀ y :=
    map_sub Ext.addEquiv₀ x y
  rw [h1]
  have h2 : ∀ (f g : freeSheaf J U ⟶ G),
      freeSheafHomEquiv J U G (f - g) = freeSheafHomEquiv J U G f - freeSheafHomEquiv J U G g := by
    intro f g
    simp only [freeSheafHomEquiv, Equiv.trans_apply, Adjunction.homEquiv_unit]
    have hmap : (sheafificationAdjunction J AddCommGrpCat.{0}).unit.app
        (((Functor.whiskeringRight Cᵒᵖ (Type 0) AddCommGrpCat.{0}).obj AddCommGrpCat.free).obj
          (yoneda.obj U)) ≫ (sheafToPresheaf J AddCommGrpCat.{0}).map (f - g) =
        ((sheafificationAdjunction J AddCommGrpCat.{0}).unit.app
          (((Functor.whiskeringRight Cᵒᵖ (Type 0) AddCommGrpCat.{0}).obj AddCommGrpCat.free).obj
            (yoneda.obj U)) ≫ (sheafToPresheaf J AddCommGrpCat.{0}).map f) -
        ((sheafificationAdjunction J AddCommGrpCat.{0}).unit.app
          (((Functor.whiskeringRight Cᵒᵖ (Type 0) AddCommGrpCat.{0}).obj AddCommGrpCat.free).obj
            (yoneda.obj U)) ≫ (sheafToPresheaf J AddCommGrpCat.{0}).map g) := by
      rw [Functor.map_sub, Preadditive.comp_sub]
    rw [hmap]
    simp [yonedaEquiv]
    rfl
  exact h2 _ _

lemma FPresheaf_map_W_a0 (u : C.W ⟶ C.a0) (z : ℤ) :
    FPresheaf.map u.op z = ((z, z) : ℤ × ℤ) := rfl

lemma FPresheaf_map_W_a1 (u : C.W ⟶ C.a1) (z : ℤ) :
    FPresheaf.map u.op z = ((z, z) : ℤ × ℤ) := rfl

lemma not_vanishesAbove_J1 : ¬ VanishesAbove J1 (toCoarserSheaf hleJ FSheaf) 1 := by
  let _ := HasExt.standard (Sheaf J1 AddCommGrpCat.{0})
  intro hvan
  set F1 : Sheaf J1 AddCommGrpCat.{0} := toCoarserSheaf hleJ FSheaf
  have hH2 : Subsingleton (F1.H' 2 C.top) := hvan C.top 2 (by omega)
  let w : F1.H' 0 C.W := (H0Equiv J1 F1 C.W).symm ((1 : ℤ), (0 : ℤ))
  let z1 : F1.H' 1 C.S1 := mvS1_J1.δ F1 0 1 rfl w
  have hz1_ne : z1 ≠ 0 := by
    intro hz1
    have hex := (mvS1_J1.sequence_exact F1 0 1 rfl).exact 1 (by omega)
    rw [ShortComplex.ab_exact_iff] at hex
    obtain ⟨u, hu⟩ := hex w hz1
    obtain ⟨⟨x, y⟩, rfl⟩ :=
      (AddCommGrpCat.biprodIsoProd _ _).addCommGroupIsoToAddEquiv.symm.surjective u
    change mvS1_J1.fromBiprod F1 0 ((AddCommGrpCat.biprodIsoProd _ _).inv ⟨x, y⟩) = w at hu
    rw [mvS1_J1.fromBiprod_biprodIsoProd_inv_apply] at hu
    have hEq : H0Equiv J1 F1 mvS1_J1.X₁ ((F1.cohomologyPresheaf 0).map mvS1_J1.f₁₂.op x) -
        H0Equiv J1 F1 mvS1_J1.X₁ ((F1.cohomologyPresheaf 0).map mvS1_J1.f₁₃.op y) =
        H0Equiv J1 F1 mvS1_J1.X₁ w := by
      rw [← H0Equiv_sub J1 F1 mvS1_J1.X₁, hu]
    rw [H0Equiv_map J1 F1 mvS1_J1.f₁₂ x, H0Equiv_map J1 F1 mvS1_J1.f₁₃ y] at hEq
    have hw : H0Equiv J1 F1 mvS1_J1.X₁ w = ((1 : ℤ), (0 : ℤ)) := Equiv.apply_symm_apply _ _
    rw [hw] at hEq
    let a : ℤ := H0Equiv J1 F1 mvS1_J1.X₂ x
    let b : ℤ := H0Equiv J1 F1 mvS1_J1.X₃ y
    have ha : F1.obj.map mvS1_J1.f₁₂.op (H0Equiv J1 F1 mvS1_J1.X₂ x) = ((a, a) : ℤ × ℤ) :=
      FPresheaf_map_W_a0 mvS1_J1.f₁₂ a
    have hb : F1.obj.map mvS1_J1.f₁₃.op (H0Equiv J1 F1 mvS1_J1.X₃ y) = ((b, b) : ℤ × ℤ) :=
      FPresheaf_map_W_a1 mvS1_J1.f₁₃ b
    rw [ha, hb] at hEq
    have hfst : a - b = 1 := congrArg Prod.fst hEq
    have hsnd : a - b = 0 := congrArg Prod.snd hEq
    omega
  have hz2_eq : mvtop_J1.δ F1 1 2 rfl z1 = 0 := @Subsingleton.elim _ hH2 _ _
  have hb0 : Subsingleton (F1.H' 1 C.b0) :=
    subsingleton_H'_of_only_top J1 C.b0 (fun _ h => h) F1 1 (by omega)
  have hb1 : Subsingleton (F1.H' 1 C.b1) :=
    subsingleton_H'_of_only_top J1 C.b1 (fun _ h => h) F1 1 (by omega)
  have hBiprod : Subsingleton (↑(F1.H' 1 C.b0 ⊞ F1.H' 1 C.b1 : AddCommGrpCat)) :=
    (AddCommGrpCat.biprodIsoProd _ _).addCommGroupIsoToAddEquiv.toEquiv.subsingleton
  have hex2 := (mvtop_J1.sequence_exact F1 1 2 rfl).exact 1 (by omega)
  rw [ShortComplex.ab_exact_iff] at hex2
  obtain ⟨u, hu⟩ := hex2 z1 hz2_eq
  have hu0 : u = 0 := @Subsingleton.elim _ hBiprod u 0
  rw [hu0, map_zero] at hu
  exact hz1_ne hu.symm

end OMA.P_mo_71893

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_71893.main) := by
  intro hmain
  exact OMA.P_mo_71893.not_vanishesAbove_J1
    (hmain OMA.P_mo_71893.C OMA.P_mo_71893.J1 OMA.P_mo_71893.J2 OMA.P_mo_71893.hleJ
      OMA.P_mo_71893.FSheaf 1 OMA.P_mo_71893.vanishesAbove_J2)
