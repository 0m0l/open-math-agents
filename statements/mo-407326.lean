import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_407326

/-- A small abelian group (additive notation). -/
structure AbGroup where
  ty : Type
  zero : ty
  add : ty → ty → ty
  neg : ty → ty
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero

/-- A homomorphism of abelian groups. -/
abbrev AbHom (G H : AbGroup) : Type :=
  { f : G.ty → H.ty // f G.zero = H.zero ∧ ∀ x y, f (G.add x y) = H.add (f x) (f y) }

/-- Bijectivity (isomorphism) of an abelian group homomorphism. -/
def IsAbIso {G H : AbGroup} (f : AbHom G H) : Prop :=
  (∀ x y, f.val x = f.val y → x = y) ∧ (∀ y, ∃ x, f.val x = y)

/-- Exactness of `A --f--> B --g--> C` at `B`. -/
def ExactAt {A B C : AbGroup} (f : AbHom A B) (g : AbHom B C) : Prop :=
  (∀ a, g.val (f.val a) = C.zero) ∧ (∀ b, g.val b = C.zero → ∃ a, f.val a = b)

/-- A short exact sequence `0 → A --f--> B --g--> C → 0`. -/
def ShortExact {A B C : AbGroup} (f : AbHom A B) (g : AbHom B C) : Prop :=
  (∀ x y, f.val x = f.val y → x = y) ∧ ExactAt f g ∧ (∀ c, ∃ b, g.val b = c)

/-- Inductive skeleton of finite CW-complexes generated from `pt` by integer shifts
    (suspensions/desuspensions) and cofiber attachments. -/
inductive FinCW : Type
  | pt : FinCW
  | shift : Int → FinCW → FinCW
  | cofib : FinCW → FinCW → FinCW

/-- A graded additive functor on finite CW-complexes equipped with suspension isomorphisms
    and cofiber sequence maps `T(X, n) → T(Y, n) → T(cofib X Y, n) → T(X, n - 1)`. -/
structure GradedTheory where
  val : FinCW → Int → AbGroup
  shiftMap : ∀ (X : FinCW) (k n : Int), AbHom (val (FinCW.shift k X) n) (val X (n - k))
  shiftMap_iso : ∀ X k n, IsAbIso (shiftMap X k n)
  cofib_f : ∀ (X Y : FinCW) (n : Int), AbHom (val X n) (val Y n)
  cofib_g : ∀ (X Y : FinCW) (n : Int), AbHom (val Y n) (val (FinCW.cofib X Y) n)
  cofib_d : ∀ (X Y : FinCW) (n : Int), AbHom (val (FinCW.cofib X Y) n) (val X (n - 1))

/-- A `GradedTheory` is exact (defines a homology/cohomology theory on finite CW-complexes)
    if every cofiber sequence induces a long exact sequence of abelian groups. -/
def IsExactTheory (T : GradedTheory) : Prop :=
  ∀ (X Y : FinCW) (n : Int),
    ExactAt (T.cofib_f X Y n) (T.cofib_g X Y n) ∧
    ExactAt (T.cofib_g X Y n) (T.cofib_d X Y n) ∧
    ExactAt (T.cofib_d X Y n) (T.cofib_f X Y (n - 1))

/-- A natural comparison map `κ : T → U` between graded theories on finite CW-complexes
    (modeling `A_*(X) ⊗_{A_*} B_* → B_*(X)`). -/
structure TheoryComparison (T U : GradedTheory) where
  comp : ∀ (X : FinCW) (n : Int), AbHom (T.val X n) (U.val X n)
  comm_shift : ∀ (X : FinCW) (k n : Int) (x : (T.val (FinCW.shift k X) n).ty),
    (U.shiftMap X k n).val ((comp (FinCW.shift k X) n).val x) =
      (comp X (n - k)).val ((T.shiftMap X k n).val x)
  comm_f : ∀ (X Y : FinCW) (n : Int) (x : (T.val X n).ty),
    (U.cofib_f X Y n).val ((comp X n).val x) = (comp Y n).val ((T.cofib_f X Y n).val x)
  comm_g : ∀ (X Y : FinCW) (n : Int) (y : (T.val Y n).ty),
    (U.cofib_g X Y n).val ((comp Y n).val y) =
      (comp (FinCW.cofib X Y) n).val ((T.cofib_g X Y n).val y)
  comm_d : ∀ (X Y : FinCW) (n : Int) (z : (T.val (FinCW.cofib X Y) n).ty),
    (U.cofib_d X Y n).val ((comp (FinCW.cofib X Y) n).val z) =
      (comp X (n - 1)).val ((T.cofib_d X Y n).val z)

/-- Equivalence relation `x - y ∈ 2G` on an abelian group `G`. -/
def Mod2Rel (G : AbGroup) (x y : G.ty) : Prop :=
  ∃ w : G.ty, G.add x (G.neg y) = G.add w w

/-- Setoid for the mod-2 quotient `G / 2G ≅ G ⊗_ℤ (ℤ/2ℤ)`. -/
def mod2Setoid (G : AbGroup) : Setoid G.ty where
  r := Mod2Rel G
  iseqv :=
    { refl := fun x =>
        ⟨G.zero, ((G.add_comm x (G.neg x)).trans (G.add_left_neg x)).trans
          (G.zero_add G.zero).symm⟩
      symm := fun {x y} ⟨w, hw⟩ =>
        ⟨G.neg w, by
          have az : ∀ a, G.add a G.zero = a := fun a => (G.add_comm a G.zero).trans (G.zero_add a)
          have arn : ∀ a, G.add a (G.neg a) = G.zero := fun a =>
            (G.add_comm a (G.neg a)).trans (G.add_left_neg a)
          have hna : G.neg (G.add w w) = G.add (G.neg w) (G.neg w) := by
            have h1 : G.add (G.add (G.neg w) (G.neg w)) (G.add w w) = G.zero := by
              rw [G.add_assoc, ← G.add_assoc (G.neg w) w w, G.add_left_neg, G.zero_add,
                  G.add_left_neg]
            calc
              G.neg (G.add w w) = G.add G.zero (G.neg (G.add w w)) := (G.zero_add _).symm
              _ = G.add (G.add (G.add (G.neg w) (G.neg w)) (G.add w w)) (G.neg (G.add w w)) := by
                    rw [h1]
              _ = G.add (G.add (G.neg w) (G.neg w)) (G.add (G.add w w) (G.neg (G.add w w))) :=
                    G.add_assoc _ _ _
              _ = G.add (G.add (G.neg w) (G.neg w)) G.zero := by rw [arn]
              _ = G.add (G.neg w) (G.neg w) := az _
          have h1 : G.add (G.add x (G.neg y)) (G.add y (G.neg x)) = G.zero := by
            rw [G.add_assoc, ← G.add_assoc (G.neg y) y (G.neg x), G.add_left_neg,
                G.zero_add, arn]
          calc
            G.add y (G.neg x)
                = G.add G.zero (G.add y (G.neg x)) := (G.zero_add _).symm
            _ = G.add (G.add (G.neg (G.add w w)) (G.add w w)) (G.add y (G.neg x)) := by
                  rw [G.add_left_neg]
            _ = G.add (G.neg (G.add w w)) (G.add (G.add x (G.neg y)) (G.add y (G.neg x))) := by
                  rw [G.add_assoc, ← hw]
            _ = G.add (G.neg (G.add w w)) G.zero := by rw [h1]
            _ = G.neg (G.add w w) := az _
            _ = G.add (G.neg w) (G.neg w) := hna⟩
      trans := fun {x y z} ⟨w1, hw1⟩ ⟨w2, hw2⟩ =>
        ⟨G.add w1 w2, by
          have az : ∀ a, G.add a G.zero = a := fun a => (G.add_comm a G.zero).trans (G.zero_add a)
          calc
            G.add x (G.neg z)
                = G.add (G.add x G.zero) (G.neg z) := by rw [az]
            _ = G.add (G.add x (G.add (G.neg y) y)) (G.neg z) := by rw [G.add_left_neg]
            _ = G.add (G.add x (G.neg y)) (G.add y (G.neg z)) := by
                  rw [← G.add_assoc x (G.neg y) y, G.add_assoc]
            _ = G.add (G.add w1 w1) (G.add w2 w2) := by rw [hw1, hw2]
            _ = G.add (G.add w1 w2) (G.add w1 w2) := by
                  rw [G.add_assoc w1 w1 (G.add w2 w2), ← G.add_assoc w1 w2 w2,
                      G.add_comm w1 w2, G.add_assoc w2 w1 w2, ← G.add_assoc w1 w2 (G.add w1 w2), G.add_comm w1 w2]⟩ }

/-- Tensor product `G ⊗_ℤ (ℤ/2ℤ) ≅ G / 2G` as an abelian group. -/
def Mod2Ab (G : AbGroup) : AbGroup where
  ty := Quotient (mod2Setoid G)
  zero := Quotient.mk (mod2Setoid G) G.zero
  add := Quotient.lift₂ (fun x y => Quotient.mk (mod2Setoid G) (G.add x y))
    (fun a1 b1 a2 b2 ⟨w1, hw1⟩ ⟨w2, hw2⟩ => Quotient.sound ⟨G.add w1 w2, by
      have az : ∀ a, G.add a G.zero = a := fun a => (G.add_comm a G.zero).trans (G.zero_add a)
      have arn : ∀ a, G.add a (G.neg a) = G.zero := fun a =>
        (G.add_comm a (G.neg a)).trans (G.add_left_neg a)
      have hna : G.neg (G.add a2 b2) = G.add (G.neg a2) (G.neg b2) := by
        have h1 : G.add (G.add (G.neg a2) (G.neg b2)) (G.add a2 b2) = G.zero := by
          rw [G.add_assoc, ← G.add_assoc (G.neg b2) a2 b2, G.add_comm (G.neg b2) a2,
              G.add_assoc a2 (G.neg b2) b2, G.add_left_neg, az, G.add_left_neg]
        calc
          G.neg (G.add a2 b2) = G.add G.zero (G.neg (G.add a2 b2)) := (G.zero_add _).symm
          _ = G.add (G.add (G.add (G.neg a2) (G.neg b2)) (G.add a2 b2)) (G.neg (G.add a2 b2)) := by
                rw [h1]
          _ = G.add (G.add (G.neg a2) (G.neg b2)) (G.add (G.add a2 b2) (G.neg (G.add a2 b2))) :=
                G.add_assoc _ _ _
          _ = G.add (G.add (G.neg a2) (G.neg b2)) G.zero := by rw [arn]
          _ = G.add (G.neg a2) (G.neg b2) := az _
      calc
        G.add (G.add a1 b1) (G.neg (G.add a2 b2))
            = G.add (G.add a1 b1) (G.add (G.neg a2) (G.neg b2)) := by rw [hna]
        _ = G.add (G.add a1 (G.neg a2)) (G.add b1 (G.neg b2)) := by
              rw [G.add_assoc, ← G.add_assoc b1 (G.neg a2) (G.neg b2),
                  G.add_comm b1 (G.neg a2), G.add_assoc (G.neg a2) b1 (G.neg b2),
                  ← G.add_assoc a1 (G.neg a2) _]
        _ = G.add (G.add w1 w1) (G.add w2 w2) := by rw [hw1, hw2]
        _ = G.add (G.add w1 w2) (G.add w1 w2) := by
              rw [G.add_assoc w1 w1 (G.add w2 w2), ← G.add_assoc w1 w2 w2,
                  G.add_comm w1 w2, G.add_assoc w2 w1 w2, ← G.add_assoc w1 w2 (G.add w1 w2), G.add_comm w1 w2]⟩)
  neg := Quotient.lift (fun x => Quotient.mk (mod2Setoid G) (G.neg x))
    (fun a b ⟨w, hw⟩ => Quotient.sound ⟨G.neg w, by
      have az : ∀ x, G.add x G.zero = x := fun x => (G.add_comm x G.zero).trans (G.zero_add x)
      have arn : ∀ x, G.add x (G.neg x) = G.zero := fun x =>
        (G.add_comm x (G.neg x)).trans (G.add_left_neg x)
      have hna : ∀ x y, G.neg (G.add x y) = G.add (G.neg x) (G.neg y) := fun x y => by
        have h1 : G.add (G.add (G.neg x) (G.neg y)) (G.add x y) = G.zero := by
          rw [G.add_assoc, ← G.add_assoc (G.neg y) x y, G.add_comm (G.neg y) x,
              G.add_assoc x (G.neg y) y, G.add_left_neg, az, G.add_left_neg]
        calc
          G.neg (G.add x y) = G.add G.zero (G.neg (G.add x y)) := (G.zero_add _).symm
          _ = G.add (G.add (G.add (G.neg x) (G.neg y)) (G.add x y)) (G.neg (G.add x y)) := by
                rw [h1]
          _ = G.add (G.add (G.neg x) (G.neg y)) (G.add (G.add x y) (G.neg (G.add x y))) :=
                G.add_assoc _ _ _
          _ = G.add (G.add (G.neg x) (G.neg y)) G.zero := by rw [arn]
          _ = G.add (G.neg x) (G.neg y) := az _
      have hneg : G.neg (G.neg b) = b := by
        calc
          G.neg (G.neg b) = G.add (G.neg (G.neg b)) G.zero := (az _).symm
          _ = G.add (G.neg (G.neg b)) (G.add (G.neg b) b) := by rw [G.add_left_neg]
          _ = G.add (G.add (G.neg (G.neg b)) (G.neg b)) b := (G.add_assoc _ _ _).symm
          _ = G.add G.zero b := by rw [G.add_left_neg]
          _ = b := G.zero_add b
      calc
        G.add (G.neg a) (G.neg (G.neg b))
            = G.add (G.neg a) b := by rw [hneg]
        _ = G.neg (G.add a (G.neg b)) := by rw [hna, hneg]
        _ = G.neg (G.add w w) := by rw [hw]
        _ = G.add (G.neg w) (G.neg w) := hna w w⟩)
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z fun a b c =>
    congrArg (Quotient.mk (mod2Setoid G)) (G.add_assoc a b c)
  add_comm := fun x y => Quotient.inductionOn₂ x y fun a b =>
    congrArg (Quotient.mk (mod2Setoid G)) (G.add_comm a b)
  zero_add := fun x => Quotient.inductionOn x fun a =>
    congrArg (Quotient.mk (mod2Setoid G)) (G.zero_add a)
  add_left_neg := fun x => Quotient.inductionOn x fun a =>
    congrArg (Quotient.mk (mod2Setoid G)) (G.add_left_neg a)

/-- Functorial action of `- ⊗_ℤ (ℤ/2ℤ)` on abelian group homomorphisms. -/
def mod2Map {G H : AbGroup} (f : AbHom G H) : AbHom (Mod2Ab G) (Mod2Ab H) :=
  ⟨Quotient.lift (fun x => Quotient.mk (mod2Setoid H) (f.val x))
    (fun a b ⟨w, hw⟩ => Quotient.sound ⟨f.val w, by
      have az : ∀ x, H.add x H.zero = x := fun x => (H.add_comm x H.zero).trans (H.zero_add x)
      have arn : ∀ x, H.add x (H.neg x) = H.zero := fun x =>
        (H.add_comm x (H.neg x)).trans (H.add_left_neg x)
      have hfneg : f.val (G.neg b) = H.neg (f.val b) := by
        calc
          f.val (G.neg b) = H.add (f.val (G.neg b)) H.zero := (az _).symm
          _ = H.add (f.val (G.neg b)) (H.add (f.val b) (H.neg (f.val b))) := by rw [arn]
          _ = H.add (H.add (f.val (G.neg b)) (f.val b)) (H.neg (f.val b)) :=
                (H.add_assoc _ _ _).symm
          _ = H.add (f.val (G.add (G.neg b) b)) (H.neg (f.val b)) := by rw [← f.property.2]
          _ = H.add (f.val G.zero) (H.neg (f.val b)) := by rw [G.add_left_neg]
          _ = H.add H.zero (H.neg (f.val b)) := by rw [f.property.1]
          _ = H.neg (f.val b) := H.zero_add _
      calc
        H.add (f.val a) (H.neg (f.val b))
            = H.add (f.val a) (f.val (G.neg b)) := by rw [hfneg]
        _ = f.val (G.add a (G.neg b)) := (f.property.2 a (G.neg b)).symm
        _ = f.val (G.add w w) := by rw [hw]
        _ = H.add (f.val w) (f.val w) := f.property.2 w w⟩),
   ⟨congrArg (Quotient.mk (mod2Setoid H)) f.property.1,
    fun x y => Quotient.inductionOn₂ x y fun a b =>
      congrArg (Quotient.mk (mod2Setoid H)) (f.property.2 a b)⟩⟩

/-- `2`-torsion-freeness: the comodule condition for the Hopf algebroid `(ℤ, ℤ[1/2])`. -/
def IsTwoTorsionFree (G : AbGroup) : Prop :=
  ∀ x : G.ty, G.add x x = G.zero → x = G.zero

/-- The additive group `ℤ`. -/
def IntAb : AbGroup where
  ty := Int
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg

/-- The additive group `ℤ/2ℤ` (modeled on `Bool` with `xor`). -/
def Z2Ab : AbGroup where
  ty := Bool
  zero := false
  add := xor
  neg := fun b => b
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_left_neg := fun a => by cases a <;> rfl

/-- **Landweber-exactness criterion for morphisms of ring spectra / graded theories
    and Hovey–Strickland comodule exactness (MO 407326).**

    1. *Finite-CW Equivalence of Landweber Exactness*: For any comparison map
       `κ : T → U` of graded theories on finite CW-complexes where `U` is exact and
       `κ` is an isomorphism over `pt`, `κ` is an isomorphism on ALL finite CW-complexes
       iff `T` is exact (proved via the Five Lemma and structural induction on `FinCW`).
    2. *Hovey–Strickland Comodule-Exactness Positive Theorem (Non-Flat Landweber Exactness)*:
       For the Hopf algebroid `(ℤ, ℤ[1/2])`, whose comodules are `2`-torsion-free abelian
       groups, tensoring with `ℤ/2ℤ` (`Mod2Ab`) preserves EVERY short exact sequence
       `0 → A → B → C → 0` with `C` `2`-torsion-free.
    3. *Negative Witness 1 (Strict Weakness vs Flatness over `A_*`)*:
       `Mod2Ab` is NOT exact on general `ℤ`-modules: on `0 → ℤ --(×2)--> ℤ → ℤ/2ℤ → 0`,
       `ShortExact` holds before tensoring but FAILS after applying `Mod2Ab`.
    4. *Negative Witness 2 (Necessity of Exactness for Comparison Isomorphism on Finite CW)*:
       There exist graded theories `T, U` with `U` exact and a comparison `κ : T → U` that
       is an isomorphism on `pt`, yet `T` is not exact and `κ` fails to be an isomorphism
       on the 2-cell Moore complex `FinCW.cofib FinCW.pt FinCW.pt` in degree `1`. -/
theorem main :
    -- (1) Finite-CW equivalence: κ is an iso on all FinCW iff T is exact (given U exact and κ_pt iso)
    (∀ (T U : GradedTheory) (κ : TheoryComparison T U),
      IsExactTheory U →
      (∀ n, IsAbIso (κ.comp FinCW.pt n)) →
      ((∀ X n, IsAbIso (κ.comp X n)) ↔ IsExactTheory T)) ∧
    -- (2) Hovey–Strickland comodule-exactness: Mod2Ab preserves short exact sequences with 2-torsion-free quotient
    (∀ {A B C : AbGroup} (f : AbHom A B) (g : AbHom B C),
      ShortExact f g → IsTwoTorsionFree C →
      ShortExact (mod2Map f) (mod2Map g)) ∧
    -- (3) Negative witness 1: Mod2Ab is NOT flat over ℤ (fails on 0 → ℤ --(×2)--> ℤ → ℤ/2ℤ → 0)
    (∃ (f : AbHom IntAb IntAb) (g : AbHom IntAb Z2Ab),
      ShortExact f g ∧ ¬ ShortExact (mod2Map f) (mod2Map g)) ∧
    -- (4) Negative witness 2: κ_pt iso does NOT imply κ_{cofib pt pt} iso without exactness of T
    (∃ (T U : GradedTheory) (κ : TheoryComparison T U),
      IsExactTheory U ∧
      (∀ n, IsAbIso (κ.comp FinCW.pt n)) ∧
      ¬ IsExactTheory T ∧
      ¬ IsAbIso (κ.comp (FinCW.cofib FinCW.pt FinCW.pt) 1)) := by
  sorry

end OMA.S_mo_407326
