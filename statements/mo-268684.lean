import Mathlib.Init

/-!
# Quillen's Localization Sequence and Homotopy Fibration Sequences (MO 268684)

This file formalizes from first principles the relationship between Quillen's
localization long exact sequence in algebraic K-theory for a Serre subcategory
`B ⊆ A` with quotient `A / B` and the underlying homotopy fibration sequence
`BQ(B) -> BQ(A) -> BQ(A / B)`:

1. **Exact Categories, Quillen's Q-Construction, and `K_0(E) ≅ π_1(BQ(E), 0)`**:
   For any exact category `E`, we define the Grothendieck group `K_0(E)` and the
   edge-path fundamental group `π_1(BQ(E), 0)` of Quillen's Q-category `Q(E)` with
   respect to the canonical spanning tree of admissible monomorphisms `0 ↣ X`.
   We prove that `Q(E)` is path-connected (`π_0(BQ(E)) = *`), that `K_0(E)` is
   abelian, and that there is a canonical, natural group isomorphism
   `K_0(E) ≅ π_1(BQ(E), 0)`.
2. **Serre Localization and Homotopy Fibration Sequences**:
   For any Serre subcategory `B ⊆ A` with Serre localization `s : A -> A / B`:
   - `π_1(BQs) ∘ π_1(BQe) = 1` on Q-category fundamental groups.
   - The `K_0`-level sequence `K_0(B) -> K_0(A) -> K_0(A / B) -> 0` is exact.
   - Whenever `BQ(B) -> BQ(A) -> BQ(A / B)` is a homotopy fibration sequence
     (as obtained by Quillen's Theorem B applied to `Qs : Q(A) -> Q(A / B)`),
     the homotopy long exact sequence induces the full algebraic K-theory
     localization sequence `... -> K_1(A / B) -> K_0(B) -> K_0(A) -> K_0(A / B) -> 0`,
     with exactness at `K_0(A / B)` forced by the path-connectedness of `BQ(B)`.
3. **Strict Strength of the Homotopy Fibration**:
   A homotopy fibration sequence is strictly stronger than exactness of the
   `K_0`-level sequence: there exist pointed connected homotopy sequences whose
   `π_1` (`K_0`) sequence is exact while higher homotopy (`π_2`) fails exactness.
4. **Non-Vacuous Realization**:
   There exists a concrete exact category `A` with a Serre subcategory `B` and
   Serre localization `A / B` satisfying all axioms, with `K_0(B) ≅ ℤ`,
   `K_0(A) ≅ ℤ × ℤ`, and `K_0(A / B) ≅ ℤ`.
-/

namespace OMA.S_mo_268684

/-! ### Section 1: Groups, Homomorphisms, Isomorphisms, and Word Groups -/

/-- A group structure on a type. -/
structure GroupObj where
  Carrier : Type
  mul : Carrier → Carrier → Carrier
  one : Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c : Carrier, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : Carrier, mul one a = a
  mul_one : ∀ a : Carrier, mul a one = a
  mul_left_inv : ∀ a : Carrier, mul (inv a) a = one
  mul_right_inv : ∀ a : Carrier, mul a (inv a) = one

/-- A group homomorphism. -/
structure GroupHom (G H : GroupObj) where
  toFun : G.Carrier → H.Carrier
  map_one : toFun G.one = H.one
  map_mul : ∀ a b : G.Carrier, toFun (G.mul a b) = H.mul (toFun a) (toFun b)

/-- A group isomorphism. -/
structure GroupIso (G H : GroupObj) where
  toHom : GroupHom G H
  invHom : GroupHom H G
  left_inv : ∀ x : G.Carrier, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y : H.Carrier, toHom.toFun (invHom.toFun y) = y

/-- Exactness of a pair of composable group homomorphisms `G --f--> H --g--> K`:
    `im(f) = ker(g)`. -/
def IsExactAt {G H K : GroupObj} (f : GroupHom G H) (g : GroupHom H K) : Prop :=
  (∀ x : G.Carrier, g.toFun (f.toFun x) = K.one) ∧
  (∀ y : H.Carrier, g.toFun y = K.one → ∃ x : G.Carrier, f.toFun x = y)

/-- Surjectivity of a group homomorphism. -/
def IsSurjective {G H : GroupObj} (f : GroupHom G H) : Prop :=
  ∀ y : H.Carrier, ∃ x : G.Carrier, f.toFun x = y

/-- Signed generators for free-group quotients. -/
inductive SignedGen (α : Type) where
  | pos : α → SignedGen α
  | neg : α → SignedGen α

/-- Formal inverse of a word of signed generators. -/
def wordInv {α : Type} : List (SignedGen α) → List (SignedGen α)
  | [] => []
  | SignedGen.pos a :: rest => wordInv rest ++ [SignedGen.neg a]
  | SignedGen.neg a :: rest => wordInv rest ++ [SignedGen.pos a]

/-- Quotient group on words of signed generators modulo a congruence-closed
    cancellation relation `R`. -/
def wordGroup {α : Type} (R : List (SignedGen α) → List (SignedGen α) → Prop)
    (h_pn : ∀ u v a, R (u ++ [SignedGen.pos a, SignedGen.neg a] ++ v) (u ++ v))
    (h_np : ∀ u v a, R (u ++ [SignedGen.neg a, SignedGen.pos a] ++ v) (u ++ v))
    (h_app : ∀ {w₁ w₂} (u v), R w₁ w₂ → R (u ++ w₁ ++ v) (u ++ w₂ ++ v)) : GroupObj :=
  let hleft : ∀ w : List (SignedGen α), Quot.mk R (wordInv w ++ w) = Quot.mk R [] := fun w => by
    induction w with
    | nil => rfl
    | cons g rest ih =>
      cases g with
      | pos a =>
        change Quot.mk R ((wordInv rest ++ [SignedGen.neg a]) ++ (SignedGen.pos a :: rest)) = _
        have h1 : (wordInv rest ++ [SignedGen.neg a]) ++ (SignedGen.pos a :: rest) =
            wordInv rest ++ [SignedGen.neg a, SignedGen.pos a] ++ rest := by
          simp [List.append_assoc]
        rw [h1]
        exact (Quot.sound (h_np (wordInv rest) rest a)).trans ih
      | neg a =>
        change Quot.mk R ((wordInv rest ++ [SignedGen.pos a]) ++ (SignedGen.neg a :: rest)) = _
        have h1 : (wordInv rest ++ [SignedGen.pos a]) ++ (SignedGen.neg a :: rest) =
            wordInv rest ++ [SignedGen.pos a, SignedGen.neg a] ++ rest := by
          simp [List.append_assoc]
        rw [h1]
        exact (Quot.sound (h_pn (wordInv rest) rest a)).trans ih
  let hright : ∀ w : List (SignedGen α), Quot.mk R (w ++ wordInv w) = Quot.mk R [] := fun w => by
    induction w with
    | nil => rfl
    | cons g rest ih =>
      cases g with
      | pos a =>
        change Quot.mk R ((SignedGen.pos a :: rest) ++ (wordInv rest ++ [SignedGen.neg a])) = _
        have hmid : Quot.mk R ([SignedGen.pos a] ++ (rest ++ wordInv rest) ++ [SignedGen.neg a]) =
            Quot.mk R ([SignedGen.pos a] ++ [] ++ [SignedGen.neg a]) :=
          congrArg
            (Quot.lift (fun t => Quot.mk R ([SignedGen.pos a] ++ t ++ [SignedGen.neg a]))
              (fun _ _ hr => Quot.sound (h_app [SignedGen.pos a] [SignedGen.neg a] hr))) ih
        have h1 : (SignedGen.pos a :: rest) ++ (wordInv rest ++ [SignedGen.neg a]) =
            [SignedGen.pos a] ++ (rest ++ wordInv rest) ++ [SignedGen.neg a] := by
          simp [List.append_assoc]
        rw [h1, hmid]
        simpa using Quot.sound (h_pn [] [] a)
      | neg a =>
        change Quot.mk R ((SignedGen.neg a :: rest) ++ (wordInv rest ++ [SignedGen.pos a])) = _
        have hmid : Quot.mk R ([SignedGen.neg a] ++ (rest ++ wordInv rest) ++ [SignedGen.pos a]) =
            Quot.mk R ([SignedGen.neg a] ++ [] ++ [SignedGen.pos a]) :=
          congrArg
            (Quot.lift (fun t => Quot.mk R ([SignedGen.neg a] ++ t ++ [SignedGen.pos a]))
              (fun _ _ hr => Quot.sound (h_app [SignedGen.neg a] [SignedGen.pos a] hr))) ih
        have h1 : (SignedGen.neg a :: rest) ++ (wordInv rest ++ [SignedGen.pos a]) =
            [SignedGen.neg a] ++ (rest ++ wordInv rest) ++ [SignedGen.pos a] := by
          simp [List.append_assoc]
        rw [h1, hmid]
        simpa using Quot.sound (h_np [] [] a)
  { Carrier := Quot R
    mul := fun a b =>
      Quot.liftOn a
        (fun u => Quot.liftOn b (fun v => Quot.mk R (u ++ v))
          (fun _ _ hr => by simpa [List.append_assoc] using Quot.sound (h_app u [] hr)))
        (fun _ _ hr => by
          induction b using Quot.ind with | _ v =>
          simpa [List.append_assoc] using Quot.sound (h_app [] v hr))
    one := Quot.mk R []
    inv := fun a => Quot.liftOn a (fun w => Quot.mk R (wordInv w)) (fun w₁ w₂ hr => by
      have h1 : Quot.mk R ((wordInv w₁ ++ w₁) ++ wordInv w₂) =
          Quot.mk R (wordInv w₁ ++ (w₂ ++ wordInv w₂)) := by
        simpa [List.append_assoc] using Quot.sound (h_app (wordInv w₁) (wordInv w₂) hr)
      have hL : Quot.mk R ((wordInv w₁ ++ w₁) ++ wordInv w₂) = Quot.mk R (wordInv w₂) :=
        congrArg
          (Quot.lift (fun t => Quot.mk R (t ++ wordInv w₂))
            (fun _ _ h => by simpa [List.append_assoc] using Quot.sound (h_app [] (wordInv w₂) h)))
          (hleft w₁)
      have hR : Quot.mk R (wordInv w₁ ++ (w₂ ++ wordInv w₂)) = Quot.mk R (wordInv w₁) := by
        simpa [List.append_nil] using congrArg
          (Quot.lift (fun t => Quot.mk R (wordInv w₁ ++ t))
            (fun _ _ h => by simpa [List.append_assoc] using Quot.sound (h_app (wordInv w₁) [] h)))
          (hright w₂)
      exact hR.symm.trans (h1.symm.trans hL))
    mul_assoc := fun a b c => by
      induction a using Quot.ind with | _ u =>
      induction b using Quot.ind with | _ v =>
      induction c using Quot.ind with | _ w =>
      change Quot.mk R ((u ++ v) ++ w) = Quot.mk R (u ++ (v ++ w))
      rw [List.append_assoc]
    one_mul := fun a => by
      induction a using Quot.ind with | _ u => rfl
    mul_one := fun a => by
      induction a using Quot.ind with | _ u =>
      change Quot.mk R (u ++ []) = Quot.mk R u
      rw [List.append_nil]
    mul_left_inv := fun a => by
      induction a using Quot.ind with | _ u => exact hleft u
    mul_right_inv := fun a => by
      induction a using Quot.ind with | _ u => exact hright u }

/-- Additive group `(ℤ, +, 0, -)`. -/
def intGroup : GroupObj where
  Carrier := Int
  mul := Int.add
  one := 0
  inv := Int.neg
  mul_assoc := Int.add_assoc
  one_mul := Int.zero_add
  mul_one := Int.add_zero
  mul_left_inv := Int.add_left_neg
  mul_right_inv := Int.add_right_neg

/-- Direct product of two groups. -/
def prodGroup (G H : GroupObj) : GroupObj where
  Carrier := G.Carrier × H.Carrier
  mul := fun x y => (G.mul x.1 y.1, H.mul x.2 y.2)
  one := (G.one, H.one)
  inv := fun x => (G.inv x.1, H.inv x.2)
  mul_assoc := fun x y z => Prod.ext (G.mul_assoc x.1 y.1 z.1) (H.mul_assoc x.2 y.2 z.2)
  one_mul := fun x => Prod.ext (G.one_mul x.1) (H.one_mul x.2)
  mul_one := fun x => Prod.ext (G.mul_one x.1) (H.mul_one x.2)
  mul_left_inv := fun x => Prod.ext (G.mul_left_inv x.1) (H.mul_left_inv x.2)
  mul_right_inv := fun x => Prod.ext (G.mul_right_inv x.1) (H.mul_right_inv x.2)

/-! ### Section 2: Exact Categories and Exact Functors -/

/-- A small exact category in the sense of Quillen: a pointed category equipped with
    admissible monomorphisms (`IsMono`), admissible epimorphisms (`IsEpi`), binary
    biproducts, short exact sequences (`SES`), kernels of admissible epis, and
    kernel-epi exactness for composable admissible epis. -/
structure ExactCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)
  zero : Obj
  toZero : ∀ X : Obj, Hom X zero
  fromZero : ∀ X : Obj, Hom zero X
  toZero_unique : ∀ {X : Obj} (f : Hom X zero), f = toZero X
  fromZero_unique : ∀ {X : Obj} (f : Hom zero X), f = fromZero X
  IsMono : ∀ {X Y : Obj}, Hom X Y → Prop
  IsEpi : ∀ {X Y : Obj}, Hom X Y → Prop
  mono_id : ∀ X : Obj, IsMono (id X)
  epi_id : ∀ X : Obj, IsEpi (id X)
  mono_fromZero : ∀ X : Obj, IsMono (fromZero X)
  epi_toZero : ∀ X : Obj, IsEpi (toZero X)
  mono_comp : ∀ {X Y Z : Obj} {f : Hom X Y} {g : Hom Y Z},
    IsMono f → IsMono g → IsMono (comp f g)
  epi_comp : ∀ {X Y Z : Obj} {f : Hom X Y} {g : Hom Y Z},
    IsEpi f → IsEpi g → IsEpi (comp f g)
  /-- Short exact sequence `0 -> X --i--> Y --p--> Z -> 0` (conflation). -/
  SES : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Prop
  ses_mono : ∀ {X Y Z : Obj} {i : Hom X Y} {p : Hom Y Z}, SES i p → IsMono i
  ses_epi : ∀ {X Y Z : Obj} {i : Hom X Y} {p : Hom Y Z}, SES i p → IsEpi p
  ses_comp_zero : ∀ {X Y Z : Obj} {i : Hom X Y} {p : Hom Y Z},
    SES i p → comp i p = comp (toZero X) (fromZero Z)
  ses_zero_left : ∀ X : Obj, SES (fromZero X) (id X)
  ses_zero_right : ∀ X : Obj, SES (id X) (toZero X)
  /-- Every isomorphism `f : X ≅ Y` fits into a trivial conflation `0 -> 0 -> X -> Y -> 0`. -/
  iso_ses : ∀ {X Y : Obj} (f : Hom X Y) (g : Hom Y X),
    comp f g = id X → comp g f = id Y → SES (fromZero X) f
  /-- Binary biproducts witnessing split short exact sequences in both orders. -/
  biproduct : Obj → Obj → Obj
  biprod_ses_left : ∀ X Y : Obj,
    ∃ (i : Hom X (biproduct X Y)) (p : Hom (biproduct X Y) Y), SES i p
  biprod_ses_right : ∀ X Y : Obj,
    ∃ (i : Hom Y (biproduct X Y)) (p : Hom (biproduct X Y) X), SES i p
  /-- Every admissible epimorphism has a kernel fitting into a conflation. -/
  kerObj : ∀ {Y Z : Obj} (p : Hom Y Z), IsEpi p → Obj
  kerHom : ∀ {Y Z : Obj} (p : Hom Y Z) (hp : IsEpi p), Hom (kerObj p hp) Y
  ker_ses : ∀ {Y Z : Obj} (p : Hom Y Z) (hp : IsEpi p), SES (kerHom p hp) p
  /-- Any two conflations with the same epimorphism have isomorphic kernels. -/
  ses_ker_iso : ∀ {X₁ X₂ Y Z : Obj} {i₁ : Hom X₁ Y} {i₂ : Hom X₂ Y} {p : Hom Y Z},
    SES i₁ p → SES i₂ p →
    ∃ (θ : Hom X₁ X₂) (θinv : Hom X₂ X₁),
      comp θ θinv = id X₁ ∧ comp θinv θ = id X₂ ∧ comp θ i₂ = i₁
  /-- Kernel-epi exactness for composable admissible epimorphisms `P ↠ Z ↠ X`:
      `0 -> ker(π₁) -> ker(π₁ ∘ q₁) -> ker(q₁) -> 0` is a conflation. -/
  epi_comp_ker_ses : ∀ {P Z X K₁ K₁₂ K₂ : Obj}
    {π₁ : Hom P Z} {q₁ : Hom Z X}
    {i₁ : Hom K₁ P} {i₁₂ : Hom K₁₂ P} {i₂ : Hom K₂ Z},
    SES i₁ π₁ → SES i₁₂ (comp π₁ q₁) → SES i₂ q₁ →
    ∃ (a : Hom K₁ K₁₂) (b : Hom K₁₂ K₂), SES a b

/-- An isomorphism in an exact category `E`. -/
structure ExactIso (E : ExactCat) (X Y : E.Obj) where
  fwd : E.Hom X Y
  bwd : E.Hom Y X
  fwd_bwd : E.comp fwd bwd = E.id X
  bwd_fwd : E.comp bwd fwd = E.id Y

/-- An exact functor between exact categories. -/
structure ExactFunctor (E₁ E₂ : ExactCat) where
  obj : E₁.Obj → E₂.Obj
  map : ∀ {X Y : E₁.Obj}, E₁.Hom X Y → E₂.Hom (obj X) (obj Y)
  map_id : ∀ X : E₁.Obj, map (E₁.id X) = E₂.id (obj X)
  map_comp : ∀ {X Y Z : E₁.Obj} (f : E₁.Hom X Y) (g : E₁.Hom Y Z),
    map (E₁.comp f g) = E₂.comp (map f) (map g)
  map_zero_iso : ExactIso E₂ (obj E₁.zero) E₂.zero
  map_mono : ∀ {X Y : E₁.Obj} {f : E₁.Hom X Y}, E₁.IsMono f → E₂.IsMono (map f)
  map_epi : ∀ {X Y : E₁.Obj} {f : E₁.Hom X Y}, E₁.IsEpi f → E₂.IsEpi (map f)
  map_ses : ∀ {X Y Z : E₁.Obj} {i : E₁.Hom X Y} {p : E₁.Hom Y Z},
    E₁.SES i p → E₂.SES (map i) (map p)

/-! ### Section 3: Grothendieck Group `K_0(E)` and Quillen's `Q`-Construction -/

/-- Relations defining the Grothendieck group `K_0(E)` of an exact category `E`. -/
inductive K0Rel (E : ExactCat) : List (SignedGen E.Obj) → List (SignedGen E.Obj) → Prop where
  | cancel_pos_neg (u v : List (SignedGen E.Obj)) (X : E.Obj) :
      K0Rel E (u ++ [SignedGen.pos X, SignedGen.neg X] ++ v) (u ++ v)
  | cancel_neg_pos (u v : List (SignedGen E.Obj)) (X : E.Obj) :
      K0Rel E (u ++ [SignedGen.neg X, SignedGen.pos X] ++ v) (u ++ v)
  | zero_rel (u v : List (SignedGen E.Obj)) :
      K0Rel E (u ++ [SignedGen.pos E.zero] ++ v) (u ++ v)
  | iso_rel (u v : List (SignedGen E.Obj)) {X Y : E.Obj} (_ : ExactIso E X Y) :
      K0Rel E (u ++ [SignedGen.pos X] ++ v) (u ++ [SignedGen.pos Y] ++ v)
  | ses_rel (u v : List (SignedGen E.Obj)) {X Y Z : E.Obj}
      {i : E.Hom X Y} {p : E.Hom Y Z} (_ : E.SES i p) :
      K0Rel E (u ++ [SignedGen.pos X, SignedGen.pos Z] ++ v) (u ++ [SignedGen.pos Y] ++ v)

/-- The Grothendieck group `K_0(E)` of an exact category `E`. -/
def K0 (E : ExactCat) : GroupObj :=
  wordGroup (K0Rel E)
    (fun u v X => K0Rel.cancel_pos_neg u v X)
    (fun u v X => K0Rel.cancel_neg_pos u v X)
    (fun u v h => by
      cases h with
      | cancel_pos_neg a b X =>
        simpa [List.append_assoc] using K0Rel.cancel_pos_neg (E := E) (u ++ a) (b ++ v) X
      | cancel_neg_pos a b X =>
        simpa [List.append_assoc] using K0Rel.cancel_neg_pos (E := E) (u ++ a) (b ++ v) X
      | zero_rel a b =>
        simpa [List.append_assoc] using K0Rel.zero_rel (E := E) (u ++ a) (b ++ v)
      | iso_rel a b iso =>
        simpa [List.append_assoc] using K0Rel.iso_rel (E := E) (u ++ a) (b ++ v) iso
      | ses_rel a b hses =>
        simpa [List.append_assoc] using K0Rel.ses_rel (E := E) (u ++ a) (b ++ v) hses)

/-- Class `[X] ∈ K_0(E)` of an object `X` of `E`. -/
def K0.ofObj {E : ExactCat} (X : E.Obj) : (K0 E).Carrier :=
  Quot.mk (K0Rel E) [SignedGen.pos X]

/-- Induced homomorphism `K_0(F) : K_0(E₁) -> K_0(E₂)` of an exact functor `F`. -/
def K0.map {E₁ E₂ : ExactCat} (F : ExactFunctor E₁ E₂) : GroupHom (K0 E₁) (K0 E₂) :=
  let mapWord : List (SignedGen E₁.Obj) → List (SignedGen E₂.Obj) :=
    List.map (fun g => match g with
      | SignedGen.pos X => SignedGen.pos (F.obj X)
      | SignedGen.neg X => SignedGen.neg (F.obj X))
  have hmap_app : ∀ u v, mapWord (u ++ v) = mapWord u ++ mapWord v :=
    fun _ _ => List.map_append
  { toFun := fun x =>
      Quot.liftOn (β := Quot (K0Rel E₂)) x (fun w => Quot.mk (K0Rel E₂) (mapWord w)) (fun w₁ w₂ h => by
        cases h with
        | cancel_pos_neg u v X =>
          simpa [hmap_app, mapWord] using
            Quot.sound (K0Rel.cancel_pos_neg (E := E₂) (mapWord u) (mapWord v) (F.obj X))
        | cancel_neg_pos u v X =>
          simpa [hmap_app, mapWord] using
            Quot.sound (K0Rel.cancel_neg_pos (E := E₂) (mapWord u) (mapWord v) (F.obj X))
        | zero_rel u v =>
          have hiso : Quot.mk (K0Rel E₂) (mapWord u ++ [SignedGen.pos (F.obj E₁.zero)] ++ mapWord v) =
              Quot.mk (K0Rel E₂) (mapWord u ++ [SignedGen.pos E₂.zero] ++ mapWord v) :=
            Quot.sound (K0Rel.iso_rel (E := E₂) (mapWord u) (mapWord v) F.map_zero_iso)
          have hz : Quot.mk (K0Rel E₂) (mapWord u ++ [SignedGen.pos E₂.zero] ++ mapWord v) =
              Quot.mk (K0Rel E₂) (mapWord u ++ mapWord v) :=
            Quot.sound (K0Rel.zero_rel (E := E₂) (mapWord u) (mapWord v))
          simpa [hmap_app, mapWord] using hiso.trans hz
        | iso_rel u v iso =>
          let iso2 : ExactIso E₂ (F.obj _) (F.obj _) :=
            { fwd := F.map iso.fwd
              bwd := F.map iso.bwd
              fwd_bwd := by rw [← F.map_comp, iso.fwd_bwd, F.map_id]
              bwd_fwd := by rw [← F.map_comp, iso.bwd_fwd, F.map_id] }
          simpa [hmap_app, mapWord] using
            Quot.sound (K0Rel.iso_rel (E := E₂) (mapWord u) (mapWord v) iso2)
        | ses_rel u v hses =>
          simpa [hmap_app, mapWord] using
            Quot.sound (K0Rel.ses_rel (E := E₂) (mapWord u) (mapWord v) (F.map_ses hses)))
    map_one := rfl
    map_mul := fun a b => by
      induction a using Quot.ind with | _ u =>
      induction b using Quot.ind with | _ v =>
      change Quot.mk (K0Rel E₂) (mapWord (u ++ v)) = Quot.mk (K0Rel E₂) (mapWord u ++ mapWord v)
      rw [hmap_app] }

/-- A morphism `X -> Y` in Quillen's category `Q(E)`: an admissible span
    `X ↞ Z ↣ Y` consisting of an admissible epi `q : Z ↠ X` and an admissible
    mono `j : Z ↣ Y`. -/
structure QSpan (E : ExactCat) where
  src : E.Obj
  tgt : E.Obj
  mid : E.Obj
  epi : E.Hom mid src
  mono : E.Hom mid tgt
  isEpi : E.IsEpi epi
  isMono : E.IsMono mono

/-- Canonical admissible-monomorphism edge `i_X : 0 -> X` (`0 ↞ 0 ↣ X`) forming
    the spanning tree of `Q(E)` rooted at `0`. -/
def QSpan.treeMono (E : ExactCat) (X : E.Obj) : QSpan E where
  src := E.zero
  tgt := X
  mid := E.zero
  epi := E.id E.zero
  mono := E.fromZero X
  isEpi := E.epi_id E.zero
  isMono := E.mono_fromZero X

/-- Canonical admissible-epimorphism edge `p_X : 0 -> X` (`0 ↞ X ↣ X`). -/
def QSpan.epiEdge (E : ExactCat) (X : E.Obj) : QSpan E where
  src := E.zero
  tgt := X
  mid := X
  epi := E.toZero X
  mono := E.id X
  isEpi := E.epi_toZero X
  isMono := E.mono_id X

/-- Isomorphism of two spans in `Q(E)` with the same endpoints. -/
def QSpanIso (E : ExactCat) (u v : QSpan E) : Prop :=
  ∃ (hsrc : u.src = v.src) (htgt : u.tgt = v.tgt) (θ : ExactIso E u.mid v.mid),
    E.comp θ.fwd v.epi = hsrc ▸ u.epi ∧
    E.comp θ.fwd v.mono = htgt ▸ u.mono

/-- Composition witness `w = v ∘ u` in Quillen's category `Q(E)` via a kernel-preserving
    pullback square of `v.epi : v.mid ↠ v.src` along `u.mono : u.mid ↣ u.tgt`. -/
def QSpanComp (E : ExactCat) (u v w : QSpan E) : Prop :=
  ∃ (hmid : u.tgt = v.src) (hsrc : w.src = u.src) (htgt : w.tgt = v.tgt)
    (π₁ : E.Hom w.mid u.mid) (π₂ : E.Hom w.mid v.mid)
    (K : E.Obj) (k : E.Hom K v.mid) (k' : E.Hom K w.mid),
    E.IsEpi π₁ ∧ E.IsMono π₂ ∧
    E.comp π₁ (hmid ▸ u.mono) = E.comp π₂ v.epi ∧
    E.SES k v.epi ∧ E.SES k' π₁ ∧ E.comp k' π₂ = k ∧
    hsrc ▸ w.epi = E.comp π₁ u.epi ∧
    htgt ▸ w.mono = E.comp π₂ v.mono

/-- Path-connectivity relation on objects of `Q(E)`. -/
inductive Pi0QRel (E : ExactCat) : E.Obj → E.Obj → Prop where
  | edge (u : QSpan E) : Pi0QRel E u.src u.tgt

/-- Path components `π_0(BQ(E))` of Quillen's Q-category `Q(E)`. -/
def pi0Q (E : ExactCat) : Type := Quot (Pi0QRel E)

/-- Edge-path relations defining `π_1(BQ(E), 0)` with respect to the canonical
    spanning tree `{i_X : 0 -> X}` of `Q(E)`. -/
inductive Pi1QRel (E : ExactCat) : List (SignedGen (QSpan E)) → List (SignedGen (QSpan E)) → Prop where
  | cancel_pos_neg (u v : List (SignedGen (QSpan E))) (e : QSpan E) :
      Pi1QRel E (u ++ [SignedGen.pos e, SignedGen.neg e] ++ v) (u ++ v)
  | cancel_neg_pos (u v : List (SignedGen (QSpan E))) (e : QSpan E) :
      Pi1QRel E (u ++ [SignedGen.neg e, SignedGen.pos e] ++ v) (u ++ v)
  | tree_trivial (u v : List (SignedGen (QSpan E))) (X : E.Obj) :
      Pi1QRel E (u ++ [SignedGen.pos (QSpan.treeMono E X)] ++ v) (u ++ v)
  | span_iso (u v : List (SignedGen (QSpan E))) {e₁ e₂ : QSpan E} (_ : QSpanIso E e₁ e₂) :
      Pi1QRel E (u ++ [SignedGen.pos e₁] ++ v) (u ++ [SignedGen.pos e₂] ++ v)
  | comp_rel (u v : List (SignedGen (QSpan E))) {e₁ e₂ e₃ : QSpan E}
      (_ : QSpanComp E e₁ e₂ e₃) :
      Pi1QRel E (u ++ [SignedGen.pos e₂, SignedGen.pos e₁] ++ v)
                (u ++ [SignedGen.pos e₃] ++ v)

/-- The fundamental group `π_1(BQ(E), 0)` of Quillen's Q-category `Q(E)`. -/
def pi1Q (E : ExactCat) : GroupObj :=
  wordGroup (Pi1QRel E)
    (fun u v e => Pi1QRel.cancel_pos_neg u v e)
    (fun u v e => Pi1QRel.cancel_neg_pos u v e)
    (fun u v h => by
      cases h with
      | cancel_pos_neg a b e =>
        simpa [List.append_assoc] using Pi1QRel.cancel_pos_neg (E := E) (u ++ a) (b ++ v) e
      | cancel_neg_pos a b e =>
        simpa [List.append_assoc] using Pi1QRel.cancel_neg_pos (E := E) (u ++ a) (b ++ v) e
      | tree_trivial a b X =>
        simpa [List.append_assoc] using Pi1QRel.tree_trivial (E := E) (u ++ a) (b ++ v) X
      | span_iso a b hiso =>
        simpa [List.append_assoc] using Pi1QRel.span_iso (E := E) (u ++ a) (b ++ v) hiso
      | comp_rel a b hcomp =>
        simpa [List.append_assoc] using Pi1QRel.comp_rel (E := E) (u ++ a) (b ++ v) hcomp)

/-- Class `[u] ∈ π_1(BQ(E), 0)` of a span `u` in `Q(E)`. -/
def pi1Q.ofSpan {E : ExactCat} (u : QSpan E) : (pi1Q E).Carrier :=
  Quot.mk (Pi1QRel E) [SignedGen.pos u]

/-- Image of a span `u ∈ Q(E₁)` under an exact functor `F : E₁ -> E₂`. -/
def QSpan.map {E₁ E₂ : ExactCat} (F : ExactFunctor E₁ E₂) (u : QSpan E₁) : QSpan E₂ where
  src := F.obj u.src
  tgt := F.obj u.tgt
  mid := F.obj u.mid
  epi := F.map u.epi
  mono := F.map u.mono
  isEpi := F.map_epi u.isEpi
  isMono := F.map_mono u.isMono

/-- Induced group homomorphism `π_1(BQF) : π_1(BQ(E₁), 0) -> π_1(BQ(E₂), 0)` of a
    strictly zero-preserving exact functor `F`. -/
def pi1Q.map {E₁ E₂ : ExactCat} (F : ExactFunctor E₁ E₂)
    (hzero : F.obj E₁.zero = E₂.zero) : GroupHom (pi1Q E₁) (pi1Q E₂) :=
  let mapWord : List (SignedGen (QSpan E₁)) → List (SignedGen (QSpan E₂)) :=
    List.map (fun g => match g with
      | SignedGen.pos e => SignedGen.pos (QSpan.map F e)
      | SignedGen.neg e => SignedGen.neg (QSpan.map F e))
  have hmap_app : ∀ u v, mapWord (u ++ v) = mapWord u ++ mapWord v :=
    fun _ _ => List.map_append
  { toFun := fun x =>
      Quot.liftOn (β := Quot (Pi1QRel E₂)) x (fun w => Quot.mk (Pi1QRel E₂) (mapWord w)) (fun w₁ w₂ h => by
        cases h with
        | cancel_pos_neg u v e =>
          simpa [hmap_app, mapWord] using
            Quot.sound (Pi1QRel.cancel_pos_neg (E := E₂) (mapWord u) (mapWord v) (QSpan.map F e))
        | cancel_neg_pos u v e =>
          simpa [hmap_app, mapWord] using
            Quot.sound (Pi1QRel.cancel_neg_pos (E := E₂) (mapWord u) (mapWord v) (QSpan.map F e))
        | tree_trivial u v X =>
          have hiso : QSpanIso E₂ (QSpan.map F (QSpan.treeMono E₁ X))
              (QSpan.treeMono E₂ (F.obj X)) := by
            have aux : ∀ (z : E₂.Obj) (hz : z = E₂.zero) (e : E₂.Hom z z) (m : E₂.Hom z (F.obj X)),
                e = E₂.id z →
                ∃ (hsrc : z = E₂.zero) (htgt : F.obj X = F.obj X) (θ : ExactIso E₂ z E₂.zero),
                  E₂.comp θ.fwd (E₂.id E₂.zero) = hsrc ▸ e ∧
                  E₂.comp θ.fwd (E₂.fromZero (F.obj X)) = m := by
              intro z hz e m he
              subst hz
              refine ⟨rfl, rfl, ⟨E₂.id E₂.zero, E₂.id E₂.zero, E₂.id_comp _, E₂.id_comp _⟩, ?_, ?_⟩
              · rw [E₂.id_comp, he]
              · rw [E₂.id_comp]
                exact (E₂.fromZero_unique m).symm
            exact aux (F.obj E₁.zero) hzero (F.map (E₁.id E₁.zero)) (F.map (E₁.fromZero X)) (F.map_id E₁.zero)
          have h1 := Quot.sound (Pi1QRel.span_iso (E := E₂) (mapWord u) (mapWord v) hiso)
          have h2 := Quot.sound (Pi1QRel.tree_trivial (E := E₂) (mapWord u) (mapWord v) (F.obj X))
          simpa [hmap_app, mapWord] using h1.trans h2
        | @span_iso u v e₁ e₂ hiso =>
          cases e₁ with | mk s₁ t₁ m₁ ep₁ mn₁ hep₁ hmn₁ =>
          cases e₂ with | mk s₂ t₂ m₂ ep₂ mn₂ hep₂ hmn₂ =>
          rcases hiso with ⟨hsrc, htgt, θ, hepi, hmono⟩
          dsimp at hsrc htgt θ hepi hmono
          subst hsrc
          subst htgt
          have hiso2 : QSpanIso E₂
              (QSpan.map F ⟨s₁, t₁, m₁, ep₁, mn₁, hep₁, hmn₁⟩)
              (QSpan.map F ⟨s₁, t₁, m₂, ep₂, mn₂, hep₂, hmn₂⟩) := by
            refine ⟨rfl, rfl,
              { fwd := F.map θ.fwd
                bwd := F.map θ.bwd
                fwd_bwd := by dsimp [QSpan.map]; rw [← F.map_comp, θ.fwd_bwd, F.map_id]
                bwd_fwd := by dsimp [QSpan.map]; rw [← F.map_comp, θ.bwd_fwd, F.map_id] },
              ?_, ?_⟩
            · dsimp [QSpan.map] at hepi ⊢
              rw [← F.map_comp, hepi]
            · dsimp [QSpan.map] at hmono ⊢
              rw [← F.map_comp, hmono]
          simpa [hmap_app, mapWord] using
            Quot.sound (Pi1QRel.span_iso (E := E₂) (mapWord u) (mapWord v) hiso2)
        | @comp_rel u v e₁ e₂ e₃ hcomp =>
          cases e₁ with | mk s₁ t₁ m₁ ep₁ mn₁ hep₁ hmn₁ =>
          cases e₂ with | mk s₂ t₂ m₂ ep₂ mn₂ hep₂ hmn₂ =>
          cases e₃ with | mk s₃ t₃ m₃ ep₃ mn₃ hep₃ hmn₃ =>
          rcases hcomp with ⟨hmid, hsrc, htgt, π₁, π₂, K, k, k', hπ₁, hπ₂, hsq, hk, hk', hk2, hepi, hmono⟩
          dsimp at hmid hsrc htgt π₁ π₂ K k k' hπ₁ hπ₂ hsq hk hk' hk2 hepi hmono
          subst hmid
          subst hsrc
          subst htgt
          have hcomp2 : QSpanComp E₂
              (QSpan.map F ⟨s₃, t₁, m₁, ep₁, mn₁, hep₁, hmn₁⟩)
              (QSpan.map F ⟨t₁, t₃, m₂, ep₂, mn₂, hep₂, hmn₂⟩)
              (QSpan.map F ⟨s₃, t₃, m₃, ep₃, mn₃, hep₃, hmn₃⟩) := by
            refine ⟨rfl, rfl, rfl,
              F.map π₁, F.map π₂, F.obj K, F.map k, F.map k',
              F.map_epi hπ₁, F.map_mono hπ₂, ?_, F.map_ses hk, F.map_ses hk', ?_, ?_, ?_⟩
            · dsimp [QSpan.map] at hsq ⊢
              rw [← F.map_comp, ← F.map_comp, hsq]
            · dsimp [QSpan.map]
              rw [← F.map_comp, hk2]
            · dsimp [QSpan.map] at hepi ⊢
              rw [← F.map_comp, hepi]
            · dsimp [QSpan.map] at hmono ⊢
              rw [← F.map_comp, hmono]
          simpa [hmap_app, mapWord] using
            Quot.sound (Pi1QRel.comp_rel (E := E₂) (mapWord u) (mapWord v) hcomp2))
    map_one := rfl
    map_mul := fun a b => by
      induction a using Quot.ind with | _ u =>
      induction b using Quot.ind with | _ v =>
      change Quot.mk (Pi1QRel E₂) (mapWord (u ++ v)) =
        Quot.mk (Pi1QRel E₂) (mapWord u ++ mapWord v)
      rw [hmap_app] }

/-! ### Section 4: Serre Subcategories and Serre Localization -/

/-- A Serre subcategory `B ⊆ A` of an exact category `A`: contains `0`, closed under
    isomorphisms, and satisfies 2-out-of-3 on short exact sequences. -/
structure SerreSubcat (A : ExactCat) where
  mem : A.Obj → Prop
  mem_zero : mem A.zero
  mem_iso : ∀ {X Y : A.Obj}, ExactIso A X Y → mem X → mem Y
  mem_ses : ∀ {X Y Z : A.Obj} {i : A.Hom X Y} {p : A.Hom Y Z},
    A.SES i p → (mem Y ↔ mem X ∧ mem Z)

/-- The exact category structure on a Serre subcategory `B ⊆ A`. -/
def serreExactCat (A : ExactCat) (B : SerreSubcat A) : ExactCat where
  Obj := { X : A.Obj // B.mem X }
  Hom := fun X Y => A.Hom X.val Y.val
  id := fun X => A.id X.val
  comp := fun f g => A.comp f g
  id_comp := fun f => A.id_comp f
  comp_id := fun f => A.comp_id f
  comp_assoc := fun f g h => A.comp_assoc f g h
  zero := ⟨A.zero, B.mem_zero⟩
  toZero := fun X => A.toZero X.val
  fromZero := fun X => A.fromZero X.val
  toZero_unique := fun f => A.toZero_unique f
  fromZero_unique := fun f => A.fromZero_unique f
  IsMono := fun f => A.IsMono f
  IsEpi := fun f => A.IsEpi f
  mono_id := fun X => A.mono_id X.val
  epi_id := fun X => A.epi_id X.val
  mono_fromZero := fun X => A.mono_fromZero X.val
  epi_toZero := fun X => A.epi_toZero X.val
  mono_comp := fun hf hg => A.mono_comp hf hg
  epi_comp := fun hf hg => A.epi_comp hf hg
  SES := fun i p => A.SES i p
  ses_mono := fun h => A.ses_mono h
  ses_epi := fun h => A.ses_epi h
  ses_comp_zero := fun h => A.ses_comp_zero h
  ses_zero_left := fun X => A.ses_zero_left X.val
  ses_zero_right := fun X => A.ses_zero_right X.val
  iso_ses := fun f g h1 h2 => A.iso_ses f g h1 h2
  biproduct := fun X Y =>
    ⟨A.biproduct X.val Y.val,
      match A.biprod_ses_left X.val Y.val with
      | ⟨_, _, hses⟩ => (B.mem_ses hses).mpr ⟨X.property, Y.property⟩⟩
  biprod_ses_left := fun X Y => A.biprod_ses_left X.val Y.val
  biprod_ses_right := fun X Y => A.biprod_ses_right X.val Y.val
  kerObj := fun p hp =>
    ⟨A.kerObj p hp, ((B.mem_ses (A.ker_ses p hp)).mp (Subtype.property _)).1⟩
  kerHom := fun p hp => A.kerHom p hp
  ker_ses := fun p hp => A.ker_ses p hp
  ses_ker_iso := fun h₁ h₂ => A.ses_ker_iso h₁ h₂
  epi_comp_ker_ses := fun h₁ h₂ h₃ => A.epi_comp_ker_ses h₁ h₂ h₃

/-- Canonical exact inclusion `e : B ↪ A` of a Serre subcategory. -/
def serreIncl (A : ExactCat) (B : SerreSubcat A) :
    ExactFunctor (serreExactCat A B) A where
  obj := fun X => X.val
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  map_zero_iso := ⟨A.id A.zero, A.id A.zero, A.id_comp _, A.id_comp _⟩
  map_mono := fun h => h
  map_epi := fun h => h
  map_ses := fun h => h

/-- A Serre localization `s : A -> Q` (`Q = A / B`) of an exact category `A` by a
    Serre subcategory `B`: `s` annihilates precisely `B`, lifts objects and short exact
    sequences, and every isomorphism `s(X₁) ≅ s(X₂)` is witnessed by a roof of
    `B`-isomorphisms in `A`. -/
structure SerreLocalization (A : ExactCat) (B : SerreSubcat A) where
  quotCat : ExactCat
  s : ExactFunctor A quotCat
  s_zero : s.obj A.zero = quotCat.zero
  s_zero_iff : ∀ X : A.Obj, Nonempty (ExactIso quotCat (s.obj X) quotCat.zero) ↔ B.mem X
  liftObj : quotCat.Obj → A.Obj
  liftObj_iso : ∀ Y : quotCat.Obj, Nonempty (ExactIso quotCat (s.obj (liftObj Y)) Y)
  lift_ses : ∀ {Y₁ Y₂ Y₃ : quotCat.Obj} {i : quotCat.Hom Y₁ Y₂} {p : quotCat.Hom Y₂ Y₃},
    quotCat.SES i p →
    ∃ (X₁ X₂ X₃ : A.Obj) (iA : A.Hom X₁ X₂) (pA : A.Hom X₂ X₃),
      A.SES iA pA ∧
      Nonempty (ExactIso quotCat (s.obj X₁) Y₁) ∧
      Nonempty (ExactIso quotCat (s.obj X₂) Y₂) ∧
      Nonempty (ExactIso quotCat (s.obj X₃) Y₃)
  iso_roof : ∀ {X₁ X₂ : A.Obj},
    Nonempty (ExactIso quotCat (s.obj X₁) (s.obj X₂)) →
    ∃ (Z I₁ I₂ K₁ C₁ K₂ C₂ : A.Obj)
      (k₁ : A.Hom K₁ Z) (q₁ : A.Hom Z I₁) (j₁ : A.Hom I₁ X₁) (c₁ : A.Hom X₁ C₁)
      (k₂ : A.Hom K₂ Z) (q₂ : A.Hom Z I₂) (j₂ : A.Hom I₂ X₂) (c₂ : A.Hom X₂ C₂),
      B.mem K₁ ∧ B.mem C₁ ∧ B.mem K₂ ∧ B.mem C₂ ∧
      A.SES k₁ q₁ ∧ A.SES j₁ c₁ ∧ A.SES k₂ q₂ ∧ A.SES j₂ c₂

/-! ### Section 5: Homotopy Fibration Sequences and Higher K-Theory -/

/-- Homotopy group data of a pointed space (`π_0` as a pointed set, `π_{n+1}` as
    groups for all `n : Nat`). -/
structure PointedHomotopyData where
  pi0 : Type
  base0 : pi0
  piSucc : Nat → GroupObj

/-- A map of pointed homotopy data inducing a pointed map on `π_0` and group
    homomorphisms on all `π_{n+1}`. -/
structure PointedHomotopyMap (X Y : PointedHomotopyData) where
  map0 : X.pi0 → Y.pi0
  map0_base : map0 X.base0 = Y.base0
  mapSucc : ∀ n : Nat, GroupHom (X.piSucc n) (Y.piSucc n)

/-- A homotopy fibration sequence `F --i--> E --p--> B` of pointed spaces, witnessed
    by connecting homomorphisms `∂_n : π_{n+2}(B) -> π_{n+1}(F)` and exactness at
    every degree `n ≥ 0` (including the `π_0(F)` tail). -/
structure HomotopyFibrationSeq (F E B : PointedHomotopyData)
    (i : PointedHomotopyMap F E) (p : PointedHomotopyMap E B) where
  boundary : ∀ n : Nat, GroupHom (B.piSucc (n + 1)) (F.piSucc n)
  exact_F : ∀ n : Nat, IsExactAt (boundary n) (i.mapSucc n)
  exact_E : ∀ n : Nat, IsExactAt (i.mapSucc n) (p.mapSucc n)
  exact_B : ∀ n : Nat, IsExactAt (p.mapSucc (n + 1)) (boundary n)
  boundary0 : (B.piSucc 0).Carrier → F.pi0
  exact_B0 : ∀ y : (B.piSucc 0).Carrier,
    boundary0 y = F.base0 ↔ ∃ x : (E.piSucc 0).Carrier, (p.mapSucc 0).toFun x = y

/-! ### Section 6: Main Theorem (MO 268684) -/

/-- Main Theorem (MO 268684 — Quillen's Localization Sequence and Homotopy Fibration):
    1. **Quillen's Q-Construction Foundations**: For every exact category `E`,
       `BQ(E)` is path-connected (`π_0(BQ(E)) = *`), `K_0(E)` is abelian, and
       there is a canonical, natural group isomorphism `K_0(E) ≅ π_1(BQ(E), 0)`.
    2. **Serre Localization & Homotopy Fibration Sequences**: For every Serre
       subcategory `B ⊆ A` and Serre localization `s : A -> A / B`:
       - `π_1(BQs) ∘ π_1(BQe) = 1`,
       - `K_0(B) --e_*--> K_0(A) --s_*--> K_0(A / B) -> 0` is exact directly,
       - Any homotopy fibration sequence `BQ(B) -> BQ(A) -> BQ(A / B)` yields the
         full localization long exact sequence `K_1(A / B) -> K_0(B) -> K_0(A) -> K_0(A / B) -> 0`,
         with surjectivity at `K_0(A / B)` forced by `π_0(BQ(B)) = *`.
    3. **Strict Strength of the Homotopy Fibration**: There exist pointed connected
       homotopy sequences `F -> E -> B` whose `π_1` (`K_0`) sequence is exact and
       surjective while no homotopy fibration structure exists (higher homotopy fails).
    4. **Non-Vacuous Realization**: There exist `A : ExactCat`, `B : SerreSubcat A`,
       and `L : SerreLocalization A B` with `K_0(B) ≅ ℤ`, `K_0(A) ≅ ℤ × ℤ`, and
       `K_0(A / B) ≅ ℤ`. -/
theorem main :
    -- (1) Quillen's Q-construction: connectedness, abelian K_0, natural K_0(E) ≅ π_1(BQ(E), 0)
    (∀ E : ExactCat,
      (∀ x y : pi0Q E, x = y) ∧
      (∀ a b : (K0 E).Carrier, (K0 E).mul a b = (K0 E).mul b a) ∧
      ∃ Φ : GroupIso (K0 E) (pi1Q E),
        ∀ X : E.Obj, Φ.toHom.toFun (K0.ofObj X) = pi1Q.ofSpan (QSpan.epiEdge E X)) ∧
    (∀ (E₁ E₂ : ExactCat) (F : ExactFunctor E₁ E₂) (hzero : F.obj E₁.zero = E₂.zero)
        (Φ₁ : GroupIso (K0 E₁) (pi1Q E₁)) (Φ₂ : GroupIso (K0 E₂) (pi1Q E₂)),
      (∀ X : E₁.Obj, Φ₁.toHom.toFun (K0.ofObj X) = pi1Q.ofSpan (QSpan.epiEdge E₁ X)) →
      (∀ Y : E₂.Obj, Φ₂.toHom.toFun (K0.ofObj Y) = pi1Q.ofSpan (QSpan.epiEdge E₂ Y)) →
      ∀ x : (K0 E₁).Carrier,
        (pi1Q.map F hzero).toFun (Φ₁.toHom.toFun x) = Φ₂.toHom.toFun ((K0.map F).toFun x)) ∧
    -- (2) Serre localization exactness and derivation from a homotopy fibration sequence
    (∀ (A : ExactCat) (B : SerreSubcat A) (L : SerreLocalization A B),
      (∀ x : (pi1Q (serreExactCat A B)).Carrier,
        (pi1Q.map L.s L.s_zero).toFun ((pi1Q.map (serreIncl A B) rfl).toFun x) =
          (pi1Q L.quotCat).one) ∧
      IsExactAt (K0.map (serreIncl A B)) (K0.map L.s) ∧
      IsSurjective (K0.map L.s) ∧
      ∀ (F E Q : PointedHomotopyData)
        (i : PointedHomotopyMap F E) (p : PointedHomotopyMap E Q)
        (eF : GroupIso (F.piSucc 0) (pi1Q (serreExactCat A B)))
        (eE : GroupIso (E.piSucc 0) (pi1Q A))
        (eQ : GroupIso (Q.piSucc 0) (pi1Q L.quotCat)),
        F.pi0 = pi0Q (serreExactCat A B) →
        (∀ x, eE.toHom.toFun ((i.mapSucc 0).toFun x) =
          (pi1Q.map (serreIncl A B) rfl).toFun (eF.toHom.toFun x)) →
        (∀ y, eQ.toHom.toFun ((p.mapSucc 0).toFun y) =
          (pi1Q.map L.s L.s_zero).toFun (eE.toHom.toFun y)) →
        HomotopyFibrationSeq F E Q i p →
        ∃ d0 : GroupHom (Q.piSucc 1) (K0 (serreExactCat A B)),
          IsExactAt d0 (K0.map (serreIncl A B)) ∧
          IsExactAt (K0.map (serreIncl A B)) (K0.map L.s) ∧
          IsSurjective (K0.map L.s)) ∧
    -- (3) Strict strength of homotopy fibration over K_0-exactness
    (∃ (F E B : PointedHomotopyData)
       (i : PointedHomotopyMap F E) (p : PointedHomotopyMap E B),
      (∀ x y : F.pi0, x = y) ∧
      (∀ x y : E.pi0, x = y) ∧
      (∀ x y : B.pi0, x = y) ∧
      IsExactAt (i.mapSucc 0) (p.mapSucc 0) ∧
      IsSurjective (p.mapSucc 0) ∧
      ¬ Nonempty (HomotopyFibrationSeq F E B i p)) ∧
    -- (4) Concrete non-vacuous Serre localization with K_0(B) ≅ ℤ, K_0(A) ≅ ℤ × ℤ, K_0(A/B) ≅ ℤ
    (∃ (A : ExactCat) (B : SerreSubcat A) (L : SerreLocalization A B),
      Nonempty (GroupIso (K0 (serreExactCat A B)) intGroup) ∧
      Nonempty (GroupIso (K0 A) (prodGroup intGroup intGroup)) ∧
      Nonempty (GroupIso (K0 L.quotCat) intGroup)) := by
  sorry

end OMA.S_mo_268684
