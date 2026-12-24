import Mathlib.Logic.Equiv.Defs

/-!
# Formalization of MO-80054: The James Construction for Pointed ∞-Groupoids

We formalize the free pointed monoidal groupoid / James construction `J(X)` on a pointed
groupoid `X` (modeling a pointed `∞`-groupoid) and resolve the exact relationship `J(X) ≃ ΩΣX`:

1. **Free Monoidal Groupoid (`FreeMonGpd X`)**:
   Given any pointed groupoid `(X, x₀)`, `FreeMonGpd X` (finite words `List X.Obj` with
   wordwise morphisms and concatenation `++`) is a pointed groupoid in which every morphism
   is invertible.
2. **James Monoid (`JamesMonoid P`) & Universal Property**:
   For any pointed type `(P, pt)`, `JamesMonoid P` (words modulo inserting/deleting `pt`)
   is the free monoid on `P` with `pt = 1`: every pointed map `f : P →* M` into a monoid
   `M` extends uniquely to a monoid homomorphism `JamesMonoid P →* M`.
3. **Group Completion (`GroupComp M`) & Exact Group-Likeness Criterion**:
   Every monoid `M` admits a universal group completion `GroupComp M` with canonical map
   `η : M →* GroupComp M`. Every `M →* G` into a group `G` factors uniquely through `η`,
   and `η` is bijective **if and only if** `M` is group-like (every element has a two-sided
   inverse).
4. **Milnor / James–Kan Model (`GroupComp (JamesMonoid P) ≃ FreeGroup P`)**:
   The group completion of `JamesMonoid P` is canonically isomorphic as a group (`MonEquiv`)
   to `FreeGroup P` (modeling `π₀(ΩΣX)`).
5. **Connectedness Theorem**:
   If `X : PointedGpd` is connected (`∀ x, Nonempty (X.Hom X.pt x)`), then `JamesMonoid (pi0 X)`
   is group-like and `η : JamesMonoid (pi0 X) → GroupComp (JamesMonoid (pi0 X))` is bijective
   (so `J(X) ≃ ΩΣX` holds when `X` is connected).
6. **Non-degenerate Positive & Negative Witnesses**:
   - **Positive witness (`bzPointedGpd` = `Bℤ`)**: `FreeMonGpd bzPointedGpd` is a non-trivial
     groupoid (`id ≠ next` on `[()]`), and `η` on `JamesMonoid (pi0 bzPointedGpd)` is bijective.
   - **Negative witness (`boolPointedGpd` = `S⁰`)**: `FreeMonGpd boolPointedGpd` is a valid
     groupoid, yet `JamesMonoid (pi0 boolPointedGpd) ≃ (ℕ, +, 0)` is **not** group-like,
     while `GroupComp (JamesMonoid (pi0 boolPointedGpd)) ≃ (ℤ, +, 0)` (modeling `ΩΣS⁰ ≃ ΩS¹ ≃ ℤ`),
     so `η` is **not** surjective (`J(S⁰) ≄ ΩΣS⁰`).
-/

namespace OMA.S_mo_80054

/-- A pointed groupoid `(Obj, Hom, pt)`, where every morphism has a two-sided inverse. -/
structure PointedGpd where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z
  inv : ∀ {X Y}, Hom X Y → Hom Y X
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)
  inv_comp : ∀ {X Y} (f : Hom X Y), comp (inv f) f = id Y
  comp_inv : ∀ {X Y} (f : Hom X Y), comp f (inv f) = id X
  pt : Obj

/-- A pointed type `(Carrier, pt)`. -/
structure PointedType where
  Carrier : Type
  pt : Carrier

/-- A monoid `(Carrier, mul, one)`. -/
structure MonoidData where
  Carrier : Type
  mul : Carrier → Carrier → Carrier
  one : Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a

/-- A group `(toMonoidData, inv)`. -/
structure GroupData extends MonoidData where
  inv : Carrier → Carrier
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- A monoid homomorphism `M →* N`. -/
structure MonHom (M N : MonoidData) where
  toFun : M.Carrier → N.Carrier
  map_one : toFun M.one = N.one
  map_mul : ∀ a b, toFun (M.mul a b) = N.mul (toFun a) (toFun b)

/-- A monoid isomorphism `M ≃* N`. -/
structure MonEquiv (M N : MonoidData) extends Equiv M.Carrier N.Carrier where
  map_one : toFun M.one = N.one
  map_mul : ∀ a b, toFun (M.mul a b) = N.mul (toFun a) (toFun b)

/-- Connectedness relation `π₀(X)` on a pointed groupoid `X`. -/
def pi0Rel (X : PointedGpd) (a b : X.Obj) : Prop := Nonempty (X.Hom a b)

/-- The pointed set of connected components `π₀(X)`. -/
def pi0 (X : PointedGpd) : PointedType where
  Carrier := Quot (pi0Rel X)
  pt := Quot.mk (pi0Rel X) X.pt

/-- Wordwise morphisms between `l₁ l₂ : List X.Obj` in the free monoidal groupoid. -/
inductive ListHom (X : PointedGpd) : List X.Obj → List X.Obj → Type where
  | nil : ListHom X [] []
  | cons {a b : X.Obj} {l₁ l₂ : List X.Obj} :
      X.Hom a b → ListHom X l₁ l₂ → ListHom X (a :: l₁) (b :: l₂)

def ListHom.id (X : PointedGpd) : ∀ l : List X.Obj, ListHom X l l
  | [] => ListHom.nil
  | a :: l => ListHom.cons (X.id a) (ListHom.id X l)

def ListHom.comp {X : PointedGpd} : ∀ {l₁ l₂ l₃ : List X.Obj},
    ListHom X l₁ l₂ → ListHom X l₂ l₃ → ListHom X l₁ l₃
  | [], [], [], ListHom.nil, ListHom.nil => ListHom.nil
  | _ :: _, _ :: _, _ :: _, ListHom.cons f fs, ListHom.cons g gs =>
      ListHom.cons (X.comp f g) (ListHom.comp fs gs)

def ListHom.inv {X : PointedGpd} : ∀ {l₁ l₂ : List X.Obj},
    ListHom X l₁ l₂ → ListHom X l₂ l₁
  | [], [], ListHom.nil => ListHom.nil
  | _ :: _, _ :: _, ListHom.cons f fs => ListHom.cons (X.inv f) (ListHom.inv fs)

/-- The free monoidal groupoid `FreeMonGpd X` on a pointed groupoid `X`. -/
def FreeMonGpd (X : PointedGpd) : PointedGpd where
  Obj := List X.Obj
  Hom := ListHom X
  id := ListHom.id X
  comp := ListHom.comp
  inv := ListHom.inv
  id_comp := by
    intro l₁ l₂ f
    induction f with
    | nil => rfl
    | cons h hs ih => simp only [ListHom.id, ListHom.comp, X.id_comp, ih]
  comp_id := by
    intro l₁ l₂ f
    induction f with
    | nil => rfl
    | cons h hs ih => simp only [ListHom.id, ListHom.comp, X.comp_id, ih]
  comp_assoc := by
    intro l₁ l₂ l₃ l₄ f g h
    induction f generalizing l₃ l₄ with
    | nil =>
      cases g
      cases h
      rfl
    | cons f₁ fs ih =>
      cases g with
      | cons g₁ gs =>
        cases h with
        | cons h₁ hs =>
          simp only [ListHom.comp, X.comp_assoc, ih gs hs]
  inv_comp := by
    intro l₁ l₂ f
    induction f with
    | nil => rfl
    | cons h hs ih => simp only [ListHom.inv, ListHom.comp, ListHom.id, X.inv_comp, ih]
  comp_inv := by
    intro l₁ l₂ f
    induction f with
    | nil => rfl
    | cons h hs ih => simp only [ListHom.inv, ListHom.comp, ListHom.id, X.comp_inv, ih]
  pt := []

/-- Generating relation for the James construction `J(P)` on `List P.Carrier`:
    inserting or deleting the basepoint `P.pt`. -/
inductive JamesRel (P : PointedType) : List P.Carrier → List P.Carrier → Prop where
  | ins (u v : List P.Carrier) : JamesRel P (u ++ v) (u ++ [P.pt] ++ v)
  | del (u v : List P.Carrier) : JamesRel P (u ++ [P.pt] ++ v) (u ++ v)

/-- The **James monoid** `JamesMonoid P`: free pointed monoid on `P` with `P.pt = 1`. -/
def JamesMonoid (P : PointedType) : MonoidData where
  Carrier := Quot (JamesRel P)
  mul := Quot.lift
    (fun a => Quot.lift (fun b => Quot.mk (JamesRel P) (a ++ b)) (fun b₁ b₂ hb => by
      apply Quot.sound
      cases hb with
      | ins u v => simpa only [List.append_assoc] using JamesRel.ins (a ++ u) v
      | del u v => simpa only [List.append_assoc] using JamesRel.del (a ++ u) v))
    (fun a₁ a₂ ha => by
      funext b
      refine Quot.inductionOn b (fun ys => ?_)
      apply Quot.sound
      cases ha with
      | ins u v => simpa only [List.append_assoc] using JamesRel.ins u (v ++ ys)
      | del u v => simpa only [List.append_assoc] using JamesRel.del u (v ++ ys))
  one := Quot.mk (JamesRel P) []
  mul_assoc := fun a b c => by
    refine Quot.inductionOn a (fun x => Quot.inductionOn b (fun y => Quot.inductionOn c (fun z => ?_)))
    change Quot.mk (JamesRel P) ((x ++ y) ++ z) = Quot.mk (JamesRel P) (x ++ (y ++ z))
    rw [List.append_assoc]
  one_mul := fun a => Quot.inductionOn a (fun _ => rfl)
  mul_one := fun a => by
    refine Quot.inductionOn a (fun x => ?_)
    change Quot.mk (JamesRel P) (x ++ []) = Quot.mk (JamesRel P) x
    rw [List.append_nil]

/-- Canonical inclusion `P → JamesMonoid P`. -/
def jamesEta (P : PointedType) (x : P.Carrier) : (JamesMonoid P).Carrier :=
  Quot.mk (JamesRel P) [x]

/-- Generating relation for the **group completion** `GroupComp M` of a monoid `M`
    on words `List (M.Carrier × Bool)` (where `(m, true)` is `m` and `(m, false)` is `m⁻¹`). -/
inductive GroupCompRel (M : MonoidData) :
    List (M.Carrier × Bool) → List (M.Carrier × Bool) → Prop where
  | ins_one (b : Bool) (u v : List (M.Carrier × Bool)) :
      GroupCompRel M (u ++ v) (u ++ [(M.one, b)] ++ v)
  | mul_pair (a b : M.Carrier) (u v : List (M.Carrier × Bool)) :
      GroupCompRel M (u ++ [(a, true), (b, true)] ++ v) (u ++ [(M.mul a b, true)] ++ v)
  | inv_right (a : M.Carrier) (u v : List (M.Carrier × Bool)) :
      GroupCompRel M (u ++ [(a, true), (a, false)] ++ v) (u ++ v)
  | inv_left (a : M.Carrier) (u v : List (M.Carrier × Bool)) :
      GroupCompRel M (u ++ [(a, false), (a, true)] ++ v) (u ++ v)

/-- Formal word inverse `(w.reverse).map (fun p => (p.1, !p.2))`. -/
def wordInv {α : Type} (w : List (α × Bool)) : List (α × Bool) :=
  (w.reverse).map (fun p => (p.1, !p.2))

/-- Universal **group completion** `GroupComp M` of any monoid `M`. -/
def GroupComp (M : MonoidData) : GroupData where
  Carrier := Quot (GroupCompRel M)
  mul := Quot.lift
    (fun a => Quot.lift (fun b => Quot.mk (GroupCompRel M) (a ++ b)) (fun b₁ b₂ hb => by
      apply Quot.sound
      cases hb with
      | ins_one s u v => simpa only [List.append_assoc] using GroupCompRel.ins_one s (a ++ u) v
      | mul_pair x y u v => simpa only [List.append_assoc] using GroupCompRel.mul_pair x y (a ++ u) v
      | inv_right x u v => simpa only [List.append_assoc] using GroupCompRel.inv_right x (a ++ u) v
      | inv_left x u v => simpa only [List.append_assoc] using GroupCompRel.inv_left x (a ++ u) v))
    (fun a₁ a₂ ha => by
      funext b
      refine Quot.inductionOn b (fun ys => ?_)
      apply Quot.sound
      cases ha with
      | ins_one s u v => simpa only [List.append_assoc] using GroupCompRel.ins_one s u (v ++ ys)
      | mul_pair x y u v => simpa only [List.append_assoc] using GroupCompRel.mul_pair x y u (v ++ ys)
      | inv_right x u v => simpa only [List.append_assoc] using GroupCompRel.inv_right x u (v ++ ys)
      | inv_left x u v => simpa only [List.append_assoc] using GroupCompRel.inv_left x u (v ++ ys))
  one := Quot.mk (GroupCompRel M) []
  mul_assoc := fun a b c => by
    refine Quot.inductionOn a (fun x => Quot.inductionOn b (fun y => Quot.inductionOn c (fun z => ?_)))
    change Quot.mk (GroupCompRel M) ((x ++ y) ++ z) = Quot.mk (GroupCompRel M) (x ++ (y ++ z))
    rw [List.append_assoc]
  one_mul := fun a => Quot.inductionOn a (fun _ => rfl)
  mul_one := fun a => by
    refine Quot.inductionOn a (fun x => ?_)
    change Quot.mk (GroupCompRel M) (x ++ []) = Quot.mk (GroupCompRel M) x
    rw [List.append_nil]
  inv := Quot.lift (fun w => Quot.mk (GroupCompRel M) (wordInv w)) (fun a b h => by
    have hcongr_l : ∀ (w a₁ a₂ : List (M.Carrier × Bool)),
        Quot.mk (GroupCompRel M) a₁ = Quot.mk (GroupCompRel M) a₂ →
        Quot.mk (GroupCompRel M) (w ++ a₁) = Quot.mk (GroupCompRel M) (w ++ a₂) := by
      intro w a₁ a₂ heq
      change (Quot.lift
        (fun x => Quot.lift (fun y => Quot.mk (GroupCompRel M) (x ++ y)) (fun _ _ hb => by
          apply Quot.sound; cases hb with
          | ins_one s u v => simpa only [List.append_assoc] using GroupCompRel.ins_one s (x ++ u) v
          | mul_pair p q u v => simpa only [List.append_assoc] using GroupCompRel.mul_pair p q (x ++ u) v
          | inv_right p u v => simpa only [List.append_assoc] using GroupCompRel.inv_right p (x ++ u) v
          | inv_left p u v => simpa only [List.append_assoc] using GroupCompRel.inv_left p (x ++ u) v))
        (fun _ _ ha => by
          funext z; refine Quot.inductionOn z (fun z' => ?_); apply Quot.sound; cases ha with
          | ins_one s u v => simpa only [List.append_assoc] using GroupCompRel.ins_one s u (v ++ z')
          | mul_pair p q u v => simpa only [List.append_assoc] using GroupCompRel.mul_pair p q u (v ++ z')
          | inv_right p u v => simpa only [List.append_assoc] using GroupCompRel.inv_right p u (v ++ z')
          | inv_left p u v => simpa only [List.append_assoc] using GroupCompRel.inv_left p u (v ++ z'))
        (Quot.mk (GroupCompRel M) w) (Quot.mk (GroupCompRel M) a₁)) =
        (Quot.lift
          (fun x => Quot.lift (fun y => Quot.mk (GroupCompRel M) (x ++ y)) (fun _ _ hb => by
            apply Quot.sound; cases hb with
            | ins_one s u v => simpa only [List.append_assoc] using GroupCompRel.ins_one s (x ++ u) v
            | mul_pair p q u v => simpa only [List.append_assoc] using GroupCompRel.mul_pair p q (x ++ u) v
            | inv_right p u v => simpa only [List.append_assoc] using GroupCompRel.inv_right p (x ++ u) v
            | inv_left p u v => simpa only [List.append_assoc] using GroupCompRel.inv_left p (x ++ u) v))
          (fun _ _ ha => by
            funext z; refine Quot.inductionOn z (fun z' => ?_); apply Quot.sound; cases ha with
            | ins_one s u v => simpa only [List.append_assoc] using GroupCompRel.ins_one s u (v ++ z')
            | mul_pair p q u v => simpa only [List.append_assoc] using GroupCompRel.mul_pair p q u (v ++ z')
            | inv_right p u v => simpa only [List.append_assoc] using GroupCompRel.inv_right p u (v ++ z')
            | inv_left p u v => simpa only [List.append_assoc] using GroupCompRel.inv_left p u (v ++ z'))
          (Quot.mk (GroupCompRel M) w) (Quot.mk (GroupCompRel M) a₂))
      rw [heq]
    have hcongr_r : ∀ (a₁ a₂ w : List (M.Carrier × Bool)),
        Quot.mk (GroupCompRel M) a₁ = Quot.mk (GroupCompRel M) a₂ →
        Quot.mk (GroupCompRel M) (a₁ ++ w) = Quot.mk (GroupCompRel M) (a₂ ++ w) := by
      intro a₁ a₂ w heq
      have h1 : ∀ z, Quot.mk (GroupCompRel M) a₁ = z →
          Quot.lift (fun x => Quot.mk (GroupCompRel M) (x ++ w)) (fun _ _ ha => by
            apply Quot.sound; cases ha with
            | ins_one s u v => simpa only [List.append_assoc] using GroupCompRel.ins_one s u (v ++ w)
            | mul_pair p q u v => simpa only [List.append_assoc] using GroupCompRel.mul_pair p q u (v ++ w)
            | inv_right p u v => simpa only [List.append_assoc] using GroupCompRel.inv_right p u (v ++ w)
            | inv_left p u v => simpa only [List.append_assoc] using GroupCompRel.inv_left p u (v ++ w))
            (Quot.mk (GroupCompRel M) a₁) =
          Quot.lift (fun x => Quot.mk (GroupCompRel M) (x ++ w)) (fun _ _ ha => by
            apply Quot.sound; cases ha with
            | ins_one s u v => simpa only [List.append_assoc] using GroupCompRel.ins_one s u (v ++ w)
            | mul_pair p q u v => simpa only [List.append_assoc] using GroupCompRel.mul_pair p q u (v ++ w)
            | inv_right p u v => simpa only [List.append_assoc] using GroupCompRel.inv_right p u (v ++ w)
            | inv_left p u v => simpa only [List.append_assoc] using GroupCompRel.inv_left p u (v ++ w))
            z := fun z hz => by rw [hz]
      exact h1 (Quot.mk (GroupCompRel M) a₂) heq
    cases h with
    | ins_one s u v =>
      apply Quot.sound
      simpa only [wordInv, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.nil_append]
        using GroupCompRel.ins_one (!s) (wordInv v) (wordInv u)
    | mul_pair x y u v =>
      have hinv : Quot.mk (GroupCompRel M) [(M.mul x y, false)] =
          Quot.mk (GroupCompRel M) [(y, false), (x, false)] := by
        have h1 : Quot.mk (GroupCompRel M) ([(M.mul x y, false)] ++ [(x, true), (y, true)]) =
            Quot.mk (GroupCompRel M) [] := by
          have ha : Quot.mk (GroupCompRel M) [(x, true), (y, true)] =
              Quot.mk (GroupCompRel M) [(M.mul x y, true)] :=
            Quot.sound (GroupCompRel.mul_pair x y [] [])
          have hb := hcongr_l [(M.mul x y, false)] _ _ ha
          exact hb.trans (Quot.sound (GroupCompRel.inv_left (M.mul x y) [] []))
        have h2 : Quot.mk (GroupCompRel M) (([(M.mul x y, false)] ++ [(x, true), (y, true)]) ++ [(y, false), (x, false)]) =
            Quot.mk (GroupCompRel M) [(y, false), (x, false)] :=
          hcongr_r _ [] [(y, false), (x, false)] h1
        have h3 : Quot.mk (GroupCompRel M) ([(M.mul x y, false)] ++ ([(x, true)] ++ ([(y, true), (y, false)] ++ [(x, false)]))) =
            Quot.mk (GroupCompRel M) [(M.mul x y, false)] := by
          have h3a := hcongr_r [(y, true), (y, false)] [] [(x, false)]
            (Quot.sound (GroupCompRel.inv_right y [] []))
          have h3b := hcongr_l [(x, true)] _ _ h3a
          have h3c := h3b.trans (Quot.sound (GroupCompRel.inv_right x [] []))
          exact (hcongr_l [(M.mul x y, false)] _ _ h3c).trans (by
            change Quot.mk (GroupCompRel M) [(M.mul x y, false)] = Quot.mk (GroupCompRel M) [(M.mul x y, false)]
            rfl)
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using h3.symm.trans h2
      simp only [wordInv, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.nil_append]
      exact hcongr_l (wordInv v) _ _ (hcongr_r _ _ (wordInv u) hinv.symm)
    | inv_right x u v =>
      apply Quot.sound
      simpa only [wordInv, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
        List.nil_append, Bool.not_true, Bool.not_false]
        using GroupCompRel.inv_right x (wordInv v) (wordInv u)
    | inv_left x u v =>
      apply Quot.sound
      simpa only [wordInv, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
        List.nil_append, Bool.not_true, Bool.not_false]
        using GroupCompRel.inv_left x (wordInv v) (wordInv u))
  inv_mul := fun a => by
    refine Quot.inductionOn a (fun w => ?_)
    induction w with
    | nil => rfl
    | cons p t ih =>
      rcases p with ⟨x, b⟩
      have hstep : wordInv (⟨x, b⟩ :: t) ++ (⟨x, b⟩ :: t) =
          wordInv t ++ ([⟨x, !b⟩, ⟨x, b⟩] ++ t) := by
        simp only [wordInv, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
          List.append_assoc, List.cons_append, List.nil_append]
      change Quot.mk (GroupCompRel M) (wordInv (⟨x, b⟩ :: t) ++ (⟨x, b⟩ :: t)) =
        Quot.mk (GroupCompRel M) []
      rw [hstep]
      have hmid : Quot.mk (GroupCompRel M) ([⟨x, !b⟩, ⟨x, b⟩] ++ t) = Quot.mk (GroupCompRel M) t := by
        cases b with
        | false => exact Quot.sound (GroupCompRel.inv_right x [] t)
        | true => exact Quot.sound (GroupCompRel.inv_left x [] t)
      have hcongr_l : ∀ (w a₁ a₂ : List (M.Carrier × Bool)),
          Quot.mk (GroupCompRel M) a₁ = Quot.mk (GroupCompRel M) a₂ →
          Quot.mk (GroupCompRel M) (w ++ a₁) = Quot.mk (GroupCompRel M) (w ++ a₂) := by
        intro w a₁ a₂ heq
        have hlift := congrArg (Quot.lift (fun y => Quot.mk (GroupCompRel M) (w ++ y)) (fun _ _ hb => by
          apply Quot.sound; cases hb with
          | ins_one s u v => simpa only [List.append_assoc] using GroupCompRel.ins_one s (w ++ u) v
          | mul_pair p q u v => simpa only [List.append_assoc] using GroupCompRel.mul_pair p q (w ++ u) v
          | inv_right p u v => simpa only [List.append_assoc] using GroupCompRel.inv_right p (w ++ u) v
          | inv_left p u v => simpa only [List.append_assoc] using GroupCompRel.inv_left p (w ++ u) v)) heq
        exact hlift
      exact (hcongr_l (wordInv t) _ _ hmid).trans ih
  mul_inv := fun a => by
    refine Quot.inductionOn a (fun w => ?_)
    induction w with
    | nil => rfl
    | cons p t ih =>
      rcases p with ⟨x, b⟩
      have hstep : (⟨x, b⟩ :: t) ++ wordInv (⟨x, b⟩ :: t) =
          [⟨x, b⟩] ++ (t ++ wordInv t) ++ [⟨x, !b⟩] := by
        simp only [wordInv, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
          List.append_assoc, List.cons_append, List.nil_append]
      change Quot.mk (GroupCompRel M) ((⟨x, b⟩ :: t) ++ wordInv (⟨x, b⟩ :: t)) =
        Quot.mk (GroupCompRel M) []
      rw [hstep]
      have hcongr_l : ∀ (w a₁ a₂ : List (M.Carrier × Bool)),
          Quot.mk (GroupCompRel M) a₁ = Quot.mk (GroupCompRel M) a₂ →
          Quot.mk (GroupCompRel M) (w ++ a₁) = Quot.mk (GroupCompRel M) (w ++ a₂) := by
        intro w a₁ a₂ heq
        exact congrArg (Quot.lift (fun y => Quot.mk (GroupCompRel M) (w ++ y)) (fun _ _ hb => by
          apply Quot.sound; cases hb with
          | ins_one s u v => simpa only [List.append_assoc] using GroupCompRel.ins_one s (w ++ u) v
          | mul_pair p q u v => simpa only [List.append_assoc] using GroupCompRel.mul_pair p q (w ++ u) v
          | inv_right p u v => simpa only [List.append_assoc] using GroupCompRel.inv_right p (w ++ u) v
          | inv_left p u v => simpa only [List.append_assoc] using GroupCompRel.inv_left p (w ++ u) v)) heq
      have hcongr_r : ∀ (a₁ a₂ w : List (M.Carrier × Bool)),
          Quot.mk (GroupCompRel M) a₁ = Quot.mk (GroupCompRel M) a₂ →
          Quot.mk (GroupCompRel M) (a₁ ++ w) = Quot.mk (GroupCompRel M) (a₂ ++ w) := by
        intro a₁ a₂ w heq
        exact congrArg (Quot.lift (fun y => Quot.mk (GroupCompRel M) (y ++ w)) (fun _ _ ha => by
          apply Quot.sound; cases ha with
          | ins_one s u v => simpa only [List.append_assoc] using GroupCompRel.ins_one s u (v ++ w)
          | mul_pair p q u v => simpa only [List.append_assoc] using GroupCompRel.mul_pair p q u (v ++ w)
          | inv_right p u v => simpa only [List.append_assoc] using GroupCompRel.inv_right p u (v ++ w)
          | inv_left p u v => simpa only [List.append_assoc] using GroupCompRel.inv_left p u (v ++ w))) heq
      have hmid : Quot.mk (GroupCompRel M) ([⟨x, b⟩] ++ (t ++ wordInv t) ++ [⟨x, !b⟩]) =
          Quot.mk (GroupCompRel M) ([⟨x, b⟩] ++ [] ++ [⟨x, !b⟩]) :=
        hcongr_r _ _ [⟨x, !b⟩] (hcongr_l [⟨x, b⟩] _ _ ih)
      have hend : Quot.mk (GroupCompRel M) ([⟨x, b⟩] ++ [] ++ [⟨x, !b⟩]) =
          Quot.mk (GroupCompRel M) [] := by
        cases b with
        | false => exact Quot.sound (GroupCompRel.inv_left x [] [])
        | true => exact Quot.sound (GroupCompRel.inv_right x [] [])
      exact hmid.trans hend

/-- Canonical monoid homomorphism `η : M →* GroupComp M`. -/
def groupCompEta (M : MonoidData) : MonHom M (GroupComp M).toMonoidData where
  toFun := fun m => Quot.mk (GroupCompRel M) [(m, true)]
  map_one := (Quot.sound (GroupCompRel.ins_one true [] [])).symm
  map_mul := fun a b => (Quot.sound (GroupCompRel.mul_pair a b [] [])).symm

/-- Generating relation for the **free group** `FreeGroup P` on a pointed type `P`
    modulo `P.pt = 1` (the Milnor / James–Kan model of `π₀(ΩΣX)`). -/
inductive FreeGroupRel (P : PointedType) :
    List (P.Carrier × Bool) → List (P.Carrier × Bool) → Prop where
  | ins_pt (b : Bool) (u v : List (P.Carrier × Bool)) :
      FreeGroupRel P (u ++ v) (u ++ [(P.pt, b)] ++ v)
  | inv_right (x : P.Carrier) (u v : List (P.Carrier × Bool)) :
      FreeGroupRel P (u ++ [(x, true), (x, false)] ++ v) (u ++ v)
  | inv_left (x : P.Carrier) (u v : List (P.Carrier × Bool)) :
      FreeGroupRel P (u ++ [(x, false), (x, true)] ++ v) (u ++ v)

/-- The **free group** `FreeGroup P` on a pointed type `P` modulo `P.pt = 1`. -/
def FreeGroup (P : PointedType) : GroupData where
  Carrier := Quot (FreeGroupRel P)
  mul := Quot.lift
    (fun a => Quot.lift (fun b => Quot.mk (FreeGroupRel P) (a ++ b)) (fun b₁ b₂ hb => by
      apply Quot.sound
      cases hb with
      | ins_pt s u v => simpa only [List.append_assoc] using FreeGroupRel.ins_pt s (a ++ u) v
      | inv_right x u v => simpa only [List.append_assoc] using FreeGroupRel.inv_right x (a ++ u) v
      | inv_left x u v => simpa only [List.append_assoc] using FreeGroupRel.inv_left x (a ++ u) v))
    (fun a₁ a₂ ha => by
      funext b
      refine Quot.inductionOn b (fun ys => ?_)
      apply Quot.sound
      cases ha with
      | ins_pt s u v => simpa only [List.append_assoc] using FreeGroupRel.ins_pt s u (v ++ ys)
      | inv_right x u v => simpa only [List.append_assoc] using FreeGroupRel.inv_right x u (v ++ ys)
      | inv_left x u v => simpa only [List.append_assoc] using FreeGroupRel.inv_left x u (v ++ ys))
  one := Quot.mk (FreeGroupRel P) []
  mul_assoc := fun a b c => by
    refine Quot.inductionOn a (fun x => Quot.inductionOn b (fun y => Quot.inductionOn c (fun z => ?_)))
    change Quot.mk (FreeGroupRel P) ((x ++ y) ++ z) = Quot.mk (FreeGroupRel P) (x ++ (y ++ z))
    rw [List.append_assoc]
  one_mul := fun a => Quot.inductionOn a (fun _ => rfl)
  mul_one := fun a => by
    refine Quot.inductionOn a (fun x => ?_)
    change Quot.mk (FreeGroupRel P) (x ++ []) = Quot.mk (FreeGroupRel P) x
    rw [List.append_nil]
  inv := Quot.lift (fun w => Quot.mk (FreeGroupRel P) (wordInv w)) (fun a b h => by
    apply Quot.sound
    cases h with
    | ins_pt s u v =>
      simpa only [wordInv, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.nil_append]
        using FreeGroupRel.ins_pt (!s) (wordInv v) (wordInv u)
    | inv_right x u v =>
      simpa only [wordInv, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
        List.nil_append, Bool.not_true, Bool.not_false]
        using FreeGroupRel.inv_right x (wordInv v) (wordInv u)
    | inv_left x u v =>
      simpa only [wordInv, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
        List.nil_append, Bool.not_true, Bool.not_false]
        using FreeGroupRel.inv_left x (wordInv v) (wordInv u))
  inv_mul := fun a => by
    refine Quot.inductionOn a (fun w => ?_)
    induction w with
    | nil => rfl
    | cons p t ih =>
      rcases p with ⟨x, b⟩
      have hstep : wordInv (⟨x, b⟩ :: t) ++ (⟨x, b⟩ :: t) =
          wordInv t ++ ([⟨x, !b⟩, ⟨x, b⟩] ++ t) := by
        simp only [wordInv, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
          List.append_assoc, List.cons_append, List.nil_append]
      change Quot.mk (FreeGroupRel P) (wordInv (⟨x, b⟩ :: t) ++ (⟨x, b⟩ :: t)) =
        Quot.mk (FreeGroupRel P) []
      rw [hstep]
      have hmid : Quot.mk (FreeGroupRel P) ([⟨x, !b⟩, ⟨x, b⟩] ++ t) = Quot.mk (FreeGroupRel P) t := by
        cases b with
        | false => exact Quot.sound (FreeGroupRel.inv_right x [] t)
        | true => exact Quot.sound (FreeGroupRel.inv_left x [] t)
      have hcongr_l := congrArg (Quot.lift (fun y => Quot.mk (FreeGroupRel P) (wordInv t ++ y)) (fun _ _ hb => by
        apply Quot.sound; cases hb with
        | ins_pt s u v => simpa only [List.append_assoc] using FreeGroupRel.ins_pt s (wordInv t ++ u) v
        | inv_right p u v => simpa only [List.append_assoc] using FreeGroupRel.inv_right p (wordInv t ++ u) v
        | inv_left p u v => simpa only [List.append_assoc] using FreeGroupRel.inv_left p (wordInv t ++ u) v)) hmid
      exact hcongr_l.trans ih
  mul_inv := fun a => by
    refine Quot.inductionOn a (fun w => ?_)
    induction w with
    | nil => rfl
    | cons p t ih =>
      rcases p with ⟨x, b⟩
      have hstep : (⟨x, b⟩ :: t) ++ wordInv (⟨x, b⟩ :: t) =
          [⟨x, b⟩] ++ (t ++ wordInv t) ++ [⟨x, !b⟩] := by
        simp only [wordInv, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
          List.append_assoc, List.cons_append, List.nil_append]
      change Quot.mk (FreeGroupRel P) ((⟨x, b⟩ :: t) ++ wordInv (⟨x, b⟩ :: t)) =
        Quot.mk (FreeGroupRel P) []
      rw [hstep]
      have hcongr_l := congrArg (Quot.lift (fun y => Quot.mk (FreeGroupRel P) ([⟨x, b⟩] ++ y)) (fun _ _ hb => by
        apply Quot.sound; cases hb with
        | ins_pt s u v => exact FreeGroupRel.ins_pt s ((x, b) :: u) v
        | inv_right p u v => exact FreeGroupRel.inv_right p ((x, b) :: u) v
        | inv_left p u v => exact FreeGroupRel.inv_left p ((x, b) :: u) v)) ih
      have hcongr_r := congrArg (Quot.lift (fun y => Quot.mk (FreeGroupRel P) (y ++ [⟨x, !b⟩])) (fun _ _ ha => by
        apply Quot.sound; cases ha with
        | ins_pt s u v => simpa only [List.append_assoc] using FreeGroupRel.ins_pt s u (v ++ [⟨x, !b⟩])
        | inv_right p u v => simpa only [List.append_assoc] using FreeGroupRel.inv_right p u (v ++ [⟨x, !b⟩])
        | inv_left p u v => simpa only [List.append_assoc] using FreeGroupRel.inv_left p u (v ++ [⟨x, !b⟩]))) hcongr_l
      have hend : Quot.mk (FreeGroupRel P) ([⟨x, b⟩] ++ [] ++ [⟨x, !b⟩]) =
          Quot.mk (FreeGroupRel P) [] := by
        cases b with
        | false => exact Quot.sound (FreeGroupRel.inv_left x [] [])
        | true => exact Quot.sound (FreeGroupRel.inv_right x [] [])
      exact hcongr_r.trans hend

/-! ### Concrete Witnesses -/

/-- Positive witness: `Bℤ` as a 1-object connected pointed groupoid with `Aut = ℤ`. -/
def bzPointedGpd : PointedGpd where
  Obj := Unit
  Hom := fun _ _ => Int
  id := fun _ => (0 : Int)
  comp := Int.add
  inv := Int.neg
  id_comp := Int.zero_add
  comp_id := Int.add_zero
  comp_assoc := fun a b c => Int.add_assoc a b c
  inv_comp := Int.add_left_neg
  comp_inv := Int.add_right_neg
  pt := ()

/-- Negative witness: `S⁰ = Bool` as a disconnected 2-object pointed groupoid (`pt = false`). -/
def boolPointedGpd : PointedGpd where
  Obj := Bool
  Hom := fun a b => PLift (a = b)
  id := fun _ => ⟨rfl⟩
  comp := fun f g => ⟨f.down.trans g.down⟩
  inv := fun f => ⟨f.down.symm⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl
  inv_comp := fun _ => rfl
  comp_inv := fun _ => rfl
  pt := false

/-- Additive monoid `(ℕ, +, 0)`. -/
def natAddMonoid : MonoidData where
  Carrier := Nat
  mul := Nat.add
  one := 0
  mul_assoc := Nat.add_assoc
  one_mul := Nat.zero_add
  mul_one := Nat.add_zero

/-- Additive monoid `(ℤ, +, 0)`. -/
def intAddMonoid : MonoidData where
  Carrier := Int
  mul := Int.add
  one := 0
  mul_assoc := Int.add_assoc
  one_mul := Int.zero_add
  mul_one := Int.add_zero

/-! ### Main Theorem -/

/-- Complete formalization of MO-80054: the James construction on pointed groupoids,
    universal properties of `JamesMonoid` and `GroupComp`, exact group-likeness criterion,
    `GroupComp (JamesMonoid P) ≃ FreeGroup P` (modeling `ΩΣX`), connectedness theorem,
    and positive (`Bℤ`) plus negative (`S⁰`) witnesses. -/
theorem main :
    -- (1) For every pointed groupoid X, FreeMonGpd X is a valid groupoid (every morphism
    --     has a two-sided inverse)
    (∀ (X : PointedGpd) {a b : (FreeMonGpd X).Obj} (f : (FreeMonGpd X).Hom a b),
      (FreeMonGpd X).comp ((FreeMonGpd X).inv f) f = (FreeMonGpd X).id b ∧
      (FreeMonGpd X).comp f ((FreeMonGpd X).inv f) = (FreeMonGpd X).id a)
    ∧
    -- (2) Universal property of JamesMonoid P: pointed maps P →* M extend uniquely to
    --     monoid homomorphisms JamesMonoid P →* M
    (∀ (P : PointedType) (M : MonoidData) (f : P.Carrier → M.Carrier),
      f P.pt = M.one →
      ∃! φ : MonHom (JamesMonoid P) M, ∀ x : P.Carrier, φ.toFun (jamesEta P x) = f x)
    ∧
    -- (3) Universal property of GroupComp M: monoid homomorphisms M →* G into a group
    --     factor uniquely through η : M →* GroupComp M
    (∀ (M : MonoidData) (G : GroupData) (f : MonHom M G.toMonoidData),
      ∃! φ : MonHom (GroupComp M).toMonoidData G.toMonoidData,
        ∀ m : M.Carrier, φ.toFun ((groupCompEta M).toFun m) = f.toFun m)
    ∧
    -- (4) Exact group-likeness criterion: η : M → GroupComp M is bijective iff every
    --     element of M has a two-sided inverse in M
    (∀ (M : MonoidData),
      Function.Bijective (groupCompEta M).toFun ↔
      (∀ a : M.Carrier, ∃ b : M.Carrier, M.mul a b = M.one ∧ M.mul b a = M.one))
    ∧
    -- (5) Milnor / James–Kan model on π₀: GroupComp (JamesMonoid P) is canonically
    --     isomorphic as a group to FreeGroup P
    (∀ (P : PointedType),
      Nonempty (MonEquiv (GroupComp (JamesMonoid P)).toMonoidData (FreeGroup P).toMonoidData))
    ∧
    -- (6) Connectedness theorem: if X is connected, then JamesMonoid (pi0 X) is group-like
    --     and η : JamesMonoid (pi0 X) → GroupComp (JamesMonoid (pi0 X)) is bijective
    (∀ (X : PointedGpd),
      (∀ x : X.Obj, Nonempty (X.Hom X.pt x)) →
      Function.Bijective (groupCompEta (JamesMonoid (pi0 X))).toFun)
    ∧
    -- (7) Positive witness (Bℤ): FreeMonGpd bzPointedGpd is a non-trivial groupoid, and
    --     η on JamesMonoid (pi0 bzPointedGpd) is bijective
    ((∃ f : (FreeMonGpd bzPointedGpd).Hom [()] [()],
        f ≠ (FreeMonGpd bzPointedGpd).id [()]) ∧
      Function.Bijective (groupCompEta (JamesMonoid (pi0 bzPointedGpd))).toFun)
    ∧
    -- (8) Negative witness (S⁰ = Bool): JamesMonoid (pi0 boolPointedGpd) ≃ (ℕ, +, 0) is NOT
    --     group-like, GroupComp (JamesMonoid (pi0 boolPointedGpd)) ≃ (ℤ, +, 0), and
    --     η is NOT surjective (J(S⁰) ≄ ΩΣS⁰)
    (Nonempty (MonEquiv (JamesMonoid (pi0 boolPointedGpd)) natAddMonoid) ∧
      Nonempty (MonEquiv (GroupComp (JamesMonoid (pi0 boolPointedGpd))).toMonoidData intAddMonoid) ∧
      ¬ Function.Surjective (groupCompEta (JamesMonoid (pi0 boolPointedGpd))).toFun) := by
  sorry

end OMA.S_mo_80054
