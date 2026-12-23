import Mathlib.CategoryTheory.Category.RelCat
import Mathlib.Tactic.Tauto

/-!
# What do the categorical axioms buy in natural language?

Source: https://mathoverflow.net/questions/414325 (mathlete42)
Credit: @PianothShaveck (astra63-campaign5-A, gpt-6.3-astra)

A compendium in Rel (SetRel is its hom data). Distinguish necessity
for a specified diagram from necessity for saying something in English.
Use the relational fragment of Hedges–Sadrzadeh, arXiv:1602.01635,
and the copying idea of Kartsaklis et al., arXiv:1401.5980.

* Symmetric tensor pairs argument wires in parallel and permutes them.
  Alice admires Bob / Bob is admired by Alice uses swap and the converse
  verb, not a symmetry assumption on admiration.
* Closedness turns the open two-input clause into a one-input phrase:
  fixing Alice in Alice admires _ leaves the object slot and result.
  The hom correspondence commutes with substitution in the first slot.
* Rigidity bends a noun wire to form a verb state and back. Yanking
  means the recovered role always has precisely the original filler
  (Alice goes in, Alice comes out). In Rel both snakes force inverse
  bijections. Choosing equality on every noun type works on both sides
  and with symmetry gives compact closure. In cartesian functions even
  one snake forces a constant identity, yet verb application still works.
* Copy/discard are the diagonal and terminal graphs. A multiplication
  respecting both (the bialgebra requirements on that arrow) is exactly
  a total function. Intersection with unit the universe gives the
  quantifier bialgebra. Copying dogs and intersecting one copy with
  barkers works exactly for conservative determiners, e.g. every and some.
* With that copy, the two Frobenius equations and a unit instead force
  equality matching. This joins a head and a relative clause on one
  referent (dogs that chase cats). It cannot be the preceding bialgebra
  multiplication on a nontrivial object.
* Disambiguation by removing readings without mixing alternatives is
  exactly a partial identity in Rel. River selects the shore sense of
  bank and loan selects the financial one. These filters commute, so
  order effects require leaving this fragment. This does not claim
  all ambiguity is noncontextual (cf. Wang et al., arXiv:2107.14589).
-/

open SetRel
noncomputable section
namespace OMA.S_mo_414325
variable {X Y Z : Type*}

def par (R : SetRel X Y) {U V : Type*} (S : SetRel U V) : SetRel (X × U) (Y × V) :=
  {p | p.1.1 ~[R] p.2.1 ∧ p.1.2 ~[S] p.2.2}

def bend (R : SetRel (X × Y) Z) : SetRel X (Y × Z) :=
  {p | (p.1,p.2.1) ~[R] p.2.2}

def Snakes (R : SetRel X Y) (S : SetRel Y X) :=
  (∀ a b, (∃ y, a ~[R] y ∧ y ~[S] b) ↔ a = b) ∧
  (∀ a b, (∃ x, a ~[S] x ∧ x ~[R] b) ↔ a = b)

def Copies (m : SetRel (X × X) X) :=
  (∀ p, ∃ x, p ~[m] x) ∧
  ∀ p u v, (p ~[m] u ∧ u = v) ↔ (p ~[m] u ∧ p ~[m] v)

def Frobenius (m : SetRel (X × X) X) (e : Set X) :=
  (∀ x y, (∃ a ∈ e, (a,x) ~[m] y) ↔ x = y) ∧
  (∀ x y, (∃ a ∈ e, (x,a) ~[m] y) ↔ x = y) ∧
  ∀ x y u v, ((x,y) ~[m] u ∧ u = v ↔ (x,y) ~[m] u ∧ v = y) ∧
    ((x,y) ~[m] u ∧ u = v ↔ x = u ∧ (x,y) ~[m] v)

def matchRel (X : Type*) : SetRel (X × X) X := {p | p.1.1 = p.2 ∧ p.1.2 = p.2}
def meetRel (X : Type*) : SetRel (Set X × Set X) (Set X) :=
  Function.graph (fun p => p.1 ∩ p.2)

def Conservative (Q : Set X → Set X → Prop) :=
  ∀ A B C, A ∩ B = A ∩ C → (Q A B ↔ Q A C)

def Filters (F : Set X → Set X) :=
  (∀ A, F A ⊆ A) ∧ ∀ U : Set (Set X), F (⋃₀ U) = ⋃₀ (F '' U)

theorem main :
    (∀ (X Y U V : Type*) (R : SetRel X Y) (S : SetRel U V),
      par R S ○ Function.graph Prod.swap = Function.graph Prod.swap ○ par S R) ∧
    (∀ (X Y Z W : Type*) (R : SetRel (X × Y) Z) (T : SetRel W X),
      Function.Bijective (bend (X := X) (Y := Y) (Z := Z)) ∧
      bend (par T SetRel.id ○ R) = T ○ bend R) ∧
    (∀ (X Y : Type*) (R : SetRel X Y) (S : SetRel Y X),
      Snakes R S ↔ ∃ e : X ≃ Y, R = Function.graph e ∧ S = Function.graph e.symm) ∧
    (∀ (X Y : Type*) (cup : Unit → X × Y) (cap : Y × X → Unit),
      (∀ x, ((cup ()).1,cap ((cup ()).2,x)) = (x,())) → Subsingleton X) ∧
    (∀ (X : Type*) (m : SetRel (X × X) X),
      (Copies m ↔ ∃! f : X × X → X, Function.graph f = m) ∧
      (∀ e, Frobenius m e ↔ m = matchRel X ∧ e = Set.univ) ∧
      (Copies m → ∀ e, Frobenius m e → Subsingleton X)) ∧
    (∀ (X : Type*), Copies (meetRel X) ∧
      (∀ A B C : Set X, (A ∩ B) ∩ C = A ∩ (B ∩ C) ∧ Set.univ ∩ A = A ∧ A ∩ Set.univ = A) ∧
      (∀ Q : Set X → Set X → Prop, Conservative Q ↔ ∀ A B, Q A B ↔ Q A (A ∩ B)) ∧
      Conservative (fun A B : Set X => A ⊆ B) ∧
      Conservative (fun A B : Set X => (A ∩ B).Nonempty) ∧
      (∀ (A B : Set X) (R : SetRel X X) (z : X),
        (∃ x ∈ A, ∃ y, (∃ b ∈ B, y ~[R] b) ∧ (x,y) ~[matchRel X] z) ↔
          z ∈ A ∧ ∃ b ∈ B, z ~[R] b)) ∧
    (∀ (X : Type*) (F G : Set X → Set X),
      (Filters F ↔ ∃! C : Set X, ∀ A, F A = A ∩ C) ∧
      (Filters F → Filters G → ∀ A, F (F A) = F A ∧ F (G A) = G (F A))) := by
  sorry

end OMA.S_mo_414325
