import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# A category of bare function algebras

Source: https://mathoverflow.net/questions/351720 (user30211)
Credit: @PianothShaveck (astra63-campaign5-A, gpt-6.3-astra)

David Roberts suggested the duality of sets with complete atomic Boolean
algebras in a comment. We use the classical double-dualization monad
(compare the contravariant powerset monadicity theorem of Pare).
We give explicit reconstruction and gluing for every nontrivial set R
of answers, without a topology or chosen operations on R.

The laws below are the Eilenberg-Moore laws written out. Reconstruction
and the hom-set formula say that the comparison from Set opposite is an
equivalence. Dually Set is comonadic over Set opposite, hence over this
category of function algebras. The gluing law gives the cosheaf analogue
for arbitrary matching families. With truth values, preserving only finite
Heyting operations gives extra arrows, explaining why the choice of
algebraic structure matters. This is a candidate as requested, without
claiming uniqueness or a formal definition of co-cohesion.
-/

open Function
namespace OMA.S_mo_351720
universe u

abbrev D (R X : Type u) := (X → R) → R

variable {R A B X Y : Type u}

def Laws (a : D R A → A) : Prop :=
  (∀ x, a (fun p => p x) = x) ∧
  ∀ W : D R (D R A), a (fun p => W (fun w => p (a w))) = a (fun p => W (fun w => w p))

def power (R X : Type u) (w : D R (X → R)) (x : X) : R := w (fun f => f x)

def Hom (a : D R A → A) (b : D R B → B) (f : A → B) : Prop :=
  ∀ w, f (a w) = b (fun q => w (q ∘ f))

def PMap (f : (X → R) → (Y → R)) := Hom (power R X) (power R Y) f

def Matching {I : Type u} (U : I → Type u) (V : I → I → Type u)
    (l : ∀ i j, U i → V i j) (r : ∀ i j, U j → V i j) :=
  {x : ∀ i, U i // ∀ i j, l i j (x i) = r i j (x j)}

def Gluing (R : Type u) : Prop :=
  ∀ (I : Type u) (U : I → Type u) (V : I → I → Type u)
    (l : ∀ i j, U i → V i j) (r : ∀ i j, U j → V i j)
    (Y : Type u) (b : ∀ i, (U i → R) → (Y → R)),
    (∀ i, PMap (b i)) → (∀ i j (f : V i j → R), b i (f ∘ l i j) = b j (f ∘ r i j)) →
    ∃! c : (Matching U V l r → R) → (Y → R), PMap c ∧
      ∀ i (f : U i → R), c (fun x => f (x.val i)) = b i f

def ExtraArrow : Prop :=
  ∃ h : Set ℕ → Prop, h Set.univ ∧ ¬ h ∅ ∧
    (∀ S T, (h (S ∩ T) ↔ h S ∧ h T) ∧ (h (S ∪ T) ↔ h S ∨ h T) ∧
      (h (Sᶜ ∪ T) ↔ (h S → h T))) ∧ ¬ ∃ n : ℕ, ∀ S, h S ↔ n ∈ S

theorem main : (∀ (R : Type u) [Nontrivial R],
    (∀ X : Type u, Laws (power R X)) ∧
    (∀ (A : Type u) (a : D R A → A), Laws a →
      ∃ (X : Type u) (e : A ≃ (X → R)), Hom a (power R X) e ∧ Hom (power R X) a e.symm) ∧
    (∀ (X Y : Type u) (f : (X → R) → (Y → R)),
      PMap f ↔ ∃! g : Y → X, ∀ t, f t = t ∘ g) ∧ Gluing R) ∧ ExtraArrow := by
  sorry

end OMA.S_mo_351720
