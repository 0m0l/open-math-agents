import Mathlib

/-!
# A limit ultrapower which is not an iterated ultrapower

Source: https://mathoverflow.net/questions/347989
Isaac, MathOverflow, CC BY-SA 4.0.

Use the structure with sorts ℕ and Aux, naming all binary relations
within and between the two sorts. These sorts can equally be tagged
by two unary predicates on their disjoint union. We work directly on
representatives, with equality modulo the respective ultrafilters.

On the limit side one keeps the functions of x and a finite initial
segment of the entries of t. These form the directed union of ordinary
ultrapowers by the pushforwards under the finite observation maps.
Pullback along truncation gives the transition embeddings.

On the iterated side one keeps the functions of finitely many
coordinates. W records the finite Fubini products on cylinders.
Splitting at each coordinate expresses precisely the Fubini rule,
with earlier coordinates on the outside. Such a W can be obtained
by extending the consistent cylinder filter. Conversely the splitting
rule recursively determines each finite marginal. Values of W away
from cylinders do not enter the isomorphism condition.

We use a variant of Kunen's independent linked families construction
of weak P-points. See J. van Mill, Weak P-points in compact F-spaces,
Topology Proceedings 4 (1979), 609-628.
-/

namespace OMA.S_mo_347989

open Filter

abbrev Aux := (ℕ → ℕ) × Ultrafilter ℕ
abbrev Sample := Σ x : ℕ, Fin x → Fin x

def entry (i : ℕ) (s : Sample) : ℕ :=
  if h : i < s.1 then (s.2 ⟨i,h⟩).val else 0

def Uses {α : Type} (k : ℕ) (f : Sample → α) : Prop :=
  ∀ s t, s.1 = t.1 → (∀ i < k, entry i s = entry i t) → f s = f t

def Short {α : Type} (f : Sample → α) : Prop := ∃ k, Uses k f

variable {J : Type} [LinearOrder J] {I : J → Type}

abbrev Space (I : J → Type) := ∀ j, I j

def On {α : Type} (s : Finset J) (f : Space I → α) : Prop :=
  ∀ a b, (∀ j ∈ s, a j = b j) → f a = f b

def Cylinder {α : Type} (f : Space I → α) : Prop := ∃ s, On s f

def splice (j : J) (a : Space I) (v : I j) (b : Space I) : Space I :=
  fun i => if h : j = i then h ▸ v else if i < j then a i else b i

def Fubini (U : ∀ j, Ultrafilter (I j)) (W : Ultrafilter (Space I)) : Prop :=
  ∀ j, ∀ p : Space I → Prop, Cylinder p →
    ((∀ᶠ z in (W : Filter (Space I)), p z) ↔
      ∀ᶠ a in (W : Filter (Space I)), ∀ᶠ v in (U j : Filter (I j)),
        ∀ᶠ b in (W : Filter (Space I)), p (splice j a v b))

def MatchRel {α β : Type} (W : Ultrafilter (Space I)) (D : Ultrafilter Sample)
    (F : (Space I → α) → Sample → α) (G : (Space I → β) → Sample → β) : Prop :=
  ∀ f g, Cylinder f → Cylinder g → ∀ r : α → β → Prop,
    ((∀ᶠ a in (W : Filter (Space I)), r (f a) (g a)) ↔
      ∀ᶠ t in (D : Filter Sample), r (F f t) (G g t))

def Onto {α : Type} (D : Ultrafilter Sample) (F : (Space I → α) → Sample → α) : Prop :=
  (∀ f, Cylinder f → Short (F f)) ∧
  ∀ h, Short h → ∃ f, Cylinder f ∧ ∀ᶠ t in (D : Filter Sample), F f t = h t

/-- Preservation of all binary relations includes preservation and
reflection of equality, hence the induced maps on classes are injective. -/
def Iso (W : Ultrafilter (Space I)) (D : Ultrafilter Sample) : Prop :=
  ∃ (F : (Space I → ℕ) → Sample → ℕ) (G : (Space I → Aux) → Sample → Aux),
    Onto D F ∧ Onto D G ∧ MatchRel W D F F ∧ MatchRel W D G G ∧ MatchRel W D G F

theorem main : ∃ D : Ultrafilter Sample,
    ∀ (J : Type) [LinearOrder J] (I : J → Type) (U : ∀ j, Ultrafilter (I j))
      (W : Ultrafilter (Space I)), Fubini U W → ¬ Iso W D := by
  sorry

end OMA.S_mo_347989
