import Mathlib
/-! # Smooth topos as generalized smooth space
https://mathoverflow.net/questions/222438

A structural distinction is the subobject classifier: a smooth topos has one by virtue of being a topos, while the category of diffeological spaces does not. Here diffeologies are presented using whole Euclidean domains and their locality axiom, and the classifier is expressed by its pullback test: a smooth map into the codomain of a mono factors through it exactly when the composite with its characteristic map is constantly true. Smooth injections are monomorphisms, so the displayed property is necessary for a classifier.
-/
namespace OMA.S_mo_222438
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
structure Dif (X : Type) where
  plot : ∀ {n : ℕ}, (E n → X) → Prop
  const : ∀ (n : ℕ) (x : X), plot (fun _ : E n => x)
  comp : ∀ {n m} {p : E n → X} {g : E m → E n}, plot p → ContDiff ℝ ⊤ g → plot (p ∘ g)
  local' : ∀ {n} {p : E n → X}, (∀ x, ∃ q : E n → X, plot q ∧ p =ᶠ[nhds x] q) → plot p
def Smooth {X Y : Type} (A : Dif X) (B : Dif Y) (f : X → Y) := ∀ {n} (p : E n → X), A.plot p → B.plot (f ∘ p)
theorem main : ¬ ∃ (Ω : Type) (O : Dif Ω) (t : Ω), ∀ (X Y : Type) (A : Dif X) (B : Dif Y) (i : X → Y), Smooth A B i → Function.Injective i → ∃ c : Y → Ω, Smooth B O c ∧ ∀ (Z : Type) (D : Dif Z) (f : Z → Y), Smooth D B f → ((∃ g : Z → X, Smooth D A g ∧ i ∘ g = f) ↔ ∀ z, c (f z) = t) := by sorry
end OMA.S_mo_222438
