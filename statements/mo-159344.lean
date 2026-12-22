import Mathlib
/-! # Proofs about Forbidden Minors
https://mathoverflow.net/questions/159344

General test for a minimal excluded minor: it suffices to check the immediate
reductions (vertex deletion, edge deletion and edge contraction). Graphs may
be represented on different finite vertex types, and classes respect relabeling.
-/
namespace OMA.S_mo_159344
structure Graph where
  V : Type
  fin : Finite V
  G : SimpleGraph V

def Same (A B : Graph) := Nonempty (A.G ≃g B.G)

inductive Step : Graph → Graph → Prop where
  | vertex (A B : Graph) (v : A.V) (e : B.V ≃ {x : A.V // x ≠ v})
      (h : ∀ x y, B.G.Adj x y ↔ A.G.Adj (e x) (e y)) : Step A B
  | edge (A B : Graph) (u v : A.V) (a : A.G.Adj u v) (e : B.V ≃ A.V)
      (h : ∀ x y, B.G.Adj x y ↔ A.G.Adj (e x) (e y) ∧ ¬(e x = u ∧ e y = v) ∧ ¬(e x = v ∧ e y = u)) : Step A B
  | contract (A B : Graph) (u v : A.V) (a : A.G.Adj u v) (f : A.V → B.V)
      (surj : Function.Surjective f)
      (fiber : ∀ x y, f x = f y ↔ x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u))
      (h : ∀ p q, B.G.Adj p q ↔ p ≠ q ∧ ∃ x y, f x = p ∧ f y = q ∧ A.G.Adj x y) : Step A B

/-- A positive sequence of proper reductions, allowing relabeling at every step. -/
def ProperMinor (B A : Graph) := Relation.TransGen Step A B

theorem main : ∀ (C : Graph → Prop), (∀ A B, Same A B → C A → C B) →
    (∀ A B, Step A B → C A → C B) → ∀ F,
    (¬ C F ∧ ∀ M, ProperMinor M F → C M) ↔
    (¬ C F ∧ ∀ M, Step F M → C M) := by sorry
end OMA.S_mo_159344
