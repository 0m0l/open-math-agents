import Mathlib
/-! # Automorphism group of a structure without the SAP
https://mathoverflow.net/questions/239285 -/
namespace OMA.S_mo_239285
abbrev X := ℕ × Bool
structure Presentation where
  R : (n : ℕ) → ℕ → (Fin n → ℕ) → Prop

def Pres (M : Presentation) (A : Set ℕ) (f : ℕ → ℕ) :=
  Set.InjOn f A ∧ ∀ n i (t : Fin n → ℕ), (∀ j, t j ∈ A) → (M.R n i (f ∘ t) ↔ M.R n i t)

def aut (M : Presentation) : Subgroup (Equiv.Perm ℕ) where
  carrier := {g | ∀ n i (t : Fin n → ℕ), M.R n i (g ∘ t) ↔ M.R n i t}
  one_mem' := by simp
  mul_mem' := by intro a b ha hb n i t; exact (ha n i (b ∘ t)).trans (hb n i t)
  inv_mem' := by intro a ha n i t; simpa [Function.comp_def] using (ha n i (a.symm ∘ t)).symm

def Homogeneous (M : Presentation) := ∀ (A : Finset ℕ) f, Pres M A f → ∃ g : aut M, ∀ x ∈ A, g.val x = f x

/-- Two finite induced substructures can be embedded in the limit agreeing on the base and otherwise disjoint. Homogeneity transports arbitrary base embeddings to inclusions. -/
def Strong (M : Presentation) := ∀ (A B C : Finset ℕ), A ⊆ B → A ⊆ C → ∃ f h : ℕ → ℕ, Pres M B f ∧ Pres M C h ∧ (∀ x ∈ A, f x = h x) ∧ ∀ x ∈ B, ∀ y ∈ C, f x = h y → x ∈ A

/-- Closedness in the finite-agreement topology. -/
def ClosedPerm (G : Subgroup (Equiv.Perm X)) := ∀ p : Equiv.Perm X, (∀ A : Finset X, ∃ g : G, ∀ x ∈ A, g.val x = p x) → p ∈ G

/-- No basic identity neighborhood has compact closure: some discrete coordinate image is infinite. -/
def Unbounded (G : Subgroup (Equiv.Perm X)) := ∀ A : Finset X, ∃ x : X, Set.Infinite {y | ∃ g : G, (∀ a ∈ A, g.val a = a) ∧ g.val x = y}

theorem main : ∃ G : Subgroup (Equiv.Perm X), ClosedPerm G ∧ Unbounded G ∧ ∀ M : Presentation, Homogeneous M → Strong M → ¬ Nonempty (G ≃* aut M) := by sorry
end OMA.S_mo_239285
