import Mathlib

/-! Fundamental theorem of coalgebras? https://mathoverflow.net/questions/90583
The discrete-group example of Van Daele's algebraic quantum groups: finitely
supported complex functions on the additive group of integers, with pointwise
product and multiplier coproduct given by pullback along addition. The point
mass at zero cannot belong to any ordinary subcoalgebra, even without a
dimension bound. A tensor in the algebraic tensor square of a subspace is a
finite sum of pure tensors from that subspace. -/
namespace OMA.S_mo_90583

abbrev A := ℤ →₀ ℂ

def delta (f : A) (i j : ℤ) : ℂ := f (i + j)

def Closed (S : Submodule ℂ A) : Prop := ∀ f ∈ S, ∃ (n : ℕ) (a b : Fin n → S),
  ∀ i j : ℤ, delta f i j = ∑ k, (a k).val i * (b k).val j

theorem main : ¬ ∃ S : Submodule ℂ A, Finsupp.single (0 : ℤ) (1 : ℂ) ∈ S ∧
    FiniteDimensional ℂ S ∧ Closed S := by sorry
end OMA.S_mo_90583
