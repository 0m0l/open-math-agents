import Mathlib

/-!
# Classifying algebras of convolution

Source: https://mathoverflow.net/questions/269147 (Bazin)
Credit: @samuelkahessay

We classify complex linear subalgebras as embedded subalgebras. No unit or
topological closedness is required. Use the Fourier realization of L¹, and
for compactly supported distributions the Fourier–Laplace realization by
entire functions of polynomial growth times exp(R ‖Im z‖). This is the
Paley–Wiener–Schwartz description of E′ (see https://math.mit.edu/~rbm/Problems4.pdf).
On both sides convolution is pointwise multiplication in these coordinates.
For L¹ we also prove faithfulness modulo almost-everywhere equality and
compatibility with convolution. For E′ we take the standard Paley–Wiener
model as the definition, without reproving the representation theorem.

Choose a well-ordered Hamel basis of the ambient space of functions. Linear
operators are specified by their values on its basis vectors. Our parameters
are projections satisfying a normalization rule and equations on pairs of
basis vectors. Taking the range is a bijection, and composition detects
inclusion. This algebraic parametrization is noncomputable. To give more
explicit information, we list all finite-dimensional cases in positive
dimension and show that all other cases contain independent positive powers.
In the distribution model the line of constants represents multiples of δ₀.
-/

namespace OMA.S_mo_269147

open Module Set MeasureTheory FourierTransform
noncomputable section

abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Cn (n : ℕ) := Fin n → ℂ

def lOne (n : ℕ) : Set (Rn n → ℂ) :=
  {F | ∃ f : Rn n → ℂ, Integrable f ∧ 𝓕 f = F}

def compactDist (n : ℕ) : Set (Cn n → ℂ) :=
  {F | Differentiable ℂ F ∧ ∃ (C R : ℝ) (k : ℕ), 0 < C ∧ 0 ≤ R ∧
    ∀ z, ‖F z‖ ≤ C * (1 + ‖z‖)^k * Real.exp (R * ‖fun i => (z i).im‖)}

variable {X : Type}

def algebras (A : Set (X → ℂ)) : Set (Submodule ℂ (X → ℂ)) :=
  {S | (∀ f ∈ S, f ∈ A) ∧ (∀ f ∈ S, ∀ g ∈ S, f * g ∈ S)}

/-- With b well-ordered, these are the indices first adding a new direction
modulo S. They determine a canonical complement of S relative to b. -/
def fresh {ι : Type} [LinearOrder ι] (b : Basis ι ℂ (X → ℂ))
    (S : Submodule ℂ (X → ℂ)) : Set ι :=
  {i | b i ∉ S ⊔ Submodule.span ℂ (b '' Iio i)}

def parameters {ι : Type} [LinearOrder ι] (b : Basis ι ℂ (X → ℂ))
    (A : Set (X → ℂ)) : Set (Module.End ℂ (X → ℂ)) :=
  {P | (∀ v, P v ∈ A) ∧ (∀ i, P (P (b i)) = P (b i)) ∧
    (∀ i ∈ fresh b (LinearMap.range P), P (b i) = 0) ∧
    (∀ i j, P (P (b i) * P (b j)) = P (b i) * P (b j))}

def classified (A : Set (X → ℂ)) : Prop :=
  ∀ {ι : Type} [LinearOrder ι] [WellFoundedLT ι] (b : Basis ι ℂ (X → ℂ)),
    Set.BijOn (fun P : Module.End ℂ (X → ℂ) => LinearMap.range P)
      (parameters b A) (algebras A) ∧
    ∀ P ∈ parameters b A, ∀ Q ∈ parameters b A,
      LinearMap.range P ≤ LinearMap.range Q ↔ Q.comp P = P

def freePowers (f : X → ℂ) : Prop :=
  LinearIndependent ℂ (fun m : ℕ => f ^ (m+1))

theorem main :
    (∀ n : ℕ, classified (lOne n) ∧ classified (compactDist n)) ∧
    (∀ n : ℕ, ∀ f g : Rn n → ℂ, Integrable f → Integrable g →
      (𝓕 f = 𝓕 g ↔ f =ᵐ[volume] g) ∧
      Integrable (convolution f g (ContinuousLinearMap.mul ℂ ℂ) volume) ∧
      𝓕 (convolution f g (ContinuousLinearMap.mul ℂ ℂ) volume) = 𝓕 f * 𝓕 g) ∧
    (∀ n : ℕ, ∀ f ∈ compactDist n, ∀ g ∈ compactDist n, f * g ∈ compactDist n) ∧
    (∀ n : ℕ, 0 < n → ∀ S : Submodule ℂ (Rn n → ℂ),
      (S ∈ algebras (lOne n) ∧ FiniteDimensional ℂ S) ↔ S = ⊥) ∧
    (∀ n : ℕ, ∀ S : Submodule ℂ (Cn n → ℂ),
      (S ∈ algebras (compactDist n) ∧ FiniteDimensional ℂ S) ↔
        S = ⊥ ∨ S = Submodule.span ℂ {(1 : Cn n → ℂ)}) ∧
    (∀ n : ℕ, 0 < n → ∀ f ∈ lOne n, f ≠ 0 → freePowers f) ∧
    (∀ n : ℕ, ∀ f ∈ compactDist n, (∃ x y, f x ≠ f y) → freePowers f) := by
  sorry

end
end OMA.S_mo_269147
