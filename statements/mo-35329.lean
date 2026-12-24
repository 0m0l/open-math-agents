import Mathlib

/-!
# Symmetric (extended) Haagerup tensor product
Source: Matthew Daws, https://mathoverflow.net/questions/35329

Question (quoted): Can I find a "symmetric" expression for $\tau$, similar to that above
(surely it is too much to hope that, say, also $\sum_i x_i^*x_i$ and $\sum_i y_iy_i^*$ converge,
but is there something a little weaker?)

Yes. Write M = E*, E = M_*, and fix any faithful normal representation on H.
Write π(v,u) for the normal functional a ↦ ⟪v,au⟫. The only property of this
representation needed is that its unit vector coefficients norm E*. Thus the
result below works for any such norming family. A tensor τ is specified by
its values T(f,g) = (f ⊗ g)(τ) on pairs of normal functionals.

For one family x, the estimate row π x C expresses ∑ᵢ xᵢ xᵢ* ≤ C I.
It tests ∑ᵢ ‖xᵢ* v‖² ≤ C on unit v by finite orthonormal systems.
Replacing π by flip π gives ∑ᵢ xᵢ* xᵢ ≤ C I. These are exactly the quadratic
form criteria for bounded σ-weak convergence of increasing positive sums.
The first expansion has row, column control. The second has column, row
control and is the expansion of the flip with factors interchanged. C may be
the maximum of the four original bounds. The two input expansions need
only agree on pairs of normal functionals.

For each new family the symmetric estimate is the same in both directions.
For any two finite orthonormal systems uⱼ and vₖ the nonnegative matrix
(∑ᵢ |⟪vₖ,xᵢ uⱼ⟫|²)ⱼₖ has ℓ² operator norm at most C. In particular,
compressing the inputs or outputs to any r-dimensional subspace gives a
square bound C√r in place of C. A uniform row and column square bound C
would imply the displayed matrix estimate by the Schur test.

The new expansion is symmetric in its estimates, with no claim that it
retains either original full square bound. The expansion converges σ-weakly.
As well as testing all pairs f,g, we bound absolute sums for every pair of
finite Schmidt decompositions with weights s and t. These test the spatial operator norm of partial sums on
a dense subspace. Uniformly bounded convergence on elementary coefficients
therefore gives σ-weak convergence. In the flip-invariant case a single
family works in both slots.

Credit: @mjkang-estrella
-/

open scoped InnerProductSpace
noncomputable section
namespace OMA.S_mo_35329

universe u v w w'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι : Type*}

abbrev Factor (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] := E →L[ℂ] ℂ

def normsDual (π : H → H → E) : Prop :=
  ∀ (a : Factor E) (c : ℝ), 0 ≤ c →
    (∀ v u, ‖v‖ = 1 → ‖u‖ = 1 → ‖a (π v u)‖ ≤ c) → ‖a‖ ≤ c

def row (π : H → H → E) (x : ι → Factor E) (C : ℝ) : Prop :=
  ∀ {m : ℕ} (u : Fin m → H), Orthonormal ℂ u → ∀ v, ‖v‖ = 1 → ∀ F : Finset ι,
    ∑ j, ∑ i ∈ F, ‖x i (π v (u j))‖ ^ 2 ≤ C

def represents (T : E → E → ℂ) (x y : ι → Factor E) : Prop :=
  ∀ f g, HasSum (fun i => x i f * y i g) (T f g)

def symmetric (π : H → H → E) (x : ι → Factor E) (C : ℝ) : Prop :=
  ∀ {m n : ℕ} (u : Fin m → H) (v : Fin n → H), Orthonormal ℂ u → Orthonormal ℂ v →
    ∀ (s : Fin m → ℝ) (t : Fin n → ℝ) (F : Finset ι),
    (∑ j, ∑ k, |s j| * |t k| * ∑ i ∈ F, ‖x i (π (v k) (u j))‖ ^ 2) ^ 2 ≤
      C ^ 2 * (∑ j, s j ^ 2) * (∑ k, t k ^ 2)

def spatial (π : H → H → E) (x y : ι → Factor E) (C : ℝ) : Prop :=
  ∀ {m n : ℕ} (u u' : Fin m → H) (v v' : Fin n → H),
    Orthonormal ℂ u → Orthonormal ℂ u' → Orthonormal ℂ v → Orthonormal ℂ v' →
    ∀ (s : Fin m → ℝ) (t : Fin n → ℝ) (F : Finset ι),
    (∑ j, ∑ k, |s j| * |t k| * ∑ i ∈ F,
      ‖x i (π (v k) (u j))‖ * ‖y i (π (v' k) (u' j))‖) ^ 2 ≤
      C ^ 2 * (∑ j, s j ^ 2) * (∑ k, t k ^ 2)

theorem main : ∀ (π : H → H → E) (hπ : normsDual π) (T : E → E → ℂ)
    (C : ℝ) (hC : 0 ≤ C) {ι : Type w} {κ : Type w'}
    (x y : ι → Factor E) (z w : κ → Factor E)
    (h₀ : represents T x y) (hx : row π x C) (hy : row (flip π) y C)
    (h₁ : represents T z w) (hz : row (flip π) z C) (hw : row π w C),
    (∃ (I : Type (max w w')) (a b : I → Factor E),
      represents T a b ∧ symmetric π a C ∧ symmetric π b C ∧ spatial π a b C) ∧
    ((∀ f g, T f g = T g f) → ∃ (I : Type (max w w')) (a : I → Factor E),
      represents T a a ∧ symmetric π a C ∧ spatial π a a C) := by
  sorry

end OMA.S_mo_35329
