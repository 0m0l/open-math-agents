import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Pointwise sign of the hyperkähler Θ₂ curvature contraction

Source: https://arxiv.org/abs/2112.11617
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

Section 4 proposes a pointwise explanation for the k = 2 sign in
Conjecture 4. We state the algebraic nonpositivity suggested by the
experiments on symmetric curvature tensors with the quaternionic
reality condition. The weak inequality includes the zero tensor.
-/

open scoped BigOperators

namespace OMA.S_arxiv_2112_11617

abbrev Index (n : ℕ) := Fin n × Bool

abbrev Curvature (n : ℕ) := (Fin 4 → Index n) → ℂ

/-- Swap the two complex basis vectors in a quaternionic coordinate. -/
def partner {n : ℕ} (a : Index n) : Index n := (a.1, !a.2)

/-- The coefficient of the quaternionic anti-linear structure on a basis vector. -/
def sign {n : ℕ} (a : Index n) : ℂ := if a.2 then -1 else 1

/-- The symplectic pairing in the quaternionic basis. -/
def epsilon {n : ℕ} (a b : Index n) : ℂ :=
  if b = partner a then sign a else 0

/-- The alternating contraction pairing four free indices. -/
noncomputable def epsilonFour {n : ℕ} (a b c d : Index n) : ℂ :=
  epsilon a b * epsilon c d + epsilon a c * epsilon d b + epsilon a d * epsilon b c

/-- The tensor obtained by joining two curvature tensors along two edges. -/
noncomputable def paired {n : ℕ} (Ω : Curvature n) (i j k l : Index n) : ℂ :=
  ∑ a : Index n, ∑ b : Index n,
    Ω ![a, b, i, j] * Ω ![partner a, partner b, k, l] * sign a * sign b

/-- The scalar contraction of the Θ₂ graph including its alternating closure. -/
noncomputable def thetaTwo {n : ℕ} (Ω : Curvature n) : ℂ :=
  ∑ a : Fin 8 → Index n,
    paired Ω (a 0) (a 1) (a 2) (a 3) * paired Ω (a 4) (a 5) (a 6) (a 7) *
      epsilon (a 0) (a 4) * epsilon (a 6) (a 2) * epsilonFour (a 1) (a 3) (a 5) (a 7)

/-- The Θ₂ curvature contraction is nonpositive on the quaternionic real form. -/
theorem main :
    ∀ (n : ℕ), 2 ≤ n →
      ∀ Ω : Curvature n,
        (∀ (a : Fin 4 → Index n) (σ : Equiv.Perm (Fin 4)), Ω (a ∘ σ) = Ω a) →
        (∀ a, star (Ω a) = (∏ i : Fin 4, sign (a i)) * Ω (partner ∘ a)) →
        (thetaTwo Ω).re ≤ 0 := by
  sorry

end OMA.S_arxiv_2112_11617
