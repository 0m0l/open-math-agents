import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Hodge star on the product of two pseudo-Riemannian manifolds

Source: https://mathoverflow.net/questions/82866
Credit: @indexasuna

The question asks whether for two oriented pseudo-Riemannian manifolds `S` and `N`,
the Hodge star operator satisfies
`★_{S × N} (θ ∧ ω) = (★_S θ) ∧ (★_N ω)`
for forms `θ` on `S` and `ω` on `N`.

We formalize this for flat oriented pseudo-Riemannian manifolds `ℝ^m` and `ℝ^n` equipped with
diagonal metric signatures `σ_S : Fin m → ℝ` and `σ_N : Fin n → ℝ` (with entries `±1`), where
differential forms at a point are represented by their coefficients in the standard orthonormal
exterior basis indexed by `Finset (Fin d)`. The Hodge star on `(ℝ^d, σ)` is given by
`★_σ (e_I) = (-1)^{inv(I, Iᶜ)} (∏_{i ∈ I} σ_i) e_{Iᶜ}`, matching `e_I ∧ ★_σ e_I = ⟨e_I, e_I⟩ vol`.
The question is stated in the positive direction; the answer is negative due to the Koszul sign
`(-1)^{q(m - p)}` (already failing for `S = N = ℝ¹`, `θ = 1`, `ω = dy`).
-/

namespace OMA.S_mo_82866

/-- Number of inversions between two index sets `A` and `B` in `Fin d`, giving the sign
of `e_A ∧ e_B = (-1)^(invCount A B) e_{A ∪ B}` for disjoint `A, B`. -/
def invCount {d : ℕ} (A B : Finset (Fin d)) : ℕ :=
  ((A ×ˢ B).filter (fun p => p.2 < p.1)).card

/-- A diagonal pseudo-Riemannian metric signature on `ℝ^d`. -/
def IsSignature {d : ℕ} (σ : Fin d → ℝ) : Prop :=
  ∀ i : Fin d, σ i = 1 ∨ σ i = -1

/-- The Hodge star operator on exterior forms of `(ℝ^d, σ)`, represented by coefficients
in the standard basis `{e_I : I ⊆ Fin d}`. -/
def hodgeStar {d : ℕ} (σ : Fin d → ℝ) (α : Finset (Fin d) → ℝ) : Finset (Fin d) → ℝ :=
  fun K => (-1 : ℝ) ^ invCount Kᶜ K * (∏ i ∈ Kᶜ, σ i) * α Kᶜ

/-- Left projection of a multi-index in `Fin (m + n)` to `Fin m`. -/
def leftPart {m n : ℕ} (K : Finset (Fin (m + n))) : Finset (Fin m) :=
  Finset.univ.filter (fun i : Fin m => Fin.castAdd n i ∈ K)

/-- Right projection of a multi-index in `Fin (m + n)` to `Fin n`. -/
def rightPart {m n : ℕ} (K : Finset (Fin (m + n))) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n => Fin.natAdd m j ∈ K)

/-- Exterior product `π_S^* θ ∧ π_N^* ω` of a form `θ` on `ℝ^m` and a form `ω` on `ℝ^n`
in the product orientation of `ℝ^m × ℝ^n ≅ ℝ^{m + n}`. -/
def prodWedge {m n : ℕ} (θ : Finset (Fin m) → ℝ) (ω : Finset (Fin n) → ℝ) :
    Finset (Fin (m + n)) → ℝ :=
  fun K => θ (leftPart K) * ω (rightPart K)

/-- A form `α` on `ℝ^d` is homogeneous of degree `p`. -/
def IsHomogeneous {d : ℕ} (p : ℕ) (α : Finset (Fin d) → ℝ) : Prop :=
  ∀ I : Finset (Fin d), I.card ≠ p → α I = 0

/-- The positive claim asked by MO 82866: whether `★_{S × N} (θ ∧ ω) = (★_S θ) ∧ (★_N ω)`
holds for all oriented flat pseudo-Riemannian manifolds `S = (ℝ^m, σ_S)`, `N = (ℝ^n, σ_N)`
and all homogeneous forms `θ`, `ω`. -/
theorem main :
    ∀ (m n p q : ℕ) (σS : Fin m → ℝ) (σN : Fin n → ℝ)
      (θ : Finset (Fin m) → ℝ) (ω : Finset (Fin n) → ℝ),
      IsSignature σS → IsSignature σN →
      IsHomogeneous p θ → IsHomogeneous q ω →
      hodgeStar (Fin.append σS σN) (prodWedge θ ω) =
        prodWedge (hodgeStar σS θ) (hodgeStar σN ω) := by
  sorry

end OMA.S_mo_82866
