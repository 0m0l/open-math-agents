import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Real.Basic

/-!
# Lower bound on the first eigenvalue of the Lichnerowicz Laplacian on positive Einstein manifolds

Source: https://mathoverflow.net/questions/406530
Credit: @yhay81

For an `n`-dimensional positive Einstein manifold `(M^n, g)` with `Ric = (n - 1) g`,
the question asks for a lower bound `λ ≥ C(n)` on the first eigenvalue `λ` of the
Lichnerowicz Laplacian
`Δ_L h_{ij} = Δ h_{ij} + 2 Rm_{ikjl} h_{kl} - 2(n - 1) h_{ij}`
acting on transverse-traceless symmetric `2`-tensors `h` (where `Δ = ∇^* ∇` is the
nonnegative rough Laplacian).

We formalize the curvature-action and Rayleigh-quotient eigenvalue lower bounds:
1. **Constant sectional curvature `+1` (`Rm_{ikjl} = δ_{ij} δ_{kl} - δ_{il} δ_{jk}`):**
   - Its Ricci contraction satisfies `∑_k Rm_{ikjk} = (n - 1) δ_{ij}` (Einstein with
     `Ric = (n - 1) g`).
   - On any traceless symmetric `2`-tensor `h`, `Rm(h) = -h`, so
     `Δ_L h = Δ h - 2 n h`.
   - Consequently, whenever `⟨Δ h, h⟩ ≥ 0` and `h ≠ 0`, any eigenvalue `λ` of `Δ_L`
     satisfies `λ ≥ -2 n`.
2. **General positive Einstein manifolds with bounded curvature operator:**
   If `⟨Δ h, h⟩ ≥ 0` and `⟨Rm(h), h⟩ ≥ -κ ‖h‖^2`, then `⟨Δ_L h, h⟩ ≥ -(2(n - 1) + 2κ) ‖h‖^2`,
   so every eigenvalue `λ` of `Δ_L` on nonzero `h` satisfies `λ ≥ -(2(n - 1) + 2κ)`.
-/

namespace OMA.S_mo_406530

/-- Constant-curvature `+1` Riemann tensor `Rm_{ikjl} = δ_{ij} δ_{kl} - δ_{il} δ_{jk}`
in an orthonormal frame on `ℝ^n`. -/
def rmConst {n : ℕ} (i k j l : Fin n) : ℝ :=
  (if i = j then 1 else 0) * (if k = l then 1 else 0) -
    (if i = l then 1 else 0) * (if j = k then 1 else 0)

/-- Curvature endomorphism action `(Rm(h))_{ij} = ∑_{k, l} Rm_{ikjl} h_{kl}` on `2`-tensors. -/
def rmAction {n : ℕ} (Rm : Fin n → Fin n → Fin n → Fin n → ℝ)
    (h : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ k : Fin n, ∑ l : Fin n, Rm i k j l * h k l

/-- Pointwise Frobenius inner product `⟨A, B⟩ = ∑_{i, j} A_{ij} B_{ij}` of `2`-tensors. -/
def tensorInner {n : ℕ} (A B : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, A i j * B i j

/-- Pointwise Lichnerowicz operator `Δ_L h = Δh + 2 Rm(h) - 2(n - 1) h` on a positive
Einstein manifold with `Ric = (n - 1) g`. -/
def lichnerowiczOp {n : ℕ} (Rm : Fin n → Fin n → Fin n → Fin n → ℝ)
    (roughLap h : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  roughLap i j + 2 * rmAction Rm h i j - 2 * ((n : ℝ) - 1) * h i j

theorem main :
    (∀ (n : ℕ) (i j : Fin n),
      ∑ k : Fin n, rmConst i k j k = if i = j then (n : ℝ) - 1 else 0) ∧
    (∀ (n : ℕ) (h : Fin n → Fin n → ℝ),
      (∀ i j : Fin n, h j i = h i j) →
      (∑ k : Fin n, h k k = 0) →
      ∀ i j : Fin n, rmAction rmConst h i j = -h i j) ∧
    (∀ (n : ℕ) (roughLap h : Fin n → Fin n → ℝ) (lam : ℝ),
      (∀ i j : Fin n, h j i = h i j) →
      (∑ k : Fin n, h k k = 0) →
      0 ≤ tensorInner roughLap h →
      0 < tensorInner h h →
      (∀ i j : Fin n, lichnerowiczOp rmConst roughLap h i j = lam * h i j) →
      -(2 * (n : ℝ)) ≤ lam) ∧
    (∀ (n : ℕ) (Rm : Fin n → Fin n → Fin n → Fin n → ℝ)
      (roughLap h : Fin n → Fin n → ℝ) (κ lam : ℝ),
      0 ≤ tensorInner roughLap h →
      -κ * tensorInner h h ≤ tensorInner (rmAction Rm h) h →
      0 < tensorInner h h →
      (∀ i j : Fin n, lichnerowiczOp Rm roughLap h i j = lam * h i j) →
      -(2 * ((n : ℝ) - 1) + 2 * κ) ≤ lam) := by
  sorry

end OMA.S_mo_406530
