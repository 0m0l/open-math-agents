import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Data.Finset.Basic

/-!
MathOverflow 149658: Space of differential operators.
https://mathoverflow.net/questions/149658

Characterizes smooth 1-parameter families of linear differential operators
`t ↦ L_t ∈ Diff(A, B)` as the distinguished subspace of differential operators
`L ∈ Diff(p^* A, p^* B)` on `M × ℝ` that are of order 0 in the `t`-direction
(equivalently, commute with multiplication by every smooth function `φ(t)` depending
only on the parameter `t`).

In local coordinates `(x, t) ∈ ℝ^m × ℝ`, a linear differential operator
  `L(u)(x, t) = ∑_{(α, l) ∈ S} c_{α, l}(x, t) · ∂_x^α ∂_t^l u(x, t)`
satisfies `L(φ(t) · u) = φ(t) · L(u)` for all smooth `φ : ℝ → ℝ` and smooth
`u : ℝ^m × ℝ → ℝ` if and only if `c_{α, l}(x, t) = 0` for every `(α, l) ∈ S` with `l > 0`.
-/

namespace OMA.S_mo_149658

/-- Spatial partial derivative `∂_{x_i}` on `ℝ^m × ℝ`. -/
noncomputable def partialX {m : ℕ} (i : Fin m) (f : (Fin m → ℝ) × ℝ → ℝ) :
    (Fin m → ℝ) × ℝ → ℝ :=
  fun p => deriv (fun s => f (Function.update p.1 i s, p.2)) (p.1 i)

/-- Parameter partial derivative `∂_t` on `ℝ^m × ℝ`. -/
noncomputable def partialT {m : ℕ} (f : (Fin m → ℝ) × ℝ → ℝ) :
    (Fin m → ℝ) × ℝ → ℝ :=
  fun p => deriv (fun s => f (p.1, s)) p.2

/-- Iterated spatial multi-index derivative `∂_x^α` on `ℝ^m × ℝ`. -/
noncomputable def partialXMulti {m : ℕ} (α : Fin m → ℕ) (f : (Fin m → ℝ) × ℝ → ℝ) :
    (Fin m → ℝ) × ℝ → ℝ :=
  (List.finRange m).foldr (fun i acc => (partialX i)^[α i] acc) f

/-- Mixed multi-index derivative `∂_x^α ∂_t^l` on `ℝ^m × ℝ`. -/
noncomputable def partialMulti {m : ℕ} (α : Fin m → ℕ) (l : ℕ) (f : (Fin m → ℝ) × ℝ → ℝ) :
    (Fin m → ℝ) × ℝ → ℝ :=
  partialXMulti α (partialT^[l] f)

/-- Application of a linear differential operator `L = ∑_{(α, l) ∈ S} c_{α, l} ∂_x^α ∂_t^l`
on `ℝ^m × ℝ`. -/
noncomputable def applyDiffOp {m : ℕ} (S : Finset ((Fin m → ℕ) × ℕ))
    (c : (Fin m → ℕ) × ℕ → (Fin m → ℝ) × ℝ → ℝ)
    (u : (Fin m → ℝ) × ℝ → ℝ) (p : (Fin m → ℝ) × ℝ) : ℝ :=
  ∑ idx ∈ S, c idx p * partialMulti idx.1 idx.2 u p

/-- A linear differential operator `L = ∑_{(α, l) ∈ S} c_{α, l} ∂_x^α ∂_t^l` on `ℝ^m × ℝ`
commutes with multiplication by every smooth function `φ(t)` depending only on `t`
if and only if every coefficient `c_{α, l}` with `l > 0` vanishes identically. -/
theorem main :
    ∀ {m : ℕ} (S : Finset ((Fin m → ℕ) × ℕ))
      (c : (Fin m → ℕ) × ℕ → (Fin m → ℝ) × ℝ → ℝ),
      (∀ (φ : ℝ → ℝ) (u : (Fin m → ℝ) × ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → ContDiff ℝ (⊤ : ℕ∞) u →
        ∀ p, applyDiffOp S c (fun q => φ q.2 * u q) p = φ p.2 * applyDiffOp S c u p) ↔
      (∀ idx ∈ S, 0 < idx.2 → ∀ p, c idx p = 0) := by
  sorry

end OMA.S_mo_149658
