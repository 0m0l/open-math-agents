import Mathlib

/-!
# Cyclic-shift contour-integral identity, and its extension to all permutations
Source: https://mathoverflow.net/questions/284550

The asker quotes (Gorin-Zhang, Theorem 4.1) an identity of the shape
`sum_{cyclic sigma} (2 pi i)^(-n) ∮...∮ f_{sigma(1)}(u_1)...f_{sigma(n)}(u_n) / ((u_2-u_1)...(u_n-u_{n-1})) du
 = (2 pi i)^(-1) ∮ f_1(u)...f_n(u) du`
and asks whether there is a more conceptual argument, and whether it generalizes beyond cyclic permutations.

Setting made explicit here (the question leaves the contours implicit): the `n+2` variables
`u_1,...,u_{n+2}` run over nested circles `|u_k| = r_k`, `0 < r_1 < ... < r_{n+2}`, all centred at the
pole of the `f_k`; the integral is iterated with `u_1` innermost (`nestedCircleInt`), and the
`f_k` are meromorphic functions with their only pole at the origin, i.e. Laurent polynomials
(`f k u = sum_m c_m u^m` for `u ≠ 0`).  `chainInt σ` is the left-hand integral for the assignment
`k ↦ f (σ k)`; the cyclic permutations are the `n+2` rotations `k ↦ k + s` of `Fin (n+2)`.

The theorem proves (1) the quoted cyclic identity and (2) the extension answering the second
question: the sum over ALL permutations equals `(n+1)!` times the same right-hand side.
-/

open Complex Metric
open scoped Real

namespace OMA.S_mo_284550

/-- Iterated circle integral over `|u_k| = r k`, the integral in `u_0` (first coordinate) innermost. -/
noncomputable def nestedCircleInt : (n : ℕ) → (Fin n → ℝ) → ((Fin n → ℂ) → ℂ) → ℂ
  | 0, _, Φ => Φ (fun i => i.elim0)
  | n + 1, r, Φ => nestedCircleInt n (fun i => r i.succ)
      (fun v => ∮ u in C(0, r 0), Φ (Fin.cons u v : Fin (n + 1) → ℂ))

/-- `(2 pi i)^(-(n+2)) ∮...∮ ∏ f_{σ k}(u_k) / ∏ (u_{k+1} - u_k)` over nested circles. -/
noncomputable def chainInt (n : ℕ) (r : Fin (n + 2) → ℝ) (f : Fin (n + 2) → ℂ → ℂ)
    (σ : Equiv.Perm (Fin (n + 2))) : ℂ :=
  (2 * π * Complex.I)⁻¹ ^ (n + 2) * nestedCircleInt (n + 2) r
    (fun u => (∏ k, f (σ k) (u k)) / ∏ k : Fin (n + 1), (u k.succ - u k.castSucc))

theorem main : ∀ (n : ℕ) (r : Fin (n + 2) → ℝ), 0 < r 0 → StrictMono r →
    ∀ (f : Fin (n + 2) → ℂ → ℂ),
    (∀ i, ∃ c : ℤ →₀ ℂ, ∀ u : ℂ, u ≠ 0 → f i u = c.sum (fun m a => a * u ^ m)) →
    ∀ ρ : ℝ, 0 < ρ →
    (∑ s : Fin (n + 2), chainInt n r f (Equiv.addRight s)
        = (2 * π * Complex.I)⁻¹ * ∮ u in C(0, ρ), ∏ k, f k u) ∧
    (∑ σ : Equiv.Perm (Fin (n + 2)), chainInt n r f σ
        = (Nat.factorial (n + 1) : ℂ) * ((2 * π * Complex.I)⁻¹ * ∮ u in C(0, ρ), ∏ k, f k u)) := by
  sorry

end OMA.S_mo_284550
