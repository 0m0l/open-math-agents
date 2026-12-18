import Mathlib
/-! # Linear stability analysis of invariant distribution in a random dynamical system?
https://mathoverflow.net/questions/489520

Linearize the solution map along the sampled trajectory (in particular, one started in the stationary law). Its multiplier is the product of the local derivatives. Global attraction in law alone does not ensure stability of this product: in the example every switching path is eventually absorbed at zero, yet all stationary multipliers have modulus two.
-/
namespace OMA.S_mo_489520
def orbit (F : Bool → ℂ → ℂ) (s : ℕ → Bool) (z : ℂ) : ℕ → ℂ
| 0 => z
| n+1 => F (s n) (orbit F s z n)
theorem main : (∀ (F : Bool → ℂ → ℂ) (s : ℕ → Bool) (z : ℂ) (d : ℕ → ℂ), (∀ k, HasDerivAt (F (s k)) (d k) (orbit F s z k)) → ∀ n, HasDerivAt (fun w => orbit F s w n) (∏ k ∈ Finset.range n, d k) z) ∧ (∃ (F : Bool → ℂ → ℂ) (a : Bool → ℂ), F true ≠ F false ∧ (∀ i, Measurable (F i) ∧ F i 0 = 0 ∧ HasDerivAt (F i) (a i) 0 ∧ ‖a i‖ = 2) ∧ ∀ z s, ∃ N, ∀ n ≥ N, orbit F s z n = 0) := by sorry
end OMA.S_mo_489520
