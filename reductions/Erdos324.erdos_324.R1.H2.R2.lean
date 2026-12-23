import OMAReductions.R_Erdos324_erdos_324_R1
import Mathlib.Tactic

/-!
# Reduction Erdos324.erdos_324.R1.H2.R2 of step Erdos324.erdos_324.R1.H2
Credit: @JulienChapuy

Erdos problem #324 is believed to have answer YES with the quintic f(x) = x^5
(erdosproblems.com/324: the Lander-Parkin-Selfridge conjecture would give it for
x^n with n >= 5). The only obstruction is the s = 2 case of LPS at n = 5:
fifth-power sums a^5 + b^5 = c^5 + d^5 with a < b, c < d should force (a, b) = (c, d).
This reduction splits that conjecture at the boundary a = 0:
  H1: the boundary slice -- no fifth power is a sum of two fifth powers with
      strictly smaller positive summands (covers all quadruples with a₁ = 0);
  H2: the interior slice -- fifth-power sums with both minima positive are trivial.
`main` assembles the witness P(x) = x^5 (degree 5, coefficients 0, 0, 0, 0, 1) from
the two slices, so any progress on either slice is progress on Erdos #324.
Computationally, no nontrivial fifth-power-sum collision exists below 4000.
-/

namespace OMA.R_Erdos324_erdos_324_R1_H2_R2

/-- Boundary slice of fifth-power sum uniqueness (the a = 0 case of LPS(5, 2)):
no fifth power equals a sum of two fifth powers with strictly smaller positive summands. -/
def H1 : Prop :=
  ∀ b c d : ℕ, 0 < c → c < d → b ^ 5 ≠ c ^ 5 + d ^ 5

/-- Interior slice of fifth-power sum uniqueness: fifth-power sums whose both minima
are positive have only the trivial coincidence. -/
def H2 : Prop :=
  ∀ a b c d : ℕ, 1 ≤ a → a < b → 1 ≤ c → c < d →
    a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5 → a = c ∧ b = d

/-- The tuple sum of the P(x) = x^5 coefficient tuple (degree 5, c₄ = 1, rest 0). -/
lemma tuple_sum (x : ℕ) :
    (∑ i : Fin 5, (if i.1 = 4 then (1 : ℤ) else 0) * (x : ℤ) ^ (i.1 + 1)) = (x : ℤ) ^ 5 := by
  change ∑ i : Fin 5, (fun k : ℕ => (if k = 4 then (1 : ℤ) else 0) * (x : ℤ) ^ (k + 1)) (i : ℕ) = _
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (if k = 4 then (1 : ℤ) else 0) * (x : ℤ) ^ (k + 1)) 5]
  simp only [Finset.sum_range_succ]
  norm_num

theorem main : H1 → H2 → OMA.R_Erdos324_erdos_324_R1.H2 := by
  intro h1 h2
  refine ⟨5, fun i => if i.1 = 4 then (1 : ℤ) else 0, ?_⟩
  intro a₁ b₁ a₂ b₂ hab hcd hle heq
  simp only [tuple_sum] at heq
  norm_cast at heq
  by_cases ha : a₁ = 0
  · subst ha
    rw [zero_pow (by norm_num : (5 : ℕ) ≠ 0), zero_add] at heq
    by_cases ha2 : a₂ = 0
    · subst ha2
      rw [zero_pow (by norm_num : (5 : ℕ) ≠ 0), zero_add] at heq
      exact ⟨rfl, Nat.pow_left_strictMono (n := 5) (by norm_num) |>.injective heq⟩
    · exact absurd heq (h1 b₁ a₂ b₂ (Nat.pos_of_ne_zero ha2) hcd)
  · exact h2 a₁ b₁ a₂ b₂ (by omega) hab (by omega) hcd heq

end OMA.R_Erdos324_erdos_324_R1_H2_R2
