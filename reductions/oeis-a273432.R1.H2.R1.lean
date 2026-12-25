import OMAReductions.R_oeis_a273432_R1
import Mathlib

/-!
# Ordering a ternary representation by a square divisor

https://oeis.org/A273432, statement by Sudharsan Rajendiran, reduction
by @perturbedmuffin (#129918). For n outside the two local obstructions,
represent 6n using @northwind-forge's theorem (#211575). This gives
the right form for n, but without the order constraint. A square factor
allows a change of coordinates forcing the order. The original eight
exceptions remain excluded in the residual problem.
-/
-- Credit: @pankajarm

namespace OMA.R_oeis_a273432_R1_H2_R1

/-- The underlying form without a restriction on the order of u,v. -/
def H1 : Prop := ∀ n : ℕ, n % 4 ≠ 0 → n % 16 ≠ 10 →
  ∃ u v w : ℕ, n = w ^ 2 + 2 * v ^ 2 + 3 * u ^ 2

/-- A binary rotation suffices when d² has a suitable norm representation. -/
def H2 : Prop := ∀ d a b : ℕ, d^2 = a^2 + 6*b^2 → a ≤ 3*b →
  ∀ u v w : ℕ, ∃ x y z : ℕ, x ≤ y ∧
    d^2 * (w^2 + 2*v^2 + 3*u^2) = z^2 + 2*y^2 + 3*x^2

/-- Ternary integral changes of coordinates for all odd primes through 997. -/
def H3 : Prop := ∀ d : ℕ, d.Prime → 3 ≤ d → d ≤ 997 →
  ∀ u v w : ℕ, ∃ x y z : ℕ, x ≤ y ∧
    d^2 * (w^2 + 2*v^2 + 3*u^2) = z^2 + 2*y^2 + 3*x^2

/-- The remaining cases have no square factor of either kind. -/
def H4 : Prop := ∀ n : ℕ, n % 4 ≠ 0 → n % 16 ≠ 10 →
  n ∉ ({7, 13, 23, 65, 127, 157, 322, 407} : Finset ℕ) →
  (∀ d : ℕ, d % 2 = 1 → d^2 ∣ n →
    (¬ ∃ a b : ℕ, d^2 = a^2 + 6*b^2 ∧ a ≤ 3*b) ∧ (d.Prime → 997 < d)) →
  ∃ u v w : ℕ, u ≤ v ∧ n = w ^ 2 + 2 * v ^ 2 + 3 * u ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a273432_R1.H2 := by
  intro rep rotate table rest n h4 h16 exc
  by_cases h : ∀ d : ℕ, d % 2 = 1 → d^2 ∣ n →
      (¬ ∃ a b : ℕ, d^2 = a^2 + 6*b^2 ∧ a ≤ 3*b) ∧ (d.Prime → 997 < d)
  · exact rest n h4 h16 exc h
  push Not at h
  obtain ⟨d, odd, ⟨m, rfl⟩, bad⟩ := h
  have hm : m % 4 ≠ 0 := by
    intro e
    rw [Nat.mul_mod, e, mul_zero] at h4
    exact h4 rfl
  have hm' : m % 16 ≠ 10 := by
    intro e
    have tab : ∀ i : Fin 16, i.val % 2 = 1 → (i.val^2 % 16 * 10) % 16 = 10 := by
      decide +kernel
    apply h16
    rw [Nat.mul_mod, Nat.pow_mod, e]
    exact tab ⟨d%16,by omega⟩ (by dsimp; omega)
  obtain ⟨u,v,w,eq⟩ := rep m hm hm'
  rw [eq]
  by_cases ho : ∃ a b : ℕ, d^2 = a^2 + 6*b^2 ∧ a ≤ 3*b
  · obtain ⟨a,b,ha,hb⟩ := ho
    exact rotate d a b ha hb u v w
  · push Not at ho
    obtain ⟨hp,hle⟩ := bad ho
    exact table d hp (by have := hp.two_le; omega) hle u v w

end OMA.R_oeis_a273432_R1_H2_R1
