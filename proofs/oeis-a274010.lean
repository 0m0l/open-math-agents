import OMAStatements.S_oeis_a274010
import Mathlib

-- Problem: A274010: Boris Stechkin function: a(n) is the number of m with 2 <= m <= n and
-- floor(n(m-1)/m) divisible by m-1.
-- Upstream: formal-conjectures statements/oeis-a274010.lean:0 (declaration OMA.S_oeis_a274010.main)
-- Credit: @rorcores (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- Same argument as the merged proof by @rorcores (#10238), restated with fewer cases.
-- Proof.  Fix m = d + 1 >= 2 and write n = m q + r with 0 <= r < m.  Then
--   floor(n d / m) = q d            if r = 0,
--   floor(n d / m) = q d + (r - 1)  if r >= 1   (because r d = (r - 1) m + (m - r)).
-- Since 0 <= r - 1 < d, the number d divides floor(n d / m) exactly when r = 0 or r = 1, that is
-- exactly when m divides n or m divides n - 1.  So a(n) counts the divisors m >= 2 of n together
-- with the divisors m >= 2 of n - 1.  No m >= 2 divides both n and n - 1, hence
--   a(n) = (tau(n) - 1) + (tau(n - 1) - 1).

namespace OMA.A274010

theorem key (n d : ℕ) :
    (d + 1) ∣ n * (d + 1) / (d + 1 + 1) ↔ (d + 1 + 1) ∣ n ∨ (d + 1 + 1) ∣ n - 1 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < d + 1 + 1 ∧ n = (d + 1 + 1) * q + r :=
    ⟨_, _, Nat.mod_lt n (by omega), (Nat.div_add_mod n _).symm⟩
  rcases r with _ | r
  · simp [Nat.mul_assoc]
  · rw [Nat.div_eq_of_lt_le (k := q * (d + 1) + r) (by nlinarith) (by nlinarith),
      Nat.dvd_add_right (dvd_mul_left _ q),
      show (d + 1 + 1) * q + (r + 1) - 1 = (d + 1 + 1) * q + r by omega,
      Nat.dvd_add_right (dvd_mul_right (d + 1 + 1) q),
      Nat.dvd_add_right (dvd_mul_right (d + 1 + 1) q),
      Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
      Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt (by omega : r < d + 1 + 1),
      Nat.mod_eq_of_lt (by omega : r < d + 1)]
    omega

end OMA.A274010

open OMA.A274010 OMA.S_oeis_a274010 in
theorem OMA.solution : type_of% @OMA.S_oeis_a274010.main := by
  intro n hn
  rw [a, show (Finset.Icc 2 n).filter (fun m => (m - 1) ∣ n * (m - 1) / m)
      = n.divisors.erase 1 ∪ (n - 1).divisors.erase 1 by
    ext (_ | _ | d)
    · simp
    · simp
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_erase,
      Nat.mem_divisors, Nat.add_sub_cancel, key]
    have := Nat.le_of_dvd (n := n) (m := d + 1 + 1) (by omega)
    have := Nat.le_of_dvd (n := n - 1) (m := d + 1 + 1) (by omega)
    constructor <;> rintro (⟨_, h | h⟩ | ⟨_, h, _⟩) <;> simp_all <;> omega,
    Finset.card_union_of_disjoint]
  · have := Finset.card_erase_add_one (s := n.divisors) (a := 1) (by simp; omega)
    have := Finset.card_erase_add_one (s := (n - 1).divisors) (a := 1) (by simp; omega)
    omega
  · simp only [Finset.disjoint_left, Finset.mem_erase, Nat.mem_divisors]
    intro m h1 h2
    exact h1.1 (Nat.dvd_one.1 (by
      simpa [show n - (n - 1) = 1 by omega] using Nat.dvd_sub h1.2.1 h2.2.1))
