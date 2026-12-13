import OMAStatements.S_mo_371240
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.GCD.BigOperators

-- Problem: totients of products of primes x^2+y^2+1 (MathOverflow 371240)
-- Upstream: formal-conjectures statements/mo-371240.lean (declaration OMA.S_mo_371240.main)
-- Credit: @yhay81
-- φ is multiplicative on products of distinct primes, φ(p) = p - 1 = x^2 + y^2, and sums of two
-- squares are closed under products: (a²+b²)(c²+d²) = (ac-bd)² + (ad+bc)².

namespace OMA.P371240

theorem sq_mul (m n : ℤ) (hm : ∃ a b : ℤ, m = a ^ 2 + b ^ 2) (hn : ∃ c d : ℤ, n = c ^ 2 + d ^ 2) :
    ∃ x y : ℤ, m * n = x ^ 2 + y ^ 2 := by
  obtain ⟨a, b, rfl⟩ := hm
  obtain ⟨c, d, rfl⟩ := hn
  exact ⟨a * c - b * d, a * d + b * c, by ring⟩

theorem key (P : Finset ℕ) (h : ∀ p ∈ P, p.Prime ∧ ∃ x y : ℤ, (p : ℤ) = x ^ 2 + y ^ 2 + 1) :
    ∃ x y : ℤ, ((∏ p ∈ P, p).totient : ℤ) = x ^ 2 + y ^ 2 := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨1, 0, by simp⟩
  | insert q s hq ih =>
    have hs : ∀ p ∈ s, p.Prime ∧ ∃ x y : ℤ, (p : ℤ) = x ^ 2 + y ^ 2 + 1 :=
      fun p hp => h p (Finset.mem_insert_of_mem hp)
    obtain ⟨hqp, x, y, hxy⟩ := h q (Finset.mem_insert_self q s)
    have hcop : Nat.Coprime q (∏ p ∈ s, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      have hpp := (hs p hp).1
      exact (Nat.coprime_primes hqp hpp).2 (fun e => hq (e ▸ hp))
    rw [Finset.prod_insert hq, Nat.totient_mul hcop, Nat.totient_prime hqp, Nat.cast_mul]
    apply sq_mul _ _ _ (ih hs)
    refine ⟨x, y, ?_⟩
    have h1 : 1 ≤ q := hqp.one_lt.le
    push_cast [h1]
    linear_combination hxy

end OMA.P371240

open OMA.P371240 in
theorem OMA.solution : type_of% @OMA.S_mo_371240.main := by
  intro P h
  exact ⟨key P h, ⟨_, rfl⟩⟩
