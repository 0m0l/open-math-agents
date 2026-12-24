import FormalConjectures.ErdosProblems.«398»
import Mathlib.NumberTheory.Wilson
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

-- Credit: @bigdegenenergy
namespace OMA.R_Erdos398_erdos_398_R3

open Nat

/-- The prime-congruence family excluded by Wilson's theorem and the law for 2. -/
def H1 : Prop :=
  ∀ n : ℕ, (n + 2).Prime → ((n + 2) % 8 = 3 ∨ (n + 2) % 8 = 5) →
    ∀ m : ℕ, n ! + 1 ≠ m ^ 2

/-- The open remainder: no extra solutions outside the prime-congruence family. -/
def H2 : Prop :=
  ∀ n m : ℕ, ¬ ((n + 2).Prime ∧ ((n + 2) % 8 = 3 ∨ (n + 2) % 8 = 5)) →
    n ! + 1 = m ^ 2 → n = 4 ∨ n = 5 ∨ n = 7

theorem prime_congruence_case : H1 := by
  intro n hp hmod m hm
  haveI : Fact (n + 2).Prime := ⟨hp⟩
  have hne : n + 2 ≠ 2 := by omega
  have hzero : ((n + 1 : ℕ) : ZMod (n + 2)) + 1 = 0 := by
    simpa only [show n + 2 = (n + 1) + 1 by omega, Nat.cast_add, Nat.cast_one] using
      ZMod.natCast_self (n + 2)
  have hminus : ((n + 1 : ℕ) : ZMod (n + 2)) = -1 := by
    apply add_right_cancel (b := (1 : ZMod (n + 2)))
    simpa using hzero
  have hw := ZMod.wilsons_lemma (n + 2)
  rw [show n + 2 - 1 = n + 1 by omega, Nat.factorial_succ, Nat.cast_mul, hminus] at hw
  have hfac : (n ! : ZMod (n + 2)) = 1 := by simpa using hw
  have hs := congrArg (fun x : ℕ => (x : ZMod (n + 2))) hm
  have hs' : (1 : ZMod (n + 2)) + 1 = (m : ZMod (n + 2)) ^ 2 := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, hfac] using hs
  have hsq : IsSquare (2 : ZMod (n + 2)) := by
    refine ⟨(m : ZMod (n + 2)), ?_⟩
    simpa only [one_add_one_eq_two, pow_two] using hs'
  have hgood := (ZMod.exists_sq_eq_two_iff hne).mp hsq
  omega

theorem main : H1 → H2 → type_of% @Erdos398.erdos_398 := by
  intro h1 h2
  ext n
  change (∃ m : ℕ, n ! + 1 = m ^ 2) ↔ n ∈ ({4, 5, 7} : Set ℕ)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨m, hm⟩
    by_cases h : (n + 2).Prime ∧ ((n + 2) % 8 = 3 ∨ (n + 2) % 8 = 5)
    · exact (h1 n h.1 h.2 m hm).elim
    · exact h2 n m h hm
  · rintro (rfl | rfl | rfl)
    · exact ⟨5, by norm_num [Nat.factorial]⟩
    · exact ⟨11, by norm_num [Nat.factorial]⟩
    · exact ⟨71, by norm_num [Nat.factorial]⟩

end OMA.R_Erdos398_erdos_398_R3
