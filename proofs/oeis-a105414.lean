import OMAStatements.S_oeis_a105414
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a105414.main) := by
  intro h
  refine h 2 one_lt_two ((Set.finite_Iic 3).subset fun i ⟨ha, hb⟩ => ?_)
  have s := Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime
  have p := Nat.nth_mem_of_infinite (p := Nat.Prime) Nat.infinite_setOfPred_prime
  have d n : Nat.nth Nat.Prime n ≤ 3 ∨ Nat.nth Nat.Prime n % 6 = 1 ∨ Nat.nth Nat.Prime n % 6 = 5 := by
    have := (p n).eq_one_or_self_of_dvd 2; have := (p n).eq_one_or_self_of_dvd 3; omega
  have : i ≤ _ := s.le_apply
  have := s (lt_add_one i); have := s (lt_add_one (i + 1))
  have := Nat.le_nth_of_lt_nth_succ (k := i + 1) (Nat.sub_lt (p _).pos two_pos) hb
  have := fun h => Nat.le_nth_of_lt_nth_succ (k := i) h ha
  have := d i; have := d (i + 1); have := d (i + 1 + 1)
  simp; omega
