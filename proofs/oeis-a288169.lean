import OMAStatements.S_oeis_a288169

/-!
Disproof of the stated bound for OEIS A288169. Every word after the first pass starts with
0010, so the first one sits at position 3 forever and a(1) = 3. Then 6 - a(1)/1 = 3, which
violates the strict upper bound 6 - a(n)/n < 3 at n = 1.
-/
-- Idea: every word starts with 00 (induction), so word (N+1) starts with 0010 and a 1 = 3 by defeq.

open OMA.S_oeis_a288169 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288169.main) := fun ⟨a, h, hb⟩ => by
  obtain ⟨N, hN⟩ := (h 1 le_rfl).exists_forall_of_atTop
  obtain ⟨r, e⟩ : ∃ r, word N = false :: false :: r :=
    N.rec ⟨[], rfl⟩ fun t ⟨r, e⟩ => ⟨_, by rw [word, e, step]⟩
  have h3 := hN _ N.le_succ
  rw [word, e] at h3
  have := hb 1
  norm_num [← Option.some.inj h3] at this
