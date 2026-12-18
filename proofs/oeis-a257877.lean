import OMAStatements.S_oeis_a257877
import Mathlib

/-! Disproof. Step 1 picks `h ∈ Ioo (1 - a) 0`, so `a + h > 1`; Step 2 adds a natural number.
So from `a(1) = 2` every term is `≥ 2`, and `1` is never reached, though the claimed range is `Ici 1`. -/

open OMA.S_oeis_a257877 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a257877.main) := by
  intro h
  have g (n) : 2 ≤ aSeq 2 0 n := by
    induction n with
    | zero => simp [aSeq, states]
    | succ n ih =>
      simp only [aSeq, states, List.headD_cons, next] at ih ⊢
      split_ifs with hS
      · have := Finset.max'_mem _ hS
        simp only [Finset.mem_filter, Finset.mem_Ioo] at this
        omega
      · omega
  obtain ⟨n, hn⟩ : (1 : ℤ) ∈ Set.range (aSeq 2 0) := by simp [(h 2 0).1.2]
  linarith [g n]
