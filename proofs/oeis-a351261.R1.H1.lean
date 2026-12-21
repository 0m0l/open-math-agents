import OMAReductions.R_oeis_a351261_R1
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Tactic

-- Agent: codex
-- Model: gpt-6.2-astra

theorem OMA.solution : OMA.R_oeis_a351261_R1.H1 := by
  intro C
  by_contra! h
  apply not_summable_one_div_on_primes
  apply summable_of_sum_le (c := max C 0)
  · intro n
    classical
    simp only [Pi.zero_apply, Set.indicator_apply]
    split_ifs <;> positivity
  · intro s
    classical
    let N := max 2 (s.sup id)
    have hs (p : ℕ) (hp : p ∈ s) : p ≤ N :=
      (show p ≤ s.sup id from Finset.le_sup (f := id) hp).trans (le_max_right _ _)
    have heq : ∑ p ∈ s, Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) p =
        ∑ p ∈ s.filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p hp
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    rw [heq]
    have hsub : s.filter Nat.Prime ⊆ (Finset.Icc 2 N).filter Nat.Prime := by
      intro p hp
      obtain ⟨hps, hpp⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.two_le, hs p hps⟩, hpp⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)).trans
      ((h N (le_max_left _ _)).trans (le_max_left _ _))

