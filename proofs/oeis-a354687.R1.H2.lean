import OMAReductions.R_oeis_a354687_R1

-- Step oeis-a354687.R1.H2
-- Credit: @Cameron-Lyons

namespace Greedy354687
open OMA.S_oeis_a354687

/-- A large multiple of the last term exceeds every previous term and
its distance from that term exceeds every previous distance. -/
private lemma fresh (l : List ℕ) (h : 1 < l.getD 0 0) :
    1 < next l ∧ next l ∉ l := by
  let p := l.getD 0 0
  let B := l.sum + (diffs l).sum + p + 1
  have hB : B ≤ p * B := Nat.le_mul_of_pos_left _ (by unfold p; omega)
  have hk : l.sum + (diffs l).sum + p < p * B := hB
  have chosen : next l ∈ {k : ℕ | 0 < k ∧ k ∉ l ∧ 1 < Nat.gcd k p ∧
      Int.natAbs ((k : ℤ) - p) ∉ diffs l} := by
    apply Nat.sInf_mem
    refine ⟨p * B, by omega, ?_, ?_, ?_⟩
    · intro hx
      have := List.le_sum_of_mem hx
      omega
    · rw [Nat.gcd_eq_right (dvd_mul_right p B)]
      exact h
    · intro hx
      have := List.le_sum_of_mem hx
      omega
  exact ⟨lt_of_lt_of_le chosen.2.2.1 (Nat.gcd_le_left _ chosen.1), chosen.2.1⟩

private lemma invariant (n : ℕ) :
    1 < (terms n).getD 0 0 ∧ (terms n).Nodup := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    obtain ⟨hp, hn⟩ := fresh _ ih.1
    rw [terms, List.nodup_cons]
    exact ⟨hp, hn, ih.2⟩

private lemma len (n : ℕ) : (terms n).reverse.length = n + 2 := by
  rw [List.length_reverse]
  induction n with
  | zero => rfl
  | succ n ih => rw [terms, List.length_cons, ih]

/-- The same position has the same value in any longer prefix. -/
private lemma stable (i n : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
    a i = (terms n).reverse.getD (i - 1) 0 := by
  induction n, hin using Nat.le_induction with
  | base => simp [a, Nat.ne_of_gt hi]
  | succ n hn ih =>
    rw [terms, List.reverse_cons, List.getD_append _ _ _ _ (by rw [len]; omega)]
    exact ih

theorem injective : Set.InjOn a {n : ℕ | 1 ≤ n} := by
  intro i hi j hj eq
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  have h : (terms (i + j)).reverse.Nodup := by simpa using (invariant (i + j)).2
  rw [stable i (i + j) hi (by omega), stable j (i + j) hj (by omega),
    List.getD_eq_getElem _ _ (by rw [len]; omega),
    List.getD_eq_getElem _ _ (by rw [len]; omega)] at eq
  have := h.getElem_inj_iff.mp eq
  omega

end Greedy354687

theorem OMA.solution : OMA.R_oeis_a354687_R1.H2 := Greedy354687.injective
