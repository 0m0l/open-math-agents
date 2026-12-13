import OMAStatements.S_oeis_a398792

namespace OMA.A398792P
open OMA.S_oeis_a398792

theorem oc_succ (n x : ℕ) :
    oddCount (n + 1) x = (if x % 2 = 1 then 1 else 0) + oddCount n (collatz x) := by
  unfold oddCount
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
  simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
  rw [add_comm]
  congr 1

theorem oc_succ' (n x : ℕ) :
    oddCount (n + 1) x = oddCount n x + (if (collatz^[n] x) % 2 = 1 then 1 else 0) := by
  unfold oddCount
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ]

theorem step (x Q : ℕ) :
    collatz (x + 2 * Q) = collatz x + 3 ^ (if x % 2 = 1 then 1 else 0) * Q ∧
      (x + 2 * Q) % 2 = x % 2 := by
  unfold collatz
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · simp only [h, if_pos, show (x + 2 * Q) % 2 = 0 by omega]
    simp
    omega
  · simp only [h, show (x + 2 * Q) % 2 = 1 by omega]
    simp
    omega

theorem shift (n : ℕ) : ∀ x m : ℕ,
    collatz^[n] (x + 2 ^ n * m) = collatz^[n] x + 3 ^ (oddCount n x) * m ∧
      oddCount n (x + 2 ^ n * m) = oddCount n x := by
  induction n with
  | zero => intro x m; simp [oddCount]
  | succ n ih =>
    intro x m
    have e : x + 2 ^ (n + 1) * m = x + 2 * (2 ^ n * m) := by ring
    obtain ⟨s1, s2⟩ := step x (2 ^ n * m)
    have e2 : 3 ^ (if x % 2 = 1 then 1 else 0) * (2 ^ n * m) =
        2 ^ n * (3 ^ (if x % 2 = 1 then 1 else 0) * m) := by ring
    obtain ⟨i1, i2⟩ := ih (collatz x) (3 ^ (if x % 2 = 1 then 1 else 0) * m)
    rw [e, Function.iterate_succ_apply, Function.iterate_succ_apply, oc_succ, oc_succ, s1, e2,
      i1, i2, s2]
    refine ⟨?_, rfl⟩
    rw [pow_add]
    ring

theorem next (n a b : ℕ) (h1 : collatz^[n] a = collatz^[n] b) (h2 : oddCount n a = oddCount n b) :
    collatz^[n + 1] a = collatz^[n + 1] b ∧ oddCount (n + 1) a = oddCount (n + 1) b := by
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', oc_succ', oc_succ', h1, h2]
  exact ⟨rfl, rfl⟩

end OMA.A398792P

open OMA.S_oeis_a398792 OMA.A398792P in
theorem OMA.solution : type_of% @OMA.S_oeis_a398792.main := by
  intro n
  unfold a
  set S := (Finset.range (2 ^ n)).filter (fun r =>
    (collatz^[n]) r = (collatz^[n]) (r + 1) ∧ oddCount n r = oddCount n (r + 1))
  set T := (Finset.range (2 ^ (n + 1))).filter (fun r =>
    (collatz^[n + 1]) r = (collatz^[n + 1]) (r + 1) ∧ oddCount (n + 1) r = oddCount (n + 1) (r + 1))
  have hp : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
  have hsub : S ∪ S.map (addRightEmbedding (2 ^ n)) ⊆ T := by
    intro r hr
    rcases Finset.mem_union.1 hr with hr | hr
    · obtain ⟨hr1, hr2, hr3⟩ := by simpa [S] using hr
      simp only [T, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, next n r (r + 1) hr2 hr3⟩
    · obtain ⟨r0, h0, rfl⟩ := Finset.mem_map.1 hr
      obtain ⟨hr1, hr2, hr3⟩ := by simpa [S] using h0
      simp only [T, Finset.mem_filter, Finset.mem_range, addRightEmbedding_apply]
      refine ⟨by omega, ?_⟩
      obtain ⟨a1, a2⟩ := shift n r0 1
      obtain ⟨b1, b2⟩ := shift n (r0 + 1) 1
      rw [mul_one] at a1 a2 b1 b2
      rw [show r0 + 2 ^ n + 1 = r0 + 1 + 2 ^ n by ring]
      apply next
      · rw [a1, b1, hr2, hr3]
      · rw [a2, b2, hr3]
  have hdisj : Disjoint S (S.map (addRightEmbedding (2 ^ n))) := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    obtain ⟨r0, h0, rfl⟩ := Finset.mem_map.1 h2
    have := (Finset.mem_range.1 (Finset.mem_filter.1 h1).1)
    simp at this
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map] at this
  omega
