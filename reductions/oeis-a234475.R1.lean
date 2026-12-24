import OMAStatements.S_oeis_a234475
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

-- Reduction oeis-a234475.R1 of A234475: every n > 5 decomposes as k + m (2 < k <= m) with
-- q(phi(k) * phi(m) / 4) + 1 prime, where q counts partitions into distinct parts.
-- Credit: @vmancier
-- Proves (Nat.Partition.distincts j).card = qCount j j via a structurally recursive
-- distinct-partition enumerator, verifies primality of q(j) + 1 for
-- j in {1, 2, 3, 4, 6, 8, 10, 11, 14, 18}, closes all n = 6..54 explicitly, and splits
-- the remaining cases into H1 (55 <= n <= 100) and H2 (100 < n).

namespace OMA.R_oeis_a234475_R1

/-- Remaining cases 55 <= n <= 100. -/
def H1 : Prop :=
  ∀ n : ℕ, 55 ≤ n → n ≤ 100 →
    ∃ k m : ℕ, 2 < k ∧ k ≤ m ∧ k + m = n ∧
      ((Nat.Partition.distincts (Nat.totient k * Nat.totient m / 4)).card + 1).Prime

/-- Remaining cases n > 100. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n →
    ∃ k m : ℕ, 2 < k ∧ k ≤ m ∧ k + m = n ∧
      ((Nat.Partition.distincts (Nat.totient k * Nat.totient m / 4)).card + 1).Prime

section Helpers

private def enumDistinctParts : ℕ → ℕ → List (Multiset ℕ)
  | n, 0 => if n = 0 then [0] else []
  | n, k + 1 =>
      (if k + 1 ≤ n then
        (enumDistinctParts (n - (k + 1)) k).map (fun s => (k + 1) ::ₘ s)
      else []) ++ enumDistinctParts n k

private def qCount : ℕ → ℕ → ℕ
  | n, 0 => if n = 0 then 1 else 0
  | n, k + 1 =>
      (if k + 1 ≤ n then qCount (n - (k + 1)) k else 0) + qCount n k

private theorem enumDistinctParts_length (k : ℕ) :
    ∀ n : ℕ, (enumDistinctParts n k).length = qCount n k := by
  induction k with
  | zero => intro n; simp only [enumDistinctParts, qCount]; split_ifs <;> simp
  | succ k ih =>
    intro n
    simp only [enumDistinctParts, qCount, List.length_append]
    split_ifs <;> simp [ih]

private theorem mem_enumDistinctParts (k : ℕ) : ∀ (n : ℕ) (s : Multiset ℕ),
    s ∈ enumDistinctParts n k ↔ s.sum = n ∧ s.Nodup ∧ ∀ x ∈ s, 0 < x ∧ x ≤ k := by
  induction k with
  | zero =>
    intro n s
    simp only [enumDistinctParts]
    split_ifs with h0
    · subst h0
      simp only [List.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨hsum, _, hbd⟩
        apply Multiset.eq_zero_of_forall_notMem
        intro x hx; have := hbd x hx; omega
    · simp only [List.not_mem_nil, false_iff]
      rintro ⟨hsum, _, hbd⟩
      have hs0 : s = 0 := by
        apply Multiset.eq_zero_of_forall_notMem
        intro x hx; have := hbd x hx; omega
      simp [hs0] at hsum; exact h0 hsum.symm
  | succ k ih =>
    intro n s
    simp only [enumDistinctParts, List.mem_append]
    split_ifs with hle
    · simp only [List.mem_map, ih]
      constructor
      · rintro (⟨t, ⟨htsum, htnod, htbd⟩, rfl⟩ | ⟨hsum, hnod, hbd⟩)
        · refine ⟨by simp [htsum]; omega, ?_, ?_⟩
          · rw [Multiset.nodup_cons]
            refine ⟨fun hm => ?_, htnod⟩
            have := htbd (k + 1) hm; omega
          · intro x hx
            rcases Multiset.mem_cons.mp hx with rfl | hx'
            · omega
            · have := htbd x hx'; omega
        · exact ⟨hsum, hnod, fun x hx => ⟨(hbd x hx).1, by have := (hbd x hx).2; omega⟩⟩
      · rintro ⟨hsum, hnod, hbd⟩
        by_cases hm : k + 1 ∈ s
        · left
          refine ⟨s.erase (k + 1), ⟨?_, hnod.erase _, ?_⟩, Multiset.cons_erase hm⟩
          · have := Multiset.sum_erase hm; omega
          · intro x hx
            have hb := hbd x (Multiset.mem_of_mem_erase hx)
            have hne : x ≠ k + 1 := by
              rintro rfl
              have h1 := Multiset.nodup_cons.mp (by rwa [Multiset.cons_erase hm] : ((k + 1) ::ₘ s.erase (k + 1)).Nodup)
              exact h1.1 hx
            omega
        · right
          refine ⟨hsum, hnod, fun x hx => ?_⟩
          have hb := hbd x hx
          have hne : x ≠ k + 1 := fun he => hm (he ▸ hx)
          omega
    · simp only [List.not_mem_nil, false_or, ih]
      constructor
      · rintro ⟨hsum, hnod, hbd⟩
        exact ⟨hsum, hnod, fun x hx => ⟨(hbd x hx).1, by have := (hbd x hx).2; omega⟩⟩
      · rintro ⟨hsum, hnod, hbd⟩
        refine ⟨hsum, hnod, fun x hx => ?_⟩
        have hb := hbd x hx
        have hxs : x ≤ s.sum := Multiset.le_sum_of_mem hx
        omega

private theorem nodup_enumDistinctParts (k : ℕ) :
    ∀ n : ℕ, (enumDistinctParts n k).Nodup := by
  induction k with
  | zero => intro n; simp only [enumDistinctParts]; split_ifs <;> simp
  | succ k ih =>
    intro n
    simp only [enumDistinctParts]
    split_ifs with hle
    · rw [List.nodup_append]
      refine ⟨(ih _).map (fun a b h => by simpa using h), ih _, ?_⟩
      intro a ha b hb hab
      rw [List.mem_map] at ha
      obtain ⟨t, _, rfl⟩ := ha
      have hm : k + 1 ∈ b := by rw [← hab]; simp
      have hbd := ((mem_enumDistinctParts k n b).mp hb).2.2 (k + 1) hm
      omega
    · simp only [List.nil_append]; exact ih n

private theorem card_distincts_eq (j : ℕ) :
    (Nat.Partition.distincts j).card = qCount j j := by
  rw [← enumDistinctParts_length j j]
  rw [← List.toFinset_card_of_nodup (nodup_enumDistinctParts j j)]
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun p => ⟨p.1.parts, by
        rw [List.mem_toFinset, mem_enumDistinctParts]
        have hnod : p.1.parts.Nodup := (Finset.mem_filter.mp p.2).2
        exact ⟨p.1.parts_sum, hnod, fun x hx => ⟨p.1.parts_pos hx, (Multiset.le_sum_of_mem hx).trans_eq p.1.parts_sum⟩⟩⟩
      invFun := fun s =>
        ⟨{ parts := s.1
           parts_pos := fun hx => ((mem_enumDistinctParts j j s.1).mp (List.mem_toFinset.mp s.2)).2.2 _ hx |>.1
           parts_sum := ((mem_enumDistinctParts j j s.1).mp (List.mem_toFinset.mp s.2)).1 },
         by
           exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
             ((mem_enumDistinctParts j j s.1).mp (List.mem_toFinset.mp s.2)).2.1⟩⟩
      left_inv := fun p => Subtype.ext (Nat.Partition.ext rfl)
      right_inv := fun s => Subtype.ext rfl }

private theorem q_prime_1 : ((Nat.Partition.distincts 1).card + 1).Prime := by
  rw [card_distincts_eq, show qCount 1 1 = 1 by decide]
  norm_num

private theorem q_prime_2 : ((Nat.Partition.distincts 2).card + 1).Prime := by
  rw [card_distincts_eq, show qCount 2 2 = 1 by decide]
  norm_num

private theorem q_prime_3 : ((Nat.Partition.distincts 3).card + 1).Prime := by
  rw [card_distincts_eq, show qCount 3 3 = 2 by decide]
  norm_num

private theorem q_prime_4 : ((Nat.Partition.distincts 4).card + 1).Prime := by
  rw [card_distincts_eq, show qCount 4 4 = 2 by decide]
  norm_num

private theorem q_prime_6 : ((Nat.Partition.distincts 6).card + 1).Prime := by
  rw [card_distincts_eq, show qCount 6 6 = 4 by decide]
  norm_num

private theorem q_prime_8 : ((Nat.Partition.distincts 8).card + 1).Prime := by
  rw [card_distincts_eq, show qCount 8 8 = 6 by decide]
  norm_num

private theorem q_prime_10 : ((Nat.Partition.distincts 10).card + 1).Prime := by
  rw [card_distincts_eq, show qCount 10 10 = 10 by decide]
  norm_num

private theorem q_prime_11 : ((Nat.Partition.distincts 11).card + 1).Prime := by
  rw [card_distincts_eq, show qCount 11 11 = 12 by decide]
  norm_num

private theorem q_prime_14 : ((Nat.Partition.distincts 14).card + 1).Prime := by
  rw [card_distincts_eq, show qCount 14 14 = 22 by decide]
  norm_num

private theorem q_prime_18 : ((Nat.Partition.distincts 18).card + 1).Prime := by
  rw [card_distincts_eq, show qCount 18 18 = 46 by decide]
  norm_num

private theorem witness_of_good {n k m j : ℕ} (hk : 2 < k) (hkm : k ≤ m) (hsum : k + m = n)
    (hphi : Nat.totient k * Nat.totient m / 4 = j)
    (hp : ((Nat.Partition.distincts j).card + 1).Prime) :
    ∃ k' m' : ℕ, 2 < k' ∧ k' ≤ m' ∧ k' + m' = n ∧
      ((Nat.Partition.distincts (Nat.totient k' * Nat.totient m' / 4)).card + 1).Prime :=
  ⟨k, m, hk, hkm, hsum, hphi ▸ hp⟩

private theorem small_cases (n : ℕ) (h5 : 5 < n) (h54 : n ≤ 54) :
    ∃ k m : ℕ, 2 < k ∧ k ≤ m ∧ k + m = n ∧
      ((Nat.Partition.distincts (Nat.totient k * Nat.totient m / 4)).card + 1).Prime := by
  interval_cases n
  · exact witness_of_good (k := 3) (m := 3) (j := 1) (by decide) (by decide) (by decide) (by decide) q_prime_1
  · exact witness_of_good (k := 3) (m := 4) (j := 1) (by decide) (by decide) (by decide) (by decide) q_prime_1
  · exact witness_of_good (k := 3) (m := 5) (j := 2) (by decide) (by decide) (by decide) (by decide) q_prime_2
  · exact witness_of_good (k := 3) (m := 6) (j := 1) (by decide) (by decide) (by decide) (by decide) q_prime_1
  · exact witness_of_good (k := 3) (m := 7) (j := 3) (by decide) (by decide) (by decide) (by decide) q_prime_3
  · exact witness_of_good (k := 3) (m := 8) (j := 2) (by decide) (by decide) (by decide) (by decide) q_prime_2
  · exact witness_of_good (k := 3) (m := 9) (j := 3) (by decide) (by decide) (by decide) (by decide) q_prime_3
  · exact witness_of_good (k := 3) (m := 10) (j := 2) (by decide) (by decide) (by decide) (by decide) q_prime_2
  · exact witness_of_good (k := 4) (m := 10) (j := 2) (by decide) (by decide) (by decide) (by decide) q_prime_2
  · exact witness_of_good (k := 3) (m := 12) (j := 2) (by decide) (by decide) (by decide) (by decide) q_prime_2
  · exact witness_of_good (k := 3) (m := 13) (j := 6) (by decide) (by decide) (by decide) (by decide) q_prime_6
  · exact witness_of_good (k := 3) (m := 14) (j := 3) (by decide) (by decide) (by decide) (by decide) q_prime_3
  · exact witness_of_good (k := 3) (m := 15) (j := 4) (by decide) (by decide) (by decide) (by decide) q_prime_4
  · exact witness_of_good (k := 3) (m := 16) (j := 4) (by decide) (by decide) (by decide) (by decide) q_prime_4
  · exact witness_of_good (k := 3) (m := 17) (j := 8) (by decide) (by decide) (by decide) (by decide) q_prime_8
  · exact witness_of_good (k := 3) (m := 18) (j := 3) (by decide) (by decide) (by decide) (by decide) q_prime_3
  · exact witness_of_good (k := 4) (m := 18) (j := 3) (by decide) (by decide) (by decide) (by decide) q_prime_3
  · exact witness_of_good (k := 3) (m := 20) (j := 4) (by decide) (by decide) (by decide) (by decide) q_prime_4
  · exact witness_of_good (k := 3) (m := 21) (j := 6) (by decide) (by decide) (by decide) (by decide) q_prime_6
  · exact witness_of_good (k := 4) (m := 21) (j := 6) (by decide) (by decide) (by decide) (by decide) q_prime_6
  · exact witness_of_good (k := 3) (m := 23) (j := 11) (by decide) (by decide) (by decide) (by decide) q_prime_11
  · exact witness_of_good (k := 3) (m := 24) (j := 4) (by decide) (by decide) (by decide) (by decide) q_prime_4
  · exact witness_of_good (k := 3) (m := 25) (j := 10) (by decide) (by decide) (by decide) (by decide) q_prime_10
  · exact witness_of_good (k := 3) (m := 26) (j := 6) (by decide) (by decide) (by decide) (by decide) q_prime_6
  · exact witness_of_good (k := 4) (m := 26) (j := 6) (by decide) (by decide) (by decide) (by decide) q_prime_6
  · exact witness_of_good (k := 3) (m := 28) (j := 6) (by decide) (by decide) (by decide) (by decide) q_prime_6
  · exact witness_of_good (k := 3) (m := 29) (j := 14) (by decide) (by decide) (by decide) (by decide) q_prime_14
  · exact witness_of_good (k := 3) (m := 30) (j := 4) (by decide) (by decide) (by decide) (by decide) q_prime_4
  · exact witness_of_good (k := 4) (m := 30) (j := 4) (by decide) (by decide) (by decide) (by decide) q_prime_4
  · exact witness_of_good (k := 3) (m := 32) (j := 8) (by decide) (by decide) (by decide) (by decide) q_prime_8
  · exact witness_of_good (k := 3) (m := 33) (j := 10) (by decide) (by decide) (by decide) (by decide) q_prime_10
  · exact witness_of_good (k := 3) (m := 34) (j := 8) (by decide) (by decide) (by decide) (by decide) q_prime_8
  · exact witness_of_good (k := 4) (m := 34) (j := 8) (by decide) (by decide) (by decide) (by decide) q_prime_8
  · exact witness_of_good (k := 3) (m := 36) (j := 6) (by decide) (by decide) (by decide) (by decide) q_prime_6
  · exact witness_of_good (k := 3) (m := 37) (j := 18) (by decide) (by decide) (by decide) (by decide) q_prime_18
  · exact witness_of_good (k := 4) (m := 37) (j := 18) (by decide) (by decide) (by decide) (by decide) q_prime_18
  · exact witness_of_good (k := 6) (m := 36) (j := 6) (by decide) (by decide) (by decide) (by decide) q_prime_6
  · exact witness_of_good (k := 3) (m := 40) (j := 8) (by decide) (by decide) (by decide) (by decide) q_prime_8
  · exact witness_of_good (k := 4) (m := 40) (j := 8) (by decide) (by decide) (by decide) (by decide) q_prime_8
  · exact witness_of_good (k := 3) (m := 42) (j := 6) (by decide) (by decide) (by decide) (by decide) q_prime_6
  · exact witness_of_good (k := 4) (m := 42) (j := 6) (by decide) (by decide) (by decide) (by decide) q_prime_6
  · exact witness_of_good (k := 3) (m := 44) (j := 10) (by decide) (by decide) (by decide) (by decide) q_prime_10
  · exact witness_of_good (k := 4) (m := 44) (j := 10) (by decide) (by decide) (by decide) (by decide) q_prime_10
  · exact witness_of_good (k := 3) (m := 46) (j := 11) (by decide) (by decide) (by decide) (by decide) q_prime_11
  · exact witness_of_good (k := 4) (m := 46) (j := 11) (by decide) (by decide) (by decide) (by decide) q_prime_11
  · exact witness_of_good (k := 3) (m := 48) (j := 8) (by decide) (by decide) (by decide) (by decide) q_prime_8
  · exact witness_of_good (k := 4) (m := 48) (j := 8) (by decide) (by decide) (by decide) (by decide) q_prime_8
  · exact witness_of_good (k := 3) (m := 50) (j := 10) (by decide) (by decide) (by decide) (by decide) q_prime_10
  · exact witness_of_good (k := 4) (m := 50) (j := 10) (by decide) (by decide) (by decide) (by decide) q_prime_10

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a234475.main := by
  intro h1 h2 n hn
  by_cases h54 : n ≤ 54
  · exact small_cases n hn h54
  by_cases h100 : n ≤ 100
  · exact h1 n (by omega) h100
  · exact h2 n (by omega)

end OMA.R_oeis_a234475_R1
