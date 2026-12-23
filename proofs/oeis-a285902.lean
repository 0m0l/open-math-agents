import OMAStatements.S_oeis_a285902

open OMA.S_oeis_a285902

namespace OMA.P_oeis_a285902

lemma prefix_step (n j : ℕ) :
    divisorPrefix n (j + 1) = divisorPrefix n j + (if j + 1 ∣ n then 1 else 0) := by
  unfold divisorPrefix
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : j + 1 ∣ n
  · simp [h, Finset.card_insert_of_notMem, Finset.mem_filter, Finset.mem_range]
  · simp [h]

lemma prefix_mono (n : ℕ) : Monotone (divisorPrefix n) := by
  intro j k hjk
  unfold divisorPrefix
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hjk))

lemma partition_iff (n m : ℕ) (hm : 0 < m) (ht : triangular (2 * m) ≤ n) :
    (∃ a : ℕ, n = triangular (2 * m) + (2 * m) * a) ↔
      (m ∣ n ∧ ¬ 2 * m ∣ n) := by
  have htri : triangular (2 * m) = m * (2 * m + 1) := by
    unfold triangular
    rw [show 2 * m * (2 * m + 1) = 2 * (m * (2 * m + 1)) by ring]
    omega
  rw [htri] at ht ⊢
  have hcancel (b : ℕ) : (2 * m ∣ m * b) ↔ 2 ∣ b := by
    rw [mul_comm 2 m, mul_dvd_mul_iff_left (Nat.ne_of_gt hm)]
  constructor
  · rintro ⟨a, rfl⟩
    rw [show m * (2 * m + 1) + 2 * m * a = m * (2 * m + 1 + 2 * a) by ring]
    exact ⟨dvd_mul_right _ _, fun h => by have := (hcancel _).mp h; omega⟩
  · rintro ⟨⟨b, rfl⟩, hb⟩
    have hb' : ¬ 2 ∣ b := fun h => hb ((hcancel _).mpr h)
    have hle : 2 * m + 1 ≤ b := Nat.le_of_mul_le_mul_left ht hm
    obtain ⟨a, ha⟩ : ∃ a : ℕ, b = 2 * m + 1 + 2 * a := by
      exact ⟨(b - (2 * m + 1)) / 2, by omega⟩
    refine ⟨a, ?_⟩
    rw [ha]
    ring

lemma width_drop (n k : ℕ) (hk : 0 < k) (ht : triangular k ≤ n) :
    width n (k - 1) - width n k =
      (@ite ℕ (Even k ∧ ∃ a : ℕ, n = triangular k + k * a) (Classical.propDecidable _) 1 0) := by
  classical
  have hs : divisorPrefix n k = divisorPrefix n (k - 1) + (if k ∣ n then 1 else 0) := by
    simpa only [show k - 1 + 1 = k by omega] using prefix_step n (k - 1)
  by_cases he : Even k
  · have he' := Nat.even_iff.mp he
    let m := k / 2
    have hkm : k = 2 * m := by dsimp [m]; omega
    have hm : 0 < m := by omega
    have hhalf : (k - 1) / 2 = m - 1 := by omega
    have hmstep : divisorPrefix n m = divisorPrefix n (m - 1) + (if m ∣ n then 1 else 0) := by
      simpa only [show m - 1 + 1 = m by omega] using prefix_step n (m - 1)
    have hmon := prefix_mono n (show m ≤ k - 1 by omega)
    have hp : (∃ a : ℕ, n = triangular k + k * a) ↔ m ∣ n ∧ ¬ k ∣ n := by
      rw [hkm]
      exact partition_iff n m hm (hkm ▸ ht)
    have hd : k ∣ n → m ∣ n := by
      rw [hkm]
      exact fun h => dvd_trans (dvd_mul_left m 2) h
    unfold width
    change divisorPrefix n (k - 1) - divisorPrefix n ((k - 1) / 2) -
      (divisorPrefix n k - divisorPrefix n m) = _
    rw [hhalf]
    by_cases h₁ : m ∣ n <;> by_cases h₂ : k ∣ n <;>
      simp [h₁, h₂, he, hp] at hs hmstep ⊢
    · omega
    · omega
    · exact (h₁ (hd h₂)).elim
    · omega
  · have he' : k % 2 ≠ 0 := fun h => he (Nat.even_iff.mpr h)
    have hh : (k - 1) / 2 = k / 2 := by omega
    unfold width
    rw [hh]
    simp only [he, false_and, if_false]
    split_ifs at hs <;> omega

end OMA.P_oeis_a285902

open OMA.P_oeis_a285902

theorem OMA.solution : type_of% @OMA.S_oeis_a285902.main := by
  classical
  intro N hN
  apply Finset.sum_congr rfl
  intro n hn
  unfold consecutivePartitions subpartPairs
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k hk
  have hmem := Finset.mem_filter.mp hk
  have hpos : 0 < k := (Finset.mem_Icc.mp hmem.1).1
  rw [Nat.card_Ioc, width_drop n k hpos hmem.2]
  by_cases h : Even k ∧ ∃ a : ℕ, n = triangular k + k * a <;> simp [h]
