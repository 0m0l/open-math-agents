import OMAReductions.R_oeis_a181901_R1_H2_R1
namespace OMA.lts_a181901_h2_r1_h1
open OMA.S_oeis_a181901

lemma p_one : p 1 = 2 := by
  rw [show p 1 = Nat.nth Nat.Prime 0 from rfl, Nat.nth_prime_zero_eq_two]

lemma p_two : p 2 = 3 := by
  rw [show p 2 = Nat.nth Nat.Prime 1 from rfl, Nat.nth_prime_one_eq_three]

lemma p_three : p 3 = 5 := by
  rw [show p 3 = Nat.nth Nat.Prime 2 from rfl, Nat.nth_prime_two_eq_five]

lemma p_four : p 4 = 7 := by
  rw [show p 4 = Nat.nth Nat.Prime 3 from rfl, Nat.nth_prime_three_eq_seven]

lemma p_five : p 5 = 11 := by
  rw [show p 5 = Nat.nth Nat.Prime 4 from rfl, Nat.nth_prime_four_eq_eleven]

lemma nth_count_eq (q k : ℕ) (hq : Nat.Prime q) (hc : Nat.count Nat.Prime q = k) :
    Nat.nth Nat.Prime k = q := by
  rw [← hc]
  exact Nat.nth_count hq

lemma p_six : p 6 = 13 := by
  have hc : Nat.count Nat.Prime 13 = 5 := by decide
  have h := nth_count_eq 13 5 (by norm_num) hc
  rw [show p 6 = Nat.nth Nat.Prime 5 from rfl]
  exact h

lemma p_seven : p 7 = 17 := by
  have hc : Nat.count Nat.Prime 17 = 6 := by decide
  have h := nth_count_eq 17 6 (by norm_num) hc
  rw [show p 7 = Nat.nth Nat.Prime 6 from rfl]
  exact h

lemma p_eight : p 8 = 19 := by
  have hc : Nat.count Nat.Prime 19 = 7 := by decide
  have h := nth_count_eq 19 7 (by norm_num) hc
  rw [show p 8 = Nat.nth Nat.Prime 7 from rfl]
  exact h

lemma p_nine : p 9 = 23 := by
  have hc : Nat.count Nat.Prime 23 = 8 := by decide
  have h := nth_count_eq 23 8 (by norm_num) hc
  rw [show p 9 = Nat.nth Nat.Prime 8 from rfl]
  exact h

lemma s_zero : s 0 = 0 := by simp [s]

theorem adjacent (k : ℕ) : s (k + 1) + s k = (p (k + 1) : ℤ) := by
  classical
  have hI : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnew : k + 1 ∉ Finset.Icc 1 k := by
    simp [Finset.mem_Icc]
  have hs : (∑ j ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (k + 1 - j) * (p j : ℤ)) = -s k := by
    rw [s, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := (Finset.mem_Icc.mp hj).2
    rw [show k + 1 - j = k - j + 1 by omega, pow_succ]
    ring
  rw [show s (k + 1) = (p (k + 1) : ℤ) - s k by
    unfold s
    rw [hI, Finset.sum_insert hnew, hs]
    simp [s, sub_eq_add_neg]]
  ring


lemma s_one : s 1 = 2 := by
  have h := adjacent 0
  rw [s_zero, p_one] at h
  norm_num at h ⊢
  omega

lemma s_two : s 2 = 1 := by
  have h := adjacent 1
  rw [s_one, p_two] at h
  norm_num at h ⊢
  omega

lemma s_three : s 3 = 4 := by
  have h := adjacent 2
  rw [s_two, p_three] at h
  norm_num at h ⊢
  omega

lemma s_four : s 4 = 3 := by
  have h := adjacent 3
  rw [s_three, p_four] at h
  norm_num at h ⊢
  omega

lemma s_five : s 5 = 8 := by
  have h := adjacent 4
  rw [s_four, p_five] at h
  norm_num at h ⊢
  omega

lemma s_six : s 6 = 5 := by
  have h := adjacent 5
  rw [s_five, p_six] at h
  norm_num at h ⊢
  omega

lemma s_seven : s 7 = 12 := by
  have h := adjacent 6
  rw [s_six, p_seven] at h
  norm_num at h ⊢
  omega

lemma s_eight : s 8 = 7 := by
  have h := adjacent 7
  rw [s_seven, p_eight] at h
  norm_num at h ⊢
  omega

lemma s_nine : s 9 = 16 := by
  have h := adjacent 8
  rw [s_eight, p_nine] at h
  norm_num at h ⊢
  omega

lemma sep_2_4 : Separates 2 4 := by
  intro i k hi hik hk
  have hiN : i ≤ 2 := by omega
  interval_cases i <;> interval_cases k <;>
    first
      | omega
      | (simp only [s_one, s_two, s_three, s_four, s_five, s_six, s_seven, s_eight, s_nine]; decide)

lemma not_sep_2 : ∀ m : ℕ, 0 < m → m < 4 → ¬ Separates 2 m := by
  intro m hm0 hmc
  interval_cases m
  · intro h
    have hc := h 1 2 (by decide) (by decide) (by decide)
    rw [s_one, s_two] at hc
    exact hc (by decide)
  · intro h
    have hc := h 1 2 (by decide) (by decide) (by decide)
    rw [s_one, s_two] at hc
    exact hc (by decide)
  · intro h
    have hc := h 1 2 (by decide) (by decide) (by decide)
    rw [s_one, s_two] at hc
    exact hc (by decide)

lemma sep_4_9 : Separates 4 9 := by
  intro i k hi hik hk
  have hiN : i ≤ 4 := by omega
  interval_cases i <;> interval_cases k <;>
    first
      | omega
      | (simp only [s_one, s_two, s_three, s_four, s_five, s_six, s_seven, s_eight, s_nine]; decide)

lemma not_sep_4 : ∀ m : ℕ, 0 < m → m < 9 → ¬ Separates 4 m := by
  intro m hm0 hmc
  interval_cases m
  · intro h
    have hc := h 1 2 (by decide) (by decide) (by decide)
    rw [s_one, s_two] at hc
    exact hc (by decide)
  · intro h
    have hc := h 1 2 (by decide) (by decide) (by decide)
    rw [s_one, s_two] at hc
    exact hc (by decide)
  · intro h
    have hc := h 1 2 (by decide) (by decide) (by decide)
    rw [s_one, s_two] at hc
    exact hc (by decide)
  · intro h
    have hc := h 1 3 (by decide) (by decide) (by decide)
    rw [s_one, s_three] at hc
    exact hc (by decide)
  · intro h
    have hc := h 1 4 (by decide) (by decide) (by decide)
    rw [s_one, s_four] at hc
    exact hc (by decide)
  · intro h
    have hc := h 1 2 (by decide) (by decide) (by decide)
    rw [s_one, s_two] at hc
    exact hc (by decide)
  · intro h
    have hc := h 3 4 (by decide) (by decide) (by decide)
    rw [s_three, s_four] at hc
    exact hc (by decide)
  · intro h
    have hc := h 1 3 (by decide) (by decide) (by decide)
    rw [s_one, s_three] at hc
    exact hc (by decide)

lemma sep_9_25 : Separates 9 25 := by
  intro i k hi hik hk
  have hiN : i ≤ 9 := by omega
  interval_cases i <;> interval_cases k <;>
    first
      | omega
      | (simp only [s_one, s_two, s_three, s_four, s_five, s_six, s_seven, s_eight, s_nine]; decide)

lemma not_sep_9 : ∀ m : ℕ, 0 < m → m < 25 → ¬ Separates 9 m := by
  intro m hm0 hmc
  interval_cases m
  · intro h
    have hc := h 1 2 (by decide) (by decide) (by decide)
    rw [s_one, s_two] at hc
    exact hc (by decide)
  · intro h
    have hc := h 1 2 (by decide) (by decide) (by decide)
    rw [s_one, s_two] at hc
    exact hc (by decide)
  · intro h
    have hc := h 1 2 (by decide) (by decide) (by decide)
    rw [s_one, s_two] at hc
    exact hc (by decide)
  · intro h
    have hc := h 1 3 (by decide) (by decide) (by decide)
    rw [s_one, s_three] at hc
    exact hc (by decide)
  · intro h
    have hc := h 1 4 (by decide) (by decide) (by decide)
    rw [s_one, s_four] at hc
    exact hc (by decide)
  · intro h
    have hc := h 1 2 (by decide) (by decide) (by decide)
    rw [s_one, s_two] at hc
    exact hc (by decide)
  · intro h
    have hc := h 1 6 (by decide) (by decide) (by decide)
    rw [s_one, s_six] at hc
    exact hc (by decide)
  · intro h
    have hc := h 1 3 (by decide) (by decide) (by decide)
    rw [s_one, s_three] at hc
    exact hc (by decide)
  · intro h
    have hc := h 1 8 (by decide) (by decide) (by decide)
    rw [s_one, s_eight] at hc
    exact hc (by decide)
  · intro h
    have hc := h 1 4 (by decide) (by decide) (by decide)
    rw [s_one, s_four] at hc
    exact hc (by decide)
  · intro h
    have hc := h 2 7 (by decide) (by decide) (by decide)
    rw [s_two, s_seven] at hc
    exact hc (by decide)
  · intro h
    have hc := h 1 3 (by decide) (by decide) (by decide)
    rw [s_one, s_three] at hc
    exact hc (by decide)
  · intro h
    have hc := h 2 7 (by decide) (by decide) (by decide)
    rw [s_two, s_seven] at hc
    exact hc (by decide)
  · intro h
    have hc := h 1 6 (by decide) (by decide) (by decide)
    rw [s_one, s_six] at hc
    exact hc (by decide)
  · intro h
    have hc := h 1 5 (by decide) (by decide) (by decide)
    rw [s_one, s_five] at hc
    exact hc (by decide)
  · intro h
    have hc := h 2 4 (by decide) (by decide) (by decide)
    rw [s_two, s_four] at hc
    exact hc (by decide)
  · intro h
    have hc := h 2 9 (by decide) (by decide) (by decide)
    rw [s_two, s_nine] at hc
    exact hc (by decide)
  · intro h
    have hc := h 1 8 (by decide) (by decide) (by decide)
    rw [s_one, s_eight] at hc
    exact hc (by decide)
  · intro h
    have hc := h 4 9 (by decide) (by decide) (by decide)
    rw [s_four, s_nine] at hc
    exact hc (by decide)
  · intro h
    have hc := h 1 5 (by decide) (by decide) (by decide)
    rw [s_one, s_five] at hc
    exact hc (by decide)
  · intro h
    have hc := h 1 6 (by decide) (by decide) (by decide)
    rw [s_one, s_six] at hc
    exact hc (by decide)
  · intro h
    have hc := h 2 7 (by decide) (by decide) (by decide)
    rw [s_two, s_seven] at hc
    exact hc (by decide)
  · intro h
    have hc := h 8 9 (by decide) (by decide) (by decide)
    rw [s_eight, s_nine] at hc
    exact hc (by decide)
  · intro h
    have hc := h 1 3 (by decide) (by decide) (by decide)
    rw [s_one, s_three] at hc
    exact hc (by decide)


lemma a_two : a 2 = 4 := by
  apply le_antisymm
  · exact csInf_le (OrderBot.bddBelow _) (show (4:ℕ) ∈ {m : ℕ | 0 < m ∧ Separates 2 m} from ⟨by decide, sep_2_4⟩)
  · by_contra h
    push_neg at h
    have hex : ({m : ℕ | 0 < m ∧ Separates 2 m} : Set ℕ).Nonempty := ⟨4, by decide, sep_2_4⟩
    have hmem := csInf_mem hex
    exact not_sep_2 (a 2) hmem.1 h hmem.2

lemma a_four : a 4 = 9 := by
  apply le_antisymm
  · exact csInf_le (OrderBot.bddBelow _) (show (9:ℕ) ∈ {m : ℕ | 0 < m ∧ Separates 4 m} from ⟨by decide, sep_4_9⟩)
  · by_contra h
    push_neg at h
    have hex : ({m : ℕ | 0 < m ∧ Separates 4 m} : Set ℕ).Nonempty := ⟨9, by decide, sep_4_9⟩
    have hmem := csInf_mem hex
    exact not_sep_4 (a 4) hmem.1 h hmem.2

lemma a_nine : a 9 = 25 := by
  apply le_antisymm
  · exact csInf_le (OrderBot.bddBelow _) (show (25:ℕ) ∈ {m : ℕ | 0 < m ∧ Separates 9 m} from ⟨by decide, sep_9_25⟩)
  · by_contra h
    push_neg at h
    have hex : ({m : ℕ | 0 < m ∧ Separates 9 m} : Set ℕ).Nonempty := ⟨25, by decide, sep_9_25⟩
    have hmem := csInf_mem hex
    exact not_sep_9 (a 9) hmem.1 h hmem.2

end OMA.lts_a181901_h2_r1_h1

theorem OMA.solution : OMA.R_oeis_a181901_R1_H2_R1.H1 :=
  ⟨OMA.lts_a181901_h2_r1_h1.a_two, OMA.lts_a181901_h2_r1_h1.a_four, OMA.lts_a181901_h2_r1_h1.a_nine⟩
