import OMAReductions.R_oeis_a268197_R1_H2_R1
import Mathlib

open OMA.S_oeis_a268197

private lemma set_P_finite (n : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  refine ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod
    ((Set.finite_Iic n).prod (Set.finite_Iic n)))).subset ?_
  rintro ⟨w, x, y, z⟩ ⟨_, hsum, _⟩
  dsimp only at hsum
  have hw : w ≤ w ^ 2 := Nat.le_self_pow (by norm_num) w
  have hx : x ≤ x ^ 2 := Nat.le_self_pow (by norm_num) x
  have hy : y ≤ y ^ 2 := Nat.le_self_pow (by norm_num) y
  have hz : z ≤ z ^ 2 := Nat.le_self_pow (by norm_num) z
  simp only [Set.mem_prod, Set.mem_Iic]
  exact ⟨by omega, by omega, by omega, by omega⟩

private lemma close_of_two {n : ℕ} (t1 t2 : ℕ × ℕ × ℕ × ℕ) (_ _ : ℕ)
    (hne : t1 ≠ t2)
    (h1 : P n t1.1 t1.2.1 t1.2.2.1 t1.2.2.2)
    (h2 : P n t2.1 t2.2.1 t2.2.2.1 t2.2.2.2) :
    0 < a n ∧ (a n = 1 → n ∈ ({3, 7, 15, 23, 43, 55, 463} : Finset ℕ) ∨
      (∃ k m : ℕ, m ∈ ({1, 31, 34} : Finset ℕ) ∧ n = 4 ^ k * m)) := by
  have hsub : ({t1, t2} : Set (ℕ × ℕ × ℕ × ℕ)) ⊆
      {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2} := by
    intro t ht
    rcases ht with rfl | rfl
    · exact h1
    · exact h2
  have h2le : 2 ≤ a n := by
    rw [a, ← Set.ncard_pair hne]
    exact Set.ncard_le_ncard hsub (set_P_finite n)
  exact ⟨by omega, fun h => by omega⟩

theorem OMA.solution : OMA.R_oeis_a268197_R1_H2_R1.H1 := by
  intro n hgt hle
  interval_cases n
  · exact close_of_two (1, 48, 60, 64) (1, 80, 36, 48) 101 91 (by decide) ⟨by norm_num, by norm_num, ⟨101, by norm_num⟩⟩ ⟨by norm_num, by norm_num, ⟨91, by norm_num⟩⟩
  · exact close_of_two (1, 1, 28, 96) (1, 1, 60, 80) 103 103 (by decide) ⟨by norm_num, by norm_num, ⟨103, by norm_num⟩⟩ ⟨by norm_num, by norm_num, ⟨103, by norm_num⟩⟩
  · exact close_of_two (1, 29, 85, 44) (1, 65, 76, 1) 95 73 (by decide) ⟨by norm_num, by norm_num, ⟨95, by norm_num⟩⟩ ⟨by norm_num, by norm_num, ⟨73, by norm_num⟩⟩
  · exact close_of_two (1, 51, 81, 29) (1, 69, 39, 61) 89 97 (by decide) ⟨by norm_num, by norm_num, ⟨89, by norm_num⟩⟩ ⟨by norm_num, by norm_num, ⟨97, by norm_num⟩⟩
  · exact close_of_two (1, 56, 28, 78) (1, 88, 18, 44) 101 85 (by decide) ⟨by norm_num, by norm_num, ⟨101, by norm_num⟩⟩ ⟨by norm_num, by norm_num, ⟨85, by norm_num⟩⟩
  · exact close_of_two (1, 1, 100, 2) (2, 8, 23, 97) 71 146 (by decide) ⟨by norm_num, by norm_num, ⟨71, by norm_num⟩⟩ ⟨by norm_num, by norm_num, ⟨146, by norm_num⟩⟩
  · exact close_of_two (1, 9, 94, 33) (1, 39, 78, 49) 89 97 (by decide) ⟨by norm_num, by norm_num, ⟨89, by norm_num⟩⟩ ⟨by norm_num, by norm_num, ⟨97, by norm_num⟩⟩
  · exact close_of_two (2, 2, 28, 96) (2, 2, 60, 80) 146 146 (by decide) ⟨by norm_num, by norm_num, ⟨146, by norm_num⟩⟩ ⟨by norm_num, by norm_num, ⟨146, by norm_num⟩⟩
  · exact close_of_two (1, 54, 84, 6) (2, 14, 20, 97) 77 146 (by decide) ⟨by norm_num, by norm_num, ⟨77, by norm_num⟩⟩ ⟨by norm_num, by norm_num, ⟨146, by norm_num⟩⟩
  · exact close_of_two (1, 12, 8, 99) (1, 36, 8, 93) 101 101 (by decide) ⟨by norm_num, by norm_num, ⟨101, by norm_num⟩⟩ ⟨by norm_num, by norm_num, ⟨101, by norm_num⟩⟩
