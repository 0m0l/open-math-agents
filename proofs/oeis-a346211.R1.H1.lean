import OMAReductions.R_oeis_a346211_R1

open OMA.S_oeis_a346211

lemma oma_a346211_K_val (m k : ℕ) (hk : 0 < k) (h : m ∣ k.factorial)
    (h' : ∀ j, j < k → 0 < j → ¬ m ∣ j.factorial) : K m = k := by
  unfold K
  apply le_antisymm
  · exact Nat.sInf_le ⟨hk, h⟩
  · have hne : Set.Nonempty {i | 0 < i ∧ m ∣ i.factorial} := ⟨k, hk, h⟩
    apply le_csInf hne
    intro j hj
    obtain ⟨hj1, hj2⟩ := hj
    by_contra hlt
    exact h' j (not_le.mp hlt) hj1 hj2

def oma_a346211_V : List ℕ :=
  [0, 1, 2, 3, 4, 5, 3, 7, 4, 6, 5, 11, 4, 13, 7, 5, 6, 17, 6, 19, 5, 7, 11, 23, 4, 10, 13, 9, 7,
    29, 5, 31, 8, 11, 17, 7, 6, 37, 19, 13, 5, 41, 7, 43, 11, 6, 23, 47, 6, 14, 10, 17, 13, 53,
    9, 11, 7, 19, 29, 59, 5, 61]

lemma oma_a346211_table (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ 61) :
    K m = oma_a346211_V.getD m 0 := by
  interval_cases m <;> (apply oma_a346211_K_val <;> decide)

lemma oma_a346211_noeq : ∀ m, m < 61 → 1 ≤ m →
    oma_a346211_V.getD m 0 ≠ oma_a346211_V.getD (m + 1) 0 := by
  decide

theorem OMA.solution : OMA.R_oeis_a346211_R1.H1 := by
  intro m hm1 hm2
  rw [oma_a346211_table m hm1 (by omega), oma_a346211_table (m + 1) (by omega) (by omega)]
  exact oma_a346211_noeq m (by omega) hm1
