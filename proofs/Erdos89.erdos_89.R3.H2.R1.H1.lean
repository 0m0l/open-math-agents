import OMAReductions.R_Erdos89_erdos_89_R3_H2_R1

-- Step Erdos89.erdos_89.R3.H2.R1.H1: hypothesis H1 of reduction Erdos89.erdos_89.R3.H2.R1
-- Credit: @oneski

open scoped EuclideanGeometry

lemma OMA_mdd_mono_R3H2R1H1 {m n : ℕ} (hmn : m ≤ n) :
    minimalDistinctDistances ℝ² m ≤ minimalDistinctDistances ℝ² n := by
  obtain ⟨P0, hP0⟩ := Infinite.exists_subset_card_eq ℝ² n
  have hne : {k : ℕ | ∃ points : Finset ℝ², points.card = n ∧ distinctDistances points = k}.Nonempty :=
    ⟨_, P0, hP0, rfl⟩
  obtain ⟨P, hP, hd⟩ := Nat.sInf_mem hne
  obtain ⟨T, hTP, hT⟩ := Finset.exists_subset_card_eq (s := P) (n := m) (by omega)
  have h1 : minimalDistinctDistances ℝ² m ≤ distinctDistances T :=
    Nat.sInf_le ⟨T, hT, rfl⟩
  have h2 : distinctDistances T ≤ distinctDistances P := by
    unfold distinctDistances distanceSet
    exact Finset.card_le_card (Finset.image_subset_image (Finset.offDiag_mono hTP))
  unfold minimalDistinctDistances at *
  omega

theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3_H2_R1.H1 := by
  rintro ⟨C, k₀, h⟩
  refine ⟨2 * C, 2 ^ k₀, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by
    have := Nat.one_le_two_pow (n := k₀); omega
  set k := Nat.log 2 n with hk
  have hk0 : k₀ ≤ k := Nat.le_log_of_pow_le (by norm_num) hn
  have hlo : 2 ^ k ≤ n := Nat.pow_log_le_self 2 hn0
  have hhi : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hm := OMA_mdd_mono_R3H2R1H1 hlo
  have hk' := h k hk0
  have e1 : n ^ 2 ≤ 4 * (2 ^ k) ^ 2 := by
    rw [pow_succ] at hhi
    nlinarith
  calc n ^ 2 ≤ 4 * (2 ^ k) ^ 2 := e1
    _ ≤ 4 * (C ^ 2 * minimalDistinctDistances ℝ² (2 ^ k) ^ 2 * k) := by omega
    _ ≤ 4 * (C ^ 2 * minimalDistinctDistances ℝ² n ^ 2 * k) := by
        gcongr
    _ = (2 * C) ^ 2 * minimalDistinctDistances ℝ² n ^ 2 * k := by ring
