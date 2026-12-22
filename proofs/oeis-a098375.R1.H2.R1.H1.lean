import OMAReductions.R_oeis_a098375_R1_H2_R1
import Mathlib

private lemma filter_vsc_seven :
    (Finset.range 16).filter (fun q : ℕ => q.Prime ∧ (q - 1) ∣ 14) = ({2, 3} : Finset ℕ) := by
  ext q
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hlt, hp, hd⟩
    have hq2 := hp.two_le
    rcases (by omega :
        q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨
        q = 9 ∨ q = 10 ∨ q = 11 ∨ q = 12 ∨ q = 13 ∨ q = 14 ∨ q = 15) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · left; rfl
    · right; rfl
    all_goals
      exfalso
      first | exact absurd hd (by decide) | exact absurd hp (by norm_num)
  · rintro (rfl | rfl) <;> refine ⟨by omega, by norm_num, by omega⟩

private lemma not_agoh_15 :
    ¬ ∃ z : ℤ, (15 : ℚ) * ((15 : ℚ) ^ 14 - 1) * bernoulli 14 - 1 = 15 * z := by
  rintro ⟨z, hz⟩
  obtain ⟨I, hI⟩ := Bernoulli.vonStaudt_clausen 7
  replace hI := hI.symm
  change bernoulli 14 + ∑ p ∈ (Finset.range 16).filter (fun q => q.Prime ∧ (q - 1) ∣ 14),
    (1 : ℚ) / p = (I : ℚ) at hI
  rw [filter_vsc_seven] at hI
  have hsum23 : ∑ p ∈ ({2, 3} : Finset ℕ), (1 : ℚ) / p = 5 / 6 := by norm_num
  rw [hsum23] at hI
  have hB14 : bernoulli 14 = (I : ℚ) - 5 / 6 := by linarith
  rw [hB14] at hz
  have hz_mul : (30 : ℚ) * ((15 : ℚ) ^ 14 - 1) * (I : ℚ) - 25 * ((15 : ℚ) ^ 14 - 1) - 2 = 30 * (z : ℚ) := by
    linarith
  have hz_int : (30 : ℤ) * ((15 : ℤ) ^ 14 - 1) * I - 25 * ((15 : ℤ) ^ 14 - 1) - 2 = 30 * z := by
    exact_mod_cast hz_mul
  omega

theorem OMA.solution : OMA.R_oeis_a098375_R1_H2_R1.H1 := by
  intro n hn3 hle ⟨k, hk⟩ hsq hz
  rcases (by omega :
      n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 9 ∨ n = 11 ∨ n = 13 ∨ n = 15 ∨ n = 17 ∨ n = 19) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exfalso
    have hu : IsUnit (3 : ℕ) := hsq 3 (by decide : 3 * 3 ∣ 9)
    simp at hu
  · norm_num
  · norm_num
  · exact absurd hz not_agoh_15
  · norm_num
  · norm_num
