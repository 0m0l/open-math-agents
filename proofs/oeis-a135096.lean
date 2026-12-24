import OMAStatements.S_oeis_a135096

open OMA.S_oeis_a135096

namespace OMA.P_oeis_a135096

lemma cube_eq (m : ℕ) :
    ((m : ℝ) ^ (4 / 3 : ℝ)) ^ (3 : ℕ) = (m : ℝ) ^ (4 : ℕ) := by
  have he : (4 / 3 : ℝ) * 3 = 4 := by norm_num
  calc
    _ = ((m : ℝ) ^ (4 / 3 : ℝ)) ^ (3 : ℝ) := (Real.rpow_natCast _ 3).symm
    _ = (m : ℝ) ^ (4 : ℝ) := by
      rw [← Real.rpow_mul (by positivity), he]
    _ = _ := Real.rpow_natCast _ 4

lemma floor_calc (m k : ℕ)
    (hl : (k : ℝ) ^ 3 ≤ (m : ℝ) ^ 4)
    (hu : ((m : ℝ) ^ 4) < ((k : ℝ) + 1) ^ 3) :
    ⌊(m : ℝ) ^ (4 / 3 : ℝ)⌋₊ = k := by
  have hm : 0 ≤ (m : ℝ) ^ (4 / 3 : ℝ) := by positivity
  apply (Nat.floor_eq_iff hm).2
  constructor
  · apply (pow_le_pow_iff_left₀ (by positivity) hm (by decide : (3 : ℕ) ≠ 0)).1
    rw [cube_eq]
    exact hl
  · apply (pow_lt_pow_iff_left₀ hm (by positivity) (by decide : (3 : ℕ) ≠ 0)).1
    rw [cube_eq]
    exact hu

end OMA.P_oeis_a135096

open OMA.P_oeis_a135096

theorem OMA.solution : type_of% @OMA.S_oeis_a135096.main := by
  intro L U hL hU
  refine ⟨4 / 3, ⟨le_trans hL (by norm_num), le_trans (by norm_num) hU⟩,
    22, by decide, ?_⟩
  rintro ⟨m, p, hp, he⟩
  have h10 := floor_calc 10 21 (by norm_num) (by norm_num)
  have hm : m < 10 := by
    by_contra! h
    have hr : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
    have hmono := Nat.floor_mono (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 10)
      hr (by norm_num : (0 : ℝ) ≤ 4 / 3))
    rw [show (10 : ℝ) = (↑(10 : ℕ) : ℝ) by norm_num, h10] at hmono
    have hp2 := hp.two_le
    omega
  have h0 := floor_calc 0 0 (by norm_num) (by norm_num)
  have h1 := floor_calc 1 1 (by norm_num) (by norm_num)
  have h2 := floor_calc 2 2 (by norm_num) (by norm_num)
  have h3 := floor_calc 3 4 (by norm_num) (by norm_num)
  have h4 := floor_calc 4 6 (by norm_num) (by norm_num)
  have h5 := floor_calc 5 8 (by norm_num) (by norm_num)
  have h6 := floor_calc 6 10 (by norm_num) (by norm_num)
  have h7 := floor_calc 7 13 (by norm_num) (by norm_num)
  have h8 := floor_calc 8 16 (by norm_num) (by norm_num)
  have h9 := floor_calc 9 18 (by norm_num) (by norm_num)
  have hp' : p = 22 - ⌊(m : ℝ) ^ (4 / 3 : ℝ)⌋₊ := by omega
  rw [hp'] at hp
  interval_cases m <;>
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] at hp <;>
    norm_num at hp
