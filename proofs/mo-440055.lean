import OMAStatements.S_mo_440055
import Mathlib
open Filter Set

theorem OMA.solution : type_of% @OMA.S_mo_440055.main := by
  set x := fun n : ℕ => Int.fract ((2 : ℝ) ^ n * Real.sqrt 2)
  have P n : 0 < x n := (Int.fract_nonneg _).lt_of_ne fun h =>
    (irrational_sqrt_two.natCast_mul (m := 2 ^ n) (by positivity)).ne_int ⌊(2 : ℝ) ^ n * Real.sqrt 2⌋
      (by push_cast; linarith [Int.self_sub_floor ((2 : ℝ) ^ n * Real.sqrt 2)])
  have S n : x (n + 1) = 2 * x n - if x n < 1 / 2 then 0 else 1 := by
    have h := Int.self_sub_floor ((2 : ℝ) ^ n * Real.sqrt 2)
    have := Int.fract_lt_one ((2 : ℝ) ^ n * Real.sqrt 2)
    have := P n
    simp only [x, pow_succ, mul_right_comm _ (2 : ℝ), Int.fract_eq_iff] at *
    split_ifs
    · exact ⟨by linarith, by linarith, 2 * ⌊(2 : ℝ) ^ n * Real.sqrt 2⌋, by push_cast; linarith⟩
    · exact ⟨by linarith, by linarith, 2 * ⌊(2 : ℝ) ^ n * Real.sqrt 2⌋ + 1, by push_cast; linarith⟩
  have F : ∃ᶠ n in atTop, x n ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
    intro h
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    have K k : min (x (N + k)) (1 - x (N + k)) = 2 ^ k * min (x N) (1 - x N) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have := hN (N + k) (by omega)
        rw [pow_succ, mul_comm _ (2 : ℝ), mul_assoc, ← ih, ← add_assoc, S]
        simp only [mem_Icc, not_and_or, not_le] at this
        rcases this with h | h <;> split_ifs <;> simp only [min_def] <;> split_ifs <;> linarith
    have hc : 0 < min (x N) (1 - x N) := lt_min (P N) (by linarith [Int.fract_lt_one ((2 : ℝ) ^ N * Real.sqrt 2)])
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / min (x N) (1 - x N)) one_lt_two
    rw [div_lt_iff₀ hc] at hk
    linarith [K k, min_le_left (x (N + k)) (1 - x (N + k)), min_le_right (x (N + k)) (1 - x (N + k))]
  have C : IsClosed {q : ℝ × ℝ | q.2 = 2 * q.1 ∨ q.2 = 2 * q.1 - 1} :=
    (isClosed_eq continuous_snd (by fun_prop)).union (isClosed_eq continuous_snd (by fun_prop))
  have G : ∃ᶠ n in atTop, (x n, x (n + 1)) ∈ (Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Icc (0 : ℝ) 1) ∩ {q : ℝ × ℝ | q.2 = 2 * q.1 ∨ q.2 = 2 * q.1 - 1} :=
    F.mono fun n hn => ⟨⟨hn, (P _).le, (Int.fract_lt_one _).le⟩, by rw [mem_setOf_eq, S]; split_ifs <;> simp⟩
  obtain ⟨p, ⟨⟨⟨h1, h2⟩, -⟩, h⟩, hp⟩ := ((isCompact_Icc.prod isCompact_Icc).inter_right C).exists_mapClusterPt_of_frequently G
  refine ⟨p.1, p.2, fun e => by rcases h with h | h <;> linarith,
    hp.continuousAt_comp continuous_fst.continuousAt, (hp.continuousAt_comp continuous_snd.continuousAt).of_comp (tendsto_add_atTop_nat 1)⟩
