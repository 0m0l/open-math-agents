import OMAStatements.S_mo_384541
import Mathlib

open OMA.S_mo_384541

theorem OMA.solution : type_of% @OMA.S_mo_384541.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N t hN ht
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have hsqN : (Real.sqrt N) ^ 2 = (N : ℝ) := Real.sq_sqrt (le_of_lt hNr)
    have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNr
    have hself : nagataSelf N t = 9 - (N : ℝ) * t ^ 2 := by
      unfold nagataSelf blPair
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    refine ⟨hself, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hself]
      constructor
      · intro h
        have hlt : t ^ 2 < (3 / Real.sqrt N) ^ 2 := by
          rw [div_pow, hsqN]; norm_num
          have : (N : ℝ) * t ^ 2 < 9 := by linarith
          exact (lt_div_iff₀' hNr).mpr this
        nlinarith [div_pos (by norm_num : (0 : ℝ) < 3) hsqrt_pos]
      · intro h
        have hlt : t ^ 2 < (3 / Real.sqrt N) ^ 2 :=
          pow_lt_pow_left₀ h ht (by norm_num)
        rw [div_pow, hsqN] at hlt; norm_num at hlt
        have : (N : ℝ) * t ^ 2 < 9 := (lt_div_iff₀' hNr).mp hlt
        linarith
    · rw [hself]
      constructor
      · intro h
        have heq : t ^ 2 = (3 / Real.sqrt N) ^ 2 := by
          rw [div_pow, hsqN]
          exact eq_div_of_mul_eq hNr.ne' (by linarith)
        have hfac : (t - 3 / Real.sqrt N) * (t + 3 / Real.sqrt N) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h1 | h2
        · linarith
        · linarith [div_pos (by norm_num : (0 : ℝ) < 3) hsqrt_pos]
      · intro h
        rw [h, div_pow, hsqN]
        field_simp [hNr.ne']
        ring
    · simp [blPair]
    · intro j
      simp [blPair]
    · unfold blPair
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
  · intro N d m hN hd hS hlt
    dsimp only
    set S : ℕ := ∑ j : Fin N, m j
    have hSr : (0 : ℝ) < S := by exact_mod_cast hS
    have hSq : (0 : ℚ) < S := by exact_mod_cast hS
    have hdr : (0 : ℝ) < d := by exact_mod_cast hd
    have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hsqN : (Real.sqrt N) ^ 2 = (N : ℝ) := Real.sq_sqrt (le_of_lt hNr)
    have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNr
    have hcast : (((3 * d : ℚ) / (S : ℚ) : ℚ) : ℝ) = 3 * (d : ℝ) / (S : ℝ) := by push_cast; rfl
    have hlt_r : (N : ℝ) * (d : ℝ) ^ 2 < (S : ℝ) ^ 2 := by exact_mod_cast hlt
    have hpos : 0 < (((3 * d : ℚ) / (S : ℚ) : ℚ) : ℝ) := by
      rw [hcast]; positivity
    have hbd : (((3 * d : ℚ) / (S : ℚ) : ℚ) : ℝ) < 3 / Real.sqrt N := by
      rw [hcast]
      have hsq_lt : (3 * (d : ℝ) / (S : ℝ)) ^ 2 < (3 / Real.sqrt N) ^ 2 := by
        rw [div_pow, div_pow, hsqN, div_lt_div_iff₀ (pow_pos hSr 2) hNr]
        linarith
      nlinarith [div_pos (by norm_num : (0 : ℝ) < 3) hsqrt_pos, div_pos (by positivity : (0 : ℝ) < 3 * d) hSr]
    have hzero : nagataCurve (((3 * d : ℚ) / (S : ℚ) : ℚ) : ℝ) (d : ℝ) (fun j => (m j : ℝ)) = 0 := by
      rw [hcast]
      unfold nagataCurve blPair
      rw [← Finset.mul_sum]
      have hsum_cast : (∑ j : Fin N, (m j : ℝ)) = (S : ℝ) := by
        dsimp only [S]; push_cast; rfl
      rw [hsum_cast]
      field_simp [hSr.ne']
      ring
    have hbig : 0 < nagataSelf N (((3 * d : ℚ) / (S : ℚ) : ℚ) : ℝ) := by
      rw [hcast]
      unfold nagataSelf blPair
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsq : (N : ℝ) * (3 * (d : ℝ) / (S : ℝ)) ^ 2 < 9 := by
        rw [div_pow]
        have : (N : ℝ) * ((3 * (d : ℝ)) ^ 2 / (S : ℝ) ^ 2) = 9 * ((N : ℝ) * (d : ℝ) ^ 2) / (S : ℝ) ^ 2 := by ring
        rw [this, div_lt_iff₀ (pow_pos hSr 2)]
        linarith
      linarith
    have hmul : (S : ℚ) * ((3 * d : ℚ) / (S : ℚ)) = 3 * d := by
      field_simp [hSq.ne']
    exact ⟨hpos, hbd, hzero, hbig, hmul⟩
  · intro N d m hN hm
    have hNq : (0 : ℚ) < N := by exact_mod_cast hN
    constructor
    · intro h
      have h' : (N : ℚ) * (d : ℚ) ^ 2 < (N : ℚ) * ((N : ℚ) * (m : ℚ) ^ 2) := by
        push_cast at h; linarith
      have hd' : (d : ℚ) ^ 2 < (N : ℚ) * (m : ℚ) ^ 2 := lt_of_mul_lt_mul_left h' (le_of_lt hNq)
      exact_mod_cast hd'
    · intro h
      have hd' : (d : ℚ) ^ 2 < (N : ℚ) * (m : ℚ) ^ 2 := by exact_mod_cast h
      have h' : (N : ℚ) * (d : ℚ) ^ 2 < (N : ℚ) * ((N : ℚ) * (m : ℚ) ^ 2) :=
        mul_lt_mul_of_pos_left hd' hNq
      push_cast; linarith
  · constructor
    · unfold nagataSelf blPair; norm_num
    · unfold nagataCurve blPair; norm_num
  · intro N t hN ht
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have hsqN : (Real.sqrt N) ^ 2 = (N : ℝ) := Real.sq_sqrt (le_of_lt hNr)
    have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNr
    have heq : blPair 6 (fun _ : Fin N => t + 1) 6 (fun _ : Fin N => t + 1) =
        36 - (N : ℝ) * (t + 1) ^ 2 := by
      unfold blPair
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    refine ⟨heq, ?_⟩
    rw [heq]
    constructor
    · intro h
      have hlt : (t + 1) ^ 2 < (6 / Real.sqrt N) ^ 2 := by
        rw [div_pow, hsqN]
        exact (lt_div_iff₀' hNr).mpr (by linarith)
      have ht1 : t + 1 < 6 / Real.sqrt N := by
        nlinarith [div_pos (by norm_num : (0 : ℝ) < 6) hsqrt_pos]
      linarith
    · intro h
      have ht1 : t + 1 < 6 / Real.sqrt N := by linarith
      have hlt : (t + 1) ^ 2 < (6 / Real.sqrt N) ^ 2 :=
        pow_lt_pow_left₀ ht1 (by linarith) (by norm_num)
      rw [div_pow, hsqN] at hlt; norm_num at hlt
      have : (N : ℝ) * (t + 1) ^ 2 < 36 := (lt_div_iff₀' hNr).mp hlt
      linarith
  · intro N hN
    have hNr : (10 : ℝ) ≤ N := by exact_mod_cast hN
    have hNpos : (0 : ℝ) < N := by linarith
    have hsqN : (Real.sqrt N) ^ 2 = (N : ℝ) := Real.sq_sqrt (le_of_lt hNpos)
    have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
    have hgt3 : 3 < Real.sqrt N := by
      nlinarith [hsqN, hNr]
    constructor
    · rw [div_lt_div_iff₀ hNpos hsqrt_pos]
      have : 3 * (Real.sqrt N) ^ 2 = 3 * (N : ℝ) := by rw [hsqN]
      nlinarith
    · have hlt1 : 3 / Real.sqrt N < 1 := (div_lt_one hsqrt_pos).mpr hgt3
      have hdiff : 6 / Real.sqrt N - 3 / Real.sqrt N = 3 / Real.sqrt N := by ring
      linarith
