import OMAReductions.R_oeis_a194362_R1

/-!
Reuse the prime gaps and rational separators of the original proof.
A bound A ≤ B^x advances to q ≤ (n+1)^x if B^u ≤ A^v and l^v < n^u:
then x*v ≥ u, so any prime in the nth interval must exceed l.
All gap and power checks use natural numbers.
-/

open OMA.S_oeis_a194362

theorem OMA.solution : OMA.R_oeis_a194362_R1.H2 := by
  intro x hx
  have advance (n l q u v : ℕ) {A B : ℕ} (prev : (A : ℝ) ≤ (B : ℝ) ^ x)
      (cert : 1 < B ∧ 1 ≤ n ∧ B ^ u ≤ A ^ v ∧ l ^ v < n ^ u ∧
        ∀ i : Fin (q - l - 1), ¬ (l + 1 + i.val).Prime) :
      (q : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ x := by
    obtain ⟨hb, hn, left, right, gap⟩ := cert
    have hB : (1 : ℝ) < B := by exact_mod_cast hb
    have hu : (u : ℝ) ≤ x * v := by
      apply (Real.rpow_le_rpow_left_iff hB).mp
      rw [Real.rpow_natCast, Real.rpow_mul_natCast (by positivity)]
      exact (show (B : ℝ) ^ u ≤ (A : ℝ) ^ v by exact_mod_cast left).trans
        (pow_le_pow_left₀ (by positivity) prev v)
    obtain ⟨p, hp, hlow, hup⟩ := hx n hn
    have hl : l < p := by
      have hnv : (n : ℝ) ^ u ≤ ((n : ℝ) ^ x) ^ v := by
        rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hu
      have hlt : (l : ℝ) ^ v < (p : ℝ) ^ v :=
        (show (l : ℝ) ^ v < (n : ℝ) ^ u by exact_mod_cast right).trans_le
          (hnv.trans (pow_le_pow_left₀ (by positivity) hlow v))
      exact_mod_cast lt_of_pow_lt_pow_left₀ v (by positivity) hlt
    have hq : q ≤ p := by
      by_contra! h
      have hg := gap ⟨p - l - 1, by omega⟩
      simp only [show l + 1 + (p - l - 1) = p by omega] at hg
      exact hg hp
    push_cast
    exact (show (q : ℝ) ≤ p by exact_mod_cast hq).trans hup
  obtain ⟨p, hp, _, h⟩ := hx 1 le_rfl
  have h0 : ((2 : ℕ) : ℝ) ≤ ((2 : ℕ) : ℝ) ^ x := by
    norm_num at h ⊢
    exact (show (2 : ℝ) ≤ p by exact_mod_cast hp.two_le).trans h
  have h1 := advance 8 7 11 1 1 h0 (by decide +kernel)
  have h2 := advance 6 7 11 12 11 h1 (by decide +kernel)
  have h3 := advance 5 7 11 11 9 h2 (by decide +kernel)
  have h4 := advance 7 13 17 4 3 h3 (by decide +kernel)
  have h5 := advance 10 23 29 79 58 h4 (by decide +kernel)
  have h6 := advance 4 7 11 66 47 h5 (by decide +kernel)
  have h7 := advance 24 113 127 61 41 h6 (by decide +kernel)
  have h8 := advance 10 31 37 3 2 h7 (by decide +kernel)
  have h9 := advance 35 211 223 131 87 h8 (by decide +kernel)
  have h10 := advance 8 23 29 86 57 h9 (by decide +kernel)
  have h11 := advance 22 113 127 26 17 h10 (by decide +kernel)
  have h12 := advance 32 211 223 122 79 h11 (by decide +kernel)
  have h13 := advance 105 1327 1361 17 11 h12 (by decide +kernel)
  have h14 := advance 94 1129 1151 82 53 h13 (by decide +kernel)
  norm_num at h14
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 95))).mpr
  simpa only [Real.log_rpow (by norm_num : (0 : ℝ) < 95)] using
    Real.log_le_log (by norm_num) h14
