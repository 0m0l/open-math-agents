import OMAStatements.S_oeis_a249067

/- OEIS A249067, Charles R. Greathouse IV's bound. First proof: PR #12932.
   Choose the decade containing 9n. All nine nonzero digits can be realized
   at this one scale, including when n is just above its lower endpoint. -/
open OMA.S_oeis_a249067

private lemma leading {x d : ℕ} (hd : 0 < d) (ht : d < 10) (e : ℕ)
    (lo : d * 10^e ≤ x) (hi : x < (d+1) * 10^e) : firstDigit x = d := by
  induction e generalizing x with
  | zero =>
    simp only [pow_zero, mul_one] at lo hi
    have : x = d := by omega
    simp [this, firstDigit, Nat.digits_of_lt 10 d hd.ne' ht]
  | succ e ih =>
    simp only [pow_succ, ← Nat.mul_assoc] at lo hi
    have pos : 0 < d * 10^e := by positivity
    have ne := Nat.digits_ne_nil_iff_ne_zero (b := 10) (n := x / 10)
    obtain ⟨a,l,hl⟩ := List.exists_cons_of_ne_nil (ne.mpr (by omega))
    have step := ih (x := x / 10) (by omega) (by omega)
    simpa only [firstDigit, Nat.digits_def' (by decide : 1 < 10) (show 0 < x by omega),
      hl, List.getLastD_cons] using step

private lemma cover {n : ℕ} (hn : 1 ≤ n) : covers n 81 := by
  ext d
  simp only [Finset.mem_image, Finset.mem_Icc, Nat.zero_le, true_and]
  constructor
  · rintro ⟨j, _, rfl⟩
    rcases List.mem_cons.mp (List.getLastD_mem_cons (l := Nat.digits 10 (j*n)) (a := 0)) with h | h
    · exact h.le.trans (by decide)
    · exact Nat.le_of_lt_succ (Nat.digits_lt_base (by decide : 1 < 10) h)
  · intro hd
    obtain rfl | hpos := Nat.eq_zero_or_pos d
    · exact ⟨0, by decide, by simp [firstDigit]⟩
    let e := Nat.log 10 (9*n)
    let T := 10 ^ e
    have low : T ≤ 9*n := Nat.pow_log_le_self _ (by omega)
    have high : 9*n < T*10 := by
      simpa only [T, e, pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 10) (9*n)
    by_cases near : T ≤ n
    · refine ⟨d, by omega, leading hpos (by omega) e (Nat.mul_le_mul_left d near) ?_⟩
      change d*n < (d+1)*T
      nlinarith [Nat.mul_le_mul_left (n-T) hd, Nat.sub_add_cancel near]
    · let j := (d*T+n-1)/n
      have bound := (Nat.mul_le_mul hd low)
      have q := Nat.div_add_mod (d*T+n-1) n
      have r := Nat.mod_lt (d*T+n-1) (show 0 < n by omega)
      refine ⟨j, ?_, leading hpos (by omega) e ?_ ?_⟩
      · have : j < 82 := (Nat.div_lt_iff_lt_mul hn).mpr (by omega)
        omega
      · change d*T ≤ j*n
        rw [Nat.mul_comm j]; dsimp [j]; omega
      · change j*n < (d+1)*T
        rw [Nat.mul_comm j, Nat.add_mul, Nat.one_mul]; dsimp [j]; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a249067.main := by
  have all (n : ℕ) (hn : 1 ≤ n) : (∃ k, covers n k) ∧ a n ≤ 81 :=
    ⟨⟨81, cover hn⟩, Nat.sInf_le (cover hn)⟩
  exact ⟨⟨81, all⟩, all⟩
