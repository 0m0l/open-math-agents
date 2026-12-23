import OMAReductions.R_oeis_a253261_R1
open Nat List

theorem OMA.solution : OMA.R_oeis_a253261_R1.H2 := by
  intro p b d hp hodd hb1 hbp hd1 hall
  have a : 2 ≤ p := hp.two_le
  have o : 0 < p ^ 2 := by positivity
  set L := digits b (p ^ 2) with hL
  have e : L ≠ [] := digits_ne_nil_iff_ne_zero.2 o.ne'
  have r : L = replicate L.length d := eq_replicate_iff.2 ⟨rfl, hall⟩
  have x : d < b := digits_lt_base hb1 (hall _ (getLast_mem e) ▸ getLast_mem e)
  have f : ∀ k : ℕ, ofDigits b (replicate k d) = d * ofDigits b (replicate k 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => simp only [replicate_succ, ofDigits_cons, ih]; ring
  have v : p ^ 2 = d * ofDigits b (replicate L.length 1) := by
    conv_lhs => rw [← ofDigits_digits b (p ^ 2)]
    rw [← hL, r, length_replicate, f]
  have g : d ∣ p ^ 2 := ⟨_, v⟩
  obtain ⟨i, j, rfl⟩ := (dvd_prime_pow hp).1 g
  interval_cases i
  · simp at hd1
  · -- d = p, so the repunit equals p
    have y : ofDigits b (replicate L.length 1) = p := by
      have : p * p = p * ofDigits b (replicate L.length 1) := by rw [← pow_two, v, pow_one]
      exact (Nat.eq_of_mul_eq_mul_left hp.pos this).symm
    have hk : 1 ≤ L.length := length_pos_iff.2 e
    obtain ⟨k, hk'⟩ : ∃ k, L.length = k + 1 := ⟨L.length - 1, by omega⟩
    rw [hk', replicate_succ, ofDigits_cons] at y
    rcases k with _ | k
    · simp at y; omega
    · have : 1 ≤ ofDigits b (replicate (k + 1) 1) := by
        rw [replicate_succ, ofDigits_cons]; omega
      have : b ≤ b * ofDigits b (replicate (k + 1) 1) := Nat.le_mul_of_pos_right b this
      simp only [pow_one] at x
      omega
  · omega

