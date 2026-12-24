import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R2_H1_R1_H2_R1

theorem OMA.aux_main : ∀ p q e : ℕ, p.Prime → q.Prime → q ≠ 2 → 0 < e → q ∣ 1 + p ^ e →
    (1 + p ^ e).factorization q =
      (p ^ (q - 1) - 1).factorization q + e.factorization q := by
  intro p q e hp hq hq2 he hd
  have : Fact q.Prime := ⟨hq⟩
  have hodd : Odd q := hq.odd_of_ne_two hq2
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  rw [Nat.factorization_def _ hq, Nat.factorization_def _ hq, Nat.factorization_def _ hq]
  have hqp : ¬ q ∣ p := by
    intro h
    have h0 : q ∣ p ^ e := dvd_pow h he.ne'
    have h1 : q ∣ (1 + p ^ e) - p ^ e := Nat.dvd_sub hd h0
    rw [Nat.add_sub_cancel] at h1
    exact hq.one_lt.ne' (Nat.dvd_one.mp h1)
  have hq2' : ¬ q ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have hpe : 2 ≤ p ^ e := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
  have hA1 : 1 < p ^ (q - 1) := Nat.one_lt_pow (by omega) hp.one_lt
  have hB1 : 1 < p ^ (2 * e) := Nat.one_lt_pow (by omega) hp.one_lt
  have hAd : q ∣ p ^ (q - 1) - 1 := by
    have hne : ((p : ℕ) : ZMod q) ≠ 0 := fun h => hqp ((ZMod.natCast_eq_zero_iff p q).mp h)
    have hf := ZMod.pow_card_sub_one_eq_one hne
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hA1.le]
    push_cast
    rw [hf, sub_self]
  have hfac : p ^ (2 * e) - 1 = (p ^ e + 1) * (p ^ e - 1) := by
    obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ p ^ e)
    have e1 : p ^ (2 * e) = p ^ e * p ^ e := by ring
    rw [e1, hy]
    have e2 : (1 + y) * (1 + y) = (1 + y + 1) * y + 1 := by ring
    rw [e2]
    simp
  have hBd : q ∣ p ^ (2 * e) - 1 := by
    rw [hfac]
    exact Dvd.dvd.mul_right (by rw [add_comm]; exact hd) _
  have hm1 : ¬ q ∣ p ^ e - 1 := by
    intro h
    have h1 : q ∣ (1 + p ^ e) - (p ^ e - 1) := Nat.dvd_sub hd h
    have e3 : (1 + p ^ e) - (p ^ e - 1) = 2 := by omega
    rw [e3] at h1
    exact hq2' h1
  have L1 := padicValNat.pow_sub_pow hodd hA1 (by simpa using hAd)
    (fun h => hqp (hq.dvd_of_dvd_pow h)) (n := 2 * e) (by omega)
  have L2 := padicValNat.pow_sub_pow hodd hB1 (by simpa using hBd)
    (fun h => hqp (hq.dvd_of_dvd_pow h)) (n := q - 1) (by omega)
  have eAB : (p ^ (q - 1)) ^ (2 * e) = (p ^ (2 * e)) ^ (q - 1) := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  rw [eAB, one_pow] at L1
  rw [one_pow] at L2
  have v2e : padicValNat q (2 * e) = padicValNat q e := by
    rw [padicValNat.mul (by norm_num) he.ne', padicValNat.eq_zero_of_not_dvd hq2', zero_add]
  have vq1 : padicValNat q (q - 1) = 0 :=
    padicValNat.eq_zero_of_not_dvd (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
  have vB : padicValNat q (p ^ (2 * e) - 1) = padicValNat q (1 + p ^ e) := by
    rw [hfac, padicValNat.mul (by omega) (by omega), padicValNat.eq_zero_of_not_dvd hm1,
      add_zero, add_comm]
  rw [v2e] at L1
  rw [vq1, vB] at L2
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H1_R1_H2_R1.H1 := OMA.aux_main
