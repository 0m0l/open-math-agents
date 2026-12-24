import OMAReductions.R_oeis_a352991_R1_H2_R1_H3_R3

lemma concat_singleton' (x : ℕ) :
    OMA.S_oeis_a352991.concat [x] = x := by
  simp [OMA.S_oeis_a352991.concat, Nat.ofDigits_digits]

lemma concat_range'_mod_self' {x : ℕ} (hx : 1 ≤ x) :
    OMA.S_oeis_a352991.concat (List.range' 1 x) %
        10 ^ (Nat.digits 10 x).length = x := by
  have hsplit : List.range' 1 x = List.range' 1 (x - 1) ++ [x] := by
    have h1 : x = (x - 1) + 1 := (Nat.sub_add_cancel hx).symm
    conv_lhs => rw [h1, List.range'_concat]
    simp; omega
  rw [hsplit]
  simpa [concat_singleton'] using
    OMA.R_oeis_a352991_R1_H2_R1.tail_eq (List.range' 1 (x - 1)) [x]

lemma mod_pow_of_tail' {x c p d m : ℕ} (hx : 1 ≤ x) (hd : d ≤ (Nat.digits 10 x).length)
    (hm : m ∣ 10 ^ d)
    (ht : c ^ p % 10 ^ (Nat.digits 10 (OMA.S_oeis_a352991.concat (List.range' 1 x))).length =
      OMA.S_oeis_a352991.concat (List.range' 1 x)) :
    c ^ p % m = x % m := by
  set T := OMA.S_oeis_a352991.concat (List.range' 1 x)
  have hTx : T % 10 ^ (Nat.digits 10 x).length = x := concat_range'_mod_self' hx
  have hxT : x ≤ T := by
    rw [← hTx]
    exact Nat.mod_le T _
  have hlen : (Nat.digits 10 x).length ≤ (Nat.digits 10 T).length :=
    (Nat.digits_length_le_iff (by norm_num) x).2
      (lt_of_le_of_lt hxT (Nat.lt_base_pow_length_digits (by norm_num)))
  have hm1 : m ∣ 10 ^ (Nat.digits 10 x).length :=
    dvd_trans hm (Nat.pow_dvd_pow 10 hd)
  have hm2 : m ∣ 10 ^ (Nat.digits 10 T).length :=
    dvd_trans hm1 (Nat.pow_dvd_pow 10 hlen)
  calc
    c ^ p % m = (c ^ p % 10 ^ (Nat.digits 10 T).length) % m := (Nat.mod_mod_of_dvd _ hm2).symm
    _ = T % m := by rw [ht]
    _ = (T % 10 ^ (Nat.digits 10 x).length) % m := (Nat.mod_mod_of_dvd _ hm1).symm
    _ = x % m := by rw [hTx]

lemma prime_dvd_pow4_of_mod_eq {q c p x : ℕ} (hq : q.Prime) (hp4 : 4 ≤ p)
    (hmod : c ^ p % q ^ 4 = x % q ^ 4) (hdx : q ∣ x) : q ^ 4 ∣ x := by
  have hd_cp : q ∣ c ^ p := by
    have h1 : q ∣ q ^ 4 := dvd_pow_self q (by norm_num)
    have h2 : c ^ p % q = x % q := by
      have := congrArg (fun t => t % q) hmod
      simpa [Nat.mod_mod_of_dvd _ h1] using this
    exact Nat.dvd_of_mod_eq_zero (h2.trans (Nat.mod_eq_zero_of_dvd hdx))
  have hd_c : q ∣ c := hq.dvd_of_dvd_pow hd_cp
  have hd_cp4 : q ^ 4 ∣ c ^ p :=
    dvd_trans (Nat.pow_dvd_pow q hp4) (pow_dvd_pow_of_dvd hd_c p)
  exact Nat.dvd_of_mod_eq_zero (hmod.symm.trans (Nat.mod_eq_zero_of_dvd hd_cp4))

theorem OMA.solution : OMA.R_oeis_a352991_R1_H2_R1_H3_R3.H1 := by
  intro m r x b p _ _ _ _ hp7 _ _ _ _ htail hx1000 hnot
  obtain ⟨c, hc⟩ := htail
  have hd : 4 ≤ (Nat.digits 10 x).length := by
    by_contra hlt
    have h3 : (Nat.digits 10 x).length ≤ 3 := by omega
    have hxlt : x < 10 ^ 3 := (Nat.digits_length_le_iff (by norm_num) x).1 h3
    omega
  have h16 : c ^ p % 16 = x % 16 :=
    mod_pow_of_tail' (by omega) hd (by norm_num) hc
  have h625 : c ^ p % 625 = x % 625 :=
    mod_pow_of_tail' (by omega) hd (by norm_num) hc
  exfalso
  apply hnot
  constructor
  · by_cases he : x % 2 = 0
    · left
      exact Nat.mod_eq_zero_of_dvd
        (prime_dvd_pow4_of_mod_eq (by decide : Nat.Prime 2) (by omega) h16 (Nat.dvd_of_mod_eq_zero he))
    · right; omega
  · by_cases h5 : x % 5 = 0
    · left
      exact Nat.mod_eq_zero_of_dvd
        (prime_dvd_pow4_of_mod_eq (by decide : Nat.Prime 5) (by omega) h625 (Nat.dvd_of_mod_eq_zero h5))
    · right; exact h5
