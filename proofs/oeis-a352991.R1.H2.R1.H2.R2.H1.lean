import OMAReductions.R_oeis_a352991_R1_H2_R1_H2_R2

lemma pow5_mod100_mem (a : ℕ) :
    a ^ 5 % 100 ∈ [0, 1, 7, 24, 25, 32, 43, 49, 51, 57, 68, 75, 76, 93, 99] := by
  have hcheck : ∀ r ∈ List.range 100,
      r ^ 5 % 100 ∈ [0, 1, 7, 24, 25, 32, 43, 49, 51, 57, 68, 75, 76, 93, 99] := by
    decide
  have hmod : a ^ 5 % 100 = (a % 100) ^ 5 % 100 := by
    rw [Nat.pow_mod]
  rw [hmod]
  exact hcheck (a % 100) (List.mem_range.mpr (Nat.mod_lt a (by norm_num)))

lemma concat_singleton (x : ℕ) :
    OMA.S_oeis_a352991.concat [x] = x := by
  simp [OMA.S_oeis_a352991.concat, Nat.ofDigits_digits]

lemma concat_range'_mod_self {x : ℕ} (hx : 1 ≤ x) :
    OMA.S_oeis_a352991.concat (List.range' 1 x) %
        10 ^ (Nat.digits 10 x).length = x := by
  have hsplit : List.range' 1 x = List.range' 1 (x - 1) ++ [x] := by
    have h1 : x = (x - 1) + 1 := (Nat.sub_add_cancel hx).symm
    conv_lhs => rw [h1, List.range'_concat]
    simp; omega
  rw [hsplit]
  simpa [concat_singleton] using
    OMA.R_oeis_a352991_R1_H2_R1.tail_eq (List.range' 1 (x - 1)) [x]

lemma mod_pow_of_tail {x c p d m : ℕ} (hx : 1 ≤ x) (hd : d ≤ (Nat.digits 10 x).length)
    (hm : m ∣ 10 ^ d)
    (ht : c ^ p % 10 ^ (Nat.digits 10 (OMA.S_oeis_a352991.concat (List.range' 1 x))).length =
      OMA.S_oeis_a352991.concat (List.range' 1 x)) :
    c ^ p % m = x % m := by
  set T := OMA.S_oeis_a352991.concat (List.range' 1 x)
  have hTx : T % 10 ^ (Nat.digits 10 x).length = x := concat_range'_mod_self hx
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

theorem OMA.solution : OMA.R_oeis_a352991_R1_H2_R1_H2_R2.H1 := by
  intro m r x b _ _ _ _ _ _ _ htail hx10 hnot
  obtain ⟨c, hc⟩ := htail
  have hd : 2 ≤ (Nat.digits 10 x).length := by
    by_contra hlt
    have h1 : (Nat.digits 10 x).length ≤ 1 := by omega
    have hxlt : x < 10 ^ 1 := (Nat.digits_length_le_iff (by norm_num) x).1 h1
    omega
  have hmod : c ^ 5 % 100 = x % 100 :=
    mod_pow_of_tail (by omega) hd (by norm_num) hc
  exact absurd (hmod ▸ pow5_mod100_mem c) hnot
