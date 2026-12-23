import OMAStatements.S_oeis_a083754

namespace OMA.R_oeis_a083754_R1

def H1 : Prop :=
  ∀ m : ℕ, 13 ≤ m → (m % 10 = 1 ∨ m % 10 = 9) →
    ∃ n : ℕ, 1 ≤ n ∧ OMA.S_oeis_a083754.a n = m

def H2 : Prop :=
  ∀ m : ℕ, 13 ≤ m → (m % 10 = 3 ∨ m % 10 = 7) →
    ∃ n : ℕ, 1 ≤ n ∧ OMA.S_oeis_a083754.a n = m

section Helpers

open OMA.S_oeis_a083754

private lemma not_prime_concat_mod_five {x m : ℕ} (hx : 1 ≤ x) (hm : m % 10 = 5) :
    ¬ (concat x m).Prime := by
  unfold concat
  intro hp
  have hne : Nat.digits 10 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have hlen : 1 ≤ (Nat.digits 10 m).length := List.length_pos_of_ne_nil hne
  have h10 : 10 ∣ 10 ^ (Nat.digits 10 m).length := dvd_pow_self 10 (by omega)
  have h5_left : 5 ∣ x * 10 ^ (Nat.digits 10 m).length :=
    dvd_mul_of_dvd_right (dvd_trans (by norm_num : 5 ∣ 10) h10) x
  have h5_right : 5 ∣ m := by omega
  have h5 : 5 ∣ x * 10 ^ (Nat.digits 10 m).length + m := dvd_add h5_left h5_right
  have hge10 : 10 ≤ 10 ^ (Nat.digits 10 m).length := by
    calc 10 = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ (Nat.digits 10 m).length := Nat.pow_le_pow_right (by omega) hlen
  have hm5 : 5 ≤ m := by omega
  have hge15 : 15 ≤ x * 10 ^ (Nat.digits 10 m).length + m := by nlinarith
  rcases hp.eq_one_or_self_of_dvd 5 h5 with h1 | h2 <;> omega

private lemma digits_len_lt_ten {m : ℕ} (h0 : 0 < m) (h10 : m < 10) :
    (Nat.digits 10 m).length = 1 := by
  rw [Nat.length_digits 10 m (by omega) (by omega)]
  have : Nat.log 10 m = 0 := Nat.log_eq_zero_iff.mpr (Or.inl h10)
  omega

private lemma digits_len_11 : (Nat.digits 10 11).length = 2 := by
  rw [Nat.length_digits 10 11 (by omega) (by omega)]
  have : Nat.log 10 11 = 1 := by
    apply Nat.log_eq_iff (by norm_num) |>.mpr
    norm_num
  omega

private lemma sInf_eq_of_cert {P : ℕ → Prop} {k : ℕ} (hk : P k) (hmin : ∀ m < k, ¬ P m) :
    sInf {m : ℕ | P m} = k :=
  le_antisymm (Nat.sInf_le hk)
    (le_csInf ⟨k, hk⟩ fun m hm => by
      by_contra hlt; push Not at hlt; exact hmin m hlt hm)

private lemma not_prime_of_mul {n a b : ℕ} (h : n = a * b) (ha : 1 < a) (hb : 1 < b) :
    ¬ n.Prime := by
  intro hp
  have hd : a ∣ n := ⟨b, h⟩
  rcases hp.eq_one_or_self_of_dvd a hd with h1 | h2 <;> nlinarith

private lemma terms_one : terms 1 = [1] := rfl

private lemma terms_two : terms 2 = [1, 3] := by
  have hcl : ∀ m, concatList [1, m] = concat 1 m := fun m => by
    simp [concatList, concat]
  have hs : sInf {m : ℕ | Odd m ∧ m ∉ [1] ∧ (concatList ([1] ++ [m])).Prime} = 3 := by
    apply sInf_eq_of_cert
    · refine ⟨by decide, by decide, ?_⟩
      change (concatList [1, 3]).Prime
      rw [hcl, concat, digits_len_lt_ten (by omega) (by omega)]
      norm_num
    · intro m hm ⟨hodd, hnot, hp⟩
      interval_cases m
      · rcases hodd with ⟨t, ht⟩; omega
      · exact hnot (by simp)
      · rcases hodd with ⟨t, ht⟩; omega
  change [1] ++ [sInf {m : ℕ | Odd m ∧ m ∉ [1] ∧ (concatList ([1] ++ [m])).Prime}] = [1, 3]
  rw [hs]; rfl

private lemma terms_three : terms 3 = [1, 3, 7] := by
  have hcl : ∀ m, concatList [1, 3, m] = concat 13 m := fun m => by
    simp only [concatList, List.foldl_cons, List.foldl_nil, concat]
    rw [digits_len_lt_ten (by omega) (by omega), digits_len_lt_ten (by omega) (by omega)]
    norm_num
  have hs : sInf {m : ℕ | Odd m ∧ m ∉ [1, 3] ∧ (concatList ([1, 3] ++ [m])).Prime} = 7 := by
    apply sInf_eq_of_cert
    · refine ⟨by decide, by decide, ?_⟩
      change (concatList [1, 3, 7]).Prime
      rw [hcl, concat, digits_len_lt_ten (by omega) (by omega)]
      norm_num
    · intro m hm ⟨hodd, hnot, hp⟩
      interval_cases m
      · rcases hodd with ⟨t, ht⟩; omega
      · exact hnot (by simp)
      · rcases hodd with ⟨t, ht⟩; omega
      · exact hnot (by simp)
      · rcases hodd with ⟨t, ht⟩; omega
      · change (concatList [1, 3, 5]).Prime at hp
        rw [hcl] at hp
        exact not_prime_concat_mod_five (by omega) (by omega) hp
      · rcases hodd with ⟨t, ht⟩; omega
  change terms 2 ++ [sInf {m : ℕ | Odd m ∧ m ∉ terms 2 ∧ (concatList (terms 2 ++ [m])).Prime}] = [1, 3, 7]
  rw [terms_two, hs]; rfl

private lemma terms_four : terms 4 = [1, 3, 7, 11] := by
  have hcl : ∀ m, concatList [1, 3, 7, m] = concat 137 m := fun m => by
    simp only [concatList, List.foldl_cons, List.foldl_nil, concat]
    rw [digits_len_lt_ten (by omega) (by omega), digits_len_lt_ten (by omega) (by omega),
      digits_len_lt_ten (by omega) (by omega)]
    norm_num
  have hs : sInf {m : ℕ | Odd m ∧ m ∉ [1, 3, 7] ∧ (concatList ([1, 3, 7] ++ [m])).Prime} = 11 := by
    apply sInf_eq_of_cert
    · refine ⟨by decide, by decide, ?_⟩
      change (concatList [1, 3, 7, 11]).Prime
      rw [hcl, concat, digits_len_11]
      norm_num
    · intro m hm ⟨hodd, hnot, hp⟩
      interval_cases m
      · rcases hodd with ⟨t, ht⟩; omega
      · exact hnot (by simp)
      · rcases hodd with ⟨t, ht⟩; omega
      · exact hnot (by simp)
      · rcases hodd with ⟨t, ht⟩; omega
      · change (concatList [1, 3, 7, 5]).Prime at hp
        rw [hcl] at hp
        exact not_prime_concat_mod_five (by omega) (by omega) hp
      · rcases hodd with ⟨t, ht⟩; omega
      · exact hnot (by simp)
      · rcases hodd with ⟨t, ht⟩; omega
      · change (concatList [1, 3, 7, 9]).Prime at hp
        rw [hcl, concat, digits_len_lt_ten (by omega) (by omega)] at hp
        exact not_prime_of_mul (a := 7) (b := 197) (by norm_num) (by omega) (by omega) hp
      · rcases hodd with ⟨t, ht⟩; omega
  change terms 3 ++ [sInf {m : ℕ | Odd m ∧ m ∉ terms 3 ∧ (concatList (terms 3 ++ [m])).Prime}] = [1, 3, 7, 11]
  rw [terms_three, hs]; rfl

private lemma terms_five : terms 5 = [1, 3, 7, 11, 9] := by
  have hcl : ∀ m, concatList [1, 3, 7, 11, m] = concat 13711 m := fun m => by
    simp only [concatList, List.foldl_cons, List.foldl_nil, concat]
    rw [digits_len_lt_ten (by omega) (by omega), digits_len_lt_ten (by omega) (by omega),
      digits_len_lt_ten (by omega) (by omega), digits_len_11]
    norm_num
  have hs : sInf {m : ℕ | Odd m ∧ m ∉ [1, 3, 7, 11] ∧ (concatList ([1, 3, 7, 11] ++ [m])).Prime} = 9 := by
    apply sInf_eq_of_cert
    · refine ⟨by decide, by decide, ?_⟩
      change (concatList [1, 3, 7, 11, 9]).Prime
      rw [hcl, concat, digits_len_lt_ten (by omega) (by omega)]
      norm_num
    · intro m hm ⟨hodd, hnot, hp⟩
      interval_cases m
      · rcases hodd with ⟨t, ht⟩; omega
      · exact hnot (by simp)
      · rcases hodd with ⟨t, ht⟩; omega
      · exact hnot (by simp)
      · rcases hodd with ⟨t, ht⟩; omega
      · change (concatList [1, 3, 7, 11, 5]).Prime at hp
        rw [hcl] at hp
        exact not_prime_concat_mod_five (by omega) (by omega) hp
      · rcases hodd with ⟨t, ht⟩; omega
      · exact hnot (by simp)
      · rcases hodd with ⟨t, ht⟩; omega
  change terms 4 ++ [sInf {m : ℕ | Odd m ∧ m ∉ terms 4 ∧ (concatList (terms 4 ++ [m])).Prime}] = [1, 3, 7, 11, 9]
  rw [terms_four, hs]; rfl

private lemma a_one : a 1 = 1 := by unfold a; rw [terms_one]; rfl
private lemma a_two : a 2 = 3 := by unfold a; rw [terms_two]; rfl
private lemma a_three : a 3 = 7 := by unfold a; rw [terms_three]; rfl
private lemma a_four : a 4 = 11 := by unfold a; rw [terms_four]; rfl
private lemma a_five : a 5 = 9 := by unfold a; rw [terms_five]; rfl

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a083754.main := by
  intro h1 h2 m hodd hm5
  by_cases hlt : m < 13
  · interval_cases m
    · exfalso; rcases hodd with ⟨t, ht⟩; omega
    · exact ⟨1, by omega, a_one⟩
    · exfalso; rcases hodd with ⟨t, ht⟩; omega
    · exact ⟨2, by omega, a_two⟩
    · exfalso; rcases hodd with ⟨t, ht⟩; omega
    · exfalso; omega
    · exfalso; rcases hodd with ⟨t, ht⟩; omega
    · exact ⟨3, by omega, a_three⟩
    · exfalso; rcases hodd with ⟨t, ht⟩; omega
    · exact ⟨5, by omega, a_five⟩
    · exfalso; rcases hodd with ⟨t, ht⟩; omega
    · exact ⟨4, by omega, a_four⟩
    · exfalso; rcases hodd with ⟨t, ht⟩; omega
  · have hmod : (m % 10 = 1 ∨ m % 10 = 9) ∨ (m % 10 = 3 ∨ m % 10 = 7) := by
      rcases hodd with ⟨t, ht⟩
      omega
    rcases hmod with h19 | h37
    · exact h1 m (by omega) h19
    · exact h2 m (by omega) h37

end OMA.R_oeis_a083754_R1
