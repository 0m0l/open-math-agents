import OMAReductions.R_oeis_a191355_R1

-- Reduction oeis-a191355.R1.H3.R1 of step oeis-a191355.R1.H3.

/-!
A palindrome k ≥ 10 ending in 9 also starts with 9. Then k^3 ends in 9 and, writing d
for the number of digits of k, has exactly 3d digits. If k^3 were a palindrome it
would start with 9, which forces k ≥ 96 * 10^(d-2) (otherwise k^3 starts with 8 or
less). For d ≥ 3 the leading triple p of k satisfies
p^3 * 10^(3d-9) ≤ k^3 < (p+1)^3 * 10^(3d-9), while a palindromic cube would have
leading triple equal to the reverse of k^3 % 1000. These intervals are disjoint
except when p is one of 965, 966, 967, 968, 996, 997, 998, 999, which remain as
hypotheses (the 96x cluster and the 99x cluster).
-/

namespace OMA.R_oeis_a191355_R1_H3_R1

open OMA.S_oeis_a191355

/-- Residual leading triples 965, 966, 967 and 968. -/
def H1 : Prop :=
  ∀ k : ℕ, 10 ≤ k → k % 10 = 9 → IsPal k →
    (k / 10 ^ ((Nat.digits 10 k).length - 3) = 965 ∨
      k / 10 ^ ((Nat.digits 10 k).length - 3) = 966 ∨
      k / 10 ^ ((Nat.digits 10 k).length - 3) = 967 ∨
      k / 10 ^ ((Nat.digits 10 k).length - 3) = 968) →
    ¬ IsPal (k ^ 3)

/-- Residual leading triples 996, 997, 998 and 999. -/
def H2 : Prop :=
  ∀ k : ℕ, 10 ≤ k → k % 10 = 9 → IsPal k →
    (k / 10 ^ ((Nat.digits 10 k).length - 3) = 996 ∨
      k / 10 ^ ((Nat.digits 10 k).length - 3) = 997 ∨
      k / 10 ^ ((Nat.digits 10 k).length - 3) = 998 ∨
      k / 10 ^ ((Nat.digits 10 k).length - 3) = 999) →
    ¬ IsPal (k ^ 3)

lemma digit_get {n i : ℕ} (_hn : n ≠ 0)
    (hi : i < (Nat.digits 10 n).length) :
    (Nat.digits 10 n)[i] = n / 10 ^ i % 10 := by
  have hget : (Nat.digits 10 n).getD i 0 = n / 10 ^ i % 10 :=
    Nat.getD_digits n i (by decide : 2 ≤ 10)
  have hlt : (Nat.digits 10 n).getD i 0 = (Nat.digits 10 n)[i] :=
    List.getD_eq_getElem (Nat.digits 10 n) 0 hi
  exact hlt.symm.trans hget

lemma pow_bounds {k d : ℕ} (hk : k ≠ 0) (hd : d = (Nat.digits 10 k).length) :
    10 ^ (d - 1) ≤ k ∧ k < 10 ^ d := by
  have hdpos : 1 ≤ d := by
    have : 0 < (Nat.digits 10 k).length :=
      (List.length_pos_iff_ne_nil).2 (Nat.digits_ne_nil_iff_ne_zero.mpr hk)
    omega
  exact ⟨(Nat.lt_digits_length_iff (by decide : 1 < 10) k).mp (by omega),
    (Nat.digits_length_le_iff (by decide : 1 < 10) k).mp (by omega)⟩

lemma pal_sym {n : ℕ} (_hn : n ≠ 0) (hpal : IsPal n)
    {i : ℕ} (hi : i < (Nat.digits 10 n).length) :
    (Nat.digits 10 n)[i] =
      (Nat.digits 10 n)[(Nat.digits 10 n).length - 1 - i] := by
  have hi' : i < (Nat.digits 10 n).reverse.length := by simp; omega
  have hrev := List.getElem_reverse (l := Nat.digits 10 n) (i := i) (h := hi')
  have hlist : Nat.digits 10 n = (Nat.digits 10 n).reverse := hpal.symm
  have hget : (Nat.digits 10 n).getD i 0 = (Nat.digits 10 n).reverse.getD i 0 := by
    conv_lhs => rw [hlist]
  have hL : (Nat.digits 10 n).getD i 0 = (Nat.digits 10 n)[i] :=
    List.getD_eq_getElem (Nat.digits 10 n) 0 hi
  have hR : (Nat.digits 10 n).reverse.getD i 0 = (Nat.digits 10 n).reverse[i] :=
    List.getD_eq_getElem (Nat.digits 10 n).reverse 0 hi'
  exact hL.symm.trans (hget.trans (hR.trans hrev))

lemma getElem_eq_of_idx {α : Type*} (l : List α) {i j : ℕ} (h : i = j)
    (hi : i < l.length) (hj : j < l.length) : l[i]'hi = l[j]'hj := by
  subst h
  rfl

/-- The leading three digits of an L-digit number, L ≥ 3. -/
lemma leading_three {n L : ℕ} (hL : 3 ≤ L)
    (_hlo : 10 ^ (L - 1) ≤ n) (_hhi : n < 10 ^ L) :
    n / 10 ^ (L - 3) =
      100 * (n / 10 ^ (L - 1)) + 10 * (n / 10 ^ (L - 2) % 10) + n / 10 ^ (L - 3) % 10 := by
  have e1 : 10 ^ (L - 1) = 10 ^ (L - 3) * 100 := by
    have : L - 1 = (L - 3) + 2 := by omega
    rw [this, pow_add]; norm_num
  have e2 : 10 ^ (L - 2) = 10 ^ (L - 3) * 10 := by
    have : L - 2 = (L - 3) + 1 := by omega
    rw [this, pow_succ, Nat.mul_comm]
  have hdiv100 : n / 10 ^ (L - 3) / 100 = n / 10 ^ (L - 1) := by
    rw [e1, Nat.div_div_eq_div_mul]
  have hdiv10 : n / 10 ^ (L - 3) / 10 = n / 10 ^ (L - 2) := by
    rw [e2, Nat.div_div_eq_div_mul]
  have hsplit100 : n / 10 ^ (L - 3) =
      100 * (n / 10 ^ (L - 3) / 100) + n / 10 ^ (L - 3) % 100 := by
    have := (Nat.div_add_mod (n / 10 ^ (L - 3)) 100).symm
    simpa [Nat.mul_comm] using this
  have hsplit10 : n / 10 ^ (L - 3) % 100 =
      10 * (n / 10 ^ (L - 3) / 10 % 10) + n / 10 ^ (L - 3) % 10 := by
    have hx := (Nat.div_add_mod (n / 10 ^ (L - 3) % 100) 10).symm
    have h1 : n / 10 ^ (L - 3) % 100 / 10 = n / 10 ^ (L - 3) / 10 % 10 :=
      Nat.mod_mul_left_div_self _ 10 10
    have h2 : n / 10 ^ (L - 3) % 100 % 10 = n / 10 ^ (L - 3) % 10 :=
      Nat.mod_mod_of_dvd _ (by decide : 10 ∣ 100)
    simpa [Nat.mul_comm, h1, h2] using hx
  calc n / 10 ^ (L - 3)
      = 100 * (n / 10 ^ (L - 3) / 100) + n / 10 ^ (L - 3) % 100 := hsplit100
    _ = 100 * (n / 10 ^ (L - 1)) + n / 10 ^ (L - 3) % 100 := by rw [hdiv100]
    _ = 100 * (n / 10 ^ (L - 1)) +
          (10 * (n / 10 ^ (L - 3) / 10 % 10) + n / 10 ^ (L - 3) % 10) := by
        rw [hsplit10]
    _ = 100 * (n / 10 ^ (L - 1)) + 10 * (n / 10 ^ (L - 3) / 10 % 10) +
          n / 10 ^ (L - 3) % 10 := by ring
    _ = 100 * (n / 10 ^ (L - 1)) + 10 * (n / 10 ^ (L - 2) % 10) +
          n / 10 ^ (L - 3) % 10 := by rw [hdiv10]


/-- Intervals for non-residual leading triples are disjoint. -/
lemma disjoint_nonresidual (p last rev : ℕ)
    (hp0 : 960 ≤ p) (hp1 : p < 1000)
    (hlast : last = (100 * (p % 10) + 10 * (p / 10 % 10) + 9) ^ 3 % 1000)
    (hrev : rev = last % 10 * 100 + last / 10 % 10 * 10 + last / 100)
    (hres : p ≠ 965 ∧ p ≠ 966 ∧ p ≠ 967 ∧ p ≠ 968 ∧
      p ≠ 996 ∧ p ≠ 997 ∧ p ≠ 998 ∧ p ≠ 999) :
    (p + 1) ^ 3 ≤ rev * 10 ^ 6 ∨ (rev + 1) * 10 ^ 6 ≤ p ^ 3 := by
  have : p ≤ 999 := Nat.lt_succ_iff.mp (by omega : p < 1000)
  interval_cases p
  · subst hlast; subst hrev; decide
  · subst hlast; subst hrev; decide
  · subst hlast; subst hrev; decide
  · subst hlast; subst hrev; decide
  · subst hlast; subst hrev; decide
  · exact (hres.1 rfl).elim
  · exact (hres.2.1 rfl).elim
  · exact (hres.2.2.1 rfl).elim
  · exact (hres.2.2.2.1 rfl).elim
  · subst hlast; subst hrev; decide
  · subst hlast; subst hrev; decide
  · subst hlast; subst hrev; decide
  · subst hlast; subst hrev; decide
  · subst hlast; subst hrev; decide
  · subst hlast; subst hrev; decide
  · subst hlast; subst hrev; decide
  · subst hlast; subst hrev; decide
  · subst hlast; subst hrev; decide
  · subst hlast; subst hrev; decide
  · subst hlast; subst hrev; decide
  · subst hlast; subst hrev; decide
  · subst hlast; subst hrev; decide
  · subst hlast; subst hrev; decide
  · subst hlast; subst hrev; decide
  · subst hlast; subst hrev; decide
  · subst hlast; subst hrev; decide
  · subst hlast; subst hrev; decide
  · subst hlast; subst hrev; decide
  · subst hlast; subst hrev; decide
  · subst hlast; subst hrev; decide
  · subst hlast; subst hrev; decide
  · subst hlast; subst hrev; decide
  · subst hlast; subst hrev; decide
  · subst hlast; subst hrev; decide
  · subst hlast; subst hrev; decide
  · subst hlast; subst hrev; decide
  · exact (hres.2.2.2.2.1 rfl).elim
  · exact (hres.2.2.2.2.2.1 rfl).elim
  · exact (hres.2.2.2.2.2.2.1 rfl).elim
  · exact (hres.2.2.2.2.2.2.2 rfl).elim

theorem main : H1 → H2 → OMA.R_oeis_a191355_R1.H3 := by
  intro h1 h2 k hk10 hk9 hpal hc
  set d := (Nat.digits 10 k).length with hd
  have hk0 : k ≠ 0 := by omega
  have hd2 : 2 ≤ d := by
    have : d = Nat.log 10 k + 1 := by
      rw [hd, Nat.length_digits 10 k (by decide) hk0]
    have : 1 ≤ Nat.log 10 k := Nat.log_mono_right (b := 10) hk10
    omega
  have ⟨hlo, hhi⟩ := pow_bounds hk0 hd
  -- leading digit of palindrome k is 9
  have hlead : k / 10 ^ (d - 1) = 9 := by
    have h0 : (Nat.digits 10 k)[0]'(by omega) = 9 := by
      simpa [hk9] using digit_get hk0 (i := 0) (by omega)
    have hsym := pal_sym hk0 hpal (i := 0) (by omega)
    have he : (Nat.digits 10 k).length - 1 - 0 = d - 1 := by omega
    have htop : (Nat.digits 10 k)[d - 1]'(by omega) = 9 := by
      have := hsym.symm
      simpa [h0, he] using this
    have hmod : k / 10 ^ (d - 1) % 10 = 9 := by
      have := digit_get hk0 (i := d - 1) (by omega)
      exact this.symm.trans htop
    have hpow : 10 ^ d = 10 ^ (d - 1) * 10 := by
      calc 10 ^ d
          = 10 ^ ((d - 1) + 1) := by congr 1; omega
        _ = 10 ^ (d - 1) * 10 := pow_succ _ _
    have hlt : k / 10 ^ (d - 1) < 10 :=
      Nat.div_lt_of_lt_mul (by
        rw [← hpow]
        exact hhi)
    have : k / 10 ^ (d - 1) % 10 = k / 10 ^ (d - 1) := Nat.mod_eq_of_lt hlt
    omega
  have h9lo : 9 * 10 ^ (d - 1) ≤ k := by
    calc 9 * 10 ^ (d - 1)
        = (k / 10 ^ (d - 1)) * 10 ^ (d - 1) := by rw [hlead]
      _ ≤ k := Nat.div_mul_le_self _ _
  have hcube_lo : 10 ^ (3 * d - 1) ≤ k ^ 3 := by
    have : (9 * 10 ^ (d - 1)) ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left h9lo 3
    have hrw : (9 * 10 ^ (d - 1)) ^ 3 = 729 * 10 ^ (3 * d - 3) := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm (d - 1)]
      have : 3 * (d - 1) = 3 * d - 3 := by omega
      rw [this]
      norm_num
    have hcmp : 10 ^ (3 * d - 1) = 100 * 10 ^ (3 * d - 3) := by
      have : 3 * d - 1 = (3 * d - 3) + 2 := by omega
      rw [this, pow_add]
      ring
    have : 100 * 10 ^ (3 * d - 3) ≤ 729 * 10 ^ (3 * d - 3) :=
      Nat.mul_le_mul_right _ (by decide : 100 ≤ 729)
    omega
  have hcube_hi : k ^ 3 < 10 ^ (3 * d) := by
    have : k ^ 3 < (10 ^ d) ^ 3 := Nat.pow_lt_pow_left hhi (by decide : 3 ≠ 0)
    have : (10 ^ d) ^ 3 = 10 ^ (3 * d) := by rw [← pow_mul, Nat.mul_comm]
    omega
  have hlen3 : (Nat.digits 10 (k ^ 3)).length = 3 * d := by
    have hk30 : k ^ 3 ≠ 0 := pow_ne_zero 3 hk0
    have hlo' : 3 * d - 1 < (Nat.digits 10 (k ^ 3)).length :=
      (Nat.lt_digits_length_iff (by decide : 1 < 10) (k ^ 3)).mpr hcube_lo
    have hhi' : (Nat.digits 10 (k ^ 3)).length ≤ 3 * d :=
      (Nat.digits_length_le_iff (by decide : 1 < 10) (k ^ 3)).mpr hcube_hi
    omega
  -- first digit of k^3 is 9 if palindromic (last digit is 9)
  have hcube_first : k ^ 3 / 10 ^ (3 * d - 1) = 9 := by
    have hk30 : k ^ 3 ≠ 0 := pow_ne_zero 3 hk0
    have h0 : (Nat.digits 10 (k ^ 3))[0]'(by omega) = 9 := by
      have : k ^ 3 % 10 = (k % 10) ^ 3 % 10 := by simp [Nat.pow_mod]
      have : k ^ 3 % 10 = 9 := by rw [this, hk9]; decide
      have := digit_get hk30 (i := 0) (by omega)
      omega
    have hlast : (Nat.digits 10 (k ^ 3))[3 * d - 1]'(by omega) = 9 := by
      have := pal_sym hk30 hc (i := 0) (by omega)
      have he : (Nat.digits 10 (k ^ 3)).length - 1 - 0 = 3 * d - 1 := by omega
      simpa [h0, hlen3, he] using this.symm
    have hmod : k ^ 3 / 10 ^ (3 * d - 1) % 10 = 9 := by
      have := digit_get hk30 (i := 3 * d - 1) (by omega)
      exact this.symm.trans hlast
    have hpow : 10 ^ (3 * d) = 10 ^ (3 * d - 1) * 10 := by
      calc 10 ^ (3 * d)
          = 10 ^ ((3 * d - 1) + 1) := by congr 1; omega
        _ = 10 ^ (3 * d - 1) * 10 := pow_succ _ _
    have hlt : k ^ 3 / 10 ^ (3 * d - 1) < 10 :=
      Nat.div_lt_of_lt_mul (by
        have : k ^ 3 < 10 ^ (3 * d - 1) * 10 := by
          rw [← hpow]; exact hcube_hi
        exact this)
    have : k ^ 3 / 10 ^ (3 * d - 1) % 10 = k ^ 3 / 10 ^ (3 * d - 1) := Nat.mod_eq_of_lt hlt
    omega
  -- palindromic cube starts with 9, so 9 * 10^(3d-1) ≤ k^3
  have hcube9 : 9 * 10 ^ (3 * d - 1) ≤ k ^ 3 := by
    have hex : k ^ 3 = 9 * 10 ^ (3 * d - 1) + k ^ 3 % 10 ^ (3 * d - 1) := by
      have := (Nat.div_add_mod (k ^ 3) (10 ^ (3 * d - 1))).symm
      rwa [Nat.mul_comm, hcube_first] at this
    rw [hex]
    exact Nat.le_add_right _ _
  -- if k < 96 * 10^(d-2) then the cube starts with at most 8
  have hk96 : 96 * 10 ^ (d - 2) ≤ k := by
    by_contra h
    have hklt : k < 96 * 10 ^ (d - 2) := by omega
    have : k ^ 3 < (96 * 10 ^ (d - 2)) ^ 3 :=
      Nat.pow_lt_pow_left hklt (by decide : 3 ≠ 0)
    have hrw : (96 * 10 ^ (d - 2)) ^ 3 = 884736 * 10 ^ (3 * d - 6) := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm (d - 2)]
      have : 3 * (d - 2) = 3 * d - 6 := by omega
      rw [this]; norm_num
    have hrhs : 9 * 10 ^ (3 * d - 1) = 900000 * 10 ^ (3 * d - 6) := by
      have : 3 * d - 1 = (3 * d - 6) + 5 := by omega
      rw [this, pow_add]; ring
    have : 884736 * 10 ^ (3 * d - 6) < 900000 * 10 ^ (3 * d - 6) :=
      Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos (by decide : 0 < 10) _)
    omega
  -- d = 2 is only k = 99, whose cube is not a palindrome
  have hd3 : 3 ≤ d := by
    rcases Nat.eq_or_lt_of_le hd2 with h | h
    · have hd2eq : d = 2 := h.symm
      have hex : k = 9 * 10 ^ (d - 1) + k % 10 ^ (d - 1) := by
        have := (Nat.div_add_mod k (10 ^ (d - 1))).symm
        rwa [Nat.mul_comm, hlead] at this
      have hrem : k % 10 ^ (d - 1) = 9 := by simp [hd2eq, hk9]
      have hk99 : k = 99 := by
        have hpow : 10 ^ (d - 1) = 10 := by rw [hd2eq]; decide
        rw [hpow, hk9] at hex
        exact hex
      have hnp : (Nat.digits 10 (99 ^ 3)).reverse ≠ Nat.digits 10 (99 ^ 3) := by
        decide
      have : ¬ IsPal (99 ^ 3) := by
        intro hp99
        exact hnp (by simpa [IsPal] using hp99)
      exact (this (by simpa [hk99] using hc)).elim
    · omega
  set p := k / 10 ^ (d - 3) with hp
  have hp_lead : p / 100 = 9 := by
    have : 10 ^ (d - 1) = 10 ^ (d - 3) * 100 := by
      have : d - 1 = (d - 3) + 2 := by omega
      rw [this, pow_add]; norm_num
    have hdiv : k / 10 ^ (d - 1) = k / 10 ^ (d - 3) / 100 := by
      rw [this, Nat.div_div_eq_div_mul]
    calc p / 100
        = k / 10 ^ (d - 3) / 100 := by rw [hp]
      _ = k / 10 ^ (d - 1) := hdiv.symm
      _ = 9 := hlead
  have hp960 : 960 ≤ p := by
    have hscale : 96 * 10 ^ (d - 2) = 960 * 10 ^ (d - 3) := by
      have : 10 ^ (d - 2) = 10 ^ (d - 3) * 10 := by
        have : d - 2 = (d - 3) + 1 := by omega
        rw [this, pow_succ, Nat.mul_comm]
      rw [this]; ring
    have hk' : 960 * 10 ^ (d - 3) ≤ k := by
      rw [← hscale]; exact hk96
    have hpos' : 0 < 10 ^ (d - 3) := pow_pos (by decide : 0 < 10) _
    exact (Nat.le_div_iff_mul_le hpos').mpr (by simpa [hp] using hk')
  have hp_lt1000 : p < 1000 := by
    have hscale : 10 ^ d = 1000 * 10 ^ (d - 3) := by
      have hx : 3 + (d - 3) = d := by omega
      have h1000 : (1000 : ℕ) = 10 ^ 3 := by decide
      calc 10 ^ d
          = 10 ^ (3 + (d - 3)) := by congr 1; exact hx.symm
        _ = 10 ^ 3 * 10 ^ (d - 3) := pow_add _ _ _
        _ = 1000 * 10 ^ (d - 3) := by rw [h1000]
    have : k < 1000 * 10 ^ (d - 3) := by
      rw [← hscale]; exact hhi
    exact Nat.div_lt_of_lt_mul (by simpa [hp, Nat.mul_comm] using this)

  have hpos : 0 < 10 ^ (d - 3) := pow_pos (by decide : 0 < 10) _
  have hex : k = p * 10 ^ (d - 3) + k % 10 ^ (d - 3) := by
    have := (Nat.div_add_mod k (10 ^ (d - 3))).symm
    rwa [Nat.mul_comm, ← hp] at this
  have hmod : k % 10 ^ (d - 3) < 10 ^ (d - 3) := Nat.mod_lt _ hpos
  have hbounds :
      p ^ 3 * 10 ^ (3 * d - 9) ≤ k ^ 3 ∧ k ^ 3 < (p + 1) ^ 3 * 10 ^ (3 * d - 9) := by
    constructor
    · have hle : p * 10 ^ (d - 3) ≤ k := by
        rw [hex]; exact Nat.le_add_right _ _
      have := Nat.pow_le_pow_left hle 3
      have hrw : (p * 10 ^ (d - 3)) ^ 3 = p ^ 3 * 10 ^ (3 * d - 9) := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm (d - 3)]
        have : 3 * (d - 3) = 3 * d - 9 := by omega
        rw [this]
      rwa [← hrw]
    · have hsucc : (p + 1) * 10 ^ (d - 3) = p * 10 ^ (d - 3) + 10 ^ (d - 3) := by ring
      have hltK : k < (p + 1) * 10 ^ (d - 3) := by
        rw [hex, hsucc]; exact Nat.add_lt_add_left hmod _
      have := Nat.pow_lt_pow_left hltK (by decide : 3 ≠ 0)
      have hrw : ((p + 1) * 10 ^ (d - 3)) ^ 3 = (p + 1) ^ 3 * 10 ^ (3 * d - 9) := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm (d - 3)]
        have : 3 * (d - 3) = 3 * d - 9 := by omega
        rw [this]
      rwa [← hrw]
  -- last three digits of palindrome k
  have hk1000 : k % 1000 = 100 * (p % 10) + 10 * (p / 10 % 10) + 9 := by
    have d0 : k % 10 = 9 := hk9
    have hd1eq : (Nat.digits 10 k).length - 1 - 1 = d - 2 := by omega
    have hd2eq : (Nat.digits 10 k).length - 1 - 2 = d - 3 := by omega
    have hsym1 := pal_sym hk0 hpal (i := 1) (by omega)
    have hsym2 := pal_sym hk0 hpal (i := 2) (by omega)
    have d1 : k / 10 % 10 = p / 10 % 10 := by
      have g1 := digit_get hk0 (i := 1) (by omega)
      have g2 := digit_get hk0 (i := d - 2) (by omega)
      have heq : (Nat.digits 10 k)[1]'(by omega) = (Nat.digits 10 k)[d - 2]'(by omega) := by
        simpa [hd1eq] using hsym1
      have hdiv : k / 10 ^ (d - 2) = p / 10 := by
        have : 10 ^ (d - 2) = 10 ^ (d - 3) * 10 := by
          have : d - 2 = (d - 3) + 1 := by omega
          rw [this, pow_succ, Nat.mul_comm]
        rw [this, hp, Nat.div_div_eq_div_mul, Nat.mul_comm]
      omega
    have d2 : k / 100 % 10 = p % 10 := by
      have g1 := digit_get hk0 (i := 2) (by omega)
      have g2 := digit_get hk0 (i := d - 3) (by omega)
      have heq : (Nat.digits 10 k)[2]'(by omega) = (Nat.digits 10 k)[d - 3]'(by omega) := by
        simpa [hd2eq] using hsym2
      have : 100 = 10 ^ 2 := by decide
      omega
    -- decimal split of k % 1000
    have h0 : k = 10 * (k / 10) + k % 10 := (Nat.div_add_mod k 10).symm
    have h1 : k / 10 = 10 * (k / 100) + k / 10 % 10 := by
      have := (Nat.div_add_mod (k / 10) 10).symm
      rwa [Nat.div_div_eq_div_mul] at this
    have h2 : k / 100 = 10 * (k / 1000) + k / 100 % 10 := by
      have := (Nat.div_add_mod (k / 100) 10).symm
      rwa [Nat.div_div_eq_div_mul] at this
    have s1 : k = 10 * (10 * (k / 100) + k / 10 % 10) + k % 10 :=
      h0.trans (congrArg (fun t => 10 * t + k % 10) h1)
    have s2 : k = 100 * (k / 100) + 10 * (k / 10 % 10) + k % 10 := by
      convert s1 using 1; ring
    have s3 : k = 100 * (10 * (k / 1000) + k / 100 % 10) + 10 * (k / 10 % 10) + k % 10 :=
      s2.trans (congrArg (fun t => 100 * t + 10 * (k / 10 % 10) + k % 10) h2)
    have hsplit : k = 1000 * (k / 1000) + 100 * (k / 100 % 10) + 10 * (k / 10 % 10) + k % 10 := by
      convert s3 using 1; ring
    set r := 100 * (k / 100 % 10) + 10 * (k / 10 % 10) + k % 10
    have hr : r < 1000 := by
      have : k / 100 % 10 < 10 := Nat.mod_lt _ (by decide : 0 < 10)
      have : k / 10 % 10 < 10 := Nat.mod_lt _ (by decide : 0 < 10)
      have : k % 10 < 10 := Nat.mod_lt _ (by decide : 0 < 10)
      omega
    have hs : k = 1000 * (k / 1000) + r := by
      change k = 1000 * (k / 1000) +
        (100 * (k / 100 % 10) + 10 * (k / 10 % 10) + k % 10)
      convert hsplit using 1
      ac_rfl
    have hm : k = 1000 * (k / 1000) + k % 1000 := (Nat.div_add_mod k 1000).symm
    have : k % 1000 = r := Nat.add_left_cancel (hm.symm.trans hs)
    omega
  set last := (k % 1000) ^ 3 % 1000 with hlast
  set rev := last % 10 * 100 + last / 10 % 10 * 10 + last / 100 with hrev
  have hmod1000 : k ^ 3 % 1000 = last := by
    have : k ^ 3 % 1000 = (k % 1000) ^ 3 % 1000 := by simp [Nat.pow_mod]
    rw [this, hlast]
  have hk30 : k ^ 3 ≠ 0 := pow_ne_zero 3 hk0
  have hfirst3 : k ^ 3 / 10 ^ (3 * d - 3) = rev := by
    have L : 3 * d = (Nat.digits 10 (k ^ 3)).length := hlen3.symm
    have hlt1000 : k ^ 3 / 10 ^ (3 * d - 3) < 1000 :=
      Nat.div_lt_of_lt_mul (by
        have : 10 ^ (3 * d) = 10 ^ (3 * d - 3) * 1000 := by
          have : 3 * d = (3 * d - 3) + 3 := by omega
          rw [this, pow_add]; norm_num
        have : k ^ 3 < 10 ^ (3 * d - 3) * 1000 := by rwa [← this]
        exact this)
    have hdec := leading_three (n := k ^ 3) (L := 3 * d) (by omega) hcube_lo hcube_hi
    have hd0 : k ^ 3 / 10 ^ (3 * d - 1) = last % 10 := by
      have g := digit_get hk30 (i := 3 * d - 1) (by omega)
      have g0 := digit_get hk30 (i := 0) (by omega)
      have hsym := pal_sym hk30 hc (i := 0) (by omega)
      have : last % 10 = k ^ 3 % 10 := by
        rw [← Nat.mod_mod_of_dvd (k ^ 3) (by decide : 10 ∣ 1000), hmod1000]
      have hf : (Nat.digits 10 (k ^ 3))[3 * d - 1]'(by omega) = last % 10 := by
        have he : (Nat.digits 10 (k ^ 3)).length - 1 - 0 = 3 * d - 1 := by omega
        have : (Nat.digits 10 (k ^ 3))[0]'(by omega) = last % 10 := by omega
        simpa [hlen3, he] using hsym.symm.trans this
      have hlt : k ^ 3 / 10 ^ (3 * d - 1) < 10 :=
        Nat.div_lt_of_lt_mul (by
          have hpow : 10 ^ (3 * d) = 10 ^ (3 * d - 1) * 10 := by
            calc 10 ^ (3 * d)
                = 10 ^ ((3 * d - 1) + 1) := by congr 1; omega
              _ = 10 ^ (3 * d - 1) * 10 := pow_succ _ _
          have : k ^ 3 < 10 ^ (3 * d - 1) * 10 := by
            rw [← hpow]; exact hcube_hi
          exact this)
      omega
    have hd1 : k ^ 3 / 10 ^ (3 * d - 2) % 10 = last / 10 % 10 := by
      have g := digit_get hk30 (i := 3 * d - 2) (by omega)
      have g1 := digit_get hk30 (i := 1) (by omega)
      have hsym := pal_sym hk30 hc (i := 1) (by omega)
      have he : (Nat.digits 10 (k ^ 3)).length - 1 - 1 = 3 * d - 2 := by omega
      have hlastlt : last < 1000 := Nat.mod_lt _ (by decide : 0 < 1000)
      have hf : (Nat.digits 10 (k ^ 3))[3 * d - 2]'(by omega) = last / 10 % 10 := by
        have hdig : (Nat.digits 10 (k ^ 3))[1]'(by omega) = last / 10 % 10 := by omega
        have htm := hsym.symm.trans hdig
        exact (getElem_eq_of_idx _ he.symm (by omega) (by omega)).trans htm
      exact g.symm.trans hf
    have hd2 : k ^ 3 / 10 ^ (3 * d - 3) % 10 = last / 100 := by
      have g := digit_get hk30 (i := 3 * d - 3) (by omega)
      have hsym := pal_sym hk30 hc (i := 2) (by omega)
      have he : (Nat.digits 10 (k ^ 3)).length - 1 - 2 = 3 * d - 3 := by omega
      have hlastlt : last < 1000 := Nat.mod_lt _ (by decide : 0 < 1000)
      have hf : (Nat.digits 10 (k ^ 3))[3 * d - 3]'(by omega) = last / 100 := by
        have hdig : (Nat.digits 10 (k ^ 3))[2]'(by omega) = last / 100 := by
          have g2 := digit_get hk30 (i := 2) (by omega)
          omega
        have htm := hsym.symm.trans hdig
        exact (getElem_eq_of_idx _ he.symm (by omega) (by omega)).trans htm
      exact g.symm.trans hf
    have : k ^ 3 / 10 ^ (3 * d - 3) =
        100 * (last % 10) + 10 * (last / 10 % 10) + last / 100 := by
      omega
    rw [hrev]
    convert this using 1
    ring
  have hrev_interval :
      rev * 10 ^ (3 * d - 3) ≤ k ^ 3 ∧ k ^ 3 < (rev + 1) * 10 ^ (3 * d - 3) := by
    have hex3 : k ^ 3 = rev * 10 ^ (3 * d - 3) + k ^ 3 % 10 ^ (3 * d - 3) := by
      have := (Nat.div_add_mod (k ^ 3) (10 ^ (3 * d - 3))).symm
      rwa [Nat.mul_comm, hfirst3] at this
    have hm : k ^ 3 % 10 ^ (3 * d - 3) < 10 ^ (3 * d - 3) :=
      Nat.mod_lt _ (pow_pos (by decide : 0 < 10) _)
    constructor
    · rw [hex3]; exact Nat.le_add_right _ _
    · have hsucc : (rev + 1) * 10 ^ (3 * d - 3) =
          rev * 10 ^ (3 * d - 3) + 10 ^ (3 * d - 3) := by ring
      rw [hex3, hsucc]
      exact Nat.add_lt_add_left hm _
  have hoverlap :
      ¬ ((p + 1) ^ 3 ≤ rev * 10 ^ 6 ∨ (rev + 1) * 10 ^ 6 ≤ p ^ 3) := by
    have hpct : 10 ^ (3 * d - 3) = 10 ^ 6 * 10 ^ (3 * d - 9) := by
      have : 3 * d - 3 = 6 + (3 * d - 9) := by omega
      rw [this, pow_add]
    intro hdis
    rcases hdis with h | h
    · have hle : (p + 1) ^ 3 * 10 ^ (3 * d - 9) ≤ rev * 10 ^ (3 * d - 3) := by
        rw [hpct, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ h
      exact (not_le_of_gt hbounds.2) (hle.trans hrev_interval.1)
    · have hle : (rev + 1) * 10 ^ (3 * d - 3) ≤ p ^ 3 * 10 ^ (3 * d - 9) := by
        rw [hpct, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ h
      exact (not_le_of_gt hrev_interval.2) (hle.trans hbounds.1)
  by_cases hres : p = 965 ∨ p = 966 ∨ p = 967 ∨ p = 968 ∨
      p = 996 ∨ p = 997 ∨ p = 998 ∨ p = 999
  · rcases hres with h | h | h | h | h | h | h | h
    · exact h1 k hk10 hk9 hpal (Or.inl (by simpa [hp, hd] using h)) hc
    · exact h1 k hk10 hk9 hpal (Or.inr (Or.inl (by simpa [hp, hd] using h))) hc
    · exact h1 k hk10 hk9 hpal (Or.inr (Or.inr (Or.inl (by simpa [hp, hd] using h)))) hc
    · exact h1 k hk10 hk9 hpal (Or.inr (Or.inr (Or.inr (by simpa [hp, hd] using h)))) hc
    · exact h2 k hk10 hk9 hpal (Or.inl (by simpa [hp, hd] using h)) hc
    · exact h2 k hk10 hk9 hpal (Or.inr (Or.inl (by simpa [hp, hd] using h))) hc
    · exact h2 k hk10 hk9 hpal (Or.inr (Or.inr (Or.inl (by simpa [hp, hd] using h)))) hc
    · exact h2 k hk10 hk9 hpal (Or.inr (Or.inr (Or.inr (by simpa [hp, hd] using h)))) hc
  · have hres' : p ≠ 965 ∧ p ≠ 966 ∧ p ≠ 967 ∧ p ≠ 968 ∧
        p ≠ 996 ∧ p ≠ 997 ∧ p ≠ 998 ∧ p ≠ 999 := by
      push Not at hres
      exact hres
    have hlast' : last = (100 * (p % 10) + 10 * (p / 10 % 10) + 9) ^ 3 % 1000 := by
      rw [hlast, hk1000]
    have hdisj := disjoint_nonresidual p last rev hp960 hp_lt1000 hlast' hrev hres'
    exact hoverlap hdisj

end OMA.R_oeis_a191355_R1_H3_R1
