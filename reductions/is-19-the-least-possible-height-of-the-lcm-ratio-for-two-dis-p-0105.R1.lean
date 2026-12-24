import OMAStatements.S_is_19_the_least_possible_height_of_the_lcm_ratio_for_two_dis_p_0105
import Mathlib

namespace OMA.R_is_19_the_least_possible_height_of_the_lcm_ratio_for_two_dis_p_0105_R1

open OMA.S_is_19_the_least_possible_height_of_the_lcm_ratio_for_two_dis_p_0105

/-- The case where `L n` and `L m` have the same exponent at every prime `p ≥ 7`. -/
def H1 : Prop :=
  ∀ n m : ℕ, 1 ≤ n → n + 5 ≤ m →
    (∀ p : ℕ, p.Prime → 7 ≤ p → (L m).factorization p = (L n).factorization p) →
    19 ≤ height ((L m : ℚ) / (L n : ℚ))

/-- The case where `L n` and `L m` have the same exponent at every prime `p ≥ 19`, but differ at
one of `7, 11, 13, 17`. -/
def H2 : Prop :=
  ∀ n m : ℕ, 1 ≤ n → n + 5 ≤ m →
    (∀ p : ℕ, p.Prime → 19 ≤ p → (L m).factorization p = (L n).factorization p) →
    (∃ p ∈ ({7, 11, 13, 17} : Finset ℕ), (L m).factorization p ≠ (L n).factorization p) →
    19 ≤ height ((L m : ℚ) / (L n : ℚ))

theorem L_pos (t : ℕ) : 0 < L t := by
  unfold L
  apply Nat.pos_of_ne_zero
  rw [Ne, Finset.lcm_eq_zero_iff]
  simp

theorem height_of_prime (x y p : ℕ) (hx : 0 < x) (hy : 0 < y)
    (hne : x.factorization p ≠ y.factorization p) : p ≤ height ((x : ℚ) / (y : ℚ)) := by
  set g := Nat.gcd x y with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_left x y
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_right x y
  rw [← hg] at ha hb
  have ha0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h] at ha; omega
    · exact h
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h] at hb; omega
    · exact h
  have hcop : Nat.Coprime a b := by
    have := Nat.coprime_div_gcd_div_gcd (m := x) (n := y) hg0
    rw [← hg] at this
    have e1 : x / g = a := by rw [ha]; exact Nat.mul_div_cancel_left a hg0
    have e2 : y / g = b := by rw [hb]; exact Nat.mul_div_cancel_left b hg0
    rwa [e1, e2] at this
  have hq : ((x : ℚ) / (y : ℚ)) = ((a : ℤ) : ℚ) / ((b : ℤ) : ℚ) := by
    rw [ha, hb]
    push_cast
    have : (g : ℚ) ≠ 0 := by exact_mod_cast hg0.ne'
    field_simp
  have hnum : ((x : ℚ) / (y : ℚ)).num = a := by
    rw [hq]
    exact Rat.num_div_eq_of_coprime (by exact_mod_cast hb0) (by simpa using hcop)
  have hden : (((x : ℚ) / (y : ℚ)).den : ℤ) = b := by
    rw [hq]
    exact Rat.den_div_eq_of_coprime (by exact_mod_cast hb0) (by simpa using hcop)
  have hden' : ((x : ℚ) / (y : ℚ)).den = b := by exact_mod_cast hden
  have hfx : x.factorization p = g.factorization p + a.factorization p := by
    rw [ha, Nat.factorization_mul hg0.ne' ha0.ne']
    rfl
  have hfy : y.factorization p = g.factorization p + b.factorization p := by
    rw [hb, Nat.factorization_mul hg0.ne' hb0.ne']
    rfl
  unfold height
  rw [hnum, hden']
  simp only [Int.natAbs_natCast]
  have : a.factorization p ≠ b.factorization p := by omega
  rcases Nat.eq_zero_or_pos (a.factorization p) with h | h
  · have hb' : 0 < b.factorization p := by omega
    have hdvd : p ∣ b := Nat.dvd_of_factorization_pos hb'.ne'
    have := Nat.le_of_dvd hb0 hdvd
    omega
  · have hdvd : p ∣ a := Nat.dvd_of_factorization_pos h.ne'
    have := Nat.le_of_dvd ha0 hdvd
    omega

theorem main : H1 → H2 →
    type_of% @OMA.S_is_19_the_least_possible_height_of_the_lcm_ratio_for_two_dis_p_0105.main := by
  intro h1 h2 n m hn hm
  by_cases hbig : ∀ p : ℕ, p.Prime → 19 ≤ p → (L m).factorization p = (L n).factorization p
  · by_cases hmid : ∀ p : ℕ, p.Prime → 7 ≤ p → (L m).factorization p = (L n).factorization p
    · exact h1 n m hn hm hmid
    · push Not at hmid
      obtain ⟨p, hp, hp7, hne⟩ := hmid
      apply h2 n m hn hm hbig ⟨p, ?_, hne⟩
      have hp19 : p < 19 := by
        by_contra h
        exact hne (hbig p hp (by omega))
      interval_cases p <;> first | decide | (exfalso; norm_num at hp)
  · push Not at hbig
    obtain ⟨p, hp, hp19, hne⟩ := hbig
    exact le_trans hp19 (height_of_prime _ _ p (L_pos m) (L_pos n) hne)

end OMA.R_is_19_the_least_possible_height_of_the_lcm_ratio_for_two_dis_p_0105_R1
