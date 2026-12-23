import OMAReductions.R_oeis_a006093_R2_H2_R2_H2_R1

-- Reduction oeis-a006093.R2.H2.R2.H2.R1.H1.R1 of step oeis-a006093.R2.H2.R2.H2.R1.H1
-- Credit: @treybeathard-jpg

open Finset

namespace OMA.R_oeis_a006093_R2_H2_R2_H2_R1_H1_R1

private theorem even_power_parity {m : ℕ} (hm : m ≠ 0) (em : Even m) (a : ℕ) :
    a ^ m ≡ (if Odd a then 1 else 0) [MOD 2 ^ min m (padicValNat 2 m + 2)] := by
  by_cases odd : Odd a
  · simp only [if_pos odd]
    by_cases one : a = 1
    · subst a
      simp only [one_pow]
      rfl
    have ha : 1 < a := by rw [Nat.odd_iff] at odd; omega
    have hpow : 1 < a ^ m := one_lt_pow₀ ha hm
    have hdiv : ¬2 ∣ a := by rw [Nat.odd_iff] at odd; omega
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' hpow.le).mpr
    apply (padicValNat_dvd_iff_le (by omega : a ^ m - 1 ≠ 0)).mpr
    exact (min_le_right _ _).trans (padicValNat.pow_two_sub_one_ge ha hdiv hm em)
  · simp only [if_neg odd, Nat.modEq_zero_iff_dvd]
    have hd : 2 ∣ a := by rw [Nat.odd_iff] at odd; omega
    exact (pow_dvd_pow 2 (min_le_left _ _)).trans (pow_dvd_pow_of_dvd hd m)

private theorem prime_power_indicator {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime)
    (hperiod : p - 1 ∣ m) (a : ℕ) :
    a ^ m ≡ (if ¬ p ∣ a then 1 else 0) [MOD p] := by
  by_cases h : p ∣ a
  · simpa only [if_neg (not_not_intro h), Nat.modEq_zero_iff_dvd] using
      h.trans (dvd_pow_self a hm)
  · obtain ⟨k, hk⟩ := hperiod
    have fermat := Nat.ModEq.pow_card_sub_one_eq_one hp (hp.coprime_iff_not_dvd.mpr h).symm
    simpa only [hk, pow_mul, one_pow, if_pos h] using fermat.pow k

/-- Odd exponents in the original singleton-versus-interval problem. -/
def H1 : Prop :=
  ∀ d m i s t : ℕ, 0 < d → 2 ≤ m → 0 < i → i < s → s ≤ t → 0 < t-s →
  let a (k : ℕ) := Nat.nth Nat.Prime (k-1) + d
  let U := Icc i i ∪ Icc s t
  let L := U.lcm a
  let G (k : ℕ) := ((Icc s t).erase k).lcm (fun l =>
    Nat.nth Nat.Prime (k-1) - Nat.nth Nat.Prime (l-1) +
      (Nat.nth Nat.Prime (l-1) - Nat.nth Nat.Prime (k-1)))
  (a s)^(t-s) < ∏ k ∈ Icc s t, G k →
  (∏ k ∈ Icc s t, a k / ((a k).gcd (G k))) ∣ a i →
  (t-s+1) * (a i)^m < 1 * (a t)^m →
  1 * (a s)^m < (t-s+1) * (a i)^m →
  (∀ q : ℕ, q.Prime → ∀ e k : ℕ, k ∈ U → 0 < e → q^e ∣ a k →
    ∃ l ∈ U, l ≠ k ∧ q^e ∣ a l) →
  Even (U.filter fun k => Odd (L / a k)).card →
  Odd m →
  (L / a i)^m ≠ ∑ k ∈ Icc s t, (L / a k)^m

/-- Even exponents surviving the sharp 2-adic parity count and the prime unit counts. -/
def H2 : Prop :=
  ∀ d m i s t : ℕ, 0 < d → 2 ≤ m → 0 < i → i < s → s ≤ t → 0 < t-s →
  let a (k : ℕ) := Nat.nth Nat.Prime (k-1) + d
  let U := Icc i i ∪ Icc s t
  let L := U.lcm a
  let G (k : ℕ) := ((Icc s t).erase k).lcm (fun l =>
    Nat.nth Nat.Prime (k-1) - Nat.nth Nat.Prime (l-1) +
      (Nat.nth Nat.Prime (l-1) - Nat.nth Nat.Prime (k-1)))
  (a s)^(t-s) < ∏ k ∈ Icc s t, G k →
  (∏ k ∈ Icc s t, a k / ((a k).gcd (G k))) ∣ a i →
  (t-s+1) * (a i)^m < 1 * (a t)^m →
  1 * (a s)^m < (t-s+1) * (a i)^m →
  (∀ q : ℕ, q.Prime → ∀ e k : ℕ, k ∈ U → 0 < e → q^e ∣ a k →
    ∃ l ∈ U, l ≠ k ∧ q^e ∣ a l) →
  Even (U.filter fun k => Odd (L / a k)).card →
  Even m →
  (if Odd (L / a i) then 1 else 0) ≡
    ((Icc s t).filter fun k => Odd (L / a k)).card [MOD 2 ^ min m (padicValNat 2 m + 2)] →
  (∀ p : ℕ, p.Prime → p - 1 ∣ m →
    (if ¬ p ∣ L / a i then 1 else 0) ≡
      ((Icc s t).filter fun k => ¬ p ∣ L / a k).card [MOD p]) →
  (L / a i)^m ≠ ∑ k ∈ Icc s t, (L / a k)^m

theorem main : H1 → H2 → OMA.R_oeis_a006093_R2_H2_R2_H2_R1.H1 := by
  classical
  intro hOdd hEven d m i s t hd hm hi his hst hlen a U L G hgap hdiv hupper hlower hrep hpar hEq
  by_cases em : Even m
  · have pos : m ≠ 0 := by omega
    have rhs := Nat.ModEq.sum (s := Icc s t)
      (fun k _ => even_power_parity pos em (L / a k))
    have lhs := (even_power_parity pos em (L / a i)).symm
    rw [hEq] at lhs
    have count : (if Odd (L / a i) then 1 else 0) ≡
        ((Icc s t).filter fun k => Odd (L / a k)).card [MOD 2 ^ min m (padicValNat 2 m + 2)] := by
      simpa using lhs.trans rhs
    apply hEven d m i s t hd hm hi his hst hlen hgap hdiv hupper hlower hrep hpar em count _ hEq
    intro p hp hperiod
    have left := (prime_power_indicator pos hp hperiod (L / a i)).symm
    rw [hEq] at left
    simpa only [Finset.sum_boole, Nat.cast_id] using left.trans (Nat.ModEq.sum (s := Icc s t)
      (fun k _ => prime_power_indicator pos hp hperiod (L / a k)))
  · exact hOdd d m i s t hd hm hi his hst hlen hgap hdiv hupper hlower hrep hpar
      (Nat.not_even_iff_odd.mp em) hEq

end OMA.R_oeis_a006093_R2_H2_R2_H2_R1_H1_R1

