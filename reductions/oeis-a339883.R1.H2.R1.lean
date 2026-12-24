import OMAReductions.R_oeis_a339883_R1

/-!
# Residue cases for the common totient of four terms separated by six

This reduces the divisibility conjecture in OEIS A339883 to two disjoint
divisibility failures for starts coprime to three. The original
reduction is https://github.com/lefttosolve2/open-math-agents/pull/120336.
The even-start case and the factor of three for multiples of three also
appear in https://github.com/lefttosolve2/open-math-agents/pull/148029.
Source: https://oeis.org/A339883
-/
namespace TotientProgression
open Nat

private theorem primeFactor_mod_three_two (n : ℕ) (h : n % 3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 3 = 2 := by
  induction n using induction_on_primes with
  | zero => omega
  | one => omega
  | prime_mul p a hp ih =>
    have hm : (p * a) % 3 = (p % 3 * (a % 3)) % 3 := Nat.mul_mod p a 3
    have hr : p % 3 = 2 ∨ a % 3 = 2 := by
      have hp3 := Nat.mod_lt p (by decide : 0 < 3)
      have ha3 := Nat.mod_lt a (by decide : 0 < 3)
      interval_cases p % 3 <;> interval_cases a % 3 <;> omega
    rcases hr with hp3 | ha3
    · exact ⟨p, hp, dvd_mul_right p a, hp3⟩
    · obtain ⟨q, hq, hd, hq3⟩ := ih ha3
      exact ⟨q, hq, hd.trans (dvd_mul_left a p), hq3⟩

private theorem primeFactor_mod_three_one (n : ℕ) (hn : ¬ 3 ∣ n)
    (hφ : 3 ∣ n.totient) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 3 = 1 := by
  induction n using induction_on_primes with
  | zero => exact (hn (dvd_zero _)).elim
  | one => norm_num at hφ
  | prime_mul p a hp ih =>
    have hpnd : ¬ 3 ∣ p := fun h => hn (h.trans (dvd_mul_right p a))
    have hand : ¬ 3 ∣ a := fun h => hn (h.trans (dvd_mul_left a p))
    have hsplit : 3 ∣ p - 1 ∨ 3 ∣ a.totient := by
      by_cases hpa : p ∣ a
      · rw [Nat.totient_mul_of_prime_of_dvd hp hpa] at hφ
        exact Or.inr ((Nat.prime_three.dvd_mul.mp hφ).resolve_left hpnd)
      · rw [Nat.totient_mul_of_prime_of_not_dvd hp hpa] at hφ
        exact Nat.prime_three.dvd_mul.mp hφ
    rcases hsplit with hpm | ham
    · refine ⟨p, hp, dvd_mul_right p a, ?_⟩
      have hp2 := hp.two_le
      have := Nat.mod_eq_zero_of_dvd hpm
      omega
    · obtain ⟨q, hq, hd, hq1⟩ := ih hand ham
      exact ⟨q, hq, hd.trans (dvd_mul_left a p), hq1⟩

private theorem two_dvd_totient_of_prime_dvd_odd {n p : ℕ} (hn : Odd n) (hp : p.Prime)
    (hd : p ∣ n) : 2 ∣ p.totient := by
  apply even_iff_two_dvd.mp
  apply Nat.totient_even
  have hp2 := hp.two_le
  by_contra! h
  have he : p = 2 := by omega
  exact hn.not_two_dvd_nat (he ▸ hd)

/-- At odd numbers congruent to 2 modulo 3, a factor 3 in the totient forces a factor 4. -/
theorem four_dvd_totient_of_odd_mod_three_two {n : ℕ} (hn : Odd n) (h2 : n % 3 = 2)
    (h3 : 3 ∣ n.totient) : 4 ∣ n.totient := by
  have hn3 : ¬ 3 ∣ n := fun h => by have := Nat.mod_eq_zero_of_dvd h; omega
  obtain ⟨p, hp, hpd, hp1⟩ := primeFactor_mod_three_one n hn3 h3
  obtain ⟨q, hq, hqd, hq2⟩ := primeFactor_mod_three_two n h2
  have hpq : p ≠ q := by
    rintro rfl
    omega
  have hcop := (Nat.coprime_primes hp hq).mpr hpq
  have hprod : p * q ∣ n := hcop.mul_dvd_of_dvd_of_dvd hpd hqd
  refine dvd_trans ?_ (Nat.totient_dvd_of_dvd hprod)
  rw [Nat.totient_mul hcop]
  exact mul_dvd_mul (two_dvd_totient_of_prime_dvd_odd hn hp hpd)
    (two_dvd_totient_of_prime_dvd_odd hn hq hqd)

/-- The first three terms of a progression with difference six provide a multiple of nine. -/
theorem three_dvd_of_three_dvd_start {x : ℕ} (hx : 3 ∣ x)
    (h1 : (x + 6).totient = x.totient) (h2 : (x + 12).totient = x.totient) :
    3 ∣ x.totient := by
  rcases hx with ⟨m, rfl⟩
  have h9 (n : ℕ) (hd : 9 ∣ n) : 3 ∣ n.totient :=
    (by decide : 3 ∣ (9 : ℕ).totient).trans (Nat.totient_dvd_of_dvd hd)
  have hm := Nat.mod_lt m (by decide : 0 < 3)
  have cases : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases cases with hz | hOne | hTwo
  · exact h9 _ (by omega)
  · rw [← h1]
    exact h9 _ (by omega)
  · rw [← h2]
    exact h9 _ (by omega)

/-- A positive even progression of four terms with difference six and constant totient
has a common value divisible by eight. -/
theorem eight_dvd_of_even_start {x : ℕ} (hx : 0 < x) (he : Even x)
    (h1 : (x + 6).totient = x.totient) (h2 : (x + 12).totient = x.totient)
    (h3 : (x + 18).totient = x.totient) : 8 ∣ x.totient := by
  have hsmall : 8 < x := by
    rcases he with ⟨k, hk⟩
    by_contra! hc
    have hk1 : 1 ≤ k := by omega
    have hk4 : k ≤ 4 := by omega
    have hc2 : (2 + 6 : ℕ).totient ≠ (2 : ℕ).totient := by decide
    have hc4 : (4 + 6 : ℕ).totient ≠ (4 : ℕ).totient := by decide
    have hc6 : (6 + 6 : ℕ).totient ≠ (6 : ℕ).totient := by decide
    have hc8 : (8 + 6 : ℕ).totient ≠ (8 : ℕ).totient := by decide
    interval_cases k <;> simp_all
  have h8 (n : ℕ) (hn : 8 < n) (hd : 8 ∣ n) : 8 ∣ n.totient := by
    obtain ⟨k, rfl⟩ := hd
    rw [show 8 * k = 2 * (2 * (2 * k)) by ring,
      Nat.totient_two_mul_of_even (even_two_mul _),
      Nat.totient_two_mul_of_even (even_two_mul _)]
    have ht := even_iff_two_dvd.mp (Nat.totient_even (show 2 < 2 * k by omega))
    simpa [← mul_assoc] using mul_dvd_mul (dvd_rfl : 4 ∣ 4) ht
  have he' := even_iff_two_dvd.mp he
  have : x % 8 = 0 ∨ x % 8 = 2 ∨ x % 8 = 4 ∨ x % 8 = 6 := by omega
  rcases this with h | h | h | h
  · exact h8 _ hsmall (by omega)
  · rw [← h1]
    exact h8 _ (by omega) (by omega)
  · rw [← h2]
    exact h8 _ (by omega) (by omega)
  · rw [← h3]
    exact h8 _ (by omega) (by omega)

/-- If four positive arguments with difference six have the same totient and are multiples
of three, their common value is divisible by twenty-four. -/
theorem twentyfour_dvd_of_three_dvd_start {x : ℕ} (hx : 0 < x) (hd : 3 ∣ x)
    (h1 : (x + 6).totient = x.totient) (h2 : (x + 12).totient = x.totient)
    (h3 : (x + 18).totient = x.totient) : 24 ∣ x.totient := by
  have hφ3 := three_dvd_of_three_dvd_start hd h1 h2
  have hφ8 : 8 ∣ x.totient := by
    rcases Nat.even_or_odd x with he | ho
    · exact eight_dvd_of_even_start hx he h1 h2 h3
    · obtain ⟨m, rfl⟩ := hd
      have hm (n : ℕ) (hn : Odd n) (hn2 : n % 3 = 2) (hφ : (3 * n).totient = (3 * m).totient) :
          8 ∣ (3 * m).totient := by
        have hn3 : ¬ 3 ∣ n := fun h => by have := Nat.mod_eq_zero_of_dvd h; omega
        have he : (3 * n).totient = 2 * n.totient :=
          Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three hn3
        have hφ' : 3 ∣ n.totient := by
          have hmultiple : 3 ∣ 2 * n.totient := by simpa only [← he, hφ] using hφ3
          exact (Nat.prime_three.dvd_mul.mp hmultiple).resolve_left (by decide : ¬ 3 ∣ 2)
        rw [← hφ, he]
        simpa using mul_dvd_mul (dvd_rfl : 2 ∣ 2) (four_dvd_totient_of_odd_mod_three_two hn hn2 hφ')
      have hodd : Odd m := (Nat.odd_mul.mp ho).2
      have hmod := Nat.mod_lt m (by decide : 0 < 3)
      have cases : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
      rcases cases with hz | hOne | hTwo
      · exact hm (m + 2) (by rw [Nat.odd_iff] at hodd ⊢; omega) (by omega)
          (by simpa [Nat.mul_add] using h1)
      · exact hm (m + 4) (by rw [Nat.odd_iff] at hodd ⊢; omega) (by omega)
          (by simpa [Nat.mul_add] using h2)
      · exact hm m hodd hTwo rfl
  exact (by decide : (3 : ℕ).Coprime 8).mul_dvd_of_dvd_of_dvd hφ3 hφ8

private theorem paired_residues (n : ℕ) (hn : n ≠ 0)
    (hf : ∀ p : ℕ, p.Prime → p ∣ n → p % 3 = 2 ∧ p % 4 = 3) :
    (n % 3 = 1 ∧ n % 4 = 1) ∨ (n % 3 = 2 ∧ n % 4 = 3) := by
  induction n using induction_on_primes with
  | zero => contradiction
  | one => exact Or.inl (by decide)
  | prime_mul p a hp ih =>
    obtain ⟨h3, h4⟩ := hf p hp (dvd_mul_right p a)
    have ha : a ≠ 0 := by
      intro ha
      exact hn (by simp [ha])
    obtain ⟨h3', h4'⟩ | ⟨h3', h4'⟩ := ih ha (fun q hq hqd =>
      hf q hq (hqd.trans (dvd_mul_left a p)))
    · right
      rw [Nat.mul_mod p a 3, Nat.mul_mod p a 4, h3, h4, h3', h4']
      decide
    · left
      rw [Nat.mul_mod p a 3, Nat.mul_mod p a 4, h3, h4, h3', h4']
      decide

private theorem pow_mod_eight_of_odd (p k : ℕ) (hp : Odd p) :
    (p ^ k) % 8 = if k % 2 = 0 then 1 else p % 8 := by
  rw [Nat.odd_iff] at hp
  have hp8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
    have hnext : (k + 1) % 2 = 0 ∨ (k + 1) % 2 = 1 := by omega
    rcases hk with he | ho <;> rcases hp8 with h1 | h3 | h5 | h7 <;>
      rcases hnext with he' | ho' <;> simp_all <;> omega

private theorem pow_mod_three_of_two (p k : ℕ) (hp : p % 3 = 2) :
    (p ^ k) % 3 = if k % 2 = 0 then 1 else 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih, hp]
    have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
    have hnext : (k + 1) % 2 = 0 ∨ (k + 1) % 2 = 1 := by omega
    rcases hk with he | ho <;> rcases hnext with he' | ho' <;> simp_all <;> omega

/-- Two residue patterns of odd arguments force the factor three or the factor eight. -/
theorem three_or_eight_dvd_totient_of_residues {n : ℕ} (hn : Odd n)
    (hr : (n % 3 = 1 ∧ n % 4 = 3) ∨ (n % 3 = 2 ∧ n % 8 = 1)) :
    3 ∣ n.totient ∨ 8 ∣ n.totient := by
  by_contra! h
  obtain ⟨h3, h8⟩ := h
  have hp3 (p : ℕ) (hp : p.Prime) (hd : p ∣ n) : p % 3 = 2 := by
    have hn3 : n % 3 ≠ 0 := by rcases hr with h | h <;> omega
    have hnp : ¬ 3 ∣ p := fun h => hn3 (Nat.mod_eq_zero_of_dvd (h.trans hd))
    have hpz : p % 3 ≠ 0 := fun h => hnp (Nat.dvd_of_mod_eq_zero h)
    have hpone : p % 3 ≠ 1 := by
      intro hp1
      apply h3
      refine dvd_trans ?_ (Nat.totient_dvd_of_dvd hd)
      rw [Nat.totient_prime hp]
      omega
    have := Nat.mod_lt p (by decide : 0 < 3)
    omega
  by_cases hall : ∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 3
  · have hpaired := paired_residues n hn.pos.ne' fun p hp hd => ⟨hp3 p hp hd, hall p hp hd⟩
    rcases hr with h | h <;> rcases hpaired with ha | ha <;> omega
  · push Not at hall
    obtain ⟨p, hp, hpd, hp4⟩ := hall
    have hpo : Odd p := by
      apply Nat.not_even_iff_odd.mp
      intro he
      exact hn.not_two_dvd_nat ((even_iff_two_dvd.mp he).trans hpd)
    have hpo' := Nat.odd_iff.mp hpo
    have hp4' : p % 4 = 1 := by omega
    have h4p : 4 ∣ p.totient := by
      rw [Nat.totient_prime hp]
      omega
    have huniq (q : ℕ) (hq : q.Prime) (hqd : q ∣ n) : q = p := by
      by_contra hqp
      have hcop := (Nat.coprime_primes hp hq).mpr (fun h => hqp h.symm)
      have hd := hcop.mul_dvd_of_dvd_of_dvd hpd hqd
      apply h8
      refine dvd_trans ?_ (Nat.totient_dvd_of_dvd hd)
      rw [Nat.totient_mul hcop]
      exact mul_dvd_mul h4p (two_dvd_totient_of_prime_dvd_odd hn hq hqd)
    have hk := Nat.eq_prime_pow_of_unique_prime_dvd hn.pos.ne'
      (fun {q} hq hqd => huniq q hq hqd)
    let k := n.primeFactorsList.length
    have he8 := pow_mod_eight_of_odd p k hpo
    have he3 := pow_mod_three_of_two p k (hp3 p hp hpd)
    change n = p ^ k at hk
    rw [← hk] at he8 he3
    rcases hr with ⟨hr3, hr4⟩ | ⟨hr3, hr8⟩
    · have hke : k % 2 = 0 := by split_ifs at he3 <;> omega
      simp [hke] at he8
      omega
    · have hko : k % 2 ≠ 0 := by split_ifs at he3 <;> omega
      simp [hko, hr8] at he8
      apply h8
      refine dvd_trans ?_ (Nat.totient_dvd_of_dvd hpd)
      rw [Nat.totient_prime hp]
      omega

/-- A four-term constant-totient progression of positive arguments with difference six
always has at least one of the divisibilities by three and by eight. -/
theorem three_or_eight_dvd_of_start {x : ℕ} (hx : 0 < x)
    (h1 : (x + 6).totient = x.totient) (h2 : (x + 12).totient = x.totient)
    (h3 : (x + 18).totient = x.totient) : 3 ∣ x.totient ∨ 8 ∣ x.totient := by
  by_cases he : Even x
  · exact Or.inr (eight_dvd_of_even_start hx he h1 h2 h3)
  by_cases h3x : 3 ∣ x
  · exact Or.inl (three_dvd_of_three_dvd_start h3x h1 h2)
  have ho := Nat.not_even_iff_odd.mp he
  have ho' := Nat.odd_iff.mp ho
  have odd_add_even (k : ℕ) : Odd (x + 6 * k) := Nat.odd_iff.mpr (by omega)
  have hare (k : ℕ) (hk : k ≤ 3) : (x + 6 * k).totient = x.totient := by
    interval_cases k
    · simp
    · simpa using h1
    · simpa using h2
    · simpa using h3
  have modCases : x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases modCases with hm | hm
  · have hk : ∃ k : ℕ, k ≤ 3 ∧ (x + 6 * k) % 4 = 3 := by
      by_cases h : x % 4 = 3
      · exact ⟨0, by decide, by simp [h]⟩
      · exact ⟨1, by decide, by omega⟩
    obtain ⟨k, hk, hr⟩ := hk
    rw [← hare k hk]
    exact three_or_eight_dvd_totient_of_residues (odd_add_even k) (Or.inl ⟨by omega, hr⟩)
  · have hk : ∃ k : ℕ, k ≤ 3 ∧ (x + 6 * k) % 8 = 1 := by
      have hc : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
      rcases hc with h | h | h | h
      · exact ⟨0, by decide, by omega⟩
      · exact ⟨1, by decide, by omega⟩
      · exact ⟨2, by decide, by omega⟩
      · exact ⟨3, by decide, by omega⟩
    obtain ⟨k, hk, hr⟩ := hk
    rw [← hare k hk]
    exact three_or_eight_dvd_totient_of_residues (odd_add_even k) (Or.inr ⟨by omega, hr⟩)

end TotientProgression

namespace OMA.R_oeis_a339883_R1_H2_R1
open OMA.S_oeis_a339883

/-- For starts coprime to three with common totient divisible by eight, the factor of three. -/
def H1 : Prop := ∀ x : ℕ, IsStart x → ¬ 3 ∣ x → 8 ∣ x.totient → 3 ∣ x.totient

/-- For odd starts coprime to three with common totient divisible by three, the factor of eight. -/
def H2 : Prop := ∀ x : ℕ, IsStart x → ¬ 3 ∣ x → Odd x → 3 ∣ x.totient → 8 ∣ x.totient

theorem main : H1 → H2 → OMA.R_oeis_a339883_R1.H2 := by
  intro h1 h2 x hx
  obtain ⟨hxpos, ha, hb, hc⟩ := hx
  by_cases hd : 3 ∣ x
  · exact TotientProgression.twentyfour_dvd_of_three_dvd_start (by omega) hd ha hb hc
  have hBoth : 3 ∣ x.totient ∧ 8 ∣ x.totient := by
    rcases TotientProgression.three_or_eight_dvd_of_start (by omega) ha hb hc with hThree | hEight
    · refine ⟨hThree, ?_⟩
      rcases Nat.even_or_odd x with he | ho
      · exact TotientProgression.eight_dvd_of_even_start (by omega) he ha hb hc
      · exact h2 x ⟨hxpos, ha, hb, hc⟩ hd ho hThree
    · exact ⟨h1 x ⟨hxpos, ha, hb, hc⟩ hd hEight, hEight⟩
  exact (by decide : (3 : ℕ).Coprime 8).mul_dvd_of_dvd_of_dvd hBoth.1 hBoth.2

end OMA.R_oeis_a339883_R1_H2_R1
