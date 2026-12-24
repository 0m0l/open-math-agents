import OMAReductions.R_oeis_a242248_R1
import Mathlib

/-!
Proof of the step oeis-a242248.R1.H1.

For a prime `p > 3` that is a Fermat prime, a safe prime `2 q + 1`, or of the form `4 q + 1`
with `q` prime, the listed residues are primitive roots. Method: an element `g` of `ZMod p`
has order `p - 1` when it is a quadratic non-residue (Euler's criterion handles the prime `2`)
and `g ^ ((p - 1) / q) ≠ 1` for the odd prime `q`, where `(p - 1) / q` is `2` or `4`.
The non-residue facts come from the supplementary laws for `-1` and `2` and from quadratic
reciprocity for `3`, using `p ≡ 2 (mod 3)` in the Fermat and safe cases.
-/

namespace OMAa242248R1H1

lemma natCast_ne_zero {p n : ℕ} [Fact p.Prime] (h : ¬ p ∣ n) : ((n : ℕ) : ZMod p) ≠ 0 := by
  intro h0
  exact h ((ZMod.natCast_eq_zero_iff n p).mp h0)

lemma ns_mul_sq {p : ℕ} [Fact p.Prime] {x y : ZMod p} (hx : ¬ IsSquare x) (hy : y ≠ 0) :
    ¬ IsSquare (x * y ^ 2) := by
  rintro ⟨z, hz⟩
  apply hx
  refine ⟨z * y⁻¹, ?_⟩
  calc x = x * y ^ 2 * (y⁻¹) ^ 2 := by field_simp
    _ = z * y⁻¹ * (z * y⁻¹) := by rw [hz]; ring

lemma ord_full {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (g : ZMod p) (hg0 : g ≠ 0)
    (hns : ¬ IsSquare g)
    (hodd : ∀ r : ℕ, r.Prime → r ∣ p - 1 → r ≠ 2 → g ^ ((p - 1) / r) ≠ 1) :
    orderOf g = p - 1 := by
  have hp1 : 1 < p := hp.out.one_lt
  have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega) (ZMod.pow_card_sub_one_eq_one hg0)
  intro r hr hrd
  by_cases h2 : r = 2
  · subst h2
    intro h
    apply hns
    rw [ZMod.euler_criterion p hg0, show p / 2 = (p - 1) / 2 by omega]
    exact h
  · exact hodd r hr hrd h2

lemma ls_neg_two {p : ℕ} [Fact p.Prime] (h : p % 8 = 5 ∨ p % 8 = 7) :
    ¬ IsSquare (-(2 : ZMod p)) := by
  have hp2 : p ≠ 2 := by omega
  have h1 := legendreSym.at_neg_two (p := p) hp2
  rw [ZMod.χ₈'_nat_eq_if_mod_eight] at h1
  have hval : legendreSym p (-2) = -1 := by
    rw [h1]; split_ifs <;> first | rfl | omega
  have := (legendreSym.eq_neg_one_iff p).1 hval
  simpa using this

lemma ls_three_aux {p : ℕ} (hp3 : p % 3 = 2) : legendreSym 3 (p : ℤ) = -1 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rw [legendreSym.mod]
  have : (p : ℤ) % ((3 : ℕ) : ℤ) = 2 := by omega
  rw [this]; rfl

lemma ls_three_one {p : ℕ} [Fact p.Prime] (h4 : p % 4 = 1) (h3 : p % 3 = 2) :
    legendreSym p 3 = -1 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have := legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 3) h4 (by norm_num)
  rw [ls_three_aux h3] at this
  have e : ((3 : ℕ) : ℤ) = 3 := rfl
  rw [e] at this
  exact this.symm

lemma ls_three_three {p : ℕ} [Fact p.Prime] (h4 : p % 4 = 3) (h3 : p % 3 = 2) :
    legendreSym p 3 = 1 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have := legendreSym.quadratic_reciprocity_three_mod_four (p := 3) (q := p) (by norm_num) h4
  rw [ls_three_aux h3] at this
  have e : ((3 : ℕ) : ℤ) = 3 := rfl
  rw [e] at this
  linarith

lemma ls_neg_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    legendreSym p (-1) = if p % 4 = 1 then 1 else -1 := by
  rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_eq_if_mod_four]
  have : p % 2 = 1 := by
    rcases Nat.Prime.eq_two_or_odd (Fact.out : p.Prime) with h | h
    · exact absurd h hp2
    · exact h
  simp [this]

lemma ls_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    legendreSym p 2 = if p % 8 = 1 ∨ p % 8 = 7 then 1 else -1 := by
  rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight]
  have : p % 2 = 1 := by
    rcases Nat.Prime.eq_two_or_odd (Fact.out : p.Prime) with h | h
    · exact absurd h hp2
    · exact h
  simp [this]

/-- `-3` is a non-square when `p ≡ 2 (mod 3)`. -/
lemma ns_neg_three {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (h3 : p % 3 = 2) :
    ¬ IsSquare (-(3 : ZMod p)) := by
  have hval : legendreSym p (-3) = -1 := by
    rw [show (-3 : ℤ) = -1 * 3 by norm_num, legendreSym.mul, ls_neg_one hp2]
    have hpodd : p % 2 = 1 := by
      rcases Nat.Prime.eq_two_or_odd (Fact.out : p.Prime) with h | h
      · exact absurd h hp2
      · exact h
    rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h4 | h4
    · rw [ls_three_one h4 h3, if_pos h4]; norm_num
    · rw [ls_three_three h4 h3, if_neg (by omega)]; norm_num
  have := (legendreSym.eq_neg_one_iff p).1 hval
  simpa using this

/-- `6` is a non-square when `p ≡ 2 (mod 3)` and `p ≡ 1, 3 (mod 8)`. -/
lemma ns_six {p : ℕ} [Fact p.Prime] (h3 : p % 3 = 2) (h8 : p % 8 = 1 ∨ p % 8 = 3) :
    ¬ IsSquare (6 : ZMod p) := by
  have hp2 : p ≠ 2 := by omega
  have hval : legendreSym p 6 = -1 := by
    rw [show (6 : ℤ) = 2 * 3 by norm_num, legendreSym.mul, ls_two hp2]
    rcases h8 with h8 | h8
    · rw [ls_three_one (by omega) h3, if_pos (by omega)]; norm_num
    · rw [ls_three_three (by omega) h3, if_neg (by omega)]; norm_num
  have := (legendreSym.eq_neg_one_iff p).1 hval
  simpa using this

lemma dvd_of_cast {p n : ℕ} (h : ((n : ℕ) : ZMod p) = 0) : p ∣ n :=
  (ZMod.natCast_eq_zero_iff n p).mp h

lemma two_ne_zero' {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  have := Nat.le_of_dvd (by norm_num) (dvd_of_cast h')
  omega

lemma branchA {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) (hns : ¬ IsSquare (-(2 : ZMod p)))
    (hpow : ∀ r : ℕ, r.Prime → r ∣ p - 1 → r ≠ 2 → (-(2 : ZMod p)) ^ ((p - 1) / r) ≠ 1) :
    orderOf (-(2 : ZMod p)) = p - 1 ∧ orderOf (-(1 : ZMod p) * (2 : ZMod p)⁻¹) = p - 1 := by
  have hp2 : p ≠ 2 := by omega
  have hn2 : (-(2 : ZMod p)) ≠ 0 := neg_ne_zero.mpr (two_ne_zero' hp3)
  have e : -(1 : ZMod p) * (2 : ZMod p)⁻¹ = (-(2 : ZMod p))⁻¹ := by
    rw [inv_neg]; ring
  refine ⟨ord_full hp2 _ hn2 hns hpow, ?_⟩
  rw [e]
  apply ord_full hp2 _ (inv_ne_zero hn2)
  · have h : (-(2 : ZMod p))⁻¹ = (-(2 : ZMod p)) * ((-(2 : ZMod p))⁻¹) ^ 2 := by
      rw [sq, ← mul_assoc, mul_inv_cancel₀ hn2, one_mul]
    rw [h]
    exact ns_mul_sq hns (inv_ne_zero hn2)
  · intro r hr hrd hr2 h
    rw [inv_pow, inv_eq_one] at h
    exact hpow r hr hrd hr2 h

lemma branchB {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) (hns3 : ¬ IsSquare (-(3 : ZMod p)))
    (hns6 : ¬ IsSquare (6 : ZMod p))
    (hpow : ∀ r : ℕ, r.Prime → r ∣ p - 1 → r ≠ 2 →
      (-(3 : ZMod p)) ^ ((p - 1) / r) ≠ 1 ∧
      (-(3 : ZMod p) * (4 : ZMod p)⁻¹) ^ ((p - 1) / r) ≠ 1 ∧
      ((6 : ZMod p)⁻¹) ^ ((p - 1) / r) ≠ 1) :
    orderOf (- (3 : ZMod p)) = p - 1 ∧ orderOf (- (3 : ZMod p) * (4 : ZMod p)⁻¹) = p - 1 ∧
      orderOf ((6 : ZMod p)⁻¹) = p - 1 := by
  have hp2 : p ≠ 2 := by omega
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero' hp3
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) (dvd_of_cast h')
    omega
  have h6 : (6 : ZMod p) ≠ 0 := by
    rw [show (6 : ZMod p) = 2 * 3 by norm_num]
    exact mul_ne_zero h2 h3
  have h4 : (4 : ZMod p) = 2 ^ 2 := by norm_num
  refine ⟨ord_full hp2 _ (neg_ne_zero.mpr h3) hns3 (fun r hr hrd hr2 => (hpow r hr hrd hr2).1),
    ord_full hp2 _ ?_ ?_ (fun r hr hrd hr2 => (hpow r hr hrd hr2).2.1),
    ord_full hp2 _ (inv_ne_zero h6) ?_ (fun r hr hrd hr2 => (hpow r hr hrd hr2).2.2)⟩
  · rw [h4]
    exact mul_ne_zero (neg_ne_zero.mpr h3) (inv_ne_zero (pow_ne_zero 2 h2))
  · rw [h4, ← inv_pow]
    exact ns_mul_sq hns3 (inv_ne_zero h2)
  · have h : (6 : ZMod p)⁻¹ = (6 : ZMod p) * ((6 : ZMod p)⁻¹) ^ 2 := by
      rw [sq, ← mul_assoc, mul_inv_cancel₀ h6, one_mul]
    rw [h]
    exact ns_mul_sq hns6 (inv_ne_zero h6)

lemma prime_dvd_two_mul {r q : ℕ} (hr : r.Prime) (hq : q.Prime) (h2 : r ≠ 2) (k : ℕ)
    (h : r ∣ 2 ^ k * q) : r = q := by
  rcases (Nat.Prime.dvd_mul hr).1 h with h' | h'
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h')) h2
  · exact (Nat.prime_dvd_prime_iff_eq hr hq).1 h'

lemma four_pow_mod (k : ℕ) : 4 ^ k % 3 = 1 := by
  rw [Nat.pow_mod]; norm_num

end OMAa242248R1H1

open OMAa242248R1H1 in
theorem OMA.solution : OMA.R_oeis_a242248_R1.H1 := by
  intro p hp hp3 hcase
  have hF : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hp3' : p % 3 ≠ 0 := by
    intro h
    have h3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h3
    omega
  by_cases h5 : p = 5
  · subst h5
    rw [if_pos (by norm_num)]
    refine branchA hp3 (ls_neg_two (by norm_num)) ?_
    intro r hr hrd hr2
    have h4 : r ∣ 2 ^ 2 := by norm_num at hrd ⊢; exact hrd
    exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h4)) hr2
  rcases hcase with ⟨e, he⟩ | hsafe | ⟨h41, hq⟩
  · -- Fermat primes
    have hr2 : ∀ r : ℕ, r.Prime → r ∣ p - 1 → r = 2 := by
      intro r hr hrd
      rw [he] at hrd
      exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow hrd)
    have he3 : 3 ≤ e := by
      rcases (show e = 0 ∨ e = 1 ∨ e = 2 ∨ 3 ≤ e by omega) with h | h | h | h
      · subst h; simp at he; omega
      · subst h; simp at he; omega
      · subst h; simp at he; omega
      · exact h
    have h8 : p % 8 = 1 := by
      have : 2 ^ e = 8 * 2 ^ (e - 3) := by
        rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]; congr 1; omega
      omega
    have h3 : p % 3 = 2 := by
      rcases Nat.even_or_odd e with ⟨k, hk⟩ | ⟨k, hk⟩
      · have : 2 ^ e = 4 ^ k := by
          rw [hk, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; omega
        have := four_pow_mod k
        omega
      · have : 2 ^ e = 2 * 4 ^ k := by
          rw [hk, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, pow_add]; ring
        have := four_pow_mod k
        omega
    rw [if_neg (by omega)]
    exact branchB hp3 (ns_neg_three hp2 h3) (ns_six h3 (by omega))
      (fun r hr hrd h2 => absurd (hr2 r hr hrd) h2)
  · -- safe primes `p = 2 q + 1`
    set q := (p - 1) / 2 with hqdef
    have hpq : p - 1 = 2 ^ 1 * q := by omega
    have hq2 : q ≠ 2 := by omega
    have hqodd : q % 2 = 1 := Nat.odd_iff.mp (hsafe.odd_of_ne_two hq2)
    have hrq : ∀ r : ℕ, r.Prime → r ∣ p - 1 → r ≠ 2 → (p - 1) / r = 2 := by
      intro r hr hrd hr2
      rw [hpq] at hrd
      have hrq' := prime_dvd_two_mul hr hsafe hr2 1 hrd
      rw [hpq, hrq', Nat.mul_div_cancel _ hsafe.pos]; norm_num
    by_cases h87 : p % 8 = 7
    · rw [if_pos (Or.inr h87)]
      refine branchA hp3 (ls_neg_two (Or.inr h87)) ?_
      intro r hr hrd hr2 h
      rw [hrq r hr hrd hr2] at h
      have h' : ((3 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination h
      have := Nat.le_of_dvd (by norm_num) (dvd_of_cast h')
      omega
    · have h83 : p % 8 = 3 := by omega
      have hq3 : q % 3 ≠ 0 := by
        intro h
        have h3 : 3 ∣ q := Nat.dvd_of_mod_eq_zero h
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hsafe).1 h3
        omega
      have h3 : p % 3 = 2 := by omega
      rw [if_neg (by omega)]
      refine branchB hp3 (ns_neg_three hp2 h3) (ns_six h3 (Or.inr h83)) ?_
      intro r hr hrd hr2
      rw [hrq r hr hrd hr2]
      have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero' hp3
      have h4 : (4 : ZMod p) ≠ 0 := by
        rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
      have h6 : (6 : ZMod p) ≠ 0 := by
        intro h
        have h' : ((6 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
        have := Nat.le_of_dvd (by norm_num) (dvd_of_cast h')
        omega
      refine ⟨?_, ?_, ?_⟩
      · intro h
        have h' : ((8 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination h
        have := Nat.le_of_dvd (by norm_num) (dvd_of_cast h')
        omega
      · intro h
        have hu : (4 : ZMod p) * (4 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h4
        have h' : ((7 : ℕ) : ZMod p) = 0 := by
          push_cast
          linear_combination (-16 : ZMod p) * h + 9 * (4 * (4 : ZMod p)⁻¹ + 1) * hu
        have hd := dvd_of_cast h'
        have := Nat.le_of_dvd (by norm_num) hd
        interval_cases p <;> omega
      · intro h
        have hv : (6 : ZMod p) * (6 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h6
        have h' : ((35 : ℕ) : ZMod p) = 0 := by
          push_cast
          linear_combination (-36 : ZMod p) * h + (6 * (6 : ZMod p)⁻¹ + 1) * hv
        have hd := dvd_of_cast h'
        have := Nat.le_of_dvd (by norm_num) hd
        interval_cases p <;> first | omega | norm_num at hp
  · -- `p = 4 q + 1`
    set q := (p - 1) / 4 with hqdef
    have hpq : p - 1 = 2 ^ 2 * q := by omega
    have hq2 : q ≠ 2 := by omega
    have hqodd : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
    have h85 : p % 8 = 5 := by omega
    rw [if_pos (Or.inl h85)]
    refine branchA hp3 (ls_neg_two (Or.inl h85)) ?_
    intro r hr hrd hr2 h
    rw [hpq] at hrd
    have hrq' := prime_dvd_two_mul hr hq hr2 2 hrd
    rw [hpq, hrq', Nat.mul_div_cancel _ hq.pos] at h
    have h' : ((15 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination h
    have hd := dvd_of_cast h'
    have := Nat.le_of_dvd (by norm_num) hd
    interval_cases p <;> omega
