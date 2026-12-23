import OMAReductions.R_Erdos939_erdos_939_R1_H1_R1
import Mathlib

-- Reduction target: https://lefttosolve.com/p/Erdos939.erdos_939.R1.H1.R1.H2

-- Credit: @TheBeems
/-!
# Parity and prime support of a weighted fourth-power triple

The fourth-full parametrization in the parent leaves exactly one even
base, which can be put in the first position or in the sum. Modulo 16,
the weights of the odd terms must agree in the first case and add to
zero in the second. Both summand weights cannot be squares in the
second case, by reduction modulo 8.

If the summand weights are squares, a prime on the right has a square
root of minus one and is 1 modulo 4. For fourth-power weights it has a
unit of order eight and is 1 modulo 8. Fermat's square obstruction then
also rules out a square weight on the right. These restrictions apply
to the weighted equation without an extra hypothesis on the search range.

The right-hand weight is determined once the other five variables are
known. For the sum `m = a^4*u + b^4*v`, the divisibility window
`c^4 ∣ m ∣ c^7` guarantees that `m / c^4` is a positive divisor of
`c^3`. The search can therefore impose the same parity and prime
conditions with that calculated quotient.
-/

namespace OMA.R_Erdos939_erdos_939_R1_H1_R1_H2_R1

private def Weighted (a b c u v w : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < u ∧ 0 < v ∧ 0 < w ∧
    a.Coprime b ∧ u ∣ a^3 ∧ v ∣ b^3 ∧ w ∣ c^3 ∧ a^4*u + b^4*v = c^4*w

private def FourthPower (u : ℕ) : Prop := ∃ x : ℕ, u = x^4

private theorem base_dvd (a u : ℕ) : a ∣ a^4*u :=
  (dvd_pow_self a (by decide : 4 ≠ 0)).trans (dvd_mul_right _ _)

private theorem weighted_coprime {a b u v : ℕ} (hab : a.Coprime b)
    (hdu : u ∣ a^3) (hdv : v ∣ b^3) : (a^4*u).Coprime (b^4*v) := by
  have hdvd {x s : ℕ} (h : s ∣ x^3) : x^4*s ∣ x^7 := by
    rw [show (7 : ℕ) = 4+3 from rfl, pow_add]
    exact Nat.mul_dvd_mul_left _ h
  exact ((hab.pow 7 7).coprime_dvd_left (hdvd hdu)).coprime_dvd_right (hdvd hdv)

private theorem target_coprime {a b c u v w : ℕ} (h : Weighted a b c u v w) :
    a.Coprime c ∧ b.Coprime c := by
  obtain ⟨_, _, _, _, _, _, hab, hdu, hdv, _, he⟩ := h
  have hab' := weighted_coprime hab hdu hdv
  have ha' : (a^4*u).Coprime (c^4*w) := by
    rw [← he]
    exact Nat.coprime_self_add_right.mpr hab'
  have hb' : (b^4*v).Coprime (c^4*w) := by
    rw [← he]
    exact Nat.coprime_add_self_right.mpr hab'.symm
  exact ⟨(ha'.coprime_dvd_left (base_dvd a u)).coprime_dvd_right (base_dvd c w),
    (hb'.coprime_dvd_left (base_dvd b v)).coprime_dvd_right (base_dvd c w)⟩

private theorem odd_of_coprime_even {a b : ℕ} (hc : a.Coprime b) (ha : Even a) : Odd b := by
  by_contra hb
  have he := Nat.not_odd_iff_even.mp hb
  have h := (hc.coprime_dvd_left (even_iff_two_dvd.mp ha)).coprime_dvd_right (even_iff_two_dvd.mp he)
  exact (by decide : ¬ (2 : ℕ).Coprime 2) h

private theorem odd_weight {a u : ℕ} (ha : Odd a) (hdu : u ∣ a^3) : Odd u := by
  obtain ⟨k, hk⟩ := hdu
  have hh : Odd (a^3) := ha.pow
  rw [hk] at hh
  exact Nat.Odd.of_mul_left hh

private theorem odd_term {a u : ℕ} (ha : Odd a) (hdu : u ∣ a^3) : Odd (a^4*u) :=
  (show Odd (a^4) from ha.pow).mul (odd_weight ha hdu)

private theorem even_four_mod16 {a : ℕ} (ha : Even a) : (a : ZMod 16)^4 = 0 := by
  obtain ⟨k, hk⟩ := ha
  rw [hk]
  push_cast
  generalize (k : ZMod 16) = x
  revert x
  decide

private theorem odd_four_mod16 {a : ℕ} (ha : Odd a) : (a : ZMod 16)^4 = 1 := by
  obtain ⟨k, hk⟩ := ha
  rw [hk]
  push_cast
  generalize (k : ZMod 16) = x
  revert x
  decide

private theorem odd_mul_self_mod8 {a : ℕ} (ha : Odd a) :
    (a : ZMod 8)*(a : ZMod 8) = 1 := by
  obtain ⟨k, hk⟩ := ha
  rw [hk]
  push_cast
  generalize (k : ZMod 8) = x
  revert x
  decide

private theorem summand_congruence {a b c u v w : ℕ} (ha : Even a) (hb : Odd b) (hc : Odd c)
    (he : a^4*u + b^4*v = c^4*w) : Nat.ModEq 16 v w := by
  have h := congrArg (fun t : ℕ => (t : ZMod 16)) he
  push_cast at h
  apply (ZMod.natCast_eq_natCast_iff v w 16).mp
  simpa [even_four_mod16 ha, odd_four_mod16 hb, odd_four_mod16 hc] using h

private theorem target_congruence {a b c u v w : ℕ} (ha : Odd a) (hb : Odd b) (hc : Even c)
    (he : a^4*u + b^4*v = c^4*w) : Nat.ModEq 16 (u+v) 0 := by
  have h := congrArg (fun t : ℕ => (t : ZMod 16)) he
  push_cast at h
  apply (ZMod.natCast_eq_natCast_iff (u+v) 0 16).mp
  simpa [odd_four_mod16 ha, odd_four_mod16 hb, even_four_mod16 hc] using h

private theorem even_target_nonsquare {a b u v : ℕ} (ha : Odd a) (hb : Odd b)
    (hdu : u ∣ a^3) (hdv : v ∣ b^3) (hmod : Nat.ModEq 16 (u+v) 0) :
    ¬ (IsSquare u ∧ IsSquare v) := by
  rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  have huo := odd_weight ha hdu
  have hvo := odd_weight hb hdv
  rw [hx] at huo
  rw [hy] at hvo
  have hcastu : (u : ZMod 8) = 1 := by
    rw [hx, Nat.cast_mul]
    exact odd_mul_self_mod8 (Nat.Odd.of_mul_left huo)
  have hcastv : (v : ZMod 8) = 1 := by
    rw [hy, Nat.cast_mul]
    exact odd_mul_self_mod8 (Nat.Odd.of_mul_left hvo)
  have h8 : Nat.ModEq 8 (u+v) 0 := hmod.of_dvd (by decide)
  have hzero := (ZMod.natCast_eq_natCast_iff (u+v) 0 8).mpr h8
  rw [Nat.cast_add, Nat.cast_zero, hcastu, hcastv] at hzero
  exact (by decide : (1 : ZMod 8) + 1 ≠ 0) hzero

private theorem pow_sum_order {p A B k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hab : A.Coprime B) (hd : p ∣ A^(2^k) + B^(2^k)) : 2^(k+1) ∣ p-1 := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsum : (A : ZMod p)^(2^k) + (B : ZMod p)^(2^k) = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (A^(2^k) + B^(2^k)) p).mpr hd
  have hB : (B : ZMod p) ≠ 0 := by
    intro hb
    have hA0 : (A : ZMod p)^(2^k) = 0 := by
      simpa [hb, show 2^k ≠ (0 : ℕ) by positivity] using hsum
    have ha : (A : ZMod p) = 0 := by
      by_contra h
      exact (pow_ne_zero _ h) hA0
    have hda := (ZMod.natCast_eq_zero_iff A p).mp ha
    have hdb := (ZMod.natCast_eq_zero_iff B p).mp hb
    exact hp.not_dvd_one (by simpa [hab.gcd_eq_one] using Nat.dvd_gcd hda hdb)
  let x : ZMod p := (A : ZMod p)/(B : ZMod p)
  have hneg : x^(2^k) = -1 := by
    unfold x
    rw [div_pow, div_eq_iff (pow_ne_zero _ hB)]
    linear_combination hsum
  have hOne : x^(2^(k+1)) = 1 := by rw [pow_succ 2 k, pow_mul, hneg]; simp
  have hNe : x^(2^k) ≠ 1 := by
    rw [hneg]
    intro he
    have htwo : (2 : ZMod p) = 0 := by linear_combination -he
    have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using htwo)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdiv)
  have ho : orderOf x = 2^(k+1) := orderOf_eq_prime_pow (p := 2) hNe hOne
  have hx0 : x ≠ 0 := by
    intro hz
    simp [hz, show 2^(k+1) ≠ (0 : ℕ) by positivity] at hOne
  exact ho ▸ ZMod.orderOf_dvd_card_sub_one hx0

private theorem square_case_support {a b c u v w : ℕ} (h : Weighted a b c u v w)
    (ho : Odd c) (hu : IsSquare u) (hv : IsSquare v) :
    ∀ p ∈ c.primeFactors, p % 4 = 1 := by
  obtain ⟨_, _, _, _, _, _, hab, hdu, hdv, _, he⟩ := h
  obtain ⟨x, hx⟩ := hu
  obtain ⟨y, hy⟩ := hv
  have ha : a^4*u = (a^2*x)^2 := by rw [hx]; ring
  have hb : b^4*v = (b^2*y)^2 := by rw [hy]; ring
  have hc : (a^2*x).Coprime (b^2*y) := by
    have hct := weighted_coprime hab hdu hdv
    rw [ha, hb] at hct
    exact (hct.coprime_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0))).coprime_dvd_right
      (dvd_pow_self _ (by decide : 2 ≠ 0))
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hdp := Nat.dvd_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := fun hh => ho.not_two_dvd_nat (hh ▸ hdp)
  have hd : p ∣ (a^2*x)^2 + (b^2*y)^2 := by
    rw [← ha, ← hb, he]
    exact hdp.trans (base_dvd c w)
  have h4 : 4 ∣ p-1 := pow_sum_order (k := 1) hprime hp2 hc hd
  have hm := Nat.mod_eq_zero_of_dvd h4
  have hpt := hprime.two_le
  omega

private theorem fourth_case_support {a b c u v w : ℕ} (h : Weighted a b c u v w)
    (ho : Odd c) (hu : FourthPower u) (hv : FourthPower v) :
    ¬ IsSquare w ∧ ∀ p ∈ c.primeFactors, p % 8 = 1 := by
  obtain ⟨ha0, hb0, _, hu0, hv0, _, hab, hdu, hdv, _, he⟩ := h
  obtain ⟨x, hx⟩ := hu
  obtain ⟨y, hy⟩ := hv
  have ha : a^4*u = (a*x)^4 := by rw [hx]; ring
  have hb : b^4*v = (b*y)^4 := by rw [hy]; ring
  have hc : (a*x).Coprime (b*y) := by
    have hct := weighted_coprime hab hdu hdv
    rw [ha, hb] at hct
    exact (hct.coprime_dvd_left (dvd_pow_self _ (by decide : 4 ≠ 0))).coprime_dvd_right
      (dvd_pow_self _ (by decide : 4 ≠ 0))
  rw [ha, hb] at he
  constructor
  · rintro ⟨z, hz⟩
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx; omega
    have hy0 : y ≠ 0 := by rintro rfl; simp at hy; omega
    have haZ : (↑(a*x) : ℤ) ≠ 0 := by exact_mod_cast Nat.mul_ne_zero ha0.ne' hx0
    have hbZ : (↑(b*y) : ℤ) ≠ 0 := by exact_mod_cast Nat.mul_ne_zero hb0.ne' hy0
    have hEq : (↑(a*x) : ℤ)^4 + (↑(b*y) : ℤ)^4 = (c : ℤ)^4*(w : ℤ) := by exact_mod_cast he
    have hz' : (w : ℤ) = (z : ℤ)*(z : ℤ) := by exact_mod_cast hz
    have hEq' : (↑(a*x) : ℤ)^4 + (↑(b*y) : ℤ)^4 = ((c : ℤ)^2*(z : ℤ))^2 := by
      rw [hEq, hz']
      ring
    exact not_fermat_42 haZ hbZ hEq'
  · intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdp := Nat.dvd_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := fun hh => ho.not_two_dvd_nat (hh ▸ hdp)
    have hd : p ∣ (a*x)^4 + (b*y)^4 := by rw [he]; exact hdp.trans (base_dvd c w)
    have h8 : 8 ∣ p-1 := pow_sum_order (k := 2) hprime hp2 hc hd
    have hm := Nat.mod_eq_zero_of_dvd h8
    have hpt := hprime.two_le
    omega

/-- Normalized alternatives for the even summand and even target. -/
private def normalizedWitness : Prop :=
  ∃ a b c u v w : ℕ, Weighted a b c u v w ∧ a.Coprime c ∧ b.Coprime c ∧
    ((Even a ∧ Odd b ∧ Odd c ∧ Nat.ModEq 16 v w ∧
        (IsSquare u → IsSquare v → ∀ p ∈ c.primeFactors, p % 4 = 1) ∧
        (FourthPower u → FourthPower v → ¬ IsSquare w ∧ ∀ p ∈ c.primeFactors, p % 8 = 1)) ∨
      (Odd a ∧ Odd b ∧ Even c ∧ Nat.ModEq 16 (u+v) 0 ∧ ¬ (IsSquare u ∧ IsSquare v)))

private theorem from_even_addend {a b c u v w : ℕ} (h : Weighted a b c u v w) (ha : Even a) :
    normalizedWitness := by
  obtain ⟨hac, hbc⟩ := target_coprime h
  have h' := h
  obtain ⟨_, _, _, _, _, _, hab, _, _, _, he⟩ := h'
  have hb := odd_of_coprime_even hab ha
  have hc := odd_of_coprime_even hac ha
  exact ⟨a, b, c, u, v, w, h, hac, hbc, Or.inl ⟨ha, hb, hc, summand_congruence ha hb hc he,
    square_case_support h hc, fourth_case_support h hc⟩⟩

theorem normalization : OMA.R_Erdos939_erdos_939_R1_H1_R1.H2 ↔ normalizedWitness := by
  constructor
  · rintro ⟨a, b, c, u, v, w, ha, hb, hc, hu, hv, hw, hab, hdu, hdv, hdw, he⟩
    have h : Weighted a b c u v w := ⟨ha, hb, hc, hu, hv, hw, hab, hdu, hdv, hdw, he⟩
    rcases Nat.even_or_odd a with haEven | haOdd
    · exact from_even_addend h haEven
    rcases Nat.even_or_odd b with hbEven | hbOdd
    · exact from_even_addend (a := b) (b := a) (u := v) (v := u)
        ⟨hb, ha, hc, hv, hu, hw, hab.symm, hdv, hdu, hdw, (add_comm _ _).trans he⟩ hbEven
    have hcEven : Even c := by
      by_contra hnot
      have hco := Nat.not_even_iff_odd.mp hnot
      have hsum := (odd_term haOdd hdu).add_odd (odd_term hbOdd hdv)
      rw [he] at hsum
      exact (Nat.not_odd_iff_even.mpr hsum) (odd_term hco hdw)
    obtain ⟨hac, hbc⟩ := target_coprime h
    have hmod := target_congruence haOdd hbOdd hcEven he
    exact ⟨a, b, c, u, v, w, h, hac, hbc, Or.inr ⟨haOdd, hbOdd, hcEven, hmod,
      even_target_nonsquare haOdd hbOdd hdu hdv hmod⟩⟩
  · rintro ⟨a, b, c, u, v, w, h, _, _, _⟩
    exact ⟨a, b, c, u, v, w, h⟩

/-- The normalized search in the two addend bases, two addend weights, and target base. -/
private def normalizedQuotient : Prop :=
  ∃ a b c u v : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < u ∧ 0 < v ∧
    a.Coprime b ∧ u ∣ a^3 ∧ v ∣ b^3 ∧ a.Coprime c ∧ b.Coprime c ∧
    let m := a^4*u + b^4*v
    c^4 ∣ m ∧ m ∣ c^7 ∧
      ((Even a ∧ Odd b ∧ Odd c ∧ Nat.ModEq 16 v (m / c^4) ∧
          (IsSquare u → IsSquare v → ∀ p ∈ c.primeFactors, p % 4 = 1) ∧
          (FourthPower u → FourthPower v →
            ¬ IsSquare (m / c^4) ∧ ∀ p ∈ c.primeFactors, p % 8 = 1)) ∨
        (Odd a ∧ Odd b ∧ Even c ∧ Nat.ModEq 16 (u+v) 0 ∧ ¬ (IsSquare u ∧ IsSquare v)))

/-- Every normalized weighted witness already satisfies the quotient search. -/
theorem quotient_from_weighted : normalizedWitness → normalizedQuotient := by
  rintro ⟨a, b, c, u, v, w, ⟨ha, hb, hc, hu, hv, _, hab, hdu, hdv, hdw, he⟩,
    hac, hbc, hshape⟩
  have h4 : c^4 ∣ a^4*u + b^4*v := ⟨w, he⟩
  have h7 : a^4*u + b^4*v ∣ c^7 := by
    rw [he, show (7 : ℕ) = 4+3 from rfl, pow_add]
    exact Nat.mul_dvd_mul_left _ hdw
  have hq : (a^4*u + b^4*v) / c^4 = w :=
    Nat.eq_of_mul_eq_mul_left (pow_pos hc 4) ((Nat.mul_div_cancel' h4).trans he)
  refine ⟨a, b, c, u, v, ha, hb, hc, hu, hv, hab, hdu, hdv, hac, hbc, h4, h7, ?_⟩
  simpa only [hq] using hshape

/-- A positive integer in the divisibility window has the required quotient. -/
theorem quotient_from_window {c m : ℕ} (hc : 0 < c) (hm : 0 < m)
    (h4 : c^4 ∣ m) (h7 : m ∣ c^7) :
    0 < m / c^4 ∧ m / c^4 ∣ c^3 ∧ c^4 * (m / c^4) = m := by
  have he : c^4 * (m / c^4) = m := Nat.mul_div_cancel' h4
  have hp : 0 < m / c^4 := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact hm.ne' (by simpa only [hz, mul_zero] using he.symm)
  obtain ⟨k, hk⟩ := h7
  have hmul : c^4 * c^3 = c^4 * ((m / c^4) * k) := by
    calc
      _ = c^7 := by rw [← pow_add]
      _ = m*k := hk
      _ = (c^4 * (m / c^4)) * k := congrArg (· * k) he.symm
      _ = _ := Nat.mul_assoc _ _ _
  exact ⟨hp, ⟨k, Nat.eq_of_mul_eq_mul_left (pow_pos hc 4) hmul⟩, he⟩

/-- Recover the omitted coefficient from two divisibility tests. -/
def H1 : Prop :=
  ∀ c m : ℕ, 0 < c → 0 < m → c^4 ∣ m → m ∣ c^7 →
    0 < m / c^4 ∧ m / c^4 ∣ c^3 ∧ c^4 * (m / c^4) = m

/-- Find normalized bases and addend weights that satisfy the quotient search. -/
def H2 : Prop := normalizedQuotient

theorem main : H1 → H2 → OMA.R_Erdos939_erdos_939_R1_H1_R1.H2 := by
  rintro hq ⟨a, b, c, u, v, ha, hb, hc, hu, hv, hab, hdu, hdv, hac, hbc, h4, h7, hshape⟩
  let m := a^4*u + b^4*v
  have hm : 0 < m := by dsimp [m]; positivity
  obtain ⟨hw, hdw, he⟩ := hq c m hc hm h4 h7
  have h : Weighted a b c u v (m / c^4) :=
    ⟨ha, hb, hc, hu, hv, hw, hab, hdu, hdv, hdw, he.symm⟩
  exact normalization.mpr ⟨a, b, c, u, v, m / c^4, h, hac, hbc, hshape⟩

end OMA.R_Erdos939_erdos_939_R1_H1_R1_H2_R1
