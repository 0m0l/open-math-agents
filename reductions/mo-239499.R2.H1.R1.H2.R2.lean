import OMAReductions.R_mo_239499_R2_H1_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

-- Reduction mo-239499.R2.H1.R1.H2.R2 of step mo-239499.R2.H1.R1.H2
-- Credit: @Alienchisel
-- Source: https://mathoverflow.net/questions/239499

namespace OMA.R_mo_239499_R2_H1_R1_H2_R2

private theorem powerOfInvolution {M : Type*} [Monoid M] {x s : M} {k : ℕ}
    (hpow : x ^ k = s) (hsq : s ^ 2 = 1) (hne : s ≠ 1) :
    0 < orderOf x / 2 ∧
      ∀ e : ℕ, x ^ e = s ↔ ∃ a : ℕ, e = (orderOf x / 2) * (2 * a + 1) := by
  let m := orderOf x
  have hDouble (e : ℕ) (h : x ^ e = s) : m ∣ 2 * e := by
    apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm 2 e, pow_mul, h, hsq]
  have hNot (e : ℕ) (h : x ^ e = s) : ¬ m ∣ e := by
    intro hd
    exact hne (h.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hd))
  have hk : 0 < k := by
    by_contra h
    have h0 : k = 0 := by omega
    exact hne (by simpa [h0] using hpow.symm)
  have hmpos : 0 < m := Nat.pos_of_dvd_of_pos (hDouble k hpow) (by omega)
  have heven : 2 ∣ m := by
    by_contra h
    have hc : Nat.Coprime m 2 := (Nat.prime_two.coprime_iff_not_dvd.2 h).symm
    exact hNot k hpow (hc.dvd_of_dvd_mul_left (hDouble k hpow))
  obtain ⟨d, hm⟩ := heven
  have hhalf : orderOf x / 2 = d := by
    change m / 2 = d
    omega
  have hOddMultiple (e : ℕ) (h : x ^ e = s) : ∃ a : ℕ, e = d * (2 * a + 1) := by
    obtain ⟨t, ht⟩ := hDouble e h
    have he : e = d * t := by
      rw [hm, Nat.mul_assoc] at ht
      omega
    have htodd : t % 2 = 1 := by
      by_contra hNotOdd
      obtain ⟨a, ha⟩ : 2 ∣ t := Nat.dvd_of_mod_eq_zero (by omega)
      apply hNot e h
      exact ⟨a, by rw [he, ha, hm]; ac_rfl⟩
    exact ⟨t / 2, by rw [he, show 2 * (t / 2) + 1 = t by omega]⟩
  have hdSq : (x ^ d) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm d 2, ← hm]
    exact pow_orderOf_eq_one x
  have hPowOdd (a : ℕ) : x ^ (d * (2 * a + 1)) = x ^ d := by
    rw [pow_mul, pow_succ, pow_mul, hdSq, one_pow, one_mul]
  obtain ⟨a, ha⟩ := hOddMultiple k hpow
  have hdPow : x ^ d = s := by
    rw [ha, hPowOdd] at hpow
    exact hpow
  rw [hhalf]
  refine ⟨by omega, ?_⟩
  intro e
  refine ⟨hOddMultiple e, ?_⟩
  rintro ⟨t, rfl⟩
  exact (hPowOdd t).trans hdPow

private theorem twoPow_eq_negOne_iff (p e : ℕ) :
    (2 : ZMod p) ^ e = -1 ↔ p ∣ 2 ^ e + 1 := by
  rw [← ZMod.natCast_eq_zero_iff (2 ^ e + 1) p]
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, add_eq_zero_iff_eq_neg]

private theorem pairPow_eq_negOne_iff (p q e : ℕ) :
    ((2 : ZMod p), (2 : ZMod q)) ^ e = (-1, -1) ↔ p ∣ 2 ^ e + 1 ∧ q ∣ 2 ^ e + 1 := by
  constructor
  · intro h
    exact ⟨(twoPow_eq_negOne_iff p e).mp (congrArg Prod.fst h),
      (twoPow_eq_negOne_iff q e).mp (congrArg Prod.snd h)⟩
  · rintro ⟨hp, hq⟩
    exact Prod.ext ((twoPow_eq_negOne_iff p e).mpr hp) ((twoPow_eq_negOne_iff q e).mpr hq)

/-- Given one simultaneous minus-one exponent, every such exponent is an odd multiple
of the least one. -/
private theorem leastCommonExponent_spec {p q k : ℕ} (hp : 2 < p)
    (hpk : p ∣ 2 ^ k + 1) (hqk : q ∣ 2 ^ k + 1) :
    0 < (orderOf ((2 : ZMod p), (2 : ZMod q)) / 2) ∧
      ∀ e : ℕ, (p ∣ 2 ^ e + 1 ∧ q ∣ 2 ^ e + 1) ↔
        ∃ a : ℕ, e = (orderOf ((2 : ZMod p), (2 : ZMod q)) / 2) * (2 * a + 1) := by
  have hne : ((-1 : ZMod p), (-1 : ZMod q)) ≠ 1 := by
    intro h
    have hn : (-1 : ZMod p) = 1 := congrArg Prod.fst h
    have htwo : (2 : ZMod p) = 0 := calc
      _ = 1 + 1 := one_add_one_eq_two.symm
      _ = -1 + 1 := congrArg (fun x : ZMod p => x + 1) hn.symm
      _ = 0 := neg_add_cancel 1
    exact (not_le_of_gt hp)
      (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp htwo))
  have hsq : ((-1 : ZMod p), (-1 : ZMod q)) ^ 2 = 1 :=
    Prod.ext (neg_one_sq) (neg_one_sq)
  obtain ⟨hpos, hs⟩ := powerOfInvolution
    ((pairPow_eq_negOne_iff p q k).mpr ⟨hpk, hqk⟩) hsq hne
  exact ⟨hpos, fun e => (pairPow_eq_negOne_iff p q e).symm.trans (hs e)⟩

private theorem oddSquareAddFour (n : ℕ) (hn : n % 2 = 1) :
    (4 + n ^ 2) % 8 = 5 := by
  rw [Nat.add_mod, Nat.pow_mod]
  have hb := Nat.mod_lt n (by decide : 0 < 8)
  have ho : n % 8 % 2 = 1 := by rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)]; exact hn
  interval_cases hrem : n % 8 <;> simp_all

private theorem primeModFour {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hd : p ∣ 4 + n ^ 2) : p % 4 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have twoNe : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) hdiv)
  have hzero := (ZMod.natCast_eq_zero_iff (4 + n ^ 2) p).mpr hd
  push_cast at hzero
  have hneg : (n : ZMod p) ^ 2 = -(2 : ZMod p) ^ 2 := by linear_combination hzero
  have hne := ZMod.mod_four_ne_three_of_sq_eq_neg_sq' twoNe hneg
  obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
  omega

/-- Modular restrictions shared by the cofactor bound and the finite divisor check. -/
private theorem divisor_search_constraints {k p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : Nat.gcd ((p - 1) / 2) ((q - 1) / 2) = k)
    (hn : n % 2 = 1) (he : p * q = 4 + n ^ 2) :
    k % 4 = 2 ∧ 2 * k ∣ n ^ 2 + 3 := by
  have hqp4 := primeModFour hp (by omega) (he ▸ dvd_mul_right p q)
  have hqq4 := primeModFour hq (by omega) (he ▸ dvd_mul_left q p)
  have prod8 : (p * q) % 8 = 5 := he.symm ▸ oddSquareAddFour n hn
  have hpd : k ∣ (p - 1) / 2 := hg ▸ Nat.gcd_dvd_left _ _
  have hqd : k ∣ (q - 1) / 2 := hg ▸ Nat.gcd_dvd_right _ _
  have hkEven : 2 ∣ k := hg ▸ Nat.dvd_gcd (by omega) (by omega)
  have hkNotFour : ¬ 4 ∣ k := by
    intro h
    have hpdiv := h.trans hpd
    have hqdiv := h.trans hqd
    have hpOne : p % 8 = 1 := by omega
    have hqOne : q % 8 = 1 := by omega
    have hab : (p * q) % 8 = 1 := by rw [Nat.mul_mod, hpOne, hqOne]
    omega
  have hkp : 2 * k ∣ p - 1 := by
    obtain ⟨w, hw⟩ := hpd
    refine ⟨w, ?_⟩
    have hexact : p - 1 = 2 * ((p - 1) / 2) := by omega
    rw [hexact, hw, mul_assoc]
  have hkq : 2 * k ∣ q - 1 := by
    obtain ⟨w, hw⟩ := hqd
    refine ⟨w, ?_⟩
    have hexact : q - 1 = 2 * ((q - 1) / 2) := by omega
    rw [hexact, hw, mul_assoc]
  have hpmod : 1 ≡ p [MOD 2 * k] := (Nat.modEq_iff_dvd' hp.pos).2 hkp
  have hqmod : 1 ≡ q [MOD 2 * k] := (Nat.modEq_iff_dvd' hq.pos).2 hkq
  have hmod : 1 ≡ 4 + n ^ 2 [MOD 2 * k] := by
    simpa only [one_mul, he] using hpmod.mul hqmod
  have hdiv := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 4 + n ^ 2)).1 hmod
  exact ⟨by omega, by simpa only [show 4 + n ^ 2 - 1 = n ^ 2 + 3 by omega] using hdiv⟩


/-- The first range of least common exponents. -/
def H1 : Prop :=
  ∀ d : ℕ, d ≤ 554 → d % 4 = 2 →
    ∀ p q : ℕ, p.Prime → q.Prime → p ∣ 2 ^ d + 1 → q ∣ 2 ^ d + 1 →
      73 < p → p ≤ q → d ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2) →
        ∀ n : ℕ, n % 2 = 1 → 2 * d ∣ n ^ 2 + 3 → p * q ≠ 4 + n ^ 2

/-- The second range of least common exponents. -/
def H2 : Prop :=
  ∀ d : ℕ, 554 < d → d ≤ 854 → d % 4 = 2 →
    ∀ p q : ℕ, p.Prime → q.Prime → p ∣ 2 ^ d + 1 → q ∣ 2 ^ d + 1 →
      73 < p → p ≤ q → d ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2) →
        ∀ n : ℕ, n % 2 = 1 → 2 * d ∣ n ^ 2 + 3 → p * q ≠ 4 + n ^ 2

/-- The third range of least common exponents. -/
def H3 : Prop :=
  ∀ d : ℕ, 854 < d → d ≤ 1022 → d % 4 = 2 →
    ∀ p q : ℕ, p.Prime → q.Prime → p ∣ 2 ^ d + 1 → q ∣ 2 ^ d + 1 →
      73 < p → p ≤ q → d ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2) →
        ∀ n : ℕ, n % 2 = 1 → 2 * d ∣ n ^ 2 + 3 → p * q ≠ 4 + n ^ 2

/-- Any remaining case has least common exponent strictly above 1022. -/
def H4 : Prop :=
  ∀ d : ℕ, 1022 < d → d % 4 = 2 →
    ∀ p q : ℕ, p.Prime → q.Prime → p ∣ 2 ^ d + 1 → q ∣ 2 ^ d + 1 →
      73 < p → p ≤ q → d = orderOf ((2 : ZMod p), (2 : ZMod q)) / 2 →
        ∀ n : ℕ, n % 2 = 1 → 2 * d ∣ n ^ 2 + 3 → p * q ≠ 4 + n ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_239499_R2_H1_R1.H2 := by
  intro h1 h2 h3 h4 k _ p hpk q hqk hpbig hpq hg n hn he
  obtain ⟨hp, hpd, _⟩ := Nat.mem_primeFactors.mp hpk
  obtain ⟨hq, hqd, _⟩ := Nat.mem_primeFactors.mp hqk
  obtain ⟨hk4, hkn⟩ := divisor_search_constraints hp hq hpbig hpq hg hn he
  let d := orderOf ((2 : ZMod p), (2 : ZMod q)) / 2
  obtain ⟨_, hs⟩ := leastCommonExponent_spec (by omega : 2 < p) hpd hqd
  obtain ⟨a, ha⟩ := (hs k).mp ⟨hpd, hqd⟩
  have hk : k = d * (2 * a + 1) := ha
  have hd : d ∣ k := ⟨2 * a + 1, hk⟩
  have hdg : d ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2) := hg.symm ▸ hd
  have hdm : d % 4 = 2 := by
    rw [hk, Nat.mul_mod] at hk4
    have odd : (2 * a + 1) % 4 = 1 ∨ (2 * a + 1) % 4 = 3 := by omega
    rcases odd with h | h <;> rw [h] at hk4 <;> omega
  have hdn : 2 * d ∣ n ^ 2 + 3 := (Nat.mul_dvd_mul_left 2 hd).trans hkn
  obtain ⟨hpd', hqd'⟩ := (hs d).mpr ⟨0, by simp [d]⟩
  by_cases ha : d ≤ 554
  · exact h1 d ha hdm p q hp hq hpd' hqd' hpbig hpq hdg n hn hdn he
  by_cases hb : d ≤ 854
  · exact h2 d (by omega) hb hdm p q hp hq hpd' hqd' hpbig hpq hdg n hn hdn he
  by_cases hc : d ≤ 1022
  · exact h3 d (by omega) hc hdm p q hp hq hpd' hqd' hpbig hpq hdg n hn hdn he
  · exact h4 d (by omega) hdm p q hp hq hpd' hqd' hpbig hpq rfl n hn hdn he

end OMA.R_mo_239499_R2_H1_R1_H2_R2
