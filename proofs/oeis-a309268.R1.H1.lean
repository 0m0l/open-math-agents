import OMAReductions.R_oeis_a309268_R1
import Mathlib.NumberTheory.ArithmeticFunction.Carmichael

-- Step oeis-a309268.R1.H1
-- Credit: @KOTATOYADA

open OMA.S_oeis_a309268 ArithmeticFunction

private theorem unit_pow {m : ℕ} (hm : IsCarmichael m) (u : (ZMod m)ˣ) :
    u ^ (m - 1) = 1 := by
  have : NeZero m := ⟨by have := hm.1; omega⟩
  apply Units.ext
  have h := (ZMod.natCast_eq_natCast_iff _ _ m).mpr
    (hm.2.2 _ (ZMod.val_coe_unit_coprime u))
  simpa only [Nat.cast_pow, ZMod.natCast_zmod_val, Nat.cast_one, Units.val_pow_eq_pow_val,
    Units.val_one] using h

private theorem even_index {m : ℕ} (hm : IsCarmichael m) : Even (m - 1) := by
  by_contra hn
  have ho : Odd (m - 1) := Nat.not_even_iff_odd.mp hn
  have hu := unit_pow hm (-1)
  have h : (-1 : ZMod m) = 1 := by
    simpa [ho.neg_one_pow] using congrArg (fun u : (ZMod m)ˣ => (u : ZMod m)) hu
  have hd : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp (by
    push_cast
    rw [← one_add_one_eq_two, ← neg_eq_iff_add_eq_zero]
    exact h)
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
  have hm2 : m = 2 := by have := hm.1; omega
  exact hm.2.1 (hm2 ▸ Nat.prime_two)

private theorem exponent_dvd {m : ℕ} (hm : IsCarmichael m) :
    carmichael m ∣ m - 1 := by
  rw [carmichael_eq_exponent (by have := hm.1; omega)]
  exact Monoid.exponent_dvd_of_forall_pow_eq_one (unit_pow hm)

private theorem prime_index_and_square {m p : ℕ} (hm : IsCarmichael m) (hp : p.Prime)
    (hpm : p ∣ m) : (p - 1) ∣ (m - 1) ∧ ¬ p ^ 2 ∣ m := by
  constructor
  · by_cases h : p = 2
    · subst p
      exact one_dvd _
    · have he : carmichael p = p - 1 := by
        simpa [Nat.totient_prime hp] using carmichael_pow_of_prime_ne_two 1 hp h
      rw [← he]
      exact (carmichael_dvd hpm).trans (exponent_dvd hm)
  · intro hsq
    have he : p ∣ carmichael (p ^ 2) := by
      by_cases h : p = 2
      · subst p
        rw [carmichael_two_pow_of_le_two (by decide : 2 ≤ 2)]
        decide
      · rw [carmichael_pow_of_prime_ne_two 2 hp h,
          Nat.totient_prime_pow hp (by decide : 0 < 2)]
        exact ⟨p - 1, by simp⟩
    have hd := he.trans ((carmichael_dvd hsq).trans (exponent_dvd hm))
    have hh : p ∣ m - (m - 1) := Nat.dvd_sub hpm hd
    rw [show m - (m - 1) = 1 by have := hm.1; omega] at hh
    exact hp.not_dvd_one hh

private theorem den_add {p : ℕ} (hp : p.Prime) {a b : ℚ}
    (ha : ¬ p ∣ a.den) (hb : ¬ p ∣ b.den) : ¬ p ∣ (a + b).den := by
  intro h
  exact (hp.dvd_mul.mp (h.trans (Rat.add_den_dvd a b))).elim ha hb

private theorem den_sum {p : ℕ} (hp : p.Prime) (s : Finset ℕ)
    (h : ∀ q ∈ s, q.Prime ∧ q ≠ p) :
    ¬ p ∣ (∑ q ∈ s, (1 : ℚ) / q).den := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hp.not_dvd_one
  | @insert a s ha ih =>
    obtain ⟨ha', hap⟩ := h a (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert ha]
    apply den_add hp
    · simpa [ha'.ne_zero] using fun hd : p ∣ a =>
        hap ((Nat.prime_dvd_prime_iff_eq hp ha').mp hd).symm
    · exact ih fun q hq => h q (Finset.mem_insert_of_mem hq)

private theorem corrected_den {k p : ℕ} (hp : p.Prime)
    (hlt : p < 2 * k + 2) (hd : (p - 1) ∣ 2 * k) :
    ¬ p ∣ (bernoulli (2 * k) + 1 / (p : ℚ)).den := by
  classical
  let s := (Finset.range (2 * k + 2)).filter fun q => q.Prime ∧ (q - 1) ∣ 2 * k
  have hmem : p ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hp, hd⟩
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  change (z : ℚ) = bernoulli (2 * k) + ∑ q ∈ s, (1 : ℚ) / q at hz
  have heq : bernoulli (2 * k) + 1 / (p : ℚ) =
      (z : ℚ) + -(∑ q ∈ s.erase p, (1 : ℚ) / q) := by
    rw [← Finset.sum_erase_add s _ hmem] at hz
    linarith
  rw [heq]
  apply den_add hp
  · simpa using hp.not_dvd_one
  · rw [Rat.neg_den]
    exact den_sum hp _ fun q hq =>
      ⟨(Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).2.1, (Finset.mem_erase.mp hq).1⟩

-- A reduced fraction whose denominator has exactly one factor p.
private theorem den_test {p b : ℕ} (hp : p.Prime) (hb : ¬ p ∣ b) (a : ℤ) :
    p ∣ (Rat.divInt a (↑(p * b) : ℤ)).den ↔ (a : ZMod p) ≠ 0 := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (fun h : b = 0 => hb (h ▸ dvd_zero _))
  have div_eq : Rat.divInt a (↑(p * b) : ℤ) = (a : ℚ) / ((p : ℚ) * b) := by
    rw [Rat.divInt_eq_div]
    push_cast
    rfl
  constructor
  · intro h ha
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha
    have he : Rat.divInt a (↑(p * b) : ℤ) = Rat.divInt c (b : ℤ) := by
      rw [div_eq, Rat.divInt_eq_div, hc]
      push_cast
      field_simp
    rw [he] at h
    have hdiv : (Rat.divInt c (b : ℤ)).den ∣ b := by exact_mod_cast Rat.den_dvd c (b : ℤ)
    exact hb (h.trans hdiv)
  · intro ha
    let q := Rat.divInt a (↑(p * b) : ℤ)
    change p ∣ q.den
    have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have hq : (q.num : ℚ) / q.den = (a : ℚ) / ((p : ℚ) * b) :=
      q.num_div_den.trans div_eq
    have hcross : q.num * ((p : ℤ) * b) = a * q.den := by
      exact_mod_cast (div_eq_div_iff hden (mul_ne_zero hp0 hb0)).mp hq
    have hmod := congrArg (fun t : ℤ => (t : ZMod p)) hcross
    push_cast at hmod
    have : Fact p.Prime := ⟨hp⟩
    simp only [ZMod.natCast_self, zero_mul, mul_zero] at hmod
    exact (ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp hmod.symm).resolve_left ha)

theorem OMA.solution : OMA.R_oeis_a309268_R1.H1 := by
  intro m hm p hp hpm
  have : Fact p.Prime := ⟨hp⟩
  let t := m / p
  have hmt : p * t = m := Nat.mul_div_cancel' hpm
  have hm0 : m ≠ 0 := by have := hm.1; omega
  have ht0 : t ≠ 0 := fun h => hm0 (by rw [← hmt, h, mul_zero])
  have ht : ¬ p ∣ t := by
    obtain ⟨_, hs⟩ := prime_index_and_square hm hp hpm
    intro h
    obtain ⟨u, hu⟩ := h
    exact hs ⟨u, by rw [← hmt, hu]; ring⟩
  have hidx : m - 1 = 2 * ((m - 1) / 2) := by
    obtain ⟨k, hk⟩ := even_index hm
    omega
  let B := bernoulli (m - 1)
  let C := B + 1 / (p : ℚ)
  have he : ¬ p ∣ C.den := by
    have hl := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hpm
    have hd := (prime_index_and_square hm hp hpm).1
    dsimp [C, B]
    rw [hidx] at hd ⊢
    exact corrected_den hp (by omega) hd
  have hb0 : (B.den : ℚ) ≠ 0 := by exact_mod_cast B.den_ne_zero
  have hc0 : (C.den : ℚ) ≠ 0 := by exact_mod_cast C.den_ne_zero
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hrat : (B.num : ℚ) / B.den + 1 / (p : ℚ) = (C.num : ℚ) / C.den := by
    rw [Rat.num_div_den, Rat.num_div_den]
  have hc : (B.num * ↑p + ↑B.den) * ↑C.den = C.num * (↑B.den * ↑p) := by
    field_simp at hrat
    rw [mul_comm C.num]
    exact_mod_cast hrat
  have hcd := congrArg (fun a : ℤ => (a : ZMod p)) hc
  push_cast at hcd
  simp only [ZMod.natCast_self, mul_zero, zero_add] at hcd
  have he' : (C.den : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp he
  obtain ⟨d, hd⟩ := (ZMod.natCast_eq_zero_iff _ _).mp
    ((mul_eq_zero.mp hcd).resolve_right he')
  have hc' : (B.num + ↑d) * ↑C.den = C.num * (↑d * ↑p) := by
    rw [hd] at hc
    push_cast at hc
    have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    apply mul_left_cancel₀ hpz
    linear_combination hc
  have hnzd : (B.num : ZMod p) ≠ 0 := by
    intro h
    have hpn := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
    have hdvd : p ∣ B.num.natAbs := by
      obtain ⟨c, hc⟩ := hpn
      exact ⟨c.natAbs, by simp [hc, Int.natAbs_mul]⟩
    have hg := Nat.dvd_gcd hdvd (show p ∣ B.den from ⟨d, hd⟩)
    rw [B.reduced] at hg
    exact hp.not_dvd_one hg
  have hcon := congrArg (fun a : ℤ => (a : ZMod p)) hc'
  push_cast at hcon
  simp only [ZMod.natCast_self, mul_zero] at hcon
  have hnd := (mul_eq_zero.mp hcon).resolve_right he'
  have hmod : ((B.num * ↑t + ↑d : ℤ) : ZMod p) =
      (B.num : ZMod p) * ((t : ZMod p) - 1) := by
    push_cast
    linear_combination hnd
  have hnat : ((t : ZMod p) - 1 = 0) ↔ p ∣ t - 1 := by
    rw [← ZMod.natCast_eq_zero_iff (t - 1) p, Nat.cast_sub (Nat.pos_of_ne_zero ht0), Nat.cast_one]
  have hr : (B.num : ℚ) / m + (B.den : ℚ) / (m : ℚ) ^ 2 =
      Rat.divInt (B.num * ↑t + ↑d) (↑(p * t ^ 2) : ℤ) := by
    rw [Rat.divInt_eq_div, ← hmt, hd]
    push_cast
    have htq : (t : ℚ) ≠ 0 := by exact_mod_cast ht0
    field_simp
    <;> ring
  change p ∣ ((B.num : ℚ) / m + (B.den : ℚ) / (m : ℚ) ^ 2).den ↔ ¬ p ∣ t - 1
  rw [hr, den_test hp (fun h => ht (hp.dvd_of_dvd_pow h)), hmod,
    mul_ne_zero_iff, and_iff_right hnzd]
  exact not_congr hnat
