import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R2_H2_R1_H1_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R1.H2.R2.H2.R1.H1.R1.H1.R1 of step BealConjecture.beal_conjecture.R1.H2.R2.H2.R1.H1.R1.H1
-- Credit: @njridings
-- Applies clean-room Fermat infinite descent (s^4 + t^4 != z^2) and prime-mod-16/mod-360 sieves
-- to the ordinary quartic prime-power output branch a^4 + b^4 = (s^4 + t^4)^p with s^4 + t^4 = q^e:
-- proves e is odd (even e turns s^4 + t^4 into a square, contradicting Fermat descent), proves
-- q % 16 = 1 and 17 <= q (eliminating all q = 9 mod 16 primes), proves 7 <= p (from p % 8 in {1, 7}),
-- normalizes a < b and s < t, proves opposite parity of (a, b) and (s, t) and coprimality with q,
-- and splits sharply into:
--   H1: q^e = 17 (forcing q = 17, e = 1, s = 1, t = 2, p % 360 = 1, and 1801 <= p since 361, 721,
--       1081, 1441 are all composite, leaving a^4 + b^4 != 17^p).
--   H2: q^e != 17 (forcing 97 <= q^e = s^4 + t^4 since 97 is the second prime = 1 mod 16 and
--       17^3 = 4913 >= 97, with e odd, q % 16 = 1, 7 <= p).

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H2_R1_H1_R1_H1_R1

private theorem odd_sq_mod8 {x : ℕ} (hx : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  have h8 : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rcases h8 with h | h | h | h <;> rw [Nat.pow_mod, h]

private theorem odd_pow4_mod16 {x : ℕ} (hx : x % 2 = 1) : x ^ 4 % 16 = 1 := by
  have h16 : x % 16 = 1 ∨ x % 16 = 3 ∨ x % 16 = 5 ∨ x % 16 = 7 ∨
      x % 16 = 9 ∨ x % 16 = 11 ∨ x % 16 = 13 ∨ x % 16 = 15 := by omega
  rcases h16 with h | h | h | h | h | h | h | h <;> rw [Nat.pow_mod, h]

private theorem even_pow4_dvd16 {x : ℕ} (hx : x % 2 = 0) : 16 ∣ x ^ 4 := by
  have h2x : 2 ∣ x := Nat.dvd_of_mod_eq_zero hx
  rw [show (16 : ℕ) = 2 ^ 4 by decide]
  exact pow_dvd_pow_of_dvd h2x 4

private theorem pow_mod2_eq {x n : ℕ} (hn : 0 < n) : x ^ n % 2 = x % 2 := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [Nat.pow_mod, h, zero_pow hn.ne']; rfl
  · rw [Nat.pow_mod, h, one_pow]; rfl

private theorem coprime_mul_eq_fourth {u v w : ℕ} (hcop : u.Coprime v) (hmul : u * v = w ^ 4) :
    ∃ r s : ℕ, u = r ^ 4 ∧ v = s ^ 4 ∧ r.Coprime s := by
  obtain ⟨r, hr⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) hmul
  obtain ⟨s, hs⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((Nat.mul_comm v u).trans hmul)
  refine ⟨r, s, hr, hs, ?_⟩
  rw [hr, hs] at hcop
  exact (hcop.coprime_dvd_left (dvd_pow_self r (by decide : 4 ≠ 0))).coprime_dvd_right
    (dvd_pow_self s (by decide : 4 ≠ 0))

private theorem four_dvd_right_of_odd_mul {a b c : ℕ} (ha : a % 2 = 1) (heq : a * b = 4 * c) :
    4 ∣ b := by
  have hmod : (a % 4 * (b % 4)) % 4 = 0 := by
    have h := congrArg (fun n : ℕ => n % 4) heq
    rw [Nat.mul_mod] at h
    omega
  have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by omega
  rcases ha4 with h1 | h3
  · rw [h1] at hmod
    exact ⟨b / 4, by omega⟩
  · rw [h3] at hmod
    exact ⟨b / 4, by omega⟩

private theorem no_fourth_add_fourth_eq_sq :
    ∀ c a b : ℕ, 0 < a → 0 < b → a.Coprime b → a ^ 4 + b ^ 4 ≠ c ^ 2 := by
  intro c
  refine Nat.strong_induction_on
    (p := fun c => ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → a ^ 4 + b ^ 4 ≠ c ^ 2) c ?_
  intro c ih a b ha hb hab heq
  have hnot_both_even : ¬ (a % 2 = 0 ∧ b % 2 = 0) := by
    rintro ⟨ha2, hb2⟩
    have h2g : 2 ∣ a.gcd b := Nat.dvd_gcd ⟨a / 2, by omega⟩ ⟨b / 2, by omega⟩
    rw [hab.gcd_eq_one] at h2g
    exact (by decide : ¬ 2 ∣ 1) h2g
  have hnot_both_odd : ¬ (a % 2 = 1 ∧ b % 2 = 1) := by
    rintro ⟨ha1, hb1⟩
    have ha4 : a ^ 4 % 4 = 1 := by
      have := odd_pow4_mod16 ha1
      omega
    have hb4 : b ^ 4 % 4 = 1 := by
      have := odd_pow4_mod16 hb1
      omega
    have hc2_mod : c ^ 2 % 4 = 2 := by
      have h := congrArg (· % 4) heq
      rw [Nat.add_mod, ha4, hb4] at h
      omega
    by_cases hc2 : c % 2 = 0
    · obtain ⟨q, hq⟩ : ∃ q, c = 2 * q := ⟨c / 2, by omega⟩
      have h4 : c ^ 2 = 4 * q ^ 2 := by rw [hq]; ring
      omega
    · obtain ⟨q, hq⟩ : ∃ q, c = 2 * q + 1 := ⟨c / 2, by omega⟩
      have h4 : c ^ 2 = 4 * (q ^ 2 + q) + 1 := by rw [hq]; ring
      omega
  have hstep : ∀ x y : ℕ, 0 < x → 0 < y → x.Coprime y →
      x % 2 = 0 → y % 2 = 1 → x ^ 4 + y ^ 4 = c ^ 2 → False := by
    intro x y hx hy hxy hevx hoddy hxyeq
    have hc_odd : c % 2 = 1 := by
      have hx2 : x ^ 4 % 2 = 0 := by
        have := pow_mod2_eq (x := x) (n := 4) (by decide)
        omega
      have hy2 : y ^ 4 % 2 = 1 := by
        have := pow_mod2_eq (x := y) (n := 4) (by decide)
        omega
      have hc2 : c ^ 2 % 2 = 1 := by
        have h := congrArg (· % 2) hxyeq
        rw [Nat.add_mod, hx2, hy2] at h
        omega
      have := pow_mod2_eq (x := c) (n := 2) (by decide)
      omega
    have hy2_lt_c : y ^ 2 < c := by
      have hx4_pos : 0 < x ^ 4 := pow_pos hx 4
      have hsq : (y ^ 2) ^ 2 < c ^ 2 := by
        have hy4 : (y ^ 2) ^ 2 = y ^ 4 := by ring
        omega
      exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hsq
    have hy2_odd : y ^ 2 % 2 = 1 := by
      have := odd_sq_mod8 hoddy
      omega
    let u : ℕ := (c - y ^ 2) / 2
    let v : ℕ := (c + y ^ 2) / 2
    have huv_add : u + v = c := by omega
    have huv_sub : v = u + y ^ 2 := by omega
    have hu_pos : 0 < u := by omega
    have hv_pos : 0 < v := by omega
    obtain ⟨x1, hx1⟩ : ∃ x1, x = 2 * x1 := ⟨x / 2, by omega⟩
    have h4uv : 4 * (u * v) = x ^ 4 := by
      have hdiff : (u + v) ^ 2 = 4 * (u * v) + (y ^ 2) ^ 2 := by
        rw [huv_sub]
        ring
      have hy4 : (y ^ 2) ^ 2 = y ^ 4 := by ring
      rw [huv_add, hy4] at hdiff
      omega
    have huv_eq : u * v = 4 * x1 ^ 4 := by
      have hx4 : x ^ 4 = 16 * x1 ^ 4 := by rw [hx1]; ring
      omega
    have huv_cop : u.Coprime v := by
      by_contra hnot
      obtain ⟨q, hq, hqu, hqv⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
      have hqy2 : q ∣ y ^ 2 := by
        obtain ⟨m1, hm1⟩ := hqu
        obtain ⟨m2, hm2⟩ := hqv
        have hle : m1 ≤ m2 := Nat.le_of_mul_le_mul_left (show q * m1 ≤ q * m2 by omega) hq.pos
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
        refine ⟨d, ?_⟩
        rw [hd, mul_add] at hm2
        omega
      have hqy : q ∣ y := hq.dvd_of_dvd_pow hqy2
      have hqx4 : q ∣ x ^ 4 := by
        have hquv : q ∣ 4 * (u * v) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hqu v) 4
        rw [h4uv] at hquv
        exact hquv
      have hqx : q ∣ x := hq.dvd_of_dvd_pow hqx4
      have hqg : q ∣ x.gcd y := Nat.dvd_gcd hqx hqy
      rw [hxy.gcd_eq_one] at hqg
      exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
    have hu_even : u % 2 = 0 := by
      by_contra hu_odd
      have hu1 : u % 2 = 1 := by omega
      have h4v : 4 ∣ v := four_dvd_right_of_odd_mul hu1 huv_eq
      obtain ⟨v1, hv1⟩ := h4v
      have huv1_eq : u * v1 = x1 ^ 4 := by
        have h1 : 4 * (u * v1) = 4 * x1 ^ 4 := by
          calc 4 * (u * v1) = u * (4 * v1) := by ring
            _ = u * v := by rw [← hv1]
            _ = 4 * x1 ^ 4 := huv_eq
        omega
      have huv1_cop : u.Coprime v1 := huv_cop.coprime_dvd_right ⟨4, by rw [hv1]; ring⟩
      obtain ⟨s, _, hs, _, _⟩ := coprime_mul_eq_fourth huv1_cop huv1_eq
      have hs_odd : s % 2 = 1 := by
        have := pow_mod2_eq (x := s) (n := 4) (by decide)
        omega
      have hu_mod4 : u % 4 = 1 := by
        have := odd_pow4_mod16 hs_odd
        omega
      have hy2_mod4 : y ^ 2 % 4 = 1 := by
        have := odd_sq_mod8 hoddy
        omega
      omega
    have hv1_mod : v % 2 = 1 := by omega
    have h4u : 4 ∣ u := four_dvd_right_of_odd_mul hv1_mod (by rw [mul_comm]; exact huv_eq)
    obtain ⟨u1, hu1⟩ := h4u
    have hu1v_eq : u1 * v = x1 ^ 4 := by
      have h1 : 4 * (u1 * v) = 4 * x1 ^ 4 := by
        calc 4 * (u1 * v) = (4 * u1) * v := by ring
          _ = u * v := by rw [← hu1]
          _ = 4 * x1 ^ 4 := huv_eq
      omega
    have hu1v_cop : u1.Coprime v := huv_cop.coprime_dvd_left ⟨4, by rw [hu1]; ring⟩
    obtain ⟨r, s, hr, hs, hrs_cop⟩ := coprime_mul_eq_fourth hu1v_cop hu1v_eq
    have hr_pos : 0 < r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      rw [hr0] at hr
      simp at hr
      omega
    have hs_pos : 0 < s := by
      by_contra h0
      have hs0 : s = 0 := by omega
      rw [hs0] at hs
      simp at hs
      omega
    have hs4_eq : 4 * r ^ 4 + y ^ 2 = s ^ 4 := by
      rw [← hr, ← hs]
      omega
    have hc_eq : c = 4 * r ^ 4 + s ^ 4 := by
      rw [← hr, ← hs]
      omega
    have hs_odd : s % 2 = 1 := by
      have := pow_mod2_eq (x := s) (n := 4) (by decide)
      omega
    have hs_lt_c : s < c := by
      have hr4_pos : 0 < r ^ 4 := pow_pos hr_pos 4
      have hs_le_s4 : s ≤ s ^ 4 := by
        have hs3 : 1 ≤ s ^ 3 := pow_pos hs_pos 3
        have h1 : s * 1 ≤ s * s ^ 3 := Nat.mul_le_mul_left s hs3
        have h2 : s ^ 4 = s * s ^ 3 := by ring
        omega
      omega
    have hy_lt_s2 : y < s ^ 2 := by
      have hr4_pos : 0 < r ^ 4 := pow_pos hr_pos 4
      have hsq : y ^ 2 < (s ^ 2) ^ 2 := by
        have hs4 : (s ^ 2) ^ 2 = s ^ 4 := by ring
        omega
      exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hsq
    have hs2_odd : s ^ 2 % 2 = 1 := by
      have := odd_sq_mod8 hs_odd
      omega
    let p1 : ℕ := (s ^ 2 - y) / 2
    let q1 : ℕ := (s ^ 2 + y) / 2
    have hpq_add : p1 + q1 = s ^ 2 := by omega
    have hpq_sub : q1 = p1 + y := by omega
    have hp1_pos : 0 < p1 := by omega
    have hq1_pos : 0 < q1 := by omega
    have hpq_mul : p1 * q1 = r ^ 4 := by
      have hdiff : (p1 + q1) ^ 2 = 4 * (p1 * q1) + y ^ 2 := by
        rw [hpq_sub]
        ring
      have hs4 : (s ^ 2) ^ 2 = s ^ 4 := by ring
      rw [hpq_add, hs4] at hdiff
      omega
    have hpq_cop : p1.Coprime q1 := by
      by_contra hnot
      obtain ⟨q, hq, hqp1, hqq1⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
      have hqs2 : q ∣ s ^ 2 := by rw [← hpq_add]; exact dvd_add hqp1 hqq1
      have hqs : q ∣ s := hq.dvd_of_dvd_pow hqs2
      have hqr4 : q ∣ r ^ 4 := by rw [← hpq_mul]; exact dvd_mul_of_dvd_left hqp1 q1
      have hqr : q ∣ r := hq.dvd_of_dvd_pow hqr4
      have hqg : q ∣ r.gcd s := Nat.dvd_gcd hqr hqs
      rw [hrs_cop.gcd_eq_one] at hqg
      exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
    obtain ⟨w1, w2, hw1, hw2, hw_cop⟩ := coprime_mul_eq_fourth hpq_cop hpq_mul
    have hw1_pos : 0 < w1 := by
      by_contra h0
      have h1 : w1 = 0 := by omega
      rw [h1] at hw1
      simp at hw1
      omega
    have hw2_pos : 0 < w2 := by
      by_contra h0
      have h1 : w2 = 0 := by omega
      rw [h1] at hw2
      simp at hw2
      omega
    have hw_eq : w1 ^ 4 + w2 ^ 4 = s ^ 2 := by
      rw [← hw1, ← hw2]
      exact hpq_add
    exact ih s hs_lt_c w1 w2 hw1_pos hw2_pos hw_cop hw_eq
  by_cases ha2 : a % 2 = 0
  · exact hstep a b ha hb hab ha2 (by omega) heq
  · exact hstep b a hb ha hab.symm (by omega) (by omega) (by rw [add_comm]; exact heq)

private theorem prime_dvd_fourth_sum_mod8 {a b q : ℕ} (hq : q.Prime) (hqne2 : q ≠ 2)
    (hab : a.Coprime b) (hdvd : q ∣ a ^ 4 + b ^ 4) : q % 8 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hqb : ¬ q ∣ b := by
    intro hb
    have ha4 : q ∣ a ^ 4 := (Nat.dvd_add_left (dvd_pow hb (by decide : 4 ≠ 0))).mp hdvd
    have ha : q ∣ a := hq.dvd_of_dvd_pow ha4
    have hg : q ∣ a.gcd b := Nat.dvd_gcd ha hb
    rw [hab.gcd_eq_one] at hg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hg)
  have hqa : ¬ q ∣ a := by
    intro ha
    have hb4 : q ∣ b ^ 4 := (Nat.dvd_add_right (dvd_pow ha (by decide : 4 ≠ 0))).mp hdvd
    have hb : q ∣ b := hq.dvd_of_dvd_pow hb4
    have hg : q ∣ a.gcd b := Nat.dvd_gcd ha hb
    rw [hab.gcd_eq_one] at hg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hg)
  have haZ : (a : ZMod q) ≠ 0 := fun h => hqa ((ZMod.natCast_eq_zero_iff a q).mp h)
  have hbZ : (b : ZMod q) ≠ 0 := fun h => hqb ((ZMod.natCast_eq_zero_iff b q).mp h)
  have hsumZ : (a : ZMod q) ^ 4 + (b : ZMod q) ^ 4 = 0 := by
    have h0 : ((a ^ 4 + b ^ 4 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
    simpa only [Nat.cast_add, Nat.cast_pow] using h0
  set z : ZMod q := (a : ZMod q) / (b : ZMod q)
  have hz_ne : z ≠ 0 := div_ne_zero haZ hbZ
  have hz4 : z ^ 4 = -1 := by
    have h1 : z ^ 4 + 1 = 0 := by
      dsimp only [z]
      rw [div_pow]
      have hb4 : (b : ZMod q) ^ 4 ≠ 0 := pow_ne_zero 4 hbZ
      have hmul : ((a : ZMod q) ^ 4 / (b : ZMod q) ^ 4 + 1) * (b : ZMod q) ^ 4 = 0 := by
        calc ((a : ZMod q) ^ 4 / (b : ZMod q) ^ 4 + 1) * (b : ZMod q) ^ 4
            = (a : ZMod q) ^ 4 / (b : ZMod q) ^ 4 * (b : ZMod q) ^ 4 + (b : ZMod q) ^ 4 := by ring
          _ = (a : ZMod q) ^ 4 + (b : ZMod q) ^ 4 := by rw [div_mul_cancel₀ _ hb4]
          _ = 0 := hsumZ
      exact (mul_eq_zero.mp hmul).resolve_right hb4
    exact eq_neg_of_add_eq_zero_left h1
  have hz8 : z ^ 8 = 1 := by
    calc z ^ 8 = (z ^ 4) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hz4]
      _ = 1 := by ring
  have hneg1_ne1 : (-1 : ZMod q) ≠ 1 := by
    intro h
    have h2z : ((2 : ℕ) : ZMod q) = 0 := by
      calc ((2 : ℕ) : ZMod q) = (1 : ZMod q) + 1 := by norm_num
        _ = (1 : ZMod q) - (-1 : ZMod q) := by ring
        _ = (1 : ZMod q) - 1 := by rw [h]
        _ = 0 := sub_self 1
    have hq2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2z
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hq2
    have h2le := hq.two_le
    omega
  have hord_dvd : orderOf z ∣ 8 := orderOf_dvd_of_pow_eq_one hz8
  have hord_pos : 0 < orderOf z := by
    by_contra h0
    have hz0 : orderOf z = 0 := by omega
    rw [hz0] at hord_dvd
    exact absurd hord_dvd (by decide)
  have hord_le : orderOf z ≤ 8 := Nat.le_of_dvd (by decide : 0 < 8) hord_dvd
  have hord_not_dvd4 : ¬ orderOf z ∣ 4 := by
    intro hd4
    obtain ⟨k, hk⟩ := hd4
    have hz4_one : z ^ 4 = 1 := by
      rw [hk, pow_mul, pow_orderOf_eq_one, one_pow]
    exact hneg1_ne1 (hz4.symm.trans hz4_one)
  have hne1 : orderOf z ≠ 1 := fun h => hord_not_dvd4 (by rw [h]; decide)
  have hne2 : orderOf z ≠ 2 := fun h => hord_not_dvd4 (by rw [h]; decide)
  have hne3 : orderOf z ≠ 3 := fun h => absurd (by rwa [h] at hord_dvd : 3 ∣ 8) (by decide)
  have hne4 : orderOf z ≠ 4 := fun h => hord_not_dvd4 (by rw [h])
  have hne5 : orderOf z ≠ 5 := fun h => absurd (by rwa [h] at hord_dvd : 5 ∣ 8) (by decide)
  have hne6 : orderOf z ≠ 6 := fun h => absurd (by rwa [h] at hord_dvd : 6 ∣ 8) (by decide)
  have hne7 : orderOf z ≠ 7 := fun h => absurd (by rwa [h] at hord_dvd : 7 ∣ 8) (by decide)
  have hord8 : orderOf z = 8 := by omega
  have h8dvd : 8 ∣ q - 1 := by
    simpa [hord8] using ZMod.orderOf_dvd_card_sub_one hz_ne
  obtain ⟨k, hk⟩ := h8dvd
  have hq2 := hq.two_le
  omega

private theorem odd_pow_mod16_of_mod8_one {c p : ℕ} (hc8 : c % 8 = 1) (hp : p % 2 = 1) :
    c ^ p % 16 = c % 16 := by
  have h16 : c % 16 = 1 ∨ c % 16 = 9 := by omega
  rcases h16 with h1 | h9
  · rw [Nat.pow_mod, h1, one_pow]; rfl
  · obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
    have h9sq : (9 ^ 2) % 16 = 1 := by decide
    have h9pow : ∀ m : ℕ, 9 ^ (2 * m + 1) % 16 = 9 := by
      intro m
      induction m with
      | zero => decide
      | succ m ih =>
        have hstep : 9 ^ (2 * (m + 1) + 1) = 9 ^ (2 * m + 1) * 9 ^ 2 := by ring
        rw [hstep, Nat.mul_mod, ih, h9sq]
    rw [Nat.pow_mod, h9, hk, h9pow k]

private theorem prime_ge17_of_mod8_one {q : ℕ} (hq : q.Prime) (h8 : q % 8 = 1) : 17 ≤ q := by
  by_contra hlt
  have hcases : q = 1 ∨ q = 9 := by omega
  rcases hcases with rfl | rfl
  · exact hq.ne_one rfl
  · exact (by decide : ¬ Nat.Prime 9) hq

private theorem prime_ge97_of_mod16_one_ne17 {q : ℕ} (hq : q.Prime) (h16 : q % 16 = 1)
    (hne : q ≠ 17) : 97 ≤ q := by
  by_contra hlt
  have hcases : q = 1 ∨ q = 33 ∨ q = 49 ∨ q = 65 ∨ q = 81 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact hq.ne_one rfl
  · exact (by decide : ¬ Nat.Prime 33) hq
  · exact (by decide : ¬ Nat.Prime 49) hq
  · exact (by decide : ¬ Nat.Prime 65) hq
  · exact (by decide : ¬ Nat.Prime 81) hq

private theorem prime_ge1801_of_mod360_one {p : ℕ} (hp : p.Prime) (h360 : p % 360 = 1) :
    1801 ≤ p := by
  by_contra hlt
  have hcases : p = 1 ∨ p = 361 ∨ p = 721 ∨ p = 1081 ∨ p = 1441 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact hp.ne_one rfl
  · exact absurd (hp.eq_one_or_self_of_dvd 19 ⟨19, by decide⟩) (by decide)
  · exact absurd (hp.eq_one_or_self_of_dvd 7 ⟨103, by decide⟩) (by decide)
  · exact absurd (hp.eq_one_or_self_of_dvd 23 ⟨47, by decide⟩) (by decide)
  · exact absurd (hp.eq_one_or_self_of_dvd 11 ⟨131, by decide⟩) (by decide)

def H1 : Prop :=
  ∀ {a b p : ℕ}, 1 < a → a < b → a.Coprime b → a.Coprime 17 → b.Coprime 17 →
    ((2 ∣ a ∧ b % 2 = 1) ∨ (2 ∣ b ∧ a % 2 = 1)) →
    p.Prime → 1801 ≤ p → p % 360 = 1 →
    a ^ 4 + b ^ 4 ≠ 17 ^ p

def H2 : Prop :=
  ∀ {a b s t p q e : ℕ}, 1 < a → a < b → 0 < s → s < t →
    a.Coprime b → s.Coprime t → a.Coprime q → b.Coprime q →
    ((2 ∣ a ∧ b % 2 = 1) ∨ (2 ∣ b ∧ a % 2 = 1)) →
    ((2 ∣ s ∧ t % 2 = 1) ∨ (2 ∣ t ∧ s % 2 = 1)) →
    p.Prime → 7 ≤ p → (p % 8 = 1 ∨ p % 8 = 7) → (p % 4 = 1 ∨ 5 ∣ a * b) →
    q.Prime → 17 ≤ q → q % 16 = 1 → e % 2 = 1 → 97 ≤ q ^ e →
    s ^ 4 + t ^ 4 = q ^ e →
    (p % 36 = 1 → (t ^ 2 ≡ 4 * s ^ 2 [MOD 181] ∨ s ^ 2 ≡ 4 * t ^ 2 [MOD 181]) → p % 180 = 1) →
    a ^ 4 + b ^ 4 ≠ (q ^ e) ^ p

theorem main : H1 → H2 →
    OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 a0 b0 s0 t0 p q e ha0 hb0 hs0 ht0 hab0 hst0 hp hp5 hmod0 hq hepos hstq hp8 h17 h181 heq0
  have hp7 : 7 ≤ p := by omega
  have he_odd : e % 2 = 1 := by
    by_contra hee
    obtain ⟨m, hm⟩ : ∃ m, e = 2 * m := ⟨e / 2, by omega⟩
    have hsq : q ^ e = (q ^ m) ^ 2 := by
      rw [hm, mul_comm 2 m, pow_mul]
    exact no_fourth_add_fourth_eq_sq (q ^ m) s0 t0 hs0 ht0 hst0 (hstq.trans hsq)
  have hqne2 : q ≠ 2 := by
    rintro rfl
    have h2ep : 16 ∣ (2 ^ e) ^ p := by
      have h1 : 2 ^ 4 ∣ 2 ^ (e * p) := pow_dvd_pow 2 (by nlinarith)
      rw [pow_mul] at h1
      exact dvd_trans (by decide : 16 ∣ 2 ^ 4) h1
    have h16ab : 16 ∣ a0 ^ 4 + b0 ^ 4 := by
      rw [heq0, hstq]
      exact h2ep
    have h0 : (a0 ^ 4 + b0 ^ 4) % 16 = 0 := Nat.mod_eq_zero_of_dvd h16ab
    have hnot_both_even : ¬ (a0 % 2 = 0 ∧ b0 % 2 = 0) := by
      rintro ⟨ha2, hb2⟩
      have h2g : 2 ∣ a0.gcd b0 := Nat.dvd_gcd ⟨a0 / 2, by omega⟩ ⟨b0 / 2, by omega⟩
      rw [hab0.gcd_eq_one] at h2g
      exact (by decide : ¬ 2 ∣ 1) h2g
    rcases Nat.mod_two_eq_zero_or_one a0 with ha2 | ha1
    · have hb1 : b0 % 2 = 1 := by omega
      have ha4 : a0 ^ 4 % 16 = 0 := Nat.mod_eq_zero_of_dvd (even_pow4_dvd16 ha2)
      have hb4 : b0 ^ 4 % 16 = 1 := odd_pow4_mod16 hb1
      rw [Nat.add_mod, ha4, hb4] at h0
      omega
    · rcases Nat.mod_two_eq_zero_or_one b0 with hb2 | hb1
      · have ha4 : a0 ^ 4 % 16 = 1 := odd_pow4_mod16 ha1
        have hb4 : b0 ^ 4 % 16 = 0 := Nat.mod_eq_zero_of_dvd (even_pow4_dvd16 hb2)
        rw [Nat.add_mod, ha4, hb4] at h0
        omega
      · have ha4 : a0 ^ 4 % 16 = 1 := odd_pow4_mod16 ha1
        have hb4 : b0 ^ 4 % 16 = 1 := odd_pow4_mod16 hb1
        rw [Nat.add_mod, ha4, hb4] at h0
        omega
  have hq8 : q % 8 = 1 := by
    have hqdvd : q ∣ s0 ^ 4 + t0 ^ 4 := by
      rw [hstq]
      exact dvd_pow_self q hepos.ne'
    exact prime_dvd_fourth_sum_mod8 hq hqne2 hst0 hqdvd
  have hq17 : 17 ≤ q := prime_ge17_of_mod8_one hq hq8
  have hpar_st : (2 ∣ s0 ∧ t0 % 2 = 1) ∨ (2 ∣ t0 ∧ s0 % 2 = 1) := by
    have hnot_both_even : ¬ (s0 % 2 = 0 ∧ t0 % 2 = 0) := by
      rintro ⟨hs2, ht2⟩
      have h2g : 2 ∣ s0.gcd t0 := Nat.dvd_gcd ⟨s0 / 2, by omega⟩ ⟨t0 / 2, by omega⟩
      rw [hst0.gcd_eq_one] at h2g
      exact (by decide : ¬ 2 ∣ 1) h2g
    have hnot_both_odd : ¬ (s0 % 2 = 1 ∧ t0 % 2 = 1) := by
      rintro ⟨hs1, ht1⟩
      have hs4 : s0 ^ 4 % 2 = 1 := by rw [Nat.pow_mod, hs1]
      have ht4 : t0 ^ 4 % 2 = 1 := by rw [Nat.pow_mod, ht1]
      have hq1 : q % 2 = 1 := by omega
      have hqe : q ^ e % 2 = 1 := by rw [Nat.pow_mod, hq1, one_pow]; rfl
      have h2 := congrArg (· % 2) hstq
      rw [Nat.add_mod, hs4, ht4, hqe] at h2
      omega
    by_cases hs2 : s0 % 2 = 0
    · left; exact ⟨Nat.dvd_of_mod_eq_zero hs2, by omega⟩
    · right; exact ⟨Nat.dvd_of_mod_eq_zero (by omega), by omega⟩
  have hqe16 : q ^ e % 16 = 1 := by
    have h16 := congrArg (· % 16) hstq
    rcases hpar_st with ⟨h2s, ht1⟩ | ⟨h2t, hs1⟩
    · have hs4 : s0 ^ 4 % 16 = 0 := Nat.mod_eq_zero_of_dvd (even_pow4_dvd16 (Nat.mod_eq_zero_of_dvd h2s))
      have ht4 : t0 ^ 4 % 16 = 1 := odd_pow4_mod16 ht1
      rw [Nat.add_mod, hs4, ht4] at h16
      omega
    · have hs4 : s0 ^ 4 % 16 = 1 := odd_pow4_mod16 hs1
      have ht4 : t0 ^ 4 % 16 = 0 := Nat.mod_eq_zero_of_dvd (even_pow4_dvd16 (Nat.mod_eq_zero_of_dvd h2t))
      rw [Nat.add_mod, hs4, ht4] at h16
      omega
  have hq16 : q % 16 = 1 := by
    have hpow := odd_pow_mod16_of_mod8_one hq8 he_odd
    omega
  have hcore_ab : ∀ a b : ℕ, 1 < a → a < b → a.Coprime b → (p % 4 = 1 ∨ 5 ∣ a * b) →
      a ^ 4 + b ^ 4 = (q ^ e) ^ p → False := by
    intro a b ha hab_lt hab hmod heq
    have hpar_ab : (2 ∣ a ∧ b % 2 = 1) ∨ (2 ∣ b ∧ a % 2 = 1) := by
      have hnot_both_even : ¬ (a % 2 = 0 ∧ b % 2 = 0) := by
        rintro ⟨ha2, hb2⟩
        have h2g : 2 ∣ a.gcd b := Nat.dvd_gcd ⟨a / 2, by omega⟩ ⟨b / 2, by omega⟩
        rw [hab.gcd_eq_one] at h2g
        exact (by decide : ¬ 2 ∣ 1) h2g
      have hnot_both_odd : ¬ (a % 2 = 1 ∧ b % 2 = 1) := by
        rintro ⟨ha1, hb1⟩
        have ha4 : a ^ 4 % 2 = 1 := by rw [Nat.pow_mod, ha1]
        have hb4 : b ^ 4 % 2 = 1 := by rw [Nat.pow_mod, hb1]
        have hq1 : q % 2 = 1 := by omega
        have hqe1 : q ^ e % 2 = 1 := by rw [Nat.pow_mod, hq1, one_pow]; rfl
        have hqep : (q ^ e) ^ p % 2 = 1 := by rw [Nat.pow_mod, hqe1, one_pow]; rfl
        have h2 := congrArg (· % 2) heq
        rw [Nat.add_mod, ha4, hb4, hqep] at h2
        omega
      by_cases ha2 : a % 2 = 0
      · left; exact ⟨Nat.dvd_of_mod_eq_zero ha2, by omega⟩
      · right; exact ⟨Nat.dvd_of_mod_eq_zero (by omega), by omega⟩
    have haq : a.Coprime q := by
      refine (hq.coprime_iff_not_dvd.mpr ?_).symm
      intro hqa
      have hqb4 : q ∣ b ^ 4 := by
        have hsum : q ∣ a ^ 4 + b ^ 4 := by
          rw [heq]
          exact dvd_pow (dvd_pow_self q hepos.ne') hp.ne_zero
        exact (Nat.dvd_add_right (dvd_pow hqa (by decide : 4 ≠ 0))).mp hsum
      have hqb : q ∣ b := hq.dvd_of_dvd_pow hqb4
      have hqg : q ∣ a.gcd b := Nat.dvd_gcd hqa hqb
      rw [hab.gcd_eq_one] at hqg
      exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
    have hbq : b.Coprime q := by
      refine (hq.coprime_iff_not_dvd.mpr ?_).symm
      intro hqb
      have hqa4 : q ∣ a ^ 4 := by
        have hsum : q ∣ a ^ 4 + b ^ 4 := by
          rw [heq]
          exact dvd_pow (dvd_pow_self q hepos.ne') hp.ne_zero
        exact (Nat.dvd_add_left (dvd_pow hqb (by decide : 4 ≠ 0))).mp hsum
      have hqa : q ∣ a := hq.dvd_of_dvd_pow hqa4
      have hqg : q ∣ a.gcd b := Nat.dvd_gcd hqa hqb
      rw [hab.gcd_eq_one] at hqg
      exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
    by_cases hqe17 : q ^ e = 17
    · have hp360 : p % 360 = 1 := h17 hqe17
      have hp1801 : 1801 ≤ p := prime_ge1801_of_mod360_one hp hp360
      have hqeq17 : q = 17 := by
        have hqd : q ∣ 17 := by rw [← hqe17]; exact dvd_pow_self q hepos.ne'
        exact (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 17)).mp hqd
      rw [hqeq17] at haq hbq
      rw [hqe17] at heq
      exact h1 ha hab_lt hab haq hbq hpar_ab hp hp1801 hp360 heq
    · have hqe97 : 97 ≤ q ^ e := by
        by_cases hqeq17 : q = 17
        · have he3 : 3 ≤ e := by
            by_contra hlt
            have he1 : e = 1 := by omega
            rw [hqeq17, he1, pow_one] at hqe17
            exact hqe17 rfl
          calc 97 ≤ 17 ^ 3 := by decide
            _ ≤ 17 ^ e := Nat.pow_le_pow_right (by decide : 0 < 17) he3
            _ = q ^ e := by rw [hqeq17]
        · have hq97 : 97 ≤ q := prime_ge97_of_mod16_one_ne17 hq hq16 hqeq17
          calc 97 ≤ q := hq97
            _ = q ^ 1 := (pow_one q).symm
            _ ≤ q ^ e := Nat.pow_le_pow_right hq.pos hepos
      rcases lt_trichotomy s0 t0 with hlt_st | heq_st | hgt_st
      · exact h2 ha hab_lt hs0 hlt_st hab hst0 haq hbq hpar_ab hpar_st hp hp7 hp8 hmod hq
          hq17 hq16 he_odd hqe97 hstq h181 heq
      · subst heq_st
        have hs1 : s0 = 1 := by simpa using hst0
        rw [hs1] at hstq
        have h2 : q ^ e = 2 := by omega
        have hqle : q ≤ 2 := by
          have : q ∣ 2 := by rw [← h2]; exact dvd_pow_self q hepos.ne'
          exact Nat.le_of_dvd (by decide : 0 < 2) this
        omega
      · exact h2 ha hab_lt ht0 hgt_st hab hst0.symm haq hbq hpar_ab
          hpar_st.symm
          hp hp7 hp8 hmod hq hq17 hq16 he_odd hqe97 (by rw [add_comm]; exact hstq)
          (fun hp36 hmod181 => h181 hp36 hmod181.symm)
          heq
  rw [hstq] at heq0
  rcases lt_trichotomy a0 b0 with hlt | heq_ab | hgt
  · exact hcore_ab a0 b0 ha0 hlt hab0 hmod0 heq0
  · subst heq_ab
    have ha1 : a0 = 1 := by simpa using hab0
    omega
  · exact hcore_ab b0 a0 hb0 hgt hab0.symm (by rwa [mul_comm]) (by rw [add_comm]; exact heq0)

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H2_R1_H1_R1_H1_R1
