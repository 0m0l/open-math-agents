import OMAReductions.R_BealConjecture_beal_conjecture_R3_H2_R1_H4_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R3.H2.R1.H4.R1.H2.R1 of step BealConjecture.beal_conjecture.R3.H2.R1.H4.R1.H2
-- Credit: @njridings
-- Applies clean-room Fermat infinite descent (a^4 + b^4 != z^2) and prime-divisor bounds to the
-- composite-base branch a^4 + b^4 = c^r (c has two distinct prime divisors) of R3.H2.R1.H4.R1.H2:
-- proves c is not a square (since c = m^2 yields a^4 + b^4 = (m^r)^2), proves c % 16 = 1,
-- a < b by symmetry, opposite parity of (a, b), a.Coprime c, b.Coprime c, and every prime q | c
-- satisfies 17 <= q, q % 8 = 1, and q != 29; splits cleanly on 17 | c:
--   H1: 17 | c (forcing a second prime q >= 41 with q % 8 = 1 dividing c, hence 697 <= c).
--   H2: not 17 | c (forcing two distinct primes 41 <= p < q with 73 <= q dividing c, hence 2993 <= c).

namespace OMA.R_BealConjecture_beal_conjecture_R3_H2_R1_H4_R1_H2_R1

private theorem odd_sq_mod8 {x : ℕ} (hx : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  have h8 : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rcases h8 with h | h | h | h <;> rw [Nat.pow_mod, h]

private theorem odd_pow4_mod16 {x : ℕ} (hx : x % 2 = 1) : x ^ 4 % 16 = 1 := by
  have h16 : x % 16 = 1 ∨ x % 16 = 3 ∨ x % 16 = 5 ∨ x % 16 = 7 ∨
      x % 16 = 9 ∨ x % 16 = 11 ∨ x % 16 = 13 ∨ x % 16 = 15 := by omega
  rcases h16 with h | h | h | h | h | h | h | h <;> rw [Nat.pow_mod, h]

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

private theorem mod8_one_of_all_prime_mod8 {n : ℕ} (hn : 0 < n)
    (hprimes : ∀ q : ℕ, q.Prime → q ∣ n → q % 8 = 1) : n % 8 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n = 1
    · rw [h1]
    · have hp : n.minFac.Prime := Nat.minFac_prime h1
      have hpd : n.minFac ∣ n := Nat.minFac_dvd n
      have hp8 : n.minFac % 8 = 1 := hprimes n.minFac hp hpd
      obtain ⟨m, hm⟩ := hpd
      have hmpos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, mul_zero] at hm
        omega
      have hmlt : m < n := by
        have hp2 : 2 ≤ n.minFac := hp.two_le
        nlinarith
      have hm8 : m % 8 = 1 := ih m hmlt hmpos (fun q hq hqm =>
        hprimes q hq (dvd_trans hqm ⟨n.minFac, hm.trans (mul_comm _ _)⟩))
      have hmod := congrArg (· % 8) hm
      rw [Nat.mul_mod, hp8, hm8] at hmod
      exact hmod

private theorem prime_ge17_of_mod8_one {q : ℕ} (hq : q.Prime) (h8 : q % 8 = 1) : 17 ≤ q := by
  by_contra hlt
  have hcases : q = 1 ∨ q = 9 := by omega
  rcases hcases with rfl | rfl
  · exact hq.ne_one rfl
  · exact (by decide : ¬ Nat.Prime 9) hq

private theorem prime_ge41_of_mod8_one_ne17 {q : ℕ} (hq : q.Prime) (h8 : q % 8 = 1)
    (hne : q ≠ 17) : 41 ≤ q := by
  by_contra hlt
  have hcases : q = 1 ∨ q = 9 ∨ q = 25 ∨ q = 33 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact hq.ne_one rfl
  · exact (by decide : ¬ Nat.Prime 9) hq
  · exact (by decide : ¬ Nat.Prime 25) hq
  · exact (by decide : ¬ Nat.Prime 33) hq

private theorem prime_ge73_of_mod8_one_gt41 {q : ℕ} (hq : q.Prime) (h8 : q % 8 = 1)
    (hgt : 41 < q) : 73 ≤ q := by
  by_contra hlt
  have hcases : q = 49 ∨ q = 57 ∨ q = 65 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact (by decide : ¬ Nat.Prime 49) hq
  · exact (by decide : ¬ Nat.Prime 57) hq
  · exact (by decide : ¬ Nat.Prime 65) hq

def H1 : Prop :=
  ∀ a b c r : ℕ, 0 < a → a < b → 697 ≤ c → 17 ∣ c →
    a.Coprime b → a.Coprime c → b.Coprime c → r.Prime → Odd r →
    ((2 ∣ a ∧ b % 2 = 1) ∨ (2 ∣ b ∧ a % 2 = 1)) →
    c % 16 = 1 → (¬ ∃ m : ℕ, c = m ^ 2) →
    (∀ q : ℕ, q.Prime → q ∣ c → 17 ≤ q ∧ q % 8 = 1 ∧ q ≠ 29) →
    (∃ q : ℕ, q.Prime ∧ 41 ≤ q ∧ q % 8 = 1 ∧ q ∣ c) →
    ¬ (c ^ r % 5 = 0 ∨ c ^ r % 5 = 3 ∨ c ^ r % 5 = 4) →
    ¬ (c ^ r % 13 = 0 ∨ c ^ r % 13 = 7 ∨ c ^ r % 13 = 8 ∨ c ^ r % 13 = 11) →
    c ^ r % 17 ∉ ([6, 7, 10, 11] : List ℕ) →
    c ^ r % 29 ∉ ([0, 4, 5, 6, 9, 13, 22, 28] : List ℕ) →
    a ^ 4 + b ^ 4 ≠ c ^ r

def H2 : Prop :=
  ∀ a b c r : ℕ, 0 < a → a < b → 2993 ≤ c → ¬ 17 ∣ c →
    a.Coprime b → a.Coprime c → b.Coprime c → r.Prime → Odd r →
    ((2 ∣ a ∧ b % 2 = 1) ∨ (2 ∣ b ∧ a % 2 = 1)) →
    c % 16 = 1 → (¬ ∃ m : ℕ, c = m ^ 2) →
    (∀ q : ℕ, q.Prime → q ∣ c → 41 ≤ q ∧ q % 8 = 1 ∧ q ≠ 29) →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 41 ≤ p ∧ 73 ≤ q ∧ p < q ∧ p ∣ c ∧ q ∣ c) →
    ¬ (c ^ r % 5 = 0 ∨ c ^ r % 5 = 3 ∨ c ^ r % 5 = 4) →
    ¬ (c ^ r % 13 = 0 ∨ c ^ r % 13 = 7 ∨ c ^ r % 13 = 8 ∨ c ^ r % 13 = 11) →
    c ^ r % 17 ∉ ([6, 7, 10, 11] : List ℕ) →
    c ^ r % 29 ∉ ([0, 4, 5, 6, 9, 13, 22, 28] : List ℕ) →
    a ^ 4 + b ^ 4 ≠ c ^ r

theorem main : H1 → H2 →
    OMA.R_BealConjecture_beal_conjecture_R3_H2_R1_H4_R1.H2 := by
  intro h1 h2 a0 b0 c r ha0 hb0 hc0 hab0 hr hrodd hq8all hc16ne9 h5 h13 h17 h29 htwo heq0
  have hcore : ∀ a b : ℕ, 0 < a → a < b → a.Coprime b → a ^ 4 + b ^ 4 = c ^ r → False := by
    intro a b ha hlt hab heq
    have hnot_sq : ¬ ∃ m : ℕ, c = m ^ 2 := by
      rintro ⟨m, rfl⟩
      have hsq : (m ^ 2) ^ r = (m ^ r) ^ 2 := by
        rw [← pow_mul, mul_comm 2 r, pow_mul]
      exact no_fourth_add_fourth_eq_sq (m ^ r) a b ha (by omega) hab (heq.trans hsq)
    have hq_info : ∀ q : ℕ, q.Prime → q ∣ c → 17 ≤ q ∧ q % 8 = 1 ∧ q ≠ 29 := by
      intro q hq hqc
      have hq8 : q % 8 = 1 := by
        obtain ⟨t, ht⟩ := hq8all q hq hqc
        have hq2 := hq.two_le
        omega
      have hq17 : 17 ≤ q := prime_ge17_of_mod8_one hq hq8
      have hqne29 : q ≠ 29 := by
        rintro rfl
        have h29cr : 29 ∣ c ^ r := dvd_pow hqc hr.ne_zero
        have h0 : c ^ r % 29 = 0 := Nat.mod_eq_zero_of_dvd h29cr
        exact h29 (by rw [h0]; decide)
      exact ⟨hq17, hq8, hqne29⟩
    have hc8 : c % 8 = 1 := mod8_one_of_all_prime_mod8 hc0 (fun q hq hqc => (hq_info q hq hqc).2.1)
    have hc16 : c % 16 = 1 := by omega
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
        have hc1 : c % 2 = 1 := by omega
        have hcr : c ^ r % 2 = 1 := by rw [Nat.pow_mod, hc1, one_pow]; rfl
        have h2 := congrArg (· % 2) heq
        rw [Nat.add_mod, ha4, hb4, hcr] at h2
        omega
      by_cases ha2 : a % 2 = 0
      · left; exact ⟨Nat.dvd_of_mod_eq_zero ha2, by omega⟩
      · right; exact ⟨Nat.dvd_of_mod_eq_zero (by omega), by omega⟩
    have hac : a.Coprime c := by
      refine Nat.coprime_of_dvd ?_
      intro q hq hqa hqc
      have hqb4 : q ∣ b ^ 4 := by
        have hsum : q ∣ a ^ 4 + b ^ 4 := by
          rw [heq]
          exact dvd_pow hqc hr.ne_zero
        exact (Nat.dvd_add_right (dvd_pow hqa (by decide : 4 ≠ 0))).mp hsum
      have hqb : q ∣ b := hq.dvd_of_dvd_pow hqb4
      have hqg : q ∣ a.gcd b := Nat.dvd_gcd hqa hqb
      rw [hab.gcd_eq_one] at hqg
      exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
    have hbc : b.Coprime c := by
      refine Nat.coprime_of_dvd ?_
      intro q hq hqb hqc
      have hqa4 : q ∣ a ^ 4 := by
        have hsum : q ∣ a ^ 4 + b ^ 4 := by
          rw [heq]
          exact dvd_pow hqc hr.ne_zero
        exact (Nat.dvd_add_left (dvd_pow hqb (by decide : 4 ≠ 0))).mp hsum
      have hqa : q ∣ a := hq.dvd_of_dvd_pow hqa4
      have hqg : q ∣ a.gcd b := Nat.dvd_gcd hqa hqb
      rw [hab.gcd_eq_one] at hqg
      exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
    obtain ⟨p0, q0, hp0, hq0, hpqne, hp0c, hq0c⟩ := htwo
    by_cases h17c : 17 ∣ c
    · have hex41 : ∃ q : ℕ, q.Prime ∧ 41 ≤ q ∧ q % 8 = 1 ∧ q ∣ c := by
        by_cases hp17 : p0 = 17
        · have hqne17 : q0 ≠ 17 := by omega
          have hq8 := (hq_info q0 hq0 hq0c).2.1
          exact ⟨q0, hq0, prime_ge41_of_mod8_one_ne17 hq0 hq8 hqne17, hq8, hq0c⟩
        · have hp8 := (hq_info p0 hp0 hp0c).2.1
          exact ⟨p0, hp0, prime_ge41_of_mod8_one_ne17 hp0 hp8 hp17, hp8, hp0c⟩
      obtain ⟨q1, hq1, hq1_41, hq1_8, hq1c⟩ := hex41
      have hcop17 : (17 : ℕ).Coprime q1 :=
        (Nat.coprime_primes (by decide : Nat.Prime 17) hq1).mpr (by omega)
      have hmul_dvd : 17 * q1 ∣ c := hcop17.mul_dvd_of_dvd_of_dvd h17c hq1c
      have hc697 : 697 ≤ c := by
        have hle := Nat.le_of_dvd hc0 hmul_dvd
        nlinarith
      exact h1 a b c r ha hlt hc697 h17c hab hac hbc hr hrodd hpar_ab hc16 hnot_sq
        hq_info ⟨q1, hq1, hq1_41, hq1_8, hq1c⟩ h5 h13 h17 h29 heq
    · have hq41_all : ∀ q : ℕ, q.Prime → q ∣ c → 41 ≤ q ∧ q % 8 = 1 ∧ q ≠ 29 := by
        intro q hq hqc
        have hi := hq_info q hq hqc
        have hqne17 : q ≠ 17 := by
          rintro rfl
          exact h17c hqc
        exact ⟨prime_ge41_of_mod8_one_ne17 hq hi.2.1 hqne17, hi.2.1, hi.2.2⟩
      have hex_pair : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 41 ≤ p ∧ 73 ≤ q ∧ p < q ∧ p ∣ c ∧ q ∣ c := by
        rcases lt_or_gt_of_ne hpqne with hlt_pq | hgt_pq
        · have hp41 := (hq41_all p0 hp0 hp0c).1
          have hq8 := (hq41_all q0 hq0 hq0c).2.1
          exact ⟨p0, q0, hp0, hq0, hp41, prime_ge73_of_mod8_one_gt41 hq0 hq8 (by omega), hlt_pq, hp0c, hq0c⟩
        · have hq41 := (hq41_all q0 hq0 hq0c).1
          have hp8 := (hq41_all p0 hp0 hp0c).2.1
          exact ⟨q0, p0, hq0, hp0, hq41, prime_ge73_of_mod8_one_gt41 hp0 hp8 (by omega), hgt_pq, hq0c, hp0c⟩
      obtain ⟨p1, q1, hp1, hq1, hp41, hq73, hlt1, hp1c, hq1c⟩ := hex_pair
      have hcop_pq : p1.Coprime q1 := (Nat.coprime_primes hp1 hq1).mpr (by omega)
      have hmul_dvd : p1 * q1 ∣ c := hcop_pq.mul_dvd_of_dvd_of_dvd hp1c hq1c
      have hc2993 : 2993 ≤ c := by
        have hle := Nat.le_of_dvd hc0 hmul_dvd
        nlinarith
      exact h2 a b c r ha hlt hc2993 h17c hab hac hbc hr hrodd hpar_ab hc16 hnot_sq
        hq41_all ⟨p1, q1, hp1, hq1, hp41, hq73, hlt1, hp1c, hq1c⟩ h5 h13 h17 h29 heq
  rcases lt_trichotomy a0 b0 with hlt | heq_ab | hgt
  · exact hcore a0 b0 ha0 hlt hab0 heq0
  · subst heq_ab
    have ha1 : a0 = 1 := by simpa using hab0
    rw [ha1] at heq0
    have h2 : c ^ r = 2 := by omega
    have h2dvd : 2 ∣ c ^ r := ⟨1, by omega⟩
    have h2c : 2 ∣ c := Nat.prime_two.dvd_of_dvd_pow h2dvd
    have h2r : 2 ^ r ∣ c ^ r := pow_dvd_pow_of_dvd h2c r
    have h8 : 8 ≤ c ^ r := by
      have hr3 : 3 ≤ r := by
        have hr2 := hr.two_le
        have hro : r % 2 = 1 := Nat.odd_iff.mp hrodd
        omega
      calc 8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) hr3
        _ ≤ c ^ r := Nat.le_of_dvd (by omega) h2r
    omega
  · exact hcore b0 a0 hb0 hgt hab0.symm (by rw [add_comm]; exact heq0)

end OMA.R_BealConjecture_beal_conjecture_R3_H2_R1_H4_R1_H2_R1
