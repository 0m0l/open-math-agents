import OMAStatements.S_are_561_and_6601_the_only_carmichael_numbers_with_gcd_p_1_q_p_0118
import Mathlib

-- Reduction are-561-and-6601-the-only-carmichael-numbers-with-gcd-p-1-q-p-0118.R1 (Su's conjecture:
-- a Carmichael number whose prime factors p satisfy gcd(p - 1, q - 1) = 2 in pairs is 561 or 6601).
-- Credit: @PaulClark4AWC
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- What is proved here, with no gaps: the case of exactly three prime factors (theorem three).
-- * Write the prime factors as 2a + 1, 2b + 1, 2c + 1. The gcd condition makes a, b, c pairwise
--   coprime, and p - 1 | n - 1 for each factor gives abc | 2(ab + bc + ca) + a + b + c.
-- * Write that quotient as m and order a < b < c (theorem key_sym). Then m a <= 8, and with
--   D = m a b - 2a - 2b - 1 one gets c D = 2ab + a + b, 1 <= D <= 2a + 1 and b (m a - 2) <= 4a + 2,
--   so a, m, b and c range over a short finite list (theorem key).
-- * The solutions with a, b, c pairwise coprime and 2a + 1, 2b + 1, 2c + 1 prime are (1, 5, 8) and
--   (3, 11, 20): n = 3 * 11 * 17 = 561 and n = 7 * 23 * 41 = 6601. The other solutions,
--   (1, 2, 7), (1, 4, 13), (2, 3, 17), (3, 8, 59), (4, 5, 49) and (3, 9, 33), fail primality or
--   coprimality.
-- What is left:
-- H1: exactly four prime factors.
-- H2: at least five prime factors.

namespace OMA.R_are_561_and_6601_the_only_carmichael_numbers_with_gcd_p_1_q_p_0118_R1

open OMA.S_are_561_and_6601_the_only_carmichael_numbers_with_gcd_p_1_q_p_0118

/-- Exactly four prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, IsCarmichael n → n.primeFactors.card = 4 →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q → Nat.gcd (p - 1) (q - 1) = 2) →
    n = 561 ∨ n = 6601

/-- At least five prime factors. -/
def H2 : Prop :=
  ∀ n : ℕ, IsCarmichael n → 5 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q → Nat.gcd (p - 1) (q - 1) = 2) →
    n = 561 ∨ n = 6601

theorem key (a b c m : ℕ) (ha : 1 ≤ a) (hab : a < b) (hbc : b < c)
    (h : m * (a * b * c) = 2 * (a * b + b * c + c * a) + a + b + c) (hcop : Nat.Coprime a b)
    (hpa : (2 * a + 1).Prime) (hpb : (2 * b + 1).Prime) (hpc : (2 * c + 1).Prime) :
    (2 * a + 1) * (2 * b + 1) * (2 * c + 1) = 561 ∨ (2 * a + 1) * (2 * b + 1) * (2 * c + 1) = 6601 := by
  have hb1 : 1 ≤ b := by omega
  have hc1 : 1 ≤ c := by omega
  -- m a < 9
  have hR : 2 * (a * b + b * c + c * a) + a + b + c < 9 * (b * c) := by nlinarith
  have hma8 : m * a ≤ 8 := by
    by_contra hcon
    push Not at hcon
    have : 9 * (b * c) ≤ m * a * (b * c) := Nat.mul_le_mul_right _ hcon
    nlinarith
  -- c * D = K with D = m a b - 2a - 2b - 1
  have hD : c * (m * a * b) = c * (2 * a + 2 * b + 1) + (2 * a * b + a + b) := by nlinarith
  have hDpos : 2 * a + 2 * b + 1 < m * a * b := by
    by_contra hcon
    push Not at hcon
    have : c * (m * a * b) ≤ c * (2 * a + 2 * b + 1) := Nat.mul_le_mul_left _ hcon
    omega
  have hDle : m * a * b ≤ 4 * a + 2 * b + 2 := by
    by_contra hcon
    push Not at hcon
    have h1 : c * (2 * a + 2 * b + 1) + c * (2 * a + 2) ≤ c * (m * a * b) := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    have h2 : 2 * a * b + a + b < c * (2 * a + 2) := by nlinarith
    omega
  have hma3 : 3 ≤ m * a := by
    by_contra hcon
    push Not at hcon
    have : m * a * b ≤ 2 * b := Nat.mul_le_mul_right _ (by omega)
    omega
  have hcK : c ≤ 2 * a * b + a + b := by
    have : c * 1 ≤ c * (m * a * b - (2 * a + 2 * b + 1)) := Nat.mul_le_mul_left _ (by omega)
    have e : c * (m * a * b - (2 * a + 2 * b + 1)) = 2 * a * b + a + b := by
      rw [Nat.mul_sub]; omega
    omega
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0] at hma3; omega
    · exact h0
  have ha8 : a ≤ 8 := by nlinarith
  have hm8 : m ≤ 8 / a := (Nat.le_div_iff_mul_le ha).2 hma8
  have hbb : b * (m * a - 2) ≤ 4 * a + 2 := by
    rw [Nat.mul_sub, mul_comm b (m * a)]; omega
  have hb : b ≤ (4 * a + 2) / (m * a - 2) := (Nat.le_div_iff_mul_le (by omega)).2 hbb
  interval_cases a <;> interval_cases m <;> (try norm_num at hb hma3 ⊢)
  all_goals (try omega)
  all_goals (interval_cases b)
  all_goals (try omega)
  all_goals (first | (norm_num at hpb; done) | (exact absurd hcop (by decide)) | skip)
  all_goals (interval_cases c)
  all_goals (first | omega | norm_num at hpc)

theorem key_sym (a b c m : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) (h : m * (a * b * c) = 2 * (a * b + b * c + c * a) + a + b + c)
    (cab : Nat.Coprime a b) (cbc : Nat.Coprime b c) (cac : Nat.Coprime a c)
    (hpa : (2 * a + 1).Prime) (hpb : (2 * b + 1).Prime) (hpc : (2 * c + 1).Prime) :
    (2 * a + 1) * (2 * b + 1) * (2 * c + 1) = 561 ∨ (2 * a + 1) * (2 * b + 1) * (2 * c + 1) = 6601 := by
  have e1 : ∀ x y z : ℕ, m * (x * y * z) = 2 * (x * y + y * z + z * x) + x + y + z →
      m * (y * x * z) = 2 * (y * x + x * z + z * y) + y + x + z := by
    intro x y z hx; rw [show y * x * z = x * y * z by ring]; rw [hx]; ring
  have e2 : ∀ x y z : ℕ, m * (x * y * z) = 2 * (x * y + y * z + z * x) + x + y + z →
      m * (x * z * y) = 2 * (x * z + z * y + y * x) + x + z + y := by
    intro x y z hx; rw [show x * z * y = x * y * z by ring]; rw [hx]; ring
  have p1 : ∀ x y z : ℕ, (2 * y + 1) * (2 * x + 1) * (2 * z + 1) = (2 * x + 1) * (2 * y + 1) * (2 * z + 1) :=
    fun x y z => by ring
  have p2 : ∀ x y z : ℕ, (2 * x + 1) * (2 * z + 1) * (2 * y + 1) = (2 * x + 1) * (2 * y + 1) * (2 * z + 1) :=
    fun x y z => by ring
  rcases Nat.lt_or_gt_of_ne hab with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne hbc with h2 | h2 <;>
    rcases Nat.lt_or_gt_of_ne hac with h3 | h3
  · exact key a b c m ha h1 h2 h cab hpa hpb hpc
  · omega
  · have := key a c b m ha h3 h2 (e2 a b c h) cac hpa hpc hpb
    rwa [p2] at this
  · have := key c a b m hc h3 h1 (e1 a c b (e2 a b c h)) cac.symm hpc hpa hpb
    rwa [show (2 * c + 1) * (2 * a + 1) * (2 * b + 1) = (2 * a + 1) * (2 * b + 1) * (2 * c + 1) by ring]
      at this
  · have := key b a c m hb h1 h3 (e1 a b c h) cab.symm hpb hpa hpc
    rwa [p1] at this
  · have := key b c a m hb h2 h3 (e1 c b a (e2 c a b (e1 a c b (e2 a b c h)))) cbc hpb hpc hpa
    rwa [show (2 * b + 1) * (2 * c + 1) * (2 * a + 1) = (2 * a + 1) * (2 * b + 1) * (2 * c + 1) by ring]
      at this
  · omega
  · have := key c b a m hc h2 h1 (e1 b c a (e2 b a c (e1 a b c h))) cbc.symm hpc hpb hpa
    rwa [show (2 * c + 1) * (2 * b + 1) * (2 * a + 1) = (2 * a + 1) * (2 * b + 1) * (2 * c + 1) by ring]
      at this

theorem three (n : ℕ) (hC : IsCarmichael n) (hcard : n.primeFactors.card = 3)
    (hg : ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q → Nat.gcd (p - 1) (q - 1) = 2) :
    n = 561 ∨ n = 6601 := by
  obtain ⟨hsq, hodd, h1, hnp, hdiv⟩ := hC
  obtain ⟨p, q, r, hpq, hpr, hqr, hS⟩ := Finset.card_eq_three.1 hcard
  have hprod : n = p * (q * r) := by
    have := Nat.prod_primeFactors_of_squarefree hsq
    rw [hS, Finset.prod_insert (by simp [hpq, hpr]), Finset.prod_insert (by simp [hqr]),
      Finset.prod_singleton] at this
    exact this.symm
  have mem : ∀ x, x ∈ n.primeFactors ↔ x = p ∨ x = q ∨ x = r := by
    intro x; rw [hS]; simp
  have hp : p ∈ n.primeFactors := (mem p).2 (Or.inl rfl)
  have hq : q ∈ n.primeFactors := (mem q).2 (Or.inr (Or.inl rfl))
  have hr : r ∈ n.primeFactors := (mem r).2 (Or.inr (Or.inr rfl))
  have odd_of : ∀ x ∈ n.primeFactors, x.Prime ∧ x % 2 = 1 := by
    intro x hx
    refine ⟨Nat.prime_of_mem_primeFactors hx, ?_⟩
    exact Nat.odd_iff.1 (Odd.of_dvd_nat hodd (Nat.dvd_of_mem_primeFactors hx))
  obtain ⟨pp, p2⟩ := odd_of p hp
  obtain ⟨qp, q2⟩ := odd_of q hq
  obtain ⟨rp, r2⟩ := odd_of r hr
  have p3 := pp.two_le
  have q3 := qp.two_le
  have r3 := rp.two_le
  set a := p / 2 with ha
  set b := q / 2 with hb
  set c := r / 2 with hc
  have hpa : p = 2 * a + 1 := by omega
  have hqb : q = 2 * b + 1 := by omega
  have hrc : r = 2 * c + 1 := by omega
  have gcop : ∀ x y : ℕ, Nat.gcd (2 * x + 1 - 1) (2 * y + 1 - 1) = 2 → Nat.Coprime x y := by
    intro x y hxy
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.gcd_mul_left] at hxy
    unfold Nat.Coprime
    omega
  have cab : Nat.Coprime a b := gcop a b (by rw [← hpa, ← hqb]; exact hg p hp q hq hpq)
  have cbc : Nat.Coprime b c := gcop b c (by rw [← hqb, ← hrc]; exact hg q hq r hr hqr)
  have cac : Nat.Coprime a c := gcop a c (by rw [← hpa, ← hrc]; exact hg p hp r hr hpr)
  -- n - 1 = 2 M
  set M := 4 * (a * b * c) + 2 * (a * b + b * c + c * a) + a + b + c with hM
  have hn1 : n - 1 = 2 * M := by
    rw [hprod, hpa, hqb, hrc, hM]
    ring_nf
    omega
  have dv : ∀ x, x ∈ n.primeFactors → ∀ y, x = 2 * y + 1 → y ∣ M := by
    intro x hx y hxy
    have := hdiv x hx
    rw [hn1, hxy, Nat.add_sub_cancel] at this
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) this
  have hdabc : a * b * c ∣ M :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.mul_left cac cbc)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd cab (dv p hp a hpa) (dv q hq b hqb)) (dv r hr c hrc)
  have hdR : a * b * c ∣ 2 * (a * b + b * c + c * a) + a + b + c := by
    have e : M = 4 * (a * b * c) + (2 * (a * b + b * c + c * a) + a + b + c) := by rw [hM]; ring
    rw [e] at hdabc
    exact (Nat.dvd_add_right (Dvd.intro_left 4 rfl)).1 hdabc
  obtain ⟨m, hm⟩ := hdR
  have hkey := key_sym a b c m (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [hm]; ring) cab cbc cac (hpa ▸ pp) (hqb ▸ qp) (hrc ▸ rp)
  rw [hprod, hpa, hqb, hrc, ← mul_assoc]
  exact hkey

theorem main : H1 → H2 → type_of% @OMA.S_are_561_and_6601_the_only_carmichael_numbers_with_gcd_p_1_q_p_0118.main := by
  intro h1 h2 n hC hcard hg
  rcases Nat.lt_or_ge n.primeFactors.card 5 with h5 | h5
  · rcases Nat.lt_or_ge n.primeFactors.card 4 with h4 | h4
    · exact three n hC (by omega) hg
    · exact h1 n hC (by omega) hg
  · exact h2 n hC h5 hg

end OMA.R_are_561_and_6601_the_only_carmichael_numbers_with_gcd_p_1_q_p_0118_R1
