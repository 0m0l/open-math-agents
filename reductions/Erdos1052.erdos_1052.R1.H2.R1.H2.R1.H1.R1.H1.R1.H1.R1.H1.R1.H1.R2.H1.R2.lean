import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R2.H1.R2
-- of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R2.H1
-- Credit: @rubencampanacho
--
-- Orthogonal to R1 (PR #90819, which classified the 223-source and q-exponent):
--   1. Proves four new prime exclusions on a = padicValNat 2 n:
--        not 3 | a (193 | 2^48 + 1), not 7 | a (449 | 2^112 + 1),
--        not 43 | a (2753 | 2^688 + 1, 2753 = 2 mod 3),
--        not 73 | a (4673 | 2^1168 + 1, 4673 = 2 mod 3),
--      and bumps 48 <= a to 80 <= a.
--   2. Proves 607 never divides 2^a + 1 (since 2^303 = 1 mod 607).
--   3. Classifies the SOURCE OF 607 into:
--        H1: linear 607-source w with 607 | w + 1 and 19423 <= w;
--        H2: nonlinear 607-source w = q.val (since v_65537(n) is even while v_w(n) is odd),
--            with q.val % 3 = 1, Odd v_q(n), 1 < ord_607(q^2) | 303, and 3 | v_q(n) or 101 | v_q(n).

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R2
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2
  (two_pow_add_one_dvd cyclotomic_dvd_of_odd_dvd)

theorem collision2 {n z w q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (hw : w ∈ n.primeFactors) (hne : z ≠ w) (hq : q.Prime)
    (hq2 : q ≠ 2) (hqs : ¬ q ^ 2 ∣ n) (hdz : q ∣ z ^ n.factorization z + 1)
    (hdw : q ∣ w ^ n.factorization w + 1) : False := by
  have sub : ({z, w} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hz
    · exact hw
  have hprod := Finset.prod_dvd_prod_of_subset ({z, w} : Finset ℕ) n.primeFactors
    (fun t : ℕ => 1 + t ^ n.factorization t) sub
  rw [Finset.prod_pair hne, prod_eq_two_mul hn] at hprod
  have hdiv : q ^ 2 ∣ 2 * n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul (by simpa [Nat.add_comm] using hdz : q ∣ 1 + z ^ n.factorization z)
      (by simpa [Nat.add_comm] using hdw : q ∣ 1 + w ^ n.factorization w)).trans hprod
  have hcop : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  exact hqs ((hcop.pow_left 2).dvd_of_dvd_mul_left hdiv)

theorem dvd_193_pow48 : 193 ∣ 2 ^ 48 + 1 := by norm_num

theorem dvd_449_pow112 : 449 ∣ 2 ^ 112 + 1 := by norm_num

theorem dvd_2753_pow688 : 2753 ∣ 2 ^ (16 * 43) + 1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  have h1 : (2 : ZMod 2753) ^ 16 = 2217 := by decide
  have h2 : (2217 : ZMod 2753) ^ 6 = 158 := by decide
  have h3 : (158 : ZMod 2753) ^ 7 = 1433 := by decide
  have h4 : (2 : ZMod 2753) ^ (16 * 43) = 1433 * 2217 := by
    rw [show (16 * 43 : ℕ) = 16 * 6 * 7 + 16 by norm_num, pow_add, pow_mul, pow_mul, h1, h2, h3]
  rw [h4]
  decide

theorem dvd_4673_pow1168 : 4673 ∣ 2 ^ (16 * 73) + 1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  have h1 : (2 : ZMod 4673) ^ 16 = 114 := by decide
  have h2 : (114 : ZMod 4673) ^ 9 = 757 := by decide
  have h3 : (757 : ZMod 4673) ^ 8 = 4632 := by decide
  have h4 : (2 : ZMod 4673) ^ (16 * 73) = 4632 * 114 := by
    rw [show (16 * 73 : ℕ) = 16 * 9 * 8 + 16 by norm_num, pow_add, pow_mul, pow_mul, h1, h2, h3]
  rw [h4]
  decide

theorem exclude_a_primes {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2100 : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (h48 : 48 ≤ padicValNat 2 n) (h32 : padicValNat 2 n % 32 = 16)
    (hD : ∀ D : ℕ, D ∣ 2 ^ padicValNat 2 n + 1 → D % 3 = 2 → 65537 ∣ D) :
    ¬ 3 ∣ padicValNat 2 n ∧ ¬ 7 ∣ padicValNat 2 n ∧
    ¬ 43 ∣ padicValNat 2 n ∧ ¬ 73 ∣ padicValNat 2 n ∧
    80 ≤ padicValNat 2 n := by
  have h2pow : 2 ^ padicValNat 2 n + 1 ∣ n := two_pow_add_one_dvd hn (by omega)
  have hnot3 : ¬ 3 ∣ padicValNat 2 n := by
    intro h3
    have hd : 193 ∣ n :=
      (dvd_193_pow48.trans (cyclotomic_dvd_of_odd_dvd h32 (by decide) h3)).trans h2pow
    have := h2100 193 (by norm_num) hd (by decide)
    omega
  have hnot7 : ¬ 7 ∣ padicValNat 2 n := by
    intro h7
    have hd : 449 ∣ n :=
      (dvd_449_pow112.trans (cyclotomic_dvd_of_odd_dvd h32 (by decide) h7)).trans h2pow
    have := h2100 449 (by norm_num) hd (by decide)
    omega
  have hnot43 : ¬ 43 ∣ padicValNat 2 n := by
    intro h43
    have hd : 2753 ∣ 2 ^ padicValNat 2 n + 1 :=
      dvd_2753_pow688.trans (cyclotomic_dvd_of_odd_dvd h32 (by decide) h43)
    have h65 := hD 2753 hd (by norm_num)
    have hle := Nat.le_of_dvd (by norm_num) h65
    omega
  have hnot73 : ¬ 73 ∣ padicValNat 2 n := by
    intro h73
    have hd : 4673 ∣ 2 ^ padicValNat 2 n + 1 :=
      dvd_4673_pow1168.trans (cyclotomic_dvd_of_odd_dvd h32 (by decide) h73)
    have h65 := hD 4673 hd (by norm_num)
    have hle := Nat.le_of_dvd (by norm_num) h65
    omega
  have h80 : 80 ≤ padicValNat 2 n := by
    have hne48 : padicValNat 2 n ≠ 48 := by
      intro h
      exact hnot3 (by rw [h]; decide)
    omega
  exact ⟨hnot3, hnot7, hnot43, hnot73, h80⟩

theorem not_dvd_607_two_pow_add_one (a : ℕ) : ¬ 607 ∣ 2 ^ a + 1 := by
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hneg : (2 : ZMod 607) ^ a = -1 := eq_neg_of_add_eq_zero_left hz
  have hp1 : (2 : ZMod 607) ^ 10 = 417 := by decide
  have hp2 : (417 : ZMod 607) ^ 10 = 105 := by decide
  have hp3 : (105 * 2 : ZMod 607) = 210 := by decide
  have hp4 : (210 : ZMod 607) ^ 3 = 1 := by decide
  have h303 : (2 : ZMod 607) ^ 303 = 1 := by
    rw [show (303 : ℕ) = (10 * 10 + 1) * 3 by norm_num, pow_mul, pow_add, pow_mul, pow_one,
      hp1, hp2, hp3, hp4]
  have h1 : ((2 : ZMod 607) ^ a) ^ 303 = -1 := by
    rw [hneg]
    exact Odd.neg_one_pow (by decide : Odd 303)
  have h2 : ((2 : ZMod 607) ^ a) ^ 303 = 1 := by
    rw [← pow_mul, Nat.mul_comm a 303, pow_mul, h303, one_pow]
  have : (1 : ZMod 607) = -1 := h2.symm.trans h1
  exact (by decide : (1 : ZMod 607) ≠ -1) this

theorem donor_order607 {w f : ℕ} (hd : 607 ∣ w ^ f + 1) (hsq : ¬ 607 ^ 2 ∣ w ^ f + 1) :
    Odd f ∧ ¬ 607 ∣ f ∧
    (¬ 607 ∣ w + 1 →
      1 < orderOf ((w : ZMod 607) ^ 2) ∧
      orderOf ((w : ZMod 607) ^ 2) ∣ 303 ∧
      orderOf ((w : ZMod 607) ^ 2) ∣ f ∧
      (3 ∣ f ∨ 101 ∣ f)) := by
  let : Fact (Nat.Prime 607) := ⟨by norm_num⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hn : (w : ZMod 607) ^ f = -1 := eq_neg_of_add_eq_zero_left hz
  have hf : Odd f := by
    rw [← Nat.not_even_iff_odd]
    rintro ⟨u, hu⟩
    have hsq' : ((w : ZMod 607) ^ u) ^ 2 = -1 := by
      simpa only [← pow_mul, Nat.mul_two, ← hu] using hn
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_one hsq' (by decide)
  have hf607 : ¬ 607 ∣ f := by
    rintro ⟨u, rfl⟩
    let z := w ^ u
    have hz1 : 607 ∣ z + 1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      dsimp [z]
      push_cast
      rw [Nat.mul_comm 607 u, pow_mul, ZMod.pow_card] at hz
      exact hz
    have hz0 : ¬ 607 ∣ z := by omega
    have hp607 : Odd (607 : ℕ) := by decide
    have ht := padicValNat.pow_add_pow hp607 hz1 hz0 hp607
    rw [one_pow, padicValNat.self (by decide : 1 < 607)] at ht
    have pos := (dvd_iff_padicValNat_ne_zero (p := 607) (Nat.succ_ne_zero z)).mp hz1
    have ht2 : 2 ≤ padicValNat 607 (z ^ 607 + 1) := by
      rw [ht]
      exact Nat.succ_le_succ (Nat.one_le_iff_ne_zero.mpr pos)
    have hpow : 607 ^ 2 ∣ z ^ 607 + 1 := (padicValNat_dvd_iff_le (Nat.succ_ne_zero _)).mpr ht2
    apply hsq
    simpa only [z, ← pow_mul, Nat.mul_comm u 607] using hpow
  refine ⟨hf, hf607, ?_⟩
  intro hlin
  have hw0 : (w : ZMod 607) ≠ 0 := by
    intro h
    rw [h, zero_pow hf.pos.ne'] at hn
    norm_num at hn
  have hpe : ((w : ZMod 607) ^ 2) ^ f = 1 := by
    rw [← pow_mul, Nat.mul_comm 2 f, pow_mul, hn]; norm_num
  have hpf : ((w : ZMod 607) ^ 2) ^ 303 = 1 := by
    rw [← pow_mul]
    exact ZMod.pow_card_sub_one_eq_one hw0
  have hd303 : orderOf ((w : ZMod 607) ^ 2) ∣ 303 := orderOf_dvd_of_pow_eq_one hpf
  have hdf : orderOf ((w : ZMod 607) ^ 2) ∣ f := orderOf_dvd_of_pow_eq_one hpe
  have hne0 : orderOf ((w : ZMod 607) ^ 2) ≠ 0 := by
    intro h0
    rw [h0] at hd303
    exact absurd (zero_dvd_iff.mp hd303) (by decide)
  have hne1 : orderOf ((w : ZMod 607) ^ 2) ≠ 1 := by
    intro h1
    have hsq' := orderOf_eq_one_iff.mp h1
    rcases sq_eq_one_iff.mp hsq' with hpos | hneg
    · rw [hpos, one_pow] at hn
      exact False.elim ((by decide : (1 : ZMod 607) ≠ -1) hn)
    · exfalso
      apply hlin
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      rw [hneg]; ring
  have hgt1 : 1 < orderOf ((w : ZMod 607) ^ 2) := by omega
  have h3or101 : 3 ∣ f ∨ 101 ∣ f := by
    obtain ⟨r, hrp, hrd⟩ := Nat.exists_prime_and_dvd hne1
    have hr303 : r ∣ 3 * 101 := by
      simpa [show (303 : ℕ) = 3 * 101 by norm_num] using hrd.trans hd303
    have hrf : r ∣ f := hrd.trans hdf
    rcases hrp.dvd_mul.mp hr303 with hr3 | hr101
    · have hreq : r = 3 := (Nat.prime_dvd_prime_iff_eq hrp (by norm_num)).mp hr3
      subst hreq
      exact Or.inl hrf
    · have hreq : r = 101 := (Nat.prime_dvd_prime_iff_eq hrp (by norm_num)).mp hr101
      subst hreq
      exact Or.inr hrf
  exact ⟨hgt1, hd303, hdf, h3or101⟩

theorem linear_min607 {w : ℕ} (hw : w.Prime) (hw2 : w ≠ 2) (h607w : 607 ∣ w + 1)
    (hfac : ∀ r, r.Prime → r ∣ w + 1 → r = 2 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ 2100 ≤ r)
    (hw1213 : w ≠ 1213) :
    19423 ≤ w := by
  by_contra! hlt
  have ho := Nat.odd_iff.mp (hw.odd_of_ne_two hw2)
  have h2w : 2 ∣ w + 1 := by omega
  have h1214 : 1214 ∣ w + 1 := by
    have hcop : Nat.Coprime 2 607 := by decide
    simpa [show 2 * 607 = 1214 by norm_num] using hcop.mul_dvd_of_dvd_of_dvd h2w h607w
  obtain ⟨k, hk⟩ := h1214
  have kpos : 0 < k := by clear * - hk; omega
  have kle15 : k ≤ 15 := by clear * - hk hlt; omega
  have kf : ∀ r, r.Prime → r ∣ k → r = 2 := by
    intro r rp rd
    have rd' : r ∣ w + 1 := by rw [hk]; exact Dvd.dvd.mul_left rd 1214
    have rle : r ≤ 15 := (Nat.le_of_dvd kpos rd).trans kle15
    rcases hfac r rp rd' with h | h | h | h | h
    · exact h
    · clear * - rle h; omega
    · clear * - rle h; omega
    · clear * - rle h; omega
    · clear * - rle h; omega
  have hnotp : ∀ a b : ℕ, a ≠ 1 → b ≠ 1 → ¬ (a * b).Prime := fun a b ha hb =>
    Nat.not_prime_mul ha hb
  have hkpow : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 := by
    clear * - kpos kle15 kf
    interval_cases k
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exfalso; exact absurd (kf 3 (by norm_num) (by decide)) (by decide)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exfalso; exact absurd (kf 5 (by norm_num) (by decide)) (by decide)
    · exfalso; exact absurd (kf 3 (by norm_num) (by decide)) (by decide)
    · exfalso; exact absurd (kf 7 (by norm_num) (by decide)) (by decide)
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exfalso; exact absurd (kf 3 (by norm_num) (by decide)) (by decide)
    · exfalso; exact absurd (kf 5 (by norm_num) (by decide)) (by decide)
    · exfalso; exact absurd (kf 11 (by norm_num) (by decide)) (by decide)
    · exfalso; exact absurd (kf 3 (by norm_num) (by decide)) (by decide)
    · exfalso; exact absurd (kf 13 (by norm_num) (by decide)) (by decide)
    · exfalso; exact absurd (kf 7 (by norm_num) (by decide)) (by decide)
    · exfalso; exact absurd (kf 3 (by norm_num) (by decide)) (by decide)
  rcases hkpow with rfl | rfl | rfl | rfl
  · exact hw1213 (by clear * - hk; omega)
  · have hweq : w = 3 * 809 := by clear * - hk; omega
    rw [hweq] at hw; exact hnotp 3 809 (by decide) (by decide) hw
  · have hweq : w = 5 * 971 := by clear * - hk; omega
    rw [hweq] at hw; exact hnotp 5 971 (by decide) (by decide) hw
  · have hweq : w = 3 * 3237 := by clear * - hk; omega
    rw [hweq] at hw; exact hnotp 3 3237 (by decide) (by decide) hw

theorem donor_class607 {n : ℕ} {S : Finset ℕ} {q : Fin 40422}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n)
    (h223 : 223 ∣ n) (h607 : 607 ∣ n)
    (h2100 : ∀ r : ℕ, r.Prime → r ∣ n → r < 2100 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607)
    (hqge : 2735 ≤ q.val) (hSeq : S = {65537, q.val})
    (h128 : 128 ∣ n.factorization 65537) :
    (∃ w ∈ n.primeFactors, 607 ∣ w ^ n.factorization w + 1 ∧ Odd (n.factorization w) ∧
      ¬ 607 ∣ n.factorization w ∧ w % 3 = 1 ∧ 607 ∣ w + 1 ∧ 19423 ≤ w) ∨
    (607 ∣ q.val ^ n.factorization q.val + 1 ∧ Odd (n.factorization q.val) ∧
      ¬ 607 ∣ n.factorization q.val ∧ q.val % 3 = 1 ∧ ¬ 607 ∣ q.val + 1 ∧
      1 < orderOf ((q.val : ZMod 607) ^ 2) ∧ orderOf ((q.val : ZMod 607) ^ 2) ∣ 303 ∧
      orderOf ((q.val : ZMod 607) ^ 2) ∣ n.factorization q.val ∧
      (3 ∣ n.factorization q.val ∨ 101 ∣ n.factorization q.val)) := by
  have nz := hn.2.ne'
  have simple : ∀ r : ℕ, r.Prime → r ≠ 2 → r < 2735 → ¬ r ^ 2 ∣ n := by
    intro r rp r2 rl rs
    have hrS : r ∈ S := (hS r).mpr ⟨rp, r2, rs⟩
    rw [hSeq] at hrS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hrS
    rcases hrS with rfl | rfl <;> omega
  have one {r : ℕ} (rp : r.Prime) (r2 : r ≠ 2) (rl : r < 2735) (rd : r ∣ n) :
      n.factorization r = 1 := by
    have hs := simple r rp r2 rl
    rw [rp.pow_dvd_iff_le_factorization nz] at hs
    have hp := rp.factorization_pos_of_dvd nz rd
    clear * - hs hp
    omega
  have mem {r : ℕ} (rp : r.Prime) (rd : r ∣ n) : r ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨rp, rd, nz⟩
  have hprod : 607 ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [prod_eq_two_mul hn]
    exact h607.mul_left _
  obtain ⟨w, wm, hd⟩ :=
    (Nat.Prime.prime (show Nat.Prime 607 by norm_num)).dvd_finsetProd_iff _ |>.mp hprod
  rw [Nat.add_comm] at hd
  have wp := Nat.prime_of_mem_primeFactors wm
  have wn := Nat.dvd_of_mem_primeFactors wm
  have component : w ^ n.factorization w + 1 ∣ 2 * n := by
    rw [← prod_eq_two_mul hn, Nat.add_comm (w ^ n.factorization w) 1]
    exact Finset.dvd_prod_of_mem _ wm
  have hsq : ¬ 607 ^ 2 ∣ w ^ n.factorization w + 1 := fun h =>
    simple 607 (by norm_num) (by decide) (by decide)
      ((show (607 ^ 2).Coprime 2 by decide).dvd_of_dvd_mul_left (h.trans component))
  obtain ⟨odd, ne607, nonlin⟩ := donor_order607 hd hsq
  have w2 : w ≠ 2 := by
    rintro rfl
    exact not_dvd_607_two_pow_add_one (n.factorization 2) hd
  have notsimple {r : ℕ} (rp : r.Prime) (r2 : r ≠ 2) (rl : r < 2735) (rd : r ∣ n)
      (hr : ¬ 607 ∣ r + 1) : w ≠ r := by
    rintro rfl
    rw [one rp r2 rl rd, pow_one] at hd
    exact hr hd
  have w3 : w ≠ 3 := notsimple (by norm_num) (by decide) (by decide) h3 (by decide)
  have w5 : w ≠ 5 := notsimple (by norm_num) (by decide) (by decide) h5 (by decide)
  have w19 : w ≠ 19 := notsimple (by norm_num) (by decide) (by decide) h19 (by decide)
  have w223 : w ≠ 223 := notsimple (by norm_num) (by decide) (by decide) h223 (by decide)
  have w607 : w ≠ 607 := notsimple (by norm_num) (by decide) (by decide) h607 (by decide)
  have suc : w + 1 ∣ w ^ n.factorization w + 1 := by simpa using odd.nat_add_dvd_pow_add_pow w 1
  have coll {r u : ℕ} (rp : r.Prime) (r2 : r ≠ 2) (rl : r < 2735) (up : u.Prime) (u2 : u ≠ 2)
      (ul : u < 2735) (un : u ∣ n) (hwu : w ≠ u) (hru : r ∣ u + 1) : ¬ r ∣ w + 1 := fun h =>
    collision2 hn wm (mem up un) hwu rp r2 (simple r rp r2 rl) (h.trans suc)
      (by rw [one up u2 ul un, pow_one]; exact hru)
  have n3 : ¬ 3 ∣ w + 1 := coll (by norm_num) (by decide) (by decide) (by norm_num) (by decide)
    (by decide) h5 w5 (by decide)
  have n5 : ¬ 5 ∣ w + 1 := coll (by norm_num) (by decide) (by decide) (by norm_num) (by decide)
    (by decide) h19 w19 (by decide)
  have n7 : ¬ 7 ∣ w + 1 := coll (by norm_num) (by decide) (by decide) (by norm_num) (by decide)
    (by decide) h223 w223 (by decide)
  have n19 : ¬ 19 ∣ w + 1 := coll (by norm_num) (by decide) (by decide) (by norm_num) (by decide)
    (by decide) h607 w607 (by decide)
  have hw3 : ¬ 3 ∣ w := fun h => w3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) wp).mp h).symm
  have hmod3 : w % 3 = 1 := by clear * - hw3 n3; omega
  by_cases hlin : 607 ∣ w + 1
  · left
    refine ⟨w, wm, hd, odd, ne607, hmod3, hlin, ?_⟩
    apply linear_min607 wp w2 hlin
    · intro r rp rd
      by_cases r2 : r = 2
      · exact Or.inl r2
      by_cases r31 : r = 31
      · exact Or.inr (Or.inl r31)
      by_cases r223 : r = 223
      · exact Or.inr (Or.inr (Or.inl r223))
      by_cases r607 : r = 607
      · exact Or.inr (Or.inr (Or.inr (Or.inl r607)))
      right; right; right; right
      have rn : r ∣ n := by
        have : r ∣ 2 * n := (rd.trans suc).trans component
        exact ((Nat.coprime_primes rp Nat.prime_two).mpr r2).dvd_of_dvd_mul_left this
      by_contra! rl
      rcases h2100 r rp rn rl with h | h | h | h | h | h | h | h
      · exact r2 h
      · subst h; exact n3 rd
      · subst h; exact n5 rd
      · subst h; exact n7 rd
      · subst h; exact n19 rd
      · exact r31 h
      · exact r223 h
      · exact r607 h
    · rintro rfl
      have := h2100 1213 wp wn (by decide)
      clear * - this
      omega
  · right
    have he : 2 ≤ n.factorization w := by
      have pos := wp.factorization_pos_of_dvd nz wn
      by_contra! h
      have he1 : n.factorization w = 1 := by clear * - pos h; omega
      exact hlin (by simpa [he1] using hd)
    have hwS : w ∈ S := (hS w).mpr ⟨wp, w2, (wp.pow_dvd_iff_le_factorization nz).mpr he⟩
    have hwne65 : w ≠ 65537 := by
      rintro rfl
      obtain ⟨u, hu⟩ := h128
      obtain ⟨v, hv⟩ := odd
      clear * - hu hv
      omega
    have hwq : w = q.val := by
      rw [hSeq] at hwS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
      exact hwS.resolve_left hwne65
    subst hwq
    obtain ⟨hgt1, hd303, hdf, h3or101⟩ := nonlin hlin
    exact ⟨hd, odd, ne607, hmod3, hlin, hgt1, hd303, hdf, h3or101⟩

def H1 : Prop :=
  ∀ q : Fin 40422, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 80 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    2735 ≤ q.val → S = {65537, q.val} → 128 ∣ n.factorization 65537 →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    ¬ 17 ∣ padicValNat 2 n → ¬ 31 ∣ padicValNat 2 n →
    ¬ 43 ∣ padicValNat 2 n → ¬ 47 ∣ padicValNat 2 n →
    ¬ 67 ∣ padicValNat 2 n → ¬ 73 ∣ padicValNat 2 n →
    (∀ D : ℕ, D ∣ 2 ^ padicValNat 2 n + 1 → D % 3 = 2 → 65537 ∣ D) →
    (∃ w ∈ n.primeFactors, 607 ∣ w ^ n.factorization w + 1 ∧ Odd (n.factorization w) ∧
      ¬ 607 ∣ n.factorization w ∧ w % 3 = 1 ∧ 607 ∣ w + 1 ∧ 19423 ≤ w) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ q : Fin 40422, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 80 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    2735 ≤ q.val → S = {65537, q.val} → 128 ∣ n.factorization 65537 →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    ¬ 17 ∣ padicValNat 2 n → ¬ 31 ∣ padicValNat 2 n →
    ¬ 43 ∣ padicValNat 2 n → ¬ 47 ∣ padicValNat 2 n →
    ¬ 67 ∣ padicValNat 2 n → ¬ 73 ∣ padicValNat 2 n →
    (∀ D : ℕ, D ∣ 2 ^ padicValNat 2 n + 1 → D % 3 = 2 → 65537 ∣ D) →
    (607 ∣ q.val ^ n.factorization q.val + 1 ∧ Odd (n.factorization q.val) ∧
      ¬ 607 ∣ n.factorization q.val ∧ q.val % 3 = 1 ∧ ¬ 607 ∣ q.val + 1 ∧
      1 < orderOf ((q.val : ZMod 607) ^ 2) ∧ orderOf ((q.val : ZMod 607) ^ 2) ∣ 303 ∧
      orderOf ((q.val : ZMod 607) ^ 2) ∣ n.factorization q.val ∧
      (3 ∣ n.factorization q.val ∨ 101 ∣ n.factorization q.val)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2.H1 := by
  intro hH1 hH2 q
  obtain ⟨A1, hA1⟩ := hH1 q
  obtain ⟨A2, hA2⟩ := hH2 q
  refine ⟨max A1 A2, ?_⟩
  intro n hn hnsq S hS ha hb h4 h3 h5 h7 h19 hN h16 h64 h31 h2100 h223 h607 h48 hprod hcard h32 h65 hqge hSeq h128 h17 h31a h47 h67 hD
  obtain ⟨hnot3, hnot7, hnot43, hnot73, h80⟩ := exclude_a_primes hn h2100 h48 h32 hD
  obtain hsplit := donor_class607 hn hS h3 h5 h7 h19 h223 h607 h2100 hqge hSeq h128
  rcases hsplit with hlin | hnonlin
  · exact (hA1 n hn hnsq S hS ha hb h4 h3 h5 h7 h19 hN h16 h64 h31 h2100 h223 h607 h80 hprod hcard h32 h65 hqge hSeq h128 hnot3 hnot7 h17 h31a hnot43 h47 h67 hnot73 hD hlin).trans (le_max_left _ _)
  · exact (hA2 n hn hnsq S hS ha hb h4 h3 h5 h7 h19 hN h16 h64 h31 h2100 h223 h607 h80 hprod hcard h32 h65 hqge hSeq h128 hnot3 hnot7 h17 h31a hnot43 h47 h67 hnot73 hD hnonlin).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R2
