import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R3_H3_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H2.R3.H3.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H2.R3.H3.R1.H1
-- Credit: @joshuadc11

/-!
# Primitive-order reduction for `(2 ^ 64) ^ (p ^ j) + 1` (`R1.H2.R1.H2.R1.H1.R1.H1.R3.H2.R3.H3.R1.H1.R1`)

Reduces `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H2.R3.H3.R1.H1` to:
1. `H1`: any shared prime `p ∣ a / 64` with `p ∣ 2 ^ a + 1` and `p % 3 = 1` satisfies
   `p ∈ S`, `p % 768 = 1`, and `22273 ≤ p`.
2. `H2`: the base-2 primitive-order level statement for divisors `r ∣ (2 ^ 64) ^ (p ^ i) + 1`
   with `1 ≤ i ≤ j`, `orderOf (2 : ZMod r) = 128 * p ^ i`, and `256 * p ^ i ∣ r - 1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R3_H3_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R3 (odd_add_dvd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 (core_setup)

/-- Every shared prime `p ∣ a / 64` dividing `2 ^ a + 1` with `p % 3 = 1` lies in `S`,
satisfies `p % 768 = 1`, and is at least `22273`. -/
def H1 : Prop :=
  ∀ p : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    (274177 ∈ S ∨ 137089 ∈ S) →
    p ∈ (padicValNat 2 n / 64).primeFactors → p ∣ 2 ^ (padicValNat 2 n) + 1 → p % 3 = 1 →
    p ∈ S ∧ p % 768 = 1 ∧ 22273 ≤ p

/-- Primitive-order levels `1 ≤ i`: for `p ∈ S` with `p % 768 = 1` and `22273 ≤ p`,
every `r ∉ S` dividing `(2 ^ 64) ^ (p ^ i) + 1` with `orderOf (2 : ZMod r) = 128 * p ^ i`
and `256 * p ^ i ∣ r - 1` has an odd prime factor `q ∣ r + 1` with `q ≤ B ∨ q ∈ S`. -/
def H2 : Prop :=
  ∀ p : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    (274177 ∈ S ∨ 137089 ∈ S) →
    p ∈ (padicValNat 2 n / 64).primeFactors → p ∣ 2 ^ (padicValNat 2 n) + 1 → p % 3 = 1 →
    p ∈ S → p % 768 = 1 → 22273 ≤ p →
    ∀ i : ℕ, 1 ≤ i → p ^ i ∣ padicValNat 2 n / 64 →
      ∀ r ∈ (((2 ^ 64 : ℕ) ^ (p ^ i) + 1).primeFactors \ S),
        orderOf (2 : ZMod r) = 128 * p ^ i → 256 * p ^ i ∣ r - 1 →
        ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ r + 1 ∧ (q ≤ B ∨ q ∈ S)

section
private lemma zmod_ne_one {N a : ℕ} (h1 : 1 < a) (h2 : a < N) : ((a : ℕ) : ZMod N) ≠ 1 := by
  intro h
  have hmod : a ≡ 1 [MOD N] := (ZMod.natCast_eq_natCast_iff a 1 N).mp (by simpa using h)
  rw [Nat.ModEq, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega)] at hmod
  omega

private theorem prime_67280421310721 : Nat.Prime 67280421310721 := by
  refine lucas_primality 67280421310721 (3 : ZMod 67280421310721) ?_ (fun q hq hd => ?_)
  · rw [show 67280421310721 - 1 = 67280421310720 from by norm_num]
    reduce_mod_char
  · have e : 67280421310721 - 1 = [2 ^ 8, 5 ^ 1, 47 ^ 1, 373 ^ 1, 2998279 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 2 = 33640210655360 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 33640210655360 = ((67280421310720 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 5 = 13456084262144 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 13456084262144 = ((8348471219631 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 47 = 1431498325760 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 1431498325760 = ((29801263682154 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 373 = 180376464640 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 180376464640 = ((65541179653181 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 2998279 = 22439680 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 22439680 = ((61150258807256 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)

private theorem base_level {n r : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (mem : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (size : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (h274 : 274177 ∈ S ∨ 137089 ∈ S)
    (hrn : r ∣ n)
    (hr : r ∈ (2 ^ 64 + 1 : ℕ).primeFactors \ S) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ r + 1 ∧ q ∈ S := by
  obtain ⟨hr_pf, hr_notS⟩ := Finset.mem_sdiff.mp hr
  obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr_pf
  have hfac : 2 ^ 64 + 1 = 274177 * 67280421310721 := by norm_num
  rw [hfac] at hrd
  rcases hrp.dvd_mul.mp hrd with h1 | h2
  · have h274p : Nat.Prime 274177 := by norm_num
    have hreq : r = 274177 := (Nat.prime_dvd_prime_iff_eq hrp h274p).mp h1
    subst hreq
    have h137 : 137089 ∈ S := h274.resolve_left hr_notS
    exact ⟨137089, by norm_num, by norm_num, by norm_num, h137⟩
  · have hreq : r = 67280421310721 := (Nat.prime_dvd_prime_iff_eq hrp prime_67280421310721).mp h2
    subst hreq
    exfalso
    have hn0 : n ≠ 0 := hn.2.ne'
    have hrmem : 67280421310721 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hrp, hrn, hn0⟩
    have hnsq : ¬ 67280421310721 ^ 2 ∣ n := fun hsq =>
      hr_notS ((mem 67280421310721).mpr ⟨hrp, by norm_num, hsq⟩)
    have hpos : 1 ≤ n.factorization 67280421310721 := hrp.factorization_pos_of_dvd hn0 hrn
    have hlt2 : n.factorization 67280421310721 < 2 := by
      by_contra! hge
      exact hnsq ((hrp.pow_dvd_iff_le_factorization hn0).mpr hge)
    have hfact1 : n.factorization 67280421310721 = 1 := by omega
    have hsum := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn
    have hprod := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn0
    have h2n : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := hprod.symm.trans hsum.2
    have hdvd_prod : 1 + 67280421310721 ^ n.factorization 67280421310721 ∣ 2 * n :=
      h2n ▸ Finset.dvd_prod_of_mem _ hrmem
    rw [hfact1, pow_one] at hdvd_prod
    have h9 : 9 ∣ 1 + 67280421310721 := by norm_num
    have h9_2n : 9 ∣ 2 * n := h9.trans hdvd_prod
    have h9n : 3 ^ 2 ∣ n := (by norm_num : Nat.Coprime 9 2).dvd_of_dvd_mul_left h9_2n
    have h3S : 3 ∈ S := (mem 3).mpr ⟨Nat.prime_three, by norm_num, h9n⟩
    have := (size 3 h3S).1
    omega

lemma order_dichotomy {r p j : ℕ} (hr : r.Prime) (hp : p.Prime)
    (hdvd : r ∣ (2 ^ 64 : ℕ) ^ (p ^ j) + 1) (hnot : ¬ r ∣ 2 ^ 64 + 1) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ j ∧ orderOf (2 : ZMod r) = 128 * p ^ i ∧
      256 * p ^ i ∣ r - 1 ∧ r ∣ (2 ^ 64 : ℕ) ^ (p ^ i) + 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have hr2 : r ≠ 2 := by
    rintro rfl
    have hev : 2 ∣ (2 ^ 64 : ℕ) ^ (p ^ j) :=
      dvd_pow (by decide : 2 ∣ (2 ^ 64 : ℕ)) (pow_ne_zero j hp.ne_zero)
    exact (by decide : ¬ 2 ∣ 1) ((Nat.dvd_add_right hev).mp hdvd)
  have h2_ne : (2 : ZMod r) ≠ 0 := by
    intro h0
    have := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by decide) this
    have := hr.two_le
    omega
  have hpow_neg1 : (2 : ZMod r) ^ (64 * p ^ j) = -1 := by
    have hcast : (((2 ^ 64 : ℕ) ^ (p ^ j) + 1 : ℕ) : ZMod r) = 0 :=
      (ZMod.natCast_eq_zero_iff _ r).mpr hdvd
    have hcast' : (2 : ZMod r) ^ (64 * p ^ j) + 1 = 0 := by
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, ← pow_mul] using hcast
    exact eq_neg_of_add_eq_zero_left hcast'
  have hpow_one : (2 : ZMod r) ^ (128 * p ^ j) = 1 := by
    rw [show 128 * p ^ j = (64 * p ^ j) * 2 by ring, pow_mul, hpow_neg1]
    norm_num
  have hpow_ne_one : (2 : ZMod r) ^ (64 * p ^ j) ≠ 1 := by
    rw [hpow_neg1]
    intro h
    have h2z : (2 : ZMod r) = 0 := by linear_combination -h
    exact h2_ne h2z
  let o := orderOf (2 : ZMod r)
  have ho_dvd : o ∣ 2 ^ 7 * p ^ j := by
    simpa [show (128 : ℕ) = 2 ^ 7 by decide] using orderOf_dvd_of_pow_eq_one hpow_one
  have ho_ndvd : ¬ o ∣ 2 ^ 6 * p ^ j := by
    intro hd
    exact hpow_ne_one (orderOf_dvd_iff_pow_eq_one.mp (by simpa [show (64 : ℕ) = 2 ^ 6 by decide] using hd))
  obtain ⟨d2, dp, hd2, hdp, ho_eq⟩ := Nat.dvd_mul.mp ho_dvd
  have hd2_eq : d2 = 2 ^ 7 := by
    obtain ⟨a, ha_le, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd2
    have ha_eq : a = 7 := by
      by_contra hne
      have ha6 : a ≤ 6 := by omega
      apply ho_ndvd
      rw [← ho_eq]
      exact mul_dvd_mul (pow_dvd_pow 2 ha6) hdp
    rw [ha_eq]
  obtain ⟨i, hi_le, hdp_eq⟩ := (Nat.dvd_prime_pow hp).mp hdp
  have ho_form : o = 128 * p ^ i := by
    rw [← ho_eq, hd2_eq, hdp_eq]
    norm_num
  have hi_pos : 1 ≤ i := by
    by_contra hi0
    have hi_eq0 : i = 0 := by omega
    rw [hi_eq0, pow_zero, mul_one] at ho_form
    have h128 : (2 : ZMod r) ^ 128 = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (ho_form ▸ dvd_rfl)
    have hsq : ((2 : ZMod r) ^ 64) ^ 2 = 1 := by
      rw [← pow_mul]; simpa using h128
    have h64_ne : (2 : ZMod r) ^ 64 ≠ 1 := by
      intro h1
      have hdvd64 : o ∣ 64 := orderOf_dvd_of_pow_eq_one h1
      rw [ho_form] at hdvd64
      have := Nat.le_of_dvd (by decide) hdvd64
      omega
    have h64_neg1 : (2 : ZMod r) ^ 64 = -1 := (sq_eq_one_iff.mp hsq).resolve_left h64_ne
    have hcast : ((2 ^ 64 + 1 : ℕ) : ZMod r) = 0 := by
      simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      rw [h64_neg1]
      ring
    exact hnot ((ZMod.natCast_eq_zero_iff (2 ^ 64 + 1) r).mp hcast)
  have h128_i : (2 : ZMod r) ^ (128 * p ^ i) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (ho_form ▸ dvd_rfl)
  have h64_i_ne : (2 : ZMod r) ^ (64 * p ^ i) ≠ 1 := by
    intro h1
    have hdvd64 : o ∣ 64 * p ^ i := orderOf_dvd_of_pow_eq_one h1
    rw [ho_form] at hdvd64
    have hpos : 0 < 64 * p ^ i := Nat.mul_pos (by decide) (pow_pos hp.pos i)
    have hle := Nat.le_of_dvd hpos hdvd64
    omega
  have h64_i_sq : ((2 : ZMod r) ^ (64 * p ^ i)) ^ 2 = 1 := by
    rw [← pow_mul, show 64 * p ^ i * 2 = 128 * p ^ i by ring]
    exact h128_i
  have h64_i_neg1 : (2 : ZMod r) ^ (64 * p ^ i) = -1 :=
    (sq_eq_one_iff.mp h64_i_sq).resolve_left h64_i_ne
  have hr_dvd_i : r ∣ (2 ^ 64 : ℕ) ^ (p ^ i) + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ r).mp
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, ← pow_mul]
    rw [h64_i_neg1]
    ring
  have ho_dvd_card : o ∣ r - 1 := ZMod.orderOf_dvd_card_sub_one h2_ne
  have h128_dvd_r1 : 128 * p ^ i ∣ r - 1 := ho_form ▸ ho_dvd_card
  have hr_mod8 : r % 8 = 1 := by
    have h8_dvd : 8 ∣ r - 1 := dvd_trans (by decide : 8 ∣ 128) (dvd_trans (dvd_mul_right 128 _) h128_dvd_r1)
    have hr3 : 3 ≤ r := by have := hr.two_le; omega
    omega
  have hsq2 : IsSquare (2 : ZMod r) :=
    (ZMod.exists_sq_eq_two_iff hr2).mpr (Or.inl hr_mod8)
  obtain ⟨u, hu⟩ := hsq2
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hu
    exact h2_ne hu
  have hur1 : u ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one hu_ne
  have h2_half : (2 : ZMod r) ^ ((r - 1) / 2) = 1 := by
    have hev_r1 : 2 ∣ r - 1 := by omega
    calc
      (2 : ZMod r) ^ ((r - 1) / 2) = (u * u) ^ ((r - 1) / 2) := by rw [hu]
      _ = (u ^ 2) ^ ((r - 1) / 2) := by rw [sq]
      _ = u ^ (2 * ((r - 1) / 2)) := by rw [← pow_mul]
      _ = u ^ (r - 1) := by rw [Nat.mul_div_cancel' hev_r1]
      _ = 1 := hur1
  have ho_dvd_half : o ∣ (r - 1) / 2 := orderOf_dvd_of_pow_eq_one h2_half
  have h256_dvd : 256 * p ^ i ∣ r - 1 := by
    have hev_r1 : 2 ∣ r - 1 := by omega
    obtain ⟨m, hm⟩ := ho_dvd_half
    refine ⟨m, ?_⟩
    calc
      r - 1 = 2 * ((r - 1) / 2) := (Nat.mul_div_cancel' hev_r1).symm
      _ = 2 * (o * m) := by rw [hm]
      _ = 2 * ((128 * p ^ i) * m) := by rw [ho_form]
      _ = 256 * p ^ i * m := by ring
  exact ⟨i, hi_pos, hi_le, ho_form, h256_dvd, hr_dvd_i⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R3_H3_R1.H1 := by
  intro h1 h2 p
  obtain ⟨B, hB⟩ := h2 p
  refine ⟨B, ?_⟩
  intro n hn hs S hS hadm1 hadm2 h4 h3 h5 h7 h19 hN h16 h64 h31 hlow h223 ha128 h274 hp_mem hp_dvd hp_mod3 j hpj r hr_diff
  obtain ⟨hpS, hp768, hp22273⟩ :=
    h1 p n hn hs S hS hadm1 hadm2 h4 h3 h5 h7 h19 hN h16 h64 h31 hlow h223 ha128 h274 hp_mem hp_dvd hp_mod3
  obtain ⟨hr_pf, hr_notS⟩ := Finset.mem_sdiff.mp hr_diff
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_pf
  have hr_dvd_F : r ∣ (2 ^ 64 : ℕ) ^ (p ^ j) + 1 := Nat.dvd_of_mem_primeFactors hr_pf
  let a := padicValNat 2 n
  let t := a / 64
  have ha_eq : a = 64 * t := by dsimp [a, t]; omega
  have ht_odd : Odd t := ⟨a / 128, by dsimp [a, t]; omega⟩
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_dvd_t : p ∣ t := Nat.dvd_of_mem_primeFactors hp_mem
  have hp_odd : Odd p := Odd.of_dvd_nat ht_odd hp_dvd_t
  by_cases hbase : r ∣ 2 ^ 64 + 1
  · obtain ⟨u, hu⟩ := hpj
    change t = p ^ j * u at hu
    have hu_odd : Odd u := Odd.of_dvd_nat ht_odd (hu ▸ dvd_mul_left _ _)
    have hF_dvd_a : (2 ^ 64 : ℕ) ^ (p ^ j) + 1 ∣ 2 ^ a + 1 := by
      have heq : (2 ^ a : ℕ) = ((2 ^ 64 : ℕ) ^ (p ^ j)) ^ u := by
        rw [← pow_mul, ← pow_mul, ha_eq, hu]
      rw [heq]
      exact odd_add_dvd hu_odd
    have hr_dvd_a : r ∣ 2 ^ a + 1 := hr_dvd_F.trans hF_dvd_a
    have hr_ne2 : r ≠ 2 := by
      rintro rfl
      have ha_pos : a ≠ 0 := by dsimp [a]; omega
      exact (by decide : ¬ 2 ∣ 1) ((Nat.dvd_add_right (dvd_pow_self 2 ha_pos)).mp hr_dvd_a)
    have h2n : 2 ∣ n := dvd_of_one_le_padicValNat (by dsimp [a] at ha_eq; omega)
    obtain ⟨_, _, K, K', P, hP, hK, _, balance, hmemP⟩ := core_setup hn hS hadm1 hadm2 h2n
    obtain ⟨_, seed, _, _, _, _, _, _⟩ := facts hP hK balance
    have hrP : r ∈ P := seed r hr_prime hr_ne2 hr_notS hr_dvd_a
    have hrn : r ∣ n := ((hmemP r).mp hrP).2.2.1
    have hr_base : r ∈ (2 ^ 64 + 1 : ℕ).primeFactors \ S :=
      Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr_prime, hbase, by decide⟩, hr_notS⟩
    obtain ⟨q, hq, hq2, hqr, hqS⟩ := base_level hn hS hadm1 h274 hrn hr_base
    exact ⟨q, hq, hq2, hqr, Or.inr hqS⟩
  · obtain ⟨i, hi1, hij, hord, hr_sub, hr_dvd_i⟩ :=
      order_dichotomy hr_prime hp_prime hr_dvd_F hbase
    have hpi_dvd : p ^ i ∣ t := (pow_dvd_pow p hij).trans hpj
    have hr_diff_i : r ∈ (((2 ^ 64 : ℕ) ^ (p ^ i) + 1).primeFactors \ S) :=
      Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr_prime, hr_dvd_i, by positivity⟩, hr_notS⟩
    exact hB n hn hs S hS hadm1 hadm2 h4 h3 h5 h7 h19 hN h16 h64 h31 hlow h223 ha128 h274
      hp_mem hp_dvd hp_mod3 hpS hp768 hp22273 i hi1 hpi_dvd r hr_diff_i hord hr_sub

end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R3_H3_R1_H1_R1
