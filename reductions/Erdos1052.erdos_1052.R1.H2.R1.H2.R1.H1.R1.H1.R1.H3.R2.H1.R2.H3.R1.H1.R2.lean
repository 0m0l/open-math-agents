import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H3_R1
import Mathlib

/-!
# Forced multiplicities of both factors of the seventh Fermat number
Credit: @connoranderson

The Lucas certificates follow the pattern of the parent reduction.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H3_R1_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H3_R1 hiding H1 H2 H3 main

theorem prime_6939437 : Nat.Prime 6939437 := by
  refine lucas_primality 6939437 (2 : ZMod 6939437) ?_ (fun q hq hd => ?_)
  · rw [show 6939437 - 1 = 6939436 from by norm_num]
    reduce_mod_char
  · have e : 6939437 - 1 = [2 ^ 2, 7 ^ 1, 139 ^ 1, 1783 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6939437 - 1) / 2 = 3469718 from by norm_num]
      have h2 : (2 : ZMod 6939437) ^ 3469718 =
          ((6939436 : ℕ) : ZMod 6939437) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6939437 - 1) / 7 = 991348 from by norm_num]
      have h2 : (2 : ZMod 6939437) ^ 991348 =
          ((4173844 : ℕ) : ZMod 6939437) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6939437 - 1) / 139 = 49924 from by norm_num]
      have h2 : (2 : ZMod 6939437) ^ 49924 =
          ((4771566 : ℕ) : ZMod 6939437) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6939437 - 1) / 1783 = 3892 from by norm_num]
      have h2 : (2 : ZMod 6939437) ^ 3892 =
          ((1814079 : ℕ) : ZMod 6939437) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_55515497 : Nat.Prime 55515497 := by
  refine lucas_primality 55515497 (3 : ZMod 55515497) ?_ (fun q hq hd => ?_)
  · rw [show 55515497 - 1 = 55515496 from by norm_num]
    reduce_mod_char
  · have e : 55515497 - 1 = [2 ^ 3, 6939437 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (55515497 - 1) / 2 = 27757748 from by norm_num]
      have h2 : (3 : ZMod 55515497) ^ 27757748 =
          ((55515496 : ℕ) : ZMod 55515497) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_6939437).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (55515497 - 1) / 6939437 = 8 from by norm_num]
      have h2 : (3 : ZMod 55515497) ^ 8 =
          ((6561 : ℕ) : ZMod 55515497) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_733803839347 : Nat.Prime 733803839347 := by
  refine lucas_primality 733803839347 (2 : ZMod 733803839347) ?_ (fun q hq hd => ?_)
  · rw [show 733803839347 - 1 = 733803839346 from by norm_num]
    reduce_mod_char
  · have e : 733803839347 - 1 = [2 ^ 1, 3 ^ 1, 2203 ^ 1, 55515497 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (733803839347 - 1) / 2 = 366901919673 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 366901919673 =
          ((733803839346 : ℕ) : ZMod 733803839347) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (733803839347 - 1) / 3 = 244601279782 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 244601279782 =
          ((401179229705 : ℕ) : ZMod 733803839347) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (733803839347 - 1) / 2203 = 333092982 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 333092982 =
          ((589562106673 : ℕ) : ZMod 733803839347) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_55515497).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (733803839347 - 1) / 55515497 = 13218 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 13218 =
          ((232562832822 : ℕ) : ZMod 733803839347) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_5704689200685129054721 : Nat.Prime 5704689200685129054721 := by
  refine lucas_primality 5704689200685129054721 (21 : ZMod 5704689200685129054721) ?_ (fun q hq hd => ?_)
  · rw [show 5704689200685129054721 - 1 = 5704689200685129054720 from by norm_num]
    reduce_mod_char
  · have e : 5704689200685129054721 - 1 = [2 ^ 9, 3 ^ 5, 5 ^ 1, 12497 ^ 1, 733803839347 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5704689200685129054721 - 1) / 2 = 2852344600342564527360 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 2852344600342564527360 =
          ((5704689200685129054720 : ℕ) : ZMod 5704689200685129054721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5704689200685129054721 - 1) / 3 = 1901563066895043018240 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 1901563066895043018240 =
          ((2079877874432748107725 : ℕ) : ZMod 5704689200685129054721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5704689200685129054721 - 1) / 5 = 1140937840137025810944 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 1140937840137025810944 =
          ((10029027896913374990 : ℕ) : ZMod 5704689200685129054721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5704689200685129054721 - 1) / 12497 = 456484692380981760 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 456484692380981760 =
          ((1509085296944985134886 : ℕ) : ZMod 5704689200685129054721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_733803839347).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5704689200685129054721 - 1) / 733803839347 = 7774133760 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 7774133760 =
          ((5188443542004454288865 : ℕ) : ZMod 5704689200685129054721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem simple_exp {n p : ℕ} (hn : n ≠ 0) (hp : Nat.Prime p)
    (hd : p ∣ n) (h : ¬p ^ 2 ∣ n) : n.factorization p = 1 := by
  have h₁ := (hp.pow_dvd_iff_le_factorization (k := 1) hn).mp (by simpa using hd)
  have h₂ := mt (hp.pow_dvd_iff_le_factorization (k := 2) hn).mpr h
  omega

theorem forced_dvd {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h : p ∈ n.primeFactors) (hq : Nat.Prime q) (h2 : ¬q ∣ 2)
    (hd : q ∣ p ^ n.factorization p + 1) : q ∣ n := by
  have hprod := Finset.dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) h
  rw [prod_eq_two_mul hn, add_comm] at hprod
  exact (hq.coprime_iff_not_dvd.mpr h2).dvd_of_dvd_mul_left (hd.trans hprod)

/-- A prime q cannot occur in two unitary factors if q² does not divide n. -/
theorem saturated {n p b q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hb : b ∈ n.primeFactors) (hne : p ≠ b)
    (hq : Nat.Prime q) (h2 : ¬q ∣ 2) (hs : ¬q ^ 2 ∣ n)
    (hd : q ∣ b ^ n.factorization b + 1) :
    ¬q ∣ p ^ n.factorization p + 1 := by
  intro h
  have hsub : ({p, b} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hp
    · exact hb
  have hprod := Finset.prod_dvd_prod_of_subset _ _ (fun x => 1 + x ^ n.factorization x) hsub
  rw [prod_eq_two_mul hn, Finset.prod_insert (by simpa using hne), Finset.prod_singleton,
      add_comm 1, add_comm 1] at hprod
  apply hs
  apply ((hq.coprime_iff_not_dvd.mpr h2).pow_left 2).dvd_of_dvd_mul_left
  rw [sq]
  exact (mul_dvd_mul h hd).trans hprod

theorem force_double {p e d q : ℕ} (hd : d ∣ e)
    (hq : q ∣ p ^ d + 1) (hex : ¬q ∣ p ^ e + 1) : 2*d ∣ e := by
  obtain ⟨t,rfl⟩ := hd
  rcases Nat.even_or_odd t with ht | ht
  · obtain ⟨j,hj⟩ := ht
    exact ⟨j,by rw [hj]; ring⟩
  · have h := ht.nat_add_dvd_pow_add_pow (p ^ d) 1
    rw [one_pow, ← pow_mul] at h
    exact (hex (hq.trans h)).elim

/-- Both prime factors of F₇ occur to high multiplicity. The small-prime
spectrum and the already used factors 3,5,7 are enough for this. -/
theorem layers {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 256 = 128)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n)
    (hs : ∀ z : ℕ, z.Prime → z ≠ 2 → z < 2100 → ¬z ^ 2 ∣ n)
    (hl : ∀ z : ℕ, z.Prime → z ∣ n → z < 1899 →
      z = 2 ∨ z = 3 ∨ z = 5 ∨ z = 7 ∨ z = 19 ∨ z = 31 ∨ z = 223 ∨ z = 991 ∨ z = 1783) :
    59649589127497217 ∈ n.primeFactors ∧ 16 ∣ n.factorization 59649589127497217 ∧
    5704689200685129054721 ∈ n.primeFactors ∧ 8 ∣ n.factorization 5704689200685129054721 := by
  have h0 := hn.2.ne'
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, dvd_of_one_le_padicValNat (by omega), h0⟩
  have hF : 2 ^ 128 + 1 ∣ 2 ^ n.factorization 2 + 1 := by
    rw [Nat.factorization_def _ Nat.prime_two]
    have e : padicValNat 2 n = 128 * (2 * (padicValNat 2 n / 256) + 1) := by omega
    conv_rhs => rw [e]
    exact odd_mult ⟨_, rfl⟩
  have hp : 59649589127497217 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨prime_59649589127497217, forced_dvd hn h2 prime_59649589127497217 (by norm_num) (dvd_F7.trans hF), h0⟩
  have hq : 5704689200685129054721 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨prime_5704689200685129054721, forced_dvd hn h2 prime_5704689200685129054721 (by norm_num)
      (dvd_trans (by decide +kernel) hF), h0⟩
  have h3x : ¬3 ∣ 59649589127497217 ^ n.factorization 59649589127497217 + 1 := by
    refine saturated (b := 5) hn hp
      (Nat.mem_primeFactors.mpr ⟨by norm_num, h5, h0⟩) (by norm_num)
      (by norm_num) (by norm_num) (hs 3 (by norm_num) (by norm_num) (by norm_num)) ?_
    rw [simple_exp h0 (by norm_num) h5 (hs 5 (by norm_num) (by norm_num) (by norm_num))]
    norm_num
  have h5x : ¬5 ∣ 59649589127497217 ^ n.factorization 59649589127497217 + 1 := by
    refine saturated (b := 19) hn hp
      (Nat.mem_primeFactors.mpr ⟨by norm_num, h19, h0⟩) (by norm_num)
      (by norm_num) (by norm_num) (hs 5 (by norm_num) (by norm_num) (by norm_num)) ?_
    rw [simple_exp h0 (by norm_num) h19 (hs 19 (by norm_num) (by norm_num) (by norm_num))]
    norm_num
  have h7x : ¬7 ∣ 5704689200685129054721 ^ n.factorization 5704689200685129054721 + 1 := by
    refine saturated (b := 223) hn hq
      (Nat.mem_primeFactors.mpr ⟨by norm_num, h223, h0⟩) (by norm_num)
      (by norm_num) (by norm_num) (hs 7 (by norm_num) (by norm_num) (by norm_num)) ?_
    rw [simple_exp h0 (by norm_num) h223 (hs 223 (by norm_num) (by norm_num) (by norm_num))]
    norm_num
  have h97x : ¬97 ∣ 59649589127497217 ^ n.factorization 59649589127497217 + 1 := by
    intro hd
    have := hl 97 (by norm_num) (forced_dvd hn hp (by norm_num) (by norm_num) hd) (by norm_num)
    omega
  have h113x : ¬113 ∣ 59649589127497217 ^ n.factorization 59649589127497217 + 1 := by
    intro hd
    have := hl 113 (by norm_num) (forced_dvd hn hp (by norm_num) (by norm_num) hd) (by norm_num)
    omega
  have h277x : ¬277 ∣ 5704689200685129054721 ^ n.factorization 5704689200685129054721 + 1 := by
    intro hd
    have := hl 277 (by norm_num) (forced_dvd hn hq (by norm_num) (by norm_num) hd) (by norm_num)
    omega
  have h17x : ¬17 ∣ 5704689200685129054721 ^ n.factorization 5704689200685129054721 + 1 := by
    intro hd
    have := hl 17 (by norm_num) (forced_dvd hn hq (by norm_num) (by norm_num) hd) (by norm_num)
    omega
  have hP2 := force_double (one_dvd _) (by decide +kernel) h3x
  have hP4 := force_double hP2 (by decide +kernel) h5x
  have hP8 := force_double hP4 (by decide +kernel) h97x
  have hP16 := force_double hP8 (by decide +kernel) h113x
  have hQ2 := force_double (one_dvd _) (by decide +kernel) h7x
  have hQ4 := force_double hQ2 (by decide +kernel) h277x
  have hQ8 := force_double hQ4 (by decide +kernel) h17x
  exact ⟨hp, hP16, hq, hQ8⟩

/- Write r = 256t+1. Only the residue of the odd multiplier mod 2t
matters, by Fermat. This short sieve also tracks the multiplier at 7681. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem short_sieve :
    ∀ t ∈ List.range 60, 1 ≤ t →
      ∀ j ∈ List.range (2*t), j % 2 = 1 →
        (2 ^ (128*j) + 1) % (256*t+1) = 0 →
        (256*t+1 = 7681 ∧ j % 30 = 15) ∨ 256*t+1 = 10753 := by
  have hv : (List.range 60).all (fun t =>
      (List.range (2*t)).all (fun j =>
        (j % 2 == 0) || (((2 ^ 128 : ℕ) ^ j + 1) % (256*t+1) != 0) ||
        ((t == 30) && (j % 30 == 15)) || (t == 42))) = true := by
    decide +kernel
  intro t ht _ j hj hod hmod
  rw [pow_mul] at hmod
  have h := List.all_eq_true.mp (List.all_eq_true.mp hv t ht) j hj
  simp only [hod, hmod, beq_iff_eq, bne_iff_ne, Bool.or_eq_true, Bool.and_eq_true] at h
  omega

theorem short_order {r a : ℕ} (hr : Nat.Prime r)
    (hd : 256 ∣ r-1) (hrb : r < 15361)
    (ha : a % 256 = 128) (hrd : r ∣ 2 ^ a + 1) :
    (r = 7681 ∧ 23569921 ∣ 2 ^ a + 1) ∨ r = 10753 := by
  obtain ⟨t,ht⟩ := hd
  have hr2 := hr.two_le
  have heq : r = 256*t+1 := by omega
  have ht1 : 1 ≤ t := by omega
  let k := 2*(a/256)+1
  have hak : a = 128*k := by unfold k; omega
  let j := k % (2*t)
  have hj : j < 2*t := Nat.mod_lt _ (by omega)
  have hk : k = j + 2*t * (k / (2*t)) := (Nat.mod_add_div _ _).symm
  have hjodd : j % 2 = 1 := by
    rw [show 2*t * (k / (2*t)) = 2*(t*(k / (2*t))) by ring] at hk
    have : k % 2 = 1 := by unfold k; omega
    omega
  have hx : r ∣ 2 ^ (128*j) + 1 := by
    have : Fact r.Prime := ⟨hr⟩
    have hne : (2 : ZMod r) ≠ 0 := by
      intro h
      have h' : r ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using h)
      have := Nat.le_of_dvd (by norm_num) h'
      omega
    have hpow : (2 : ZMod r) ^ (r-1) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (ZMod.orderOf_dvd_card_sub_one hne)
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hrd
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast at h ⊢
    have e : a = 128*j+(r-1)*(k / (2*t)) := by
      rw [ht]
      linear_combination (norm := ring) hak + 128 * hk
    rwa [e, pow_add, pow_mul _ (r-1), hpow, one_pow, mul_one] at h
  have h := short_sieve t (List.mem_range.mpr (by omega)) ht1
    j (List.mem_range.mpr hj) hjodd (Nat.mod_eq_zero_of_dvd (heq ▸ hx))
  rcases h with ⟨h,hj'⟩ | h
  · left
    refine ⟨by omega, ?_⟩
    have et : t = 30 := by omega
    rw [et] at hk
    have hk' : k % 30 = 15 := by omega
    have ha' : a = 1920 * (2*(k/30)+1) := by omega
    rw [ha']
    exact dvd_trans (show 23569921 ∣ 2^1920+1 by decide +kernel) (odd_mult ⟨_,rfl⟩)
  · right
    omega

theorem small_singleton {r : ℕ} (hb : r < 250100)
    (h : (1621 : ℚ) / 1620 < ∏ z ∈ ({r, 59649589127497217, 5704689200685129054721} : Finset ℕ),
      (1 + 5 / (z : ℚ))) : r < 8101 := by
  have hr : r ∉ ({59649589127497217, 5704689200685129054721} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [Finset.prod_insert hr, Finset.prod_insert (by decide), Finset.prod_singleton] at h
  by_contra! h₁
  have hr' : (8101 : ℚ) ≤ (r : ℚ) := by exact_mod_cast h₁
  have hle : (5 : ℚ) / (r : ℚ) ≤ 5 / 8101 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr'
  norm_num at h
  linarith

theorem prime_23569921 : Nat.Prime 23569921 := by
  refine lucas_primality 23569921 (13 : ZMod 23569921) ?_ (fun q hq hd => ?_)
  · rw [show 23569921 - 1 = 23569920 from by norm_num]
    reduce_mod_char
  · have e : 23569921 - 1 = [2 ^ 9, 3 ^ 3, 5 ^ 1, 11 ^ 1, 31 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (23569921 - 1) / 2 = 11784960 from by norm_num]
      have h2 : (13 : ZMod 23569921) ^ 11784960 =
          ((23569920 : ℕ) : ZMod 23569921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (23569921 - 1) / 3 = 7856640 from by norm_num]
      have h2 : (13 : ZMod 23569921) ^ 7856640 =
          ((4305583 : ℕ) : ZMod 23569921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (23569921 - 1) / 5 = 4713984 from by norm_num]
      have h2 : (13 : ZMod 23569921) ^ 4713984 =
          ((12382023 : ℕ) : ZMod 23569921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (23569921 - 1) / 11 = 2142720 from by norm_num]
      have h2 : (13 : ZMod 23569921) ^ 2142720 =
          ((16836833 : ℕ) : ZMod 23569921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (23569921 - 1) / 31 = 760320 from by norm_num]
      have h2 : (13 : ZMod 23569921) ^ 760320 =
          ((22929641 : ℕ) : ZMod 23569921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- The witness 7681 forces an independent fourth repeated prime. -/
theorem extra {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h : 23569921 ∣ 2 ^ padicValNat 2 n + 1)
    (ha : padicValNat 2 n % 256 = 128) (h17 : ¬17 ∣ n) :
    23569921 ^ 2 ∣ n := by
  have h0 := hn.2.ne'
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, dvd_of_one_le_padicValNat (by omega), h0⟩
  rw [← Nat.factorization_def n Nat.prime_two] at h
  have hd := forced_dvd hn h2 prime_23569921 (by norm_num) h
  by_contra hs
  apply h17
  apply forced_dvd hn (Nat.mem_primeFactors.mpr ⟨prime_23569921,hd,h0⟩)
    (by norm_num) (by norm_num)
  rw [simple_exp h0 prime_23569921 hd hs]
  norm_num

theorem last_exp {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hd : 10753 ∣ n) (h19 : 19 ∣ n) (hs : ¬19^2 ∣ n)
    (h5 : ¬5^2 ∣ n) (h17 : ¬17 ∣ n) (h283 : ¬283 ∣ n) :
    8 ∣ n.factorization 10753 := by
  have h0 := hn.2.ne'
  have hr : 10753 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,hd,h0⟩
  have he : ¬5 ∣ 10753 ^ n.factorization 10753 + 1 := by
    refine saturated (b := 19) hn hr
      (Nat.mem_primeFactors.mpr ⟨by norm_num,h19,h0⟩) (by norm_num)
      (by norm_num) (by norm_num) h5 ?_
    rw [simple_exp h0 (by norm_num) h19 hs]
    norm_num
  have h2 := force_double (e := n.factorization 10753) (p := 10753) (q := 283)
    (one_dvd _) (by decide +kernel)
    (fun h => h283 (forced_dvd hn hr (by norm_num) (by norm_num) h))
  have h4 := force_double h2 (by decide +kernel) he
  exact force_double (p := 10753) (q := 17) h4 (by decide +kernel)
    (fun h => h17 (forced_dvd hn hr (by norm_num) (by norm_num) h))


-- Adapted from T19a, node_pair_out, node_pair_in, and sumD_eta.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/af00cd95ee029e9b52105966d6b22782d757e521/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.lean
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16

theorem T19f {p : ℕ} (hp : p.Prime) (hd : 19 ∣ p + 1) (hsq : ¬ 19 * 19 ∣ p + 1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 19 ∨ 1783 ≤ r)
    (h152 : 152 ≤ p) (h607 : p ≠ 607) : 67751 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hd
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1
    rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 11 := by
      generalize 2 ^ e = t at hj
      norm_num
      omega
    have he : e < 11 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    obtain rfl : p = 2 * 19 * 2 ^ e - 1 := by omega
    clear hj hd hsq hgap hlt hp2 hmo he0 hlt2
    interval_cases e <;> revert hp h152 h607 <;> norm_num
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 19 * 2 ^ e * k, by rw [hj]; ring⟩
    have hrk : r ≤ 2 ^ e * (r * k) :=
      le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0)
    rcases hgap r hr hr2 hrp with h | h
    · subst h
      exact hsq ⟨2 * 2 ^ e * k, by rw [hj]; ring⟩
    · generalize 2 ^ e * (r * k) = t at hj hrk
      omega

theorem T19tight {p : ℕ} (hp : p.Prime) (hd : 19 ∣ p + 1) (hsq : ¬ 19 * 19 ∣ p + 1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 19 ∨ r = 1783 ∨ 7927 ≤ r)
    (h152 : 152 ≤ p) (h607 : p ≠ 607) : 299999 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hd
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1
    rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 13 := by
      generalize 2 ^ e = t at hj
      norm_num
      omega
    have he : e < 13 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    obtain rfl : p = 2 * 19 * 2 ^ e - 1 := by omega
    clear hj hd hsq hgap hlt hp2 hmo he0 hlt2
    interval_cases e <;> revert hp h152 h607 <;> norm_num
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 19 * 2 ^ e * k, by rw [hj]; ring⟩
    have hrk : r ≤ 2 ^ e * (r * k) :=
      le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0)
    rcases hgap r hr hr2 hrp with h | h | h
    · subst h
      exact hsq ⟨2 * 2 ^ e * k, by rw [hj]; ring⟩
    · subst h
      have ht1 : 1 ≤ 2 ^ e * k := Nat.mul_le_mul he0 hk
      have hj' : p + 1 = 2 * 19 * 1783 * (2 ^ e * k) := by rw [hj]; ring
      generalize 2 ^ e * k = t at hj' ht1
      have ht : t < 5 := by omega
      obtain rfl : p = 2 * 19 * 1783 * t - 1 := by omega
      clear * - hp ht ht1
      interval_cases t <;> revert hp <;> norm_num
    · generalize 2 ^ e * (r * k) = t at hj hrk
      omega

theorem lifted_pair_in {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ 1 / 6050)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h7927 : 7927 ∈ P) (h7927N : 7927 ∉ N)
    (hg : ∀ p ∈ P, p < 1783 → p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 991)
    (hN7 : ∀ z ∈ N, 7927 ≤ z) (h607 : 607 ∉ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  have T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783 := fun p hp hd =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1783 h1783 hd (by norm_num)
  have T991p : ∀ p ∈ P, 991 ∣ p + 1 → p = 7927 := fun p hp hd =>
    S2 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 7927 h7927 hd (by norm_num)
  have small : ∀ p ∈ P, 1783 < p → p ≠ 7927 → ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 →
      r = 19 ∨ 1783 ≤ r := by
    intro p hp hgt hp7 r hr hr2 hrd
    by_cases hh : r < 1783
    · have hrN : r ∉ N := big_notMem hNb (by omega)
      have hrp := S1 r hr hr2 hrN p hp hrd
      rcases hg r hrp hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · have := T3 p hp hrd
        omega
      · have := T5 p hp hrd
        omega
      · have := T7 p hp hrd
        omega
      · exact Or.inl rfl
      · have := T31 p hp hrd
        omega
      · have := T223 p hp hrd
        omega
      · exact (hp7 (T991p p hp hrd)).elim
    · right
      omega
  have gap : ∀ p ∈ P, 1783 < p → 7927 ≤ p := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hp hgt
      by_contra! hlt
      have hpp := (hP p hp).1
      have hne := (hP p hp).2
      have hs' := small p hp hgt (by omega)
      have h19 : ¬ 19 ∣ p+1 := by
        intro hd
        have := T19f hpp hd
          (S4b 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
          hs' (by omega) (by omega)
        omega
      have h1783' : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → 1783 ≤ r := by
        intro r hr hr2 hd
        exact (hs' r hr hr2 hd).resolve_left (fun h => h19 (h ▸ hd))
      obtain ⟨e,u,ho,hpu⟩ := split_odd hpp hne (c := 1) (by norm_num) (one_dvd _)
      by_cases hu : u = 1
      · rw [hu, mul_one, mul_one, mul_comm, ← pow_succ] at hpu
        have := mersenne_small hpp hpu (by omega)
        omega
      obtain ⟨r,k,hr,hr2,huk,_⟩ := odd_prime_factor ho hu
      have hd : r ∣ p+1 := by rw [hpu,huk]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _
      have hlow := h1783' r hr hr2 hd
      rcases eq_or_lt_of_le hlow with h|h
      · subst r
        have := T1783w hpp hd
          (S4b 1783 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp) h1783'
        omega
      have hh := two_mul_le hr hr2 hpp hne hd
      have hrN : r ∉ N := fun h => by have := hN7 r h; omega
      have := ih r (by omega) (S1 r hr hr2 hrN p hp hd) h
      omega
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (300000 / 299998))) else
      if p = 5 then 6 / 5 * (20 / 19 * (300000 / 299998)) else
      if p = 19 then 20 / 19 * (300000 / 299998) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228222)) else
      if p = 1783 then 1784 / 1783 * (228224 / 228222) else
      if p = 31 then 32 / 31 * (992 / 991 * (7928 / 7927 * (1014656 / 1014654))) else
      if p = 991 then 992 / 991 * (7928 / 7927 * (1014656 / 1014654)) else
      if p = 7927 then 7928 / 7927 * (1014656 / 1014654) else
      if p = 8191 then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (300000 / 299998))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (300000 / 299998)) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (300000 / 299998) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228222)) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228222) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * (7928 / 7927 * (1014656 / 1014654))) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * (7928 / 7927 * (1014656 / 1014654)) := by rw [hβ]; norm_num
  have b7927 : β 7927 = 7928 / 7927 * (1014656 / 1014654) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 7927 → c ≠ 8191 → c ≠ 16381 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e7927, if_neg e8191, if_neg e16381, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num
    by_cases e7927 : p = 7927
    · subst e7927; rw [b7927]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine masterU hP hN hK hKr hNb (1 / 6050) (by norm_num) hD E hm T3 β hB ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge : 299999 ≤ p := T19tight (hP p hp).1 hd
        (S4b 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          by_cases hrN : r ∈ N
          · exact Or.inr (Or.inr (hN7 r hrN))
          have hrp := S1 r hr hr2 hrN p hp hrd
          have hp7 : p ≠ 7927 := by rintro rfl; norm_num at hd
          have hgt : 1783 < p := by
            by_contra! h
            rcases eq_or_lt_of_le h with h|h
            · subst p
              norm_num at hd
            rcases hg p hp h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at hd
          rcases small p hp hgt hp7 r hr hr2 hrd with h|h
          · exact Or.inl h
          · rcases eq_or_lt_of_le h with e|e
            · exact Or.inr (Or.inl e.symm)
            · exact Or.inr (Or.inr (gap r hrp e)))
        (by
          by_contra hlt
          rcases hs p hp (by omega) with rfl | rfl | rfl | rfl | rfl <;> norm_num at hd)
        (fun h => h607 (h ▸ hp))
      rw [b19]
      exact step_ge (t := 299999) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [b223, b1783]; norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have hge : 228223 ≤ p := T1783w (hP p hp).1 hd
        (S4b 1783 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
      rw [b1783]
      exact step_ge (t := 228223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [b31, b991]; norm_num
    by_cases e991 : c = 991
    · subst e991
      obtain rfl : p = 7927 := T991p p hp hd
      rw [b991, b7927]; norm_num
    by_cases e7927 : c = 7927
    · subst e7927
      have hge : 1014655 ≤ p := T7927w (hP p hp).1 hd
        (S4b 7927 (by norm_num) (by norm_num) h7927N p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then hN7 r hrN else hmin r hr hr2 hrN hrd)
      rw [b7927]
      exact step_ge (t := 1014655) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; norm_num
  · rw [b3, b7, b31, b127, b8191]; norm_num

theorem lifted_pair_out {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ 1 / 6050)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h607 : 607 ∉ P) (h7927 : 7927 ∉ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  have T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783 := fun p hp hd =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1783 h1783 hd (by norm_num)
  have hA : ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact h223
    · exact h991
    · exact h1783
  have gap : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → 920 ≤ q := by
    intro q hq e3 e5 e7 e19 e31 e223
    by_cases e991 : q = 991
    · omega
    by_cases e1783 : q = 1783
    · omega
    have hqA : q ∉ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ), (p + 1) = 48711975567360 := by decide
    have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ), p = 24368817447555 := by decide
    rw [e1, e2] at h
    omega
  -- an odd prime factor r of p + 1 (p ∈ P): either r ∈ N (so r ≥ 2100) or r ∈ P
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      2100 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ 920 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hNb r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3
      · exact Or.inl e3
      by_cases e5 : r = 5
      · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7
      · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19
      · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (gap r hrP e3 e5 e7 e19 e31 e223))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (34960 / 34958))) else
      if p = 5 then 6 / 5 * (20 / 19 * (34960 / 34958)) else
      if p = 19 then 20 / 19 * (34960 / 34958) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228222)) else
      if p = 1783 then 1784 / 1783 * (228224 / 228222) else
      if p = 31 then 32 / 31 * (992 / 991 * (126848 / 126846)) else
      if p = 991 then 992 / 991 * (126848 / 126846) else
      if p = 8191 then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (34960 / 34958))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (34960 / 34958)) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (34960 / 34958) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228222)) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228222) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * (126848 / 126846)) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * (126848 / 126846) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 8191 → c ≠ 16381 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e8191, if_neg e16381, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine masterU hP hN hK hKr hNb (1 / 6050) (by norm_num) hD E hm T3 β hB ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge : 34959 ≤ p := T19a (hP p hp).1 hd
        (S4b 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have h19r := hmin r hr hr2 hrN hrd
            rcases h with h | h | h | h | h | h | h
            · omega
            · omega
            · omega
            · exact Or.inl h
            · exfalso
              subst h
              have e991 : p = 991 := T31 p hp hrd
              subst e991
              norm_num at hd
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h))
        (by
          by_contra hlt
          rcases hs p hp (by omega) with rfl | rfl | rfl | rfl | rfl <;> norm_num at hd)
        (fun h => h607 (h ▸ hp))
      rw [b19]
      exact step_ge (t := 34959) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [b223, b1783]; norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have hge : 228223 ≤ p := T1783w (hP p hp).1 hd
        (S4b 1783 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
      rw [b1783]
      exact step_ge (t := 228223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [b31, b991]; norm_num
    by_cases e991 : c = 991
    · subst e991
      have hge : 126847 ≤ p := T991c (hP p hp).1 hd
        (S4b 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
        (fun h => h7927 (h ▸ hp))
      rw [b991]
      exact step_ge (t := 126847) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; norm_num
  · rw [b3, b7, b31, b127, b8191]; norm_num


theorem sumD_f {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 2622 ≤ z)
    (hY5 : ∏ z ∈ N, (1 + 5 / (z : ℚ)) ≤ 1621 / 1620) (U : Finset ℕ)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) :
    ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ 4 / 3 * (7866 / 7862) * (1 / 5 * (2622 / 2621) * (1 / 1620)) := by
  have hUge : ∀ u ∈ U, 2622 ≤ u := fun u hu' => by
    obtain ⟨h0, h1, hr⟩ := hU u hu'
    have hmem := hr _ (Nat.minFac_prime h1) (Nat.minFac_dvd u)
    have := (hN _ hmem).2
    have := Nat.minFac_le (Nat.pos_of_ne_zero h0)
    omega
  have hstep : ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
      ∑ u ∈ U, 4 / 3 * (7866 / 7862) * (1 / (u : ℚ)) := by
    refine Finset.sum_le_sum fun u hu' => ?_
    have h := xw_le (c := 2622) (by norm_num) (hUge u hu')
    norm_num at h ⊢
    exact h
  rw [← Finset.mul_sum] at hstep
  have hσ : ∑ u ∈ U, 1 / (u : ℚ) ≤ 1 / 5 * (2622 / 2621) * (1 / 1620) := by
    have h1U : 1 ∉ U := fun h => (hU 1 h).2.1 rfl
    have hs := smooth_recip N (fun z hz => (hN z hz).1) (insert 1 U) (fun u hu' => by
        rcases Finset.mem_insert.mp hu' with rfl | hu'
        · exact ⟨one_ne_zero, fun r hr hd => absurd (Nat.le_of_dvd one_pos hd) (by
            have := hr.two_le
            omega)⟩
        · obtain ⟨h0, _, hr⟩ := hU u hu'
          exact ⟨h0, hr⟩)
    rw [Finset.sum_insert h1U] at hs
    have hprod : ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) ≤
        ∏ z ∈ N, (1 + 1 / 5 * (2622 / 2621) * (5 / (z : ℚ))) := by
      refine Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)
      · have : (2622 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
        exact div_nonneg (by linarith) (by linarith)
      · have h : (2622 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
        have e : (1 : ℚ) / 5 * (2622 / 2621) * (5 / (z : ℚ)) = 2622 / (2621 * (z : ℚ)) := by
          field_simp
        rw [e, div_le_iff₀ (by linarith)]
        have : (1 + 2622 / (2621 * (z : ℚ))) * ((z : ℚ) - 1) = (z : ℚ) - 1 + 2622 / 2621 -
            2622 / (2621 * (z : ℚ)) := by
          field_simp
          ring
        rw [this]
        have : 2622 / (2621 * (z : ℚ)) ≤ 1 / 2621 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith
    have hL2 := prod_one_add_mul_le N (fun z => 5 / (z : ℚ)) (1 / 5 * (2622 / 2621))
      (by norm_num) (by norm_num)
      (fun z hz => by
        have : (2622 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
        positivity)
    simp only [Nat.cast_one, div_one] at hs
    have hfin := hs.trans (hprod.trans hL2)
    have h0 : (0 : ℚ) ≤ 1 / 5 * (2622 / 2621) := by norm_num
    nlinarith [mul_le_mul_of_nonneg_left (show ∏ z ∈ N, (1 + 5 / (z : ℚ)) - 1 ≤ 1621 / 1620 - 1 by
      linarith) h0]
  refine hstep.trans ?_
  have h0 : (0 : ℚ) ≤ 4 / 3 * (7866 / 7862) := by norm_num
  have := mul_le_mul_of_nonneg_left hσ h0
  linarith


theorem ge_8100 {N : Finset ℕ} (hN0 : ∀ z ∈ N, z ≠ 0)
    (hY5 : ∏ z ∈ N, (1 + 5 / (z : ℚ)) ≤ 1621 / 1620) : ∀ z ∈ N, 8100 ≤ z := by
  intro z hz
  have h1 : ∏ w ∈ ({z} : Finset ℕ), (1 + 5 / (w : ℚ)) ≤ ∏ w ∈ N, (1 + 5 / (w : ℚ)) :=
    Finset.prod_le_prod_of_subset_of_one_le (Finset.singleton_subset_iff.mpr hz)
      (fun w _ => by positivity)
      (fun w _ _ => by
        have : (0 : ℚ) ≤ 5 / (w : ℚ) := by positivity
        linarith)
  rw [Finset.prod_singleton] at h1
  by_contra hlt
  have hz' : (z : ℚ) ≤ 8099 := by exact_mod_cast (by omega : z ≤ 8099)
  have hz0 : z ≠ 0 := hN0 z hz
  have hzpos : (0 : ℚ) < z := by exact_mod_cast Nat.pos_of_ne_zero hz0
  have : (5 : ℚ) / 8099 ≤ 5 / (z : ℚ) := div_le_div_of_nonneg_left (by norm_num) hzpos hz'
  linarith


theorem thick {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (hl : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) (ha : 20 ≤ padicValNat 2 n) :
    1621 / 1620 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) := by
  by_contra! hthin
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by decide) ha)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  have hY := adm_hY hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100) := hKr0.trans (kk_bound subset_rfl hNb hY)
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have mem : ∀ q, q.Prime → q ∣ n → q < 2100 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn, big_notMem hNb hlt⟩
  have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)

  have m991 := mem 991 (by norm_num) h991 (by norm_num) (by norm_num)
  have m1783 := mem 1783 (by norm_num) h1783 (by norm_num) (by norm_num)
  have h8100 := ge_8100 (N := S) (fun z hz => (hNS z hz).1.ne_zero) hthin
  have hs : ∀ p ∈ P, p < 152 → p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 := by
    intro p hp hp'
    obtain ⟨hpp,hp2,hpn,_⟩ := (hmem p).mp hp
    have hh := hl p hpp hpn (lt_trans hp' (by decide))
    clear * - hh hp2 hp'
    omega
  have hg : ∀ p ∈ P, p < 1783 → p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 991 := by
    intro p hp hp'
    obtain ⟨hpp,hp2,hpn,_⟩ := (hmem p).mp hp
    have hh := hl p hpp hpn (lt_trans hp' (by decide))
    clear * - hh hp2 hp'
    omega
  have h607 : 607 ∉ P := by
    intro h'
    have := hg 607 h' (by norm_num)
    norm_num at this
  have hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ 1 / 6050 := by
    intro U hU
    refine (sumD_f (N := S) (fun z hz => ⟨(hNS z hz).1, le_trans (by norm_num) (h8100 z hz)⟩)
      hthin U hU).trans (by norm_num)
  by_cases hp : 7927 ∈ P
  · exact lifted_pair_in hP hNS hK hKr hNb hD E ha T3 T5 hs m223 m991 m1783 hp
      ((hmem _).mp hp).2.2.2 hg (fun z hz => le_trans (by norm_num) (h8100 z hz)) h607
  · exact lifted_pair_out hP hNS hK hKr hKK1 hNb hD E ha T3 T5 hs m3 m5 m7 m19 m31
      m223 m991 m1783 h607 hp

-- Refined product comparison adapted from card_le_twenty.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/af00cd95ee029e9b52105966d6b22782d757e521/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.lean

private theorem compare_prod (s : Finset ℕ) (t : ℕ → ℚ)
    (ht : ∀ i, 0 ≤ t i) :
    1 + ∑ i ∈ s, t i ≤ ∏ i ∈ s, (1 + t i) ∧
    (∏ i ∈ s, (1 + t i)) - 1 ≤ (∏ i ∈ s, (1 + t i)) * ∑ i ∈ s, t i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hs : 0 ≤ ∑ i ∈ s, t i := Finset.sum_nonneg fun i _ => ht i
    have hp : 1 ≤ ∏ i ∈ s, (1 + t i) := by linarith [ih.1]
    have h₁ := mul_nonneg (ht a) (sub_nonneg.mpr hp)
    have h₂ := mul_nonneg (mul_nonneg (ht a) (by linarith : 0 ≤ ∏ i ∈ s, (1 + t i)))
      (add_nonneg (ht a) hs)
    constructor <;> nlinarith [ih.1, ih.2]

theorem card_le_twelve (S : Finset ℕ)
    (hadm : ∀ z ∈ S, S.card + 3 ≤ z)
    (hupper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hthick : 1621 / 1620 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) : S.card ≤ 12 := by
  by_contra! hc
  have hcard : (13 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hc
  have hsmall := (compare_prod S (fun z => 16 / (z : ℚ)) (by intros; positivity)).1
  have hlarge := (compare_prod S (fun z => 5 / (z : ℚ)) (by intros; positivity)).2
  have hcompare : ∏ z ∈ S, (1 + 16 / (z : ℚ)) ≤
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
    apply Finset.prod_le_prod (fun z _ => by positivity)
    intro z hz
    have hz' : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast hadm z hz
    have hpos : 0 < (z : ℚ) := by linarith
    have hd : 0 < (z : ℚ) - 2 - (S.card : ℚ) := by linarith
    apply (le_div_iff₀ hd).mpr
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hcard) hpos.le]
  have hsum : (∑ z ∈ S, 16 / (z : ℚ)) = (16 / 5) * ∑ z ∈ S, 5 / (z : ℚ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    ring
  rw [hsum] at hsmall
  have hb : (∑ z ∈ S, 5 / (z : ℚ)) ≤ 5 / 8388 := by
    linarith [hsmall.trans (hcompare.trans hupper)]
  have hp : 0 ≤ ∏ z ∈ S, (1 + 5 / (z : ℚ)) := by linarith
  nlinarith [mul_nonneg hp (sub_nonneg.mpr hb)]

theorem second_prime {S : Finset ℕ} {r : ℕ} (hr : r ∈ S) (hb : 15361 ≤ r)
    (hc : S.card ≤ 12) (hy : 1621 / 1620 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) :
    ∃ z ∈ S, z ≠ r ∧ z < 190000 := by
  by_contra! h
  have hcard : ((S.erase r).card : ℚ) ≤ 11 := by
    exact_mod_cast (show (S.erase r).card ≤ 11 by rw [Finset.card_erase_of_mem hr]; omega)
  have ht : (∑ z ∈ S.erase r, 5 / (z : ℚ)) ≤ 11 * (5 / 190000) := calc
    _ ≤ ∑ _z ∈ S.erase r, (5 / 190000 : ℚ) := by
      refine Finset.sum_le_sum fun z hz => ?_
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hz
      have hh : (190000 : ℚ) ≤ z := by exact_mod_cast h z hm hne
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hh
    _ ≤ _ := by rw [Finset.sum_const, nsmul_eq_mul]; gcongr
  have hr' : (5 : ℚ) / r ≤ 5 / 15361 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hb)
  have hsum : (∑ z ∈ S, 5 / (z : ℚ)) ≤ 5 / 8105 := by
    rw [← Finset.add_sum_erase _ _ hr]
    linarith
  have hlarge := (compare_prod S (fun z => 5 / (z : ℚ)) (by intros; positivity)).2
  have hp : 0 ≤ ∏ z ∈ S, (1 + 5 / (z : ℚ)) := by linarith
  nlinarith [mul_nonneg hp (sub_nonneg.mpr hsum)]


/-- The first witness forces 23569921 as a fourth repeated prime. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    1621 / 1620 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    4 ≤ S.card → S.card ≤ 11 → 7681 ∈ S →
    7681 ∣ 2 ^ padicValNat 2 n + 1 → 7681 % 32 = 1 → ¬ 16384 ∣ padicValNat 2 n →
    (∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z) →
    128 ∣ padicValNat 2 n →
    2 ^ ((padicValNat 2 n).factorization 2 + 1) ∣ 7681 - 1 → 256 ∣ 7681 - 1 →
    padicValNat 2 n % 256 = 128 → 59649589127497217 ^ 2 ∣ n →
    59649589127497217 ∈ S → 5704689200685129054721 ∈ S →
    16 ∣ n.factorization 59649589127497217 → 8 ∣ n.factorization 5704689200685129054721 →
    23569921 ∈ S → padicValNat 2 n ≤ A

/-- The second small witness must occur with exponent divisible by eight. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    1621 / 1620 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    4 ≤ S.card → S.card ≤ 12 → 10753 ∈ S →
    10753 ∣ 2 ^ padicValNat 2 n + 1 → 10753 % 32 = 1 → ¬ 16384 ∣ padicValNat 2 n →
    (∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z) →
    128 ∣ padicValNat 2 n →
    2 ^ ((padicValNat 2 n).factorization 2 + 1) ∣ 10753 - 1 → 256 ∣ 10753 - 1 →
    padicValNat 2 n % 256 = 128 → 59649589127497217 ^ 2 ∣ n →
    59649589127497217 ∈ S → 5704689200685129054721 ∈ S →
    16 ∣ n.factorization 59649589127497217 → 8 ∣ n.factorization 5704689200685129054721 →
    8 ∣ n.factorization 10753 → padicValNat 2 n ≤ A

/-- Every remaining witness requires a second small repeated odd prime. -/
def H3 : Prop :=
  ∀ r : ℕ, r < 250100 → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    1621 / 1620 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    4 ≤ S.card → S.card ≤ 12 → r ∈ S →
    r ∣ 2 ^ padicValNat 2 n + 1 → r % 32 = 1 → ¬ 16384 ∣ padicValNat 2 n →
    (∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z) →
    128 ∣ padicValNat 2 n →
    2 ^ ((padicValNat 2 n).factorization 2 + 1) ∣ r - 1 → 256 ∣ r - 1 →
    padicValNat 2 n % 256 = 128 → 59649589127497217 ^ 2 ∣ n →
    59649589127497217 ∈ S → 5704689200685129054721 ∈ S →
    16 ∣ n.factorization 59649589127497217 → 8 ∣ n.factorization 5704689200685129054721 →
    15361 ≤ r → (∃ z ∈ S, z ≠ r ∧ z < 190000) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H3_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ hC r hr
  obtain ⟨C,hC⟩ := hC r hr
  refine ⟨max (max A B) C, ?_⟩
  intro n hn hns S hS hs hu h4 h3 h5 h7 h19 hres h16 h64 h31 hl h223 h991 h1783
    h48 _hy _hc hrs hd hr32 h16384 hlow h128 hfac h256 ha hP
  have h0 := hn.2.ne'
  have hsimple : ∀ z : ℕ, z.Prime → z ≠ 2 → z < 2100 → ¬z ^ 2 ∣ n := by
    intro z hz hz2 hlt hsq
    have hm := (hS z).mpr ⟨hz,hz2,hsq⟩
    have h := hlow z hm
    have hcardpos : 0 < S.card := Finset.card_pos.mpr ⟨z,hm⟩
    clear * - h hlt hcardpos; omega
  obtain ⟨hp,hp16,hq,hq8⟩ := layers hn ha h5 h19 h223 hsimple hl
  have hps : 59649589127497217 ∈ S := (hS _).mpr ⟨prime_59649589127497217, by norm_num,hP⟩
  have hqs : 5704689200685129054721 ∈ S := by
    have hq1 := (prime_5704689200685129054721.pow_dvd_iff_le_factorization (k := 1) h0).mp
      (by simpa using (Nat.mem_primeFactors.mp hq).2.1)
    exact (hS _).mpr ⟨prime_5704689200685129054721, by norm_num,
      (prime_5704689200685129054721.pow_dvd_iff_le_factorization h0).mpr (by clear * - hq1 hq8; omega)⟩
  have h17 : ¬17 ∣ n := by
    intro h
    have h := hl 17 (by norm_num) h (by norm_num)
    clear * - h; omega
  have hrp := ((hS r).mp hrs).1
  have hmore : r = 7681 → 23569921 ∈ S := by
    intro he
    rcases short_order hrp h256 (by clear * - he; omega) ha hd with h|h
    · exact (hS _).mpr ⟨prime_23569921, by norm_num,extra hn h.2 ha h17⟩
    · clear * - h he; omega

  have hthick := thick hn hS hs hu h3 h5 h7 h19 h31 hl h223 h991 h1783 (le_trans (by decide) h48)
  have h12 := card_le_twelve S (fun z hz => (hs z hz).2) hu hthick
  have hm : 4 ≤ S.card := by
    by_contra hm
    have heq : S = {r, 59649589127497217, 5704689200685129054721} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl|rfl|rfl
        · exact hrs
        · exact hps
        · exact hqs
      · have hr' : r ∉ ({59649589127497217, 5704689200685129054721} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          clear * - hr; omega
        rw [Finset.card_insert_of_notMem hr', Finset.card_insert_of_notMem (by decide),
          Finset.card_singleton]
        clear * - hm; omega
    rw [heq] at hthick hmore
    have hrb := small_singleton hr hthick
    rcases short_order hrp h256 (lt_trans hrb (by decide)) ha hd with h|he
    · have := hmore h.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      clear * - this h; omega
    · clear * - he hrb
      omega
  by_cases hlarge : 15361 ≤ r
  · exact (hC n hn hns S hS hs hu h4 h3 h5 h7 h19 hres h16 h64 h31 hl h223 h991
      h1783 h48 hthick hm h12 hrs hd hr32 h16384 hlow h128 hfac h256 ha hP hps hqs hp16 hq8
      hlarge (second_prime hrs hlarge h12 hthick)).trans (le_max_right _ _)
  rcases short_order hrp h256 (Nat.lt_of_not_ge hlarge) ha hd with ⟨e,_⟩|e
  · subst r
    have h11 : S.card ≤ 11 := by
      have hh := hlow 7681 hrs
      clear * - hh
      omega
    exact (hA n hn hns S hS hs hu h4 h3 h5 h7 h19 hres h16 h64 h31 hl h223 h991
      h1783 h48 hthick hm h11 hrs hd hr32 h16384 hlow h128 hfac h256 ha hP hps hqs hp16 hq8
      (hmore rfl)).trans ((le_max_left _ _).trans (le_max_left _ _))
  · subst r
    have h283 : ¬283 ∣ n := by
      intro h
      have h := hl 283 (by norm_num) h (by norm_num)
      clear * - h; omega
    have hd' : 10753 ∣ n := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0))
      (((hS 10753).mp hrs).2.2)
    have h8 := last_exp hn hd' h19 (hsimple 19 (by norm_num) (by norm_num) (by norm_num))
      (hsimple 5 (by norm_num) (by norm_num) (by norm_num)) h17 h283
    exact (hB n hn hns S hS hs hu h4 h3 h5 h7 h19 hres h16 h64 h31 hl h223 h991
      h1783 h48 hthick hm h12 hrs hd hr32 h16384 hlow h128 hfac h256 ha hP hps hqs hp16 hq8
      h8).trans ((le_max_right _ _).trans (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H3_R1_H1_R2
