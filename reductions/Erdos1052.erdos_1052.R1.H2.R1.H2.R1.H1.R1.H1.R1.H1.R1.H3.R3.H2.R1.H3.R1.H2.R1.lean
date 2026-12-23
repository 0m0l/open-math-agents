import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H3_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H2.R1.H3.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H2.R1.H3.R1.H2
-- Credit: @ApolloLaboratory

/-!
# Joint Dyadic Layer Split, Fermat-7 Seed Forcing, and Kernel Tightening for `...H3.R1.H2`

In this step `19457 ∈ S`, `136193 ∈ S`, `padicValNat 2 n % 256 = 128`, `19 ∣ padicValNat 2 n`,
and `16 ∣ n.factorization 19457`. We prove unconditionally in `main`:
1. Applying the enlargement hypothesis at `N = S` yields `Even (n.factorization 136193)` since
   `136193 % 3 = 2`.
2. From `padicValNat 2 n % 256 = 128`, `F_7 = 2^128 + 1` divides `2^(padicValNat 2 n) + 1`.
   Certifying both prime factors `59649589127497217` and `5704689200685129054721` of `F_7` via
   Lucas primality shows both divide `n`. Because `733 ∣ 1 + 59649589127497217` (`733 < 2100`
   unlisted), `59649589127497217 ∈ S`, and since `59649589127497217 % 3 = 2`, its exponent is even;
   excluding `d = 2, 4, 8` via unlisted primes `17, 97, 113 < 2100` forces
   `16 ∣ n.factorization 59649589127497217`.
3. From `{19457, 136193} ⊆ S` against `2101 / 2097`, we tighten `S.card ≤ 44` to `S.card ≤ 29`
   unconditionally (and to `S.card ≤ 28` when `{959617, 2796929} ⊆ S`).
4. Sieving `136193^d + 1` at `d = 2, 8, 16, 32` via unlisted primes `13, 17, 257, 1217 < 2100`
   proves `n.factorization 136193 % 8 = 4 ∨ 64 ∣ n.factorization 136193`.
5. Crossing `n.factorization 19457 % 32 = 16` (which forces `959617 ∈ S`, `2796929 ∈ S`, and
   `S.card ≤ 28` via `19457^16 + 1`) vs `32 ∣ n.factorization 19457` with
   `n.factorization 136193 % 8 = 4` (which forces Lucas-certified primes `3902738033 ∈ S` and
   `44077783697 ∈ S` via `136193^4 + 1`) vs `64 ∣ n.factorization 136193` yields the 4 disjoint
   subgoals `H1..H4`, together with higher-layer `d`-exclusions up to `d = 576`.
-/

open Finset

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H3_R1_H2_R1

theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := by
  intro h'
  apply h
  have h2 : ((c : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h'
  exact (ZMod.natCast_eq_natCast_iff' c 1 p).mp h2

theorem prime_18533742247 : Nat.Prime 18533742247 := by
  refine lucas_primality 18533742247 (6 : ZMod 18533742247) ?_ (fun q hq hd => ?_)
  · rw [show 18533742247 - 1 = 18533742246 from by norm_num]; reduce_mod_char
  · have e : 18533742247 - 1 = [2 ^ 1, 3 ^ 3, 181 ^ 1, 1896229 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18533742247 - 1) / 2 = 9266871123 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 9266871123 = ((18533742246 : ℕ) : ZMod 18533742247) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18533742247 - 1) / 3 = 6177914082 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 6177914082 = ((17436423204 : ℕ) : ZMod 18533742247) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18533742247 - 1) / 181 = 102396366 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 102396366 = ((4318986892 : ℕ) : ZMod 18533742247) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18533742247 - 1) / 1896229 = 9774 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 9774 = ((16378712013 : ℕ) : ZMod 18533742247) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

theorem prime_116503103764643 : Nat.Prime 116503103764643 := by
  refine lucas_primality 116503103764643 (2 : ZMod 116503103764643) ?_ (fun q hq hd => ?_)
  · rw [show 116503103764643 - 1 = 116503103764642 from by norm_num]; reduce_mod_char
  · have e : 116503103764643 - 1 = [2 ^ 1, 7 ^ 1, 449 ^ 1, 18533742247 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116503103764643 - 1) / 2 = 58251551882321 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 58251551882321 =
          ((116503103764642 : ℕ) : ZMod 116503103764643) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116503103764643 - 1) / 7 = 16643300537806 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 16643300537806 =
          ((10593569056013 : ℕ) : ZMod 116503103764643) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116503103764643 - 1) / 449 = 259472391458 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 259472391458 =
          ((12829831376547 : ℕ) : ZMod 116503103764643) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_18533742247).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116503103764643 - 1) / 18533742247 = 6286 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 6286 =
          ((65489195555553 : ℕ) : ZMod 116503103764643) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

theorem prime_59649589127497217 : Nat.Prime 59649589127497217 := by
  refine lucas_primality 59649589127497217 (3 : ZMod 59649589127497217) ?_ (fun q hq hd => ?_)
  · rw [show 59649589127497217 - 1 = 59649589127497216 from by norm_num]; reduce_mod_char
  · have e : 59649589127497217 - 1 = [2 ^ 9, 116503103764643 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (59649589127497217 - 1) / 2 = 29824794563748608 from by norm_num]
      have h2 : (3 : ZMod 59649589127497217) ^ 29824794563748608 =
          ((59649589127497216 : ℕ) : ZMod 59649589127497217) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_116503103764643).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (59649589127497217 - 1) / 116503103764643 = 512 from by norm_num]
      have h2 : (3 : ZMod 59649589127497217) ^ 512 =
          ((20416608684428934 : ℕ) : ZMod 59649589127497217) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

theorem prime_55515497 : Nat.Prime 55515497 := by
  refine lucas_primality 55515497 (3 : ZMod 55515497) ?_ (fun q hq hd => ?_)
  · rw [show 55515497 - 1 = 55515496 from by norm_num]; reduce_mod_char
  · have e : 55515497 - 1 = [2 ^ 3, 6939437 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (55515497 - 1) / 2 = 27757748 from by norm_num]
      have h2 : (3 : ZMod 55515497) ^ 27757748 = ((55515496 : ℕ) : ZMod 55515497) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (55515497 - 1) / 6939437 = 8 from by norm_num]
      have h2 : (3 : ZMod 55515497) ^ 8 = ((6561 : ℕ) : ZMod 55515497) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

theorem prime_733803839347 : Nat.Prime 733803839347 := by
  refine lucas_primality 733803839347 (2 : ZMod 733803839347) ?_ (fun q hq hd => ?_)
  · rw [show 733803839347 - 1 = 733803839346 from by norm_num]; reduce_mod_char
  · have e : 733803839347 - 1 = [2 ^ 1, 3 ^ 1, 2203 ^ 1, 55515497 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (733803839347 - 1) / 2 = 366901919673 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 366901919673 =
          ((733803839346 : ℕ) : ZMod 733803839347) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (733803839347 - 1) / 3 = 244601279782 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 244601279782 =
          ((401179229705 : ℕ) : ZMod 733803839347) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (733803839347 - 1) / 2203 = 333092982 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 333092982 =
          ((589562106673 : ℕ) : ZMod 733803839347) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_55515497).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (733803839347 - 1) / 55515497 = 13218 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 13218 =
          ((232562832822 : ℕ) : ZMod 733803839347) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

theorem prime_5704689200685129054721 : Nat.Prime 5704689200685129054721 := by
  refine lucas_primality 5704689200685129054721 (21 : ZMod 5704689200685129054721) ?_
    (fun q hq hd => ?_)
  · rw [show 5704689200685129054721 - 1 = 5704689200685129054720 from by norm_num]
    reduce_mod_char
  · have e : 5704689200685129054721 - 1 =
        [2 ^ 9, 3 ^ 5, 5 ^ 1, 12497 ^ 1, 733803839347 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5704689200685129054721 - 1) / 2 = 2852344600342564527360 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 2852344600342564527360 =
          ((5704689200685129054720 : ℕ) : ZMod 5704689200685129054721) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5704689200685129054721 - 1) / 3 = 1901563066895043018240 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 1901563066895043018240 =
          ((2079877874432748107725 : ℕ) : ZMod 5704689200685129054721) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5704689200685129054721 - 1) / 5 = 1140937840137025810944 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 1140937840137025810944 =
          ((10029027896913374990 : ℕ) : ZMod 5704689200685129054721) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5704689200685129054721 - 1) / 12497 = 456484692380981760 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 456484692380981760 =
          ((1509085296944985134886 : ℕ) : ZMod 5704689200685129054721) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_733803839347).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5704689200685129054721 - 1) / 733803839347 = 7774133760 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 7774133760 =
          ((5188443542004454288865 : ℕ) : ZMod 5704689200685129054721) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

theorem prime_3902738033 : Nat.Prime 3902738033 := by
  refine lucas_primality 3902738033 (3 : ZMod 3902738033) ?_ (fun q hq hd => ?_)
  · rw [show 3902738033 - 1 = 3902738032 from by norm_num]; reduce_mod_char
  · have e : 3902738033 - 1 = [2 ^ 4, 61 ^ 1, 3998707 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3902738033 - 1) / 2 = 1951369016 from by norm_num]
      have h2 : (3 : ZMod 3902738033) ^ 1951369016 = ((3902738032 : ℕ) : ZMod 3902738033) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3902738033 - 1) / 61 = 63979312 from by norm_num]
      have h2 : (3 : ZMod 3902738033) ^ 63979312 = ((3539176667 : ℕ) : ZMod 3902738033) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3902738033 - 1) / 3998707 = 976 from by norm_num]
      have h2 : (3 : ZMod 3902738033) ^ 976 = ((631357812 : ℕ) : ZMod 3902738033) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

theorem prime_44077783697 : Nat.Prime 44077783697 := by
  refine lucas_primality 44077783697 (3 : ZMod 44077783697) ?_ (fun q hq hd => ?_)
  · rw [show 44077783697 - 1 = 44077783696 from by norm_num]; reduce_mod_char
  · have e : 44077783697 - 1 = [2 ^ 4, 25819 ^ 1, 106699 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (44077783697 - 1) / 2 = 22038891848 from by norm_num]
      have h2 : (3 : ZMod 44077783697) ^ 22038891848 = ((44077783696 : ℕ) : ZMod 44077783697) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (44077783697 - 1) / 25819 = 1707184 from by norm_num]
      have h2 : (3 : ZMod 44077783697) ^ 1707184 = ((27687506361 : ℕ) : ZMod 44077783697) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (44077783697 - 1) / 106699 = 413104 from by norm_num]
      have h2 : (3 : ZMod 44077783697) ^ 413104 = ((8938057651 : ℕ) : ZMod 44077783697) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

theorem dvd_pow_add_one {r z d : ℕ} (h : ((z : ℕ) : ZMod r) ^ d + 1 = 0) :
    r ∣ z ^ d + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  simpa using h

theorem ufac {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hzn : z ∣ n) :
    z ^ n.factorization z + 1 ∣ 2 * n := by
  have hmem : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
  have hd := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hmem
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, add_comm] at hd
  exact hd

theorem layer {z e d : ℕ} (hl : e % (2 * d) = d) : z ^ d + 1 ∣ z ^ e + 1 := by
  have hdm := Nat.div_add_mod e (2 * d)
  rw [hl] at hdm
  have e2 : e = d * (2 * (e / (2 * d)) + 1) := by
    calc e = 2 * d * (e / (2 * d)) + d := hdm.symm
      _ = d * (2 * (e / (2 * d)) + 1) := by ring
  rw [e2, pow_mul]
  simpa using (show Odd (2 * (e / (2 * d)) + 1) from ⟨_, rfl⟩).nat_add_dvd_pow_add_pow (z ^ d) 1

theorem odd_dvd_of_two_mul {n r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hd : r ∣ 2 * n) : r ∣ n :=
  ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).dvd_of_dvd_mul_left hd

theorem not_dvd_unlisted {n r : ℕ}
    (hSmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hr : r.Prime) (hlt : r < 2100)
    (hne : r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5 ∧ r ≠ 7 ∧ r ≠ 19 ∧ r ≠ 31 ∧ r ≠ 223 ∧ r ≠ 607) :
    ¬ r ∣ n := by
  intro hd
  rcases hSmall r hr hd hlt with h | h | h | h | h | h | h | h <;> omega

theorem sieve_kill {n z d r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hSmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hz : z.Prime) (hzn : z ∣ n) (hr : r.Prime) (hlt : r < 2100)
    (hne : r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5 ∧ r ≠ 7 ∧ r ≠ 19 ∧ r ≠ 31 ∧ r ≠ 223 ∧ r ≠ 607)
    (hrd : r ∣ z ^ d + 1) : n.factorization z % (2 * d) ≠ d := by
  intro hl
  exact not_dvd_unlisted hSmall hr hlt hne
    (odd_dvd_of_two_mul hr hne.1 ((hrd.trans (layer hl)).trans (ufac hn hz hzn)))

theorem eq_one_of_pos_not_two {e : ℕ} (h1 : 0 < e) (h2 : ¬ 2 ≤ e) : e = 1 := by omega

theorem force_in_S {n p r : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hSmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n)
    (hr : r.Prime) (hlt : r < 2100)
    (hne : r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5 ∧ r ≠ 7 ∧ r ≠ 19 ∧ r ≠ 31 ∧ r ≠ 223 ∧ r ≠ 607)
    (hrs : r ∣ p + 1) : p ∈ S := by
  by_contra hout
  have hpos : 0 < n.factorization p := hp.factorization_pos_of_dvd hn.2.ne' hpn
  have hno2 : ¬ 2 ≤ n.factorization p := fun h2 =>
    hout ((hS p).mpr ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr h2⟩)
  have he1 : n.factorization p = 1 := eq_one_of_pos_not_two hpos hno2
  have hu : p + 1 ∣ 2 * n := by simpa [he1] using ufac hn hp hpn
  exact not_dvd_unlisted hSmall hr hlt hne (odd_dvd_of_two_mul hr hne.1 (hrs.trans hu))

theorem dvd_of_f7 {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha48 : 48 ≤ padicValNat 2 n)
    (haMod : padicValNat 2 n % 256 = 128) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpf : p ∣ 2 ^ 128 + 1) : p ∣ n := by
  have hex : 0 < n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]; exact lt_of_lt_of_le (by decide : 0 < 48) ha48
  have h2n : 2 ∣ n := Nat.dvd_of_factorization_pos hex.ne'
  have hl : n.factorization 2 % (2 * 128) = 128 := by
    rw [Nat.factorization_def n Nat.prime_two]; exact haMod
  exact odd_dvd_of_two_mul hp hp2 ((hpf.trans (layer hl)).trans (ufac hn Nat.prime_two h2n))

theorem dvd_of_layer_factor {n z d p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (hzn : z ∣ n) (hl : n.factorization z % (2 * d) = d)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpd : p ∣ z ^ d + 1) : p ∣ n :=
  odd_dvd_of_two_mul hp hp2 ((hpd.trans (layer hl)).trans (ufac hn hz hzn))

theorem cap_29 {S : Finset ℕ} (h1 : 19457 ∈ S) (h2 : 136193 ∈ S)
    (hFloor : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hProd : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    S.card ≤ 29 := by
  by_contra! hgt
  have pos_den : ∀ z ∈ S, 0 < (z : ℚ) - 2 - (S.card : ℚ) := fun z hz => by
    have t : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast (hFloor z hz).2
    linarith
  have mono : ∀ z ∈ S, ((z : ℚ) + 1) / ((z : ℚ) - 2 - 30) ≤
      ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := fun z hz => by
    have hk : (30 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hgt
    exact div_le_div_of_nonneg_left (by positivity) (pos_den z hz) (by linarith)
  have hsub : ({19457, 136193} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hle : ∏ z ∈ ({19457, 136193} : Finset ℕ),
      (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) :=
    prod_le_prod_of_subset_of_one_le hsub
      (fun z hz => div_nonneg (by positivity) (pos_den z (hsub hz)).le)
      (fun z hz _ => (le_div_iff₀ (pos_den z hz)).mpr (by linarith))
  have hpair : ∏ z ∈ ({19457, 136193} : Finset ℕ), (((z : ℚ) + 1) / ((z : ℚ) - 2 - 30)) ≤
      ∏ z ∈ ({19457, 136193} : Finset ℕ),
        (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) :=
    prod_le_prod
      (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> norm_num)
      (fun z hz => mono z (hsub hz))
  have hnum : (2101 / 2097 : ℚ) <
      ∏ z ∈ ({19457, 136193} : Finset ℕ), (((z : ℚ) + 1) / ((z : ℚ) - 2 - 30)) := by norm_num
  exact (not_lt_of_ge hProd) (hnum.trans_le (hpair.trans hle))

theorem cap_28 {S : Finset ℕ} (h1 : 19457 ∈ S) (h2 : 136193 ∈ S)
    (h3 : 959617 ∈ S) (h4 : 2796929 ∈ S)
    (hFloor : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hProd : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    S.card ≤ 28 := by
  by_contra! hgt
  have pos_den : ∀ z ∈ S, 0 < (z : ℚ) - 2 - (S.card : ℚ) := fun z hz => by
    have t : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast (hFloor z hz).2
    linarith
  have mono : ∀ z ∈ S, ((z : ℚ) + 1) / ((z : ℚ) - 2 - 29) ≤
      ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := fun z hz => by
    have hk : (29 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hgt
    exact div_le_div_of_nonneg_left (by positivity) (pos_den z hz) (by linarith)
  have hsub : ({19457, 136193, 959617, 2796929} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hle : ∏ z ∈ ({19457, 136193, 959617, 2796929} : Finset ℕ),
      (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) :=
    prod_le_prod_of_subset_of_one_le hsub
      (fun z hz => div_nonneg (by positivity) (pos_den z (hsub hz)).le)
      (fun z hz _ => (le_div_iff₀ (pos_den z hz)).mpr (by linarith))
  have hquad : ∏ z ∈ ({19457, 136193, 959617, 2796929} : Finset ℕ),
      (((z : ℚ) + 1) / ((z : ℚ) - 2 - 29)) ≤
      ∏ z ∈ ({19457, 136193, 959617, 2796929} : Finset ℕ),
        (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) :=
    prod_le_prod
      (fun z hz => by
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> norm_num)
      (fun z hz => mono z (hsub hz))
  have hnum : (2101 / 2097 : ℚ) < ∏ z ∈ ({19457, 136193, 959617, 2796929} : Finset ℕ),
      (((z : ℚ) + 1) / ((z : ℚ) - 2 - 29)) := by norm_num
  exact (not_lt_of_ge hProd) (hnum.trans_le (hquad.trans hle))

theorem split_16 {e : ℕ} (h16 : 16 ∣ e) : e % 32 = 16 ∨ 32 ∣ e := by omega

theorem split_136193 {e : ℕ} (h0 : Even e) (h2 : e % (2 * 2) ≠ 2) (h8 : e % (2 * 8) ≠ 8)
    (h16 : e % (2 * 16) ≠ 16) (h32 : e % (2 * 32) ≠ 32) : e % 8 = 4 ∨ 64 ∣ e := by
  rw [Nat.even_iff] at h0; omega

theorem dvd16_of_sieve {e : ℕ} (h0 : Even e) (h2 : e % (2 * 2) ≠ 2) (h4 : e % (2 * 4) ≠ 4)
    (h8 : e % (2 * 8) ≠ 8) : 16 ∣ e := by
  rw [Nat.even_iff] at h0; omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    48 ≤ padicValNat 2 n → 128 ∣ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    3 ≤ S.card → S.card ≤ 28 →
    19457 ∈ S → 136193 ∈ S → 59649589127497217 ∈ S → 5704689200685129054721 ∣ n →
    959617 ∈ S → 2796929 ∈ S → 3902738033 ∈ S → 44077783697 ∈ S →
    19457 ∣ 2 ^ padicValNat 2 n + 1 →
    padicValNat 2 n % 256 = 128 → 19 ∣ padicValNat 2 n →
    16 ∣ n.factorization 59649589127497217 →
    (∀ d ∈ ({48, 144, 240, 336, 400} : Finset ℕ), n.factorization 19457 % (2 * d) ≠ d) →
    n.factorization 19457 % 32 = 16 → n.factorization 136193 % 8 = 4 →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    48 ≤ padicValNat 2 n → 128 ∣ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    3 ≤ S.card → S.card ≤ 28 →
    19457 ∈ S → 136193 ∈ S → 59649589127497217 ∈ S → 5704689200685129054721 ∣ n →
    959617 ∈ S → 2796929 ∈ S →
    19457 ∣ 2 ^ padicValNat 2 n + 1 →
    padicValNat 2 n % 256 = 128 → 19 ∣ padicValNat 2 n →
    16 ∣ n.factorization 59649589127497217 →
    (∀ d ∈ ({48, 144, 240, 336, 400} : Finset ℕ), n.factorization 19457 % (2 * d) ≠ d) →
    (∀ d ∈ ({192, 320, 576} : Finset ℕ), n.factorization 136193 % (2 * d) ≠ d) →
    n.factorization 19457 % 32 = 16 → 64 ∣ n.factorization 136193 →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    48 ≤ padicValNat 2 n → 128 ∣ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    3 ≤ S.card → S.card ≤ 29 →
    19457 ∈ S → 136193 ∈ S → 59649589127497217 ∈ S → 5704689200685129054721 ∣ n →
    3902738033 ∈ S → 44077783697 ∈ S →
    19457 ∣ 2 ^ padicValNat 2 n + 1 →
    padicValNat 2 n % 256 = 128 → 19 ∣ padicValNat 2 n →
    16 ∣ n.factorization 59649589127497217 →
    (∀ d ∈ ({128, 224, 288, 320, 352, 384, 400, 464} : Finset ℕ),
      n.factorization 19457 % (2 * d) ≠ d) →
    32 ∣ n.factorization 19457 → n.factorization 136193 % 8 = 4 →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    48 ≤ padicValNat 2 n → 128 ∣ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    3 ≤ S.card → S.card ≤ 29 →
    19457 ∈ S → 136193 ∈ S → 59649589127497217 ∈ S → 5704689200685129054721 ∣ n →
    19457 ∣ 2 ^ padicValNat 2 n + 1 →
    padicValNat 2 n % 256 = 128 → 19 ∣ padicValNat 2 n →
    16 ∣ n.factorization 59649589127497217 →
    (∀ d ∈ ({128, 224, 288, 320, 352, 384, 400, 464} : Finset ℕ),
      n.factorization 19457 % (2 * d) ≠ d) →
    (∀ d ∈ ({192, 320, 576} : Finset ℕ), n.factorization 136193 % (2 * d) ≠ d) →
    32 ∣ n.factorization 19457 → 64 ∣ n.factorization 136193 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H3_R1.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩ ⟨A4, hA4⟩
  refine ⟨max (max A1 A2) (max A3 A4), ?_⟩
  intro n hn hnsf S hS hFloor hProd h3 h5 h7 h19 h31 h223 h607 hN hSmall ha48 ha128
    hThick hC3 _hC44 h19457 h136193 hDvd19457 _hEv19457 haMod ha19 hExPrev h16_19457
  have hp19457 : Nat.Prime 19457 := ((hS 19457).mp h19457).1
  have hd19457 : 19457 ∣ n := (dvd_pow_self 19457 (by decide : 2 ≠ 0)).trans ((hS 19457).mp h19457).2.2
  have hp136193 : Nat.Prime 136193 := ((hS 136193).mp h136193).1
  have hd136193 : 136193 ∣ n :=
    (dvd_pow_self 136193 (by decide : 2 ≠ 0)).trans ((hS 136193).mp h136193).2.2
  have hS_even : ∀ z ∈ S, z % 3 = 2 → Even (n.factorization z) :=
    (hN S Subset.rfl (fun z hz => ⟨((hS z).mp hz).1, (hFloor z hz).1, (hFloor z hz).2⟩) hProd).2
  have hEv136193 : Even (n.factorization 136193) := hS_even 136193 h136193 (by norm_num)
  have hdP7 : 59649589127497217 ∣ n := dvd_of_f7 hn ha48 haMod prime_59649589127497217
    (by norm_num) (dvd_pow_add_one (by push_cast; reduce_mod_char))
  have hdQ7 : 5704689200685129054721 ∣ n := dvd_of_f7 hn ha48 haMod prime_5704689200685129054721
    (by norm_num) (dvd_pow_add_one (by push_cast; reduce_mod_char))
  have hP7S : 59649589127497217 ∈ S := force_in_S hn hS hSmall prime_59649589127497217
    (by norm_num) hdP7 (r := 733) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hEvP7 : Even (n.factorization 59649589127497217) :=
    hS_even 59649589127497217 hP7S (by norm_num)
  have h16P7 : 16 ∣ n.factorization 59649589127497217 := dvd16_of_sieve hEvP7
    (sieve_kill hn hSmall prime_59649589127497217 hdP7 (d := 2) (r := 17)
      (by norm_num) (by norm_num) (by norm_num) (dvd_pow_add_one (by push_cast; reduce_mod_char)))
    (sieve_kill hn hSmall prime_59649589127497217 hdP7 (d := 4) (r := 97)
      (by norm_num) (by norm_num) (by norm_num) (dvd_pow_add_one (by push_cast; reduce_mod_char)))
    (sieve_kill hn hSmall prime_59649589127497217 hdP7 (d := 8) (r := 113)
      (by norm_num) (by norm_num) (by norm_num) (dvd_pow_add_one (by push_cast; reduce_mod_char)))
  have hC29 : S.card ≤ 29 := cap_29 h19457 h136193 hFloor hProd
  have hSplit2 : n.factorization 136193 % 8 = 4 ∨ 64 ∣ n.factorization 136193 :=
    split_136193 hEv136193
      (sieve_kill hn hSmall hp136193 hd136193 (d := 2) (r := 13)
        (by norm_num) (by norm_num) (by norm_num) (dvd_pow_add_one (by push_cast; reduce_mod_char)))
      (sieve_kill hn hSmall hp136193 hd136193 (d := 8) (r := 17)
        (by norm_num) (by norm_num) (by norm_num) (dvd_pow_add_one (by push_cast; reduce_mod_char)))
      (sieve_kill hn hSmall hp136193 hd136193 (d := 16) (r := 257)
        (by norm_num) (by norm_num) (by norm_num) (dvd_pow_add_one (by push_cast; reduce_mod_char)))
      (sieve_kill hn hSmall hp136193 hd136193 (d := 32) (r := 1217)
        (by norm_num) (by norm_num) (by norm_num) (dvd_pow_add_one (by push_cast; reduce_mod_char)))
  have hEx136 : ∀ d ∈ ({192, 320, 576} : Finset ℕ), n.factorization 136193 % (2 * d) ≠ d := by
    intro d hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact sieve_kill hn hSmall hp136193 hd136193 (d := 192) (r := 769)
        (by norm_num) (by norm_num) (by norm_num) (dvd_pow_add_one (by push_cast; reduce_mod_char))
    · exact sieve_kill hn hSmall hp136193 hd136193 (d := 320) (r := 641)
        (by norm_num) (by norm_num) (by norm_num) (dvd_pow_add_one (by push_cast; reduce_mod_char))
    · exact sieve_kill hn hSmall hp136193 hd136193 (d := 576) (r := 769)
        (by norm_num) (by norm_num) (by norm_num) (dvd_pow_add_one (by push_cast; reduce_mod_char))
  rcases split_16 h16_19457 with h19_16 | h19_32
  · have h959 : 959617 ∈ S := force_in_S hn hS hSmall (by norm_num) (by norm_num)
      (dvd_of_layer_factor (d := 16) hn hp19457 hd19457 h19_16 (by norm_num) (by norm_num)
        (dvd_pow_add_one (by push_cast; reduce_mod_char)))
      (r := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h279 : 2796929 ∈ S := force_in_S hn hS hSmall (by norm_num) (by norm_num)
      (dvd_of_layer_factor (d := 16) hn hp19457 hd19457 h19_16 (by norm_num) (by norm_num)
        (dvd_pow_add_one (by push_cast; reduce_mod_char)))
      (r := 1151) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hC28 : S.card ≤ 28 := cap_28 h19457 h136193 h959 h279 hFloor hProd
    have hExA : ∀ d ∈ ({48, 144, 240, 336, 400} : Finset ℕ),
        n.factorization 19457 % (2 * d) ≠ d := by
      intro d hd
      simp only [mem_insert, mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · exact hExPrev 48 (by decide)
      · exact hExPrev 144 (by decide)
      · exact hExPrev 240 (by decide)
      · exact sieve_kill hn hSmall hp19457 hd19457 (d := 336) (r := 97)
          (by norm_num) (by norm_num) (by norm_num)
          (dvd_pow_add_one (by push_cast; reduce_mod_char))
      · exact sieve_kill hn hSmall hp19457 hd19457 (d := 400) (r := 1601)
          (by norm_num) (by norm_num) (by norm_num)
          (dvd_pow_add_one (by push_cast; reduce_mod_char))
    rcases hSplit2 with h13_4 | h13_64
    · have h390 : 3902738033 ∈ S := force_in_S hn hS hSmall prime_3902738033 (by norm_num)
        (dvd_of_layer_factor (d := 4) hn hp136193 hd136193 h13_4 prime_3902738033 (by norm_num)
          (dvd_pow_add_one (by push_cast; reduce_mod_char)))
        (r := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h440 : 44077783697 ∈ S := force_in_S hn hS hSmall prime_44077783697 (by norm_num)
        (dvd_of_layer_factor (d := 4) hn hp136193 hd136193 h13_4 prime_44077783697 (by norm_num)
          (dvd_pow_add_one (by push_cast; reduce_mod_char)))
        (r := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact (hA1 n hn hnsf S hS hFloor hProd h3 h5 h7 h19 h31 h223 h607 hN hSmall ha48 ha128
        hThick hC3 hC28 h19457 h136193 hP7S hdQ7 h959 h279 h390 h440 hDvd19457 haMod ha19 h16P7
        hExA h19_16 h13_4).trans ((le_max_left A1 A2).trans (le_max_left _ _))
    · exact (hA2 n hn hnsf S hS hFloor hProd h3 h5 h7 h19 h31 h223 h607 hN hSmall ha48 ha128
        hThick hC3 hC28 h19457 h136193 hP7S hdQ7 h959 h279 hDvd19457 haMod ha19 h16P7
        hExA hEx136 h19_16 h13_64).trans ((le_max_right A1 A2).trans (le_max_left _ _))
  · have hExB : ∀ d ∈ ({128, 224, 288, 320, 352, 384, 400, 464} : Finset ℕ),
        n.factorization 19457 % (2 * d) ≠ d := by
      intro d hd
      simp only [mem_insert, mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hExPrev 128 (by decide)
      · exact hExPrev 224 (by decide)
      · exact sieve_kill hn hSmall hp19457 hd19457 (d := 288) (r := 577)
          (by norm_num) (by norm_num) (by norm_num)
          (dvd_pow_add_one (by push_cast; reduce_mod_char))
      · exact sieve_kill hn hSmall hp19457 hd19457 (d := 320) (r := 641)
          (by norm_num) (by norm_num) (by norm_num)
          (dvd_pow_add_one (by push_cast; reduce_mod_char))
      · exact sieve_kill hn hSmall hp19457 hd19457 (d := 352) (r := 1409)
          (by norm_num) (by norm_num) (by norm_num)
          (dvd_pow_add_one (by push_cast; reduce_mod_char))
      · exact sieve_kill hn hSmall hp19457 hd19457 (d := 384) (r := 257)
          (by norm_num) (by norm_num) (by norm_num)
          (dvd_pow_add_one (by push_cast; reduce_mod_char))
      · exact sieve_kill hn hSmall hp19457 hd19457 (d := 400) (r := 1601)
          (by norm_num) (by norm_num) (by norm_num)
          (dvd_pow_add_one (by push_cast; reduce_mod_char))
      · exact sieve_kill hn hSmall hp19457 hd19457 (d := 464) (r := 929)
          (by norm_num) (by norm_num) (by norm_num)
          (dvd_pow_add_one (by push_cast; reduce_mod_char))
    rcases hSplit2 with h13_4 | h13_64
    · have h390 : 3902738033 ∈ S := force_in_S hn hS hSmall prime_3902738033 (by norm_num)
        (dvd_of_layer_factor (d := 4) hn hp136193 hd136193 h13_4 prime_3902738033 (by norm_num)
          (dvd_pow_add_one (by push_cast; reduce_mod_char)))
        (r := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h440 : 44077783697 ∈ S := force_in_S hn hS hSmall prime_44077783697 (by norm_num)
        (dvd_of_layer_factor (d := 4) hn hp136193 hd136193 h13_4 prime_44077783697 (by norm_num)
          (dvd_pow_add_one (by push_cast; reduce_mod_char)))
        (r := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact (hA3 n hn hnsf S hS hFloor hProd h3 h5 h7 h19 h31 h223 h607 hN hSmall ha48 ha128
        hThick hC3 hC29 h19457 h136193 hP7S hdQ7 h390 h440 hDvd19457 haMod ha19 h16P7
        hExB h19_32 h13_4).trans ((le_max_left A3 A4).trans (le_max_right _ _))
    · exact (hA4 n hn hnsf S hS hFloor hProd h3 h5 h7 h19 h31 h223 h607 hN hSmall ha48 ha128
        hThick hC3 hC29 h19457 h136193 hP7S hdQ7 hDvd19457 haMod ha19 h16P7
        hExB hEx136 h19_32 h13_64).trans ((le_max_right A3 A4).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H3_R1_H2_R1
