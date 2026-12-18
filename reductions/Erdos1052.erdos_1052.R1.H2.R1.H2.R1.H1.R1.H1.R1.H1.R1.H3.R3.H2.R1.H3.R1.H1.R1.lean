import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H3_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H2.R1.H3.R1.H1.R1
-- of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H2.R1.H3.R1.H1
-- Credit: @ApolloLaboratory
-- uses note #417496

/-!
# Six-Prime Kernel Pinning, [6, 29] Band, 6540 Floor, Infinite Quotient Sieve, and Companion Crossing

In step H1 (`19457, 136193 ∈ S`, `padicValNat 2 n % 256 = 128`, `19 ∣ padicValNat 2 n`,
`n.factorization 19457 % 16 = 8`), we prove unconditionally:

1. **Nine Lucas primality theorems** certifying both odd prime factors
   `{230667233, 44523687870483267551166497}` of `(19457^8 + 1) / 2` and both prime factors
   `{59649589127497217, 5704689200685129054721}` of `F_7 = 2^128 + 1`.
2. **Six-prime kernel pinning**:
   - Single-factor admissibility at `3 <= S.card` gives `3151 <= z` for all `z ∈ S`, so `223` is
     simple in `n` and saturates `7` (`223 + 1 = 32 * 7`);
   - `5704689200685129054721 ∈ S` with `Even v` via `7`-saturation, while `230667233`,
     `59649589127497217`, and `44523687870483267551166497` lie in `S` via `3`-saturation (`5` simple).
3. **Sharp `[6, 29]` cardinality band, `6540 <= z` kernel floor, and `q < 2223` unlisted floor**:
   six distinct pinned members give `6 <= S.card`, `{19457, 136193} ⊆ S` gives `S.card <= 29`,
   and three-factor admissibility at `6 <= S.card` upgrades `128 <= z` by 51x to `6540 <= z`.
4. **Infinite odd-prime exclusions `{3, 7, 11, 19, 37}` on `n.factorization 19457 / 8`** and
   **dyadic sieves** on all five companion kernel primes (`16 ∣ v(59649589127497217)`,
   `8 ∣ v(230667233)`, `8 ∣ v(5704689200685129054721)`), crossing
   `n.factorization 136193 % 8 = 4 ∨ 64 ∣ ...` with
   `n.factorization 44523687870483267551166497 % 16 = 8 ∨ 256 ∣ ...` into `H1..H4`.
-/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H3_R1
  (ufac layer)

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H3_R1_H1_R1

theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := by
  intro h'
  apply h
  have h2 : ((c : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h'
  exact (ZMod.natCast_eq_natCast_iff' c 1 p).mp h2

theorem prime_230667233 : Nat.Prime 230667233 := by
  refine lucas_primality 230667233 (3 : ZMod 230667233) ?_ (fun q hq hd => ?_)
  · rw [show 230667233 - 1 = 230667232 from by norm_num]; reduce_mod_char
  · have e : 230667233 - 1 = [2 ^ 5, 7208351 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (230667233 - 1) / 2 = 115333616 from by norm_num]
      have h2 : (3 : ZMod 230667233) ^ 115333616 = ((230667232 : ℕ) : ZMod 230667233) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (230667233 - 1) / 7208351 = 32 from by norm_num]
      have h2 : (3 : ZMod 230667233) ^ 32 = ((183324009 : ℕ) : ZMod 230667233) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

theorem prime_18533742247 : Nat.Prime 18533742247 := by
  refine lucas_primality 18533742247 (11 : ZMod 18533742247) ?_ (fun q hq hd => ?_)
  · rw [show 18533742247 - 1 = 18533742246 from by norm_num]; reduce_mod_char
  · have e : 18533742247 - 1 = [2 ^ 1, 3 ^ 3, 181 ^ 1, 1896229 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18533742247 - 1) / 2 = 9266871123 from by norm_num]
      have h2 : (11 : ZMod 18533742247) ^ 9266871123 =
          ((18533742246 : ℕ) : ZMod 18533742247) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18533742247 - 1) / 3 = 6177914082 from by norm_num]
      have h2 : (11 : ZMod 18533742247) ^ 6177914082 =
          ((1097319042 : ℕ) : ZMod 18533742247) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18533742247 - 1) / 181 = 102396366 from by norm_num]
      have h2 : (11 : ZMod 18533742247) ^ 102396366 =
          ((8464927546 : ℕ) : ZMod 18533742247) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18533742247 - 1) / 1896229 = 9774 from by norm_num]
      have h2 : (11 : ZMod 18533742247) ^ 9774 =
          ((10738517574 : ℕ) : ZMod 18533742247) := by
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
          ((116503103764642 : ℕ) : ZMod 116503103764643) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116503103764643 - 1) / 7 = 16643300537806 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 16643300537806 =
          ((10593569056013 : ℕ) : ZMod 116503103764643) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116503103764643 - 1) / 449 = 259472391458 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 259472391458 =
          ((12829831376547 : ℕ) : ZMod 116503103764643) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_18533742247).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116503103764643 - 1) / 18533742247 = 6286 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 6286 =
          ((65489195555553 : ℕ) : ZMod 116503103764643) := by
        push_cast; reduce_mod_char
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
          ((59649589127497216 : ℕ) : ZMod 59649589127497217) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_116503103764643).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (59649589127497217 - 1) / 116503103764643 = 512 from by norm_num]
      have h2 : (3 : ZMod 59649589127497217) ^ 512 =
          ((20416608684428934 : ℕ) : ZMod 59649589127497217) := by
        push_cast; reduce_mod_char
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
          ((733803839346 : ℕ) : ZMod 733803839347) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (733803839347 - 1) / 3 = 244601279782 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 244601279782 =
          ((401179229705 : ℕ) : ZMod 733803839347) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (733803839347 - 1) / 2203 = 333092982 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 333092982 =
          ((589562106673 : ℕ) : ZMod 733803839347) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_55515497).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (733803839347 - 1) / 55515497 = 13218 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 13218 =
          ((232562832822 : ℕ) : ZMod 733803839347) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

theorem prime_5704689200685129054721 : Nat.Prime 5704689200685129054721 := by
  refine lucas_primality 5704689200685129054721 (21 : ZMod 5704689200685129054721)
    ?_ (fun q hq hd => ?_)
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

theorem prime_1925916987156913571 : Nat.Prime 1925916987156913571 := by
  refine lucas_primality 1925916987156913571 (2 : ZMod 1925916987156913571)
    ?_ (fun q hq hd => ?_)
  · rw [show 1925916987156913571 - 1 = 1925916987156913570 from by norm_num]; reduce_mod_char
  · have e : 1925916987156913571 - 1 =
        [2 ^ 1, 5 ^ 1, 19 ^ 1, 127 ^ 1, 1097 ^ 1, 10007 ^ 1, 7270591 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1925916987156913571 - 1) / 2 = 962958493578456785 from by norm_num]
      have h2 : (2 : ZMod 1925916987156913571) ^ 962958493578456785 =
          ((1925916987156913570 : ℕ) : ZMod 1925916987156913571) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1925916987156913571 - 1) / 5 = 385183397431382714 from by norm_num]
      have h2 : (2 : ZMod 1925916987156913571) ^ 385183397431382714 =
          ((86711914995738637 : ℕ) : ZMod 1925916987156913571) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1925916987156913571 - 1) / 19 = 101364051955627030 from by norm_num]
      have h2 : (2 : ZMod 1925916987156913571) ^ 101364051955627030 =
          ((363967074645520214 : ℕ) : ZMod 1925916987156913571) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1925916987156913571 - 1) / 127 = 15164700686274910 from by norm_num]
      have h2 : (2 : ZMod 1925916987156913571) ^ 15164700686274910 =
          ((1082073449549690799 : ℕ) : ZMod 1925916987156913571) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1925916987156913571 - 1) / 1097 = 1755621683825810 from by norm_num]
      have h2 : (2 : ZMod 1925916987156913571) ^ 1755621683825810 =
          ((1367740775423574949 : ℕ) : ZMod 1925916987156913571) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1925916987156913571 - 1) / 10007 = 192456978830510 from by norm_num]
      have h2 : (2 : ZMod 1925916987156913571) ^ 192456978830510 =
          ((50143053126073583 : ℕ) : ZMod 1925916987156913571) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1925916987156913571 - 1) / 7270591 = 264891394270 from by norm_num]
      have h2 : (2 : ZMod 1925916987156913571) ^ 264891394270 =
          ((1138305550169909882 : ℕ) : ZMod 1925916987156913571) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

theorem prime_44523687870483267551166497 : Nat.Prime 44523687870483267551166497 := by
  refine lucas_primality 44523687870483267551166497 (3 : ZMod 44523687870483267551166497)
    ?_ (fun q hq hd => ?_)
  · rw [show 44523687870483267551166497 - 1 = 44523687870483267551166496 from by norm_num]
    reduce_mod_char
  · have e : 44523687870483267551166497 - 1 =
        [2 ^ 5, 43 ^ 1, 53 ^ 1, 317 ^ 1, 1925916987156913571 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (44523687870483267551166497 - 1) / 2 =
          22261843935241633775583248 from by norm_num]
      have h2 : (3 : ZMod 44523687870483267551166497) ^ 22261843935241633775583248 =
          ((44523687870483267551166496 : ℕ) : ZMod 44523687870483267551166497) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (44523687870483267551166497 - 1) / 43 =
          1035434601639145757003872 from by norm_num]
      have h2 : (3 : ZMod 44523687870483267551166497) ^ 1035434601639145757003872 =
          ((26414160364693692201096364 : ℕ) : ZMod 44523687870483267551166497) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (44523687870483267551166497 - 1) / 53 =
          840069582461948444361632 from by norm_num]
      have h2 : (3 : ZMod 44523687870483267551166497) ^ 840069582461948444361632 =
          ((27956029555892796391849517 : ℕ) : ZMod 44523687870483267551166497) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (44523687870483267551166497 - 1) / 317 =
          140453274039379392905888 from by norm_num]
      have h2 : (3 : ZMod 44523687870483267551166497) ^ 140453274039379392905888 =
          ((43886486914334242965091868 : ℕ) : ZMod 44523687870483267551166497) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_1925916987156913571).mp
        (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (44523687870483267551166497 - 1) / 1925916987156913571 =
          23118176 from by norm_num]
      have h2 : (3 : ZMod 44523687870483267551166497) ^ 23118176 =
          ((16790467051519302000923352 : ℕ) : ZMod 44523687870483267551166497) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

theorem dvd_pow_add_one {r z d : ℕ} (h : ((z : ℕ) : ZMod r) ^ d + 1 = 0) :
    r ∣ z ^ d + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  simpa using h

theorem odd_dvd_of_two_mul {n r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hd : r ∣ 2 * n) : r ∣ n :=
  ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).dvd_of_dvd_mul_left hd

theorem eq_one_of_pos_not_two {e : ℕ} (h1 : 0 < e) (h2 : ¬ 2 ≤ e) : e = 1 := by omega

theorem even_two_of_48 {n : ℕ} (ha48 : 48 ≤ padicValNat 2 n) : 2 ∣ n := by
  have hex : 0 < n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]
    exact lt_of_lt_of_le (by decide : 0 < 48) ha48
  exact Nat.dvd_of_factorization_pos hex.ne'

theorem simple_of_lt_floor {n q B : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hfloor : ∀ z ∈ S, B ≤ z)
    (hq : q.Prime) (hq2 : q ≠ 2) (hlt : q < B) (hqn : q ∣ n) :
    q ∈ n.primeFactors ∧ n.factorization q = 1 := by
  have hmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩
  have hout : q ∉ S := fun hqS => (Nat.not_le.mpr hlt) (hfloor q hqS)
  have hpos : 0 < n.factorization q := hq.factorization_pos_of_dvd hn.2.ne' hqn
  have hno2 : ¬ 2 ≤ n.factorization q := fun h2 =>
    hout ((hS q).mpr ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization hn.2.ne').mpr h2⟩)
  exact ⟨hmem, eq_one_of_pos_not_two hpos hno2⟩

theorem no_two_sources_of_simple_odd {n p u r : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hu : u ∈ n.primeFactors) (hpu : p ≠ u)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrv1 : n.factorization r = 1)
    (hrp : r ∣ 1 + p ^ n.factorization p)
    (hru : r ∣ 1 + u ^ n.factorization u) : False := by
  have hsub : ({p, u} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hp
    · exact (Finset.mem_singleton.mp hx) ▸ hu
  have hdvd := Finset.prod_dvd_prod_of_subset _ _ (fun q => 1 + q ^ n.factorization q) hsub
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, Finset.prod_pair hpu] at hdvd
  have hsq : r ^ 2 ∣ 2 * n := by simpa [pow_two] using (Nat.mul_dvd_mul hrp hru).trans hdvd
  have hcop : (r ^ 2).Coprime 2 :=
    (((Nat.coprime_primes hr Nat.prime_two).mpr hr2)).pow_left 2
  have hr2n : r ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left hsq
  have hle := (hr.pow_dvd_iff_le_factorization hn.2.ne').mp hr2n
  omega

theorem mem_S_of_mod3_two {n q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hfloor128 : ∀ z ∈ S, 128 ≤ z)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hqn : q ∣ n) (h3q : 3 ∣ 1 + q) :
    q ∈ S := by
  by_contra hqS
  obtain ⟨_, h3v1⟩ := simple_of_lt_floor hn hS hfloor128 (by norm_num) (by norm_num) (by norm_num) h3
  obtain ⟨h5pf, h5v1⟩ := simple_of_lt_floor hn hS hfloor128 (by norm_num) (by norm_num) (by norm_num) h5
  have hqpf : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩
  have hpos : 0 < n.factorization q := hq.factorization_pos_of_dvd hn.2.ne' hqn
  have hno2 : ¬ 2 ≤ n.factorization q := fun h2 =>
    hqS ((hS q).mpr ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization hn.2.ne').mpr h2⟩)
  have hqv1 : n.factorization q = 1 := eq_one_of_pos_not_two hpos hno2
  exact no_two_sources_of_simple_odd hn hqpf h5pf hq5 (r := 3) (by norm_num) (by norm_num) h3v1
    (by simpa [hqv1] using h3q) (by rw [h5v1]; norm_num)

theorem mem_S_and_even_of_7_dvd_add_one {n q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hfloor300 : ∀ z ∈ S, 300 ≤ z)
    (h7 : 7 ∣ n) (h223 : 223 ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq223 : q ≠ 223) (hqn : q ∣ n) (h7q : 7 ∣ 1 + q) :
    q ∈ S ∧ Even (n.factorization q) := by
  obtain ⟨_, h7v1⟩ := simple_of_lt_floor hn hS hfloor300 (by norm_num) (by norm_num) (by norm_num) h7
  obtain ⟨h223pf, h223v1⟩ :=
    simple_of_lt_floor hn hS hfloor300 (by norm_num) (by norm_num) (by norm_num) h223
  have hqpf : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩
  have hnot_odd : ¬ Odd (n.factorization q) := by
    intro hodd
    have hd1 : q + 1 ∣ q ^ n.factorization q + 1 := by
      simpa using hodd.nat_add_dvd_pow_add_pow q 1
    have h7_qv : 7 ∣ 1 + q ^ n.factorization q := by
      rw [add_comm]
      have h7q' : 7 ∣ q + 1 := by rwa [add_comm] at h7q
      exact h7q'.trans hd1
    exact no_two_sources_of_simple_odd hn hqpf h223pf hq223 (r := 7) (by norm_num) (by norm_num)
      h7v1 h7_qv (by rw [h223v1]; norm_num)
  have hev : Even (n.factorization q) := Nat.not_odd_iff_even.mp hnot_odd
  have hpos : 0 < n.factorization q := hq.factorization_pos_of_dvd hn.2.ne' hqn
  have hge2 : 2 ≤ n.factorization q := by
    obtain ⟨k, hk⟩ := hev
    omega
  exact ⟨(hS q).mpr ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization hn.2.ne').mpr hge2⟩, hev⟩

theorem not_mod4_two_of_5_dvd_sq_add_one {n z : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hfloor128 : ∀ z ∈ S, 128 ≤ z)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n)
    (hz : z.Prime) (hz19 : z ≠ 19) (hzn : z ∣ n)
    (h5z : 5 ∣ z ^ 2 + 1) :
    n.factorization z % 4 ≠ 2 := by
  intro hm4
  obtain ⟨_, h5v1⟩ := simple_of_lt_floor hn hS hfloor128 (by norm_num) (by norm_num) (by norm_num) h5
  obtain ⟨h19pf, h19v1⟩ := simple_of_lt_floor hn hS hfloor128 (by norm_num) (by norm_num) (by norm_num) h19
  have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
  have h5_zv : 5 ∣ 1 + z ^ n.factorization z := by
    rw [add_comm]
    exact h5z.trans (layer (d := 2) hm4)
  exact no_two_sources_of_simple_odd hn hzpf h19pf hz19 (r := 5) (by norm_num) (by norm_num) h5v1
    h5_zv (by rw [h19v1]; norm_num)

theorem floor_3151_of_three {S : Finset ℕ} {z : ℕ}
    (hz : z ∈ S) (hc3 : 3 ≤ S.card)
    (hadm : ∀ w ∈ S, S.card + 3 ≤ w)
    (hprod : ∏ w ∈ S, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    3151 ≤ z := by
  let f : ℕ → ℚ := fun w => ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))
  have hone : ∀ w ∈ S, (1 : ℚ) ≤ f w := by
    intro w hw
    have h : (S.card : ℚ) + 3 ≤ w := by exact_mod_cast hadm w hw
    dsimp [f]
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hsub : ({z} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr hz
  have h1 := Finset.prod_le_prod_of_subset_of_one_le hsub
    (fun w hw => zero_le_one.trans (hone w (hsub hw)))
    (fun w hw _ => hone w hw)
  rw [Finset.prod_singleton] at h1
  have hle := h1.trans hprod
  have hzad : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hadm z hz
  have hkq : (3 : ℚ) ≤ S.card := by exact_mod_cast hc3
  dsimp [f] at hle
  rw [div_le_div_iff₀ (by linarith) (by norm_num)] at hle
  have hzq : (3150 : ℚ) < z := by linarith
  have hznat : 3150 < z := by exact_mod_cast hzq
  omega

theorem card_le_29_of_pair {S : Finset ℕ}
    (hA : 19457 ∈ S) (hB : 136193 ∈ S)
    (hadm : ∀ z ∈ S, S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    S.card ≤ 29 := by
  by_contra hgt
  have hk30 : 30 ≤ S.card := Nat.lt_of_not_ge hgt
  have hkq : (30 : ℚ) ≤ S.card := by exact_mod_cast hk30
  let f : ℕ → ℚ := fun z => ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))
  have hone : ∀ w ∈ S, (1 : ℚ) ≤ f w := by
    intro w hw
    have h : (S.card : ℚ) + 3 ≤ w := by exact_mod_cast hadm w hw
    dsimp [f]
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hsub : ({19457, 136193} : Finset ℕ) ⊆ S := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hA
    · exact hB
  have hpair : ∏ z ∈ ({19457, 136193} : Finset ℕ), f z ≤ ∏ z ∈ S, f z :=
    Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun z hz => zero_le_one.trans (hone z (hsub hz)))
      (fun z hz _ => hone z hz)
  rw [Finset.prod_pair (by norm_num)] at hpair
  have hfA : (19458 / 19425 : ℚ) ≤ f 19457 := by
    have h1 : (S.card : ℚ) + 3 ≤ 19457 := by exact_mod_cast hadm 19457 hA
    dsimp [f]
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hfB : (136194 / 136161 : ℚ) ≤ f 136193 := by
    have h1 : (S.card : ℚ) + 3 ≤ 136193 := by exact_mod_cast hadm 136193 hB
    dsimp [f]
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hmul : (19458 / 19425 : ℚ) * (136194 / 136161 : ℚ) ≤ 2101 / 2097 :=
    (mul_le_mul hfA hfB (by norm_num) (zero_le_one.trans (hone 19457 hA))).trans
      (hpair.trans hprod)
  norm_num at hmul

theorem floor_6540_of_six {S : Finset ℕ} {z : ℕ}
    (hA : 19457 ∈ S) (hB : 136193 ∈ S) (hz : z ∈ S)
    (hc6 : 6 ≤ S.card)
    (hadm : ∀ w ∈ S, S.card + 3 ≤ w)
    (hprod : ∏ w ∈ S, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    6540 ≤ z := by
  by_cases hzA : z = 19457
  · omega
  by_cases hzB : z = 136193
  · omega
  have hkq : (6 : ℚ) ≤ S.card := by exact_mod_cast hc6
  let f : ℕ → ℚ := fun w => ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))
  have hone : ∀ w ∈ S, (1 : ℚ) ≤ f w := by
    intro w hw
    have h : (S.card : ℚ) + 3 ≤ w := by exact_mod_cast hadm w hw
    dsimp [f]
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hsub : ({19457, 136193, z} : Finset ℕ) ⊆ S := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact hA
    · exact hB
    · exact hz
  have htri : ∏ w ∈ ({19457, 136193, z} : Finset ℕ), f w ≤ ∏ w ∈ S, f w :=
    Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun w hw => zero_le_one.trans (hone w (hsub hw)))
      (fun w hw _ => hone w hw)
  have hne1 : (19457 : ℕ) ∉ ({136193, z} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton]
    push Not
    exact ⟨by norm_num, fun h => hzA h.symm⟩
  have hne2 : (136193 : ℕ) ∉ ({z} : Finset ℕ) := by
    simp only [mem_singleton]
    exact fun h => hzB h.symm
  rw [Finset.prod_insert hne1, Finset.prod_insert hne2, Finset.prod_singleton] at htri
  have hfA : (19458 / 19449 : ℚ) ≤ f 19457 := by
    have h1 : (S.card : ℚ) + 3 ≤ 19457 := by exact_mod_cast hadm 19457 hA
    dsimp [f]
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hfB : (136194 / 136185 : ℚ) ≤ f 136193 := by
    have h1 : (S.card : ℚ) + 3 ≤ 136193 := by exact_mod_cast hadm 136193 hB
    dsimp [f]
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hzad : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hadm z hz
  have hzden8 : (0 : ℚ) < (z : ℚ) - 8 := by linarith
  have hfz : ((z : ℚ) + 1) / ((z : ℚ) - 8) ≤ f z := by
    dsimp [f]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  have hfz_nn : (0 : ℚ) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 8) := by positivity
  have hmul : (19458 / 19449 : ℚ) * ((136194 / 136185 : ℚ) * (((z : ℚ) + 1) / ((z : ℚ) - 8))) ≤
      2101 / 2097 := by
    have hm1 : (136194 / 136185 : ℚ) * (((z : ℚ) + 1) / ((z : ℚ) - 8)) ≤ f 136193 * f z :=
      mul_le_mul hfB hfz hfz_nn (zero_le_one.trans (hone 136193 hB))
    have hm2 : (19458 / 19449 : ℚ) * ((136194 / 136185 : ℚ) * (((z : ℚ) + 1) / ((z : ℚ) - 8))) ≤
        f 19457 * (f 136193 * f z) :=
      mul_le_mul hfA hm1 (by positivity) (zero_le_one.trans (hone 19457 hA))
    exact hm2.trans (htri.trans hprod)
  rw [← mul_assoc, div_mul_div_comm, div_mul_div_comm,
      div_le_div_iff₀ (by positivity) (by norm_num)] at hmul
  have hzq : (6539 : ℚ) < z := by linarith
  have hznat : 6539 < z := by exact_mod_cast hzq
  omega

theorem base_seven_prods :
    (∏ p ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), (1 + p)) = 3990 * 4194304 ∧
    2 * (∏ p ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), p) = 3990 * 4196191 := by
  refine ⟨?_, ?_⟩
  · rw [Finset.prod_insert (by simp only [mem_insert, mem_singleton]; norm_num),
      Finset.prod_insert (by simp only [mem_insert, mem_singleton]; norm_num),
      Finset.prod_insert (by simp only [mem_insert, mem_singleton]; norm_num),
      Finset.prod_insert (by simp only [mem_insert, mem_singleton]; norm_num),
      Finset.prod_insert (by simp only [mem_insert, mem_singleton]; norm_num),
      Finset.prod_insert (by simp only [mem_singleton]; norm_num),
      Finset.prod_singleton]
    norm_num
  · rw [Finset.prod_insert (by simp only [mem_insert, mem_singleton]; norm_num),
      Finset.prod_insert (by simp only [mem_insert, mem_singleton]; norm_num),
      Finset.prod_insert (by simp only [mem_insert, mem_singleton]; norm_num),
      Finset.prod_insert (by simp only [mem_insert, mem_singleton]; norm_num),
      Finset.prod_insert (by simp only [mem_insert, mem_singleton]; norm_num),
      Finset.prod_insert (by simp only [mem_singleton]; norm_num),
      Finset.prod_singleton]
    norm_num

theorem extra_simple_budget {n : ℕ} {S U : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (ha48 : 48 ≤ padicValNat 2 n)
    (hfloor : ∀ z ∈ S, 6540 ≤ z)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n)
    (h31 : 31 ∣ n) (h223 : 223 ∣ n) (h607 : 607 ∣ n)
    (hU_sub : U ⊆ n.primeFactors)
    (hU_disj : ∀ q ∈ U, q ∉ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ))
    (hU_simple : ∀ q ∈ U, n.factorization q = 1) :
    4194304 * ∏ q ∈ U, (1 + q) < 4196191 * ∏ q ∈ U, q := by
  classical
  let B : Finset ℕ := {3, 5, 7, 19, 31, 223, 607}
  have hBU_disj : Disjoint B U := by
    refine Finset.disjoint_right.mpr ?_
    intro q hqU hqB
    apply hU_disj q hqU
    dsimp only [B] at hqB
    simp only [mem_insert, mem_singleton] at hqB ⊢
    exact Or.inr hqB
  have hB_info : ∀ p ∈ B, p ∈ n.primeFactors ∧ n.factorization p = 1 := by
    intro p hp
    dsimp only [B] at hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact simple_of_lt_floor hn hS hfloor (by norm_num) (by norm_num) (by norm_num) h3
    · exact simple_of_lt_floor hn hS hfloor (by norm_num) (by norm_num) (by norm_num) h5
    · exact simple_of_lt_floor hn hS hfloor (by norm_num) (by norm_num) (by norm_num) h7
    · exact simple_of_lt_floor hn hS hfloor (by norm_num) (by norm_num) (by norm_num) h19
    · exact simple_of_lt_floor hn hS hfloor (by norm_num) (by norm_num) (by norm_num) h31
    · exact simple_of_lt_floor hn hS hfloor (by norm_num) (by norm_num) (by norm_num) h223
    · exact simple_of_lt_floor hn hS hfloor (by norm_num) (by norm_num) (by norm_num) h607
  let T := B ∪ U
  have hT_sub : T ⊆ n.primeFactors :=
    Finset.union_subset (fun p hp => (hB_info p hp).1) hU_sub
  have hT_simple : ∀ p ∈ T, n.factorization p = 1 := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpB | hpU
    · exact (hB_info p hpB).2
    · exact hU_simple p hpU
  have h2_mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_two_of_48 ha48, hn.2.ne'⟩
  have h2_not_T : 2 ∉ T := by
    intro h2T
    rcases Finset.mem_union.mp h2T with h2B | h2U
    · dsimp only [B] at h2B
      simp only [mem_insert, mem_singleton] at h2B
      norm_num at h2B
    · exact hU_disj 2 h2U (by simp)
  let R := n.primeFactors \ T
  have h2_R : 2 ∈ R := Finset.mem_sdiff.mpr ⟨h2_mem, h2_not_T⟩
  have hR_strict :
      ∏ p ∈ R, p ^ n.factorization p < ∏ p ∈ R, (1 + p ^ n.factorization p) := by
    rw [← Finset.mul_prod_erase R _ h2_R, ← Finset.mul_prod_erase R _ h2_R]
    have hle :
        ∏ p ∈ R.erase 2, p ^ n.factorization p ≤
          ∏ p ∈ R.erase 2, (1 + p ^ n.factorization p) :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p _ => Nat.le_add_left _ 1)
    have hpos_rhs : 0 < ∏ p ∈ R.erase 2, (1 + p ^ n.factorization p) :=
      Finset.prod_pos fun p _ => Nat.pos_of_ne_zero (by positivity)
    have hlt2 : 2 ^ n.factorization 2 < 1 + 2 ^ n.factorization 2 := by
      rw [add_comm]
      exact Nat.lt_succ_self (2 ^ n.factorization 2)
    calc
      2 ^ n.factorization 2 * ∏ p ∈ R.erase 2, p ^ n.factorization p
        ≤ 2 ^ n.factorization 2 * ∏ p ∈ R.erase 2, (1 + p ^ n.factorization p) :=
          Nat.mul_le_mul_left _ hle
      _ < (1 + 2 ^ n.factorization 2) * ∏ p ∈ R.erase 2, (1 + p ^ n.factorization p) :=
          Nat.mul_lt_mul_of_pos_right hlt2 hpos_rhs
  have hsplit_num :
      (∏ p ∈ T, (1 + p)) * (∏ p ∈ R, (1 + p ^ n.factorization p)) = 2 * n := by
    have heqT : ∏ p ∈ T, (1 + p ^ n.factorization p) = ∏ p ∈ T, (1 + p) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [hT_simple p hp, pow_one]
    rw [← heqT, mul_comm, Finset.prod_sdiff hT_sub]
    exact OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hsplit_den :
      (∏ p ∈ T, p) * (∏ p ∈ R, p ^ n.factorization p) = n := by
    have heqT : ∏ p ∈ T, p ^ n.factorization p = ∏ p ∈ T, p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [hT_simple p hp, pow_one]
    rw [← heqT, mul_comm, Finset.prod_sdiff hT_sub]
    exact (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
  have hT_pos : 0 < ∏ p ∈ T, (1 + p) := Finset.prod_pos fun p _ => Nat.pos_of_ne_zero (by positivity)
  have hmain_lt :
      (∏ p ∈ T, (1 + p)) * (∏ p ∈ R, p ^ n.factorization p) <
        (2 * ∏ p ∈ T, p) * (∏ p ∈ R, p ^ n.factorization p) := by
    calc
      (∏ p ∈ T, (1 + p)) * (∏ p ∈ R, p ^ n.factorization p)
        < (∏ p ∈ T, (1 + p)) * (∏ p ∈ R, (1 + p ^ n.factorization p)) :=
          Nat.mul_lt_mul_of_pos_left hR_strict hT_pos
      _ = 2 * n := hsplit_num
      _ = 2 * ((∏ p ∈ T, p) * (∏ p ∈ R, p ^ n.factorization p)) := by rw [hsplit_den]
      _ = (2 * ∏ p ∈ T, p) * (∏ p ∈ R, p ^ n.factorization p) := (mul_assoc _ _ _).symm
  have hT_ineq : ∏ p ∈ T, (1 + p) < 2 * ∏ p ∈ T, p :=
    lt_of_mul_lt_mul_right hmain_lt (Nat.zero_le _)
  rw [Finset.prod_union hBU_disj, Finset.prod_union hBU_disj] at hT_ineq
  obtain ⟨hB1, hB0⟩ := base_seven_prods
  change ∏ p ∈ B, (1 + p) = 3990 * 4194304 at hB1
  change 2 * ∏ p ∈ B, p = 3990 * 4196191 at hB0
  rw [hB1, mul_assoc] at hT_ineq
  have hrhs : 2 * ((∏ p ∈ B, p) * ∏ p ∈ U, p) = 3990 * (4196191 * ∏ p ∈ U, p) := by
    calc
      2 * ((∏ p ∈ B, p) * ∏ p ∈ U, p) = (2 * ∏ p ∈ B, p) * ∏ p ∈ U, p := (mul_assoc _ _ _).symm
      _ = (3990 * 4196191) * ∏ p ∈ U, p := by rw [hB0]
      _ = 3990 * (4196191 * ∏ p ∈ U, p) := mul_assoc _ _ _
  rw [hrhs] at hT_ineq
  exact lt_of_mul_lt_mul_left hT_ineq (Nat.zero_le _)

theorem small_floor_2223 {n q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (ha48 : 48 ≤ padicValNat 2 n)
    (hfloor : ∀ z ∈ S, 6540 ≤ z)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n)
    (h31 : 31 ∣ n) (h223 : 223 ∣ n) (h607 : 607 ∣ n)
    (hq : q.Prime) (hqn : q ∣ n) (hlt : q < 2223) :
    q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ) := by
  by_contra hnot
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact hnot (by simp)
  obtain ⟨hq_pf, hq_v1⟩ :=
    simple_of_lt_floor hn hS hfloor hq hq2 (lt_trans hlt (by norm_num)) hqn
  have hlt_bud := extra_simple_budget (U := {q}) hn hS ha48 hfloor
    h3 h5 h7 h19 h31 h223 h607
    (Finset.singleton_subset_iff.mpr hq_pf)
    (fun x hx => by rwa [Finset.mem_singleton.mp hx])
    (fun x hx => by rwa [Finset.mem_singleton.mp hx])
  simp only [Finset.prod_singleton] at hlt_bud
  clear * - hlt hlt_bud
  omega

theorem not_dvd_unlisted_2223 {n r : ℕ}
    (hSmall2223 : ∀ q : ℕ, q.Prime → q ∣ n → q < 2223 →
      q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ))
    (hr : r.Prime) (hlt : r < 2223)
    (hne : r ∉ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) :
    ¬ r ∣ n :=
  fun hrn => hne (hSmall2223 r hr hrn hlt)

theorem sieve_2223 {n z d r : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hSmall2223 : ∀ q : ℕ, q.Prime → q ∣ n → q < 2223 →
      q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ))
    (hz : z.Prime) (hzn : z ∣ n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hlt : r < 2223)
    (hne : r ∉ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ))
    (hrd : r ∣ z ^ d + 1) :
    n.factorization z % (2 * d) ≠ d := by
  intro hl
  exact not_dvd_unlisted_2223 hSmall2223 hr hlt hne
    (odd_dvd_of_two_mul hr hr2 ((hrd.trans (layer hl)).trans (ufac hn hz hzn)))

theorem pow_eight_ell_dvd {z e ℓ : ℕ} (he8 : e % 16 = 8) (hℓ_dvd : ℓ ∣ e / 8) :
    z ^ (8 * ℓ) + 1 ∣ z ^ e + 1 := by
  have he_eq : e = 8 * (e / 8) := by omega
  have hu_odd : Odd (e / 8) := ⟨e / 16, by omega⟩
  obtain ⟨m, hm⟩ := hℓ_dvd
  rw [hm] at hu_odd
  have hm_odd : Odd m := (Nat.odd_mul.mp hu_odd).2
  have he2 : e = (8 * ℓ) * m := by rw [he_eq, hm, mul_assoc]
  have hd := hm_odd.nat_add_dvd_pow_add_pow (z ^ (8 * ℓ)) 1
  rwa [one_pow, ← pow_mul, ← he2] at hd

theorem kill_19457_quotient_prime {n ℓ r : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hSmall2223 : ∀ q : ℕ, q.Prime → q ∣ n → q < 2223 →
      q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ))
    (hd19457 : 19457 ∣ n)
    (he8 : n.factorization 19457 % 16 = 8)
    (hr : r.Prime) (hr2 : r ≠ 2) (hlt : r < 2223)
    (hne : r ∉ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ))
    (hrd : r ∣ 19457 ^ (8 * ℓ) + 1) :
    ¬ ℓ ∣ n.factorization 19457 / 8 := by
  intro hℓ
  have h2n : r ∣ 2 * n :=
    (hrd.trans (pow_eight_ell_dvd he8 hℓ)).trans (ufac hn (by norm_num) hd19457)
  exact not_dvd_unlisted_2223 hSmall2223 hr hlt hne (odd_dvd_of_two_mul hr hr2 h2n)

theorem split_136193 {e : ℕ} (hev : Even e) (k2 : e % 4 ≠ 2)
    (k8 : e % (2 * 8) ≠ 8) (k16 : e % (2 * 16) ≠ 16) (k32 : e % (2 * 32) ≠ 32) :
    e % 8 = 4 ∨ 64 ∣ e := by
  obtain ⟨k, rfl⟩ := hev
  omega

theorem split_445 {e : ℕ} (hev : Even e) (k2 : e % 4 ≠ 2)
    (k4 : e % (2 * 4) ≠ 4) (k16 : e % (2 * 16) ≠ 16) (k32 : e % (2 * 32) ≠ 32)
    (k64 : e % (2 * 64) ≠ 64) (k128 : e % (2 * 128) ≠ 128) :
    e % 16 = 8 ∨ 256 ∣ e := by
  obtain ⟨k, rfl⟩ := hev
  omega

theorem dvd16_of_even_three {e : ℕ} (hev : Even e) (k2 : e % 4 ≠ 2)
    (k4 : e % (2 * 4) ≠ 4) (k8 : e % (2 * 8) ≠ 8) : 16 ∣ e := by
  obtain ⟨k, rfl⟩ := hev
  omega

theorem dvd8_of_even_two {e : ℕ} (hev : Even e) (k2 : e % 4 ≠ 2)
    (k4 : e % (2 * 4) ≠ 4) : 8 ∣ e := by
  obtain ⟨k, rfl⟩ := hev
  omega

/-- Subgoal 1: `v(136193) % 8 = 4` and `v(44523687870483267551166497) % 16 = 8`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 6540 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2223 → q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
    (∀ U : Finset ℕ, U ⊆ n.primeFactors →
      (∀ q ∈ U, q ∉ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
      (∀ q ∈ U, n.factorization q = 1) →
      4194304 * ∏ q ∈ U, (1 + q) < 4196191 * ∏ q ∈ U, q) →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    6 ≤ S.card → S.card ≤ 29 →
    ({19457, 136193, 230667233, 59649589127497217,
      5704689200685129054721, 44523687870483267551166497} : Finset ℕ) ⊆ S →
    19457 ∣ 2 ^ padicValNat 2 n + 1 →
    padicValNat 2 n % 256 = 128 → 19 ∣ padicValNat 2 n →
    n.factorization 19457 % 16 = 8 →
    (∀ ℓ ∈ ({3, 7, 11, 19, 37} : Finset ℕ), ¬ ℓ ∣ n.factorization 19457 / 8) →
    16 ∣ n.factorization 59649589127497217 →
    8 ∣ n.factorization 230667233 →
    8 ∣ n.factorization 5704689200685129054721 →
    n.factorization 136193 % 8 = 4 →
    n.factorization 44523687870483267551166497 % 16 = 8 →
    padicValNat 2 n ≤ A

/-- Subgoal 2: `v(136193) % 8 = 4` and `256 ∣ v(44523687870483267551166497)`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 6540 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2223 → q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
    (∀ U : Finset ℕ, U ⊆ n.primeFactors →
      (∀ q ∈ U, q ∉ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
      (∀ q ∈ U, n.factorization q = 1) →
      4194304 * ∏ q ∈ U, (1 + q) < 4196191 * ∏ q ∈ U, q) →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    6 ≤ S.card → S.card ≤ 29 →
    ({19457, 136193, 230667233, 59649589127497217,
      5704689200685129054721, 44523687870483267551166497} : Finset ℕ) ⊆ S →
    19457 ∣ 2 ^ padicValNat 2 n + 1 →
    padicValNat 2 n % 256 = 128 → 19 ∣ padicValNat 2 n →
    n.factorization 19457 % 16 = 8 →
    (∀ ℓ ∈ ({3, 7, 11, 19, 37} : Finset ℕ), ¬ ℓ ∣ n.factorization 19457 / 8) →
    16 ∣ n.factorization 59649589127497217 →
    8 ∣ n.factorization 230667233 →
    8 ∣ n.factorization 5704689200685129054721 →
    n.factorization 136193 % 8 = 4 →
    256 ∣ n.factorization 44523687870483267551166497 →
    padicValNat 2 n ≤ A

/-- Subgoal 3: `64 ∣ v(136193)` and `v(44523687870483267551166497) % 16 = 8`. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 6540 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2223 → q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
    (∀ U : Finset ℕ, U ⊆ n.primeFactors →
      (∀ q ∈ U, q ∉ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
      (∀ q ∈ U, n.factorization q = 1) →
      4194304 * ∏ q ∈ U, (1 + q) < 4196191 * ∏ q ∈ U, q) →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    6 ≤ S.card → S.card ≤ 29 →
    ({19457, 136193, 230667233, 59649589127497217,
      5704689200685129054721, 44523687870483267551166497} : Finset ℕ) ⊆ S →
    19457 ∣ 2 ^ padicValNat 2 n + 1 →
    padicValNat 2 n % 256 = 128 → 19 ∣ padicValNat 2 n →
    n.factorization 19457 % 16 = 8 →
    (∀ ℓ ∈ ({3, 7, 11, 19, 37} : Finset ℕ), ¬ ℓ ∣ n.factorization 19457 / 8) →
    16 ∣ n.factorization 59649589127497217 →
    8 ∣ n.factorization 230667233 →
    8 ∣ n.factorization 5704689200685129054721 →
    64 ∣ n.factorization 136193 →
    n.factorization 44523687870483267551166497 % 16 = 8 →
    padicValNat 2 n ≤ A

/-- Subgoal 4: `64 ∣ v(136193)` and `256 ∣ v(44523687870483267551166497)`. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 6540 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2223 → q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
    (∀ U : Finset ℕ, U ⊆ n.primeFactors →
      (∀ q ∈ U, q ∉ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
      (∀ q ∈ U, n.factorization q = 1) →
      4194304 * ∏ q ∈ U, (1 + q) < 4196191 * ∏ q ∈ U, q) →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    6 ≤ S.card → S.card ≤ 29 →
    ({19457, 136193, 230667233, 59649589127497217,
      5704689200685129054721, 44523687870483267551166497} : Finset ℕ) ⊆ S →
    19457 ∣ 2 ^ padicValNat 2 n + 1 →
    padicValNat 2 n % 256 = 128 → 19 ∣ padicValNat 2 n →
    n.factorization 19457 % 16 = 8 →
    (∀ ℓ ∈ ({3, 7, 11, 19, 37} : Finset ℕ), ¬ ℓ ∣ n.factorization 19457 / 8) →
    16 ∣ n.factorization 59649589127497217 →
    8 ∣ n.factorization 230667233 →
    8 ∣ n.factorization 5704689200685129054721 →
    64 ∣ n.factorization 136193 →
    256 ∣ n.factorization 44523687870483267551166497 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H3_R1.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩ ⟨A4, hA4⟩
  refine ⟨max (max A1 A2) (max A3 A4), ?_⟩
  intro n hn hnsf S hS hadm1 hadm2 h3 h5 h7 h19 h31 h223 h607 hEnl _hSmall
    ha48 _ hthick hc3 _ hA hB hDvd _ ha256 h19a _ hA8
  have hev2 : 2 ∣ n := even_two_of_48 ha48
  have h2_seed : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
    have hu := ufac hn Nat.prime_two hev2
    rwa [Nat.factorization_def n Nat.prime_two] at hu
  have hfloor300 : ∀ z ∈ S, 300 ≤ z := fun z hz =>
    le_trans (by norm_num) (floor_3151_of_three hz hc3 (fun w hw => (hadm1 w hw).2) hadm2)
  have hp19457 : Nat.Prime 19457 := by norm_num
  have hd19457 : 19457 ∣ n :=
    (dvd_pow_self 19457 (by decide : 2 ≠ 0)).trans ((hS 19457).mp hA).2.2
  have hp136193 : Nat.Prime 136193 := by norm_num
  have hd136193 : 136193 ∣ n :=
    (dvd_pow_self 136193 (by decide : 2 ≠ 0)).trans ((hS 136193).mp hB).2.2
  have hF7_dvd_seed : 2 ^ 128 + 1 ∣ 2 ^ padicValNat 2 n + 1 := layer (d := 128) ha256
  have h596_dvd : 59649589127497217 ∣ 2 ^ 128 + 1 :=
    dvd_pow_add_one (by push_cast; reduce_mod_char)
  have h596_n : 59649589127497217 ∣ n :=
    odd_dvd_of_two_mul prime_59649589127497217 (by norm_num)
      ((h596_dvd.trans hF7_dvd_seed).trans h2_seed)
  have h596_S : 59649589127497217 ∈ S :=
    mem_S_of_mod3_two hn hS (fun z hz => (hadm1 z hz).1) h3 h5
      prime_59649589127497217 (by norm_num) (by norm_num) h596_n (by norm_num)
  have h570_dvd : 5704689200685129054721 ∣ 2 ^ 128 + 1 :=
    dvd_pow_add_one (by push_cast; reduce_mod_char)
  have h570_n : 5704689200685129054721 ∣ n :=
    odd_dvd_of_two_mul prime_5704689200685129054721 (by norm_num)
      ((h570_dvd.trans hF7_dvd_seed).trans h2_seed)
  obtain ⟨h570_S, hev570⟩ :=
    mem_S_and_even_of_7_dvd_add_one hn hS hfloor300 h7 h223
      prime_5704689200685129054721 (by norm_num) (by norm_num) h570_n (by norm_num)
  have h230_dvd : 230667233 ∣ 19457 ^ 8 + 1 :=
    dvd_pow_add_one (by push_cast; reduce_mod_char)
  have h230_n : 230667233 ∣ n :=
    odd_dvd_of_two_mul prime_230667233 (by norm_num)
      ((h230_dvd.trans (layer (d := 8) hA8)).trans (ufac hn hp19457 hd19457))
  have h230_S : 230667233 ∈ S :=
    mem_S_of_mod3_two hn hS (fun z hz => (hadm1 z hz).1) h3 h5
      prime_230667233 (by norm_num) (by norm_num) h230_n (by norm_num)
  have h445_dvd : 44523687870483267551166497 ∣ 19457 ^ 8 + 1 :=
    dvd_pow_add_one (by push_cast; reduce_mod_char)
  have h445_n : 44523687870483267551166497 ∣ n :=
    odd_dvd_of_two_mul prime_44523687870483267551166497 (by norm_num)
      ((h445_dvd.trans (layer (d := 8) hA8)).trans (ufac hn hp19457 hd19457))
  have h445_S : 44523687870483267551166497 ∈ S :=
    mem_S_of_mod3_two hn hS (fun z hz => (hadm1 z hz).1) h3 h5
      prime_44523687870483267551166497 (by norm_num) (by norm_num) h445_n (by norm_num)
  have hsub6 :
      ({19457, 136193, 230667233, 59649589127497217,
        5704689200685129054721, 44523687870483267551166497} : Finset ℕ) ⊆ S := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hA
    · exact hB
    · exact h230_S
    · exact h596_S
    · exact h570_S
    · exact h445_S
  have hc6 : 6 ≤ S.card := by
    have hcard_eq :
        ({19457, 136193, 230667233, 59649589127497217,
          5704689200685129054721, 44523687870483267551166497} : Finset ℕ).card = 6 := by
      rw [Finset.card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; norm_num),
        Finset.card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; norm_num),
        Finset.card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; norm_num),
        Finset.card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; norm_num),
        Finset.card_insert_of_notMem (by simp only [mem_singleton]; norm_num),
        Finset.card_singleton]
    rw [← hcard_eq]
    exact Finset.card_le_card hsub6
  have hc29 : S.card ≤ 29 := card_le_29_of_pair hA hB (fun z hz => (hadm1 z hz).2) hadm2
  have hfloor6540 : ∀ z ∈ S, 6540 ≤ z := fun z hz =>
    floor_6540_of_six hA hB hz hc6 (fun w hw => (hadm1 w hw).2) hadm2
  have hadm6540 : ∀ z ∈ S, 6540 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨hfloor6540 z hz, (hadm1 z hz).2⟩
  have hSmall2223 : ∀ q : ℕ, q.Prime → q ∣ n → q < 2223 →
      q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ) :=
    fun q hqp hqn hlt =>
      small_floor_2223 hn hS ha48 hfloor6540 h3 h5 h7 h19 h31 h223 h607 hqp hqn hlt
  have hBud : ∀ U : Finset ℕ, U ⊆ n.primeFactors →
      (∀ q ∈ U, q ∉ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
      (∀ q ∈ U, n.factorization q = 1) →
      4194304 * ∏ q ∈ U, (1 + q) < 4196191 * ∏ q ∈ U, q :=
    fun U hUs hUd hUv =>
      extra_simple_budget hn hS ha48 hfloor6540 h3 h5 h7 h19 h31 h223 h607 hUs hUd hUv
  have hAquot : ∀ ℓ ∈ ({3, 7, 11, 19, 37} : Finset ℕ),
      ¬ ℓ ∣ n.factorization 19457 / 8 := by
    intro ℓ hℓ
    simp only [mem_insert, mem_singleton] at hℓ
    rcases hℓ with rfl | rfl | rfl | rfl | rfl
    · exact kill_19457_quotient_prime (ℓ := 3) (r := 193) hn hSmall2223 hd19457 hA8
        (by norm_num) (by norm_num) (by norm_num)
        (by simp only [mem_insert, mem_singleton]; norm_num)
        (dvd_pow_add_one (by rw [show 8 * 3 = 24 from rfl]; push_cast; reduce_mod_char))
    · exact kill_19457_quotient_prime (ℓ := 7) (r := 113) hn hSmall2223 hd19457 hA8
        (by norm_num) (by norm_num) (by norm_num)
        (by simp only [mem_insert, mem_singleton]; norm_num)
        (dvd_pow_add_one (by rw [show 8 * 7 = 56 from rfl]; push_cast; reduce_mod_char))
    · exact kill_19457_quotient_prime (ℓ := 11) (r := 881) hn hSmall2223 hd19457 hA8
        (by norm_num) (by norm_num) (by norm_num)
        (by simp only [mem_insert, mem_singleton]; norm_num)
        (dvd_pow_add_one (by rw [show 8 * 11 = 88 from rfl]; push_cast; reduce_mod_char))
    · exact kill_19457_quotient_prime (ℓ := 19) (r := 1217) hn hSmall2223 hd19457 hA8
        (by norm_num) (by norm_num) (by norm_num)
        (by simp only [mem_insert, mem_singleton]; norm_num)
        (dvd_pow_add_one (by rw [show 8 * 19 = 152 from rfl]; push_cast; reduce_mod_char))
    · exact kill_19457_quotient_prime (ℓ := 37) (r := 593) hn hSmall2223 hd19457 hA8
        (by norm_num) (by norm_num) (by norm_num)
        (by simp only [mem_insert, mem_singleton]; norm_num)
        (dvd_pow_add_one (by rw [show 8 * 37 = 296 from rfl]; push_cast; reduce_mod_char))
  have hev_all : ∀ z ∈ S, z % 3 = 2 → Even (n.factorization z) :=
    (hEnl S (Finset.Subset.refl S)
      (fun z hz => ⟨((hS z).mp hz).1, (hadm1 z hz).1, (hadm1 z hz).2⟩) hadm2).2
  have h596_div16 : 16 ∣ n.factorization 59649589127497217 :=
    dvd16_of_even_three
      (hev_all 59649589127497217 h596_S (by norm_num))
      (not_mod4_two_of_5_dvd_sq_add_one hn hS (fun z hz => (hadm1 z hz).1) h5 h19
        prime_59649589127497217 (by norm_num) h596_n
        (dvd_pow_add_one (by push_cast; reduce_mod_char)))
      (sieve_2223 (d := 4) (r := 97) hn hSmall2223 prime_59649589127497217 h596_n
        (by norm_num) (by norm_num) (by norm_num)
        (by simp only [mem_insert, mem_singleton]; norm_num)
        (dvd_pow_add_one (by push_cast; reduce_mod_char)))
      (sieve_2223 (d := 8) (r := 113) hn hSmall2223 prime_59649589127497217 h596_n
        (by norm_num) (by norm_num) (by norm_num)
        (by simp only [mem_insert, mem_singleton]; norm_num)
        (dvd_pow_add_one (by push_cast; reduce_mod_char)))
  have h230_div8 : 8 ∣ n.factorization 230667233 :=
    dvd8_of_even_two
      (hev_all 230667233 h230_S (by norm_num))
      (not_mod4_two_of_5_dvd_sq_add_one hn hS (fun z hz => (hadm1 z hz).1) h5 h19
        prime_230667233 (by norm_num) h230_n
        (dvd_pow_add_one (by push_cast; reduce_mod_char)))
      (sieve_2223 (d := 4) (r := 41) hn hSmall2223 prime_230667233 h230_n
        (by norm_num) (by norm_num) (by norm_num)
        (by simp only [mem_insert, mem_singleton]; norm_num)
        (dvd_pow_add_one (by push_cast; reduce_mod_char)))
  have h570_div8 : 8 ∣ n.factorization 5704689200685129054721 :=
    dvd8_of_even_two
      hev570
      (sieve_2223 (d := 2) (r := 277) hn hSmall2223 prime_5704689200685129054721 h570_n
        (by norm_num) (by norm_num) (by norm_num)
        (by simp only [mem_insert, mem_singleton]; norm_num)
        (dvd_pow_add_one (by push_cast; reduce_mod_char)))
      (sieve_2223 (d := 4) (r := 17) hn hSmall2223 prime_5704689200685129054721 h570_n
        (by norm_num) (by norm_num) (by norm_num)
        (by simp only [mem_insert, mem_singleton]; norm_num)
        (dvd_pow_add_one (by push_cast; reduce_mod_char)))
  have hB_split : n.factorization 136193 % 8 = 4 ∨ 64 ∣ n.factorization 136193 :=
    split_136193
      (hev_all 136193 hB (by norm_num))
      (not_mod4_two_of_5_dvd_sq_add_one hn hS (fun z hz => (hadm1 z hz).1) h5 h19
        hp136193 (by norm_num) hd136193
        (dvd_pow_add_one (by push_cast; reduce_mod_char)))
      (sieve_2223 (d := 8) (r := 17) hn hSmall2223 hp136193 hd136193
        (by norm_num) (by norm_num) (by norm_num)
        (by simp only [mem_insert, mem_singleton]; norm_num)
        (dvd_pow_add_one (by push_cast; reduce_mod_char)))
      (sieve_2223 (d := 16) (r := 257) hn hSmall2223 hp136193 hd136193
        (by norm_num) (by norm_num) (by norm_num)
        (by simp only [mem_insert, mem_singleton]; norm_num)
        (dvd_pow_add_one (by push_cast; reduce_mod_char)))
      (sieve_2223 (d := 32) (r := 1217) hn hSmall2223 hp136193 hd136193
        (by norm_num) (by norm_num) (by norm_num)
        (by simp only [mem_insert, mem_singleton]; norm_num)
        (dvd_pow_add_one (by push_cast; reduce_mod_char)))
  have h445_split : n.factorization 44523687870483267551166497 % 16 = 8 ∨
      256 ∣ n.factorization 44523687870483267551166497 :=
    split_445
      (hev_all 44523687870483267551166497 h445_S (by norm_num))
      (not_mod4_two_of_5_dvd_sq_add_one hn hS (fun z hz => (hadm1 z hz).1) h5 h19
        prime_44523687870483267551166497 (by norm_num) h445_n
        (dvd_pow_add_one (by push_cast; reduce_mod_char)))
      (sieve_2223 (d := 4) (r := 97) hn hSmall2223 prime_44523687870483267551166497 h445_n
        (by norm_num) (by norm_num) (by norm_num)
        (by simp only [mem_insert, mem_singleton]; norm_num)
        (dvd_pow_add_one (by push_cast; reduce_mod_char)))
      (sieve_2223 (d := 16) (r := 193) hn hSmall2223 prime_44523687870483267551166497 h445_n
        (by norm_num) (by norm_num) (by norm_num)
        (by simp only [mem_insert, mem_singleton]; norm_num)
        (dvd_pow_add_one (by push_cast; reduce_mod_char)))
      (sieve_2223 (d := 32) (r := 577) hn hSmall2223 prime_44523687870483267551166497 h445_n
        (by norm_num) (by norm_num) (by norm_num)
        (by simp only [mem_insert, mem_singleton]; norm_num)
        (dvd_pow_add_one (by push_cast; reduce_mod_char)))
      (sieve_2223 (d := 64) (r := 641) hn hSmall2223 prime_44523687870483267551166497 h445_n
        (by norm_num) (by norm_num) (by norm_num)
        (by simp only [mem_insert, mem_singleton]; norm_num)
        (dvd_pow_add_one (by push_cast; reduce_mod_char)))
      (sieve_2223 (d := 128) (r := 257) hn hSmall2223 prime_44523687870483267551166497 h445_n
        (by norm_num) (by norm_num) (by norm_num)
        (by simp only [mem_insert, mem_singleton]; norm_num)
        (dvd_pow_add_one (by push_cast; reduce_mod_char)))
  rcases hB_split with hB_mod | hB_div
  · rcases h445_split with h445_mod | h445_div
    · exact (hA1 n hn hnsf S hS hadm6540 hadm2 h3 h5 h7 h19 h31 h223 h607 hEnl hSmall2223 hBud
        hthick hc6 hc29 hsub6 hDvd ha256 h19a hA8 hAquot h596_div16 h230_div8 h570_div8
        hB_mod h445_mod).trans ((le_max_left A1 A2).trans (le_max_left _ _))
    · exact (hA2 n hn hnsf S hS hadm6540 hadm2 h3 h5 h7 h19 h31 h223 h607 hEnl hSmall2223 hBud
        hthick hc6 hc29 hsub6 hDvd ha256 h19a hA8 hAquot h596_div16 h230_div8 h570_div8
        hB_mod h445_div).trans ((le_max_right A1 A2).trans (le_max_left _ _))
  · rcases h445_split with h445_mod | h445_div
    · exact (hA3 n hn hnsf S hS hadm6540 hadm2 h3 h5 h7 h19 h31 h223 h607 hEnl hSmall2223 hBud
        hthick hc6 hc29 hsub6 hDvd ha256 h19a hA8 hAquot h596_div16 h230_div8 h570_div8
        hB_div h445_mod).trans ((le_max_left A3 A4).trans (le_max_right _ _))
    · exact (hA4 n hn hnsf S hS hadm6540 hadm2 h3 h5 h7 h19 h31 h223 h607 hEnl hSmall2223 hBud
        hthick hc6 hc29 hsub6 hDvd ha256 h19a hA8 hAquot h596_div16 h230_div8 h570_div8
        hB_div h445_div).trans ((le_max_right A3 A4).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H3_R1_H1_R1
