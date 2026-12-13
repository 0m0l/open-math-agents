import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.LucasPrimality

/-!
# Elimination of dyadic strata e % 64 = 32 and e % 2048 = 1024 and small 3-mod-8 exponent factors

Reduction of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1`
(the repeated-`23` core with `e % 32 = 0`, `e % 4096 != 0`, `a % 4 = 2`, and `(a / 2).minFac % 8 = 3`).

We prove unconditionally:
1. Dyadic and odd-multiple half-period eliminations on `e = n.factorization 23`:
   - `e % 64 != 32` (`64 | e`), via `257 | 1 + 23 ^ 32` and `3 | 257 + 1` colliding with `5 in P`,
   - `e % 2048 != 1024`, via `71786497 | 1 + 23 ^ 1024` and `7 | 71786497 + 1` colliding with `13 in P`,
   - `e % 384 != 192` (`2689`), `e % 640 != 320` (`641`), `e % 896 != 448` (`4481`),
     `e % 768 != 384` (`769`), and `e % 2560 != 1280` (`25601`).
2. Lower bound `131 <= (padicValNat 2 n / 2).minFac`:
   every prime `p < 131` with `p % 8 = 3` (`3, 11, 19, 43, 59, 67, 83, 107`) is ruled out as a
   divisor of `a / 2` via forced prime divisors `13`, `397 -> 199`, `229`, `173`, `1181`, `269`,
   `997 -> 499`, and `857` of `2 ^ (2 * p) + 1`.
3. Since `e % 64 = 0`, `e % 2048 != 1024`, and `e % 4096 != 0`, the 2-adic valuation of `e` lies in
   `{6, 7, 8, 9, 11}`, splitting cleanly into:
   - `H1`: `e % 128 = 64` (with `e % 384 != 192`, `e % 640 != 320`, `e % 896 != 448`),
   - `H2`: `e % 256 = 128` (with `e % 768 != 384`),
   - `H3`: `e % 512 = 256` (with `e % 2560 != 1280`),
   - `H4`: `e % 1024 = 512 ∨ e % 4096 = 2048`.

Credit: @dguera
-/

open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts one_add_pow_dvd_of_odd_mul prime_dvd_prime_pow kernel_balance_one five_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 23) → n.factorization 23 % 128 = 64 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 4 = 2 →
    (∀ q ∈ ({7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), q ∣ n) →
    n.factorization 23 % 384 ≠ 192 →
    n.factorization 23 % 640 ≠ 320 →
    n.factorization 23 % 896 ≠ 448 →
    131 ≤ (padicValNat 2 n / 2).minFac →
    (padicValNat 2 n / 2).minFac % 8 = 3 → (padicValNat 2 n / 2).minFac ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 23) → n.factorization 23 % 256 = 128 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 4 = 2 →
    (∀ q ∈ ({7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), q ∣ n) →
    n.factorization 23 % 768 ≠ 384 →
    131 ≤ (padicValNat 2 n / 2).minFac →
    (padicValNat 2 n / 2).minFac % 8 = 3 → (padicValNat 2 n / 2).minFac ≤ B

def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 23) → n.factorization 23 % 512 = 256 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 4 = 2 →
    (∀ q ∈ ({7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), q ∣ n) →
    n.factorization 23 % 2560 ≠ 1280 →
    131 ≤ (padicValNat 2 n / 2).minFac →
    (padicValNat 2 n / 2).minFac % 8 = 3 → (padicValNat 2 n / 2).minFac ≤ B

def H4 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 23) →
    (n.factorization 23 % 1024 = 512 ∨ n.factorization 23 % 4096 = 2048) →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 4 = 2 →
    (∀ q ∈ ({7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), q ∣ n) →
    n.factorization 23 % 12288 ≠ 6144 →
    n.factorization 23 % 20480 ≠ 10240 →
    n.factorization 23 % 28672 ≠ 14336 →
    n.factorization 23 % 69632 ≠ 34816 →
    n.factorization 23 % 94208 ≠ 47104 →
    n.factorization 23 % 102400 ≠ 51200 →
    131 ≤ (padicValNat 2 n / 2).minFac →
    (padicValNat 2 n / 2).minFac % 8 = 3 → (padicValNat 2 n / 2).minFac ≤ B

theorem natCast_ne_one_zmod {P R : ℕ} (hR1 : 1 < R) (hRP : R < P) :
    ((R : ℕ) : ZMod P) ≠ 1 := by
  intro h
  have h1 : R % P = 1 % P := (ZMod.natCast_eq_natCast_iff' R 1 P).mp (by simpa using h)
  rw [Nat.mod_eq_of_lt hRP, Nat.mod_eq_of_lt (by omega)] at h1
  omega

theorem dvd_one_add_pow_of_eq {q b d e : ℕ} (hq : 1 ≤ q)
    (h : (b : ZMod q) ^ d = ((q - 1 : ℕ) : ZMod q))
    (he : e % (2 * d) = d) : q ∣ 1 + b ^ e := by
  have hdvd : q ∣ 1 + b ^ d := by
    rw [add_comm, ← ZMod.natCast_eq_zero_iff]
    push_cast; rw [h]
    have eq1 : (((q - 1 : ℕ) : ZMod q) + 1) = (((q - 1 + 1 : ℕ) : ZMod q)) := by push_cast; rfl
    rw [eq1, Nat.sub_add_cancel hq, ZMod.natCast_self]
  exact hdvd.trans (one_add_pow_dvd_of_odd_mul (z := b) (e0 := d) he)

theorem dvd_two_pow_add_one_of_eq {q d a : ℕ} (hq : 1 ≤ q)
    (h : (2 : ZMod q) ^ d = ((q - 1 : ℕ) : ZMod q))
    (ha : a % (2 * d) = d) : q ∣ 2 ^ a + 1 := by
  rw [add_comm]
  exact dvd_one_add_pow_of_eq hq h ha

theorem prime_71786497 : Nat.Prime 71786497 := by
  refine lucas_primality 71786497 (5 : ZMod 71786497) ?_ (fun q hq hd => ?_)
  · rw [show 71786497 - 1 = 71786496 from by norm_num]; reduce_mod_char
  · have e : 71786497 - 1 = [2 ^ 13, 3 ^ 1, 23 ^ 1, 127 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (71786497 - 1) / 2 = 35893248 from by norm_num]
      have h2 : (5 : ZMod 71786497) ^ 35893248 = ((71786496 : ℕ) : ZMod 71786497) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (71786497 - 1) / 3 = 23928832 from by norm_num]
      have h2 : (5 : ZMod 71786497) ^ 23928832 = ((57357966 : ℕ) : ZMod 71786497) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (71786497 - 1) / 23 = 3121152 from by norm_num]
      have h2 : (5 : ZMod 71786497) ^ 3121152 = ((37314821 : ℕ) : ZMod 71786497) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (71786497 - 1) / 127 = 565248 from by norm_num]
      have h2 : (5 : ZMod 71786497) ^ 565248 = ((27437674 : ℕ) : ZMod 71786497) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem exponent_23_exclusions {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hE : (2 ^ a + 1) * (1 + 23 ^ e) * (∏ q ∈ P, (q + 1)) =
      2 ^ (a + 1) * 23 ^ e * ∏ q ∈ P, q)
    (ha : a % 4 = 2) (h13 : 13 ∈ P) :
    e % 64 ≠ 32 ∧
    e % 2048 ≠ 1024 ∧
    e % 384 ≠ 192 ∧
    e % 640 ≠ 320 ∧
    e % 896 ≠ 448 ∧
    e % 768 ≠ 384 ∧
    e % 2560 ≠ 1280 := by
  obtain ⟨_, hRoot2, hUnique, hBinary, _, _, hSeed, _⟩ :=
    facts (m := a) (K := 23 ^ e) (K' := 1 + 23 ^ e) hP
      (prime_dvd_prime_pow (e := e) (by decide : Nat.Prime 23)) hE
  have h5 := five_dvd_two_pow_add_one ha
  have h5P : 5 ∈ P := hRoot2 5 (by norm_num) (by decide) (by decide) h5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro he
    have hs := dvd_one_add_pow_of_eq (q := 257) (b := 23) (d := 32) (by norm_num)
      (by push_cast; reduce_mod_char) he
    have hq := hSeed 257 (by norm_num) (by decide) (by decide) hs
    exact (by decide : (257 : ℕ) ≠ 5)
      (hUnique 3 (by norm_num) (by decide) (by decide) 257 hq 5 h5P (by norm_num) (by norm_num))
  · intro he
    have hs := dvd_one_add_pow_of_eq (q := 71786497) (b := 23) (d := 1024) (by norm_num)
      (by push_cast; reduce_mod_char) he
    have hq := hSeed 71786497 prime_71786497 (by decide) (by decide) hs
    exact (by norm_num : (71786497 : ℕ) ≠ 13)
      (hUnique 7 (by norm_num) (by decide) (by decide) 71786497 hq 13 h13 (by norm_num) (by norm_num))
  · intro he
    have hs := dvd_one_add_pow_of_eq (q := 2689) (b := 23) (d := 192) (by norm_num)
      (by push_cast; reduce_mod_char) he
    have hq := hSeed 2689 (by norm_num) (by decide) (by decide) hs
    exact hBinary 5 (by norm_num) (by decide) (by decide) h5 2689 hq (by norm_num)
  · intro he
    have hs := dvd_one_add_pow_of_eq (q := 641) (b := 23) (d := 320) (by norm_num)
      (by push_cast; reduce_mod_char) he
    have hq := hSeed 641 (by norm_num) (by decide) (by decide) hs
    exact (by decide : (641 : ℕ) ≠ 5)
      (hUnique 3 (by norm_num) (by decide) (by decide) 641 hq 5 h5P (by norm_num) (by norm_num))
  · intro he
    have hs := dvd_one_add_pow_of_eq (q := 4481) (b := 23) (d := 448) (by norm_num)
      (by push_cast; reduce_mod_char) he
    have hq := hSeed 4481 (by norm_num) (by decide) (by decide) hs
    exact (by norm_num : (4481 : ℕ) ≠ 5)
      (hUnique 3 (by norm_num) (by decide) (by decide) 4481 hq 5 h5P (by norm_num) (by norm_num))
  · intro he
    have hs := dvd_one_add_pow_of_eq (q := 769) (b := 23) (d := 384) (by norm_num)
      (by push_cast; reduce_mod_char) he
    have hq := hSeed 769 (by norm_num) (by decide) (by decide) hs
    exact hBinary 5 (by norm_num) (by decide) (by decide) h5 769 hq (by norm_num)
  · intro he
    have hs := dvd_one_add_pow_of_eq (q := 25601) (b := 23) (d := 1280) (by norm_num)
      (by push_cast; reduce_mod_char) he
    have hq := hSeed 25601 (by norm_num) (by decide) (by decide) hs
    exact (by norm_num : (25601 : ℕ) ≠ 5)
      (hUnique 3 (by norm_num) (by decide) (by decide) 25601 hq 5 h5P (by norm_num) (by norm_num))

theorem odd_div_mod_of_dvd {a p : ℕ} (hp_pos : 0 < p) (ha : a % 4 = 2) (hp : p ∣ a / 2) :
    a % (2 * (2 * p)) = 2 * p := by
  obtain ⟨k, hk⟩ := hp
  have ha2_odd : (a / 2) % 2 = 1 := by omega
  have ha_eq : a = 2 * (a / 2) := by omega
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exfalso
    have hmul : a / 2 = 2 * (p * m) := by rw [hk]; ring
    omega
  · have heq : a = 2 * p + (2 * (2 * p)) * m := by rw [ha_eq, hk]; ring
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem minFac_ge_131 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hE : (2 ^ a + 1) * (1 + 23 ^ e) * (∏ q ∈ P, (q + 1)) =
      2 ^ (a + 1) * 23 ^ e * ∏ q ∈ P, q)
    (ha : a % 4 = 2) (h103 : 103 ∈ P)
    (hm8 : (a / 2).minFac % 8 = 3) :
    131 ≤ (a / 2).minFac := by
  obtain ⟨hStep, hRoot2, hUnique, hBinary, _, _, _, _⟩ :=
    facts (m := a) (K := 23 ^ e) (K' := 1 + 23 ^ e) hP
      (prime_dvd_prime_pow (e := e) (by decide : Nat.Prime 23)) hE
  have h5 := five_dvd_two_pow_add_one ha
  have h5P : 5 ∈ P := hRoot2 5 (by norm_num) (by decide) (by decide) h5
  set p := (a / 2).minFac
  have hp_ne1 : a / 2 ≠ 1 := fun h1 => by
    have hp1 : p = 1 := by dsimp [p]; rw [h1, Nat.minFac_one]
    omega
  have hpp : p.Prime := Nat.minFac_prime hp_ne1
  have hpdvd : p ∣ a / 2 := Nat.minFac_dvd (a / 2)
  have hmod := odd_div_mod_of_dvd hpp.pos ha hpdvd
  by_contra hlt
  have hj : p = 8 * (p / 8) + 3 := by omega
  have hjle : p / 8 ≤ 15 := by omega
  generalize p / 8 = j at hj hjle
  interval_cases j
  · rw [hj] at hmod
    have hd := dvd_two_pow_add_one_of_eq (q := 13) (d := 6) (by norm_num)
      (by push_cast; reduce_mod_char) hmod
    exact hBinary 13 (by norm_num) (by decide) (by decide) hd 103 h103 (by norm_num)
  · rw [hj] at hmod
    have hd := dvd_two_pow_add_one_of_eq (q := 397) (d := 22) (by norm_num)
      (by push_cast; reduce_mod_char) hmod
    have h397 := hRoot2 397 (by norm_num) (by decide) (by decide) hd
    have h199 := hStep 199 (by norm_num) (by decide) (by decide) 397 h397 (by norm_num)
    exact hBinary 5 (by norm_num) (by decide) (by decide) h5 199 h199 (by norm_num)
  · rw [hj] at hmod
    have hd := dvd_two_pow_add_one_of_eq (q := 229) (d := 38) (by norm_num)
      (by push_cast; reduce_mod_char) hmod
    have h229 := hRoot2 229 (by norm_num) (by decide) (by decide) hd
    exact hBinary 5 (by norm_num) (by decide) (by decide) h5 229 h229 (by norm_num)
  · rw [hj] at hpp; norm_num at hpp
  · rw [hj] at hpp; norm_num at hpp
  · rw [hj] at hmod
    have hd := dvd_two_pow_add_one_of_eq (q := 173) (d := 86) (by norm_num)
      (by push_cast; reduce_mod_char) hmod
    have h173 := hRoot2 173 (by norm_num) (by decide) (by decide) hd
    exact (by norm_num : (173 : ℕ) ≠ 5)
      (hUnique 3 (by norm_num) (by decide) (by decide) 173 h173 5 h5P (by norm_num) (by norm_num))
  · rw [hj] at hpp; norm_num at hpp
  · rw [hj] at hmod
    have hd := dvd_two_pow_add_one_of_eq (q := 1181) (d := 118) (by norm_num)
      (by push_cast; reduce_mod_char) hmod
    have h1181 := hRoot2 1181 (by norm_num) (by decide) (by decide) hd
    exact (by norm_num : (1181 : ℕ) ≠ 5)
      (hUnique 3 (by norm_num) (by decide) (by decide) 1181 h1181 5 h5P (by norm_num) (by norm_num))
  · rw [hj] at hmod
    have hd := dvd_two_pow_add_one_of_eq (q := 269) (d := 134) (by norm_num)
      (by push_cast; reduce_mod_char) hmod
    have h269 := hRoot2 269 (by norm_num) (by decide) (by decide) hd
    exact (by norm_num : (269 : ℕ) ≠ 5)
      (hUnique 3 (by norm_num) (by decide) (by decide) 269 h269 5 h5P (by norm_num) (by norm_num))
  · rw [hj] at hpp; norm_num at hpp
  · rw [hj] at hmod
    have hd := dvd_two_pow_add_one_of_eq (q := 997) (d := 166) (by norm_num)
      (by push_cast; reduce_mod_char) hmod
    have h997 := hRoot2 997 (by norm_num) (by decide) (by decide) hd
    have h499 := hStep 499 (by norm_num) (by decide) (by decide) 997 h997 (by norm_num)
    exact hBinary 5 (by norm_num) (by decide) (by decide) h5 499 h499 (by norm_num)
  · rw [hj] at hpp; norm_num at hpp
  · rw [hj] at hpp; norm_num at hpp
  · rw [hj] at hmod
    have hd := dvd_two_pow_add_one_of_eq (q := 857) (d := 214) (by norm_num)
      (by push_cast; reduce_mod_char) hmod
    have h857 := hRoot2 857 (by norm_num) (by decide) (by decide) hd
    exact (by norm_num : (857 : ℕ) ≠ 5)
      (hUnique 3 (by norm_num) (by decide) (by decide) 857 h857 5 h5P (by norm_num) (by norm_num))
  · rw [hj] at hpp; norm_num at hpp
  · rw [hj] at hpp; norm_num at hpp

theorem step_mod_or_dvd {x d : ℕ} (hd : 0 < d) (h : d ∣ x) :
    x % (2 * d) = d ∨ 2 * d ∣ x := by
  obtain ⟨k, rfl⟩ := h
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact Or.inr ⟨m, by ring⟩
  · left
    have heq : d * (2 * m + 1) = d + (2 * d) * m := by ring
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem split_dyadic_strata {e : ℕ}
    (he32 : e % 32 = 0) (hne32 : e % 64 ≠ 32) (hne1024 : e % 2048 ≠ 1024)
    (hne4096 : e % 4096 ≠ 0) :
    e % 128 = 64 ∨ e % 256 = 128 ∨ e % 512 = 256 ∨
      (e % 1024 = 512 ∨ e % 4096 = 2048) := by
  have d32 : 32 ∣ e := Nat.dvd_of_mod_eq_zero he32
  have d64 : 64 ∣ e := (step_mod_or_dvd (by decide) d32).resolve_left hne32
  rcases step_mod_or_dvd (by decide) d64 with h64 | d128
  · exact Or.inl h64
  rcases step_mod_or_dvd (by decide) d128 with h128 | d256
  · exact Or.inr (Or.inl h128)
  rcases step_mod_or_dvd (by decide) d256 with h256 | d512
  · exact Or.inr (Or.inr (Or.inl h256))
  rcases step_mod_or_dvd (by decide) d512 with h512 | d1024
  · exact Or.inr (Or.inr (Or.inr (Or.inl h512)))
  have d2048 : 2048 ∣ e := (step_mod_or_dvd (by decide) d1024).resolve_left hne1024
  rcases step_mod_or_dvd (by decide) d2048 with h2048 | ⟨m, hm⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr h2048)))
  · exfalso
    apply hne4096
    rw [hm, Nat.mul_mod_right]

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  rintro ⟨B1, h1⟩ ⟨B2, h2⟩ ⟨B3, h3⟩ ⟨B4, h4⟩
  refine ⟨max (max B1 B2) (max B3 B4), ?_⟩
  intro n hn hs he32 h20 h28 ha4 hCore hne4096 h6144 h10240 h14336 h34816 h47104 h51200 hp8
  obtain ⟨h23, hSimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have h23P : 23 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h23, hn.2.ne'⟩
  obtain ⟨hP, hE⟩ := kernel_balance_one hn h23P (by decide) hSimple
  rw [Nat.factorization_def n Nat.prime_two] at hE
  have h103 : 103 ∈ (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ ({23} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr
      ⟨by norm_num, hCore 103 (by simp), hn.2.ne'⟩⟩, by simp⟩
  have h13 : 13 ∈ (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ ({23} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr
      ⟨by norm_num, hCore 13 (by simp), hn.2.ne'⟩⟩, by simp⟩
  obtain ⟨hne32, hne1024, h192, h320, h448, h384, h1280⟩ :=
    exponent_23_exclusions (a := padicValNat 2 n) (e := n.factorization 23) hP hE ha4 h13
  have hp131 : 131 ≤ (padicValNat 2 n / 2).minFac :=
    minFac_ge_131 (a := padicValNat 2 n) (e := n.factorization 23) hP hE ha4 h103 hp8
  rcases split_dyadic_strata he32 hne32 hne1024 hne4096 with he64 | he128 | he256 | heHigh
  · exact (h1 n hn hs he64 h20 h28 ha4 hCore h192 h320 h448 hp131 hp8).trans
      ((le_max_left B1 B2).trans (le_max_left _ _))
  · exact (h2 n hn hs he128 h20 h28 ha4 hCore h384 hp131 hp8).trans
      ((le_max_right B1 B2).trans (le_max_left _ _))
  · exact (h3 n hn hs he256 h20 h28 ha4 hCore h1280 hp131 hp8).trans
      ((le_max_left B3 B4).trans (le_max_right _ _))
  · exact (h4 n hn hs heHigh h20 h28 ha4 hCore h6144 h10240 h14336 h34816 h47104 h51200 hp131 hp8).trans
      ((le_max_right B3 B4).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
