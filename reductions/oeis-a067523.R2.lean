import OMAStatements.S_oeis_a067523
import Mathlib

/-! # Reduction oeis-a067523.R2 of A067523

The conjecture: every `s ≥ 2` with `s = 3` or `3 ∤ s` is the decimal digit sum of a prime.

This file proves the whole finite range `2 ≤ s ≤ 200` inside the file. For each admissible `s` in
that range an explicit prime witness `p` with digit sum `s` is given:

* for `s ≤ 88` the witness is a prime below `10 ^ 10`, its primality checked by `norm_num`;
* for `s > 88` the witness is a prime whose predecessor `p - 1` is fully factored into primes
  below `10 ^ 9`; primality is certified by `lucas_primality` with an explicit primitive-root
  witness `a` and the exponents computed by `reduce_mod_char` (fast modular exponentiation).

The digit sums are checked by `decide`. The tail `s > 200` is split by the residue class of `s`
modulo `3` (`1` and `2`; the class `0` is impossible for a prime `p > 3`, because `10 ≡ 1 (mod 3)`
so `p ≡` its digit sum `(mod 3)`).

The decomposition is:
* `H1` : every `s > 200` with `s % 3 = 1` is a digit sum of a prime;
* `H2` : every `s > 200` with `s % 3 = 2` is a digit sum of a prime.

`main` combines the finite table with `H1` and `H2`. -/

namespace OMA.R_oeis_a067523_R2

/-- Digit sums `s > 200` in the class `1 mod 3`. -/
def H1 : Prop :=
  ∀ s : ℕ, 200 < s → s % 3 = 1 → ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = s

/-- Digit sums `s > 200` in the class `2 mod 3`. -/
def H2 : Prop :=
  ∀ s : ℕ, 200 < s → s % 3 = 2 → ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = s

section

private lemma prime_dvd_list_prod {q : ℕ} (hq : q.Prime) :
    ∀ {L : List ℕ}, q ∣ L.prod → ∃ x ∈ L, q ∣ x
  | [], h => by
      rw [List.prod_nil] at h
      exact absurd (Nat.dvd_one.mp h) hq.ne_one
  | x :: t, h => by
      rw [List.prod_cons] at h
      rcases hq.dvd_mul.mp h with hx | ht
      · exact ⟨x, List.mem_cons_self .., hx⟩
      · obtain ⟨y, hy, hqy⟩ := prime_dvd_list_prod hq ht
        exact ⟨y, List.mem_cons_of_mem _ hy, hqy⟩

private lemma prime_of_cert {p : ℕ} (a : ZMod p) (L : List ℕ)
    (hL : ∀ q ∈ L, q.Prime) (hprod : L.prod = p - 1)
    (ha : a ^ (p - 1) = 1) (hne : ∀ q ∈ L, a ^ ((p - 1) / q) ≠ 1) : p.Prime := by
  refine lucas_primality p a ha ?_
  intro q hq hqd
  have hdvd : q ∣ L.prod := by rw [hprod]; exact hqd
  obtain ⟨x, hx, hqx⟩ := prime_dvd_list_prod hq hdvd
  have hprime : x.Prime := hL x hx
  have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq hprime).mp hqx
  subst q
  exact hne x hx

set_option maxRecDepth 1000000 in
private lemma w_2 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 2 :=
  ⟨2, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_3 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 3 :=
  ⟨3, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_4 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 4 :=
  ⟨31, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_5 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 5 :=
  ⟨5, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_7 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 7 :=
  ⟨7, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_8 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 8 :=
  ⟨53, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_10 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 10 :=
  ⟨73, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_11 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 11 :=
  ⟨83, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_13 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 13 :=
  ⟨67, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_14 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 14 :=
  ⟨59, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_16 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 16 :=
  ⟨97, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_17 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 17 :=
  ⟨89, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_19 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 19 :=
  ⟨199, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_20 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 20 :=
  ⟨479, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_22 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 22 :=
  ⟨769, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_23 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 23 :=
  ⟨797, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_25 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 25 :=
  ⟨997, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_26 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 26 :=
  ⟨1889, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_28 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 28 :=
  ⟨1999, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_29 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 29 :=
  ⟨2999, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_31 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 31 :=
  ⟨4999, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_32 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 32 :=
  ⟨6899, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_34 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 34 :=
  ⟨47599, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_35 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 35 :=
  ⟨8999, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_37 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 37 :=
  ⟨67987, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_38 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 38 :=
  ⟨58997, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_40 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 40 :=
  ⟨89779, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_41 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 41 :=
  ⟨59999, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_43 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 43 :=
  ⟨79999, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_44 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 44 :=
  ⟨98999, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_46 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 46 :=
  ⟨289999, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_47 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 47 :=
  ⟨668999, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_49 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 49 :=
  ⟨787999, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_50 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 50 :=
  ⟨599999, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_52 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 52 :=
  ⟨799999, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_53 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 53 :=
  ⟨989999, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_55 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 55 :=
  ⟨8659999, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_56 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 56 :=
  ⟨2999999, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_58 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 58 :=
  ⟨6988999, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_59 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 59 :=
  ⟨8999699, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_61 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 61 :=
  ⟨8989999, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_62 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 62 :=
  ⟨9899999, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_64 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 64 :=
  ⟨19999999, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_65 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 65 :=
  ⟨29999999, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_67 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 67 :=
  ⟨77899999, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_68 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 68 :=
  ⟨97889999, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_70 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 70 :=
  ⟨718999999, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_71 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 71 :=
  ⟨99899999, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_73 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 73 :=
  ⟨289999999, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_74 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 74 :=
  ⟨389999999, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_76 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 76 :=
  ⟨897898999, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_77 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 77 :=
  ⟨788999999, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_79 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 79 :=
  ⟨898999999, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_80 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 80 :=
  ⟨998999999, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_82 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 82 :=
  ⟨9796889899, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_83 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 83 :=
  ⟨8579999999, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_85 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 85 :=
  ⟨7699999999, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_86 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 86 :=
  ⟨7979999999, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma w_88 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 88 :=
  ⟨9989899999, by norm_num, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_89 : Nat.Prime 67689899999 := by
  refine prime_of_cert (a := (7 : ZMod 67689899999)) [2, 7, 12281, 393697] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rw [show (7 : ZMod 67689899999) ^ ((67689899999 - 1) / 2) = (67689899998 : ZMod 67689899999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 67689899999) ^ ((67689899999 - 1) / 7) = (62740923670 : ZMod 67689899999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 67689899999) ^ ((67689899999 - 1) / 12281) = (60032864535 : ZMod 67689899999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 67689899999) ^ ((67689899999 - 1) / 393697) = (54360207253 : ZMod 67689899999) by reduce_mod_char]
      decide

private lemma w_89 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 89 :=
  ⟨67689899999, prime_89, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_91 : Nat.Prime 28999999999 := by
  refine prime_of_cert (a := (3 : ZMod 28999999999)) [2, 3, 3, 3, 537037037] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rw [show (3 : ZMod 28999999999) ^ ((28999999999 - 1) / 2) = (28999999998 : ZMod 28999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 28999999999) ^ ((28999999999 - 1) / 3) = (11807955098 : ZMod 28999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 28999999999) ^ ((28999999999 - 1) / 3) = (11807955098 : ZMod 28999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 28999999999) ^ ((28999999999 - 1) / 3) = (11807955098 : ZMod 28999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 28999999999) ^ ((28999999999 - 1) / 537037037) = (12035391728 : ZMod 28999999999) by reduce_mod_char]
      decide

private lemma w_91 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 91 :=
  ⟨28999999999, prime_91, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_92 : Nat.Prime 68988899999 := by
  refine prime_of_cert (a := (13 : ZMod 68988899999)) [2, 22619, 1525021] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · rw [show (13 : ZMod 68988899999) ^ ((68988899999 - 1) / 2) = (68988899998 : ZMod 68988899999) by reduce_mod_char]
      decide
    · rw [show (13 : ZMod 68988899999) ^ ((68988899999 - 1) / 22619) = (31138887505 : ZMod 68988899999) by reduce_mod_char]
      decide
    · rw [show (13 : ZMod 68988899999) ^ ((68988899999 - 1) / 1525021) = (38676001913 : ZMod 68988899999) by reduce_mod_char]
      decide

private lemma w_92 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 92 :=
  ⟨68988899999, prime_92, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_94 : Nat.Prime 96988999999 := by
  refine prime_of_cert (a := (3 : ZMod 96988999999)) [2, 3, 11, 17, 86442959] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rw [show (3 : ZMod 96988999999) ^ ((96988999999 - 1) / 2) = (96988999998 : ZMod 96988999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 96988999999) ^ ((96988999999 - 1) / 3) = (44449314930 : ZMod 96988999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 96988999999) ^ ((96988999999 - 1) / 11) = (7799448969 : ZMod 96988999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 96988999999) ^ ((96988999999 - 1) / 17) = (18907262265 : ZMod 96988999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 96988999999) ^ ((96988999999 - 1) / 86442959) = (59426831034 : ZMod 96988999999) by reduce_mod_char]
      decide

private lemma w_94 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 94 :=
  ⟨96988999999, prime_94, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_95 : Nat.Prime 59999999999 := by
  refine prime_of_cert (a := (7 : ZMod 59999999999)) [2, 2113, 3767, 3769] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rw [show (7 : ZMod 59999999999) ^ ((59999999999 - 1) / 2) = (59999999998 : ZMod 59999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 59999999999) ^ ((59999999999 - 1) / 2113) = (54318368457 : ZMod 59999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 59999999999) ^ ((59999999999 - 1) / 3767) = (37118865607 : ZMod 59999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 59999999999) ^ ((59999999999 - 1) / 3769) = (14211697262 : ZMod 59999999999) by reduce_mod_char]
      decide

private lemma w_95 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 95 :=
  ⟨59999999999, prime_95, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_97 : Nat.Prime 79999999999 := by
  refine prime_of_cert (a := (6 : ZMod 79999999999)) [2, 3, 163, 409, 199999] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rw [show (6 : ZMod 79999999999) ^ ((79999999999 - 1) / 2) = (79999999998 : ZMod 79999999999) by reduce_mod_char]
      decide
    · rw [show (6 : ZMod 79999999999) ^ ((79999999999 - 1) / 3) = (55327869618 : ZMod 79999999999) by reduce_mod_char]
      decide
    · rw [show (6 : ZMod 79999999999) ^ ((79999999999 - 1) / 163) = (28598365934 : ZMod 79999999999) by reduce_mod_char]
      decide
    · rw [show (6 : ZMod 79999999999) ^ ((79999999999 - 1) / 409) = (1896934337 : ZMod 79999999999) by reduce_mod_char]
      decide
    · rw [show (6 : ZMod 79999999999) ^ ((79999999999 - 1) / 199999) = (1240985016 : ZMod 79999999999) by reduce_mod_char]
      decide

private lemma w_97 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 97 :=
  ⟨79999999999, prime_97, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_98 : Nat.Prime 98999999999 := by
  refine prime_of_cert (a := (17 : ZMod 98999999999)) [2, 23, 673, 3197881] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rw [show (17 : ZMod 98999999999) ^ ((98999999999 - 1) / 2) = (98999999998 : ZMod 98999999999) by reduce_mod_char]
      decide
    · rw [show (17 : ZMod 98999999999) ^ ((98999999999 - 1) / 23) = (17475714796 : ZMod 98999999999) by reduce_mod_char]
      decide
    · rw [show (17 : ZMod 98999999999) ^ ((98999999999 - 1) / 673) = (31354910476 : ZMod 98999999999) by reduce_mod_char]
      decide
    · rw [show (17 : ZMod 98999999999) ^ ((98999999999 - 1) / 3197881) = (39020778693 : ZMod 98999999999) by reduce_mod_char]
      decide

private lemma w_98 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 98 :=
  ⟨98999999999, prime_98, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_100 : Nat.Prime 398989999999 := by
  refine prime_of_cert (a := (3 : ZMod 398989999999)) [2, 3, 3, 29, 1607, 475637] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (3 : ZMod 398989999999) ^ ((398989999999 - 1) / 2) = (398989999998 : ZMod 398989999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 398989999999) ^ ((398989999999 - 1) / 3) = (189377885837 : ZMod 398989999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 398989999999) ^ ((398989999999 - 1) / 3) = (189377885837 : ZMod 398989999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 398989999999) ^ ((398989999999 - 1) / 29) = (282999001437 : ZMod 398989999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 398989999999) ^ ((398989999999 - 1) / 1607) = (200590501214 : ZMod 398989999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 398989999999) ^ ((398989999999 - 1) / 475637) = (188841281217 : ZMod 398989999999) by reduce_mod_char]
      decide

private lemma w_100 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 100 :=
  ⟨398989999999, prime_100, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_101 : Nat.Prime 569999999999 := by
  refine prime_of_cert (a := (22 : ZMod 569999999999)) [2, 11, 13, 89, 22393337] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rw [show (22 : ZMod 569999999999) ^ ((569999999999 - 1) / 2) = (569999999998 : ZMod 569999999999) by reduce_mod_char]
      decide
    · rw [show (22 : ZMod 569999999999) ^ ((569999999999 - 1) / 11) = (27553829509 : ZMod 569999999999) by reduce_mod_char]
      decide
    · rw [show (22 : ZMod 569999999999) ^ ((569999999999 - 1) / 13) = (496131159561 : ZMod 569999999999) by reduce_mod_char]
      decide
    · rw [show (22 : ZMod 569999999999) ^ ((569999999999 - 1) / 89) = (439576729486 : ZMod 569999999999) by reduce_mod_char]
      decide
    · rw [show (22 : ZMod 569999999999) ^ ((569999999999 - 1) / 22393337) = (551525188665 : ZMod 569999999999) by reduce_mod_char]
      decide

private lemma w_101 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 101 :=
  ⟨569999999999, prime_101, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_103 : Nat.Prime 868999999999 := by
  refine prime_of_cert (a := (3 : ZMod 868999999999)) [2, 3, 13, 23971, 464771] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rw [show (3 : ZMod 868999999999) ^ ((868999999999 - 1) / 2) = (868999999998 : ZMod 868999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 868999999999) ^ ((868999999999 - 1) / 3) = (246034501816 : ZMod 868999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 868999999999) ^ ((868999999999 - 1) / 13) = (4345934091 : ZMod 868999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 868999999999) ^ ((868999999999 - 1) / 23971) = (537326395639 : ZMod 868999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 868999999999) ^ ((868999999999 - 1) / 464771) = (218669150253 : ZMod 868999999999) by reduce_mod_char]
      decide

private lemma w_103 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 103 :=
  ⟨868999999999, prime_103, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_104 : Nat.Prime 959999999999 := by
  refine prime_of_cert (a := (31 : ZMod 959999999999)) [2, 13, 61, 167, 3624529] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rw [show (31 : ZMod 959999999999) ^ ((959999999999 - 1) / 2) = (959999999998 : ZMod 959999999999) by reduce_mod_char]
      decide
    · rw [show (31 : ZMod 959999999999) ^ ((959999999999 - 1) / 13) = (704330257639 : ZMod 959999999999) by reduce_mod_char]
      decide
    · rw [show (31 : ZMod 959999999999) ^ ((959999999999 - 1) / 61) = (240296405347 : ZMod 959999999999) by reduce_mod_char]
      decide
    · rw [show (31 : ZMod 959999999999) ^ ((959999999999 - 1) / 167) = (935895233163 : ZMod 959999999999) by reduce_mod_char]
      decide
    · rw [show (31 : ZMod 959999999999) ^ ((959999999999 - 1) / 3624529) = (64484935776 : ZMod 959999999999) by reduce_mod_char]
      decide

private lemma w_104 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 104 :=
  ⟨959999999999, prime_104, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_106 : Nat.Prime 899999998999 := by
  refine prime_of_cert (a := (15 : ZMod 899999998999)) [2, 3, 7499, 20002667] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rw [show (15 : ZMod 899999998999) ^ ((899999998999 - 1) / 2) = (899999998998 : ZMod 899999998999) by reduce_mod_char]
      decide
    · rw [show (15 : ZMod 899999998999) ^ ((899999998999 - 1) / 3) = (567757793723 : ZMod 899999998999) by reduce_mod_char]
      decide
    · rw [show (15 : ZMod 899999998999) ^ ((899999998999 - 1) / 7499) = (404958310105 : ZMod 899999998999) by reduce_mod_char]
      decide
    · rw [show (15 : ZMod 899999998999) ^ ((899999998999 - 1) / 20002667) = (672590760953 : ZMod 899999998999) by reduce_mod_char]
      decide

private lemma w_106 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 106 :=
  ⟨899999998999, prime_106, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_107 : Nat.Prime 999998999999 := by
  refine prime_of_cert (a := (17 : ZMod 999998999999)) [2, 31, 101, 127, 127, 9901] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (17 : ZMod 999998999999) ^ ((999998999999 - 1) / 2) = (999998999998 : ZMod 999998999999) by reduce_mod_char]
      decide
    · rw [show (17 : ZMod 999998999999) ^ ((999998999999 - 1) / 31) = (492138205862 : ZMod 999998999999) by reduce_mod_char]
      decide
    · rw [show (17 : ZMod 999998999999) ^ ((999998999999 - 1) / 101) = (567639708398 : ZMod 999998999999) by reduce_mod_char]
      decide
    · rw [show (17 : ZMod 999998999999) ^ ((999998999999 - 1) / 127) = (291067143436 : ZMod 999998999999) by reduce_mod_char]
      decide
    · rw [show (17 : ZMod 999998999999) ^ ((999998999999 - 1) / 127) = (291067143436 : ZMod 999998999999) by reduce_mod_char]
      decide
    · rw [show (17 : ZMod 999998999999) ^ ((999998999999 - 1) / 9901) = (469088479477 : ZMod 999998999999) by reduce_mod_char]
      decide

private lemma w_107 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 107 :=
  ⟨999998999999, prime_107, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_109 : Nat.Prime 5968999999999 := by
  refine prime_of_cert (a := (3 : ZMod 5968999999999)) [2, 3, 3, 3, 7, 3863, 4087757] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (3 : ZMod 5968999999999) ^ ((5968999999999 - 1) / 2) = (5968999999998 : ZMod 5968999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 5968999999999) ^ ((5968999999999 - 1) / 3) = (4328389721970 : ZMod 5968999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 5968999999999) ^ ((5968999999999 - 1) / 3) = (4328389721970 : ZMod 5968999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 5968999999999) ^ ((5968999999999 - 1) / 3) = (4328389721970 : ZMod 5968999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 5968999999999) ^ ((5968999999999 - 1) / 7) = (5542838660879 : ZMod 5968999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 5968999999999) ^ ((5968999999999 - 1) / 3863) = (5727827051435 : ZMod 5968999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 5968999999999) ^ ((5968999999999 - 1) / 4087757) = (5769472130103 : ZMod 5968999999999) by reduce_mod_char]
      decide

private lemma w_109 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 109 :=
  ⟨5968999999999, prime_109, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_110 : Nat.Prime 3998999999999 := by
  refine prime_of_cert (a := (7 : ZMod 3998999999999)) [2, 223, 60521, 148153] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rw [show (7 : ZMod 3998999999999) ^ ((3998999999999 - 1) / 2) = (3998999999998 : ZMod 3998999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 3998999999999) ^ ((3998999999999 - 1) / 223) = (3530341238628 : ZMod 3998999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 3998999999999) ^ ((3998999999999 - 1) / 60521) = (470255689036 : ZMod 3998999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 3998999999999) ^ ((3998999999999 - 1) / 148153) = (3580536959688 : ZMod 3998999999999) by reduce_mod_char]
      decide

private lemma w_110 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 110 :=
  ⟨3998999999999, prime_110, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_112 : Nat.Prime 5989999999999 := by
  refine prime_of_cert (a := (7 : ZMod 5989999999999)) [2, 3, 7, 3391, 42058109] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rw [show (7 : ZMod 5989999999999) ^ ((5989999999999 - 1) / 2) = (5989999999998 : ZMod 5989999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 5989999999999) ^ ((5989999999999 - 1) / 3) = (2877241901994 : ZMod 5989999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 5989999999999) ^ ((5989999999999 - 1) / 7) = (228721079940 : ZMod 5989999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 5989999999999) ^ ((5989999999999 - 1) / 3391) = (2906104092134 : ZMod 5989999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 5989999999999) ^ ((5989999999999 - 1) / 42058109) = (1553144951467 : ZMod 5989999999999) by reduce_mod_char]
      decide

private lemma w_112 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 112 :=
  ⟨5989999999999, prime_112, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_113 : Nat.Prime 9698999999999 := by
  refine prime_of_cert (a := (7 : ZMod 9698999999999)) [2, 29, 241, 10937, 63443] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rw [show (7 : ZMod 9698999999999) ^ ((9698999999999 - 1) / 2) = (9698999999998 : ZMod 9698999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 9698999999999) ^ ((9698999999999 - 1) / 29) = (1932768772922 : ZMod 9698999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 9698999999999) ^ ((9698999999999 - 1) / 241) = (3411833492563 : ZMod 9698999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 9698999999999) ^ ((9698999999999 - 1) / 10937) = (7088640836996 : ZMod 9698999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 9698999999999) ^ ((9698999999999 - 1) / 63443) = (6151078388479 : ZMod 9698999999999) by reduce_mod_char]
      decide

private lemma w_113 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 113 :=
  ⟨9698999999999, prime_113, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_115 : Nat.Prime 8998999999999 := by
  refine prime_of_cert (a := (3 : ZMod 8998999999999)) [2, 3, 41, 15727, 2326019] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rw [show (3 : ZMod 8998999999999) ^ ((8998999999999 - 1) / 2) = (8998999999998 : ZMod 8998999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 8998999999999) ^ ((8998999999999 - 1) / 3) = (4298038724852 : ZMod 8998999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 8998999999999) ^ ((8998999999999 - 1) / 41) = (8628867737786 : ZMod 8998999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 8998999999999) ^ ((8998999999999 - 1) / 15727) = (8195336182304 : ZMod 8998999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 8998999999999) ^ ((8998999999999 - 1) / 2326019) = (4664937998596 : ZMod 8998999999999) by reduce_mod_char]
      decide

private lemma w_115 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 115 :=
  ⟨8998999999999, prime_115, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_116 : Nat.Prime 28799999999999 := by
  refine prime_of_cert (a := (7 : ZMod 28799999999999)) [2, 194443, 74057693] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · rw [show (7 : ZMod 28799999999999) ^ ((28799999999999 - 1) / 2) = (28799999999998 : ZMod 28799999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 28799999999999) ^ ((28799999999999 - 1) / 194443) = (20793744089604 : ZMod 28799999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 28799999999999) ^ ((28799999999999 - 1) / 74057693) = (10571443699196 : ZMod 28799999999999) by reduce_mod_char]
      decide

private lemma w_116 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 116 :=
  ⟨28799999999999, prime_116, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_118 : Nat.Prime 58699999999999 := by
  refine prime_of_cert (a := (13 : ZMod 58699999999999)) [2, 3, 3, 3, 7, 123707, 1255313] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (13 : ZMod 58699999999999) ^ ((58699999999999 - 1) / 2) = (58699999999998 : ZMod 58699999999999) by reduce_mod_char]
      decide
    · rw [show (13 : ZMod 58699999999999) ^ ((58699999999999 - 1) / 3) = (40132721856291 : ZMod 58699999999999) by reduce_mod_char]
      decide
    · rw [show (13 : ZMod 58699999999999) ^ ((58699999999999 - 1) / 3) = (40132721856291 : ZMod 58699999999999) by reduce_mod_char]
      decide
    · rw [show (13 : ZMod 58699999999999) ^ ((58699999999999 - 1) / 3) = (40132721856291 : ZMod 58699999999999) by reduce_mod_char]
      decide
    · rw [show (13 : ZMod 58699999999999) ^ ((58699999999999 - 1) / 7) = (33172717999989 : ZMod 58699999999999) by reduce_mod_char]
      decide
    · rw [show (13 : ZMod 58699999999999) ^ ((58699999999999 - 1) / 123707) = (22480321660308 : ZMod 58699999999999) by reduce_mod_char]
      decide
    · rw [show (13 : ZMod 58699999999999) ^ ((58699999999999 - 1) / 1255313) = (55859803767606 : ZMod 58699999999999) by reduce_mod_char]
      decide

private lemma w_118 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 118 :=
  ⟨58699999999999, prime_118, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_119 : Nat.Prime 58899899999999 := by
  refine prime_of_cert (a := (7 : ZMod 58899899999999)) [2, 19, 71, 5651, 3863201] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rw [show (7 : ZMod 58899899999999) ^ ((58899899999999 - 1) / 2) = (58899899999998 : ZMod 58899899999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 58899899999999) ^ ((58899899999999 - 1) / 19) = (53444224126944 : ZMod 58899899999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 58899899999999) ^ ((58899899999999 - 1) / 71) = (17317631209120 : ZMod 58899899999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 58899899999999) ^ ((58899899999999 - 1) / 5651) = (48666752793403 : ZMod 58899899999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 58899899999999) ^ ((58899899999999 - 1) / 3863201) = (57858980316833 : ZMod 58899899999999) by reduce_mod_char]
      decide

private lemma w_119 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 119 :=
  ⟨58899899999999, prime_119, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_121 : Nat.Prime 69799999999999 := by
  refine prime_of_cert (a := (6 : ZMod 69799999999999)) [2, 3, 191, 100769, 604427] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rw [show (6 : ZMod 69799999999999) ^ ((69799999999999 - 1) / 2) = (69799999999998 : ZMod 69799999999999) by reduce_mod_char]
      decide
    · rw [show (6 : ZMod 69799999999999) ^ ((69799999999999 - 1) / 3) = (15395701828411 : ZMod 69799999999999) by reduce_mod_char]
      decide
    · rw [show (6 : ZMod 69799999999999) ^ ((69799999999999 - 1) / 191) = (30396469583707 : ZMod 69799999999999) by reduce_mod_char]
      decide
    · rw [show (6 : ZMod 69799999999999) ^ ((69799999999999 - 1) / 100769) = (37440599042214 : ZMod 69799999999999) by reduce_mod_char]
      decide
    · rw [show (6 : ZMod 69799999999999) ^ ((69799999999999 - 1) / 604427) = (25177184090925 : ZMod 69799999999999) by reduce_mod_char]
      decide

private lemma w_121 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 121 :=
  ⟨69799999999999, prime_121, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_122 : Nat.Prime 69989999999999 := by
  refine prime_of_cert (a := (7 : ZMod 69989999999999)) [2, 13, 29, 89, 18371, 56773] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (7 : ZMod 69989999999999) ^ ((69989999999999 - 1) / 2) = (69989999999998 : ZMod 69989999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 69989999999999) ^ ((69989999999999 - 1) / 13) = (3012864694638 : ZMod 69989999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 69989999999999) ^ ((69989999999999 - 1) / 29) = (2080416979321 : ZMod 69989999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 69989999999999) ^ ((69989999999999 - 1) / 89) = (16559236598230 : ZMod 69989999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 69989999999999) ^ ((69989999999999 - 1) / 18371) = (69774780111141 : ZMod 69989999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 69989999999999) ^ ((69989999999999 - 1) / 56773) = (67191243200900 : ZMod 69989999999999) by reduce_mod_char]
      decide

private lemma w_122 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 122 :=
  ⟨69989999999999, prime_122, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_124 : Nat.Prime 99998999899999 := by
  refine prime_of_cert (a := (3 : ZMod 99998999899999)) [2, 3, 29, 129581, 4435117] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rw [show (3 : ZMod 99998999899999) ^ ((99998999899999 - 1) / 2) = (99998999899998 : ZMod 99998999899999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 99998999899999) ^ ((99998999899999 - 1) / 3) = (88754055703734 : ZMod 99998999899999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 99998999899999) ^ ((99998999899999 - 1) / 29) = (40338365743642 : ZMod 99998999899999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 99998999899999) ^ ((99998999899999 - 1) / 129581) = (72860836590877 : ZMod 99998999899999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 99998999899999) ^ ((99998999899999 - 1) / 4435117) = (75677596332810 : ZMod 99998999899999) by reduce_mod_char]
      decide

private lemma w_124 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 124 :=
  ⟨99998999899999, prime_124, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_125 : Nat.Prime 99999999899999 := by
  refine prime_of_cert (a := (11 : ZMod 99999999899999)) [2, 11, 17, 283, 1237, 763787] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (11 : ZMod 99999999899999) ^ ((99999999899999 - 1) / 2) = (99999999899998 : ZMod 99999999899999) by reduce_mod_char]
      decide
    · rw [show (11 : ZMod 99999999899999) ^ ((99999999899999 - 1) / 11) = (16015473860136 : ZMod 99999999899999) by reduce_mod_char]
      decide
    · rw [show (11 : ZMod 99999999899999) ^ ((99999999899999 - 1) / 17) = (12572158692675 : ZMod 99999999899999) by reduce_mod_char]
      decide
    · rw [show (11 : ZMod 99999999899999) ^ ((99999999899999 - 1) / 283) = (77622821587099 : ZMod 99999999899999) by reduce_mod_char]
      decide
    · rw [show (11 : ZMod 99999999899999) ^ ((99999999899999 - 1) / 1237) = (96153359166841 : ZMod 99999999899999) by reduce_mod_char]
      decide
    · rw [show (11 : ZMod 99999999899999) ^ ((99999999899999 - 1) / 763787) = (10310849829362 : ZMod 99999999899999) by reduce_mod_char]
      decide

private lemma w_125 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 125 :=
  ⟨99999999899999, prime_125, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_127 : Nat.Prime 777979999999999 := by
  refine prime_of_cert (a := (6 : ZMod 777979999999999)) [2, 3, 3, 3, 31, 97, 863, 5551757] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (6 : ZMod 777979999999999) ^ ((777979999999999 - 1) / 2) = (777979999999998 : ZMod 777979999999999) by reduce_mod_char]
      decide
    · rw [show (6 : ZMod 777979999999999) ^ ((777979999999999 - 1) / 3) = (694399527768762 : ZMod 777979999999999) by reduce_mod_char]
      decide
    · rw [show (6 : ZMod 777979999999999) ^ ((777979999999999 - 1) / 3) = (694399527768762 : ZMod 777979999999999) by reduce_mod_char]
      decide
    · rw [show (6 : ZMod 777979999999999) ^ ((777979999999999 - 1) / 3) = (694399527768762 : ZMod 777979999999999) by reduce_mod_char]
      decide
    · rw [show (6 : ZMod 777979999999999) ^ ((777979999999999 - 1) / 31) = (591203928767324 : ZMod 777979999999999) by reduce_mod_char]
      decide
    · rw [show (6 : ZMod 777979999999999) ^ ((777979999999999 - 1) / 97) = (503752886906124 : ZMod 777979999999999) by reduce_mod_char]
      decide
    · rw [show (6 : ZMod 777979999999999) ^ ((777979999999999 - 1) / 863) = (433549780123803 : ZMod 777979999999999) by reduce_mod_char]
      decide
    · rw [show (6 : ZMod 777979999999999) ^ ((777979999999999 - 1) / 5551757) = (117415354604658 : ZMod 777979999999999) by reduce_mod_char]
      decide

private lemma w_127 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 127 :=
  ⟨777979999999999, prime_127, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_128 : Nat.Prime 399899999999999 := by
  refine prime_of_cert (a := (7 : ZMod 399899999999999)) [2, 61, 6029, 543683671] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rw [show (7 : ZMod 399899999999999) ^ ((399899999999999 - 1) / 2) = (399899999999998 : ZMod 399899999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 399899999999999) ^ ((399899999999999 - 1) / 61) = (381438411907769 : ZMod 399899999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 399899999999999) ^ ((399899999999999 - 1) / 6029) = (9900779563339 : ZMod 399899999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 399899999999999) ^ ((399899999999999 - 1) / 543683671) = (74192580017495 : ZMod 399899999999999) by reduce_mod_char]
      decide

private lemma w_128 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 128 :=
  ⟨399899999999999, prime_128, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_130 : Nat.Prime 688999999999999 := by
  refine prime_of_cert (a := (3 : ZMod 688999999999999)) [2, 3, 167, 197, 41897, 83311] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (3 : ZMod 688999999999999) ^ ((688999999999999 - 1) / 2) = (688999999999998 : ZMod 688999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 688999999999999) ^ ((688999999999999 - 1) / 3) = (235930981785547 : ZMod 688999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 688999999999999) ^ ((688999999999999 - 1) / 167) = (326037348985065 : ZMod 688999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 688999999999999) ^ ((688999999999999 - 1) / 197) = (50234931602488 : ZMod 688999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 688999999999999) ^ ((688999999999999 - 1) / 41897) = (256318831953361 : ZMod 688999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 688999999999999) ^ ((688999999999999 - 1) / 83311) = (508743139999668 : ZMod 688999999999999) by reduce_mod_char]
      decide

private lemma w_130 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 130 :=
  ⟨688999999999999, prime_130, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_131 : Nat.Prime 789989999999999 := by
  refine prime_of_cert (a := (7 : ZMod 789989999999999)) [2, 7, 3818929, 14775833] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rw [show (7 : ZMod 789989999999999) ^ ((789989999999999 - 1) / 2) = (789989999999998 : ZMod 789989999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 789989999999999) ^ ((789989999999999 - 1) / 7) = (747712829995066 : ZMod 789989999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 789989999999999) ^ ((789989999999999 - 1) / 3818929) = (241977997066611 : ZMod 789989999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 789989999999999) ^ ((789989999999999 - 1) / 14775833) = (286102711453794 : ZMod 789989999999999) by reduce_mod_char]
      decide

private lemma w_131 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 131 :=
  ⟨789989999999999, prime_131, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_133 : Nat.Prime 998899999999999 := by
  refine prime_of_cert (a := (6 : ZMod 998899999999999)) [2, 3, 1889, 175481, 502237] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rw [show (6 : ZMod 998899999999999) ^ ((998899999999999 - 1) / 2) = (998899999999998 : ZMod 998899999999999) by reduce_mod_char]
      decide
    · rw [show (6 : ZMod 998899999999999) ^ ((998899999999999 - 1) / 3) = (888316779594012 : ZMod 998899999999999) by reduce_mod_char]
      decide
    · rw [show (6 : ZMod 998899999999999) ^ ((998899999999999 - 1) / 1889) = (952948108753923 : ZMod 998899999999999) by reduce_mod_char]
      decide
    · rw [show (6 : ZMod 998899999999999) ^ ((998899999999999 - 1) / 175481) = (819680945638449 : ZMod 998899999999999) by reduce_mod_char]
      decide
    · rw [show (6 : ZMod 998899999999999) ^ ((998899999999999 - 1) / 502237) = (634301288363196 : ZMod 998899999999999) by reduce_mod_char]
      decide

private lemma w_133 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 133 :=
  ⟨998899999999999, prime_133, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_134 : Nat.Prime 999999899999999 := by
  refine prime_of_cert (a := (13 : ZMod 999999899999999)) [2, 3251, 22409, 6863261] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rw [show (13 : ZMod 999999899999999) ^ ((999999899999999 - 1) / 2) = (999999899999998 : ZMod 999999899999999) by reduce_mod_char]
      decide
    · rw [show (13 : ZMod 999999899999999) ^ ((999999899999999 - 1) / 3251) = (975715689346196 : ZMod 999999899999999) by reduce_mod_char]
      decide
    · rw [show (13 : ZMod 999999899999999) ^ ((999999899999999 - 1) / 22409) = (169834558478415 : ZMod 999999899999999) by reduce_mod_char]
      decide
    · rw [show (13 : ZMod 999999899999999) ^ ((999999899999999 - 1) / 6863261) = (523759279044015 : ZMod 999999899999999) by reduce_mod_char]
      decide

private lemma w_134 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 134 :=
  ⟨999999899999999, prime_134, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_136 : Nat.Prime 6898789999999999 := by
  refine prime_of_cert (a := (3 : ZMod 6898789999999999)) [2, 3, 3, 43, 1011377, 8812901] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (3 : ZMod 6898789999999999) ^ ((6898789999999999 - 1) / 2) = (6898789999999998 : ZMod 6898789999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 6898789999999999) ^ ((6898789999999999 - 1) / 3) = (5621164269457916 : ZMod 6898789999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 6898789999999999) ^ ((6898789999999999 - 1) / 3) = (5621164269457916 : ZMod 6898789999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 6898789999999999) ^ ((6898789999999999 - 1) / 43) = (3835374335035388 : ZMod 6898789999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 6898789999999999) ^ ((6898789999999999 - 1) / 1011377) = (97427690114906 : ZMod 6898789999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 6898789999999999) ^ ((6898789999999999 - 1) / 8812901) = (4447116094362382 : ZMod 6898789999999999) by reduce_mod_char]
      decide

private lemma w_136 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 136 :=
  ⟨6898789999999999, prime_136, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_137 : Nat.Prime 9299999999999999 := by
  refine prime_of_cert (a := (11 : ZMod 9299999999999999)) [2, 173, 4600669, 5842327] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rw [show (11 : ZMod 9299999999999999) ^ ((9299999999999999 - 1) / 2) = (9299999999999998 : ZMod 9299999999999999) by reduce_mod_char]
      decide
    · rw [show (11 : ZMod 9299999999999999) ^ ((9299999999999999 - 1) / 173) = (1435003644580912 : ZMod 9299999999999999) by reduce_mod_char]
      decide
    · rw [show (11 : ZMod 9299999999999999) ^ ((9299999999999999 - 1) / 4600669) = (1551294525382961 : ZMod 9299999999999999) by reduce_mod_char]
      decide
    · rw [show (11 : ZMod 9299999999999999) ^ ((9299999999999999 - 1) / 5842327) = (1848934620357656 : ZMod 9299999999999999) by reduce_mod_char]
      decide

private lemma w_137 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 137 :=
  ⟨9299999999999999, prime_137, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_139 : Nat.Prime 7889999999899999 := by
  refine prime_of_cert (a := (3 : ZMod 7889999999899999)) [2, 3, 101, 41681, 312367793] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rw [show (3 : ZMod 7889999999899999) ^ ((7889999999899999 - 1) / 2) = (7889999999899998 : ZMod 7889999999899999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 7889999999899999) ^ ((7889999999899999 - 1) / 3) = (5365167668351616 : ZMod 7889999999899999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 7889999999899999) ^ ((7889999999899999 - 1) / 101) = (2219493309349144 : ZMod 7889999999899999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 7889999999899999) ^ ((7889999999899999 - 1) / 41681) = (1312950856073052 : ZMod 7889999999899999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 7889999999899999) ^ ((7889999999899999 - 1) / 312367793) = (1054917945756538 : ZMod 7889999999899999) by reduce_mod_char]
      decide

private lemma w_139 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 139 :=
  ⟨7889999999899999, prime_139, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_140 : Nat.Prime 9959999999999999 := by
  refine prime_of_cert (a := (11 : ZMod 9959999999999999)) [2, 13, 97, 5051, 781874209] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rw [show (11 : ZMod 9959999999999999) ^ ((9959999999999999 - 1) / 2) = (9959999999999998 : ZMod 9959999999999999) by reduce_mod_char]
      decide
    · rw [show (11 : ZMod 9959999999999999) ^ ((9959999999999999 - 1) / 13) = (2684608879212112 : ZMod 9959999999999999) by reduce_mod_char]
      decide
    · rw [show (11 : ZMod 9959999999999999) ^ ((9959999999999999 - 1) / 97) = (9859627148417168 : ZMod 9959999999999999) by reduce_mod_char]
      decide
    · rw [show (11 : ZMod 9959999999999999) ^ ((9959999999999999 - 1) / 5051) = (8414269253220465 : ZMod 9959999999999999) by reduce_mod_char]
      decide
    · rw [show (11 : ZMod 9959999999999999) ^ ((9959999999999999 - 1) / 781874209) = (5276384597762816 : ZMod 9959999999999999) by reduce_mod_char]
      decide

private lemma w_140 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 140 :=
  ⟨9959999999999999, prime_140, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_142 : Nat.Prime 56689999999999999 := by
  refine prime_of_cert (a := (3 : ZMod 56689999999999999)) [2, 3, 46150199, 204730067] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rw [show (3 : ZMod 56689999999999999) ^ ((56689999999999999 - 1) / 2) = (56689999999999998 : ZMod 56689999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 56689999999999999) ^ ((56689999999999999 - 1) / 3) = (41130354545629219 : ZMod 56689999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 56689999999999999) ^ ((56689999999999999 - 1) / 46150199) = (9932037546848898 : ZMod 56689999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 56689999999999999) ^ ((56689999999999999 - 1) / 204730067) = (50387419800952485 : ZMod 56689999999999999) by reduce_mod_char]
      decide

private lemma w_142 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 142 :=
  ⟨56689999999999999, prime_142, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_143 : Nat.Prime 9998999999999999 := by
  refine prime_of_cert (a := (7 : ZMod 9998999999999999)) [2, 13, 73, 137, 239, 160894757] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (7 : ZMod 9998999999999999) ^ ((9998999999999999 - 1) / 2) = (9998999999999998 : ZMod 9998999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 9998999999999999) ^ ((9998999999999999 - 1) / 13) = (7162292628342959 : ZMod 9998999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 9998999999999999) ^ ((9998999999999999 - 1) / 73) = (1528884883246268 : ZMod 9998999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 9998999999999999) ^ ((9998999999999999 - 1) / 137) = (964005078527061 : ZMod 9998999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 9998999999999999) ^ ((9998999999999999 - 1) / 239) = (5495713473112185 : ZMod 9998999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 9998999999999999) ^ ((9998999999999999 - 1) / 160894757) = (8769846346124276 : ZMod 9998999999999999) by reduce_mod_char]
      decide

private lemma w_143 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 143 :=
  ⟨9998999999999999, prime_143, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_145 : Nat.Prime 28999999999999999 := by
  refine prime_of_cert (a := (3 : ZMod 28999999999999999)) [2, 3, 3, 3, 712651, 753576487] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (3 : ZMod 28999999999999999) ^ ((28999999999999999 - 1) / 2) = (28999999999999998 : ZMod 28999999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 28999999999999999) ^ ((28999999999999999 - 1) / 3) = (27043145130145113 : ZMod 28999999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 28999999999999999) ^ ((28999999999999999 - 1) / 3) = (27043145130145113 : ZMod 28999999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 28999999999999999) ^ ((28999999999999999 - 1) / 3) = (27043145130145113 : ZMod 28999999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 28999999999999999) ^ ((28999999999999999 - 1) / 712651) = (25243244375972650 : ZMod 28999999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 28999999999999999) ^ ((28999999999999999 - 1) / 753576487) = (21261030496759717 : ZMod 28999999999999999) by reduce_mod_char]
      decide

private lemma w_145 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 145 :=
  ⟨28999999999999999, prime_145, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_146 : Nat.Prime 39999989999999999 := by
  refine prime_of_cert (a := (7 : ZMod 39999989999999999)) [2, 17, 509, 385771, 5991473] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rw [show (7 : ZMod 39999989999999999) ^ ((39999989999999999 - 1) / 2) = (39999989999999998 : ZMod 39999989999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 39999989999999999) ^ ((39999989999999999 - 1) / 17) = (7685405898716009 : ZMod 39999989999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 39999989999999999) ^ ((39999989999999999 - 1) / 509) = (67932032746822 : ZMod 39999989999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 39999989999999999) ^ ((39999989999999999 - 1) / 385771) = (15479788250509861 : ZMod 39999989999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 39999989999999999) ^ ((39999989999999999 - 1) / 5991473) = (19168228779078781 : ZMod 39999989999999999) by reduce_mod_char]
      decide

private lemma w_146 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 146 :=
  ⟨39999989999999999, prime_146, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_148 : Nat.Prime 95999999999989999 := by
  refine prime_of_cert (a := (6 : ZMod 95999999999989999)) [2, 3, 11, 19, 23, 29, 661, 173638651] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (6 : ZMod 95999999999989999) ^ ((95999999999989999 - 1) / 2) = (95999999999989998 : ZMod 95999999999989999) by reduce_mod_char]
      decide
    · rw [show (6 : ZMod 95999999999989999) ^ ((95999999999989999 - 1) / 3) = (45106098064137393 : ZMod 95999999999989999) by reduce_mod_char]
      decide
    · rw [show (6 : ZMod 95999999999989999) ^ ((95999999999989999 - 1) / 11) = (23699329540121421 : ZMod 95999999999989999) by reduce_mod_char]
      decide
    · rw [show (6 : ZMod 95999999999989999) ^ ((95999999999989999 - 1) / 19) = (45302775794448387 : ZMod 95999999999989999) by reduce_mod_char]
      decide
    · rw [show (6 : ZMod 95999999999989999) ^ ((95999999999989999 - 1) / 23) = (72961846332968363 : ZMod 95999999999989999) by reduce_mod_char]
      decide
    · rw [show (6 : ZMod 95999999999989999) ^ ((95999999999989999 - 1) / 29) = (88399874125020701 : ZMod 95999999999989999) by reduce_mod_char]
      decide
    · rw [show (6 : ZMod 95999999999989999) ^ ((95999999999989999 - 1) / 661) = (80001889884745736 : ZMod 95999999999989999) by reduce_mod_char]
      decide
    · rw [show (6 : ZMod 95999999999989999) ^ ((95999999999989999 - 1) / 173638651) = (60134483462303710 : ZMod 95999999999989999) by reduce_mod_char]
      decide

private lemma w_148 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 148 :=
  ⟨95999999999989999, prime_148, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_149 : Nat.Prime 79979999999999999 := by
  refine prime_of_cert (a := (7 : ZMod 79979999999999999)) [2, 23, 4007, 11681, 37147039] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rw [show (7 : ZMod 79979999999999999) ^ ((79979999999999999 - 1) / 2) = (79979999999999998 : ZMod 79979999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 79979999999999999) ^ ((79979999999999999 - 1) / 23) = (51743170212266237 : ZMod 79979999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 79979999999999999) ^ ((79979999999999999 - 1) / 4007) = (20008310856687485 : ZMod 79979999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 79979999999999999) ^ ((79979999999999999 - 1) / 11681) = (24903754425368221 : ZMod 79979999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 79979999999999999) ^ ((79979999999999999 - 1) / 37147039) = (26513094796926756 : ZMod 79979999999999999) by reduce_mod_char]
      decide

private lemma w_149 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 149 :=
  ⟨79979999999999999, prime_149, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_151 : Nat.Prime 99999979999999999 := by
  refine prime_of_cert (a := (3 : ZMod 99999979999999999)) [2, 3, 7211, 23327, 99081889] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rw [show (3 : ZMod 99999979999999999) ^ ((99999979999999999 - 1) / 2) = (99999979999999998 : ZMod 99999979999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 99999979999999999) ^ ((99999979999999999 - 1) / 3) = (50390714856957214 : ZMod 99999979999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 99999979999999999) ^ ((99999979999999999 - 1) / 7211) = (17382221056952537 : ZMod 99999979999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 99999979999999999) ^ ((99999979999999999 - 1) / 23327) = (16032816989976048 : ZMod 99999979999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 99999979999999999) ^ ((99999979999999999 - 1) / 99081889) = (72964518671206745 : ZMod 99999979999999999) by reduce_mod_char]
      decide

private lemma w_151 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 151 :=
  ⟨99999979999999999, prime_151, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_152 : Nat.Prime 198899999999999999 := by
  refine prime_of_cert (a := (7 : ZMod 198899999999999999)) [2, 7, 61, 293, 1579, 503416171] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (7 : ZMod 198899999999999999) ^ ((198899999999999999 - 1) / 2) = (198899999999999998 : ZMod 198899999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 198899999999999999) ^ ((198899999999999999 - 1) / 7) = (164102877949585349 : ZMod 198899999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 198899999999999999) ^ ((198899999999999999 - 1) / 61) = (35345938993065218 : ZMod 198899999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 198899999999999999) ^ ((198899999999999999 - 1) / 293) = (150191366180144504 : ZMod 198899999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 198899999999999999) ^ ((198899999999999999 - 1) / 1579) = (15125702765582721 : ZMod 198899999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 198899999999999999) ^ ((198899999999999999 - 1) / 503416171) = (12169542194147254 : ZMod 198899999999999999) by reduce_mod_char]
      decide

private lemma w_152 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 152 :=
  ⟨198899999999999999, prime_152, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_154 : Nat.Prime 498889999999999999 := by
  refine prime_of_cert (a := (3 : ZMod 498889999999999999)) [2, 3, 3, 13, 17, 29, 139, 173, 179837857] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (3 : ZMod 498889999999999999) ^ ((498889999999999999 - 1) / 2) = (498889999999999998 : ZMod 498889999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 498889999999999999) ^ ((498889999999999999 - 1) / 3) = (222236070060086386 : ZMod 498889999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 498889999999999999) ^ ((498889999999999999 - 1) / 3) = (222236070060086386 : ZMod 498889999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 498889999999999999) ^ ((498889999999999999 - 1) / 13) = (498254642602432457 : ZMod 498889999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 498889999999999999) ^ ((498889999999999999 - 1) / 17) = (400820333922500348 : ZMod 498889999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 498889999999999999) ^ ((498889999999999999 - 1) / 29) = (318554755546374975 : ZMod 498889999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 498889999999999999) ^ ((498889999999999999 - 1) / 139) = (319880393276085908 : ZMod 498889999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 498889999999999999) ^ ((498889999999999999 - 1) / 173) = (374154990775669577 : ZMod 498889999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 498889999999999999) ^ ((498889999999999999 - 1) / 179837857) = (200217405235523210 : ZMod 498889999999999999) by reduce_mod_char]
      decide

private lemma w_154 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 154 :=
  ⟨498889999999999999, prime_154, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_155 : Nat.Prime 489899999999999999 := by
  refine prime_of_cert (a := (7 : ZMod 489899999999999999)) [2, 29, 41, 509, 3361, 5801, 20759] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (7 : ZMod 489899999999999999) ^ ((489899999999999999 - 1) / 2) = (489899999999999998 : ZMod 489899999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 489899999999999999) ^ ((489899999999999999 - 1) / 29) = (77347422822424868 : ZMod 489899999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 489899999999999999) ^ ((489899999999999999 - 1) / 41) = (236563992643921078 : ZMod 489899999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 489899999999999999) ^ ((489899999999999999 - 1) / 509) = (162488335053255759 : ZMod 489899999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 489899999999999999) ^ ((489899999999999999 - 1) / 3361) = (283028188959602709 : ZMod 489899999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 489899999999999999) ^ ((489899999999999999 - 1) / 5801) = (406970633144689027 : ZMod 489899999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 489899999999999999) ^ ((489899999999999999 - 1) / 20759) = (445696851753302632 : ZMod 489899999999999999) by reduce_mod_char]
      decide

private lemma w_155 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 155 :=
  ⟨489899999999999999, prime_155, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_157 : Nat.Prime 959899999999999999 := by
  refine prime_of_cert (a := (3 : ZMod 959899999999999999)) [2, 3, 31, 2081, 117133, 21171991] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (3 : ZMod 959899999999999999) ^ ((959899999999999999 - 1) / 2) = (959899999999999998 : ZMod 959899999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 959899999999999999) ^ ((959899999999999999 - 1) / 3) = (558902137118914468 : ZMod 959899999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 959899999999999999) ^ ((959899999999999999 - 1) / 31) = (153239122907667452 : ZMod 959899999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 959899999999999999) ^ ((959899999999999999 - 1) / 2081) = (585427797940410133 : ZMod 959899999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 959899999999999999) ^ ((959899999999999999 - 1) / 117133) = (690852190626545779 : ZMod 959899999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 959899999999999999) ^ ((959899999999999999 - 1) / 21171991) = (142943952320191955 : ZMod 959899999999999999) by reduce_mod_char]
      decide

private lemma w_157 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 157 :=
  ⟨959899999999999999, prime_157, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_158 : Nat.Prime 988898999999999999 := by
  refine prime_of_cert (a := (7 : ZMod 988898999999999999)) [2, 7, 13, 20484239, 265253251] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rw [show (7 : ZMod 988898999999999999) ^ ((988898999999999999 - 1) / 2) = (988898999999999998 : ZMod 988898999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 988898999999999999) ^ ((988898999999999999 - 1) / 7) = (945204091548750397 : ZMod 988898999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 988898999999999999) ^ ((988898999999999999 - 1) / 13) = (666413556141247007 : ZMod 988898999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 988898999999999999) ^ ((988898999999999999 - 1) / 20484239) = (654775141328788211 : ZMod 988898999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 988898999999999999) ^ ((988898999999999999 - 1) / 265253251) = (263950025521097946 : ZMod 988898999999999999) by reduce_mod_char]
      decide

private lemma w_158 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 158 :=
  ⟨988898999999999999, prime_158, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_160 : Nat.Prime 898999999999999999 := by
  refine prime_of_cert (a := (3 : ZMod 898999999999999999)) [2, 3, 67, 281, 571, 613, 22736873] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (3 : ZMod 898999999999999999) ^ ((898999999999999999 - 1) / 2) = (898999999999999998 : ZMod 898999999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 898999999999999999) ^ ((898999999999999999 - 1) / 3) = (32295712075336256 : ZMod 898999999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 898999999999999999) ^ ((898999999999999999 - 1) / 67) = (368084076300937255 : ZMod 898999999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 898999999999999999) ^ ((898999999999999999 - 1) / 281) = (874344891401367663 : ZMod 898999999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 898999999999999999) ^ ((898999999999999999 - 1) / 571) = (459395639828689046 : ZMod 898999999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 898999999999999999) ^ ((898999999999999999 - 1) / 613) = (883792456502820245 : ZMod 898999999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 898999999999999999) ^ ((898999999999999999 - 1) / 22736873) = (127904599059886707 : ZMod 898999999999999999) by reduce_mod_char]
      decide

private lemma w_160 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 160 :=
  ⟨898999999999999999, prime_160, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_161 : Nat.Prime 999998999999999999 := by
  refine prime_of_cert (a := (23 : ZMod 999998999999999999)) [2, 17, 142969, 333287, 617249] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rw [show (23 : ZMod 999998999999999999) ^ ((999998999999999999 - 1) / 2) = (999998999999999998 : ZMod 999998999999999999) by reduce_mod_char]
      decide
    · rw [show (23 : ZMod 999998999999999999) ^ ((999998999999999999 - 1) / 17) = (967272260291271054 : ZMod 999998999999999999) by reduce_mod_char]
      decide
    · rw [show (23 : ZMod 999998999999999999) ^ ((999998999999999999 - 1) / 142969) = (307181890181455100 : ZMod 999998999999999999) by reduce_mod_char]
      decide
    · rw [show (23 : ZMod 999998999999999999) ^ ((999998999999999999 - 1) / 333287) = (678041998451708532 : ZMod 999998999999999999) by reduce_mod_char]
      decide
    · rw [show (23 : ZMod 999998999999999999) ^ ((999998999999999999 - 1) / 617249) = (979954097352017431 : ZMod 999998999999999999) by reduce_mod_char]
      decide

private lemma w_161 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 161 :=
  ⟨999998999999999999, prime_161, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_163 : Nat.Prime 9498898999999999999 := by
  refine prime_of_cert (a := (3 : ZMod 9498898999999999999)) [2, 3, 3, 3, 3, 3, 3, 61, 7151, 117361, 127261] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (3 : ZMod 9498898999999999999) ^ ((9498898999999999999 - 1) / 2) = (9498898999999999998 : ZMod 9498898999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 9498898999999999999) ^ ((9498898999999999999 - 1) / 3) = (6185284500809361932 : ZMod 9498898999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 9498898999999999999) ^ ((9498898999999999999 - 1) / 3) = (6185284500809361932 : ZMod 9498898999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 9498898999999999999) ^ ((9498898999999999999 - 1) / 3) = (6185284500809361932 : ZMod 9498898999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 9498898999999999999) ^ ((9498898999999999999 - 1) / 3) = (6185284500809361932 : ZMod 9498898999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 9498898999999999999) ^ ((9498898999999999999 - 1) / 3) = (6185284500809361932 : ZMod 9498898999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 9498898999999999999) ^ ((9498898999999999999 - 1) / 3) = (6185284500809361932 : ZMod 9498898999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 9498898999999999999) ^ ((9498898999999999999 - 1) / 61) = (4692505028389505522 : ZMod 9498898999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 9498898999999999999) ^ ((9498898999999999999 - 1) / 7151) = (8568517970066443426 : ZMod 9498898999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 9498898999999999999) ^ ((9498898999999999999 - 1) / 117361) = (1440888890092280256 : ZMod 9498898999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 9498898999999999999) ^ ((9498898999999999999 - 1) / 127261) = (2669840554571546245 : ZMod 9498898999999999999) by reduce_mod_char]
      decide

private lemma w_163 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 163 :=
  ⟨9498898999999999999, prime_163, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_164 : Nat.Prime 6898799999999999999 := by
  refine prime_of_cert (a := (13 : ZMod 6898799999999999999)) [2, 37, 353, 2267, 38273, 3043849] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (13 : ZMod 6898799999999999999) ^ ((6898799999999999999 - 1) / 2) = (6898799999999999998 : ZMod 6898799999999999999) by reduce_mod_char]
      decide
    · rw [show (13 : ZMod 6898799999999999999) ^ ((6898799999999999999 - 1) / 37) = (2221846116293804315 : ZMod 6898799999999999999) by reduce_mod_char]
      decide
    · rw [show (13 : ZMod 6898799999999999999) ^ ((6898799999999999999 - 1) / 353) = (920056217903841236 : ZMod 6898799999999999999) by reduce_mod_char]
      decide
    · rw [show (13 : ZMod 6898799999999999999) ^ ((6898799999999999999 - 1) / 2267) = (6475931085533664652 : ZMod 6898799999999999999) by reduce_mod_char]
      decide
    · rw [show (13 : ZMod 6898799999999999999) ^ ((6898799999999999999 - 1) / 38273) = (2916803981878831476 : ZMod 6898799999999999999) by reduce_mod_char]
      decide
    · rw [show (13 : ZMod 6898799999999999999) ^ ((6898799999999999999 - 1) / 3043849) = (3058848447846658660 : ZMod 6898799999999999999) by reduce_mod_char]
      decide

private lemma w_164 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 164 :=
  ⟨6898799999999999999, prime_164, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_166 : Nat.Prime 5999989999999999999 := by
  refine prime_of_cert (a := (3 : ZMod 5999989999999999999)) [2, 3, 431603, 754907, 3069173] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rw [show (3 : ZMod 5999989999999999999) ^ ((5999989999999999999 - 1) / 2) = (5999989999999999998 : ZMod 5999989999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 5999989999999999999) ^ ((5999989999999999999 - 1) / 3) = (4441148463000468069 : ZMod 5999989999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 5999989999999999999) ^ ((5999989999999999999 - 1) / 431603) = (1116661782548127897 : ZMod 5999989999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 5999989999999999999) ^ ((5999989999999999999 - 1) / 754907) = (5898003190896707112 : ZMod 5999989999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 5999989999999999999) ^ ((5999989999999999999 - 1) / 3069173) = (2073581107093582394 : ZMod 5999989999999999999) by reduce_mod_char]
      decide

private lemma w_166 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 166 :=
  ⟨5999989999999999999, prime_166, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_167 : Nat.Prime 8799999989999999999 := by
  refine prime_of_cert (a := (7 : ZMod 8799999989999999999)) [2, 7, 13963, 301409, 149354971] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rw [show (7 : ZMod 8799999989999999999) ^ ((8799999989999999999 - 1) / 2) = (8799999989999999998 : ZMod 8799999989999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 8799999989999999999) ^ ((8799999989999999999 - 1) / 7) = (6787078583415591035 : ZMod 8799999989999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 8799999989999999999) ^ ((8799999989999999999 - 1) / 13963) = (6068418330425599793 : ZMod 8799999989999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 8799999989999999999) ^ ((8799999989999999999 - 1) / 301409) = (8660562772367109502 : ZMod 8799999989999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 8799999989999999999) ^ ((8799999989999999999 - 1) / 149354971) = (7559972521334074479 : ZMod 8799999989999999999) by reduce_mod_char]
      decide

private lemma w_167 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 167 :=
  ⟨8799999989999999999, prime_167, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_169 : Nat.Prime 9999889999999999999 := by
  refine prime_of_cert (a := (3 : ZMod 9999889999999999999)) [2, 3, 3623, 1415819, 324913609] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rw [show (3 : ZMod 9999889999999999999) ^ ((9999889999999999999 - 1) / 2) = (9999889999999999998 : ZMod 9999889999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 9999889999999999999) ^ ((9999889999999999999 - 1) / 3) = (1764473631096645469 : ZMod 9999889999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 9999889999999999999) ^ ((9999889999999999999 - 1) / 3623) = (983358096958692831 : ZMod 9999889999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 9999889999999999999) ^ ((9999889999999999999 - 1) / 1415819) = (2319181489086931232 : ZMod 9999889999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 9999889999999999999) ^ ((9999889999999999999 - 1) / 324913609) = (842794606816006646 : ZMod 9999889999999999999) by reduce_mod_char]
      decide

private lemma w_169 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 169 :=
  ⟨9999889999999999999, prime_169, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_170 : Nat.Prime 46988999999999999999 := by
  refine prime_of_cert (a := (7 : ZMod 46988999999999999999)) [2, 7, 59, 97, 113, 128257, 40465499] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (7 : ZMod 46988999999999999999) ^ ((46988999999999999999 - 1) / 2) = (46988999999999999998 : ZMod 46988999999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 46988999999999999999) ^ ((46988999999999999999 - 1) / 7) = (7082209713197198860 : ZMod 46988999999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 46988999999999999999) ^ ((46988999999999999999 - 1) / 59) = (2991929583453345937 : ZMod 46988999999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 46988999999999999999) ^ ((46988999999999999999 - 1) / 97) = (6794952296869222181 : ZMod 46988999999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 46988999999999999999) ^ ((46988999999999999999 - 1) / 113) = (43359062349130033257 : ZMod 46988999999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 46988999999999999999) ^ ((46988999999999999999 - 1) / 128257) = (12317464804552201627 : ZMod 46988999999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 46988999999999999999) ^ ((46988999999999999999 - 1) / 40465499) = (9991062813686326022 : ZMod 46988999999999999999) by reduce_mod_char]
      decide

private lemma w_170 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 170 :=
  ⟨46988999999999999999, prime_170, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_172 : Nat.Prime 97899499999999999999 := by
  refine prime_of_cert (a := (3 : ZMod 97899499999999999999)) [2, 3, 3, 53, 5783, 41651, 426043039] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (3 : ZMod 97899499999999999999) ^ ((97899499999999999999 - 1) / 2) = (97899499999999999998 : ZMod 97899499999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 97899499999999999999) ^ ((97899499999999999999 - 1) / 3) = (1239945311676028947 : ZMod 97899499999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 97899499999999999999) ^ ((97899499999999999999 - 1) / 3) = (1239945311676028947 : ZMod 97899499999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 97899499999999999999) ^ ((97899499999999999999 - 1) / 53) = (21113718750978279616 : ZMod 97899499999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 97899499999999999999) ^ ((97899499999999999999 - 1) / 5783) = (7004658187348554380 : ZMod 97899499999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 97899499999999999999) ^ ((97899499999999999999 - 1) / 41651) = (92199756087987240696 : ZMod 97899499999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 97899499999999999999) ^ ((97899499999999999999 - 1) / 426043039) = (71180390490969661666 : ZMod 97899499999999999999) by reduce_mod_char]
      decide

private lemma w_172 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 172 :=
  ⟨97899499999999999999, prime_172, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_173 : Nat.Prime 97769999999999999999 := by
  refine prime_of_cert (a := (13 : ZMod 97769999999999999999)) [2, 17, 149, 58393, 411473, 803227] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (13 : ZMod 97769999999999999999) ^ ((97769999999999999999 - 1) / 2) = (97769999999999999998 : ZMod 97769999999999999999) by reduce_mod_char]
      decide
    · rw [show (13 : ZMod 97769999999999999999) ^ ((97769999999999999999 - 1) / 17) = (32704492838022248794 : ZMod 97769999999999999999) by reduce_mod_char]
      decide
    · rw [show (13 : ZMod 97769999999999999999) ^ ((97769999999999999999 - 1) / 149) = (45532927180621668042 : ZMod 97769999999999999999) by reduce_mod_char]
      decide
    · rw [show (13 : ZMod 97769999999999999999) ^ ((97769999999999999999 - 1) / 58393) = (84716729527399289571 : ZMod 97769999999999999999) by reduce_mod_char]
      decide
    · rw [show (13 : ZMod 97769999999999999999) ^ ((97769999999999999999 - 1) / 411473) = (11610906527915318446 : ZMod 97769999999999999999) by reduce_mod_char]
      decide
    · rw [show (13 : ZMod 97769999999999999999) ^ ((97769999999999999999 - 1) / 803227) = (16756554218112549795 : ZMod 97769999999999999999) by reduce_mod_char]
      decide

private lemma w_173 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 173 :=
  ⟨97769999999999999999, prime_173, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_175 : Nat.Prime 89987899999999999999 := by
  refine prime_of_cert (a := (3 : ZMod 89987899999999999999)) [2, 3, 7, 11, 13, 23, 137, 9337, 16091, 31649] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (3 : ZMod 89987899999999999999) ^ ((89987899999999999999 - 1) / 2) = (89987899999999999998 : ZMod 89987899999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 89987899999999999999) ^ ((89987899999999999999 - 1) / 3) = (75783818417892735384 : ZMod 89987899999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 89987899999999999999) ^ ((89987899999999999999 - 1) / 7) = (6392400550503395610 : ZMod 89987899999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 89987899999999999999) ^ ((89987899999999999999 - 1) / 11) = (41583949688835912365 : ZMod 89987899999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 89987899999999999999) ^ ((89987899999999999999 - 1) / 13) = (18312136021208305186 : ZMod 89987899999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 89987899999999999999) ^ ((89987899999999999999 - 1) / 23) = (23139003953116408405 : ZMod 89987899999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 89987899999999999999) ^ ((89987899999999999999 - 1) / 137) = (71211095237191435737 : ZMod 89987899999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 89987899999999999999) ^ ((89987899999999999999 - 1) / 9337) = (74024236981248322637 : ZMod 89987899999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 89987899999999999999) ^ ((89987899999999999999 - 1) / 16091) = (80800109262847203047 : ZMod 89987899999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 89987899999999999999) ^ ((89987899999999999999 - 1) / 31649) = (18441640373204609553 : ZMod 89987899999999999999) by reduce_mod_char]
      decide

private lemma w_175 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 175 :=
  ⟨89987899999999999999, prime_175, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_176 : Nat.Prime 79899999899999999999 := by
  refine prime_of_cert (a := (11 : ZMod 79899999899999999999)) [2, 401567, 7897601, 12596897] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rw [show (11 : ZMod 79899999899999999999) ^ ((79899999899999999999 - 1) / 2) = (79899999899999999998 : ZMod 79899999899999999999) by reduce_mod_char]
      decide
    · rw [show (11 : ZMod 79899999899999999999) ^ ((79899999899999999999 - 1) / 401567) = (5402101915686160891 : ZMod 79899999899999999999) by reduce_mod_char]
      decide
    · rw [show (11 : ZMod 79899999899999999999) ^ ((79899999899999999999 - 1) / 7897601) = (39583897155347772884 : ZMod 79899999899999999999) by reduce_mod_char]
      decide
    · rw [show (11 : ZMod 79899999899999999999) ^ ((79899999899999999999 - 1) / 12596897) = (10339657418481491945 : ZMod 79899999899999999999) by reduce_mod_char]
      decide

private lemma w_176 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 176 :=
  ⟨79899999899999999999, prime_176, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_178 : Nat.Prime 99989998999999999999 := by
  refine prime_of_cert (a := (3 : ZMod 99989998999999999999)) [2, 3, 1747, 95401639, 99990001] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rw [show (3 : ZMod 99989998999999999999) ^ ((99989998999999999999 - 1) / 2) = (99989998999999999998 : ZMod 99989998999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 99989998999999999999) ^ ((99989998999999999999 - 1) / 3) = (16854586096930949423 : ZMod 99989998999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 99989998999999999999) ^ ((99989998999999999999 - 1) / 1747) = (86867363223437636514 : ZMod 99989998999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 99989998999999999999) ^ ((99989998999999999999 - 1) / 95401639) = (29503185859052453796 : ZMod 99989998999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 99989998999999999999) ^ ((99989998999999999999 - 1) / 99990001) = (34081219260473717050 : ZMod 99989998999999999999) by reduce_mod_char]
      decide

private lemma w_178 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 178 :=
  ⟨99989998999999999999, prime_178, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_179 : Nat.Prime 881999999999999999999 := by
  refine prime_of_cert (a := (19 : ZMod 881999999999999999999)) [2, 11, 11, 29, 43, 167, 283, 139177, 444341] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (19 : ZMod 881999999999999999999) ^ ((881999999999999999999 - 1) / 2) = (881999999999999999998 : ZMod 881999999999999999999) by reduce_mod_char]
      decide
    · rw [show (19 : ZMod 881999999999999999999) ^ ((881999999999999999999 - 1) / 11) = (245997848489266537280 : ZMod 881999999999999999999) by reduce_mod_char]
      decide
    · rw [show (19 : ZMod 881999999999999999999) ^ ((881999999999999999999 - 1) / 11) = (245997848489266537280 : ZMod 881999999999999999999) by reduce_mod_char]
      decide
    · rw [show (19 : ZMod 881999999999999999999) ^ ((881999999999999999999 - 1) / 29) = (452051419389007572255 : ZMod 881999999999999999999) by reduce_mod_char]
      decide
    · rw [show (19 : ZMod 881999999999999999999) ^ ((881999999999999999999 - 1) / 43) = (486039240133380518872 : ZMod 881999999999999999999) by reduce_mod_char]
      decide
    · rw [show (19 : ZMod 881999999999999999999) ^ ((881999999999999999999 - 1) / 167) = (319896723761032638833 : ZMod 881999999999999999999) by reduce_mod_char]
      decide
    · rw [show (19 : ZMod 881999999999999999999) ^ ((881999999999999999999 - 1) / 283) = (170285162373121813148 : ZMod 881999999999999999999) by reduce_mod_char]
      decide
    · rw [show (19 : ZMod 881999999999999999999) ^ ((881999999999999999999 - 1) / 139177) = (362844504956362869413 : ZMod 881999999999999999999) by reduce_mod_char]
      decide
    · rw [show (19 : ZMod 881999999999999999999) ^ ((881999999999999999999 - 1) / 444341) = (563386697343148521201 : ZMod 881999999999999999999) by reduce_mod_char]
      decide

private lemma w_179 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 179 :=
  ⟨881999999999999999999, prime_179, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_181 : Nat.Prime 379999999999999999999 := by
  refine prime_of_cert (a := (7 : ZMod 379999999999999999999)) [2, 3, 3, 3, 7, 31, 113, 2027, 23581, 6003931] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (7 : ZMod 379999999999999999999) ^ ((379999999999999999999 - 1) / 2) = (379999999999999999998 : ZMod 379999999999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 379999999999999999999) ^ ((379999999999999999999 - 1) / 3) = (79468351915188060022 : ZMod 379999999999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 379999999999999999999) ^ ((379999999999999999999 - 1) / 3) = (79468351915188060022 : ZMod 379999999999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 379999999999999999999) ^ ((379999999999999999999 - 1) / 3) = (79468351915188060022 : ZMod 379999999999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 379999999999999999999) ^ ((379999999999999999999 - 1) / 7) = (278446929390053145416 : ZMod 379999999999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 379999999999999999999) ^ ((379999999999999999999 - 1) / 31) = (251387912799928687196 : ZMod 379999999999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 379999999999999999999) ^ ((379999999999999999999 - 1) / 113) = (339873525137436090359 : ZMod 379999999999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 379999999999999999999) ^ ((379999999999999999999 - 1) / 2027) = (273879947478121340094 : ZMod 379999999999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 379999999999999999999) ^ ((379999999999999999999 - 1) / 23581) = (316840144856027803010 : ZMod 379999999999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 379999999999999999999) ^ ((379999999999999999999 - 1) / 6003931) = (75360406942903424660 : ZMod 379999999999999999999) by reduce_mod_char]
      decide

private lemma w_181 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 181 :=
  ⟨379999999999999999999, prime_181, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_182 : Nat.Prime 895979999999999999999 := by
  refine prime_of_cert (a := (13 : ZMod 895979999999999999999)) [2, 307, 359, 77569, 104281, 502507] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (13 : ZMod 895979999999999999999) ^ ((895979999999999999999 - 1) / 2) = (895979999999999999998 : ZMod 895979999999999999999) by reduce_mod_char]
      decide
    · rw [show (13 : ZMod 895979999999999999999) ^ ((895979999999999999999 - 1) / 307) = (55198127865404017302 : ZMod 895979999999999999999) by reduce_mod_char]
      decide
    · rw [show (13 : ZMod 895979999999999999999) ^ ((895979999999999999999 - 1) / 359) = (852301610005779846851 : ZMod 895979999999999999999) by reduce_mod_char]
      decide
    · rw [show (13 : ZMod 895979999999999999999) ^ ((895979999999999999999 - 1) / 77569) = (70999768804627164965 : ZMod 895979999999999999999) by reduce_mod_char]
      decide
    · rw [show (13 : ZMod 895979999999999999999) ^ ((895979999999999999999 - 1) / 104281) = (367162126572771907771 : ZMod 895979999999999999999) by reduce_mod_char]
      decide
    · rw [show (13 : ZMod 895979999999999999999) ^ ((895979999999999999999 - 1) / 502507) = (50619060704187755330 : ZMod 895979999999999999999) by reduce_mod_char]
      decide

private lemma w_182 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 182 :=
  ⟨895979999999999999999, prime_182, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_184 : Nat.Prime 689899999999999999999 := by
  refine prime_of_cert (a := (3 : ZMod 689899999999999999999)) [2, 3, 103, 212419, 251501, 20896069] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (3 : ZMod 689899999999999999999) ^ ((689899999999999999999 - 1) / 2) = (689899999999999999998 : ZMod 689899999999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 689899999999999999999) ^ ((689899999999999999999 - 1) / 3) = (687469696805284604922 : ZMod 689899999999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 689899999999999999999) ^ ((689899999999999999999 - 1) / 103) = (368331486369987909182 : ZMod 689899999999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 689899999999999999999) ^ ((689899999999999999999 - 1) / 212419) = (424146465448417370723 : ZMod 689899999999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 689899999999999999999) ^ ((689899999999999999999 - 1) / 251501) = (564570925208390514005 : ZMod 689899999999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 689899999999999999999) ^ ((689899999999999999999 - 1) / 20896069) = (314932224181015283076 : ZMod 689899999999999999999) by reduce_mod_char]
      decide

private lemma w_184 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 184 :=
  ⟨689899999999999999999, prime_184, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_185 : Nat.Prime 798899999999999999999 := by
  refine prime_of_cert (a := (7 : ZMod 798899999999999999999)) [2, 13, 547061, 1810063, 31030561] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rw [show (7 : ZMod 798899999999999999999) ^ ((798899999999999999999 - 1) / 2) = (798899999999999999998 : ZMod 798899999999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 798899999999999999999) ^ ((798899999999999999999 - 1) / 13) = (331604810738308187585 : ZMod 798899999999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 798899999999999999999) ^ ((798899999999999999999 - 1) / 547061) = (671762411930272833105 : ZMod 798899999999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 798899999999999999999) ^ ((798899999999999999999 - 1) / 1810063) = (154676939577918098602 : ZMod 798899999999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 798899999999999999999) ^ ((798899999999999999999 - 1) / 31030561) = (521646645646592895551 : ZMod 798899999999999999999) by reduce_mod_char]
      decide

private lemma w_185 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 185 :=
  ⟨798899999999999999999, prime_185, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_187 : Nat.Prime 5597999899999999999999 := by
  refine prime_of_cert (a := (3 : ZMod 5597999899999999999999)) [2, 3, 331, 859, 55213211, 59431607] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (3 : ZMod 5597999899999999999999) ^ ((5597999899999999999999 - 1) / 2) = (5597999899999999999998 : ZMod 5597999899999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 5597999899999999999999) ^ ((5597999899999999999999 - 1) / 3) = (2182540231616486445353 : ZMod 5597999899999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 5597999899999999999999) ^ ((5597999899999999999999 - 1) / 331) = (1082272315746829740347 : ZMod 5597999899999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 5597999899999999999999) ^ ((5597999899999999999999 - 1) / 859) = (4251328054739320824477 : ZMod 5597999899999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 5597999899999999999999) ^ ((5597999899999999999999 - 1) / 55213211) = (249528371976960203417 : ZMod 5597999899999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 5597999899999999999999) ^ ((5597999899999999999999 - 1) / 59431607) = (327626878947638530769 : ZMod 5597999899999999999999) by reduce_mod_char]
      decide

private lemma w_187 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 187 :=
  ⟨5597999899999999999999, prime_187, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_188 : Nat.Prime 5699979899999999999999 := by
  refine prime_of_cert (a := (11 : ZMod 5699979899999999999999)) [2, 163, 190891, 262069, 349505987] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rw [show (11 : ZMod 5699979899999999999999) ^ ((5699979899999999999999 - 1) / 2) = (5699979899999999999998 : ZMod 5699979899999999999999) by reduce_mod_char]
      decide
    · rw [show (11 : ZMod 5699979899999999999999) ^ ((5699979899999999999999 - 1) / 163) = (4580620127737873049684 : ZMod 5699979899999999999999) by reduce_mod_char]
      decide
    · rw [show (11 : ZMod 5699979899999999999999) ^ ((5699979899999999999999 - 1) / 190891) = (2913828146561054468102 : ZMod 5699979899999999999999) by reduce_mod_char]
      decide
    · rw [show (11 : ZMod 5699979899999999999999) ^ ((5699979899999999999999 - 1) / 262069) = (846548459091200255549 : ZMod 5699979899999999999999) by reduce_mod_char]
      decide
    · rw [show (11 : ZMod 5699979899999999999999) ^ ((5699979899999999999999 - 1) / 349505987) = (5679778759201477470520 : ZMod 5699979899999999999999) by reduce_mod_char]
      decide

private lemma w_188 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 188 :=
  ⟨5699979899999999999999, prime_188, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_190 : Nat.Prime 6779989999999999999999 := by
  refine prime_of_cert (a := (19 : ZMod 6779989999999999999999)) [2, 3, 3, 359, 2719, 2684977, 143718383] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (19 : ZMod 6779989999999999999999) ^ ((6779989999999999999999 - 1) / 2) = (6779989999999999999998 : ZMod 6779989999999999999999) by reduce_mod_char]
      decide
    · rw [show (19 : ZMod 6779989999999999999999) ^ ((6779989999999999999999 - 1) / 3) = (919835909634894193341 : ZMod 6779989999999999999999) by reduce_mod_char]
      decide
    · rw [show (19 : ZMod 6779989999999999999999) ^ ((6779989999999999999999 - 1) / 3) = (919835909634894193341 : ZMod 6779989999999999999999) by reduce_mod_char]
      decide
    · rw [show (19 : ZMod 6779989999999999999999) ^ ((6779989999999999999999 - 1) / 359) = (1693697282413721038364 : ZMod 6779989999999999999999) by reduce_mod_char]
      decide
    · rw [show (19 : ZMod 6779989999999999999999) ^ ((6779989999999999999999 - 1) / 2719) = (4495752001672697584364 : ZMod 6779989999999999999999) by reduce_mod_char]
      decide
    · rw [show (19 : ZMod 6779989999999999999999) ^ ((6779989999999999999999 - 1) / 2684977) = (1378107747903639901672 : ZMod 6779989999999999999999) by reduce_mod_char]
      decide
    · rw [show (19 : ZMod 6779989999999999999999) ^ ((6779989999999999999999 - 1) / 143718383) = (5623508165943557215117 : ZMod 6779989999999999999999) by reduce_mod_char]
      decide

private lemma w_190 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 190 :=
  ⟨6779989999999999999999, prime_190, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_191 : Nat.Prime 7999499999999999999999 := by
  refine prime_of_cert (a := (14 : ZMod 7999499999999999999999)) [2, 7, 1709, 13687, 197383, 123758413] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (14 : ZMod 7999499999999999999999) ^ ((7999499999999999999999 - 1) / 2) = (7999499999999999999998 : ZMod 7999499999999999999999) by reduce_mod_char]
      decide
    · rw [show (14 : ZMod 7999499999999999999999) ^ ((7999499999999999999999 - 1) / 7) = (6656790749578618620607 : ZMod 7999499999999999999999) by reduce_mod_char]
      decide
    · rw [show (14 : ZMod 7999499999999999999999) ^ ((7999499999999999999999 - 1) / 1709) = (6116287375853581714327 : ZMod 7999499999999999999999) by reduce_mod_char]
      decide
    · rw [show (14 : ZMod 7999499999999999999999) ^ ((7999499999999999999999 - 1) / 13687) = (1703617136284032267560 : ZMod 7999499999999999999999) by reduce_mod_char]
      decide
    · rw [show (14 : ZMod 7999499999999999999999) ^ ((7999499999999999999999 - 1) / 197383) = (282871579861479890350 : ZMod 7999499999999999999999) by reduce_mod_char]
      decide
    · rw [show (14 : ZMod 7999499999999999999999) ^ ((7999499999999999999999 - 1) / 123758413) = (5126917674569667038241 : ZMod 7999499999999999999999) by reduce_mod_char]
      decide

private lemma w_191 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 191 :=
  ⟨7999499999999999999999, prime_191, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_193 : Nat.Prime 5998999999999999999999 := by
  refine prime_of_cert (a := (11 : ZMod 5998999999999999999999)) [2, 3, 43, 199, 191412121, 610431089] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (11 : ZMod 5998999999999999999999) ^ ((5998999999999999999999 - 1) / 2) = (5998999999999999999998 : ZMod 5998999999999999999999) by reduce_mod_char]
      decide
    · rw [show (11 : ZMod 5998999999999999999999) ^ ((5998999999999999999999 - 1) / 3) = (4051459674997239659594 : ZMod 5998999999999999999999) by reduce_mod_char]
      decide
    · rw [show (11 : ZMod 5998999999999999999999) ^ ((5998999999999999999999 - 1) / 43) = (443699745586305402309 : ZMod 5998999999999999999999) by reduce_mod_char]
      decide
    · rw [show (11 : ZMod 5998999999999999999999) ^ ((5998999999999999999999 - 1) / 199) = (2704987940616971516412 : ZMod 5998999999999999999999) by reduce_mod_char]
      decide
    · rw [show (11 : ZMod 5998999999999999999999) ^ ((5998999999999999999999 - 1) / 191412121) = (432010972505831044279 : ZMod 5998999999999999999999) by reduce_mod_char]
      decide
    · rw [show (11 : ZMod 5998999999999999999999) ^ ((5998999999999999999999 - 1) / 610431089) = (2924499085497805026521 : ZMod 5998999999999999999999) by reduce_mod_char]
      decide

private lemma w_193 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 193 :=
  ⟨5998999999999999999999, prime_193, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_194 : Nat.Prime 8979998999999999999999 := by
  refine prime_of_cert (a := (11 : ZMod 8979998999999999999999)) [2, 25801, 138629, 534371, 2349161] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rw [show (11 : ZMod 8979998999999999999999) ^ ((8979998999999999999999 - 1) / 2) = (8979998999999999999998 : ZMod 8979998999999999999999) by reduce_mod_char]
      decide
    · rw [show (11 : ZMod 8979998999999999999999) ^ ((8979998999999999999999 - 1) / 25801) = (1408318028803879184302 : ZMod 8979998999999999999999) by reduce_mod_char]
      decide
    · rw [show (11 : ZMod 8979998999999999999999) ^ ((8979998999999999999999 - 1) / 138629) = (5789289948738695045754 : ZMod 8979998999999999999999) by reduce_mod_char]
      decide
    · rw [show (11 : ZMod 8979998999999999999999) ^ ((8979998999999999999999 - 1) / 534371) = (8765289721228448162803 : ZMod 8979998999999999999999) by reduce_mod_char]
      decide
    · rw [show (11 : ZMod 8979998999999999999999) ^ ((8979998999999999999999 - 1) / 2349161) = (5111271032321236314279 : ZMod 8979998999999999999999) by reduce_mod_char]
      decide

private lemma w_194 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 194 :=
  ⟨8979998999999999999999, prime_194, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_196 : Nat.Prime 89629999999999999999999 := by
  refine prime_of_cert (a := (7 : ZMod 89629999999999999999999)) [2, 3, 7, 7, 11, 271, 3343, 753803, 40583533] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (7 : ZMod 89629999999999999999999) ^ ((89629999999999999999999 - 1) / 2) = (89629999999999999999998 : ZMod 89629999999999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 89629999999999999999999) ^ ((89629999999999999999999 - 1) / 3) = (36605171361889516657773 : ZMod 89629999999999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 89629999999999999999999) ^ ((89629999999999999999999 - 1) / 7) = (78999358810801881358313 : ZMod 89629999999999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 89629999999999999999999) ^ ((89629999999999999999999 - 1) / 7) = (78999358810801881358313 : ZMod 89629999999999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 89629999999999999999999) ^ ((89629999999999999999999 - 1) / 11) = (63758439690757785215773 : ZMod 89629999999999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 89629999999999999999999) ^ ((89629999999999999999999 - 1) / 271) = (3789357671138402826793 : ZMod 89629999999999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 89629999999999999999999) ^ ((89629999999999999999999 - 1) / 3343) = (28815122322106822691425 : ZMod 89629999999999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 89629999999999999999999) ^ ((89629999999999999999999 - 1) / 753803) = (16947715801248718627549 : ZMod 89629999999999999999999) by reduce_mod_char]
      decide
    · rw [show (7 : ZMod 89629999999999999999999) ^ ((89629999999999999999999 - 1) / 40583533) = (56978654947650719704754 : ZMod 89629999999999999999999) by reduce_mod_char]
      decide

private lemma w_196 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 196 :=
  ⟨89629999999999999999999, prime_196, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_197 : Nat.Prime 9998999999999999999999 := by
  refine prime_of_cert (a := (14 : ZMod 9998999999999999999999)) [2, 13, 41, 79, 8999, 46273, 285134891] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (14 : ZMod 9998999999999999999999) ^ ((9998999999999999999999 - 1) / 2) = (9998999999999999999998 : ZMod 9998999999999999999999) by reduce_mod_char]
      decide
    · rw [show (14 : ZMod 9998999999999999999999) ^ ((9998999999999999999999 - 1) / 13) = (8983683178339420789944 : ZMod 9998999999999999999999) by reduce_mod_char]
      decide
    · rw [show (14 : ZMod 9998999999999999999999) ^ ((9998999999999999999999 - 1) / 41) = (1736499539327782165624 : ZMod 9998999999999999999999) by reduce_mod_char]
      decide
    · rw [show (14 : ZMod 9998999999999999999999) ^ ((9998999999999999999999 - 1) / 79) = (3839082953635405451258 : ZMod 9998999999999999999999) by reduce_mod_char]
      decide
    · rw [show (14 : ZMod 9998999999999999999999) ^ ((9998999999999999999999 - 1) / 8999) = (2657701044744551951087 : ZMod 9998999999999999999999) by reduce_mod_char]
      decide
    · rw [show (14 : ZMod 9998999999999999999999) ^ ((9998999999999999999999 - 1) / 46273) = (242486511543472142970 : ZMod 9998999999999999999999) by reduce_mod_char]
      decide
    · rw [show (14 : ZMod 9998999999999999999999) ^ ((9998999999999999999999 - 1) / 285134891) = (6474575860697991542623 : ZMod 9998999999999999999999) by reduce_mod_char]
      decide

private lemma w_197 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 197 :=
  ⟨9998999999999999999999, prime_197, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_199 : Nat.Prime 58699999999999999999999 := by
  refine prime_of_cert (a := (3 : ZMod 58699999999999999999999)) [2, 3, 3, 3, 17, 193, 19429, 966209, 17648857] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (3 : ZMod 58699999999999999999999) ^ ((58699999999999999999999 - 1) / 2) = (58699999999999999999998 : ZMod 58699999999999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 58699999999999999999999) ^ ((58699999999999999999999 - 1) / 3) = (13976366705331779090264 : ZMod 58699999999999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 58699999999999999999999) ^ ((58699999999999999999999 - 1) / 3) = (13976366705331779090264 : ZMod 58699999999999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 58699999999999999999999) ^ ((58699999999999999999999 - 1) / 3) = (13976366705331779090264 : ZMod 58699999999999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 58699999999999999999999) ^ ((58699999999999999999999 - 1) / 17) = (24227572277987817357247 : ZMod 58699999999999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 58699999999999999999999) ^ ((58699999999999999999999 - 1) / 193) = (11831732995762405374093 : ZMod 58699999999999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 58699999999999999999999) ^ ((58699999999999999999999 - 1) / 19429) = (45029264929044792490772 : ZMod 58699999999999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 58699999999999999999999) ^ ((58699999999999999999999 - 1) / 966209) = (34579042728690575568559 : ZMod 58699999999999999999999) by reduce_mod_char]
      decide
    · rw [show (3 : ZMod 58699999999999999999999) ^ ((58699999999999999999999 - 1) / 17648857) = (12187380642948158421451 : ZMod 58699999999999999999999) by reduce_mod_char]
      decide

private lemma w_199 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 199 :=
  ⟨58699999999999999999999, prime_199, by decide⟩

set_option maxRecDepth 1000000 in
private lemma prime_200 : Nat.Prime 59897999999999999999999 := by
  refine prime_of_cert (a := (13 : ZMod 59897999999999999999999)) [2, 7243, 7549, 14051819, 38980003] ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rw [show (13 : ZMod 59897999999999999999999) ^ ((59897999999999999999999 - 1) / 2) = (59897999999999999999998 : ZMod 59897999999999999999999) by reduce_mod_char]
      decide
    · rw [show (13 : ZMod 59897999999999999999999) ^ ((59897999999999999999999 - 1) / 7243) = (45177737284925875608633 : ZMod 59897999999999999999999) by reduce_mod_char]
      decide
    · rw [show (13 : ZMod 59897999999999999999999) ^ ((59897999999999999999999 - 1) / 7549) = (32359153373859482771428 : ZMod 59897999999999999999999) by reduce_mod_char]
      decide
    · rw [show (13 : ZMod 59897999999999999999999) ^ ((59897999999999999999999 - 1) / 14051819) = (31159852039987493081983 : ZMod 59897999999999999999999) by reduce_mod_char]
      decide
    · rw [show (13 : ZMod 59897999999999999999999) ^ ((59897999999999999999999 - 1) / 38980003) = (15495275214129522528313 : ZMod 59897999999999999999999) by reduce_mod_char]
      decide

private lemma w_200 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = 200 :=
  ⟨59897999999999999999999, prime_200, by decide⟩

private lemma witnessA (s : ℕ) (h2 : 2 ≤ s) (hN : s ≤ 70)
    (hadm : s = 3 ∨ ¬ 3 ∣ s) :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = s := by
  interval_cases s
  · exact w_2
  · exact w_3
  · exact w_4
  · exact w_5
  · exfalso; norm_num at hadm
  · exact w_7
  · exact w_8
  · exfalso; norm_num at hadm
  · exact w_10
  · exact w_11
  · exfalso; norm_num at hadm
  · exact w_13
  · exact w_14
  · exfalso; norm_num at hadm
  · exact w_16
  · exact w_17
  · exfalso; norm_num at hadm
  · exact w_19
  · exact w_20
  · exfalso; norm_num at hadm
  · exact w_22
  · exact w_23
  · exfalso; norm_num at hadm
  · exact w_25
  · exact w_26
  · exfalso; norm_num at hadm
  · exact w_28
  · exact w_29
  · exfalso; norm_num at hadm
  · exact w_31
  · exact w_32
  · exfalso; norm_num at hadm
  · exact w_34
  · exact w_35
  · exfalso; norm_num at hadm
  · exact w_37
  · exact w_38
  · exfalso; norm_num at hadm
  · exact w_40
  · exact w_41
  · exfalso; norm_num at hadm
  · exact w_43
  · exact w_44
  · exfalso; norm_num at hadm
  · exact w_46
  · exact w_47
  · exfalso; norm_num at hadm
  · exact w_49
  · exact w_50
  · exfalso; norm_num at hadm
  · exact w_52
  · exact w_53
  · exfalso; norm_num at hadm
  · exact w_55
  · exact w_56
  · exfalso; norm_num at hadm
  · exact w_58
  · exact w_59
  · exfalso; norm_num at hadm
  · exact w_61
  · exact w_62
  · exfalso; norm_num at hadm
  · exact w_64
  · exact w_65
  · exfalso; norm_num at hadm
  · exact w_67
  · exact w_68
  · exfalso; norm_num at hadm
  · exact w_70

private lemma witnessB (s : ℕ) (h2 : 71 ≤ s) (hN : s ≤ 140)
    (hadm : s = 3 ∨ ¬ 3 ∣ s) :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = s := by
  interval_cases s
  · exact w_71
  · exfalso; norm_num at hadm
  · exact w_73
  · exact w_74
  · exfalso; norm_num at hadm
  · exact w_76
  · exact w_77
  · exfalso; norm_num at hadm
  · exact w_79
  · exact w_80
  · exfalso; norm_num at hadm
  · exact w_82
  · exact w_83
  · exfalso; norm_num at hadm
  · exact w_85
  · exact w_86
  · exfalso; norm_num at hadm
  · exact w_88
  · exact w_89
  · exfalso; norm_num at hadm
  · exact w_91
  · exact w_92
  · exfalso; norm_num at hadm
  · exact w_94
  · exact w_95
  · exfalso; norm_num at hadm
  · exact w_97
  · exact w_98
  · exfalso; norm_num at hadm
  · exact w_100
  · exact w_101
  · exfalso; norm_num at hadm
  · exact w_103
  · exact w_104
  · exfalso; norm_num at hadm
  · exact w_106
  · exact w_107
  · exfalso; norm_num at hadm
  · exact w_109
  · exact w_110
  · exfalso; norm_num at hadm
  · exact w_112
  · exact w_113
  · exfalso; norm_num at hadm
  · exact w_115
  · exact w_116
  · exfalso; norm_num at hadm
  · exact w_118
  · exact w_119
  · exfalso; norm_num at hadm
  · exact w_121
  · exact w_122
  · exfalso; norm_num at hadm
  · exact w_124
  · exact w_125
  · exfalso; norm_num at hadm
  · exact w_127
  · exact w_128
  · exfalso; norm_num at hadm
  · exact w_130
  · exact w_131
  · exfalso; norm_num at hadm
  · exact w_133
  · exact w_134
  · exfalso; norm_num at hadm
  · exact w_136
  · exact w_137
  · exfalso; norm_num at hadm
  · exact w_139
  · exact w_140

private lemma witnessC (s : ℕ) (h2 : 141 ≤ s) (hN : s ≤ 200)
    (hadm : s = 3 ∨ ¬ 3 ∣ s) :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = s := by
  interval_cases s
  · exfalso; norm_num at hadm
  · exact w_142
  · exact w_143
  · exfalso; norm_num at hadm
  · exact w_145
  · exact w_146
  · exfalso; norm_num at hadm
  · exact w_148
  · exact w_149
  · exfalso; norm_num at hadm
  · exact w_151
  · exact w_152
  · exfalso; norm_num at hadm
  · exact w_154
  · exact w_155
  · exfalso; norm_num at hadm
  · exact w_157
  · exact w_158
  · exfalso; norm_num at hadm
  · exact w_160
  · exact w_161
  · exfalso; norm_num at hadm
  · exact w_163
  · exact w_164
  · exfalso; norm_num at hadm
  · exact w_166
  · exact w_167
  · exfalso; norm_num at hadm
  · exact w_169
  · exact w_170
  · exfalso; norm_num at hadm
  · exact w_172
  · exact w_173
  · exfalso; norm_num at hadm
  · exact w_175
  · exact w_176
  · exfalso; norm_num at hadm
  · exact w_178
  · exact w_179
  · exfalso; norm_num at hadm
  · exact w_181
  · exact w_182
  · exfalso; norm_num at hadm
  · exact w_184
  · exact w_185
  · exfalso; norm_num at hadm
  · exact w_187
  · exact w_188
  · exfalso; norm_num at hadm
  · exact w_190
  · exact w_191
  · exfalso; norm_num at hadm
  · exact w_193
  · exact w_194
  · exfalso; norm_num at hadm
  · exact w_196
  · exact w_197
  · exfalso; norm_num at hadm
  · exact w_199
  · exact w_200

private lemma witness (s : ℕ) (h2 : 2 ≤ s) (hN : s ≤ 200)
    (hadm : s = 3 ∨ ¬ 3 ∣ s) :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = s := by
  by_cases h70 : s ≤ 70
  · exact witnessA s h2 h70 hadm
  · have h71 : 71 ≤ s := by omega
    by_cases h140 : s ≤ 140
    · exact witnessB s h71 h140 hadm
    · exact witnessC s (by omega) hN hadm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a067523.main := by
  intro h1 h2 s hs hadm
  by_cases hN : s ≤ 200
  · exact witness s hs hN hadm
  · have hgt : 200 < s := by omega
    have hs3 : s ≠ 3 := by omega
    have hndvd : ¬ 3 ∣ s := by
      rcases hadm with h | h
      · exact absurd h hs3
      · exact h
    have hne : s % 3 ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
    have hlt : s % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have hcases : s % 3 = 1 ∨ s % 3 = 2 := by omega
    rcases hcases with hm | hm
    · exact h1 s hgt hm
    · exact h2 s hgt hm

end

end OMA.R_oeis_a067523_R2
