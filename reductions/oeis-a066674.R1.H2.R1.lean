import OMAReductions.R_oeis_a066674_R1
import Mathlib

/-
  Explicit prime witnesses for primes p ≡ 2 (mod 3) with 3 ≤ p ≤ 600 of H2 of oeis-a066674.R1.
  The leftover is the same statement for primes p > 600.
-/

namespace OMA.R_oeis_a066674_R1_H2_R1

private lemma pow_bits (p a n : ℕ) :
    ((n.bits.foldr (fun b v => (if b then v * v * a else v * v) % p) 1 : ℕ) : ZMod p) = (a : ZMod p) ^ n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.foldr_cons, ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]

private lemma lucas_prime (p a : ℕ) (factors : List ℕ) (h1 : 1 < p) (hf : factors.prod = p - 1)
    (hp : ∀ q ∈ factors, q.Prime)
    (hc : let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
      v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true) : p.Prime := by
  let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
  change v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true at hc
  have hpow (n : ℕ) : (v n : ZMod p) = (a : ZMod p) ^ n := pow_bits p a n
  have hlt (n : ℕ) : v n < p := by
    cases hb : n.bits with
    | nil => dsimp only [v]; rw [hb]; exact h1
    | cons b bs =>
      dsimp only [v]; rw [hb, List.foldr_cons]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow, hc.1, Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hp b hb)) (hf ▸ hd)
    have hv : v ((p - 1) / q) ≠ 1 := of_decide_eq_true (List.all_eq_true.mp hc.2 q hmem)
    rw [← hpow]
    intro heq
    haveI : Fact (1 < p) := ⟨h1⟩
    have := congr_arg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hlt _), ZMod.val_one] at this
    exact hv this

private theorem exists_3 (hp : Nat.Prime 3) (h3 : 3 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 3 = 1 ∧ q < 3 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_4 (hp : Nat.Prime 4) (h3 : 4 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 4 = 1 ∧ q < 4 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_5 (hp : Nat.Prime 5) (h3 : 5 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 5 = 1 ∧ q < 5 ^ 2 :=
  ⟨11, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_6 (hp : Nat.Prime 6) (h3 : 6 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 6 = 1 ∧ q < 6 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_7 (hp : Nat.Prime 7) (h3 : 7 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 7 = 1 ∧ q < 7 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_8 (hp : Nat.Prime 8) (h3 : 8 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 8 = 1 ∧ q < 8 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_9 (hp : Nat.Prime 9) (h3 : 9 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 9 = 1 ∧ q < 9 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_10 (hp : Nat.Prime 10) (h3 : 10 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 10 = 1 ∧ q < 10 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_11 (hp : Nat.Prime 11) (h3 : 11 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 11 = 1 ∧ q < 11 ^ 2 :=
  ⟨23, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_12 (hp : Nat.Prime 12) (h3 : 12 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 12 = 1 ∧ q < 12 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_13 (hp : Nat.Prime 13) (h3 : 13 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 13 = 1 ∧ q < 13 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_14 (hp : Nat.Prime 14) (h3 : 14 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 14 = 1 ∧ q < 14 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_15 (hp : Nat.Prime 15) (h3 : 15 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 15 = 1 ∧ q < 15 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_16 (hp : Nat.Prime 16) (h3 : 16 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 16 = 1 ∧ q < 16 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_17 (hp : Nat.Prime 17) (h3 : 17 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 17 = 1 ∧ q < 17 ^ 2 :=
  ⟨103, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_18 (hp : Nat.Prime 18) (h3 : 18 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 18 = 1 ∧ q < 18 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_19 (hp : Nat.Prime 19) (h3 : 19 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 19 = 1 ∧ q < 19 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_20 (hp : Nat.Prime 20) (h3 : 20 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 20 = 1 ∧ q < 20 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_21 (hp : Nat.Prime 21) (h3 : 21 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 21 = 1 ∧ q < 21 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_22 (hp : Nat.Prime 22) (h3 : 22 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 22 = 1 ∧ q < 22 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_23 (hp : Nat.Prime 23) (h3 : 23 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 23 = 1 ∧ q < 23 ^ 2 :=
  ⟨47, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_24 (hp : Nat.Prime 24) (h3 : 24 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 24 = 1 ∧ q < 24 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_25 (hp : Nat.Prime 25) (h3 : 25 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 25 = 1 ∧ q < 25 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_26 (hp : Nat.Prime 26) (h3 : 26 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 26 = 1 ∧ q < 26 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_27 (hp : Nat.Prime 27) (h3 : 27 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 27 = 1 ∧ q < 27 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_28 (hp : Nat.Prime 28) (h3 : 28 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 28 = 1 ∧ q < 28 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_29 (hp : Nat.Prime 29) (h3 : 29 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 29 = 1 ∧ q < 29 ^ 2 :=
  ⟨59, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_30 (hp : Nat.Prime 30) (h3 : 30 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 30 = 1 ∧ q < 30 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_31 (hp : Nat.Prime 31) (h3 : 31 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 31 = 1 ∧ q < 31 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_32 (hp : Nat.Prime 32) (h3 : 32 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 32 = 1 ∧ q < 32 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_33 (hp : Nat.Prime 33) (h3 : 33 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 33 = 1 ∧ q < 33 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_34 (hp : Nat.Prime 34) (h3 : 34 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 34 = 1 ∧ q < 34 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_35 (hp : Nat.Prime 35) (h3 : 35 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 35 = 1 ∧ q < 35 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_36 (hp : Nat.Prime 36) (h3 : 36 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 36 = 1 ∧ q < 36 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_37 (hp : Nat.Prime 37) (h3 : 37 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 37 = 1 ∧ q < 37 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_38 (hp : Nat.Prime 38) (h3 : 38 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 38 = 1 ∧ q < 38 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_39 (hp : Nat.Prime 39) (h3 : 39 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 39 = 1 ∧ q < 39 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_40 (hp : Nat.Prime 40) (h3 : 40 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 40 = 1 ∧ q < 40 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_41 (hp : Nat.Prime 41) (h3 : 41 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 41 = 1 ∧ q < 41 ^ 2 :=
  ⟨83, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_42 (hp : Nat.Prime 42) (h3 : 42 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 42 = 1 ∧ q < 42 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_43 (hp : Nat.Prime 43) (h3 : 43 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 43 = 1 ∧ q < 43 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_44 (hp : Nat.Prime 44) (h3 : 44 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 44 = 1 ∧ q < 44 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_45 (hp : Nat.Prime 45) (h3 : 45 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 45 = 1 ∧ q < 45 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_46 (hp : Nat.Prime 46) (h3 : 46 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 46 = 1 ∧ q < 46 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_47 (hp : Nat.Prime 47) (h3 : 47 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 47 = 1 ∧ q < 47 ^ 2 :=
  ⟨283, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_48 (hp : Nat.Prime 48) (h3 : 48 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 48 = 1 ∧ q < 48 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_49 (hp : Nat.Prime 49) (h3 : 49 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 49 = 1 ∧ q < 49 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_50 (hp : Nat.Prime 50) (h3 : 50 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 50 = 1 ∧ q < 50 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_51 (hp : Nat.Prime 51) (h3 : 51 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 51 = 1 ∧ q < 51 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_52 (hp : Nat.Prime 52) (h3 : 52 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 52 = 1 ∧ q < 52 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_53 (hp : Nat.Prime 53) (h3 : 53 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 53 = 1 ∧ q < 53 ^ 2 :=
  ⟨107, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_54 (hp : Nat.Prime 54) (h3 : 54 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 54 = 1 ∧ q < 54 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_55 (hp : Nat.Prime 55) (h3 : 55 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 55 = 1 ∧ q < 55 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_56 (hp : Nat.Prime 56) (h3 : 56 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 56 = 1 ∧ q < 56 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_57 (hp : Nat.Prime 57) (h3 : 57 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 57 = 1 ∧ q < 57 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_58 (hp : Nat.Prime 58) (h3 : 58 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 58 = 1 ∧ q < 58 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_59 (hp : Nat.Prime 59) (h3 : 59 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 59 = 1 ∧ q < 59 ^ 2 :=
  ⟨709, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_60 (hp : Nat.Prime 60) (h3 : 60 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 60 = 1 ∧ q < 60 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_61 (hp : Nat.Prime 61) (h3 : 61 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 61 = 1 ∧ q < 61 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_62 (hp : Nat.Prime 62) (h3 : 62 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 62 = 1 ∧ q < 62 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_63 (hp : Nat.Prime 63) (h3 : 63 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 63 = 1 ∧ q < 63 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_64 (hp : Nat.Prime 64) (h3 : 64 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 64 = 1 ∧ q < 64 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_65 (hp : Nat.Prime 65) (h3 : 65 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 65 = 1 ∧ q < 65 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_66 (hp : Nat.Prime 66) (h3 : 66 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 66 = 1 ∧ q < 66 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_67 (hp : Nat.Prime 67) (h3 : 67 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 67 = 1 ∧ q < 67 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_68 (hp : Nat.Prime 68) (h3 : 68 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 68 = 1 ∧ q < 68 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_69 (hp : Nat.Prime 69) (h3 : 69 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 69 = 1 ∧ q < 69 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_70 (hp : Nat.Prime 70) (h3 : 70 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 70 = 1 ∧ q < 70 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_71 (hp : Nat.Prime 71) (h3 : 71 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 71 = 1 ∧ q < 71 ^ 2 :=
  ⟨569, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_72 (hp : Nat.Prime 72) (h3 : 72 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 72 = 1 ∧ q < 72 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_73 (hp : Nat.Prime 73) (h3 : 73 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 73 = 1 ∧ q < 73 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_74 (hp : Nat.Prime 74) (h3 : 74 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 74 = 1 ∧ q < 74 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_75 (hp : Nat.Prime 75) (h3 : 75 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 75 = 1 ∧ q < 75 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_76 (hp : Nat.Prime 76) (h3 : 76 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 76 = 1 ∧ q < 76 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_77 (hp : Nat.Prime 77) (h3 : 77 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 77 = 1 ∧ q < 77 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_78 (hp : Nat.Prime 78) (h3 : 78 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 78 = 1 ∧ q < 78 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_79 (hp : Nat.Prime 79) (h3 : 79 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 79 = 1 ∧ q < 79 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_80 (hp : Nat.Prime 80) (h3 : 80 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 80 = 1 ∧ q < 80 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_81 (hp : Nat.Prime 81) (h3 : 81 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 81 = 1 ∧ q < 81 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_82 (hp : Nat.Prime 82) (h3 : 82 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 82 = 1 ∧ q < 82 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_83 (hp : Nat.Prime 83) (h3 : 83 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 83 = 1 ∧ q < 83 ^ 2 :=
  ⟨167, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_84 (hp : Nat.Prime 84) (h3 : 84 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 84 = 1 ∧ q < 84 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_85 (hp : Nat.Prime 85) (h3 : 85 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 85 = 1 ∧ q < 85 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_86 (hp : Nat.Prime 86) (h3 : 86 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 86 = 1 ∧ q < 86 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_87 (hp : Nat.Prime 87) (h3 : 87 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 87 = 1 ∧ q < 87 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_88 (hp : Nat.Prime 88) (h3 : 88 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 88 = 1 ∧ q < 88 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_89 (hp : Nat.Prime 89) (h3 : 89 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 89 = 1 ∧ q < 89 ^ 2 :=
  ⟨179, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_90 (hp : Nat.Prime 90) (h3 : 90 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 90 = 1 ∧ q < 90 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_91 (hp : Nat.Prime 91) (h3 : 91 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 91 = 1 ∧ q < 91 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_92 (hp : Nat.Prime 92) (h3 : 92 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 92 = 1 ∧ q < 92 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_93 (hp : Nat.Prime 93) (h3 : 93 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 93 = 1 ∧ q < 93 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_94 (hp : Nat.Prime 94) (h3 : 94 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 94 = 1 ∧ q < 94 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_95 (hp : Nat.Prime 95) (h3 : 95 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 95 = 1 ∧ q < 95 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_96 (hp : Nat.Prime 96) (h3 : 96 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 96 = 1 ∧ q < 96 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_97 (hp : Nat.Prime 97) (h3 : 97 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 97 = 1 ∧ q < 97 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_98 (hp : Nat.Prime 98) (h3 : 98 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 98 = 1 ∧ q < 98 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_99 (hp : Nat.Prime 99) (h3 : 99 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 99 = 1 ∧ q < 99 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_100 (hp : Nat.Prime 100) (h3 : 100 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 100 = 1 ∧ q < 100 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_101 (hp : Nat.Prime 101) (h3 : 101 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 101 = 1 ∧ q < 101 ^ 2 :=
  ⟨607, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_102 (hp : Nat.Prime 102) (h3 : 102 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 102 = 1 ∧ q < 102 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_103 (hp : Nat.Prime 103) (h3 : 103 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 103 = 1 ∧ q < 103 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_104 (hp : Nat.Prime 104) (h3 : 104 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 104 = 1 ∧ q < 104 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_105 (hp : Nat.Prime 105) (h3 : 105 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 105 = 1 ∧ q < 105 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_106 (hp : Nat.Prime 106) (h3 : 106 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 106 = 1 ∧ q < 106 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_107 (hp : Nat.Prime 107) (h3 : 107 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 107 = 1 ∧ q < 107 ^ 2 :=
  ⟨643, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_108 (hp : Nat.Prime 108) (h3 : 108 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 108 = 1 ∧ q < 108 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_109 (hp : Nat.Prime 109) (h3 : 109 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 109 = 1 ∧ q < 109 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_110 (hp : Nat.Prime 110) (h3 : 110 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 110 = 1 ∧ q < 110 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_111 (hp : Nat.Prime 111) (h3 : 111 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 111 = 1 ∧ q < 111 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_112 (hp : Nat.Prime 112) (h3 : 112 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 112 = 1 ∧ q < 112 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_113 (hp : Nat.Prime 113) (h3 : 113 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 113 = 1 ∧ q < 113 ^ 2 :=
  ⟨227, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_114 (hp : Nat.Prime 114) (h3 : 114 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 114 = 1 ∧ q < 114 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_115 (hp : Nat.Prime 115) (h3 : 115 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 115 = 1 ∧ q < 115 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_116 (hp : Nat.Prime 116) (h3 : 116 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 116 = 1 ∧ q < 116 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_117 (hp : Nat.Prime 117) (h3 : 117 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 117 = 1 ∧ q < 117 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_118 (hp : Nat.Prime 118) (h3 : 118 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 118 = 1 ∧ q < 118 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_119 (hp : Nat.Prime 119) (h3 : 119 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 119 = 1 ∧ q < 119 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_120 (hp : Nat.Prime 120) (h3 : 120 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 120 = 1 ∧ q < 120 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_121 (hp : Nat.Prime 121) (h3 : 121 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 121 = 1 ∧ q < 121 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_122 (hp : Nat.Prime 122) (h3 : 122 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 122 = 1 ∧ q < 122 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_123 (hp : Nat.Prime 123) (h3 : 123 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 123 = 1 ∧ q < 123 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_124 (hp : Nat.Prime 124) (h3 : 124 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 124 = 1 ∧ q < 124 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_125 (hp : Nat.Prime 125) (h3 : 125 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 125 = 1 ∧ q < 125 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_126 (hp : Nat.Prime 126) (h3 : 126 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 126 = 1 ∧ q < 126 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_127 (hp : Nat.Prime 127) (h3 : 127 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 127 = 1 ∧ q < 127 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_128 (hp : Nat.Prime 128) (h3 : 128 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 128 = 1 ∧ q < 128 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_129 (hp : Nat.Prime 129) (h3 : 129 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 129 = 1 ∧ q < 129 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_130 (hp : Nat.Prime 130) (h3 : 130 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 130 = 1 ∧ q < 130 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_131 (hp : Nat.Prime 131) (h3 : 131 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 131 = 1 ∧ q < 131 ^ 2 :=
  ⟨263, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_132 (hp : Nat.Prime 132) (h3 : 132 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 132 = 1 ∧ q < 132 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_133 (hp : Nat.Prime 133) (h3 : 133 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 133 = 1 ∧ q < 133 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_134 (hp : Nat.Prime 134) (h3 : 134 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 134 = 1 ∧ q < 134 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_135 (hp : Nat.Prime 135) (h3 : 135 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 135 = 1 ∧ q < 135 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_136 (hp : Nat.Prime 136) (h3 : 136 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 136 = 1 ∧ q < 136 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_137 (hp : Nat.Prime 137) (h3 : 137 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 137 = 1 ∧ q < 137 ^ 2 :=
  ⟨823, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_138 (hp : Nat.Prime 138) (h3 : 138 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 138 = 1 ∧ q < 138 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_139 (hp : Nat.Prime 139) (h3 : 139 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 139 = 1 ∧ q < 139 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_140 (hp : Nat.Prime 140) (h3 : 140 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 140 = 1 ∧ q < 140 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_141 (hp : Nat.Prime 141) (h3 : 141 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 141 = 1 ∧ q < 141 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_142 (hp : Nat.Prime 142) (h3 : 142 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 142 = 1 ∧ q < 142 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_143 (hp : Nat.Prime 143) (h3 : 143 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 143 = 1 ∧ q < 143 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_144 (hp : Nat.Prime 144) (h3 : 144 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 144 = 1 ∧ q < 144 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_145 (hp : Nat.Prime 145) (h3 : 145 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 145 = 1 ∧ q < 145 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_146 (hp : Nat.Prime 146) (h3 : 146 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 146 = 1 ∧ q < 146 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_147 (hp : Nat.Prime 147) (h3 : 147 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 147 = 1 ∧ q < 147 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_148 (hp : Nat.Prime 148) (h3 : 148 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 148 = 1 ∧ q < 148 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_149 (hp : Nat.Prime 149) (h3 : 149 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 149 = 1 ∧ q < 149 ^ 2 :=
  ⟨1193, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_150 (hp : Nat.Prime 150) (h3 : 150 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 150 = 1 ∧ q < 150 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_151 (hp : Nat.Prime 151) (h3 : 151 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 151 = 1 ∧ q < 151 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_152 (hp : Nat.Prime 152) (h3 : 152 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 152 = 1 ∧ q < 152 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_153 (hp : Nat.Prime 153) (h3 : 153 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 153 = 1 ∧ q < 153 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_154 (hp : Nat.Prime 154) (h3 : 154 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 154 = 1 ∧ q < 154 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_155 (hp : Nat.Prime 155) (h3 : 155 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 155 = 1 ∧ q < 155 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_156 (hp : Nat.Prime 156) (h3 : 156 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 156 = 1 ∧ q < 156 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_157 (hp : Nat.Prime 157) (h3 : 157 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 157 = 1 ∧ q < 157 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_158 (hp : Nat.Prime 158) (h3 : 158 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 158 = 1 ∧ q < 158 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_159 (hp : Nat.Prime 159) (h3 : 159 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 159 = 1 ∧ q < 159 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_160 (hp : Nat.Prime 160) (h3 : 160 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 160 = 1 ∧ q < 160 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_161 (hp : Nat.Prime 161) (h3 : 161 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 161 = 1 ∧ q < 161 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_162 (hp : Nat.Prime 162) (h3 : 162 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 162 = 1 ∧ q < 162 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_163 (hp : Nat.Prime 163) (h3 : 163 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 163 = 1 ∧ q < 163 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_164 (hp : Nat.Prime 164) (h3 : 164 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 164 = 1 ∧ q < 164 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_165 (hp : Nat.Prime 165) (h3 : 165 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 165 = 1 ∧ q < 165 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_166 (hp : Nat.Prime 166) (h3 : 166 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 166 = 1 ∧ q < 166 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_167 (hp : Nat.Prime 167) (h3 : 167 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 167 = 1 ∧ q < 167 ^ 2 :=
  ⟨2339, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_168 (hp : Nat.Prime 168) (h3 : 168 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 168 = 1 ∧ q < 168 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_169 (hp : Nat.Prime 169) (h3 : 169 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 169 = 1 ∧ q < 169 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_170 (hp : Nat.Prime 170) (h3 : 170 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 170 = 1 ∧ q < 170 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_171 (hp : Nat.Prime 171) (h3 : 171 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 171 = 1 ∧ q < 171 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_172 (hp : Nat.Prime 172) (h3 : 172 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 172 = 1 ∧ q < 172 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_173 (hp : Nat.Prime 173) (h3 : 173 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 173 = 1 ∧ q < 173 ^ 2 :=
  ⟨347, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_174 (hp : Nat.Prime 174) (h3 : 174 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 174 = 1 ∧ q < 174 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_175 (hp : Nat.Prime 175) (h3 : 175 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 175 = 1 ∧ q < 175 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_176 (hp : Nat.Prime 176) (h3 : 176 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 176 = 1 ∧ q < 176 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_177 (hp : Nat.Prime 177) (h3 : 177 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 177 = 1 ∧ q < 177 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_178 (hp : Nat.Prime 178) (h3 : 178 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 178 = 1 ∧ q < 178 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_179 (hp : Nat.Prime 179) (h3 : 179 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 179 = 1 ∧ q < 179 ^ 2 :=
  ⟨359, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_180 (hp : Nat.Prime 180) (h3 : 180 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 180 = 1 ∧ q < 180 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_181 (hp : Nat.Prime 181) (h3 : 181 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 181 = 1 ∧ q < 181 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_182 (hp : Nat.Prime 182) (h3 : 182 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 182 = 1 ∧ q < 182 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_183 (hp : Nat.Prime 183) (h3 : 183 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 183 = 1 ∧ q < 183 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_184 (hp : Nat.Prime 184) (h3 : 184 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 184 = 1 ∧ q < 184 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_185 (hp : Nat.Prime 185) (h3 : 185 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 185 = 1 ∧ q < 185 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_186 (hp : Nat.Prime 186) (h3 : 186 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 186 = 1 ∧ q < 186 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_187 (hp : Nat.Prime 187) (h3 : 187 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 187 = 1 ∧ q < 187 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_188 (hp : Nat.Prime 188) (h3 : 188 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 188 = 1 ∧ q < 188 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_189 (hp : Nat.Prime 189) (h3 : 189 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 189 = 1 ∧ q < 189 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_190 (hp : Nat.Prime 190) (h3 : 190 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 190 = 1 ∧ q < 190 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_191 (hp : Nat.Prime 191) (h3 : 191 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 191 = 1 ∧ q < 191 ^ 2 :=
  ⟨383, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_192 (hp : Nat.Prime 192) (h3 : 192 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 192 = 1 ∧ q < 192 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_193 (hp : Nat.Prime 193) (h3 : 193 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 193 = 1 ∧ q < 193 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_194 (hp : Nat.Prime 194) (h3 : 194 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 194 = 1 ∧ q < 194 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_195 (hp : Nat.Prime 195) (h3 : 195 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 195 = 1 ∧ q < 195 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_196 (hp : Nat.Prime 196) (h3 : 196 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 196 = 1 ∧ q < 196 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_197 (hp : Nat.Prime 197) (h3 : 197 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 197 = 1 ∧ q < 197 ^ 2 :=
  ⟨3547, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_198 (hp : Nat.Prime 198) (h3 : 198 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 198 = 1 ∧ q < 198 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_199 (hp : Nat.Prime 199) (h3 : 199 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 199 = 1 ∧ q < 199 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_200 (hp : Nat.Prime 200) (h3 : 200 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 200 = 1 ∧ q < 200 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_201 (hp : Nat.Prime 201) (h3 : 201 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 201 = 1 ∧ q < 201 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_202 (hp : Nat.Prime 202) (h3 : 202 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 202 = 1 ∧ q < 202 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_203 (hp : Nat.Prime 203) (h3 : 203 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 203 = 1 ∧ q < 203 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_204 (hp : Nat.Prime 204) (h3 : 204 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 204 = 1 ∧ q < 204 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_205 (hp : Nat.Prime 205) (h3 : 205 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 205 = 1 ∧ q < 205 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_206 (hp : Nat.Prime 206) (h3 : 206 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 206 = 1 ∧ q < 206 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_207 (hp : Nat.Prime 207) (h3 : 207 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 207 = 1 ∧ q < 207 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_208 (hp : Nat.Prime 208) (h3 : 208 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 208 = 1 ∧ q < 208 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_209 (hp : Nat.Prime 209) (h3 : 209 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 209 = 1 ∧ q < 209 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_210 (hp : Nat.Prime 210) (h3 : 210 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 210 = 1 ∧ q < 210 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_211 (hp : Nat.Prime 211) (h3 : 211 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 211 = 1 ∧ q < 211 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_212 (hp : Nat.Prime 212) (h3 : 212 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 212 = 1 ∧ q < 212 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_213 (hp : Nat.Prime 213) (h3 : 213 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 213 = 1 ∧ q < 213 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_214 (hp : Nat.Prime 214) (h3 : 214 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 214 = 1 ∧ q < 214 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_215 (hp : Nat.Prime 215) (h3 : 215 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 215 = 1 ∧ q < 215 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_216 (hp : Nat.Prime 216) (h3 : 216 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 216 = 1 ∧ q < 216 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_217 (hp : Nat.Prime 217) (h3 : 217 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 217 = 1 ∧ q < 217 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_218 (hp : Nat.Prime 218) (h3 : 218 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 218 = 1 ∧ q < 218 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_219 (hp : Nat.Prime 219) (h3 : 219 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 219 = 1 ∧ q < 219 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_220 (hp : Nat.Prime 220) (h3 : 220 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 220 = 1 ∧ q < 220 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_221 (hp : Nat.Prime 221) (h3 : 221 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 221 = 1 ∧ q < 221 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_222 (hp : Nat.Prime 222) (h3 : 222 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 222 = 1 ∧ q < 222 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_223 (hp : Nat.Prime 223) (h3 : 223 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 223 = 1 ∧ q < 223 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_224 (hp : Nat.Prime 224) (h3 : 224 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 224 = 1 ∧ q < 224 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_225 (hp : Nat.Prime 225) (h3 : 225 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 225 = 1 ∧ q < 225 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_226 (hp : Nat.Prime 226) (h3 : 226 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 226 = 1 ∧ q < 226 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_227 (hp : Nat.Prime 227) (h3 : 227 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 227 = 1 ∧ q < 227 ^ 2 :=
  ⟨5449, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_228 (hp : Nat.Prime 228) (h3 : 228 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 228 = 1 ∧ q < 228 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_229 (hp : Nat.Prime 229) (h3 : 229 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 229 = 1 ∧ q < 229 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_230 (hp : Nat.Prime 230) (h3 : 230 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 230 = 1 ∧ q < 230 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_231 (hp : Nat.Prime 231) (h3 : 231 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 231 = 1 ∧ q < 231 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_232 (hp : Nat.Prime 232) (h3 : 232 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 232 = 1 ∧ q < 232 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_233 (hp : Nat.Prime 233) (h3 : 233 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 233 = 1 ∧ q < 233 ^ 2 :=
  ⟨467, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_234 (hp : Nat.Prime 234) (h3 : 234 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 234 = 1 ∧ q < 234 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_235 (hp : Nat.Prime 235) (h3 : 235 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 235 = 1 ∧ q < 235 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_236 (hp : Nat.Prime 236) (h3 : 236 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 236 = 1 ∧ q < 236 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_237 (hp : Nat.Prime 237) (h3 : 237 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 237 = 1 ∧ q < 237 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_238 (hp : Nat.Prime 238) (h3 : 238 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 238 = 1 ∧ q < 238 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_239 (hp : Nat.Prime 239) (h3 : 239 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 239 = 1 ∧ q < 239 ^ 2 :=
  ⟨479, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_240 (hp : Nat.Prime 240) (h3 : 240 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 240 = 1 ∧ q < 240 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_241 (hp : Nat.Prime 241) (h3 : 241 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 241 = 1 ∧ q < 241 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_242 (hp : Nat.Prime 242) (h3 : 242 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 242 = 1 ∧ q < 242 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_243 (hp : Nat.Prime 243) (h3 : 243 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 243 = 1 ∧ q < 243 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_244 (hp : Nat.Prime 244) (h3 : 244 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 244 = 1 ∧ q < 244 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_245 (hp : Nat.Prime 245) (h3 : 245 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 245 = 1 ∧ q < 245 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_246 (hp : Nat.Prime 246) (h3 : 246 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 246 = 1 ∧ q < 246 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_247 (hp : Nat.Prime 247) (h3 : 247 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 247 = 1 ∧ q < 247 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_248 (hp : Nat.Prime 248) (h3 : 248 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 248 = 1 ∧ q < 248 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_249 (hp : Nat.Prime 249) (h3 : 249 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 249 = 1 ∧ q < 249 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_250 (hp : Nat.Prime 250) (h3 : 250 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 250 = 1 ∧ q < 250 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_251 (hp : Nat.Prime 251) (h3 : 251 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 251 = 1 ∧ q < 251 ^ 2 :=
  ⟨503, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_252 (hp : Nat.Prime 252) (h3 : 252 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 252 = 1 ∧ q < 252 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_253 (hp : Nat.Prime 253) (h3 : 253 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 253 = 1 ∧ q < 253 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_254 (hp : Nat.Prime 254) (h3 : 254 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 254 = 1 ∧ q < 254 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_255 (hp : Nat.Prime 255) (h3 : 255 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 255 = 1 ∧ q < 255 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_256 (hp : Nat.Prime 256) (h3 : 256 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 256 = 1 ∧ q < 256 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_257 (hp : Nat.Prime 257) (h3 : 257 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 257 = 1 ∧ q < 257 ^ 2 :=
  ⟨1543, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_258 (hp : Nat.Prime 258) (h3 : 258 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 258 = 1 ∧ q < 258 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_259 (hp : Nat.Prime 259) (h3 : 259 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 259 = 1 ∧ q < 259 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_260 (hp : Nat.Prime 260) (h3 : 260 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 260 = 1 ∧ q < 260 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_261 (hp : Nat.Prime 261) (h3 : 261 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 261 = 1 ∧ q < 261 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_262 (hp : Nat.Prime 262) (h3 : 262 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 262 = 1 ∧ q < 262 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_263 (hp : Nat.Prime 263) (h3 : 263 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 263 = 1 ∧ q < 263 ^ 2 :=
  ⟨1579, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_264 (hp : Nat.Prime 264) (h3 : 264 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 264 = 1 ∧ q < 264 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_265 (hp : Nat.Prime 265) (h3 : 265 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 265 = 1 ∧ q < 265 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_266 (hp : Nat.Prime 266) (h3 : 266 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 266 = 1 ∧ q < 266 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_267 (hp : Nat.Prime 267) (h3 : 267 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 267 = 1 ∧ q < 267 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_268 (hp : Nat.Prime 268) (h3 : 268 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 268 = 1 ∧ q < 268 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_269 (hp : Nat.Prime 269) (h3 : 269 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 269 = 1 ∧ q < 269 ^ 2 :=
  ⟨2153, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_270 (hp : Nat.Prime 270) (h3 : 270 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 270 = 1 ∧ q < 270 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_271 (hp : Nat.Prime 271) (h3 : 271 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 271 = 1 ∧ q < 271 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_272 (hp : Nat.Prime 272) (h3 : 272 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 272 = 1 ∧ q < 272 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_273 (hp : Nat.Prime 273) (h3 : 273 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 273 = 1 ∧ q < 273 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_274 (hp : Nat.Prime 274) (h3 : 274 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 274 = 1 ∧ q < 274 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_275 (hp : Nat.Prime 275) (h3 : 275 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 275 = 1 ∧ q < 275 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_276 (hp : Nat.Prime 276) (h3 : 276 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 276 = 1 ∧ q < 276 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_277 (hp : Nat.Prime 277) (h3 : 277 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 277 = 1 ∧ q < 277 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_278 (hp : Nat.Prime 278) (h3 : 278 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 278 = 1 ∧ q < 278 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_279 (hp : Nat.Prime 279) (h3 : 279 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 279 = 1 ∧ q < 279 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_280 (hp : Nat.Prime 280) (h3 : 280 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 280 = 1 ∧ q < 280 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_281 (hp : Nat.Prime 281) (h3 : 281 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 281 = 1 ∧ q < 281 ^ 2 :=
  ⟨563, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_282 (hp : Nat.Prime 282) (h3 : 282 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 282 = 1 ∧ q < 282 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_283 (hp : Nat.Prime 283) (h3 : 283 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 283 = 1 ∧ q < 283 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_284 (hp : Nat.Prime 284) (h3 : 284 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 284 = 1 ∧ q < 284 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_285 (hp : Nat.Prime 285) (h3 : 285 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 285 = 1 ∧ q < 285 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_286 (hp : Nat.Prime 286) (h3 : 286 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 286 = 1 ∧ q < 286 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_287 (hp : Nat.Prime 287) (h3 : 287 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 287 = 1 ∧ q < 287 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_288 (hp : Nat.Prime 288) (h3 : 288 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 288 = 1 ∧ q < 288 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_289 (hp : Nat.Prime 289) (h3 : 289 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 289 = 1 ∧ q < 289 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_290 (hp : Nat.Prime 290) (h3 : 290 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 290 = 1 ∧ q < 290 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_291 (hp : Nat.Prime 291) (h3 : 291 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 291 = 1 ∧ q < 291 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_292 (hp : Nat.Prime 292) (h3 : 292 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 292 = 1 ∧ q < 292 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_293 (hp : Nat.Prime 293) (h3 : 293 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 293 = 1 ∧ q < 293 ^ 2 :=
  ⟨587, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_294 (hp : Nat.Prime 294) (h3 : 294 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 294 = 1 ∧ q < 294 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_295 (hp : Nat.Prime 295) (h3 : 295 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 295 = 1 ∧ q < 295 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_296 (hp : Nat.Prime 296) (h3 : 296 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 296 = 1 ∧ q < 296 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_297 (hp : Nat.Prime 297) (h3 : 297 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 297 = 1 ∧ q < 297 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_298 (hp : Nat.Prime 298) (h3 : 298 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 298 = 1 ∧ q < 298 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_299 (hp : Nat.Prime 299) (h3 : 299 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 299 = 1 ∧ q < 299 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_300 (hp : Nat.Prime 300) (h3 : 300 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 300 = 1 ∧ q < 300 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_301 (hp : Nat.Prime 301) (h3 : 301 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 301 = 1 ∧ q < 301 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_302 (hp : Nat.Prime 302) (h3 : 302 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 302 = 1 ∧ q < 302 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_303 (hp : Nat.Prime 303) (h3 : 303 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 303 = 1 ∧ q < 303 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_304 (hp : Nat.Prime 304) (h3 : 304 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 304 = 1 ∧ q < 304 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_305 (hp : Nat.Prime 305) (h3 : 305 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 305 = 1 ∧ q < 305 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_306 (hp : Nat.Prime 306) (h3 : 306 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 306 = 1 ∧ q < 306 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_307 (hp : Nat.Prime 307) (h3 : 307 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 307 = 1 ∧ q < 307 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_308 (hp : Nat.Prime 308) (h3 : 308 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 308 = 1 ∧ q < 308 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_309 (hp : Nat.Prime 309) (h3 : 309 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 309 = 1 ∧ q < 309 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_310 (hp : Nat.Prime 310) (h3 : 310 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 310 = 1 ∧ q < 310 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_311 (hp : Nat.Prime 311) (h3 : 311 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 311 = 1 ∧ q < 311 ^ 2 :=
  ⟨1867, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_312 (hp : Nat.Prime 312) (h3 : 312 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 312 = 1 ∧ q < 312 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_313 (hp : Nat.Prime 313) (h3 : 313 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 313 = 1 ∧ q < 313 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_314 (hp : Nat.Prime 314) (h3 : 314 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 314 = 1 ∧ q < 314 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_315 (hp : Nat.Prime 315) (h3 : 315 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 315 = 1 ∧ q < 315 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_316 (hp : Nat.Prime 316) (h3 : 316 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 316 = 1 ∧ q < 316 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_317 (hp : Nat.Prime 317) (h3 : 317 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 317 = 1 ∧ q < 317 ^ 2 :=
  ⟨8243, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_318 (hp : Nat.Prime 318) (h3 : 318 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 318 = 1 ∧ q < 318 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_319 (hp : Nat.Prime 319) (h3 : 319 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 319 = 1 ∧ q < 319 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_320 (hp : Nat.Prime 320) (h3 : 320 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 320 = 1 ∧ q < 320 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_321 (hp : Nat.Prime 321) (h3 : 321 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 321 = 1 ∧ q < 321 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_322 (hp : Nat.Prime 322) (h3 : 322 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 322 = 1 ∧ q < 322 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_323 (hp : Nat.Prime 323) (h3 : 323 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 323 = 1 ∧ q < 323 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_324 (hp : Nat.Prime 324) (h3 : 324 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 324 = 1 ∧ q < 324 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_325 (hp : Nat.Prime 325) (h3 : 325 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 325 = 1 ∧ q < 325 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_326 (hp : Nat.Prime 326) (h3 : 326 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 326 = 1 ∧ q < 326 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_327 (hp : Nat.Prime 327) (h3 : 327 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 327 = 1 ∧ q < 327 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_328 (hp : Nat.Prime 328) (h3 : 328 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 328 = 1 ∧ q < 328 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_329 (hp : Nat.Prime 329) (h3 : 329 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 329 = 1 ∧ q < 329 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_330 (hp : Nat.Prime 330) (h3 : 330 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 330 = 1 ∧ q < 330 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_331 (hp : Nat.Prime 331) (h3 : 331 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 331 = 1 ∧ q < 331 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_332 (hp : Nat.Prime 332) (h3 : 332 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 332 = 1 ∧ q < 332 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_333 (hp : Nat.Prime 333) (h3 : 333 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 333 = 1 ∧ q < 333 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_334 (hp : Nat.Prime 334) (h3 : 334 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 334 = 1 ∧ q < 334 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_335 (hp : Nat.Prime 335) (h3 : 335 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 335 = 1 ∧ q < 335 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_336 (hp : Nat.Prime 336) (h3 : 336 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 336 = 1 ∧ q < 336 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_337 (hp : Nat.Prime 337) (h3 : 337 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 337 = 1 ∧ q < 337 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_338 (hp : Nat.Prime 338) (h3 : 338 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 338 = 1 ∧ q < 338 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_339 (hp : Nat.Prime 339) (h3 : 339 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 339 = 1 ∧ q < 339 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_340 (hp : Nat.Prime 340) (h3 : 340 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 340 = 1 ∧ q < 340 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_341 (hp : Nat.Prime 341) (h3 : 341 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 341 = 1 ∧ q < 341 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_342 (hp : Nat.Prime 342) (h3 : 342 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 342 = 1 ∧ q < 342 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_343 (hp : Nat.Prime 343) (h3 : 343 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 343 = 1 ∧ q < 343 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_344 (hp : Nat.Prime 344) (h3 : 344 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 344 = 1 ∧ q < 344 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_345 (hp : Nat.Prime 345) (h3 : 345 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 345 = 1 ∧ q < 345 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_346 (hp : Nat.Prime 346) (h3 : 346 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 346 = 1 ∧ q < 346 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_347 (hp : Nat.Prime 347) (h3 : 347 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 347 = 1 ∧ q < 347 ^ 2 :=
  ⟨2083, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_348 (hp : Nat.Prime 348) (h3 : 348 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 348 = 1 ∧ q < 348 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_349 (hp : Nat.Prime 349) (h3 : 349 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 349 = 1 ∧ q < 349 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_350 (hp : Nat.Prime 350) (h3 : 350 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 350 = 1 ∧ q < 350 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_351 (hp : Nat.Prime 351) (h3 : 351 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 351 = 1 ∧ q < 351 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_352 (hp : Nat.Prime 352) (h3 : 352 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 352 = 1 ∧ q < 352 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_353 (hp : Nat.Prime 353) (h3 : 353 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 353 = 1 ∧ q < 353 ^ 2 :=
  ⟨4943, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_354 (hp : Nat.Prime 354) (h3 : 354 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 354 = 1 ∧ q < 354 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_355 (hp : Nat.Prime 355) (h3 : 355 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 355 = 1 ∧ q < 355 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_356 (hp : Nat.Prime 356) (h3 : 356 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 356 = 1 ∧ q < 356 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_357 (hp : Nat.Prime 357) (h3 : 357 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 357 = 1 ∧ q < 357 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_358 (hp : Nat.Prime 358) (h3 : 358 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 358 = 1 ∧ q < 358 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_359 (hp : Nat.Prime 359) (h3 : 359 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 359 = 1 ∧ q < 359 ^ 2 :=
  ⟨719, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_360 (hp : Nat.Prime 360) (h3 : 360 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 360 = 1 ∧ q < 360 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_361 (hp : Nat.Prime 361) (h3 : 361 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 361 = 1 ∧ q < 361 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_362 (hp : Nat.Prime 362) (h3 : 362 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 362 = 1 ∧ q < 362 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_363 (hp : Nat.Prime 363) (h3 : 363 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 363 = 1 ∧ q < 363 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_364 (hp : Nat.Prime 364) (h3 : 364 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 364 = 1 ∧ q < 364 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_365 (hp : Nat.Prime 365) (h3 : 365 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 365 = 1 ∧ q < 365 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_366 (hp : Nat.Prime 366) (h3 : 366 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 366 = 1 ∧ q < 366 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_367 (hp : Nat.Prime 367) (h3 : 367 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 367 = 1 ∧ q < 367 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_368 (hp : Nat.Prime 368) (h3 : 368 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 368 = 1 ∧ q < 368 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_369 (hp : Nat.Prime 369) (h3 : 369 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 369 = 1 ∧ q < 369 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_370 (hp : Nat.Prime 370) (h3 : 370 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 370 = 1 ∧ q < 370 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_371 (hp : Nat.Prime 371) (h3 : 371 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 371 = 1 ∧ q < 371 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_372 (hp : Nat.Prime 372) (h3 : 372 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 372 = 1 ∧ q < 372 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_373 (hp : Nat.Prime 373) (h3 : 373 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 373 = 1 ∧ q < 373 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_374 (hp : Nat.Prime 374) (h3 : 374 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 374 = 1 ∧ q < 374 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_375 (hp : Nat.Prime 375) (h3 : 375 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 375 = 1 ∧ q < 375 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_376 (hp : Nat.Prime 376) (h3 : 376 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 376 = 1 ∧ q < 376 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_377 (hp : Nat.Prime 377) (h3 : 377 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 377 = 1 ∧ q < 377 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_378 (hp : Nat.Prime 378) (h3 : 378 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 378 = 1 ∧ q < 378 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_379 (hp : Nat.Prime 379) (h3 : 379 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 379 = 1 ∧ q < 379 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_380 (hp : Nat.Prime 380) (h3 : 380 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 380 = 1 ∧ q < 380 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_381 (hp : Nat.Prime 381) (h3 : 381 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 381 = 1 ∧ q < 381 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_382 (hp : Nat.Prime 382) (h3 : 382 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 382 = 1 ∧ q < 382 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_383 (hp : Nat.Prime 383) (h3 : 383 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 383 = 1 ∧ q < 383 ^ 2 :=
  ⟨4597, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_384 (hp : Nat.Prime 384) (h3 : 384 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 384 = 1 ∧ q < 384 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_385 (hp : Nat.Prime 385) (h3 : 385 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 385 = 1 ∧ q < 385 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_386 (hp : Nat.Prime 386) (h3 : 386 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 386 = 1 ∧ q < 386 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_387 (hp : Nat.Prime 387) (h3 : 387 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 387 = 1 ∧ q < 387 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_388 (hp : Nat.Prime 388) (h3 : 388 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 388 = 1 ∧ q < 388 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_389 (hp : Nat.Prime 389) (h3 : 389 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 389 = 1 ∧ q < 389 ^ 2 :=
  ⟨9337, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_390 (hp : Nat.Prime 390) (h3 : 390 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 390 = 1 ∧ q < 390 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_391 (hp : Nat.Prime 391) (h3 : 391 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 391 = 1 ∧ q < 391 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_392 (hp : Nat.Prime 392) (h3 : 392 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 392 = 1 ∧ q < 392 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_393 (hp : Nat.Prime 393) (h3 : 393 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 393 = 1 ∧ q < 393 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_394 (hp : Nat.Prime 394) (h3 : 394 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 394 = 1 ∧ q < 394 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_395 (hp : Nat.Prime 395) (h3 : 395 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 395 = 1 ∧ q < 395 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_396 (hp : Nat.Prime 396) (h3 : 396 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 396 = 1 ∧ q < 396 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_397 (hp : Nat.Prime 397) (h3 : 397 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 397 = 1 ∧ q < 397 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_398 (hp : Nat.Prime 398) (h3 : 398 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 398 = 1 ∧ q < 398 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_399 (hp : Nat.Prime 399) (h3 : 399 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 399 = 1 ∧ q < 399 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_400 (hp : Nat.Prime 400) (h3 : 400 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 400 = 1 ∧ q < 400 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_401 (hp : Nat.Prime 401) (h3 : 401 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 401 = 1 ∧ q < 401 ^ 2 :=
  ⟨3209, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_402 (hp : Nat.Prime 402) (h3 : 402 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 402 = 1 ∧ q < 402 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_403 (hp : Nat.Prime 403) (h3 : 403 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 403 = 1 ∧ q < 403 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_404 (hp : Nat.Prime 404) (h3 : 404 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 404 = 1 ∧ q < 404 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_405 (hp : Nat.Prime 405) (h3 : 405 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 405 = 1 ∧ q < 405 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_406 (hp : Nat.Prime 406) (h3 : 406 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 406 = 1 ∧ q < 406 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_407 (hp : Nat.Prime 407) (h3 : 407 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 407 = 1 ∧ q < 407 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_408 (hp : Nat.Prime 408) (h3 : 408 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 408 = 1 ∧ q < 408 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_409 (hp : Nat.Prime 409) (h3 : 409 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 409 = 1 ∧ q < 409 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_410 (hp : Nat.Prime 410) (h3 : 410 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 410 = 1 ∧ q < 410 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_411 (hp : Nat.Prime 411) (h3 : 411 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 411 = 1 ∧ q < 411 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_412 (hp : Nat.Prime 412) (h3 : 412 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 412 = 1 ∧ q < 412 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_413 (hp : Nat.Prime 413) (h3 : 413 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 413 = 1 ∧ q < 413 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_414 (hp : Nat.Prime 414) (h3 : 414 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 414 = 1 ∧ q < 414 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_415 (hp : Nat.Prime 415) (h3 : 415 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 415 = 1 ∧ q < 415 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_416 (hp : Nat.Prime 416) (h3 : 416 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 416 = 1 ∧ q < 416 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_417 (hp : Nat.Prime 417) (h3 : 417 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 417 = 1 ∧ q < 417 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_418 (hp : Nat.Prime 418) (h3 : 418 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 418 = 1 ∧ q < 418 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_419 (hp : Nat.Prime 419) (h3 : 419 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 419 = 1 ∧ q < 419 ^ 2 :=
  ⟨839, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_420 (hp : Nat.Prime 420) (h3 : 420 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 420 = 1 ∧ q < 420 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_421 (hp : Nat.Prime 421) (h3 : 421 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 421 = 1 ∧ q < 421 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_422 (hp : Nat.Prime 422) (h3 : 422 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 422 = 1 ∧ q < 422 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_423 (hp : Nat.Prime 423) (h3 : 423 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 423 = 1 ∧ q < 423 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_424 (hp : Nat.Prime 424) (h3 : 424 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 424 = 1 ∧ q < 424 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_425 (hp : Nat.Prime 425) (h3 : 425 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 425 = 1 ∧ q < 425 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_426 (hp : Nat.Prime 426) (h3 : 426 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 426 = 1 ∧ q < 426 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_427 (hp : Nat.Prime 427) (h3 : 427 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 427 = 1 ∧ q < 427 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_428 (hp : Nat.Prime 428) (h3 : 428 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 428 = 1 ∧ q < 428 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_429 (hp : Nat.Prime 429) (h3 : 429 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 429 = 1 ∧ q < 429 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_430 (hp : Nat.Prime 430) (h3 : 430 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 430 = 1 ∧ q < 430 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_431 (hp : Nat.Prime 431) (h3 : 431 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 431 = 1 ∧ q < 431 ^ 2 :=
  ⟨863, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_432 (hp : Nat.Prime 432) (h3 : 432 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 432 = 1 ∧ q < 432 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_433 (hp : Nat.Prime 433) (h3 : 433 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 433 = 1 ∧ q < 433 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_434 (hp : Nat.Prime 434) (h3 : 434 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 434 = 1 ∧ q < 434 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_435 (hp : Nat.Prime 435) (h3 : 435 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 435 = 1 ∧ q < 435 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_436 (hp : Nat.Prime 436) (h3 : 436 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 436 = 1 ∧ q < 436 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_437 (hp : Nat.Prime 437) (h3 : 437 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 437 = 1 ∧ q < 437 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_438 (hp : Nat.Prime 438) (h3 : 438 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 438 = 1 ∧ q < 438 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_439 (hp : Nat.Prime 439) (h3 : 439 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 439 = 1 ∧ q < 439 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_440 (hp : Nat.Prime 440) (h3 : 440 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 440 = 1 ∧ q < 440 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_441 (hp : Nat.Prime 441) (h3 : 441 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 441 = 1 ∧ q < 441 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_442 (hp : Nat.Prime 442) (h3 : 442 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 442 = 1 ∧ q < 442 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_443 (hp : Nat.Prime 443) (h3 : 443 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 443 = 1 ∧ q < 443 ^ 2 :=
  ⟨887, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_444 (hp : Nat.Prime 444) (h3 : 444 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 444 = 1 ∧ q < 444 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_445 (hp : Nat.Prime 445) (h3 : 445 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 445 = 1 ∧ q < 445 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_446 (hp : Nat.Prime 446) (h3 : 446 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 446 = 1 ∧ q < 446 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_447 (hp : Nat.Prime 447) (h3 : 447 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 447 = 1 ∧ q < 447 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_448 (hp : Nat.Prime 448) (h3 : 448 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 448 = 1 ∧ q < 448 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_449 (hp : Nat.Prime 449) (h3 : 449 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 449 = 1 ∧ q < 449 ^ 2 :=
  ⟨3593, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_450 (hp : Nat.Prime 450) (h3 : 450 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 450 = 1 ∧ q < 450 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_451 (hp : Nat.Prime 451) (h3 : 451 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 451 = 1 ∧ q < 451 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_452 (hp : Nat.Prime 452) (h3 : 452 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 452 = 1 ∧ q < 452 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_453 (hp : Nat.Prime 453) (h3 : 453 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 453 = 1 ∧ q < 453 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_454 (hp : Nat.Prime 454) (h3 : 454 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 454 = 1 ∧ q < 454 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_455 (hp : Nat.Prime 455) (h3 : 455 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 455 = 1 ∧ q < 455 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_456 (hp : Nat.Prime 456) (h3 : 456 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 456 = 1 ∧ q < 456 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_457 (hp : Nat.Prime 457) (h3 : 457 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 457 = 1 ∧ q < 457 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_458 (hp : Nat.Prime 458) (h3 : 458 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 458 = 1 ∧ q < 458 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_459 (hp : Nat.Prime 459) (h3 : 459 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 459 = 1 ∧ q < 459 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_460 (hp : Nat.Prime 460) (h3 : 460 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 460 = 1 ∧ q < 460 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_461 (hp : Nat.Prime 461) (h3 : 461 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 461 = 1 ∧ q < 461 ^ 2 :=
  ⟨2767, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_462 (hp : Nat.Prime 462) (h3 : 462 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 462 = 1 ∧ q < 462 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_463 (hp : Nat.Prime 463) (h3 : 463 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 463 = 1 ∧ q < 463 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_464 (hp : Nat.Prime 464) (h3 : 464 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 464 = 1 ∧ q < 464 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_465 (hp : Nat.Prime 465) (h3 : 465 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 465 = 1 ∧ q < 465 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_466 (hp : Nat.Prime 466) (h3 : 466 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 466 = 1 ∧ q < 466 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_467 (hp : Nat.Prime 467) (h3 : 467 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 467 = 1 ∧ q < 467 ^ 2 :=
  ⟨2803, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_468 (hp : Nat.Prime 468) (h3 : 468 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 468 = 1 ∧ q < 468 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_469 (hp : Nat.Prime 469) (h3 : 469 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 469 = 1 ∧ q < 469 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_470 (hp : Nat.Prime 470) (h3 : 470 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 470 = 1 ∧ q < 470 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_471 (hp : Nat.Prime 471) (h3 : 471 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 471 = 1 ∧ q < 471 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_472 (hp : Nat.Prime 472) (h3 : 472 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 472 = 1 ∧ q < 472 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_473 (hp : Nat.Prime 473) (h3 : 473 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 473 = 1 ∧ q < 473 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_474 (hp : Nat.Prime 474) (h3 : 474 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 474 = 1 ∧ q < 474 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_475 (hp : Nat.Prime 475) (h3 : 475 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 475 = 1 ∧ q < 475 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_476 (hp : Nat.Prime 476) (h3 : 476 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 476 = 1 ∧ q < 476 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_477 (hp : Nat.Prime 477) (h3 : 477 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 477 = 1 ∧ q < 477 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_478 (hp : Nat.Prime 478) (h3 : 478 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 478 = 1 ∧ q < 478 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_479 (hp : Nat.Prime 479) (h3 : 479 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 479 = 1 ∧ q < 479 ^ 2 :=
  ⟨3833, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_480 (hp : Nat.Prime 480) (h3 : 480 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 480 = 1 ∧ q < 480 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_481 (hp : Nat.Prime 481) (h3 : 481 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 481 = 1 ∧ q < 481 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_482 (hp : Nat.Prime 482) (h3 : 482 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 482 = 1 ∧ q < 482 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_483 (hp : Nat.Prime 483) (h3 : 483 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 483 = 1 ∧ q < 483 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_484 (hp : Nat.Prime 484) (h3 : 484 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 484 = 1 ∧ q < 484 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_485 (hp : Nat.Prime 485) (h3 : 485 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 485 = 1 ∧ q < 485 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_486 (hp : Nat.Prime 486) (h3 : 486 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 486 = 1 ∧ q < 486 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_487 (hp : Nat.Prime 487) (h3 : 487 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 487 = 1 ∧ q < 487 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_488 (hp : Nat.Prime 488) (h3 : 488 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 488 = 1 ∧ q < 488 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_489 (hp : Nat.Prime 489) (h3 : 489 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 489 = 1 ∧ q < 489 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_490 (hp : Nat.Prime 490) (h3 : 490 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 490 = 1 ∧ q < 490 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_491 (hp : Nat.Prime 491) (h3 : 491 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 491 = 1 ∧ q < 491 ^ 2 :=
  ⟨983, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_492 (hp : Nat.Prime 492) (h3 : 492 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 492 = 1 ∧ q < 492 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_493 (hp : Nat.Prime 493) (h3 : 493 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 493 = 1 ∧ q < 493 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_494 (hp : Nat.Prime 494) (h3 : 494 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 494 = 1 ∧ q < 494 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_495 (hp : Nat.Prime 495) (h3 : 495 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 495 = 1 ∧ q < 495 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_496 (hp : Nat.Prime 496) (h3 : 496 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 496 = 1 ∧ q < 496 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_497 (hp : Nat.Prime 497) (h3 : 497 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 497 = 1 ∧ q < 497 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_498 (hp : Nat.Prime 498) (h3 : 498 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 498 = 1 ∧ q < 498 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_499 (hp : Nat.Prime 499) (h3 : 499 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 499 = 1 ∧ q < 499 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_500 (hp : Nat.Prime 500) (h3 : 500 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 500 = 1 ∧ q < 500 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_501 (hp : Nat.Prime 501) (h3 : 501 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 501 = 1 ∧ q < 501 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_502 (hp : Nat.Prime 502) (h3 : 502 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 502 = 1 ∧ q < 502 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_503 (hp : Nat.Prime 503) (h3 : 503 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 503 = 1 ∧ q < 503 ^ 2 :=
  ⟨3019, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_504 (hp : Nat.Prime 504) (h3 : 504 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 504 = 1 ∧ q < 504 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_505 (hp : Nat.Prime 505) (h3 : 505 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 505 = 1 ∧ q < 505 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_506 (hp : Nat.Prime 506) (h3 : 506 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 506 = 1 ∧ q < 506 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_507 (hp : Nat.Prime 507) (h3 : 507 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 507 = 1 ∧ q < 507 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_508 (hp : Nat.Prime 508) (h3 : 508 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 508 = 1 ∧ q < 508 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_509 (hp : Nat.Prime 509) (h3 : 509 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 509 = 1 ∧ q < 509 ^ 2 :=
  ⟨1019, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_510 (hp : Nat.Prime 510) (h3 : 510 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 510 = 1 ∧ q < 510 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_511 (hp : Nat.Prime 511) (h3 : 511 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 511 = 1 ∧ q < 511 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_512 (hp : Nat.Prime 512) (h3 : 512 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 512 = 1 ∧ q < 512 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_513 (hp : Nat.Prime 513) (h3 : 513 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 513 = 1 ∧ q < 513 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_514 (hp : Nat.Prime 514) (h3 : 514 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 514 = 1 ∧ q < 514 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_515 (hp : Nat.Prime 515) (h3 : 515 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 515 = 1 ∧ q < 515 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_516 (hp : Nat.Prime 516) (h3 : 516 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 516 = 1 ∧ q < 516 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_517 (hp : Nat.Prime 517) (h3 : 517 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 517 = 1 ∧ q < 517 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_518 (hp : Nat.Prime 518) (h3 : 518 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 518 = 1 ∧ q < 518 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_519 (hp : Nat.Prime 519) (h3 : 519 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 519 = 1 ∧ q < 519 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_520 (hp : Nat.Prime 520) (h3 : 520 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 520 = 1 ∧ q < 520 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_521 (hp : Nat.Prime 521) (h3 : 521 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 521 = 1 ∧ q < 521 ^ 2 :=
  ⟨16673, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_522 (hp : Nat.Prime 522) (h3 : 522 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 522 = 1 ∧ q < 522 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_523 (hp : Nat.Prime 523) (h3 : 523 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 523 = 1 ∧ q < 523 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_524 (hp : Nat.Prime 524) (h3 : 524 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 524 = 1 ∧ q < 524 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_525 (hp : Nat.Prime 525) (h3 : 525 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 525 = 1 ∧ q < 525 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_526 (hp : Nat.Prime 526) (h3 : 526 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 526 = 1 ∧ q < 526 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_527 (hp : Nat.Prime 527) (h3 : 527 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 527 = 1 ∧ q < 527 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_528 (hp : Nat.Prime 528) (h3 : 528 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 528 = 1 ∧ q < 528 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_529 (hp : Nat.Prime 529) (h3 : 529 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 529 = 1 ∧ q < 529 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_530 (hp : Nat.Prime 530) (h3 : 530 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 530 = 1 ∧ q < 530 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_531 (hp : Nat.Prime 531) (h3 : 531 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 531 = 1 ∧ q < 531 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_532 (hp : Nat.Prime 532) (h3 : 532 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 532 = 1 ∧ q < 532 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_533 (hp : Nat.Prime 533) (h3 : 533 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 533 = 1 ∧ q < 533 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_534 (hp : Nat.Prime 534) (h3 : 534 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 534 = 1 ∧ q < 534 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_535 (hp : Nat.Prime 535) (h3 : 535 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 535 = 1 ∧ q < 535 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_536 (hp : Nat.Prime 536) (h3 : 536 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 536 = 1 ∧ q < 536 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_537 (hp : Nat.Prime 537) (h3 : 537 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 537 = 1 ∧ q < 537 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_538 (hp : Nat.Prime 538) (h3 : 538 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 538 = 1 ∧ q < 538 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_539 (hp : Nat.Prime 539) (h3 : 539 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 539 = 1 ∧ q < 539 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_540 (hp : Nat.Prime 540) (h3 : 540 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 540 = 1 ∧ q < 540 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_541 (hp : Nat.Prime 541) (h3 : 541 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 541 = 1 ∧ q < 541 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_542 (hp : Nat.Prime 542) (h3 : 542 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 542 = 1 ∧ q < 542 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_543 (hp : Nat.Prime 543) (h3 : 543 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 543 = 1 ∧ q < 543 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_544 (hp : Nat.Prime 544) (h3 : 544 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 544 = 1 ∧ q < 544 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_545 (hp : Nat.Prime 545) (h3 : 545 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 545 = 1 ∧ q < 545 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_546 (hp : Nat.Prime 546) (h3 : 546 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 546 = 1 ∧ q < 546 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_547 (hp : Nat.Prime 547) (h3 : 547 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 547 = 1 ∧ q < 547 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_548 (hp : Nat.Prime 548) (h3 : 548 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 548 = 1 ∧ q < 548 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_549 (hp : Nat.Prime 549) (h3 : 549 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 549 = 1 ∧ q < 549 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_550 (hp : Nat.Prime 550) (h3 : 550 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 550 = 1 ∧ q < 550 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_551 (hp : Nat.Prime 551) (h3 : 551 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 551 = 1 ∧ q < 551 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_552 (hp : Nat.Prime 552) (h3 : 552 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 552 = 1 ∧ q < 552 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_553 (hp : Nat.Prime 553) (h3 : 553 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 553 = 1 ∧ q < 553 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_554 (hp : Nat.Prime 554) (h3 : 554 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 554 = 1 ∧ q < 554 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_555 (hp : Nat.Prime 555) (h3 : 555 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 555 = 1 ∧ q < 555 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_556 (hp : Nat.Prime 556) (h3 : 556 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 556 = 1 ∧ q < 556 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_557 (hp : Nat.Prime 557) (h3 : 557 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 557 = 1 ∧ q < 557 ^ 2 :=
  ⟨3343, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_558 (hp : Nat.Prime 558) (h3 : 558 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 558 = 1 ∧ q < 558 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_559 (hp : Nat.Prime 559) (h3 : 559 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 559 = 1 ∧ q < 559 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_560 (hp : Nat.Prime 560) (h3 : 560 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 560 = 1 ∧ q < 560 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_561 (hp : Nat.Prime 561) (h3 : 561 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 561 = 1 ∧ q < 561 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_562 (hp : Nat.Prime 562) (h3 : 562 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 562 = 1 ∧ q < 562 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_563 (hp : Nat.Prime 563) (h3 : 563 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 563 = 1 ∧ q < 563 ^ 2 :=
  ⟨7883, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_564 (hp : Nat.Prime 564) (h3 : 564 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 564 = 1 ∧ q < 564 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_565 (hp : Nat.Prime 565) (h3 : 565 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 565 = 1 ∧ q < 565 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_566 (hp : Nat.Prime 566) (h3 : 566 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 566 = 1 ∧ q < 566 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_567 (hp : Nat.Prime 567) (h3 : 567 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 567 = 1 ∧ q < 567 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_568 (hp : Nat.Prime 568) (h3 : 568 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 568 = 1 ∧ q < 568 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_569 (hp : Nat.Prime 569) (h3 : 569 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 569 = 1 ∧ q < 569 ^ 2 :=
  ⟨6829, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_570 (hp : Nat.Prime 570) (h3 : 570 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 570 = 1 ∧ q < 570 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_571 (hp : Nat.Prime 571) (h3 : 571 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 571 = 1 ∧ q < 571 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_572 (hp : Nat.Prime 572) (h3 : 572 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 572 = 1 ∧ q < 572 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_573 (hp : Nat.Prime 573) (h3 : 573 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 573 = 1 ∧ q < 573 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_574 (hp : Nat.Prime 574) (h3 : 574 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 574 = 1 ∧ q < 574 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_575 (hp : Nat.Prime 575) (h3 : 575 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 575 = 1 ∧ q < 575 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_576 (hp : Nat.Prime 576) (h3 : 576 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 576 = 1 ∧ q < 576 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_577 (hp : Nat.Prime 577) (h3 : 577 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 577 = 1 ∧ q < 577 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_578 (hp : Nat.Prime 578) (h3 : 578 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 578 = 1 ∧ q < 578 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_579 (hp : Nat.Prime 579) (h3 : 579 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 579 = 1 ∧ q < 579 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_580 (hp : Nat.Prime 580) (h3 : 580 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 580 = 1 ∧ q < 580 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_581 (hp : Nat.Prime 581) (h3 : 581 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 581 = 1 ∧ q < 581 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_582 (hp : Nat.Prime 582) (h3 : 582 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 582 = 1 ∧ q < 582 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_583 (hp : Nat.Prime 583) (h3 : 583 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 583 = 1 ∧ q < 583 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_584 (hp : Nat.Prime 584) (h3 : 584 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 584 = 1 ∧ q < 584 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_585 (hp : Nat.Prime 585) (h3 : 585 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 585 = 1 ∧ q < 585 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_586 (hp : Nat.Prime 586) (h3 : 586 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 586 = 1 ∧ q < 586 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_587 (hp : Nat.Prime 587) (h3 : 587 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 587 = 1 ∧ q < 587 ^ 2 :=
  ⟨8219, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_588 (hp : Nat.Prime 588) (h3 : 588 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 588 = 1 ∧ q < 588 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_589 (hp : Nat.Prime 589) (h3 : 589 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 589 = 1 ∧ q < 589 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_590 (hp : Nat.Prime 590) (h3 : 590 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 590 = 1 ∧ q < 590 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_591 (hp : Nat.Prime 591) (h3 : 591 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 591 = 1 ∧ q < 591 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_592 (hp : Nat.Prime 592) (h3 : 592 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 592 = 1 ∧ q < 592 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_593 (hp : Nat.Prime 593) (h3 : 593 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 593 = 1 ∧ q < 593 ^ 2 :=
  ⟨1187, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_594 (hp : Nat.Prime 594) (h3 : 594 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 594 = 1 ∧ q < 594 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_595 (hp : Nat.Prime 595) (h3 : 595 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 595 = 1 ∧ q < 595 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_596 (hp : Nat.Prime 596) (h3 : 596 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 596 = 1 ∧ q < 596 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_597 (hp : Nat.Prime 597) (h3 : 597 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 597 = 1 ∧ q < 597 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_598 (hp : Nat.Prime 598) (h3 : 598 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 598 = 1 ∧ q < 598 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_599 (hp : Nat.Prime 599) (h3 : 599 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 599 = 1 ∧ q < 599 ^ 2 :=
  ⟨4793, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_600 (hp : Nat.Prime 600) (h3 : 600 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 600 = 1 ∧ q < 600 ^ 2 :=
  absurd h3 (by norm_num)
private theorem exists_block_3_22 (p : ℕ) (hlo : 3 ≤ p) (hhi : p ≤ 22) (hp : Nat.Prime p) (h3 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_3 hp h3
  · exact exists_4 hp h3
  · exact exists_5 hp h3
  · exact exists_6 hp h3
  · exact exists_7 hp h3
  · exact exists_8 hp h3
  · exact exists_9 hp h3
  · exact exists_10 hp h3
  · exact exists_11 hp h3
  · exact exists_12 hp h3
  · exact exists_13 hp h3
  · exact exists_14 hp h3
  · exact exists_15 hp h3
  · exact exists_16 hp h3
  · exact exists_17 hp h3
  · exact exists_18 hp h3
  · exact exists_19 hp h3
  · exact exists_20 hp h3
  · exact exists_21 hp h3
  · exact exists_22 hp h3
private theorem exists_block_23_42 (p : ℕ) (hlo : 23 ≤ p) (hhi : p ≤ 42) (hp : Nat.Prime p) (h3 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_23 hp h3
  · exact exists_24 hp h3
  · exact exists_25 hp h3
  · exact exists_26 hp h3
  · exact exists_27 hp h3
  · exact exists_28 hp h3
  · exact exists_29 hp h3
  · exact exists_30 hp h3
  · exact exists_31 hp h3
  · exact exists_32 hp h3
  · exact exists_33 hp h3
  · exact exists_34 hp h3
  · exact exists_35 hp h3
  · exact exists_36 hp h3
  · exact exists_37 hp h3
  · exact exists_38 hp h3
  · exact exists_39 hp h3
  · exact exists_40 hp h3
  · exact exists_41 hp h3
  · exact exists_42 hp h3
private theorem exists_block_43_62 (p : ℕ) (hlo : 43 ≤ p) (hhi : p ≤ 62) (hp : Nat.Prime p) (h3 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_43 hp h3
  · exact exists_44 hp h3
  · exact exists_45 hp h3
  · exact exists_46 hp h3
  · exact exists_47 hp h3
  · exact exists_48 hp h3
  · exact exists_49 hp h3
  · exact exists_50 hp h3
  · exact exists_51 hp h3
  · exact exists_52 hp h3
  · exact exists_53 hp h3
  · exact exists_54 hp h3
  · exact exists_55 hp h3
  · exact exists_56 hp h3
  · exact exists_57 hp h3
  · exact exists_58 hp h3
  · exact exists_59 hp h3
  · exact exists_60 hp h3
  · exact exists_61 hp h3
  · exact exists_62 hp h3
private theorem exists_block_63_82 (p : ℕ) (hlo : 63 ≤ p) (hhi : p ≤ 82) (hp : Nat.Prime p) (h3 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_63 hp h3
  · exact exists_64 hp h3
  · exact exists_65 hp h3
  · exact exists_66 hp h3
  · exact exists_67 hp h3
  · exact exists_68 hp h3
  · exact exists_69 hp h3
  · exact exists_70 hp h3
  · exact exists_71 hp h3
  · exact exists_72 hp h3
  · exact exists_73 hp h3
  · exact exists_74 hp h3
  · exact exists_75 hp h3
  · exact exists_76 hp h3
  · exact exists_77 hp h3
  · exact exists_78 hp h3
  · exact exists_79 hp h3
  · exact exists_80 hp h3
  · exact exists_81 hp h3
  · exact exists_82 hp h3
private theorem exists_block_83_102 (p : ℕ) (hlo : 83 ≤ p) (hhi : p ≤ 102) (hp : Nat.Prime p) (h3 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_83 hp h3
  · exact exists_84 hp h3
  · exact exists_85 hp h3
  · exact exists_86 hp h3
  · exact exists_87 hp h3
  · exact exists_88 hp h3
  · exact exists_89 hp h3
  · exact exists_90 hp h3
  · exact exists_91 hp h3
  · exact exists_92 hp h3
  · exact exists_93 hp h3
  · exact exists_94 hp h3
  · exact exists_95 hp h3
  · exact exists_96 hp h3
  · exact exists_97 hp h3
  · exact exists_98 hp h3
  · exact exists_99 hp h3
  · exact exists_100 hp h3
  · exact exists_101 hp h3
  · exact exists_102 hp h3
private theorem exists_block_103_122 (p : ℕ) (hlo : 103 ≤ p) (hhi : p ≤ 122) (hp : Nat.Prime p) (h3 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_103 hp h3
  · exact exists_104 hp h3
  · exact exists_105 hp h3
  · exact exists_106 hp h3
  · exact exists_107 hp h3
  · exact exists_108 hp h3
  · exact exists_109 hp h3
  · exact exists_110 hp h3
  · exact exists_111 hp h3
  · exact exists_112 hp h3
  · exact exists_113 hp h3
  · exact exists_114 hp h3
  · exact exists_115 hp h3
  · exact exists_116 hp h3
  · exact exists_117 hp h3
  · exact exists_118 hp h3
  · exact exists_119 hp h3
  · exact exists_120 hp h3
  · exact exists_121 hp h3
  · exact exists_122 hp h3
private theorem exists_block_123_142 (p : ℕ) (hlo : 123 ≤ p) (hhi : p ≤ 142) (hp : Nat.Prime p) (h3 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_123 hp h3
  · exact exists_124 hp h3
  · exact exists_125 hp h3
  · exact exists_126 hp h3
  · exact exists_127 hp h3
  · exact exists_128 hp h3
  · exact exists_129 hp h3
  · exact exists_130 hp h3
  · exact exists_131 hp h3
  · exact exists_132 hp h3
  · exact exists_133 hp h3
  · exact exists_134 hp h3
  · exact exists_135 hp h3
  · exact exists_136 hp h3
  · exact exists_137 hp h3
  · exact exists_138 hp h3
  · exact exists_139 hp h3
  · exact exists_140 hp h3
  · exact exists_141 hp h3
  · exact exists_142 hp h3
private theorem exists_block_143_162 (p : ℕ) (hlo : 143 ≤ p) (hhi : p ≤ 162) (hp : Nat.Prime p) (h3 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_143 hp h3
  · exact exists_144 hp h3
  · exact exists_145 hp h3
  · exact exists_146 hp h3
  · exact exists_147 hp h3
  · exact exists_148 hp h3
  · exact exists_149 hp h3
  · exact exists_150 hp h3
  · exact exists_151 hp h3
  · exact exists_152 hp h3
  · exact exists_153 hp h3
  · exact exists_154 hp h3
  · exact exists_155 hp h3
  · exact exists_156 hp h3
  · exact exists_157 hp h3
  · exact exists_158 hp h3
  · exact exists_159 hp h3
  · exact exists_160 hp h3
  · exact exists_161 hp h3
  · exact exists_162 hp h3
private theorem exists_block_163_182 (p : ℕ) (hlo : 163 ≤ p) (hhi : p ≤ 182) (hp : Nat.Prime p) (h3 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_163 hp h3
  · exact exists_164 hp h3
  · exact exists_165 hp h3
  · exact exists_166 hp h3
  · exact exists_167 hp h3
  · exact exists_168 hp h3
  · exact exists_169 hp h3
  · exact exists_170 hp h3
  · exact exists_171 hp h3
  · exact exists_172 hp h3
  · exact exists_173 hp h3
  · exact exists_174 hp h3
  · exact exists_175 hp h3
  · exact exists_176 hp h3
  · exact exists_177 hp h3
  · exact exists_178 hp h3
  · exact exists_179 hp h3
  · exact exists_180 hp h3
  · exact exists_181 hp h3
  · exact exists_182 hp h3
private theorem exists_block_183_202 (p : ℕ) (hlo : 183 ≤ p) (hhi : p ≤ 202) (hp : Nat.Prime p) (h3 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_183 hp h3
  · exact exists_184 hp h3
  · exact exists_185 hp h3
  · exact exists_186 hp h3
  · exact exists_187 hp h3
  · exact exists_188 hp h3
  · exact exists_189 hp h3
  · exact exists_190 hp h3
  · exact exists_191 hp h3
  · exact exists_192 hp h3
  · exact exists_193 hp h3
  · exact exists_194 hp h3
  · exact exists_195 hp h3
  · exact exists_196 hp h3
  · exact exists_197 hp h3
  · exact exists_198 hp h3
  · exact exists_199 hp h3
  · exact exists_200 hp h3
  · exact exists_201 hp h3
  · exact exists_202 hp h3
private theorem exists_block_203_222 (p : ℕ) (hlo : 203 ≤ p) (hhi : p ≤ 222) (hp : Nat.Prime p) (h3 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_203 hp h3
  · exact exists_204 hp h3
  · exact exists_205 hp h3
  · exact exists_206 hp h3
  · exact exists_207 hp h3
  · exact exists_208 hp h3
  · exact exists_209 hp h3
  · exact exists_210 hp h3
  · exact exists_211 hp h3
  · exact exists_212 hp h3
  · exact exists_213 hp h3
  · exact exists_214 hp h3
  · exact exists_215 hp h3
  · exact exists_216 hp h3
  · exact exists_217 hp h3
  · exact exists_218 hp h3
  · exact exists_219 hp h3
  · exact exists_220 hp h3
  · exact exists_221 hp h3
  · exact exists_222 hp h3
private theorem exists_block_223_242 (p : ℕ) (hlo : 223 ≤ p) (hhi : p ≤ 242) (hp : Nat.Prime p) (h3 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_223 hp h3
  · exact exists_224 hp h3
  · exact exists_225 hp h3
  · exact exists_226 hp h3
  · exact exists_227 hp h3
  · exact exists_228 hp h3
  · exact exists_229 hp h3
  · exact exists_230 hp h3
  · exact exists_231 hp h3
  · exact exists_232 hp h3
  · exact exists_233 hp h3
  · exact exists_234 hp h3
  · exact exists_235 hp h3
  · exact exists_236 hp h3
  · exact exists_237 hp h3
  · exact exists_238 hp h3
  · exact exists_239 hp h3
  · exact exists_240 hp h3
  · exact exists_241 hp h3
  · exact exists_242 hp h3
private theorem exists_block_243_262 (p : ℕ) (hlo : 243 ≤ p) (hhi : p ≤ 262) (hp : Nat.Prime p) (h3 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_243 hp h3
  · exact exists_244 hp h3
  · exact exists_245 hp h3
  · exact exists_246 hp h3
  · exact exists_247 hp h3
  · exact exists_248 hp h3
  · exact exists_249 hp h3
  · exact exists_250 hp h3
  · exact exists_251 hp h3
  · exact exists_252 hp h3
  · exact exists_253 hp h3
  · exact exists_254 hp h3
  · exact exists_255 hp h3
  · exact exists_256 hp h3
  · exact exists_257 hp h3
  · exact exists_258 hp h3
  · exact exists_259 hp h3
  · exact exists_260 hp h3
  · exact exists_261 hp h3
  · exact exists_262 hp h3
private theorem exists_block_263_282 (p : ℕ) (hlo : 263 ≤ p) (hhi : p ≤ 282) (hp : Nat.Prime p) (h3 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_263 hp h3
  · exact exists_264 hp h3
  · exact exists_265 hp h3
  · exact exists_266 hp h3
  · exact exists_267 hp h3
  · exact exists_268 hp h3
  · exact exists_269 hp h3
  · exact exists_270 hp h3
  · exact exists_271 hp h3
  · exact exists_272 hp h3
  · exact exists_273 hp h3
  · exact exists_274 hp h3
  · exact exists_275 hp h3
  · exact exists_276 hp h3
  · exact exists_277 hp h3
  · exact exists_278 hp h3
  · exact exists_279 hp h3
  · exact exists_280 hp h3
  · exact exists_281 hp h3
  · exact exists_282 hp h3
private theorem exists_block_283_302 (p : ℕ) (hlo : 283 ≤ p) (hhi : p ≤ 302) (hp : Nat.Prime p) (h3 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_283 hp h3
  · exact exists_284 hp h3
  · exact exists_285 hp h3
  · exact exists_286 hp h3
  · exact exists_287 hp h3
  · exact exists_288 hp h3
  · exact exists_289 hp h3
  · exact exists_290 hp h3
  · exact exists_291 hp h3
  · exact exists_292 hp h3
  · exact exists_293 hp h3
  · exact exists_294 hp h3
  · exact exists_295 hp h3
  · exact exists_296 hp h3
  · exact exists_297 hp h3
  · exact exists_298 hp h3
  · exact exists_299 hp h3
  · exact exists_300 hp h3
  · exact exists_301 hp h3
  · exact exists_302 hp h3
private theorem exists_block_303_322 (p : ℕ) (hlo : 303 ≤ p) (hhi : p ≤ 322) (hp : Nat.Prime p) (h3 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_303 hp h3
  · exact exists_304 hp h3
  · exact exists_305 hp h3
  · exact exists_306 hp h3
  · exact exists_307 hp h3
  · exact exists_308 hp h3
  · exact exists_309 hp h3
  · exact exists_310 hp h3
  · exact exists_311 hp h3
  · exact exists_312 hp h3
  · exact exists_313 hp h3
  · exact exists_314 hp h3
  · exact exists_315 hp h3
  · exact exists_316 hp h3
  · exact exists_317 hp h3
  · exact exists_318 hp h3
  · exact exists_319 hp h3
  · exact exists_320 hp h3
  · exact exists_321 hp h3
  · exact exists_322 hp h3
private theorem exists_block_323_342 (p : ℕ) (hlo : 323 ≤ p) (hhi : p ≤ 342) (hp : Nat.Prime p) (h3 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_323 hp h3
  · exact exists_324 hp h3
  · exact exists_325 hp h3
  · exact exists_326 hp h3
  · exact exists_327 hp h3
  · exact exists_328 hp h3
  · exact exists_329 hp h3
  · exact exists_330 hp h3
  · exact exists_331 hp h3
  · exact exists_332 hp h3
  · exact exists_333 hp h3
  · exact exists_334 hp h3
  · exact exists_335 hp h3
  · exact exists_336 hp h3
  · exact exists_337 hp h3
  · exact exists_338 hp h3
  · exact exists_339 hp h3
  · exact exists_340 hp h3
  · exact exists_341 hp h3
  · exact exists_342 hp h3
private theorem exists_block_343_362 (p : ℕ) (hlo : 343 ≤ p) (hhi : p ≤ 362) (hp : Nat.Prime p) (h3 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_343 hp h3
  · exact exists_344 hp h3
  · exact exists_345 hp h3
  · exact exists_346 hp h3
  · exact exists_347 hp h3
  · exact exists_348 hp h3
  · exact exists_349 hp h3
  · exact exists_350 hp h3
  · exact exists_351 hp h3
  · exact exists_352 hp h3
  · exact exists_353 hp h3
  · exact exists_354 hp h3
  · exact exists_355 hp h3
  · exact exists_356 hp h3
  · exact exists_357 hp h3
  · exact exists_358 hp h3
  · exact exists_359 hp h3
  · exact exists_360 hp h3
  · exact exists_361 hp h3
  · exact exists_362 hp h3
private theorem exists_block_363_382 (p : ℕ) (hlo : 363 ≤ p) (hhi : p ≤ 382) (hp : Nat.Prime p) (h3 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_363 hp h3
  · exact exists_364 hp h3
  · exact exists_365 hp h3
  · exact exists_366 hp h3
  · exact exists_367 hp h3
  · exact exists_368 hp h3
  · exact exists_369 hp h3
  · exact exists_370 hp h3
  · exact exists_371 hp h3
  · exact exists_372 hp h3
  · exact exists_373 hp h3
  · exact exists_374 hp h3
  · exact exists_375 hp h3
  · exact exists_376 hp h3
  · exact exists_377 hp h3
  · exact exists_378 hp h3
  · exact exists_379 hp h3
  · exact exists_380 hp h3
  · exact exists_381 hp h3
  · exact exists_382 hp h3
private theorem exists_block_383_402 (p : ℕ) (hlo : 383 ≤ p) (hhi : p ≤ 402) (hp : Nat.Prime p) (h3 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_383 hp h3
  · exact exists_384 hp h3
  · exact exists_385 hp h3
  · exact exists_386 hp h3
  · exact exists_387 hp h3
  · exact exists_388 hp h3
  · exact exists_389 hp h3
  · exact exists_390 hp h3
  · exact exists_391 hp h3
  · exact exists_392 hp h3
  · exact exists_393 hp h3
  · exact exists_394 hp h3
  · exact exists_395 hp h3
  · exact exists_396 hp h3
  · exact exists_397 hp h3
  · exact exists_398 hp h3
  · exact exists_399 hp h3
  · exact exists_400 hp h3
  · exact exists_401 hp h3
  · exact exists_402 hp h3
private theorem exists_block_403_422 (p : ℕ) (hlo : 403 ≤ p) (hhi : p ≤ 422) (hp : Nat.Prime p) (h3 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_403 hp h3
  · exact exists_404 hp h3
  · exact exists_405 hp h3
  · exact exists_406 hp h3
  · exact exists_407 hp h3
  · exact exists_408 hp h3
  · exact exists_409 hp h3
  · exact exists_410 hp h3
  · exact exists_411 hp h3
  · exact exists_412 hp h3
  · exact exists_413 hp h3
  · exact exists_414 hp h3
  · exact exists_415 hp h3
  · exact exists_416 hp h3
  · exact exists_417 hp h3
  · exact exists_418 hp h3
  · exact exists_419 hp h3
  · exact exists_420 hp h3
  · exact exists_421 hp h3
  · exact exists_422 hp h3
private theorem exists_block_423_442 (p : ℕ) (hlo : 423 ≤ p) (hhi : p ≤ 442) (hp : Nat.Prime p) (h3 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_423 hp h3
  · exact exists_424 hp h3
  · exact exists_425 hp h3
  · exact exists_426 hp h3
  · exact exists_427 hp h3
  · exact exists_428 hp h3
  · exact exists_429 hp h3
  · exact exists_430 hp h3
  · exact exists_431 hp h3
  · exact exists_432 hp h3
  · exact exists_433 hp h3
  · exact exists_434 hp h3
  · exact exists_435 hp h3
  · exact exists_436 hp h3
  · exact exists_437 hp h3
  · exact exists_438 hp h3
  · exact exists_439 hp h3
  · exact exists_440 hp h3
  · exact exists_441 hp h3
  · exact exists_442 hp h3
private theorem exists_block_443_462 (p : ℕ) (hlo : 443 ≤ p) (hhi : p ≤ 462) (hp : Nat.Prime p) (h3 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_443 hp h3
  · exact exists_444 hp h3
  · exact exists_445 hp h3
  · exact exists_446 hp h3
  · exact exists_447 hp h3
  · exact exists_448 hp h3
  · exact exists_449 hp h3
  · exact exists_450 hp h3
  · exact exists_451 hp h3
  · exact exists_452 hp h3
  · exact exists_453 hp h3
  · exact exists_454 hp h3
  · exact exists_455 hp h3
  · exact exists_456 hp h3
  · exact exists_457 hp h3
  · exact exists_458 hp h3
  · exact exists_459 hp h3
  · exact exists_460 hp h3
  · exact exists_461 hp h3
  · exact exists_462 hp h3
private theorem exists_block_463_482 (p : ℕ) (hlo : 463 ≤ p) (hhi : p ≤ 482) (hp : Nat.Prime p) (h3 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_463 hp h3
  · exact exists_464 hp h3
  · exact exists_465 hp h3
  · exact exists_466 hp h3
  · exact exists_467 hp h3
  · exact exists_468 hp h3
  · exact exists_469 hp h3
  · exact exists_470 hp h3
  · exact exists_471 hp h3
  · exact exists_472 hp h3
  · exact exists_473 hp h3
  · exact exists_474 hp h3
  · exact exists_475 hp h3
  · exact exists_476 hp h3
  · exact exists_477 hp h3
  · exact exists_478 hp h3
  · exact exists_479 hp h3
  · exact exists_480 hp h3
  · exact exists_481 hp h3
  · exact exists_482 hp h3
private theorem exists_block_483_502 (p : ℕ) (hlo : 483 ≤ p) (hhi : p ≤ 502) (hp : Nat.Prime p) (h3 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_483 hp h3
  · exact exists_484 hp h3
  · exact exists_485 hp h3
  · exact exists_486 hp h3
  · exact exists_487 hp h3
  · exact exists_488 hp h3
  · exact exists_489 hp h3
  · exact exists_490 hp h3
  · exact exists_491 hp h3
  · exact exists_492 hp h3
  · exact exists_493 hp h3
  · exact exists_494 hp h3
  · exact exists_495 hp h3
  · exact exists_496 hp h3
  · exact exists_497 hp h3
  · exact exists_498 hp h3
  · exact exists_499 hp h3
  · exact exists_500 hp h3
  · exact exists_501 hp h3
  · exact exists_502 hp h3
private theorem exists_block_503_522 (p : ℕ) (hlo : 503 ≤ p) (hhi : p ≤ 522) (hp : Nat.Prime p) (h3 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_503 hp h3
  · exact exists_504 hp h3
  · exact exists_505 hp h3
  · exact exists_506 hp h3
  · exact exists_507 hp h3
  · exact exists_508 hp h3
  · exact exists_509 hp h3
  · exact exists_510 hp h3
  · exact exists_511 hp h3
  · exact exists_512 hp h3
  · exact exists_513 hp h3
  · exact exists_514 hp h3
  · exact exists_515 hp h3
  · exact exists_516 hp h3
  · exact exists_517 hp h3
  · exact exists_518 hp h3
  · exact exists_519 hp h3
  · exact exists_520 hp h3
  · exact exists_521 hp h3
  · exact exists_522 hp h3
private theorem exists_block_523_542 (p : ℕ) (hlo : 523 ≤ p) (hhi : p ≤ 542) (hp : Nat.Prime p) (h3 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_523 hp h3
  · exact exists_524 hp h3
  · exact exists_525 hp h3
  · exact exists_526 hp h3
  · exact exists_527 hp h3
  · exact exists_528 hp h3
  · exact exists_529 hp h3
  · exact exists_530 hp h3
  · exact exists_531 hp h3
  · exact exists_532 hp h3
  · exact exists_533 hp h3
  · exact exists_534 hp h3
  · exact exists_535 hp h3
  · exact exists_536 hp h3
  · exact exists_537 hp h3
  · exact exists_538 hp h3
  · exact exists_539 hp h3
  · exact exists_540 hp h3
  · exact exists_541 hp h3
  · exact exists_542 hp h3
private theorem exists_block_543_562 (p : ℕ) (hlo : 543 ≤ p) (hhi : p ≤ 562) (hp : Nat.Prime p) (h3 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_543 hp h3
  · exact exists_544 hp h3
  · exact exists_545 hp h3
  · exact exists_546 hp h3
  · exact exists_547 hp h3
  · exact exists_548 hp h3
  · exact exists_549 hp h3
  · exact exists_550 hp h3
  · exact exists_551 hp h3
  · exact exists_552 hp h3
  · exact exists_553 hp h3
  · exact exists_554 hp h3
  · exact exists_555 hp h3
  · exact exists_556 hp h3
  · exact exists_557 hp h3
  · exact exists_558 hp h3
  · exact exists_559 hp h3
  · exact exists_560 hp h3
  · exact exists_561 hp h3
  · exact exists_562 hp h3
private theorem exists_block_563_582 (p : ℕ) (hlo : 563 ≤ p) (hhi : p ≤ 582) (hp : Nat.Prime p) (h3 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_563 hp h3
  · exact exists_564 hp h3
  · exact exists_565 hp h3
  · exact exists_566 hp h3
  · exact exists_567 hp h3
  · exact exists_568 hp h3
  · exact exists_569 hp h3
  · exact exists_570 hp h3
  · exact exists_571 hp h3
  · exact exists_572 hp h3
  · exact exists_573 hp h3
  · exact exists_574 hp h3
  · exact exists_575 hp h3
  · exact exists_576 hp h3
  · exact exists_577 hp h3
  · exact exists_578 hp h3
  · exact exists_579 hp h3
  · exact exists_580 hp h3
  · exact exists_581 hp h3
  · exact exists_582 hp h3
private theorem exists_block_583_600 (p : ℕ) (hlo : 583 ≤ p) (hhi : p ≤ 600) (hp : Nat.Prime p) (h3 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_583 hp h3
  · exact exists_584 hp h3
  · exact exists_585 hp h3
  · exact exists_586 hp h3
  · exact exists_587 hp h3
  · exact exists_588 hp h3
  · exact exists_589 hp h3
  · exact exists_590 hp h3
  · exact exists_591 hp h3
  · exact exists_592 hp h3
  · exact exists_593 hp h3
  · exact exists_594 hp h3
  · exact exists_595 hp h3
  · exact exists_596 hp h3
  · exact exists_597 hp h3
  · exact exists_598 hp h3
  · exact exists_599 hp h3
  · exact exists_600 hp h3

private theorem exists_of_range (p : ℕ) (hlo : 3 ≤ p) (hN : p ≤ 600) (hp : Nat.Prime p) (h3 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  rcases Nat.lt_or_ge p 23 with h23 | h23
  · exact exists_block_3_22 p hlo (Nat.lt_succ_iff.mp h23) hp h3
  rcases Nat.lt_or_ge p 43 with h43 | h43
  · exact exists_block_23_42 p h23 (Nat.lt_succ_iff.mp h43) hp h3
  rcases Nat.lt_or_ge p 63 with h63 | h63
  · exact exists_block_43_62 p h43 (Nat.lt_succ_iff.mp h63) hp h3
  rcases Nat.lt_or_ge p 83 with h83 | h83
  · exact exists_block_63_82 p h63 (Nat.lt_succ_iff.mp h83) hp h3
  rcases Nat.lt_or_ge p 103 with h103 | h103
  · exact exists_block_83_102 p h83 (Nat.lt_succ_iff.mp h103) hp h3
  rcases Nat.lt_or_ge p 123 with h123 | h123
  · exact exists_block_103_122 p h103 (Nat.lt_succ_iff.mp h123) hp h3
  rcases Nat.lt_or_ge p 143 with h143 | h143
  · exact exists_block_123_142 p h123 (Nat.lt_succ_iff.mp h143) hp h3
  rcases Nat.lt_or_ge p 163 with h163 | h163
  · exact exists_block_143_162 p h143 (Nat.lt_succ_iff.mp h163) hp h3
  rcases Nat.lt_or_ge p 183 with h183 | h183
  · exact exists_block_163_182 p h163 (Nat.lt_succ_iff.mp h183) hp h3
  rcases Nat.lt_or_ge p 203 with h203 | h203
  · exact exists_block_183_202 p h183 (Nat.lt_succ_iff.mp h203) hp h3
  rcases Nat.lt_or_ge p 223 with h223 | h223
  · exact exists_block_203_222 p h203 (Nat.lt_succ_iff.mp h223) hp h3
  rcases Nat.lt_or_ge p 243 with h243 | h243
  · exact exists_block_223_242 p h223 (Nat.lt_succ_iff.mp h243) hp h3
  rcases Nat.lt_or_ge p 263 with h263 | h263
  · exact exists_block_243_262 p h243 (Nat.lt_succ_iff.mp h263) hp h3
  rcases Nat.lt_or_ge p 283 with h283 | h283
  · exact exists_block_263_282 p h263 (Nat.lt_succ_iff.mp h283) hp h3
  rcases Nat.lt_or_ge p 303 with h303 | h303
  · exact exists_block_283_302 p h283 (Nat.lt_succ_iff.mp h303) hp h3
  rcases Nat.lt_or_ge p 323 with h323 | h323
  · exact exists_block_303_322 p h303 (Nat.lt_succ_iff.mp h323) hp h3
  rcases Nat.lt_or_ge p 343 with h343 | h343
  · exact exists_block_323_342 p h323 (Nat.lt_succ_iff.mp h343) hp h3
  rcases Nat.lt_or_ge p 363 with h363 | h363
  · exact exists_block_343_362 p h343 (Nat.lt_succ_iff.mp h363) hp h3
  rcases Nat.lt_or_ge p 383 with h383 | h383
  · exact exists_block_363_382 p h363 (Nat.lt_succ_iff.mp h383) hp h3
  rcases Nat.lt_or_ge p 403 with h403 | h403
  · exact exists_block_383_402 p h383 (Nat.lt_succ_iff.mp h403) hp h3
  rcases Nat.lt_or_ge p 423 with h423 | h423
  · exact exists_block_403_422 p h403 (Nat.lt_succ_iff.mp h423) hp h3
  rcases Nat.lt_or_ge p 443 with h443 | h443
  · exact exists_block_423_442 p h423 (Nat.lt_succ_iff.mp h443) hp h3
  rcases Nat.lt_or_ge p 463 with h463 | h463
  · exact exists_block_443_462 p h443 (Nat.lt_succ_iff.mp h463) hp h3
  rcases Nat.lt_or_ge p 483 with h483 | h483
  · exact exists_block_463_482 p h463 (Nat.lt_succ_iff.mp h483) hp h3
  rcases Nat.lt_or_ge p 503 with h503 | h503
  · exact exists_block_483_502 p h483 (Nat.lt_succ_iff.mp h503) hp h3
  rcases Nat.lt_or_ge p 523 with h523 | h523
  · exact exists_block_503_522 p h503 (Nat.lt_succ_iff.mp h523) hp h3
  rcases Nat.lt_or_ge p 543 with h543 | h543
  · exact exists_block_523_542 p h523 (Nat.lt_succ_iff.mp h543) hp h3
  rcases Nat.lt_or_ge p 563 with h563 | h563
  · exact exists_block_543_562 p h543 (Nat.lt_succ_iff.mp h563) hp h3
  rcases Nat.lt_or_ge p 583 with h583 | h583
  · exact exists_block_563_582 p h563 (Nat.lt_succ_iff.mp h583) hp h3
  exact exists_block_583_600 p h583 hN hp h3

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → p ≤ 600 → p % 3 = 2 → ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 600 < p → p % 3 = 2 → ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2

theorem H1_holds : H1 := by
  intro p hp hlo hhi h3
  exact exists_of_range p (by omega) hhi hp h3

theorem main : H1 → H2 → OMA.R_oeis_a066674_R1.H2 := by
  intro h1 h2 p hp hlo h3
  rcases Nat.lt_or_ge 600 p with h | h
  · exact h2 p hp h h3
  · exact h1 p hp hlo h h3

end OMA.R_oeis_a066674_R1_H2_R1
