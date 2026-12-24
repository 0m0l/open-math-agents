import OMAReductions.R_oeis_a152763_R1_H1_R1
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.NormNum

/-!
The six elementary prime-square carries below remove complete periodic classes
from the nonsquarefree branch of the Catalan divisor problem (OEIS A152763,
Jianing Song). In the residual conditions the carry is tested by floor
division; the split separates the branch with a factor 5 from the branch
requiring a prime at least 7.
-/

namespace OMA.R_oeis_a152763_R1_H1_R1_H2_R1

private theorem lift23 (t : ℕ) :
    (1 + 23 * 20 : ℕ) ^ t ≡ 1 + 460 * t [MOD 529] := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [pow_succ]
    apply (ih.mul_right (1 + 23 * 20)).trans
    rw [show (1 + 460 * t) * (1 + 23 * 20) =
        529 * (400 * t) + (1 + 460 * (t + 1)) by omega]
    exact Nat.ModEq.modulus_mul_add

private theorem carry23 (k : ℕ)
    (hk : k % 11 = 7)
    (hc : 12 ≤ (5 + 260 * (k / 11)) % 23) :
    ∃ p ∈ (2 ^ (k + 1) - 3).primeFactors, ∃ i : ℕ,
      1 ≤ i ∧ i ≤ Nat.log p ((2 ^ k - 2) + (2 ^ k - 2)) ∧
        p ^ i ≤ 2 * ((2 ^ k - 2) % p ^ i) := by
  let t := k / 11
  let d := (5 + 260 * t) % 23
  have hd := Nat.mod_add_div k 11
  rw [hk] at hd
  have hp : (2 : ℕ) ^ 11 ≡ 1 + 23 * 20 [MOD 529] := by decide
  have hp' : (2 : ℕ) ^ 7 ≡ 128 [MOD 529] := by decide
  have h2 : (2 : ℕ) ^ k ≡ 128 * (1 + 460 * t) [MOD 529] := calc
    (2 : ℕ) ^ k = 2 ^ 7 * (2 ^ 11) ^ t := by
      conv_lhs => rw [← hd, pow_add, pow_mul]
    _ ≡ 128 * (1 + 460 * t) [MOD 529] :=
      hp'.mul ((hp.pow t).trans (lift23 t))
  have hh := Nat.mod_add_div (5 + 260 * t) 23
  have hbr : d < 23 := Nat.mod_lt _ (by decide)
  have hval : 128 * (1 + 460 * t) =
      529 * ((5 + 260 * t) / 23 + 100 * t) + (13 + 23 * d) := by
    dsimp [d]
    omega
  have hmod : 529 * ((5 + 260 * t) / 23 + 100 * t) + (13 + 23 * d) ≡
      13 + 23 * d [MOD 529] := Nat.ModEq.modulus_mul_add
  have hlt : 13 + 23 * d < 529 := by omega
  rw [hval] at h2
  have hres := h2.trans hmod
  change (2 : ℕ) ^ k % 529 = (13 + 23 * d) % 529 at hres
  rw [Nat.mod_eq_of_lt hlt] at hres
  have hA := Nat.mod_add_div (2 ^ k) 529
  rw [hres] at hA
  have hn : (2 : ℕ) ^ k - 2 = 529 * (2 ^ k / 529) + (11 + 23 * d) := by omega
  have hrem : ((2 : ℕ) ^ k - 2) % 529 = 11 + 23 * d := by
    rw [hn, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hm : (2 : ℕ) ^ (k + 1) - 3 =
      23 * (1 + 2 * d + 46 * (2 ^ k / 529)) := by
    rw [pow_succ]
    omega
  refine ⟨23, Nat.mem_primeFactors.mpr ⟨by decide, ?_, ?_⟩, 2, by decide, ?_, ?_⟩
  · rw [hm]
    exact dvd_mul_right _ _
  · rw [hm]
    omega
  · apply Nat.le_log_of_pow_le (by decide)
    change 529 ≤ (2 ^ k - 2) + (2 ^ k - 2)
    change 12 ≤ d at hc
    omega
  · change 529 ≤ 2 * (((2 : ℕ) ^ k - 2) % 529)
    rw [hrem]
    change 12 ≤ d at hc
    omega

private theorem lift29 (t : ℕ) :
    (1 + 29 * 1 : ℕ) ^ t ≡ 1 + 29 * t [MOD 841] := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [pow_succ]
    apply (ih.mul_right (1 + 29 * 1)).trans
    rw [show (1 + 29 * t) * (1 + 29 * 1) =
        841 * (1 * t) + (1 + 29 * (t + 1)) by omega]
    exact Nat.ModEq.modulus_mul_add

private theorem carry29 (k : ℕ)
    (hk : k % 28 = 4)
    (hc : 15 ≤ (0 + 16 * (k / 28)) % 29) :
    ∃ p ∈ (2 ^ (k + 1) - 3).primeFactors, ∃ i : ℕ,
      1 ≤ i ∧ i ≤ Nat.log p ((2 ^ k - 2) + (2 ^ k - 2)) ∧
        p ^ i ≤ 2 * ((2 ^ k - 2) % p ^ i) := by
  let t := k / 28
  let d := (0 + 16 * t) % 29
  have hd := Nat.mod_add_div k 28
  rw [hk] at hd
  have hp : (2 : ℕ) ^ 28 ≡ 1 + 29 * 1 [MOD 841] := by decide
  have hp' : (2 : ℕ) ^ 4 ≡ 16 [MOD 841] := by decide
  have h2 : (2 : ℕ) ^ k ≡ 16 * (1 + 29 * t) [MOD 841] := calc
    (2 : ℕ) ^ k = 2 ^ 4 * (2 ^ 28) ^ t := by
      conv_lhs => rw [← hd, pow_add, pow_mul]
    _ ≡ 16 * (1 + 29 * t) [MOD 841] :=
      hp'.mul ((hp.pow t).trans (lift29 t))
  have hh := Nat.mod_add_div (0 + 16 * t) 29
  have hbr : d < 29 := Nat.mod_lt _ (by decide)
  have hval : 16 * (1 + 29 * t) =
      841 * ((0 + 16 * t) / 29 + 0 * t) + (16 + 29 * d) := by
    dsimp [d]
    omega
  have hmod : 841 * ((0 + 16 * t) / 29 + 0 * t) + (16 + 29 * d) ≡
      16 + 29 * d [MOD 841] := Nat.ModEq.modulus_mul_add
  have hlt : 16 + 29 * d < 841 := by omega
  rw [hval] at h2
  have hres := h2.trans hmod
  change (2 : ℕ) ^ k % 841 = (16 + 29 * d) % 841 at hres
  rw [Nat.mod_eq_of_lt hlt] at hres
  have hA := Nat.mod_add_div (2 ^ k) 841
  rw [hres] at hA
  have hn : (2 : ℕ) ^ k - 2 = 841 * (2 ^ k / 841) + (14 + 29 * d) := by omega
  have hrem : ((2 : ℕ) ^ k - 2) % 841 = 14 + 29 * d := by
    rw [hn, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hm : (2 : ℕ) ^ (k + 1) - 3 =
      29 * (1 + 2 * d + 58 * (2 ^ k / 841)) := by
    rw [pow_succ]
    omega
  refine ⟨29, Nat.mem_primeFactors.mpr ⟨by decide, ?_, ?_⟩, 2, by decide, ?_, ?_⟩
  · rw [hm]
    exact dvd_mul_right _ _
  · rw [hm]
    omega
  · apply Nat.le_log_of_pow_le (by decide)
    change 841 ≤ (2 ^ k - 2) + (2 ^ k - 2)
    change 15 ≤ d at hc
    omega
  · change 841 ≤ 2 * (((2 : ℕ) ^ k - 2) % 841)
    rw [hrem]
    change 15 ≤ d at hc
    omega

private theorem lift47 (t : ℕ) :
    (1 + 47 * 22 : ℕ) ^ t ≡ 1 + 1034 * t [MOD 2209] := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [pow_succ]
    apply (ih.mul_right (1 + 47 * 22)).trans
    rw [show (1 + 1034 * t) * (1 + 47 * 22) =
        2209 * (484 * t) + (1 + 1034 * (t + 1)) by omega]
    exact Nat.ModEq.modulus_mul_add

private theorem carry47 (k : ℕ)
    (hk : k % 23 = 18)
    (hc : 24 ≤ (31 + 550 * (k / 23)) % 47) :
    ∃ p ∈ (2 ^ (k + 1) - 3).primeFactors, ∃ i : ℕ,
      1 ≤ i ∧ i ≤ Nat.log p ((2 ^ k - 2) + (2 ^ k - 2)) ∧
        p ^ i ≤ 2 * ((2 ^ k - 2) % p ^ i) := by
  let t := k / 23
  let d := (31 + 550 * t) % 47
  have hd := Nat.mod_add_div k 23
  rw [hk] at hd
  have hp : (2 : ℕ) ^ 23 ≡ 1 + 47 * 22 [MOD 2209] := by decide
  have hp' : (2 : ℕ) ^ 18 ≡ 1482 [MOD 2209] := by decide
  have h2 : (2 : ℕ) ^ k ≡ 1482 * (1 + 1034 * t) [MOD 2209] := calc
    (2 : ℕ) ^ k = 2 ^ 18 * (2 ^ 23) ^ t := by
      conv_lhs => rw [← hd, pow_add, pow_mul]
    _ ≡ 1482 * (1 + 1034 * t) [MOD 2209] :=
      hp'.mul ((hp.pow t).trans (lift47 t))
  have hh := Nat.mod_add_div (31 + 550 * t) 47
  have hbr : d < 47 := Nat.mod_lt _ (by decide)
  have hval : 1482 * (1 + 1034 * t) =
      2209 * ((31 + 550 * t) / 47 + 682 * t) + (25 + 47 * d) := by
    dsimp [d]
    omega
  have hmod : 2209 * ((31 + 550 * t) / 47 + 682 * t) + (25 + 47 * d) ≡
      25 + 47 * d [MOD 2209] := Nat.ModEq.modulus_mul_add
  have hlt : 25 + 47 * d < 2209 := by omega
  rw [hval] at h2
  have hres := h2.trans hmod
  change (2 : ℕ) ^ k % 2209 = (25 + 47 * d) % 2209 at hres
  rw [Nat.mod_eq_of_lt hlt] at hres
  have hA := Nat.mod_add_div (2 ^ k) 2209
  rw [hres] at hA
  have hn : (2 : ℕ) ^ k - 2 = 2209 * (2 ^ k / 2209) + (23 + 47 * d) := by omega
  have hrem : ((2 : ℕ) ^ k - 2) % 2209 = 23 + 47 * d := by
    rw [hn, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hm : (2 : ℕ) ^ (k + 1) - 3 =
      47 * (1 + 2 * d + 94 * (2 ^ k / 2209)) := by
    rw [pow_succ]
    omega
  refine ⟨47, Nat.mem_primeFactors.mpr ⟨by decide, ?_, ?_⟩, 2, by decide, ?_, ?_⟩
  · rw [hm]
    exact dvd_mul_right _ _
  · rw [hm]
    omega
  · apply Nat.le_log_of_pow_le (by decide)
    change 2209 ≤ (2 ^ k - 2) + (2 ^ k - 2)
    change 24 ≤ d at hc
    omega
  · change 2209 ≤ 2 * (((2 : ℕ) ^ k - 2) % 2209)
    rw [hrem]
    change 24 ≤ d at hc
    omega

private theorem lift53 (t : ℕ) :
    (1 + 53 * 36 : ℕ) ^ t ≡ 1 + 1908 * t [MOD 2809] := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [pow_succ]
    apply (ih.mul_right (1 + 53 * 36)).trans
    rw [show (1 + 1908 * t) * (1 + 53 * 36) =
        2809 * (1296 * t) + (1 + 1908 * (t + 1)) by omega]
    exact Nat.ModEq.modulus_mul_add

private theorem carry53 (k : ℕ)
    (hk : k % 52 = 16)
    (hc : 27 ≤ (17 + 1008 * (k / 52)) % 53) :
    ∃ p ∈ (2 ^ (k + 1) - 3).primeFactors, ∃ i : ℕ,
      1 ≤ i ∧ i ≤ Nat.log p ((2 ^ k - 2) + (2 ^ k - 2)) ∧
        p ^ i ≤ 2 * ((2 ^ k - 2) % p ^ i) := by
  let t := k / 52
  let d := (17 + 1008 * t) % 53
  have hd := Nat.mod_add_div k 52
  rw [hk] at hd
  have hp : (2 : ℕ) ^ 52 ≡ 1 + 53 * 36 [MOD 2809] := by decide
  have hp' : (2 : ℕ) ^ 16 ≡ 929 [MOD 2809] := by decide
  have h2 : (2 : ℕ) ^ k ≡ 929 * (1 + 1908 * t) [MOD 2809] := calc
    (2 : ℕ) ^ k = 2 ^ 16 * (2 ^ 52) ^ t := by
      conv_lhs => rw [← hd, pow_add, pow_mul]
    _ ≡ 929 * (1 + 1908 * t) [MOD 2809] :=
      hp'.mul ((hp.pow t).trans (lift53 t))
  have hh := Nat.mod_add_div (17 + 1008 * t) 53
  have hbr : d < 53 := Nat.mod_lt _ (by decide)
  have hval : 929 * (1 + 1908 * t) =
      2809 * ((17 + 1008 * t) / 53 + 612 * t) + (28 + 53 * d) := by
    dsimp [d]
    omega
  have hmod : 2809 * ((17 + 1008 * t) / 53 + 612 * t) + (28 + 53 * d) ≡
      28 + 53 * d [MOD 2809] := Nat.ModEq.modulus_mul_add
  have hlt : 28 + 53 * d < 2809 := by omega
  rw [hval] at h2
  have hres := h2.trans hmod
  change (2 : ℕ) ^ k % 2809 = (28 + 53 * d) % 2809 at hres
  rw [Nat.mod_eq_of_lt hlt] at hres
  have hA := Nat.mod_add_div (2 ^ k) 2809
  rw [hres] at hA
  have hn : (2 : ℕ) ^ k - 2 = 2809 * (2 ^ k / 2809) + (26 + 53 * d) := by omega
  have hrem : ((2 : ℕ) ^ k - 2) % 2809 = 26 + 53 * d := by
    rw [hn, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hm : (2 : ℕ) ^ (k + 1) - 3 =
      53 * (1 + 2 * d + 106 * (2 ^ k / 2809)) := by
    rw [pow_succ]
    omega
  refine ⟨53, Nat.mem_primeFactors.mpr ⟨by decide, ?_, ?_⟩, 2, by decide, ?_, ?_⟩
  · rw [hm]
    exact dvd_mul_right _ _
  · rw [hm]
    omega
  · apply Nat.le_log_of_pow_le (by decide)
    change 2809 ≤ (2 ^ k - 2) + (2 ^ k - 2)
    change 27 ≤ d at hc
    omega
  · change 2809 ≤ 2 * (((2 : ℕ) ^ k - 2) % 2809)
    rw [hrem]
    change 27 ≤ d at hc
    omega

private theorem lift5 (t : ℕ) :
    (1 + 5 * 3 : ℕ) ^ t ≡ 1 + 15 * t [MOD 25] := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [pow_succ]
    apply (ih.mul_right (1 + 5 * 3)).trans
    rw [show (1 + 15 * t) * (1 + 5 * 3) =
        25 * (9 * t) + (1 + 15 * (t + 1)) by omega]
    exact Nat.ModEq.modulus_mul_add

private theorem carry5 (k : ℕ)
    (hk : k % 4 = 2)
    (hc : 3 ≤ (0 + 12 * (k / 4)) % 5) :
    ∃ p ∈ (2 ^ (k + 1) - 3).primeFactors, ∃ i : ℕ,
      1 ≤ i ∧ i ≤ Nat.log p ((2 ^ k - 2) + (2 ^ k - 2)) ∧
        p ^ i ≤ 2 * ((2 ^ k - 2) % p ^ i) := by
  let t := k / 4
  let d := (0 + 12 * t) % 5
  have hd := Nat.mod_add_div k 4
  rw [hk] at hd
  have hp : (2 : ℕ) ^ 4 ≡ 1 + 5 * 3 [MOD 25] := by decide
  have hp' : (2 : ℕ) ^ 2 ≡ 4 [MOD 25] := by decide
  have h2 : (2 : ℕ) ^ k ≡ 4 * (1 + 15 * t) [MOD 25] := calc
    (2 : ℕ) ^ k = 2 ^ 2 * (2 ^ 4) ^ t := by
      conv_lhs => rw [← hd, pow_add, pow_mul]
    _ ≡ 4 * (1 + 15 * t) [MOD 25] :=
      hp'.mul ((hp.pow t).trans (lift5 t))
  have hh := Nat.mod_add_div (0 + 12 * t) 5
  have hbr : d < 5 := Nat.mod_lt _ (by decide)
  have hval : 4 * (1 + 15 * t) =
      25 * ((0 + 12 * t) / 5 + 0 * t) + (4 + 5 * d) := by
    dsimp [d]
    omega
  have hmod : 25 * ((0 + 12 * t) / 5 + 0 * t) + (4 + 5 * d) ≡
      4 + 5 * d [MOD 25] := Nat.ModEq.modulus_mul_add
  have hlt : 4 + 5 * d < 25 := by omega
  rw [hval] at h2
  have hres := h2.trans hmod
  change (2 : ℕ) ^ k % 25 = (4 + 5 * d) % 25 at hres
  rw [Nat.mod_eq_of_lt hlt] at hres
  have hA := Nat.mod_add_div (2 ^ k) 25
  rw [hres] at hA
  have hn : (2 : ℕ) ^ k - 2 = 25 * (2 ^ k / 25) + (2 + 5 * d) := by omega
  have hrem : ((2 : ℕ) ^ k - 2) % 25 = 2 + 5 * d := by
    rw [hn, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hm : (2 : ℕ) ^ (k + 1) - 3 =
      5 * (1 + 2 * d + 10 * (2 ^ k / 25)) := by
    rw [pow_succ]
    omega
  refine ⟨5, Nat.mem_primeFactors.mpr ⟨by decide, ?_, ?_⟩, 2, by decide, ?_, ?_⟩
  · rw [hm]
    exact dvd_mul_right _ _
  · rw [hm]
    omega
  · apply Nat.le_log_of_pow_le (by decide)
    change 25 ≤ (2 ^ k - 2) + (2 ^ k - 2)
    change 3 ≤ d at hc
    omega
  · change 25 ≤ 2 * (((2 : ℕ) ^ k - 2) % 25)
    rw [hrem]
    change 3 ≤ d at hc
    omega

private theorem lift19 (t : ℕ) :
    (1 + 19 * 3 : ℕ) ^ t ≡ 1 + 57 * t [MOD 361] := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [pow_succ]
    apply (ih.mul_right (1 + 19 * 3)).trans
    rw [show (1 + 57 * t) * (1 + 19 * 3) =
        361 * (9 * t) + (1 + 57 * (t + 1)) by omega]
    exact Nat.ModEq.modulus_mul_add

private theorem carry19 (k : ℕ)
    (hk : k % 18 = 12)
    (hc : 10 ≤ (6 + 33 * (k / 18)) % 19) :
    ∃ p ∈ (2 ^ (k + 1) - 3).primeFactors, ∃ i : ℕ,
      1 ≤ i ∧ i ≤ Nat.log p ((2 ^ k - 2) + (2 ^ k - 2)) ∧
        p ^ i ≤ 2 * ((2 ^ k - 2) % p ^ i) := by
  let t := k / 18
  let d := (6 + 33 * t) % 19
  have hd := Nat.mod_add_div k 18
  rw [hk] at hd
  have hp : (2 : ℕ) ^ 18 ≡ 1 + 19 * 3 [MOD 361] := by decide
  have hp' : (2 : ℕ) ^ 12 ≡ 125 [MOD 361] := by decide
  have h2 : (2 : ℕ) ^ k ≡ 125 * (1 + 57 * t) [MOD 361] := calc
    (2 : ℕ) ^ k = 2 ^ 12 * (2 ^ 18) ^ t := by
      conv_lhs => rw [← hd, pow_add, pow_mul]
    _ ≡ 125 * (1 + 57 * t) [MOD 361] :=
      hp'.mul ((hp.pow t).trans (lift19 t))
  have hh := Nat.mod_add_div (6 + 33 * t) 19
  have hbr : d < 19 := Nat.mod_lt _ (by decide)
  have hval : 125 * (1 + 57 * t) =
      361 * ((6 + 33 * t) / 19 + 18 * t) + (11 + 19 * d) := by
    dsimp [d]
    omega
  have hmod : 361 * ((6 + 33 * t) / 19 + 18 * t) + (11 + 19 * d) ≡
      11 + 19 * d [MOD 361] := Nat.ModEq.modulus_mul_add
  have hlt : 11 + 19 * d < 361 := by omega
  rw [hval] at h2
  have hres := h2.trans hmod
  change (2 : ℕ) ^ k % 361 = (11 + 19 * d) % 361 at hres
  rw [Nat.mod_eq_of_lt hlt] at hres
  have hA := Nat.mod_add_div (2 ^ k) 361
  rw [hres] at hA
  have hn : (2 : ℕ) ^ k - 2 = 361 * (2 ^ k / 361) + (9 + 19 * d) := by omega
  have hrem : ((2 : ℕ) ^ k - 2) % 361 = 9 + 19 * d := by
    rw [hn, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hm : (2 : ℕ) ^ (k + 1) - 3 =
      19 * (1 + 2 * d + 38 * (2 ^ k / 361)) := by
    rw [pow_succ]
    omega
  refine ⟨19, Nat.mem_primeFactors.mpr ⟨by decide, ?_, ?_⟩, 2, by decide, ?_, ?_⟩
  · rw [hm]
    exact dvd_mul_right _ _
  · rw [hm]
    omega
  · apply Nat.le_log_of_pow_le (by decide)
    change 361 ≤ (2 ^ k - 2) + (2 ^ k - 2)
    change 10 ≤ d at hc
    omega
  · change 361 ≤ 2 * (((2 : ℕ) ^ k - 2) % 361)
    rw [hrem]
    change 10 ≤ d at hc
    omega

private theorem quotient_carry {p i n : ℕ} (hp : p.Prime) (hi : 2 ≤ i)
    (hb : p ^ i ≤ n + n) (hq : 2 * (n / p ^ i) < (n + n) / p ^ i) :
    1 ≤ i ∧ i ≤ Nat.log p (n + n) ∧ p ^ i ≤ 2 * (n % p ^ i) := by
  have hpos : 0 < p ^ i := Nat.pow_pos hp.pos
  refine ⟨by omega, Nat.le_log_of_pow_le hp.one_lt hb, ?_⟩
  rw [Nat.add_div hpos] at hq
  split at hq <;> omega

def H1 : Prop := ∀ k : ℕ, 3 ≤ k → Even k →
  let m := 2 ^ (k + 1) - 3
  let n := 2 ^ k - 2
  ¬ Squarefree m → m.divisors.card = k →
  5 ∣ m →
  ¬ (k % 4 = 2 ∧ 3 ≤ (0 + 12 * (k / 4)) % 5) →
  ¬ (k % 18 = 12 ∧ 10 ≤ (6 + 33 * (k / 18)) % 19) →
  ¬ (k % 11 = 7 ∧ 12 ≤ (5 + 260 * (k / 11)) % 23) →
  ¬ (k % 28 = 4 ∧ 15 ≤ (0 + 16 * (k / 28)) % 29) →
  ¬ (k % 23 = 18 ∧ 24 ≤ (31 + 550 * (k / 23)) % 47) →
  ¬ (k % 52 = 16 ∧ 27 ≤ (17 + 1008 * (k / 52)) % 53) →
  ∃ p ∈ m.primeFactors, ∃ i : ℕ, 2 ≤ i ∧ p ^ i ≤ n + n ∧
    2 * (n / p ^ i) < (n + n) / p ^ i

def H2 : Prop := ∀ k : ℕ, 3 ≤ k → Even k →
  let m := 2 ^ (k + 1) - 3
  let n := 2 ^ k - 2
  ¬ Squarefree m → m.divisors.card = k →
  ¬ 5 ∣ m →
  ¬ (k % 4 = 2 ∧ 3 ≤ (0 + 12 * (k / 4)) % 5) →
  ¬ (k % 18 = 12 ∧ 10 ≤ (6 + 33 * (k / 18)) % 19) →
  ¬ (k % 11 = 7 ∧ 12 ≤ (5 + 260 * (k / 11)) % 23) →
  ¬ (k % 28 = 4 ∧ 15 ≤ (0 + 16 * (k / 28)) % 29) →
  ¬ (k % 23 = 18 ∧ 24 ≤ (31 + 550 * (k / 23)) % 47) →
  ¬ (k % 52 = 16 ∧ 27 ≤ (17 + 1008 * (k / 52)) % 53) →
  ∃ p ∈ m.primeFactors, 7 ≤ p ∧ ∃ i : ℕ, 2 ≤ i ∧ p ^ i ≤ n + n ∧
    2 * (n / p ^ i) < (n + n) / p ^ i

theorem main : H1 → H2 → OMA.R_oeis_a152763_R1_H1_R1.H2 := by
  intro left right k hk he
  dsimp only
  intro hsq hdivs
  by_cases h5 : (k % 4 = 2 ∧ 3 ≤ (0 + 12 * (k / 4)) % 5)
  · exact carry5 k h5.1 h5.2
  by_cases h19 : (k % 18 = 12 ∧ 10 ≤ (6 + 33 * (k / 18)) % 19)
  · exact carry19 k h19.1 h19.2
  by_cases h23 : (k % 11 = 7 ∧ 12 ≤ (5 + 260 * (k / 11)) % 23)
  · exact carry23 k h23.1 h23.2
  by_cases h29 : (k % 28 = 4 ∧ 15 ≤ (0 + 16 * (k / 28)) % 29)
  · exact carry29 k h29.1 h29.2
  by_cases h47 : (k % 23 = 18 ∧ 24 ≤ (31 + 550 * (k / 23)) % 47)
  · exact carry47 k h47.1 h47.2
  by_cases h53 : (k % 52 = 16 ∧ 27 ≤ (17 + 1008 * (k / 52)) % 53)
  · exact carry53 k h53.1 h53.2
  by_cases hfive : 5 ∣ (2 ^ (k + 1) - 3)
  · obtain ⟨p, hp, i, hi, hb, hq⟩ := left k hk he hsq hdivs hfive h5 h19 h23 h29 h47 h53
    exact ⟨p, hp, i, quotient_carry (Nat.prime_of_mem_primeFactors hp) hi hb hq⟩
  · obtain ⟨p, hp, _, i, hi, hb, hq⟩ := right k hk he hsq hdivs hfive h5 h19 h23 h29 h47 h53
    exact ⟨p, hp, i, quotient_carry (Nat.prime_of_mem_primeFactors hp) hi hb hq⟩

end OMA.R_oeis_a152763_R1_H1_R1_H2_R1

