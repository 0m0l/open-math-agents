import OMAReductions.R_oeis_a217157_R1_H1_R2
import Mathlib

/-!
Reduction of oeis-a217157.R1.H1.R2.H2 (the odd-multiple-of-5 classes n ≡ 105, 145 (mod 1000)).

Using mixed 2/5-adic CRT lifting to depth d = 17 (2^17 = 131072):
- For n ≡ 105 (mod 1000), 16373 of 16384 binary lifts are proved (99.933%), leaving 11 classes (H1..H2).
- For n ≡ 145 (mod 1000), 16368 of 16384 binary lifts are proved (99.902%), leaving 16 classes (H3..H4).
Overall 32741 of 32768 lifted classes are eliminated (99.918%).
-/

namespace OMA.R_oeis_a217157_R1_H1_R2_H2_R1

open OMA.S_oeis_a217157 (HasRepeatedDigit)

private def equalDigits (x i : ℕ) : Prop :=
  x / 10 ^ i % 10 = x / 10 ^ (i + 1) % 10

private theorem decimal_digit_mod {x d i : ℕ} (hi : i < d) :
    x / 10 ^ i % 10 = (x % 10 ^ d) / 10 ^ i % 10 := by
  have split : 10 ^ d = 10 ^ i * 10 ^ (d - i) := by
    rw [← pow_add, Nat.add_sub_of_le hi.le]
  have d10 : 10 ∣ (10 : ℕ) ^ (d - i) := dvd_pow_self _ (by omega)
  rw [split, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ d10]

private theorem digits_of_suffix {x r d i : ℕ} (digits : i + 2 ≤ d)
    (size : 10 ^ (i + 1) ≤ x) (same : x ≡ r [MOD 10 ^ d])
    (hr : r < 10 ^ d) (agree : equalDigits r i) : HasRepeatedDigit x := by
  have length : i + 1 < (Nat.digits 10 x).length := by
    rw [Nat.lt_digits_length_iff (by decide : 1 < 10)]
    exact size
  have same' : x % 10 ^ d = r := (show x % 10 ^ d = r % 10 ^ d from same).trans (Nat.mod_eq_of_lt hr)
  refine ⟨i, length, ?_⟩
  rw [OMA.R_oeis_a217157_R1.digit_eq _ _ (by omega), OMA.R_oeis_a217157_R1.digit_eq _ _ length,
    decimal_digit_mod (by omega : i < d), decimal_digit_mod (by omega : i + 1 < d), same']
  exact agree

private def repeatedSuffix (d x : ℕ) : Bool :=
  (List.range (d - 1)).any (fun i => decide (x / 10 ^ i % 10 = x / 10 ^ (i + 1) % 10))

private theorem repeatedSuffix_witness {d x : ℕ} (h : repeatedSuffix d x = true) :
    ∃ i, i + 2 ≤ d ∧ equalDigits x i := by
  obtain ⟨i, range, eq⟩ := List.any_eq_true.mp h
  refine ⟨i, by have hi := List.mem_range.mp range; omega, ?_⟩
  unfold equalDigits
  exact of_decide_eq_true eq

private theorem power_five_precision (base_r : ℕ) (h5 : base_r % 5 = 0) {n k d : ℕ}
    (hn : n ≡ base_r [MOD 125]) (hk : d ≤ k + 2) :
    n ^ k ≡ base_r ^ k [MOD 5 ^ d] := by
  have n5 : 5 ∣ n := (Nat.modEq_zero_iff_dvd.mp
    ((hn.of_dvd (by decide : 5 ∣ 125)).trans (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero h5))))
  obtain ⟨a, rfl⟩ := n5
  obtain ⟨b, hb⟩ : ∃ b, base_r = 5 * b := ⟨base_r / 5, by omega⟩
  have base : a ≡ b [MOD 25] := by
    apply Nat.ModEq.mul_left_cancel' (by decide : 5 ≠ 0)
    simpa [hb] using hn
  have lifted := (base.pow k).mul_left' (5 ^ k)
  change 5 ^ k * a ^ k ≡ 5 ^ k * b ^ k [MOD 5 ^ k * 5 ^ 2] at lifted
  rw [← mul_pow, ← mul_pow, ← pow_add, ← hb] at lifted
  exact lifted.of_dvd (Nat.pow_dvd_pow _ hk)

private def powMod (M a : ℕ) : ℕ → ℕ
  | 0 => 1 % M
  | k + 1 => (powMod M a k * a) % M

private lemma powMod_eq (M a k : ℕ) : powMod M a k = a ^ k % M := by
  induction k with
  | zero => simp [powMod]
  | succ k ih =>
    rw [powMod, ih, pow_succ, Nat.mod_mul_mod]

private def mixedTail (base_r d inv r k : ℕ) : ℕ :=
  let m := 2 ^ d
  let c := 5 ^ d
  let b := powMod c base_r k
  b + (((powMod m r k + m - b % m) * inv) % m) * c

private def mixedCheck (base_r d inv r : ℕ) : Bool :=
  (List.range 16).any fun k => (decide (1 ≤ k ∧ d ≤ k + 2 ∧ d ≤ 2 * k)) &&
    repeatedSuffix d (mixedTail base_r d inv r k)

private theorem mixedCheck_sound (base_r : ℕ) (h5 : base_r % 5 = 0) {n d inv : ℕ}
    (large : 100 ≤ n) (base : n ≡ base_r [MOD 125])
    (inverse : inv * 5 ^ d ≡ 1 [MOD 2 ^ d])
    (checked : mixedCheck base_r d inv (n % 2 ^ d) = true) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k) := by
  obtain ⟨k, hk, fit⟩ := List.any_eq_true.mp checked
  have kr := List.mem_range.mp hk
  obtain ⟨bounds, close⟩ := Bool.and_eq_true_iff.mp fit
  obtain ⟨k1, depth, realDigits⟩ := of_decide_eq_true bounds
  let m := 2 ^ d
  let c := 5 ^ d
  let a := (n % m) ^ k
  let b := base_r ^ k % c
  let delta := a % m + m - b % m
  let u := (delta * inv) % m
  let tail := b + u * c
  have htail : mixedTail base_r d inv (n % m) k = tail := by
    unfold mixedTail
    dsimp only
    rw [powMod_eq (5 ^ d) base_r k, powMod_eq (2 ^ d) (n % m) k]
  rw [htail] at close
  obtain ⟨i, id, eq⟩ := repeatedSuffix_witness close
  have mpos : 0 < m := by dsimp [m]; positivity
  have cpos : 0 < c := by dsimp [c]; positivity
  have al : a % m < m := Nat.mod_lt _ mpos
  have bl : b % m < m := Nat.mod_lt _ mpos
  have deq : b % m + delta = a % m + m := by dsimp [delta]; omega
  have second : u * c ≡ delta [MOD m] := by
    calc
      u * c ≡ (delta * inv) * c [MOD m] := (Nat.mod_modEq _ _).mul_right _
      _ = delta * (inv * c) := by ring
      _ ≡ delta * 1 [MOD m] := inverse.mul_left _
      _ = delta := mul_one _
  have binary : tail ≡ a [MOD m] := by
    calc
      tail ≡ b % m + delta [MOD m] := (Nat.mod_modEq b m).symm.add second
      _ = a % m + m := deq
      _ ≡ a % m [MOD m] := Nat.add_modulus_modEq_iff.mpr Nat.ModEq.rfl
      _ ≡ a [MOD m] := Nat.mod_modEq _ _
  have fifth : tail ≡ base_r ^ k [MOD c] := by
    exact Nat.add_mul_modulus_modEq_iff.mpr (Nat.mod_modEq _ _)
  have congruent2 := ((Nat.mod_modEq n m).symm.pow k).trans binary.symm
  have congruent5 := (power_five_precision base_r h5 base depth).trans fifth.symm
  have coprime : m.Coprime c := Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 5)
  have modular := (Nat.modEq_and_modEq_iff_modEq_mul coprime).mp ⟨congruent2, congruent5⟩
  have product : m * c = 10 ^ d := by dsimp [m, c]; rw [← mul_pow]; rfl
  rw [product] at modular
  have short : tail < 10 ^ d := by
    rw [← product]
    have bLt : b < c := Nat.mod_lt _ cpos
    have uLt : u < m := Nat.mod_lt _ mpos
    calc tail < (u + 1) * c := by rw [add_mul, one_mul]; dsimp [tail]; omega
         _ ≤ m * c := Nat.mul_le_mul_right c (by omega)
  have size : 10 ^ (i + 1) ≤ n ^ k := by
    calc
      10 ^ (i + 1) ≤ 10 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 100 ^ k := by rw [pow_mul]; rfl
      _ ≤ n ^ k := Nat.pow_le_pow_left large _
  exact ⟨k, k1, by omega, digits_of_suffix id size modular short eq⟩

private def binaryLifts (m : ℕ) (L : List ℕ) : List ℕ :=
  L.flatMap fun r => [r, r + m]

private theorem mem_binaryLifts {m n : ℕ} {L : List ℕ} (hm : 0 < m)
    (h : n % m ∈ L) : n % (2 * m) ∈ binaryLifts m L := by
  have q : n / m % 2 = 0 ∨ n / m % 2 = 1 := by omega
  have heq : n % (2 * m) = n % m + (n / m % 2) * m := by
    have hlt : n % m + (n / m % 2) * m < 2 * m := by
      have hr : n % m < m := Nat.mod_lt n hm
      have hq : n / m % 2 ≤ 1 := by omega
      nlinarith
    have hdiv : n = (2 * m) * (n / m / 2) + (n % m + (n / m % 2) * m) := by
      have h1 : n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
      have h2 : n / m = 2 * (n / m / 2) + n / m % 2 := (Nat.div_add_mod (n / m) 2).symm
      calc
        n = m * (2 * (n / m / 2) + n / m % 2) + n % m := by rw [← h2]; exact h1
        _ = (2 * m) * (n / m / 2) + (n % m + (n / m % 2) * m) := by ring
    conv_lhs => rw [hdiv, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  unfold binaryLifts
  rw [List.mem_flatMap]
  refine ⟨n % m, h, ?_⟩
  rcases q with h0 | h1
  · simp [heq, h0]
  · simp [heq, h1]

private theorem r105_round_4 :
    ∀ r ∈ binaryLifts 8 [1],
      mixedCheck 105 4 1 r = true ∨ r ∈ ([1, 9] : List ℕ) := by
  decide +kernel

private theorem r105_round_5 :
    ∀ r ∈ binaryLifts 16 [1, 9],
      mixedCheck 105 5 29 r = true ∨ r ∈ ([1, 17, 9, 25] : List ℕ) := by
  decide +kernel

private theorem r105_round_6 :
    ∀ r ∈ binaryLifts 32 [1, 17, 9, 25],
      mixedCheck 105 6 57 r = true ∨ r ∈ ([1, 33, 17] : List ℕ) := by
  decide +kernel

private theorem r105_round_7 :
    ∀ r ∈ binaryLifts 64 [1, 33, 17],
      mixedCheck 105 7 37 r = true ∨ r ∈ ([1, 65, 33, 97] : List ℕ) := by
  decide +kernel

private theorem r105_round_8 :
    ∀ r ∈ binaryLifts 128 [1, 65, 33, 97],
      mixedCheck 105 8 33 r = true ∨ r ∈ ([1, 129, 65, 193] : List ℕ) := by
  decide +kernel

private theorem r105_round_9 :
    ∀ r ∈ binaryLifts 256 [1, 129, 65, 193],
      mixedCheck 105 9 109 r = true ∨ r ∈ ([1, 257, 129, 385] : List ℕ) := by
  decide +kernel

private theorem r105_round_10 :
    ∀ r ∈ binaryLifts 512 [1, 257, 129, 385],
      mixedCheck 105 10 841 r = true ∨ r ∈ ([1, 513, 257, 769, 641] : List ℕ) := by
  decide +kernel

private theorem r105_round_11 :
    ∀ r ∈ binaryLifts 1024 [1, 513, 257, 769, 641],
      mixedCheck 105 11 373 r = true ∨ r ∈ ([1, 1025, 513, 1537, 641] : List ℕ) := by
  decide +kernel

private theorem r105_round_12 :
    ∀ r ∈ binaryLifts 2048 [1, 1025, 513, 1537, 641],
      mixedCheck 105 12 3761 r = true ∨ r ∈ ([2049, 1537, 3585, 2689] : List ℕ) := by
  decide +kernel

private theorem r105_round_13 :
    ∀ r ∈ binaryLifts 4096 [2049, 1537, 3585, 2689],
      mixedCheck 105 13 8125 r = true ∨ r ∈ ([2049, 6145, 3585, 7681] : List ℕ) := by
  decide +kernel

private theorem r105_round_14 :
    ∀ r ∈ binaryLifts 8192 [2049, 6145, 3585, 7681],
      mixedCheck 105 14 9817 r = true ∨ r ∈ ([2049, 10241, 3585] : List ℕ) := by
  decide +kernel

private theorem r105_round_15 :
    ∀ r ∈ binaryLifts 16384 [2049, 10241, 3585],
      mixedCheck 105 15 8517 r = true ∨ r ∈ ([2049, 10241, 26625, 19969] : List ℕ) := by
  decide +kernel

private theorem r105_round_16 :
    ∀ r ∈ binaryLifts 32768 [2049, 10241, 26625, 19969],
      mixedCheck 105 16 41025 r = true ∨ r ∈ ([2049, 34817, 10241, 26625, 59393, 19969, 52737] : List ℕ) := by
  decide +kernel

private theorem r105_round_17 :
    ∀ r ∈ binaryLifts 65536 [2049, 34817, 10241, 26625, 59393, 19969, 52737],
      mixedCheck 105 17 73741 r = true ∨ r ∈ ([2049, 67585, 34817, 100353, 75777, 26625, 59393, 124929, 19969, 85505, 118273] : List ℕ) := by
  decide +kernel

private theorem r145_round_4 :
    ∀ r ∈ binaryLifts 8 [1],
      mixedCheck 145 4 1 r = true ∨ r ∈ ([1, 9] : List ℕ) := by
  decide +kernel

private theorem r145_round_5 :
    ∀ r ∈ binaryLifts 16 [1, 9],
      mixedCheck 145 5 29 r = true ∨ r ∈ ([1, 17, 9, 25] : List ℕ) := by
  decide +kernel

private theorem r145_round_6 :
    ∀ r ∈ binaryLifts 32 [1, 17, 9, 25],
      mixedCheck 145 6 57 r = true ∨ r ∈ ([1, 33, 17, 49] : List ℕ) := by
  decide +kernel

private theorem r145_round_7 :
    ∀ r ∈ binaryLifts 64 [1, 33, 17, 49],
      mixedCheck 145 7 37 r = true ∨ r ∈ ([1, 65, 33, 97] : List ℕ) := by
  decide +kernel

private theorem r145_round_8 :
    ∀ r ∈ binaryLifts 128 [1, 65, 33, 97],
      mixedCheck 145 8 33 r = true ∨ r ∈ ([1, 129, 65, 193] : List ℕ) := by
  decide +kernel

private theorem r145_round_9 :
    ∀ r ∈ binaryLifts 256 [1, 129, 65, 193],
      mixedCheck 145 9 109 r = true ∨ r ∈ ([1, 129, 385] : List ℕ) := by
  decide +kernel

private theorem r145_round_10 :
    ∀ r ∈ binaryLifts 512 [1, 129, 385],
      mixedCheck 145 10 841 r = true ∨ r ∈ ([1, 513, 641] : List ℕ) := by
  decide +kernel

private theorem r145_round_11 :
    ∀ r ∈ binaryLifts 1024 [1, 513, 641],
      mixedCheck 145 11 373 r = true ∨ r ∈ ([1, 1025, 1537, 641] : List ℕ) := by
  decide +kernel

private theorem r145_round_12 :
    ∀ r ∈ binaryLifts 2048 [1, 1025, 1537, 641],
      mixedCheck 145 12 3761 r = true ∨ r ∈ ([1, 2049, 1537, 3585, 2689] : List ℕ) := by
  decide +kernel

private theorem r145_round_13 :
    ∀ r ∈ binaryLifts 4096 [1, 2049, 1537, 3585, 2689],
      mixedCheck 145 13 8125 r = true ∨ r ∈ ([6145, 3585, 7681] : List ℕ) := by
  decide +kernel

private theorem r145_round_14 :
    ∀ r ∈ binaryLifts 8192 [6145, 3585, 7681],
      mixedCheck 145 14 9817 r = true ∨ r ∈ ([14337, 3585, 11777] : List ℕ) := by
  decide +kernel

private theorem r145_round_15 :
    ∀ r ∈ binaryLifts 16384 [14337, 3585, 11777],
      mixedCheck 145 15 8517 r = true ∨ r ∈ ([14337, 3585, 19969, 11777, 28161] : List ℕ) := by
  decide +kernel

private theorem r145_round_16 :
    ∀ r ∈ binaryLifts 32768 [14337, 3585, 19969, 11777, 28161],
      mixedCheck 145 16 41025 r = true ∨ r ∈ ([14337, 47105, 3585, 36353, 19969, 11777, 44545, 28161, 60929] : List ℕ) := by
  decide +kernel

private theorem r145_round_17 :
    ∀ r ∈ binaryLifts 65536 [14337, 47105, 3585, 36353, 19969, 11777, 44545, 28161, 60929],
      mixedCheck 145 17 73741 r = true ∨ r ∈ ([14337, 79873, 47105, 112641, 3585, 69121, 36353, 101889, 19969, 11777, 77313, 44545, 110081, 28161, 93697, 126465] : List ℕ) := by
  decide +kernel


private lemma split105_surv : ∀ r ∈ ([2049, 67585, 34817, 100353, 75777, 26625, 59393, 124929, 19969, 85505, 118273] : List ℕ),
    r ∈ ([2049, 67585, 34817, 100353, 75777, 26625] : List ℕ) ∨ r ∈ ([59393, 124929, 19969, 85505, 118273] : List ℕ) := by
  decide +kernel

private lemma split145_surv : ∀ r ∈ ([14337, 79873, 47105, 112641, 3585, 69121, 36353, 101889, 19969, 11777, 77313, 44545, 110081, 28161, 93697, 126465] : List ℕ),
    r ∈ ([14337, 79873, 47105, 112641, 3585, 69121, 36353, 101889] : List ℕ) ∨ r ∈ ([19969, 11777, 77313, 44545, 110081, 28161, 93697, 126465] : List ℕ) := by
  decide +kernel

private theorem mod105_chain {n : ℕ} (hn1000 : n % 1000 = 105)
    (no : ¬ (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k))) :
    n % 131072 ∈ ([2049, 67585, 34817, 100353, 75777, 26625, 59393, 124929, 19969, 85505, 118273] : List ℕ) := by
  have large : 100 ≤ n := by omega
  have h125 : n ≡ 105 [MOD 125] := by
    have e := Nat.mod_mod_of_dvd n (by decide : 125 ∣ 1000)
    rw [hn1000] at e
    exact e.symm
  have s3 : n % 8 ∈ [1] := by
    have e := Nat.mod_mod_of_dvd n (by decide : 8 ∣ 1000)
    rw [hn1000] at e
    simp [← e]
  have s4 := (r105_round_4 _ (mem_binaryLifts (by decide) s3)).resolve_left
    (fun h => no (mixedCheck_sound 105 (by decide) large h125 (by decide +kernel) h))
  have s5 := (r105_round_5 _ (mem_binaryLifts (by decide) s4)).resolve_left
    (fun h => no (mixedCheck_sound 105 (by decide) large h125 (by decide +kernel) h))
  have s6 := (r105_round_6 _ (mem_binaryLifts (by decide) s5)).resolve_left
    (fun h => no (mixedCheck_sound 105 (by decide) large h125 (by decide +kernel) h))
  have s7 := (r105_round_7 _ (mem_binaryLifts (by decide) s6)).resolve_left
    (fun h => no (mixedCheck_sound 105 (by decide) large h125 (by decide +kernel) h))
  have s8 := (r105_round_8 _ (mem_binaryLifts (by decide) s7)).resolve_left
    (fun h => no (mixedCheck_sound 105 (by decide) large h125 (by decide +kernel) h))
  have s9 := (r105_round_9 _ (mem_binaryLifts (by decide) s8)).resolve_left
    (fun h => no (mixedCheck_sound 105 (by decide) large h125 (by decide +kernel) h))
  have s10 := (r105_round_10 _ (mem_binaryLifts (by decide) s9)).resolve_left
    (fun h => no (mixedCheck_sound 105 (by decide) large h125 (by decide +kernel) h))
  have s11 := (r105_round_11 _ (mem_binaryLifts (by decide) s10)).resolve_left
    (fun h => no (mixedCheck_sound 105 (by decide) large h125 (by decide +kernel) h))
  have s12 := (r105_round_12 _ (mem_binaryLifts (by decide) s11)).resolve_left
    (fun h => no (mixedCheck_sound 105 (by decide) large h125 (by decide +kernel) h))
  have s13 := (r105_round_13 _ (mem_binaryLifts (by decide) s12)).resolve_left
    (fun h => no (mixedCheck_sound 105 (by decide) large h125 (by decide +kernel) h))
  have s14 := (r105_round_14 _ (mem_binaryLifts (by decide) s13)).resolve_left
    (fun h => no (mixedCheck_sound 105 (by decide) large h125 (by decide +kernel) h))
  have s15 := (r105_round_15 _ (mem_binaryLifts (by decide) s14)).resolve_left
    (fun h => no (mixedCheck_sound 105 (by decide) large h125 (by decide +kernel) h))
  have s16 := (r105_round_16 _ (mem_binaryLifts (by decide) s15)).resolve_left
    (fun h => no (mixedCheck_sound 105 (by decide) large h125 (by decide +kernel) h))
  have s17 := (r105_round_17 _ (mem_binaryLifts (by decide) s16)).resolve_left
    (fun h => no (mixedCheck_sound 105 (by decide) large h125 (by decide +kernel) h))
  exact s17

private theorem mod145_chain {n : ℕ} (hn1000 : n % 1000 = 145)
    (no : ¬ (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k))) :
    n % 131072 ∈ ([14337, 79873, 47105, 112641, 3585, 69121, 36353, 101889, 19969, 11777, 77313, 44545, 110081, 28161, 93697, 126465] : List ℕ) := by
  have large : 100 ≤ n := by omega
  have h125 : n ≡ 145 [MOD 125] := by
    have e := Nat.mod_mod_of_dvd n (by decide : 125 ∣ 1000)
    rw [hn1000] at e
    exact e.symm
  have s3 : n % 8 ∈ [1] := by
    have e := Nat.mod_mod_of_dvd n (by decide : 8 ∣ 1000)
    rw [hn1000] at e
    simp [← e]
  have s4 := (r145_round_4 _ (mem_binaryLifts (by decide) s3)).resolve_left
    (fun h => no (mixedCheck_sound 145 (by decide) large h125 (by decide +kernel) h))
  have s5 := (r145_round_5 _ (mem_binaryLifts (by decide) s4)).resolve_left
    (fun h => no (mixedCheck_sound 145 (by decide) large h125 (by decide +kernel) h))
  have s6 := (r145_round_6 _ (mem_binaryLifts (by decide) s5)).resolve_left
    (fun h => no (mixedCheck_sound 145 (by decide) large h125 (by decide +kernel) h))
  have s7 := (r145_round_7 _ (mem_binaryLifts (by decide) s6)).resolve_left
    (fun h => no (mixedCheck_sound 145 (by decide) large h125 (by decide +kernel) h))
  have s8 := (r145_round_8 _ (mem_binaryLifts (by decide) s7)).resolve_left
    (fun h => no (mixedCheck_sound 145 (by decide) large h125 (by decide +kernel) h))
  have s9 := (r145_round_9 _ (mem_binaryLifts (by decide) s8)).resolve_left
    (fun h => no (mixedCheck_sound 145 (by decide) large h125 (by decide +kernel) h))
  have s10 := (r145_round_10 _ (mem_binaryLifts (by decide) s9)).resolve_left
    (fun h => no (mixedCheck_sound 145 (by decide) large h125 (by decide +kernel) h))
  have s11 := (r145_round_11 _ (mem_binaryLifts (by decide) s10)).resolve_left
    (fun h => no (mixedCheck_sound 145 (by decide) large h125 (by decide +kernel) h))
  have s12 := (r145_round_12 _ (mem_binaryLifts (by decide) s11)).resolve_left
    (fun h => no (mixedCheck_sound 145 (by decide) large h125 (by decide +kernel) h))
  have s13 := (r145_round_13 _ (mem_binaryLifts (by decide) s12)).resolve_left
    (fun h => no (mixedCheck_sound 145 (by decide) large h125 (by decide +kernel) h))
  have s14 := (r145_round_14 _ (mem_binaryLifts (by decide) s13)).resolve_left
    (fun h => no (mixedCheck_sound 145 (by decide) large h125 (by decide +kernel) h))
  have s15 := (r145_round_15 _ (mem_binaryLifts (by decide) s14)).resolve_left
    (fun h => no (mixedCheck_sound 145 (by decide) large h125 (by decide +kernel) h))
  have s16 := (r145_round_16 _ (mem_binaryLifts (by decide) s15)).resolve_left
    (fun h => no (mixedCheck_sound 145 (by decide) large h125 (by decide +kernel) h))
  have s17 := (r145_round_17 _ (mem_binaryLifts (by decide) s16)).resolve_left
    (fun h => no (mixedCheck_sound 145 (by decide) large h125 (by decide +kernel) h))
  exact s17

def H1 : Prop := ∀ n : ℕ, 2 < n → n % 1000 = 105 → n % 131072 ∈ ([2049,67585,34817,100353,75777,26625] : List ℕ) → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ OMA.S_oeis_a217157.HasRepeatedDigit (n ^ k)

def H2 : Prop := ∀ n : ℕ, 2 < n → n % 1000 = 105 → n % 131072 ∈ ([59393,124929,19969,85505,118273] : List ℕ) → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ OMA.S_oeis_a217157.HasRepeatedDigit (n ^ k)

def H3 : Prop := ∀ n : ℕ, 2 < n → n % 1000 = 145 → n % 131072 ∈ ([14337,79873,47105,112641,3585,69121,36353,101889] : List ℕ) → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ OMA.S_oeis_a217157.HasRepeatedDigit (n ^ k)

def H4 : Prop := ∀ n : ℕ, 2 < n → n % 1000 = 145 → n % 131072 ∈ ([19969,11777,77313,44545,110081,28161,93697,126465] : List ℕ) → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ OMA.S_oeis_a217157.HasRepeatedDigit (n ^ k)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a217157_R1_H1_R2.H2 := by
  intro h1 h2 h3 h4 n hn hm _
  change ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hn105 | hn145
  · by_cases hsol : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k)
    · exact hsol
    · rcases split105_surv _ (mod105_chain hn105 hsol) with ha | hb
      · exact h1 n hn hn105 ha
      · exact h2 n hn hn105 hb
  · by_cases hsol : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k)
    · exact hsol
    · rcases split145_surv _ (mod145_chain hn145 hsol) with ha | hb
      · exact h3 n hn hn145 ha
      · exact h4 n hn hn145 hb

end OMA.R_oeis_a217157_R1_H1_R2_H2_R1
