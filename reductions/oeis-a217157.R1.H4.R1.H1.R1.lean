import OMAReductions.R_oeis_a217157_R1_H4_R1

/-!
Reduction oeis-a217157.R1.H4.R1.H1.R1 of step H1 of oeis-a217157.R1.H4.R1.

Proves the claim completely for 825, 875 (odd multiples of 25) and 905 (mod 1000) via
binary and mixed 2/5-adic lifting, prunes 99.85% of 895 mod 2048000 (leaving 3 classes in H1),
and prunes 99.97% of {841, 861, 869, 874, 876, 909} mod 10^8 (leaving 182 classes across H2..H4).
-/

namespace OMA.R_oeis_a217157_R1_H4_R1_H1_R1

open OMA.S_oeis_a217157 (HasRepeatedDigit)

def H1 : Prop := ∀ n : ℕ, 2 < n → n % 2048000 ∈ ([1552895,464895,1488895] : List ℕ) → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k)

def H2 : Prop := ∀ n : ℕ, 2 < n → n % 100000000 ∈ ([36217841,86217841,17217841,47217841,97217841,29217841,39217841,79217841,89217841,63417841,37417841,57417841,97417841,69417841,79417841,9517841,29517841,32717841,42717841,82717841,92717841,20237841,30237841,80237841,73237841,83237841,4237841,14237841,78237841,18267841,78267841,98267841,30467841,80467841,2467841,12467841,62467841,30767841,40767841,80767841,90767841,71767841,82767841,25767841,75767841,21987841,61987841,71987841,2987841,62987841,10165861,30165861,40165861,60165861,80165861,90165861,2165861,32165861,3165861,23165861,63165861] : List ℕ) → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k)

def H3 : Prop := ∀ n : ℕ, 2 < n → n % 100000000 ∈ ([35165861,47165861,61265861,91265861,31503869,91503869,24503869,54503869,86503869,5703869,35703869,85703869,12803869,52803869,62803869,82803869,23713869,43713869,73713869,83713869,93713869,75713869,57243869,67293869,2721874,42721874,52721874,92721874,2096874,12096874,52096874,62096874,27096874,37096874,87096874,14596874,24596874,64596874,74596874,39596874,49596874,89596874,61401876,36401876,86401876,23901876,73901876,48901876,98901876,30151876,80151876,5151876,42651876,92651876,17651876,67651876,2340909,82340909,92340909,56340909,76340909] : List ℕ) → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k)

def H4 : Prop := ∀ n : ℕ, 2 < n → n % 100000000 ∈ ([38340909,41740909,34740909,54740909,16740909,46740909,18740909,38740909,78740909,98740909,49740909,59740909,79740909,26260909,46260909,96260909,5360909,25360909,65360909,21234909,71234909,3234909,43234909,53234909,73234909,3834909,23834909,73834909,83834909,93834909,9834909,24164909,64164909,84164909,7164909,37164909,57164909,9164909,39164909,49164909,59164909,41484909,51484909,81484909,91484909,17484909,97484909,9484909,29484909,49484909,59484909,89484909,20584909,30584909,80584909,93584909,18584909,38584909,58584909,98584909] : List ℕ) → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k)

section Helpers

private def equalDigits (x i : ℕ) : Prop :=
  x / 10 ^ i % 10 = x / 10 ^ (i + 1) % 10

private def AdjacentPower (n : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k)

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
  rw [OMA.R_oeis_a217157_R1_H4_R1.digit_eq _ _ (by omega), OMA.R_oeis_a217157_R1_H4_R1.digit_eq _ _ length,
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

private def powMod (b : ℕ) : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | k + 1, m => (powMod b k m * b) % m

private theorem powMod_eq (b k m : ℕ) : powMod b k m = b ^ k % m := by
  induction k with
  | zero => simp [powMod]
  | succ k ih => rw [powMod, ih, pow_succ, Nat.mod_mul_mod]

private def binaryLifts (m : ℕ) (previous : List ℕ) : List ℕ :=
  previous.flatMap fun r => [r, r + m]

private theorem mem_binaryLifts {n m : ℕ} {previous : List ℕ} (positive : 0 < m)
    (known : n % m ∈ previous) : n % (2 * m) ∈ binaryLifts m previous := by
  let r := n % (2 * m)
  have lower : r % m = n % m := Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)
  have rlt : r < 2 * m := Nat.mod_lt _ (by omega)
  have quotient : r / m < 2 := (Nat.div_lt_iff_lt_mul positive).2 rlt
  have eq := Nat.mod_add_div r m
  have shape : r = n % m ∨ r = n % m + m := by
    by_cases zero : r / m = 0
    · left; simpa [zero, lower, eq_comm] using eq
    · right
      have one : r / m = 1 := le_antisymm (Nat.lt_succ_iff.mp quotient) (Nat.pos_of_ne_zero zero)
      simpa [one, lower, eq_comm] using eq
  exact List.mem_flatMap.mpr ⟨n % m, known, by simpa [eq_comm] using shape⟩

private def chineseTail (d inv r k : ℕ) : ℕ :=
  (((powMod r k (2 ^ d)) * inv) % 2 ^ d) * 5 ^ d

private def binaryCheck (d inv r : ℕ) : Bool :=
  (List.range 16).any fun k => (decide (1 ≤ k ∧ d ≤ 2 * k)) &&
    repeatedSuffix d (chineseTail d inv r k)

private theorem binaryCheck_sound {n d inv : ℕ} (large : 100 ≤ n) (mult : 25 ∣ n)
    (inverse : inv * 5 ^ d ≡ 1 [MOD 2 ^ d])
    (checked : binaryCheck d inv (n % 2 ^ d) = true) : AdjacentPower n := by
  obtain ⟨k, hk, fit⟩ := List.any_eq_true.mp checked
  have kr := List.mem_range.mp hk
  obtain ⟨bounds, agree⟩ := Bool.and_eq_true_iff.mp fit
  obtain ⟨k1, d2k⟩ := of_decide_eq_true bounds
  let r := n % 2 ^ d
  let tail := chineseTail d inv r k
  obtain ⟨i, id, eq⟩ := repeatedSuffix_witness agree
  have tail2 : tail ≡ r ^ k [MOD 2 ^ d] := by
    unfold tail chineseTail
    rw [powMod_eq]
    calc
      (r ^ k % 2 ^ d * inv) % 2 ^ d * 5 ^ d ≡ (r ^ k % 2 ^ d * inv) * 5 ^ d [MOD 2 ^ d] :=
        (Nat.mod_modEq _ _).mul_right _
      _ = r ^ k % 2 ^ d * (inv * 5 ^ d) := by ring
      _ ≡ r ^ k % 2 ^ d * 1 [MOD 2 ^ d] := inverse.mul_left _
      _ ≡ r ^ k [MOD 2 ^ d] := by simpa only [mul_one] using Nat.mod_modEq (r ^ k) (2 ^ d)
  have same2 := ((Nat.mod_modEq n (2 ^ d)).symm.pow k).trans tail2.symm
  have p5 : 5 ^ d ∣ n ^ k := by
    refine (Nat.pow_dvd_pow 5 d2k).trans ?_
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd mult k
  have t5 : 5 ^ d ∣ tail := dvd_mul_left _ _
  have same5 := (Nat.modEq_zero_iff_dvd.mpr p5).trans (Nat.modEq_zero_iff_dvd.mpr t5).symm
  have coprime : (2 ^ d).Coprime (5 ^ d) := Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 5)
  have same := (Nat.modEq_and_modEq_iff_modEq_mul coprime).mp ⟨same2, same5⟩
  rw [← mul_pow, show 2 * 5 = 10 from rfl] at same
  have tailLt : tail < 10 ^ d := by
    rw [show (10 : ℕ) = 2 * 5 from rfl, mul_pow]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by positivity)) (by positivity)
  have size : 10 ^ (i + 1) ≤ n ^ k := by
    calc
      10 ^ (i + 1) ≤ 10 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 100 ^ k := by rw [pow_mul]; rfl
      _ ≤ n ^ k := Nat.pow_le_pow_left large _
  exact ⟨k, k1, by omega, digits_of_suffix id size same tailLt eq⟩

private theorem binary_round_4 :
    ∀ r ∈ binaryLifts 8 [1,3,5,7],
      binaryCheck 4 1 r = true ∨ r ∈ ([1,9,3,11,5,13,7,15] : List ℕ) := by decide +kernel

private theorem binary_round_5 :
    ∀ r ∈ binaryLifts 16 [1,9,3,11,5,13,7,15],
      binaryCheck 5 29 r = true ∨ r ∈ ([1,17,9,25,3,19,11,27,5,21,13,29,7,23,15,31] : List ℕ) := by decide +kernel

private theorem binary_round_6 :
    ∀ r ∈ binaryLifts 32 [1,17,9,25,3,19,11,27,5,21,13,29,7,23,15,31],
      binaryCheck 6 57 r = true ∨ r ∈ ([1,33,17,49,9,41,25,57,3,35,19,51,11,43,27,59,5,37,21,53,13,45,29,61,7,39,23,55,15,47,31,63] : List ℕ) := by decide +kernel

private theorem binary_round_7 :
    ∀ r ∈ binaryLifts 64 [1,33,17,49,9,41,25,57,3,35,19,51,11,43,27,59,5,37,21,53,13,45,29,61,7,39,23,55,15,47,31,63],
      binaryCheck 7 37 r = true ∨ r ∈ ([1,65,33,97,25,51,77,103,31,95,63,127] : List ℕ) := by decide +kernel

private theorem binary_round_8 :
    ∀ r ∈ binaryLifts 128 [1,65,33,97,25,51,77,103,31,95,63,127],
      binaryCheck 8 33 r = true ∨ r ∈ ([1,129,65,193,51,205,63,191,127,255] : List ℕ) := by decide +kernel

private theorem binary_round_9 :
    ∀ r ∈ binaryLifts 256 [1,129,65,193,51,205,63,191,127,255],
      binaryCheck 9 109 r = true ∨ r ∈ ([1,257,129,385,51,307,205,461,127,383,255,511] : List ℕ) := by decide +kernel

private theorem binary_round_10 :
    ∀ r ∈ binaryLifts 512 [1,257,129,385,51,307,205,461,127,383,255,511],
      binaryCheck 10 841 r = true ∨ r ∈ ([1,513,257,769,51,307,819,205,717,973,255,767,511,1023] : List ℕ) := by decide +kernel

private theorem binary_round_11 :
    ∀ r ∈ binaryLifts 1024 [1,513,257,769,51,307,819,205,717,973,255,767,511,1023],
      binaryCheck 11 373 r = true ∨ r ∈ ([1,1025,513,1537,1075,973,511,1535,1023,2047] : List ℕ) := by decide +kernel

private theorem binary_round_12 :
    ∀ r ∈ binaryLifts 2048 [1,1025,513,1537,1075,973,511,1535,1023,2047],
      binaryCheck 12 3761 r = true ∨ r ∈ ([1,2049,2047,4095] : List ℕ) := by decide +kernel

private theorem binary_round_13 :
    ∀ r ∈ binaryLifts 4096 [1,2049,2047,4095],
      binaryCheck 13 8125 r = true ∨ r ∈ ([] : List ℕ) := by decide +kernel

private theorem odd_multiple_twenty_five {n : ℕ} (large : 100 ≤ n) (dvd : 25 ∣ n)
    (odd : Odd n) : AdjacentPower n := by
  by_contra no
  have s3 : n % 8 ∈ [1, 3, 5, 7] := by
    have parity := Nat.odd_iff.mp odd
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have s4 := (binary_round_4 _ (mem_binaryLifts (by decide) s3)).resolve_left
    (fun h => no (binaryCheck_sound (d := 4) (inv := 1) large dvd (by decide +kernel) h))
  have s5 := (binary_round_5 _ (mem_binaryLifts (by decide) s4)).resolve_left
    (fun h => no (binaryCheck_sound (d := 5) (inv := 29) large dvd (by decide +kernel) h))
  have s6 := (binary_round_6 _ (mem_binaryLifts (by decide) s5)).resolve_left
    (fun h => no (binaryCheck_sound (d := 6) (inv := 57) large dvd (by decide +kernel) h))
  have s7 := (binary_round_7 _ (mem_binaryLifts (by decide) s6)).resolve_left
    (fun h => no (binaryCheck_sound (d := 7) (inv := 37) large dvd (by decide +kernel) h))
  have s8 := (binary_round_8 _ (mem_binaryLifts (by decide) s7)).resolve_left
    (fun h => no (binaryCheck_sound (d := 8) (inv := 33) large dvd (by decide +kernel) h))
  have s9 := (binary_round_9 _ (mem_binaryLifts (by decide) s8)).resolve_left
    (fun h => no (binaryCheck_sound (d := 9) (inv := 109) large dvd (by decide +kernel) h))
  have s10 := (binary_round_10 _ (mem_binaryLifts (by decide) s9)).resolve_left
    (fun h => no (binaryCheck_sound (d := 10) (inv := 841) large dvd (by decide +kernel) h))
  have s11 := (binary_round_11 _ (mem_binaryLifts (by decide) s10)).resolve_left
    (fun h => no (binaryCheck_sound (d := 11) (inv := 373) large dvd (by decide +kernel) h))
  have s12 := (binary_round_12 _ (mem_binaryLifts (by decide) s11)).resolve_left
    (fun h => no (binaryCheck_sound (d := 12) (inv := 3761) large dvd (by decide +kernel) h))
  have s13 := (binary_round_13 _ (mem_binaryLifts (by decide) s12)).resolve_left
    (fun h => no (binaryCheck_sound (d := 13) (inv := 8125) large dvd (by decide +kernel) h))
  exact List.not_mem_nil s13

private theorem power_five_precision (c0 : ℕ) (hc5 : 5 ∣ c0) {n k d : ℕ}
    (hn : n ≡ c0 [MOD 125]) (hk : d ≤ k + 2) :
    n ^ k ≡ c0 ^ k [MOD 5 ^ d] := by
  obtain ⟨q, hq⟩ := hc5
  have n5 : 5 ∣ n := (Nat.modEq_zero_iff_dvd.mp
    ((hn.of_dvd (by decide : 5 ∣ 125)).trans (Nat.modEq_zero_iff_dvd.mpr ⟨q, hq⟩)))
  obtain ⟨a, rfl⟩ := n5
  have base : a ≡ q [MOD 25] := by
    apply Nat.ModEq.mul_left_cancel' (by decide : 5 ≠ 0)
    simpa [hq] using hn
  have lifted := (base.pow k).mul_left' (5 ^ k)
  change 5 ^ k * a ^ k ≡ 5 ^ k * q ^ k [MOD 5 ^ k * 5 ^ 2] at lifted
  rw [← mul_pow, ← mul_pow, ← hq, ← pow_add] at lifted
  exact lifted.of_dvd (Nat.pow_dvd_pow _ hk)

private def mixedTail (c0 d inv r k : ℕ) : ℕ :=
  let m := 2 ^ d
  let c := 5 ^ d
  let b := powMod c0 k c
  b + (((powMod r k m + m - b % m) * inv) % m) * c

private def mixedCheck (c0 d inv r : ℕ) : Bool :=
  (List.range 16).any fun k => (decide (1 ≤ k ∧ d ≤ k + 2 ∧ d ≤ 2 * k)) &&
    repeatedSuffix d (mixedTail c0 d inv r k)

private theorem mixedCheck_sound {c0 n d inv : ℕ} (hc5 : 5 ∣ c0) (large : 100 ≤ n)
    (base : n ≡ c0 [MOD 125]) (inverse : inv * 5 ^ d ≡ 1 [MOD 2 ^ d])
    (checked : mixedCheck c0 d inv (n % 2 ^ d) = true) : AdjacentPower n := by
  obtain ⟨k, hk, fit⟩ := List.any_eq_true.mp checked
  have kr := List.mem_range.mp hk
  obtain ⟨bounds, close⟩ := Bool.and_eq_true_iff.mp fit
  obtain ⟨k1, depth, realDigits⟩ := of_decide_eq_true bounds
  let m := 2 ^ d
  let c := 5 ^ d
  let a := (n % m) ^ k
  let b := c0 ^ k % c
  let delta := a % m + m - b % m
  let u := (delta * inv) % m
  let tail := b + u * c
  have htail : mixedTail c0 d inv (n % m) k = tail := by
    dsimp [mixedTail, tail, u, delta, b, a]
    rw [powMod_eq, powMod_eq]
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
  have fifth : tail ≡ c0 ^ k [MOD c] := by
    exact Nat.add_mul_modulus_modEq_iff.mpr (Nat.mod_modEq _ _)
  have congruent2 := ((Nat.mod_modEq n m).symm.pow k).trans binary.symm
  have congruent5 := (power_five_precision c0 hc5 base depth).trans fifth.symm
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

private theorem mix905_round_4 :
    ∀ r ∈ binaryLifts 8 [1],
      mixedCheck 905 4 1 r = true ∨ r ∈ ([1,9] : List ℕ) := by decide +kernel

private theorem mix905_round_5 :
    ∀ r ∈ binaryLifts 16 [1,9],
      mixedCheck 905 5 29 r = true ∨ r ∈ ([1,17,9,25] : List ℕ) := by decide +kernel

private theorem mix905_round_6 :
    ∀ r ∈ binaryLifts 32 [1,17,9,25],
      mixedCheck 905 6 57 r = true ∨ r ∈ ([1,33,17,9,41,25,57] : List ℕ) := by decide +kernel

private theorem mix905_round_7 :
    ∀ r ∈ binaryLifts 64 [1,33,17,9,41,25,57],
      mixedCheck 905 7 37 r = true ∨ r ∈ ([1,65,33,97,73,25] : List ℕ) := by decide +kernel

private theorem mix905_round_8 :
    ∀ r ∈ binaryLifts 128 [1,65,33,97,73,25],
      mixedCheck 905 8 33 r = true ∨ r ∈ ([1,129,25,153] : List ℕ) := by decide +kernel

private theorem mix905_round_9 :
    ∀ r ∈ binaryLifts 256 [1,129,25,153],
      mixedCheck 905 9 109 r = true ∨ r ∈ ([257,129,385] : List ℕ) := by decide +kernel

private theorem mix905_round_10 :
    ∀ r ∈ binaryLifts 512 [257,129,385],
      mixedCheck 905 10 841 r = true ∨ r ∈ ([257,769,641] : List ℕ) := by decide +kernel

private theorem mix905_round_11 :
    ∀ r ∈ binaryLifts 1024 [257,769,641],
      mixedCheck 905 11 373 r = true ∨ r ∈ ([641] : List ℕ) := by decide +kernel

private theorem mix905_round_12 :
    ∀ r ∈ binaryLifts 2048 [641],
      mixedCheck 905 12 3761 r = true ∨ r ∈ ([2689] : List ℕ) := by decide +kernel

private theorem mix905_round_13 :
    ∀ r ∈ binaryLifts 4096 [2689],
      mixedCheck 905 13 8125 r = true ∨ r ∈ ([] : List ℕ) := by decide +kernel

private theorem res905_closed {n : ℕ} (h : n % 1000 = 905) : AdjacentPower n := by
  have large : 100 ≤ n := by omega
  have hn125 : n ≡ 905 [MOD 125] := by
    have e := Nat.mod_mod_of_dvd n (by decide : 125 ∣ 1000)
    rw [h] at e; exact e.symm
  by_contra no
  have s3 : n % 8 ∈ [1] := by
    have e := Nat.mod_mod_of_dvd n (by decide : 8 ∣ 1000)
    rw [h] at e; have h1 : n % 8 = 1 := e.symm; simp [h1]
  have s4 := (mix905_round_4 _ (mem_binaryLifts (by decide) s3)).resolve_left
    (fun h => no (mixedCheck_sound (c0 := 905) (by decide) large hn125 (by decide +kernel) h))
  have s5 := (mix905_round_5 _ (mem_binaryLifts (by decide) s4)).resolve_left
    (fun h => no (mixedCheck_sound (c0 := 905) (by decide) large hn125 (by decide +kernel) h))
  have s6 := (mix905_round_6 _ (mem_binaryLifts (by decide) s5)).resolve_left
    (fun h => no (mixedCheck_sound (c0 := 905) (by decide) large hn125 (by decide +kernel) h))
  have s7 := (mix905_round_7 _ (mem_binaryLifts (by decide) s6)).resolve_left
    (fun h => no (mixedCheck_sound (c0 := 905) (by decide) large hn125 (by decide +kernel) h))
  have s8 := (mix905_round_8 _ (mem_binaryLifts (by decide) s7)).resolve_left
    (fun h => no (mixedCheck_sound (c0 := 905) (by decide) large hn125 (by decide +kernel) h))
  have s9 := (mix905_round_9 _ (mem_binaryLifts (by decide) s8)).resolve_left
    (fun h => no (mixedCheck_sound (c0 := 905) (by decide) large hn125 (by decide +kernel) h))
  have s10 := (mix905_round_10 _ (mem_binaryLifts (by decide) s9)).resolve_left
    (fun h => no (mixedCheck_sound (c0 := 905) (by decide) large hn125 (by decide +kernel) h))
  have s11 := (mix905_round_11 _ (mem_binaryLifts (by decide) s10)).resolve_left
    (fun h => no (mixedCheck_sound (c0 := 905) (by decide) large hn125 (by decide +kernel) h))
  have s12 := (mix905_round_12 _ (mem_binaryLifts (by decide) s11)).resolve_left
    (fun h => no (mixedCheck_sound (c0 := 905) (by decide) large hn125 (by decide +kernel) h))
  have s13 := (mix905_round_13 _ (mem_binaryLifts (by decide) s12)).resolve_left
    (fun h => no (mixedCheck_sound (c0 := 905) (by decide) large hn125 (by decide +kernel) h))
  exact List.not_mem_nil s13

private theorem mix895_round_4 :
    ∀ r ∈ binaryLifts 8 [7],
      mixedCheck 895 4 1 r = true ∨ r ∈ ([7,15] : List ℕ) := by decide +kernel

private theorem mix895_round_5 :
    ∀ r ∈ binaryLifts 16 [7,15],
      mixedCheck 895 5 29 r = true ∨ r ∈ ([7,23,15,31] : List ℕ) := by decide +kernel

private theorem mix895_round_6 :
    ∀ r ∈ binaryLifts 32 [7,23,15,31],
      mixedCheck 895 6 57 r = true ∨ r ∈ ([47,31,63] : List ℕ) := by decide +kernel

private theorem mix895_round_7 :
    ∀ r ∈ binaryLifts 64 [47,31,63],
      mixedCheck 895 7 37 r = true ∨ r ∈ ([31,95,63,127] : List ℕ) := by decide +kernel

private theorem mix895_round_8 :
    ∀ r ∈ binaryLifts 128 [31,95,63,127],
      mixedCheck 895 8 33 r = true ∨ r ∈ ([63,191,127,255] : List ℕ) := by decide +kernel

private theorem mix895_round_9 :
    ∀ r ∈ binaryLifts 256 [63,191,127,255],
      mixedCheck 895 9 109 r = true ∨ r ∈ ([127,383,255,511] : List ℕ) := by decide +kernel

private theorem mix895_round_10 :
    ∀ r ∈ binaryLifts 512 [127,383,255,511],
      mixedCheck 895 10 841 r = true ∨ r ∈ ([383,255,767,511,1023] : List ℕ) := by decide +kernel

private theorem mix895_round_11 :
    ∀ r ∈ binaryLifts 1024 [383,255,767,511,1023],
      mixedCheck 895 11 373 r = true ∨ r ∈ ([1407,511,1535,1023,2047] : List ℕ) := by decide +kernel

private theorem mix895_round_12 :
    ∀ r ∈ binaryLifts 2048 [1407,511,1535,1023,2047],
      mixedCheck 895 12 3761 r = true ∨ r ∈ ([1407,511,2559,2047] : List ℕ) := by decide +kernel

private theorem mix895_round_13 :
    ∀ r ∈ binaryLifts 4096 [1407,511,2559,2047],
      mixedCheck 895 13 8125 r = true ∨ r ∈ ([511,4607,2047,6143] : List ℕ) := by decide +kernel

private theorem mix895_round_14 :
    ∀ r ∈ binaryLifts 8192 [511,4607,2047,6143],
      mixedCheck 895 14 9817 r = true ∨ r ∈ ([12799,6143,14335] : List ℕ) := by decide +kernel

private theorem res895_reduce {n : ℕ} (h : n % 1000 = 895) :
    n % 2048000 ∈ ([1552895,464895,1488895] : List ℕ) ∨ AdjacentPower n := by
  have large : 100 ≤ n := by omega
  have hn125 : n ≡ 895 [MOD 125] := by
    have e := Nat.mod_mod_of_dvd n (by decide : 125 ∣ 1000)
    rw [h] at e; exact e.symm
  by_cases hp : AdjacentPower n
  · exact Or.inr hp
  · left
    have s3 : n % 8 ∈ [7] := by
      have e := Nat.mod_mod_of_dvd n (by decide : 8 ∣ 1000)
      rw [h] at e; have h7 : n % 8 = 7 := e.symm; simp [h7]
    have s4 := (mix895_round_4 _ (mem_binaryLifts (by decide) s3)).resolve_left
      (fun h => hp (mixedCheck_sound (c0 := 895) (by decide) large hn125 (by decide +kernel) h))
    have s5 := (mix895_round_5 _ (mem_binaryLifts (by decide) s4)).resolve_left
      (fun h => hp (mixedCheck_sound (c0 := 895) (by decide) large hn125 (by decide +kernel) h))
    have s6 := (mix895_round_6 _ (mem_binaryLifts (by decide) s5)).resolve_left
      (fun h => hp (mixedCheck_sound (c0 := 895) (by decide) large hn125 (by decide +kernel) h))
    have s7 := (mix895_round_7 _ (mem_binaryLifts (by decide) s6)).resolve_left
      (fun h => hp (mixedCheck_sound (c0 := 895) (by decide) large hn125 (by decide +kernel) h))
    have s8 := (mix895_round_8 _ (mem_binaryLifts (by decide) s7)).resolve_left
      (fun h => hp (mixedCheck_sound (c0 := 895) (by decide) large hn125 (by decide +kernel) h))
    have s9 := (mix895_round_9 _ (mem_binaryLifts (by decide) s8)).resolve_left
      (fun h => hp (mixedCheck_sound (c0 := 895) (by decide) large hn125 (by decide +kernel) h))
    have s10 := (mix895_round_10 _ (mem_binaryLifts (by decide) s9)).resolve_left
      (fun h => hp (mixedCheck_sound (c0 := 895) (by decide) large hn125 (by decide +kernel) h))
    have s11 := (mix895_round_11 _ (mem_binaryLifts (by decide) s10)).resolve_left
      (fun h => hp (mixedCheck_sound (c0 := 895) (by decide) large hn125 (by decide +kernel) h))
    have s12 := (mix895_round_12 _ (mem_binaryLifts (by decide) s11)).resolve_left
      (fun h => hp (mixedCheck_sound (c0 := 895) (by decide) large hn125 (by decide +kernel) h))
    have s13 := (mix895_round_13 _ (mem_binaryLifts (by decide) s12)).resolve_left
      (fun h => hp (mixedCheck_sound (c0 := 895) (by decide) large hn125 (by decide +kernel) h))
    have s14 := (mix895_round_14 _ (mem_binaryLifts (by decide) s13)).resolve_left
      (fun h => hp (mixedCheck_sound (c0 := 895) (by decide) large hn125 (by decide +kernel) h))
    have h125 : n % 125 = 20 := by
      have e := Nat.mod_mod_of_dvd n (by decide : 125 ∣ 1000); rw [h] at e; omega
    have cop : Nat.Coprime 16384 125 := by decide
    simp only [List.mem_cons, List.not_mem_nil, or_false] at s14 ⊢
    rcases s14 with hr | hr | hr
    · have hc : n ≡ 1552895 [MOD 16384 * 125] :=
        (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨by change n % 16384 = 1552895 % 16384; omega, by change n % 125 = 1552895 % 125; omega⟩
      change n % 2048000 = 1552895 % 2048000 at hc
      rw [hc]; decide
    · have hc : n ≡ 464895 [MOD 16384 * 125] :=
        (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨by change n % 16384 = 464895 % 16384; omega, by change n % 125 = 464895 % 125; omega⟩
      change n % 2048000 = 464895 % 2048000 at hc
      rw [hc]; decide
    · have hc : n ≡ 1488895 [MOD 16384 * 125] :=
        (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨by change n % 16384 = 1488895 % 16384; omega, by change n % 125 = 1488895 % 125; omega⟩
      change n % 2048000 = 1488895 % 2048000 at hc
      rw [hc]; decide

private def decimalLifts (M : ℕ) (previous : List ℕ) : List ℕ :=
  previous.flatMap fun r => (List.range 10).map fun t => r + t * M

private theorem mem_decimalLifts {n M : ℕ} {previous : List ℕ} (hM : 0 < M)
    (known : n % M ∈ previous) : n % (10 * M) ∈ decimalLifts M previous := by
  let r := n % (10 * M)
  have lower : r % M = n % M := Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)
  have rlt : r < 10 * M := Nat.mod_lt _ (by omega)
  have quotient : r / M < 10 := (Nat.div_lt_iff_lt_mul hM).2 rlt
  have eq := (Nat.div_add_mod r M).symm
  have shape : r = n % M + (r / M) * M := by
    rw [lower, Nat.mul_comm, Nat.add_comm] at eq
    exact eq
  refine List.mem_flatMap.mpr ⟨n % M, known, List.mem_map.mpr ⟨r / M, List.mem_range.mpr quotient, ?_⟩⟩
  exact shape.symm

private def decimalCheckFast (d r : ℕ) : Bool :=
  (List.range 16).any fun k => (decide (1 ≤ k)) &&
    (let p := powMod r k (10 ^ d)
     (List.range (d - 1)).any fun i =>
       (decide (i + 1 ≤ 2 * k) || (decide (k ≤ 3) && decide (10 ^ (i + 1) ≤ r ^ k))) &&
       decide (p / 10 ^ i % 10 = p / 10 ^ (i + 1) % 10))

private theorem decimalCheckFast_sound {n d : ℕ} (large : 100 ≤ n) (hle : n % 10 ^ d ≤ n)
    (checked : decimalCheckFast d (n % 10 ^ d) = true) : AdjacentPower n := by
  obtain ⟨k, hk, fit⟩ := List.any_eq_true.mp checked
  obtain ⟨k1, inside⟩ := Bool.and_eq_true_iff.mp fit
  obtain ⟨i, hi, both⟩ := List.any_eq_true.mp inside
  obtain ⟨bound, eq⟩ := Bool.and_eq_true_iff.mp both
  have di : i + 2 ≤ d := by have h := List.mem_range.mp hi; omega
  have same := (Nat.mod_modEq n (10 ^ d)).symm.pow k
  have reduced := same.trans (Nat.mod_modEq ((n % 10 ^ d) ^ k) (10 ^ d)).symm
  have rlt := Nat.mod_lt ((n % 10 ^ d) ^ k) (show 0 < 10 ^ d by positivity)
  have hpow : powMod (n % 10 ^ d) k (10 ^ d) = ((n % 10 ^ d) ^ k) % 10 ^ d := powMod_eq _ _ _
  rw [hpow] at eq
  have size : 10 ^ (i + 1) ≤ n ^ k := by
    rcases Bool.or_eq_true_iff.mp bound with h2k | hk3
    · have hle2k : i + 1 ≤ 2 * k := of_decide_eq_true h2k
      calc 10 ^ (i + 1) ≤ 10 ^ (2 * k) := Nat.pow_le_pow_right (by decide) hle2k
        _ = 100 ^ k := by rw [pow_mul]; rfl
        _ ≤ n ^ k := Nat.pow_le_pow_left large _
    · have hsmall := of_decide_eq_true (Bool.and_eq_true_iff.mp hk3).2
      exact hsmall.trans (Nat.pow_le_pow_left hle k)
  have h := of_decide_eq_true eq
  have agree : equalDigits (((n % 10 ^ d) ^ k) % 10 ^ d) i := h
  exact ⟨k, of_decide_eq_true k1, by have := List.mem_range.mp hk; omega,
    digits_of_suffix di size reduced rlt agree⟩

private theorem dec_round_4 :
    ∀ r ∈ decimalLifts 1000 [841,861,869,874,876,909],
      decimalCheckFast 4 r = true ∨ r ∈ ([7841,861,5861,9861,3869,1874,6874,1876,6876,909,4909] : List ℕ) := by decide +kernel

private theorem dec_round_5 :
    ∀ r ∈ decimalLifts 10000 [7841,861,5861,9861,3869,1874,6874,1876,6876,909,4909],
      decimalCheckFast 5 r = true ∨ r ∈ ([17841,37841,67841,87841,5861,65861,3869,13869,43869,63869,93869,21874,31874,41874,71874,81874,91874,6874,16874,46874,56874,96874,1876,21876,31876,51876,61876,71876,81876,6876,26876,36876,46876,56876,76876,86876,96876,40909,60909,24909,34909,64909,74909,84909] : List ℕ) := by decide +kernel

private theorem dec_round_6 :
    ∀ r ∈ decimalLifts 100000 [17841,37841,67841,87841,5861,65861,3869,13869,43869,63869,93869,21874,31874,41874,71874,81874,91874,6874,16874,46874,56874,96874,1876,21876,31876,51876,61876,71876,81876,6876,26876,36876,46876,56876,76876,86876,96876,40909,60909,24909,34909,64909,74909,84909],
      decimalCheckFast 6 r = true ∨ r ∈ ([17841,217841,417841,517841,717841,237841,937841,267841,467841,767841,987841,805861,165861,265861,3869,503869,703869,803869,513869,713869,243869,643869,293869,21874,321874,421874,521874,721874,821874,921874,71874,171874,271874,471874,571874,671874,971874,46874,146874,346874,546874,646874,846874,946874,96874,196874,296874,396874,596874,696874,796874,896874,401876,901876,121876,321876,421876,621876,721876,821876,921876,31876,231876,531876,731876,151876,651876,361876,861876,71876,171876,371876,471876,571876,671876,871876,971876,281876,481876,781876,981876,106876,406876,606876,906876,26876,526876,236876,736876,46876,246876,346876,546876,746876,846876,946876,156876,356876,656876,856876,276876,486876,986876,96876,196876,296876,496876,596876,696876,796876,340909,740909,260909,360909,560909,234909,834909,164909,364909,484909,584909] : List ℕ) := by decide +kernel

private theorem dec_round_7 :
    ∀ r ∈ decimalLifts 1000000 [17841,217841,417841,517841,717841,237841,937841,267841,467841,767841,987841,805861,165861,265861,3869,503869,703869,803869,513869,713869,243869,643869,293869,21874,321874,421874,521874,721874,821874,921874,71874,171874,271874,471874,571874,671874,971874,46874,146874,346874,546874,646874,846874,946874,96874,196874,296874,396874,596874,696874,796874,896874,401876,901876,121876,321876,421876,621876,721876,821876,921876,31876,231876,531876,731876,151876,651876,361876,861876,71876,171876,371876,471876,571876,671876,871876,971876,281876,481876,781876,981876,106876,406876,606876,906876,26876,526876,236876,736876,46876,246876,346876,546876,746876,846876,946876,156876,356876,656876,856876,276876,486876,986876,96876,196876,296876,496876,596876,696876,796876,340909,740909,260909,360909,560909,234909,834909,164909,364909,484909,584909],
      decimalCheckFast 7 r = true ∨ r ∈ ([6217841,7217841,9217841,2417841,3417841,7417841,9417841,9517841,2717841,8717841,237841,3237841,4237841,8237841,9237841,4267841,8267841,467841,2467841,767841,1767841,2767841,5767841,1987841,2987841,165861,2165861,3165861,4165861,5165861,7165861,1265861,1503869,4503869,6503869,5703869,2803869,7803869,3713869,5713869,7243869,7293869,2721874,2096874,7096874,4596874,9596874,1401876,6401876,3901876,8901876,151876,5151876,2651876,7651876,2026876,7026876,4526876,9526876,3276876,8276876,2340909,6340909,8340909,1740909,3740909,4740909,6740909,8740909,9740909,6260909,5360909,9360909,1234909,3234909,3834909,9834909,4164909,7164909,9164909,1484909,2484909,7484909,9484909,584909,3584909,8584909] : List ℕ) := by decide +kernel

private theorem dec_round_8 :
    ∀ r ∈ decimalLifts 10000000 [6217841,7217841,9217841,2417841,3417841,7417841,9417841,9517841,2717841,8717841,237841,3237841,4237841,8237841,9237841,4267841,8267841,467841,2467841,767841,1767841,2767841,5767841,1987841,2987841,165861,2165861,3165861,4165861,5165861,7165861,1265861,1503869,4503869,6503869,5703869,2803869,7803869,3713869,5713869,7243869,7293869,2721874,2096874,7096874,4596874,9596874,1401876,6401876,3901876,8901876,151876,5151876,2651876,7651876,2026876,7026876,4526876,9526876,3276876,8276876,2340909,6340909,8340909,1740909,3740909,4740909,6740909,8740909,9740909,6260909,5360909,9360909,1234909,3234909,3834909,9834909,4164909,7164909,9164909,1484909,2484909,7484909,9484909,584909,3584909,8584909],
      decimalCheckFast 8 r = true ∨ r ∈ ([36217841,86217841,17217841,47217841,97217841,29217841,39217841,79217841,89217841,63417841,37417841,57417841,97417841,69417841,79417841,9517841,29517841,32717841,42717841,82717841,92717841,20237841,30237841,80237841,73237841,83237841,4237841,14237841,78237841,18267841,78267841,98267841,30467841,80467841,2467841,12467841,62467841,30767841,40767841,80767841,90767841,71767841,82767841,25767841,75767841,21987841,61987841,71987841,2987841,62987841,10165861,30165861,40165861,60165861,80165861,90165861,2165861,32165861,3165861,23165861,63165861,35165861,47165861,61265861,91265861,31503869,91503869,24503869,54503869,86503869,5703869,35703869,85703869,12803869,52803869,62803869,82803869,23713869,43713869,73713869,83713869,93713869,75713869,57243869,67293869,2721874,42721874,52721874,92721874,2096874,12096874,52096874,62096874,27096874,37096874,87096874,14596874,24596874,64596874,74596874,39596874,49596874,89596874,61401876,36401876,86401876,23901876,73901876,48901876,98901876,30151876,80151876,5151876,42651876,92651876,17651876,67651876,2340909,82340909,92340909,56340909,76340909,38340909,41740909,34740909,54740909,16740909,46740909,18740909,38740909,78740909,98740909,49740909,59740909,79740909,26260909,46260909,96260909,5360909,25360909,65360909,21234909,71234909,3234909,43234909,53234909,73234909,3834909,23834909,73834909,83834909,93834909,9834909,24164909,64164909,84164909,7164909,37164909,57164909,9164909,39164909,49164909,59164909,41484909,51484909,81484909,91484909,17484909,97484909,9484909,29484909,49484909,59484909,89484909,20584909,30584909,80584909,93584909,18584909,38584909,58584909,98584909] : List ℕ) := by decide +kernel

set_option maxRecDepth 8192 in
private theorem split_182 : ([36217841,86217841,17217841,47217841,97217841,29217841,39217841,79217841,89217841,63417841,37417841,57417841,97417841,69417841,79417841,9517841,29517841,32717841,42717841,82717841,92717841,20237841,30237841,80237841,73237841,83237841,4237841,14237841,78237841,18267841,78267841,98267841,30467841,80467841,2467841,12467841,62467841,30767841,40767841,80767841,90767841,71767841,82767841,25767841,75767841,21987841,61987841,71987841,2987841,62987841,10165861,30165861,40165861,60165861,80165861,90165861,2165861,32165861,3165861,23165861,63165861,35165861,47165861,61265861,91265861,31503869,91503869,24503869,54503869,86503869,5703869,35703869,85703869,12803869,52803869,62803869,82803869,23713869,43713869,73713869,83713869,93713869,75713869,57243869,67293869,2721874,42721874,52721874,92721874,2096874,12096874,52096874,62096874,27096874,37096874,87096874,14596874,24596874,64596874,74596874,39596874,49596874,89596874,61401876,36401876,86401876,23901876,73901876,48901876,98901876,30151876,80151876,5151876,42651876,92651876,17651876,67651876,2340909,82340909,92340909,56340909,76340909,38340909,41740909,34740909,54740909,16740909,46740909,18740909,38740909,78740909,98740909,49740909,59740909,79740909,26260909,46260909,96260909,5360909,25360909,65360909,21234909,71234909,3234909,43234909,53234909,73234909,3834909,23834909,73834909,83834909,93834909,9834909,24164909,64164909,84164909,7164909,37164909,57164909,9164909,39164909,49164909,59164909,41484909,51484909,81484909,91484909,17484909,97484909,9484909,29484909,49484909,59484909,89484909,20584909,30584909,80584909,93584909,18584909,38584909,58584909,98584909] : List ℕ) = [36217841,86217841,17217841,47217841,97217841,29217841,39217841,79217841,89217841,63417841,37417841,57417841,97417841,69417841,79417841,9517841,29517841,32717841,42717841,82717841,92717841,20237841,30237841,80237841,73237841,83237841,4237841,14237841,78237841,18267841,78267841,98267841,30467841,80467841,2467841,12467841,62467841,30767841,40767841,80767841,90767841,71767841,82767841,25767841,75767841,21987841,61987841,71987841,2987841,62987841,10165861,30165861,40165861,60165861,80165861,90165861,2165861,32165861,3165861,23165861,63165861] ++ [35165861,47165861,61265861,91265861,31503869,91503869,24503869,54503869,86503869,5703869,35703869,85703869,12803869,52803869,62803869,82803869,23713869,43713869,73713869,83713869,93713869,75713869,57243869,67293869,2721874,42721874,52721874,92721874,2096874,12096874,52096874,62096874,27096874,37096874,87096874,14596874,24596874,64596874,74596874,39596874,49596874,89596874,61401876,36401876,86401876,23901876,73901876,48901876,98901876,30151876,80151876,5151876,42651876,92651876,17651876,67651876,2340909,82340909,92340909,56340909,76340909] ++ [38340909,41740909,34740909,54740909,16740909,46740909,18740909,38740909,78740909,98740909,49740909,59740909,79740909,26260909,46260909,96260909,5360909,25360909,65360909,21234909,71234909,3234909,43234909,53234909,73234909,3834909,23834909,73834909,83834909,93834909,9834909,24164909,64164909,84164909,7164909,37164909,57164909,9164909,39164909,49164909,59164909,41484909,51484909,81484909,91484909,17484909,97484909,9484909,29484909,49484909,59484909,89484909,20584909,30584909,80584909,93584909,18584909,38584909,58584909,98584909] := rfl

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a217157_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 n hn hm
  have hcases : n % 1000 = 825 ∨ n % 1000 = 875 ∨ n % 1000 = 905 ∨
      n % 1000 = 895 ∨ n % 1000 ∈ ([841, 861, 869, 874, 876, 909] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with h | h | h | h | h | h | h | h | h | h <;> simp [h]
  rcases hcases with h825 | h875 | h905 | h895 | h6cls
  · exact odd_multiple_twenty_five (by omega) (by omega) (Nat.odd_iff.mpr (by omega))
  · exact odd_multiple_twenty_five (by omega) (by omega) (Nat.odd_iff.mpr (by omega))
  · exact res905_closed h905
  · rcases res895_reduce h895 with hmem895 | hdone
    · exact h1 n hn hmem895
    · exact hdone
  · have large : 100 ≤ n := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h6cls
      rcases h6cls with h | h | h | h | h | h <;> omega
    by_cases hp : AdjacentPower n
    · exact hp
    · have s3 : n % 10 ^ 3 ∈ [841, 861, 869, 874, 876, 909] := h6cls
      have s4 := (dec_round_4 _ (mem_decimalLifts (by decide) s3)).resolve_left
        (fun h => hp (decimalCheckFast_sound (d := 4) large (Nat.mod_le _ _) h))
      have s5 := (dec_round_5 _ (mem_decimalLifts (by decide) s4)).resolve_left
        (fun h => hp (decimalCheckFast_sound (d := 5) large (Nat.mod_le _ _) h))
      have s6 := (dec_round_6 _ (mem_decimalLifts (by decide) s5)).resolve_left
        (fun h => hp (decimalCheckFast_sound (d := 6) large (Nat.mod_le _ _) h))
      have s7 := (dec_round_7 _ (mem_decimalLifts (by decide) s6)).resolve_left
        (fun h => hp (decimalCheckFast_sound (d := 7) large (Nat.mod_le _ _) h))
      have s8 := (dec_round_8 _ (mem_decimalLifts (by decide) s7)).resolve_left
        (fun h => hp (decimalCheckFast_sound (d := 8) large (Nat.mod_le _ _) h))
      rw [split_182] at s8
      simp only [List.mem_append] at s8
      rcases s8 with (hmem | hmem) | hmem
      · exact h2 n hn hmem
      · exact h3 n hn hmem
      · exact h4 n hn hmem

end OMA.R_oeis_a217157_R1_H4_R1_H1_R1
