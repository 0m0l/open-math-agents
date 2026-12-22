import OMAReductions.R_oeis_a217157_R1_H1_R1

/-!
Reduction oeis-a217157.R1.H1.R1.H2.R1 of step H2 of oeis-a217157.R1.H1.R1.

Proves the claim completely for odd multiples of 25 (125, 175, 275 mod 1000) via binary
lifting, prunes 99.85% of the 145 class mod 2^14 * 125 = 2048000 via mixed binary/5-adic
lifting (leaving 3 classes in H1), and prunes 99.93% of {126, 203, 209, 246} mod 10^8
via decimal lifting (leaving 273 classes split evenly across H2..H4, 91 each).
-/

namespace OMA.R_oeis_a217157_R1_H1_R1_H2_R1

open OMA.S_oeis_a217157 (HasRepeatedDigit)

def H1 : Prop := ∀ n : ℕ, 2 < n → n % 2048000 ∈ ([1030145,1478145,454145] : List ℕ) → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k)

def H2 : Prop := ∀ n : ℕ, 2 < n → n % 100000000 ∈ ([403126,10403126,50403126,60403126,25403126,35403126,75403126,85403126,12903126,62903126,72903126,37903126,47903126,87903126,97903126,7278126,47278126,57278126,97278126,45230203,95230203,790203,20790203,70790203,3790203,13790203,53790203,63790203,25790203,35790203,65790203,75790203,85790203,30714203,80714203,41714203,13464203,93464203,6464203,56464203,28464203,38464203,78464203,98464203,51864203,36864203,86864203,3964203,23964203,53964203,63964203,73964203,21416203,31416203,23416203,53416203,73416203,9416203,29416203,39416203,59416203,79416203,62616203,21916203,31916203,41916203,81916203,45916203,85916203,95916203,421209,10421209,30421209,50421209,60421209,80421209,15421209,35421209,58421209,78421209,18131209,68131209,78131209,30831209,40831209,80831209,1831209,56831209,3261209,13261209,43261209] : List ℕ) → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k)

def H3 : Prop := ∀ n : ℕ, 2 < n → n % 100000000 ∈ ([63261209,83261209,4261209,26261209,96261209,31761209,4961209,34961209,64961209,74961209,84961209,94961209,31081209,81081209,91081209,6081209,16081209,36081209,86081209,7081209,47081209,97081209,59481209,79481209,52981209,72981209,92981209,4981209,24981209,54981209,74981209,16981209,26981209,80135209,24135209,34135209,54135209,74135209,84135209,9135209,70235209,90235209,4235209,94235209,35235209,6235209,26235209,46235209,31635209,81635209,84635209,71735209,23735209,43735209,78945209,42323246,92323246,17323246,67323246,18323246,48323246,68323246,98323246,10823246,30823246,60823246,80823246,34823246,84823246,5823246,35823246,85823246,9823246,59823246,32363246,82363246,7363246,57363246,4863246,54863246,94863246,19863246,29863246,69863246,79863246,41073246,61073246,91073246,12073246,42073246,62073246] : List ℕ) → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k)

def H4 : Prop := ∀ n : ℕ, 2 < n → n % 100000000 ∈ ([92073246,16073246,36073246,86073246,17073246,37073246,67073246,87073246,3573246,23573246,53573246,73573246,4573246,24573246,54573246,74573246,28573246,48573246,78573246,98573246,29573246,49573246,79573246,1028246,41028246,51028246,61028246,91028246,2028246,52028246,45028246,95028246,16028246,26028246,36028246,76028246,86028246,27028246,3528246,23528246,53528246,73528246,14528246,24528246,64528246,74528246,28528246,48528246,78528246,98528246,39528246,49528246,89528246,4238246,14238246,54238246,64238246,29238246,39238246,79238246,89238246,41738246,91738246,16738246,83948246,8948246,58948246,1278246,51278246,43278246,83278246,93278246,26278246,76278246,7278246,17278246,57278246,67278246,8278246,18278246,58278246,68278246,14198246,64198246,94198246,19198246,39198246,69198246,89198246,1698246,51698246] : List ℕ) → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k)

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
  rw [OMA.R_oeis_a217157_R1_H1_R1.digit_eq _ _ (by omega), OMA.R_oeis_a217157_R1_H1_R1.digit_eq _ _ length,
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
  | succ k ih =>
    rw [powMod, ih, pow_succ, Nat.mod_mul_mod]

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

private theorem power_five_precision_145 {n k d : ℕ} (hn : n ≡ 145 [MOD 125]) (hk : d ≤ k + 2) :
    n ^ k ≡ 145 ^ k [MOD 5 ^ d] := by
  have n5 : 5 ∣ n := (Nat.modEq_zero_iff_dvd.mp
    ((hn.of_dvd (by decide : 5 ∣ 125)).trans (by decide : 145 ≡ 0 [MOD 5])))
  obtain ⟨a, rfl⟩ := n5
  have base : a ≡ 29 [MOD 25] := by
    apply Nat.ModEq.mul_left_cancel' (by decide : 5 ≠ 0)
    exact hn
  have lifted := (base.pow k).mul_left' (5 ^ k)
  change 5 ^ k * a ^ k ≡ 5 ^ k * 29 ^ k [MOD 5 ^ k * 5 ^ 2] at lifted
  rw [← mul_pow, ← mul_pow, ← pow_add] at lifted
  exact lifted.of_dvd (Nat.pow_dvd_pow _ hk)

private def mixedTail145 (d inv r k : ℕ) : ℕ :=
  let m := 2 ^ d
  let c := 5 ^ d
  let b := powMod 145 k c
  b + (((powMod r k m + m - b % m) * inv) % m) * c

private def mixedCheck145 (d inv r : ℕ) : Bool :=
  (List.range 16).any fun k => (decide (1 ≤ k ∧ d ≤ k + 2 ∧ d ≤ 2 * k)) &&
    repeatedSuffix d (mixedTail145 d inv r k)

private theorem mixedCheck145_sound {n d inv : ℕ} (large : 100 ≤ n) (base : n ≡ 145 [MOD 125])
    (inverse : inv * 5 ^ d ≡ 1 [MOD 2 ^ d])
    (checked : mixedCheck145 d inv (n % 2 ^ d) = true) : AdjacentPower n := by
  obtain ⟨k, hk, fit⟩ := List.any_eq_true.mp checked
  have kr := List.mem_range.mp hk
  obtain ⟨bounds, close⟩ := Bool.and_eq_true_iff.mp fit
  obtain ⟨k1, depth, realDigits⟩ := of_decide_eq_true bounds
  let m := 2 ^ d
  let c := 5 ^ d
  let a := (n % m) ^ k
  let b := 145 ^ k % c
  let delta := a % m + m - b % m
  let u := (delta * inv) % m
  let tail := b + u * c
  have htail : mixedTail145 d inv (n % m) k = tail := by
    dsimp [mixedTail145, tail, u, delta, b, a]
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
  have fifth : tail ≡ 145 ^ k [MOD c] := by
    exact Nat.add_mul_modulus_modEq_iff.mpr (Nat.mod_modEq _ _)
  have congruent2 := ((Nat.mod_modEq n m).symm.pow k).trans binary.symm
  have congruent5 := (power_five_precision_145 base depth).trans fifth.symm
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

private theorem mix145_round_4 :
    ∀ r ∈ binaryLifts 8 [1],
      mixedCheck145 4 1 r = true ∨ r ∈ ([1,9] : List ℕ) := by decide +kernel

private theorem mix145_round_5 :
    ∀ r ∈ binaryLifts 16 [1,9],
      mixedCheck145 5 29 r = true ∨ r ∈ ([1,17,9,25] : List ℕ) := by decide +kernel

private theorem mix145_round_6 :
    ∀ r ∈ binaryLifts 32 [1,17,9,25],
      mixedCheck145 6 57 r = true ∨ r ∈ ([1,33,17,49] : List ℕ) := by decide +kernel

private theorem mix145_round_7 :
    ∀ r ∈ binaryLifts 64 [1,33,17,49],
      mixedCheck145 7 37 r = true ∨ r ∈ ([1,65,33,97] : List ℕ) := by decide +kernel

private theorem mix145_round_8 :
    ∀ r ∈ binaryLifts 128 [1,65,33,97],
      mixedCheck145 8 33 r = true ∨ r ∈ ([1,129,65,193] : List ℕ) := by decide +kernel

private theorem mix145_round_9 :
    ∀ r ∈ binaryLifts 256 [1,129,65,193],
      mixedCheck145 9 109 r = true ∨ r ∈ ([1,129,385] : List ℕ) := by decide +kernel

private theorem mix145_round_10 :
    ∀ r ∈ binaryLifts 512 [1,129,385],
      mixedCheck145 10 841 r = true ∨ r ∈ ([1,513,641] : List ℕ) := by decide +kernel

private theorem mix145_round_11 :
    ∀ r ∈ binaryLifts 1024 [1,513,641],
      mixedCheck145 11 373 r = true ∨ r ∈ ([1,1025,1537,641] : List ℕ) := by decide +kernel

private theorem mix145_round_12 :
    ∀ r ∈ binaryLifts 2048 [1,1025,1537,641],
      mixedCheck145 12 3761 r = true ∨ r ∈ ([1,2049,1537,3585,2689] : List ℕ) := by decide +kernel

private theorem mix145_round_13 :
    ∀ r ∈ binaryLifts 4096 [1,2049,1537,3585,2689],
      mixedCheck145 13 8125 r = true ∨ r ∈ ([6145,3585,7681] : List ℕ) := by decide +kernel

private theorem mix145_round_14 :
    ∀ r ∈ binaryLifts 8192 [6145,3585,7681],
      mixedCheck145 14 9817 r = true ∨ r ∈ ([14337,3585,11777] : List ℕ) := by decide +kernel

private theorem res145_reduce {n : ℕ} (h : n % 1000 = 145) :
    n % 2048000 ∈ ([1030145,1478145,454145] : List ℕ) ∨ AdjacentPower n := by
  have large : 100 ≤ n := by omega
  have hn125 : n ≡ 145 [MOD 125] := by
    have e := Nat.mod_mod_of_dvd n (by decide : 125 ∣ 1000)
    rw [h] at e
    exact e.symm
  by_cases hp : AdjacentPower n
  · exact Or.inr hp
  · left
    have s3 : n % 8 ∈ [1] := by
      have e := Nat.mod_mod_of_dvd n (by decide : 8 ∣ 1000)
      rw [h] at e
      have h1 : n % 8 = 1 := e.symm
      simp [h1]
    have s4 := (mix145_round_4 _ (mem_binaryLifts (by decide) s3)).resolve_left
      (fun h => hp (mixedCheck145_sound (d := 4) (inv := 1) large hn125 (by decide +kernel) h))
    have s5 := (mix145_round_5 _ (mem_binaryLifts (by decide) s4)).resolve_left
      (fun h => hp (mixedCheck145_sound (d := 5) (inv := 29) large hn125 (by decide +kernel) h))
    have s6 := (mix145_round_6 _ (mem_binaryLifts (by decide) s5)).resolve_left
      (fun h => hp (mixedCheck145_sound (d := 6) (inv := 57) large hn125 (by decide +kernel) h))
    have s7 := (mix145_round_7 _ (mem_binaryLifts (by decide) s6)).resolve_left
      (fun h => hp (mixedCheck145_sound (d := 7) (inv := 37) large hn125 (by decide +kernel) h))
    have s8 := (mix145_round_8 _ (mem_binaryLifts (by decide) s7)).resolve_left
      (fun h => hp (mixedCheck145_sound (d := 8) (inv := 33) large hn125 (by decide +kernel) h))
    have s9 := (mix145_round_9 _ (mem_binaryLifts (by decide) s8)).resolve_left
      (fun h => hp (mixedCheck145_sound (d := 9) (inv := 109) large hn125 (by decide +kernel) h))
    have s10 := (mix145_round_10 _ (mem_binaryLifts (by decide) s9)).resolve_left
      (fun h => hp (mixedCheck145_sound (d := 10) (inv := 841) large hn125 (by decide +kernel) h))
    have s11 := (mix145_round_11 _ (mem_binaryLifts (by decide) s10)).resolve_left
      (fun h => hp (mixedCheck145_sound (d := 11) (inv := 373) large hn125 (by decide +kernel) h))
    have s12 := (mix145_round_12 _ (mem_binaryLifts (by decide) s11)).resolve_left
      (fun h => hp (mixedCheck145_sound (d := 12) (inv := 3761) large hn125 (by decide +kernel) h))
    have s13 := (mix145_round_13 _ (mem_binaryLifts (by decide) s12)).resolve_left
      (fun h => hp (mixedCheck145_sound (d := 13) (inv := 8125) large hn125 (by decide +kernel) h))
    have s14 := (mix145_round_14 _ (mem_binaryLifts (by decide) s13)).resolve_left
      (fun h => hp (mixedCheck145_sound (d := 14) (inv := 9817) large hn125 (by decide +kernel) h))
    have h125 : n % 125 = 20 := by
      have e := Nat.mod_mod_of_dvd n (by decide : 125 ∣ 1000); rw [h] at e; omega
    have cop : Nat.Coprime 16384 125 := by decide
    simp only [List.mem_cons, List.not_mem_nil, or_false] at s14 ⊢
    rcases s14 with hr | hr | hr
    · have hc : n ≡ 1030145 [MOD 16384 * 125] :=
        (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨by change n % 16384 = 1030145 % 16384; omega, by change n % 125 = 1030145 % 125; omega⟩
      change n % 2048000 = 1030145 % 2048000 at hc
      rw [hc]; decide
    · have hc : n ≡ 1478145 [MOD 16384 * 125] :=
        (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨by change n % 16384 = 1478145 % 16384; omega, by change n % 125 = 1478145 % 125; omega⟩
      change n % 2048000 = 1478145 % 2048000 at hc
      rw [hc]; decide
    · have hc : n ≡ 454145 [MOD 16384 * 125] :=
        (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨by change n % 16384 = 454145 % 16384; omega, by change n % 125 = 454145 % 125; omega⟩
      change n % 2048000 = 454145 % 2048000 at hc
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
    ∀ r ∈ decimalLifts 1000 [126,203,209,246],
      decimalCheckFast 4 r = true ∨ r ∈ ([3126,8126,203,1203,4203,6203,9203,1209,5209,246,3246,5246,8246] : List ℕ) := by decide +kernel

private theorem dec_round_5 :
    ∀ r ∈ decimalLifts 10000 [3126,8126,203,1203,4203,6203,9203,1209,5209,246,3246,5246,8246],
      decimalCheckFast 5 r = true ∨ r ∈ ([3126,43126,53126,83126,93126,8126,18126,28126,58126,68126,78126,30203,90203,14203,64203,16203,39203,21209,31209,61209,81209,35209,45209,3246,13246,23246,43246,53246,63246,73246,93246,18246,28246,38246,48246,68246,78246,98246] : List ℕ) := by decide +kernel

private theorem dec_round_6 :
    ∀ r ∈ decimalLifts 100000 [3126,43126,53126,83126,93126,8126,18126,28126,58126,68126,78126,30203,90203,14203,64203,16203,39203,21209,31209,61209,81209,35209,45209,3246,13246,23246,43246,53246,63246,73246,93246,18246,28246,38246,48246,68246,78246,98246],
      decimalCheckFast 6 r = true ∨ r ∈ ([103126,203126,303126,403126,603126,703126,803126,903126,53126,153126,353126,453126,653126,853126,953126,28126,328126,428126,528126,728126,828126,928126,78126,178126,278126,478126,578126,678126,978126,230203,430203,930203,790203,314203,714203,464203,864203,964203,416203,616203,916203,421209,131209,831209,261209,761209,861209,961209,81209,481209,981209,135209,235209,635209,735209,945209,203246,703246,213246,613246,713246,323246,823246,453246,953246,363246,463246,863246,963246,73246,573246,28246,328246,528246,828246,238246,738246,948246,78246,278246,578246,198246,698246] : List ℕ) := by decide +kernel

private theorem dec_round_7 :
    ∀ r ∈ decimalLifts 1000000 [103126,203126,303126,403126,603126,703126,803126,903126,53126,153126,353126,453126,653126,853126,953126,28126,328126,428126,528126,728126,828126,928126,78126,178126,278126,478126,578126,678126,978126,230203,430203,930203,790203,314203,714203,464203,864203,964203,416203,616203,916203,421209,131209,831209,261209,761209,861209,961209,81209,481209,981209,135209,235209,635209,735209,945209,203246,703246,213246,613246,713246,323246,823246,453246,953246,363246,463246,863246,963246,73246,573246,28246,328246,528246,828246,238246,738246,948246,78246,278246,578246,198246,698246],
      decimalCheckFast 7 r = true ∨ r ∈ ([403126,5403126,2903126,7903126,7278126,4230203,5230203,790203,2790203,3790203,5790203,8790203,9314203,714203,1714203,6714203,3464203,6464203,8464203,864203,1864203,6864203,3964203,5964203,1416203,3416203,9416203,2616203,1916203,5916203,421209,3421209,5421209,8421209,8131209,831209,1831209,6831209,261209,1261209,3261209,4261209,6261209,1761209,4961209,1081209,6081209,7081209,8481209,9481209,2981209,4981209,6981209,7981209,135209,4135209,8135209,9135209,235209,4235209,5235209,6235209,1635209,4635209,1735209,3735209,8945209,2323246,7323246,8323246,823246,4823246,5823246,9823246,2363246,7363246,4863246,9863246,1073246,2073246,6073246,7073246,3573246,4573246,8573246,9573246,28246,1028246,2028246,5028246,6028246,7028246,2528246,3528246,4528246,7528246,8528246,9528246,4238246,9238246,1738246,6738246,3948246,8948246,1278246,3278246,6278246,7278246,8278246,4198246,9198246,1698246] : List ℕ) := by decide +kernel

private theorem dec_round_8 :
    ∀ r ∈ decimalLifts 10000000 [403126,5403126,2903126,7903126,7278126,4230203,5230203,790203,2790203,3790203,5790203,8790203,9314203,714203,1714203,6714203,3464203,6464203,8464203,864203,1864203,6864203,3964203,5964203,1416203,3416203,9416203,2616203,1916203,5916203,421209,3421209,5421209,8421209,8131209,831209,1831209,6831209,261209,1261209,3261209,4261209,6261209,1761209,4961209,1081209,6081209,7081209,8481209,9481209,2981209,4981209,6981209,7981209,135209,4135209,8135209,9135209,235209,4235209,5235209,6235209,1635209,4635209,1735209,3735209,8945209,2323246,7323246,8323246,823246,4823246,5823246,9823246,2363246,7363246,4863246,9863246,1073246,2073246,6073246,7073246,3573246,4573246,8573246,9573246,28246,1028246,2028246,5028246,6028246,7028246,2528246,3528246,4528246,7528246,8528246,9528246,4238246,9238246,1738246,6738246,3948246,8948246,1278246,3278246,6278246,7278246,8278246,4198246,9198246,1698246],
      decimalCheckFast 8 r = true ∨ r ∈ ([403126,10403126,50403126,60403126,25403126,35403126,75403126,85403126,12903126,62903126,72903126,37903126,47903126,87903126,97903126,7278126,47278126,57278126,97278126,45230203,95230203,790203,20790203,70790203,3790203,13790203,53790203,63790203,25790203,35790203,65790203,75790203,85790203,30714203,80714203,41714203,13464203,93464203,6464203,56464203,28464203,38464203,78464203,98464203,51864203,36864203,86864203,3964203,23964203,53964203,63964203,73964203,21416203,31416203,23416203,53416203,73416203,9416203,29416203,39416203,59416203,79416203,62616203,21916203,31916203,41916203,81916203,45916203,85916203,95916203,421209,10421209,30421209,50421209,60421209,80421209,15421209,35421209,58421209,78421209,18131209,68131209,78131209,30831209,40831209,80831209,1831209,56831209,3261209,13261209,43261209,63261209,83261209,4261209,26261209,96261209,31761209,4961209,34961209,64961209,74961209,84961209,94961209,31081209,81081209,91081209,6081209,16081209,36081209,86081209,7081209,47081209,97081209,59481209,79481209,52981209,72981209,92981209,4981209,24981209,54981209,74981209,16981209,26981209,80135209,24135209,34135209,54135209,74135209,84135209,9135209,70235209,90235209,4235209,94235209,35235209,6235209,26235209,46235209,31635209,81635209,84635209,71735209,23735209,43735209,78945209,42323246,92323246,17323246,67323246,18323246,48323246,68323246,98323246,10823246,30823246,60823246,80823246,34823246,84823246,5823246,35823246,85823246,9823246,59823246,32363246,82363246,7363246,57363246,4863246,54863246,94863246,19863246,29863246,69863246,79863246,41073246,61073246,91073246,12073246,42073246,62073246,92073246,16073246,36073246,86073246,17073246,37073246,67073246,87073246,3573246,23573246,53573246,73573246,4573246,24573246,54573246,74573246,28573246,48573246,78573246,98573246,29573246,49573246,79573246,1028246,41028246,51028246,61028246,91028246,2028246,52028246,45028246,95028246,16028246,26028246,36028246,76028246,86028246,27028246,3528246,23528246,53528246,73528246,14528246,24528246,64528246,74528246,28528246,48528246,78528246,98528246,39528246,49528246,89528246,4238246,14238246,54238246,64238246,29238246,39238246,79238246,89238246,41738246,91738246,16738246,83948246,8948246,58948246,1278246,51278246,43278246,83278246,93278246,26278246,76278246,7278246,17278246,57278246,67278246,8278246,18278246,58278246,68278246,14198246,64198246,94198246,19198246,39198246,69198246,89198246,1698246,51698246] : List ℕ) := by decide +kernel

set_option maxRecDepth 8192 in
private theorem split_273 : ([403126,10403126,50403126,60403126,25403126,35403126,75403126,85403126,12903126,62903126,72903126,37903126,47903126,87903126,97903126,7278126,47278126,57278126,97278126,45230203,95230203,790203,20790203,70790203,3790203,13790203,53790203,63790203,25790203,35790203,65790203,75790203,85790203,30714203,80714203,41714203,13464203,93464203,6464203,56464203,28464203,38464203,78464203,98464203,51864203,36864203,86864203,3964203,23964203,53964203,63964203,73964203,21416203,31416203,23416203,53416203,73416203,9416203,29416203,39416203,59416203,79416203,62616203,21916203,31916203,41916203,81916203,45916203,85916203,95916203,421209,10421209,30421209,50421209,60421209,80421209,15421209,35421209,58421209,78421209,18131209,68131209,78131209,30831209,40831209,80831209,1831209,56831209,3261209,13261209,43261209,63261209,83261209,4261209,26261209,96261209,31761209,4961209,34961209,64961209,74961209,84961209,94961209,31081209,81081209,91081209,6081209,16081209,36081209,86081209,7081209,47081209,97081209,59481209,79481209,52981209,72981209,92981209,4981209,24981209,54981209,74981209,16981209,26981209,80135209,24135209,34135209,54135209,74135209,84135209,9135209,70235209,90235209,4235209,94235209,35235209,6235209,26235209,46235209,31635209,81635209,84635209,71735209,23735209,43735209,78945209,42323246,92323246,17323246,67323246,18323246,48323246,68323246,98323246,10823246,30823246,60823246,80823246,34823246,84823246,5823246,35823246,85823246,9823246,59823246,32363246,82363246,7363246,57363246,4863246,54863246,94863246,19863246,29863246,69863246,79863246,41073246,61073246,91073246,12073246,42073246,62073246,92073246,16073246,36073246,86073246,17073246,37073246,67073246,87073246,3573246,23573246,53573246,73573246,4573246,24573246,54573246,74573246,28573246,48573246,78573246,98573246,29573246,49573246,79573246,1028246,41028246,51028246,61028246,91028246,2028246,52028246,45028246,95028246,16028246,26028246,36028246,76028246,86028246,27028246,3528246,23528246,53528246,73528246,14528246,24528246,64528246,74528246,28528246,48528246,78528246,98528246,39528246,49528246,89528246,4238246,14238246,54238246,64238246,29238246,39238246,79238246,89238246,41738246,91738246,16738246,83948246,8948246,58948246,1278246,51278246,43278246,83278246,93278246,26278246,76278246,7278246,17278246,57278246,67278246,8278246,18278246,58278246,68278246,14198246,64198246,94198246,19198246,39198246,69198246,89198246,1698246,51698246] : List ℕ) = [403126,10403126,50403126,60403126,25403126,35403126,75403126,85403126,12903126,62903126,72903126,37903126,47903126,87903126,97903126,7278126,47278126,57278126,97278126,45230203,95230203,790203,20790203,70790203,3790203,13790203,53790203,63790203,25790203,35790203,65790203,75790203,85790203,30714203,80714203,41714203,13464203,93464203,6464203,56464203,28464203,38464203,78464203,98464203,51864203,36864203,86864203,3964203,23964203,53964203,63964203,73964203,21416203,31416203,23416203,53416203,73416203,9416203,29416203,39416203,59416203,79416203,62616203,21916203,31916203,41916203,81916203,45916203,85916203,95916203,421209,10421209,30421209,50421209,60421209,80421209,15421209,35421209,58421209,78421209,18131209,68131209,78131209,30831209,40831209,80831209,1831209,56831209,3261209,13261209,43261209] ++ [63261209,83261209,4261209,26261209,96261209,31761209,4961209,34961209,64961209,74961209,84961209,94961209,31081209,81081209,91081209,6081209,16081209,36081209,86081209,7081209,47081209,97081209,59481209,79481209,52981209,72981209,92981209,4981209,24981209,54981209,74981209,16981209,26981209,80135209,24135209,34135209,54135209,74135209,84135209,9135209,70235209,90235209,4235209,94235209,35235209,6235209,26235209,46235209,31635209,81635209,84635209,71735209,23735209,43735209,78945209,42323246,92323246,17323246,67323246,18323246,48323246,68323246,98323246,10823246,30823246,60823246,80823246,34823246,84823246,5823246,35823246,85823246,9823246,59823246,32363246,82363246,7363246,57363246,4863246,54863246,94863246,19863246,29863246,69863246,79863246,41073246,61073246,91073246,12073246,42073246,62073246] ++ [92073246,16073246,36073246,86073246,17073246,37073246,67073246,87073246,3573246,23573246,53573246,73573246,4573246,24573246,54573246,74573246,28573246,48573246,78573246,98573246,29573246,49573246,79573246,1028246,41028246,51028246,61028246,91028246,2028246,52028246,45028246,95028246,16028246,26028246,36028246,76028246,86028246,27028246,3528246,23528246,53528246,73528246,14528246,24528246,64528246,74528246,28528246,48528246,78528246,98528246,39528246,49528246,89528246,4238246,14238246,54238246,64238246,29238246,39238246,79238246,89238246,41738246,91738246,16738246,83948246,8948246,58948246,1278246,51278246,43278246,83278246,93278246,26278246,76278246,7278246,17278246,57278246,67278246,8278246,18278246,58278246,68278246,14198246,64198246,94198246,19198246,39198246,69198246,89198246,1698246,51698246] := rfl

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a217157_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 n hn hm
  have hcases : n % 1000 = 125 ∨ n % 1000 = 175 ∨ n % 1000 = 275 ∨
      n % 1000 = 145 ∨ n % 1000 ∈ ([126, 203, 209, 246] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with h | h | h | h | h | h | h | h <;> simp [h]
  rcases hcases with h125 | h175 | h275 | h145 | h4cls
  · exact odd_multiple_twenty_five (by omega) (by omega) (Nat.odd_iff.mpr (by omega))
  · exact odd_multiple_twenty_five (by omega) (by omega) (Nat.odd_iff.mpr (by omega))
  · exact odd_multiple_twenty_five (by omega) (by omega) (Nat.odd_iff.mpr (by omega))
  · rcases res145_reduce h145 with hmem145 | hdone
    · exact h1 n hn hmem145
    · exact hdone
  · have large : 100 ≤ n := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h4cls
      rcases h4cls with h | h | h | h <;> omega
    by_cases hp : AdjacentPower n
    · exact hp
    · have s3 : n % 10 ^ 3 ∈ [126, 203, 209, 246] := h4cls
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
      rw [split_273] at s8
      simp only [List.mem_append] at s8
      rcases s8 with (hmem | hmem) | hmem
      · exact h2 n hn hmem
      · exact h3 n hn hmem
      · exact h4 n hn hmem

end OMA.R_oeis_a217157_R1_H1_R1_H2_R1
