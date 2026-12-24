import OMAReductions.R_oeis_a220951_R1

-- Reduction oeis-a220951.R1.H2.R3 of step oeis-a220951.R1.H2
-- Credit: @MBimrose

/-!
# An exhaustive residue-class shave of the offset-3 branch `oeis-a220951.R1.H2`

`reductions/oeis-a220951.R1.lean` leaves

`H2 = {k | (k % 12 = 0 ∨ k % 12 = 6) ∧ (2^k − 3).Prime ∧ (2^k + 3).Prime}.Finite`,

the offset-3 (Dickson pair `2^k ∓ 3`) branch of A220951. This file's `sixtyone_six` excludes
`k ≡ 6 (mod 60)` with `k ≠ 6`, and the 46 exclusion classes below are proved empty. This
file pushes the same argument through every prime in the range `ord_p(2) ≤ 400`, `p ≤ 100000`:
**46 classes** are proved empty, each from a prime `p` with `2^t ≡ ±3 (mod p)` and `p ± 3` not a
power of two (then primality would force `2^k = p ± 3`, which has an odd prime factor dividing a
power of two):

* `11 ∣ 2^k − 3`: `k ≡ 8 (mod 10)`, `2^k = 14` would be `7 · …`
* `23 ∣ 2^k − 3`: `k ≡ 8 (mod 11)`, `2^k = 26` would be `13 · …`
* `47 ∣ 2^k − 3`: `k ≡ 19 (mod 23)`, `2^k = 50` would be `5 · …`
* `59 ∣ 2^k − 3`: `k ≡ 50 (mod 58)`, `2^k = 62` would be `31 · …`
* `61 ∣ 2^k + 3`: `k ≡ 36 (mod 60)`, `2^k = 58` would be `29 · …`
* `71 ∣ 2^k − 3`: `k ≡ 16 (mod 35)`, `2^k = 74` would be `37 · …`
* `83 ∣ 2^k − 3`: `k ≡ 72 (mod 82)`, `2^k = 86` would be `43 · …`
* `103 ∣ 2^k + 3`: `k ≡ 9 (mod 51)`, `2^k = 100` would be `5 · …`
* `107 ∣ 2^k − 3`: `k ≡ 70 (mod 106)`, `2^k = 110` would be `5 · …`
* `131 ∣ 2^k − 3`: `k ≡ 72 (mod 130)`, `2^k = 134` would be `67 · …`
* `167 ∣ 2^k − 3`: `k ≡ 48 (mod 83)`, `2^k = 170` would be `5 · …`
* `179 ∣ 2^k − 3`: `k ≡ 108 (mod 178)`, `2^k = 182` would be `7 · …`
* `191 ∣ 2^k − 3`: `k ≡ 89 (mod 95)`, `2^k = 194` would be `97 · …`
* `193 ∣ 2^k − 3`: `k ≡ 42 (mod 96)`, `2^k = 196` would be `7 · …`
* `193 ∣ 2^k + 3`: `k ≡ 90 (mod 96)`, `2^k = 190` would be `5 · …`
* `227 ∣ 2^k − 3`: `k ≡ 46 (mod 226)`, `2^k = 230` would be `5 · …`
* `239 ∣ 2^k − 3`: `k ≡ 48 (mod 119)`, `2^k = 242` would be `11 · …`
* `263 ∣ 2^k − 3`: `k ≡ 83 (mod 131)`, `2^k = 266` would be `7 · …`
* `271 ∣ 2^k + 3`: `k ≡ 63 (mod 135)`, `2^k = 268` would be `67 · …`
* `307 ∣ 2^k + 3`: `k ≡ 42 (mod 102)`, `2^k = 304` would be `19 · …`
* `311 ∣ 2^k − 3`: `k ≡ 92 (mod 155)`, `2^k = 314` would be `157 · …`
* `347 ∣ 2^k − 3`: `k ≡ 152 (mod 346)`, `2^k = 350` would be `5 · …`
* `359 ∣ 2^k − 3`: `k ≡ 69 (mod 179)`, `2^k = 362` would be `181 · …`
* `367 ∣ 2^k + 3`: `k ≡ 135 (mod 183)`, `2^k = 364` would be `7 · …`
* `383 ∣ 2^k − 3`: `k ≡ 184 (mod 191)`, `2^k = 386` would be `193 · …`
* `431 ∣ 2^k − 3`: `k ≡ 13 (mod 43)`, `2^k = 434` would be `7 · …`
* `439 ∣ 2^k + 3`: `k ≡ 63 (mod 73)`, `2^k = 436` would be `109 · …`
* `479 ∣ 2^k − 3`: `k ≡ 25 (mod 239)`, `2^k = 482` would be `241 · …`
* `499 ∣ 2^k + 3`: `k ≡ 68 (mod 166)`, `2^k = 496` would be `31 · …`
* `503 ∣ 2^k − 3`: `k ≡ 130 (mod 251)`, `2^k = 506` would be `11 · …`
* `599 ∣ 2^k − 3`: `k ≡ 175 (mod 299)`, `2^k = 602` would be `7 · …`
* `643 ∣ 2^k + 3`: `k ≡ 68 (mod 214)`, `2^k = 640` would be `5 · …`
* `647 ∣ 2^k − 3`: `k ≡ 80 (mod 323)`, `2^k = 650` would be `5 · …`
* `719 ∣ 2^k − 3`: `k ≡ 224 (mod 359)`, `2^k = 722` would be `19 · …`
* `727 ∣ 2^k + 3`: `k ≡ 101 (mod 121)`, `2^k = 724` would be `181 · …`
* `743 ∣ 2^k − 3`: `k ≡ 110 (mod 371)`, `2^k = 746` would be `373 · …`
* `997 ∣ 2^k − 3`: `k ≡ 114 (mod 332)`, `2^k = 1000` would be `5 · …`
* `997 ∣ 2^k + 3`: `k ≡ 280 (mod 332)`, `2^k = 994` would be `7 · …`
* `1021 ∣ 2^k + 3`: `k ≡ 180 (mod 340)`, `2^k = 1018` would be `509 · …`
* `1093 ∣ 2^k − 3`: `k ≡ 260 (mod 364)`, `2^k = 1096` would be `137 · …`
* `1093 ∣ 2^k + 3`: `k ≡ 78 (mod 364)`, `2^k = 1090` would be `5 · …`
* `1399 ∣ 2^k + 3`: `k ≡ 206 (mod 233)`, `2^k = 1396` would be `349 · …`
* `2383 ∣ 2^k + 3`: `k ≡ 232 (mod 397)`, `2^k = 2380` would be `5 · …`
* `4057 ∣ 2^k + 3`: `k ≡ 27 (mod 169)`, `2^k = 4054` would be `2027 · …`
* `6553 ∣ 2^k − 3`: `k ≡ 15 (mod 117)`, `2^k = 6556` would be `11 · …`
* `6563 ∣ 2^k − 3`: `k ≡ 362 (mod 386)`, `2^k = 6566` would be `7 · …`

Together with the exceptional class `k ≡ 6 (mod 60)`, whose only member is the true index `k = 6`
(`2^6 − 3 = 61`, `2^6 + 3 = 67`, carried below as the singleton `{6}`), the residual is:

* H1: `k ≡ 0 (mod 12)` outside all classes, `2^k − 3`, `2^k + 3` prime — finitely many;
* H2: `k ≡ 6 (mod 12)` outside all classes, same conditions — finitely many.

Hence `main : H1 → H2 → oeis-a220951.R1.H2`. A positive density survives every finite family of
arithmetic progressions, so congruences alone cannot finish the branch.
-/

namespace OMA.R_oeis_a220951_R1_H2_R3

/-! ### 1. The class lemma -/

/-- If `2^o ≡ 1` and `2^t ≡ c` mod `p`, then `2^k ≡ c` mod `p` for every `k ≡ t (mod o)`. -/
theorem modEq_class {p o t c k : ℕ} (ho : (2:ℕ) ^ o ≡ 1 [MOD p]) (ht : (2:ℕ) ^ t ≡ c [MOD p])
    (hk : k % o = t) : (2:ℕ) ^ k ≡ c [MOD p] := by
  obtain ⟨u, hu⟩ : ∃ u, k = t + o * u := ⟨k / o, by
    have := Nat.div_add_mod k o
    omega⟩
  rw [hu, pow_add, pow_mul]
  have h1 : ((2:ℕ) ^ o) ^ u ≡ 1 [MOD p] := by
    have := ho.pow u
    simpa using this
  exact (h1.mul_left (2 ^ t)).trans (by simpa using ht)

/-- `k ≡ 6 (mod 60)`, `k ≠ 6` is excluded: `61 ∣ 2^k − 3` forces `2^k = 64`, i.e. `k = 6`. -/
theorem sixtyone_six {k : ℕ} (hk : k % 60 = 6) (hk6 : k ≠ 6) (hp : (2 ^ k - 3).Prime) : False := by
  have h3 : 3 ≤ 2 ^ k := by
    have := hp.two_le
    omega
  have hm : (2:ℕ) ^ k ≡ 3 [MOD 61] :=
    modEq_class (p := 61) (o := 60) (t := 6) (c := 3) (by decide) (by decide) hk
  have hd : (61 : ℕ) ∣ 2 ^ k - 3 := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heq : 2 ^ k - 3 = 61 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have h64 : (2:ℕ) ^ k = 2 ^ 6 := by
    have : 2 ^ k = 64 := by omega
    rw [this]
    norm_num
  have hk6' : k = 6 := Nat.pow_right_injective (by norm_num : 2 ≤ 2) h64
  exact hk6 hk6'

/-! ### 2. The 46 exclusion classes -/

/-- `k ≡ 8 (mod 10)` is excluded: `11 ∣ 2^k − 3` there, and `2^k = 14` is divisible by `7`. -/
theorem not_kill_m_11_8 {k : ℕ} (hk : k % 10 = 8) (hp : (2 ^ k - 3).Prime) : False := by
  have h3 : 3 ≤ 2 ^ k := by
    have := hp.two_le
    omega
  have hm : (2:ℕ) ^ k ≡ 3 [MOD 11] :=
    modEq_class (p := 11) (o := 10) (t := 8) (c := 3) (by decide) (by decide) hk
  have hd : (11 : ℕ) ∣ 2 ^ k - 3 := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heq : 2 ^ k - 3 = 11 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 14 := by omega
  have hq : (7 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (7 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 8 (mod 11)` is excluded: `23 ∣ 2^k − 3` there, and `2^k = 26` is divisible by `13`. -/
theorem not_kill_m_23_8 {k : ℕ} (hk : k % 11 = 8) (hp : (2 ^ k - 3).Prime) : False := by
  have h3 : 3 ≤ 2 ^ k := by
    have := hp.two_le
    omega
  have hm : (2:ℕ) ^ k ≡ 3 [MOD 23] :=
    modEq_class (p := 23) (o := 11) (t := 8) (c := 3) (by decide) (by decide) hk
  have hd : (23 : ℕ) ∣ 2 ^ k - 3 := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heq : 2 ^ k - 3 = 23 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 26 := by omega
  have hq : (13 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (13 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 19 (mod 23)` is excluded: `47 ∣ 2^k − 3` there, and `2^k = 50` is divisible by `5`. -/
theorem not_kill_m_47_19 {k : ℕ} (hk : k % 23 = 19) (hp : (2 ^ k - 3).Prime) : False := by
  have h3 : 3 ≤ 2 ^ k := by
    have := hp.two_le
    omega
  have hm : (2:ℕ) ^ k ≡ 3 [MOD 47] :=
    modEq_class (p := 47) (o := 23) (t := 19) (c := 3) (by decide) (by decide) hk
  have hd : (47 : ℕ) ∣ 2 ^ k - 3 := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heq : 2 ^ k - 3 = 47 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 50 := by omega
  have hq : (5 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (5 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 50 (mod 58)` is excluded: `59 ∣ 2^k − 3` there, and `2^k = 62` is divisible by `31`. -/
theorem not_kill_m_59_50 {k : ℕ} (hk : k % 58 = 50) (hp : (2 ^ k - 3).Prime) : False := by
  have h3 : 3 ≤ 2 ^ k := by
    have := hp.two_le
    omega
  have hm : (2:ℕ) ^ k ≡ 3 [MOD 59] :=
    modEq_class (p := 59) (o := 58) (t := 50) (c := 3) (by decide) (by decide) hk
  have hd : (59 : ℕ) ∣ 2 ^ k - 3 := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heq : 2 ^ k - 3 = 59 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 62 := by omega
  have hq : (31 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (31 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 36 (mod 60)` is excluded: `61 ∣ 2^k + 3` there, and `2^k = 58` is divisible by `29`. -/
theorem not_kill_p_61_36 {k : ℕ} (hk : k % 60 = 36) (hp : (2 ^ k + 3).Prime) : False := by
  have hm : (2:ℕ) ^ k ≡ 58 [MOD 61] :=
    modEq_class (p := 61) (o := 60) (t := 36) (c := 58) (by decide) (by decide) hk
  have h0 : (2:ℕ) ^ k + 3 ≡ 0 [MOD 61] :=
    (hm.add_right 3).trans (by norm_num : (61:ℕ) ≡ 0 [MOD 61])
  have hd : (61 : ℕ) ∣ 2 ^ k + 3 := Nat.modEq_zero_iff_dvd.mp h0
  have heq : 2 ^ k + 3 = 61 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 58 := by omega
  have hq : (29 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (29 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 16 (mod 35)` is excluded: `71 ∣ 2^k − 3` there, and `2^k = 74` is divisible by `37`. -/
theorem not_kill_m_71_16 {k : ℕ} (hk : k % 35 = 16) (hp : (2 ^ k - 3).Prime) : False := by
  have h3 : 3 ≤ 2 ^ k := by
    have := hp.two_le
    omega
  have hm : (2:ℕ) ^ k ≡ 3 [MOD 71] :=
    modEq_class (p := 71) (o := 35) (t := 16) (c := 3) (by decide) (by decide) hk
  have hd : (71 : ℕ) ∣ 2 ^ k - 3 := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heq : 2 ^ k - 3 = 71 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 74 := by omega
  have hq : (37 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (37 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 72 (mod 82)` is excluded: `83 ∣ 2^k − 3` there, and `2^k = 86` is divisible by `43`. -/
theorem not_kill_m_83_72 {k : ℕ} (hk : k % 82 = 72) (hp : (2 ^ k - 3).Prime) : False := by
  have h3 : 3 ≤ 2 ^ k := by
    have := hp.two_le
    omega
  have hm : (2:ℕ) ^ k ≡ 3 [MOD 83] :=
    modEq_class (p := 83) (o := 82) (t := 72) (c := 3) (by decide) (by decide) hk
  have hd : (83 : ℕ) ∣ 2 ^ k - 3 := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heq : 2 ^ k - 3 = 83 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 86 := by omega
  have hq : (43 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (43 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 9 (mod 51)` is excluded: `103 ∣ 2^k + 3` there, and `2^k = 100` is divisible by `5`. -/
theorem not_kill_p_103_9 {k : ℕ} (hk : k % 51 = 9) (hp : (2 ^ k + 3).Prime) : False := by
  have hm : (2:ℕ) ^ k ≡ 100 [MOD 103] :=
    modEq_class (p := 103) (o := 51) (t := 9) (c := 100) (by decide) (by decide) hk
  have h0 : (2:ℕ) ^ k + 3 ≡ 0 [MOD 103] :=
    (hm.add_right 3).trans (by norm_num : (103:ℕ) ≡ 0 [MOD 103])
  have hd : (103 : ℕ) ∣ 2 ^ k + 3 := Nat.modEq_zero_iff_dvd.mp h0
  have heq : 2 ^ k + 3 = 103 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 100 := by omega
  have hq : (5 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (5 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 70 (mod 106)` is excluded: `107 ∣ 2^k − 3` there, and `2^k = 110` is divisible by `5`. -/
theorem not_kill_m_107_70 {k : ℕ} (hk : k % 106 = 70) (hp : (2 ^ k - 3).Prime) : False := by
  have h3 : 3 ≤ 2 ^ k := by
    have := hp.two_le
    omega
  have hm : (2:ℕ) ^ k ≡ 3 [MOD 107] :=
    modEq_class (p := 107) (o := 106) (t := 70) (c := 3) (by decide) (by decide) hk
  have hd : (107 : ℕ) ∣ 2 ^ k - 3 := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heq : 2 ^ k - 3 = 107 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 110 := by omega
  have hq : (5 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (5 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 72 (mod 130)` is excluded: `131 ∣ 2^k − 3` there, and `2^k = 134` is divisible by `67`. -/
theorem not_kill_m_131_72 {k : ℕ} (hk : k % 130 = 72) (hp : (2 ^ k - 3).Prime) : False := by
  have h3 : 3 ≤ 2 ^ k := by
    have := hp.two_le
    omega
  have hm : (2:ℕ) ^ k ≡ 3 [MOD 131] :=
    modEq_class (p := 131) (o := 130) (t := 72) (c := 3) (by decide) (by decide) hk
  have hd : (131 : ℕ) ∣ 2 ^ k - 3 := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heq : 2 ^ k - 3 = 131 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 134 := by omega
  have hq : (67 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (67 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 48 (mod 83)` is excluded: `167 ∣ 2^k − 3` there, and `2^k = 170` is divisible by `5`. -/
theorem not_kill_m_167_48 {k : ℕ} (hk : k % 83 = 48) (hp : (2 ^ k - 3).Prime) : False := by
  have h3 : 3 ≤ 2 ^ k := by
    have := hp.two_le
    omega
  have hm : (2:ℕ) ^ k ≡ 3 [MOD 167] :=
    modEq_class (p := 167) (o := 83) (t := 48) (c := 3) (by decide) (by decide) hk
  have hd : (167 : ℕ) ∣ 2 ^ k - 3 := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heq : 2 ^ k - 3 = 167 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 170 := by omega
  have hq : (5 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (5 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 108 (mod 178)` is excluded: `179 ∣ 2^k − 3` there, and `2^k = 182` is divisible by `7`. -/
theorem not_kill_m_179_108 {k : ℕ} (hk : k % 178 = 108) (hp : (2 ^ k - 3).Prime) : False := by
  have h3 : 3 ≤ 2 ^ k := by
    have := hp.two_le
    omega
  have hm : (2:ℕ) ^ k ≡ 3 [MOD 179] :=
    modEq_class (p := 179) (o := 178) (t := 108) (c := 3) (by decide) (by decide) hk
  have hd : (179 : ℕ) ∣ 2 ^ k - 3 := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heq : 2 ^ k - 3 = 179 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 182 := by omega
  have hq : (7 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (7 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 89 (mod 95)` is excluded: `191 ∣ 2^k − 3` there, and `2^k = 194` is divisible by `97`. -/
theorem not_kill_m_191_89 {k : ℕ} (hk : k % 95 = 89) (hp : (2 ^ k - 3).Prime) : False := by
  have h3 : 3 ≤ 2 ^ k := by
    have := hp.two_le
    omega
  have hm : (2:ℕ) ^ k ≡ 3 [MOD 191] :=
    modEq_class (p := 191) (o := 95) (t := 89) (c := 3) (by decide) (by decide) hk
  have hd : (191 : ℕ) ∣ 2 ^ k - 3 := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heq : 2 ^ k - 3 = 191 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 194 := by omega
  have hq : (97 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (97 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 42 (mod 96)` is excluded: `193 ∣ 2^k − 3` there, and `2^k = 196` is divisible by `7`. -/
theorem not_kill_m_193_42 {k : ℕ} (hk : k % 96 = 42) (hp : (2 ^ k - 3).Prime) : False := by
  have h3 : 3 ≤ 2 ^ k := by
    have := hp.two_le
    omega
  have hm : (2:ℕ) ^ k ≡ 3 [MOD 193] :=
    modEq_class (p := 193) (o := 96) (t := 42) (c := 3) (by decide) (by decide) hk
  have hd : (193 : ℕ) ∣ 2 ^ k - 3 := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heq : 2 ^ k - 3 = 193 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 196 := by omega
  have hq : (7 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (7 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 90 (mod 96)` is excluded: `193 ∣ 2^k + 3` there, and `2^k = 190` is divisible by `5`. -/
theorem not_kill_p_193_90 {k : ℕ} (hk : k % 96 = 90) (hp : (2 ^ k + 3).Prime) : False := by
  have hm : (2:ℕ) ^ k ≡ 190 [MOD 193] :=
    modEq_class (p := 193) (o := 96) (t := 90) (c := 190) (by decide) (by decide) hk
  have h0 : (2:ℕ) ^ k + 3 ≡ 0 [MOD 193] :=
    (hm.add_right 3).trans (by norm_num : (193:ℕ) ≡ 0 [MOD 193])
  have hd : (193 : ℕ) ∣ 2 ^ k + 3 := Nat.modEq_zero_iff_dvd.mp h0
  have heq : 2 ^ k + 3 = 193 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 190 := by omega
  have hq : (5 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (5 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 46 (mod 226)` is excluded: `227 ∣ 2^k − 3` there, and `2^k = 230` is divisible by `5`. -/
theorem not_kill_m_227_46 {k : ℕ} (hk : k % 226 = 46) (hp : (2 ^ k - 3).Prime) : False := by
  have h3 : 3 ≤ 2 ^ k := by
    have := hp.two_le
    omega
  have hm : (2:ℕ) ^ k ≡ 3 [MOD 227] :=
    modEq_class (p := 227) (o := 226) (t := 46) (c := 3) (by decide) (by decide) hk
  have hd : (227 : ℕ) ∣ 2 ^ k - 3 := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heq : 2 ^ k - 3 = 227 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 230 := by omega
  have hq : (5 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (5 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 48 (mod 119)` is excluded: `239 ∣ 2^k − 3` there, and `2^k = 242` is divisible by `11`. -/
theorem not_kill_m_239_48 {k : ℕ} (hk : k % 119 = 48) (hp : (2 ^ k - 3).Prime) : False := by
  have h3 : 3 ≤ 2 ^ k := by
    have := hp.two_le
    omega
  have hm : (2:ℕ) ^ k ≡ 3 [MOD 239] :=
    modEq_class (p := 239) (o := 119) (t := 48) (c := 3) (by decide) (by decide) hk
  have hd : (239 : ℕ) ∣ 2 ^ k - 3 := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heq : 2 ^ k - 3 = 239 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 242 := by omega
  have hq : (11 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (11 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 83 (mod 131)` is excluded: `263 ∣ 2^k − 3` there, and `2^k = 266` is divisible by `7`. -/
theorem not_kill_m_263_83 {k : ℕ} (hk : k % 131 = 83) (hp : (2 ^ k - 3).Prime) : False := by
  have h3 : 3 ≤ 2 ^ k := by
    have := hp.two_le
    omega
  have hm : (2:ℕ) ^ k ≡ 3 [MOD 263] :=
    modEq_class (p := 263) (o := 131) (t := 83) (c := 3) (by decide) (by decide) hk
  have hd : (263 : ℕ) ∣ 2 ^ k - 3 := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heq : 2 ^ k - 3 = 263 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 266 := by omega
  have hq : (7 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (7 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 63 (mod 135)` is excluded: `271 ∣ 2^k + 3` there, and `2^k = 268` is divisible by `67`. -/
theorem not_kill_p_271_63 {k : ℕ} (hk : k % 135 = 63) (hp : (2 ^ k + 3).Prime) : False := by
  have hm : (2:ℕ) ^ k ≡ 268 [MOD 271] :=
    modEq_class (p := 271) (o := 135) (t := 63) (c := 268) (by decide) (by decide) hk
  have h0 : (2:ℕ) ^ k + 3 ≡ 0 [MOD 271] :=
    (hm.add_right 3).trans (by norm_num : (271:ℕ) ≡ 0 [MOD 271])
  have hd : (271 : ℕ) ∣ 2 ^ k + 3 := Nat.modEq_zero_iff_dvd.mp h0
  have heq : 2 ^ k + 3 = 271 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 268 := by omega
  have hq : (67 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (67 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 42 (mod 102)` is excluded: `307 ∣ 2^k + 3` there, and `2^k = 304` is divisible by `19`. -/
theorem not_kill_p_307_42 {k : ℕ} (hk : k % 102 = 42) (hp : (2 ^ k + 3).Prime) : False := by
  have hm : (2:ℕ) ^ k ≡ 304 [MOD 307] :=
    modEq_class (p := 307) (o := 102) (t := 42) (c := 304) (by decide) (by decide) hk
  have h0 : (2:ℕ) ^ k + 3 ≡ 0 [MOD 307] :=
    (hm.add_right 3).trans (by norm_num : (307:ℕ) ≡ 0 [MOD 307])
  have hd : (307 : ℕ) ∣ 2 ^ k + 3 := Nat.modEq_zero_iff_dvd.mp h0
  have heq : 2 ^ k + 3 = 307 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 304 := by omega
  have hq : (19 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (19 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 92 (mod 155)` is excluded: `311 ∣ 2^k − 3` there, and `2^k = 314` is divisible by `157`. -/
theorem not_kill_m_311_92 {k : ℕ} (hk : k % 155 = 92) (hp : (2 ^ k - 3).Prime) : False := by
  have h3 : 3 ≤ 2 ^ k := by
    have := hp.two_le
    omega
  have hm : (2:ℕ) ^ k ≡ 3 [MOD 311] :=
    modEq_class (p := 311) (o := 155) (t := 92) (c := 3) (by decide) (by decide) hk
  have hd : (311 : ℕ) ∣ 2 ^ k - 3 := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heq : 2 ^ k - 3 = 311 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 314 := by omega
  have hq : (157 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (157 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 152 (mod 346)` is excluded: `347 ∣ 2^k − 3` there, and `2^k = 350` is divisible by `5`. -/
theorem not_kill_m_347_152 {k : ℕ} (hk : k % 346 = 152) (hp : (2 ^ k - 3).Prime) : False := by
  have h3 : 3 ≤ 2 ^ k := by
    have := hp.two_le
    omega
  have hm : (2:ℕ) ^ k ≡ 3 [MOD 347] :=
    modEq_class (p := 347) (o := 346) (t := 152) (c := 3) (by decide) (by decide) hk
  have hd : (347 : ℕ) ∣ 2 ^ k - 3 := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heq : 2 ^ k - 3 = 347 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 350 := by omega
  have hq : (5 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (5 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 69 (mod 179)` is excluded: `359 ∣ 2^k − 3` there, and `2^k = 362` is divisible by `181`. -/
theorem not_kill_m_359_69 {k : ℕ} (hk : k % 179 = 69) (hp : (2 ^ k - 3).Prime) : False := by
  have h3 : 3 ≤ 2 ^ k := by
    have := hp.two_le
    omega
  have hm : (2:ℕ) ^ k ≡ 3 [MOD 359] :=
    modEq_class (p := 359) (o := 179) (t := 69) (c := 3) (by decide) (by decide) hk
  have hd : (359 : ℕ) ∣ 2 ^ k - 3 := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heq : 2 ^ k - 3 = 359 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 362 := by omega
  have hq : (181 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (181 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 135 (mod 183)` is excluded: `367 ∣ 2^k + 3` there, and `2^k = 364` is divisible by `7`. -/
theorem not_kill_p_367_135 {k : ℕ} (hk : k % 183 = 135) (hp : (2 ^ k + 3).Prime) : False := by
  have hm : (2:ℕ) ^ k ≡ 364 [MOD 367] :=
    modEq_class (p := 367) (o := 183) (t := 135) (c := 364) (by decide) (by decide) hk
  have h0 : (2:ℕ) ^ k + 3 ≡ 0 [MOD 367] :=
    (hm.add_right 3).trans (by norm_num : (367:ℕ) ≡ 0 [MOD 367])
  have hd : (367 : ℕ) ∣ 2 ^ k + 3 := Nat.modEq_zero_iff_dvd.mp h0
  have heq : 2 ^ k + 3 = 367 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 364 := by omega
  have hq : (7 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (7 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 184 (mod 191)` is excluded: `383 ∣ 2^k − 3` there, and `2^k = 386` is divisible by `193`. -/
theorem not_kill_m_383_184 {k : ℕ} (hk : k % 191 = 184) (hp : (2 ^ k - 3).Prime) : False := by
  have h3 : 3 ≤ 2 ^ k := by
    have := hp.two_le
    omega
  have hm : (2:ℕ) ^ k ≡ 3 [MOD 383] :=
    modEq_class (p := 383) (o := 191) (t := 184) (c := 3) (by decide) (by decide) hk
  have hd : (383 : ℕ) ∣ 2 ^ k - 3 := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heq : 2 ^ k - 3 = 383 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 386 := by omega
  have hq : (193 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (193 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 13 (mod 43)` is excluded: `431 ∣ 2^k − 3` there, and `2^k = 434` is divisible by `7`. -/
theorem not_kill_m_431_13 {k : ℕ} (hk : k % 43 = 13) (hp : (2 ^ k - 3).Prime) : False := by
  have h3 : 3 ≤ 2 ^ k := by
    have := hp.two_le
    omega
  have hm : (2:ℕ) ^ k ≡ 3 [MOD 431] :=
    modEq_class (p := 431) (o := 43) (t := 13) (c := 3) (by decide) (by decide) hk
  have hd : (431 : ℕ) ∣ 2 ^ k - 3 := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heq : 2 ^ k - 3 = 431 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 434 := by omega
  have hq : (7 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (7 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 63 (mod 73)` is excluded: `439 ∣ 2^k + 3` there, and `2^k = 436` is divisible by `109`. -/
theorem not_kill_p_439_63 {k : ℕ} (hk : k % 73 = 63) (hp : (2 ^ k + 3).Prime) : False := by
  have hm : (2:ℕ) ^ k ≡ 436 [MOD 439] :=
    modEq_class (p := 439) (o := 73) (t := 63) (c := 436) (by decide) (by decide) hk
  have h0 : (2:ℕ) ^ k + 3 ≡ 0 [MOD 439] :=
    (hm.add_right 3).trans (by norm_num : (439:ℕ) ≡ 0 [MOD 439])
  have hd : (439 : ℕ) ∣ 2 ^ k + 3 := Nat.modEq_zero_iff_dvd.mp h0
  have heq : 2 ^ k + 3 = 439 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 436 := by omega
  have hq : (109 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (109 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 25 (mod 239)` is excluded: `479 ∣ 2^k − 3` there, and `2^k = 482` is divisible by `241`. -/
theorem not_kill_m_479_25 {k : ℕ} (hk : k % 239 = 25) (hp : (2 ^ k - 3).Prime) : False := by
  have h3 : 3 ≤ 2 ^ k := by
    have := hp.two_le
    omega
  have hm : (2:ℕ) ^ k ≡ 3 [MOD 479] :=
    modEq_class (p := 479) (o := 239) (t := 25) (c := 3) (by decide) (by decide) hk
  have hd : (479 : ℕ) ∣ 2 ^ k - 3 := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heq : 2 ^ k - 3 = 479 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 482 := by omega
  have hq : (241 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (241 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 68 (mod 166)` is excluded: `499 ∣ 2^k + 3` there, and `2^k = 496` is divisible by `31`. -/
theorem not_kill_p_499_68 {k : ℕ} (hk : k % 166 = 68) (hp : (2 ^ k + 3).Prime) : False := by
  have hm : (2:ℕ) ^ k ≡ 496 [MOD 499] :=
    modEq_class (p := 499) (o := 166) (t := 68) (c := 496) (by decide) (by decide) hk
  have h0 : (2:ℕ) ^ k + 3 ≡ 0 [MOD 499] :=
    (hm.add_right 3).trans (by norm_num : (499:ℕ) ≡ 0 [MOD 499])
  have hd : (499 : ℕ) ∣ 2 ^ k + 3 := Nat.modEq_zero_iff_dvd.mp h0
  have heq : 2 ^ k + 3 = 499 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 496 := by omega
  have hq : (31 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (31 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 130 (mod 251)` is excluded: `503 ∣ 2^k − 3` there, and `2^k = 506` is divisible by `11`. -/
theorem not_kill_m_503_130 {k : ℕ} (hk : k % 251 = 130) (hp : (2 ^ k - 3).Prime) : False := by
  have h3 : 3 ≤ 2 ^ k := by
    have := hp.two_le
    omega
  have hm : (2:ℕ) ^ k ≡ 3 [MOD 503] :=
    modEq_class (p := 503) (o := 251) (t := 130) (c := 3) (by decide) (by decide) hk
  have hd : (503 : ℕ) ∣ 2 ^ k - 3 := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heq : 2 ^ k - 3 = 503 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 506 := by omega
  have hq : (11 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (11 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 175 (mod 299)` is excluded: `599 ∣ 2^k − 3` there, and `2^k = 602` is divisible by `7`. -/
theorem not_kill_m_599_175 {k : ℕ} (hk : k % 299 = 175) (hp : (2 ^ k - 3).Prime) : False := by
  have h3 : 3 ≤ 2 ^ k := by
    have := hp.two_le
    omega
  have hm : (2:ℕ) ^ k ≡ 3 [MOD 599] :=
    modEq_class (p := 599) (o := 299) (t := 175) (c := 3) (by decide) (by decide) hk
  have hd : (599 : ℕ) ∣ 2 ^ k - 3 := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heq : 2 ^ k - 3 = 599 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 602 := by omega
  have hq : (7 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (7 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 68 (mod 214)` is excluded: `643 ∣ 2^k + 3` there, and `2^k = 640` is divisible by `5`. -/
theorem not_kill_p_643_68 {k : ℕ} (hk : k % 214 = 68) (hp : (2 ^ k + 3).Prime) : False := by
  have hm : (2:ℕ) ^ k ≡ 640 [MOD 643] :=
    modEq_class (p := 643) (o := 214) (t := 68) (c := 640) (by decide) (by decide) hk
  have h0 : (2:ℕ) ^ k + 3 ≡ 0 [MOD 643] :=
    (hm.add_right 3).trans (by norm_num : (643:ℕ) ≡ 0 [MOD 643])
  have hd : (643 : ℕ) ∣ 2 ^ k + 3 := Nat.modEq_zero_iff_dvd.mp h0
  have heq : 2 ^ k + 3 = 643 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 640 := by omega
  have hq : (5 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (5 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 80 (mod 323)` is excluded: `647 ∣ 2^k − 3` there, and `2^k = 650` is divisible by `5`. -/
theorem not_kill_m_647_80 {k : ℕ} (hk : k % 323 = 80) (hp : (2 ^ k - 3).Prime) : False := by
  have h3 : 3 ≤ 2 ^ k := by
    have := hp.two_le
    omega
  have hm : (2:ℕ) ^ k ≡ 3 [MOD 647] :=
    modEq_class (p := 647) (o := 323) (t := 80) (c := 3) (by decide) (by decide) hk
  have hd : (647 : ℕ) ∣ 2 ^ k - 3 := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heq : 2 ^ k - 3 = 647 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 650 := by omega
  have hq : (5 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (5 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 224 (mod 359)` is excluded: `719 ∣ 2^k − 3` there, and `2^k = 722` is divisible by `19`. -/
theorem not_kill_m_719_224 {k : ℕ} (hk : k % 359 = 224) (hp : (2 ^ k - 3).Prime) : False := by
  have h3 : 3 ≤ 2 ^ k := by
    have := hp.two_le
    omega
  have hm : (2:ℕ) ^ k ≡ 3 [MOD 719] :=
    modEq_class (p := 719) (o := 359) (t := 224) (c := 3) (by decide) (by decide) hk
  have hd : (719 : ℕ) ∣ 2 ^ k - 3 := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heq : 2 ^ k - 3 = 719 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 722 := by omega
  have hq : (19 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (19 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 101 (mod 121)` is excluded: `727 ∣ 2^k + 3` there, and `2^k = 724` is divisible by `181`. -/
theorem not_kill_p_727_101 {k : ℕ} (hk : k % 121 = 101) (hp : (2 ^ k + 3).Prime) : False := by
  have hm : (2:ℕ) ^ k ≡ 724 [MOD 727] :=
    modEq_class (p := 727) (o := 121) (t := 101) (c := 724) (by decide) (by decide) hk
  have h0 : (2:ℕ) ^ k + 3 ≡ 0 [MOD 727] :=
    (hm.add_right 3).trans (by norm_num : (727:ℕ) ≡ 0 [MOD 727])
  have hd : (727 : ℕ) ∣ 2 ^ k + 3 := Nat.modEq_zero_iff_dvd.mp h0
  have heq : 2 ^ k + 3 = 727 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 724 := by omega
  have hq : (181 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (181 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 110 (mod 371)` is excluded: `743 ∣ 2^k − 3` there, and `2^k = 746` is divisible by `373`. -/
theorem not_kill_m_743_110 {k : ℕ} (hk : k % 371 = 110) (hp : (2 ^ k - 3).Prime) : False := by
  have h3 : 3 ≤ 2 ^ k := by
    have := hp.two_le
    omega
  have hm : (2:ℕ) ^ k ≡ 3 [MOD 743] :=
    modEq_class (p := 743) (o := 371) (t := 110) (c := 3) (by decide) (by decide) hk
  have hd : (743 : ℕ) ∣ 2 ^ k - 3 := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heq : 2 ^ k - 3 = 743 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 746 := by omega
  have hq : (373 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (373 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 114 (mod 332)` is excluded: `997 ∣ 2^k − 3` there, and `2^k = 1000` is divisible by `5`. -/
theorem not_kill_m_997_114 {k : ℕ} (hk : k % 332 = 114) (hp : (2 ^ k - 3).Prime) : False := by
  have h3 : 3 ≤ 2 ^ k := by
    have := hp.two_le
    omega
  have hm : (2:ℕ) ^ k ≡ 3 [MOD 997] :=
    modEq_class (p := 997) (o := 332) (t := 114) (c := 3) (by decide) (by decide) hk
  have hd : (997 : ℕ) ∣ 2 ^ k - 3 := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heq : 2 ^ k - 3 = 997 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 1000 := by omega
  have hq : (5 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (5 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 280 (mod 332)` is excluded: `997 ∣ 2^k + 3` there, and `2^k = 994` is divisible by `7`. -/
theorem not_kill_p_997_280 {k : ℕ} (hk : k % 332 = 280) (hp : (2 ^ k + 3).Prime) : False := by
  have hm : (2:ℕ) ^ k ≡ 994 [MOD 997] :=
    modEq_class (p := 997) (o := 332) (t := 280) (c := 994) (by decide) (by decide) hk
  have h0 : (2:ℕ) ^ k + 3 ≡ 0 [MOD 997] :=
    (hm.add_right 3).trans (by norm_num : (997:ℕ) ≡ 0 [MOD 997])
  have hd : (997 : ℕ) ∣ 2 ^ k + 3 := Nat.modEq_zero_iff_dvd.mp h0
  have heq : 2 ^ k + 3 = 997 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 994 := by omega
  have hq : (7 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (7 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 180 (mod 340)` is excluded: `1021 ∣ 2^k + 3` there, and `2^k = 1018` is divisible by `509`. -/
theorem not_kill_p_1021_180 {k : ℕ} (hk : k % 340 = 180) (hp : (2 ^ k + 3).Prime) : False := by
  have hm : (2:ℕ) ^ k ≡ 1018 [MOD 1021] :=
    modEq_class (p := 1021) (o := 340) (t := 180) (c := 1018) (by decide) (by decide) hk
  have h0 : (2:ℕ) ^ k + 3 ≡ 0 [MOD 1021] :=
    (hm.add_right 3).trans (by norm_num : (1021:ℕ) ≡ 0 [MOD 1021])
  have hd : (1021 : ℕ) ∣ 2 ^ k + 3 := Nat.modEq_zero_iff_dvd.mp h0
  have heq : 2 ^ k + 3 = 1021 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 1018 := by omega
  have hq : (509 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (509 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 260 (mod 364)` is excluded: `1093 ∣ 2^k − 3` there, and `2^k = 1096` is divisible by `137`. -/
theorem not_kill_m_1093_260 {k : ℕ} (hk : k % 364 = 260) (hp : (2 ^ k - 3).Prime) : False := by
  have h3 : 3 ≤ 2 ^ k := by
    have := hp.two_le
    omega
  have hm : (2:ℕ) ^ k ≡ 3 [MOD 1093] :=
    modEq_class (p := 1093) (o := 364) (t := 260) (c := 3) (by decide) (by decide) hk
  have hd : (1093 : ℕ) ∣ 2 ^ k - 3 := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heq : 2 ^ k - 3 = 1093 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 1096 := by omega
  have hq : (137 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (137 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 78 (mod 364)` is excluded: `1093 ∣ 2^k + 3` there, and `2^k = 1090` is divisible by `5`. -/
theorem not_kill_p_1093_78 {k : ℕ} (hk : k % 364 = 78) (hp : (2 ^ k + 3).Prime) : False := by
  have hm : (2:ℕ) ^ k ≡ 1090 [MOD 1093] :=
    modEq_class (p := 1093) (o := 364) (t := 78) (c := 1090) (by decide) (by decide) hk
  have h0 : (2:ℕ) ^ k + 3 ≡ 0 [MOD 1093] :=
    (hm.add_right 3).trans (by norm_num : (1093:ℕ) ≡ 0 [MOD 1093])
  have hd : (1093 : ℕ) ∣ 2 ^ k + 3 := Nat.modEq_zero_iff_dvd.mp h0
  have heq : 2 ^ k + 3 = 1093 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 1090 := by omega
  have hq : (5 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (5 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 206 (mod 233)` is excluded: `1399 ∣ 2^k + 3` there, and `2^k = 1396` is divisible by `349`. -/
theorem not_kill_p_1399_206 {k : ℕ} (hk : k % 233 = 206) (hp : (2 ^ k + 3).Prime) : False := by
  have hm : (2:ℕ) ^ k ≡ 1396 [MOD 1399] :=
    modEq_class (p := 1399) (o := 233) (t := 206) (c := 1396) (by decide) (by decide) hk
  have h0 : (2:ℕ) ^ k + 3 ≡ 0 [MOD 1399] :=
    (hm.add_right 3).trans (by norm_num : (1399:ℕ) ≡ 0 [MOD 1399])
  have hd : (1399 : ℕ) ∣ 2 ^ k + 3 := Nat.modEq_zero_iff_dvd.mp h0
  have heq : 2 ^ k + 3 = 1399 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 1396 := by omega
  have hq : (349 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (349 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 232 (mod 397)` is excluded: `2383 ∣ 2^k + 3` there, and `2^k = 2380` is divisible by `5`. -/
theorem not_kill_p_2383_232 {k : ℕ} (hk : k % 397 = 232) (hp : (2 ^ k + 3).Prime) : False := by
  have hm : (2:ℕ) ^ k ≡ 2380 [MOD 2383] :=
    modEq_class (p := 2383) (o := 397) (t := 232) (c := 2380) (by decide) (by decide) hk
  have h0 : (2:ℕ) ^ k + 3 ≡ 0 [MOD 2383] :=
    (hm.add_right 3).trans (by norm_num : (2383:ℕ) ≡ 0 [MOD 2383])
  have hd : (2383 : ℕ) ∣ 2 ^ k + 3 := Nat.modEq_zero_iff_dvd.mp h0
  have heq : 2 ^ k + 3 = 2383 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 2380 := by omega
  have hq : (5 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (5 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 27 (mod 169)` is excluded: `4057 ∣ 2^k + 3` there, and `2^k = 4054` is divisible by `2027`. -/
theorem not_kill_p_4057_27 {k : ℕ} (hk : k % 169 = 27) (hp : (2 ^ k + 3).Prime) : False := by
  have hm : (2:ℕ) ^ k ≡ 4054 [MOD 4057] :=
    modEq_class (p := 4057) (o := 169) (t := 27) (c := 4054) (by decide) (by decide) hk
  have h0 : (2:ℕ) ^ k + 3 ≡ 0 [MOD 4057] :=
    (hm.add_right 3).trans (by norm_num : (4057:ℕ) ≡ 0 [MOD 4057])
  have hd : (4057 : ℕ) ∣ 2 ^ k + 3 := Nat.modEq_zero_iff_dvd.mp h0
  have heq : 2 ^ k + 3 = 4057 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 4054 := by omega
  have hq : (2027 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (2027 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 15 (mod 117)` is excluded: `6553 ∣ 2^k − 3` there, and `2^k = 6556` is divisible by `11`. -/
theorem not_kill_m_6553_15 {k : ℕ} (hk : k % 117 = 15) (hp : (2 ^ k - 3).Prime) : False := by
  have h3 : 3 ≤ 2 ^ k := by
    have := hp.two_le
    omega
  have hm : (2:ℕ) ^ k ≡ 3 [MOD 6553] :=
    modEq_class (p := 6553) (o := 117) (t := 15) (c := 3) (by decide) (by decide) hk
  have hd : (6553 : ℕ) ∣ 2 ^ k - 3 := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heq : 2 ^ k - 3 = 6553 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 6556 := by omega
  have hq : (11 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (11 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 362 (mod 386)` is excluded: `6563 ∣ 2^k − 3` there, and `2^k = 6566` is divisible by `7`. -/
theorem not_kill_m_6563_362 {k : ℕ} (hk : k % 386 = 362) (hp : (2 ^ k - 3).Prime) : False := by
  have h3 : 3 ≤ 2 ^ k := by
    have := hp.two_le
    omega
  have hm : (2:ℕ) ^ k ≡ 3 [MOD 6563] :=
    modEq_class (p := 6563) (o := 386) (t := 362) (c := 3) (by decide) (by decide) hk
  have hd : (6563 : ℕ) ∣ 2 ^ k - 3 := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heq : 2 ^ k - 3 = 6563 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 6566 := by omega
  have hq : (7 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (7 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2
/-! ### 3. The residual -/

/-- **Residual, `k ≡ 0 (mod 12)`**: the offset-3 branch after all class exclusions. -/
def H1 : Prop :=
  {k : ℕ | k % 12 = 0 ∧ k % 60 ≠ 6 ∧ k % 60 ≠ 36 ∧
    k % 10 ≠ 8 ∧
    k % 11 ≠ 8 ∧
    k % 23 ≠ 19 ∧
    k % 58 ≠ 50 ∧
    k % 60 ≠ 36 ∧
    k % 35 ≠ 16 ∧
    k % 82 ≠ 72 ∧
    k % 51 ≠ 9 ∧
    k % 106 ≠ 70 ∧
    k % 130 ≠ 72 ∧
    k % 83 ≠ 48 ∧
    k % 178 ≠ 108 ∧
    k % 95 ≠ 89 ∧
    k % 96 ≠ 42 ∧
    k % 96 ≠ 90 ∧
    k % 226 ≠ 46 ∧
    k % 119 ≠ 48 ∧
    k % 131 ≠ 83 ∧
    k % 135 ≠ 63 ∧
    k % 102 ≠ 42 ∧
    k % 155 ≠ 92 ∧
    k % 346 ≠ 152 ∧
    k % 179 ≠ 69 ∧
    k % 183 ≠ 135 ∧
    k % 191 ≠ 184 ∧
    k % 43 ≠ 13 ∧
    k % 73 ≠ 63 ∧
    k % 239 ≠ 25 ∧
    k % 166 ≠ 68 ∧
    k % 251 ≠ 130 ∧
    k % 299 ≠ 175 ∧
    k % 214 ≠ 68 ∧
    k % 323 ≠ 80 ∧
    k % 359 ≠ 224 ∧
    k % 121 ≠ 101 ∧
    k % 371 ≠ 110 ∧
    k % 332 ≠ 114 ∧
    k % 332 ≠ 280 ∧
    k % 340 ≠ 180 ∧
    k % 364 ≠ 260 ∧
    k % 364 ≠ 78 ∧
    k % 233 ≠ 206 ∧
    k % 397 ≠ 232 ∧
    k % 169 ≠ 27 ∧
    k % 117 ≠ 15 ∧
    k % 386 ≠ 362 ∧ (2 ^ k - 3).Prime ∧ (2 ^ k + 3).Prime}.Finite

/-- **Residual, `k ≡ 6 (mod 12)`**. -/
def H2 : Prop :=
  {k : ℕ | k % 12 = 6 ∧ k % 60 ≠ 6 ∧ k % 60 ≠ 36 ∧
    k % 10 ≠ 8 ∧
    k % 11 ≠ 8 ∧
    k % 23 ≠ 19 ∧
    k % 58 ≠ 50 ∧
    k % 60 ≠ 36 ∧
    k % 35 ≠ 16 ∧
    k % 82 ≠ 72 ∧
    k % 51 ≠ 9 ∧
    k % 106 ≠ 70 ∧
    k % 130 ≠ 72 ∧
    k % 83 ≠ 48 ∧
    k % 178 ≠ 108 ∧
    k % 95 ≠ 89 ∧
    k % 96 ≠ 42 ∧
    k % 96 ≠ 90 ∧
    k % 226 ≠ 46 ∧
    k % 119 ≠ 48 ∧
    k % 131 ≠ 83 ∧
    k % 135 ≠ 63 ∧
    k % 102 ≠ 42 ∧
    k % 155 ≠ 92 ∧
    k % 346 ≠ 152 ∧
    k % 179 ≠ 69 ∧
    k % 183 ≠ 135 ∧
    k % 191 ≠ 184 ∧
    k % 43 ≠ 13 ∧
    k % 73 ≠ 63 ∧
    k % 239 ≠ 25 ∧
    k % 166 ≠ 68 ∧
    k % 251 ≠ 130 ∧
    k % 299 ≠ 175 ∧
    k % 214 ≠ 68 ∧
    k % 323 ≠ 80 ∧
    k % 359 ≠ 224 ∧
    k % 121 ≠ 101 ∧
    k % 371 ≠ 110 ∧
    k % 332 ≠ 114 ∧
    k % 332 ≠ 280 ∧
    k % 340 ≠ 180 ∧
    k % 364 ≠ 260 ∧
    k % 364 ≠ 78 ∧
    k % 233 ≠ 206 ∧
    k % 397 ≠ 232 ∧
    k % 169 ≠ 27 ∧
    k % 117 ≠ 15 ∧
    k % 386 ≠ 362 ∧ (2 ^ k - 3).Prime ∧ (2 ^ k + 3).Prime}.Finite

/-- **The reduction**: the two residuals plus the singleton `{6}` give `oeis-a220951.R1.H2`. -/
theorem main : H1 → H2 → OMA.R_oeis_a220951_R1.H2 := by
  intro h1 h2
  have h6 : ({6} : Set ℕ).Finite := Set.finite_singleton 6
  refine (h6.union (h1.union h2)).subset ?_
  rintro k ⟨hmod, hp3, hpp3⟩
  have h6036 : k % 60 ≠ 36 := fun hc => not_kill_p_61_36 hc hpp3
  have h0 : k % 10 ≠ 8 := fun hc => not_kill_m_11_8 hc hp3
  have h1 : k % 11 ≠ 8 := fun hc => not_kill_m_23_8 hc hp3
  have h2 : k % 23 ≠ 19 := fun hc => not_kill_m_47_19 hc hp3
  have h3 : k % 58 ≠ 50 := fun hc => not_kill_m_59_50 hc hp3
  have h4 : k % 60 ≠ 36 := fun hc => not_kill_p_61_36 hc hpp3
  have h5 : k % 35 ≠ 16 := fun hc => not_kill_m_71_16 hc hp3
  have h6 : k % 82 ≠ 72 := fun hc => not_kill_m_83_72 hc hp3
  have h7 : k % 51 ≠ 9 := fun hc => not_kill_p_103_9 hc hpp3
  have h8 : k % 106 ≠ 70 := fun hc => not_kill_m_107_70 hc hp3
  have h9 : k % 130 ≠ 72 := fun hc => not_kill_m_131_72 hc hp3
  have h10 : k % 83 ≠ 48 := fun hc => not_kill_m_167_48 hc hp3
  have h11 : k % 178 ≠ 108 := fun hc => not_kill_m_179_108 hc hp3
  have h12 : k % 95 ≠ 89 := fun hc => not_kill_m_191_89 hc hp3
  have h13 : k % 96 ≠ 42 := fun hc => not_kill_m_193_42 hc hp3
  have h14 : k % 96 ≠ 90 := fun hc => not_kill_p_193_90 hc hpp3
  have h15 : k % 226 ≠ 46 := fun hc => not_kill_m_227_46 hc hp3
  have h16 : k % 119 ≠ 48 := fun hc => not_kill_m_239_48 hc hp3
  have h17 : k % 131 ≠ 83 := fun hc => not_kill_m_263_83 hc hp3
  have h18 : k % 135 ≠ 63 := fun hc => not_kill_p_271_63 hc hpp3
  have h19 : k % 102 ≠ 42 := fun hc => not_kill_p_307_42 hc hpp3
  have h20 : k % 155 ≠ 92 := fun hc => not_kill_m_311_92 hc hp3
  have h21 : k % 346 ≠ 152 := fun hc => not_kill_m_347_152 hc hp3
  have h22 : k % 179 ≠ 69 := fun hc => not_kill_m_359_69 hc hp3
  have h23 : k % 183 ≠ 135 := fun hc => not_kill_p_367_135 hc hpp3
  have h24 : k % 191 ≠ 184 := fun hc => not_kill_m_383_184 hc hp3
  have h25 : k % 43 ≠ 13 := fun hc => not_kill_m_431_13 hc hp3
  have h26 : k % 73 ≠ 63 := fun hc => not_kill_p_439_63 hc hpp3
  have h27 : k % 239 ≠ 25 := fun hc => not_kill_m_479_25 hc hp3
  have h28 : k % 166 ≠ 68 := fun hc => not_kill_p_499_68 hc hpp3
  have h29 : k % 251 ≠ 130 := fun hc => not_kill_m_503_130 hc hp3
  have h30 : k % 299 ≠ 175 := fun hc => not_kill_m_599_175 hc hp3
  have h31 : k % 214 ≠ 68 := fun hc => not_kill_p_643_68 hc hpp3
  have h32 : k % 323 ≠ 80 := fun hc => not_kill_m_647_80 hc hp3
  have h33 : k % 359 ≠ 224 := fun hc => not_kill_m_719_224 hc hp3
  have h34 : k % 121 ≠ 101 := fun hc => not_kill_p_727_101 hc hpp3
  have h35 : k % 371 ≠ 110 := fun hc => not_kill_m_743_110 hc hp3
  have h36 : k % 332 ≠ 114 := fun hc => not_kill_m_997_114 hc hp3
  have h37 : k % 332 ≠ 280 := fun hc => not_kill_p_997_280 hc hpp3
  have h38 : k % 340 ≠ 180 := fun hc => not_kill_p_1021_180 hc hpp3
  have h39 : k % 364 ≠ 260 := fun hc => not_kill_m_1093_260 hc hp3
  have h40 : k % 364 ≠ 78 := fun hc => not_kill_p_1093_78 hc hpp3
  have h41 : k % 233 ≠ 206 := fun hc => not_kill_p_1399_206 hc hpp3
  have h42 : k % 397 ≠ 232 := fun hc => not_kill_p_2383_232 hc hpp3
  have h43 : k % 169 ≠ 27 := fun hc => not_kill_p_4057_27 hc hpp3
  have h44 : k % 117 ≠ 15 := fun hc => not_kill_m_6553_15 hc hp3
  have h45 : k % 386 ≠ 362 := fun hc => not_kill_m_6563_362 hc hp3
  rcases hmod with h | h
  · have h6006 : k % 60 ≠ 6 := by
      rintro hc
      omega
    exact Or.inr (Or.inl ⟨h, h6006, h6036, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, hp3, hpp3⟩)
  · by_cases hk6 : k = 6
    · exact Or.inl (by simp [hk6])
    · have h6006 : k % 60 ≠ 6 := fun hc => sixtyone_six hc hk6 hp3
      exact Or.inr (Or.inr ⟨h, h6006, h6036, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, hp3, hpp3⟩)

end OMA.R_oeis_a220951_R1_H2_R3
