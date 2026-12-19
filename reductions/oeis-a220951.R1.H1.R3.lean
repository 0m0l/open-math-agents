import OMAReductions.R_oeis_a220951_R1

-- Reduction oeis-a220951.R1.H1.R3 of step oeis-a220951.R1.H1
-- Credit: @MBimrose

/-!
# An exhaustive residue-class shave of the offset-1 branch `oeis-a220951.R1.H1`

`reductions/oeis-a220951.R1.lean` leaves

`H1 = {k | (k % 12 = 5 ∨ k % 12 = 11) ∧ (2^k − 1).Prime ∧ (2^k + 5).Prime}.Finite`,

the offset-1 (Mersenne) branch of A220951. `oeis-a220951.R1.H1.R1` struck out `k ≡ 9 (mod 10)` and
`oeis-a220951.R1.H1.R2` struck out six more classes. This file pushes the same argument through
every prime in the range `ord_p(2) ≤ 400`, `p ≤ 100000`: **32 classes** of `k` are proved empty,
one for each prime `p` with `2^t ≡ −5 (mod p)` and `p − 5` not a power of two:

for such `p`, `p ∣ 2^k + 5` for every `k ≡ t (mod ord_p 2)`, so primality of `2^k + 5` would force
`2^k = p − 5`, which has an odd prime factor dividing a power of two — impossible.

The classes (`p`, `ord_p 2`, representative `t`, the impossible value of `2^k`):

* `p = 11`: `k ≡ 9 (mod 10)`, `2^k = 6` would be `3 · …`
* `p = 23`: `k ≡ 6 (mod 11)`, `2^k = 18` would be `3 · …`
* `p = 41`: `k ≡ 17 (mod 20)`, `2^k = 36` would be `3 · …`
* `p = 47`: `k ≡ 9 (mod 23)`, `2^k = 42` would be `3 · …`
* `p = 53`: `k ≡ 21 (mod 52)`, `2^k = 48` would be `3 · …`
* `p = 59`: `k ≡ 35 (mod 58)`, `2^k = 54` would be `3 · …`
* `p = 103`: `k ≡ 29 (mod 51)`, `2^k = 98` would be `7 · …`
* `p = 131`: `k ≡ 111 (mod 130)`, `2^k = 126` would be `3 · …`
* `p = 139`: `k ≡ 17 (mod 138)`, `2^k = 134` would be `67 · …`
* `p = 167`: `k ≡ 27 (mod 83)`, `2^k = 162` would be `3 · …`
* `p = 173`: `k ≡ 125 (mod 172)`, `2^k = 168` would be `3 · …`
* `p = 179`: `k ≡ 49 (mod 178)`, `2^k = 174` would be `3 · …`
* `p = 197`: `k ≡ 187 (mod 196)`, `2^k = 192` would be `3 · …`
* `p = 251`: `k ≡ 33 (mod 50)`, `2^k = 246` would be `3 · …`
* `p = 263`: `k ≡ 20 (mod 131)`, `2^k = 258` would be `3 · …`
* `p = 293`: `k ≡ 27 (mod 292)`, `2^k = 288` would be `3 · …`
* `p = 317`: `k ≡ 85 (mod 316)`, `2^k = 312` would be `3 · …`
* `p = 383`: `k ≡ 67 (mod 191)`, `2^k = 378` would be `3 · …`
* `p = 463`: `k ≡ 92 (mod 231)`, `2^k = 458` would be `229 · …`
* `p = 503`: `k ≡ 210 (mod 251)`, `2^k = 498` would be `3 · …`
* `p = 607`: `k ≡ 14 (mod 303)`, `2^k = 602` would be `7 · …`
* `p = 641`: `k ≡ 57 (mod 64)`, `2^k = 636` would be `3 · …`
* `p = 647`: `k ≡ 92 (mod 323)`, `2^k = 642` would be `3 · …`
* `p = 691`: `k ≡ 63 (mod 230)`, `2^k = 686` would be `7 · …`
* `p = 733`: `k ≡ 77 (mod 244)`, `2^k = 728` would be `7 · …`
* `p = 743`: `k ≡ 59 (mod 371)`, `2^k = 738` would be `3 · …`
* `p = 997`: `k ≡ 203 (mod 332)`, `2^k = 992` would be `31 · …`
* `p = 1423`: `k ≡ 62 (mod 237)`, `2^k = 1418` would be `709 · …`
* `p = 1601`: `k ≡ 97 (mod 400)`, `2^k = 1596` would be `3 · …`
* `p = 1721`: `k ≡ 101 (mod 215)`, `2^k = 1716` would be `3 · …`
* `p = 11161`: `k ≡ 133 (mod 310)`, `2^k = 11156` would be `2789 · …`
* `p = 25601`: `k ≡ 295 (mod 400)`, `2^k = 25596` would be `3 · …`

Residual, split by `k % 12`:

* H1: `k ≡ 5 (mod 12)` outside all 32 classes, with `2^k − 1`, `2^k + 5` prime — finitely many;
* H2: `k ≡ 11 (mod 12)` with the same conditions — finitely many.

Hence `main : H1 → H2 → oeis-a220951.R1.H1`. Everything below is machine-checked; what remains is the
Mersenne branch on the surviving classes. A positive density survives every finite family of
arithmetic progressions, so no further congruences can finish it.
-/

namespace OMA.R_oeis_a220951_R1_H1_R3

/-! ### 1. The engine -/

/-- If `2^o ≡ 1` and `2^t ≡ −5` mod `p`, then `p ∣ 2^k + 5` for every `k ≡ t (mod o)`. -/
theorem dvd_kill {p o t k : ℕ} (ho : (2:ℕ) ^ o ≡ 1 [MOD p]) (ht : (2:ℕ) ^ t + 5 ≡ 0 [MOD p])
    (hk : k % o = t) : p ∣ 2 ^ k + 5 := by
  obtain ⟨u, hu⟩ : ∃ u, k = t + o * u := ⟨k / o, by
    have := Nat.div_add_mod k o
    omega⟩
  rw [hu, pow_add, pow_mul]
  have h1 : ((2:ℕ) ^ o) ^ u ≡ 1 [MOD p] := by
    have := ho.pow u
    simpa using this
  have h2 : (2:ℕ) ^ t * ((2:ℕ) ^ o) ^ u ≡ 2 ^ t * 1 [MOD p] := h1.mul_left (2 ^ t)
  have h3 : (2:ℕ) ^ t * ((2:ℕ) ^ o) ^ u + 5 ≡ 0 [MOD p] :=
    (h2.add_right 5).trans (by simpa using ht)
  exact Nat.modEq_zero_iff_dvd.mp h3

/-! ### 2. The 32 exclusion classes -/

/-- `k ≡ 9 (mod 10)` is excluded: `11 ∣ 2^k + 5` there, and `2^k = 6` is divisible by `3`. -/
theorem not_kill_11 {k : ℕ} (hk : k % 10 = 9) (hp : (2 ^ k + 5).Prime) : False := by
  have hd : 11 ∣ 2 ^ k + 5 :=
    dvd_kill (p := 11) (o := 10) (t := 9) (by norm_num) (by norm_num) hk
  have heq : 2 ^ k + 5 = 11 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 6 := by omega
  have hq : (3 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 6 (mod 11)` is excluded: `23 ∣ 2^k + 5` there, and `2^k = 18` is divisible by `3`. -/
theorem not_kill_23 {k : ℕ} (hk : k % 11 = 6) (hp : (2 ^ k + 5).Prime) : False := by
  have hd : 23 ∣ 2 ^ k + 5 :=
    dvd_kill (p := 23) (o := 11) (t := 6) (by norm_num) (by norm_num) hk
  have heq : 2 ^ k + 5 = 23 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 18 := by omega
  have hq : (3 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 17 (mod 20)` is excluded: `41 ∣ 2^k + 5` there, and `2^k = 36` is divisible by `3`. -/
theorem not_kill_41 {k : ℕ} (hk : k % 20 = 17) (hp : (2 ^ k + 5).Prime) : False := by
  have hd : 41 ∣ 2 ^ k + 5 :=
    dvd_kill (p := 41) (o := 20) (t := 17) (by norm_num) (by norm_num) hk
  have heq : 2 ^ k + 5 = 41 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 36 := by omega
  have hq : (3 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 9 (mod 23)` is excluded: `47 ∣ 2^k + 5` there, and `2^k = 42` is divisible by `3`. -/
theorem not_kill_47 {k : ℕ} (hk : k % 23 = 9) (hp : (2 ^ k + 5).Prime) : False := by
  have hd : 47 ∣ 2 ^ k + 5 :=
    dvd_kill (p := 47) (o := 23) (t := 9) (by norm_num) (by norm_num) hk
  have heq : 2 ^ k + 5 = 47 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 42 := by omega
  have hq : (3 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 21 (mod 52)` is excluded: `53 ∣ 2^k + 5` there, and `2^k = 48` is divisible by `3`. -/
theorem not_kill_53 {k : ℕ} (hk : k % 52 = 21) (hp : (2 ^ k + 5).Prime) : False := by
  have hd : 53 ∣ 2 ^ k + 5 :=
    dvd_kill (p := 53) (o := 52) (t := 21) (by norm_num) (by norm_num) hk
  have heq : 2 ^ k + 5 = 53 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 48 := by omega
  have hq : (3 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 35 (mod 58)` is excluded: `59 ∣ 2^k + 5` there, and `2^k = 54` is divisible by `3`. -/
theorem not_kill_59 {k : ℕ} (hk : k % 58 = 35) (hp : (2 ^ k + 5).Prime) : False := by
  have hd : 59 ∣ 2 ^ k + 5 :=
    dvd_kill (p := 59) (o := 58) (t := 35) (by norm_num) (by norm_num) hk
  have heq : 2 ^ k + 5 = 59 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 54 := by omega
  have hq : (3 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 29 (mod 51)` is excluded: `103 ∣ 2^k + 5` there, and `2^k = 98` is divisible by `7`. -/
theorem not_kill_103 {k : ℕ} (hk : k % 51 = 29) (hp : (2 ^ k + 5).Prime) : False := by
  have hd : 103 ∣ 2 ^ k + 5 :=
    dvd_kill (p := 103) (o := 51) (t := 29) (by norm_num) (by norm_num) hk
  have heq : 2 ^ k + 5 = 103 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 98 := by omega
  have hq : (7 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (7 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 111 (mod 130)` is excluded: `131 ∣ 2^k + 5` there, and `2^k = 126` is divisible by `3`. -/
theorem not_kill_131 {k : ℕ} (hk : k % 130 = 111) (hp : (2 ^ k + 5).Prime) : False := by
  have hd : 131 ∣ 2 ^ k + 5 :=
    dvd_kill (p := 131) (o := 130) (t := 111) (by norm_num) (by norm_num) hk
  have heq : 2 ^ k + 5 = 131 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 126 := by omega
  have hq : (3 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 17 (mod 138)` is excluded: `139 ∣ 2^k + 5` there, and `2^k = 134` is divisible by `67`. -/
theorem not_kill_139 {k : ℕ} (hk : k % 138 = 17) (hp : (2 ^ k + 5).Prime) : False := by
  have hd : 139 ∣ 2 ^ k + 5 :=
    dvd_kill (p := 139) (o := 138) (t := 17) (by norm_num) (by norm_num) hk
  have heq : 2 ^ k + 5 = 139 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 134 := by omega
  have hq : (67 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (67 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 27 (mod 83)` is excluded: `167 ∣ 2^k + 5` there, and `2^k = 162` is divisible by `3`. -/
theorem not_kill_167 {k : ℕ} (hk : k % 83 = 27) (hp : (2 ^ k + 5).Prime) : False := by
  have hd : 167 ∣ 2 ^ k + 5 :=
    dvd_kill (p := 167) (o := 83) (t := 27) (by norm_num) (by norm_num) hk
  have heq : 2 ^ k + 5 = 167 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 162 := by omega
  have hq : (3 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 125 (mod 172)` is excluded: `173 ∣ 2^k + 5` there, and `2^k = 168` is divisible by `3`. -/
theorem not_kill_173 {k : ℕ} (hk : k % 172 = 125) (hp : (2 ^ k + 5).Prime) : False := by
  have hd : 173 ∣ 2 ^ k + 5 :=
    dvd_kill (p := 173) (o := 172) (t := 125) (by norm_num) (by norm_num) hk
  have heq : 2 ^ k + 5 = 173 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 168 := by omega
  have hq : (3 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 49 (mod 178)` is excluded: `179 ∣ 2^k + 5` there, and `2^k = 174` is divisible by `3`. -/
theorem not_kill_179 {k : ℕ} (hk : k % 178 = 49) (hp : (2 ^ k + 5).Prime) : False := by
  have hd : 179 ∣ 2 ^ k + 5 :=
    dvd_kill (p := 179) (o := 178) (t := 49) (by norm_num) (by norm_num) hk
  have heq : 2 ^ k + 5 = 179 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 174 := by omega
  have hq : (3 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 187 (mod 196)` is excluded: `197 ∣ 2^k + 5` there, and `2^k = 192` is divisible by `3`. -/
theorem not_kill_197 {k : ℕ} (hk : k % 196 = 187) (hp : (2 ^ k + 5).Prime) : False := by
  have hd : 197 ∣ 2 ^ k + 5 :=
    dvd_kill (p := 197) (o := 196) (t := 187) (by norm_num) (by norm_num) hk
  have heq : 2 ^ k + 5 = 197 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 192 := by omega
  have hq : (3 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 33 (mod 50)` is excluded: `251 ∣ 2^k + 5` there, and `2^k = 246` is divisible by `3`. -/
theorem not_kill_251 {k : ℕ} (hk : k % 50 = 33) (hp : (2 ^ k + 5).Prime) : False := by
  have hd : 251 ∣ 2 ^ k + 5 :=
    dvd_kill (p := 251) (o := 50) (t := 33) (by norm_num) (by norm_num) hk
  have heq : 2 ^ k + 5 = 251 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 246 := by omega
  have hq : (3 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 20 (mod 131)` is excluded: `263 ∣ 2^k + 5` there, and `2^k = 258` is divisible by `3`. -/
theorem not_kill_263 {k : ℕ} (hk : k % 131 = 20) (hp : (2 ^ k + 5).Prime) : False := by
  have hd : 263 ∣ 2 ^ k + 5 :=
    dvd_kill (p := 263) (o := 131) (t := 20) (by norm_num) (by norm_num) hk
  have heq : 2 ^ k + 5 = 263 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 258 := by omega
  have hq : (3 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 27 (mod 292)` is excluded: `293 ∣ 2^k + 5` there, and `2^k = 288` is divisible by `3`. -/
theorem not_kill_293 {k : ℕ} (hk : k % 292 = 27) (hp : (2 ^ k + 5).Prime) : False := by
  have hd : 293 ∣ 2 ^ k + 5 :=
    dvd_kill (p := 293) (o := 292) (t := 27) (by decide) (by decide) hk
  have heq : 2 ^ k + 5 = 293 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 288 := by omega
  have hq : (3 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 85 (mod 316)` is excluded: `317 ∣ 2^k + 5` there, and `2^k = 312` is divisible by `3`. -/
theorem not_kill_317 {k : ℕ} (hk : k % 316 = 85) (hp : (2 ^ k + 5).Prime) : False := by
  have hd : 317 ∣ 2 ^ k + 5 :=
    dvd_kill (p := 317) (o := 316) (t := 85) (by decide) (by decide) hk
  have heq : 2 ^ k + 5 = 317 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 312 := by omega
  have hq : (3 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 67 (mod 191)` is excluded: `383 ∣ 2^k + 5` there, and `2^k = 378` is divisible by `3`. -/
theorem not_kill_383 {k : ℕ} (hk : k % 191 = 67) (hp : (2 ^ k + 5).Prime) : False := by
  have hd : 383 ∣ 2 ^ k + 5 :=
    dvd_kill (p := 383) (o := 191) (t := 67) (by norm_num) (by norm_num) hk
  have heq : 2 ^ k + 5 = 383 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 378 := by omega
  have hq : (3 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 92 (mod 231)` is excluded: `463 ∣ 2^k + 5` there, and `2^k = 458` is divisible by `229`. -/
theorem not_kill_463 {k : ℕ} (hk : k % 231 = 92) (hp : (2 ^ k + 5).Prime) : False := by
  have hd : 463 ∣ 2 ^ k + 5 :=
    dvd_kill (p := 463) (o := 231) (t := 92) (by norm_num) (by norm_num) hk
  have heq : 2 ^ k + 5 = 463 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 458 := by omega
  have hq : (229 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (229 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 210 (mod 251)` is excluded: `503 ∣ 2^k + 5` there, and `2^k = 498` is divisible by `3`. -/
theorem not_kill_503 {k : ℕ} (hk : k % 251 = 210) (hp : (2 ^ k + 5).Prime) : False := by
  have hd : 503 ∣ 2 ^ k + 5 :=
    dvd_kill (p := 503) (o := 251) (t := 210) (by norm_num) (by norm_num) hk
  have heq : 2 ^ k + 5 = 503 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 498 := by omega
  have hq : (3 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 14 (mod 303)` is excluded: `607 ∣ 2^k + 5` there, and `2^k = 602` is divisible by `7`. -/
theorem not_kill_607 {k : ℕ} (hk : k % 303 = 14) (hp : (2 ^ k + 5).Prime) : False := by
  have hd : 607 ∣ 2 ^ k + 5 :=
    dvd_kill (p := 607) (o := 303) (t := 14) (by decide) (by decide) hk
  have heq : 2 ^ k + 5 = 607 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 602 := by omega
  have hq : (7 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (7 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 57 (mod 64)` is excluded: `641 ∣ 2^k + 5` there, and `2^k = 636` is divisible by `3`. -/
theorem not_kill_641 {k : ℕ} (hk : k % 64 = 57) (hp : (2 ^ k + 5).Prime) : False := by
  have hd : 641 ∣ 2 ^ k + 5 :=
    dvd_kill (p := 641) (o := 64) (t := 57) (by norm_num) (by norm_num) hk
  have heq : 2 ^ k + 5 = 641 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 636 := by omega
  have hq : (3 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 92 (mod 323)` is excluded: `647 ∣ 2^k + 5` there, and `2^k = 642` is divisible by `3`. -/
theorem not_kill_647 {k : ℕ} (hk : k % 323 = 92) (hp : (2 ^ k + 5).Prime) : False := by
  have hd : 647 ∣ 2 ^ k + 5 :=
    dvd_kill (p := 647) (o := 323) (t := 92) (by decide) (by decide) hk
  have heq : 2 ^ k + 5 = 647 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 642 := by omega
  have hq : (3 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 63 (mod 230)` is excluded: `691 ∣ 2^k + 5` there, and `2^k = 686` is divisible by `7`. -/
theorem not_kill_691 {k : ℕ} (hk : k % 230 = 63) (hp : (2 ^ k + 5).Prime) : False := by
  have hd : 691 ∣ 2 ^ k + 5 :=
    dvd_kill (p := 691) (o := 230) (t := 63) (by norm_num) (by norm_num) hk
  have heq : 2 ^ k + 5 = 691 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 686 := by omega
  have hq : (7 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (7 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 77 (mod 244)` is excluded: `733 ∣ 2^k + 5` there, and `2^k = 728` is divisible by `7`. -/
theorem not_kill_733 {k : ℕ} (hk : k % 244 = 77) (hp : (2 ^ k + 5).Prime) : False := by
  have hd : 733 ∣ 2 ^ k + 5 :=
    dvd_kill (p := 733) (o := 244) (t := 77) (by norm_num) (by norm_num) hk
  have heq : 2 ^ k + 5 = 733 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 728 := by omega
  have hq : (7 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (7 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 59 (mod 371)` is excluded: `743 ∣ 2^k + 5` there, and `2^k = 738` is divisible by `3`. -/
theorem not_kill_743 {k : ℕ} (hk : k % 371 = 59) (hp : (2 ^ k + 5).Prime) : False := by
  have hd : 743 ∣ 2 ^ k + 5 :=
    dvd_kill (p := 743) (o := 371) (t := 59) (by decide) (by decide) hk
  have heq : 2 ^ k + 5 = 743 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 738 := by omega
  have hq : (3 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 203 (mod 332)` is excluded: `997 ∣ 2^k + 5` there, and `2^k = 992` is divisible by `31`. -/
theorem not_kill_997 {k : ℕ} (hk : k % 332 = 203) (hp : (2 ^ k + 5).Prime) : False := by
  have hd : 997 ∣ 2 ^ k + 5 :=
    dvd_kill (p := 997) (o := 332) (t := 203) (by decide) (by decide) hk
  have heq : 2 ^ k + 5 = 997 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 992 := by omega
  have hq : (31 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (31 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 62 (mod 237)` is excluded: `1423 ∣ 2^k + 5` there, and `2^k = 1418` is divisible by `709`. -/
theorem not_kill_1423 {k : ℕ} (hk : k % 237 = 62) (hp : (2 ^ k + 5).Prime) : False := by
  have hd : 1423 ∣ 2 ^ k + 5 :=
    dvd_kill (p := 1423) (o := 237) (t := 62) (by norm_num) (by norm_num) hk
  have heq : 2 ^ k + 5 = 1423 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 1418 := by omega
  have hq : (709 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (709 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 97 (mod 400)` is excluded: `1601 ∣ 2^k + 5` there, and `2^k = 1596` is divisible by `3`. -/
theorem not_kill_1601 {k : ℕ} (hk : k % 400 = 97) (hp : (2 ^ k + 5).Prime) : False := by
  have hd : 1601 ∣ 2 ^ k + 5 :=
    dvd_kill (p := 1601) (o := 400) (t := 97) (by decide) (by decide) hk
  have heq : 2 ^ k + 5 = 1601 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 1596 := by omega
  have hq : (3 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 101 (mod 215)` is excluded: `1721 ∣ 2^k + 5` there, and `2^k = 1716` is divisible by `3`. -/
theorem not_kill_1721 {k : ℕ} (hk : k % 215 = 101) (hp : (2 ^ k + 5).Prime) : False := by
  have hd : 1721 ∣ 2 ^ k + 5 :=
    dvd_kill (p := 1721) (o := 215) (t := 101) (by norm_num) (by norm_num) hk
  have heq : 2 ^ k + 5 = 1721 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 1716 := by omega
  have hq : (3 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 133 (mod 310)` is excluded: `11161 ∣ 2^k + 5` there, and `2^k = 11156` is divisible by `2789`. -/
theorem not_kill_11161 {k : ℕ} (hk : k % 310 = 133) (hp : (2 ^ k + 5).Prime) : False := by
  have hd : 11161 ∣ 2 ^ k + 5 :=
    dvd_kill (p := 11161) (o := 310) (t := 133) (by decide) (by decide) hk
  have heq : 2 ^ k + 5 = 11161 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 11156 := by omega
  have hq : (2789 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (2789 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 295 (mod 400)` is excluded: `25601 ∣ 2^k + 5` there, and `2^k = 25596` is divisible by `3`. -/
theorem not_kill_25601 {k : ℕ} (hk : k % 400 = 295) (hp : (2 ^ k + 5).Prime) : False := by
  have hd : 25601 ∣ 2 ^ k + 5 :=
    dvd_kill (p := 25601) (o := 400) (t := 295) (by decide) (by decide) hk
  have heq : 2 ^ k + 5 = 25601 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 25596 := by omega
  have hq : (3 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2
/-! ### 3. The residual -/

/-- **Residual, `k ≡ 5 (mod 12)`**: the offset-1 branch after the 32 class exclusions. -/
def H1 : Prop :=
  {k : ℕ | k % 12 = 5 ∧
    k % 10 ≠ 9 ∧
    k % 11 ≠ 6 ∧
    k % 20 ≠ 17 ∧
    k % 23 ≠ 9 ∧
    k % 52 ≠ 21 ∧
    k % 58 ≠ 35 ∧
    k % 51 ≠ 29 ∧
    k % 130 ≠ 111 ∧
    k % 138 ≠ 17 ∧
    k % 83 ≠ 27 ∧
    k % 172 ≠ 125 ∧
    k % 178 ≠ 49 ∧
    k % 196 ≠ 187 ∧
    k % 50 ≠ 33 ∧
    k % 131 ≠ 20 ∧
    k % 292 ≠ 27 ∧
    k % 316 ≠ 85 ∧
    k % 191 ≠ 67 ∧
    k % 231 ≠ 92 ∧
    k % 251 ≠ 210 ∧
    k % 303 ≠ 14 ∧
    k % 64 ≠ 57 ∧
    k % 323 ≠ 92 ∧
    k % 230 ≠ 63 ∧
    k % 244 ≠ 77 ∧
    k % 371 ≠ 59 ∧
    k % 332 ≠ 203 ∧
    k % 237 ≠ 62 ∧
    k % 400 ≠ 97 ∧
    k % 215 ≠ 101 ∧
    k % 310 ≠ 133 ∧
    k % 400 ≠ 295 ∧ (2 ^ k - 1).Prime ∧ (2 ^ k + 5).Prime}.Finite

/-- **Residual, `k ≡ 11 (mod 12)`**. -/
def H2 : Prop :=
  {k : ℕ | k % 12 = 11 ∧
    k % 10 ≠ 9 ∧
    k % 11 ≠ 6 ∧
    k % 20 ≠ 17 ∧
    k % 23 ≠ 9 ∧
    k % 52 ≠ 21 ∧
    k % 58 ≠ 35 ∧
    k % 51 ≠ 29 ∧
    k % 130 ≠ 111 ∧
    k % 138 ≠ 17 ∧
    k % 83 ≠ 27 ∧
    k % 172 ≠ 125 ∧
    k % 178 ≠ 49 ∧
    k % 196 ≠ 187 ∧
    k % 50 ≠ 33 ∧
    k % 131 ≠ 20 ∧
    k % 292 ≠ 27 ∧
    k % 316 ≠ 85 ∧
    k % 191 ≠ 67 ∧
    k % 231 ≠ 92 ∧
    k % 251 ≠ 210 ∧
    k % 303 ≠ 14 ∧
    k % 64 ≠ 57 ∧
    k % 323 ≠ 92 ∧
    k % 230 ≠ 63 ∧
    k % 244 ≠ 77 ∧
    k % 371 ≠ 59 ∧
    k % 332 ≠ 203 ∧
    k % 237 ≠ 62 ∧
    k % 400 ≠ 97 ∧
    k % 215 ≠ 101 ∧
    k % 310 ≠ 133 ∧
    k % 400 ≠ 295 ∧ (2 ^ k - 1).Prime ∧ (2 ^ k + 5).Prime}.Finite

/-- **The reduction**: the two residuals give `oeis-a220951.R1.H1`. -/
theorem main : H1 → H2 → OMA.R_oeis_a220951_R1.H1 := by
  intro h1 h2
  refine (h1.union h2).subset ?_
  rintro k ⟨hmod, hp1, hp5⟩
  have h0 : k % 10 ≠ 9 := fun hc => not_kill_11 hc hp5
  have h1 : k % 11 ≠ 6 := fun hc => not_kill_23 hc hp5
  have h2 : k % 20 ≠ 17 := fun hc => not_kill_41 hc hp5
  have h3 : k % 23 ≠ 9 := fun hc => not_kill_47 hc hp5
  have h4 : k % 52 ≠ 21 := fun hc => not_kill_53 hc hp5
  have h5 : k % 58 ≠ 35 := fun hc => not_kill_59 hc hp5
  have h6 : k % 51 ≠ 29 := fun hc => not_kill_103 hc hp5
  have h7 : k % 130 ≠ 111 := fun hc => not_kill_131 hc hp5
  have h8 : k % 138 ≠ 17 := fun hc => not_kill_139 hc hp5
  have h9 : k % 83 ≠ 27 := fun hc => not_kill_167 hc hp5
  have h10 : k % 172 ≠ 125 := fun hc => not_kill_173 hc hp5
  have h11 : k % 178 ≠ 49 := fun hc => not_kill_179 hc hp5
  have h12 : k % 196 ≠ 187 := fun hc => not_kill_197 hc hp5
  have h13 : k % 50 ≠ 33 := fun hc => not_kill_251 hc hp5
  have h14 : k % 131 ≠ 20 := fun hc => not_kill_263 hc hp5
  have h15 : k % 292 ≠ 27 := fun hc => not_kill_293 hc hp5
  have h16 : k % 316 ≠ 85 := fun hc => not_kill_317 hc hp5
  have h17 : k % 191 ≠ 67 := fun hc => not_kill_383 hc hp5
  have h18 : k % 231 ≠ 92 := fun hc => not_kill_463 hc hp5
  have h19 : k % 251 ≠ 210 := fun hc => not_kill_503 hc hp5
  have h20 : k % 303 ≠ 14 := fun hc => not_kill_607 hc hp5
  have h21 : k % 64 ≠ 57 := fun hc => not_kill_641 hc hp5
  have h22 : k % 323 ≠ 92 := fun hc => not_kill_647 hc hp5
  have h23 : k % 230 ≠ 63 := fun hc => not_kill_691 hc hp5
  have h24 : k % 244 ≠ 77 := fun hc => not_kill_733 hc hp5
  have h25 : k % 371 ≠ 59 := fun hc => not_kill_743 hc hp5
  have h26 : k % 332 ≠ 203 := fun hc => not_kill_997 hc hp5
  have h27 : k % 237 ≠ 62 := fun hc => not_kill_1423 hc hp5
  have h28 : k % 400 ≠ 97 := fun hc => not_kill_1601 hc hp5
  have h29 : k % 215 ≠ 101 := fun hc => not_kill_1721 hc hp5
  have h30 : k % 310 ≠ 133 := fun hc => not_kill_11161 hc hp5
  have h31 : k % 400 ≠ 295 := fun hc => not_kill_25601 hc hp5
  rcases hmod with h | h
  · exact Or.inl ⟨h, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, hp1, hp5⟩
  · exact Or.inr ⟨h, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, hp1, hp5⟩

end OMA.R_oeis_a220951_R1_H1_R3
