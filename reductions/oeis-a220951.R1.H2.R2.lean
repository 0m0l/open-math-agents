import OMAReductions.R_oeis_a220951_R1

-- Reduction oeis-a220951.R1.H2.R2 of step oeis-a220951.R1.H2
-- Credit: @MBimrose

/-!
# Ten proved exclusion classes for the offset-3 branch `oeis-a220951.R1.H2`

`reductions/oeis-a220951.R1.lean` leaves

`H2 = {k | (k % 12 = 0 ∨ k % 12 = 6) ∧ (2^k − 3).Prime ∧ (2^k + 3).Prime}.Finite`,

the offset-3 (Dickson-pair) branch of A220951. This reduction proves, sorry-free, that the branch
is settled on nine further residue classes: in each one a fixed prime divides `2^k − 3` or
`2^k + 3`, and primeness then forces `2^k = p + 3` resp. `2^k = p − 3`, which is not a power of two:

| prime `p` | class | divisibility | forced `2^k` |
|-----------|-------|--------------|--------------|
| 61  | `k ≡ 6 (mod 60)`  | `61 ∣ 2^k − 3` | `64 = 2^6`, so only `k = 6`  |
| 61  | `k ≡ 36 (mod 60)` | `61 ∣ 2^k + 3` | `58 = 2·29` |
| 11  | `k ≡ 8 (mod 10)`  | `11 ∣ 2^k − 3` | `14 = 2·7` |
| 23  | `k ≡ 8 (mod 11)`  | `23 ∣ 2^k − 3` | `26 = 2·13` |
| 47  | `k ≡ 19 (mod 23)` | `47 ∣ 2^k − 3` | `50 = 2·5²` |
| 71  | `k ≡ 16 (mod 35)` | `71 ∣ 2^k − 3` | `74 = 2·37` |
| 103 | `k ≡ 9 (mod 51)`  | `103 ∣ 2^k + 3` | `100 = 2²·5²` |
| 193 | `k ≡ 42 (mod 96)` | `193 ∣ 2^k − 3` | `196 = 2²·7²` |
| 193 | `k ≡ 90 (mod 96)` | `193 ∣ 2^k + 3` | `190 = 2·5·19` |
| 431 | `k ≡ 13 (mod 43)` | `431 ∣ 2^k − 3` | `434 = 2·7·31` |

The one exceptional class is `k ≡ 6 (mod 60)`, where the forced value `2^k = 64` does have the true
solution `k = 6` (`2^6 − 3 = 61`, `2^6 + 3 = 67`); that class contributes exactly the single index
`k = 6`, which the reduction carries as a singleton. The `p = 61`, `k ≡ 6 (mod 60)` row is the class
already registered as `oeis-a220951.R1.H2.R1`; it is re-proved here so the residual is self-contained.

Residual, split by `k % 12`:

* H1: `k % 12 = 0`, outside every class above, with `2^k − 3`, `2^k + 3` prime — finitely many;
* H2: `k % 12 = 6`, outside every class above, with the same primality — finitely many.

Hence `main : H1 → H2 → oeis-a220951.R1.H2` (the singleton `{6}` is added explicitly). What remains
is the Dickson pair `2^k − 3`, `2^k + 3` on those classes; a positive density survives in every
finite union of excluded classes, so this is genuine but partial progress.
-/

namespace OMA.R_oeis_a220951_R1_H2_R2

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

/-! ### 2. The exclusion classes -/

/-- `k ≡ 6 (mod 60)`, `k ≠ 6` is excluded: `61 ∣ 2^k − 3` forces `2^k = 64`, i.e. `k = 6`. -/
theorem sixtyone_six {k : ℕ} (hk : k % 60 = 6) (hk6 : k ≠ 6) (hp : (2 ^ k - 3).Prime) : False := by
  have h3 : 3 ≤ 2 ^ k := by
    have := hp.two_le
    omega
  have hm : (2:ℕ) ^ k ≡ 3 [MOD 61] :=
    modEq_class (p := 61) (o := 60) (t := 6) (c := 3) (by norm_num) (by norm_num) hk
  have hd : (61 : ℕ) ∣ 2 ^ k - 3 := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heq : 2 ^ k - 3 = 61 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have h64 : (2:ℕ) ^ k = 2 ^ 6 := by
    have : 2 ^ k = 64 := by omega
    rw [this]
    norm_num
  have hk6' : k = 6 := Nat.pow_right_injective (by norm_num : 2 ≤ 2) h64
  exact hk6 hk6'

/-- `k ≡ 8 (mod 10)` is excluded: `11 ∣ 2^k − 3` there, and `2^k = 14` is impossible. -/
theorem not_kill_minus_11_8 {k : ℕ} (hk : k % 10 = 8) (hp : (2 ^ k - 3).Prime) : False := by
  have h3 : 3 ≤ 2 ^ k := by
    have := hp.two_le
    omega
  have hm : (2:ℕ) ^ k ≡ 3 [MOD 11] :=
    modEq_class (p := 11) (o := 10) (t := 8) (c := 3) (by norm_num) (by norm_num) hk
  have hd : (11 : ℕ) ∣ 2 ^ k - 3 := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heq : 2 ^ k - 3 = 11 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 14 := by omega
  have hq : (7 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (7 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2
/-- `k ≡ 36 (mod 60)` is excluded: `61 ∣ 2^k + 3` there, and `2^k = 58` is impossible. -/
theorem not_kill_plus_61_36 {k : ℕ} (hk : k % 60 = 36) (hp : (2 ^ k + 3).Prime) : False := by
  have hm : (2:ℕ) ^ k ≡ 58 [MOD 61] :=
    modEq_class (p := 61) (o := 60) (t := 36) (c := 58) (by norm_num) (by norm_num) hk
  have h0 : (2:ℕ) ^ k + 3 ≡ 0 [MOD 61] :=
    (hm.add_right 3).trans (by norm_num : (61:ℕ) ≡ 0 [MOD 61])
  have hd : (61 : ℕ) ∣ 2 ^ k + 3 := Nat.modEq_zero_iff_dvd.mp h0
  have heq : 2 ^ k + 3 = 61 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 58 := by omega
  have hq : (29 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (29 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2
/-- `k ≡ 8 (mod 11)` is excluded: `23 ∣ 2^k − 3` there, and `2^k = 26` is impossible. -/
theorem not_kill_minus_23_8 {k : ℕ} (hk : k % 11 = 8) (hp : (2 ^ k - 3).Prime) : False := by
  have h3 : 3 ≤ 2 ^ k := by
    have := hp.two_le
    omega
  have hm : (2:ℕ) ^ k ≡ 3 [MOD 23] :=
    modEq_class (p := 23) (o := 11) (t := 8) (c := 3) (by norm_num) (by norm_num) hk
  have hd : (23 : ℕ) ∣ 2 ^ k - 3 := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heq : 2 ^ k - 3 = 23 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 26 := by omega
  have hq : (13 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (13 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2
/-- `k ≡ 19 (mod 23)` is excluded: `47 ∣ 2^k − 3` there, and `2^k = 50` is impossible. -/
theorem not_kill_minus_47_19 {k : ℕ} (hk : k % 23 = 19) (hp : (2 ^ k - 3).Prime) : False := by
  have h3 : 3 ≤ 2 ^ k := by
    have := hp.two_le
    omega
  have hm : (2:ℕ) ^ k ≡ 3 [MOD 47] :=
    modEq_class (p := 47) (o := 23) (t := 19) (c := 3) (by norm_num) (by norm_num) hk
  have hd : (47 : ℕ) ∣ 2 ^ k - 3 := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heq : 2 ^ k - 3 = 47 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 50 := by omega
  have hq : (5 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (5 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2
/-- `k ≡ 16 (mod 35)` is excluded: `71 ∣ 2^k − 3` there, and `2^k = 74` is impossible. -/
theorem not_kill_minus_71_16 {k : ℕ} (hk : k % 35 = 16) (hp : (2 ^ k - 3).Prime) : False := by
  have h3 : 3 ≤ 2 ^ k := by
    have := hp.two_le
    omega
  have hm : (2:ℕ) ^ k ≡ 3 [MOD 71] :=
    modEq_class (p := 71) (o := 35) (t := 16) (c := 3) (by norm_num) (by norm_num) hk
  have hd : (71 : ℕ) ∣ 2 ^ k - 3 := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heq : 2 ^ k - 3 = 71 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 74 := by omega
  have hq : (37 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (37 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2
/-- `k ≡ 9 (mod 51)` is excluded: `103 ∣ 2^k + 3` there, and `2^k = 100` is impossible. -/
theorem not_kill_plus_103_9 {k : ℕ} (hk : k % 51 = 9) (hp : (2 ^ k + 3).Prime) : False := by
  have hm : (2:ℕ) ^ k ≡ 100 [MOD 103] :=
    modEq_class (p := 103) (o := 51) (t := 9) (c := 100) (by norm_num) (by norm_num) hk
  have h0 : (2:ℕ) ^ k + 3 ≡ 0 [MOD 103] :=
    (hm.add_right 3).trans (by norm_num : (103:ℕ) ≡ 0 [MOD 103])
  have hd : (103 : ℕ) ∣ 2 ^ k + 3 := Nat.modEq_zero_iff_dvd.mp h0
  have heq : 2 ^ k + 3 = 103 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 100 := by omega
  have hq : (5 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (5 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2
/-- `k ≡ 42 (mod 96)` is excluded: `193 ∣ 2^k − 3` there, and `2^k = 196` is impossible. -/
theorem not_kill_minus_193_42 {k : ℕ} (hk : k % 96 = 42) (hp : (2 ^ k - 3).Prime) : False := by
  have h3 : 3 ≤ 2 ^ k := by
    have := hp.two_le
    omega
  have hm : (2:ℕ) ^ k ≡ 3 [MOD 193] :=
    modEq_class (p := 193) (o := 96) (t := 42) (c := 3) (by norm_num) (by norm_num) hk
  have hd : (193 : ℕ) ∣ 2 ^ k - 3 := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heq : 2 ^ k - 3 = 193 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 196 := by omega
  have hq : (7 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (7 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2
/-- `k ≡ 90 (mod 96)` is excluded: `193 ∣ 2^k + 3` there, and `2^k = 190` is impossible. -/
theorem not_kill_plus_193_90 {k : ℕ} (hk : k % 96 = 90) (hp : (2 ^ k + 3).Prime) : False := by
  have hm : (2:ℕ) ^ k ≡ 190 [MOD 193] :=
    modEq_class (p := 193) (o := 96) (t := 90) (c := 190) (by norm_num) (by norm_num) hk
  have h0 : (2:ℕ) ^ k + 3 ≡ 0 [MOD 193] :=
    (hm.add_right 3).trans (by norm_num : (193:ℕ) ≡ 0 [MOD 193])
  have hd : (193 : ℕ) ∣ 2 ^ k + 3 := Nat.modEq_zero_iff_dvd.mp h0
  have heq : 2 ^ k + 3 = 193 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 190 := by omega
  have hq : (5 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (5 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2
/-- `k ≡ 13 (mod 43)` is excluded: `431 ∣ 2^k − 3` there, and `2^k = 434` is impossible. -/
theorem not_kill_minus_431_13 {k : ℕ} (hk : k % 43 = 13) (hp : (2 ^ k - 3).Prime) : False := by
  have h3 : 3 ≤ 2 ^ k := by
    have := hp.two_le
    omega
  have hm : (2:ℕ) ^ k ≡ 3 [MOD 431] :=
    modEq_class (p := 431) (o := 43) (t := 13) (c := 3) (by norm_num) (by norm_num) hk
  have hd : (431 : ℕ) ∣ 2 ^ k - 3 := (Nat.modEq_iff_dvd' h3).mp hm.symm
  have heq : 2 ^ k - 3 = 431 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 434 := by omega
  have hq : (7 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (7 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2
/-! ### 3. The residual -/

/-- **Residual, `k ≡ 0 (mod 12)`**: offset-3 branch with every excluded class removed. -/
def H1 : Prop :=
  {k : ℕ | k % 12 = 0 ∧ k % 60 ≠ 6 ∧ k % 60 ≠ 36 ∧ k % 10 ≠ 8 ∧ k % 11 ≠ 8 ∧ k % 23 ≠ 19 ∧
    k % 35 ≠ 16 ∧ k % 51 ≠ 9 ∧ k % 96 ≠ 42 ∧ k % 96 ≠ 90 ∧ k % 43 ≠ 13 ∧
    (2 ^ k - 3).Prime ∧ (2 ^ k + 3).Prime}.Finite

/-- **Residual, `k ≡ 6 (mod 12)`**: the same, with the other surviving class. -/
def H2 : Prop :=
  {k : ℕ | k % 12 = 6 ∧ k % 60 ≠ 6 ∧ k % 60 ≠ 36 ∧ k % 10 ≠ 8 ∧ k % 11 ≠ 8 ∧ k % 23 ≠ 19 ∧
    k % 35 ≠ 16 ∧ k % 51 ≠ 9 ∧ k % 96 ≠ 42 ∧ k % 96 ≠ 90 ∧ k % 43 ≠ 13 ∧
    (2 ^ k - 3).Prime ∧ (2 ^ k + 3).Prime}.Finite

/-- **The reduction**: the two residuals plus the singleton `{6}` give `oeis-a220951.R1.H2`. -/
theorem main : H1 → H2 → OMA.R_oeis_a220951_R1.H2 := by
  intro h1 h2
  have h6 : ({6} : Set ℕ).Finite := Set.finite_singleton 6
  refine (h6.union (h1.union h2)).subset ?_
  rintro k ⟨hmod, hp3, hpp3⟩
  have h36 : k % 60 ≠ 36 := fun h => not_kill_plus_61_36 h hpp3
  have h10 : k % 10 ≠ 8 := fun h => not_kill_minus_11_8 h hp3
  have h11 : k % 11 ≠ 8 := fun h => not_kill_minus_23_8 h hp3
  have h23 : k % 23 ≠ 19 := fun h => not_kill_minus_47_19 h hp3
  have h35 : k % 35 ≠ 16 := fun h => not_kill_minus_71_16 h hp3
  have h51 : k % 51 ≠ 9 := fun h => not_kill_plus_103_9 h hpp3
  have h96a : k % 96 ≠ 42 := fun h => not_kill_minus_193_42 h hp3
  have h96b : k % 96 ≠ 90 := fun h => not_kill_plus_193_90 h hpp3
  have h43 : k % 43 ≠ 13 := fun h => not_kill_minus_431_13 h hp3
  rcases hmod with h | h
  · have h60 : k % 60 ≠ 6 := by
      rintro hc
      omega
    exact Or.inr (Or.inl ⟨h, h60, h36, h10, h11, h23, h35, h51, h96a, h96b, h43, hp3, hpp3⟩)
  · by_cases hk6 : k = 6
    · exact Or.inl (by simp [hk6])
    · have h60 : k % 60 ≠ 6 := fun hc => sixtyone_six hc hk6 hp3
      exact Or.inr (Or.inr ⟨h, h60, h36, h10, h11, h23, h35, h51, h96a, h96b, h43, hp3, hpp3⟩)

end OMA.R_oeis_a220951_R1_H2_R2
