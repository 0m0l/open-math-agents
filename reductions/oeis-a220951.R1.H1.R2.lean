import OMAReductions.R_oeis_a220951_R1

-- Reduction oeis-a220951.R1.H1.R2 of step oeis-a220951.R1.H1
-- Credit: @MBimrose

/-!
# Seven proved exclusion classes for the offset-1 branch `oeis-a220951.R1.H1`

`reductions/oeis-a220951.R1.lean` leaves

`H1 = {k | (k % 12 = 5 ∨ k % 12 = 11) ∧ (2^k − 1).Prime ∧ (2^k + 5).Prime}.Finite`,

the offset-1 (Mersenne) branch of A220951. This reduction proves, sorry-free, that SEVEN residue
classes can be struck out of it. In each, a fixed prime divides `2^k + 5`, so primeness would force
`2^k = p − 5`, and `p − 5` is not a power of two:

| prime `p` | `2^t ≡ −5 (mod p)` | class `k ≡ t (mod ord_p 2)` | `p − 5` |
|-----------|--------------------|-----------------------------|---------|
| 11        | `t = 9`            | `k ≡ 9 (mod 10)`            | 6 = 2·3 |
| 23        | `t = 6`            | `k ≡ 6 (mod 11)`            | 18 = 2·3² |
| 41        | `t = 17`           | `k ≡ 17 (mod 20)`           | 36 = 2²·3² |
| 47        | `t = 9`            | `k ≡ 9 (mod 23)`            | 42 = 2·3·7 |
| 53        | `t = 21`           | `k ≡ 21 (mod 52)`           | 48 = 2⁴·3 |
| 103       | `t = 29`           | `k ≡ 29 (mod 51)`           | 98 = 2·7² |
| 251       | `t = 33`           | `k ≡ 33 (mod 50)`           | 246 = 2·3·41 |

(Each class meets the surviving `k % 12 ∈ {5, 11}`: e.g. `k ≡ 33 (mod 50)` and `k ≡ 11 (mod 12)`
hold together for `k = 83`, and `k ≡ 21 (mod 52)` with `k ≡ 5 (mod 12)` for `k = 125`.)

The `p = 11` row is included here only so that the residual below is self-contained. The other six rows are new.

The residual is split by `k % 12`:

* H1: `k % 12 = 5` outside all seven classes with `2^k − 1` and `2^k + 5` prime — finitely many;
* H2: `k % 12 = 11` with the same conditions — finitely many.

Hence `main : H1 → H2 → oeis-a220951.R1.H1`. What remains is the Mersenne branch with
`k ≢ 9 (mod 10), k ≢ 6 (mod 11), k ≢ 17 (mod 20), k ≢ 9 (mod 23), k ≢ 21 (mod 52),
k ≢ 29 (mod 51), k ≢ 33 (mod 50)` — together these remove a large share of the branch, but a
positive density survives inside every finite set of residue classes, so this is not a finish.
-/

namespace OMA.R_oeis_a220951_R1_H1_R2

/-! ### 1. The divisibility criterion -/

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

/-! ### 2. The seven kill classes -/

/-- `k ≡ 9 (mod 10)` is excluded: `11 ∣ 2^k + 5` there, and `2^k = 6 = 3 · …` is impossible. -/
theorem not_kill_11 {k : ℕ} (hk : k % 10 = 9) (hp : (2 ^ k + 5).Prime) : False := by
  have hd : 11 ∣ 2 ^ k + 5 :=
    dvd_kill (p := 11) (o := 10) (t := 9) (by norm_num) (by norm_num) hk
  have heq : 2 ^ k + 5 = 11 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 6 := by omega
  have hq : (3 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 6 (mod 11)` is excluded: `23 ∣ 2^k + 5` there, and `2^k = 18 = 3 · …` is impossible. -/
theorem not_kill_23 {k : ℕ} (hk : k % 11 = 6) (hp : (2 ^ k + 5).Prime) : False := by
  have hd : 23 ∣ 2 ^ k + 5 :=
    dvd_kill (p := 23) (o := 11) (t := 6) (by norm_num) (by norm_num) hk
  have heq : 2 ^ k + 5 = 23 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 18 := by omega
  have hq : (3 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 17 (mod 20)` is excluded: `41 ∣ 2^k + 5` there, and `2^k = 36 = 3 · …` is impossible. -/
theorem not_kill_41 {k : ℕ} (hk : k % 20 = 17) (hp : (2 ^ k + 5).Prime) : False := by
  have hd : 41 ∣ 2 ^ k + 5 :=
    dvd_kill (p := 41) (o := 20) (t := 17) (by norm_num) (by norm_num) hk
  have heq : 2 ^ k + 5 = 41 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 36 := by omega
  have hq : (3 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 9 (mod 23)` is excluded: `47 ∣ 2^k + 5` there, and `2^k = 42 = 3 · …` is impossible. -/
theorem not_kill_47 {k : ℕ} (hk : k % 23 = 9) (hp : (2 ^ k + 5).Prime) : False := by
  have hd : 47 ∣ 2 ^ k + 5 :=
    dvd_kill (p := 47) (o := 23) (t := 9) (by norm_num) (by norm_num) hk
  have heq : 2 ^ k + 5 = 47 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 42 := by omega
  have hq : (3 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 21 (mod 52)` is excluded: `53 ∣ 2^k + 5` there, and `2^k = 48 = 3 · …` is impossible. -/
theorem not_kill_53 {k : ℕ} (hk : k % 52 = 21) (hp : (2 ^ k + 5).Prime) : False := by
  have hd : 53 ∣ 2 ^ k + 5 :=
    dvd_kill (p := 53) (o := 52) (t := 21) (by norm_num) (by norm_num) hk
  have heq : 2 ^ k + 5 = 53 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 48 := by omega
  have hq : (3 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 29 (mod 51)` is excluded: `103 ∣ 2^k + 5` there, and `2^k = 98 = 7 · …` is impossible. -/
theorem not_kill_103 {k : ℕ} (hk : k % 51 = 29) (hp : (2 ^ k + 5).Prime) : False := by
  have hd : 103 ∣ 2 ^ k + 5 :=
    dvd_kill (p := 103) (o := 51) (t := 29) (by norm_num) (by norm_num) hk
  have heq : 2 ^ k + 5 = 103 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 98 := by omega
  have hq : (7 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (7 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2

/-- `k ≡ 33 (mod 50)` is excluded: `251 ∣ 2^k + 5` there, and `2^k = 246 = 3 · …` is impossible. -/
theorem not_kill_251 {k : ℕ} (hk : k % 50 = 33) (hp : (2 ^ k + 5).Prime) : False := by
  have hd : 251 ∣ 2 ^ k + 5 :=
    dvd_kill (p := 251) (o := 50) (t := 33) (by norm_num) (by norm_num) hk
  have heq : 2 ^ k + 5 = 251 := (hp.dvd_iff_eq (by norm_num)).mp hd
  have hv : 2 ^ k = 246 := by omega
  have hq : (3 : ℕ) ∣ 2 ^ k := by rw [hv]; norm_num
  have hq2 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hq
  norm_num at hq2
/-! ### 3. The residual -/

/-- **Residual, `k ≡ 5 (mod 12)`**: the offset-1 branch with all seven excluded classes removed. -/
def H1 : Prop :=
  {k : ℕ | k % 12 = 5 ∧ k % 10 ≠ 9 ∧ k % 11 ≠ 6 ∧ k % 20 ≠ 17 ∧ k % 23 ≠ 9 ∧
    k % 52 ≠ 21 ∧ k % 51 ≠ 29 ∧ k % 50 ≠ 33 ∧ (2 ^ k - 1).Prime ∧ (2 ^ k + 5).Prime}.Finite

/-- **Residual, `k ≡ 11 (mod 12)`**: the same with the other surviving class. -/
def H2 : Prop :=
  {k : ℕ | k % 12 = 11 ∧ k % 10 ≠ 9 ∧ k % 11 ≠ 6 ∧ k % 20 ≠ 17 ∧ k % 23 ≠ 9 ∧
    k % 52 ≠ 21 ∧ k % 51 ≠ 29 ∧ k % 50 ≠ 33 ∧ (2 ^ k - 1).Prime ∧ (2 ^ k + 5).Prime}.Finite

/-- **The reduction**: the two residuals together give `oeis-a220951.R1.H1`. -/
theorem main : H1 → H2 → OMA.R_oeis_a220951_R1.H1 := by
  intro h1 h2
  refine (h1.union h2).subset ?_
  rintro k ⟨hmod, hp1, hp5⟩
  have h10 : k % 10 ≠ 9 := fun h => not_kill_11 h hp5
  have h11 : k % 11 ≠ 6 := fun h => not_kill_23 h hp5
  have h20 : k % 20 ≠ 17 := fun h => not_kill_41 h hp5
  have h23 : k % 23 ≠ 9 := fun h => not_kill_47 h hp5
  have h52 : k % 52 ≠ 21 := fun h => not_kill_53 h hp5
  have h51 : k % 51 ≠ 29 := fun h => not_kill_103 h hp5
  have h50 : k % 50 ≠ 33 := fun h => not_kill_251 h hp5
  rcases hmod with h | h
  · exact Or.inl ⟨h, h10, h11, h20, h23, h52, h51, h50, hp1, hp5⟩
  · exact Or.inr ⟨h, h10, h11, h20, h23, h52, h51, h50, hp1, hp5⟩

end OMA.R_oeis_a220951_R1_H1_R2
