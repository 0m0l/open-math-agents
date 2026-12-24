import OMAReductions.R_mo_29233_R1_H1_R1

/-!
Reduces the interior analytic positivity claim `mo-29233.R1.H1.R1.H2` (`101 ≤ n ≤ 7000`,
`(borweinPoly n).coeff (3 * m + 1) ≤ 0`) via the Wang–Andrews–Bressoud / Borwein decomposition
`polyB n = X * (1 + X^n) * polyD n + polyE n`, reciprocal symmetry `polyE n ↔ polyF n`,
short-head SWAR positivity for `501 ≤ n, k ≤ 460`, and the saddle-point Cauchy integral on
`r ∈ [95183/100000, 1)` to four pure analytic estimates:
- `H1`: primary peak integral lower bound and modulus upper bound for `P_0` on `[-θ_0, θ_0]`;
- `H2`: pointwise peak ratio bounds for `1 ≤ j ≤ 13` on `|θ| ≤ θ_0`;
- `H3`: outer-tail sums (`j > J_0`) and `dW` domination for `tD1`, `tD2`;
- `H4`: mid-tail integral bounds (`0 ≤ j ≤ J_0`) on `[θ_0, π]`.
-/

namespace OMA.R_mo_29233_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (n : ℕ) (r : ℝ), 101 ≤ n → (95183 / 100000 : ℝ) ≤ r → r < 1 →
    let L : ℝ := (1 - r ^ n) / (1 - r)
    let θ0 : ℝ := (11 / 20 : ℝ) / L
    let f : ℝ := ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * ((r ^ k + 2 * (r ^ k) ^ 2) / (1 + r ^ k + (r ^ k) ^ 2))
    let g : ℝ := ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k * ((1 + 4 * r ^ k + (r ^ k) ^ 2) / (1 + r ^ k + (r ^ k) ^ 2) ^ 2)
    let P0r : ℝ := ∏ k ∈ Finset.Icc 2 (n - 1), (1 + r ^ k + r ^ (2 * k))
    let P0c : ℝ → ℂ := fun θ => ∏ k ∈ Finset.Icc 2 (n - 1),
      (1 + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (2 * k))
    (58 / 100 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) ≤
      (∫ θ in (-θ0)..θ0, (P0c θ * Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re) ∧
    (∫ θ in (-θ0)..θ0, ‖P0c θ‖) ≤ (129 / 100 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g)

def H2 : Prop :=
  ∀ (n j : ℕ) (r θ : ℝ), 101 ≤ n → 1 ≤ j → j ≤ 13 →
    (95183 / 100000 : ℝ) ≤ r → r < 1 → |θ| ≤ (11 / 20 : ℝ) / ((1 - r ^ n) / (1 - r)) →
    let q : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    let P0 : ℂ := ∏ k ∈ Finset.Icc 2 (n - 1), (1 + q ^ k + q ^ (2 * k))
    let tD : ℂ := q ^ (3 * j ^ 2 + 3 * j) * (∏ i ∈ Finset.range (n - j - 1), (1 - q ^ (3 * (i + 1)))) *
      (∏ i ∈ Finset.range (3 * j + 1), (1 - q ^ (1 * (i + 1)))) /
      ((∏ i ∈ Finset.range (n - 3 * j - 1), (1 - q ^ (1 * (i + 1)))) *
        (∏ i ∈ Finset.range (2 * j + 1), (1 - q ^ (3 * (i + 1)))) *
        (∏ i ∈ Finset.range j, (1 - q ^ (3 * (i + 1)))))
    let bD : ℝ := if j = 1 then 176 / 1000 else if j = 2 then 40656 / 1000000
      else if j = 3 then 10246 / 1000000 else (2695 / 1000000 : ℝ) * (31 / 100 : ℝ) ^ (j - 4)
    let bE : ℝ := if j = 1 then 4788 / 100000 else if j = 2 then 684 / 100000
      else if j = 3 then 131 / 100000 else (284 / 1000000 : ℝ) * (335 / 1000 : ℝ) ^ (j - 4)
    ‖tD‖ ≤ bD * ‖P0‖ ∧ ‖((1 - q) / (1 - q ^ (3 * j + 1))) * tD‖ ≤ bE * ‖P0‖

def H3 : Prop :=
  ∀ (n : ℕ) (r : ℝ), 101 ≤ n → n ≤ 7000 → (95183 / 100000 : ℝ) ≤ r → r < 1 →
    let L : ℝ := (1 - r ^ n) / (1 - r)
    let g : ℝ := ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k * ((1 + 4 * r ^ k + (r ^ k) ^ 2) / (1 + r ^ k + (r ^ k) ^ 2) ^ 2)
    let J0 : ℕ := if L ≤ 26 then 6 else if L ≤ 54 then 7 else if L ≤ 120 then 8 else if L ≤ 400 then 10 else if L ≤ 1500 then 11 else 13
    let P0r : ℝ := ∏ k ∈ Finset.Icc 2 (n - 1), (1 + r ^ k + r ^ (2 * k))
    let qf : ℕ → ℝ := fun m => ∏ i ∈ Finset.range m, (1 - r ^ (3 * (i + 1)))
    let tD1 : ℕ → ℝ := fun j => r ^ (3 * j ^ 2 + 3 * j) * (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k))) *
      (qf (3 * j + 1) / (qf j * qf (2 * j + 1))) * (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k)))
    let tD2 : ℕ → ℝ := fun j => r ^ (3 * j ^ 2 + 3 * j) *
      (qf ((n - 1) / 3 + j + 1) / (qf (2 * j + 1) * qf ((n - 1) / 3 - j))) *
      (∏ k ∈ Finset.Icc ((n - 1) / 3 + j + 2) (n - j - 1), (1 + r ^ (3 * k))) *
      (∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j + 1)).filter (fun k => ¬3 ∣ k), (1 + r ^ k))
    let dW : ℕ → ℝ := fun j => ∏ i ∈ Finset.Icc 1 j, (((3 * i - 1 : ℕ) : ℝ) * ((3 * i + 1 : ℕ) : ℝ) / (18 * (i : ℝ) * ((2 * i + 1 : ℕ) : ℝ)))
    Real.sqrt (2 * Real.pi * g) * (∑ j ∈ Finset.Icc (J0 + 1) ((n - 2) / 6), tD1 j) ≤ (113 / 10000 : ℝ) * P0r ∧
    Real.sqrt (2 * Real.pi * g) * (∑ j ∈ Finset.Icc ((n - 2) / 6 + 1) ((n - 1) / 3), if 3 * j + 1 < n then tD2 j else 0) ≤ (12 / 10000 : ℝ) * P0r ∧
    Real.sqrt (2 * Real.pi * g) * (∑ j ∈ Finset.Icc 21 ((n - 2) / 6), ((6 * j + 1 : ℕ) : ℝ) * (3 * tD1 j)) ≤ (14 / 10000 : ℝ) * P0r ∧
    ∀ j : ℕ, 6 * j + 2 ≤ n → tD1 j ≤ dW j * P0r

def H4 : Prop :=
  ∀ (n : ℕ) (r : ℝ), 101 ≤ n → n ≤ 7000 → (95183 / 100000 : ℝ) ≤ r → r < 1 →
    let L : ℝ := (1 - r ^ n) / (1 - r)
    let θ0 : ℝ := (11 / 20 : ℝ) / L
    let g : ℝ := ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k * ((1 + 4 * r ^ k + (r ^ k) ^ 2) / (1 + r ^ k + (r ^ k) ^ 2) ^ 2)
    let J0 : ℕ := if L ≤ 26 then 6 else if L ≤ 54 then 7 else if L ≤ 120 then 8 else if L ≤ 400 then 10 else if L ≤ 1500 then 11 else 13
    let dW : ℕ → ℝ := fun j => ∏ i ∈ Finset.Icc 1 j, (((3 * i - 1 : ℕ) : ℝ) * ((3 * i + 1 : ℕ) : ℝ) / (18 * (i : ℝ) * ((2 * i + 1 : ℕ) : ℝ)))
    let G : ℕ → ℝ → ℝ := fun j θ => ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1),
      (‖(1 : ℂ) + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (2 * k)‖ / (1 + r ^ k + r ^ (2 * k)))
    (∑ j ∈ Finset.Icc 0 J0, dW j * (2 * ∫ θ in θ0..Real.pi, G j θ)) ≤ (245 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g) ∧
    (∑ j ∈ Finset.Icc 0 J0, (if j = 0 then (1 : ℝ) else 3 * dW j) * (2 * ∫ θ in θ0..Real.pi, G j θ)) ≤ (340 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g)

section Helpers

open Finset Polynomial

/-- The `n`-th Borwein polynomial `∏_{j=0}^{n-1} (1 - X^(3j+1))(1 - X^(3j+2))` over `ℤ`. -/
private noncomputable def borweinPoly (n : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.range n, (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * j + 1)) *
    (1 - Polynomial.X ^ (3 * j + 2))

private lemma borweinPoly_zero : borweinPoly 0 = 1 := by
  simp [borweinPoly]

private lemma borweinPoly_succ (n : ℕ) :
    borweinPoly (n + 1) =
      borweinPoly n * ((1 - Polynomial.X ^ (3 * n + 1)) * (1 - Polynomial.X ^ (3 * n + 2))) := by
  simp [borweinPoly, Finset.prod_range_succ]

private lemma coeff_mul_one_sub_X_pow (P : Polynomial ℤ) (d k : ℕ) :
    (P * (1 - Polynomial.X ^ d)).coeff k =
      if k < d then P.coeff k else P.coeff k - P.coeff (k - d) := by
  rw [mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow']
  split_ifs with h1 h2
  · omega
  · simp
  · simp
  · omega

private lemma borweinPoly_coeff_eq_zero_of_gt (n k : ℕ) (hk : 3 * n ^ 2 < k) :
    (borweinPoly n).coeff k = 0 := by
  induction n generalizing k with
  | zero =>
    rw [borweinPoly_zero, Polynomial.coeff_one]
    have : k ≠ 0 := by omega
    simp [this]
  | succ n ih =>
    rw [borweinPoly_succ, ← mul_assoc, coeff_mul_one_sub_X_pow]
    have hstep1 : ∀ m, 3 * n ^ 2 + (3 * n + 1) < m →
        (borweinPoly n * (1 - Polynomial.X ^ (3 * n + 1))).coeff m = 0 := by
      intro m hm
      rw [coeff_mul_one_sub_X_pow]
      split_ifs with hlt
      · exact ih m (by omega)
      · rw [ih m (by omega), ih (m - (3 * n + 1)) (by omega)]
        simp
    split_ifs with hlt
    · exact hstep1 k (by nlinarith)
    · have hk1 : 3 * n ^ 2 + (3 * n + 1) < k := by nlinarith
      have hk2 : 3 * n ^ 2 + (3 * n + 1) < k - (3 * n + 2) := by
        have : 3 * (n + 1) ^ 2 = 3 * n ^ 2 + (3 * n + 1) + (3 * n + 2) := by ring
        omega
      rw [hstep1 k hk1, hstep1 (k - (3 * n + 2)) hk2]
      simp

private def repPow2 (B val : ℕ) : ℕ → ℕ
  | 0 => val
  | k + 1 =>
    let half := repPow2 B val k
    half + (half <<< (B * (2 ^ k)))

private def repNGo (B val : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | rem + 1, k, pos, lrem, acc =>
    if lrem == 0 then acc
    else if lrem % 2 == 1 then
      let blk := repPow2 B val k
      repNGo B val rem (k + 1) (pos + 2 ^ k) (lrem / 2) (acc + (blk <<< (B * pos)))
    else
      repNGo B val rem (k + 1) pos (lrem / 2) acc

private def repN (B val L : ℕ) : ℕ :=
  repNGo B val 20 0 0 L 0

private lemma shiftLeft_eq_mul_pow (x k : ℕ) : x <<< k = x * 2 ^ k := Nat.shiftLeft_eq x k

private lemma repPow2_eq (B val k : ℕ) :
    repPow2 B val k = ∑ i ∈ Finset.range (2 ^ k), val * 2 ^ (B * i) := by
  induction k with
  | zero => simp [repPow2]
  | succ k ih =>
    simp only [repPow2, ih, shiftLeft_eq_mul_pow]
    rw [pow_succ', two_mul, Finset.sum_range_add, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc, ← pow_add]
    congr 2; ring

private lemma repNGo_eq (B val rem k pos lrem acc : ℕ) (hl : lrem < 2 ^ rem) :
    repNGo B val rem k pos lrem acc =
      acc + ∑ i ∈ Finset.range (lrem * 2 ^ k), val * 2 ^ (B * (pos + i)) := by
  induction rem generalizing k pos lrem acc with
  | zero =>
    have : lrem = 0 := by omega
    subst this; simp [repNGo]
  | succ rem ih =>
    unfold repNGo
    by_cases h0 : lrem = 0
    · simp [h0]
    · have h0b : (lrem == 0) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte]
      have hl' : lrem / 2 < 2 ^ rem := by
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 2)]
        simpa [pow_succ] using hl
      by_cases hodd : lrem % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte]
        rw [ih (k + 1) (pos + 2 ^ k) (lrem / 2) _ hl']
        rw [repPow2_eq, shiftLeft_eq_mul_pow, Finset.sum_mul]
        have hsplit : lrem * 2 ^ k = 2 ^ k + (lrem / 2) * 2 ^ (k + 1) := by
          have : lrem = 2 * (lrem / 2) + 1 := by omega
          conv_lhs => rw [this]
          rw [add_mul, one_mul, pow_succ']; ring
        rw [hsplit, Finset.sum_range_add, ← add_assoc]
        congr 1
        · congr 1
          apply Finset.sum_congr rfl
          intro i _
          rw [mul_assoc, ← pow_add]; congr 2; ring
        · apply Finset.sum_congr rfl
          intro i _; congr 2; ring
      · have hmod0 : lrem % 2 = 0 := by omega
        have hfalse : (lrem % 2 == 1) = false := by simp [hmod0]
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        rw [ih (k + 1) pos (lrem / 2) acc hl']
        have heq : (lrem / 2) * 2 ^ (k + 1) = lrem * 2 ^ k := by
          have : lrem = 2 * (lrem / 2) := by omega
          conv_rhs => rw [this]
          rw [pow_succ']; ring
        rw [heq]

private lemma repN_eq (B val L : ℕ) (hL : L < 2 ^ 20) :
    repN B val L = ∑ i ∈ Finset.range L, val * 2 ^ (B * i) := by
  unfold repN
  rw [repNGo_eq B val 20 0 0 L 0 hL]
  simp

private lemma packed_lt (B L : ℕ) (f : ℕ → ℕ) (hf : ∀ i < L, f i < 2 ^ B) :
    ∑ i ∈ Finset.range L, f i * 2 ^ (B * i) < 2 ^ (B * L) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih (fun i hi => hf i (by omega))
    have h2 := hf L (by omega)
    have hpow : 2 ^ (B * (L + 1)) = 2 ^ B * 2 ^ (B * L) := by
      rw [← pow_add]; congr 1; ring
    rw [hpow]
    have h3 : (f L + 1) * 2 ^ (B * L) ≤ 2 ^ B * 2 ^ (B * L) :=
      Nat.mul_le_mul_right _ h2
    linarith

private lemma packed_digit (B L : ℕ) (f : ℕ → ℕ) (hf : ∀ i < L, f i < 2 ^ B)
    (k : ℕ) (hk : k < L) :
    ((∑ i ∈ Finset.range L, f i * 2 ^ (B * i)) / 2 ^ (B * k)) % 2 ^ B = f k := by
  have hsplit1 : Finset.range L = Finset.range k ∪ Finset.Ico k L := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range k) (Finset.Ico k L) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2; omega
  rw [hsplit1, Finset.sum_union hdisj]
  have hlo : ∑ i ∈ Finset.range k, f i * 2 ^ (B * i) < 2 ^ (B * k) :=
    packed_lt B k f (fun i hi => hf i (by omega))
  have hhi_fac : ∑ i ∈ Finset.Ico k L, f i * 2 ^ (B * i) =
      2 ^ (B * k) * (f k + 2 ^ B * ∑ j ∈ Finset.range (L - k - 1), f (k + 1 + j) * 2 ^ (B * j)) := by
    have hIco : Finset.Ico k L = insert k (Finset.Ico (k + 1) L) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp)]
    have hshift : ∑ i ∈ Finset.Ico (k + 1) L, f i * 2 ^ (B * i) =
        ∑ j ∈ Finset.range (L - k - 1), f (k + 1 + j) * 2 ^ (B * (k + 1 + j)) := by
      apply Finset.sum_bij (fun i _ => i - (k + 1))
      · intro i hi; simp only [Finset.mem_Ico] at hi; simp; omega
      · intro i1 hi1 i2 hi2 h; simp only [Finset.mem_Ico] at hi1 hi2; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        exact ⟨k + 1 + j, by simp; omega, by omega⟩
      · intro i hi; simp only [Finset.mem_Ico] at hi
        have : k + 1 + (i - (k + 1)) = i := by omega
        rw [this]
    rw [hshift, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro j _
      have : 2 ^ (B * (k + 1 + j)) = 2 ^ (B * k) * (2 ^ B * 2 ^ (B * j)) := by
        rw [← pow_add, ← pow_add]; congr 1; ring
      rw [this]; ring
  rw [hhi_fac, add_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlo, add_zero,
      add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (hf k hk)]

private lemma packed_testBit (B L : ℕ) (f : ℕ → ℕ) (hf : ∀ i < L, f i < 2 ^ B)
    (k b : ℕ) (hk : k < L) (hb : b < B) :
    (∑ i ∈ Finset.range L, f i * 2 ^ (B * i)).testBit (B * k + b) = (f k).testBit b := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have h1 : (∑ i ∈ Finset.range L, f i * 2 ^ (B * i)) / 2 ^ (B * k + b) =
      ((∑ i ∈ Finset.range L, f i * 2 ^ (B * i)) / 2 ^ (B * k)) / 2 ^ b := by
    rw [pow_add, Nat.div_div_eq_div_mul]
  rw [h1]
  have hmod : (((∑ i ∈ Finset.range L, f i * 2 ^ (B * i)) / 2 ^ (B * k)) / 2 ^ b) % 2 =
      ((((∑ i ∈ Finset.range L, f i * 2 ^ (B * i)) / 2 ^ (B * k)) % 2 ^ B) / 2 ^ b) % 2 := by
    have hB : 2 ^ B = 2 ^ b * 2 * 2 ^ (B - b - 1) := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    set X := (∑ i ∈ Finset.range L, f i * 2 ^ (B * i)) / 2 ^ (B * k)
    have hX := Nat.div_add_mod X (2 ^ B)
    have : X / 2 ^ b = 2 * 2 ^ (B - b - 1) * (X / 2 ^ B) + (X % 2 ^ B) / 2 ^ b := by
      conv_lhs => rw [← hX]
      rw [show 2 ^ B * (X / 2 ^ B) = 2 ^ b * (2 * 2 ^ (B - b - 1) * (X / 2 ^ B)) by
        rw [hB]; ring]
      rw [Nat.mul_add_div (by positivity)]
    rw [this, show 2 * 2 ^ (B - b - 1) * (X / 2 ^ B) = 2 * (2 ^ (B - b - 1) * (X / 2 ^ B)) by ring,
        Nat.mul_add_mod]
  rw [hmod, packed_digit B L f hf k hk]

/-- Bitwise AND with `(1 <<< N) - 1` is `mod 2^N`. -/
private lemma land_pow_two_sub_one (x N : ℕ) : x &&& ((1 <<< N) - 1) = x % 2 ^ N := by
  rw [shiftLeft_eq_mul_pow, one_mul, Nat.and_two_pow_sub_one_eq_mod]

private lemma packed_mod_prefix (B L d : ℕ) (f : ℕ → ℕ) (hf : ∀ i < L, f i < 2 ^ B) (hd : d ≤ L) :
    (∑ i ∈ Finset.range L, f i * 2 ^ (B * i)) % 2 ^ (B * d) =
      ∑ i ∈ Finset.range d, f i * 2 ^ (B * i) := by
  have hsplit : Finset.range L = Finset.range d ∪ Finset.Ico d L := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range d) (Finset.Ico d L) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hhi : 2 ^ (B * d) ∣ ∑ i ∈ Finset.Ico d L, f i * 2 ^ (B * i) := by
    apply Finset.dvd_sum
    intro i hi
    simp only [Finset.mem_Ico] at hi
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (Nat.mul_le_mul_left B hi.1)) _
  obtain ⟨q, hq⟩ := hhi
  rw [hq, add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (packed_lt B d f (fun i hi => hf i (by omega)))]


/-- `q`-Pochhammer symbol `(q^s; q^s)_m = ∏_{i=0}^{m-1} (1 - q^(s*(i+1)))` over any `CommRing`. -/
private def qfac {R : Type*} [CommRing R] (q : R) (s m : ℕ) : R :=
  ∏ i ∈ Finset.range m, (1 - q ^ (s * (i + 1)))

private lemma qfac_zero {R : Type*} [CommRing R] (q : R) (s : ℕ) : qfac q s 0 = 1 := by
  simp [qfac]

private lemma qfac_succ {R : Type*} [CommRing R] (q : R) (s m : ℕ) :
    qfac q s (m + 1) = qfac q s m * (1 - q ^ (s * (m + 1))) := by
  simp [qfac, Finset.prod_range_succ]

private lemma qfac_ne_zero {K : Type*} [Field K] (q : K) (hreg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0)
    (s m : ℕ) (hs : s ≠ 0) : qfac q s m ≠ 0 := by
  unfold qfac
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hreg _ (by positivity)

private lemma qfac_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q : R) (s m : ℕ) :
    f (qfac q s m) = qfac (f q) s m := by
  simp [qfac]

/-- Trisection polynomials `A_n, B_n, C_n : Polynomial ℤ` of `borweinPoly n`. -/
private noncomputable def polyA (n : ℕ) : Polynomial ℤ :=
  ∑ m ∈ Finset.range (n ^ 2 + 1), Polynomial.monomial m ((borweinPoly n).coeff (3 * m))

private noncomputable def polyB (n : ℕ) : Polynomial ℤ :=
  ∑ m ∈ Finset.range (n ^ 2 + 1), Polynomial.monomial m (-((borweinPoly n).coeff (3 * m + 1)))

private noncomputable def polyC (n : ℕ) : Polynomial ℤ :=
  ∑ m ∈ Finset.range (n ^ 2 + 1), Polynomial.monomial m (-((borweinPoly n).coeff (3 * m + 2)))

private lemma polyA_coeff (n m : ℕ) : (polyA n).coeff m = (borweinPoly n).coeff (3 * m) := by
  unfold polyA
  rw [Polynomial.finsetSum_coeff]
  by_cases hm : m < n ^ 2 + 1
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hb; simp [Polynomial.coeff_monomial, hb]
    · intro h; exact absurd (Finset.mem_range.mpr hm) h
  · rw [Finset.sum_eq_zero]
    · exact (borweinPoly_coeff_eq_zero_of_gt n (3 * m) (by omega)).symm
    · intro b hb; simp only [Finset.mem_range] at hb
      simp [Polynomial.coeff_monomial, show b ≠ m by omega]

private lemma polyB_coeff (n m : ℕ) : (polyB n).coeff m = -((borweinPoly n).coeff (3 * m + 1)) := by
  unfold polyB
  rw [Polynomial.finsetSum_coeff]
  by_cases hm : m < n ^ 2 + 1
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hb; simp [Polynomial.coeff_monomial, hb]
    · intro h; exact absurd (Finset.mem_range.mpr hm) h
  · rw [Finset.sum_eq_zero]
    · rw [borweinPoly_coeff_eq_zero_of_gt n (3 * m + 1) (by omega)]; simp
    · intro b hb; simp only [Finset.mem_range] at hb
      simp [Polynomial.coeff_monomial, show b ≠ m by omega]

private lemma polyC_coeff (n m : ℕ) : (polyC n).coeff m = -((borweinPoly n).coeff (3 * m + 2)) := by
  unfold polyC
  rw [Polynomial.finsetSum_coeff]
  by_cases hm : m < n ^ 2 + 1
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hb; simp [Polynomial.coeff_monomial, hb]
    · intro h; exact absurd (Finset.mem_range.mpr hm) h
  · rw [Finset.sum_eq_zero]
    · rw [borweinPoly_coeff_eq_zero_of_gt n (3 * m + 2) (by omega)]; simp
    · intro b hb; simp only [Finset.mem_range] at hb
      simp [Polynomial.coeff_monomial, show b ≠ m by omega]

private lemma polyA_zero : polyA 0 = 1 := by
  ext m; rw [polyA_coeff, borweinPoly_zero, Polynomial.coeff_one, Polynomial.coeff_one]
  by_cases hm : m = 0 <;> simp [hm]

private lemma polyB_zero : polyB 0 = 0 := by
  ext m; rw [polyB_coeff, borweinPoly_zero, Polynomial.coeff_one]
  simp

private lemma polyC_zero : polyC 0 = 0 := by
  ext m; rw [polyC_coeff, borweinPoly_zero, Polynomial.coeff_one]
  simp

private lemma borweinPoly_succ_coeff (n k : ℕ) :
    (borweinPoly (n + 1)).coeff k =
      (borweinPoly n).coeff k
      - (if 3 * n + 1 ≤ k then (borweinPoly n).coeff (k - (3 * n + 1)) else 0)
      - (if 3 * n + 2 ≤ k then (borweinPoly n).coeff (k - (3 * n + 2)) else 0)
      + (if 6 * n + 3 ≤ k then (borweinPoly n).coeff (k - (6 * n + 3)) else 0) := by
  rw [borweinPoly_succ, ← mul_assoc, coeff_mul_one_sub_X_pow]
  simp only [coeff_mul_one_sub_X_pow]
  split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> try omega
  all_goals
    try (rw [show k - (3 * n + 2) - (3 * n + 1) = k - (6 * n + 3) by omega])
    ring

private lemma polyA_succ (n : ℕ) :
    polyA (n + 1) = (1 + Polynomial.X ^ (2 * n + 1)) * polyA n
      + Polynomial.X ^ (n + 1) * polyB n + Polynomial.X ^ (n + 1) * polyC n := by
  ext m
  rw [polyA_coeff, borweinPoly_succ_coeff]
  simp only [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul',
    polyA_coeff, polyB_coeff, polyC_coeff]
  have h1 : 3 * n + 1 ≤ 3 * m ↔ n + 1 ≤ m := by omega
  have h2 : 3 * n + 2 ≤ 3 * m ↔ n + 1 ≤ m := by omega
  have h3 : 6 * n + 3 ≤ 3 * m ↔ 2 * n + 1 ≤ m := by omega
  simp only [h1, h2, h3]
  split_ifs with ha hb
  · rw [show 3 * m - (3 * n + 1) = 3 * (m - (n + 1)) + 2 by omega,
        show 3 * m - (3 * n + 2) = 3 * (m - (n + 1)) + 1 by omega,
        show 3 * m - (6 * n + 3) = 3 * (m - (2 * n + 1)) by omega]
    ring
  · rw [show 3 * m - (3 * n + 1) = 3 * (m - (n + 1)) + 2 by omega,
        show 3 * m - (3 * n + 2) = 3 * (m - (n + 1)) + 1 by omega]
    ring
  · omega
  · ring

private lemma polyB_succ (n : ℕ) :
    polyB (n + 1) = (1 + Polynomial.X ^ (2 * n + 1)) * polyB n
      + Polynomial.X ^ n * polyA n - Polynomial.X ^ (n + 1) * polyC n := by
  ext m
  rw [polyB_coeff, borweinPoly_succ_coeff]
  simp only [add_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_add,
    Polynomial.coeff_X_pow_mul', polyA_coeff, polyB_coeff, polyC_coeff]
  have h1 : 3 * n + 1 ≤ 3 * m + 1 ↔ n ≤ m := by omega
  have h2 : 3 * n + 2 ≤ 3 * m + 1 ↔ n + 1 ≤ m := by omega
  have h3 : 6 * n + 3 ≤ 3 * m + 1 ↔ 2 * n + 1 ≤ m := by omega
  simp only [h1, h2, h3]
  split_ifs with ha hb hc <;> try omega
  · rw [show 3 * m + 1 - (3 * n + 1) = 3 * (m - n) by omega,
        show 3 * m + 1 - (3 * n + 2) = 3 * (m - (n + 1)) + 2 by omega,
        show 3 * m + 1 - (6 * n + 3) = 3 * (m - (2 * n + 1)) + 1 by omega]
    ring
  · rw [show 3 * m + 1 - (3 * n + 1) = 3 * (m - n) by omega,
        show 3 * m + 1 - (3 * n + 2) = 3 * (m - (n + 1)) + 2 by omega]
    ring
  · rw [show 3 * m + 1 - (3 * n + 1) = 3 * (m - n) by omega]
    ring

private lemma polyC_succ (n : ℕ) :
    polyC (n + 1) = (1 + Polynomial.X ^ (2 * n + 1)) * polyC n
      + Polynomial.X ^ n * polyA n - Polynomial.X ^ n * polyB n := by
  ext m
  rw [polyC_coeff, borweinPoly_succ_coeff]
  simp only [add_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_add,
    Polynomial.coeff_X_pow_mul', polyA_coeff, polyB_coeff, polyC_coeff]
  have h1 : 3 * n + 1 ≤ 3 * m + 2 ↔ n ≤ m := by omega
  have h2 : 3 * n + 2 ≤ 3 * m + 2 ↔ n ≤ m := by omega
  have h3 : 6 * n + 3 ≤ 3 * m + 2 ↔ 2 * n + 1 ≤ m := by omega
  simp only [h1, h2, h3]
  split_ifs with ha hb <;> try omega
  · rw [show 3 * m + 2 - (3 * n + 1) = 3 * (m - n) + 1 by omega,
        show 3 * m + 2 - (3 * n + 2) = 3 * (m - n) by omega,
        show 3 * m + 2 - (6 * n + 3) = 3 * (m - (2 * n + 1)) + 2 by omega]
    ring
  · rw [show 3 * m + 2 - (3 * n + 1) = 3 * (m - n) + 1 by omega,
        show 3 * m + 2 - (3 * n + 2) = 3 * (m - n) by omega]
    ring

/- ### Andrews's Theorem 4.1 over any field `K` with regular `q : K` -/

private def termA {K : Type*} [Field K] (q : K) (n j : ℕ) : K :=
  if n = 0 then (if j = 0 then 1 else 0)
  else if 3 * j ≤ n then
    q ^ (3 * j ^ 2) * (1 - q ^ (2 * n)) * qfac q 3 (n - j - 1) * qfac q 1 (3 * j) /
      (qfac q 1 (n - 3 * j) * qfac q 3 (2 * j) * qfac q 3 j)
  else 0

private def termB {K : Type*} [Field K] (q : K) (n j : ℕ) : K :=
  if 3 * j + 1 = n then
    q ^ (3 * j ^ 2 + 3 * j) * qfac q 1 (3 * j) / qfac q 3 j
  else if 3 * j + 1 < n then
    q ^ (3 * j ^ 2 + 3 * j) * (1 - q ^ (3 * j + 2) + q ^ (n + 1) - q ^ (n + 3 * j + 2)) *
      qfac q 3 (n - j - 1) * qfac q 1 (3 * j) /
      (qfac q 1 (n - 3 * j - 1) * qfac q 3 (2 * j + 1) * qfac q 3 j)
  else 0

private def termC {K : Type*} [Field K] (q : K) (n j : ℕ) : K :=
  if 3 * j + 1 = n then
    q ^ (3 * j ^ 2 + 3 * j) * qfac q 1 (3 * j) / qfac q 3 j
  else if 3 * j + 1 < n then
    q ^ (3 * j ^ 2 + 3 * j) * (1 - q ^ (3 * j + 1) + q ^ n - q ^ (n + 3 * j + 2)) *
      qfac q 3 (n - j - 1) * qfac q 1 (3 * j) /
      (qfac q 1 (n - 3 * j - 1) * qfac q 3 (2 * j + 1) * qfac q 3 j)
  else 0

private def certGA {K : Type*} [Field K] (q : K) (n j : ℕ) : K :=
  if 3 * j + 3 ≤ n then
    -(q ^ (3 * j ^ 2 + 3 * j + n)) * qfac q 3 (n - j - 2) * qfac q 1 (3 * j + 2) /
      (qfac q 1 (n - 3 * j - 3) * qfac q 3 (2 * j + 1) * qfac q 3 j)
  else 0

private lemma termA_eq_zero {K : Type*} [Field K] (q : K) {n j : ℕ} (hn : n ≠ 0) (h : n < 3 * j) :
    termA q n j = 0 := by
  unfold termA; rw [if_neg hn, if_neg (by omega)]

private lemma termA_eq {K : Type*} [Field K] (q : K) {n j : ℕ} (hn : n ≠ 0) (h : 3 * j ≤ n) :
    termA q n j =
      q ^ (3 * j ^ 2) * (1 - q ^ (2 * n)) * qfac q 3 (n - j - 1) * qfac q 1 (3 * j) /
        (qfac q 1 (n - 3 * j) * qfac q 3 (2 * j) * qfac q 3 j) := by
  unfold termA; rw [if_neg hn, if_pos h]

private lemma termB_eq_zero {K : Type*} [Field K] (q : K) {n j : ℕ} (h : n < 3 * j + 1) :
    termB q n j = 0 := by
  unfold termB; rw [if_neg (by omega), if_neg (by omega)]

private lemma termB_eq_edge {K : Type*} [Field K] (q : K) {n j : ℕ} (h : 3 * j + 1 = n) :
    termB q n j = q ^ (3 * j ^ 2 + 3 * j) * qfac q 1 (3 * j) / qfac q 3 j := by
  unfold termB; rw [if_pos h]

private lemma termB_eq_lt {K : Type*} [Field K] (q : K) {n j : ℕ} (h : 3 * j + 1 < n) :
    termB q n j =
      q ^ (3 * j ^ 2 + 3 * j) * (1 - q ^ (3 * j + 2) + q ^ (n + 1) - q ^ (n + 3 * j + 2)) *
        qfac q 3 (n - j - 1) * qfac q 1 (3 * j) /
        (qfac q 1 (n - 3 * j - 1) * qfac q 3 (2 * j + 1) * qfac q 3 j) := by
  unfold termB; rw [if_neg (by omega), if_pos h]

private lemma termC_eq_zero {K : Type*} [Field K] (q : K) {n j : ℕ} (h : n < 3 * j + 1) :
    termC q n j = 0 := by
  unfold termC; rw [if_neg (by omega), if_neg (by omega)]

private lemma termC_eq_edge {K : Type*} [Field K] (q : K) {n j : ℕ} (h : 3 * j + 1 = n) :
    termC q n j = q ^ (3 * j ^ 2 + 3 * j) * qfac q 1 (3 * j) / qfac q 3 j := by
  unfold termC; rw [if_pos h]

private lemma termC_eq_lt {K : Type*} [Field K] (q : K) {n j : ℕ} (h : 3 * j + 1 < n) :
    termC q n j =
      q ^ (3 * j ^ 2 + 3 * j) * (1 - q ^ (3 * j + 1) + q ^ n - q ^ (n + 3 * j + 2)) *
        qfac q 3 (n - j - 1) * qfac q 1 (3 * j) /
        (qfac q 1 (n - 3 * j - 1) * qfac q 3 (2 * j + 1) * qfac q 3 j) := by
  unfold termC; rw [if_neg (by omega), if_pos h]

private lemma certGA_eq_zero {K : Type*} [Field K] (q : K) {n j : ℕ} (h : n < 3 * j + 3) :
    certGA q n j = 0 := by
  unfold certGA; rw [if_neg (by omega)]

private lemma certGA_eq {K : Type*} [Field K] (q : K) {n j : ℕ} (h : 3 * j + 3 ≤ n) :
    certGA q n j =
      -(q ^ (3 * j ^ 2 + 3 * j + n)) * qfac q 3 (n - j - 2) * qfac q 1 (3 * j + 2) /
        (qfac q 1 (n - 3 * j - 3) * qfac q 3 (2 * j + 1) * qfac q 3 j) := by
  unfold certGA; rw [if_pos h]

private lemma termB_step {K : Type*} [Field K] (q : K)
    (hreg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) (n j : ℕ) :
    termB q (n + 1) j = (1 + q ^ (2 * n + 1)) * termB q n j + q ^ n * termA q n j -
      q ^ (n + 1) * termC q n j := by
  by_cases hn0 : n = 0
  · subst hn0
    by_cases hj : j = 0
    · subst hj; simp [termA, termB, termC, qfac]
    · rw [termB_eq_zero q (by omega), termB_eq_zero q (by omega), termC_eq_zero q (by omega)]
      simp [termA, hj]
  · have hcases : 3 * j > n ∨ 3 * j = n ∨ 3 * j + 1 = n ∨ 3 * j + 1 < n := by omega
    rcases hcases with hc | hc | hc | hc
    · rw [termB_eq_zero q (by omega), termB_eq_zero q (by omega),
          termA_eq_zero q hn0 (by omega), termC_eq_zero q (by omega)]
      ring
    · subst hc
      rw [termB_eq_edge q (by omega), termB_eq_zero q (by omega),
          termA_eq q hn0 (by omega), termC_eq_zero q (by omega)]
      rw [show 3 * j - 3 * j = 0 by omega, show 3 * j - j - 1 = 2 * j - 1 by omega, qfac_zero]
      have h2j : 2 * j = (2 * j - 1) + 1 := by omega
      have h1 : qfac q 3 (2 * j) = qfac q 3 (2 * j - 1) * (1 - q ^ (2 * (3 * j))) := by
        have := qfac_succ q 3 (2 * j - 1)
        rw [← h2j] at this
        simpa [show 3 * (2 * j) = 2 * (3 * j) by ring] using this
      rw [h1]
      have hf1 := qfac_ne_zero q hreg 3 (2 * j - 1) (by omega)
      have hf2 := qfac_ne_zero q hreg 3 j (by omega)
      have hf3 := hreg (2 * (3 * j)) (by omega)
      rw [pow_add]
      field_simp [hf1, hf2, hf3]
      ring
    · subst hc
      rw [termB_eq_lt q (by omega), termB_eq_edge q rfl,
          termA_eq q hn0 (by omega), termC_eq_edge q rfl]
      rw [show 3 * j + 1 + 1 - j - 1 = 2 * j + 1 by omega,
          show 3 * j + 1 + 1 - 3 * j - 1 = 1 by omega,
          show 3 * j + 1 - j - 1 = 2 * j by omega,
          show 3 * j + 1 - 3 * j = 1 by omega]
      rw [qfac_succ q 3 (2 * j), qfac_succ q 1 0, qfac_zero]
      have hf1 := qfac_ne_zero q hreg 3 (2 * j) (by omega)
      have hf2 := qfac_ne_zero q hreg 3 j (by omega)
      have hf3 := hreg (6 * j + 3) (by omega)
      have hf4 : 1 - q ≠ 0 := by simpa using hreg 1 (by omega)
      simp only [show 1 * (0 + 1) = 1 by rfl, pow_one,
        show 2 * (3 * j + 1) = 6 * j + 2 by ring, show 3 * (2 * j + 1) = 6 * j + 3 by ring,
        show 3 * j + 1 + 1 + 1 = 3 * j + 3 by ring,
        show 3 * j + 1 + 1 + 3 * j + 2 = 6 * j + 4 by ring,
        show 3 * j + 1 + 1 = 3 * j + 2 by ring]
      field_simp [hf1, hf2, hf3, hf4]
      rw [show 6 * j + 4 = 3 * j + 3 * j + 4 by ring,
          show 6 * j + 3 = 3 * j + 3 * j + 3 by ring,
          show 6 * j + 2 = 3 * j + 3 * j + 2 by ring]
      simp only [pow_add, pow_one]
      ring
    · rw [termB_eq_lt q (by omega), termB_eq_lt q hc,
          termA_eq q hn0 (by omega), termC_eq_lt q hc]
      set u := n - j - 1
      set v := n - 3 * j - 1
      have hu : n + 1 - j - 1 = u + 1 := by omega
      have hv1 : n + 1 - 3 * j - 1 = v + 1 := by omega
      have hv2 : n - 3 * j = v + 1 := by omega
      rw [hu, hv1, hv2, qfac_succ q 3 u, qfac_succ q 1 v, qfac_succ q 3 (2 * j)]
      have h3u : 3 * (u + 1) = 3 * n - 3 * j := by omega
      have hv1' : 1 * (v + 1) = n - 3 * j := by omega
      have h2j1 : 3 * (2 * j + 1) = 6 * j + 3 := by omega
      rw [h3u, hv1', h2j1]
      have hf1 := qfac_ne_zero q hreg 1 v (by omega)
      have hf2 := qfac_ne_zero q hreg 3 (2 * j) (by omega)
      have hf3 := qfac_ne_zero q hreg 3 j (by omega)
      have hf4 := hreg (n - 3 * j) (by omega)
      have hf5 := hreg (6 * j + 3) (by omega)
      have hac : q ^ (3 * j) * q ^ (n - 3 * j) = q ^ n := by rw [← pow_add]; congr 1; omega
      have hq3u : q ^ (3 * n - 3 * j) = q ^ n * q ^ n * q ^ (n - 3 * j) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hq2n : q ^ (2 * n) = q ^ n * q ^ n := by rw [← pow_add]; congr 1; omega
      have hq2n1 : q ^ (2 * n + 1) = q * (q ^ n * q ^ n) := by rw [← pow_add, ← pow_succ']; congr 1; omega
      have hqn1 : q ^ (n + 1) = q * q ^ n := by rw [pow_succ']
      have hqn2 : q ^ (n + 1 + 1) = q ^ 2 * q ^ n := by rw [← pow_add]; congr 1; omega
      have hq3j2 : q ^ (3 * j + 2) = q ^ 2 * q ^ (3 * j) := by rw [← pow_add]; congr 1; omega
      have hq3j1 : q ^ (3 * j + 1) = q * q ^ (3 * j) := by rw [pow_succ']
      have hq6j3 : q ^ (6 * j + 3) = q ^ 3 * (q ^ (3 * j) * q ^ (3 * j)) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hqn3j2 : q ^ (n + 3 * j + 2) = q ^ 2 * q ^ n * q ^ (3 * j) := by
        rw [mul_assoc, ← pow_add, ← pow_add]; congr 1; omega
      have hqn13j2 : q ^ (n + 1 + 3 * j + 2) = q ^ 3 * q ^ n * q ^ (3 * j) := by
        rw [mul_assoc, ← pow_add, ← pow_add]; congr 1; omega
      have hqnb : q ^ (3 * j ^ 2 + 3 * j) = q ^ (3 * j ^ 2) * q ^ (3 * j) := by rw [pow_add]
      field_simp [hf1, hf2, hf3, hf4, hf5]
      rw [hq3u, hq2n, hq2n1, hqn2, hqn1, hq3j2, hq3j1, hq6j3, hqn3j2, hqn13j2, hqnb, ← hac]
      ring

private lemma termC_step {K : Type*} [Field K] (q : K)
    (hreg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) (n j : ℕ) :
    termC q (n + 1) j = (1 + q ^ (2 * n + 1)) * termC q n j + q ^ n * termA q n j -
      q ^ n * termB q n j := by
  by_cases hn0 : n = 0
  · subst hn0
    by_cases hj : j = 0
    · subst hj; simp [termA, termB, termC, qfac]
    · rw [termC_eq_zero q (by omega), termC_eq_zero q (by omega), termB_eq_zero q (by omega)]
      simp [termA, hj]
  · have hcases : 3 * j > n ∨ 3 * j = n ∨ 3 * j + 1 = n ∨ 3 * j + 1 < n := by omega
    rcases hcases with hc | hc | hc | hc
    · rw [termC_eq_zero q (by omega), termC_eq_zero q (by omega),
          termA_eq_zero q hn0 (by omega), termB_eq_zero q (by omega)]
      ring
    · subst hc
      rw [termC_eq_edge q (by omega), termC_eq_zero q (by omega),
          termA_eq q hn0 (by omega), termB_eq_zero q (by omega)]
      rw [show 3 * j - 3 * j = 0 by omega, show 3 * j - j - 1 = 2 * j - 1 by omega, qfac_zero]
      have h2j : 2 * j = (2 * j - 1) + 1 := by omega
      have h1 : qfac q 3 (2 * j) = qfac q 3 (2 * j - 1) * (1 - q ^ (2 * (3 * j))) := by
        have := qfac_succ q 3 (2 * j - 1)
        rw [← h2j] at this
        simpa [show 3 * (2 * j) = 2 * (3 * j) by ring] using this
      rw [h1]
      have hf1 := qfac_ne_zero q hreg 3 (2 * j - 1) (by omega)
      have hf2 := qfac_ne_zero q hreg 3 j (by omega)
      have hf3 := hreg (2 * (3 * j)) (by omega)
      rw [pow_add]
      field_simp [hf1, hf2, hf3]
      ring
    · subst hc
      rw [termC_eq_lt q (by omega), termC_eq_edge q rfl,
          termA_eq q hn0 (by omega), termB_eq_edge q rfl]
      rw [show 3 * j + 1 + 1 - j - 1 = 2 * j + 1 by omega,
          show 3 * j + 1 + 1 - 3 * j - 1 = 1 by omega,
          show 3 * j + 1 - j - 1 = 2 * j by omega,
          show 3 * j + 1 - 3 * j = 1 by omega]
      rw [qfac_succ q 3 (2 * j), qfac_succ q 1 0, qfac_zero]
      have hf1 := qfac_ne_zero q hreg 3 (2 * j) (by omega)
      have hf2 := qfac_ne_zero q hreg 3 j (by omega)
      have hf3 := hreg (6 * j + 3) (by omega)
      have hf4 : 1 - q ≠ 0 := by simpa using hreg 1 (by omega)
      simp only [show 1 * (0 + 1) = 1 by rfl, pow_one,
        show 2 * (3 * j + 1) = 6 * j + 2 by ring, show 3 * (2 * j + 1) = 6 * j + 3 by ring,
        show 3 * j + 1 + 1 + 3 * j + 2 = 6 * j + 4 by ring,
        show 3 * j + 1 + 1 = 3 * j + 2 by ring]
      field_simp [hf1, hf2, hf3, hf4]
      rw [show 6 * j + 4 = 3 * j + 3 * j + 4 by ring,
          show 6 * j + 3 = 3 * j + 3 * j + 3 by ring,
          show 6 * j + 2 = 3 * j + 3 * j + 2 by ring]
      simp only [pow_add, pow_one]
      ring
    · rw [termC_eq_lt q (by omega), termC_eq_lt q hc,
          termA_eq q hn0 (by omega), termB_eq_lt q hc]
      set u := n - j - 1
      set v := n - 3 * j - 1
      have hu : n + 1 - j - 1 = u + 1 := by omega
      have hv1 : n + 1 - 3 * j - 1 = v + 1 := by omega
      have hv2 : n - 3 * j = v + 1 := by omega
      rw [hu, hv1, hv2, qfac_succ q 3 u, qfac_succ q 1 v, qfac_succ q 3 (2 * j)]
      have h3u : 3 * (u + 1) = 3 * n - 3 * j := by omega
      have hv1' : 1 * (v + 1) = n - 3 * j := by omega
      have h2j1 : 3 * (2 * j + 1) = 6 * j + 3 := by omega
      rw [h3u, hv1', h2j1]
      have hf1 := qfac_ne_zero q hreg 1 v (by omega)
      have hf2 := qfac_ne_zero q hreg 3 (2 * j) (by omega)
      have hf3 := qfac_ne_zero q hreg 3 j (by omega)
      have hf4 := hreg (n - 3 * j) (by omega)
      have hf5 := hreg (6 * j + 3) (by omega)
      have hac : q ^ (3 * j) * q ^ (n - 3 * j) = q ^ n := by rw [← pow_add]; congr 1; omega
      have hq3u : q ^ (3 * n - 3 * j) = q ^ n * q ^ n * q ^ (n - 3 * j) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hq2n : q ^ (2 * n) = q ^ n * q ^ n := by rw [← pow_add]; congr 1; omega
      have hq2n1 : q ^ (2 * n + 1) = q * (q ^ n * q ^ n) := by rw [← pow_add, ← pow_succ']; congr 1; omega
      have hqn1 : q ^ (n + 1) = q * q ^ n := by rw [pow_succ']
      have hq3j2 : q ^ (3 * j + 2) = q ^ 2 * q ^ (3 * j) := by rw [← pow_add]; congr 1; omega
      have hq3j1 : q ^ (3 * j + 1) = q * q ^ (3 * j) := by rw [pow_succ']
      have hq6j3 : q ^ (6 * j + 3) = q ^ 3 * (q ^ (3 * j) * q ^ (3 * j)) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hqn3j2 : q ^ (n + 3 * j + 2) = q ^ 2 * q ^ n * q ^ (3 * j) := by
        rw [mul_assoc, ← pow_add, ← pow_add]; congr 1; omega
      have hqn13j2 : q ^ (n + 1 + 3 * j + 2) = q ^ 3 * q ^ n * q ^ (3 * j) := by
        rw [mul_assoc, ← pow_add, ← pow_add]; congr 1; omega
      have hqnb : q ^ (3 * j ^ 2 + 3 * j) = q ^ (3 * j ^ 2) * q ^ (3 * j) := by rw [pow_add]
      field_simp [hf1, hf2, hf3, hf4, hf5]
      rw [hq3u, hq2n, hq2n1, hqn1, hq3j2, hq3j1, hq6j3, hqn3j2, hqn13j2, hqnb, ← hac]
      ring

private def certGAPrev {K : Type*} [Field K] (q : K) (n j : ℕ) : K :=
  if j = 0 then 0 else certGA q n (j - 1)

private lemma certGAPrev_zero {K : Type*} [Field K] (q : K) (n : ℕ) :
    certGAPrev q n 0 = 0 := by
  simp [certGAPrev]

private lemma certGAPrev_ne_zero {K : Type*} [Field K] (q : K) (n : ℕ) {j : ℕ} (hj : j ≠ 0) :
    certGAPrev q n j = certGA q n (j - 1) := by
  simp [certGAPrev, hj]

private lemma termA_step {K : Type*} [Field K] (q : K)
    (hreg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) (n j : ℕ) :
    termA q (n + 1) j - (1 + q ^ (2 * n + 1)) * termA q n j -
      q ^ (n + 1) * (termB q n j + termC q n j) =
      certGA q (n + 1) j - certGAPrev q (n + 1) j := by
  by_cases hn0 : n = 0
  · subst hn0
    by_cases hj : j = 0
    · subst hj
      rw [termA_eq q (by omega) (by omega), termB_eq_zero q (by omega),
          termC_eq_zero q (by omega), certGA_eq_zero q (by omega), certGAPrev_zero]
      have hA0 : termA q 0 0 = 1 := by simp [termA]
      rw [hA0]
      have hf : 1 - q ≠ 0 := by simpa using hreg 1 (by omega)
      simp [qfac]
      field_simp [hf]
      ring
    · rw [termA_eq_zero q (by omega) (by omega), termB_eq_zero q (by omega),
          termC_eq_zero q (by omega), certGA_eq_zero q (by omega),
          certGAPrev_ne_zero q _ hj, certGA_eq_zero q (by omega)]
      have hA0 : termA q 0 j = 0 := by simp [termA, hj]
      rw [hA0]
      ring
  · have hcases : 3 * j > n + 1 ∨ 3 * j = n + 1 ∨ 3 * j = n ∨ 3 * j + 1 = n ∨ 3 * j + 2 ≤ n := by omega
    rcases hcases with hc | hc | hc | hc | hc
    · rw [termA_eq_zero q (by omega) (by omega), termA_eq_zero q hn0 (by omega),
          termB_eq_zero q (by omega), termC_eq_zero q (by omega),
          certGA_eq_zero q (by omega)]
      by_cases hj0 : j = 0
      · subst hj0; omega
      · rw [certGAPrev_ne_zero q _ hj0, certGA_eq_zero q (by omega)]; ring
    · -- 3 * j = n + 1 (so j >= 1)
      have hjne : j ≠ 0 := by omega
      rw [termA_eq q (by omega) (by omega), termA_eq_zero q hn0 (by omega),
          termB_eq_zero q (by omega), termC_eq_zero q (by omega),
          certGA_eq_zero q (by omega), certGAPrev_ne_zero q _ hjne, certGA_eq q (by omega)]
      set j' := j - 1
      have hj : j = j' + 1 := by omega
      have hn : n = 3 * j' + 2 := by omega
      rw [hn, hj]
      rw [show 3 * j' + 2 + 1 - (j' + 1) - 1 = 2 * j' + 1 by omega,
          show 3 * j' + 2 + 1 - 3 * (j' + 1) = 0 by omega,
          show 3 * j' + 2 + 1 - j' - 2 = 2 * j' + 1 by omega,
          show 3 * j' + 2 + 1 - 3 * j' - 3 = 0 by omega,
          show 2 * (j' + 1) = 2 * j' + 2 by ring,
          show 3 * (j' + 1) = 3 * j' + 3 by ring,
          show 2 * (3 * j' + 2 + 1) = 6 * j' + 6 by ring]
      rw [qfac_zero, qfac_succ q 3 (2 * j' + 1), qfac_succ q 3 j', qfac_succ q 1 (3 * j' + 2)]
      simp only [show 3 * (2 * j' + 1 + 1) = 6 * j' + 6 by ring,
        show 1 * (3 * j' + 2 + 1) = 3 * j' + 3 by ring,
        show 3 * (j' + 1) = 3 * j' + 3 by ring]
      have hf1 := qfac_ne_zero q hreg 3 (2 * j' + 1) (by omega)
      have hf2 := qfac_ne_zero q hreg 3 j' (by omega)
      have hf3 := hreg (6 * j' + 6) (by omega)
      have hf4 := hreg (3 * j' + 3) (by omega)
      have hexp : 3 * (j' + 1) ^ 2 = 3 * j' ^ 2 + 3 * j' + (3 * j' + 2 + 1) := by ring
      rw [hexp]
      field_simp [hf1, hf2, hf3, hf4]
      ring
    · -- 3 * j = n (so j >= 1)
      have hjne : j ≠ 0 := by omega
      rw [termA_eq q (by omega) (by omega), termA_eq q hn0 (by omega),
          termB_eq_zero q (by omega), termC_eq_zero q (by omega),
          certGA_eq_zero q (by omega), certGAPrev_ne_zero q _ hjne, certGA_eq q (by omega)]
      set j' := j - 1
      have hj : j = j' + 1 := by omega
      have hn : n = 3 * j' + 3 := by omega
      rw [hn, hj]
      rw [show 3 * j' + 3 + 1 - (j' + 1) - 1 = 2 * j' + 2 by omega,
          show 3 * j' + 3 + 1 - 3 * (j' + 1) = 1 by omega,
          show 3 * j' + 3 - (j' + 1) - 1 = 2 * j' + 1 by omega,
          show 3 * j' + 3 - 3 * (j' + 1) = 0 by omega,
          show 3 * j' + 3 + 1 - j' - 2 = 2 * j' + 2 by omega,
          show 3 * j' + 3 + 1 - 3 * j' - 3 = 1 by omega,
          show 2 * (j' + 1) = 2 * j' + 2 by ring,
          show 3 * (j' + 1) = 3 * j' + 3 by ring]
      rw [qfac_succ q 3 (2 * j' + 1), qfac_succ q 3 j', qfac_succ q 1 (3 * j' + 2),
          qfac_succ q 1 0, qfac_zero]
      simp only [show 3 * (2 * j' + 1 + 1) = 6 * j' + 6 by ring,
        show 1 * (3 * j' + 2 + 1) = 3 * j' + 3 by ring,
        show 3 * (j' + 1) = 3 * j' + 3 by ring,
        show 1 * (0 + 1) = 1 by rfl, pow_one,
        show 2 * (3 * j' + 3 + 1) = 6 * j' + 8 by ring,
        show 2 * (3 * j' + 3) = 6 * j' + 6 by ring]
      have hf1 := qfac_ne_zero q hreg 3 (2 * j' + 1) (by omega)
      have hf2 := qfac_ne_zero q hreg 3 j' (by omega)
      have hf3 := hreg (6 * j' + 6) (by omega)
      have hf4 := hreg (3 * j' + 3) (by omega)
      have hf5 : 1 - q ≠ 0 := by simpa using hreg 1 (by omega)
      have hexp : 3 * j' ^ 2 + 3 * j' + (3 * j' + 3 + 1) = 3 * (j' + 1) ^ 2 + 1 := by ring
      rw [hexp, pow_succ]
      field_simp [hf1, hf2, hf3, hf4, hf5]
      rw [show 6 * j' + 8 = 6 * j' + 6 + 2 by ring,
          show 6 * j' + 7 = 6 * j' + 6 + 1 by ring]
      simp only [pow_add, pow_one]
      ring
    · -- 3 * j + 1 = n
      by_cases hj0 : j = 0
      · subst hj0
        have hn1 : n = 1 := by omega
        subst hn1
        rw [termA_eq q (by omega) (by omega), termA_eq q (by omega) (by omega),
            termB_eq_edge q (by omega), termC_eq_edge q (by omega),
            certGA_eq_zero q (by omega), certGAPrev_zero]
        have hf1 : 1 - q ≠ 0 := by simpa using hreg 1 (by omega)
        have hf2 := hreg 2 (by omega)
        simp [qfac, Finset.prod_range_succ]
        field_simp [hf1, hf2]
        ring
      · rw [termA_eq q (by omega) (by omega), termA_eq q hn0 (by omega),
            termB_eq_edge q hc, termC_eq_edge q hc,
            certGA_eq_zero q (by omega), certGAPrev_ne_zero q _ hj0, certGA_eq q (by omega)]
        set j' := j - 1
        have hj : j = j' + 1 := by omega
        have hn : n = 3 * j' + 4 := by omega
        rw [hn, hj]
        rw [show 3 * j' + 4 + 1 - (j' + 1) - 1 = 2 * j' + 3 by omega,
            show 3 * j' + 4 + 1 - 3 * (j' + 1) = 2 by omega,
            show 3 * j' + 4 - (j' + 1) - 1 = 2 * j' + 2 by omega,
            show 3 * j' + 4 - 3 * (j' + 1) = 1 by omega,
            show 3 * j' + 4 + 1 - j' - 2 = 2 * j' + 3 by omega,
            show 3 * j' + 4 + 1 - 3 * j' - 3 = 2 by omega,
            show 2 * (j' + 1) = 2 * j' + 2 by ring,
            show 3 * (j' + 1) = 3 * j' + 3 by ring]
        rw [qfac_succ q 3 (2 * j' + 2), qfac_succ q 3 (2 * j' + 1), qfac_succ q 3 j',
            qfac_succ q 1 (3 * j' + 2), qfac_succ q 1 1, qfac_succ q 1 0, qfac_zero]
        simp only [show 3 * (2 * j' + 2 + 1) = 6 * j' + 9 by ring,
          show 3 * (2 * j' + 1 + 1) = 6 * j' + 6 by ring,
          show 1 * (3 * j' + 2 + 1) = 3 * j' + 3 by ring,
          show 3 * (j' + 1) = 3 * j' + 3 by ring,
          show 1 * (1 + 1) = 2 by rfl, show 1 * (0 + 1) = 1 by rfl, pow_one,
          show 2 * (3 * j' + 4 + 1) = 6 * j' + 10 by ring,
          show 2 * (3 * j' + 4) = 6 * j' + 8 by ring]
        have hf1 := qfac_ne_zero q hreg 3 (2 * j' + 1) (by omega)
        have hf2 := qfac_ne_zero q hreg 3 j' (by omega)
        have hf3 := hreg (6 * j' + 6) (by omega)
        have hf4 := hreg (3 * j' + 3) (by omega)
        have hf5 : 1 - q ≠ 0 := by simpa using hreg 1 (by omega)
        have hf6 := hreg 2 (by omega)
        have he2 : 3 * j' ^ 2 + 3 * j' + (3 * j' + 4 + 1) = 3 * (j' + 1) ^ 2 + 2 := by ring
        rw [he2]
        field_simp [hf1, hf2, hf3, hf4, hf5, hf6]
        rw [show 6 * j' + 10 = 3 * j' + 3 * j' + 10 by ring,
            show 6 * j' + 9 = 3 * j' + 3 * j' + 9 by ring,
            show 6 * j' + 8 = 3 * j' + 3 * j' + 8 by ring,
            show 6 * j' + 6 = 3 * j' + 3 * j' + 6 by ring,
            show 3 * j' + 4 + 1 = 3 * j' + 5 by ring]
        simp only [pow_add]
        ring
    · -- General case: 3 * j + 2 ≤ n
      by_cases hj0 : j = 0
      · subst hj0
        rw [termA_eq q (by omega) (by omega), termA_eq q hn0 (by omega),
            termB_eq_lt q (by omega), termC_eq_lt q (by omega),
            certGA_eq q (by omega), certGAPrev_zero]
        set u := n - 2
        have hn : n = u + 2 := by omega
        rw [hn]
        simp only [mul_zero, Nat.sub_zero, zero_add]
        rw [show u + 2 + 1 - 1 = u + 2 by omega,
            show u + 2 - 1 = u + 1 by omega,
            show u + 2 + 1 - 2 = u + 1 by omega,
            show u + 2 + 1 - 3 = u by omega]
        rw [qfac_succ q 3 (u + 1), qfac_succ q 1 (u + 2), qfac_succ q 1 (u + 1),
            qfac_succ q 1 u, qfac_succ q 3 0, qfac_succ q 1 1, qfac_succ q 1 0, qfac_zero]
        simp only [Nat.reduceAdd, one_mul, mul_one, qfac_zero,
          show 3 * (u + 1 + 1) = 3 * u + 6 by ring,
          show 1 * (u + 2 + 1) = u + 3 by ring,
          show 1 * (u + 1 + 1) = u + 2 by ring,
          show 1 * (u + 1) = u + 1 by ring,
          show 3 * (0 + 1) = 3 by rfl, show 1 * (1 + 1) = 2 by rfl, show 1 * (0 + 1) = 1 by rfl,
          show 2 * (u + 2 + 1) = 2 * u + 6 by ring,
          show 2 * (u + 2) = 2 * u + 4 by ring]
        have hf1 := qfac_ne_zero q hreg 1 u (by omega)
        have hf2 := hreg (u + 1) (by omega)
        have hf3 := hreg (u + 2) (by omega)
        have hf4 := hreg (u + 3) (by omega)
        have hf5 := hreg 3 (by omega)
        field_simp [hf1, hf2, hf3, hf4, hf5]
        simp only [add_zero, mul_zero, zero_pow (by omega : 2 ≠ 0), pow_zero]
        rw [show 3 * u + 6 = u + u + u + 6 by ring,
            show 2 * u + 6 = u + u + 6 by ring,
            show 2 * u + 5 = u + u + 5 by ring,
            show 2 * u + 4 = u + u + 4 by ring,
            show u + 2 + 1 = u + 3 by ring,
            show u + 2 + 2 = u + 4 by ring]
        simp only [pow_add, pow_one]
        ring
      · -- General case: j >= 1 and 3 * j + 2 <= n
        rw [termA_eq q (by omega) (by omega), termA_eq q hn0 (by omega),
            termB_eq_lt q (by omega), termC_eq_lt q (by omega),
            certGA_eq q (by omega), certGAPrev_ne_zero q _ hj0, certGA_eq q (by omega)]
        set j' := j - 1 with hj'_def
        set v := n - 3 * j - 2
        set u := n - j - 1
        have hj : j = j' + 1 := by omega
        have hn1_j : n + 1 - j - 1 = u + 1 := by omega
        have hn1_3j : n + 1 - 3 * j = v + 3 := by omega
        have hn_3j : n - 3 * j = v + 2 := by omega
        have hn_3j1 : n - 3 * j - 1 = v + 1 := by omega
        have hn1_j2 : n + 1 - j - 2 = u := by omega
        have hn1_3j3 : n + 1 - 3 * j - 3 = v := by omega
        have hn1_jp2 : n + 1 - j' - 2 = u + 1 := by omega
        have hn1_3jp3 : n + 1 - 3 * j' - 3 = v + 3 := by omega
        rw [hn1_j2, hn1_3j3, hn_3j1, hn1_j, hn1_3j, hn_3j, hn1_jp2, hn1_3jp3]
        rw [show 2 * j' + 1 = 2 * j - 1 by omega, show 3 * j' + 2 = 3 * j - 1 by omega]
        have h2j : 2 * j = (2 * j - 1) + 1 := by omega
        have h2j1 : 2 * j + 1 = (2 * j - 1) + 2 := by omega
        have h3j : 3 * j = (3 * j - 1) + 1 := by omega
        have h3j2 : 3 * j + 2 = (3 * j - 1) + 3 := by omega
        have hqfac_j : qfac q 3 j = qfac q 3 j' * (1 - q ^ (3 * j)) := by
          conv_lhs => rw [hj]
          rw [qfac_succ q 3 j', show 3 * (j' + 1) = 3 * j by omega]
        have hqfac_2j : qfac q 3 (2 * j) = qfac q 3 (2 * j - 1) * (1 - q ^ (6 * j)) := by
          conv_lhs => rw [h2j]
          rw [qfac_succ q 3 (2 * j - 1), show 3 * (2 * j - 1 + 1) = 6 * j by omega]
        have hqfac_2j1 : qfac q 3 (2 * j + 1) =
            qfac q 3 (2 * j - 1) * (1 - q ^ (6 * j)) * (1 - q ^ (6 * j + 3)) := by
          rw [qfac_succ q 3 (2 * j), hqfac_2j, show 3 * (2 * j + 1) = 6 * j + 3 by omega]
        have hqfac_3j : qfac q 1 (3 * j) = qfac q 1 (3 * j - 1) * (1 - q ^ (3 * j)) := by
          conv_lhs => rw [h3j]
          rw [qfac_succ q 1 (3 * j - 1), show 1 * (3 * j - 1 + 1) = 3 * j by omega]
        have hqfac_3j2 : qfac q 1 (3 * j + 2) =
            qfac q 1 (3 * j - 1) * (1 - q ^ (3 * j)) * (1 - q ^ (3 * j + 1)) * (1 - q ^ (3 * j + 2)) := by
          rw [qfac_succ q 1 (3 * j + 1), qfac_succ q 1 (3 * j), hqfac_3j,
              show 1 * (3 * j + 1) = 3 * j + 1 by omega, show 1 * (3 * j + 1 + 1) = 3 * j + 2 by omega]
        rw [qfac_succ q 3 u, qfac_succ q 1 (v + 2), qfac_succ q 1 (v + 1), qfac_succ q 1 v,
            hqfac_2j1, hqfac_2j, hqfac_3j2, hqfac_3j, hqfac_j]
        have he_u : 3 * (u + 1) = 3 * n - 3 * j := by omega
        have he_v1 : 1 * (v + 1) = n - 3 * j - 1 := by omega
        have he_v2 : 1 * (v + 1 + 1) = n - 3 * j := by omega
        have he_v3 : 1 * (v + 2 + 1) = n - 3 * j + 1 := by omega
        rw [he_u, he_v1, he_v2, he_v3]
        have hf1 := qfac_ne_zero q hreg 1 v (by omega)
        have hf2 := qfac_ne_zero q hreg 3 (2 * j - 1) (by omega)
        have hf3 := qfac_ne_zero q hreg 3 j' (by omega)
        have hfv1 := hreg (n - 3 * j - 1) (by omega)
        have hfv2 := hreg (n - 3 * j) (by omega)
        have hfv3 := hreg (n - 3 * j + 1) (by omega)
        have hf6j := hreg (6 * j) (by omega)
        have hf6j3 := hreg (6 * j + 3) (by omega)
        have hf3j := hreg (3 * j) (by omega)
        field_simp [hf1, hf2, hf3, hfv1, hfv2, hfv3, hf6j, hf6j3, hf3j]
        have hn_dec : n = 3 * j + (n - 3 * j - 1) + 1 := by omega
        have hqn : q ^ n = q * q ^ (3 * j) * q ^ (n - 3 * j - 1) := by
          conv_lhs => rw [hn_dec]
          simp only [pow_add, pow_one]; ring
        have hqn3j : q ^ (n - 3 * j) = q * q ^ (n - 3 * j - 1) := by
          conv_lhs => rw [show n - 3 * j = (n - 3 * j - 1) + 1 by omega]
          rw [pow_succ']
        have hqn3j1 : q ^ (n - 3 * j + 1) = q ^ 2 * q ^ (n - 3 * j - 1) := by
          conv_lhs => rw [show n - 3 * j + 1 = (n - 3 * j - 1) + 2 by omega]
          rw [pow_add]; ring
        have hq3u : q ^ (3 * n - 3 * j) = q ^ 3 * (q ^ (3 * j)) ^ 2 * (q ^ (n - 3 * j - 1)) ^ 3 := by
          conv_lhs => rw [show 3 * n - 3 * j = 3 + (3 * j) * 2 + (n - 3 * j - 1) * 3 by omega]
          simp only [pow_add, pow_mul]
        have hq6j : q ^ (6 * j) = (q ^ (3 * j)) ^ 2 := by rw [show 6 * j = 3 * j * 2 by ring, pow_mul]
        have hq6j3 : q ^ (6 * j + 3) = q ^ 3 * (q ^ (3 * j)) ^ 2 := by
          rw [pow_add, hq6j]; ring
        have hq2n2 : q ^ (2 * (n + 1)) = q ^ 2 * (q ^ n) ^ 2 := by
          rw [show 2 * (n + 1) = 2 + n * 2 by ring, pow_add, pow_mul]
        have hq2n1 : q ^ (2 * n + 1) = q * (q ^ n) ^ 2 := by
          rw [show 2 * n + 1 = 1 + n * 2 by ring, pow_add, pow_mul, pow_one]
        have hq2n : q ^ (2 * n) = (q ^ n) ^ 2 := by rw [show 2 * n = n * 2 by ring, pow_mul]
        have hqn1 : q ^ (n + 1) = q * q ^ n := by rw [pow_succ']
        have hq3j1 : q ^ (3 * j + 1) = q * q ^ (3 * j) := by rw [pow_succ']
        have hq3j2 : q ^ (3 * j + 2) = q ^ 2 * q ^ (3 * j) := by rw [pow_add]; ring
        have hqn3j2 : q ^ (n + 3 * j + 2) = q ^ 2 * q ^ n * q ^ (3 * j) := by
          rw [show n + 3 * j + 2 = 2 + n + 3 * j by ring, pow_add, pow_add]
        have hqp1 : q ^ (3 * j ^ 2 + 3 * j) = q ^ (3 * j ^ 2) * q ^ (3 * j) := by rw [pow_add]
        have hqp2 : q ^ (3 * j ^ 2 + 3 * j + (n + 1)) = q ^ (3 * j ^ 2) * q ^ (3 * j) * (q * q ^ n) := by
          rw [pow_add, pow_add, pow_add, pow_one]; ring
        have hqp3 : q ^ (3 * j' ^ 2 + 3 * j' + (n + 1)) = q ^ (3 * j ^ 2) * q ^ (n - 3 * j - 1) * q ^ 2 := by
          have hjj : 3 * j' ^ 2 + 3 * j' + 3 * j = 3 * j ^ 2 := by rw [hj]; ring
          have hexp : 3 * j' ^ 2 + 3 * j' + (n + 1) = 3 * j ^ 2 + (n - 3 * j - 1) + 2 := by omega
          rw [hexp, pow_add, pow_add]
        rw [hq3u, hqn3j, hqn3j1, hq6j, hq6j3, hq2n2, hq2n1, hq2n, hqn1, hq3j1, hq3j2, hqn3j2,
            hqp1, hqp2, hqp3, hqn]
        generalize qfac q 3 u = U
        generalize qfac q 1 (3 * j - 1) = R
        generalize q ^ (3 * j ^ 2) = P
        generalize q ^ (3 * j) = A
        generalize q ^ (n - 3 * j - 1) = W
        ring

private lemma telescoping_certGA {K : Type*} [Field K] (q : K) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 2), (certGA q (n + 1) j - certGAPrev q (n + 1) j) = 0 := by
  have hzero : certGA q (n + 1) (n + 1) = 0 := certGA_eq_zero q (by omega)
  have hsum : ∀ M : ℕ, ∑ j ∈ Finset.range (M + 1), (certGA q (n + 1) j - certGAPrev q (n + 1) j) =
      certGA q (n + 1) M := by
    intro M
    induction M with
    | zero => simp [certGAPrev]
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [certGAPrev, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      ring
  rw [hsum (n + 1), hzero]

/-- Andrews's Theorem 4.1 over any field `K` with regular `q : K`. -/
private theorem andrews_thm41 {K : Type*} [Field K] (q : K)
    (hreg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) (n : ℕ) :
    Polynomial.aeval q (polyA n) = ∑ j ∈ Finset.range (n + 1), termA q n j ∧
    Polynomial.aeval q (polyB n) = ∑ j ∈ Finset.range (n + 1), termB q n j ∧
    Polynomial.aeval q (polyC n) = ∑ j ∈ Finset.range (n + 1), termC q n j := by
  induction n with
  | zero =>
    simp [polyA_zero, polyB_zero, polyC_zero, termA, termB, termC]
  | succ n ih =>
    rcases ih with ⟨ihA, ihB, ihC⟩
    have hA_pad : ∑ j ∈ Finset.range (n + 2), termA q n j = ∑ j ∈ Finset.range (n + 1), termA q n j := by
      rw [Finset.sum_range_succ]
      have : termA q n (n + 1) = 0 := by
        by_cases hn : n = 0
        · subst hn; simp [termA]
        · exact termA_eq_zero q hn (by omega)
      rw [this, add_zero]
    have hB_pad : ∑ j ∈ Finset.range (n + 2), termB q n j = ∑ j ∈ Finset.range (n + 1), termB q n j := by
      rw [Finset.sum_range_succ, termB_eq_zero q (by omega), add_zero]
    have hC_pad : ∑ j ∈ Finset.range (n + 2), termC q n j = ∑ j ∈ Finset.range (n + 1), termC q n j := by
      rw [Finset.sum_range_succ, termC_eq_zero q (by omega), add_zero]
    refine ⟨?_, ?_, ?_⟩
    · rw [polyA_succ]
      simp only [map_add, map_mul, map_one, map_pow, Polynomial.aeval_X]
      rw [ihA, ihB, ihC, ← hA_pad, ← hB_pad, ← hC_pad]
      have htel := telescoping_certGA q n
      have hdiff : ∑ j ∈ Finset.range (n + 2),
          (termA q (n + 1) j - (1 + q ^ (2 * n + 1)) * termA q n j -
            q ^ (n + 1) * (termB q n j + termC q n j)) = 0 := by
        rw [← htel]
        apply Finset.sum_congr rfl
        intro j _; exact termA_step q hreg n j
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, mul_add] at hdiff
      linear_combination -hdiff
    · rw [polyB_succ]
      simp only [map_sub, map_add, map_mul, map_one, map_pow, Polynomial.aeval_X]
      rw [ihA, ihB, ihC, ← hA_pad, ← hB_pad, ← hC_pad]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _; exact (termB_step q hreg n j).symm
    · rw [polyC_succ]
      simp only [map_sub, map_add, map_mul, map_one, map_pow, Polynomial.aeval_X]
      rw [ihA, ihB, ihC, ← hA_pad, ← hB_pad, ← hC_pad]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _; exact (termC_step q hreg n j).symm

/- ### Module 2B: `qBinom`, `qFC` ($q$-Fuss–Catalan), `cycloQ`, and `polyD / polyE / polyF` -/

/-- The `q`-binomial polynomial `[a ; b]_q` over `ℤ`, via the `q`-Pascal recurrence. -/
private noncomputable def qBinom : ℕ → ℕ → Polynomial ℤ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | a + 1, b + 1 => qBinom a (b + 1) + Polynomial.X ^ (a - b) * qBinom a b

private lemma qBinom_zero_right (a : ℕ) : qBinom a 0 = 1 := by cases a <;> rfl

private lemma qBinom_eq_zero_of_lt {a b : ℕ} (h : a < b) : qBinom a b = 0 := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => omega
    | succ b => rfl
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      simp only [qBinom, ih (by omega : a < b + 1), ih (by omega : a < b), mul_zero, add_zero]

private lemma qBinom_self (a : ℕ) : qBinom a a = 1 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    simp only [qBinom, qBinom_eq_zero_of_lt (by omega : a < a + 1), Nat.sub_self, pow_zero,
      one_mul, zero_add, ih]

private lemma qBinom_coeff_nonneg (a b k : ℕ) : 0 ≤ (qBinom a b).coeff k := by
  induction a generalizing b k with
  | zero =>
    cases b with
    | zero =>
      simp only [qBinom, Polynomial.coeff_one]
      split_ifs <;> omega
    | succ b => simp [qBinom]
  | succ a ih =>
    cases b with
    | zero =>
      simp only [qBinom, Polynomial.coeff_one]
      split_ifs <;> omega
    | succ b =>
      simp only [qBinom, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
      have h1 := ih (b + 1) k
      split_ifs
      · have h2 := ih b (k - (a - b)); omega
      · omega

private lemma qBinom_coeff_eq_zero_of_gt {a b k : ℕ} (h : b * (a - b) < k) :
    (qBinom a b).coeff k = 0 := by
  induction a generalizing b k with
  | zero =>
    cases b with
    | zero =>
      simp only [qBinom, Polynomial.coeff_one]
      rw [if_neg (by omega)]
    | succ b => simp [qBinom]
  | succ a ih =>
    cases b with
    | zero =>
      simp only [qBinom, Polynomial.coeff_one]
      rw [if_neg (by omega)]
    | succ b =>
      by_cases hlt : a < b
      · rw [qBinom_eq_zero_of_lt (by omega : a + 1 < b + 1), Polynomial.coeff_zero]
      · simp only [qBinom, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
        have h1 : (qBinom a (b + 1)).coeff k = 0 := by
          by_cases hlt2 : a < b + 1
          · rw [qBinom_eq_zero_of_lt hlt2, Polynomial.coeff_zero]
          · apply ih
            have : (b + 1) * (a - (b + 1)) ≤ (b + 1) * (a + 1 - (b + 1)) :=
              Nat.mul_le_mul_left _ (by omega)
            omega
        rw [h1, zero_add]
        split_ifs with hk
        · apply ih
          have hmul : (b + 1) * (a + 1 - (b + 1)) = b * (a - b) + (a - b) := by
            have h1' : a + 1 - (b + 1) = a - b := by omega
            rw [h1']; ring
          omega
        · rfl

private lemma qBinom_eval_one_le (a b : ℕ) : (qBinom a b).eval 1 ≤ (2 : ℤ) ^ a := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp [qBinom]
    | succ b => simp [qBinom]
  | succ a ih =>
    cases b with
    | zero =>
      simp only [qBinom, Polynomial.eval_one]
      have : (1 : ℤ) ≤ 2 ^ (a + 1) := one_le_pow₀ (by norm_num)
      exact this
    | succ b =>
      simp only [qBinom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, one_pow, one_mul]
      have h1 := ih (b + 1)
      have h2 := ih b
      rw [pow_succ']
      linarith

private lemma poly_coeff_le_eval_one_of_nonneg (P : Polynomial ℤ) (hnn : ∀ i, 0 ≤ P.coeff i) (k : ℕ) :
    P.coeff k ≤ P.eval 1 := by
  rw [Polynomial.eval_eq_sum_range' (n := max (P.natDegree + 1) (k + 1)) (by omega)]
  simp only [one_pow, mul_one]
  exact Finset.single_le_sum (f := fun i => P.coeff i) (fun i _ => hnn i)
    (Finset.mem_range.mpr (by omega))

private lemma qBinom_coeff_le_two_pow (a b k : ℕ) : (qBinom a b).coeff k ≤ (2 : ℤ) ^ a :=
  le_trans (poly_coeff_le_eval_one_of_nonneg _ (qBinom_coeff_nonneg a b) k) (qBinom_eval_one_le a b)

private lemma qBinom_aeval {K : Type*} [Field K] (q : K) (hreg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0)
    {a b : ℕ} (h : b ≤ a) :
    Polynomial.aeval q (qBinom a b) = qfac q 1 a / (qfac q 1 b * qfac q 1 (a - b)) := by
  induction a generalizing b with
  | zero =>
    have hb : b = 0 := by omega
    subst hb; simp [qBinom, qfac]
  | succ a ih =>
    cases b with
    | zero =>
      have hf := qfac_ne_zero q hreg 1 (a + 1) (by omega)
      simp only [qBinom, qfac_zero, one_mul, map_one, Nat.sub_zero, div_self hf]
    | succ b =>
      by_cases hba : b + 1 = a + 1
      · have hba' : b = a := by omega
        subst hba'
        have hf := qfac_ne_zero q hreg 1 (b + 1) (by omega)
        simp only [qBinom_self, qfac_zero, mul_one, map_one, Nat.sub_self, div_self hf]
      · have hle1 : b + 1 ≤ a := by omega
        have hle2 : b ≤ a := by omega
        simp only [qBinom, map_add, map_mul, map_pow, Polynomial.aeval_X]
        rw [ih hle1, ih hle2]
        have h1 : a + 1 - (b + 1) = a - b := by omega
        have h2 : a - b = (a - (b + 1)) + 1 := by omega
        rw [h1]
        have hqf_a := qfac_succ q 1 a
        have hqf_b := qfac_succ q 1 b
        have hqf_ab : qfac q 1 (a - b) = qfac q 1 (a - (b + 1)) * (1 - q ^ (a - b)) := by
          conv_lhs => rw [h2]
          rw [qfac_succ q 1 (a - (b + 1)), show 1 * (a - (b + 1) + 1) = a - b by omega]
        rw [hqf_a, hqf_b, hqf_ab]
        simp only [one_mul]
        have hf1 := qfac_ne_zero q hreg 1 b (by omega)
        have hf2 := qfac_ne_zero q hreg 1 (a - (b + 1)) (by omega)
        have hf3 := hreg (b + 1) (by omega)
        have hf4 := hreg (a - b) (by omega)
        have hpow : q ^ (a - b) * q ^ (b + 1) = q ^ (a + 1) := by
          rw [← pow_add]; congr 1; omega
        field_simp [hf1, hf2, hf3, hf4]
        linear_combination -qfac q 1 a * hpow

private lemma qfac_pow_eq {K : Type*} [Field K] (q : K) (s m : ℕ) :
    qfac (q ^ s) 1 m = qfac q s m := by
  unfold qfac
  apply Finset.prod_congr rfl
  intro i _
  rw [one_mul, ← pow_mul]

private lemma qBinom_comp_X_pow_aeval {K : Type*} [Field K] (q : K)
    (hreg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) {a b : ℕ} (h : b ≤ a) :
    Polynomial.aeval q ((qBinom a b).comp (Polynomial.X ^ 3)) =
      qfac q 3 a / (qfac q 3 b * qfac q 3 (a - b)) := by
  rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X]
  have hreg3 : ∀ k : ℕ, k ≠ 0 → 1 - (q ^ 3) ^ k ≠ 0 := by
    intro k hk; rw [← pow_mul]; exact hreg (3 * k) (by omega)
  rw [qBinom_aeval (q ^ 3) hreg3 h, qfac_pow_eq, qfac_pow_eq, qfac_pow_eq]

/-- The `q`-Fuss–Catalan polynomial `((1 - X) / (1 - X^(3j+1))) * qBinom (3j+1) j` over `ℤ`. -/
private noncomputable def qFC : ℕ → Polynomial ℤ
  | 0 => 1
  | j + 1 =>
    qBinom (3 * (j + 1) + 1) (j + 1) -
      Polynomial.X * (1 + Polynomial.X ^ (j + 1) + Polynomial.X ^ (2 * (j + 1))) *
        qBinom (3 * (j + 1)) j

private lemma qFC_aeval {K : Type*} [Field K] (q : K) (hreg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) (j : ℕ) :
    Polynomial.aeval q (qFC j) =
      (1 - q) / (1 - q ^ (3 * j + 1)) * Polynomial.aeval q (qBinom (3 * j + 1) j) := by
  cases j with
  | zero =>
    have hf : 1 - q ≠ 0 := by simpa using hreg 1 (by omega)
    simp [qFC, qBinom, hf]
  | succ j =>
    simp only [qFC, map_sub, map_mul, map_add, map_one, map_pow, Polynomial.aeval_X]
    set m := j + 1
    rw [qBinom_aeval q hreg (by omega : m ≤ 3 * m + 1),
        qBinom_aeval q hreg (by omega : j ≤ 3 * m)]
    have hsub1 : 3 * m + 1 - m = 2 * m + 1 := by omega
    have hsub2 : 3 * m - j = 2 * m + 1 := by omega
    rw [hsub1, hsub2]
    have hqa := qfac_succ q 1 (3 * m)
    have hqb : qfac q 1 m = qfac q 1 j * (1 - q ^ m) := by
      simpa [m] using qfac_succ q 1 j
    rw [hqa, hqb]
    simp only [one_mul]
    have hf1 := qfac_ne_zero q hreg 1 j (by omega)
    have hf2 := qfac_ne_zero q hreg 1 (2 * m + 1) (by omega)
    have hf3 := hreg m (by omega)
    have hf4 := hreg (3 * m + 1) (by omega)
    have hp2 : q ^ (2 * m) = (q ^ m) ^ 2 := by rw [show 2 * m = m * 2 by ring, pow_mul]
    have hp3 : q ^ (3 * m + 1) = q * (q ^ m) ^ 3 := by
      rw [show 3 * m + 1 = 1 + m * 3 by ring, pow_add, pow_mul, pow_one]
    field_simp [hf1, hf2, hf3, hf4]
    rw [hp2, hp3]
    ring

private lemma qFC_comp_X_pow_aeval {K : Type*} [Field K] (q : K)
    (hreg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) (j : ℕ) :
    Polynomial.aeval q ((qFC j).comp (Polynomial.X ^ 3)) =
      (1 - q ^ 3) / (1 - q ^ (9 * j + 3)) *
        (qfac q 3 (3 * j + 1) / (qfac q 3 j * qfac q 3 (2 * j + 1))) := by
  rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X]
  have hreg3 : ∀ k : ℕ, k ≠ 0 → 1 - (q ^ 3) ^ k ≠ 0 := by
    intro k hk; rw [← pow_mul]; exact hreg (3 * k) (by omega)
  rw [qFC_aeval (q ^ 3) hreg3 j, qBinom_aeval (q ^ 3) hreg3 (by omega),
      qfac_pow_eq, qfac_pow_eq, qfac_pow_eq, ← pow_mul]
  rw [show 3 * (3 * j + 1) = 9 * j + 3 by ring, show 3 * j + 1 - j = 2 * j + 1 by omega]

private lemma norm_aeval_poly_le_of_nonneg (P : Polynomial ℤ) (hnn : ∀ k, 0 ≤ P.coeff k)
    (q : ℂ) : ‖Polynomial.aeval q P‖ ≤ Polynomial.aeval ‖q‖ P := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
  simp only [zsmul_eq_mul]
  calc ‖∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i : ℂ) * q ^ i‖
      ≤ ∑ i ∈ Finset.range (P.natDegree + 1), ‖(P.coeff i : ℂ) * q ^ i‖ := norm_sum_le _ _
    _ = ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i : ℝ) * ‖q‖ ^ i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [norm_mul, norm_pow, Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast hnn i)]

/-- General triangle bound `|qFC j (q^3)| ≤ (6j + 1) * qFC j (r^3)` for all `j ≥ 1`, `‖q‖ = r ∈ (0, 1)`. -/
private lemma norm_qFC_comp_le_general (j : ℕ) (q : ℂ) (hr0 : 0 < ‖q‖) (hr1 : ‖q‖ < 1) :
    ‖Polynomial.aeval q ((qFC j).comp (Polynomial.X ^ 3))‖ ≤
      ((6 * j + 1 : ℕ) : ℝ) * Polynomial.aeval ‖q‖ ((qFC j).comp (Polynomial.X ^ 3)) := by
  set r := ‖q‖
  have hr3_pos : 0 < r ^ 3 := pow_pos hr0 3
  have hr3_lt : r ^ 3 < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
  have hreg_r : ∀ k : ℕ, k ≠ 0 → 1 - r ^ k ≠ 0 := by
    intro k hk
    have : r ^ k < 1 := pow_lt_one₀ hr0.le hr1 hk
    linarith
  cases j with
  | zero =>
    simp [qFC]
  | succ j =>
    have hqFC_eval : Polynomial.aeval q ((qFC (j + 1)).comp (Polynomial.X ^ 3)) =
        Polynomial.aeval (q ^ 3) (qBinom (3 * (j + 1) + 1) (j + 1)) -
          q ^ 3 * (1 + q ^ (3 * (j + 1)) + q ^ (6 * (j + 1))) *
            Polynomial.aeval (q ^ 3) (qBinom (3 * (j + 1)) j) := by
      rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X]
      simp only [qFC, map_sub, map_mul, map_add, map_one, map_pow, Polynomial.aeval_X]
      rw [← pow_mul, ← pow_mul, show 3 * (2 * (j + 1)) = 6 * (j + 1) by ring]
    set m := j + 1
    rw [hqFC_eval]
    have htri1 : ‖Polynomial.aeval (q ^ 3) (qBinom (3 * m + 1) m)‖ ≤
        Polynomial.aeval (r ^ 3) (qBinom (3 * m + 1) m) := by
      have := norm_aeval_poly_le_of_nonneg (qBinom (3 * m + 1) m) (qBinom_coeff_nonneg _ _) (q ^ 3)
      simpa [norm_pow, r] using this
    have htri2 : ‖Polynomial.aeval (q ^ 3) (qBinom (3 * m) j)‖ ≤
        Polynomial.aeval (r ^ 3) (qBinom (3 * m) j) := by
      have := norm_aeval_poly_le_of_nonneg (qBinom (3 * m) j) (qBinom_coeff_nonneg _ _) (q ^ 3)
      simpa [norm_pow, r] using this
    have htri3 : ‖q ^ 3 * (1 + q ^ (3 * m) + q ^ (6 * m))‖ ≤ r ^ 3 * (1 + r ^ (3 * m) + r ^ (6 * m)) := by
      rw [norm_mul, norm_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc ‖1 + q ^ (3 * m) + q ^ (6 * m)‖
          ≤ ‖1 + q ^ (3 * m)‖ + ‖q ^ (6 * m)‖ := norm_add_le _ _
        _ ≤ (‖(1 : ℂ)‖ + ‖q ^ (3 * m)‖) + ‖q ^ (6 * m)‖ := by linarith [norm_add_le (1 : ℂ) (q ^ (3 * m))]
        _ = 1 + r ^ (3 * m) + r ^ (6 * m) := by simp [r]
    have hnn_b2 : 0 ≤ Polynomial.aeval (r ^ 3) (qBinom (3 * m) j) := by
      have h0 : (0 : ℝ) ≤ ‖Polynomial.aeval (q ^ 3) (qBinom (3 * m) j)‖ := norm_nonneg _
      linarith
    have hbound : ‖Polynomial.aeval (q ^ 3) (qBinom (3 * m + 1) m) -
          q ^ 3 * (1 + q ^ (3 * m) + q ^ (6 * m)) * Polynomial.aeval (q ^ 3) (qBinom (3 * m) j)‖ ≤
        Polynomial.aeval (r ^ 3) (qBinom (3 * m + 1) m) +
          r ^ 3 * (1 + r ^ (3 * m) + r ^ (6 * m)) * Polynomial.aeval (r ^ 3) (qBinom (3 * m) j) := by
      calc _ ≤ ‖Polynomial.aeval (q ^ 3) (qBinom (3 * m + 1) m)‖ +
              ‖q ^ 3 * (1 + q ^ (3 * m) + q ^ (6 * m)) * Polynomial.aeval (q ^ 3) (qBinom (3 * m) j)‖ :=
            norm_sub_le _ _
        _ = ‖Polynomial.aeval (q ^ 3) (qBinom (3 * m + 1) m)‖ +
              ‖q ^ 3 * (1 + q ^ (3 * m) + q ^ (6 * m))‖ * ‖Polynomial.aeval (q ^ 3) (qBinom (3 * m) j)‖ := by
            rw [norm_mul]
        _ ≤ _ := by
            have hmul : ‖q ^ 3 * (1 + q ^ (3 * m) + q ^ (6 * m))‖ *
                ‖Polynomial.aeval (q ^ 3) (qBinom (3 * m) j)‖ ≤
                r ^ 3 * (1 + r ^ (3 * m) + r ^ (6 * m)) *
                Polynomial.aeval (r ^ 3) (qBinom (3 * m) j) :=
              mul_le_mul htri3 htri2 (norm_nonneg _) (by positivity)
            linarith
    -- Now express both terms on the RHS in terms of `qFC m (r^3)`!
    have hreg_r3 : ∀ k : ℕ, k ≠ 0 → 1 - (r ^ 3) ^ k ≠ 0 := by
      intro k hk; rw [← pow_mul]; exact hreg_r (3 * k) (by omega)
    have hFC_r := qFC_aeval (r ^ 3) hreg_r3 m
    have hB1_r := qBinom_aeval (r ^ 3) hreg_r3 (by omega : m ≤ 3 * m + 1)
    have hB2_r := qBinom_aeval (r ^ 3) hreg_r3 (by omega : j ≤ 3 * m)
    have hFC_pos : 0 ≤ Polynomial.aeval r ((qFC m).comp (Polynomial.X ^ 3)) := by
      rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X, hFC_r]
      have h1 : 0 < 1 - r ^ 3 := by linarith
      have h2 : 0 < 1 - (r ^ 3) ^ (3 * m + 1) := by
        have := pow_lt_one₀ hr3_pos.le hr3_lt (by omega : 3 * m + 1 ≠ 0); linarith
      have h3 : 0 ≤ Polynomial.aeval (r ^ 3) (qBinom (3 * m + 1) m) := by
        have := norm_nonneg (Polynomial.aeval (q ^ 3) (qBinom (3 * m + 1) m)); linarith
      exact mul_nonneg (div_nonneg h1.le h2.le) h3
    have hgeom : ∀ N : ℕ, (1 - (r ^ 3) ^ N) / (1 - r ^ 3) ≤ (N : ℝ) := by
      intro N
      have hsum : (1 - (r ^ 3) ^ N) / (1 - r ^ 3) = ∑ t ∈ Finset.range N, (r ^ 3) ^ t := by
        have h1 : 1 - r ^ 3 ≠ 0 := by linarith
        rw [div_eq_iff h1]
        exact (geom_sum_mul_neg (r ^ 3) N).symm
      rw [hsum]
      calc ∑ t ∈ Finset.range N, (r ^ 3) ^ t
          ≤ ∑ _t ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum fun t _ => pow_le_one₀ hr3_pos.le hr3_lt.le
        _ = (N : ℝ) := by simp
    have hB1_eq : Polynomial.aeval (r ^ 3) (qBinom (3 * m + 1) m) =
        ((1 - (r ^ 3) ^ (3 * m + 1)) / (1 - r ^ 3)) * Polynomial.aeval r ((qFC m).comp (Polynomial.X ^ 3)) := by
      rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X, hFC_r]
      have h1 : 1 - r ^ 3 ≠ 0 := by linarith
      have h2 := hreg_r3 (3 * m + 1) (by omega)
      field_simp [h1, h2]
    have hB2_eq : r ^ 3 * (1 + r ^ (3 * m) + r ^ (6 * m)) * Polynomial.aeval (r ^ 3) (qBinom (3 * m) j) =
        r ^ 3 * ((1 - (r ^ 3) ^ (3 * m)) / (1 - r ^ 3)) *
          Polynomial.aeval r ((qFC m).comp (Polynomial.X ^ 3)) := by
      rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X, hFC_r, hB1_r, hB2_r]
      have hsub1 : 3 * m + 1 - m = 2 * m + 1 := by omega
      have hsub2 : 3 * m - j = 2 * m + 1 := by omega
      rw [hsub1, hsub2, qfac_succ (r ^ 3) 1 (3 * m)]
      have hqb : qfac (r ^ 3) 1 m = qfac (r ^ 3) 1 j * (1 - (r ^ 3) ^ m) := by
        simpa [m] using qfac_succ (r ^ 3) 1 j
      rw [hqb]
      simp only [one_mul]
      have hf1 := qfac_ne_zero (r ^ 3) hreg_r3 1 j (by omega)
      have hf2 := qfac_ne_zero (r ^ 3) hreg_r3 1 (2 * m + 1) (by omega)
      have hf3 := hreg_r3 m (by omega)
      have hf4 := hreg_r3 (3 * m + 1) (by omega)
      have hf5 : 1 - r ^ 3 ≠ 0 := by linarith
      have hp1 : r ^ (3 * m) = (r ^ 3) ^ m := by rw [pow_mul]
      have hp2 : r ^ (6 * m) = ((r ^ 3) ^ m) ^ 2 := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      have hp3 : (r ^ 3) ^ (3 * m) = ((r ^ 3) ^ m) ^ 3 := by
        rw [← pow_mul (r ^ 3) m 3, mul_comm m 3]
      field_simp [hf1, hf2, hf3, hf4, hf5]
      rw [hp1, hp2, hp3]
      ring
    have h1 := hgeom (3 * m + 1)
    have h2 : r ^ 3 * ((1 - (r ^ 3) ^ (3 * m)) / (1 - r ^ 3)) ≤ (3 * m : ℝ) := by
      calc r ^ 3 * ((1 - (r ^ 3) ^ (3 * m)) / (1 - r ^ 3))
          ≤ 1 * (3 * m : ℝ) := mul_le_mul hr3_lt.le (by exact_mod_cast hgeom (3 * m))
            (div_nonneg (by have := pow_le_one₀ hr3_pos.le hr3_lt.le (n := 3 * m); linarith) (by linarith))
            (by positivity)
        _ = (3 * m : ℝ) := one_mul _
    calc _ ≤ Polynomial.aeval (r ^ 3) (qBinom (3 * m + 1) m) +
              r ^ 3 * (1 + r ^ (3 * m) + r ^ (6 * m)) * Polynomial.aeval (r ^ 3) (qBinom (3 * m) j) := hbound
      _ = (((1 - (r ^ 3) ^ (3 * m + 1)) / (1 - r ^ 3)) +
            r ^ 3 * ((1 - (r ^ 3) ^ (3 * m)) / (1 - r ^ 3))) *
            Polynomial.aeval r ((qFC m).comp (Polynomial.X ^ 3)) := by
          rw [hB1_eq, hB2_eq]; ring
      _ ≤ ((6 * m + 1 : ℕ) : ℝ) * Polynomial.aeval r ((qFC m).comp (Polynomial.X ^ 3)) := by
          apply mul_le_mul_of_nonneg_right _ hFC_pos
          push_cast at h1 ⊢
          linarith

/- #### Proved-sound 64-bit GMP-SWAR certificate for `(qFC j).coeff k ≥ 0` (`j ≤ 20`) -/

private def qBinomStep64 (a : ℕ) (prev : List ℕ) : List ℕ :=
  (List.range 21).map fun b =>
    match b with
    | 0 => 1
    | b' + 1 => prev.getD (b' + 1) 0 + (prev.getD b' 0 <<< (64 * (a - b')))

private def qBinomRow64 : ℕ → List ℕ
  | 0 => 1 :: List.replicate 20 0
  | a + 1 => qBinomStep64 a (qBinomRow64 a)

private def checkQFC64Go (bias64 : ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | rem + 1, j, row3j =>
    let row3j1 := qBinomStep64 (3 * j) row3j
    let A := row3j1.getD j 0
    let ok :=
      if j == 0 then true
      else
        let B := row3j.getD (j - 1) 0
        let C := (B <<< 64) + (B <<< (64 * (j + 1))) + (B <<< (64 * (2 * j + 1)))
        (((A + bias64 - C) &&& bias64) == bias64)
    if !ok then false
    else
      let row3j2 := qBinomStep64 (3 * j + 1) row3j1
      let row3j3 := qBinomStep64 (3 * j + 2) row3j2
      checkQFC64Go bias64 rem (j + 1) row3j3

private def checkQFC64 : Bool :=
  let bias64 := repN 64 (1 <<< 63) 900
  checkQFC64Go bias64 21 0 (qBinomRow64 0)

private lemma checkQFC64_eq_true : checkQFC64 = true := by decide

private noncomputable def packPos64 (P : Polynomial ℤ) : ℕ :=
  ∑ k ∈ Finset.range 900, (P.coeff k).toNat * 2 ^ (64 * k)

private lemma packPos64_add (P Q : Polynomial ℤ)
    (hP : ∀ k, 0 ≤ P.coeff k) (hQ : ∀ k, 0 ≤ Q.coeff k) :
    packPos64 (P + Q) = packPos64 P + packPos64 Q := by
  unfold packPos64
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [Polynomial.coeff_add, Int.toNat_add (hP k) (hQ k), add_mul]

private lemma packPos64_X_pow_mul (P : Polynomial ℤ) (s : ℕ)
    (hdeg : ∀ k, 900 ≤ k + s → P.coeff k = 0) :
    packPos64 (Polynomial.X ^ s * P) = packPos64 P <<< (64 * s) := by
  unfold packPos64
  rw [shiftLeft_eq_mul_pow, Finset.sum_mul]
  have hL : ∑ k ∈ Finset.range 900, ((Polynomial.X ^ s * P).coeff k).toNat * 2 ^ (64 * k) =
      ∑ k ∈ Finset.Ico s 900, (P.coeff (k - s)).toNat * 2 ^ (64 * k) := by
    by_cases hs : s ≤ 900
    · have hsp : Finset.range 900 = Finset.range s ∪ Finset.Ico s 900 := by
        ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdj : Disjoint (Finset.range s) (Finset.Ico s 900) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hsp, Finset.sum_union hdj]
      have h0 : ∑ k ∈ Finset.range s, ((Polynomial.X ^ s * P).coeff k).toNat * 2 ^ (64 * k) = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        simp only [Finset.mem_range] at hk
        simp [Polynomial.coeff_X_pow_mul', show ¬(s ≤ k) by omega]
      rw [h0, zero_add]
      apply Finset.sum_congr rfl; intro k hk
      simp only [Finset.mem_Ico] at hk
      simp [Polynomial.coeff_X_pow_mul', hk.1]
    · have hI : Finset.Ico s 900 = ∅ := by
        ext i; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
      rw [hI, Finset.sum_empty]
      apply Finset.sum_eq_zero; intro k hk
      simp only [Finset.mem_range] at hk
      simp [Polynomial.coeff_X_pow_mul', show ¬(s ≤ k) by omega]
  rw [hL]
  have hR : ∑ k ∈ Finset.range 900, (P.coeff k).toNat * 2 ^ (64 * k) * 2 ^ (64 * s) =
      ∑ k ∈ Finset.range (900 - s), (P.coeff k).toNat * 2 ^ (64 * (k + s)) := by
    have hsp : Finset.range 900 = Finset.range (900 - s) ∪ Finset.Ico (900 - s) 900 := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdj : Disjoint (Finset.range (900 - s)) (Finset.Ico (900 - s) 900) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hsp, Finset.sum_union hdj]
    have hhi : ∑ k ∈ Finset.Ico (900 - s) 900, (P.coeff k).toNat * 2 ^ (64 * k) * 2 ^ (64 * s) = 0 := by
      apply Finset.sum_eq_zero; intro k hk
      simp only [Finset.mem_Ico] at hk
      rw [hdeg k (by omega)]; simp
    rw [hhi, add_zero]
    apply Finset.sum_congr rfl; intro k _
    rw [mul_assoc, ← pow_add, ← mul_add]
  rw [hR]
  symm
  apply Finset.sum_bij (fun k _ => k + s)
  · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Ico]; omega
  · intro k1 _ k2 _ h; omega
  · intro m hm; simp only [Finset.mem_Ico] at hm
    exact ⟨m - s, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k _; simp

private lemma qBinomRow64_eq (a : ℕ) (ha : a ≤ 61) :
    ∀ b < 21, (qBinomRow64 a).getD b 0 = packPos64 (qBinom a b) := by
  induction a with
  | zero =>
    intro b hb
    cases b with
    | zero =>
      simp only [qBinomRow64, List.getD, List.getElem?_cons_zero, Option.getD_some, qBinom,
        packPos64]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [Polynomial.coeff_one, hk]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    | succ b =>
      simp only [qBinomRow64, List.getD, List.getElem?_cons_succ, qBinom, packPos64,
        Polynomial.coeff_zero, Int.toNat_zero, zero_mul, Finset.sum_const_zero]
      have hrep : (List.replicate 20 (0 : ℕ))[b]? = some 0 := by
        rw [List.getElem?_replicate, if_pos (by omega)]
      rw [hrep]; rfl
  | succ a ih =>
    intro b hb
    cases b with
    | zero =>
      have hget : (qBinomRow64 (a + 1)).getD 0 0 = 1 := by
        simp only [qBinomRow64, qBinomStep64, List.getD, List.getElem?_map,
          List.getElem?_eq_getElem (by simp : 0 < (List.range 21).length),
          List.getElem_range, Option.map_some, Option.getD_some]
      rw [hget]
      simp only [qBinom_zero_right, packPos64]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [Polynomial.coeff_one, hk]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    | succ b' =>
      have hget : (qBinomRow64 (a + 1)).getD (b' + 1) 0 =
          (qBinomRow64 a).getD (b' + 1) 0 + ((qBinomRow64 a).getD b' 0 <<< (64 * (a - b'))) := by
        simp only [qBinomRow64, qBinomStep64, List.getD, List.getElem?_map,
          List.getElem?_eq_getElem (by simp; omega : b' + 1 < (List.range 21).length),
          List.getElem_range, Option.map_some, Option.getD_some]
      rw [hget, ih (by omega) (b' + 1) hb, ih (by omega) b' (by omega)]
      simp only [qBinom]
      rw [packPos64_add _ _ (qBinom_coeff_nonneg _ _) (fun k => by
            simp only [Polynomial.coeff_X_pow_mul']
            split_ifs
            · exact qBinom_coeff_nonneg _ _ _
            · exact le_refl 0)]
      have hsh := packPos64_X_pow_mul (qBinom a b') (a - b') (fun k hk => by
        by_cases hab : a < b'
        · rw [qBinom_eq_zero_of_lt hab, Polynomial.coeff_zero]
        · apply qBinom_coeff_eq_zero_of_gt
          have hle : (b' + 1) * (a - b') ≤ (b' + 1) * (60 - b') := Nat.mul_le_mul_left _ (by omega)
          have hq : (b' + 1) * (60 - b') + (19 - b') * (40 - b') = 820 := by
            zify [show b' ≤ 19 by omega, show b' ≤ 40 by omega, show b' ≤ 60 by omega]; ring
          have hexp : b' * (a - b') + (a - b') = (b' + 1) * (a - b') := by ring
          omega)
      rw [hsh]

private lemma checkQFC64Go_sound (rem j : ℕ) (hj : j + rem ≤ 21)
    (h : checkQFC64Go (repN 64 (1 <<< 63) 900) rem j (qBinomRow64 (3 * j)) = true) :
    ∀ j' : ℕ, j ≤ j' → j' < j + rem → ∀ k : ℕ, 0 ≤ (qFC j').coeff k := by
  induction rem generalizing j with
  | zero => intro j' h1 h2; omega
  | succ rem ih =>
    unfold checkQFC64Go at h
    dsimp only at h
    have hrow1 : qBinomStep64 (3 * j) (qBinomRow64 (3 * j)) = qBinomRow64 (3 * j + 1) := rfl
    have hrow2 : qBinomStep64 (3 * j + 1) (qBinomRow64 (3 * j + 1)) = qBinomRow64 (3 * j + 2) := rfl
    have hrow3 : qBinomStep64 (3 * j + 2) (qBinomRow64 (3 * j + 2)) = qBinomRow64 (3 * (j + 1)) := by
      rw [show 3 * (j + 1) = (3 * j + 2) + 1 by ring]; rfl
    rw [hrow1, hrow2, hrow3] at h
    cases j with
    | zero =>
      simp only [beq_self_eq_true, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at h
      intro j' hj1 hj2
      cases j' with
      | zero => intro k; simp only [qFC, Polynomial.coeff_one]; split_ifs <;> omega
      | succ j0 => exact ih 1 (by omega) h (j0 + 1) (by omega) (by omega)
    | succ j0 =>
      have hj_ne : (j0 + 1 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero j0)
      simp only [hj_ne, Bool.false_eq_true, ↓reduceIte] at h
      split_ifs at h with hok_raw
      · have hok : (((qBinomRow64 (3 * (j0 + 1) + 1)).getD (j0 + 1) 0 + repN 64 (1 <<< 63) 900 -
            (((qBinomRow64 (3 * (j0 + 1))).getD j0 0 <<< 64) +
              ((qBinomRow64 (3 * (j0 + 1))).getD j0 0 <<< (64 * (j0 + 1 + 1))) +
              ((qBinomRow64 (3 * (j0 + 1))).getD j0 0 <<< (64 * (2 * (j0 + 1) + 1))))) &&&
            repN 64 (1 <<< 63) 900) = repN 64 (1 <<< 63) 900 := by
          simpa only [Nat.add_sub_cancel, Bool.not_eq_true', beq_eq_false_iff_ne, not_not] using hok_raw
        set m := j0 + 1
        have hm20 : m ≤ 20 := by omega
        have hcur : ∀ k : ℕ, 0 ≤ (qFC m).coeff k := by
          have hA : (qBinomRow64 (3 * m + 1)).getD m 0 = packPos64 (qBinom (3 * m + 1) m) :=
            qBinomRow64_eq (3 * m + 1) (by omega) m (by omega)
          have hB : (qBinomRow64 (3 * m)).getD j0 0 = packPos64 (qBinom (3 * m) j0) :=
            qBinomRow64_eq (3 * m) (by omega) j0 (by omega)
          rw [hA, hB] at hok
          set P := qBinom (3 * m + 1) m
          set Q := Polynomial.X * (1 + Polynomial.X ^ m + Polynomial.X ^ (2 * m)) * qBinom (3 * m) j0
          have hQ_eq : Q = Polynomial.X ^ 1 * qBinom (3 * m) j0 +
              Polynomial.X ^ (m + 1) * qBinom (3 * m) j0 +
              Polynomial.X ^ (2 * m + 1) * qBinom (3 * m) j0 := by
            simp only [Q]; ring
          have hQ_nn : ∀ k, 0 ≤ Q.coeff k := by
            intro k; rw [hQ_eq]
            simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
            have h1 : 0 ≤ (if 1 ≤ k then (qBinom (3 * m) j0).coeff (k - 1) else 0) := by
              split_ifs; exact qBinom_coeff_nonneg _ _ _; exact le_refl 0
            have h2 : 0 ≤ (if m + 1 ≤ k then (qBinom (3 * m) j0).coeff (k - (m + 1)) else 0) := by
              split_ifs; exact qBinom_coeff_nonneg _ _ _; exact le_refl 0
            have h3 : 0 ≤ (if 2 * m + 1 ≤ k then (qBinom (3 * m) j0).coeff (k - (2 * m + 1)) else 0) := by
              split_ifs; exact qBinom_coeff_nonneg _ _ _; exact le_refl 0
            omega
          have hC1 : packPos64 (Polynomial.X ^ 1 * qBinom (3 * m) j0) =
              packPos64 (qBinom (3 * m) j0) <<< 64 := by
            simpa using packPos64_X_pow_mul (qBinom (3 * m) j0) 1 (fun k hk => by
              apply qBinom_coeff_eq_zero_of_gt
              have : j0 * (3 * m - j0) ≤ 19 * 41 := Nat.mul_le_mul (by omega) (by omega)
              omega)
          have hC2 : packPos64 (Polynomial.X ^ (m + 1) * qBinom (3 * m) j0) =
              packPos64 (qBinom (3 * m) j0) <<< (64 * (m + 1)) := by
            exact packPos64_X_pow_mul (qBinom (3 * m) j0) (m + 1) (fun k hk => by
              apply qBinom_coeff_eq_zero_of_gt
              have : j0 * (3 * m - j0) ≤ 19 * 41 := Nat.mul_le_mul (by omega) (by omega)
              omega)
          have hC3 : packPos64 (Polynomial.X ^ (2 * m + 1) * qBinom (3 * m) j0) =
              packPos64 (qBinom (3 * m) j0) <<< (64 * (2 * m + 1)) := by
            exact packPos64_X_pow_mul (qBinom (3 * m) j0) (2 * m + 1) (fun k hk => by
              apply qBinom_coeff_eq_zero_of_gt
              have : j0 * (3 * m - j0) ≤ 19 * 41 := Nat.mul_le_mul (by omega) (by omega)
              omega)
          have hC_eq : (packPos64 (qBinom (3 * m) j0) <<< 64) +
              (packPos64 (qBinom (3 * m) j0) <<< (64 * (m + 1))) +
              (packPos64 (qBinom (3 * m) j0) <<< (64 * (2 * m + 1))) = packPos64 Q := by
            rw [hQ_eq, packPos64_add, packPos64_add, hC1, hC2, hC3]
            · intro k; simp only [Polynomial.coeff_X_pow_mul']; split_ifs
              · exact qBinom_coeff_nonneg _ _ _
              · exact le_refl 0
            · intro k; simp only [Polynomial.coeff_X_pow_mul']; split_ifs
              · exact qBinom_coeff_nonneg _ _ _
              · exact le_refl 0
            · intro k; simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
              have h1 : 0 ≤ (if 1 ≤ k then (qBinom (3 * m) j0).coeff (k - 1) else 0) := by
                split_ifs; exact qBinom_coeff_nonneg _ _ _; exact le_refl 0
              have h2 : 0 ≤ (if m + 1 ≤ k then (qBinom (3 * m) j0).coeff (k - (m + 1)) else 0) := by
                split_ifs; exact qBinom_coeff_nonneg _ _ _; exact le_refl 0
              omega
            · intro k; simp only [Polynomial.coeff_X_pow_mul']; split_ifs
              · exact qBinom_coeff_nonneg _ _ _
              · exact le_refl 0
          rw [hC_eq] at hok
          have hP_lt : ∀ k < 900, (P.coeff k).toNat < 2 ^ 63 := by
            intro k _
            have hle := qBinom_coeff_le_two_pow (3 * m + 1) m k
            have hpow : (2 : ℤ) ^ (3 * m + 1) ≤ 2 ^ 61 :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            have : (P.coeff k) < (2 ^ 63 : ℕ) := by
              have h61 : (2 : ℤ) ^ 61 < (2 ^ 63 : ℕ) := by norm_num
              linarith
            omega
          have hQ_lt : ∀ k < 900, (Q.coeff k).toNat < 2 ^ 63 := by
            intro k _
            have hle3 : Q.coeff k ≤ 3 * (2 : ℤ) ^ (3 * m) := by
              rw [hQ_eq]
              simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
              have h1 : (if 1 ≤ k then (qBinom (3 * m) j0).coeff (k - 1) else 0) ≤ (2 : ℤ) ^ (3 * m) := by
                split_ifs; exact qBinom_coeff_le_two_pow _ _ _; positivity
              have h2 : (if m + 1 ≤ k then (qBinom (3 * m) j0).coeff (k - (m + 1)) else 0) ≤ (2 : ℤ) ^ (3 * m) := by
                split_ifs; exact qBinom_coeff_le_two_pow _ _ _; positivity
              have h3 : (if 2 * m + 1 ≤ k then (qBinom (3 * m) j0).coeff (k - (2 * m + 1)) else 0) ≤ (2 : ℤ) ^ (3 * m) := by
                split_ifs; exact qBinom_coeff_le_two_pow _ _ _; positivity
              linarith
            have hpow : (2 : ℤ) ^ (3 * m) ≤ 2 ^ 60 := pow_le_pow_right₀ (by norm_num) (by omega)
            have : Q.coeff k < (2 ^ 63 : ℕ) := by
              have h60 : 3 * (2 : ℤ) ^ 60 < (2 ^ 63 : ℕ) := by norm_num
              linarith
            omega
          set bias := repN 64 (1 <<< 63) 900
          have hbias_eq : bias = ∑ k ∈ Finset.range 900, 2 ^ 63 * 2 ^ (64 * k) := by
            simpa only [bias, show (1 <<< 63 : ℕ) = 2 ^ 63 by rfl] using repN_eq 64 (2 ^ 63) 900 (by omega)
          set d : ℕ → ℕ := fun k => (P.coeff k).toNat + 2 ^ 63 - (Q.coeff k).toNat
          have hd_lt : ∀ k < 900, d k < 2 ^ 64 := by
            intro k hk; dsimp [d]
            have := hP_lt k hk; have := hQ_lt k hk; omega
          have hdiff_eq : packPos64 P + bias - packPos64 Q =
              ∑ k ∈ Finset.range 900, d k * 2 ^ (64 * k) := by
            apply Nat.sub_eq_of_eq_add
            unfold packPos64
            rw [hbias_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro k hk
            simp only [Finset.mem_range] at hk
            have := hQ_lt k hk
            dsimp [d]
            rw [← add_mul, ← add_mul, Nat.sub_add_cancel (by omega)]
          rw [hdiff_eq] at hok
          intro k
          have hFC_def : (qFC m).coeff k = P.coeff k - Q.coeff k := by
            simp only [qFC, P, Q, m, Polynomial.coeff_sub]
          rw [hFC_def]
          by_cases hk : k < 900
          · have htb_bias : bias.testBit (64 * k + 63) = true := by
              rw [hbias_eq, packed_testBit 64 900 (fun _ => 2 ^ 63) (fun _ _ => by norm_num) k 63 hk (by omega)]
              exact Nat.testBit_two_pow_self
            have htb := congrArg (fun x => x.testBit (64 * k + 63)) hok
            rw [Nat.testBit_and, htb_bias, Bool.and_true,
                packed_testBit 64 900 d hd_lt k 63 hk (by omega)] at htb
            have hd_ge : 2 ^ 63 ≤ d k := by
              by_contra hlt; push Not at hlt
              have : (d k).testBit 63 = false := Nat.testBit_lt_two_pow hlt
              rw [this] at htb; exact Bool.false_ne_true htb
            have hPnn := qBinom_coeff_nonneg (3 * m + 1) m k
            have hQnn := hQ_nn k
            have hP_to : ((P.coeff k).toNat : ℤ) = P.coeff k := Int.toNat_of_nonneg hPnn
            have hQ_to : ((Q.coeff k).toNat : ℤ) = Q.coeff k := Int.toNat_of_nonneg hQnn
            dsimp [d] at hd_ge
            have hQlt := hQ_lt k hk
            have hle_nat : (Q.coeff k).toNat ≤ (P.coeff k).toNat := by omega
            omega
          · have hP0 : P.coeff k = 0 := by
              apply qBinom_coeff_eq_zero_of_gt
              have : m * (3 * m + 1 - m) ≤ 20 * 41 := Nat.mul_le_mul (by omega) (by omega)
              omega
            have hQ0 : Q.coeff k = 0 := by
              rw [hQ_eq]
              simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
              have h1 : (qBinom (3 * m) j0).coeff (k - 1) = 0 := by
                apply qBinom_coeff_eq_zero_of_gt
                have : j0 * (3 * m - j0) ≤ 19 * 41 := Nat.mul_le_mul (by omega) (by omega)
                omega
              have h2 : (qBinom (3 * m) j0).coeff (k - (m + 1)) = 0 := by
                apply qBinom_coeff_eq_zero_of_gt
                have : j0 * (3 * m - j0) ≤ 19 * 41 := Nat.mul_le_mul (by omega) (by omega)
                omega
              have h3 : (qBinom (3 * m) j0).coeff (k - (2 * m + 1)) = 0 := by
                apply qBinom_coeff_eq_zero_of_gt
                have : j0 * (3 * m - j0) ≤ 19 * 41 := Nat.mul_le_mul (by omega) (by omega)
                omega
              split_ifs <;> simp [h1, h2, h3]
            rw [hP0, hQ0]; omega
        intro j' hj1 hj2
        by_cases heq : j' = m
        · subst heq; exact hcur
        · exact ih (m + 1) (by omega) h j' (by omega) (by omega)

private lemma qFC_coeff_nonneg_of_le_20 {j : ℕ} (hj : j ≤ 20) (k : ℕ) : 0 ≤ (qFC j).coeff k :=
  checkQFC64Go_sound 21 0 (by omega) checkQFC64_eq_true j (by omega) (by omega) k

private lemma norm_qFC_comp_le_of_le_20 {j : ℕ} (hj : j ≤ 20) (q : ℂ) :
    ‖Polynomial.aeval q ((qFC j).comp (Polynomial.X ^ 3))‖ ≤
      Polynomial.aeval ‖q‖ ((qFC j).comp (Polynomial.X ^ 3)) := by
  rw [Polynomial.aeval_comp, Polynomial.aeval_comp, map_pow, map_pow,
      Polynomial.aeval_X, Polynomial.aeval_X, ← norm_pow]
  exact norm_aeval_poly_le_of_nonneg (qFC j) (qFC_coeff_nonneg_of_le_20 hj) (q ^ 3)

/- #### Explicit quotient `cycloQ j = (1 + X^(3j+1) + X^(6j+2)) / (1 + X + X^2)` -/

/-- Explicit polynomial quotient `(1 + X^(3j+1) + X^(6j+2)) / (1 + X + X^2)` in `ℤ[X]`. -/
private noncomputable def cycloQ (j : ℕ) : Polynomial ℤ :=
  (∑ t ∈ Finset.range (2 * j + 1), Polynomial.X ^ (3 * t)) -
    (∑ t ∈ Finset.range j, Polynomial.X ^ (3 * t + 1)) -
    (∑ t ∈ Finset.range j, Polynomial.X ^ (3 * j + 3 * t + 2))

private lemma cycloQ_zero : cycloQ 0 = 1 := by simp [cycloQ]

private lemma cycloQ_mul (j : ℕ) :
    (1 + Polynomial.X + Polynomial.X ^ 2) * cycloQ j =
      1 + Polynomial.X ^ (3 * j + 1) + Polynomial.X ^ (6 * j + 2) := by
  have hmul_sub : (1 - Polynomial.X) * ((1 + Polynomial.X + Polynomial.X ^ 2) * cycloQ j) =
      (1 - Polynomial.X) * (1 + Polynomial.X ^ (3 * j + 1) + Polynomial.X ^ (6 * j + 2)) := by
    have h13 : (1 - Polynomial.X) * (1 + Polynomial.X + Polynomial.X ^ 2) =
        (1 - (Polynomial.X : Polynomial ℤ) ^ 3) := by ring
    rw [← mul_assoc, h13]
    have hgeom : ∀ N : ℕ, (1 - (Polynomial.X : Polynomial ℤ) ^ 3) *
        (∑ t ∈ Finset.range N, Polynomial.X ^ (3 * t)) = 1 - Polynomial.X ^ (3 * N) := by
      intro N
      have := geom_sum_mul_neg ((Polynomial.X : Polynomial ℤ) ^ 3) N
      rw [mul_comm] at this
      simpa [← pow_mul] using this
    have hsum1 : ∑ t ∈ Finset.range j, (Polynomial.X : Polynomial ℤ) ^ (3 * t + 1) =
        Polynomial.X * ∑ t ∈ Finset.range j, Polynomial.X ^ (3 * t) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; rw [pow_succ']
    have hsum2 : ∑ t ∈ Finset.range j, (Polynomial.X : Polynomial ℤ) ^ (3 * j + 3 * t + 2) =
        Polynomial.X ^ (3 * j + 2) * ∑ t ∈ Finset.range j, Polynomial.X ^ (3 * t) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _
      rw [← pow_add]; congr 1; ring
    unfold cycloQ
    rw [hsum1, hsum2, mul_sub, mul_sub, hgeom (2 * j + 1),
        show (1 - (Polynomial.X : Polynomial ℤ) ^ 3) * (Polynomial.X * ∑ t ∈ Finset.range j, Polynomial.X ^ (3 * t)) =
          Polynomial.X * ((1 - Polynomial.X ^ 3) * ∑ t ∈ Finset.range j, Polynomial.X ^ (3 * t)) by ring,
        show (1 - (Polynomial.X : Polynomial ℤ) ^ 3) * (Polynomial.X ^ (3 * j + 2) * ∑ t ∈ Finset.range j, Polynomial.X ^ (3 * t)) =
          Polynomial.X ^ (3 * j + 2) * ((1 - Polynomial.X ^ 3) * ∑ t ∈ Finset.range j, Polynomial.X ^ (3 * t)) by ring,
        hgeom j]
    have hp1 : (Polynomial.X : Polynomial ℤ) ^ (3 * (2 * j + 1)) = Polynomial.X ^ (6 * j + 3) := by
      congr 1; ring
    have hp2 : (Polynomial.X : Polynomial ℤ) * Polynomial.X ^ (3 * j) = Polynomial.X ^ (3 * j + 1) := by
      rw [← pow_succ']
    have hp3 : (Polynomial.X : Polynomial ℤ) ^ (3 * j + 2) * Polynomial.X ^ (3 * j) =
        Polynomial.X ^ (6 * j + 2) := by
      rw [← pow_add]; congr 1; ring
    have hp4 : (Polynomial.X : Polynomial ℤ) * Polynomial.X ^ (6 * j + 2) = Polynomial.X ^ (6 * j + 3) := by
      rw [← pow_succ']
    have hp5 : (Polynomial.X : Polynomial ℤ) * Polynomial.X ^ (3 * j + 1) = Polynomial.X ^ (3 * j + 2) := by
      rw [← pow_succ']
    rw [hp1]
    linear_combination -hp2 - hp3 + hp4 + hp5
  have hne : (1 - Polynomial.X : Polynomial ℤ) ≠ 0 := by
    intro h
    have := congrArg (fun p : Polynomial ℤ => p.coeff 0) h
    simp at this
  exact mul_left_cancel₀ hne hmul_sub

private lemma norm_cycloQ_le (j : ℕ) (q : ℂ) (hr1 : ‖q‖ < 1) :
    ‖Polynomial.aeval q (cycloQ j)‖ ≤ (1 - ‖q‖ ^ (6 * j + 1)) / (1 - ‖q‖) := by
  set r := ‖q‖
  have hr0 : 0 ≤ r := norm_nonneg q
  have hsum : (1 - r ^ (6 * j + 1)) / (1 - r) = ∑ k ∈ Finset.range (6 * j + 1), r ^ k := by
    have h1 : 1 - r ≠ 0 := by linarith
    rw [div_eq_iff h1]
    exact (geom_sum_mul_neg r (6 * j + 1)).symm
  rw [hsum]
  unfold cycloQ
  simp only [map_sub, map_sum, map_pow, Polynomial.aeval_X]
  have htri : ‖(∑ t ∈ Finset.range (2 * j + 1), q ^ (3 * t)) -
        (∑ t ∈ Finset.range j, q ^ (3 * t + 1)) -
        (∑ t ∈ Finset.range j, q ^ (3 * j + 3 * t + 2))‖ ≤
      (∑ t ∈ Finset.range (2 * j + 1), r ^ (3 * t)) +
        (∑ t ∈ Finset.range j, r ^ (3 * t + 1)) +
        (∑ t ∈ Finset.range j, r ^ (3 * j + 3 * t + 2)) := by
    calc _ ≤ ‖(∑ t ∈ Finset.range (2 * j + 1), q ^ (3 * t)) -
              (∑ t ∈ Finset.range j, q ^ (3 * t + 1))‖ +
            ‖∑ t ∈ Finset.range j, q ^ (3 * j + 3 * t + 2)‖ := norm_sub_le _ _
      _ ≤ (‖∑ t ∈ Finset.range (2 * j + 1), q ^ (3 * t)‖ +
            ‖∑ t ∈ Finset.range j, q ^ (3 * t + 1)‖) +
            ‖∑ t ∈ Finset.range j, q ^ (3 * j + 3 * t + 2)‖ := by
        have hns := norm_sub_le (∑ t ∈ Finset.range (2 * j + 1), q ^ (3 * t))
          (∑ t ∈ Finset.range j, q ^ (3 * t + 1))
        linarith
      _ ≤ _ := by
        have h1 : ‖∑ t ∈ Finset.range (2 * j + 1), q ^ (3 * t)‖ ≤
            ∑ t ∈ Finset.range (2 * j + 1), r ^ (3 * t) := by
          simpa [norm_pow, r] using norm_sum_le (Finset.range (2 * j + 1)) (fun t => q ^ (3 * t))
        have h2 : ‖∑ t ∈ Finset.range j, q ^ (3 * t + 1)‖ ≤
            ∑ t ∈ Finset.range j, r ^ (3 * t + 1) := by
          simpa [norm_pow, r] using norm_sum_le (Finset.range j) (fun t => q ^ (3 * t + 1))
        have h3 : ‖∑ t ∈ Finset.range j, q ^ (3 * j + 3 * t + 2)‖ ≤
            ∑ t ∈ Finset.range j, r ^ (3 * j + 3 * t + 2) := by
          simpa [norm_pow, r] using norm_sum_le (Finset.range j) (fun t => q ^ (3 * j + 3 * t + 2))
        linarith
  refine le_trans htri ?_
  set S0 := (Finset.range (2 * j + 1)).image (fun t => 3 * t)
  set S1 := (Finset.range j).image (fun t => 3 * t + 1)
  set S2 := (Finset.range j).image (fun t => 3 * j + 3 * t + 2)
  have hS0 : ∑ t ∈ Finset.range (2 * j + 1), r ^ (3 * t) = ∑ k ∈ S0, r ^ k := by
    symm; apply Finset.sum_image; intro a _ b _ h; dsimp only at h; omega
  have hS1 : ∑ t ∈ Finset.range j, r ^ (3 * t + 1) = ∑ k ∈ S1, r ^ k := by
    symm; apply Finset.sum_image; intro a _ b _ h; dsimp only at h; omega
  have hS2 : ∑ t ∈ Finset.range j, r ^ (3 * j + 3 * t + 2) = ∑ k ∈ S2, r ^ k := by
    symm; apply Finset.sum_image; intro a _ b _ h; dsimp only at h; omega
  have hd01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]; intro x hx0 hx1
    simp only [S0, S1, Finset.mem_image] at hx0 hx1
    rcases hx0 with ⟨a, _, rfl⟩; rcases hx1 with ⟨b, _, hb⟩; omega
  have hd012 : Disjoint (S0 ∪ S1) S2 := by
    rw [Finset.disjoint_left]; intro x hx hx2
    simp only [S0, S1, S2, Finset.mem_union, Finset.mem_image] at hx hx2
    rcases hx2 with ⟨c, _, rfl⟩
    rcases hx with ⟨a, _, ha⟩ | ⟨b, _, hb⟩ <;> omega
  have hsub : S0 ∪ S1 ∪ S2 ⊆ Finset.range (6 * j + 1) := by
    intro x hx
    simp only [S0, S1, S2, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hx ⊢
    rcases hx with (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) | ⟨c, hc, rfl⟩ <;> omega
  rw [hS0, hS1, hS2, ← Finset.sum_union hd01, ← Finset.sum_union hd012]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => pow_nonneg hr0 k)

/- #### Polynomial definitions of `polyD_j, polyE_j, polyF_j` and `polyD, polyE, polyF` -/

/-- The dominant `j = 0` product `∏_{k=2}^{n-1} (1 + X^k + X^(2k))` over `ℤ`. -/
private noncomputable def polyP0 (n : ℕ) : Polynomial ℤ :=
  ∏ k ∈ Finset.Icc 2 (n - 1), (1 + Polynomial.X ^ k + Polynomial.X ^ (2 * k))

/-- The `j`-th polynomial summand `D_{n,j}(X)` in Wang's decomposition of `B_n`. -/
private noncomputable def polyD_j (n j : ℕ) : Polynomial ℤ :=
  if 3 * j + 1 < n then
    if 6 * j + 2 ≤ n then
      Polynomial.X ^ (3 * j ^ 2 + 3 * j) *
        (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + Polynomial.X ^ k + Polynomial.X ^ (2 * k))) *
        (qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3) *
        (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 - Polynomial.X ^ (3 * k)))
    else
      let M := (n - 1) / 3
      Polynomial.X ^ (3 * j ^ 2 + 3 * j) *
        (qBinom (M + j + 1) (2 * j + 1)).comp (Polynomial.X ^ 3) *
        (∏ k ∈ Finset.Icc (M + j + 2) (n - j - 1), (1 - Polynomial.X ^ (3 * k))) *
        (∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j + 1)).filter (fun k => ¬3 ∣ k), (1 - Polynomial.X ^ k))
  else 0

/-- The `j`-th polynomial summand `E_{n,j}(X)` in Wang's decomposition of `B_n`. -/
private noncomputable def polyE_j (n j : ℕ) : Polynomial ℤ :=
  if 3 * j + 1 = n then
    Polynomial.X ^ (3 * j ^ 2 + 3 * j) * borweinPoly j
  else if 3 * j + 1 < n then
    if 6 * j + 2 ≤ n then
      Polynomial.X ^ (3 * j ^ 2 + 3 * j) *
        (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + Polynomial.X ^ k + Polynomial.X ^ (2 * k))) *
        (qFC j).comp (Polynomial.X ^ 3) *
        cycloQ j *
        (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 - Polynomial.X ^ (3 * k)))
    else
      let M := (n - 1) / 3
      Polynomial.X ^ (3 * j ^ 2 + 3 * j) *
        (qBinom (M + j + 1) (2 * j + 1)).comp (Polynomial.X ^ 3) *
        (1 - Polynomial.X) *
        (∏ k ∈ Finset.Icc (M + j + 2) (n - j - 1), (1 - Polynomial.X ^ (3 * k))) *
        (∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j)).filter (fun k => ¬3 ∣ k), (1 - Polynomial.X ^ k))
  else 0

/-- The `j`-th polynomial summand `F_{n,j}(X)` (reciprocal of `E_{n,j}`). -/
private noncomputable def polyF_j (n j : ℕ) : Polynomial ℤ :=
  if 3 * j + 1 = n then
    Polynomial.X ^ (3 * j ^ 2 - 2) * borweinPoly j
  else if 3 * j + 1 < n then
    Polynomial.X ^ (3 * j) * polyE_j n j
  else 0

private noncomputable def polyD (n : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range ((n - 1) / 3 + 1), polyD_j n j

private noncomputable def polyE (n : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range ((n - 1) / 3 + 1), polyE_j n j

private noncomputable def polyF (n : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range ((n - 1) / 3 + 1), polyF_j n j

private lemma polyD_j_zero (n : ℕ) (hn : 2 ≤ n) : polyD_j n 0 = polyP0 n := by
  unfold polyD_j polyP0
  rw [if_pos (by omega), if_pos (by omega)]
  have hI : Finset.Icc n (n - 1) = ∅ := by
    ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  simp [qBinom, hI]

private lemma polyE_j_zero (n : ℕ) (hn : 2 ≤ n) : polyE_j n 0 = polyP0 n := by
  unfold polyE_j polyP0
  rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]
  have hI : Finset.Icc n (n - 1) = ∅ := by
    ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  simp [qFC, cycloQ_zero, hI]

private lemma polyF_j_zero (n : ℕ) (hn : 2 ≤ n) : polyF_j n 0 = polyP0 n := by
  unfold polyF_j
  rw [if_neg (by omega), if_pos (by omega), mul_zero, pow_zero, one_mul, polyE_j_zero n hn]

/- #### Field evaluations of `polyD_j, polyE_j, polyF_j` and algebraic consequences -/

private lemma prod_Icc_one_sub_pow {K : Type*} [Field K] (q : K)
    (hreg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) (s : ℕ) (hs : 0 < s) {a b : ℕ} (hab : a ≤ b) :
    ∏ k ∈ Finset.Icc (a + 1) b, (1 - q ^ (s * k)) = qfac q s b / qfac q s a := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    simp [qfac]
  | succ b ih =>
    by_cases hle : a ≤ b
    · have hI : Finset.Icc (a + 1) (b + 1) = insert (b + 1) (Finset.Icc (a + 1) b) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI, Finset.prod_insert (by simp), ih hle, qfac_succ q s b]
      have hf := qfac_ne_zero q hreg s a hs.ne'
      field_simp [hf]
    · have ha : a = b + 1 := by omega
      subst ha
      have hI : Finset.Icc (b + 1 + 1) (b + 1) = ∅ := by
        ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      have hf := qfac_ne_zero q hreg s (b + 1) hs.ne'
      simp only [hI, Finset.prod_empty, div_self hf]

private lemma prod_Icc_cyclo3 {K : Type*} [Field K] (q : K)
    (hreg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) {a b : ℕ} (hab : a ≤ b) :
    ∏ k ∈ Finset.Icc (a + 1) b, (1 + q ^ k + q ^ (2 * k)) =
      (qfac q 3 b * qfac q 1 a) / (qfac q 3 a * qfac q 1 b) := by
  have h1 : ∀ k ∈ Finset.Icc (a + 1) b,
      1 + q ^ k + q ^ (2 * k) = (1 - q ^ (3 * k)) / (1 - q ^ k) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have hne := hreg k (by omega)
    rw [eq_div_iff hne]
    have hp2 : q ^ (2 * k) = (q ^ k) ^ 2 := by rw [show 2 * k = k * 2 by ring, pow_mul]
    have hp3 : q ^ (3 * k) = (q ^ k) ^ 3 := by rw [show 3 * k = k * 3 by ring, pow_mul]
    rw [hp2, hp3]; ring
  rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib,
      prod_Icc_one_sub_pow q hreg 3 (by omega) hab,
      show ∏ k ∈ Finset.Icc (a + 1) b, (1 - q ^ k) =
        ∏ k ∈ Finset.Icc (a + 1) b, (1 - q ^ (1 * k)) by
          apply Finset.prod_congr rfl; intro k _; simp,
      prod_Icc_one_sub_pow q hreg 1 (by omega) hab]
  have hf1 := qfac_ne_zero q hreg 3 a (by omega)
  have hf2 := qfac_ne_zero q hreg 1 a (by omega)
  have hf3 := qfac_ne_zero q hreg 1 b (by omega)
  field_simp [hf1, hf2, hf3]

private lemma prod_Icc_non3 {K : Type*} [Field K] (q : K)
    (hreg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) {a b : ℕ} (hab : a ≤ b) :
    ∏ k ∈ (Finset.Icc (a + 1) b).filter (fun k => ¬3 ∣ k), (1 - q ^ k) =
      (qfac q 1 b * qfac q 3 (a / 3)) / (qfac q 1 a * qfac q 3 (b / 3)) := by
  have hmul : (∏ k ∈ (Finset.Icc (a + 1) b).filter (fun k => ¬3 ∣ k), (1 - q ^ k)) *
      (∏ k ∈ (Finset.Icc (a + 1) b).filter (fun k => 3 ∣ k), (1 - q ^ k)) =
      ∏ k ∈ Finset.Icc (a + 1) b, (1 - q ^ k) := by
    rw [mul_comm]
    exact Finset.prod_filter_mul_prod_filter_not (Finset.Icc (a + 1) b) (fun k => 3 ∣ k) _
  have hdiv3 : ∏ k ∈ (Finset.Icc (a + 1) b).filter (fun k => 3 ∣ k), (1 - q ^ k) =
      ∏ m ∈ Finset.Icc (a / 3 + 1) (b / 3), (1 - q ^ (3 * m)) := by
    symm
    apply Finset.prod_bij (fun m _ => 3 * m)
    · intro m hm; simp only [Finset.mem_Icc, Finset.mem_filter] at hm ⊢
      exact ⟨⟨by omega, by omega⟩, ⟨m, rfl⟩⟩
    · intro m1 _ m2 _ h; omega
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      rcases hk.2 with ⟨m, rfl⟩
      exact ⟨m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
    · intro m _; rfl
  rw [hdiv3, prod_Icc_one_sub_pow q hreg 3 (by omega) (Nat.div_le_div_right hab)] at hmul
  have hall : ∏ k ∈ Finset.Icc (a + 1) b, (1 - q ^ k) = qfac q 1 b / qfac q 1 a := by
    simpa using prod_Icc_one_sub_pow q hreg 1 (by omega) hab
  rw [hall] at hmul
  have hf1 := qfac_ne_zero q hreg 1 a (by omega)
  have hf2 := qfac_ne_zero q hreg 3 (a / 3) (by omega)
  have hf3 := qfac_ne_zero q hreg 3 (b / 3) (by omega)
  have hne : qfac q 3 (b / 3) / qfac q 3 (a / 3) ≠ 0 := div_ne_zero hf3 hf2
  rw [eq_div_iff (mul_ne_zero hf1 hf3)]
  have hmul' := congrArg (fun x => x * (qfac q 1 a * qfac q 3 (a / 3))) hmul
  field_simp [hf1, hf2] at hmul'
  linear_combination hmul'

private lemma borweinPoly_aeval {K : Type*} [Field K] (q : K)
    (hreg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) (j : ℕ) :
    Polynomial.aeval q (borweinPoly j) = qfac q 1 (3 * j) / qfac q 3 j := by
  induction j with
  | zero => simp [borweinPoly, qfac]
  | succ j ih =>
    rw [borweinPoly_succ, map_mul, ih]
    simp only [map_mul, map_sub, map_one, map_pow, Polynomial.aeval_X]
    have h3 : qfac q 1 (3 * (j + 1)) =
        qfac q 1 (3 * j) * (1 - q ^ (3 * j + 1)) * (1 - q ^ (3 * j + 2)) * (1 - q ^ (3 * j + 3)) := by
      rw [show 3 * (j + 1) = 3 * j + 2 + 1 by ring, qfac_succ q 1 (3 * j + 2),
          qfac_succ q 1 (3 * j + 1), qfac_succ q 1 (3 * j)]
      simp only [one_mul]
    rw [h3, qfac_succ q 3 j, show 3 * (j + 1) = 3 * j + 3 by ring]
    have hf1 := qfac_ne_zero q hreg 3 j (by omega)
    have hf2 := hreg (3 * j + 3) (by omega)
    field_simp [hf1, hf2]

/-- Field formula `termD` matching `polyD_j`. -/
private def termD {K : Type*} [Field K] (q : K) (n j : ℕ) : K :=
  if 3 * j + 1 < n then
    q ^ (3 * j ^ 2 + 3 * j) * qfac q 3 (n - j - 1) * qfac q 1 (3 * j + 1) /
      (qfac q 1 (n - 3 * j - 1) * qfac q 3 (2 * j + 1) * qfac q 3 j)
  else 0

/-- Field formula `termE` matching `polyE_j`. -/
private def termE {K : Type*} [Field K] (q : K) (n j : ℕ) : K :=
  if 3 * j + 1 = n then
    q ^ (3 * j ^ 2 + 3 * j) * qfac q 1 (3 * j) / qfac q 3 j
  else if 3 * j + 1 < n then
    q ^ (3 * j ^ 2 + 3 * j) * (1 - q) * qfac q 3 (n - j - 1) * qfac q 1 (3 * j) /
      (qfac q 1 (n - 3 * j - 1) * qfac q 3 (2 * j + 1) * qfac q 3 j)
  else 0

/-- Field formula `termF` matching `polyF_j`. -/
private def termF {K : Type*} [Field K] (q : K) (n j : ℕ) : K :=
  if 3 * j + 1 = n then
    q ^ (3 * j ^ 2 - 2) * qfac q 1 (3 * j) / qfac q 3 j
  else if 3 * j + 1 < n then
    q ^ (3 * j) * termE q n j
  else 0

private lemma polyD_j_aeval {K : Type*} [Field K] (q : K)
    (hreg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) (n j : ℕ) :
    Polynomial.aeval q (polyD_j n j) = termD q n j := by
  unfold polyD_j termD
  split_ifs with hlt hle
  · simp only [map_mul, map_pow, map_prod, map_add, map_sub, map_one, Polynomial.aeval_X]
    rw [show Finset.Icc (3 * j + 2) (n - 3 * j - 1) = Finset.Icc ((3 * j + 1) + 1) (n - 3 * j - 1) by
          congr 1,
        show Finset.Icc (n - 3 * j) (n - j - 1) = Finset.Icc ((n - 3 * j - 1) + 1) (n - j - 1) by
          congr 1; omega]
    rw [prod_Icc_cyclo3 q hreg (by omega : 3 * j + 1 ≤ n - 3 * j - 1),
        qBinom_comp_X_pow_aeval q hreg (by omega : j ≤ 3 * j + 1),
        prod_Icc_one_sub_pow q hreg 3 (by omega) (by omega : n - 3 * j - 1 ≤ n - j - 1)]
    rw [show 3 * j + 1 - j = 2 * j + 1 by omega]
    have hf1 := qfac_ne_zero q hreg 3 (3 * j + 1) (by omega)
    have hf2 := qfac_ne_zero q hreg 3 (n - 3 * j - 1) (by omega)
    have hf3 := qfac_ne_zero q hreg 1 (n - 3 * j - 1) (by omega)
    have hf4 := qfac_ne_zero q hreg 3 (2 * j + 1) (by omega)
    have hf5 := qfac_ne_zero q hreg 3 j (by omega)
    field_simp [hf1, hf2, hf3, hf4, hf5]
  · set M := (n - 1) / 3
    simp only [map_mul, map_pow, map_prod, map_sub, map_one, Polynomial.aeval_X]
    have hM1 : 2 * j + 1 ≤ M + j + 1 := by omega
    have hM2 : M + j + 1 ≤ n - j - 1 := by omega
    have hM3 : n - 3 * j - 1 ≤ 3 * j + 1 := by omega
    have hsub : M + j + 1 - (2 * j + 1) = M - j := by omega
    have hdiv1 : (n - 3 * j - 1) / 3 = M - j := by omega
    have hdiv2 : (3 * j + 1) / 3 = j := by omega
    rw [show Finset.Icc (M + j + 2) (n - j - 1) = Finset.Icc ((M + j + 1) + 1) (n - j - 1) by
          congr 1,
        show Finset.Icc (n - 3 * j) (3 * j + 1) = Finset.Icc ((n - 3 * j - 1) + 1) (3 * j + 1) by
          congr 1; omega]
    rw [qBinom_comp_X_pow_aeval q hreg hM1,
        prod_Icc_one_sub_pow q hreg 3 (by omega) hM2,
        prod_Icc_non3 q hreg hM3, hsub, hdiv1, hdiv2]
    have hf1 := qfac_ne_zero q hreg 3 (M + j + 1) (by omega)
    have hf2 := qfac_ne_zero q hreg 3 (M - j) (by omega)
    have hf3 := qfac_ne_zero q hreg 1 (n - 3 * j - 1) (by omega)
    have hf4 := qfac_ne_zero q hreg 3 (2 * j + 1) (by omega)
    have hf5 := qfac_ne_zero q hreg 3 j (by omega)
    field_simp [hf1, hf2, hf3, hf4, hf5]
  · simp

private lemma polyE_j_aeval {K : Type*} [Field K] (q : K)
    (hreg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) (n j : ℕ) :
    Polynomial.aeval q (polyE_j n j) = termE q n j := by
  unfold polyE_j termE
  split_ifs with heq hlt hle
  · simp only [map_mul, map_pow, Polynomial.aeval_X, borweinPoly_aeval q hreg j]
    ring
  · simp only [map_mul, map_pow, map_prod, map_add, map_sub, map_one, Polynomial.aeval_X]
    rw [show Finset.Icc (3 * j + 2) (n - 3 * j - 1) = Finset.Icc ((3 * j + 1) + 1) (n - 3 * j - 1) by
          congr 1,
        show Finset.Icc (n - 3 * j) (n - j - 1) = Finset.Icc ((n - 3 * j - 1) + 1) (n - j - 1) by
          congr 1; omega]
    rw [prod_Icc_cyclo3 q hreg (by omega : 3 * j + 1 ≤ n - 3 * j - 1),
        qFC_comp_X_pow_aeval q hreg j,
        prod_Icc_one_sub_pow q hreg 3 (by omega) (by omega : n - 3 * j - 1 ≤ n - j - 1)]
    have hcyc : Polynomial.aeval q (cycloQ j) =
        (1 + q ^ (3 * j + 1) + q ^ (6 * j + 2)) / (1 + q + q ^ 2) := by
      have h1 := congrArg (Polynomial.aeval q) (cycloQ_mul j)
      simp only [map_mul, map_add, map_one, map_pow, Polynomial.aeval_X] at h1
      have hne : 1 + q + q ^ 2 ≠ 0 := by
        intro h0
        have : 1 - q ^ 3 = (1 - q) * (1 + q + q ^ 2) := by ring
        rw [h0, mul_zero] at this
        exact hreg 3 (by omega) this
      rw [eq_div_iff hne, mul_comm]; exact h1
    rw [hcyc]
    have hq3j1 := qfac_succ q 1 (3 * j)
    rw [hq3j1]
    simp only [one_mul]
    have h13 : 1 - q ^ 3 = (1 - q) * (1 + q + q ^ 2) := by ring
    have h93 : 1 - q ^ (9 * j + 3) = (1 - q ^ (3 * j + 1)) * (1 + q ^ (3 * j + 1) + q ^ (6 * j + 2)) := by
      have hp1 : q ^ (6 * j + 2) = (q ^ (3 * j + 1)) ^ 2 := by
        rw [← pow_mul]; congr 1; ring
      have hp2 : q ^ (9 * j + 3) = (q ^ (3 * j + 1)) ^ 3 := by
        rw [← pow_mul]; congr 1; ring
      rw [hp1, hp2]; ring
    have hne_c : 1 + q + q ^ 2 ≠ 0 := by
      intro h0; rw [h0, mul_zero] at h13; exact hreg 3 (by omega) h13
    have hf1 := qfac_ne_zero q hreg 3 (3 * j + 1) (by omega)
    have hf2 := qfac_ne_zero q hreg 3 (n - 3 * j - 1) (by omega)
    have hf3 := qfac_ne_zero q hreg 1 (n - 3 * j - 1) (by omega)
    have hf4 := qfac_ne_zero q hreg 3 (2 * j + 1) (by omega)
    have hf5 := qfac_ne_zero q hreg 3 j (by omega)
    have hf6 := hreg (9 * j + 3) (by omega)
    field_simp [hne_c, hf1, hf2, hf3, hf4, hf5, hf6]
    rw [h13, h93]
    ring
  · set M := (n - 1) / 3
    simp only [map_mul, map_pow, map_prod, map_sub, map_one, Polynomial.aeval_X]
    have hM1 : 2 * j + 1 ≤ M + j + 1 := by omega
    have hM2 : M + j + 1 ≤ n - j - 1 := by omega
    have hM3 : n - 3 * j - 1 ≤ 3 * j := by omega
    have hsub : M + j + 1 - (2 * j + 1) = M - j := by omega
    have hdiv1 : (n - 3 * j - 1) / 3 = M - j := by omega
    have hdiv2 : (3 * j) / 3 = j := by omega
    rw [show Finset.Icc (M + j + 2) (n - j - 1) = Finset.Icc ((M + j + 1) + 1) (n - j - 1) by
          congr 1,
        show Finset.Icc (n - 3 * j) (3 * j) = Finset.Icc ((n - 3 * j - 1) + 1) (3 * j) by
          congr 1; omega]
    rw [qBinom_comp_X_pow_aeval q hreg hM1,
        prod_Icc_one_sub_pow q hreg 3 (by omega) hM2,
        prod_Icc_non3 q hreg hM3, hsub, hdiv1, hdiv2]
    have hf1 := qfac_ne_zero q hreg 3 (M + j + 1) (by omega)
    have hf2 := qfac_ne_zero q hreg 3 (M - j) (by omega)
    have hf3 := qfac_ne_zero q hreg 1 (n - 3 * j - 1) (by omega)
    have hf4 := qfac_ne_zero q hreg 3 (2 * j + 1) (by omega)
    have hf5 := qfac_ne_zero q hreg 3 j (by omega)
    field_simp [hf1, hf2, hf3, hf4, hf5]
  · simp

private lemma polyF_j_aeval {K : Type*} [Field K] (q : K)
    (hreg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) (n j : ℕ) :
    Polynomial.aeval q (polyF_j n j) = termF q n j := by
  unfold polyF_j termF
  split_ifs with heq hlt
  · simp only [map_mul, map_pow, Polynomial.aeval_X, borweinPoly_aeval q hreg j]
    ring
  · simp only [map_mul, map_pow, Polynomial.aeval_X, polyE_j_aeval q hreg n j]
  · simp

private lemma termB_eq_termD_add_termE {K : Type*} [Field K] (q : K)
    (hreg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) (n j : ℕ) :
    termB q n j = q * (1 + q ^ n) * termD q n j + termE q n j := by
  by_cases heq : 3 * j + 1 = n
  · unfold termB termD termE
    rw [if_pos heq, if_neg (by omega), if_pos heq]; ring
  · by_cases hlt : 3 * j + 1 < n
    · unfold termB termD termE
      rw [if_neg heq, if_pos hlt, if_pos hlt, if_neg heq, if_pos hlt]
      rw [qfac_succ q 1 (3 * j)]
      simp only [one_mul]
      have hf1 := qfac_ne_zero q hreg 1 (n - 3 * j - 1) (by omega)
      have hf2 := qfac_ne_zero q hreg 3 (2 * j + 1) (by omega)
      have hf3 := qfac_ne_zero q hreg 3 j (by omega)
      have hp1 : q * q ^ (3 * j + 1) = q ^ (3 * j + 2) := by rw [← pow_succ']
      have hp2 : q * q ^ n = q ^ (n + 1) := by rw [← pow_succ']
      have hp3 : q * q ^ n * q ^ (3 * j + 1) = q ^ (n + 3 * j + 2) := by
        rw [mul_assoc, ← pow_add, ← pow_succ']
        rw [show n + (3 * j + 1) + 1 = n + 3 * j + 2 by omega]
      field_simp [hf1, hf2, hf3]
      linear_combination q ^ (3 * j ^ 2 + 3 * j) * qfac q 3 (n - j - 1) * qfac q 1 (3 * j) *
        (-hp1 + hp2 - hp3)
    · unfold termB termD termE
      rw [if_neg heq, if_neg hlt, if_neg hlt, if_neg heq, if_neg hlt]; ring

/-- Polynomial equality in `ℤ[X]` from agreement of evaluations on `(0, 1) ⊂ ℝ`. -/
private lemma poly_eq_of_aeval_Ioo (P Q : Polynomial ℤ)
    (h : ∀ r : ℝ, 0 < r → r < 1 → Polynomial.aeval r P = Polynomial.aeval r Q) : P = Q := by
  have hmap : P.map (Int.castRingHom ℝ) = Q.map (Int.castRingHom ℝ) := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hinf : (Set.Ioo (0 : ℝ) 1).Infinite := Set.Ioo_infinite (by norm_num)
    refine hinf.mono ?_
    intro r hr
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using h r hr.1 hr.2
  ext k
  have hk := congrArg (fun p : Polynomial ℝ => p.coeff k) hmap
  simp only [Polynomial.coeff_map, eq_intCast] at hk
  exact_mod_cast hk

private lemma polyB_eq_D_add_E (n : ℕ) :
    polyB n = Polynomial.X * (1 + Polynomial.X ^ n) * polyD n + polyE n := by
  apply poly_eq_of_aeval_Ioo
  intro r hr0 hr1
  have hreg : ∀ k : ℕ, k ≠ 0 → 1 - r ^ k ≠ 0 := by
    intro k hk; have := pow_lt_one₀ hr0.le hr1 hk; linarith
  have hB := (andrews_thm41 r hreg n).2.1
  rw [hB]
  simp only [polyD, polyE, map_add, map_mul, map_one, map_pow, map_sum, Polynomial.aeval_X]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have htrim : ∑ j ∈ Finset.range (n + 1), termB r n j =
      ∑ j ∈ Finset.range ((n - 1) / 3 + 1), termB r n j := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j _ hj
    simp only [Finset.mem_range] at hj
    exact termB_eq_zero r (by omega)
  rw [htrim]
  apply Finset.sum_congr rfl
  intro j _
  rw [polyD_j_aeval r hreg n j, polyE_j_aeval r hreg n j, termB_eq_termD_add_termE r hreg n j]

/- #### Automatic degree bound & reciprocity from `r^d * P(r⁻¹) = Q(r)` on `(0, 1)` -/

private lemma poly_eval_inv_mul_pow (P : Polynomial ℤ) (N : ℕ) (hN : P.natDegree ≤ N)
    {r : ℝ} (hr : r ≠ 0) :
    r ^ N * Polynomial.aeval r⁻¹ P =
      Polynomial.aeval r (∑ i ∈ Finset.range (N + 1), Polynomial.monomial i (P.coeff (N - i))) := by
  rw [Polynomial.aeval_eq_sum_range' (n := N + 1) (by omega), Finset.mul_sum]
  simp only [map_sum, Polynomial.aeval_monomial, eq_intCast, zsmul_eq_mul]
  symm
  apply Finset.sum_bij (fun i _ => N - i)
  · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
  · intro i1 hi1 i2 hi2 h; simp only [Finset.mem_range] at hi1 hi2; omega
  · intro j hj; simp only [Finset.mem_range] at hj
    exact ⟨N - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi; simp only [Finset.mem_range] at hi
    rw [inv_pow, mul_left_comm, mul_comm (r ^ N)]
    have : (r ^ (N - i))⁻¹ * r ^ N = r ^ i := by
      rw [inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hr), ← pow_add]
      congr 1; omega
    rw [this, mul_comm]

/-- If `r^d * P(r⁻¹) = Q(r)` for all `r ∈ (0, 1)`, then `P.natDegree ≤ d` and `P.coeff (d - m) = Q.coeff m`. -/
private lemma natDegree_le_and_reciprocal_of_eval_inv (P Q : Polynomial ℤ) (d : ℕ)
    (h : ∀ r : ℝ, 0 < r → r < 1 → r ^ d * Polynomial.aeval r⁻¹ P = Polynomial.aeval r Q) :
    (∀ k > d, P.coeff k = 0) ∧ (∀ m ≤ d, P.coeff (d - m) = Q.coeff m) := by
  set N := max d P.natDegree
  have hrev_eq : (∑ i ∈ Finset.range (N + 1), Polynomial.monomial i (P.coeff (N - i))) =
      Polynomial.X ^ (N - d) * Q := by
    apply poly_eq_of_aeval_Ioo
    intro r hr0 hr1
    rw [← poly_eval_inv_mul_pow P N (le_max_right _ _) hr0.ne']
    simp only [map_mul, map_pow, Polynomial.aeval_X]
    rw [← h r hr0 hr1, ← mul_assoc, ← pow_add, show N - d + d = N by omega]
  have hN_le : P.natDegree ≤ d := by
    by_contra hgt; push Not at hgt
    have hP0 : P ≠ 0 := by intro h0; subst h0; simp at hgt
    have hNd : N = P.natDegree := max_eq_right hgt.le
    have hc0 := congrArg (fun p : Polynomial ℤ => p.coeff 0) hrev_eq
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_X_pow_mul'] at hc0
    rw [Finset.sum_eq_single 0] at hc0
    · simp only [↓reduceIte, Nat.sub_zero, hNd] at hc0
      rw [if_neg (by omega)] at hc0
      exact Polynomial.leadingCoeff_ne_zero.mpr hP0 hc0
    · intro i _ hi; rw [if_neg hi]
    · intro h0'; exact absurd (Finset.mem_range.mpr (by omega)) h0'
  have hN_eq : N = d := max_eq_left hN_le
  rw [hN_eq, Nat.sub_self, pow_zero, one_mul] at hrev_eq
  refine ⟨fun k hk => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), fun m hm => ?_⟩
  have hcm := congrArg (fun p : Polynomial ℤ => p.coeff m) hrev_eq
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial] at hcm
  rw [Finset.sum_eq_single m] at hcm
  · simpa using hcm
  · intro i _ hi; rw [if_neg hi]
  · intro h0'; exact absurd (Finset.mem_range.mpr (by omega)) h0'

private lemma two_mul_tri (m : ℕ) : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd

private lemma qfac_inv {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (s m : ℕ) :
    qfac q⁻¹ s m = (-1 : K) ^ m * (q ^ (s * (m * (m + 1) / 2)))⁻¹ * qfac q s m := by
  induction m with
  | zero => simp [qfac]
  | succ m ih =>
    rw [qfac_succ q⁻¹ s m, qfac_succ q s m, ih]
    have htri : (m + 1) * (m + 1 + 1) / 2 = m * (m + 1) / 2 + (m + 1) := by
      have h1 := two_mul_tri (m + 1)
      have h2 := two_mul_tri m
      have h3 : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
      omega
    have hqp : q ^ (s * ((m + 1) * (m + 1 + 1) / 2)) =
        q ^ (s * (m * (m + 1) / 2)) * q ^ (s * (m + 1)) := by
      rw [htri, mul_add, pow_add]
    rw [hqp, mul_inv, pow_succ, inv_pow]
    have hne : q ^ (s * (m + 1)) ≠ 0 := pow_ne_zero _ hq
    field_simp [hne]
    ring

private lemma termD_inv {K : Type*} [Field K] {q : K} (hq : q ≠ 0)
    (hreg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    q ^ (n ^ 2 - n - 2) * termD q⁻¹ n j = termD q n j := by
  unfold termD
  split_ifs with hlt
  · rw [qfac_inv hq 3 (n - j - 1), qfac_inv hq 1 (3 * j + 1),
        qfac_inv hq 1 (n - 3 * j - 1), qfac_inv hq 3 (2 * j + 1), qfac_inv hq 3 j]
    have hsign_num : (-1 : K) ^ (n - j - 1) * (-1 : K) ^ (3 * j + 1) =
        (-1 : K) ^ (n - 3 * j - 1) * (-1 : K) ^ (2 * j + 1) * (-1 : K) ^ j := by
      rw [← pow_add, ← pow_add, ← pow_add]
      have heq : (n - j - 1) + (3 * j + 1) = ((n - 3 * j - 1) + (2 * j + 1) + j) + 2 * j := by omega
      rw [heq, pow_add, pow_mul]; norm_num
    have hexp : (n ^ 2 - n - 2) + 1 * ((n - 3 * j - 1) * (n - 3 * j - 1 + 1) / 2) +
          3 * ((2 * j + 1) * (2 * j + 1 + 1) / 2) + 3 * (j * (j + 1) / 2) =
        (3 * j ^ 2 + 3 * j) + (3 * j ^ 2 + 3 * j) +
          3 * ((n - j - 1) * (n - j - 1 + 1) / 2) + 1 * ((3 * j + 1) * (3 * j + 1 + 1) / 2) := by
      have h2 := congrArg (fun x => x) (two_mul_tri (n - 3 * j - 1))
      have h3 := two_mul_tri (2 * j + 1)
      have h4 := two_mul_tri j
      have h5 := two_mul_tri (n - j - 1)
      have h6 := two_mul_tri (3 * j + 1)
      have hnn : n + 2 ≤ n ^ 2 := by nlinarith
      suffices h2eq : 2 * ((n ^ 2 - n - 2) + 1 * ((n - 3 * j - 1) * (n - 3 * j - 1 + 1) / 2) +
            3 * ((2 * j + 1) * (2 * j + 1 + 1) / 2) + 3 * (j * (j + 1) / 2)) =
          2 * ((3 * j ^ 2 + 3 * j) + (3 * j ^ 2 + 3 * j) +
            3 * ((n - j - 1) * (n - j - 1 + 1) / 2) + 1 * ((3 * j + 1) * (3 * j + 1 + 1) / 2)) by
        omega
      have hstep : 2 * ((n ^ 2 - n - 2) + 1 * ((n - 3 * j - 1) * (n - 3 * j - 1 + 1) / 2) +
            3 * ((2 * j + 1) * (2 * j + 1 + 1) / 2) + 3 * (j * (j + 1) / 2)) =
          2 * (n ^ 2 - n - 2) + (n - 3 * j - 1) * (n - 3 * j - 1 + 1) +
            3 * ((2 * j + 1) * (2 * j + 1 + 1)) + 3 * (j * (j + 1)) := by omega
      have hstepR : 2 * ((3 * j ^ 2 + 3 * j) + (3 * j ^ 2 + 3 * j) +
            3 * ((n - j - 1) * (n - j - 1 + 1) / 2) + 1 * ((3 * j + 1) * (3 * j + 1 + 1) / 2)) =
          4 * (3 * j ^ 2 + 3 * j) + 3 * ((n - j - 1) * (n - j - 1 + 1)) +
            (3 * j + 1) * (3 * j + 1 + 1) := by omega
      rw [hstep, hstepR]
      zify [show 3 * j ≤ n by omega, show 1 ≤ n - 3 * j by omega,
            show j ≤ n by omega, show 1 ≤ n - j by omega,
            show n ≤ n ^ 2 by nlinarith, show 2 ≤ n ^ 2 - n by omega]
      ring
    have hpow : q ^ (n ^ 2 - n - 2) * q ^ (1 * ((n - 3 * j - 1) * (n - 3 * j - 1 + 1) / 2)) *
          q ^ (3 * ((2 * j + 1) * (2 * j + 1 + 1) / 2)) * q ^ (3 * (j * (j + 1) / 2)) =
        q ^ (3 * j ^ 2 + 3 * j) * q ^ (3 * j ^ 2 + 3 * j) *
          q ^ (3 * ((n - j - 1) * (n - j - 1 + 1) / 2)) * q ^ (1 * ((3 * j + 1) * (3 * j + 1 + 1) / 2)) := by
      simp only [← pow_add, hexp]
    have hf1 := qfac_ne_zero q hreg 1 (n - 3 * j - 1) (by omega)
    have hf2 := qfac_ne_zero q hreg 3 (2 * j + 1) (by omega)
    have hf3 := qfac_ne_zero q hreg 3 j (by omega)
    have hqpow : ∀ k : ℕ, q ^ k ≠ 0 := fun k => pow_ne_zero k hq
    have hm1 : (-1 : K) ^ (n - 3 * j - 1) ≠ 0 := by simp
    have hm2 : (-1 : K) ^ (2 * j + 1) ≠ 0 := by simp
    have hm3 : (-1 : K) ^ j ≠ 0 := by simp
    rw [inv_pow]
    field_simp [hf1, hf2, hf3, hm1, hm2, hm3, hqpow]
    calc _ = (q ^ (n ^ 2 - n - 2) * q ^ (1 * ((n - 3 * j - 1) * (n - 3 * j - 1 + 1) / 2)) *
              q ^ (3 * ((2 * j + 1) * (2 * j + 1 + 1) / 2)) * q ^ (3 * (j * (j + 1) / 2))) *
              ((-1 : K) ^ (n - j - 1) * (-1 : K) ^ (3 * j + 1)) *
              (qfac q 3 (n - j - 1) * qfac q 1 (3 * j + 1)) := by ring
      _ = _ := by rw [hpow, hsign_num]; ring
  · ring

private lemma termE_inv {K : Type*} [Field K] {q : K} (hq : q ≠ 0)
    (hreg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    q ^ (n ^ 2 - n - 2) * termE q⁻¹ n j = termF q n j := by
  unfold termE termF
  split_ifs with heq hlt
  · have hj1 : 1 ≤ j := by omega
    rw [qfac_inv hq 1 (3 * j), qfac_inv hq 3 j]
    have hsign : (-1 : K) ^ (3 * j) = (-1 : K) ^ j := by
      have : 3 * j = j + 2 * j := by ring
      rw [this, pow_add, pow_mul]; norm_num
    have hexp : (n ^ 2 - n - 2) + 3 * (j * (j + 1) / 2) =
        (3 * j ^ 2 + 3 * j) + (3 * j ^ 2 - 2) + 1 * (3 * j * (3 * j + 1) / 2) := by
      have hn' : n = 3 * j + 1 := heq.symm
      subst hn'
      have h1 := two_mul_tri j
      have h2 := two_mul_tri (3 * j)
      suffices h2eq : 2 * (((3 * j + 1) ^ 2 - (3 * j + 1) - 2) + 3 * (j * (j + 1) / 2)) =
          2 * ((3 * j ^ 2 + 3 * j) + (3 * j ^ 2 - 2) + 1 * (3 * j * (3 * j + 1) / 2)) by omega
      have hL : 2 * (((3 * j + 1) ^ 2 - (3 * j + 1) - 2) + 3 * (j * (j + 1) / 2)) =
          2 * ((3 * j + 1) ^ 2 - (3 * j + 1) - 2) + 3 * (j * (j + 1)) := by omega
      have hR : 2 * ((3 * j ^ 2 + 3 * j) + (3 * j ^ 2 - 2) + 1 * (3 * j * (3 * j + 1) / 2)) =
          2 * (3 * j ^ 2 + 3 * j) + 2 * (3 * j ^ 2 - 2) + 3 * j * (3 * j + 1) := by omega
      rw [hL, hR]
      have ha : 3 * j + 1 ≤ (3 * j + 1) ^ 2 := by nlinarith
      have hb : 2 ≤ (3 * j + 1) ^ 2 - (3 * j + 1) := by
        have : (3 * j + 1) + 2 ≤ (3 * j + 1) ^ 2 := by nlinarith
        omega
      have hc : 2 ≤ 3 * j ^ 2 := by nlinarith
      zify [ha, hb, hc]
      ring
    have hpow : q ^ (n ^ 2 - n - 2) * q ^ (3 * (j * (j + 1) / 2)) =
        q ^ (3 * j ^ 2 + 3 * j) * q ^ (3 * j ^ 2 - 2) * q ^ (1 * (3 * j * (3 * j + 1) / 2)) := by
      simp only [← pow_add, hexp]
    have hf := qfac_ne_zero q hreg 3 j (by omega)
    have hm : (-1 : K) ^ j ≠ 0 := by simp
    have hqpow : ∀ k : ℕ, q ^ k ≠ 0 := fun k => pow_ne_zero k hq
    rw [inv_pow]
    field_simp [hf, hm, hqpow]
    calc _ = (q ^ (n ^ 2 - n - 2) * q ^ (3 * (j * (j + 1) / 2))) * (-1 : K) ^ (3 * j) * qfac q 1 (3 * j) := by ring
      _ = _ := by rw [hpow, hsign]; ring
  · unfold termE
    rw [if_neg heq, if_pos hlt]
    rw [qfac_inv hq 3 (n - j - 1), qfac_inv hq 1 (3 * j),
        qfac_inv hq 1 (n - 3 * j - 1), qfac_inv hq 3 (2 * j + 1), qfac_inv hq 3 j]
    have h1q : 1 - q⁻¹ = (-1 : K) * q⁻¹ * (1 - q) := by field_simp [hq]; ring
    rw [h1q]
    have hsign_num : (-1 : K) * (-1 : K) ^ (n - j - 1) * (-1 : K) ^ (3 * j) =
        (-1 : K) ^ (n - 3 * j - 1) * (-1 : K) ^ (2 * j + 1) * (-1 : K) ^ j := by
      rw [← pow_succ', ← pow_add, ← pow_add, ← pow_add]
      have heq : (n - j - 1 + 1) + 3 * j = ((n - 3 * j - 1) + (2 * j + 1) + j) + 2 * j := by omega
      rw [heq, pow_add, pow_mul]; norm_num
    have hexp : (n ^ 2 - n - 2) + 1 * ((n - 3 * j - 1) * (n - 3 * j - 1 + 1) / 2) +
          3 * ((2 * j + 1) * (2 * j + 1 + 1) / 2) + 3 * (j * (j + 1) / 2) =
        (3 * j ^ 2 + 3 * j) + 1 + (3 * j) + (3 * j ^ 2 + 3 * j) +
          3 * ((n - j - 1) * (n - j - 1 + 1) / 2) + 1 * (3 * j * (3 * j + 1) / 2) := by
      have h2 := two_mul_tri (n - 3 * j - 1)
      have h3 := two_mul_tri (2 * j + 1)
      have h4 := two_mul_tri j
      have h5 := two_mul_tri (n - j - 1)
      have h6 := two_mul_tri (3 * j)
      have hnn : n + 2 ≤ n ^ 2 := by nlinarith
      suffices h2eq : 2 * ((n ^ 2 - n - 2) + 1 * ((n - 3 * j - 1) * (n - 3 * j - 1 + 1) / 2) +
            3 * ((2 * j + 1) * (2 * j + 1 + 1) / 2) + 3 * (j * (j + 1) / 2)) =
          2 * ((3 * j ^ 2 + 3 * j) + 1 + (3 * j) + (3 * j ^ 2 + 3 * j) +
            3 * ((n - j - 1) * (n - j - 1 + 1) / 2) + 1 * (3 * j * (3 * j + 1) / 2)) by omega
      have hstep : 2 * ((n ^ 2 - n - 2) + 1 * ((n - 3 * j - 1) * (n - 3 * j - 1 + 1) / 2) +
            3 * ((2 * j + 1) * (2 * j + 1 + 1) / 2) + 3 * (j * (j + 1) / 2)) =
          2 * (n ^ 2 - n - 2) + (n - 3 * j - 1) * (n - 3 * j - 1 + 1) +
            3 * ((2 * j + 1) * (2 * j + 1 + 1)) + 3 * (j * (j + 1)) := by omega
      have hstepR : 2 * ((3 * j ^ 2 + 3 * j) + 1 + (3 * j) + (3 * j ^ 2 + 3 * j) +
            3 * ((n - j - 1) * (n - j - 1 + 1) / 2) + 1 * (3 * j * (3 * j + 1) / 2)) =
          4 * (3 * j ^ 2 + 3 * j) + 2 + 6 * j + 3 * ((n - j - 1) * (n - j - 1 + 1)) +
            3 * j * (3 * j + 1) := by omega
      rw [hstep, hstepR]
      zify [show 3 * j ≤ n by omega, show 1 ≤ n - 3 * j by omega,
            show j ≤ n by omega, show 1 ≤ n - j by omega,
            show n ≤ n ^ 2 by nlinarith, show 2 ≤ n ^ 2 - n by omega]
      ring
    have hpow : q ^ (n ^ 2 - n - 2) * q ^ (1 * ((n - 3 * j - 1) * (n - 3 * j - 1 + 1) / 2)) *
          q ^ (3 * ((2 * j + 1) * (2 * j + 1 + 1) / 2)) * q ^ (3 * (j * (j + 1) / 2)) =
        q ^ (3 * j ^ 2 + 3 * j) * q * q ^ (3 * j) * q ^ (3 * j ^ 2 + 3 * j) *
          q ^ (3 * ((n - j - 1) * (n - j - 1 + 1) / 2)) * q ^ (1 * (3 * j * (3 * j + 1) / 2)) := by
      rw [show q ^ (3 * j ^ 2 + 3 * j) * q = q ^ (3 * j ^ 2 + 3 * j + 1) by exact (pow_succ q _).symm]
      simp only [← pow_add, hexp]
    have hf1 := qfac_ne_zero q hreg 1 (n - 3 * j - 1) (by omega)
    have hf2 := qfac_ne_zero q hreg 3 (2 * j + 1) (by omega)
    have hf3 := qfac_ne_zero q hreg 3 j (by omega)
    have hqpow : ∀ k : ℕ, q ^ k ≠ 0 := fun k => pow_ne_zero k hq
    have hm1 : (-1 : K) ^ (n - 3 * j - 1) ≠ 0 := by simp
    have hm2 : (-1 : K) ^ (2 * j + 1) ≠ 0 := by simp
    have hm3 : (-1 : K) ^ j ≠ 0 := by simp
    rw [inv_pow]
    field_simp [hq, hf1, hf2, hf3, hm1, hm2, hm3, hqpow]
    calc _ = (q ^ (n ^ 2 - n - 2) * q ^ (1 * ((n - 3 * j - 1) * (n - 3 * j - 1 + 1) / 2)) *
              q ^ (3 * ((2 * j + 1) * (2 * j + 1 + 1) / 2)) * q ^ (3 * (j * (j + 1) / 2))) *
              ((-1 : K) * (-1 : K) ^ (n - j - 1) * (-1 : K) ^ (3 * j)) *
              ((1 - q) * qfac q 3 (n - j - 1) * qfac q 1 (3 * j)) := by ring
      _ = _ := by rw [hpow, hsign_num]; ring
  · ring

private lemma polyD_deg_and_palindromic {n : ℕ} (hn : 2 ≤ n) :
    (∀ k > n ^ 2 - n - 2, (polyD n).coeff k = 0) ∧
    (∀ m ≤ n ^ 2 - n - 2, (polyD n).coeff (n ^ 2 - n - 2 - m) = (polyD n).coeff m) := by
  apply natDegree_le_and_reciprocal_of_eval_inv
  intro r hr0 hr1
  have hreg : ∀ k : ℕ, k ≠ 0 → 1 - r ^ k ≠ 0 := by
    intro k hk; have := pow_lt_one₀ hr0.le hr1 hk; linarith
  have hreg_inv : ∀ k : ℕ, k ≠ 0 → 1 - (r⁻¹) ^ k ≠ 0 := by
    intro k hk; have : 1 < (r⁻¹) ^ k := one_lt_pow₀ (one_lt_inv₀ hr0 |>.mpr hr1) hk; linarith
  simp only [polyD, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [polyD_j_aeval r⁻¹ hreg_inv n j, polyD_j_aeval r hreg n j]
  exact termD_inv hr0.ne' hreg hn j

private lemma polyE_deg_and_reciprocal {n : ℕ} (hn : 2 ≤ n) :
    (∀ k > n ^ 2 - n - 2, (polyE n).coeff k = 0) ∧
    (∀ m ≤ n ^ 2 - n - 2, (polyE n).coeff (n ^ 2 - n - 2 - m) = (polyF n).coeff m) := by
  apply natDegree_le_and_reciprocal_of_eval_inv
  intro r hr0 hr1
  have hreg : ∀ k : ℕ, k ≠ 0 → 1 - r ^ k ≠ 0 := by
    intro k hk; have := pow_lt_one₀ hr0.le hr1 hk; linarith
  have hreg_inv : ∀ k : ℕ, k ≠ 0 → 1 - (r⁻¹) ^ k ≠ 0 := by
    intro k hk; have : 1 < (r⁻¹) ^ k := one_lt_pow₀ (one_lt_inv₀ hr0 |>.mpr hr1) hk; linarith
  simp only [polyE, polyF, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [polyE_j_aeval r⁻¹ hreg_inv n j, polyF_j_aeval r hreg n j]
  exact termE_inv hr0.ne' hreg hn j

/- #### Auxiliary upper-bound functions `tildeD, tildeE, tildeF` and norm bounds -/

private noncomputable def tildeD (n j : ℕ) (r : ℝ) : ℝ :=
  if 3 * j + 1 < n then
    if 6 * j + 2 ≤ n then
      r ^ (3 * j ^ 2 + 3 * j) *
        (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k))) *
        Polynomial.aeval (r ^ 3) (qBinom (3 * j + 1) j) *
        (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k)))
    else
      let M := (n - 1) / 3
      r ^ (3 * j ^ 2 + 3 * j) *
        Polynomial.aeval (r ^ 3) (qBinom (M + j + 1) (2 * j + 1)) *
        (∏ k ∈ Finset.Icc (M + j + 2) (n - j - 1), (1 + r ^ (3 * k))) *
        (∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j + 1)).filter (fun k => ¬3 ∣ k), (1 + r ^ k))
  else 0

private noncomputable def tildeE (n j : ℕ) (r : ℝ) : ℝ :=
  if 3 * j + 1 = n then
    r ^ (3 * j ^ 2 + 3 * j) * ∏ i ∈ Finset.range j, (1 + r ^ (3 * i + 1)) * (1 + r ^ (3 * i + 2))
  else if 3 * j + 1 < n then
    if 6 * j + 2 ≤ n then
      r ^ (3 * j ^ 2 + 3 * j) *
        (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k))) *
        Polynomial.aeval (r ^ 3) (qFC j) *
        ((1 - r ^ (6 * j + 1)) / (1 - r)) *
        (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k)))
    else
      let M := (n - 1) / 3
      r ^ (3 * j ^ 2 + 3 * j) *
        Polynomial.aeval (r ^ 3) (qBinom (M + j + 1) (2 * j + 1)) *
        (1 + r) *
        (∏ k ∈ Finset.Icc (M + j + 2) (n - j - 1), (1 + r ^ (3 * k))) *
        (∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j)).filter (fun k => ¬3 ∣ k), (1 + r ^ k))
  else 0

private noncomputable def tildeF (n j : ℕ) (r : ℝ) : ℝ :=
  if 3 * j + 1 = n then
    r ^ (3 * j ^ 2 - 2) * ∏ i ∈ Finset.range j, (1 + r ^ (3 * i + 1)) * (1 + r ^ (3 * i + 2))
  else if 3 * j + 1 < n then
    r ^ (3 * j) * tildeE n j r
  else 0

private lemma tildeD_zero (n : ℕ) (hn : 2 ≤ n) (r : ℝ) :
    tildeD n 0 r = Polynomial.aeval r (polyP0 n) := by
  unfold tildeD polyP0
  rw [if_pos (by omega), if_pos (by omega)]
  have hI : Finset.Icc n (n - 1) = ∅ := by
    ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  simp [qBinom, hI]

private lemma tildeE_zero (n : ℕ) (hn : 2 ≤ n) {r : ℝ} (hr1 : r < 1) :
    tildeE n 0 r = Polynomial.aeval r (polyP0 n) := by
  unfold tildeE polyP0
  rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]
  have hI : Finset.Icc n (n - 1) = ∅ := by
    ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  have hne : 1 - r ≠ 0 := by linarith
  simp [qFC, hI, hne]

private lemma tildeF_zero (n : ℕ) (hn : 2 ≤ n) {r : ℝ} (hr1 : r < 1) :
    tildeF n 0 r = Polynomial.aeval r (polyP0 n) := by
  unfold tildeF
  rw [if_neg (by omega), if_pos (by omega), mul_zero, pow_zero, one_mul, tildeE_zero n hn hr1]

private lemma norm_polyD_j_le (n j : ℕ) (q : ℂ) :
    ‖Polynomial.aeval q (polyD_j n j)‖ ≤ tildeD n j ‖q‖ := by
  set r := ‖q‖
  have hr0 : 0 ≤ r := norm_nonneg q
  unfold polyD_j tildeD
  split_ifs with hlt hle
  · simp only [map_mul, map_pow, map_prod, map_add, map_sub, map_one, Polynomial.aeval_X,
      norm_mul, norm_pow, norm_prod]
    have h1 : ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), ‖1 + q ^ k + q ^ (2 * k)‖ ≤
        ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k)) := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro k _
      calc ‖1 + q ^ k + q ^ (2 * k)‖ ≤ ‖1 + q ^ k‖ + ‖q ^ (2 * k)‖ := norm_add_le _ _
        _ ≤ (‖(1 : ℂ)‖ + ‖q ^ k‖) + ‖q ^ (2 * k)‖ := by linarith [norm_add_le (1 : ℂ) (q ^ k)]
        _ = 1 + r ^ k + r ^ (2 * k) := by simp [r]
    have h2 : ‖Polynomial.aeval q ((qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3))‖ ≤
        Polynomial.aeval (r ^ 3) (qBinom (3 * j + 1) j) := by
      rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X, ← norm_pow]
      exact norm_aeval_poly_le_of_nonneg _ (qBinom_coeff_nonneg (3 * j + 1) j) (q ^ 3)
    have h3 : ∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), ‖1 - q ^ (3 * k)‖ ≤
        ∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k)) := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro k _
      calc ‖1 - q ^ (3 * k)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (3 * k)‖ := norm_sub_le _ _
        _ = 1 + r ^ (3 * k) := by simp [r]
    have hnn1 : 0 ≤ ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k)) :=
      Finset.prod_nonneg fun k _ => by positivity
    have hnn2 : 0 ≤ Polynomial.aeval (r ^ 3) (qBinom (3 * j + 1) j) :=
      le_trans (norm_nonneg _) h2
    have hnn3 : 0 ≤ ∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k)) :=
      Finset.prod_nonneg fun k _ => by positivity
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 (pow_nonneg hr0 _)) h2
        (norm_nonneg _) (mul_nonneg (pow_nonneg hr0 _) hnn1)) h3
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (mul_nonneg (mul_nonneg (pow_nonneg hr0 _) hnn1) hnn2)
  · set M := (n - 1) / 3
    simp only [map_mul, map_pow, map_prod, map_sub, map_one, Polynomial.aeval_X,
      norm_mul, norm_pow, norm_prod]
    have h1 : ‖Polynomial.aeval q ((qBinom (M + j + 1) (2 * j + 1)).comp (Polynomial.X ^ 3))‖ ≤
        Polynomial.aeval (r ^ 3) (qBinom (M + j + 1) (2 * j + 1)) := by
      rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X, ← norm_pow]
      exact norm_aeval_poly_le_of_nonneg _ (qBinom_coeff_nonneg (M + j + 1) (2 * j + 1)) (q ^ 3)
    have h2 : ∏ k ∈ Finset.Icc (M + j + 2) (n - j - 1), ‖1 - q ^ (3 * k)‖ ≤
        ∏ k ∈ Finset.Icc (M + j + 2) (n - j - 1), (1 + r ^ (3 * k)) := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro k _; calc ‖1 - q ^ (3 * k)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (3 * k)‖ := norm_sub_le _ _
        _ = 1 + r ^ (3 * k) := by simp [r]
    have h3 : ∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j + 1)).filter (fun k => ¬3 ∣ k), ‖1 - q ^ k‖ ≤
        ∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j + 1)).filter (fun k => ¬3 ∣ k), (1 + r ^ k) := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro k _; calc ‖1 - q ^ k‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ k‖ := norm_sub_le _ _
        _ = 1 + r ^ k := by simp [r]
    have hnn1 : 0 ≤ Polynomial.aeval (r ^ 3) (qBinom (M + j + 1) (2 * j + 1)) :=
      le_trans (norm_nonneg _) h1
    have hnn2 : 0 ≤ ∏ k ∈ Finset.Icc (M + j + 2) (n - j - 1), (1 + r ^ (3 * k)) :=
      Finset.prod_nonneg fun _ _ => by positivity
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 (pow_nonneg hr0 _)) h2
        (Finset.prod_nonneg fun _ _ => norm_nonneg _) (mul_nonneg (pow_nonneg hr0 _) hnn1)) h3
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (mul_nonneg (mul_nonneg (pow_nonneg hr0 _) hnn1) hnn2)
  · simp

private lemma norm_polyE_j_le_of_le_20 (n j : ℕ) (hj : j ≤ 20 ∨ ¬(6 * j + 2 ≤ n)) (q : ℂ) (hr1 : ‖q‖ < 1) :
    ‖Polynomial.aeval q (polyE_j n j)‖ ≤ tildeE n j ‖q‖ := by
  set r := ‖q‖
  have hr0 : 0 ≤ r := norm_nonneg q
  unfold polyE_j tildeE
  split_ifs with heq hlt hle
  · simp only [borweinPoly, map_mul, map_pow, map_prod, map_sub, map_one, Polynomial.aeval_X,
      norm_mul, norm_pow, norm_prod]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr0 _)
    apply Finset.prod_le_prod (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    intro i _
    exact mul_le_mul
      (by calc ‖1 - q ^ (3 * i + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (3 * i + 1)‖ := norm_sub_le _ _
            _ = 1 + r ^ (3 * i + 1) := by simp [r])
      (by calc ‖1 - q ^ (3 * i + 2)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (3 * i + 2)‖ := norm_sub_le _ _
            _ = 1 + r ^ (3 * i + 2) := by simp [r])
      (norm_nonneg _) (by positivity)
  · have hj20 : j ≤ 20 := hj.resolve_right (not_not.mpr hle)
    simp only [map_mul, map_pow, map_prod, map_add, map_sub, map_one, Polynomial.aeval_X,
      norm_mul, norm_pow, norm_prod]
    have h1 : ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), ‖1 + q ^ k + q ^ (2 * k)‖ ≤
        ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k)) := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro k _
      calc ‖1 + q ^ k + q ^ (2 * k)‖ ≤ ‖1 + q ^ k‖ + ‖q ^ (2 * k)‖ := norm_add_le _ _
        _ ≤ (‖(1 : ℂ)‖ + ‖q ^ k‖) + ‖q ^ (2 * k)‖ := by linarith [norm_add_le (1 : ℂ) (q ^ k)]
        _ = 1 + r ^ k + r ^ (2 * k) := by simp [r]
    have h2 : ‖Polynomial.aeval q ((qFC j).comp (Polynomial.X ^ 3))‖ ≤
        Polynomial.aeval (r ^ 3) (qFC j) := by
      have := norm_qFC_comp_le_of_le_20 hj20 q
      simpa [Polynomial.aeval_comp, r] using this
    have h3 : ‖Polynomial.aeval q (cycloQ j)‖ ≤ (1 - r ^ (6 * j + 1)) / (1 - r) :=
      norm_cycloQ_le j q hr1
    have h4 : ∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), ‖1 - q ^ (3 * k)‖ ≤
        ∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k)) := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro k _; calc ‖1 - q ^ (3 * k)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (3 * k)‖ := norm_sub_le _ _
        _ = 1 + r ^ (3 * k) := by simp [r]
    have hnn1 : 0 ≤ ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k)) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have hnn2 : 0 ≤ Polynomial.aeval (r ^ 3) (qFC j) := le_trans (norm_nonneg _) h2
    have hnn3 : 0 ≤ (1 - r ^ (6 * j + 1)) / (1 - r) := le_trans (norm_nonneg _) h3
    exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 (pow_nonneg hr0 _)) h2
        (norm_nonneg _) (mul_nonneg (pow_nonneg hr0 _) hnn1)) h3
        (norm_nonneg _) (mul_nonneg (mul_nonneg (pow_nonneg hr0 _) hnn1) hnn2)) h4
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hr0 _) hnn1) hnn2) hnn3)
  · set M := (n - 1) / 3
    simp only [map_mul, map_pow, map_prod, map_sub, map_one, Polynomial.aeval_X,
      norm_mul, norm_pow, norm_prod]
    have h1 : ‖Polynomial.aeval q ((qBinom (M + j + 1) (2 * j + 1)).comp (Polynomial.X ^ 3))‖ ≤
        Polynomial.aeval (r ^ 3) (qBinom (M + j + 1) (2 * j + 1)) := by
      rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X, ← norm_pow]
      exact norm_aeval_poly_le_of_nonneg _ (qBinom_coeff_nonneg (M + j + 1) (2 * j + 1)) (q ^ 3)
    have h1q : ‖1 - q‖ ≤ 1 + r := by
      calc ‖1 - q‖ ≤ ‖(1 : ℂ)‖ + ‖q‖ := norm_sub_le _ _
        _ = 1 + r := by simp [r]
    have h2 : ∏ k ∈ Finset.Icc (M + j + 2) (n - j - 1), ‖1 - q ^ (3 * k)‖ ≤
        ∏ k ∈ Finset.Icc (M + j + 2) (n - j - 1), (1 + r ^ (3 * k)) := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro k _; calc ‖1 - q ^ (3 * k)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (3 * k)‖ := norm_sub_le _ _
        _ = 1 + r ^ (3 * k) := by simp [r]
    have h3 : ∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j)).filter (fun k => ¬3 ∣ k), ‖1 - q ^ k‖ ≤
        ∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j)).filter (fun k => ¬3 ∣ k), (1 + r ^ k) := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro k _; calc ‖1 - q ^ k‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ k‖ := norm_sub_le _ _
        _ = 1 + r ^ k := by simp [r]
    have hnn1 : 0 ≤ Polynomial.aeval (r ^ 3) (qBinom (M + j + 1) (2 * j + 1)) :=
      le_trans (norm_nonneg _) h1
    have hnn2 : 0 ≤ ∏ k ∈ Finset.Icc (M + j + 2) (n - j - 1), (1 + r ^ (3 * k)) :=
      Finset.prod_nonneg fun _ _ => by positivity
    exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 (pow_nonneg hr0 _)) h1q
        (norm_nonneg _) (mul_nonneg (pow_nonneg hr0 _) hnn1)) h2
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        (mul_nonneg (mul_nonneg (pow_nonneg hr0 _) hnn1) (by positivity))) h3
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hr0 _) hnn1) (by positivity)) hnn2)
  · simp

private lemma norm_polyE_j_le_general (n j : ℕ) (q : ℂ) (hr0 : 0 < ‖q‖) (hr1 : ‖q‖ < 1) :
    ‖Polynomial.aeval q (polyE_j n j)‖ ≤ ((6 * j + 1 : ℕ) : ℝ) * tildeE n j ‖q‖ := by
  by_cases hc : j ≤ 20 ∨ ¬(6 * j + 2 ≤ n)
  · have h := norm_polyE_j_le_of_le_20 n j hc q hr1
    have hge : (1 : ℝ) ≤ ((6 * j + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 6 * j + 1 by omega)
    have hnn : 0 ≤ tildeE n j ‖q‖ := le_trans (norm_nonneg _) h
    nlinarith
  · push Not at hc
    set r := ‖q‖
    have hlt : 3 * j + 1 < n := by omega
    have hne : 3 * j + 1 ≠ n := by omega
    unfold polyE_j tildeE
    rw [if_neg hne, if_pos hlt, if_pos hc.2, if_neg hne, if_pos hlt, if_pos hc.2]
    simp only [map_mul, map_pow, map_prod, map_add, map_sub, map_one, Polynomial.aeval_X,
      norm_mul, norm_pow, norm_prod]
    have h1 : ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), ‖1 + q ^ k + q ^ (2 * k)‖ ≤
        ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k)) := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro k _
      calc ‖1 + q ^ k + q ^ (2 * k)‖ ≤ ‖1 + q ^ k‖ + ‖q ^ (2 * k)‖ := norm_add_le _ _
        _ ≤ (‖(1 : ℂ)‖ + ‖q ^ k‖) + ‖q ^ (2 * k)‖ := by linarith [norm_add_le (1 : ℂ) (q ^ k)]
        _ = 1 + r ^ k + r ^ (2 * k) := by simp [r]
    have h2 : ‖Polynomial.aeval q ((qFC j).comp (Polynomial.X ^ 3))‖ ≤
        ((6 * j + 1 : ℕ) : ℝ) * Polynomial.aeval (r ^ 3) (qFC j) := by
      have := norm_qFC_comp_le_general j q hr0 hr1
      simpa [Polynomial.aeval_comp, r] using this
    have h3 : ‖Polynomial.aeval q (cycloQ j)‖ ≤ (1 - r ^ (6 * j + 1)) / (1 - r) :=
      norm_cycloQ_le j q hr1
    have h4 : ∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), ‖1 - q ^ (3 * k)‖ ≤
        ∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k)) := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro k _; calc ‖1 - q ^ (3 * k)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (3 * k)‖ := norm_sub_le _ _
        _ = 1 + r ^ (3 * k) := by simp [r]
    have hnn1 : 0 ≤ ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k)) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have hnn2 : 0 ≤ ((6 * j + 1 : ℕ) : ℝ) * Polynomial.aeval (r ^ 3) (qFC j) :=
      le_trans (norm_nonneg _) h2
    have hnn3 : 0 ≤ (1 - r ^ (6 * j + 1)) / (1 - r) := le_trans (norm_nonneg _) h3
    have hmul := mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 (pow_nonneg hr0.le (3 * j ^ 2 + 3 * j))) h2
        (norm_nonneg _) (mul_nonneg (pow_nonneg hr0.le (3 * j ^ 2 + 3 * j)) hnn1)) h3
        (norm_nonneg _) (mul_nonneg (mul_nonneg (pow_nonneg hr0.le (3 * j ^ 2 + 3 * j)) hnn1) hnn2)) h4
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hr0.le (3 * j ^ 2 + 3 * j)) hnn1) hnn2) hnn3)
    linarith

private lemma norm_polyF_j_le_of_le_20 (n j : ℕ) (hj : j ≤ 20 ∨ ¬(6 * j + 2 ≤ n)) (q : ℂ) (hr1 : ‖q‖ < 1) :
    ‖Polynomial.aeval q (polyF_j n j)‖ ≤ tildeF n j ‖q‖ := by
  set r := ‖q‖
  have hr0 : 0 ≤ r := norm_nonneg q
  unfold polyF_j tildeF
  split_ifs with heq hlt
  · simp only [borweinPoly, map_mul, map_pow, map_prod, map_sub, map_one, Polynomial.aeval_X,
      norm_mul, norm_pow, norm_prod]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr0 _)
    apply Finset.prod_le_prod (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    intro i _
    exact mul_le_mul
      (by calc ‖1 - q ^ (3 * i + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (3 * i + 1)‖ := norm_sub_le _ _
            _ = 1 + r ^ (3 * i + 1) := by simp [r])
      (by calc ‖1 - q ^ (3 * i + 2)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (3 * i + 2)‖ := norm_sub_le _ _
            _ = 1 + r ^ (3 * i + 2) := by simp [r])
      (norm_nonneg _) (by positivity)
  · simp only [map_mul, map_pow, Polynomial.aeval_X, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (norm_polyE_j_le_of_le_20 n j hj q hr1) (pow_nonneg hr0 _)
  · simp

private lemma norm_polyF_j_le_general (n j : ℕ) (q : ℂ) (hr0 : 0 < ‖q‖) (hr1 : ‖q‖ < 1) :
    ‖Polynomial.aeval q (polyF_j n j)‖ ≤ ((6 * j + 1 : ℕ) : ℝ) * tildeF n j ‖q‖ := by
  by_cases heq : 3 * j + 1 = n
  · have h := norm_polyF_j_le_of_le_20 n j (Or.inr (by omega)) q hr1
    have hge : (1 : ℝ) ≤ ((6 * j + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 6 * j + 1 by omega)
    have hnn : 0 ≤ tildeF n j ‖q‖ := le_trans (norm_nonneg _) h
    nlinarith
  · unfold polyF_j tildeF
    split_ifs with hlt
    · simp only [map_mul, map_pow, Polynomial.aeval_X, norm_mul, norm_pow]
      have h := norm_polyE_j_le_general n j q hr0 hr1
      have := mul_le_mul_of_nonneg_left h (pow_nonneg hr0.le (3 * j))
      linarith
    · simp

/-- Direct 5-line AM-GM bound on the borderline term `3j + 1 = n` (`j ≥ 1`). -/
private lemma tildeF_borderline_le {n j : ℕ} (heq : 3 * j + 1 = n) (hj : 1 ≤ j)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    tildeF n j r ≤ 2 * (2 / 9 : ℝ) ^ (j - 1) * Polynomial.aeval r (polyP0 n) := by
  unfold tildeF polyP0
  rw [if_pos heq]
  simp only [map_prod, map_add, map_one, map_pow, Polynomial.aeval_X]
  rw [show n - 1 = 3 * j by omega]
  have hP0_pos : 0 < ∏ k ∈ Finset.Icc 2 (3 * j), (1 + r ^ k + r ^ (2 * k)) :=
    Finset.prod_pos fun k _ => by positivity
  rw [← div_le_iff₀ hP0_pos]
  -- Split `Icc 2 (3*j)` into `{3*i+2 | i < j}`, `{3*i+1 | 1 ≤ i < j}`, `{3*i | 1 ≤ i ≤ j}`
  have hP0_split : ∀ m : ℕ, 1 ≤ m →
      ∏ k ∈ Finset.Icc 2 (3 * m), (1 + r ^ k + r ^ (2 * k)) =
        (∏ i ∈ Finset.range m, (1 + r ^ (3 * i + 2) + r ^ (2 * (3 * i + 2)))) *
        (∏ i ∈ Finset.Ico 1 m, (1 + r ^ (3 * i + 1) + r ^ (2 * (3 * i + 1)))) *
        (∏ i ∈ Finset.Ico 1 m, (1 + r ^ (3 * i) + r ^ (2 * (3 * i)))) *
        (1 + r ^ (3 * m) + r ^ (2 * (3 * m))) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        have hI : Finset.Icc 2 3 = {2, 3} := by decide
        have hE : Finset.Ico 1 1 = ∅ := by ext x; simp
        rw [hI, hE]
        simp [Finset.prod_pair (by omega : (2 : ℕ) ≠ 3)]
      | succ m' =>
        set k0 := m' + 1
        have hI : Finset.Icc 2 (3 * (k0 + 1)) =
            insert (3 * k0 + 3) (insert (3 * k0 + 2) (insert (3 * k0 + 1) (Finset.Icc 2 (3 * k0)))) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.prod_insert (by simp), Finset.prod_insert (by simp),
            Finset.prod_insert (by simp), ih (by omega)]
        rw [Finset.prod_range_succ _ k0,
            show Finset.Ico 1 (k0 + 1) = insert k0 (Finset.Ico 1 k0) by
              ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
            Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
        rw [show 3 * (k0 + 1) = 3 * k0 + 3 by ring]
        ring
  have hnum_split : ∏ i ∈ Finset.range j, (1 + r ^ (3 * i + 1)) * (1 + r ^ (3 * i + 2)) =
      (1 + r) * (∏ i ∈ Finset.range j, (1 + r ^ (3 * i + 2))) *
      (∏ i ∈ Finset.Ico 1 j, (1 + r ^ (3 * i + 1))) := by
    rw [Finset.prod_mul_distrib]
    have h1 : ∏ i ∈ Finset.range j, (1 + r ^ (3 * i + 1)) =
        (1 + r) * ∏ i ∈ Finset.Ico 1 j, (1 + r ^ (3 * i + 1)) := by
      have hI : Finset.range j = insert 0 (Finset.Ico 1 j) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hI, Finset.prod_insert (by simp)]
      simp
    rw [h1]; ring
  have hexp_sum : ∀ m : ℕ, 1 ≤ m → ∑ i ∈ Finset.Ico 1 m, ((3 * i + 1) + 3 * i) = 3 * m ^ 2 - 2 * m - 1 := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp
      | succ m' =>
        set k0 := m' + 1
        have hk0 : 1 ≤ k0 := by omega
        rw [show Finset.Ico 1 (k0 + 1) = insert k0 (Finset.Ico 1 k0) by
              ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp), ih (by omega)]
        have h1 : 2 * k0 ≤ 3 * k0 ^ 2 := by nlinarith
        have h2 : 1 ≤ 3 * k0 ^ 2 - 2 * k0 := by
          have : 2 * k0 + 1 ≤ 3 * k0 ^ 2 := by nlinarith
          omega
        have h3 : 2 * (k0 + 1) ≤ 3 * (k0 + 1) ^ 2 := by nlinarith
        have h4 : 1 ≤ 3 * (k0 + 1) ^ 2 - 2 * (k0 + 1) := by
          have : 2 * (k0 + 1) + 1 ≤ 3 * (k0 + 1) ^ 2 := by nlinarith
          omega
        zify [h1, h2, h3, h4]
        ring
  have hr_exp : r ^ (3 * j ^ 2 - 2) ≤ ∏ i ∈ Finset.Ico 1 j, (r ^ (3 * i + 1) * r ^ (3 * i)) := by
    have hpe : ∏ i ∈ Finset.Ico 1 j, (r ^ (3 * i + 1) * r ^ (3 * i)) =
        r ^ (∑ i ∈ Finset.Ico 1 j, ((3 * i + 1) + 3 * i)) := by
      simp only [← pow_add, Finset.prod_pow_eq_pow_sum]
    rw [hpe, hexp_sum j hj]
    exact pow_le_pow_of_le_one hr0.le hr1 (by omega)
  have hfac1 : (∏ i ∈ Finset.range j, (1 + r ^ (3 * i + 2))) /
      (∏ i ∈ Finset.range j, (1 + r ^ (3 * i + 2) + r ^ (2 * (3 * i + 2)))) ≤ 1 := by
    rw [div_le_one (Finset.prod_pos fun _ _ => by positivity)]
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro i _; linarith [pow_nonneg hr0.le (2 * (3 * i + 2))]
  have hfac2 : (∏ i ∈ Finset.Ico 1 j, (r ^ (3 * i + 1) * (1 + r ^ (3 * i + 1)))) /
      (∏ i ∈ Finset.Ico 1 j, (1 + r ^ (3 * i + 1) + r ^ (2 * (3 * i + 1)))) ≤ (2 / 3 : ℝ) ^ (j - 1) := by
    rw [← Finset.prod_div_distrib]
    calc _ ≤ ∏ _i ∈ Finset.Ico 1 j, (2 / 3 : ℝ) := by
          apply Finset.prod_le_prod (fun _ _ => by positivity)
          intro i _
          set x := r ^ (3 * i + 1)
          have hx0 : 0 ≤ x := pow_nonneg hr0.le _
          have hx1 : x ≤ 1 := pow_le_one₀ hr0.le hr1
          have hx2 : r ^ (2 * (3 * i + 1)) = x ^ 2 := by rw [mul_comm, pow_mul]
          rw [hx2, div_le_iff₀ (by positivity)]
          nlinarith
      _ = (2 / 3 : ℝ) ^ (j - 1) := by rw [Finset.prod_const, Nat.card_Ico]
  have hfac3 : (∏ i ∈ Finset.Ico 1 j, r ^ (3 * i)) /
      (∏ i ∈ Finset.Ico 1 j, (1 + r ^ (3 * i) + r ^ (2 * (3 * i)))) ≤ (1 / 3 : ℝ) ^ (j - 1) := by
    rw [← Finset.prod_div_distrib]
    calc _ ≤ ∏ _i ∈ Finset.Ico 1 j, (1 / 3 : ℝ) := by
          apply Finset.prod_le_prod (fun _ _ => by positivity)
          intro i _
          set x := r ^ (3 * i)
          have hx0 : 0 ≤ x := pow_nonneg hr0.le _
          have hx2 : r ^ (2 * (3 * i)) = x ^ 2 := by rw [mul_comm, pow_mul]
          rw [hx2, div_le_iff₀ (by positivity)]
          nlinarith [sq_nonneg (1 - x)]
      _ = (1 / 3 : ℝ) ^ (j - 1) := by rw [Finset.prod_const, Nat.card_Ico]
  have hfac4 : (1 + r) / (1 + r ^ (3 * j) + r ^ (2 * (3 * j))) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 0 ≤ r ^ (3 * j) := pow_nonneg hr0.le _
    have h2 : 0 ≤ r ^ (2 * (3 * j)) := pow_nonneg hr0.le _
    linarith
  rw [hnum_split, hP0_split j hj]
  calc r ^ (3 * j ^ 2 - 2) *
          ((1 + r) * (∏ i ∈ Finset.range j, (1 + r ^ (3 * i + 2))) *
            (∏ i ∈ Finset.Ico 1 j, (1 + r ^ (3 * i + 1)))) /
        ((∏ i ∈ Finset.range j, (1 + r ^ (3 * i + 2) + r ^ (2 * (3 * i + 2)))) *
          (∏ i ∈ Finset.Ico 1 j, (1 + r ^ (3 * i + 1) + r ^ (2 * (3 * i + 1)))) *
          (∏ i ∈ Finset.Ico 1 j, (1 + r ^ (3 * i) + r ^ (2 * (3 * i)))) *
          (1 + r ^ (3 * j) + r ^ (2 * (3 * j))))
      ≤ (∏ i ∈ Finset.Ico 1 j, (r ^ (3 * i + 1) * r ^ (3 * i))) *
          ((1 + r) * (∏ i ∈ Finset.range j, (1 + r ^ (3 * i + 2))) *
            (∏ i ∈ Finset.Ico 1 j, (1 + r ^ (3 * i + 1)))) /
        ((∏ i ∈ Finset.range j, (1 + r ^ (3 * i + 2) + r ^ (2 * (3 * i + 2)))) *
          (∏ i ∈ Finset.Ico 1 j, (1 + r ^ (3 * i + 1) + r ^ (2 * (3 * i + 1)))) *
          (∏ i ∈ Finset.Ico 1 j, (1 + r ^ (3 * i) + r ^ (2 * (3 * i)))) *
          (1 + r ^ (3 * j) + r ^ (2 * (3 * j)))) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right hr_exp (by positivity)
    _ = ((1 + r) / (1 + r ^ (3 * j) + r ^ (2 * (3 * j)))) *
        ((∏ i ∈ Finset.range j, (1 + r ^ (3 * i + 2))) /
          (∏ i ∈ Finset.range j, (1 + r ^ (3 * i + 2) + r ^ (2 * (3 * i + 2))))) *
        ((∏ i ∈ Finset.Ico 1 j, (r ^ (3 * i + 1) * (1 + r ^ (3 * i + 1)))) /
          (∏ i ∈ Finset.Ico 1 j, (1 + r ^ (3 * i + 1) + r ^ (2 * (3 * i + 1))))) *
        ((∏ i ∈ Finset.Ico 1 j, r ^ (3 * i)) /
          (∏ i ∈ Finset.Ico 1 j, (1 + r ^ (3 * i) + r ^ (2 * (3 * i))))) := by
        simp only [Finset.prod_mul_distrib, mul_div_mul_comm]; ring
    _ ≤ 2 * 1 * (2 / 3 : ℝ) ^ (j - 1) * (1 / 3 : ℝ) ^ (j - 1) := by
        exact mul_le_mul (mul_le_mul (mul_le_mul hfac4 hfac1 (by positivity) (by positivity))
          hfac2 (by positivity) (by positivity)) hfac3 (by positivity) (by positivity)
    _ = 2 * (2 / 9 : ℝ) ^ (j - 1) := by
        rw [mul_one, mul_assoc, ← mul_pow]; norm_num

private lemma tildeE_borderline_le {n j : ℕ} (heq : 3 * j + 1 = n) (hj : 1 ≤ j)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    tildeE n j r ≤ 2 * (2 / 9 : ℝ) ^ (j - 1) * Polynomial.aeval r (polyP0 n) := by
  have hle : tildeE n j r ≤ tildeF n j r := by
    unfold tildeE tildeF
    rw [if_pos heq, if_pos heq]
    apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => by positivity)
    exact pow_le_pow_of_le_one hr0.le hr1 (by omega)
  exact le_trans hle (tildeF_borderline_le heq hj hr0 hr1)

private lemma tildeE_case2_le_two_tildeD {n j : ℕ} (hlt : 3 * j + 1 < n) (hgt : ¬(6 * j + 2 ≤ n))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    tildeE n j r ≤ 2 * tildeD n j r := by
  unfold tildeE tildeD
  have hne : 3 * j + 1 ≠ n := by omega
  rw [if_neg hne, if_pos hlt, if_neg hgt, if_pos hlt, if_neg hgt]
  set M := (n - 1) / 3
  have hsplit : (Finset.Icc (n - 3 * j) (3 * j + 1)).filter (fun k => ¬3 ∣ k) =
      insert (3 * j + 1) ((Finset.Icc (n - 3 * j) (3 * j)).filter (fun k => ¬3 ∣ k)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · intro ⟨⟨h1, h2⟩, h3⟩
      by_cases hk : k = 3 * j + 1
      · exact Or.inl hk
      · exact Or.inr ⟨⟨h1, by omega⟩, h3⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨⟨by omega, le_refl _⟩, by omega⟩
      · exact ⟨⟨h1, by omega⟩, h3⟩
  rw [hsplit, Finset.prod_insert (by simp)]
  have hnn : 0 ≤ r ^ (3 * j ^ 2 + 3 * j) *
      Polynomial.aeval (r ^ 3) (qBinom (M + j + 1) (2 * j + 1)) *
      (∏ k ∈ Finset.Icc (M + j + 2) (n - j - 1), (1 + r ^ (3 * k))) *
      (∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j)).filter (fun k => ¬3 ∣ k), (1 + r ^ k)) := by
    have hqnn : 0 ≤ Polynomial.aeval (r ^ 3) (qBinom (M + j + 1) (2 * j + 1)) := by
      rw [Polynomial.aeval_eq_sum_range]
      simp only [zsmul_eq_mul]
      exact Finset.sum_nonneg fun i _ =>
        mul_nonneg (by exact_mod_cast qBinom_coeff_nonneg _ _ i) (pow_nonneg (pow_nonneg hr0 3) i)
    exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hr0 _) hqnn)
      (Finset.prod_nonneg fun _ _ => by positivity))
      (Finset.prod_nonneg fun _ _ => by positivity)
  have hfac : 1 + r ≤ 2 * (1 + r ^ (3 * j + 1)) := by
    have : 0 ≤ r ^ (3 * j + 1) := pow_nonneg hr0 _
    linarith
  nlinarith


/-- Agreement of polynomials in `ℤ[X]` on all coefficients `m < n` (i.e. modulo `X^n`). -/
private def PolyModEq (n : ℕ) (P Q : Polynomial ℤ) : Prop :=
  ∀ m < n, P.coeff m = Q.coeff m

private lemma PolyModEq.refl (n : ℕ) (P : Polynomial ℤ) : PolyModEq n P P := fun _ _ => rfl

private lemma PolyModEq.symm {n : ℕ} {P Q : Polynomial ℤ} (h : PolyModEq n P Q) : PolyModEq n Q P :=
  fun m hm => (h m hm).symm

private lemma PolyModEq.trans {n : ℕ} {P Q R : Polynomial ℤ}
    (h1 : PolyModEq n P Q) (h2 : PolyModEq n Q R) : PolyModEq n P R :=
  fun m hm => (h1 m hm).trans (h2 m hm)

private lemma PolyModEq.mono {n m : ℕ} (hnm : n ≤ m) {P Q : Polynomial ℤ}
    (h : PolyModEq m P Q) : PolyModEq n P Q :=
  fun k hk => h k (by omega)

private lemma PolyModEq.add {n : ℕ} {P1 P2 Q1 Q2 : Polynomial ℤ}
    (h1 : PolyModEq n P1 Q1) (h2 : PolyModEq n P2 Q2) : PolyModEq n (P1 + P2) (Q1 + Q2) := by
  intro m hm; simp only [Polynomial.coeff_add, h1 m hm, h2 m hm]

private lemma PolyModEq.sub {n : ℕ} {P1 P2 Q1 Q2 : Polynomial ℤ}
    (h1 : PolyModEq n P1 Q1) (h2 : PolyModEq n P2 Q2) : PolyModEq n (P1 - P2) (Q1 - Q2) := by
  intro m hm; simp only [Polynomial.coeff_sub, h1 m hm, h2 m hm]

private lemma PolyModEq.mul {n : ℕ} {P1 P2 Q1 Q2 : Polynomial ℤ}
    (h1 : PolyModEq n P1 Q1) (h2 : PolyModEq n P2 Q2) : PolyModEq n (P1 * P2) (Q1 * Q2) := by
  intro m hm
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have hx' : x.1 + x.2 = m := by simpa using hx
  rw [h1 x.1 (by omega), h2 x.2 (by omega)]

private lemma PolyModEq.sum {ι : Type*} {n : ℕ} (s : Finset ι) (f g : ι → Polynomial ℤ)
    (h : ∀ i ∈ s, PolyModEq n (f i) (g i)) : PolyModEq n (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro m hm
  simp only [Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun i hi => h i hi m hm

private lemma PolyModEq.prod {ι : Type*} {n : ℕ} (s : Finset ι) (f g : ι → Polynomial ℤ)
    (h : ∀ i ∈ s, PolyModEq n (f i) (g i)) : PolyModEq n (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [PolyModEq.refl]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma polyModEq_X_pow_mul_zero {n d : ℕ} (hd : n ≤ d) (P : Polynomial ℤ) :
    PolyModEq n (Polynomial.X ^ d * P) 0 := by
  intro m hm
  simp [Polynomial.coeff_X_pow_mul', show ¬(d ≤ m) by omega]

private lemma polyModEq_one_sub_X_pow {n d : ℕ} (hd : n ≤ d) :
    PolyModEq n (1 - Polynomial.X ^ d) 1 := by
  intro m hm
  simp [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow, show m ≠ d by omega]


private lemma integral_cos_int_mul (d : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Real.cos ((d : ℝ) * θ) =
      if d = 0 then 2 * Real.pi else 0 := by
  by_cases hd : d = 0
  · subst hd
    simp only [Int.cast_zero, zero_mul, Real.cos_zero, ↓reduceIte,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  · rw [if_neg hd]
    have hdR : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
    have hderiv : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun θ => Real.sin ((d : ℝ) * θ) / (d : ℝ)) (Real.cos ((d : ℝ) * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun θ => (d : ℝ) * θ) (d : ℝ) x := by
        simpa using (hasDerivAt_id x).const_mul (d : ℝ)
      have h2 := (Real.hasDerivAt_sin ((d : ℝ) * x)).comp x h1
      have h3 := h2.div_const (d : ℝ)
      have h4 : Real.cos ((d : ℝ) * x) * (d : ℝ) / (d : ℝ) = Real.cos ((d : ℝ) * x) :=
        mul_div_cancel_right₀ _ hdR
      rwa [h4] at h3
    have hint : IntervalIntegrable (fun θ => Real.cos ((d : ℝ) * θ)) MeasureTheory.volume
        (-Real.pi) Real.pi :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h1 : Real.sin ((d : ℝ) * Real.pi) = 0 := Real.sin_int_mul_pi d
    have h2 : Real.sin ((d : ℝ) * (-Real.pi)) = 0 := by
      rw [mul_neg, Real.sin_neg, h1, neg_zero]
    rw [h1, h2]; ring

/-- Fourier orthogonality for any `P : Polynomial ℤ`, `r > 0`, `m : ℕ`. -/
private lemma poly_coeff_eq_fourier (P : Polynomial ℤ) {r : ℝ} (hr : 0 < r) (m : ℕ) :
    (P.coeff m : ℝ) = (r ^ m)⁻¹ / (2 * Real.pi) *
      ∫ θ in (-Real.pi)..Real.pi,
        (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P *
          Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I))).re := by
  set N := max (P.natDegree + 1) (m + 1)
  have hpoint : ∀ θ : ℝ,
      (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P *
        Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I))).re =
      ∑ k ∈ Finset.range N, (P.coeff k : ℝ) * r ^ k *
        Real.cos ((((k : ℤ) - (m : ℤ) : ℤ) : ℝ) * θ) := by
    intro θ
    have haev : Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P =
        ∑ k ∈ Finset.range N, (P.coeff k : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k := by
      rw [Polynomial.aeval_eq_sum_range' (show P.natDegree < N by omega)]
      apply Finset.sum_congr rfl; intro k _
      simp [Algebra.smul_def]
    rw [haev, Finset.sum_mul, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_pow, ← Complex.exp_nat_mul]
    have hmul : (P.coeff k : ℂ) * ((r : ℂ) ^ k * Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I))) *
          Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I)) =
        (((P.coeff k : ℝ) * r ^ k : ℝ) : ℂ) *
          Complex.exp ((((((k : ℤ) - (m : ℤ) : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      rw [mul_assoc, mul_assoc, ← Complex.exp_add, ← mul_assoc]
      push_cast
      congr 1; congr 1
      ring
    rw [hmul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum]
  · have hterm : ∀ k ∈ Finset.range N,
        (∫ θ in (-Real.pi)..Real.pi, (P.coeff k : ℝ) * r ^ k *
          Real.cos ((((k : ℤ) - (m : ℤ) : ℤ) : ℝ) * θ)) =
        if k = m then (P.coeff m : ℝ) * r ^ m * (2 * Real.pi) else 0 := by
      intro k _
      rw [intervalIntegral.integral_const_mul, integral_cos_int_mul]
      by_cases hkm : k = m
      · subst hkm; simp
      · have hne : (k : ℤ) - (m : ℤ) ≠ 0 := by omega
        rw [if_neg hne, if_neg hkm, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range N) m,
        if_pos (Finset.mem_range.mpr (by omega))]
    have hrm : r ^ m ≠ 0 := pow_ne_zero m hr.ne'
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    field_simp [hrm, hpi]
  · intro k _
    exact (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _

/-- Saddle-point helper functions `hFn`, `wFn`, `fSaddle`, `gSaddle`, `LSaddle`, `Xp`. -/
private noncomputable def hFn (x : ℝ) : ℝ := (x + 2 * x ^ 2) / (1 + x + x ^ 2)

private noncomputable def wFn (x : ℝ) : ℝ := (1 + 4 * x + x ^ 2) / (1 + x + x ^ 2) ^ 2

private noncomputable def fSaddle (n : ℕ) (r : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * hFn (r ^ k)

private noncomputable def gSaddle (n : ℕ) (r : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k * wFn (r ^ k)

private noncomputable def LSaddle (n : ℕ) (r : ℝ) : ℝ := (1 - r ^ n) / (1 - r)

private noncomputable def Xp (n p : ℕ) (r : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ p * r ^ k

private lemma one_add_x_add_sq_pos {x : ℝ} (hx : 0 ≤ x) : 0 < 1 + x + x ^ 2 := by nlinarith

private lemma hFn_le {x : ℝ} (hx : 0 ≤ x) : hFn x ≤ (29 / 25 : ℝ) * x := by
  unfold hFn
  rw [div_le_iff₀ (one_add_x_add_sq_pos hx)]
  have hsq : 0 ≤ (29 * x - 21 / 2) ^ 2 + 23 / 4 := by positivity
  nlinarith

private lemma wFn_ge {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 3 ≤ wFn x := by
  unfold wFn
  rw [le_div_iff₀ (pow_pos (one_add_x_add_sq_pos hx) 2)]
  have h1 : 0 ≤ x * (1 - x) ^ 2 * (6 + 7 * x + 4 * x ^ 2 + x ^ 3) := by positivity
  nlinarith

private lemma wFn_ge_two_thirds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : (2 / 3 : ℝ) ≤ wFn x := by
  have h1 := wFn_ge hx0
  have h2 : x ^ 2 ≤ 1 := by nlinarith
  linarith

private lemma wFn_le (x : ℝ) : wFn x ≤ 6 / 5 := by
  unfold wFn
  have hden : 0 < (1 + x + x ^ 2) ^ 2 := by
    have : 0 < 1 + x + x ^ 2 := by nlinarith [sq_nonneg (x + 1 / 2)]
    positivity
  rw [div_le_iff₀ hden]
  have hsos : 6 * (1 + x + x ^ 2) ^ 2 - 5 * (1 + 4 * x + x ^ 2) =
      (1 - 4 * x - (3 / 2 : ℝ) * x ^ 2) ^ 2 + (15 / 4 : ℝ) * x ^ 4 := by ring
  have hnn : 0 ≤ (1 - 4 * x - (3 / 2 : ℝ) * x ^ 2) ^ 2 + (15 / 4 : ℝ) * x ^ 4 := by positivity
  linarith

private lemma mul_wFn_le {x : ℝ} (hx : 0 ≤ x) : x * wFn x ≤ 2 / 3 := by
  unfold wFn
  have hden : 0 < (1 + x + x ^ 2) ^ 2 := pow_pos (one_add_x_add_sq_pos hx) 2
  rw [mul_div_assoc', div_le_iff₀ hden]
  have hid : 2 * (1 + x + x ^ 2) ^ 2 - 3 * (x * (1 + 4 * x + x ^ 2)) =
      (1 - x) ^ 2 * (2 * x ^ 2 + 5 * x + 2) := by ring
  have hnn : 0 ≤ (1 - x) ^ 2 * (2 * x ^ 2 + 5 * x + 2) := by positivity
  linarith

private lemma sum_k_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, (k : ℝ) * r ^ k ≤ r / (1 - r) ^ 2 := by
  have h1r : 0 < 1 - r := by linarith
  rw [le_div_iff₀ (pow_pos h1r 2)]
  have hid : ∀ M : ℕ, (∑ k ∈ Finset.range M, (k : ℝ) * r ^ k) * (1 - r) ^ 2 =
      r * (1 - r ^ M) - (M : ℝ) * r ^ M * (1 - r) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      push_cast
      rw [pow_succ]
      ring
  rw [hid N]
  have h1 : 0 ≤ r ^ (N + 1) := pow_nonneg hr0 (N + 1)
  have h2 : 0 ≤ (N : ℝ) * r ^ N * (1 - r) := by positivity
  have h3 : r * (1 - r ^ N) = r - r ^ (N + 1) := by rw [pow_succ]; ring
  linarith

private lemma fSaddle_le {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    fSaddle n r ≤ (29 / 25 : ℝ) * r / (1 - r) ^ 2 := by
  unfold fSaddle
  calc ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * hFn (r ^ k)
      ≤ ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * ((29 / 25 : ℝ) * r ^ k) := by
        apply Finset.sum_le_sum; intro k _
        exact mul_le_mul_of_nonneg_left (hFn_le (pow_nonneg hr0 k)) (Nat.cast_nonneg k)
    _ = (29 / 25 : ℝ) * ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * r ^ k := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
    _ ≤ (29 / 25 : ℝ) * ∑ k ∈ Finset.range n, (k : ℝ) * r ^ k := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
        · intro k _ _; positivity
    _ ≤ (29 / 25 : ℝ) * (r / (1 - r) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_k_mul_pow_le hr0 hr1 n) (by norm_num)
    _ = (29 / 25 : ℝ) * r / (1 - r) ^ 2 := by ring

private lemma radius_lower_bound {n m : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hm : 0 < m)
    (hf : (m : ℝ) ≤ fSaddle n r) :
    1 - r < Real.sqrt ((29 / 25 : ℝ) / m) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1r : 0 < 1 - r := by linarith
  have hle := le_trans hf (fSaddle_le hr0 hr1)
  have hlt : (m : ℝ) < (29 / 25 : ℝ) / (1 - r) ^ 2 := by
    have : (29 / 25 : ℝ) * r / (1 - r) ^ 2 < (29 / 25 : ℝ) / (1 - r) ^ 2 := by
      apply div_lt_div_of_pos_right _ (pow_pos h1r 2)
      linarith
    linarith
  have hsq : (1 - r) ^ 2 < (29 / 25 : ℝ) / m := by
    rw [lt_div_iff₀ (pow_pos h1r 2)] at hlt
    rw [lt_div_iff₀ hmR]
    linarith
  calc 1 - r = Real.sqrt ((1 - r) ^ 2) := (Real.sqrt_sq h1r.le).symm
    _ < Real.sqrt ((29 / 25 : ℝ) / m) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq

private lemma fSaddle_zero (n : ℕ) : fSaddle n 0 = 0 := by
  unfold fSaddle hFn
  apply Finset.sum_eq_zero; intro k hk
  simp only [Finset.mem_Icc] at hk
  rw [zero_pow (by omega : k ≠ 0)]; simp

private lemma fSaddle_one {n : ℕ} (hn : 2 ≤ n) :
    fSaddle n 1 = (((n ^ 2 - n - 2) / 2 : ℕ) : ℝ) := by
  unfold fSaddle hFn
  have hsum : ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * ((1 ^ k + 2 * (1 ^ k) ^ 2) / (1 + 1 ^ k + (1 ^ k) ^ 2)) =
      ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) := by
    apply Finset.sum_congr rfl; intro k _; norm_num
  rw [hsum]
  have hnat : ∑ k ∈ Finset.Icc 2 (n - 1), k = (n ^ 2 - n - 2) / 2 := by
    have hsplit : Finset.range n = insert 0 (insert 1 (Finset.Icc 2 (n - 1))) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hsum_range := Finset.sum_range_id n
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hsum_range
    have hmul : n * (n - 1) = n ^ 2 - n := by
      zify [show 1 ≤ n by omega, show n ≤ n ^ 2 by nlinarith]; ring
    rw [hmul] at hsum_range
    have hge : 2 ≤ n ^ 2 - n := by
      have : n + 2 ≤ n ^ 2 := by nlinarith
      omega
    omega
  rw [← hnat, Nat.cast_sum]

private lemma fSaddle_continuousOn (n : ℕ) : ContinuousOn (fSaddle n) (Set.Icc 0 1) := by
  unfold fSaddle hFn
  apply continuousOn_finsetSum; intro k _
  apply ContinuousOn.mul continuousOn_const
  apply ContinuousOn.div
  · exact ((continuous_pow k).add (continuous_const.mul ((continuous_pow k).pow 2))).continuousOn
  · exact ((continuous_const.add (continuous_pow k)).add ((continuous_pow k).pow 2)).continuousOn
  · intro r hr; exact (one_add_x_add_sq_pos (pow_nonneg hr.1 k)).ne'


private lemma LSaddle_eq_sum {n : ℕ} {r : ℝ} (hr : r ≠ 1) :
    LSaddle n r = ∑ k ∈ Finset.range n, r ^ k := by
  unfold LSaddle
  rw [geom_sum_eq hr]
  have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  have hne' : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  field_simp [hne, hne']; ring

private lemma LSaddle_ge_of_r_ge {n : ℕ} {r : ℝ} (hn : 101 ≤ n) (hr0 : (95183 / 100000 : ℝ) ≤ r)
    (hr1 : r < 1) : (206 / 10 : ℝ) ≤ LSaddle n r := by
  rw [LSaddle_eq_sum hr1.ne]
  have hsub : Finset.range 101 ⊆ Finset.range n := Finset.range_mono hn
  have hge1 : ∑ k ∈ Finset.range 101, (95183 / 100000 : ℝ) ^ k ≤ ∑ k ∈ Finset.range n, r ^ k := by
    calc ∑ k ∈ Finset.range 101, (95183 / 100000 : ℝ) ^ k
        ≤ ∑ k ∈ Finset.range 101, r ^ k :=
          Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (by norm_num) hr0 k
      _ ≤ ∑ k ∈ Finset.range n, r ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => pow_nonneg (by linarith) k
  have hgeom : ∑ k ∈ Finset.range 101, (95183 / 100000 : ℝ) ^ k =
      (1 - (95183 / 100000 : ℝ) ^ 101) / (1 - 95183 / 100000) := by
    rw [geom_sum_eq (by norm_num)]; ring
  have hpow : (95183 / 100000 : ℝ) ^ 101 ≤ 1 / 140 := by
    have h10 : (95183 / 100000 : ℝ) ^ 10 ≤ 611 / 1000 := by norm_num
    have h100 : (95183 / 100000 : ℝ) ^ 100 ≤ (611 / 1000 : ℝ) ^ 10 := by
      rw [show (100 : ℕ) = 10 * 10 by norm_num, pow_mul]
      exact pow_le_pow_left₀ (by positivity) h10 10
    have h101 : (95183 / 100000 : ℝ) ^ 101 ≤ (611 / 1000 : ℝ) ^ 10 * (95183 / 100000) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right h100 (by norm_num)
    have hfin : (611 / 1000 : ℝ) ^ 10 * (95183 / 100000) ≤ 1 / 140 := by norm_num
    linarith
  have hval : (206 / 10 : ℝ) ≤ (1 - (95183 / 100000 : ℝ) ^ 101) / (1 - 95183 / 100000) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 - 95183 / 100000)]
    linarith
  linarith

private lemma gSaddle_le_n3 {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) :
    gSaddle n r ≤ (2 / 9 : ℝ) * (n : ℝ) ^ 3 := by
  unfold gSaddle
  have h1 : ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k * wFn (r ^ k) ≤
      (2 / 3 : ℝ) * ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 := by
    calc ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k * wFn (r ^ k)
        ≤ ∑ k ∈ Finset.Icc 2 (n - 1), (2 / 3 : ℝ) * (k : ℝ) ^ 2 := by
          apply Finset.sum_le_sum; intro k _
          have hw := mul_wFn_le (pow_nonneg hr0 k)
          nlinarith [sq_nonneg (k : ℝ)]
      _ = (2 / 3 : ℝ) * ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 / 3 : ℝ) * ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
          · intro k _ _; positivity
  have hsq : ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 / 3 := by
    have h6 : 6 * ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ 3 := by
      clear h1
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add]
        push_cast
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith
    linarith
  linarith

private lemma geom_sum_tail_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    ∑ i ∈ Finset.range m, q ^ i ≤ 1 / (1 - q) := by
  rw [geom_sum_eq hq1.ne]
  have h1 : q ^ m - 1 ≥ -1 := by linarith [pow_nonneg hq0 m]
  rw [show (q ^ m - 1) / (q - 1) = (1 - q ^ m) / (1 - q) by
    have : q - 1 ≠ 0 := by linarith
    have : 1 - q ≠ 0 := by linarith
    field_simp; ring]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 m]) (by linarith)

private lemma tildeE_case1_le_three_tildeD {n j : ℕ} {r : ℝ} (hle : 6 * j + 2 ≤ n)
    (hr0 : 0 < r) (hr1 : r < 1) :
    tildeE n j r ≤ 3 * tildeD n j r := by
  unfold tildeE tildeD
  rw [if_neg (by omega : 3 * j + 1 ≠ n), if_pos (by omega : 3 * j + 1 < n), if_pos hle,
      if_pos (by omega : 3 * j + 1 < n), if_pos hle]
  have hreg : ∀ k : ℕ, k ≠ 0 → 1 - (r ^ 3) ^ k ≠ 0 := by
    intro k hk; linarith [pow_lt_one₀ (pow_nonneg hr0.le 3) (pow_lt_one₀ hr0.le hr1 (by omega)) hk]
  rw [qFC_aeval (r ^ 3) hreg j, ← pow_mul]
  have hfac : (1 - r ^ 3) / (1 - r ^ (3 * (3 * j + 1))) * ((1 - r ^ (6 * j + 1)) / (1 - r)) ≤ 3 := by
    have h1mr : 0 < 1 - r := by linarith
    have h1r3 : (1 - r ^ 3) / (1 - r) = 1 + r + r ^ 2 := by
      have : 1 - r ^ 3 = (1 - r) * (1 + r + r ^ 2) := by ring
      rw [this, mul_div_cancel_left₀ _ h1mr.ne']
    have hden_pos : 0 < 1 - r ^ (3 * (3 * j + 1)) := by
      linarith [pow_lt_one₀ hr0.le hr1 (by omega : 3 * (3 * j + 1) ≠ 0)]
    have hnum_le : 1 - r ^ (6 * j + 1) ≤ 1 - r ^ (3 * (3 * j + 1)) := by
      linarith [pow_le_pow_of_le_one hr0.le hr1.le (by omega : 6 * j + 1 ≤ 3 * (3 * j + 1))]
    have hrat : (1 - r ^ (6 * j + 1)) / (1 - r ^ (3 * (3 * j + 1))) ≤ 1 :=
      (div_le_one hden_pos).mpr hnum_le
    have hrew : (1 - r ^ 3) / (1 - r ^ (3 * (3 * j + 1))) * ((1 - r ^ (6 * j + 1)) / (1 - r)) =
        ((1 - r ^ 3) / (1 - r)) * ((1 - r ^ (6 * j + 1)) / (1 - r ^ (3 * (3 * j + 1)))) := by ring
    rw [hrew, h1r3]
    have h3 : 1 + r + r ^ 2 ≤ 3 := by nlinarith
    have hnn : 0 ≤ (1 - r ^ (6 * j + 1)) / (1 - r ^ (3 * (3 * j + 1))) :=
      div_nonneg (by linarith [pow_le_one₀ hr0.le hr1.le (n := 6 * j + 1)]) hden_pos.le
    nlinarith
  have hqb_nn : 0 ≤ Polynomial.aeval (r ^ 3) (qBinom (3 * j + 1) j) := by
    rw [Polynomial.aeval_eq_sum_range]; simp only [zsmul_eq_mul]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (by exact_mod_cast qBinom_coeff_nonneg _ _ i) (pow_nonneg (pow_nonneg hr0.le 3) i)
  have hrest_nn : 0 ≤ r ^ (3 * j ^ 2 + 3 * j) *
      (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k))) *
      Polynomial.aeval (r ^ 3) (qBinom (3 * j + 1) j) *
      (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k))) :=
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hr0.le _)
      (Finset.prod_nonneg fun _ _ => by positivity)) hqb_nn)
      (Finset.prod_nonneg fun _ _ => by positivity)
  have hmul := mul_le_mul_of_nonneg_left hfac hrest_nn
  linarith


private lemma two_pi_eq_sqrt_mul {g : ℝ} (hg : 0 < g) :
    2 * Real.pi = Real.sqrt (2 * Real.pi * g) * Real.sqrt (2 * Real.pi / g) := by
  rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi * g)]
  have : 2 * Real.pi * g * (2 * Real.pi / g) = (2 * Real.pi) ^ 2 := by field_simp [hg.ne']
  rw [this, Real.sqrt_sq (by positivity)]


-- ---- Section 4H: Short-Head Non-Negativity (`k ≤ 460`, `n ≥ 501`) and Final Assembly ----

private lemma poly_coeff_mul_nonneg {P Q : Polynomial ℤ}
    (hP : ∀ k, 0 ≤ P.coeff k) (hQ : ∀ k, 0 ≤ Q.coeff k) (k : ℕ) :
    0 ≤ (P * Q).coeff k := by
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hP x.1) (hQ x.2)

private lemma poly_coeff_prod_nonneg {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ)
    (hf : ∀ i ∈ s, ∀ k, 0 ≤ (f i).coeff k) (k : ℕ) :
    0 ≤ (∏ i ∈ s, f i).coeff k := by
  classical
  induction s using Finset.induction generalizing k with
  | empty => simp [Polynomial.coeff_one]; split_ifs <;> norm_num
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact poly_coeff_mul_nonneg (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)) k

private lemma poly_coeff_X_pow_nonneg (d k : ℕ) :
    0 ≤ ((Polynomial.X : Polynomial ℤ) ^ d).coeff k := by
  rw [Polynomial.coeff_X_pow]; split_ifs <;> norm_num

private lemma poly_coeff_cyclo3_nonneg (m k : ℕ) :
    0 ≤ (1 + (Polynomial.X : Polynomial ℤ) ^ m + Polynomial.X ^ (2 * m)).coeff k := by
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow]
  split_ifs <;> norm_num

private lemma poly_coeff_comp_X_pow_nonneg {P : Polynomial ℤ} (hP : ∀ k, 0 ≤ P.coeff k) (d k : ℕ) :
    0 ≤ (P.comp ((Polynomial.X : Polynomial ℤ) ^ d)).coeff k := by
  rw [Polynomial.comp_eq_sum_left]
  simp only [Polynomial.sum_def, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, ← pow_mul,
    Polynomial.coeff_X_pow]
  exact Finset.sum_nonneg fun i _ => by
    split_ifs
    · exact mul_nonneg (hP i) (by norm_num)
    · simp

private lemma polyD_head_nonneg_500 {n k : ℕ} (hn : 501 ≤ n) (hk : k ≤ 460) :
    0 ≤ (polyD n).coeff k := by
  unfold polyD
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_nonneg
  intro j _
  by_cases hj : 12 ≤ j
  · have hzero : PolyModEq 461 (polyD_j n j) 0 := by
      unfold polyD_j
      split_ifs with h1 h2
      · rw [mul_assoc, mul_assoc]
        exact polyModEq_X_pow_mul_zero (by nlinarith) _
      · rw [mul_assoc, mul_assoc]
        exact polyModEq_X_pow_mul_zero (by nlinarith) _
      · exact PolyModEq.refl 461 0
    rw [hzero k (by omega), Polynomial.coeff_zero]
  · have hmod : PolyModEq 461 (polyD_j n j)
        (Polynomial.X ^ (3 * j ^ 2 + 3 * j) *
          (∏ m ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + Polynomial.X ^ m + Polynomial.X ^ (2 * m))) *
          (qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3)) := by
      unfold polyD_j
      rw [if_pos (by omega : 3 * j + 1 < n), if_pos (by omega : 6 * j + 2 ≤ n)]
      have htail : PolyModEq 461 (∏ m ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * m))) 1 := by
        have h1 : (1 : Polynomial ℤ) = ∏ _m ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 : Polynomial ℤ) := by simp
        conv_rhs => rw [h1]
        exact PolyModEq.prod _ _ _ fun m hm => polyModEq_one_sub_X_pow (by simp only [Finset.mem_Icc] at hm; omega)
      simpa only [mul_one] using (PolyModEq.refl 461 _).mul htail
    rw [hmod k (by omega)]
    exact poly_coeff_mul_nonneg
      (poly_coeff_mul_nonneg (poly_coeff_X_pow_nonneg _)
        (poly_coeff_prod_nonneg _ _ fun m _ => poly_coeff_cyclo3_nonneg m))
      (poly_coeff_comp_X_pow_nonneg (qBinom_coeff_nonneg _ _) 3) k

-- Proved-sound 64-bit SWAR certificate for `polyF_head_nonneg_500` (`501 ≤ n`, `k ≤ 460`)

private def fHeadMask : ℕ := (1 <<< (64 * 461)) - 1

private def fHeadStep192 (a : ℕ) (prev : List ℕ) : List ℕ :=
  (List.range 12).map fun b =>
    match b with
    | 0 => 1
    | b' + 1 => (prev.getD (b' + 1) 0 + (prev.getD b' 0 <<< (192 * (a - b')))) &&& fHeadMask

private def fHeadRow192 : ℕ → List ℕ
  | 0 => 1 :: List.replicate 11 0
  | a + 1 => fHeadStep192 a (fHeadRow192 a)

private def fHeadMulC3 (E i : ℕ) : ℕ :=
  (E + (E <<< (64 * i)) + (E <<< (128 * i))) &&& fHeadMask

private def fHeadMulQNegGo (E j : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc &&& fHeadMask
  | t + 1, acc =>
      fHeadMulQNegGo E j t (acc + (E <<< (64 * (3 * t + 1))) + (E <<< (64 * (3 * j + 3 * t + 2))))

private def fHeadWeight : ℕ → ℕ
  | 1 => 500 | 2 => 250 | 3 => 100 | 4 => 60 | 5 => 30
  | 6 => 16  | 7 => 5   | 8 => 1   | 9 => 1  | 10 => 1 | 11 => 1 | _ => 0

private def checkFHeadGo (bias : ℕ) : ℕ → ℕ → List ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | rem + 1, j, row3j, L =>
      let row3j1 := fHeadStep192 (3 * j) row3j
      let L' := if j == 0 then L else fHeadMulC3 (fHeadMulC3 (fHeadMulC3 L (3 * j - 1)) (3 * j)) (3 * j + 1)
      let ok :=
        if j == 0 then true
        else
          let A := row3j1.getD j 0
          let B := row3j.getD (j - 1) 0
          let C := ((B <<< 192) + (B <<< (192 * (j + 1))) + (B <<< (192 * (2 * j + 1)))) &&& fHeadMask
          let qfc := A - C
          let R := (fHeadMulQNegGo qfc j j 0 <<< (64 * (3 * j * j + 6 * j))) &&& fHeadMask
          (((fHeadWeight j * L' + bias - 1000 * R) &&& bias) == bias)
      if !ok then false
      else
        let row3j2 := fHeadStep192 (3 * j + 1) row3j1
        let row3j3 := fHeadStep192 (3 * j + 2) row3j2
        checkFHeadGo bias rem (j + 1) row3j3 L'

private def checkFHead461 : Bool :=
  checkFHeadGo (repN 64 (1 <<< 63) 461) 12 0 (fHeadRow192 0) 1

private lemma checkFHead461_ok : checkFHead461 = true := by decide

private noncomputable def pack461 (P : Polynomial ℤ) : ℕ :=
  ∑ k ∈ Finset.range 461, (P.coeff k).toNat * 2 ^ (64 * k)

private noncomputable def polyLHead (j : ℕ) : Polynomial ℤ :=
  ∏ i ∈ Finset.Icc 2 (3 * j + 1), (1 + (Polynomial.X : Polynomial ℤ) ^ i + Polynomial.X ^ (2 * i))

private noncomputable def cycloQPos (j : ℕ) : Polynomial ℤ :=
  ∑ t ∈ Finset.range (2 * j + 1), (Polynomial.X : Polynomial ℤ) ^ (3 * t)

private noncomputable def cycloQNeg (j : ℕ) : Polynomial ℤ :=
  (∑ t ∈ Finset.range j, (Polynomial.X : Polynomial ℤ) ^ (3 * t + 1)) +
  (∑ t ∈ Finset.range j, (Polynomial.X : Polynomial ℤ) ^ (3 * j + 3 * t + 2))

private lemma cycloQ_eq_sub (j : ℕ) : cycloQ j = cycloQPos j - cycloQNeg j := by
  unfold cycloQ cycloQPos cycloQNeg; ring

private lemma cycloQPos_coeff_nonneg (j k : ℕ) : 0 ≤ (cycloQPos j).coeff k := by
  unfold cycloQPos; rw [Polynomial.finsetSum_coeff]
  exact Finset.sum_nonneg fun t _ => poly_coeff_X_pow_nonneg _ _

private lemma cycloQNeg_coeff_nonneg (j k : ℕ) : 0 ≤ (cycloQNeg j).coeff k := by
  unfold cycloQNeg; rw [Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  exact add_nonneg (Finset.sum_nonneg fun t _ => poly_coeff_X_pow_nonneg _ _)
    (Finset.sum_nonneg fun t _ => poly_coeff_X_pow_nonneg _ _)

private lemma polyLHead_coeff_nonneg (j k : ℕ) : 0 ≤ (polyLHead j).coeff k :=
  poly_coeff_prod_nonneg _ _ (fun i _ => poly_coeff_cyclo3_nonneg i) k

private lemma coeff_le_eval_one {P : Polynomial ℤ} (hP : ∀ k, 0 ≤ P.coeff k) (k : ℕ) :
    P.coeff k ≤ P.eval 1 := by
  rw [Polynomial.eval_eq_sum_range' (n := max (P.natDegree + 1) (k + 1)) (by omega)]
  simp only [one_pow, mul_one]
  exact Finset.single_le_sum (fun i _ => hP i) (Finset.mem_range.mpr (by omega))

private lemma polyLHead_eval_one (j : ℕ) : (polyLHead j).eval 1 = 3 ^ (3 * j) := by
  unfold polyLHead
  rw [Polynomial.eval_prod]
  have h1 : ∀ i ∈ Finset.Icc 2 (3 * j + 1),
      Polynomial.eval 1 (1 + (Polynomial.X : Polynomial ℤ) ^ i + Polynomial.X ^ (2 * i)) = 3 := by
    intro i _; simp
  rw [Finset.prod_congr rfl h1, Finset.prod_const]
  congr 1; simp only [Nat.card_Icc]; omega

private lemma pack461_add (P Q : Polynomial ℤ) (hP : ∀ k, 0 ≤ P.coeff k) (hQ : ∀ k, 0 ≤ Q.coeff k) :
    pack461 (P + Q) = pack461 P + pack461 Q := by
  unfold pack461; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [Polynomial.coeff_add, Int.toNat_add (hP k) (hQ k), add_mul]

private lemma pack461_nsmul (c : ℕ) (P : Polynomial ℤ) (hP : ∀ k, 0 ≤ P.coeff k) :
    pack461 (Polynomial.C (c : ℤ) * P) = c * pack461 P := by
  unfold pack461; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by
    rw [Polynomial.coeff_C_mul, ← mul_assoc]; congr 1
    have h1 := hP k
    have hc : (0 : ℤ) ≤ (c : ℤ) := Nat.cast_nonneg c
    zify [Int.toNat_of_nonneg (mul_nonneg hc h1), Int.toNat_of_nonneg h1]

private lemma pack461_mod_eq (P : Polynomial ℤ) (hb : ∀ k < 461, (P.coeff k).toNat < 2 ^ 64) :
    pack461 P &&& fHeadMask = pack461 P := by
  unfold fHeadMask; rw [land_pow_two_sub_one]
  exact Nat.mod_eq_of_lt (packed_lt 64 461 (fun k => (P.coeff k).toNat) hb)

private lemma pack461_X_pow_mul_mod (P : Polynomial ℤ) (s : ℕ) :
    (pack461 P <<< (64 * s)) % 2 ^ (64 * 461) = pack461 (Polynomial.X ^ s * P) % 2 ^ (64 * 461) := by
  rw [shiftLeft_eq_mul_pow]; unfold pack461; rw [Finset.sum_mul]
  have hsp : Finset.range 461 = Finset.range (461 - s) ∪ Finset.Ico (461 - s) 461 := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdj : Disjoint (Finset.range (461 - s)) (Finset.Ico (461 - s) 461) := by
    rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  conv_lhs => rw [hsp, Finset.sum_union hdj]
  have hhi : 2 ^ (64 * 461) ∣ ∑ k ∈ Finset.Ico (461 - s) 461, (P.coeff k).toNat * 2 ^ (64 * k) * 2 ^ (64 * s) := by
    apply Finset.dvd_sum; intro k hk; simp only [Finset.mem_Ico] at hk
    rw [mul_assoc, ← pow_add]; exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) _
  obtain ⟨q, hq⟩ := hhi
  rw [hq, add_comm, Nat.mul_add_mod]
  refine congrArg (· % 2 ^ (64 * 461)) ?_
  by_cases hs : s ≤ 461
  · have hsp2 : Finset.range 461 = Finset.range s ∪ Finset.Ico s 461 := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdj2 : Disjoint (Finset.range s) (Finset.Ico s 461) := by
      rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hsp2, Finset.sum_union hdj2]
    have h0 : ∑ m ∈ Finset.range s, ((Polynomial.X ^ s * P).coeff m).toNat * 2 ^ (64 * m) = 0 := by
      apply Finset.sum_eq_zero; intro m hm; simp only [Finset.mem_range] at hm
      simp [Polynomial.coeff_X_pow_mul', show ¬(s ≤ m) by omega]
    rw [h0, zero_add]
    apply Finset.sum_bij (fun k _ => k + s)
    · intro k hk; simp only [Finset.mem_range, Finset.mem_Ico] at hk ⊢; omega
    · intro k1 _ k2 _ h; omega
    · intro m hm; simp only [Finset.mem_Ico] at hm; exact ⟨m - s, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; simp only [Polynomial.coeff_X_pow_mul', show s ≤ k + s by omega, ↓reduceIte, Nat.add_sub_cancel]
      rw [mul_assoc, ← pow_add, ← mul_add]
  · have h0L : 461 - s = 0 := by omega
    rw [h0L, Finset.range_zero, Finset.sum_empty]
    symm; apply Finset.sum_eq_zero; intro m hm; simp only [Finset.mem_range] at hm
    simp [Polynomial.coeff_X_pow_mul', show ¬(s ≤ m) by omega]

private lemma pack461_add_shift_mask (P Q : Polynomial ℤ) (s : ℕ)
    (hP : ∀ k, 0 ≤ P.coeff k) (hQ : ∀ k, 0 ≤ Q.coeff k)
    (hPQ : ∀ k < 461, ((P + Polynomial.X ^ s * Q).coeff k).toNat < 2 ^ 64) :
    (pack461 P + (pack461 Q <<< (64 * s))) &&& fHeadMask = pack461 (P + Polynomial.X ^ s * Q) := by
  unfold fHeadMask; rw [land_pow_two_sub_one, Nat.add_mod, pack461_X_pow_mul_mod, ← Nat.add_mod]
  have hXQ : ∀ k, 0 ≤ (Polynomial.X ^ s * Q).coeff k :=
    poly_coeff_mul_nonneg (poly_coeff_X_pow_nonneg s) hQ
  rw [← pack461_add P (Polynomial.X ^ s * Q) hP hXQ]
  exact Nat.mod_eq_of_lt (packed_lt 64 461 _ hPQ)

private lemma fHeadRow192_eq (a : ℕ) (ha : a ≤ 34) :
    ∀ b < 12, (fHeadRow192 a).getD b 0 = pack461 ((qBinom a b).comp (Polynomial.X ^ 3)) := by
  induction a with
  | zero =>
    intro b hb
    cases b with
    | zero =>
      simp only [fHeadRow192, List.getD, List.getElem?_cons_zero, Option.getD_some, qBinom,
        Polynomial.one_comp, pack461]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [Polynomial.coeff_one, hk]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    | succ b =>
      simp only [fHeadRow192, List.getD, List.getElem?_cons_succ, qBinom, Polynomial.zero_comp,
        pack461, Polynomial.coeff_zero, Int.toNat_zero, zero_mul, Finset.sum_const_zero]
      have hrep : (List.replicate 11 (0 : ℕ))[b]? = some 0 := by
        rw [List.getElem?_replicate, if_pos (by omega)]
      rw [hrep]; rfl
  | succ a ih =>
    intro b hb
    cases b with
    | zero =>
      have hget : (fHeadRow192 (a + 1)).getD 0 0 = 1 := by
        simp only [fHeadRow192, fHeadStep192, List.getD, List.getElem?_map,
          List.getElem?_eq_getElem (by simp : 0 < (List.range 12).length),
          List.getElem_range, Option.map_some, Option.getD_some]
      rw [hget, qBinom_zero_right, Polynomial.one_comp, pack461]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [Polynomial.coeff_one, hk]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    | succ b' =>
      have hget : (fHeadRow192 (a + 1)).getD (b' + 1) 0 =
          ((fHeadRow192 a).getD (b' + 1) 0 + ((fHeadRow192 a).getD b' 0 <<< (192 * (a - b')))) &&& fHeadMask := by
        simp only [fHeadRow192, fHeadStep192, List.getD, List.getElem?_map,
          List.getElem?_eq_getElem (by simp; omega : b' + 1 < (List.range 12).length),
          List.getElem_range, Option.map_some, Option.getD_some]
      rw [hget, ih (by omega) (b' + 1) hb, ih (by omega) b' (by omega)]
      have hcomp : (qBinom (a + 1) (b' + 1)).comp ((Polynomial.X : Polynomial ℤ) ^ 3) =
          (qBinom a (b' + 1)).comp (Polynomial.X ^ 3) +
            Polynomial.X ^ (3 * (a - b')) * (qBinom a b').comp (Polynomial.X ^ 3) := by
        simp only [qBinom, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
          Polynomial.X_comp, ← pow_mul]
      rw [hcomp, show 192 * (a - b') = 64 * (3 * (a - b')) by ring]
      apply pack461_add_shift_mask
      · exact poly_coeff_comp_X_pow_nonneg (qBinom_coeff_nonneg _ _) 3
      · exact poly_coeff_comp_X_pow_nonneg (qBinom_coeff_nonneg _ _) 3
      · intro k _
        rw [← hcomp]
        have h1 := coeff_le_eval_one (poly_coeff_comp_X_pow_nonneg (qBinom_coeff_nonneg (a + 1) (b' + 1)) 3) k
        have hev : ((qBinom (a + 1) (b' + 1)).comp ((Polynomial.X : Polynomial ℤ) ^ 3)).eval 1 =
            (qBinom (a + 1) (b' + 1)).eval 1 := by simp [Polynomial.eval_comp]
        rw [hev] at h1
        have h2 := qBinom_eval_one_le (a + 1) (b' + 1)
        have h3 : (2 : ℤ) ^ (a + 1) < (2 : ℤ) ^ 64 := by
          have : (2 : ℤ) ^ (a + 1) ≤ 2 ^ 34 := pow_le_pow_right₀ (by norm_num) (by omega)
          norm_num at this ⊢; linarith
        omega

private lemma fHeadMulC3_eq (P : Polynomial ℤ) (i : ℕ) (hP : ∀ k, 0 ≤ P.coeff k)
    (hbound : ∀ k < 461, ((P * (1 + Polynomial.X ^ i + Polynomial.X ^ (2 * i))).coeff k).toNat < 2 ^ 64) :
    fHeadMulC3 (pack461 P) i = pack461 (P * (1 + Polynomial.X ^ i + Polynomial.X ^ (2 * i))) := by
  unfold fHeadMulC3 fHeadMask
  have hmod3 : ∀ a b c m : ℕ, (a + b + c) % m = (a % m + b % m + c % m) % m := fun a b c m => by
    rw [Nat.add_mod (a + b), Nat.add_mod a, Nat.add_mod (a % m + b % m), Nat.mod_mod]
  rw [land_pow_two_sub_one, hmod3,
      pack461_X_pow_mul_mod P i, show 128 * i = 64 * (2 * i) by ring, pack461_X_pow_mul_mod P (2 * i),
      ← hmod3]
  have h1 : ∀ k, 0 ≤ (Polynomial.X ^ i * P).coeff k :=
    poly_coeff_mul_nonneg (poly_coeff_X_pow_nonneg i) hP
  have h2 : ∀ k, 0 ≤ (Polynomial.X ^ (2 * i) * P).coeff k :=
    poly_coeff_mul_nonneg (poly_coeff_X_pow_nonneg (2 * i)) hP
  rw [← pack461_add P (Polynomial.X ^ i * P) hP h1,
      ← pack461_add _ (Polynomial.X ^ (2 * i) * P) (fun k => by rw [Polynomial.coeff_add]; exact add_nonneg (hP k) (h1 k)) h2]
  have hrew : P + Polynomial.X ^ i * P + Polynomial.X ^ (2 * i) * P =
      P * (1 + Polynomial.X ^ i + Polynomial.X ^ (2 * i)) := by ring
  rw [hrew]
  exact Nat.mod_eq_of_lt (packed_lt 64 461 _ hbound)

private lemma fHeadMulQNegGo_eq (P : Polynomial ℤ) (j m : ℕ) (acc : ℕ)
    (hP : ∀ k, 0 ≤ P.coeff k) :
    fHeadMulQNegGo (pack461 P) j m acc =
      (acc + pack461 (P * ((∑ t ∈ Finset.range m, (Polynomial.X : Polynomial ℤ) ^ (3 * t + 1)) +
        (∑ t ∈ Finset.range m, (Polynomial.X : Polynomial ℤ) ^ (3 * j + 3 * t + 2))))) % 2 ^ (64 * 461) := by
  induction m generalizing acc with
  | zero =>
    unfold fHeadMulQNegGo fHeadMask
    simp only [land_pow_two_sub_one, Finset.range_zero, Finset.sum_empty, add_zero, mul_zero,
      pack461, Polynomial.coeff_zero, Int.toNat_zero, zero_mul, Finset.sum_const_zero]
  | succ m ih =>
    unfold fHeadMulQNegGo
    rw [ih]
    have hX1 : ∀ k, 0 ≤ (Polynomial.X ^ (3 * m + 1) * P).coeff k :=
      poly_coeff_mul_nonneg (poly_coeff_X_pow_nonneg (3 * m + 1)) hP
    have hX2 : ∀ k, 0 ≤ (Polynomial.X ^ (3 * j + 3 * m + 2) * P).coeff k :=
      poly_coeff_mul_nonneg (poly_coeff_X_pow_nonneg (3 * j + 3 * m + 2)) hP
    have hS : ∀ k, 0 ≤ (P * ((∑ t ∈ Finset.range m, (Polynomial.X : Polynomial ℤ) ^ (3 * t + 1)) +
        (∑ t ∈ Finset.range m, (Polynomial.X : Polynomial ℤ) ^ (3 * j + 3 * t + 2)))).coeff k :=
      poly_coeff_mul_nonneg hP (fun k => by
        rw [Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
        exact add_nonneg (Finset.sum_nonneg fun _ _ => poly_coeff_X_pow_nonneg _ _)
          (Finset.sum_nonneg fun _ _ => poly_coeff_X_pow_nonneg _ _))
    have hstep : P * ((∑ t ∈ Finset.range (m + 1), (Polynomial.X : Polynomial ℤ) ^ (3 * t + 1)) +
        (∑ t ∈ Finset.range (m + 1), (Polynomial.X : Polynomial ℤ) ^ (3 * j + 3 * t + 2))) =
        Polynomial.X ^ (3 * m + 1) * P + Polynomial.X ^ (3 * j + 3 * m + 2) * P +
        P * ((∑ t ∈ Finset.range m, (Polynomial.X : Polynomial ℤ) ^ (3 * t + 1)) +
          (∑ t ∈ Finset.range m, (Polynomial.X : Polynomial ℤ) ^ (3 * j + 3 * t + 2))) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]; ring
    rw [hstep, pack461_add _ _ (fun k => by rw [Polynomial.coeff_add]; exact add_nonneg (hX1 k) (hX2 k)) hS,
        pack461_add _ _ hX1 hX2]
    have hmod4 : ∀ a b c d m : ℕ, (a + b + c + d) % m = (a % m + b % m + c % m + d % m) % m := fun a b c d m => by
      rw [Nat.add_mod (a + b + c), Nat.add_mod (a + b), Nat.add_mod a,
          Nat.add_mod (a % m + b % m + c % m), Nat.add_mod (a % m + b % m), Nat.mod_mod, Nat.mod_mod]
    rw [hmod4, pack461_X_pow_mul_mod P (3 * m + 1), pack461_X_pow_mul_mod P (3 * j + 3 * m + 2), ← hmod4]
    rw [Nat.add_assoc acc, Nat.add_assoc acc]

private lemma swar461_ge_of_bias (f g : ℕ → ℕ)
    (hf : ∀ k < 461, f k < 2 ^ 63) (hg : ∀ k < 461, g k < 2 ^ 63)
    (hchk : ((((∑ k ∈ Finset.range 461, f k * 2 ^ (64 * k)) + repN 64 (1 <<< 63) 461 -
        (∑ k ∈ Finset.range 461, g k * 2 ^ (64 * k))) &&& repN 64 (1 <<< 63) 461) ==
        repN 64 (1 <<< 63) 461) = true) :
    ∀ k < 461, g k ≤ f k := by
  have hbias : repN 64 (1 <<< 63) 461 = ∑ k ∈ Finset.range 461, 2 ^ 63 * 2 ^ (64 * k) := by
    rw [repN_eq 64 (1 <<< 63) 461 (by norm_num)]
    simp [shiftLeft_eq_mul_pow]
  have hsum_ge : ∑ k ∈ Finset.range 461, g k * 2 ^ (64 * k) ≤
      (∑ k ∈ Finset.range 461, f k * 2 ^ (64 * k)) + repN 64 (1 <<< 63) 461 := by
    rw [hbias, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro k hk; simp only [Finset.mem_range] at hk
    rw [← add_mul]; exact Nat.mul_le_mul_right _ (by have := hg k hk; omega)
  have hdiff_eq : (∑ k ∈ Finset.range 461, f k * 2 ^ (64 * k)) + repN 64 (1 <<< 63) 461 -
      (∑ k ∈ Finset.range 461, g k * 2 ^ (64 * k)) =
      ∑ k ∈ Finset.range 461, (f k + 2 ^ 63 - g k) * 2 ^ (64 * k) := by
    rw [Nat.sub_eq_iff_eq_add hsum_ge, hbias, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k hk; simp only [Finset.mem_range] at hk
    rw [← add_mul, ← add_mul]; congr 1; have := hg k hk; omega
  have heq : (((∑ k ∈ Finset.range 461, f k * 2 ^ (64 * k)) + repN 64 (1 <<< 63) 461 -
      (∑ k ∈ Finset.range 461, g k * 2 ^ (64 * k))) &&& repN 64 (1 <<< 63) 461) =
      repN 64 (1 <<< 63) 461 := beq_iff_eq.mp hchk
  intro k hk
  have hbit := congrArg (fun x => x.testBit (64 * k + 63)) heq
  rw [Nat.testBit_and, hdiff_eq, hbias,
      packed_testBit 64 461 (fun i => f i + 2 ^ 63 - g i)
        (fun i hi => by have := hf i hi; have := hg i hi; omega) k 63 hk (by omega),
      packed_testBit 64 461 (fun _ => 2 ^ 63) (fun _ _ => by norm_num) k 63 hk (by omega)] at hbit
  have h63 : (2 ^ 63 : ℕ).testBit 63 = true := by decide
  rw [h63, Bool.and_true] at hbit
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hbit
  have hlt2 : (f k + 2 ^ 63 - g k) / 2 ^ 63 < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have := hf k hk; have := hg k hk; omega
  have hdiv1 : (f k + 2 ^ 63 - g k) / 2 ^ 63 = 1 := by omega
  have hge63 : 2 ^ 63 ≤ f k + 2 ^ 63 - g k := by
    have := Nat.div_add_mod (f k + 2 ^ 63 - g k) (2 ^ 63)
    omega
  have := hg k hk; omega

private lemma checkFHeadGo_sound (rem j : ℕ) (hj : j + rem ≤ 12)
    (h : checkFHeadGo (repN 64 (1 <<< 63) 461) rem j (fHeadRow192 (3 * j)) (pack461 (polyLHead (j - 1))) = true) :
    ∀ j' : ℕ, max 1 j ≤ j' → j' < j + rem → ∀ k < 461,
      1000 * (Polynomial.X ^ (3 * j' ^ 2 + 6 * j') * (qFC j').comp (Polynomial.X ^ 3) * cycloQNeg j').coeff k ≤
        (fHeadWeight j' : ℤ) * (polyLHead j').coeff k := by
  induction rem generalizing j with
  | zero => intro j' h1 h2; omega
  | succ rem ih =>
    unfold checkFHeadGo at h
    dsimp only at h
    have hrow1 : fHeadStep192 (3 * j) (fHeadRow192 (3 * j)) = fHeadRow192 (3 * j + 1) := rfl
    have hrow2 : fHeadStep192 (3 * j + 1) (fHeadRow192 (3 * j + 1)) = fHeadRow192 (3 * j + 2) := rfl
    have hrow3 : fHeadStep192 (3 * j + 2) (fHeadRow192 (3 * j + 2)) = fHeadRow192 (3 * (j + 1)) := by
      have : 3 * j + 2 + 1 = 3 * (j + 1) := by omega
      rw [← this]; rfl
    by_cases hj0 : j = 0
    · subst hj0
      simp only [beq_self_eq_true, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        Nat.zero_sub, mul_zero, zero_add] at h
      change checkFHeadGo (repN 64 (1 <<< 63) 461) rem 1 (fHeadRow192 (3 * 1)) (pack461 (polyLHead (1 - 1))) = true at h
      have hih := ih 1 (by omega) h
      intro j' h1 h2 k hk
      exact hih j' (by omega) (by omega) k hk
    · have hj_ge1 : 1 ≤ j := by omega
      have hjb : (j == 0) = false := beq_false_of_ne hj0
      simp only [hjb, Bool.false_eq_true, ↓reduceIte] at h
      rw [hrow1, hrow2, hrow3] at h
      have hLj_eq : polyLHead j = polyLHead (j - 1) *
          (1 + Polynomial.X ^ (3 * j - 1) + Polynomial.X ^ (2 * (3 * j - 1))) *
          (1 + Polynomial.X ^ (3 * j) + Polynomial.X ^ (2 * (3 * j))) *
          (1 + Polynomial.X ^ (3 * j + 1) + Polynomial.X ^ (2 * (3 * j + 1))) := by
        unfold polyLHead
        have hI : Finset.Icc 2 (3 * j + 1) =
            insert (3 * j + 1) (insert (3 * j) (insert (3 * j - 1) (Finset.Icc 2 (3 * (j - 1) + 1)))) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
            Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
            Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
        ring
      have hL_step : fHeadMulC3 (fHeadMulC3 (fHeadMulC3 (pack461 (polyLHead (j - 1))) (3 * j - 1)) (3 * j)) (3 * j + 1) =
          pack461 (polyLHead j) := by
        have h3_lt : ∀ m ≤ 33, (3 : ℤ) ^ m < 2 ^ 64 := fun m hm => by
          have : (3 : ℤ) ^ m ≤ 3 ^ 33 := pow_le_pow_right₀ (by norm_num) hm
          norm_num at this ⊢; linarith
        have hL1 := fHeadMulC3_eq (polyLHead (j - 1)) (3 * j - 1) (polyLHead_coeff_nonneg _) (fun k _ => by
          have hnn := poly_coeff_mul_nonneg (polyLHead_coeff_nonneg (j - 1)) (poly_coeff_cyclo3_nonneg (3 * j - 1))
          have h1 := coeff_le_eval_one hnn k
          rw [Polynomial.eval_mul, polyLHead_eval_one] at h1
          have h2 : Polynomial.eval 1 (1 + (Polynomial.X : Polynomial ℤ) ^ (3 * j - 1) + Polynomial.X ^ (2 * (3 * j - 1))) = 3 := by simp
          rw [h2, ← pow_succ] at h1
          have h3 := h3_lt (3 * (j - 1) + 1) (by omega)
          omega)
        have hL2 := fHeadMulC3_eq _ (3 * j)
          (poly_coeff_mul_nonneg (polyLHead_coeff_nonneg (j - 1)) (poly_coeff_cyclo3_nonneg (3 * j - 1))) (fun k _ => by
          have hnn := poly_coeff_mul_nonneg
            (poly_coeff_mul_nonneg (polyLHead_coeff_nonneg (j - 1)) (poly_coeff_cyclo3_nonneg (3 * j - 1)))
            (poly_coeff_cyclo3_nonneg (3 * j))
          have h1 := coeff_le_eval_one hnn k
          rw [Polynomial.eval_mul, Polynomial.eval_mul, polyLHead_eval_one] at h1
          have h2a : Polynomial.eval 1 (1 + (Polynomial.X : Polynomial ℤ) ^ (3 * j - 1) + Polynomial.X ^ (2 * (3 * j - 1))) = 3 := by simp
          have h2b : Polynomial.eval 1 (1 + (Polynomial.X : Polynomial ℤ) ^ (3 * j) + Polynomial.X ^ (2 * (3 * j))) = 3 := by simp
          have hpow : (3 : ℤ) ^ (3 * (j - 1)) * 3 * 3 = 3 ^ (3 * (j - 1) + 2) := by
            rw [mul_assoc, show (3 : ℤ) * 3 = 3 ^ 2 by norm_num, ← pow_add]
          rw [h2a, h2b, hpow] at h1
          have h3 := h3_lt (3 * (j - 1) + 2) (by omega)
          omega)
        have hL3 := fHeadMulC3_eq _ (3 * j + 1)
          (poly_coeff_mul_nonneg
            (poly_coeff_mul_nonneg (polyLHead_coeff_nonneg (j - 1)) (poly_coeff_cyclo3_nonneg (3 * j - 1)))
            (poly_coeff_cyclo3_nonneg (3 * j))) (fun k _ => by
          rw [← hLj_eq]
          have h1 := coeff_le_eval_one (polyLHead_coeff_nonneg j) k
          rw [polyLHead_eval_one] at h1
          have h3 := h3_lt (3 * j) (by omega)
          omega)
        rw [hL1, hL2, hL3, ← hLj_eq]
      rw [hL_step] at h
      cases hok_true : (((fHeadWeight j * pack461 (polyLHead j) + repN 64 (1 <<< 63) 461 -
          1000 * ((fHeadMulQNegGo ((fHeadRow192 (3 * j + 1)).getD j 0 -
            ((((fHeadRow192 (3 * j)).getD (j - 1) 0 <<< 192) +
              ((fHeadRow192 (3 * j)).getD (j - 1) 0 <<< (192 * (j + 1))) +
              ((fHeadRow192 (3 * j)).getD (j - 1) 0 <<< (192 * (2 * j + 1)))) &&& fHeadMask))
            j j 0 <<< (64 * (3 * j * j + 6 * j))) &&& fHeadMask)) &&&
          repN 64 (1 <<< 63) 461) == repN 64 (1 <<< 63) 461)
      · rw [hok_true] at h; simp at h
      · rw [hok_true] at h
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have hih := ih (j + 1) (by omega) (by simpa [Nat.add_sub_cancel] using h)
        intro j' hj1 hj2 k hk
        by_cases heq : j' = j
        · subst j'
          have hA : (fHeadRow192 (3 * j + 1)).getD j 0 = pack461 ((qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3)) :=
            fHeadRow192_eq (3 * j + 1) (by omega) j (by omega)
          have hB : (fHeadRow192 (3 * j)).getD (j - 1) 0 = pack461 ((qBinom (3 * j) (j - 1)).comp (Polynomial.X ^ 3)) :=
            fHeadRow192_eq (3 * j) (by omega) (j - 1) (by omega)
          set P_B : Polynomial ℤ := (qBinom (3 * j) (j - 1)).comp (Polynomial.X ^ 3)
          set P_C : Polynomial ℤ := (Polynomial.X ^ 3 + Polynomial.X ^ (3 * (j + 1)) + Polynomial.X ^ (3 * (2 * j + 1))) * P_B
          have hPB_nn : ∀ m, 0 ≤ P_B.coeff m := poly_coeff_comp_X_pow_nonneg (qBinom_coeff_nonneg _ _) 3
          have hPC_nn : ∀ m, 0 ≤ P_C.coeff m :=
            poly_coeff_mul_nonneg (fun m => by
              simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow]; split_ifs <;> norm_num) hPB_nn
          have hqFC_comp : (qFC j).comp (Polynomial.X ^ 3) =
              (qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3) - P_C := by
            obtain ⟨j0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
            simp only [qFC, Nat.succ_eq_add_one, Nat.add_sub_cancel, Polynomial.sub_comp, Polynomial.mul_comp,
              Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp, ← pow_mul, P_C, P_B]
            have he1 : (Polynomial.X : Polynomial ℤ) ^ 3 * (1 + Polynomial.X ^ (3 * (j0 + 1)) +
                Polynomial.X ^ (3 * (2 * (j0 + 1)))) =
                Polynomial.X ^ 3 + Polynomial.X ^ (3 * (j0 + 1 + 1)) +
                Polynomial.X ^ (3 * (2 * (j0 + 1) + 1)) := by
              rw [mul_add, mul_add, mul_one, ← pow_add, ← pow_add,
                show 3 + 3 * (j0 + 1) = 3 * (j0 + 1 + 1) by ring,
                show 3 + 3 * (2 * (j0 + 1)) = 3 * (2 * (j0 + 1) + 1) by ring]
            rw [he1]
          have hqFC_nn : ∀ m, 0 ≤ ((qFC j).comp (Polynomial.X ^ 3)).coeff m :=
            poly_coeff_comp_X_pow_nonneg (qFC_coeff_nonneg_of_le_20 (by omega)) 3
          have hC_eq : (((pack461 P_B <<< 192) + (pack461 P_B <<< (192 * (j + 1))) +
              (pack461 P_B <<< (192 * (2 * j + 1)))) &&& fHeadMask) = pack461 P_C := by
            unfold fHeadMask
            have hmod3 : ∀ a b c m : ℕ, (a + b + c) % m = (a % m + b % m + c % m) % m := fun a b c m => by
              rw [Nat.add_mod (a + b), Nat.add_mod a, Nat.add_mod (a % m + b % m), Nat.mod_mod]
            rw [land_pow_two_sub_one,
                show (192 : ℕ) = 64 * 3 by norm_num,
                show 192 * (j + 1) = 64 * (3 * (j + 1)) by ring,
                show 192 * (2 * j + 1) = 64 * (3 * (2 * j + 1)) by ring,
                hmod3,
                pack461_X_pow_mul_mod P_B 3, pack461_X_pow_mul_mod P_B (3 * (j + 1)),
                pack461_X_pow_mul_mod P_B (3 * (2 * j + 1)), ← hmod3]
            have hX1 : ∀ m, 0 ≤ (Polynomial.X ^ 3 * P_B).coeff m :=
              poly_coeff_mul_nonneg (poly_coeff_X_pow_nonneg 3) hPB_nn
            have hX2 : ∀ m, 0 ≤ (Polynomial.X ^ (3 * (j + 1)) * P_B).coeff m :=
              poly_coeff_mul_nonneg (poly_coeff_X_pow_nonneg (3 * (j + 1))) hPB_nn
            have hX3 : ∀ m, 0 ≤ (Polynomial.X ^ (3 * (2 * j + 1)) * P_B).coeff m :=
              poly_coeff_mul_nonneg (poly_coeff_X_pow_nonneg (3 * (2 * j + 1))) hPB_nn
            rw [← pack461_add _ _ hX1 hX2,
                ← pack461_add _ _ (fun m => by rw [Polynomial.coeff_add]; exact add_nonneg (hX1 m) (hX2 m)) hX3]
            have hrew : Polynomial.X ^ 3 * P_B + Polynomial.X ^ (3 * (j + 1)) * P_B +
                Polynomial.X ^ (3 * (2 * j + 1)) * P_B = P_C := by dsimp only [P_C]; ring
            rw [hrew]
            exact Nat.mod_eq_of_lt (packed_lt 64 461 _ fun m _ => by
              have h1 := coeff_le_eval_one hPC_nn m
              have hev : P_C.eval 1 = 3 * (qBinom (3 * j) (j - 1)).eval 1 := by
                dsimp only [P_C, P_B]; simp [Polynomial.eval_comp]
              rw [hev] at h1
              have h2 := qBinom_eval_one_le (3 * j) (j - 1)
              have h3 : (2 : ℤ) ^ (3 * j) ≤ 2 ^ 33 := pow_le_pow_right₀ (by norm_num) (by omega)
              norm_num at h3; omega)
          have hqfc_pack : pack461 ((qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3)) - pack461 P_C =
              pack461 ((qFC j).comp (Polynomial.X ^ 3)) := by
            have hadd : (qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3) =
                (qFC j).comp (Polynomial.X ^ 3) + P_C := by rw [hqFC_comp]; ring
            rw [hadd, pack461_add _ _ hqFC_nn hPC_nn, Nat.add_sub_cancel]
          set P_R : Polynomial ℤ := Polynomial.X ^ (3 * j ^ 2 + 6 * j) * (qFC j).comp (Polynomial.X ^ 3) * cycloQNeg j
          have hPR_nn : ∀ m, 0 ≤ P_R.coeff m :=
            poly_coeff_mul_nonneg (poly_coeff_mul_nonneg (poly_coeff_X_pow_nonneg _) hqFC_nn) (cycloQNeg_coeff_nonneg j)
          have hPR_eval : P_R.eval 1 ≤ (2 * j : ℤ) * 2 ^ (3 * j + 1) := by
            have hev1 : P_R.eval 1 = ((qFC j).eval 1) * (2 * j : ℤ) := by
              dsimp only [P_R, cycloQNeg]
              simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, one_pow, one_mul,
                Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_finsetSum, Finset.sum_const,
                Finset.card_range, nsmul_eq_mul, mul_one]
              push_cast; ring
            have hqfc_ev : (qFC j).eval 1 ≤ (qBinom (3 * j + 1) j).eval 1 := by
              have hsub : (qBinom (3 * j + 1) j).eval 1 - (qFC j).eval 1 =
                  3 * (qBinom (3 * j) (j - 1)).eval 1 := by
                obtain ⟨j0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
                simp only [qFC, Nat.succ_eq_add_one, Nat.add_sub_cancel, Polynomial.eval_sub, Polynomial.eval_mul,
                  Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, one_pow]
                ring
              have hnn : 0 ≤ (qBinom (3 * j) (j - 1)).eval 1 := by
                rw [Polynomial.eval_eq_sum_range]; simp only [one_pow, mul_one]
                exact Finset.sum_nonneg fun _ _ => qBinom_coeff_nonneg _ _ _
              linarith
            have hqb_ev := qBinom_eval_one_le (3 * j + 1) j
            nlinarith [show (0 : ℤ) ≤ (2 * j : ℤ) by positivity]
          have hR_eq : ((fHeadMulQNegGo (pack461 ((qFC j).comp (Polynomial.X ^ 3))) j j 0 <<<
              (64 * (3 * j * j + 6 * j))) &&& fHeadMask) = pack461 P_R := by
            rw [fHeadMulQNegGo_eq _ j j 0 hqFC_nn, zero_add]
            have hmod_qn : pack461 ((qFC j).comp (Polynomial.X ^ 3) * cycloQNeg j) % 2 ^ (64 * 461) =
                pack461 ((qFC j).comp (Polynomial.X ^ 3) * cycloQNeg j) := by
              apply Nat.mod_eq_of_lt (packed_lt 64 461 _ fun m _ => ?_)
              have hnn := poly_coeff_mul_nonneg hqFC_nn (cycloQNeg_coeff_nonneg j)
              have h1 := coeff_le_eval_one hnn m
              have h2 : ((qFC j).comp (Polynomial.X ^ 3) * cycloQNeg j).eval 1 = P_R.eval 1 := by
                dsimp only [P_R]; simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
              rw [h2] at h1
              have h3 : (2 * j : ℤ) * 2 ^ (3 * j + 1) ≤ 22 * 2 ^ 34 := by
                have ha : (2 * j : ℤ) ≤ 22 := by omega
                have hb : (2 : ℤ) ^ (3 * j + 1) ≤ 2 ^ 34 := pow_le_pow_right₀ (by norm_num) (by omega)
                nlinarith [show (0 : ℤ) ≤ 2 ^ (3 * j + 1) by positivity]
              norm_num at h3; omega
            change ((pack461 ((qFC j).comp (Polynomial.X ^ 3) * cycloQNeg j) % 2 ^ (64 * 461)) <<<
                (64 * (3 * j * j + 6 * j))) &&& fHeadMask = pack461 P_R
            rw [hmod_qn, show 3 * j * j + 6 * j = 3 * j ^ 2 + 6 * j by ring]
            unfold fHeadMask; rw [land_pow_two_sub_one, pack461_X_pow_mul_mod]
            have hrew : Polynomial.X ^ (3 * j ^ 2 + 6 * j) * ((qFC j).comp (Polynomial.X ^ 3) * cycloQNeg j) = P_R := by
              dsimp only [P_R]; ring
            rw [hrew]
            exact Nat.mod_eq_of_lt (packed_lt 64 461 _ fun m _ => by
              have h1 := coeff_le_eval_one hPR_nn m
              have h3 : (2 * j : ℤ) * 2 ^ (3 * j + 1) ≤ 22 * 2 ^ 34 := by
                have ha : (2 * j : ℤ) ≤ 22 := by omega
                have hb : (2 : ℤ) ^ (3 * j + 1) ≤ 2 ^ 34 := pow_le_pow_right₀ (by norm_num) (by omega)
                nlinarith [show (0 : ℤ) ≤ 2 ^ (3 * j + 1) by positivity]
              norm_num at h3; omega)
          rw [hA, hB, hC_eq, hqfc_pack, hR_eq] at hok_true
          have hf_eq : fHeadWeight j * pack461 (polyLHead j) =
              ∑ m ∈ Finset.range 461, (fHeadWeight j * ((polyLHead j).coeff m).toNat) * 2 ^ (64 * m) := by
            unfold pack461; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ => by ring
          have hg_eq : 1000 * pack461 P_R =
              ∑ m ∈ Finset.range 461, (1000 * (P_R.coeff m).toNat) * 2 ^ (64 * m) := by
            unfold pack461; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ => by ring
          rw [hf_eq, hg_eq] at hok_true
          have hge := swar461_ge_of_bias
            (fun m => fHeadWeight j * ((polyLHead j).coeff m).toNat)
            (fun m => 1000 * (P_R.coeff m).toNat)
            (fun m _ => by
              have h1 := coeff_le_eval_one (polyLHead_coeff_nonneg j) m
              rw [polyLHead_eval_one] at h1
              have h2 : fHeadWeight j * 3 ^ (3 * j) < 2 ^ 63 := by
                have hj11 : j ≤ 11 := by omega
                interval_cases j <;> simp [fHeadWeight] <;> norm_num
              have hle : ((polyLHead j).coeff m).toNat ≤ 3 ^ (3 * j) := by
                have hcast : ((polyLHead j).coeff m).toNat ≤ ((3 : ℤ) ^ (3 * j)).toNat :=
                  Int.toNat_le_toNat h1
                have h3eq : ((3 : ℤ) ^ (3 * j)).toNat = 3 ^ (3 * j) := by
                  rw [show (3 : ℤ) ^ (3 * j) = ((3 ^ (3 * j) : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast]
                rwa [h3eq] at hcast
              exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hle) h2)
            (fun m _ => by
              have h1 := coeff_le_eval_one hPR_nn m
              have h3 : (2 * j : ℤ) * 2 ^ (3 * j + 1) ≤ 22 * 2 ^ 34 := by
                have ha : (2 * j : ℤ) ≤ 22 := by omega
                have hb : (2 : ℤ) ^ (3 * j + 1) ≤ 2 ^ 34 := pow_le_pow_right₀ (by norm_num) (by omega)
                nlinarith [show (0 : ℤ) ≤ 2 ^ (3 * j + 1) by positivity]
              have hnn := hPR_nn m
              norm_num at h3; omega)
            hok_true k hk
          have hnnL := polyLHead_coeff_nonneg j k
          have hnnR := hPR_nn k
          have hge_z : (1000 * (P_R.coeff k).toNat : ℤ) ≤ (fHeadWeight j * ((polyLHead j).coeff k).toNat : ℤ) := by
            exact_mod_cast hge
          push_cast at hge_z
          rw [Int.toNat_of_nonneg hnnL, Int.toNat_of_nonneg hnnR] at hge_z
          exact hge_z
        · exact hih j' (by omega) (by omega) k hk

private lemma polyF_head_nonneg_500 {n k : ℕ} (hn : 501 ≤ n) (hk : k ≤ 460) :
    0 ≤ (polyF n).coeff k := by
  have hcheck := checkFHeadGo_sound 12 0 (by omega) (by
    have hL0 : polyLHead 0 = 1 := by
      unfold polyLHead; have : Finset.Icc 2 1 = ∅ := by ext x; simp
      rw [this, Finset.prod_empty]
    have hp0 : pack461 (polyLHead 0) = 1 := by
      rw [hL0]; unfold pack461; rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi; simp [Polynomial.coeff_one, hi]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    simpa [checkFHead461, hp0] using checkFHead461_ok)
  unfold polyF
  have hsub_12 : Finset.range 12 ⊆ Finset.range ((n - 1) / 3 + 1) := Finset.range_mono (by omega)
  have htrim : (∑ j ∈ Finset.range ((n - 1) / 3 + 1), polyF_j n j).coeff k =
      (∑ j ∈ Finset.range 12, polyF_j n j).coeff k := by
    simp only [Polynomial.finsetSum_coeff]
    symm
    apply Finset.sum_subset hsub_12
    intro j hj1 hj2; simp only [Finset.mem_range] at hj1 hj2
    have hzero : PolyModEq 461 (polyF_j n j) 0 := by
      unfold polyF_j
      split_ifs with heq hlt
      · have hj166 : 166 ≤ j := by omega
        have hsq : 463 ≤ 3 * j ^ 2 := by nlinarith
        exact polyModEq_X_pow_mul_zero (by omega) _
      · unfold polyE_j
        rw [if_neg heq, if_pos hlt]
        split_ifs
        · rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← pow_add]
          rw [mul_assoc, mul_assoc, mul_assoc]
          exact polyModEq_X_pow_mul_zero (by nlinarith) _
        · rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← pow_add]
          rw [mul_assoc, mul_assoc, mul_assoc]
          exact polyModEq_X_pow_mul_zero (by nlinarith) _
      · exact PolyModEq.refl 461 0
    rw [hzero k (by omega), Polynomial.coeff_zero]
  rw [htrim, Finset.sum_range_succ']
  simp only [Polynomial.coeff_add, Polynomial.finsetSum_coeff]
  rw [polyF_j_zero n (by omega)]
  have hP0_nn : ∀ m, 0 ≤ (polyP0 n).coeff m :=
    poly_coeff_prod_nonneg _ _ fun i _ => poly_coeff_cyclo3_nonneg i
  suffices h1000 : 0 ≤ 1000 * ((polyP0 n).coeff k + ∑ j ∈ Finset.Icc 1 11, (polyF_j n j).coeff k) by
    have hbij : ∑ x ∈ Finset.range 11, (polyF_j n (x + 1)).coeff k =
        ∑ j ∈ Finset.Icc 1 11, (polyF_j n j).coeff k := by
      apply Finset.sum_bij (fun x _ => x + 1)
      · intro x hx; simp only [Finset.mem_range, Finset.mem_Icc] at hx ⊢; omega
      · intro a _ b _ h; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj; exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hbij]; linarith
  have hterm_ge : ∀ j ∈ Finset.Icc 1 11,
      -(fHeadWeight j : ℤ) * (polyP0 n).coeff k ≤ 1000 * (polyF_j n j).coeff k := by
    intro j hj; simp only [Finset.mem_Icc] at hj
    set T : Polynomial ℤ := ∏ m ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1),
      (1 + (Polynomial.X : Polynomial ℤ) ^ m + Polynomial.X ^ (2 * m))
    have hT_nn : ∀ m, 0 ≤ T.coeff m := poly_coeff_prod_nonneg _ _ fun i _ => poly_coeff_cyclo3_nonneg i
    have hP0_mod : PolyModEq 461 (polyP0 n) (polyLHead j * T) := by
      unfold polyP0 polyLHead
      have hsp1 : Finset.Icc 2 (n - 1) =
          (Finset.Icc 2 (3 * j + 1) ∪ Finset.Icc (3 * j + 2) (n - 3 * j - 1)) ∪ Finset.Icc (n - 3 * j) (n - 1) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hd1 : Disjoint (Finset.Icc 2 (3 * j + 1)) (Finset.Icc (3 * j + 2) (n - 3 * j - 1)) := by
        rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      have hd2 : Disjoint (Finset.Icc 2 (3 * j + 1) ∪ Finset.Icc (3 * j + 2) (n - 3 * j - 1))
          (Finset.Icc (n - 3 * j) (n - 1)) := by
        rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_union, Finset.mem_Icc] at h1 h2; omega
      rw [hsp1, Finset.prod_union hd2, Finset.prod_union hd1]
      have htop1 : PolyModEq 461 (∏ m ∈ Finset.Icc (n - 3 * j) (n - 1),
          (1 + (Polynomial.X : Polynomial ℤ) ^ m + Polynomial.X ^ (2 * m))) 1 := by
        have h1 : (1 : Polynomial ℤ) = ∏ _m ∈ Finset.Icc (n - 3 * j) (n - 1), (1 : Polynomial ℤ) := by simp
        conv_rhs => rw [h1]
        exact PolyModEq.prod _ _ _ fun m hm => by
          intro d hd; simp only [Finset.mem_Icc] at hm
          simp [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow,
            show d ≠ m by omega, show d ≠ 2 * m by omega]
      simpa only [mul_one] using (PolyModEq.refl 461 _).mul htop1
    have hFj_mod : PolyModEq 461 (polyF_j n j)
        ((Polynomial.X ^ (3 * j ^ 2 + 6 * j) * (qFC j).comp (Polynomial.X ^ 3) * cycloQPos j -
          Polynomial.X ^ (3 * j ^ 2 + 6 * j) * (qFC j).comp (Polynomial.X ^ 3) * cycloQNeg j) * T) := by
      unfold polyF_j polyE_j
      rw [if_neg (by omega : 3 * j + 1 ≠ n), if_pos (by omega : 3 * j + 1 < n),
          if_neg (by omega : 3 * j + 1 ≠ n), if_pos (by omega : 3 * j + 1 < n),
          if_pos (by omega : 6 * j + 2 ≤ n)]
      have htail : PolyModEq 461 (∏ m ∈ Finset.Icc (n - 3 * j) (n - j - 1),
          (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * m))) 1 := by
        have h1 : (1 : Polynomial ℤ) = ∏ _m ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 : Polynomial ℤ) := by simp
        conv_rhs => rw [h1]
        exact PolyModEq.prod _ _ _ fun m hm => polyModEq_one_sub_X_pow (by simp only [Finset.mem_Icc] at hm; omega)
      have hrew : Polynomial.X ^ (3 * j) *
          (Polynomial.X ^ (3 * j ^ 2 + 3 * j) * T * (qFC j).comp (Polynomial.X ^ 3) * cycloQ j *
            ∏ m ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * m))) =
          ((Polynomial.X ^ (3 * j ^ 2 + 6 * j) * (qFC j).comp (Polynomial.X ^ 3) * cycloQPos j -
            Polynomial.X ^ (3 * j ^ 2 + 6 * j) * (qFC j).comp (Polynomial.X ^ 3) * cycloQNeg j) * T) *
            ∏ m ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * m)) := by
        rw [cycloQ_eq_sub j, show 3 * j ^ 2 + 6 * j = 3 * j + (3 * j ^ 2 + 3 * j) by ring, pow_add]; ring
      rw [hrew]
      simpa only [mul_one] using (PolyModEq.refl 461 _).mul htail
    rw [hP0_mod k (by omega), hFj_mod k (by omega), sub_mul, Polynomial.coeff_sub]
    have hpos_nn : 0 ≤ (Polynomial.X ^ (3 * j ^ 2 + 6 * j) * (qFC j).comp (Polynomial.X ^ 3) * cycloQPos j * T).coeff k :=
      poly_coeff_mul_nonneg (poly_coeff_mul_nonneg
        (poly_coeff_mul_nonneg (poly_coeff_X_pow_nonneg _) (poly_coeff_comp_X_pow_nonneg (qFC_coeff_nonneg_of_le_20 (by omega)) 3))
        (cycloQPos_coeff_nonneg j)) hT_nn k
    have hmul_le : 1000 * (Polynomial.X ^ (3 * j ^ 2 + 6 * j) * (qFC j).comp (Polynomial.X ^ 3) * cycloQNeg j * T).coeff k ≤
        (fHeadWeight j : ℤ) * (polyLHead j * T).coeff k := by
      rw [Polynomial.coeff_mul, Polynomial.coeff_mul, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum; intro x hx
      have hx1 : x.1 < 461 := by
        have hxsum : x.1 + x.2 = k := by simpa using hx
        omega
      have h1 := hcheck j (by omega) (by omega) x.1 hx1
      have h2 := hT_nn x.2
      nlinarith only [h1, h2]
    linarith
  have hsum_ge := Finset.sum_le_sum hterm_ge
  rw [← Finset.sum_mul, ← Finset.mul_sum] at hsum_ge
  have hw_sum : (∑ j ∈ Finset.Icc 1 11, -(fHeadWeight j : ℤ)) = -965 := by
    have hI : Finset.Icc 1 11 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} := by decide
    rw [hI]; simp [fHeadWeight]
  rw [hw_sum] at hsum_ge
  have hP0k := hP0_nn k
  linarith

-- Saddle radius existence for `460 ≤ m < (n^2 - n - 2) / 2`

private lemma fSaddle_r0_le_459 {n : ℕ} (hn : 101 ≤ n) :
    fSaddle n (95183 / 100000 : ℝ) ≤ 459 := by
  set r0 : ℝ := 95183 / 100000
  have hr0_pos : 0 ≤ r0 := by norm_num
  have hr0_lt : r0 < 1 := by norm_num
  have hh_le : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → hFn x ≤ x + x ^ 2 - (3 / 2 : ℝ) * x ^ 3 + (1 / 2 : ℝ) * x ^ 4 := by
    intro x hx0 hx1
    unfold hFn
    rw [div_le_iff₀ (one_add_x_add_sq_pos hx0)]
    have hid : (x + x ^ 2 - (3 / 2 : ℝ) * x ^ 3 + (1 / 2 : ℝ) * x ^ 4) * (1 + x + x ^ 2) - (x + 2 * x ^ 2) =
        (1 / 2 : ℝ) * x ^ 3 * (1 - x) * (1 + x - x ^ 2) := by ring
    have hnn : 0 ≤ (1 / 2 : ℝ) * x ^ 3 * (1 - x) * (1 + x - x ^ 2) := by
      have h1 : 0 ≤ 1 - x := by linarith
      have h2 : 0 ≤ 1 + x - x ^ 2 := by nlinarith
      positivity
    linarith
  have hsum_eq : ∀ (a : ℝ) (M : ℕ), (∑ k ∈ Finset.range M, (k : ℝ) * a ^ k) * (1 - a) ^ 2 =
      a * (1 - a ^ M) - (M : ℝ) * a ^ M * (1 - a) := by
    intro a M
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, add_mul, ih]; push_cast; rw [pow_succ]; ring
  have hIcc_eq : ∀ (a : ℝ), ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * a ^ k =
      (∑ k ∈ Finset.range n, (k : ℝ) * a ^ k) - a := by
    intro a
    have hsp : Finset.range n = insert 0 (insert 1 (Finset.Icc 2 (n - 1))) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsp, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; simp
  have hpos_ub : ∀ a : ℝ, 0 ≤ a → a < 1 →
      ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * a ^ k ≤ a / (1 - a) ^ 2 - a := by
    intro a ha0 ha1
    rw [hIcc_eq a]
    linarith [sum_k_mul_pow_le ha0 ha1 n]
  have hneg_lb : (r0 ^ 3) / (1 - r0 ^ 3) ^ 2 - r0 ^ 3 - 1 / 1000 ≤
      ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * (r0 ^ 3) ^ k := by
    set a : ℝ := r0 ^ 3
    have ha_le : a ≤ 87 / 100 := by dsimp only [a, r0]; norm_num
    have ha0 : 0 ≤ a := by positivity
    have h1a : 0 < 1 - a := by dsimp only [a, r0]; norm_num
    have h_eq : ∑ k ∈ Finset.range n, (k : ℝ) * a ^ k =
        a / (1 - a) ^ 2 - (a ^ (n + 1) + (n : ℝ) * a ^ n * (1 - a)) / (1 - a) ^ 2 := by
      have h1 := hsum_eq a n
      have hne : (1 - a) ^ 2 ≠ 0 := (pow_pos h1a 2).ne'
      rw [← sub_div, eq_div_iff hne]
      have : a * (1 - a ^ n) - (n : ℝ) * a ^ n * (1 - a) =
          a - (a ^ (n + 1) + (n : ℝ) * a ^ n * (1 - a)) := by rw [pow_succ]; ring
      linarith only [h1, this]
    have htail : a ^ (n + 1) + (n : ℝ) * a ^ n * (1 - a) ≤ (1 / 1000 : ℝ) * (1 - a) ^ 2 := by
      have hmono : ∀ t : ℕ, 101 ≤ t → ((t + 1 : ℕ) : ℝ) * (87 / 100 : ℝ) ^ t ≤ 102 * (87 / 100 : ℝ) ^ 101 := by
        intro t ht
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
        clear ht
        induction d with
        | zero => norm_num
        | succ d ih =>
          rw [show 101 + (d + 1) = (101 + d) + 1 by omega, pow_succ]
          have h1 : ((101 + d + 1 + 1 : ℕ) : ℝ) * (87 / 100 : ℝ) ≤ ((101 + d + 1 : ℕ) : ℝ) := by
            push_cast; linarith
          calc ((101 + d + 1 + 1 : ℕ) : ℝ) * ((87 / 100 : ℝ) ^ (101 + d) * (87 / 100 : ℝ))
              = (((101 + d + 1 + 1 : ℕ) : ℝ) * (87 / 100 : ℝ)) * (87 / 100 : ℝ) ^ (101 + d) := by ring
            _ ≤ ((101 + d + 1 : ℕ) : ℝ) * (87 / 100 : ℝ) ^ (101 + d) := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ ≤ 102 * (87 / 100 : ℝ) ^ 101 := ih
      have h1 : a ^ (n + 1) + (n : ℝ) * a ^ n * (1 - a) ≤ (15 / 100 : ℝ) * (((n + 1 : ℕ) : ℝ) * a ^ n) := by
        have hlt1 : a ^ (n + 1) ≤ a ^ n := pow_le_pow_of_le_one ha0 (by dsimp only [a, r0]; norm_num) (by omega)
        have h1m : 1 - a ≤ 14 / 100 := by dsimp only [a, r0]; norm_num
        have hn_r : (101 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have han_nn : 0 ≤ a ^ n := pow_nonneg ha0 n
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) * a ^ n := by positivity
        have h_term1 : (n : ℝ) * a ^ n * (1 - a) ≤ (14 / 100 : ℝ) * ((n : ℝ) * a ^ n) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right h1m hn_nn
        have h_term2 : a ^ n ≤ (1 / 100 : ℝ) * ((n : ℝ) * a ^ n) := by
          have h100 : (100 : ℝ) * a ^ n ≤ (n : ℝ) * a ^ n :=
            mul_le_mul_of_nonneg_right (by linarith only [hn_r]) han_nn
          have hm := mul_le_mul_of_nonneg_left h100 (by norm_num : (0 : ℝ) ≤ 1 / 100)
          have hcancel : (1 / 100 : ℝ) * ((100 : ℝ) * a ^ n) = a ^ n := by ring
          rwa [hcancel] at hm
        calc a ^ (n + 1) + (n : ℝ) * a ^ n * (1 - a)
            ≤ a ^ n + (14 / 100 : ℝ) * ((n : ℝ) * a ^ n) := add_le_add hlt1 h_term1
          _ ≤ (1 / 100 : ℝ) * ((n : ℝ) * a ^ n) + (14 / 100 : ℝ) * ((n : ℝ) * a ^ n) :=
              add_le_add h_term2 (le_refl _)
          _ = (15 / 100 : ℝ) * ((n : ℝ) * a ^ n) := by ring
          _ ≤ (15 / 100 : ℝ) * ((n : ℝ) * a ^ n) + (15 / 100 : ℝ) * a ^ n :=
              le_add_of_nonneg_right (mul_nonneg (by norm_num) han_nn)
          _ = (15 / 100 : ℝ) * (((n + 1 : ℕ) : ℝ) * a ^ n) := by push_cast; ring
      have h2 : ((n + 1 : ℕ) : ℝ) * a ^ n ≤ 102 * (87 / 100 : ℝ) ^ 101 :=
        le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0 ha_le n) (by positivity)) (hmono n hn)
      have h3 : (15 / 100 : ℝ) * (102 * (87 / 100 : ℝ) ^ 101) ≤ (1 / 1000 : ℝ) * (1 - a) ^ 2 := by
        have h10 : (87 / 100 : ℝ) ^ 10 ≤ 25 / 100 := by norm_num
        have h100 : (87 / 100 : ℝ) ^ 100 ≤ (25 / 100 : ℝ) ^ 10 := by
          rw [show (100 : ℕ) = 10 * 10 by norm_num, pow_mul]
          exact pow_le_pow_left₀ (by positivity) h10 10
        have h101 : (87 / 100 : ℝ) ^ 101 ≤ (25 / 100 : ℝ) ^ 10 * (87 / 100 : ℝ) := by
          rw [pow_succ]; exact mul_le_mul_of_nonneg_right h100 (by norm_num)
        have hnum : (15 / 100 : ℝ) * (102 * ((25 / 100 : ℝ) ^ 10 * (87 / 100 : ℝ))) ≤ (1 / 1000 : ℝ) * (13 / 100 : ℝ) ^ 2 := by norm_num
        have h1a2 : (13 / 100 : ℝ) ^ 2 ≤ (1 - a) ^ 2 := by dsimp only [a, r0]; norm_num
        linarith only [h101, hnum, h1a2]
      linarith only [h1, h2, h3]
    have hdiv : (a ^ (n + 1) + (n : ℝ) * a ^ n * (1 - a)) / (1 - a) ^ 2 ≤ 1 / 1000 :=
      (div_le_iff₀ (pow_pos h1a 2)).mpr htail
    rw [hIcc_eq a, h_eq]; linarith
  unfold fSaddle
  calc ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * hFn (r0 ^ k)
      ≤ ∑ k ∈ Finset.Icc 2 (n - 1),
          ((k : ℝ) * r0 ^ k + (k : ℝ) * (r0 ^ 2) ^ k - (3 / 2 : ℝ) * ((k : ℝ) * (r0 ^ 3) ^ k) +
            (1 / 2 : ℝ) * ((k : ℝ) * (r0 ^ 4) ^ k)) := by
        apply Finset.sum_le_sum; intro k _
        have h1 := hh_le (r0 ^ k) (pow_nonneg hr0_pos k) (pow_le_one₀ hr0_pos hr0_lt.le)
        have h2 : (r0 ^ k) ^ 2 = (r0 ^ 2) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
        have h3 : (r0 ^ k) ^ 3 = (r0 ^ 3) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
        have h4 : (r0 ^ k) ^ 4 = (r0 ^ 4) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
        rw [h2, h3, h4] at h1
        have hm := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
        linarith
    _ = (∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * r0 ^ k) +
        (∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * (r0 ^ 2) ^ k) -
        (3 / 2 : ℝ) * (∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * (r0 ^ 3) ^ k) +
        (1 / 2 : ℝ) * (∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * (r0 ^ 4) ^ k) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ (r0 / (1 - r0) ^ 2 - r0) + (r0 ^ 2 / (1 - r0 ^ 2) ^ 2 - r0 ^ 2) -
        (3 / 2 : ℝ) * (r0 ^ 3 / (1 - r0 ^ 3) ^ 2 - r0 ^ 3 - 1 / 1000) +
        (1 / 2 : ℝ) * (r0 ^ 4 / (1 - r0 ^ 4) ^ 2 - r0 ^ 4) := by
        have hb1 := hpos_ub r0 hr0_pos hr0_lt
        have hb2 := hpos_ub (r0 ^ 2) (by positivity) (by dsimp only [r0]; norm_num)
        have hb4 := hpos_ub (r0 ^ 4) (by positivity) (by dsimp only [r0]; norm_num)
        linarith
    _ ≤ 459 := by dsimp only [r0]; norm_num

private lemma exists_saddle_radius_460 {n m : ℕ} (hn : 101 ≤ n) (hm_lo : 460 ≤ m)
    (hm_hi : m < (n ^ 2 - n - 2) / 2) :
    ∃ r : ℝ, (95183 / 100000 : ℝ) ≤ r ∧ r < 1 ∧ fSaddle n r = m := by
  have hcont : ContinuousOn (fSaddle n) (Set.Icc (95183 / 100000 : ℝ) 1) :=
    (fSaddle_continuousOn n).mono (Set.Icc_subset_Icc_left (by norm_num))
  have hlo : fSaddle n (95183 / 100000 : ℝ) ≤ (m : ℝ) :=
    le_trans (fSaddle_r0_le_459 hn) (by exact_mod_cast (by omega : 459 ≤ m))
  have hhi : (m : ℝ) ≤ fSaddle n 1 := by
    rw [fSaddle_one (by omega)]; exact_mod_cast hm_hi.le
  obtain ⟨r, hr_mem, hfr⟩ := intermediate_value_Icc (by norm_num : (95183 / 100000 : ℝ) ≤ 1) hcont ⟨hlo, hhi⟩
  have hr1 : r < 1 := by
    rcases eq_or_lt_of_le hr_mem.2 with rfl | hlt
    · rw [fSaddle_one (by omega)] at hfr
      have : m = (n ^ 2 - n - 2) / 2 := by exact_mod_cast hfr.symm
      omega
    · exact hlt
  exact ⟨r, hr_mem.1, hr1, hfr⟩

-- Connecting `H1..H4` to strict positivity of the Fourier saddle integrals for `polyD, polyE, polyF`

private lemma norm_polyD_j_tail_le {n j : ℕ} {r θ : ℝ} (hle : 6 * j + 2 ≤ n) (hr0 : 0 < r) (_hr1 : r < 1) :
    let q : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    ‖Polynomial.aeval q (polyD_j n j)‖ ≤
      tildeD n j r * ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1),
        (‖(1 : ℂ) + q ^ k + q ^ (2 * k)‖ / (1 + r ^ k + r ^ (2 * k))) := by
  intro q
  have hq : ‖q‖ = r := by
    dsimp only [q]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  unfold polyD_j tildeD
  rw [if_pos (by omega : 3 * j + 1 < n), if_pos hle, if_pos (by omega : 3 * j + 1 < n), if_pos hle]
  simp only [map_mul, map_pow, map_prod, map_add, map_sub, map_one, Polynomial.aeval_X,
    norm_mul, norm_pow, norm_prod, hq]
  have hqb : ‖Polynomial.aeval q ((qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3))‖ ≤
      Polynomial.aeval (r ^ 3) (qBinom (3 * j + 1) j) := by
    rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X]
    have h1 := norm_aeval_poly_le_of_nonneg (qBinom (3 * j + 1) j) (qBinom_coeff_nonneg _ _) (q ^ 3)
    rwa [norm_pow, hq] at h1
  have htail : ∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), ‖(1 : ℂ) - q ^ (3 * k)‖ ≤
      ∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k)) := by
    apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    intro k _; calc ‖(1 : ℂ) - q ^ (3 * k)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (3 * k)‖ := norm_sub_le _ _
      _ = 1 + r ^ (3 * k) := by rw [norm_one, norm_pow, hq]
  have hprod_eq : (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k))) *
      (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (‖(1 : ℂ) + q ^ k + q ^ (2 * k)‖ / (1 + r ^ k + r ^ (2 * k)))) =
      ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), ‖(1 : ℂ) + q ^ k + q ^ (2 * k)‖ := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro k _
    have hpos : (0 : ℝ) < 1 + r ^ k + r ^ (2 * k) := by positivity
    rw [mul_div_cancel₀ _ hpos.ne']
  have hcomb : ‖Polynomial.aeval q ((qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3))‖ *
      (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), ‖(1 : ℂ) - q ^ (3 * k)‖) ≤
      Polynomial.aeval (r ^ 3) (qBinom (3 * j + 1) j) *
      (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k))) :=
    mul_le_mul hqb htail (Finset.prod_nonneg fun _ _ => norm_nonneg _) (le_trans (norm_nonneg _) hqb)
  calc r ^ (3 * j ^ 2 + 3 * j) * (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), ‖(1 : ℂ) + q ^ k + q ^ (2 * k)‖) *
          ‖Polynomial.aeval q ((qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3))‖ *
          (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), ‖(1 : ℂ) - q ^ (3 * k)‖)
      = (r ^ (3 * j ^ 2 + 3 * j) * ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), ‖(1 : ℂ) + q ^ k + q ^ (2 * k)‖) *
          (‖Polynomial.aeval q ((qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3))‖ *
            ∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), ‖(1 : ℂ) - q ^ (3 * k)‖) := by ring
    _ ≤ (r ^ (3 * j ^ 2 + 3 * j) * ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), ‖(1 : ℂ) + q ^ k + q ^ (2 * k)‖) *
          (Polynomial.aeval (r ^ 3) (qBinom (3 * j + 1) j) *
            ∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k))) :=
          mul_le_mul_of_nonneg_left hcomb
            (mul_nonneg (pow_nonneg hr0.le _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    _ = _ := by rw [← hprod_eq]; ring

private lemma norm_polyE_j_tail_le {n j : ℕ} {r θ : ℝ} (hj : j ≤ 20) (hle : 6 * j + 2 ≤ n)
    (hr0 : 0 < r) (hr1 : r < 1) :
    let q : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    ‖Polynomial.aeval q (polyE_j n j)‖ ≤
      tildeE n j r * ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1),
        (‖(1 : ℂ) + q ^ k + q ^ (2 * k)‖ / (1 + r ^ k + r ^ (2 * k))) := by
  intro q
  have hq : ‖q‖ = r := by
    dsimp only [q]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  unfold polyE_j tildeE
  rw [if_neg (by omega : 3 * j + 1 ≠ n), if_pos (by omega : 3 * j + 1 < n), if_pos hle,
      if_neg (by omega : 3 * j + 1 ≠ n), if_pos (by omega : 3 * j + 1 < n), if_pos hle]
  simp only [map_mul, map_pow, map_prod, map_add, map_sub, map_one, Polynomial.aeval_X,
    norm_mul, norm_pow, norm_prod, hq]
  have hqfc : ‖Polynomial.aeval q ((qFC j).comp (Polynomial.X ^ 3))‖ ≤ Polynomial.aeval (r ^ 3) (qFC j) := by
    have h1 := norm_qFC_comp_le_of_le_20 hj q
    rw [hq] at h1
    rwa [← show Polynomial.aeval r ((qFC j).comp (Polynomial.X ^ 3)) = Polynomial.aeval (r ^ 3) (qFC j) by
      rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X]]
  have hcyc : ‖Polynomial.aeval q (cycloQ j)‖ ≤ (1 - r ^ (6 * j + 1)) / (1 - r) := by
    have h1 := norm_cycloQ_le j q (by rwa [hq])
    rwa [hq] at h1
  have htail : ∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), ‖(1 : ℂ) - q ^ (3 * k)‖ ≤
      ∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k)) := by
    apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    intro k _; calc ‖(1 : ℂ) - q ^ (3 * k)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (3 * k)‖ := norm_sub_le _ _
      _ = 1 + r ^ (3 * k) := by rw [norm_one, norm_pow, hq]
  have hprod_eq : (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k))) *
      (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (‖(1 : ℂ) + q ^ k + q ^ (2 * k)‖ / (1 + r ^ k + r ^ (2 * k)))) =
      ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), ‖(1 : ℂ) + q ^ k + q ^ (2 * k)‖ := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro k _
    have hpos : (0 : ℝ) < 1 + r ^ k + r ^ (2 * k) := by positivity
    rw [mul_div_cancel₀ _ hpos.ne']
  have hcomb1 := mul_le_mul hqfc hcyc (norm_nonneg _) (le_trans (norm_nonneg _) hqfc)
  have hcomb2 := mul_le_mul hcomb1 htail (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (mul_nonneg (le_trans (norm_nonneg _) hqfc) (le_trans (norm_nonneg _) hcyc))
  calc r ^ (3 * j ^ 2 + 3 * j) * (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), ‖(1 : ℂ) + q ^ k + q ^ (2 * k)‖) *
          ‖Polynomial.aeval q ((qFC j).comp (Polynomial.X ^ 3))‖ * ‖Polynomial.aeval q (cycloQ j)‖ *
          (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), ‖(1 : ℂ) - q ^ (3 * k)‖)
      = (r ^ (3 * j ^ 2 + 3 * j) * ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), ‖(1 : ℂ) + q ^ k + q ^ (2 * k)‖) *
          ((‖Polynomial.aeval q ((qFC j).comp (Polynomial.X ^ 3))‖ * ‖Polynomial.aeval q (cycloQ j)‖) *
            ∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), ‖(1 : ℂ) - q ^ (3 * k)‖) := by ring
    _ ≤ (r ^ (3 * j ^ 2 + 3 * j) * ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), ‖(1 : ℂ) + q ^ k + q ^ (2 * k)‖) *
          ((Polynomial.aeval (r ^ 3) (qFC j) * ((1 - r ^ (6 * j + 1)) / (1 - r))) *
            ∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k))) :=
          mul_le_mul_of_nonneg_left hcomb2
            (mul_nonneg (pow_nonneg hr0.le _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    _ = _ := by rw [← hprod_eq]; ring

private lemma norm_cyclo3_neg_angle (r θ : ℝ) (k : ℕ) :
    ‖(1 : ℂ) + ((r : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) ^ k +
      ((r : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) ^ (2 * k)‖ =
    ‖(1 : ℂ) + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k +
      ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (2 * k)‖ := by
  have hconj : starRingEnd ℂ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      (r : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1; congr 1; push_cast; ring
  have h1 : (1 : ℂ) + ((r : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) ^ k +
      ((r : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) ^ (2 * k) =
      starRingEnd ℂ ((1 : ℂ) + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k +
        ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (2 * k)) := by
    simp only [map_add, map_one, map_pow, hconj]
  rw [h1, Complex.norm_conj]

private lemma gSaddle_pos {n : ℕ} {r : ℝ} (hn : 101 ≤ n) (hr : 0 < r) : 0 < gSaddle n r := by
  unfold gSaddle
  apply Finset.sum_pos
  · intro k hk
    have hk2 : 0 < (k : ℝ) := by simp only [Finset.mem_Icc] at hk; exact_mod_cast (by omega : 0 < k)
    unfold wFn; positivity
  · exact ⟨2, Finset.mem_Icc.mpr ⟨le_refl 2, by omega⟩⟩

private lemma saddle_e3_bounds (h3 : H3)
    {n : ℕ} {r : ℝ} (hn1 : 101 ≤ n) (hn2 : n ≤ 7000)
    (hr0 : (95183 / 100000 : ℝ) ≤ r) (hr1 : r < 1) :
    let L : ℝ := LSaddle n r
    let g := gSaddle n r
    let P0r := Polynomial.aeval r (polyP0 n)
    let J0 : ℕ := if L ≤ 26 then 6 else if L ≤ 54 then 7 else if L ≤ 120 then 8 else if L ≤ 400 then 10 else if L ≤ 1500 then 11 else 13
    (∑ j ∈ Finset.Icc (J0 + 1) ((n - 1) / 3),
      ∫ θ in (-Real.pi)..Real.pi, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyD_j n j)‖) ≤
      (15 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) ∧
    (∑ j ∈ Finset.Icc (J0 + 1) ((n - 1) / 3),
      ∫ θ in (-Real.pi)..Real.pi, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyE_j n j)‖) ≤
      (40 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) ∧
    (∑ j ∈ Finset.Icc (J0 + 1) ((n - 1) / 3),
      ∫ θ in (-Real.pi)..Real.pi, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyF_j n j)‖) ≤
      (40 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) := by
  intro L g P0r J0
  have hrpos : 0 < r := by linarith
  have hg_pos : 0 < g := gSaddle_pos hn1 hrpos
  have hP0_nn : 0 ≤ P0r := by
    dsimp only [P0r]; unfold polyP0; simp only [map_prod, map_add, map_one, map_pow, Polynomial.aeval_X]
    exact Finset.prod_nonneg fun _ _ => by positivity
  have hJ0_le : J0 ≤ 13 := by dsimp only [J0]; split_ifs <;> omega
  have hH3 := h3 n r hn1 hn2 hr0 hr1
  have hP0_eq : Polynomial.aeval r (polyP0 n) = ∏ k ∈ Finset.Icc 2 (n - 1), (1 + r ^ k + r ^ (2 * k)) := by
    unfold polyP0; simp only [map_prod, map_add, map_one, map_pow, Polynomial.aeval_X]
  have hreg_r : ∀ k : ℕ, k ≠ 0 → 1 - (r ^ 3) ^ k ≠ 0 := fun k hk => by
    linarith [pow_lt_one₀ (pow_nonneg hrpos.le 3) (pow_lt_one₀ hrpos.le hr1 (by omega)) hk]
  have htD1_eq : ∀ j : ℕ, 6 * j + 2 ≤ n → tildeD n j r =
      r ^ (3 * j ^ 2 + 3 * j) * (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k))) *
      (qfac r 3 (3 * j + 1) / (qfac r 3 j * qfac r 3 (2 * j + 1))) *
      (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k))) := by
    intro j hle; unfold tildeD; rw [if_pos (by omega), if_pos hle,
      qBinom_aeval (r ^ 3) hreg_r (by omega), qfac_pow_eq, qfac_pow_eq, qfac_pow_eq,
      show 3 * j + 1 - j = 2 * j + 1 by omega]
  have htD2_eq : ∀ j : ℕ, 3 * j + 1 < n → ¬(6 * j + 2 ≤ n) → tildeD n j r =
      r ^ (3 * j ^ 2 + 3 * j) *
      (qfac r 3 ((n - 1) / 3 + j + 1) / (qfac r 3 (2 * j + 1) * qfac r 3 ((n - 1) / 3 - j))) *
      (∏ k ∈ Finset.Icc ((n - 1) / 3 + j + 2) (n - j - 1), (1 + r ^ (3 * k))) *
      (∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j + 1)).filter (fun k => ¬3 ∣ k), (1 + r ^ k)) := by
    intro j hlt hgt; unfold tildeD; rw [if_pos hlt, if_neg hgt]; dsimp only
    rw [qBinom_aeval (r ^ 3) hreg_r (by omega), qfac_pow_eq, qfac_pow_eq, qfac_pow_eq,
      show (n - 1) / 3 + j + 1 - (2 * j + 1) = (n - 1) / 3 - j by omega]
  have hcont_norm : ∀ P : Polynomial ℤ, Continuous fun θ : ℝ =>
      ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P‖ := fun P =>
    continuous_norm.comp ((Polynomial.continuous_aeval P).comp
      (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))))
  have hsp_j : Finset.Icc (J0 + 1) ((n - 1) / 3) =
      Finset.Icc (J0 + 1) ((n - 2) / 6) ∪ Finset.Icc ((n - 2) / 6 + 1) ((n - 1) / 3) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdj_j : Disjoint (Finset.Icc (J0 + 1) ((n - 2) / 6)) (Finset.Icc ((n - 2) / 6 + 1) ((n - 1) / 3)) := by
    rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hc1_D : Real.sqrt (2 * Real.pi * g) * (∑ j ∈ Finset.Icc (J0 + 1) ((n - 2) / 6), tildeD n j r) ≤
      (113 / 10000 : ℝ) * P0r := by
    dsimp only [P0r]; rw [hP0_eq]
    have hcongr : ∑ j ∈ Finset.Icc (J0 + 1) ((n - 2) / 6), tildeD n j r =
        ∑ j ∈ Finset.Icc (J0 + 1) ((n - 2) / 6), _ :=
      Finset.sum_congr rfl fun j hj => htD1_eq j (by simp only [Finset.mem_Icc] at hj; omega)
    rw [hcongr]; exact hH3.1
  have hc2_D : Real.sqrt (2 * Real.pi * g) * (∑ j ∈ Finset.Icc ((n - 2) / 6 + 1) ((n - 1) / 3),
        if 3 * j + 1 < n then tildeD n j r else 0) ≤ (12 / 10000 : ℝ) * P0r := by
    dsimp only [P0r]; rw [hP0_eq]
    have hcongr : ∑ j ∈ Finset.Icc ((n - 2) / 6 + 1) ((n - 1) / 3), (if 3 * j + 1 < n then tildeD n j r else 0) =
        ∑ j ∈ Finset.Icc ((n - 2) / 6 + 1) ((n - 1) / 3),
          if 3 * j + 1 < n then
            r ^ (3 * j ^ 2 + 3 * j) *
            (qfac r 3 ((n - 1) / 3 + j + 1) / (qfac r 3 (2 * j + 1) * qfac r 3 ((n - 1) / 3 - j))) *
            (∏ k ∈ Finset.Icc ((n - 1) / 3 + j + 2) (n - j - 1), (1 + r ^ (3 * k))) *
            (∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j + 1)).filter (fun k => ¬3 ∣ k), (1 + r ^ k))
          else 0 :=
      Finset.sum_congr rfl fun j hj => by
        simp only [Finset.mem_Icc] at hj; split_ifs with hlt
        · exact htD2_eq j hlt (by omega)
        · rfl
    rw [hcongr]; exact hH3.2.1
  have he3_D : (∑ j ∈ Finset.Icc (J0 + 1) ((n - 1) / 3),
        ∫ θ in (-Real.pi)..Real.pi, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyD_j n j)‖) ≤
      (15 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) := by
    have hterm : ∀ j ∈ Finset.Icc (J0 + 1) ((n - 1) / 3),
        ∫ θ in (-Real.pi)..Real.pi, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyD_j n j)‖ ≤
          (2 * Real.pi) * (if 3 * j + 1 < n then tildeD n j r else 0) := by
      intro j _
      have hm := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)
        ((hcont_norm _).intervalIntegrable _ _)
        (intervalIntegrable_const (c := if 3 * j + 1 < n then tildeD n j r else 0)) (fun θ _ => by
          have hq : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
          have h := norm_polyD_j_le n j ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          rw [hq] at h
          show ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyD_j n j)‖ ≤
            if 3 * j + 1 < n then tildeD n j r else 0
          by_cases hlt : 3 * j + 1 < n
          · rw [if_pos hlt]; exact h
          · rw [if_neg hlt]; unfold tildeD at h; rw [if_neg hlt] at h; exact h)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      have h2pi : (Real.pi - -Real.pi) * (if 3 * j + 1 < n then tildeD n j r else 0) =
          2 * Real.pi * (if 3 * j + 1 < n then tildeD n j r else 0) := by ring
      linarith only [hm, h2pi]
    have htot : Real.sqrt (2 * Real.pi * g) * (∑ j ∈ Finset.Icc (J0 + 1) ((n - 1) / 3),
          if 3 * j + 1 < n then tildeD n j r else 0) ≤ (15 / 1000 : ℝ) * P0r := by
      rw [hsp_j, Finset.sum_union hdj_j, mul_add]
      have heq1 : ∑ j ∈ Finset.Icc (J0 + 1) ((n - 2) / 6), (if 3 * j + 1 < n then tildeD n j r else 0) =
          ∑ j ∈ Finset.Icc (J0 + 1) ((n - 2) / 6), tildeD n j r :=
        Finset.sum_congr rfl fun j hj => if_pos (by simp only [Finset.mem_Icc] at hj; omega)
      rw [heq1]; linarith
    calc _ ≤ (2 * Real.pi) * (∑ j ∈ Finset.Icc (J0 + 1) ((n - 1) / 3), if 3 * j + 1 < n then tildeD n j r else 0) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ = (Real.sqrt (2 * Real.pi * g) * (∑ j ∈ Finset.Icc (J0 + 1) ((n - 1) / 3),
            if 3 * j + 1 < n then tildeD n j r else 0)) * Real.sqrt (2 * Real.pi / g) := by
            conv_lhs => rw [two_pi_eq_sqrt_mul hg_pos]
            ring
      _ ≤ (15 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) := mul_le_mul_of_nonneg_right htot (Real.sqrt_nonneg _)
  set ubEF : ℕ → ℝ := fun j =>
    if 3 * j + 1 = n then tildeF n j r
    else if j ≤ 20 ∨ ¬(6 * j + 2 ≤ n) then tildeE n j r
    else ((6 * j + 1 : ℕ) : ℝ) * tildeE n j r
  have hEF_tot : Real.sqrt (2 * Real.pi * g) * (∑ j ∈ Finset.Icc (J0 + 1) ((n - 1) / 3), ubEF j) ≤
      (40 / 1000 : ℝ) * P0r := by
    have hc1_ub : ∑ j ∈ Finset.Icc (J0 + 1) ((n - 2) / 6), ubEF j ≤
        3 * (∑ j ∈ Finset.Icc (J0 + 1) ((n - 2) / 6), tildeD n j r) +
        (∑ j ∈ Finset.Icc 21 ((n - 2) / 6), ((6 * j + 1 : ℕ) : ℝ) * (3 * tildeD n j r)) := by
      have hsp : Finset.Icc (J0 + 1) ((n - 2) / 6) =
          Finset.Icc (J0 + 1) (min 20 ((n - 2) / 6)) ∪ Finset.Icc 21 ((n - 2) / 6) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hd : Disjoint (Finset.Icc (J0 + 1) (min 20 ((n - 2) / 6))) (Finset.Icc 21 ((n - 2) / 6)) := by
        rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      conv_lhs => rw [hsp, Finset.sum_union hd]
      have hlow : ∑ j ∈ Finset.Icc (J0 + 1) (min 20 ((n - 2) / 6)), ubEF j ≤
          3 * ∑ j ∈ Finset.Icc (J0 + 1) ((n - 2) / 6), tildeD n j r := by
        rw [Finset.mul_sum]
        calc _ ≤ ∑ j ∈ Finset.Icc (J0 + 1) (min 20 ((n - 2) / 6)), 3 * tildeD n j r := by
                apply Finset.sum_le_sum; intro j hj; simp only [Finset.mem_Icc] at hj
                dsimp only [ubEF]; rw [if_neg (by omega), if_pos (Or.inl (by omega))]
                exact tildeE_case1_le_three_tildeD (by omega) hrpos hr1
          _ ≤ ∑ j ∈ Finset.Icc (J0 + 1) ((n - 2) / 6), 3 * tildeD n j r := by
                apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (min_le_right _ _))
                intro j hj _; simp only [Finset.mem_Icc] at hj
                have : 0 ≤ tildeD n j r := by
                  unfold tildeD; rw [if_pos (by omega), if_pos (by omega)]
                  have hqb : 0 ≤ Polynomial.aeval (r ^ 3) (qBinom (3 * j + 1) j) := by
                    rw [Polynomial.aeval_eq_sum_range]; simp only [zsmul_eq_mul]
                    exact Finset.sum_nonneg fun i _ =>
                      mul_nonneg (by exact_mod_cast qBinom_coeff_nonneg _ _ i) (pow_nonneg (pow_nonneg hrpos.le 3) i)
                  exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hrpos.le _)
                    (Finset.prod_nonneg fun _ _ => by positivity)) hqb)
                    (Finset.prod_nonneg fun _ _ => by positivity)
                linarith
      have hhi : ∑ j ∈ Finset.Icc 21 ((n - 2) / 6), ubEF j ≤
          ∑ j ∈ Finset.Icc 21 ((n - 2) / 6), ((6 * j + 1 : ℕ) : ℝ) * (3 * tildeD n j r) := by
        apply Finset.sum_le_sum; intro j hj; simp only [Finset.mem_Icc] at hj
        dsimp only [ubEF]; rw [if_neg (by omega), if_neg (by omega)]
        exact mul_le_mul_of_nonneg_left (tildeE_case1_le_three_tildeD (by omega) hrpos hr1) (by positivity)
      linarith
    have hc2_ub : ∑ j ∈ Finset.Icc ((n - 2) / 6 + 1) ((n - 1) / 3), ubEF j ≤
        2 * (∑ j ∈ Finset.Icc ((n - 2) / 6 + 1) ((n - 1) / 3), if 3 * j + 1 < n then tildeD n j r else 0) +
        (if 3 * ((n - 1) / 3) + 1 = n then tildeF n ((n - 1) / 3) r else 0) := by
      rw [Finset.mul_sum]
      have hbord : (if 3 * ((n - 1) / 3) + 1 = n then tildeF n ((n - 1) / 3) r else 0) =
          ∑ j ∈ Finset.Icc ((n - 2) / 6 + 1) ((n - 1) / 3), if 3 * j + 1 = n then tildeF n j r else 0 := by
        symm; rw [Finset.sum_eq_single ((n - 1) / 3)]
        · intro j hj hne; simp only [Finset.mem_Icc] at hj; rw [if_neg (by omega)]
        · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩) hnot
      rw [hbord, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro j hj; simp only [Finset.mem_Icc] at hj
      dsimp only [ubEF]
      by_cases heq : 3 * j + 1 = n
      · rw [if_pos heq, if_neg (by omega : ¬(3 * j + 1 < n)), if_pos heq]; linarith
      · rw [if_neg heq, if_pos (Or.inr (by omega)), if_pos (by omega : 3 * j + 1 < n), if_neg heq, add_zero]
        exact tildeE_case2_le_two_tildeD (by omega) (by omega) hrpos.le hr1.le
    have hhi_bnd : Real.sqrt (2 * Real.pi * g) *
        (∑ j ∈ Finset.Icc 21 ((n - 2) / 6), ((6 * j + 1 : ℕ) : ℝ) * (3 * tildeD n j r)) ≤ (14 / 10000 : ℝ) * P0r := by
      dsimp only [P0r]; rw [hP0_eq]
      have hcongr : ∑ j ∈ Finset.Icc 21 ((n - 2) / 6), ((6 * j + 1 : ℕ) : ℝ) * (3 * tildeD n j r) =
          ∑ j ∈ Finset.Icc 21 ((n - 2) / 6), _ :=
        Finset.sum_congr rfl fun j hj =>
          congrArg (fun x => ((6 * j + 1 : ℕ) : ℝ) * (3 * x)) (htD1_eq j (by simp only [Finset.mem_Icc] at hj; omega))
      rw [hcongr]; exact hH3.2.2.1
    have hbord_bnd : Real.sqrt (2 * Real.pi * g) *
        (if 3 * ((n - 1) / 3) + 1 = n then tildeF n ((n - 1) / 3) r else 0) ≤ (1 / 10000 : ℝ) * P0r := by
      have hsq : Real.sqrt (2 * Real.pi * g) ≤ 692100 := by
        refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
        have hn_r : (n : ℝ) ≤ 7000 := by exact_mod_cast hn2
        have hn3 : (n : ℝ) ^ 3 ≤ 7000 ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg n) hn_r 3
        have hg1 : g ≤ (2 / 9 : ℝ) * 7000 ^ 3 := by linarith [gSaddle_le_n3 (n := n) hrpos.le]
        nlinarith only [Real.pi_lt_d4, Real.pi_pos, hg1]
      split_ifs with heq
      · have h1 := tildeF_borderline_le heq (by omega) hrpos hr1.le
        have h2 : 2 * (2 / 9 : ℝ) ^ ((n - 1) / 3 - 1) ≤ 1 / 10 ^ 10 := by
          have hp : (2 / 9 : ℝ) ^ ((n - 1) / 3 - 1) ≤ (2 / 9 : ℝ) ^ 32 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          have hnum : 2 * (2 / 9 : ℝ) ^ 32 ≤ 1 / 10 ^ 10 := by norm_num
          linarith
        have h3 : tildeF n ((n - 1) / 3) r ≤ (1 / 10 ^ 10 : ℝ) * P0r :=
          le_trans h1 (mul_le_mul_of_nonneg_right h2 hP0_nn)
        have hnn_f : 0 ≤ tildeF n ((n - 1) / 3) r := by
          unfold tildeF; rw [if_pos heq]
          exact mul_nonneg (pow_nonneg hrpos.le _) (Finset.prod_nonneg fun _ _ => by positivity)
        have hm := mul_le_mul hsq h3 hnn_f (by norm_num)
        have hnum : (692100 : ℝ) * (1 / 10 ^ 10 : ℝ) ≤ 1 / 10000 := by norm_num
        nlinarith only [hm, hnum, hP0_nn]
      · rw [mul_zero]; exact mul_nonneg (by norm_num) hP0_nn
    rw [hsp_j, Finset.sum_union hdj_j]
    have hmul := mul_le_mul_of_nonneg_left (add_le_add hc1_ub hc2_ub) (Real.sqrt_nonneg (2 * Real.pi * g))
    linarith
  have he3_E : (∑ j ∈ Finset.Icc (J0 + 1) ((n - 1) / 3),
        ∫ θ in (-Real.pi)..Real.pi, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyE_j n j)‖) ≤
      (40 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) := by
    have hterm : ∀ j ∈ Finset.Icc (J0 + 1) ((n - 1) / 3),
        ∫ θ in (-Real.pi)..Real.pi, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyE_j n j)‖ ≤
          (2 * Real.pi) * ubEF j := by
      intro j _
      have hm := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)
        ((hcont_norm _).intervalIntegrable _ _) intervalIntegrable_const (fun θ _ => by
          set q : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
          have hq : ‖q‖ = r := by
            dsimp only [q]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le,
              Complex.norm_exp_ofReal_mul_I, mul_one]
          show ‖Polynomial.aeval q (polyE_j n j)‖ ≤ ubEF j; dsimp only [ubEF]
          split_ifs with heq hle20
          · have h1 := norm_polyE_j_le_of_le_20 n j (Or.inr (by omega)) q (by rwa [hq]); rw [hq] at h1
            have h2 : tildeE n j r ≤ tildeF n j r := by
              unfold tildeE tildeF; rw [if_pos heq, if_pos heq]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hrpos.le hr1.le (by omega))
                (Finset.prod_nonneg fun _ _ => by positivity)
            exact le_trans h1 h2
          · have h1 := norm_polyE_j_le_of_le_20 n j hle20 q (by rwa [hq]); rwa [hq] at h1
          · have h1 := norm_polyE_j_le_general n j q (by rwa [hq]) (by rwa [hq]); rwa [hq] at h1)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      have h2pi : (Real.pi - -Real.pi) * ubEF j = 2 * Real.pi * ubEF j := by ring
      linarith only [hm, h2pi]
    calc _ ≤ (2 * Real.pi) * (∑ j ∈ Finset.Icc (J0 + 1) ((n - 1) / 3), ubEF j) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ = (Real.sqrt (2 * Real.pi * g) * (∑ j ∈ Finset.Icc (J0 + 1) ((n - 1) / 3), ubEF j)) *
            Real.sqrt (2 * Real.pi / g) := by
            conv_lhs => rw [two_pi_eq_sqrt_mul hg_pos]
            ring
      _ ≤ (40 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) := mul_le_mul_of_nonneg_right hEF_tot (Real.sqrt_nonneg _)
  have he3_F : (∑ j ∈ Finset.Icc (J0 + 1) ((n - 1) / 3),
        ∫ θ in (-Real.pi)..Real.pi, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyF_j n j)‖) ≤
      (40 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) := by
    have hterm : ∀ j ∈ Finset.Icc (J0 + 1) ((n - 1) / 3),
        ∫ θ in (-Real.pi)..Real.pi, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyF_j n j)‖ ≤
          (2 * Real.pi) * ubEF j := by
      intro j hj; simp only [Finset.mem_Icc] at hj
      have hm := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)
        ((hcont_norm _).intervalIntegrable _ _) intervalIntegrable_const (fun θ _ => by
          set q : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
          have hq : ‖q‖ = r := by
            dsimp only [q]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le,
              Complex.norm_exp_ofReal_mul_I, mul_one]
          show ‖Polynomial.aeval q (polyF_j n j)‖ ≤ ubEF j; dsimp only [ubEF]
          split_ifs with heq hle20
          · have h1 := norm_polyF_j_le_of_le_20 n j (Or.inr (by omega)) q (by rwa [hq]); rwa [hq] at h1
          · have h1 := norm_polyF_j_le_of_le_20 n j hle20 q (by rwa [hq]); rw [hq] at h1
            have h2 : tildeF n j r ≤ tildeE n j r := by
              unfold tildeF; rw [if_neg heq, if_pos (by omega)]
              have hE_le : ‖Polynomial.aeval q (polyE_j n j)‖ ≤ tildeE n j r := by
                have := norm_polyE_j_le_of_le_20 n j hle20 q (by rwa [hq]); rwa [hq] at this
              exact mul_le_of_le_one_left (le_trans (norm_nonneg _) hE_le) (pow_le_one₀ hrpos.le hr1.le)
            exact le_trans h1 h2
          · have h1 := norm_polyF_j_le_general n j q (by rwa [hq]) (by rwa [hq]); rw [hq] at h1
            have h2 : tildeF n j r ≤ tildeE n j r := by
              unfold tildeF; rw [if_neg heq, if_pos (by omega)]
              have hEnn : 0 ≤ tildeE n j r := by
                have hE := norm_polyE_j_le_general n j q (by rwa [hq]) (by rwa [hq]); rw [hq] at hE
                have hpos : (0 : ℝ) < ((6 * j + 1 : ℕ) : ℝ) := by positivity
                have hnn := norm_nonneg (Polynomial.aeval q (polyE_j n j))
                nlinarith only [hE, hpos, hnn]
              exact mul_le_of_le_one_left hEnn (pow_le_one₀ hrpos.le hr1.le)
            exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity)))
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      have h2pi : (Real.pi - -Real.pi) * ubEF j = 2 * Real.pi * ubEF j := by ring
      linarith only [hm, h2pi]
    calc _ ≤ (2 * Real.pi) * (∑ j ∈ Finset.Icc (J0 + 1) ((n - 1) / 3), ubEF j) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ = (Real.sqrt (2 * Real.pi * g) * (∑ j ∈ Finset.Icc (J0 + 1) ((n - 1) / 3), ubEF j)) *
            Real.sqrt (2 * Real.pi / g) := by
            conv_lhs => rw [two_pi_eq_sqrt_mul hg_pos]
            ring
      _ ≤ (40 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) := mul_le_mul_of_nonneg_right hEF_tot (Real.sqrt_nonneg _)
  exact ⟨he3_D, he3_E, he3_F⟩

private lemma saddle_integral_pos (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    {n : ℕ} {r : ℝ} (hn1 : 101 ≤ n) (hn2 : n ≤ 7000)
    (hr0 : (95183 / 100000 : ℝ) ≤ r) (hr1 : r < 1) :
    let f := fSaddle n r
    let g := gSaddle n r
    let P0r := Polynomial.aeval r (polyP0 n)
    (22 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) ≤
      (∫ θ in (-Real.pi)..Real.pi, (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyD n) *
        Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re) ∧
    (126 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) ≤
      (∫ θ in (-Real.pi)..Real.pi, (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyE n) *
        Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re) ∧
    (126 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) ≤
      (∫ θ in (-Real.pi)..Real.pi, (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyF n) *
        Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re) := by
  intro f g P0r
  have hrpos : 0 < r := by linarith
  have hL_ge := LSaddle_ge_of_r_ge hn1 hr0 hr1
  have hL_pos : 0 < LSaddle n r := by linarith
  have hg_pos : 0 < g := gSaddle_pos hn1 hrpos
  have hP0_nn : 0 ≤ P0r := by
    dsimp only [P0r]; unfold polyP0; simp only [map_prod, map_add, map_one, map_pow, Polynomial.aeval_X]
    exact Finset.prod_nonneg fun _ _ => by positivity
  set L : ℝ := LSaddle n r
  set θ0 : ℝ := (11 / 20 : ℝ) / L
  have hθ0_pos : 0 < θ0 := div_pos (by norm_num) hL_pos
  have hθ0_lt_pi : θ0 < Real.pi := by
    have h1 : θ0 ≤ (11 / 20 : ℝ) / (206 / 10 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL_ge
    linarith [Real.pi_gt_three]
  set J0 : ℕ := if L ≤ 26 then 6 else if L ≤ 54 then 7 else if L ≤ 120 then 8 else if L ≤ 400 then 10 else if L ≤ 1500 then 11 else 13
  have hJ0_le : J0 ≤ 13 := by dsimp only [J0]; split_ifs <;> omega
  have hM_ge : J0 < (n - 1) / 3 := by omega
  have hH1 := h1 n r hn1 hr0 hr1
  have hH3 := h3 n r hn1 hn2 hr0 hr1
  have hH4 := h4 n r hn1 hn2 hr0 hr1
  set G : ℕ → ℝ → ℝ := fun j θ => ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1),
    (‖(1 : ℂ) + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (2 * k)‖ /
      (1 + r ^ k + r ^ (2 * k)))
  set dW : ℕ → ℝ := fun j => ∏ i ∈ Finset.Icc 1 j,
    (((3 * i - 1 : ℕ) : ℝ) * ((3 * i + 1 : ℕ) : ℝ) / (18 * (i : ℝ) * ((2 * i + 1 : ℕ) : ℝ)))
  have hP0_eq : Polynomial.aeval r (polyP0 n) = ∏ k ∈ Finset.Icc 2 (n - 1), (1 + r ^ k + r ^ (2 * k)) := by
    unfold polyP0; simp only [map_prod, map_add, map_one, map_pow, Polynomial.aeval_X]
  have hP0_c_eq : ∀ θ : ℝ, Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyP0 n) =
      ∏ k ∈ Finset.Icc 2 (n - 1), (1 + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k +
        ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (2 * k)) := fun θ => by
    unfold polyP0; simp only [map_prod, map_add, map_one, map_pow, Polynomial.aeval_X]
  have hreg_r : ∀ k : ℕ, k ≠ 0 → 1 - (r ^ 3) ^ k ≠ 0 := fun k hk => by
    linarith [pow_lt_one₀ (pow_nonneg hrpos.le 3) (pow_lt_one₀ hrpos.le hr1 (by omega)) hk]
  have hqfac_r_eq : ∀ m : ℕ, (∏ i ∈ Finset.range m, (1 - r ^ (3 * (i + 1)))) = qfac r 3 m := fun _ => rfl
  have htD1_eq : ∀ j : ℕ, 6 * j + 2 ≤ n → tildeD n j r =
      r ^ (3 * j ^ 2 + 3 * j) * (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k))) *
      (qfac r 3 (3 * j + 1) / (qfac r 3 j * qfac r 3 (2 * j + 1))) *
      (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k))) := by
    intro j hle; unfold tildeD; rw [if_pos (by omega), if_pos hle,
      qBinom_aeval (r ^ 3) hreg_r (by omega), qfac_pow_eq, qfac_pow_eq, qfac_pow_eq,
      show 3 * j + 1 - j = 2 * j + 1 by omega]
  have hcont_poly : ∀ P : Polynomial ℤ, Continuous fun θ : ℝ =>
      (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P *
        Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re := fun P =>
    Complex.continuous_re.comp (((Polynomial.continuous_aeval P).comp
      (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))).mul
      (Complex.continuous_exp.comp (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).neg)))
  have hcont_norm : ∀ P : Polynomial ℤ, Continuous fun θ : ℝ =>
      ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P‖ := fun P =>
    continuous_norm.comp ((Polynomial.continuous_aeval P).comp
      (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))))
  have hcont_G : ∀ j : ℕ, Continuous (G j) := fun j =>
    continuous_finsetProd _ fun k _ => Continuous.div_const (continuous_norm.comp
      ((continuous_const.add ((continuous_const.mul (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const))).pow k)).add
        ((continuous_const.mul (Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const))).pow (2 * k)))) _
  have hre_ge_neg_norm : ∀ (P : Polynomial ℤ) (a b : ℝ), a ≤ b →
      -(∫ θ in a..b, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P‖) ≤
        ∫ θ in a..b, (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P *
          Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re := by
    intro P a b hab
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_mono_on hab
      ((hcont_norm P).neg.intervalIntegrable _ _) ((hcont_poly P).intervalIntegrable _ _)
    intro θ _
    have hexp_n : ‖Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))‖ = 1 := by
      have : -((f : ℂ) * (θ : ℂ) * Complex.I) = (((-(f * θ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have h1 := neg_le_of_abs_le (Complex.abs_re_le_norm
      (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P *
        Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))))
    rw [norm_mul, hexp_n, mul_one] at h1; exact h1
  have hsplit_int : ∀ (φ : ℝ → ℝ), Continuous φ →
      ∫ θ in (-Real.pi)..Real.pi, φ θ =
        (∫ θ in (-Real.pi)..(-θ0), φ θ) + (∫ θ in (-θ0)..θ0, φ θ) + (∫ θ in θ0..Real.pi, φ θ) := by
    intro φ hφ
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hφ.intervalIntegrable (μ := MeasureTheory.volume) (-Real.pi) (-θ0))
      (hφ.intervalIntegrable (μ := MeasureTheory.volume) (-θ0) θ0)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hφ.intervalIntegrable (μ := MeasureTheory.volume) (-Real.pi) θ0)
      (hφ.intervalIntegrable (μ := MeasureTheory.volume) θ0 Real.pi)
    linarith
  have hG_sym : ∀ j : ℕ, ∫ θ in (-Real.pi)..(-θ0), G j θ = ∫ θ in θ0..Real.pi, G j θ := by
    intro j
    have hev : ∀ θ : ℝ, G j (-θ) = G j θ := fun θ =>
      Finset.prod_congr rfl fun k _ => by rw [norm_cyclo3_neg_angle]
    have hcomp := intervalIntegral.integral_comp_neg (f := G j) (a := θ0) (b := Real.pi)
    simp only [hev] at hcomp
    exact hcomp.symm
  -- Master assembly helper for a family `P_j` with `P_0 = polyP0 n`
  have hassemble : ∀ (Pj : ℕ → Polynomial ℤ) (e1 e2 e3 : ℝ),
      Pj 0 = polyP0 n →
      (∑ j ∈ Finset.Icc 1 J0, ∫ θ in (-θ0)..θ0, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Pj j)‖) ≤
        e1 * P0r * Real.sqrt (2 * Real.pi / g) →
      (∑ j ∈ Finset.Icc 0 J0,
        ((∫ θ in (-Real.pi)..(-θ0), ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Pj j)‖) +
         (∫ θ in θ0..Real.pi, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Pj j)‖))) ≤
        e2 * P0r * Real.sqrt (2 * Real.pi / g) →
      (∑ j ∈ Finset.Icc (J0 + 1) ((n - 1) / 3),
        ∫ θ in (-Real.pi)..Real.pi, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Pj j)‖) ≤
        e3 * P0r * Real.sqrt (2 * Real.pi / g) →
      (580 / 1000 - e1 - e2 - e3) * P0r * Real.sqrt (2 * Real.pi / g) ≤
        ∫ θ in (-Real.pi)..Real.pi, (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          (∑ j ∈ Finset.range ((n - 1) / 3 + 1), Pj j) * Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re := by
    intro Pj e1 e2 e3 hP0j he1 he2 he3
    have hsum_int : (∫ θ in (-Real.pi)..Real.pi, (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          (∑ j ∈ Finset.range ((n - 1) / 3 + 1), Pj j) * Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re) =
        ∑ j ∈ Finset.range ((n - 1) / 3 + 1), ∫ θ in (-Real.pi)..Real.pi,
          (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Pj j) *
            Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re := by
      have hpt : ∀ θ : ℝ, (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
            (∑ j ∈ Finset.range ((n - 1) / 3 + 1), Pj j) * Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re =
          ∑ j ∈ Finset.range ((n - 1) / 3 + 1), (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Pj j) *
            Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re := fun θ => by
        rw [map_sum, Finset.sum_mul, Complex.re_sum]
      simp_rw [hpt]
      exact intervalIntegral.integral_finsetSum fun j _ => (hcont_poly (Pj j)).intervalIntegrable _ _
    rw [hsum_int]
    have hsp_r : Finset.range ((n - 1) / 3 + 1) =
        Finset.Icc 0 J0 ∪ Finset.Icc (J0 + 1) ((n - 1) / 3) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hdj_r : Disjoint (Finset.Icc 0 J0) (Finset.Icc (J0 + 1) ((n - 1) / 3)) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have hsp_0 : Finset.Icc 0 J0 = insert 0 (Finset.Icc 1 J0) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp_r, Finset.sum_union hdj_r]
    have hlow_tail : -(e3 * P0r * Real.sqrt (2 * Real.pi / g)) ≤
        ∑ j ∈ Finset.Icc (J0 + 1) ((n - 1) / 3), ∫ θ in (-Real.pi)..Real.pi,
          (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Pj j) *
            Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re := by
      have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.Icc (J0 + 1) ((n - 1) / 3)) =>
        hre_ge_neg_norm (Pj j) (-Real.pi) Real.pi (by linarith [Real.pi_pos])
      rw [Finset.sum_neg_distrib] at h1; linarith
    have hlow_head : (580 / 1000 - e1 - e2) * P0r * Real.sqrt (2 * Real.pi / g) ≤
        ∑ j ∈ Finset.Icc 0 J0, ∫ θ in (-Real.pi)..Real.pi,
          (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Pj j) *
            Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re := by
      have hsplit_sum : ∑ j ∈ Finset.Icc 0 J0, ∫ θ in (-Real.pi)..Real.pi,
            (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Pj j) *
              Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re =
          (∑ j ∈ Finset.Icc 0 J0, ∫ θ in (-θ0)..θ0,
            (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Pj j) *
              Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re) +
          (∑ j ∈ Finset.Icc 0 J0,
            ((∫ θ in (-Real.pi)..(-θ0), (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Pj j) *
                Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re) +
             (∫ θ in θ0..Real.pi, (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Pj j) *
                Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re))) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        rw [hsplit_int _ (hcont_poly (Pj j))]; ring
      rw [hsplit_sum]
      have hpeak_part : (580 / 1000 - e1) * P0r * Real.sqrt (2 * Real.pi / g) ≤
          ∑ j ∈ Finset.Icc 0 J0, ∫ θ in (-θ0)..θ0,
            (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Pj j) *
              Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re := by
        rw [hsp_0, Finset.sum_insert (by simp), hP0j]
        have h0 : (580 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) ≤
            ∫ θ in (-θ0)..θ0, (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyP0 n) *
              Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re := by
          simp_rw [hP0_c_eq]; dsimp only [P0r]; rw [hP0_eq]
          rw [show (580 / 1000 : ℝ) = 58 / 100 by norm_num]
          exact hH1.1
        have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.Icc 1 J0) =>
          hre_ge_neg_norm (Pj j) (-θ0) θ0 (by linarith)
        rw [Finset.sum_neg_distrib] at h1; linarith
      have hmid_part : -(e2 * P0r * Real.sqrt (2 * Real.pi / g)) ≤
          ∑ j ∈ Finset.Icc 0 J0,
            ((∫ θ in (-Real.pi)..(-θ0), (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Pj j) *
                Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re) +
             (∫ θ in θ0..Real.pi, (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Pj j) *
                Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re)) := by
        have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.Icc 0 J0) =>
          add_le_add (hre_ge_neg_norm (Pj j) (-Real.pi) (-θ0) (by linarith))
            (hre_ge_neg_norm (Pj j) θ0 Real.pi (by linarith))
        simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib] at h1 ⊢
        rw [Finset.sum_add_distrib] at he2; linarith
      linarith
    linarith
  -- Now verify `e1, e2, e3` for `D`, `E`, `F` from `H1, H2, H3, H4`!
  have hpeak_nn : 0 ≤ ∫ θ in (-θ0)..θ0, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyP0 n)‖ :=
    intervalIntegral.integral_nonneg (by linarith) (fun _ _ => norm_nonneg _)
  have hH1_2 : ∫ θ in (-θ0)..θ0, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyP0 n)‖ ≤
      (129 / 100 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) := by
    simp_rw [hP0_c_eq]; dsimp only [P0r]; rw [hP0_eq]; exact hH1.2
  have hq_reg : ∀ (θ : ℝ) (k : ℕ), k ≠ 0 → (1 : ℂ) - ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k ≠ 0 := by
    intro θ k hk h0
    have h1 : ‖((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k‖ = 1 := by
      have : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k = 1 := (sub_eq_zero.mp h0).symm
      rw [this, norm_one]
    rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one] at h1
    linarith [pow_lt_one₀ hrpos.le hr1 hk]
  -- `ε_1` for D and E
  set bD : ℕ → ℝ := fun j => if j = 1 then 176 / 1000 else if j = 2 then 40656 / 1000000
    else if j = 3 then 10246 / 1000000 else (2695 / 1000000 : ℝ) * (31 / 100 : ℝ) ^ (j - 4)
  set bE : ℕ → ℝ := fun j => if j = 1 then 4788 / 100000 else if j = 2 then 684 / 100000
    else if j = 3 then 131 / 100000 else (284 / 1000000 : ℝ) * (335 / 1000 : ℝ) ^ (j - 4)
  have he1_D : (∑ j ∈ Finset.Icc 1 J0, ∫ θ in (-θ0)..θ0,
        ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyD_j n j)‖) ≤
      (298 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) := by
    have hterm : ∀ j ∈ Finset.Icc 1 J0,
        ∫ θ in (-θ0)..θ0, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyD_j n j)‖ ≤
          bD j * ∫ θ in (-θ0)..θ0, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyP0 n)‖ := by
      intro j hj; simp only [Finset.mem_Icc] at hj
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on (by linarith)
        ((hcont_norm (polyD_j n j)).intervalIntegrable _ _)
        ((continuous_const.mul (hcont_norm (polyP0 n))).intervalIntegrable _ _)
      intro θ hθ
      simp only [Pi.mul_apply]
      have hq := (h2 n j r θ hn1 hj.1 (by omega) hr0 hr1 (abs_le.mpr hθ)).1
      rw [polyD_j_aeval _ (hq_reg θ) n j]
      have hP : Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyP0 n) =
          ∏ k ∈ Finset.Icc 2 (n - 1), (1 + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k +
            ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (2 * k)) := by
        unfold polyP0; simp only [map_prod, map_add, map_one, map_pow, Polynomial.aeval_X]
      rw [hP]; unfold termD; rw [if_pos (by omega)]; exact hq
    have hsum1 : ∑ j ∈ Finset.Icc 1 13, bD j ≤ 23081 / 100000 := by
      have h13 : Finset.Icc 1 13 = {1, 2, 3} ∪ Finset.Icc 4 13 := by decide
      have hd : Disjoint ({1, 2, 3} : Finset ℕ) (Finset.Icc 4 13) := by decide
      rw [h13, Finset.sum_union hd]
      have h123 : ∑ j ∈ ({1, 2, 3} : Finset ℕ), bD j = 226902 / 1000000 := by simp [bD]; norm_num
      have htail : ∑ j ∈ Finset.Icc 4 13, bD j = (2695 / 1000000 : ℝ) * ∑ i ∈ Finset.range 10, (31 / 100 : ℝ) ^ i := by
        rw [Finset.mul_sum]; apply Finset.sum_bij (fun j _ => j - 4)
        · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
        · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
        · intro i hi; simp only [Finset.mem_range] at hi; exact ⟨i + 4, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; simp only [Finset.mem_Icc] at hj
          show (if j = 1 then _ else if j = 2 then _ else if j = 3 then _ else _) = _
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      have hgeom := geom_sum_tail_le (by norm_num : (0 : ℝ) ≤ 31 / 100) (by norm_num : (31 / 100 : ℝ) < 1) 10
      rw [h123, htail]; linarith
    have hsub : ∑ j ∈ Finset.Icc 1 J0, bD j ≤ 23081 / 100000 :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hJ0_le)
        (fun j _ _ => by dsimp only [bD]; split_ifs <;> positivity)) hsum1
    calc _ ≤ (∑ j ∈ Finset.Icc 1 J0, bD j) * ∫ θ in (-θ0)..θ0, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyP0 n)‖ := by
            rw [Finset.sum_mul]; exact Finset.sum_le_sum hterm
      _ ≤ (23081 / 100000 : ℝ) * ((129 / 100 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g)) :=
            mul_le_mul hsub hH1_2 hpeak_nn (by norm_num)
      _ ≤ (298 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) := by
            have hnn := mul_nonneg hP0_nn (Real.sqrt_nonneg (2 * Real.pi / g)); nlinarith only [hnn]
  have he1_E : (∑ j ∈ Finset.Icc 1 J0, ∫ θ in (-θ0)..θ0,
        ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyE_j n j)‖) ≤
      (74 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) := by
    have hterm : ∀ j ∈ Finset.Icc 1 J0,
        ∫ θ in (-θ0)..θ0, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyE_j n j)‖ ≤
          bE j * ∫ θ in (-θ0)..θ0, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyP0 n)‖ := by
      intro j hj; simp only [Finset.mem_Icc] at hj
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on (by linarith)
        ((hcont_norm (polyE_j n j)).intervalIntegrable _ _)
        ((continuous_const.mul (hcont_norm (polyP0 n))).intervalIntegrable _ _)
      intro θ hθ
      simp only [Pi.mul_apply]
      have hq := (h2 n j r θ hn1 hj.1 (by omega) hr0 hr1 (abs_le.mpr hθ)).2
      rw [polyE_j_aeval _ (hq_reg θ) n j]
      have hP : Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyP0 n) =
          ∏ k ∈ Finset.Icc 2 (n - 1), (1 + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k +
            ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (2 * k)) := by
        unfold polyP0; simp only [map_prod, map_add, map_one, map_pow, Polynomial.aeval_X]
      rw [hP]
      have hED : termE ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) n j =
          ((1 - ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) /
            (1 - ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (3 * j + 1))) *
          termD ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) n j := by
        unfold termE termD; rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]
        set z := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
        have hq3j : qfac z 1 (3 * j + 1) = qfac z 1 (3 * j) * (1 - z ^ (3 * j + 1)) := by
          rw [qfac_succ, one_mul]
        rw [hq3j]
        have h1 := hq_reg θ (3 * j + 1) (by omega)
        have h2 := qfac_ne_zero z (hq_reg θ) 1 (n - 3 * j - 1) (by omega)
        have h3 := qfac_ne_zero z (hq_reg θ) 3 (2 * j + 1) (by omega)
        have h4 := qfac_ne_zero z (hq_reg θ) 3 j (by omega)
        have halg : ∀ (A B C D E F G H : ℂ), E ≠ 0 → F ≠ 0 → G ≠ 0 → H ≠ 0 →
            A * B * C * D / (E * F * G) = (B / H) * (A * C * (D * H) / (E * F * G)) := by
          intro A B C D E F G H hE hF hG hH; field_simp [hE, hF, hG, hH]
        exact halg _ _ _ _ _ _ _ _ h2 h3 h4 h1
      rw [hED]; unfold termD; rw [if_pos (by omega)]; exact hq
    have hsum1 : ∑ j ∈ Finset.Icc 1 13, bE j ≤ 57 / 1000 := by
      have h13 : Finset.Icc 1 13 = {1, 2, 3} ∪ Finset.Icc 4 13 := by decide
      have hd : Disjoint ({1, 2, 3} : Finset ℕ) (Finset.Icc 4 13) := by decide
      rw [h13, Finset.sum_union hd]
      have h123 : ∑ j ∈ ({1, 2, 3} : Finset ℕ), bE j = 5603 / 100000 := by simp [bE]; norm_num
      have htail : ∑ j ∈ Finset.Icc 4 13, bE j = (284 / 1000000 : ℝ) * ∑ i ∈ Finset.range 10, (335 / 1000 : ℝ) ^ i := by
        rw [Finset.mul_sum]; apply Finset.sum_bij (fun j _ => j - 4)
        · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
        · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
        · intro i hi; simp only [Finset.mem_range] at hi; exact ⟨i + 4, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; simp only [Finset.mem_Icc] at hj
          show (if j = 1 then _ else if j = 2 then _ else if j = 3 then _ else _) = _
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      have hgeom := geom_sum_tail_le (by norm_num : (0 : ℝ) ≤ 335 / 1000) (by norm_num : (335 / 1000 : ℝ) < 1) 10
      rw [h123, htail]; linarith
    have hsub : ∑ j ∈ Finset.Icc 1 J0, bE j ≤ 57 / 1000 :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hJ0_le)
        (fun j _ _ => by dsimp only [bE]; split_ifs <;> positivity)) hsum1
    calc _ ≤ (∑ j ∈ Finset.Icc 1 J0, bE j) * ∫ θ in (-θ0)..θ0, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyP0 n)‖ := by
            rw [Finset.sum_mul]; exact Finset.sum_le_sum hterm
      _ ≤ (57 / 1000 : ℝ) * ((129 / 100 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g)) :=
            mul_le_mul hsub hH1_2 hpeak_nn (by norm_num)
      _ ≤ (74 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) := by
            have hnn := mul_nonneg hP0_nn (Real.sqrt_nonneg (2 * Real.pi / g)); nlinarith only [hnn]
  have hF_le_E_pt : ∀ j ≤ J0, ∀ θ : ℝ,
      ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyF_j n j)‖ ≤
        ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyE_j n j)‖ := by
    intro j hj θ
    unfold polyF_j; rw [if_neg (by omega), if_pos (by omega), map_mul, map_pow, Polynomial.aeval_X,
      norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hrpos.le hr1.le)
  have he1_F : (∑ j ∈ Finset.Icc 1 J0, ∫ θ in (-θ0)..θ0,
        ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyF_j n j)‖) ≤
      (74 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) :=
    le_trans (Finset.sum_le_sum fun j hj => intervalIntegral.integral_mono_on (by linarith)
      ((hcont_norm _).intervalIntegrable _ _) ((hcont_norm _).intervalIntegrable _ _)
      fun θ _ => hF_le_E_pt j (Finset.mem_Icc.mp hj).2 θ) he1_E
  -- `ε_2` for D, E, F
  have hG_int_nn : ∀ j : ℕ, 0 ≤ ∫ θ in θ0..Real.pi, G j θ := fun j =>
    intervalIntegral.integral_nonneg (by linarith) (fun θ _ => Finset.prod_nonneg fun _ _ => by positivity)
  have htildeD_le_dW : ∀ j ≤ J0, tildeD n j r ≤ dW j * P0r := by
    intro j hj
    dsimp only [P0r]
    rw [htD1_eq j (by omega), hP0_eq]
    exact hH3.2.2.2 j (by omega)
  have he2_D : (∑ j ∈ Finset.Icc 0 J0,
        ((∫ θ in (-Real.pi)..(-θ0), ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyD_j n j)‖) +
         (∫ θ in θ0..Real.pi, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyD_j n j)‖))) ≤
      (245 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) := by
    have hterm : ∀ j ∈ Finset.Icc 0 J0,
        (∫ θ in (-Real.pi)..(-θ0), ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyD_j n j)‖) +
        (∫ θ in θ0..Real.pi, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyD_j n j)‖) ≤
          P0r * (dW j * (2 * ∫ θ in θ0..Real.pi, G j θ)) := by
      intro j hj; simp only [Finset.mem_Icc] at hj
      have h1 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by linarith : -Real.pi ≤ -θ0)
        ((hcont_norm _).intervalIntegrable _ _) ((continuous_const.mul (hcont_G j)).intervalIntegrable _ _)
        (fun θ _ => le_trans (norm_polyD_j_tail_le (by omega) hrpos hr1)
          (mul_le_mul_of_nonneg_right (htildeD_le_dW j hj.2) (Finset.prod_nonneg fun _ _ => by positivity)))
      have h2 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by linarith : θ0 ≤ Real.pi)
        ((hcont_norm _).intervalIntegrable _ _) ((continuous_const.mul (hcont_G j)).intervalIntegrable _ _)
        (fun θ _ => le_trans (norm_polyD_j_tail_le (by omega) hrpos hr1)
          (mul_le_mul_of_nonneg_right (htildeD_le_dW j hj.2) (Finset.prod_nonneg fun _ _ => by positivity)))
      simp only [Pi.mul_apply] at h1 h2
      rw [intervalIntegral.integral_const_mul, hG_sym j] at h1
      rw [intervalIntegral.integral_const_mul] at h2
      have hrhs : (dW j * P0r) * (∫ θ in θ0..Real.pi, G j θ) + (dW j * P0r) * (∫ θ in θ0..Real.pi, G j θ) =
          P0r * (dW j * (2 * ∫ θ in θ0..Real.pi, G j θ)) := by ring
      linarith only [h1, h2, hrhs]
    calc _ ≤ ∑ j ∈ Finset.Icc 0 J0, P0r * (dW j * (2 * ∫ θ in θ0..Real.pi, G j θ)) := Finset.sum_le_sum hterm
      _ = P0r * ∑ j ∈ Finset.Icc 0 J0, dW j * (2 * ∫ θ in θ0..Real.pi, G j θ) := (Finset.mul_sum _ _ _).symm
      _ ≤ P0r * ((245 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g)) := mul_le_mul_of_nonneg_left hH4.1 hP0_nn
      _ = (245 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) := by ring
  have he2_E : (∑ j ∈ Finset.Icc 0 J0,
        ((∫ θ in (-Real.pi)..(-θ0), ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyE_j n j)‖) +
         (∫ θ in θ0..Real.pi, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyE_j n j)‖))) ≤
      (340 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) := by
    have htildeE_le : ∀ j ≤ J0, tildeE n j r ≤ (if j = 0 then (1 : ℝ) else 3 * dW j) * P0r := by
      intro j hj
      split_ifs with hj0
      · subst hj0; rw [tildeE_zero n (by omega) hr1, one_mul]
      · exact le_trans (tildeE_case1_le_three_tildeD (by omega) hrpos hr1)
          (by have := htildeD_le_dW j hj; linarith)
    have hterm : ∀ j ∈ Finset.Icc 0 J0,
        (∫ θ in (-Real.pi)..(-θ0), ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyE_j n j)‖) +
        (∫ θ in θ0..Real.pi, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyE_j n j)‖) ≤
          P0r * ((if j = 0 then (1 : ℝ) else 3 * dW j) * (2 * ∫ θ in θ0..Real.pi, G j θ)) := by
      intro j hj; simp only [Finset.mem_Icc] at hj
      have h1 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by linarith : -Real.pi ≤ -θ0)
        ((hcont_norm _).intervalIntegrable _ _) ((continuous_const.mul (hcont_G j)).intervalIntegrable _ _)
        (fun θ _ => le_trans (norm_polyE_j_tail_le (by omega) (by omega) hrpos hr1)
          (mul_le_mul_of_nonneg_right (htildeE_le j hj.2) (Finset.prod_nonneg fun _ _ => by positivity)))
      have h2 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by linarith : θ0 ≤ Real.pi)
        ((hcont_norm _).intervalIntegrable _ _) ((continuous_const.mul (hcont_G j)).intervalIntegrable _ _)
        (fun θ _ => le_trans (norm_polyE_j_tail_le (by omega) (by omega) hrpos hr1)
          (mul_le_mul_of_nonneg_right (htildeE_le j hj.2) (Finset.prod_nonneg fun _ _ => by positivity)))
      simp only [Pi.mul_apply] at h1 h2
      rw [intervalIntegral.integral_const_mul, hG_sym j] at h1
      rw [intervalIntegral.integral_const_mul] at h2
      have hrhs : ((if j = 0 then (1 : ℝ) else 3 * dW j) * P0r) * (∫ θ in θ0..Real.pi, G j θ) +
          ((if j = 0 then (1 : ℝ) else 3 * dW j) * P0r) * (∫ θ in θ0..Real.pi, G j θ) =
          P0r * ((if j = 0 then (1 : ℝ) else 3 * dW j) * (2 * ∫ θ in θ0..Real.pi, G j θ)) := by ring
      linarith only [h1, h2, hrhs]
    calc _ ≤ ∑ j ∈ Finset.Icc 0 J0, P0r * ((if j = 0 then (1 : ℝ) else 3 * dW j) * (2 * ∫ θ in θ0..Real.pi, G j θ)) := Finset.sum_le_sum hterm
      _ = P0r * ∑ j ∈ Finset.Icc 0 J0, (if j = 0 then (1 : ℝ) else 3 * dW j) * (2 * ∫ θ in θ0..Real.pi, G j θ) := (Finset.mul_sum _ _ _).symm
      _ ≤ P0r * ((340 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g)) := mul_le_mul_of_nonneg_left hH4.2 hP0_nn
      _ = (340 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) := by ring
  have he2_F : (∑ j ∈ Finset.Icc 0 J0,
        ((∫ θ in (-Real.pi)..(-θ0), ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyF_j n j)‖) +
         (∫ θ in θ0..Real.pi, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyF_j n j)‖))) ≤
      (340 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) :=
    le_trans (Finset.sum_le_sum fun j hj => add_le_add
      (intervalIntegral.integral_mono_on (by linarith) ((hcont_norm _).intervalIntegrable _ _) ((hcont_norm _).intervalIntegrable _ _)
        fun θ _ => hF_le_E_pt j (Finset.mem_Icc.mp hj).2 θ)
      (intervalIntegral.integral_mono_on (by linarith) ((hcont_norm _).intervalIntegrable _ _) ((hcont_norm _).intervalIntegrable _ _)
        fun θ _ => hF_le_E_pt j (Finset.mem_Icc.mp hj).2 θ)) he2_E
  -- `ε_3` for D, E, F from `saddle_e3_bounds`
  have he3 := saddle_e3_bounds h3 hn1 hn2 hr0 hr1
  refine ⟨?_, ?_, ?_⟩
  · have hD := hassemble (polyD_j n) (298 / 1000) (245 / 1000) (15 / 1000) (polyD_j_zero n (by omega)) he1_D he2_D he3.1
    rw [show (580 / 1000 - 298 / 1000 - 245 / 1000 - 15 / 1000 : ℝ) = 22 / 1000 by norm_num] at hD
    exact hD
  · have hE := hassemble (polyE_j n) (74 / 1000) (340 / 1000) (40 / 1000) (polyE_j_zero n (by omega)) he1_E he2_E he3.2.1
    rw [show (580 / 1000 - 74 / 1000 - 340 / 1000 - 40 / 1000 : ℝ) = 126 / 1000 by norm_num] at hE
    exact hE
  · have hF := hassemble (polyF_j n) (74 / 1000) (340 / 1000) (40 / 1000) (polyF_j_zero n (by omega)) he1_F he2_F he3.2.2
    rw [show (580 / 1000 - 74 / 1000 - 340 / 1000 - 40 / 1000 : ℝ) = 126 / 1000 by norm_num] at hF
    exact hF

private lemma norm_exp_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have h1 : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 1; congr 1; push_cast; ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsq : ‖Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 = 4 * Real.sin ((a - b) / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
      Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
    have hcs := Real.sin_sq_add_cos_sq (a - b)
    have hcos2 := Real.cos_two_mul ((a - b) / 2)
    have hsc2 := Real.sin_sq_add_cos_sq ((a - b) / 2)
    rw [show 2 * ((a - b) / 2) = a - b by ring] at hcos2
    linarith [show (Real.cos (a - b) - 1) * (Real.cos (a - b) - 1) + Real.sin (a - b) * Real.sin (a - b) =
      2 - 2 * Real.cos (a - b) + (Real.sin (a - b) ^ 2 + Real.cos (a - b) ^ 2 - 1) by ring]
  have hsin : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs
  have hsin_sq : 4 * Real.sin ((a - b) / 2) ^ 2 ≤ (a - b) ^ 2 := by
    have h2 := pow_le_pow_left₀ (abs_nonneg _) hsin 2
    rw [sq_abs, sq_abs] at h2; linarith
  have hsq_le : ‖Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |a - b| ^ 2 := by
    rw [hsq, sq_abs]; exact hsin_sq
  nlinarith only [hsq_le, norm_nonneg (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1), abs_nonneg (a - b)]

private lemma polyDEF_mid_nonneg (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    {n m : ℕ} (hn1 : 101 ≤ n) (hn2 : n ≤ 7000) (hm_lo : 460 ≤ m) (hm_hi : m ≤ (n ^ 2 - n - 2) / 2) :
    0 ≤ (polyD n).coeff m ∧ 0 ≤ (polyE n).coeff m ∧ 0 ≤ (polyF n).coeff m := by
  have hfrom_int : ∀ (P : Polynomial ℤ) {r : ℝ}, 0 < r →
      0 < (∫ θ in (-Real.pi)..Real.pi, (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P *
        Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I))).re) → 0 ≤ P.coeff m := by
    intro P r hr hint
    have hcoeff := poly_coeff_eq_fourier P hr m
    have hpos : (0 : ℝ) < (P.coeff m : ℝ) := by rw [hcoeff]; positivity
    have hpos_z : (0 : ℤ) < P.coeff m := by exact_mod_cast hpos
    omega
  by_cases hlt : m < (n ^ 2 - n - 2) / 2
  · obtain ⟨r, hr0, hr1, hfr⟩ := exists_saddle_radius_460 hn1 hm_lo hlt
    have hrpos : 0 < r := by linarith
    have hs := saddle_integral_pos h1 h2 h3 h4 hn1 hn2 hr0 hr1
    have hg_pos : 0 < gSaddle n r := gSaddle_pos hn1 hrpos
    have hP0_pos : 0 < Polynomial.aeval r (polyP0 n) := by
      unfold polyP0; simp only [map_prod, map_add, map_one, map_pow, Polynomial.aeval_X]
      exact Finset.prod_pos fun _ _ => by positivity
    have hsq_pos : 0 < Real.sqrt (2 * Real.pi / gSaddle n r) := Real.sqrt_pos.mpr (by positivity)
    rw [hfr] at hs
    exact ⟨hfrom_int _ hrpos (lt_of_lt_of_le (by positivity) hs.1),
           hfrom_int _ hrpos (lt_of_lt_of_le (by positivity) hs.2.1),
           hfrom_int _ hrpos (lt_of_lt_of_le (by positivity) hs.2.2)⟩
  · have hm_eq : m = (n ^ 2 - n - 2) / 2 := by omega
    -- Choose `r ∈ [95183/100000, 1)` close enough to `1` so `|fSaddle n r - m|` is tiny
    set r0 : ℝ := 95183 / 100000
    have hP0_r0 : 0 < Polynomial.aeval r0 (polyP0 n) := by
      unfold polyP0; simp only [map_prod, map_add, map_one, map_pow, Polynomial.aeval_X]
      exact Finset.prod_pos fun _ _ => by positivity
    set c0 : ℝ := (22 / 1000 : ℝ) * Polynomial.aeval r0 (polyP0 n) *
      Real.sqrt (2 * Real.pi / ((2 / 9 : ℝ) * (n : ℝ) ^ 3))
    have hc0_pos : 0 < c0 := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hsq : 0 < Real.sqrt (2 * Real.pi / ((2 / 9 : ℝ) * (n : ℝ) ^ 3)) := Real.sqrt_pos.mpr (by positivity)
      dsimp only [c0]; positivity
    have hpoly_close : ∀ (P : Polynomial ℤ),
        (∀ r : ℝ, r0 ≤ r → r < 1 →
          (22 / 1000 : ℝ) * Polynomial.aeval r (polyP0 n) * Real.sqrt (2 * Real.pi / gSaddle n r) ≤
            ∫ θ in (-Real.pi)..Real.pi, (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P *
              Complex.exp (-((fSaddle n r : ℂ) * (θ : ℂ) * Complex.I))).re) →
        0 ≤ P.coeff m := by
      intro P hlb
      set MP : ℝ := 1 + ∑ j ∈ Finset.range (P.natDegree + 1), |(P.coeff j : ℝ)|
      have hMP_pos : 0 < MP := by
        have : 0 ≤ ∑ j ∈ Finset.range (P.natDegree + 1), |(P.coeff j : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        dsimp only [MP]; linarith
      set ε : ℝ := c0 / (4 * Real.pi ^ 2 * MP)
      have hε_pos : 0 < ε := by positivity
      have hcont := Metric.continuousOn_iff.mp (fSaddle_continuousOn n) 1 ⟨by norm_num, le_refl 1⟩ ε hε_pos
      obtain ⟨δ, hδ_pos, hδ⟩ := hcont
      set r : ℝ := max r0 (1 - min (δ / 2) (1 / 100))
      have hr0_le : r0 ≤ r := le_max_left _ _
      have hr1 : r < 1 := by
        dsimp only [r]; rw [max_lt_iff]; refine ⟨by dsimp only [r0]; norm_num, ?_⟩
        have : 0 < min (δ / 2) (1 / 100) := lt_min (by linarith) (by norm_num)
        linarith
      have hrpos : 0 < r := by linarith [show (0 : ℝ) < r0 by dsimp only [r0]; norm_num]
      have hdist : dist r 1 < δ := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        have h1 : 1 - min (δ / 2) (1 / 100) ≤ r := le_max_right _ _
        have h2 : min (δ / 2) (1 / 100) ≤ δ / 2 := min_le_left _ _
        linarith
      have hf_diff : |fSaddle n r - (m : ℝ)| < ε := by
        have h1 := hδ r ⟨by linarith, hr1.le⟩ hdist
        rw [Real.dist_eq, fSaddle_one (by omega), ← hm_eq] at h1
        exact h1
      have hP_bd : ∀ θ : ℝ, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P‖ ≤ MP := by
        intro θ
        rw [Polynomial.aeval_eq_sum_range]
        calc ‖∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j • ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ j‖
            ≤ ∑ j ∈ Finset.range (P.natDegree + 1), ‖P.coeff j • ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ j‖ :=
              norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.range (P.natDegree + 1), |(P.coeff j : ℝ)| := by
              apply Finset.sum_le_sum; intro j _
              rw [zsmul_eq_mul, norm_mul, Complex.norm_intCast, norm_pow, norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg hrpos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
              exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hrpos.le hr1.le)
          _ ≤ MP := by dsimp only [MP]; linarith
      have hdiff_int : |(∫ θ in (-Real.pi)..Real.pi, (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P *
            Complex.exp (-((fSaddle n r : ℂ) * (θ : ℂ) * Complex.I))).re) -
          (∫ θ in (-Real.pi)..Real.pi, (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P *
            Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I))).re)| ≤ c0 / 2 := by
        have hcont1 : Continuous fun θ : ℝ => (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P *
            Complex.exp (-((fSaddle n r : ℂ) * (θ : ℂ) * Complex.I))).re :=
          Complex.continuous_re.comp (((Polynomial.continuous_aeval P).comp
            (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))).mul
            (Complex.continuous_exp.comp (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).neg)))
        have hcont2 : Continuous fun θ : ℝ => (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P *
            Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I))).re :=
          Complex.continuous_re.comp (((Polynomial.continuous_aeval P).comp
            (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))).mul
            (Complex.continuous_exp.comp (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).neg)))
        rw [← intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)]
        have habs := intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume)
          (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)
          (f := fun θ => (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P *
            Complex.exp (-((fSaddle n r : ℂ) * (θ : ℂ) * Complex.I))).re -
            (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P *
            Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I))).re)
        have hpt : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
            |(Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P *
              Complex.exp (-((fSaddle n r : ℂ) * (θ : ℂ) * Complex.I))).re -
             (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P *
              Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I))).re| ≤ MP * (Real.pi * ε) := by
          intro θ hθ
          rw [← Complex.sub_re, ← mul_sub]
          calc |(_ : ℂ).re| ≤ ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P *
                  (Complex.exp (-((fSaddle n r : ℂ) * (θ : ℂ) * Complex.I)) -
                   Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I)))‖ := Complex.abs_re_le_norm _
            _ = ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P‖ *
                  ‖Complex.exp (((-(fSaddle n r * θ) : ℝ) : ℂ) * Complex.I) -
                   Complex.exp (((-((m : ℝ) * θ) : ℝ) : ℂ) * Complex.I)‖ := by
                  have he1 : -((fSaddle n r : ℂ) * (θ : ℂ) * Complex.I) = (((-(fSaddle n r * θ) : ℝ) : ℂ) * Complex.I) := by
                    push_cast; ring
                  have he2 : -((m : ℂ) * (θ : ℂ) * Complex.I) = (((-((m : ℝ) * θ) : ℝ) : ℂ) * Complex.I) := by
                    push_cast; ring
                  rw [norm_mul, he1, he2]
            _ ≤ MP * |-(fSaddle n r * θ) - -((m : ℝ) * θ)| :=
                  mul_le_mul (hP_bd θ) (norm_exp_I_sub_le _ _) (norm_nonneg _) hMP_pos.le
            _ = MP * (|θ| * |fSaddle n r - (m : ℝ)|) := by
                  congr 1; rw [show -(fSaddle n r * θ) - -((m : ℝ) * θ) = -(θ * (fSaddle n r - (m : ℝ))) by ring,
                    abs_neg, abs_mul]
            _ ≤ MP * (Real.pi * ε) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul (abs_le.mpr hθ) hf_diff.le (abs_nonneg _) Real.pi_pos.le) hMP_pos.le
        have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
          (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)
          ((hcont1.sub hcont2).abs.intervalIntegrable (μ := MeasureTheory.volume) _ _)
          (intervalIntegrable_const (μ := MeasureTheory.volume)) hpt
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        simp only [Pi.sub_apply] at hmono
        have hval : (Real.pi - -Real.pi) * (MP * (Real.pi * ε)) = c0 / 2 := by
          dsimp only [ε]; field_simp [Real.pi_pos.ne', hMP_pos.ne']; ring
        linarith only [habs, hmono, hval]
      have hlb_c0 : c0 ≤ (22 / 1000 : ℝ) * Polynomial.aeval r (polyP0 n) * Real.sqrt (2 * Real.pi / gSaddle n r) := by
        have hP_mono : Polynomial.aeval r0 (polyP0 n) ≤ Polynomial.aeval r (polyP0 n) := by
          unfold polyP0; simp only [map_prod, map_add, map_one, map_pow, Polynomial.aeval_X]
          exact Finset.prod_le_prod (fun _ _ => by positivity) fun k _ => by
            have h1 := pow_le_pow_left₀ (by dsimp only [r0]; norm_num) hr0_le k
            have h2 := pow_le_pow_left₀ (by dsimp only [r0]; norm_num) hr0_le (2 * k)
            linarith
        have hsq_mono : Real.sqrt (2 * Real.pi / ((2 / 9 : ℝ) * (n : ℝ) ^ 3)) ≤ Real.sqrt (2 * Real.pi / gSaddle n r) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) (gSaddle_pos hn1 hrpos) (gSaddle_le_n3 hrpos.le))
        dsimp only [c0]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hP_mono (by norm_num)) hsq_mono (Real.sqrt_nonneg _)
          (mul_nonneg (by norm_num) (le_trans hP0_r0.le hP_mono))
      have hlb_r := hlb r hr0_le hr1
      have hlt_int : 0 < ∫ θ in (-Real.pi)..Real.pi, (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P *
          Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I))).re := by
        have := (abs_le.mp hdiff_int).2; linarith
      exact hfrom_int P hrpos hlt_int
    refine ⟨hpoly_close (polyD n) (fun r hr0 hr1 => (saddle_integral_pos h1 h2 h3 h4 hn1 hn2 hr0 hr1).1),
            hpoly_close (polyE n) (fun r hr0 hr1 => le_trans (by
              have hP0_nn : 0 ≤ Polynomial.aeval r (polyP0 n) := by
                unfold polyP0; simp only [map_prod, map_add, map_one, map_pow, Polynomial.aeval_X]
                exact Finset.prod_nonneg fun _ _ => by positivity
              have hnn := mul_nonneg hP0_nn (Real.sqrt_nonneg (2 * Real.pi / gSaddle n r)); nlinarith only [hnn])
              (saddle_integral_pos h1 h2 h3 h4 hn1 hn2 hr0 hr1).2.1),
            hpoly_close (polyF n) (fun r hr0 hr1 => le_trans (by
              have hP0_nn : 0 ≤ Polynomial.aeval r (polyP0 n) := by
                unfold polyP0; simp only [map_prod, map_add, map_one, map_pow, Polynomial.aeval_X]
                exact Finset.prod_nonneg fun _ _ => by positivity
              have hnn := mul_nonneg hP0_nn (Real.sqrt_nonneg (2 * Real.pi / gSaddle n r)); nlinarith only [hnn])
              (saddle_integral_pos h1 h2 h3 h4 hn1 hn2 hr0 hr1).2.2)⟩

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_29233_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 n m hn1 hn2 hle500 hge501
  change (borweinPoly n).coeff (3 * m + 1) ≤ 0
  suffices hB : 0 ≤ (polyB n).coeff m by
    have hEq := polyB_coeff n m; linarith
  rw [polyB_eq_D_add_E n]
  have hB_exp : (Polynomial.X * (1 + Polynomial.X ^ n) * polyD n + polyE n).coeff m =
      (if 1 ≤ m then (polyD n).coeff (m - 1) else 0) +
      (if n + 1 ≤ m then (polyD n).coeff (m - n - 1) else 0) +
      (polyE n).coeff m := by
    have hrew : Polynomial.X * (1 + Polynomial.X ^ n) * polyD n + polyE n =
        Polynomial.X ^ 1 * polyD n + Polynomial.X ^ (n + 1) * polyD n + polyE n := by
      rw [pow_one, pow_succ]; ring
    rw [hrew, Polynomial.coeff_add, Polynomial.coeff_add,
        Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul', show m - (n + 1) = m - n - 1 by omega]
  rw [hB_exp]
  have hD_pal := polyD_deg_and_palindromic (n := n) (by omega)
  have hE_rec := polyE_deg_and_reciprocal (n := n) (by omega)
  have hD_any : ∀ t : ℕ, (n ≤ 500 → 460 ≤ t ∧ (t ≤ n ^ 2 - n - 2 → 460 ≤ n ^ 2 - n - 2 - t)) →
      0 ≤ (polyD n).coeff t := by
    intro t ht
    by_cases hgt : n ^ 2 - n - 2 < t
    · rw [hD_pal.1 t hgt]
    · by_cases hhalf : t ≤ (n ^ 2 - n - 2) / 2
      · by_cases h460 : 460 ≤ t
        · exact (polyDEF_mid_nonneg h1 h2 h3 h4 hn1 hn2 h460 hhalf).1
        · have hn501 : 501 ≤ n := by by_contra hc; have := (ht (by omega)).1; omega
          exact polyD_head_nonneg_500 hn501 (by omega)
      · rw [← hD_pal.2 t (by omega)]
        by_cases h460 : 460 ≤ n ^ 2 - n - 2 - t
        · exact (polyDEF_mid_nonneg h1 h2 h3 h4 hn1 hn2 h460 (by omega)).1
        · have hn501 : 501 ≤ n := by by_contra hc; have := (ht (by omega)).2 (by omega); omega
          exact polyD_head_nonneg_500 hn501 (by omega)
  have h1_nn : 0 ≤ if 1 ≤ m then (polyD n).coeff (m - 1) else 0 := by
    split_ifs with hm1
    · exact hD_any (m - 1) (fun h500 => by have := hle500 h500; exact ⟨by omega, fun _ => by omega⟩)
    · exact le_refl 0
  have h2_nn : 0 ≤ if n + 1 ≤ m then (polyD n).coeff (m - n - 1) else 0 := by
    split_ifs with hmn
    · exact hD_any (m - n - 1) (fun h500 => by have := hle500 h500; exact ⟨by omega, fun _ => by omega⟩)
    · exact le_refl 0
  have h3_nn : 0 ≤ (polyE n).coeff m := by
    by_cases hgt : n ^ 2 - n - 2 < m
    · rw [hE_rec.1 m hgt]
    · by_cases hhalf : m ≤ (n ^ 2 - n - 2) / 2
      · have h460 : 460 ≤ m := by
          by_cases h500 : n ≤ 500
          · have := hle500 h500; omega
          · have := hge501 (by omega); omega
        exact (polyDEF_mid_nonneg h1 h2 h3 h4 hn1 hn2 h460 hhalf).2.1
      · rw [← show n ^ 2 - n - 2 - (n ^ 2 - n - 2 - m) = m by omega, hE_rec.2 (n ^ 2 - n - 2 - m) (by omega)]
        by_cases h460 : 460 ≤ n ^ 2 - n - 2 - m
        · exact (polyDEF_mid_nonneg h1 h2 h3 h4 hn1 hn2 h460 (by omega)).2.2
        · have hn501 : 501 ≤ n := by by_contra hc; have := hle500 (by omega); omega
          exact polyF_head_nonneg_500 hn501 (by omega)
  linarith

end OMA.R_mo_29233_R1_H1_R1_H2_R1


