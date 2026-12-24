import OMAReductions.R_mo_29233_R1_H1_R1

/-!
Proves mo-29233.R1.H1.R1.H1: finite GMP-SWAR kernel verification of the First Borwein Conjecture
for 1 ≤ n ≤ 100 (all k ≤ 3 n^2, using reciprocity from k ≤ 15000) and 1 ≤ n ≤ 500 (k ≤ 3004).
-/

namespace BorweinH1

open Finset Polynomial

/-- The `n`-th Borwein polynomial `∏_{j=0}^{n-1} (1 - X^(3j+1))(1 - X^(3j+2))` over `ℤ`. -/
noncomputable def borweinPoly (n : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.range n, (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * j + 1)) *
    (1 - Polynomial.X ^ (3 * j + 2))

lemma borweinPoly_zero : borweinPoly 0 = 1 := by
  simp [borweinPoly]

lemma borweinPoly_succ (n : ℕ) :
    borweinPoly (n + 1) =
      borweinPoly n * ((1 - Polynomial.X ^ (3 * n + 1)) * (1 - Polynomial.X ^ (3 * n + 2))) := by
  simp [borweinPoly, Finset.prod_range_succ]

lemma coeff_mul_one_sub_X_pow (P : Polynomial ℤ) (d k : ℕ) :
    (P * (1 - Polynomial.X ^ d)).coeff k =
      if k < d then P.coeff k else P.coeff k - P.coeff (k - d) := by
  rw [mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow']
  split_ifs with h1 h2
  · omega
  · simp
  · simp
  · omega

lemma borweinPoly_coeff_eq_zero_of_gt (n k : ℕ) (hk : 3 * n ^ 2 < k) :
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

lemma borweinPoly_reciprocal (n k : ℕ) (hk : k ≤ 3 * n ^ 2) :
    (borweinPoly n).coeff (3 * n ^ 2 - k) = (borweinPoly n).coeff k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ n ih =>
    have hstep' : ∀ (P : Polynomial ℤ) (N d : ℕ),
        (∀ m, N < m → P.coeff m = 0) →
        (∀ m ≤ N, P.coeff (N - m) = P.coeff m) →
        ∀ m ≤ N + d,
          (P * (1 - Polynomial.X ^ d)).coeff (N + d - m) =
            -((P * (1 - Polynomial.X ^ d)).coeff m) := by
      intro P N d hdeg hrec m hm
      rw [coeff_mul_one_sub_X_pow, coeff_mul_one_sub_X_pow]
      have hT1 : P.coeff (N + d - m) = if m < d then 0 else P.coeff (m - d) := by
        split_ifs with hlt
        · exact hdeg _ (by omega)
        · have hmd : m - d ≤ N := by omega
          have heq : N + d - m = N - (m - d) := by omega
          rw [heq, hrec _ hmd]
      have hT2 : (if N + d - m < d then (0 : ℤ) else P.coeff (N + d - m - d)) = P.coeff m := by
        split_ifs with hlt
        · exact (hdeg _ (by omega)).symm
        · have hmN : m ≤ N := by omega
          have heq : N + d - m - d = N - m := by omega
          rw [heq, hrec _ hmN]
      have hLHS : (if N + d - m < d then P.coeff (N + d - m)
          else P.coeff (N + d - m) - P.coeff (N + d - m - d)) =
          P.coeff (N + d - m) - (if N + d - m < d then 0 else P.coeff (N + d - m - d)) := by
        split_ifs <;> ring
      have hRHS : (if m < d then P.coeff m else P.coeff m - P.coeff (m - d)) =
          P.coeff m - (if m < d then 0 else P.coeff (m - d)) := by
        split_ifs <;> ring
      rw [hLHS, hRHS, hT1, hT2]
      ring
    -- Apply hstep' TWICE (negation cancels!):
    have hdeg0 : ∀ m, 3 * n ^ 2 < m → (borweinPoly n).coeff m = 0 :=
      borweinPoly_coeff_eq_zero_of_gt n
    have hdeg1 : ∀ m, 3 * n ^ 2 + (3 * n + 1) < m →
        (borweinPoly n * (1 - Polynomial.X ^ (3 * n + 1))).coeff m = 0 := by
      intro m hm
      rw [coeff_mul_one_sub_X_pow]
      split_ifs with hlt
      · exact hdeg0 m (by omega)
      · rw [hdeg0 m (by omega), hdeg0 (m - (3 * n + 1)) (by omega)]; simp
    have hrec1 : ∀ m ≤ 3 * n ^ 2 + (3 * n + 1),
        (borweinPoly n * (1 - Polynomial.X ^ (3 * n + 1))).coeff (3 * n ^ 2 + (3 * n + 1) - m) =
          -((borweinPoly n * (1 - Polynomial.X ^ (3 * n + 1))).coeff m) :=
      hstep' (borweinPoly n) (3 * n ^ 2) (3 * n + 1) hdeg0 ih
    have hstep_neg : ∀ (P : Polynomial ℤ) (N d : ℕ),
        (∀ m, N < m → P.coeff m = 0) →
        (∀ m ≤ N, P.coeff (N - m) = -(P.coeff m)) →
        ∀ m ≤ N + d,
          (P * (1 - Polynomial.X ^ d)).coeff (N + d - m) =
            (P * (1 - Polynomial.X ^ d)).coeff m := by
      intro P N d hdeg hrec m hm
      rw [coeff_mul_one_sub_X_pow, coeff_mul_one_sub_X_pow]
      have hT1 : P.coeff (N + d - m) = if m < d then 0 else -(P.coeff (m - d)) := by
        split_ifs with hlt
        · exact hdeg _ (by omega)
        · have hmd : m - d ≤ N := by omega
          have heq : N + d - m = N - (m - d) := by omega
          rw [heq, hrec _ hmd]
      have hT2 : (if N + d - m < d then (0 : ℤ) else P.coeff (N + d - m - d)) = -(P.coeff m) := by
        split_ifs with hlt
        · rw [hdeg _ (by omega)]; simp
        · have hmN : m ≤ N := by omega
          have heq : N + d - m - d = N - m := by omega
          rw [heq, hrec _ hmN]
      have hLHS : (if N + d - m < d then P.coeff (N + d - m)
          else P.coeff (N + d - m) - P.coeff (N + d - m - d)) =
          P.coeff (N + d - m) - (if N + d - m < d then 0 else P.coeff (N + d - m - d)) := by
        split_ifs <;> ring
      have hRHS : (if m < d then P.coeff m else P.coeff m - P.coeff (m - d)) =
          P.coeff m - (if m < d then 0 else P.coeff (m - d)) := by
        split_ifs <;> ring
      rw [hLHS, hRHS, hT1, hT2]
      split_ifs <;> ring
    rw [borweinPoly_succ, ← mul_assoc]
    have hN : 3 * (n + 1) ^ 2 = (3 * n ^ 2 + (3 * n + 1)) + (3 * n + 2) := by ring
    rw [hN]
    exact hstep_neg _ (3 * n ^ 2 + (3 * n + 1)) (3 * n + 2) hdeg1 hrec1 k (by omega)

-- ### Module 1B: Proved-Sound GMP-SWAR Kernel Engine

def repPow2 (B val : ℕ) : ℕ → ℕ
  | 0 => val
  | k + 1 =>
    let half := repPow2 B val k
    half + (half <<< (B * (2 ^ k)))

def repNGo (B val : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | rem + 1, k, pos, lrem, acc =>
    if lrem == 0 then acc
    else if lrem % 2 == 1 then
      let blk := repPow2 B val k
      repNGo B val rem (k + 1) (pos + 2 ^ k) (lrem / 2) (acc + (blk <<< (B * pos)))
    else
      repNGo B val rem (k + 1) pos (lrem / 2) acc

def repN (B val L : ℕ) : ℕ :=
  repNGo B val 20 0 0 L 0

def repNon3 (B val L : ℕ) : ℕ :=
  let blk3 := (val <<< B) + (val <<< (2 * B))
  let q := L / 3
  let r := L % 3
  let base := repN (3 * B) blk3 q
  let tail := if r == 2 then (val <<< (B * (3 * q + 1))) else 0
  base + tail

def swarStep (B L d : ℕ) (bias maskMod : ℕ) (E : ℕ) : ℕ :=
  if d ≥ L then E
  else
    let shifted := (E <<< (B * d)) &&& maskMod
    let biasD := bias - (bias &&& ((1 <<< (B * d)) - 1))
    E + biasD - shifted

def swarCheck (onesNon3 topNon3 bitB2All : ℕ) (E : ℕ) : Bool :=
  let safe := (((E >>> 1) ^^^ E) &&& bitB2All) == bitB2All
  let nonpos := ((E - onesNon3) &&& topNon3) == 0
  safe && nonpos

def swarRunPow2 (B L : ℕ) (bias maskMod onesNon3 topNon3 bitB2All : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, j, E =>
    let E1 := swarStep B L (3 * j + 1) bias maskMod E
    let safe1 := (((E1 >>> 1) ^^^ E1) &&& bitB2All) == bitB2All
    if !safe1 then none
    else
      let E2 := swarStep B L (3 * j + 2) bias maskMod E1
      if swarCheck onesNon3 topNon3 bitB2All E2 then some E2 else none
  | k + 1, j, E =>
    match swarRunPow2 B L bias maskMod onesNon3 topNon3 bitB2All k j E with
    | none => none
    | some E' => swarRunPow2 B L bias maskMod onesNon3 topNon3 bitB2All k (j + 2 ^ k) E'

def swarRunGo (B L : ℕ) (bias maskMod onesNon3 topNon3 bitB2All : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | rem + 1, k, nrem, j, E =>
    if nrem == 0 then true
    else if nrem % 2 == 1 then
      match swarRunPow2 B L bias maskMod onesNon3 topNon3 bitB2All k j E with
      | none => false
      | some E' => swarRunGo B L bias maskMod onesNon3 topNon3 bitB2All rem (k + 1) (nrem / 2) (j + 2 ^ k) E'
    else
      swarRunGo B L bias maskMod onesNon3 topNon3 bitB2All rem (k + 1) (nrem / 2) j E

def swarRunN (B L N : ℕ) : Bool :=
  let M := 1 <<< (B - 1)
  let maskMod := (1 <<< (B * L)) - 1
  let bias := repN B M L
  let onesNon3 := repNon3 B 1 L
  let topNon3 := repNon3 B M L
  let bitB2All := repN B (1 <<< (B - 2)) L
  let init := bias + 1
  swarRunGo B L bias maskMod onesNon3 topNon3 bitB2All 12 0 N 0 init

-- #### Soundness proofs for GMP-SWAR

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

private lemma repNon3_eq (B val L : ℕ) (hL : L < 2 ^ 20) :
    repNon3 B val L = ∑ i ∈ Finset.range L, (if i % 3 = 0 then 0 else val) * 2 ^ (B * i) := by
  unfold repNon3
  dsimp only
  have hq : L / 3 < 2 ^ 20 := by omega
  rw [repN_eq (3 * B) _ (L / 3) hq]
  have hdiv : L = 3 * (L / 3) + L % 3 := (Nat.div_add_mod L 3).symm
  have h3 : ∑ i ∈ Finset.range (3 * (L / 3)), (if i % 3 = 0 then 0 else val) * 2 ^ (B * i) =
      ∑ j ∈ Finset.range (L / 3), ((val <<< B) + (val <<< (2 * B))) * 2 ^ (3 * B * j) := by
    induction (L / 3) with
    | zero => simp
    | succ q ih =>
      rw [show 3 * (q + 1) = 3 * q + 3 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have h0 : (3 * q) % 3 = 0 := by omega
      have h1 : (3 * q + 1) % 3 ≠ 0 := by omega
      have h2 : (3 * q + 2) % 3 ≠ 0 := by omega
      simp only [h0, h1, h2, ↓reduceIte, zero_mul, add_zero, shiftLeft_eq_mul_pow, add_mul,
        mul_assoc, ← pow_add]
      rw [show B * (3 * q + 1) = B + 3 * B * q by ring,
          show B * (3 * q + 2) = 2 * B + 3 * B * q by ring]
      ring
  conv_rhs => rw [hdiv, Finset.sum_range_add, h3]
  congr 1
  have hr : L % 3 = 0 ∨ L % 3 = 1 ∨ L % 3 = 2 := by omega
  rcases hr with hr | hr | hr
  · simp [hr]
  · simp [hr]
  · simp [hr, Finset.sum_range_succ, shiftLeft_eq_mul_pow]

/-- Exact base-`2^B` digit extraction for a sum `∑ i < L, f i * 2^(B * i)` with `∀ i < L, f i < 2^B`. -/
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

/-- Encoding invariant connecting packed `Nat` `E` to `P : Polynomial ℤ` on indices `< L`. -/
def Encodes (B L : ℕ) (P : Polynomial ℤ) (E : ℕ) : Prop :=
  ∃ f : ℕ → ℕ,
    E = ∑ i ∈ Finset.range L, f i * 2 ^ (B * i) ∧
    ∀ i < L,
      2 ^ (B - 2) ≤ f i ∧ f i < 3 * 2 ^ (B - 2) ∧
      (f i : ℤ) - (2 ^ (B - 1) : ℤ) = P.coeff i

private lemma safe_mask_iff (B L : ℕ) (hB : 3 ≤ B) (hL : L < 2 ^ 20) (f : ℕ → ℕ)
    (hf : ∀ i < L, f i < 2 ^ B) :
    let E := ∑ i ∈ Finset.range L, f i * 2 ^ (B * i)
    let bitB2All := repN B (1 <<< (B - 2)) L
    (((E >>> 1) ^^^ E) &&& bitB2All) = bitB2All →
    ∀ i < L, 2 ^ (B - 2) ≤ f i ∧ f i < 3 * 2 ^ (B - 2) := by
  intro E bitB2All hsafe i hi
  have hbitAll : bitB2All = ∑ j ∈ Finset.range L, 2 ^ (B - 2) * 2 ^ (B * j) := by
    dsimp [bitB2All]; rw [repN_eq B _ L hL, shiftLeft_eq_mul_pow, one_mul]
  have h1 : (2 ^ (B - 2) : ℕ) < 2 ^ B := Nat.pow_lt_pow_right (by omega) (by omega)
  have ht_mask : bitB2All.testBit (B * i + (B - 2)) = true := by
    rw [hbitAll, packed_testBit B L (fun _ => 2 ^ (B - 2)) (fun _ _ => h1) i (B - 2) hi (by omega)]
    simp
  have ht_eq := congrArg (fun x => x.testBit (B * i + (B - 2))) hsafe
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, ht_mask, Bool.and_true] at ht_eq
  have hidx1 : B * i + (B - 2) + 1 = B * i + (B - 1) := by omega
  rw [show 1 + (B * i + (B - 2)) = B * i + (B - 1) by omega] at ht_eq
  have hb1 : E.testBit (B * i + (B - 1)) = (f i).testBit (B - 1) :=
    packed_testBit B L f hf i (B - 1) hi (by omega)
  have hb2 : E.testBit (B * i + (B - 2)) = (f i).testBit (B - 2) :=
    packed_testBit B L f hf i (B - 2) hi (by omega)
  rw [hb1, hb2] at ht_eq
  -- Top two bits of f i (which is < 2^B = 4 * 2^(B-2)) differ iff 1 <= f i / 2^(B-2) <= 2!
  have hdiv4 : f i / 2 ^ (B - 2) < 4 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have : 4 * 2 ^ (B - 2) = 2 ^ B := by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]; congr 1; omega
    rw [this]; exact hf i hi
  have hbit_hi : (f i).testBit (B - 1) = decide ((f i / 2 ^ (B - 2)) / 2 % 2 = 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq, show B - 1 = (B - 2) + 1 by omega, pow_succ,
        ← Nat.div_div_eq_div_mul]
  have hbit_lo : (f i).testBit (B - 2) = decide ((f i / 2 ^ (B - 2)) % 2 = 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
  rw [hbit_hi, hbit_lo] at ht_eq
  have hq : f i / 2 ^ (B - 2) = 1 ∨ f i / 2 ^ (B - 2) = 2 := by
    generalize hq_def : f i / 2 ^ (B - 2) = q at hdiv4 ht_eq
    have hcases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · simp at ht_eq
    · exact Or.inl rfl
    · exact Or.inr rfl
    · simp at ht_eq
  have hdm := Nat.div_add_mod (f i) (2 ^ (B - 2))
  have hmod := Nat.mod_lt (f i) (by positivity : 0 < 2 ^ (B - 2))
  rcases hq with hq | hq <;> rw [hq] at hdm <;> omega

private lemma encodes_swarStep (B L d : ℕ) (hB : 3 ≤ B) (hL : L < 2 ^ 20)
    (P : Polynomial ℤ) (E : ℕ) (hE : Encodes B L P E) :
    let M := 1 <<< (B - 1)
    let maskMod := (1 <<< (B * L)) - 1
    let bias := repN B M L
    let bitB2All := repN B (1 <<< (B - 2)) L
    let E' := swarStep B L d bias maskMod E
    (((E' >>> 1) ^^^ E') &&& bitB2All) = bitB2All →
    Encodes B L (P * (1 - Polynomial.X ^ d)) E' := by
  intro M maskMod bias bitB2All E' hsafe
  rcases hE with ⟨f, rfl, hf⟩
  have hM : M = 2 ^ (B - 1) := by dsimp [M]; rw [shiftLeft_eq_mul_pow, one_mul]
  have h2Q : 2 ^ (B - 1) = 2 * 2 ^ (B - 2) := by
    rw [show B - 1 = (B - 2) + 1 by omega, pow_succ']
  have h4Q : 2 ^ B = 4 * 2 ^ (B - 2) := by
    have : B = (B - 2) + 2 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  have hf_lt : ∀ i < L, f i < 2 ^ B := fun i hi => by
    have := (hf i hi).2.1; omega
  by_cases hd : d ≥ L
  · have hE' : E' = ∑ i ∈ Finset.range L, f i * 2 ^ (B * i) := by
      dsimp [E', swarStep]; simp [hd]
    refine ⟨f, hE', fun i hi => ?_⟩
    have ⟨h1, h2, h3⟩ := hf i hi
    refine ⟨h1, h2, ?_⟩
    rw [coeff_mul_one_sub_X_pow, if_pos (by omega), h3]
  · push Not at hd
    let g : ℕ → ℕ := fun i => if i < d then f i else f i + 2 ^ (B - 1) - f (i - d)
    have hg_lt : ∀ i < L, g i < 2 ^ B := by
      intro i hi
      dsimp [g]
      split_ifs with hlt
      · exact hf_lt i hi
      · have ⟨ha1, ha2, _⟩ := hf i hi
        have ⟨hb1, hb2, _⟩ := hf (i - d) (by omega)
        omega
    have hbias_eq : bias = ∑ i ∈ Finset.range L, 2 ^ (B - 1) * 2 ^ (B * i) := by
      dsimp [bias]; rw [repN_eq B M L hL, hM]
    have hE'_eq : E' = ∑ i ∈ Finset.range L, g i * 2 ^ (B * i) := by
      dsimp [E', swarStep]
      rw [if_neg (by omega)]
      rw [land_pow_two_sub_one, land_pow_two_sub_one, shiftLeft_eq_mul_pow]
      have hsh : (∑ i ∈ Finset.range L, f i * 2 ^ (B * i)) * 2 ^ (B * d) % 2 ^ (B * L) =
          ∑ i ∈ Finset.range L, (if i < d then 0 else f (i - d)) * 2 ^ (B * i) := by
        have hmul : (∑ i ∈ Finset.range L, f i * 2 ^ (B * i)) * 2 ^ (B * d) =
            ∑ i ∈ Finset.range (L + d), (if i < d then 0 else f (i - d)) * 2 ^ (B * i) := by
          have hsp : Finset.range (L + d) = Finset.range d ∪ Finset.Ico d (L + d) := by
            ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
          have hdj : Disjoint (Finset.range d) (Finset.Ico d (L + d)) := by
            rw [Finset.disjoint_left]; intro i h1 h2
            simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
          rw [hsp, Finset.sum_union hdj]
          have hz : ∑ i ∈ Finset.range d, (if i < d then 0 else f (i - d)) * 2 ^ (B * i) = 0 := by
            apply Finset.sum_eq_zero; intro i hi; simp [Finset.mem_range.mp hi]
          rw [hz, zero_add, Finset.sum_mul]
          apply Finset.sum_bij (fun i _ => i + d)
          · intro i hi; simp only [Finset.mem_range] at hi; simp; omega
          · intro i1 _ i2 _ h; omega
          · intro j hj; simp only [Finset.mem_Ico] at hj
            exact ⟨j - d, Finset.mem_range.mpr (by omega), by omega⟩
          · intro i _
            have hnot : ¬ (i + d < d) := by omega
            simp only [hnot, ↓reduceIte, Nat.add_sub_cancel]
            rw [mul_assoc, ← pow_add]; congr 2; ring
        rw [hmul]
        exact packed_mod_prefix B (L + d) L (fun i => if i < d then 0 else f (i - d))
          (fun i hi => by
            split_ifs with hlt
            · positivity
            · exact hf_lt (i - d) (by omega))
          (by omega)
      have hbd : bias - bias % 2 ^ (B * d) =
          ∑ i ∈ Finset.range L, (if i < d then 0 else 2 ^ (B - 1)) * 2 ^ (B * i) := by
        rw [hbias_eq, packed_mod_prefix B L d (fun _ => 2 ^ (B - 1))
            (fun _ _ => by
              have hpos : 0 < 2 ^ (B - 2) := by positivity
              omega) (by omega)]
        symm
        apply Nat.eq_sub_of_add_eq
        have hsp : Finset.range L = Finset.range d ∪ Finset.Ico d L := by
          ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hdj : Disjoint (Finset.range d) (Finset.Ico d L) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
        conv_rhs => rw [hsp, Finset.sum_union hdj]
        rw [hsp, Finset.sum_union hdj]
        have hz : ∑ i ∈ Finset.range d, (if i < d then 0 else 2 ^ (B - 1)) * 2 ^ (B * i) = 0 := by
          apply Finset.sum_eq_zero; intro i hi; simp [Finset.mem_range.mp hi]
        rw [hz, zero_add, add_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi; simp only [Finset.mem_Ico] at hi
        have : ¬ i < d := by omega
        simp [this]
      rw [hsh, hbd]
      symm
      apply Nat.eq_sub_of_add_eq
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hiL := Finset.mem_range.mp hi
      rw [← add_mul, ← add_mul]
      congr 1
      dsimp [g]
      split_ifs with hlt
      · omega
      · have ⟨ha1, ha2, _⟩ := hf i hiL
        have ⟨hb1, hb2, _⟩ := hf (i - d) (by omega)
        omega
    rw [hE'_eq] at hsafe
    have hsafe_g := safe_mask_iff B L hB hL g hg_lt hsafe
    refine ⟨g, hE'_eq, fun i hi => ?_⟩
    refine ⟨(hsafe_g i hi).1, (hsafe_g i hi).2, ?_⟩
    rw [coeff_mul_one_sub_X_pow]
    dsimp [g]
    split_ifs with hlt
    · exact (hf i hi).2.2
    · have ⟨ha1, ha2, ha3⟩ := hf i hi
      have ⟨hb1, hb2, hb3⟩ := hf (i - d) (by omega)
      have hge : f (i - d) ≤ f i + 2 ^ (B - 1) := by omega
      have hcast : ((f i + 2 ^ (B - 1) - f (i - d) : ℕ) : ℤ) =
          (f i : ℤ) + (2 ^ (B - 1) : ℤ) - (f (i - d) : ℤ) := by
        rw [Int.ofNat_sub hge, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
      rw [hcast]
      linarith

private lemma swarCheck_nonpos (B L : ℕ) (hB : 3 ≤ B) (hL : L < 2 ^ 20)
    (P : Polynomial ℤ) (E : ℕ) (hE : Encodes B L P E) :
    let M := 1 <<< (B - 1)
    let onesNon3 := repNon3 B 1 L
    let topNon3 := repNon3 B M L
    let bitB2All := repN B (1 <<< (B - 2)) L
    swarCheck onesNon3 topNon3 bitB2All E = true →
    ∀ k < L, ¬ 3 ∣ k → P.coeff k ≤ 0 := by
  intro M onesNon3 topNon3 bitB2All hchk k hk hndvd
  rcases hE with ⟨f, rfl, hf⟩
  have hM : M = 2 ^ (B - 1) := by dsimp [M]; rw [shiftLeft_eq_mul_pow, one_mul]
  have h2Q : 2 ^ (B - 1) = 2 * 2 ^ (B - 2) := by
    rw [show B - 1 = (B - 2) + 1 by omega, pow_succ']
  have h4Q : 2 ^ B = 4 * 2 ^ (B - 2) := by
    have : B = (B - 2) + 2 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  have hnonpos : ((∑ i ∈ Finset.range L, f i * 2 ^ (B * i)) - onesNon3) &&& topNon3 = 0 := by
    unfold swarCheck at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    exact hchk.2
  let g : ℕ → ℕ := fun i => if i % 3 = 0 then f i else f i - 1
  have hQpos : 1 ≤ 2 ^ (B - 2) := Nat.one_le_two_pow
  have hsub : (∑ i ∈ Finset.range L, f i * 2 ^ (B * i)) - onesNon3 =
      ∑ i ∈ Finset.range L, g i * 2 ^ (B * i) := by
    dsimp [onesNon3]
    rw [repNon3_eq B 1 L hL]
    symm
    apply Nat.eq_sub_of_add_eq
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hiL := Finset.mem_range.mp hi
    have hfi := (hf i hiL).1
    rw [← add_mul]
    congr 1
    dsimp [g]
    split_ifs <;> omega
  rw [hsub] at hnonpos
  have hg_lt : ∀ i < L, g i < 2 ^ B := by
    intro i hi
    have := (hf i hi).2.1
    dsimp [g]; split_ifs <;> omega
  have htop_eq : topNon3 = ∑ i ∈ Finset.range L, (if i % 3 = 0 then 0 else 2 ^ (B - 1)) * 2 ^ (B * i) := by
    dsimp [topNon3]; rw [repNon3_eq B M L hL, hM]
  have hmod : k % 3 ≠ 0 := fun hm => hndvd (Nat.dvd_of_mod_eq_zero hm)
  have ht := congrArg (fun x => x.testBit (B * k + (B - 1))) hnonpos
  rw [Nat.testBit_and, Nat.zero_testBit] at ht
  have htop_bit : topNon3.testBit (B * k + (B - 1)) = true := by
    rw [htop_eq, packed_testBit B L (fun i => if i % 3 = 0 then 0 else 2 ^ (B - 1))
        (fun i _ => by
          split_ifs
          · positivity
          · omega) k (B - 1) hk (by omega)]
    simp [hmod]
  rw [htop_bit, Bool.and_true, packed_testBit B L g hg_lt k (B - 1) hk (by omega)] at ht
  have hgk_lt : g k < 2 ^ (B - 1) := by
    have hgl := hg_lt k hk
    rw [Nat.testBit_eq_decide_div_mod_eq] at ht
    have hdiv2 : g k / 2 ^ (B - 1) < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      have h2B : 2 * 2 ^ (B - 1) = 2 ^ B := by rw [← pow_succ']; congr 1; omega
      rw [h2B]
      exact hgl
    have hdiv0 : g k / 2 ^ (B - 1) = 0 := by
      generalize hq_def : g k / 2 ^ (B - 1) = q at hdiv2 ht
      have hcases : q = 0 ∨ q = 1 := by omega
      rcases hcases with rfl | rfl
      · rfl
      · simp at ht
    have hdm := Nat.div_add_mod (g k) (2 ^ (B - 1))
    have hmlt := Nat.mod_lt (g k) (by positivity : 0 < 2 ^ (B - 1))
    rw [hdiv0, mul_zero, zero_add] at hdm
    omega
  have hfk_le : f k ≤ 2 ^ (B - 1) := by
    dsimp [g] at hgk_lt
    simp only [hmod, ↓reduceIte] at hgk_lt
    have := (hf k hk).1
    omega
  have hc := (hf k hk).2.2
  have hfk_le_int : (f k : ℤ) ≤ (2 ^ (B - 1) : ℤ) := by exact_mod_cast hfk_le
  linarith

private lemma swarRunPow2_sound (B L : ℕ) (hB : 3 ≤ B) (hL : L < 2 ^ 20)
    (k j E E' : ℕ) (hE : Encodes B L (borweinPoly j) E) :
    let M := 1 <<< (B - 1)
    let maskMod := (1 <<< (B * L)) - 1
    let bias := repN B M L
    let onesNon3 := repNon3 B 1 L
    let topNon3 := repNon3 B M L
    let bitB2All := repN B (1 <<< (B - 2)) L
    swarRunPow2 B L bias maskMod onesNon3 topNon3 bitB2All k j E = some E' →
    Encodes B L (borweinPoly (j + 2 ^ k)) E' ∧
    ∀ n, j < n → n ≤ j + 2 ^ k → ∀ m < L, ¬ 3 ∣ m → (borweinPoly n).coeff m ≤ 0 := by
  intro M maskMod bias onesNon3 topNon3 bitB2All hrun
  induction k generalizing j E E' with
  | zero =>
    unfold swarRunPow2 at hrun
    simp only [Bool.not_eq_true'] at hrun
    split_ifs at hrun with hsafe1 hchk2
    · injection hrun with hE'
      subst hE'
      have hsafe1' : ((((swarStep B L (3 * j + 1) bias maskMod E) >>> 1) ^^^
          swarStep B L (3 * j + 1) bias maskMod E) &&& bitB2All) = bitB2All := by
        simpa [beq_iff_eq] using hsafe1
      have hE1 : Encodes B L (borweinPoly j * (1 - Polynomial.X ^ (3 * j + 1)))
          (swarStep B L (3 * j + 1) bias maskMod E) :=
        encodes_swarStep B L (3 * j + 1) hB hL (borweinPoly j) E hE hsafe1'
      have hsafe2' : ((((swarStep B L (3 * j + 2) bias maskMod (swarStep B L (3 * j + 1) bias maskMod E)) >>> 1) ^^^
          swarStep B L (3 * j + 2) bias maskMod (swarStep B L (3 * j + 1) bias maskMod E)) &&& bitB2All) = bitB2All := by
        unfold swarCheck at hchk2
        simp only [Bool.and_eq_true, beq_iff_eq] at hchk2
        exact hchk2.1
      have hE2 : Encodes B L
          (borweinPoly j * (1 - Polynomial.X ^ (3 * j + 1)) * (1 - Polynomial.X ^ (3 * j + 2)))
          (swarStep B L (3 * j + 2) bias maskMod (swarStep B L (3 * j + 1) bias maskMod E)) :=
        encodes_swarStep B L (3 * j + 2) hB hL _ _ hE1 hsafe2'
      rw [mul_assoc, ← borweinPoly_succ] at hE2
      refine ⟨by simpa using hE2, fun n hn1 hn2 m hm hndvd => ?_⟩
      have hnj : n = j + 1 := by simp at hn2; omega
      subst hnj
      exact swarCheck_nonpos B L hB hL (borweinPoly (j + 1)) _ hE2 hchk2 m hm hndvd
  | succ k ih =>
    unfold swarRunPow2 at hrun
    cases h1 : swarRunPow2 B L bias maskMod onesNon3 topNon3 bitB2All k j E with
    | none => simp [h1] at hrun
    | some Emid =>
      rw [h1] at hrun
      have ⟨hEmid, hle1⟩ := ih j E Emid hE h1
      have ⟨hEfin, hle2⟩ := ih (j + 2 ^ k) Emid E' hEmid hrun
      have hadd : j + 2 ^ k + 2 ^ k = j + 2 ^ (k + 1) := by rw [pow_succ']; ring
      rw [hadd] at hEfin hle2
      refine ⟨hEfin, fun n hn1 hn2 m hm hndvd => ?_⟩
      by_cases hmid : n ≤ j + 2 ^ k
      · exact hle1 n hn1 hmid m hm hndvd
      · exact hle2 n (by omega) hn2 m hm hndvd

private lemma swarRunGo_sound (B L : ℕ) (hB : 3 ≤ B) (hL : L < 2 ^ 20)
    (rem k nrem j E : ℕ) (hn : nrem < 2 ^ rem) (hE : Encodes B L (borweinPoly j) E) :
    let M := 1 <<< (B - 1)
    let maskMod := (1 <<< (B * L)) - 1
    let bias := repN B M L
    let onesNon3 := repNon3 B 1 L
    let topNon3 := repNon3 B M L
    let bitB2All := repN B (1 <<< (B - 2)) L
    swarRunGo B L bias maskMod onesNon3 topNon3 bitB2All rem k nrem j E = true →
    ∀ n, j < n → n ≤ j + nrem * 2 ^ k → ∀ m < L, ¬ 3 ∣ m → (borweinPoly n).coeff m ≤ 0 := by
  intro M maskMod bias onesNon3 topNon3 bitB2All hrun
  induction rem generalizing k nrem j E with
  | zero =>
    have : nrem = 0 := by omega
    subst this; intro n hn1 hn2; omega
  | succ rem ih =>
    unfold swarRunGo at hrun
    by_cases h0 : nrem = 0
    · intro n hn1 hn2; simp [h0] at hn2; omega
    · have h0b : (nrem == 0) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte] at hrun
      have hn' : nrem / 2 < 2 ^ rem := by
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 2)]
        simpa [pow_succ] using hn
      by_cases hodd : nrem % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte] at hrun
        cases h1 : swarRunPow2 B L bias maskMod onesNon3 topNon3 bitB2All k j E with
        | none => simp [h1] at hrun
        | some E' =>
          rw [h1] at hrun
          have ⟨hE', hle1⟩ := swarRunPow2_sound B L hB hL k j E E' hE h1
          have hle2 := ih (k + 1) (nrem / 2) (j + 2 ^ k) E' hn' hE' hrun
          intro n hn1 hn2 m hm hndvd
          have htot : j + 2 ^ k + (nrem / 2) * 2 ^ (k + 1) = j + nrem * 2 ^ k := by
            have : nrem = 2 * (nrem / 2) + 1 := by omega
            conv_rhs => rw [this]
            rw [pow_succ']; ring
          by_cases hmid : n ≤ j + 2 ^ k
          · exact hle1 n hn1 hmid m hm hndvd
          · exact hle2 n (by omega) (by omega) m hm hndvd
      · have hmod0 : nrem % 2 = 0 := by omega
        have hfalse : (nrem % 2 == 1) = false := by simp [hmod0]
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hrun
        have hle := ih (k + 1) (nrem / 2) j E hn' hE hrun
        have heq : (nrem / 2) * 2 ^ (k + 1) = nrem * 2 ^ k := by
          have : nrem = 2 * (nrem / 2) := by omega
          conv_rhs => rw [this]
          rw [pow_succ']; ring
        rw [heq] at hle
        exact hle

theorem swarRunN_sound (B L N : ℕ) (hB : 3 ≤ B) (hL0 : 1 ≤ L) (hL : L < 2 ^ 20) (hN : N < 2 ^ 12)
    (hrun : swarRunN B L N = true) :
    ∀ n, 1 ≤ n → n ≤ N → ∀ k < L, ¬ 3 ∣ k → (borweinPoly n).coeff k ≤ 0 := by
  unfold swarRunN at hrun
  have hinit : Encodes B L (borweinPoly 0) (repN B (1 <<< (B - 1)) L + 1) := by
    let f0 : ℕ → ℕ := fun i => if i = 0 then 2 ^ (B - 1) + 1 else 2 ^ (B - 1)
    have hM : 1 <<< (B - 1) = 2 ^ (B - 1) := by rw [shiftLeft_eq_mul_pow, one_mul]
    have hsum : repN B (1 <<< (B - 1)) L + 1 = ∑ i ∈ Finset.range L, f0 i * 2 ^ (B * i) := by
      rw [repN_eq B _ L hL, hM]
      have hsp : Finset.range L = insert 0 (Finset.Ico 1 L) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsp, Finset.sum_insert (by simp)]
      conv_rhs => rw [Finset.sum_insert (by simp)]
      have hrest : ∑ i ∈ Finset.Ico 1 L, f0 i * 2 ^ (B * i) =
          ∑ i ∈ Finset.Ico 1 L, 2 ^ (B - 1) * 2 ^ (B * i) := by
        apply Finset.sum_congr rfl
        intro i hi; simp only [Finset.mem_Ico] at hi
        dsimp [f0]
        rw [if_neg (by omega)]
      rw [hrest]; dsimp [f0]; simp; ring
    refine ⟨f0, hsum, fun i hi => ?_⟩
    have h2Q : 2 ^ (B - 1) = 2 * 2 ^ (B - 2) := by
      rw [show B - 1 = (B - 2) + 1 by omega, pow_succ']
    have hQ : 2 ≤ 2 ^ (B - 2) := by
      have : 1 ≤ B - 2 := by omega
      calc 2 = 2 ^ 1 := by rfl
        _ ≤ 2 ^ (B - 2) := Nat.pow_le_pow_right (by omega) this
    rw [borweinPoly_zero, Polynomial.coeff_one]
    dsimp [f0]
    split_ifs with h0
    · refine ⟨by omega, by omega, ?_⟩
      push_cast; ring
    · refine ⟨by omega, by omega, ?_⟩
      simp
  have h := swarRunGo_sound B L hB hL 12 0 N 0 _ hN hinit hrun
  intro n hn1 hn2 k hk hndvd
  exact h n (by omega) (by simpa using hn2) k hk hndvd

/-- All `1 ≤ n ≤ 100`, all `k ≤ 15000` (which covers all `k ≤ 3*n^2` via reciprocity!). -/
private lemma swar_full_100_ok : swarRunN 168 15001 100 = true := by decide

/-- All `1 ≤ n ≤ 500`, all `k ≤ 3004` (covers `m ≤ 1000`, hence `m < n + 500` for all `n ≤ 500`). -/
private lemma swar_short_500_ok : swarRunN 96 3005 500 = true := by decide

theorem borwein_le_100 (n k : ℕ) (hn1 : 1 ≤ n) (hn2 : n ≤ 100) (hk : k ≤ 3 * n ^ 2) (h3 : ¬ 3 ∣ k) :
    (borweinPoly n).coeff k ≤ 0 := by
  have hbase := swarRunN_sound 168 15001 100 (by omega) (by omega) (by omega) (by omega) swar_full_100_ok n hn1 hn2
  by_cases hhalf : k ≤ 15000
  · exact hbase k (by omega) h3
  · rw [← borweinPoly_reciprocal n k hk]
    have h3' : ¬ 3 ∣ (3 * n ^ 2 - k) := by
      intro hdvd
      apply h3
      have hadd : k + (3 * n ^ 2 - k) = 3 * n ^ 2 := by omega
      have h3n : 3 ∣ 3 * n ^ 2 := dvd_mul_right 3 _
      have : 3 ∣ (3 * n ^ 2 - (3 * n ^ 2 - k)) := Nat.dvd_sub h3n hdvd
      rwa [show 3 * n ^ 2 - (3 * n ^ 2 - k) = k by omega] at this
    exact hbase (3 * n ^ 2 - k) (by
      have hn3 : 3 * n ^ 2 ≤ 30000 := by nlinarith
      omega) h3'

theorem borwein_short_500 (n k : ℕ) (hn1 : 1 ≤ n) (hn2 : n ≤ 500) (hk : k ≤ 3004) (h3 : ¬ 3 ∣ k) :
    (borweinPoly n).coeff k ≤ 0 :=
  swarRunN_sound 96 3005 500 (by omega) (by omega) (by omega) (by omega) swar_short_500_ok n hn1 hn2 k (by omega) h3

end BorweinH1


theorem OMA.solution : OMA.R_mo_29233_R1_H1_R1.H1 :=
  ⟨BorweinH1.borwein_le_100, BorweinH1.borwein_short_500⟩
