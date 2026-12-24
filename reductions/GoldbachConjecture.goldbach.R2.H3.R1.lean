import OMAReductions.R_GoldbachConjecture_goldbach_R2
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

-- Reduction GoldbachConjecture.goldbach.R2.H3.R1 of step
-- GoldbachConjecture.goldbach.R2.H3
-- Credit: @AB6162

/-!
# A four-block signed Type-II reduction of the long-divisor Möbius tail

The target `R2.H3` bounds the long-divisor tail

`T(n) = sum_{k,c} log(n-kc) * mu(c) * log c`,  `c = (n-x)/k`,  `c > D(n)`.

We split the `x`-range into four blocks (`x <= n/8`, `n/8 < x <= n/4`,
`n/4 < x <= n/2`, `n/2 < x`) and choose a reference logarithm `L_i` on each
block.  For each block,

`T_i = L_i * S_i - C_i`,

where `S_i` is the signed Möbius sum and `C_i` the log-correction.  The two
hypotheses are block-wise signed Type-II bounds; `main` is finite-sum algebra.
-/

namespace OMA.R_GoldbachConjecture_goldbach_R2_H3_R1

open Finset

/-- Blocks 1 and 2: signed Type-II bounds for `x <= n/4`. -/
def H1 : Prop :=
  ∀ n : ℕ, 50000 < n → Even n →
    let D : ℕ := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    let K : ℕ := (n - 1) / (D + 1)
    let Ks : Finset ℕ := (Finset.Icc 1 K).filter (fun k => Nat.Coprime k n)
    let X : ℕ → Finset ℕ := fun k =>
      (Finset.Icc 1 (n - 2)).filter (fun x =>
        Nat.Prime x ∧ Nat.Coprime x n ∧ k ∣ (n - x) ∧ x + k * D < n)
    let b : ℕ → ℕ → ℝ := fun k x =>
      (ArithmeticFunction.moebius ((n - x) / k) : ℝ) *
        Real.log (((n - x) / k : ℕ) : ℝ)
    let S1 : ℝ := ∑ k ∈ Ks, ∑ x ∈ X k, if x ≤ n / 8 then b k x else 0
    let S2 : ℝ := ∑ k ∈ Ks, ∑ x ∈ X k,
      if n / 8 < x ∧ x ≤ n / 4 then b k x else 0
    let L1 : ℝ := Real.log ((n : ℝ) / 20)
    let L2 : ℝ := Real.log (13 * (n : ℝ) / 100)
    let C1 : ℝ := ∑ k ∈ Ks, ∑ x ∈ X k,
      (L1 - Real.log (x : ℝ)) * (if x ≤ n / 8 then b k x else 0)
    let C2 : ℝ := ∑ k ∈ Ks, ∑ x ∈ X k,
      (L2 - Real.log (x : ℝ)) *
        (if n / 8 < x ∧ x ≤ n / 4 then b k x else 0)
    (L1 * S1 ≤ (13 : ℝ) / 200 * n ∧
      -((1 : ℝ) / 50 * n) ≤ C1) ∧
    (L2 * S2 ≤ (1 : ℝ) / 16 * n ∧
      -((1 : ℝ) / 500 * n) ≤ C2)

/-- Blocks 3 and 4: signed Type-II bounds for `n/4 < x <= n-2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 50000 < n → Even n →
    let D : ℕ := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    let K : ℕ := (n - 1) / (D + 1)
    let Ks : Finset ℕ := (Finset.Icc 1 K).filter (fun k => Nat.Coprime k n)
    let X : ℕ → Finset ℕ := fun k =>
      (Finset.Icc 1 (n - 2)).filter (fun x =>
        Nat.Prime x ∧ Nat.Coprime x n ∧ k ∣ (n - x) ∧ x + k * D < n)
    let b : ℕ → ℕ → ℝ := fun k x =>
      (ArithmeticFunction.moebius ((n - x) / k) : ℝ) *
        Real.log (((n - x) / k : ℕ) : ℝ)
    let S3 : ℝ := ∑ k ∈ Ks, ∑ x ∈ X k,
      if n / 4 < x ∧ x ≤ n / 2 then b k x else 0
    let S4 : ℝ := ∑ k ∈ Ks, ∑ x ∈ X k, if n / 2 < x then b k x else 0
    let L3 : ℝ := Real.log (3 * (n : ℝ) / 10)
    let L4 : ℝ := Real.log ((n : ℝ) / 20)
    let C3 : ℝ := ∑ k ∈ Ks, ∑ x ∈ X k,
      (L3 - Real.log (x : ℝ)) *
        (if n / 4 < x ∧ x ≤ n / 2 then b k x else 0)
    let C4 : ℝ := ∑ k ∈ Ks, ∑ x ∈ X k,
      (L4 - Real.log (x : ℝ)) * (if n / 2 < x then b k x else 0)
    (L3 * S3 ≤ (11 : ℝ) / 100 * n ∧
      -((1 : ℝ) / 300 * n) ≤ C3) ∧
    (L4 * S4 ≤ (33 : ℝ) / 200 * n ∧
      -((1 : ℝ) / 20 * n) ≤ C4)

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2.H3 := by
  intro h1 h2 n hn he
  let D : ℕ := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  let K : ℕ := (n - 1) / (D + 1)
  let Ks : Finset ℕ := (Finset.Icc 1 K).filter (fun k => Nat.Coprime k n)
  let X : ℕ → Finset ℕ := fun k =>
    (Finset.Icc 1 (n - 2)).filter (fun x =>
      Nat.Prime x ∧ Nat.Coprime x n ∧ k ∣ (n - x) ∧ x + k * D < n)
  let b : ℕ → ℕ → ℝ := fun k x =>
    (ArithmeticFunction.moebius ((n - x) / k) : ℝ) *
      Real.log (((n - x) / k : ℕ) : ℝ)
  let term : ℕ → ℕ → ℝ := fun k x =>
    Real.log (x : ℝ) * (ArithmeticFunction.moebius ((n - x) / k) : ℝ) *
      Real.log (((n - x) / k : ℕ) : ℝ)
  let T : ℝ := ∑ k ∈ Ks, ∑ x ∈ X k, term k x
  let T1 : ℝ := ∑ k ∈ Ks, ∑ x ∈ X k,
    if x ≤ n / 8 then term k x else 0
  let T2 : ℝ := ∑ k ∈ Ks, ∑ x ∈ X k,
    if n / 8 < x ∧ x ≤ n / 4 then term k x else 0
  let T3 : ℝ := ∑ k ∈ Ks, ∑ x ∈ X k,
    if n / 4 < x ∧ x ≤ n / 2 then term k x else 0
  let T4 : ℝ := ∑ k ∈ Ks, ∑ x ∈ X k,
    if n / 2 < x then term k x else 0
  let S1 : ℝ := ∑ k ∈ Ks, ∑ x ∈ X k, if x ≤ n / 8 then b k x else 0
  let S2 : ℝ := ∑ k ∈ Ks, ∑ x ∈ X k,
    if n / 8 < x ∧ x ≤ n / 4 then b k x else 0
  let S3 : ℝ := ∑ k ∈ Ks, ∑ x ∈ X k,
    if n / 4 < x ∧ x ≤ n / 2 then b k x else 0
  let S4 : ℝ := ∑ k ∈ Ks, ∑ x ∈ X k, if n / 2 < x then b k x else 0
  let L1 : ℝ := Real.log ((n : ℝ) / 20)
  let L2 : ℝ := Real.log (13 * (n : ℝ) / 100)
  let L3 : ℝ := Real.log (3 * (n : ℝ) / 10)
  let L4 : ℝ := Real.log ((n : ℝ) / 20)
  let C1 : ℝ := ∑ k ∈ Ks, ∑ x ∈ X k,
    (L1 - Real.log (x : ℝ)) * (if x ≤ n / 8 then b k x else 0)
  let C2 : ℝ := ∑ k ∈ Ks, ∑ x ∈ X k,
    (L2 - Real.log (x : ℝ)) *
      (if n / 8 < x ∧ x ≤ n / 4 then b k x else 0)
  let C3 : ℝ := ∑ k ∈ Ks, ∑ x ∈ X k,
    (L3 - Real.log (x : ℝ)) *
      (if n / 4 < x ∧ x ≤ n / 2 then b k x else 0)
  let C4 : ℝ := ∑ k ∈ Ks, ∑ x ∈ X k,
    (L4 - Real.log (x : ℝ)) * (if n / 2 < x then b k x else 0)
  have hpart : ∀ (s : Finset ℕ) (f : ℕ → ℝ),
      (∑ x ∈ s, f x) =
        (∑ x ∈ s, if x ≤ n / 8 then f x else 0) +
        (∑ x ∈ s, if n / 8 < x ∧ x ≤ n / 4 then f x else 0) +
        (∑ x ∈ s, if n / 4 < x ∧ x ≤ n / 2 then f x else 0) +
        (∑ x ∈ s, if n / 2 < x then f x else 0) := by
    intro s f
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h1x : x ≤ n / 8
    · have h2x : ¬ (n / 8 < x ∧ x ≤ n / 4) := by omega
      have h3x : ¬ (n / 4 < x ∧ x ≤ n / 2) := by omega
      have h4x : ¬ (n / 2 < x) := by omega
      simp [h1x, h2x, h3x, h4x]
    · by_cases h2x : x ≤ n / 4
      · have hx1 : n / 8 < x := by omega
        have h3x : ¬ (n / 4 < x ∧ x ≤ n / 2) := by omega
        have h4x : ¬ (n / 2 < x) := by omega
        simp [h1x, hx1, h2x, h3x, h4x]
      · by_cases h3x : x ≤ n / 2
        · have hx2 : n / 4 < x := by omega
          have h4x : ¬ (n / 2 < x) := by omega
          simp [h1x, h2x, hx2, h3x, h4x]
        · have hx3 : n / 2 < x := by omega
          simp [h1x, h2x, h3x, hx3]
  have hT : T = T1 + T2 + T3 + T4 := by
    dsimp only [T, T1, T2, T3, T4]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact hpart (X k) (fun x => term k x)
  have hterm : ∀ k x,
      term k x = L1 * b k x - (L1 - Real.log (x : ℝ)) * b k x := by
    intro k x
    dsimp only [term, b]
    ring
  have hT1 : T1 = L1 * S1 - C1 := by
    dsimp only [T1, S1, C1]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ≤ n / 8
    · simp [hx]
      dsimp only [term, b]
      ring
    · simp [hx]
  have hT2 : T2 = L2 * S2 - C2 := by
    dsimp only [T2, S2, C2]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : n / 8 < x ∧ x ≤ n / 4
    · simp [hx]
      dsimp only [term, b]
      ring
    · simp [hx]
  have hT3 : T3 = L3 * S3 - C3 := by
    dsimp only [T3, S3, C3]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : n / 4 < x ∧ x ≤ n / 2
    · simp [hx]
      dsimp only [term, b]
      ring
    · simp [hx]
  have hT4 : T4 = L4 * S4 - C4 := by
    dsimp only [T4, S4, C4]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : n / 2 < x
    · simp [hx]
      dsimp only [term, b]
      ring
    · simp [hx]
  have hb1 := h1 n hn he
  have hb2 := h2 n hn he
  change T ≤ (1 : ℝ) / 2 * n
  rw [hT, hT1, hT2, hT3, hT4]
  nlinarith [hb1.1.1, hb1.1.2, hb1.2.1, hb1.2.2,
    hb2.1.1, hb2.1.2, hb2.2.1, hb2.2.2]

end OMA.R_GoldbachConjecture_goldbach_R2_H3_R1
