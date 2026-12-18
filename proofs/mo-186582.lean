/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @deepqntm (upstream commit 03011fded7fda32c4c4c8a92e9a4abdaeca3dd9f).
Proof from @shubhamphal (PR #225483, commit 0b4d790c981b59eef419bb4c7b8a38cddd8c0b6b).
Source: https://github.com/shubhamphal/open-math-agents/blob/0b4d790c981b59eef419bb4c7b8a38cddd8c0b6b/proofs/mo-186582.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_186582
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

section Mo186582

open Matrix OMA.S_mo_186582

/-! ### Part 1: Explicit K3 lattice gluing `K_18 +_5 A_4*(-5) ≅ E_8(-1)^2 + U^3` -/

private def seidel : Matrix (Fin 6) (Fin 6) ℤ := !![
  0,  1,  1,  1,  1,  1;
  1,  0,  1, -1, -1,  1;
  1,  1,  0,  1, -1, -1;
  1, -1,  1,  0,  1, -1;
  1, -1, -1,  1,  0,  1;
  1,  1, -1, -1,  1,  0]

private lemma seidel_transpose : seidelᵀ = seidel := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma seidel_sq : seidel * seidel = (5 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private def m3A : Matrix (Fin 3) (Fin 3) ℤ := !![
  0,  0,  0;
  0, -2, -1;
  0, -1, -4]

private def m3B : Matrix (Fin 3) (Fin 3) ℤ := !![
   2, -1,  0;
  -1,  0, -1;
   0, -1, -1]

private def m3InvA : Matrix (Fin 3) (Fin 3) ℤ := !![
  -40,  -80,  -55;
  -80, -160, -110;
  -55, -110,  -80]

private def m3InvB : Matrix (Fin 3) (Fin 3) ℤ := !![
  18, 35, 25;
  35, 70, 50;
  25, 50, 35]

private def g18 : Matrix (Fin 18) (Fin 18) ℤ := fun i j =>
  let bi : Fin 3 := ⟨i.val / 6, by omega⟩
  let bj : Fin 3 := ⟨j.val / 6, by omega⟩
  let ri : Fin 6 := ⟨i.val % 6, by omega⟩
  let rj : Fin 6 := ⟨j.val % 6, by omega⟩
  (if ri = rj then m3A bi bj else 0) + m3B bi bj * seidel ri rj

private def g18Inv5 : Matrix (Fin 18) (Fin 18) ℤ := fun i j =>
  let bi : Fin 3 := ⟨i.val / 6, by omega⟩
  let bj : Fin 3 := ⟨j.val / 6, by omega⟩
  let ri : Fin 6 := ⟨i.val % 6, by omega⟩
  let rj : Fin 6 := ⟨j.val % 6, by omega⟩
  (if ri = rj then m3InvA bi bj else 0) + m3InvB bi bj * seidel ri rj

private lemma m3_inv_mul :
    m3InvA * m3A + (5 : ℤ) • (m3InvB * m3B) = (5 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) ∧
    m3InvA * m3B + m3InvB * m3A = 0 := by
  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;> rfl)

private def idx18 (b : Fin 3) (r : Fin 6) : Fin 18 := ⟨6 * b.val + r.val, by omega⟩

private lemma sum_fin18 {α : Type*} [AddCommMonoid α] (f : Fin 18 → α) :
    (∑ k : Fin 18, f k) = ∑ b : Fin 3, ∑ r : Fin 6, f (idx18 b r) := by
  have hbij : Function.Bijective (fun p : Fin 3 × Fin 6 => idx18 p.1 p.2) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨b1, r1⟩ ⟨b2, r2⟩ h
      simp only [idx18, Fin.ext_iff] at h
      ext <;> dsimp <;> omega
    · intro k
      refine ⟨(⟨k.val / 6, by omega⟩, ⟨k.val % 6, by omega⟩), ?_⟩
      simp only [idx18, Fin.ext_iff]; omega
  rw [← Fintype.sum_prod_type']
  exact (Function.Bijective.sum_comp hbij f).symm

private lemma g18_entry (b1 b2 : Fin 3) (r1 r2 : Fin 6) :
    g18 (idx18 b1 r1) (idx18 b2 r2) =
      (if r1 = r2 then m3A b1 b2 else 0) + m3B b1 b2 * seidel r1 r2 := by
  simp only [g18, idx18]
  have hd1 : (6 * b1.val + r1.val) / 6 = b1.val := by omega
  have hd2 : (6 * b2.val + r2.val) / 6 = b2.val := by omega
  have hm1 : (6 * b1.val + r1.val) % 6 = r1.val := by omega
  have hm2 : (6 * b2.val + r2.val) % 6 = r2.val := by omega
  simp [hd1, hd2, hm1, hm2, Fin.ext_iff]

private lemma g18Inv5_entry (b1 b2 : Fin 3) (r1 r2 : Fin 6) :
    g18Inv5 (idx18 b1 r1) (idx18 b2 r2) =
      (if r1 = r2 then m3InvA b1 b2 else 0) + m3InvB b1 b2 * seidel r1 r2 := by
  simp only [g18Inv5, idx18]
  have hd1 : (6 * b1.val + r1.val) / 6 = b1.val := by omega
  have hd2 : (6 * b2.val + r2.val) / 6 = b2.val := by omega
  have hm1 : (6 * b1.val + r1.val) % 6 = r1.val := by omega
  have hm2 : (6 * b2.val + r2.val) % 6 = r2.val := by omega
  simp [hd1, hd2, hm1, hm2, Fin.ext_iff]

private lemma g18Inv5_mul_g18 :
    g18Inv5 * g18 = (5 : ℤ) • (1 : Matrix (Fin 18) (Fin 18) ℤ) := by
  ext i j
  have hi : i = idx18 ⟨i.val / 6, by omega⟩ ⟨i.val % 6, by omega⟩ := by
    simp only [idx18, Fin.ext_iff]; omega
  have hj : j = idx18 ⟨j.val / 6, by omega⟩ ⟨j.val % 6, by omega⟩ := by
    simp only [idx18, Fin.ext_iff]; omega
  rw [hi, hj]
  set b1 : Fin 3 := ⟨i.val / 6, by omega⟩
  set r1 : Fin 6 := ⟨i.val % 6, by omega⟩
  set b2 : Fin 3 := ⟨j.val / 6, by omega⟩
  set r2 : Fin 6 := ⟨j.val % 6, by omega⟩
  rw [Matrix.mul_apply, sum_fin18]
  simp_rw [g18Inv5_entry, g18_entry]
  have hss : (∑ r : Fin 6, seidel r1 r * seidel r r2) = if r1 = r2 then 5 else 0 := by
    have h := congr_fun (congr_fun seidel_sq r1) r2
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have hstep : ∀ b : Fin 3,
      (∑ r : Fin 6, ((if r1 = r then m3InvA b1 b else 0) + m3InvB b1 b * seidel r1 r) *
        ((if r = r2 then m3A b b2 else 0) + m3B b b2 * seidel r r2)) =
      (if r1 = r2 then m3InvA b1 b * m3A b b2 + 5 * (m3InvB b1 b * m3B b b2) else 0) +
      (m3InvA b1 b * m3B b b2 + m3InvB b1 b * m3A b b2) * seidel r1 r2 := by
    intro b
    have hexp : ∀ r : Fin 6,
        ((if r1 = r then m3InvA b1 b else 0) + m3InvB b1 b * seidel r1 r) *
        ((if r = r2 then m3A b b2 else 0) + m3B b b2 * seidel r r2) =
        (if r1 = r then (if r = r2 then m3InvA b1 b * m3A b b2 else 0) else 0) +
        (if r1 = r then m3InvA b1 b * m3B b b2 * seidel r r2 else 0) +
        (if r = r2 then m3InvB b1 b * m3A b b2 * seidel r1 r else 0) +
        m3InvB b1 b * m3B b b2 * (seidel r1 r * seidel r r2) := by
      intro r; split_ifs <;> ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hss]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    split_ifs <;> ring
  simp_rw [hstep, Finset.sum_add_distrib, ← Finset.sum_mul]
  have h1 := congr_fun (congr_fun m3_inv_mul.1 b1) b2
  have h2 := congr_fun (congr_fun m3_inv_mul.2 b1) b2
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.zero_apply, smul_eq_mul, Finset.mul_sum] at h1 h2
  have hidx : idx18 b1 r1 = idx18 b2 r2 ↔ b1 = b2 ∧ r1 = r2 := by
    simp only [idx18, Fin.ext_iff]; omega
  rw [← Finset.sum_add_distrib] at h1 h2
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hidx, h2, zero_mul, add_zero]
  by_cases hr : r1 = r2
  · simp only [hr, ↓reduceIte, and_true]; exact h1
  · simp [hr]

private def g4 : Matrix (Fin 4) (Fin 4) ℤ := fun i j =>
  if i = j then -4 else 1

private lemma g4_no_minus_two (y : Fin 4 → ℤ) : dotProduct y (g4 *ᵥ y) ≠ -2 := by
  intro h
  have hexp : dotProduct y (g4 *ᵥ y) =
      (y 0 + y 1 + y 2 + y 3) ^ 2 - 5 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) := by
    simp only [dotProduct, mulVec, g4, Fin.sum_univ_four, Fin.isValue, ↓reduceIte,
      show (0 : Fin 4) ≠ 1 by omega, show (0 : Fin 4) ≠ 2 by omega,
      show (0 : Fin 4) ≠ 3 by omega, show (1 : Fin 4) ≠ 0 by omega,
      show (1 : Fin 4) ≠ 2 by omega, show (1 : Fin 4) ≠ 3 by omega,
      show (2 : Fin 4) ≠ 0 by omega, show (2 : Fin 4) ≠ 1 by omega,
      show (2 : Fin 4) ≠ 3 by omega, show (3 : Fin 4) ≠ 0 by omega,
      show (3 : Fin 4) ≠ 1 by omega, show (3 : Fin 4) ≠ 2 by omega]
    ring
  rw [hexp] at h
  have hcs : 4 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) - (y 0 + y 1 + y 2 + y 3) ^ 2 =
      (y 0 - y 1) ^ 2 + (y 0 - y 2) ^ 2 + (y 0 - y 3) ^ 2 +
      (y 1 - y 2) ^ 2 + (y 1 - y 3) ^ 2 + (y 2 - y 3) ^ 2 := by ring
  have hnn : 0 ≤ 4 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) - (y 0 + y 1 + y 2 + y 3) ^ 2 := by
    rw [hcs]; positivity
  set s := y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2
  set t := y 0 + y 1 + y 2 + y 3
  have hs2 : s ≤ 2 := by linarith
  have hs0 : 0 ≤ s := by positivity
  have ht : t ^ 2 = 5 * s - 2 := by linarith
  interval_cases s
  · nlinarith
  · have ht1 : -2 ≤ t := by nlinarith
    have ht2 : t ≤ 2 := by nlinarith
    interval_cases t <;> omega
  · have ht1 : -3 ≤ t := by nlinarith
    have ht2 : t ≤ 3 := by nlinarith
    interval_cases t <;> omega

private def g0 : Matrix (Fin 22) (Fin 22) ℤ := fun i j =>
  if hi : i.val < 18 then
    if hj : j.val < 18 then g18 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
  else
    if hj : j.val < 18 then 0 else g4 ⟨i.val - 18, by omega⟩ ⟨j.val - 18, by omega⟩

private lemma g0_transpose : g0ᵀ = g0 := by
  ext i j
  simp only [transpose_apply, g0]
  by_cases hi : i.val < 18 <;> by_cases hj : j.val < 18
  · simp only [hi, hj, ↓reduceDIte, g18]
    have hA : m3A ⟨j.val / 6, by omega⟩ ⟨i.val / 6, by omega⟩ =
        m3A ⟨i.val / 6, by omega⟩ ⟨j.val / 6, by omega⟩ := by
      generalize (⟨i.val / 6, by omega⟩ : Fin 3) = a
      generalize (⟨j.val / 6, by omega⟩ : Fin 3) = b
      fin_cases a <;> fin_cases b <;> rfl
    have hB : m3B ⟨j.val / 6, by omega⟩ ⟨i.val / 6, by omega⟩ =
        m3B ⟨i.val / 6, by omega⟩ ⟨j.val / 6, by omega⟩ := by
      generalize (⟨i.val / 6, by omega⟩ : Fin 3) = a
      generalize (⟨j.val / 6, by omega⟩ : Fin 3) = b
      fin_cases a <;> fin_cases b <;> rfl
    have hS : seidel ⟨j.val % 6, by omega⟩ ⟨i.val % 6, by omega⟩ =
        seidel ⟨i.val % 6, by omega⟩ ⟨j.val % 6, by omega⟩ := by
      have := congr_fun (congr_fun seidel_transpose ⟨i.val % 6, by omega⟩) ⟨j.val % 6, by omega⟩
      simpa using this
    rw [hA, hB, hS]
    by_cases hr : (⟨j.val % 6, by omega⟩ : Fin 6) = ⟨i.val % 6, by omega⟩
    · rw [if_pos hr, if_pos hr.symm]
    · have hr' : (⟨i.val % 6, by omega⟩ : Fin 6) ≠ ⟨j.val % 6, by omega⟩ := fun h => hr h.symm
      simp [hr, hr']
  · simp [hi, hj]
  · simp [hi, hj]
  · simp only [hi, hj, ↓reduceDIte, g4]
    by_cases h : (⟨j.val - 18, by omega⟩ : Fin 4) = ⟨i.val - 18, by omega⟩
    · simp [h]
    · have h' : (⟨i.val - 18, by omega⟩ : Fin 4) ≠ ⟨j.val - 18, by omega⟩ := fun e => h e.symm
      simp [h, h']

private def glueVec : Fin 3 → Fin 22 → ℤ
  | 0 => ![-2,  1, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,  1,  1, -2]
  | 1 => ![-1,  2,  2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2,  0,  1]
  | 2 => ![-2, -2,  1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2,  2, -2, -2]

private def bMat : Matrix (Fin 22) (Fin 22) ℤ := fun i j =>
  if h : 3 ≤ j.val ∧ j.val < 6 then glueVec ⟨j.val - 3, by omega⟩ i
  else if i = j then 5 else 0

private def bAdj : Matrix (Fin 22) (Fin 22) ℤ := fun i j =>
  if 3 ≤ i.val ∧ i.val < 6 then (if i = j then 5 else 0)
  else if h : 3 ≤ j.val ∧ j.val < 6 then -glueVec ⟨j.val - 3, by omega⟩ i
  else if i = j then 1 else 0

private lemma bMat_mul_bAdj : bMat * bAdj = (5 : ℤ) • (1 : Matrix (Fin 22) (Fin 22) ℤ) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : 3 ≤ i.val ∧ i.val < 6
  · have hsub : ∀ k : Fin 22, bMat i k * bAdj k j = if k = i then bAdj i j else 0 := by
      intro k
      by_cases hk : 3 ≤ k.val ∧ k.val < 6
      · have hbm : bMat i k = glueVec ⟨k.val - 3, by omega⟩ i := dif_pos hk
        rw [hbm]
        have hg : glueVec ⟨k.val - 3, by omega⟩ i = if k = i then 1 else 0 := by
          rcases i with ⟨iv, hiv⟩; rcases k with ⟨kv, hkv⟩
          rcases hi with ⟨hi1, hi2⟩; rcases hk with ⟨hk1, hk2⟩
          simp only [Fin.ext_iff] at hi1 hi2 hk1 hk2 ⊢
          interval_cases iv <;> interval_cases kv <;> rfl
        rw [hg]; split_ifs with hki
        · subst hki; ring
        · ring
      · have hne : i ≠ k := fun e => hk (e ▸ hi)
        have hne' : k ≠ i := hne.symm
        simp [bMat, hk, hne, hne']
    simp_rw [hsub]
    simp [bAdj, hi, Matrix.one_apply, eq_comm]
  · by_cases hj : 3 ≤ j.val ∧ j.val < 6
    · have hsum : (∑ k : Fin 22, bMat i k * bAdj k j) =
          bMat i i * bAdj i j + bMat i j * bAdj j j := by
        rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin 22)))]
        · rw [Finset.sum_pair (fun (e : i = j) => hi (e.symm ▸ hj))]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          by_cases hk3 : 3 ≤ k.val ∧ k.val < 6
          · simp [bAdj, hk3, hk.2]
          · simp [bMat, hk3, Ne.symm hk.1]
      rw [hsum]
      have hij : i ≠ j := fun e => hi (e.symm ▸ hj)
      simp [bMat, bAdj, hi, hj, hij]; ring
    · have hsub : ∀ k : Fin 22, bMat i k * bAdj k j = if k = i then 5 * bAdj i j else 0 := by
        intro k
        by_cases hk : 3 ≤ k.val ∧ k.val < 6
        · have hkj : k ≠ j := fun e => hj (e.symm ▸ hk)
          have hki : k ≠ i := fun e => hi (e.symm ▸ hk)
          simp [bAdj, hk, hkj, hki]
        · by_cases hki : k = i
          · subst hki; simp [bMat, hk]
          · simp [bMat, hk, Ne.symm hki, hki]
      simp_rw [hsub]
      simp [bAdj, hi, hj, Matrix.one_apply]

private lemma bAdj_mul_bMat : bAdj * bMat = (5 : ℤ) • (1 : Matrix (Fin 22) (Fin 22) ℤ) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private def gL : Matrix (Fin 22) (Fin 22) ℤ := !![   0,  2,  2,  0,  2,  0,  0, -1, -1, -1, -1, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   2,  0,  2, -2,  0,  0, -1,  0, -1,  1,  1, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   2,  2,  0,  0,  0, -2, -1, -1,  0, -1,  1,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0, -2,  0, -2,  0,  0,  0,  1,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1, -1,  2;
   2,  0,  0,  0, -2,  0, -1,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0, -1,  2,  0, -1;
   0,  0, -2,  0,  0, -4,  0,  0,  1,  0,  0,  1,  0,  0,  0,  0,  0,  0, -2, -2,  2,  2;
   0, -1, -1,  0, -1,  0, -2,  0,  0,  0,  0,  0, -1, -1, -1, -1, -1, -1,  0,  0,  0,  0;
  -1,  0, -1,  1,  0,  0,  0, -2,  0,  0,  0,  0, -1, -1, -1,  1,  1, -1,  0,  0,  0,  0;
  -1, -1,  0,  0,  0,  1,  0,  0, -2,  0,  0,  0, -1, -1, -1, -1,  1,  1,  0,  0,  0,  0;
  -1,  1, -1,  1,  0,  0,  0,  0,  0, -2,  0,  0, -1,  1, -1, -1, -1,  1,  0,  0,  0,  0;
  -1,  1,  1,  0,  1,  0,  0,  0,  0,  0, -2,  0, -1,  1,  1, -1, -1, -1,  0,  0,  0,  0;
  -1, -1,  1,  0,  0,  1,  0,  0,  0,  0,  0, -2, -1, -1,  1,  1, -1, -1,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0, -1, -1, -1, -1, -1, -1, -4, -1, -1, -1, -1, -1,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0, -1, -1, -1,  1,  1, -1, -1, -4, -1,  1,  1, -1,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0, -1, -1, -1, -1,  1,  1, -1, -1, -4, -1,  1,  1,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0, -1,  1, -1, -1, -1,  1, -1,  1, -1, -4, -1,  1,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0, -1,  1,  1, -1, -1, -1, -1,  1,  1, -1, -4, -1,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0, -1, -1,  1,  1, -1, -1, -1, -1,  1,  1, -1, -4,  0,  0,  0,  0;
   0,  0,  0,  0, -1, -2,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -4,  1,  1,  1;
   0,  0,  0, -1,  2, -2,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1, -4,  1,  1;
   0,  0,  0, -1,  0,  2,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  1, -4,  1;
   0,  0,  0,  2, -1,  2,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  1,  1, -4]

private def wMat : Matrix (Fin 22) (Fin 22) ℤ := !![
  0, -17, -27, 0, -10, -10, 8, 0, 15, 19, -9, 9, 14, 3, 7, 11, 14, -8, -12, -2, 0, 12;
  0, -34, -55, 0, -19, -21, 17, 0, 31, 39, -20, 18, 29, 6, 16, 23, 29, -17, -24, -5, 0, 25;
  0, -43, -70, 0, -24, -28, 21, 0, 40, 49, -26, 23, 37, 7, 20, 29, 36, -22, -32, -6, 0, 33;
  0, -33, -53, 0, -19, -21, 15, 0, 30, 37, -19, 17, 27, 4, 15, 22, 27, -17, -24, -4, 0, 25;
  0, -25, -40, 0, -14, -17, 11, 0, 23, 27, -16, 13, 19, 3, 12, 16, 19, -14, -19, -3, 0, 20;
  0, -20, -31, 0, -11, -13, 8, 0, 18, 21, -12, 10, 14, 2, 9, 12, 14, -11, -14, -3, 0, 15;
  0, -16, -25, 0, -9, -9, 8, 0, 14, 19, -9, 8, 13, 2, 7, 10, 14, -8, -11, -2, 0, 11;
  0, -29, -47, 0, -16, -18, 15, 0, 27, 34, -17, 15, 26, 5, 14, 20, 25, -15, -21, -4, 0, 22;
  0, 10, 18, 0, 6, 4, -7, 0, -9, -17, 5, -6, -15, -2, -4, -8, -15, 4, 7, 1, 0, -6;
  0, 16, 29, 0, 10, 7, -11, 0, -15, -26, 7, -10, -23, -3, -5, -13, -24, 6, 11, 2, 0, -10;
  0, 22, 40, 0, 13, 11, -16, 0, -22, -36, 12, -13, -33, -5, -9, -19, -33, 9, 17, 3, 0, -15;
  0, 16, 28, 0, 9, 8, -11, 0, -17, -25, 10, -9, -23, -4, -7, -14, -22, 8, 12, 2, 0, -11;
  0, 9, 16, 0, 6, 3, -7, 0, -9, -16, 4, -5, -15, -2, -3, -9, -15, 3, 7, 0, 0, -5;
  0, 4, 7, 0, 3, 1, -3, 0, -4, -7, 1, -2, -7, -1, -1, -4, -7, 1, 3, 0, 0, -2;
  0, 3, 6, 0, 2, 1, -3, 0, -3, -6, 1, -2, -6, -1, -1, -3, -6, 0, 2, 0, 0, -2;
  0, 10, 18, 0, 6, 5, -7, 0, -10, -16, 6, -6, -15, -3, -4, -8, -15, 4, 8, 1, 0, -7;
  1, 2, 3, -1, 2, 0, 0, 1, -1, -1, -1, -1, 1, 1, 1, -1, -1, 1, 0, 0, 0, 0;
  0, 2, 2, 0, 2, 0, 0, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 4, 4, 1, 0, 4, -1, 0, -4, -2, 5, -1, -1, -1, -3, -2, 0, 4, 3, 2, 0, -5;
  0, 4, 6, -1, 2, 4, -1, 0, -5, -2, 4, -2, -1, -1, -3, -2, 0, 4, 3, 1, -1, -3;
  0, 16, 28, 0, 10, 6, -11, 0, -14, -24, 7, -9, -19, -3, -7, -12, -20, 6, 10, 1, 2, -10;
  0, 10, 16, 0, 5, 6, -6, 0, -9, -13, 6, -5, -10, -2, -5, -7, -10, 5, 7, 2, -1, -7]

private def qMat : Matrix (Fin 22) (Fin 22) ℤ := !![
  1, 0, -1, -2, 2, 4, -4, -1, 2, -2, 0, 3, -3, -1, 0, 0, 1, 1, -1, -2, -2, -2;
  1, 2, -2, -4, 4, 2, -1, 1, 0, 1, -1, -2, 2, -2, -1, 2, 0, 0, 2, 2, 1, 0;
  3, 5, -8, -3, 1, 0, 6, 9, -3, 2, -5, 1, 0, 5, -4, 3, 0, 0, 1, 1, 6, 11;
  4, 1, -6, -3, 3, 7, -6, 3, 3, 0, -4, 5, -6, 6, -1, -1, 0, 0, -1, -2, -1, 0;
  -9, -2, 6, 3, -6, 0, -1, 0, 2, -4, 6, 3, -5, 1, 5, -7, 0, 0, -1, -1, -2, -3;
  -3, 1, 2, -7, 6, 6, -7, -3, 1, -2, 2, 3, -3, -7, 0, 0, 0, 0, -1, -1, -3, -5;
  4, -3, 2, 2, 1, -3, 0, -5, 0, 1, -1, -2, 3, -2, -1, 3, 0, 0, -1, -1, -2, -3;
  0, -3, 2, 2, 0, 2, -6, -4, 4, -1, 1, 1, -3, 2, 3, -3, 0, -1, -1, -1, -4, -7;
  -5, 2, 1, -2, -1, 0, 3, 3, -1, -1, 2, 0, 0, -2, 0, -1, 0, 0, 1, 1, 2, 3;
  1, 3, -5, -3, 1, 3, 1, 6, 0, 1, -2, 0, -1, 4, -1, 0, 0, 0, 2, 2, 3, 4;
  -4, 2, -1, 0, -3, -1, 4, 6, -1, -1, 1, 1, -1, 2, 1, -2, 0, 0, 1, 1, 3, 5;
  -2, 6, -5, -5, 1, 0, 6, 9, -4, 0, -2, 2, -1, 2, -3, 2, 0, 0, 1, 1, 6, 11;
  3, -2, 1, 2, 0, -2, 0, -3, -1, 1, -1, -1, 2, -1, -1, 2, 0, 0, -1, -1, -1, -1;
  0, 1, -2, 0, -1, 1, 0, 3, 1, 0, 0, 0, -1, 3, 1, -2, 0, 0, 1, 1, 1, 1;
  -4, 4, -2, -2, -1, -1, 5, 6, -3, 0, 0, 1, 0, 0, -1, 0, 0, 0, 1, 1, 4, 7;
  1, 1, -2, -1, 1, 2, -2, 1, 1, 0, -1, 1, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0;
  -3, 1, 0, 1, -2, -1, 2, 2, 0, -1, 1, 1, -1, 1, 1, -2, 0, 0, 0, 0, 1, 2;
  -1, 1, 0, -2, 1, 2, -1, 0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0;
  3, -1, -1, 3, -1, -2, 1, -1, 0, 1, -1, -2, 2, 2, -1, 1, 0, 0, 0, 0, 0, 0;
  -3, -2, 3, 5, -5, -4, 3, 0, 0, -1, 3, -1, 0, 2, 2, -3, 0, 0, 0, 0, 0, 0;
  -2, 0, 2, -2, 2, 1, -2, -2, 0, -1, 2, 0, 0, -4, 0, 0, 0, 0, 0, 0, -1, -3;
  2, 2, -4, -5, 5, 5, -4, 2, 1, 0, -2, 2, -2, 0, -2, 1, 0, 0, 0, 0, 0, 0]

private lemma matrix22_eq_of_rows (A B : Matrix (Fin 22) (Fin 22) ℤ)
    (h : ∀ i : Fin 22, (fun j => A i j) = (fun j => B i j)) : A = B := by
  ext i j; exact congr_fun (h i) j

private lemma bMat_g0_bMat : bMatᵀ * g0 * bMat = (25 : ℤ) • gL := by
  ext i j
  have h1 : (bMatᵀ * g0 * bMat) i j =
      ∑ a : Fin 22, bMat a i * ∑ b : Fin 22, g0 a b * bMat b j := by
    simp only [Matrix.mul_apply, transpose_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  rw [h1]
  fin_cases i <;> fin_cases j <;> rfl

private lemma wMat_mul_qMat : wMat * qMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma qMat_mul_wMat : qMat * wMat = 1 :=
  mul_eq_one_comm.mp wMat_mul_qMat

private def gLQ : Matrix (Fin 22) (Fin 22) ℤ := !![
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
  0, 8, -10, -2, -3, -1, 12, 15, -4, 0, -2, -1, 2, 4, -2, 2, 2, 2, 4, 4, 10, 16;
  -1, 13, -15, -4, -4, -3, 19, 24, -7, 0, -5, 0, 3, 8, -5, 4, 2, 3, 6, 4, 16, 28;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, 0, 0;
  1, 4, -6, 0, -2, -1, 7, 8, -2, -1, -1, 1, 0, 2, -1, 1, 2, 2, 2, 0, 5, 10;
  -1, 4, -4, -3, 0, 0, 5, 8, -1, 1, -2, -2, 3, 2, -1, 1, 0, 0, 4, 4, 6, 6;
  1, -5, 5, 2, 1, 3, -8, -9, 3, -1, 3, -1, 0, -4, 3, -2, 0, 0, -1, -1, -6, -11;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0;
  1, -7, 8, 3, 2, 1, -10, -14, 3, -1, 2, 3, -3, -4, 2, -2, -1, -1, -5, -4, -9, -14;
  1, -10, 12, 2, 4, 4, -17, -19, 8, -1, 5, -2, 0, -8, 5, -4, -1, -1, -2, -2, -13, -24;
  -2, 5, -4, -4, 1, -1, 6, 8, -3, 3, -1, -4, 3, 3, -1, 0, -1, -1, 4, 5, 6, 7;
  0, -4, 4, 2, 1, 1, -6, -7, 2, 1, 1, 0, -1, -3, 2, -1, -1, -1, -2, -1, -5, -9;
  1, -7, 8, 2, 3, 4, -12, -15, 7, -2, 5, -2, 0, -7, 5, -3, 0, 1, -1, -1, -10, -19;
  0, -2, 1, 2, 0, 1, -2, -3, 1, -1, 0, 1, -1, -1, 1, 1, 0, 1, -1, -1, -2, -3;
  2, -5, 5, 2, 0, 1, -5, -8, 3, -3, 2, 2, -2, -2, 1, -1, 0, 1, -3, -3, -5, -7;
  1, -6, 7, 1, 2, 2, -8, -11, 3, -1, 3, 0, 0, -4, 2, -3, 0, -1, -2, -2, -7, -12;
  1, -8, 9, 1, 3, 5, -14, -14, 6, 0, 5, -4, 1, -7, 5, -3, 0, -1, 0, 0, -10, -20;
  -1, 4, -5, -2, 0, 0, 5, 8, -2, 1, 0, -4, 3, 1, 1, 1, 0, 1, 4, 4, 5, 6;
  0, 4, -5, -3, 0, -2, 8, 10, -3, 2, -3, 0, 1, 3, -1, 1, 0, 0, 3, 3, 7, 10;
  -1, 2, -1, -1, -1, 1, 1, 2, 0, 0, -1, -1, 2, 0, 0, 1, 0, 0, 1, 2, 2, 1;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 2;
  1, -5, 6, 3, 0, 1, -7, -11, 2, -1, 2, 2, -3, -3, 2, -1, 0, 0, -3, -5, -7, -10]

private lemma sum22_expand (f : Fin 22 → ℤ) :
    (∑ k : Fin 22, f k) =
      ((f 0 + f 1 + f 2 + f 3 + f 4) + (f 5 + f 6 + f 7 + f 8 + f 9 + f 10)) +
      ((f 11 + f 12 + f 13 + f 14 + f 15) + (f 16 + f 17 + f 18 + f 19 + f 20 + f 21)) := by
  iterate 22 rw [Fin.sum_univ_castSucc]
  rw [Fin.sum_univ_zero]
  change (((((((((((((((((((((0 + f 0) + f 1) + f 2) + f 3) + f 4) + f 5) + f 6) + f 7) +
    f 8) + f 9) + f 10) + f 11) + f 12) + f 13) + f 14) + f 15) + f 16) + f 17) + f 18) +
    f 19) + f 20) + f 21 = _
  ring

private lemma mat22_eq_tuples (A B : Matrix (Fin 22) (Fin 22) ℤ)
    (h : ∀ i : Fin 22,
      (A i 0, A i 1, A i 2, A i 3, A i 4, A i 5, A i 6, A i 7, A i 8, A i 9, A i 10,
       A i 11, A i 12, A i 13, A i 14, A i 15, A i 16, A i 17, A i 18, A i 19, A i 20, A i 21) =
      (B i 0, B i 1, B i 2, B i 3, B i 4, B i 5, B i 6, B i 7, B i 8, B i 9, B i 10,
       B i 11, B i 12, B i 13, B i 14, B i 15, B i 16, B i 17, B i 18, B i 19, B i 20, B i 21)) :
    A = B := by
  ext i j
  have hi := h i
  simp only [Prod.mk.injEq] at hi
  fin_cases j <;> tauto

private def mat22MulEntry (A B : Matrix (Fin 22) (Fin 22) ℤ) (i j : Fin 22) : ℤ :=
  ((A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j + A i 4 * B 4 j) +
   (A i 5 * B 5 j + A i 6 * B 6 j + A i 7 * B 7 j + A i 8 * B 8 j + A i 9 * B 9 j +
    A i 10 * B 10 j)) +
  ((A i 11 * B 11 j + A i 12 * B 12 j + A i 13 * B 13 j + A i 14 * B 14 j +
    A i 15 * B 15 j) +
   (A i 16 * B 16 j + A i 17 * B 17 j + A i 18 * B 18 j + A i 19 * B 19 j +
    A i 20 * B 20 j + A i 21 * B 21 j))

private lemma mat22_mul_fast (A B C : Matrix (Fin 22) (Fin 22) ℤ)
    (h : ∀ i : Fin 22,
      (mat22MulEntry A B i 0, mat22MulEntry A B i 1, mat22MulEntry A B i 2,
       mat22MulEntry A B i 3, mat22MulEntry A B i 4, mat22MulEntry A B i 5,
       mat22MulEntry A B i 6, mat22MulEntry A B i 7, mat22MulEntry A B i 8,
       mat22MulEntry A B i 9, mat22MulEntry A B i 10, mat22MulEntry A B i 11,
       mat22MulEntry A B i 12, mat22MulEntry A B i 13, mat22MulEntry A B i 14,
       mat22MulEntry A B i 15, mat22MulEntry A B i 16, mat22MulEntry A B i 17,
       mat22MulEntry A B i 18, mat22MulEntry A B i 19, mat22MulEntry A B i 20,
       mat22MulEntry A B i 21) =
      (C i 0, C i 1, C i 2, C i 3, C i 4, C i 5, C i 6, C i 7, C i 8, C i 9, C i 10,
       C i 11, C i 12, C i 13, C i 14, C i 15, C i 16, C i 17, C i 18, C i 19, C i 20, C i 21)) :
    A * B = C := by
  have heq : mat22MulEntry A B = C := mat22_eq_tuples _ _ h
  ext i j; rw [Matrix.mul_apply, sum22_expand, ← heq]; rfl

private lemma gL_mul_qMat : gL * qMat = gLQ := by
  exact mat22_mul_fast _ _ _ fun i => by fin_cases i <;> rfl

private def gramExp : Matrix (Fin 22) (Fin 22) ℤ := !![
  -2,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   1, -2,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  1, -2,  1,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  1, -2,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  1, -2,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  1, -2,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  1, -2,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  1,  0,  0,  0,  0, -2,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0, -2,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  1, -2,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  1, -2,  1,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1, -2,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1, -2,  1,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1, -2,  1,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1, -2,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0, -2,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0]

private lemma gramExp_eq : gramExp = gram :=
  mat22_eq_tuples _ _ fun i => by fin_cases i <;> rfl

private lemma qMat_gL_qMat : qMatᵀ * gL * qMat = gram := by
  rw [← gramExp_eq, Matrix.mul_assoc, gL_mul_qMat]
  exact mat22_mul_fast _ _ _ fun i => by fin_cases i <;> rfl

private lemma wMat_gram_wMat : wMatᵀ * gram * wMat = gL := by
  rw [← qMat_gL_qMat]
  have h1 : wMatᵀ * (qMatᵀ * gL * qMat) * wMat = (qMat * wMat)ᵀ * gL * (qMat * wMat) := by
    simp [Matrix.mul_assoc, transpose_mul]
  rw [h1, qMat_mul_wMat, transpose_one, one_mul, mul_one]

private def tMat : Matrix (Fin 22) (Fin 22) ℤ := wMat * bAdj
private def tInv5 : Matrix (Fin 22) (Fin 22) ℤ := bMat * qMat

private lemma tMat_mul_tInv5 : tMat * tInv5 = (5 : ℤ) • (1 : Matrix (Fin 22) (Fin 22) ℤ) := by
  calc wMat * bAdj * (bMat * qMat)
      = wMat * (bAdj * bMat) * qMat := by simp [Matrix.mul_assoc]
    _ = (5 : ℤ) • (wMat * qMat) := by rw [bAdj_mul_bMat, Matrix.mul_smul, mul_one, Matrix.smul_mul]
    _ = (5 : ℤ) • 1 := by rw [wMat_mul_qMat]

private lemma tInv5_mul_tMat : tInv5 * tMat = (5 : ℤ) • (1 : Matrix (Fin 22) (Fin 22) ℤ) := by
  calc bMat * qMat * (wMat * bAdj)
      = bMat * (qMat * wMat) * bAdj := by simp [Matrix.mul_assoc]
    _ = bMat * bAdj := by rw [qMat_mul_wMat, mul_one]
    _ = (5 : ℤ) • 1 := bMat_mul_bAdj

private lemma tMat_gram_tMat : tMatᵀ * gram * tMat = g0 := by
  have h25 : (25 : ℤ) • (tMatᵀ * gram * tMat) = (25 : ℤ) • g0 := by
    have hlhs : tMatᵀ * gram * tMat = bAdjᵀ * gL * bAdj := by
      calc (wMat * bAdj)ᵀ * gram * (wMat * bAdj)
          = bAdjᵀ * (wMatᵀ * gram * wMat) * bAdj := by simp [transpose_mul, Matrix.mul_assoc]
        _ = bAdjᵀ * gL * bAdj := by rw [wMat_gram_wMat]
    rw [hlhs]
    calc (25 : ℤ) • (bAdjᵀ * gL * bAdj)
        = bAdjᵀ * ((25 : ℤ) • gL) * bAdj := by rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = bAdjᵀ * (bMatᵀ * g0 * bMat) * bAdj := by rw [← bMat_g0_bMat]
      _ = (bMat * bAdj)ᵀ * g0 * (bMat * bAdj) := by simp [transpose_mul, Matrix.mul_assoc]
      _ = (25 : ℤ) • g0 := by
          rw [bMat_mul_bAdj, transpose_smul, transpose_one, Matrix.smul_mul, one_mul,
            Matrix.mul_smul, mul_one, smul_smul]
          norm_num
  ext i j
  have h := congr_fun (congr_fun h25 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at h
  omega

/-! ### Part 2: Degree-6 arithmetic independence of `{1, tau, tau^2}` over `Q(sqrt 5)` -/

private noncomputable def rt5 : ℝ := Real.sqrt 5

private lemma rt5_sq : rt5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

private lemma rt5_pos : 0 < rt5 := Real.sqrt_pos.mpr (by norm_num)

private lemma rt5_bounds : (2236 : ℝ) / 1000 < rt5 ∧ rt5 < (2237 : ℝ) / 1000 := by
  have hs := rt5_sq
  have hp := rt5_pos
  constructor <;> nlinarith

private lemma int_sq_ne_five_mul_sq : ∀ n : ℕ, ∀ a b : ℤ,
    b.natAbs ≤ n → b ≠ 0 → a ^ 2 ≠ 5 * b ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro a b hb hne
    omega
  | succ n ih =>
    intro a b hb hne heq
    have h5a2 : (5 : ℤ) ∣ a ^ 2 := ⟨b ^ 2, heq⟩
    have h5a : (5 : ℤ) ∣ a := by
      have hm : (a % 5) * (a % 5) % 5 = 0 := by
        have : a * a % 5 = 0 := by
          have : a ^ 2 % 5 = 0 := Int.emod_eq_zero_of_dvd h5a2
          simpa [sq] using this
        rwa [Int.mul_emod] at this
      obtain ⟨r, hr⟩ : ∃ r : ℤ, a % 5 = r := ⟨_, rfl⟩
      rw [hr] at hm
      have hr1 : 0 ≤ r := hr ▸ Int.emod_nonneg a (by omega)
      have hr2 : r < 5 := hr ▸ Int.emod_lt_of_pos a (by omega)
      rw [Int.dvd_iff_emod_eq_zero, hr]
      interval_cases r <;> omega
    rcases h5a with ⟨a', rfl⟩
    have hb2 : b ^ 2 = 5 * a' ^ 2 := by linarith
    have ha'0 : a' ≠ 0 := by
      intro h0; subst h0; simp at hb2; exact hne hb2
    have hlt : a'.natAbs ≤ n := by
      have hns : 5 * (a'.natAbs : ℤ) ^ 2 = (b.natAbs : ℤ) ^ 2 := by
        rw [Int.natAbs_sq, Int.natAbs_sq, hb2]
      have ha'p : 0 < (a'.natAbs : ℤ) := Int.natCast_pos.mpr (Int.natAbs_pos.mpr ha'0)
      have hlt' : (a'.natAbs : ℤ) < (b.natAbs : ℤ) := by nlinarith
      omega
    exact ih b a' hlt ha'0 hb2

private lemma rat_add_rt5_eq_zero (a b : ℚ) (h : (a : ℝ) + (b : ℝ) * rt5 = 0) :
    a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb; simp at h; exact ⟨by exact_mod_cast h, rfl⟩
  · exfalso
    have hsq : (a : ℝ) ^ 2 = 5 * (b : ℝ) ^ 2 := by
      calc (a : ℝ) ^ 2 = ((b : ℝ) * rt5) ^ 2 := by
            linear_combination ((a : ℝ) - (b : ℝ) * rt5) * h
        _ = (b : ℝ) ^ 2 * rt5 ^ 2 := by ring
        _ = 5 * (b : ℝ) ^ 2 := by rw [rt5_sq]; ring
    have hq : a ^ 2 = 5 * b ^ 2 := by exact_mod_cast hsq
    set A : ℤ := a.num * (b.den : ℤ)
    set B : ℤ := b.num * (a.den : ℤ)
    have hB : B ≠ 0 := mul_ne_zero (Rat.num_ne_zero.mpr hb) (Int.natCast_ne_zero.mpr a.den_nz)
    have hAB : A ^ 2 = 5 * B ^ 2 := by
      have hq' : (A : ℚ) ^ 2 = 5 * (B : ℚ) ^ 2 := by
        simp only [A, B, Int.cast_mul, Int.cast_natCast]
        have ha : (a.num : ℚ) = a * a.den := (Rat.mul_den_eq_num a).symm
        have hb' : (b.num : ℚ) = b * b.den := (Rat.mul_den_eq_num b).symm
        rw [ha, hb']
        linear_combination (a.den : ℚ) ^ 2 * (b.den : ℚ) ^ 2 * hq
      exact_mod_cast hq'
    exact int_sq_ne_five_mul_sq B.natAbs A B le_rfl hB hAB

private lemma int_cube_ne_four_mul_cube : ∀ n : ℕ, ∀ a b : ℤ,
    b.natAbs ≤ n → b ≠ 0 → a ^ 3 ≠ 4 * b ^ 3 := by
  intro n
  induction n with
  | zero => intro a b hb hne; omega
  | succ n ih =>
    intro a b hb hne heq
    have h2a : (2 : ℤ) ∣ a := by
      have hr : a % 2 = 0 ∨ a % 2 = 1 := by omega
      rcases hr with h0 | h1
      · exact Int.dvd_of_emod_eq_zero h0
      · exfalso
        have h22 : (a * a) % 2 = 1 := by rw [Int.mul_emod, h1]; norm_num
        have h23 : (a * (a * a)) % 2 = 1 := by rw [Int.mul_emod, h1, h22]; norm_num
        have : a ^ 3 = a * (a * a) := by ring
        omega
    rcases h2a with ⟨a1, rfl⟩
    have heq1 : b ^ 3 = 2 * a1 ^ 3 := by linarith
    have h2b : (2 : ℤ) ∣ b := by
      have hr : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases hr with h0 | h1
      · exact Int.dvd_of_emod_eq_zero h0
      · exfalso
        have h22 : (b * b) % 2 = 1 := by rw [Int.mul_emod, h1]; norm_num
        have h23 : (b * (b * b)) % 2 = 1 := by rw [Int.mul_emod, h1, h22]; norm_num
        have : b ^ 3 = b * (b * b) := by ring
        omega
    rcases h2b with ⟨b1, rfl⟩
    have heq2 : a1 ^ 3 = 4 * b1 ^ 3 := by linarith
    have hb1 : b1 ≠ 0 := fun h0 => hne (by simp [h0])
    have hlt : b1.natAbs ≤ n := by omega
    exact ih a1 b1 hlt hb1 heq2

private lemma rat_cube_ne_four (q : ℚ) : q ^ 3 ≠ 4 := by
  intro h
  have hq : (q.num : ℚ) ^ 3 = 4 * (q.den : ℚ) ^ 3 := by
    have hn : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
    rw [hn]; linear_combination (q.den : ℚ) ^ 3 * h
  have hz : q.num ^ 3 = 4 * (q.den : ℤ) ^ 3 := by exact_mod_cast hq
  exact int_cube_ne_four_mul_cube q.den q.num (q.den : ℤ) (by simp)
    (Int.natCast_ne_zero.mpr q.den_nz) hz

private def qsSub (x y : ℚ × ℚ) : ℚ × ℚ := (x.1 - y.1, x.2 - y.2)
private def qsNeg (x : ℚ × ℚ) : ℚ × ℚ := (-x.1, -x.2)
private def qsMul (x y : ℚ × ℚ) : ℚ × ℚ := (x.1 * y.1 + 5 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
private def qsNorm (x : ℚ × ℚ) : ℚ := x.1 ^ 2 - 5 * x.2 ^ 2
private def qsInv (x : ℚ × ℚ) : ℚ × ℚ := (x.1 / qsNorm x, -x.2 / qsNorm x)
private noncomputable def qsEv (x : ℚ × ℚ) : ℝ := (x.1 : ℝ) + (x.2 : ℝ) * rt5

private lemma qsEv_eq_zero {x : ℚ × ℚ} (h : qsEv x = 0) : x = (0, 0) := by
  rcases rat_add_rt5_eq_zero x.1 x.2 h with ⟨h1, h2⟩
  exact Prod.ext h1 h2

private lemma qsEv_sub (x y : ℚ × ℚ) : qsEv (qsSub x y) = qsEv x - qsEv y := by
  simp [qsEv, qsSub]; ring

private lemma qsEv_neg (x : ℚ × ℚ) : qsEv (qsNeg x) = -qsEv x := by
  simp [qsEv, qsNeg]; ring

private lemma qsEv_mul (x y : ℚ × ℚ) : qsEv (qsMul x y) = qsEv x * qsEv y := by
  simp only [qsEv, qsMul, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
  linear_combination -(x.2 : ℝ) * (y.2 : ℝ) * rt5_sq

private lemma qsNorm_ne_zero {x : ℚ × ℚ} (hx : x ≠ (0, 0)) : qsNorm x ≠ 0 := by
  intro hn
  have h1 : qsEv x * ((x.1 : ℝ) - (x.2 : ℝ) * rt5) = (qsNorm x : ℝ) := by
    simp only [qsEv, qsNorm, Rat.cast_sub, Rat.cast_pow, Rat.cast_mul, Rat.cast_ofNat]
    linear_combination -(x.2 : ℝ) ^ 2 * rt5_sq
  rw [hn, Rat.cast_zero] at h1
  rcases mul_eq_zero.mp h1 with h0 | h0
  · exact hx (qsEv_eq_zero h0)
  · have h0' : (x.1 : ℝ) + ((-x.2 : ℚ) : ℝ) * rt5 = 0 := by push_cast; linarith
    rcases rat_add_rt5_eq_zero x.1 (-x.2) h0' with ⟨ha, hb⟩
    exact hx (Prod.ext ha (neg_eq_zero.mp hb))

private lemma qsMul_inv {x : ℚ × ℚ} (hx : x ≠ (0, 0)) : qsMul x (qsInv x) = (1, 0) := by
  have hn := qsNorm_ne_zero hx
  apply Prod.ext
  · dsimp [qsMul, qsInv]; field_simp [hn]; simp [qsNorm]; ring
  · dsimp [qsMul, qsInv]; ring

private lemma qs_cube_ne_two (x : ℚ × ℚ) : qsMul x (qsMul x x) ≠ (2, 0) := by
  intro h
  have hnm : ∀ a b : ℚ × ℚ, qsNorm (qsMul a b) = qsNorm a * qsNorm b := fun a b => by
    simp [qsNorm, qsMul]; ring
  have h4 : qsNorm x ^ 3 = 4 := by
    have := congr_arg qsNorm h
    rw [hnm, hnm] at this
    simp only [qsNorm] at this ⊢
    linarith
  exact rat_cube_ne_four (qsNorm x) h4

private noncomputable def cbrt2 : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
private noncomputable def tau : ℝ := cbrt2 / 100

private lemma cbrt2_pos : 0 < cbrt2 := Real.rpow_pos_of_pos (by norm_num) _

private lemma cbrt2_cube : cbrt2 ^ 3 = 2 := by
  unfold cbrt2
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma tau_cube : tau ^ 3 = (1 : ℝ) / 500000 := by
  unfold tau
  have := cbrt2_cube
  linarith [show (cbrt2 / 100) ^ 3 = cbrt2 ^ 3 / 1000000 by ring]

private lemma tau_bounds : (12 : ℝ) / 1000 < tau ∧ tau < (13 : ℝ) / 1000 := by
  have hc := tau_cube
  have hp : 0 < tau := div_pos cbrt2_pos (by norm_num)
  constructor <;> nlinarith [sq_nonneg (tau - 12 / 1000), sq_nonneg (tau - 13 / 1000)]

private lemma qsEv_ne_tau (x : ℚ × ℚ) : qsEv x ≠ tau := by
  intro h
  set y := qsMul (100, 0) x
  have hy : qsEv (qsMul y (qsMul y y)) = qsEv (2, 0) := by
    have hy1 : qsEv y = 100 * tau := by rw [qsEv_mul, h]; simp [qsEv]
    rw [qsEv_mul y, qsEv_mul y, hy1]
    simp only [qsEv, Rat.cast_ofNat, Rat.cast_zero, zero_mul, add_zero]
    linear_combination (1000000 : ℝ) * tau_cube
  have heq : qsMul y (qsMul y y) = (2, 0) := by
    have hz := qsEv_eq_zero (show qsEv (qsSub (qsMul y (qsMul y y)) (2, 0)) = 0 by
      rw [qsEv_sub, hy, sub_self])
    exact Prod.ext (sub_eq_zero.mp (congr_arg Prod.fst hz))
      (sub_eq_zero.mp (congr_arg Prod.snd hz))
  exact qs_cube_ne_two y heq

private lemma qs_tau_linIndep (p q r : ℚ × ℚ)
    (h : qsEv p + qsEv q * tau + qsEv r * tau ^ 2 = 0) :
    p = (0, 0) ∧ q = (0, 0) ∧ r = (0, 0) := by
  by_cases hr : r = (0, 0)
  · subst hr
    have hr0 : qsEv (0, 0) = 0 := by simp [qsEv]
    rw [hr0, zero_mul, add_zero] at h
    by_cases hq : q = (0, 0)
    · subst hq; rw [hr0, zero_mul, add_zero] at h
      exact ⟨qsEv_eq_zero h, rfl, rfl⟩
    · exfalso
      have hqi : qsEv q * qsEv (qsInv q) = 1 := by
        rw [← qsEv_mul, qsMul_inv hq]; simp [qsEv]
      have ht : qsEv (qsMul (qsNeg p) (qsInv q)) = tau := by
        rw [qsEv_mul, qsEv_neg]
        linear_combination -qsEv (qsInv q) * h + tau * hqi
      exact qsEv_ne_tau _ ht
  · exfalso
    have hri : qsEv r * qsEv (qsInv r) = 1 := by
      rw [← qsEv_mul, qsMul_inv hr]; simp [qsEv]
    set u := qsMul q (qsInv r)
    set v := qsMul p (qsInv r)
    have hmon : tau ^ 2 + qsEv u * tau + qsEv v = 0 := by
      have hu : qsEv u = qsEv q * qsEv (qsInv r) := qsEv_mul _ _
      have hv : qsEv v = qsEv p * qsEv (qsInv r) := qsEv_mul _ _
      rw [hu, hv]
      linear_combination qsEv (qsInv r) * h - tau ^ 2 * hri
    set d := qsSub v (qsMul u u)
    set w := qsSub (1 / 500000, 0) (qsMul u v)
    have hlin : qsEv w + qsEv d * tau = 0 := by
      have hw : qsEv w = 1 / 500000 - qsEv u * qsEv v := by
        rw [qsEv_sub, qsEv_mul]; simp [qsEv]
      have hd : qsEv d = qsEv v - qsEv u * qsEv u := by rw [qsEv_sub, qsEv_mul u u]
      rw [hw, hd]
      linear_combination (tau - qsEv u) * hmon - tau_cube
    by_cases hd0 : d = (0, 0)
    · have hv : v = qsMul u u := Prod.ext
        (sub_eq_zero.mp (congr_arg Prod.fst hd0))
        (sub_eq_zero.mp (congr_arg Prod.snd hd0))
      have hw0 : w = (0, 0) := by
        apply qsEv_eq_zero
        have hde : qsEv d = 0 := by rw [hd0]; simp [qsEv]
        rw [hde, zero_mul, add_zero] at hlin; exact hlin
      have huc : qsMul u (qsMul u u) = (1 / 500000, 0) := by
        rw [← hv]
        exact Prod.ext (sub_eq_zero.mp (congr_arg Prod.fst hw0)).symm
          (sub_eq_zero.mp (congr_arg Prod.snd hw0)).symm
      set z := qsMul (100, 0) u
      have hz : qsMul z (qsMul z z) = (2, 0) := by
        have h1 := congr_arg Prod.fst huc
        have h2 := congr_arg Prod.snd huc
        simp only [z, qsMul] at h1 h2 ⊢
        ext
        · linear_combination (1000000 : ℚ) * h1
        · linear_combination (1000000 : ℚ) * h2
      exact qs_cube_ne_two z hz
    · have hdi : qsEv d * qsEv (qsInv d) = 1 := by
        rw [← qsEv_mul, qsMul_inv hd0]; simp [qsEv]
      have ht : qsEv (qsMul (qsNeg w) (qsInv d)) = tau := by
        rw [qsEv_mul, qsEv_neg]
        linear_combination -qsEv (qsInv d) * hlin + tau * hdi
      exact qsEv_ne_tau _ ht

private lemma rat_rt5_tau_zero (p0 p1 q0 q1 r0 r1 : ℚ)
    (h : ((p0 : ℝ) + p1 * rt5) + ((q0 : ℝ) + q1 * rt5) * tau +
         ((r0 : ℝ) + r1 * rt5) * tau ^ 2 = 0) :
    p0 = 0 ∧ p1 = 0 ∧ q0 = 0 ∧ q1 = 0 ∧ r0 = 0 ∧ r1 = 0 := by
  rcases qs_tau_linIndep (p0, p1) (q0, q1) (r0, r1) h with ⟨hp, hq, hr⟩
  exact ⟨congr_arg Prod.fst hp, congr_arg Prod.snd hp,
    congr_arg Prod.fst hq, congr_arg Prod.snd hq,
    congr_arg Prod.fst hr, congr_arg Prod.snd hr⟩

/-! ### Part 3: The icosahedral positive 3-frame `pFrame` and absence of orthogonal `-2` roots -/

private noncomputable def phi : ℝ := (1 + rt5) / 2

private lemma phi_sq : phi ^ 2 = phi + 1 := by
  unfold phi; linear_combination (1 / 4 : ℝ) * rt5_sq

private noncomputable def uRaw : Matrix (Fin 6) (Fin 3) ℝ := !![
     0,  1, phi;
     1, phi,  0;
    -1, phi,  0;
  -phi,  0,   1;
     0, -1, phi;
   phi,  0,   1]

private noncomputable def uNorm : ℝ := Real.sqrt (5 + rt5)

private lemma uNorm_pos : 0 < uNorm := by
  unfold uNorm; apply Real.sqrt_pos.mpr; linarith [rt5_pos]

private lemma uNorm_sq : uNorm ^ 2 = 5 + rt5 :=
  Real.sq_sqrt (by linarith [rt5_pos])

private noncomputable def uMat : Matrix (Fin 6) (Fin 3) ℝ := uNorm⁻¹ • uRaw

private lemma uRaw_orth : uRawᵀ * uRaw = (5 + rt5) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hp : phi ^ 2 = phi + 1 := phi_sq
  have hd : 2 + 2 * (phi + 1) = 5 + rt5 := by unfold phi; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [uRaw, Matrix.mul_apply, Fin.sum_univ_succ] <;> nlinarith

private lemma uMat_orth : uMatᵀ * uMat = 1 := by
  have hinv : (uNorm⁻¹ * uNorm⁻¹) * (5 + rt5) = 1 := by
    have hu : uNorm ≠ 0 := ne_of_gt uNorm_pos
    field_simp [hu]; linear_combination -uNorm_sq
  calc uMatᵀ * uMat = ((uNorm⁻¹ * uNorm⁻¹) * (5 + rt5)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
        rw [uMat, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, uRaw_orth, smul_smul, smul_smul]
    _ = 1 := by rw [hinv, one_smul]

private lemma seidel_mul_uRaw : (seidel.map Int.cast : Matrix (Fin 6) (Fin 6) ℝ) * uRaw =
    rt5 • uRaw := by
  have h1 : 2 * phi - 1 = rt5 := by unfold phi; ring
  have h2 : rt5 * phi = phi + 2 := by unfold phi; linear_combination (1 / 2 : ℝ) * rt5_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [seidel, uRaw, Matrix.mul_apply, Fin.sum_univ_succ] <;> linarith

private lemma seidel_mul_uMat :
    (seidel.map Int.cast : Matrix (Fin 6) (Fin 6) ℝ) * uMat = rt5 • uMat := by
  rw [uMat, Matrix.mul_smul, seidel_mul_uRaw, smul_comm]

private lemma uRaw_mul_uRawT :
    uRaw * uRawᵀ = phi • (rt5 • (1 : Matrix (Fin 6) (Fin 6) ℝ) + seidel.map Int.cast) := by
  have hp : phi ^ 2 = phi + 1 := phi_sq
  have h2 : phi * rt5 = phi + 2 := by unfold phi; linear_combination (1 / 2 : ℝ) * rt5_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [uRaw, seidel, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith

private lemma uMat_mul_uMatT :
    (2 * rt5) • (uMat * uMatᵀ) =
      rt5 • (1 : Matrix (Fin 6) (Fin 6) ℝ) + seidel.map Int.cast := by
  have hfac : 2 * rt5 * (uNorm⁻¹ * (uNorm⁻¹ * phi)) = 1 := by
    have hu : uNorm ≠ 0 := ne_of_gt uNorm_pos
    have h2 : 2 * rt5 * phi = 5 + rt5 := by unfold phi; linear_combination rt5_sq
    field_simp
    linear_combination h2 - uNorm_sq
  rw [uMat, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, uRaw_mul_uRawT,
    smul_smul uNorm⁻¹ phi, smul_smul uNorm⁻¹, smul_smul (2 * rt5), hfac, one_smul]

private lemma rat_mat_mul_uMat_eq_zero {m : ℕ} (M : Matrix (Fin m) (Fin 6) ℚ)
    (h : (M.map Rat.cast : Matrix (Fin m) (Fin 6) ℝ) * uMat = 0) : M = 0 := by
  have h1 : (M.map Rat.cast : Matrix (Fin m) (Fin 6) ℝ) *
      (rt5 • (1 : Matrix (Fin 6) (Fin 6) ℝ) + seidel.map Int.cast) = 0 := by
    rw [← uMat_mul_uMatT, Matrix.mul_smul, ← Matrix.mul_assoc, h, Matrix.zero_mul, smul_zero]
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at h1
  ext i j
  have hij := congr_fun (congr_fun h1 i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.zero_apply,
    smul_eq_mul, Matrix.mul_apply] at hij
  have hq : ((∑ k : Fin 6, M i k * (seidel k j : ℚ) : ℚ) : ℝ) + (M i j : ℝ) * rt5 = 0 := by
    push_cast; linarith
  exact (rat_add_rt5_eq_zero _ (M i j) hq).2

private lemma rat_mat_triple_mul_uMat_eq_zero {m : ℕ} (M0 M1 M2 : Matrix (Fin m) (Fin 6) ℚ)
    (h : ((M0.map Rat.cast : Matrix (Fin m) (Fin 6) ℝ) +
          tau • M1.map Rat.cast + (tau ^ 2) • M2.map Rat.cast) * uMat = 0) :
    M0 = 0 ∧ M1 = 0 ∧ M2 = 0 := by
  have h1 : ((M0.map Rat.cast : Matrix (Fin m) (Fin 6) ℝ) +
      tau • M1.map Rat.cast + (tau ^ 2) • M2.map Rat.cast) *
      (rt5 • (1 : Matrix (Fin 6) (Fin 6) ℝ) + seidel.map Int.cast) = 0 := by
    rw [← uMat_mul_uMatT, Matrix.mul_smul, ← Matrix.mul_assoc, h, Matrix.zero_mul, smul_zero]
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at h1
  have hent : ∀ i j, M0 i j = 0 ∧ M1 i j = 0 ∧ M2 i j = 0 := by
    intro i j
    have hij := congr_fun (congr_fun h1 i) j
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply,
      Matrix.map_apply, Matrix.zero_apply, smul_eq_mul, Matrix.mul_apply] at hij
    set s0 : ℚ := ∑ k : Fin 6, M0 i k * (seidel k j : ℚ)
    set s1 : ℚ := ∑ k : Fin 6, M1 i k * (seidel k j : ℚ)
    set s2 : ℚ := ∑ k : Fin 6, M2 i k * (seidel k j : ℚ)
    have hq : ((s0 : ℝ) + (M0 i j : ℝ) * rt5) + ((s1 : ℝ) + (M1 i j : ℝ) * rt5) * tau +
        ((s2 : ℝ) + (M2 i j : ℝ) * rt5) * tau ^ 2 = 0 := by
      simp only [s0, s1, s2]; push_cast; linarith
    rcases rat_rt5_tau_zero s0 (M0 i j) s1 (M1 i j) s2 (M2 i j) hq with ⟨_, h0, _, h1', _, h2'⟩
    exact ⟨h0, h1', h2'⟩
  exact ⟨Matrix.ext fun i j => (hent i j).1,
    Matrix.ext fun i j => (hent i j).2.1,
    Matrix.ext fun i j => (hent i j).2.2⟩

private noncomputable def alVec : Fin 3 → ℝ := ![1, tau, tau ^ 2]

private noncomputable def m3Plus : Matrix (Fin 3) (Fin 3) ℝ :=
  m3A.map Int.cast + rt5 • m3B.map Int.cast

private noncomputable def m3Minus : Matrix (Fin 3) (Fin 3) ℝ :=
  m3A.map Int.cast - rt5 • m3B.map Int.cast

private noncomputable def cVal : ℝ := dotProduct alVec (m3Plus *ᵥ alVec)

private lemma cVal_bounds : (44 : ℝ) / 10 < cVal ∧ cVal < (45 : ℝ) / 10 := by
  have hexp : cVal = 2 * rt5 - 2 * rt5 * tau - 2 * tau ^ 2 -
      2 * (1 + rt5) * tau ^ 3 - (4 + rt5) * (tau ^ 3 * tau) := by
    simp [cVal, dotProduct, mulVec, alVec, m3Plus, m3A, m3B, Fin.sum_univ_three]
    ring
  rw [hexp, tau_cube]
  rcases rt5_bounds with ⟨hr1, hr2⟩
  rcases tau_bounds with ⟨ht1, ht2⟩
  constructor <;> nlinarith

private lemma cVal_pos : 0 < cVal := by linarith [cVal_bounds.1]

private noncomputable def cSqrt : ℝ := Real.sqrt cVal

private lemma cSqrt_pos : 0 < cSqrt := Real.sqrt_pos.mpr cVal_pos
private lemma cSqrt_sq : cSqrt ^ 2 = cVal := Real.sq_sqrt (le_of_lt cVal_pos)

private noncomputable def p18 : Matrix (Fin 18) (Fin 3) ℝ := fun i k =>
  cSqrt⁻¹ * alVec ⟨i.val / 6, by omega⟩ * uMat ⟨i.val % 6, by omega⟩ k

private noncomputable def p0 : Matrix (Fin 22) (Fin 3) ℝ := fun i k =>
  if h : i.val < 18 then p18 ⟨i.val, h⟩ k else 0

private noncomputable def pFrame : Frame := (tMat.map Int.cast) * p0

private lemma p18_entry (b : Fin 3) (r : Fin 6) (k : Fin 3) :
    p18 (idx18 b r) k = cSqrt⁻¹ * alVec b * uMat r k := by
  simp only [p18, idx18]
  have hd : (6 * b.val + r.val) / 6 = b.val := by omega
  have hm : (6 * b.val + r.val) % 6 = r.val := by omega
  simp [hd, hm]

private lemma g18_mul_p18 (b : Fin 3) (r : Fin 6) (k : Fin 3) :
    ((g18.map Int.cast : Matrix (Fin 18) (Fin 18) ℝ) * p18) (idx18 b r) k =
      cSqrt⁻¹ * (m3Plus *ᵥ alVec) b * uMat r k := by
  rw [Matrix.mul_apply, sum_fin18]
  have hsu : ∀ b' : Fin 3,
      (∑ r' : Fin 6, ((g18 (idx18 b r) (idx18 b' r') : ℤ) : ℝ) * p18 (idx18 b' r') k) =
      cSqrt⁻¹ * (m3Plus b b' * alVec b') * uMat r k := by
    intro b'
    simp_rw [g18_entry, p18_entry]
    have hsr : (∑ r' : Fin 6, (seidel r r' : ℝ) * uMat r' k) = rt5 * uMat r k := by
      have := congr_fun (congr_fun seidel_mul_uMat r) k
      simpa [Matrix.mul_apply] using this
    have hexp : ∀ r' : Fin 6,
        (((if r = r' then m3A b b' else 0) + m3B b b' * seidel r r' : ℤ) : ℝ) *
        (cSqrt⁻¹ * alVec b' * uMat r' k) =
        (if r = r' then cSqrt⁻¹ * (m3A b b' : ℝ) * alVec b' * uMat r' k else 0) +
        cSqrt⁻¹ * (m3B b b' : ℝ) * alVec b' * ((seidel r r' : ℝ) * uMat r' k) := by
      intro r'; split_ifs <;> push_cast <;> ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hsr,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have hm3 : m3Plus b b' = (m3A b b' : ℝ) + rt5 * (m3B b b' : ℝ) := rfl
    rw [hm3]; ring
  refine (Finset.sum_congr rfl fun b' _ => hsu b').trans ?_
  change _ = cSqrt⁻¹ * (∑ b' : Fin 3, m3Plus b b' * alVec b') * uMat r k
  rw [Finset.mul_sum, Finset.sum_mul]

private lemma p18_g18_p18 :
    p18ᵀ * (g18.map Int.cast : Matrix (Fin 18) (Fin 18) ℝ) * p18 = 1 := by
  ext i j
  have hassoc : p18ᵀ * (g18.map Int.cast : Matrix (Fin 18) (Fin 18) ℝ) * p18 =
      p18ᵀ * ((g18.map Int.cast : Matrix (Fin 18) (Fin 18) ℝ) * p18) := Matrix.mul_assoc _ _ _
  rw [hassoc, Matrix.mul_apply, sum_fin18]
  simp_rw [transpose_apply, p18_entry, g18_mul_p18]
  have hu : (∑ r : Fin 6, uMat r i * uMat r j) = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    have := congr_fun (congr_fun uMat_orth i) j
    simpa [Matrix.mul_apply] using this
  have hpull : (∑ b : Fin 3, ∑ r : Fin 6,
      cSqrt⁻¹ * alVec b * uMat r i * (cSqrt⁻¹ * (m3Plus *ᵥ alVec) b * uMat r j)) =
      (cSqrt⁻¹ ^ 2 * ∑ b : Fin 3, alVec b * (m3Plus *ᵥ alVec) b) *
      (∑ r : Fin 6, uMat r i * uMat r j) := by
    symm
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hpull, hu]
  have hc : cSqrt⁻¹ ^ 2 * cVal = 1 := by
    rw [inv_pow, cSqrt_sq, inv_mul_cancel₀ (ne_of_gt cVal_pos)]
  change (cSqrt⁻¹ ^ 2 * cVal) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j = _
  rw [hc, one_mul]

private lemma sum_fin22_split {α : Type*} [AddCommMonoid α] (f : Fin 22 → α) :
    (∑ k : Fin 22, f k) =
      (∑ i : Fin 18, f ⟨i.val, by omega⟩) + (∑ j : Fin 4, f ⟨18 + j.val, by omega⟩) := by
  have hbij : Function.Bijective
      (fun s : Fin 18 ⊕ Fin 4 => Sum.elim (fun i : Fin 18 => (⟨i.val, by omega⟩ : Fin 22))
        (fun j : Fin 4 => ⟨18 + j.val, by omega⟩) s) := by
    refine ⟨?_, ?_⟩
    · rintro (i1 | j1) (i2 | j2) h <;> simp only [Sum.elim_inl, Sum.elim_inr, Fin.ext_iff] at h
      · exact congr_arg Sum.inl (Fin.ext h)
      · omega
      · omega
      · exact congr_arg Sum.inr (Fin.ext (by omega))
    · intro k
      by_cases hk : k.val < 18
      · exact ⟨Sum.inl ⟨k.val, hk⟩, by ext; rfl⟩
      · exact ⟨Sum.inr ⟨k.val - 18, by omega⟩, by ext; simp; omega⟩
  rw [← (Function.Bijective.sum_comp hbij f), Fintype.sum_sum_type]
  rfl

private lemma p0_g0_p0 : p0ᵀ * (g0.map Int.cast : Matrix (Fin 22) (Fin 22) ℝ) * p0 = 1 := by
  have heq : p0ᵀ * (g0.map Int.cast : Matrix (Fin 22) (Fin 22) ℝ) * p0 =
      p18ᵀ * (g18.map Int.cast : Matrix (Fin 18) (Fin 18) ℝ) * p18 := by
    ext i j
    simp only [Matrix.mul_apply, transpose_apply, Matrix.map_apply]
    rw [sum_fin22_split]
    have h2 : (∑ b : Fin 4, (∑ a : Fin 22, p0 a i * (g0 a ⟨18 + b.val, by omega⟩ : ℝ)) *
        p0 ⟨18 + b.val, by omega⟩ j) = 0 :=
      Finset.sum_eq_zero fun b _ => by simp [p0, show ¬(18 + b.val < 18) by omega]
    rw [h2, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show p0 ⟨k.val, by omega⟩ j = p18 k j from dif_pos k.isLt]
    congr 1
    rw [sum_fin22_split]
    have h3 : (∑ b : Fin 4, p0 ⟨18 + b.val, by omega⟩ i *
        (g0 ⟨18 + b.val, by omega⟩ ⟨k.val, by omega⟩ : ℝ)) = 0 :=
      Finset.sum_eq_zero fun b _ => by simp [p0, show ¬(18 + b.val < 18) by omega]
    rw [h3, add_zero]
    refine Finset.sum_congr rfl fun a _ => by simp [p0, g0, a.isLt, k.isLt]
  rw [heq, p18_g18_p18]

private lemma map_int_mul {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (B : Matrix (Fin n) (Fin p) ℤ) :
    ((A * B).map Int.cast : Matrix (Fin m) (Fin p) ℝ) = A.map Int.cast * B.map Int.cast := by
  ext i j; simp [Matrix.mul_apply]

private lemma pFrame_orth :
    pFrameᵀ * (gram.map Int.cast) * pFrame = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have htg : (tMat.map Int.cast : Matrix (Fin 22) (Fin 22) ℝ)ᵀ * gram.map Int.cast *
      tMat.map Int.cast = g0.map Int.cast := by
    have h := congr_arg (fun M : Matrix (Fin 22) (Fin 22) ℤ =>
      (M.map Int.cast : Matrix (Fin 22) (Fin 22) ℝ)) tMat_gram_tMat
    rwa [map_int_mul, map_int_mul, show (tMatᵀ.map Int.cast : Matrix (Fin 22) (Fin 22) ℝ) =
      (tMat.map Int.cast)ᵀ by ext i j; rfl] at h
  calc pFrameᵀ * gram.map Int.cast * pFrame
      = p0ᵀ * ((tMat.map Int.cast)ᵀ * gram.map Int.cast * tMat.map Int.cast) * p0 := by
        simp [pFrame, transpose_mul, Matrix.mul_assoc]
    _ = p0ᵀ * g0.map Int.cast * p0 := by rw [htg]
    _ = 1 := p0_g0_p0

private lemma pFrame_no_root (r : Fin 22 → ℤ) (hr : dotProduct r (gram *ᵥ r) = -2) :
    (pFrameᵀ *ᵥ ((gram.map Int.cast) *ᵥ fun i => (r i : ℝ))) ≠ 0 := by
  intro hzero
  set z : Fin 22 → ℤ := tInv5 *ᵥ r
  have htz : tMat *ᵥ z = (5 : ℤ) • r := by
    rw [show tMat *ᵥ z = (tMat * tInv5) *ᵥ r from mulVec_mulVec r tMat tInv5,
      tMat_mul_tInv5]
    ext i; simp [mulVec, dotProduct, Matrix.one_apply]
  have htzR : (tMat.map Int.cast : Matrix (Fin 22) (Fin 22) ℝ) *ᵥ (fun i => (z i : ℝ)) =
      (5 : ℝ) • (fun i => (r i : ℝ)) := by
    ext i
    have hi := congr_fun htz i
    simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    exact_mod_cast hi
  have hp0z : p0ᵀ *ᵥ ((g0.map Int.cast : Matrix (Fin 22) (Fin 22) ℝ) *ᵥ
      (fun i => (z i : ℝ))) = 0 := by
    have htg : (tMat.map Int.cast : Matrix (Fin 22) (Fin 22) ℝ)ᵀ * gram.map Int.cast *
        tMat.map Int.cast = g0.map Int.cast := by
      have h := congr_arg (fun M : Matrix (Fin 22) (Fin 22) ℤ =>
        (M.map Int.cast : Matrix (Fin 22) (Fin 22) ℝ)) tMat_gram_tMat
      rwa [map_int_mul, map_int_mul, show (tMatᵀ.map Int.cast : Matrix (Fin 22) (Fin 22) ℝ) =
        (tMat.map Int.cast)ᵀ by ext i j; rfl] at h
    calc p0ᵀ *ᵥ (g0.map Int.cast *ᵥ fun i => (z i : ℝ))
        = (p0ᵀ * ((tMat.map Int.cast)ᵀ * gram.map Int.cast * tMat.map Int.cast)) *ᵥ
            (fun i => (z i : ℝ)) := by rw [htg, mulVec_mulVec]
      _ = pFrameᵀ *ᵥ (gram.map Int.cast *ᵥ (tMat.map Int.cast *ᵥ fun i => (z i : ℝ))) := by
            simp [pFrame, transpose_mul, mulVec_mulVec, Matrix.mul_assoc]
      _ = (5 : ℝ) • (pFrameᵀ *ᵥ (gram.map Int.cast *ᵥ fun i => (r i : ℝ))) := by
            rw [htzR, mulVec_smul, mulVec_smul]
      _ = 0 := by rw [hzero, smul_zero]
  set z18 : Fin 18 → ℤ := fun i => z ⟨i.val, by omega⟩
  set w18 : Fin 18 → ℤ := g18 *ᵥ z18
  set M0 : Matrix (Fin 1) (Fin 6) ℚ := fun _ j => (w18 (idx18 0 j) : ℚ)
  set M1 : Matrix (Fin 1) (Fin 6) ℚ := fun _ j => (w18 (idx18 1 j) : ℚ)
  set M2 : Matrix (Fin 1) (Fin 6) ℚ := fun _ j => (w18 (idx18 2 j) : ℚ)
  have hM : ((M0.map Rat.cast : Matrix (Fin 1) (Fin 6) ℝ) +
      tau • M1.map Rat.cast + (tau ^ 2) • M2.map Rat.cast) * uMat = 0 := by
    ext a k
    fin_cases a
    have hk := congr_fun hp0z k
    have hg0z : ∀ i : Fin 18, ((g0.map Int.cast : Matrix (Fin 22) (Fin 22) ℝ) *ᵥ
        (fun l => (z l : ℝ))) ⟨i.val, by omega⟩ = (w18 i : ℝ) := by
      intro i
      simp only [mulVec, dotProduct, Matrix.map_apply, w18, z18, Int.cast_sum, Int.cast_mul]
      rw [sum_fin22_split]
      have h2 : (∑ j : Fin 4, (g0 ⟨i.val, by omega⟩ ⟨18 + j.val, by omega⟩ : ℝ) *
          (z ⟨18 + j.val, by omega⟩ : ℝ)) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [g0, i.isLt, show ¬(18 + j.val < 18) by omega]
      rw [h2, add_zero]
      refine Finset.sum_congr rfl fun l _ => by simp [g0, i.isLt, l.isLt]
    simp only [mulVec, dotProduct, transpose_apply, Pi.zero_apply] at hk
    rw [sum_fin22_split] at hk
    have htail : (∑ j : Fin 4, p0 ⟨18 + j.val, by omega⟩ k *
        ∑ x : Fin 22, (g0.map Int.cast : Matrix (Fin 22) (Fin 22) ℝ) ⟨18 + j.val, by omega⟩ x *
          (z x : ℝ)) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [p0, show ¬(18 + j.val < 18) by omega]
    rw [htail, add_zero] at hk
    have hk' : (∑ i : Fin 18, p18 i k * (w18 i : ℝ)) = 0 := by
      convert hk using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hgi := hg0z i
      simp only [mulVec, dotProduct] at hgi
      rw [hgi]; simp [p0, i.isLt]
    rw [sum_fin18] at hk'
    simp_rw [p18_entry] at hk'
    have hcs : cSqrt ≠ 0 := ne_of_gt cSqrt_pos
    have hk'' : cSqrt * (∑ b : Fin 3, ∑ r' : Fin 6,
        cSqrt⁻¹ * alVec b * uMat r' k * (w18 (idx18 b r') : ℝ)) = 0 := by rw [hk', mul_zero]
    let Msum : Matrix (Fin 1) (Fin 6) ℝ :=
      (M0.map Rat.cast : Matrix (Fin 1) (Fin 6) ℝ) +
      tau • (M1.map Rat.cast : Matrix (Fin 1) (Fin 6) ℝ) +
      (tau ^ 2) • (M2.map Rat.cast : Matrix (Fin 1) (Fin 6) ℝ)
    have hgoal : (Msum * uMat) 0 k =
        cSqrt * ∑ b : Fin 3, ∑ r' : Fin 6,
          cSqrt⁻¹ * alVec b * uMat r' k * (w18 (idx18 b r') : ℝ) := by
      rw [Matrix.mul_apply, Fin.sum_univ_three, mul_add, mul_add,
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r' _ => ?_
      have hci : cSqrt * cSqrt⁻¹ = 1 := mul_inv_cancel₀ hcs
      have ha0 : alVec 0 = 1 := rfl
      have ha1 : alVec 1 = tau := rfl
      have ha2 : alVec 2 = tau ^ 2 := rfl
      have h0r : (M0.map Rat.cast : Matrix (Fin 1) (Fin 6) ℝ) 0 r' = (w18 (idx18 0 r') : ℝ) := by
        change ((w18 (idx18 0 r') : ℚ) : ℝ) = _; exact Rat.cast_intCast _
      have h1r : (M1.map Rat.cast : Matrix (Fin 1) (Fin 6) ℝ) 0 r' = (w18 (idx18 1 r') : ℝ) := by
        change ((w18 (idx18 1 r') : ℚ) : ℝ) = _; exact Rat.cast_intCast _
      have h2r : (M2.map Rat.cast : Matrix (Fin 1) (Fin 6) ℝ) 0 r' = (w18 (idx18 2 r') : ℝ) := by
        change ((w18 (idx18 2 r') : ℚ) : ℝ) = _; exact Rat.cast_intCast _
      simp only [Msum, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ha0, ha1, ha2,
        h0r, h1r, h2r]
      linear_combination -((w18 (idx18 0 r') : ℝ) + tau * (w18 (idx18 1 r') : ℝ) +
        tau ^ 2 * (w18 (idx18 2 r') : ℝ)) * uMat r' k * hci
    change (Msum * uMat) 0 k = 0
    rw [hgoal, hk'']
  rcases rat_mat_triple_mul_uMat_eq_zero M0 M1 M2 hM with ⟨hM0, hM1, hM2⟩
  have hw0 : w18 = 0 := by
    ext i
    let j : Fin 6 := ⟨i.val % 6, by omega⟩
    have hi : ∀ (b : Fin 3), i.val / 6 = b.val → i = idx18 b j := fun b hb => by
      simp [idx18, j, Fin.ext_iff, ← hb]; omega
    rcases (show i.val / 6 = 0 ∨ i.val / 6 = 1 ∨ i.val / 6 = 2 by omega) with hb | hb | hb
    · rw [hi 0 hb]
      have := congr_fun (congr_fun hM0 0) j; simp only [M0, Matrix.zero_apply] at this
      exact_mod_cast this
    · rw [hi 1 hb]
      have := congr_fun (congr_fun hM1 0) j; simp only [M1, Matrix.zero_apply] at this
      exact_mod_cast this
    · rw [hi 2 hb]
      have := congr_fun (congr_fun hM2 0) j; simp only [M2, Matrix.zero_apply] at this
      exact_mod_cast this
  have hz18 : z18 = 0 := by
    have h5 : (5 : ℤ) • z18 = 0 := by
      calc (5 : ℤ) • z18 = (g18Inv5 * g18) *ᵥ z18 := by
            rw [g18Inv5_mul_g18]; ext i; simp [mulVec, dotProduct, Matrix.one_apply]
        _ = g18Inv5 *ᵥ w18 := (mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hw0, mulVec_zero]
    ext i
    have h5i : 5 * z18 i = 0 := by
      simpa only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] using congr_fun h5 i
    exact (mul_eq_zero.mp h5i).resolve_left (by norm_num)
  have hz_low : ∀ i : Fin 18, z ⟨i.val, by omega⟩ = 0 := fun i => congr_fun hz18 i
  set s : Fin 22 → ℤ := qMat *ᵥ r
  have hzs : z = bMat *ᵥ s := by simp [z, s, tInv5, mulVec_mulVec]
  set y : Fin 4 → ℤ := fun j => s ⟨18 + j.val, by omega⟩
  have hz_hi : ∀ j : Fin 4, z ⟨18 + j.val, by omega⟩ = 5 * y j := by
    intro j
    have hs3 : ∀ l : Fin 3, s ⟨3 + l.val, by omega⟩ = 0 := by
      intro l
      have hl := congr_fun hzs ⟨3 + l.val, by omega⟩
      rw [hz_low ⟨3 + l.val, by omega⟩] at hl
      symm at hl
      simp only [mulVec, dotProduct, bMat] at hl
      have hterm : ∀ k : Fin 22,
          (if h : 3 ≤ k.val ∧ k.val < 6 then glueVec ⟨k.val - 3, by omega⟩ ⟨3 + l.val, by omega⟩
           else if (⟨3 + l.val, by omega⟩ : Fin 22) = k then 5 else 0) * s k =
          if k = ⟨3 + l.val, by omega⟩ then s k else 0 := by
        intro k
        by_cases hk : 3 ≤ k.val ∧ k.val < 6
        · rw [dif_pos hk]
          rcases k with ⟨kv, hkv⟩; rcases l with ⟨lv, hlv⟩
          rcases hk with ⟨hk1, hk2⟩; dsimp only at hk1 hk2
          simp only [Fin.ext_iff]
          interval_cases lv <;> interval_cases kv <;> simp [glueVec]
        · have hne : (⟨3 + l.val, by omega⟩ : Fin 22) ≠ k := fun e => hk (by simp [← e]; omega)
          simp [hk, hne, Ne.symm hne]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hl
      exact hl
    rw [congr_fun hzs ⟨18 + j.val, by omega⟩]
    simp only [mulVec, dotProduct, bMat]
    have hterm : ∀ k : Fin 22,
        (if h : 3 ≤ k.val ∧ k.val < 6 then glueVec ⟨k.val - 3, by omega⟩ ⟨18 + j.val, by omega⟩
         else if (⟨18 + j.val, by omega⟩ : Fin 22) = k then 5 else 0) * s k =
        if k = ⟨18 + j.val, by omega⟩ then 5 * y j else 0 := by
      intro k
      by_cases hk : 3 ≤ k.val ∧ k.val < 6
      · have hsk : s k = 0 := by
          have ek : k = ⟨3 + (⟨k.val - 3, by omega⟩ : Fin 3).val, by omega⟩ := by
            ext; dsimp; omega
          rw [ek]; exact hs3 _
        have hne : k ≠ ⟨18 + j.val, by omega⟩ := by intro e; simp [Fin.ext_iff] at e; omega
        simp [hk, hsk, hne]
      · by_cases hkj : k = ⟨18 + j.val, by omega⟩
        · subst hkj; simp [hk, y]
        · simp [hk, hkj, Ne.symm hkj]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hnorm : dotProduct z (g0 *ᵥ z) = 25 * dotProduct r (gram *ᵥ r) := by
    calc dotProduct z (g0 *ᵥ z)
        = dotProduct z ((tMatᵀ * gram * tMat) *ᵥ z) := by rw [tMat_gram_tMat]
      _ = dotProduct (tMat *ᵥ z) (gram *ᵥ (tMat *ᵥ z)) := by
          rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec]
      _ = 25 * dotProduct r (gram *ᵥ r) := by
          rw [htz, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  have hnorm2 : dotProduct z (g0 *ᵥ z) = 25 * dotProduct y (g4 *ᵥ y) := by
    simp only [dotProduct, mulVec]
    rw [sum_fin22_split]
    have h1 : (∑ i : Fin 18, z ⟨i.val, by omega⟩ *
        ∑ k : Fin 22, g0 ⟨i.val, by omega⟩ k * z k) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hz_low i, zero_mul]
    rw [h1, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sum_fin22_split]
    have h2 : (∑ i : Fin 18, g0 ⟨18 + j.val, by omega⟩ ⟨i.val, by omega⟩ *
        z ⟨i.val, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hz_low i, mul_zero]
    rw [h2, zero_add, hz_hi j]
    have h3 : (∑ k : Fin 4, g0 ⟨18 + j.val, by omega⟩ ⟨18 + k.val, by omega⟩ *
        z ⟨18 + k.val, by omega⟩) = 5 * ∑ k : Fin 4, g4 j k * y k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hz_hi k]
      simp only [g0, show ¬(18 + j.val < 18) by omega, show ¬(18 + k.val < 18) by omega,
        ↓reduceDIte]
      have ej : (⟨18 + j.val - 18, by omega⟩ : Fin 4) = j := by ext; dsimp; omega
      have ek : (⟨18 + k.val - 18, by omega⟩ : Fin 4) = k := by ext; dsimp; omega
      rw [ej, ek]; ring
    rw [h3]; ring
  exact g4_no_minus_two y (by omega)

/-! ### Part 4: Exact icosahedral rotation group `rotationImage pFrame = range rhoHom` -/

private def mkPerm5 (f g : Fin 5 → Fin 5)
    (h1 : ∀ x : Fin 5, g (f x) = x) (h2 : ∀ x : Fin 5, f (g x) = x) : Equiv.Perm (Fin 5) :=
  ⟨f, g, h1, h2⟩

private def pA : Equiv.Perm (Fin 5) :=
  mkPerm5 ![1, 2, 3, 4, 0] ![4, 0, 1, 2, 3]
    (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl)

private def pB : Equiv.Perm (Fin 5) :=
  mkPerm5 ![1, 0, 3, 2, 4] ![1, 0, 3, 2, 4]
    (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl)

private lemma pA_mem : pA ∈ alternatingGroup (Fin 5) := by
  have heq : pA = Equiv.swap 0 4 * Equiv.swap 0 3 * Equiv.swap 0 2 * Equiv.swap 0 1 := by
    ext x; fin_cases x <;> rfl
  rw [heq, Equiv.Perm.mem_alternatingGroup]
  simp [Equiv.Perm.sign_mul]

private lemma pB_mem : pB ∈ alternatingGroup (Fin 5) := by
  have heq : pB = Equiv.swap 0 1 * Equiv.swap 2 3 := by ext x; fin_cases x <;> rfl
  rw [heq, Equiv.Perm.mem_alternatingGroup]
  simp [Equiv.Perm.sign_mul]

private def gA : alternatingGroup (Fin 5) := ⟨pA, pA_mem⟩
private def gB : alternatingGroup (Fin 5) := ⟨pB, pB_mem⟩

private lemma alt5_gen (H : Subgroup (alternatingGroup (Fin 5)))
    (hA : gA ∈ H) (hB : gB ∈ H) : H = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hfix0 : ∃ h0 ∈ H, ((h0 * g : alternatingGroup (Fin 5)) : Equiv.Perm (Fin 5)) 0 = 0 := by
    obtain ⟨k, hk⟩ : ∃ k : Fin 5, (g : Equiv.Perm (Fin 5)) 0 = k := ⟨_, rfl⟩
    refine ⟨gA ^ (5 - k.val), H.pow_mem hA _, ?_⟩
    change (pA ^ (5 - k.val)) ((g : Equiv.Perm (Fin 5)) 0) = 0
    rw [hk]; fin_cases k <;> rfl
  rcases hfix0 with ⟨h0, hh0, hg0⟩
  set g1 := h0 * g
  have hfix1 : ∃ h1 ∈ H, ((h1 * g1 : alternatingGroup (Fin 5)) : Equiv.Perm (Fin 5)) 0 = 0 ∧
      ((h1 * g1 : alternatingGroup (Fin 5)) : Equiv.Perm (Fin 5)) 1 = 1 := by
    obtain ⟨k, hk⟩ : ∃ k : Fin 5, (g1 : Equiv.Perm (Fin 5)) 1 = k := ⟨_, rfl⟩
    have hk0 : k ≠ 0 := fun e => by
      have := (g1 : Equiv.Perm (Fin 5)).injective ((hk.trans e).trans hg0.symm); omega
    have w2 : (gA * gA * gB * gA * gB)⁻¹ ∈ H :=
      H.inv_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem hA hA) hB) hA) hB)
    have w3 : (gB * gA)⁻¹ ∈ H := H.inv_mem (H.mul_mem hB hA)
    have w4 : (gB * gA * gB * gA)⁻¹ ∈ H :=
      H.inv_mem (H.mul_mem (H.mul_mem (H.mul_mem hB hA) hB) hA)
    fin_cases k
    · exact absurd rfl hk0
    · exact ⟨1, H.one_mem, by simpa using hg0, by simpa using hk⟩
    · refine ⟨(gA * gA * gB * gA * gB)⁻¹, w2, ?_, ?_⟩
      · change (pA * pA * pB * pA * pB)⁻¹ ((g1 : Equiv.Perm (Fin 5)) 0) = 0; rw [hg0]; rfl
      · change (pA * pA * pB * pA * pB)⁻¹ ((g1 : Equiv.Perm (Fin 5)) 1) = 1; rw [hk]; rfl
    · refine ⟨(gB * gA)⁻¹, w3, ?_, ?_⟩
      · change (pB * pA)⁻¹ ((g1 : Equiv.Perm (Fin 5)) 0) = 0; rw [hg0]; rfl
      · change (pB * pA)⁻¹ ((g1 : Equiv.Perm (Fin 5)) 1) = 1; rw [hk]; rfl
    · refine ⟨(gB * gA * gB * gA)⁻¹, w4, ?_, ?_⟩
      · change (pB * pA * pB * pA)⁻¹ ((g1 : Equiv.Perm (Fin 5)) 0) = 0; rw [hg0]; rfl
      · change (pB * pA * pB * pA)⁻¹ ((g1 : Equiv.Perm (Fin 5)) 1) = 1; rw [hk]; rfl
  rcases hfix1 with ⟨h1, hh1, hg10, hg11⟩
  set g2 := h1 * g1
  set gC := gB * gA * gA * gA * gB * gA * gA
  have hgC : gC ∈ H :=
    H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem hB hA) hA) hA) hB) hA) hA
  have hfix2 : ∃ h2 ∈ H, ((h2 * g2 : alternatingGroup (Fin 5)) : Equiv.Perm (Fin 5)) 0 = 0 ∧
      ((h2 * g2 : alternatingGroup (Fin 5)) : Equiv.Perm (Fin 5)) 1 = 1 ∧
      ((h2 * g2 : alternatingGroup (Fin 5)) : Equiv.Perm (Fin 5)) 2 = 2 := by
    obtain ⟨k, hk⟩ : ∃ k : Fin 5, (g2 : Equiv.Perm (Fin 5)) 2 = k := ⟨_, rfl⟩
    have hk0 : k ≠ 0 := fun e => by
      have := (g2 : Equiv.Perm (Fin 5)).injective ((hk.trans e).trans hg10.symm); omega
    have hk1 : k ≠ 1 := fun e => by
      have := (g2 : Equiv.Perm (Fin 5)).injective ((hk.trans e).trans hg11.symm); omega
    fin_cases k
    · exact absurd rfl hk0
    · exact absurd rfl hk1
    · exact ⟨1, H.one_mem, by simpa using hg10, by simpa using hg11, by simpa using hk⟩
    · refine ⟨gC⁻¹, H.inv_mem hgC, ?_, ?_, ?_⟩
      · change (pB * pA * pA * pA * pB * pA * pA)⁻¹ ((g2 : Equiv.Perm (Fin 5)) 0) = 0
        rw [hg10]; rfl
      · change (pB * pA * pA * pA * pB * pA * pA)⁻¹ ((g2 : Equiv.Perm (Fin 5)) 1) = 1
        rw [hg11]; rfl
      · change (pB * pA * pA * pA * pB * pA * pA)⁻¹ ((g2 : Equiv.Perm (Fin 5)) 2) = 2
        rw [hk]; rfl
    · refine ⟨gC, hgC, ?_, ?_, ?_⟩
      · change (pB * pA * pA * pA * pB * pA * pA) ((g2 : Equiv.Perm (Fin 5)) 0) = 0
        rw [hg10]; rfl
      · change (pB * pA * pA * pA * pB * pA * pA) ((g2 : Equiv.Perm (Fin 5)) 1) = 1
        rw [hg11]; rfl
      · change (pB * pA * pA * pA * pB * pA * pA) ((g2 : Equiv.Perm (Fin 5)) 2) = 2
        rw [hk]; rfl
  rcases hfix2 with ⟨h2, hh2, hf0, hf1, hf2⟩
  set g3 := h2 * g2
  have hg3 : g3 = 1 := by
    let σ : Equiv.Perm (Fin 5) := (g3 : Equiv.Perm (Fin 5))
    have hσ3 : σ 3 = 3 ∨ σ 3 = 4 := by
      have : (σ 3).val ≠ 0 := fun e => by have := σ.injective ((Fin.ext e).trans hf0.symm); omega
      have : (σ 3).val ≠ 1 := fun e => by have := σ.injective ((Fin.ext e).trans hf1.symm); omega
      have : (σ 3).val ≠ 2 := fun e => by have := σ.injective ((Fin.ext e).trans hf2.symm); omega
      have : (σ 3).val < 5 := (σ 3).isLt
      simp only [Fin.ext_iff]; omega
    rcases hσ3 with h33 | h34
    · have h44 : σ 4 = 4 := by
        have : (σ 4).val ≠ 0 := fun e => by have := σ.injective ((Fin.ext e).trans hf0.symm); omega
        have : (σ 4).val ≠ 1 := fun e => by have := σ.injective ((Fin.ext e).trans hf1.symm); omega
        have : (σ 4).val ≠ 2 := fun e => by have := σ.injective ((Fin.ext e).trans hf2.symm); omega
        have : (σ 4).val ≠ 3 := fun e => by have := σ.injective ((Fin.ext e).trans h33.symm); omega
        have : (σ 4).val < 5 := (σ 4).isLt
        ext; dsimp; omega
      apply Subtype.ext; apply Equiv.ext; intro x; change σ x = x
      fin_cases x
      · exact hf0
      · exact hf1
      · exact hf2
      · exact h33
      · exact h44
    · exfalso
      have h43 : σ 4 = 3 := by
        have : (σ 4).val ≠ 0 := fun e => by have := σ.injective ((Fin.ext e).trans hf0.symm); omega
        have : (σ 4).val ≠ 1 := fun e => by have := σ.injective ((Fin.ext e).trans hf1.symm); omega
        have : (σ 4).val ≠ 2 := fun e => by have := σ.injective ((Fin.ext e).trans hf2.symm); omega
        have : (σ 4).val ≠ 4 := fun e => by have := σ.injective ((Fin.ext e).trans h34.symm); omega
        have : (σ 4).val < 5 := (σ 4).isLt
        ext; dsimp; omega
      have hsw : σ = Equiv.swap 3 4 := by
        ext x; fin_cases x
        · exact congr_arg Fin.val hf0
        · exact congr_arg Fin.val hf1
        · exact congr_arg Fin.val hf2
        · exact congr_arg Fin.val h34
        · exact congr_arg Fin.val h43
      have hsgn : Equiv.Perm.sign σ = 1 := Equiv.Perm.mem_alternatingGroup.mp g3.2
      rw [hsw, Equiv.Perm.sign_swap (by omega)] at hsgn
      norm_num at hsgn
  have hprod : g = (h2 * (h1 * h0))⁻¹ * g3 := by simp [g3, g2, g1, mul_assoc]
  rw [hprod, hg3, mul_one]
  exact H.inv_mem (H.mul_mem hh2 (H.mul_mem hh1 hh0))

private lemma alt5_of_closed {P : alternatingGroup (Fin 5) → Prop}
    (h1 : P 1) (hmul : ∀ x y, P x → P y → P (x * y)) (hA : P gA) (hB : P gB) :
    ∀ g, P g := by
  have hpow : ∀ x, P x → ∀ n : ℕ, P (x ^ n) := by
    intro x hx n; induction n with
    | zero => simpa using h1
    | succ n ihn => rw [pow_succ]; exact hmul _ _ ihn hx
  let H : Subgroup (alternatingGroup (Fin 5)) :=
    { carrier := {x | P x}
      one_mem' := h1
      mul_mem' := hmul _ _
      inv_mem' := fun {x} hx => by
        have hfin : x⁻¹ = x ^ (Fintype.card (alternatingGroup (Fin 5)) - 1) := by
          apply inv_eq_of_mul_eq_one_right
          rw [← pow_succ', Nat.sub_add_cancel Fintype.card_pos, pow_card_eq_one]
        rw [hfin]; exact hpow x hx _ }
  intro g
  have : g ∈ H := by rw [alt5_gen H hA hB]; trivial
  exact this

private def cyc : Fin 6 → Equiv.Perm (Fin 5)
  | 0 => mkPerm5 ![1, 2, 3, 4, 0] ![4, 0, 1, 2, 3]
      (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl)
  | 1 => mkPerm5 ![3, 0, 4, 2, 1] ![1, 4, 3, 0, 2]
      (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl)
  | 2 => mkPerm5 ![4, 3, 1, 0, 2] ![3, 2, 4, 1, 0]
      (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl)
  | 3 => mkPerm5 ![2, 0, 4, 1, 3] ![1, 3, 0, 4, 2]
      (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl)
  | 4 => mkPerm5 ![4, 3, 0, 2, 1] ![2, 4, 3, 1, 0]
      (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl)
  | 5 => mkPerm5 ![2, 4, 1, 0, 3] ![3, 2, 0, 4, 1]
      (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl)

private lemma cyc_distinct :
    (∀ i j : Fin 6, cyc i = cyc j → i = j) ∧
    (∀ i j : Fin 6, cyc i ≠ (cyc j)⁻¹) := by
  refine ⟨?_, ?_⟩
  · intro i j h
    have h0 : (cyc i 0).val = (cyc j 0).val := congr_arg Fin.val (Equiv.Perm.ext_iff.mp h 0)
    have h1 : (cyc i 1).val = (cyc j 1).val := congr_arg Fin.val (Equiv.Perm.ext_iff.mp h 1)
    have h2 : (cyc i 2).val = (cyc j 2).val := congr_arg Fin.val (Equiv.Perm.ext_iff.mp h 2)
    fin_cases i <;> fin_cases j <;>
      first | rfl | (dsimp [cyc, pA, mkPerm5] at h0 h1 h2; omega)
  · intro i j h
    have h0 : (cyc i 0).val = ((cyc j)⁻¹ 0).val := congr_arg Fin.val (Equiv.Perm.ext_iff.mp h 0)
    have h1 : (cyc i 1).val = ((cyc j)⁻¹ 1).val := congr_arg Fin.val (Equiv.Perm.ext_iff.mp h 1)
    have h2 : (cyc i 2).val = ((cyc j)⁻¹ 2).val := congr_arg Fin.val (Equiv.Perm.ext_iff.mp h 2)
    fin_cases i <;> fin_cases j <;>
      (dsimp [cyc, pA, mkPerm5] at h0 h1 h2; omega)

private lemma alt5_conj_cyc (g : alternatingGroup (Fin 5)) (j : Fin 6) :
    ∃ i : Fin 6, (g : Equiv.Perm (Fin 5)) * cyc j * (g : Equiv.Perm (Fin 5))⁻¹ = cyc i ∨
      (g : Equiv.Perm (Fin 5)) * cyc j * (g : Equiv.Perm (Fin 5))⁻¹ = (cyc i)⁻¹ := by
  revert j
  refine alt5_of_closed (P := fun x => ∀ k : Fin 6, ∃ i : Fin 6,
    (x : Equiv.Perm (Fin 5)) * cyc k * (x : Equiv.Perm (Fin 5))⁻¹ = cyc i ∨
    (x : Equiv.Perm (Fin 5)) * cyc k * (x : Equiv.Perm (Fin 5))⁻¹ = (cyc i)⁻¹)
    (fun k => ⟨k, Or.inl (by simp)⟩) ?_ ?_ ?_ g
  · intro x y hx hy k
    have hmulc : ((x * y : alternatingGroup (Fin 5)) : Equiv.Perm (Fin 5)) * cyc k *
        ((x * y : alternatingGroup (Fin 5)) : Equiv.Perm (Fin 5))⁻¹ =
        (x : Equiv.Perm (Fin 5)) * ((y : Equiv.Perm (Fin 5)) * cyc k *
          (y : Equiv.Perm (Fin 5))⁻¹) * (x : Equiv.Perm (Fin 5))⁻¹ := by
      simp [mul_assoc]
    have hinvc : ∀ p q : Equiv.Perm (Fin 5), p * q⁻¹ * p⁻¹ = (p * q * p⁻¹)⁻¹ := fun p q => by
      simp [mul_assoc]
    rcases hy k with ⟨i1, hi1 | hi1⟩ <;> rcases hx i1 with ⟨i2, hi2 | hi2⟩
    · exact ⟨i2, Or.inl (by rw [hmulc, hi1, hi2])⟩
    · exact ⟨i2, Or.inr (by rw [hmulc, hi1, hi2])⟩
    · exact ⟨i2, Or.inr (by rw [hmulc, hi1, hinvc, hi2])⟩
    · exact ⟨i2, Or.inl (by rw [hmulc, hi1, hinvc, hi2, inv_inv])⟩
  · intro k; fin_cases k
    · exact ⟨0, Or.inl (by ext x; fin_cases x <;> rfl)⟩
    · exact ⟨5, Or.inl (by ext x; fin_cases x <;> rfl)⟩
    · exact ⟨1, Or.inl (by ext x; fin_cases x <;> rfl)⟩
    · exact ⟨2, Or.inl (by ext x; fin_cases x <;> rfl)⟩
    · exact ⟨3, Or.inl (by ext x; fin_cases x <;> rfl)⟩
    · exact ⟨4, Or.inl (by ext x; fin_cases x <;> rfl)⟩
  · intro k; fin_cases k
    · exact ⟨1, Or.inl (by ext x; fin_cases x <;> rfl)⟩
    · exact ⟨0, Or.inl (by ext x; fin_cases x <;> rfl)⟩
    · exact ⟨5, Or.inl (by ext x; fin_cases x <;> rfl)⟩
    · exact ⟨3, Or.inr (by ext x; fin_cases x <;> rfl)⟩
    · exact ⟨4, Or.inr (by ext x; fin_cases x <;> rfl)⟩
    · exact ⟨2, Or.inl (by ext x; fin_cases x <;> rfl)⟩

private def rho6 (g : alternatingGroup (Fin 5)) : Matrix (Fin 6) (Fin 6) ℤ := fun i j =>
  if (g : Equiv.Perm (Fin 5)) * cyc j * (g : Equiv.Perm (Fin 5))⁻¹ = cyc i then 1
  else if (g : Equiv.Perm (Fin 5)) * cyc j * (g : Equiv.Perm (Fin 5))⁻¹ = (cyc i)⁻¹ then -1
  else 0

private lemma rho6_one : rho6 1 = 1 := by
  ext i j
  simp only [rho6, Subgroup.coe_one, one_mul, inv_one, mul_one, Matrix.one_apply]
  by_cases h : j = i
  · subst h; simp
  · have h1 : cyc j ≠ cyc i := fun e => h (cyc_distinct.1 j i e)
    simp [h1, cyc_distinct.2 j i, Ne.symm h]

private lemma rho6_mul (g h : alternatingGroup (Fin 5)) : rho6 (g * h) = rho6 g * rho6 h := by
  ext i j
  rw [Matrix.mul_apply]
  have hinvc : ∀ p q : Equiv.Perm (Fin 5), p * q⁻¹ * p⁻¹ = (p * q * p⁻¹)⁻¹ := fun p q => by
    simp [mul_assoc]
  rcases alt5_conj_cyc h j with ⟨k, hk | hk⟩
  · have hcol : ∀ m : Fin 6, rho6 h m j = if m = k then 1 else 0 := by
      intro m; simp only [rho6, hk]
      by_cases hmk : m = k
      · subst hmk; simp
      · have h1 : cyc k ≠ cyc m := fun e => hmk (cyc_distinct.1 k m e).symm
        simp [h1, cyc_distinct.2 k m, hmk]
    simp_rw [hcol, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hc : ((g * h : alternatingGroup (Fin 5)) : Equiv.Perm (Fin 5)) * cyc j *
        ((g * h : alternatingGroup (Fin 5)) : Equiv.Perm (Fin 5))⁻¹ =
        (g : Equiv.Perm (Fin 5)) * cyc k * (g : Equiv.Perm (Fin 5))⁻¹ := by
      calc _ = (g : Equiv.Perm (Fin 5)) * ((h : Equiv.Perm (Fin 5)) * cyc j *
            (h : Equiv.Perm (Fin 5))⁻¹) * (g : Equiv.Perm (Fin 5))⁻¹ := by simp [mul_assoc]
        _ = _ := by rw [hk]
    unfold rho6; rw [hc]
  · have hcol : ∀ m : Fin 6, rho6 h m j = if m = k then -1 else 0 := by
      intro m; simp only [rho6, hk]
      by_cases hmk : m = k
      · subst hmk; simp [(cyc_distinct.2 m m).symm]
      · have h1 : (cyc k)⁻¹ ≠ cyc m := fun e => cyc_distinct.2 m k e.symm
        have h2 : (cyc k)⁻¹ ≠ (cyc m)⁻¹ := fun e => hmk (cyc_distinct.1 k m (inv_inj.mp e)).symm
        simp [h1, h2, hmk]
    simp_rw [hcol, mul_ite, mul_neg_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hc : ((g * h : alternatingGroup (Fin 5)) : Equiv.Perm (Fin 5)) * cyc j *
        ((g * h : alternatingGroup (Fin 5)) : Equiv.Perm (Fin 5))⁻¹ =
        ((g : Equiv.Perm (Fin 5)) * cyc k * (g : Equiv.Perm (Fin 5))⁻¹)⁻¹ := by
      calc _ = (g : Equiv.Perm (Fin 5)) * ((h : Equiv.Perm (Fin 5)) * cyc j *
            (h : Equiv.Perm (Fin 5))⁻¹) * (g : Equiv.Perm (Fin 5))⁻¹ := by simp [mul_assoc]
        _ = _ := by rw [hk, hinvc]
    have hne : cyc i ≠ (cyc i)⁻¹ := cyc_distinct.2 i i
    simp only [rho6, hc]
    set u := (g : Equiv.Perm (Fin 5)) * cyc k * (g : Equiv.Perm (Fin 5))⁻¹
    by_cases h1 : u = cyc i
    · rw [h1, if_neg hne.symm, if_pos rfl, if_pos rfl]
    · by_cases h2 : u = (cyc i)⁻¹
      · rw [h2, inv_inv, if_pos rfl, if_neg hne.symm, if_pos rfl]; norm_num
      · have h1' : u⁻¹ ≠ cyc i := fun e => h2 (by rw [← e, inv_inv])
        have h2' : u⁻¹ ≠ (cyc i)⁻¹ := fun e => h1 (inv_inj.mp e)
        rw [if_neg h1', if_neg h2', if_neg h1, if_neg h2]; norm_num

private def a6Mat : Matrix (Fin 6) (Fin 6) ℤ := !![
  1, 0, 0, 0, 0, 0;
  0, 0, 1, 0, 0, 0;
  0, 0, 0, 1, 0, 0;
  0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 1;
  0, 1, 0, 0, 0, 0]

private def b6Mat : Matrix (Fin 6) (Fin 6) ℤ := !![
  0, 1, 0,  0,  0, 0;
  1, 0, 0,  0,  0, 0;
  0, 0, 0,  0,  0, 1;
  0, 0, 0, -1,  0, 0;
  0, 0, 0,  0, -1, 0;
  0, 0, 1,  0,  0, 0]

private lemma perm5_eq_iff (p q : Equiv.Perm (Fin 5)) :
    p = q ↔ p 0 = q 0 ∧ p 1 = q 1 ∧ p 2 = q 2 ∧ p 3 = q 3 ∧ p 4 = q 4 :=
  ⟨fun h => by simp [h], fun ⟨h0, h1, h2, h3, h4⟩ => by
    ext x; fin_cases x
    · exact congr_arg Fin.val h0
    · exact congr_arg Fin.val h1
    · exact congr_arg Fin.val h2
    · exact congr_arg Fin.val h3
    · exact congr_arg Fin.val h4⟩

private lemma rho6_gA : rho6 gA = a6Mat := by
  have hj : ∀ j : Fin 6, ∃ i : Fin 6, pA * cyc j * pA⁻¹ = cyc i ∧
      ∀ m : Fin 6, a6Mat m j = if m = i then 1 else 0 := by
    intro j; fin_cases j
    · exact ⟨0, by rw [perm5_eq_iff]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩, fun m => by fin_cases m <;> rfl⟩
    · exact ⟨5, by rw [perm5_eq_iff]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩, fun m => by fin_cases m <;> rfl⟩
    · exact ⟨1, by rw [perm5_eq_iff]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩, fun m => by fin_cases m <;> rfl⟩
    · exact ⟨2, by rw [perm5_eq_iff]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩, fun m => by fin_cases m <;> rfl⟩
    · exact ⟨3, by rw [perm5_eq_iff]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩, fun m => by fin_cases m <;> rfl⟩
    · exact ⟨4, by rw [perm5_eq_iff]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩, fun m => by fin_cases m <;> rfl⟩
  ext m j
  rcases hj j with ⟨i, hi, ha⟩
  rw [ha m]; simp only [rho6]; change (if pA * cyc j * pA⁻¹ = cyc m then (1 : ℤ) else
    if pA * cyc j * pA⁻¹ = (cyc m)⁻¹ then -1 else 0) = _
  rw [hi]
  by_cases hmi : m = i
  · subst hmi; simp
  · have h1 : cyc i ≠ cyc m := fun e => hmi (cyc_distinct.1 i m e).symm
    have h2 : cyc i ≠ (cyc m)⁻¹ := cyc_distinct.2 i m
    simp [h1, h2, hmi]

private lemma rho6_gB : rho6 gB = b6Mat := by
  have hj : ∀ j : Fin 6, (∃ i : Fin 6, pB * cyc j * pB⁻¹ = cyc i ∧
      ∀ m : Fin 6, b6Mat m j = if m = i then 1 else 0) ∨
      (∃ i : Fin 6, pB * cyc j * pB⁻¹ = (cyc i)⁻¹ ∧
      ∀ m : Fin 6, b6Mat m j = if m = i then -1 else 0) := by
    intro j; fin_cases j
    · exact Or.inl ⟨1, by rw [perm5_eq_iff]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩, fun m => by fin_cases m <;> rfl⟩
    · exact Or.inl ⟨0, by rw [perm5_eq_iff]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩, fun m => by fin_cases m <;> rfl⟩
    · exact Or.inl ⟨5, by rw [perm5_eq_iff]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩, fun m => by fin_cases m <;> rfl⟩
    · exact Or.inr ⟨3, by rw [perm5_eq_iff]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩, fun m => by fin_cases m <;> rfl⟩
    · exact Or.inr ⟨4, by rw [perm5_eq_iff]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩, fun m => by fin_cases m <;> rfl⟩
    · exact Or.inl ⟨2, by rw [perm5_eq_iff]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩, fun m => by fin_cases m <;> rfl⟩
  ext m j
  rcases hj j with ⟨i, hi, hb⟩ | ⟨i, hi, hb⟩
  · rw [hb m]; simp only [rho6]; change (if pB * cyc j * pB⁻¹ = cyc m then (1 : ℤ) else
      if pB * cyc j * pB⁻¹ = (cyc m)⁻¹ then -1 else 0) = _
    rw [hi]
    by_cases hmi : m = i
    · subst hmi; simp
    · have h1 : cyc i ≠ cyc m := fun e => hmi (cyc_distinct.1 i m e).symm
      have h2 : cyc i ≠ (cyc m)⁻¹ := cyc_distinct.2 i m
      simp [h1, h2, hmi]
  · rw [hb m]; simp only [rho6]; change (if pB * cyc j * pB⁻¹ = cyc m then (1 : ℤ) else
      if pB * cyc j * pB⁻¹ = (cyc m)⁻¹ then -1 else 0) = _
    rw [hi]
    by_cases hmi : m = i
    · subst hmi
      have h1 : (cyc m)⁻¹ ≠ cyc m := fun e => cyc_distinct.2 m m e.symm
      simp [h1]
    · have h1 : (cyc i)⁻¹ ≠ cyc m := fun e => cyc_distinct.2 m i e.symm
      have h2 : (cyc i)⁻¹ ≠ (cyc m)⁻¹ := fun e => hmi (cyc_distinct.1 i m (inv_inj.mp e)).symm
      simp [h1, h2, hmi]

private lemma rho6_orth_and_seidel (g : alternatingGroup (Fin 5)) :
    (rho6 g)ᵀ * rho6 g = 1 ∧ (rho6 g)ᵀ * seidel * rho6 g = seidel := by
  refine alt5_of_closed (P := fun x => (rho6 x)ᵀ * rho6 x = 1 ∧ (rho6 x)ᵀ * seidel * rho6 x = seidel)
    (by simp [rho6_one]) ?_ ?_ ?_ g
  · rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨?_, ?_⟩
    · calc (rho6 (x * y))ᵀ * rho6 (x * y)
          = (rho6 y)ᵀ * ((rho6 x)ᵀ * rho6 x) * rho6 y := by
            simp [rho6_mul, transpose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hx1, mul_one, hy1]
    · calc (rho6 (x * y))ᵀ * seidel * rho6 (x * y)
          = (rho6 y)ᵀ * ((rho6 x)ᵀ * seidel * rho6 x) * rho6 y := by
            simp [rho6_mul, transpose_mul, Matrix.mul_assoc]
        _ = seidel := by rw [hx2, hy2]
  · rw [rho6_gA]; constructor <;> (ext i j; fin_cases i <;> fin_cases j <;> rfl)
  · rw [rho6_gB]; constructor <;> (ext i j; fin_cases i <;> fin_cases j <;> rfl)

private lemma rho6_comm_seidel (g : alternatingGroup (Fin 5)) :
    rho6 g * seidel = seidel * rho6 g := by
  rcases rho6_orth_and_seidel g with ⟨h1, h2⟩
  calc rho6 g * seidel = rho6 g * ((rho6 g)ᵀ * seidel * rho6 g) := by rw [h2]
    _ = (rho6 g * (rho6 g)ᵀ) * seidel * rho6 g := by simp [Matrix.mul_assoc]
    _ = seidel * rho6 g := by rw [mul_eq_one_comm.mp h1, one_mul]

private def rho4 (g : alternatingGroup (Fin 5)) : Matrix (Fin 4) (Fin 4) ℤ := fun i j =>
  if (g : Equiv.Perm (Fin 5)) ⟨j.val, by omega⟩ = ⟨i.val, by omega⟩ then 1
  else if (g : Equiv.Perm (Fin 5)) ⟨j.val, by omega⟩ = 4 then -1
  else 0

private lemma rho4_one : rho4 1 = 1 := by
  ext i j; simp [rho4, Matrix.one_apply, Fin.ext_iff]; omega

private lemma rho4_mul (g h : alternatingGroup (Fin 5)) : rho4 (g * h) = rho4 g * rho4 h := by
  ext i j
  rw [Matrix.mul_apply]
  set m : Fin 5 := (h : Equiv.Perm (Fin 5)) ⟨j.val, by omega⟩
  by_cases hm : m.val < 4
  · set m4 : Fin 4 := ⟨m.val, hm⟩
    have hcol : ∀ k : Fin 4, rho4 h k j = if k = m4 then 1 else 0 := by
      intro k
      have hmne : m ≠ 4 := by intro e; simp [Fin.ext_iff] at e; omega
      have heq : m = ⟨k.val, by omega⟩ ↔ k = m4 := by simp [m4, Fin.ext_iff]; exact eq_comm
      simp [rho4, show (h : Equiv.Perm (Fin 5)) ⟨j.val, by omega⟩ = m from rfl, hmne, heq]
    simp_rw [hcol, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hhm : (h : Equiv.Perm (Fin 5)) ⟨j.val, by omega⟩ = ⟨m4.val, by omega⟩ := rfl
    simp only [rho4, Subgroup.coe_mul, Equiv.Perm.mul_apply, hhm]
  · have hm4 : m = 4 := by ext; dsimp; omega
    have hcol : ∀ k : Fin 4, rho4 h k j = -1 := by
      intro k
      have hne : (4 : Fin 5) ≠ ⟨k.val, by omega⟩ := by simp [Fin.ext_iff]; omega
      simp [rho4, show (h : Equiv.Perm (Fin 5)) ⟨j.val, by omega⟩ = 4 from hm4, hne]
    simp_rw [hcol, mul_neg_one]
    have hsum : (∑ k : Fin 4, rho4 g i k) =
        -if (g : Equiv.Perm (Fin 5)) 4 = ⟨i.val, by omega⟩ then (1 : ℤ)
         else if (g : Equiv.Perm (Fin 5)) 4 = 4 then -1 else 0 := by
      let σ : Equiv.Perm (Fin 5) := (g : Equiv.Perm (Fin 5))
      obtain ⟨a, ha⟩ : ∃ a : Fin 5, σ⁻¹ ⟨i.val, by omega⟩ = a := ⟨_, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b : Fin 5, σ⁻¹ 4 = b := ⟨_, rfl⟩
      have hab : a ≠ b := fun e => by
        have : (⟨i.val, by omega⟩ : Fin 5) = 4 := σ.symm.injective ((ha.trans e).trans hb.symm)
        simp [Fin.ext_iff] at this; omega
      have h1 : ∀ k : Fin 5, σ k = ⟨i.val, by omega⟩ ↔ k = a := fun k =>
        ⟨fun e => by rw [← ha, ← e]; simp, fun e => by rw [e, ← ha]; simp⟩
      have h2 : ∀ k : Fin 5, σ k = 4 ↔ k = b := fun k =>
        ⟨fun e => by rw [← hb, ← e]; simp, fun e => by rw [e, ← hb]; simp⟩
      have htot : (∑ k : Fin 5,
          (if σ k = ⟨i.val, by omega⟩ then (1 : ℤ) else if σ k = 4 then -1 else 0)) = 0 := by
        simp_rw [h1, h2]
        rw [Finset.sum_congr rfl fun k _ => show
          (if k = a then (1 : ℤ) else if k = b then -1 else 0) =
          (if k = a then 1 else 0) + (if k = b then -1 else 0) by
            by_cases hka : k = a
            · subst hka; simp [hab]
            · simp [hka]]
        simp [Finset.sum_add_distrib]
      rw [Fin.sum_univ_castSucc] at htot
      have hlast : (Fin.last 4 : Fin 5) = 4 := rfl
      rw [hlast] at htot
      have hsame : (∑ k : Fin 4, rho4 g i k) = ∑ k : Fin 4,
          (if σ k.castSucc = ⟨i.val, by omega⟩ then (1 : ℤ)
           else if σ k.castSucc = 4 then -1 else 0) := rfl
      rw [hsame]; change _ = -(if σ 4 = _ then _ else _); linarith
    rw [Finset.sum_neg_distrib, hsum, neg_neg]
    simp only [rho4, Subgroup.coe_mul, Equiv.Perm.mul_apply,
      show (h : Equiv.Perm (Fin 5)) ⟨j.val, by omega⟩ = 4 from hm4]

private lemma rho4_g4 (g : alternatingGroup (Fin 5)) : (rho4 g)ᵀ * g4 * rho4 g = g4 := by
  refine alt5_of_closed (P := fun x => (rho4 x)ᵀ * g4 * rho4 x = g4)
    (by simp [rho4_one]) ?_ ?_ ?_ g
  · intro x y hx hy
    calc (rho4 (x * y))ᵀ * g4 * rho4 (x * y)
        = (rho4 y)ᵀ * ((rho4 x)ᵀ * g4 * rho4 x) * rho4 y := by
          simp [rho4_mul, transpose_mul, Matrix.mul_assoc]
      _ = g4 := by rw [hx, hy]
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · ext i j; fin_cases i <;> fin_cases j <;> rfl

private def rho0 (g : alternatingGroup (Fin 5)) : Matrix (Fin 22) (Fin 22) ℤ := fun i j =>
  if i.val < 18 ∧ j.val < 18 ∧ i.val / 6 = j.val / 6 then
    rho6 g ⟨i.val % 6, by omega⟩ ⟨j.val % 6, by omega⟩
  else if 18 ≤ i.val ∧ 18 ≤ j.val then
    rho4 g ⟨i.val - 18, by omega⟩ ⟨j.val - 18, by omega⟩
  else 0

private lemma rho0_one : rho0 1 = 1 := by
  ext i j
  simp only [rho0, rho6_one, rho4_one, Matrix.one_apply, Fin.ext_iff]
  split_ifs <;> omega

private lemma rho0_mul (g h : alternatingGroup (Fin 5)) : rho0 (g * h) = rho0 g * rho0 h := by
  ext i j
  rw [Matrix.mul_apply, sum_fin22_split]
  by_cases hi : i.val < 18 <;> by_cases hj : j.val < 18
  · have h2 : (∑ k : Fin 4, rho0 g i ⟨18 + k.val, by omega⟩ *
        rho0 h ⟨18 + k.val, by omega⟩ j) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [rho0, hi, show ¬(18 + k.val < 18) by omega]
    rw [h2, add_zero, sum_fin18]
    set bi : Fin 3 := ⟨i.val / 6, by omega⟩
    set bj : Fin 3 := ⟨j.val / 6, by omega⟩
    by_cases hb : bi = bj
    · have hbij : i.val / 6 = j.val / 6 := congr_arg Fin.val hb
      have hlhs0 : rho0 (g * h) i j =
          ∑ r : Fin 6, rho6 g ⟨i.val % 6, by omega⟩ r * rho6 h r ⟨j.val % 6, by omega⟩ := by
        simp only [rho0, hi, hj, hbij, and_self, ↓reduceIte, rho6_mul, Matrix.mul_apply]
      rw [hlhs0]; symm
      rw [Finset.sum_eq_single bi]
      · refine Finset.sum_congr rfl fun r _ => ?_
        have hd1 : j.val / 6 = (idx18 bi r).val / 6 := by simp [idx18, bi, ← hbij]; omega
        have hd2 : (idx18 bi r).val / 6 = j.val / 6 := hd1.symm
        have hm : (idx18 bi r).val % 6 = r.val := by simp [idx18]
        have hlt : (idx18 bi r).val < 18 := (idx18 bi r).isLt
        have hg' : rho0 g i ⟨(idx18 bi r).val, by omega⟩ = rho6 g ⟨i.val % 6, by omega⟩ r := by
          simp only [rho0]; rw [if_pos ⟨hi, hlt, hbij.trans hd1⟩]; simp only [hm]
        have hh' : rho0 h ⟨(idx18 bi r).val, by omega⟩ j = rho6 h r ⟨j.val % 6, by omega⟩ := by
          simp only [rho0]; rw [if_pos ⟨hlt, hj, hd2⟩]; simp only [hm]
        have hlhs : rho0 g i ⟨(idx18 bi r).val, by omega⟩ *
            rho0 h ⟨(idx18 bi r).val, by omega⟩ j =
            rho6 g ⟨i.val % 6, by omega⟩ r * rho6 h r ⟨j.val % 6, by omega⟩ := by
          rw [hg', hh']
        exact hlhs
      · intro b _ hne
        refine Finset.sum_eq_zero fun r _ => ?_
        have hd : i.val / 6 ≠ (idx18 b r).val / 6 := by
          intro e; apply hne; ext; simp [idx18, bi] at e ⊢; omega
        have hg' : rho0 g i ⟨(idx18 b r).val, by omega⟩ = 0 := by
          simp only [rho0]; rw [if_neg (by tauto), if_neg (by omega)]
        have : rho0 g i ⟨(idx18 b r).val, by omega⟩ *
            rho0 h ⟨(idx18 b r).val, by omega⟩ j = 0 := by rw [hg', zero_mul]
        exact this
      · intro h'; exact absurd (Finset.mem_univ bi) h'
    · have hbij : i.val / 6 ≠ j.val / 6 := fun e => hb (Fin.ext e)
      rw [show rho0 (g * h) i j = 0 by simp only [rho0]; rw [if_neg (by tauto), if_neg (by omega)]]
      symm
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun r _ => ?_
      by_cases hbi : i.val / 6 = (idx18 b r).val / 6
      · have hbj : (idx18 b r).val / 6 ≠ j.val / 6 := fun e => hbij (hbi.trans e)
        have hh' : rho0 h ⟨(idx18 b r).val, by omega⟩ j = 0 := by
          have := (idx18 b r).isLt
          simp only [rho0]; rw [if_neg (by tauto), if_neg (by omega)]
        rw [hh', mul_zero]
      · have hg' : rho0 g i ⟨(idx18 b r).val, by omega⟩ = 0 := by
          simp only [rho0]; rw [if_neg (by tauto), if_neg (by omega)]
        rw [hg', zero_mul]
  · rw [show rho0 (g * h) i j = 0 by simp only [rho0]; rw [if_neg (by tauto), if_neg (by omega)]]
    symm
    rw [Finset.sum_eq_zero fun k _ => by
          have : rho0 h ⟨k.val, by omega⟩ j = 0 := by
            simp only [rho0]; rw [if_neg (by omega), if_neg (by omega)]
          rw [this, mul_zero],
        Finset.sum_eq_zero fun k _ => by
          have : rho0 g i ⟨18 + k.val, by omega⟩ = 0 := by
            simp only [rho0]; rw [if_neg (by omega), if_neg (by omega)]
          rw [this, zero_mul], add_zero]
  · rw [show rho0 (g * h) i j = 0 by simp only [rho0]; rw [if_neg (by tauto), if_neg (by omega)]]
    symm
    rw [Finset.sum_eq_zero fun k _ => by
          have : rho0 g i ⟨k.val, by omega⟩ = 0 := by
            simp only [rho0]; rw [if_neg (by omega), if_neg (by omega)]
          rw [this, zero_mul],
        Finset.sum_eq_zero fun k _ => by
          have : rho0 h ⟨18 + k.val, by omega⟩ j = 0 := by
            simp only [rho0]; rw [if_neg (by omega), if_neg (by omega)]
          rw [this, mul_zero], add_zero]
  · have h1 : (∑ k : Fin 18, rho0 g i ⟨k.val, by omega⟩ * rho0 h ⟨k.val, by omega⟩ j) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        have : rho0 g i ⟨k.val, by omega⟩ = 0 := by
          simp only [rho0]; rw [if_neg (by omega), if_neg (by omega)]
        rw [this, zero_mul]
    rw [h1, zero_add]
    have hgh : rho0 (g * h) i j = rho4 (g * h) ⟨i.val - 18, by omega⟩ ⟨j.val - 18, by omega⟩ := by
      simp only [rho0]; rw [if_neg (by omega), if_pos (by omega)]
    rw [hgh, rho4_mul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have ek : (⟨18 + k.val - 18, by omega⟩ : Fin 4) = k := by ext; dsimp; omega
    have hg' : rho0 g i ⟨18 + k.val, by omega⟩ = rho4 g ⟨i.val - 18, by omega⟩ k := by
      simp only [rho0]; rw [if_neg (by omega), if_pos (by omega)]; simp only [ek]
    have hh' : rho0 h ⟨18 + k.val, by omega⟩ j = rho4 h k ⟨j.val - 18, by omega⟩ := by
      simp only [rho0]; rw [if_neg (by omega), if_pos (by omega)]; simp only [ek]
    rw [hg', hh']

private lemma x6_diag_preserves_g18 (X : Matrix (Fin 6) (Fin 6) ℤ)
    (h1 : Xᵀ * X = 1) (hS : Xᵀ * seidel * X = seidel) :
    let D : Matrix (Fin 18) (Fin 18) ℤ := fun i j =>
      if i.val / 6 = j.val / 6 then X ⟨i.val % 6, by omega⟩ ⟨j.val % 6, by omega⟩ else 0
    Dᵀ * g18 * D = g18 := by
  intro D
  ext i j
  set bi : Fin 3 := ⟨i.val / 6, by omega⟩
  set ri : Fin 6 := ⟨i.val % 6, by omega⟩
  set bj : Fin 3 := ⟨j.val / 6, by omega⟩
  set rj : Fin 6 := ⟨j.val % 6, by omega⟩
  have hi : i = idx18 bi ri := by simp [idx18, bi, ri, Fin.ext_iff]; omega
  have hj : j = idx18 bj rj := by simp [idx18, bj, rj, Fin.ext_iff]; omega
  rw [hi, hj]
  have hD : ∀ b1 b2 : Fin 3, ∀ r1 r2 : Fin 6,
      D (idx18 b1 r1) (idx18 b2 r2) = if b1 = b2 then X r1 r2 else 0 := by
    intro b1 b2 r1 r2
    simp only [D, idx18, Fin.ext_iff]
    have hd1 : (6 * b1.val + r1.val) / 6 = b1.val := by omega
    have hd2 : (6 * b2.val + r2.val) / 6 = b2.val := by omega
    have hm1 : (6 * b1.val + r1.val) % 6 = r1.val := by omega
    have hm2 : (6 * b2.val + r2.val) % 6 = r2.val := by omega
    simp [hd1, hd2, hm1, hm2]
  simp only [Matrix.mul_apply, transpose_apply]
  rw [sum_fin18, Finset.sum_eq_single bj]
  · simp_rw [hD, if_true, sum_fin18]
    have hinner : ∀ r2 : Fin 6,
        (∑ b1 : Fin 3, ∑ r1 : Fin 6, (if b1 = bi then X r1 ri else 0) *
          g18 (idx18 b1 r1) (idx18 bj r2)) =
        ∑ r1 : Fin 6, X r1 ri * g18 (idx18 bi r1) (idx18 bj r2) := by
      intro r2; rw [Finset.sum_eq_single bi]
      · simp
      · intro b1 _ hne; simp [hne]
      · intro h'; exact absurd (Finset.mem_univ bi) h'
    refine (Finset.sum_congr rfl fun r2 _ => congr_arg (· * X r2 rj) (by simp_rw [hD]; exact hinner r2)).trans ?_
    simp_rw [g18_entry]
    have hx1 := congr_fun (congr_fun h1 ri) rj
    have hxS := congr_fun (congr_fun hS ri) rj
    simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply] at hx1 hxS
    calc (∑ r2 : Fin 6, (∑ r1 : Fin 6, X r1 ri *
            ((if r1 = r2 then m3A bi bj else 0) + m3B bi bj * seidel r1 r2)) * X r2 rj)
        = m3A bi bj * (∑ r2 : Fin 6, X r2 ri * X r2 rj) +
          m3B bi bj * (∑ r2 : Fin 6, (∑ r1 : Fin 6, X r1 ri * seidel r1 r2) * X r2 rj) := by
          simp_rw [mul_add, Finset.sum_add_distrib, add_mul, Finset.sum_add_distrib,
            Finset.mul_sum, Finset.sum_mul]
          congr 1
          · refine Finset.sum_congr rfl fun r2 _ => by simp [mul_ite]; ring
          · refine Finset.sum_congr rfl fun r2 _ => ?_
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r1 _ => by ring
      _ = (if ri = rj then m3A bi bj else 0) + m3B bi bj * seidel ri rj := by
          rw [hx1, hxS]; split_ifs <;> ring
  · intro b2 _ hne; refine Finset.sum_eq_zero fun r2 _ => by rw [hD, if_neg hne, mul_zero]
  · intro h'; exact absurd (Finset.mem_univ bj) h'

private lemma rho0_g0 (g : alternatingGroup (Fin 5)) : (rho0 g)ᵀ * g0 * rho0 g = g0 := by
  have h18 := x6_diag_preserves_g18 (rho6 g)
    (rho6_orth_and_seidel g).1 (rho6_orth_and_seidel g).2
  have h4 := rho4_g4 g
  ext i j
  simp only [Matrix.mul_apply, transpose_apply]
  rw [sum_fin22_split]
  by_cases hi : i.val < 18 <;> by_cases hj : j.val < 18
  · have h2 : (∑ k : Fin 4, (∑ a : Fin 22, rho0 g a i * g0 a ⟨18 + k.val, by omega⟩) *
        rho0 g ⟨18 + k.val, by omega⟩ j) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [rho0, hj, show ¬(18 + k.val < 18) by omega]
    rw [h2, add_zero]
    let D : Matrix (Fin 18) (Fin 18) ℤ := fun a b =>
      if a.val / 6 = b.val / 6 then rho6 g ⟨a.val % 6, by omega⟩ ⟨b.val % 6, by omega⟩ else 0
    have h18' : (Dᵀ * g18 * D) ⟨i.val, hi⟩ ⟨j.val, hj⟩ = g18 ⟨i.val, hi⟩ ⟨j.val, hj⟩ :=
      congr_fun (congr_fun h18 ⟨i.val, hi⟩) ⟨j.val, hj⟩
    simp only [Matrix.mul_apply, transpose_apply] at h18'
    have hg0ij : g0 i j = g18 ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by simp [g0, hi, hj]
    rw [hg0ij, ← h18']
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    · rw [sum_fin22_split]
      have h3 : (∑ l : Fin 4, rho0 g ⟨18 + l.val, by omega⟩ i *
          g0 ⟨18 + l.val, by omega⟩ ⟨k.val, by omega⟩) = 0 :=
        Finset.sum_eq_zero fun l _ => by simp [rho0, hi, show ¬(18 + l.val < 18) by omega]
      rw [h3, add_zero]
      refine Finset.sum_congr rfl fun a _ => by
        have hg' : g0 ⟨a.val, by omega⟩ ⟨k.val, by omega⟩ = g18 a k := by
          simp only [g0]; rw [dif_pos a.isLt, dif_pos k.isLt]
        have hr' : rho0 g ⟨a.val, by omega⟩ i =
            if a.val / 6 = i.val / 6 then rho6 g ⟨a.val % 6, by omega⟩ ⟨i.val % 6, by omega⟩
            else 0 := by
          by_cases hd : a.val / 6 = i.val / 6
          · simp only [rho0]; rw [if_pos ⟨a.isLt, hi, hd⟩, if_pos hd]
          · simp only [rho0]; rw [if_neg (by tauto), if_neg (by omega), if_neg hd]
        rw [hg', hr']
    · by_cases hd : k.val / 6 = j.val / 6
      · simp only [rho0, D]; rw [if_pos ⟨k.isLt, hj, hd⟩, if_pos hd]
      · simp only [rho0, D]; rw [if_neg (by tauto), if_neg (by omega), if_neg hd]
  · rw [show g0 i j = 0 by simp only [g0, hi, hj, ↓reduceDIte]]
    rw [Finset.sum_eq_zero fun k _ => by
          have : rho0 g ⟨k.val, by omega⟩ j = 0 := by
            simp only [rho0]; rw [if_neg (by omega), if_neg (by omega)]
          rw [this, mul_zero],
        Finset.sum_eq_zero fun k _ => ?_, add_zero]
    suffices (∑ a : Fin 22, rho0 g a i * g0 a ⟨18 + k.val, by omega⟩) = 0 by rw [this, zero_mul]
    rw [sum_fin22_split,
        Finset.sum_eq_zero fun a _ => by
          have : g0 ⟨a.val, by omega⟩ ⟨18 + k.val, by omega⟩ = 0 := by
            simp only [g0]; rw [dif_pos a.isLt, dif_neg (by omega)]
          rw [this, mul_zero],
        Finset.sum_eq_zero fun a _ => by
          have : rho0 g ⟨18 + a.val, by omega⟩ i = 0 := by
            simp only [rho0]; rw [if_neg (by omega), if_neg (by omega)]
          rw [this, zero_mul], add_zero]
  · rw [show g0 i j = 0 by simp only [g0, hi, hj, ↓reduceDIte]]
    rw [Finset.sum_eq_zero fun k _ => ?_,
        Finset.sum_eq_zero fun k _ => by
          have : rho0 g ⟨18 + k.val, by omega⟩ j = 0 := by
            simp only [rho0]; rw [if_neg (by omega), if_neg (by omega)]
          rw [this, mul_zero], add_zero]
    suffices (∑ a : Fin 22, rho0 g a i * g0 a ⟨k.val, by omega⟩) = 0 by rw [this, zero_mul]
    rw [sum_fin22_split,
        Finset.sum_eq_zero fun a _ => by
          have : rho0 g ⟨a.val, by omega⟩ i = 0 := by
            simp only [rho0]; rw [if_neg (by omega), if_neg (by omega)]
          rw [this, zero_mul],
        Finset.sum_eq_zero fun a _ => by
          have : g0 ⟨18 + a.val, by omega⟩ ⟨k.val, by omega⟩ = 0 := by
            simp only [g0]; rw [dif_neg (by omega), dif_pos k.isLt]
          rw [this, mul_zero], add_zero]
  · have h1 : (∑ k : Fin 18, (∑ a : Fin 22, rho0 g a i * g0 a ⟨k.val, by omega⟩) *
        rho0 g ⟨k.val, by omega⟩ j) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        have : rho0 g ⟨k.val, by omega⟩ j = 0 := by
          simp only [rho0]; rw [if_neg (by omega), if_neg (by omega)]
        rw [this, mul_zero]
    rw [h1, zero_add]
    simp only [g0, hi, hj, ↓reduceDIte]
    rw [← congr_fun (congr_fun h4 ⟨i.val - 18, by omega⟩) ⟨j.val - 18, by omega⟩]
    simp only [Matrix.mul_apply, transpose_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have ek : (⟨18 + k.val - 18, by omega⟩ : Fin 4) = k := by ext; dsimp; omega
    congr 1
    · rw [sum_fin22_split,
          Finset.sum_eq_zero fun a _ => by
            have : g0 ⟨a.val, by omega⟩ ⟨18 + k.val, by omega⟩ = 0 := by
              simp only [g0]; rw [dif_pos a.isLt, dif_neg (by omega)]
            exact (congr_arg (rho0 g ⟨a.val, by omega⟩ i * ·) this).trans (mul_zero _), zero_add]
      refine Finset.sum_congr rfl fun a _ => ?_
      have ea : (⟨18 + a.val - 18, by omega⟩ : Fin 4) = a := by ext; dsimp; omega
      have hr' : rho0 g ⟨18 + a.val, by omega⟩ i = rho4 g a ⟨i.val - 18, by omega⟩ := by
        simp only [rho0]; rw [if_neg (by omega), if_pos (by omega)]; simp only [ea]
      have hg' : g0 ⟨18 + a.val, by omega⟩ ⟨18 + k.val, by omega⟩ = g4 a k := by
        simp only [g0]; rw [dif_neg (by omega), dif_neg (by omega)]
        simp only [ea, ek]
      exact congr_arg₂ (· * ·) hr' hg'
    · simp only [rho0]; rw [if_neg (by omega), if_pos (by omega)]; simp only [ek]

private def yLA : Matrix (Fin 22) (Fin 22) ℤ := !![
   1,  2,  0,  0,  1, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  2,  1,  0,  1, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  5,  0,  1,  2, -2,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0;
   0, -2,  0,  0, -1,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1;
   0, -2,  0,  0, -1,  2,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0, -1;
   0,  2,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0, -1;
   0,  2,  0,  1,  1, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1, -1]

private def yLB : Matrix (Fin 22) (Fin 22) ℤ := !![
   0,  1,  2, -1,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   1,  0,  2, -1,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  5, -2,  2,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0;
   0,  0, -2,  1, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0;
   0,  0, -2,  1, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0;
   0,  0,  2, -1,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1;
   0,  0,  2, -1,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0]

private def a4Mat : Matrix (Fin 4) (Fin 4) ℤ := !![
   0,  0,  0, -1;
   1,  0,  0, -1;
   0,  1,  0, -1;
   0,  0,  1, -1]

private def b4Mat : Matrix (Fin 4) (Fin 4) ℤ := !![
   0,  1,  0,  0;
   1,  0,  0,  0;
   0,  0,  0,  1;
   0,  0,  1,  0]

private lemma rho4_gA : rho4 gA = a4Mat := by ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma rho4_gB : rho4 gB = b4Mat := by ext i j; fin_cases i <;> fin_cases j <;> rfl

private def rho0A : Matrix (Fin 22) (Fin 22) ℤ := !![
   1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0, -1;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0, -1;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1, -1]

private def rho0B : Matrix (Fin 22) (Fin 22) ℤ := !![
   0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0]

private def bMatYLA : Matrix (Fin 22) (Fin 22) ℤ := !![
   5,  0,  0, -2, -1, -2,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  5, -2,  2,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  5,  0,  1,  2, -2,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  5,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  5,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  5,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  5,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  5,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  5,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  5,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  5,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  5,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  5,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  5,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  5,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  2, -1,  2,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -5;
   0,  0,  0,  2,  0,  4,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  5,  0,  0, -5;
   0,  0,  0,  3, -3,  4,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  5,  0, -5;
   0,  0,  0,  3, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  5, -5]

private def bMatYLB : Matrix (Fin 22) (Fin 22) ℤ := !![
   0,  5,  0,  1,  2, -2,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   5,  0,  0, -2, -1, -2,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  5, -2,  2,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  5,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  5,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  5,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0, -5,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -5,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  5,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  5,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  5,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  5,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -5,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -5,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  5,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  1, -2,  2,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  5,  0,  0;
   0,  0,  0,  0,  1,  2,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  5,  0,  0,  0;
   0,  0,  0, -2,  1, -2,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  5;
   0,  0,  0,  1,  0, -2,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  5,  0]

private lemma rho0_gA_eq : rho0 gA = rho0A := by
  have h : rho0 gA = fun i j =>
      if i.val < 18 ∧ j.val < 18 ∧ i.val / 6 = j.val / 6 then
        a6Mat ⟨i.val % 6, by omega⟩ ⟨j.val % 6, by omega⟩
      else if 18 ≤ i.val ∧ 18 ≤ j.val then
        a4Mat ⟨i.val - 18, by omega⟩ ⟨j.val - 18, by omega⟩
      else 0 := by ext i j; simp only [rho0, rho6_gA, rho4_gA]
  rw [h]; exact mat22_eq_tuples _ _ fun i => by fin_cases i <;> rfl

private lemma rho0_gB_eq : rho0 gB = rho0B := by
  have h : rho0 gB = fun i j =>
      if i.val < 18 ∧ j.val < 18 ∧ i.val / 6 = j.val / 6 then
        b6Mat ⟨i.val % 6, by omega⟩ ⟨j.val % 6, by omega⟩
      else if 18 ≤ i.val ∧ 18 ≤ j.val then
        b4Mat ⟨i.val - 18, by omega⟩ ⟨j.val - 18, by omega⟩
      else 0 := by ext i j; simp only [rho0, rho6_gB, rho4_gB]
  rw [h]; exact mat22_eq_tuples _ _ fun i => by fin_cases i <;> rfl

private def bMatExp : Matrix (Fin 22) (Fin 22) ℤ := !![
   5,  0,  0, -2, -1, -2,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  5,  0,  1,  2, -2,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  5, -2,  2,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  5,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  5,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  5,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  5,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  5,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  5,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  5,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  5,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  5,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  5,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  5,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  5,  0,  0,  0,  0;
   0,  0,  0,  0,  1,  2,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  5,  0,  0,  0;
   0,  0,  0,  1, -2,  2,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  5,  0,  0;
   0,  0,  0,  1,  0, -2,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  5,  0;
   0,  0,  0, -2,  1, -2,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  5]

private lemma bMat_eq : bMat = bMatExp := mat22_eq_tuples _ _ fun i => by fin_cases i <;> rfl

private lemma bMatExp_mul_yLA : bMatExp * yLA = bMatYLA :=
  mat22_mul_fast _ _ _ fun i => by fin_cases i <;> rfl

private lemma rho0A_mul_bMatExp : rho0A * bMatExp = bMatYLA :=
  mat22_mul_fast _ _ _ fun i => by fin_cases i <;> rfl

private lemma bMatExp_mul_yLB : bMatExp * yLB = bMatYLB :=
  mat22_mul_fast _ _ _ fun i => by fin_cases i <;> rfl

private lemma rho0B_mul_bMatExp : rho0B * bMatExp = bMatYLB :=
  mat22_mul_fast _ _ _ fun i => by fin_cases i <;> rfl

private lemma rho0_integral (g : alternatingGroup (Fin 5)) :
    ∃ Y : Matrix (Fin 22) (Fin 22) ℤ, bMat * Y = rho0 g * bMat := by
  refine alt5_of_closed (P := fun x => ∃ Y : Matrix (Fin 22) (Fin 22) ℤ, bMat * Y = rho0 x * bMat)
    ⟨1, by simp [rho0_one]⟩ ?_ ?_ ?_ g
  · rintro x y ⟨Yx, hYx⟩ ⟨Yy, hYy⟩
    refine ⟨Yx * Yy, ?_⟩
    rw [← Matrix.mul_assoc, hYx, Matrix.mul_assoc, hYy, ← Matrix.mul_assoc, rho0_mul]
  · exact ⟨yLA, by rw [rho0_gA_eq, bMat_eq, bMatExp_mul_yLA, rho0A_mul_bMatExp]⟩
  · exact ⟨yLB, by rw [rho0_gB_eq, bMat_eq, bMatExp_mul_yLB, rho0B_mul_bMatExp]⟩

private noncomputable def rho3 (g : alternatingGroup (Fin 5)) : Matrix (Fin 3) (Fin 3) ℝ :=
  uMatᵀ * ((rho6 g).map Int.cast) * uMat

private lemma x6_mul_uMat (X : Matrix (Fin 6) (Fin 6) ℤ) (hcomm : X * seidel = seidel * X) :
    (X.map Int.cast : Matrix (Fin 6) (Fin 6) ℝ) * uMat =
      uMat * (uMatᵀ * (X.map Int.cast) * uMat) := by
  have hcR : (X.map Int.cast : Matrix (Fin 6) (Fin 6) ℝ) * seidel.map Int.cast =
      seidel.map Int.cast * X.map Int.cast := by
    rw [← map_int_mul, hcomm, map_int_mul]
  have hr : (2 * rt5) • (uMat * (uMatᵀ * (X.map Int.cast) * uMat)) =
      (2 * rt5) • ((X.map Int.cast : Matrix (Fin 6) (Fin 6) ℝ) * uMat) := by
    set XR : Matrix (Fin 6) (Fin 6) ℝ := X.map Int.cast
    set SR : Matrix (Fin 6) (Fin 6) ℝ := seidel.map Int.cast
    have hcommR : SR * XR = XR * SR := hcR.symm
    have hstep1 : ((rt5 • (1 : Matrix (Fin 6) (Fin 6) ℝ) + SR) * XR) =
        XR * (rt5 • (1 : Matrix (Fin 6) (Fin 6) ℝ) + SR) := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, hcommR]
    have hstep2 : (rt5 • (1 : Matrix (Fin 6) (Fin 6) ℝ) + SR) * uMat = (2 * rt5) • uMat := by
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, seidel_mul_uMat, ← add_smul, two_mul]
    calc (2 * rt5) • (uMat * (uMatᵀ * XR * uMat))
        = ((2 * rt5) • (uMat * uMatᵀ)) * XR * uMat := by
          simp only [Matrix.mul_assoc, Matrix.smul_mul]
      _ = ((rt5 • (1 : Matrix (Fin 6) (Fin 6) ℝ) + SR) * XR) * uMat := by rw [uMat_mul_uMatT]
      _ = XR * ((rt5 • (1 : Matrix (Fin 6) (Fin 6) ℝ) + SR) * uMat) := by
          rw [hstep1, Matrix.mul_assoc]
      _ = (2 * rt5) • (XR * uMat) := by rw [hstep2, Matrix.mul_smul]
  exact (smul_right_injective _ (by linarith [rt5_pos] : (2 * rt5) ≠ 0) hr).symm

private lemma rho6_mul_uMat (g : alternatingGroup (Fin 5)) :
    ((rho6 g).map Int.cast : Matrix (Fin 6) (Fin 6) ℝ) * uMat = uMat * rho3 g :=
  x6_mul_uMat (rho6 g) (rho6_comm_seidel g)

private lemma rho3_one : rho3 1 = 1 := by
  simp [rho3, rho6_one, show ((1 : Matrix (Fin 6) (Fin 6) ℤ).map Int.cast :
    Matrix (Fin 6) (Fin 6) ℝ) = 1 by ext i j; simp [Matrix.one_apply], uMat_orth]

private lemma rho3_mul (g h : alternatingGroup (Fin 5)) : rho3 (g * h) = rho3 g * rho3 h := by
  unfold rho3
  have hm : ((rho6 (g * h)).map Int.cast : Matrix (Fin 6) (Fin 6) ℝ) =
      ((rho6 g).map Int.cast : Matrix (Fin 6) (Fin 6) ℝ) *
      ((rho6 h).map Int.cast : Matrix (Fin 6) (Fin 6) ℝ) := by
    rw [rho6_mul, map_int_mul]
  rw [hm]
  calc uMatᵀ * (((rho6 g).map Int.cast : Matrix (Fin 6) (Fin 6) ℝ) *
          ((rho6 h).map Int.cast : Matrix (Fin 6) (Fin 6) ℝ)) * uMat
      = uMatᵀ * ((rho6 g).map Int.cast : Matrix (Fin 6) (Fin 6) ℝ) *
          (((rho6 h).map Int.cast : Matrix (Fin 6) (Fin 6) ℝ) * uMat) := by
        simp only [Matrix.mul_assoc]
    _ = uMatᵀ * ((rho6 g).map Int.cast : Matrix (Fin 6) (Fin 6) ℝ) * (uMat * rho3 h) := by
        rw [rho6_mul_uMat h]
    _ = (uMatᵀ * ((rho6 g).map Int.cast : Matrix (Fin 6) (Fin 6) ℝ) * uMat) * (rho3 h) := by
        simp only [Matrix.mul_assoc]

private noncomputable def rhoHom :
    alternatingGroup (Fin 5) →* (Matrix (Fin 3) (Fin 3) ℝ)ˣ where
  toFun g :=
    { val := rho3 g
      inv := rho3 g⁻¹
      val_inv := by rw [← rho3_mul, mul_inv_cancel, rho3_one]
      inv_val := by rw [← rho3_mul, inv_mul_cancel, rho3_one] }
  map_one' := Units.ext rho3_one
  map_mul' g h := Units.ext (rho3_mul g h)

private lemma r3_explicit (X : Matrix (Fin 6) (Fin 6) ℤ) (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hXR : (X.map Int.cast : Matrix (Fin 6) (Fin 6) ℝ) * uRaw = uRaw * R) :
    uMatᵀ * X.map Int.cast * uMat = R := by
  have hXu : (X.map Int.cast : Matrix (Fin 6) (Fin 6) ℝ) * uMat = uMat * R := by
    simp [uMat, Matrix.mul_smul, Matrix.smul_mul, hXR]
  rw [Matrix.mul_assoc, hXu, ← Matrix.mul_assoc, uMat_orth, one_mul]

private lemma rho3_det (g : alternatingGroup (Fin 5)) : (rho3 g).det = 1 := by
  refine alt5_of_closed (P := fun x => (rho3 x).det = 1) (by simp [rho3_one])
    (fun x y hx hy => by rw [rho3_mul, det_mul, hx, hy, mul_one]) ?_ ?_ g
  · set RA : Matrix (Fin 3) (Fin 3) ℝ := !![
      (phi - 1) / 2,       phi / 2, -(1 : ℝ) / 2;
           -phi / 2,   (1 : ℝ) / 2, (phi - 1) / 2;
        (1 : ℝ) / 2, (phi - 1) / 2,       phi / 2]
    have hRA : (a6Mat.map Int.cast : Matrix (Fin 6) (Fin 6) ℝ) * uRaw = uRaw * RA := by
      have hp := phi_sq
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [a6Mat, uRaw, RA, Matrix.mul_apply, Fin.sum_univ_succ] <;> linarith
    have heq : rho3 gA = RA := by unfold rho3; rw [rho6_gA]; exact r3_explicit a6Mat RA hRA
    rw [heq, det_fin_three]
    have hdet : RA.det =
        ((phi - 1) / 2) * ((1 / 2) * (phi / 2) - ((phi - 1) / 2) * ((phi - 1) / 2)) -
        (phi / 2) * ((-phi / 2) * (phi / 2) - ((phi - 1) / 2) * (1 / 2)) +
        (-1 / 2) * ((-phi / 2) * ((phi - 1) / 2) - (1 / 2) * (1 / 2)) := by
      rw [det_fin_three]; simp [RA]; ring
    rw [← det_fin_three, hdet]
    linear_combination (3 / 4 : ℝ) * phi_sq
  · set RB : Matrix (Fin 3) (Fin 3) ℝ := !![
          -phi / 2,   (1 : ℝ) / 2, (phi - 1) / 2;
       (1 : ℝ) / 2, (phi - 1) / 2,       phi / 2;
     (phi - 1) / 2,       phi / 2,  -(1 : ℝ) / 2]
    have hRB : (b6Mat.map Int.cast : Matrix (Fin 6) (Fin 6) ℝ) * uRaw = uRaw * RB := by
      have hp := phi_sq
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [b6Mat, uRaw, RB, Matrix.mul_apply, Fin.sum_univ_succ] <;> linarith
    have heq : rho3 gB = RB := by unfold rho3; rw [rho6_gB]; exact r3_explicit b6Mat RB hRB
    rw [heq, det_fin_three]
    have hdet : RB.det =
        (-phi / 2) * (((phi - 1) / 2) * (-1 / 2) - (phi / 2) * (phi / 2)) -
        (1 / 2) * ((1 / 2) * (-1 / 2) - (phi / 2) * ((phi - 1) / 2)) +
        ((phi - 1) / 2) * ((1 / 2) * (phi / 2) - ((phi - 1) / 2) * ((phi - 1) / 2)) := by
      rw [det_fin_three]; simp [RB]; ring
    rw [← det_fin_three, hdet]
    linear_combination (3 / 4 : ℝ) * phi_sq

private lemma rhoHom_injective : Function.Injective rhoHom := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro g hg
  have hr3 : rho3 g = 1 := congr_arg Units.val hg
  have hu : (((rho6 g - 1).map Int.cast : Matrix (Fin 6) (Fin 6) ℝ)) * uMat = 0 := by
    have hsub : ((rho6 g - 1).map Int.cast : Matrix (Fin 6) (Fin 6) ℝ) =
        (rho6 g).map Int.cast - 1 := by ext i j; simp [Matrix.one_apply]
    rw [hsub, Matrix.sub_mul, rho6_mul_uMat, hr3, Matrix.mul_one, Matrix.one_mul, sub_self]
  set Mq : Matrix (Fin 6) (Fin 6) ℚ := (rho6 g - 1).map Int.cast
  have hMq : Mq = 0 := rat_mat_mul_uMat_eq_zero Mq (by convert hu using 2; ext i j; simp [Mq])
  have hr6 : rho6 g = 1 := sub_eq_zero.mp (Matrix.ext fun i j => by
    have := congr_fun (congr_fun hMq i) j
    simp only [Mq, Matrix.map_apply, Matrix.zero_apply, Int.cast_eq_zero] at this
    exact this)
  have hfix : ∀ i : Fin 6, (g : Equiv.Perm (Fin 5)) * cyc i = cyc i * (g : Equiv.Perm (Fin 5)) := by
    intro i
    have h1 : rho6 g i i = 1 := by rw [hr6]; simp
    simp only [rho6] at h1
    by_cases he : (g : Equiv.Perm (Fin 5)) * cyc i * (g : Equiv.Perm (Fin 5))⁻¹ = cyc i
    · exact eq_mul_of_mul_inv_eq he
    · rw [if_neg he] at h1; split_ifs at h1; omega
  let σ : Equiv.Perm (Fin 5) := (g : Equiv.Perm (Fin 5))
  have hpow : ∀ n : ℕ, σ ((pA ^ n) 0) = (pA ^ n) (σ 0) := by
    intro n; induction n with
    | zero => simp
    | succ n ihn =>
      simp only [pow_succ', Equiv.Perm.mul_apply]
      have := Equiv.Perm.ext_iff.mp (hfix 0) ((pA ^ n) 0)
      simp only [Equiv.Perm.mul_apply, cyc] at this
      change σ (pA ((pA ^ n) 0)) = pA (σ ((pA ^ n) 0)) at this
      rw [ihn] at this; exact this
  obtain ⟨k, hke⟩ : ∃ k : Fin 5, σ 0 = k := ⟨_, rfl⟩
  have hσ : ∀ x : Fin 5, σ x = (pA ^ k.val) x := by
    intro x
    have hx : ∃ n : Fin 5, (pA ^ n.val) 0 = x := by
      fin_cases x
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
    rcases hx with ⟨n, rfl⟩
    rw [hpow n.val, hke]
    have hk : k = (pA ^ k.val) 0 := by fin_cases k <;> rfl
    conv_lhs => rw [hk]
    simp [← Equiv.Perm.mul_apply, ← pow_add, add_comm]
  have hk0 : k = 0 := by
    have h10 : ((pA ^ k.val) (cyc 1 0)).val = (cyc 1 ((pA ^ k.val) 0)).val := by
      have := Equiv.Perm.ext_iff.mp (hfix 1) 0
      simp only [Equiv.Perm.mul_apply] at this
      change σ (cyc 1 0) = cyc 1 (σ 0) at this
      rw [hσ, hσ] at this; exact congr_arg Fin.val this
    fin_cases k <;> first | rfl | (exact nomatch h10)
  apply Subtype.ext; apply Equiv.ext; intro x; change σ x = x; rw [hσ, hk0]; simp

private lemma rho0_mul_p0 (g : alternatingGroup (Fin 5)) :
    ((rho0 g).map Int.cast : Matrix (Fin 22) (Fin 22) ℝ) * p0 = p0 * rho3 g := by
  ext i k
  rw [Matrix.mul_apply, sum_fin22_split]
  simp only [Matrix.map_apply]
  by_cases hi : i.val < 18
  · have h2 : (∑ j : Fin 4, (rho0 g i ⟨18 + j.val, by omega⟩ : ℝ) *
        p0 ⟨18 + j.val, by omega⟩ k) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [p0, show ¬(18 + j.val < 18) by omega]
    rw [h2, add_zero, sum_fin18]
    set bi : Fin 3 := ⟨i.val / 6, by omega⟩
    set ri : Fin 6 := ⟨i.val % 6, by omega⟩
    rw [Finset.sum_eq_single bi]
    · have hsum : (∑ r : Fin 6, (rho0 g i ⟨(idx18 bi r).val, by omega⟩ : ℝ) *
          p0 ⟨(idx18 bi r).val, by omega⟩ k) =
          cSqrt⁻¹ * alVec bi *
            (((rho6 g).map Int.cast : Matrix (Fin 6) (Fin 6) ℝ) * uMat) ri k := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hlt : (idx18 bi r).val < 18 := (idx18 bi r).isLt
        have hd : i.val / 6 = (idx18 bi r).val / 6 := by simp [idx18, bi]; omega
        have hm : (idx18 bi r).val % 6 = r.val := by simp [idx18]
        simp only [rho0, hi, hlt, hd, and_self, ↓reduceIte, p0, ↓reduceDIte, p18, hm,
          Matrix.map_apply]
        have eb : (⟨(idx18 bi r).val / 6, by omega⟩ : Fin 3) = bi := by ext; simp [idx18]; omega
        rw [eb]; ring
      rw [hsum, rho6_mul_uMat g]
      simp [p0, hi, p18, bi, ri, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
    · intro b _ hne
      refine Finset.sum_eq_zero fun r _ => ?_
      have hd : i.val / 6 ≠ (idx18 b r).val / 6 := by
        intro e; apply hne; ext; simp [idx18, bi] at e ⊢; omega
      simp [rho0, hd, show ¬(18 ≤ i.val) by omega]
    · intro h'; exact absurd (Finset.mem_univ bi) h'
  · have hrhs : (p0 * rho3 g) i k = 0 := by simp [Matrix.mul_apply, p0, hi]
    rw [hrhs,
        Finset.sum_eq_zero fun j _ => by simp [rho0, hi, show ¬(18 ≤ j.val) by omega],
        Finset.sum_eq_zero fun j _ => by simp [p0, show ¬(18 + j.val < 18) by omega], add_zero]

private lemma range_sub_rotationImage :
    Set.range (fun g => (rhoHom g : Matrix (Fin 3) (Fin 3) ℝ)) ⊆ rotationImage pFrame := by
  rintro _ ⟨g, rfl⟩
  refine ⟨rho3_det g, ?_⟩
  rcases rho0_integral g with ⟨Yg, hYg⟩
  rcases rho0_integral g⁻¹ with ⟨Ygi, hYgi⟩
  have hYmul : Yg * Ygi = 1 := by
    have h5 : (5 : ℤ) • (Yg * Ygi) = (5 : ℤ) • 1 := by
      calc (5 : ℤ) • (Yg * Ygi) = (bAdj * bMat) * Yg * Ygi := by
            rw [bAdj_mul_bMat, Matrix.smul_mul, one_mul, Matrix.smul_mul]
        _ = bAdj * (bMat * Yg) * Ygi := by simp [Matrix.mul_assoc]
        _ = bAdj * rho0 g * (bMat * Ygi) := by rw [hYg]; simp [Matrix.mul_assoc]
        _ = bAdj * (rho0 g * rho0 g⁻¹) * bMat := by rw [hYgi]; simp [Matrix.mul_assoc]
        _ = (5 : ℤ) • 1 := by rw [← rho0_mul, mul_inv_cancel, rho0_one, mul_one, bAdj_mul_bMat]
    ext i j
    have := congr_fun (congr_fun h5 i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at this; omega
  have hYmul' : Ygi * Yg = 1 := mul_eq_one_comm.mp hYmul
  have hbAdjY : Yg * bAdj = bAdj * rho0 g := by
    have h5 : (5 : ℤ) • (Yg * bAdj) = (5 : ℤ) • (bAdj * rho0 g) := by
      calc (5 : ℤ) • (Yg * bAdj) = (bAdj * bMat) * Yg * bAdj := by
            rw [bAdj_mul_bMat, Matrix.smul_mul, one_mul, Matrix.smul_mul]
        _ = bAdj * (bMat * Yg) * bAdj := by simp [Matrix.mul_assoc]
        _ = bAdj * rho0 g * (bMat * bAdj) := by rw [hYg]; simp [Matrix.mul_assoc]
        _ = (5 : ℤ) • (bAdj * rho0 g) := by rw [bMat_mul_bAdj, Matrix.mul_smul, mul_one]
    ext i j
    have := congr_fun (congr_fun h5 i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at this; omega
  have hYgL : Ygᵀ * gL * Yg = gL := by
    have h25 : (25 : ℤ) • (Ygᵀ * gL * Yg) = (25 : ℤ) • gL := by
      calc (25 : ℤ) • (Ygᵀ * gL * Yg)
          = Ygᵀ * (bMatᵀ * g0 * bMat) * Yg := by
            rw [bMat_g0_bMat, Matrix.mul_smul, Matrix.smul_mul]
        _ = (bMat * Yg)ᵀ * g0 * (bMat * Yg) := by simp [transpose_mul, Matrix.mul_assoc]
        _ = bMatᵀ * ((rho0 g)ᵀ * g0 * rho0 g) * bMat := by
            rw [hYg]; simp [transpose_mul, Matrix.mul_assoc]
        _ = (25 : ℤ) • gL := by rw [rho0_g0, bMat_g0_bMat]
    ext i j
    have := congr_fun (congr_fun h25 i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at this; omega
  let Aunit : (Matrix (Fin 22) (Fin 22) ℤ)ˣ :=
    { val := wMat * Yg * qMat
      inv := wMat * Ygi * qMat
      val_inv := by
        calc wMat * Yg * qMat * (wMat * Ygi * qMat)
            = wMat * Yg * (qMat * wMat) * Ygi * qMat := by simp [Matrix.mul_assoc]
          _ = wMat * (Yg * Ygi) * qMat := by rw [qMat_mul_wMat]; simp [Matrix.mul_assoc]
          _ = 1 := by rw [hYmul, mul_one, wMat_mul_qMat]
      inv_val := by
        calc wMat * Ygi * qMat * (wMat * Yg * qMat)
            = wMat * Ygi * (qMat * wMat) * Yg * qMat := by simp [Matrix.mul_assoc]
          _ = wMat * (Ygi * Yg) * qMat := by rw [qMat_mul_wMat]; simp [Matrix.mul_assoc]
          _ = 1 := by rw [hYmul', mul_one, wMat_mul_qMat] }
  refine ⟨Aunit, ?_, ?_⟩
  · calc (wMat * Yg * qMat)ᵀ * gram * (wMat * Yg * qMat)
        = qMatᵀ * (Ygᵀ * (wMatᵀ * gram * wMat) * Yg) * qMat := by
          simp [transpose_mul, Matrix.mul_assoc]
      _ = qMatᵀ * gL * qMat := by rw [wMat_gram_wMat, hYgL]
      _ = gram := qMat_gL_qMat
  · have hAt : (wMat * Yg * qMat) * tMat = tMat * rho0 g := by
      calc wMat * Yg * qMat * (wMat * bAdj)
          = wMat * Yg * (qMat * wMat) * bAdj := by simp [Matrix.mul_assoc]
        _ = wMat * (Yg * bAdj) := by rw [qMat_mul_wMat, mul_one, Matrix.mul_assoc]
        _ = tMat * rho0 g := by rw [hbAdjY]; simp [tMat, Matrix.mul_assoc]
    calc ((wMat * Yg * qMat).map Int.cast : Matrix (Fin 22) (Fin 22) ℝ) * pFrame
        = (((wMat * Yg * qMat) * tMat).map Int.cast) * p0 := by
          simp [pFrame, map_int_mul, Matrix.mul_assoc]
      _ = (tMat.map Int.cast) * (((rho0 g).map Int.cast) * p0) := by
          rw [hAt, map_int_mul, Matrix.mul_assoc]
      _ = pFrame * rho3 g := by rw [rho0_mul_p0]; simp [pFrame, Matrix.mul_assoc]

/-! ### Reverse inclusion `rotationImage pFrame ⊆ range rhoHom` -/

private lemma hm_pos_def (x y z : ℝ) :
    (1 / 200 : ℝ) * (x ^ 2 + y ^ 2 + z ^ 2) ≤
      2 * rt5 * x ^ 2 - 2 * rt5 * x * y + 2 * y ^ 2 +
        2 * (1 - rt5) * y * z + (4 - rt5) * z ^ 2 := by
  have hs := rt5_sq
  rcases rt5_bounds with ⟨hr1, hr2⟩
  have hden : 0 < 4 - rt5 := by linarith
  have key : 0 ≤ (4 - rt5) * ((2 * rt5 * x ^ 2 - 2 * rt5 * x * y + 2 * y ^ 2 +
      2 * (1 - rt5) * y * z + (4 - rt5) * z ^ 2) -
      (1 / 200 : ℝ) * (x ^ 2 + y ^ 2 + z ^ 2)) := by
    have hid : (4 - rt5) * (2 * rt5 * x ^ 2 - 2 * rt5 * x * y + 2 * y ^ 2 +
        2 * (1 - rt5) * y * z + (4 - rt5) * z ^ 2) =
        (8 * rt5 - 10) * (x - (1 / 2 : ℝ) * y) ^ 2 +
        (1 / 2 : ℝ) * ((4 - rt5) * y + 2 * (1 - rt5) * z) ^ 2 +
        (9 - 4 * rt5) * z ^ 2 := by
      linear_combination (-2 * (x - (1 / 2 : ℝ) * y) ^ 2 - z ^ 2) * hs
    rw [mul_sub, hid]
    have hr_tight : rt5 < (2237 / 1000 : ℝ) := by nlinarith [rt5_pos]
    have hyz : (15 / 1000 : ℝ) * y ^ 2 ≤
        (1 / 2 : ℝ) * ((4 - rt5) * y + 2 * (1 - rt5) * z) ^ 2 + (4 / 100 : ℝ) * z ^ 2 := by
      have hsq : 0 ≤ ((703 / 1000 : ℝ) * ((4 - rt5) * y) +
          (500 / 703 : ℝ) * (2 * (1 - rt5) * z)) ^ 2 := sq_nonneg _
      have ha : (4 - rt5) ^ 2 = 21 - 8 * rt5 := by linear_combination hs
      have hb : (1 - rt5) ^ 2 = 6 - 2 * rt5 := by linear_combination hs
      have hrem : (1 / 2 : ℝ) * ((4 - rt5) * y + 2 * (1 - rt5) * z) ^ 2 + (4 / 100 : ℝ) * z ^ 2 -
          ((703 / 1000 : ℝ) * ((4 - rt5) * y) + (500 / 703 : ℝ) * (2 * (1 - rt5) * z)) ^ 2 =
          (1 / 2 - (703 / 1000 : ℝ) ^ 2) * (4 - rt5) ^ 2 * y ^ 2 +
          ((4 / 100 : ℝ) - (4 * (500 / 703 : ℝ) ^ 2 - 2) * (1 - rt5) ^ 2) * z ^ 2 := by ring
      have hc1 : (15 / 1000 : ℝ) ≤ (1 / 2 - (703 / 1000 : ℝ) ^ 2) * (4 - rt5) ^ 2 := by linarith
      have hc2 : 0 ≤ (4 / 100 : ℝ) - (4 * (500 / 703 : ℝ) ^ 2 - 2) * (1 - rt5) ^ 2 := by linarith
      have hy1 : (15 / 1000 : ℝ) * y ^ 2 ≤
          (1 / 2 - (703 / 1000 : ℝ) ^ 2) * (4 - rt5) ^ 2 * y ^ 2 :=
        mul_le_mul_of_nonneg_right hc1 (sq_nonneg y)
      have hz1 : 0 ≤ ((4 / 100 : ℝ) - (4 * (500 / 703 : ℝ) ^ 2 - 2) * (1 - rt5) ^ 2) * z ^ 2 :=
        mul_nonneg hc2 (sq_nonneg z)
      linarith
    have hxy : (1 / 100 : ℝ) * x ^ 2 ≤
        (8 * rt5 - 10) * (x - (1 / 2 : ℝ) * y) ^ 2 + (5 / 1000 : ℝ) * y ^ 2 := by
      have h1 : (1 / 100 : ℝ) * x ^ 2 ≤
          (1 / 50 : ℝ) * (x - (1 / 2 : ℝ) * y) ^ 2 + (5 / 1000 : ℝ) * y ^ 2 := by
        linarith [sq_nonneg (x - y)]
      have h2 : (1 / 50 : ℝ) * (x - (1 / 2 : ℝ) * y) ^ 2 ≤
          (8 * rt5 - 10) * (x - (1 / 2 : ℝ) * y) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      linarith
    have hx0 : (4 - rt5) * ((1 / 200 : ℝ) * x ^ 2) ≤ (1 / 100 : ℝ) * x ^ 2 := by
      have := mul_le_mul_of_nonneg_right (show (4 - rt5) / 200 ≤ 1 / 100 by linarith) (sq_nonneg x)
      linarith
    have hy0 : (4 - rt5) * ((1 / 200 : ℝ) * y ^ 2) ≤ (1 / 100 : ℝ) * y ^ 2 := by
      have := mul_le_mul_of_nonneg_right (show (4 - rt5) / 200 ≤ 1 / 100 by linarith) (sq_nonneg y)
      linarith
    have hz0 : (4 - rt5) * ((1 / 200 : ℝ) * z ^ 2) ≤ (9 - 4 * rt5 - 4 / 100) * z ^ 2 := by
      have := mul_le_mul_of_nonneg_right
        (show (4 - rt5) / 200 ≤ 9 - 4 * rt5 - 4 / 100 by linarith) (sq_nonneg z)
      linarith
    linarith
  nlinarith

private lemma abs_prod_lb (c M a b : ℝ) (h1 : -2 * M ≤ c) (h2 : c ≤ 2 * M) :
    -M * (a ^ 2 + b ^ 2) ≤ c * (a * b) := by
  have hM : 0 ≤ M := by linarith
  by_cases hab : 0 ≤ a * b
  · have := mul_le_mul_of_nonneg_right h1 hab
    have := mul_nonneg hM (sq_nonneg (a - b))
    linarith
  · have := mul_le_mul_of_nonpos_right h2 (le_of_not_ge hab)
    have := mul_nonneg hM (sq_nonneg (a + b))
    linarith

private lemma hp_L_bounds :
    let L0 : ℝ := 2 * rt5 - rt5 * tau
    let L1 : ℝ := -rt5 - 2 * tau - (1 + rt5) * tau ^ 2
    let L2 : ℝ := -(1 + rt5) * tau - (4 + rt5) * tau ^ 2
    (444 / 100 : ℝ) < L0 ∧ L0 < (446 / 100 : ℝ) ∧
    (-227 / 100 : ℝ) < L1 ∧ L1 < (-225 / 100 : ℝ) ∧
    (-47 / 1000 : ℝ) < L2 ∧ L2 < 0 := by
  have hs := rt5_sq
  rcases tau_bounds with ⟨ht1, ht2⟩
  have hrt1 : (2236 / 1000 : ℝ) < rt5 := by
    by_contra h; have := mul_self_le_mul_self (le_of_lt rt5_pos) (le_of_not_gt h); linarith
  have hrt2 : rt5 < (2237 / 1000 : ℝ) := by
    by_contra h; have := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 2237 / 1000) (le_of_not_gt h)
    linarith
  have htp : 0 < tau := by linarith
  have htsq1 : 0 < tau ^ 2 := sq_pos_of_pos htp
  have htsq2 : tau ^ 2 < (2 / 10000 : ℝ) := by
    have := mul_lt_mul'' (show tau < 14 / 1000 by linarith) (show tau < 14 / 1000 by linarith)
      (le_of_lt htp) (le_of_lt htp)
    linarith
  have hrt_t1 : (2 / 100 : ℝ) < rt5 * tau := by
    have := mul_lt_mul'' hrt1 ht1 (by norm_num) (by norm_num); linarith
  have hrt_t2 : rt5 * tau < (31 / 1000 : ℝ) := by
    have := mul_lt_mul'' hrt2 ht2 (le_of_lt rt5_pos) (le_of_lt htp); linarith
  have h1_t1 : (32 / 1000 : ℝ) < (1 + rt5) * tau := by
    have := mul_lt_mul'' (show (3236 / 1000 : ℝ) < 1 + rt5 by linarith) ht1
      (by norm_num) (by norm_num); linarith
  have h1_t2 : (1 + rt5) * tau < (45 / 1000 : ℝ) := by
    have := mul_lt_mul'' (show 1 + rt5 < (3237 / 1000 : ℝ) by linarith) ht2
      (by linarith) (le_of_lt htp); linarith
  have hrt_s1 : 0 < (1 + rt5) * tau ^ 2 := mul_pos (by linarith) htsq1
  have hrt_s2 : (1 + rt5) * tau ^ 2 < (1 / 1000 : ℝ) := by
    have := mul_lt_mul'' (show 1 + rt5 < 4 by linarith) htsq2 (by linarith) (le_of_lt htsq1)
    linarith
  have h4_s1 : 0 < (4 + rt5) * tau ^ 2 := mul_pos (by linarith) htsq1
  have h4_s2 : (4 + rt5) * tau ^ 2 < (2 / 1000 : ℝ) := by
    have := mul_lt_mul'' (show 4 + rt5 < 7 by linarith) htsq2 (by linarith) (le_of_lt htsq1)
    linarith
  dsimp only
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma hp_pos_def (x y z : ℝ) :
    (1 / 200 : ℝ) * (x ^ 2 + y ^ 2 + z ^ 2) ≤
      (2 / cVal) * (dotProduct (m3Plus *ᵥ alVec) ![x, y, z]) ^ 2 -
        dotProduct ![x, y, z] (m3Plus *ᵥ ![x, y, z]) := by
  have hs := rt5_sq
  have hrt1 : (2236 / 1000 : ℝ) < rt5 := by
    by_contra h; have := mul_self_le_mul_self (le_of_lt rt5_pos) (le_of_not_gt h); linarith
  have hrt2 : rt5 < (2237 / 1000 : ℝ) := by
    by_contra h; have := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 2237 / 1000) (le_of_not_gt h)
    linarith
  set L0 : ℝ := 2 * rt5 - rt5 * tau
  set L1 : ℝ := -rt5 - 2 * tau - (1 + rt5) * tau ^ 2
  set L2 : ℝ := -(1 + rt5) * tau - (4 + rt5) * tau ^ 2
  obtain ⟨hL0a, hL0b, hL1a, hL1b, hL2a, hL2b⟩ :
      (444 / 100 : ℝ) < L0 ∧ L0 < (446 / 100 : ℝ) ∧
      (-227 / 100 : ℝ) < L1 ∧ L1 < (-225 / 100 : ℝ) ∧
      (-47 / 1000 : ℝ) < L2 ∧ L2 < 0 := hp_L_bounds
  have hdot : dotProduct (m3Plus *ᵥ alVec) ![x, y, z] = L0 * x + L1 * y + L2 * z := by
    simp [dotProduct, mulVec, m3Plus, m3A, m3B, alVec, L0, L1, L2, Fin.sum_univ_three]; ring
  have hq : dotProduct ![x, y, z] (m3Plus *ᵥ ![x, y, z]) =
      2 * rt5 * x ^ 2 - 2 * rt5 * x * y - 2 * y ^ 2 -
      2 * (1 + rt5) * y * z - (4 + rt5) * z ^ 2 := by
    simp [dotProduct, mulVec, m3Plus, m3A, m3B, Fin.sum_univ_three]; ring
  rw [hdot, hq]
  have hbase : (4 / 9 : ℝ) * (L0 * x + L1 * y + L2 * z) ^ 2 ≤
      (2 / cVal) * (L0 * x + L1 * y + L2 * z) ^ 2 :=
    mul_le_mul_of_nonneg_right
      (by rw [div_le_div_iff₀ (by norm_num) cVal_pos]; linarith [cVal_bounds.2]) (sq_nonneg _)
  have b01 : -(10 / 100 : ℝ) * (x ^ 2 + y ^ 2) ≤
      ((4 / 9 : ℝ) * 2 * L0 * L1 + 2 * rt5 + (44 / 10 : ℝ)) * (x * y) :=
    abs_prod_lb _ (10 / 100) x y
      (by have := mul_lt_mul'' hL0b (show -L1 < 227 / 100 by linarith)
            (by linarith) (by linarith); linarith)
      (by have := mul_lt_mul'' hL0a (show (225 / 100 : ℝ) < -L1 by linarith)
            (by norm_num) (by norm_num); linarith)
  have b02 : -(10 / 100 : ℝ) * (x ^ 2 + z ^ 2) ≤ ((4 / 9 : ℝ) * 2 * L0 * L2) * (x * z) :=
    abs_prod_lb _ (10 / 100) x z
      (by have := mul_lt_mul'' hL0b (show -L2 < 47 / 1000 by linarith)
            (by linarith) (by linarith); linarith)
      (by have := mul_pos (show 0 < L0 by linarith) (show 0 < -L2 by linarith); linarith)
  have b12 : -(10 / 100 : ℝ) * (y ^ 2 + z ^ 2) ≤ ((4 / 9 : ℝ) * 2 * L1 * L2) * (y * z) :=
    abs_prod_lb _ (10 / 100) y z
      (by have := mul_pos (show 0 < -L1 by linarith) (show 0 < -L2 by linarith); linarith)
      (by have := mul_lt_mul'' (show -L1 < 227 / 100 by linarith)
            (show -L2 < 47 / 1000 by linarith) (by linarith) (by linarith); linarith)
  have ex : (425 / 100 : ℝ) * x ^ 2 ≤ ((4 / 9 : ℝ) * L0 ^ 2 - 2 * rt5) * x ^ 2 :=
    mul_le_mul_of_nonneg_right
      (by have := mul_lt_mul'' hL0a hL0a (by norm_num) (by norm_num); linarith) (sq_nonneg x)
  have ey : (220 / 100 : ℝ) * y ^ 2 ≤ (4 / 9 : ℝ) * L1 ^ 2 * y ^ 2 :=
    mul_le_mul_of_nonneg_right
      (by have := mul_lt_mul'' (show (225 / 100 : ℝ) < -L1 by linarith)
            (show (225 / 100 : ℝ) < -L1 by linarith) (by norm_num) (by norm_num); linarith)
      (sq_nonneg y)
  have ez : 0 ≤ (4 / 9 : ℝ) * L2 ^ 2 * z ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg L2)) (sq_nonneg z)
  have ez2 : (623 / 100 : ℝ) * z ^ 2 ≤ (4 + rt5) * z ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg z)
  have bxy : 0 ≤ (4 : ℝ) * (x - (55 / 100 : ℝ) * y) ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  have byz : 0 ≤ (2 : ℝ) * y ^ 2 + 2 * (1 + rt5) * (y * z) + (6 : ℝ) * z ^ 2 := by
    have hsq : 0 ≤ (2 * y + (1 + rt5) * z) ^ 2 := sq_nonneg _
    have h15 : (1 + rt5) ^ 2 = 6 + 2 * rt5 := by linear_combination hs
    have hz3 : 0 ≤ (12 - (6 + 2 * rt5)) * z ^ 2 := mul_nonneg (by linarith) (sq_nonneg z)
    have hid2 : (2 : ℝ) * ((2 : ℝ) * y ^ 2 + 2 * (1 + rt5) * (y * z) + (6 : ℝ) * z ^ 2) =
        (2 * y + (1 + rt5) * z) ^ 2 + (12 - (1 + rt5) ^ 2) * z ^ 2 := by ring
    rw [h15] at hid2; linarith
  have hexp : (4 / 9 : ℝ) * (L0 * x + L1 * y + L2 * z) ^ 2 -
      (2 * rt5 * x ^ 2 - 2 * rt5 * x * y - 2 * y ^ 2 -
        2 * (1 + rt5) * y * z - (4 + rt5) * z ^ 2) =
      ((4 / 9 : ℝ) * L0 ^ 2 - 2 * rt5) * x ^ 2 +
      (4 / 9 : ℝ) * L1 ^ 2 * y ^ 2 +
      (4 / 9 : ℝ) * L2 ^ 2 * z ^ 2 +
      ((4 / 9 : ℝ) * 2 * L0 * L1 + 2 * rt5 + (44 / 10 : ℝ)) * (x * y) +
      ((4 / 9 : ℝ) * 2 * L0 * L2) * (x * z) +
      ((4 / 9 : ℝ) * 2 * L1 * L2) * (y * z) +
      (4 : ℝ) * (x - (55 / 100 : ℝ) * y) ^ 2 +
      ((2 : ℝ) * y ^ 2 + 2 * (1 + rt5) * (y * z) + (6 : ℝ) * z ^ 2) +
      (4 + rt5) * z ^ 2 -
      (4 : ℝ) * x ^ 2 - (121 / 100 : ℝ) * y ^ 2 - (6 : ℝ) * z ^ 2 := by ring
  linarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]

private noncomputable def hForm (x : Fin 18 → ℝ) : ℝ :=
  let v := p18ᵀ *ᵥ ((g18.map Int.cast : Matrix (Fin 18) (Fin 18) ℝ) *ᵥ x)
  2 * dotProduct v v - dotProduct x ((g18.map Int.cast : Matrix (Fin 18) (Fin 18) ℝ) *ᵥ x)

private lemma hForm_coercive (x : Fin 18 → ℝ) :
    (1 / 200 : ℝ) * (∑ i : Fin 18, x i ^ 2) ≤ hForm x := by
  set xp : Fin 3 → Fin 6 → ℝ := fun b r =>
    (x (idx18 b r) + rt5⁻¹ * ∑ r' : Fin 6, (seidel r r' : ℝ) * x (idx18 b r')) / 2
  set xm : Fin 3 → Fin 6 → ℝ := fun b r =>
    (x (idx18 b r) - rt5⁻¹ * ∑ r' : Fin 6, (seidel r r' : ℝ) * x (idx18 b r')) / 2
  have hS_orth : ∀ b1 b2 : Fin 3,
      (∑ r : Fin 6, (∑ r1 : Fin 6, (seidel r r1 : ℝ) * x (idx18 b1 r1)) *
        (∑ r2 : Fin 6, (seidel r r2 : ℝ) * x (idx18 b2 r2))) =
      5 * ∑ r : Fin 6, x (idx18 b1 r) * x (idx18 b2 r) := by
    intro b1 b2
    have hst : ∀ r r1 : Fin 6, (seidel r r1 : ℝ) = (seidel r1 r : ℝ) := fun r r1 => by
      exact_mod_cast congr_fun (congr_fun seidel_transpose r1) r
    have hss : ∀ r1 r2 : Fin 6, (∑ r : Fin 6, (seidel r1 r : ℝ) * (seidel r r2 : ℝ)) =
        if r1 = r2 then 5 else 0 := fun r1 r2 => by
      have := congr_fun (congr_fun seidel_sq r1) r2
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at this
      have h' : (∑ r : Fin 6, (seidel r1 r : ℝ) * (seidel r r2 : ℝ)) =
          5 * if r1 = r2 then 1 else 0 := by exact_mod_cast this
      rw [h']; split_ifs <;> norm_num
    calc _ = ∑ r1 : Fin 6, ∑ r2 : Fin 6, x (idx18 b1 r1) * x (idx18 b2 r2) *
          (∑ r : Fin 6, (seidel r1 r : ℝ) * (seidel r r2 : ℝ)) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r1 _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r2 _ =>
            Finset.sum_congr rfl fun r _ => by rw [hst r r1]; ring
      _ = 5 * ∑ r : Fin 6, x (idx18 b1 r) * x (idx18 b2 r) := by
          simp_rw [hss]; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
  have hcross : ∀ b1 b2 : Fin 3,
      (∑ r : Fin 6, x (idx18 b1 r) * (∑ r2 : Fin 6, (seidel r r2 : ℝ) * x (idx18 b2 r2))) =
      (∑ r : Fin 6, (∑ r1 : Fin 6, (seidel r r1 : ℝ) * x (idx18 b1 r1)) * x (idx18 b2 r)) := by
    intro b1 b2
    have hst : ∀ r r1 : Fin 6, (seidel r r1 : ℝ) = (seidel r1 r : ℝ) := fun r r1 => by
      exact_mod_cast congr_fun (congr_fun seidel_transpose r1) r
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r2 _ =>
      Finset.sum_congr rfl fun r1 _ => by rw [hst r2 r1]; ring
  have hr5i : rt5⁻¹ ^ 2 * 5 = 1 := by
    rw [inv_pow, ← rt5_sq, inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt rt5_pos))]
  have hr5m : rt5 * rt5⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt rt5_pos)
  have hpyth : ∀ b1 b2 : Fin 3,
      (∑ r : Fin 6, xp b1 r * xp b2 r) + (∑ r : Fin 6, xm b1 r * xm b2 r) =
      ∑ r : Fin 6, x (idx18 b1 r) * x (idx18 b2 r) := by
    intro b1 b2
    set S1 := fun r => ∑ r' : Fin 6, (seidel r r' : ℝ) * x (idx18 b1 r')
    set S2 := fun r => ∑ r' : Fin 6, (seidel r r' : ℝ) * x (idx18 b2 r')
    have halg : (∑ r : Fin 6, xp b1 r * xp b2 r) + (∑ r : Fin 6, xm b1 r * xm b2 r) =
        (1 / 2 : ℝ) * (∑ r : Fin 6, x (idx18 b1 r) * x (idx18 b2 r)) +
        (1 / 2 : ℝ) * rt5⁻¹ ^ 2 * (∑ r : Fin 6, S1 r * S2 r) := by
      rw [← Finset.sum_add_distrib]
      have : ∀ r : Fin 6, xp b1 r * xp b2 r + xm b1 r * xm b2 r =
          (1 / 2 : ℝ) * (x (idx18 b1 r) * x (idx18 b2 r)) +
          (1 / 2 : ℝ) * rt5⁻¹ ^ 2 * (S1 r * S2 r) := fun r => by simp only [xp, xm, S1, S2]; ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [halg, hS_orth b1 b2]
    linear_combination (1 / 2 : ℝ) * (∑ r : Fin 6, x (idx18 b1 r) * x (idx18 b2 r)) * hr5i
  have hdiff : ∀ b1 b2 : Fin 3,
      rt5 * ((∑ r : Fin 6, xp b1 r * xp b2 r) - (∑ r : Fin 6, xm b1 r * xm b2 r)) =
      ∑ r : Fin 6, x (idx18 b1 r) * ∑ r' : Fin 6, (seidel r r' : ℝ) * x (idx18 b2 r') := by
    intro b1 b2
    set S1 := fun r => ∑ r' : Fin 6, (seidel r r' : ℝ) * x (idx18 b1 r')
    set S2 := fun r => ∑ r' : Fin 6, (seidel r r' : ℝ) * x (idx18 b2 r')
    have halg : (∑ r : Fin 6, xp b1 r * xp b2 r) - (∑ r : Fin 6, xm b1 r * xm b2 r) =
        (1 / 2 : ℝ) * rt5⁻¹ * ((∑ r : Fin 6, x (idx18 b1 r) * S2 r) +
          (∑ r : Fin 6, S1 r * x (idx18 b2 r))) := by
      rw [← Finset.sum_sub_distrib]
      have : ∀ r : Fin 6, xp b1 r * xp b2 r - xm b1 r * xm b2 r =
          (1 / 2 : ℝ) * rt5⁻¹ * (x (idx18 b1 r) * S2 r + S1 r * x (idx18 b2 r)) :=
        fun r => by simp only [xp, xm, S1, S2]; ring
      simp_rw [this, ← Finset.mul_sum, Finset.sum_add_distrib]
    rw [halg, ← hcross b1 b2]
    linear_combination (∑ r : Fin 6, x (idx18 b1 r) * S2 r) * hr5m
  have hquad : dotProduct x ((g18.map Int.cast : Matrix (Fin 18) (Fin 18) ℝ) *ᵥ x) =
      (∑ r : Fin 6, dotProduct ![xp 0 r, xp 1 r, xp 2 r] (m3Plus *ᵥ ![xp 0 r, xp 1 r, xp 2 r])) +
      (∑ r : Fin 6, dotProduct ![xm 0 r, xm 1 r, xm 2 r]
        (m3Minus *ᵥ ![xm 0 r, xm 1 r, xm 2 r])) := by
    simp only [dotProduct, mulVec, Matrix.map_apply]
    rw [sum_fin18]
    simp_rw [sum_fin18, g18_entry]
    have hblk : ∀ b1 b2 : Fin 3,
        (∑ r1 : Fin 6, x (idx18 b1 r1) * ∑ r2 : Fin 6,
          (((if r1 = r2 then m3A b1 b2 else 0) + m3B b1 b2 * seidel r1 r2 : ℤ) : ℝ) *
          x (idx18 b2 r2)) =
        m3Plus b1 b2 * (∑ r : Fin 6, xp b1 r * xp b2 r) +
        m3Minus b1 b2 * (∑ r : Fin 6, xm b1 r * xm b2 r) := by
      intro b1 b2
      calc _ = (m3A b1 b2 : ℝ) * (∑ r : Fin 6, x (idx18 b1 r) * x (idx18 b2 r)) +
            (m3B b1 b2 : ℝ) * (∑ r1 : Fin 6, x (idx18 b1 r1) *
              ∑ r2 : Fin 6, (seidel r1 r2 : ℝ) * x (idx18 b2 r2)) := by
            simp_rw [Int.cast_add, Int.cast_mul, add_mul, Finset.sum_add_distrib,
              mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun r1 _ => by simp [ite_mul]; ring
            · refine Finset.sum_congr rfl fun r1 _ =>
                Finset.sum_congr rfl fun r2 _ => by ring
        _ = _ := by
            rw [← hpyth b1 b2, ← hdiff b1 b2]
            simp [m3Plus, m3Minus]; ring
    calc _ = ∑ b1 : Fin 3, ∑ b2 : Fin 3,
            (m3Plus b1 b2 * (∑ r : Fin 6, xp b1 r * xp b2 r) +
             m3Minus b1 b2 * (∑ r : Fin 6, xm b1 r * xm b2 r)) := by
          refine Finset.sum_congr rfl fun b1 _ => ?_
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b2 _ => ?_
          simp_rw [← Finset.mul_sum]; exact hblk b1 b2
      _ = _ := by
          simp_rw [Finset.sum_add_distrib]
          congr 1
          · have hs01 : m3Plus 1 0 = m3Plus 0 1 := by simp [m3Plus, m3A, m3B]
            have hs02 : m3Plus 2 0 = m3Plus 0 2 := by simp [m3Plus, m3A, m3B]
            have hs12 : m3Plus 2 1 = m3Plus 1 2 := by simp [m3Plus, m3A, m3B]
            simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_two, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ => by
              have hv2 : ![xp 0 r, xp 1 r, xp 2 r] 2 = xp 2 r := rfl
              change _ = xp 0 r * (m3Plus 0 0 * xp 0 r + m3Plus 0 1 * xp 1 r + m3Plus 0 2 * xp 2 r) +
                xp 1 r * (m3Plus 1 0 * xp 0 r + m3Plus 1 1 * xp 1 r + m3Plus 1 2 * xp 2 r) +
                xp 2 r * (m3Plus 2 0 * xp 0 r + m3Plus 2 1 * xp 1 r + m3Plus 2 2 * xp 2 r)
              rw [hs01, hs02, hs12]; ring
          · have hs01 : m3Minus 1 0 = m3Minus 0 1 := by simp [m3Minus, m3A, m3B]
            have hs02 : m3Minus 2 0 = m3Minus 0 2 := by simp [m3Minus, m3A, m3B]
            have hs12 : m3Minus 2 1 = m3Minus 1 2 := by simp [m3Minus, m3A, m3B]
            simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_two, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ => by
              change _ = xm 0 r * (m3Minus 0 0 * xm 0 r + m3Minus 0 1 * xm 1 r + m3Minus 0 2 * xm 2 r) +
                xm 1 r * (m3Minus 1 0 * xm 0 r + m3Minus 1 1 * xm 1 r + m3Minus 1 2 * xm 2 r) +
                xm 2 r * (m3Minus 2 0 * xm 0 r + m3Minus 2 1 * xm 1 r + m3Minus 2 2 * xm 2 r)
              rw [hs01, hs02, hs12]; ring
  set v := p18ᵀ *ᵥ ((g18.map Int.cast : Matrix (Fin 18) (Fin 18) ℝ) *ᵥ x)
  have hproj : 2 * dotProduct v v =
      ∑ r : Fin 6, (2 / cVal) *
        (dotProduct (m3Plus *ᵥ alVec) ![xp 0 r, xp 1 r, xp 2 r]) ^ 2 := by
    have hg18s : ∀ i j : Fin 18, (g18 i j : ℝ) = (g18 j i : ℝ) := fun i j => by
      have := congr_fun (congr_fun g0_transpose ⟨j.val, by omega⟩) ⟨i.val, by omega⟩
      simp only [transpose_apply, g0, i.isLt, j.isLt, ↓reduceDIte] at this
      exact_mod_cast this
    set L : Fin 3 → ℝ := m3Plus *ᵥ alVec
    set y : Fin 6 → ℝ := fun r => L 0 * x (idx18 0 r) + L 1 * x (idx18 1 r) + L 2 * x (idx18 2 r)
    set yp : Fin 6 → ℝ := fun r => L 0 * xp 0 r + L 1 * xp 1 r + L 2 * xp 2 r
    have hv : ∀ k : Fin 3, v k = cSqrt⁻¹ * ∑ r : Fin 6, uMat r k * y r := by
      intro k
      have hvk : v k = ∑ j : Fin 18,
          ((g18.map Int.cast : Matrix (Fin 18) (Fin 18) ℝ) * p18) j k * x j := by
        simp only [v, mulVec, dotProduct, transpose_apply, Matrix.mul_apply, Matrix.map_apply]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun i _ => by rw [hg18s i j]; ring
      rw [hvk, sum_fin18]
      simp_rw [g18_mul_p18]
      rw [Fin.sum_univ_three, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by simp only [y, L]; ring
    have huut : ∀ r1 r2 : Fin 6, (∑ k : Fin 3, uMat r1 k * uMat r2 k) =
        ((if r1 = r2 then (1 : ℝ) else 0) + rt5⁻¹ * (seidel r1 r2 : ℝ)) / 2 := by
      intro r1 r2
      have h := congr_fun (congr_fun uMat_mul_uMatT r1) r2
      simp only [Matrix.smul_apply, Matrix.mul_apply, transpose_apply, Matrix.add_apply,
        Matrix.one_apply, Matrix.map_apply, smul_eq_mul] at h
      have hr : rt5 ≠ 0 := ne_of_gt rt5_pos
      split_ifs with he
      · subst he
        have hd : (seidel r1 r1 : ℝ) = 0 := by fin_cases r1 <;> simp [seidel]
        simp only [↓reduceIte, mul_one, hd, add_zero] at h
        have h0 : rt5 * (2 * (∑ k : Fin 3, uMat r1 k * uMat r1 k) - 1) = 0 := by linarith
        have h1 : 2 * (∑ k : Fin 3, uMat r1 k * uMat r1 k) - 1 = 0 :=
          (mul_eq_zero.mp h0).resolve_left (ne_of_gt rt5_pos)
        simp only [hd, mul_zero, add_zero]; linarith
      · simp only [he, ↓reduceIte, mul_zero, zero_add] at h
        have h2 : (2 * rt5 : ℝ) ≠ 0 := ne_of_gt (mul_pos (by norm_num) rt5_pos)
        field_simp [h2]; linarith
    have hyp : (∑ k : Fin 3, (∑ r : Fin 6, uMat r k * y r) ^ 2) = ∑ r : Fin 6, yp r ^ 2 := by
      have hsy : ∀ r : Fin 6,
          yp r = (y r + rt5⁻¹ * ∑ r' : Fin 6, (seidel r r' : ℝ) * y r') / 2 := by
        intro r
        simp only [yp, xp, y, mul_add, Finset.sum_add_distrib]
        have : ∀ b : Fin 3, (∑ r' : Fin 6, (seidel r r' : ℝ) * (L b * x (idx18 b r'))) =
            L b * ∑ r' : Fin 6, (seidel r r' : ℝ) * x (idx18 b r') := fun b => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r' _ => by ring
        rw [this 0, this 1, this 2]; ring
      have hst : ∀ r1 r2 : Fin 6, (seidel r1 r2 : ℝ) = (seidel r2 r1 : ℝ) := fun r1 r2 => by
        exact_mod_cast congr_fun (congr_fun seidel_transpose r2) r1
      have hss : (∑ r : Fin 6, (∑ r' : Fin 6, (seidel r r' : ℝ) * y r') ^ 2) =
          5 * ∑ r : Fin 6, y r ^ 2 := by
        have hsq : ∀ r1 r2 : Fin 6, (∑ r : Fin 6, (seidel r1 r : ℝ) * (seidel r r2 : ℝ)) =
            if r1 = r2 then 5 else 0 := fun r1 r2 => by
          have := congr_fun (congr_fun seidel_sq r1) r2
          simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at this
          have h' : (∑ r : Fin 6, (seidel r1 r : ℝ) * (seidel r r2 : ℝ)) =
              5 * if r1 = r2 then 1 else 0 := by exact_mod_cast this
          rw [h']; split_ifs <;> norm_num
        calc _ = ∑ r1 : Fin 6, ∑ r2 : Fin 6, y r1 * y r2 *
              (∑ r : Fin 6, (seidel r1 r : ℝ) * (seidel r r2 : ℝ)) := by
              simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r1 _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r2 _ =>
                Finset.sum_congr rfl fun r _ => by rw [hst r r1]; ring
          _ = _ := by
            simp_rw [hsq, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      have hlhs : (∑ k : Fin 3, (∑ r : Fin 6, uMat r k * y r) ^ 2) =
          (1 / 2 : ℝ) * (∑ r : Fin 6, y r ^ 2) + (1 / 2 : ℝ) * rt5⁻¹ *
            (∑ r1 : Fin 6, y r1 * ∑ r2 : Fin 6, (seidel r1 r2 : ℝ) * y r2) := by
        calc _ = ∑ r1 : Fin 6, ∑ r2 : Fin 6, y r1 * y r2 *
              (∑ k : Fin 3, uMat r1 k * uMat r2 k) := by
              simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r1 _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r2 _ =>
                Finset.sum_congr rfl fun k _ => by ring
          _ = _ := by
              simp_rw [huut]
              have : ∀ r1 : Fin 6,
                  (∑ r2 : Fin 6, y r1 * y r2 * (((if r1 = r2 then 1 else 0) +
                    rt5⁻¹ * (seidel r1 r2 : ℝ)) / 2)) =
                  (1 / 2 : ℝ) * y r1 ^ 2 +
                  (1 / 2 : ℝ) * rt5⁻¹ * (y r1 * ∑ r2 : Fin 6, (seidel r1 r2 : ℝ) * y r2) := by
                intro r1
                calc _ = (∑ r2 : Fin 6, if r1 = r2 then (1 / 2 : ℝ) * (y r1 * y r2) else 0) +
                      (1 / 2 : ℝ) * rt5⁻¹ * (y r1 * ∑ r2 : Fin 6, (seidel r1 r2 : ℝ) * y r2) := by
                      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                      refine Finset.sum_congr rfl fun r2 _ => by split_ifs <;> ring
                  _ = _ := by simp [sq]
              simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hrhs : (∑ r : Fin 6, yp r ^ 2) =
          (1 / 4 : ℝ) * (∑ r : Fin 6, y r ^ 2) + (1 / 2 : ℝ) * rt5⁻¹ *
            (∑ r1 : Fin 6, y r1 * ∑ r2 : Fin 6, (seidel r1 r2 : ℝ) * y r2) +
          (1 / 4 : ℝ) * rt5⁻¹ ^ 2 *
            (∑ r : Fin 6, (∑ r2 : Fin 6, (seidel r r2 : ℝ) * y r2) ^ 2) := by
        have : ∀ r : Fin 6, yp r ^ 2 = (1 / 4 : ℝ) * y r ^ 2 +
            (1 / 2 : ℝ) * rt5⁻¹ * (y r * ∑ r2 : Fin 6, (seidel r r2 : ℝ) * y r2) +
            (1 / 4 : ℝ) * rt5⁻¹ ^ 2 * (∑ r2 : Fin 6, (seidel r r2 : ℝ) * y r2) ^ 2 :=
          fun r => by rw [hsy r]; ring
        simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hlhs, hrhs, hss]
      linear_combination -(1 / 4 : ℝ) * (∑ r : Fin 6, y r ^ 2) * hr5i
    have hvv : dotProduct v v = cVal⁻¹ * ∑ r : Fin 6, yp r ^ 2 := by
      calc dotProduct v v = cSqrt⁻¹ ^ 2 * ∑ k : Fin 3, (∑ r : Fin 6, uMat r k * y r) ^ 2 := by
            simp only [dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by rw [hv k]; ring
        _ = cVal⁻¹ * ∑ r : Fin 6, yp r ^ 2 := by rw [inv_pow, cSqrt_sq, hyp]
    rw [hvv, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by
      simp [yp, L, dotProduct, Fin.sum_univ_three, div_eq_mul_inv]
  have hnorm : (∑ i : Fin 18, x i ^ 2) =
      (∑ r : Fin 6, (xp 0 r ^ 2 + xp 1 r ^ 2 + xp 2 r ^ 2)) +
      (∑ r : Fin 6, (xm 0 r ^ 2 + xm 1 r ^ 2 + xm 2 r ^ 2)) := by
    rw [sum_fin18, Fin.sum_univ_three]
    simp_rw [sq, ← hpyth 0 0, ← hpyth 1 1, ← hpyth 2 2, Finset.sum_add_distrib]
    ring
  change (1 / 200 : ℝ) * (∑ i : Fin 18, x i ^ 2) ≤ 2 * dotProduct v v - _
  rw [hproj, hquad, hnorm, sub_add_eq_sub_sub, ← Finset.sum_sub_distrib, sub_eq_add_neg,
    ← Finset.sum_neg_distrib, mul_add, Finset.mul_sum, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun r _ => hp_pos_def (xp 0 r) (xp 1 r) (xp 2 r))
    (Finset.sum_le_sum fun r _ => ?_)
  have hmq : -dotProduct ![xm 0 r, xm 1 r, xm 2 r] (m3Minus *ᵥ ![xm 0 r, xm 1 r, xm 2 r]) =
      2 * rt5 * xm 0 r ^ 2 - 2 * rt5 * xm 0 r * xm 1 r + 2 * xm 1 r ^ 2 +
      2 * (1 - rt5) * xm 1 r * xm 2 r + (4 - rt5) * xm 2 r ^ 2 := by
    simp [dotProduct, mulVec, m3Minus, m3A, m3B, Fin.sum_univ_three]; ring
  rw [hmq]; exact hm_pos_def (xm 0 r) (xm 1 r) (xm 2 r)

private def j6Mat : Matrix (Fin 6) (Fin 6) ℤ := !![
  1, 0, 0, 0, 0, 0;
  0, 1, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 1;
  0, 0, 0, 0, 1, 0;
  0, 0, 0, 1, 0, 0;
  0, 0, 1, 0, 0, 0]

private lemma j6_det_neg_one :
    (uMatᵀ * (j6Mat.map Int.cast : Matrix (Fin 6) (Fin 6) ℝ) * uMat).det = -1 := by
  set RJ : Matrix (Fin 3) (Fin 3) ℝ := !![
    (1 - phi) / 2,       phi / 2, -(1 : ℝ) / 2;
          phi / 2,   (1 : ℝ) / 2, (phi - 1) / 2;
     -(1 : ℝ) / 2, (phi - 1) / 2,       phi / 2]
  have hRJ : (j6Mat.map Int.cast : Matrix (Fin 6) (Fin 6) ℝ) * uRaw = uRaw * RJ := by
    have hp := phi_sq
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [j6Mat, uRaw, RJ, Matrix.mul_apply, Fin.sum_univ_succ] <;> linarith
  have hdet : RJ.det =
      ((1 - phi) / 2) * ((1 / 2) * (phi / 2) - ((phi - 1) / 2) * ((phi - 1) / 2)) -
      (phi / 2) * ((phi / 2) * (phi / 2) - ((phi - 1) / 2) * (-1 / 2)) +
      (-1 / 2) * ((phi / 2) * ((phi - 1) / 2) - (1 / 2) * (-1 / 2)) := by
    rw [det_fin_three]; simp [RJ]; ring
  rw [r3_explicit j6Mat RJ hRJ, hdet]
  linear_combination -(3 / 4 : ℝ) * phi_sq

private lemma unit_col_of_orth (X : Matrix (Fin 6) (Fin 6) ℤ) (hX : Xᵀ * X = 1) (j : Fin 6) :
    ∃ (i : Fin 6) (s : ℤ), (s = 1 ∨ s = -1) ∧ ∀ k : Fin 6, X k j = if k = i then s else 0 := by
  have hjj := congr_fun (congr_fun hX j) j
  simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply, ↓reduceIte, ← sq] at hjj
  have hex : ∃ i : Fin 6, X i j ^ 2 = 1 := by
    by_contra hall; push Not at hall
    have h0 : ∀ i : Fin 6, X i j ^ 2 = 0 := by
      intro i
      have hnn : 0 ≤ X i j ^ 2 := sq_nonneg _
      have hle : X i j ^ 2 ≤ 1 := by
        have := Finset.single_le_sum (f := fun k : Fin 6 => X k j ^ 2)
          (fun k _ => sq_nonneg _) (Finset.mem_univ i)
        linarith
      have hne := hall i; omega
    simp [h0] at hjj
  rcases hex with ⟨i, hi⟩
  have hrest : ∀ k : Fin 6, k ≠ i → X k j = 0 := by
    intro k hki
    have hsum : X i j ^ 2 + X k j ^ 2 ≤ 1 := by
      have := Finset.add_le_sum (f := fun m : Fin 6 => X m j ^ 2)
        (fun m _ => sq_nonneg _) (Finset.mem_univ i) (Finset.mem_univ k) hki.symm
      linarith
    have hnn : 0 ≤ X k j ^ 2 := sq_nonneg _
    exact sq_eq_zero_iff.mp (by omega)
  refine ⟨i, X i j, sq_eq_one_iff.mp hi, fun k => ?_⟩
  by_cases hki : k = i
  · subst hki; simp
  · simp [hki, hrest k hki]

private lemma signed_seidel_aut (X : Matrix (Fin 6) (Fin 6) ℤ)
    (hX : Xᵀ * X = 1) (hS : Xᵀ * seidel * X = seidel)
    (hdet : (uMatᵀ * (X.map Int.cast : Matrix (Fin 6) (Fin 6) ℝ) * uMat).det = 1) :
    ∃ g : alternatingGroup (Fin 5), X = rho6 g := by
  have hXcomm : X * seidel = seidel * X := by
    calc X * seidel = X * (Xᵀ * seidel * X) := by rw [hS]
      _ = (X * Xᵀ) * seidel * X := by simp [Matrix.mul_assoc]
      _ = seidel * X := by rw [mul_eq_one_comm.mp hX, one_mul]
  have hcol0 : ∃ g0 : alternatingGroup (Fin 5), ∀ k : Fin 6,
      (rho6 g0⁻¹ * X) k 0 = if k = 0 then 1 else 0 := by
    rcases unit_col_of_orth X hX 0 with ⟨i0, s0, hs0, h0⟩
    have hpos : ∀ i : Fin 6, ∃ g : alternatingGroup (Fin 5),
        ∀ k : Fin 6, rho6 g k 0 = if k = i then 1 else 0 := by
      intro i
      fin_cases i
      · exact ⟨1, fun k => by rw [rho6_one]; fin_cases k <;> rfl⟩
      · exact ⟨gB, fun k => by rw [rho6_gB]; fin_cases k <;> rfl⟩
      · exact ⟨gB * gA * gB, fun k => by
          simp only [rho6_mul, rho6_gA, rho6_gB]; fin_cases k <;> rfl⟩
      · exact ⟨gA * gA * gA * gB, fun k => by
          simp only [rho6_mul, rho6_gA, rho6_gB]; fin_cases k <;> rfl⟩
      · exact ⟨gA * gA * gB, fun k => by
          simp only [rho6_mul, rho6_gA, rho6_gB]; fin_cases k <;> rfl⟩
      · exact ⟨gA * gB, fun k => by
          simp only [rho6_mul, rho6_gA, rho6_gB]; fin_cases k <;> rfl⟩
    set gFlip : alternatingGroup (Fin 5) := gB * gA * gA * gA * gB * gA * gA * gB
    have hflip : ∀ k : Fin 6, rho6 gFlip k 0 = if k = 0 then -1 else 0 := by
      intro k; simp only [gFlip, rho6_mul, rho6_gA, rho6_gB]; fin_cases k <;> rfl
    rcases hpos i0 with ⟨gp, hgp⟩
    have hinvT : ∀ g : alternatingGroup (Fin 5), rho6 g⁻¹ = (rho6 g)ᵀ := fun g => by
      have h1 : (rho6 g)ᵀ * rho6 g = 1 := (rho6_orth_and_seidel g).1
      have h2 : rho6 g⁻¹ * rho6 g = 1 := by rw [← rho6_mul, inv_mul_cancel, rho6_one]
      calc rho6 g⁻¹ = rho6 g⁻¹ * (rho6 g * (rho6 g)ᵀ) := by
            rw [mul_eq_one_comm.mp h1, mul_one]
        _ = (rho6 g⁻¹ * rho6 g) * (rho6 g)ᵀ := by simp [Matrix.mul_assoc]
        _ = (rho6 g)ᵀ := by rw [h2, one_mul]
    rcases hs0 with rfl | rfl
    · refine ⟨gp, fun k => ?_⟩
      have hcol : ∀ m, X m 0 = rho6 gp m 0 := fun m => by rw [h0 m, hgp m]
      rw [hinvT, Matrix.mul_apply]; simp_rw [transpose_apply, hcol]
      have := congr_fun (congr_fun (rho6_orth_and_seidel gp).1 k) 0
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    · refine ⟨gp * gFlip, fun k => ?_⟩
      have hcol : ∀ m, X m 0 = rho6 (gp * gFlip) m 0 := by
        intro m; rw [rho6_mul, Matrix.mul_apply]
        simp_rw [hflip, mul_ite, mul_neg_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          if_true, hgp m, h0 m]
        split_ifs <;> rfl
      rw [hinvT, Matrix.mul_apply]; simp_rw [transpose_apply, hcol]
      have := congr_fun (congr_fun (rho6_orth_and_seidel (gp * gFlip)).1 k) 0
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
  rcases hcol0 with ⟨g0, hg0⟩
  set X1 := rho6 g0⁻¹ * X
  have hX1 : X1ᵀ * X1 = 1 := by
    calc (rho6 g0⁻¹ * X)ᵀ * (rho6 g0⁻¹ * X)
        = Xᵀ * ((rho6 g0⁻¹)ᵀ * rho6 g0⁻¹) * X := by simp [transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [(rho6_orth_and_seidel _).1, mul_one, hX]
  have hS1 : X1ᵀ * seidel * X1 = seidel := by
    calc (rho6 g0⁻¹ * X)ᵀ * seidel * (rho6 g0⁻¹ * X)
        = Xᵀ * ((rho6 g0⁻¹)ᵀ * seidel * rho6 g0⁻¹) * X := by
          simp [transpose_mul, Matrix.mul_assoc]
      _ = seidel := by rw [(rho6_orth_and_seidel _).2, hS]
  have hcol1 : ∃ g1 : alternatingGroup (Fin 5),
      (∀ k : Fin 6, (rho6 g1 * X1) k 0 = if k = 0 then 1 else 0) ∧
      (∀ k : Fin 6, (rho6 g1 * X1) k 1 = if k = 1 then 1 else 0) := by
    rcases unit_col_of_orth X1 hX1 1 with ⟨i1, s1, hs1, h1⟩
    have hi10 : i1 ≠ 0 := by
      intro e; subst e
      have := congr_fun (congr_fun hX1 0) 1
      simp [Matrix.mul_apply, hg0, h1] at this
      rcases hs1 with rfl | rfl <;> omega
    have hs1_one : s1 = 1 := by
      have := congr_fun (congr_fun hS1 0) 1
      simp only [Matrix.mul_apply, transpose_apply, hg0, h1, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero] at this
      have hsi : seidel 0 i1 = 1 := by fin_cases i1 <;> simp_all [seidel]
      rw [hsi, show seidel 0 1 = 1 from rfl] at this; linarith
    subst hs1_one
    have hAm : ∀ m : ℕ, rho6 (gA ^ m) = a6Mat ^ m := by
      intro m; induction m with
      | zero => simp [rho6_one]
      | succ m ihm => rw [pow_succ, rho6_mul, ihm, rho6_gA, pow_succ]
    have hpow : ∃ m : ℕ, ∀ k : Fin 6,
        (rho6 (gA ^ m) * X1) k 0 = (if k = 0 then 1 else 0) ∧
        (rho6 (gA ^ m) * X1) k 1 = (if k = 1 then 1 else 0) := by
      have hstep : ∀ (M : Matrix (Fin 6) (Fin 6) ℤ) (i : Fin 6),
          M 0 0 = 1 → (∀ k : Fin 6, k ≠ 0 → M k 0 = 0) →
          M 1 i = 1 → (∀ k : Fin 6, k ≠ 1 → M k i = 0) →
          (∀ k, X1 k 1 = if k = i then 1 else 0) →
          ∀ k : Fin 6, (M * X1) k 0 = (if k = 0 then 1 else 0) ∧
            (M * X1) k 1 = (if k = 1 then 1 else 0) := by
        intro M i hm00 hm0 hm1i hm1 hxi k
        refine ⟨?_, ?_⟩
        · simp only [Matrix.mul_apply, hg0, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          by_cases hk : k = 0
          · subst hk; simp [hm00]
          · simp [hk, hm0 k hk]
        · simp only [Matrix.mul_apply, hxi, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          by_cases hk : k = 1
          · subst hk; simp [hm1i]
          · simp [hk, hm1 k hk]
      have hA2 : a6Mat ^ 2 = !![1,0,0,0,0,0; 0,0,0,1,0,0; 0,0,0,0,1,0;
        0,0,0,0,0,1; 0,1,0,0,0,0; 0,0,1,0,0,0] := by ext a b; fin_cases a <;> fin_cases b <;> rfl
      have hA3 : a6Mat ^ 3 = !![1,0,0,0,0,0; 0,0,0,0,1,0; 0,0,0,0,0,1;
        0,1,0,0,0,0; 0,0,1,0,0,0; 0,0,0,1,0,0] := by
        change a6Mat ^ 2 * a6Mat = _; rw [hA2]; ext a b; fin_cases a <;> fin_cases b <;> rfl
      have hA4 : a6Mat ^ 4 = !![1,0,0,0,0,0; 0,0,0,0,0,1; 0,1,0,0,0,0;
        0,0,1,0,0,0; 0,0,0,1,0,0; 0,0,0,0,1,0] := by
        change a6Mat ^ 3 * a6Mat = _; rw [hA3]; ext a b; fin_cases a <;> fin_cases b <;> rfl
      fin_cases i1
      · exact absurd rfl hi10
      · exact ⟨0, fun k => by rw [pow_zero, rho6_one, Matrix.one_mul]; exact ⟨hg0 k, h1 k⟩⟩
      · refine ⟨1, fun k => ?_⟩
        rw [hAm 1, pow_one]
        exact hstep a6Mat 2 rfl (fun a ha => by fin_cases a <;> first | exact absurd rfl ha | rfl)
          rfl (fun a ha => by fin_cases a <;> first | exact absurd rfl ha | rfl) h1 k
      · refine ⟨2, fun k => ?_⟩
        rw [hAm 2]
        exact hstep _ 3 (by rw [hA2]; rfl)
          (fun a ha => by rw [hA2]; fin_cases a <;> first | exact absurd rfl ha | rfl)
          (by rw [hA2]; rfl)
          (fun a ha => by rw [hA2]; fin_cases a <;> first | exact absurd rfl ha | rfl) h1 k
      · refine ⟨3, fun k => ?_⟩
        rw [hAm 3]
        exact hstep _ 4 (by rw [hA3]; rfl)
          (fun a ha => by rw [hA3]; fin_cases a <;> first | exact absurd rfl ha | rfl)
          (by rw [hA3]; rfl)
          (fun a ha => by rw [hA3]; fin_cases a <;> first | exact absurd rfl ha | rfl) h1 k
      · refine ⟨4, fun k => ?_⟩
        rw [hAm 4]
        exact hstep _ 5 (by rw [hA4]; rfl)
          (fun a ha => by rw [hA4]; fin_cases a <;> first | exact absurd rfl ha | rfl)
          (by rw [hA4]; rfl)
          (fun a ha => by rw [hA4]; fin_cases a <;> first | exact absurd rfl ha | rfl) h1 k
    rcases hpow with ⟨m, hm⟩
    exact ⟨gA ^ m, fun k => (hm k).1, fun k => (hm k).2⟩
  rcases hcol1 with ⟨g1, hc0, hc1⟩
  set X2 := rho6 g1 * X1
  have hX2 : X2ᵀ * X2 = 1 := by
    calc (rho6 g1 * X1)ᵀ * (rho6 g1 * X1)
        = X1ᵀ * ((rho6 g1)ᵀ * rho6 g1) * X1 := by simp [transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [(rho6_orth_and_seidel _).1, mul_one, hX1]
  have hS2 : X2ᵀ * seidel * X2 = seidel := by
    calc (rho6 g1 * X1)ᵀ * seidel * (rho6 g1 * X1)
        = X1ᵀ * ((rho6 g1)ᵀ * seidel * rho6 g1) * X1 := by simp [transpose_mul, Matrix.mul_assoc]
      _ = seidel := by rw [(rho6_orth_and_seidel _).2, hS1]
  have hrem : ∀ j : Fin 6, j ≠ 0 → j ≠ 1 →
      ∃ i : Fin 6, i ≠ 0 ∧ i ≠ 1 ∧ seidel 1 i = seidel 1 j ∧
        ∀ k : Fin 6, X2 k j = if k = i then 1 else 0 := by
    intro j hj0 hj1
    rcases unit_col_of_orth X2 hX2 j with ⟨i, s, hs, hij⟩
    have hi0 : i ≠ 0 := by
      intro e; subst e
      have := congr_fun (congr_fun hX2 0) j
      simp [Matrix.mul_apply, hc0, hij, hj0.symm] at this
      rcases hs with rfl | rfl <;> omega
    have hi1 : i ≠ 1 := by
      intro e; subst e
      have := congr_fun (congr_fun hX2 1) j
      simp [Matrix.mul_apply, hc1, hij, hj1.symm] at this
      rcases hs with rfl | rfl <;> omega
    have hs_one : s = 1 := by
      have := congr_fun (congr_fun hS2 0) j
      simp only [Matrix.mul_apply, transpose_apply, hc0, hij, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero] at this
      have h1' : seidel 0 i = 1 := by fin_cases i <;> simp_all [seidel]
      have h2' : seidel 0 j = 1 := by fin_cases j <;> simp_all [seidel]
      rw [h1', h2'] at this; linarith
    subst hs_one
    have h1ij : seidel 1 i = seidel 1 j := by
      have := congr_fun (congr_fun hS2 1) j
      simpa [Matrix.mul_apply, hc1, hij] using this
    exact ⟨i, hi0, hi1, h1ij, hij⟩
  rcases hrem 2 (by omega) (by omega) with ⟨i2, hi20, hi21, hs12, hc2⟩
  rcases hrem 3 (by omega) (by omega) with ⟨i3, hi30, hi31, hs13, hc3⟩
  rcases hrem 4 (by omega) (by omega) with ⟨i4, hi40, hi41, hs14, hc4⟩
  rcases hrem 5 (by omega) (by omega) with ⟨i5, hi50, hi51, hs15, hc5⟩
  have hpair : ∀ (a b ia ib : Fin 6), a ≠ b →
      (∀ k, X2 k a = if k = ia then 1 else 0) →
      (∀ k, X2 k b = if k = ib then 1 else 0) →
      ia ≠ ib ∧ seidel ia ib = seidel a b := by
    intro a b ia ib hab ha hb
    refine ⟨fun e => ?_, ?_⟩
    · subst e
      have := congr_fun (congr_fun hX2 a) b
      simp [Matrix.mul_apply, ha, hb, hab] at this
    · have := congr_fun (congr_fun hS2 a) b
      simpa [Matrix.mul_apply, ha, hb] using this
  have hcl_pos : ∀ i : Fin 6, i ≠ 0 → i ≠ 1 → seidel 1 i = 1 → i = 2 ∨ i = 5 := by
    intro i h0 h1 hs; fin_cases i
    · exact absurd rfl h0
    · exact absurd rfl h1
    · exact Or.inl rfl
    · exfalso; revert hs; simp [seidel]
    · exfalso; revert hs; simp [seidel]
    · exact Or.inr rfl
  have hcl_neg : ∀ i : Fin 6, i ≠ 0 → i ≠ 1 → seidel 1 i = -1 → i = 3 ∨ i = 4 := by
    intro i h0 h1 hs; fin_cases i
    · exact absurd rfl h0
    · exact absurd rfl h1
    · exfalso; revert hs; simp [seidel]
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso; revert hs; simp [seidel]
  have hi2 : i2 = 2 ∨ i2 = 5 := hcl_pos i2 hi20 hi21 hs12
  have hi5 : i5 = 2 ∨ i5 = 5 := hcl_pos i5 hi50 hi51 hs15
  have hi3 : i3 = 3 ∨ i3 = 4 := hcl_neg i3 hi30 hi31 hs13
  have hi4 : i4 = 3 ∨ i4 = 4 := hcl_neg i4 hi40 hi41 hs14
  rcases hpair 2 5 i2 i5 (by omega) hc2 hc5 with ⟨hne25, _⟩
  rcases hpair 3 4 i3 i4 (by omega) hc3 hc4 with ⟨hne34, _⟩
  rcases hpair 2 3 i2 i3 (by omega) hc2 hc3 with ⟨_, hs23⟩
  have hX2_alt : X2 = 1 ∨ X2 = j6Mat := by
    rcases hi2 with rfl | rfl
    · have hi5' : i5 = 5 := hi5.resolve_left (fun e => hne25 e.symm)
      subst hi5'
      have hi3' : i3 = 3 := hi3.resolve_right (fun e => by
        subst e; exact (by norm_num : (-1 : ℤ) ≠ 1) hs23)
      subst hi3'
      have hi4' : i4 = 4 := hi4.resolve_left (fun e => hne34 e.symm)
      subst hi4'
      left; ext k j; fin_cases j
      · change X2 k 0 = (1 : Matrix (Fin 6) (Fin 6) ℤ) k 0; rw [hc0 k]; fin_cases k <;> rfl
      · change X2 k 1 = (1 : Matrix (Fin 6) (Fin 6) ℤ) k 1; rw [hc1 k]; fin_cases k <;> rfl
      · change X2 k 2 = (1 : Matrix (Fin 6) (Fin 6) ℤ) k 2; rw [hc2 k]; fin_cases k <;> rfl
      · change X2 k 3 = (1 : Matrix (Fin 6) (Fin 6) ℤ) k 3; rw [hc3 k]; fin_cases k <;> rfl
      · change X2 k 4 = (1 : Matrix (Fin 6) (Fin 6) ℤ) k 4; rw [hc4 k]; fin_cases k <;> rfl
      · change X2 k 5 = (1 : Matrix (Fin 6) (Fin 6) ℤ) k 5; rw [hc5 k]; fin_cases k <;> rfl
    · have hi5' : i5 = 2 := hi5.resolve_right (fun e => hne25 e.symm)
      subst hi5'
      have hi3' : i3 = 4 := hi3.resolve_left (fun e => by
        subst e; exact (by norm_num : (-1 : ℤ) ≠ 1) hs23)
      subst hi3'
      have hi4' : i4 = 3 := hi4.resolve_right (fun e => hne34 e.symm)
      subst hi4'
      right; ext k j; fin_cases j
      · change X2 k 0 = j6Mat k 0; rw [hc0 k]; fin_cases k <;> rfl
      · change X2 k 1 = j6Mat k 1; rw [hc1 k]; fin_cases k <;> rfl
      · change X2 k 2 = j6Mat k 2; rw [hc2 k]; fin_cases k <;> rfl
      · change X2 k 3 = j6Mat k 3; rw [hc3 k]; fin_cases k <;> rfl
      · change X2 k 4 = j6Mat k 4; rw [hc4 k]; fin_cases k <;> rfl
      · change X2 k 5 = j6Mat k 5; rw [hc5 k]; fin_cases k <;> rfl
  set g := g0 * g1⁻¹
  have hX2_eq : X2 = rho6 g⁻¹ * X := by simp [X2, X1, g, rho6_mul, Matrix.mul_assoc]
  have hdet2 : (uMatᵀ * (X2.map Int.cast : Matrix (Fin 6) (Fin 6) ℝ) * uMat).det = 1 := by
    rw [hX2_eq, map_int_mul]
    have hmul : uMatᵀ * (((rho6 g⁻¹).map Int.cast : Matrix (Fin 6) (Fin 6) ℝ) *
          (X.map Int.cast : Matrix (Fin 6) (Fin 6) ℝ)) * uMat =
        rho3 g⁻¹ * (uMatᵀ * (X.map Int.cast : Matrix (Fin 6) (Fin 6) ℝ) * uMat) := by
      calc uMatᵀ * (((rho6 g⁻¹).map Int.cast : Matrix (Fin 6) (Fin 6) ℝ) *
              (X.map Int.cast : Matrix (Fin 6) (Fin 6) ℝ)) * uMat
          = uMatᵀ * ((rho6 g⁻¹).map Int.cast : Matrix (Fin 6) (Fin 6) ℝ) *
              ((X.map Int.cast : Matrix (Fin 6) (Fin 6) ℝ) * uMat) := by
            simp only [Matrix.mul_assoc]
        _ = uMatᵀ * ((rho6 g⁻¹).map Int.cast : Matrix (Fin 6) (Fin 6) ℝ) *
              (uMat * (uMatᵀ * (X.map Int.cast : Matrix (Fin 6) (Fin 6) ℝ) * uMat)) := by
            rw [x6_mul_uMat X hXcomm]
        _ = rho3 g⁻¹ * (uMatᵀ * (X.map Int.cast : Matrix (Fin 6) (Fin 6) ℝ) * uMat) := by
            unfold rho3; simp only [Matrix.mul_assoc]
    rw [hmul, det_mul, rho3_det, one_mul, hdet]
  rcases hX2_alt with h1' | hj'
  · refine ⟨g, ?_⟩
    calc X = rho6 g * (rho6 g⁻¹ * X) := by
          rw [← Matrix.mul_assoc, ← rho6_mul, mul_inv_cancel, rho6_one, Matrix.one_mul]
      _ = rho6 g := by rw [← hX2_eq, h1', Matrix.mul_one]
  · exfalso; rw [hj', j6_det_neg_one] at hdet2; norm_num at hdet2

private lemma rotationImage_sub_range :
    rotationImage pFrame ⊆ Set.range (fun g => (rhoHom g : Matrix (Fin 3) (Fin 3) ℝ)) := by
  rintro R ⟨hdetR, A, hAgram, hAP⟩
  set Q5 : Matrix (Fin 22) (Fin 22) ℤ := tInv5 * (A : Matrix (Fin 22) (Fin 22) ℤ) * tMat
  set Q : Matrix (Fin 22) (Fin 22) ℚ := fun i j => (Q5 i j : ℚ) / 5
  set Q5i : Matrix (Fin 22) (Fin 22) ℤ :=
    tInv5 * ((A⁻¹ : (Matrix (Fin 22) (Fin 22) ℤ)ˣ) : Matrix (Fin 22) (Fin 22) ℤ) * tMat
  set Qi : Matrix (Fin 22) (Fin 22) ℚ := fun i j => (Q5i i j : ℚ) / 5
  have hQ5_mul : Q5 * Q5i = (25 : ℤ) • 1 := by
    calc tInv5 * (A : Matrix (Fin 22) (Fin 22) ℤ) * tMat *
          (tInv5 * (↑A⁻¹ : Matrix (Fin 22) (Fin 22) ℤ) * tMat)
        = tInv5 * (A : Matrix (Fin 22) (Fin 22) ℤ) * (tMat * tInv5) *
          (↑A⁻¹ : Matrix (Fin 22) (Fin 22) ℤ) * tMat := by simp [Matrix.mul_assoc]
      _ = (5 : ℤ) • (tInv5 * ((A : Matrix (Fin 22) (Fin 22) ℤ) * ↑A⁻¹) * tMat) := by
          rw [tMat_mul_tInv5]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
            Matrix.mul_assoc]
      _ = (25 : ℤ) • 1 := by
          rw [Units.mul_inv, Matrix.mul_one, tInv5_mul_tMat, smul_smul]; norm_num
  have hQQi : Q * Qi = 1 := by
    ext i j
    have := congr_fun (congr_fun hQ5_mul i) j
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Q, Qi] at this ⊢
    have hq : (∑ k : Fin 22, (Q5 i k : ℚ) * (Q5i k j : ℚ)) =
        25 * if i = j then 1 else 0 := by exact_mod_cast this
    calc (∑ k : Fin 22, (Q5 i k : ℚ) / 5 * ((Q5i k j : ℚ) / 5))
        = (∑ k : Fin 22, (Q5 i k : ℚ) * (Q5i k j : ℚ)) / 25 := by
          simp_rw [div_eq_mul_inv, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = _ := by rw [hq]; ring
  have hQiQ : Qi * Q = 1 := mul_eq_one_comm.mp hQQi
  have hQ5g0 : Q5ᵀ * g0 * Q5 = (25 : ℤ) • g0 := by
    have h1 : tMat * tInv5 = (5 : ℤ) • 1 := tMat_mul_tInv5
    have h2 : tInv5ᵀ * tMatᵀ = (5 : ℤ) • 1 := by
      rw [← transpose_mul, h1, transpose_smul, transpose_one]
    have h3 : tInv5ᵀ * g0 * tInv5 = (25 : ℤ) • gram := by
      calc tInv5ᵀ * g0 * tInv5 = (tInv5ᵀ * tMatᵀ) * gram * (tMat * tInv5) := by
            rw [← tMat_gram_tMat]; simp [Matrix.mul_assoc]
        _ = (25 : ℤ) • gram := by
            rw [h1, h2]; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
              Matrix.mul_one, smul_smul]; norm_num
    calc Q5ᵀ * g0 * Q5
        = tMatᵀ * (A : Matrix (Fin 22) (Fin 22) ℤ)ᵀ * (tInv5ᵀ * g0 * tInv5) *
          (A : Matrix (Fin 22) (Fin 22) ℤ) * tMat := by simp [Q5, transpose_mul, Matrix.mul_assoc]
      _ = (25 : ℤ) • (tMatᵀ * ((A : Matrix (Fin 22) (Fin 22) ℤ)ᵀ * gram * A) * tMat) := by
          rw [h3]; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      _ = (25 : ℤ) • g0 := by rw [hAgram, tMat_gram_tMat]
  have hQg0 : (Q.map Rat.cast : Matrix (Fin 22) (Fin 22) ℝ)ᵀ * g0.map Int.cast *
      Q.map Rat.cast = g0.map Int.cast := by
    ext i j
    have h := congr_fun (congr_fun hQ5g0 i) j
    simp only [Matrix.mul_apply, transpose_apply, Matrix.map_apply, Matrix.smul_apply,
      smul_eq_mul] at h ⊢
    have hr : (∑ k : Fin 22, (∑ a : Fin 22, (Q5 a i : ℝ) * (g0 a k : ℝ)) * (Q5 k j : ℝ)) =
        25 * (g0 i j : ℝ) := by exact_mod_cast h
    have hqc : ∀ a b : Fin 22, (Q a b : ℝ) = (Q5 a b : ℝ) / 5 := fun a b => by simp [Q]
    simp_rw [hqc]
    calc (∑ k : Fin 22, (∑ a : Fin 22, (Q5 a i : ℝ) / 5 * (g0 a k : ℝ)) * ((Q5 k j : ℝ) / 5))
        = (∑ k : Fin 22, (∑ a : Fin 22, (Q5 a i : ℝ) * (g0 a k : ℝ)) * (Q5 k j : ℝ)) / 25 := by
          simp_rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ =>
            Finset.sum_congr rfl fun a _ => by ring
      _ = (g0 i j : ℝ) := by rw [hr]; ring
  have hQP0 : (Q.map Rat.cast : Matrix (Fin 22) (Fin 22) ℝ) * p0 = p0 * R := by
    have h5 : (Q5.map Int.cast : Matrix (Fin 22) (Fin 22) ℝ) * p0 = (5 : ℝ) • (p0 * R) := by
      calc (Q5.map Int.cast : Matrix (Fin 22) (Fin 22) ℝ) * p0
          = (tInv5.map Int.cast) * ((A : Matrix (Fin 22) (Fin 22) ℤ).map Int.cast * pFrame) := by
            simp [Q5, pFrame, map_int_mul, Matrix.mul_assoc]
        _ = ((tInv5 * tMat).map Int.cast) * p0 * R := by
            rw [hAP]; simp [pFrame, map_int_mul, Matrix.mul_assoc]
        _ = (5 : ℝ) • (p0 * R) := by
            rw [tInv5_mul_tMat]
            have : (((5 : ℤ) • (1 : Matrix (Fin 22) (Fin 22) ℤ)).map Int.cast :
                Matrix (Fin 22) (Fin 22) ℝ) = (5 : ℝ) • (1 : Matrix (Fin 22) (Fin 22) ℝ) := by
              ext i j; simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
                smul_eq_mul]; split_ifs <;> norm_num
            rw [this]; simp [Matrix.smul_mul]
    ext i k
    have := congr_fun (congr_fun h5 i) k
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at this ⊢
    have hqcast : ∀ j : Fin 22, (Q i j : ℝ) = (Q5 i j : ℝ) / 5 := fun j => by simp [Q]
    simp_rw [hqcast]
    calc (∑ j : Fin 22, (Q5 i j : ℝ) / 5 * p0 j k)
        = (∑ j : Fin 22, (Q5 i j : ℝ) * p0 j k) / 5 := by
          simp_rw [div_eq_mul_inv, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [this]; ring
  have hQ_bot : ∀ (j : Fin 4) (i : Fin 18), Q ⟨18 + j.val, by omega⟩ ⟨i.val, by omega⟩ = 0 := by
    set B0 : Matrix (Fin 4) (Fin 6) ℚ := fun j r =>
      Q ⟨18 + j.val, by omega⟩ ⟨(idx18 0 r).val, by omega⟩
    set B1 : Matrix (Fin 4) (Fin 6) ℚ := fun j r =>
      Q ⟨18 + j.val, by omega⟩ ⟨(idx18 1 r).val, by omega⟩
    set B2 : Matrix (Fin 4) (Fin 6) ℚ := fun j r =>
      Q ⟨18 + j.val, by omega⟩ ⟨(idx18 2 r).val, by omega⟩
    have hB : ((B0.map Rat.cast : Matrix (Fin 4) (Fin 6) ℝ) +
        tau • B1.map Rat.cast + (tau ^ 2) • B2.map Rat.cast) * uMat = 0 := by
      ext j k
      have hjk := congr_fun (congr_fun hQP0 ⟨18 + j.val, by omega⟩) k
      have hrhs : (p0 * R) ⟨18 + j.val, by omega⟩ k = 0 := by
        simp [Matrix.mul_apply, p0, show ¬(18 + j.val < 18) by omega]
      rw [hrhs, Matrix.mul_apply, sum_fin22_split] at hjk
      have h2 : (∑ l : Fin 4, (Q ⟨18 + j.val, by omega⟩ ⟨18 + l.val, by omega⟩ : ℝ) *
          p0 ⟨18 + l.val, by omega⟩ k) = 0 :=
        Finset.sum_eq_zero fun l _ => by simp [p0, show ¬(18 + l.val < 18) by omega]
      simp only [Matrix.map_apply] at hjk
      rw [h2, add_zero, sum_fin18] at hjk
      have hjk' : cSqrt * (∑ b : Fin 3, ∑ r : Fin 6,
          (Q ⟨18 + j.val, by omega⟩ ⟨(idx18 b r).val, by omega⟩ : ℝ) *
          (cSqrt⁻¹ * alVec b * uMat r k)) = 0 := by
        convert mul_eq_zero_of_right cSqrt hjk using 2
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ => by
          simp [p0, (idx18 b r).isLt, p18_entry]
      have hcs : cSqrt ≠ 0 := ne_of_gt cSqrt_pos
      rw [Fin.sum_univ_three] at hjk'
      have ha0 : alVec 0 = 1 := rfl
      have ha1 : alVec 1 = tau := rfl
      have ha2 : alVec 2 = tau ^ 2 := rfl
      simp only [ha0, ha1, ha2, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.zero_apply, smul_eq_mul] at hjk' ⊢
      rw [← hjk', mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h0r : (B0.map Rat.cast : Matrix (Fin 4) (Fin 6) ℝ) j r =
          (Q ⟨18 + j.val, by omega⟩ ⟨(idx18 0 r).val, by omega⟩ : ℝ) := rfl
      have h1r : (B1.map Rat.cast : Matrix (Fin 4) (Fin 6) ℝ) j r =
          (Q ⟨18 + j.val, by omega⟩ ⟨(idx18 1 r).val, by omega⟩ : ℝ) := rfl
      have h2r : (B2.map Rat.cast : Matrix (Fin 4) (Fin 6) ℝ) j r =
          (Q ⟨18 + j.val, by omega⟩ ⟨(idx18 2 r).val, by omega⟩ : ℝ) := rfl
      have hci : cSqrt * cSqrt⁻¹ = 1 := mul_inv_cancel₀ hcs
      rw [h0r, h1r, h2r]
      linear_combination -((Q ⟨18 + j.val, by omega⟩ ⟨(idx18 0 r).val, by omega⟩ : ℝ) +
        tau * (Q ⟨18 + j.val, by omega⟩ ⟨(idx18 1 r).val, by omega⟩ : ℝ) +
        tau ^ 2 * (Q ⟨18 + j.val, by omega⟩ ⟨(idx18 2 r).val, by omega⟩ : ℝ)) * uMat r k * hci
    rcases rat_mat_triple_mul_uMat_eq_zero B0 B1 B2 hB with ⟨h0, h1, h2⟩
    intro j i
    let r : Fin 6 := ⟨i.val % 6, by omega⟩
    have hi : ∀ b : Fin 3, i.val / 6 = b.val →
        (⟨i.val, by omega⟩ : Fin 22) = ⟨(idx18 b r).val, by omega⟩ := fun b hb => by
      simp [idx18, r, Fin.ext_iff, ← hb]; omega
    rcases (show i.val / 6 = 0 ∨ i.val / 6 = 1 ∨ i.val / 6 = 2 by omega) with hb | hb | hb
    · rw [hi 0 hb]; exact congr_fun (congr_fun h0 j) r
    · rw [hi 1 hb]; exact congr_fun (congr_fun h1 j) r
    · rw [hi 2 hb]; exact congr_fun (congr_fun h2 j) r
  set Q18 : Matrix (Fin 18) (Fin 18) ℚ := fun i j => Q ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  set Qi18 : Matrix (Fin 18) (Fin 18) ℚ := fun i j => Qi ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  have hQ18_inv : Qi18 * Q18 = 1 := by
    ext i j
    have := congr_fun (congr_fun hQiQ ⟨i.val, by omega⟩) ⟨j.val, by omega⟩
    simp only [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] at this ⊢
    rw [sum_fin22_split] at this
    have h2 : (∑ k : Fin 4, Qi ⟨i.val, by omega⟩ ⟨18 + k.val, by omega⟩ *
        Q ⟨18 + k.val, by omega⟩ ⟨j.val, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hQ_bot k j, mul_zero]
    rw [h2, add_zero] at this; exact this
  set Q18R : Matrix (Fin 18) (Fin 18) ℝ := Q18.map Rat.cast
  set Qi18R : Matrix (Fin 18) (Fin 18) ℝ := Qi18.map Rat.cast
  have hQi18R : Qi18R * Q18R = 1 := by
    ext a b
    have := congr_fun (congr_fun hQ18_inv a) b
    simp only [Matrix.mul_apply, Matrix.one_apply] at this ⊢
    change (∑ x : Fin 18, (Qi18 a x : ℝ) * (Q18 x b : ℝ)) = _
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte] at this ⊢; exact_mod_cast this
    · simp only [hab, ↓reduceIte] at this ⊢; exact_mod_cast this
  have hQ18R : Q18R * Qi18R = 1 := mul_eq_one_comm.mp hQi18R
  have hQ18_g18 : Q18Rᵀ * (g18.map Int.cast : Matrix (Fin 18) (Fin 18) ℝ) * Q18R =
      g18.map Int.cast := by
    ext i j
    have hij := congr_fun (congr_fun hQg0 ⟨i.val, by omega⟩) ⟨j.val, by omega⟩
    simp only [g0, i.isLt, j.isLt, ↓reduceDIte, Matrix.map_apply] at hij
    simp only [Matrix.map_apply]
    rw [← hij]
    simp only [Matrix.mul_apply, transpose_apply, Matrix.map_apply, Q18R, Q18]
    rw [sum_fin22_split]
    have h2 : (∑ k : Fin 4, (∑ a : Fin 22, (Q a ⟨i.val, by omega⟩ : ℝ) *
        (g0 a ⟨18 + k.val, by omega⟩ : ℝ)) *
        (Q ⟨18 + k.val, by omega⟩ ⟨j.val, by omega⟩ : ℝ)) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [hQ_bot k j]
    rw [h2, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [sum_fin22_split]
    have h3 : (∑ a : Fin 4, (Q ⟨18 + a.val, by omega⟩ ⟨i.val, by omega⟩ : ℝ) *
        (g0 ⟨18 + a.val, by omega⟩ ⟨k.val, by omega⟩ : ℝ)) = 0 :=
      Finset.sum_eq_zero fun a _ => by simp [hQ_bot a i]
    rw [h3, add_zero]
    refine Finset.sum_congr rfl fun a _ => by
      have hga : g0 ⟨a.val, by omega⟩ ⟨k.val, by omega⟩ = g18 a k := by simp [g0, a.isLt, k.isLt]
      rw [hga]; rfl
  have hQ18_p18 : Q18R * p18 = p18 * R := by
    ext i k
    have hik := congr_fun (congr_fun hQP0 ⟨i.val, by omega⟩) k
    simp only [Matrix.mul_apply, Matrix.map_apply] at hik
    rw [sum_fin22_split] at hik
    have h2 : (∑ l : Fin 4, (Q ⟨i.val, by omega⟩ ⟨18 + l.val, by omega⟩ : ℝ) *
        p0 ⟨18 + l.val, by omega⟩ k) = 0 :=
      Finset.sum_eq_zero fun l _ => by simp [p0, show ¬(18 + l.val < 18) by omega]
    rw [h2, add_zero] at hik
    have hrhs_p : (∑ j : Fin 3, p0 ⟨i.val, by omega⟩ j * R j k) = (p18 * R) i k := by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun j _ => by simp [p0, i.isLt]
    rw [hrhs_p] at hik
    rw [← hik, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => by
      have hq : Q18R i a = (Q ⟨i.val, by omega⟩ ⟨a.val, by omega⟩ : ℝ) := rfl
      have hp : p0 ⟨a.val, by omega⟩ k = p18 a k := by simp [p0, a.isLt]
      rw [hq, hp]
  have hR_orth : Rᵀ * R = 1 := by
    calc Rᵀ * R = Rᵀ * (p18ᵀ * g18.map Int.cast * p18) * R := by rw [p18_g18_p18, mul_one]
      _ = (p18 * R)ᵀ * g18.map Int.cast * (p18 * R) := by simp [transpose_mul, Matrix.mul_assoc]
      _ = p18ᵀ * (Q18Rᵀ * g18.map Int.cast * Q18R) * p18 := by
          rw [← hQ18_p18]; simp [transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hQ18_g18, p18_g18_p18]
  have hR_orth' : R * Rᵀ = 1 := mul_eq_one_comm.mp hR_orth
  have hQ18_hForm : ∀ x : Fin 18 → ℝ, hForm (Q18R *ᵥ x) = hForm x := by
    intro x
    set G18R : Matrix (Fin 18) (Fin 18) ℝ := g18.map Int.cast
    have hq : dotProduct (Q18R *ᵥ x) (G18R *ᵥ (Q18R *ᵥ x)) = dotProduct x (G18R *ᵥ x) := by
      calc dotProduct (Q18R *ᵥ x) (G18R *ᵥ (Q18R *ᵥ x))
          = dotProduct x ((Q18Rᵀ * G18R * Q18R) *ᵥ x) := by
            symm
            rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
              ← mulVec_mulVec]
        _ = dotProduct x (G18R *ᵥ x) := by rw [hQ18_g18]
    have htr : p18ᵀ * G18R * Q18R = R * (p18ᵀ * G18R) := by
      calc p18ᵀ * G18R * Q18R
          = (R * Rᵀ) * (p18ᵀ * G18R * Q18R) := by rw [hR_orth', Matrix.one_mul]
        _ = R * ((p18 * R)ᵀ * G18R * Q18R) := by
            simp only [transpose_mul, Matrix.mul_assoc]
        _ = R * (p18ᵀ * (Q18Rᵀ * G18R * Q18R)) := by
            rw [← hQ18_p18]; simp only [transpose_mul, Matrix.mul_assoc]
        _ = R * (p18ᵀ * G18R) := by rw [hQ18_g18]
    have hp : p18ᵀ *ᵥ (G18R *ᵥ (Q18R *ᵥ x)) = R *ᵥ (p18ᵀ *ᵥ (G18R *ᵥ x)) := by
      calc p18ᵀ *ᵥ (G18R *ᵥ (Q18R *ᵥ x))
          = (p18ᵀ * G18R * Q18R) *ᵥ x := by simp only [mulVec_mulVec, Matrix.mul_assoc]
        _ = R *ᵥ (p18ᵀ *ᵥ (G18R *ᵥ x)) := by rw [htr]; simp only [mulVec_mulVec]
    have hnormR : ∀ u : Fin 3 → ℝ, dotProduct (R *ᵥ u) (R *ᵥ u) = dotProduct u u := fun u => by
      calc dotProduct (R *ᵥ u) (R *ᵥ u)
          = dotProduct u ((Rᵀ * R) *ᵥ u) := by
            symm; rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
        _ = dotProduct u u := by rw [hR_orth, one_mulVec]
    change 2 * dotProduct (p18ᵀ *ᵥ (G18R *ᵥ (Q18R *ᵥ x))) (p18ᵀ *ᵥ (G18R *ᵥ (Q18R *ᵥ x))) -
        dotProduct (Q18R *ᵥ x) (G18R *ᵥ (Q18R *ᵥ x)) =
      2 * dotProduct (p18ᵀ *ᵥ (G18R *ᵥ x)) (p18ᵀ *ᵥ (G18R *ᵥ x)) - dotProduct x (G18R *ᵥ x)
    rw [hp, hnormR, hq]
  set Qblk : Fin 3 → Fin 3 → Matrix (Fin 6) (Fin 6) ℚ := fun b1 b2 r1 r2 =>
    Q18 (idx18 b1 r1) (idx18 b2 r2)
  have hrow_rel : ∀ b : Fin 3,
      ((Qblk b 0).map Rat.cast + tau • (Qblk b 1).map Rat.cast +
        (tau ^ 2) • (Qblk b 2).map Rat.cast : Matrix (Fin 6) (Fin 6) ℝ) * uMat =
      alVec b • (uMat * R) := by
    intro b; ext r k
    have hrk := congr_fun (congr_fun hQ18_p18 (idx18 b r)) k
    rw [Matrix.mul_apply, sum_fin18] at hrk
    simp_rw [p18_entry] at hrk
    have hrhs : (p18 * R) (idx18 b r) k = cSqrt⁻¹ * alVec b * (uMat * R) r k := by
      simp [Matrix.mul_apply, p18_entry, Finset.mul_sum, mul_assoc]
    rw [hrhs] at hrk
    have hcs : cSqrt ≠ 0 := ne_of_gt cSqrt_pos
    have hrk' := congr_arg (cSqrt * ·) hrk
    have hrc : cSqrt * (cSqrt⁻¹ * alVec b * (uMat * R) r k) = alVec b * (uMat * R) r k := by
      field_simp
    rw [hrc, Fin.sum_univ_three] at hrk'
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [← hrk', mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have ha0 : alVec 0 = 1 := rfl
    have ha1 : alVec 1 = tau := rfl
    have ha2 : alVec 2 = tau ^ 2 := rfl
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ha0, ha1, ha2]
    refine Finset.sum_congr rfl fun r' _ => ?_
    have h0r : ((Qblk b 0).map Rat.cast : Matrix (Fin 6) (Fin 6) ℝ) r r' =
        (Q18 (idx18 b r) (idx18 0 r') : ℝ) := rfl
    have h1r : ((Qblk b 1).map Rat.cast : Matrix (Fin 6) (Fin 6) ℝ) r r' =
        (Q18 (idx18 b r) (idx18 1 r') : ℝ) := rfl
    have h2r : ((Qblk b 2).map Rat.cast : Matrix (Fin 6) (Fin 6) ℝ) r r' =
        (Q18 (idx18 b r) (idx18 2 r') : ℝ) := rfl
    have hq0 : Q18R (idx18 b r) (idx18 0 r') = (Q18 (idx18 b r) (idx18 0 r') : ℝ) := rfl
    have hq1 : Q18R (idx18 b r) (idx18 1 r') = (Q18 (idx18 b r) (idx18 1 r') : ℝ) := rfl
    have hq2 : Q18R (idx18 b r) (idx18 2 r') = (Q18 (idx18 b r) (idx18 2 r') : ℝ) := rfl
    have hci : cSqrt * cSqrt⁻¹ = 1 := mul_inv_cancel₀ hcs
    rw [h0r, h1r, h2r, hq0, hq1, hq2]
    linear_combination -((Q18 (idx18 b r) (idx18 0 r') : ℝ) +
      tau * (Q18 (idx18 b r) (idx18 1 r') : ℝ) +
      tau ^ 2 * (Q18 (idx18 b r) (idx18 2 r') : ℝ)) * uMat r' k * hci
  set Y0 := Qblk 0 0
  set Y1 := Qblk 0 1
  set Y2 := Qblk 0 2
  have hsubQ : ∀ M N : Matrix (Fin 6) (Fin 6) ℚ,
      ((M - N).map Rat.cast : Matrix (Fin 6) (Fin 6) ℝ) = M.map Rat.cast - N.map Rat.cast :=
    fun M N => by ext i j; simp
  have hsmQ : ∀ M : Matrix (Fin 6) (Fin 6) ℚ,
      (((1 / 500000 : ℚ) • M).map Rat.cast : Matrix (Fin 6) (Fin 6) ℝ) =
      (1 / 500000 : ℝ) • M.map Rat.cast := fun M => by ext i j; simp
  have hrel1 : Qblk 1 0 = (1 / 500000 : ℚ) • Y2 ∧ Qblk 1 1 = Y0 ∧ Qblk 1 2 = Y1 := by
    have hdiff : (((Qblk 1 0 - (1 / 500000 : ℚ) • Y2).map Rat.cast : Matrix (Fin 6) (Fin 6) ℝ) +
        tau • (Qblk 1 1 - Y0).map Rat.cast +
        (tau ^ 2) • (Qblk 1 2 - Y1).map Rat.cast) * uMat = 0 := by
      have h0 := hrow_rel 0; have h1 := hrow_rel 1
      simp only [alVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul] at h0 h1
      have htc : tau * tau ^ 2 = (1 / 500000 : ℝ) := by linear_combination tau_cube
      have hts : tau * tau = tau ^ 2 := (sq tau).symm
      rw [hsubQ, hsubQ, hsubQ, hsmQ]
      have halg : ((Qblk 1 0).map Rat.cast - (1 / 500000 : ℝ) • Y2.map Rat.cast +
            tau • ((Qblk 1 1).map Rat.cast - Y0.map Rat.cast) +
            (tau ^ 2) • ((Qblk 1 2).map Rat.cast - Y1.map Rat.cast) : Matrix (Fin 6) (Fin 6) ℝ) *
            uMat =
          ((Qblk 1 0).map Rat.cast + tau • (Qblk 1 1).map Rat.cast +
            (tau ^ 2) • (Qblk 1 2).map Rat.cast) * uMat -
          tau • ((Y0.map Rat.cast + tau • Y1.map Rat.cast +
            (tau ^ 2) • Y2.map Rat.cast) * uMat) := by
        simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, smul_sub, smul_add, smul_smul, htc, hts]
        abel
      rw [halg, h1, h0, sub_self]
    rcases rat_mat_triple_mul_uMat_eq_zero _ _ _ hdiff with ⟨e0, e1, e2⟩
    exact ⟨sub_eq_zero.mp e0, sub_eq_zero.mp e1, sub_eq_zero.mp e2⟩
  have hrel2 : Qblk 2 0 = (1 / 500000 : ℚ) • Y1 ∧
      Qblk 2 1 = (1 / 500000 : ℚ) • Y2 ∧ Qblk 2 2 = Y0 := by
    have hdiff : (((Qblk 2 0 - (1 / 500000 : ℚ) • Y1).map Rat.cast : Matrix (Fin 6) (Fin 6) ℝ) +
        tau • (Qblk 2 1 - (1 / 500000 : ℚ) • Y2).map Rat.cast +
        (tau ^ 2) • (Qblk 2 2 - Y0).map Rat.cast) * uMat = 0 := by
      have h0 := hrow_rel 0; have h2 := hrow_rel 2
      have ha0 : alVec 0 = 1 := rfl; have ha2 : alVec 2 = tau ^ 2 := rfl
      rw [ha0, one_smul] at h0; rw [ha2] at h2
      have htc : tau ^ 2 * tau = (1 / 500000 : ℝ) := by linear_combination tau_cube
      have htc2 : tau ^ 2 * tau ^ 2 = tau * (1 / 500000 : ℝ) := by
        linear_combination tau * tau_cube
      rw [hsubQ, hsubQ, hsubQ, hsmQ, hsmQ]
      have halg : ((Qblk 2 0).map Rat.cast - (1 / 500000 : ℝ) • Y1.map Rat.cast +
            tau • ((Qblk 2 1).map Rat.cast - (1 / 500000 : ℝ) • Y2.map Rat.cast) +
            (tau ^ 2) • ((Qblk 2 2).map Rat.cast - Y0.map Rat.cast) : Matrix (Fin 6) (Fin 6) ℝ) *
            uMat =
          ((Qblk 2 0).map Rat.cast + tau • (Qblk 2 1).map Rat.cast +
            (tau ^ 2) • (Qblk 2 2).map Rat.cast) * uMat -
          (tau ^ 2) • ((Y0.map Rat.cast + tau • Y1.map Rat.cast +
            (tau ^ 2) • Y2.map Rat.cast) * uMat) := by
        simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, smul_sub, smul_add, smul_smul, htc, htc2]
        abel
      rw [halg, h2, h0, sub_self]
    rcases rat_mat_triple_mul_uMat_eq_zero _ _ _ hdiff with ⟨e0, e1, e2⟩
    exact ⟨sub_eq_zero.mp e0, sub_eq_zero.mp e1, sub_eq_zero.mp e2⟩
  have hbound : ∀ (r1 r2 : Fin 6), (Y2 r1 r2 : ℝ) ^ 2 ≤ 1000 ∧ (Y1 r1 r2 : ℝ) ^ 2 ≤ 1000 := by
    intro r1 r2
    set ej : Fin 18 → ℝ := fun i => if i = idx18 2 r2 then 1 else 0
    have hej_h : hForm ej ≤ 5 := by
      have hqe : dotProduct ej ((g18.map Int.cast : Matrix (Fin 18) (Fin 18) ℝ) *ᵥ ej) = -4 := by
        have hs0 : seidel r2 r2 = 0 := by fin_cases r2 <;> rfl
        simp [dotProduct, mulVec, ej, g18_entry, m3A, m3B, hs0]
      set ve := p18ᵀ *ᵥ ((g18.map Int.cast : Matrix (Fin 18) (Fin 18) ℝ) *ᵥ ej)
      set L2 : ℝ := (m3Plus *ᵥ alVec) 2
      have hve : ∀ k : Fin 3, ve k = cSqrt⁻¹ * L2 * uMat r2 k := by
        intro k
        have hg18s : ∀ a b : Fin 18, (g18 a b : ℝ) = (g18 b a : ℝ) := fun a b => by
          have := congr_fun (congr_fun g0_transpose ⟨b.val, by omega⟩) ⟨a.val, by omega⟩
          simp only [transpose_apply, g0, a.isLt, b.isLt, ↓reduceDIte] at this
          exact_mod_cast this
        have h1 : ve k =
            ((g18.map Int.cast : Matrix (Fin 18) (Fin 18) ℝ) * p18) (idx18 2 r2) k := by
          simp only [ve, mulVec, dotProduct, transpose_apply, Matrix.map_apply, ej, mul_ite,
            mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun a _ => by rw [hg18s a (idx18 2 r2), mul_comm]
        rw [h1, g18_mul_p18]
      have huu : (∑ k : Fin 3, uMat r2 k ^ 2) = (1 : ℝ) / 2 := by
        have := congr_fun (congr_fun uMat_mul_uMatT r2) r2
        simp only [Matrix.smul_apply, Matrix.mul_apply, transpose_apply, Matrix.add_apply,
          Matrix.one_apply, ↓reduceIte, Matrix.map_apply, smul_eq_mul, ← sq] at this
        have hs0 : (seidel r2 r2 : ℝ) = 0 := by fin_cases r2 <;> simp [seidel]
        rw [hs0, add_zero] at this
        nlinarith [rt5_pos]
      have hvnorm : dotProduct ve ve = cVal⁻¹ * L2 ^ 2 * (1 / 2) := by
        calc dotProduct ve ve = cSqrt⁻¹ ^ 2 * L2 ^ 2 * ∑ k : Fin 3, uMat r2 k ^ 2 := by
              simp only [dotProduct, hve, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
          _ = _ := by rw [inv_pow, cSqrt_sq, huu]
      have hL2s : L2 ^ 2 < 1 / 4 := by
        have : L2 = -(1 + rt5) * tau - (4 + rt5) * tau ^ 2 := by
          simp [L2, mulVec, dotProduct, m3Plus, m3A, m3B, alVec, Fin.sum_univ_three]; ring
        rw [this]
        rcases rt5_bounds with ⟨hr1, hr2⟩; rcases tau_bounds with ⟨ht1, ht2⟩
        have htp : 0 < tau := by linarith
        have hts : 0 < tau ^ 2 ∧ tau ^ 2 < (1 / 1000 : ℝ) :=
          ⟨sq_pos_of_pos htp, by
            have := mul_lt_mul'' (show tau < 2 / 100 by linarith) (show tau < 2 / 100 by linarith)
              (le_of_lt htp) (le_of_lt htp)
            linarith⟩
        have h1t : 0 < (1 + rt5) * tau ∧ (1 + rt5) * tau < (1 / 10 : ℝ) :=
          ⟨mul_pos (by linarith) htp,
           by have := mul_lt_mul'' (show 1 + rt5 < 4 by linarith) (show tau < 2 / 100 by linarith)
                (by linarith) (le_of_lt htp); linarith⟩
        have h4t : 0 < (4 + rt5) * tau ^ 2 ∧ (4 + rt5) * tau ^ 2 < (1 / 10 : ℝ) :=
          ⟨mul_pos (by linarith) hts.1,
           by have := mul_lt_mul'' (show 4 + rt5 < 7 by linarith) hts.2
                (by linarith) (le_of_lt hts.1); linarith⟩
        have hL : (-1 / 2 : ℝ) < -(1 + rt5) * tau - (4 + rt5) * tau ^ 2 ∧
            -(1 + rt5) * tau - (4 + rt5) * tau ^ 2 < 0 := ⟨by linarith, by linarith⟩
        have : (-(1 + rt5) * tau - (4 + rt5) * tau ^ 2) ^ 2 < (1 / 2 : ℝ) * (1 / 2) := by
          have := mul_lt_mul'' (show -(-(1 + rt5) * tau - (4 + rt5) * tau ^ 2) < 1 / 2 by linarith)
            (show -(-(1 + rt5) * tau - (4 + rt5) * tau ^ 2) < 1 / 2 by linarith)
            (by linarith) (by linarith)
          linarith
        linarith
      have hci : cVal⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [cVal_bounds.1])
      change 2 * dotProduct ve ve - _ ≤ 5
      rw [hvnorm, hqe]
      nlinarith [inv_nonneg.mpr (le_of_lt cVal_pos), sq_nonneg L2]
    have hco := (hForm_coercive (Q18R *ᵥ ej)).trans ((hQ18_hForm ej).le.trans hej_h)
    have hcol : ∀ i : Fin 18, (Q18R *ᵥ ej) i = (Q18 i (idx18 2 r2) : ℝ) := fun i => by
      simp [mulVec, dotProduct, ej, Q18R]
    simp_rw [hcol] at hco
    have hsum1000 : (∑ i : Fin 18, (Q18 i (idx18 2 r2) : ℝ) ^ 2) ≤ 1000 := by linarith
    refine ⟨(Finset.single_le_sum (f := fun i : Fin 18 => (Q18 i (idx18 2 r2) : ℝ) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ (idx18 0 r1))).trans hsum1000, ?_⟩
    have h12 : Q18 (idx18 1 r1) (idx18 2 r2) = Y1 r1 r2 := congr_fun (congr_fun hrel1.2.2 r1) r2
    rw [← h12]
    exact (Finset.single_le_sum (f := fun i : Fin 18 => (Q18 i (idx18 2 r2) : ℝ) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ (idx18 1 r1))).trans hsum1000
  have hkill : ∀ (M : Matrix (Fin 6) (Fin 6) ℚ) (b : Fin 3),
      Qblk b 0 = (1 / 500000 : ℚ) • M →
      (∀ r1 r2 : Fin 6, (M r1 r2 : ℝ) ^ 2 ≤ 1000) → M = 0 := by
    intro M b hrel hbnd
    ext r1 r2
    have heq := congr_fun (congr_fun hrel r1) r2
    simp only [Qblk, Q18, Q, Matrix.smul_apply, smul_eq_mul] at heq
    set m : ℤ := Q5 ⟨(idx18 b r1).val, by omega⟩ ⟨(idx18 0 r2).val, by omega⟩
    have hmq : M r1 r2 = 100000 * (m : ℚ) := by
      change (m : ℚ) / 5 = 1 / 500000 * M r1 r2 at heq; linarith
    have hmR : (M r1 r2 : ℝ) = 100000 * (m : ℝ) := by exact_mod_cast hmq
    have hb := hbnd r1 r2; rw [hmR] at hb
    have hm2 : m ^ 2 < 1 := by exact_mod_cast (show (m : ℝ) ^ 2 < 1 by nlinarith)
    have hm0 : m = 0 := sq_eq_zero_iff.mp (by have := sq_nonneg m; omega)
    rw [hmq, hm0]; simp
  have hY2 : Y2 = 0 := hkill Y2 1 hrel1.1 (fun r1 r2 => (hbound r1 r2).1)
  have hY1 : Y1 = 0 := hkill Y1 2 hrel2.1 (fun r1 r2 => (hbound r1 r2).2)
  have hQblk : ∀ b1 b2 : Fin 3, Qblk b1 b2 = if b1 = b2 then Y0 else 0 := by
    intro b1 b2
    have hr10 : Qblk 1 0 = 0 := by rw [hrel1.1, hY2, smul_zero]
    have hr11 : Qblk 1 1 = Y0 := hrel1.2.1
    have hr12 : Qblk 1 2 = 0 := by rw [hrel1.2.2, hY1]
    have hr20 : Qblk 2 0 = 0 := by rw [hrel2.1, hY1, smul_zero]
    have hr21 : Qblk 2 1 = 0 := by rw [hrel2.2.1, hY2, smul_zero]
    have hr22 : Qblk 2 2 = Y0 := hrel2.2.2
    have hr01 : Qblk 0 1 = 0 := hY1
    have hr02 : Qblk 0 2 = 0 := hY2
    fin_cases b1 <;> fin_cases b2 <;>
      simp [Y0, hr01, hr02, hr10, hr11, hr12, hr20, hr21, hr22]
  set Mmid : Matrix (Fin 22) (Fin 22) ℤ := qMat * (A : Matrix (Fin 22) (Fin 22) ℤ) * wMat
  set X : Matrix (Fin 6) (Fin 6) ℤ := fun r1 r2 =>
    Mmid ⟨(idx18 1 r1).val, by omega⟩ ⟨(idx18 1 r2).val, by omega⟩
  have hY0_int : Y0 = X.map Int.cast := by
    rw [← hrel1.2.1]
    ext r1 r2
    have hq5 : Q5 ⟨(idx18 1 r1).val, by omega⟩ ⟨(idx18 1 r2).val, by omega⟩ = 5 * X r1 r2 := by
      have hassoc : Q5 = bMat * Mmid * bAdj := by simp [Q5, Mmid, tInv5, tMat, Matrix.mul_assoc]
      rw [hassoc, Matrix.mul_apply]
      set j1 : Fin 22 := ⟨(idx18 1 r2).val, by omega⟩
      set i1 : Fin 22 := ⟨(idx18 1 r1).val, by omega⟩
      have hj3 : ¬(3 ≤ j1.val ∧ j1.val < 6) := by simp [j1, idx18]
      have hba : ∀ k : Fin 22, bAdj k j1 = if k = j1 then 1 else 0 := by
        intro k
        by_cases hk : 3 ≤ k.val ∧ k.val < 6
        · simp [bAdj, hk, show k ≠ j1 from fun e => hj3 (e.symm ▸ hk)]
        · simp [bAdj, hk, hj3]
      simp_rw [hba, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        Matrix.mul_apply]
      have hbm : ∀ k : Fin 22, bMat i1 k = if k = i1 then 5 else 0 := by
        intro k
        by_cases hk : 3 ≤ k.val ∧ k.val < 6
        · have hg0 : glueVec ⟨k.val - 3, by omega⟩ i1 = 0 := by
            rcases k with ⟨kv, hkv⟩; rcases hk with ⟨hk1, hk2⟩; dsimp only at hk1 hk2
            fin_cases r1 <;> interval_cases kv <;> rfl
          have hne : k ≠ i1 := by intro e; simp [i1, idx18, Fin.ext_iff] at e; omega
          simp [bMat, hk, hg0, hne]
        · simp [bMat, hk, eq_comm]
      simp_rw [hbm, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rfl
    simp [Qblk, Q18, Q, hq5]
  have hX_orth : Xᵀ * X = 1 := by
    ext r1 r2
    have h := congr_fun (congr_fun hQ18_g18 (idx18 1 r1)) (idx18 1 r2)
    rw [Matrix.mul_apply, sum_fin18] at h
    have hbe : ∀ b : Fin 3, ∀ a b' : Fin 6,
        Q18R (idx18 b a) (idx18 1 b') = if b = 1 then (X a b' : ℝ) else 0 := by
      intro b a b'
      have := congr_fun (congr_fun (hQblk b 1) a) b'
      simp only [Qblk] at this
      simp only [Q18R, Matrix.map_apply, this, hY0_int]
      split_ifs <;> simp
    simp_rw [hbe, Matrix.mul_apply, transpose_apply, sum_fin18, hbe] at h
    rw [Finset.sum_eq_single 1
      (fun b _ hb => Finset.sum_eq_zero fun r _ => by simp [hb])
      (fun h' => absurd (Finset.mem_univ _) h')] at h
    simp only [↓reduceIte, ite_mul, zero_mul, Matrix.map_apply, g18_entry] at h
    have hsub : ∀ r : Fin 6,
        (∑ b : Fin 3, ∑ a : Fin 6, if b = 1 then
          (X a r1 : ℝ) * (((if a = r then m3A b 1 else 0) + m3B b 1 * seidel a r : ℤ) : ℝ)
        else 0) =
        ∑ a : Fin 6, (X a r1 : ℝ) * ((if a = r then (-2 : ℤ) else 0 : ℤ) : ℝ) := by
      intro r; rw [Finset.sum_eq_single 1]
      · have hm11a : m3A 1 1 = -2 := rfl; have hm11b : m3B 1 1 = 0 := rfl
        simp only [↓reduceIte, hm11a, hm11b, zero_mul, add_zero]
      · intro b _ hb; exact Finset.sum_eq_zero fun a _ => if_neg hb
      · intro h'; exact absurd (Finset.mem_univ _) h'
    have hm11a : m3A 1 1 = -2 := rfl; have hm11b : m3B 1 1 = 0 := rfl
    simp_rw [hsub] at h
    simp only [hm11a, hm11b, zero_mul, add_zero] at h
    have hlhs : (∑ r : Fin 6, (∑ a : Fin 6, (X a r1 : ℝ) *
        ((if a = r then (-2 : ℤ) else 0 : ℤ) : ℝ)) * (X r r2 : ℝ)) =
        (-2 : ℝ) * ∑ r : Fin 6, (X r r1 : ℝ) * (X r r2 : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have : (∑ a : Fin 6, (X a r1 : ℝ) * ((if a = r then (-2 : ℤ) else 0 : ℤ) : ℝ)) =
          (-2 : ℝ) * (X r r1 : ℝ) := by
        calc _ = ∑ a : Fin 6, if a = r then (-2 : ℝ) * (X a r1 : ℝ) else 0 :=
              Finset.sum_congr rfl fun a _ => by split_ifs <;> push_cast <;> ring
          _ = _ := by simp
      rw [this]; ring
    have hrhs : (((if r1 = r2 then (-2 : ℤ) else 0 : ℤ) : ℝ)) =
        (-2 : ℝ) * ((1 : Matrix (Fin 6) (Fin 6) ℤ) r1 r2 : ℝ) := by
      simp only [Matrix.one_apply]; split_ifs <;> norm_num
    rw [hlhs, hrhs] at h
    have h'' : (∑ r : Fin 6, (X r r1 : ℝ) * (X r r2 : ℝ)) =
        ((1 : Matrix (Fin 6) (Fin 6) ℤ) r1 r2 : ℝ) := by linarith
    simp only [Matrix.mul_apply, transpose_apply]
    exact_mod_cast h''
  have hX_seidel : Xᵀ * seidel * X = seidel := by
    ext r1 r2
    have h := congr_fun (congr_fun hQ18_g18 (idx18 0 r1)) (idx18 0 r2)
    rw [Matrix.mul_apply, sum_fin18] at h
    have hbe : ∀ b : Fin 3, ∀ a b' : Fin 6,
        Q18R (idx18 b a) (idx18 0 b') = if b = 0 then (X a b' : ℝ) else 0 := by
      intro b a b'
      have := congr_fun (congr_fun (hQblk b 0) a) b'
      simp only [Qblk] at this
      simp only [Q18R, Matrix.map_apply, this, hY0_int]
      split_ifs <;> simp
    simp_rw [hbe, Matrix.mul_apply, transpose_apply, sum_fin18, hbe] at h
    rw [Finset.sum_eq_single 0
      (fun b _ hb => Finset.sum_eq_zero fun r _ => by simp [hb])
      (fun h' => absurd (Finset.mem_univ _) h')] at h
    simp only [↓reduceIte, ite_mul, zero_mul, Matrix.map_apply, g18_entry] at h
    have hsub : ∀ r : Fin 6,
        (∑ b : Fin 3, ∑ a : Fin 6, if b = 0 then
          (X a r1 : ℝ) * (((if a = r then m3A b 0 else 0) + m3B b 0 * seidel a r : ℤ) : ℝ)
        else 0) =
        ∑ a : Fin 6, (X a r1 : ℝ) * (2 * (seidel a r : ℝ)) := by
      intro r; rw [Finset.sum_eq_single 0]
      · have hm00a : m3A 0 0 = 0 := rfl; have hm00b : m3B 0 0 = 2 := rfl
        simp only [↓reduceIte, hm00a, hm00b, ite_self, zero_add, Int.cast_mul, Int.cast_ofNat]
      · intro b _ hb; exact Finset.sum_eq_zero fun a _ => if_neg hb
      · intro h'; exact absurd (Finset.mem_univ _) h'
    have hm00a : m3A 0 0 = 0 := rfl; have hm00b : m3B 0 0 = 2 := rfl
    simp_rw [hsub] at h
    simp only [hm00a, hm00b, ite_self, zero_add, Int.cast_mul, Int.cast_ofNat] at h
    have hlhs : (∑ r : Fin 6, (∑ a : Fin 6, (X a r1 : ℝ) * (2 * (seidel a r : ℝ))) *
        (X r r2 : ℝ)) =
        2 * ∑ r : Fin 6, (∑ a : Fin 6, (X a r1 : ℝ) * (seidel a r : ℝ)) * (X r r2 : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hlhs] at h
    have h'' : (∑ r : Fin 6, (∑ a : Fin 6, (X a r1 : ℝ) * (seidel a r : ℝ)) * (X r r2 : ℝ)) =
        (seidel r1 r2 : ℝ) := by linarith
    simp only [Matrix.mul_apply, transpose_apply]
    exact_mod_cast h''
  have hXR : uMatᵀ * (X.map Int.cast : Matrix (Fin 6) (Fin 6) ℝ) * uMat = R := by
    have h0 := hrow_rel 0
    simp only [show Qblk 0 0 = Y0 from rfl, show Qblk 0 1 = Y1 from rfl,
      show Qblk 0 2 = Y2 from rfl, hY1, hY2, hY0_int, alVec, Fin.isValue,
      Matrix.cons_val_zero, one_smul] at h0
    have hXu : (X.map Int.cast : Matrix (Fin 6) (Fin 6) ℝ) * uMat = uMat * R := by
      convert h0 using 2; ext a b; simp
    rw [Matrix.mul_assoc, hXu, ← Matrix.mul_assoc, uMat_orth, one_mul]
  rcases signed_seidel_aut X hX_orth hX_seidel (by rw [hXR, hdetR]) with ⟨g, hXg⟩
  refine ⟨g, ?_⟩
  rw [← hXR, hXg]; rfl

end Mo186582

theorem OMA.solution : type_of% @OMA.S_mo_186582.main :=
  ⟨pFrame, rhoHom, pFrame_orth, pFrame_no_root, rhoHom_injective,
    Set.Subset.antisymm rotationImage_sub_range range_sub_rotationImage⟩
