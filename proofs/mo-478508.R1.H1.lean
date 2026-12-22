import OMAReductions.R_mo_478508_R1
import Mathlib

/-! Existence half: the two triples `(1,1,1)` and `(2,2,2)` determine the class.

Write `δ = φ - ψ`. A 2-cochain `ν = nu φ ψ` is built as an integer combination of six values of
`δ`, chosen so that `δ - dν` vanishes at six triples (the relevant `6 × 6` block of the
coboundary map is unimodular). For every triple `t`, an explicit integer identity (found by
integer linear algebra) writes `δ(t) - dν(t)` as an integer combination of coboundary values
`(dφ - dψ)(q)` — which are integers since `φ` and `ψ` are cocycles — and of
`δ(1,1,1) + δ(2,2,2)`, which is an integer by the agreement on `S`. Each identity is checked by
`linear_combination`. -/

namespace OMA.P_mo_478508_R1_H1

open OMA.S_mo_478508

theorem a11 : (1 : ZMod 3) + 1 = 2 := by decide
theorem a12 : (1 : ZMod 3) + 2 = 0 := by decide
theorem a21 : (2 : ZMod 3) + 1 = 0 := by decide
theorem a22 : (2 : ZMod 3) + 2 = 1 := by decide

/-- Addition in `ZMod 3` on numerals. -/
theorem tbl : ((1 : ZMod 3) + 1 = 2) ∧ ((1 : ZMod 3) + 2 = 0) ∧ ((2 : ZMod 3) + 1 = 0) ∧
    ((2 : ZMod 3) + 2 = 1) ∧ (∀ x : ZMod 3, 0 + x = x) ∧ (∀ x : ZMod 3, x + 0 = x) :=
  ⟨a11, a12, a21, a22, zero_add, add_zero⟩

theorem neq : (1 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 1 ∧ (0 : ZMod 3) ≠ 1 ∧
    (0 : ZMod 3) ≠ 2 ∧ (1 : ZMod 3) ≠ 2 := by
  decide

def nu (φ ψ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ) (x y : ZMod 3) : ℝ :=
  if x = 0 ∧ y = 0 then -(φ 0 0 1 - ψ 0 0 1) + (φ 1 0 1 - ψ 1 0 1) else
  if x = 0 ∧ y = 1 then (φ 1 0 1 - ψ 1 0 1) else
  if x = 0 ∧ y = 2 then (φ 1 0 2 - ψ 1 0 2) else
  if x = 2 ∧ y = 0 then (φ 1 0 2 - ψ 1 0 2) + (φ 2 1 2 - ψ 2 1 2) + (φ 2 2 2 - ψ 2 2 2) else
  if x = 2 ∧ y = 1 then (φ 2 2 2 - ψ 2 2 2) else
  if x = 2 ∧ y = 2 then (φ 1 0 2 - ψ 1 0 2) + (φ 1 2 2 - ψ 1 2 2) else
  0

theorem case_0_0_0 (φ ψ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ) (hφ : IsCocycle3 φ)
    (hψ : IsCocycle3 ψ) (z1 z2 : ℤ) (h1 : φ 1 1 1 - ψ 1 1 1 = z1) (h2 : φ 2 2 2 - ψ 2 2 2 = z2) :
    ∃ z : ℤ, φ 0 0 0 - ψ 0 0 0 = cob2 (nu φ ψ) 0 0 0 + z := by
  obtain ⟨p0, hp0⟩ := hφ 0 0 0 0
  obtain ⟨q0, hq0⟩ := hψ 0 0 0 0
  refine ⟨(p0 - q0), ?_⟩
  simp only [tbl] at hp0 hq0
  simp only [cob2, tbl, nu, neq, if_true, if_false, and_self, and_true, true_and, and_false,
    false_and, eq_self_iff_true, ↓reduceIte]
  push_cast
  linear_combination (hp0 - hq0)

theorem case_0_0_1 (φ ψ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ) (hφ : IsCocycle3 φ)
    (hψ : IsCocycle3 ψ) (z1 z2 : ℤ) (h1 : φ 1 1 1 - ψ 1 1 1 = z1) (h2 : φ 2 2 2 - ψ 2 2 2 = z2) :
    ∃ z : ℤ, φ 0 0 1 - ψ 0 0 1 = cob2 (nu φ ψ) 0 0 1 + z := by
  refine ⟨0, ?_⟩
  simp only [cob2, tbl, nu, neq, if_true, if_false, and_self, and_true, true_and, and_false,
    false_and, eq_self_iff_true, ↓reduceIte]
  push_cast
  linear_combination 0

theorem case_0_0_2 (φ ψ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ) (hφ : IsCocycle3 φ)
    (hψ : IsCocycle3 ψ) (z1 z2 : ℤ) (h1 : φ 1 1 1 - ψ 1 1 1 = z1) (h2 : φ 2 2 2 - ψ 2 2 2 = z2) :
    ∃ z : ℤ, φ 0 0 2 - ψ 0 0 2 = cob2 (nu φ ψ) 0 0 2 + z := by
  obtain ⟨p28, hp28⟩ := hφ 1 0 0 1
  obtain ⟨q28, hq28⟩ := hψ 1 0 0 1
  obtain ⟨p29, hp29⟩ := hφ 1 0 0 2
  obtain ⟨q29, hq29⟩ := hψ 1 0 0 2
  refine ⟨-(p28 - q28) + (p29 - q29), ?_⟩
  simp only [tbl] at hp28 hq28 hp29 hq29
  simp only [cob2, tbl, nu, neq, if_true, if_false, and_self, and_true, true_and, and_false,
    false_and, eq_self_iff_true, ↓reduceIte]
  push_cast
  linear_combination -(hp28 - hq28) + (hp29 - hq29)

theorem case_0_1_0 (φ ψ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ) (hφ : IsCocycle3 φ)
    (hψ : IsCocycle3 ψ) (z1 z2 : ℤ) (h1 : φ 1 1 1 - ψ 1 1 1 = z1) (h2 : φ 2 2 2 - ψ 2 2 2 = z2) :
    ∃ z : ℤ, φ 0 1 0 - ψ 0 1 0 = cob2 (nu φ ψ) 0 1 0 + z := by
  obtain ⟨p3, hp3⟩ := hφ 0 0 1 0
  obtain ⟨q3, hq3⟩ := hψ 0 0 1 0
  refine ⟨(p3 - q3), ?_⟩
  simp only [tbl] at hp3 hq3
  simp only [cob2, tbl, nu, neq, if_true, if_false, and_self, and_true, true_and, and_false,
    false_and, eq_self_iff_true, ↓reduceIte]
  push_cast
  linear_combination (hp3 - hq3)

theorem case_0_1_1 (φ ψ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ) (hφ : IsCocycle3 φ)
    (hψ : IsCocycle3 ψ) (z1 z2 : ℤ) (h1 : φ 1 1 1 - ψ 1 1 1 = z1) (h2 : φ 2 2 2 - ψ 2 2 2 = z2) :
    ∃ z : ℤ, φ 0 1 1 - ψ 0 1 1 = cob2 (nu φ ψ) 0 1 1 + z := by
  obtain ⟨p4, hp4⟩ := hφ 0 0 1 1
  obtain ⟨q4, hq4⟩ := hψ 0 0 1 1
  obtain ⟨p28, hp28⟩ := hφ 1 0 0 1
  obtain ⟨q28, hq28⟩ := hψ 1 0 0 1
  obtain ⟨p29, hp29⟩ := hφ 1 0 0 2
  obtain ⟨q29, hq29⟩ := hψ 1 0 0 2
  refine ⟨(p4 - q4) - (p28 - q28) + (p29 - q29), ?_⟩
  simp only [tbl] at hp4 hq4 hp28 hq28 hp29 hq29
  simp only [cob2, tbl, nu, neq, if_true, if_false, and_self, and_true, true_and, and_false,
    false_and, eq_self_iff_true, ↓reduceIte]
  push_cast
  linear_combination (hp4 - hq4) - (hp28 - hq28) + (hp29 - hq29)

theorem case_0_1_2 (φ ψ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ) (hφ : IsCocycle3 φ)
    (hψ : IsCocycle3 ψ) (z1 z2 : ℤ) (h1 : φ 1 1 1 - ψ 1 1 1 = z1) (h2 : φ 2 2 2 - ψ 2 2 2 = z2) :
    ∃ z : ℤ, φ 0 1 2 - ψ 0 1 2 = cob2 (nu φ ψ) 0 1 2 + z := by
  obtain ⟨p0, hp0⟩ := hφ 0 0 0 0
  obtain ⟨q0, hq0⟩ := hψ 0 0 0 0
  obtain ⟨p5, hp5⟩ := hφ 0 0 1 2
  obtain ⟨q5, hq5⟩ := hψ 0 0 1 2
  refine ⟨(p0 - q0) + (p5 - q5), ?_⟩
  simp only [tbl] at hp0 hq0 hp5 hq5
  simp only [cob2, tbl, nu, neq, if_true, if_false, and_self, and_true, true_and, and_false,
    false_and, eq_self_iff_true, ↓reduceIte]
  push_cast
  linear_combination (hp0 - hq0) + (hp5 - hq5)

theorem case_0_2_0 (φ ψ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ) (hφ : IsCocycle3 φ)
    (hψ : IsCocycle3 ψ) (z1 z2 : ℤ) (h1 : φ 1 1 1 - ψ 1 1 1 = z1) (h2 : φ 2 2 2 - ψ 2 2 2 = z2) :
    ∃ z : ℤ, φ 0 2 0 - ψ 0 2 0 = cob2 (nu φ ψ) 0 2 0 + z := by
  obtain ⟨p6, hp6⟩ := hφ 0 0 2 0
  obtain ⟨q6, hq6⟩ := hψ 0 0 2 0
  refine ⟨(p6 - q6), ?_⟩
  simp only [tbl] at hp6 hq6
  simp only [cob2, tbl, nu, neq, if_true, if_false, and_self, and_true, true_and, and_false,
    false_and, eq_self_iff_true, ↓reduceIte]
  push_cast
  linear_combination (hp6 - hq6)

theorem case_0_2_1 (φ ψ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ) (hφ : IsCocycle3 φ)
    (hψ : IsCocycle3 ψ) (z1 z2 : ℤ) (h1 : φ 1 1 1 - ψ 1 1 1 = z1) (h2 : φ 2 2 2 - ψ 2 2 2 = z2) :
    ∃ z : ℤ, φ 0 2 1 - ψ 0 2 1 = cob2 (nu φ ψ) 0 2 1 + z := by
  obtain ⟨p0, hp0⟩ := hφ 0 0 0 0
  obtain ⟨q0, hq0⟩ := hψ 0 0 0 0
  obtain ⟨p7, hp7⟩ := hφ 0 0 2 1
  obtain ⟨q7, hq7⟩ := hψ 0 0 2 1
  obtain ⟨p28, hp28⟩ := hφ 1 0 0 1
  obtain ⟨q28, hq28⟩ := hψ 1 0 0 1
  obtain ⟨p29, hp29⟩ := hφ 1 0 0 2
  obtain ⟨q29, hq29⟩ := hψ 1 0 0 2
  refine ⟨(p0 - q0) + (p7 - q7) + (p28 - q28) - (p29 - q29), ?_⟩
  simp only [tbl] at hp0 hq0 hp7 hq7 hp28 hq28 hp29 hq29
  simp only [cob2, tbl, nu, neq, if_true, if_false, and_self, and_true, true_and, and_false,
    false_and, eq_self_iff_true, ↓reduceIte]
  push_cast
  linear_combination (hp0 - hq0) + (hp7 - hq7) + (hp28 - hq28) - (hp29 - hq29)

theorem case_0_2_2 (φ ψ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ) (hφ : IsCocycle3 φ)
    (hψ : IsCocycle3 ψ) (z1 z2 : ℤ) (h1 : φ 1 1 1 - ψ 1 1 1 = z1) (h2 : φ 2 2 2 - ψ 2 2 2 = z2) :
    ∃ z : ℤ, φ 0 2 2 - ψ 0 2 2 = cob2 (nu φ ψ) 0 2 2 + z := by
  obtain ⟨p8, hp8⟩ := hφ 0 0 2 2
  obtain ⟨q8, hq8⟩ := hψ 0 0 2 2
  obtain ⟨p28, hp28⟩ := hφ 1 0 0 1
  obtain ⟨q28, hq28⟩ := hψ 1 0 0 1
  obtain ⟨p29, hp29⟩ := hφ 1 0 0 2
  obtain ⟨q29, hq29⟩ := hψ 1 0 0 2
  refine ⟨(p8 - q8) + (p28 - q28) - (p29 - q29), ?_⟩
  simp only [tbl] at hp8 hq8 hp28 hq28 hp29 hq29
  simp only [cob2, tbl, nu, neq, if_true, if_false, and_self, and_true, true_and, and_false,
    false_and, eq_self_iff_true, ↓reduceIte]
  push_cast
  linear_combination (hp8 - hq8) + (hp28 - hq28) - (hp29 - hq29)

theorem case_1_0_0 (φ ψ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ) (hφ : IsCocycle3 φ)
    (hψ : IsCocycle3 ψ) (z1 z2 : ℤ) (h1 : φ 1 1 1 - ψ 1 1 1 = z1) (h2 : φ 2 2 2 - ψ 2 2 2 = z2) :
    ∃ z : ℤ, φ 1 0 0 - ψ 1 0 0 = cob2 (nu φ ψ) 1 0 0 + z := by
  obtain ⟨p28, hp28⟩ := hφ 1 0 0 1
  obtain ⟨q28, hq28⟩ := hψ 1 0 0 1
  refine ⟨(p28 - q28), ?_⟩
  simp only [tbl] at hp28 hq28
  simp only [cob2, tbl, nu, neq, if_true, if_false, and_self, and_true, true_and, and_false,
    false_and, eq_self_iff_true, ↓reduceIte]
  push_cast
  linear_combination (hp28 - hq28)

theorem case_1_0_1 (φ ψ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ) (hφ : IsCocycle3 φ)
    (hψ : IsCocycle3 ψ) (z1 z2 : ℤ) (h1 : φ 1 1 1 - ψ 1 1 1 = z1) (h2 : φ 2 2 2 - ψ 2 2 2 = z2) :
    ∃ z : ℤ, φ 1 0 1 - ψ 1 0 1 = cob2 (nu φ ψ) 1 0 1 + z := by
  refine ⟨0, ?_⟩
  simp only [cob2, tbl, nu, neq, if_true, if_false, and_self, and_true, true_and, and_false,
    false_and, eq_self_iff_true, ↓reduceIte]
  push_cast
  linear_combination 0

theorem case_1_0_2 (φ ψ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ) (hφ : IsCocycle3 φ)
    (hψ : IsCocycle3 ψ) (z1 z2 : ℤ) (h1 : φ 1 1 1 - ψ 1 1 1 = z1) (h2 : φ 2 2 2 - ψ 2 2 2 = z2) :
    ∃ z : ℤ, φ 1 0 2 - ψ 1 0 2 = cob2 (nu φ ψ) 1 0 2 + z := by
  refine ⟨0, ?_⟩
  simp only [cob2, tbl, nu, neq, if_true, if_false, and_self, and_true, true_and, and_false,
    false_and, eq_self_iff_true, ↓reduceIte]
  push_cast
  linear_combination 0

theorem case_1_1_0 (φ ψ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ) (hφ : IsCocycle3 φ)
    (hψ : IsCocycle3 ψ) (z1 z2 : ℤ) (h1 : φ 1 1 1 - ψ 1 1 1 = z1) (h2 : φ 2 2 2 - ψ 2 2 2 = z2) :
    ∃ z : ℤ, φ 1 1 0 - ψ 1 1 0 = cob2 (nu φ ψ) 1 1 0 + z := by
  obtain ⟨p4, hp4⟩ := hφ 0 0 1 1
  obtain ⟨q4, hq4⟩ := hψ 0 0 1 1
  obtain ⟨p8, hp8⟩ := hφ 0 0 2 2
  obtain ⟨q8, hq8⟩ := hψ 0 0 2 2
  obtain ⟨p28, hp28⟩ := hφ 1 0 0 1
  obtain ⟨q28, hq28⟩ := hψ 1 0 0 1
  obtain ⟨p29, hp29⟩ := hφ 1 0 0 2
  obtain ⟨q29, hq29⟩ := hψ 1 0 0 2
  obtain ⟨p40, hp40⟩ := hφ 1 1 1 1
  obtain ⟨q40, hq40⟩ := hψ 1 1 1 1
  obtain ⟨p41, hp41⟩ := hφ 1 1 1 2
  obtain ⟨q41, hq41⟩ := hψ 1 1 1 2
  obtain ⟨p49, hp49⟩ := hφ 1 2 1 1
  obtain ⟨q49, hq49⟩ := hψ 1 2 1 1
  obtain ⟨p53, hp53⟩ := hφ 1 2 2 2
  obtain ⟨q53, hq53⟩ := hψ 1 2 2 2
  refine ⟨(p4 - q4) + 2 * (p8 - q8) + (p28 - q28) - (p29 - q29) + (p40 - q40) - (p41 - q41) + (p49 - q49) + 2 * (p53 - q53) - (z1 + z2), ?_⟩
  simp only [tbl] at hp4 hq4 hp8 hq8 hp28 hq28 hp29 hq29 hp40 hq40 hp41 hq41 hp49 hq49 hp53 hq53
  simp only [cob2, tbl, nu, neq, if_true, if_false, and_self, and_true, true_and, and_false,
    false_and, eq_self_iff_true, ↓reduceIte]
  push_cast
  linear_combination (hp4 - hq4) + 2 * (hp8 - hq8) + (hp28 - hq28) - (hp29 - hq29) + (hp40 - hq40) - (hp41 - hq41) + (hp49 - hq49) + 2 * (hp53 - hq53) - (h1 + h2)

theorem case_1_1_1 (φ ψ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ) (hφ : IsCocycle3 φ)
    (hψ : IsCocycle3 ψ) (z1 z2 : ℤ) (h1 : φ 1 1 1 - ψ 1 1 1 = z1) (h2 : φ 2 2 2 - ψ 2 2 2 = z2) :
    ∃ z : ℤ, φ 1 1 1 - ψ 1 1 1 = cob2 (nu φ ψ) 1 1 1 + z := by
  obtain ⟨p0, hp0⟩ := hφ 0 0 0 0
  obtain ⟨q0, hq0⟩ := hψ 0 0 0 0
  obtain ⟨p4, hp4⟩ := hφ 0 0 1 1
  obtain ⟨q4, hq4⟩ := hψ 0 0 1 1
  obtain ⟨p5, hp5⟩ := hφ 0 0 1 2
  obtain ⟨q5, hq5⟩ := hψ 0 0 1 2
  obtain ⟨p8, hp8⟩ := hφ 0 0 2 2
  obtain ⟨q8, hq8⟩ := hψ 0 0 2 2
  obtain ⟨p28, hp28⟩ := hφ 1 0 0 1
  obtain ⟨q28, hq28⟩ := hψ 1 0 0 1
  obtain ⟨p29, hp29⟩ := hφ 1 0 0 2
  obtain ⟨q29, hq29⟩ := hψ 1 0 0 2
  obtain ⟨p36, hp36⟩ := hφ 1 1 0 0
  obtain ⟨q36, hq36⟩ := hψ 1 1 0 0
  obtain ⟨p40, hp40⟩ := hφ 1 1 1 1
  obtain ⟨q40, hq40⟩ := hψ 1 1 1 1
  obtain ⟨p41, hp41⟩ := hφ 1 1 1 2
  obtain ⟨q41, hq41⟩ := hψ 1 1 1 2
  obtain ⟨p45, hp45⟩ := hφ 1 2 0 0
  obtain ⟨q45, hq45⟩ := hψ 1 2 0 0
  obtain ⟨p49, hp49⟩ := hφ 1 2 1 1
  obtain ⟨q49, hq49⟩ := hψ 1 2 1 1
  obtain ⟨p50, hp50⟩ := hφ 1 2 1 2
  obtain ⟨q50, hq50⟩ := hψ 1 2 1 2
  obtain ⟨p53, hp53⟩ := hφ 1 2 2 2
  obtain ⟨q53, hq53⟩ := hψ 1 2 2 2
  refine ⟨-2 * (p0 - q0) + 2 * (p4 - q4) - (p5 - q5) + 3 * (p8 - q8) + 2 * (p28 - q28) - (p29 - q29) - (p36 - q36) + 2 * (p40 - q40) - (p41 - q41) - (p45 - q45) + 2 * (p49 - q49) - (p50 - q50) + 3 * (p53 - q53) - 2 * (z1 + z2), ?_⟩
  simp only [tbl] at hp0 hq0 hp4 hq4 hp5 hq5 hp8 hq8 hp28 hq28 hp29 hq29 hp36 hq36 hp40 hq40 hp41 hq41 hp45 hq45 hp49 hq49 hp50 hq50 hp53 hq53
  simp only [cob2, tbl, nu, neq, if_true, if_false, and_self, and_true, true_and, and_false,
    false_and, eq_self_iff_true, ↓reduceIte]
  push_cast
  linear_combination -2 * (hp0 - hq0) + 2 * (hp4 - hq4) - (hp5 - hq5) + 3 * (hp8 - hq8) + 2 * (hp28 - hq28) - (hp29 - hq29) - (hp36 - hq36) + 2 * (hp40 - hq40) - (hp41 - hq41) - (hp45 - hq45) + 2 * (hp49 - hq49) - (hp50 - hq50) + 3 * (hp53 - hq53) - 2 * (h1 + h2)

theorem case_1_1_2 (φ ψ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ) (hφ : IsCocycle3 φ)
    (hψ : IsCocycle3 ψ) (z1 z2 : ℤ) (h1 : φ 1 1 1 - ψ 1 1 1 = z1) (h2 : φ 2 2 2 - ψ 2 2 2 = z2) :
    ∃ z : ℤ, φ 1 1 2 - ψ 1 1 2 = cob2 (nu φ ψ) 1 1 2 + z := by
  obtain ⟨p0, hp0⟩ := hφ 0 0 0 0
  obtain ⟨q0, hq0⟩ := hψ 0 0 0 0
  obtain ⟨p4, hp4⟩ := hφ 0 0 1 1
  obtain ⟨q4, hq4⟩ := hψ 0 0 1 1
  obtain ⟨p5, hp5⟩ := hφ 0 0 1 2
  obtain ⟨q5, hq5⟩ := hψ 0 0 1 2
  obtain ⟨p8, hp8⟩ := hφ 0 0 2 2
  obtain ⟨q8, hq8⟩ := hψ 0 0 2 2
  obtain ⟨p28, hp28⟩ := hφ 1 0 0 1
  obtain ⟨q28, hq28⟩ := hψ 1 0 0 1
  obtain ⟨p36, hp36⟩ := hφ 1 1 0 0
  obtain ⟨q36, hq36⟩ := hψ 1 1 0 0
  obtain ⟨p40, hp40⟩ := hφ 1 1 1 1
  obtain ⟨q40, hq40⟩ := hψ 1 1 1 1
  obtain ⟨p41, hp41⟩ := hφ 1 1 1 2
  obtain ⟨q41, hq41⟩ := hψ 1 1 1 2
  obtain ⟨p45, hp45⟩ := hφ 1 2 0 0
  obtain ⟨q45, hq45⟩ := hψ 1 2 0 0
  obtain ⟨p49, hp49⟩ := hφ 1 2 1 1
  obtain ⟨q49, hq49⟩ := hψ 1 2 1 1
  obtain ⟨p50, hp50⟩ := hφ 1 2 1 2
  obtain ⟨q50, hq50⟩ := hψ 1 2 1 2
  obtain ⟨p53, hp53⟩ := hφ 1 2 2 2
  obtain ⟨q53, hq53⟩ := hψ 1 2 2 2
  refine ⟨2 * (p0 - q0) - (p4 - q4) + (p5 - q5) - (p8 - q8) - (p28 - q28) + (p36 - q36) - (p40 - q40) + (p41 - q41) + (p45 - q45) - (p49 - q49) + (p50 - q50) - (p53 - q53) + (z1 + z2), ?_⟩
  simp only [tbl] at hp0 hq0 hp4 hq4 hp5 hq5 hp8 hq8 hp28 hq28 hp36 hq36 hp40 hq40 hp41 hq41 hp45 hq45 hp49 hq49 hp50 hq50 hp53 hq53
  simp only [cob2, tbl, nu, neq, if_true, if_false, and_self, and_true, true_and, and_false,
    false_and, eq_self_iff_true, ↓reduceIte]
  push_cast
  linear_combination 2 * (hp0 - hq0) - (hp4 - hq4) + (hp5 - hq5) - (hp8 - hq8) - (hp28 - hq28) + (hp36 - hq36) - (hp40 - hq40) + (hp41 - hq41) + (hp45 - hq45) - (hp49 - hq49) + (hp50 - hq50) - (hp53 - hq53) + (h1 + h2)

theorem case_1_2_0 (φ ψ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ) (hφ : IsCocycle3 φ)
    (hψ : IsCocycle3 ψ) (z1 z2 : ℤ) (h1 : φ 1 1 1 - ψ 1 1 1 = z1) (h2 : φ 2 2 2 - ψ 2 2 2 = z2) :
    ∃ z : ℤ, φ 1 2 0 - ψ 1 2 0 = cob2 (nu φ ψ) 1 2 0 + z := by
  obtain ⟨p0, hp0⟩ := hφ 0 0 0 0
  obtain ⟨q0, hq0⟩ := hψ 0 0 0 0
  obtain ⟨p4, hp4⟩ := hφ 0 0 1 1
  obtain ⟨q4, hq4⟩ := hψ 0 0 1 1
  obtain ⟨p8, hp8⟩ := hφ 0 0 2 2
  obtain ⟨q8, hq8⟩ := hψ 0 0 2 2
  obtain ⟨p28, hp28⟩ := hφ 1 0 0 1
  obtain ⟨q28, hq28⟩ := hψ 1 0 0 1
  obtain ⟨p29, hp29⟩ := hφ 1 0 0 2
  obtain ⟨q29, hq29⟩ := hψ 1 0 0 2
  obtain ⟨p36, hp36⟩ := hφ 1 1 0 0
  obtain ⟨q36, hq36⟩ := hψ 1 1 0 0
  obtain ⟨p40, hp40⟩ := hφ 1 1 1 1
  obtain ⟨q40, hq40⟩ := hψ 1 1 1 1
  obtain ⟨p41, hp41⟩ := hφ 1 1 1 2
  obtain ⟨q41, hq41⟩ := hψ 1 1 1 2
  obtain ⟨p45, hp45⟩ := hφ 1 2 0 0
  obtain ⟨q45, hq45⟩ := hψ 1 2 0 0
  obtain ⟨p49, hp49⟩ := hφ 1 2 1 1
  obtain ⟨q49, hq49⟩ := hψ 1 2 1 1
  obtain ⟨p53, hp53⟩ := hφ 1 2 2 2
  obtain ⟨q53, hq53⟩ := hψ 1 2 2 2
  refine ⟨(p0 - q0) - (p4 - q4) - 2 * (p8 - q8) - 2 * (p28 - q28) + (p29 - q29) + (p36 - q36) - (p40 - q40) + (p41 - q41) + (p45 - q45) - (p49 - q49) - 2 * (p53 - q53) + (z1 + z2), ?_⟩
  simp only [tbl] at hp0 hq0 hp4 hq4 hp8 hq8 hp28 hq28 hp29 hq29 hp36 hq36 hp40 hq40 hp41 hq41 hp45 hq45 hp49 hq49 hp53 hq53
  simp only [cob2, tbl, nu, neq, if_true, if_false, and_self, and_true, true_and, and_false,
    false_and, eq_self_iff_true, ↓reduceIte]
  push_cast
  linear_combination (hp0 - hq0) - (hp4 - hq4) - 2 * (hp8 - hq8) - 2 * (hp28 - hq28) + (hp29 - hq29) + (hp36 - hq36) - (hp40 - hq40) + (hp41 - hq41) + (hp45 - hq45) - (hp49 - hq49) - 2 * (hp53 - hq53) + (h1 + h2)

theorem case_1_2_1 (φ ψ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ) (hφ : IsCocycle3 φ)
    (hψ : IsCocycle3 ψ) (z1 z2 : ℤ) (h1 : φ 1 1 1 - ψ 1 1 1 = z1) (h2 : φ 2 2 2 - ψ 2 2 2 = z2) :
    ∃ z : ℤ, φ 1 2 1 - ψ 1 2 1 = cob2 (nu φ ψ) 1 2 1 + z := by
  obtain ⟨p0, hp0⟩ := hφ 0 0 0 0
  obtain ⟨q0, hq0⟩ := hψ 0 0 0 0
  obtain ⟨p4, hp4⟩ := hφ 0 0 1 1
  obtain ⟨q4, hq4⟩ := hψ 0 0 1 1
  obtain ⟨p5, hp5⟩ := hφ 0 0 1 2
  obtain ⟨q5, hq5⟩ := hψ 0 0 1 2
  obtain ⟨p8, hp8⟩ := hφ 0 0 2 2
  obtain ⟨q8, hq8⟩ := hψ 0 0 2 2
  obtain ⟨p28, hp28⟩ := hφ 1 0 0 1
  obtain ⟨q28, hq28⟩ := hψ 1 0 0 1
  obtain ⟨p29, hp29⟩ := hφ 1 0 0 2
  obtain ⟨q29, hq29⟩ := hψ 1 0 0 2
  obtain ⟨p36, hp36⟩ := hφ 1 1 0 0
  obtain ⟨q36, hq36⟩ := hψ 1 1 0 0
  obtain ⟨p40, hp40⟩ := hφ 1 1 1 1
  obtain ⟨q40, hq40⟩ := hψ 1 1 1 1
  obtain ⟨p41, hp41⟩ := hφ 1 1 1 2
  obtain ⟨q41, hq41⟩ := hψ 1 1 1 2
  obtain ⟨p45, hp45⟩ := hφ 1 2 0 0
  obtain ⟨q45, hq45⟩ := hψ 1 2 0 0
  obtain ⟨p49, hp49⟩ := hφ 1 2 1 1
  obtain ⟨q49, hq49⟩ := hψ 1 2 1 1
  obtain ⟨p50, hp50⟩ := hφ 1 2 1 2
  obtain ⟨q50, hq50⟩ := hψ 1 2 1 2
  obtain ⟨p53, hp53⟩ := hφ 1 2 2 2
  obtain ⟨q53, hq53⟩ := hψ 1 2 2 2
  refine ⟨2 * (p0 - q0) - (p4 - q4) + (p5 - q5) - 2 * (p8 - q8) - 2 * (p28 - q28) + (p29 - q29) + (p36 - q36) - (p40 - q40) + (p41 - q41) + (p45 - q45) - (p49 - q49) + (p50 - q50) - 2 * (p53 - q53) + (z1 + z2), ?_⟩
  simp only [tbl] at hp0 hq0 hp4 hq4 hp5 hq5 hp8 hq8 hp28 hq28 hp29 hq29 hp36 hq36 hp40 hq40 hp41 hq41 hp45 hq45 hp49 hq49 hp50 hq50 hp53 hq53
  simp only [cob2, tbl, nu, neq, if_true, if_false, and_self, and_true, true_and, and_false,
    false_and, eq_self_iff_true, ↓reduceIte]
  push_cast
  linear_combination 2 * (hp0 - hq0) - (hp4 - hq4) + (hp5 - hq5) - 2 * (hp8 - hq8) - 2 * (hp28 - hq28) + (hp29 - hq29) + (hp36 - hq36) - (hp40 - hq40) + (hp41 - hq41) + (hp45 - hq45) - (hp49 - hq49) + (hp50 - hq50) - 2 * (hp53 - hq53) + (h1 + h2)

theorem case_1_2_2 (φ ψ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ) (hφ : IsCocycle3 φ)
    (hψ : IsCocycle3 ψ) (z1 z2 : ℤ) (h1 : φ 1 1 1 - ψ 1 1 1 = z1) (h2 : φ 2 2 2 - ψ 2 2 2 = z2) :
    ∃ z : ℤ, φ 1 2 2 - ψ 1 2 2 = cob2 (nu φ ψ) 1 2 2 + z := by
  refine ⟨0, ?_⟩
  simp only [cob2, tbl, nu, neq, if_true, if_false, and_self, and_true, true_and, and_false,
    false_and, eq_self_iff_true, ↓reduceIte]
  push_cast
  linear_combination 0

theorem case_2_0_0 (φ ψ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ) (hφ : IsCocycle3 φ)
    (hψ : IsCocycle3 ψ) (z1 z2 : ℤ) (h1 : φ 1 1 1 - ψ 1 1 1 = z1) (h2 : φ 2 2 2 - ψ 2 2 2 = z2) :
    ∃ z : ℤ, φ 2 0 0 - ψ 2 0 0 = cob2 (nu φ ψ) 2 0 0 + z := by
  obtain ⟨p4, hp4⟩ := hφ 0 0 1 1
  obtain ⟨q4, hq4⟩ := hψ 0 0 1 1
  obtain ⟨p8, hp8⟩ := hφ 0 0 2 2
  obtain ⟨q8, hq8⟩ := hψ 0 0 2 2
  obtain ⟨p28, hp28⟩ := hφ 1 0 0 1
  obtain ⟨q28, hq28⟩ := hψ 1 0 0 1
  obtain ⟨p29, hp29⟩ := hφ 1 0 0 2
  obtain ⟨q29, hq29⟩ := hψ 1 0 0 2
  obtain ⟨p36, hp36⟩ := hφ 1 1 0 0
  obtain ⟨q36, hq36⟩ := hψ 1 1 0 0
  obtain ⟨p40, hp40⟩ := hφ 1 1 1 1
  obtain ⟨q40, hq40⟩ := hψ 1 1 1 1
  obtain ⟨p41, hp41⟩ := hφ 1 1 1 2
  obtain ⟨q41, hq41⟩ := hψ 1 1 1 2
  obtain ⟨p49, hp49⟩ := hφ 1 2 1 1
  obtain ⟨q49, hq49⟩ := hψ 1 2 1 1
  obtain ⟨p53, hp53⟩ := hφ 1 2 2 2
  obtain ⟨q53, hq53⟩ := hψ 1 2 2 2
  refine ⟨(p4 - q4) + 2 * (p8 - q8) + 2 * (p28 - q28) - (p29 - q29) - (p36 - q36) + (p40 - q40) - (p41 - q41) + (p49 - q49) + 2 * (p53 - q53) - (z1 + z2), ?_⟩
  simp only [tbl] at hp4 hq4 hp8 hq8 hp28 hq28 hp29 hq29 hp36 hq36 hp40 hq40 hp41 hq41 hp49 hq49 hp53 hq53
  simp only [cob2, tbl, nu, neq, if_true, if_false, and_self, and_true, true_and, and_false,
    false_and, eq_self_iff_true, ↓reduceIte]
  push_cast
  linear_combination (hp4 - hq4) + 2 * (hp8 - hq8) + 2 * (hp28 - hq28) - (hp29 - hq29) - (hp36 - hq36) + (hp40 - hq40) - (hp41 - hq41) + (hp49 - hq49) + 2 * (hp53 - hq53) - (h1 + h2)

theorem case_2_0_1 (φ ψ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ) (hφ : IsCocycle3 φ)
    (hψ : IsCocycle3 ψ) (z1 z2 : ℤ) (h1 : φ 1 1 1 - ψ 1 1 1 = z1) (h2 : φ 2 2 2 - ψ 2 2 2 = z2) :
    ∃ z : ℤ, φ 2 0 1 - ψ 2 0 1 = cob2 (nu φ ψ) 2 0 1 + z := by
  obtain ⟨p4, hp4⟩ := hφ 0 0 1 1
  obtain ⟨q4, hq4⟩ := hψ 0 0 1 1
  obtain ⟨p8, hp8⟩ := hφ 0 0 2 2
  obtain ⟨q8, hq8⟩ := hψ 0 0 2 2
  obtain ⟨p28, hp28⟩ := hφ 1 0 0 1
  obtain ⟨q28, hq28⟩ := hψ 1 0 0 1
  obtain ⟨p29, hp29⟩ := hφ 1 0 0 2
  obtain ⟨q29, hq29⟩ := hψ 1 0 0 2
  obtain ⟨p37, hp37⟩ := hφ 1 1 0 1
  obtain ⟨q37, hq37⟩ := hψ 1 1 0 1
  obtain ⟨p40, hp40⟩ := hφ 1 1 1 1
  obtain ⟨q40, hq40⟩ := hψ 1 1 1 1
  obtain ⟨p41, hp41⟩ := hφ 1 1 1 2
  obtain ⟨q41, hq41⟩ := hψ 1 1 1 2
  obtain ⟨p49, hp49⟩ := hφ 1 2 1 1
  obtain ⟨q49, hq49⟩ := hψ 1 2 1 1
  obtain ⟨p53, hp53⟩ := hφ 1 2 2 2
  obtain ⟨q53, hq53⟩ := hψ 1 2 2 2
  refine ⟨(p4 - q4) + 2 * (p8 - q8) + (p28 - q28) - (p29 - q29) - (p37 - q37) + (p40 - q40) - (p41 - q41) + (p49 - q49) + 2 * (p53 - q53) - (z1 + z2), ?_⟩
  simp only [tbl] at hp4 hq4 hp8 hq8 hp28 hq28 hp29 hq29 hp37 hq37 hp40 hq40 hp41 hq41 hp49 hq49 hp53 hq53
  simp only [cob2, tbl, nu, neq, if_true, if_false, and_self, and_true, true_and, and_false,
    false_and, eq_self_iff_true, ↓reduceIte]
  push_cast
  linear_combination (hp4 - hq4) + 2 * (hp8 - hq8) + (hp28 - hq28) - (hp29 - hq29) - (hp37 - hq37) + (hp40 - hq40) - (hp41 - hq41) + (hp49 - hq49) + 2 * (hp53 - hq53) - (h1 + h2)

theorem case_2_0_2 (φ ψ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ) (hφ : IsCocycle3 φ)
    (hψ : IsCocycle3 ψ) (z1 z2 : ℤ) (h1 : φ 1 1 1 - ψ 1 1 1 = z1) (h2 : φ 2 2 2 - ψ 2 2 2 = z2) :
    ∃ z : ℤ, φ 2 0 2 - ψ 2 0 2 = cob2 (nu φ ψ) 2 0 2 + z := by
  obtain ⟨p4, hp4⟩ := hφ 0 0 1 1
  obtain ⟨q4, hq4⟩ := hψ 0 0 1 1
  obtain ⟨p8, hp8⟩ := hφ 0 0 2 2
  obtain ⟨q8, hq8⟩ := hψ 0 0 2 2
  obtain ⟨p28, hp28⟩ := hφ 1 0 0 1
  obtain ⟨q28, hq28⟩ := hψ 1 0 0 1
  obtain ⟨p29, hp29⟩ := hφ 1 0 0 2
  obtain ⟨q29, hq29⟩ := hψ 1 0 0 2
  obtain ⟨p38, hp38⟩ := hφ 1 1 0 2
  obtain ⟨q38, hq38⟩ := hψ 1 1 0 2
  obtain ⟨p40, hp40⟩ := hφ 1 1 1 1
  obtain ⟨q40, hq40⟩ := hψ 1 1 1 1
  obtain ⟨p41, hp41⟩ := hφ 1 1 1 2
  obtain ⟨q41, hq41⟩ := hψ 1 1 1 2
  obtain ⟨p49, hp49⟩ := hφ 1 2 1 1
  obtain ⟨q49, hq49⟩ := hψ 1 2 1 1
  obtain ⟨p53, hp53⟩ := hφ 1 2 2 2
  obtain ⟨q53, hq53⟩ := hψ 1 2 2 2
  refine ⟨(p4 - q4) + 2 * (p8 - q8) + (p28 - q28) - (p29 - q29) - (p38 - q38) + (p40 - q40) - (p41 - q41) + (p49 - q49) + 2 * (p53 - q53) - (z1 + z2), ?_⟩
  simp only [tbl] at hp4 hq4 hp8 hq8 hp28 hq28 hp29 hq29 hp38 hq38 hp40 hq40 hp41 hq41 hp49 hq49 hp53 hq53
  simp only [cob2, tbl, nu, neq, if_true, if_false, and_self, and_true, true_and, and_false,
    false_and, eq_self_iff_true, ↓reduceIte]
  push_cast
  linear_combination (hp4 - hq4) + 2 * (hp8 - hq8) + (hp28 - hq28) - (hp29 - hq29) - (hp38 - hq38) + (hp40 - hq40) - (hp41 - hq41) + (hp49 - hq49) + 2 * (hp53 - hq53) - (h1 + h2)

theorem case_2_1_0 (φ ψ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ) (hφ : IsCocycle3 φ)
    (hψ : IsCocycle3 ψ) (z1 z2 : ℤ) (h1 : φ 1 1 1 - ψ 1 1 1 = z1) (h2 : φ 2 2 2 - ψ 2 2 2 = z2) :
    ∃ z : ℤ, φ 2 1 0 - ψ 2 1 0 = cob2 (nu φ ψ) 2 1 0 + z := by
  obtain ⟨p0, hp0⟩ := hφ 0 0 0 0
  obtain ⟨q0, hq0⟩ := hψ 0 0 0 0
  obtain ⟨p28, hp28⟩ := hφ 1 0 0 1
  obtain ⟨q28, hq28⟩ := hψ 1 0 0 1
  obtain ⟨p36, hp36⟩ := hφ 1 1 0 0
  obtain ⟨q36, hq36⟩ := hψ 1 1 0 0
  obtain ⟨p39, hp39⟩ := hφ 1 1 1 0
  obtain ⟨q39, hq39⟩ := hψ 1 1 1 0
  obtain ⟨p45, hp45⟩ := hφ 1 2 0 0
  obtain ⟨q45, hq45⟩ := hψ 1 2 0 0
  refine ⟨(p0 - q0) - (p28 - q28) + (p36 - q36) - (p39 - q39) + (p45 - q45), ?_⟩
  simp only [tbl] at hp0 hq0 hp28 hq28 hp36 hq36 hp39 hq39 hp45 hq45
  simp only [cob2, tbl, nu, neq, if_true, if_false, and_self, and_true, true_and, and_false,
    false_and, eq_self_iff_true, ↓reduceIte]
  push_cast
  linear_combination (hp0 - hq0) - (hp28 - hq28) + (hp36 - hq36) - (hp39 - hq39) + (hp45 - hq45)

theorem case_2_1_1 (φ ψ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ) (hφ : IsCocycle3 φ)
    (hψ : IsCocycle3 ψ) (z1 z2 : ℤ) (h1 : φ 1 1 1 - ψ 1 1 1 = z1) (h2 : φ 2 2 2 - ψ 2 2 2 = z2) :
    ∃ z : ℤ, φ 2 1 1 - ψ 2 1 1 = cob2 (nu φ ψ) 2 1 1 + z := by
  obtain ⟨p0, hp0⟩ := hφ 0 0 0 0
  obtain ⟨q0, hq0⟩ := hψ 0 0 0 0
  obtain ⟨p4, hp4⟩ := hφ 0 0 1 1
  obtain ⟨q4, hq4⟩ := hψ 0 0 1 1
  obtain ⟨p5, hp5⟩ := hφ 0 0 1 2
  obtain ⟨q5, hq5⟩ := hψ 0 0 1 2
  obtain ⟨p8, hp8⟩ := hφ 0 0 2 2
  obtain ⟨q8, hq8⟩ := hψ 0 0 2 2
  obtain ⟨p28, hp28⟩ := hφ 1 0 0 1
  obtain ⟨q28, hq28⟩ := hψ 1 0 0 1
  obtain ⟨p36, hp36⟩ := hφ 1 1 0 0
  obtain ⟨q36, hq36⟩ := hψ 1 1 0 0
  obtain ⟨p40, hp40⟩ := hφ 1 1 1 1
  obtain ⟨q40, hq40⟩ := hψ 1 1 1 1
  obtain ⟨p41, hp41⟩ := hφ 1 1 1 2
  obtain ⟨q41, hq41⟩ := hψ 1 1 1 2
  obtain ⟨p45, hp45⟩ := hφ 1 2 0 0
  obtain ⟨q45, hq45⟩ := hψ 1 2 0 0
  obtain ⟨p49, hp49⟩ := hφ 1 2 1 1
  obtain ⟨q49, hq49⟩ := hψ 1 2 1 1
  obtain ⟨p50, hp50⟩ := hφ 1 2 1 2
  obtain ⟨q50, hq50⟩ := hψ 1 2 1 2
  obtain ⟨p53, hp53⟩ := hφ 1 2 2 2
  obtain ⟨q53, hq53⟩ := hψ 1 2 2 2
  refine ⟨-2 * (p0 - q0) + 2 * (p4 - q4) - (p5 - q5) + 2 * (p8 - q8) + (p28 - q28) - (p36 - q36) + (p40 - q40) - (p41 - q41) - (p45 - q45) + 2 * (p49 - q49) - (p50 - q50) + 2 * (p53 - q53) - (z1 + z2), ?_⟩
  simp only [tbl] at hp0 hq0 hp4 hq4 hp5 hq5 hp8 hq8 hp28 hq28 hp36 hq36 hp40 hq40 hp41 hq41 hp45 hq45 hp49 hq49 hp50 hq50 hp53 hq53
  simp only [cob2, tbl, nu, neq, if_true, if_false, and_self, and_true, true_and, and_false,
    false_and, eq_self_iff_true, ↓reduceIte]
  push_cast
  linear_combination -2 * (hp0 - hq0) + 2 * (hp4 - hq4) - (hp5 - hq5) + 2 * (hp8 - hq8) + (hp28 - hq28) - (hp36 - hq36) + (hp40 - hq40) - (hp41 - hq41) - (hp45 - hq45) + 2 * (hp49 - hq49) - (hp50 - hq50) + 2 * (hp53 - hq53) - (h1 + h2)

theorem case_2_1_2 (φ ψ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ) (hφ : IsCocycle3 φ)
    (hψ : IsCocycle3 ψ) (z1 z2 : ℤ) (h1 : φ 1 1 1 - ψ 1 1 1 = z1) (h2 : φ 2 2 2 - ψ 2 2 2 = z2) :
    ∃ z : ℤ, φ 2 1 2 - ψ 2 1 2 = cob2 (nu φ ψ) 2 1 2 + z := by
  refine ⟨0, ?_⟩
  simp only [cob2, tbl, nu, neq, if_true, if_false, and_self, and_true, true_and, and_false,
    false_and, eq_self_iff_true, ↓reduceIte]
  push_cast
  linear_combination 0

theorem case_2_2_0 (φ ψ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ) (hφ : IsCocycle3 φ)
    (hψ : IsCocycle3 ψ) (z1 z2 : ℤ) (h1 : φ 1 1 1 - ψ 1 1 1 = z1) (h2 : φ 2 2 2 - ψ 2 2 2 = z2) :
    ∃ z : ℤ, φ 2 2 0 - ψ 2 2 0 = cob2 (nu φ ψ) 2 2 0 + z := by
  obtain ⟨p0, hp0⟩ := hφ 0 0 0 0
  obtain ⟨q0, hq0⟩ := hψ 0 0 0 0
  obtain ⟨p4, hp4⟩ := hφ 0 0 1 1
  obtain ⟨q4, hq4⟩ := hψ 0 0 1 1
  obtain ⟨p8, hp8⟩ := hφ 0 0 2 2
  obtain ⟨q8, hq8⟩ := hψ 0 0 2 2
  obtain ⟨p28, hp28⟩ := hφ 1 0 0 1
  obtain ⟨q28, hq28⟩ := hψ 1 0 0 1
  obtain ⟨p29, hp29⟩ := hφ 1 0 0 2
  obtain ⟨q29, hq29⟩ := hψ 1 0 0 2
  obtain ⟨p36, hp36⟩ := hφ 1 1 0 0
  obtain ⟨q36, hq36⟩ := hψ 1 1 0 0
  obtain ⟨p40, hp40⟩ := hφ 1 1 1 1
  obtain ⟨q40, hq40⟩ := hψ 1 1 1 1
  obtain ⟨p41, hp41⟩ := hφ 1 1 1 2
  obtain ⟨q41, hq41⟩ := hψ 1 1 1 2
  obtain ⟨p42, hp42⟩ := hφ 1 1 2 0
  obtain ⟨q42, hq42⟩ := hψ 1 1 2 0
  obtain ⟨p45, hp45⟩ := hφ 1 2 0 0
  obtain ⟨q45, hq45⟩ := hψ 1 2 0 0
  obtain ⟨p49, hp49⟩ := hφ 1 2 1 1
  obtain ⟨q49, hq49⟩ := hψ 1 2 1 1
  obtain ⟨p53, hp53⟩ := hφ 1 2 2 2
  obtain ⟨q53, hq53⟩ := hψ 1 2 2 2
  refine ⟨(p0 - q0) - (p4 - q4) - 2 * (p8 - q8) - (p28 - q28) + (p29 - q29) + (p36 - q36) - (p40 - q40) + (p41 - q41) - (p42 - q42) + (p45 - q45) - (p49 - q49) - 2 * (p53 - q53) + (z1 + z2), ?_⟩
  simp only [tbl] at hp0 hq0 hp4 hq4 hp8 hq8 hp28 hq28 hp29 hq29 hp36 hq36 hp40 hq40 hp41 hq41 hp42 hq42 hp45 hq45 hp49 hq49 hp53 hq53
  simp only [cob2, tbl, nu, neq, if_true, if_false, and_self, and_true, true_and, and_false,
    false_and, eq_self_iff_true, ↓reduceIte]
  push_cast
  linear_combination (hp0 - hq0) - (hp4 - hq4) - 2 * (hp8 - hq8) - (hp28 - hq28) + (hp29 - hq29) + (hp36 - hq36) - (hp40 - hq40) + (hp41 - hq41) - (hp42 - hq42) + (hp45 - hq45) - (hp49 - hq49) - 2 * (hp53 - hq53) + (h1 + h2)

theorem case_2_2_1 (φ ψ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ) (hφ : IsCocycle3 φ)
    (hψ : IsCocycle3 ψ) (z1 z2 : ℤ) (h1 : φ 1 1 1 - ψ 1 1 1 = z1) (h2 : φ 2 2 2 - ψ 2 2 2 = z2) :
    ∃ z : ℤ, φ 2 2 1 - ψ 2 2 1 = cob2 (nu φ ψ) 2 2 1 + z := by
  obtain ⟨p0, hp0⟩ := hφ 0 0 0 0
  obtain ⟨q0, hq0⟩ := hψ 0 0 0 0
  obtain ⟨p4, hp4⟩ := hφ 0 0 1 1
  obtain ⟨q4, hq4⟩ := hψ 0 0 1 1
  obtain ⟨p5, hp5⟩ := hφ 0 0 1 2
  obtain ⟨q5, hq5⟩ := hψ 0 0 1 2
  obtain ⟨p8, hp8⟩ := hφ 0 0 2 2
  obtain ⟨q8, hq8⟩ := hψ 0 0 2 2
  obtain ⟨p28, hp28⟩ := hφ 1 0 0 1
  obtain ⟨q28, hq28⟩ := hψ 1 0 0 1
  obtain ⟨p29, hp29⟩ := hφ 1 0 0 2
  obtain ⟨q29, hq29⟩ := hψ 1 0 0 2
  obtain ⟨p36, hp36⟩ := hφ 1 1 0 0
  obtain ⟨q36, hq36⟩ := hψ 1 1 0 0
  obtain ⟨p40, hp40⟩ := hφ 1 1 1 1
  obtain ⟨q40, hq40⟩ := hψ 1 1 1 1
  obtain ⟨p41, hp41⟩ := hφ 1 1 1 2
  obtain ⟨q41, hq41⟩ := hψ 1 1 1 2
  obtain ⟨p43, hp43⟩ := hφ 1 1 2 1
  obtain ⟨q43, hq43⟩ := hψ 1 1 2 1
  obtain ⟨p45, hp45⟩ := hφ 1 2 0 0
  obtain ⟨q45, hq45⟩ := hψ 1 2 0 0
  obtain ⟨p49, hp49⟩ := hφ 1 2 1 1
  obtain ⟨q49, hq49⟩ := hψ 1 2 1 1
  obtain ⟨p50, hp50⟩ := hφ 1 2 1 2
  obtain ⟨q50, hq50⟩ := hψ 1 2 1 2
  obtain ⟨p53, hp53⟩ := hφ 1 2 2 2
  obtain ⟨q53, hq53⟩ := hψ 1 2 2 2
  refine ⟨4 * (p0 - q0) - 3 * (p4 - q4) + 2 * (p5 - q5) - 5 * (p8 - q8) - 4 * (p28 - q28) + 2 * (p29 - q29) + 2 * (p36 - q36) - 3 * (p40 - q40) + 3 * (p41 - q41) - (p43 - q43) + 2 * (p45 - q45) - 3 * (p49 - q49) + 2 * (p50 - q50) - 5 * (p53 - q53) + 3 * (z1 + z2), ?_⟩
  simp only [tbl] at hp0 hq0 hp4 hq4 hp5 hq5 hp8 hq8 hp28 hq28 hp29 hq29 hp36 hq36 hp40 hq40 hp41 hq41 hp43 hq43 hp45 hq45 hp49 hq49 hp50 hq50 hp53 hq53
  simp only [cob2, tbl, nu, neq, if_true, if_false, and_self, and_true, true_and, and_false,
    false_and, eq_self_iff_true, ↓reduceIte]
  push_cast
  linear_combination 4 * (hp0 - hq0) - 3 * (hp4 - hq4) + 2 * (hp5 - hq5) - 5 * (hp8 - hq8) - 4 * (hp28 - hq28) + 2 * (hp29 - hq29) + 2 * (hp36 - hq36) - 3 * (hp40 - hq40) + 3 * (hp41 - hq41) - (hp43 - hq43) + 2 * (hp45 - hq45) - 3 * (hp49 - hq49) + 2 * (hp50 - hq50) - 5 * (hp53 - hq53) + 3 * (h1 + h2)

theorem case_2_2_2 (φ ψ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ) (hφ : IsCocycle3 φ)
    (hψ : IsCocycle3 ψ) (z1 z2 : ℤ) (h1 : φ 1 1 1 - ψ 1 1 1 = z1) (h2 : φ 2 2 2 - ψ 2 2 2 = z2) :
    ∃ z : ℤ, φ 2 2 2 - ψ 2 2 2 = cob2 (nu φ ψ) 2 2 2 + z := by
  refine ⟨0, ?_⟩
  simp only [cob2, tbl, nu, neq, if_true, if_false, and_self, and_true, true_and, and_false,
    false_and, eq_self_iff_true, ↓reduceIte]
  push_cast
  linear_combination 0

theorem three (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  revert a
  decide

end OMA.P_mo_478508_R1_H1

open OMA.S_mo_478508 OMA.P_mo_478508_R1_H1 in
theorem OMA.solution : OMA.R_mo_478508_R1.H1 := by
  refine ⟨{(1, 1, 1), (2, 2, 2)}, by decide, ?_⟩
  intro φ ψ hφ hψ hS
  obtain ⟨z1, hz1⟩ := hS (1, 1, 1) (by simp)
  obtain ⟨z2, hz2⟩ := hS (2, 2, 2) (by simp)
  have h1 : φ 1 1 1 - ψ 1 1 1 = z1 := hz1
  have h2 : φ 2 2 2 - ψ 2 2 2 = z2 := hz2
  refine ⟨nu φ ψ, ?_⟩
  intro a b c
  rcases three a with rfl | rfl | rfl <;> rcases three b with rfl | rfl | rfl <;>
    rcases three c with rfl | rfl | rfl
  · exact case_0_0_0 φ ψ hφ hψ z1 z2 h1 h2
  · exact case_0_0_1 φ ψ hφ hψ z1 z2 h1 h2
  · exact case_0_0_2 φ ψ hφ hψ z1 z2 h1 h2
  · exact case_0_1_0 φ ψ hφ hψ z1 z2 h1 h2
  · exact case_0_1_1 φ ψ hφ hψ z1 z2 h1 h2
  · exact case_0_1_2 φ ψ hφ hψ z1 z2 h1 h2
  · exact case_0_2_0 φ ψ hφ hψ z1 z2 h1 h2
  · exact case_0_2_1 φ ψ hφ hψ z1 z2 h1 h2
  · exact case_0_2_2 φ ψ hφ hψ z1 z2 h1 h2
  · exact case_1_0_0 φ ψ hφ hψ z1 z2 h1 h2
  · exact case_1_0_1 φ ψ hφ hψ z1 z2 h1 h2
  · exact case_1_0_2 φ ψ hφ hψ z1 z2 h1 h2
  · exact case_1_1_0 φ ψ hφ hψ z1 z2 h1 h2
  · exact case_1_1_1 φ ψ hφ hψ z1 z2 h1 h2
  · exact case_1_1_2 φ ψ hφ hψ z1 z2 h1 h2
  · exact case_1_2_0 φ ψ hφ hψ z1 z2 h1 h2
  · exact case_1_2_1 φ ψ hφ hψ z1 z2 h1 h2
  · exact case_1_2_2 φ ψ hφ hψ z1 z2 h1 h2
  · exact case_2_0_0 φ ψ hφ hψ z1 z2 h1 h2
  · exact case_2_0_1 φ ψ hφ hψ z1 z2 h1 h2
  · exact case_2_0_2 φ ψ hφ hψ z1 z2 h1 h2
  · exact case_2_1_0 φ ψ hφ hψ z1 z2 h1 h2
  · exact case_2_1_1 φ ψ hφ hψ z1 z2 h1 h2
  · exact case_2_1_2 φ ψ hφ hψ z1 z2 h1 h2
  · exact case_2_2_0 φ ψ hφ hψ z1 z2 h1 h2
  · exact case_2_2_1 φ ψ hφ hψ z1 z2 h1 h2
  · exact case_2_2_2 φ ψ hφ hψ z1 z2 h1 h2
