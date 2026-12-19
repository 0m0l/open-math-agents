import OMAStatements.S_arxiv_2303_13398
import Mathlib

open OMA.S_arxiv_2303_13398

theorem OMA.key (r : ℕ) (a b c d : ℤ) (φ : ℝ → ℝ → ℂ) (p q : ℝ) :
    magneticTranslate r c d (magneticTranslate r a b φ) p q
      = phase r ^ (a * d - b * c) * magneticTranslate r (a + c) (b + d) φ p q := by
  have hN : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
  have hNc : (2 * (r : ℂ) + 1) ≠ 0 := by exact_mod_cast hN
  unfold magneticTranslate phase
  have h1 : p + (c : ℝ) / (2 * (r : ℝ) + 1) + (a : ℝ) / (2 * (r : ℝ) + 1)
      = p + ((a + c : ℤ) : ℝ) / (2 * (r : ℝ) + 1) := by push_cast; ring
  have h2 : q + (d : ℝ) / (2 * (r : ℝ) + 1) + (b : ℝ) / (2 * (r : ℝ) + 1)
      = q + ((b + d : ℤ) : ℝ) / (2 * (r : ℝ) + 1) := by push_cast; ring
  rw [h1, h2, ← Complex.exp_int_mul, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  field_simp
  ring

theorem OMA.lin (r : ℕ) (a b c d : ℤ) (φ : ℝ → ℝ → ℂ) (p q : ℝ) :
    magneticTranslate r c d (curve r a b φ) p q
      = -(magneticTranslate r c d (magneticTranslate r a b φ) p q
          + magneticTranslate r c d (magneticTranslate r (-a) (-b) φ) p q) := by
  unfold curve magneticTranslate
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_13398.main := by
  intro r a b c d φ p q
  have e1 : curve r c d (curve r a b φ) p q
      = -(magneticTranslate r c d (curve r a b φ) p q
          + magneticTranslate r (-c) (-d) (curve r a b φ) p q) := rfl
  rw [e1, OMA.lin, OMA.lin, OMA.key, OMA.key, OMA.key, OMA.key]
  unfold curve
  have i1 : -a + c = -(a - c) := by ring
  have i2 : -b + d = -(b - d) := by ring
  have i3 : a + -c = a - c := by ring
  have i4 : b + -d = b - d := by ring
  have i5 : -a + -c = -(a + c) := by ring
  have i6 : -b + -d = -(b + d) := by ring
  have j1 : -a * d - -b * c = b * c - a * d := by ring
  have j2 : a * -d - b * -c = b * c - a * d := by ring
  have j3 : -a * -d - -b * -c = a * d - b * c := by ring
  rw [i1, i2, i3, i4, i5, i6, j1, j2, j3]
  ring
