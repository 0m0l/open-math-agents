import OMAStatements.S_arxiv_2002_03417
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_03417.main := by
  intro g n hg hgn
  obtain ⟨a, rfl⟩ : ∃ a, g = a + 2 := ⟨g - 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, n = a + 2 + b := ⟨n - (a + 2), by omega⟩
  have e1 : a + 2 + b - 2 = a + b := by omega
  have e2 : a + 2 - 1 = a + 1 := by omega
  have e3 : a + 2 - 2 = a := by omega
  have e4 : a + 2 + b - 1 = a + b + 1 := by omega
  rw [e1, e2, e3, e4]
  have h1 := Nat.add_one_mul_choose_eq (a + b) a
  have h2 : (a + b + 1).choose (a + 1) = (a + b).choose a + (a + b).choose (a + 1) :=
    Nat.choose_succ_succ (a + b) a
  have hpos : 0 < (a + b + 1).choose (a + 1) := Nat.choose_pos (by omega)
  have q1 : ((a + b + 1 : ℕ) : ℚ) * ((a + b).choose a : ℚ)
      = ((a + b + 1).choose (a + 1) : ℚ) * ((a + 1 : ℕ) : ℚ) := by
    exact_mod_cast h1
  have q2 : ((a + b + 1).choose (a + 1) : ℚ) = ((a + b).choose a : ℚ) + ((a + b).choose (a + 1) : ℚ) := by
    exact_mod_cast h2
  have qp : (0 : ℚ) < ((a + b + 1).choose (a + 1) : ℚ) := by exact_mod_cast hpos
  push_cast at q1 ⊢
  have hn : ((a : ℚ) + 2 + b - 1) ≠ 0 := by
    have : (0:ℚ) ≤ a := by positivity
    have : (0:ℚ) ≤ b := by positivity
    linarith
  rw [div_eq_iff qp.ne']
  field_simp
  linear_combination q1 - (2 * (a:ℚ) + 2 * (b:ℚ) + 2) * q2
