import OMAStatements.S_mo_212557
import Mathlib

open OMA.S_mo_212557

theorem OMA.solution : type_of% @OMA.S_mo_212557.main := by
  intro p _ hp i j k hi hj hk hij hjk hik
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hcinj : ∀ {u v : ℕ}, u ∈ Finset.Icc 1 ((p - 1) / 2) → v ∈ Finset.Icc 1 ((p - 1) / 2) →
      u ≠ v → 2 * Real.cos (2 * Real.pi * u / p) ≠ 2 * Real.cos (2 * Real.pi * v / p) := by
    intro u v hu hv huv h
    have hm : ∀ {t : ℕ}, t ∈ Finset.Icc 1 ((p - 1) / 2) → 2 * Real.pi * t / p ∈ Set.Icc 0 Real.pi := by
      intro t ht; rw [Finset.mem_Icc] at ht
      have h2t : (2 * t : ℝ) ≤ p := by exact_mod_cast (by omega : 2 * t ≤ p)
      exact ⟨by positivity, (div_le_iff₀ hp0).2 (by nlinarith [Real.pi_pos])⟩
    have hEq := Real.injOn_cos (hm hu) (hm hv) (by linarith)
    apply huv; exact_mod_cast (by field_simp at hEq; nlinarith [Real.pi_pos, hEq] : (u : ℝ) = v)
  have ha : ∀ t : ℕ, a p t = (2 * Real.cos (2 * Real.pi * t / p)) ^ 2 - 4 := fun t => by
    unfold a; rw [show 4 * Real.pi * t / p = 2 * (2 * Real.pi * t / p) by ring, Real.cos_two_mul]; ring
  have hprod : (2 * Real.cos (2 * Real.pi * i / p) - 2 * Real.cos (2 * Real.pi * j / p)) *
      (2 * Real.cos (2 * Real.pi * j / p) - 2 * Real.cos (2 * Real.pi * k / p)) *
      (2 * Real.cos (2 * Real.pi * i / p) - 2 * Real.cos (2 * Real.pi * k / p)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.2 (hcinj hi hj hij)) (sub_ne_zero.2 (hcinj hj hk hjk)))
      (sub_ne_zero.2 (hcinj hi hk hik))
  intro h; apply hprod
  rw [Matrix.det_fin_three] at h
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
    Matrix.tail_cons, Matrix.head_fin_const, ha, b] at h
  linear_combination h
