import OMAStatements.S_mo_212557
open OMA.S_mo_212557 Finset Matrix Real

theorem OMA.solution : type_of% @OMA.S_mo_212557.main := by
  intro p _ hp i j k hi hj hk hij hjk hik
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hcinj : ∀ {u v : ℕ}, u ∈ Icc 1 ((p - 1) / 2) → v ∈ Icc 1 ((p - 1) / 2) →
      u ≠ v → 2 * cos (2 * π * u / p) ≠ 2 * cos (2 * π * v / p) := by
    intro u v hu hv huv h
    have hm : ∀ {t : ℕ}, t ∈ Icc 1 ((p - 1) / 2) → 2 * π * t / p ∈ Set.Icc 0 π := by
      intro t ht; rw [mem_Icc] at ht
      have h2t : (2 * t : ℝ) ≤ p := by exact_mod_cast (by omega : 2 * t ≤ p)
      exact ⟨by positivity, (div_le_iff₀ hp0).2 (by nlinarith [pi_pos])⟩
    have hEq := Real.injOn_cos (hm hu) (hm hv) (by linarith)
    apply huv; exact_mod_cast (by field_simp at hEq; nlinarith [pi_pos, hEq] : (u : ℝ) = v)
  have ha : ∀ t : ℕ, a p t = (2 * cos (2 * π * t / p)) ^ 2 - 4 := fun t => by
    unfold a; rw [show 4 * π * t / p = 2 * (2 * π * t / p) by ring, Real.cos_two_mul]; ring
  have hprod : (2 * cos (2 * π * i / p) - 2 * cos (2 * π * j / p)) *
      (2 * cos (2 * π * j / p) - 2 * cos (2 * π * k / p)) *
      (2 * cos (2 * π * i / p) - 2 * cos (2 * π * k / p)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.2 (hcinj hi hj hij)) (sub_ne_zero.2 (hcinj hj hk hjk)))
      (sub_ne_zero.2 (hcinj hi hk hik))
  intro h; apply hprod
  rw [det_fin_three] at h
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one,
    cons_val_two, empty_val', cons_val_fin_one, head_cons,
    tail_cons, head_fin_const, ha, b] at h
  linear_combination h
