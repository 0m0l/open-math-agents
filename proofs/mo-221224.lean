import OMAStatements.S_mo_221224
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_221224.main := by
  have key : ∀ (n : ℕ) (w c h : Fin n → ℝ),
      ∑ i : Fin n, w i * c i * h i = 0 →
      ∑ i : Fin n, w i * (c i + h i) ^ 2 =
        ∑ i : Fin n, w i * c i ^ 2 + ∑ i : Fin n, w i * h i ^ 2 := by
    intro n w c h H
    have : ∀ i, w i * (c i + h i) ^ 2 = w i * c i ^ 2 + w i * h i ^ 2 + 2 * (w i * c i * h i) := by
      intro i; ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, H]
    ring
  have pos : ∀ (n : ℕ) (w h : Fin n → ℝ), (∀ i, 0 < w i) → h ≠ 0 → 0 < ∑ i, w i * h i ^ 2 := by
    intro n w h hw hh
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hh
    refine Finset.sum_pos' (fun i _ => mul_nonneg (hw i).le (sq_nonneg _)) ⟨j, Finset.mem_univ _, ?_⟩
    exact mul_pos (hw j) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hj)))
  refine ⟨?_, ?_, ?_, key⟩
  · intro n hn w c hw hc W
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hW : 0 < W := Finset.sum_pos (fun i _ => inv_pos.2 (hw i)) Finset.univ_nonempty
    set d : Fin n → ℝ := fun i => (w i)⁻¹ / W with hd
    have hds : ∑ i, d i = 1 := by
      simp only [hd]
      rw [← Finset.sum_div]
      exact div_self hW.ne'
    have hwd : ∀ i, w i * d i = W⁻¹ := by
      intro i
      simp only [hd]
      have := (hw i).ne'
      field_simp
    have horth : ∑ i, w i * d i * (c i - d i) = 0 := by
      simp_rw [hwd]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hc, hds]
      ring
    have h1 := key n w d (fun i => c i - d i) horth
    have h2 : ∑ i, w i * d i ^ 2 = W⁻¹ := by
      have : ∀ i, w i * d i ^ 2 = W⁻¹ * d i := by
        intro i; rw [← hwd i]; ring
      simp_rw [this]
      rw [← Finset.mul_sum, hds, mul_one]
    have h3 : ∀ i, d i + (c i - d i) = c i := fun i => by ring
    simp only [h3, h2] at h1
    have h4 : 0 ≤ ∑ i, w i * (c i - d i) ^ 2 :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))
    refine ⟨by linarith, ?_, ?_⟩
    · intro he i
      by_contra hne
      have := pos n w (fun i => c i - d i) hw (fun h => hne (sub_eq_zero.1 (congrFun h i)))
      linarith
    · intro he
      have : c = d := funext he
      rw [this, h2]
  · intro n w x y lam hw hl h hh
    have horth : ∑ i, w i * (x i - y i) * h i = 0 := by
      simp_rw [hl]
      rw [← Finset.mul_sum, hh, mul_zero]
    have h1 := key n w (fun i => x i - y i) h horth
    have h3 : ∀ i, x i + h i - y i = x i - y i + h i := fun i => by ring
    simp only [h3]
    refine ⟨h1, fun hne => ?_⟩
    have := pos n w h hw hne
    linarith
  · intro n hn lam Z
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine ⟨fun t => Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty, ?_, ?_⟩
    · intro hl t₁ t₂ ht
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => ?_)
      apply Real.exp_lt_exp.2
      have := mul_lt_mul_of_pos_right ht (hl i)
      linarith
    · intro t₁ t₂
      simp only [Z]
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_le_sum (fun i _ => ?_)
      have e : ∀ t : ℝ, Real.exp (-t * lam i) = Real.exp (-(t/2) * lam i) ^ 2 := by
        intro t; rw [sq, ← Real.exp_add]; congr 1; ring
      have m : Real.exp (-((t₁ + t₂) / 2) * lam i) = Real.exp (-(t₁/2) * lam i) * Real.exp (-(t₂/2) * lam i) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [m, e t₁, e t₂]
      nlinarith [sq_nonneg (Real.exp (-(t₁/2) * lam i) - Real.exp (-(t₂/2) * lam i))]
