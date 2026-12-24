import OMAStatements.S_mo_356455

open OMA.S_mo_356455

theorem OMA.solution : type_of% @OMA.S_mo_356455.main := by
  refine ⟨pow_succ, ?_, ?_, ?_, ?_⟩
  · intro cap r α M hr hα f g hf hg hrec i k hk
    set B := 2 * M / (r - 1)
    have hM := (abs_nonneg (f 0)).trans (hf 0)
    have hB : 0 ≤ B := div_nonneg (by linarith) (by linarith)
    have hBr : B * (r - 1) = 2 * M := div_mul_cancel₀ _ (by linarith)
    have hst j (hj : j < cap) (hp : |if j = 0 then 0 else g j - g (j - 1)| ≤ B) :
        |g (j + 1) - g j| ≤ B := by
      have he := congrArg abs (hrec j hj)
      rw [abs_mul, abs_of_pos (by linarith : 0 < r)] at he
      have := abs_add_le (α * g j - f j) (if j = 0 then 0 else g j - g (j - 1))
      have := abs_sub (α * g j) (f j)
      have := hf j
      have : |α * g j| ≤ M := by
        rw [abs_mul, abs_of_pos hα]
        exact mul_comm α _ ▸ (le_div_iff₀ hα).1 (hg j)
      nlinarith
    have hadj j : j < cap → |g (j + 1) - g j| ≤ B := by
      induction j with
      | zero => exact fun hj => hst 0 hj (by simp [hB])
      | succ j ih => exact fun hj => hst (j + 1) hj (by simpa using ih (by omega))
    induction k with
    | zero => simp
    | succ k ih =>
      have := ih (by omega)
      have := hadj (i + k) (by omega)
      calc _ = |(g (i + k + 1) - g (i + k)) + (g (i + k) - g i)| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (by push_cast; linarith)
  · intro r j p h
    suffices ∀ x p, evolve (4 * r) x p ≤ x + births p by have := this 0 p; omega
    intro x p; induction p generalizing x with
    | nil => simp [evolve, births]
    | cons b t ih => cases b <;> simp [evolve, births] <;> exact (ih _).trans (by omega)
  · intro r j p hc hb hd
    suffices ∀ x p, x + births p ≤ 4 * r → x + births p ≤ evolve (4 * r) x p + deaths p by
      have := this j p hc; omega
    intro x p; induction p generalizing x with
    | nil => simp [evolve, births, deaths]
    | cons b t ih =>
      intro h; cases b <;> simp [evolve, births, deaths] at h ⊢
      · have := ih (x - 1) (by omega); omega
      · rw [min_eq_right (by omega : x + 1 ≤ 4 * r)]
        have := ih (x + 1) (by omega); omega
  · intro low high hg δ hδ
    obtain ⟨m, hm⟩ := exists_nat_gt (max 8 δ⁻¹)
    have h8 : 8 ≤ m := by exact_mod_cast ((le_max_left _ _).trans_lt hm).le
    refine ⟨m, h8, ?_, (hg m h8).trans (le_abs_self _)⟩
    rw [div_lt_iff₀ (by positivity)]
    exact (inv_lt_iff_one_lt_mul₀' hδ).1 ((le_max_right _ _).trans_lt hm)
