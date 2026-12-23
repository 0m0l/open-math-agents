import OMAStatements.S_mo_504605

-- Directed path t ↦ (min (max a.1 t) b.1, min (max a.2 t) b.2); with p = (1/4, 1/4) and the
-- fixed boundary point b = (1/4, 1), monotonicity along a path from p to b forces center ≤ b.
open OMA.S_mo_504605 in
theorem OMA.solution : type_of% @OMA.S_mo_504605.main := by
  have R (a b : Square) : Reaches a b ↔ a ≤ b :=
    ⟨fun ⟨γ, ⟨_, hm⟩, h0, h1⟩ => h0 ▸ h1 ▸ hm zero_le_one,
     fun h => ⟨fun t => (min (max a.1 t) b.1, min (max a.2 t) b.2), ⟨by fun_prop, fun _ _ k => by simp only [Prod.mk_le_mk]; constructor <;> gcongr⟩, by simp [h.1, h.2, endpoint0], by simp [endpoint1, unitInterval.le_one']⟩⟩
  let q : I := ⟨1/4, by norm_num⟩
  refine ⟨R, (q, q), by norm_num [OMA.S_mo_504605.interior, q], fun h => absurd (congrArg (·.1.1) h : (1/4 : ℝ) = 1/2) (by norm_num), ?_⟩
  rintro ⟨f, hf, -, hfix, hfp⟩
  obtain ⟨γ, hγ, h0, h1⟩ := (R (q, q) (q, endpoint1)).2 ⟨le_rfl, q.2.2⟩
  have := (hf γ hγ).2 (show endpoint0 ≤ endpoint1 from zero_le_one)
  simp [h0, h1, hfp, hfix (q, endpoint1) (.inr (.inr (.inr rfl)))] at this
  exact (by norm_num : ¬(1/2 : ℝ) ≤ 1/4) this.1
