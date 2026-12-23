import OMAStatements.S_mo_219776

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_219776.main) := by
  intro h
  obtain ⟨c, hc⟩ := h 1 one_pos (fun _ => 0) (fun x => x ^ 2) (fun _ => 0)
    continuousOn_const ⟨0, by simp, by norm_num⟩ (by fun_prop)
    (fun x hx y _ hxy => pow_le_pow_left₀ hx.1 hxy 2) (by simp) (by simp)
  have h₁ := hc 1 (by norm_num)
  have h₂ := hc (1 / 2) (by norm_num)
  norm_num at h₁ h₂
  linarith
