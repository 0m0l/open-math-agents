import OMAStatements.S_mo_179339
import Mathlib
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_179339.main) := by
  intro H
  have hl : ∀ a b : ℝ, |Real.arctan a - Real.arctan b| ≤ |a - b| := by
    intro a b
    have := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
      (f := Real.arctan) (C := 1) (fun x _ => Real.differentiableAt_arctan x)
      (fun x _ => by
        rw [Real.deriv_arctan, Real.norm_eq_abs, abs_of_pos (by positivity)]
        rw [div_le_one (by positivity)]; nlinarith [sq_nonneg x]) (Set.mem_univ b) (Set.mem_univ a)
    simpa [Real.norm_eq_abs] using this
  have h := H Set.univ (Set.Ioo (-(Real.pi/2)) (Real.pi/2)) Real.arctan Real.tan
    isOpen_univ isOpen_Ioo
    (fun x _ => Real.arctan_mem_Ioo x)
    (fun x _ => Set.mem_univ _)
    (fun x _ => Real.tan_arctan x)
    (fun x hx => Real.arctan_tan hx.1 hx.2)
    (Real.contDiff_arctan.contDiffOn)
    (fun x _ => by rw [Real.deriv_arctan]; positivity)
    ⟨Real.continuous_arctan.continuousOn, ⟨Real.pi/2, fun x _ => by
      rw [abs_le]; constructor <;> linarith [Real.arctan_lt_pi_div_two x, Real.neg_pi_div_two_lt_arctan x]⟩,
      ⟨2, fun x h _ _ _ _ => by
        have h1 := hl (x+h) x
        have h2 := hl (x-h) x
        simp at h1 h2
        have : Real.arctan (x+h) - 2*Real.arctan x + Real.arctan (x-h) = (Real.arctan (x+h) - Real.arctan x) + (Real.arctan (x-h) - Real.arctan x) := by ring
        rw [this]
        have := abs_add_le (Real.arctan (x+h) - Real.arctan x) (Real.arctan (x-h) - Real.arctan x)
        linarith⟩⟩
  obtain ⟨_, ⟨M, hM⟩, _⟩ := h
  have := hM (Real.arctan (|M|+1)) (Real.arctan_mem_Ioo _)
  rw [Real.tan_arctan] at this
  have h3 := le_abs_self M
  rw [abs_of_pos (by positivity : (0:ℝ) < |M|+1)] at this
  linarith [abs_nonneg M]
