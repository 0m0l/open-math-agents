import OMAStatements.S_mo_315124
open Metric Set

theorem OMA.solution : type_of% @OMA.S_mo_315124.main := by
  rintro r hr ⟨F, id0, hol, fiber⟩
  let a := fun t => deriv (F t) 0
  have a0 : ‖a 0‖ = 1 := by simp [a, id0]
  have strict (t : ℂ) (ht : t ∈ ball (0 : ℂ) r) (ne : t ≠ 0) : ‖a t‖ < 1 := by
    obtain ⟨hd,hb⟩ := fiber t ht ne
    have pos : 0 < ‖t‖^2 := pow_pos (norm_pos_iff.mpr ne) _
    have rad : 0 < 1 + ‖t‖^2 := by linarith
    refine lt_of_le_of_lt (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le rad hd
      (fun z hz => (hb z hz).le)) ?_
    rw [div_lt_iff₀ rad]
    linarith
  have mx : IsMaxOn (norm ∘ a) (ball (0 : ℂ) r) 0 := by
    intro t ht
    by_cases h : t = 0
    · exact le_of_eq (congrArg (norm ∘ a) h)
    · exact (strict t ht h).le.trans a0.ge
  have flat := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
    (convex_ball (0 : ℂ) r).isPreconnected isOpen_ball hol (mem_ball_self hr) mx
  let z : ℂ := ↑(r/2)
  have hz : ‖z‖ = r/2 := by simp [z, Complex.norm_real, abs_of_pos hr, hr.le]
  have inside : z ∈ ball (0 : ℂ) r := by
    rw [mem_ball, dist_zero_right, hz]
    linarith
  have h0 : z ≠ 0 := norm_pos_iff.mp (hz.symm ▸ half_pos hr)
  exact (strict z inside h0).ne ((show ‖a z‖ = ‖a 0‖ from flat inside).trans a0)
