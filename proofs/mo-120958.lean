import OMAStatements.S_mo_120958

open PowerSeries OMA.S_mo_120958

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_120958.main) := by
  intro h
  let D : QuinticMirrorData ℚ := {
    H := 0
    l := 0
    pt := 0
    hl := by norm_num
    hpt := by norm_num
    hnil := by norm_num
    Nd := fun _ => 0
    Jseries := 1
    J_coeff := by intro d; simp [coeff_one]
    Iseries := PowerSeries.mk fun d =>
      ((Nat.factorial (5 * d) : ℚ) / (Nat.factorial d) ^ 5) •
        ((∏ m ∈ Finset.Icc 1 (4 * d), (0 + (m : ℚ)) ^ 4) *
          Ring.inverse (∏ m ∈ Finset.Icc 1 (5 * d), (0 + (m : ℚ))))
    I_coeff := by intro d; rw [coeff_mk]
  }
  obtain ⟨μ, _, _, e⟩ := h D
  specialize e 1
  rw [D.I_coeff, Finset.sum_range_succ, Finset.sum_range_one, D.J_coeff, D.J_coeff] at e
  have a : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  have b : Finset.Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) := by decide
  norm_num [D, coeff_one, a, b, Nat.factorial, Ring.inverse_eq_inv] at e
