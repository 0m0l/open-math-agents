import OMAStatements.S_arxiv_2301_06318

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_06318.main := by
  intro V d x _ E ζ β hζ hβ
  constructor
  · intro u v ⟨_, h⟩
    have d0 := dist_nonneg (x := x u) (y := x v)
    have a1 := abs_nonneg (E u)
    have a2 := abs_nonneg (E v)
    have a3 := abs_nonneg (E u - E v)
    have t1 := abs_sub_abs_le_abs_sub (E u) (E v)
    have t2 := abs_sub_abs_le_abs_sub (E v) (E u)
    rw [abs_sub_comm] at t2
    rw [le_div_iff₀ hβ, le_div_iff₀ hβ]
    constructor <;> nlinarith
  · intro u v _ _
    unfold OMA.S_arxiv_2301_06318.adjacent
    refine and_congr_right fun _ => ?_
    have e : dist (ζ⁻¹ • x u) (ζ⁻¹ • x v) + 1 * (|β * E u / ζ| + |β * E v / ζ| + |β * E u / ζ - β * E v / ζ|)
        = ζ⁻¹ * (dist (x u) (x v) + β * (|E u| + |E v| + |E u - E v|)) := by
      rw [dist_smul₀, Real.norm_eq_abs, abs_inv, abs_of_pos hζ]
      have : β * E u / ζ - β * E v / ζ = β * (E u - E v) / ζ := by ring
      rw [this, abs_div, abs_div, abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos hβ, abs_of_pos hζ]
      field_simp
    rw [e, inv_mul_le_iff₀ hζ, mul_one]
