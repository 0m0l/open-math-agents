import OMAStatements.S_arxiv_2301_06318
import Mathlib

open OMA.S_arxiv_2301_06318 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2301_06318.main := by
  intro V d x _ E ζ β hζ hβ
  refine ⟨?_, ?_⟩
  · intro u v ⟨_, h⟩
    have h0 := dist_nonneg (x := x u) (y := x v)
    have ha := mul_nonneg hβ.le (abs_nonneg (E u))
    have hb := mul_nonneg hβ.le (abs_nonneg (E v))
    have hc := mul_nonneg hβ.le (abs_nonneg (E u - E v))
    constructor <;> rw [le_div_iff₀ hβ] <;> nlinarith
  · intro u v _ _
    unfold adjacent
    apply and_congr_right
    intro _
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hζ)]
    have hu : |β * E u / ζ| = β * |E u| / ζ := by
      rw [abs_div, abs_mul, abs_of_pos hβ, abs_of_pos hζ]
    have hv : |β * E v / ζ| = β * |E v| / ζ := by
      rw [abs_div, abs_mul, abs_of_pos hβ, abs_of_pos hζ]
    have hd : |β * E u / ζ - β * E v / ζ| = β * |E u - E v| / ζ := by
      rw [show β * E u / ζ - β * E v / ζ = β * (E u - E v) / ζ by ring,
        abs_div, abs_mul, abs_of_pos hβ, abs_of_pos hζ]
    rw [hu, hv, hd]
    have key : ζ⁻¹ * dist (x u) (x v) + 1 * (β * |E u| / ζ + β * |E v| / ζ + β * |E u - E v| / ζ)
        = (dist (x u) (x v) + β * (|E u| + |E v| + |E u - E v|)) / ζ := by
      rw [one_mul, inv_mul_eq_div]
      ring
    rw [key, div_le_one hζ]
