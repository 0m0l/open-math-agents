import OMAStatements.S_mo_423858
import Mathlib.Tactic

open OMA.S_mo_423858

namespace OMA.P_mo_423858

lemma exp_mem_band_iff (a r : ℝ) :
    (fun k : ℕ => Real.exp (-a * (k : ℝ))) ∈ analyticBand r ↔ r < a := by
  change Summable (fun k : ℕ => |Real.exp (-a * (k : ℝ))| *
    Real.exp (r * (k : ℝ))) ↔ r < a
  have h (k : ℕ) : |Real.exp (-a * (k : ℝ))| * Real.exp (r * (k : ℝ)) =
      Real.exp ((k : ℝ) * (r - a)) := by
    rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    congr 1
    ring
  simp only [h, Real.summable_exp_nat_mul_iff, sub_neg]

end OMA.P_mo_423858

theorem OMA.solution : type_of% @OMA.S_mo_423858.main := by
  constructor
  · intro X _ _ _ _ _ E closed proper cover baire
    letI : BaireSpace X := baire
    obtain ⟨n, hn⟩ := nonempty_interior_of_iUnion_of_closed closed cover
    have htop := (E n).eq_top_of_nonempty_interior' hn
    exact proper n (by simp [htop])
  · intro n
    let a : ℝ := 1 / ((n : ℝ) + 1)
    let b : ℝ := 1 / ((n : ℝ) + 2)
    have hba : b < a :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    change analyticBand a ⊆ analyticBand b ∧
      ∃ c, c ∈ analyticBand b ∧ c ∉ analyticBand a
    constructor
    · intro c hc
      change Summable (fun k : ℕ => |c k| * Real.exp (a * (k : ℝ))) at hc
      change Summable (fun k : ℕ => |c k| * Real.exp (b * (k : ℝ)))
      exact Summable.of_nonneg_of_le (fun k => by positivity)
        (fun k => mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hba.le (Nat.cast_nonneg k)))
          (abs_nonneg _)) hc
    · refine ⟨fun k => Real.exp (-a * (k : ℝ)), ?_, ?_⟩
      · exact (OMA.P_mo_423858.exp_mem_band_iff a b).mpr hba
      · exact fun h => (lt_irrefl a) ((OMA.P_mo_423858.exp_mem_band_iff a a).mp h)
