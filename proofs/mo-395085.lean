import OMAStatements.S_mo_395085
import Mathlib

namespace OMA.Aux395085

open Filter MeasureTheory Topology OMA.S_mo_395085

theorem cutoff_eq (a z : ℝ) (σ : Equiv.Perm (Fin 1)) :
    cutoff a z σ 0 1 = ∫ t in a..z, 1 / t := by
  have hσ : σ 0 = 0 := Subsingleton.elim _ _
  unfold cutoff
  show (∫ t in a..z, (List.ofFn (fun k : Fin 1 =>
    kernel ((Fin.cons t Fin.elim0 : Fin 1 → ℝ) (σ k)))).prod 0 1) = _
  congr 1
  funext t
  simp [List.ofFn_succ, hσ, kernel]

theorem tend (z : ℝ) (hz : 0 < z) :
    Tendsto (fun a : ℝ => ∫ t in a..z, 1 / t) (𝓝[>] (0 : ℝ)) atTop := by
  have h1 : Tendsto (fun a : ℝ => Real.log (z * a⁻¹)) (𝓝[>] (0 : ℝ)) atTop :=
    Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hz)
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha' : (0 : ℝ) < a := ha
  rw [integral_one_div (by
    intro hmem
    rcases Set.mem_uIcc.mp hmem with h | h
    · linarith [h.1]
    · linarith [h.1]), div_eq_mul_inv]

end OMA.Aux395085

open Filter MeasureTheory Topology OMA.S_mo_395085 OMA.Aux395085 in
theorem OMA.solution : type_of% @OMA.S_mo_395085.main := by
  rintro z hz0 hz1 ⟨S, M, hM, -⟩
  have h1 := hM 0 1 0 1
  have h2 : Tendsto (fun a : ℝ => ∫ t in a..z, 1 / t) (𝓝[>] (0 : ℝ)) (𝓝 (M 0 1 0 1)) := by
    refine h1.congr' ?_
    exact Filter.Eventually.of_forall (fun a => cutoff_eq a z 1)
  exact not_tendsto_nhds_of_tendsto_atTop (tend z hz0) _ h2
