import OMAStatements.S_mo_307830
import Mathlib
open MeasureTheory Filter Set
open scoped Topology
open OMA.S_mo_307830

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307830.main) := by
  rintro ⟨C,h⟩
  let f : ℝ → ℝ := (Icc (0:ℝ) 1).indicator fun _ => 1
  obtain ⟨g,hg,hlim,-⟩ := h f ((integrableOn_const (s := Icc (0:ℝ) 1) (by simp)).integrable_indicator measurableSet_Icc)
  suffices IntegrableOn (fun x : ℝ => 1 / x) (Ioi 2) from not_integrableOn_Ioi_inv (by simpa only [one_div] using this)
  refine hg.norm.integrableOn.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_of_ae hlim, ae_restrict_mem measurableSet_Ioi] with x hx hx2
  have h2 : 2 < x := hx2
  have hk : IntegrableOn (fun t : ℝ => 1 / (t-x)) (Icc 0 1) := ContinuousOn.integrableOn_Icc (continuousOn_const.div (continuous_id.sub continuous_const).continuousOn fun t ht => by linarith [ht.2])
  have he : ∀ ε : ℝ, ε < 1 → trunc f x ε = ∫ t in Icc 0 1, 1 / (t-x) := fun ε hε => by
    rw [trunc, ← integral_indicator (measurableSet_lt measurable_const (by fun_prop)), ← integral_indicator measurableSet_Icc]
    congr 1
    funext t
    by_cases ht : t ∈ Icc (0:ℝ) 1
    · have ha : ε < |t-x| := by rw [abs_of_neg (by linarith [ht.2] : t-x < 0)]; linarith [ht.2]
      simp [f,ht,ha]
    · simp [f,ht]
  have heq := tendsto_nhds_unique hx (tendsto_const_nhds.congr' (by filter_upwards [(eventually_lt_nhds (zero_lt_one : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with ε hε using (he ε hε).symm))
  have hb : (∫ t in Icc 0 1, 1 / (t-x)) ≤ -(1/x) := by
    simpa [one_div] using setIntegral_mono_on hk (integrableOn_const (by simp)) measurableSet_Icc (g := fun _ => -(1/x)) fun t ht => by
      rw [div_le_iff_of_neg (by linarith [ht.2] : t-x < 0), neg_mul, div_mul_eq_mul_div, ← neg_div, div_le_iff₀ (by linarith)]
      linarith [ht.1]
  change ‖1 / x‖ ≤ ‖g x‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1/x), heq]
  exact le_trans (by linarith) (neg_le_abs _)
