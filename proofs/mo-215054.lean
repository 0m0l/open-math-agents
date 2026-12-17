import OMAStatements.S_mo_215054

namespace OMA.P_mo_215054

open OMA.S_mo_215054
open Set
open scoped ContDiff ENNReal

/-- Translation in the global coordinate of the covering line. -/
def translation (a : ℝ) : ℝ ≃ ℝ where
  toFun x := x + a
  invFun x := x - a
  left_inv x := add_sub_cancel_right x a
  right_inv x := sub_add_cancel x a

lemma translation_deriv (a x : ℝ) :
    fderiv ℝ (translation a) x = ContinuousLinearMap.id ℝ ℝ :=
  ((hasFDerivAt_id x).add_const a).fderiv

lemma flat_ray_deriv (x v t : ℝ) :
    deriv (fun s : ℝ => translation x (s • v)) t = v := by
  change deriv (fun s : ℝ => s * v + x) t = v
  simpa only [id_eq, one_mul] using (((hasDerivAt_id t).mul_const v).add_const x).deriv

noncomputable def flat : Geometry ℝ where
  metric _ := ContinuousLinearMap.mul ℝ ℝ
  metric_smooth := contDiff_const
  metric_symm _ _ _ := mul_comm _ _
  metric_pos _ u hu := mul_self_pos.mpr hu
  connection _ := 0
  connection_smooth := contDiff_const
  torsion_free _ _ _ := by simp
  compatible x w u v := by simp
  exponential := translation
  exponential_smooth x := by
    change ContDiff ℝ (∞ : ℕ∞ω) (fun y : ℝ => y + x)
    fun_prop
  inverse_smooth x := by
    change ContDiff ℝ (∞ : ℕ∞ω) (fun y : ℝ => y - x)
    fun_prop
  exponential_zero x := zero_add x
  initial_velocity x v := flat_ray_deriv x v 0
  geodesic_equation x v t := by
    dsimp only
    rw [show deriv (fun s : ℝ => translation x (s • v)) = fun _ : ℝ => v from
      funext (flat_ray_deriv x v)]
    simp

instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def projection : ℝ →+ UnitAddCircle := QuotientAddGroup.mk' _

lemma cover : IsLiftedMetric flat projection := by
  refine ⟨QuotientAddGroup.mk_surjective, AddCircle.isCoveringMap_coe 1, ?_⟩
  intro x y h
  have hshift : projection (y - x) = 0 := by
    rw [map_sub, ← h, sub_self]
  refine ⟨translation (y - x), ?_, ?_, ?_, ?_, ?_⟩
  · change x + (y - x) = y
    ring
  · exact flat.exponential_smooth (y - x)
  · exact flat.inverse_smooth (y - x)
  · intro z
    change projection (z + (y - x)) = projection z
    rw [map_add, hshift, add_zero]
  · intro z u v
    rw [translation_deriv]
    rfl

lemma flat_dist (x y : ℝ) : flat.baseDist x y = |y - x| := by
  change Real.sqrt ((y - x) * (y - x)) = |y - x|
  rw [← pow_two, Real.sqrt_sq_eq_abs]

lemma left_normal : flat.inwardNormal 0 (-2) = ((-2 : ℝ), (1 : ℝ)) := by
  unfold Geometry.inwardNormal
  rw [flat_dist]
  change ((-2 : ℝ), -(abs (-2 - 0))⁻¹ *
    deriv (fun t : ℝ => translation 0 (t • (-2 - 0))) 1) = _
  rw [flat_ray_deriv]
  norm_num

lemma right_normal : flat.inwardNormal 0 2 = ((2 : ℝ), (-1 : ℝ)) := by
  unfold Geometry.inwardNormal
  rw [flat_dist]
  change ((2 : ℝ), -(abs (2 - 0))⁻¹ *
    deriv (fun t : ℝ => translation 0 (t • (2 - 0))) 1) = _
  rw [flat_ray_deriv]
  norm_num

lemma across_zero_section : flat.sasakiDist (-2, 1) (2, -1) = ⊤ := by
  unfold Geometry.sasakiDist
  apply top_unique
  refine le_iInf fun γ => ?_
  rcases γ with ⟨γ, hstart, hend, hsmooth, hnonzero⟩
  have hleft : (γ 0).2 = 1 := congrArg Prod.snd hstart
  have hright : (γ 1).2 = -1 := congrArg Prod.snd hend
  have hcont : ContinuousOn (fun t => (γ t).2) (Icc 0 1) :=
    continuous_snd.comp_continuousOn hsmooth.continuousOn
  have hmem : (0 : ℝ) ∈ Icc ((γ 1).2) ((γ 0).2) := by
    rw [hleft, hright]
    exact ⟨by norm_num, by norm_num⟩
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc' zero_le_one hcont hmem
  exact (hnonzero t ht hzero).elim

end OMA.P_mo_215054

open OMA.S_mo_215054 OMA.P_mo_215054

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_215054.main) := by
  intro h
  obtain ⟨k, hk⟩ := h ℝ UnitAddCircle flat projection cover 0
  have hleft : 1 < flat.baseDist 0 (-2) := by rw [flat_dist]; norm_num
  have hright : 1 < flat.baseDist 0 2 := by rw [flat_dist]; norm_num
  have hbound := hk (-2) 2 hleft hright
  rw [left_normal, right_normal, across_zero_section] at hbound
  exact (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) (top_le_iff.mp hbound)
