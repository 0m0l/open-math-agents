import OMAStatements.S_mo_264528

open OMA.S_mo_264528

namespace OMA.P_mo_264528

open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]

theorem reduced_exists (S : Finset E) : ∃ T, Reduced S T := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∃ v ∈ S, chamber (S.erase v) = chamber S
    · obtain ⟨v, hv, he⟩ := h
      obtain ⟨T, ht, hc, hr⟩ := ih (S.erase v) (Finset.erase_ssubset hv)
      exact ⟨T, ht.trans (Finset.erase_subset _ _), hc.trans he, hr⟩
    · exact ⟨S, Finset.Subset.refl _, rfl, fun v hv he => h ⟨v, hv, he⟩⟩

theorem realize {ι : Type} (s : Finset ι) (a b : ι → E)
    (h : ∀ i ∈ s, ∀ j ∈ s, ⟪a i, a j⟫_ℝ = ⟪b i, b j⟫_ℝ) :
    ∃ e : E ≃ₗᵢ[ℝ] E, ∀ i ∈ s, e (a i) = b i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨LinearIsometryEquiv.refl ℝ E, by simp⟩
  | insert i s hi ih =>
    obtain ⟨e, he⟩ := ih (fun j hj k hk => h j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
    let d := e (a i) - b i
    let K := (ℝ ∙ d)ᗮ
    have hn : ‖e (a i)‖ = ‖b i‖ := by
      have hh := h i (Finset.mem_insert_self _ _) i (Finset.mem_insert_self _ _)
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hh
      rw [e.norm_map]
      nlinarith [norm_nonneg (a i), norm_nonneg (b i)]
    refine ⟨e.trans K.reflection, ?_⟩
    intro j hj
    change K.reflection (e (a j)) = b j
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Submodule.reflection_sub hn
    · rw [he j hj]
      apply Submodule.reflection_mem_subspace_eq_self
      change b j ∈ (ℝ ∙ d)ᗮ
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      dsimp [d]
      rw [inner_sub_right, ← he j hj, e.inner_map_map, he j hj]
      exact sub_eq_zero.mpr (h j (Finset.mem_insert_of_mem hj) i (Finset.mem_insert_self _ _))

theorem chamber_open (S : Finset E) : IsOpen (chamber S) := by
  classical
  have he : chamber S = ⋂ v ∈ S, {x | 0 < ⟪v, x⟫_ℝ} := by
    ext x
    simp [chamber]
  rw [he]
  exact isOpen_biInter_finset fun v hv => isOpen_lt continuous_const (continuous_const.inner continuous_id)

theorem perturb (S : Finset E) (x d : E) (hx : x ∈ chamber S) :
    ∃ t : ℝ, 0 < t ∧ x + t • d ∈ chamber S := by
  have hc : Continuous (fun t : ℝ => x + t • d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ho := (chamber_open S).preimage hc
  have hm : (0 : ℝ) ∈ (fun t : ℝ => x + t • d) ⁻¹' chamber S := by
    simpa using hx
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp ho 0 hm
  refine ⟨r / 2, by linarith, hb ?_⟩
  simp [Metric.mem_ball, Real.dist_eq, abs_of_nonneg hr.le, abs_of_nonneg (show 0 ≤ r / 2 by linarith)]
  linarith

theorem facet (T : Finset E) (v : E) (hv : v ∈ T)
    (hr : chamber (T.erase v) ≠ chamber T) (ha : (chamber T).Nonempty) :
    ∃ x ∈ chamber (T.erase v), ⟪v, x⟫_ℝ = 0 := by
  obtain ⟨a, ha⟩ := ha
  have hn : ¬ chamber (T.erase v) ⊆ chamber T := by
    intro h
    apply hr
    exact Set.Subset.antisymm h (fun x hx w hw => hx w (Finset.mem_of_mem_erase hw))
  obtain ⟨b, hb, hb'⟩ := Set.not_subset.mp hn
  have hneg : ⟪v, b⟫_ℝ ≤ 0 := by
    by_contra! hp
    apply hb'
    intro w hw
    by_cases h : w = v
    · simpa [h] using hp
    · exact hb w (Finset.mem_erase.mpr ⟨h, hw⟩)
  refine ⟨⟪v, a⟫_ℝ • b + (-⟪v, b⟫_ℝ) • a, ?_, ?_⟩
  · intro w hw
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_pos_of_pos_of_nonneg (mul_pos (ha v hv) (hb w hw))
      (mul_nonneg (neg_nonneg.mpr hneg) (ha w (Finset.mem_of_mem_erase hw)).le)
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    ring

theorem mapped_mem (T U : Finset E) (q : ℝ)
    (ht : ∀ v ∈ T, ⟪v, v⟫_ℝ = q) (hu : ∀ v ∈ U, ⟪v, v⟫_ℝ = q)
    (hne : (chamber T).Nonempty)
    (hr : ∀ v ∈ T, chamber (T.erase v) ≠ chamber T)
    (e : E ≃ₗᵢ[ℝ] E) (he : ∀ x, x ∈ chamber T ↔ e x ∈ chamber U)
    (v : E) (hv : v ∈ T) : e v ∈ U := by
  obtain ⟨x, hx, hxv⟩ := facet T v hv (hr v hv) hne
  have hn : e x ∉ chamber U := fun h => (ne_of_gt ((he x).mpr h v hv)) hxv
  obtain ⟨w, hw, hwx⟩ : ∃ w ∈ U, ⟪w, e x⟫_ℝ ≤ 0 := by
    by_contra! h
    exact hn h
  by_contra hnot
  let z := e.symm w
  have hneq : v ≠ z := by
    intro h
    apply hnot
    rw [h]
    simpa [z] using hw
  have hzz : ⟪z, z⟫_ℝ = q := (e.symm.inner_map_map w w).trans (hu w hw)
  have hd : 0 < ⟪v - z, v - z⟫_ℝ := by
    exact real_inner_self_pos.mpr (sub_ne_zero.mpr hneq)
  have hcomm := real_inner_comm z v
  rw [inner_sub_left, inner_sub_right, inner_sub_right, ht v hv, hzz] at hd
  have hp : 0 < ⟪v, v-z⟫_ℝ := by
    rw [inner_sub_right, ht v hv]
    linarith
  have hm : ⟪z, v-z⟫_ℝ < 0 := by
    rw [inner_sub_right, hzz]
    linarith
  obtain ⟨t, htpos, htx⟩ := perturb (T.erase v) x (v-z) hx
  have hc : x + t • (v-z) ∈ chamber T := by
    intro u hu
    by_cases h : u = v
    · subst u
      rw [inner_add_right, real_inner_smul_right, hxv, zero_add]
      exact mul_pos htpos hp
    · exact htx u (Finset.mem_erase.mpr ⟨h, hu⟩)
  have hh := (he _).mp hc w hw
  rw [← e.apply_symm_apply w, e.inner_map_map] at hh
  change 0 < ⟪z, x + t • (v-z)⟫_ℝ at hh
  have hzx : ⟪z, x⟫_ℝ ≤ 0 := by
    rw [← e.inner_map_map z x]
    simpa [z] using hwx
  rw [inner_add_right, real_inner_smul_right] at hh
  exact (not_lt_of_ge (add_nonpos hzx (mul_nonpos_of_nonneg_of_nonpos htpos.le hm.le))) hh

end OMA.P_mo_264528

open scoped InnerProductSpace
open OMA.P_mo_264528

theorem OMA.solution : type_of% @OMA.S_mo_264528.main := by
  intro E _ _ _ _ S R q hs hr hsn hrn
  classical
  refine ⟨reduced_exists S, reduced_exists R, ?_⟩
  intro T U ht hu
  have hT : ∀ v ∈ T, ⟪v,v⟫_ℝ = q := fun v hv => hs v (ht.1 hv)
  have hU : ∀ v ∈ U, ⟪v,v⟫_ℝ = q := fun v hv => hr v (hu.1 hv)
  rw [← ht.2.1] at hsn
  rw [← hu.2.1] at hrn
  rw [← ht.2.1, ← hu.2.1]
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨e, he⟩ := realize Finset.univ (fun v : ↥T => (v : E))
      (fun v => (f v : E)) (fun i _ j _ => hf i j)
    refine ⟨e, fun x => ?_⟩
    constructor
    · intro hx w hw
      let v := f.symm ⟨w, hw⟩
      have hd := he v (Finset.mem_univ _)
      have hv : (f v : E) = w := congrArg Subtype.val (f.apply_symm_apply _)
      rw [hv] at hd
      rw [← hd, e.inner_map_map]
      exact hx v v.property
    · intro hx v hv
      rw [← e.inner_map_map v x, he ⟨v,hv⟩ (Finset.mem_univ _)]
      exact hx _ (f ⟨v,hv⟩).property
  · rintro ⟨e, he⟩
    have hm := mapped_mem T U q hT hU hsn ht.2.2 e he
    have hm' := mapped_mem U T q hU hT hrn hu.2.2 e.symm
      (fun x => by simpa using (he (e.symm x)).symm)
    let f : ↥T ≃ ↥U :=
      { toFun := fun v => ⟨e v, hm v v.property⟩
        invFun := fun w => ⟨e.symm w, hm' w w.property⟩
        left_inv := fun v => Subtype.ext (e.symm_apply_apply v)
        right_inv := fun w => Subtype.ext (e.apply_symm_apply w) }
    exact ⟨f, fun v w => (e.inner_map_map v w).symm⟩
