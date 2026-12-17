import OMAStatements.S_mo_398465

/-!
# Abundance of symmetric closed connected manifolds (MO 398465)

Proves `OMA.S_mo_398465.main`: for each `d : ℕ`, the `(d + 1)`-sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1` is a compact, connected, Hausdorff,
second-countable topological manifold of dimension `d + 1` admitting the order-2 antipodal
symmetry `x ↦ -x`. Since different dimensions yield distinct homeomorphism classes in
`OMA.S_mo_398465.Classes`, adjoining `N * base.card + 1` such spheres to any finite `base`
produces a `sample` whose non-symmetric fraction is at most `1 / N`.
-/

namespace OMA.P_mo_398465

private noncomputable def sphereData (d : ℕ) : OMA.S_mo_398465.ManifoldData where
  carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1
  topology := inferInstance
  dimension := d + 1
  compact := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  connected := by
    have hlt : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (d + 2))) := by
      rw [← Module.finrank_eq_rank]
      have hfin : 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) := by simp
      exact_mod_cast hfin
    exact Subtype.connectedSpace (isConnected_sphere hlt _ zero_le_one)
  hausdorff := inferInstance
  secondCountable := inferInstance
  charted := by
    haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) = (d + 1) + 1) :=
      ⟨by simp⟩
    infer_instance

private noncomputable def antipodal (d : ℕ) :
    (sphereData d).carrier ≃ₜ (sphereData d).carrier where
  toFun x := ⟨-x.1, by simpa [Metric.mem_sphere, dist_zero_right, norm_neg] using x.2⟩
  invFun x := ⟨-x.1, by simpa [Metric.mem_sphere, dist_zero_right, norm_neg] using x.2⟩
  left_inv x := Subtype.ext (neg_neg x.1)
  right_inv x := Subtype.ext (neg_neg x.1)
  continuous_toFun := continuous_subtype_val.neg.subtype_mk _
  continuous_invFun := continuous_subtype_val.neg.subtype_mk _

private lemma antipodal_ne_one (d : ℕ) : antipodal d ≠ 1 := by
  intro h
  have hlt : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (d + 2))) := by
    rw [← Module.finrank_eq_rank]
    have hfin : 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) := by simp
    exact_mod_cast hfin
  obtain ⟨v, hv⟩ := (isConnected_sphere hlt (0 : EuclideanSpace ℝ (Fin (d + 2))) zero_le_one).nonempty
  have hv_eq := congrArg (fun f : (sphereData d).carrier ≃ₜ (sphereData d).carrier =>
    (f ⟨v, hv⟩).1) h
  have hneg : -v = v := hv_eq
  have hv0 : v = 0 := by
    have h2 : (2 : ℝ) • v = 0 := by
      calc (2 : ℝ) • v = v + v := two_smul ℝ v
        _ = (-v) + v := by rw [hneg]
        _ = 0 := neg_add_cancel v
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hnorm : ‖v‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv
  rw [hv0, norm_zero] at hnorm
  exact zero_ne_one hnorm

private lemma sphereData_symmetric (d : ℕ) :
    OMA.S_mo_398465.Symmetric (Quotient.mk OMA.S_mo_398465.manifoldSetoid (sphereData d)) := by
  refine ⟨sphereData d, rfl, Subgroup.zpowers (antipodal d), ?_, antipodal d,
    Subgroup.mem_zpowers _, antipodal_ne_one d⟩
  have hsq : antipodal d * antipodal d = 1 :=
    Homeomorph.ext fun x => Subtype.ext (neg_neg x.1)
  have hinv : (antipodal d)⁻¹ = antipodal d := by
    exact inv_eq_of_mul_eq_one_left hsq
  have hpow : ∀ k : ℤ, antipodal d ^ k = 1 ∨ antipodal d ^ k = antipodal d := by
    have hnat : ∀ m : ℕ, antipodal d ^ m = 1 ∨ antipodal d ^ m = antipodal d := by
      intro m
      induction m with
      | zero => left; simp
      | succ m ih =>
          rcases ih with hm | hm
          · right; rw [pow_succ, hm, one_mul]
          · left; rw [pow_succ, hm, hsq]
    intro k
    cases k with
    | ofNat m => simpa using hnat m
    | negSucc m =>
        rw [zpow_negSucc]
        rcases hnat (m + 1) with hm | hm
        · left; rw [hm, inv_one]
        · right; rw [hm, hinv]
  have hsub : (Subgroup.zpowers (antipodal d) : Set _) ⊆
      ({1, antipodal d} : Set ((sphereData d).carrier ≃ₜ (sphereData d).carrier)) := by
    rintro _ ⟨k, rfl⟩
    simpa using hpow k
  exact ((Set.finite_singleton _).insert _).subset hsub

private lemma sphereClass_inj :
    Function.Injective (fun d => Quotient.mk OMA.S_mo_398465.manifoldSetoid (sphereData d)) := by
  intro d₁ d₂ h
  have hr := Quotient.exact h
  exact Nat.succ.inj hr.1

end OMA.P_mo_398465

theorem OMA.solution : type_of% @OMA.S_mo_398465.main := by
  classical
  intro base N
  let K : ℕ := N * base.card + 1
  let S : Finset OMA.S_mo_398465.Classes :=
    (Finset.range K).image (fun d => Quotient.mk OMA.S_mo_398465.manifoldSetoid (OMA.P_mo_398465.sphereData d))
  refine ⟨base ∪ S, Finset.subset_union_left, ?_, ?_⟩
  · refine Finset.Nonempty.mono Finset.subset_union_right ?_
    exact (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)).image _
  · have hfilt : (base ∪ S).filter (fun c => ¬ OMA.S_mo_398465.Symmetric c) ⊆ base := by
      intro c hc
      rcases Finset.mem_filter.mp hc with ⟨hc_mem, hc_nsym⟩
      rcases Finset.mem_union.mp hc_mem with hc_base | hc_S
      · exact hc_base
      · exfalso
        rcases Finset.mem_image.mp hc_S with ⟨d, _, rfl⟩
        exact hc_nsym (OMA.P_mo_398465.sphereData_symmetric d)
    have hcard_filt : ((base ∪ S).filter (fun c => ¬ OMA.S_mo_398465.Symmetric c)).card ≤ base.card :=
      Finset.card_le_card hfilt
    have hcard_S : S.card = K := by
      rw [Finset.card_image_of_injective _ OMA.P_mo_398465.sphereClass_inj, Finset.card_range]
    have hcard_union : K ≤ (base ∪ S).card := by
      rw [← hcard_S]
      exact Finset.card_le_card Finset.subset_union_right
    calc N * ((base ∪ S).filter (fun c => ¬ OMA.S_mo_398465.Symmetric c)).card
        ≤ N * base.card := Nat.mul_le_mul_left N hcard_filt
      _ ≤ K := Nat.le_succ _
      _ ≤ (base ∪ S).card := hcard_union
