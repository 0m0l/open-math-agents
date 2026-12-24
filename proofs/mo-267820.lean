import OMAStatements.S_mo_267820

open OMA.S_mo_267820
open Set Filter Topology

namespace OMA.P_mo_267820

theorem sheet_eq {b c : Bool} {x y : ℝ} :
    sheet b x = sheet c y ↔ representative (b, x) = representative (c, y) := by
  constructor
  · intro h
    exact congrArg (Quot.lift representative (fun p q (hpq : Identified p q) => hpq)) h
  · intro h
    exact Quot.sound (r := Identified) (a := (b, x)) (b := (c, y)) h

theorem overlap (x y : ℝ) : sheet false x = sheet true y ↔ 0 < x ∧ y = lift x := by
  rw [sheet_eq]
  by_cases h : 0 < x <;> simp [representative, h, eq_comm]

theorem sheet_injective (b : Bool) : Function.Injective (sheet b) := by
  intro x y h
  have h' := sheet_eq.mp h
  cases b with
  | true => simpa [representative] using h'
  | false =>
    by_cases hx : 0 < x <;> by_cases hy : 0 < y
    · have he : lift x = lift y := by simpa [representative, hx, hy] using h'
      simpa [lift, Real.sqrt_sq hx.le, Real.sqrt_sq hy.le] using congrArg Real.sqrt he
    · simp [representative, hx, hy] at h'
    · simp [representative, hx, hy] at h'
    · simpa [representative, hx, hy] using h'

theorem sheet_continuous (b : Bool) : Continuous (sheet b) :=
  continuous_quot_mk.comp (continuous_const.prodMk continuous_id)

theorem lift_continuous : Continuous lift := by
  unfold lift
  fun_prop

theorem slice_open {U : Set Glued} (hf : IsOpen (sheet false ⁻¹' U))
    (ht : IsOpen (sheet true ⁻¹' U)) : IsOpen U := by
  apply (isQuotientMap_quot_mk (r := Identified)).isCoinducing.isOpen_preimage.mp
  have he : (Quot.mk Identified) ⁻¹' U =
      ({false} ×ˢ (sheet false ⁻¹' U)) ∪ ({true} ×ˢ (sheet true ⁻¹' U)) := by
    ext ⟨b, x⟩
    cases b <;> simp [sheet]
  rw [he]
  exact ((isOpen_discrete _).prod hf).union ((isOpen_discrete _).prod ht)

theorem sheet_open (b : Bool) : IsOpenMap (sheet b) := by
  intro U hU
  have same (c : Bool) : sheet c ⁻¹' (sheet c '' U) = U :=
    preimage_image_eq _ (sheet_injective c)
  cases b with
  | false =>
    apply slice_open
    · rwa [same]
    · have he : sheet true ⁻¹' (sheet false '' U) = Ioi 0 ∩ Real.sqrt ⁻¹' U := by
        ext y
        change (∃ x ∈ U, sheet false x = sheet true y) ↔ 0 < y ∧ Real.sqrt y ∈ U
        simp only [overlap]
        constructor
        · rintro ⟨x, hx, hp, rfl⟩
          exact ⟨by unfold lift; positivity, by simpa [lift, Real.sqrt_sq hp.le] using hx⟩
        · rintro ⟨hy, hs⟩
          exact ⟨Real.sqrt y, hs, Real.sqrt_pos.mpr hy, (Real.sq_sqrt hy.le).symm⟩
      rw [he]
      exact isOpen_Ioi.inter (hU.preimage Real.continuous_sqrt)
  | true =>
    apply slice_open
    · have he : sheet false ⁻¹' (sheet true '' U) = Ioi 0 ∩ lift ⁻¹' U := by
        ext x
        change (∃ y ∈ U, sheet true y = sheet false x) ↔ 0 < x ∧ lift x ∈ U
        simp only [eq_comm (a := sheet true _), overlap]
        constructor
        · rintro ⟨y, hy, hp, rfl⟩
          exact ⟨hp, hy⟩
        · rintro ⟨hx, hs⟩
          exact ⟨lift x, hs, hx, rfl⟩
      rw [he]
      exact isOpen_Ioi.inter (hU.preimage lift_continuous)
    · rwa [same]

theorem not_hausdorff : ¬ T2Space Glued := by
  intro h
  letI : T2Space Glued := h
  have he : sheet false =ᶠ[𝓝[>] (0 : ℝ)] sheet true ∘ lift :=
    eventually_mem_nhdsWithin.mono fun x hx => (overlap x (lift x)).mpr ⟨hx, rfl⟩
  have hf := (sheet_continuous false).continuousAt (x := 0)
    |>.continuousWithinAt (s := Ioi 0)
  have hg := ((sheet_continuous true).comp lift_continuous).continuousAt (x := 0)
    |>.continuousWithinAt (s := Ioi 0)
  have h0 : sheet false 0 = sheet true (lift 0) :=
    tendsto_nhds_unique_of_eventuallyEq hf hg he
  exact (lt_irrefl 0) ((overlap _ _).mp h0).1

theorem no_metric : ¬ ∃ g : Bool → ℝ → ℝ, IsMetricTensor g := by
  rintro ⟨g, hc, hn, he⟩
  have hd (x : ℝ) : deriv lift x = 2 * x := by
    change deriv (fun y : ℝ => y ^ 2) x = 2 * x
    rw [deriv_pow_field]
    simp
  have hk : Continuous (fun x : ℝ => (2 * x) ^ 2 * g true (lift x)) :=
    ((continuous_const.mul continuous_id).pow 2).mul ((hc true).comp lift_continuous)
  have hEq : g false =ᶠ[𝓝[>] (0 : ℝ)] (fun x => (2 * x) ^ 2 * g true (lift x)) :=
    eventually_mem_nhdsWithin.mono fun x hx => by simpa [hd] using he x hx
  have h0 := tendsto_nhds_unique_of_eventuallyEq
    ((hc false).continuousAt (x := 0) |>.continuousWithinAt)
    (hk.continuousAt (x := 0) |>.continuousWithinAt) hEq
  exact hn false 0 (by simpa using h0)

end OMA.P_mo_267820

open OMA.P_mo_267820

theorem OMA.solution : type_of% @OMA.S_mo_267820.main := by
  refine ⟨fun b => IsOpenEmbedding.of_continuous_injective_isOpenMap
      (sheet_continuous b) (sheet_injective b) (sheet_open b), ?_, overlap, ?_, ?_, ?_, ?_,
      ?_, not_hausdorff, no_metric⟩
  · intro p
    obtain ⟨⟨b, x⟩, rfl⟩ := Quot.exists_rep p
    exact ⟨b, x, rfl⟩
  · exact (contDiff_id.pow 2).contDiffOn
  · intro x hx
    change 0 < x at hx
    change 0 < x ^ 2
    positivity
  · exact fun x hx => Real.sqrt_pos.mpr hx
  · exact fun x hx => ⟨Real.sqrt_sq (le_of_lt hx), Real.sq_sqrt (le_of_lt hx)⟩
  · exact fun x hx => (Real.contDiffAt_sqrt (ne_of_gt hx)).contDiffWithinAt
