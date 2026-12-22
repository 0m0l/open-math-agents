import OMAStatements.S_mo_343415
import Mathlib

open TopologicalSpace Set OMA.S_mo_343415 in
theorem OMA.solution : type_of% @OMA.S_mo_343415.main := by
  intro 𝕜 X _ _ _ _ _ _ T ⟨x0, hx0⟩
  obtain ⟨B, hBc, -, hB⟩ := exists_countable_basis X
  let B' := {U ∈ B | U.Nonempty}
  have hB'c : B'.Countable := hBc.mono (fun U hU => hU.1)
  have hHC : HC T = ⋂ U ∈ B', ⋃ n : ℕ, (fun x => T^[n] x) ⁻¹' U := by
    ext x
    simp only [HC, orbit, mem_setOf_eq, mem_iInter, mem_iUnion, mem_preimage]
    rw [hB.dense_iff]
    constructor
    · intro h U hU
      obtain ⟨y, hyU, n, rfl⟩ := h U hU.1 hU.2
      exact ⟨n, hyU⟩
    · intro h U hU hne
      obtain ⟨n, hn⟩ := h U ⟨hU, hne⟩
      exact ⟨_, hn, n, rfl⟩
  have hHCG : IsGδ (HC T) := by
    rw [hHC]
    exact IsGδ.biInter_of_isOpen hB'c (fun U hU =>
      isOpen_iUnion fun n => (hB.isOpen hU.1).preimage (T.continuous.iterate n))
  have hC : C T = ⋂ U ∈ B', ⋃ c : ℕ →₀ 𝕜,
      (fun x => c.sum fun i a => a • T^[i] x) ⁻¹' U := by
    ext x
    simp only [C, orbit, mem_setOf_eq, mem_iInter, mem_iUnion, mem_preimage]
    rw [hB.dense_iff]
    constructor
    · intro h U hU
      obtain ⟨y, hyU, hy⟩ := h U hU.1 hU.2
      obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
      exact ⟨c, hyU⟩
    · intro h U hU hne
      obtain ⟨c, hc⟩ := h U ⟨hU, hne⟩
      exact ⟨_, hc, Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨c, rfl⟩⟩
  have hCG : IsGδ (C T) := by
    rw [hC]
    refine IsGδ.biInter_of_isOpen hB'c (fun U hU => isOpen_iUnion fun c => ?_)
    apply (hB.isOpen hU.1).preimage
    unfold Finsupp.sum
    exact continuous_finset_sum _ (fun i _ => continuous_const.smul (T.continuous.iterate i))
  have hx0' : Dense (orbit T x0) := hx0
  have hnb : ∀ x : X, (nhdsWithin x {x}ᶜ).NeBot := fun x => Module.punctured_nhds_neBot 𝕜 X x
  have horbit : ∀ n, T^[n] x0 ∈ HC T := by
    intro n
    have hfin : ((fun k => T^[k] x0) '' Iio n).Finite := (finite_Iio n).image _
    apply (hx0'.sdiff_finite hfin).mono
    rintro _ ⟨⟨k, rfl⟩, hk⟩
    have hkn : n ≤ k := by
      by_contra h
      exact hk ⟨k, not_le.mp h, rfl⟩
    refine ⟨k - n, ?_⟩
    simp only
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hkn]
  have hHCd : Dense (HC T) := hx0'.mono (by rintro _ ⟨n, rfl⟩; exact horbit n)
  have hsub : HC T ⊆ C T := fun x hx => (show Dense (orbit T x) from hx).mono Submodule.subset_span
  refine ⟨hsub, hHCd.mono hsub, hCG, ?_⟩
  unfold IsMeagre
  apply Filter.mem_of_superset (residual_of_dense_Gδ hHCG hHCd)
  intro x hx
  simp only [mem_compl_iff, mem_diff, not_and, not_not]
  exact fun _ => hx
