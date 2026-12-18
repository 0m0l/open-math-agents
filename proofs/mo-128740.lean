import OMAStatements.S_mo_128740
import Mathlib

-- Problem: mo-128740
-- Upstream: https://mathoverflow.net/questions/128740
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat OMA.S_mo_128740 in
theorem OMA.solution : type_of% @OMA.S_mo_128740.main := by
  intro X P
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  constructor
  · intro h ι U
    constructor
    · have : Mono (augmentedCech P U).f := by
        rw [AddCommGrpCat.mono_iff_injective]
        intro s t hst
        obtain ⟨g, -, hg⟩ := h U (fun i => P.map (Opens.leSupr U i).op s) (by
          intro i j
          have h0 := ConcreteCategory.congr_hom ((augmentedCech P U).zero) s
          have h1 := congrFun (congrFun h0 i) j
          exact sub_eq_zero.mp h1)
        have a := hg s (fun i => rfl)
        have b := hg t (fun i => (congrFun hst i).symm)
        exact a.trans b.symm
      exact isZero_kernel_of_mono _
    · rw [← ShortComplex.exact_iff_isZero_homology, ShortComplex.ab_exact_iff]
      intro x hx
      obtain ⟨g, hg, -⟩ := h U x (by
        intro i j
        have h1 := congrFun (congrFun hx i) j
        exact sub_eq_zero.mp h1)
      exact ⟨g, funext fun i => hg i⟩
  · intro h ι U sf hc
    obtain ⟨h1, h2⟩ := h ι U
    have hm : Mono (augmentedCech P U).f := Preadditive.mono_of_isZero_kernel _ h1
    rw [AddCommGrpCat.mono_iff_injective] at hm
    rw [← ShortComplex.exact_iff_isZero_homology, ShortComplex.ab_exact_iff] at h2
    obtain ⟨g, hg⟩ := h2 (sf : ∀ i, P.obj (op (U i))) (funext fun i => funext fun j =>
      sub_eq_zero.mpr (hc i j))
    refine ⟨g, fun i => congrFun hg i, fun t ht => hm ?_⟩
    exact (funext fun i => ht i).trans hg.symm
