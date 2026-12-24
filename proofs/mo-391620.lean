import OMAStatements.S_mo_391620
import Mathlib

namespace OMA.W3011.mo391620

open OMA.S_mo_391620

theorem part2 {n : ℕ} (hn : 0 < n) {B : Set (Actions n)}
    (hB : IsOpen B) (hne : B.Nonempty) : ¬ CompactSpace B := by
  intro hc
  have hK : IsCompact B := isCompact_iff_compactSpace.mpr hc
  have hclopen : IsClopen B := ⟨hK.isClosed, hB⟩
  have huniv : B = Set.univ := hclopen.eq_univ hne
  have hbdd : Bornology.IsBounded (Set.univ : Set (Actions n)) := huniv ▸ hK.isBounded
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact NormedSpace.unbounded_univ ℝ (Actions n) hbdd

theorem part1 {n : ℕ} {B : Set (Actions n)} {M ι : Type} [TopologicalSpace M]
    {π : M → B} (hπ : Continuous π) (A : ActionAngleAtlas π ι) :
    HasGlobalAngles A ↔ HasCoboundary A := by
  constructor
  · rintro ⟨e, -, he2⟩
    choose s hs hs' using he2
    refine ⟨s, hs, ?_⟩
    intro i j x hi hj
    rw [← hs' i x hi, ← hs' j x hj]
  · rintro ⟨s, hs, hcob⟩
    choose idx hidx using A.cover
    let F : M → B × Angles n := fun x =>
      (π x, (A.chart (idx (π x)) ⟨x, hidx (π x)⟩).2 - s (idx (π x)) ⟨π x, hidx (π x)⟩)
    let G : B × Angles n → M := fun z =>
      ((A.chart (idx z.1)).symm (⟨z.1, hidx z.1⟩, z.2 + s (idx z.1) ⟨z.1, hidx z.1⟩)).val
    have hF : ∀ i x (hi : π x ∈ A.patch i),
        F x = (π x, (A.chart i ⟨x, hi⟩).2 - s i ⟨π x, hi⟩) := by
      intro i x hi
      simp only [F]
      rw [hcob (idx (π x)) i x (hidx (π x)) hi]
    have hbase : ∀ i (y : (π ⁻¹' A.patch i : Set M)), π y.val = (A.chart i y).1.val :=
      fun i y => (A.chart_base i y).symm
    have hchart : ∀ i x (hi : π x ∈ A.patch i),
        A.chart i ⟨x, hi⟩ = (⟨π x, hi⟩, (A.chart i ⟨x, hi⟩).2) := by
      intro i x hi
      ext
      · rw [A.chart_base]
      · rfl
    have hG : ∀ i (b : B) (hb : b ∈ A.patch i) (θ : Angles n),
        G (b, θ) = ((A.chart i).symm (⟨b, hb⟩, θ + s i ⟨b, hb⟩)).val := by
      intro i b hb θ
      set y := (A.chart (idx b)).symm (⟨b, hidx b⟩, θ + s (idx b) ⟨b, hidx b⟩) with hy
      have hyc : A.chart (idx b) y = (⟨b, hidx b⟩, θ + s (idx b) ⟨b, hidx b⟩) := by
        rw [hy, Homeomorph.apply_symm_apply]
      have hπy : π y.val = b := by
        rw [hbase (idx b) y, hyc]
      have hyi : π y.val ∈ A.patch i := by rw [hπy]; exact hb
      have hc := hcob i (idx b) y.val hyi y.2
      have hy' : (⟨y.val, y.2⟩ : (π ⁻¹' A.patch (idx b) : Set M)) = y := rfl
      have hsb : s (idx b) ⟨π y.val, y.2⟩ = s (idx b) ⟨b, hidx b⟩ := by
        congr 1; exact Subtype.ext hπy
      rw [hy', hyc, hsb] at hc
      simp only [add_sub_cancel_right] at hc
      show y.val = _
      have : A.chart i ⟨y.val, hyi⟩ = (⟨b, hb⟩, θ + s i ⟨b, hb⟩) := by
        rw [hchart i y.val hyi]
        refine Prod.ext (Subtype.ext hπy) ?_
        show (A.chart i ⟨y.val, hyi⟩).2 = θ + s i ⟨b, hb⟩
        have hsi : s i ⟨π y.val, hyi⟩ = s i ⟨b, hb⟩ := by
          congr 1; exact Subtype.ext hπy
        rw [← hsi, ← hc, sub_add_cancel]
      rw [← this, Homeomorph.symm_apply_apply]
    have hleft : ∀ x, G (F x) = x := by
      intro x
      have := hG (idx (π x)) (π x) (hidx (π x))
        ((A.chart (idx (π x)) ⟨x, hidx (π x)⟩).2 - s (idx (π x)) ⟨π x, hidx (π x)⟩)
      show G (π x, _) = x
      rw [this, sub_add_cancel, ← hchart, Homeomorph.symm_apply_apply]
    have hright : ∀ z, F (G z) = z := by
      rintro ⟨b, θ⟩
      set i := idx b
      set y := (A.chart i).symm (⟨b, hidx b⟩, θ + s i ⟨b, hidx b⟩) with hy
      have hyc : A.chart i y = (⟨b, hidx b⟩, θ + s i ⟨b, hidx b⟩) := by
        rw [hy, Homeomorph.apply_symm_apply]
      have hπy : π y.val = b := by
        rw [hbase i y, hyc]
      have hGz : G (b, θ) = y.val := rfl
      rw [hGz, hF i y.val y.2]
      have hy' : (⟨y.val, y.2⟩ : (π ⁻¹' A.patch i : Set M)) = y := rfl
      rw [hy', hyc]
      have hsb : s i ⟨π y.val, y.2⟩ = s i ⟨b, hidx b⟩ := by
        congr 1; exact Subtype.ext hπy
      rw [hsb, hπy, add_sub_cancel_right]
    have hFcont : Continuous F := by
      rw [continuous_iff_continuousAt]
      intro x
      set i := idx (π x)
      have hU : IsOpen (π ⁻¹' A.patch i : Set M) := (A.isOpen_patch i).preimage hπ
      have hcon : ContinuousOn F (π ⁻¹' A.patch i) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have e : (fun y : (π ⁻¹' A.patch i : Set M) => F y.val) = fun y =>
            (π y.val, (A.chart i y).2 - s i ⟨π y.val, y.2⟩) := by
          funext y
          rw [hF i y.val y.2]
        show Continuous (fun y : (π ⁻¹' A.patch i : Set M) => F y.val)
        rw [e]
        refine Continuous.prodMk (hπ.comp continuous_subtype_val) ?_
        refine Continuous.sub (continuous_snd.comp (A.chart i).continuous) ?_
        exact (hs i).1.comp ((hπ.comp continuous_subtype_val).subtype_mk _)
      exact hcon.continuousAt (hU.mem_nhds (hidx (π x)))
    have hGcont : Continuous G := by
      rw [continuous_iff_continuousAt]
      rintro ⟨b, θ⟩
      set i := idx b
      have hW : IsOpen ((Prod.fst ⁻¹' A.patch i) : Set (B × Angles n)) :=
        (A.isOpen_patch i).preimage continuous_fst
      have hcon : ContinuousOn G (Prod.fst ⁻¹' A.patch i) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have e : (fun z : ((Prod.fst ⁻¹' A.patch i) : Set (B × Angles n)) => G z.val) = fun z =>
            ((A.chart i).symm (⟨z.val.1, z.2⟩, z.val.2 + s i ⟨z.val.1, z.2⟩)).val := by
          funext z
          exact hG i z.val.1 z.2 z.val.2
        show Continuous (fun z : ((Prod.fst ⁻¹' A.patch i) : Set (B × Angles n)) => G z.val)
        rw [e]
        refine continuous_subtype_val.comp ((A.chart i).symm.continuous.comp ?_)
        have h1 : Continuous fun z : ((Prod.fst ⁻¹' A.patch i) : Set (B × Angles n)) =>
            (⟨z.val.1, z.2⟩ : A.patch i) :=
          (continuous_fst.comp continuous_subtype_val).subtype_mk _
        refine Continuous.prodMk h1 ?_
        exact (continuous_snd.comp continuous_subtype_val).add ((hs i).1.comp h1)
      exact hcon.continuousAt (hW.mem_nhds (hidx b))
    let e : M ≃ₜ (B × Angles n) :=
      { toFun := F, invFun := G, left_inv := hleft, right_inv := hright,
        continuous_toFun := hFcont, continuous_invFun := hGcont }
    refine ⟨e, fun x => rfl, fun i => ⟨s i, hs i, fun x hi => ?_⟩⟩
    show (F x).2 = _
    rw [hF i x hi]

end OMA.W3011.mo391620

theorem OMA.solution : type_of% @OMA.S_mo_391620.main :=
  ⟨fun _ hπ A => OMA.W3011.mo391620.part1 hπ A,
   fun hn _ hB hne => OMA.W3011.mo391620.part2 hn hB hne⟩
