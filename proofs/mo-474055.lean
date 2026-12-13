import OMAStatements.S_mo_474055

open Set Filter Topology

namespace OMA.S_mo_474055_Proof

private lemma t2_coinduced_of_closed_eq {D P : Type*} [TopologicalSpace D] [CompactSpace D]
    [T2Space D] (f : D → P) (hf : Function.Surjective f)
    (hE : IsClosed {xy : D × D | f xy.1 = f xy.2}) :
    @T2Space P (TopologicalSpace.coinduced f inferInstance) := by
  let : TopologicalSpace P := TopologicalSpace.coinduced f inferInstance
  rw [t2Space_iff]
  intro u v huv
  obtain ⟨xu, hxu⟩ := hf u
  obtain ⟨xv, hxv⟩ := hf v
  have hK : IsClosed (f ⁻¹' {u}) := by
    have : f ⁻¹' {u} = (fun x : D => (x, xu)) ⁻¹' {xy : D × D | f xy.1 = f xy.2} := by
      ext x; simp [hxu]
    rw [this]
    exact hE.preimage (continuous_id.prodMk continuous_const)
  have hL : IsClosed (f ⁻¹' {v}) := by
    have : f ⁻¹' {v} = (fun x : D => (x, xv)) ⁻¹' {xy : D × D | f xy.1 = f xy.2} := by
      ext x; simp [hxv]
    rw [this]
    exact hE.preimage (continuous_id.prodMk continuous_const)
  have hdisjKL : Disjoint (f ⁻¹' {u}) (f ⁻¹' {v}) := by
    rw [Set.disjoint_iff]
    intro x ⟨hx1, hx2⟩
    exact huv (hx1.symm.trans hx2)
  obtain ⟨U1, V1, hU1, hV1, hKU1, hLV1, hdisjUV⟩ := normal_separation hK hL hdisjKL
  let F1 := U1ᶜ
  let F2 := V1ᶜ
  have h_open_compl_image : ∀ F : Set D, IsClosed F → IsOpen (f '' F)ᶜ := by
    intro F hF
    rw [isOpen_coinduced, preimage_compl, isOpen_compl_iff]
    have himg : f ⁻¹' (f '' F) = Prod.fst '' ({xy : D × D | f xy.1 = f xy.2} ∩ (univ ×ˢ F)) := by
      ext x
      simp only [mem_preimage, mem_image, mem_inter_iff, Set.mem_ofPred_eq, mem_prod, mem_univ,
        true_and, Prod.exists, exists_and_right, exists_eq_right]
      constructor
      · rintro ⟨y, hy, hyx⟩
        exact ⟨y, hyx.symm, hy⟩
      · rintro ⟨y, hxy, hy⟩
        exact ⟨y, hy, hxy.symm⟩
    rw [himg]
    have hcomp : IsCompact ({xy : D × D | f xy.1 = f xy.2} ∩ (univ ×ˢ F)) :=
      (hE.inter (isClosed_univ.prod hF)).isCompact
    exact (hcomp.image continuous_fst).isClosed
  refine ⟨(f '' F1)ᶜ, (f '' F2)ᶜ, h_open_compl_image F1 hU1.isClosed_compl,
    h_open_compl_image F2 hV1.isClosed_compl, ?_, ?_, ?_⟩
  · intro ⟨x, hxF1, hfx⟩
    exact hxF1 (hKU1 hfx)
  · intro ⟨x, hxF2, hfx⟩
    exact hxF2 (hLV1 hfx)
  · rw [Set.disjoint_iff]
    intro p ⟨hp1, hp2⟩
    obtain ⟨x, rfl⟩ := hf p
    have hxUV : x ∈ U1 ∩ V1 := ⟨not_not.mp fun hx => hp1 ⟨x, hx, rfl⟩,
      not_not.mp fun hx => hp2 ⟨x, hx, rfl⟩⟩
    exact hdisjUV.le_bot hxUV

end OMA.S_mo_474055_Proof

theorem OMA.solution : type_of% @OMA.S_mo_474055.main := by
  intro X P _ _ _ _
  constructor
  · rintro ⟨R, hRclosed, hRtrans, f, hf_surj, hf_iff⟩
    let D : Set X := {x : X | R x x}
    have hDclosed : IsClosed D := hRclosed.preimage (continuous_id.prodMk continuous_id)
    have hDcomp : CompactSpace {x : X // R x x} := isCompact_iff_compactSpace.mp hDclosed.isCompact
    let t : TopologicalSpace P := TopologicalSpace.coinduced f inferInstance
    have hE : IsClosed {xy : {x : X // R x x} × {x : X // R x x} | f xy.1 = f xy.2} := by
      have heq : {xy : {x : X // R x x} × {x : X // R x x} | f xy.1 = f xy.2} =
          (fun xy : {x : X // R x x} × {x : X // R x x} => (xy.1.1, xy.2.1)) ⁻¹' {xy : X × X | R xy.1 xy.2} ∩
          (fun xy : {x : X // R x x} × {x : X // R x x} => (xy.2.1, xy.1.1)) ⁻¹' {xy : X × X | R xy.1 xy.2} := by
        ext ⟨x, y⟩
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
        rw [hf_iff x y, hf_iff y x]
        exact le_antisymm_iff
      rw [heq]
      exact (hRclosed.preimage (continuous_subtype_val.comp continuous_fst |>.prodMk
        (continuous_subtype_val.comp continuous_snd))).inter
        (hRclosed.preimage (continuous_subtype_val.comp continuous_snd |>.prodMk
        (continuous_subtype_val.comp continuous_fst)))
    have hT2 : @T2Space P t :=
      @OMA.S_mo_474055_Proof.t2_coinduced_of_closed_eq _ _ _ hDcomp _ f hf_surj hE
    letI := t
    refine ⟨D, t, hDclosed, hT2, ?_, f, continuous_coinduced_rng, hf_surj⟩
    have hle : {uv : P × P | uv.1 ≤ uv.2} =
        (fun xy : {x : X // R x x} × {x : X // R x x} => (f xy.1, f xy.2)) ''
          ((fun xy : {x : X // R x x} × {x : X // R x x} => (xy.1.1, xy.2.1)) ⁻¹' {xy : X × X | R xy.1 xy.2}) := by
      ext ⟨u, v⟩
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_preimage, Prod.exists]
      constructor
      · intro huv
        obtain ⟨x, rfl⟩ := hf_surj u
        obtain ⟨y, rfl⟩ := hf_surj v
        exact ⟨x, y, (hf_iff x y).mpr huv, rfl⟩
      · rintro ⟨x, y, hxy, h⟩
        rw [← (Prod.mk.inj h).1, ← (Prod.mk.inj h).2]
        exact (hf_iff x y).mp hxy
    rw [hle]
    have hcomp : IsCompact ((fun xy : {x : X // R x x} × {x : X // R x x} => (xy.1.1, xy.2.1)) ⁻¹'
        {xy : X × X | R xy.1 xy.2}) :=
      (hRclosed.preimage (continuous_subtype_val.comp continuous_fst |>.prodMk
        (continuous_subtype_val.comp continuous_snd))).isCompact
    have hcont : Continuous (fun xy : {x : X // R x x} × {x : X // R x x} => (f xy.1, f xy.2)) :=
      (continuous_coinduced_rng.comp continuous_fst).prodMk
        (continuous_coinduced_rng.comp continuous_snd)
    haveI : T2Space P := hT2
    exact (hcomp.image hcont).isClosed
  · rintro ⟨D, t, hDclosed, ht2, horder_closed, f, hf_cont, hf_surj⟩
    letI := t
    let R : X → X → Prop := fun x y => ∃ hx : x ∈ D, ∃ hy : y ∈ D, f ⟨x, hx⟩ ≤ f ⟨y, hy⟩
    refine ⟨R, ?_, ?_, ?_⟩
    · have hReq : {xy : X × X | R xy.1 xy.2} =
          (fun p : D × D => (p.1.1, p.2.1)) ''
            ((fun p : D × D => (f p.1, f p.2)) ⁻¹' {uv : P × P | uv.1 ≤ uv.2}) := by
        ext ⟨x, y⟩
        simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_preimage, Prod.exists, Subtype.exists]
        constructor
        · rintro ⟨hx, hy, hle⟩
          exact ⟨x, hx, y, hy, hle, rfl⟩
        · rintro ⟨x', hx', y', hy', hle, h⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact ⟨hx', hy', hle⟩
      rw [hReq]
      have : CompactSpace D := isCompact_iff_compactSpace.mp hDclosed.isCompact
      have hsub_closed : IsClosed ((fun p : D × D => (f p.1, f p.2)) ⁻¹' {uv : P × P | uv.1 ≤ uv.2}) :=
        horder_closed.preimage ((hf_cont.comp continuous_fst).prodMk (hf_cont.comp continuous_snd))
      exact (hsub_closed.isCompact.image
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))).isClosed
    · intro x y z ⟨hx, hy, hxy⟩ ⟨_, hz, hyz⟩
      exact ⟨hx, hz, hxy.trans hyz⟩
    · refine ⟨fun x => f ⟨x.1, x.2.1⟩, ?_, ?_⟩
      · intro p
        obtain ⟨⟨x, hx⟩, hfx⟩ := hf_surj p
        exact ⟨⟨x, hx, hx, le_rfl⟩, hfx⟩
      · intro x y
        constructor
        · rintro ⟨_, _, hle⟩
          exact hle
        · intro hle
          exact ⟨x.2.1, y.2.1, hle⟩
