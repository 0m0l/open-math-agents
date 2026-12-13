import OMAReductions.R_wp_connellys_blooming_conjecture_R1_H2_R1

/-!
# Facets containing triangular cells of an embedded polyhedral net

Credit: @connoranderson. The statement is due to @Dolcruz and the reduction to @pRizz.
Each triangular cell maps into a supporting plane by convex separation. Its affine map is
injective on the paper, so the mapped interior is relatively open in that plane.

The geometric net conventions are from Demaine et al., *Continuous Blooming of Convex
Polyhedra*, https://arxiv.org/abs/0906.2461.
-/

open Set Filter Topology OMA.S_wp_connellys_blooming_conjecture

namespace FoldedFacet

private lemma injective_of_interior (A : Paper →ᵃ[ℝ] Space) {T : Set Paper}
    (hT : (interior T).Nonempty) (hinj : InjOn A (interior T)) : Function.Injective A := by
  obtain ⟨p, hp⟩ := hT
  apply A.linear_injective_iff.mp
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  have hlim : Tendsto (fun t : ℝ => t • v + p) (𝓝[>] 0) (𝓝 p) := by
    have hc : Continuous (fun t : ℝ => t • v + p) := by fun_prop
    simpa using hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, ht'⟩ := (hpos.and (hlim.eventually (isOpen_interior.mem_nhds hp))).exists
  have hEq : A (t • v + p) = A p := by
    change A ((t • v) +ᵥ p) = A p
    rw [A.map_vadd, map_smul, show A.linear v = 0 from hv, smul_zero, zero_vadd]
  have hs : t • v = 0 := by
    exact add_right_cancel (show t • v + p = 0 + p by simpa only [zero_add] using hinj ht' hp hEq)
  exact (smul_eq_zero.mp hs).resolve_left (ne_of_gt ht)

private lemma support {P : Set Space} (hPc : Convex ℝ P) (hPclosed : IsClosed P)
    (hPi : (interior P).Nonempty) {T : Set Paper} (hT : Convex ℝ T) (hTne : T.Nonempty)
    (A : Paper →ᵃ[ℝ] Space) (hmap : A '' T ⊆ frontier P) :
    ∃ F : Set Space, IsExposed ℝ P F ∧ A '' T ⊆ F ∧ (interior F) = ∅ := by
  have hdis : Disjoint (interior P) (A '' T) := by
    apply Set.disjoint_left.mpr
    intro y hy hym
    exact (hmap hym).2 hy
  obtain ⟨L, r, hi, ht⟩ := geometric_hahn_banach_open hPc.interior isOpen_interior
    (hT.affine_image A) hdis
  have hbound : ∀ y ∈ P, L y ≤ r := by
    have hclosed : IsClosed {y : Space | L y ≤ r} := isClosed_le L.continuous continuous_const
    have h : closure (interior P) ⊆ {y : Space | L y ≤ r} :=
      closure_minimal (fun y hy => (hi y hy).le) hclosed
    rw [hPc.closure_interior_eq_closure_of_nonempty_interior hPi, hPclosed.closure_eq] at h
    exact fun _ hy => h hy
  have hs : A '' T ⊆ L.toExposed P := by
    intro y hy
    refine ⟨?_, fun w hw => (hbound w hw).trans (ht y hy)⟩
    simpa [hPclosed.closure_eq] using (hmap hy).1
  have hExp : IsExposed ℝ P (L.toExposed P) := ContinuousLinearMap.toExposed.isExposed
  refine ⟨_, hExp, hs, ?_⟩
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  have hyp : y ∈ interior P := interior_mono hExp.subset hy
  obtain ⟨p, hp⟩ := hTne
  have hm := (interior_subset hy).2 (A p) (hs (mem_image_of_mem A hp)).1
  exact (hi y hyp).not_ge ((ht _ (mem_image_of_mem A hp)).trans hm)

private lemma full_plane {P F : Set Space} {T : Set Paper}
    (hP : Convex ℝ P) (hF : IsExposed ℝ P F) (hFi : interior F = ∅)
    (hTi : (interior T).Nonempty) (A : Paper →ᵃ[ℝ] Space) (hinj : Function.Injective A)
    (hsub : A '' T ⊆ F) :
    Module.finrank ℝ (vectorSpan ℝ F) = 2 ∧ MapsTo A (interior T) (intrinsicInterior ℝ F) := by
  classical
  let E := (⊤ : AffineSubspace ℝ Paper).map A
  let S := affineSpan ℝ F
  let e : Paper ≃ᵃ[ℝ] E := (AffineSubspace.topEquiv ℝ Paper Paper).symm.trans
    ((⊤ : AffineSubspace ℝ Paper).equivMapOfInjective A hinj)
  have hEdim : Module.finrank ℝ E.direction = 2 := by
    rw [← e.linear.finrank_eq]
    simp [Paper]
  have hES : E ≤ S := by
    change (⊤ : AffineSubspace ℝ Paper).map A ≤ affineSpan ℝ F
    have ht : affineSpan ℝ T = ⊤ := top_unique <|
      (isOpen_interior.affineSpan_eq_top hTi).symm.trans_le (affineSpan_mono ℝ interior_subset)
    rw [← ht, AffineSubspace.map_span]
    exact affineSpan_mono _ hsub
  have hEn : (E : Set Space).Nonempty := ⟨_, (e 0).property⟩
  have hSn : (S : Set Space).Nonempty := hEn.mono hES
  have hSne : S ≠ ⊤ := by
    intro hs
    have hn := (hF.convex hP).interior_nonempty_iff_affineSpan_eq_top.mpr hs
    simp [hFi] at hn
  have hSd : Module.finrank ℝ S.direction = 2 := by
    have hmax : Module.finrank ℝ S.direction < 3 :=
      (Submodule.finrank_lt ((AffineSubspace.direction_eq_top_iff_of_nonempty hSn).not.mpr hSne)).trans_eq
        (by simp [Space])
    exact Nat.le_antisymm (by omega) (hEdim ▸ Submodule.finrank_mono (AffineSubspace.direction_le hES))
  have heq := AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
    (Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hES) (hEdim.trans hSd.symm))
    hEn hES
  refine ⟨?_, ?_⟩
  · rw [← direction_affineSpan ℝ F]
    exact hSd
  intro x hx
  have hopen : IsOpen (e '' interior T) := e.toContinuousAffineEquiv.toHomeomorph.isOpenMap _ isOpen_interior
  have hinc : e '' interior T ⊆ (Subtype.val : E → Space) ⁻¹' F := by
    rintro _ ⟨y, hy, rfl⟩
    exact hsub (mem_image_of_mem A (interior_subset hy))
  have hmem := interior_mono hinc (hopen.interior_eq.symm ▸ mem_image_of_mem e hx)
  change A x ∈ (Subtype.val : S → Space) '' interior (Subtype.val ⁻¹' F)
  rw [← heq]
  exact ⟨e x, hmem, rfl⟩

end FoldedFacet

open FoldedFacet in
theorem OMA.solution : OMA.R_wp_connellys_blooming_conjecture_R1_H2_R1.H1 := by
  intro vertices
  dsimp only
  let P := convexHull ℝ (vertices : Set Space)
  intro hP D folded flat hn
  change (interior P).Nonempty at hP
  change IsNet P D folded flat at hn
  obtain ⟨cells, hc, hcells⟩ := hn.1.2.2
  refine ⟨cells, hc, ?_⟩
  intro v hv
  obtain ⟨hint, A, hA⟩ := hcells v hv
  have hsub : triangle v ⊆ D := by
    rw [hc]
    exact fun x hx => mem_iUnion₂.mpr ⟨v, hv, hx⟩
  have hi : InjOn A (interior (triangle v)) := by
    intro x hx y hy he
    apply hn.2.2.1 x (interior_mono hsub hx) y (hsub (interior_subset hy))
    simpa only [hA (interior_subset hx), hA (interior_subset hy)] using he
  have hfront : A '' triangle v ⊆ frontier P := by
    rintro _ ⟨x,hx,rfl⟩
    rw [← hA hx, ← hn.2.1]
    exact mem_image_of_mem _ (hsub hx)
  have hclosed : IsClosed P := (vertices.finite_toSet.isCompact_convexHull ℝ).isClosed
  obtain ⟨F,hF,hsubF,hFi⟩ := support (convex_convexHull ℝ _) hclosed hP
    (convex_convexHull ℝ _) (hint.mono interior_subset) A hfront
  obtain ⟨hd,hm⟩ := full_plane (convex_convexHull ℝ _) hF hFi hint A
    (injective_of_interior A hint hi) hsubF
  refine ⟨hint, ⟨A, hA⟩, F, hF, hd, ?_⟩
  exact fun x hx => hA (interior_subset hx) ▸ hm hx
