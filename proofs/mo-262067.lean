import OMAStatements.S_mo_262067

namespace OMA.P_mo_262067

open Set Topology Function OMA.S_mo_262067

private abbrev Cylinder := AddCircle (2 : ℝ) × ℝ

private abbrev bandMk : Cylinder → OpenMobiusBand := @Quotient.mk' Cylinder bandRel

private theorem bandMk_eq (p q : Cylinder) : bandMk p = bandMk q ↔ p = q ∨ turn p = q :=
  ⟨Quotient.exact (s := bandRel), Quotient.sound (s := bandRel)⟩

private theorem continuous_turn : Continuous turn := by
  unfold turn
  fun_prop

private theorem open_bandMk : IsOpenMap bandMk := by
  intro U hU
  rw [← (isQuotientMap_quotient_mk' (s := bandRel)).isCoinducing.isOpen_preimage]
  have heq : bandMk ⁻¹' (bandMk '' U) = U ∪ turn ⁻¹' U := by
    ext p
    change (∃ q ∈ U, bandMk q = bandMk p) ↔ p ∈ U ∨ turn p ∈ U
    constructor
    · rintro ⟨q, hq, hpq⟩
      rcases (bandMk_eq p q).mp hpq.symm with h | h
      · left
        rwa [h]
      · right
        rwa [h]
    · rintro (hp | hp)
      · exact ⟨p, hp, rfl⟩
      · exact ⟨turn p, hp, ((bandMk_eq p (turn p)).mpr (Or.inr rfl)).symm⟩
  rw [heq]
  exact hU.union (hU.preimage continuous_turn)

private theorem hausdorff_band : T2Space OpenMobiusBand := by
  have hq : IsOpenQuotientMap bandMk :=
    .of_isOpenMap_isQuotientMap open_bandMk isQuotientMap_quotient_mk'
  apply (t2Space_iff_of_isOpenQuotientMap hq).mpr
  have h₁ : IsClosed {p : Cylinder × Cylinder | p.1 = p.2} :=
    isClosed_eq continuous_fst continuous_snd
  have h₂ : IsClosed {p : Cylinder × Cylinder | turn p.1 = p.2} :=
    isClosed_eq (continuous_turn.comp continuous_fst) continuous_snd
  convert h₁.union h₂ using 1
  ext p
  exact bandMk_eq p.1 p.2

private def toCylinder (p : ℝ × ℝ) : Cylinder := (p.1, p.2)

private def project (p : ℝ × ℝ) : OpenMobiusBand := bandMk (toCylinder p)

private theorem continuous_project : Continuous project :=
  continuous_quotient_mk'.comp
    ((QuotientAddGroup.continuous_mk.comp continuous_fst).prodMk continuous_snd)

private theorem open_project : IsOpenMap project :=
  open_bandMk.comp (QuotientAddGroup.isOpenMap_coe.prodMap IsOpenMap.id)

private theorem surjective_project : Surjective project := by
  intro x
  obtain ⟨⟨u, y⟩, rfl⟩ := Quotient.exists_rep x
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective u
  exact ⟨(r, y), rfl⟩

private def strip (a : ℝ) : Set (ℝ × ℝ) := Prod.fst ⁻¹' Ioo a (a + 1)

private theorem open_strip (a : ℝ) : IsOpen (strip a) := isOpen_Ioo.preimage continuous_fst

private theorem injectiveOn_project (a : ℝ) : InjOn project (strip a) := by
  let _ : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  intro p hp q hq heq
  change a < p.1 ∧ p.1 < a + 1 at hp
  change a < q.1 ∧ q.1 < a + 1 at hq
  have hleft : p.1 ∈ Ico a (a + (2 : ℝ)) := ⟨hp.1.le, by linarith [hp.2]⟩
  have hright : q.1 ∈ Ico a (a + (2 : ℝ)) := ⟨hq.1.le, by linarith [hq.2]⟩
  rcases (bandMk_eq (toCylinder p) (toCylinder q)).mp heq with h | h
  · exact Prod.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico hleft hright).mp
      (congrArg (fun t : Cylinder => t.1) h)) (congrArg (fun t : Cylinder => t.2) h)
  · have hshift : p.1 + 1 ∈ Ico a (a + (2 : ℝ)) := ⟨by linarith [hp.1], by linarith [hp.2]⟩
    have hval : ((↑(p.1 + 1) : AddCircle (2 : ℝ))) = (q.1 : AddCircle (2 : ℝ)) := by
      rw [AddCircle.coe_add]
      exact congrArg Prod.fst h
    have hpq := (AddCircle.coe_eq_coe_iff_of_mem_Ico hshift hright).mp hval
    linarith [hp.1, hq.2]

private theorem band_surface : IsNonorientableSurface OpenMobiusBand := by
  refine ⟨hausdorff_band, TopologicalSpace.Quotient.secondCountableTopology open_bandMk, ?_,
    id, .id⟩
  intro x
  obtain ⟨p, rfl⟩ := surjective_project x
  let a := p.1 - 1 / 2
  have hp : p ∈ strip a := by
    change a < p.1 ∧ p.1 < a + 1
    dsimp [a]
    constructor <;> linarith
  refine Or.inl ⟨strip a, open_strip a, fun q => project q, ?_, ⟨⟨p, hp⟩, rfl⟩⟩
  exact .of_continuous_injective_isOpenMap (continuous_project.comp continuous_subtype_val)
    (fun u v h => Subtype.ext (injectiveOn_project a u.property v.property h))
    (open_project.comp (open_strip a).isOpenMap_subtype_val)

private noncomputable def pointOn (c : ℝ) (z : Circle) : ℝ × ℝ :=
  ((z : ℂ).re / 4, (z : ℂ).im + c)

private theorem pointOn_mem (c : ℝ) (z : Circle) : pointOn c z ∈ strip (-1 / 2) := by
  have hz := abs_le.mp ((Complex.abs_re_le_norm (z : ℂ)).trans_eq (Circle.norm_coe z))
  change -1 / 2 < (z : ℂ).re / 4 ∧ (z : ℂ).re / 4 < -1 / 2 + 1
  constructor <;> linarith [hz.1, hz.2]

private noncomputable def curve (c : ℝ) : Curve OpenMobiusBand := project ∘ pointOn c

private theorem pointOn_eq {c d : ℝ} {z w : Circle} (h : curve c z = curve d w) :
    pointOn c z = pointOn d w :=
  injectiveOn_project (-1 / 2) (pointOn_mem c z) (pointOn_mem d w) h

private theorem embedded_curve (c : ℝ) : IsEmbedding (curve c) := by
  have hc : Continuous (pointOn c) := by
    unfold pointOn
    fun_prop
  let _ : T2Space OpenMobiusBand := hausdorff_band
  refine ((continuous_project.comp hc).isClosedEmbedding ?_).isEmbedding
  intro z w h
  have hp := pointOn_eq h
  have hr := congrArg Prod.fst hp
  have hi := congrArg Prod.snd hp
  apply Circle.ext
  apply Complex.ext
  · change (z : ℂ).re / 4 = (w : ℂ).re / 4 at hr
    linarith
  · change (z : ℂ).im + c = (w : ℂ).im + c at hi
    linarith

private theorem isotopic_curve (c d : ℝ) : Isotopic (curve c) (curve d) := by
  let F : unitInterval × Circle → OpenMobiusBand :=
    fun p => curve (c + (p.1 : ℝ) * (d - c)) p.2
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · have h : Continuous (fun p : unitInterval × Circle =>
        ((p.2 : ℂ).re / 4, (p.2 : ℂ).im + (c + (p.1 : ℝ) * (d - c)))) := by
      fun_prop
    exact continuous_project.comp h
  · intro t
    exact embedded_curve (c + (t : ℝ) * (d - c))
  · intro z
    simp [F]
  · intro z
    simp [F]

private def topPoint : Circle := ⟨Complex.I, by
  change Complex.I ∈ Metric.sphere (0 : ℂ) 1
  simp⟩

private def bottomPoint : Circle := ⟨-Complex.I, by
  change -Complex.I ∈ Metric.sphere (0 : ℂ) 1
  simp⟩

private theorem im_bounds (z : Circle) : -(1 : ℝ) ≤ (z : ℂ).im ∧ (z : ℂ).im ≤ 1 :=
  abs_le.mp ((Complex.abs_im_le_norm (z : ℂ)).trans_eq (Circle.norm_coe z))

private theorem meeting : (range (curve 0) ∩ range (curve 2)).Nonempty := by
  refine ⟨curve 0 topPoint, ⟨topPoint, rfl⟩, ⟨bottomPoint, ?_⟩⟩
  apply congrArg project
  change ((-Complex.I).re / 4, (-Complex.I).im + 2) =
    (Complex.I.re / 4, Complex.I.im + 0)
  apply Prod.ext <;> norm_num

private theorem only_one_meeting : (range (curve 0) ∩ range (curve 2)).Subsingleton := by
  have one : ∀ x ∈ range (curve 0) ∩ range (curve 2), x = curve 0 topPoint := by
    rintro x ⟨⟨z, rfl⟩, ⟨w, hw⟩⟩
    have hp := congrArg Prod.snd (pointOn_eq hw.symm)
    change (z : ℂ).im + 0 = (w : ℂ).im + 2 at hp
    have him : (z : ℂ).im = 1 := by linarith [(im_bounds z).2, (im_bounds w).1]
    have hnorm := Circle.normSq_coe z
    rw [Complex.normSq_apply, him] at hnorm
    have hre : (z : ℂ).re = 0 := by nlinarith
    have hz : z = topPoint := Circle.ext (Complex.ext hre him)
    rw [hz]
  intro x hx y hy
  exact (one x hx).trans (one y hy).symm

private theorem apart : range (curve 0) ∩ range (curve 3) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨⟨z, rfl⟩, ⟨w, hw⟩⟩
  have hp := congrArg Prod.snd (pointOn_eq hw.symm)
  change (z : ℂ).im + 0 = (w : ℂ).im + 3 at hp
  linarith [(im_bounds z).2, (im_bounds w).1]

private theorem no_bigon : ¬ CoboundBigon (curve 0) (curve 2) := by
  rintro ⟨d, u, v, _, hu, _, hau, hbv, h0, h1, _, _⟩
  have hz : u 0 ∈ range (curve 0) ∩ range (curve 2) :=
    ⟨hau ⟨0, rfl⟩, hbv ⟨0, h0.symm⟩⟩
  have ho : u 1 ∈ range (curve 0) ∩ range (curve 2) :=
    ⟨hau ⟨1, rfl⟩, hbv ⟨1, h1.symm⟩⟩
  have h := hu.injective (only_one_meeting hz ho)
  have hv := congrArg (fun t : unitInterval => (t : ℝ)) h
  norm_num at hv

end OMA.P_mo_262067

open OMA.S_mo_262067 OMA.P_mo_262067 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_262067.main) := by
  intro h
  have hmin := (h OpenMobiusBand band_surface (curve 0) (curve 2)
    (embedded_curve 0) (embedded_curve 2)).mpr no_bigon
  have hle := hmin (curve 0) (curve 3) (isotopic_curve 0 0) (isotopic_curve 2 3)
  rw [apart, Set.encard_empty] at hle
  exact (not_lt_of_ge hle) meeting.encard_pos
