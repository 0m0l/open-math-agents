import OMAStatements.S_mo_391620
import Mathlib
namespace OMA.P_mo_391620
open OMA.S_mo_391620

lemma part2 {n : ℕ} (hn : 0 < n) {B : Set (Actions n)} (hB : IsOpen B) (hne : B.Nonempty) :
    ¬ CompactSpace B := by
  intro hc
  have hK : IsCompact B := isCompact_iff_compactSpace.mpr hc
  have hU : B = Set.univ := IsClopen.eq_univ ⟨hK.isClosed, hB⟩ hne
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hb := hK.isBounded
  rw [hU] at hb
  exact NormedSpace.unbounded_univ ℝ (Actions n) hb

lemma part1 {n : ℕ} {B : Set (Actions n)} {M ι : Type} [TopologicalSpace M]
    {π : M → B} (hπ : Continuous π) (A : ActionAngleAtlas π ι) :
    HasGlobalAngles A ↔ HasCoboundary A := by
  constructor
  · rintro ⟨e, -, hs⟩
    choose s hs using hs
    exact ⟨s, fun i => (hs i).1, fun i j x hi hj => by rw [← (hs i).2 x hi, ← (hs j).2 x hj]⟩
  · rintro ⟨s, hsc, hcob⟩
    choose idx hidx using A.cover
    let ang : M → Angles n := fun x =>
      (A.chart (idx (π x)) ⟨x, hidx (π x)⟩).2 - s (idx (π x)) ⟨π x, hidx (π x)⟩
    have key : ∀ i x (hi : π x ∈ A.patch i),
        ang x = (A.chart i ⟨x, hi⟩).2 - s i ⟨π x, hi⟩ := fun i x hi => hcob _ _ _ _ _
    let F : M → B × Angles n := fun x => (π x, ang x)
    let G : B × Angles n → M := fun p =>
      ((A.chart (idx p.1)).symm (⟨p.1, hidx p.1⟩, p.2 + s (idx p.1) ⟨p.1, hidx p.1⟩)).val
    have hR : ∀ i (b : B) θ (hb : b ∈ A.patch i),
        F ((A.chart i).symm (⟨b, hb⟩, θ + s i ⟨b, hb⟩)).val = (b, θ) := by
      intro i b θ hb
      set z := (A.chart i).symm (⟨b, hb⟩, θ + s i ⟨b, hb⟩) with hz
      have hcz : A.chart i z = (⟨b, hb⟩, θ + s i ⟨b, hb⟩) := by rw [hz]; simp
      have hpb : π z.val = b := by
        rw [← A.chart_base i z, hcz]
      have hmem : π z.val ∈ A.patch i := z.2
      have e1 : (⟨z.val, hmem⟩ : (π ⁻¹' A.patch i : Set M)) = z := rfl
      have e2 : (⟨π z.val, hmem⟩ : A.patch i) = ⟨b, hb⟩ := Subtype.ext hpb
      show (π z.val, ang z.val) = (b, θ)
      rw [key i z.val hmem, e1, e2, hcz, hpb]
      simp
    have hL : ∀ x, G (F x) = x := by
      intro x
      let i := idx (π x)
      have hx : π x ∈ A.patch i := hidx (π x)
      show ((A.chart i).symm (⟨π x, hx⟩, ang x + s i ⟨π x, hx⟩)).val = x
      have hc1 : (A.chart i ⟨x, hx⟩).1 = ⟨π x, hx⟩ := Subtype.ext (A.chart_base i ⟨x, hx⟩)
      have hc2 : ang x + s i ⟨π x, hx⟩ = (A.chart i ⟨x, hx⟩).2 := by
        rw [key i x hx]; abel
      rw [hc2, ← hc1]
      simp
    have hRi : ∀ p, F (G p) = p := fun p => hR (idx p.1) p.1 p.2 (hidx p.1)
    have hGeq : ∀ i (b : B) θ (hb : b ∈ A.patch i),
        G (b, θ) = ((A.chart i).symm (⟨b, hb⟩, θ + s i ⟨b, hb⟩)).val := by
      intro i b θ hb
      have h1 := hRi (b, θ)
      have h2 := hR i b θ hb
      rw [← hL (G (b, θ)), h1, ← h2, hL]
    have hFc : Continuous F := by
      refine hπ.prodMk ?_
      rw [continuous_iff_continuousAt]
      intro x0
      let i := idx (π x0)
      have hU : IsOpen (π ⁻¹' A.patch i) := (A.isOpen_patch i).preimage hπ
      refine ContinuousOn.continuousAt ?_ (hU.mem_nhds (hidx (π x0)))
      rw [continuousOn_iff_continuous_domRestrict]
      have : (π ⁻¹' A.patch i).domRestrict ang =
          fun u => (A.chart i u).2 - s i ⟨π u.val, u.2⟩ := by
        funext u; exact key i u.val u.2
      rw [this]
      exact (continuous_snd.comp (A.chart i).continuous).sub
        ((hsc i).1.comp ((hπ.comp continuous_subtype_val).subtype_mk _))
    have hGc : Continuous G := by
      rw [continuous_iff_continuousAt]
      rintro ⟨b0, θ0⟩
      let i := idx b0
      have hV : IsOpen ((A.patch i : Set B) ×ˢ (Set.univ : Set (Angles n))) :=
        (A.isOpen_patch i).prod isOpen_univ
      refine ContinuousOn.continuousAt ?_ (hV.mem_nhds ⟨hidx b0, trivial⟩)
      rw [continuousOn_iff_continuous_domRestrict]
      have : ((A.patch i : Set B) ×ˢ (Set.univ : Set (Angles n))).domRestrict G =
          fun u => ((A.chart i).symm (⟨u.val.1, u.2.1⟩, u.val.2 + s i ⟨u.val.1, u.2.1⟩)).val := by
        funext u; exact hGeq i u.val.1 u.val.2 u.2.1
      rw [this]
      have hb : Continuous (fun u : ((A.patch i : Set B) ×ˢ (Set.univ : Set (Angles n))) =>
          (⟨u.val.1, u.2.1⟩ : A.patch i)) :=
        (continuous_fst.comp continuous_subtype_val).subtype_mk _
      exact continuous_subtype_val.comp ((A.chart i).symm.continuous.comp
        (hb.prodMk ((continuous_snd.comp continuous_subtype_val).add ((hsc i).1.comp hb))))
    let e : M ≃ₜ (B × Angles n) :=
      { toFun := F, invFun := G, left_inv := hL, right_inv := hRi,
        continuous_toFun := hFc, continuous_invFun := hGc }
    refine ⟨e, fun x => rfl, fun i => ⟨s i, hsc i, fun x hi => key i x hi⟩⟩

end OMA.P_mo_391620

/-- Global angles give the coboundary directly; conversely the coboundary makes
angle = chart angle − shift independent of the chart, and gluing the local charts yields the
homeomorphism. A compact open nonempty subset of ℝⁿ would be clopen, hence all of ℝⁿ, which is
unbounded. -/
theorem OMA.solution : type_of% @OMA.S_mo_391620.main :=
  ⟨fun _ hπ A => OMA.P_mo_391620.part1 hπ A,
   fun hn _ hB hne => OMA.P_mo_391620.part2 hn hB hne⟩
