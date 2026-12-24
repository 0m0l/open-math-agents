import OMAStatements.S_mo_262957

open OMA.S_mo_262957
open Set

namespace OMA.P_mo_262957

universe u v

lemma target_sub {X : Type u} (c : Chart.{u,v} X) :
    c.coordinates.target ⊆ quadrant c := by
  obtain ⟨U, _, h⟩ := c.targetOpen
  intro y hy
  rw [h] at hy
  exact hy.1

lemma openIn_of_local {E : Type*} [TopologicalSpace E] {Q S : Set E} (hS : S ⊆ Q)
    (h : ∀ x ∈ S, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ Q ∩ U ⊆ S) : OpenIn Q S := by
  choose! U hU using h
  refine ⟨⋃ x ∈ S, U x, isOpen_biUnion (fun x hx => (hU x hx).1), ?_⟩
  ext y
  constructor
  · intro hy
    exact ⟨hS hy, mem_biUnion hy (hU y hy).2.1⟩
  · rintro ⟨hyQ, hyU⟩
    rw [mem_iUnion₂] at hyU
    obtain ⟨x, hx, hyx⟩ := hyU
    exact (hU x hx).2.2 ⟨hyQ, hyx⟩

lemma dir_trans {X : Type u} (k : ℕ) (A : Set (Chart.{u,v} X))
    (hcov : ∀ x : X, ∃ d ∈ A, x ∈ d.coordinates.source) (c e : Chart.{u,v} X)
    (hc : ∀ d ∈ A, Compatible k c d) (he : ∀ d ∈ A, Compatible k d e) :
    directedCompatible k c e := by
  have key : ∀ x ∈ overlap c e, ∃ d ∈ A, ∃ U1 : Set c.E, IsOpen U1 ∧
      overlap c d = quadrant c ∩ U1 ∧ c.coordinates.symm x ∈ d.coordinates.source ∧
      directedCompatible k c d ∧ directedCompatible k d e := by
    intro x _
    obtain ⟨d, hd, hxd⟩ := hcov (c.coordinates.symm x)
    obtain ⟨U1, hU1, h1⟩ := (hc d hd).1.1
    exact ⟨d, hd, U1, hU1, h1, hxd, (hc d hd).1, (he d hd).1⟩
  have F2 : ∀ (d : Chart.{u,v} X) (y : c.E), c.coordinates.symm y ∈ d.coordinates.source →
      d.coordinates.symm (transition c d y) = c.coordinates.symm y := by
    intro d y hy
    exact d.coordinates.left_inv hy
  have F1 : ∀ (d : Chart.{u,v} X) (y : c.E), c.coordinates.symm y ∈ d.coordinates.source →
      transition c d y ∈ d.coordinates.target := by
    intro d y hy
    exact d.coordinates.map_source hy
  refine ⟨?_, ?_⟩
  · refine openIn_of_local (fun y hy => target_sub c hy.1) ?_
    intro x hx
    obtain ⟨d, _, U1, hU1, h1, hxd, hcd, hde⟩ := key x hx
    obtain ⟨V, hV, hV1⟩ := hde.1
    obtain ⟨W, hW, hW1⟩ := continuousOn_iff'.1 hcd.2.continuousOn V hV
    have hxcd : x ∈ overlap c d := ⟨hx.1, hxd⟩
    refine ⟨W ∩ U1, hW.inter hU1, ⟨?_, ?_⟩, ?_⟩
    · have : x ∈ transition c d ⁻¹' V ∩ overlap c d := by
        refine ⟨?_, hxcd⟩
        have : transition c d x ∈ overlap d e := ⟨F1 d x hxd, by
          show d.coordinates.symm (transition c d x) ∈ e.coordinates.source
          rw [F2 d x hxd]; exact hx.2⟩
        rw [hV1] at this
        exact this.2
      rw [hW1] at this
      exact this.1
    · rw [h1] at hxcd
      exact hxcd.2
    · rintro y ⟨hyQ, hyW, hyU⟩
      have hycd : y ∈ overlap c d := by rw [h1]; exact ⟨hyQ, hyU⟩
      have : y ∈ transition c d ⁻¹' V ∩ overlap c d := by
        rw [hW1]; exact ⟨hyW, hycd⟩
      have hT : transition c d y ∈ overlap d e := by
        rw [hV1]
        exact ⟨target_sub d (F1 d y hycd.2), this.1⟩
      refine ⟨hycd.1, ?_⟩
      have h2 := hT.2
      simp only [mem_preimage] at h2
      rw [F2 d y hycd.2] at h2
      exact h2
  · apply contDiffOn_of_locally_contDiffOn
    intro x hx
    obtain ⟨d, _, U1, hU1, h1, hxd, hcd, hde⟩ := key x hx
    have hxcd : x ∈ overlap c d := ⟨hx.1, hxd⟩
    refine ⟨U1, hU1, ?_, ?_⟩
    · rw [h1] at hxcd
      exact hxcd.2
    · have sub : overlap c e ∩ U1 ⊆ overlap c d := by
        rintro y ⟨hy, hyU⟩
        rw [h1]
        exact ⟨target_sub c hy.1, hyU⟩
      have maps : MapsTo (transition c d) (overlap c e ∩ U1) (overlap d e) := by
        intro y hy
        have hyd := (sub hy).2
        refine ⟨F1 d y hyd, ?_⟩
        show d.coordinates.symm (transition c d y) ∈ e.coordinates.source
        rw [F2 d y hyd]
        exact hy.1.2
      refine (hde.2.comp (hcd.2.mono sub) maps).congr ?_
      intro y hy
      have hyd := (sub hy).2
      show e.coordinates (c.coordinates.symm y) =
        e.coordinates (d.coordinates.symm (transition c d y))
      rw [F2 d y hyd]

lemma exists_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (φ : Fin n → E →L[ℝ] ℝ) (hφ : LinearIndependent ℝ φ) : ∃ w : E, ∀ i, φ i w = 1 := by
  have hli : LinearIndependent ℝ (fun i => (⇑(φ i) : E → ℝ)) := by
    rw [Fintype.linearIndependent_iff] at hφ ⊢
    intro g hg
    apply hφ g
    ext x
    have := congrFun hg x
    simpa using this
  have hspan := (span_flip_eq_top_iff_linearIndependent).2 hli
  have hmem : (fun _ => (1 : ℝ)) ∈ Submodule.span ℝ (Set.range (flip (fun i => (⇑(φ i) : E → ℝ)))) := by
    rw [hspan]; trivial
  have gen : ∀ v ∈ Submodule.span ℝ (Set.range (flip (fun i => (⇑(φ i) : E → ℝ)))),
      ∃ w : E, ∀ i, φ i w = v i := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      exact ⟨w, fun i => rfl⟩
    | zero => exact ⟨0, fun i => by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨a, ha⟩ := hy
      obtain ⟨b, hb⟩ := hz
      exact ⟨a + b, fun i => by simp [ha i, hb i]⟩
    | smul r y _ hy =>
      obtain ⟨a, ha⟩ := hy
      exact ⟨r • a, fun i => by simp [ha i]⟩
  simpa using gen _ hmem

lemma small_part {X : Type u} (c : Chart.{u,v} X) (hs : c.coordinates.source.Nonempty) :
    Small.{u} c.E := by
  obtain ⟨x0, hx0⟩ := hs
  have hp := c.coordinates.map_source hx0
  set p := c.coordinates x0
  obtain ⟨U, hU, hT⟩ := c.targetOpen
  have hpU : p ∈ U := by rw [hT] at hp; exact hp.2
  obtain ⟨w, hw⟩ := exists_one c.constraint c.independent
  let g : ℝ → c.E := fun t => p + t • w
  have gc : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
  have h0 : g ⁻¹' U ∈ nhds (0 : ℝ) := by
    apply gc.continuousAt.preimage_mem_nhds
    simpa [g] using hU.mem_nhds hpU
  have h1 : g ⁻¹' U ∈ nhdsWithin (0 : ℝ) (Ioi 0) := mem_nhdsWithin_of_mem_nhds h0
  obtain ⟨t, htU, ht⟩ := Filter.nonempty_of_mem (Filter.inter_mem h1 self_mem_nhdsWithin)
  let O : Set c.E := U ∩ ⋂ i, {x | 0 < c.constraint i x}
  have hO : IsOpen O := hU.inter (isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (c.constraint i).continuous)
  have hOne : O.Nonempty := by
    refine ⟨g t, htU, ?_⟩
    rw [mem_iInter]
    intro i
    show 0 < c.constraint i (p + t • w)
    have hpi : 0 ≤ c.constraint i p := by rw [hT] at hp; exact hp.1 i
    have ht' : (0 : ℝ) < t := ht
    rw [map_add, map_smul, hw i, smul_eq_mul, mul_one]
    linarith
  have hOT : O ⊆ c.coordinates.target := by
    rintro y ⟨hyU, hy⟩
    rw [mem_iInter] at hy
    rw [hT]
    exact ⟨fun i => le_of_lt (hy i), hyU⟩
  have hcard := cardinal_eq_of_isOpen ℝ hO hOne
  obtain ⟨eq⟩ := Cardinal.eq.1 hcard.symm
  refine small_of_injective (f := fun y : c.E => c.coordinates.symm (eq y)) ?_
  intro y1 y2 h
  have := c.coordinates.symm.injOn (hOT (eq y1).2) (hOT (eq y2).2) h
  exact eq.injective (Subtype.ext this)

end OMA.P_mo_262957

open OMA.P_mo_262957 in
theorem OMA.solution : type_of% @OMA.S_mo_262957.main := by
  intro X
  refine ⟨fun c hc => small_part c hc, ?_⟩
  intro k A hA
  have sym : ∀ a b : Chart X, Compatible k a b → Compatible k b a := fun a b h => ⟨h.2, h.1⟩
  let B : Set (Chart X) := {c | ∀ a ∈ A, Compatible k c a}
  have hAB : A ⊆ B := fun a ha d hd => hA.2 a ha d hd
  have hBat : IsAtlas k B := by
    refine ⟨fun x => ?_, ?_⟩
    · obtain ⟨c, hc, hx⟩ := hA.1 x
      exact ⟨c, hAB hc, hx⟩
    · intro c hc e he
      exact ⟨dir_trans k A hA.1 c e hc (fun d hd => sym _ _ (he d hd)),
        dir_trans k A hA.1 e c he (fun d hd => sym _ _ (hc d hd))⟩
  refine ⟨B, ⟨hBat, hAB, ?_⟩, ?_⟩
  · intro D hD hBD
    apply Subset.antisymm _ hBD
    intro c hc a ha
    exact hD.2 c hc a (hBD (hAB ha))
  · rintro B' ⟨hB', hAB', hmax'⟩
    have : B' ⊆ B := fun c hc a ha => hB'.2 c hc a (hAB' ha)
    exact (hmax' B hBat this).symm
