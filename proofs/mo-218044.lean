import OMAStatements.S_mo_218044
import Mathlib

-- Problem: mo-218044
-- Upstream: https://mathoverflow.net/questions/218044
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open Set Bundle
namespace OMA.Aux_mo_218044
open OMA.S_mo_218044

variable {X Z F Y V : Type*} [TopologicalSpace X] [TopologicalSpace Z]
  [TopologicalSpace F] [TopologicalSpace Y] [TopologicalSpace V]

lemma reads {prj : Z → X} (e : Trivialization F prj) : ReadsSections e := by
  constructor
  · intro s hs
    have hm : MapsTo s e.baseSet e.source := fun x hx =>
      e.mem_source.mpr ((hs x hx).symm ▸ hx : prj (s x) ∈ e.baseSet)
    constructor
    · intro h
      exact (e.toOpenPartialHomeomorph.continuousOn.comp h hm).snd
    · intro h
      have hc : ContinuousOn (fun x => e (s x)) e.baseSet := by
        apply (continuousOn_id.prodMk h).congr
        intro x hx
        exact Prod.ext ((e.coe_fst (hm hx)).trans (hs x hx)) rfl
      apply (e.toOpenPartialHomeomorph.symm.continuousOn.comp hc
        (fun _ hx => e.toOpenPartialHomeomorph.map_source (hm hx))).congr
      intro x hx
      exact (e.toOpenPartialHomeomorph.left_inv (hm hx)).symm
  · intro f
    refine ⟨fun x => e.toOpenPartialHomeomorph.symm (x, f x), ?_, ?_⟩
    · intro x hx
      have ht : (x, f x) ∈ e.target := e.mem_target.mpr hx
      exact ⟨e.proj_symm_apply ht, e.apply_symm_apply ht⟩
    · intro t ht x hx
      obtain ⟨hp, he⟩ := ht x hx
      have hm : t x ∈ e.source := e.mem_source.mpr (by rwa [hp])
      change t x = e.toOpenPartialHomeomorph.symm (x, f x)
      rw [← he]
      exact (e.toOpenPartialHomeomorph.left_inv hm).symm

lemma splitChart {prj : Z → X} {ρ : Y → X} (a : Trivialization (V × F) prj)
    (b : Trivialization V ρ) (f : Z → Y)
    (hs : a.source = f ⁻¹' b.source)
    (hc : ∀ z ∈ a.source, b (f z) = ((a z).1, (a z).2.1))
    (hb : a.baseSet = b.baseSet) :
    ∃ e : Trivialization F f, e.baseSet = b.source ∧
      ∀ z, e z = (f z, (a z).2.2) := by
  let g := fun p : Y × F => ((b p.1).1, (b p.1).2, p.2)
  let r := fun p => a.toOpenPartialHomeomorph.symm (g p)
  have hg : MapsTo g (b.source ×ˢ (univ : Set F)) a.target := by
    intro p hp
    apply a.mem_target.mpr
    rw [hb]
    exact b.mem_target.mp (b.toOpenPartialHomeomorph.map_source hp.1)
  have hr : MapsTo r (b.source ×ˢ (univ : Set F)) a.source :=
    fun _ hp => a.toOpenPartialHomeomorph.map_target (hg hp)
  have ha := a.toOpenPartialHomeomorph.continuousOn
  have hf : ContinuousOn f a.source := by
    have hm : MapsTo f a.source b.source := fun z hz => by
      exact (show z ∈ f ⁻¹' b.source from hs ▸ hz)
    have h : ContinuousOn (fun z => b (f z)) a.source := by
      apply (ha.fst.prodMk ha.snd.fst).congr
      exact fun z hz => hc z hz
    apply (b.toOpenPartialHomeomorph.symm.continuousOn.comp h
      (fun _ hz => b.toOpenPartialHomeomorph.map_source (hm hz))).congr
    exact fun _ hz => (b.toOpenPartialHomeomorph.left_inv (hm hz)).symm
  have ho := b.toOpenPartialHomeomorph.open_source
  refine ⟨{
    toFun := fun z => (f z, (a z).2.2)
    invFun := r
    source := a.source
    target := b.source ×ˢ univ
    baseSet := b.source
    source_eq := hs
    target_eq := rfl
    proj_toFun := fun _ _ => rfl
    open_source := a.toOpenPartialHomeomorph.open_source
    open_target := ho.prod isOpen_univ
    open_baseSet := ho
    continuousOn_toFun := hf.prodMk ha.snd.snd
    continuousOn_invFun := ?_
    map_source' := ?_
    map_target' := hr
    left_inv' := ?_
    right_inv' := ?_
  }, rfl, fun _ => rfl⟩
  · intro z hz
    exact ⟨show z ∈ f ⁻¹' b.source from hs ▸ hz, mem_univ _⟩
  · intro z hz
    change a.toOpenPartialHomeomorph.symm ((b (f z)).1, (b (f z)).2, (a z).2.2) = z
    rw [hc z hz]
    exact a.toOpenPartialHomeomorph.left_inv hz
  · intro p hp
    have he : a (r p) = g p := a.apply_symm_apply (hg hp)
    apply Prod.ext
    · have hz := hr hp
      apply b.toOpenPartialHomeomorph.injOn (show r p ∈ f ⁻¹' b.source from hs ▸ hz) hp.1
      change b (f (r p)) = b p.1
      rw [hc _ hz, he]
    · exact congrArg (fun q : X × V × F => q.2.2) he
  · have h : ContinuousOn (fun p : Y × F => b p.1) (b.source ×ˢ univ) :=
      b.toOpenPartialHomeomorph.continuousOn.comp continuous_fst.continuousOn
        (fun _ hp => hp.1)
    exact a.toOpenPartialHomeomorph.symm.continuousOn.comp
      (h.fst.prodMk (h.snd.prodMk continuous_snd.continuousOn)) hg

end OMA.Aux_mo_218044

open OMA.S_mo_218044 OMA.Aux_mo_218044

theorem OMA.solution : type_of% @OMA.S_mo_218044.main := by
  intro M V ι _ _ _ T E B hb hi halt hchange
  refine ⟨?_, ?_, ?_⟩
  · intro i
    refine ⟨reads _, ?_⟩
    have hc : ∀ p : E.TotalSpace, p.1 ∈ T.baseSet i →
        (T.localTriv i (anchor T E p)).2 = (E.localTriv i p).2.1 := by
      intro p hp
      rw [E.localTriv_apply, T.localTriv_apply]
      simp only [anchor, hi]
      exact (hchange _ _ _ ⟨T.mem_baseSet_at _, hp⟩ p.2).1.symm
    have hs : (E.localTriv i).source = anchor T E ⁻¹' (T.localTriv i).source := by
      ext p
      rw [E.mem_localTriv_source, mem_preimage, T.mem_localTriv_source, hb]
      rfl
    have he : (E.localTriv i).baseSet = (T.localTriv i).baseSet := by
      change E.baseSet i = T.baseSet i
      rw [hb]
    obtain ⟨e, hbase, hval⟩ := splitChart (E.localTriv i) (T.localTriv i)
      (anchor T E) hs (fun p hp => Prod.ext rfl (hc p (by
        rw [E.mem_localTriv_source, hb] at hp
        exact hp))) he
    exact ⟨e, hbase.trans (T.localTriv i).source_eq, reads e, fun p hp =>
      ⟨hc p hp, hval p⟩⟩
  · intro i j p hp
    have he : E.coordChange i j p.1 (E.localTriv i p).2 = (E.localTriv j p).2 := by
      rw [E.localTriv_apply, E.localTriv_apply]
      have h : p.1 ∈ E.baseSet i ∩ E.baseSet j := by rwa [hb]
      exact E.coordChange_comp _ _ _ _ ⟨⟨E.mem_baseSet_at _, h.1⟩, h.2⟩ _
    have h := hchange i j p.1 hp (E.localTriv i p).2
    rw [he] at h
    refine ⟨h.2, ?_⟩
    rw [h.1, h.2, halt i j _ hp, add_zero]
  · intro s _ hr hM
    obtain ⟨x⟩ := hM
    constructor
    intro v w
    have h (u : V) : ((s x).2 : V × Cov V).1 = u :=
      congrArg (fun p : T.TotalSpace => (p.2 : V)) (hr ⟨x, u⟩)
    exact (h v).symm.trans (h w)
