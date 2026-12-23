import OMAStatements.S_arxiv_2607_06808
import Mathlib

open Filter Set TopologicalSpace
open scoped Topology

private lemma notMetric {X : Type*} [TopologicalSpace X] (s : Set X) [CompactSpace s] [Infinite s]
    (h : ∀ (u : ℕ → X) (x : X), Function.Injective u → ¬ Tendsto u atTop (𝓝 x)) : ¬ MetrizableSpace s := by
  intro hm
  let f := Infinite.natEmbedding s
  obtain ⟨a, _, φ, hφ, ht⟩ := isCompact_univ.isSeqCompact (x := (f : ℕ → s)) (fun _ => Set.mem_univ _)
  exact h _ _ (Subtype.val_injective.comp (f.injective.comp hφ.injective)) (continuous_subtype_val.continuousAt.tendsto.comp ht)

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_06808.main := by
  classical
  intro X _ _ _ hs hc ⟨K, hk, hd⟩
  have hi : ∀ k n, Finite (K n) → Nat.card (K n) = k → False := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro n hf he
      obtain ⟨A,B,hA,hB,hab,⟨e⟩,⟨g⟩⟩ := hd n
      let f : K (n+1) → K n := fun x => ⟨e x, hA (e x).property⟩
      have hin : Function.Injective f := fun x y h => by
        apply e.injective
        grind
      haveI := Finite.of_injective f hin
      letI := Fintype.ofFinite (K n)
      letI := Fintype.ofFinite (K (n+1))
      have hns : ¬ Function.Surjective f := by
        obtain ⟨b,hb⟩ := hk (n+1) |>.1
        let z := g ⟨b,hb⟩
        intro sur
        obtain ⟨w,hw⟩ := sur ⟨z,hB z.property⟩
        have eq : (e w : X) = z := congrArg Subtype.val hw
        exact Set.disjoint_left.mp hab (e w).property (eq ▸ z.property)
      have lt := Fintype.card_lt_of_injective_not_surjective f hin hns
      apply ih (Nat.card (K (n+1))) _ (n+1) inferInstance rfl
      simpa [← he, Nat.card_eq_fintype_card] using lt
  obtain ⟨A,B,_,_,hab,⟨e⟩,⟨g⟩⟩ := hd 0
  haveI : Infinite (K (0+1)) := ⟨fun h => hi _ _ h rfl⟩
  haveI : CompactSpace (K (0+1)) := isCompact_iff_compactSpace.mp (hk _).2
  haveI := e.compactSpace
  haveI := g.compactSpace
  haveI := Infinite.of_injective e e.injective
  haveI := Infinite.of_injective g g.injective
  exact (hc A B (isCompact_iff_compactSpace.mpr inferInstance).isClosed (isCompact_iff_compactSpace.mpr inferInstance).isClosed hab (notMetric A hs) (notMetric B hs)).false (e.symm.trans g)
