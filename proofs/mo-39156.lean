import OMAStatements.S_mo_39156
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_39156.main := by
  intro F _ _ _ l hl hq
  classical
  let e := degreeLTEquiv F l
  let p : (Fin l → F) → F[X] := fun f => (e.symm f : F[X])
  let graph : (Fin l → F) → Finset (F × F) := fun f =>
    Finset.univ.map ⟨fun x => (x, (p f).eval x), fun x y h => congrArg Prod.fst h⟩
  have hgraph (f : Fin l → F) : (graph f).card = Fintype.card F := by
    simp [graph]
  have hsmall (f g : Fin l → F) (hne : f ≠ g) : (graph f ∩ graph g).card < l := by
    have hpq : p f ≠ p g := fun h => hne (e.symm.injective (Subtype.ext h))
    have hzero : p f - p g ≠ 0 := sub_ne_zero.mpr hpq
    have hd (f : Fin l → F) : (p f).natDegree < l := by
      by_cases h : p f = 0
      · simpa [h] using (show 0 < l by omega)
      · exact (natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp (e.symm f).property)
    have hdeg : (p f - p g).natDegree < l :=
      (natDegree_sub_le _ _).trans_lt (max_lt (hd f) (hd g))
    have hfst : Set.InjOn Prod.fst ((graph f ∩ graph g : Finset (F × F)) : Set (F × F)) := by
      intro a ha b hb hab
      have ha' := (Finset.mem_inter.mp ha).1
      have hb' := (Finset.mem_inter.mp hb).1
      change a ∈ Finset.univ.map _ at ha'
      change b ∈ Finset.univ.map _ at hb'
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp ha'
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hb'
      change x = y at hab
      subst y
      rfl
    rw [← Finset.card_image_of_injOn hfst]
    apply lt_of_le_of_lt (card_le_degree_of_subset_roots ?_) hdeg
    intro x hx
    change x ∈ (p f - p g).roots
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (show x ∈ (graph f ∩ graph g).image Prod.fst from hx)
    obtain ⟨hf, hg⟩ := Finset.mem_inter.mp ha
    change a ∈ Finset.univ.map _ at hf hg
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hf
    obtain ⟨z, _, hz⟩ := Finset.mem_map.mp hg
    have hy : z = y := congrArg Prod.fst hz
    subst z
    rw [mem_roots hzero, IsRoot, eval_sub, sub_eq_zero]
    exact (congrArg Prod.snd hz).symm
  have hinj : Function.Injective graph := by
    intro f g hfg
    by_contra hne
    have h := hsmall f g hne
    rw [← hfg, Finset.inter_self, hgraph] at h
    exact (not_lt_of_ge hq) h
  constructor
  · refine ⟨Finset.univ.map ⟨graph, hinj⟩, ?_, ?_, ?_⟩
    · simp
    · intro A hA
      obtain ⟨f, _, rfl⟩ := Finset.mem_map.mp hA
      exact hgraph f
    · intro A hA B hB hAB
      obtain ⟨f, _, rfl⟩ := Finset.mem_map.mp hA
      obtain ⟨g, _, rfl⟩ := Finset.mem_map.mp hB
      exact hsmall f g (fun h => hAB (congrArg graph h))
  intro G hk hi
  have hdisj : (G : Set (Finset (F × F))).PairwiseDisjoint (fun A => A.powersetCard l) := by
    intro A hA B hB hAB
    change Disjoint (A.powersetCard l) (B.powersetCard l)
    rw [Finset.disjoint_left]
    intro S hSA hSB
    rw [Finset.mem_powersetCard] at hSA hSB
    have h1 := Finset.card_le_card (Finset.subset_inter hSA.1 hSB.1)
    have h2 := hi A hA B hB hAB
    omega
  have hsub : G.biUnion (fun A => A.powersetCard l) ⊆
      (Finset.univ : Finset (F × F)).powersetCard l := by
    intro S hS
    obtain ⟨A, -, hS⟩ := Finset.mem_biUnion.1 hS
    rw [Finset.mem_powersetCard] at hS ⊢
    exact ⟨Finset.subset_univ _, hS.2⟩
  have hcount : (G.biUnion (fun A => A.powersetCard l)).card =
      G.card * Nat.choose (Fintype.card F) l := by
    rw [Finset.card_biUnion hdisj]
    apply Finset.sum_const_nat
    intro A hA
    rw [Finset.card_powersetCard, hk A hA]
  have huniv : ((Finset.univ : Finset (F × F)).powersetCard l).card = Nat.choose (Fintype.card F ^ 2) l := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod, pow_two]
  simpa only [hcount, huniv] using Finset.card_le_card hsub
