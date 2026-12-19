import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R3_H2_R2
import Mathlib

/-! For every `k ≥ 7` there is a triangle-free graph on `3 * k` vertices with
independence number at most `k - 1`. Circulants provide four consecutive starting
values, and disjoint union with a 12-vertex circulant advances `k` by four. -/

open Finset SimpleGraph

namespace OMA.Erdos151OrderBound

private def RamseyWitness (n a : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧
    ∀ s : Finset (Fin n), G.IsIndepSet (s : Set (Fin n)) → s.card ≤ a

private def circulantEdge {n : ℕ} (steps : List ℕ) (x y : Fin n) : Bool :=
  let d := Nat.dist x.val y.val
  decide (x ≠ y) && steps.contains (min d (n - d))

private def circulant (n : ℕ) (steps : List ℕ) : SimpleGraph (Fin n) where
  Adj x y := circulantEdge steps x y = true
  symm := ⟨by
    intro x y h
    simpa only [circulantEdge, Nat.dist_comm y.val x.val, ne_comm (a := y) (b := x)] using h⟩
  loopless := ⟨by intro x; simp [circulantEdge]⟩

/-- Search for independent sets by choosing their least vertex and continuing among
the larger vertices that are not adjacent to it. -/
private def searchIndependent {n : ℕ} (steps : List ℕ) : ℕ → List (Fin n) → Bool
  | 0, _ => true
  | k + 1, pool =>
    if pool.length < k + 1 then false
    else pool.any fun x =>
      searchIndependent steps k (pool.filter fun y => decide (x < y) && !circulantEdge steps x y)

private theorem searchIndependent_complete {n : ℕ} (steps : List ℕ) (k : ℕ)
    (pool : List (Fin n)) (s : Finset (Fin n)) (hs : s.card = k)
    (hi : (circulant n steps).IsIndepSet (s : Set (Fin n)))
    (hp : ∀ x ∈ s, x ∈ pool) : searchIndependent steps k pool = true := by
  induction k generalizing pool s with
  | zero => rfl
  | succ k ih =>
    have hlen : k + 1 ≤ pool.length := by
      rw [← hs]
      exact (card_le_card (fun x hx => List.mem_toFinset.mpr (hp x hx))).trans pool.toFinset_card_le
    have hne : s.Nonempty := card_pos.mp (by omega)
    let x := s.min' hne
    have hx : x ∈ s := min'_mem s hne
    rw [searchIndependent, if_neg (not_lt.mpr hlen), List.any_eq_true]
    refine ⟨x, hp x hx, ih _ (s.erase x) (by rw [card_erase_of_mem hx, hs]; omega)
      (hi.mono (erase_subset _ _)) ?_⟩
    intro y hy
    obtain ⟨hne, hy⟩ := mem_erase.mp hy
    have hlt : x < y := lt_of_le_of_ne (min'_le _ _ hy) hne.symm
    have hno : ¬ circulantEdge steps x y = true := hi hx hy hne.symm
    exact List.mem_filter.mpr ⟨hp y hy, by simp [hlt, hno]⟩

private def hasTriangle (n : ℕ) (steps : List ℕ) : Bool :=
  (List.finRange n).any fun x => (List.finRange n).any fun y =>
    circulantEdge steps x y && (List.finRange n).any fun z =>
      circulantEdge steps x z && circulantEdge steps y z

private theorem circulant_witness (n a : ℕ) (steps : List ℕ)
    (ht : hasTriangle n steps = false)
    (hi : searchIndependent steps (a + 1) (List.finRange n) = false) :
    RamseyWitness n a := by
  refine ⟨circulant n steps, ?_, ?_⟩
  · intro s hs
    obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := is3Clique_iff.mp hs
    have h : hasTriangle n steps = true := by
      refine List.any_eq_true.mpr ⟨x, by simp, List.any_eq_true.mpr ⟨y, by simp, ?_⟩⟩
      exact Bool.and_eq_true_iff.mpr ⟨hxy, List.any_eq_true.mpr ⟨z, by simp,
        Bool.and_eq_true_iff.mpr ⟨hxz, hyz⟩⟩⟩
    rw [ht] at h
    contradiction
  · intro s hs
    by_contra! h
    obtain ⟨t, hts, hc⟩ := exists_subset_card_eq (show a + 1 ≤ s.card by omega)
    have hsearch := searchIndependent_complete steps (a + 1) (List.finRange n) t hc
      (hs.mono hts) (by simp)
    rw [hi] at hsearch
    contradiction

private theorem witness12 : RamseyWitness 12 4 :=
  circulant_witness 12 4 [2, 3] (by rfl) (by rfl)

private theorem witness21 : RamseyWitness 21 6 :=
  circulant_witness 21 6 [6, 8, 10] (by rfl) (by rfl)

private theorem witness24 : RamseyWitness 24 7 :=
  circulant_witness 24 7 [5, 9, 11, 12] (by rfl) (by rfl)

private theorem witness27 : RamseyWitness 27 8 :=
  circulant_witness 27 8 [4, 6, 11, 13] (by rfl) (by rfl)

private theorem witness30 : RamseyWitness 30 9 :=
  circulant_witness 30 9 [6, 9, 13, 14] (by rfl) (by rfl)

private theorem RamseyWitness.of_embedding {n a : ℕ} {V : Type*}
    (G : SimpleGraph V) (f : Fin n ↪ V) (ht : G.CliqueFree 3)
    (hi : ∀ s : Finset V, G.IsIndepSet (s : Set V) → s.card ≤ a) :
    RamseyWitness n a := by
  refine ⟨G.comap f, ht.comap (SimpleGraph.Embedding.comap f G).isContained, ?_⟩
  intro s hs
  have hm : G.IsIndepSet (s.map f : Set V) := by
    intro x hx y hy hne hxy
    obtain ⟨u, hu, rfl⟩ := mem_map.mp (show x ∈ s.map f from hx)
    obtain ⟨v, hv, rfl⟩ := mem_map.mp (show y ∈ s.map f from hy)
    exact hs hu hv (fun he => hne (congrArg f he)) hxy
  simpa only [card_map] using hi (s.map f) hm

private theorem RamseyWitness.add {m n a b : ℕ}
    (hm : RamseyWitness m a) (hn : RamseyWitness n b) :
    RamseyWitness (m + n) (a + b) := by
  classical
  obtain ⟨G, hG, iG⟩ := hm
  obtain ⟨F, hF, iF⟩ := hn
  refine RamseyWitness.of_embedding (G ⊕g F) finSumFinEquiv.symm.toEmbedding ?_ ?_
  · intro s hs
    obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := is3Clique_iff.mp hs
    rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;>
      simp only [SimpleGraph.sum_adj] at hxy hxz hyz
    · exact hG _ (is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩)
    · exact hF _ (is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩)
  · intro s hs
    have hl : G.IsIndepSet (s.toLeft : Set (Fin m)) := by
      intro x hx y hy hne hxy
      exact hs (mem_toLeft.mp hx) (mem_toLeft.mp hy) (fun h => hne (Sum.inl.inj h)) hxy
    have hr : F.IsIndepSet (s.toRight : Set (Fin n)) := by
      intro x hx y hy hne hxy
      exact hs (mem_toRight.mp hx) (mem_toRight.mp hy) (fun h => hne (Sum.inr.inj h)) hxy
    rw [← card_toLeft_add_card_toRight]
    exact Nat.add_le_add (iG _ hl) (iF _ hr)

private theorem RamseyWitness.H_le {n m a : ℕ} (hw : RamseyWitness m a)
    (hn : n ≤ m) : Erdos151.H n ≤ a := by
  obtain ⟨F, hF, iF⟩ := hw
  obtain ⟨G, hG, iG⟩ := RamseyWitness.of_embedding F (Fin.castLEEmb hn) hF iF
  unfold Erdos151.H
  apply csSup_le'
  intro k hk
  obtain ⟨s, hs⟩ := hk G hG
  rw [← hs.card_eq]
  exact iG s hs.isIndepSet

private theorem witness_mul_three (k : ℕ) (hk : 7 ≤ k) :
    RamseyWitness (3 * k) (k - 1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k < 11
    · interval_cases k
      · exact witness21
      · exact witness24
      · exact witness27
      · exact witness30
    · have hsmall := ih (k - 4) (by omega) (by omega)
      simpa only [show 3 * (k - 4) + 12 = 3 * k by omega,
        show k - 4 - 1 + 4 = k - 1 by omega] using hsmall.add witness12

end OMA.Erdos151OrderBound

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R3_H2_R2.H2 := by
  intro n hn
  by_contra! h
  have hb := (OMA.Erdos151OrderBound.witness_mul_three (Erdos151.H n) hn).H_le h
  omega
