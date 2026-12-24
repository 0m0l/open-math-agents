import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1_H4_R1


open Finset
open scoped BigOperators Classical

private theorem count_pairs {V : Type} [Fintype V] (G : SimpleGraph V) (A B : Set V)
    [Fintype A] [Fintype B] :
    {p : V × V | p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2}.ncard =
      ∑ v ∈ A.toFinset, (G.neighborSet v ∩ B).ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  have eq_filter :
      {p : V × V | p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2}.toFinset =
        (A.toFinset ×ˢ B.toFinset).filter (fun p => G.Adj p.1 p.2) := by
    ext p
    simp [and_assoc]
  rw [eq_filter, card_filter, sum_product]
  apply sum_congr rfl
  intro v _
  rw [Set.ncard_eq_toFinset_card', ← card_filter]
  congr 1
  ext w
  simp [and_comm]

private theorem degree_sum {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∑ v, (G.neighborSet v).ncard = 2 * G.edgeSet.ncard := by
  classical
  simpa only [Set.ncard_eq_toFinset_card', SimpleGraph.degree, SimpleGraph.neighborFinset,
    SimpleGraph.edgeFinset] using G.sum_degrees_eq_twice_card_edges

theorem OMA.solution : OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
  classical
  intro V _ G
  dsimp only
  intro hLocal hCut
  let d (v : V) := (G.neighborSet v).ncard
  let inK4 (v : V) := ∃ Q : Finset V, G.IsClique Q ∧ Q.card = 4 ∧ v ∈ Q
  let L : Set V := {v | d v = 4 ∧ ¬ inK4 v}
  let H : Set V := {v | d v = 5 ∧ ¬ inK4 v}
  let D : Set V := {v | 5 ≤ d v ∧ v ∉ H}
  let R : Set V := (L ∪ H)ᶜ
  let incoming (v : V) := (G.neighborSet v ∩ D).ncard
  let outgoing (v : V) := if v ∈ D then d v else 0
  have hSumSame : ∑ v, incoming v = ∑ v, outgoing v := by
    have hs : {p : V × V | p.1 ∈ (Set.univ : Set V) ∧ p.2 ∈ D ∧ G.Adj p.1 p.2}.ncard =
        {p : V × V | p.1 ∈ D ∧ p.2 ∈ (Set.univ : Set V) ∧ G.Adj p.1 p.2}.ncard := by
      apply Set.ncard_congr (fun p _ => (p.2, p.1))
      · intro p hp
        exact ⟨hp.2.1, Set.mem_univ _, hp.2.2.symm⟩
      · intro p q _ _ hpq
        exact Prod.ext (congrArg Prod.snd hpq) (congrArg Prod.fst hpq)
      · intro p hp
        exact ⟨(p.2, p.1), ⟨Set.mem_univ _, hp.1, hp.2.2.symm⟩, rfl⟩
    rw [count_pairs G Set.univ D, count_pairs G D Set.univ] at hs
    simp only [Set.toFinset_univ, Set.inter_univ] at hs
    change (∑ v, incoming v) = ∑ v ∈ D.toFinset, d v at hs
    rw [hs]
    change (∑ v ∈ D.toFinset, d v) = ∑ v, if v ∈ D then d v else 0
    rw [← sum_filter, Set.filter_mem_univ_eq_toFinset]
  have clique_donors (Q : Finset V) (hq : G.IsClique Q) (hc : Q.card = 4)
      (v : V) (hv : v ∈ Q) :
      3 ≤ incoming v + ({w ∈ (Q : Set V) | d w = 4} \ {v}).ncard := by
    let C : Finset V := (Q.erase v).filter (fun w => 5 ≤ d w)
    let E : Finset V := (Q.erase v).filter (fun w => ¬ 5 ≤ d w)
    have hsum : C.card + E.card = 3 := by
      dsimp [C, E]
      rw [card_filter_add_card_filter_not, card_erase_of_mem hv, hc]
    have hC : C ⊆ (G.neighborSet v ∩ D).toFinset := by
      intro w hw
      obtain ⟨hwv, hwQ⟩ := mem_erase.mp (mem_filter.mp hw).1
      have hwK : inK4 w := ⟨Q, hq, hc, hwQ⟩
      exact Set.mem_toFinset.mpr ⟨hq hv hwQ hwv.symm,
        (mem_filter.mp hw).2, fun hwH => hwH.2 hwK⟩
    have hE : E ⊆ ({w ∈ (Q : Set V) | d w = 4} \ {v}).toFinset := by
      intro w hw
      obtain ⟨hwv, hwQ⟩ := mem_erase.mp (mem_filter.mp hw).1
      have hd : 4 ≤ d w := hLocal.1 w
      have hlt := (mem_filter.mp hw).2
      exact Set.mem_toFinset.mpr ⟨⟨hwQ, by omega⟩, hwv⟩
    have h1 := card_le_card hC
    have h2 := card_le_card hE
    rw [← Set.ncard_eq_toFinset_card'] at h1 h2
    change C.card ≤ incoming v at h1
    omega
  have hOrdinary : ∀ v ∈ R.toFinset, 27 + outgoing v ≤ 6 * d v + incoming v := by
    intro v hv
    have hvL : v ∉ L := fun hm => Set.mem_toFinset.mp hv (Or.inl hm)
    have hvH : v ∉ H := fun hm => Set.mem_toFinset.mp hv (Or.inr hm)
    have hmin : 4 ≤ d v := hLocal.1 v
    by_cases hd : 6 ≤ d v
    · have hvD : v ∈ D := ⟨by omega, hvH⟩
      simp only [outgoing, if_pos hvD]
      omega
    · have hvK : inK4 v := by
        by_contra h
        rcases (show d v = 4 ∨ d v = 5 by omega) with h4 | h5
        · exact hvL ⟨h4, h⟩
        · exact hvH ⟨h5, h⟩
      obtain ⟨Q, hQ, hc, hvQ⟩ := hvK
      have hDon := clique_donors Q hQ hc v hvQ
      have hLow : ({w ∈ (Q : Set V) | d w = 4}).ncard ≤ 1 := hLocal.2.1 Q hQ hc
      by_cases h4 : d v = 4
      · have hEmpty : ({w ∈ (Q : Set V) | d w = 4} \ {v}) = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro w hw
          have hcard : ({v, w} : Set V).ncard ≤ ({u ∈ (Q : Set V) | d u = 4}).ncard :=
            Set.ncard_le_ncard (by
              intro u hu
              rcases hu with rfl | hu
              · exact ⟨hvQ, h4⟩
              · have : u = w := hu
                subst u
                exact hw.1)
          rw [Set.ncard_pair (show v ≠ w from Ne.symm hw.2)] at hcard
          omega
        rw [hEmpty, Set.ncard_empty, add_zero] at hDon
        have hvD : v ∉ D := fun h => by have hdv : 5 ≤ d v := h.1; omega
        simp only [outgoing, if_neg hvD]
        omega
      · have h5 : d v = 5 := by omega
        have hvD : v ∈ D := ⟨by omega, hvH⟩
        have hLe : ({w ∈ (Q : Set V) | d w = 4} \ {v}).ncard ≤ 1 :=
          (Set.ncard_le_ncard Set.sdiff_subset).trans hLow
        simp only [outgoing, if_pos hvD]
        omega
  have hLsplit (v : V) (hv : v ∈ L.toFinset) :
      incoming v + (G.neighborSet v ∩ H).ncard = 4 := by
    have hv' := Set.mem_toFinset.mp hv
    have hDisj : Disjoint (G.neighborSet v ∩ D) (G.neighborSet v ∩ H) :=
      Set.disjoint_left.mpr fun _ ha hb => ha.2.2 hb.2
    have hUnion : (G.neighborSet v ∩ D) ∪ (G.neighborSet v ∩ H) = G.neighborSet v := by
      ext w
      refine ⟨fun h => h.elim And.left And.left, fun h => ?_⟩
      by_cases hw : w ∈ H
      · exact Or.inr ⟨h, hw⟩
      · refine Or.inl ⟨h, ⟨?_, hw⟩⟩
        have hmin : 4 ≤ d w := hLocal.1 w
        by_contra! hsmall
        have hdw : d w = 4 := by omega
        exact hv'.2 (hLocal.2.2 v w h hv'.1 hdw v (by simp))
    calc
      _ = ((G.neighborSet v ∩ D) ∪ (G.neighborSet v ∩ H)).ncard :=
        (Set.ncard_union_eq hDisj).symm
      _ = 4 := by rw [hUnion]; exact hv'.1
  have hLdeg : ∑ v ∈ L.toFinset, d v = 4 * L.ncard := by
    rw [Set.ncard_eq_toFinset_card', mul_comm]
    apply sum_const_nat
    intro v hv
    exact (Set.mem_toFinset.mp hv).1
  have hHdeg : ∑ v ∈ H.toFinset, d v = 5 * H.ncard := by
    rw [Set.ncard_eq_toFinset_card', mul_comm]
    apply sum_const_nat
    intro v hv
    exact (Set.mem_toFinset.mp hv).1
  have hLin : ∑ v ∈ L.toFinset, incoming v ≥ 3 * L.ncard - 3 * H.ncard := by
    have hs := sum_congr rfl hLsplit
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card',
      mul_comm L.ncard] at hs
    change {p : V × V | p.1 ∈ L ∧ p.2 ∈ H ∧ G.Adj p.1 p.2}.ncard ≤
      L.ncard + 3 * H.ncard at hCut
    rw [count_pairs G L H] at hCut
    omega
  have hLout : ∑ v ∈ L.toFinset, outgoing v = 0 := by
    apply sum_eq_zero
    intro v hv
    have h4 : d v = 4 := (Set.mem_toFinset.mp hv).1
    exact if_neg (fun h : v ∈ D => by have := h.1; omega)
  have hHout : ∑ v ∈ H.toFinset, outgoing v = 0 := by
    apply sum_eq_zero
    intro v hv
    exact if_neg (fun h : v ∈ D => h.2 (Set.mem_toFinset.mp hv))
  have hPartition (f : V → ℕ) :
      ∑ v, f v = (∑ v ∈ L.toFinset, f v) + (∑ v ∈ H.toFinset, f v) +
        ∑ v ∈ R.toFinset, f v := by
    have hLH : Disjoint L.toFinset H.toFinset := by
      refine Finset.disjoint_left.mpr fun v hvL hvH => ?_
      have h4 : d v = 4 := (Set.mem_toFinset.mp hvL).1
      have h5 : d v = 5 := (Set.mem_toFinset.mp hvH).1
      omega
    have hR : Disjoint (L.toFinset ∪ H.toFinset) R.toFinset := by
      refine Finset.disjoint_left.mpr fun v hmem hv => ?_
      exact Set.mem_toFinset.mp hv ((mem_union.mp hmem).imp Set.mem_toFinset.mp Set.mem_toFinset.mp)
    have hall : L.toFinset ∪ H.toFinset ∪ R.toFinset = univ := by
      ext v
      simp [R]
      tauto
    rw [← sum_union hLH, ← sum_union hR, hall]
  have hRest := sum_le_sum hOrdinary
  simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum,
    ← Set.ncard_eq_toFinset_card'] at hRest
  have hCards := hPartition (fun _ => 1)
  simp only [sum_const, smul_eq_mul, mul_one, card_univ,
    ← Set.ncard_eq_toFinset_card'] at hCards
  have hIncoming := hPartition incoming
  have hOutgoing := hPartition outgoing
  have hDegrees := hPartition d
  rw [hLout, hHout, add_zero, zero_add] at hOutgoing
  rw [hLdeg, hHdeg] at hDegrees
  have hHandshake := degree_sum G
  change ∑ v, d v = _ at hHandshake
  omega

