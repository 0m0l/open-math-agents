import OMAReductions.R_Erdos60_erdos_60_variants_two_copies_R4
import Mathlib.Combinatorics.SimpleGraph.Operations

/-! Delete a degree-two corner of the unique square and reconnect it at a gap. -/

namespace OMA.R_Erdos60_erdos_60_variants_two_copies_R4_H2_R1

open SimpleGraph Finset Filter Function

set_option maxHeartbeats 1500000 in
theorem deletion_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (bound : ∀ u v, u ≠ v → Fintype.card (G.commonNeighbors u v) ≤ 2)
    (four : (∑ u : V, ∑ v : {v : V // v ≠ u},
      if Fintype.card (G.commonNeighbors u v.1) = 2 then 1 else 0) = 4)
    {a b c : V} (hac : a ≠ c) (hab : G.Adj a b) (hcb : G.Adj c b)
    (hac₂ : Fintype.card (G.commonNeighbors a c) = 2) :
    ∀ u v, u ≠ v → Fintype.card ((G.deleteIncidenceSet b).commonNeighbors u v) ≤ 1 := by
  classical
  let D := G.deleteIncidenceSet b
  let j (u v : V) : D.commonNeighbors u v → G.commonNeighbors u v :=
    fun z => ⟨z.1, G.deleteIncidenceSet_le b z.2.1, G.deleteIncidenceSet_le b z.2.2⟩
  have ji (u v : V) : Injective (j u v) := by
    intro x y he
    exact Subtype.ext (congrArg (fun z : G.commonNeighbors u v => (z : V)) he)
  have decrease : Fintype.card (D.commonNeighbors a c) < 2 := by
    rw [← hac₂]
    apply Fintype.card_lt_of_injective_not_surjective (j a c) (ji a c)
    intro hs
    obtain ⟨z, hz⟩ := hs ⟨b, hab, hcb⟩
    have hz' : z.1 = b := congrArg Subtype.val hz
    exact (deleteIncidenceSet_adj.mp z.2.1).2.2 hz'
  let d (u v : V) := (Fintype.card (D.commonNeighbors u v)).choose 2
  let g (u v : V) := (Fintype.card (G.commonNeighbors u v)).choose 2
  have le (u v : V) : d u v ≤ g u v :=
    Nat.choose_le_choose 2 (Fintype.card_le_of_injective _ (ji u v))
  have lt : d a c < g a c := by
    have hd : d a c = 0 := by
      dsimp [d]
      interval_cases Fintype.card (D.commonNeighbors a c) <;> decide
    rw [hd]
    change 0 < (Fintype.card (G.commonNeighbors a c)).choose 2
    rw [hac₂]
    decide
  have budget : (∑ u : V, ∑ v : {v : V // v ≠ u}, g u v.1) = 4 := by
    rw [← four]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    have h := bound u v.1 v.2.symm
    dsimp [g]
    interval_cases Fintype.card (G.commonNeighbors u v.1) <;> decide
  have small : (∑ u : V, ∑ v : {v : V // v ≠ u}, d u v.1) < 4 := by
    rw [← budget]
    apply sum_lt_sum
    · exact fun u _ => sum_le_sum (fun v _ => le u v.1)
    · refine ⟨a, mem_univ a, ?_⟩
      exact sum_lt_sum (fun v _ => le a v.1) ⟨⟨c, hac.symm⟩, mem_univ _, lt⟩
  have hc := OMA.R_Erdos60_erdos_60_variants_two_copies_R4.count_codegrees D
  change 4 * D.copyCount (cycleGraph 4) =
    ∑ u : V, ∑ v : {v : V // v ≠ u}, d u v.1 at hc
  have hz : D.copyCount (cycleGraph 4) = 0 := by omega
  intro u v huv
  change Fintype.card (D.commonNeighbors u v) ≤ 1
  by_contra! h
  have hp : 1 ≤ d u v := Nat.choose_le_choose 2 (show 2 ≤ Fintype.card (D.commonNeighbors u v) by omega)
  have hr : d u v ≤ ∑ t : {t : V // t ≠ u}, d u t.1 :=
    single_le_sum (fun (t : {w : V // w ≠ u}) _ => Nat.zero_le (d u t.1))
      (mem_univ (⟨v, huv.symm⟩ : {t : V // t ≠ u}))
  have hs : (∑ t : {t : V // t ≠ u}, d u t.1) ≤
      ∑ w : V, ∑ t : {t : V // t ≠ w}, d w t.1 :=
    single_le_sum (fun (w : V) _ => Nat.zero_le (∑ t : {t : V // t ≠ w}, d w t.1))
      (mem_univ u)
  omega

set_option maxHeartbeats 1500000 in
theorem repair_square {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {b x y : V}
    (deg : G.degree b = 2)
    (hx : x ≠ b) (hy : y ≠ b) (hxy : x ≠ y)
    (freeD : ∀ u v, u ≠ v → Fintype.card ((G.deleteIncidenceSet b).commonNeighbors u v) ≤ 1)
    (gap : ∀ z, ¬ ((G.deleteIncidenceSet b).Adj x z ∧ (G.deleteIncidenceSet b).Adj y z)) :
    ∃ F : SimpleGraph V, (cycleGraph 4).Free F ∧ G.edgeSet.ncard ≤ F.edgeSet.ncard := by
  classical
  let D := G.deleteIncidenceSet b
  let J := D ⊔ edge b x
  let F := J ⊔ edge b y
  have isolated (z : V) : ¬ D.Adj b z := by
    intro h
    exact (deleteIncidenceSet_adj.mp h).2.1 rfl
  have rel (i k : V) : F.Adj i k ↔
      D.Adj i k ∨ (i = b ∧ (k = x ∨ k = y)) ∨ (k = b ∧ (i = x ∨ i = y)) := by
    simp only [F, J, sup_adj, edge_adj]
    grind
  have uniqD (u v s t : V) (hne : u ≠ v) (hus : D.Adj u s) (hvs : D.Adj v s)
      (hut : D.Adj u t) (hvt : D.Adj v t) : s = t := by
    by_contra hst
    let e : Fin 2 → D.commonNeighbors u v := ![⟨s, hus, hvs⟩, ⟨t, hut, hvt⟩]
    have ei : Injective e := by
      intro i k he
      fin_cases i <;> fin_cases k <;> simp_all [e] <;>
        first
        | exact hst (congrArg (fun z : D.commonNeighbors u v => (z : V)) he)
        | exact hst (congrArg (fun z : D.commonNeighbors u v => (z : V)) he).symm
    have c : 2 ≤ Fintype.card (D.commonNeighbors u v) := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective e ei
    have k : Fintype.card (D.commonNeighbors u v) ≤ 1 := freeD u v hne
    omega
  have symmD (i k : V) : D.Adj i k → D.Adj k i := fun h => h.symm
  have uniqF (u v s t : V) (huv : u ≠ v) (hus : F.Adj u s) (hvs : F.Adj v s)
      (hut : F.Adj u t) (hvt : F.Adj v t) : s = t := by
    have hi (z : V) : ¬ D.Adj z b := fun h => isolated z h.symm
    rw [rel] at hus hvs hut hvt
    by_cases h₁ : u = b <;> by_cases h₂ : v = b <;>
      by_cases h₃ : s = b <;> by_cases h₄ : t = b <;>
      grind only
  have fbound (u v : V) (huv : u ≠ v) : Fintype.card (F.commonNeighbors u v) ≤ 1 := by
    let f : F.commonNeighbors u v → Unit := fun _ => ()
    have inj : Injective f := by
      intro s t _
      exact Subtype.ext (uniqF u v s.1 t.1 huv s.2.1 s.2.2 t.2.1 t.2.2)
    simpa using Fintype.card_le_of_injective f inj
  have fc := OMA.R_Erdos60_erdos_60_variants_two_copies_R4.count_codegrees F
  have zero : (∑ u : V, ∑ v : {v : V // v ≠ u},
    (Fintype.card (F.commonNeighbors u v.1)).choose 2) = 0 := by
    apply sum_eq_zero
    intro u _
    apply sum_eq_zero
    intro v _
    exact Nat.choose_eq_zero_of_lt (by have := fbound u v.1 v.2.symm; omega)
  have ffree : (cycleGraph 4).Free F := copyCount_eq_zero.mp (by omega)
  have noJ : ¬ J.Adj b y := by
    simp only [J, sup_adj, edge_adj]
    grind only
  have sizeD : D.edgeFinset.card = G.edgeFinset.card - 2 := by
    rw [card_edgeFinset_deleteIncidenceSet, deg]
  have sizeJ : J.edgeFinset.card = D.edgeFinset.card + 1 :=
    card_edgeFinset_sup_edge D (isolated x) hx.symm
  have sizeF : F.edgeFinset.card = J.edgeFinset.card + 1 := by
    have e : @edgeFinset V J J.fintypeEdgeSet =
        @edgeFinset V J (D.fintypeEdgeSetSup (edge b x)) :=
      congrArg (fun t : Fintype J.edgeSet => @edgeFinset V J t) (Subsingleton.elim _ _)
    have h := card_edgeFinset_sup_edge J noJ hy.symm
    rw [e] at h
    exact h
  have enough : 2 ≤ G.edgeFinset.card := by
    rw [← deg]
    exact G.degree_le_card_edgeFinset b
  refine ⟨F, ffree, ?_⟩
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  change G.edgeFinset.card ≤ F.edgeFinset.card
  omega

/-- Only graphs with no degree-two corner of the exceptional square remain in this branch. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    let c (u v : Fin n) := Fintype.card (G.commonNeighbors u v)
    (∀ u v, u ≠ v → c u v ≤ 2) →
    (∑ u : Fin n, ∑ v : {v : Fin n // v ≠ u}, if c u v.1 = 2 then 1 else 0) = 4 →
    (∃ u v, u ≠ v ∧ c u v = 2 ∧ G.Adj u v) →
    (∀ a b d, a ≠ d → c a d = 2 → G.Adj a b → G.Adj d b → G.degree b ≠ 2) →
    ∃ F : SimpleGraph (Fin n), (cycleGraph 4).Free F ∧ G.edgeSet.ncard ≤ F.edgeSet.ncard

/-- A deleted degree-two corner with no uncovered pair leaves an almost perfect friendship graph.
This branch only asks for a replacement at the edge count of that deleted graph plus two. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (D : SimpleGraph (Fin n)) [DecidableRel D.Adj], ∀ b : Fin n,
    (∀ z, ¬ D.Adj b z) →
    (∀ u v, u ≠ b → v ≠ b → u ≠ v → Fintype.card (D.commonNeighbors u v) = 1) →
    ∃ F : SimpleGraph (Fin n), (cycleGraph 4).Free F ∧ D.edgeSet.ncard + 2 ≤ F.edgeSet.ncard

theorem main : H1 → H2 → OMA.R_Erdos60_erdos_60_variants_two_copies_R4.H2 := by
  intro large verified
  filter_upwards [large, verified] with n large verified
  intro G inst c bound four chord
  classical
  by_cases all : ∀ a b d, a ≠ d → Fintype.card (G.commonNeighbors a d) = 2 →
      G.Adj a b → G.Adj d b → G.degree b ≠ 2
  · exact large G bound four chord all
  · push_neg at all
    obtain ⟨a, b, d, had, had₂, hab, hdb, deg⟩ := all
    let D := G.deleteIncidenceSet b
    have hb (z : Fin n) : ¬ D.Adj b z := by
      intro ha
      exact (deleteIncidenceSet_adj.mp ha).2.1 rfl
    have fD := deletion_bound G bound four had hab hdb had₂
    by_cases full : ∀ u v, u ≠ b → v ≠ b → u ≠ v → ∃ z, D.Adj u z ∧ D.Adj v z
    · have ones (u v : Fin n) (hu : u ≠ b) (hv : v ≠ b) (huv : u ≠ v) :
          Fintype.card (D.commonNeighbors u v) = 1 := by
        obtain ⟨z, huz, hvz⟩ := full u v hu hv huv
        let nz : Nonempty (D.commonNeighbors u v) := ⟨⟨z, huz, hvz⟩⟩
        have pos : 0 < Fintype.card (D.commonNeighbors u v) := @Fintype.card_pos _ _ nz
        have cap : Fintype.card (D.commonNeighbors u v) ≤ 1 := fD u v huv
        omega
      obtain ⟨F, freeF, size⟩ := verified D b hb ones
      have dd : D.edgeFinset.card = G.edgeFinset.card - 2 := by
        rw [card_edgeFinset_deleteIncidenceSet, deg]
      have enough : 2 ≤ G.edgeFinset.card := by
        rw [← deg]
        exact G.degree_le_card_edgeFinset b
      have raw (A : SimpleGraph (Fin n)) [DecidableRel A.Adj] :
          A.edgeSet.ncard = A.edgeFinset.card := Set.ncard_eq_toFinset_card' _
      refine ⟨F, freeF, ?_⟩
      rw [raw G, raw F]
      rw [raw D, raw F] at size
      omega
    · push_neg at full
      obtain ⟨x, y, hx, hy, hxy, gap⟩ := full
      apply repair_square G deg hx hy hxy fD
      intro z hz
      exact gap z hz.1 hz.2

end OMA.R_Erdos60_erdos_60_variants_two_copies_R4_H2_R1
