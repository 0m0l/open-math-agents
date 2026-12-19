import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H1_R1

/-!
For a decomposition into connected 2-regular subgraphs, choose one edge of
each subgraph with no shared endpoints. A previous edge forbids at most four
edges of the next cycle, so this is possible when `4 * (k - 1) < |V|`.
Deleting the chosen edge leaves a linear forest in each subgraph. The
chosen edges together form the additional matching.
-/

open SimpleGraph LinearArboricityConjecture
open scoped BigOperators

namespace OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H1_R1_H1_R2

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem neighbor_eq_of_two (G : SimpleGraph V) [DecidableRel G.Adj]
    {v a b w : V} (h : G.degree v = 2) (hab : a ≠ b) (ha : G.Adj v a) (hb : G.Adj v b)
    (hw : G.Adj v w) : w = a ∨ w = b := by
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hxa | hxb
    · rw [hxa]
      exact (G.mem_neighborFinset v a).mpr ha
    · rw [hxb]
      exact (G.mem_neighborFinset v b).mpr hb
  have hcard : (G.neighborFinset v).card ≤ ({a, b} : Finset V).card := by
    rw [G.card_neighborFinset_eq_degree v, h]
    have hne : a ∉ ({b} : Finset V) := by simpa using hab
    rw [Finset.card_insert_of_notMem hne, Finset.card_singleton]
  have he := Finset.eq_of_subset_of_card_le hsub hcard
  have hm := (G.mem_neighborFinset v w).mpr hw
  rw [← he, Finset.mem_insert, Finset.mem_singleton] at hm
  exact hm

private theorem delete_one_from_cycle (D : SimpleGraph V) [DecidableRel D.Adj]
    (hconn : D.Connected) (hdeg : ∀ v, D.degree v = 2) (e : Sym2 V) (he : e ∈ D.edgeSet) :
    IsLinearForest (D.deleteEdges {e}) := by
  classical
  let F := D.deleteEdges {e}
  have hle : F ≤ D := deleteEdges_le _
  refine ⟨?_, fun v => ?_⟩
  · intro u c hc
    have hnear (v : V) (hv : v ∈ c.support) :
        ∃ x y, x ≠ y ∧ F.Adj v x ∧ F.Adj v y ∧ x ∈ c.support ∧ y ∈ c.support := by
      let r := c.rotate v hv
      have hr : r.IsCycle := hc.rotate _
      refine ⟨r.snd, r.penultimate, hr.snd_ne_penultimate, r.adj_snd hr.not_nil,
        (r.adj_penultimate hr.not_nil).symm, ?_, ?_⟩
      · exact (Walk.mem_support_rotate_iff c v hv).mp (r.getVert_mem_support 1)
      · exact (Walk.mem_support_rotate_iff c v hv).mp (r.getVert_mem_support (r.length - 1))
    have hclosed {v w : V} (hv : v ∈ c.support) (hw : D.Adj v w) : w ∈ c.support := by
      obtain ⟨x, y, hxy, hx, hy, hx', hy'⟩ := hnear v hv
      rcases neighbor_eq_of_two D (hdeg v) hxy (hle hx) (hle hy) hw with rfl | rfl
      · exact hx'
      · exact hy'
    have through {a b : V} (p : D.Walk a b) : a ∈ c.support → b ∈ c.support := by
      induction p with
      | nil => exact id
      | cons h _ ih => exact fun hm => ih (hclosed hm h)
    have hall (v : V) : v ∈ c.support := by
      obtain ⟨p⟩ := hconn.preconnected u v
      exact through p c.start_mem_support
    obtain ⟨a, b⟩ := e
    obtain ⟨x, y, hxy, hx, hy, _, _⟩ := hnear a (hall a)
    have hab : D.Adj a b := he
    rcases neighbor_eq_of_two D (hdeg a) hxy (hle hx) (hle hy) hab with h | h
    · subst x
      exact (deleteEdges_adj.mp hx).2 (by simp)
    · subst y
      exact (deleteEdges_adj.mp hy).2 (by simp)
  · have hs : F.neighborSet v ⊆ D.neighborSet v := fun _ h => hle h
    exact (Set.ncard_le_ncard hs).trans_eq
      ((OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1.degree_eq_ncard D v).symm.trans
        (hdeg v))

private theorem edge_avoiding (D : SimpleGraph V) [DecidableRel D.Adj] (hdeg : ∀ v, D.degree v = 2)
    (B : Finset V) (hB : B.card * 2 < Fintype.card V) :
    ∃ e ∈ D.edgeFinset, ∀ v ∈ e, v ∉ B := by
  classical
  have hE : D.edgeFinset.card = Fintype.card V := by
    have htwo : 2 * D.edgeFinset.card = 2 * Fintype.card V := calc
      _ = ∑ v : V, D.degree v := D.sum_degrees_eq_twice_card_edges.symm
      _ = ∑ _v : V, (2 : ℕ) := Finset.sum_congr rfl (fun v _ => hdeg v)
      _ = _ := by simp [nsmul_eq_mul, Nat.mul_comm]
    omega
  by_contra hn
  let incident (v : V) := D.incidenceFinset v
  have hsub : D.edgeFinset ⊆ B.biUnion incident := by
    intro e he
    have hex : ∃ v, v ∈ e ∧ v ∈ B := by
      by_contra hv
      exact hn ⟨e, he, fun v hve hB' => hv ⟨v, hve, hB'⟩⟩
    obtain ⟨v, hv, hvB⟩ := hex
    refine Finset.mem_biUnion.mpr ⟨v, hvB, ?_⟩
    change e ∈ D.incidenceFinset v
    rw [D.incidenceFinset_eq_filter v]
    exact Finset.mem_filter.mpr ⟨he, hv⟩
  have hN := Finset.card_biUnion_le_card_mul B incident 2 (fun v _ => by
    change (D.incidenceFinset v).card ≤ 2
    rw [D.card_incidenceFinset_eq_degree v, hdeg])
  have hle := (Finset.card_le_card hsub).trans hN
  omega

private theorem choose_edges {k : ℕ} [Nonempty V] (D : Fin k → SimpleGraph V)
    (hdeg : ∀ i v, ((D i).neighborSet v).ncard = 2) (hsize : 4 * k ≤ Fintype.card V + 3) :
    ∃ e : Fin k → Sym2 V, (∀ i, e i ∈ (D i).edgeSet) ∧
      ∀ i j, i ≠ j → ∀ v ∈ e i, v ∉ e j := by
  classical
  have hex (S : Finset (Fin k)) : ∃ e : Fin k → Sym2 V,
      (∀ i ∈ S, e i ∈ (D i).edgeSet) ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ v ∈ e i, v ∉ e j := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => s(Classical.arbitrary V, Classical.arbitrary V), by simp, by simp⟩
    | @insert i T hi ih =>
      obtain ⟨f, hf, hpair⟩ := ih
      let B := T.biUnion fun j => (f j).toFinset
      have hB : B.card ≤ T.card * 2 := by
        refine Finset.card_biUnion_le_card_mul _ _ 2 (fun j hj => ?_)
        rw [Sym2.card_toFinset_of_not_isDiag _ (not_isDiag_of_mem_edgeSet _ (hf j hj))]
      have hT : T.card < k := by simpa only [Fintype.card_fin] using Finset.card_lt_univ_of_notMem hi
      have hD (v : V) : (D i).degree v = 2 :=
        (OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1.degree_eq_ncard
          (D i) v).trans (hdeg i v)
      obtain ⟨a, ha, haFree⟩ := edge_avoiding (D i) hD B (by omega)
      have blocked (j : Fin k) (hj : j ∈ T) (v : V) (hv : v ∈ f j) : v ∈ B :=
        Finset.mem_biUnion.mpr ⟨j, hj, Sym2.mem_toFinset.mpr hv⟩
      let g (j : Fin k) := if j = i then a else f j
      refine ⟨g, ?_, ?_⟩
      · intro j hj
        by_cases h : j = i
        · subst j
          simpa only [g, if_pos rfl] using mem_edgeFinset.mp ha
        · simpa only [g, if_neg h] using hf j ((Finset.mem_insert.mp hj).resolve_left h)
      · intro j hj l hl hjl v hv hw
        by_cases h : j = i
        · subst j
          have hlt : l ∈ T := (Finset.mem_insert.mp hl).resolve_left hjl.symm
          exact haFree v (by simpa only [g, if_pos rfl] using hv)
            (blocked l hlt v (by simpa only [g, if_neg hjl.symm] using hw))
        · have hjt : j ∈ T := (Finset.mem_insert.mp hj).resolve_left h
          by_cases h' : l = i
          · subst l
            exact haFree v (by simpa only [g, if_pos rfl] using hw)
              (blocked j hjt v (by simpa only [g, if_neg h] using hv))
          · exact hpair j hjt l ((Finset.mem_insert.mp hl).resolve_left h') hjl v
              (by simpa only [g, if_neg h] using hv) (by simpa only [g, if_neg h'] using hw)
  obtain ⟨e, he, hdis⟩ := hex Finset.univ
  exact ⟨e, fun i => he i (Finset.mem_univ _), fun i j => hdis i (Finset.mem_univ _) j (Finset.mem_univ _)⟩

private theorem matching_forest {k : ℕ} (e : Fin k → Sym2 V)
    (hdis : ∀ i j, i ≠ j → ∀ v ∈ e i, v ∉ e j) :
    IsLinearForest (fromEdgeSet (Set.range e)) := by
  classical
  let M := fromEdgeSet (Set.range e)
  have hsub (v : V) : (M.neighborSet v).Subsingleton := by
    intro x hx y hy
    change (∃ i : Fin k, e i = s(v, x)) ∧ v ≠ x at hx
    change (∃ j : Fin k, e j = s(v, y)) ∧ v ≠ y at hy
    obtain ⟨i, hi⟩ := hx.1
    obtain ⟨j, hj⟩ := hy.1
    have h : i = j := by
      by_contra hne
      exact hdis i j hne v (by rw [hi]; simp [Sym2.mem_iff]) (by rw [hj]; simp [Sym2.mem_iff])
    subst j
    rcases Sym2.eq_iff.mp (hi.symm.trans hj) with ⟨_, hxy⟩ | ⟨hyv, hxv⟩
    · exact hxy
    · exact hxv.trans hyv
  refine ⟨?_, fun v => (Set.ncard_le_one_iff_subsingleton.mpr (hsub v)).trans (by decide)⟩
  intro v p hp
  exact hp.snd_ne_penultimate (hsub v (p.adj_snd hp.not_nil) (p.adj_penultimate hp.not_nil).symm)

private theorem decomp_of_spanning_cycles [Nonempty V] {k : ℕ} (G : SimpleGraph V)
    (hsize : 4 * k ≤ Fintype.card V + 3) (D : Fin k → SimpleGraph V)
    (hD : ∀ i, (D i).Connected ∧ (∀ v, ((D i).neighborSet v).ncard = 2) ∧ D i ≤ G)
    (hcover : ∀ u v, G.Adj u v ↔ ∃! i, (D i).Adj u v) : HasLinearForestDecomposition G (k + 1) := by
  classical
  obtain ⟨e, he, hdis⟩ := choose_edges D (fun i => (hD i).2.1) hsize
  let M := fromEdgeSet (Set.range e)
  let R (i : Fin k) := (D i).deleteEdges {e i}
  let F : Fin (k + 1) → SimpleGraph V := Fin.snoc R M
  have hM : M ≤ G := by
    intro u v huv
    change (∃ i : Fin k, e i = s(u, v)) ∧ u ≠ v at huv
    obtain ⟨i, hi⟩ := huv.1
    apply (hD i).2.2
    change s(u, v) ∈ (D i).edgeSet
    rw [← hi]
    exact he i
  have hF (i : Fin (k + 1)) : IsLinearForest (F i) ∧ F i ≤ G := by
    induction i using Fin.lastCases with
    | last => simpa [F] using And.intro (matching_forest e hdis) hM
    | cast i =>
      have hdeg (v) : (D i).degree v = 2 :=
        (OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1.degree_eq_ncard
          (D i) v).trans ((hD i).2.1 v)
      simpa only [F, Fin.snoc_castSucc] using And.intro (delete_one_from_cycle (D i) (hD i).1 hdeg _ (he i))
        (le_trans (deleteEdges_le {e i}) (hD i).2.2)
  refine ⟨F, hF, fun u v => ⟨?_, ?_⟩⟩
  · intro huv
    obtain ⟨i, hi, huniq⟩ := (hcover u v).mp huv
    by_cases h : e i = s(u, v)
    · refine ⟨Fin.last k, ?_, ?_⟩
      · have hm : M.Adj u v := by
          change (∃ j : Fin k, e j = s(u, v)) ∧ u ≠ v
          exact ⟨⟨i, h⟩, huv.ne⟩
        simpa only [F, Fin.snoc_last] using hm
      · intro j hj
        induction j using Fin.lastCases with
        | last => rfl
        | cast j =>
          have hj' : (R j).Adj u v := by simpa only [F, Fin.snoc_castSucc] using hj
          have hjD := (deleteEdges_adj.mp hj').1
          have heq : j = i := huniq j hjD
          subst j
          exact ((deleteEdges_adj.mp hj').2 (by simpa only [Set.mem_singleton_iff] using h.symm)).elim
    · refine ⟨i.castSucc, ?_, ?_⟩
      · simpa only [F, Fin.snoc_castSucc] using
          (deleteEdges_adj.mpr ⟨hi, by simpa only [Set.mem_singleton_iff] using Ne.symm h⟩ : (R i).Adj u v)
      · intro j hj
        induction j using Fin.lastCases with
        | last =>
          have hj' : M.Adj u v := by simpa only [F, Fin.snoc_last] using hj
          change (∃ l : Fin k, e l = s(u, v)) ∧ u ≠ v at hj'
          obtain ⟨l, hl⟩ := hj'.1
          have hlD : (D l).Adj u v := by
            change s(u, v) ∈ (D l).edgeSet
            rw [← hl]
            exact he l
          have heq : l = i := huniq l hlD
          subst l
          exact (h hl).elim
        | cast j =>
          have hj' : (R j).Adj u v := by simpa only [F, Fin.snoc_castSucc] using hj
          exact congrArg Fin.castSucc (huniq j (deleteEdges_adj.mp hj').1)
  · rintro ⟨i, hi, _⟩
    exact (hF i).2 hi

/-- Orders below the greedy matching threshold. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
    2 ≤ k → (∀ v, (G.neighborSet v).ncard = 2 * k) → Fintype.card V + 3 < 4 * k →
    HasLinearForestDecomposition G (k + 1)

/-- Larger graphs without a decomposition into spanning cycles. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
    2 ≤ k → (∀ v, (G.neighborSet v).ncard = 2 * k) → 4 * k ≤ Fintype.card V + 3 →
    (¬ ∃ D : Fin k → SimpleGraph V,
      (∀ i, (D i).Connected ∧ (∀ v, ((D i).neighborSet v).ncard = 2) ∧ D i ≤ G) ∧
      ∀ u v, G.Adj u v ↔ ∃! i, (D i).Adj u v) →
    HasLinearForestDecomposition G (k + 1)

theorem main : H1 → H2 → OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H1_R1.H1 := by
  classical
  intro h1 h2 V _ _ G _ k hk hreg
  by_cases hn : 4 * k ≤ Fintype.card V + 3
  · by_cases hD : ∃ D : Fin k → SimpleGraph V,
        (∀ i, (D i).Connected ∧ (∀ v, ((D i).neighborSet v).ncard = 2) ∧ D i ≤ G) ∧
        ∀ u v, G.Adj u v ↔ ∃! i, (D i).Adj u v
    · obtain ⟨D, hD, hcover⟩ := hD
      exact decomp_of_spanning_cycles G hn D hD hcover
    · exact h2 V G k hk hreg hn hD
  · exact h1 V G k hk hreg (by omega)

end OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H1_R1_H1_R2
