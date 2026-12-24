import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H2_R1

-- Reduction target: https://lefttosolve.com/p/LinearArboricityConjecture.linear_arboricity_conjecture.variants.regular.R1.H2.R1.H1

/-!
When an odd-regular graph decomposes into Hamilton cycles and a perfect
matching, cut one edge from each cycle. Reserve its endpoints and their
partners in the perfect matching. A previous cut blocks at most eight
edges of the next cycle, so the cuts can be chosen if 8(k - 1) < |V|.
The cycles become paths, while their removed edges and the perfect matching
form a linear forest. Each original matching edge has at most one endpoint
incident to a removed edge.

For Hamilton decompositions and their use in linear arboricity, see Glock,
Kühn and Osthus, "Optimal path and cycle decompositions of dense quasirandom
graphs", Section 6, https://web.mat.bham.ac.uk/D.Kuehn/cycledec%20final.pdf.
-/

open SimpleGraph LinearArboricityConjecture

namespace OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H2_R1_H1_R1

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem neighbor_eq_of_two (G : SimpleGraph V) [DecidableRel G.Adj]
    {v a b w : V} (h : G.degree v = 2) (hab : a ≠ b) (ha : G.Adj v a) (hb : G.Adj v b)
    (hw : G.Adj v w) : w = a ∨ w = b := by
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    apply (G.mem_neighborFinset v x).mpr
    rcases hx with hxa | hxb
    · rwa [hxa]
    · rwa [hxb]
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
    have hab : D.Adj a b := he
    obtain ⟨x, y, hxy, hx, hy, _, _⟩ := hnear a (hall a)
    rcases neighbor_eq_of_two D (hdeg a) hxy (hle hx) (hle hy) hab with h | h
    · subst b
      exact (deleteEdges_adj.mp hx).2 (by simp)
    · subst b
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
    have hsum := Finset.sum_const_nat (s := Finset.univ) (fun v _ => hdeg v)
    rw [Finset.card_univ] at hsum
    have h := hsum.symm.trans D.sum_degrees_eq_twice_card_edges
    omega
  by_contra hn
  have hsub : D.edgeFinset ⊆ B.biUnion (fun v => D.incidenceFinset v) := by
    intro e he
    have hex : ∃ v, v ∈ e ∧ v ∈ B := by
      by_contra hv
      exact hn ⟨e, he, fun v hve hB' => hv ⟨v, hve, hB'⟩⟩
    obtain ⟨v, hv, hvB⟩ := hex
    exact Finset.mem_biUnion.mpr ⟨v, hvB, by rw [D.incidenceFinset_eq_filter v]; exact Finset.mem_filter.mpr ⟨he, hv⟩⟩
  have hN := Finset.card_biUnion_le_card_mul B (fun v => D.incidenceFinset v) 2 (fun v _ => by
    rw [D.card_incidenceFinset_eq_degree v, hdeg])
  have hle := (Finset.card_le_card hsub).trans hN
  omega

private theorem choose_edges {k : ℕ} [Nonempty V] (D : Fin k → SimpleGraph V)
    (hdeg : ∀ i v, ((D i).neighborSet v).ncard = 2)
    (μ : V → V) (hinv : Function.Involutive μ) (hsize : 8 * k ≤ Fintype.card V + 7) :
    ∃ e : Fin k → Sym2 V, (∀ i, e i ∈ (D i).edgeSet) ∧
      ∀ i j, i ≠ j → ∀ v ∈ e i, v ∉ e j ∧ μ v ∉ e j := by
  classical
  have hex (S : Finset (Fin k)) : ∃ e : Fin k → Sym2 V,
      (∀ i ∈ S, e i ∈ (D i).edgeSet) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ v ∈ e i, v ∉ e j ∧ μ v ∉ e j := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => s(Classical.arbitrary V, Classical.arbitrary V), by simp, by simp⟩
    | @insert i T hi ih =>
      obtain ⟨f, hf, hpair⟩ := ih
      let E := T.biUnion fun j => (f j).toFinset
      let B := E ∪ E.image μ
      have hE : E.card ≤ T.card * 2 := by
        refine Finset.card_biUnion_le_card_mul _ _ 2 (fun j hj => ?_)
        rw [Sym2.card_toFinset_of_not_isDiag _ (not_isDiag_of_mem_edgeSet _ (hf j hj))]
      have hB : B.card ≤ T.card * 4 := by
        have hiCard : (E.image μ).card ≤ E.card := Finset.card_image_le
        have hu : B.card ≤ E.card + (E.image μ).card := Finset.card_union_le _ _
        omega
      have hT : T.card < k := by
        simpa only [Fintype.card_fin] using Finset.card_lt_univ_of_notMem hi
      have hD (v : V) : (D i).degree v = 2 :=
        (OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1.degree_eq_ncard
          (D i) v).trans (hdeg i v)
      obtain ⟨a, ha, haFree⟩ := edge_avoiding (D i) hD B (by omega)
      have blocked (j : Fin k) (hj : j ∈ T) (v : V) (hv : v ∈ f j) :
          v ∈ B ∧ μ v ∈ B := by
        have he : v ∈ E := Finset.mem_biUnion.mpr ⟨j, hj, Sym2.mem_toFinset.mpr hv⟩
        exact ⟨Finset.mem_union.mpr (Or.inl he),
          Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨v, he, rfl⟩))⟩
      let g (j : Fin k) := if j = i then a else f j
      refine ⟨g, ?_, ?_⟩
      · intro j hj
        by_cases h : j = i
        · subst j
          simpa only [g, if_pos rfl] using mem_edgeFinset.mp ha
        · simpa only [g, if_neg h] using hf j ((Finset.mem_insert.mp hj).resolve_left h)
      · intro j hj l hl hjl v hv
        by_cases h : j = i
        · subst j
          have hlt : l ∈ T := (Finset.mem_insert.mp hl).resolve_left hjl.symm
          have hva : v ∈ a := by simpa only [g, if_pos rfl] using hv
          constructor
          · intro hw
            exact haFree v hva
              (blocked l hlt v (by simpa only [g, if_neg hjl.symm] using hw)).1
          · intro hw
            have hinter := (blocked l hlt (μ v)
              (by simpa only [g, if_neg hjl.symm] using hw)).2
            exact haFree v hva (by simpa only [hinv v] using hinter)
        · have hjt : j ∈ T := (Finset.mem_insert.mp hj).resolve_left h
          have hvf : v ∈ f j := by simpa only [g, if_neg h] using hv
          by_cases h' : l = i
          · subst l
            have hh := blocked j hjt v hvf
            simpa only [g, if_pos rfl] using
              (show v ∉ a ∧ μ v ∉ a from
                ⟨fun hv => haFree v hv hh.1, fun hv => haFree (μ v) hv hh.2⟩)
          · simpa only [g, if_neg h'] using
              hpair j hjt l ((Finset.mem_insert.mp hl).resolve_left h') hjl v hvf
  obtain ⟨e, he, hdis⟩ := hex Finset.univ
  exact ⟨e, fun i => he i (Finset.mem_univ _),
    fun i j => hdis i (Finset.mem_univ _) j (Finset.mem_univ _)⟩

private def pairGraph (μ : V → V) (hinv : Function.Involutive μ)
    (hfix : ∀ v, μ v ≠ v) : SimpleGraph V where
  Adj u v := μ u = v
  symm.symm u v huv := by rw [← huv, hinv u]
  loopless.irrefl v := hfix v

private theorem paired_edges_forest {k : ℕ} (e : Fin k → Sym2 V) (μ : V → V)
    (hinv : Function.Involutive μ) (hfix : ∀ v, μ v ≠ v)
    (hdis : ∀ i j, i ≠ j → ∀ v ∈ e i, v ∉ e j)
    (hpartner : ∀ i j, ∀ v ∈ e i, μ v ∉ e j) :
    IsLinearForest (pairGraph μ hinv hfix ⊔ fromEdgeSet (Set.range e)) := by
  classical
  let A := fromEdgeSet (Set.range e)
  let F := pairGraph μ hinv hfix ⊔ A
  have single (v : V) : (A.neighborSet v).Subsingleton := by
    intro x hx y hy
    obtain ⟨i, hi⟩ := ((fromEdgeSet_adj (Set.range e)).mp hx).1
    obtain ⟨j, hj⟩ := ((fromEdgeSet_adj (Set.range e)).mp hy).1
    have h : i = j := by
      by_contra hne
      exact hdis i j hne v (by rw [hi]; simp [Sym2.mem_iff]) (by rw [hj]; simp [Sym2.mem_iff])
    subst j
    rcases Sym2.eq_iff.mp (hi.symm.trans hj) with ⟨_, hxy⟩ | ⟨hyv, hxv⟩
    · exact hxy
    · exact hxv.trans hyv
  have used {v w : V} (h : A.Adj v w) : ∃ i, v ∈ e i := by
    obtain ⟨i, hi⟩ := ((fromEdgeSet_adj (Set.range e)).mp h).1
    exact ⟨i, by rw [hi]; simp [Sym2.mem_iff]⟩
  refine ⟨?_, ?_⟩
  · intro u p hp
    have through (v : V) (hv : v ∈ p.support) : ∃ i, v ∈ e i ∧ μ v ∈ p.support := by
      let q := p.rotate v hv
      have hq : q.IsCycle := hp.rotate _
      have hs : μ v = q.snd ∨ A.Adj v q.snd := q.adj_snd hq.not_nil
      have ht : μ v = q.penultimate ∨ A.Adj v q.penultimate :=
        (q.adj_penultimate hq.not_nil).symm
      have hsupp : q.snd ∈ p.support :=
        (Walk.mem_support_rotate_iff p v hv).mp (q.getVert_mem_support 1)
      have htupp : q.penultimate ∈ p.support :=
        (Walk.mem_support_rotate_iff p v hv).mp (q.getVert_mem_support (q.length - 1))
      rcases hs with hs | hs <;> rcases ht with ht | ht
      · exact (hq.snd_ne_penultimate (hs.symm.trans ht)).elim
      · obtain ⟨i, hi⟩ := used ht
        exact ⟨i, hi, by rwa [hs]⟩
      · obtain ⟨i, hi⟩ := used hs
        exact ⟨i, hi, by rwa [ht]⟩
      · exact (hq.snd_ne_penultimate (single v hs ht)).elim
    obtain ⟨i, hi, hu⟩ := through u p.start_mem_support
    obtain ⟨j, hj, _⟩ := through (μ u) hu
    exact hpartner i j u hi hj
  · intro v
    have hsub : F.neighborSet v ⊆ insert (μ v) (A.neighborSet v) := by
      intro w hw
      change μ v = w ∨ A.Adj v w at hw
      rcases hw with he | he
      · exact Set.mem_insert_iff.mpr (Or.inl he.symm)
      · exact Set.mem_insert_iff.mpr (Or.inr he)
    have ha := Set.ncard_le_one_iff_subsingleton.mpr (single v)
    exact (Set.ncard_le_ncard hsub).trans <|
      (Set.ncard_insert_le _ _).trans (by omega)

private theorem decomp_of_paired_spanning_cycles [Nonempty V] {k : ℕ} (G : SimpleGraph V)
    (hsize : 8 * k ≤ Fintype.card V + 7) (D : Fin k → SimpleGraph V)
    (hD : ∀ i, (D i).Connected ∧ (∀ v, ((D i).neighborSet v).ncard = 2) ∧ D i ≤ G)
    (μ : V → V) (hinv : Function.Involutive μ) (hfix : ∀ v, μ v ≠ v)
    (hcover : ∀ u v, G.Adj u v ↔
      (μ u = v ∧ ∀ i, ¬ (D i).Adj u v) ∨ (μ u ≠ v ∧ ∃! i, (D i).Adj u v)) :
    HasLinearForestDecomposition G (k + 1) := by
  classical
  obtain ⟨e, he, hsep⟩ := choose_edges D (fun i => (hD i).2.1) μ hinv hsize
  have noPair (i : Fin k) {u v : V} (h : (D i).Adj u v) : μ u ≠ v := by
    rcases (hcover u v).mp ((hD i).2.2 h) with hp | hp
    · exact (hp.2 i h).elim
    · exact hp.1
  have withinEdge (i : Fin k) (s : Sym2 V) (hs : s ∈ (D i).edgeSet)
      (v : V) (hv : v ∈ s) : μ v ∉ s := by
    obtain ⟨a, b⟩ := s
    have hab : (D i).Adj a b := hs
    intro hw
    simp only [Sym2.mem_iff] at hv hw
    rcases hv with rfl | rfl
    · exact hw.elim (hfix _) (noPair i hab)
    · exact hw.elim (noPair i hab.symm) (hfix _)
  have hpartner (i j : Fin k) (v : V) (hv : v ∈ e i) : μ v ∉ e j := by
    by_cases h : i = j
    · subst j
      exact withinEdge i (e i) (he i) v hv
    · exact (hsep i j h v hv).2
  let A := fromEdgeSet (Set.range e)
  let M := pairGraph μ hinv hfix ⊔ A
  let R (i : Fin k) := (D i).deleteEdges {e i}
  let F : Fin (k + 1) → SimpleGraph V := Fin.snoc R M
  have hM : M ≤ G := by
    intro u v huv
    change μ u = v ∨ A.Adj u v at huv
    rcases huv with hμ | ha
    · exact (hcover u v).mpr (Or.inl ⟨hμ, fun i h => noPair i h hμ⟩)
    · obtain ⟨i, hi⟩ := ((fromEdgeSet_adj (Set.range e)).mp ha).1
      exact (hD i).2.2 (show s(u, v) ∈ (D i).edgeSet from hi ▸ he i)
  have hF (i : Fin (k + 1)) : IsLinearForest (F i) ∧ F i ≤ G := by
    induction i using Fin.lastCases with
    | last =>
        exact And.intro
          (show IsLinearForest (F (Fin.last k)) by
            simpa only [F, Fin.snoc_last] using
              paired_edges_forest e μ hinv hfix (fun i j h v hv => (hsep i j h v hv).1) hpartner)
          (by simpa only [F, Fin.snoc_last] using hM)
    | cast i =>
        have hdeg (v : V) : (D i).degree v = 2 :=
          (OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1.degree_eq_ncard
            (D i) v).trans ((hD i).2.1 v)
        simpa only [F, Fin.snoc_castSucc] using
          And.intro (delete_one_from_cycle (D i) (hD i).1 hdeg _ (he i))
            (le_trans (deleteEdges_le {e i}) (hD i).2.2)
  refine ⟨F, hF, fun u v => ⟨?_, ?_⟩⟩
  · intro huv
    rcases (hcover u v).mp huv with ⟨hμ, hno⟩ | ⟨hnμ, i, hi, huniq⟩
    · refine ⟨Fin.last k, ?_, ?_⟩
      · simpa only [F, Fin.snoc_last] using (show M.Adj u v from Or.inl hμ)
      · intro j hj
        induction j using Fin.lastCases with
        | last => rfl
        | cast j =>
            have hj' : (R j).Adj u v := by simpa only [F, Fin.snoc_castSucc] using hj
            exact (hno j (deleteEdges_adj.mp hj').1).elim
    · by_cases h : e i = s(u, v)
      · refine ⟨Fin.last k, ?_, ?_⟩
        · have ha : A.Adj u v := (fromEdgeSet_adj (Set.range e)).mpr ⟨⟨i, h⟩, huv.ne⟩
          simpa only [F, Fin.snoc_last] using (show M.Adj u v from Or.inr ha)
        · intro j hj
          induction j using Fin.lastCases with
          | last => rfl
          | cast j =>
              have hj' : (R j).Adj u v := by simpa only [F, Fin.snoc_castSucc] using hj
              have heq : j = i := huniq j (deleteEdges_adj.mp hj').1
              subst j
              exact ((deleteEdges_adj.mp hj').2 (by simpa only [Set.mem_singleton_iff] using h.symm)).elim
      · refine ⟨i.castSucc, ?_, ?_⟩
        · simpa only [F, Fin.snoc_castSucc] using
            (deleteEdges_adj.mpr ⟨hi, by simpa only [Set.mem_singleton_iff] using Ne.symm h⟩ : (R i).Adj u v)
        · intro j hj
          induction j using Fin.lastCases with
          | last =>
              have hm : M.Adj u v := by simpa only [F, Fin.snoc_last] using hj
              change μ u = v ∨ A.Adj u v at hm
              obtain ⟨l, hl⟩ := ((fromEdgeSet_adj (Set.range e)).mp (hm.resolve_left hnμ)).1
              have hlD : (D l).Adj u v := show s(u, v) ∈ (D l).edgeSet from hl ▸ he l
              have hEq : l = i := huniq l hlD
              exact (h (hEq ▸ hl)).elim
          | cast j =>
              have hj' : (R j).Adj u v := by simpa only [F, Fin.snoc_castSucc] using hj
              exact congrArg Fin.castSucc (huniq j (deleteEdges_adj.mp hj').1)
  · rintro ⟨i, hi, _⟩
    exact (hF i).2 hi

/-- The order is below the bound for choosing the cuts. -/
def H1 : Prop :=
  ∀ (W : Type) [Fintype W] [Nonempty W] (G : SimpleGraph W) [DecidableRel G.Adj] (k : ℕ),
    2 ≤ k → (∀ v, (G.neighborSet v).ncard = 2 * k + 1) →
    Fintype.card W + 7 < 8 * k → HasLinearForestDecomposition G (k + 1)

/-- Larger order, without a partition into Hamilton cycles and a perfect matching. -/
def H2 : Prop :=
  ∀ (W : Type) [Fintype W] [Nonempty W] (G : SimpleGraph W) [DecidableRel G.Adj] (k : ℕ),
    2 ≤ k → (∀ v, (G.neighborSet v).ncard = 2 * k + 1) →
    8 * k ≤ Fintype.card W + 7 →
    (¬ ∃ (D : Fin k → SimpleGraph W) (μ : W → W),
      (∀ i, (D i).Connected ∧ (∀ v, ((D i).neighborSet v).ncard = 2) ∧ D i ≤ G) ∧
      Function.Involutive μ ∧ (∀ v, μ v ≠ v) ∧
      (∀ u v, G.Adj u v ↔
        (μ u = v ∧ ∀ i, ¬ (D i).Adj u v) ∨ (μ u ≠ v ∧ ∃! i, (D i).Adj u v))) →
    HasLinearForestDecomposition G (k + 1)

theorem main : H1 → H2 →
    OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H2_R1.H1 := by
  classical
  intro hSmall hResidual W _ _ G _ k hk hreg
  by_cases hsize : 8 * k ≤ Fintype.card W + 7
  · by_cases h : ∃ (D : Fin k → SimpleGraph W) (μ : W → W),
      (∀ i, (D i).Connected ∧ (∀ v, ((D i).neighborSet v).ncard = 2) ∧ D i ≤ G) ∧
      Function.Involutive μ ∧ (∀ v, μ v ≠ v) ∧
      (∀ u v, G.Adj u v ↔
        (μ u = v ∧ ∀ i, ¬ (D i).Adj u v) ∨ (μ u ≠ v ∧ ∃! i, (D i).Adj u v))
    · obtain ⟨D, μ, hD, hinv, hfix, hcover⟩ := h
      exact decomp_of_paired_spanning_cycles G hsize D hD μ hinv hfix hcover
    · exact hResidual W G k hk hreg hsize h
  · exact hSmall W G k hk hreg (Nat.lt_of_not_ge hsize)

end OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H2_R1_H1_R1

