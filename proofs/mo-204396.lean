import OMAStatements.S_mo_204396

-- Adapted from the Apache-2.0 open batch PR #192098 by xor2k.

namespace OMA.P_mo_204396

open OMA.S_mo_204396

private def neighbors : Fin 10 → Finset (Fin 10) :=
  ![{1, 7, 9}, {0, 5, 7, 9}, {3, 8, 9}, {2, 6, 7, 8, 9}, {5, 6, 7, 8, 9},
    {1, 4, 7}, {3, 4, 8}, {0, 1, 3, 4, 5}, {2, 3, 4, 6}, {0, 1, 2, 3, 4}]

private def graph : SimpleGraph (Fin 10) where
  Adj a b := b ∈ neighbors a
  symm := ⟨show ∀ a b, b ∈ neighbors a → a ∈ neighbors b by decide⟩
  loopless := ⟨show ∀ a, a ∉ neighbors a by decide⟩

private instance : DecidableRel graph.Adj := fun a b =>
  inferInstanceAs (Decidable (b ∈ neighbors a))

/-- A set inducing a long hole has degree two at each of its vertices. -/
private lemma noHoleOfDegrees {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (test : ∀ s : Finset (Fin n), 5 ≤ s.card → ∃ v ∈ s, (s.filter (G.Adj v)).card ≠ 2) :
    ¬ HasLongHole G := by
  rintro ⟨s, hs, -, hd⟩
  obtain ⟨v, hv, h⟩ := test s hs
  apply h
  rw [← Set.ncard_coe_finset, Finset.coe_filter]
  exact hd v hv

private lemma graph_noHole : ¬ HasLongHole graph := by
  apply noHoleOfDegrees
  decide +kernel

private lemma graph_compl_noHole : ¬ HasLongHole graphᶜ := by
  apply noHoleOfDegrees
  decide +kernel

private lemma graph_matching : MatchingAtMostTwo graph := by
  have test : ∀ a b, graph.Adj a b → ∀ c d, graph.Adj c d → Apart graph a b c d →
      ∀ p q, graph.Adj p q → ¬ (Apart graph a b p q ∧ Apart graph c d p q) := by
    unfold Apart
    decide +kernel
  rintro a b c d p q ⟨hab, hcd, hcross⟩ ⟨⟨-, hpq, hcross₁⟩, ⟨-, -, hcross₂⟩⟩
  exact test a b hab c d hcd hcross p q hpq ⟨hcross₁, hcross₂⟩

/-- An induced path of length at least three cannot visit a common neighbor
of its endpoints, so a cut whose crossing edges all meet common neighbors
separates the endpoints of any such path. -/
private lemma coPairOfCut {V : Type} (G : SimpleGraph V) (a b : V)
    (hab : G.Adj a b) (side : V → Bool) (ha : side a = false) (hb : side b = true)
    (cut : ∀ x y, (Gᶜ).Adj x y → side x ≠ side y →
      ((Gᶜ).Adj a x ∧ (Gᶜ).Adj b x) ∨ ((Gᶜ).Adj a y ∧ (Gᶜ).Adj b y)) :
    CoPair G a b := by
  refine ⟨hab, ?_⟩
  rintro ⟨m, p, hm, hpa, hpb, hpath⟩
  have nocommon (i : Fin (m + 1)) : ¬ ((Gᶜ).Adj a (p i) ∧ (Gᶜ).Adj b (p i)) := by
    rintro ⟨h₁, h₂⟩
    rw [← hpa] at h₁
    rw [← hpb] at h₂
    have hi := (hpath 0 i).mp h₁
    have hj := (hpath (Fin.last m) i).mp h₂
    simp only [Fin.val_zero, Fin.val_last] at hi hj
    omega
  have heq : ∀ i : Fin (m + 1), side (p i) = false := by
    intro i
    induction i using Fin.induction with
    | zero => rw [hpa, ha]
    | succ i ih =>
      rw [← ih]
      by_contra hne
      have hadj : (Gᶜ).Adj (p i.castSucc) (p i.succ) := (hpath _ _).mpr (Or.inl rfl)
      exact (cut _ _ hadj (Ne.symm hne)).elim (nocommon _) (nocommon _)
  have := heq (Fin.last m)
  rw [hpb, hb] at this
  contradiction

private lemma graph_coPair₁ : CoPair graph 0 1 := by
  apply coPairOfCut graph 0 1 (by decide)
    (fun v => decide (v ∉ ({0, 5, 7, 9} : Finset (Fin 10))))
  all_goals decide

private lemma graph_coPair₂ : CoPair graph 2 3 := by
  apply coPairOfCut graph 2 3 (by decide)
    (fun v => decide (v ∉ ({2, 6, 7, 8, 9} : Finset (Fin 10))))
  all_goals decide

private lemma graph_pair : InducedPair graph 0 1 2 3 := by
  unfold InducedPair Apart
  decide

/-- An induced pair in the original graph has its two edges in opposite parts
of any co-chordal decomposition. -/
private lemma opposite {V : Type} {G X Y : SimpleGraph V} (hX : X ≤ G)
    (cover : ∀ u v, G.Adj u v → X.Adj u v ∨ Y.Adj u v) (hc : CoChordal X)
    {a b c d : V} (hab : X.Adj a b) (pair : InducedPair G a b c d) : Y.Adj c d := by
  rcases pair with ⟨-, hcd, hne₁, hne₂, hne₃, hne₄, hn₁, hn₂, hn₃, hn₄⟩
  rcases cover c d hcd with h | h
  · exact (hc.2 a b c d ⟨hab, h, hne₁, hne₂, hne₃, hne₄,
      fun h => hn₁ (hX h), fun h => hn₂ (hX h),
      fun h => hn₃ (hX h), fun h => hn₄ (hX h)⟩).elim
  · exact h

/-- The sole cross edge between two disjoint edges of a part must belong
to that part to prevent an induced pair. -/
private lemma onlyCross {V : Type} {G X : SimpleGraph V} (hX : X ≤ G) (hc : CoChordal X)
    {a b c d : V} (hab : X.Adj a b) (hcd : X.Adj c d)
    (distinct : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d)
    (hn₁ : ¬ G.Adj a c) (hn₂ : ¬ G.Adj a d) (hn₃ : ¬ G.Adj b d) : X.Adj b c := by
  by_contra hn
  obtain ⟨hac, had, hbc, hbd⟩ := distinct
  exact hc.2 a b c d ⟨hab, hcd, hac, had, hbc, hbd,
    fun h => hn₁ (hX h), fun h => hn₂ (hX h), hn, fun h => hn₃ (hX h)⟩

/-- Once the part containing the edge between 0 and 1 is named, the edge
between 4 and 9 is forced into both parts. -/
private lemma sharedEdge (H K : SimpleGraph (Fin 10)) (hunion : H ⊔ K = graph)
    (hH : CoChordal H) (hK : CoChordal K) (h01 : H.Adj 0 1) :
    H.Adj 9 4 ∧ K.Adj 9 4 := by
  have hsub : H ≤ graph := hunion ▸ le_sup_left
  have ksub : K ≤ graph := hunion ▸ le_sup_right
  have cover (u v) (h : graph.Adj u v) : H.Adj u v ∨ K.Adj u v :=
    (SimpleGraph.sup_adj H K u v).mp (hunion.symm ▸ h)
  have forceH {a b c d} := opposite ksub (fun u v h => (cover u v h).symm) hK
    (a := a) (b := b) (c := c) (d := d)
  have forceK {a b c d} := opposite hsub cover hH (a := a) (b := b) (c := c) (d := d)
  have k23 : K.Adj 2 3 := forceK h01 graph_pair
  have k28 : K.Adj 2 8 := forceK h01 (by unfold InducedPair Apart; decide)
  have k46 : K.Adj 4 6 := forceK h01 (by unfold InducedPair Apart; decide)
  have k68 : K.Adj 6 8 := forceK h01 (by unfold InducedPair Apart; decide)
  have h09 : H.Adj 0 9 := forceH k68 (by unfold InducedPair Apart; decide)
  have h45 : H.Adj 4 5 := forceH k23 (by unfold InducedPair Apart; decide)
  have h57 : H.Adj 5 7 := forceH k28 (by unfold InducedPair Apart; decide)
  have k29 : K.Adj 2 9 := forceK h57 (by unfold InducedPair Apart; decide)
  have h94 : H.Adj 9 4 := onlyCross hsub hH h09 h45 (by decide)
    (by decide) (by decide) (by decide)
  have k94 : K.Adj 9 4 := onlyCross ksub hK k29 k46 (by decide)
    (by decide) (by decide) (by decide)
  exact ⟨h94, k94⟩

private lemma graph_noPartition (H K : SimpleGraph (Fin 10)) (hunion : H ⊔ K = graph)
    (hH : CoChordal H) (hK : CoChordal K) (hdisj : Disjoint H K) : False := by
  have h : (H ⊔ K).Adj 0 1 := hunion.symm ▸ graph_pair.1
  rcases (SimpleGraph.sup_adj H K 0 1).mp h with h01 | k01
  · obtain ⟨h94, k94⟩ := sharedEdge H K hunion hH hK h01
    exact SimpleGraph.disjoint_left.mp hdisj 9 4 h94 k94
  · obtain ⟨k94, h94⟩ := sharedEdge K H ((sup_comm K H).trans hunion) hK hH k01
    exact SimpleGraph.disjoint_left.mp hdisj 9 4 h94 k94

end OMA.P_mo_204396

open OMA.P_mo_204396

/-- A ten-vertex weakly chordal graph with induced matching number two has
no edge-disjoint decomposition into two co-chordal graphs. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_204396.main) := by
  intro proposed
  obtain ⟨H, K, hunion, hH, hK, -, -, hdisj, -⟩ :=
    proposed (Fin 10) graph 0 1 2 3 graph_noHole graph_compl_noHole graph_matching
      graph_pair graph_coPair₁ graph_coPair₂
  exact graph_noPartition H K hunion hH hK hdisj
