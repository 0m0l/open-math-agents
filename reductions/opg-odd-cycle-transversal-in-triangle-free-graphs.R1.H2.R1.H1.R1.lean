import OMAReductions.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1_H2_R1
import Mathlib

/-!
For a proper three-colouring, fix two classes on opposite sides of a cut.
Each vertex in the third class can choose its cheaper side independently.
Averaging the three choices gives six times the deletion cost at most twice
the edge count minus the total neighbour-count imbalance. The published sparse
density theorem and the remaining three-colourable and higher-chromatic cases
then give the assigned step.
-/

-- Credit: @ordinarybob. The sparse threshold was identified by @TheBeems (team note).
namespace OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1_H2_R1_H1_R1

open Finset SimpleGraph

/-- Part of the sparse theorem of Balogh, Clemen and Lidický, arXiv:2103.14179,
Theorem 1.2(c), outside the elementary three-colour case below. Use uniform
blow-ups with one isolated vertex to include equality at the density endpoint. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    (G.edgeSet.ncard : ℝ) ≤ 1243*(Fintype.card V : ℝ)^2/10000 →
    (¬ G.Colorable 3 ∨ 3*(Fintype.card V : ℝ)^2/25 < (G.edgeSet.ncard : ℝ)) →
    ∃ S : Finset (Sym2 V), (S.card : ℝ) ≤ (Fintype.card V : ℝ)^2/25 ∧
      ∀ (v : V) (w : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
        w.IsCycle → Even w.length

/-- In the remaining three-colourable case every proper colouring must have
small total imbalance between each vertex's two available neighbour colours. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.CliqueFree 3 →
    1243*(Fintype.card V : ℝ)^2/10000 < (G.edgeSet.ncard : ℝ) →
    (G.edgeSet.ncard : ℝ) ≤ 13*(Fintype.card V : ℝ)^2/100 →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) → (I.card : ℝ) < 3*(Fintype.card V : ℝ)/5) →
    (∃ v : V, ((G.neighborSet v).ncard : ℝ) ≤ 2*(Fintype.card V : ℝ)/5) →
    (∀ v : V, (4*(Fintype.card V : ℝ)-2)/25 < ((G.neighborSet v).ncard : ℝ)) →
    G.Colorable 3 →
    (∀ C : G.Coloring (Fin 3), (∑ x : V, (Nat.dist
        ((G.neighborFinset x).filter fun y => C y = C x+1).card
        ((G.neighborFinset x).filter fun y => C y ≠ C x+1).card : ℝ))
      < 2*(G.edgeSet.ncard : ℝ)-6*(Fintype.card V : ℝ)^2/25) →
    ∃ S : Finset (Sym2 V), (S.card : ℝ) ≤ (Fintype.card V : ℝ)^2/25 ∧
      ∀ (v : V) (w : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
        w.IsCycle → Even w.length

/-- Higher-chromatic graphs above the published sparse threshold. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.CliqueFree 3 →
    1243*(Fintype.card V : ℝ)^2/10000 < (G.edgeSet.ncard : ℝ) →
    (G.edgeSet.ncard : ℝ) ≤ 13*(Fintype.card V : ℝ)^2/100 →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) → (I.card : ℝ) < 3*(Fintype.card V : ℝ)/5) →
    (∃ v : V, ((G.neighborSet v).ncard : ℝ) ≤ 2*(Fintype.card V : ℝ)/5) →
    (∀ v : V, (4*(Fintype.card V : ℝ)-2)/25 < ((G.neighborSet v).ncard : ℝ)) →
    ¬ G.Colorable 3 → ∃ S : Finset (Sym2 V), (S.card : ℝ) ≤ (Fintype.card V : ℝ)^2/25 ∧
      ∀ (v : V) (w : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
        w.IsCycle → Even w.length

lemma free_class_cut {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : G.Coloring (Fin 3)) (i : Fin 3) :
    ∃ S : Finset (Sym2 V), S.card ≤ ∑ x ∈ univ.filter (fun x => C x = i), min
        ((G.neighborFinset x).filter fun y => C y = C x+1).card
        ((G.neighborFinset x).filter fun y => C y ≠ C x+1).card
    ∧ ∀ (v : V) (w : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
      w.IsCycle → Even w.length := by
  classical
  let U := univ.filter fun x => C x = i
  let A (x : V) := (G.neighborFinset x).filter fun y => C y = i+1
  let B (x : V) := (G.neighborFinset x).filter fun y => C y ≠ i+1
  let bad (x : V) := if (A x).card ≤ (B x).card then A x else B x
  let edges (x : V) := (bad x).image fun y => s(x,y)
  let S := U.biUnion edges
  let f (x : V) : Bool := if C x = i then decide ((A x).card ≤ (B x).card)
                           else decide (C x = i+1)
  refine ⟨S, ?_, ?_⟩
  · apply (card_biUnion_le (s := U) (t := edges)).trans
    apply sum_le_sum
    intro x hx
    have hxi : C x = i := (mem_filter.mp hx).2
    rw [hxi]
    change (edges x).card ≤ min (A x).card (B x).card
    apply card_image_le.trans
    by_cases h : (A x).card ≤ (B x).card
    · simp [bad,h]
    · simp [bad,h,min_eq_right (le_of_not_ge h)]
  · have include_bad (x y : V) (hxy : G.Adj x y) (hx : C x=i) (hy : C y≠i)
        (eq : f x=f y) : s(x,y) ∈ S := by
      apply mem_biUnion.mpr
      refine ⟨x, by simp [U,hx], mem_image.mpr ⟨y,?_,rfl⟩⟩
      by_cases h : (A x).card ≤ (B x).card
      · have hc : C y = i+1 := by simpa [f,hx,hy,h] using eq.symm
        simp [bad,h,A,hxy,hc]
      · have hc : C y ≠ i+1 := by simpa [f,hx,hy,h] using eq.symm
        simp [bad,h,B,hxy,hc]
    have hproper (x y : V) (h : (G.deleteEdges (S : Set (Sym2 V))).Adj x y) :
        f x ≠ f y := by
      obtain ⟨hxy,hkeep⟩ := (deleteEdges_adj.mp h)
      change s(x,y) ∉ S at hkeep
      have hcol : C x ≠ C y := C.map_rel' hxy
      intro eq
      by_cases hx : C x = i
      · exact hkeep (include_bad x y hxy hx (by grind) eq)
      by_cases hy : C y = i
      · have hmem := include_bad y x hxy.symm hy hx eq.symm
        exact hkeep (by simpa only [Sym2.eq_swap] using hmem)
      have he : decide (C x=i+1) = decide (C y=i+1) := by simpa [f,hx,hy] using eq
      exact hcol ((by decide : ∀ i j k : Fin 3, j≠i → k≠i →
        decide (j=i+1) = decide (k=i+1) → j=k) i (C x) (C y) hx hy he)
    have hc : (G.deleteEdges (S : Set (Sym2 V))).Colorable 2 := by
      refine ⟨⟨fun x => if f x then 0 else 1, ?_⟩⟩
      intro x y hxy
      have hh := hproper x y hxy
      cases hfx : f x <;> cases hfy : f y <;> simp_all
    exact fun v w _ => SimpleGraph.two_colorable_iff_forall_loop_even.mp hc v w

/-- Six times the deletion cost plus the total imbalance is at most twice the
edge count. Degrees and all cardinalities in this inequality are exact. -/
lemma three_colour_imbalance {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : G.Coloring (Fin 3)) :
    ∃ S : Finset (Sym2 V), 6*(S.card : ℝ) + (∑ x : V, (Nat.dist
        ((G.neighborFinset x).filter fun y => C y = C x+1).card
        ((G.neighborFinset x).filter fun y => C y ≠ C x+1).card : ℝ)) ≤ 2*(G.edgeSet.ncard : ℝ) ∧
      ∀ (v : V) (w : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
        w.IsCycle → Even w.length := by
  classical
  let A (x : V) := ((G.neighborFinset x).filter fun y => C y=C x+1).card
  let B (x : V) := ((G.neighborFinset x).filter fun y => C y≠C x+1).card
  let cost (x : V) := min (A x) (B x)
  let delta (x : V) := Nat.dist (A x) (B x)
  have split (x : V) : 2*cost x+delta x = G.degree x := by
    have h : A x + B x = G.degree x := by
      dsimp [A,B]
      rw [card_filter_add_card_filter_not, G.card_neighborFinset_eq_degree]
    dsimp [cost,delta]
    by_cases hle : A x ≤ B x
    · rw [min_eq_left hle,Nat.dist_eq_sub_of_le hle]; omega
    · have hge := le_of_not_ge hle
      rw [min_eq_right hge,Nat.dist_eq_sub_of_le_right hge]; omega
  let T (i : Fin 3) := ∑ x ∈ univ.filter (fun x => C x=i), cost x
  have partition : ∑ i, T i = ∑ x, cost x := by
    exact sum_fiberwise_of_maps_to (g := fun x => C x) (s := univ) (t := univ)
      (fun _ _ => mem_univ _) cost
  have total : 2*(∑ x, cost x)+(∑ x, delta x)=2*G.edgeFinset.card := by
    rw [mul_sum,← sum_add_distrib]
    simpa only [split] using G.sum_degrees_eq_twice_card_edges
  have parts : T 0 + T 1 + T 2 = ∑ x, cost x := by simpa [Fin.sum_univ_three] using partition
  obtain ⟨i,hi⟩ : ∃ i : Fin 3, 3*T i ≤ ∑ x, cost x := by
    by_contra! hn
    have h0 := hn 0; have h1 := hn 1; have h2 := hn 2
    omega
  obtain ⟨S,hS,hw⟩ := free_class_cut G C i
  change S.card ≤ T i at hS
  have hcount : 6*S.card+(∑ x, delta x) ≤ 2*G.edgeFinset.card := by omega
  have he : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← Set.ncard_coe_finset G.edgeFinset, coe_edgeFinset]
  refine ⟨S,?_,hw⟩
  rw [he]
  change 6*(S.card : ℝ)+(∑ x, (delta x : ℝ)) ≤ 2*(G.edgeFinset.card : ℝ)
  exact_mod_cast hcount

/-- Three colours alone settle the assigned bound up to 3n²/25 edges. -/
lemma three_colour_sparse {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Colorable 3) (hm : (G.edgeSet.ncard : ℝ) ≤ 3*(Fintype.card V : ℝ)^2/25) :
    ∃ S : Finset (Sym2 V), (S.card : ℝ) ≤ (Fintype.card V : ℝ)^2/25 ∧
      ∀ (v : V) (w : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
        w.IsCycle → Even w.length := by
  obtain ⟨C⟩ := hc
  obtain ⟨S,h,hw⟩ := three_colour_imbalance G C
  have hpos : 0 ≤ (∑ x : V, (Nat.dist
      ((G.neighborFinset x).filter fun y => C y=C x+1).card
      ((G.neighborFinset x).filter fun y => C y≠C x+1).card : ℝ)) := by positivity
  exact ⟨S,by linarith,hw⟩

theorem main : H1 → H2 → H3 → OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1_H2_R1.H1 := by
  intro sparse three higher V _ G cf _ upper hind hl hd
  classical
  by_cases low : (G.edgeSet.ncard : ℝ) ≤ 1243*(Fintype.card V : ℝ)^2/10000
  · by_cases c3 : G.Colorable 3
    · by_cases few : (G.edgeSet.ncard : ℝ) ≤ 3*(Fintype.card V : ℝ)^2/25
      · exact three_colour_sparse G c3 few
      · exact sparse V G cf low (Or.inr (lt_of_not_ge few))
    · exact sparse V G cf low (Or.inl c3)
  have high := lt_of_not_ge low
  by_cases col : G.Colorable 3
  · by_cases small : ∀ C : G.Coloring (Fin 3), (∑ x : V, (Nat.dist
        ((G.neighborFinset x).filter fun y => C y = C x+1).card
        ((G.neighborFinset x).filter fun y => C y ≠ C x+1).card : ℝ))
        < 2*(G.edgeSet.ncard : ℝ)-6*(Fintype.card V : ℝ)^2/25
    · exact three V G cf high upper hind hl hd col small
    push Not at small
    obtain ⟨C,hC⟩ := small
    obtain ⟨S,hS,hw⟩ := three_colour_imbalance G C
    exact ⟨S, by linarith, hw⟩
  · exact higher V G cf high upper hind hl hd col
end OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1_H2_R1_H1_R1
