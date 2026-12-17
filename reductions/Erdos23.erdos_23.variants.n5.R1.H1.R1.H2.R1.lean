import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H1_R1

-- Reduction Erdos23.erdos_23.variants.n5.R1.H1.R1.H2.R1 of step Erdos23.erdos_23.variants.n5.R1.H1.R1.H2
-- Credit: @EN1AK

/-!
# A two-deletion reduction to the sparse order-23 catalogue

For a 25-vertex graph with at most 92 edges, delete a minimum-degree vertex and
then a minimum-degree vertex of the remainder.  The two extension costs have
integer parts summing to at most six.  It therefore suffices to know that every
23-vertex graph with at most 99 edges has a cut with at most 19 monochromatic
edges.  These are precisely the proper subgraphs of the six exceptional graphs
in Brendan McKay's `minbip23_20x.g6`; the six exceptional graphs themselves have
100--105 edges.  We split the finite catalogue at 87 edges.  Ordered edge sums
are used so that 38 ordered monochromatic edges mean 19 undirected edges.

Sources: Brendan McKay, *Extremal graphs for bipartization of triangle-free
graphs*, `minbip23_20x.g6`, https://users.cecs.anu.edu.au/~bdm/data/graphs.html ;
OEIS A389646.  The deletion and extension bookkeeping reuses the checked
lemmas from `Erdos23.erdos_23.variants.n5.R2`.
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1

open Finset SimpleGraph
open scoped Classical
/-- Deleting a vertex from an ordered weighted edge sum. -/
lemma erase_total {V : Type*} [DecidableEq V] (W : Finset V) {x : V} (hx : x ∈ W)
    (w : V → V → ℕ) (sym : ∀ i j, w i j = w j i) (diag : w x x = 0) :
    (∑ i ∈ W, ∑ j ∈ W, w i j) =
      (∑ i ∈ W.erase x, ∑ j ∈ W.erase x, w i j) +
        2 * (∑ j ∈ W.erase x, w x j) := by
  let T := W.erase x
  have nx : x ∉ T := notMem_erase _ _
  have eqW : insert x T = W := insert_erase hx
  change (∑ i ∈ W, ∑ j ∈ W, w i j) = (∑ i ∈ T, ∑ j ∈ T, w i j) + 2 * ∑ j ∈ T, w x j
  conv_lhs => rw [← eqW]
  simp only [sum_insert nx, diag, zero_add, sum_add_distrib]
  have swap : (∑ i ∈ T, w i x) = ∑ i ∈ T, w x i := sum_congr rfl (fun i _ => sym i x)
  omega

/-- A vertex minimizing its row sum in a nonempty vertex set. -/
lemma choose_low {V : Type*} [DecidableEq V] (W : Finset V) (hW : W.Nonempty)
    (w : V → V → ℕ) (diag : ∀ x, w x x = 0) :
    ∃ x ∈ W, W.card * (∑ j ∈ W.erase x, w x j) ≤ ∑ i ∈ W, ∑ j ∈ W, w i j := by
  classical
  let d (i : V) := ∑ j ∈ W, w i j
  obtain ⟨x, hx, low⟩ := W.exists_min_image d hW
  refine ⟨x, hx, ?_⟩
  have dr := sum_erase_add W (w x) hx
  rw [diag, add_zero] at dr
  rw [dr]
  change W.card * d x ≤ ∑ i ∈ W, d i
  simpa using sum_le_sum (s := W) (f := fun _ => d x) low

/-- Greedily add a vertex to a two-coloring on the cheaper side. -/
lemma extend_color {V : Type*} [DecidableEq V] (W : Finset V) {x : V} (hx : x ∈ W)
    (w : V → V → ℕ) (sym : ∀ i j, w i j = w j i) (diag : ∀ i, w i i = 0)
    (c : V → Bool) :
    ∃ f : V → Bool, (∑ i ∈ W, ∑ j ∈ W, if f i = f j then w i j else 0) ≤
      (∑ i ∈ W.erase x, ∑ j ∈ W.erase x, if c i = c j then w i j else 0) +
        2 * ((∑ j ∈ W.erase x, w x j) / 2) := by
  classical
  let T := W.erase x
  let count (b : Bool) := ∑ j ∈ T, if b = c j then w x j else 0
  have partition : count false + count true = ∑ j ∈ T, w x j := by
    dsimp [count]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    cases c j <;> simp
  have pick : ∃ b : Bool, count b ≤ (∑ j ∈ T, w x j) / 2 := by
    by_cases b : count false ≤ count true
    · exact ⟨false, by omega⟩
    · exact ⟨true, by omega⟩
  obtain ⟨b, hb⟩ := pick
  let f i := if i = x then b else c i
  let cost (i j : V) := if f i = f j then w i j else 0
  have sy (i j : V) : cost i j = cost j i := by
    by_cases e : f i = f j
    · simp [cost, e, sym i j]
    · simp [cost, e, Ne.symm e]
  have eq := erase_total W hx cost sy (by simp [cost, diag])
  have agree (i : V) (h : i ∈ T) : f i = c i := if_neg (mem_erase.mp h).1
  have row : (∑ j ∈ T, cost x j) = count b := by
    apply sum_congr rfl
    intro j hj
    simp [cost, agree _ hj, f]
  have sub : (∑ i ∈ T, ∑ j ∈ T, cost i j) =
      ∑ i ∈ T, ∑ j ∈ T, if c i = c j then w i j else 0 := by
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    simp [cost, agree _ hi, agree _ hj]
  refine ⟨f, ?_⟩
  change (∑ i ∈ W, ∑ j ∈ W, cost i j) ≤
    (∑ i ∈ T, ∑ j ∈ T, if c i = c j then w i j else 0) +
      2 * ((∑ j ∈ T, w x j) / 2)
  change (∑ i ∈ W, ∑ j ∈ W, cost i j) =
    (∑ i ∈ T, ∑ j ∈ T, cost i j) + 2 * ∑ j ∈ T, cost x j at eq
  rw [eq, sub, row]
  omega

/-- The ordered adjacency sum is twice the number of undirected edges. -/
lemma edge_sum {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ i, ∑ j, if G.Adj i j then 1 else 0) = 2 * G.edgeFinset.card := by
  classical
  rw [← G.sum_degrees_eq_twice_card_edges]
  apply sum_congr rfl
  intro i _
  simp [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, Finset.sum_boole]

/-- The order-23 catalogue in the range at most 87 edges. -/
def H1 : Prop := ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj], G.CliqueFree 3 →
  ∀ U : Finset (Fin 25), U.card = 23 →
    (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then (1 : ℕ) else 0) ≤ 174 →
    ∃ c : Fin 25 → Bool,
      (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v ∧ c u = c v then (1 : ℕ) else 0) ≤ 38

/-- The order-23 catalogue in the complementary range from 88 through 99 edges. -/
def H2 : Prop := ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj], G.CliqueFree 3 →
  ∀ U : Finset (Fin 25), U.card = 23 →
    174 < (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then (1 : ℕ) else 0) →
    (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then (1 : ℕ) else 0) ≤ 198 →
    ∃ c : Fin 25 → Bool,
      (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v ∧ c u = c v then (1 : ℕ) else 0) ≤ 38

/-- Convert an ordered monochromatic-edge bound to the edge-finset formulation. -/
lemma color_cut (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (f : Fin 25 → Bool)
    (small : (∑ i, ∑ j, if G.Adj i j ∧ f i = f j then (1 : ℕ) else 0) ≤ 50) :
    ∃ S : Finset (Fin 25),
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
        (x ∈ S ↔ y ∈ S))).card ≤ 25 := by
  classical
  let S := univ.filter (fun i => f i = true)
  let M : SimpleGraph (Fin 25) := {
    Adj := fun i j => G.Adj i j ∧ f i = f j
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
    loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩ }
  have count : (∑ i, ∑ j, if G.Adj i j ∧ f i = f j then (1 : ℕ) else 0) =
      2 * M.edgeFinset.card := edge_sum M
  have eq : G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
      (x ∈ S ↔ y ∈ S)) = M.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | h i j =>
      rw [mem_filter, OMA.R_Erdos23_erdos_23_variants_n5_R1.same_mk,
        mem_edgeFinset, mem_edgeFinset]
      change (_ ∧ _) ↔ G.Adj i j ∧ f i = f j
      cases a : f i <;> cases b : f j <;> simp [S, a, b]
  exact ⟨S, eq ▸ (by omega : M.edgeFinset.card ≤ 25)⟩

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1.H2 := by
  intro low high G inst triangleFree maximal common lower upper degrees neighborhoods edges unlabelled
  classical
  let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
  let cost (W : Finset (Fin 25)) := ∑ i ∈ W, ∑ j ∈ W, w i j
  let mono (W : Finset (Fin 25)) (c : Fin 25 → Bool) :=
    ∑ i ∈ W, ∑ j ∈ W, if c i = c j then w i j else 0
  have sym (i j : Fin 25) : w i j = w j i := by simp only [w, G.adj_comm i j]
  have diag (i : Fin 25) : w i i = 0 := by simp [w]
  have express (W : Finset (Fin 25)) (c : Fin 25 → Bool) :
      mono W c = ∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then 1 else 0 := by
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases h : c i = c j <;> simp [h, w]
  have catalogue (U : Finset (Fin 25)) (hU : U.card = 23) (hcost : cost U ≤ 198) :
      ∃ c : Fin 25 → Bool, mono U c ≤ 38 := by
    by_cases h : cost U ≤ 174
    · obtain ⟨c, hc⟩ := low G triangleFree U hU (by simpa only [cost, w] using h)
      exact ⟨c, (express U c).le.trans hc⟩
    · obtain ⟨c, hc⟩ := high G triangleFree U hU
        (by simp only [cost, w] at h ⊢; omega) (by simpa only [cost, w] using hcost)
      exact ⟨c, (express U c).le.trans hc⟩
  let W : Finset (Fin 25) := univ
  have cw : W.card = 25 := by simp [W]
  have sparse : cost W ≤ 198 := by
    change (∑ i, ∑ j, if G.Adj i j then 1 else 0) ≤ 198
    rw [edge_sum]
    omega
  obtain ⟨x, hx, dx⟩ := choose_low W (card_pos.mp (by omega)) w diag
  let T := W.erase x
  let d := ∑ j ∈ T, w x j
  change W.card * d ≤ cost W at dx
  have ct : T.card = 24 := by dsimp [T]; rw [card_erase_of_mem hx, cw]
  have ex : cost W = cost T + 2 * d :=
    erase_total W hx w sym (diag x)
  obtain ⟨y, hy, dy⟩ := choose_low T (card_pos.mp (by omega)) w diag
  let U := T.erase y
  let e := ∑ j ∈ U, w y j
  change T.card * e ≤ cost T at dy
  have cu : U.card = 23 := by dsimp [U]; rw [card_erase_of_mem hy, ct]
  have ey : cost T = cost U + 2 * e :=
    erase_total T hy w sym (diag y)
  rw [cw] at dx
  rw [ct] at dy
  obtain ⟨c, base⟩ := catalogue U cu (show cost U ≤ 198 by omega)
  obtain ⟨f, hf⟩ := extend_color T hy w sym diag c
  change mono T f ≤ mono U c + 2 * (e / 2) at hf
  obtain ⟨g, hg⟩ := extend_color W hx w sym diag f
  change mono W g ≤ mono T f + 2 * (d / 2) at hg
  have dg : d ≤ 7 := by omega
  have allowance : 2 * (e / 2) + 2 * (d / 2) ≤ 12 := by
    by_cases lo : d ≤ 3 <;> omega
  apply color_cut G g
  change (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ g i = g j then 1 else 0) ≤ 50
  rw [← express]
  omega

end OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1
