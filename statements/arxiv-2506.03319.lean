import Mathlib

/-!
# Many vertices with at most one key neighbour make token jumping trivially solvable

Source: https://arxiv.org/abs/2506.03319 (Nicolas Bousquet, Daniel W. Cranston, A Linear Kernel for
Independent Set Reconfiguration in Planar Graphs, Lemma 6 (label clm:C1), first statement)

> If |C_1| ≥ χ_up(G) k, then ISR-TJ(G, I_s, I_t) is a yes-instance.

Setting of the paper (Section 2.1): I_s and I_t are independent sets of G, each of size k;
X := I_s ∪ I_t is the set of key vertices; for Y ⊆ X the X-projection class is
C_Y := { v ∈ V(G) \ X : N(v) ∩ X = Y }, and C_1 is the union of the classes C_Y with |Y| ≤ 1.
χ_up(G) is any number such that G admits a proper χ_up(G)-colouring (an upper bound for χ(G) for
which a colouring can be computed). ISR-TJ(G, I_s, I_t) is a yes-instance when there is a sequence
of token jumps (remove the token from a vertex v and put it on another vertex w) transforming I_s
into I_t such that every intermediate arrangement is again an independent set.

What is stated: the first statement of Lemma 6, for every finite simple graph G. The paper states
the lemma under its standing assumption that G is K_{3,r}-minor-free, which is not used by this
statement (it is used only for the second statement, via Kostochka-Prince); dropping it makes the
statement more general. The second statement is not stated here.

Conventions:
* G : `SimpleGraph V` on a finite type V; independent sets are Finsets whose coercion is
  `SimpleGraph.IsIndepSet`; χ_up(G) is a natural number c with `G.Colorable c`.
* N(v) ∩ X is `X.filter (G.Adj v)`; `projClass G X Y` is C_Y and `C1 G X` is C_1.
* A token jump `tjStep G S T`: S and T are independent and T = (S \ {v}) ∪ {w} with v ∈ S, w ∉ S.
  A yes-instance means `Relation.ReflTransGen (tjStep G) I_s I_t` (a finite, possibly empty,
  sequence of token jumps from I_s to I_t).
-/

namespace OMA.S_arxiv_2506_03319

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The `X`-projection class `C_Y`: vertices outside `X` whose neighbourhood in `X` is exactly `Y`. -/
def projClass (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) : Finset V :=
  Finset.univ.filter (fun v => v ∉ X ∧ X.filter (G.Adj v) = Y)

/-- `C_1`: the union of the projection classes `C_Y` with `|Y| ≤ 1`. -/
def C1 (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : Finset V :=
  (X.powerset.filter (fun Y => Y.card ≤ 1)).biUnion (projClass G X)

/-- A token-jumping step between independent sets: one token moves from `v ∈ S` to `w ∉ S`. -/
def tjStep (G : SimpleGraph V) (S T : Finset V) : Prop :=
  G.IsIndepSet (S : Set V) ∧ G.IsIndepSet (T : Set V) ∧
    ∃ v ∈ S, ∃ w ∉ S, T = insert w (S.erase v)

theorem main : ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (Is It : Finset V) (k c : ℕ),
    G.IsIndepSet (Is : Set V) → G.IsIndepSet (It : Set V) → Is.card = k → It.card = k →
    G.Colorable c → c * k ≤ (C1 G (Is ∪ It)).card →
    Relation.ReflTransGen (tjStep G) Is It := by
  sorry

end OMA.S_arxiv_2506_03319
