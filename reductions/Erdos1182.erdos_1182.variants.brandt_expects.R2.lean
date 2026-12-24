import FormalConjectures.ErdosProblems.«1182»

-- Reduction Erdos1182.erdos_1182.variants.brandt_expects.R2 of Erdős Problem 1182 — brandt expects
-- Credit: @felixboenkost-droid

/-!
Separate the two ranges admitting different embedding methods from the
remaining host range. The small-degree case uses a minimal induced obstruction
and a bounded-load injection. At the upper endpoint a maximum independent
set provides a large clique in the complement. Neither endpoint needs a
homomorphism assumption. The middle statement deliberately excludes both
endpoints, including equality.

The upper-bound witness is known independently of this split. It is the
conclusion of BrandtUpper.graph_exists in the proof of the earlier R1.H2.
The current file only uses that statement as a hypothesis.
Source: https://github.com/lefttosolve2/open-math-agents/blob/ded7a06e93db61f5dccbea68e11fdf339507c4d8/proofs/Erdos1182.erdos_1182.variants.brandt_expects.R1.H2.lean#L506
-/

open Filter SimpleGraph
open scoped Classical
namespace BrandtRamsey
open SimpleGraph

/-- An edge-constant labeling is constant along every walk. -/
theorem along_walk {V T : Type*} {G : SimpleGraph V} (f : V → T)
    (hf : ∀ a b, G.Adj a b → f a = f b) {u v : V} (p : G.Walk u v) : f u = f v := by
  induction p with
  | nil => rfl
  | cons adj _ ih => exact (hf _ _ adj).trans ih

/-- Split b ≤ 2(n−1) vertices into two parts of size at most n−1. An
embedding into the complement must lie in just one part by connectivity. -/
theorem bipartite_obstruction {n b : ℕ} (G : SimpleGraph (Fin n)) (hn : 0 < n)
    (conn : G.Connected) (hb : b < 2*n-1) :
    ∃ C : SimpleGraph (Fin b), C.CliqueFree 3 ∧ ¬ G.IsContained Cᶜ := by
  let side (x : Fin b) : Fin 2 := if x.val < n-1 then 0 else 1
  let C : SimpleGraph (Fin b) :=
    { Adj := fun x y => side x ≠ side y
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h rfl⟩ }
  have two : C.Colorable 2 := ⟨Coloring.mk side fun {_ _} adj => adj⟩
  refine ⟨C, two.cliqueFree (by decide), ?_⟩
  intro h
  obtain ⟨f, copy⟩ := isContained_iff_exists_le_comap.mp h
  have const (x y : Fin n) (adj : G.Adj x y) : side (f x) = side (f y) := by
    have blue : Cᶜ.Adj (f x) (f y) := copy adj
    rw [compl_adj] at blue
    exact Classical.byContradiction fun ne => blue.2 ne
  have same (x y : Fin n) : side (f x) = side (f y) := by
    obtain ⟨p⟩ := conn x y
    exact along_walk (fun a => side (f a)) const p
  let pos (v : Fin b) : Fin (n-1) :=
    ⟨if v.val < n-1 then v.val else v.val - (n-1), by split <;> omega⟩
  have inj : Function.Injective (fun x => pos (f x)) := by
    intro x y heq
    have hpos := congrArg Fin.val heq
    have hs := same x y
    apply f.injective
    apply Fin.ext
    dsimp only [pos] at hpos
    unfold side at hs
    split_ifs at hs hpos <;> omega
  have size := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin, Fintype.card_fin] at size
  omega

/-- The upper-bound hypothesis makes the defining set nonempty, including
the one-vertex case. The bipartite obstruction excludes all smaller orders. -/
theorem good_of_triangle_free {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 0 < n)
    (conn : G.Connected)
    (upper : ∀ C : SimpleGraph (Fin (2*n-1)), C.CliqueFree 3 → G.IsContained Cᶜ) :
    Erdos1182.IsTriangleGood G := by
  let S := {b : ℕ | ∀ C : SimpleGraph (Fin b),
    (⊤ : SimpleGraph (Fin 3)).IsContained C ∨ G.IsContained Cᶜ}
  have top : 2*n-1 ∈ S := by
    intro C
    by_cases h : C.CliqueFree 3
    · exact .inr (upper C h)
    exact .inl ((not_cliqueFree_iff_top_isContained 3).mp h)
  change sInf S = 2*n-1
  refine le_antisymm (Nat.sInf_le top) (le_of_not_gt ?_)
  intro low
  obtain ⟨C, free, missing⟩ := bipartite_obstruction G hn conn low
  have first : sInf S ∈ S := Nat.sInf_mem ⟨_, top⟩
  rcases first C with tri | embed
  · exact tri.not_cliqueFree free
  · exact missing embed

end BrandtRamsey

namespace OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R2

/-- Sparse host. The full finite assertion is used, not just its eventual form. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ G : SimpleGraph (Fin n), G.Connected → G.edgeSet.ncard ≤ 2*n+1 →
    ∀ C : SimpleGraph (Fin (2*n-1)), C.CliqueFree 3 → 145*C.maxDegree ≤ n →
      G.IsContained Cᶜ

/-- Large independent set in the host. This part does not require connectedness. -/
def H2 : Prop :=
  ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), G.edgeSet.ncard ≤ 2*n+1 →
    ∀ C : SimpleGraph (Fin (2*n-1)), C.CliqueFree 3 → 49*n ≤ 50*C.indepNum →
      G.IsContained Cᶜ

/-- Only the simultaneous failure of the two preceding inequalities remains. -/
def H3 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), G.Connected → G.edgeSet.ncard ≤ 2*n+1 →
    ∀ C : SimpleGraph (Fin (2*n-1)), C.CliqueFree 3 →
      n < 145*C.maxDegree → 50*C.indepNum < 49*n → G.IsContained Cᶜ

/-- The previously established upper-bound witness. See the source above. -/
def H4 : Prop :=
  ∀ n : ℕ, 200000000 ≤ n → ∃ G : SimpleGraph (Fin n),
    G.Connected ∧ G.edgeSet.ncard ≤ 6*n ∧ ¬ Erdos1182.IsTriangleGood G

theorem main : H1 → H2 → H3 → H4 →
    type_of% @Erdos1182.erdos_1182.variants.brandt_expects := by
  intro sparse dense middle witness
  filter_upwards [middle, eventually_ge_atTop 200000000] with n restricted hn
  constructor
  · apply Nat.lt_of_succ_le
    apply Erdos1182.le_F
    · rw [Nat.choose_two_right]
      have h := Nat.mul_le_mul_left n (by omega : 5 ≤ n-1)
      omega
    intro G conn edges
    apply BrandtRamsey.good_of_triangle_free G (by omega) conn
    intro C free
    by_cases small : 145*C.maxDegree ≤ n
    · exact sparse n (by omega) G conn edges C free small
    by_cases large : 49*n ≤ 50*C.indepNum
    · exact dense n G edges C free large
    exact restricted G conn edges C free (lt_of_not_ge small) (lt_of_not_ge large)
  · obtain ⟨G, conn, edges, bad⟩ := witness n hn
    have cap : Erdos1182.F n ≤ 6*n-1 := by
      unfold Erdos1182.F
      apply csSup_le'
      rintro q ⟨_,good⟩
      by_contra! h
      exact bad (good G conn (edges.trans (by omega)))
    omega

end OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R2
