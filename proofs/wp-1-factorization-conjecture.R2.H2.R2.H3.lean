import OMAReductions.R_wp_1_factorization_conjecture_R2_H2_R2
import Mathlib

-- Credit: @mjkang-estrella
/-!
Take a smallest counterexample inside the regular graph, among subgraphs
that still require too many colours. Removing its isolated vertices
gives a graph to which the two critical graph hypotheses apply. We use
the odd cut bound on the original graph, including complements of small
sets, to verify the required inequalities on this subgraph.

The Vizing argument used to ensure that the maximum degree has not
dropped is adapted from Juan Pablo Traverso Gianini's Lean proof,
https://github.com/jtraverso/vizing at 33b2de836095cf92bc1dec33b6f8787e4036bbc6,
LeanPool/Vizing/{Basic, Endpoints, Kempe, Fan, Step, Main}.lean.
These modules are combined and adapted here for Lean 4.33.1.
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

-- Credit: @jtraverso, LeanPool/Vizing/Basic.lean
section
section
/-!
# Partial edge colourings

Basic framework for Vizing's theorem: a *partial proper edge colouring* of a simple graph `G`
is a symmetric partial function on pairs of vertices, defined only on edges, such that two
distinct edges sharing a vertex never receive the same colour.
-/

open SimpleGraph Finset

namespace LeanPool.Vizing

variable {V : Type*} [DecidableEq V] {C : Type*}

/-- A partial proper edge colouring of `G` with colours in `C`. -/
structure PEC (G : SimpleGraph V) (C : Type*) where
  /-- The colour of the edge `u v`, if it is coloured. -/
  col : V → V → Option C
  col_symm : ∀ u v, col u v = col v u
  col_adj : ∀ {u v γ}, col u v = some γ → G.Adj u v
  col_proper : ∀ {u v w γ}, col u v = some γ → col u w = some γ → v = w

namespace PEC

variable {G : SimpleGraph V}

/-- A colour is free at a vertex if no edge at that vertex carries it. -/
def IsFree (c : PEC G C) (v : V) (γ : C) : Prop := ∀ u, c.col v u ≠ some γ

/-- `c'` colours at least the edges that `c` colours. -/
def Extends (c c' : PEC G C) : Prop := ∀ u v, c.col u v ≠ none → c'.col u v ≠ none


lemma Extends.rfl' (c : PEC G C) : Extends c c := fun _ _ h => h


lemma Extends.trans {c₁ c₂ c₃ : PEC G C} (h₁ : Extends c₁ c₂) (h₂ : Extends c₂ c₃) :
    Extends c₁ c₃ := fun u v h => h₂ u v (h₁ u v h)


lemma col_self (c : PEC G C) (u : V) : c.col u u = none := by
  cases h : c.col u u with
  | none => rfl
  | some γ => exact absurd (c.col_adj h) (G.irrefl)


/-- At every vertex there is a free colour, provided there are more colours than the maximum
degree. -/
lemma exists_free [Fintype V] [Fintype C] [DecidableRel G.Adj] (c : PEC G C)
    (hcard : G.maxDegree < Fintype.card C)
    (v : V) : ∃ γ, c.IsFree v γ := by
  by_contra hcon
  push Not at hcon
  simp only [IsFree, not_forall, not_not] at hcon
  choose g hg using hcon
  have hginj : Set.InjOn g (univ : Finset C) := by
    intro γ₁ _ γ₂ _ h
    have : (some γ₁ : Option C) = some γ₂ := by rw [← hg γ₁, ← hg γ₂, h]
    exact Option.some_injective _ this
  have hmem : ∀ γ ∈ (univ : Finset C), g γ ∈ G.neighborFinset v := by
    intro γ _
    exact (mem_neighborFinset _ _ _).2 (c.col_adj (hg γ))
  have hcards := Finset.card_le_card_of_injOn g hmem hginj
  simp only [card_univ, card_neighborFinset_eq_degree] at hcards
  exact absurd (hcards.trans (G.degree_le_maxDegree v)) (by omega)

/-! ### Updating a single edge -/

/-- Change the colour of the edge `x y` (in both directions) to `o`. -/
def updFun (f : V → V → Option C) (x y : V) (o : Option C) : V → V → Option C :=
  fun u v => if (u = x ∧ v = y) ∨ (u = y ∧ v = x) then o else f u v

lemma updFun_of_ne {f : V → V → Option C} {x y u v : V} (o : Option C)
    (h : ¬((u = x ∧ v = y) ∨ (u = y ∧ v = x))) : updFun f x y o u v = f u v := if_neg h

@[simp] lemma updFun_left {f : V → V → Option C} {x y : V} (o : Option C) :
    updFun f x y o x y = o := if_pos (Or.inl ⟨rfl, rfl⟩)

@[simp] lemma updFun_right {f : V → V → Option C} {x y : V} (o : Option C) :
    updFun f x y o y x = o := if_pos (Or.inr ⟨rfl, rfl⟩)

/-- Colour the (possibly already coloured) edge `x y` with a colour free at both endpoints. -/
def setEdge (c : PEC G C) {x y : V} (γ : C) (hadj : G.Adj x y)
    (hx : c.IsFree x γ) (hy : c.IsFree y γ) : PEC G C where
  col := updFun c.col x y (some γ)
  col_symm := by
    intro u v
    unfold updFun
    by_cases h : (u = x ∧ v = y) ∨ (u = y ∧ v = x)
    · rw [if_pos h, if_pos (by tauto)]
    · rw [if_neg h, if_neg (by tauto)]
      exact c.col_symm u v
  col_adj := by
    intro u v δ h
    unfold updFun at h
    by_cases hc : (u = x ∧ v = y) ∨ (u = y ∧ v = x)
    · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
    · rw [if_neg hc] at h
      exact c.col_adj h
  col_proper := by
    have key : ∀ u v δ, updFun c.col x y (some γ) u v = some δ →
        ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) ∨ c.col u v = some δ := by
      intro u v δ h
      unfold updFun at h
      by_cases hc : (u = x ∧ v = y) ∨ (u = y ∧ v = x)
      · exact Or.inl hc
      · rw [if_neg hc] at h
        exact Or.inr h
    have hcol : ∀ u v δ, updFun c.col x y (some γ) u v = some δ →
        (((u = x ∧ v = y) ∨ (u = y ∧ v = x)) → δ = γ) := by
      intro u v δ h hc
      unfold updFun at h
      rw [if_pos hc] at h
      exact (Option.some_injective _ h).symm
    intro u v w δ h1 h2
    rcases key u v δ h1 with hc1 | hc1 <;> rcases key u w δ h2 with hc2 | hc2
    · rcases hc1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hc2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        subst_vars <;> rfl
    · have hd1 := hcol u v δ h1 hc1
      subst hd1
      rcases hc1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hc2 (hx w)
      · exact absurd hc2 (hy w)
    · have hd2 := hcol u w δ h2 hc2
      subst hd2
      rcases hc2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hc1 (hx v)
      · exact absurd hc1 (hy v)
    · exact c.col_proper hc1 hc2

@[simp] lemma setEdge_col (c : PEC G C) {x y : V} (γ : C) (hadj : G.Adj x y)
    (hx : c.IsFree x γ) (hy : c.IsFree y γ) :
    (c.setEdge γ hadj hx hy).col = updFun c.col x y (some γ) := rfl

lemma setEdge_col_of_ne_left (c : PEC G C) {x y : V} (γ : C) (hadj : G.Adj x y)
    (hx : c.IsFree x γ) (hy : c.IsFree y γ) {w : V} (hwx : w ≠ x) (hwy : w ≠ y) (u : V) :
    (c.setEdge γ hadj hx hy).col w u = c.col w u :=
  updFun_of_ne _ (by tauto)

lemma isFree_setEdge_of_ne (c : PEC G C) {x y : V} (γ : C) (hadj : G.Adj x y)
    (hx : c.IsFree x γ) (hy : c.IsFree y γ) {w : V} (hwx : w ≠ x) (hwy : w ≠ y) (δ : C) :
    (c.setEdge γ hadj hx hy).IsFree w δ ↔ c.IsFree w δ := by
  constructor <;> intro h u hu
  · exact h u (by rw [c.setEdge_col_of_ne_left γ hadj hx hy hwx hwy u]; exact hu)
  · rw [c.setEdge_col_of_ne_left γ hadj hx hy hwx hwy u] at hu
    exact h u hu

lemma extends_setEdge (c : PEC G C) {x y : V} (γ : C) (hadj : G.Adj x y)
    (hx : c.IsFree x γ) (hy : c.IsFree y γ) : Extends c (c.setEdge γ hadj hx hy) := by
  intro u v h
  simp only [setEdge_col, updFun]
  split
  · exact Option.some_ne_none _
  · exact h

end PEC

end LeanPool.Vizing
end
end

-- Credit: @jtraverso, LeanPool/Vizing/Endpoints.lean
section
open SimpleGraph Finset

namespace LeanPool.Vizing

variable {V : Type*} [Fintype V] [DecidableEq V]


/-- Degrees can only drop when passing to the induced graph on a connected component. -/
lemma degree_toSimpleGraph_le {H : SimpleGraph V} [DecidableRel H.Adj]
    (Cp : H.ConnectedComponent)
    [∀ z : ↥Cp, Fintype (Cp.toSimpleGraph.neighborSet z)] (z : ↥Cp) :
    Cp.toSimpleGraph.degree z ≤ H.degree z.1 := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn (fun t => t.1) ?_ ?_
  · intro t ht
    simp only [Finset.mem_coe, mem_neighborFinset] at ht ⊢
    exact ht
  · intro t _ s _ h
    exact Subtype.ext h


/-- In a graph of maximum degree at most `2`, no connected component contains three distinct
vertices of degree at most `1`. -/
theorem no_three_endpoints {H : SimpleGraph V} [DecidableRel H.Adj]
    (hdeg : ∀ z, H.degree z ≤ 2) {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : H.degree u ≤ 1) (hv : H.degree v ≤ 1) (hw : H.degree w ≤ 1)
    (h1 : H.Reachable u v) (h2 : H.Reachable u w) : False := by
  classical
  set Cp := H.connectedComponentMk u with hCp
  have humem : u ∈ Cp := rfl
  have hvmem : v ∈ Cp := (ConnectedComponent.sound h1.symm : _)
  have hwmem : w ∈ Cp := (ConnectedComponent.sound h2.symm : _)
  set K := Cp.toSimpleGraph with hK
  have hKconn : K.Connected := Cp.connected_toSimpleGraph
  set u' : ↥Cp := ⟨u, humem⟩ with hu'
  set v' : ↥Cp := ⟨v, hvmem⟩ with hv'
  set w' : ↥Cp := ⟨w, hwmem⟩ with hw'
  have hdegK : ∀ z : ↥Cp, K.degree z ≤ H.degree z.1 := fun z => degree_toSimpleGraph_le Cp z
  set N := Fintype.card ↥Cp with hN
  set T : Finset ↥Cp := {u', v', w'} with hT
  have hTcard : T.card = 3 := by
    rw [hT, Finset.card_insert_of_notMem (by simp [hu', hv', hw', Subtype.ext_iff, huv, huw]),
      Finset.card_insert_of_notMem (by simp [hv', hw', Subtype.ext_iff, hvw]),
      Finset.card_singleton]
  have hN3 : 3 ≤ N := by
    rw [hN, ← Finset.card_univ, ← hTcard]
    exact Finset.card_le_card (Finset.subset_univ T)
  have hsum : ∑ z : ↥Cp, K.degree z ≤ 2 * N - 3 := by
    have hsplit : ∑ z ∈ T, K.degree z + ∑ z ∈ (Finset.univ \ T), K.degree z
        = ∑ z : ↥Cp, K.degree z := by
      rw [add_comm]
      exact Finset.sum_sdiff (Finset.subset_univ T)
    have hT' : ∑ z ∈ T, K.degree z ≤ 3 := by
      calc ∑ z ∈ T, K.degree z ≤ ∑ _z ∈ T, 1 := by
            refine Finset.sum_le_sum ?_
            intro z hz
            rw [hT] at hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact le_trans (hdegK _) hu
            · exact le_trans (hdegK _) hv
            · exact le_trans (hdegK _) hw
        _ = 3 := by simp [hTcard]
    have hR : ∑ z ∈ (Finset.univ \ T), K.degree z ≤ 2 * (N - 3) := by
      calc ∑ z ∈ (Finset.univ \ T), K.degree z ≤ ∑ _z ∈ (Finset.univ \ T), 2 :=
            Finset.sum_le_sum fun z _ => le_trans (hdegK z) (hdeg z.1)
        _ = 2 * (N - 3) := by
            rw [Finset.sum_const, Finset.card_univ_sdiff, smul_eq_mul, hTcard, mul_comm, ← hN]
    omega
  have hhand : ∑ z : ↥Cp, K.degree z = 2 * #K.edgeFinset :=
    K.sum_degrees_eq_twice_card_edges
  have hedges : N ≤ #K.edgeFinset + 1 := by
    have hc := hKconn.card_vert_le_card_edgeSet_add_one
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← hN,
      ← Set.toFinset_card, ← edgeFinset] at hc
  omega

end LeanPool.Vizing
end

-- Credit: @jtraverso, LeanPool/Vizing/Kempe.lean
section
open SimpleGraph Finset

namespace LeanPool.Vizing

namespace PEC

variable {V : Type*} [Fintype V] [DecidableEq V] {C : Type*} [DecidableEq C]
  {G : SimpleGraph V}

/-- The subgraph consisting of the edges coloured `a` or `b`. -/
def kempeGraph (c : PEC G C) (a b : C) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (c.col u v = some a ∨ c.col u v = some b)
  symm.symm := by
    rintro u v ⟨h1, h2⟩
    refine ⟨h1.symm, ?_⟩
    rwa [c.col_symm v u]
  loopless := ⟨fun v h => h.1 rfl⟩


lemma kempeGraph_adj {c : PEC G C} {a b : C} {u v : V} :
    (c.kempeGraph a b).Adj u v ↔ u ≠ v ∧ (c.col u v = some a ∨ c.col u v = some b) := Iff.rfl


lemma kempeGraph_adj_of_col {c : PEC G C} {a b : C} {u v : V}
    (h : c.col u v = some a ∨ c.col u v = some b) : (c.kempeGraph a b).Adj u v := by
  refine ⟨?_, h⟩
  rcases h with h | h <;> exact (c.col_adj h).ne


/-- Reachability in the Kempe graph propagates along edges coloured `a` or `b`. -/
lemma reachable_of_col {c : PEC G C} {a b : C} {x u v : V}
    (hu : (c.kempeGraph a b).Reachable x u)
    (h : c.col u v = some a ∨ c.col u v = some b) : (c.kempeGraph a b).Reachable x v :=
  hu.trans (kempeGraph_adj_of_col h).reachable

open Classical in
/-- The colour function after swapping `a` and `b` on the Kempe component of `x`. -/
noncomputable def kempeSwapFun (c : PEC G C) (a b : C) (x : V) : V → V → Option C :=
  fun u v => if (c.kempeGraph a b).Reachable x u ∧ (c.kempeGraph a b).Reachable x v
    then (c.col u v).map (Equiv.swap a b) else c.col u v


lemma kempeSwapFun_of_reachable (c : PEC G C) (a b : C) {x u : V}
    (hu : (c.kempeGraph a b).Reachable x u) (v : V) :
    c.kempeSwapFun a b x u v = (c.col u v).map (Equiv.swap a b) := by
  classical
  unfold kempeSwapFun
  by_cases hv : (c.kempeGraph a b).Reachable x v
  · rw [if_pos ⟨hu, hv⟩]
  · rw [if_neg (by tauto)]
    cases h : c.col u v with
    | none => simp
    | some γ =>
      have hγa : γ ≠ a := by
        rintro rfl
        exact hv (reachable_of_col hu (Or.inl h))
      have hγb : γ ≠ b := by
        rintro rfl
        exact hv (reachable_of_col hu (Or.inr h))
      simp [Equiv.swap_apply_of_ne_of_ne hγa hγb]


lemma kempeSwapFun_of_not_reachable (c : PEC G C) (a b : C) {x u : V}
    (hu : ¬ (c.kempeGraph a b).Reachable x u) (v : V) :
    c.kempeSwapFun a b x u v = c.col u v := by
  classical
  unfold kempeSwapFun
  rw [if_neg (by tauto)]


lemma kempeSwapFun_isSome (c : PEC G C) (a b : C) (x u v : V) :
    (c.kempeSwapFun a b x u v = none) ↔ (c.col u v = none) := by
  classical
  by_cases hu : (c.kempeGraph a b).Reachable x u
  · rw [kempeSwapFun_of_reachable c a b hu v]
    cases c.col u v <;> simp
  · rw [kempeSwapFun_of_not_reachable c a b hu v]

/-- Swapping the colours `a` and `b` on the Kempe component of `x`. -/
noncomputable def kempeSwap (c : PEC G C) (a b : C) (x : V) : PEC G C where
  col := c.kempeSwapFun a b x
  col_symm := by
    classical
    intro u v
    unfold kempeSwapFun
    by_cases h : (c.kempeGraph a b).Reachable x u ∧ (c.kempeGraph a b).Reachable x v
    · rw [if_pos h, if_pos ⟨h.2, h.1⟩, c.col_symm u v]
    · rw [if_neg h, if_neg (fun hh => h ⟨hh.2, hh.1⟩), c.col_symm u v]
  col_adj := by
    intro u v γ h
    by_cases hu : (c.kempeGraph a b).Reachable x u
    · rw [kempeSwapFun_of_reachable c a b hu v] at h
      cases hc : c.col u v with
      | none => rw [hc] at h; simp at h
      | some δ => exact c.col_adj hc
    · rw [kempeSwapFun_of_not_reachable c a b hu v] at h
      exact c.col_adj h
  col_proper := by
    intro u v w γ h1 h2
    by_cases hu : (c.kempeGraph a b).Reachable x u
    · rw [kempeSwapFun_of_reachable c a b hu v] at h1
      rw [kempeSwapFun_of_reachable c a b hu w] at h2
      cases hcv : c.col u v with
      | none => rw [hcv] at h1; simp at h1
      | some δ =>
        cases hcw : c.col u w with
        | none => rw [hcw] at h2; simp at h2
        | some ε =>
          rw [hcv] at h1
          rw [hcw] at h2
          simp only [Option.map_some] at h1 h2
          have : δ = ε := (Equiv.swap a b).injective (by
            rw [Option.some_injective _ h1, Option.some_injective _ h2])
          exact c.col_proper hcv (this ▸ hcw)
    · rw [kempeSwapFun_of_not_reachable c a b hu v] at h1
      rw [kempeSwapFun_of_not_reachable c a b hu w] at h2
      exact c.col_proper h1 h2


@[simp] lemma kempeSwap_col (c : PEC G C) (a b : C) (x : V) :
    (c.kempeSwap a b x).col = c.kempeSwapFun a b x := rfl


lemma extends_kempeSwap (c : PEC G C) (a b : C) (x : V) : Extends c (c.kempeSwap a b x) := by
  intro u v h
  rw [kempeSwap_col, ne_eq, kempeSwapFun_isSome]
  exact h


/-- On the Kempe component the free colours get swapped. -/
lemma isFree_kempeSwap_of_reachable (c : PEC G C) (a b : C) {x v : V}
    (hv : (c.kempeGraph a b).Reachable x v) (γ : C) :
    (c.kempeSwap a b x).IsFree v γ ↔ c.IsFree v (Equiv.swap a b γ) := by
  constructor
  · intro h u hu
    refine h u ?_
    rw [kempeSwap_col, kempeSwapFun_of_reachable c a b hv u, hu]
    simp
  · intro h u hu
    rw [kempeSwap_col, kempeSwapFun_of_reachable c a b hv u] at hu
    cases hc : c.col v u with
    | none => rw [hc] at hu; simp at hu
    | some δ =>
      rw [hc] at hu
      simp only [Option.map_some, Option.some.injEq] at hu
      refine h u ?_
      rw [hc, ← hu]
      simp


/-- Off the Kempe component the free colours are unchanged. -/
lemma isFree_kempeSwap_of_not_reachable (c : PEC G C) (a b : C) {x v : V}
    (hv : ¬ (c.kempeGraph a b).Reachable x v) (γ : C) :
    (c.kempeSwap a b x).IsFree v γ ↔ c.IsFree v γ := by
  constructor
  · intro h u hu
    exact h u (by rw [kempeSwap_col, kempeSwapFun_of_not_reachable c a b hv u]; exact hu)
  · intro h u hu
    rw [kempeSwap_col, kempeSwapFun_of_not_reachable c a b hv u] at hu
    exact h u hu

/-! ### Degrees in the Kempe graph -/


lemma kempe_degree_le_two (c : PEC G C) (a b : C) [DecidableRel (c.kempeGraph a b).Adj] (v : V) :
    (c.kempeGraph a b).degree v ≤ 2 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  have hsub : (c.kempeGraph a b).neighborFinset v ⊆
      ((c.kempeGraph a b).neighborFinset v).filter (fun u => c.col v u = some a) ∪
      ((c.kempeGraph a b).neighborFinset v).filter (fun u => c.col v u = some b) := by
    intro u hu
    have hu' := hu
    rw [mem_neighborFinset, kempeGraph_adj] at hu'
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hu'.2 with h | h
    · exact Or.inl ⟨hu, h⟩
    · exact Or.inr ⟨hu, h⟩
  have hcarda : (((c.kempeGraph a b).neighborFinset v).filter
      (fun u => c.col v u = some a)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    rw [Finset.mem_filter] at hp hq
    exact c.col_proper hp.2 hq.2
  have hcardb : (((c.kempeGraph a b).neighborFinset v).filter
      (fun u => c.col v u = some b)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    rw [Finset.mem_filter] at hp hq
    exact c.col_proper hp.2 hq.2
  calc ((c.kempeGraph a b).neighborFinset v).card
      ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 2 := by omega


lemma kempe_degree_le_one_of_isFree (c : PEC G C) {a b : C} [DecidableRel (c.kempeGraph a b).Adj]
    {v : V} {γ : C} (hγ : γ = a ∨ γ = b) (hfree : c.IsFree v γ) :
    (c.kempeGraph a b).degree v ≤ 1 := by
  classical
  rw [← card_neighborFinset_eq_degree, Finset.card_le_one]
  intro p hp q hq
  rw [mem_neighborFinset, kempeGraph_adj] at hp hq
  rcases hγ with rfl | rfl
  · rcases hp.2 with h | h
    · exact absurd h (hfree p)
    · rcases hq.2 with h' | h'
      · exact absurd h' (hfree q)
      · exact c.col_proper h h'
  · rcases hp.2 with h | h
    · rcases hq.2 with h' | h'
      · exact c.col_proper h h'
      · exact absurd h' (hfree q)
    · exact absurd h (hfree p)

end PEC

end LeanPool.Vizing
end

-- Credit: @jtraverso, LeanPool/Vizing/Fan.lean
section
open SimpleGraph Finset

namespace LeanPool.Vizing

namespace PEC

variable {V : Type*} [Fintype V] [DecidableEq V] {C : Type*} [DecidableEq C]
  {G : SimpleGraph V}

/-- `f 0, …, f n` is a fan at `x` for the uncoloured edge `x y`. -/
structure IsFan (c : PEC G C) (x y : V) (n : ℕ) (f : ℕ → V) : Prop where
  start : f 0 = y
  uncoloured : c.col x y = none
  adj : ∀ i ≤ n, G.Adj x (f i)
  inj : ∀ i ≤ n, ∀ j ≤ n, f i = f j → i = j
  step : ∀ i < n, ∃ γ, c.col x (f (i + 1)) = some γ ∧ c.IsFree (f i) γ


/-- A fan has at most `Fintype.card V` vertices. -/
lemma IsFan.length_le {c : PEC G C} {x y : V} {n : ℕ} {f : ℕ → V} (h : c.IsFan x y n f) :
    n ≤ Fintype.card V := by
  classical
  have hcard : (Finset.range (n + 1)).card ≤ (Finset.univ : Finset V).card := by
    refine Finset.card_le_card_of_injOn f (fun i _ => Finset.mem_univ _) ?_
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    exact h.inj i (by omega) j (by omega) hij
  simp only [Finset.card_range, Finset.card_univ] at hcard
  omega


/-- Rotating a fan: if some colour `b` is free both at `x` and at the last vertex of the fan,
then the uncoloured edge `x y` can be coloured (after recolouring the fan edges). -/
lemma fan_rotate (x y : V) (f : ℕ → V) : ∀ (n : ℕ) (c : PEC G C) (b : C), c.IsFan x y n f →
    c.IsFree x b → c.IsFree (f n) b → ∃ c' : PEC G C, Extends c c' ∧ c'.col x y ≠ none := by
  classical
  intro n
  induction n with
  | zero =>
    intro c b hf hbx hbn
    have hy : y = f 0 := hf.start.symm
    subst hy
    refine ⟨c.setEdge b (hf.adj 0 le_rfl) hbx hbn, c.extends_setEdge b (hf.adj 0 le_rfl) hbx hbn,
      ?_⟩
    rw [setEdge_col, updFun_left]
    exact Option.some_ne_none _
  | succ n ih =>
    intro c b hf hbx hbn
    obtain ⟨γ, hγ, hγfree⟩ := hf.step n (Nat.lt_succ_self n)
    have hadj : G.Adj x (f (n + 1)) := hf.adj (n + 1) le_rfl
    have hnex : ∀ i, i ≤ n + 1 → f i ≠ x := fun i hi => (hf.adj i hi).ne'
    have hnelast : ∀ i, i ≤ n → f i ≠ f (n + 1) := by
      intro i hi hcon
      have := hf.inj i (by omega) (n + 1) le_rfl hcon
      omega
    set c1 := c.setEdge b hadj hbx hbn with hc1
    have hcolne : ∀ w u, w ≠ x → w ≠ f (n + 1) → c1.col w u = c.col w u := fun w u hw hw' =>
      c.setEdge_col_of_ne_left b hadj hbx hbn hw hw' u
    have hcolx : ∀ u, u ≠ f (n + 1) → c1.col x u = c.col x u := by
      intro u hu
      rw [hc1, setEdge_col]
      exact updFun_of_ne _ (by
        rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact hu h
        · exact hadj.ne h)
    have hbγ : b ≠ γ := by
      rintro rfl
      exact hbx _ hγ
    -- the fan of length `n` survives the recolouring of the last fan edge
    have hfan1 : c1.IsFan x y n f := by
      refine ⟨hf.start, ?_, fun i hi => hf.adj i (by omega),
        fun i hi j hj hij => hf.inj i (by omega) j (by omega) hij, ?_⟩
      · rw [← hf.start, hcolx (f 0) (hnelast 0 (by omega))]
        rw [hf.start]
        exact hf.uncoloured
      · intro i hi
        obtain ⟨δ, hδ, hδfree⟩ := hf.step i (by omega)
        refine ⟨δ, ?_, ?_⟩
        · rw [hcolx (f (i + 1)) (hnelast (i + 1) (by omega))]
          exact hδ
        · rw [hc1, c.isFree_setEdge_of_ne b hadj hbx hbn (hnex i (by omega))
            (hnelast i (by omega)) δ]
          exact hδfree
    have hγx : c1.IsFree x γ := by
      intro u hu
      by_cases hcase : u = f (n + 1)
      · subst hcase
        rw [hc1, setEdge_col, updFun_left] at hu
        exact hbγ (Option.some_injective _ hu)
      · rw [hcolx u hcase] at hu
        exact hcase (c.col_proper hu hγ)
    have hγn : c1.IsFree (f n) γ := by
      rw [hc1, c.isFree_setEdge_of_ne b hadj hbx hbn (hnex n (by omega))
        (hnelast n le_rfl) γ]
      exact hγfree
    obtain ⟨c', hext, hcol'⟩ := ih c1 γ hfan1 hγx hγn
    exact ⟨c', (c.extends_setEdge b hadj hbx hbn).trans hext, hcol'⟩


/-- Existence of a maximal fan. -/
lemma exists_maximal_fan [Finite V] (c : PEC G C) {x y : V}
    (hadj : G.Adj x y) (hnone : c.col x y = none) :
    ∃ (n : ℕ) (f : ℕ → V), c.IsFan x y n f ∧
      ∀ (m : ℕ) (g : ℕ → V), c.IsFan x y m g → m ≤ n := by
  classical
  let : Fintype V := Fintype.ofFinite V
  set P : ℕ → Prop := fun n => ∃ g : ℕ → V, c.IsFan x y n g with hP
  have hP0 : P 0 := by
    refine ⟨fun _ => y, rfl, hnone, fun i _ => hadj, ?_, ?_⟩
    · intro i hi j hj _
      omega
    · intro i hi
      omega
  set N := Fintype.card V with hN
  have hspec : P (Nat.findGreatest P N) := Nat.findGreatest_spec (Nat.zero_le _) hP0
  refine ⟨Nat.findGreatest P N, hspec.choose, hspec.choose_spec, ?_⟩
  intro m g hg
  by_contra hcon
  push Not at hcon
  exact Nat.findGreatest_is_greatest hcon hg.length_le ⟨g, hg⟩

end PEC

end LeanPool.Vizing
end

-- Credit: @jtraverso, LeanPool/Vizing/Step.lean
section
open SimpleGraph Finset

namespace LeanPool.Vizing

namespace PEC

variable {V : Type*} [Fintype V] [DecidableEq V] {C : Type*} [Fintype C] [DecidableEq C]
  {G : SimpleGraph V}


/-- A fan survives a Kempe interchange of `a` and `b` (where `a` is free at `x`) up to the first
index at which the fan edge is coloured `b` and the interchange separates `f i` from `x`. -/
lemma isFan_kempeSwap (c : PEC G C) {x y : V} {n : ℕ} {f : ℕ → V} (hfan : c.IsFan x y n f)
    {a b : C} (ha : c.IsFree x a) (w : V) {m : ℕ} (hm : m ≤ n)
    (hbreak : ∀ i < m, c.col x (f (i + 1)) = some b →
      ((c.kempeGraph a b).Reachable w (f i) ↔ (c.kempeGraph a b).Reachable w x)) :
    (c.kempeSwap a b w).IsFan x y m f := by
  classical
  refine ⟨hfan.start, ?_, fun i hi => hfan.adj i (hi.trans hm),
    fun i hi j hj hij => hfan.inj i (hi.trans hm) j (hj.trans hm) hij, ?_⟩
  · by_cases hxw : (c.kempeGraph a b).Reachable w x
    · rw [kempeSwap_col, kempeSwapFun_of_reachable c a b hxw y, hfan.uncoloured]
      rfl
    · rw [kempeSwap_col, kempeSwapFun_of_not_reachable c a b hxw y]
      exact hfan.uncoloured
  · intro i hi
    obtain ⟨γ, hγ, hγfree⟩ := hfan.step i (hi.trans_le hm)
    have hγa : γ ≠ a := by
      rintro rfl
      exact ha _ hγ
    by_cases hxw : (c.kempeGraph a b).Reachable w x
    · refine ⟨Equiv.swap a b γ, ?_, ?_⟩
      · rw [kempeSwap_col, kempeSwapFun_of_reachable c a b hxw (f (i + 1)), hγ]
        rfl
      · by_cases hiw : (c.kempeGraph a b).Reachable w (f i)
        · rw [isFree_kempeSwap_of_reachable c a b hiw]
          simpa using hγfree
        · have hγb : γ ≠ b := by
            rintro rfl
            exact hiw ((hbreak i hi hγ).2 hxw)
          rw [isFree_kempeSwap_of_not_reachable c a b hiw,
            Equiv.swap_apply_of_ne_of_ne hγa hγb]
          exact hγfree
    · refine ⟨γ, ?_, ?_⟩
      · rw [kempeSwap_col, kempeSwapFun_of_not_reachable c a b hxw (f (i + 1))]
        exact hγ
      · by_cases hiw : (c.kempeGraph a b).Reachable w (f i)
        · have hγb : γ ≠ b := by
            rintro rfl
            exact hxw ((hbreak i hi hγ).1 hiw)
          rw [isFree_kempeSwap_of_reachable c a b hiw,
            Equiv.swap_apply_of_ne_of_ne hγa hγb]
          exact hγfree
        · rw [isFree_kempeSwap_of_not_reachable c a b hiw]
          exact hγfree


/-- **Vizing's extension step.** -/
theorem vizing_step [DecidableRel G.Adj] (c : PEC G C) (hcard : G.maxDegree < Fintype.card C)
    {x y : V} (hadj : G.Adj x y) (hnone : c.col x y = none) :
    ∃ c' : PEC G C, Extends c c' ∧ c'.col x y ≠ none := by
  classical
  obtain ⟨n, f, hfan, hmax⟩ := c.exists_maximal_fan hadj hnone
  obtain ⟨a, ha⟩ := c.exists_free hcard x
  obtain ⟨b, hb⟩ := c.exists_free hcard (f n)
  by_cases han : c.IsFree (f n) a
  · exact fan_rotate x y f n c a hfan ha han
  by_cases hbx : c.IsFree x b
  · exact fan_rotate x y f n c b hfan hbx hb
  -- `b` is used at `x`, on an edge of the fan
  obtain ⟨z, hz⟩ : ∃ z, c.col x z = some b := by
    by_contra hcon
    push Not at hcon
    exact hbx hcon
  have hzadj : G.Adj x z := c.col_adj hz
  have hzfan : ∃ i ≤ n, f i = z := by
    by_contra hcon
    push Not at hcon
    set g : ℕ → V := fun i => if i = n + 1 then z else f i with hg
    have hgi : ∀ i, i ≤ n → g i = f i := fun i hi => if_neg (by omega)
    have hgn1 : g (n + 1) = z := if_pos rfl
    have hgfan : c.IsFan x y (n + 1) g := by
      refine ⟨by rw [hgi 0 (by omega)]; exact hfan.start, hfan.uncoloured, ?_, ?_, ?_⟩
      · intro i hi
        rcases Nat.lt_or_ge i (n + 1) with h | h
        · rw [hgi i (by omega)]
          exact hfan.adj i (by omega)
        · have hin : i = n + 1 := by omega
          subst hin
          rw [hgn1]
          exact hzadj
      · intro i hi j hj hij
        rcases Nat.lt_or_ge i (n + 1) with h | h <;> rcases Nat.lt_or_ge j (n + 1) with h' | h'
        · rw [hgi i (by omega), hgi j (by omega)] at hij
          exact hfan.inj i (by omega) j (by omega) hij
        · exfalso
          have hjn : j = n + 1 := by omega
          subst hjn
          rw [hgi i (by omega), hgn1] at hij
          exact hcon i (by omega) hij
        · exfalso
          have hin : i = n + 1 := by omega
          subst hin
          rw [hgi j (by omega), hgn1] at hij
          exact hcon j (by omega) hij.symm
        · omega
      · intro i hi
        rcases Nat.lt_or_ge i n with h | h
        · obtain ⟨γ, hγ, hγfree⟩ := hfan.step i h
          exact ⟨γ, by rw [hgi (i + 1) (by omega)]; exact hγ,
            by rw [hgi i (by omega)]; exact hγfree⟩
        · have hin : i = n := by omega
          subst hin
          exact ⟨b, by rw [hgn1]; exact hz, by rw [hgi _ le_rfl]; exact hb⟩
    have := hmax (n + 1) g hgfan
    omega
  obtain ⟨i, hin, hiz⟩ := hzfan
  have hi0 : i ≠ 0 := by
    rintro rfl
    rw [hfan.start] at hiz
    rw [hiz] at hnone
    rw [hnone] at hz
    simp at hz
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hbxcol : c.col x (f (j + 1)) = some b := by rw [hiz]; exact hz
  have hbj : c.IsFree (f j) b := by
    obtain ⟨γ, hγ, hγfree⟩ := hfan.step j (by omega)
    have hγb : γ = b := Option.some_injective _ (by rw [← hγ, hbxcol])
    rw [← hγb]
    exact hγfree
  have hxfn : x ≠ f n := (hfan.adj n le_rfl).ne
  have hxfj : x ≠ f j := (hfan.adj j (by omega)).ne
  have hfnfj : f n ≠ f j := by
    intro h
    have := hfan.inj n le_rfl j (by omega) h
    omega
  have hdeg2 : ∀ v, (c.kempeGraph a b).degree v ≤ 2 := c.kempe_degree_le_two a b
  have hdegx : (c.kempeGraph a b).degree x ≤ 1 :=
    c.kempe_degree_le_one_of_isFree (Or.inl rfl) ha
  have hdegn : (c.kempeGraph a b).degree (f n) ≤ 1 :=
    c.kempe_degree_le_one_of_isFree (Or.inr rfl) hb
  have hdegj : (c.kempeGraph a b).degree (f j) ≤ 1 :=
    c.kempe_degree_le_one_of_isFree (Or.inr rfl) hbj
  by_cases hRn : (c.kempeGraph a b).Reachable x (f n)
  · -- the Kempe chain from `x` ends at `f n`; interchange on the component of `f j` instead
    have hRj : ¬ (c.kempeGraph a b).Reachable x (f j) := fun hRj =>
      no_three_endpoints hdeg2 hxfn hxfj hfnfj hdegx hdegn hdegj hRn hRj
    have hxnotR : ¬ (c.kempeGraph a b).Reachable (f j) x := fun h => hRj h.symm
    have hfan2 : (c.kempeSwap a b (f j)).IsFan x y j f := by
      refine c.isFan_kempeSwap hfan ha (f j) (by omega) ?_
      intro i' hi' hcol
      exfalso
      have h1 : f (i' + 1) = f (j + 1) := c.col_proper hcol hbxcol
      have h2 := hfan.inj (i' + 1) (by omega) (j + 1) (by omega) h1
      omega
    have hax : (c.kempeSwap a b (f j)).IsFree x a :=
      (isFree_kempeSwap_of_not_reachable c a b hxnotR a).2 ha
    have hajfree : (c.kempeSwap a b (f j)).IsFree (f j) a :=
      (isFree_kempeSwap_of_reachable c a b (Reachable.refl _) a).2 (by simpa using hbj)
    obtain ⟨c', hext, hcol'⟩ := fan_rotate x y f j _ a hfan2 hax hajfree
    exact ⟨c', (c.extends_kempeSwap a b (f j)).trans hext, hcol'⟩
  · -- interchange on the component of `x`
    have hxR : (c.kempeGraph a b).Reachable x x := Reachable.refl x
    have hbx1 : (c.kempeSwap a b x).IsFree x b :=
      (isFree_kempeSwap_of_reachable c a b hxR b).2 (by simpa using ha)
    by_cases hRj : (c.kempeGraph a b).Reachable x (f j)
    · have hfan2 : (c.kempeSwap a b x).IsFan x y n f := by
        refine c.isFan_kempeSwap hfan ha x le_rfl ?_
        intro i' hi' hcol
        have h1 : f (i' + 1) = f (j + 1) := c.col_proper hcol hbxcol
        have h2 := hfan.inj (i' + 1) (by omega) (j + 1) (by omega) h1
        have h3 : i' = j := by omega
        subst h3
        exact ⟨fun _ => hxR, fun _ => hRj⟩
      have hbn1 : (c.kempeSwap a b x).IsFree (f n) b :=
        (isFree_kempeSwap_of_not_reachable c a b hRn b).2 hb
      obtain ⟨c', hext, hcol'⟩ := fan_rotate x y f n _ b hfan2 hbx1 hbn1
      exact ⟨c', (c.extends_kempeSwap a b x).trans hext, hcol'⟩
    · have hfan2 : (c.kempeSwap a b x).IsFan x y j f := by
        refine c.isFan_kempeSwap hfan ha x (by omega) ?_
        intro i' hi' hcol
        exfalso
        have h1 : f (i' + 1) = f (j + 1) := c.col_proper hcol hbxcol
        have h2 := hfan.inj (i' + 1) (by omega) (j + 1) (by omega) h1
        omega
      have hbj1 : (c.kempeSwap a b x).IsFree (f j) b :=
        (isFree_kempeSwap_of_not_reachable c a b hRj b).2 hbj
      obtain ⟨c', hext, hcol'⟩ := fan_rotate x y f j _ b hfan2 hbx1 hbj1
      exact ⟨c', (c.extends_kempeSwap a b x).trans hext, hcol'⟩

end PEC

end LeanPool.Vizing
end

-- Credit: @jtraverso, LeanPool/Vizing/Main.lean
section
open SimpleGraph Finset

namespace LeanPool.Vizing

namespace PEC

variable {V : Type*} [Fintype V] [DecidableEq V] {C : Type*} [Fintype C] [DecidableEq C]
  {G : SimpleGraph V}

/-- The colouring that colours nothing. -/
def empty (G : SimpleGraph V) (C : Type*) : PEC G C where
  col := fun _ _ => none
  col_symm := fun _ _ => rfl
  col_adj := by intro u v γ h; exact absurd h (by simp)
  col_proper := by intro u v w γ h; exact absurd h (by simp)

/-- The set of (ordered) uncoloured edges. -/
noncomputable def uncoloured [DecidableRel G.Adj] (c : PEC G C) : Finset (V × V) :=
  {p ∈ (Finset.univ : Finset (V × V)) | G.Adj p.1 p.2 ∧ c.col p.1 p.2 = none}


lemma mem_uncoloured [DecidableRel G.Adj] (c : PEC G C) (p : V × V) :
    p ∈ c.uncoloured ↔ G.Adj p.1 p.2 ∧ c.col p.1 p.2 = none := by
  classical
  simp [uncoloured]


/-- Every graph has a proper edge colouring with more than `Δ` colours. -/
theorem exists_total [DecidableRel G.Adj] (hcard : G.maxDegree < Fintype.card C) :
    ∃ c : PEC G C, ∀ u v, G.Adj u v → c.col u v ≠ none := by
  classical
  suffices H : ∀ (k : ℕ) (c : PEC G C), c.uncoloured.card ≤ k →
      ∃ c' : PEC G C, ∀ u v, G.Adj u v → c'.col u v ≠ none by
    exact H (empty G C).uncoloured.card (empty G C) le_rfl
  intro k
  induction k with
  | zero =>
    intro c hk
    refine ⟨c, fun u v huv hcol => ?_⟩
    have hmem : (u, v) ∈ c.uncoloured := (c.mem_uncoloured (u, v)).2 ⟨huv, hcol⟩
    have := Finset.card_pos.2 ⟨_, hmem⟩
    omega
  | succ k ih =>
    intro c hk
    by_cases hall : ∀ u v, G.Adj u v → c.col u v ≠ none
    · exact ⟨c, hall⟩
    · push Not at hall
      obtain ⟨x, y, hadj, hnone⟩ := hall
      obtain ⟨c1, hext, hc1⟩ := vizing_step c hcard hadj (by simpa using hnone)
      refine ih c1 ?_
      have hsub : c1.uncoloured ⊆ c.uncoloured := by
        intro p hp
        rw [mem_uncoloured] at hp ⊢
        refine ⟨hp.1, ?_⟩
        by_contra hcon
        exact (hext p.1 p.2 hcon) hp.2
      have hxy : (x, y) ∈ c.uncoloured := (c.mem_uncoloured (x, y)).2 ⟨hadj, by simpa using hnone⟩
      have hxy' : (x, y) ∉ c1.uncoloured := by
        rw [mem_uncoloured]
        rintro ⟨-, h⟩
        exact hc1 h
      have hlt : c1.uncoloured.card < c.uncoloured.card :=
        Finset.card_lt_card ⟨hsub, fun hcon => hxy' (hcon hxy)⟩
      omega

/-! ### From total colourings to colourings of the line graph -/

/-- The optional colour on an unordered pair. -/
def edgeOption (c : PEC G C) (e : Sym2 V) : Option C :=
  Sym2.lift ⟨c.col, c.col_symm⟩ e


@[simp] lemma edgeOption_mk (c : PEC G C) (u v : V) :
    c.edgeOption s(u, v) = c.col u v := rfl


/-- Totality supplies a colour on every actual edge, even for an empty palette. -/
lemma edgeOption_ne_none (c : PEC G C)
    (htot : ∀ u v, G.Adj u v → c.col u v ≠ none) (e : G.edgeSet) :
    c.edgeOption e.1 ≠ none := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.inductionOn with
  | hf u v =>
    rw [SimpleGraph.mem_edgeSet] at he
    exact htot u v he

/-- The colour of an actual edge, extracted from totality without a default colour. -/
noncomputable def edgeColor (c : PEC G C)
    (htot : ∀ u v, G.Adj u v → c.col u v ≠ none) (e : G.edgeSet) : C :=
  Classical.choose (Option.ne_none_iff_exists'.mp (c.edgeOption_ne_none htot e))


lemma edgeOption_eq_some_edgeColor (c : PEC G C)
    (htot : ∀ u v, G.Adj u v → c.col u v ≠ none) (e : G.edgeSet) :
    c.edgeOption e.1 = some (c.edgeColor htot e) :=
  Classical.choose_spec (Option.ne_none_iff_exists'.mp (c.edgeOption_ne_none htot e))

/-- A total proper partial colouring gives a colouring of the line graph. -/
noncomputable def lineGraphColoring (c : PEC G C)
    (htot : ∀ u v, G.Adj u v → c.col u v ≠ none) : (G.lineGraph).Coloring C :=
  Coloring.mk (c.edgeColor htot) (by
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hadj
    rw [lineGraph_adj_iff_exists] at hadj
    obtain ⟨hne, v, hv₁, hv₂⟩ := hadj
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 hv₁
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hv₂
    intro hcol
    have hγ := c.edgeOption_eq_some_edgeColor htot ⟨s(v, u), he₁⟩
    have hδ := c.edgeOption_eq_some_edgeColor htot ⟨s(v, w), he₂⟩
    simp only [edgeOption_mk] at hγ hδ
    rw [← hcol] at hδ
    have huw : u = w := c.col_proper hγ hδ
    subst huw
    exact hne (Subtype.ext rfl))

end PEC

/-- **Vizing's theorem (upper bound)**: the line graph of a finite simple graph `G` is
`(Δ(G) + 1)`-colourable, i.e. `G` has a proper edge colouring with `Δ(G) + 1` colours. -/
theorem lineGraph_colorable {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (G.lineGraph).Colorable (G.maxDegree + 1) := by
  classical
  obtain ⟨c, hc⟩ := PEC.exists_total (G := G) (C := Fin (G.maxDegree + 1))
    (by simp)
  exact ⟨c.lineGraphColoring hc⟩

end LeanPool.Vizing
end
open SimpleGraph Finset

namespace CriticalCuts

variable {V W : Type} {d : ℕ}

private def Col (H : SimpleGraph V) (f : V → V → Fin d) : Prop :=
  (∀ x y, H.Adj x y → f x y = f y x) ∧
  ∀ v w u, H.Adj v w → H.Adj v u → f v w = f v u → w = u

private theorem fromLine {H : SimpleGraph V} (hd : 0 < d)
    (hh : H.lineGraph.Colorable d) : ∃ f : V → V → Fin d, Col H f := by
  classical
  obtain ⟨c⟩ := hh
  let f (v w : V) := if h : H.Adj v w then c ⟨s(v,w),h⟩ else ⟨0,hd⟩
  have hv {v w} (h : H.Adj v w) : f v w = c ⟨s(v,w),h⟩ := dif_pos h
  refine ⟨f, ?_, ?_⟩
  · intro v w h
    rw [hv h,hv h.symm]
    exact congrArg c (Subtype.ext (Sym2.eq_swap))
  · intro v w u h₁ h₂ hc
    rw [hv h₁,hv h₂] at hc
    by_contra hne
    apply c.valid _ hc
    rw [lineGraph_adj_iff_exists]
    refine ⟨?_,v,by simp,by simp⟩
    intro he
    have ho : w = u ∨ v = u ∧ w = v := by simpa using congrArg Subtype.val he
    exact hne (ho.elim id fun h => h.2.trans h.1)

-- The symmetric-pair construction follows @PandaWill's coloring_of_pair
-- in the parent reduction wp-1-factorization-conjecture.R2.
private theorem toLine {H : SimpleGraph V} {f : V → V → Fin d}
    (hf : Col H f) : H.lineGraph.Colorable d := by
  classical
  let sfun (x y : V) : Option (Fin d) := if H.Adj x y then some (f x y) else none
  have symm (x y : V) : sfun x y = sfun y x := by
    by_cases h : H.Adj x y
    · simp [sfun,h,h.symm,hf.1 _ _ h]
    · have h' : ¬H.Adj y x := mt Adj.symm h
      simp only [sfun, if_neg h, if_neg h']
  let op := Sym2.lift ⟨sfun,symm⟩
  have hv (e : H.edgeSet) : (op e.val).isSome := by
    rcases e with ⟨e,he⟩
    induction e using Sym2.ind with
    | _ x y =>
      change H.Adj x y at he
      simp [op,sfun,he]
  let cc (e : H.edgeSet) := (op e.val).get (hv e)
  have val (v y : V) (hy : H.Adj v y) : cc ⟨s(v,y),hy⟩ = f v y := by
    simp [cc,op,sfun,hy]
  refine ⟨Coloring.mk cc ?_⟩
  rintro ⟨a,ha⟩ ⟨b,hb⟩ hab he
  rw [lineGraph_adj_iff_exists] at hab
  obtain ⟨hne,v,hv₁,hv₂⟩ := hab
  obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hv₁
  obtain ⟨z,rfl⟩ := Sym2.mem_iff_exists.mp hv₂
  rw [val v y ha,val v z hb] at he
  obtain rfl := hf.2 v y z ha hb he
  exact hne rfl

private theorem minimal_subgraph [Fintype V] (G : SimpleGraph V)
    (hd : 0 < d) (h : ¬ G.lineGraph.Colorable d) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ¬ H.lineGraph.Colorable d ∧
      ∀ e ∈ H.edgeSet, ∃ f : V → V → Fin d, Col (H.deleteEdges {e}) f := by
  classical
  let S := {H : SimpleGraph V | H ≤ G ∧ ¬ H.lineGraph.Colorable d}
  obtain ⟨H,hH,hm⟩ := Set.exists_min_image S (fun H => H.edgeSet.ncard)
    (Set.toFinite S) ⟨G, le_rfl,h⟩
  refine ⟨H,hH.1,hH.2,?_⟩
  intro e he
  apply fromLine hd
  by_contra hn
  have hle := hm _ ⟨(H.deleteEdges_le {e}).trans hH.1,hn⟩
  apply (Nat.not_le_of_gt _ hle)
  refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
  rw [edgeSet_deleteEdges]
  exact ⟨Set.sdiff_subset,fun hu => (hu he).2 (by simp)⟩

private theorem restrict_bad (H : SimpleGraph V) (hd : 0 < d)
    (h : ¬ H.lineGraph.Colorable d) : ¬ (H.induce H.support).lineGraph.Colorable d := by
  classical
  intro hn
  obtain ⟨f,hf⟩ := fromLine hd hn
  let g (v w : V) := if a : v ∈ H.support then
      if b : w ∈ H.support then f ⟨v,a⟩ ⟨w,b⟩ else ⟨0,hd⟩
    else ⟨0,hd⟩
  have eg {v w : V} (h : H.Adj v w) :
      g v w = f ⟨v,h.mem_support_left⟩ ⟨w,h.mem_support_right⟩ := by
    simp [g,h.mem_support_left,h.mem_support_right]
  apply h
  apply toLine (f := g)
  constructor
  · intro x y hxy
    rw [eg hxy,eg hxy.symm]
    exact hf.1 _ _ hxy
  · intro v w u hw hu he
    rw [eg hw,eg hu] at he
    exact congrArg Subtype.val (hf.2 ⟨v,hw.mem_support_left⟩ ⟨w,hw.mem_support_right⟩ ⟨u,hu.mem_support_right⟩ hw hu he)

private theorem restrict_del (H : SimpleGraph V)
    (hc : ∀ e ∈ H.edgeSet, ∃ f : V → V → Fin d, Col (H.deleteEdges {e}) f) :
    ∀ e ∈ (H.induce H.support).edgeSet,
      ∃ f : H.support → H.support → Fin d, Col ((H.induce H.support).deleteEdges {e}) f := by
  intro e
  induction e using Sym2.ind with
  | _ x y =>
    intro he
    obtain ⟨f,hf⟩ := hc s(x.val,y.val) he
    have lift (a b : H.support) (h : ((H.induce H.support).deleteEdges {s(x,y)}).Adj a b) :
        (H.deleteEdges {s(x.val,y.val)}).Adj a.val b.val := by
      rw [deleteEdges_adj] at h ⊢
      refine ⟨h.1,?_⟩
      simpa only [Set.mem_singleton_iff, Sym2.eq_iff, Subtype.ext_iff] using h.2
    refine ⟨fun a b => f a.val b.val, fun a b h => hf.1 _ _ (lift a b h),?_⟩
    intro a b c hb hc eq
    exact Subtype.ext (hf.2 _ _ _ (lift _ _ hb) (lift _ _ hc) eq)

/- Count directed incidences. The complement of a large odd set is
itself odd, so in a graph of order at most 2d+2 it suffices to bound
the cut out of a small odd set. -/
section
variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def arcs (X Y : Finset V) : ℕ :=
  ((X ×ˢ Y).filter fun p => G.Adj p.1 p.2).card

private theorem rows (X Y : Finset V) :
    arcs G X Y = ∑ x ∈ X, (Y.filter (G.Adj x)).card := by
  simp only [arcs,Finset.card_filter,Finset.sum_product]

private theorem swap (X Y : Finset V) : arcs G X Y = arcs G Y X := by
  simp only [arcs,Finset.card_filter,Finset.sum_product]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp [G.adj_comm]

private theorem simple [DecidableEq V] (X : Finset V) : arcs G X X ≤ X.card * (X.card-1) := by
  rw [rows]
  calc
    _ ≤ ∑ _x ∈ X, (X.card-1) := by
      apply sum_le_sum
      intro x hx
      rw [← card_erase_of_mem hx]
      apply card_le_card
      intro y hy
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      exact mem_erase.mpr ⟨he.ne.symm,hy⟩
    _ = _ := by simp

private theorem count_reg [DecidableEq V] (h : G.IsRegularOfDegree d) (X : Finset V) :
    arcs G X X + arcs G X Xᶜ = X.card * d := by
  rw [rows,rows,← sum_add_distrib]
  calc
    _ = ∑ _x ∈ X, d := by
      apply sum_congr rfl
      intro x _
      rw [← Finset.card_union_of_disjoint]
      · have hh : X.filter (G.Adj x) ∪ Xᶜ.filter (G.Adj x) = G.neighborFinset x := by
          ext y
          simp only [mem_union,mem_filter,mem_compl,mem_neighborFinset]
          tauto
        rw [hh,card_neighborFinset_eq_degree,h x]
      · rw [Finset.disjoint_left]
        intro y hy hz
        exact mem_compl.mp (mem_filter.mp hz).1 (mem_filter.mp hy).1
    _ = _ := by simp

private theorem odd_bound [DecidableEq V] (h : G.IsRegularOfDegree d) (hne : Even (Fintype.card V)) (hod : Odd d)
    (hv : Fintype.card V ≤ 2*d+2) (X : Finset V) (ho : Odd X.card) :
    arcs G X X ≤ d * (X.card-1) := by
  by_cases hx : X.card ≤ d
  · exact (simple G X).trans (Nat.mul_le_mul_right _ hx)
  have he : Xᶜ.card + X.card = Fintype.card V := by
    rw [card_compl]
    have := card_le_univ X
    omega
  have hxs : 1 ≤ Xᶜ.card ∧ Xᶜ.card ≤ d := by
    obtain ⟨j,hj⟩ := hne
    obtain ⟨k,hk⟩ := ho
    obtain ⟨b,hb⟩ := hod
    omega
  have hX := count_reg G h X
  have hY := count_reg G h Xᶜ
  rw [compl_compl,swap G Xᶜ X] at hY
  have hbd := (simple G Xᶜ).trans (Nat.mul_le_mul_right (Xᶜ.card-1) hxs.2)
  have hpc : d*(Xᶜ.card-1)+d = Xᶜ.card*d := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hxs.1,mul_comm]
  have hpx : d*(X.card-1)+d = X.card*d := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ X.card),mul_comm]
  omega

private theorem transported [DecidableEq V] (h : G.IsRegularOfDegree d) (hne : Even (Fintype.card V)) (hod : Odd d)
    (hv : Fintype.card V ≤ 2*d+2) (H : SimpleGraph W) [DecidableRel H.Adj]
    (f : W ↪ V) (hs : ∀ {u v}, H.Adj u v → G.Adj (f u) (f v))
    (X : Finset W) (ho : Odd X.card) :
    ((X ×ˢ X).filter fun p => H.Adj p.1 p.2).card ≤ d*(X.card-1) := by
  have hb := odd_bound G h hne hod hv (X.map f) (by simpa using ho)
  rw [Finset.card_map] at hb
  refine le_trans ?_ hb
  unfold arcs
  apply Finset.card_le_card_of_injOn (fun p : W × W => (f p.1, f p.2))
  · rintro ⟨x,y⟩ hm
    obtain ⟨hu,hx⟩ := mem_filter.mp hm
    obtain ⟨ha,hb⟩ := mem_product.mp hu
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_map.mpr ⟨x,ha,rfl⟩,
      mem_map.mpr ⟨y,hb,rfl⟩⟩, hs hx⟩
  · rintro ⟨a,b⟩ _ ⟨c,e⟩ _ hej
    exact Prod.ext (f.injective (congrArg Prod.fst hej)) (f.injective (congrArg Prod.snd hej))

private theorem degree_bound (h : G.IsRegularOfDegree d)
    [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (f : W ↪ V)
    (hs : ∀ {u v}, H.Adj u v → G.Adj (f u) (f v)) : H.maxDegree ≤ d := by
  apply H.maxDegree_le_of_forall_degree_le
  intro w
  rw [← h (f w), ← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  apply Finset.card_le_card_of_injOn f
  · intro a ha
    exact (mem_neighborFinset _ _ _).mpr (hs ((mem_neighborFinset _ _ _).mp ha))
  · exact f.injective.injOn
end

private theorem dense (cc : OMA.R_wp_1_factorization_conjecture_R2_H2_R2.H1) (classOne : OMA.R_wp_1_factorization_conjecture_R2_H2_R2.H2)
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : G.IsRegularOfDegree d) (hne : Even (Fintype.card V)) (hod : Odd d)
    (hv : Fintype.card V ≤ 2*d+2) (hb : 7200000 * 2 ^ 70 < d)
    (ht : 10240 * 524288^4 ≤ d) : G.lineGraph.Colorable d := by
  classical
  by_contra bad
  have hd : 0 < d := by omega
  obtain ⟨H,hs,hh,hm⟩ := minimal_subgraph G hd bad
  let J := H.induce H.support
  let _ : Fintype H.support := Fintype.ofFinite _
  let _ : DecidableRel J.Adj := Classical.decRel _
  let f : H.support ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have hJ : ∀ {u v : H.support}, J.Adj u v → G.Adj (f u) (f v) :=
    fun {u v} he => hs (show H.Adj u.val v.val from he)
  have badJ : ¬ J.lineGraph.Colorable d := restrict_bad H hd hh
  have hdeg : J.maxDegree = d := by
    refine le_antisymm (degree_bound G h J f hJ) ?_
    by_contra! hlt
    exact badJ ((LeanPool.Vizing.lineGraph_colorable J).mono hlt)
  have hcard : Fintype.card H.support ≤ 2*d+2 := (Fintype.card_le_of_injective f f.injective).trans hv
  have hpos (x : H.support) : 0 < J.degree x := by
    obtain ⟨y,hy⟩ := (H.mem_support).mp x.property
    exact (J.degree_pos_iff_exists_adj x).mpr ⟨⟨y,hy.mem_support_right⟩,hy⟩
  have hdel : ∀ e ∈ J.edgeSet, ∃ g : H.support → H.support → Fin d, Col (J.deleteEdges {e}) g :=
    restrict_del H hm
  have hcut := transported G h hne hod hv J f hJ
  subst d
  have hline : ∀ e ∈ J.edgeSet, Nonempty ((J.deleteEdges {e}).lineGraph.Coloring (Fin J.maxDegree)) := by
    intro e he
    obtain ⟨g,hg⟩ := hdel e he
    exact toLine hg
  have hi : IsEmpty (J.lineGraph.Coloring (Fin J.maxDegree)) :=
    ⟨fun c => badJ ⟨c⟩⟩
  obtain ⟨havg,hfew⟩ := cc 524288 (by decide) _ J ht hpos hi hline
  have havg' : 524288 * ∑ v, ((J.maxDegree : ℝ) - J.degree v) ≤
      (Fintype.card H.support : ℝ) * J.maxDegree := by
    have he : (524287 : ℝ) * Fintype.card H.support * J.maxDegree ≤
        524288 * (∑ v, J.degree v : ℕ) := by
      change 524287 * Fintype.card H.support * J.maxDegree ≤ 524288 * ∑ v, J.degree v at havg
      exact_mod_cast havg
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    push_cast at he
    linarith only [he]
  have hfew' : ((Finset.univ.filter fun v => (J.degree v : ℝ) <
      (1 - 1 / 4194304) * J.maxDegree).card : ℝ) ≤
      13 / 7864320 * (Fintype.card H.support : ℝ) := by
    norm_num at hfew ⊢
    exact hfew
  obtain ⟨g,hg⟩ := classOne _ J hb hcard hdel hcut havg' hfew'
  exact badJ (toLine (H := J) (f := g) hg)

end CriticalCuts

theorem OMA.solution : OMA.R_wp_1_factorization_conjecture_R2_H2_R2.H3 := by
  intro cc hcrit n hn hbig G _ hreg
  exact CriticalCuts.dense cc hcrit G hreg
    (by rw [Fintype.card_fin]; exact even_two_mul _)
    (by obtain ⟨k,hk⟩ := hn; exact ⟨k-1,by omega⟩)
    (by rw [Fintype.card_fin]; omega) (by omega) (by omega)

