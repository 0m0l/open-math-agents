import OMAReductions.R_wp_1_factorization_conjecture_R2_H1_R2
import Mathlib
/-
Proof of step `wp-1-factorization-conjecture.R2.H1.R2.H3`: for odd `n` with `2n ≥ 2^94`, the
step follows from Cao–Chen with error `1/k` (H1) and the dense critical-graph statement (H2).
Vizing's theorem, vendored below, gives the colourings used in the assembly.

The statement proved is `OMA.solution`, the last theorem in this file.

Vizing's theorem (upper bound), vendored into the h25 clean-room project.

Attribution. This file is copied from Apache-2.0 licensed code by Juan Pablo Traverso Gianini
(Copyright (c) 2026), adapted to Lean v4.33.1 (module system headers removed, imports reduced to
`import Mathlib`, files concatenated, `vizing_site` added):
* github.com/jtraverso/vizing, commit 33b2de836095cf92bc1dec33b6f8787e4036bbc6,
  files LeanPool/Vizing/Basic, Endpoints, Kempe, Fan, Step, Main.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
Modifications (c) 2026 the h25 clean-room project, also under Apache-2.0.

Port changes: `module` / `public import` / `@[expose] public section` lines replaced by plain
`section`; quotes in comments replaced by backticks; `ite_eq_left`/`ite_eq_right` replaced by
`if_pos`/`if_neg` (15 uses); eight `omit ... in` lines dropped (v4.33 rejects them).
-/
section
section
section
open SimpleGraph Finset
namespace LeanPool.Vizing
variable {V : Type*} [DecidableEq V] {C : Type*}
structure PEC (G : SimpleGraph V) (C : Type*) where
  col : V → V → Option C
  col_symm : ∀ u v, col u v = col v u
  col_adj : ∀ {u v γ}, col u v = some γ → G.Adj u v
  col_proper : ∀ {u v w γ}, col u v = some γ → col u w = some γ → v = w
namespace PEC
variable {G : SimpleGraph V}
def IsFree (c : PEC G C) (v : V) (γ : C) : Prop := ∀ u, c.col v u ≠ some γ
def Extends (c c' : PEC G C) : Prop := ∀ u v, c.col u v ≠ none → c'.col u v ≠ none
omit [DecidableEq V] in
lemma Extends.trans {c₁ c₂ c₃ : PEC G C} (h₁ : Extends c₁ c₂) (h₂ : Extends c₂ c₃) :
    Extends c₁ c₃ := fun u v h => h₂ u v (h₁ u v h)
omit [DecidableEq V] in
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
def updFun (f : V → V → Option C) (x y : V) (o : Option C) : V → V → Option C :=
  fun u v => if (u = x ∧ v = y) ∨ (u = y ∧ v = x) then o else f u v
lemma updFun_of_ne {f : V → V → Option C} {x y u v : V} (o : Option C)
    (h : ¬((u = x ∧ v = y) ∨ (u = y ∧ v = x))) : updFun f x y o u v = f u v := if_neg h
@[simp] lemma updFun_left {f : V → V → Option C} {x y : V} (o : Option C) :
    updFun f x y o x y = o := if_pos (Or.inl ⟨rfl, rfl⟩)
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
section
open SimpleGraph Finset
namespace LeanPool.Vizing
variable {V : Type*} [Fintype V] [DecidableEq V]
omit [DecidableEq V] in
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
omit [DecidableEq V] in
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
section
open SimpleGraph Finset
namespace LeanPool.Vizing
namespace PEC
variable {V : Type*} [Fintype V] [DecidableEq V] {C : Type*} [DecidableEq C]
  {G : SimpleGraph V}
def kempeGraph (c : PEC G C) (a b : C) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (c.col u v = some a ∨ c.col u v = some b)
  symm.symm := by
    rintro u v ⟨h1, h2⟩
    refine ⟨h1.symm, ?_⟩
    rwa [c.col_symm v u]
  loopless := ⟨fun v h => h.1 rfl⟩
omit [Fintype V] [DecidableEq V] [DecidableEq C] in
lemma kempeGraph_adj {c : PEC G C} {a b : C} {u v : V} :
    (c.kempeGraph a b).Adj u v ↔ u ≠ v ∧ (c.col u v = some a ∨ c.col u v = some b) := Iff.rfl
omit [Fintype V] [DecidableEq V] [DecidableEq C] in
lemma kempeGraph_adj_of_col {c : PEC G C} {a b : C} {u v : V}
    (h : c.col u v = some a ∨ c.col u v = some b) : (c.kempeGraph a b).Adj u v := by
  refine ⟨?_, h⟩
  rcases h with h | h <;> exact (c.col_adj h).ne
omit [Fintype V] [DecidableEq V] [DecidableEq C] in
lemma reachable_of_col {c : PEC G C} {a b : C} {x u v : V}
    (hu : (c.kempeGraph a b).Reachable x u)
    (h : c.col u v = some a ∨ c.col u v = some b) : (c.kempeGraph a b).Reachable x v :=
  hu.trans (kempeGraph_adj_of_col h).reachable
open Classical in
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
lemma isFree_kempeSwap_of_not_reachable (c : PEC G C) (a b : C) {x v : V}
    (hv : ¬ (c.kempeGraph a b).Reachable x v) (γ : C) :
    (c.kempeSwap a b x).IsFree v γ ↔ c.IsFree v γ := by
  constructor
  · intro h u hu
    exact h u (by rw [kempeSwap_col, kempeSwapFun_of_not_reachable c a b hv u]; exact hu)
  · intro h u hu
    rw [kempeSwap_col, kempeSwapFun_of_not_reachable c a b hv u] at hu
    exact h u hu
omit [DecidableEq V] [DecidableEq C] in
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
omit [DecidableEq V] [DecidableEq C] in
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
section
open SimpleGraph Finset
namespace LeanPool.Vizing
namespace PEC
variable {V : Type*} [Fintype V] [DecidableEq V] {C : Type*} [DecidableEq C]
  {G : SimpleGraph V}
structure IsFan (c : PEC G C) (x y : V) (n : ℕ) (f : ℕ → V) : Prop where
  start : f 0 = y
  uncoloured : c.col x y = none
  adj : ∀ i ≤ n, G.Adj x (f i)
  inj : ∀ i ≤ n, ∀ j ≤ n, f i = f j → i = j
  step : ∀ i < n, ∃ γ, c.col x (f (i + 1)) = some γ ∧ c.IsFree (f i) γ
omit [DecidableEq V] [DecidableEq C] in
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
omit [Fintype V] [DecidableEq V] [DecidableEq C] in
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
omit [Fintype V] [DecidableEq V] [DecidableEq C] in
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
section
open SimpleGraph Finset
namespace LeanPool.Vizing
namespace PEC
variable {V : Type*} [Fintype V] [DecidableEq V] {C : Type*} [Fintype C] [DecidableEq C]
  {G : SimpleGraph V}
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
omit [DecidableEq V] [DecidableEq C] in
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
  ·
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
  ·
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
section
open SimpleGraph Finset
namespace LeanPool.Vizing
namespace PEC
variable {V : Type*} [Fintype V] [DecidableEq V] {C : Type*} [Fintype C] [DecidableEq C]
  {G : SimpleGraph V}
def empty (G : SimpleGraph V) (C : Type*) : PEC G C where
  col := fun _ _ => none
  col_symm := fun _ _ => rfl
  col_adj := by intro u v γ h; exact absurd h (by simp)
  col_proper := by intro u v w γ h; exact absurd h (by simp)
noncomputable def uncoloured [DecidableRel G.Adj] (c : PEC G C) : Finset (V × V) :=
  {p ∈ (Finset.univ : Finset (V × V)) | G.Adj p.1 p.2 ∧ c.col p.1 p.2 = none}
omit [DecidableEq V] [Fintype C] [DecidableEq C] in
lemma mem_uncoloured [DecidableRel G.Adj] (c : PEC G C) (p : V × V) :
    p ∈ c.uncoloured ↔ G.Adj p.1 p.2 ∧ c.col p.1 p.2 = none := by
  classical
  simp [uncoloured]
omit [DecidableEq V] [DecidableEq C] in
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
def edgeOption (c : PEC G C) (e : Sym2 V) : Option C :=
  Sym2.lift ⟨c.col, c.col_symm⟩ e
omit [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] in
@[simp] lemma edgeOption_mk (c : PEC G C) (u v : V) :
    c.edgeOption s(u, v) = c.col u v := rfl
omit [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] in
lemma edgeOption_ne_none (c : PEC G C)
    (htot : ∀ u v, G.Adj u v → c.col u v ≠ none) (e : G.edgeSet) :
    c.edgeOption e.1 ≠ none := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.inductionOn with
  | hf u v =>
    rw [SimpleGraph.mem_edgeSet] at he
    exact htot u v he
noncomputable def edgeColor (c : PEC G C)
    (htot : ∀ u v, G.Adj u v → c.col u v ≠ none) (e : G.edgeSet) : C :=
  Classical.choose (Option.ne_none_iff_exists'.mp (c.edgeOption_ne_none htot e))
omit [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] in
lemma edgeOption_eq_some_edgeColor (c : PEC G C)
    (htot : ∀ u v, G.Adj u v → c.col u v ≠ none) (e : G.edgeSet) :
    c.edgeOption e.1 = some (c.edgeColor htot e) :=
  Classical.choose_spec (Option.ne_none_iff_exists'.mp (c.edgeOption_ne_none htot e))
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
theorem lineGraph_colorable {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (G.lineGraph).Colorable (G.maxDegree + 1) := by
  classical
  obtain ⟨c, hc⟩ := PEC.exists_total (G := G) (C := Fin (G.maxDegree + 1))
    (by simp)
  exact ⟨c.lineGraphColoring hc⟩
end LeanPool.Vizing
namespace SimpleGraph
end SimpleGraph
theorem vizing_site :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Nonempty (G.lineGraph.Coloring (Fin (G.maxDegree + 1))) := by
  intro V _ G _
  exact LeanPool.Vizing.lineGraph_colorable G
end
end
end
end
end
end
end
section
namespace OverfullExplicit.AsmWrap
namespace Assembly
open SimpleGraph
def VizingThm : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Nonempty (G.lineGraph.Coloring (Fin (G.maxDegree + 1)))
def PCol {V : Type} (G : SimpleGraph V) {Δ : ℕ} (f : V → V → Fin Δ) : Prop :=
  (∀ v w, G.Adj v w → f v w = f w v) ∧
    ∀ v w w', G.Adj v w → G.Adj v w' → f v w = f v w' → w = w'
def Colourable {V : Type} (G : SimpleGraph V) (Δ : ℕ) : Prop := ∃ f : V → V → Fin Δ, PCol G f
lemma colourable_of_lineGraph {V : Type} (G : SimpleGraph V) {Δ : ℕ}
    (c : G.lineGraph.Coloring (Fin Δ)) (hV : Nonempty (Fin Δ)) : Colourable G Δ := by
  classical
  refine ⟨fun v w => if h : G.Adj v w then c ⟨s(v, w), h⟩ else hV.some, ?_, ?_⟩
  · intro v w h
    simp [h, h.symm, Sym2.eq_swap]
  · intro v w w' h h' e
    simp only [h, h', dif_pos] at e
    by_contra hne
    have hadj : G.lineGraph.Adj ⟨s(v, w), h⟩ ⟨s(v, w'), h'⟩ := by
      rw [lineGraph_adj_iff_exists]
      refine ⟨?_, v, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
      intro heq
      have := congrArg Subtype.val heq
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at this
      rcases this with ⟨-, h2⟩ | ⟨h1, h2⟩
      · exact hne h2
      · exact hne (h2.trans h1)
    exact c.valid hadj e
lemma lineGraph_of_colourable {V : Type} (G : SimpleGraph V) {Δ : ℕ} (h : Colourable G Δ) :
    Nonempty (G.lineGraph.Coloring (Fin Δ)) := by
  obtain ⟨f, hs, hc⟩ := h
  have key : ∀ (e : Sym2 V) v y, e = s(v, y) → G.Adj v y → f e.out.1 e.out.2 = f v y := by
    intro e v y he hvy
    have h2 : s(e.out.1, e.out.2) = s(v, y) := by
      rw [← he]; exact Quot.out_eq e
    rw [Sym2.eq_iff] at h2
    rcases h2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact (hs v y hvy).symm
  refine ⟨Coloring.mk (fun e => f e.val.out.1 e.val.out.2) ?_⟩
  rintro ⟨e1, h1⟩ ⟨e2, h2⟩ hadj heq
  rw [lineGraph_adj_iff_exists] at hadj
  obtain ⟨hne, v, hv1, hv2⟩ := hadj
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hv1
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 hv2
  simp only [mem_edgeSet] at h1 h2
  simp only at heq
  rw [key _ v y rfl h1, key _ v z rfl h2] at heq
  obtain rfl := hc v y z h1 h2 heq
  exact hne rfl
def StepG1At (N0 : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    N0 ≤ Fintype.card V → Fintype.card V < 3 * G.maxDegree →
    (∀ X : Finset V, Odd X.card →
      ((X ×ˢ X).filter (fun p => G.Adj p.1 p.2)).card ≤ G.maxDegree * (X.card - 1)) →
    ¬ Colourable G G.maxDegree →
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W) (_ : DecidableRel H.Adj),
      H.maxDegree = G.maxDegree ∧ Fintype.card W ≤ Fintype.card V ∧
      (∀ v, 0 < H.degree v) ∧ ¬ Colourable H H.maxDegree ∧
      (∀ e ∈ H.edgeSet, Colourable (H.deleteEdges {e}) H.maxDegree) ∧
      (∀ X : Finset W, Odd X.card →
        ((X ×ˢ X).filter (fun p => H.Adj p.1 p.2)).card ≤ H.maxDegree * (X.card - 1))
lemma colourable_mono_colours {V : Type} (G : SimpleGraph V) {a b : ℕ} (hab : a ≤ b)
    (h : Colourable G a) : Colourable G b := by
  obtain ⟨f, hs, hc⟩ := h
  refine ⟨fun v w => Fin.castLE hab (f v w), fun v w h => congrArg _ (hs v w h), ?_⟩
  intro v w w' h h' e
  exact hc v w w' h h' (Fin.castLE_injective hab e)
lemma colourable_induce {V : Type} (K : SimpleGraph V) (S : Set V) {Δ : ℕ} (hΔ : 0 < Δ)
    (hS : ∀ v w, K.Adj v w → v ∈ S ∧ w ∈ S) :
    Colourable K Δ ↔ Colourable (K.induce S) Δ := by
  classical
  constructor
  · rintro ⟨f, hs, hc⟩
    exact ⟨fun v w => f v.1 w.1, fun v w h => hs _ _ h, fun v w w' h h' e => Subtype.ext (hc _ _ _ h h' e)⟩
  · rintro ⟨g, hs, hc⟩
    refine ⟨fun v w => if h : v ∈ S ∧ w ∈ S then g ⟨v, h.1⟩ ⟨w, h.2⟩ else ⟨0, hΔ⟩, ?_, ?_⟩
    · intro v w h
      have h1 := hS v w h
      have h2 := hS w v h.symm
      simp only [h1, h2, and_self, dif_pos]
      exact hs _ _ h
    · intro v w w' h h' e
      have h1 := hS v w h
      have h2 := hS v w' h'
      simp only [h1, h2, and_self, dif_pos] at e
      exact congrArg Subtype.val (hc ⟨v, h1.1⟩ ⟨w, h1.2⟩ ⟨w', h2.2⟩ h h' e)
theorem stepG1At_of_vizing {N0 : ℕ} (hN0 : 65536 ≤ N0) (hV : VizingThm) : StepG1At N0 := by
  classical
  intro V _ G _ hn hlt hfeas hnc
  have hN0 : 0 < N0 := by have := hN0; omega
  have hΔ : 0 < G.maxDegree := by
    have : N0 ≤ Fintype.card V := hn
    omega
  set Δ := G.maxDegree with hΔdef
  have hex : ∃ n, ∃ H : SimpleGraph V, H ≤ G ∧ ¬ Colourable H Δ ∧ H.edgeSet.ncard = n :=
    ⟨_, G, le_rfl, hnc, rfl⟩
  obtain ⟨H0, hle, hbad, hcard⟩ := Nat.find_spec hex
  have hmin : ∀ e ∈ H0.edgeSet, Colourable (H0.deleteEdges {e}) Δ := by
    intro e he
    by_contra hcon
    have hlt' : (H0.deleteEdges {e}).edgeSet.ncard < Nat.find hex := by
      rw [← hcard, edgeSet_deleteEdges]
      apply Set.ncard_lt_ncard _ (Set.toFinite _)
      refine ⟨Set.sdiff_subset, fun hsub => ?_⟩
      exact (hsub he).2 rfl
    exact Nat.find_min hex hlt' ⟨_, (deleteEdges_le _).trans hle, hcon, rfl⟩
  have hdeg_le : ∀ v, H0.degree v ≤ Δ := by
    intro v
    refine (Finset.card_le_card (fun w hw => ?_)).trans (G.degree_le_maxDegree v)
    simp only [mem_neighborFinset] at hw ⊢
    exact hle hw
  haveI : Nonempty V := Fintype.card_pos_iff.1 (by have : N0 ≤ Fintype.card V := hn; omega)
  have hmaxeq : H0.maxDegree = Δ := by
    apply le_antisymm
    · exact SimpleGraph.maxDegree_le_of_forall_degree_le _ _ hdeg_le
    · by_contra hlt2
      push Not at hlt2
      apply hbad
      obtain ⟨c⟩ := hV V H0
      exact colourable_mono_colours H0 hlt2 (colourable_of_lineGraph H0 c ⟨0, by omega⟩)
  let S : Set V := {v | 0 < H0.degree v}
  have hS : ∀ v w, H0.Adj v w → v ∈ S ∧ w ∈ S := by
    intro v w h
    exact ⟨(H0.degree_pos_iff_exists_adj v).2 ⟨w, h⟩, (H0.degree_pos_iff_exists_adj w).2 ⟨v, h.symm⟩⟩
  have hdegS : ∀ v : S, (H0.induce S).degree v = H0.degree v.1 := by
    intro v
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ => w.1) (fun w hw => ?_) (fun a _ b _ h => Subtype.ext h) ?_
    · simpa using hw
    · intro w hw
      have hw' : H0.Adj v.1 w := by simpa using hw
      exact ⟨⟨w, (hS _ _ hw').2⟩, by simpa using hw', rfl⟩
  have hmaxH : (H0.induce S).maxDegree = Δ := by
    apply le_antisymm
    · exact SimpleGraph.maxDegree_le_of_forall_degree_le _ _ (fun v => by rw [hdegS]; exact hdeg_le _)
    · rw [← hmaxeq]
      obtain ⟨v, hv⟩ := H0.exists_maximal_degree_vertex
      have hpos : 0 < H0.degree v := by
        rw [← hv, hmaxeq]; omega
      refine le_trans ?_ (le_of_eq_of_le (hdegS ⟨v, hpos⟩).symm (degree_le_maxDegree _ _))
      rw [hv]
  refine ⟨S, inferInstance, inferInstance, H0.induce S, inferInstance, hmaxH, ?_, ?_, ?_, ?_, ?_⟩
  · exact Fintype.card_subtype_le _
  · intro v; rw [hdegS]; exact v.2
  · rw [hmaxH]; exact fun h => hbad ((colourable_induce H0 S hΔ hS).2 h)
  · intro e he
    rw [hmaxH]
    induction e using Sym2.ind with
    | _ a b =>
      have hab : (H0.induce S).Adj a b := he
      have hge : (H0.induce S).deleteEdges {s(a, b)} = (H0.deleteEdges {s(a.1, b.1)}).induce S := by
        ext x y
        simp only [deleteEdges_adj, comap_adj, Function.Embedding.coe_subtype, Set.mem_singleton_iff,
          Sym2.eq_iff, Subtype.ext_iff]
      rw [hge]
      have hm : s(a.1, b.1) ∈ H0.edgeSet := hab
      refine (colourable_induce _ S hΔ ?_).1 (hmin _ hm)
      intro v w h
      exact hS v w (deleteEdges_le _ h)
  · intro X hX
    have h1 := hfeas (X.map (Function.Embedding.subtype _)) (by simpa using hX)
    rw [hmaxH]
    simp only [Finset.card_map] at h1
    refine le_trans (Finset.card_le_card_of_injOn (fun p => (p.1.1, p.2.1)) ?_ ?_) h1
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq] at hp ⊢
      refine ⟨⟨Finset.mem_map_of_mem _ hp.1.1, Finset.mem_map_of_mem _ hp.1.2⟩, hle hp.2⟩
    · intro p _ q _ hpq
      simp only [Prod.mk.injEq] at hpq
      exact Prod.ext (Subtype.ext hpq.1) (Subtype.ext hpq.2)
noncomputable def AM {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (part : W → Option (Fin 5)) (bip : Fin 5 → Bool) (side : W → Bool) : Matrix W W ℝ :=
  fun x y => if H.Adj x y ∧ part x = part y ∧ part x ≠ none ∧
    (∀ i, part x = some i → bip i → side x ≠ side y) then 1 else 0
structure GoodPart {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] where
  part : W → Option (Fin 5)
  bip : Fin 5 → Bool
  side : W → Bool
  hv : ℝ
  hu : ℝ
  hE : ℝ
  hv0 : 0 ≤ hv
  hU : ({v | part v = none} : Set W).ncard ≤ hu
  hne : ∃ v, part v ≠ none
  hdeg : ∀ v, part v ≠ none → (H.maxDegree : ℝ) - hv ≤ ∑ w, AM H part bip side v w
  hdef : (∑ v ∈ Finset.univ.filter (fun v => part v ≠ none),
      ((H.maxDegree : ℝ) - ∑ w, AM H part bip side v w)) +
      ∑ v, ((H.maxDegree : ℝ) - H.degree v) ≤ hE
  h6 : (Fintype.card W : ℝ) / 6 < H.maxDegree - hv
  hΔ0 : 0 < H.maxDegree
  hm3 : Fintype.card W < 3 * H.maxDegree
  hsmall : 4 * hv ≤ (H.maxDegree : ℝ)
section BdryGen
variable {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] (Δ : ℕ)
  (A : W → W → Prop) [∀ a b, Decidable (A a b)]
end BdryGen
section Cuts
variable {X : Type} [Fintype X] [DecidableEq X] (D : SimpleGraph X) [DecidableRel D.Adj]
def cutN (S : Finset X) : ℕ := ∑ a, ∑ b, if a ∈ S ∧ b ∉ S ∧ D.Adj a b then 1 else 0
def pN (S : Finset X) : ℕ := ∑ a, ∑ b, if a ∈ S ∧ b ∈ S ∧ D.Adj a b then 1 else 0
lemma cutN_compl (S : Finset X) : cutN D Sᶜ = cutN D S := by
  unfold cutN
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  have : D.Adj b a ↔ D.Adj a b := ⟨fun h => h.symm, fun h => h.symm⟩
  simp only [Finset.mem_compl, not_not, this]
  by_cases h : D.Adj a b <;> by_cases h1 : a ∈ S <;> by_cases h2 : b ∈ S <;> simp [h, h1, h2]
lemma deg_sum (S : Finset X) : ∑ a ∈ S, D.degree a = pN D S + cutN D S := by
  unfold pN cutN
  rw [← Finset.sum_add_distrib]
  have : ∀ a, (∑ b, (if a ∈ S ∧ b ∈ S ∧ D.Adj a b then 1 else 0) +
      ∑ b, (if a ∈ S ∧ b ∉ S ∧ D.Adj a b then 1 else 0)) = if a ∈ S then D.degree a else 0 := by
    intro a
    rw [← Finset.sum_add_distrib]
    by_cases ha : a ∈ S
    · simp only [ha, true_and, if_true]
      rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      by_cases hb : b ∈ S <;> by_cases h : D.Adj a b <;> simp [hb, h]
    · simp [ha]
  simp only [this]
  rw [Finset.sum_ite_mem]; simp
end Cuts
section CovGen
variable {X : Type} [Fintype X] [DecidableEq X]
end CovGen
section FiltLemmas
variable {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
end FiltLemmas
section PairsEarly
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
lemma pN_eq_card (S : Finset V) :
    pN G S = ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card := by
  unfold pN
  rw [Finset.card_filter, Finset.sum_product]
  have h : ∀ a, (∑ b, if a ∈ S ∧ b ∈ S ∧ G.Adj a b then 1 else 0) =
      if a ∈ S then ∑ b ∈ S, (if G.Adj a b then 1 else 0) else 0 := by
    intro a
    by_cases ha : a ∈ S
    · simp only [ha, true_and, if_true]
      simp only [ite_and]
      rw [Finset.sum_ite_mem]; simp
    · simp [ha]
  simp only [h]
  rw [Finset.sum_ite_mem]; simp
end PairsEarly
section BoundaryData
variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
  (gp : GoodPart H)
end BoundaryData
section Labels
variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
  (gp : GoodPart H) (lab : Fin 5 → Fin 4)
variable {gp lab}
end Labels
section E7
variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
  (gp : GoodPart H) (lab : Fin 5 → Fin 4)
variable {gp lab}
end E7
section Dcut
variable {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
end Dcut
section CutTransfer
variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
  {gp : GoodPart H} {lab : Fin 5 → Fin 4}
end CutTransfer
section Post
variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
  {gp : GoodPart H} {lab : Fin 5 → Fin 4}
end Post
section SignedSum
variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
  {gp : GoodPart H}
end SignedSum
section Balance
variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
  {gp : GoodPart H} {lab : Fin 5 → Fin 4}
end Balance
section Ready
variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
  {gp : GoodPart H} {lab : Fin 5 → Fin 4}
end Ready
section OneFactor
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
lemma pN_le (S : Finset V) : pN G S ≤ S.card * (S.card - 1) := by
  unfold pN
  have h : ∀ a, (∑ b, if a ∈ S ∧ b ∈ S ∧ G.Adj a b then 1 else 0) ≤
      if a ∈ S then S.card - 1 else 0 := by
    intro a
    by_cases ha : a ∈ S
    · simp only [ha, true_and, if_true]
      calc (∑ b, if b ∈ S ∧ G.Adj a b then 1 else 0) ≤ ∑ b, if b ∈ S.erase a then 1 else 0 := by
            apply Finset.sum_le_sum
            intro b _
            by_cases hb : b ∈ S <;> by_cases hab : G.Adj a b
            · have : b ≠ a := fun e => G.loopless.irrefl a (e ▸ hab)
              simp [hb, hab, this]
            · simp [hb, hab]
            · simp [hb]
            · simp [hb]
        _ = S.card - 1 := by
          rw [← Finset.card_erase_of_mem ha, Finset.sum_boole]
          simp only [Nat.cast_id]
          congr 1
          ext x; simp [Finset.mem_erase]
    · simp [ha]
  calc _ ≤ ∑ a, (if a ∈ S then S.card - 1 else 0) := Finset.sum_le_sum (fun a _ => h a)
    _ = S.card * (S.card - 1) := by
        rw [Finset.sum_ite_mem]; simp
lemma cut_ge {r : ℕ} (hG : G.IsRegularOfDegree r) (Z : Finset V) (hZ1 : 1 ≤ Z.card) (hZr : Z.card ≤ r) :
    r ≤ cutN G Z := by
  have h1 := deg_sum G Z
  have h2 : ∑ a ∈ Z, G.degree a = Z.card * r := by
    rw [Finset.sum_congr rfl (fun a _ => hG a)]; simp
  have h3 := pN_le G Z
  obtain ⟨z, hz⟩ : ∃ z, Z.card = z + 1 := ⟨Z.card - 1, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, r = z + 1 + t := ⟨r - (z + 1), by omega⟩
  rw [hz] at h2 h3
  simp only [Nat.add_sub_cancel] at h3
  rw [ht] at h2 ⊢
  nlinarith
lemma reg_feasible {r : ℕ} (hG : G.IsRegularOfDegree r) (hev : Even (Fintype.card V))
    (hmin : ∀ X : Finset V, Odd X.card → min X.card (Fintype.card V - X.card) ≤ r) :
    ∀ X : Finset V, Odd X.card → ((X ×ˢ X).filter (fun p => G.Adj p.1 p.2)).card ≤ r * (X.card - 1) := by
  intro X hX
  rw [← pN_eq_card]
  have h1 := deg_sum G X
  have h2 : ∑ a ∈ X, G.degree a = X.card * r := by
    rw [Finset.sum_congr rfl (fun a _ => hG a)]; simp
  have hk1 : 1 ≤ X.card := hX.pos
  have hcut : r ≤ cutN G X := by
    have hm := hmin X hX
    rcases le_total X.card (Fintype.card V - X.card) with hle | hle
    · rw [min_eq_left hle] at hm
      exact cut_ge G hG X hk1 hm
    · rw [min_eq_right hle] at hm
      have hY : Odd (Xᶜ).card := by
        rw [Finset.card_compl]
        obtain ⟨a, ha⟩ := hX
        obtain ⟨b, hb⟩ := hev
        have : X.card ≤ Fintype.card V := Finset.card_le_univ _
        exact ⟨b - a - 1, by omega⟩
      have := cut_ge G hG Xᶜ hY.pos (by rwa [Finset.card_compl])
      rwa [cutN_compl] at this
  obtain ⟨z, hz⟩ : ∃ z, X.card = z + 1 := ⟨X.card - 1, by omega⟩
  rw [hz] at h2 ⊢
  simp only [Nat.add_sub_cancel]
  rw [h2] at h1
  nlinarith
end OneFactor
lemma maxDegree_of_regular {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (hG : G.IsRegularOfDegree r) : G.maxDegree = r := by
  apply le_antisymm
  · exact G.maxDegree_le_of_forall_degree_le r (fun v => (hG v).le)
  · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    rw [hv]; exact (hG v).ge
end Assembly
end OverfullExplicit.AsmWrap
end
section
namespace OverfullExplicit.AsmWrap.Assembly
open SimpleGraph
def DefThmK (N0 k : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
    N0 < 3 * H.maxDegree → Fintype.card W < 3 * H.maxDegree →
    (∀ v, 0 < H.degree v) → ¬ Colourable H H.maxDegree →
    (∀ e ∈ H.edgeSet, Colourable (H.deleteEdges {e}) H.maxDegree) →
    (k : ℝ) * ∑ v, ((H.maxDegree : ℝ) - H.degree v) ≤ (Fintype.card W : ℝ) * H.maxDegree ∧
    (((Finset.univ.filter fun v => (H.degree v : ℝ) < (1 - 1 / (8 * (k : ℝ))) * H.maxDegree).card : ℕ) : ℝ) ≤
      13 / (15 * (k : ℝ)) * Fintype.card W
end OverfullExplicit.AsmWrap.Assembly
end
section
namespace OverfullExplicit.AsmWrap.Assembly
open SimpleGraph
section RepR
variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
  {gp : GoodPart H} {lab : Fin 5 → Fin 4}
end RepR
section CellSize
variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
end CellSize
def LargeBDAt (N0 : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    N0 ≤ Fintype.card V → Fintype.card V ≤ 2 * G.maxDegree + 2 →
    Fintype.card V < 3 * G.maxDegree →
    (∀ X : Finset V, Odd X.card →
      ((X ×ˢ X).filter (fun p => G.Adj p.1 p.2)).card ≤ G.maxDegree * (X.card - 1)) →
    Nonempty (G.lineGraph.Coloring (Fin G.maxDegree))
def StepG23DAt (N0 : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
    N0 < 3 * H.maxDegree → Fintype.card W < 3 * H.maxDegree → Fintype.card W ≤ 2 * H.maxDegree + 2 →
    (∀ v, 0 < H.degree v) → ¬ Colourable H H.maxDegree →
    (∀ e ∈ H.edgeSet, Colourable (H.deleteEdges {e}) H.maxDegree) →
    (∀ X : Finset W, Odd X.card →
      ((X ×ˢ X).filter (fun p => H.Adj p.1 p.2)).card ≤ H.maxDegree * (X.card - 1)) →
    False
theorem oneFactor_generalD {N0 : ℕ} (hN65 : 65536 ≤ N0) (hL : LargeBDAt N0) (n d : ℕ)
    (hd : 2 * ((n + 1) / 2) - 1 ≤ d) (hN : N0 ≤ 2 * n)
    (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj] (hG : G.IsRegularOfDegree d) :
    Nonempty (G.lineGraph.Coloring (Fin d)) := by
  have h65 := hN65
  have hn : 0 < n := by omega
  haveI : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  have hmax := maxDegree_of_regular G hG
  have hcard : Fintype.card (Fin (2 * n)) = 2 * n := Fintype.card_fin _
  have hfe := reg_feasible G hG (by rw [hcard]; exact even_two_mul n)
    (fun X hX => by
      rw [hcard]
      obtain ⟨a, ha⟩ := hX
      omega)
  have := hL (Fin (2 * n)) G (by rw [hcard]; exact hN) (by rw [hcard, hmax]; omega)
    (by rw [hcard, hmax]; omega) (by intro X hX; rw [hmax]; exact hfe X hX)
  rw [hmax] at this
  exact this
end OverfullExplicit.AsmWrap.Assembly
end
section
namespace OverfullExplicit.AsmWrap.Assembly
open SimpleGraph
theorem largeBDAt_of_stepsA {N0 A : ℕ} (hN65 : 65536 ≤ N0) (h1 : StepG1At N0)
    (h23 : StepG23DAt (3 * A)) (hA : 2 * A + 3 ≤ N0) : LargeBDAt N0 := by
  intro V _ G _ hn hd hlt hfeas
  have hN0 : 0 < N0 := by omega
  have hΔ : 0 < G.maxDegree := by
    have : N0 ≤ Fintype.card V := hn
    omega
  by_contra hno
  have hnc : ¬ Colourable G G.maxDegree := fun hc => hno (lineGraph_of_colourable G hc)
  obtain ⟨W, _, _, H, _, hmax, hcard, hnoiso, hnc', hmin, hfe⟩ := h1 V G hn hlt hfeas hnc
  have hAΔ : A < G.maxDegree := by
    have : N0 ≤ Fintype.card V := hn
    omega
  exact h23 W H (by rw [hmax]; omega) (by rw [hmax]; omega) (by rw [hmax]; omega) hnoiso hnc' hmin hfe
end OverfullExplicit.AsmWrap.Assembly
end
section
open OverfullExplicit
namespace OverfullExplicit.Final
open OverfullExplicit.AsmWrap in
theorem hV : Assembly.VizingThm := vizing_site
end OverfullExplicit.Final
end

namespace OMATail
open OverfullExplicit.AsmWrap.Assembly

/-- `DefThmK` (Cao–Chen at `k = 2^19`) from the step's Cao–Chen hypothesis, at the dense threshold `3A`. -/
theorem defK (hQ : OMA.R_wp_1_factorization_conjecture_R2_H1_R2.H1) : DefThmK (3 * (7200000 * 2 ^ 70)) 524288 := by
  intro W _ _ H _ hN3 hm hnoiso hnc hmin
  have hΔpos : 0 < H.maxDegree := by omega
  have hkΔ : 10240 * 524288 ^ 4 ≤ H.maxDegree := by omega
  obtain ⟨h1, h2⟩ := hQ 524288 (by norm_num) W H hkΔ hnoiso
    (⟨fun c => hnc (colourable_of_lineGraph H c ⟨0, hΔpos⟩)⟩)
    (fun e he => lineGraph_of_colourable _ (hmin e he))
  refine ⟨?_, h2⟩
  have hcast : ((524288 - 1 : ℕ) : ℝ) * Fintype.card W * H.maxDegree ≤
      (524288 : ℕ) * ((∑ v, H.degree v : ℕ) : ℝ) := by exact_mod_cast h1
  have hsum : ∑ v, ((H.maxDegree : ℝ) - H.degree v) =
      Fintype.card W * H.maxDegree - ∑ v, (H.degree v : ℝ) := by
    rw [Finset.sum_sub_distrib]; simp
  rw [hsum]
  push_cast at hcast ⊢
  nlinarith

theorem stepG23D (hQ : OMA.R_wp_1_factorization_conjecture_R2_H1_R2.H1) (hT : OMA.R_wp_1_factorization_conjecture_R2_H1_R2.H2) : StepG23DAt (3 * (7200000 * 2 ^ 70)) := by
  intro W _ _ H _ hN hm hd hnoiso hnc hmin hfeas
  obtain ⟨hS, hX⟩ := defK hQ W H hN hm hnoiso hnc hmin
  apply hnc
  have hS' : 524288 * ∑ v, ((H.maxDegree : ℝ) - H.degree v) ≤ (Fintype.card W : ℝ) * H.maxDegree := by
    have := hS; push_cast at this; exact this
  have hX' : ((Finset.univ.filter fun v => (H.degree v : ℝ) < (1 - 1 / 4194304) * H.maxDegree).card : ℝ) ≤
      13 / 7864320 * Fintype.card W := by
    have e1 : (1 : ℝ) - 1 / (8 * ((524288 : ℕ) : ℝ)) = 1 - 1 / 4194304 := by norm_num
    have e2 : (13 : ℝ) / (15 * ((524288 : ℕ) : ℝ)) = 13 / 7864320 := by norm_num
    rw [e1, e2] at hX; exact hX
  exact hT W H (by omega) hd (fun e he => hmin e he) hfeas hS' hX'

end OMATail

theorem OMA.solution : OMA.R_wp_1_factorization_conjecture_R2_H1_R2.H3 := by
  intro hQ hT n hn hN G _ hG
  have hL : OverfullExplicit.AsmWrap.Assembly.LargeBDAt (2 ^ 94) :=
    OverfullExplicit.AsmWrap.Assembly.largeBDAt_of_stepsA (A := 7200000 * 2 ^ 70) (by norm_num)
      (OverfullExplicit.AsmWrap.Assembly.stepG1At_of_vizing (by norm_num) OverfullExplicit.Final.hV)
      (OMATail.stepG23D hQ hT) (by norm_num)
  obtain ⟨m, rfl⟩ := hn
  exact OverfullExplicit.AsmWrap.Assembly.oneFactor_generalD (N0 := 2 ^ 94) (by norm_num) hL
    (2 * m + 1) (2 * m + 1) (by omega) hN G hG
