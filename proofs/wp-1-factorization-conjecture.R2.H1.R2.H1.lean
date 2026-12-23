import OMAReductions.R_wp_1_factorization_conjecture_R2_H1_R2
import Mathlib
/-
Proof of step `wp-1-factorization-conjecture.R2.H1.R2.H1`: Cao–Chen's bound with error `1/k` for
`Δ`-critical graphs with `Δ ≥ 10240 k^4` (average degree at least `(1 - 1/k)Δ`, few low-degree
vertices). Vizing's theorem, vendored below, is used along the way.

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
lemma col_self (c : PEC G C) (u : V) : c.col u u = none := by
  cases h : c.col u u with
  | none => rfl
  | some γ => exact absurd (c.col_adj h) (G.irrefl)
def updFun (f : V → V → Option C) (x y : V) (o : Option C) : V → V → Option C :=
  fun u v => if (u = x ∧ v = y) ∨ (u = y ∧ v = x) then o else f u v
lemma updFun_of_ne {f : V → V → Option C} {x y u v : V} (o : Option C)
    (h : ¬((u = x ∧ v = y) ∨ (u = y ∧ v = x))) : updFun f x y o u v = f u v := if_neg h
@[simp] lemma updFun_left {f : V → V → Option C} {x y : V} (o : Option C) :
    updFun f x y o x y = o := if_pos (Or.inl ⟨rfl, rfl⟩)
@[simp] lemma updFun_right {f : V → V → Option C} {x y : V} (o : Option C) :
    updFun f x y o y x = o := if_pos (Or.inr ⟨rfl, rfl⟩)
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
end PEC
end LeanPool.Vizing
section
open SimpleGraph Finset
namespace LeanPool.Vizing
namespace PEC
variable {V : Type*} [Fintype V] [DecidableEq V] {C : Type*} [Fintype C] [DecidableEq C]
  {G : SimpleGraph V}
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
end LeanPool.Vizing
namespace SimpleGraph
end SimpleGraph
end
end
end
end
end
end
end
/-
Caochen toolkit, part 1: partial edge colourings, Kempe chains, multifans, Vizing adjacency
lemma, Kierstead paths on four vertices, Kempe switching tools.

Attribution. This file is copied from Apache-2.0 licensed code by Juan Pablo Traverso Gianini
(Copyright (c) 2026), adapted to Lean v4.33.1 (module system headers removed, renamed Mathlib
lemmas fixed, files concatenated):
* github.com/jtraverso/vizing, commit 33b2de836095cf92bc1dec33b6f8787e4036bbc6,
  files LeanPool/Vizing/Basic, Endpoints, Kempe, Fan, Step, Main;
* github.com/jtraverso/overfull-critical-graphs, commit b85da9ac66e0fb8b9873a8bea0c057f78c9d186c,
  files Overfull/Basic, Multifan, VAL, Linkage, Kierstead, Shift, Kierstead4, KempeTools.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
Modifications (c) 2026 the h25 clean-room project, also under Apache-2.0.
-/
section
namespace Overfull
open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
def IsClassTwo (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ¬ G.lineGraph.Colorable G.maxDegree
theorem not_total_of_classTwo (h : IsClassTwo G) (c : PEC G (Fin G.maxDegree)) :
    ¬ ∀ u v, G.Adj u v → c.col u v ≠ none :=
  fun htot => h ⟨c.lineGraphColoring htot⟩
structure IsColMinus {k : ℕ} (c : PEC G (Fin k)) (a b : V) : Prop where
  adj : G.Adj a b
  uncol : c.col a b = none
  total : ∀ u v, G.Adj u v → s(u, v) ≠ s(a, b) → c.col u v ≠ none
noncomputable def missing {k : ℕ} (c : PEC G (Fin k)) (v : V) : Finset (Fin k) :=
  by classical exact univ.filter fun γ => c.IsFree v γ
theorem mem_missing {k : ℕ} {c : PEC G (Fin k)} {v : V} {γ : Fin k} :
    γ ∈ missing c v ↔ c.IsFree v γ := by
  classical
  simp [missing]
def Elementary {k : ℕ} (c : PEC G (Fin k)) (X : Set V) : Prop :=
  ∀ u ∈ X, ∀ v ∈ X, u ≠ v → ∀ γ, c.IsFree u γ → ¬ c.IsFree v γ
theorem exists_colMinus_of_colorable {a b : V} (hab : G.Adj a b) {k : ℕ}
    (hcol : (G.deleteEdges {s(a, b)}).lineGraph.Colorable k) :
    ∃ c : PEC G (Fin k), IsColMinus c a b := by
  classical
  obtain ⟨C⟩ := hcol
  have hmem : ∀ {u v}, G.Adj u v → s(u, v) ≠ s(a, b) →
      s(u, v) ∈ (G.deleteEdges {s(a, b)}).edgeSet := fun huv hne => by
    rw [SimpleGraph.edgeSet_deleteEdges]
    exact ⟨huv, hne⟩
  let col : V → V → Option (Fin k) := fun u v =>
    if h : G.Adj u v ∧ s(u, v) ≠ s(a, b) then some (C ⟨s(u, v), hmem h.1 h.2⟩) else none
  have hcol_symm : ∀ u v, col u v = col v u := by
    intro u v
    simp only [col]
    by_cases h : G.Adj u v ∧ s(u, v) ≠ s(a, b)
    · have h' : G.Adj v u ∧ s(v, u) ≠ s(a, b) := ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
      rw [dif_pos h, dif_pos h']
      congr 2
      exact Subtype.ext Sym2.eq_swap
    · have h' : ¬ (G.Adj v u ∧ s(v, u) ≠ s(a, b)) := fun h' =>
        h ⟨h'.1.symm, by rw [Sym2.eq_swap]; exact h'.2⟩
      rw [dif_neg h, dif_neg h']
  refine ⟨⟨col, hcol_symm, fun {u v γ} h => ?_, fun {u v w γ} h1 h2 => ?_⟩, ⟨hab, ?_, ?_⟩⟩
  · simp only [col] at h
    split_ifs at h with hh
    exact hh.1
  · simp only [col] at h1 h2
    split_ifs at h1 h2 with hv hw
    by_contra hne
    have hadj : (G.deleteEdges {s(a, b)}).lineGraph.Adj ⟨s(u, v), hmem hv.1 hv.2⟩
        ⟨s(u, w), hmem hw.1 hw.2⟩ := by
      rw [lineGraph_adj_iff_exists]
      refine ⟨fun h => hne ?_, u, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
      rcases Sym2.eq_iff.1 (congrArg Subtype.val h) with ⟨-, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
    exact C.valid hadj (Option.some_injective _ (h1.trans h2.symm))
  · show col a b = none
    simp only [col]
    rw [dif_neg (fun h => h.2 rfl)]
  · intro u v huv hne
    show col u v ≠ none
    simp only [col]
    rw [dif_pos ⟨huv, hne⟩]
    exact Option.some_ne_none _
end Overfull
namespace Overfull
open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
structure IsMultifan {k : ℕ} (c : PEC G (Fin k)) (x : V) (L : ℕ) (y : ℕ → V) : Prop where
  pos : 0 < L
  uncol : c.col x (y 0) = none
  adj : ∀ i < L, G.Adj x (y i)
  inj : ∀ i < L, ∀ j < L, y i = y j → i = j
  step : ∀ i, 0 < i → i < L → ∃ j < i, ∃ γ, c.col x (y i) = some γ ∧ c.IsFree (y j) γ
theorem IsMultifan.pfx {k : ℕ} {c : PEC G (Fin k)} {x : V} {L m : ℕ} {y : ℕ → V}
    (hF : IsMultifan c x L y) (hm : m ≤ L) (hm0 : 0 < m) : IsMultifan c x m y :=
  ⟨hm0, hF.uncol, fun i hi => hF.adj i (by omega),
    fun i hi j hj h => hF.inj i (by omega) j (by omega) h,
    fun i hi hi' => hF.step i hi (by omega)⟩
theorem IsMultifan.exists_linear {k : ℕ} {c : PEC G (Fin k)} {x : V} {L : ℕ} {y : ℕ → V}
    (hF : IsMultifan c x L y) :
    ∀ q < L, ∃ n f, c.IsFan x (y 0) n f ∧ f n = y q ∧ ∀ i ≤ n, ∃ j ≤ q, f i = y j := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro hq
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · refine ⟨0, fun _ => y 0, ⟨rfl, hF.uncol, fun i _ => hF.adj 0 hF.pos, ?_, ?_⟩, rfl,
        fun i _ => ⟨0, le_rfl, rfl⟩⟩
      · intro i hi j hj _
        omega
      · intro i hi
        omega
    · obtain ⟨j, hjq, γ, hγ, hfree⟩ := hF.step q hq0 hq
      obtain ⟨n, f, hfan, hfn, hmem⟩ := ih j hjq (by omega)
      refine ⟨n + 1, fun i => if i ≤ n then f i else y q, ⟨?_, hfan.uncoloured, ?_, ?_, ?_⟩,
        by simp, ?_⟩
      · simp [hfan.start]
      · intro i hi
        by_cases h : i ≤ n
        · simp only [h, if_true]
          exact hfan.adj i h
        · simp only [h, if_false]
          exact hF.adj q hq
      · intro i hi i' hi' h
        by_cases h1 : i ≤ n <;> by_cases h2 : i' ≤ n <;> simp only [h1, h2, if_true, if_false] at h
        · exact hfan.inj i h1 i' h2 h
        · obtain ⟨j', hj', hfj⟩ := hmem i h1
          rw [hfj] at h
          have := hF.inj j' (by omega) q hq h
          omega
        · obtain ⟨j', hj', hfj⟩ := hmem i' h2
          rw [hfj] at h
          have := hF.inj q hq j' (by omega) h
          omega
        · omega
      · intro i hi
        by_cases h : i + 1 ≤ n
        · obtain ⟨δ, hδ, hδf⟩ := hfan.step i (by omega)
          refine ⟨δ, ?_, ?_⟩
          · simp only [h, if_true]
            exact hδ
          · simp only [show i ≤ n by omega, if_true]
            exact hδf
        · have hin : i = n := by omega
          subst hin
          refine ⟨γ, ?_, ?_⟩
          · simp only [h, if_false]
            exact hγ
          · simp only [le_refl, if_true, hfn]
            exact hfree
      · intro i hi
        by_cases h : i ≤ n
        · obtain ⟨j', hj', hfj⟩ := hmem i h
          exact ⟨j', by omega, by simp only [h, if_true]; exact hfj⟩
        · exact ⟨q, le_rfl, by simp [h]⟩
theorem IsMultifan.not_common_x (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {x : V}
    {L : ℕ} {y : ℕ → V} (hcm : IsColMinus c x (y 0)) (hF : IsMultifan c x L y) {q : ℕ}
    (hq : q < L) {γ : Fin G.maxDegree} (hx : c.IsFree x γ) (hy : c.IsFree (y q) γ) : False := by
  obtain ⟨n, f, hfan, hfn, -⟩ := hF.exists_linear q hq
  obtain ⟨c', hext, hcol⟩ := fan_rotate x (y 0) f n c γ hfan hx (hfn ▸ hy)
  refine not_total_of_classTwo hG c' fun u v huv => ?_
  by_cases h : s(u, v) = s(x, y 0)
  · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcol
    · rw [c'.col_symm]
      exact hcol
  · exact hext u v (hcm.total u v huv h)
theorem IsColMinus.exists_free_left {c : PEC G (Fin G.maxDegree)} {a b : V}
    (hcm : IsColMinus c a b) : ∃ γ, c.IsFree a γ := by
  classical
  by_contra hcon
  push Not at hcon
  simp only [IsFree, not_forall, not_not] at hcon
  choose g hg using hcon
  have hmem : ∀ γ ∈ (univ : Finset (Fin G.maxDegree)), g γ ∈ (G.neighborFinset a).erase b := by
    intro γ _
    refine mem_erase.2 ⟨fun h => ?_, (mem_neighborFinset _ _ _).2 (c.col_adj (hg γ))⟩
    have := hg γ
    rw [h, hcm.uncol] at this
    simp at this
  have hinj : Set.InjOn g (univ : Finset (Fin G.maxDegree)) := by
    intro γ₁ _ γ₂ _ h
    exact Option.some_injective _ (by rw [← hg γ₁, ← hg γ₂, h])
  have hcard := card_le_card_of_injOn g hmem hinj
  rw [card_univ, Fintype.card_fin, card_erase_of_mem ((mem_neighborFinset _ _ _).2 hcm.adj),
    card_neighborFinset_eq_degree] at hcard
  have := G.degree_le_maxDegree a
  have : 0 < G.degree a := G.degree_pos_iff_exists_adj a |>.2 ⟨b, hcm.adj⟩
  omega
theorem kempeSwap_isColMinus {c : PEC G (Fin G.maxDegree)} {x z : V} {α β : Fin G.maxDegree}
    (hcm : IsColMinus c x z) {w : V} (hxw : ¬ (c.kempeGraph α β).Reachable w x) :
    IsColMinus (c.kempeSwap α β w) x z :=
  ⟨hcm.adj, by rw [kempeSwap_col, kempeSwapFun_of_not_reachable c α β hxw z, hcm.uncol],
    fun u v huv hne => extends_kempeSwap c α β w u v (hcm.total u v huv hne)⟩
theorem IsMultifan.kempeSwap {c : PEC G (Fin G.maxDegree)} {x : V} {m : ℕ} {y : ℕ → V}
    (hF : IsMultifan c x m y) {α β : Fin G.maxDegree}
    (hxw : ¬ (c.kempeGraph α β).Reachable (y (m - 1)) x)
    (hprev : ∀ j < m - 1, (c.kempeGraph α β).Reachable (y (m - 1)) (y j) →
      ¬ c.IsFree (y j) α ∧ ¬ c.IsFree (y j) β) :
    IsMultifan (c.kempeSwap α β (y (m - 1))) x m y := by
  have hcolx : ∀ v, (c.kempeSwap α β (y (m - 1))).col x v = c.col x v := fun v => by
    rw [kempeSwap_col, kempeSwapFun_of_not_reachable c α β hxw v]
  refine ⟨hF.pos, by rw [hcolx]; exact hF.uncol, hF.adj, hF.inj, fun i hi0 hi => ?_⟩
  obtain ⟨j, hji, γ, hγ, hfree⟩ := hF.step i hi0 hi
  refine ⟨j, hji, γ, by rw [hcolx]; exact hγ, ?_⟩
  by_cases hr : (c.kempeGraph α β).Reachable (y (m - 1)) (y j)
  · rw [isFree_kempeSwap_of_reachable c α β hr]
    obtain ⟨hα, hβ⟩ := hprev j (by omega) hr
    have hγα : γ ≠ α := fun h => hα (h ▸ hfree)
    have hγβ : γ ≠ β := fun h => hβ (h ▸ hfree)
    rw [Equiv.swap_apply_of_ne_of_ne hγα hγβ]
    exact hfree
  · rw [isFree_kempeSwap_of_not_reachable c α β hr]
    exact hfree
theorem not_three_linked {k : ℕ} (c : PEC G (Fin k)) {α β : Fin k} {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : c.IsFree u α ∨ c.IsFree u β) (hv : c.IsFree v α ∨ c.IsFree v β)
    (hw : c.IsFree w α ∨ c.IsFree w β)
    (h1 : (c.kempeGraph α β).Reachable u v) (h2 : (c.kempeGraph α β).Reachable u w) : False := by
  classical
  have hd : ∀ z, (c.kempeGraph α β).degree z ≤ 2 := fun z => by
    convert c.kempe_degree_le_two α β z
  have d1 : ∀ {z}, (c.IsFree z α ∨ c.IsFree z β) → (c.kempeGraph α β).degree z ≤ 1 := by
    rintro z (h | h)
    · convert c.kempe_degree_le_one_of_isFree (Or.inl rfl) h
    · convert c.kempe_degree_le_one_of_isFree (Or.inr rfl) h
  exact no_three_endpoints hd huv huw hvw (d1 hu) (d1 hv) (d1 hw) h1 h2
theorem multifan_elementary (hG : IsClassTwo G) :
    ∀ (L : ℕ) (c : PEC G (Fin G.maxDegree)) (x : V) (y : ℕ → V), IsColMinus c x (y 0) →
      IsMultifan c x L y →
        (∀ i < L, ∀ γ, c.IsFree x γ → ¬ c.IsFree (y i) γ) ∧
        (∀ i < L, ∀ j < L, i ≠ j → ∀ γ, c.IsFree (y i) γ → ¬ c.IsFree (y j) γ) ∧
        (∀ i < L, ∀ α β, c.IsFree x α → c.IsFree (y i) β →
          (c.kempeGraph α β).Reachable x (y i)) := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro c x y hcm hF
    have hA : ∀ i < L, ∀ γ, c.IsFree x γ → ¬ c.IsFree (y i) γ :=
      fun i hi γ hx hy => hF.not_common_x hG hcm hi hx hy
    have hA' : ∀ i < L, ∀ j < L, i ≠ j → ∀ γ, c.IsFree (y i) γ → ¬ c.IsFree (y j) γ := by
      have key : ∀ i < L, ∀ j < i, ∀ γ, c.IsFree (y i) γ → ¬ c.IsFree (y j) γ := by
        intro i hi j hji γ hyi hyj
        obtain ⟨β, hβ⟩ := hcm.exists_free_left
        have hβγ : β ≠ γ := fun h => hA j (by omega) γ (h ▸ hβ) hyj
        have hFi := hF.pfx (m := i) (by omega) (by omega)
        obtain ⟨hAi, hA'i, hBi⟩ := ih i hi c x y hcm hFi
        have hlink : (c.kempeGraph β γ).Reachable x (y j) := hBi j hji β γ hβ hyj
        have hxi : x ≠ y i := (hF.adj i hi).ne
        have hxj : x ≠ y j := (hF.adj j (by omega)).ne
        have hji' : y j ≠ y i := fun h => by
          have := hF.inj j (by omega) i hi h
          omega
        have hnr : ¬ (c.kempeGraph β γ).Reachable (y i) x := fun h =>
          not_three_linked c hxj hxi hji' (Or.inl hβ) (Or.inr hyj) (Or.inr hyi) hlink h.symm
        have hFi1 := hF.pfx (m := i + 1) (by omega) (by omega)
        have hsw := hFi1.kempeSwap (α := β) (β := γ) (by simpa using hnr) (by
          intro q hq hr
          simp only [Nat.add_sub_cancel] at hr hq
          refine ⟨hAi q hq β hβ, fun hqγ => ?_⟩
          by_cases hqj : q = j
          · subst hqj
            exact hnr (hr.trans hlink.symm)
          · exact hA'i q hq j hji hqj γ hqγ hyj)
        simp only [Nat.add_sub_cancel] at hsw
        have hcm' := kempeSwap_isColMinus (α := β) (β := γ) hcm (w := y i) hnr
        have hx' : (c.kempeSwap β γ (y i)).IsFree x β := by
          rw [isFree_kempeSwap_of_not_reachable c β γ (fun h => hnr h)]
          exact hβ
        have hyi' : (c.kempeSwap β γ (y i)).IsFree (y i) β := by
          rw [isFree_kempeSwap_of_reachable c β γ (Reachable.refl _), Equiv.swap_apply_left]
          exact hyi
        exact hsw.not_common_x hG hcm' (Nat.lt_succ_self i) hx' hyi'
      intro i hi j hj hij γ h1 h2
      rcases lt_or_gt_of_ne hij with h | h
      · exact key j hj i h γ h2 h1
      · exact key i hi j h γ h1 h2
    refine ⟨hA, hA', fun i hi α β hα hβ => ?_⟩
    by_contra hnr
    have hαβ : α ≠ β := fun h => hA i hi α hα (h ▸ hβ)
    have hnr' : ¬ (c.kempeGraph α β).Reachable (y i) x := fun h => hnr h.symm
    have hFi1 := hF.pfx (m := i + 1) (by omega) (by omega)
    have hsw := hFi1.kempeSwap (α := α) (β := β) (by simpa using hnr') (by
      intro q hq _
      simp only [Nat.add_sub_cancel] at hq
      exact ⟨hA q (by omega) α hα, fun hq' => hA' q (by omega) i hi (by omega) β hq' hβ⟩)
    simp only [Nat.add_sub_cancel] at hsw
    have hcm' := kempeSwap_isColMinus (α := α) (β := β) hcm (w := y i) hnr'
    have hx' : (c.kempeSwap α β (y i)).IsFree x α := by
      rw [isFree_kempeSwap_of_not_reachable c α β hnr']
      exact hα
    have hyi' : (c.kempeSwap α β (y i)).IsFree (y i) α := by
      rw [isFree_kempeSwap_of_reachable c α β (Reachable.refl _), Equiv.swap_apply_left]
      exact hβ
    exact hsw.not_common_x hG hcm' (Nat.lt_succ_self i) hx' hyi'
end Overfull
namespace Overfull
open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
noncomputable def colNbrs {k : ℕ} (c : PEC G (Fin k)) (v : V) : Finset V :=
  by classical exact (G.neighborFinset v).filter fun u => c.col v u ≠ none
theorem card_missing_add_colNbrs {k : ℕ} (c : PEC G (Fin k)) (v : V) :
    #(missing c v) + #(colNbrs c v) = k := by
  classical
  have hpres : #(univ.filter fun γ : Fin k => ¬ c.IsFree v γ) = #(colNbrs c v) := by
    symm
    refine card_bij (fun u hu => (c.col v u).get (Option.isSome_iff_ne_none.2
      (by simp only [colNbrs, mem_filter] at hu; exact hu.2))) (fun u hu => ?_) ?_ ?_
    · simp only [mem_filter, mem_univ, true_and, IsFree, not_forall, not_not]
      exact ⟨u, by simp⟩
    · intro u hu u' hu' h
      have h1 := Option.some_get (Option.isSome_iff_ne_none.2
        (by simp only [colNbrs, mem_filter] at hu; exact hu.2))
      have h2 := Option.some_get (Option.isSome_iff_ne_none.2
        (by simp only [colNbrs, mem_filter] at hu'; exact hu'.2))
      rw [h] at h1
      exact c.col_proper h1.symm h2.symm
    · intro γ hγ
      simp only [mem_filter, mem_univ, true_and, IsFree, not_forall, not_not] at hγ
      obtain ⟨u, hu⟩ := hγ
      refine ⟨u, ?_, by simp [hu]⟩
      simp only [colNbrs, mem_filter, mem_neighborFinset]
      exact ⟨c.col_adj hu, by rw [hu]; exact Option.some_ne_none _⟩
  rw [← hpres, missing, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
theorem IsColMinus.card_colNbrs {k : ℕ} {c : PEC G (Fin k)} {a b : V} (hcm : IsColMinus c a b)
    (v : V) : #(colNbrs c v) + (if v = a ∨ v = b then 1 else 0) = G.degree v := by
  classical
  rw [← card_neighborFinset_eq_degree]
  split_ifs with hv
  · have hother : ∃ w, G.Adj v w ∧ c.col v w = none ∧
        colNbrs c v = (G.neighborFinset v).erase w := by
      rcases hv with rfl | rfl
      · refine ⟨b, hcm.adj, hcm.uncol, ?_⟩
        ext u
        simp only [colNbrs, mem_filter, mem_erase, mem_neighborFinset]
        constructor
        · rintro ⟨hu, hcol⟩
          exact ⟨fun h => hcol (h ▸ hcm.uncol), hu⟩
        · rintro ⟨hne, hu⟩
          exact ⟨hu, hcm.total _ _ hu (fun h => hne (by
            rcases Sym2.eq_iff.1 h with ⟨-, h⟩ | ⟨h1, -⟩
            · exact h
            · exact absurd h1 hcm.adj.ne))⟩
      · refine ⟨a, hcm.adj.symm, by rw [c.col_symm]; exact hcm.uncol, ?_⟩
        ext u
        simp only [colNbrs, mem_filter, mem_erase, mem_neighborFinset]
        constructor
        · rintro ⟨hu, hcol⟩
          exact ⟨fun h => hcol (by rw [h, c.col_symm]; exact hcm.uncol), hu⟩
        · rintro ⟨hne, hu⟩
          exact ⟨hu, hcm.total _ _ hu (fun h => hne (by
            rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨-, h⟩
            · exact absurd h1.symm hcm.adj.ne
            · exact h))⟩
    obtain ⟨w, hw, -, heq⟩ := hother
    rw [heq, card_erase_of_mem ((mem_neighborFinset _ _ _).2 hw)]
    have : 0 < #(G.neighborFinset v) := card_pos.2 ⟨w, (mem_neighborFinset _ _ _).2 hw⟩
    omega
  · push Not at hv
    rw [add_zero]
    congr 1
    ext u
    simp only [colNbrs, mem_filter, mem_neighborFinset, and_iff_left_iff_imp]
    intro hu
    refine hcm.total _ _ hu fun h => ?_
    rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact hv.1 h1
    · exact hv.2 h1
theorem IsMultifan.length_le {k : ℕ} {c : PEC G (Fin k)} {x : V} {L : ℕ} {y : ℕ → V}
    (hF : IsMultifan c x L y) : L ≤ Fintype.card V := by
  have := card_le_card_of_injOn (s := range L) (t := (univ : Finset V)) y
    (fun i _ => mem_univ _) (fun i hi j hj h => hF.inj i (by simpa using hi) j (by simpa using hj) h)
  simpa using this
theorem exists_maximal_multifan {k : ℕ} (c : PEC G (Fin k)) {x y₀ : V} (hadj : G.Adj x y₀)
    (huncol : c.col x y₀ = none) :
    ∃ L y, IsMultifan c x L y ∧ y 0 = y₀ ∧
      ∀ z, G.Adj x z → (∀ i < L, y i ≠ z) → ∀ γ, c.col x z = some γ → ∀ j < L,
        ¬ c.IsFree (y j) γ := by
  classical
  let P : ℕ → Prop := fun L => ∃ y : ℕ → V, IsMultifan c x L y ∧ y 0 = y₀
  have hP1 : P 1 := ⟨fun _ => y₀, ⟨Nat.one_pos, huncol, fun i _ => hadj,
    fun i hi j hj _ => by omega, fun i hi hi' => by omega⟩, rfl⟩
  set N := Fintype.card V
  have hN : 1 ≤ N := Fintype.card_pos_iff.2 ⟨x⟩
  have hspec : P (Nat.findGreatest P N) := Nat.findGreatest_spec hN hP1
  obtain ⟨y, hF, hy0⟩ := hspec
  refine ⟨_, y, hF, hy0, fun z hz hzF γ hγ j hj hfree => ?_⟩
  set L := Nat.findGreatest P N
  let y' : ℕ → V := fun i => if i = L then z else y i
  have hF' : IsMultifan c x (L + 1) y' := by
    refine ⟨Nat.succ_pos L, ?_, fun i hi => ?_, fun i hi i' hi' h => ?_, fun i hi0 hi => ?_⟩
    · simp only [y', show (0 : ℕ) ≠ L by have := hF.pos; omega, if_false]
      exact hF.uncol
    · by_cases h : i = L
      · simp only [y', h, ite_true]; exact hz
      · simp only [y', h, if_false]; exact hF.adj i (by omega)
    · by_cases h1 : i = L <;> by_cases h2 : i' = L <;> simp only [y', h1, h2, ite_true,
        if_false] at h
      · omega
      · exact absurd h.symm (hzF i' (by omega))
      · exact absurd h (hzF i (by omega))
      · exact hF.inj i (by omega) i' (by omega) h
    · by_cases h : i = L
      · refine ⟨j, by omega, γ, by simp only [y', h, ite_true]; exact hγ, ?_⟩
        simp only [y', show j ≠ L by omega, if_false]
        exact hfree
      · obtain ⟨j', hj', δ, hδ, hδf⟩ := hF.step i hi0 (by omega)
        refine ⟨j', hj', δ, by simp only [y', h, if_false]; exact hδ, ?_⟩
        simp only [y', show j' ≠ L by omega, if_false]
        exact hδf
  have hle : L + 1 ≤ N := hF'.length_le
  have := Nat.findGreatest_is_greatest (Nat.lt_succ_self L) hle
  exact this ⟨y', hF', by simp [y', show (0 : ℕ) ≠ L by have := hF.pos; omega, hy0]⟩
theorem val (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {x y₀ : V}
    (hcm : IsColMinus c x y₀) :
    G.maxDegree + 1 ≤ G.degree y₀ +
      #((G.neighborFinset x).filter fun z => z ≠ y₀ ∧ G.degree z = G.maxDegree) := by
  classical
  obtain ⟨L, y, hF, hy0, hmax⟩ := exists_maximal_multifan c hcm.adj hcm.uncol
  subst hy0
  obtain ⟨hA, hA', -⟩ := multifan_elementary hG L c x y hcm hF
  have hidx : ∀ p ∈ (range L).sigma fun j => missing c (y j),
      ∃ i ∈ (range L).erase 0, c.col x (y i) = some p.2 := by
    rintro ⟨j, γ⟩ hp
    simp only [mem_sigma, mem_range, mem_missing] at hp
    have hpres : ¬ c.IsFree x γ := fun h => hA j hp.1 γ h hp.2
    simp only [IsFree, not_forall, not_not] at hpres
    obtain ⟨z, hz⟩ := hpres
    by_cases hzF : ∀ i < L, y i ≠ z
    · exact absurd hp.2 (hmax z (c.col_adj hz) hzF γ hz j hp.1)
    · push Not at hzF
      obtain ⟨i, hi, rfl⟩ := hzF
      refine ⟨i, mem_erase.2 ⟨fun h0 => ?_, mem_range.2 hi⟩, hz⟩
      subst h0
      rw [hF.uncol] at hz
      simp at hz
  choose! idx hidxmem hidxcol using hidx
  have hinj : Set.InjOn idx ((range L).sigma fun j => missing c (y j) : Set _) := by
    rintro ⟨j, γ⟩ hp ⟨j', γ'⟩ hp' h
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_range, mem_missing] at hp hp'
    have hc1 := hidxcol ⟨j, γ⟩ (mem_sigma.2 ⟨mem_range.2 hp.1, mem_missing.2 hp.2⟩)
    have hc2 := hidxcol ⟨j', γ'⟩ (mem_sigma.2 ⟨mem_range.2 hp'.1, mem_missing.2 hp'.2⟩)
    simp only at h hc1 hc2
    rw [h, hc2] at hc1
    have hγ : γ' = γ := Option.some_injective _ hc1
    subst hγ
    by_cases hjj : j = j'
    · subst hjj; rfl
    · exact absurd hp'.2 (hA' j hp.1 j' hp'.1 hjj γ' hp.2)
  have hsum := card_le_card_of_injOn idx (fun p hp => hidxmem p hp) hinj
  rw [card_sigma, card_erase_of_mem (mem_range.2 hF.pos), card_range] at hsum
  have hmiss : ∀ j < L, #(missing c (y j)) + G.degree (y j) =
      G.maxDegree + (if j = 0 then 1 else 0) := by
    intro j hj
    have h1 := card_missing_add_colNbrs c (y j)
    have h2 := hcm.card_colNbrs (y j)
    have hx : y j ≠ x := (hF.adj j hj).ne.symm
    by_cases hj0 : j = 0
    · subst hj0
      simp only [ite_true, or_true] at h2 ⊢
      omega
    · have hy : y j ≠ y 0 := fun h => hj0 (hF.inj j hj 0 hF.pos h)
      simp only [hj0, hx, hy, if_false, or_self] at h2 ⊢
      omega
  have hdeg : ∀ j, G.degree (y j) ≤ G.maxDegree := fun j => G.degree_le_maxDegree _
  set E := (range L).erase 0
  set D := E.filter fun j => G.degree (y j) = G.maxDegree
  have hlow : #E - #D ≤ ∑ j ∈ E, #(missing c (y j)) := by
    have hge : ∀ j ∈ E, (if G.degree (y j) ≠ G.maxDegree then 1 else 0) ≤
        #(missing c (y j)) := by
      intro j hj
      simp only [E, mem_erase, mem_range] at hj
      have := hmiss j hj.2
      simp only [hj.1, if_false, add_zero] at this
      have := hdeg j
      split_ifs <;> omega
    have hs := sum_le_sum hge
    rw [sum_boole] at hs
    simp only [ne_eq] at hs
    have := card_filter_add_card_filter_not (s := E) (fun j => G.degree (y j) = G.maxDegree)
    simp only [D] at this ⊢
    push_cast at hs
    omega
  have hsplit : ∑ j ∈ range L, #(missing c (y j)) =
      #(missing c (y 0)) + ∑ j ∈ E, #(missing c (y j)) :=
    (add_sum_erase _ _ (mem_range.2 hF.pos)).symm
  have h0 := hmiss 0 hF.pos
  simp only [ite_true] at h0
  have hD : #D ≤ #((G.neighborFinset x).filter fun z => z ≠ y 0 ∧ G.degree z = G.maxDegree) := by
    refine card_le_card_of_injOn y (fun j hj => ?_) (fun i hi j hj h => ?_)
    · simp only [D, E, mem_filter, mem_erase, mem_range, coe_filter, Set.mem_ofPred_eq] at hj
      simp only [mem_filter, mem_neighborFinset, coe_filter, Set.mem_ofPred_eq]
      exact ⟨hF.adj j hj.1.2, fun h => hj.1.1 (hF.inj j hj.1.2 0 hF.pos h), hj.2⟩
    · simp only [D, E, coe_filter, mem_erase, mem_range, Set.mem_ofPred_eq] at hi hj
      exact hF.inj i hi.1.2 j hj.1.2 h
  have hEcard : #E = L - 1 := by
    rw [card_erase_of_mem (mem_range.2 hF.pos), card_range]
  have hDE : #D ≤ #E := card_filter_le _ _
  omega
end Overfull
namespace Overfull
open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem kempeSwap_col_of_ne {k : ℕ} (c : PEC G (Fin k)) (α β : Fin k) (w u v : V)
    {γ : Fin k} (hγ : c.col u v = some γ) (hα : γ ≠ α) (hβ : γ ≠ β) :
    (c.kempeSwap α β w).col u v = some γ := by
  rw [kempeSwap_col]
  by_cases hu : (c.kempeGraph α β).Reachable w u
  · rw [kempeSwapFun_of_reachable c α β hu v, hγ]
    simp [Equiv.swap_apply_of_ne_of_ne hα hβ]
  · rw [kempeSwapFun_of_not_reachable c α β hu v, hγ]
theorem kempeSwap_isFree_of_ne {k : ℕ} (c : PEC G (Fin k)) (α β : Fin k) (w v : V)
    {γ : Fin k} (hα : γ ≠ α) (hβ : γ ≠ β) :
    (c.kempeSwap α β w).IsFree v γ ↔ c.IsFree v γ := by
  by_cases hv : (c.kempeGraph α β).Reachable w v
  · rw [isFree_kempeSwap_of_reachable c α β hv, Equiv.swap_apply_of_ne_of_ne hα hβ]
  · exact isFree_kempeSwap_of_not_reachable c α β hv γ
end Overfull
namespace Overfull
open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
structure IsKierstead {k : ℕ} (c : PEC G (Fin k)) (L : ℕ) (y : ℕ → V) : Prop where
  two : 2 ≤ L
  uncol : c.col (y 0) (y 1) = none
  adj : ∀ i, i + 1 < L → G.Adj (y i) (y (i + 1))
  inj : ∀ i < L, ∀ j < L, y i = y j → i = j
  step : ∀ i, 1 ≤ i → i + 1 < L →
    ∃ j < i, ∃ γ, c.col (y i) (y (i + 1)) = some γ ∧ c.IsFree (y j) γ
theorem IsKierstead.pfx {k : ℕ} {c : PEC G (Fin k)} {L m : ℕ} {y : ℕ → V}
    (hK : IsKierstead c L y) (hm : m ≤ L) (h2 : 2 ≤ m) : IsKierstead c m y :=
  ⟨h2, hK.uncol, fun i hi => hK.adj i (by omega),
    fun i hi j hj h => hK.inj i (by omega) j (by omega) h,
    fun i h1 hi => hK.step i h1 (by omega)⟩
theorem IsColMinus.symm {k : ℕ} {c : PEC G (Fin k)} {a b : V} (hcm : IsColMinus c a b) :
    IsColMinus c b a :=
  ⟨hcm.adj.symm, by rw [c.col_symm]; exact hcm.uncol,
    fun u v huv hne => hcm.total u v huv (fun h => hne (h.trans Sym2.eq_swap))⟩
theorem IsColMinus.exists_free_right {c : PEC G (Fin G.maxDegree)} {a b : V}
    (hcm : IsColMinus c a b) : ∃ γ, c.IsFree b γ :=
  hcm.symm.exists_free_left
theorem exists_free_of_degree_lt (c : PEC G (Fin G.maxDegree)) {v : V}
    (h : G.degree v < G.maxDegree) : ∃ γ, c.IsFree v γ := by
  have h1 := card_missing_add_colNbrs c v
  have h2 : #(colNbrs c v) ≤ G.degree v := by
    rw [← card_neighborFinset_eq_degree]
    classical
    exact card_le_card (filter_subset _ _)
  obtain ⟨γ, hγ⟩ : (missing c v).Nonempty := by
    rw [← card_pos]
    omega
  exact ⟨γ, mem_missing.1 hγ⟩
theorem isFree_setEdge_old {k : ℕ} (c : PEC G (Fin k)) {u v : V} (θ : Fin k) (hadj : G.Adj u v)
    (hu : c.IsFree u θ) (hv : c.IsFree v θ) {γ : Fin k} (hγ : c.col u v = some γ) :
    (c.setEdge θ hadj hu hv).IsFree u γ := by
  intro w hw
  by_cases hwv : w = v
  · subst hwv
    rw [setEdge_col, updFun_left] at hw
    have : θ = γ := Option.some_injective _ hw
    subst this
    exact hu w hγ
  · rw [setEdge_col, updFun_of_ne] at hw
    · exact hwv (c.col_proper hw hγ)
    · rintro (⟨-, h⟩ | ⟨rfl, rfl⟩)
      · exact hwv h
      · exact hadj.ne rfl
theorem kempeSwap_col_none {k : ℕ} (c : PEC G (Fin k)) (θ δ : Fin k) (w : V) {u v : V}
    (h : c.col u v = none) : (c.kempeSwap θ δ w).col u v = none := by
  simp only [kempeSwap_col, kempeSwapFun]
  split_ifs <;> simp [h]
theorem kierstead_elementary (hG : IsClassTwo G) :
    ∀ (L : ℕ) (c : PEC G (Fin G.maxDegree)) (y : ℕ → V), IsColMinus c (y 0) (y 1) →
      IsKierstead c L y → (∀ m, 2 ≤ m → m + 1 < L → G.degree (y m) < G.maxDegree) →
      ∀ i j, i < j → j < L → ∀ θ, c.IsFree (y i) θ → ¬ c.IsFree (y j) θ := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro c y hcm hK hdeg i j hij hj θ hθi hθj
    by_cases hjL : j + 1 < L
    · exact ih (j + 1) (by omega) c y hcm (hK.pfx (by omega) (by omega))
        (fun m h2 hm => hdeg m h2 (by omega)) i j hij (by omega) θ hθi hθj
    have hjeq : j = L - 1 := by omega
    subst hjeq
    suffices H : ∀ d (c : PEC G (Fin G.maxDegree)) i, IsColMinus c (y 0) (y 1) →
        IsKierstead c L y → L - 1 - i = d → i < L - 1 → ∀ θ, c.IsFree (y i) θ →
        c.IsFree (y (L - 1)) θ → False from H _ c i hcm hK rfl hij θ hθi hθj
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ihd =>
      intro c i hcm hK hd hi θ hθi hθj
      have hpre : ∀ a b, a < b → b < L - 1 → ∀ γ, c.IsFree (y a) γ → ¬ c.IsFree (y b) γ := by
        intro a b hab hb γ
        exact ih (L - 1) (by omega) c y hcm (hK.pfx (by omega) (by omega))
          (fun m h2 hm => hdeg m h2 (by omega)) a b hab hb γ
      have huniq : ∀ a b, a < L - 1 → b < L - 1 → ∀ γ, c.IsFree (y a) γ → c.IsFree (y b) γ →
          a = b := by
        intro a b ha hb γ h1 h2
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact hpre a b h hb γ h1 h2
        · exact hpre b a h ha γ h2 h1
      by_cases hadjc : i + 2 = L
      ·
        have hiL : i + 1 = L - 1 := by omega
        rw [← hiL] at hθj
        by_cases hi0 : i = 0
        · subst hi0
          refine not_total_of_classTwo hG (c.setEdge θ hcm.adj hθi hθj) fun u v huv => ?_
          by_cases h : s(u, v) = s(y 0, y 1)
          · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp
            · rw [PEC.col_symm]; simp
          · exact extends_setEdge c θ hcm.adj hθi hθj u v (hcm.total u v huv h)
        · obtain ⟨m, hmi, γ, hγ, hγm⟩ := hK.step i (by omega) (by omega)
          have hadj := hK.adj i (by omega)
          set c' := c.setEdge θ hadj hθi hθj
          have hne0 : ∀ a b, a + 1 ≤ i → ¬ ((y a = y i ∧ y b = y (i + 1)) ∨
              (y a = y (i + 1) ∧ y b = y i)) := by
            intro a b ha h
            rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
            · have := hK.inj a (by omega) i (by omega) h1; omega
            · have := hK.inj a (by omega) (i + 1) (by omega) h1; omega
          have hcm' : IsColMinus c' (y 0) (y 1) := by
            refine ⟨hcm.adj, ?_, fun u v huv hne => extends_setEdge c θ hadj hθi hθj u v
              (hcm.total u v huv hne)⟩
            show updFun c.col (y i) (y (i + 1)) (some θ) (y 0) (y 1) = none
            rw [updFun_of_ne _ (hne0 0 1 (by omega)), hcm.uncol]
          have hK' : IsKierstead c' (i + 1) y := by
            refine ⟨by omega, hcm'.uncol, fun a ha => hK.adj a (by omega),
              fun a ha b hb h => hK.inj a (by omega) b (by omega) h, fun a h1 ha => ?_⟩
            obtain ⟨b, hb, δ, hδ, hδf⟩ := hK.step a h1 (by omega)
            refine ⟨b, hb, δ, ?_, ?_⟩
            · show updFun c.col (y i) (y (i + 1)) (some θ) (y a) (y (a + 1)) = some δ
              rw [updFun_of_ne _ (hne0 a (a + 1) (by omega)), hδ]
            · rw [isFree_setEdge_of_ne c θ hadj hθi hθj
                (fun h => by have := hK.inj b (by omega) i (by omega) h; omega)
                (fun h => by have := hK.inj b (by omega) (i + 1) (by omega) h; omega)]
              exact hδf
          refine ih (i + 1) (by omega) c' y hcm' hK' (fun m h2 hm => hdeg m h2 (by omega))
            m i hmi (by omega) γ ?_ (isFree_setEdge_old c θ hadj hθi hθj hγ)
          rw [isFree_setEdge_of_ne c θ hadj hθi hθj
            (fun h => by have := hK.inj m (by omega) i (by omega) h; omega)
            (fun h => by have := hK.inj m (by omega) (i + 1) (by omega) h; omega)]
          exact hγm
      ·
        have hδex : ∃ δ, c.IsFree (y (i + 1)) δ := by
          by_cases h1 : i + 1 = 1
          · rw [h1]; exact hcm.exists_free_right
          · exact exists_free_of_degree_lt c (hdeg (i + 1) (by omega) (by omega))
        obtain ⟨δ, hδ⟩ := hδex
        have hδθ : δ ≠ θ := fun h => hpre i (i + 1) (by omega) (by omega) θ hθi (h ▸ hδ)
        set K := c.kempeGraph θ δ
        set w := y (i + 1)
        set c' := c.kempeSwap θ δ w
        have hcm' : IsColMinus c' (y 0) (y 1) :=
          ⟨hcm.adj, kempeSwap_col_none c θ δ w hcm.uncol,
            fun u v huv hne => extends_kempeSwap c θ δ w u v (hcm.total u v huv hne)⟩
        have hθw : c'.IsFree w θ := by
          rw [isFree_kempeSwap_of_reachable c θ δ (Reachable.refl _), Equiv.swap_apply_left]
          exact hδ
        by_cases hr : K.Reachable w (y i)
        ·
          have hθi' : c'.IsFree (y i) δ := by
            rw [isFree_kempeSwap_of_reachable c θ δ hr, Equiv.swap_apply_right]
            exact hθi
          have hlast : ¬ K.Reachable w (y (L - 1)) := by
            intro h
            exact not_three_linked c (u := w) (v := y i) (w := y (L - 1))
              (fun h' => by have := hK.inj (i + 1) (by omega) i (by omega) h'; omega)
              (fun h' => by have := hK.inj (i + 1) (by omega) (L - 1) (by omega) h'; omega)
              (fun h' => by have := hK.inj i (by omega) (L - 1) (by omega) h'; omega)
              (Or.inr hδ) (Or.inl hθi) (Or.inl hθj) hr h
          have hK' : IsKierstead c' L y := by
            refine ⟨hK.two, hcm'.uncol, hK.adj, hK.inj, fun m h1 hm => ?_⟩
            obtain ⟨l, hl, γ, hγ, hγf⟩ := hK.step m h1 hm
            by_cases hγθ : γ = θ
            · subst hγθ
              have hli : l = i := huniq l i (by omega) (by omega) _ hγf hθi
              subst hli
              by_cases hym : K.Reachable w (y m)
              · refine ⟨l, hl, δ, ?_, hθi'⟩
                rw [kempeSwap_col, kempeSwapFun_of_reachable c _ δ hym, hγ]
                simp
              · have hm1 : l + 1 < m := by
                  rcases Nat.lt_or_ge (l + 1) m with h | h
                  · exact h
                  · exact absurd (by have : m = l + 1 := by omega
                                     rw [this]) hym
                refine ⟨l + 1, hm1, γ, ?_, hθw⟩
                rw [kempeSwap_col, kempeSwapFun_of_not_reachable c γ δ hym, hγ]
            · by_cases hγδ : γ = δ
              · subst hγδ
                have hli : l = i + 1 := huniq l (i + 1) (by omega) (by omega) _ hγf hδ
                subst hli
                by_cases hym : K.Reachable w (y m)
                · refine ⟨i + 1, hl, θ, ?_, hθw⟩
                  rw [kempeSwap_col, kempeSwapFun_of_reachable c θ γ hym, hγ]
                  simp
                · refine ⟨i, by omega, γ, ?_, hθi'⟩
                  rw [kempeSwap_col, kempeSwapFun_of_not_reachable c θ γ hym, hγ]
              · exact ⟨l, hl, γ, kempeSwap_col_of_ne c θ δ w _ _ hγ hγθ hγδ,
                  (kempeSwap_isFree_of_ne c θ δ w _ hγθ hγδ).2 hγf⟩
          refine ihd (L - 1 - (i + 1)) (by omega) c' (i + 1) hcm' hK' rfl (by omega) θ hθw ?_
          rw [isFree_kempeSwap_of_not_reachable c θ δ hlast]
          exact hθj
        ·
          have hK' : IsKierstead c' (i + 2) y := by
            refine ⟨by omega, hcm'.uncol, fun a ha => hK.adj a (by omega),
              fun a ha b hb h => hK.inj a (by omega) b (by omega) h, fun m h1 hm => ?_⟩
            obtain ⟨l, hl, γ, hγ, hγf⟩ := hK.step m h1 (by omega)
            have hγθ : γ ≠ θ := fun h => by
              have := huniq l i (by omega) (by omega) γ hγf (h ▸ hθi); omega
            have hγδ : γ ≠ δ := fun h => by
              have := huniq l (i + 1) (by omega) (by omega) γ hγf (h ▸ hδ); omega
            exact ⟨l, hl, γ, kempeSwap_col_of_ne c θ δ w _ _ hγ hγθ hγδ,
              (kempeSwap_isFree_of_ne c θ δ w _ hγθ hγδ).2 hγf⟩
          refine ih (i + 2) (by omega) c' y hcm' hK' (fun m h2 hm => hdeg m h2 (by omega))
            i (i + 1) (by omega) (by omega) θ ?_ hθw
          rw [isFree_kempeSwap_of_not_reachable c θ δ hr]
          exact hθi
end Overfull
namespace Overfull
open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
def unsetEdge {k : ℕ} (c : PEC G (Fin k)) (x y : V) : PEC G (Fin k) where
  col := updFun c.col x y none
  col_symm u v := by
    unfold updFun
    by_cases h : (u = x ∧ v = y) ∨ (u = y ∧ v = x)
    · rw [if_pos h, if_pos (by tauto)]
    · rw [if_neg h, if_neg (by tauto), c.col_symm]
  col_adj := fun {u v γ} h => by
    unfold updFun at h
    split_ifs at h
    exact c.col_adj h
  col_proper := fun {u v w γ} h1 h2 => by
    unfold updFun at h1 h2
    split_ifs at h1 h2
    exact c.col_proper h1 h2
theorem unsetEdge_col_of_ne {k : ℕ} (c : PEC G (Fin k)) {x y u v : V}
    (h : ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))) : (unsetEdge c x y).col u v = c.col u v :=
  updFun_of_ne _ h
theorem unsetEdge_col_self {k : ℕ} (c : PEC G (Fin k)) (x y : V) :
    (unsetEdge c x y).col x y = none :=
  updFun_left _
theorem isFree_unsetEdge_of_ne {k : ℕ} (c : PEC G (Fin k)) {x y w : V} (hwx : w ≠ x)
    (hwy : w ≠ y) (γ : Fin k) : (unsetEdge c x y).IsFree w γ ↔ c.IsFree w γ := by
  constructor <;> intro h u hu
  · exact h u (by rw [unsetEdge_col_of_ne c (by tauto)]; exact hu)
  · exact h u (by rw [unsetEdge_col_of_ne c (by tauto)] at hu; exact hu)
theorem isFree_unsetEdge_left {k : ℕ} (c : PEC G (Fin k)) {x y : V} (hxy : x ≠ y) {δ : Fin k}
    (hδ : c.col x y = some δ) (γ : Fin k) :
    (unsetEdge c x y).IsFree x γ ↔ γ = δ ∨ c.IsFree x γ := by
  constructor
  · intro h
    by_cases hγ : γ = δ
    · exact Or.inl hγ
    · refine Or.inr fun u hu => ?_
      by_cases huy : u = y
      · subst huy
        exact hγ (Option.some_injective _ (hu.symm.trans hδ))
      · exact h u (by rw [unsetEdge_col_of_ne c (by tauto)]; exact hu)
  · rintro (rfl | h) u hu
    · by_cases huy : u = y
      · subst huy
        rw [unsetEdge_col_self] at hu
        cases hu
      · rw [unsetEdge_col_of_ne c (by tauto)] at hu
        exact huy (c.col_proper hu hδ)
    · by_cases huy : u = y
      · subst huy
        rw [unsetEdge_col_self] at hu
        cases hu
      · rw [unsetEdge_col_of_ne c (by tauto)] at hu
        exact h u hu
theorem isFree_unsetEdge_right {k : ℕ} (c : PEC G (Fin k)) {x y : V} (hxy : x ≠ y) {δ : Fin k}
    (hδ : c.col x y = some δ) (γ : Fin k) :
    (unsetEdge c x y).IsFree y γ ↔ γ = δ ∨ c.IsFree y γ := by
  have h' : (unsetEdge c x y) = (unsetEdge c y x) := by
    cases c
    simp only [unsetEdge, PEC.mk.injEq]
    funext u v
    unfold updFun
    by_cases h : (u = x ∧ v = y) ∨ (u = y ∧ v = x)
    · rw [if_pos h, if_pos (by tauto)]
    · rw [if_neg h, if_neg (by tauto)]
  rw [h']
  exact isFree_unsetEdge_left c hxy.symm (by rw [c.col_symm]; exact hδ) γ
end Overfull
namespace Overfull
open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
structure IsK4 {k : ℕ} (c : PEC G (Fin k)) (a b u v : V) (δ γ : Fin k) : Prop where
  cm : IsColMinus c a b
  bu : c.col b u = some δ
  uv : c.col u v = some γ
  freeδ : c.IsFree a δ
  freeγ : c.IsFree a γ ∨ c.IsFree b γ
  au : a ≠ u
  av : a ≠ v
  bv : b ≠ v
namespace IsK4
variable {k : ℕ} {c : PEC G (Fin k)} {a b u v : V} {δ γ : Fin k}
theorem adj_bu (h : IsK4 c a b u v δ γ) : G.Adj b u := c.col_adj h.bu
theorem adj_uv (h : IsK4 c a b u v δ γ) : G.Adj u v := c.col_adj h.uv
theorem ab (h : IsK4 c a b u v δ γ) : a ≠ b := h.cm.adj.ne
theorem bu_ne (h : IsK4 c a b u v δ γ) : b ≠ u := h.adj_bu.ne
theorem uv_ne (h : IsK4 c a b u v δ γ) : u ≠ v := h.adj_uv.ne
theorem δ_ne_γ (h : IsK4 c a b u v δ γ) : δ ≠ γ := by
  rintro rfl
  have h1 : c.col u b = some δ := by rw [c.col_symm]; exact h.bu
  exact h.bv (c.col_proper h1 h.uv)
theorem not_free_v_γ (h : IsK4 c a b u v δ γ) : ¬ c.IsFree v γ := fun hv =>
  hv u (by rw [c.col_symm]; exact h.uv)
end IsK4
theorem IsColMinus.kempeSwap {k : ℕ} {c : PEC G (Fin k)} {a b : V} (hcm : IsColMinus c a b)
    (α β : Fin k) (w : V) : IsColMinus (c.kempeSwap α β w) a b :=
  ⟨hcm.adj, kempeSwap_col_none c α β w hcm.uncol,
    fun x y hxy hne => extends_kempeSwap c α β w x y (hcm.total x y hxy hne)⟩
theorem kempeGraph_comm {k : ℕ} (c : PEC G (Fin k)) (α β : Fin k) :
    c.kempeGraph α β = c.kempeGraph β α := by
  ext x y
  simp only [kempeGraph_adj]
  tauto
theorem IsColMinus.ab_facts (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {a b : V}
    (hcm : IsColMinus c a b) :
    (∀ θ, c.IsFree a θ → ¬ c.IsFree b θ) ∧
    (∀ θ μ, c.IsFree a θ → c.IsFree b μ → (c.kempeGraph θ μ).Reachable a b) := by
  have hF : IsMultifan c b 1 (fun _ => a) :=
    ⟨Nat.one_pos, by rw [c.col_symm]; exact hcm.uncol, fun _ _ => hcm.adj.symm,
      fun i hi j hj _ => by omega, fun i hi hi' => by omega⟩
  obtain ⟨hA, -, hB⟩ := multifan_elementary hG 1 c b (fun _ => a) hcm.symm hF
  refine ⟨fun θ ha hb => hA 0 Nat.one_pos θ hb ha, fun θ μ ha hb => ?_⟩
  have := hB 0 Nat.one_pos μ θ hb ha
  rw [kempeGraph_comm]
  exact this.symm
theorem isFree_kempeSwap_of_linked {k : ℕ} (c : PEC G (Fin k)) {θ μ : Fin k} {a b w : V}
    (hab : (c.kempeGraph θ μ).Reachable a b) (ha : c.IsFree a θ ∨ c.IsFree a μ)
    (hb : c.IsFree b θ ∨ c.IsFree b μ) (hwa : w ≠ a) (hwb : w ≠ b) (hne : a ≠ b) (ε : Fin k) :
    (c.kempeSwap θ μ a).IsFree w ε ↔ c.IsFree w ε := by
  by_cases hr : (c.kempeGraph θ μ).Reachable a w
  · have hw : ¬ c.IsFree w θ ∧ ¬ c.IsFree w μ := by
      constructor <;> intro hw
      · exact not_three_linked c hne hwa.symm hwb.symm ha hb (Or.inl hw) hab hr
      · exact not_three_linked c hne hwa.symm hwb.symm ha hb (Or.inr hw) hab hr
    rw [isFree_kempeSwap_of_reachable c θ μ hr]
    by_cases h1 : ε = θ
    · subst h1
      rw [Equiv.swap_apply_left]
      exact ⟨fun h => absurd h hw.2, fun h => absurd h hw.1⟩
    by_cases h2 : ε = μ
    · subst h2
      rw [Equiv.swap_apply_right]
      exact ⟨fun h => absurd h hw.1, fun h => absurd h hw.2⟩
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  · exact isFree_kempeSwap_of_not_reachable c θ μ hr ε
theorem fan_bau (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {a b u : V} {δ : Fin G.maxDegree}
    (hcm : IsColMinus c a b) (hbu : c.col b u = some δ) (hδ : c.IsFree a δ) (hau : a ≠ u) :
    (∀ θ, c.IsFree a θ → ¬ c.IsFree u θ) ∧ (∀ θ, c.IsFree b θ → ¬ c.IsFree u θ) := by
  have hF : IsMultifan c b 2 (fun i => if i = 0 then a else u) := by
    refine ⟨by omega, by simp only [if_true]; rw [c.col_symm]; exact hcm.uncol,
      fun i hi => ?_, fun i hi j hj hij => ?_, fun i hi0 hi => ?_⟩
    · split_ifs
      · exact hcm.adj.symm
      · exact c.col_adj hbu
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · rfl
      · exact absurd hij (by simpa using hau)
      · exact absurd hij (by simpa using hau.symm)
      · rfl
    · refine ⟨0, hi0, δ, ?_, by simpa using hδ⟩
      simp only [show i ≠ 0 by omega, if_false]
      exact hbu
  obtain ⟨hA, hA', -⟩ := multifan_elementary hG 2 c b _ hcm.symm hF
  exact ⟨fun θ ha hu => hA' 0 (by omega) 1 (by omega) (by omega) θ (by simpa using ha)
    (by simpa using hu), fun θ hb hu => hA 1 (by omega) θ hb (by simpa using hu)⟩
theorem IsK4.not_free_u_v (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {a b u v : V}
    {δ γ : Fin G.maxDegree} (h : IsK4 c a b u v δ γ) (θ : Fin G.maxDegree) (hu : c.IsFree u θ) :
    ¬ c.IsFree v θ := by
  intro hv
  set c' := c.setEdge θ h.adj_uv hu hv
  have hcm' : IsColMinus c' a b :=
    ⟨h.cm.adj, by
      rw [setEdge_col, updFun_of_ne _ (by have := h.au; have := h.av; tauto)]
      exact h.cm.uncol,
      fun x y hxy hne => extends_setEdge c θ h.adj_uv hu hv x y (h.cm.total x y hxy hne)⟩
  have hbu' : c'.col b u = some δ := by
    rw [setEdge_col, updFun_of_ne _ (by have := h.bu_ne; have := h.bv; tauto)]
    exact h.bu
  have hδ' : c'.IsFree a δ := (isFree_setEdge_of_ne c θ h.adj_uv hu hv h.au h.av δ).2 h.freeδ
  obtain ⟨hA, hB⟩ := fan_bau hG hcm' hbu' hδ' h.au
  have hγu : c'.IsFree u γ := isFree_setEdge_old c θ h.adj_uv hu hv h.uv
  rcases h.freeγ with hγ | hγ
  · exact hA γ ((isFree_setEdge_of_ne c θ h.adj_uv hu hv h.au h.av γ).2 hγ) hγu
  · exact hB γ ((isFree_setEdge_of_ne c θ h.adj_uv hu hv h.bu_ne h.bv γ).2 hγ) hγu
theorem exists_shift {k : ℕ} {c : PEC G (Fin k)} {a b u : V} {δ : Fin k}
    (hcm : IsColMinus c a b) (hbu : c.col b u = some δ) (hδa : c.IsFree a δ) (hau : a ≠ u) :
    ∃ ψ : PEC G (Fin k), IsColMinus ψ u b ∧ ψ.col a b = some δ ∧
      (∀ x y, ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) → ¬ ((x = b ∧ y = u) ∨ (x = u ∧ y = b)) →
        ψ.col x y = c.col x y) ∧
      (∀ μ, ψ.IsFree b μ ↔ c.IsFree b μ) ∧ ψ.IsFree u δ ∧
      (∀ w, w ≠ a → w ≠ b → w ≠ u → ∀ μ, ψ.IsFree w μ ↔ c.IsFree w μ) := by
  have hab : a ≠ b := hcm.adj.ne
  have hbu' : b ≠ u := (c.col_adj hbu).ne
  have hb1 : (unsetEdge c b u).IsFree b δ := (isFree_unsetEdge_left c hbu' hbu δ).2 (Or.inl rfl)
  have ha1 : (unsetEdge c b u).IsFree a δ := (isFree_unsetEdge_of_ne c hab hau δ).2 hδa
  set ψ := (unsetEdge c b u).setEdge δ hcm.adj ha1 hb1
  have hcol : ∀ x y, ψ.col x y = if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then some δ else
      if (x = b ∧ y = u) ∨ (x = u ∧ y = b) then none else c.col x y := fun x y => rfl
  have hoff : ∀ x y, ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
      ¬ ((x = b ∧ y = u) ∨ (x = u ∧ y = b)) → ψ.col x y = c.col x y := by
    intro x y h1 h2
    rw [hcol, if_neg h1, if_neg h2]
  have hδb : ¬ c.IsFree b δ := fun hb => hb u hbu
  refine ⟨ψ, ⟨(c.col_adj hbu).symm, ?_, ?_⟩, ?_, hoff, fun μ => ?_, ?_, ?_⟩
  · rw [hcol, if_neg (by tauto), if_pos (Or.inr ⟨rfl, rfl⟩)]
  · intro x y hxy hne
    rw [hcol]
    split_ifs with h1 h2
    · exact Option.some_ne_none _
    · exact absurd (by rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Sym2.eq_swap]) hne
    · exact hcm.total x y hxy (fun he => h1 (by
        rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto))
  · rw [hcol, if_pos (Or.inl ⟨rfl, rfl⟩)]
  · constructor
    · intro h w hw
      by_cases hwu : w = u
      · subst hwu
        rw [hbu] at hw
        have := Option.some_injective _ hw
        subst this
        exact h a (by rw [hcol, if_pos (Or.inr ⟨rfl, rfl⟩)])
      by_cases hwa : w = a
      · subst hwa
        rw [c.col_symm, hcm.uncol] at hw
        cases hw
      exact h w (by rw [hoff b w (by tauto) (by tauto)]; exact hw)
    · intro h w hw
      by_cases hwu : w = u
      · subst hwu
        rw [hcol, if_neg (by tauto), if_pos (Or.inl ⟨rfl, rfl⟩)] at hw
        cases hw
      by_cases hwa : w = a
      · subst hwa
        rw [hcol, if_pos (Or.inr ⟨rfl, rfl⟩)] at hw
        have := Option.some_injective _ hw
        subst this
        exact hδb h
      exact h w (by rw [hoff b w (by tauto) (by tauto)] at hw; exact hw)
  · intro w hw
    by_cases hwb : w = b
    · subst hwb
      rw [hcol, if_neg (by tauto), if_pos (Or.inr ⟨rfl, rfl⟩)] at hw
      cases hw
    rw [hoff u w (by tauto) (by tauto)] at hw
    rw [c.col_symm] at hbu
    exact hwb (c.col_proper hw hbu)
  · intro w hwa hwb hwu μ
    constructor <;> intro h x hx
    · exact h x (by rw [hoff w x (by tauto) (by tauto)]; exact hx)
    · rw [hoff w x (by tauto) (by tauto)] at hx
      exact h x hx
theorem IsK4.type1 (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {a b u v : V}
    {δ γ : Fin G.maxDegree} (h : IsK4 c a b u v δ γ) (hγb : c.IsFree b γ) :
    ¬ c.IsFree v δ ∧ ∀ θ, c.IsFree b θ → ¬ c.IsFree v θ := by
  obtain ⟨ψ, hcm, -, hoff, hb, hu, hw⟩ := exists_shift h.cm h.bu h.freeδ h.au
  have hψuv : ψ.col u v = some γ := by
    rw [hoff u v (by have := h.au; have := h.bu_ne; tauto)
      (by have := h.bu_ne; have := h.bv; tauto)]
    exact h.uv
  have hF : IsMultifan ψ u 2 (fun i => if i = 0 then b else v) := by
    refine ⟨by omega, by simp only [if_true]; exact hcm.uncol, fun i hi => ?_,
      fun i hi j hj hij => ?_, fun i hi0 hi => ?_⟩
    · split_ifs
      · exact h.adj_bu.symm
      · exact h.adj_uv
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · rfl
      · exact absurd hij (by simpa using h.bv)
      · exact absurd hij (by simpa using h.bv.symm)
      · rfl
    · refine ⟨0, hi0, γ, ?_, by simpa using (hb γ).2 hγb⟩
      simp only [show i ≠ 0 by omega, if_false]
      exact hψuv
  obtain ⟨hA, hA', -⟩ := multifan_elementary hG 2 ψ u _ hcm hF
  have hv : ∀ μ, ψ.IsFree v μ ↔ c.IsFree v μ := hw v h.av.symm h.bv.symm h.uv_ne.symm
  exact ⟨fun hδ => hA 1 (by omega) δ hu (by simpa using (hv δ).2 hδ),
    fun θ hθ hθv => hA' 0 (by omega) 1 (by omega) (by omega) θ (by simpa using (hb θ).2 hθ)
      (by simpa using (hv θ).2 hθv)⟩
theorem IsColMinus.redistribute (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {a b : V}
    (hcm : IsColMinus c a b) {θ μ : Fin G.maxDegree} (hθ : c.IsFree a θ) (hμ : c.IsFree b μ) :
    ∃ c' : PEC G (Fin G.maxDegree), IsColMinus c' a b ∧ c'.IsFree a μ ∧ c'.IsFree b θ ∧
      (∀ ε, ε ≠ θ → ε ≠ μ → (c'.IsFree a ε ↔ c.IsFree a ε) ∧ (c'.IsFree b ε ↔ c.IsFree b ε)) ∧
      (∀ ε, (c'.IsFree a ε ∨ c'.IsFree b ε) ↔ (c.IsFree a ε ∨ c.IsFree b ε)) ∧
      (∀ w, w ≠ a → w ≠ b → ∀ ε, c'.IsFree w ε ↔ c.IsFree w ε) ∧
      (∀ x y ε, c.col x y = some ε → ε ≠ θ → ε ≠ μ → c'.col x y = some ε) ∧
      (∀ y, c.col b y = some θ → c'.col b y = some μ) ∧
      (∀ x y ε, c.col x y = some ε → ¬ (c.kempeGraph θ μ).Reachable a x →
        c'.col x y = some ε) ∧
      (c.kempeGraph θ μ).Reachable a b := by
  obtain ⟨hdis, hlink⟩ := hcm.ab_facts hG
  have hab := hlink θ μ hθ hμ
  have hne : a ≠ b := hcm.adj.ne
  have hθμ : θ ≠ μ := fun he => hdis θ hθ (he ▸ hμ)
  have hfa : ∀ ε, (c.kempeSwap θ μ a).IsFree a ε ↔ c.IsFree a (Equiv.swap θ μ ε) :=
    isFree_kempeSwap_of_reachable c θ μ (Reachable.refl a)
  have hfb : ∀ ε, (c.kempeSwap θ μ a).IsFree b ε ↔ c.IsFree b (Equiv.swap θ μ ε) :=
    isFree_kempeSwap_of_reachable c θ μ hab
  refine ⟨c.kempeSwap θ μ a, hcm.kempeSwap θ μ a, by rw [hfa, Equiv.swap_apply_right]; exact hθ,
    by rw [hfb, Equiv.swap_apply_left]; exact hμ, fun ε h1 h2 => ⟨?_, ?_⟩, fun ε => ?_,
    fun w hwa hwb ε => isFree_kempeSwap_of_linked c hab (Or.inl hθ) (Or.inr hμ) hwa hwb hne ε,
    fun x y ε hxy h1 h2 => kempeSwap_col_of_ne c θ μ a x y hxy h1 h2, fun y hy => ?_,
    fun x y ε hxy hx => ?_, hab⟩
  · rw [hfa, Equiv.swap_apply_of_ne_of_ne h1 h2]
  · rw [hfb, Equiv.swap_apply_of_ne_of_ne h1 h2]
  · rw [hfa, hfb]
    by_cases h1 : ε = θ
    · subst h1
      rw [Equiv.swap_apply_left]
      exact ⟨fun _ => Or.inl hθ, fun _ => Or.inr hμ⟩
    by_cases h2 : ε = μ
    · subst h2
      rw [Equiv.swap_apply_right]
      exact ⟨fun _ => Or.inr hμ, fun _ => Or.inl hθ⟩
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  · rw [kempeSwap_col, kempeSwapFun_of_reachable c θ μ hab y, hy]
    simp
  · rw [kempeSwap_col, kempeSwapFun_of_not_reachable c θ μ hx y, hxy]
theorem IsK4.step2 (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {a b u v : V}
    {δ γ : Fin G.maxDegree} (h : IsK4 c a b u v δ γ) (hγa : c.IsFree a γ)
    {θ : Fin G.maxDegree} (hθb : c.IsFree b θ) (hθv : c.IsFree v θ) :
    ∃ c' : PEC G (Fin G.maxDegree), IsK4 c' a b u v δ θ ∧ c'.IsFree b θ ∧ c'.IsFree v γ ∧
      (∀ ε, ε ≠ γ → ε ≠ θ → (c'.IsFree v ε ↔ c.IsFree v ε)) ∧
      (∀ ε, c'.IsFree a ε ↔ c.IsFree a ε) ∧ (∀ ε, c'.IsFree b ε ↔ c.IsFree b ε) := by
  obtain ⟨hdis, hlink⟩ := h.cm.ab_facts hG
  have hab := hlink γ θ hγa hθb
  have hva : ¬ (c.kempeGraph γ θ).Reachable v a := fun r =>
    not_three_linked c h.ab h.av h.bv (Or.inl hγa) (Or.inr hθb) (Or.inr hθv) hab r.symm
  have hvb : ¬ (c.kempeGraph γ θ).Reachable v b := fun r => hva (r.trans hab.symm)
  have hδγ : δ ≠ γ := h.δ_ne_γ
  have hδθ : δ ≠ θ := fun he => hdis δ h.freeδ (he ▸ hθb)
  have hvu : (c.kempeGraph γ θ).Reachable v u :=
    (kempeGraph_adj_of_col (Or.inl (by rw [c.col_symm]; exact h.uv))).reachable
  have ha := isFree_kempeSwap_of_not_reachable c γ θ hva
  have hb := isFree_kempeSwap_of_not_reachable c γ θ hvb
  refine ⟨c.kempeSwap γ θ v, ⟨h.cm.kempeSwap γ θ v,
    kempeSwap_col_of_ne c γ θ v b u h.bu hδγ hδθ, ?_, (ha δ).2 h.freeδ, Or.inr ((hb θ).2 hθb),
    h.au, h.av, h.bv⟩, (hb θ).2 hθb, ?_, fun ε h1 h2 => kempeSwap_isFree_of_ne c γ θ v v h1 h2,
    ha, hb⟩
  · rw [kempeSwap_col, kempeSwapFun_of_reachable c γ θ hvu v, h.uv]
    simp
  · rw [isFree_kempeSwap_of_reachable c γ θ (Reachable.refl v), Equiv.swap_apply_left]
    exact hθv
theorem IsColMinus.two_free_right {c : PEC G (Fin G.maxDegree)} {a b : V} (hcm : IsColMinus c a b)
    (hdeg : G.degree b < G.maxDegree) : ∃ μ ν, μ ≠ ν ∧ c.IsFree b μ ∧ c.IsFree b ν := by
  have h1 := card_missing_add_colNbrs c b
  have h2 := hcm.card_colNbrs b
  simp only [or_true, if_true] at h2
  obtain ⟨μ, hμ, ν, hν, hne⟩ := one_lt_card.1 (show 1 < #(missing c b) by omega)
  exact ⟨μ, ν, hne, mem_missing.1 hμ, mem_missing.1 hν⟩
theorem IsK4.typeA1 (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {a b u v : V}
    {δ γ : Fin G.maxDegree} (h : IsK4 c a b u v δ γ) (hγb : c.IsFree b γ)
    {μ : Fin G.maxDegree} (hμ : c.IsFree b μ) (hμγ : μ ≠ γ)
    {θ : Fin G.maxDegree} (hθ : c.IsFree a θ ∨ c.IsFree b θ) (hθv : c.IsFree v θ) : False := by
  obtain ⟨hδv, hbv⟩ := h.type1 hG hγb
  obtain ⟨hdis, -⟩ := h.cm.ab_facts hG
  have hθa : c.IsFree a θ := hθ.resolve_right fun hb => hbv θ hb hθv
  have hδθ : δ ≠ θ := fun he => hδv (he ▸ hθv)
  have hδμ : δ ≠ μ := fun he => hdis δ h.freeδ (he ▸ hμ)
  have hγθ : γ ≠ θ := fun he => h.not_free_v_γ (he ▸ hθv)
  obtain ⟨c', hcm', -, hθb', hinv, -, hw, hcol, -, -, -⟩ := h.cm.redistribute hG hθa hμ
  have hγb' : c'.IsFree b γ := ((hinv γ hγθ hμγ.symm).2).2 hγb
  have h' : IsK4 c' a b u v δ γ :=
    ⟨hcm', hcol b u δ h.bu hδθ hδμ, hcol u v γ h.uv hγθ hμγ.symm,
      ((hinv δ hδθ hδμ).1).2 h.freeδ, Or.inr hγb', h.au, h.av, h.bv⟩
  exact (h'.type1 hG hγb').2 θ hθb' ((hw v h.av.symm h.bv.symm θ).2 hθv)
theorem IsK4.typeT0b (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {a b u v : V}
    {δ γ : Fin G.maxDegree} (h : IsK4 c a b u v δ γ) (hγa : c.IsFree a γ)
    {θ : Fin G.maxDegree} (hθb : c.IsFree b θ) (hθv : c.IsFree v θ)
    {μ : Fin G.maxDegree} (hμ : c.IsFree b μ) (hμθ : μ ≠ θ) : False := by
  obtain ⟨c', h', hθb', hγv', -, ha', hb'⟩ := h.step2 hG hγa hθb hθv
  exact h'.typeA1 hG hθb' ((hb' μ).2 hμ) hμθ (Or.inl ((ha' γ).2 hγa)) hγv'
theorem IsK4.not_common_of_degree_b (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)}
    {a b u v : V} {δ γ : Fin G.maxDegree} (h : IsK4 c a b u v δ γ)
    (hdeg : G.degree b < G.maxDegree) {θ : Fin G.maxDegree} (hθ : c.IsFree a θ ∨ c.IsFree b θ)
    (hθv : c.IsFree v θ) : False := by
  obtain ⟨μ, ν, hμν, hμ, hν⟩ := h.cm.two_free_right hdeg
  obtain ⟨hdis, -⟩ := h.cm.ab_facts hG
  rcases h.freeγ with hγa | hγb
  · rcases hθ with hθa | hθb
    · obtain ⟨c', hcm', hμa', hθb', hinv, -, hw, hcol, hflip, -, -⟩ :=
        h.cm.redistribute hG hθa hμ
      have hγθ : γ ≠ θ := fun he => h.not_free_v_γ (he ▸ hθv)
      have hγμ : γ ≠ μ := fun he => hdis γ hγa (he ▸ hμ)
      have hνθ : ν ≠ θ := fun he => hdis θ hθa (he ▸ hν)
      have hbu : ∃ δ', c'.col b u = some δ' ∧ c'.IsFree a δ' := by
        by_cases hδθ : δ = θ
        · subst hδθ
          exact ⟨μ, hflip u h.bu, hμa'⟩
        · have hδμ : δ ≠ μ := fun he => hdis δ h.freeδ (he ▸ hμ)
          exact ⟨δ, hcol b u δ h.bu hδθ hδμ, ((hinv δ hδθ hδμ).1).2 h.freeδ⟩
      obtain ⟨δ', hbu', hδ'⟩ := hbu
      have hγa' : c'.IsFree a γ := ((hinv γ hγθ hγμ).1).2 hγa
      have h' : IsK4 c' a b u v δ' γ :=
        ⟨hcm', hbu', hcol u v γ h.uv hγθ hγμ, hδ', Or.inl hγa', h.au, h.av, h.bv⟩
      exact h'.typeT0b hG hγa' hθb' ((hw v h.av.symm h.bv.symm θ).2 hθv)
        (((hinv ν hνθ hμν.symm).2).2 hν) hνθ
    · by_cases hμθ : μ = θ
      · exact h.typeT0b hG hγa hθb hθv hν (fun he => hμν (hμθ.trans he.symm))
      · exact h.typeT0b hG hγa hθb hθv hμ hμθ
  · by_cases hμγ : μ = γ
    · exact h.typeA1 hG hγb hν (fun he => hμν (hμγ.trans he.symm)) hθ hθv
    · exact h.typeA1 hG hγb hμ hμγ hθ hθv
theorem IsK4.not_common_of_degree_u (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)}
    {a b u v : V} {δ γ : Fin G.maxDegree} (h : IsK4 c a b u v δ γ)
    (hdeg : G.degree u < G.maxDegree) {θ : Fin G.maxDegree} (hθ : c.IsFree a θ ∨ c.IsFree b θ)
    (hθv : c.IsFree v θ) : False := by
  let y : ℕ → V := fun i => if i = 0 then a else if i = 1 then b else if i = 2 then u else v
  have y0 : y 0 = a := rfl
  have y1 : y 1 = b := rfl
  have y2 : y 2 = u := rfl
  have y3 : y 3 = v := rfl
  have hab := h.ab
  have hau := h.au
  have hav := h.av
  have hbu := h.bu_ne
  have hbv := h.bv
  have huv := h.uv_ne
  have hK : IsKierstead c 4 y := by
    refine ⟨by omega, by rw [y0, y1]; exact h.cm.uncol, fun i hi => ?_, fun i hi j hj hij => ?_,
      fun i h1 hi => ?_⟩
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · exact h.cm.adj
      · exact h.adj_bu
      · exact h.adj_uv
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
        first
          | rfl
          | (rw [y0, y1] at hij; exact absurd hij hab)
          | (rw [y0, y2] at hij; exact absurd hij hau)
          | (rw [y0, y3] at hij; exact absurd hij hav)
          | (rw [y1, y0] at hij; exact absurd hij hab.symm)
          | (rw [y1, y2] at hij; exact absurd hij hbu)
          | (rw [y1, y3] at hij; exact absurd hij hbv)
          | (rw [y2, y0] at hij; exact absurd hij hau.symm)
          | (rw [y2, y1] at hij; exact absurd hij hbu.symm)
          | (rw [y2, y3] at hij; exact absurd hij huv)
          | (rw [y3, y0] at hij; exact absurd hij hav.symm)
          | (rw [y3, y1] at hij; exact absurd hij hbv.symm)
          | (rw [y3, y2] at hij; exact absurd hij huv.symm)
    · rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
      · exact ⟨0, by omega, δ, by rw [y1, y2]; exact h.bu, by rw [y0]; exact h.freeδ⟩
      · rcases h.freeγ with hγ | hγ
        · exact ⟨0, by omega, γ, by rw [y2, y3]; exact h.uv, by rw [y0]; exact hγ⟩
        · exact ⟨1, by omega, γ, by rw [y2, y3]; exact h.uv, by rw [y1]; exact hγ⟩
  have hd : ∀ m, 2 ≤ m → m + 1 < 4 → G.degree (y m) < G.maxDegree := by
    intro m h1 h2
    rcases (by omega : m = 2) with rfl
    rw [y2]
    exact hdeg
  have hcm : IsColMinus c (y 0) (y 1) := by rw [y0, y1]; exact h.cm
  have hE := kierstead_elementary hG 4 c y hcm hK hd
  rcases hθ with hθa | hθb
  · exact hE 0 3 (by omega) (by omega) θ (by rw [y0]; exact hθa) (by rw [y3]; exact hθv)
  · exact hE 1 3 (by omega) (by omega) θ (by rw [y1]; exact hθb) (by rw [y3]; exact hθv)
theorem IsK4.elementary (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {a b u v : V}
    {δ γ : Fin G.maxDegree} (h : IsK4 c a b u v δ γ)
    (hdeg : G.degree b < G.maxDegree ∨ G.degree u < G.maxDegree) :
    Elementary c {a, b, u, v} := by
  obtain ⟨pab, -⟩ := h.cm.ab_facts hG
  obtain ⟨pau, pbu⟩ := fan_bau hG h.cm h.bu h.freeδ h.au
  have puv : ∀ θ, c.IsFree u θ → ¬ c.IsFree v θ := h.not_free_u_v hG
  have pv : ∀ θ, c.IsFree a θ ∨ c.IsFree b θ → ¬ c.IsFree v θ := fun θ hθ hθv => by
    rcases hdeg with hd | hd
    · exact h.not_common_of_degree_b hG hd hθ hθv
    · exact h.not_common_of_degree_u hG hd hθ hθv
  have pav : ∀ θ, c.IsFree a θ → ¬ c.IsFree v θ := fun θ hθ => pv θ (Or.inl hθ)
  have pbv : ∀ θ, c.IsFree b θ → ¬ c.IsFree v θ := fun θ hθ => pv θ (Or.inr hθ)
  intro x hx y hy hxy θ h1 h2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    first
      | exact hxy rfl
      | exact pab θ h1 h2 | exact pab θ h2 h1
      | exact pau θ h1 h2 | exact pau θ h2 h1
      | exact pbu θ h1 h2 | exact pbu θ h2 h1
      | exact puv θ h1 h2 | exact puv θ h2 h1
      | exact pav θ h1 h2 | exact pav θ h2 h1
      | exact pbv θ h1 h2 | exact pbv θ h2 h1
end Overfull
namespace Overfull
open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
def InA {k : ℕ} (c : PEC G (Fin k)) (a b : V) (θ : Fin k) : Prop := c.IsFree a θ ∨ c.IsFree b θ
theorem eq_of_reachable_of_free_both {k : ℕ} (c : PEC G (Fin k)) {θ η : Fin k} {w x : V}
    (hθ : c.IsFree w θ) (hη : c.IsFree w η) (h : (c.kempeGraph θ η).Reachable w x) : x = w := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => rfl
  | cons hadj _ =>
    exfalso
    rcases hadj.2 with h | h
    · exact hθ _ h
    · exact hη _ h
theorem chain_avoids_ab (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {a b : V}
    (hcm : IsColMinus c a b) {θ η : Fin G.maxDegree} (hθ : InA c a b θ) (hη : InA c a b η)
    {w : V} (hw : c.IsFree w θ ∨ c.IsFree w η) (hwa : w ≠ a) (hwb : w ≠ b) {z : V}
    (hz : z = a ∨ z = b) :
    ¬ (c.kempeGraph θ η).Reachable w z ∨ (¬ c.IsFree z θ ∧ ¬ c.IsFree z η) := by
  obtain ⟨hdis, hlink⟩ := hcm.ab_facts hG
  have hab := hcm.adj.ne
  have same : ∀ {p q : V}, (p = a ∧ q = b ∨ p = b ∧ q = a) → c.IsFree p θ → c.IsFree p η →
      ¬ (c.kempeGraph θ η).Reachable w z ∨ (¬ c.IsFree z θ ∧ ¬ c.IsFree z η) := by
    intro p q hpq hpθ hpη
    have hqθ : ¬ c.IsFree q θ := by
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hdis θ hpθ
      · exact fun h => hdis θ h hpθ
    have hqη : ¬ c.IsFree q η := by
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hdis η hpη
      · exact fun h => hdis η h hpη
    by_cases hzp : z = p
    · subst hzp
      refine Or.inl fun r => ?_
      have := eq_of_reachable_of_free_both c hpθ hpη r.symm
      rcases hpq with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact hwa this
      · exact hwb this
    · have hzq : z = q := by
        rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
      subst hzq
      exact Or.inr ⟨hqθ, hqη⟩
  have split : (c.kempeGraph θ η).Reachable a b →
      (c.IsFree a θ ∨ c.IsFree a η) → (c.IsFree b θ ∨ c.IsFree b η) →
      ¬ (c.kempeGraph θ η).Reachable w z ∨ (¬ c.IsFree z θ ∧ ¬ c.IsFree z η) := by
    intro hl ha hb
    refine Or.inl fun r => ?_
    rcases hz with rfl | rfl
    · exact not_three_linked c hab hwa.symm hwb.symm ha hb hw hl r.symm
    · exact not_three_linked c hab hwa.symm hwb.symm ha hb hw hl (hl.trans r.symm)
  rcases hθ with hθa | hθb <;> rcases hη with hηa | hηb
  · exact same (Or.inl ⟨rfl, rfl⟩) hθa hηa
  · exact split (hlink θ η hθa hηb) (Or.inl hθa) (Or.inr hηb)
  · have hl := hlink η θ hηa hθb
    rw [kempeGraph_comm] at hl
    exact split hl (Or.inr hηa) (Or.inl hθb)
  · exact same (Or.inr ⟨rfl, rfl⟩) hθb hηb
theorem isFree_kempeSwap_of_neither {k : ℕ} (c : PEC G (Fin k)) (θ η : Fin k) (w : V) {z : V}
    (hθ : ¬ c.IsFree z θ) (hη : ¬ c.IsFree z η) (ε : Fin k) :
    (c.kempeSwap θ η w).IsFree z ε ↔ c.IsFree z ε := by
  by_cases hr : (c.kempeGraph θ η).Reachable w z
  · rw [isFree_kempeSwap_of_reachable c θ η hr]
    by_cases h1 : ε = θ
    · subst h1
      rw [Equiv.swap_apply_left]
      exact ⟨fun h => absurd h hη, fun h => absurd h hθ⟩
    by_cases h2 : ε = η
    · subst h2
      rw [Equiv.swap_apply_right]
      exact ⟨fun h => absurd h hθ, fun h => absurd h hη⟩
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  · exact isFree_kempeSwap_of_not_reachable c θ η hr ε
theorem kempeSwap_keeps_ab (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {a b : V}
    (hcm : IsColMinus c a b) {θ η : Fin G.maxDegree} (hθ : InA c a b θ) (hη : InA c a b η)
    {w : V} (hw : c.IsFree w θ ∨ c.IsFree w η) (hwa : w ≠ a) (hwb : w ≠ b) {z : V}
    (hz : z = a ∨ z = b) (ε : Fin G.maxDegree) :
    (c.kempeSwap θ η w).IsFree z ε ↔ c.IsFree z ε := by
  rcases chain_avoids_ab hG hcm hθ hη hw hwa hwb hz with h | ⟨h1, h2⟩
  · exact isFree_kempeSwap_of_not_reachable c θ η h ε
  · exact isFree_kempeSwap_of_neither c θ η w h1 h2 ε
theorem inA_kempeSwap_keeps (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {a b : V}
    (hcm : IsColMinus c a b) {θ η : Fin G.maxDegree} (hθ : InA c a b θ) (hη : InA c a b η)
    {w : V} (hw : c.IsFree w θ ∨ c.IsFree w η) (hwa : w ≠ a) (hwb : w ≠ b) (ε : Fin G.maxDegree) :
    InA (c.kempeSwap θ η w) a b ε ↔ InA c a b ε := by
  unfold InA
  rw [kempeSwap_keeps_ab hG hcm hθ hη hw hwa hwb (Or.inl rfl),
    kempeSwap_keeps_ab hG hcm hθ hη hw hwa hwb (Or.inr rfl)]
def permCol {k : ℕ} (c : PEC G (Fin k)) (σ : Equiv.Perm (Fin k)) : PEC G (Fin k) where
  col x y := (c.col x y).map σ
  col_symm x y := by rw [c.col_symm]
  col_adj := fun {x y γ} h => by
    cases hc : c.col x y with
    | none => rw [hc] at h; cases h
    | some ε => exact c.col_adj hc
  col_proper := fun {x y z γ} h1 h2 => by
    cases hc1 : c.col x y with
    | none => rw [hc1] at h1; cases h1
    | some ε₁ =>
      cases hc2 : c.col x z with
      | none => rw [hc2] at h2; cases h2
      | some ε₂ =>
        rw [hc1] at h1
        rw [hc2] at h2
        simp only [Option.map_some, Option.some.injEq] at h1 h2
        have : ε₁ = ε₂ := σ.injective (h1.trans h2.symm)
        subst this
        exact c.col_proper hc1 hc2
theorem permCol_col {k : ℕ} (c : PEC G (Fin k)) (σ : Equiv.Perm (Fin k)) (x y : V) :
    (permCol c σ).col x y = (c.col x y).map σ := rfl
theorem isFree_permCol {k : ℕ} (c : PEC G (Fin k)) (σ : Equiv.Perm (Fin k)) (v : V)
    (ε : Fin k) : (permCol c σ).IsFree v ε ↔ c.IsFree v (σ.symm ε) := by
  constructor
  · intro h x hx
    refine h x ?_
    rw [permCol_col, hx]
    simp
  · intro h x hx
    rw [permCol_col] at hx
    cases hc : c.col v x with
    | none => rw [hc] at hx; cases hx
    | some ζ =>
      rw [hc] at hx
      simp only [Option.map_some, Option.some.injEq] at hx
      refine h x ?_
      rw [hc, ← hx]
      simp
theorem kempeGraph_permCol_swap {k : ℕ} (c : PEC G (Fin k)) (θ η : Fin k) :
    (permCol c (Equiv.swap θ η)).kempeGraph θ η = c.kempeGraph θ η := by
  ext x y
  simp only [kempeGraph_adj, permCol_col]
  constructor <;> rintro ⟨hne, h⟩ <;> refine ⟨hne, ?_⟩
  · cases hc : c.col x y with
    | none => rw [hc] at h; simp at h
    | some ζ =>
      rw [hc] at h
      simp only [Option.map_some, Option.some.injEq] at h
      rcases h with h | h
      · right
        rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at h
        rw [h]
      · left
        rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h
        rw [h]
  · rcases h with h | h <;> rw [h] <;> simp
theorem IsColMinus.permCol {k : ℕ} {c : PEC G (Fin k)} {a b : V} (hcm : IsColMinus c a b)
    (σ : Equiv.Perm (Fin k)) : IsColMinus (permCol c σ) a b :=
  ⟨hcm.adj, by rw [permCol_col, hcm.uncol]; rfl, fun x y hxy hne => by
    rw [permCol_col]
    have := hcm.total x y hxy hne
    cases hc : c.col x y with
    | none => exact absurd hc this
    | some ζ => simp⟩
noncomputable def kempeSwapCompl {k : ℕ} (c : PEC G (Fin k)) (θ η : Fin k) (w : V) :
    PEC G (Fin k) :=
  (permCol c (Equiv.swap θ η)).kempeSwap θ η w
theorem kempeSwapCompl_col_of_reachable {k : ℕ} (c : PEC G (Fin k)) (θ η : Fin k) {w x : V}
    (hx : (c.kempeGraph θ η).Reachable w x) (y : V) :
    (kempeSwapCompl c θ η w).col x y = c.col x y := by
  unfold kempeSwapCompl
  rw [← kempeGraph_permCol_swap c θ η] at hx
  rw [kempeSwap_col, kempeSwapFun_of_reachable _ θ η hx y, permCol_col, Option.map_map]
  cases c.col x y <;> simp
theorem kempeSwapCompl_col_of_not_reachable {k : ℕ} (c : PEC G (Fin k)) (θ η : Fin k)
    {w x : V} (hx : ¬ (c.kempeGraph θ η).Reachable w x) (y : V) :
    (kempeSwapCompl c θ η w).col x y = (c.col x y).map (Equiv.swap θ η) := by
  unfold kempeSwapCompl
  rw [← kempeGraph_permCol_swap c θ η] at hx
  rw [kempeSwap_col, kempeSwapFun_of_not_reachable _ θ η hx y, permCol_col]
theorem kempeSwapCompl_isFree_of_reachable {k : ℕ} (c : PEC G (Fin k)) (θ η : Fin k) {w v : V}
    (hv : (c.kempeGraph θ η).Reachable w v) (ε : Fin k) :
    (kempeSwapCompl c θ η w).IsFree v ε ↔ c.IsFree v ε := by
  unfold kempeSwapCompl
  rw [← kempeGraph_permCol_swap c θ η] at hv
  rw [isFree_kempeSwap_of_reachable _ θ η hv, isFree_permCol, Equiv.symm_swap,
    Equiv.swap_apply_self]
theorem kempeSwapCompl_isFree_of_not_reachable {k : ℕ} (c : PEC G (Fin k)) (θ η : Fin k)
    {w v : V} (hv : ¬ (c.kempeGraph θ η).Reachable w v) (ε : Fin k) :
    (kempeSwapCompl c θ η w).IsFree v ε ↔ c.IsFree v (Equiv.swap θ η ε) := by
  unfold kempeSwapCompl
  rw [← kempeGraph_permCol_swap c θ η] at hv
  rw [isFree_kempeSwap_of_not_reachable _ θ η hv, isFree_permCol, Equiv.symm_swap]
theorem IsColMinus.kempeSwapCompl {k : ℕ} {c : PEC G (Fin k)} {a b : V} (hcm : IsColMinus c a b)
    (θ η : Fin k) (w : V) : IsColMinus (kempeSwapCompl c θ η w) a b :=
  (hcm.permCol (Equiv.swap θ η)).kempeSwap θ η w
end Overfull
end
/-
Caochen toolkit, part 2: forks and the fork lemma (Cao-Chen 2020, Proposition B).

Attribution. This file is copied from Apache-2.0 licensed code by Juan Pablo Traverso Gianini
(Copyright (c) 2026), adapted to Lean v4.33.1 (module system headers removed, files concatenated):
* github.com/jtraverso/overfull-critical-graphs, commit b85da9ac66e0fb8b9873a8bea0c057f78c9d186c,
  files Overfull/ForkBasic, Fork56a, Fork56b, Fork56, Fork57a, Fork57b, Fork58, ForkFinal,
  ForkFinal2, Fork59, Fork.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
Modifications (c) 2026 the h25 clean-room project, also under Apache-2.0.
It is compiled after Toolkit.lean (see build.sh).
-/
section
namespace Overfull
open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
structure Distinct7 (a b u s₁ s₂ t₁ t₂ : V) : Prop where
  ab : a ≠ b
  au : a ≠ u
  as₁ : a ≠ s₁
  as₂ : a ≠ s₂
  at₁ : a ≠ t₁
  at₂ : a ≠ t₂
  bu : b ≠ u
  bs₁ : b ≠ s₁
  bs₂ : b ≠ s₂
  bt₁ : b ≠ t₁
  bt₂ : b ≠ t₂
  us₁ : u ≠ s₁
  us₂ : u ≠ s₂
  ut₁ : u ≠ t₁
  ut₂ : u ≠ t₂
  s₁s₂ : s₁ ≠ s₂
  s₁t₁ : s₁ ≠ t₁
  s₁t₂ : s₁ ≠ t₂
  s₂t₁ : s₂ ≠ t₁
  s₂t₂ : s₂ ≠ t₂
  t₁t₂ : t₁ ≠ t₂
theorem Distinct7.swap {a b u s₁ s₂ t₁ t₂ : V} (h : Distinct7 a b u s₁ s₂ t₁ t₂) :
    Distinct7 a b u s₂ s₁ t₂ t₁ :=
  ⟨h.ab, h.au, h.as₂, h.as₁, h.at₂, h.at₁, h.bu, h.bs₂, h.bs₁, h.bt₂, h.bt₁, h.us₂, h.us₁, h.ut₂,
    h.ut₁, h.s₁s₂.symm, h.s₂t₂, h.s₂t₁, h.s₁t₂, h.s₁t₁, h.t₁t₂.symm⟩
structure IsFork {k : ℕ} (c : PEC G (Fin k)) (a b u s₁ s₂ t₁ t₂ : V)
    (α β₁ β₂ γ₁ γ₂ : Fin k) : Prop where
  cm : IsColMinus c a b
  cbu : c.col b u = some α
  cus₁ : c.col u s₁ = some β₁
  cus₂ : c.col u s₂ = some β₂
  cst₁ : c.col s₁ t₁ = some γ₁
  cst₂ : c.col s₂ t₂ = some γ₂
  αa : c.IsFree a α
  β₁A : InA c a b β₁
  β₂A : InA c a b β₂
  γ₁A : InA c a b γ₁
  γ₂A : InA c a b γ₂
  γ₁t₂ : c.IsFree t₂ γ₁
  γ₂t₁ : c.IsFree t₁ γ₂
def Rainbow {k : ℕ} (α β₁ β₂ γ₁ γ₂ : Fin k) : Prop :=
  γ₁ ≠ α ∧ γ₁ ≠ β₂ ∧ γ₂ ≠ α ∧ γ₂ ≠ β₁
def ForkHyp (G : SimpleGraph V) [DecidableRel G.Adj] (a b t₁ t₂ : V) : Prop :=
  ∀ c : PEC G (Fin G.maxDegree), IsColMinus c a b →
    (∀ x y, ∃ θ, θ ≠ x ∧ θ ≠ y ∧ InA c a b θ ∧ c.IsFree t₁ θ ∧ c.IsFree t₂ θ) ∧
    (∀ x y z w, ∃ θ, θ ≠ x ∧ θ ≠ y ∧ θ ≠ z ∧ θ ≠ w ∧ InA c a b θ ∧ c.IsFree t₁ θ) ∧
    (∀ x y z w, ∃ θ, θ ≠ x ∧ θ ≠ y ∧ θ ≠ z ∧ θ ≠ w ∧ InA c a b θ ∧ c.IsFree t₂ θ)
theorem ForkHyp.swap {a b t₁ t₂ : V} (h : ForkHyp G a b t₁ t₂) : ForkHyp G a b t₂ t₁ := by
  intro c hcm
  obtain ⟨h1, h2, h3⟩ := h c hcm
  refine ⟨fun x y => ?_, h3, h2⟩
  obtain ⟨θ, hx, hy, hA, h₁, h₂⟩ := h1 x y
  exact ⟨θ, hx, hy, hA, h₂, h₁⟩
namespace IsFork
variable {k : ℕ} {c : PEC G (Fin k)} {a b u s₁ s₂ t₁ t₂ : V} {α β₁ β₂ γ₁ γ₂ : Fin k}
theorem swap (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂) :
    IsFork c a b u s₂ s₁ t₂ t₁ α β₂ β₁ γ₂ γ₁ :=
  ⟨h.cm, h.cbu, h.cus₂, h.cus₁, h.cst₂, h.cst₁, h.αa, h.β₂A, h.β₁A, h.γ₂A, h.γ₁A, h.γ₂t₁, h.γ₁t₂⟩
theorem cub (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂) : c.col u b = some α := by
  rw [c.col_symm]; exact h.cbu
theorem cs₁u (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂) : c.col s₁ u = some β₁ := by
  rw [c.col_symm]; exact h.cus₁
theorem cs₂u (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂) : c.col s₂ u = some β₂ := by
  rw [c.col_symm]; exact h.cus₂
theorem ct₁s (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂) : c.col t₁ s₁ = some γ₁ := by
  rw [c.col_symm]; exact h.cst₁
theorem ct₂s (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂) : c.col t₂ s₂ = some γ₂ := by
  rw [c.col_symm]; exact h.cst₂
variable (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
include hd
theorem αβ₁ (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂) : α ≠ β₁ := by
  rintro rfl
  exact hd.bs₁ (c.col_proper h.cub h.cus₁)
theorem αβ₂ (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂) : α ≠ β₂ := by
  rintro rfl
  exact hd.bs₂ (c.col_proper h.cub h.cus₂)
theorem β₁β₂ (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂) : β₁ ≠ β₂ := by
  rintro rfl
  exact hd.s₁s₂ (c.col_proper h.cus₁ h.cus₂)
theorem β₁γ₁ (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂) : β₁ ≠ γ₁ := by
  rintro rfl
  exact hd.ut₁ (c.col_proper h.cs₁u h.cst₁)
theorem β₂γ₂ (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂) : β₂ ≠ γ₂ := by
  rintro rfl
  exact hd.ut₂ (c.col_proper h.cs₂u h.cst₂)
end IsFork
theorem IsFork.γ₁γ₂ {k : ℕ} {c : PEC G (Fin k)} {a b u s₁ s₂ t₁ t₂ : V}
    {α β₁ β₂ γ₁ γ₂ : Fin k} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂) : γ₁ ≠ γ₂ := by
  rintro rfl
  exact h.γ₁t₂ s₂ h.ct₂s
theorem IsFork.not_free_t₁ {k : ℕ} {c : PEC G (Fin k)} {a b u s₁ s₂ t₁ t₂ : V}
    {α β₁ β₂ γ₁ γ₂ : Fin k} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂) : ¬ c.IsFree t₁ γ₁ :=
  fun ht => ht s₁ h.ct₁s
theorem IsFork.not_free_t₂ {k : ℕ} {c : PEC G (Fin k)} {a b u s₁ s₂ t₁ t₂ : V}
    {α β₁ β₂ γ₁ γ₂ : Fin k} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂) : ¬ c.IsFree t₂ γ₂ :=
  fun ht => ht s₂ h.ct₂s
theorem kcol_keep {k : ℕ} (c : PEC G (Fin k)) {θ η : Fin k} {w x y : V} {ε : Fin k}
    (hxy : c.col x y = some ε) (h : (ε ≠ θ ∧ ε ≠ η) ∨ ¬ (c.kempeGraph θ η).Reachable w x) :
    (c.kempeSwap θ η w).col x y = some ε := by
  rcases h with ⟨h1, h2⟩ | h
  · exact kempeSwap_col_of_ne c θ η w x y hxy h1 h2
  · rw [kempeSwap_col, kempeSwapFun_of_not_reachable c θ η h y, hxy]
theorem kcol_flip₁ {k : ℕ} (c : PEC G (Fin k)) {θ η : Fin k} {w x y : V}
    (hxy : c.col x y = some θ) (h : (c.kempeGraph θ η).Reachable w x) :
    (c.kempeSwap θ η w).col x y = some η := by
  rw [kempeSwap_col, kempeSwapFun_of_reachable c θ η h y, hxy]
  simp
theorem kcol_flip₂ {k : ℕ} (c : PEC G (Fin k)) {θ η : Fin k} {w x y : V}
    (hxy : c.col x y = some η) (h : (c.kempeGraph θ η).Reachable w x) :
    (c.kempeSwap θ η w).col x y = some θ := by
  rw [kempeSwap_col, kempeSwapFun_of_reachable c θ η h y, hxy]
  simp
theorem ccol_keep {k : ℕ} (c : PEC G (Fin k)) {θ η : Fin k} {w x y : V} {ε : Fin k}
    (hxy : c.col x y = some ε) (h : (ε ≠ θ ∧ ε ≠ η) ∨ (c.kempeGraph θ η).Reachable w x) :
    (kempeSwapCompl c θ η w).col x y = some ε := by
  by_cases hr : (c.kempeGraph θ η).Reachable w x
  · rw [kempeSwapCompl_col_of_reachable c θ η hr, hxy]
  · rcases h with ⟨h1, h2⟩ | h
    · rw [kempeSwapCompl_col_of_not_reachable c θ η hr, hxy]
      simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
    · exact absurd h hr
theorem ccol_flip₂ {k : ℕ} (c : PEC G (Fin k)) {θ η : Fin k} {w x y : V}
    (hxy : c.col x y = some η) (h : ¬ (c.kempeGraph θ η).Reachable w x) :
    (kempeSwapCompl c θ η w).col x y = some θ := by
  rw [kempeSwapCompl_col_of_not_reachable c θ η h, hxy]
  simp
theorem cfree_of_ne {k : ℕ} (c : PEC G (Fin k)) {θ η : Fin k} {w v : V} {ε : Fin k}
    (h1 : ε ≠ θ) (h2 : ε ≠ η) : (kempeSwapCompl c θ η w).IsFree v ε ↔ c.IsFree v ε := by
  by_cases hr : (c.kempeGraph θ η).Reachable w v
  · exact kempeSwapCompl_isFree_of_reachable c θ η hr ε
  · rw [kempeSwapCompl_isFree_of_not_reachable c θ η hr, Equiv.swap_apply_of_ne_of_ne h1 h2]
theorem cfree_flip₁ {k : ℕ} (c : PEC G (Fin k)) {θ η : Fin k} {w v : V}
    (h : ¬ (c.kempeGraph θ η).Reachable w v) :
    (kempeSwapCompl c θ η w).IsFree v η ↔ c.IsFree v θ := by
  rw [kempeSwapCompl_isFree_of_not_reachable c θ η h, Equiv.swap_apply_right]
theorem cfree_flip₂ {k : ℕ} (c : PEC G (Fin k)) {θ η : Fin k} {w v : V}
    (h : ¬ (c.kempeGraph θ η).Reachable w v) :
    (kempeSwapCompl c θ η w).IsFree v θ ↔ c.IsFree v η := by
  rw [kempeSwapCompl_isFree_of_not_reachable c θ η h, Equiv.swap_apply_left]
theorem kfree_of_ne {k : ℕ} (c : PEC G (Fin k)) {θ η : Fin k} {w v : V} {ε : Fin k}
    (h1 : ε ≠ θ) (h2 : ε ≠ η) : (c.kempeSwap θ η w).IsFree v ε ↔ c.IsFree v ε :=
  kempeSwap_isFree_of_ne c θ η w v h1 h2
theorem kfree_flip₁ {k : ℕ} (c : PEC G (Fin k)) {θ η : Fin k} {w v : V}
    (h : (c.kempeGraph θ η).Reachable w v) :
    (c.kempeSwap θ η w).IsFree v η ↔ c.IsFree v θ := by
  rw [isFree_kempeSwap_of_reachable c θ η h, Equiv.swap_apply_right]
theorem kfree_flip₂ {k : ℕ} (c : PEC G (Fin k)) {θ η : Fin k} {w v : V}
    (h : (c.kempeGraph θ η).Reachable w v) :
    (c.kempeSwap θ η w).IsFree v θ ↔ c.IsFree v η := by
  rw [isFree_kempeSwap_of_reachable c θ η h, Equiv.swap_apply_left]
theorem kfree_off {k : ℕ} (c : PEC G (Fin k)) {θ η : Fin k} {w v : V}
    (h : ¬ (c.kempeGraph θ η).Reachable w v) (ε : Fin k) :
    (c.kempeSwap θ η w).IsFree v ε ↔ c.IsFree v ε :=
  isFree_kempeSwap_of_not_reachable c θ η h ε
section AB
variable (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {a b : V} (hcm : IsColMinus c a b)
  {θ η : Fin G.maxDegree} (hθ : c.IsFree a θ) (hη : c.IsFree b η)
include hG hcm hθ hη
theorem ksAB_link : (c.kempeGraph θ η).Reachable a b := (hcm.ab_facts hG).2 θ η hθ hη
theorem ksAB_free_b : (c.kempeSwap θ η a).IsFree b θ := by
  rw [kfree_flip₂ c (ksAB_link hG hcm hθ hη)]; exact hη
theorem ksAB_free_other {w : V} (hwa : w ≠ a) (hwb : w ≠ b) (ε : Fin G.maxDegree) :
    (c.kempeSwap θ η a).IsFree w ε ↔ c.IsFree w ε :=
  isFree_kempeSwap_of_linked c (ksAB_link hG hcm hθ hη) (Or.inl hθ) (Or.inr hη) hwa hwb
    hcm.adj.ne ε
theorem ksAB_inA (ε : Fin G.maxDegree) : InA (c.kempeSwap θ η a) a b ε ↔ InA c a b ε := by
  unfold InA
  have hl := ksAB_link hG hcm hθ hη
  rw [isFree_kempeSwap_of_reachable c θ η (Reachable.refl a),
    isFree_kempeSwap_of_reachable c θ η hl]
  by_cases h1 : ε = θ
  · subst h1
    rw [Equiv.swap_apply_left]
    exact ⟨fun _ => Or.inl hθ, fun _ => Or.inr hη⟩
  by_cases h2 : ε = η
  · subst h2
    rw [Equiv.swap_apply_right]
    exact ⟨fun _ => Or.inr hη, fun _ => Or.inl hθ⟩
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
theorem ksAB_free_a_of_ne {ε : Fin G.maxDegree} (h1 : ε ≠ θ) (h2 : ε ≠ η) :
    (c.kempeSwap θ η a).IsFree a ε ↔ c.IsFree a ε := kfree_of_ne c h1 h2
theorem ksAB_not_reach {w x : V} (hw : c.IsFree w θ ∨ c.IsFree w η) (hwa : w ≠ a) (hwb : w ≠ b)
    (hx : (c.kempeGraph θ η).Reachable w x) : ¬ (c.kempeGraph θ η).Reachable a x := fun r =>
  not_three_linked c hcm.adj.ne hwa.symm hwb.symm (Or.inl hθ) (Or.inr hη) hw
    (ksAB_link hG hcm hθ hη) (r.trans hx.symm)
end AB
def IsDelta {k : ℕ} (c : PEC G (Fin k)) (a b t₁ t₂ : V) (α β₁ β₂ δ : Fin k) : Prop :=
  InA c a b δ ∧ c.IsFree t₁ δ ∧ c.IsFree t₂ δ ∧ δ ≠ α ∧ δ ≠ β₁ ∧ δ ≠ β₂
theorem IsFork.of_swapAB (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)}
    {a b u s₁ s₂ t₁ t₂ : V} (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
    {α β₁ β₂ γ₁ γ₂ : Fin G.maxDegree} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂)
    {θ η : Fin G.maxDegree} (hθ : c.IsFree a θ) (hη : c.IsFree b η) (hαθ : α ≠ θ)
    (hbu : (c.kempeSwap θ η a).col b u = some α) (hus₁ : (c.kempeSwap θ η a).col u s₁ = some β₁)
    (hus₂ : (c.kempeSwap θ η a).col u s₂ = some β₂)
    (hst₁ : (c.kempeSwap θ η a).col s₁ t₁ = some γ₁)
    (hst₂ : (c.kempeSwap θ η a).col s₂ t₂ = some γ₂) :
    IsFork (c.kempeSwap θ η a) a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂ := by
  have hαη : α ≠ η := fun e => (h.cm.ab_facts hG).1 α h.αa (e ▸ hη)
  exact ⟨h.cm.kempeSwap θ η a, hbu, hus₁, hus₂, hst₁, hst₂,
    (ksAB_free_a_of_ne hG h.cm hθ hη hαθ hαη).2 h.αa, (ksAB_inA hG h.cm hθ hη β₁).2 h.β₁A,
    (ksAB_inA hG h.cm hθ hη β₂).2 h.β₂A, (ksAB_inA hG h.cm hθ hη γ₁).2 h.γ₁A,
    (ksAB_inA hG h.cm hθ hη γ₂).2 h.γ₂A,
    (ksAB_free_other hG h.cm hθ hη hd.at₂.symm hd.bt₂.symm γ₁).2 h.γ₁t₂,
    (ksAB_free_other hG h.cm hθ hη hd.at₁.symm hd.bt₁.symm γ₂).2 h.γ₂t₁⟩
theorem IsDelta.of_swapAB (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)}
    {a b t₁ t₂ : V} (hcm : IsColMinus c a b) (hat₁ : a ≠ t₁) (hat₂ : a ≠ t₂) (hbt₁ : b ≠ t₁)
    (hbt₂ : b ≠ t₂) {α β₁ β₂ δ : Fin G.maxDegree} (hδ : IsDelta c a b t₁ t₂ α β₁ β₂ δ)
    {θ η : Fin G.maxDegree} (hθ : c.IsFree a θ) (hη : c.IsFree b η) :
    IsDelta (c.kempeSwap θ η a) a b t₁ t₂ α β₁ β₂ δ := by
  obtain ⟨hA, h₁, h₂, h3, h4, h5⟩ := hδ
  exact ⟨(ksAB_inA hG hcm hθ hη δ).2 hA,
    (ksAB_free_other hG hcm hθ hη hat₁.symm hbt₁.symm δ).2 h₁,
    (ksAB_free_other hG hcm hθ hη hat₂.symm hbt₂.symm δ).2 h₂, h3, h4, h5⟩
end Overfull
namespace Overfull
open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a b u s₁ s₂ t₁ t₂ : V} {α β₁ β₂ γ₂ : Fin G.maxDegree}
theorem case13_a1 (hG : IsClassTwo G) (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
    (hX : ∀ (c' : PEC G (Fin G.maxDegree)) (δ' : Fin G.maxDegree),
      IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ δ' γ₂ → δ' ≠ α → δ' ≠ β₁ → δ' ≠ β₂ → False)
    {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ α γ₂)
    {δ : Fin G.maxDegree} (hδA : InA c a b δ) (hδ₁ : c.IsFree t₁ δ) (hδ₂ : c.IsFree t₂ δ)
    (hδα : δ ≠ α) (hδβ₁ : δ ≠ β₁) (hδβ₂ : δ ≠ β₂) : c.IsFree a δ := by
  by_contra hδa
  have hδb : c.IsFree b δ := hδA.resolve_left hδa
  have hlink := ksAB_link hG h.cm h.αa hδb
  have hbr : ¬ (c.kempeGraph α δ).Reachable t₁ b := fun r =>
    ksAB_not_reach hG h.cm h.αa hδb (Or.inr hδ₁) hd.at₁.symm hd.bt₁.symm r hlink
  have hγ₂α : γ₂ ≠ α := h.γ₁γ₂.symm
  have hγ₂δ : γ₂ ≠ δ := fun e => h.not_free_t₂ (e ▸ hδ₂)
  have ht₂ : ¬ (c.kempeGraph α δ).Reachable t₁ t₂ := fun r =>
    hd.t₁t₂ (eq_of_reachable_of_free_both c h.γ₁t₂ hδ₂ r.symm)
  have hkeep := fun (z : V) (hz : z = a ∨ z = b) =>
    kempeSwap_keeps_ab hG h.cm (Or.inl h.αa) hδA (Or.inr hδ₁) hd.at₁.symm hd.bt₁.symm hz
  have hA := inA_kempeSwap_keeps hG h.cm (Or.inl h.αa) hδA (Or.inr hδ₁) hd.at₁.symm hd.bt₁.symm
  refine hX (c.kempeSwap α δ t₁) δ ⟨h.cm.kempeSwap α δ t₁, kcol_keep c h.cbu (Or.inr hbr),
    kcol_keep c h.cus₁ (Or.inl ⟨(h.αβ₁ hd).symm, hδβ₁.symm⟩),
    kcol_keep c h.cus₂ (Or.inl ⟨(h.αβ₂ hd).symm, hδβ₂.symm⟩), ?_,
    kcol_keep c h.cst₂ (Or.inl ⟨hγ₂α, hγ₂δ⟩), (hkeep a (Or.inl rfl) α).2 h.αa, (hA β₁).2 h.β₁A,
    (hA β₂).2 h.β₂A, (hA δ).2 hδA, (hA γ₂).2 h.γ₂A, (kfree_off c ht₂ δ).2 hδ₂,
    (kfree_of_ne c hγ₂α hγ₂δ).2 h.γ₂t₁⟩ hδα hδβ₁ hδβ₂
  rw [PEC.col_symm]
  exact kcol_flip₁ c h.ct₁s (Reachable.refl t₁)
theorem case13_a2 (hG : IsClassTwo G) (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
    (hX : ∀ (c' : PEC G (Fin G.maxDegree)) (δ' : Fin G.maxDegree),
      IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ δ' γ₂ → δ' ≠ α → δ' ≠ β₁ → δ' ≠ β₂ → False)
    {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ α γ₂)
    {δ : Fin G.maxDegree} (hδA : InA c a b δ) (hδ₁ : c.IsFree t₁ δ) (hδ₂ : c.IsFree t₂ δ)
    (hδα : δ ≠ α) (hδβ₁ : δ ≠ β₁) (hδβ₂ : δ ≠ β₂) {η : Fin G.maxDegree} (hηb : c.IsFree b η)
    (h₁ : η ≠ β₁ ∨ ¬ (c.kempeGraph δ η).Reachable a s₁)
    (h₂ : η ≠ β₂ ∨ ¬ (c.kempeGraph δ η).Reachable a s₂) : False := by
  have hδa := case13_a1 hG hd hX h hδA hδ₁ hδ₂ hδα hδβ₁ hδβ₂
  obtain ⟨hdis, -⟩ := h.cm.ab_facts hG
  have hαη : α ≠ η := fun e => hdis α h.αa (e ▸ hηb)
  have hαδ : α ≠ δ := hδα.symm
  have hnr₂ : ¬ (c.kempeGraph δ η).Reachable a t₂ :=
    ksAB_not_reach hG h.cm hδa hηb (Or.inl hδ₂) hd.at₂.symm hd.bt₂.symm (Reachable.refl t₂)
  have hfork : IsFork (c.kempeSwap δ η a) a b u s₁ s₂ t₁ t₂ α β₁ β₂ α γ₂ := by
    refine ⟨h.cm.kempeSwap δ η a, kcol_keep c h.cbu (Or.inl ⟨hαδ, hαη⟩), ?_, ?_,
      kcol_keep c h.cst₁ (Or.inl ⟨hαδ, hαη⟩), ?_,
      (ksAB_free_a_of_ne hG h.cm hδa hηb hαδ hαη).2 h.αa, (ksAB_inA hG h.cm hδa hηb β₁).2 h.β₁A,
      (ksAB_inA hG h.cm hδa hηb β₂).2 h.β₂A, (ksAB_inA hG h.cm hδa hηb α).2 h.γ₁A,
      (ksAB_inA hG h.cm hδa hηb γ₂).2 h.γ₂A,
      (ksAB_free_other hG h.cm hδa hηb hd.at₂.symm hd.bt₂.symm α).2 h.γ₁t₂,
      (ksAB_free_other hG h.cm hδa hηb hd.at₁.symm hd.bt₁.symm γ₂).2 h.γ₂t₁⟩
    · rw [PEC.col_symm]
      exact kcol_keep c h.cs₁u (h₁.elim (fun hne => Or.inl ⟨hδβ₁.symm, hne.symm⟩) Or.inr)
    · rw [PEC.col_symm]
      exact kcol_keep c h.cs₂u (h₂.elim (fun hne => Or.inl ⟨hδβ₂.symm, hne.symm⟩) Or.inr)
    · rw [PEC.col_symm]
      exact kcol_keep c h.ct₂s (Or.inr hnr₂)
  have hδa' := case13_a1 hG hd hX hfork ((ksAB_inA hG h.cm hδa hηb δ).2 hδA)
    ((ksAB_free_other hG h.cm hδa hηb hd.at₁.symm hd.bt₁.symm δ).2 hδ₁)
    ((ksAB_free_other hG h.cm hδa hηb hd.at₂.symm hd.bt₂.symm δ).2 hδ₂) hδα hδβ₁ hδβ₂
  exact (hfork.cm.ab_facts hG).1 δ hδa' (ksAB_free_b hG h.cm hδa hηb)
theorem case13_a3 (hd : Distinct7 a b u s₁ s₂ t₁ t₂) (hG : IsClassTwo G)
    {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ α γ₂)
    (hb : c.IsFree b β₁) (ht : c.IsFree t₁ β₁) : False := by
  have hl := ksAB_link hG h.cm h.αa hb
  have r1 := reachable_of_col hl (Or.inl h.cbu)
  have r2 := reachable_of_col r1 (Or.inr h.cus₁)
  have r3 := reachable_of_col r2 (Or.inl h.cst₁)
  exact not_three_linked c h.cm.adj.ne hd.at₁ hd.bt₁ (Or.inl h.αa) (Or.inr hb) (Or.inr ht) hl r3
theorem case13_a4 (hG : IsClassTwo G) (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
    (hX : ∀ (c' : PEC G (Fin G.maxDegree)) (δ' : Fin G.maxDegree),
      IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ δ' γ₂ → δ' ≠ α → δ' ≠ β₁ → δ' ≠ β₂ → False)
    {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ α γ₂)
    {δ : Fin G.maxDegree} (hδA : InA c a b δ) (hδ₁ : c.IsFree t₁ δ) (hδ₂ : c.IsFree t₂ δ)
    (hδα : δ ≠ α) (hδβ₁ : δ ≠ β₁) (hδβ₂ : δ ≠ β₂) (hb : c.IsFree b β₁) (ht : ¬ c.IsFree t₁ β₁)
    (hpass : (c.kempeGraph δ β₁).Reachable a s₁) : False := by
  have hδa := case13_a1 hG hd hX h hδA hδ₁ hδ₂ hδα hδβ₁ hδβ₂
  have hs₁ : ¬ (c.kempeGraph δ β₁).Reachable t₁ s₁ := fun r =>
    ksAB_not_reach hG h.cm hδa hb (Or.inl hδ₁) hd.at₁.symm hd.bt₁.symm r hpass
  have hγ₂β₁ : γ₂ ≠ β₁ := fun e => ht (e ▸ h.γ₂t₁)
  have hγ₂δ : γ₂ ≠ δ := fun e => h.not_free_t₂ (e ▸ hδ₂)
  have hαδ : α ≠ δ := hδα.symm
  have hαβ₁ : α ≠ β₁ := h.αβ₁ hd
  have hkeep := fun (z : V) (hz : z = a ∨ z = b) =>
    kempeSwap_keeps_ab hG h.cm hδA (Or.inr hb) (Or.inl hδ₁) hd.at₁.symm hd.bt₁.symm hz
  have hA := inA_kempeSwap_keeps hG h.cm hδA (Or.inr hb) (Or.inl hδ₁) hd.at₁.symm hd.bt₁.symm
  have hfork : IsFork (c.kempeSwap δ β₁ t₁) a b u s₁ s₂ t₁ t₂ α β₁ β₂ α γ₂ := by
    refine ⟨h.cm.kempeSwap δ β₁ t₁, kcol_keep c h.cbu (Or.inl ⟨hαδ, hαβ₁⟩), ?_,
      kcol_keep c h.cus₂ (Or.inl ⟨hδβ₂.symm, (h.β₁β₂ hd).symm⟩),
      kcol_keep c h.cst₁ (Or.inl ⟨hαδ, hαβ₁⟩), kcol_keep c h.cst₂ (Or.inl ⟨hγ₂δ, hγ₂β₁⟩),
      (hkeep a (Or.inl rfl) α).2 h.αa, (hA β₁).2 h.β₁A, (hA β₂).2 h.β₂A, (hA α).2 h.γ₁A,
      (hA γ₂).2 h.γ₂A, (kfree_of_ne c hαδ hαβ₁).2 h.γ₁t₂, (kfree_of_ne c hγ₂δ hγ₂β₁).2 h.γ₂t₁⟩
    rw [PEC.col_symm]
    exact kcol_keep c h.cs₁u (Or.inr hs₁)
  exact case13_a3 hd hG hfork ((hkeep b (Or.inr rfl) β₁).2 hb)
    ((kfree_flip₁ c (Reachable.refl t₁)).2 hδ₁)
theorem case13 (hG : IsClassTwo G) (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
    (hH : ForkHyp G a b t₁ t₂)
    (hX : ∀ (c' : PEC G (Fin G.maxDegree)) (δ' : Fin G.maxDegree),
      IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ δ' γ₂ → δ' ≠ α → δ' ≠ β₁ → δ' ≠ β₂ → False)
    {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ α γ₂) : False := by
  have hdelta : ∀ {c' : PEC G (Fin G.maxDegree)},
      IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ α γ₂ → ∃ δ, InA c' a b δ ∧ c'.IsFree t₁ δ ∧
        c'.IsFree t₂ δ ∧ δ ≠ α ∧ δ ≠ β₁ ∧ δ ≠ β₂ := by
    intro c' h'
    obtain ⟨δ, h1, h2, hA, ht₁, ht₂⟩ := (hH c' h'.cm).1 β₁ β₂
    exact ⟨δ, hA, ht₁, ht₂, fun e => h'.not_free_t₁ (e ▸ ht₁), h1, h2⟩
  obtain ⟨δ, hδA, hδ₁, hδ₂, hδα, hδβ₁, hδβ₂⟩ := hdelta h
  have hδa := case13_a1 hG hd hX h hδA hδ₁ hδ₂ hδα hδβ₁ hδβ₂
  have hβ₁₂ := h.β₁β₂ hd
  have hall : ∀ η, c.IsFree b η → η = β₂ := by
    intro η hη
    by_contra hne
    by_cases h1 : η = β₁
    · subst h1
      by_cases hp : (c.kempeGraph δ η).Reachable a s₁
      · by_cases ht : c.IsFree t₁ η
        · exact case13_a3 hd hG h hη ht
        · exact case13_a4 hG hd hX h hδA hδ₁ hδ₂ hδα hδβ₁ hδβ₂ hη ht hp
      · exact case13_a2 hG hd hX h hδA hδ₁ hδ₂ hδα hδβ₁ hδβ₂ hη (Or.inr hp) (Or.inl hne)
    · exact case13_a2 hG hd hX h hδA hδ₁ hδ₂ hδα hδβ₁ hδβ₂ hη (Or.inl h1) (Or.inl hne)
  obtain ⟨η, hη⟩ := h.cm.exists_free_right
  have hβ₂b : c.IsFree b β₂ := hall η hη ▸ hη
  have hpass₂ : (c.kempeGraph δ β₂).Reachable a s₂ := by
    by_contra hp
    exact case13_a2 hG hd hX h hδA hδ₁ hδ₂ hδα hδβ₁ hδβ₂ hβ₂b (Or.inl hβ₁₂.symm) (Or.inr hp)
  have hγ₂a : c.IsFree a γ₂ :=
    h.γ₂A.resolve_right fun hb => (h.β₂γ₂ hd) (hall γ₂ hb).symm
  have hl := ksAB_link hG h.cm hδa hβ₂b
  have hnr : ∀ {w}, (c.IsFree w δ ∨ c.IsFree w β₂) → w ≠ a → w ≠ b →
      ¬ (c.kempeGraph δ β₂).Reachable a w := fun hw hwa hwb =>
    ksAB_not_reach hG h.cm hδa hβ₂b hw hwa hwb (Reachable.refl _)
  have hta := fun ε => kempeSwapCompl_isFree_of_reachable c δ β₂ (Reachable.refl a) ε
  have htb := fun ε => kempeSwapCompl_isFree_of_reachable c δ β₂ hl ε
  have hA' : ∀ ε, InA (kempeSwapCompl c δ β₂ a) a b ε ↔ InA c a b ε := by
    intro ε; unfold InA; rw [hta, htb]
  have hαδ : α ≠ δ := hδα.symm
  have hαβ₂ : α ≠ β₂ := h.αβ₂ hd
  have hγ₂δ : γ₂ ≠ δ := fun e => h.not_free_t₂ (e ▸ hδ₂)
  have hγ₂β₂ : γ₂ ≠ β₂ := (h.β₂γ₂ hd).symm
  have hγ₂α : γ₂ ≠ α := h.γ₁γ₂.symm
  set c' := kempeSwapCompl c δ β₂ a with hc'
  have hβ₂t₁ : c'.IsFree t₁ β₂ := (cfree_flip₁ c (hnr (Or.inl hδ₁) hd.at₁.symm hd.bt₁.symm)).2 hδ₁
  have hβ₂t₂ : c'.IsFree t₂ β₂ := (cfree_flip₁ c (hnr (Or.inl hδ₂) hd.at₂.symm hd.bt₂.symm)).2 hδ₂
  have hf' : IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ α γ₂ := by
    refine ⟨h.cm.kempeSwapCompl δ β₂ a, ccol_keep c h.cbu (Or.inl ⟨hαδ, hαβ₂⟩),
      ccol_keep c h.cus₁ (Or.inl ⟨hδβ₁.symm, hβ₁₂⟩), ?_, ccol_keep c h.cst₁ (Or.inl ⟨hαδ, hαβ₂⟩),
      ccol_keep c h.cst₂ (Or.inl ⟨hγ₂δ, hγ₂β₂⟩), (hta α).2 h.αa, (hA' β₁).2 h.β₁A,
      (hA' β₂).2 h.β₂A, (hA' α).2 h.γ₁A, (hA' γ₂).2 h.γ₂A, (cfree_of_ne c hαδ hαβ₂).2 h.γ₁t₂,
      (cfree_of_ne c hγ₂δ hγ₂β₂).2 h.γ₂t₁⟩
    rw [PEC.col_symm]
    exact ccol_keep c h.cs₂u (Or.inr hpass₂)
  have hγ₂a' : c'.IsFree a γ₂ := (hta γ₂).2 hγ₂a
  have hβ₂b' : c'.IsFree b β₂ := (htb β₂).2 hβ₂b
  have hs₂r : (c'.kempeGraph γ₂ β₂).Reachable t₂ s₂ :=
    (kempeGraph_adj_of_col (Or.inl hf'.ct₂s)).reachable
  have hur : (c'.kempeGraph γ₂ β₂).Reachable t₂ u := reachable_of_col hs₂r (Or.inr hf'.cs₂u)
  have hnu : ¬ (c'.kempeGraph γ₂ β₂).Reachable a u :=
    ksAB_not_reach hG hf'.cm hγ₂a' hβ₂b' (Or.inr hβ₂t₂) hd.at₂.symm hd.bt₂.symm hur
  have hns₂ : ¬ (c'.kempeGraph γ₂ β₂).Reachable a s₂ :=
    ksAB_not_reach hG hf'.cm hγ₂a' hβ₂b' (Or.inr hβ₂t₂) hd.at₂.symm hd.bt₂.symm hs₂r
  have hf'' : IsFork (c'.kempeSwap γ₂ β₂ a) a b u s₁ s₂ t₁ t₂ α β₁ β₂ α γ₂ := by
    refine ⟨hf'.cm.kempeSwap γ₂ β₂ a, ?_, kcol_keep c' hf'.cus₁ (Or.inr hnu),
      kcol_keep c' hf'.cus₂ (Or.inr hnu), kcol_keep c' hf'.cst₁ (Or.inl ⟨hγ₂α.symm, hαβ₂⟩),
      kcol_keep c' hf'.cst₂ (Or.inr hns₂),
      (ksAB_free_a_of_ne hG hf'.cm hγ₂a' hβ₂b' hγ₂α.symm hαβ₂).2 hf'.αa,
      (ksAB_inA hG hf'.cm hγ₂a' hβ₂b' β₁).2 hf'.β₁A, (ksAB_inA hG hf'.cm hγ₂a' hβ₂b' β₂).2 hf'.β₂A,
      (ksAB_inA hG hf'.cm hγ₂a' hβ₂b' α).2 hf'.γ₁A, (ksAB_inA hG hf'.cm hγ₂a' hβ₂b' γ₂).2 hf'.γ₂A,
      (ksAB_free_other hG hf'.cm hγ₂a' hβ₂b' hd.at₂.symm hd.bt₂.symm α).2 hf'.γ₁t₂,
      (ksAB_free_other hG hf'.cm hγ₂a' hβ₂b' hd.at₁.symm hd.bt₁.symm γ₂).2 hf'.γ₂t₁⟩
    rw [PEC.col_symm]
    exact kcol_keep c' hf'.cub (Or.inr hnu)
  have hγ₂b'' : (c'.kempeSwap γ₂ β₂ a).IsFree b γ₂ := ksAB_free_b hG hf'.cm hγ₂a' hβ₂b'
  by_cases hγ₂β₁ : γ₂ = β₁
  · subst hγ₂β₁
    exact case13_a3 hd hG hf'' hγ₂b'' hf''.γ₂t₁
  · obtain ⟨δ'', hA'', h₁'', h₂'', hα'', hβ₁'', hβ₂''⟩ := hdelta hf''
    exact case13_a2 hG hd hX hf'' hA'' h₁'' h₂'' hα'' hβ₁'' hβ₂'' hγ₂b'' (Or.inl hγ₂β₁)
      (Or.inl hγ₂β₂)
end Overfull
namespace Overfull
open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a b u s₁ s₂ t₁ t₂ : V} {α β₁ β₂ γ₂ : Fin G.maxDegree}
theorem case24_b1 (hG : IsClassTwo G) (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
    (hY : ∀ (c' : PEC G (Fin G.maxDegree)) (δ' : Fin G.maxDegree),
      IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ δ' γ₂ → δ' ≠ α → δ' ≠ β₁ → δ' ≠ β₂ → False)
    {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ β₂ γ₂)
    {δ : Fin G.maxDegree} (hδ : IsDelta c a b t₁ t₂ α β₁ β₂ δ) :
    (c.kempeGraph δ β₂).Reachable t₁ s₂ := by
  obtain ⟨hδA, hδ₁, hδ₂, hδα, hδβ₁, hδβ₂⟩ := hδ
  by_contra hn
  have hnu : ¬ (c.kempeGraph δ β₂).Reachable t₁ u := fun r =>
    hn (reachable_of_col r (Or.inr h.cus₂))
  have hγ₂δ : γ₂ ≠ δ := fun e => h.not_free_t₂ (e ▸ hδ₂)
  have hγ₂β₂ : γ₂ ≠ β₂ := (h.β₂γ₂ hd).symm
  have ht₂ : ¬ (c.kempeGraph δ β₂).Reachable t₁ t₂ := fun r =>
    hd.t₁t₂ (eq_of_reachable_of_free_both c hδ₂ h.γ₁t₂ r.symm)
  have hkeep := fun (z : V) (hz : z = a ∨ z = b) =>
    kempeSwap_keeps_ab hG h.cm hδA h.β₂A (Or.inl hδ₁) hd.at₁.symm hd.bt₁.symm hz
  have hA := inA_kempeSwap_keeps hG h.cm hδA h.β₂A (Or.inl hδ₁) hd.at₁.symm hd.bt₁.symm
  refine hY (c.kempeSwap δ β₂ t₁) δ ⟨h.cm.kempeSwap δ β₂ t₁,
    kcol_keep c h.cbu (Or.inl ⟨hδα.symm, h.αβ₂ hd⟩),
    kcol_keep c h.cus₁ (Or.inl ⟨hδβ₁.symm, h.β₁β₂ hd⟩), kcol_keep c h.cus₂ (Or.inr hnu), ?_,
    kcol_keep c h.cst₂ (Or.inl ⟨hγ₂δ, hγ₂β₂⟩), (hkeep a (Or.inl rfl) α).2 h.αa, (hA β₁).2 h.β₁A,
    (hA β₂).2 h.β₂A, (hA δ).2 hδA, (hA γ₂).2 h.γ₂A, (kfree_off c ht₂ δ).2 hδ₂,
    (kfree_of_ne c hγ₂δ hγ₂β₂).2 h.γ₂t₁⟩ hδα hδβ₁ hδβ₂
  rw [PEC.col_symm]
  exact kcol_flip₂ c h.ct₁s (Reachable.refl t₁)
theorem case24_b2 (hG : IsClassTwo G) (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
    (hZ : ∀ c' : PEC G (Fin G.maxDegree), IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ α γ₂ → False)
    {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ β₂ γ₂)
    (hγ₂α : γ₂ ≠ α) (hβ₂b : c.IsFree b β₂) (hα₁ : c.IsFree t₁ α) (hα₂ : c.IsFree t₂ α) :
    False := by
  have hl := ksAB_link hG h.cm h.αa hβ₂b
  have hub := reachable_of_col hl (Or.inl h.cbu)
  have hnu : ¬ (c.kempeGraph α β₂).Reachable t₁ u := fun r =>
    ksAB_not_reach hG h.cm h.αa hβ₂b (Or.inl hα₁) hd.at₁.symm hd.bt₁.symm r hub
  have ht₂ : ¬ (c.kempeGraph α β₂).Reachable t₁ t₂ := fun r =>
    hd.t₁t₂ (eq_of_reachable_of_free_both c hα₂ h.γ₁t₂ r.symm)
  have hγ₂β₂ : γ₂ ≠ β₂ := (h.β₂γ₂ hd).symm
  have hkeep := fun (z : V) (hz : z = a ∨ z = b) =>
    kempeSwap_keeps_ab hG h.cm (Or.inl h.αa) h.β₂A (Or.inl hα₁) hd.at₁.symm hd.bt₁.symm hz
  have hA := inA_kempeSwap_keeps hG h.cm (Or.inl h.αa) h.β₂A (Or.inl hα₁) hd.at₁.symm
    hd.bt₁.symm
  refine hZ (c.kempeSwap α β₂ t₁) ⟨h.cm.kempeSwap α β₂ t₁, ?_,
    kcol_keep c h.cus₁ (Or.inl ⟨(h.αβ₁ hd).symm, h.β₁β₂ hd⟩), kcol_keep c h.cus₂ (Or.inr hnu), ?_,
    kcol_keep c h.cst₂ (Or.inl ⟨hγ₂α, hγ₂β₂⟩), (hkeep a (Or.inl rfl) α).2 h.αa, (hA β₁).2 h.β₁A,
    (hA β₂).2 h.β₂A, (hA α).2 (Or.inl h.αa), (hA γ₂).2 h.γ₂A, (kfree_off c ht₂ α).2 hα₂,
    (kfree_of_ne c hγ₂α hγ₂β₂).2 h.γ₂t₁⟩
  · rw [PEC.col_symm]
    exact kcol_keep c h.cub (Or.inr hnu)
  · rw [PEC.col_symm]
    exact kcol_flip₂ c h.ct₁s (Reachable.refl t₁)
theorem case24_b3 (hG : IsClassTwo G) (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
    (hY : ∀ (c' : PEC G (Fin G.maxDegree)) (δ' : Fin G.maxDegree),
      IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ δ' γ₂ → δ' ≠ α → δ' ≠ β₁ → δ' ≠ β₂ → False)
    (hZ : ∀ c' : PEC G (Fin G.maxDegree), IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ α γ₂ → False)
    {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ β₂ γ₂)
    (hγ₂α : γ₂ ≠ α) {δ : Fin G.maxDegree} (hδ : IsDelta c a b t₁ t₂ α β₁ β₂ δ)
    (hδb : c.IsFree b δ) (hα₁ : c.IsFree t₁ α) (hα₂ : c.IsFree t₂ α) : False := by
  by_cases hβ₂b : c.IsFree b β₂
  · exact case24_b2 hG hd hZ h hγ₂α hβ₂b hα₁ hα₂
  have hβ₂a : c.IsFree a β₂ := h.β₂A.resolve_right hβ₂b
  have hb1 := case24_b1 hG hd hY h hδ
  obtain ⟨hδA, hδ₁, hδ₂, hδα, hδβ₁, hδβ₂⟩ := hδ
  rw [kempeGraph_comm] at hb1
  have hus : (c.kempeGraph β₂ δ).Reachable t₁ u := reachable_of_col hb1 (Or.inl h.cs₂u)
  have hnr : ∀ {x}, (c.kempeGraph β₂ δ).Reachable t₁ x → ¬ (c.kempeGraph β₂ δ).Reachable a x :=
    fun hx => ksAB_not_reach hG h.cm hβ₂a hδb (Or.inr hδ₁) hd.at₁.symm hd.bt₁.symm hx
  have hγ₂δ : γ₂ ≠ δ := fun e => h.not_free_t₂ (e ▸ hδ₂)
  have hf := h.of_swapAB hG hd hβ₂a hδb (h.αβ₂ hd)
    (kcol_keep c h.cbu (Or.inl ⟨h.αβ₂ hd, hδα.symm⟩))
    (kcol_keep c h.cus₁ (Or.inl ⟨h.β₁β₂ hd, hδβ₁.symm⟩)) (kcol_keep c h.cus₂ (Or.inr (hnr hus)))
    (by rw [PEC.col_symm]; exact kcol_keep c h.ct₁s (Or.inr (hnr (Reachable.refl t₁))))
    (kcol_keep c h.cst₂ (Or.inl ⟨(h.β₂γ₂ hd).symm, hγ₂δ⟩))
  exact case24_b2 hG hd hZ hf hγ₂α (ksAB_free_b hG h.cm hβ₂a hδb)
    ((ksAB_free_other hG h.cm hβ₂a hδb hd.at₁.symm hd.bt₁.symm α).2 hα₁)
    ((ksAB_free_other hG h.cm hβ₂a hδb hd.at₂.symm hd.bt₂.symm α).2 hα₂)
theorem case24_delta (hH : ForkHyp G a b t₁ t₂) {c : PEC G (Fin G.maxDegree)}
    (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ β₂ γ₂) :
    ∃ δ, IsDelta c a b t₁ t₂ α β₁ β₂ δ := by
  obtain ⟨δ, h1, h2, hA, ht₁, ht₂⟩ := (hH c h.cm).1 α β₁
  exact ⟨δ, hA, ht₁, ht₂, h1, h2, fun e => h.not_free_t₁ (e ▸ ht₁)⟩
theorem case24_b4 (hG : IsClassTwo G) (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
    (hH : ForkHyp G a b t₁ t₂)
    (hY : ∀ (c' : PEC G (Fin G.maxDegree)) (δ' : Fin G.maxDegree),
      IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ δ' γ₂ → δ' ≠ α → δ' ≠ β₁ → δ' ≠ β₂ → False)
    (hZ : ∀ c' : PEC G (Fin G.maxDegree), IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ α γ₂ → False)
    {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ β₂ γ₂)
    (hγ₂α : γ₂ ≠ α) {δ : Fin G.maxDegree} (hδ : IsDelta c a b t₁ t₂ α β₁ β₂ δ) :
    c.IsFree a δ := by
  obtain ⟨hδA, hδ₁, hδ₂, hδα, hδβ₁, hδβ₂⟩ := hδ
  by_contra hδa
  have hδb : c.IsFree b δ := hδA.resolve_left hδa
  have hl := ksAB_link hG h.cm h.αa hδb
  have hnr : ∀ {w}, (c.IsFree w α ∨ c.IsFree w δ) → w ≠ a → w ≠ b →
      ¬ (c.kempeGraph α δ).Reachable a w := fun hw hwa hwb =>
    ksAB_not_reach hG h.cm h.αa hδb hw hwa hwb (Reachable.refl _)
  have hta := fun ε => kempeSwapCompl_isFree_of_reachable c α δ (Reachable.refl a) ε
  have htb := fun ε => kempeSwapCompl_isFree_of_reachable c α δ hl ε
  have hA' : ∀ ε, InA (kempeSwapCompl c α δ a) a b ε ↔ InA c a b ε := by
    intro ε; unfold InA; rw [hta, htb]
  have hγ₂δ : γ₂ ≠ δ := fun e => h.not_free_t₂ (e ▸ hδ₂)
  have hβ₁α := (h.αβ₁ hd).symm
  have hβ₂α := (h.αβ₂ hd).symm
  set c' := kempeSwapCompl c α δ a with hc'
  have hα₁ : c'.IsFree t₁ α := (cfree_flip₂ c (hnr (Or.inr hδ₁) hd.at₁.symm hd.bt₁.symm)).2 hδ₁
  have hα₂ : c'.IsFree t₂ α := (cfree_flip₂ c (hnr (Or.inr hδ₂) hd.at₂.symm hd.bt₂.symm)).2 hδ₂
  have hf : IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ β₂ γ₂ :=
    ⟨h.cm.kempeSwapCompl α δ a, ccol_keep c h.cbu (Or.inr hl),
      ccol_keep c h.cus₁ (Or.inl ⟨hβ₁α, hδβ₁.symm⟩), ccol_keep c h.cus₂ (Or.inl ⟨hβ₂α, hδβ₂.symm⟩),
      ccol_keep c h.cst₁ (Or.inl ⟨hβ₂α, hδβ₂.symm⟩), ccol_keep c h.cst₂ (Or.inl ⟨hγ₂α, hγ₂δ⟩),
      (hta α).2 h.αa, (hA' β₁).2 h.β₁A, (hA' β₂).2 h.β₂A, (hA' β₂).2 h.γ₁A, (hA' γ₂).2 h.γ₂A,
      (cfree_of_ne c hβ₂α hδβ₂.symm).2 h.γ₁t₂, (cfree_of_ne c hγ₂α hγ₂δ).2 h.γ₂t₁⟩
  have hδb' : c'.IsFree b δ := (htb δ).2 hδb
  obtain ⟨δ', hδ'⟩ := case24_delta hH hf
  by_cases hb' : c'.IsFree b δ'
  · exact case24_b3 hG hd hY hZ hf hγ₂α hδ' hb' hα₁ hα₂
  obtain ⟨hA'', h₁'', h₂'', hα'', hβ₁'', hβ₂''⟩ := hδ'
  have ha' : c'.IsFree a δ' := hA''.resolve_right hb'
  have hγ₂δ' : γ₂ ≠ δ' := fun e => hf.not_free_t₂ (e ▸ h₂'')
  have hf' := hf.of_swapAB hG hd ha' hδb' hα''.symm
    (kcol_keep c' hf.cbu (Or.inl ⟨hα''.symm, hδα.symm⟩))
    (kcol_keep c' hf.cus₁ (Or.inl ⟨hβ₁''.symm, hδβ₁.symm⟩))
    (kcol_keep c' hf.cus₂ (Or.inl ⟨hβ₂''.symm, hδβ₂.symm⟩))
    (kcol_keep c' hf.cst₁ (Or.inl ⟨hβ₂''.symm, hδβ₂.symm⟩))
    (kcol_keep c' hf.cst₂ (Or.inl ⟨hγ₂δ', hγ₂δ⟩))
  exact case24_b3 hG hd hY hZ hf' hγ₂α
    (IsDelta.of_swapAB hG hf.cm hd.at₁ hd.at₂ hd.bt₁ hd.bt₂
      ⟨hA'', h₁'', h₂'', hα'', hβ₁'', hβ₂''⟩ ha' hδb')
    (ksAB_free_b hG hf.cm ha' hδb')
    ((ksAB_free_other hG hf.cm ha' hδb' hd.at₁.symm hd.bt₁.symm α).2 hα₁)
    ((ksAB_free_other hG hf.cm ha' hδb' hd.at₂.symm hd.bt₂.symm α).2 hα₂)
theorem case24_b5 (hG : IsClassTwo G) (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
    (hH : ForkHyp G a b t₁ t₂)
    (hY : ∀ (c' : PEC G (Fin G.maxDegree)) (δ' : Fin G.maxDegree),
      IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ δ' γ₂ → δ' ≠ α → δ' ≠ β₁ → δ' ≠ β₂ → False)
    (hZ : ∀ c' : PEC G (Fin G.maxDegree), IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ α γ₂ → False)
    {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ β₂ γ₂)
    (hγ₂α : γ₂ ≠ α) {δ : Fin G.maxDegree} (hδ : IsDelta c a b t₁ t₂ α β₁ β₂ δ)
    (hβ₂b : c.IsFree b β₂) : False := by
  have hδa := case24_b4 hG hd hH hY hZ h hγ₂α hδ
  have hb1 := case24_b1 hG hd hY h hδ
  have hδ' := hδ
  obtain ⟨hδA, hδ₁, hδ₂, hδα, hδβ₁, hδβ₂⟩ := hδ
  have hus : (c.kempeGraph δ β₂).Reachable t₁ u := reachable_of_col hb1 (Or.inr h.cs₂u)
  have hnr : ∀ {x}, (c.kempeGraph δ β₂).Reachable t₁ x → ¬ (c.kempeGraph δ β₂).Reachable a x :=
    fun hx => ksAB_not_reach hG h.cm hδa hβ₂b (Or.inl hδ₁) hd.at₁.symm hd.bt₁.symm hx
  have hγ₂δ : γ₂ ≠ δ := fun e => h.not_free_t₂ (e ▸ hδ₂)
  have hf := h.of_swapAB hG hd hδa hβ₂b hδα.symm
    (kcol_keep c h.cbu (Or.inl ⟨hδα.symm, h.αβ₂ hd⟩))
    (kcol_keep c h.cus₁ (Or.inl ⟨hδβ₁.symm, h.β₁β₂ hd⟩)) (kcol_keep c h.cus₂ (Or.inr (hnr hus)))
    (by rw [PEC.col_symm]; exact kcol_keep c h.ct₁s (Or.inr (hnr (Reachable.refl t₁))))
    (kcol_keep c h.cst₂ (Or.inl ⟨hγ₂δ, (h.β₂γ₂ hd).symm⟩))
  have hδb' := ksAB_free_b hG h.cm hδa hβ₂b
  have hδa' := case24_b4 hG hd hH hY hZ hf hγ₂α
    (IsDelta.of_swapAB hG h.cm hd.at₁ hd.at₂ hd.bt₁ hd.bt₂ hδ' hδa hβ₂b)
  exact (hf.cm.ab_facts hG).1 δ hδa' hδb'
theorem case24_b6 (hG : IsClassTwo G) (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
    (hH : ForkHyp G a b t₁ t₂)
    (hY : ∀ (c' : PEC G (Fin G.maxDegree)) (δ' : Fin G.maxDegree),
      IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ δ' γ₂ → δ' ≠ α → δ' ≠ β₁ → δ' ≠ β₂ → False)
    (hZ : ∀ c' : PEC G (Fin G.maxDegree), IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ α γ₂ → False)
    {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ β₂ γ₂)
    (hγ₂α : γ₂ ≠ α) {δ : Fin G.maxDegree} (hδ : IsDelta c a b t₁ t₂ α β₁ β₂ δ)
    (hβ₂a : c.IsFree a β₂) {η : Fin G.maxDegree} (hηb : c.IsFree b η)
    (hpass : η ≠ β₁ ∨ ¬ (c.kempeGraph δ η).Reachable a s₁) : False := by
  have hδa := case24_b4 hG hd hH hY hZ h hγ₂α hδ
  have hδ' := hδ
  obtain ⟨hδA, hδ₁, hδ₂, hδα, hδβ₁, hδβ₂⟩ := hδ
  obtain ⟨hdis, -⟩ := h.cm.ab_facts hG
  have hαη : α ≠ η := fun e => hdis α h.αa (e ▸ hηb)
  have hβ₂η : β₂ ≠ η := fun e => hdis β₂ hβ₂a (e ▸ hηb)
  have hnr₂ : ¬ (c.kempeGraph δ η).Reachable a t₂ :=
    ksAB_not_reach hG h.cm hδa hηb (Or.inl hδ₂) hd.at₂.symm hd.bt₂.symm (Reachable.refl t₂)
  have hf := h.of_swapAB hG hd hδa hηb hδα.symm (kcol_keep c h.cbu (Or.inl ⟨hδα.symm, hαη⟩))
    (by
      rw [PEC.col_symm]
      exact kcol_keep c h.cs₁u (hpass.elim (fun hne => Or.inl ⟨hδβ₁.symm, hne.symm⟩) Or.inr))
    (kcol_keep c h.cus₂ (Or.inl ⟨hδβ₂.symm, hβ₂η⟩))
    (kcol_keep c h.cst₁ (Or.inl ⟨hδβ₂.symm, hβ₂η⟩))
    (by rw [PEC.col_symm]; exact kcol_keep c h.ct₂s (Or.inr hnr₂))
  have hδa' := case24_b4 hG hd hH hY hZ hf hγ₂α
    (IsDelta.of_swapAB hG h.cm hd.at₁ hd.at₂ hd.bt₁ hd.bt₂ hδ' hδa hηb)
  exact (hf.cm.ab_facts hG).1 δ hδa' (ksAB_free_b hG h.cm hδa hηb)
theorem case24 (hG : IsClassTwo G) (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
    (hH : ForkHyp G a b t₁ t₂)
    (hY : ∀ (c' : PEC G (Fin G.maxDegree)) (δ' : Fin G.maxDegree),
      IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ δ' γ₂ → δ' ≠ α → δ' ≠ β₁ → δ' ≠ β₂ → False)
    (hZ : ∀ c' : PEC G (Fin G.maxDegree), IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ α γ₂ → False)
    (hW : γ₂ = β₁ → ∀ (c' : PEC G (Fin G.maxDegree)) (δ' : Fin G.maxDegree),
      IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ β₂ δ' → δ' ≠ α → δ' ≠ β₁ → δ' ≠ β₂ → False)
    {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ β₂ γ₂)
    (hγ₂α : γ₂ ≠ α) : False := by
  obtain ⟨δ, hδ⟩ := case24_delta hH h
  have hδa := case24_b4 hG hd hH hY hZ h hγ₂α hδ
  have hβ₂a : c.IsFree a β₂ :=
    h.β₂A.resolve_right fun hb => case24_b5 hG hd hH hY hZ h hγ₂α hδ hb
  obtain ⟨η, hη⟩ := h.cm.exists_free_right
  have hηβ₁ : η = β₁ := by
    by_contra hne
    exact case24_b6 hG hd hH hY hZ h hγ₂α hδ hβ₂a hη (Or.inl hne)
  subst hηβ₁
  have hpass : (c.kempeGraph δ η).Reachable a s₁ := by
    by_contra hp
    exact case24_b6 hG hd hH hY hZ h hγ₂α hδ hβ₂a hη (Or.inr hp)
  have hδ' := hδ
  obtain ⟨hδA, hδ₁, hδ₂, hδα, hδβ₁, hδβ₂⟩ := hδ
  have hl := ksAB_link hG h.cm hδa hη
  have hnr : ∀ {w}, (c.IsFree w δ ∨ c.IsFree w η) → w ≠ a → w ≠ b →
      ¬ (c.kempeGraph δ η).Reachable a w := fun hw hwa hwb =>
    ksAB_not_reach hG h.cm hδa hη hw hwa hwb (Reachable.refl _)
  have hta := fun ε => kempeSwapCompl_isFree_of_reachable c δ η (Reachable.refl a) ε
  have htb := fun ε => kempeSwapCompl_isFree_of_reachable c δ η hl ε
  have hA' : ∀ ε, InA (kempeSwapCompl c δ η a) a b ε ↔ InA c a b ε := by
    intro ε; unfold InA; rw [hta, htb]
  have hnt₁ := hnr (Or.inl hδ₁) hd.at₁.symm hd.bt₁.symm
  have hnt₂ := hnr (Or.inl hδ₂) hd.at₂.symm hd.bt₂.symm
  have hαδ : α ≠ δ := hδα.symm
  have hαη : α ≠ η := h.αβ₁ hd
  have hβ₂δ : β₂ ≠ δ := hδβ₂.symm
  have hβ₂η : β₂ ≠ η := (h.β₁β₂ hd).symm
  have hγ₂δ : γ₂ ≠ δ := fun e => h.not_free_t₂ (e ▸ hδ₂)
  set c' := kempeSwapCompl c δ η a with hc'
  have hcbu : c'.col b u = some α := ccol_keep c h.cbu (Or.inl ⟨hαδ, hαη⟩)
  have hcus₁ : c'.col u s₁ = some η := by
    rw [PEC.col_symm]; exact ccol_keep c h.cs₁u (Or.inr hpass)
  have hcus₂ : c'.col u s₂ = some β₂ := ccol_keep c h.cus₂ (Or.inl ⟨hβ₂δ, hβ₂η⟩)
  have hcst₁ : c'.col s₁ t₁ = some β₂ := ccol_keep c h.cst₁ (Or.inl ⟨hβ₂δ, hβ₂η⟩)
  by_cases h4 : γ₂ = η
  ·
    subst h4
    have hcst₂ : c'.col s₂ t₂ = some δ := by
      rw [PEC.col_symm]; exact ccol_flip₂ c h.ct₂s hnt₂
    refine hW rfl c' δ ⟨h.cm.kempeSwapCompl δ γ₂ a, hcbu, hcus₁, hcus₂, hcst₁, hcst₂,
      (hta α).2 h.αa, (hA' γ₂).2 h.β₁A, (hA' β₂).2 h.β₂A, (hA' β₂).2 h.γ₁A, (hA' δ).2 hδA,
      (cfree_of_ne c hβ₂δ hβ₂η).2 h.γ₁t₂, (cfree_flip₂ c hnt₁).2 h.γ₂t₁⟩ hδα hδβ₁ hδβ₂
  ·
    have hcst₂ : c'.col s₂ t₂ = some γ₂ := ccol_keep c h.cst₂ (Or.inl ⟨hγ₂δ, h4⟩)
    have hf : IsFork c' a b u s₁ s₂ t₁ t₂ α η β₂ β₂ γ₂ :=
      ⟨h.cm.kempeSwapCompl δ η a, hcbu, hcus₁, hcus₂, hcst₁, hcst₂, (hta α).2 h.αa,
        (hA' η).2 h.β₁A, (hA' β₂).2 h.β₂A, (hA' β₂).2 h.γ₁A, (hA' γ₂).2 h.γ₂A,
        (cfree_of_ne c hβ₂δ hβ₂η).2 h.γ₁t₂, (cfree_of_ne c hγ₂δ h4).2 h.γ₂t₁⟩
    have hηt₁ : c'.IsFree t₁ η := (cfree_flip₁ c hnt₁).2 hδ₁
    have hβ₂a' : c'.IsFree a β₂ := (hta β₂).2 hβ₂a
    have hηb' : c'.IsFree b η := (htb η).2 hη
    have hs₁ : (c'.kempeGraph β₂ η).Reachable t₁ s₁ :=
      (kempeGraph_adj_of_col (Or.inl hf.ct₁s)).reachable
    have hu : (c'.kempeGraph β₂ η).Reachable t₁ u := reachable_of_col hs₁ (Or.inr hf.cs₁u)
    have hnr' : ∀ {x}, (c'.kempeGraph β₂ η).Reachable t₁ x →
        ¬ (c'.kempeGraph β₂ η).Reachable a x := fun hx =>
      ksAB_not_reach hG hf.cm hβ₂a' hηb' (Or.inr hηt₁) hd.at₁.symm hd.bt₁.symm hx
    have hf' := hf.of_swapAB hG hd hβ₂a' hηb' (h.αβ₂ hd)
      (kcol_keep c' hf.cbu (Or.inl ⟨h.αβ₂ hd, hαη⟩)) (kcol_keep c' hf.cus₁ (Or.inr (hnr' hu)))
      (kcol_keep c' hf.cus₂ (Or.inr (hnr' hu)))
      (by rw [PEC.col_symm]; exact kcol_keep c' hf.ct₁s (Or.inr (hnr' (Reachable.refl t₁))))
      (kcol_keep c' hf.cst₂ (Or.inl ⟨(h.β₂γ₂ hd).symm, h4⟩))
    obtain ⟨δ'', hδ''⟩ := case24_delta hH hf'
    exact case24_b5 hG hd hH hY hZ hf' hγ₂α hδ'' (ksAB_free_b hG hf.cm hβ₂a' hηb')
end Overfull
namespace Overfull
open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a b u s₁ s₂ t₁ t₂ : V}
theorem Rainbow.swap {k : ℕ} {α β₁ β₂ γ₁ γ₂ : Fin k} (r : Rainbow α β₁ β₂ γ₁ γ₂) :
    Rainbow α β₂ β₁ γ₂ γ₁ :=
  ⟨r.2.2.1, r.2.2.2, r.1, r.2.1⟩
def NoRainbow (G : SimpleGraph V) [DecidableRel G.Adj] (a b u s₁ s₂ t₁ t₂ : V) : Prop :=
  ∀ (c : PEC G (Fin G.maxDegree)) (α β₁ β₂ γ₁ γ₂ : Fin G.maxDegree),
    IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂ → Rainbow α β₁ β₂ γ₁ γ₂ → False
theorem NoRainbow.swap (hR : NoRainbow G a b u s₁ s₂ t₁ t₂) : NoRainbow G a b u s₂ s₁ t₂ t₁ :=
  fun c _ _ _ _ _ h r => hR c _ _ _ _ _ h.swap r.swap
variable (hG : IsClassTwo G)
include hG
theorem fork_case1 (hd : Distinct7 a b u s₁ s₂ t₁ t₂) (hH : ForkHyp G a b t₁ t₂)
    (hR : NoRainbow G a b u s₁ s₂ t₁ t₂) {c : PEC G (Fin G.maxDegree)}
    {α β₁ β₂ γ₂ : Fin G.maxDegree} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ α γ₂)
    (hγ₂β₁ : γ₂ ≠ β₁) : False :=
  case13 hG hd hH (fun c' _ h' hα _ hβ₂ => hR c' _ _ _ _ _ h' ⟨hα, hβ₂, h.γ₁γ₂.symm, hγ₂β₁⟩) h
theorem fork_case2 (hd : Distinct7 a b u s₁ s₂ t₁ t₂) (hH : ForkHyp G a b t₁ t₂)
    (hR : NoRainbow G a b u s₁ s₂ t₁ t₂) {c : PEC G (Fin G.maxDegree)}
    {α β₁ β₂ γ₂ : Fin G.maxDegree} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ β₂ γ₂)
    (hγ₂α : γ₂ ≠ α) (hγ₂β₁ : γ₂ ≠ β₁) : False :=
  case24 hG hd hH (fun c' _ h' hα _ hβ₂ => hR c' _ _ _ _ _ h' ⟨hα, hβ₂, hγ₂α, hγ₂β₁⟩)
    (fun _ h' => fork_case1 hG hd hH hR h' hγ₂β₁) (fun e => absurd e hγ₂β₁) h hγ₂α
theorem fork_case3 (hd : Distinct7 a b u s₁ s₂ t₁ t₂) (hH : ForkHyp G a b t₁ t₂)
    (hR : NoRainbow G a b u s₁ s₂ t₁ t₂) {c : PEC G (Fin G.maxDegree)}
    {α β₁ β₂ : Fin G.maxDegree} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ α β₁) : False :=
  case13 hG hd hH
    (fun _ _ h' hα _ hβ₂ => fork_case2 hG hd.swap hH.swap hR.swap h'.swap hα hβ₂) h
theorem fork_case4 (hd : Distinct7 a b u s₁ s₂ t₁ t₂) (hH : ForkHyp G a b t₁ t₂)
    (hR : NoRainbow G a b u s₁ s₂ t₁ t₂) {c : PEC G (Fin G.maxDegree)}
    {α β₁ β₂ : Fin G.maxDegree} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ β₂ β₁) : False :=
  case24 hG hd hH
    (fun _ _ h' hα _ hβ₂ => fork_case2 hG hd.swap hH.swap hR.swap h'.swap hα hβ₂)
    (fun _ h' => fork_case3 hG hd hH hR h')
    (fun _ _ _ h' hα hβ₁ _ => fork_case2 hG hd hH hR h' hα hβ₁) h (h.αβ₁ hd).symm
theorem claim56 (hd : Distinct7 a b u s₁ s₂ t₁ t₂) (hH : ForkHyp G a b t₁ t₂)
    (hR : NoRainbow G a b u s₁ s₂ t₁ t₂) (c : PEC G (Fin G.maxDegree))
    (α β₁ β₂ γ₁ γ₂ : Fin G.maxDegree) (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂) : False := by
  by_cases h1 : γ₁ = α
  · subst h1
    by_cases h2 : γ₂ = β₁
    · subst h2
      exact fork_case3 hG hd hH hR h
    · exact fork_case1 hG hd hH hR h h2
  by_cases h2 : γ₁ = β₂
  · subst h2
    by_cases h3 : γ₂ = β₁
    · subst h3
      exact fork_case4 hG hd hH hR h
    by_cases h4 : γ₂ = α
    · subst h4
      exact fork_case3 hG hd.swap hH.swap hR.swap h.swap
    · exact fork_case2 hG hd hH hR h h4 h3
  by_cases h3 : γ₂ = α
  · subst h3
    exact fork_case1 hG hd.swap hH.swap hR.swap h.swap h2
  by_cases h4 : γ₂ = β₁
  · subst h4
    exact fork_case2 hG hd.swap hH.swap hR.swap h.swap h1 h2
  exact hR c _ _ _ _ _ h ⟨h1, h2, h3, h4⟩
end Overfull
namespace Overfull
open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a b u s₁ s₂ t₁ t₂ : V}
def Both {k : ℕ} (c : PEC G (Fin k)) (t₁ t₂ : V) (x : Fin k) : Prop :=
  c.IsFree t₁ x ∧ c.IsFree t₂ x
open Classical in
noncomputable def tval {k : ℕ} (c : PEC G (Fin k)) (t₁ t₂ : V) (α β₁ β₂ : Fin k) : ℕ :=
  (if Both c t₁ t₂ α then 1 else 0) + (if Both c t₁ t₂ β₁ then 1 else 0) +
    (if Both c t₁ t₂ β₂ then 1 else 0)
section tval
variable {k : ℕ} {c c' : PEC G (Fin k)} {α β₁ β₂ : Fin k}
open Classical
theorem ind_le {p q : Prop} (h : p → q) : (if p then 1 else 0) ≤ (if q then 1 else 0) := by
  by_cases hp : p
  · rw [if_pos hp, if_pos (h hp)]
  · rw [if_neg hp]; exact Nat.zero_le _
theorem ind_eq {p q : Prop} (h : p ↔ q) : (if p then 1 else 0) = (if q then 1 else 0) := by
  by_cases hp : p
  · rw [if_pos hp, if_pos (h.1 hp)]
  · rw [if_neg hp, if_neg (fun hq => hp (h.2 hq))]
theorem tval_swap : tval c t₂ t₁ α β₂ β₁ = tval c t₁ t₂ α β₁ β₂ := by
  unfold tval Both
  rw [ind_eq (and_comm (a := c.IsFree t₂ α)), ind_eq (and_comm (a := c.IsFree t₂ β₂)),
    ind_eq (and_comm (a := c.IsFree t₂ β₁))]
  omega
theorem tval_le_of (h0 : Both c t₁ t₂ α → Both c' t₁ t₂ α)
    (h1 : Both c t₁ t₂ β₁ → Both c' t₁ t₂ β₁) (h2 : Both c t₁ t₂ β₂ → Both c' t₁ t₂ β₂) :
    tval c t₁ t₂ α β₁ β₂ ≤ tval c' t₁ t₂ α β₁ β₂ := by
  unfold tval
  have := ind_le h0
  have := ind_le h1
  have := ind_le h2
  omega
theorem tval_eq_of (h0 : Both c' t₁ t₂ α ↔ Both c t₁ t₂ α)
    (h1 : Both c' t₁ t₂ β₁ ↔ Both c t₁ t₂ β₁) (h2 : Both c' t₁ t₂ β₂ ↔ Both c t₁ t₂ β₂) :
    tval c' t₁ t₂ α β₁ β₂ = tval c t₁ t₂ α β₁ β₂ := by
  unfold tval
  rw [ind_eq h0, ind_eq h1, ind_eq h2]
theorem tval_lt_α (h0 : ¬ Both c t₁ t₂ α) (h0' : Both c' t₁ t₂ α)
    (h1 : Both c t₁ t₂ β₁ → Both c' t₁ t₂ β₁) (h2 : Both c t₁ t₂ β₂ → Both c' t₁ t₂ β₂) :
    tval c t₁ t₂ α β₁ β₂ < tval c' t₁ t₂ α β₁ β₂ := by
  unfold tval
  rw [if_neg h0, if_pos h0']
  have := ind_le h1
  have := ind_le h2
  omega
theorem tval_lt_β₁ (h0 : Both c t₁ t₂ α → Both c' t₁ t₂ α) (h1 : ¬ Both c t₁ t₂ β₁)
    (h1' : Both c' t₁ t₂ β₁) (h2 : Both c t₁ t₂ β₂ → Both c' t₁ t₂ β₂) :
    tval c t₁ t₂ α β₁ β₂ < tval c' t₁ t₂ α β₁ β₂ := by
  unfold tval
  rw [if_neg h1, if_pos h1']
  have := ind_le h0
  have := ind_le h2
  omega
theorem tval_exchange (h0 : Both c t₁ t₂ α) (h0' : ¬ Both c' t₁ t₂ α) (h1 : ¬ Both c t₁ t₂ β₁)
    (h1' : Both c' t₁ t₂ β₁) (h2 : Both c' t₁ t₂ β₂ ↔ Both c t₁ t₂ β₂) :
    tval c' t₁ t₂ α β₁ β₂ = tval c t₁ t₂ α β₁ β₂ := by
  unfold tval
  rw [if_pos h0, if_neg h0', if_neg h1, if_pos h1', ind_eq h2, Nat.zero_add]
theorem all_of_tval (h : 3 ≤ tval c t₁ t₂ α β₁ β₂) :
    Both c t₁ t₂ α ∧ Both c t₁ t₂ β₁ ∧ Both c t₁ t₂ β₂ := by
  unfold tval at h
  by_cases h0 : Both c t₁ t₂ α <;> by_cases h1 : Both c t₁ t₂ β₁ <;>
    by_cases h2 : Both c t₁ t₂ β₂ <;> simp only [h0, h1, h2, if_true, if_false] at h <;>
    first | exact ⟨h0, h1, h2⟩ | omega
end tval
def Up57 (G : SimpleGraph V) [DecidableRel G.Adj] (a b u s₁ s₂ t₁ t₂ : V)
    (α β₁ β₂ γ₁ γ₂ : Fin G.maxDegree) (k : ℕ) : Prop :=
  ∀ c' : PEC G (Fin G.maxDegree), IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂ →
    k < tval c' t₁ t₂ α β₁ β₂ → False
theorem Up57.swap {α β₁ β₂ γ₁ γ₂ : Fin G.maxDegree} {k : ℕ}
    (h : Up57 G a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂ k) :
    Up57 G a b u s₂ s₁ t₂ t₁ α β₂ β₁ γ₂ γ₁ k := fun c' hf hk =>
  h c' hf.swap (by rw [tval_swap] at hk; exact hk)
theorem delta57 (hH : ForkHyp G a b t₁ t₂) {c : PEC G (Fin G.maxDegree)}
    {α β₁ β₂ γ₁ γ₂ : Fin G.maxDegree} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂)
    (hn : ¬ (Both c t₁ t₂ α ∧ Both c t₁ t₂ β₁ ∧ Both c t₁ t₂ β₂)) :
    ∃ δ, IsDelta c a b t₁ t₂ α β₁ β₂ δ := by
  by_cases h0 : Both c t₁ t₂ α
  · by_cases h1 : Both c t₁ t₂ β₁
    · obtain ⟨δ, e1, e2, hA, ht₁, ht₂⟩ := (hH c h.cm).1 α β₁
      exact ⟨δ, hA, ht₁, ht₂, e1, e2, fun e => hn ⟨h0, h1, e ▸ ⟨ht₁, ht₂⟩⟩⟩
    · obtain ⟨δ, e1, e2, hA, ht₁, ht₂⟩ := (hH c h.cm).1 α β₂
      exact ⟨δ, hA, ht₁, ht₂, e1, fun e => h1 (e ▸ ⟨ht₁, ht₂⟩), e2⟩
  · obtain ⟨δ, e1, e2, hA, ht₁, ht₂⟩ := (hH c h.cm).1 β₁ β₂
    exact ⟨δ, hA, ht₁, ht₂, fun e => h0 (e ▸ ⟨ht₁, ht₂⟩), e1, e2⟩
variable (hG : IsClassTwo G) (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
  {α β₁ β₂ γ₁ γ₂ : Fin G.maxDegree} (hr : Rainbow α β₁ β₂ γ₁ γ₂) {k : ℕ}
  (hup : Up57 G a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂ k)
include hG hd hr hup
theorem c57_a1 {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂)
    (hk : k ≤ tval c t₁ t₂ α β₁ β₂) (hαT : ¬ Both c t₁ t₂ α) {δ : Fin G.maxDegree}
    (hδ : IsDelta c a b t₁ t₂ α β₁ β₂ δ) : c.IsFree a δ := by
  obtain ⟨hδA, hδ₁, hδ₂, hδα, hδβ₁, hδβ₂⟩ := hδ
  by_contra hδa
  have hδb : c.IsFree b δ := hδA.resolve_left hδa
  have hl := ksAB_link hG h.cm h.αa hδb
  have hnr : ∀ {w}, (c.IsFree w α ∨ c.IsFree w δ) → w ≠ a → w ≠ b →
      ¬ (c.kempeGraph α δ).Reachable a w := fun hw hwa hwb =>
    ksAB_not_reach hG h.cm h.αa hδb hw hwa hwb (Reachable.refl _)
  have hnt₁ := hnr (Or.inr hδ₁) hd.at₁.symm hd.bt₁.symm
  have hnt₂ := hnr (Or.inr hδ₂) hd.at₂.symm hd.bt₂.symm
  have hta := fun ε => kempeSwapCompl_isFree_of_reachable c α δ (Reachable.refl a) ε
  have htb := fun ε => kempeSwapCompl_isFree_of_reachable c α δ hl ε
  have hA' : ∀ ε, InA (kempeSwapCompl c α δ a) a b ε ↔ InA c a b ε := by
    intro ε; unfold InA; rw [hta, htb]
  have hγ₁δ : γ₁ ≠ δ := fun e => h.not_free_t₁ (e ▸ hδ₁)
  have hγ₂δ : γ₂ ≠ δ := fun e => h.not_free_t₂ (e ▸ hδ₂)
  have hβ₁α := (h.αβ₁ hd).symm
  have hβ₂α := (h.αβ₂ hd).symm
  set c' := kempeSwapCompl c α δ a with hc'
  have hf : IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂ :=
    ⟨h.cm.kempeSwapCompl α δ a, ccol_keep c h.cbu (Or.inr hl),
      ccol_keep c h.cus₁ (Or.inl ⟨hβ₁α, hδβ₁.symm⟩), ccol_keep c h.cus₂ (Or.inl ⟨hβ₂α, hδβ₂.symm⟩),
      ccol_keep c h.cst₁ (Or.inl ⟨hr.1, hγ₁δ⟩), ccol_keep c h.cst₂ (Or.inl ⟨hr.2.2.1, hγ₂δ⟩),
      (hta α).2 h.αa, (hA' β₁).2 h.β₁A, (hA' β₂).2 h.β₂A, (hA' γ₁).2 h.γ₁A, (hA' γ₂).2 h.γ₂A,
      (cfree_of_ne c hr.1 hγ₁δ).2 h.γ₁t₂, (cfree_of_ne c hr.2.2.1 hγ₂δ).2 h.γ₂t₁⟩
  refine hup c' hf (lt_of_le_of_lt hk (tval_lt_α hαT ⟨(cfree_flip₂ c hnt₁).2 hδ₁,
    (cfree_flip₂ c hnt₂).2 hδ₂⟩ (fun hb => ?_) (fun hb => ?_)))
  · exact ⟨(cfree_of_ne c hβ₁α hδβ₁.symm).2 hb.1, (cfree_of_ne c hβ₁α hδβ₁.symm).2 hb.2⟩
  · exact ⟨(cfree_of_ne c hβ₂α hδβ₂.symm).2 hb.1, (cfree_of_ne c hβ₂α hδβ₂.symm).2 hb.2⟩
theorem c57_a2 {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂)
    (hk : k ≤ tval c t₁ t₂ α β₁ β₂) (hαT : ¬ Both c t₁ t₂ α) {δ : Fin G.maxDegree}
    (hδ : IsDelta c a b t₁ t₂ α β₁ β₂ δ) {η : Fin G.maxDegree} (hηb : c.IsFree b η)
    (h₁ : η ≠ β₁ ∨ ¬ (c.kempeGraph δ η).Reachable a s₁)
    (h₂ : η ≠ β₂ ∨ ¬ (c.kempeGraph δ η).Reachable a s₂) : False := by
  have hδa := c57_a1 hG hd hr hup h hk hαT hδ
  have hδ' := hδ
  obtain ⟨hδA, hδ₁, hδ₂, hδα, hδβ₁, hδβ₂⟩ := hδ
  obtain ⟨hdis, -⟩ := h.cm.ab_facts hG
  have hαη : α ≠ η := fun e => hdis α h.αa (e ▸ hηb)
  have hnr : ∀ {w}, (c.IsFree w δ ∨ c.IsFree w η) → w ≠ a → w ≠ b →
      ¬ (c.kempeGraph δ η).Reachable a w := fun hw hwa hwb =>
    ksAB_not_reach hG h.cm hδa hηb hw hwa hwb (Reachable.refl _)
  have hf := h.of_swapAB hG hd hδa hηb hδα.symm (kcol_keep c h.cbu (Or.inl ⟨hδα.symm, hαη⟩))
    (by
      rw [PEC.col_symm]
      exact kcol_keep c h.cs₁u (h₁.elim (fun hne => Or.inl ⟨hδβ₁.symm, hne.symm⟩) Or.inr))
    (by
      rw [PEC.col_symm]
      exact kcol_keep c h.cs₂u (h₂.elim (fun hne => Or.inl ⟨hδβ₂.symm, hne.symm⟩) Or.inr))
    (by rw [PEC.col_symm]; exact kcol_keep c h.ct₁s (Or.inr (hnr (Or.inl hδ₁) hd.at₁.symm
      hd.bt₁.symm)))
    (by rw [PEC.col_symm]; exact kcol_keep c h.ct₂s (Or.inr (hnr (Or.inl hδ₂) hd.at₂.symm
      hd.bt₂.symm)))
  have hfree := fun {w} (hwa : w ≠ a) (hwb : w ≠ b) ε =>
    ksAB_free_other hG h.cm hδa hηb hwa hwb ε
  have hboth : ∀ x, Both (c.kempeSwap δ η a) t₁ t₂ x ↔ Both c t₁ t₂ x := fun x => by
    unfold Both; rw [hfree hd.at₁.symm hd.bt₁.symm, hfree hd.at₂.symm hd.bt₂.symm]
  have hδa' := c57_a1 hG hd hr hup hf
    (by rw [tval_eq_of (hboth α) (hboth β₁) (hboth β₂)]; exact hk)
    (fun hb => hαT ((hboth α).1 hb))
    (IsDelta.of_swapAB hG h.cm hd.at₁ hd.at₂ hd.bt₁ hd.bt₂ hδ' hδa hηb)
  exact (hf.cm.ab_facts hG).1 δ hδa' (ksAB_free_b hG h.cm hδa hηb)
theorem c57_a3 {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂)
    (hH : ForkHyp G a b t₁ t₂) (hk : k ≤ tval c t₁ t₂ α β₁ β₂) (hαT : ¬ Both c t₁ t₂ α)
    {δ : Fin G.maxDegree} (hδ : IsDelta c a b t₁ t₂ α β₁ β₂ δ) (hβ₁b : c.IsFree b β₁) : False := by
  have hδa := c57_a1 hG hd hr hup h hk hαT hδ
  have hγ₁a : c.IsFree a γ₁ := h.γ₁A.resolve_right fun hb =>
    c57_a2 hG hd hr hup h hk hαT hδ hb (Or.inl (h.β₁γ₁ hd).symm) (Or.inl hr.2.1)
  have hpass : (c.kempeGraph δ β₁).Reachable a s₁ := by
    by_contra hp
    exact c57_a2 hG hd hr hup h hk hαT hδ hβ₁b (Or.inr hp) (Or.inl (h.β₁β₂ hd))
  obtain ⟨hδA, hδ₁, hδ₂, hδα, hδβ₁, hδβ₂⟩ := hδ
  have hl := ksAB_link hG h.cm hδa hβ₁b
  have hnr : ∀ {w}, (c.IsFree w δ ∨ c.IsFree w β₁) → w ≠ a → w ≠ b →
      ¬ (c.kempeGraph δ β₁).Reachable a w := fun hw hwa hwb =>
    ksAB_not_reach hG h.cm hδa hβ₁b hw hwa hwb (Reachable.refl _)
  have hnt₁ := hnr (Or.inl hδ₁) hd.at₁.symm hd.bt₁.symm
  have hnt₂ := hnr (Or.inl hδ₂) hd.at₂.symm hd.bt₂.symm
  have hta := fun ε => kempeSwapCompl_isFree_of_reachable c δ β₁ (Reachable.refl a) ε
  have htb := fun ε => kempeSwapCompl_isFree_of_reachable c δ β₁ hl ε
  have hA' : ∀ ε, InA (kempeSwapCompl c δ β₁ a) a b ε ↔ InA c a b ε := by
    intro ε; unfold InA; rw [hta, htb]
  have hγ₁δ : γ₁ ≠ δ := fun e => h.not_free_t₁ (e ▸ hδ₁)
  have hγ₂δ : γ₂ ≠ δ := fun e => h.not_free_t₂ (e ▸ hδ₂)
  have hαδ : α ≠ δ := hδα.symm
  have hαβ₁ := h.αβ₁ hd
  have hβ₂β₁ := (h.β₁β₂ hd).symm
  set c' := kempeSwapCompl c δ β₁ a with hc'
  have hf : IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂ :=
    ⟨h.cm.kempeSwapCompl δ β₁ a, ccol_keep c h.cbu (Or.inl ⟨hαδ, hαβ₁⟩),
      by rw [PEC.col_symm]; exact ccol_keep c h.cs₁u (Or.inr hpass),
      ccol_keep c h.cus₂ (Or.inl ⟨hδβ₂.symm, hβ₂β₁⟩),
      ccol_keep c h.cst₁ (Or.inl ⟨hγ₁δ, (h.β₁γ₁ hd).symm⟩),
      ccol_keep c h.cst₂ (Or.inl ⟨hγ₂δ, hr.2.2.2⟩), (hta α).2 h.αa, (hA' β₁).2 h.β₁A,
      (hA' β₂).2 h.β₂A, (hA' γ₁).2 h.γ₁A, (hA' γ₂).2 h.γ₂A,
      (cfree_of_ne c hγ₁δ (h.β₁γ₁ hd).symm).2 h.γ₁t₂, (cfree_of_ne c hγ₂δ hr.2.2.2).2 h.γ₂t₁⟩
  have hβ₁t₁ : c'.IsFree t₁ β₁ := (cfree_flip₁ c hnt₁).2 hδ₁
  have hboth_α : Both c' t₁ t₂ α ↔ Both c t₁ t₂ α := by
    unfold Both; rw [cfree_of_ne c hαδ hαβ₁, cfree_of_ne c hαδ hαβ₁]
  have hboth_β₂ : Both c' t₁ t₂ β₂ ↔ Both c t₁ t₂ β₂ := by
    unfold Both; rw [cfree_of_ne c hδβ₂.symm hβ₂β₁, cfree_of_ne c hδβ₂.symm hβ₂β₁]
  have hk' : k ≤ tval c' t₁ t₂ α β₁ β₂ := le_trans hk (tval_le_of hboth_α.2
    (fun _ => ⟨hβ₁t₁, (cfree_flip₁ c hnt₂).2 hδ₂⟩) hboth_β₂.2)
  have hαT' : ¬ Both c' t₁ t₂ α := fun hb => hαT (hboth_α.1 hb)
  have hγ₁a' : c'.IsFree a γ₁ := (hta γ₁).2 hγ₁a
  have hβ₁b' : c'.IsFree b β₁ := (htb β₁).2 hβ₁b
  have hs₁ : (c'.kempeGraph γ₁ β₁).Reachable t₁ s₁ :=
    (kempeGraph_adj_of_col (Or.inl hf.ct₁s)).reachable
  have hu : (c'.kempeGraph γ₁ β₁).Reachable t₁ u := reachable_of_col hs₁ (Or.inr hf.cs₁u)
  have hnr' : ∀ {x}, (c'.kempeGraph γ₁ β₁).Reachable t₁ x →
      ¬ (c'.kempeGraph γ₁ β₁).Reachable a x := fun hx =>
    ksAB_not_reach hG hf.cm hγ₁a' hβ₁b' (Or.inr hβ₁t₁) hd.at₁.symm hd.bt₁.symm hx
  have hf' := hf.of_swapAB hG hd hγ₁a' hβ₁b' hr.1.symm
    (kcol_keep c' hf.cbu (Or.inl ⟨hr.1.symm, hαβ₁⟩)) (kcol_keep c' hf.cus₁ (Or.inr (hnr' hu)))
    (kcol_keep c' hf.cus₂ (Or.inl ⟨hr.2.1.symm, hβ₂β₁⟩))
    (by rw [PEC.col_symm]; exact kcol_keep c' hf.ct₁s (Or.inr (hnr' (Reachable.refl t₁))))
    (kcol_keep c' hf.cst₂ (Or.inl ⟨h.γ₁γ₂.symm, hr.2.2.2⟩))
  have hfree := fun {w} (hwa : w ≠ a) (hwb : w ≠ b) ε =>
    ksAB_free_other hG hf.cm hγ₁a' hβ₁b' hwa hwb ε
  have hboth : ∀ x, Both (c'.kempeSwap γ₁ β₁ a) t₁ t₂ x ↔ Both c' t₁ t₂ x := fun x => by
    unfold Both; rw [hfree hd.at₁.symm hd.bt₁.symm, hfree hd.at₂.symm hd.bt₂.symm]
  have hk'' : k ≤ tval (c'.kempeSwap γ₁ β₁ a) t₁ t₂ α β₁ β₂ := by
    rw [tval_eq_of (hboth α) (hboth β₁) (hboth β₂)]; exact hk'
  have hαT'' : ¬ Both (c'.kempeSwap γ₁ β₁ a) t₁ t₂ α := fun hb => hαT' ((hboth α).1 hb)
  obtain ⟨δ'', hδ''⟩ := delta57 hH hf' (fun hall => hαT'' hall.1)
  exact c57_a2 hG hd hr hup hf' hk'' hαT'' hδ'' (ksAB_free_b hG hf.cm hγ₁a' hβ₁b')
    (Or.inl (h.β₁γ₁ hd).symm) (Or.inl hr.2.1)
end Overfull
namespace Overfull
open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a b u s₁ s₂ t₁ t₂ : V}
theorem both_swap {k : ℕ} {c : PEC G (Fin k)} {x : Fin k} : Both c t₂ t₁ x ↔ Both c t₁ t₂ x :=
  and_comm
theorem IsDelta.swap {k : ℕ} {c : PEC G (Fin k)} {α β₁ β₂ δ : Fin k}
    (h : IsDelta c a b t₁ t₂ α β₁ β₂ δ) : IsDelta c a b t₂ t₁ α β₂ β₁ δ :=
  ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩
variable (hG : IsClassTwo G) (hd : Distinct7 a b u s₁ s₂ t₁ t₂) (hH : ForkHyp G a b t₁ t₂)
  {α β₁ β₂ γ₁ γ₂ : Fin G.maxDegree} (hr : Rainbow α β₁ β₂ γ₁ γ₂) {k : ℕ}
  (hup : Up57 G a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂ k)
include hG hd hH hr hup
theorem c57_case1 {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂)
    (hk : k ≤ tval c t₁ t₂ α β₁ β₂) (hαT : ¬ Both c t₁ t₂ α) : False := by
  obtain ⟨δ, hδ⟩ := delta57 hH h (fun hall => hαT hall.1)
  obtain ⟨η, hη⟩ := h.cm.exists_free_right
  by_cases h1 : η = β₁
  · subst h1
    exact c57_a3 hG hd hr hup h hH hk hαT hδ hη
  by_cases h2 : η = β₂
  · subst h2
    exact c57_a3 hG hd.swap hr.swap hup.swap h.swap hH.swap (by rw [tval_swap]; exact hk)
      (fun hb => hαT (both_swap.1 hb)) hδ.swap hη
  exact c57_a2 hG hd hr hup h hk hαT hδ hη (Or.inl h1) (Or.inl h2)
theorem c57_b1 {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂)
    (hk : k ≤ tval c t₁ t₂ α β₁ β₂) (hαT : Both c t₁ t₂ α) (hβ₁T : ¬ Both c t₁ t₂ β₁) :
    c.IsFree a β₁ := by
  by_contra hβ₁a
  have hβ₁b : c.IsFree b β₁ := h.β₁A.resolve_left hβ₁a
  have hl := ksAB_link hG h.cm h.αa hβ₁b
  have hu : (c.kempeGraph α β₁).Reachable a u := reachable_of_col hl (Or.inl h.cbu)
  have hnr : ∀ {w}, (c.IsFree w α ∨ c.IsFree w β₁) → w ≠ a → w ≠ b →
      ¬ (c.kempeGraph α β₁).Reachable a w := fun hw hwa hwb =>
    ksAB_not_reach hG h.cm h.αa hβ₁b hw hwa hwb (Reachable.refl _)
  have hnt₁ := hnr (Or.inl hαT.1) hd.at₁.symm hd.bt₁.symm
  have hnt₂ := hnr (Or.inl hαT.2) hd.at₂.symm hd.bt₂.symm
  have hta := fun ε => kempeSwapCompl_isFree_of_reachable c α β₁ (Reachable.refl a) ε
  have htb := fun ε => kempeSwapCompl_isFree_of_reachable c α β₁ hl ε
  have hA' : ∀ ε, InA (kempeSwapCompl c α β₁ a) a b ε ↔ InA c a b ε := by
    intro ε; unfold InA; rw [hta, htb]
  have hαβ₁ := h.αβ₁ hd
  have hβ₂α := (h.αβ₂ hd).symm
  have hβ₂β₁ := (h.β₁β₂ hd).symm
  have hγ₁β₁ := (h.β₁γ₁ hd).symm
  set c' := kempeSwapCompl c α β₁ a with hc'
  have hf : IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂ :=
    ⟨h.cm.kempeSwapCompl α β₁ a, ccol_keep c h.cbu (Or.inr hl), ccol_keep c h.cus₁ (Or.inr hu),
      ccol_keep c h.cus₂ (Or.inl ⟨hβ₂α, hβ₂β₁⟩), ccol_keep c h.cst₁ (Or.inl ⟨hr.1, hγ₁β₁⟩),
      ccol_keep c h.cst₂ (Or.inl ⟨hr.2.2.1, hr.2.2.2⟩), (hta α).2 h.αa, (hA' β₁).2 h.β₁A,
      (hA' β₂).2 h.β₂A, (hA' γ₁).2 h.γ₁A, (hA' γ₂).2 h.γ₂A,
      (cfree_of_ne c hr.1 hγ₁β₁).2 h.γ₁t₂, (cfree_of_ne c hr.2.2.1 hr.2.2.2).2 h.γ₂t₁⟩
  have hbα : Both c' t₁ t₂ α ↔ Both c t₁ t₂ β₁ := by
    unfold Both; rw [cfree_flip₂ c hnt₁, cfree_flip₂ c hnt₂]
  have hbβ₁ : Both c' t₁ t₂ β₁ ↔ Both c t₁ t₂ α := by
    unfold Both; rw [cfree_flip₁ c hnt₁, cfree_flip₁ c hnt₂]
  have hbβ₂ : Both c' t₁ t₂ β₂ ↔ Both c t₁ t₂ β₂ := by
    unfold Both; rw [cfree_of_ne c hβ₂α hβ₂β₁, cfree_of_ne c hβ₂α hβ₂β₁]
  have heq := tval_exchange hαT (fun hb => hβ₁T (hbα.1 hb)) hβ₁T (hbβ₁.2 hαT) hbβ₂
  exact c57_case1 hG hd hH hr hup hf (by rw [heq]; exact hk) (fun hb => hβ₁T (hbα.1 hb))
theorem c57_b2 {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂)
    (hk : k ≤ tval c t₁ t₂ α β₁ β₂) (hαT : Both c t₁ t₂ α) (hβ₁T : ¬ Both c t₁ t₂ β₁)
    {δ : Fin G.maxDegree} (hδ : IsDelta c a b t₁ t₂ α β₁ β₂ δ) : c.IsFree a δ := by
  have hβ₁a := c57_b1 hG hd hH hr hup h hk hαT hβ₁T
  have hδ' := hδ
  obtain ⟨hδA, hδ₁, hδ₂, hδα, hδβ₁, hδβ₂⟩ := hδ
  by_contra hδa
  have hδb : c.IsFree b δ := hδA.resolve_left hδa
  have hnr : ∀ {w}, (c.IsFree w β₁ ∨ c.IsFree w δ) → w ≠ a → w ≠ b →
      ¬ (c.kempeGraph β₁ δ).Reachable a w := fun hw hwa hwb =>
    ksAB_not_reach hG h.cm hβ₁a hδb hw hwa hwb (Reachable.refl _)
  have hnt₁ := hnr (Or.inr hδ₁) hd.at₁.symm hd.bt₁.symm
  have hnt₂ := hnr (Or.inr hδ₂) hd.at₂.symm hd.bt₂.symm
  have hαβ₁ := h.αβ₁ hd
  have hβ₂β₁ := (h.β₁β₂ hd).symm
  have hγ₁β₁ := (h.β₁γ₁ hd).symm
  have hγ₁δ : γ₁ ≠ δ := fun e => h.not_free_t₁ (e ▸ hδ₁)
  have hγ₂δ : γ₂ ≠ δ := fun e => h.not_free_t₂ (e ▸ hδ₂)
  by_cases hp : (c.kempeGraph β₁ δ).Reachable a s₁
  ·
    have hl := ksAB_link hG h.cm hβ₁a hδb
    have hta := fun ε => kempeSwapCompl_isFree_of_reachable c β₁ δ (Reachable.refl a) ε
    have htb := fun ε => kempeSwapCompl_isFree_of_reachable c β₁ δ hl ε
    have hA' : ∀ ε, InA (kempeSwapCompl c β₁ δ a) a b ε ↔ InA c a b ε := by
      intro ε; unfold InA; rw [hta, htb]
    set c' := kempeSwapCompl c β₁ δ a with hc'
    have hf : IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂ :=
      ⟨h.cm.kempeSwapCompl β₁ δ a, ccol_keep c h.cbu (Or.inl ⟨hαβ₁, hδα.symm⟩),
        by rw [PEC.col_symm]; exact ccol_keep c h.cs₁u (Or.inr hp),
        ccol_keep c h.cus₂ (Or.inl ⟨hβ₂β₁, hδβ₂.symm⟩),
        ccol_keep c h.cst₁ (Or.inl ⟨hγ₁β₁, hγ₁δ⟩), ccol_keep c h.cst₂ (Or.inl ⟨hr.2.2.2, hγ₂δ⟩),
        (hta α).2 h.αa, (hA' β₁).2 h.β₁A, (hA' β₂).2 h.β₂A, (hA' γ₁).2 h.γ₁A, (hA' γ₂).2 h.γ₂A,
        (cfree_of_ne c hγ₁β₁ hγ₁δ).2 h.γ₁t₂, (cfree_of_ne c hr.2.2.2 hγ₂δ).2 h.γ₂t₁⟩
    refine hup c' hf (lt_of_le_of_lt hk (tval_lt_β₁ (fun hb => ⟨?_, ?_⟩) hβ₁T
      ⟨(cfree_flip₂ c hnt₁).2 hδ₁, (cfree_flip₂ c hnt₂).2 hδ₂⟩ (fun hb => ⟨?_, ?_⟩)))
    · exact (cfree_of_ne c hαβ₁ hδα.symm).2 hb.1
    · exact (cfree_of_ne c hαβ₁ hδα.symm).2 hb.2
    · exact (cfree_of_ne c hβ₂β₁ hδβ₂.symm).2 hb.1
    · exact (cfree_of_ne c hβ₂β₁ hδβ₂.symm).2 hb.2
  ·
    have hf := h.of_swapAB hG hd hβ₁a hδb hαβ₁ (kcol_keep c h.cbu (Or.inl ⟨hαβ₁, hδα.symm⟩))
      (by rw [PEC.col_symm]; exact kcol_keep c h.cs₁u (Or.inr hp))
      (kcol_keep c h.cus₂ (Or.inl ⟨hβ₂β₁, hδβ₂.symm⟩))
      (by rw [PEC.col_symm]; exact kcol_keep c h.ct₁s (Or.inr hnt₁))
      (by rw [PEC.col_symm]; exact kcol_keep c h.ct₂s (Or.inr hnt₂))
    have hfree := fun {w} (hwa : w ≠ a) (hwb : w ≠ b) ε =>
      ksAB_free_other hG h.cm hβ₁a hδb hwa hwb ε
    have hboth : ∀ x, Both (c.kempeSwap β₁ δ a) t₁ t₂ x ↔ Both c t₁ t₂ x := fun x => by
      unfold Both; rw [hfree hd.at₁.symm hd.bt₁.symm, hfree hd.at₂.symm hd.bt₂.symm]
    have := c57_b1 hG hd hH hr hup hf (by rw [tval_eq_of (hboth α) (hboth β₁) (hboth β₂)]; exact hk)
      ((hboth α).2 hαT) (fun hb => hβ₁T ((hboth β₁).1 hb))
    exact (hf.cm.ab_facts hG).1 β₁ this (ksAB_free_b hG h.cm hβ₁a hδb)
theorem c57_b3 {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂)
    (hk : k ≤ tval c t₁ t₂ α β₁ β₂) (hαT : Both c t₁ t₂ α) (hβ₁T : ¬ Both c t₁ t₂ β₁)
    {η : Fin G.maxDegree} (hηb : c.IsFree b η) (hηβ₂ : η ≠ β₂) : False := by
  obtain ⟨δ, hδ⟩ := delta57 hH h (fun hall => hβ₁T hall.2.1)
  have hδa := c57_b2 hG hd hH hr hup h hk hαT hβ₁T hδ
  have hβ₁a := c57_b1 hG hd hH hr hup h hk hαT hβ₁T
  have hδ' := hδ
  obtain ⟨hδA, hδ₁, hδ₂, hδα, hδβ₁, hδβ₂⟩ := hδ
  obtain ⟨hdis, -⟩ := h.cm.ab_facts hG
  have hαη : α ≠ η := fun e => hdis α h.αa (e ▸ hηb)
  have hβ₁η : β₁ ≠ η := fun e => hdis β₁ hβ₁a (e ▸ hηb)
  have hnr : ∀ {w}, (c.IsFree w δ ∨ c.IsFree w η) → w ≠ a → w ≠ b →
      ¬ (c.kempeGraph δ η).Reachable a w := fun hw hwa hwb =>
    ksAB_not_reach hG h.cm hδa hηb hw hwa hwb (Reachable.refl _)
  have hf := h.of_swapAB hG hd hδa hηb hδα.symm (kcol_keep c h.cbu (Or.inl ⟨hδα.symm, hαη⟩))
    (kcol_keep c h.cus₁ (Or.inl ⟨hδβ₁.symm, hβ₁η⟩))
    (kcol_keep c h.cus₂ (Or.inl ⟨hδβ₂.symm, hηβ₂.symm⟩))
    (by rw [PEC.col_symm]; exact kcol_keep c h.ct₁s (Or.inr (hnr (Or.inl hδ₁) hd.at₁.symm
      hd.bt₁.symm)))
    (by rw [PEC.col_symm]; exact kcol_keep c h.ct₂s (Or.inr (hnr (Or.inl hδ₂) hd.at₂.symm
      hd.bt₂.symm)))
  have hfree := fun {w} (hwa : w ≠ a) (hwb : w ≠ b) ε =>
    ksAB_free_other hG h.cm hδa hηb hwa hwb ε
  have hboth : ∀ x, Both (c.kempeSwap δ η a) t₁ t₂ x ↔ Both c t₁ t₂ x := fun x => by
    unfold Both; rw [hfree hd.at₁.symm hd.bt₁.symm, hfree hd.at₂.symm hd.bt₂.symm]
  have := c57_b2 hG hd hH hr hup hf (by rw [tval_eq_of (hboth α) (hboth β₁) (hboth β₂)]; exact hk)
    ((hboth α).2 hαT) (fun hb => hβ₁T ((hboth β₁).1 hb))
    (IsDelta.of_swapAB hG h.cm hd.at₁ hd.at₂ hd.bt₁ hd.bt₂ hδ' hδa hηb)
  exact (hf.cm.ab_facts hG).1 δ this (ksAB_free_b hG h.cm hδa hηb)
theorem c57_case2 {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂)
    (hk : k ≤ tval c t₁ t₂ α β₁ β₂) (hαT : Both c t₁ t₂ α) (hβ₁T : ¬ Both c t₁ t₂ β₁) :
    False := by
  obtain ⟨η, hη⟩ := h.cm.exists_free_right
  have hηβ₂ : η = β₂ := by
    by_contra hne
    exact c57_b3 hG hd hH hr hup h hk hαT hβ₁T hη hne
  subst hηβ₂
  have hγ₂a : c.IsFree a γ₂ := h.γ₂A.resolve_right fun hb =>
    c57_b3 hG hd hH hr hup h hk hαT hβ₁T hb (h.β₂γ₂ hd).symm
  have hβ₂T : Both c t₁ t₂ η := by
    by_contra hn
    have := c57_b1 hG hd.swap hH.swap hr.swap hup.swap h.swap (by rw [tval_swap]; exact hk)
      (both_swap.2 hαT) (fun hb => hn (both_swap.1 hb))
    exact (h.cm.ab_facts hG).1 η this hη
  have hs₂ : (c.kempeGraph γ₂ η).Reachable t₂ s₂ :=
    (kempeGraph_adj_of_col (Or.inl h.ct₂s)).reachable
  have hu : (c.kempeGraph γ₂ η).Reachable t₂ u := reachable_of_col hs₂ (Or.inr h.cs₂u)
  have hnr : ∀ {x}, (c.kempeGraph γ₂ η).Reachable t₂ x → ¬ (c.kempeGraph γ₂ η).Reachable a x :=
    fun hx => ksAB_not_reach hG h.cm hγ₂a hη (Or.inr hβ₂T.2) hd.at₂.symm hd.bt₂.symm hx
  have hαη := h.αβ₂ hd
  have hf := h.of_swapAB hG hd hγ₂a hη hr.2.2.1.symm
    (kcol_keep c h.cbu (Or.inl ⟨hr.2.2.1.symm, hαη⟩))
    (kcol_keep c h.cus₁ (Or.inl ⟨hr.2.2.2.symm, h.β₁β₂ hd⟩))
    (kcol_keep c h.cus₂ (Or.inr (hnr hu)))
    (kcol_keep c h.cst₁ (Or.inl ⟨h.γ₁γ₂, hr.2.1⟩))
    (by rw [PEC.col_symm]; exact kcol_keep c h.ct₂s (Or.inr (hnr (Reachable.refl t₂))))
  have hfree := fun {w} (hwa : w ≠ a) (hwb : w ≠ b) ε =>
    ksAB_free_other hG h.cm hγ₂a hη hwa hwb ε
  have hboth : ∀ x, Both (c.kempeSwap γ₂ η a) t₁ t₂ x ↔ Both c t₁ t₂ x := fun x => by
    unfold Both; rw [hfree hd.at₁.symm hd.bt₁.symm, hfree hd.at₂.symm hd.bt₂.symm]
  exact c57_b3 hG hd hH hr hup hf (by rw [tval_eq_of (hboth α) (hboth β₁) (hboth η)]; exact hk)
    ((hboth α).2 hαT) (fun hb => hβ₁T ((hboth β₁).1 hb)) (ksAB_free_b hG h.cm hγ₂a hη)
    (h.β₂γ₂ hd).symm
omit hup in
theorem claim57
    (hT : ∀ c : PEC G (Fin G.maxDegree), IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂ →
      Both c t₁ t₂ α → Both c t₁ t₂ β₁ → Both c t₁ t₂ β₂ → False)
    (c : PEC G (Fin G.maxDegree)) (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂) : False := by
  suffices key : ∀ n (c : PEC G (Fin G.maxDegree)), IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂ →
      3 ≤ tval c t₁ t₂ α β₁ β₂ + n → False from key 3 c h (by omega)
  intro n
  induction n with
  | zero =>
    intro c h hc
    obtain ⟨h0, h1, h2⟩ := all_of_tval (by simpa using hc)
    exact hT c h h0 h1 h2
  | succ n ih =>
    intro c h hc
    have hup : Up57 G a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂ (tval c t₁ t₂ α β₁ β₂) :=
      fun c' hf hlt => ih c' hf (by omega)
    by_cases h0 : Both c t₁ t₂ α
    · by_cases h1 : Both c t₁ t₂ β₁
      · by_cases h2 : Both c t₁ t₂ β₂
        · exact hT c h h0 h1 h2
        · exact c57_case2 hG hd.swap hH.swap hr.swap hup.swap h.swap
            (by rw [tval_swap]) (both_swap.2 h0) (fun hb => h2 (both_swap.1 hb))
      · exact c57_case2 hG hd hH hr hup h le_rfl h0 h1
    · exact c57_case1 hG hd hH hr hup h le_rfl h0
end Overfull
namespace Overfull
open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a b u s₁ s₂ t₁ t₂ : V}
def TFull {k : ℕ} (c : PEC G (Fin k)) (t₁ t₂ : V) (α β₁ β₂ : Fin k) : Prop :=
  Both c t₁ t₂ α ∧ Both c t₁ t₂ β₁ ∧ Both c t₁ t₂ β₂
theorem TFull.of_swapAB (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)}
    (hd : Distinct7 a b u s₁ s₂ t₁ t₂) (hcm : IsColMinus c a b) {α β₁ β₂ θ η : Fin G.maxDegree}
    (hθ : c.IsFree a θ) (hη : c.IsFree b η) (hT : TFull c t₁ t₂ α β₁ β₂) :
    TFull (c.kempeSwap θ η a) t₁ t₂ α β₁ β₂ := by
  have h1 := fun ε => ksAB_free_other hG hcm hθ hη hd.at₁.symm hd.bt₁.symm ε
  have h2 := fun ε => ksAB_free_other hG hcm hθ hη hd.at₂.symm hd.bt₂.symm ε
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := hT
  exact ⟨⟨(h1 _).2 a1, (h2 _).2 a2⟩, ⟨(h1 _).2 b1, (h2 _).2 b2⟩, ⟨(h1 _).2 c1, (h2 _).2 c2⟩⟩
variable (hG : IsClassTwo G) (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
  {α β₁ β₂ γ₁ γ₂ : Fin G.maxDegree} (hr : Rainbow α β₁ β₂ γ₁ γ₂)
  (hT1 : ∀ c' : PEC G (Fin G.maxDegree), IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂ →
    TFull c' t₁ t₂ α β₁ β₂ → c'.IsFree b γ₁ → False)
include hG hd hr hT1
theorem c58_a2 {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂)
    (hT : TFull c t₁ t₂ α β₁ β₂) (hγ₁a : c.IsFree a γ₁) {δ : Fin G.maxDegree}
    (hδA : InA c a b δ) (hδ₁ : c.IsFree t₁ δ) (hδβ₁ : δ ≠ β₁) (hδβ₂ : δ ≠ β₂)
    (hδγ₂ : δ ≠ γ₂) : c.IsFree a δ := by
  by_contra hδa
  have hδb : c.IsFree b δ := hδA.resolve_left hδa
  obtain ⟨hdis, -⟩ := h.cm.ab_facts hG
  have hαδ : α ≠ δ := fun e => hdis α h.αa (e ▸ hδb)
  have hnt₁ : ¬ (c.kempeGraph γ₁ δ).Reachable a t₁ :=
    ksAB_not_reach hG h.cm hγ₁a hδb (Or.inr hδ₁) hd.at₁.symm hd.bt₁.symm (Reachable.refl t₁)
  have hf := h.of_swapAB hG hd hγ₁a hδb hr.1.symm
    (kcol_keep c h.cbu (Or.inl ⟨hr.1.symm, hαδ⟩))
    (kcol_keep c h.cus₁ (Or.inl ⟨h.β₁γ₁ hd, hδβ₁.symm⟩))
    (kcol_keep c h.cus₂ (Or.inl ⟨hr.2.1.symm, hδβ₂.symm⟩))
    (by rw [PEC.col_symm]; exact kcol_keep c h.ct₁s (Or.inr hnt₁))
    (kcol_keep c h.cst₂ (Or.inl ⟨h.γ₁γ₂.symm, hδγ₂.symm⟩))
  exact hT1 _ hf (hT.of_swapAB hG hd h.cm hγ₁a hδb) (ksAB_free_b hG h.cm hγ₁a hδb)
theorem claim58 (hH : ForkHyp G a b t₁ t₂)
    (hT2 : ∀ c' : PEC G (Fin G.maxDegree), IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂ →
      TFull c' t₁ t₂ α β₁ β₂ → c'.IsFree b γ₂ → False)
    {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂)
    (hT : TFull c t₁ t₂ α β₁ β₂) : False := by
  by_cases hγ₁b : c.IsFree b γ₁
  · exact hT1 c h hT hγ₁b
  by_cases hγ₂b : c.IsFree b γ₂
  · exact hT2 c h hT hγ₂b
  have hγ₁a : c.IsFree a γ₁ := h.γ₁A.resolve_right hγ₁b
  have hγ₂a : c.IsFree a γ₂ := h.γ₂A.resolve_right hγ₂b
  obtain ⟨hdis, -⟩ := h.cm.ab_facts hG
  have hβ₁a : c.IsFree a β₁ := by
    by_contra hn
    have hb : c.IsFree b β₁ := h.β₁A.resolve_left hn
    have hs₁ : (c.kempeGraph γ₁ β₁).Reachable t₁ s₁ :=
      (kempeGraph_adj_of_col (Or.inl h.ct₁s)).reachable
    have hu : (c.kempeGraph γ₁ β₁).Reachable t₁ u := reachable_of_col hs₁ (Or.inr h.cs₁u)
    have hnr : ∀ {x}, (c.kempeGraph γ₁ β₁).Reachable t₁ x →
        ¬ (c.kempeGraph γ₁ β₁).Reachable a x := fun hx =>
      ksAB_not_reach hG h.cm hγ₁a hb (Or.inr hT.2.1.1) hd.at₁.symm hd.bt₁.symm hx
    have hf := h.of_swapAB hG hd hγ₁a hb hr.1.symm
      (kcol_keep c h.cbu (Or.inl ⟨hr.1.symm, h.αβ₁ hd⟩)) (kcol_keep c h.cus₁ (Or.inr (hnr hu)))
      (kcol_keep c h.cus₂ (Or.inl ⟨hr.2.1.symm, (h.β₁β₂ hd).symm⟩))
      (by rw [PEC.col_symm]; exact kcol_keep c h.ct₁s (Or.inr (hnr (Reachable.refl t₁))))
      (kcol_keep c h.cst₂ (Or.inl ⟨h.γ₁γ₂.symm, hr.2.2.2⟩))
    exact hT1 _ hf (hT.of_swapAB hG hd h.cm hγ₁a hb) (ksAB_free_b hG h.cm hγ₁a hb)
  have hβ₂a : c.IsFree a β₂ := by
    by_contra hn
    have hb : c.IsFree b β₂ := h.β₂A.resolve_left hn
    have hs₂ : (c.kempeGraph γ₂ β₂).Reachable t₂ s₂ :=
      (kempeGraph_adj_of_col (Or.inl h.ct₂s)).reachable
    have hu : (c.kempeGraph γ₂ β₂).Reachable t₂ u := reachable_of_col hs₂ (Or.inr h.cs₂u)
    have hnr : ∀ {x}, (c.kempeGraph γ₂ β₂).Reachable t₂ x →
        ¬ (c.kempeGraph γ₂ β₂).Reachable a x := fun hx =>
      ksAB_not_reach hG h.cm hγ₂a hb (Or.inr hT.2.2.2) hd.at₂.symm hd.bt₂.symm hx
    have hf := h.of_swapAB hG hd hγ₂a hb hr.2.2.1.symm
      (kcol_keep c h.cbu (Or.inl ⟨hr.2.2.1.symm, h.αβ₂ hd⟩))
      (kcol_keep c h.cus₁ (Or.inl ⟨hr.2.2.2.symm, h.β₁β₂ hd⟩))
      (kcol_keep c h.cus₂ (Or.inr (hnr hu))) (kcol_keep c h.cst₁ (Or.inl ⟨h.γ₁γ₂, hr.2.1⟩))
      (by rw [PEC.col_symm]; exact kcol_keep c h.ct₂s (Or.inr (hnr (Reachable.refl t₂))))
    exact hT2 _ hf (hT.of_swapAB hG hd h.cm hγ₂a hb) (ksAB_free_b hG h.cm hγ₂a hb)
  obtain ⟨δ, hδα, hδβ₁, hδβ₂, hδγ₂, hδA, hδ₁⟩ := (hH c h.cm).2.1 α β₁ β₂ γ₂
  have hδa := c58_a2 hG hd hr hT1 h hT hγ₁a hδA hδ₁ hδβ₁ hδβ₂ hδγ₂
  obtain ⟨η, hηb⟩ := h.cm.exists_free_right
  have hne : ∀ {x}, c.IsFree a x → x ≠ η := fun hx e => hdis _ hx (e ▸ hηb)
  have hf := h.of_swapAB hG hd hδa hηb hδα.symm
    (kcol_keep c h.cbu (Or.inl ⟨hδα.symm, hne h.αa⟩))
    (kcol_keep c h.cus₁ (Or.inl ⟨hδβ₁.symm, hne hβ₁a⟩))
    (kcol_keep c h.cus₂ (Or.inl ⟨hδβ₂.symm, hne hβ₂a⟩))
    (kcol_keep c h.cst₁ (Or.inl ⟨fun e => h.not_free_t₁ (by rw [e]; exact hδ₁), hne hγ₁a⟩))
    (kcol_keep c h.cst₂ (Or.inl ⟨hδγ₂.symm, hne hγ₂a⟩))
  have hδa' := c58_a2 hG hd hr hT1 hf (hT.of_swapAB hG hd h.cm hδa hηb)
    ((ksAB_free_a_of_ne hG h.cm hδa hηb (fun e => h.not_free_t₁ (by rw [e]; exact hδ₁)) (hne hγ₁a)).2 hγ₁a)
    ((ksAB_inA hG h.cm hδa hηb δ).2 hδA)
    ((ksAB_free_other hG h.cm hδa hηb hd.at₁.symm hd.bt₁.symm δ).2 hδ₁) hδβ₁ hδβ₂ hδγ₂
  exact (hf.cm.ab_facts hG).1 δ hδa' (ksAB_free_b hG h.cm hδa hηb)
end Overfull
namespace Overfull
open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a b u s₁ s₂ t₁ t₂ : V}
theorem close_uncol (hG : IsClassTwo G) {d : PEC G (Fin G.maxDegree)} {x y : V}
    (hcm : IsColMinus d x y) {θ : Fin G.maxDegree} (hx : d.IsFree x θ) (hy : d.IsFree y θ) :
    False := by
  refine not_total_of_classTwo hG (d.setEdge θ hcm.adj hx hy) fun p q hpq => ?_
  by_cases h : (p = x ∧ q = y) ∨ (p = y ∧ q = x)
  · rw [setEdge_col]
    unfold updFun
    rw [if_pos h]
    exact Option.some_ne_none _
  · refine extends_setEdge d θ hcm.adj hx hy p q (hcm.total p q hpq fun he => h ?_)
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
theorem close_bu (hG : IsClassTwo G) {d : PEC G (Fin G.maxDegree)} {b u s : V}
    (hcm : IsColMinus d u s) (hbs : b ≠ s) {β θ : Fin G.maxDegree} (hbu : d.col b u = some β)
    (hs : d.IsFree s β) (hb : d.IsFree b θ) (hu : d.IsFree u θ) : False := by
  have hadj : G.Adj u b := (d.col_adj hbu).symm
  have hub : d.col u b = some β := by rw [d.col_symm]; exact hbu
  set d' := d.setEdge θ hadj hu hb
  have hus : u ≠ s := hcm.adj.ne
  have hcm' : IsColMinus d' u s :=
    ⟨hcm.adj, by
      rw [setEdge_col, updFun_of_ne _ (by tauto)]
      exact hcm.uncol,
      fun p q hpq hne => extends_setEdge d θ hadj hu hb p q (hcm.total p q hpq hne)⟩
  exact close_uncol hG hcm' (isFree_setEdge_old d θ hadj hu hb hub)
    ((isFree_setEdge_of_ne d θ hadj hu hb hus.symm hbs.symm β).2 hs)
theorem reachable_mono_of_agree {k : ℕ} {d d' : PEC G (Fin k)} {α β : Fin k}
    (hag : ∀ x y, (d'.col x y = some α ∨ d'.col x y = some β) → d.col x y = d'.col x y) {p q : V}
    (h : (d'.kempeGraph α β).Reachable p q) : (d.kempeGraph α β).Reachable p q := by
  refine h.mono ?_
  intro x y hxy
  exact ⟨hxy.1, by rw [hag x y hxy.2]; exact hxy.2⟩
theorem reach_t₁ (hG : IsClassTwo G) {d : PEC G (Fin G.maxDegree)} {u s₁ t₁ : V}
    (hcm : IsColMinus d u s₁) (hut₁ : u ≠ t₁) {θ η β : Fin G.maxDegree}
    (hst : d.col s₁ t₁ = some η) (hβη : β ≠ η) (hβθ : β ≠ θ) (hu : d.IsFree u θ)
    (hs : d.IsFree s₁ β) (ht : d.IsFree t₁ β) : (d.kempeGraph θ η).Reachable u t₁ := by
  have hadj : G.Adj s₁ t₁ := d.col_adj hst
  set d' := d.setEdge β hadj hs ht
  have hus : u ≠ s₁ := hcm.adj.ne
  have hcm' : IsColMinus d' u s₁ :=
    ⟨hcm.adj, by
      rw [setEdge_col, updFun_of_ne _ (by have := hadj.ne; tauto)]
      exact hcm.uncol,
      fun p q hpq hne => extends_setEdge d β hadj hs ht p q (hcm.total p q hpq hne)⟩
  have hu' : d'.IsFree u θ := (isFree_setEdge_of_ne d β hadj hs ht hus hut₁ θ).2 hu
  have hs' : d'.IsFree s₁ η := isFree_setEdge_old d β hadj hs ht hst
  have hl := (hcm'.ab_facts hG).2 θ η hu' hs'
  have hl' : (d.kempeGraph θ η).Reachable u s₁ := reachable_mono_of_agree (fun x y hxy => by
    by_cases hp : (x = s₁ ∧ y = t₁) ∨ (x = t₁ ∧ y = s₁)
    · exfalso
      rw [setEdge_col] at hxy
      unfold updFun at hxy
      rw [if_pos hp] at hxy
      rcases hxy with h | h <;> simp only [Option.some.injEq] at h
      · exact hβθ h
      · exact hβη h
    · rw [setEdge_col, updFun_of_ne _ hp]) hl
  exact reachable_of_col hl' (Or.inr hst)
structure FinalCfg {k : ℕ} (c : PEC G (Fin k)) (a b u s₁ s₂ t₁ t₂ : V) (α β₁ β₂ γ₂ : Fin k) :
    Prop where
  cm : IsColMinus c a b
  cbu : c.col b u = some α
  cus₁ : c.col u s₁ = some β₁
  cus₂ : c.col u s₂ = some β₂
  cst₁ : c.col s₁ t₁ = some β₂
  cst₂ : c.col s₂ t₂ = some γ₂
  αa : c.IsFree a α
  β₁b : c.IsFree b β₁
  β₂A : InA c a b β₂
  γ₂A : InA c a b γ₂
  t₁α : c.IsFree t₁ α
  t₁β₁ : c.IsFree t₁ β₁
  t₁γ₂ : c.IsFree t₁ γ₂
  t₂α : c.IsFree t₂ α
  t₂β₁ : c.IsFree t₂ β₁
  t₂β₂ : c.IsFree t₂ β₂
set_option maxHeartbeats 1600000 in
theorem FinalCfg.exists_psi {k : ℕ} {c : PEC G (Fin k)} {α β₁ β₂ γ₂ : Fin k}
    (hd : Distinct7 a b u s₁ s₂ t₁ t₂) (h : FinalCfg c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₂)
    (hαβ₁ : α ≠ β₁) :
    ∃ ψ : PEC G (Fin k), IsColMinus ψ u s₁ ∧ ψ.col a b = some α ∧ ψ.col b u = some β₁ ∧
      ψ.col u s₂ = some β₂ ∧ ψ.col s₁ t₁ = some β₂ ∧ ψ.col s₂ t₂ = some γ₂ ∧
      ψ.IsFree u α ∧ ψ.IsFree s₁ β₁ ∧ (∀ ε, ψ.IsFree t₁ ε ↔ c.IsFree t₁ ε) ∧
      (∀ ε, ψ.IsFree t₂ ε ↔ c.IsFree t₂ ε) ∧
      (∀ ε, ε ≠ α → ε ≠ β₁ → ((ψ.IsFree a ε ↔ c.IsFree a ε) ∧ (ψ.IsFree b ε ↔ c.IsFree b ε))) := by
  have hbu : b ≠ u := hd.bu
  have hus₁ : u ≠ s₁ := hd.us₁
  have hc1bu : (unsetEdge c u s₁).col b u = some α := by
    rw [unsetEdge_col_of_ne c (by have := hd.bs₁; tauto)]; exact h.cbu
  have ha2 : (unsetEdge (unsetEdge c u s₁) b u).IsFree a α :=
    (isFree_unsetEdge_of_ne _ hd.ab hd.au α).2 ((isFree_unsetEdge_of_ne c hd.au hd.as₁ α).2 h.αa)
  have hb2 : (unsetEdge (unsetEdge c u s₁) b u).IsFree b α :=
    (isFree_unsetEdge_left _ hbu hc1bu α).2 (Or.inl rfl)
  set c3 := (unsetEdge (unsetEdge c u s₁) b u).setEdge α h.cm.adj ha2 hb2
  have hb3 : c3.IsFree b β₁ := by
    intro w hw
    rw [setEdge_col] at hw
    unfold updFun at hw
    split_ifs at hw with hp
    · exact hαβ₁ (Option.some_injective _ hw)
    · have hb2' : (unsetEdge (unsetEdge c u s₁) b u).IsFree b β₁ :=
        (isFree_unsetEdge_left _ hbu hc1bu β₁).2
          (Or.inr ((isFree_unsetEdge_of_ne c hbu hd.bs₁ β₁).2 h.β₁b))
      exact hb2' w hw
  have hu3 : c3.IsFree u β₁ := by
    intro w hw
    rw [setEdge_col_of_ne_left _ α h.cm.adj ha2 hb2 hd.au.symm hbu.symm] at hw
    have hu1 : (unsetEdge c u s₁).IsFree u β₁ := (isFree_unsetEdge_left c hus₁ h.cus₁ β₁).2
      (Or.inl rfl)
    exact ((isFree_unsetEdge_right _ hbu hc1bu β₁).2 (Or.inr hu1)) w hw
  set ψ := c3.setEdge β₁ (c.col_adj h.cbu) hb3 hu3
  have hcol : ∀ x y, ψ.col x y = if (x = b ∧ y = u) ∨ (x = u ∧ y = b) then some β₁ else
      if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then some α else
      if (x = b ∧ y = u) ∨ (x = u ∧ y = b) then none else
      if (x = u ∧ y = s₁) ∨ (x = s₁ ∧ y = u) then none else c.col x y := fun x y => rfl
  have hoff : ∀ x y, ¬ ((x = b ∧ y = u) ∨ (x = u ∧ y = b)) → ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
      ¬ ((x = u ∧ y = s₁) ∨ (x = s₁ ∧ y = u)) → ψ.col x y = c.col x y := by
    intro x y h1 h2 h3
    rw [hcol, if_neg h1, if_neg h2, if_neg h1, if_neg h3]
  have hd' := hd
  obtain ⟨ab, au, as₁, as₂, at₁, at₂, bu, bs₁, bs₂, bt₁, bt₂, us₁, us₂, ut₁, ut₂, s₁s₂, s₁t₁,
    s₁t₂, s₂t₁, s₂t₂, t₁t₂⟩ := hd'
  have hfar : ∀ w, w ≠ a → w ≠ b → w ≠ u → w ≠ s₁ → ∀ ε, ψ.IsFree w ε ↔ c.IsFree w ε := by
    intro w h1 h2 h3 h4 ε
    constructor <;> intro hw x hx
    · exact hw x (by rw [hoff w x (by tauto) (by tauto) (by tauto)]; exact hx)
    · rw [hoff w x (by tauto) (by tauto) (by tauto)] at hx
      exact hw x hx
  refine ⟨ψ, ⟨c.col_adj h.cus₁, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hfar t₁ at₁.symm bt₁.symm ut₁.symm s₁t₁.symm, hfar t₂ at₂.symm bt₂.symm ut₂.symm s₁t₂.symm, ?_⟩
  · rw [hcol, if_neg (by tauto), if_neg (by tauto), if_neg (by tauto), if_pos (Or.inl ⟨rfl, rfl⟩)]
  · intro x y hxy hne
    rw [hcol]
    split_ifs with h1 h2 h3
    · exact Option.some_ne_none _
    · exact Option.some_ne_none _
    · exact absurd (by rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Sym2.eq_swap]) hne
    · refine h.cm.total x y hxy fun he => h2 ?_
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
  · rw [hcol, if_neg (by tauto), if_pos (Or.inl ⟨rfl, rfl⟩)]
  · rw [hcol, if_pos (Or.inl ⟨rfl, rfl⟩)]
  · rw [hoff u s₂ (by tauto) (by tauto) (by tauto)]; exact h.cus₂
  · rw [hoff s₁ t₁ (by tauto) (by tauto) (by tauto)]; exact h.cst₁
  · rw [hoff s₂ t₂ (by tauto) (by tauto) (by tauto)]; exact h.cst₂
  · intro w hw
    by_cases hwb : w = b
    · subst hwb
      rw [hcol, if_pos (Or.inr ⟨rfl, rfl⟩)] at hw
      exact hαβ₁ (Option.some_injective _ hw).symm
    by_cases hws : w = s₁
    · subst hws
      rw [hcol, if_neg (by tauto), if_neg (by tauto), if_neg (by tauto),
        if_pos (Or.inl ⟨rfl, rfl⟩)] at hw
      cases hw
    rw [hoff u w (by tauto) (by tauto) (by tauto)] at hw
    have hub : c.col u b = some α := by rw [c.col_symm]; exact h.cbu
    exact hwb (c.col_proper hw hub)
  · intro w hw
    by_cases hwu : w = u
    · subst hwu
      rw [hcol, if_neg (by tauto), if_neg (by tauto), if_neg (by tauto),
        if_pos (Or.inr ⟨rfl, rfl⟩)] at hw
      cases hw
    rw [hoff s₁ w (by tauto) (by tauto) (by tauto)] at hw
    have hsu : c.col s₁ u = some β₁ := by rw [c.col_symm]; exact h.cus₁
    exact hwu (c.col_proper hw hsu)
  · intro ε hεα hεβ₁
    constructor
    · constructor <;> intro hw x hx
      · by_cases hxb : x = b
        · subst hxb; rw [h.cm.uncol] at hx; cases hx
        · exact hw x (by rw [hoff a x (by tauto) (by tauto) (by tauto)]; exact hx)
      · by_cases hxb : x = b
        · subst hxb
          rw [hcol, if_neg (by tauto), if_pos (Or.inl ⟨rfl, rfl⟩)] at hx
          exact hεα (Option.some_injective _ hx).symm
        · rw [hoff a x (by tauto) (by tauto) (by tauto)] at hx
          exact hw x hx
    · constructor <;> intro hw x hx
      · by_cases hxu : x = u
        · subst hxu; rw [h.cbu] at hx; exact hεα (Option.some_injective _ hx).symm
        by_cases hxa : x = a
        · subst hxa; rw [c.col_symm, h.cm.uncol] at hx; cases hx
        exact hw x (by rw [hoff b x (by tauto) (by tauto) (by tauto)]; exact hx)
      · by_cases hxu : x = u
        · subst hxu
          rw [hcol, if_pos (Or.inl ⟨rfl, rfl⟩)] at hx
          exact hεβ₁ (Option.some_injective _ hx).symm
        by_cases hxa : x = a
        · subst hxa
          rw [hcol, if_neg (by tauto), if_pos (Or.inr ⟨rfl, rfl⟩)] at hx
          exact hεα (Option.some_injective _ hx).symm
        rw [hoff b x (by tauto) (by tauto) (by tauto)] at hx
        exact hw x hx
end Overfull
namespace Overfull
open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a b u s₁ s₂ t₁ t₂ : V}
set_option maxHeartbeats 4000000 in
theorem FinalCfg.contra (hG : IsClassTwo G) (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
    {c : PEC G (Fin G.maxDegree)} {α β₁ β₂ γ₂ : Fin G.maxDegree}
    (h : FinalCfg c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₂) (hγ₂α : γ₂ ≠ α) (hγ₂β₁ : γ₂ ≠ β₁) : False := by
  have hub : c.col u b = some α := by rw [c.col_symm]; exact h.cbu
  have hαβ₁ : α ≠ β₁ := by rintro rfl; exact hd.bs₁ (c.col_proper hub h.cus₁)
  have hαβ₂ : α ≠ β₂ := by rintro rfl; exact hd.bs₂ (c.col_proper hub h.cus₂)
  have hβ₁β₂ : β₁ ≠ β₂ := by rintro rfl; exact hd.s₁s₂ (c.col_proper h.cus₁ h.cus₂)
  have hβ₂γ₂ : β₂ ≠ γ₂ := by
    rintro rfl
    have : c.col s₂ u = some β₂ := by rw [c.col_symm]; exact h.cus₂
    exact hd.ut₂ (c.col_proper this h.cst₂)
  obtain ⟨ψ, hcm, hab, hbu, hus₂, hst₁, hst₂, hu, hs₁, ht₁, ht₂, hab'⟩ := h.exists_psi hd hαβ₁
  have ψt₁α := (ht₁ α).2 h.t₁α
  have ψt₁β₁ := (ht₁ β₁).2 h.t₁β₁
  have ψt₁γ₂ := (ht₁ γ₂).2 h.t₁γ₂
  have ψt₂α := (ht₂ α).2 h.t₂α
  have ψt₂β₁ := (ht₂ β₁).2 h.t₂β₁
  have ψt₂β₂ := (ht₂ β₂).2 h.t₂β₂
  have hβ₂ab : ψ.IsFree a β₂ ∨ ψ.IsFree b β₂ := by
    obtain ⟨h1, h2⟩ := hab' β₂ hαβ₂.symm hβ₁β₂.symm
    exact h.β₂A.elim (fun x => Or.inl (h1.2 x)) (fun x => Or.inr (h2.2 x))
  have hγ₂ab : ψ.IsFree a γ₂ ∨ ψ.IsFree b γ₂ := by
    obtain ⟨h1, h2⟩ := hab' γ₂ hγ₂α hγ₂β₁
    exact h.γ₂A.elim (fun x => Or.inl (h1.2 x)) (fun x => Or.inr (h2.2 x))
  have hr10 : (ψ.kempeGraph α β₂).Reachable u t₁ :=
    reach_t₁ hG hcm hd.ut₁ hst₁ hβ₁β₂ hαβ₁.symm hu hs₁ ψt₁β₁
  have hlab : (ψ.kempeGraph α β₂).Reachable a b :=
    (kempeGraph_adj_of_col (Or.inl hab)).reachable
  have hnau : ¬ (ψ.kempeGraph α β₂).Reachable a u := by
    intro r
    rcases hβ₂ab with ha | hb
    · exact not_three_linked ψ hd.ut₁ hd.au.symm hd.at₁.symm (Or.inl hu) (Or.inl ψt₁α)
        (Or.inr ha) hr10 r.symm
    · exact not_three_linked ψ hd.ut₁ hd.bu.symm hd.bt₁.symm (Or.inl hu) (Or.inl ψt₁α)
        (Or.inr hb) hr10 (r.symm.trans hlab)
  have ha2 : ψ.IsFree a β₂ := by
    by_contra hna
    have hb := hβ₂ab.resolve_left hna
    exact close_bu hG (hcm.kempeSwap α β₂ a) hd.bs₁ (kcol_keep ψ hbu (Or.inl ⟨hαβ₁.symm, hβ₁β₂⟩))
      ((kfree_of_ne ψ hαβ₁.symm hβ₁β₂).2 hs₁) ((kfree_flip₂ ψ hlab).2 hb)
      ((kfree_off ψ hnau α).2 hu)
  have hnat₁ : ¬ (ψ.kempeGraph α β₂).Reachable a t₁ := fun r => hnau (r.trans hr10.symm)
  have hnas₁ : ¬ (ψ.kempeGraph α β₂).Reachable a s₁ := fun r =>
    hnat₁ (reachable_of_col r (Or.inr hst₁))
  have hnat₂ : ¬ (ψ.kempeGraph α β₂).Reachable a t₂ := fun r =>
    hd.at₂ (eq_of_reachable_of_free_both ψ ψt₂α ψt₂β₂ r.symm)
  set ψ1 := ψ.kempeSwap α β₂ a with hψ1
  have hcm1 : IsColMinus ψ1 u s₁ := hcm.kempeSwap α β₂ a
  have ψ1ab : ψ1.col a b = some β₂ := kcol_flip₁ ψ hab (Reachable.refl a)
  have ψ1bu : ψ1.col b u = some β₁ := kcol_keep ψ hbu (Or.inl ⟨hαβ₁.symm, hβ₁β₂⟩)
  have ψ1us₂ : ψ1.col u s₂ = some β₂ := kcol_keep ψ hus₂ (Or.inr hnau)
  have ψ1st₁ : ψ1.col s₁ t₁ = some β₂ := kcol_keep ψ hst₁ (Or.inr hnas₁)
  have ψ1st₂ : ψ1.col s₂ t₂ = some γ₂ := kcol_keep ψ hst₂ (Or.inl ⟨hγ₂α, hβ₂γ₂.symm⟩)
  have ψ1u : ψ1.IsFree u α := (kfree_off ψ hnau α).2 hu
  have ψ1s₁ : ψ1.IsFree s₁ β₁ := (kfree_of_ne ψ hαβ₁.symm hβ₁β₂).2 hs₁
  have ψ1t₁ := kfree_off ψ hnat₁
  have ψ1t₂ := kfree_off ψ hnat₂
  have ψ1aα : ψ1.IsFree a α := (kfree_flip₂ ψ (Reachable.refl a)).2 ha2
  have ψ1γ₂ : ψ1.IsFree a γ₂ ∨ ψ1.IsFree b γ₂ :=
    hγ₂ab.elim (fun x => Or.inl ((kfree_of_ne ψ hγ₂α hβ₂γ₂.symm).2 x))
      (fun x => Or.inr ((kfree_of_ne ψ hγ₂α hβ₂γ₂.symm).2 x))
  have hl2 := (hcm1.ab_facts hG).2 α β₁ ψ1u ψ1s₁
  have hub2 : (ψ1.kempeGraph α β₁).Reachable u b :=
    (kempeGraph_adj_of_col (Or.inr (by rw [ψ1.col_symm]; exact ψ1bu))).reachable
  have hnau2 : ¬ (ψ1.kempeGraph α β₁).Reachable a u := fun r =>
    not_three_linked ψ1 hd.au hd.as₁ hd.us₁ (Or.inl ψ1aα) (Or.inl ψ1u) (Or.inr ψ1s₁) r
      (r.trans hl2)
  have hnab2 : ¬ (ψ1.kempeGraph α β₁).Reachable a b := fun r => hnau2 (r.trans hub2.symm)
  have hnas₁2 : ¬ (ψ1.kempeGraph α β₁).Reachable a s₁ := fun r => hnau2 (r.trans hl2.symm)
  have ψ1t₁α : ψ1.IsFree t₁ α := (ψ1t₁ α).2 ψt₁α
  have ψ1t₁β₁ : ψ1.IsFree t₁ β₁ := (ψ1t₁ β₁).2 ψt₁β₁
  have ψ1t₂α : ψ1.IsFree t₂ α := (ψ1t₂ α).2 ψt₂α
  have ψ1t₂β₁ : ψ1.IsFree t₂ β₁ := (ψ1t₂ β₁).2 ψt₂β₁
  have hnat₁2 : ¬ (ψ1.kempeGraph α β₁).Reachable a t₁ := fun r =>
    hd.at₁ (eq_of_reachable_of_free_both ψ1 ψ1t₁α ψ1t₁β₁ r.symm)
  have hnat₂2 : ¬ (ψ1.kempeGraph α β₁).Reachable a t₂ := fun r =>
    hd.at₂ (eq_of_reachable_of_free_both ψ1 ψ1t₂α ψ1t₂β₁ r.symm)
  set ψ2 := ψ1.kempeSwap α β₁ a with hψ2
  have hcm2 : IsColMinus ψ2 u s₁ := hcm1.kempeSwap α β₁ a
  have ψ2aβ₁ : ψ2.IsFree a β₁ := (kfree_flip₁ ψ1 (Reachable.refl a)).2 ψ1aα
  have ψ2ab : ψ2.col a b = some β₂ := kcol_keep ψ1 ψ1ab (Or.inl ⟨hαβ₂.symm, hβ₁β₂.symm⟩)
  have ψ2bu : ψ2.col b u = some β₁ := kcol_keep ψ1 ψ1bu (Or.inr hnab2)
  have ψ2us₂ : ψ2.col u s₂ = some β₂ := kcol_keep ψ1 ψ1us₂ (Or.inl ⟨hαβ₂.symm, hβ₁β₂.symm⟩)
  have ψ2st₁ : ψ2.col s₁ t₁ = some β₂ := kcol_keep ψ1 ψ1st₁ (Or.inl ⟨hαβ₂.symm, hβ₁β₂.symm⟩)
  have ψ2st₂ : ψ2.col s₂ t₂ = some γ₂ := kcol_keep ψ1 ψ1st₂ (Or.inl ⟨hγ₂α, hγ₂β₁⟩)
  have ψ2u : ψ2.IsFree u α := (kfree_off ψ1 hnau2 α).2 ψ1u
  have ψ2s₁ : ψ2.IsFree s₁ β₁ := (kfree_off ψ1 hnas₁2 β₁).2 ψ1s₁
  have ψ2t₁ := kfree_off ψ1 hnat₁2
  have ψ2t₂ := kfree_off ψ1 hnat₂2
  have ψ2t₁α : ψ2.IsFree t₁ α := (ψ2t₁ α).2 ψ1t₁α
  have ψ2t₁β₁ : ψ2.IsFree t₁ β₁ := (ψ2t₁ β₁).2 ψ1t₁β₁
  have ψ2t₁γ₂ : ψ2.IsFree t₁ γ₂ := (ψ2t₁ γ₂).2 ((ψ1t₁ γ₂).2 ψt₁γ₂)
  have ψ2t₂α : ψ2.IsFree t₂ α := (ψ2t₂ α).2 ψ1t₂α
  have ψ2t₂β₂ : ψ2.IsFree t₂ β₂ := (ψ2t₂ β₂).2 ((ψ1t₂ β₂).2 ψt₂β₂)
  have ψ2γ₂ : ψ2.IsFree a γ₂ ∨ ψ2.IsFree b γ₂ :=
    ψ1γ₂.elim (fun x => Or.inl ((kfree_of_ne ψ1 hγ₂α hγ₂β₁).2 x))
      (fun x => Or.inr ((kfree_of_ne ψ1 hγ₂α hγ₂β₁).2 x))
  by_cases hQ : ∃ z, (z = a ∨ z = b) ∧ (ψ2.kempeGraph α γ₂).Reachable u z ∧
      (ψ2.IsFree z α ∨ ψ2.IsFree z γ₂)
  ·
    obtain ⟨z, hz, hrz, hzf⟩ := hQ
    have hzu : z ≠ u := by rcases hz with rfl | rfl; exacts [hd.au, hd.bu]
    have hzt₂ : z ≠ t₂ := by rcases hz with rfl | rfl; exacts [hd.at₂, hd.bt₂]
    have hnut₂ : ¬ (ψ2.kempeGraph α γ₂).Reachable u t₂ := fun r =>
      not_three_linked ψ2 hzu.symm hd.ut₂ hzt₂ (Or.inl ψ2u) hzf (Or.inl ψ2t₂α) hrz r
    have ht₂s₂ : ψ2.col t₂ s₂ = some γ₂ := by rw [ψ2.col_symm]; exact ψ2st₂
    have hnt₁3 : ¬ (ψ2.kempeGraph α γ₂).Reachable t₂ t₁ := fun r =>
      hd.t₁t₂.symm (eq_of_reachable_of_free_both ψ2 ψ2t₁α ψ2t₁γ₂ r.symm)
    set ψ3 := ψ2.kempeSwap α γ₂ t₂ with hψ3
    have hcm3 : IsColMinus ψ3 u s₁ := hcm2.kempeSwap α γ₂ t₂
    have ψ3ts : ψ3.col t₂ s₂ = some α := kcol_flip₂ ψ2 ht₂s₂ (Reachable.refl t₂)
    have ψ3su : ψ3.col s₂ u = some β₂ := by
      rw [ψ3.col_symm]; exact kcol_keep ψ2 ψ2us₂ (Or.inl ⟨hαβ₂.symm, hβ₂γ₂⟩)
    have ψ3t₁s₁ : ψ3.col t₁ s₁ = some β₂ := by
      rw [ψ3.col_symm]; exact kcol_keep ψ2 ψ2st₁ (Or.inl ⟨hαβ₂.symm, hβ₂γ₂⟩)
    have ψ3u : ψ3.IsFree u α := (kfree_off ψ2 (fun r => hnut₂ r.symm) α).2 ψ2u
    have ψ3t₂β₂ : ψ3.IsFree t₂ β₂ := (kfree_of_ne ψ2 hαβ₂.symm hβ₂γ₂).2 ψ2t₂β₂
    have ψ3s₁ : ψ3.IsFree s₁ β₁ := (kfree_of_ne ψ2 hαβ₁.symm hγ₂β₁.symm).2 ψ2s₁
    have ψ3t₁β₁ : ψ3.IsFree t₁ β₁ := (kfree_of_ne ψ2 hαβ₁.symm hγ₂β₁.symm).2 ψ2t₁β₁
    have ψ3t₁α : ψ3.IsFree t₁ α := (kfree_off ψ2 hnt₁3 α).2 ψ2t₁α
    have hts₂ : (ψ3.kempeGraph α β₂).Reachable t₂ s₂ :=
      (kempeGraph_adj_of_col (Or.inl ψ3ts)).reachable
    have htu : (ψ3.kempeGraph α β₂).Reachable t₂ u := reachable_of_col hts₂ (Or.inr ψ3su)
    have hnt₁ : ¬ (ψ3.kempeGraph α β₂).Reachable t₂ t₁ := fun r =>
      not_three_linked ψ3 hd.ut₂.symm hd.t₁t₂.symm hd.ut₁ (Or.inr ψ3t₂β₂) (Or.inl ψ3u)
        (Or.inl ψ3t₁α) htu r
    set ψ4 := ψ3.kempeSwap α β₂ t₂ with hψ4
    have hcm4 : IsColMinus ψ4 u s₁ := hcm3.kempeSwap α β₂ t₂
    have ψ4u : ψ4.IsFree u β₂ := (kfree_flip₁ ψ3 htu).2 ψ3u
    have ψ4st₁ : ψ4.col s₁ t₁ = some β₂ := by
      rw [ψ4.col_symm]; exact kcol_keep ψ3 ψ3t₁s₁ (Or.inr hnt₁)
    have ψ4s₁ : ψ4.IsFree s₁ β₁ := (kfree_of_ne ψ3 hαβ₁.symm hβ₁β₂).2 ψ3s₁
    have ψ4t₁ : ψ4.IsFree t₁ β₁ := (kfree_of_ne ψ3 hαβ₁.symm hβ₁β₂).2 ψ3t₁β₁
    have hadj : G.Adj s₁ t₁ := ψ4.col_adj ψ4st₁
    set ψ5 := ψ4.setEdge β₁ hadj ψ4s₁ ψ4t₁
    have hcm5 : IsColMinus ψ5 u s₁ :=
      ⟨hcm4.adj, by
        rw [setEdge_col, updFun_of_ne _ (by have := hd.us₁; have := hd.ut₁; tauto)]
        exact hcm4.uncol,
        fun p q hpq hne => extends_setEdge ψ4 β₁ hadj ψ4s₁ ψ4t₁ p q (hcm4.total p q hpq hne)⟩
    exact close_uncol hG hcm5 ((isFree_setEdge_of_ne ψ4 β₁ hadj ψ4s₁ ψ4t₁ hd.us₁ hd.ut₁ β₂).2 ψ4u)
      (isFree_setEdge_old ψ4 β₁ hadj ψ4s₁ ψ4t₁ ψ4st₁)
  ·
    have hkeep : ∀ z, (z = a ∨ z = b) → ∀ ε,
        (ψ2.kempeSwap α γ₂ u).IsFree z ε ↔ ψ2.IsFree z ε := by
      intro z hz ε
      by_cases hr : (ψ2.kempeGraph α γ₂).Reachable u z
      · refine isFree_kempeSwap_of_neither ψ2 α γ₂ u (fun hf => hQ ⟨z, hz, hr, Or.inl hf⟩)
          (fun hf => hQ ⟨z, hz, hr, Or.inr hf⟩) ε
      · exact kfree_off ψ2 hr ε
    have hnut₁ : ¬ (ψ2.kempeGraph α γ₂).Reachable u t₁ := fun r =>
      hd.ut₁ (eq_of_reachable_of_free_both ψ2 ψ2t₁α ψ2t₁γ₂ r.symm)
    set ψ3 := ψ2.kempeSwap α γ₂ u with hψ3
    have hcm3 : IsColMinus ψ3 u s₁ := hcm2.kempeSwap α γ₂ u
    have ψ3u : ψ3.IsFree u γ₂ := (kfree_flip₁ ψ2 (Reachable.refl u)).2 ψ2u
    have ψ3t₁ := kfree_off ψ2 hnut₁
    have ψ3s₁ : ψ3.IsFree s₁ β₁ := (kfree_of_ne ψ2 hαβ₁.symm hγ₂β₁.symm).2 ψ2s₁
    have ψ3bu : ψ3.col b u = some β₁ := kcol_keep ψ2 ψ2bu (Or.inl ⟨hαβ₁.symm, hγ₂β₁.symm⟩)
    have ψ3ab : ψ3.col a b = some β₂ := kcol_keep ψ2 ψ2ab (Or.inl ⟨hαβ₂.symm, hβ₂γ₂⟩)
    have ψ3st₁ : ψ3.col s₁ t₁ = some β₂ := kcol_keep ψ2 ψ2st₁ (Or.inl ⟨hαβ₂.symm, hβ₂γ₂⟩)
    have ψ3aγ₂ : ψ3.IsFree a γ₂ := by
      by_contra hna
      have hb : ψ3.IsFree b γ₂ := by
        rcases ψ2γ₂ with x | x
        · exact absurd ((hkeep a (Or.inl rfl) γ₂).2 x) hna
        · exact (hkeep b (Or.inr rfl) γ₂).2 x
      exact close_bu hG hcm3 hd.bs₁ ψ3bu ψ3s₁ hb ψ3u
    have ψ3aβ₁ : ψ3.IsFree a β₁ := (hkeep a (Or.inl rfl) β₁).2 ψ2aβ₁
    have ψ3t₁β₁ : ψ3.IsFree t₁ β₁ := (ψ3t₁ β₁).2 ψ2t₁β₁
    have ψ3t₁γ₂ : ψ3.IsFree t₁ γ₂ := (ψ3t₁ γ₂).2 ψ2t₁γ₂
    have hr2 : (ψ3.kempeGraph γ₂ β₂).Reachable u t₁ :=
      reach_t₁ hG hcm3 hd.ut₁ ψ3st₁ hβ₁β₂ hγ₂β₁.symm ψ3u ψ3s₁ ψ3t₁β₁
    have hnau4 : ¬ (ψ3.kempeGraph γ₂ β₂).Reachable a u := fun r =>
      not_three_linked ψ3 hd.ut₁ hd.au.symm hd.at₁.symm (Or.inl ψ3u) (Or.inl ψ3t₁γ₂)
        (Or.inl ψ3aγ₂) hr2 r.symm
    set ψ4 := ψ3.kempeSwap γ₂ β₂ a with hψ4
    have hcm4 : IsColMinus ψ4 u s₁ := hcm3.kempeSwap γ₂ β₂ a
    have ψ4ab : ψ4.col a b = some γ₂ := kcol_flip₂ ψ3 ψ3ab (Reachable.refl a)
    have ψ4aβ₁ : ψ4.IsFree a β₁ := (kfree_of_ne ψ3 hγ₂β₁.symm hβ₁β₂).2 ψ3aβ₁
    have ψ4u : ψ4.IsFree u γ₂ := (kfree_off ψ3 hnau4 γ₂).2 ψ3u
    have ψ4bu : ψ4.col b u = some β₁ := kcol_keep ψ3 ψ3bu (Or.inl ⟨hγ₂β₁.symm, hβ₁β₂⟩)
    have ψ4s₁ : ψ4.IsFree s₁ β₁ := (kfree_of_ne ψ3 hγ₂β₁.symm hβ₁β₂).2 ψ3s₁
    have hau5 : (ψ4.kempeGraph γ₂ β₁).Reachable a u :=
      reachable_of_col (kempeGraph_adj_of_col (Or.inl ψ4ab)).reachable (Or.inr ψ4bu)
    have ψ5u : (ψ4.kempeSwap γ₂ β₁ a).IsFree u β₁ := (kfree_flip₁ ψ4 hau5).2 ψ4u
    have hnas₁ : ¬ (ψ4.kempeGraph γ₂ β₁).Reachable a s₁ := fun r =>
      not_three_linked ψ4 hd.au hd.as₁ hd.us₁ (Or.inr ψ4aβ₁) (Or.inl ψ4u) (Or.inr ψ4s₁) hau5 r
    exact close_uncol hG (hcm4.kempeSwap γ₂ β₁ a) ψ5u ((kfree_off ψ4 hnas₁ β₁).2 ψ4s₁)
end Overfull
namespace Overfull
open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a b u s₁ s₂ t₁ t₂ : V}
structure Mid0 {k : ℕ} (c : PEC G (Fin k)) (a b u s₁ s₂ t₁ t₂ : V) (α β₁ β₂ γ₂ : Fin k) :
    Prop where
  cm : IsColMinus c a b
  cbu : c.col b u = some α
  cus₁ : c.col u s₁ = some β₁
  cus₂ : c.col u s₂ = some β₂
  cst₁ : c.col s₁ t₁ = some α
  cst₂ : c.col s₂ t₂ = some γ₂
  αa : c.IsFree a α
  β₁A : InA c a b β₁
  β₂A : InA c a b β₂
  γ₂A : InA c a b γ₂
  t₁β₁ : c.IsFree t₁ β₁
  t₁β₂ : c.IsFree t₁ β₂
  t₁γ₂ : c.IsFree t₁ γ₂
  t₂α : c.IsFree t₂ α
  t₂β₁ : c.IsFree t₂ β₁
  t₂β₂ : c.IsFree t₂ β₂
theorem mid0_of_fork (hG : IsClassTwo G) (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
    {c : PEC G (Fin G.maxDegree)} {α β₁ β₂ γ₁ γ₂ : Fin G.maxDegree}
    (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂) (hr : Rainbow α β₁ β₂ γ₁ γ₂)
    (hT : TFull c t₁ t₂ α β₁ β₂) (hγ₁b : c.IsFree b γ₁) :
    ∃ d : PEC G (Fin G.maxDegree), Mid0 d a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₂ ∧ d.IsFree b γ₁ ∧
      d.IsFree t₂ γ₁ := by
  have hl := ksAB_link hG h.cm h.αa hγ₁b
  have hau := reachable_of_col hl (Or.inl h.cbu)
  have hnr : ∀ {x}, (c.kempeGraph α γ₁).Reachable t₁ x → ¬ (c.kempeGraph α γ₁).Reachable a x :=
    fun hx => ksAB_not_reach hG h.cm h.αa hγ₁b (Or.inl hT.1.1) hd.at₁.symm hd.bt₁.symm hx
  have hnu : ¬ (c.kempeGraph α γ₁).Reachable t₁ u := fun r => hnr r hau
  have hnt₂ : ¬ (c.kempeGraph α γ₁).Reachable t₁ t₂ := fun r =>
    hd.t₁t₂ (eq_of_reachable_of_free_both c hT.1.2 h.γ₁t₂ r.symm)
  have hkeep := fun (z : V) (hz : z = a ∨ z = b) =>
    kempeSwap_keeps_ab hG h.cm (Or.inl h.αa) (Or.inr hγ₁b) (Or.inl hT.1.1) hd.at₁.symm
      hd.bt₁.symm hz
  have hA := inA_kempeSwap_keeps hG h.cm (Or.inl h.αa) (Or.inr hγ₁b) (Or.inl hT.1.1)
    hd.at₁.symm hd.bt₁.symm
  have hβ₁γ₁ := h.β₁γ₁ hd
  have hβ₂γ₁ : β₂ ≠ γ₁ := hr.2.1.symm
  have hγ₂γ₁ : γ₂ ≠ γ₁ := h.γ₁γ₂.symm
  refine ⟨c.kempeSwap α γ₁ t₁, ⟨h.cm.kempeSwap α γ₁ t₁, ?_, kcol_keep c h.cus₁ (Or.inr hnu),
    kcol_keep c h.cus₂ (Or.inl ⟨(h.αβ₂ hd).symm, hβ₂γ₁⟩), ?_,
    kcol_keep c h.cst₂ (Or.inl ⟨hr.2.2.1, hγ₂γ₁⟩), (hkeep a (Or.inl rfl) α).2 h.αa,
    (hA β₁).2 h.β₁A, (hA β₂).2 h.β₂A, (hA γ₂).2 h.γ₂A,
    (kfree_of_ne c (h.αβ₁ hd).symm hβ₁γ₁).2 hT.2.1.1,
    (kfree_of_ne c (h.αβ₂ hd).symm hβ₂γ₁).2 hT.2.2.1,
    (kfree_of_ne c hr.2.2.1 hγ₂γ₁).2 h.γ₂t₁, (kfree_off c hnt₂ α).2 hT.1.2,
    (kfree_off c hnt₂ β₁).2 hT.2.1.2, (kfree_off c hnt₂ β₂).2 hT.2.2.2⟩,
    (hkeep b (Or.inr rfl) γ₁).2 hγ₁b, (kfree_off c hnt₂ γ₁).2 h.γ₁t₂⟩
  · rw [PEC.col_symm]; exact kcol_keep c h.cub (Or.inr hnu)
  · rw [PEC.col_symm]; exact kcol_flip₂ c h.ct₁s (Reachable.refl t₁)
theorem mid1_of_mid0 (hG : IsClassTwo G) (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
    {d : PEC G (Fin G.maxDegree)} {α β₁ β₂ γ₁ γ₂ : Fin G.maxDegree}
    (h : Mid0 d a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₂) (hγ₁b : d.IsFree b γ₁) (hγ₁t₂ : d.IsFree t₂ γ₁)
    (hαγ₂ : α ≠ γ₂) (hβ₁γ₂ : β₁ ≠ γ₂) (hαγ₁ : α ≠ γ₁) (hβ₁γ₁ : β₁ ≠ γ₁) (hβ₂γ₁ : β₂ ≠ γ₁)
    (hγ₂γ₁ : γ₂ ≠ γ₁) :
    ∃ d' : PEC G (Fin G.maxDegree), Mid0 d' a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₂ ∧ d'.IsFree b β₂ := by
  by_cases hβ₂b : d.IsFree b β₂
  · exact ⟨d, h, hβ₂b⟩
  have hβ₂a : d.IsFree a β₂ := h.β₂A.resolve_right hβ₂b
  have hub : d.col u b = some α := by rw [d.col_symm]; exact h.cbu
  have hαβ₂ : α ≠ β₂ := by rintro rfl; exact hd.bs₂ (d.col_proper hub h.cus₂)
  have hβ₁β₂ : β₁ ≠ β₂ := by rintro rfl; exact hd.s₁s₂ (d.col_proper h.cus₁ h.cus₂)
  have hβ₂γ₂ : β₂ ≠ γ₂ := by
    rintro rfl
    have : d.col s₂ u = some β₂ := by rw [d.col_symm]; exact h.cus₂
    exact hd.ut₂ (d.col_proper this h.cst₂)
  have step : ∃ d₂ : PEC G (Fin G.maxDegree), Mid0 d₂ a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₂ ∧
      d₂.IsFree b γ₂ ∧ d₂.IsFree a β₂ := by
    by_cases hγ₂b : d.IsFree b γ₂
    · exact ⟨d, h, hγ₂b, hβ₂a⟩
    have hγ₂a : d.IsFree a γ₂ := h.γ₂A.resolve_right hγ₂b
    have hnt₂ : ¬ (d.kempeGraph γ₂ γ₁).Reachable a t₂ :=
      ksAB_not_reach hG h.cm hγ₂a hγ₁b (Or.inr hγ₁t₂) hd.at₂.symm hd.bt₂.symm (Reachable.refl t₂)
    have hfo := fun {w} (hwa : w ≠ a) (hwb : w ≠ b) ε =>
      ksAB_free_other hG h.cm hγ₂a hγ₁b hwa hwb ε
    refine ⟨d.kempeSwap γ₂ γ₁ a, ⟨h.cm.kempeSwap γ₂ γ₁ a,
      kcol_keep d h.cbu (Or.inl ⟨hαγ₂, hαγ₁⟩), kcol_keep d h.cus₁ (Or.inl ⟨hβ₁γ₂, hβ₁γ₁⟩),
      kcol_keep d h.cus₂ (Or.inl ⟨hβ₂γ₂, hβ₂γ₁⟩), kcol_keep d h.cst₁ (Or.inl ⟨hαγ₂, hαγ₁⟩),
      ?_, (ksAB_free_a_of_ne hG h.cm hγ₂a hγ₁b hαγ₂ hαγ₁).2 h.αa,
      (ksAB_inA hG h.cm hγ₂a hγ₁b β₁).2 h.β₁A, (ksAB_inA hG h.cm hγ₂a hγ₁b β₂).2 h.β₂A,
      (ksAB_inA hG h.cm hγ₂a hγ₁b γ₂).2 h.γ₂A,
      (hfo hd.at₁.symm hd.bt₁.symm β₁).2 h.t₁β₁, (hfo hd.at₁.symm hd.bt₁.symm β₂).2 h.t₁β₂,
      (hfo hd.at₁.symm hd.bt₁.symm γ₂).2 h.t₁γ₂, (hfo hd.at₂.symm hd.bt₂.symm α).2 h.t₂α,
      (hfo hd.at₂.symm hd.bt₂.symm β₁).2 h.t₂β₁, (hfo hd.at₂.symm hd.bt₂.symm β₂).2 h.t₂β₂⟩,
      ksAB_free_b hG h.cm hγ₂a hγ₁b, (ksAB_free_a_of_ne hG h.cm hγ₂a hγ₁b hβ₂γ₂ hβ₂γ₁).2 hβ₂a⟩
    have : d.col t₂ s₂ = some γ₂ := by rw [d.col_symm]; exact h.cst₂
    rw [PEC.col_symm]; exact kcol_keep d this (Or.inr hnt₂)
  obtain ⟨d₂, h₂, hγ₂b₂, hβ₂a₂⟩ := step
  have ht₂s₂ : d₂.col t₂ s₂ = some γ₂ := by rw [d₂.col_symm]; exact h₂.cst₂
  have hs₂u : d₂.col s₂ u = some β₂ := by rw [d₂.col_symm]; exact h₂.cus₂
  have hs₂ : (d₂.kempeGraph β₂ γ₂).Reachable t₂ s₂ :=
    (kempeGraph_adj_of_col (Or.inr ht₂s₂)).reachable
  have hu : (d₂.kempeGraph β₂ γ₂).Reachable t₂ u := reachable_of_col hs₂ (Or.inl hs₂u)
  have hnr : ∀ {x}, (d₂.kempeGraph β₂ γ₂).Reachable t₂ x → ¬ (d₂.kempeGraph β₂ γ₂).Reachable a x :=
    fun hx => ksAB_not_reach hG h₂.cm hβ₂a₂ hγ₂b₂ (Or.inl h₂.t₂β₂) hd.at₂.symm hd.bt₂.symm hx
  have hfo := fun {w} (hwa : w ≠ a) (hwb : w ≠ b) ε =>
    ksAB_free_other hG h₂.cm hβ₂a₂ hγ₂b₂ hwa hwb ε
  refine ⟨d₂.kempeSwap β₂ γ₂ a, ⟨h₂.cm.kempeSwap β₂ γ₂ a,
    kcol_keep d₂ h₂.cbu (Or.inl ⟨hαβ₂, hαγ₂⟩), kcol_keep d₂ h₂.cus₁ (Or.inl ⟨hβ₁β₂, hβ₁γ₂⟩),
    kcol_keep d₂ h₂.cus₂ (Or.inr (hnr hu)), kcol_keep d₂ h₂.cst₁ (Or.inl ⟨hαβ₂, hαγ₂⟩), ?_,
    (ksAB_free_a_of_ne hG h₂.cm hβ₂a₂ hγ₂b₂ hαβ₂ hαγ₂).2 h₂.αa,
    (ksAB_inA hG h₂.cm hβ₂a₂ hγ₂b₂ β₁).2 h₂.β₁A, (ksAB_inA hG h₂.cm hβ₂a₂ hγ₂b₂ β₂).2 h₂.β₂A,
    (ksAB_inA hG h₂.cm hβ₂a₂ hγ₂b₂ γ₂).2 h₂.γ₂A,
    (hfo hd.at₁.symm hd.bt₁.symm β₁).2 h₂.t₁β₁, (hfo hd.at₁.symm hd.bt₁.symm β₂).2 h₂.t₁β₂,
    (hfo hd.at₁.symm hd.bt₁.symm γ₂).2 h₂.t₁γ₂, (hfo hd.at₂.symm hd.bt₂.symm α).2 h₂.t₂α,
    (hfo hd.at₂.symm hd.bt₂.symm β₁).2 h₂.t₂β₁, (hfo hd.at₂.symm hd.bt₂.symm β₂).2 h₂.t₂β₂⟩,
    ksAB_free_b hG h₂.cm hβ₂a₂ hγ₂b₂⟩
  rw [PEC.col_symm]; exact kcol_keep d₂ ht₂s₂ (Or.inr (hnr (Reachable.refl t₂)))
theorem final_of_mid1 (hG : IsClassTwo G) (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
    {d : PEC G (Fin G.maxDegree)} {α β₁ β₂ γ₂ : Fin G.maxDegree}
    (h : Mid0 d a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₂) (hβ₂b : d.IsFree b β₂) (hαγ₂ : α ≠ γ₂)
    (hβ₁γ₂ : β₁ ≠ γ₂) :
    ∃ d' : PEC G (Fin G.maxDegree), FinalCfg d' a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₂ := by
  have hub : d.col u b = some α := by rw [d.col_symm]; exact h.cbu
  have hαβ₁ : α ≠ β₁ := by rintro rfl; exact hd.bs₁ (d.col_proper hub h.cus₁)
  have hαβ₂ : α ≠ β₂ := by rintro rfl; exact hd.bs₂ (d.col_proper hub h.cus₂)
  have hβ₁β₂ : β₁ ≠ β₂ := by rintro rfl; exact hd.s₁s₂ (d.col_proper h.cus₁ h.cus₂)
  have hβ₂γ₂ : β₂ ≠ γ₂ := by
    rintro rfl
    have : d.col s₂ u = some β₂ := by rw [d.col_symm]; exact h.cus₂
    exact hd.ut₂ (d.col_proper this h.cst₂)
  have hl := ksAB_link hG h.cm h.αa hβ₂b
  have hau := reachable_of_col hl (Or.inl h.cbu)
  have hnr : ∀ {x}, (d.kempeGraph α β₂).Reachable t₁ x → ¬ (d.kempeGraph α β₂).Reachable a x :=
    fun hx => ksAB_not_reach hG h.cm h.αa hβ₂b (Or.inr h.t₁β₂) hd.at₁.symm hd.bt₁.symm hx
  have hnu : ¬ (d.kempeGraph α β₂).Reachable t₁ u := fun r => hnr r hau
  have hnt₂ : ¬ (d.kempeGraph α β₂).Reachable t₁ t₂ := fun r =>
    hd.t₁t₂ (eq_of_reachable_of_free_both d h.t₂α h.t₂β₂ r.symm)
  have hkeep := fun (z : V) (hz : z = a ∨ z = b) =>
    kempeSwap_keeps_ab hG h.cm (Or.inl h.αa) (Or.inr hβ₂b) (Or.inr h.t₁β₂) hd.at₁.symm
      hd.bt₁.symm hz
  have hA := inA_kempeSwap_keeps hG h.cm (Or.inl h.αa) (Or.inr hβ₂b) (Or.inr h.t₁β₂)
    hd.at₁.symm hd.bt₁.symm
  set d' := d.kempeSwap α β₂ t₁ with hd'
  have hcm' : IsColMinus d' a b := h.cm.kempeSwap α β₂ t₁
  have c'bu : d'.col b u = some α := by rw [d'.col_symm]; exact kcol_keep d hub (Or.inr hnu)
  have c'us₁ : d'.col u s₁ = some β₁ := kcol_keep d h.cus₁ (Or.inl ⟨hαβ₁.symm, hβ₁β₂⟩)
  have c'us₂ : d'.col u s₂ = some β₂ := kcol_keep d h.cus₂ (Or.inr hnu)
  have c'st₁ : d'.col s₁ t₁ = some β₂ := by
    have : d.col t₁ s₁ = some α := by rw [d.col_symm]; exact h.cst₁
    rw [d'.col_symm]; exact kcol_flip₁ d this (Reachable.refl t₁)
  have c'st₂ : d'.col s₂ t₂ = some γ₂ := kcol_keep d h.cst₂ (Or.inl ⟨hαγ₂.symm, hβ₂γ₂.symm⟩)
  have c'αa : d'.IsFree a α := (hkeep a (Or.inl rfl) α).2 h.αa
  have c't₁α : d'.IsFree t₁ α := (kfree_flip₂ d (Reachable.refl t₁)).2 h.t₁β₂
  have c't₁β₁ : d'.IsFree t₁ β₁ := (kfree_of_ne d hαβ₁.symm hβ₁β₂).2 h.t₁β₁
  have c't₁γ₂ : d'.IsFree t₁ γ₂ := (kfree_of_ne d hαγ₂.symm hβ₂γ₂.symm).2 h.t₁γ₂
  have c't₂α : d'.IsFree t₂ α := (kfree_off d hnt₂ α).2 h.t₂α
  have c't₂β₁ : d'.IsFree t₂ β₁ := (kfree_off d hnt₂ β₁).2 h.t₂β₁
  have c't₂β₂ : d'.IsFree t₂ β₂ := (kfree_off d hnt₂ β₂).2 h.t₂β₂
  have c'β₂b : d'.IsFree b β₂ := (hkeep b (Or.inr rfl) β₂).2 hβ₂b
  have c'β₁A : InA d' a b β₁ := (hA β₁).2 h.β₁A
  have c'γ₂A : InA d' a b γ₂ := (hA γ₂).2 h.γ₂A
  by_cases hβ₁b : d'.IsFree b β₁
  · exact ⟨d', hcm', c'bu, c'us₁, c'us₂, c'st₁, c'st₂, c'αa, hβ₁b, Or.inr c'β₂b, c'γ₂A, c't₁α,
      c't₁β₁, c't₁γ₂, c't₂α, c't₂β₁, c't₂β₂⟩
  have hβ₁a : d'.IsFree a β₁ := c'β₁A.resolve_right hβ₁b
  have ht₁s₁ : d'.col t₁ s₁ = some β₂ := by rw [d'.col_symm]; exact c'st₁
  have hs₁u : d'.col s₁ u = some β₁ := by rw [d'.col_symm]; exact c'us₁
  have hs₁ : (d'.kempeGraph β₁ β₂).Reachable t₁ s₁ :=
    (kempeGraph_adj_of_col (Or.inr ht₁s₁)).reachable
  have hu : (d'.kempeGraph β₁ β₂).Reachable t₁ u := reachable_of_col hs₁ (Or.inl hs₁u)
  have hnr' : ∀ {x}, (d'.kempeGraph β₁ β₂).Reachable t₁ x →
      ¬ (d'.kempeGraph β₁ β₂).Reachable a x := fun hx =>
    ksAB_not_reach hG hcm' hβ₁a c'β₂b (Or.inl c't₁β₁) hd.at₁.symm hd.bt₁.symm hx
  have hfo := fun {w} (hwa : w ≠ a) (hwb : w ≠ b) ε =>
    ksAB_free_other hG hcm' hβ₁a c'β₂b hwa hwb ε
  refine ⟨d'.kempeSwap β₁ β₂ a, hcm'.kempeSwap β₁ β₂ a,
    kcol_keep d' c'bu (Or.inl ⟨hαβ₁, hαβ₂⟩), kcol_keep d' c'us₁ (Or.inr (hnr' hu)),
    kcol_keep d' c'us₂ (Or.inr (hnr' hu)), ?_, kcol_keep d' c'st₂ (Or.inl ⟨hβ₁γ₂.symm,
      hβ₂γ₂.symm⟩), (ksAB_free_a_of_ne hG hcm' hβ₁a c'β₂b hαβ₁ hαβ₂).2 c'αa,
    ksAB_free_b hG hcm' hβ₁a c'β₂b, (ksAB_inA hG hcm' hβ₁a c'β₂b β₂).2 (Or.inr c'β₂b),
    (ksAB_inA hG hcm' hβ₁a c'β₂b γ₂).2 c'γ₂A,
    (hfo hd.at₁.symm hd.bt₁.symm α).2 c't₁α, (hfo hd.at₁.symm hd.bt₁.symm β₁).2 c't₁β₁,
    (hfo hd.at₁.symm hd.bt₁.symm γ₂).2 c't₁γ₂, (hfo hd.at₂.symm hd.bt₂.symm α).2 c't₂α,
    (hfo hd.at₂.symm hd.bt₂.symm β₁).2 c't₂β₁, (hfo hd.at₂.symm hd.bt₂.symm β₂).2 c't₂β₂⟩
  rw [PEC.col_symm]; exact kcol_keep d' ht₁s₁ (Or.inr (hnr' (Reachable.refl t₁)))
theorem claim59 (hG : IsClassTwo G) (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
    {c : PEC G (Fin G.maxDegree)} {α β₁ β₂ γ₁ γ₂ : Fin G.maxDegree}
    (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂) (hr : Rainbow α β₁ β₂ γ₁ γ₂)
    (hT : TFull c t₁ t₂ α β₁ β₂) (hγ₁b : c.IsFree b γ₁) : False := by
  obtain ⟨d, hm, hb, ht⟩ := mid0_of_fork hG hd h hr hT hγ₁b
  obtain ⟨d', hm', hβ₂b⟩ := mid1_of_mid0 hG hd hm hb ht hr.2.2.1.symm hr.2.2.2.symm hr.1.symm
    (h.β₁γ₁ hd) hr.2.1.symm h.γ₁γ₂.symm
  obtain ⟨d'', hf⟩ := final_of_mid1 hG hd hm' hβ₂b hr.2.2.1.symm hr.2.2.2.symm
  exact hf.contra hG hd hr.2.2.1 hr.2.2.2
end Overfull
namespace Overfull
open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a b u s₁ s₂ t₁ t₂ : V}
theorem TFull.swap {k : ℕ} {c : PEC G (Fin k)} {α β₁ β₂ : Fin k}
    (h : TFull c t₁ t₂ α β₁ β₂) : TFull c t₂ t₁ α β₂ β₁ :=
  ⟨both_swap.2 h.1, both_swap.2 h.2.2, both_swap.2 h.2.1⟩
theorem no_fork (hG : IsClassTwo G) (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
    (hH : ForkHyp G a b t₁ t₂) (c : PEC G (Fin G.maxDegree))
    (α β₁ β₂ γ₁ γ₂ : Fin G.maxDegree) (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂) : False := by
  refine claim56 hG hd hH (fun c α β₁ β₂ γ₁ γ₂ h hr => ?_) c α β₁ β₂ γ₁ γ₂ h
  refine claim57 hG hd hH hr (fun c' h' h0 h1 h2 => ?_) c h
  exact claim58 hG hd hr (fun _ h'' hT hb => claim59 hG hd h'' hr hT hb) hH
    (fun _ h'' hT hb => claim59 hG hd.swap h''.swap hr.swap hT.swap hb) h' ⟨h0, h1, h2⟩
theorem card_compl_missing {c : PEC G (Fin G.maxDegree)} (hcm : IsColMinus c a b) {t : V}
    (hta : t ≠ a) (htb : t ≠ b) : #(univ \ missing c t) = G.degree t := by
  have h1 := card_missing_add_colNbrs c t
  have h2 := hcm.card_colNbrs t
  simp only [hta, htb, or_self, if_false, add_zero] at h2
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  omega
theorem forkHyp_of_degree (hG : IsClassTwo G)
    (hdeg : G.degree a + G.degree t₁ + G.degree t₂ + 1 ≤ G.maxDegree)
    (h₁ : 2 ≤ G.degree t₁) (h₂ : 2 ≤ G.degree t₂) (hat₁ : a ≠ t₁) (hbt₁ : b ≠ t₁)
    (hat₂ : a ≠ t₂) (hbt₂ : b ≠ t₂) : ForkHyp G a b t₁ t₂ := by
  intro c hcm
  obtain ⟨hdis, -⟩ := hcm.ab_facts hG
  set A := missing c a ∪ missing c b with hA
  have hAcard : #A = #(missing c a) + #(missing c b) := by
    refine card_union_of_disjoint (disjoint_left.2 fun θ ha hb => ?_)
    exact hdis θ (mem_missing.1 ha) (mem_missing.1 hb)
  have hma : #(missing c a) + G.degree a = G.maxDegree + 1 := by
    have e1 := card_missing_add_colNbrs c a
    have e2 := hcm.card_colNbrs a
    simp only [true_or, if_true] at e2
    omega
  have hmb : 1 ≤ #(missing c b) := by
    obtain ⟨η, hη⟩ := hcm.exists_free_right
    exact card_pos.2 ⟨η, mem_missing.2 hη⟩
  have hN₁ := card_compl_missing hcm hat₁.symm hbt₁.symm
  have hN₂ := card_compl_missing hcm hat₂.symm hbt₂.symm
  have hmemA : ∀ {θ}, θ ∈ A → InA c a b θ := fun hθ => by
    rcases mem_union.1 hθ with h | h
    · exact Or.inl (mem_missing.1 h)
    · exact Or.inr (mem_missing.1 h)
  have hS : 3 ≤ #(A ∩ (missing c t₁ ∩ missing c t₂)) := by
    have hsub : A ⊆ (A ∩ (missing c t₁ ∩ missing c t₂)) ∪ (univ \ missing c t₁) ∪
        (univ \ missing c t₂) := by
      intro θ hθ
      by_cases e1 : θ ∈ missing c t₁
      · by_cases e2 : θ ∈ missing c t₂
        · exact mem_union_left _ (mem_union_left _ (mem_inter.2 ⟨hθ, mem_inter.2 ⟨e1, e2⟩⟩))
        · exact mem_union_right _ (mem_sdiff.2 ⟨mem_univ _, e2⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_sdiff.2 ⟨mem_univ _, e1⟩))
    have := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    omega
  have hSi : ∀ {t}, t ≠ a → t ≠ b → G.degree a + G.degree t + 3 ≤ G.maxDegree →
      5 ≤ #(A ∩ missing c t) := by
    intro t hta htb hle
    have hsub : A ⊆ (A ∩ missing c t) ∪ (univ \ missing c t) := by
      intro θ hθ
      by_cases e : θ ∈ missing c t
      · exact mem_union_left _ (mem_inter.2 ⟨hθ, e⟩)
      · exact mem_union_right _ (mem_sdiff.2 ⟨mem_univ _, e⟩)
    have := (card_le_card hsub).trans (card_union_le _ _)
    have hN := card_compl_missing hcm hta htb
    omega
  have hS₁ := hSi hat₁.symm hbt₁.symm (by omega)
  have hS₂ := hSi hat₂.symm hbt₂.symm (by omega)
  refine ⟨fun x y => ?_, fun x y z w => ?_, fun x y z w => ?_⟩
  · obtain ⟨θ, hθ, hn⟩ := exists_mem_notMem_of_card_lt_card
      (s := ({x, y} : Finset (Fin G.maxDegree))) ((card_le_two).trans_lt hS)
    simp only [mem_insert, mem_singleton, not_or] at hn
    obtain ⟨hθA, hθt⟩ := mem_inter.1 hθ
    exact ⟨θ, hn.1, hn.2, hmemA hθA, mem_missing.1 (mem_inter.1 hθt).1,
      mem_missing.1 (mem_inter.1 hθt).2⟩
  · obtain ⟨θ, hθ, hn⟩ := exists_mem_notMem_of_card_lt_card
      (s := ({x, y, z, w} : Finset (Fin G.maxDegree))) ((card_le_four).trans_lt hS₁)
    simp only [mem_insert, mem_singleton, not_or] at hn
    obtain ⟨hθA, hθt⟩ := mem_inter.1 hθ
    exact ⟨θ, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2, hmemA hθA, mem_missing.1 hθt⟩
  · obtain ⟨θ, hθ, hn⟩ := exists_mem_notMem_of_card_lt_card
      (s := ({x, y, z, w} : Finset (Fin G.maxDegree))) ((card_le_four).trans_lt hS₂)
    simp only [mem_insert, mem_singleton, not_or] at hn
    obtain ⟨hθA, hθt⟩ := mem_inter.1 hθ
    exact ⟨θ, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2, hmemA hθA, mem_missing.1 hθt⟩
end Overfull
end
/-
Caochen toolkit (bespoke): K1, K2 counting, KT2, KT3, KT4, K4, K5, K8a, K8b.

Part of the h25 clean-room Cao-Chen formalisation (bespoke code, Apache-2.0 compatible).
Concatenation order for a single-file build: Toolkit.lean, Tools.lean, MidLower.lean
(drop the import line and the set_option header of every file but the first).
-/
section
namespace Caochen
open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset Overfull
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem card_missing_add_degree {k : ℕ} {c : PEC G (Fin k)} {a b : V} (hcm : IsColMinus c a b)
    (v : V) : #(missing c v) + G.degree v = k + (if v = a ∨ v = b then 1 else 0) := by
  have h1 := card_missing_add_colNbrs c v
  have h2 := hcm.card_colNbrs v
  omega
theorem card_missing_of_ne {k : ℕ} {c : PEC G (Fin k)} {a b : V} (hcm : IsColMinus c a b)
    {v : V} (ha : v ≠ a) (hb : v ≠ b) : #(missing c v) + G.degree v = k := by
  have := card_missing_add_degree hcm v
  rw [if_neg (by tauto)] at this
  exact this
theorem card_missing_left {k : ℕ} {c : PEC G (Fin k)} {a b : V} (hcm : IsColMinus c a b) :
    #(missing c a) + G.degree a = k + 1 := by
  have := card_missing_add_degree hcm a
  rwa [if_pos (Or.inl rfl)] at this
theorem card_missing_right {k : ℕ} {c : PEC G (Fin k)} {a b : V} (hcm : IsColMinus c a b) :
    #(missing c b) + G.degree b = k + 1 := by
  have := card_missing_add_degree hcm b
  rwa [if_pos (Or.inr rfl)] at this
theorem sum_card_missing_le {k : ℕ} (c : PEC G (Fin k)) (S : Finset V)
    (h : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ γ, c.IsFree u γ → ¬ c.IsFree v γ) :
    ∑ v ∈ S, #(missing c v) ≤ k := by
  have hdisj : (S : Set V).PairwiseDisjoint (fun v => missing c v) := by
    intro u hu v hv huv
    rw [Function.onFun, Finset.disjoint_left]
    intro γ h1 h2
    exact h u hu v hv huv γ (mem_missing.1 h1) (mem_missing.1 h2)
  rw [← Finset.card_biUnion hdisj]
  calc #(S.biUnion fun v => missing c v) ≤ #(univ : Finset (Fin k)) := card_le_univ _
    _ = k := by simp
theorem star_multifan_elem (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {z x : V}
    (hcm : IsColMinus c z x) (W : Finset V) (hxW : x ∉ W)
    (hW : ∀ w ∈ W, ∃ γ, c.col z w = some γ ∧ c.IsFree x γ) :
    ∀ u ∈ insert z (insert x W), ∀ v ∈ insert z (insert x W), u ≠ v → ∀ γ,
      c.IsFree u γ → ¬ c.IsFree v γ := by
  classical
  set l := W.toList with hl
  have hnd : l.Nodup := W.nodup_toList
  let y : ℕ → V := fun i => if i = 0 then x else l.getD (i - 1) x
  have hy0 : y 0 = x := rfl
  have hyi : ∀ i (hi : i < l.length), y (i + 1) = l[i] := by
    intro i hi
    show (if i + 1 = 0 then x else l.getD (i + 1 - 1) x) = l[i]
    simp [List.getElem?_eq_getElem hi]
  have hmemW : ∀ i (hi : i < l.length), l[i] ∈ W := fun i hi => by
    rw [← Finset.mem_toList]; exact List.getElem_mem hi
  have hzW : ∀ w ∈ W, w ≠ z := fun w hw h => by
    obtain ⟨γ, hγ, -⟩ := hW w hw
    rw [h, c.col_self] at hγ
    cases hγ
  have hF : IsMultifan c z (l.length + 1) y := by
    refine ⟨Nat.succ_pos _, hcm.uncol, ?_, ?_, ?_⟩
    · intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact hcm.adj
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [hyi j (by omega)]
        obtain ⟨γ, hγ, -⟩ := hW _ (hmemW j (by omega))
        exact c.col_adj hγ
    · intro i hi j hj hij
      rcases Nat.eq_zero_or_pos i with rfl | hi0 <;> rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rfl
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [hy0, hyi j' (by omega)] at hij
        exact absurd (hij ▸ hmemW j' (by omega)) hxW
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        rw [hy0, hyi i' (by omega)] at hij
        exact absurd (hij ▸ hmemW i' (by omega)) hxW
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [hyi i' (by omega), hyi j' (by omega)] at hij
        have := (List.Nodup.getElem_inj_iff hnd).1 hij
        omega
    · intro i hi0 hi
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      refine ⟨0, hi0, ?_⟩
      rw [hyi i' (by omega), hy0]
      exact hW _ (hmemW i' (by omega))
  obtain ⟨hA, hA', -⟩ := multifan_elementary hG _ c z y (by rw [hy0]; exact hcm) hF
  have himg : W = (range l.length).image (fun i => y (i + 1)) := by
    ext w
    simp only [mem_image, mem_range]
    constructor
    · intro hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.2 hw)
      exact ⟨i, hi, hyi i hi⟩
    · rintro ⟨i, hi, rfl⟩
      rw [hyi i hi]; exact hmemW i hi
  let S : Finset V := insert z (insert x W)
  have hxz : x ≠ z := hcm.adj.ne.symm
  have hS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ γ, c.IsFree u γ → ¬ c.IsFree v γ := by
    have hidx : ∀ u ∈ S, u = z ∨ ∃ i < l.length + 1, y i = u := by
      intro u hu
      simp only [S, mem_insert] at hu
      rcases hu with rfl | rfl | hu
      · exact Or.inl rfl
      · exact Or.inr ⟨0, by omega, rfl⟩
      · rw [himg] at hu
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hu
        exact Or.inr ⟨i + 1, by simp at hi; omega, rfl⟩
    intro u hu v hv huv γ h1 h2
    rcases hidx u hu with rfl | ⟨i, hi, rfl⟩ <;> rcases hidx v hv with rfl | ⟨j, hj, rfl⟩
    · exact huv rfl
    · exact hA j hj γ h1 h2
    · exact hA i hi γ h2 h1
    · exact hA' i hi j hj (fun h => huv (h ▸ rfl)) γ h1 h2
  exact hS
theorem star_multifan_bound (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {z x : V}
    (hcm : IsColMinus c z x) (W : Finset V) (hxW : x ∉ W)
    (hW : ∀ w ∈ W, ∃ γ, c.col z w = some γ ∧ c.IsFree x γ) :
    #(missing c z) + #(missing c x) + ∑ w ∈ W, #(missing c w) ≤ G.maxDegree := by
  have hb := sum_card_missing_le c _ (star_multifan_elem hG hcm W hxW hW)
  have hxz : x ≠ z := hcm.adj.ne.symm
  have hzW : z ∉ W := fun h => by
    obtain ⟨γ, hγ, -⟩ := hW z h
    rw [c.col_self] at hγ; cases hγ
  have hzx : z ∉ insert x W := by
    simp only [mem_insert, not_or]; exact ⟨hxz.symm, hzW⟩
  rw [Finset.sum_insert hzx, Finset.sum_insert hxW] at hb
  omega
theorem hole_disjoint (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {a b : V}
    (hcm : IsColMinus c a b) {γ : Fin G.maxDegree} (ha : c.IsFree a γ) (hb : c.IsFree b γ) :
    False := by
  have hF : IsMultifan c a 1 (fun _ => b) :=
    ⟨Nat.one_pos, hcm.uncol, fun _ _ => hcm.adj, fun i hi j hj _ => by omega,
      fun i hi hi' => by omega⟩
  exact (multifan_elementary hG 1 c a (fun _ => b) hcm hF).1 0 Nat.one_pos γ ha hb
theorem hole_linked (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {a b : V}
    (hcm : IsColMinus c a b) {α η : Fin G.maxDegree} (ha : c.IsFree a α) (hb : c.IsFree b η) :
    (c.kempeGraph α η).Reachable a b := by
  have hF : IsMultifan c a 1 (fun _ => b) :=
    ⟨Nat.one_pos, hcm.uncol, fun _ _ => hcm.adj, fun i hi j hj _ => by omega,
      fun i hi hi' => by omega⟩
  exact (multifan_elementary hG 1 c a (fun _ => b) hcm hF).2.2 0 Nat.one_pos α η ha hb
def AgreeOff {C : Type*} (T : Finset C) (c c' : PEC G C) : Prop :=
  ∀ u v γ, γ ∉ T → (c.col u v = some γ ↔ c'.col u v = some γ)
namespace AgreeOff
variable {C : Type*} [DecidableEq C] {T T' : Finset C} {c c' c'' : PEC G C}
theorem refl (T : Finset C) (c : PEC G C) : AgreeOff T c c := fun _ _ _ _ => Iff.rfl
theorem trans (h : AgreeOff T c c') (h' : AgreeOff T c' c'') : AgreeOff T c c'' :=
  fun u v γ hγ => (h u v γ hγ).trans (h' u v γ hγ)
theorem mono (h : AgreeOff T c c') (hT : T ⊆ T') : AgreeOff T' c c' :=
  fun u v γ hγ => h u v γ (fun h' => hγ (hT h'))
theorem of_diff (hd : ∀ u v, c.col u v ≠ c'.col u v →
    (∀ γ, c.col u v = some γ → γ ∈ T) ∧ (∀ γ, c'.col u v = some γ → γ ∈ T)) :
    AgreeOff T c c' := by
  intro u v γ hγ
  by_cases he : c.col u v = c'.col u v
  · rw [he]
  · constructor
    · intro h1; exact absurd ((hd u v he).1 γ h1) hγ
    · intro h2; exact absurd ((hd u v he).2 γ h2) hγ
theorem isFree_iff (h : AgreeOff T c c') {γ : C} (hγ : γ ∉ T) (v : V) :
    c.IsFree v γ ↔ c'.IsFree v γ := by
  constructor
  · intro hv u hu; exact hv u ((h v u γ hγ).2 hu)
  · intro hv u hu; exact hv u ((h v u γ hγ).1 hu)
theorem kempeGraph_eq (h : AgreeOff T c c') {a b : C} (ha : a ∉ T) (hb : b ∉ T) :
    c.kempeGraph a b = c'.kempeGraph a b := by
  ext u v
  simp only [kempeGraph_adj, h u v a ha, h u v b hb]
end AgreeOff
variable {C : Type*} [DecidableEq C]
theorem kempeSwap_col_cases (c : PEC G C) (a b : C) (w u v : V) :
    (c.kempeSwap a b w).col u v = c.col u v ∨
      (c.kempeSwap a b w).col u v = (c.col u v).map (Equiv.swap a b) := by
  simp only [kempeSwap_col, kempeSwapFun]
  split_ifs <;> simp
theorem agreeOff_kempeSwap (c : PEC G C) (a b : C) (w : V) :
    AgreeOff {a, b} c (c.kempeSwap a b w) := by
  refine AgreeOff.of_diff fun u v hne => ?_
  rcases kempeSwap_col_cases c a b w u v with h | h
  · exact absurd h.symm hne
  · rw [h]
    rcases hc : c.col u v with _ | γ
    · simp
    · by_cases hγ : γ = a ∨ γ = b
      · refine ⟨fun δ hδ => ?_, fun δ hδ => ?_⟩
        · cases hδ; simp only [mem_insert, mem_singleton]; exact hγ
        · simp only [Option.map_some, Option.some.injEq] at hδ
          subst hδ
          rcases hγ with rfl | rfl <;> simp
      · exfalso
        apply hne
        rw [h, hc]
        simp only [Option.map_some, Option.some.injEq]
        push Not at hγ
        exact (Equiv.swap_apply_of_ne_of_ne hγ.1 hγ.2).symm
theorem AgreeOff.kempeSwap {T : Finset C} {c c' : PEC G C} (h : AgreeOff T c c') {a b : C}
    (ha : a ∉ T) (hb : b ∉ T) (w : V) : AgreeOff T (c.kempeSwap a b w) (c'.kempeSwap a b w) := by
  have hK := h.kempeGraph_eq ha hb
  intro u v γ hγ
  simp only [kempeSwap_col, kempeSwapFun]
  by_cases hr : (c'.kempeGraph a b).Reachable w u ∧ (c'.kempeGraph a b).Reachable w v
  swap
  · rw [if_neg (by rw [hK]; exact hr), if_neg hr]
    exact h u v γ hγ
  rw [if_pos (by rw [hK]; exact hr), if_pos hr]
  rcases h1 : c.col u v with _ | δ <;> rcases h2 : c'.col u v with _ | δ'
  · simp
  · simp only [Option.map_none, Option.map_some, reduceCtorEq, false_iff,
      Option.some.injEq]
    intro he
    have hδ' : δ' ∉ T := by
      intro hT; apply hγ; rw [← he]
      by_cases hda : δ' = a
      · subst hda; exact absurd hT ha
      by_cases hdb : δ' = b
      · subst hdb; exact absurd hT hb
      rw [Equiv.swap_apply_of_ne_of_ne hda hdb]; exact hT
    have := (h u v δ' hδ').2 h2
    rw [h1] at this; cases this
  · simp only [Option.map_none, Option.map_some, reduceCtorEq, iff_false,
      Option.some.injEq]
    intro he
    have hδ : δ ∉ T := by
      intro hT; apply hγ; rw [← he]
      by_cases hda : δ = a
      · subst hda; exact absurd hT ha
      by_cases hdb : δ = b
      · subst hdb; exact absurd hT hb
      rw [Equiv.swap_apply_of_ne_of_ne hda hdb]; exact hT
    have := (h u v δ hδ).1 h1
    rw [h2] at this; cases this
  · simp only [Option.map_some, Option.some.injEq]
    have hγ' : Equiv.swap a b γ ∉ T := by
      intro hT
      by_cases hga : γ = a
      · subst hga; rw [Equiv.swap_apply_left] at hT; exact hb hT
      by_cases hgb : γ = b
      · subst hgb; rw [Equiv.swap_apply_right] at hT; exact ha hT
      rw [Equiv.swap_apply_of_ne_of_ne hga hgb] at hT; exact hγ hT
    have key := h u v (Equiv.swap a b γ) hγ'
    rw [h1, h2] at key
    simp only [Option.some.injEq] at key
    have e1 : ∀ ε, (Equiv.swap a b ε = γ ↔ ε = Equiv.swap a b γ) := by
      intro ε; constructor
      · rintro rfl; simp
      · rintro rfl; simp
    rw [e1, e1]; exact key
end Caochen
namespace Caochen
open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset Overfull
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem hole_shift {k : ℕ} {c : PEC G (Fin k)} {x y z : V} (hcm : IsColMinus c x y)
    {γ : Fin k} (hxz : c.col x z = some γ) (hy : c.IsFree y γ) (hyz : y ≠ z) :
    ∃ ψ : PEC G (Fin k), IsColMinus ψ x z ∧ ψ.col x y = some γ ∧ AgreeOff {γ} c ψ ∧
      (∀ μ, ψ.IsFree x μ ↔ c.IsFree x μ) ∧ ψ.IsFree z γ ∧
      (∀ w, w ≠ x → w ≠ y → w ≠ z → ∀ μ, ψ.IsFree w μ ↔ c.IsFree w μ) := by
  obtain ⟨ψ, hψ, hψy, hagree, hx, hz, hw⟩ := exists_shift hcm.symm hxz hy hyz
  refine ⟨ψ, hψ.symm, by rw [ψ.col_symm]; exact hψy, ?_, hx, hz,
    fun w h1 h2 h3 => hw w h2 h1 h3⟩
  refine AgreeOff.of_diff fun u v hne => ?_
  have hxy : x ≠ y := hcm.adj.ne
  by_cases h1 : (u = y ∧ v = x) ∨ (u = x ∧ v = y)
  · have hc : c.col u v = none := by
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [c.col_symm]; exact hcm.uncol
      · exact hcm.uncol
    have hp : ψ.col u v = some γ := by
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hψy
      · rw [ψ.col_symm]; exact hψy
    rw [hc, hp]; simp
  by_cases h2 : (u = x ∧ v = z) ∨ (u = z ∧ v = x)
  · have hc : c.col u v = some γ := by
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxz
      · rw [c.col_symm]; exact hxz
    have hp : ψ.col u v = none := by
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hψ.symm.uncol
      · rw [ψ.col_symm]; exact hψ.symm.uncol
    rw [hc, hp]; simp
  exact absurd (hagree u v h1 h2) hne.symm
theorem agreeOff_kempeSwapCompl {k : ℕ} (c : PEC G (Fin k)) (a b : Fin k) (w : V) :
    AgreeOff {a, b} c (kempeSwapCompl c a b w) := by
  refine AgreeOff.of_diff fun u v hne => ?_
  by_cases hr : (c.kempeGraph a b).Reachable w u
  · exact absurd (kempeSwapCompl_col_of_reachable c a b hr v).symm hne
  rw [kempeSwapCompl_col_of_not_reachable c a b hr v] at hne ⊢
  rcases hc : c.col u v with _ | γ
  · simp [hc] at hne
  · rw [hc] at hne
    by_cases hγ : γ = a ∨ γ = b
    · refine ⟨fun δ hδ => ?_, fun δ hδ => ?_⟩
      · cases hδ; simp only [mem_insert, mem_singleton]; exact hγ
      · simp only [Option.map_some, Option.some.injEq] at hδ
        subst hδ
        rcases hγ with rfl | rfl <;> simp
    · exfalso
      apply hne
      push Not at hγ
      simp [Equiv.swap_apply_of_ne_of_ne hγ.1 hγ.2]
theorem kempeSwapCompl_isFree_swap {k : ℕ} (c : PEC G (Fin k)) {a b : Fin k} {x v : V}
    (hv : ¬ (c.kempeGraph a b).Reachable x v) (hb : c.IsFree v b) :
    (kempeSwapCompl c a b x).IsFree v a := by
  rw [kempeSwapCompl_isFree_of_not_reachable c a b hv, Equiv.swap_apply_left]
  exact hb
noncomputable def lowNbrs (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℝ) (v : V) : Finset V :=
  (G.neighborFinset v).filter fun w => (G.degree w : ℝ) < q
noncomputable def cost (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℝ) (v : V) : ℕ :=
  G.maxDegree - G.degree v + #(lowNbrs G q v)
noncomputable def bad {k : ℕ} (c : PEC G (Fin k)) (q : ℝ) (z : V) : Finset (Fin k) :=
  missing c z ∪ univ.filter fun γ => ∃ t ∈ lowNbrs G q z, c.col z t = some γ
noncomputable def Sel {k : ℕ} (c : PEC G (Fin k)) (q : ℝ) (x y : V) : Finset V :=
  ((G.neighborFinset x).erase y).filter fun z => ∃ γ ∈ bad c q y, c.col x z = some γ
theorem mem_lowNbrs {q : ℝ} {v w : V} :
    w ∈ lowNbrs G q v ↔ G.Adj v w ∧ (G.degree w : ℝ) < q := by
  simp [lowNbrs]
theorem card_edgeColours {k : ℕ} (c : PEC G (Fin k)) (z : V) (L : Finset V) :
    #(univ.filter fun γ => ∃ t ∈ L, c.col z t = some γ) =
      #(L.filter fun t => c.col z t ≠ none) := by
  symm
  refine Finset.card_bij (fun t ht => (c.col z t).get
    (Option.isSome_iff_ne_none.2 (mem_filter.1 ht).2)) ?_ ?_ ?_
  · intro t ht
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨t, (mem_filter.1 ht).1, by simp⟩
  · intro t1 h1 t2 h2 he
    have e1 : c.col z t1 = some ((c.col z t1).get
      (Option.isSome_iff_ne_none.2 (mem_filter.1 h1).2)) := by simp
    have e2 : c.col z t2 = some ((c.col z t2).get
      (Option.isSome_iff_ne_none.2 (mem_filter.1 h2).2)) := by simp
    rw [he] at e1
    exact c.col_proper e1 e2
  · intro γ hγ
    simp only [mem_filter, mem_univ, true_and] at hγ
    obtain ⟨t, ht, hct⟩ := hγ
    refine ⟨t, mem_filter.2 ⟨ht, by rw [hct]; simp⟩, by simp [hct]⟩
theorem card_bad_eq {k : ℕ} (c : PEC G (Fin k)) (q : ℝ) (z : V) :
    #(bad c q z) = #(missing c z) + #((lowNbrs G q z).filter fun t => c.col z t ≠ none) := by
  rw [bad, card_union_of_disjoint, card_edgeColours]
  rw [Finset.disjoint_left]
  intro γ h1 h2
  simp only [mem_filter, mem_univ, true_and] at h2
  obtain ⟨t, -, ht⟩ := h2
  exact (mem_missing.1 h1) t ht
theorem card_bad_of_ne {c : PEC G (Fin G.maxDegree)} {a b : V} (hcm : IsColMinus c a b)
    (q : ℝ) {z : V} (ha : z ≠ a) (hb : z ≠ b) : #(bad c q z) = cost G q z := by
  rw [card_bad_eq, cost]
  have h1 := card_missing_of_ne hcm ha hb
  have hf : (lowNbrs G q z).filter (fun t => c.col z t ≠ none) = lowNbrs G q z := by
    apply Finset.filter_true_of_mem
    intro t ht
    refine hcm.total z t (mem_lowNbrs.1 ht).1 ?_
    intro he
    rcases Sym2.eq_iff.1 he with ⟨h, -⟩ | ⟨h, -⟩
    · exact ha h
    · exact hb h
  rw [hf]
  omega
theorem card_bad_right {c : PEC G (Fin G.maxDegree)} {a b : V} (hcm : IsColMinus c a b)
    (q : ℝ) (ha : (G.degree a : ℝ) < q) : #(bad c q b) = cost G q b := by
  rw [card_bad_eq, cost]
  have h1 := card_missing_right hcm
  have hab : a ≠ b := hcm.adj.ne
  have hf : (lowNbrs G q b).filter (fun t => c.col b t ≠ none) = (lowNbrs G q b).erase a := by
    ext t
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨ht, hne⟩
      refine ⟨fun h => ?_, ht⟩
      subst h; exact hne (by rw [c.col_symm]; exact hcm.uncol)
    · rintro ⟨hta, ht⟩
      refine ⟨ht, hcm.total b t (mem_lowNbrs.1 ht).1 ?_⟩
      intro he
      rcases Sym2.eq_iff.1 he with ⟨h, -⟩ | ⟨-, h⟩
      · exact hab h.symm
      · exact hta h
  have hmem : a ∈ lowNbrs G q b := mem_lowNbrs.2 ⟨hcm.adj.symm, ha⟩
  rw [hf, card_erase_of_mem hmem]
  have := card_pos.2 ⟨a, hmem⟩
  have hd := G.degree_le_maxDegree b
  omega
theorem card_Sel_add {k : ℕ} {c : PEC G (Fin k)} {x y : V} (hcm : IsColMinus c x y) (q : ℝ) :
    #(Sel c q x y) + #(bad c q y ∩ missing c x) = #(bad c q y) := by
  have hsplit : #(bad c q y ∩ missing c x) + #(bad c q y \ missing c x) = #(bad c q y) := by
    rw [add_comm]; exact card_sdiff_add_card_inter _ _
  suffices h : #(Sel c q x y) = #(bad c q y \ missing c x) by omega
  have hsome : ∀ z ∈ Sel c q x y, (c.col x z).isSome := by
    intro z hz
    simp only [Sel, mem_filter] at hz
    obtain ⟨γ, -, hγ⟩ := hz.2
    simp [hγ]
  refine Finset.card_bij (fun z hz => (c.col x z).get (hsome z hz)) ?_ ?_ ?_
  · intro z hz
    have hz' := hz
    simp only [Sel, mem_filter] at hz'
    obtain ⟨γ, hγb, hγ⟩ := hz'.2
    have : (c.col x z).get (hsome z hz) = γ := by simp [hγ]
    rw [this, mem_sdiff, mem_missing]
    exact ⟨hγb, fun hf => hf z hγ⟩
  · intro z1 h1 z2 h2 he
    have e1 : c.col x z1 = some ((c.col x z1).get (hsome z1 h1)) := by simp
    have e2 : c.col x z2 = some ((c.col x z2).get (hsome z2 h2)) := by simp
    rw [he] at e1
    exact c.col_proper e1 e2
  · intro γ hγ
    rw [mem_sdiff, mem_missing] at hγ
    obtain ⟨hb, hx⟩ := hγ
    unfold PEC.IsFree at hx; push Not at hx
    obtain ⟨z, hz⟩ := hx
    have hzy : z ≠ y := by
      rintro rfl; rw [hcm.uncol] at hz; cases hz
    refine ⟨z, ?_, by simp [hz]⟩
    simp only [Sel, mem_filter, mem_erase, mem_neighborFinset]
    exact ⟨⟨hzy, c.col_adj hz⟩, γ, hb, hz⟩
end Caochen
end
/-
Caochen middle range, lower-middle regime: M1, K8 Case A, LM1-LM9, MID for k <= d <= e Delta / 2.

Part of the h25 clean-room Cao-Chen formalisation (bespoke code, Apache-2.0 compatible).
Concatenation order for a single-file build: Toolkit.lean, Tools.lean, MidLower.lean
(drop the import line and the set_option header of every file but the first).
-/
section
namespace Caochen
open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset Overfull
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem low_card_missing {e q : ℝ} (hq : q = (1 - e) * G.maxDegree)
    {c : PEC G (Fin G.maxDegree)} {a b t : V} (hcm : IsColMinus c a b) (ha : t ≠ a) (hb : t ≠ b)
    (ht : (G.degree t : ℝ) < q) : e * G.maxDegree < #(missing c t) := by
  have h := card_missing_of_ne hcm ha hb
  have h' : (#(missing c t) : ℝ) + G.degree t = G.maxDegree := by exact_mod_cast h
  rw [hq] at ht; linarith
theorem low_card_missing_left {e q : ℝ} (hq : q = (1 - e) * G.maxDegree)
    {c : PEC G (Fin G.maxDegree)} {a b : V} (hcm : IsColMinus c a b)
    (ht : (G.degree a : ℝ) < q) : e * G.maxDegree + 1 < #(missing c a) := by
  have h := card_missing_left hcm
  have h' : (#(missing c a) : ℝ) + G.degree a = G.maxDegree + 1 := by exact_mod_cast h
  rw [hq] at ht; linarith
theorem overlap_bound (hG : IsClassTwo G) {e q : ℝ} (he : 0 < e)
    (hq : q = (1 - e) * G.maxDegree) {c : PEC G (Fin G.maxDegree)} {x y : V}
    (hcm : IsColMinus c x y) (hx : (G.degree x : ℝ) < q) :
    #(bad c q y ∩ missing c x) + 2 ≤ ⌈1 / e⌉₊ := by
  classical
  set W := (lowNbrs G q y).filter fun t => ∃ γ, c.col y t = some γ ∧ c.IsFree x γ with hWdef
  have hsub : bad c q y ∩ missing c x ⊆
      univ.filter fun γ => ∃ t ∈ W, c.col y t = some γ := by
    intro γ hγ
    rw [mem_inter, bad, mem_union] at hγ
    obtain ⟨hb, hmx⟩ := hγ
    rw [mem_missing] at hmx
    rcases hb with hmy | hcol
    · exact (hole_disjoint hG hcm hmx (mem_missing.1 hmy)).elim
    · simp only [mem_filter, mem_univ, true_and] at hcol ⊢
      obtain ⟨t, ht, hct⟩ := hcol
      exact ⟨t, mem_filter.2 ⟨ht, γ, hct, hmx⟩, hct⟩
  have hcardW : #(bad c q y ∩ missing c x) ≤ #W := by
    refine (card_le_card hsub).trans ?_
    rw [card_edgeColours]; exact card_filter_le _ _
  have hxW : x ∉ W := by
    intro h
    obtain ⟨γ, hγ, -⟩ := (mem_filter.1 h).2
    rw [c.col_symm, hcm.uncol] at hγ; cases hγ
  have hstar := star_multifan_bound hG hcm.symm W hxW (fun t ht => (mem_filter.1 ht).2)
  have hlowt : ∀ t ∈ W, e * G.maxDegree < #(missing c t) := by
    intro t ht
    have ht' := mem_filter.1 ht
    have hadj := (mem_lowNbrs.1 ht'.1)
    refine low_card_missing hq hcm ?_ hadj.1.ne.symm hadj.2
    rintro rfl; exact hxW ht
  have hxm := low_card_missing_left hq hcm hx
  have hsum : (#W : ℝ) * (e * G.maxDegree) ≤ ∑ t ∈ W, (#(missing c t) : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun t ht => (hlowt t ht).le
  have hstar' : (#(missing c y) : ℝ) + #(missing c x) + ∑ t ∈ W, (#(missing c t) : ℝ) ≤
      G.maxDegree := by exact_mod_cast hstar
  have hΔ : (0 : ℝ) < G.maxDegree := by
    have : 0 < G.maxDegree := lt_of_lt_of_le (G.degree_pos_iff_exists_adj x |>.2 ⟨y, hcm.adj⟩)
      (G.degree_le_maxDegree x)
    exact_mod_cast this
  have hkey : ((#W : ℝ) + 1) * e < 1 := by
    have h1 : ((#W : ℝ) + 1) * (e * G.maxDegree) < G.maxDegree := by
      have : (0 : ℝ) ≤ #(missing c y) := Nat.cast_nonneg _
      nlinarith
    have h2 : ((#W : ℝ) + 1) * e * G.maxDegree < 1 * G.maxDegree := by linarith
    exact lt_of_mul_lt_mul_right h2 hΔ.le
  have hlt : (#W : ℝ) + 1 < 1 / e := by rw [lt_div_iff₀ he]; linarith
  have hceil : #W + 1 < ⌈1 / e⌉₊ := by
    rw [Nat.lt_ceil]; push_cast; exact hlt
  omega
theorem card_Sel_ge (hG : IsClassTwo G) {e q : ℝ} (he : 0 < e)
    (hq : q = (1 - e) * G.maxDegree) {c : PEC G (Fin G.maxDegree)} {x y : V}
    (hcm : IsColMinus c x y) (hx : (G.degree x : ℝ) < q) :
    cost G q y + 2 ≤ #(Sel c q x y) + ⌈1 / e⌉₊ := by
  have h1 := card_Sel_add hcm q
  have h2 := card_bad_right hcm q hx
  have h3 := overlap_bound hG he hq hcm hx
  omega
theorem fan_nbr_card_missing (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {x z w : V}
    (hcm : IsColMinus c x z) {α : Fin G.maxDegree} (hα : c.IsFree x α)
    (hw : c.col z w = some α) : #(missing c w) + 2 ≤ G.degree x := by
  have hwx : w ≠ x := by
    rintro rfl; rw [c.col_symm, hcm.uncol] at hw; cases hw
  have hstar := star_multifan_bound hG hcm.symm {w} (by simpa using hwx.symm)
    (by intro t ht; rw [mem_singleton] at ht; subst ht; exact ⟨α, hw, hα⟩)
  rw [sum_singleton] at hstar
  have h1 := card_missing_left hcm
  have h2 := card_missing_right hcm
  have h3 := G.degree_le_maxDegree z
  omega
theorem bad_disjoint_missing (hG : IsClassTwo G) {e q : ℝ} (hq : q = (1 - e) * G.maxDegree)
    {c : PEC G (Fin G.maxDegree)} {x z : V} (hcm : IsColMinus c x z)
    (hdx : (G.degree x : ℝ) ≤ e * G.maxDegree + 2) :
    Disjoint (bad c q z) (missing c x) := by
  rw [Finset.disjoint_left]
  intro γ hb hmx
  rw [mem_missing] at hmx
  rw [bad, mem_union] at hb
  rcases hb with hmz | hcol
  · exact hole_disjoint hG hcm hmx (mem_missing.1 hmz)
  · simp only [mem_filter, mem_univ, true_and] at hcol
    obtain ⟨t, ht, hct⟩ := hcol
    have hadj := mem_lowNbrs.1 ht
    have htx : t ≠ x := by rintro rfl; rw [c.col_symm, hcm.uncol] at hct; cases hct
    have h1 := fan_nbr_card_missing hG hcm hmx hct
    have h2 := low_card_missing hq hcm htx hadj.1.ne.symm hadj.2
    have h1' : (#(missing c t) : ℝ) + 2 ≤ G.degree x := by exact_mod_cast h1
    linarith
theorem card_Sel_eq (hG : IsClassTwo G) {e q : ℝ} (hq : q = (1 - e) * G.maxDegree)
    {c : PEC G (Fin G.maxDegree)} {x y : V} (hcm : IsColMinus c x y)
    (hx : (G.degree x : ℝ) < q) (hdx : (G.degree x : ℝ) ≤ e * G.maxDegree + 2) :
    #(Sel c q x y) = cost G q y := by
  have h1 := card_Sel_add hcm q
  have h2 := card_bad_right hcm q hx
  have h3 : bad c q y ∩ missing c x = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.1 (bad_disjoint_missing hG hq hcm hdx)
  rw [h3, card_empty] at h1
  omega
end Caochen
namespace Caochen
open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset Overfull
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem isFree_iff_of_col_eq {C : Type*} {c c' : PEC G C} {v : V}
    (h : ∀ u, c'.col v u = c.col v u) (δ : C) : c'.IsFree v δ ↔ c.IsFree v δ := by
  constructor
  · intro hv u hu; exact hv u (by rw [h u]; exact hu)
  · intro hv u hu; exact hv u (by rw [← h u]; exact hu)
theorem kempeSwap_col_ne_imp {C : Type*} [DecidableEq C] (c : PEC G C) (a b : C) (w u v : V)
    (h : (c.kempeSwap a b w).col u v ≠ c.col u v) : (c.kempeGraph a b).Reachable w u := by
  simp only [kempeSwap_col, kempeSwapFun] at h
  split_ifs at h with hr
  · exact hr.1
  · exact absurd rfl h
theorem normalise (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {x y w : V}
    (hcm : IsColMinus c x y) (hwx : w ≠ x) (hwy : w ≠ y) {γ η α' : Fin G.maxDegree}
    (hyw : c.col y w = some γ) (hη : c.IsFree y η) (hα'x : c.IsFree x α')
    (hα'w : c.IsFree w α') :
    ∃ c₂ : PEC G (Fin G.maxDegree), IsColMinus c₂ x y ∧ AgreeOff {α', η, γ} c c₂ ∧
      ¬ (c.kempeGraph α' η).Reachable w x ∧ ¬ (c.kempeGraph α' η).Reachable w y ∧
      (∀ u v, c₂.col u v ≠ c.col u v →
        (c.kempeGraph α' η).Reachable w u ∨ (u = y ∧ v = w) ∨ (u = w ∧ v = y)) ∧
      (∀ δ, c₂.IsFree x δ ↔ c.IsFree x δ) ∧ c₂.IsFree y γ ∧ c₂.col y w = some η ∧
      (∀ δ, δ ≠ γ → δ ≠ η → (c₂.IsFree y δ ↔ c.IsFree y δ)) := by
  have hxy : x ≠ y := hcm.adj.ne
  have hlink := hole_linked hG hcm hα'x hη
  have hnx : ¬ (c.kempeGraph α' η).Reachable w x := fun h =>
    not_three_linked c hxy hwx.symm hwy.symm (Or.inl hα'x) (Or.inr hη) (Or.inl hα'w) hlink
      (h.symm)
  have hny : ¬ (c.kempeGraph α' η).Reachable w y := fun h => hnx (h.trans hlink.symm)
  have hγα : γ ≠ α' := by rintro rfl; exact hα'w y (by rw [c.col_symm]; exact hyw)
  have hγη : γ ≠ η := by rintro rfl; exact hη w hyw
  set c₁ := c.kempeSwap α' η w with hc₁
  have hcm₁ : IsColMinus c₁ x y := kempeSwap_isColMinus hcm hnx
  have hw₁ : c₁.IsFree w η := by
    rw [hc₁, isFree_kempeSwap_of_reachable c α' η (Reachable.refl _), Equiv.swap_apply_right]
    exact hα'w
  have hy₁ : c₁.IsFree y η := by
    rw [hc₁, isFree_kempeSwap_of_not_reachable c α' η hny]; exact hη
  have hyw₁ : c₁.col y w = some γ := kempeSwap_col_of_ne c α' η w y w hyw hγα hγη
  have hadj : G.Adj y w := c.col_adj hyw
  set c₂ := c₁.setEdge η hadj hy₁ hw₁ with hc₂
  have hpair : ∀ u v, ¬ ((u = y ∧ v = w) ∨ (u = w ∧ v = y)) → c₂.col u v = c₁.col u v :=
    fun u v h => updFun_of_ne _ h
  have hc₂yw : c₂.col y w = some η := updFun_left _
  have hc₂wy : c₂.col w y = some η := updFun_right _
  have hdiff : ∀ u v, c₂.col u v ≠ c.col u v →
      (c.kempeGraph α' η).Reachable w u ∨ (u = y ∧ v = w) ∨ (u = w ∧ v = y) := by
    intro u v hne
    by_cases hp : (u = y ∧ v = w) ∨ (u = w ∧ v = y)
    · exact Or.inr hp
    · rw [hpair u v hp] at hne
      exact Or.inl (kempeSwap_col_ne_imp c α' η w u v hne)
  have hcm₂ : IsColMinus c₂ x y := by
    refine ⟨hcm.adj, ?_, ?_⟩
    · rw [hpair x y (by tauto)]; exact hcm₁.uncol
    · intro u v huv hne
      by_cases hp : (u = y ∧ v = w) ∨ (u = w ∧ v = y)
      · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hc₂yw]; exact Option.some_ne_none _
        · rw [hc₂wy]; exact Option.some_ne_none _
      · rw [hpair u v hp]; exact hcm₁.total u v huv hne
  have hagree₁ : AgreeOff {γ, η} c₁ c₂ := by
    refine AgreeOff.of_diff fun u v hne => ?_
    by_cases hp : (u = y ∧ v = w) ∨ (u = w ∧ v = y)
    · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hyw₁, hc₂yw]
        exact ⟨fun δ h => by cases h; simp, fun δ h => by cases h; simp⟩
      · rw [c₁.col_symm, hyw₁, hc₂wy]
        exact ⟨fun δ h => by cases h; simp, fun δ h => by cases h; simp⟩
    · exact absurd (hpair u v hp).symm hne
  have hagree : AgreeOff {α', η, γ} c c₂ :=
    ((agreeOff_kempeSwap c α' η w).mono (by intro t; simp; tauto)).trans
      (hagree₁.mono (by intro t; simp; tauto))
  have hx₂ : ∀ δ, c₂.IsFree x δ ↔ c.IsFree x δ := by
    apply isFree_iff_of_col_eq
    intro u
    by_contra hne
    rcases hdiff x u hne with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact hnx h
    · exact hxy h
    · exact hwx h.symm
  refine ⟨c₂, hcm₂, hagree, hnx, hny, hdiff, hx₂, ?_, hc₂yw, ?_⟩
  · exact isFree_setEdge_old c₁ η hadj hy₁ hw₁ hyw₁
  · intro δ hδγ hδη
    by_cases hδα : δ = α'
    · subst hδα
      constructor
      · intro h; exact absurd h (fun h' => hole_disjoint hG hcm₂ ((hx₂ δ).2 hα'x) h')
      · intro h; exact absurd h (fun h' => hole_disjoint hG hcm hα'x h')
    · exact (hagree.isFree_iff (by simp [hδα, hδη, hδγ]) y).symm
end Caochen
namespace Caochen
open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset Overfull
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem abundance {c : PEC G (Fin G.maxDegree)} {x y : V} (hcm : IsColMinus c x y) (v : V) :
    #(missing c v) + 1 ≤ #(missing c v ∩ missing c x) + G.degree x := by
  have h1 := card_sdiff_add_card_inter (missing c v) (missing c x)
  have h2 : #(missing c v \ missing c x) + #(missing c x) ≤ G.maxDegree := by
    rw [← card_union_of_disjoint (disjoint_sdiff_self_left)]
    exact (card_le_univ _).trans (by simp)
  have h3 := card_missing_left hcm
  omega
theorem two_le_common {e q : ℝ} (hq : q = (1 - e) * G.maxDegree) (hc2 : 2 ≤ e * G.maxDegree)
    {c : PEC G (Fin G.maxDegree)} {x y v : V} (hcm : IsColMinus c x y) (hvx : v ≠ x) (hvy : v ≠ y)
    (hv : (G.degree v : ℝ) < q) (hdx : (G.degree x : ℝ) ≤ e * G.maxDegree / 2) :
    2 ≤ #(missing c v ∩ missing c x) := by
  have h1 := abundance hcm v
  have h2 := low_card_missing hq hcm hvx hvy hv
  have h1' : (#(missing c v) : ℝ) + 1 ≤ #(missing c v ∩ missing c x) + G.degree x := by
    exact_mod_cast h1
  have : (1 : ℝ) < #(missing c v ∩ missing c x) := by linarith
  have : 1 < #(missing c v ∩ missing c x) := by exact_mod_cast this
  omega
theorem mem_Sel {k : ℕ} {c : PEC G (Fin k)} {q : ℝ} {x y z : V} :
    z ∈ Sel c q x y ↔ z ≠ y ∧ G.Adj x z ∧ ∃ γ ∈ bad c q y, c.col x z = some γ := by
  simp [Sel, and_assoc]
theorem to_typeF (hG : IsClassTwo G) {e q : ℝ} (hq : q = (1 - e) * G.maxDegree)
    (hc2 : 2 ≤ e * G.maxDegree) {c : PEC G (Fin G.maxDegree)} {x y z : V}
    (hcm : IsColMinus c x y) (hdx : (G.degree x : ℝ) ≤ e * G.maxDegree / 2)
    (hz : z ∈ Sel c q x y) {γ : Fin G.maxDegree} (hγ : c.col x z = some γ)
    (β₀ β₁ : Fin G.maxDegree) (hη₁ : ∃ η, c.IsFree y η ∧ η ≠ β₁) :
    ∃ c₂ : PEC G (Fin G.maxDegree), ∃ T : Finset (Fin G.maxDegree),
      IsColMinus c₂ x y ∧ AgreeOff T c c₂ ∧ (∀ δ, c₂.IsFree x δ ↔ c.IsFree x δ) ∧
      c₂.col x z = some γ ∧ c₂.IsFree y γ ∧ (c.IsFree x β₀ → β₀ ≠ γ → β₀ ∉ T) ∧
      (¬ c.IsFree x β₁ → β₁ ≠ γ → β₁ ∉ T) := by
  obtain ⟨hzy, hxz, γ', hγ'b, hγ'⟩ := mem_Sel.1 hz
  rw [hγ] at hγ'; cases hγ'
  rw [bad, mem_union] at hγ'b
  rcases hγ'b with hF | hL
  · exact ⟨c, ∅, hcm, AgreeOff.refl _ _, fun _ => Iff.rfl, hγ, mem_missing.1 hF,
      fun _ _ => Finset.notMem_empty _, fun _ _ => Finset.notMem_empty _⟩
  simp only [mem_filter, mem_univ, true_and] at hL
  obtain ⟨w, hw, hyw⟩ := hL
  have hwl := mem_lowNbrs.1 hw
  have hwy : w ≠ y := hwl.1.ne.symm
  have hwx : w ≠ x := by rintro rfl; rw [c.col_symm, hcm.uncol] at hyw; cases hyw
  obtain ⟨η, hη, hηβ₁⟩ := hη₁
  have h2 := two_le_common hq hc2 hcm hwx hwy hwl.2 hdx
  obtain ⟨α', hα'mem, hα'β⟩ : ∃ α' ∈ missing c w ∩ missing c x, α' ≠ β₀ := by
    by_contra hcon
    push Not at hcon
    have : missing c w ∩ missing c x ⊆ {β₀} := fun a ha => by
      rw [mem_singleton]; exact hcon a ha
    have := card_le_card this
    rw [card_singleton] at this
    omega
  rw [mem_inter, mem_missing, mem_missing] at hα'mem
  obtain ⟨c₂, hcm₂, hagree, hnx, hny, hdiff, hx₂, hyγ, -, -⟩ :=
    normalise hG hcm hwx hwy hyw hη hα'mem.2 hα'mem.1
  refine ⟨c₂, {α', η, γ}, hcm₂, hagree, hx₂, ?_, hyγ, ?_, ?_⟩
  · by_contra hne
    have hne' : c₂.col x z ≠ c.col x z := by rw [hγ]; exact hne
    rcases hdiff x z hne' with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact hnx h
    · exact hcm.adj.ne h
    · exact hwx h.symm
  · intro hβx hβγ
    simp only [mem_insert, mem_singleton, not_or]
    refine ⟨hα'β.symm, fun h => ?_, hβγ⟩
    subst h
    exact hole_disjoint hG hcm hβx hη
  · intro hβx hβγ
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun h => hβx (h ▸ hα'mem.2), hηβ₁.symm, hβγ⟩
theorem sel_not_free (hG : IsClassTwo G) {e q : ℝ} (hq : q = (1 - e) * G.maxDegree)
    (hc2 : 2 ≤ e * G.maxDegree) {c : PEC G (Fin G.maxDegree)} {x y z : V}
    (hcm : IsColMinus c x y) (hdx : (G.degree x : ℝ) ≤ e * G.maxDegree / 2)
    (hz : z ∈ Sel c q x y) {β : Fin G.maxDegree} (hβx : c.IsFree x β) (hβz : c.IsFree z β) :
    False := by
  obtain ⟨hzy, hxz, γ, -, hγ⟩ := mem_Sel.1 hz
  have hβγ : β ≠ γ := by
    rintro rfl; exact hβz x (by rw [c.col_symm]; exact hγ)
  obtain ⟨c₂, T, hcm₂, hagree, hx₂, hγ₂, hyγ, hT, -⟩ := to_typeF hG hq hc2 hcm hdx hz hγ β β
    (by obtain ⟨η, hη⟩ := hcm.exists_free_right
        exact ⟨η, hη, fun h => hole_disjoint hG hcm hβx (h ▸ hη)⟩)
  have hβT := hT hβx hβγ
  have hβz₂ : c₂.IsFree z β := (hagree.isFree_iff hβT z).1 hβz
  have hβx₂ : c₂.IsFree x β := (hx₂ β).2 hβx
  have hel := star_multifan_elem hG hcm₂ {z} (by simpa using hzy.symm)
    (by intro t ht; rw [mem_singleton] at ht; subst ht; exact ⟨γ, hγ₂, hyγ⟩)
  exact hel x (by simp) z (by simp) hxz.ne β hβx₂ hβz₂
theorem sel_low_edge (hG : IsClassTwo G) {e q : ℝ} (hq : q = (1 - e) * G.maxDegree)
    (hc2 : 2 ≤ e * G.maxDegree) {c : PEC G (Fin G.maxDegree)} {x y z t : V}
    (hcm : IsColMinus c x y) (hx : (G.degree x : ℝ) < q)
    (hdx : (G.degree x : ℝ) ≤ e * G.maxDegree / 2)
    (hz : z ∈ Sel c q x y) {β : Fin G.maxDegree} (hβx : c.IsFree x β)
    (hzt : c.col z t = some β) (ht : (G.degree t : ℝ) < q) (hty : t ≠ y) : False := by
  obtain ⟨hzy, hxz, γ, -, hγ⟩ := mem_Sel.1 hz
  have htx : t ≠ x := by
    rintro rfl; exact hβx z (by rw [c.col_symm]; exact hzt)
  have hβγ : β ≠ γ := by
    rintro rfl
    exact htx (c.col_proper hzt (by rw [c.col_symm]; exact hγ))
  obtain ⟨c₂, T, hcm₂, hagree, hx₂, hγ₂, hyγ, hT, -⟩ := to_typeF hG hq hc2 hcm hdx hz hγ β β
    (by obtain ⟨η, hη⟩ := hcm.exists_free_right
        exact ⟨η, hη, fun h => hole_disjoint hG hcm hβx (h ▸ hη)⟩)
  have hβT := hT hβx hβγ
  have hzt₂ : c₂.col z t = some β := (hagree z t β hβT).1 hzt
  have hβx₂ : c₂.IsFree x β := (hx₂ β).2 hβx
  have hK : IsK4 c₂ y x z t γ β :=
    ⟨hcm₂.symm, hγ₂, hzt₂, hyγ, Or.inr hβx₂, hzy.symm, hty.symm, htx.symm⟩
  have hdeg : G.degree x < G.maxDegree := by
    have hΔ : (0 : ℝ) ≤ G.maxDegree := Nat.cast_nonneg _
    have he : 0 ≤ e := by
      by_contra h; push Not at h; nlinarith
    have : (G.degree x : ℝ) < G.maxDegree := by rw [hq] at hx; nlinarith
    exact_mod_cast this
  have hel := hK.elementary hG (Or.inl hdeg)
  have hsum := sum_card_missing_le c₂ {x, t} (by
    intro u hu v hv huv γ' h1 h2
    exact hel u (by simp at hu ⊢; tauto) v (by simp at hv ⊢; tauto) huv γ' h1 h2)
  rw [sum_pair htx.symm] at hsum
  have h1 := card_missing_left hcm₂
  have h2 := low_card_missing hq hcm₂ htx hty ht
  have hsum' : (#(missing c₂ x) : ℝ) + #(missing c₂ t) ≤ G.maxDegree := by exact_mod_cast hsum
  have h1' : (#(missing c₂ x) : ℝ) + G.degree x = G.maxDegree + 1 := by exact_mod_cast h1
  linarith
end Caochen
namespace Caochen
open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset Overfull
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem AgreeOff.mem_bad_iff {k : ℕ} {T : Finset (Fin k)} {c c' : PEC G (Fin k)}
    (h : AgreeOff T c c') (q : ℝ) (y : V) {γ : Fin k} (hγ : γ ∉ T) :
    γ ∈ bad c q y ↔ γ ∈ bad c' q y := by
  simp only [bad, mem_union, mem_missing, mem_filter, mem_univ, true_and,
    h.isFree_iff hγ y, h y _ γ hγ]
theorem claimP (hG : IsClassTwo G) {e q : ℝ} (hq : q = (1 - e) * G.maxDegree)
    (hc2 : 2 ≤ e * G.maxDegree) {c : PEC G (Fin G.maxDegree)} {x y z t : V}
    (hcm : IsColMinus c x y) (hx : (G.degree x : ℝ) < q)
    (hdx : (G.degree x : ℝ) ≤ e * G.maxDegree / 2)
    (hz : z ∈ Sel c q x y) {γ β α : Fin G.maxDegree} (hγ : c.col x z = some γ) (hβγ : β ≠ γ)
    (hβx : ¬ c.IsFree x β) (hzt : c.col z t = some β) (ht : (G.degree t : ℝ) < q)
    (hty : t ≠ y) (hαx : c.IsFree x α) (hαt : c.IsFree t α) :
    (c.kempeGraph α β).Reachable x t := by
  by_contra hnr
  have hnr' : ¬ (c.kempeGraph α β).Reachable t x := fun h => hnr h.symm
  have hαβ : α ≠ β := by rintro rfl; exact hβx hαx
  have hαγ : α ≠ γ := by rintro rfl; exact hαx z hγ
  set c' := c.kempeSwap α β t with hc'
  have hcm' : IsColMinus c' x y := kempeSwap_isColMinus hcm hnr'
  have hxcol : ∀ u, c'.col x u = c.col x u := by
    intro u; by_contra hne; exact hnr' (kempeSwap_col_ne_imp c α β t x u hne)
  have hαx' : c'.IsFree x α := (isFree_iff_of_col_eq hxcol α).2 hαx
  have hγ' : c'.col x z = some γ := by rw [hxcol]; exact hγ
  have hT : γ ∉ ({α, β} : Finset (Fin G.maxDegree)) := by
    simp only [mem_insert, mem_singleton, not_or]; exact ⟨hαγ.symm, hβγ.symm⟩
  have hz' : z ∈ Sel c' q x y := by
    obtain ⟨hzy, hxz, γ', hγ'b, hγ''⟩ := mem_Sel.1 hz
    rw [hγ] at hγ''; cases hγ''
    exact mem_Sel.2 ⟨hzy, hxz, γ, ((agreeOff_kempeSwap c α β t).mem_bad_iff q y hT).1 hγ'b, hγ'⟩
  have hzt' : c'.col z t = some α := by
    rw [c'.col_symm, hc', kempeSwap_col, kempeSwapFun_of_reachable c α β (Reachable.refl t),
      c.col_symm, hzt]
    simp
  exact sel_low_edge hG hq hc2 hcm' hx hdx hz' hαx' hzt' ht hty
end Caochen
namespace Caochen
open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset Overfull
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem fan2_linked (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {x y z : V}
    (hcm : IsColMinus c x y) (hzy : z ≠ y) {γ : Fin G.maxDegree} (hγ : c.col x z = some γ)
    (hyγ : c.IsFree y γ) {α β : Fin G.maxDegree} (hα : c.IsFree x α) (hβ : c.IsFree z β) :
    (c.kempeGraph α β).Reachable x z := by
  let f : ℕ → V := fun i => if i = 0 then y else z
  have hF : IsMultifan c x 2 f := by
    refine ⟨by norm_num, hcm.uncol, ?_, ?_, ?_⟩
    · intro i hi
      by_cases h0 : i = 0
      · simp [f, h0]; exact hcm.adj
      · simp [f, h0]; exact c.col_adj hγ
    · intro i hi j hj hij
      by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0 <;> simp [f, hi0, hj0] at hij <;> try omega
      · exact absurd hij.symm hzy
      · exact absurd hij hzy
    · intro i hi0 hi
      refine ⟨0, hi0, γ, ?_, ?_⟩
      · simp [f, show i ≠ 0 by omega]; exact hγ
      · simpa [f] using hyγ
  have := (multifan_elementary hG 2 c x f hcm hF).2.2 1 (by norm_num) α β hα (by simpa [f] using hβ)
  simpa [f] using this
theorem claimM (hG : IsClassTwo G) {e q : ℝ} (hq : q = (1 - e) * G.maxDegree)
    (hc2 : 2 ≤ e * G.maxDegree) {c : PEC G (Fin G.maxDegree)} {x y z : V}
    (hcm : IsColMinus c x y) (hdx : (G.degree x : ℝ) ≤ e * G.maxDegree / 2)
    (hz : z ∈ Sel c q x y) {γ β α : Fin G.maxDegree} (hγ : c.col x z = some γ) (hβγ : β ≠ γ)
    (hβx : ¬ c.IsFree x β) (hβz : c.IsFree z β) (hη : ∃ η, c.IsFree y η ∧ η ≠ β)
    (hαx : c.IsFree x α) : (c.kempeGraph α β).Reachable x z := by
  have hzy : z ≠ y := (mem_Sel.1 hz).1
  have hαγ : α ≠ γ := by rintro rfl; exact hαx z hγ
  obtain ⟨c₂, T, hcm₂, hagree, hx₂, hγ₂, hyγ, hTα, hTβ⟩ :=
    to_typeF hG hq hc2 hcm hdx hz hγ α β hη
  have hαT := hTα hαx hαγ
  have hβT := hTβ hβx hβγ
  have hlink := fan2_linked hG hcm₂ hzy hγ₂ hyγ ((hx₂ α).2 hαx) ((hagree.isFree_iff hβT z).1 hβz)
  rwa [← hagree.kempeGraph_eq hαT hβT] at hlink
end Caochen
namespace Caochen
open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset Overfull
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem multiplicity (hG : IsClassTwo G) {e q : ℝ} (he : 0 < e)
    (hq : q = (1 - e) * G.maxDegree) (hc2 : 2 ≤ e * G.maxDegree)
    {c : PEC G (Fin G.maxDegree)} {x y : V} (hcm : IsColMinus c x y) (hx : (G.degree x : ℝ) < q)
    (hdx : (G.degree x : ℝ) ≤ e * G.maxDegree / 2) {β : Fin G.maxDegree}
    (hβx : ¬ c.IsFree x β) (hη : ∃ η, c.IsFree y η ∧ η ≠ β) :
    #((Sel c q x y).filter fun z => c.col x z ≠ some β ∧ β ∈ bad c q z) ≤ 1 + ⌈2 / e⌉₊ := by
  classical
  set R := (Sel c q x y).filter fun z => c.col x z ≠ some β ∧ β ∈ bad c q z with hR
  have hRmem : ∀ z ∈ R, z ∈ Sel c q x y ∧ c.col x z ≠ some β ∧ β ∈ bad c q z := fun z hz =>
    mem_filter.1 hz |> fun h => ⟨h.1, h.2⟩
  have hγ : ∀ z ∈ R, ∃ γ, c.col x z = some γ ∧ β ≠ γ := by
    intro z hz
    obtain ⟨hs, hne, -⟩ := hRmem z hz
    obtain ⟨-, -, γ, -, hγ⟩ := mem_Sel.1 hs
    exact ⟨γ, hγ, fun h => hne (h ▸ hγ)⟩
  obtain ⟨α, hα⟩ := hcm.exists_free_left
  set R1 := R.filter fun z => c.IsFree z β
  set R2 := R.filter fun z => c.col z y = some β
  set R3 := R.filter fun z => ∃ t, t ≠ y ∧ (G.degree t : ℝ) < q ∧ c.col z t = some β
  have hsplit : R ⊆ R1 ∪ R2 ∪ R3 := by
    intro z hz
    obtain ⟨-, -, hb⟩ := hRmem z hz
    rw [bad, mem_union] at hb
    simp only [mem_union, R1, R2, R3, mem_filter]
    rcases hb with hm | hl
    · exact Or.inl (Or.inl ⟨hz, mem_missing.1 hm⟩)
    · simp only [mem_filter, mem_univ, true_and] at hl
      obtain ⟨t, ht, hzt⟩ := hl
      by_cases hty : t = y
      · subst hty; exact Or.inl (Or.inr ⟨hz, hzt⟩)
      · exact Or.inr ⟨hz, t, hty, (mem_lowNbrs.1 ht).2, hzt⟩
  have h1 : #R1 ≤ 1 := by
    refine Finset.card_le_one.2 fun z hz z' hz' => ?_
    by_contra hne
    simp only [R1, mem_filter] at hz hz'
    obtain ⟨γ, hγz, hβγ⟩ := hγ z hz.1
    obtain ⟨γ', hγz', hβγ'⟩ := hγ z' hz'.1
    have l1 := claimM hG hq hc2 hcm hdx (hRmem z hz.1).1 hγz hβγ hβx hz.2 hη hα
    have l2 := claimM hG hq hc2 hcm hdx (hRmem z' hz'.1).1 hγz' hβγ' hβx hz'.2 hη hα
    have hxz : x ≠ z := (c.col_adj hγz).ne
    have hxz' : x ≠ z' := (c.col_adj hγz').ne
    exact not_three_linked c hxz hxz' hne (Or.inl hα) (Or.inr hz.2) (Or.inr hz'.2) l1 l2
  have h2 : #R2 ≤ 1 := by
    refine Finset.card_le_one.2 fun z hz z' hz' => ?_
    simp only [R2, mem_filter] at hz hz'
    have a1 : c.col y z = some β := by rw [c.col_symm]; exact hz.2
    have a2 : c.col y z' = some β := by rw [c.col_symm]; exact hz'.2
    exact c.col_proper a1 a2
  have h3 : #R3 + 1 ≤ ⌈2 / e⌉₊ := by
    have hex : ∀ z ∈ R3, ∃ t, t ≠ y ∧ (G.degree t : ℝ) < q ∧ c.col z t = some β :=
      fun z hz => (mem_filter.1 hz).2
    choose! g hg using hex
    have hR3R : ∀ z ∈ R3, z ∈ R := fun z hz => (mem_filter.1 hz).1
    have hgx : ∀ z ∈ R3, g z ≠ x := by
      intro z hz h
      obtain ⟨γ, hγz, hβγ⟩ := hγ z (hR3R z hz)
      have := (hg z hz).2.2
      rw [h, c.col_symm, hγz] at this
      exact hβγ (Option.some_injective _ this).symm
    have hginj : ∀ z ∈ R3, ∀ z' ∈ R3, g z = g z' → z = z' := by
      intro z hz z' hz' he
      have a1 : c.col (g z) z = some β := by rw [c.col_symm]; exact (hg z hz).2.2
      have a2 : c.col (g z) z' = some β := by rw [c.col_symm, he]; exact (hg z' hz').2.2
      exact c.col_proper a1 a2
    have hdisj : (R3 : Set V).PairwiseDisjoint (fun z => missing c (g z) ∩ missing c x) := by
      intro z hz z' hz' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro δ h h'
      rw [mem_inter, mem_missing, mem_missing] at h h'
      have hzR := hR3R z hz
      have hzR' := hR3R z' hz'
      obtain ⟨γ, hγz, hβγ⟩ := hγ z hzR
      obtain ⟨γ', hγz', hβγ'⟩ := hγ z' hzR'
      have l1 := claimP hG hq hc2 hcm hx hdx (hRmem z hzR).1 hγz hβγ hβx (hg z hz).2.2
        (hg z hz).2.1 (hg z hz).1 h.2 h.1
      have l2 := claimP hG hq hc2 hcm hx hdx (hRmem z' hzR').1 hγz' hβγ' hβx (hg z' hz').2.2
        (hg z' hz').2.1 (hg z' hz').1 h'.2 h'.1
      exact not_three_linked c (hgx z hz).symm (hgx z' hz').symm
        (fun he => hne (hginj z hz z' hz' he)) (Or.inl h.2) (Or.inl h.1) (Or.inl h'.1) l1 l2
    have hsum : ∑ z ∈ R3, #(missing c (g z) ∩ missing c x) ≤ G.maxDegree := by
      rw [← card_biUnion hdisj]
      exact (card_le_univ _).trans (by simp)
    have hlarge : ∀ z ∈ R3, e * G.maxDegree / 2 < #(missing c (g z) ∩ missing c x) := by
      intro z hz
      have ha := abundance hcm (g z)
      have hl := low_card_missing hq hcm (hgx z hz) (hg z hz).1 (hg z hz).2.1
      have ha' : (#(missing c (g z)) : ℝ) + 1 ≤ #(missing c (g z) ∩ missing c x) + G.degree x := by
        exact_mod_cast ha
      linarith
    have hΔ : (0 : ℝ) < G.maxDegree := by
      by_contra h; push Not at h; nlinarith
    have hlt : (#R3 : ℝ) < 2 / e := by
      rcases R3.eq_empty_or_nonempty with h0 | ⟨z0, hz0⟩
      · rw [h0, card_empty, Nat.cast_zero]; positivity
      have hs' : ((#R3 : ℝ)) * (e * G.maxDegree / 2) <
          ∑ z ∈ R3, (#(missing c (g z) ∩ missing c x) : ℝ) := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_lt_sum_of_nonempty ⟨z0, hz0⟩ hlarge
      have hs'' : (∑ z ∈ R3, (#(missing c (g z) ∩ missing c x) : ℝ)) ≤ G.maxDegree := by
        exact_mod_cast hsum
      rw [lt_div_iff₀ he]
      nlinarith
    have := Nat.lt_ceil.2 hlt
    omega
  calc #R ≤ #(R1 ∪ R2 ∪ R3) := card_le_card hsplit
    _ ≤ #R1 + #R2 + #R3 := (card_union_le _ _).trans (by
        have := card_union_le R1 R2; omega)
    _ ≤ 1 + ⌈2 / e⌉₊ := by omega
end Caochen
namespace Caochen
open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset Overfull
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem cost_row_le (hG : IsClassTwo G) {e q : ℝ} (hq : q = (1 - e) * G.maxDegree)
    (hc2 : 2 ≤ e * G.maxDegree) {c : PEC G (Fin G.maxDegree)} {x y z : V}
    (hcm : IsColMinus c x y) (hx : (G.degree x : ℝ) < q)
    (hdx : (G.degree x : ℝ) ≤ e * G.maxDegree / 2) (hz : z ∈ Sel c q x y) :
    cost G q z ≤ 2 + #((missing c x)ᶜ.filter fun β => c.col x z ≠ some β ∧ β ∈ bad c q z) := by
  obtain ⟨hzy, hxz, γ, -, hγ⟩ := mem_Sel.1 hz
  rw [← card_bad_of_ne hcm q hxz.ne.symm hzy]
  have hsub : bad c q z ⊆ {γ} ∪ (c.col z y).toFinset ∪
      (missing c x)ᶜ.filter fun β => c.col x z ≠ some β ∧ β ∈ bad c q z := by
    intro β hβ
    simp only [mem_union, mem_singleton, Option.mem_toFinset, Option.mem_def, mem_filter,
      mem_compl, mem_missing]
    by_cases hβγ : β = γ
    · exact Or.inl (Or.inl hβγ)
    by_cases hβx : c.IsFree x β
    · left; right
      have hb := hβ
      rw [bad, mem_union] at hb
      rcases hb with hm | hl
      · exact (sel_not_free hG hq hc2 hcm hdx hz hβx (mem_missing.1 hm)).elim
      · simp only [mem_filter, mem_univ, true_and] at hl
        obtain ⟨t, ht, hzt⟩ := hl
        by_cases hty : t = y
        · subst hty; exact hzt
        · exact (sel_low_edge hG hq hc2 hcm hx hdx hz hβx hzt (mem_lowNbrs.1 ht).2 hty).elim
    · right
      exact ⟨hβx, fun h => hβγ (by rw [hγ] at h; exact (Option.some_injective _ h).symm), hβ⟩
  refine (card_le_card hsub).trans ?_
  refine (card_union_le _ _).trans ?_
  have h1 := card_union_le ({γ} : Finset (Fin G.maxDegree)) (c.col z y).toFinset
  have h2 : #(c.col z y).toFinset ≤ 1 := by
    rcases c.col z y with _ | δ <;> simp
  rw [card_singleton] at h1
  omega
theorem sum_cost_Sel_le (hG : IsClassTwo G) {e q : ℝ} (he : 0 < e)
    (hq : q = (1 - e) * G.maxDegree) (hc2 : 2 ≤ e * G.maxDegree)
    {c : PEC G (Fin G.maxDegree)} {x y : V} (hcm : IsColMinus c x y) (hx : (G.degree x : ℝ) < q)
    (hdx : (G.degree x : ℝ) ≤ e * G.maxDegree / 2) :
    ∑ z ∈ Sel c q x y, cost G q z ≤
      3 * #(Sel c q x y) + (1 + ⌈2 / e⌉₊) * (G.degree x - 1) := by
  classical
  set S := Sel c q x y
  set P := (missing c x)ᶜ
  set h := 1 + ⌈2 / e⌉₊
  let rel : V → Fin G.maxDegree → Prop := fun z β => c.col x z ≠ some β ∧ β ∈ bad c q z
  have hrow : ∀ z ∈ S, cost G q z ≤ 2 + #(P.filter fun β => rel z β) :=
    fun z hz => cost_row_le hG hq hc2 hcm hx hdx hz
  have hdc : ∑ z ∈ S, #(P.filter fun β => rel z β) = ∑ β ∈ P, #(S.filter fun z => rel z β) := by
    simp only [card_filter]
    exact sum_comm
  set E := P.filter fun β => ¬ ∃ η, c.IsFree y η ∧ η ≠ β
  have hE : #E ≤ 1 := by
    refine Finset.card_le_one.2 fun β hβ β' hβ' => ?_
    simp only [E, mem_filter, not_exists, not_and, not_not] at hβ hβ'
    obtain ⟨η, hη⟩ := hcm.exists_free_right
    exact (hβ.2 η hη).symm.trans (hβ'.2 η hη)
  have hcol : ∀ β ∈ P, #(S.filter fun z => rel z β) ≤ h + (if β ∈ E then #S else 0) := by
    intro β hβ
    by_cases hbE : β ∈ E
    · rw [if_pos hbE]; have := card_filter_le S (fun z => rel z β); omega
    · rw [if_neg hbE]
      have hη : ∃ η, c.IsFree y η ∧ η ≠ β := by
        by_contra hn; exact hbE (mem_filter.2 ⟨hβ, hn⟩)
      have hβx : ¬ c.IsFree x β := by
        intro hf; exact (mem_compl.1 hβ) (mem_missing.2 hf)
      have := multiplicity hG he hq hc2 hcm hx hdx hβx hη
      omega
  have hsumcol : ∑ β ∈ P, #(S.filter fun z => rel z β) ≤ #P * h + #S := by
    calc ∑ β ∈ P, #(S.filter fun z => rel z β)
        ≤ ∑ β ∈ P, (h + if β ∈ E then #S else 0) := sum_le_sum hcol
      _ = #P * h + ∑ β ∈ P, (if β ∈ E then #S else 0) := by
          rw [sum_add_distrib, sum_const, smul_eq_mul]
      _ ≤ #P * h + #S := by
          have : ∑ β ∈ P, (if β ∈ E then #S else 0) = #E * #S := by
            rw [← sum_filter, sum_const, smul_eq_mul]
            congr 1; congr 1; ext b; simp only [mem_filter, E]; tauto
          rw [this]
          have : #E * #S ≤ 1 * #S := Nat.mul_le_mul_right _ hE
          omega
  have hP : #P = G.degree x - 1 := by
    have h1 := card_missing_left hcm
    simp only [P, card_compl, Fintype.card_fin]
    omega
  calc ∑ z ∈ S, cost G q z ≤ ∑ z ∈ S, (2 + #(P.filter fun β => rel z β)) := sum_le_sum hrow
    _ = 2 * #S + ∑ β ∈ P, #(S.filter fun z => rel z β) := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, hdc]; ring
    _ ≤ 3 * #S + h * (G.degree x - 1) := by rw [hP] at hsumcol; nlinarith
theorem lm9_arith {e s d h : ℝ} (he : 0 < e) (hh : 0 ≤ h) (hd : 0 ≤ d) (hs : e * d ≤ s)
    (hk : 3 * e + h ≤ e ^ 3 * d) : 3 * s + h * d ≤ e * s ^ 2 := by
  have hed : 0 ≤ e * d := mul_nonneg he.le hd
  have h3 : 3 ≤ e * (e * d) := by
    have : 3 * e ≤ e ^ 3 * d := by linarith
    have h' : e * 3 ≤ e * (e * (e * d)) := by nlinarith
    have := le_of_mul_le_mul_left h' he
    linarith
  have hes : 3 ≤ e * s := le_trans h3 (mul_le_mul_of_nonneg_left hs he.le)
  have step1 : e * d * (e * (e * d) - 3) ≤ s * (e * s - 3) := by
    have := mul_le_mul hs (by nlinarith : e * (e * d) - 3 ≤ e * s - 3) (by linarith) (by linarith)
    linarith
  have step2 : h * d ≤ e * d * (e * (e * d) - 3) := by nlinarith
  nlinarith
end Caochen
end
/-
Caochen middle range, upper-middle regime: K9, UM1-UM6 (MID for e Delta / 2 < d < q).

Part of the h25 clean-room Cao-Chen formalisation (bespoke code, Apache-2.0 compatible).
Concatenation order for a single-file build: Toolkit.lean, Tools.lean, MidLower.lean,
MidUpper.lean (drop the import line and the set_option header of every file but the first).
-/
section
namespace Caochen
open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset Overfull
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem AgreeOff.permCol {k : ℕ} {T : Finset (Fin k)} {c c' : PEC G (Fin k)} (h : AgreeOff T c c')
    {a b : Fin k} (ha : a ∉ T) (hb : b ∉ T) :
    AgreeOff T (permCol c (Equiv.swap a b)) (permCol c' (Equiv.swap a b)) := by
  intro u v γ hγ
  have hγ' : Equiv.swap a b γ ∉ T := by
    intro hT
    by_cases hga : γ = a
    · subst hga; rw [Equiv.swap_apply_left] at hT; exact hb hT
    by_cases hgb : γ = b
    · subst hgb; rw [Equiv.swap_apply_right] at hT; exact ha hT
    rw [Equiv.swap_apply_of_ne_of_ne hga hgb] at hT; exact hγ hT
  have key := h u v _ hγ'
  rw [permCol_col, permCol_col]
  have e1 : ∀ o : Option (Fin k), o.map (Equiv.swap a b) = some γ ↔ o = some (Equiv.swap a b γ) := by
    intro o; cases o <;> simp [Equiv.swap_apply_eq_iff]
  rw [e1, e1]; exact key
theorem AgreeOff.kempeSwapCompl {k : ℕ} {T : Finset (Fin k)} {c c' : PEC G (Fin k)}
    (h : AgreeOff T c c') {a b : Fin k} (ha : a ∉ T) (hb : b ∉ T) (w : V) :
    AgreeOff T (kempeSwapCompl c a b w) (kempeSwapCompl c' a b w) :=
  (h.permCol ha hb).kempeSwap ha hb w
def GoodRow {k : ℕ} (c : PEC G (Fin k)) (T : Finset (Fin k)) (x z : V) : Prop :=
  ∃ ψ : PEC G (Fin k), IsColMinus ψ x z ∧ AgreeOff T c ψ
theorem GoodRow.col_mem {k : ℕ} {c : PEC G (Fin k)} {T : Finset (Fin k)} {x z : V}
    (h : GoodRow c T x z) {γ : Fin k} (hγ : c.col x z = some γ) : γ ∈ T := by
  obtain ⟨ψ, h1, h2⟩ := h
  by_contra hT
  have := (h2 x z γ hT).1 hγ
  rw [h1.uncol] at this; cases this
theorem um1_typeF {k : ℕ} {c : PEC G (Fin k)} {x y z : V} (hcm : IsColMinus c x y) (hzy : z ≠ y)
    {γ : Fin k} (hxz : c.col x z = some γ) (hy : c.IsFree y γ) : GoodRow c {γ} x z := by
  obtain ⟨ψ, hψ, -, hag, -⟩ := hole_shift hcm hxz hy hzy.symm
  exact ⟨ψ, hψ, hag⟩
theorem um1_typeL {k : ℕ} {c : PEC G (Fin k)} {x y z w : V} (hcm : IsColMinus c x y)
    (hzy : z ≠ y) (hwx : w ≠ x) {γ θ η : Fin k} (hxz : c.col x z = some γ)
    (hyw : c.col y w = some γ) (hη : c.IsFree y η) (hθ : c.IsFree w θ)
    (hny : ¬ (c.kempeGraph θ η).Reachable w y) : GoodRow c {θ, η, γ} x z := by
  have hxy : x ≠ y := hcm.adj.ne
  have hwy : w ≠ y := (c.col_adj hyw).ne.symm
  have hγθ : γ ≠ θ := by rintro rfl; exact hθ y (by rw [c.col_symm]; exact hyw)
  have hγη : γ ≠ η := by rintro rfl; exact hη w hyw
  set c₁ := c.kempeSwap θ η w with hc₁
  have hcm₁ : IsColMinus c₁ x y := hcm.kempeSwap θ η w
  have hw₁ : c₁.IsFree w η := by
    rw [hc₁, isFree_kempeSwap_of_reachable c θ η (Reachable.refl _), Equiv.swap_apply_right]
    exact hθ
  have hy₁ : c₁.IsFree y η := by
    rw [hc₁, isFree_kempeSwap_of_not_reachable c θ η hny]; exact hη
  have hyw₁ : c₁.col y w = some γ := kempeSwap_col_of_ne c θ η w y w hyw hγθ hγη
  have hxz₁ : c₁.col x z = some γ := kempeSwap_col_of_ne c θ η w x z hxz hγθ hγη
  have hadj : G.Adj y w := c.col_adj hyw
  set c₂ := c₁.setEdge η hadj hy₁ hw₁ with hc₂
  have hpair : ∀ u v, ¬ ((u = y ∧ v = w) ∨ (u = w ∧ v = y)) → c₂.col u v = c₁.col u v :=
    fun u v h => updFun_of_ne _ h
  have hc₂yw : c₂.col y w = some η := updFun_left _
  have hc₂wy : c₂.col w y = some η := updFun_right _
  have hcm₂ : IsColMinus c₂ x y := by
    refine ⟨hcm.adj, ?_, ?_⟩
    · rw [hpair x y (by tauto)]; exact hcm₁.uncol
    · intro u v huv hne
      by_cases hp : (u = y ∧ v = w) ∨ (u = w ∧ v = y)
      · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hc₂yw]; exact Option.some_ne_none _
        · rw [hc₂wy]; exact Option.some_ne_none _
      · rw [hpair u v hp]; exact hcm₁.total u v huv hne
  have hagree₁ : AgreeOff {γ, η} c₁ c₂ := by
    refine AgreeOff.of_diff fun u v hne => ?_
    by_cases hp : (u = y ∧ v = w) ∨ (u = w ∧ v = y)
    · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hyw₁, hc₂yw]
        exact ⟨fun δ h => by cases h; simp, fun δ h => by cases h; simp⟩
      · rw [c₁.col_symm, hyw₁, hc₂wy]
        exact ⟨fun δ h => by cases h; simp, fun δ h => by cases h; simp⟩
    · exact absurd (hpair u v hp).symm hne
  have hxz₂ : c₂.col x z = some γ := by rw [hpair x z (by tauto)]; exact hxz₁
  have hy₂ : c₂.IsFree y γ := isFree_setEdge_old c₁ η hadj hy₁ hw₁ hyw₁
  obtain ⟨ψ, hψ, -, hag, -⟩ := hole_shift hcm₂ hxz₂ hy₂ hzy.symm
  refine ⟨ψ, hψ, ?_⟩
  exact (((agreeOff_kempeSwap c θ η w).mono (by intro t; simp; tauto)).trans
    (hagree₁.mono (by intro t; simp; tauto))).trans (hag.mono (by intro t; simp; tauto))
noncomputable def stuck {k : ℕ} (c : PEC G (Fin k)) (q : ℝ) (x y : V) (η : Fin k) : Finset V :=
  by classical exact (lowNbrs G q y).filter fun w =>
    w ≠ x ∧ ∀ θ, c.IsFree w θ → (c.kempeGraph θ η).Reachable w y
noncomputable def SelStar {k : ℕ} (c : PEC G (Fin k)) (q : ℝ) (x y : V) : Finset V :=
  by classical exact (Sel c q x y).filter fun z => ∃ T : Finset (Fin k), #T ≤ 3 ∧ GoodRow c T x z
theorem mem_SelStar {k : ℕ} {c : PEC G (Fin k)} {q : ℝ} {x y z : V} :
    z ∈ SelStar c q x y ↔ z ∈ Sel c q x y ∧ ∃ T : Finset (Fin k), #T ≤ 3 ∧ GoodRow c T x z := by
  classical
  unfold SelStar; rw [mem_filter]
theorem card_stuck_lt (hG : IsClassTwo G) {e q : ℝ} (he : 0 < e)
    (hq : q = (1 - e) * G.maxDegree) {c : PEC G (Fin G.maxDegree)} {x y : V}
    (hcm : IsColMinus c x y) {η : Fin G.maxDegree} (hη : c.IsFree y η) :
    #(stuck c q x y η) < ⌈1 / e⌉₊ := by
  classical
  set S := stuck c q x y η
  have hmem : ∀ w ∈ S, w ∈ lowNbrs G q y ∧ w ≠ x ∧
      ∀ θ, c.IsFree w θ → (c.kempeGraph θ η).Reachable w y := by
    intro w hw; simp only [S, stuck, mem_filter] at hw; exact ⟨hw.1, hw.2⟩
  have hdisj : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ γ, c.IsFree u γ → ¬ c.IsFree v γ := by
    intro u hu v hv huv θ h1 h2
    obtain ⟨hu1, -, hu3⟩ := hmem u hu
    obtain ⟨hv1, -, hv3⟩ := hmem v hv
    have hyu : y ≠ u := (mem_lowNbrs.1 hu1).1.ne
    have hyv : y ≠ v := (mem_lowNbrs.1 hv1).1.ne
    exact not_three_linked c hyu hyv huv (Or.inr hη) (Or.inl h1) (Or.inl h2)
      (hu3 θ h1).symm (hv3 θ h2).symm
  have hsum := sum_card_missing_le c S hdisj
  have hlow : ∀ w ∈ S, e * G.maxDegree < #(missing c w) := by
    intro w hw
    obtain ⟨h1, h2, -⟩ := hmem w hw
    exact low_card_missing hq hcm h2 (mem_lowNbrs.1 h1).1.ne.symm (mem_lowNbrs.1 h1).2
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, card_empty]; exact Nat.ceil_pos.2 (by positivity)
  have hlt : (#S : ℝ) * (e * G.maxDegree) < G.maxDegree := by
    have h1 : (#S : ℝ) * (e * G.maxDegree) < ∑ w ∈ S, (#(missing c w) : ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]; exact sum_lt_sum_of_nonempty hS hlow
    have h2 : (∑ w ∈ S, (#(missing c w) : ℝ)) ≤ G.maxDegree := by exact_mod_cast hsum
    linarith
  have hΔ : (0 : ℝ) < G.maxDegree := by
    have : 0 < G.maxDegree := lt_of_lt_of_le (G.degree_pos_iff_exists_adj x |>.2 ⟨y, hcm.adj⟩)
      (G.degree_le_maxDegree x)
    exact_mod_cast this
  have : (#S : ℝ) < 1 / e := by
    rw [lt_div_iff₀ he]; nlinarith
  exact Nat.cast_lt.1 (lt_of_lt_of_le this (Nat.le_ceil _))
theorem card_Sel_le_SelStar {q : ℝ} {c : PEC G (Fin G.maxDegree)} {x y : V}
    (hcm : IsColMinus c x y) {η : Fin G.maxDegree} (hη : c.IsFree y η) :
    #(Sel c q x y) ≤ #(SelStar c q x y) + #(stuck c q x y η) := by
  classical
  set R := Sel c q x y \ SelStar c q x y
  have hR : #(Sel c q x y) ≤ #(SelStar c q x y) + #R := by
    have := card_sdiff_add_card_inter (Sel c q x y) (SelStar c q x y)
    have h2 : #(Sel c q x y ∩ SelStar c q x y) ≤ #(SelStar c q x y) :=
      card_le_card inter_subset_right
    simp only [R]; omega
  suffices h : #R ≤ #(stuck c q x y η) by omega
  have hsome : ∀ z ∈ R, (c.col x z).isSome := by
    intro z hz
    obtain ⟨-, -, γ, -, hγ⟩ := mem_Sel.1 (mem_sdiff.1 hz).1
    simp [hγ]
  calc #R ≤ #(univ.filter fun γ => ∃ t ∈ stuck c q x y η, c.col y t = some γ) := by
        refine Finset.card_le_card_of_injOn (fun z => (c.col x z).getD η) ?_ ?_
        · intro z hz
          have hz' := mem_sdiff.1 hz
          obtain ⟨hzy, hxz, γ, hγb, hγ⟩ := mem_Sel.1 hz'.1
          have hnot : ¬ ∃ T : Finset (Fin G.maxDegree), #T ≤ 3 ∧ GoodRow c T x z := fun h =>
            hz'.2 (mem_SelStar.2 ⟨hz'.1, h⟩)
          simp only [hγ, Option.getD_some, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
          rw [bad, mem_union] at hγb
          rcases hγb with hF | hL
          · exact absurd ⟨{γ}, by simp, um1_typeF hcm hzy hγ (mem_missing.1 hF)⟩ hnot
          simp only [mem_filter, mem_univ, true_and] at hL
          obtain ⟨w, hw, hyw⟩ := hL
          have hwx : w ≠ x := by rintro rfl; rw [c.col_symm, hcm.uncol] at hyw; cases hyw
          refine ⟨w, ?_, hyw⟩
          simp only [stuck, mem_filter]
          refine ⟨hw, hwx, fun θ hθ => ?_⟩
          by_contra hny
          exact hnot ⟨{θ, η, γ}, card_le_three, um1_typeL hcm hzy hwx hγ hyw hη hθ hny⟩
        · intro z1 h1 z2 h2 he
          obtain ⟨γ1, h1'⟩ := Option.isSome_iff_exists.1 (hsome z1 h1)
          obtain ⟨γ2, h2'⟩ := Option.isSome_iff_exists.1 (hsome z2 h2)
          simp only [h1', h2', Option.getD_some] at he
          subst he
          exact c.col_proper h1' h2'
    _ ≤ #(stuck c q x y η) := by rw [card_edgeColours]; exact card_filter_le _ _
theorem fan_build {k : ℕ} {c ψ : PEC G (Fin k)} {x z : V} {T : Finset (Fin k)}
    (hψ : IsColMinus ψ x z) (hag : AgreeOff T c ψ) (α β : ℕ → Fin k) (t : ℕ → V) (n : ℕ)
    (hαT : ∀ j < n, α j ∉ T) (hβT : ∀ j < n, β j ∉ T)
    (hdisj : ∀ i < n, ∀ j < n, i ≠ j → α i ≠ α j ∧ β i ≠ β j ∧ α i ≠ β j)
    (hcol : ∀ j < n, c.col z (t j) = some (β j))
    (hunbl : ∀ j < n, ¬ (c.kempeGraph (α j) (β j)).Reachable (t j) x) :
    ∃ ψ' : PEC G (Fin k), IsColMinus ψ' x z ∧ (∀ v, ψ'.col x v = ψ.col x v) ∧
      AgreeOff ((range n).image α ∪ (range n).image β) ψ ψ' ∧
      ∀ j < n, ψ'.col z (t j) = some (α j) := by
  induction n with
  | zero => exact ⟨ψ, hψ, fun _ => rfl, AgreeOff.refl _ _, fun j hj => by omega⟩
  | succ n ih =>
    obtain ⟨ψn, hψn, hxn, hagn, hcoln⟩ := ih (fun j hj => hαT j (by omega))
      (fun j hj => hβT j (by omega)) (fun i hi j hj hij => hdisj i (by omega) j (by omega) hij)
      (fun j hj => hcol j (by omega)) (fun j hj => hunbl j (by omega))
    set U := (range n).image α ∪ (range n).image β
    have hαU : α n ∉ U := by
      simp only [U, mem_union, mem_image, mem_range, not_or, not_exists, not_and]
      exact ⟨fun i hi h => (hdisj i (by omega) n (by omega) (by omega)).1 h,
        fun i hi h => (hdisj n (by omega) i (by omega) (by omega)).2.2 h.symm⟩
    have hβU : β n ∉ U := by
      simp only [U, mem_union, mem_image, mem_range, not_or, not_exists, not_and]
      exact ⟨fun i hi h => (hdisj i (by omega) n (by omega) (by omega)).2.2 h,
        fun i hi h => (hdisj i (by omega) n (by omega) (by omega)).2.1 h⟩
    have hK : ψn.kempeGraph (α n) (β n) = c.kempeGraph (α n) (β n) := by
      rw [← hagn.kempeGraph_eq hαU hβU, ← hag.kempeGraph_eq (hαT n (by omega)) (hβT n (by omega))]
    have hnr : ¬ (ψn.kempeGraph (α n) (β n)).Reachable (t n) x := by
      rw [hK]; exact hunbl n (by omega)
    have hsw := agreeOff_kempeSwap ψn (α n) (β n) (t n)
    refine ⟨ψn.kempeSwap (α n) (β n) (t n), hψn.kempeSwap _ _ _, fun v => ?_, ?_, fun j hj => ?_⟩
    · rw [kempeSwap_col, kempeSwapFun_of_not_reachable ψn _ _ hnr v]; exact hxn v
    · refine (hagn.mono ?_).trans (hsw.mono ?_)
      · intro γ; simp only [U, mem_union, mem_image, mem_range]
        rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
        · exact Or.inl ⟨i, by omega, rfl⟩
        · exact Or.inr ⟨i, by omega, rfl⟩
      · intro γ; simp only [mem_insert, mem_singleton, mem_union, mem_image, mem_range]
        rintro (rfl | rfl)
        · exact Or.inl ⟨n, by omega, rfl⟩
        · exact Or.inr ⟨n, by omega, rfl⟩
    · by_cases hjn : j = n
      · subst hjn
        have h1 : ψ.col z (t j) = some (β j) := (hag z (t j) (β j) (hβT j (by omega))).1 (hcol j hj)
        have h2 : ψn.col (t j) z = some (β j) := by
          rw [ψn.col_symm]; exact (hagn z (t j) (β j) hβU).1 h1
        rw [PEC.col_symm, kempeSwap_col, kempeSwapFun_of_reachable ψn _ _ (Reachable.refl _) z,
          h2]
        simp
      · have hne := hdisj j (by omega) n (by omega) hjn
        exact kempeSwap_col_of_ne ψn _ _ _ z (t j) (hcoln j (by omega)) hne.1 hne.2.2
open Classical in
theorem card_blocked_le {k : ℕ} (c : PEC G (Fin k)) (x : V) (Z : Finset V) (C : V → Finset V)
    (a : Fin k) (hx : c.IsFree x a) (hC : ∀ z ∈ Z, ∀ t ∈ C z, t ≠ x ∧ c.IsFree t a) :
    ∑ z ∈ Z, #((C z).filter fun t => ∃ β, c.col z t = some β ∧ (c.kempeGraph a β).Reachable x t)
      ≤ k := by
  set P := Z.sigma fun z => (C z).filter fun t =>
    ∃ β, c.col z t = some β ∧ (c.kempeGraph a β).Reachable x t with hP
  have hPk : #P ≤ k := by
    have := card_le_card_of_injOn (s := P) (t := (univ : Finset (Fin k)))
      (fun p => (c.col p.1 p.2).getD a) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
    · simpa using this
    rintro ⟨z, t⟩ hp ⟨z', t'⟩ hp' he
    simp only [hP, mem_coe, mem_sigma, mem_filter] at hp hp'
    obtain ⟨hz, htC, β, hβ, hr⟩ := hp
    obtain ⟨hz', htC', β', hβ', hr'⟩ := hp'
    simp only [hβ, hβ', Option.getD_some] at he
    subst he
    obtain ⟨hxt, hft⟩ := hC z hz t htC
    obtain ⟨hxt', hft'⟩ := hC z' hz' t' htC'
    have htt : t = t' := by
      by_contra hne
      exact not_three_linked c hxt.symm hxt'.symm hne (Or.inl hx) (Or.inl hft) (Or.inl hft') hr hr'
    subst htt
    have hzz : z = z' := c.col_proper (by rw [c.col_symm]; exact hβ)
      (by rw [c.col_symm]; exact hβ')
    subst hzz; rfl
  rw [hP, card_sigma] at hPk
  exact hPk
theorem low_card_missing' {e q : ℝ} (hq : q = (1 - e) * G.maxDegree)
    {c : PEC G (Fin G.maxDegree)} {a b t : V} (hcm : IsColMinus c a b)
    (ht : (G.degree t : ℝ) < q) : e * G.maxDegree < #(missing c t) := by
  have h := card_missing_add_degree hcm t
  have h' : (G.maxDegree : ℝ) ≤ #(missing c t) + G.degree t := by
    have : G.maxDegree ≤ #(missing c t) + G.degree t := by rw [h]; omega
    exact_mod_cast this
  rw [hq] at ht; linarith
noncomputable def lowOut {k : ℕ} (c : PEC G (Fin k)) (q : ℝ) (T : Finset (Fin k)) (z : V) :
    Finset V :=
  by classical exact (lowNbrs G q z).filter fun t => ∃ β, c.col z t = some β ∧ β ∉ T
theorem mem_lowOut {k : ℕ} {c : PEC G (Fin k)} {q : ℝ} {T : Finset (Fin k)} {z t : V} :
    t ∈ lowOut c q T z ↔ t ∈ lowNbrs G q z ∧ ∃ β, c.col z t = some β ∧ β ∉ T := by
  classical
  unfold lowOut; rw [mem_filter]
theorem card_lowOut {k : ℕ} {c : PEC G (Fin k)} {x y : V} (hcm : IsColMinus c x y) (q : ℝ)
    (T : Finset (Fin k)) {z : V} (hzx : z ≠ x) (hzy : z ≠ y) :
    #(lowNbrs G q z) ≤ #(lowOut c q T z) + #T := by
  classical
  set X := (lowNbrs G q z).filter fun t => ∃ β, c.col z t = some β ∧ β ∈ T
  have hsub : lowNbrs G q z ⊆ lowOut c q T z ∪ X := by
    intro t ht
    have hadj := (mem_lowNbrs.1 ht).1
    have hne : c.col z t ≠ none := hcm.total z t hadj (by
      intro h; rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hzx h1
      · exact hzy h1)
    obtain ⟨β, hβ⟩ := Option.ne_none_iff_exists'.1 hne
    by_cases hβT : β ∈ T
    · exact mem_union_right _ (mem_filter.2 ⟨ht, β, hβ, hβT⟩)
    · exact mem_union_left _ (mem_lowOut.2 ⟨ht, β, hβ, hβT⟩)
  have hX : #X ≤ #T := by
    have h1 := card_edgeColours c z X
    have h2 : X.filter (fun t => c.col z t ≠ none) = X := by
      apply filter_true_of_mem
      intro t ht; obtain ⟨-, β, hβ, -⟩ := mem_filter.1 ht; rw [hβ]; simp
    rw [h2] at h1
    rw [← h1]
    apply card_le_card
    intro γ hγ
    simp only [mem_filter, mem_univ, true_and] at hγ
    obtain ⟨t, ht, hct⟩ := hγ
    obtain ⟨-, β, hβ, hβT⟩ := mem_filter.1 ht
    rw [hβ] at hct; cases hct; exact hβT
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
end Caochen
end
/-
Caochen low range: LOW(d) (Cao, thesis Theorem 1.3 / Proposition A, with the repairs of
CAOCHEN.md section 6), from the Apache fork lemma (Toolkit2.lean).

Part of the h25 clean-room Cao-Chen formalisation (bespoke code, Apache-2.0 compatible).
Concatenation order for a single-file build: see build.sh (Low.lean needs Toolkit.lean,
Toolkit2.lean and Tools.lean).
-/
section
namespace Caochen
open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset Overfull
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem degree_nbr_ge (hG : IsClassTwo G)
    (hcrit : ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).lineGraph.Colorable G.maxDegree)
    {v w : V} (h : G.Adj v w) : G.maxDegree + 2 ≤ G.degree v + G.degree w := by
  obtain ⟨c, hcm⟩ := exists_colMinus_of_colorable h.symm (hcrit w v h.symm)
  have hv := val hG hcm
  have hsub : ((G.neighborFinset w).filter fun z => z ≠ v ∧ G.degree z = G.maxDegree) ⊆
      (G.neighborFinset w).erase v := fun z hz => by
    simp only [mem_filter] at hz
    exact mem_erase.2 ⟨hz.2.1, hz.1⟩
  have h1 := card_le_card hsub
  rw [card_erase_of_mem ((mem_neighborFinset _ _ _).2 h.symm), card_neighborFinset_eq_degree] at h1
  have h3 : 0 < G.degree w := (G.degree_pos_iff_exists_adj w).2 ⟨v, h.symm⟩
  omega
theorem nbr_not_small (hG : IsClassTwo G)
    (hcrit : ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).lineGraph.Colorable G.maxDegree)
    {d : ℕ} (hΔ : 2 * d ≤ G.maxDegree) {v w : V} (h : G.Adj v w) (hv : G.degree v ≤ d) :
    d < G.degree w := by
  have := degree_nbr_ge hG hcrit h
  omega
theorem card_small_nbrs (hG : IsClassTwo G)
    (hcrit : ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).lineGraph.Colorable G.maxDegree)
    {d : ℕ} (hd : 1 ≤ d) (hΔ : 2 * d ≤ G.maxDegree) (v : V) :
    #((G.neighborFinset v).filter fun w => G.degree w ≤ d) ≤ d - 1 := by
  by_cases hne : ((G.neighborFinset v).filter fun w => G.degree w ≤ d).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.1 hne]; simp
  obtain ⟨s, hs⟩ := hne
  simp only [mem_filter, mem_neighborFinset] at hs
  obtain ⟨c, hcm⟩ := exists_colMinus_of_colorable hs.1 (hcrit v s hs.1)
  have hv := val hG hcm
  have hsub : ((G.neighborFinset v).filter fun w => G.degree w ≤ d) ⊆ G.neighborFinset v \
      (G.neighborFinset v).filter fun z => z ≠ s ∧ G.degree z = G.maxDegree := by
    intro w hw
    simp only [mem_filter, mem_sdiff] at hw ⊢
    refine ⟨hw.1, fun h => ?_⟩
    have := h.2.2; omega
  have h1 := card_le_card hsub
  rw [card_sdiff_of_subset (filter_subset _ _), card_neighborFinset_eq_degree] at h1
  have h2 := G.degree_le_maxDegree v
  omega
theorem two_le_degree' (hG : IsClassTwo G)
    (hcrit : ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).lineGraph.Colorable G.maxDegree)
    {s t : V} (hst : G.Adj s t) : 2 ≤ G.degree t := by
  have := degree_nbr_ge hG hcrit hst
  have h2 := G.degree_le_maxDegree s
  omega
theorem fork_lemma' (hG : IsClassTwo G)
    (hcrit : ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).lineGraph.Colorable G.maxDegree)
    {a b u s₁ s₂ t₁ t₂ : V} (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
    (hdeg : G.degree a + G.degree t₁ + G.degree t₂ + 1 ≤ G.maxDegree)
    (c : PEC G (Fin G.maxDegree)) (α β₁ β₂ γ₁ γ₂ : Fin G.maxDegree)
    (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂) : False :=
  no_fork hG hd (forkHyp_of_degree hG hdeg (two_le_degree' hG hcrit (c.col_adj h.cst₁))
    (two_le_degree' hG hcrit (c.col_adj h.cst₂)) hd.at₁ hd.bt₁ hd.at₂ hd.bt₂) c α β₁ β₂ γ₁ γ₂ h
theorem card_present {c : PEC G (Fin G.maxDegree)} {a b : V} (hcm : IsColMinus c a b) {v : V}
    (ha : v ≠ a) (hb : v ≠ b) : #(univ \ missing c v) ≤ G.degree v := by
  have h1 := card_missing_of_ne hcm ha hb
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  omega
def InAcol (c : PEC G (Fin G.maxDegree)) (x y p q : V) : Prop :=
  ∃ β, c.col p q = some β ∧ InA c x y β
structure Arm (c : PEC G (Fin G.maxDegree)) (x y u : V) (d : ℕ) (t z : V) : Prop where
  uz : G.Adj u z
  zy : z ≠ y
  zt : G.Adj z t
  small : G.degree t ≤ d
  ut : ¬ G.Adj u t
  tu : t ≠ u
  tx : t ≠ x
  cuz : InAcol c x y u z
  czt : InAcol c x y z t
def Valid (c : PEC G (Fin G.maxDegree)) (x y u : V) : Prop :=
  IsColMinus c x y ∧ ∃ α, c.col y u = some α ∧ c.IsFree x α
def GoodM (c : PEC G (Fin G.maxDegree)) (x y u : V) (d : ℕ) (M : Finset (V × V)) : Prop :=
  (∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q) ∧ ∀ p ∈ M, Arm c x y u d p.1 p.2
theorem Valid.facts {c : PEC G (Fin G.maxDegree)} {x y u : V} (h : Valid c x y u) :
    u ≠ x ∧ u ≠ y ∧ G.Adj y u := by
  obtain ⟨hcm, α, hyu, -⟩ := h
  refine ⟨?_, ?_, c.col_adj hyu⟩
  · rintro rfl; rw [c.col_symm, hcm.uncol] at hyu; cases hyu
  · rintro rfl; rw [c.col_self] at hyu; cases hyu
theorem card_B (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {x y : V}
    (hcm : IsColMinus c x y) {d : ℕ} (hx : G.degree x ≤ d) :
    #(univ \ (missing c x ∪ missing c y)) ≤ d - 2 := by
  have hdis : Disjoint (missing c x) (missing c y) := disjoint_left.2 fun θ h1 h2 =>
    hole_disjoint hG hcm (mem_missing.1 h1) (mem_missing.1 h2)
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    card_union_of_disjoint hdis]
  have h1 := card_missing_left hcm
  have h2 := card_missing_right hcm
  have h3 := G.degree_le_maxDegree y
  omega
theorem inA_iff_mem {c : PEC G (Fin G.maxDegree)} {x y : V} {θ : Fin G.maxDegree} :
    InA c x y θ ↔ θ ∈ missing c x ∪ missing c y := by
  simp [InA, mem_missing]
theorem Arm.mono {c c' : PEC G (Fin G.maxDegree)} {x y u : V} {d : ℕ} {t z : V}
    (h : Arm c x y u d t z) (h1 : InAcol c x y u z → InAcol c' x y u z)
    (h2 : InAcol c x y z t → InAcol c' x y z t) : Arm c' x y u d t z :=
  ⟨h.uz, h.zy, h.zt, h.small, h.ut, h.tu, h.tx, h1 h.cuz, h2 h.czt⟩
theorem Arm.ne_y {c : PEC G (Fin G.maxDegree)} {x y u : V} {d : ℕ} {t z : V}
    (h : Arm c x y u d t z) (hyu : G.Adj y u) : t ≠ y := by
  rintro rfl; exact h.ut hyu.symm
theorem col_of_adj {c : PEC G (Fin G.maxDegree)} {x y : V} (hcm : IsColMinus c x y) {z t : V}
    (h : G.Adj z t) (htx : t ≠ x) (hty : t ≠ y) : ∃ θ, c.col z t = some θ := by
  have h' := hcm.total z t h (by
    intro he; rcases Sym2.eq_iff.1 he with ⟨-, h1⟩ | ⟨-, h1⟩
    · exact hty h1
    · exact htx h1)
  obtain ⟨θ, hθ⟩ := Option.ne_none_iff_exists'.1 h'
  exact ⟨θ, hθ⟩
theorem improve (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {x y u : V} {d : ℕ}
    (hv : Valid c x y u) {M : Finset (V × V)} (hM : GoodM c x y u d M) {t₁ z₁ : V}
    (huz : G.Adj u z₁) (hzy : z₁ ≠ y) (hzt : G.Adj z₁ t₁)
    (hsmall : G.degree t₁ ≤ d) (hut : ¬ G.Adj u t₁) (htu : t₁ ≠ u) (htx : t₁ ≠ x)
    (hcuz : InAcol c x y u z₁) (htM : t₁ ∉ M.image Prod.fst)
    {γ δ : Fin G.maxDegree} (hγ : c.col z₁ t₁ = some γ) (hγA : ¬ InA c x y γ)
    (hδx : c.IsFree x δ) (hδt : c.IsFree t₁ δ) (hreach : ¬ (c.kempeGraph δ γ).Reachable x t₁)
    (hδyu : c.col y u ≠ some δ) (hδuz : c.col u z₁ ≠ some δ)
    (hδM : ∀ p ∈ M, c.col p.2 p.1 ≠ some δ ∧ c.col u p.2 ≠ some δ) :
    ∃ c' : PEC G (Fin G.maxDegree), Valid c' x y u ∧ GoodM c' x y u d (insert (t₁, z₁) M) := by
  obtain ⟨hcm, α, hyu, hα⟩ := hv
  set c' := c.kempeSwap δ γ t₁
  have hnr : ¬ (c.kempeGraph δ γ).Reachable t₁ x := fun h => hreach h.symm
  have hfx : ∀ ε, c'.IsFree x ε ↔ c.IsFree x ε := kfree_off c hnr
  have hfy : ∀ ε, c'.IsFree y ε ↔ c.IsFree y ε := isFree_kempeSwap_of_neither c δ γ t₁
    (fun h => hole_disjoint hG hcm hδx h) (fun h => hγA (Or.inr h))
  have hA' : ∀ ε, InA c' x y ε ↔ InA c x y ε := fun ε => by
    unfold InA; rw [hfx, hfy]
  have hkeep : ∀ p q, c.col p q ≠ some δ → InAcol c x y p q → InAcol c' x y p q := by
    rintro p q hne ⟨β, hβ, hβA⟩
    refine ⟨β, kcol_keep c hβ (Or.inl ⟨fun h => hne (h ▸ hβ), fun h => hγA (h ▸ hβA)⟩),
      (hA' β).2 hβA⟩
  have hδA : InA c x y δ := Or.inl hδx
  have hαγ : α ≠ γ := fun h => hγA (h ▸ Or.inl hα)
  have hαδ : α ≠ δ := fun h => hδyu (h ▸ hyu)
  refine ⟨c', ⟨hcm.kempeSwap δ γ t₁, α, kcol_keep c hyu (Or.inl ⟨hαδ, hαγ⟩), (hfx α).2 hα⟩,
    fun p hp q hq hpq => ?_, fun p hp => ?_⟩
  · rw [mem_insert] at hp hq
    have hfst : ∀ r ∈ M, r.1 ≠ t₁ := fun r hr he => htM (mem_image.2 ⟨r, hr, he⟩)
    rcases hp with rfl | hp <;> rcases hq with rfl | hq
    · rfl
    · exact absurd hpq.symm (hfst q hq)
    · exact absurd hpq (hfst p hp)
    · exact hM.1 p hp q hq hpq
  · rw [mem_insert] at hp
    rcases hp with rfl | hp
    · have h1 : c'.col t₁ z₁ = some δ := kcol_flip₂ c (by rw [c.col_symm]; exact hγ)
        (Reachable.refl t₁)
      exact ⟨huz, hzy, hzt, hsmall, hut, htu, htx, hkeep u z₁ hδuz hcuz,
        ⟨δ, by rw [c'.col_symm]; exact h1, (hA' δ).2 hδA⟩⟩
    · exact (hM.2 p hp).mono (hkeep _ _ (hδM p hp).2) (hkeep _ _ (hδM p hp).1)
theorem Arm.z_ne_x (hG : IsClassTwo G)
    (hcrit : ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).lineGraph.Colorable G.maxDegree)
    {d : ℕ} (hΔ : 2 * d ≤ G.maxDegree) {c : PEC G (Fin G.maxDegree)} {x y u : V} {t z : V}
    (h : Arm c x y u d t z) (hx : G.degree x ≤ d) : z ≠ x := by
  rintro rfl
  have := nbr_not_small hG hcrit hΔ h.zt hx
  have := h.small
  omega
theorem distinct_of_arms {c c' : PEC G (Fin G.maxDegree)} {x y u : V} {d : ℕ} {t z t' z' : V}
    (hxy : x ≠ y) (hux : u ≠ x) (huy : u ≠ y) (hyu : G.Adj y u)
    (h : Arm c x y u d t z) (h' : Arm c' x y u d t' z') (hzx : z ≠ x) (hzx' : z' ≠ x)
    (htt : t ≠ t') (hzz : z ≠ z') : Distinct7 x y u z z' t t' :=
  ⟨hxy, hux.symm, hzx.symm, hzx'.symm, h.tx.symm, h'.tx.symm, huy.symm, h.zy.symm, h'.zy.symm,
    (h.ne_y hyu).symm, (h'.ne_y hyu).symm, h.uz.ne, h'.uz.ne, h.tu.symm, h'.tu.symm, hzz,
    h.zt.ne, fun he => h'.ut (he ▸ h.uz), fun he => h.ut (he ▸ h'.uz), h'.zt.ne, htt⟩
theorem inA_swap_iff {c : PEC G (Fin G.maxDegree)} {x y : V} {θ η : Fin G.maxDegree}
    (hθ : InA c x y θ) (hη : InA c x y η) (ε : Fin G.maxDegree) :
    InA c x y (Equiv.swap θ η ε) ↔ InA c x y ε := by
  by_cases h1 : ε = θ
  · subst h1; rw [Equiv.swap_apply_left]; exact ⟨fun _ => hθ, fun _ => hη⟩
  by_cases h2 : ε = η
  · subst h2; rw [Equiv.swap_apply_right]; exact ⟨fun _ => hη, fun _ => hθ⟩
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
theorem compl_free_xy (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {x y : V}
    (hcm : IsColMinus c x y) {θ η : Fin G.maxDegree} (hθ : InA c x y θ) (hη : InA c x y η)
    {w : V} (hw : c.IsFree w θ ∨ c.IsFree w η) (hwx : w ≠ x) (hwy : w ≠ y) {z : V}
    (hz : z = x ∨ z = y) (ε : Fin G.maxDegree) :
    (kempeSwapCompl c θ η w).IsFree z ε ↔ c.IsFree z (Equiv.swap θ η ε) := by
  by_cases hr : (c.kempeGraph θ η).Reachable w z
  · rw [kempeSwapCompl_isFree_of_reachable c θ η hr]
    rcases chain_avoids_ab hG hcm hθ hη hw hwx hwy hz with h | ⟨h1, h2⟩
    · exact absurd hr h
    by_cases e1 : ε = θ
    · subst e1; rw [Equiv.swap_apply_left]; exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    by_cases e2 : ε = η
    · subst e2; rw [Equiv.swap_apply_right]; exact ⟨fun h => absurd h h2, fun h => absurd h h1⟩
    rw [Equiv.swap_apply_of_ne_of_ne e1 e2]
  · exact kempeSwapCompl_isFree_of_not_reachable c θ η hr ε
theorem inA_compl (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {x y : V}
    (hcm : IsColMinus c x y) {θ η : Fin G.maxDegree} (hθ : InA c x y θ) (hη : InA c x y η)
    {w : V} (hw : c.IsFree w θ ∨ c.IsFree w η) (hwx : w ≠ x) (hwy : w ≠ y) (ε : Fin G.maxDegree) :
    InA (kempeSwapCompl c θ η w) x y ε ↔ InA c x y ε := by
  unfold InA
  rw [compl_free_xy hG hcm hθ hη hw hwx hwy (Or.inl rfl),
    compl_free_xy hG hcm hθ hη hw hwx hwy (Or.inr rfl)]
  exact inA_swap_iff hθ hη ε
theorem compl_inAcol (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {x y : V}
    (hcm : IsColMinus c x y) {θ η : Fin G.maxDegree} (hθ : InA c x y θ) (hη : InA c x y η)
    {w : V} (hw : c.IsFree w θ ∨ c.IsFree w η) (hwx : w ≠ x) (hwy : w ≠ y) {p q : V}
    (h : InAcol c x y p q) : InAcol (kempeSwapCompl c θ η w) x y p q := by
  obtain ⟨β, hβ, hβA⟩ := h
  by_cases hr : (c.kempeGraph θ η).Reachable w p
  · exact ⟨β, by rw [kempeSwapCompl_col_of_reachable c θ η hr, hβ],
      (inA_compl hG hcm hθ hη hw hwx hwy β).2 hβA⟩
  · refine ⟨Equiv.swap θ η β, by rw [kempeSwapCompl_col_of_not_reachable c θ η hr, hβ]; rfl, ?_⟩
    rw [inA_compl hG hcm hθ hη hw hwx hwy, inA_swap_iff hθ hη]; exact hβA
theorem swap_inAcol (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {x y : V}
    (hcm : IsColMinus c x y) {θ η : Fin G.maxDegree} (hθ : InA c x y θ) (hη : InA c x y η)
    {w : V} (hw : c.IsFree w θ ∨ c.IsFree w η) (hwx : w ≠ x) (hwy : w ≠ y) {p q : V}
    (h : InAcol c x y p q) : InAcol (c.kempeSwap θ η w) x y p q := by
  obtain ⟨β, hβ, hβA⟩ := h
  have hk := inA_kempeSwap_keeps hG hcm hθ hη hw hwx hwy
  rcases kempeSwap_col_cases c θ η w p q with h1 | h1
  · exact ⟨β, by rw [h1, hβ], (hk β).2 hβA⟩
  · refine ⟨Equiv.swap θ η β, by rw [h1, hβ]; rfl, ?_⟩
    rw [hk, inA_swap_iff hθ hη]; exact hβA
theorem lw4_swap (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {x y u : V}
    (hcm : IsColMinus c x y) {α : Fin G.maxDegree} (hyu : c.col y u = some α)
    (hα : c.IsFree x α) {d : ℕ} {t₁ z₁ t z : V} (h1 : Arm c x y u d t₁ z₁) (h : Arm c x y u d t z)
    (hty : t ≠ y) {γ₁ γ₂ δ : Fin G.maxDegree} (hγ₁ : c.col z₁ t₁ = some γ₁)
    (hγ₁A : InA c x y γ₁) (hγ₂ : c.col z t = some γ₂) (hγ₂A : InA c x y γ₂)
    (hγ₁t : c.IsFree t γ₁) (hγ12 : γ₁ ≠ γ₂) (hδx : c.IsFree x δ) (hδα : δ ≠ α)
    (hδt₁ : c.IsFree t₁ δ) (hδt : c.IsFree t δ) (hnr : ¬ (c.kempeGraph γ₂ δ).Reachable t t₁) :
    ∃ (c'' : PEC G (Fin G.maxDegree)) (α'' β₁ β₂ : Fin G.maxDegree),
      IsFork c'' x y u z₁ z t₁ t α'' β₁ β₂ γ₁ δ := by
  set c'' := c.kempeSwap γ₂ δ t
  have hδA : InA c x y δ := Or.inl hδx
  have hw : c.IsFree t γ₂ ∨ c.IsFree t δ := Or.inr hδt
  have hkx := kempeSwap_keeps_ab hG hcm hγ₂A hδA hw h.tx hty (Or.inl rfl)
  have hk := inA_kempeSwap_keeps hG hcm hγ₂A hδA hw h.tx hty
  have hγ₁δ : γ₁ ≠ δ := by rintro rfl; exact hδt₁ z₁ (by rw [c.col_symm]; exact hγ₁)
  have hyu'' : ∃ α'', c''.col y u = some α'' ∧ c''.IsFree x α'' := by
    rcases kempeSwap_col_cases c γ₂ δ t y u with e | e
    · exact ⟨α, by rw [e, hyu], (hkx α).2 hα⟩
    · refine ⟨Equiv.swap γ₂ δ α, by rw [e, hyu]; rfl, (hkx _).2 ?_⟩
      by_cases e2 : α = γ₂
      · rw [e2, Equiv.swap_apply_left]; exact hδx
      · rw [Equiv.swap_apply_of_ne_of_ne e2 (Ne.symm hδα)]; exact hα
  obtain ⟨α'', hyu'', hα''⟩ := hyu''
  obtain ⟨β₁, hβ₁, hβ₁A⟩ := swap_inAcol hG hcm hγ₂A hδA hw h.tx hty h1.cuz
  obtain ⟨β₂, hβ₂, hβ₂A⟩ := swap_inAcol hG hcm hγ₂A hδA hw h.tx hty h.cuz
  have hnr' : ¬ (c.kempeGraph γ₂ δ).Reachable t t₁ := hnr
  refine ⟨c'', α'', β₁, β₂, ⟨hcm.kempeSwap γ₂ δ t, hyu'', hβ₁, hβ₂, ?_, ?_, hα'', hβ₁A, hβ₂A,
    (hk γ₁).2 hγ₁A, (hk δ).2 hδA, ?_, ?_⟩⟩
  · rw [c''.col_symm]
    exact kcol_keep c (by rw [c.col_symm]; exact hγ₁) (Or.inr hnr)
  · rw [c''.col_symm]
    exact kcol_flip₁ c (by rw [c.col_symm]; exact hγ₂) (Reachable.refl t)
  · exact (kfree_of_ne c hγ12 hγ₁δ).2 hγ₁t
  · exact (kfree_off c hnr δ).2 hδt₁
theorem lw4_core (hG : IsClassTwo G)
    (hcrit : ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).lineGraph.Colorable G.maxDegree)
    {d : ℕ} (hd : 2 ≤ d) (hΔ : 4 * d + 1 ≤ G.maxDegree) {x y u : V}
    (hx : G.degree x ≤ d) {c : PEC G (Fin G.maxDegree)} (hcm : IsColMinus c x y)
    {α : Fin G.maxDegree} (hyu : c.col y u = some α) (hα : c.IsFree x α)
    {P : Finset (V × V)} (hP : GoodM c x y u d P) (hPs : ∀ p ∈ P, ∀ q ∈ P, p.2 = q.2 → p = q)
    (hcard : #P = d + 2) {δ : Fin G.maxDegree} (hδx : c.IsFree x δ) (hδα : δ ≠ α)
    (hδt : ∀ p ∈ P, c.IsFree p.1 δ) : False := by
  classical
  have hd2 : 2 * d ≤ G.maxDegree := by omega
  obtain ⟨hux, huy, hyu'⟩ := (show Valid c x y u from ⟨hcm, α, hyu, hα⟩).facts
  have hxy : x ≠ y := hcm.adj.ne
  have hfork : ∀ (c' : PEC G (Fin G.maxDegree)) (p q : V × V), p ∈ P → q ∈ P → p ≠ q →
      ∀ α' β₁ β₂ γ₁ γ₂, IsFork c' x y u p.2 q.2 p.1 q.1 α' β₁ β₂ γ₁ γ₂ → False := by
    intro c' p q hp hq hpq α' β₁ β₂ γ₁ γ₂ hF
    have ha := hP.2 p hp
    have hb := hP.2 q hq
    have htt : p.1 ≠ q.1 := fun h => hpq (hP.1 p hp q hq h)
    have hzz : p.2 ≠ q.2 := fun h => hpq (hPs p hp q hq h)
    refine fork_lemma' hG hcrit (distinct_of_arms hxy hux huy hyu' ha hb
      (ha.z_ne_x hG hcrit hd2 hx) (hb.z_ne_x hG hcrit hd2 hx) htt hzz) ?_ c' _ _ _ _ _ hF
    have := ha.small
    have := hb.small
    nlinarith
  obtain ⟨p₀, hp₀⟩ : P.Nonempty := card_pos.1 (by omega)
  have a₀ := hP.2 p₀ hp₀
  obtain ⟨γ₁, hγ₁, hγ₁A⟩ := a₀.czt
  have hγδ : γ₁ ≠ δ := by
    rintro rfl; exact hδt p₀ hp₀ p₀.2 (by rw [c.col_symm]; exact hγ₁)
  set c' := kempeSwapCompl c γ₁ δ p₀.1
  have hδA : InA c x y δ := Or.inl hδx
  have hw : c.IsFree p₀.1 γ₁ ∨ c.IsFree p₀.1 δ := Or.inr (hδt p₀ hp₀)
  have ht1y := a₀.ne_y hyu'
  have hcm' : IsColMinus c' x y := hcm.kempeSwapCompl γ₁ δ p₀.1
  have hfx := compl_free_xy hG hcm hγ₁A hδA hw a₀.tx ht1y (Or.inl rfl)
  have hA' := inA_compl hG hcm hγ₁A hδA hw a₀.tx ht1y
  obtain ⟨α', hyu₁, hα'⟩ : ∃ α', c'.col y u = some α' ∧ c'.IsFree x α' := by
    by_cases hr : (c.kempeGraph γ₁ δ).Reachable p₀.1 y
    · refine ⟨α, by rw [kempeSwapCompl_col_of_reachable c γ₁ δ hr, hyu], (hfx α).2 ?_⟩
      by_cases e : α = γ₁
      · rw [e, Equiv.swap_apply_left]; exact hδx
      · rw [Equiv.swap_apply_of_ne_of_ne e (fun h => hδα h.symm)]; exact hα
    · refine ⟨Equiv.swap γ₁ δ α, by rw [kempeSwapCompl_col_of_not_reachable c γ₁ δ hr, hyu]; rfl,
        (hfx _).2 ?_⟩
      rw [Equiv.swap_apply_self]; exact hα
  have harm : ∀ p ∈ P, Arm c' x y u d p.1 p.2 := fun p hp =>
    (hP.2 p hp).mono (compl_inAcol hG hcm hγ₁A hδA hw a₀.tx ht1y)
      (compl_inAcol hG hcm hγ₁A hδA hw a₀.tx ht1y)
  have hγ₁' : c'.col p₀.2 p₀.1 = some γ₁ := by
    rw [c'.col_symm, kempeSwapCompl_col_of_reachable c γ₁ δ (Reachable.refl _), c.col_symm, hγ₁]
  have hγ₁A' : InA c' x y γ₁ := (hA' γ₁).2 hγ₁A
  set I := (P.erase p₀).filter fun p => ¬ (c.kempeGraph γ₁ δ).Reachable p₀.1 p.1
  have hIP : ∀ p ∈ I, p ∈ P ∧ p ≠ p₀ ∧ ¬ (c.kempeGraph γ₁ δ).Reachable p₀.1 p.1 := by
    intro p hp
    simp only [I, mem_filter, mem_erase] at hp
    exact ⟨hp.1.2, hp.1.1, hp.2⟩
  have hI : d ≤ #I := by
    have h1 : #((P.erase p₀).filter fun p => (c.kempeGraph γ₁ δ).Reachable p₀.1 p.1) + #I =
        #(P.erase p₀) := card_filter_add_card_filter_not _
    have h2 : #((P.erase p₀).filter fun p => (c.kempeGraph γ₁ δ).Reachable p₀.1 p.1) ≤ 1 := by
      refine card_le_one.2 fun p hp q hq => ?_
      by_contra hpq
      simp only [mem_filter, mem_erase] at hp hq
      have hne : ∀ r ∈ P, r ≠ p₀ → p₀.1 ≠ r.1 := fun r hr hr0 h => hr0 (hP.1 r hr p₀ hp₀ h.symm)
      exact not_three_linked c (α := γ₁) (β := δ) (hne p hp.1.2 hp.1.1) (hne q hq.1.2 hq.1.1)
        (fun h => hpq (hP.1 p hp.1.2 q hq.1.2 h)) (Or.inr (hδt p₀ hp₀)) (Or.inr (hδt p hp.1.2))
        (Or.inr (hδt q hq.1.2)) hp.2 hq.2
    have h3 := card_erase_of_mem hp₀
    omega
  have hfree1 : ∀ p ∈ I, c'.IsFree p.1 γ₁ := fun p hp =>
    kempeSwapCompl_isFree_swap c (hIP p hp).2.2 (hδt p (hIP p hp).1)
  have hγne : ∀ p ∈ I, ∀ γ, c'.col p.2 p.1 = some γ → γ ≠ γ₁ := by
    rintro p hp γ hγ rfl
    exact hfree1 p hp p.2 (by rw [c'.col_symm]; exact hγ)
  by_cases hA : ∃ p ∈ I, ∃ γ, c'.col p.2 p.1 = some γ ∧ c'.IsFree p₀.1 γ
  · obtain ⟨p, hpI, γ, hγ, hγf⟩ := hA
    obtain ⟨hp, hp0, -⟩ := hIP p hpI
    obtain ⟨β₁, hβ₁, hβ₁A⟩ := (harm p₀ hp₀).cuz
    obtain ⟨β₂, hβ₂, hβ₂A⟩ := (harm p hp).cuz
    obtain ⟨γ', hγ', hγA⟩ := (harm p hp).czt
    rw [hγ] at hγ'
    cases hγ'
    exact hfork c' p₀ p hp₀ hp (Ne.symm hp0) α' β₁ β₂ γ₁ γ
      ⟨hcm', hyu₁, hβ₁, hβ₂, hγ₁', hγ, hα', hβ₁A, hβ₂A, hγ₁A', hγA, hfree1 p hpI, hγf⟩
  push Not at hA
  have hwe : ∀ p ∈ I, ∃ w γ, c'.col p.2 p.1 = some γ ∧ InA c' x y γ ∧
      c'.col p₀.1 w = some γ := by
    intro p hp
    obtain ⟨γ, hγ, hγA⟩ := (harm p (hIP p hp).1).czt
    have := hA p hp γ hγ
    unfold IsFree at this
    push Not at this
    obtain ⟨w, hw⟩ := this
    exact ⟨w, γ, hγ, hγA, hw⟩
  have : Nonempty V := ⟨x⟩
  have : Nonempty (Fin G.maxDegree) := ⟨α⟩
  choose! wf γf hwf using hwe
  obtain ⟨p, hp, q, hq, hpq, hwpq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := I) (t := (G.neighborFinset p₀.1).erase p₀.2) (f := wf) (by
      rw [card_erase_of_mem (by rw [mem_neighborFinset]; exact a₀.zt.symm),
        card_neighborFinset_eq_degree]
      have := a₀.small
      omega) (fun r hr => by
      obtain ⟨h1, -, h3⟩ := hwf r hr
      simp only [mem_coe, mem_erase, mem_neighborFinset]
      refine ⟨fun he => ?_, c'.col_adj h3⟩
      rw [he, c'.col_symm, hγ₁'] at h3
      exact hγne r hr _ h1 (Option.some_injective _ h3).symm)
  have hγpq : γf p = γf q := by
    have h1 := (hwf p hp).2.2
    have h2 := (hwf q hq).2.2
    rw [hwpq, h2] at h1
    exact (Option.some_injective _ h1).symm
  obtain ⟨hpP, hp0, -⟩ := hIP p hp
  obtain ⟨hqP, hq0, -⟩ := hIP q hq
  have hpres' : ∀ r ∈ P, #(univ \ missing c' r.1) ≤ d := fun r hr =>
    (card_present hcm' (hP.2 r hr).tx ((hP.2 r hr).ne_y hyu')).trans (hP.2 r hr).small
  obtain ⟨δ', hδx', hδn'⟩ := exists_mem_notMem_of_card_lt_card
    (s := insert α' ((univ \ missing c' p₀.1) ∪ (univ \ missing c' p.1) ∪
      (univ \ missing c' q.1))) (t := missing c' x) (by
      have h1 := card_insert_le α' ((univ \ missing c' p₀.1) ∪ (univ \ missing c' p.1) ∪
        (univ \ missing c' q.1))
      have h2 := card_union_le ((univ \ missing c' p₀.1) ∪ (univ \ missing c' p.1))
        (univ \ missing c' q.1)
      have h3 := card_union_le (univ \ missing c' p₀.1) (univ \ missing c' p.1)
      have h4 := card_missing_left hcm'
      have := hpres' p₀ hp₀
      have := hpres' p hpP
      have := hpres' q hqP
      nlinarith)
  simp only [mem_insert, mem_union, mem_sdiff, mem_univ, true_and, not_or, not_not] at hδn'
  obtain ⟨hδα', ⟨hδ0, hδp⟩, hδq⟩ := hδn'
  rw [mem_missing] at hδx' hδ0 hδp hδq
  have finish : ∀ r ∈ I, c'.IsFree r.1 δ' →
      ¬ (c'.kempeGraph (γf r) δ').Reachable r.1 p₀.1 → False := by
    intro r hr hδr hnr
    obtain ⟨hrP, hr0, -⟩ := hIP r hr
    obtain ⟨h1, h2, -⟩ := hwf r hr
    obtain ⟨c'', α'', β₁, β₂, hF⟩ := lw4_swap hG hcm' hyu₁ hα' (harm p₀ hp₀) (harm r hrP)
      ((hP.2 r hrP).ne_y hyu') hγ₁' hγ₁A' h1 h2 (hfree1 r hr) (Ne.symm (hγne r hr _ h1))
      hδx' hδα' hδ0 hδr hnr
    exact hfork c'' p₀ r hp₀ hrP (Ne.symm hr0) α'' β₁ β₂ γ₁ δ' hF
  have hne : ∀ r ∈ P, r ≠ p₀ → p₀.1 ≠ r.1 := fun r hr hr0 h => hr0 (hP.1 r hr p₀ hp₀ h.symm)
  by_cases hrp : (c'.kempeGraph (γf p) δ').Reachable p.1 p₀.1
  · refine finish q hq hδq fun hrq => ?_
    rw [← hγpq] at hrq
    exact not_three_linked c' (α := γf p) (β := δ') (hne p hpP hp0) (hne q hqP hq0)
      (fun h => hpq (hP.1 p hpP q hqP h)) (Or.inr hδ0) (Or.inr hδp) (Or.inr hδq) hrp.symm
      hrq.symm
  · exact finish p hp hδp hrp
end Caochen
end
/-
Fourth-power Cao-Chen (ASTRA-BREAK8 section 4, VERIFY-BREAK8-3), part 1: the reciprocal-payment
framework and the lower-middle class.

Part of the h25 clean-room Cao-Chen formalisation (bespoke code, Apache-2.0 compatible).
-/
section
namespace Caochen.Q4
open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset Overfull Caochen
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
noncomputable def income (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℝ) (x : V) : ℝ :=
  ∑ z ∈ G.neighborFinset x, 1 / (#(lowNbrs G q z) : ℝ)
theorem income_ge_sum (q : ℝ) {x : V} (S : Finset V) (hS : ∀ z ∈ S, G.Adj x z) :
    ∑ z ∈ S, 1 / (#(lowNbrs G q z) : ℝ) ≤ income G q x := by
  refine sum_le_sum_of_subset_of_nonneg (fun z hz => (mem_neighborFinset _ _ _).2 (hS z hz))
    fun _ _ _ => by positivity
theorem card_le_of_income {q ρ : ℝ} (hρ : 0 < ρ) (X : Finset V)
    (hX : ∀ x ∈ X, (G.degree x : ℝ) < q) (hinc : ∀ x ∈ X, 1 / ρ ≤ income G q x) :
    (#X : ℝ) ≤ ρ * Fintype.card V := by
  classical
  set l : V → ℝ := fun z => (#(lowNbrs G q z) : ℝ)
  have hsum : ∑ x ∈ X, income G q x =
      ∑ z, (#((G.neighborFinset z).filter fun x => x ∈ X) : ℝ) / l z := by
    have h1 : ∀ x, income G q x = ∑ z, if G.Adj x z then 1 / l z else 0 := by
      intro x
      rw [income, ← sum_filter]
      congr 1; ext z; simp
    simp only [h1]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_one_div]
    have : X.filter (fun x => G.Adj x z) = (G.neighborFinset z).filter fun x => x ∈ X := by
      ext x; simp [G.adj_comm, and_comm]
    rw [this]; ring
  have hle : ∀ z, (#((G.neighborFinset z).filter fun x => x ∈ X) : ℝ) / l z ≤ 1 := by
    intro z
    have hsub : (G.neighborFinset z).filter (fun x => x ∈ X) ⊆ lowNbrs G q z := by
      intro x hx
      rw [mem_filter, mem_neighborFinset] at hx
      exact mem_lowNbrs.2 ⟨hx.1, hX x hx.2⟩
    have hc : (#((G.neighborFinset z).filter fun x => x ∈ X) : ℝ) ≤ l z := by
      simp only [l]; exact_mod_cast card_le_card hsub
    rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) #(lowNbrs G q z)) with h0 | hpos
    · have : (#((G.neighborFinset z).filter fun x => x ∈ X) : ℝ) = 0 := by
        have := Nat.cast_nonneg (α := ℝ) #((G.neighborFinset z).filter fun x => x ∈ X)
        simp only [l] at hc; linarith
      rw [this, zero_div]; norm_num
    · rw [div_le_one hpos]; exact hc
  have htot : ∑ x ∈ X, income G q x ≤ Fintype.card V := by
    rw [hsum]
    calc ∑ z, (#((G.neighborFinset z).filter fun x => x ∈ X) : ℝ) / l z ≤ ∑ _z : V, (1 : ℝ) :=
          sum_le_sum fun z _ => hle z
      _ = Fintype.card V := by simp
  have hlow : (#X : ℝ) * (1 / ρ) ≤ ∑ x ∈ X, income G q x := by
    rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hinc
  have h2 : (#X : ℝ) * (1 / ρ) ≤ Fintype.card V := hlow.trans htot
  have h3 : (#X : ℝ) = ρ * ((#X : ℝ) * (1 / ρ)) := by field_simp
  rw [h3]
  exact mul_le_mul_of_nonneg_left h2 hρ.le
theorem income_caseA {q ρ : ℝ} (hρ : 0 < ρ) {x : V} (hx : (G.degree x : ℝ) < q)
    (hd : 0 < G.degree x)
    (hl : ∀ z ∈ G.neighborFinset x, (#(lowNbrs G q z) : ℝ) ≤ ρ * G.degree x) :
    1 / ρ ≤ income G q x := by
  have hdR : (0 : ℝ) < G.degree x := by exact_mod_cast hd
  have hterm : ∀ z ∈ G.neighborFinset x, 1 / (ρ * G.degree x) ≤ 1 / (#(lowNbrs G q z) : ℝ) := by
    intro z hz
    have hmem : x ∈ lowNbrs G q z := mem_lowNbrs.2 ⟨((mem_neighborFinset _ _ _).1 hz).symm, hx⟩
    have hpos : (0 : ℝ) < #(lowNbrs G q z) := by exact_mod_cast card_pos.2 ⟨x, hmem⟩
    exact one_div_le_one_div_of_le hpos (hl z hz)
  calc 1 / ρ = ∑ _z ∈ G.neighborFinset x, 1 / (ρ * G.degree x) := by
        rw [sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]; field_simp
    _ ≤ income G q x := sum_le_sum hterm
theorem sum_inv_ge {ι : Type*} (S : Finset ι) (l : ι → ℝ) (hl : ∀ i ∈ S, 0 < l i) :
    (#S : ℝ) ^ 2 / ∑ i ∈ S, l i ≤ ∑ i ∈ S, 1 / l i := by
  have hT := Finset.sq_sum_div_le_sum_sq_div S (fun _ => (1 : ℝ)) hl
  simpa only [sum_const, nsmul_eq_mul, mul_one, one_pow] using hT
theorem sum_card_filter_comm {α β : Type*} (S : Finset α) (U : Finset β) (P : α → β → Prop)
    [∀ a b, Decidable (P a b)] :
    ∑ t ∈ S, #(U.filter (P t)) = ∑ θ ∈ U, #(S.filter fun t => P t θ) := by
  simp only [card_filter]; exact Finset.sum_comm
theorem lm_income_gen (hG : IsClassTwo G)
    (hcrit : ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).lineGraph.Colorable G.maxDegree)
    {ρ e : ℝ} (hρ : 0 < ρ) (he : 0 < e) (he23 : e < 2 / 3) (hc2 : 2 ≤ e * G.maxDegree) {x : V}
    (hdx : (G.degree x : ℝ) ≤ e * G.maxDegree / 2)
    (hd : 3 * ρ + ((1 + ⌈2 / e⌉₊ : ℕ) : ℝ) ≤ ρ ^ 3 * G.degree x) :
    1 / ρ ≤ income G ((1 - e) * G.maxDegree) x := by
  set q : ℝ := (1 - e) * G.maxDegree with hq
  set h : ℕ := 1 + ⌈2 / e⌉₊ with hh
  have hΔ0 : (0 : ℝ) < G.maxDegree := by
    by_contra h0; push Not at h0; nlinarith
  have hx : (G.degree x : ℝ) < q := by
    rw [hq]
    have : e * G.maxDegree / 2 < (1 - e) * G.maxDegree := by nlinarith
    linarith
  have hdx' : (G.degree x : ℝ) ≤ e * G.maxDegree + 2 := by nlinarith
  have hd0R : (0 : ℝ) < G.degree x := by
    by_contra h0; push Not at h0
    have : ρ ^ 3 * (G.degree x : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h0
    have : (0 : ℝ) ≤ ((1 + ⌈2 / e⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hd0 : 0 < G.degree x := by exact_mod_cast hd0R
  by_cases hA : ∀ z ∈ G.neighborFinset x, (#(lowNbrs G q z) : ℝ) ≤ ρ * G.degree x
  · exact income_caseA hρ hx hd0 hA
  push Not at hA
  obtain ⟨y, hy, hly⟩ := hA
  have hxy : G.Adj x y := (mem_neighborFinset _ _ _).1 hy
  obtain ⟨c, hcm⟩ := exists_colMinus_of_colorable hxy (hcrit x y hxy)
  set S := Sel c q x y
  set d := G.degree x
  have hScard : #S = cost G q y := card_Sel_eq hG hq hcm hx hdx'
  have hcosty : (#(lowNbrs G q y) : ℝ) ≤ cost G q y := by
    unfold cost; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (G.maxDegree - G.degree y)]
  have hsR : ρ * (d : ℝ) ≤ #S := by rw [hScard]; linarith
  have hSadj : ∀ z ∈ S, G.Adj x z := fun z hz => (mem_Sel.1 hz).2.1
  have hlpos : ∀ z ∈ S, (0 : ℝ) < #(lowNbrs G q z) := fun z hz => by
    exact_mod_cast card_pos.2 ⟨x, mem_lowNbrs.2 ⟨(hSadj z hz).symm, hx⟩⟩
  have hsum := sum_cost_Sel_le hG he hq hc2 hcm hx hdx
  have hd1 : 1 ≤ d := hd0
  have hsumR : (∑ z ∈ S, (#(lowNbrs G q z) : ℝ)) ≤ 3 * #S + (h : ℝ) * (d : ℝ) := by
    have h1 : (∑ z ∈ S, (#(lowNbrs G q z) : ℝ)) ≤ ∑ z ∈ S, (cost G q z : ℝ) :=
      sum_le_sum fun z _ => by unfold cost; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (G.maxDegree - G.degree z)]
    have h2 : ((∑ z ∈ S, cost G q z : ℕ) : ℝ) ≤ ((3 * #S + h * (d - 1) : ℕ) : ℝ) := by
      exact_mod_cast hsum
    push_cast [Nat.cast_sub hd1] at h2
    have : (0 : ℝ) ≤ h := Nat.cast_nonneg _
    nlinarith
  have harith := lm9_arith (e := ρ) (s := #S) (d := d) (h := h) hρ (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hsR (by linarith)
  have hSpos : (0 : ℝ) < #S := lt_of_lt_of_le (by positivity) hsR
  have hden : (0 : ℝ) < ∑ z ∈ S, (#(lowNbrs G q z) : ℝ) := by
    obtain ⟨z0, hz0⟩ : S.Nonempty := card_pos.1 (by exact_mod_cast hSpos)
    exact sum_pos hlpos ⟨z0, hz0⟩
  have hC := sum_inv_ge S (fun z => (#(lowNbrs G q z) : ℝ)) hlpos
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  calc 1 / ρ ≤ (#S : ℝ) ^ 2 / (3 * #S + (h : ℝ) * (d : ℝ)) := by
        rw [div_le_div_iff₀ hρ (by positivity)]; linarith
    _ ≤ (#S : ℝ) ^ 2 / ∑ z ∈ S, (#(lowNbrs G q z) : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hden hsumR
    _ ≤ ∑ z ∈ S, 1 / (#(lowNbrs G q z) : ℝ) := hC
    _ ≤ income G q x := income_ge_sum q S hSadj
theorem ceil_two_div_13_20 : ⌈(2 : ℝ) / (13 / 20)⌉₊ = 4 := by
  rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
end Caochen.Q4
end
/-
Fourth-power Cao-Chen (ASTRA-BREAK8 section 4, VERIFY-BREAK8-3), part 3: LOW with arm matchings.

Part of the h25 clean-room Cao-Chen formalisation (bespoke code, Apache-2.0 compatible).
-/
section
namespace Caochen.Q4
open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset Overfull Caochen
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
def GoodM2 (c : PEC G (Fin G.maxDegree)) (x y u : V) (d : ℕ) (M : Finset (V × V)) : Prop :=
  GoodM c x y u d M ∧ ∀ p ∈ M, ∀ q ∈ M, p.2 = q.2 → p = q
theorem GoodM2.mono {c : PEC G (Fin G.maxDegree)} {x y u : V} {d : ℕ} {M P : Finset (V × V)}
    (h : GoodM2 c x y u d M) (hP : P ⊆ M) : GoodM2 c x y u d P :=
  ⟨⟨fun p hp q hq => h.1.1 p (hP hp) q (hP hq), fun p hp => h.1.2 p (hP hp)⟩,
    fun p hp q hq => h.2 p (hP hp) q (hP hq)⟩
theorem improve2 (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {x y u : V} {d : ℕ}
    (hv : Valid c x y u) {M : Finset (V × V)} (hM : GoodM2 c x y u d M) {t₁ z₁ : V}
    (huz : G.Adj u z₁) (hzy : z₁ ≠ y) (hzt : G.Adj z₁ t₁)
    (hsmall : G.degree t₁ ≤ d) (hut : ¬ G.Adj u t₁) (htu : t₁ ≠ u) (htx : t₁ ≠ x)
    (hcuz : InAcol c x y u z₁) (htM : t₁ ∉ M.image Prod.fst) (hzM : z₁ ∉ M.image Prod.snd)
    {γ δ : Fin G.maxDegree} (hγ : c.col z₁ t₁ = some γ) (hγA : ¬ InA c x y γ)
    (hδx : c.IsFree x δ) (hδt : c.IsFree t₁ δ) (hreach : ¬ (c.kempeGraph δ γ).Reachable x t₁)
    (hδyu : c.col y u ≠ some δ) (hδuz : c.col u z₁ ≠ some δ)
    (hδM : ∀ p ∈ M, c.col p.2 p.1 ≠ some δ ∧ c.col u p.2 ≠ some δ) :
    ∃ c' : PEC G (Fin G.maxDegree), Valid c' x y u ∧ GoodM2 c' x y u d (insert (t₁, z₁) M) := by
  obtain ⟨c', hv', hM'⟩ := improve hG hv hM.1 huz hzy hzt hsmall hut htu htx hcuz htM hγ hγA
    hδx hδt hreach hδyu hδuz hδM
  refine ⟨c', hv', hM', fun p hp q hq hpq => ?_⟩
  have hsnd : ∀ r ∈ M, r.2 ≠ z₁ := fun r hr he => hzM (mem_image.2 ⟨r, hr, he⟩)
  rw [mem_insert] at hp hq
  rcases hp with rfl | hp <;> rcases hq with rfl | hq
  · rfl
  · exact absurd hpq.symm (hsnd q hq)
  · exact absurd hpq (hsnd p hp)
  · exact hM.2 p hp q hq hpq
theorem exists_max_arms2 {c₀ : PEC G (Fin G.maxDegree)} {x y u : V} {d : ℕ}
    (hv₀ : Valid c₀ x y u) : ∃ (c : PEC G (Fin G.maxDegree)) (M : Finset (V × V)),
      Valid c x y u ∧ GoodM2 c x y u d M ∧ ∀ (c' : PEC G (Fin G.maxDegree)) (M' : Finset (V × V)),
        Valid c' x y u → GoodM2 c' x y u d M' → #M' ≤ #M := by
  classical
  let P : ℕ → Prop := fun n => ∃ (c : PEC G (Fin G.maxDegree)) (M : Finset (V × V)),
    Valid c x y u ∧ GoodM2 c x y u d M ∧ #M = n
  have hP0 : P 0 := ⟨c₀, ∅, hv₀, ⟨⟨by simp, by simp⟩, by simp⟩, rfl⟩
  have hPb : ∀ n, P n → n ≤ Fintype.card (V × V) := by
    rintro n ⟨c, M, -, -, rfl⟩; exact card_le_univ M
  obtain ⟨c, M, hv, hM, hcard⟩ := Nat.findGreatest_spec (Nat.zero_le _) hP0
  refine ⟨c, M, hv, hM, fun c' M' hv' hM' => ?_⟩
  rw [hcard]
  exact Nat.le_findGreatest (hPb _ ⟨c', M', hv', hM', rfl⟩) ⟨c', M', hv', hM', rfl⟩
theorem avg_delta {c : PEC G (Fin G.maxDegree)} {x y u : V} {d : ℕ} (hd : 1 ≤ d)
    (hcm : IsColMinus c x y) (hyu' : G.Adj y u) (α : Fin G.maxDegree)
    (hx : G.degree x ≤ d) (hΔ : 4 * d ≤ G.maxDegree) {M : Finset (V × V)}
    (hM : GoodM c x y u d M) (hcard : 2 * d + 4 ≤ #M) :
    ∃ δ, c.IsFree x δ ∧ δ ≠ α ∧ ∃ P ⊆ M, #P = d + 2 ∧ ∀ p ∈ P, c.IsFree p.1 δ := by
  classical
  set X := (missing c x).erase α
  have hX : G.maxDegree - d ≤ #X := by
    have h1 := card_missing_left hcm
    have h2 := pred_card_le_card_erase (s := missing c x) (a := α)
    simp only [X]; omega
  have hXΔ : #X ≤ G.maxDegree := (card_le_univ _).trans (by simp)
  have hrow : ∀ p ∈ M, #X - d ≤ #(X.filter fun δ => c.IsFree p.1 δ) := by
    intro p hp
    have hpres := (card_present hcm (hM.2 p hp).tx ((hM.2 p hp).ne_y hyu')).trans (hM.2 p hp).small
    have hsub : X ⊆ X.filter (fun δ => c.IsFree p.1 δ) ∪ (univ \ missing c p.1) := by
      intro δ hδ
      by_cases h : c.IsFree p.1 δ
      · exact mem_union_left _ (mem_filter.2 ⟨hδ, h⟩)
      · exact mem_union_right _ (mem_sdiff.2 ⟨mem_univ _, fun h' => h (mem_missing.1 h')⟩)
    have := (card_le_card hsub).trans (card_union_le _ _)
    omega
  by_contra hcon
  have hcol : ∀ δ ∈ X, #(M.filter fun p => c.IsFree p.1 δ) ≤ d + 1 := by
    intro δ hδ
    by_contra h
    push Not at h
    obtain ⟨P, hPM, hPc⟩ := exists_subset_card_eq (show d + 2 ≤ #(M.filter fun p => c.IsFree p.1 δ) by omega)
    have hδX := mem_erase.1 hδ
    exact hcon ⟨δ, mem_missing.1 hδX.2, hδX.1, P, hPM.trans (filter_subset _ _), hPc,
      fun p hp => (mem_filter.1 (hPM hp)).2⟩
  have hsum : ∑ p ∈ M, #(X.filter fun δ => c.IsFree p.1 δ) =
      ∑ δ ∈ X, #(M.filter fun p => c.IsFree p.1 δ) := by
    simp only [card_filter]; exact Finset.sum_comm
  have h1 : #M * (#X - d) ≤ ∑ p ∈ M, #(X.filter fun δ => c.IsFree p.1 δ) := by
    calc #M * (#X - d) = ∑ _p ∈ M, (#X - d) := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := sum_le_sum hrow
  have h2 : ∑ δ ∈ X, #(M.filter fun p => c.IsFree p.1 δ) ≤ #X * (d + 1) := by
    calc _ ≤ ∑ _δ ∈ X, (d + 1) := sum_le_sum hcol
      _ = #X * (d + 1) := by rw [sum_const, smul_eq_mul]
  obtain ⟨w, hw⟩ : ∃ w, #X = w + d := ⟨#X - d, by omega⟩
  have hw2 : 2 * d ≤ w := by omega
  rw [hw, Nat.add_sub_cancel] at h1
  rw [hw] at h2
  have h3 : (2 * d + 4) * w ≤ #M * w := Nat.mul_le_mul_right _ hcard
  nlinarith
noncomputable def smallN (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (v : V) : Finset V :=
  (G.neighborFinset v).filter fun w => G.degree w ≤ d
noncomputable def Pset (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (u : V) : Finset (V × V) :=
  univ.filter fun p => G.degree p.1 ≤ d ∧ p.1 ≠ u ∧ G.Adj u p.2 ∧ G.Adj p.2 p.1
theorem mem_Pset {d : ℕ} {u : V} {p : V × V} :
    p ∈ Pset G d u ↔ G.degree p.1 ≤ d ∧ p.1 ≠ u ∧ G.Adj u p.2 ∧ G.Adj p.2 p.1 := by
  simp [Pset]
theorem ep_arith (m M : ℕ) (hM : M ≤ 2 * (m + 2) + 3) :
    (m + 1) + m * (m + 1) + (m + 1) * (m + 2) + (m + 2) + M * (m + 1) + M * (m + 2) + m ≤
      6 * (m + 2) ^ 2 + 3 * (m + 2) := by
  nlinarith
theorem endpoint_bound (hG : IsClassTwo G)
    (hcrit : ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).lineGraph.Colorable G.maxDegree)
    {d : ℕ} (hd : 2 ≤ d) (hΔ : 7 * d + 9 ≤ G.maxDegree) {c₀ : PEC G (Fin G.maxDegree)}
    {x y u : V} (hv₀ : Valid c₀ x y u) (hx : G.degree x ≤ d) :
    #(Pset G d u) ≤ 6 * d ^ 2 + 3 * d := by
  classical
  obtain ⟨c, M, hv, hM, hmax⟩ := exists_max_arms2 (d := d) hv₀
  have hd2 : 2 * d ≤ G.maxDegree := by omega
  obtain ⟨hux, huy, hyu'⟩ := hv.facts
  obtain ⟨hcm, α, hyu, hα⟩ := hv
  have hv : Valid c x y u := ⟨hcm, α, hyu, hα⟩
  have hMle : #M ≤ 2 * d + 3 := by
    by_contra h
    push Not at h
    obtain ⟨δ, hδx, hδα, P, hPM, hPc, hPδ⟩ :=
      avg_delta (by omega) hcm hyu' α hx (by omega) hM.1 (by omega)
    have hP := hM.mono hPM
    exact lw4_core hG hcrit hd (by omega) hx hcm hyu hα hP.1 hP.2 hPc hδx hδα hPδ
  have hxy : x ≠ y := hcm.adj.ne
  have hy : d < G.degree y := nbr_not_small hG hcrit hd2 hcm.adj hx
  have hins : ∀ (c' : PEC G (Fin G.maxDegree)) t z, Valid c' x y u →
      t ∉ M.image Prod.fst → z ∉ M.image Prod.snd →
      GoodM2 c' x y u d (insert (t, z) M) → False := by
    intro c' t z hv' ht hz hM'
    have := hmax c' _ hv' hM'
    rw [card_insert_of_notMem fun h => ht (mem_image.2 ⟨_, h, rfl⟩)] at this
    omega
  have harm : ∀ t z, t ∉ M.image Prod.fst → z ∉ M.image Prod.snd → Arm c x y u d t z → False := by
    intro t z ht hz ha
    refine hins c t z hv ht hz ⟨⟨fun p hp q hq hpq => ?_, fun p hp => ?_⟩, fun p hp q hq hpq => ?_⟩
    · rw [mem_insert] at hp hq
      have hfst : ∀ r ∈ M, r.1 ≠ t := fun r hr he => ht (mem_image.2 ⟨r, hr, he⟩)
      rcases hp with rfl | hp <;> rcases hq with rfl | hq
      · rfl
      · exact absurd hpq.symm (hfst q hq)
      · exact absurd hpq (hfst p hp)
      · exact hM.1.1 p hp q hq hpq
    · rw [mem_insert] at hp
      rcases hp with rfl | hp
      · exact ha
      · exact hM.1.2 p hp
    · rw [mem_insert] at hp hq
      have hsnd : ∀ r ∈ M, r.2 ≠ z := fun r hr he => hz (mem_image.2 ⟨r, hr, he⟩)
      rcases hp with rfl | hp <;> rcases hq with rfl | hq
      · rfl
      · exact absurd hpq.symm (hsnd q hq)
      · exact absurd hpq (hsnd p hp)
      · exact hM.2 p hp q hq hpq
  set B := univ \ (missing c x ∪ missing c y) with hBdef
  have hB : #B ≤ d - 2 := card_B hG hcm hx
  have hsN : ∀ v, #(smallN G d v) ≤ d - 1 := fun v => card_small_nbrs hG hcrit (by omega) hd2 v
  set NB := (G.neighborFinset u).filter fun z => z ≠ y ∧ ¬ InAcol c x y u z
  set C1 := (smallN G d y).image fun t => (t, y)
  set C2 := NB.biUnion fun z => (smallN G d z).image fun t => (t, z)
  set C3 := (smallN G d u).biUnion fun t => (G.neighborFinset t).image fun z => (t, z)
  set C4 := (G.neighborFinset x).image fun z => (x, z)
  set C5 := (M.image Prod.snd).biUnion fun z => (smallN G d z).image fun t => (t, z)
  set C6 := (M.image Prod.fst).biUnion fun t => (G.neighborFinset t).image fun z => (t, z)
  set Rem := (Pset G d u).filter fun p => p.2 ≠ y ∧ InAcol c x y u p.2 ∧ ¬ G.Adj u p.1 ∧
    p.1 ≠ x ∧ p.2 ∉ M.image Prod.snd ∧ p.1 ∉ M.image Prod.fst
  have hsub : Pset G d u ⊆ C1 ∪ C2 ∪ C3 ∪ C4 ∪ C5 ∪ C6 ∪ Rem := by
    intro p hp
    obtain ⟨hpd, hpu, hup, hpp⟩ := mem_Pset.1 hp
    simp only [mem_union]
    by_cases h1 : p.2 = y
    · left; left; left; left; left; left
      exact mem_image.2 ⟨p.1, by simp [smallN, h1 ▸ hpp, hpd], by rw [← h1]⟩
    by_cases h2 : InAcol c x y u p.2
    swap
    · left; left; left; left; left; right
      exact mem_biUnion.2 ⟨p.2, by simp [NB, hup, h1, h2], mem_image.2 ⟨p.1, by
        simp [smallN, hpp, hpd], rfl⟩⟩
    by_cases h3 : G.Adj u p.1
    · left; left; left; left; right
      exact mem_biUnion.2 ⟨p.1, by simp [smallN, h3, hpd], mem_image.2 ⟨p.2, by
        simp [hpp.symm], rfl⟩⟩
    by_cases h4 : p.1 = x
    · left; left; left; right
      exact mem_image.2 ⟨p.2, by simp [← h4, hpp.symm], by rw [← h4]⟩
    by_cases h5 : p.2 ∈ M.image Prod.snd
    · left; left; right
      exact mem_biUnion.2 ⟨p.2, h5, mem_image.2 ⟨p.1, by simp [smallN, hpp, hpd], rfl⟩⟩
    by_cases h6 : p.1 ∈ M.image Prod.fst
    · left; right
      exact mem_biUnion.2 ⟨p.1, h6, mem_image.2 ⟨p.2, by simp [hpp.symm], rfl⟩⟩
    · right
      exact mem_filter.2 ⟨hp, h1, h2, h3, h4, h5, h6⟩
  have hC1 : #C1 ≤ d - 1 := card_image_le.trans (hsN y)
  have hcol : ∀ v, G.Adj u v → ∃ θ, c.col u v = some θ := by
    intro v huv
    have h := hcm.total u v huv (by
      intro he; rcases Sym2.eq_iff.1 he with ⟨h1, -⟩ | ⟨h1, -⟩ <;> simp_all)
    obtain ⟨θ, hθ⟩ := Option.ne_none_iff_exists'.1 h
    exact ⟨θ, hθ⟩
  have hNB : #NB ≤ d - 2 := by
    have : #NB ≤ #(B.image some) := by
      refine card_le_card_of_injOn (fun v => c.col u v) (fun v hv => ?_) (fun v hv v' hv' he => ?_)
      · simp only [NB, coe_filter, Set.mem_ofPred_eq, mem_neighborFinset] at hv
        obtain ⟨θ, hθ⟩ := hcol v hv.1
        simp only [coe_image, Set.mem_image, mem_coe]
        refine ⟨θ, ?_, hθ.symm⟩
        rw [hBdef, mem_sdiff, ← inA_iff_mem]
        exact ⟨mem_univ _, fun h => hv.2.2 ⟨θ, hθ, h⟩⟩
      · simp only [NB, coe_filter, Set.mem_ofPred_eq, mem_neighborFinset] at hv hv'
        obtain ⟨θ, hθ⟩ := hcol v hv.1
        simp only at he
        rw [hθ] at he
        exact c.col_proper hθ he.symm
    have h2 := card_image_le (s := B) (f := some)
    omega
  have hC2 : #C2 ≤ (d - 2) * (d - 1) :=
    (card_biUnion_le_card_mul _ _ _ fun z _ => card_image_le.trans (hsN z)).trans
      (Nat.mul_le_mul_right _ hNB)
  have hC3 : #C3 ≤ (d - 1) * d := by
    refine (card_biUnion_le_card_mul _ _ _ fun t ht => card_image_le.trans ?_).trans
      (Nat.mul_le_mul_right _ (hsN u))
    rw [card_neighborFinset_eq_degree]; exact (mem_filter.1 ht).2
  have hC4 : #C4 ≤ d := card_image_le.trans (by rw [card_neighborFinset_eq_degree]; exact hx)
  have hC5 : #C5 ≤ #M * (d - 1) :=
    (card_biUnion_le_card_mul _ _ _ fun z _ => card_image_le.trans (hsN z)).trans
      (Nat.mul_le_mul_right _ card_image_le)
  have hC6 : #C6 ≤ #M * d := by
    refine (card_biUnion_le_card_mul _ _ _ fun t ht => card_image_le.trans ?_).trans
      (Nat.mul_le_mul_right _ card_image_le)
    obtain ⟨p, hp, rfl⟩ := mem_image.1 ht
    rw [card_neighborFinset_eq_degree]; exact (hM.1.2 p hp).small
  have hRem1 : ∀ p ∈ Rem, ∃ γ, c.col p.2 p.1 = some γ ∧ ¬ InA c x y γ := by
    intro p hp
    obtain ⟨hpP, h1, h2, h3, h4, h5, h6⟩ := mem_filter.1 hp
    obtain ⟨hpd, hpu, hup, hpp⟩ := mem_Pset.1 hpP
    have hpy : p.1 ≠ y := by rintro he; exact h3 (he ▸ hyu'.symm)
    obtain ⟨γ, hγ⟩ := col_of_adj hcm hpp h4 hpy
    exact ⟨γ, hγ, fun hA => harm p.1 p.2 h6 h5 ⟨hup, h1, hpp, hpd, h3, hpu, h4, h2, γ, hγ, hA⟩⟩
  have hRem : #Rem ≤ d - 2 := by
    refine le_trans ?_ hB
    refine card_le_card_of_injOn (fun p => (c.col p.2 p.1).getD α) (fun p hp => ?_)
      (fun p hp p' hp' he => ?_)
    · obtain ⟨γ, hγ, hγA⟩ := hRem1 p hp
      simp only [hγ, Option.getD_some, mem_coe]
      rw [hBdef, mem_sdiff, ← inA_iff_mem]; exact ⟨mem_univ _, hγA⟩
    · by_contra hne
      have hp1 := hp; have hp1' := hp'
      simp only [Rem, coe_filter, Set.mem_ofPred_eq] at hp1 hp1'
      obtain ⟨hpP, h1, h2, h3, h4, h5, h6⟩ := hp1
      obtain ⟨hpP', h1', h2', h3', h4', h5', h6'⟩ := hp1'
      obtain ⟨hpd, hpu, hup, hpp⟩ := mem_Pset.1 hpP
      obtain ⟨hpd', hpu', hup', hpp'⟩ := mem_Pset.1 hpP'
      obtain ⟨γ, hγ, hγA⟩ := hRem1 p hp
      obtain ⟨γ', hγ', hγA'⟩ := hRem1 p' hp'
      simp only [hγ, hγ', Option.getD_some] at he
      subst he
      have htt : p.1 ≠ p'.1 := by
        intro h
        apply hne
        have : p.2 = p'.2 := c.col_proper (by rw [c.col_symm, h] at hγ; exact hγ)
          (by rw [c.col_symm] at hγ'; exact hγ')
        exact Prod.ext h this
      have hpy : p.1 ≠ y := by rintro he; exact h3 (he ▸ hyu'.symm)
      have hpy' : p'.1 ≠ y := by rintro he; exact h3' (he ▸ hyu'.symm)
      set E : Finset (Option (Fin G.maxDegree)) := insert (some α) (insert (c.col u p.2)
        (insert (c.col u p'.2) ((M.image fun q => c.col q.2 q.1) ∪
          ((M.image Prod.snd).image fun z => c.col u z)))) with hEdef
      set E' := univ.filter fun δ : Fin G.maxDegree => some δ ∈ E
      have hE' : #E' ≤ #E := card_le_card_of_injOn some (fun δ hδ => by simpa [E'] using hδ)
        (fun a _ b _ h => Option.some_injective _ h)
      have hE : #E ≤ 3 + #M + #M := by
        rw [hEdef]
        have h1 := card_insert_le (some α) (insert (c.col u p.2)
          (insert (c.col u p'.2) ((M.image fun q => c.col q.2 q.1) ∪
            ((M.image Prod.snd).image fun z => c.col u z))))
        have h2 := card_insert_le (c.col u p.2)
          (insert (c.col u p'.2) ((M.image fun q => c.col q.2 q.1) ∪
            ((M.image Prod.snd).image fun z => c.col u z)))
        have h3 := card_insert_le (c.col u p'.2) ((M.image fun q => c.col q.2 q.1) ∪
            ((M.image Prod.snd).image fun z => c.col u z))
        have h4 := card_union_le (M.image fun q => c.col q.2 q.1)
            ((M.image Prod.snd).image fun z => c.col u z)
        have h5 : #(M.image fun q => c.col q.2 q.1) ≤ #M := card_image_le
        have h6 : #((M.image Prod.snd).image fun z => c.col u z) ≤ #M :=
          card_image_le.trans card_image_le
        omega
      have hP1 := card_present hcm h4 hpy
      have hP2 := card_present hcm h4' hpy'
      have hmx := card_missing_left hcm
      obtain ⟨δ, hδx, hδn⟩ := exists_mem_notMem_of_card_lt_card
        (s := (univ \ missing c p.1) ∪ (univ \ missing c p'.1) ∪ E') (t := missing c x) (by
          have h1 := card_union_le ((univ \ missing c p.1) ∪ (univ \ missing c p'.1)) E'
          have h2 := card_union_le (univ \ missing c p.1) (univ \ missing c p'.1)
          omega)
      simp only [mem_union, mem_sdiff, mem_univ, true_and, not_or, not_not, E', mem_filter] at hδn
      obtain ⟨⟨hδ1, hδ2⟩, hδE⟩ := hδn
      rw [mem_missing] at hδx hδ1 hδ2
      simp only [hEdef, mem_insert, mem_union, mem_image, not_or, not_exists, not_and] at hδE
      obtain ⟨hδα, hδz1, hδz2, hδM1, hδM2⟩ := hδE
      have key : ∀ q ∈ Rem, c.IsFree q.1 δ → c.col q.2 q.1 = some γ → c.col u q.2 ≠ some δ →
          ¬ (c.kempeGraph δ γ).Reachable x q.1 → False := by
        intro q hq hδq hqγ hδz hr
        obtain ⟨hqP, k1, k2, k3, k4, k5, k6⟩ := mem_filter.1 hq
        obtain ⟨hqd, hqu, huq, hqq⟩ := mem_Pset.1 hqP
        obtain ⟨c', hv', hM'⟩ := improve2 hG hv hM huq k1 hqq hqd k3 hqu k4 k2 k6 k5 hqγ
          (by obtain ⟨γ'', h'', hA''⟩ := hRem1 q hq; rw [hqγ] at h''; cases h''; exact hA'')
          hδx hδq hr (by rw [hyu]; exact fun h => hδα h.symm) hδz
          (fun r hr => ⟨fun h => hδM1 r hr h, fun h => hδM2 r.2 ⟨r, hr, rfl⟩ h⟩)
        exact hins c' q.1 q.2 hv' k6 k5 hM'
      by_cases hr1 : (c.kempeGraph δ γ).Reachable x p.1
      · refine key p' hp' hδ2 hγ' (fun h => hδz2 h.symm) fun hr2 => ?_
        exact not_three_linked c (α := δ) (β := γ) (Ne.symm h4) (Ne.symm h4') htt
          (Or.inl hδx) (Or.inl hδ1) (Or.inl hδ2) hr1 hr2
      · exact key p hp hδ1 hγ (fun h => hδz1 h.symm) hr1
  have u0 := card_le_card hsub
  have u1 := card_union_le (C1 ∪ C2 ∪ C3 ∪ C4 ∪ C5 ∪ C6) Rem
  have u2 := card_union_le (C1 ∪ C2 ∪ C3 ∪ C4 ∪ C5) C6
  have u3 := card_union_le (C1 ∪ C2 ∪ C3 ∪ C4) C5
  have u4 := card_union_le (C1 ∪ C2 ∪ C3) C4
  have u5 := card_union_le (C1 ∪ C2) C3
  have u6 := card_union_le C1 C2
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  have e1 : m + 2 - 1 = m + 1 := by omega
  have e2 : m + 2 - 2 = m := by omega
  rw [e1] at hC1 hC5; rw [e2, e1] at hC2; rw [e1] at hC3; rw [e2] at hRem
  have := ep_arith m #M hMle
  nlinarith
theorem trip_bound (hG : IsClassTwo G)
    (hcrit : ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).lineGraph.Colorable G.maxDegree)
    {D : ℕ} (hD : 2 ≤ D) (hΔ : 7 * D + 9 ≤ G.maxDegree) :
    ∑ t ∈ univ.filter (fun t => G.degree t ≤ D), G.degree t * (G.maxDegree + 1 - G.degree t) ≤
      Fintype.card V * (6 * D ^ 2 + 3 * D) := by
  classical
  have hex : ∀ t z, G.Adj t z → ∃ φ : PEC G (Fin G.maxDegree), IsColMinus φ t z :=
    fun t z h => exists_colMinus_of_colorable h (hcrit t z h)
  have : Nonempty (PEC G (Fin G.maxDegree)) := ⟨PEC.empty G _⟩
  choose! φ hφ using hex
  set Q : V × V → V → Prop := fun p w => G.degree p.1 ≤ D ∧ G.Adj p.1 p.2 ∧
    ∃ α, (φ p.1 p.2).IsFree p.1 α ∧ (φ p.1 p.2).col p.2 w = some α with hQ
  have hw : ∀ w, #((univ : Finset (V × V)).filter fun p => Q p w) ≤ 6 * D ^ 2 + 3 * D := by
    intro w
    rcases ((univ : Finset (V × V)).filter fun p => Q p w).eq_empty_or_nonempty with h0 | ⟨p₀, hp₀⟩
    · rw [h0, card_empty]; exact Nat.zero_le _
    obtain ⟨hd₀, hadj₀, α₀, hα₀, hw₀⟩ := (mem_filter.1 hp₀).2
    have hb := endpoint_bound hG hcrit hD hΔ (x := p₀.1) (y := p₀.2) (u := w)
      ⟨hφ _ _ hadj₀, α₀, hw₀, hα₀⟩ hd₀
    refine le_trans (card_le_card fun p hp => ?_) hb
    obtain ⟨hd, hadj, α, hα, hwα⟩ := (mem_filter.1 hp).2
    refine mem_Pset.2 ⟨hd, ?_, ((φ p.1 p.2).col_adj hwα).symm, hadj.symm⟩
    rintro rfl
    rw [PEC.col_symm, (hφ _ _ hadj).uncol] at hwα; cases hwα
  have hp : ∀ p : V × V, #((univ : Finset V).filter (Q p)) =
      if G.degree p.1 ≤ D ∧ G.Adj p.1 p.2 then G.maxDegree + 1 - G.degree p.1 else 0 := by
    intro p
    split_ifs with h
    · have hcm := hφ _ _ h.2
      have h1 := card_missing_left hcm
      rw [show G.maxDegree + 1 - G.degree p.1 = #(missing (φ p.1 p.2) p.1) by omega]
      refine Finset.card_bij (fun w _ => ((φ p.1 p.2).col p.2 w).getD ⟨0, by omega⟩) ?_ ?_ ?_
      · intro w hw
        obtain ⟨-, -, α, hα, hwα⟩ := (mem_filter.1 hw).2
        simp only [hwα, Option.getD_some]; exact mem_missing.2 hα
      · intro w hw w' hw' he
        obtain ⟨-, -, α, hα, hwα⟩ := (mem_filter.1 hw).2
        obtain ⟨-, -, α', hα', hwα'⟩ := (mem_filter.1 hw').2
        simp only [hwα, hwα', Option.getD_some] at he
        subst he
        exact (φ p.1 p.2).col_proper hwα hwα'
      · intro α hα
        have hnz : ¬ (φ p.1 p.2).IsFree p.2 α := fun hz => hole_disjoint hG hcm (mem_missing.1 hα) hz
        unfold PEC.IsFree at hnz
        push Not at hnz
        obtain ⟨w, hwα⟩ := hnz
        exact ⟨w, mem_filter.2 ⟨mem_univ _, h.1, h.2, α, mem_missing.1 hα, hwα⟩,
          by simp [hwα]⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro w _ hq
      exact h ⟨hq.1, hq.2.1⟩
  have hswap : ∑ w : V, #((univ : Finset (V × V)).filter fun p => Q p w) =
      ∑ p : V × V, #((univ : Finset V).filter (Q p)) :=
    sum_card_filter_comm (univ : Finset V) (univ : Finset (V × V)) (fun w p => Q p w)
  have hsum : ∑ p : V × V, #((univ : Finset V).filter (Q p)) =
      ∑ t ∈ univ.filter (fun t => G.degree t ≤ D), G.degree t * (G.maxDegree + 1 - G.degree t) := by
    simp only [hp]
    rw [Fintype.sum_prod_type, ← sum_filter_add_sum_filter_not univ (fun t => G.degree t ≤ D)]
    have h0 : ∑ t ∈ univ.filter (fun t => ¬ G.degree t ≤ D), ∑ z : V,
        (if G.degree (t, z).1 ≤ D ∧ G.Adj (t, z).1 (t, z).2 then
          G.maxDegree + 1 - G.degree (t, z).1 else 0) = 0 :=
      sum_eq_zero fun t ht => sum_eq_zero fun z _ => by
        rw [if_neg fun h => (mem_filter.1 ht).2 h.1]
    rw [h0, add_zero]
    refine sum_congr rfl fun t ht => ?_
    have htD := (mem_filter.1 ht).2
    simp only [htD, true_and]
    rw [← sum_filter, Finset.sum_const_nat (m := G.maxDegree + 1 - G.degree t) (fun z _ => rfl)]
    congr 1
    rw [← card_neighborFinset_eq_degree]
    congr 1; ext z; simp
  rw [← hsum, ← hswap]
  calc ∑ w : V, #((univ : Finset (V × V)).filter fun p => Q p w) ≤ ∑ _w : V, (6 * D ^ 2 + 3 * D) :=
        sum_le_sum fun w _ => hw w
    _ = Fintype.card V * (6 * D ^ 2 + 3 * D) := by simp
theorem low_count12 (hG : IsClassTwo G)
    (hcrit : ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).lineGraph.Colorable G.maxDegree)
    (hdeg : ∀ v, 2 ≤ G.degree v) (D : ℕ) (hD1 : 1 ≤ D) (hΔ : 7 * D + 9 ≤ G.maxDegree) :
    #((univ : Finset V).filter fun t => G.degree t ≤ D) * (G.maxDegree + 1 - D) ≤
      12 * D * Fintype.card V := by
  classical
  set n := Fintype.card V
  set Δ' : ℕ := G.maxDegree + 1 - D with hΔ'
  have hΔ'0 : (0 : ℝ) < Δ' := by
    have : 0 < Δ' := by omega
    exact_mod_cast this
  let N : ℕ → ℝ := fun j => (#((univ : Finset V).filter fun t => G.degree t ≤ j) : ℝ)
  let F : ℕ → ℝ := fun j => ∑ t ∈ (univ : Finset V).filter (fun t => G.degree t ≤ j), (G.degree t : ℝ)
  have hF0 : ∀ j, 0 ≤ F j := fun j => sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hFj : ∀ j, 2 ≤ j → j ≤ D → F j * Δ' ≤ (6 * (j : ℝ) ^ 2 + 3 * j) * n := by
    intro j hj2 hjD
    have htrip := trip_bound hG hcrit hj2 (by omega : 7 * j + 9 ≤ G.maxDegree)
    have h1 : ∑ t ∈ (univ : Finset V).filter (fun t => G.degree t ≤ j), G.degree t * Δ' ≤
        ∑ t ∈ (univ : Finset V).filter (fun t => G.degree t ≤ j),
          G.degree t * (G.maxDegree + 1 - G.degree t) :=
      sum_le_sum fun t ht => Nat.mul_le_mul_left _ (by have := (mem_filter.1 ht).2; omega)
    have h2 : ((∑ t ∈ (univ : Finset V).filter (fun t => G.degree t ≤ j), G.degree t * Δ' : ℕ) : ℝ) ≤
        ((n * (6 * j ^ 2 + 3 * j) : ℕ) : ℝ) := by exact_mod_cast h1.trans htrip
    push_cast at h2
    simp only [F, sum_mul]
    linarith
  have hF1 : F 1 = 0 := sum_eq_zero fun t ht => by
    have := (mem_filter.1 ht).2; have := hdeg t; omega
  have hN1 : N 1 = 0 := by
    simp only [N, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    intro t _ h; have := hdeg t; omega
  have hstep : ∀ j, 1 ≤ j → N (j + 1) - F (j + 1) / (j + 1 : ℕ) = N j - F j / j + F j / (j * (j + 1)) := by
    intro j hj
    set c : ℝ := (((univ : Finset V).filter fun t => G.degree t = j + 1).card : ℝ) with hc
    have hN : N (j + 1) = N j + c := by
      simp only [N, hc]
      rw [← Nat.cast_add, ← card_union_of_disjoint]
      · congr 2; ext t; simp only [mem_filter, mem_univ, true_and, mem_union]; omega
      · rw [Finset.disjoint_left]; intro t h1 h2; simp only [mem_filter] at h1 h2; omega
    have hF : F (j + 1) = F j + (j + 1) * c := by
      simp only [F, hc]
      have : (univ : Finset V).filter (fun t => G.degree t ≤ j + 1) =
          (univ.filter fun t => G.degree t ≤ j) ∪ (univ.filter fun t => G.degree t = j + 1) := by
        ext t; simp only [mem_filter, mem_univ, true_and, mem_union]; omega
      rw [this, sum_union]
      · congr 1
        rw [sum_congr rfl fun t ht => by rw [(mem_filter.1 ht).2]]
        rw [sum_const, nsmul_eq_mul]; push_cast; ring
      · rw [Finset.disjoint_left]; intro t h1 h2; simp only [mem_filter] at h1 h2; omega
    rw [hN, hF]
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    push_cast
    field_simp
    ring
  have hpot : ∀ j, 1 ≤ j → j ≤ D → (N j - F j / j) * Δ' ≤ 6 * ((j : ℝ) - 1) * n := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; rw [hN1, hF1]; simp
    | succ j hj ih =>
      intro hjD
      have ih' := ih (by omega)
      rw [hstep j hj]
      have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
      have hinc : F j / (j * (j + 1)) * Δ' ≤ 6 * n := by
        rcases Nat.lt_or_ge j 2 with hj2 | hj2
        · have : j = 1 := by omega
          subst this; rw [hF1]; simp
        · have h := hFj j hj2 (by omega)
          have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
      push_cast
      nlinarith
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD1
  have hfin : N D * Δ' ≤ (12 * D - 3) * n := by
    have h1 := hpot D hD1 le_rfl
    have h2 : F D / D * Δ' ≤ (6 * D + 3) * n := by
      rcases Nat.lt_or_ge D 2 with hD2 | hD2
      · have : D = 1 := by omega
        subst this; rw [hF1]; simp; positivity
      · have h := hFj D hD2 le_rfl
        rw [div_mul_eq_mul_div, div_le_iff₀ hD0]
        nlinarith
    have : N D * Δ' = (N D - F D / D) * Δ' + F D / D * Δ' := by ring
    nlinarith
  have hfinal : (N D * Δ' : ℝ) ≤ 12 * (D : ℝ) * n := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith
  have : ((#((univ : Finset V).filter fun t => G.degree t ≤ D) * Δ' : ℕ) : ℝ) ≤ ((12 * D * n : ℕ) : ℝ) := by
    push_cast; exact hfinal
  exact_mod_cast this
end Caochen.Q4
end
/-
Fourth-power Cao-Chen (ASTRA-BREAK8 section 4, VERIFY-BREAK8-3), part 2: the upper middle with
the triple counting.

Part of the h25 clean-room Cao-Chen formalisation (bespoke code, Apache-2.0 compatible).
-/
section
namespace Caochen.Q4
open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset Overfull Caochen
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
def pairsOff {k : ℕ} (α θ : ℕ → Fin k) (n j : ℕ) : Finset (Fin k) :=
  ((range n).erase j).image α ∪ ((range n).erase j).image θ
theorem switch_iter_agree {k : ℕ} (c : PEC G (Fin k)) (x : V) (T : Finset (Fin k)) (Z : Finset V)
    (hZ : ∀ z ∈ Z, GoodRow c T x z) (α θ : ℕ → Fin k) (n : ℕ)
    (hT : ∀ i < n, α i ∉ T ∧ θ i ∉ T)
    (hdisj : ∀ i < n, ∀ j < n, i ≠ j → α i ≠ α j ∧ θ i ≠ θ j ∧ α i ≠ θ j) :
    ∃ c' : PEC G (Fin k), (∀ v, c'.col x v = c.col x v) ∧
      AgreeOff ((range n).image α ∪ (range n).image θ) c c' ∧ (∀ z ∈ Z, GoodRow c' T x z) ∧
      ∀ j < n, AgreeOff (pairsOff α θ n j) (kempeSwapCompl c (α j) (θ j) x) c' := by
  induction n with
  | zero => exact ⟨c, fun _ => rfl, AgreeOff.refl _ _, hZ, fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨c', hx', hag', hZ', hsingle⟩ := ih (fun i hi => hT i (by omega))
      (fun i hi j hj hij => hdisj i (by omega) j (by omega) hij)
    set U := (range n).image α ∪ (range n).image θ
    have hαU : α n ∉ U := by
      simp only [U, mem_union, mem_image, mem_range, not_or, not_exists, not_and]
      exact ⟨fun i hi h => (hdisj i (by omega) n (by omega) (by omega)).1 h,
        fun i hi h => (hdisj n (by omega) i (by omega) (by omega)).2.2 h.symm⟩
    have hθU : θ n ∉ U := by
      simp only [U, mem_union, mem_image, mem_range, not_or, not_exists, not_and]
      exact ⟨fun i hi h => (hdisj i (by omega) n (by omega) (by omega)).2.2 h,
        fun i hi h => (hdisj i (by omega) n (by omega) (by omega)).2.1 h⟩
    have hsw := agreeOff_kempeSwapCompl c' (α n) (θ n) x
    refine ⟨kempeSwapCompl c' (α n) (θ n) x, fun v => ?_, ?_, ?_, ?_⟩
    · rw [kempeSwapCompl_col_of_reachable c' _ _ (Reachable.refl x) v]; exact hx' v
    · refine (hag'.mono ?_).trans (hsw.mono ?_)
      · intro γ; simp only [U, mem_union, mem_image, mem_range]
        rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
        · exact Or.inl ⟨i, by omega, rfl⟩
        · exact Or.inr ⟨i, by omega, rfl⟩
      · intro γ; simp only [mem_insert, mem_singleton, mem_union, mem_image, mem_range]
        rintro (rfl | rfl)
        · exact Or.inl ⟨n, by omega, rfl⟩
        · exact Or.inr ⟨n, by omega, rfl⟩
    · intro z hz
      obtain ⟨ψ, hψ, hag⟩ := hZ' z hz
      exact ⟨kempeSwapCompl ψ (α n) (θ n) x, hψ.kempeSwapCompl _ _ _,
        hag.kempeSwapCompl (hT n (by omega)).1 (hT n (by omega)).2 x⟩
    · intro j hj
      by_cases hjn : j = n
      · subst hjn
        refine (hag'.kempeSwapCompl hαU hθU x).mono ?_
        intro γ; simp only [U, pairsOff, mem_union, mem_image, mem_range, mem_erase]
        rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
        · exact Or.inl ⟨i, ⟨by omega, by omega⟩, rfl⟩
        · exact Or.inr ⟨i, ⟨by omega, by omega⟩, rfl⟩
      · refine ((hsingle j (by omega)).mono ?_).trans (hsw.mono ?_)
        · intro γ; simp only [pairsOff, mem_union, mem_image, mem_range, mem_erase]
          rintro (⟨i, ⟨hij, hi⟩, rfl⟩ | ⟨i, ⟨hij, hi⟩, rfl⟩)
          · exact Or.inl ⟨i, ⟨hij, by omega⟩, rfl⟩
          · exact Or.inr ⟨i, ⟨hij, by omega⟩, rfl⟩
        · intro γ; simp only [pairsOff, mem_insert, mem_singleton, mem_union, mem_image,
            mem_range, mem_erase]
          rintro (rfl | rfl)
          · exact Or.inl ⟨n, ⟨fun h => hjn h.symm, by omega⟩, rfl⟩
          · exact Or.inr ⟨n, ⟨fun h => hjn h.symm, by omega⟩, rfl⟩
theorem fan_contra (hG : IsClassTwo G) {ρ q : ℝ} (hq : q = (1 - ρ) * G.maxDegree)
    {c : PEC G (Fin G.maxDegree)} {x y : V} (hcm : IsColMinus c x y) (hx : (G.degree x : ℝ) < q)
    {T : Finset (Fin G.maxDegree)} {z : V} (hgood : GoodRow c T x z) (n : ℕ)
    (hn : 1 ≤ ((n : ℝ) + 1) * ρ) (a θ β : ℕ → Fin G.maxDegree) (t : ℕ → V)
    (hT : ∀ j < n, a j ∉ T ∧ θ j ∉ T ∧ β j ∉ T)
    (hdisj : ∀ i < n, ∀ j < n, i ≠ j → a i ≠ a j ∧ θ i ≠ θ j ∧ β i ≠ β j ∧ a i ≠ θ j ∧
      a i ≠ β j ∧ θ i ≠ β j)
    (hdist : ∀ j < n, a j ≠ β j ∧ θ j ≠ β j)
    (hcol : ∀ j < n, c.col z (t j) = some (β j))
    (hlow : ∀ j < n, (G.degree (t j) : ℝ) < q) (htx : ∀ j < n, t j ≠ x)
    (ha : ∀ j < n, c.IsFree x (a j))
    (h2 : ∀ j < n, ¬ ((kempeSwapCompl c (a j) (θ j) x).kempeGraph (a j) (β j)).Reachable x (t j)) :
    False := by
  obtain ⟨c', hc'x, hagU, hZ', hsingle⟩ := switch_iter_agree c x T {z}
    (fun z' hz' => by rw [mem_singleton] at hz'; subst hz'; exact hgood) a θ n
    (fun i hi => ⟨(hT i hi).1, (hT i hi).2.1⟩)
    (fun i hi j hj hij => ⟨(hdisj i hi j hj hij).1, (hdisj i hi j hj hij).2.1,
      (hdisj i hi j hj hij).2.2.2.1⟩)
  have hβU : ∀ j < n, β j ∉ (range n).image a ∪ (range n).image θ := by
    intro j hj
    simp only [mem_union, mem_image, mem_range, not_or, not_exists, not_and]
    refine ⟨fun i hi h => ?_, fun i hi h => ?_⟩
    · by_cases hij : i = j
      · subst hij; exact (hdist i hi).1 h
      · exact (hdisj i hi j hj hij).2.2.2.2.1 h
    · by_cases hij : i = j
      · subst hij; exact (hdist i hi).2 h
      · exact (hdisj i hi j hj hij).2.2.2.2.2 h
  have hcol' : ∀ j < n, c'.col z (t j) = some (β j) := fun j hj =>
    (hagU z (t j) _ (hβU j hj)).1 (hcol j hj)
  have hoff : ∀ j < n, a j ∉ pairsOff a θ n j ∧ β j ∉ pairsOff a θ n j := by
    intro j hj
    simp only [pairsOff, mem_union, mem_image, mem_range, mem_erase, not_or, not_exists, not_and]
    refine ⟨⟨fun i hi h => (hdisj i hi.2 j hj hi.1).1 h, fun i hi h =>
      (hdisj j hj i hi.2 (Ne.symm hi.1)).2.2.2.1 h.symm⟩,
      ⟨fun i hi h => (hdisj i hi.2 j hj hi.1).2.2.2.2.1 h,
        fun i hi h => (hdisj i hi.2 j hj hi.1).2.2.2.2.2 h⟩⟩
  have hunbl : ∀ j < n, ¬ (c'.kempeGraph (a j) (β j)).Reachable (t j) x := by
    intro j hj hr
    rw [← (hsingle j hj).kempeGraph_eq (hoff j hj).1 (hoff j hj).2] at hr
    exact h2 j hj hr.symm
  obtain ⟨ψ, hψ, hagψ⟩ := hZ' z (mem_singleton_self z)
  have haT : ∀ j < n, a j ∉ T := fun j hj => (hT j hj).1
  obtain ⟨ψ', hψ', hψ'x, -, hψ'col⟩ := fan_build hψ hagψ a β t n haT
    (fun j hj => (hT j hj).2.2)
    (fun i hi j hj hij => ⟨(hdisj i hi j hj hij).1, (hdisj i hi j hj hij).2.2.1,
      (hdisj i hi j hj hij).2.2.2.2.1⟩) hcol' hunbl
  have htinj : ∀ i < n, ∀ j < n, t i = t j → i = j := by
    intro i hi j hj h
    by_contra hij
    have h1 := hcol i hi
    rw [h, hcol j hj] at h1
    exact (hdisj i hi j hj hij).2.2.1 (Option.some_injective _ h1).symm
  set W := (range n).image t
  have hxW : x ∉ W := by
    simp only [W, mem_image, mem_range, not_exists, not_and]
    exact fun i hi h => htx i hi h
  have hc'free : ∀ j < n, c'.IsFree x (a j) := fun j hj =>
    (isFree_iff_of_col_eq hc'x (a j)).2 (ha j hj)
  have hW : ∀ w ∈ W, ∃ γ, ψ'.col z w = some γ ∧ ψ'.IsFree x γ := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hw
    rw [mem_range] at hi
    refine ⟨a i, hψ'col i hi, ?_⟩
    rw [isFree_iff_of_col_eq hψ'x]
    exact (hagψ.isFree_iff (haT i hi) x).1 (hc'free i hi)
  have hstar := star_multifan_bound hG hψ'.symm W hxW hW
  have hWcard : #W = n := by
    rw [card_image_of_injOn, card_range]
    intro i hi j hj h; exact htinj i (mem_range.1 hi) j (mem_range.1 hj) h
  have hWm : ∀ w ∈ W, ρ * G.maxDegree < #(missing ψ' w) := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hw
    exact low_card_missing' hq hψ' (hlow i (mem_range.1 hi))
  have hxm' := low_card_missing_left hq hψ' hx
  have hsumW : (n : ℝ) * (ρ * G.maxDegree) ≤ ∑ w ∈ W, (#(missing ψ' w) : ℝ) := by
    rw [← hWcard, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun w hw => (hWm w hw).le
  have hstar' : (#(missing ψ' z) : ℝ) + #(missing ψ' x) + ∑ w ∈ W, (#(missing ψ' w) : ℝ) ≤
      G.maxDegree := by exact_mod_cast hstar
  have : (0 : ℝ) ≤ #(missing ψ' z) := Nat.cast_nonneg _
  have hΔ0 : (0 : ℝ) ≤ G.maxDegree := Nat.cast_nonneg _
  have : (G.maxDegree : ℝ) ≤ ((n : ℝ) + 1) * ρ * G.maxDegree := by nlinarith
  nlinarith
noncomputable def ecol {k : ℕ} (c : PEC G (Fin k)) (d0 : Fin k) (z t : V) : Fin k :=
  (c.col z t).getD d0
noncomputable def col3 {k : ℕ} (c : PEC G (Fin k)) (d0 : Fin k) (z : V) (p : V × Fin k × Fin k) :
    Finset (Fin k) :=
  {p.2.1, p.2.2, ecol c d0 z p.1}
def Succ {k : ℕ} (c : PEC G (Fin k)) (d0 : Fin k) (x z : V) (T : Finset (Fin k)) (S : Finset V)
    (p : V × Fin k × Fin k) : Prop :=
  p.1 ∈ S ∧ c.IsFree x p.2.1 ∧ c.IsFree p.1 p.2.2 ∧ p.2.1 ∉ T ∧ p.2.2 ∉ T ∧ p.2.1 ≠ p.2.2 ∧
    p.2.1 ≠ ecol c d0 z p.1 ∧ ¬ (c.kempeGraph p.2.1 p.2.2).Reachable x p.1 ∧
    ¬ ((kempeSwapCompl c p.2.1 p.2.2 x).kempeGraph p.2.1 (ecol c d0 z p.1)).Reachable x p.1
theorem row_family (hG : IsClassTwo G) {ρ q : ℝ} (hq : q = (1 - ρ) * G.maxDegree)
    {c : PEC G (Fin G.maxDegree)} {x y : V} (hcm : IsColMinus c x y) (hx : (G.degree x : ℝ) < q)
    {T : Finset (Fin G.maxDegree)} {z : V} (hgood : GoodRow c T x z) (S : Finset V)
    (hS : ∀ t ∈ S, t ≠ x ∧ (G.degree t : ℝ) < q ∧ ∃ β, c.col z t = some β ∧ β ∉ T)
    (n : ℕ) (hn : 1 ≤ ((n : ℝ) + 1) * ρ) (d0 : Fin G.maxDegree) :
    ∃ R : Finset (Fin G.maxDegree), #R ≤ 3 * (n - 1) ∧
      ∀ p, Succ c d0 x z T S p → ¬ Disjoint (col3 c d0 z p) R := by
  classical
  set Fam := (univ : Finset (V × Fin G.maxDegree × Fin G.maxDegree)).powerset.filter fun F =>
    (∀ p ∈ F, Succ c d0 x z T S p) ∧
      ∀ p ∈ F, ∀ p' ∈ F, p ≠ p' → Disjoint (col3 c d0 z p) (col3 c d0 z p') with hFam
  have hne : Fam.Nonempty := ⟨∅, by simp [hFam]⟩
  obtain ⟨F, hF, hmax⟩ := exists_max_image Fam (fun F => #F) hne
  simp only [hFam, mem_filter, mem_powerset] at hF
  obtain ⟨-, hFs, hFd⟩ := hF
  have hecol : ∀ p : V × Fin G.maxDegree × Fin G.maxDegree, p.1 ∈ S → c.col z p.1 = some (ecol c d0 z p.1) ∧ ecol c d0 z p.1 ∉ T := by
    intro p hp
    obtain ⟨-, -, β, hβ, hβT⟩ := hS p.1 hp
    simp only [ecol, hβ, Option.getD_some]; exact ⟨trivial, hβT⟩
  have hlt : #F < n ∨ n = 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hnF, hn0⟩ := hcon
    set e := F.equivFin
    obtain ⟨p0⟩ : Nonempty (V × Fin G.maxDegree × Fin G.maxDegree) := ⟨(x, d0, d0)⟩
    set f : ℕ → V × Fin G.maxDegree × Fin G.maxDegree := fun j =>
      if h : j < #F then (e.symm ⟨j, h⟩ : V × Fin G.maxDegree × Fin G.maxDegree) else p0 with hf
    have hfF : ∀ j < n, f j ∈ F := fun j hj => by
      simp only [hf, dif_pos (show j < #F by omega)]; exact (e.symm _).2
    have hfinj : ∀ i < n, ∀ j < n, i ≠ j → f i ≠ f j := by
      intro i hi j hj hij h
      simp only [hf, dif_pos (show i < #F by omega), dif_pos (show j < #F by omega)] at h
      have := e.symm.injective (Subtype.ext h)
      exact hij (by simpa using this)
    have hsucc : ∀ j < n, Succ c d0 x z T S (f j) := fun j hj => hFs _ (hfF j hj)
    have hdj : ∀ i < n, ∀ j < n, i ≠ j → Disjoint (col3 c d0 z (f i)) (col3 c d0 z (f j)) :=
      fun i hi j hj hij => hFd _ (hfF i hi) _ (hfF j hj) (hfinj i hi j hj hij)
    have hmem : ∀ j, (f j).2.1 ∈ col3 c d0 z (f j) ∧ (f j).2.2 ∈ col3 c d0 z (f j) ∧
        ecol c d0 z (f j).1 ∈ col3 c d0 z (f j) := fun j => by simp [col3]
    have hne' : ∀ i < n, ∀ j < n, i ≠ j → ∀ u v, u ∈ col3 c d0 z (f i) →
        v ∈ col3 c d0 z (f j) → u ≠ v := by
      intro i hi j hj hij u v hu hv huv
      subst huv
      exact disjoint_left.1 (hdj i hi j hj hij) hu hv
    refine fan_contra hG hq hcm hx hgood n hn (fun j => (f j).2.1) (fun j => (f j).2.2)
      (fun j => ecol c d0 z (f j).1) (fun j => (f j).1) (fun j hj => ?_)
      (fun i hi j hj hij => ?_) (fun j hj => ?_) (fun j hj => (hecol _ (hsucc j hj).1).1)
      (fun j hj => (hS _ (hsucc j hj).1).2.1) (fun j hj => (hS _ (hsucc j hj).1).1)
      (fun j hj => (hsucc j hj).2.1) (fun j hj => (hsucc j hj).2.2.2.2.2.2.2.2)
    · exact ⟨(hsucc j hj).2.2.2.1, (hsucc j hj).2.2.2.2.1, (hecol _ (hsucc j hj).1).2⟩
    · have h := hne' i hi j hj hij
      exact ⟨h _ _ (hmem i).1 (hmem j).1, h _ _ (hmem i).2.1 (hmem j).2.1,
        h _ _ (hmem i).2.2 (hmem j).2.2, h _ _ (hmem i).1 (hmem j).2.1,
        h _ _ (hmem i).1 (hmem j).2.2, h _ _ (hmem i).2.1 (hmem j).2.2⟩
    · refine ⟨(hsucc j hj).2.2.2.2.2.2.1, fun h => ?_⟩
      have h1 := (hecol _ (hsucc j hj).1).1
      rw [← h] at h1
      exact (hsucc j hj).2.2.1 z (by rw [c.col_symm]; exact h1)
  refine ⟨F.biUnion (col3 c d0 z), ?_, fun p hp hdis => ?_⟩
  · refine card_biUnion_le.trans ?_
    have h3 : ∀ p ∈ F, #(col3 c d0 z p) ≤ 3 := fun p _ => card_le_three
    have := sum_le_sum h3
    rw [sum_const, smul_eq_mul] at this
    rcases hlt with h | h
    · have : #F ≤ n - 1 := by omega
      nlinarith
    · subst h
      have : F = ∅ := by
        by_contra hF0
        obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.2 hF0
        exact fan_contra hG hq hcm hx hgood 0 hn (fun _ => d0) (fun _ => d0) (fun _ => d0)
          (fun _ => x) (fun j hj => by omega) (fun i hi => by omega) (fun j hj => by omega)
          (fun j hj => by omega) (fun j hj => by omega) (fun j hj => by omega)
          (fun j hj => by omega) (fun j hj => by omega)
      subst this; simp
  · have hpF : p ∉ F := by
      intro hpF
      have : p.2.1 ∈ F.biUnion (col3 c d0 z) := mem_biUnion.2 ⟨p, hpF, by simp [col3]⟩
      exact disjoint_left.1 hdis (by simp [col3]) this
    have hins : insert p F ∈ Fam := by
      simp only [hFam, mem_filter, mem_powerset]
      refine ⟨subset_univ _, fun p' hp' => ?_, fun p1 h1 p2 h2 h12 => ?_⟩
      · rw [mem_insert] at hp'
        rcases hp' with rfl | hp'
        · exact hp
        · exact hFs p' hp'
      · rw [mem_insert] at h1 h2
        have hsub : ∀ p' ∈ F, col3 c d0 z p' ⊆ F.biUnion (col3 c d0 z) :=
          fun p' hp' => subset_biUnion_of_mem _ hp'
        rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
        · exact absurd rfl h12
        · exact Disjoint.mono_right (hsub p2 h2) hdis
        · exact (Disjoint.mono_right (hsub p1 h1) hdis).symm
        · exact hFd p1 h1 p2 h2 h12
    have := hmax _ hins
    rw [card_insert_of_notMem hpF] at this
    omega
def Good3 {k : ℕ} (c : PEC G (Fin k)) (T R : Finset (Fin k)) (β : V → Fin k) (t : V)
    (a θ : Fin k) : Prop :=
  β t ∉ R ∧ a ∉ T ∧ a ∉ R ∧ a ≠ β t ∧ c.IsFree t θ ∧ θ ∉ T ∧ θ ∉ R ∧ θ ≠ a
open Classical in
theorem um_count {c : PEC G (Fin G.maxDegree)} {x : V} (d0 : Fin G.maxDegree) (Z : Finset V)
    (Tf R : V → Finset (Fin G.maxDegree)) (S : V → Finset V)
    (hS : ∀ z ∈ Z, ∀ t ∈ S z, t ≠ x ∧ c.col z t = some (ecol c d0 z t))
    (hR : ∀ z ∈ Z, ∀ p, Succ c d0 x z (Tf z) (S z) p → ¬ Disjoint (col3 c d0 z p) (R z)) :
    ∑ z ∈ Z, ∑ t ∈ S z, ∑ a ∈ missing c x,
        #((univ : Finset (Fin G.maxDegree)).filter fun θ => Good3 c (Tf z) (R z) (ecol c d0 z) t a θ) ≤
      #Z * #(missing c x) * G.maxDegree + #(missing c x) * G.maxDegree * G.maxDegree := by
  set A := missing c x
  set far : Fin G.maxDegree → Fin G.maxDegree → Finset V := fun a θ =>
    univ.filter fun t => t ≠ x ∧ c.IsFree t θ ∧ (c.kempeGraph a θ).Reachable x t with hfar
  set K : Fin G.maxDegree → Fin G.maxDegree → PEC G (Fin G.maxDegree) := fun a θ =>
    kempeSwapCompl c a θ x with hK
  set Bl : Fin G.maxDegree → Fin G.maxDegree → V → Finset V := fun a θ z =>
    ((S z).filter fun t => (K a θ).IsFree t a).filter fun t =>
      ∃ β, (K a θ).col z t = some β ∧ ((K a θ).kempeGraph a β).Reachable x t with hBl
  have hfar1 : ∀ a ∈ A, ∀ θ, #(far a θ) ≤ 1 := by
    intro a ha θ
    rw [card_le_one]
    intro u hu v hv
    simp only [hfar, mem_filter, mem_univ, true_and] at hu hv
    by_contra huv
    exact not_three_linked c hu.1.symm hv.1.symm huv (Or.inl (mem_missing.1 ha))
      (Or.inr hu.2.1) (Or.inr hv.2.1) hu.2.2 hv.2.2
  have hKx : ∀ a θ, ∀ v, (K a θ).col x v = c.col x v := fun a θ v =>
    kempeSwapCompl_col_of_reachable c a θ (Reachable.refl x) v
  have hBl1 : ∀ a ∈ A, ∀ θ, ∑ z ∈ Z, #(Bl a θ z) ≤ G.maxDegree := by
    intro a ha θ
    have hxa : (K a θ).IsFree x a := (isFree_iff_of_col_eq (hKx a θ) a).2 (mem_missing.1 ha)
    exact card_blocked_le (K a θ) x Z (fun z => (S z).filter fun t => (K a θ).IsFree t a) a hxa
      (fun z hz t ht => ⟨(hS z hz t (mem_filter.1 ht).1).1, (mem_filter.1 ht).2⟩)
  have hsplit : ∀ z ∈ Z, ∀ t ∈ S z, ∀ a ∈ A,
      #((univ : Finset (Fin G.maxDegree)).filter fun θ => Good3 c (Tf z) (R z) (ecol c d0 z) t a θ) ≤
        #((univ : Finset (Fin G.maxDegree)).filter fun θ => t ∈ far a θ) +
          #((univ : Finset (Fin G.maxDegree)).filter fun θ => t ∈ Bl a θ z) := by
    intro z hz t ht a ha
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro θ hθ
    simp only [mem_filter, mem_univ, true_and] at hθ
    obtain ⟨hβR, haT, haR, haβ, hθt, hθT, hθR, hθa⟩ := hθ
    obtain ⟨htx, hcol⟩ := hS z hz t ht
    have hns : ¬ Succ c d0 x z (Tf z) (S z) (t, a, θ) := by
      intro hsucc
      apply hR z hz _ hsucc
      simp only [col3]
      rw [Finset.disjoint_left]
      intro γ hγ
      simp only [mem_insert, mem_singleton] at hγ
      rcases hγ with rfl | rfl | rfl
      · exact haR
      · exact hθR
      · exact hβR
    simp only [Succ, not_and, not_not] at hns
    have hr := hns ht (mem_missing.1 ha) hθt haT hθT (Ne.symm hθa) haβ
    simp only [mem_union, mem_filter, mem_univ, true_and]
    by_cases h1 : (c.kempeGraph a θ).Reachable x t
    · left; simp only [hfar, mem_filter, mem_univ, true_and]; exact ⟨htx, hθt, h1⟩
    · right
      have hβa : ecol c d0 z t ≠ a := Ne.symm haβ
      have hβθ : ecol c d0 z t ≠ θ := by
        intro h; rw [h] at hcol; exact hθt z (by rw [c.col_symm]; exact hcol)
      have hKcol : (K a θ).col z t = some (ecol c d0 z t) :=
        (agreeOff_kempeSwapCompl c a θ x z t _ (by simp [hβa, hβθ])).1 hcol
      simp only [hBl, mem_filter]
      exact ⟨⟨ht, kempeSwapCompl_isFree_swap c h1 hθt⟩, ecol c d0 z t, hKcol, hr h1⟩
  have hsum1 : ∑ z ∈ Z, ∑ t ∈ S z, ∑ a ∈ A,
      #((univ : Finset (Fin G.maxDegree)).filter fun θ => t ∈ far a θ) ≤ #Z * #A * G.maxDegree := by
    have : ∀ z ∈ Z, ∑ t ∈ S z, ∑ a ∈ A,
        #((univ : Finset (Fin G.maxDegree)).filter fun θ => t ∈ far a θ) ≤ #A * G.maxDegree := by
      intro z hz
      rw [Finset.sum_comm]
      calc ∑ a ∈ A, ∑ t ∈ S z, #((univ : Finset (Fin G.maxDegree)).filter fun θ => t ∈ far a θ)
          = ∑ a ∈ A, ∑ θ : Fin G.maxDegree, #((S z).filter fun t => t ∈ far a θ) :=
            sum_congr rfl fun a _ => sum_card_filter_comm _ _ _
        _ ≤ ∑ a ∈ A, ∑ _θ : Fin G.maxDegree, 1 := sum_le_sum fun a ha => sum_le_sum fun θ _ =>
            (card_le_card (fun t ht => (mem_filter.1 ht).2)).trans (hfar1 a ha θ)
        _ = #A * G.maxDegree := by simp
    calc _ ≤ ∑ _z ∈ Z, #A * G.maxDegree := sum_le_sum this
      _ = #Z * #A * G.maxDegree := by rw [sum_const, smul_eq_mul]; ring
  have hsum2 : ∑ z ∈ Z, ∑ t ∈ S z, ∑ a ∈ A,
      #((univ : Finset (Fin G.maxDegree)).filter fun θ => t ∈ Bl a θ z) ≤
        #A * G.maxDegree * G.maxDegree := by
    have e1 : ∀ z, ∑ t ∈ S z, ∑ a ∈ A,
        #((univ : Finset (Fin G.maxDegree)).filter fun θ => t ∈ Bl a θ z) =
          ∑ a ∈ A, ∑ θ : Fin G.maxDegree, #(Bl a θ z) := by
      intro z
      rw [Finset.sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_card_filter_comm]
      refine sum_congr rfl fun θ _ => ?_
      congr 1
      ext t
      simp only [hBl, mem_filter]
      tauto
    simp only [e1]
    rw [Finset.sum_comm]
    calc ∑ a ∈ A, ∑ z ∈ Z, ∑ θ : Fin G.maxDegree, #(Bl a θ z)
        = ∑ a ∈ A, ∑ θ : Fin G.maxDegree, ∑ z ∈ Z, #(Bl a θ z) :=
          sum_congr rfl fun a _ => Finset.sum_comm
      _ ≤ ∑ a ∈ A, ∑ _θ : Fin G.maxDegree, G.maxDegree :=
          sum_le_sum fun a ha => sum_le_sum fun θ _ => hBl1 a ha θ
      _ = #A * G.maxDegree * G.maxDegree := by simp; ring
  calc _ ≤ ∑ z ∈ Z, ∑ t ∈ S z, ∑ a ∈ A,
        (#((univ : Finset (Fin G.maxDegree)).filter fun θ => t ∈ far a θ) +
          #((univ : Finset (Fin G.maxDegree)).filter fun θ => t ∈ Bl a θ z)) :=
        sum_le_sum fun z hz => sum_le_sum fun t ht => sum_le_sum fun a ha => hsplit z hz t ht a ha
    _ = _ := by simp only [sum_add_distrib]
    _ ≤ _ := add_le_add hsum1 hsum2
open Classical in
theorem cand_lower {k : ℕ} (c : PEC G (Fin k)) (S : Finset V) (A T R : Finset (Fin k))
    (β : V → Fin k) (hinj : Set.InjOn β S) (M : ℕ) (hM : ∀ t ∈ S, M ≤ #(missing c t)) :
    (#S - #R) * ((#A - (#T + #R + 1)) * (M - (#T + #R + 1))) ≤
      ∑ t ∈ S, ∑ a ∈ A, #((univ : Finset (Fin k)).filter fun θ => Good3 c T R β t a θ) := by
  set S' := S.filter fun t => β t ∉ R
  have hS' : #S - #R ≤ #S' := by
    have h1 : #(S.filter fun t => β t ∈ R) ≤ #R :=
      card_le_card_of_injOn β (fun t ht => (mem_filter.1 ht).2)
        (fun t ht t' ht' h => hinj (mem_filter.1 ht).1 (mem_filter.1 ht').1 h)
    have h2 := card_filter_add_card_filter_not (s := S) (fun t => β t ∈ R)
    simp only [S'] at *
    omega
  have hrow : ∀ t ∈ S', (#A - (#T + #R + 1)) * (M - (#T + #R + 1)) ≤
      ∑ a ∈ A, #((univ : Finset (Fin k)).filter fun θ => Good3 c T R β t a θ) := by
    intro t ht
    obtain ⟨htS, hβR⟩ := mem_filter.1 ht
    set A' := A.filter fun a => a ∉ T ∧ a ∉ R ∧ a ≠ β t
    have hA' : #A - (#T + #R + 1) ≤ #A' := by
      have hsub : A ⊆ A' ∪ (T ∪ R ∪ {β t}) := by
        intro a ha
        by_cases h : a ∉ T ∧ a ∉ R ∧ a ≠ β t
        · exact mem_union_left _ (mem_filter.2 ⟨ha, h⟩)
        · refine mem_union_right _ ?_
          simp only [mem_union, mem_singleton]; tauto
      have h1 := (card_le_card hsub).trans (card_union_le _ _)
      have h2 := card_union_le (T ∪ R) {β t}
      have h3 := card_union_le T R
      rw [card_singleton] at h2
      omega
    have hθ : ∀ a ∈ A', M - (#T + #R + 1) ≤
        #((univ : Finset (Fin k)).filter fun θ => Good3 c T R β t a θ) := by
      intro a ha
      obtain ⟨-, haT, haR, haβ⟩ := mem_filter.1 ha
      have hsub : missing c t ⊆ ((univ : Finset (Fin k)).filter fun θ => Good3 c T R β t a θ) ∪
          (T ∪ R ∪ {a}) := by
        intro θ hθ
        by_cases h : θ ∉ T ∧ θ ∉ R ∧ θ ≠ a
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hβR, haT, haR, haβ,
            mem_missing.1 hθ, h⟩)
        · refine mem_union_right _ ?_
          simp only [mem_union, mem_singleton]; tauto
      have h1 := (card_le_card hsub).trans (card_union_le _ _)
      have h2 := card_union_le (T ∪ R) {a}
      have h3 := card_union_le T R
      rw [card_singleton] at h2
      have := hM t htS
      omega
    calc (#A - (#T + #R + 1)) * (M - (#T + #R + 1)) ≤ #A' * (M - (#T + #R + 1)) :=
          Nat.mul_le_mul_right _ hA'
      _ = ∑ _a ∈ A', (M - (#T + #R + 1)) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ a ∈ A', #((univ : Finset (Fin k)).filter fun θ => Good3 c T R β t a θ) :=
          sum_le_sum hθ
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
  calc (#S - #R) * ((#A - (#T + #R + 1)) * (M - (#T + #R + 1)))
      ≤ #S' * ((#A - (#T + #R + 1)) * (M - (#T + #R + 1))) := Nat.mul_le_mul_right _ hS'
    _ = ∑ _t ∈ S', (#A - (#T + #R + 1)) * (M - (#T + #R + 1)) := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ t ∈ S', ∑ a ∈ A, #((univ : Finset (Fin k)).filter fun θ => Good3 c T R β t a θ) :=
        sum_le_sum hrow
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
theorem um_income_gen (hG : IsClassTwo G)
    (hcrit : ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).lineGraph.Colorable G.maxDegree)
    {ρ e b : ℝ} (hρ : 0 < ρ) (he : 0 < e) (hb : 0 ≤ b) (n : ℕ) (hn : 1 ≤ ((n : ℝ) + 1) * e)
    (hceil : ⌈1 / e⌉₊ ≤ n + 1) (L₁ N₁ : ℕ) (hL1 : 0 < L₁) (hLN : (L₁ : ℝ) ≤ ρ * N₁)
    (harith : ∀ Zc A : ℕ, ρ * (b * G.maxDegree) + 4 - 2 * ((n : ℝ) + 1) - N₁ < Zc →
      e * G.maxDegree + 1 < A →
      A * G.maxDegree * (Zc + G.maxDegree) < Zc * ((L₁ - 2 - 3 * (n - 1)) *
        ((A - (3 * (n - 1) + 4)) * (⌊e * G.maxDegree⌋₊ + 1 - (3 * (n - 1) + 4)))))
    {x : V} (hdx : b * G.maxDegree < G.degree x)
    (hx : (G.degree x : ℝ) < (1 - e) * G.maxDegree) :
    1 / ρ ≤ income G ((1 - e) * G.maxDegree) x := by
  classical
  set q : ℝ := (1 - e) * G.maxDegree with hq
  have hΔ0 : (0 : ℝ) ≤ G.maxDegree := Nat.cast_nonneg _
  have hd0R : (0 : ℝ) < G.degree x := lt_of_le_of_lt (by positivity) hdx
  have hd0 : 0 < G.degree x := by exact_mod_cast hd0R
  by_cases hA : ∀ z ∈ G.neighborFinset x, (#(lowNbrs G q z) : ℝ) ≤ ρ * G.degree x
  · exact income_caseA hρ hx hd0 hA
  push Not at hA
  obtain ⟨y, hy, hly⟩ := hA
  have hxy : G.Adj x y := (mem_neighborFinset _ _ _).1 hy
  obtain ⟨c, hcm⟩ := exists_colMinus_of_colorable hxy (hcrit x y hxy)
  obtain ⟨η, hη⟩ := hcm.exists_free_right
  set SS := SelStar c q x y
  have hS1 := card_Sel_ge hG he hq hcm hx
  have hS2 := card_Sel_le_SelStar (q := q) hcm hη
  have hS3 := card_stuck_lt hG he hq hcm hη
  have hcosty : (#(lowNbrs G q y) : ℝ) ≤ cost G q y := by
    unfold cost; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (G.maxDegree - G.degree y)]
  have hSS : (cost G q y : ℝ) + 3 ≤ #SS + 2 * ((n : ℝ) + 1) := by
    have hSSeq : #SS = #(SelStar c q x y) := rfl
    have : cost G q y + 3 ≤ #SS + 2 * (n + 1) := by omega
    exact_mod_cast this
  have hρd : ρ * (b * G.maxDegree) < ρ * G.degree x := mul_lt_mul_of_pos_left hdx hρ
  have hSSR : ρ * (b * G.maxDegree) + 3 - 2 * ((n : ℝ) + 1) < #SS := by linarith
  have hSSmem : ∀ z ∈ SS, z ∈ Sel c q x y ∧ ∃ T : Finset (Fin G.maxDegree), #T ≤ 3 ∧ GoodRow c T x z :=
    fun z hz => mem_SelStar.1 hz
  have hSSadj : ∀ z ∈ SS, z ≠ y ∧ G.Adj x z := fun z hz => by
    obtain ⟨h1, h2, -⟩ := mem_Sel.1 (hSSmem z hz).1; exact ⟨h1, h2⟩
  have hlpos : ∀ z ∈ SS, (0 : ℝ) < #(lowNbrs G q z) := fun z hz => by
    exact_mod_cast card_pos.2 ⟨x, mem_lowNbrs.2 ⟨(hSSadj z hz).2.symm, hx⟩⟩
  set Small := SS.filter fun z => #(lowNbrs G q z) ≤ L₁
  by_cases hsmall : N₁ ≤ #Small
  ·
    have hL1R : (0 : ℝ) < L₁ := by exact_mod_cast hL1
    have hterm : ∀ z ∈ Small, 1 / (L₁ : ℝ) ≤ 1 / (#(lowNbrs G q z) : ℝ) := by
      intro z hz
      obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
      exact one_div_le_one_div_of_le (hlpos z hz1) (by exact_mod_cast hz2)
    calc 1 / ρ ≤ N₁ * (1 / (L₁ : ℝ)) := by
          rw [div_le_iff₀ hρ, mul_one_div, mul_comm, ← mul_div_assoc, le_div_iff₀ hL1R]; linarith
      _ ≤ #Small * (1 / (L₁ : ℝ)) := by
          apply mul_le_mul_of_nonneg_right (by exact_mod_cast hsmall) (by positivity)
      _ = ∑ _z ∈ Small, 1 / (L₁ : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ Small, 1 / (#(lowNbrs G q z) : ℝ) := sum_le_sum hterm
      _ ≤ income G q x := income_ge_sum q Small fun z hz => (hSSadj z (mem_filter.1 hz).1).2
  exfalso
  push Not at hsmall
  set Z := SS.filter fun z => ¬ #(lowNbrs G q z) ≤ L₁
  have hZc : #Small + #Z = #SS := card_filter_add_card_filter_not _
  have hZR : ρ * (b * G.maxDegree) + 4 - 2 * ((n : ℝ) + 1) - N₁ < #Z := by
    have : #SS + 1 ≤ #Z + N₁ := by omega
    have : (#SS : ℝ) + 1 ≤ #Z + N₁ := by exact_mod_cast this
    linarith
  have hZSS : ∀ z ∈ Z, z ∈ SS := fun z hz => (mem_filter.1 hz).1
  have hAx : e * G.maxDegree + 1 < #(missing c x) := low_card_missing_left hq hcm hx
  choose! Tf hTf using fun z (hz : z ∈ SS) => (hSSmem z hz).2
  have hzx : ∀ z ∈ Z, z ≠ x := fun z hz => (hSSadj z (hZSS z hz)).2.ne.symm
  have hlowOut : ∀ z ∈ Z, L₁ - 2 ≤ #(lowOut c q (Tf z) z) := by
    intro z hz
    have h1 := card_lowOut hcm q (Tf z) (hzx z hz) (hSSadj z (hZSS z hz)).1
    have h2 := (hTf z (hZSS z hz)).1
    have h3 := (mem_filter.1 hz).2
    omega
  choose! S hSsub hScard using fun z (hz : z ∈ Z) => exists_subset_card_eq (hlowOut z hz)
  have hSt : ∀ z ∈ Z, ∀ t ∈ S z, t ≠ x ∧ (G.degree t : ℝ) < q ∧
      ∃ β, c.col z t = some β ∧ β ∉ Tf z := by
    intro z hz t ht
    obtain ⟨hl, β, hβ, hβT⟩ := mem_lowOut.1 (hSsub z hz ht)
    refine ⟨?_, (mem_lowNbrs.1 hl).2, β, hβ, hβT⟩
    rintro rfl
    exact hβT ((hTf z (hZSS z hz)).2.col_mem (by rw [c.col_symm]; exact hβ))
  have hΔpos : 0 < G.maxDegree := lt_of_lt_of_le hd0 (G.degree_le_maxDegree x)
  set d0 : Fin G.maxDegree := ⟨0, hΔpos⟩
  have hfam := fun z (hz : z ∈ Z) => row_family hG hq hcm hx (hTf z (hZSS z hz)).2 (S z)
    (hSt z hz) n hn d0
  choose! R hRcard hR using hfam
  have hecol : ∀ z ∈ Z, ∀ t ∈ S z, c.col z t = some (ecol c d0 z t) := by
    intro z hz t ht
    obtain ⟨-, -, β, hβ, -⟩ := hSt z hz t ht
    simp only [ecol, hβ, Option.getD_some]
  have hup := um_count d0 Z Tf R S (fun z hz t ht => ⟨(hSt z hz t ht).1, hecol z hz t ht⟩) hR
  set M := ⌊e * G.maxDegree⌋₊ + 1
  set r := 3 * (n - 1)
  set A := missing c x
  have hlow : ∀ z ∈ Z, (L₁ - 2 - r) * ((#A - (r + 4)) * (M - (r + 4))) ≤
      ∑ t ∈ S z, ∑ a ∈ A, #((univ : Finset (Fin G.maxDegree)).filter fun θ =>
        Good3 c (Tf z) (R z) (ecol c d0 z) t a θ) := by
    intro z hz
    have hinj : Set.InjOn (ecol c d0 z) (S z) := by
      intro t ht t' ht' h
      have h1 := hecol z hz t ht
      rw [h, ← hecol z hz t' ht'] at h1
      obtain ⟨β, hβ⟩ : ∃ β, c.col z t' = some β := (hSt z hz t' ht').2.2.imp fun β h => h.1
      rw [hβ] at h1
      exact c.col_proper h1 hβ
    have hM : ∀ t ∈ S z, M ≤ #(missing c t) := by
      intro t ht
      have := low_card_missing' hq hcm (hSt z hz t ht).2.1
      have : ⌊e * G.maxDegree⌋₊ < #(missing c t) := (Nat.floor_lt (by positivity)).2 this
      omega
    have hc := cand_lower c (S z) A (Tf z) (R z) (ecol c d0 z) hinj M hM
    have hT3 := (hTf z (hZSS z hz)).1
    have hRr := hRcard z hz
    have e1 : #(Tf z) + #(R z) + 1 ≤ r + 4 := by omega
    refine le_trans ?_ hc
    rw [hScard z hz]
    exact Nat.mul_le_mul (Nat.sub_le_sub_left hRr _)
      (Nat.mul_le_mul (Nat.sub_le_sub_left e1 _) (Nat.sub_le_sub_left e1 _))
  have htot : #Z * ((L₁ - 2 - r) * ((#A - (r + 4)) * (M - (r + 4)))) ≤
      #Z * #A * G.maxDegree + #A * G.maxDegree * G.maxDegree := by
    refine le_trans ?_ hup
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum hlow
  have := harith #Z #A hZR hAx
  have e2 : #A * G.maxDegree * (#Z + G.maxDegree) =
      #Z * #A * G.maxDegree + #A * G.maxDegree * G.maxDegree := by ring
  omega
end Caochen.Q4
end
/-
Fourth-power Cao-Chen (ASTRA-BREAK8 section 4, VERIFY-BREAK8-3), part 4: the assembly, with the
threshold `Δ ≥ 2^16 k^4`.

Part of the h25 clean-room Cao-Chen formalisation (bespoke code, Apache-2.0 compatible).
-/
section
namespace Caochen.Q4
open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset Overfull Caochen
theorem sub_cast_le (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
    have : (a : ℝ) ≤ b := by exact_mod_cast h
    linarith
theorem um_real {K D Zc A L' A' M' : ℝ} (hK : 2 ≤ K) (hD : 10240 * K ^ 4 ≤ D)
    (hZ : 23 * D + 1680 * K - 6720 * K ^ 2 ≤ 420 * K * Zc) (hA : D + 8 * K < 8 * K * A)
    (hL : D - 1344 * K ^ 3 + 168 * K ^ 2 ≤ 56 * K ^ 2 * L') (hA' : A - 24 * K + 2 ≤ A')
    (hM : D - 192 * K ^ 2 + 16 * K ≤ 8 * K * M') :
    A * D * (Zc + D) < Zc * (L' * (A' * M')) := by
  have hK0 : 0 < K := by linarith
  have hK2 : 4 ≤ K ^ 2 := by nlinarith
  have hK3 : 8 ≤ K ^ 3 := by nlinarith
  have hK4 : K ^ 3 * 2 ≤ K ^ 4 := by
    have : K ^ 4 = K ^ 3 * K := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hK (by positivity)
  have hK32 : K ^ 2 * 2 ≤ K ^ 3 := by
    have : K ^ 3 = K ^ 2 * K := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hK (by positivity)
  have hD0 : 0 < D := by nlinarith
  have hL2 : 93 * D ≤ 5600 * K ^ 2 * L' := by nlinarith
  have hZ2 : 114 * D ≤ 2100 * K * Zc := by nlinarith
  have hM2 : 99 * D ≤ 800 * K * M' := by nlinarith
  have hA0 : 1280 * K ^ 3 < A := by
    have h1 : 8 * K * (1280 * K ^ 3) ≤ D := by nlinarith
    nlinarith
  have hA2 : 99 * A ≤ 100 * A' := by nlinarith
  have hZ0 : 0 < Zc := by nlinarith
  have hL0 : 0 < L' := by nlinarith
  have hM0 : 0 < M' := by nlinarith
  have hA'0 : 0 < A' := by nlinarith
  have hApos : 0 < A := by nlinarith
  have key1 : 448000000 * K ^ 3 * (Zc + D) < 911493 * Zc * D := by
    have h1 : 0 ≤ 911493 * D - 448000000 * K ^ 3 := by nlinarith
    have h2 : 114 * D * (911493 * D - 448000000 * K ^ 3) ≤
        2100 * K * Zc * (911493 * D - 448000000 * K ^ 3) :=
      mul_le_mul_of_nonneg_right hZ2 h1
    have h3 : 2100 * K * (448000000 * K ^ 3 * D) < 114 * D * (911493 * D - 448000000 * K ^ 3) := by
      have h4 : 2100 * K * (448000000 * K ^ 3) < 114 * (911493 * D - 448000000 * K ^ 3) := by
        nlinarith
      have := mul_lt_mul_of_pos_right h4 hD0
      nlinarith
    have h5 : 2100 * K * (448000000 * K ^ 3 * (Zc + D)) < 2100 * K * (911493 * Zc * D) := by
      nlinarith
    exact lt_of_mul_lt_mul_left h5 (by positivity)
  have hprod : 911493 * (Zc * A * D ^ 2) ≤ Zc * (L' * (A' * M')) * (448000000 * K ^ 3) := by
    have e1 : Zc * (L' * (A' * M')) * (448000000 * K ^ 3) =
        Zc * ((5600 * K ^ 2 * L') * ((100 * A') * (800 * K * M'))) := by ring
    rw [e1]
    have h1 : (93 * D) * ((99 * A) * (99 * D)) ≤
        (5600 * K ^ 2 * L') * ((100 * A') * (800 * K * M')) := by
      apply mul_le_mul hL2 (mul_le_mul hA2 hM2 (by positivity) (by positivity)) (by positivity)
        (by positivity)
    have := mul_le_mul_of_nonneg_left h1 hZ0.le
    nlinarith
  have hfin : A * D * (Zc + D) * (448000000 * K ^ 3) <
      Zc * (L' * (A' * M')) * (448000000 * K ^ 3) := by
    have : A * D * (Zc + D) * (448000000 * K ^ 3) = A * D * (448000000 * K ^ 3 * (Zc + D)) := by
      ring
    rw [this]
    have h2 : A * D * (448000000 * K ^ 3 * (Zc + D)) < A * D * (911493 * Zc * D) :=
      mul_lt_mul_of_pos_left key1 (by positivity)
    nlinarith
  exact lt_of_mul_lt_mul_right hfin (by positivity)
theorem um_harith {k Δ : ℕ} (hk : 2 ≤ k) (hΔ : 10240 * k ^ 4 ≤ Δ) :
    ∀ Zc A : ℕ, 1 / (3 * (k : ℝ)) * (13 / 40 * Δ) + 4 - 2 * (((8 * k - 1 : ℕ) : ℝ) + 1) -
        ((3 * k * (Δ / (56 * k ^ 2)) : ℕ) : ℝ) < Zc →
      1 / (8 * (k : ℝ)) * Δ + 1 < A →
      A * Δ * (Zc + Δ) < Zc * ((Δ / (56 * k ^ 2) - 2 - 3 * (8 * k - 1 - 1)) *
        ((A - (3 * (8 * k - 1 - 1) + 4)) *
          (⌊1 / (8 * (k : ℝ)) * Δ⌋₊ + 1 - (3 * (8 * k - 1 - 1) + 4)))) := by
  intro Zc A hZc hA
  set K : ℝ := (k : ℝ) with hKdef
  set D : ℝ := (Δ : ℝ) with hDdef
  have hK : (2 : ℝ) ≤ K := by rw [hKdef]; exact_mod_cast hk
  have hK0 : 0 < K := by linarith
  have hDK : 10240 * K ^ 4 ≤ D := by
    have : ((10240 * k ^ 4 : ℕ) : ℝ) ≤ Δ := by exact_mod_cast hΔ
    push_cast at this; linarith
  set L₁ := Δ / (56 * k ^ 2) with hL₁
  have hpos : 0 < 56 * k ^ 2 := by positivity
  have hL1a : 56 * K ^ 2 * (L₁ : ℝ) ≤ D := by
    have := Nat.mul_div_le Δ (56 * k ^ 2)
    have : ((56 * k ^ 2 * L₁ : ℕ) : ℝ) ≤ Δ := by exact_mod_cast this
    push_cast at this; linarith
  have hL1b : D < 56 * K ^ 2 * ((L₁ : ℝ) + 1) := by
    have := Nat.lt_mul_div_succ Δ hpos
    have : (Δ : ℝ) < ((56 * k ^ 2 * (L₁ + 1) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  have e1 : ((8 * k - 1 : ℕ) : ℝ) + 1 = 8 * K := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e2 : ((3 * (8 * k - 1 - 1) + 4 : ℕ) : ℝ) = 24 * K - 2 := by
    rw [show 3 * (8 * k - 1 - 1) + 4 = 24 * k - 2 by omega, Nat.cast_sub (by omega)]; push_cast; ring
  have e3 : ((2 + 3 * (8 * k - 1 - 1) : ℕ) : ℝ) = 24 * K - 4 := by
    rw [show 2 + 3 * (8 * k - 1 - 1) = 24 * k - 4 by omega, Nat.cast_sub (by omega)]; push_cast; ring
  rw [e1] at hZc
  push_cast at hZc
  have hZ : 23 * D + 1680 * K - 6720 * K ^ 2 ≤ 420 * K * Zc := by
    have h1 : 1 / (3 * K) * (13 / 40 * D) = 13 * D / (120 * K) := by field_simp; ring
    rw [h1] at hZc
    have h2 : 420 * K * (13 * D / (120 * K)) = 91 / 2 * D := by field_simp; ring
    have h3 : 420 * K * (13 * D / (120 * K) + 4 - 2 * (8 * K) - 3 * K * L₁) < 420 * K * Zc :=
      mul_lt_mul_of_pos_left hZc (by positivity)
    nlinarith
  have hA' : D + 8 * K < 8 * K * A := by
    have h1 : 1 / (8 * K) * D = D / (8 * K) := by ring
    rw [h1] at hA
    have h3 : 8 * K * (D / (8 * K) + 1) < 8 * K * A := mul_lt_mul_of_pos_left hA (by positivity)
    have h2 : 8 * K * (D / (8 * K)) = D := by field_simp
    nlinarith
  have hL : D - 1344 * K ^ 3 + 168 * K ^ 2 ≤
      56 * K ^ 2 * ((L₁ - 2 - 3 * (8 * k - 1 - 1) : ℕ) : ℝ) := by
    have h1 := sub_cast_le L₁ (2 + 3 * (8 * k - 1 - 1))
    rw [Nat.sub_sub, e3] at *
    have h2 : 56 * K ^ 2 * ((L₁ : ℝ) - (24 * K - 4)) ≤
        56 * K ^ 2 * ((L₁ - (2 + 3 * (8 * k - 1 - 1)) : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  have hAA : (A : ℝ) - 24 * K + 2 ≤ ((A - (3 * (8 * k - 1 - 1) + 4) : ℕ) : ℝ) := by
    have := sub_cast_le A (3 * (8 * k - 1 - 1) + 4)
    rw [e2] at this; linarith
  have hM : D - 192 * K ^ 2 + 16 * K ≤
      8 * K * ((⌊1 / (8 * K) * D⌋₊ + 1 - (3 * (8 * k - 1 - 1) + 4) : ℕ) : ℝ) := by
    have h1 : ((⌊1 / (8 * K) * D⌋₊ : ℝ) + 1) - (24 * K - 2) ≤
        ((⌊1 / (8 * K) * D⌋₊ + 1 - (3 * (8 * k - 1 - 1) + 4) : ℕ) : ℝ) := by
      have := sub_cast_le (⌊1 / (8 * K) * D⌋₊ + 1) (3 * (8 * k - 1 - 1) + 4)
      rw [e2] at this
      exact_mod_cast this
    have h2 := Nat.lt_floor_add_one (1 / (8 * K) * D)
    have h3 : 8 * K * (1 / (8 * K) * D) = D := by field_simp
    have h4 : 8 * K * (1 / (8 * K) * D - (24 * K - 2)) ≤
        8 * K * ((⌊1 / (8 * K) * D⌋₊ + 1 - (3 * (8 * k - 1 - 1) + 4) : ℕ) : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    nlinarith
  have := um_real hK hDK hZ hA' hL hAA hM
  rw [hKdef, hDdef] at this
  rw [hKdef, hDdef]
  exact_mod_cast this
end Caochen.Q4
namespace Caochen
open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset Overfull Caochen.Q4
def CaoChenQuarticExcThm : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    10240 * k ^ 4 ≤ G.maxDegree → (∀ v, 0 < G.degree v) →
    IsEmpty (G.lineGraph.Coloring (Fin G.maxDegree)) →
    (∀ e ∈ G.edgeSet, Nonempty ((G.deleteEdges {e}).lineGraph.Coloring (Fin G.maxDegree))) →
    (k - 1) * Fintype.card V * G.maxDegree ≤ k * ∑ v, G.degree v ∧
    (((Finset.univ.filter fun v => (G.degree v : ℝ) < (1 - 1 / (8 * (k : ℝ))) * G.maxDegree).card : ℕ) : ℝ) ≤
      13 / (15 * (k : ℝ)) * Fintype.card V
theorem caochen_H2_quartic_exc : CaoChenQuarticExcThm := by
  intro k hk V _ G _ hΔ hpos hcol hcrit
  classical
  have hG : IsClassTwo G := fun ⟨C⟩ => hcol.elim C
  have hcrit' : ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).lineGraph.Colorable G.maxDegree :=
    fun u v h => hcrit _ h
  set Δ := G.maxDegree with hΔdef
  set n := Fintype.card V with hn
  have hdeg : ∀ v, 2 ≤ G.degree v := by
    intro v
    obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).1 (hpos v)
    exact two_le_degree' hG hcrit' hw.symm
  have hk3 : k ^ 2 * 2 ≤ k ^ 3 := by
    rw [show k ^ 3 = k ^ 2 * k by ring]; exact Nat.mul_le_mul_left _ hk
  have hk4 : k ^ 3 * 2 ≤ k ^ 4 := by
    rw [show k ^ 4 = k ^ 3 * k by ring]; exact Nat.mul_le_mul_left _ hk
  have hk2 : 4 ≤ k ^ 2 := by nlinarith
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0R : (0 : ℝ) < k := by linarith
  set D₀ := 135 * k ^ 3 + 27 * k ^ 2 with hD₀
  have hD₀1 : 1 ≤ D₀ := by omega
  set LOW := (univ : Finset V).filter fun v => G.degree v < D₀
  have hLOW : 5 * k * #LOW ≤ n := by
    have hpoly : (60 * k + 1) * D₀ ≤ Δ := by
      have : (60 * k + 1) * D₀ ≤ 10240 * k ^ 4 := by rw [hD₀]; nlinarith
      omega
    have h7 : 7 * (D₀ - 1) + 9 ≤ Δ := by
      have : 121 * D₀ ≤ (60 * k + 1) * D₀ := Nat.mul_le_mul_right _ (by omega)
      omega
    have hc := low_count12 hG hcrit' hdeg (D₀ - 1) (by omega) h7
    have hset : (univ : Finset V).filter (fun t => G.degree t ≤ D₀ - 1) = LOW := by
      ext v; simp only [LOW, mem_filter, mem_univ, true_and]; omega
    rw [hset] at hc
    set X := Δ + 1 - (D₀ - 1)
    have hX : 60 * k * (D₀ - 1) ≤ X := by
      have : 60 * k * (D₀ - 1) + (D₀ - 1) ≤ Δ := by
        have : (60 * k + 1) * (D₀ - 1) ≤ (60 * k + 1) * D₀ := Nat.mul_le_mul_left _ (by omega)
        nlinarith
      omega
    have hX0 : 0 < X := by omega
    have : 5 * k * #LOW * X ≤ n * X := by
      calc 5 * k * #LOW * X = 5 * k * (#LOW * X) := by ring
        _ ≤ 5 * k * (12 * (D₀ - 1) * n) := Nat.mul_le_mul_left _ hc
        _ = (60 * k * (D₀ - 1)) * n := by ring
        _ ≤ X * n := Nat.mul_le_mul_right _ hX
        _ = n * X := by ring
    exact Nat.le_of_mul_le_mul_right this hX0
  have hLOWR : (#LOW : ℝ) ≤ 1 / (5 * k) * n := by
    have : ((5 * k * #LOW : ℕ) : ℝ) ≤ n := by exact_mod_cast hLOW
    push_cast at this
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]; linarith
  have hΔR : ((10240 * k ^ 4 : ℕ) : ℝ) ≤ Δ := by exact_mod_cast hΔ
  push_cast at hΔR
  have hk4R : (16 : ℝ) ≤ (k : ℝ) ^ 4 := by
    have : 16 ≤ k ^ 4 := by nlinarith
    exact_mod_cast this
  set LM := (univ : Finset V).filter fun v => D₀ ≤ G.degree v ∧ 40 * G.degree v ≤ 13 * Δ
  have hLM : (#LM : ℝ) ≤ 1 / (3 * k) * n := by
    refine card_le_of_income (G := G) (q := (1 - 13 / 20) * Δ) (by positivity) LM
      (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨-, h1, h2⟩ := mem_filter.1 hx
      have : (40 * G.degree x : ℝ) ≤ 13 * Δ := by exact_mod_cast h2
      have : (2 : ℝ) ≤ G.degree x := by exact_mod_cast hdeg x
      linarith
    · obtain ⟨-, h1, h2⟩ := mem_filter.1 hx
      have h2' : (40 * G.degree x : ℝ) ≤ 13 * Δ := by exact_mod_cast h2
      refine lm_income_gen hG hcrit' (ρ := 1 / (3 * k)) (e := 13 / 20) (by positivity) (by norm_num) (by norm_num)
        (by nlinarith) (by linarith) ?_
      rw [ceil_two_div_13_20]
      have h1' : ((135 * k ^ 3 + 27 * k ^ 2 : ℕ) : ℝ) ≤ G.degree x := by exact_mod_cast h1
      push_cast at h1' ⊢
      have e : (1 / (3 * (k : ℝ))) ^ 3 * (135 * (k : ℝ) ^ 3 + 27 * (k : ℝ) ^ 2) =
          3 * (1 / (3 * k)) + 5 := by field_simp; ring
      rw [← e]
      exact mul_le_mul_of_nonneg_left h1' (by positivity)
  set UM := (univ : Finset V).filter fun v =>
    13 * Δ < 40 * G.degree v ∧ (G.degree v : ℝ) < (1 - 1 / (8 * k)) * Δ
  have hUM : (#UM : ℝ) ≤ 1 / (3 * k) * n := by
    refine card_le_of_income (by positivity) UM (fun x hx => (mem_filter.1 hx).2.2) (fun x hx => ?_)
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hx
    have h1' : (13 * Δ : ℝ) < 40 * G.degree x := by exact_mod_cast h1
    have hceil : ⌈1 / (1 / (8 * (k : ℝ)))⌉₊ ≤ (8 * k - 1) + 1 := by
      have : 1 / (1 / (8 * (k : ℝ))) = ((8 * k : ℕ) : ℝ) := by push_cast; field_simp
      rw [this, Nat.ceil_natCast]; omega
    have hn1 : 1 ≤ (((8 * k - 1 : ℕ) : ℝ) + 1) * (1 / (8 * k)) := by
      rw [Nat.cast_sub (by omega)]; push_cast
      rw [show (8 * (k : ℝ) - 1 + 1) = 8 * k by ring]; field_simp; rfl
    have hL1 : 0 < Δ / (56 * k ^ 2) := by
      apply Nat.div_pos _ (by positivity)
      have : k ^ 2 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    have hLN : ((Δ / (56 * k ^ 2) : ℕ) : ℝ) ≤
        1 / (3 * k) * ((3 * k * (Δ / (56 * k ^ 2)) : ℕ) : ℝ) := by
      push_cast
      rw [← mul_assoc, show 1 / (3 * (k : ℝ)) * (3 * k) = 1 by field_simp, one_mul]
    exact um_income_gen hG hcrit' (ρ := 1 / (3 * k)) (e := 1 / (8 * k)) (b := 13 / 40)
      (by positivity) (by positivity) (by norm_num) (8 * k - 1) hn1 hceil
      (Δ / (56 * k ^ 2)) (3 * k * (Δ / (56 * k ^ 2))) hL1 hLN (um_harith hk hΔ)
      (by linarith) h2
  set X := LOW ∪ LM ∪ UM
  have hrest : ∀ v ∉ X, (1 - 1 / (8 * (k : ℝ))) * Δ ≤ G.degree v := by
    intro v hv
    simp only [X, LOW, LM, UM, mem_union, mem_filter, mem_univ, true_and, not_or, not_and,
      not_lt] at hv
    obtain ⟨⟨h1, h2⟩, h3⟩ := hv
    have h4 : 13 * Δ < 40 * G.degree v := by
      by_contra h; push Not at h; exact absurd (h2 h1) (by omega)
    exact h3 h4
  have hXc : (#X : ℝ) ≤ 13 / (15 * k) * n := by
    have h1 : #X ≤ #LOW + #LM + #UM := by
      have := card_union_le (LOW ∪ LM) UM
      have := card_union_le LOW LM
      have hXeq : #X = #(LOW ∪ LM ∪ UM) := rfl
      omega
    have : (#X : ℝ) ≤ #LOW + #LM + #UM := by exact_mod_cast h1
    have e : 13 / (15 * (k : ℝ)) * n = 1 / (5 * k) * n + 1 / (3 * k) * n + 1 / (3 * k) * n := by
      field_simp; ring
    linarith
  set ρD : ℝ := 1 / (8 * (k : ℝ)) with hρD
  have hsum : ((n : ℝ) - #X) * ((1 - ρD) * Δ) ≤ ∑ v, (G.degree v : ℝ) := by
    have h1 : ∑ v ∈ univ \ X, (1 - ρD) * (Δ : ℝ) ≤ ∑ v ∈ univ \ X, (G.degree v : ℝ) :=
      sum_le_sum fun v hv => hrest v (mem_sdiff.1 hv).2
    have h2 : ∑ v ∈ univ \ X, (G.degree v : ℝ) ≤ ∑ v, (G.degree v : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _
    rw [sum_const, card_sdiff_of_subset (subset_univ _), card_univ, nsmul_eq_mul,
      Nat.cast_sub (card_le_univ X)] at h1
    linarith
  have hΔ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have hρD1 : ρD ≤ 1 := by
    rw [hρD, div_le_iff₀ (by positivity)]; linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hmain : (1 - 1 / (k : ℝ)) * n * Δ ≤ ∑ v, (G.degree v : ℝ) := by
    have h1 : ((n : ℝ) - 13 / (15 * k) * n) * ((1 - ρD) * Δ) ≤ ((n : ℝ) - #X) * ((1 - ρD) * Δ) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) hΔ0)
    have h2 : (1 - 1 / (k : ℝ)) * n * Δ ≤ ((n : ℝ) - 13 / (15 * k) * n) * ((1 - ρD) * Δ) := by
      have e : ((n : ℝ) - 13 / (15 * k) * n) * ((1 - ρD) * Δ) - (1 - 1 / (k : ℝ)) * n * Δ =
          (1 / (120 * k) + 13 / (120 * k ^ 2)) * n * Δ := by
        rw [hρD]; field_simp; ring
      have : 0 ≤ (1 / (120 * (k : ℝ)) + 13 / (120 * k ^ 2)) * n * Δ := by positivity
      linarith
    linarith
  have hreal : ((k : ℝ) - 1) * n * Δ ≤ k * ∑ v, (G.degree v : ℝ) := by
    have e : ((k : ℝ) - 1) * n * Δ = k * ((1 - 1 / (k : ℝ)) * n * Δ) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hmain (by positivity)
  have hcast : (((k - 1) * n * Δ : ℕ) : ℝ) ≤ ((k * ∑ v, G.degree v : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ k)]
    exact hreal
  refine ⟨by exact_mod_cast hcast, ?_⟩
  have hsub : (univ.filter fun v => (G.degree v : ℝ) < (1 - 1 / (8 * (k : ℝ))) * Δ) ⊆ X := by
    intro v hv
    by_contra hvX
    have h1 := hrest v hvX
    have h2 := (mem_filter.1 hv).2
    linarith
  calc ((#(univ.filter fun v => (G.degree v : ℝ) < (1 - 1 / (8 * (k : ℝ))) * Δ) : ℕ) : ℝ)
      ≤ (#X : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ 13 / (15 * k) * n := hXc
end Caochen
end

theorem OMA.solution : OMA.R_wp_1_factorization_conjecture_R2_H1_R2.H1 :=
  Caochen.caochen_H2_quartic_exc
