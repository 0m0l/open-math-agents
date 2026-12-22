import OMAReductions.R_wp_1_factorization_conjecture_R2_H2_R2_H2_R1_H1_R1
import Mathlib
/-! Proof of hole `H3` of the reduction `wp-1-factorization-conjecture.R2.H2.R2.H2.R1.H1.R1` (merged on main). -/
/-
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
end PEC
end LeanPool.Vizing
section
open SimpleGraph Finset
namespace LeanPool.Vizing
namespace PEC
variable {V : Type*} [Fintype V] [DecidableEq V] {C : Type*} [DecidableEq C]
  {G : SimpleGraph V}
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
section
namespace OverfullExplicit.Leaves.B1
open Finset
namespace B1
section Trails
variable {X Λ : Type*} [DecidableEq X] [DecidableEq Λ]
  (ι : X → X) (ℓ : X → Λ) (σ : X → ℤ) (sg : Λ → Prop)
structure Good (T : Finset X) : Prop where
  cl : ∀ x ∈ T, ι x ∈ T
  inv : ∀ x ∈ T, ι (ι x) = x
  ne : ∀ x ∈ T, ι x ≠ x
  sgn : ∀ x ∈ T, sg (ℓ x) → σ x = 1 ∨ σ x = -1
variable {ι ℓ σ sg}
end Trails
end B1
open Finset SimpleGraph
namespace B1
section Kempe
open Classical
variable {W : Type*} [Fintype W] (J : SimpleGraph W) {Δ : ℕ} (g : W → W → Fin Δ)
def Col : Prop := (∀ v w, J.Adj v w → g v w = g w v) ∧
  ∀ v w w', J.Adj v w → J.Adj v w' → g v w = g v w' → w = w'
def Cov (c : Fin Δ) (v : W) : Prop := ∃ w, J.Adj v w ∧ g v w = c
def KG (a b : Fin Δ) : SimpleGraph W where
  Adj v w := J.Adj v w ∧ (g v w = a ∨ g v w = b) ∧ (g w v = a ∨ g w v = b)
  symm.symm := fun v w h => ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless := ⟨fun v h => J.loopless.irrefl v h.1⟩
def IsEnd (a b : Fin Δ) (v : W) : Prop :=
  (Cov J g a v ∧ ¬ Cov J g b v) ∨ (Cov J g b v ∧ ¬ Cov J g a v)
variable {J g}
lemma card_Nc (hc : Col J g) (c : Fin Δ) (v : W) :
    (univ.filter (fun w => J.Adj v w ∧ g v w = c)).card = if Cov J g c v then 1 else 0 := by
  split_ifs with h
  · obtain ⟨w, hw, hwc⟩ := h
    rw [Finset.card_eq_one]
    refine ⟨w, ?_⟩
    ext w'
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      exact hc.2 v w' w h1 hw (by rw [h2, hwc])
    · rintro rfl; exact ⟨hw, hwc⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _ hw
    exact h ⟨w, hw.1, hw.2⟩
lemma kdeg (hc : Col J g) {a b : Fin Δ} (hab : a ≠ b) (v : W) :
    (KG J g a b).degree v = (if Cov J g a v then 1 else 0) + (if Cov J g b v then 1 else 0) := by
  rw [← card_Nc hc a v, ← card_Nc hc b v, ← Finset.card_union_of_disjoint]
  · rw [← card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp only [mem_neighborFinset, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases h2 with h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h1, h⟩
    · rintro (⟨h1, h⟩ | ⟨h1, h⟩)
      · refine ⟨h1, Or.inl h, Or.inl ?_⟩
        rw [← hc.1 v w h1]; exact h
      · refine ⟨h1, Or.inr h, Or.inr ?_⟩
        rw [← hc.1 v w h1]; exact h
  · rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact hab (h1.2.symm.trans h2.2)
lemma kdeg_le (hc : Col J g) {a b : Fin Δ} (hab : a ≠ b) (v : W) :
    (KG J g a b).degree v ≤ 2 := by
  rw [kdeg hc hab]; split_ifs <;> simp
lemma kdeg_end (hc : Col J g) {a b : Fin Δ} (hab : a ≠ b) {v : W} (h : IsEnd J g a b v) :
    (KG J g a b).degree v = 1 := by
  rw [kdeg hc hab]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
lemma isEnd_of_deg (hc : Col J g) {a b : Fin Δ} (hab : a ≠ b) {v : W}
    (h : Odd ((KG J g a b).degree v)) : IsEnd J g a b v := by
  rw [kdeg hc hab] at h
  unfold IsEnd
  by_cases h1 : Cov J g a v <;> by_cases h2 : Cov J g b v <;> simp_all <;>
    exact absurd ‹Odd 2› (by decide)
lemma partner_exists (hc : Col J g) {a b : Fin Δ} (hab : a ≠ b) {u : W}
    (hu : IsEnd J g a b u) :
    ∃ u', u' ≠ u ∧ IsEnd J g a b u' ∧ (KG J g a b).Reachable u u' := by
  set K := KG J g a b with hK
  let KC : SimpleGraph W :=
    { Adj := fun v w => K.Adj v w ∧ K.Reachable u v
      symm := ⟨fun v w h => ⟨h.1.symm, h.2.trans h.1.reachable⟩⟩
      loopless := ⟨fun v h => K.loopless.irrefl v h.1⟩ }
  have hdeg : ∀ v, KC.degree v = if K.Reachable u v then K.degree v else 0 := by
    intro v
    by_cases hv : K.Reachable u v
    · rw [if_pos hv, ← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      congr 1; ext w
      simp [mem_neighborFinset, KC, hv]
    · rw [if_neg hv, ← card_neighborFinset_eq_degree, Finset.card_eq_zero]
      ext w
      simp [mem_neighborFinset, KC, hv]
  have hev := KC.even_card_odd_degree_vertices
  have huS : u ∈ univ.filter (fun v => Odd (KC.degree v)) := by
    simp only [mem_filter, mem_univ, true_and]
    rw [hdeg u, if_pos (Reachable.refl u), kdeg_end hc hab hu]
    exact odd_one
  have h1 : 1 < (univ.filter (fun v => Odd (KC.degree v))).card := by
    obtain ⟨r, hr⟩ := hev
    have : 0 < (univ.filter (fun v => Odd (KC.degree v))).card := card_pos.2 ⟨u, huS⟩
    omega
  obtain ⟨u', hu'S, hne⟩ := Finset.exists_mem_ne h1 u
  simp only [mem_filter, mem_univ, true_and] at hu'S
  rw [hdeg u'] at hu'S
  by_cases hr : K.Reachable u u'
  · rw [if_pos hr] at hu'S
    exact ⟨u', hne, isEnd_of_deg hc hab hu'S, hr⟩
  · rw [if_neg hr] at hu'S
    exact absurd hu'S (by decide)
lemma partner_unique (hc : Col J g) {a b : Fin Δ} (hab : a ≠ b) {u u' u'' : W}
    (hu : IsEnd J g a b u) (hu' : IsEnd J g a b u') (hu'' : IsEnd J g a b u'')
    (h1 : u' ≠ u) (h2 : u'' ≠ u) (r1 : (KG J g a b).Reachable u u')
    (r2 : (KG J g a b).Reachable u u'') : u' = u'' := by
  by_contra h
  exact LeanPool.Vizing.no_three_endpoints (kdeg_le hc hab) h1.symm h2.symm h
    (by rw [kdeg_end hc hab hu]) (by rw [kdeg_end hc hab hu']) (by rw [kdeg_end hc hab hu'']) r1 r2
noncomputable def iota (J : SimpleGraph W) (g : W → W → Fin Δ) (a b : Fin Δ) (v : W) : W :=
  if h : ∃ u', u' ≠ v ∧ IsEnd J g a b u' ∧ (KG J g a b).Reachable v u' then h.choose else v
lemma iota_spec (hc : Col J g) {a b : Fin Δ} (hab : a ≠ b) {v : W} (hv : IsEnd J g a b v) :
    iota J g a b v ≠ v ∧ IsEnd J g a b (iota J g a b v) ∧ (KG J g a b).Reachable v (iota J g a b v) := by
  have h := partner_exists hc hab hv
  unfold iota
  rw [dif_pos h]
  exact h.choose_spec
lemma iota_unique (hc : Col J g) {a b : Fin Δ} (hab : a ≠ b) {v v' : W}
    (hv : IsEnd J g a b v) (hv' : IsEnd J g a b v') (hne : v' ≠ v)
    (hr : (KG J g a b).Reachable v v') : v' = iota J g a b v := by
  obtain ⟨h1, h2, h3⟩ := iota_spec hc hab hv
  exact partner_unique hc hab hv hv' h2 hne h1 hr h3
lemma iota_inv (hc : Col J g) {a b : Fin Δ} (hab : a ≠ b) {v : W} (hv : IsEnd J g a b v) :
    iota J g a b (iota J g a b v) = v := by
  obtain ⟨h1, h2, h3⟩ := iota_spec hc hab hv
  exact (iota_unique hc hab h2 hv h1.symm h3.symm).symm
noncomputable def sw (g : W → W → Fin Δ) (a b : Fin Δ) (F : W → Prop) : W → W → Fin Δ :=
  fun v w => if F v then Equiv.swap a b (g v w) else g v w
lemma sw_col (hc : Col J g) {a b : Fin Δ} {F : W → Prop}
    (hF : ∀ v w, J.Adj v w → (g v w = a ∨ g v w = b) → (F v ↔ F w)) : Col J (sw g a b F) := by
  refine ⟨fun v w h => ?_, fun v w w' h h' he => ?_⟩
  · by_cases hm : g v w = a ∨ g v w = b
    · have hFvw := hF v w h hm
      have hs : g w v = g v w := hc.1 w v h.symm
      simp only [sw, hs]
      by_cases hv : F v
      · rw [if_pos hv, if_pos (hFvw.1 hv)]
      · rw [if_neg hv, if_neg (fun h' => hv (hFvw.2 h'))]
    · have hs : g w v = g v w := hc.1 w v h.symm
      have : Equiv.swap a b (g v w) = g v w :=
        Equiv.swap_apply_of_ne_of_ne (fun h' => hm (Or.inl h')) (fun h' => hm (Or.inr h'))
      simp only [sw, hs, this]
      split_ifs <;> rfl
  · simp only [sw] at he
    by_cases hv : F v
    · rw [if_pos hv, if_pos hv] at he
      exact hc.2 v w w' h h' (Equiv.injective _ he)
    · rw [if_neg hv, if_neg hv] at he
      exact hc.2 v w w' h h' he
lemma sw_cov (g : W → W → Fin Δ) (a b : Fin Δ) (F : W → Prop) (c : Fin Δ) (v : W) :
    Cov J (sw g a b F) c v ↔ (if F v then Cov J g (Equiv.swap a b c) v else Cov J g c v) := by
  unfold Cov sw
  by_cases hv : F v
  · simp only [if_pos hv]
    constructor
    · rintro ⟨w, hw, he⟩
      exact ⟨w, hw, by rw [← he]; simp⟩
    · rintro ⟨w, hw, he⟩
      exact ⟨w, hw, by rw [he]; simp⟩
  · simp only [if_neg hv]
lemma cov_swap_of_nonend {a b : Fin Δ} {v : W} (hn : ¬ IsEnd J g a b v) (c : Fin Δ) :
    Cov J g (Equiv.swap a b c) v ↔ Cov J g c v := by
  have h : Cov J g a v ↔ Cov J g b v := by
    unfold IsEnd at hn; tauto
  by_cases hca : c = a
  · subst hca; rw [Equiv.swap_apply_left]; exact h.symm
  · by_cases hcb : c = b
    · subst hcb; rw [Equiv.swap_apply_right]; exact h
    · rw [Equiv.swap_apply_of_ne_of_ne hca hcb]
lemma switch_main (hc : Col J g) {a b : Fin Δ} (hab : a ≠ b) (P : Finset W)
    (hPe : ∀ v ∈ P, IsEnd J g a b v) (hPcl : ∀ v ∈ P, iota J g a b v ∈ P) :
    ∃ g' : W → W → Fin Δ, Col J g' ∧ ∀ c v, Cov J g' c v ↔
      (if v ∈ P then Cov J g (Equiv.swap a b c) v else Cov J g c v) := by
  set F : W → Prop := fun v => ∃ e ∈ P, (KG J g a b).Reachable e v with hFdef
  have hF : ∀ v w, J.Adj v w → (g v w = a ∨ g v w = b) → (F v ↔ F w) := by
    intro v w h hm
    have hadj : (KG J g a b).Adj v w := ⟨h, hm, by rw [hc.1 w v h.symm]; exact hm⟩
    constructor
    · rintro ⟨e, he, hr⟩; exact ⟨e, he, hr.trans hadj.reachable⟩
    · rintro ⟨e, he, hr⟩; exact ⟨e, he, hr.trans hadj.symm.reachable⟩
  refine ⟨sw g a b F, sw_col hc hF, fun c v => ?_⟩
  rw [sw_cov]
  by_cases hvP : v ∈ P
  · have : F v := ⟨v, hvP, Reachable.refl v⟩
    rw [if_pos this, if_pos hvP]
  · rw [if_neg hvP]
    by_cases hFv : F v
    · rw [if_pos hFv]
      apply cov_swap_of_nonend
      intro hend
      obtain ⟨e, he, hr⟩ := hFv
      by_cases hve : v = e
      · exact hvP (hve ▸ he)
      · have := iota_unique hc hab (hPe e he) hend hve hr
        exact hvP (this ▸ hPcl e he)
    · rw [if_neg hFv]
end Kempe
end B1
namespace B1
section Counting
open Classical
variable {W : Type*} [Fintype W] {J : SimpleGraph W} {Δ : ℕ}
noncomputable def MM (J : SimpleGraph W) (g : W → W → Fin Δ) (c : Fin Δ) (q : W → Prop) (w : W → ℤ) : ℤ :=
  ∑ v, if q v ∧ Cov J g c v then w v else 0
noncomputable def eps (J : SimpleGraph W) (g : W → W → Fin Δ) (a b : Fin Δ) (v : W) : ℤ :=
  (if Cov J g a v then 1 else 0) - (if Cov J g b v then 1 else 0)
lemma eps_end {g : W → W → Fin Δ} {a b : Fin Δ} {v : W} (h : IsEnd J g a b v) :
    eps J g a b v = 1 ∨ eps J g a b v = -1 := by
  unfold eps; unfold IsEnd at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
lemma K1 {g : W → W → Fin Δ} {a b : Fin Δ} (q : W → Prop) (w : W → ℤ) :
    ∑ v ∈ univ.filter (fun v => IsEnd J g a b v), (if q v then eps J g a b v * w v else 0) =
      MM J g a q w - MM J g b q w := by
  unfold MM
  rw [← sum_sub_distrib, sum_filter]
  apply sum_congr rfl
  intro v _
  unfold eps IsEnd
  by_cases hq : q v <;> by_cases h1 : Cov J g a v <;> by_cases h2 : Cov J g b v <;> simp [hq, h1, h2]
lemma sum_sq_change (δ δ' : Fin Δ → ℤ) (a b : Fin Δ) (hab : a ≠ b)
    (h : ∀ c, c ≠ a → c ≠ b → δ' c = δ c) :
    ∑ c, δ' c ^ 2 = ∑ c, δ c ^ 2 + (δ' a ^ 2 - δ a ^ 2) + (δ' b ^ 2 - δ b ^ 2) := by
  have key : ∀ c, δ' c ^ 2 = δ c ^ 2 + ((if c = a then δ' a ^ 2 - δ a ^ 2 else 0) +
      (if c = b then δ' b ^ 2 - δ b ^ 2 else 0)) := by
    intro c
    by_cases hca : c = a
    · subst hca; simp [hab]
    · by_cases hcb : c = b
      · subst hcb; simp [hca]
      · simp [hca, hcb, h c hca hcb]
  rw [sum_congr rfl (fun c _ => key c), sum_add_distrib, sum_add_distrib]
  simp [sum_ite_eq', add_assoc]
lemma sq_drop (δ δ' : Fin Δ → ℤ) {a b : Fin Δ} (hab : a ≠ b) (τ : ℤ)
    (h : ∀ c, δ' c = δ c + ((if c = a then -τ else 0) + (if c = b then τ else 0)))
    (h0 : 0 < τ) (h1 : τ < δ a - δ b) : ∑ c, δ' c ^ 2 < ∑ c, δ c ^ 2 := by
  rw [sum_sq_change δ δ' a b hab (fun c hca hcb => by rw [h c]; simp [hca, hcb])]
  have ha : δ' a = δ a - τ := by rw [h a]; simp [hab]; ring
  have hb : δ' b = δ b + τ := by rw [h b]; simp [hab.symm]
  rw [ha, hb]
  nlinarith [mul_pos h0 (by linarith : 0 < δ a - δ b - τ)]
lemma MM_switch {g g' : W → W → Fin Δ} {a b : Fin Δ} (hab : a ≠ b) {P : Finset W}
    (hPe : ∀ v ∈ P, IsEnd J g a b v)
    (hcov : ∀ c v, Cov J g' c v ↔ (if v ∈ P then Cov J g (Equiv.swap a b c) v else Cov J g c v))
    (q : W → Prop) (w : W → ℤ) (c : Fin Δ) :
    MM J g' c q w = MM J g c q w +
      ((if c = a then -(∑ v ∈ P, if q v then eps J g a b v * w v else 0) else 0) +
       (if c = b then (∑ v ∈ P, if q v then eps J g a b v * w v else 0) else 0)) := by
  unfold MM
  have key : ∀ v, (if q v ∧ Cov J g' c v then w v else 0) =
      (if q v ∧ Cov J g c v then w v else 0) +
      ((if c = a then -(if v ∈ P then (if q v then eps J g a b v * w v else 0) else 0) else 0) +
       (if c = b then (if v ∈ P then (if q v then eps J g a b v * w v else 0) else 0) else 0)) := by
    intro v
    by_cases hv : v ∈ P
    · have hend := hPe v hv
      have hc := hcov c v
      rw [if_pos hv] at hc
      by_cases hca : c = a
      · subst hca
        rw [Equiv.swap_apply_left] at hc
        unfold eps; unfold IsEnd at hend
        simp only [if_pos hv, hab.symm, if_true, if_false]
        by_cases hq : q v
        · rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [hq, h1, h2, hc, hab, hab.symm]
        · simp [hq]
      · by_cases hcb : c = b
        · subst hcb
          rw [Equiv.swap_apply_right] at hc
          unfold eps; unfold IsEnd at hend
          simp only [if_pos hv, hca, if_true, if_false]
          by_cases hq : q v
          · rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [hq, h1, h2, hc, hab, hab.symm]
          · simp [hq]
        · rw [Equiv.swap_apply_of_ne_of_ne hca hcb] at hc
          simp [hca, hcb, hc]
    · have hc := hcov c v
      rw [if_neg hv] at hc
      simp [hv, hc]
  have hsum : ∀ (t : W → ℤ), ∑ v, (if v ∈ P then t v else 0) = ∑ v ∈ P, t v := by
    intro t; rw [sum_ite_mem, univ_inter]
  by_cases hca : c = a
  · subst hca
    have hcb : ¬ c = b := hab
    have key' := key
    simp only [if_true, if_false, hcb, add_zero] at key'
    rw [sum_congr rfl (fun v _ => key' v), sum_add_distrib, sum_neg_distrib,
      hsum (fun v => if q v then eps J g c b v * w v else 0)]
    simp only [if_true, if_false, hcb, add_zero]
  · by_cases hcb : c = b
    · subst hcb
      have key' := key
      simp only [if_true, if_false, hca, zero_add] at key'
      rw [sum_congr rfl (fun v _ => key' v), sum_add_distrib,
        hsum (fun v => if q v then eps J g a c v * w v else 0)]
      simp only [if_true, if_false, hca, zero_add]
    · have key' := key
      simp only [if_false, hca, hcb, add_zero] at key'
      rw [sum_congr rfl (fun v _ => key' v)]
      simp only [if_false, hca, hcb, add_zero]
end Counting
end B1
namespace B1
section Main
open Classical
variable {W : Type*} [Fintype W] {J : SimpleGraph W} {Δ k : ℕ}
def QP (part : W → Option (Fin k)) (i : Fin k) : W → Prop := fun v => part v = some i
structure Inv (J : SimpleGraph W) (part : W → Option (Fin k)) (signed : Fin k → Bool)
    (sgn : W → ℤ) (d : Fin k → ℤ) (f g : W → W → Fin Δ) : Prop where
  col : Col J g
  U : ∀ c u, part u = none → Cov J g c u
  par : ∀ i c, MM J g c (QP part i) (fun _ => 1) % 2 = MM J f c (QP part i) (fun _ => 1) % 2
  evn : ∀ i, signed i = true → ∀ c, (MM J g c (QP part i) sgn - d i) % 2 = 0
  tot : ∀ i, signed i = true → ∑ c, MM J g c (QP part i) sgn = (Δ : ℤ) * d i
variable {part : W → Option (Fin k)} {signed : Fin k → Bool} {sgn : W → ℤ} {d : Fin k → ℤ}
  {f g : W → W → Fin Δ} {a b : Fin Δ}
end Main
end B1
namespace B1
section Phase
open Classical
variable {W : Type*} [Fintype W] {J : SimpleGraph W} {Δ k : ℕ}
  {part : W → Option (Fin k)} {signed : Fin k → Bool} {sgn : W → ℤ} {d : Fin k → ℤ}
  {f g : W → W → Fin Δ} {a b : Fin Δ}
end Phase
end B1
namespace B1
section Phase2
open Classical
variable {W : Type*} [Fintype W] {J : SimpleGraph W} {Δ k : ℕ}
  {part : W → Option (Fin k)} {signed : Fin k → Bool} {sgn : W → ℤ} {d : Fin k → ℤ}
  {f g : W → W → Fin Δ} {a b : Fin Δ}
end Phase2
end B1
namespace B1
open Classical
section Conv
variable {W : Type*} [Fintype W] {J : SimpleGraph W} {Δ : ℕ}
lemma ncard_eq_MM (g : W → W → Fin Δ) (c : Fin Δ) (q : W → Prop) :
    (({v | q v ∧ Cov J g c v} : Set W).ncard : ℤ) = MM J g c q (fun _ => 1) := by
  have : ({v | q v ∧ Cov J g c v} : Set W).toFinset = univ.filter (fun v => q v ∧ Cov J g c v) := by
    ext v; simp
  rw [Set.ncard_eq_toFinset_card', this, Finset.card_filter]
  unfold MM
  push_cast
  apply Finset.sum_congr rfl
  intro v _
  split_ifs <;> simp
end Conv
end B1
end OverfullExplicit.Leaves.B1
end
section
namespace OverfullExplicit.Leaves.Repair
namespace Bal
open Finset Classical
end Bal
namespace Bal
open Finset Classical
section Matrix
variable {ι κ : Type} [Fintype ι] [Fintype κ]
end Matrix
end Bal
namespace Bal
open Finset Classical
end Bal
namespace Bal
open Finset Classical
section Class
variable {ι κ : Type} [Fintype ι] [Fintype κ]
end Class
section Template
variable {κ : Type}
end Template
end Bal
namespace Bal
open Finset Classical
section Reservoir
variable {ι κ : Type} [Fintype ι] [Fintype κ]
end Reservoir
end Bal
namespace Bal
open Finset Classical
section Combine
variable {ι κ : Type} [Fintype ι] [Fintype κ]
end Combine
end Bal
namespace RepairD
open Finset Classical
open OverfullExplicit.Leaves.B1.B1 (Col Cov)
noncomputable section
noncomputable def alpha : ℝ := 1 / 2 ^ 35
def C5H : Prop :=
  ∀ (E : Type) [Fintype E] (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ),
    (∀ e, lab e 0 ≠ lab e 1) →
    (∀ x, Even {i : E × Fin 2 | lab i.1 i.2 = x}.ncard) →
    (∀ (S : Set (Fin 4)) (x : Fin 4) (F : ℕ),
      2 * {i : E × Fin 2 | lab i.1 i.2 = x ∧ prt i.1 i.2 = F ∧ (lab i.1 0 ∈ S ↔ lab i.1 1 ∉ S)}.ncard
        ≤ {e | lab e 0 ∈ S ↔ lab e 1 ∉ S}.ncard) →
    ∃ col : E → ℕ, (∀ j x, {i : E × Fin 2 | col i.1 = j ∧ lab i.1 i.2 = x}.ncard ∈ ({0, 2} : Set ℕ)) ∧
      ∀ i i' : E × Fin 2, i ≠ i' → col i.1 = col i'.1 → lab i.1 i.2 = lab i'.1 i'.2 →
        prt i.1 i.2 ≠ prt i'.1 i'.2
section Defs
variable {W : Type} {Δ : ℕ}
def cnt (J : SimpleGraph W) (f : W → W → Fin Δ) (c : Fin Δ) (q : W → Prop) : ℕ :=
  {v | q v ∧ Cov J f c v}.ncard
def Good (J : SimpleGraph W) (part : W → Option (Fin 4)) (p : Fin 4 → ℕ) (f : W → W → Fin Δ)
    (c : Fin Δ) : Prop :=
  (∀ u, part u = none → Cov J f c u) ∧ ∀ i, (cnt J f c (fun v => part v = some i) + p i) % 2 = 0
def CutOdd (Δ : ℕ) [Fintype W] (J : SimpleGraph W) (part : W → Option (Fin 4)) (p : Fin 4 → ℕ) : Prop :=
  ∀ (S : Finset W) (I : Finset (Fin 4)), (∀ v i, part v = some i → (v ∈ S ↔ i ∈ I)) →
    ({v | v ∈ S ∧ part v = none}.ncard + ∑ i ∈ I, p i) % 2 = 1 →
    Δ ≤ ∑ v ∈ S, {w | J.Adj v w ∧ (v ∈ S ↔ w ∉ S)}.ncard
def CutEven (Δ : ℕ) [Fintype W] (J : SimpleGraph W) (part : W → Option (Fin 4)) (p : Fin 4 → ℕ) : Prop :=
  ∀ (S : Finset W) (I : Finset (Fin 4)), (∀ v i, part v = some i → (v ∈ S ↔ i ∈ I)) →
    ({v | v ∈ S ∧ part v = none}.ncard + ∑ i ∈ I, p i) % 2 = 0 →
    ∀ v, 2 * {w | J.Adj v w ∧ (v ∈ S ↔ w ∉ S)}.ncard ≤ ∑ v ∈ S, {w | J.Adj v w ∧ (v ∈ S ↔ w ∉ S)}.ncard
def Near (Δ : ℕ) (J : SimpleGraph W) (part : W → Option (Fin 4)) (p : Fin 4 → ℕ) : Prop :=
  ∃ f : W → W → Fin Δ, Col J f ∧ {c | ¬ Good J part p f c}.ncard ≤ 2
def Sparse (Δ : ℕ) (J : SimpleGraph W) (part : W → Option (Fin 4)) : Prop :=
  (∀ u, part u = none →
    ({w | J.Adj u w ∧ ¬ (part w ≠ none ∧ {x | J.Adj w x}.ncard = 1)}.ncard : ℝ) ≤ 41 * alpha * Δ) ∧
  ∀ u, part u = none → ∀ i : Fin 4, 8 * alpha * Δ ≤ ({w | J.Adj u w ∧ part w = some i}.ncard : ℝ) →
    ∀ w, J.Adj u w → part w = some i → (part w ≠ none ∧ {x | J.Adj w x}.ncard = 1)
noncomputable def rep (R : Fin 4 → Fin 4 → Prop) (i : Fin 4) : Fin 4 :=
  (univ.filter fun j => Relation.EqvGen R i j).min' ⟨i, by simp [Relation.EqvGen.refl]⟩
def LinkE (Δ : ℕ) (J : SimpleGraph W) (part : W → Option (Fin 4)) : Set (W × W) :=
  {e | part e.1 = none ∧ J.Adj e.1 e.2 ∧ ∃ i, part e.2 = some i ∧
    8 * alpha * Δ ≤ ({x | J.Adj e.1 x ∧ part x = some i}.ncard : ℝ)}
abbrev Wd (Δ : ℕ) (J : SimpleGraph W) (part : W → Option (Fin 4)) : Type :=
  W ⊕ {e : W × W // e ∈ LinkE Δ J part}
def Jd (Δ : ℕ) (J : SimpleGraph W) (part : W → Option (Fin 4)) : SimpleGraph (Wd Δ J part) where
  Adj a b := match a, b with
    | Sum.inl x, Sum.inl y => J.Adj x y ∧ (x, y) ∉ LinkE Δ J part ∧ (y, x) ∉ LinkE Δ J part
    | Sum.inl x, Sum.inr e => e.1.1 = x
    | Sum.inr e, Sum.inl x => e.1.1 = x
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    intro a b h
    rcases a with x | e <;> rcases b with y | e' <;> simp_all [and_comm]
    · exact h.2.symm⟩
  loopless := ⟨by
    intro a h
    rcases a with x | e
    · exact h.1.ne rfl
    · exact h⟩
def partd (Δ : ℕ) (J : SimpleGraph W) (part : W → Option (Fin 4)) : Wd Δ J part → Option (Fin 4) :=
  Sum.elim part (fun e => part e.1.2)
end Defs
namespace KempeB1
open SimpleGraph OverfullExplicit.Leaves.B1.B1
section KempeExtra
open Classical
variable {W : Type*} [Fintype W] {J : SimpleGraph W} {Δ : ℕ} {g : W → W → Fin Δ}
lemma switch_main_F (hc : Col J g) {a b : Fin Δ} (hab : a ≠ b) (P : Finset W)
    (hPe : ∀ v ∈ P, IsEnd J g a b v) (hPcl : ∀ v ∈ P, iota J g a b v ∈ P) :
    Col J (sw g a b (fun v => ∃ e ∈ P, (KG J g a b).Reachable e v)) ∧
      ∀ c v, Cov J (sw g a b (fun v => ∃ e ∈ P, (KG J g a b).Reachable e v)) c v ↔
        (if v ∈ P then Cov J g (Equiv.swap a b c) v else Cov J g c v) := by
  set F : W → Prop := fun v => ∃ e ∈ P, (KG J g a b).Reachable e v with hFdef
  have hF : ∀ v w, J.Adj v w → (g v w = a ∨ g v w = b) → (F v ↔ F w) := by
    intro v w h hm
    have hadj : (KG J g a b).Adj v w := ⟨h, hm, by rw [hc.1 w v h.symm]; exact hm⟩
    constructor
    · rintro ⟨e, he, hr⟩; exact ⟨e, he, hr.trans hadj.reachable⟩
    · rintro ⟨e, he, hr⟩; exact ⟨e, he, hr.trans hadj.symm.reachable⟩
  refine ⟨sw_col hc hF, fun c v => ?_⟩
  rw [sw_cov]
  by_cases hvP : v ∈ P
  · have : F v := ⟨v, hvP, SimpleGraph.Reachable.refl v⟩
    rw [if_pos this, if_pos hvP]
  · rw [if_neg hvP]
    by_cases hFv : F v
    · rw [if_pos hFv]
      apply cov_swap_of_nonend
      intro hend
      obtain ⟨e, he, hr⟩ := hFv
      by_cases hve : v = e
      · exact hvP (hve ▸ he)
      · have := iota_unique hc hab (hPe e he) hend hve hr
        exact hvP (this ▸ hPcl e he)
    · rw [if_neg hFv]
lemma ncard_symmDiff_parity {α : Type*} (A B : Set α) (hA : A.Finite) (hB : B.Finite) :
    (symmDiff A B).ncard % 2 = (A.ncard + B.ncard) % 2 := by
  have h1 : symmDiff A B = (A \ B) ∪ (B \ A) := Set.symmDiff_def A B
  have hd : Disjoint (A \ B) (B \ A) := by
    rw [Set.disjoint_left]; rintro x ⟨h1, h2⟩ ⟨h3, h4⟩; exact h2 h3
  rw [h1, Set.ncard_union_eq hd (hA.diff) (hB.diff)]
  have e1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard A B hA
  have e2 := Set.ncard_inter_add_ncard_sdiff_eq_ncard B A hB
  rw [Set.inter_comm B A] at e2
  omega
lemma parity_swap {g g' : W → W → Fin Δ} {a b : Fin Δ} (P : Finset W)
    (hPe : ∀ v ∈ P, IsEnd J g a b v)
    (hcov : ∀ c v, Cov J g' c v ↔ (if v ∈ P then Cov J g (Equiv.swap a b c) v else Cov J g c v))
    (q : W → Prop) (c : Fin Δ) :
    {v | q v ∧ Cov J g' c v}.ncard % 2 =
      ({v | q v ∧ Cov J g c v}.ncard + (if c = a ∨ c = b then (P.filter q).card else 0)) % 2 := by
  by_cases hc : c = a ∨ c = b
  · rw [if_pos hc]
    have hset : {v | q v ∧ Cov J g' c v} =
        symmDiff {v | q v ∧ Cov J g c v} ((P.filter q : Finset W) : Set W) := by
      ext v
      simp only [Set.mem_setOf_eq, Set.mem_symmDiff, Finset.coe_filter]
      rw [hcov]
      by_cases hv : v ∈ P
      · rw [if_pos hv]
        have hend := hPe v hv
        unfold IsEnd at hend
        rcases hc with rfl | rfl
        · by_cases hq : q v <;> by_cases h1 : Cov J g c v <;> by_cases h2 : Cov J g b v <;>
            simp_all [Equiv.swap_apply_left]
        · by_cases hq : q v <;> by_cases h1 : Cov J g c v <;> by_cases h2 : Cov J g a v <;>
            simp_all [Equiv.swap_apply_right]
      · rw [if_neg hv]
        by_cases hq : q v <;> simp [hq, hv]
    rw [hset, ncard_symmDiff_parity _ _ (Set.toFinite _) (Finset.finite_toSet _), Set.ncard_coe_finset]
  · rw [if_neg hc]
    have hset : {v | q v ∧ Cov J g' c v} = {v | q v ∧ Cov J g c v} := by
      ext v
      simp only [Set.mem_setOf_eq]
      rw [hcov]
      have hca : c ≠ a := fun h => hc (Or.inl h)
      have hcb : c ≠ b := fun h => hc (Or.inr h)
      rw [Equiv.swap_apply_of_ne_of_ne hca hcb]
      split_ifs <;> rfl
    rw [hset]; simp
lemma card_filter_four_even {a b c d : W} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) (q : W → Prop) (h1 : q a ↔ q c) (h2 : q b ↔ q d) :
    Even (({a, b, c, d} : Finset W).filter q).card := by
  by_cases hqa : q a <;> by_cases hqb : q b
  · have hqc := h1.1 hqa; have hqd := h2.1 hqb
    rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton,
      if_pos hqa, if_pos hqb, if_pos hqc, if_pos hqd]
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]
    decide
  · have hqc := h1.1 hqa; have hqd : ¬ q d := fun h => hqb (h2.2 h)
    rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton,
      if_pos hqa, if_neg hqb, if_pos hqc, if_neg hqd]
    rw [Finset.card_insert_of_notMem (by simp [hac]), Finset.card_insert_of_notMem (by simp), Finset.card_empty]
    decide
  · have hqc : ¬ q c := fun h => hqa (h1.2 h); have hqd := h2.1 hqb
    rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton,
      if_neg hqa, if_pos hqb, if_neg hqc, if_pos hqd]
    rw [Finset.card_insert_of_notMem (by simp [hbd]), Finset.card_singleton]
    decide
  · have hqc : ¬ q c := fun h => hqa (h1.2 h); have hqd : ¬ q d := fun h => hqb (h2.2 h)
    rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton,
      if_neg hqa, if_neg hqb, if_neg hqc, if_neg hqd]
    simp
lemma sw_agree {a b c : Fin Δ} (F : W → Prop) (hca : c ≠ a) (hcb : c ≠ b) {v w : W} :
    (sw g a b F v w = c ↔ g v w = c) := by
  unfold sw
  split_ifs with hF
  · rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne hca hcb]
  · exact Iff.rfl
end KempeExtra
end KempeB1
lemma eqv_rep (R : Fin 4 → Fin 4 → Prop) (i : Fin 4) : Relation.EqvGen R i (rep R i) := by
  exact (Finset.mem_filter.1 (Finset.min'_mem (univ.filter fun j => Relation.EqvGen R i j) ⟨i, by simp [Relation.EqvGen.refl]⟩)).2
lemma rep_le (R : Fin 4 → Fin 4 → Prop) {i l : Fin 4} (h : Relation.EqvGen R i l) : rep R i ≤ l :=
  Finset.min'_le _ _ (by simpa using h)
lemma rep_eq_of_eqv (R : Fin 4 → Fin 4 → Prop) {i j : Fin 4} (h : Relation.EqvGen R i j) :
    rep R i = rep R j := by
  have hs : Equivalence (Relation.EqvGen R) := Relation.EqvGen.is_equivalence R
  apply le_antisymm
  · exact rep_le R (hs.trans h (eqv_rep R j))
  · exact rep_le R (hs.trans (hs.symm h) (eqv_rep R i))
section Tree
variable {Δ : ℕ} {σ : Type}
lemma card_filter_eq_ncard {α : Type*} [Fintype α] (q : α → Prop) :
    (univ.filter q).card = {a | q a}.ncard := by
  rw [← Set.ncard_coe_finset]; congr 1; ext a; simp
end Tree
section B2
variable {W : Type} [Fintype W] {Δ : ℕ}
def addE (J : SimpleGraph W) (u v : W) : SimpleGraph W := J ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
lemma addE_adj {J : SimpleGraph W} {u v : W} (huv : u ≠ v) {a b : W} :
    (addE J u v).Adj a b ↔ J.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  simp only [addE, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
    Sym2.eq_iff]
  constructor
  · rintro (h | ⟨h | h, _⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl h, by rw [h.1, h.2]; exact huv⟩
    · exact Or.inr ⟨Or.inr h, by rw [h.1, h.2]; exact huv.symm⟩
def addG (J : SimpleGraph W) (G : Finset (W × W)) : SimpleGraph W where
  Adj x y := x ≠ y ∧ (J.Adj x y ∨ (x, y) ∈ G ∨ (y, x) ∈ G)
  symm := ⟨fun x y h => ⟨h.1.symm, by rcases h.2 with h | h | h; exacts [Or.inl h.symm, Or.inr (Or.inr h), Or.inr (Or.inl h)]⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩
def VG (G : Finset (W × W)) : Finset W := G.image Prod.fst ∪ G.image Prod.snd
lemma mem_VG {G : Finset (W × W)} {v : W} : v ∈ VG G ↔ ∃ e ∈ G, e.1 = v ∨ e.2 = v := by
  unfold VG
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨e, he, h⟩ | ⟨e, he, h⟩)
    · exact ⟨e, he, Or.inl h⟩
    · exact ⟨e, he, Or.inr h⟩
  · rintro ⟨e, he, h | h⟩
    · exact Or.inl ⟨e, he, h⟩
    · exact Or.inr ⟨e, he, h⟩
def MatchG (G : Finset (W × W)) : Prop :=
  (∀ e ∈ G, e.1 ≠ e.2) ∧ ∀ e ∈ G, ∀ e' ∈ G, e ≠ e' → e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2
lemma insert_group {J : SimpleGraph W} {f : W → W → Fin Δ} (hf : Col J f) (G : Finset (W × W)) (hG : MatchG G)
    (hnew : ∀ e ∈ G, ¬ J.Adj e.1 e.2) (c : Fin Δ) (hfree : ∀ v ∈ VG G, ¬ Cov J f c v) :
    ∃ g : W → W → Fin Δ, Col (addG J G) g ∧ (∀ x y, J.Adj x y → g x y = f x y) ∧
      (∀ e ∈ G, g e.1 e.2 = c) ∧
      ∀ c' x, Cov (addG J G) g c' x ↔ Cov J f c' x ∨ (c' = c ∧ x ∈ VG G) := by
  classical
  let g : W → W → Fin Δ := fun x y => if (x, y) ∈ G ∨ (y, x) ∈ G then c else f x y
  have hgJ : ∀ x y, J.Adj x y → g x y = f x y := by
    intro x y h
    simp only [g]
    rw [if_neg]
    rintro (hxy | hxy)
    · exact hnew _ hxy h
    · exact hnew _ hxy h.symm
  have hgG : ∀ x y, ((x, y) ∈ G ∨ (y, x) ∈ G) → g x y = c := by
    intro x y h; simp only [g]; rw [if_pos h]
  have hxV : ∀ x y, ((x, y) ∈ G ∨ (y, x) ∈ G) → x ∈ VG G := by
    intro x y h
    rw [mem_VG]
    rcases h with h | h
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr rfl⟩
  have hG2 : ∀ x y y', ((x, y) ∈ G ∨ (y, x) ∈ G) → ((x, y') ∈ G ∨ (y', x) ∈ G) → y = y' := by
    intro x y y' h h'
    by_cases hyy : y = y'
    · exact hyy
    exfalso
    rcases h with h | h <;> rcases h' with h' | h'
    · exact (hG.2 _ h _ h' (fun e => hyy (congrArg Prod.snd e))).1 rfl
    · by_cases e : ((x, y) : W × W) = (y', x)
      · have e1 := congrArg Prod.fst e
        have e2 := congrArg Prod.snd e
        exact hG.1 _ h (by simp only at e1 e2 ⊢; rw [e2])
      · exact (hG.2 _ h _ h' e).2.1 rfl
    · by_cases e : ((y, x) : W × W) = (x, y')
      · have e1 := congrArg Prod.fst e
        have e2 := congrArg Prod.snd e
        exact hG.1 _ h (by simp only at e1 e2 ⊢; rw [e1])
      · exact (hG.2 _ h _ h' e).2.2.1 rfl
    · exact (hG.2 _ h _ h' (fun e => hyy (congrArg Prod.fst e))).2.2.2 rfl
  have hsymm : ∀ x y, ((x, y) ∈ G ∨ (y, x) ∈ G) ↔ ((y, x) ∈ G ∨ (x, y) ∈ G) := fun x y => or_comm
  refine ⟨g, ⟨?_, ?_⟩, hgJ, ?_, ?_⟩
  · intro x y h
    by_cases hc : (x, y) ∈ G ∨ (y, x) ∈ G
    · rw [hgG x y hc, hgG y x (or_comm.1 hc)]
    · have hJ : J.Adj x y := by
        rcases h.2 with h' | h' | h'
        · exact h'
        · exact absurd (Or.inl h') hc
        · exact absurd (Or.inr h') hc
      rw [hgJ x y hJ, hgJ y x hJ.symm, hf.1 x y hJ]
  · intro x y y' h h' hg
    by_cases hc : (x, y) ∈ G ∨ (y, x) ∈ G <;> by_cases hc' : (x, y') ∈ G ∨ (y', x) ∈ G
    · exact hG2 x y y' hc hc'
    · have hJ' : J.Adj x y' := by
        rcases h'.2 with h'' | h'' | h''
        · exact h''
        · exact absurd (Or.inl h'') hc'
        · exact absurd (Or.inr h'') hc'
      rw [hgG x y hc, hgJ x y' hJ'] at hg
      exact absurd ⟨y', hJ', hg.symm⟩ (hfree x (hxV x y hc))
    · have hJ : J.Adj x y := by
        rcases h.2 with h'' | h'' | h''
        · exact h''
        · exact absurd (Or.inl h'') hc
        · exact absurd (Or.inr h'') hc
      rw [hgG x y' hc', hgJ x y hJ] at hg
      exact absurd ⟨y, hJ, hg⟩ (hfree x (hxV x y' hc'))
    · have hJ : J.Adj x y := by
        rcases h.2 with h'' | h'' | h''
        · exact h''
        · exact absurd (Or.inl h'') hc
        · exact absurd (Or.inr h'') hc
      have hJ' : J.Adj x y' := by
        rcases h'.2 with h'' | h'' | h''
        · exact h''
        · exact absurd (Or.inl h'') hc'
        · exact absurd (Or.inr h'') hc'
      rw [hgJ x y hJ, hgJ x y' hJ'] at hg
      exact hf.2 x y y' hJ hJ' hg
  · intro e he
    exact hgG e.1 e.2 (Or.inl he)
  · intro c' x
    constructor
    · rintro ⟨w, hw, hgw⟩
      by_cases hc : (x, w) ∈ G ∨ (w, x) ∈ G
      · rw [hgG x w hc] at hgw
        exact Or.inr ⟨hgw.symm, hxV x w hc⟩
      · have hJ : J.Adj x w := by
          rcases hw.2 with h'' | h'' | h''
          · exact h''
          · exact absurd (Or.inl h'') hc
          · exact absurd (Or.inr h'') hc
        rw [hgJ x w hJ] at hgw
        exact Or.inl ⟨w, hJ, hgw⟩
    · rintro (⟨w, hw, hfw⟩ | ⟨rfl, hx⟩)
      · exact ⟨w, ⟨hw.ne, Or.inl hw⟩, by rw [hgJ x w hw]; exact hfw⟩
      · obtain ⟨e, he, h | h⟩ := mem_VG.1 hx
        · exact ⟨e.2, ⟨by rw [← h]; exact hG.1 e he, Or.inr (Or.inl (by rw [← h]; exact he))⟩,
            hgG x e.2 (Or.inl (by rw [← h]; exact he))⟩
        · exact ⟨e.1, ⟨by rw [← h]; exact (hG.1 e he).symm, Or.inr (Or.inr (by rw [← h]; exact he))⟩,
            hgG x e.1 (Or.inr (by rw [← h]; exact he))⟩
lemma VG_pair {u v x : W} : x ∈ VG {(u, v)} ↔ x = u ∨ x = v := by
  simp [VG, eq_comm]
lemma insert_one {J : SimpleGraph W} {f : W → W → Fin Δ} (hf : Col J f) {u v : W} (huv : u ≠ v)
    (hJ : ¬ J.Adj u v) {c : Fin Δ} (hcu : ¬ Cov J f c u) (hcv : ¬ Cov J f c v) :
    ∃ g : W → W → Fin Δ, Col (addE J u v) g ∧ (∀ a b, J.Adj a b → g a b = f a b) ∧
      g u v = c ∧
      ∀ c' x, Cov (addE J u v) g c' x ↔ Cov J f c' x ∨ (c' = c ∧ (x = u ∨ x = v)) := by
  have hE : addE J u v = addG J {(u, v)} := by
    ext a b
    rw [addE_adj huv]
    simp only [addG, Finset.mem_singleton, Prod.mk.injEq, and_comm (a := b = u)]
    exact ⟨fun h => ⟨by rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [h.ne, huv, huv.symm], h⟩,
      fun h => h.2⟩
  obtain ⟨g, hg, hgJ, hgG, hgC⟩ := insert_group hf {(u, v)}
    ⟨by simpa using huv, by simp⟩ (by simpa using hJ) c (fun x hx => by
      rcases VG_pair.1 hx with rfl | rfl; exacts [hcu, hcv])
  refine ⟨g, hE ▸ hg, hgJ, hgG _ (Finset.mem_singleton_self _), fun c' x => ?_⟩
  rw [hE, hgC, VG_pair]
lemma card_cov_le (J : SimpleGraph W) {f : W → W → Fin Δ} (u : W) :
    {c | Cov J f c u}.ncard ≤ {w | J.Adj u w}.ncard := by
  have : {c | Cov J f c u} = (fun w => f u w) '' {w | J.Adj u w} := by
    ext c; simp [Cov, and_comm]
  rw [this]; exact Set.ncard_image_le (Set.toFinite _)
def aSel (J : SimpleGraph W) (f : W → W → Fin Δ) (Sel : Finset (Fin Δ)) (u : W) : ℕ :=
  (Sel.filter fun c => Cov J f c u).card
lemma exists_freeSel {J : SimpleGraph W} {f : W → W → Fin Δ} {Sel : Finset (Fin Δ)} {u v : W}
    (h : aSel J f Sel u + aSel J f Sel v < Sel.card) :
    ∃ c ∈ Sel, ¬ Cov J f c u ∧ ¬ Cov J f c v := by
  by_contra hno
  push Not at hno
  have hsub : Sel ⊆ (Sel.filter fun c => Cov J f c u) ∪ (Sel.filter fun c => Cov J f c v) := by
    intro c hc
    by_cases hu : Cov J f c u
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hc, hu⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hc, hno c hc hu⟩)
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  unfold aSel at h
  omega
theorem greedySel (Sel : Finset (Fin Δ)) : ∀ (n : ℕ) (J J' : SimpleGraph W) (f : W → W → Fin Δ),
    {p : W × W | J'.Adj p.1 p.2 ∧ ¬ J.Adj p.1 p.2}.ncard = n →
    J ≤ J' → Col J f →
    (∀ u v, J'.Adj u v → ¬ J.Adj u v →
      aSel J f Sel u + {w | J'.Adj u w ∧ ¬ J.Adj u w}.ncard +
        (aSel J f Sel v + {w | J'.Adj v w ∧ ¬ J.Adj v w}.ncard) ≤ Sel.card + 1) →
    ∃ g, Col J' g ∧ (∀ a b, J.Adj a b → g a b = f a b) ∧ (∀ c x, Cov J f c x → Cov J' g c x) ∧
      (∀ a b, J'.Adj a b → ¬ J.Adj a b → g a b ∈ Sel) ∧
      ∀ q : W → Prop, (∀ u v, J'.Adj u v → ¬ J.Adj u v → (q u ↔ q v)) → ∀ c,
        {x | q x ∧ Cov J' g c x}.ncard % 2 = {x | q x ∧ Cov J f c x}.ncard % 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro J J' f hn hle hf hb
  by_cases h0 : n = 0
  · subst h0
    have hJ : J' ≤ J := by
      intro a b hab
      by_contra hnab
      have hfin : {p : W × W | J'.Adj p.1 p.2 ∧ ¬ J.Adj p.1 p.2}.Finite := Set.toFinite _
      have hem := (Set.ncard_eq_zero hfin).1 hn
      have : (a, b) ∈ {p : W × W | J'.Adj p.1 p.2 ∧ ¬ J.Adj p.1 p.2} := ⟨hab, hnab⟩
      rw [hem] at this; exact this
    have hEq : J = J' := le_antisymm hle hJ
    subst hEq
    exact ⟨f, hf, fun _ _ _ => rfl, fun _ _ h => h, fun _ _ h h' => absurd h h', fun _ _ _ => rfl⟩
  · have hpos : 0 < {p : W × W | J'.Adj p.1 p.2 ∧ ¬ J.Adj p.1 p.2}.ncard := by omega
    obtain ⟨⟨u, v⟩, hp⟩ := (Set.ncard_pos (Set.toFinite _)).1 hpos
    obtain ⟨huv', hnJ⟩ := hp
    have huv : u ≠ v := huv'.ne
    have hbd := hb u v huv' hnJ
    have hau : 1 ≤ {w | J'.Adj u w ∧ ¬ J.Adj u w}.ncard := by
      apply Nat.one_le_iff_ne_zero.2
      intro h0
      have := (Set.ncard_eq_zero (Set.toFinite _)).1 h0
      have hv : v ∈ {w | J'.Adj u w ∧ ¬ J.Adj u w} := ⟨huv', hnJ⟩
      rw [this] at hv; exact hv
    have hav : 1 ≤ {w | J'.Adj v w ∧ ¬ J.Adj v w}.ncard := by
      apply Nat.one_le_iff_ne_zero.2
      intro h0
      have := (Set.ncard_eq_zero (Set.toFinite _)).1 h0
      have hv : u ∈ {w | J'.Adj v w ∧ ¬ J.Adj v w} := ⟨huv'.symm, fun h => hnJ h.symm⟩
      rw [this] at hv; exact hv
    obtain ⟨c, hcS, hcu, hcv⟩ := exists_freeSel (J := J) (f := f) (Sel := Sel) (u := u) (v := v) (by omega)
    obtain ⟨f1, hf1, hf1J, hf1uv, hf1cov⟩ := insert_one hf huv hnJ hcu hcv
    have hle1 : addE J u v ≤ J' := by
      intro a b hab
      rcases (addE_adj huv).1 hab with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hle h
      · exact huv'
      · exact huv'.symm
    have hsub1 : {p : W × W | J'.Adj p.1 p.2 ∧ ¬ (addE J u v).Adj p.1 p.2}
        ⊂ {p : W × W | J'.Adj p.1 p.2 ∧ ¬ J.Adj p.1 p.2} := by
      refine ⟨?_, ?_⟩
      · intro p hp
        exact ⟨hp.1, fun h => hp.2 ((addE_adj huv).2 (Or.inl h))⟩
      · intro hsup
        have hmem : (u, v) ∈ {p : W × W | J'.Adj p.1 p.2 ∧ ¬ J.Adj p.1 p.2} := ⟨huv', hnJ⟩
        have := hsup hmem
        exact this.2 ((addE_adj huv).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have hcard1 := Set.ncard_lt_ncard hsub1 (Set.toFinite _)
    have hA : ∀ x, aSel (addE J u v) f1 Sel x ≤ aSel J f Sel x + (if x = u ∨ x = v then 1 else 0) := by
      intro x
      have hsub : (Sel.filter fun c' => Cov (addE J u v) f1 c' x) ⊆
          (Sel.filter fun c' => Cov J f c' x) ∪ (if x = u ∨ x = v then {c} else ∅) := by
        intro c' hc'
        simp only [Finset.mem_filter] at hc'
        rcases (hf1cov c' x).1 hc'.2 with h | ⟨rfl, hx⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hc'.1, h⟩)
        · apply Finset.mem_union_right; rw [if_pos hx]; simp
      refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
      unfold aSel
      split_ifs <;> simp
    have ha : ∀ x, {w | J'.Adj x w ∧ (addE J u v).Adj x w = False}.ncard = 0 ∨ True := fun _ => Or.inr trivial
    have haN : ∀ x, {w | J'.Adj x w ∧ ¬ J.Adj x w}.ncard =
        {w | J'.Adj x w ∧ ¬ (addE J u v).Adj x w}.ncard + (if x = u ∨ x = v then 1 else 0) := by
      intro x
      by_cases hx : x = u ∨ x = v
      · rw [if_pos hx]
        rcases hx with hx | hx
        · rw [hx]
          have : {w | J'.Adj u w ∧ ¬ J.Adj u w} =
              insert v {w | J'.Adj u w ∧ ¬ (addE J u v).Adj u w} := by
            ext w
            simp only [Set.mem_setOf_eq, Set.mem_insert_iff, addE_adj huv]
            constructor
            · rintro ⟨h1, h2⟩
              by_cases hw : w = v
              · exact Or.inl hw
              · right; refine ⟨h1, ?_⟩
                rintro (h | ⟨_, h⟩ | ⟨h, _⟩)
                · exact h2 h
                · exact hw h
                · exact huv h
            · rintro (rfl | ⟨h1, h2⟩)
              · exact ⟨huv', hnJ⟩
              · exact ⟨h1, fun h => h2 (Or.inl h)⟩
          rw [this, Set.ncard_insert_of_notMem]
          · intro h
            exact h.2 ((addE_adj huv).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        · rw [hx]
          have : {w | J'.Adj v w ∧ ¬ J.Adj v w} =
              insert u {w | J'.Adj v w ∧ ¬ (addE J u v).Adj v w} := by
            ext w
            simp only [Set.mem_setOf_eq, Set.mem_insert_iff, addE_adj huv]
            constructor
            · rintro ⟨h1, h2⟩
              by_cases hw : w = u
              · exact Or.inl hw
              · right; refine ⟨h1, ?_⟩
                rintro (h | ⟨h, _⟩ | ⟨_, h⟩)
                · exact h2 h
                · exact huv h.symm
                · exact hw h
            · rintro (rfl | ⟨h1, h2⟩)
              · exact ⟨huv'.symm, fun h => hnJ h.symm⟩
              · exact ⟨h1, fun h => h2 (Or.inl h)⟩
          rw [this, Set.ncard_insert_of_notMem]
          · intro h
            exact h.2 ((addE_adj huv).2 (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      · rw [if_neg hx]
        have : {w | J'.Adj x w ∧ ¬ J.Adj x w} = {w | J'.Adj x w ∧ ¬ (addE J u v).Adj x w} := by
          ext w
          simp only [Set.mem_setOf_eq, addE_adj huv]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨h1, ?_⟩
            rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
            · exact h2 h
            · exact hx (Or.inl h)
            · exact hx (Or.inr h)
          · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 (Or.inl h)⟩
        rw [this]; simp
    obtain ⟨g, hg, hgJ1, hgcov, hgS, hgpar⟩ := ih _ (by omega) (addE J u v) J' f1 rfl hle1 hf1
      (by
        intro a b hab hnab
        have h1 := hb a b hab (fun h => hnab ((addE_adj huv).2 (Or.inl h)))
        have := hA a; have := hA b; have := haN a; have := haN b
        omega)
    refine ⟨g, hg, fun a b h => ?_, fun c' x h => ?_, fun a b hab hnab => ?_, fun q hq c' => ?_⟩
    · rw [hgJ1 _ _ ((addE_adj huv).2 (Or.inl h)), hf1J _ _ h]
    · exact hgcov _ _ ((hf1cov c' x).2 (Or.inl h))
    · by_cases hJ1 : (addE J u v).Adj a b
      · rcases (addE_adj huv).1 hJ1 with h | h | h
        · exact absurd h hnab
        · rw [hgJ1 _ _ hJ1, h.1, h.2, hf1uv]; exact hcS
        · rw [hgJ1 _ _ hJ1, h.1, h.2, ← hf1.1 u v ((addE_adj huv).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))), hf1uv]
          exact hcS
      · exact hgS a b hab hJ1
    · rw [hgpar q (fun a b hab hnab => hq a b hab (fun h => hnab ((addE_adj huv).2 (Or.inl h)))) c']
      have hquv : q u ↔ q v := hq u v huv' hnJ
      by_cases hcc : c' = c
      · subst hcc
        by_cases hqu : q u
        · have hqv : q v := hquv.1 hqu
          have : {x | q x ∧ Cov (addE J u v) f1 c' x} =
              insert u (insert v {x | q x ∧ Cov J f c' x}) := by
            ext x
            simp only [Set.mem_setOf_eq, Set.mem_insert_iff, hf1cov]
            constructor
            · rintro ⟨hq', h | ⟨_, rfl | rfl⟩⟩
              · exact Or.inr (Or.inr ⟨hq', h⟩)
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
            · rintro (rfl | rfl | ⟨hq', h⟩)
              · exact ⟨hqu, Or.inr ⟨by simp, Or.inl rfl⟩⟩
              · exact ⟨hqv, Or.inr ⟨by simp, Or.inr rfl⟩⟩
              · exact ⟨hq', Or.inl h⟩
          rw [this, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem]
          · omega
          · intro h; exact hcv h.2
          · intro h
            rcases h with rfl | h
            · exact huv rfl
            · exact hcu h.2
        · have hqv : ¬ q v := fun h => hqu (hquv.2 h)
          have : {x | q x ∧ Cov (addE J u v) f1 c' x} = {x | q x ∧ Cov J f c' x} := by
            ext x
            simp only [Set.mem_setOf_eq, hf1cov]
            constructor
            · rintro ⟨hq', h | ⟨_, rfl | rfl⟩⟩
              · exact ⟨hq', h⟩
              · exact absurd hq' hqu
              · exact absurd hq' hqv
            · rintro ⟨hq', h⟩; exact ⟨hq', Or.inl h⟩
          rw [this]
      · have : {x | q x ∧ Cov (addE J u v) f1 c' x} = {x | q x ∧ Cov J f c' x} := by
          ext x
          simp only [Set.mem_setOf_eq, hf1cov]
          constructor
          · rintro ⟨hq', h | ⟨h, _⟩⟩
            · exact ⟨hq', h⟩
            · exact absurd h hcc
          · rintro ⟨hq', h⟩; exact ⟨hq', Or.inl h⟩
        rw [this]
theorem greedy (n : ℕ) (J J' : SimpleGraph W) (f : W → W → Fin Δ)
    (hn : {p : W × W | J'.Adj p.1 p.2 ∧ ¬ J.Adj p.1 p.2}.ncard = n)
    (hle : J ≤ J') (hf : Col J f)
    (hdeg : ∀ u v, J'.Adj u v → ¬ J.Adj u v → {w | J'.Adj u w}.ncard + {w | J'.Adj v w}.ncard ≤ Δ + 1) :
    ∃ g, Col J' g ∧ (∀ a b, J.Adj a b → g a b = f a b) ∧ (∀ c x, Cov J f c x → Cov J' g c x) ∧
      ∀ q : W → Prop, (∀ u v, J'.Adj u v → ¬ J.Adj u v → (q u ↔ q v)) → ∀ c,
        {x | q x ∧ Cov J' g c x}.ncard % 2 = {x | q x ∧ Cov J f c x}.ncard % 2 := by
  have hx : ∀ u, aSel J f univ u + {w | J'.Adj u w ∧ ¬ J.Adj u w}.ncard ≤ {w | J'.Adj u w}.ncard := by
    intro u
    have h1 : aSel J f univ u ≤ {w | J.Adj u w}.ncard := by
      unfold aSel; rw [card_filter_eq_ncard]; exact card_cov_le J u
    have h2 : {w | J.Adj u w}.ncard + {w | J'.Adj u w ∧ ¬ J.Adj u w}.ncard = {w | J'.Adj u w}.ncard := by
      rw [← Set.ncard_union_eq (Set.disjoint_left.2 fun w h h' => h'.2 h) (Set.toFinite _)
        (Set.toFinite _)]
      congr 1; ext w
      simp only [Set.mem_union, Set.mem_setOf_eq]
      exact ⟨fun h => h.elim (fun h => hle h) And.left,
        fun h => (Classical.em (J.Adj u w)).imp id fun h' => ⟨h, h'⟩⟩
    omega
  obtain ⟨g, h1, h2, h3, -, h5⟩ := greedySel univ n J J' f hn hle hf fun u v huv hnJ => by
    have := hdeg u v huv hnJ; have := hx u; have := hx v
    rw [Finset.card_univ, Fintype.card_fin]; omega
  exact ⟨g, h1, h2, h3, h5⟩
end B2
section Common
variable {W : Type} [Fintype W] {Δ : ℕ} (J : SimpleGraph W) [DecidableRel J.Adj]
  (part : W → Option (Fin 4)) (p : Fin 4 → ℕ)
lemma deg_eq_ncard (v : W) : J.degree v = {w | J.Adj v w}.ncard := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset]
  congr 1; ext w; simp
lemma cov_of_deg {g : W → W → Fin Δ} (hg : Col J g) {u : W} (hu : J.degree u = Δ) (c : Fin Δ) :
    Cov J g c u := by
  have hinj : Function.Injective (fun w : {w // J.Adj u w} => g u w.1) := by
    intro a b hab
    exact Subtype.ext (hg.2 u a.1 b.1 a.2 b.2 hab)
  have hcard : Fintype.card {w // J.Adj u w} = Fintype.card (Fin Δ) := by
    rw [Fintype.card_fin, ← hu, ← SimpleGraph.card_neighborFinset_eq_degree]
    rw [Fintype.card_subtype]; congr 1; ext w; simp
  have hb := (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hcard⟩
  obtain ⟨w, hw⟩ := hb.2 c
  exact ⟨w.1, w.2, hw⟩
lemma ncard_cov {g : W → W → Fin Δ} (hg : Col J g) (v : W) :
    {c | Cov J g c v}.ncard = J.degree v := by
  have : {c | Cov J g c v} = (fun w => g v w) '' {w | J.Adj v w} := by
    ext c; simp [Cov, and_comm]
  rw [this, deg_eq_ncard]
  exact Set.InjOn.ncard_image (fun a ha b hb hab => hg.2 v a b ha hb hab)
lemma cnt_eq_sum (g : W → W → Fin Δ) (c : Fin Δ) (q : W → Prop) :
    cnt J g c q = ∑ v, if q v ∧ Cov J g c v then 1 else 0 := by
  unfold cnt
  rw [← card_filter_eq_ncard, Finset.card_filter]
  apply Finset.sum_congr rfl; intro v _; split_ifs <;> rfl
lemma sum_cnt {g : W → W → Fin Δ} (hg : Col J g) (q : W → Prop) [DecidablePred q] :
    ∑ c, cnt J g c q = ∑ v, if q v then J.degree v else 0 := by
  simp only [cnt_eq_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hq : q v
  · simp only [hq, true_and, if_true]
    rw [← ncard_cov J hg v, ← card_filter_eq_ncard, Finset.card_filter]
  · simp [hq]
end Common
section Step6Defs
variable {W : Type}
end Step6Defs
section DetachA
variable {W : Type} [Fintype W] {Δ : ℕ} (J : SimpleGraph W) [DecidableRel J.Adj]
  (part : W → Option (Fin 4))
end DetachA
section DetachB
variable {W : Type} [Fintype W] {Δ : ℕ} (J : SimpleGraph W) [DecidableRel J.Adj]
  (part : W → Option (Fin 4)) (p : Fin 4 → ℕ)
lemma partd_inr (e : {e : W × W // e ∈ LinkE Δ J part}) : partd Δ J part (Sum.inr e) = part e.1.2 := rfl
end DetachB
section DetachC
variable {W : Type} [Fintype W] {Δ : ℕ} (J : SimpleGraph W) [DecidableRel J.Adj]
  (part : W → Option (Fin 4)) (p : Fin 4 → ℕ)
lemma sum_ncard_eq {V : Type} [Fintype V] (T : Finset V) (P : V → V → Prop) :
    ∑ v ∈ T, {w | P v w}.ncard = {q : V × V | q.1 ∈ T ∧ P q.1 q.2}.ncard := by
  rw [← card_filter_eq_ncard, Finset.card_filter, Fintype.sum_prod_type]
  symm
  dsimp only
  have h2 : ∑ v ∈ T, {w | P v w}.ncard = ∑ v, if v ∈ T then {w | P v w}.ncard else 0 := by
    rw [← Finset.sum_filter]; apply Finset.sum_congr (by ext; simp) (fun _ _ => rfl)
  rw [h2]
  apply Finset.sum_congr rfl; intro v _
  by_cases hv : v ∈ T
  · simp only [hv, true_and, if_true]
    rw [← card_filter_eq_ncard, Finset.card_filter]
  · simp [hv]
end DetachC
section DetachD
variable {W : Type} [Fintype W] {Δ : ℕ} (J : SimpleGraph W) [DecidableRel J.Adj]
  (part : W → Option (Fin 4)) (p : Fin 4 → ℕ)
end DetachD
section S2
end S2
section LiftA
variable {W : Type} [Fintype W] {Δ : ℕ} (J : SimpleGraph W) [DecidableRel J.Adj]
  (part : W → Option (Fin 4))
end LiftA
section LiftB
variable {W : Type} [Fintype W] {Δ : ℕ} (J : SimpleGraph W) [DecidableRel J.Adj]
  (part : W → Option (Fin 4))
end LiftB
section LiftC
variable {W : Type} [Fintype W] {Δ : ℕ} (J : SimpleGraph W) [DecidableRel J.Adj]
  (part : W → Option (Fin 4))
section
variable {D : Set (W × Option (Fin 4))} {u : W} {o : Option (Fin 4)} (hnot : (u, o) ∉ D)
  {f' : Wd Δ J part → Wd Δ J part → Fin Δ} {τ : W → Fin Δ}
end
end LiftC
section LiftD
variable {W : Type} [Fintype W] {Δ : ℕ} (J : SimpleGraph W) [DecidableRel J.Adj]
  (part : W → Option (Fin 4))
end LiftD
section LiftE
variable {W : Type} [Fintype W] {Δ : ℕ} (J : SimpleGraph W) [DecidableRel J.Adj]
  (part : W → Option (Fin 4))
end LiftE
section LiftF
variable {W : Type} [Fintype W] {Δ : ℕ} (J : SimpleGraph W) [DecidableRel J.Adj]
  (part : W → Option (Fin 4))
end LiftF
section SelectA
variable {W : Type} [Fintype W] {Δ : ℕ} (J : SimpleGraph W) [DecidableRel J.Adj]
  (part : W → Option (Fin 4)) (p : Fin 4 → ℕ)
lemma even_of_invol {α : Type*} (S : Finset α) (g : α → α) (hmem : ∀ a ∈ S, g a ∈ S)
    (hinv : ∀ a ∈ S, g (g a) = a) (hne : ∀ a ∈ S, g a ≠ a) : Even S.card := by
  classical
  have h : ∑ a ∈ S, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun a _ => g a) (fun a _ => by decide) (fun a ha _ => hne a ha)
      (fun a ha => hmem a ha) (fun a ha => hinv a ha)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact (ZMod.natCast_eq_zero_iff_even).1 h
end SelectA
namespace StepXP
section StepXA
end StepXA
section StepXB
variable {W : Type} [Fintype W] {Δ : ℕ}
abbrev Rc (K : SimpleGraph W) (lab : W → Fin 4) : Type := {e : W × W // K.Adj e.1 e.2 ∧ lab e.1 < lab e.2}
def ep {K : SimpleGraph W} {lab : W → Fin 4} (e : Rc K lab) : Fin 2 → W := ![e.1.1, e.1.2]
def wcode (w : W) : ℕ := (Fintype.equivFin W w : ℕ)
structure AuxD where
  na : ℕ
  hna : na ≤ 2
  AU : Fin 2 → Fin 4
  AV : Fin 2 → Fin 4
  hne : ∀ s, AU s ≠ AV s
def AuxD.lbl (a : AuxD) (s : Fin 2) : Fin 2 → Fin 4 := ![a.AU s, a.AV s]
abbrev Ue (K : SimpleGraph W) (lab : W → Fin 4) (Δ : ℕ) : Type := Rc K lab ⊕ (Fin Δ × Fin 2)
def labU (a : AuxD) {K : SimpleGraph W} {lab : W → Fin 4} : Ue K lab Δ → Fin 2 → Fin 4 :=
  Sum.elim (fun e b => lab (ep e b)) (fun c b => a.lbl c.2 b)
def prtU {K : SimpleGraph W} {lab : W → Fin 4} : Ue K lab Δ → Fin 2 → ℕ :=
  Sum.elim (fun e b => wcode (ep e b)) (fun c b => Fintype.card W + 2 * c.2.val + b.val)
def colU (φ : W → W → Fin Δ) {K : SimpleGraph W} {lab : W → Fin 4} : Ue K lab Δ → Fin Δ :=
  Sum.elim (fun e => φ e.1.1 e.1.2) (fun c => c.1)
def actU (a : AuxD) {K : SimpleGraph W} {lab : W → Fin 4} : Ue K lab Δ → Prop :=
  Sum.elim (fun _ => True) (fun c => c.2.val < a.na)
def Fsel (a : AuxD) (K : SimpleGraph W) (lab : W → Fin 4) (φ : W → W → Fin Δ) (C : Finset (Fin Δ)) :
    Finset (Ue K lab Δ) :=
  Finset.univ.filter fun u => colU φ u ∈ C ∧ actU a u
def wdeg {U : Type} (L : U → Fin 2 → Fin 4) (x : Fin 4) (u : U) : ℕ :=
  (if L u 0 = x then 1 else 0) + (if L u 1 = x then 1 else 0)
section Sums
variable {K : SimpleGraph W} {lab : W → Fin 4} (a : AuxD) (φ : W → W → Fin Δ)
end Sums
section Darts
variable {K : SimpleGraph W} {lab : W → Fin 4}
variable {φ : W → W → Fin Δ}
end Darts
section PerColour
variable {K : SimpleGraph W} {lab : W → Fin 4} (a : AuxD) {φ : W → W → Fin Δ}
def auxd (a : AuxD) (x : Fin 4) : ℕ :=
  ∑ s : Fin 2, if s.val < a.na then ((if a.AU s = x then 1 else 0) + (if a.AV s = x then 1 else 0)) else 0
def AuxOK (a : AuxD) (p' : Fin 4 → ℕ) : Prop := ∀ x, auxd a x = if p' x % 2 = 1 then 1 else 0
end PerColour
section Global
variable {K : SimpleGraph W} {lab : W → Fin 4} (a : AuxD) {φ : W → W → Fin Δ}
end Global
section XDat
variable {K : SimpleGraph W} {lab : W → Fin 4} {p' : Fin 4 → ℕ} {φ : W → W → Fin Δ} {M : Finset (Fin Δ)}
section Adm
variable (a : AuxD) (hA : AuxOK a p')
variable {K : SimpleGraph W} {lab : W → Fin 4} {φ : W → W → Fin Δ} {M : Finset (Fin Δ)}
end Adm
end XDat
end StepXB
section StepXC
end StepXC
section StepXD
variable {W : Type} [Fintype W] {Δ : ℕ} {K : SimpleGraph W} {lab : W → Fin 4} {p' : Fin 4 → ℕ}
  {φ : W → W → Fin Δ} {M : Finset (Fin Δ)} (a : AuxD)
end StepXD
section StepXE
variable {W : Type} [Fintype W] {Δ : ℕ}
variable {K : SimpleGraph W} {lab : W → Fin 4} {p' : Fin 4 → ℕ}
  {φ : W → W → Fin Δ} {M : Finset (Fin Δ)} (a : AuxD)
end StepXE
section StepXF
variable {W : Type} [Fintype W] {Δ : ℕ} {K : SimpleGraph W} {lab : W → Fin 4} {p' : Fin 4 → ℕ}
  {φ : W → W → Fin Δ} {M : Finset (Fin Δ)} (a : AuxD)
end StepXF
section StepXG
variable {W : Type} [Fintype W] {Δ : ℕ}
end StepXG
section StepXH
variable {W : Type} [Fintype W] {Δ : ℕ} {K : SimpleGraph W} {lab : W → Fin 4} {p' : Fin 4 → ℕ}
  {φ : W → W → Fin Δ} {M : Finset (Fin Δ)} (a : AuxD)
structure ClassOK (a : AuxD) (K : SimpleGraph W) (lab : W → Fin 4) (φ : W → W → Fin Δ)
    (T : Finset (Fin Δ)) (col : Ue K lab Δ → ℕ) : Prop where
  deg : ∀ j x, (∑ u ∈ (Fsel a K lab φ T).filter (fun u => col u = j), wdeg (labU a) x u) = 0 ∨
    (∑ u ∈ (Fsel a K lab φ T).filter (fun u => col u = j), wdeg (labU a) x u) = 2
  part : ∀ u ∈ Fsel a K lab φ T, ∀ u' ∈ Fsel a K lab φ T, ∀ b b' : Fin 2,
    (u, b) ≠ (u', b') → col u = col u' → labU a u b = labU a u' b' → prtU u b ≠ prtU u' b'
variable {T : Finset (Fin Δ)} {col : Ue K lab Δ → ℕ}
end StepXH
section StepXI
variable {W : Type} [Fintype W] {Δ : ℕ}
end StepXI
section StepXJ
variable {W : Type} [Fintype W] {Δ : ℕ} {K : SimpleGraph W} {lab : W → Fin 4} {p' : Fin 4 → ℕ}
  {φ : W → W → Fin Δ} {M : Finset (Fin Δ)} (a : AuxD)
end StepXJ
section StepXK
variable {W : Type} [Fintype W] {Δ : ℕ} {K : SimpleGraph W} {lab : W → Fin 4} {p' : Fin 4 → ℕ}
  {φ : W → W → Fin Δ} {M : Finset (Fin Δ)} (a : AuxD)
section APreLemmas
variable {a : AuxD} {T : Finset (Fin Δ)} {col : Ue K lab Δ → ℕ} {R0 : Finset (Fin Δ)} {dR : ℕ}
  {U : Finset ℕ} {dc : ℕ → Fin Δ} {br : ℕ → Option (Rc K lab)}
end APreLemmas
end StepXK
section StepXL
variable {W : Type} [Fintype W] {Δ : ℕ} {K : SimpleGraph W} {lab : W → Fin 4} {p' : Fin 4 → ℕ}
  {φ : W → W → Fin Δ} {M : Finset (Fin Δ)} (a : AuxD) {T : Finset (Fin Δ)} {col : Ue K lab Δ → ℕ}
end StepXL
section StepXM
variable {W : Type} [Fintype W] {Δ : ℕ} {K : SimpleGraph W} {lab : W → Fin 4} {φ : W → W → Fin Δ}
end StepXM
section StepXN
variable {W : Type} [Fintype W] {Δ : ℕ} {K : SimpleGraph W} {lab : W → Fin 4} {p' : Fin 4 → ℕ}
  {φ : W → W → Fin Δ} {M : Finset (Fin Δ)} {a : AuxD} {T : Finset (Fin Δ)} {col : Ue K lab Δ → ℕ}
section DesignLemmas
variable {W : Type} [Fintype W] {Δ : ℕ} {K : SimpleGraph W} {lab : W → Fin 4} {p' : Fin 4 → ℕ}
  {φ : W → W → Fin Δ} {M : Finset (Fin Δ)} {a : AuxD} {T : Finset (Fin Δ)} {col : Ue K lab Δ → ℕ}
end DesignLemmas
end StepXN
section StepXO
variable {W : Type} [Fintype W] {Δ : ℕ} {K : SimpleGraph W} {lab : W → Fin 4} {p' : Fin 4 → ℕ}
  {φ : W → W → Fin Δ} {M : Finset (Fin Δ)} {a : AuxD} {T : Finset (Fin Δ)} {col : Ue K lab Δ → ℕ}
end StepXO
section StepXP
variable {W : Type} [Fintype W] {Δ : ℕ}
end StepXP
section StepXQ
variable {W : Type} [Fintype W] {Δ : ℕ}
end StepXQ
section StepXR
variable {W : Type} [Fintype W] {Δ : ℕ} {K : SimpleGraph W} {lab : W → Fin 4} {p' : Fin 4 → ℕ}
  {φ : W → W → Fin Δ} {M : Finset (Fin Δ)} {a : AuxD} {T : Finset (Fin Δ)} {col : Ue K lab Δ → ℕ}
section Helpers
variable {W : Type} [Fintype W] {Δ : ℕ} {K : SimpleGraph W} {lab : W → Fin 4} {p' : Fin 4 → ℕ}
  {φ : W → W → Fin Δ} {M : Finset (Fin Δ)} {a : AuxD} {T : Finset (Fin Δ)} {col : Ue K lab Δ → ℕ}
end Helpers
end StepXR
section StepXS
variable {W : Type} [Fintype W] {Δ : ℕ} {K : SimpleGraph W} {lab : W → Fin 4} {p' : Fin 4 → ℕ}
  {φ : W → W → Fin Δ} {M : Finset (Fin Δ)}
end StepXS
section StepXT
end StepXT
section StepXU
variable {W : Type} [Fintype W] {Δ : ℕ} {K : SimpleGraph W} {lab : W → Fin 4} {p' : Fin 4 → ℕ}
  {φ : W → W → Fin Δ} {M : Finset (Fin Δ)}
end StepXU
section StepXV
variable {W : Type} [Fintype W] {Δ : ℕ}
end StepXV
section CrossXHyp
variable {W : Type} [Fintype W] {Δ : ℕ} {K : SimpleGraph W} {lab : W → Fin 4} {p' : Fin 4 → ℕ}
  {φ : W → W → Fin Δ} {M R0 : Finset (Fin Δ)}
end CrossXHyp
section StepXX
variable {W : Type} [Fintype W] {Δ : ℕ}
end StepXX
section StepXY
variable {W : Type} [Fintype W] {Δ : ℕ}
end StepXY
end StepXP
namespace KempeB1
section Bridge
variable {V : Type*} [Fintype V]
end Bridge
end KempeB1
section Toggle2
open SimpleGraph OverfullExplicit.Leaves.B1.B1 KempeB1
variable {W : Type} [Fintype W] {J : SimpleGraph W} [DecidableRel J.Adj] {Δ : ℕ} {g : W → W → Fin Δ}
end Toggle2
section SwitchNew
open SimpleGraph OverfullExplicit.Leaves.B1.B1 KempeB1
variable {W : Type} [Fintype W] {Δ : ℕ}
end SwitchNew
section Steps
variable {W : Type} [Fintype W] {Δ : ℕ} (J : SimpleGraph W) [DecidableRel J.Adj]
  (part : W → Option (Fin 4)) (p : Fin 4 → ℕ)
end Steps
section SelectR1
variable {W : Type} [Fintype W] {Δ : ℕ} (J : SimpleGraph W) [DecidableRel J.Adj]
  (part : W → Option (Fin 4))
end SelectR1
section Assembly
variable {W : Type} [Fintype W] {Δ : ℕ} (J : SimpleGraph W) [DecidableRel J.Adj]
  (part : W → Option (Fin 4)) (p : Fin 4 → ℕ)
end Assembly
def R2r4 : Prop :=
  ∀ (Δ : ℕ), 2 ^ 51 ≤ Δ →
  ∀ (W : Type) [Fintype W] (J : SimpleGraph W) [DecidableRel J.Adj]
    (part : W → Option (Fin 4)) (p : Fin 4 → ℕ),
  let α : ℝ := 1 / 2 ^ 35
  let col : (W → W → Fin Δ) → Prop := fun f => (∀ v w, J.Adj v w → f v w = f w v) ∧
    ∀ v w w', J.Adj v w → J.Adj v w' → f v w = f v w' → w = w'
  let cov : (W → W → Fin Δ) → Fin Δ → W → Prop := fun f c v => ∃ w, J.Adj v w ∧ f v w = c
  let good : (W → W → Fin Δ) → Fin Δ → Prop := fun f c => (∀ u, part u = none → cov f c u) ∧
    ∀ i, ({v | part v = some i ∧ cov f c v}.ncard + p i) % 2 = 0
  (∀ x y, J.Adj x y → part x = none ∨ part y = none ∨ part x ≠ part y) →
  (∀ u, part u = none → J.degree u = Δ) → ({u | part u = none}.ncard : ℝ) ≤ α * Δ →
  (∀ v, part v ≠ none → (J.degree v : ℝ) ≤ α * Δ) → (J.edgeFinset.card : ℝ) ≤ α * Δ ^ 2 →
  (∀ i, (∑ v, if part v = some i then J.degree v else 0) % 2 = Δ * p i % 2) →
  (∃ f, col f ∧ {c | ¬ good f c}.ncard ≤ 2) →
  (∀ (S : Finset W) (I : Finset (Fin 4)), (∀ v i, part v = some i → (v ∈ S ↔ i ∈ I)) →
    let d : W → ℕ := fun v => {w | J.Adj v w ∧ (v ∈ S ↔ w ∉ S)}.ncard
    ({v | v ∈ S ∧ part v = none}.ncard + ∑ i ∈ I, p i) % 2 = 1 → Δ ≤ ∑ v ∈ S, d v) →
  (∀ (S : Finset W) (I : Finset (Fin 4)), (∀ v i, part v = some i → (v ∈ S ↔ i ∈ I)) →
    let d : W → ℕ := fun v => {w | J.Adj v w ∧ (v ∈ S ↔ w ∉ S)}.ncard
    ({v | v ∈ S ∧ part v = none}.ncard + ∑ i ∈ I, p i) % 2 = 0 → ∀ v, 2 * d v ≤ ∑ v ∈ S, d v) →
  ∃ f, col f ∧ ∀ c, good f c
end
end RepairD
end OverfullExplicit.Leaves.Repair
end
section
namespace OverfullExplicit.Leaves.RepairA
open Finset Classical
open OverfullExplicit.Leaves.B1.B1
open OverfullExplicit.Leaves.Repair
open OverfullExplicit.Leaves.Repair.RepairD
open OverfullExplicit.Leaves.Repair.RepairD.KempeB1
noncomputable section
section Defs
variable {V : Type}
def covn [Fintype V] (G : SimpleGraph V) {Δ : ℕ} (g : V → V → Fin Δ) (c : Fin Δ) : ℕ := {v | Cov G g c v}.ncard
def SamePar (G : SimpleGraph V) (part : V → Option (Fin 4)) {Δ : ℕ} (g g' : V → V → Fin Δ) : Prop :=
  ∀ c l, cnt G g' c (fun v => part v = some l) % 2 = cnt G g c (fun v => part v = some l) % 2
lemma SamePar.refl (G : SimpleGraph V) (part : V → Option (Fin 4)) {Δ : ℕ} (g : V → V → Fin Δ) :
    SamePar G part g g := fun _ _ => rfl
lemma SamePar.trans {G : SimpleGraph V} {part : V → Option (Fin 4)} {Δ : ℕ} {g g' g'' : V → V → Fin Δ}
    (h1 : SamePar G part g g') (h2 : SamePar G part g' g'') : SamePar G part g g'' :=
  fun c l => (h2 c l).trans (h1 c l)
lemma covn_eq_MM [Fintype V] (G : SimpleGraph V) {Δ : ℕ} (g : V → V → Fin Δ) (c : Fin Δ) :
    (covn G g c : ℤ) = MM G g c (fun _ => True) (fun _ => 1) := by
  rw [← ncard_eq_MM]; unfold covn; simp
end Defs
section Swap2
variable {V : Type} [Fintype V] {G : SimpleGraph V} {Δ : ℕ} {g : V → V → Fin Δ}
lemma swap_two (hc : Col G g) (part : V → Option (Fin 4)) {a b : Fin Δ} (hab : a ≠ b) {v1 v2 : V}
    (h1 : IsEnd G g a b v1) (h2 : IsEnd G g a b v2)
    (hn1 : v2 ≠ v1) (hn2 : v2 ≠ iota G g a b v1)
    (hl1 : part v2 = part v1) (hl2 : part (iota G g a b v2) = part (iota G g a b v1)) :
    ∃ g', Col G g' ∧ SamePar G part g g' ∧
      ∀ c v, Cov G g' c v ↔ (if v ∈ ({v1, iota G g a b v1, v2, iota G g a b v2} : Finset V) then
        Cov G g (Equiv.swap a b c) v else Cov G g c v) := by
  set ι := iota G g a b with hι
  have i1 : ι v1 ≠ v1 := (iota_spec hc hab h1).1
  have e1 : IsEnd G g a b (ι v1) := (iota_spec hc hab h1).2.1
  have i2 : ι v2 ≠ v2 := (iota_spec hc hab h2).1
  have e2 : IsEnd G g a b (ι v2) := (iota_spec hc hab h2).2.1
  have hii1 : ι (ι v1) = v1 := iota_inv hc hab h1
  have hii2 : ι (ι v2) = v2 := iota_inv hc hab h2
  have d1 : v1 ≠ ι v1 := fun h => i1 h.symm
  have d2 : v1 ≠ v2 := fun h => hn1 h.symm
  have d3 : v1 ≠ ι v2 := by
    intro h; apply hn2; rw [← hii2, ← h]
  have d4 : ι v1 ≠ v2 := fun h => hn2 h.symm
  have d5 : ι v1 ≠ ι v2 := by
    intro h; apply hn1; rw [← hii2, ← h, hii1]
  have d6 : v2 ≠ ι v2 := fun h => i2 h.symm
  set P : Finset V := {v1, ι v1, v2, ι v2} with hP
  have hPe : ∀ v ∈ P, IsEnd G g a b v := by
    intro v hv
    simp only [hP, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> assumption
  have hPcl : ∀ v ∈ P, ι v ∈ P := by
    intro v hv
    simp only [hP, mem_insert, mem_singleton] at hv ⊢
    rcases hv with rfl | rfl | rfl | rfl
    · simp
    · rw [hii1]; simp
    · simp
    · rw [hii2]; simp
  obtain ⟨g', hcol, hcov⟩ := switch_main hc hab P hPe hPcl
  refine ⟨g', hcol, ?_, hcov⟩
  intro c l
  have hpar : {v | part v = some l ∧ Cov G g' c v}.ncard % 2 =
      ({v | part v = some l ∧ Cov G g c v}.ncard +
        (if c = a ∨ c = b then (P.filter (fun v => part v = some l)).card else 0)) % 2 := by
    convert parity_swap P hPe hcov (fun v => part v = some l) c using 4
    simp only [Finset.card_filter]
    exact sum_congr rfl (fun x _ => by split_ifs <;> rfl)
  show {v | part v = some l ∧ Cov G g' c v}.ncard % 2 = {v | part v = some l ∧ Cov G g c v}.ncard % 2
  rw [hpar]
  have hev : Even (P.filter (fun v => part v = some l)).card := by
    convert card_filter_four_even d1 d2 d3 d4 d5 d6 (fun v => part v = some l)
      (by show part v1 = some l ↔ part v2 = some l; rw [hl1])
      (by show part (ι v1) = some l ↔ part (ι v2) = some l; rw [hl2])
  split_ifs
  · obtain ⟨r, hr⟩ := hev; omega
  · omega
end Swap2
section BalanceMain
variable {V : Type} [Fintype V] {G : SimpleGraph V} {Δ : ℕ}
lemma sum_eps_iota {g : V → V → Fin Δ} (hc : Col G g) {a b : Fin Δ} (hab : a ≠ b) :
    ∑ v ∈ univ.filter (IsEnd G g a b), eps G g a b (iota G g a b v) =
      ∑ v ∈ univ.filter (IsEnd G g a b), eps G g a b v := by
  apply Finset.sum_nbij' (iota G g a b) (iota G g a b)
  · intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    exact (iota_spec hc hab hv).2.1
  · intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    exact (iota_spec hc hab hv).2.1
  · intro v hv
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hv
    exact iota_inv hc hab hv
  · intro v hv
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hv
    exact iota_inv hc hab hv
  · intro v _; rfl
lemma dom_card {g : V → V → Fin Δ} (hc : Col G g) {a b : Fin Δ} (hab : a ≠ b) :
    (covn G g a : ℤ) - covn G g b ≤
      ((univ.filter fun v => IsEnd G g a b v ∧ eps G g a b v = 1 ∧
        eps G g a b (iota G g a b v) = 1).card : ℤ) := by
  have hK := K1 (J := G) (g := g) (a := a) (b := b) (fun _ => True) (fun _ => 1)
  rw [← covn_eq_MM, ← covn_eq_MM] at hK
  simp only [if_true, mul_one] at hK
  rw [← hK]
  have h2 := sum_eps_iota hc hab (g := g)
  set E := univ.filter (IsEnd G g a b)
  have hsplit : 2 * ∑ v ∈ E, eps G g a b v ≤ ∑ v ∈ E, (2 * if eps G g a b v = 1 ∧
      eps G g a b (iota G g a b v) = 1 then (1 : ℤ) else 0) := by
    have : 2 * ∑ v ∈ E, eps G g a b v =
        ∑ v ∈ E, (eps G g a b v + eps G g a b (iota G g a b v)) := by
      rw [sum_add_distrib, h2]; ring
    rw [this]
    apply sum_le_sum
    intro v hv
    have hv' : IsEnd G g a b v := by simpa [E] using hv
    have hw : IsEnd G g a b (iota G g a b v) := (iota_spec hc hab hv').2.1
    rcases eps_end hv' with h | h <;> rcases eps_end hw with h' | h' <;> simp [h, h']
  rw [← mul_sum] at hsplit
  have : ∑ v ∈ E, (if eps G g a b v = 1 ∧ eps G g a b (iota G g a b v) = 1 then (1 : ℤ) else 0) =
      ((univ.filter fun v => IsEnd G g a b v ∧ eps G g a b v = 1 ∧
        eps G g a b (iota G g a b v) = 1).card : ℤ) := by
    rw [Finset.card_filter, sum_filter]
    push_cast
    apply sum_congr rfl; intro v _
    by_cases h : IsEnd G g a b v <;> simp [h]
  linarith
lemma improve {g : V → V → Fin Δ} (hc : Col G g) (part : V → Option (Fin 4)) {a b : Fin Δ}
    (hab : a ≠ b) (hgt : covn G g b + 50 < covn G g a) :
    ∃ g', Col G g' ∧ SamePar G part g g' ∧
      ∑ c, (covn G g' c : ℤ) ^ 2 < ∑ c, (covn G g c : ℤ) ^ 2 := by
  set ι := iota G g a b
  set Dm := univ.filter fun v => IsEnd G g a b v ∧ eps G g a b v = 1 ∧ eps G g a b (ι v) = 1
  have hD : 50 < Dm.card := by
    have := dom_card hc hab (g := g)
    have h' : ((covn G g b : ℕ) : ℤ) + 50 < covn G g a := by exact_mod_cast hgt
    have : (50 : ℤ) < Dm.card := by linarith
    exact_mod_cast this
  obtain ⟨y, -, hy⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := Dm) (t := (univ : Finset (Option (Fin 4) × Option (Fin 4))))
    (f := fun v => (part v, part (ι v))) (n := 2) (fun _ _ => mem_univ _)
    (by simp; omega)
  set Fb := Dm.filter fun v => (part v, part (ι v)) = y
  obtain ⟨v1, hv1⟩ : Fb.Nonempty := by
    rw [← card_pos]; omega
  have hFe : (Fb.erase v1).erase (ι v1) |>.Nonempty := by
    rw [← card_pos]
    have h1 := card_erase_le (s := Fb) (a := v1)
    have h2 := Finset.card_erase_of_mem hv1
    have h3 := Finset.pred_card_le_card_erase (s := Fb.erase v1) (a := ι v1)
    omega
  obtain ⟨v2, hv2⟩ := hFe
  simp only [mem_erase] at hv2
  obtain ⟨hv2a, hv2b, hv2F⟩ := hv2
  have m1 := (mem_filter.1 hv1)
  have m2 := (mem_filter.1 hv2F)
  have md1 := (mem_filter.1 m1.1).2
  have md2 := (mem_filter.1 m2.1).2
  have ty := m1.2.trans m2.2.symm
  simp only [Prod.mk.injEq] at ty
  obtain ⟨g', hcol, hpar, hcov⟩ := swap_two hc part hab md1.1 md2.1 hv2b hv2a ty.1.symm ty.2.symm
  refine ⟨g', hcol, hpar, ?_⟩
  set P : Finset V := {v1, ι v1, v2, ι v2}
  have hPe : ∀ v ∈ P, IsEnd G g a b v ∧ eps G g a b v = 1 := by
    intro v hv
    simp only [P, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨md1.1, md1.2.1⟩
    · exact ⟨(iota_spec hc hab md1.1).2.1, md1.2.2⟩
    · exact ⟨md2.1, md2.2.1⟩
    · exact ⟨(iota_spec hc hab md2.1).2.1, md2.2.2⟩
  have hM := fun c => MM_switch hab (fun v hv => (hPe v hv).1) hcov (fun _ => True) (fun _ => 1) c
  have hsum : ∑ v ∈ P, eps G g a b v = 4 := by
    have hcard : P.card = 4 := by
      have i1 : ι v1 ≠ v1 := (iota_spec hc hab md1.1).1
      have i2 : ι v2 ≠ v2 := (iota_spec hc hab md2.1).1
      have hii2 : ι (ι v2) = v2 := iota_inv hc hab md2.1
      have hii1 : ι (ι v1) = v1 := iota_inv hc hab md1.1
      have d3 : v1 ≠ ι v2 := by
        intro h; apply hv2a; rw [← hii2, ← h]
      have d5 : ι v1 ≠ ι v2 := by
        intro h; apply hv2b; rw [← hii2, ← h, hii1]
      simp only [P]
      rw [card_insert_of_notMem (by simp [i1.symm, Ne.symm hv2b, d3, Ne.symm hv2a]),
        card_insert_of_notMem (by simp [hv2a, d5, Ne.symm hv2a]),
        card_insert_of_notMem (by simp [i2.symm]), card_singleton]
    rw [sum_congr rfl (fun v hv => (hPe v hv).2)]
    simp [hcard]
  apply sq_drop (fun c => (covn G g c : ℤ)) (fun c => (covn G g' c : ℤ)) hab 4
  · intro c
    rw [covn_eq_MM, covn_eq_MM, hM c]
    simp [hsum]
  · norm_num
  · have : ((covn G g b : ℕ) : ℤ) + 50 < covn G g a := by exact_mod_cast hgt
    show (4 : ℤ) < (covn G g a : ℤ) - covn G g b
    linarith
theorem balance (part : V → Option (Fin 4)) {g : V → V → Fin Δ} (hc : Col G g) :
    ∃ g', Col G g' ∧ SamePar G part g g' ∧ ∀ c c', covn G g' c ≤ covn G g' c' + 50 := by
  obtain ⟨g0, hg0, hmin⟩ := Set.exists_min_image {g' | Col G g' ∧ SamePar G part g g'}
    (fun g' => ∑ c, (covn G g' c : ℤ) ^ 2) (Set.toFinite _) ⟨g, hc, SamePar.refl G part g⟩
  refine ⟨g0, hg0.1, hg0.2, fun c c' => ?_⟩
  by_contra hlt
  push Not at hlt
  have hne : c ≠ c' := by rintro rfl; omega
  obtain ⟨g1, h1, h2, h3⟩ := improve hg0.1 part hne hlt
  have := hmin g1 ⟨h1, hg0.2.trans h2⟩
  linarith
lemma covn_le_avg {g : V → V → Fin Δ} (hc : Col G g) (hbal : ∀ c c', covn G g c ≤ covn G g c' + 50)
    (c : Fin Δ) : Δ * covn G g c ≤ 2 * G.edgeFinset.card + 50 * Δ := by
  have hsum := sum_cnt G hc (fun _ => True)
  have e1 : ∀ c', cnt G g c' (fun _ => True) = covn G g c' := by
    intro c'; unfold cnt covn; simp
  simp only [e1, if_true] at hsum
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges] at hsum
  calc Δ * covn G g c = ∑ _c' : Fin Δ, covn G g c := by simp
    _ ≤ ∑ c' : Fin Δ, (covn G g c' + 50) := sum_le_sum (fun c' _ => hbal c c')
    _ = 2 * G.edgeFinset.card + 50 * Δ := by rw [sum_add_distrib, hsum]; simp [mul_comm]
end BalanceMain
end
end OverfullExplicit.Leaves.RepairA
end
section
namespace OverfullExplicit.Leaves.RepairA
open Finset Classical
open OverfullExplicit.Leaves.B1.B1
open OverfullExplicit.Leaves.Repair
open OverfullExplicit.Leaves.Repair.RepairD
open OverfullExplicit.Leaves.Repair.RepairD.KempeB1
noncomputable section
section Avg
variable {α ι : Type}
lemma card_powerset_filter (F A B : Finset α) (hA : A ⊆ F) (hB : B ⊆ F) (hAB : Disjoint A B) :
    (F.powerset.filter (fun S => A ⊆ S ∧ Disjoint B S)).card = 2 ^ (F \ (A ∪ B)).card := by
  rw [← card_powerset]
  symm
  apply Finset.card_bij (fun X _ => X ∪ A)
  · intro X hX
    rw [mem_powerset] at hX
    simp only [mem_filter, mem_powerset]
    refine ⟨union_subset (hX.trans sdiff_subset) hA, subset_union_right, ?_⟩
    rw [disjoint_union_right]
    refine ⟨?_, hAB.symm⟩
    rw [Finset.disjoint_left]
    intro b hb hbX
    have := hX hbX
    simp only [mem_sdiff, mem_union] at this
    exact this.2 (Or.inr hb)
  · intro X1 h1 X2 h2 h
    rw [mem_powerset] at h1 h2
    ext x
    constructor
    · intro hx
      have : x ∈ X2 ∪ A := h ▸ mem_union_left A hx
      rcases mem_union.1 this with h' | h'
      · exact h'
      · exfalso; have := h1 hx; simp only [mem_sdiff, mem_union] at this; exact this.2 (Or.inl h')
    · intro hx
      have : x ∈ X1 ∪ A := h.symm ▸ mem_union_left A hx
      rcases mem_union.1 this with h' | h'
      · exact h'
      · exfalso; have := h2 hx; simp only [mem_sdiff, mem_union] at this; exact this.2 (Or.inl h')
  · intro S hS
    simp only [mem_filter, mem_powerset] at hS
    refine ⟨S \ A, ?_, ?_⟩
    · rw [mem_powerset]
      intro x hx
      simp only [mem_sdiff] at hx ⊢
      refine ⟨hS.1 hx.1, ?_⟩
      simp only [mem_union, not_or]
      exact ⟨hx.2, fun hb => (Finset.disjoint_left.1 hS.2.2) hb hx.1⟩
    · exact sdiff_union_of_subset hS.2.1
lemma avg_quarter (F : Finset α) (T : Finset ι) (pos neg : ι → Option α) (k : ℕ)
    (hpos : ∀ t ∈ T, ∀ a, pos t = some a → a ∈ F) (hneg : ∀ t ∈ T, ∀ a, neg t = some a → a ∈ F)
    (hne : ∀ t ∈ T, ∀ a, pos t = some a → neg t ≠ some a)
    (hk : ∀ t ∈ T, (pos t).toFinset.card + (neg t).toFinset.card ≤ k) :
    ∃ S ⊆ F, T.card ≤ 2 ^ k * (T.filter fun t => (∀ a, pos t = some a → a ∈ S) ∧
      (∀ a, neg t = some a → a ∉ S)).card := by
  set ok : ι → Finset α → Prop := fun t S => (∀ a, pos t = some a → a ∈ S) ∧
    (∀ a, neg t = some a → a ∉ S) with hok
  have hq : ∀ t ∈ T, 2 ^ F.card ≤ 2 ^ k * (F.powerset.filter (fun S => ok t S)).card := by
    intro t ht
    set A : Finset α := (pos t).toFinset
    set B : Finset α := (neg t).toFinset
    have hA : A ⊆ F := by
      intro a ha; simp only [A, Option.mem_toFinset, Option.mem_def] at ha; exact hpos t ht a ha
    have hB : B ⊆ F := by
      intro a ha; simp only [B, Option.mem_toFinset, Option.mem_def] at ha; exact hneg t ht a ha
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [A, B, Option.mem_toFinset, Option.mem_def] at ha hb
      exact hne t ht a ha hb
    have heq : F.powerset.filter (fun S => ok t S) =
        F.powerset.filter (fun S => A ⊆ S ∧ Disjoint B S) := by
      apply filter_congr
      intro S _
      simp only [hok, A, B]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun a ha => ?_, ?_⟩
        · simp only [Option.mem_toFinset, Option.mem_def] at ha; exact h1 a ha
        · rw [Finset.disjoint_left]
          intro a ha
          simp only [Option.mem_toFinset, Option.mem_def] at ha; exact h2 a ha
      · rintro ⟨h1, h2⟩
        refine ⟨fun a ha => h1 (by simp [ha]), fun a ha => ?_⟩
        exact (Finset.disjoint_left.1 h2) (by simp [ha])
    rw [heq, card_powerset_filter F A B hA hB hAB]
    have hABk : A.card + B.card ≤ k := hk t ht
    have h1 : F.card ≤ (F \ (A ∪ B)).card + k := by
      have := card_le_card_sdiff_add_card (s := F) (t := A ∪ B)
      have := card_union_le A B
      omega
    calc 2 ^ F.card ≤ 2 ^ ((F \ (A ∪ B)).card + k) := Nat.pow_le_pow_right (by norm_num) h1
      _ = 2 ^ k * 2 ^ (F \ (A ∪ B)).card := by ring
  by_contra hno
  push Not at hno
  have hlt : ∀ S ∈ F.powerset, 2 ^ k * (T.filter fun t => ok t S).card < T.card := by
    intro S hS; exact hno S (mem_powerset.1 hS)
  have hsum1 : ∑ S ∈ F.powerset, 2 ^ k * (T.filter fun t => ok t S).card <
      ∑ _S ∈ F.powerset, T.card := by
    apply sum_lt_sum_of_nonempty ⟨∅, by simp⟩ hlt
  have hsum2 : ∑ S ∈ F.powerset, (T.filter fun t => ok t S).card =
      ∑ t ∈ T, (F.powerset.filter (fun S => ok t S)).card := by
    simp only [card_filter]
    exact sum_comm
  rw [← mul_sum, hsum2, sum_const, card_powerset, smul_eq_mul, mul_sum] at hsum1
  have : ∑ t ∈ T, 2 ^ F.card ≤ ∑ t ∈ T, 2 ^ k * (F.powerset.filter (fun S => ok t S)).card :=
    sum_le_sum hq
  rw [sum_const, smul_eq_mul] at this
  linarith
end Avg
section Round
variable {V : Type} [Fintype V] {G : SimpleGraph V} {Δ : ℕ} {g : V → V → Fin Δ}
def code (v : V) : ℕ := (Fintype.equivFin V v : ℕ)
lemma code_inj : Function.Injective (code (V := V)) := by
  intro a b h
  exact (Fintype.equivFin V).injective (Fin.ext h)
def rep (G : SimpleGraph V) (g : V → V → Fin Δ) (s h : Fin Δ) (a : V) : V :=
  if code a ≤ code (iota G g s h a) then a else iota G g s h a
variable {s h : Fin Δ}
lemma rep_mem (a : V) : rep G g s h a = a ∨ rep G g s h a = iota G g s h a := by
  unfold rep; split_ifs <;> simp
lemma rep_iota (hc : Col G g) (hsh : s ≠ h) {a : V} (ha : IsEnd G g s h a) :
    rep G g s h (iota G g s h a) = rep G g s h a := by
  have hii := iota_inv hc hsh ha
  have hne := (iota_spec hc hsh ha).1
  unfold rep
  rw [hii]
  by_cases h1 : code a ≤ code (iota G g s h a)
  · rw [if_pos h1]
    by_cases h2 : code (iota G g s h a) ≤ code a
    · exact absurd (code_inj (le_antisymm h2 h1)) hne
    · rw [if_neg h2]
  · rw [if_neg h1, if_pos (by omega)]
lemma rep_end (hc : Col G g) (hsh : s ≠ h) {a : V} (ha : IsEnd G g s h a) :
    IsEnd G g s h (rep G g s h a) := by
  rcases rep_mem (G := G) (g := g) (s := s) (h := h) a with e | e <;> rw [e]
  · exact ha
  · exact (iota_spec hc hsh ha).2.1
lemma rep_rep (hc : Col G g) (hsh : s ≠ h) {a : V} (ha : IsEnd G g s h a) :
    rep G g s h (rep G g s h a) = rep G g s h a := by
  rcases rep_mem (G := G) (g := g) (s := s) (h := h) a with e | e
  · rw [e, e]
  · rw [e, rep_iota hc hsh ha, e]
lemma mem_path (hc : Col G g) (hsh : s ≠ h) {a : V} (ha : IsEnd G g s h a) :
    a = rep G g s h a ∨ a = iota G g s h (rep G g s h a) := by
  rcases rep_mem (G := G) (g := g) (s := s) (h := h) a with e | e
  · left; exact e.symm
  · right; rw [e, iota_inv hc hsh ha]
def labv (part : V → Option (Fin 4)) (v : V) : Fin 4 := (part v).getD 0
def typ (G : SimpleGraph V) (g : V → V → Fin Δ) (s h : Fin Δ) (part : V → Option (Fin 4)) (r : V) :
    Fin 4 × Fin 4 :=
  (min (labv part r) (labv part (iota G g s h r)), max (labv part r) (labv part (iota G g s h r)))
lemma pair_count (part : V → Option (Fin 4)) (r r' : V) (l : Fin 4) :
    (if labv part r = l then 1 else 0) + (if labv part r' = l then 1 else 0) =
      (if (min (labv part r) (labv part r')) = l then 1 else 0) +
        (if (max (labv part r) (labv part r')) = l then 1 else 0) := by
  rcases le_total (labv part r) (labv part r') with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]; ring
set_option maxHeartbeats 1000000 in
theorem round (hc : Col G g) (part : V → Option (Fin 4))
    (hEnd : ∀ a, IsEnd G g s h a → part a ≠ none) (hsh : s ≠ h)
    {ι : Type} (T : Finset ι) (tgt prot : ι → Option V)
    (htgt : ∀ t ∈ T, ∀ a, tgt t = some a → IsEnd G g s h a)
    (hprot : ∀ t ∈ T, ∀ a, prot t = some a → IsEnd G g s h a)
    (m1 m2 k : ℕ) (hk : ∀ t ∈ T, (tgt t).toFinset.card + (prot t).toFinset.card ≤ k)
    (hB : ∀ B : Finset V, B.card ≤ 12 →
      (T.filter fun t => (∃ a ∈ B, tgt t = some a) ∨ (∃ a ∈ B, prot t = some a)).card ≤ m1)
    (hP : (T.filter fun t => ∃ a a', tgt t = some a ∧ prot t = some a' ∧
      (a' = a ∨ a' = iota G g s h a)).card ≤ m2) :
    ∃ F : V → Prop, Col G (sw g s h F) ∧ SamePar G part g (sw g s h F) ∧
      ∃ T' ⊆ T, T.card ≤ 2 ^ k * T'.card + m1 + m2 ∧
        ∀ t ∈ T', (∀ a, tgt t = some a → F a) ∧ (∀ a, prot t = some a → ¬ F a) := by
  set E := univ.filter (IsEnd G g s h) with hE
  set R := E.filter (fun r => (rep G g s h) r = r) with hR
  set κ := typ G g s h part with hκ
  have hRe : ∀ r ∈ R, IsEnd G g s h r := fun r hr => by
    simp only [hR, hE, mem_filter, mem_univ, true_and] at hr; exact hr.1
  have hRr : ∀ r ∈ R, (rep G g s h) r = r := fun r hr => (mem_filter.1 hr).2
  have hrepR : ∀ a, IsEnd G g s h a → (rep G g s h) a ∈ R := by
    intro a ha
    simp only [hR, hE, mem_filter, mem_univ, true_and]
    exact ⟨rep_end hc hsh ha, rep_rep hc hsh ha⟩
  set Fix := R.filter (fun r => (κ r).1 < (κ r).2 ∧ ∀ r' ∈ R, κ r' = κ r → code r ≤ code r')
    with hFix
  have hFixR : Fix ⊆ R := filter_subset _ _
  have hFixU : ∀ r ∈ Fix, ∀ r' ∈ Fix, κ r = κ r' → r = r' := by
    intro r hr r' hr' he
    have h1 := (mem_filter.1 hr).2.2 r' (hFixR hr') he.symm
    have h2 := (mem_filter.1 hr').2.2 r (hFixR hr) he
    exact code_inj (le_antisymm h1 h2)
  have hFixc : Fix.card ≤ 6 := by
    have : Fix.card ≤ (univ.filter fun τ : Fin 4 × Fin 4 => τ.1 < τ.2).card := by
      apply card_le_card_of_injOn κ
      · intro r hr
        simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
        exact (mem_filter.1 hr).2.1
      · intro r hr r' hr' he; exact hFixU r hr r' hr' he
    exact this.trans (by decide)
  have hFixex : ∀ r ∈ R, (κ r).1 < (κ r).2 → ∃ f ∈ Fix, κ f = κ r := by
    intro r hr hlt
    obtain ⟨f, hf, hmin⟩ := (R.filter (fun r' => κ r' = κ r)).exists_min_image code
      ⟨r, mem_filter.2 ⟨hr, rfl⟩⟩
    have hf' := mem_filter.1 hf
    refine ⟨f, mem_filter.2 ⟨hf'.1, by rw [hf'.2]; exact hlt, fun r' hr' he => ?_⟩, hf'.2⟩
    exact hmin r' (mem_filter.2 ⟨hr', he.trans hf'.2⟩)
  set Free := R \ Fix with hFree
  set pos : ι → Option V := fun t => (tgt t).map (rep G g s h)
  set neg : ι → Option V := fun t => (prot t).map (rep G g s h)
  set Good := T.filter (fun t => (∀ a, tgt t = some a → (rep G g s h) a ∉ Fix) ∧
    (∀ a, prot t = some a → (rep G g s h) a ∉ Fix) ∧
    ¬ (∃ a a', tgt t = some a ∧ prot t = some a' ∧ (a' = a ∨ a' = (iota G g s h) a))) with hGood
  have hGT : Good ⊆ T := filter_subset _ _
  obtain ⟨S, hSF, hScard⟩ := avg_quarter Free Good pos neg k
    (by
      intro t ht a ha
      simp only [pos, Option.map_eq_some_iff] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      have ht' := mem_filter.1 ht
      exact mem_sdiff.2 ⟨hrepR b (htgt t ht'.1 b hb), ht'.2.1 b hb⟩)
    (by
      intro t ht a ha
      simp only [neg, Option.map_eq_some_iff] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      have ht' := mem_filter.1 ht
      exact mem_sdiff.2 ⟨hrepR b (hprot t ht'.1 b hb), ht'.2.2.1 b hb⟩)
    (by
      intro t ht a ha hna
      simp only [pos, neg, Option.map_eq_some_iff] at ha hna
      obtain ⟨b, hb, rfl⟩ := ha
      obtain ⟨b', hb', he⟩ := hna
      have ht' := mem_filter.1 ht
      apply ht'.2.2.2
      have e1 := htgt t ht'.1 b hb
      have e2 := hprot t ht'.1 b' hb'
      refine ⟨b, b', hb, hb', ?_⟩
      rcases mem_path hc hsh e1 with h1 | h1 <;> rcases mem_path hc hsh e2 with h2 | h2
      · left; rw [h1, h2, he]
      · right; rw [h2, he, ← h1]
      · right; rw [h1, iota_inv hc hsh (rep_end hc hsh e1), h2, he]
      · left; rw [h1, h2, he])
    (by
      intro t ht
      have e1 : ∀ o : Option V, ((o.map (rep G g s h)).toFinset.card) = o.toFinset.card := by
        intro o; cases o <;> simp
      simp only [pos, neg, e1]; exact hk t (hGT ht))
  have hSR : S ⊆ R := hSF.trans sdiff_subset
  set C := S ∪ Fix.filter (fun f => Odd (S.filter (fun r => κ r = κ f)).card) with hC
  have hCR : C ⊆ R := union_subset hSR (filter_subset _ _ |>.trans hFixR)
  set P := C.biUnion (fun r => ({r, (iota G g s h) r} : Finset V)) with hP
  have hPe : ∀ v ∈ P, IsEnd G g s h v := by
    intro v hv
    simp only [hP, mem_biUnion, mem_insert, mem_singleton] at hv
    obtain ⟨r, hr, e | e⟩ := hv
    · rw [e]; exact hRe r (hCR hr)
    · rw [e]; exact (iota_spec hc hsh (hRe r (hCR hr))).2.1
  have hPcl : ∀ v ∈ P, (iota G g s h) v ∈ P := by
    intro v hv
    simp only [hP, mem_biUnion, mem_insert, mem_singleton] at hv ⊢
    obtain ⟨r, hr, e | e⟩ := hv
    · rw [e]; exact ⟨r, hr, Or.inr rfl⟩
    · rw [e]; exact ⟨r, hr, Or.inl (iota_inv hc hsh (hRe r (hCR hr)))⟩
  have hmemP : ∀ a, IsEnd G g s h a → (a ∈ P ↔ (rep G g s h) a ∈ C) := by
    intro a ha
    simp only [hP, mem_biUnion, mem_insert, mem_singleton]
    constructor
    · rintro ⟨r, hr, e | e⟩
      · rw [e, hRr r (hCR hr)]; exact hr
      · rw [e, rep_iota hc hsh (hRe r (hCR hr)), hRr r (hCR hr)]; exact hr
    · intro hr
      rcases mem_path hc hsh ha with e | e
      · exact ⟨(rep G g s h) a, hr, Or.inl e⟩
      · exact ⟨(rep G g s h) a, hr, Or.inr e⟩
  have hdisj : ∀ r ∈ C, ∀ r' ∈ C, r ≠ r' → Disjoint ({r, (iota G g s h) r} : Finset V) {r', (iota G g s h) r'} := by
    intro r hr r' hr' hne
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [mem_insert, mem_singleton] at hv hv'
    have hrE := hRe r (hCR hr)
    have hr'E := hRe r' (hCR hr')
    have k1 : (rep G g s h) v = r := by
      rcases hv with rfl | rfl
      · exact hRr _ (hCR hr)
      · rw [rep_iota hc hsh hrE]; exact hRr _ (hCR hr)
    have k2 : (rep G g s h) v = r' := by
      rcases hv' with rfl | rfl
      · exact hRr _ (hCR hr')
      · rw [rep_iota hc hsh hr'E]; exact hRr _ (hCR hr')
    exact hne (k1.symm.trans k2)
  have hev : ∀ l, Even (P.filter (fun v => part v = some l)).card := by
    intro l
    have hcard : (P.filter (fun v => part v = some l)).card =
        ∑ r ∈ C, ((if labv part r = l then 1 else 0) + (if labv part ((iota G g s h) r) = l then 1 else 0)) := by
      rw [hP, filter_biUnion, card_biUnion]
      · apply sum_congr rfl
        intro r hr
        have hrE := hRe r (hCR hr)
        have hne : r ≠ (iota G g s h) r := fun e => (iota_spec hc hsh hrE).1 e.symm
        have e1 : ∀ v, IsEnd G g s h v → (part v = some l ↔ labv part v = l) := by
          intro v hv
          have := hEnd v hv
          unfold labv
          cases hpv : part v with
          | none => exact absurd hpv this
          | some k => simp
        have k1 := e1 r hrE
        have k2 := e1 _ (iota_spec hc hsh hrE).2.1
        rw [Finset.filter_insert, Finset.filter_singleton]
        by_cases h1 : part r = some l <;> by_cases h2 : part (iota G g s h r) = some l <;>
          simp [h1, h2, hne, ← k1, ← k2]
      · intro r hr r' hr' hne
        exact disjoint_filter_filter (hdisj r hr r' hr' hne)
    rw [hcard]
    have hκsum : ∀ r, ((if labv part r = l then 1 else 0) + (if labv part ((iota G g s h) r) = l then 1 else 0) : ℕ) =
        (if (κ r).1 = l then 1 else 0) + (if (κ r).2 = l then 1 else 0) := fun r => pair_count part r _ l
    simp only [hκsum]
    rw [← sum_fiberwise_of_maps_to (g := κ) (t := univ) (fun _ _ => mem_univ _)]
    apply Finset.even_sum
    intro τ _
    rw [sum_congr rfl (fun r hr => by rw [(mem_filter.1 hr).2])]
    rw [sum_const, smul_eq_mul]
    by_cases hloop : τ.1 < τ.2
    · apply Even.mul_right
      have hsplit : C.filter (fun r => κ r = τ) = S.filter (fun r => κ r = τ) ∪
          (Fix.filter (fun f => Odd (S.filter (fun r => κ r = κ f)).card)).filter (fun r => κ r = τ) := by
        rw [hC, filter_union]
      have hdis : Disjoint (S.filter (fun r => κ r = τ))
          ((Fix.filter (fun f => Odd (S.filter (fun r => κ r = κ f)).card)).filter (fun r => κ r = τ)) := by
        apply disjoint_filter_filter
        rw [Finset.disjoint_left]
        intro x hxS hxF
        exact (mem_sdiff.1 (hSF hxS)).2 (filter_subset _ _ hxF)
      rw [hsplit, card_union_of_disjoint hdis]
      by_cases hodd : Odd (S.filter (fun r => κ r = τ)).card
      ·
        obtain ⟨r0, hr0⟩ : (S.filter (fun r => κ r = τ)).Nonempty := by
          rw [← card_pos]; exact hodd.pos
        have hr0' := mem_filter.1 hr0
        obtain ⟨f, hf, hfκ⟩ := hFixex r0 (hSR hr0'.1) (by rw [hr0'.2]; exact hloop)
        have hone : ((Fix.filter (fun f => Odd (S.filter (fun r => κ r = κ f)).card)).filter
            (fun r => κ r = τ)) = {f} := by
          ext x
          simp only [mem_filter, mem_singleton]
          constructor
          · rintro ⟨⟨hx, -⟩, hxτ⟩
            exact hFixU x hx f hf (hxτ.trans (hfκ.trans hr0'.2).symm)
          · rintro rfl
            refine ⟨⟨hf, ?_⟩, hfκ.trans hr0'.2⟩
            rw [hfκ, hr0'.2]; exact hodd
        rw [hone, card_singleton]
        obtain ⟨k, hk⟩ := hodd
        exact ⟨k + 1, by omega⟩
      · have hnone : ((Fix.filter (fun f => Odd (S.filter (fun r => κ r = κ f)).card)).filter
            (fun r => κ r = τ)) = ∅ := by
          rw [filter_eq_empty_iff]
          intro x hx hxτ
          have := (mem_filter.1 hx).2
          rw [hxτ] at this
          exact hodd this
        rw [hnone, card_empty, add_zero]
        exact Nat.not_odd_iff_even.1 hodd
    · rcases (C.filter (fun r => κ r = τ)).eq_empty_or_nonempty with he | ⟨r, hr⟩
      · rw [he, card_empty, zero_mul]; exact Even.zero
      · apply Even.mul_left
        have hτ := (mem_filter.1 hr).2
        have h1 : τ.1 ≤ τ.2 := by rw [← hτ]; exact min_le_max
        have : τ.1 = τ.2 := le_antisymm h1 (not_lt.1 hloop)
        rw [this]
        exact ⟨if τ.2 = l then 1 else 0, by ring⟩
  obtain ⟨hcol, hcov⟩ := switch_main_F hc hsh P hPe hPcl
  set F : V → Prop := fun v => ∃ e ∈ P, (KG G g s h).Reachable e v with hF
  refine ⟨F, hcol, ?_, ?_⟩
  · intro c l
    have hpar : {v | part v = some l ∧ Cov G (sw g s h F) c v}.ncard % 2 =
        ({v | part v = some l ∧ Cov G g c v}.ncard +
          (if c = s ∨ c = h then (P.filter (fun v => part v = some l)).card else 0)) % 2 := by
      convert parity_swap P hPe hcov (fun v => part v = some l) c using 4
      simp only [Finset.card_filter]
      exact sum_congr rfl (fun x _ => by split_ifs <;> rfl)
    show {v | part v = some l ∧ Cov G (sw g s h F) c v}.ncard % 2 =
      {v | part v = some l ∧ Cov G g c v}.ncard % 2
    rw [hpar]
    split_ifs
    · obtain ⟨r, hr⟩ := hev l; omega
    · omega
  · obtain ⟨Succ, hSucc⟩ : ∃ X, X = Good.filter fun t => (∀ a, pos t = some a → a ∈ S) ∧
        (∀ a, neg t = some a → a ∉ S) := ⟨_, rfl⟩
    have hScard' : Good.card ≤ 2 ^ k * Succ.card := by rw [hSucc]; convert hScard using 3; ext t; simp only [mem_filter]
    refine ⟨Succ, by rw [hSucc]; exact (filter_subset _ _).trans hGT, ?_, ?_⟩
    ·
      obtain ⟨B, hBdef⟩ : ∃ B : Finset V, B = Fix ∪ Fix.image (iota G g s h) := ⟨_, rfl⟩
      have hBc : B.card ≤ 12 := by
        have h1 := card_union_le Fix (Fix.image (iota G g s h))
        have h2 := card_image_le (s := Fix) (f := (iota G g s h))
        rw [hBdef]; omega
      have hsub : T \ Good ⊆ (T.filter fun t => (∃ a ∈ B, tgt t = some a) ∨ (∃ a ∈ B, prot t = some a)) ∪
          (T.filter fun t => ∃ a a', tgt t = some a ∧ prot t = some a' ∧ (a' = a ∨ a' = (iota G g s h) a)) := by
        intro t ht
        rw [mem_sdiff] at ht
        have hnot := ht.2
        simp only [hGood, mem_filter, not_and, not_not] at hnot
        have hnot' := hnot ht.1
        rw [mem_union, mem_filter, mem_filter]
        by_cases h1 : ∀ a, tgt t = some a → (rep G g s h) a ∉ Fix
        · by_cases h2 : ∀ a, prot t = some a → (rep G g s h) a ∉ Fix
          · right; exact ⟨ht.1, hnot' h1 h2⟩
          · push Not at h2
            obtain ⟨a, ha, haF⟩ := h2
            left
            refine ⟨ht.1, Or.inr ⟨a, ?_, ha⟩⟩
            rcases mem_path hc hsh (hprot t ht.1 a ha) with e | e
            · rw [hBdef, mem_union]; left; rw [e]; exact haF
            · rw [hBdef, mem_union]; right; rw [e]; exact mem_image_of_mem _ haF
        · push Not at h1
          obtain ⟨a, ha, haF⟩ := h1
          left
          refine ⟨ht.1, Or.inl ⟨a, ?_, ha⟩⟩
          rcases mem_path hc hsh (htgt t ht.1 a ha) with e | e
          · rw [hBdef, mem_union]; left; rw [e]; exact haF
          · rw [hBdef, mem_union]; right; rw [e]; exact mem_image_of_mem _ haF
      have h1 := card_le_card hsub
      have h2 := card_union_le (T.filter fun t => (∃ a ∈ B, tgt t = some a) ∨ (∃ a ∈ B, prot t = some a))
        (T.filter fun t => ∃ a a', tgt t = some a ∧ prot t = some a' ∧ (a' = a ∨ a' = (iota G g s h) a))
      have h3 := hB B hBc
      have h4 : (T \ Good).card + Good.card = T.card := card_sdiff_add_card_eq_card hGT
      omega
    · intro t ht
      rw [hSucc] at ht
      have ht' := mem_filter.1 ht
      have htT := hGT ht'.1
      constructor
      · intro a ha
        have hpa : pos t = some ((rep G g s h) a) := by simp [pos, ha]
        have hS := ht'.2.1 _ hpa
        have hae := htgt t htT a ha
        exact ⟨a, (hmemP a hae).2 (mem_union_left _ hS), SimpleGraph.Reachable.refl a⟩
      · intro a ha hFa
        have hna : neg t = some ((rep G g s h) a) := by simp [neg, ha]
        have hS := ht'.2.2 _ hna
        have hae := hprot t htT a ha
        have hnF : (rep G g s h) a ∉ Fix := (mem_filter.1 ht'.1).2.2.1 a ha
        have hnC : (rep G g s h) a ∉ C := by
          rw [hC, mem_union]; rintro (h | h)
          · exact hS h
          · exact hnF (filter_subset _ _ h)
        obtain ⟨e, he, hr⟩ := hFa
        by_cases hea : a = e
        · rw [← hea] at he; exact hnC ((hmemP a hae).1 he)
        · have := iota_unique hc hsh (hPe e he) hae hea hr
          rw [this] at hae hnC
          exact hnC ((hmemP _ hae).1 (hPcl e he))
end Round
end
end OverfullExplicit.Leaves.RepairA
end
section
namespace OverfullExplicit.Leaves.RepairA
open Finset Classical
open OverfullExplicit.Leaves.B1.B1
open OverfullExplicit.Leaves.Repair
open OverfullExplicit.Leaves.Repair.RepairD
open OverfullExplicit.Leaves.Repair.RepairD.KempeB1
noncomputable section
section Defs
variable {V : Type} [Fintype V] (G : SimpleGraph V) (part : V → Option (Fin 4)) (lam : V → Fin 4)
  {Δ : ℕ}
def Priv (u ℓ : V) : Prop := G.Adj u ℓ ∧ (∀ w, G.Adj ℓ w → w = u) ∧ part ℓ = some (lam u)
def Prep (g : V → V → Fin Δ) (s : Fin Δ) (z : V) : Prop :=
  (part z = none → ∃ ℓ, Priv G part lam z ℓ ∧ g z ℓ = s) ∧ (part z ≠ none → ¬ Cov G g s z)
def Suit (g : V → V → Fin Δ) (h : Fin Δ) (z : V) : Prop :=
  (part z = none → ∃ ℓ, Priv G part lam z ℓ ∧ g z ℓ = h) ∧ (part z ≠ none → ¬ Cov G g h z)
def tgtE (g : V → V → Fin Δ) (s h : Fin Δ) (z : V) : Option V :=
  if part z = none then (if hh : ∃ ℓ, Priv G part lam z ℓ ∧ g z ℓ = h then some hh.choose else none)
  else (if Cov G g s z then some z else none)
def protE (g : V → V → Fin Δ) (s h : Fin Δ) (z z' : V) : Option V :=
  if part z' = none then
    (if hh : ∃ ℓ, Priv G part lam z' ℓ ∧ g z' ℓ = s then some hh.choose else none)
  else if part z = none ∧ Cov G g h z' then some z' else none
structure SwHyp (Δ : ℕ) : Prop where
  hU : ∀ u, part u = none → G.degree u = Δ
  hdeg : ∀ v, G.degree v ≤ Δ
  hlam : ∀ v l, part v = some l → lam v = l
  hlab : ∀ v, part v ≠ none → 4 * G.degree v ≤ Δ
  hpriv : ∀ u, part u = none → Δ + 15 ≤ 5 * (univ.filter (Priv G part lam u)).card
  hΔ : 100 ≤ Δ
end Defs
section Basic
variable {V : Type} [Fintype V] {G : SimpleGraph V} {part : V → Option (Fin 4)} {lam : V → Fin 4}
  {Δ : ℕ} {g : V → V → Fin Δ}
lemma priv_cov (hc : Col G g) {u ℓ : V} (hp : Priv G part lam u ℓ) (c : Fin Δ) :
    Cov G g c ℓ ↔ g u ℓ = c := by
  constructor
  · rintro ⟨w, hw, hwc⟩
    have := hp.2.1 w hw
    subst this
    rw [hc.1 ℓ w hw] at hwc; exact hwc
  · intro h
    exact ⟨u, hp.1.symm, by rw [hc.1 ℓ u hp.1.symm]; exact h⟩
lemma full_of_U (H : SwHyp G part lam Δ) (hc : Col G g) {u : V} (hu : part u = none) (c : Fin Δ) :
    Cov G g c u := cov_of_deg G hc (H.hU u hu) c
lemma end_lab (H : SwHyp G part lam Δ) (hc : Col G g) {s h : Fin Δ} {a : V} (ha : IsEnd G g s h a) :
    part a ≠ none := by
  intro hu
  have h1 := full_of_U H hc hu s
  have h2 := full_of_U H hc hu h
  rcases ha with ⟨_, h3⟩ | ⟨_, h3⟩
  · exact h3 h2
  · exact h3 h1
lemma priv_end (hc : Col G g) {s h : Fin Δ} (hsh : s ≠ h) {u ℓ : V} (hp : Priv G part lam u ℓ)
    (hcol : g u ℓ = h ∨ g u ℓ = s) : IsEnd G g s h ℓ := by
  rcases hcol with e | e
  · right
    refine ⟨(priv_cov hc hp h).2 e, fun hs => hsh ?_⟩
    rw [← (priv_cov hc hp s).1 hs, e]
  · left
    refine ⟨(priv_cov hc hp s).2 e, fun hh => hsh ?_⟩
    rw [← (priv_cov hc hp h).1 hh, e]
lemma sw_cov_both {s h : Fin Δ} (F : V → Prop) {v : V} (h1 : ¬ Cov G g s v) (h2 : ¬ Cov G g h v) :
    ¬ Cov G (sw g s h F) s v := by
  rw [sw_cov]
  split_ifs
  · rw [Equiv.swap_apply_left]; exact h2
  · exact h1
lemma sw_cov_other {s h c : Fin Δ} (F : V → Prop) (hcs : c ≠ s) (hch : c ≠ h) (v : V) :
    Cov G (sw g s h F) c v ↔ Cov G g c v := by
  rw [sw_cov]
  split_ifs
  · rw [Equiv.swap_apply_of_ne_of_ne hcs hch]
  · rfl
lemma prep_other (hc : Col G g) {s h sb : Fin Δ} (F : V → Prop) (hs : sb ≠ s) (hh : sb ≠ h) {v : V}
    (hp : Prep G part lam g sb v) : Prep G part lam (sw g s h F) sb v := by
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · obtain ⟨ℓ, hℓ, he⟩ := hp.1 hv
    exact ⟨ℓ, hℓ, (sw_agree F hs hh).2 he⟩
  · rw [sw_cov_other F hs hh]; exact hp.2 hv
lemma sw_edge_other {s h p : Fin Δ} (F : V → Prop) (hps : p ≠ s) (hph : p ≠ h) {x y : V}
    (he : g x y = p) : sw g s h F x y = p := (sw_agree F hps hph).2 he
end Basic
section Count
variable {V : Type} [Fintype V] {G : SimpleGraph V} {part : V → Option (Fin 4)} {lam : V → Fin 4}
  {Δ : ℕ} {g : V → V → Fin Δ}
lemma card_absent (hc : Col G g) (v : V) :
    (univ.filter fun h : Fin Δ => ¬ Cov G g h v).card + G.degree v = Δ := by
  have h1 := ncard_cov G hc v
  rw [← card_filter_eq_ncard] at h1
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin Δ))) (fun h => Cov G g h v)
  rw [card_univ, Fintype.card_fin] at this
  rw [← h1]; omega
lemma card_privcol (hc : Col G g) (u : V) :
    (univ.filter (Priv G part lam u)).card ≤
      (univ.filter fun h : Fin Δ => ∃ ℓ, Priv G part lam u ℓ ∧ g u ℓ = h).card := by
  apply card_le_card_of_injOn (fun ℓ => g u ℓ)
  · intro ℓ hℓ
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hℓ ⊢
    exact ⟨ℓ, hℓ, rfl⟩
  · intro a ha b hb hab
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at ha hb
    exact hc.2 u a b ha.1 hb.1 hab
lemma card_sdiff_three (A : Finset (Fin Δ)) (a b c : Fin Δ) :
    A.card ≤ (A.filter fun h => h ≠ a ∧ h ≠ b ∧ h ≠ c).card + 3 := by
  have hsub : A ⊆ A.filter (fun h => h ≠ a ∧ h ≠ b ∧ h ≠ c) ∪ {a, b, c} := by
    intro h hh
    by_cases e : h ≠ a ∧ h ≠ b ∧ h ≠ c
    · exact mem_union_left _ (mem_filter.2 ⟨hh, e⟩)
    · apply mem_union_right
      simp only [not_and_or, not_not] at e
      rcases e with rfl | rfl | rfl <;> simp
  have := (card_le_card hsub).trans (card_union_le _ _)
  have h3 : ({a, b, c} : Finset (Fin Δ)).card ≤ 3 := card_le_three
  omega
end Count
section PrepRound
variable {V : Type} [Fintype V] {G : SimpleGraph V} {part : V → Option (Fin 4)} {lam : V → Fin 4}
  {Δ : ℕ}
def SuitR (G : SimpleGraph V) (part : V → Option (Fin 4)) (lam : V → Fin 4) (g : V → V → Fin Δ)
    (s sb p : Fin Δ) (prev : Bool) (z z' : V) (h : Fin Δ) : Prop :=
  h ≠ s ∧ h ≠ sb ∧ h ≠ p ∧ Suit G part lam g h z ∧
    (prev = true → part z ≠ none → part z' ≠ none → ¬ Cov G g h z')
end PrepRound
section PrepRound2
variable {V : Type} [Fintype V] {G : SimpleGraph V} {part : V → Option (Fin 4)} {lam : V → Fin 4}
  {Δ : ℕ}
def Own (G : SimpleGraph V) (part : V → Option (Fin 4)) (lam : V → Fin 4) (w a : V) : Prop :=
  w = a ∨ Priv G part lam w a
lemma priv_lam (H : SwHyp G part lam Δ) {u a : V} (hp : Priv G part lam u a) : lam a = lam u :=
  H.hlam a _ hp.2.2
lemma own_eq (H : SwHyp G part lam Δ) {w1 w2 m1 m2 a : V}
    (ha1 : G.Adj w1 m1) (hl1 : lam w1 ≠ lam m1) (ha2 : G.Adj w2 m2) (hl2 : lam w2 ≠ lam m2)
    (h1 : Own G part lam w1 a) (h2 : Own G part lam w2 a) : w1 = w2 := by
  rcases h1 with e1 | p1 <;> rcases h2 with e2 | p2
  · rw [e1, e2]
  · exfalso
    subst e1
    have := p2.2.1 m1 ha1
    subst this
    exact hl1 (priv_lam H p2)
  · exfalso
    subst e2
    have := p1.2.1 m2 ha2
    subst this
    exact hl2 (priv_lam H p1)
  · exact (p1.2.1 w2 p2.1.symm).symm
lemma own_cross (H : SwHyp G part lam Δ) {z m a : V} (hadj : G.Adj z m) (hl : lam z ≠ lam m)
    (h1 : Own G part lam z a) (h2 : Own G part lam m a) : False := by
  rcases h1 with e1 | p1 <;> rcases h2 with e2 | p2
  · exact hadj.ne (e1.trans e2.symm)
  · subst e1; exact hl (priv_lam H p2)
  · subst e2; exact hl (priv_lam H p1).symm
  · exact hadj.ne (p2.2.1 z p1.1.symm)
lemma card_role (H : SwHyp G part lam Δ) {Q : Type} (Tw : Finset Q) (zf mf : Q → V)
    (hadj : ∀ t ∈ Tw, G.Adj (zf t) (mf t))
    (hinj : ∀ t ∈ Tw, ∀ t' ∈ Tw, zf t = zf t' → mf t = mf t' → t = t') (w : V) :
    (Tw.filter fun t => zf t = w).card ≤ Δ := by
  have : (Tw.filter fun t => zf t = w).card ≤ (G.neighborFinset w).card := by
    apply card_le_card_of_injOn mf
    · intro t ht
      simp only [coe_filter, Set.mem_setOf_eq] at ht
      rw [mem_coe, SimpleGraph.mem_neighborFinset, ← ht.2]
      exact hadj t ht.1
    · intro t ht t' ht' he
      simp only [coe_filter, Set.mem_setOf_eq] at ht ht'
      exact hinj t ht.1 t' ht'.1 (ht.2.trans ht'.2.symm) he
  rw [SimpleGraph.card_neighborFinset_eq_degree] at this
  exact this.trans (H.hdeg w)
lemma tgtE_own {g : V → V → Fin Δ} {s h : Fin Δ} {z a : V} (ht : tgtE G part lam g s h z = some a) :
    Own G part lam z a ∧ (part z = none → Priv G part lam z a ∧ g z a = h) ∧
      (part z ≠ none → a = z ∧ Cov G g s z) := by
  unfold tgtE at ht
  split_ifs at ht with h1 h2 h3
  · cases ht
    exact ⟨Or.inr h2.choose_spec.1, fun _ => h2.choose_spec, fun h' => absurd h1 h'⟩
  · cases ht
    exact ⟨Or.inl rfl, fun h' => absurd h' h1, fun _ => ⟨rfl, h3⟩⟩
lemma protE_own {g : V → V → Fin Δ} {s h : Fin Δ} {z z' a : V}
    (ht : protE G part lam g s h z z' = some a) :
    Own G part lam z' a ∧ (part z' = none → Priv G part lam z' a ∧ g z' a = s) ∧
      (part z' ≠ none → a = z' ∧ part z = none ∧ Cov G g h z') := by
  unfold protE at ht
  split_ifs at ht with h1 h2 h3
  · cases ht
    exact ⟨Or.inr h2.choose_spec.1, fun _ => h2.choose_spec, fun h' => absurd h1 h'⟩
  · cases ht
    exact ⟨Or.inl rfl, fun h' => absurd h' h1, fun _ => ⟨rfl, h3⟩⟩
lemma tgtE_some {g : V → V → Fin Δ} {s h : Fin Δ} {z : V} (hz : part z = none)
    (hs : Suit G part lam g h z) : ∃ a, tgtE G part lam g s h z = some a := by
  unfold tgtE
  rw [if_pos hz, dif_pos (hs.1 hz)]
  exact ⟨_, rfl⟩
lemma protE_some {g : V → V → Fin Δ} {s h : Fin Δ} {z z' : V} (hz : part z' = none)
    (hs : Prep G part lam g s z') : ∃ a, protE G part lam g s h z z' = some a := by
  unfold protE
  rw [if_pos hz, dif_pos (hs.1 hz)]
  exact ⟨_, rfl⟩
lemma protE_some' {g : V → V → Fin Δ} {s h : Fin Δ} {z z' : V} (hz : part z' ≠ none)
    (hz0 : part z = none) (hc : Cov G g h z') : protE G part lam g s h z z' = some z' := by
  unfold protE
  rw [if_neg hz, if_pos ⟨hz0, hc⟩]
end PrepRound2
section PrepRound3
variable {V : Type} [Fintype V] {G : SimpleGraph V} {part : V → Option (Fin 4)} {lam : V → Fin 4}
  {Δ : ℕ}
lemma card_privL (H : SwHyp G part lam Δ) {g : V → V → Fin Δ} (hc : Col G g) (s h : Fin Δ) :
    (univ.filter fun ℓ => ∃ u, part u = none ∧ Priv G part lam u ℓ ∧ (g u ℓ = s ∨ g u ℓ = h)).card ≤
      2 * (univ.filter fun u => part u = none).card := by
  have hsub : (univ.filter fun ℓ => ∃ u, part u = none ∧ Priv G part lam u ℓ ∧
      (g u ℓ = s ∨ g u ℓ = h)) ⊆ (univ.filter fun u => part u = none).biUnion
        (fun u => (univ.filter fun ℓ => G.Adj u ℓ ∧ g u ℓ = s) ∪
          (univ.filter fun ℓ => G.Adj u ℓ ∧ g u ℓ = h)) := by
    intro ℓ hℓ
    simp only [mem_filter, mem_univ, true_and] at hℓ
    obtain ⟨u, hu, hp, he⟩ := hℓ
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, mem_union]
    refine ⟨u, hu, ?_⟩
    rcases he with e | e
    · left; exact ⟨hp.1, e⟩
    · right; exact ⟨hp.1, e⟩
  refine (card_le_card hsub).trans ((card_biUnion_le).trans ?_)
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro u _
  refine (card_union_le _ _).trans ?_
  have e1 := card_Nc hc s u
  have e2 := card_Nc hc h u
  have b1 : (univ.filter fun ℓ => G.Adj u ℓ ∧ g u ℓ = s).card ≤ 1 := by
    rw [e1]; split_ifs <;> simp
  have b2 : (univ.filter fun ℓ => G.Adj u ℓ ∧ g u ℓ = h).card ≤ 1 := by
    rw [e2]; split_ifs <;> simp
  omega
end PrepRound3
section Move
variable {V : Type} [Fintype V] {G : SimpleGraph V} {part : V → Option (Fin 4)} {lam : V → Fin 4}
  {Δ : ℕ}
def endOf (G : SimpleGraph V) (part : V → Option (Fin 4)) (lam : V → Fin 4) (g : V → V → Fin Δ)
    (s : Fin Δ) (x : V) : V :=
  if hh : part x = none ∧ ∃ ℓ, Priv G part lam x ℓ ∧ g x ℓ = s then hh.2.choose else x
lemma endOf_spec (H : SwHyp G part lam Δ) {g : V → V → Fin Δ} {s : Fin Δ} {x : V}
    (hp : Prep G part lam g s x) :
    part (endOf G part lam g s x) = some (lam x) ∧
      (part x = none → Priv G part lam x (endOf G part lam g s x) ∧ g x (endOf G part lam g s x) = s) ∧
      (part x ≠ none → endOf G part lam g s x = x) := by
  by_cases hx : part x = none
  · have hh : part x = none ∧ ∃ ℓ, Priv G part lam x ℓ ∧ g x ℓ = s := ⟨hx, hp.1 hx⟩
    unfold endOf; rw [dif_pos hh]
    exact ⟨hh.2.choose_spec.1.2.2, fun _ => hh.2.choose_spec, fun h' => absurd hx h'⟩
  · have hh : ¬ (part x = none ∧ ∃ ℓ, Priv G part lam x ℓ ∧ g x ℓ = s) := fun h' => hx h'.1
    unfold endOf; rw [dif_neg hh]
    refine ⟨?_, fun h' => absurd h' hx, fun _ => rfl⟩
    cases hpx : part x with
    | none => exact absurd hpx hx
    | some l => rw [H.hlam x l hpx]
def moveF (G : SimpleGraph V) (part : V → Option (Fin 4)) (lam : V → Fin 4) (x y : V) : V → Prop :=
  fun v => v = x ∨ v = y ∨ Priv G part lam x v ∨ Priv G part lam y v
lemma moveF_closed (H : SwHyp G part lam Δ) {g : V → V → Fin Δ} (hc : Col G g) {p s : Fin Δ}
    {x y : V} (hxy : G.Adj x y) (hl : lam x ≠ lam y) (he : g x y = p)
    (hpx : Prep G part lam g s x) (hpy : Prep G part lam g s y) {v w : V} (hvw : G.Adj v w)
    (hcol : g v w = p ∨ g v w = s) (hv : moveF G part lam x y v) : moveF G part lam x y w := by
  have key : ∀ {a b : V}, G.Adj a b → lam a ≠ lam b → g a b = p → Prep G part lam g s a →
      G.Adj a w → (g a w = p ∨ g a w = s) → w = b ∨ Priv G part lam a w := by
    intro a b hab hlab heab hpa haw hcw
    rcases hcw with e | e
    · left; exact hc.2 a w b haw hab (e.trans heab.symm)
    · right
      by_cases ha : part a = none
      · obtain ⟨ℓ, hℓ, heℓ⟩ := hpa.1 ha
        have : w = ℓ := hc.2 a w ℓ haw hℓ.1 (e.trans heℓ.symm)
        rw [this]; exact hℓ
      · exact absurd ⟨w, haw, e⟩ (hpa.2 ha)
  rcases hv with rfl | rfl | hv | hv
  · rcases key hxy hl he hpx hvw hcol with e | e
    · right; left; exact e
    · right; right; left; exact e
  · rcases key hxy.symm (Ne.symm hl) (by rw [hc.1 v x hxy.symm]; exact he) hpy hvw hcol with e | e
    · left; exact e
    · right; right; right; exact e
  · left; exact hv.2.1 w hvw
  · right; left; exact hv.2.1 w hvw
theorem move (H : SwHyp G part lam Δ) {g : V → V → Fin Δ} (hc : Col G g) {p s : Fin Δ}
    (hps : p ≠ s) {x y : V} (hxy : G.Adj x y) (hl : lam x ≠ lam y) (he : g x y = p)
    (hpx : Prep G part lam g s x) (hpy : Prep G part lam g s y) :
    Col G (sw g p s (moveF G part lam x y)) ∧ ∀ c l,
      cnt G (sw g p s (moveF G part lam x y)) c (fun v => part v = some l) % 2 =
        (cnt G g c (fun v => part v = some l) +
          if (c = p ∨ c = s) ∧ (l = lam x ∨ l = lam y) then 1 else 0) % 2 := by
  set F := moveF G part lam x y with hF
  have hFc : ∀ v w, G.Adj v w → (g v w = p ∨ g v w = s) → (F v ↔ F w) := by
    intro v w hvw hcol
    constructor
    · exact moveF_closed H hc hxy hl he hpx hpy hvw hcol
    · apply moveF_closed H hc hxy hl he hpx hpy hvw.symm
      rw [hc.1 w v hvw.symm]; exact hcol
  have hcol := sw_col hc hFc
  refine ⟨hcol, ?_⟩
  obtain ⟨lx, sx1, sx2⟩ := endOf_spec H hpx
  obtain ⟨ly, sy1, sy2⟩ := endOf_spec H hpy
  obtain ⟨ex, hex⟩ : ∃ e, e = endOf G part lam g s x := ⟨_, rfl⟩
  obtain ⟨ey, hey⟩ : ∃ e, e = endOf G part lam g s y := ⟨_, rfl⟩
  rw [← hex] at lx sx1 sx2
  rw [← hey] at ly sy1 sy2
  have hxy' : x ≠ y := hxy.ne
  have hexy : ex ≠ ey := by
    intro h; apply hl
    have : part ex = part ey := by rw [h]
    rw [lx, ly] at this; exact Option.some_injective _ this
  have hendx : IsEnd G g p s ex := by
    by_cases hx : part x = none
    · obtain ⟨hp, hg⟩ := sx1 hx
      exact priv_end hc hps hp (Or.inl hg)
    · rw [sx2 hx]; exact Or.inl ⟨⟨y, hxy, he⟩, hpx.2 hx⟩
  have hendy : IsEnd G g p s ey := by
    by_cases hy : part y = none
    · obtain ⟨hp, hg⟩ := sy1 hy
      exact priv_end hc hps hp (Or.inl hg)
    · rw [sy2 hy]; exact Or.inl ⟨⟨x, hxy.symm, by rw [hc.1 y x hxy.symm]; exact he⟩, hpy.2 hy⟩
  set P : Finset V := {ex, ey}
  have hPe : ∀ v ∈ P, IsEnd G g p s v := by
    intro v hv; simp only [P, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hendx
    · exact hendy
  have hnon : ∀ v, F v → v ∉ P → ¬ IsEnd G g p s v := by
    intro v hv hvP hend
    simp only [P, mem_insert, mem_singleton, not_or] at hvP
    have hcov_x : ∀ {a b : V}, G.Adj a b → g a b = p → Prep G part lam g s a →
        endOf G part lam g s a ≠ v → (a = v ∨ Priv G part lam a v) → lam a ≠ lam b → v ≠ b → False := by
      intro a b hab heab hpa hne hav hlab hvb
      obtain ⟨la, sa1, sa2⟩ := endOf_spec H hpa
      by_cases ha : part a = none
      · obtain ⟨ℓ, hℓ, heℓ⟩ := hpa.1 ha
        rcases hav with rfl | hav
        · exact (hend.elim (fun h' => h'.2 ⟨ℓ, hℓ.1, heℓ⟩) (fun h' => h'.2 ⟨b, hab, heab⟩))
        ·
          have hvcol : g a v = p ∨ g a v = s := by
            rcases hend with ⟨h1, _⟩ | ⟨h1, _⟩
            · left; exact (priv_cov hc hav p).1 h1
            · right; exact (priv_cov hc hav s).1 h1
          rcases hvcol with e | e
          · exact hvb (hc.2 a v b hav.1 hab (e.trans heab.symm))
          · obtain ⟨hp', hg'⟩ := sa1 ha
            exact hne (hc.2 a _ v hp'.1 hav.1 (hg'.trans e.symm))
      · rcases hav with rfl | hav
        · exact hne (sa2 ha)
        · have hvcol : g a v = p ∨ g a v = s := by
            rcases hend with ⟨h1, _⟩ | ⟨h1, _⟩
            · left; exact (priv_cov hc hav p).1 h1
            · right; exact (priv_cov hc hav s).1 h1
          rcases hvcol with e | e
          · exact hvb (hc.2 a v b hav.1 hab (e.trans heab.symm))
          · exact hpa.2 ha ⟨v, hav.1, e⟩
    rcases hv with rfl | rfl | hv | hv
    · exact hcov_x hxy he hpx (by rw [← hex]; exact Ne.symm hvP.1) (Or.inl rfl) hl hxy'
    · exact hcov_x hxy.symm (by rw [hc.1 v x hxy.symm]; exact he) hpy (by rw [← hey]; exact Ne.symm hvP.2) (Or.inl rfl)
        (Ne.symm hl) hxy'.symm
    · exact hcov_x hxy he hpx (by rw [← hex]; exact Ne.symm hvP.1) (Or.inr hv) hl
        (fun e => hl (by rw [← e]; exact (priv_lam H hv).symm))
    · exact hcov_x hxy.symm (by rw [hc.1 y x hxy.symm]; exact he) hpy (by rw [← hey]; exact Ne.symm hvP.2) (Or.inr hv)
        (Ne.symm hl) (fun e => hl (by rw [← e]; exact priv_lam H hv))
  have hFP : ∀ v ∈ P, F v := by
    intro v hv; simp only [P, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · by_cases hx : part x = none
      · right; right; left; exact (sx1 hx).1
      · left; exact sx2 hx
    · by_cases hy : part y = none
      · right; right; right; exact (sy1 hy).1
      · right; left; exact sy2 hy
  have hcov : ∀ c v, Cov G (sw g p s F) c v ↔
      (if v ∈ P then Cov G g (Equiv.swap p s c) v else Cov G g c v) := by
    intro c v
    rw [sw_cov]
    by_cases hvP : v ∈ P
    · rw [if_pos (hFP v hvP), if_pos hvP]
    · rw [if_neg hvP]
      split_ifs with hFv
      · exact cov_swap_of_nonend (hnon v hFv hvP) c
      · rfl
  intro c l
  have hpar : {v | part v = some l ∧ Cov G (sw g p s F) c v}.ncard % 2 =
      ({v | part v = some l ∧ Cov G g c v}.ncard +
        (if c = p ∨ c = s then (P.filter (fun v => part v = some l)).card else 0)) % 2 := by
    convert parity_swap P hPe hcov (fun v => part v = some l) c using 4
    simp only [Finset.card_filter]
    exact sum_congr rfl (fun x _ => by split_ifs <;> rfl)
  show {v | part v = some l ∧ Cov G (sw g p s F) c v}.ncard % 2 =
    ({v | part v = some l ∧ Cov G g c v}.ncard + _) % 2
  rw [hpar]
  have hPc : (P.filter (fun v => part v = some l)).card =
      (if lam x = l then 1 else 0) + (if lam y = l then 1 else 0) := by
    simp only [P]
    rw [Finset.filter_insert, Finset.filter_singleton, lx, ly]
    by_cases h1 : lam x = l <;> by_cases h2 : lam y = l <;> simp [h1, h2, hexy]
  rw [hPc]
  by_cases hc' : c = p ∨ c = s
  · have hlxy : ¬ (lam x = l ∧ lam y = l) := fun h' => hl (h'.1.trans h'.2.symm)
    by_cases h1 : lam x = l <;> by_cases h2 : lam y = l <;> simp_all [eq_comm]
  · simp [hc']
lemma twin_disj {g : V → V → Fin Δ} (hc : Col G g) {x1 y1 x2 y2 : V} {i j : Fin 4} {p : Fin Δ}
    (hij : i ≠ j) (a1 : G.Adj x1 y1) (a2 : G.Adj x2 y2) (l1 : lam x1 = i) (l2 : lam y1 = j)
    (l3 : lam x2 = i) (l4 : lam y2 = j) (e1 : g x1 y1 = p) (e2 : g x2 y2 = p)
    (hne : (x1, y1) ≠ (x2, y2)) : x2 ≠ x1 ∧ x2 ≠ y1 ∧ y2 ≠ x1 ∧ y2 ≠ y1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl
    exact hne (by rw [hc.2 x2 y1 y2 a1 a2 (e1.trans e2.symm)])
  · intro h; rw [h] at l3; exact hij (l3.symm.trans l2)
  · intro h; rw [h] at l4; exact hij (l1.symm.trans l4)
  · rintro rfl
    have := hc.2 y2 x2 x1 a2.symm a1.symm (by rw [hc.1 y2 x2 a2.symm, hc.1 y2 x1 a1.symm, e1, e2])
    exact hne (by rw [this])
theorem toggle_twin (H : SwHyp G part lam Δ) {g : V → V → Fin Δ} (hc : Col G g) {b c p : Fin Δ}
    (hbc : b ≠ c) (hpb : p ≠ b) (hpc : p ≠ c) {x1 y1 x2 y2 : V} {i j : Fin 4} (hij : i ≠ j)
    (a1 : G.Adj x1 y1) (a2 : G.Adj x2 y2) (l1 : lam x1 = i) (l2 : lam y1 = j)
    (l3 : lam x2 = i) (l4 : lam y2 = j) (e1 : g x1 y1 = p) (e2 : g x2 y2 = p)
    (hne : (x1, y1) ≠ (x2, y2))
    (p1 : Prep G part lam g b x1) (p2 : Prep G part lam g b y1)
    (p3 : Prep G part lam g c x2) (p4 : Prep G part lam g c y2) :
    ∃ g', Col G g' ∧ ∀ c' l, cnt G g' c' (fun v => part v = some l) % 2 =
      (cnt G g c' (fun v => part v = some l) +
        if (c' = b ∨ c' = c) ∧ (l = i ∨ l = j) then 1 else 0) % 2 := by
  have hl1 : lam x1 ≠ lam y1 := by rw [l1, l2]; exact hij
  have hl2 : lam x2 ≠ lam y2 := by rw [l3, l4]; exact hij
  obtain ⟨d1, d2, d3, d4⟩ := twin_disj hc hij a1 a2 l1 l2 l3 l4 e1 e2 hne
  obtain ⟨hcol1, hpar1⟩ := move H hc hpb a1 hl1 e1 p1 p2
  set F1 := moveF G part lam x1 y1
  set g1 := sw g p b F1
  have hnF : ∀ v, (v = x2 ∨ v = y2) → ¬ F1 v := by
    intro v hv hF
    rcases hF with h | h | h | h
    · rcases hv with rfl | rfl
      · exact d1 h
      · exact d3 h
    · rcases hv with rfl | rfl
      · exact d2 h
      · exact d4 h
    · rcases hv with rfl | rfl
      · have := h.2.1 y2 a2
        exact d3 this
      · have := priv_lam H h; rw [l1, l4] at this; exact hij this.symm
    · rcases hv with rfl | rfl
      · have := priv_lam H h; rw [l3, l2] at this; exact hij this
      · have := h.2.1 x2 a2.symm
        exact d2 this
  have hkeep : ∀ v, ¬ F1 v → ∀ w, g1 v w = g v w := by
    intro v hv w; simp only [g1, sw, if_neg hv]
  have hcovkeep : ∀ v, ¬ F1 v → ∀ c', Cov G g1 c' v ↔ Cov G g c' v := by
    intro v hv c'
    simp only [Cov, hkeep v hv]
  have hprep : ∀ v, (v = x2 ∨ v = y2) → Prep G part lam g c v → Prep G part lam g1 c v := by
    intro v hv hp
    refine ⟨fun hu => ?_, fun hu => ?_⟩
    · obtain ⟨ℓ, hℓ, he⟩ := hp.1 hu
      exact ⟨ℓ, hℓ, by rw [hkeep v (hnF v hv)]; exact he⟩
    · rw [hcovkeep v (hnF v hv)]; exact hp.2 hu
  have e2' : g1 x2 y2 = p := by rw [hkeep x2 (hnF x2 (Or.inl rfl))]; exact e2
  obtain ⟨hcol2, hpar2⟩ := move H hcol1 hpc a2 hl2 e2' (hprep x2 (Or.inl rfl) p3)
    (hprep y2 (Or.inr rfl) p4)
  refine ⟨_, hcol2, fun c' l => ?_⟩
  rw [hpar2 c' l, Nat.add_mod, hpar1 c' l, l1, l2, l3, l4]
  by_cases hl : l = i ∨ l = j
  · by_cases h1 : c' = p
    · subst h1; simp [hl, hpb, hpc]; omega
    · by_cases h2 : c' = b
      · subst h2; simp [hl, hbc, h1]
      · by_cases h3 : c' = c
        · subst h3; simp [hl, h1, h2]
        · simp [h1, h2, h3]
  · simp [hl]
end Move
section Marked
variable {V : Type} [Fintype V] {G : SimpleGraph V} {part : V → Option (Fin 4)} {lam : V → Fin 4}
  {Δ : ℕ}
def darts (G : SimpleGraph V) (lam : V → Fin 4) (i j : Fin 4) : Finset (V × V) :=
  univ.filter fun d => G.Adj d.1 d.2 ∧ lam d.1 = i ∧ lam d.2 = j
def dartsC (G : SimpleGraph V) (lam : V → Fin 4) (g : V → V → Fin Δ) (i j : Fin 4) (p : Fin Δ) :
    Finset (V × V) :=
  (darts G lam i j).filter fun d => g d.1 d.2 = p
lemma card_dartsC_le {g : V → V → Fin Δ} (hc : Col G g) (i j : Fin 4) (p : Fin Δ) :
    (dartsC G lam g i j p).card ≤ covn G g p := by
  unfold covn
  rw [← card_filter_eq_ncard]
  apply card_le_card_of_injOn Prod.fst
  · intro d hd
    rw [mem_coe] at hd
    simp only [dartsC, darts, mem_filter, mem_univ, true_and] at hd
    rw [coe_filter]
    exact ⟨mem_univ _, d.2, hd.1.1, hd.2⟩
  · intro d hd d' hd' he
    rw [mem_coe] at hd hd'
    simp only [dartsC, darts, mem_filter, mem_univ, true_and] at hd hd'
    have : d.2 = d'.2 := hc.2 d.1 d.2 d'.2 hd.1.1 (he ▸ hd'.1.1) (by rw [hd.2, he, hd'.2])
    exact Prod.ext he this
def dartN (G : SimpleGraph V) (lam : V → Fin 4) (g : V → V → Fin Δ) (i j : Fin 4) (d0 : V × V)
    (p : Fin Δ) (n : ℕ) : V × V :=
  if h : n < (dartsC G lam g i j p).card then ((dartsC G lam g i j p).equivFin.symm ⟨n, h⟩).1 else d0
lemma dartN_mem {g : V → V → Fin Δ} {i j : Fin 4} {d0 : V × V} {p : Fin Δ} {n : ℕ}
    (h : n < (dartsC G lam g i j p).card) : dartN G lam g i j d0 p n ∈ dartsC G lam g i j p := by
  unfold dartN; rw [dif_pos h]; exact ((dartsC G lam g i j p).equivFin.symm ⟨n, h⟩).2
lemma dartN_inj {g : V → V → Fin Δ} {i j : Fin 4} {d0 : V × V} {p p' : Fin Δ} {n n' : ℕ}
    (h : n < (dartsC G lam g i j p).card) (h' : n' < (dartsC G lam g i j p').card)
    (he : dartN G lam g i j d0 p n = dartN G lam g i j d0 p' n') : p = p' ∧ n = n' := by
  have m1 := dartN_mem h (d0 := d0)
  have m2 := dartN_mem h' (d0 := d0)
  have hp : p = p' := by
    simp only [dartsC, mem_filter] at m1 m2
    rw [← m1.2, ← m2.2, he]
  subst hp
  refine ⟨rfl, ?_⟩
  unfold dartN at he
  rw [dif_pos h, dif_pos h'] at he
  have := (dartsC G lam g i j p).equivFin.symm.injective (Subtype.ext he)
  exact congrArg Fin.val this
end Marked
end
end OverfullExplicit.Leaves.RepairA
end
section
namespace OverfullExplicit.Leaves.RepairA
open Finset Classical
open OverfullExplicit.Leaves.B1.B1
open OverfullExplicit.Leaves.Repair
open OverfullExplicit.Leaves.Repair.RepairD
noncomputable section
section Gen
variable {V : Type} [Fintype V] {G : SimpleGraph V} {part : V → Option (Fin 4)} {lam : V → Fin 4}
  {Δ : ℕ}
def ind (l i : Fin 4) : ℕ := if l = i then 1 else 0
def Tog (G : SimpleGraph V) (part : V → Option (Fin 4)) (Δ : ℕ) (i j : Fin 4) : Prop :=
  ∀ b c : Fin Δ, b ≠ c → ∀ g : V → V → Fin Δ, Col G g → ∃ g', Col G g' ∧ ∀ c' l,
    cnt G g' c' (fun v => part v = some l) % 2 =
      (cnt G g c' (fun v => part v = some l) +
        if c' = b ∨ c' = c then ind l i + ind l j else 0) % 2
lemma tog_refl (i : Fin 4) : Tog G part Δ i i := by
  intro b c _ g hg
  refine ⟨g, hg, fun c' l => ?_⟩
  split_ifs
  · rw [Nat.add_mod, show ind l i + ind l i = 2 * ind l i by ring, Nat.mul_mod_right, add_zero,
      Nat.mod_mod]
  · simp
lemma tog_symm {i j : Fin 4} (h : Tog G part Δ i j) : Tog G part Δ j i := by
  intro b c hbc g hg
  obtain ⟨g', hg', hp⟩ := h b c hbc g hg
  exact ⟨g', hg', fun c' l => by rw [hp c' l, add_comm (ind l i)]⟩
lemma tog_trans {i j k : Fin 4} (h1 : Tog G part Δ i j) (h2 : Tog G part Δ j k) :
    Tog G part Δ i k := by
  intro b c hbc g hg
  obtain ⟨g1, hg1, hp1⟩ := h1 b c hbc g hg
  obtain ⟨g2, hg2, hp2⟩ := h2 b c hbc g1 hg1
  refine ⟨g2, hg2, fun c' l => ?_⟩
  rw [hp2 c' l, Nat.add_mod, hp1 c' l]
  split_ifs
  · rw [← Nat.add_mod]
    have : cnt G g c' (fun v => part v = some l) + (ind l i + ind l j) + (ind l j + ind l k) =
        cnt G g c' (fun v => part v = some l) + (ind l i + ind l k) + 2 * ind l j := by ring
    rw [this, Nat.add_mul_mod_self_left]
  · simp
def MergedGood (G : SimpleGraph V) (part : V → Option (Fin 4)) (R : Fin 4 → Fin 4 → Prop)
    (p : Fin 4 → ℕ) (g : V → V → Fin Δ) : Prop :=
  ∀ c r, (∑ i ∈ univ.filter (fun i => RepairD.rep R i = r),
    (cnt G g c (fun v => part v = some i) + p i)) % 2 = 0
lemma sum_ind_group (R : Fin 4 → Fin 4 → Prop) (i r : Fin 4) :
    (∑ k ∈ univ.filter (fun k => RepairD.rep R k = r),
      (ind k i + ind k (RepairD.rep R i))) % 2 = 0 := by
  have hri : RepairD.rep R (RepairD.rep R i) = RepairD.rep R i :=
    (rep_eq_of_eqv R (eqv_rep R i)).symm
  rw [sum_add_distrib]
  simp only [ind, sum_ite_eq', mem_filter, mem_univ, true_and]
  rw [hri]
  split_ifs <;> simp
lemma sum_mod_congr {ι : Type} (s : Finset ι) (a b d : ι → ℕ) (h : ∀ k ∈ s, a k % 2 = (b k + d k) % 2) :
    (∑ k ∈ s, a k) % 2 = (∑ k ∈ s, b k + ∑ k ∈ s, d k) % 2 := by
  rw [Finset.sum_nat_mod, sum_congr rfl h, ← Finset.sum_nat_mod, sum_add_distrib]
def badN (G : SimpleGraph V) (part : V → Option (Fin 4)) (R : Fin 4 → Fin 4 → Prop) (p : Fin 4 → ℕ)
    (c0 : Fin Δ) (g : V → V → Fin Δ) : Finset (Fin Δ × Fin 4) :=
  univ.filter fun ci => ci.1 ≠ c0 ∧ RepairD.rep R ci.2 ≠ ci.2 ∧
    (cnt G g ci.1 (fun v => part v = some ci.2) + p ci.2) % 2 = 1
end Gen
end
end OverfullExplicit.Leaves.RepairA
end
section
namespace OverfullExplicit.Leaves.RepairA.Det
open Finset Classical
open OverfullExplicit.Leaves.B1.B1
open OverfullExplicit.Leaves.Repair
open OverfullExplicit.Leaves.Repair.RepairD (cnt Good Near CutOdd CutEven deg_eq_ncard)
noncomputable section
section Defs
variable {W : Type} [Fintype W]
abbrev WdL (L : Set (W × W)) : Type := W ⊕ {e : W × W // e ∈ L}
def JdL (J : SimpleGraph W) (L : Set (W × W)) : SimpleGraph (WdL L) where
  Adj a b := match a, b with
    | Sum.inl x, Sum.inl y => J.Adj x y ∧ (x, y) ∉ L ∧ (y, x) ∉ L
    | Sum.inl x, Sum.inr e => e.1.1 = x
    | Sum.inr e, Sum.inl x => e.1.1 = x
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    intro a b h
    rcases a with x | e <;> rcases b with y | e' <;> simp_all [and_comm]
    · exact h.2.symm⟩
  loopless := ⟨by
    intro a h
    rcases a with x | e
    · exact h.1.ne rfl
    · exact h⟩
def partdL (part : W → Option (Fin 4)) (L : Set (W × W)) : WdL L → Option (Fin 4) :=
  Sum.elim part (fun e => part e.1.2)
def lkL (L : Set (W × W)) (x : W) : Set W := {u | (u, x) ∈ L}
def piWL (L : Set (W × W)) : WdL L → W := Sum.elim id (fun e => e.1.2)
def fdL {Δ : ℕ} (L : Set (W × W)) (f : W → W → Fin Δ) : WdL L → WdL L → Fin Δ
  | Sum.inl x, Sum.inl y => f x y
  | Sum.inl _, Sum.inr e => f e.1.1 e.1.2
  | Sum.inr e, _ => f e.1.1 e.1.2
end Defs
section DetachA
variable {W : Type} [Fintype W] {Δ : ℕ} (J : SimpleGraph W) [DecidableRel J.Adj]
  (part : W → Option (Fin 4)) (L : Set (W × W))
  (hL : ∀ e ∈ L, part e.1 = none ∧ J.Adj e.1 e.2 ∧ part e.2 ≠ none)
include hL
lemma jd_ll {x y : W} : (JdL J L).Adj (Sum.inl x) (Sum.inl y) ↔
    J.Adj x y ∧ (x, y) ∉ L ∧ (y, x) ∉ L := Iff.rfl
lemma jd_lr {x : W} {e : {e : W × W // e ∈ L}} :
    (JdL J L).Adj (Sum.inl x) (Sum.inr e) ↔ e.1.1 = x := Iff.rfl
lemma jd_rl {x : W} {e : {e : W × W // e ∈ L}} :
    (JdL J L).Adj (Sum.inr e) (Sum.inl x) ↔ e.1.1 = x := Iff.rfl
lemma jd_rr {e e' : {e : W × W // e ∈ L}} :
    ¬ (JdL J L).Adj (Sum.inr e) (Sum.inr e') := id
lemma link_none {e : W × W} (h : e ∈ L) : part e.1 = none := (hL e h).1
lemma link_adj {e : W × W} (h : e ∈ L) : J.Adj e.1 e.2 := (hL e h).2.1
lemma link_some {e : W × W} (h : e ∈ L) : ∃ i, part e.2 = some i := by
  have := (hL e h).2.2
  cases h' : part e.2 with
  | none => exact absurd h' this
  | some i => exact ⟨i, rfl⟩
lemma ncard_nbr_U {u : W} (hu : part u = none) :
    {b | (JdL J L).Adj (Sum.inl u) b}.ncard = {y | J.Adj u y}.ncard := by
  let g : W → WdL L := fun y =>
    if h : (u, y) ∈ L then Sum.inr ⟨(u, y), h⟩ else Sum.inl y
  have hinj : Function.Injective g := by
    intro y y' h
    by_cases h1 : (u, y) ∈ L <;> by_cases h2 : (u, y') ∈ L
    · simp only [g, dif_pos h1, dif_pos h2] at h
      exact (Prod.mk.inj (congrArg Subtype.val (Sum.inr.inj h))).2
    · simp only [g, dif_pos h1, dif_neg h2] at h; exact absurd h (by simp)
    · simp only [g, dif_neg h1, dif_pos h2] at h; exact absurd h (by simp)
    · simp only [g, dif_neg h1, dif_neg h2] at h; exact Sum.inl.inj h
  have himg : {b | (JdL J L).Adj (Sum.inl u) b} = g '' {y | J.Adj u y} := by
    ext b
    constructor
    · intro hb
      rcases b with y | e
      · have hb' : J.Adj u y ∧ (u, y) ∉ L ∧ (y, u) ∉ L := hb
        exact ⟨y, hb'.1, by simp [g, hb'.2.1]⟩
      · have hb' : e.1.1 = u := hb
        refine ⟨e.1.2, ?_, ?_⟩
        · have := link_adj J part L hL e.2; rw [hb'] at this; exact this
        · have he : (u, e.1.2) ∈ L := (Prod.ext_iff.2 ⟨hb', rfl⟩ : e.1 = (u, e.1.2)) ▸ e.2
          simp only [g, dif_pos he]
          exact congrArg Sum.inr (Subtype.ext (Prod.ext_iff.2 ⟨hb'.symm, rfl⟩))
    · rintro ⟨y, hy, rfl⟩
      simp only [g]
      split_ifs with h
      · exact rfl
      · refine ⟨hy, h, fun h' => ?_⟩
        obtain ⟨i, hi⟩ := link_some J part L hL h'
        simp only at hi
        rw [hu] at hi; exact absurd hi (by simp)
  rw [himg, Set.ncard_image_of_injective _ hinj]
lemma ncard_nbr_x {x : W} (hx : part x ≠ none) :
    {b | (JdL J L).Adj (Sum.inl x) b}.ncard + (lkL L x).ncard = {y | J.Adj x y}.ncard := by
  have h1 : {b | (JdL J L).Adj (Sum.inl x) b} =
      Sum.inl '' {y | J.Adj x y ∧ (y, x) ∉ L} := by
    ext b
    rcases b with y | e
    · simp only [Set.mem_setOf_eq, Set.mem_image]
      constructor
      · intro hb
        have hb' : J.Adj x y ∧ (x, y) ∉ L ∧ (y, x) ∉ L := hb
        exact ⟨y, ⟨hb'.1, hb'.2.2⟩, rfl⟩
      · rintro ⟨y', ⟨h1, h2⟩, h3⟩
        have : y' = y := Sum.inl.inj h3
        subst this
        exact ⟨h1, fun hl => hx (link_none J part L hL hl), h2⟩
    · simp only [Set.mem_setOf_eq, Set.mem_image]
      constructor
      · intro hb
        have hb' : e.1.1 = x := hb
        exact absurd (hb' ▸ link_none J part L hL e.2) hx
      · rintro ⟨y', _, h3⟩; exact absurd h3 (by simp)
  have h2 : {y | J.Adj x y} = {y | J.Adj x y ∧ (y, x) ∉ L} ∪ lkL L x := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_union, lkL]
    constructor
    · intro hy
      by_cases hl : (y, x) ∈ L
      · exact Or.inr hl
      · exact Or.inl ⟨hy, hl⟩
    · rintro (⟨hy, _⟩ | hl)
      · exact hy
      · exact (link_adj J part L hL hl).symm
  have hdisj : Disjoint {y | J.Adj x y ∧ (y, x) ∉ L} (lkL L x) := by
    rw [Set.disjoint_left]
    rintro y ⟨_, h⟩ hl; exact h hl
  rw [h1, Set.ncard_image_of_injective _ Sum.inl_injective, h2,
    Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
lemma ncard_nbr_leaf (e : {e : W × W // e ∈ L}) :
    {b | (JdL J L).Adj (Sum.inr e) b}.ncard = 1 := by
  have : {b | (JdL J L).Adj (Sum.inr e) b} = {Sum.inl e.1.1} := by
    ext b
    rcases b with y | e'
    · simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · intro hb; exact (congrArg Sum.inl (show e.1.1 = y from hb)).symm
      · intro hb; exact (show e.1.1 = y from (Sum.inl.inj hb).symm)
    · simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · intro hb; exact absurd hb (jd_rr J part L hL)
      · intro hb; exact absurd hb (by simp)
  rw [this, Set.ncard_singleton]
lemma lk_U {u : W} (hu : part u = none) : (lkL L u) = ∅ := by
  ext w
  simp only [lkL, Set.mem_empty_iff_false, iff_false]
  intro h
  obtain ⟨i, hi⟩ := link_some J part L hL h
  simp only at hi
  rw [hu] at hi; exact absurd hi (by simp)
lemma deg_split (x : W) :
    {y | J.Adj x y}.ncard = {b | (JdL J L).Adj (Sum.inl x) b}.ncard + (lkL L x).ncard := by
  by_cases hx : part x = none
  · rw [ncard_nbr_U J part L hL hx, lk_U J part L hL hx]; simp
  · exact (ncard_nbr_x J part L hL hx).symm
lemma sum_leaf (F : W → ℕ) :
    ∑ e : {e : W × W // e ∈ L}, F e.1.2 = ∑ x, F x * (lkL L x).ncard := by
  rw [← Finset.sum_fiberwise (Finset.univ : Finset {e : W × W // e ∈ L})
    (fun e => e.1.2) (fun e => F e.1.2)]
  apply Finset.sum_congr rfl
  intro x _
  have : ∀ e ∈ (Finset.univ.filter fun e : {e : W × W // e ∈ L} => e.1.2 = x),
      F e.1.2 = F x := by
    intro e he; simp only [Finset.mem_filter] at he; rw [he.2]
  rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  rw [← Set.ncard_coe_finset]
  symm
  apply Set.ncard_congr (fun u hu => (⟨(u, x), hu⟩ : {e : W × W // e ∈ L}))
  · intro u hu; simp
  · intro a b _ _ h; exact (Prod.mk.inj (congrArg Subtype.val h)).1
  · intro e he
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at he
    refine ⟨e.1.1, ?_, ?_⟩
    · show (e.1.1, x) ∈ L
      rw [← he]; exact e.2
    · exact Subtype.ext (Prod.ext rfl he.symm)
end DetachA
section DetachB
variable {W : Type} [Fintype W] {Δ : ℕ} (J : SimpleGraph W) [DecidableRel J.Adj]
  (part : W → Option (Fin 4)) (L : Set (W × W))
  (hL : ∀ e ∈ L, part e.1 = none ∧ J.Adj e.1 e.2 ∧ part e.2 ≠ none) (p : Fin 4 → ℕ)
include hL
lemma degd (a : WdL L) : (JdL J L).degree a = {b | (JdL J L).Adj a b}.ncard :=
  deg_eq_ncard (JdL J L) a
lemma partd_inl (x : W) : partdL part L (Sum.inl x) = part x := rfl
lemma partd_inr (e : {e : W × W // e ∈ L}) : partdL part L (Sum.inr e) = part e.1.2 := rfl
lemma partd_inr_ne (e : {e : W × W // e ∈ L}) : part e.1.2 ≠ none := by
  obtain ⟨i, hi⟩ := link_some J part L hL e.2
  rw [hi]; simp
lemma sumdeg_filter (G : Option (Fin 4) → ℕ) :
    ∑ a : WdL L, G (partdL part L a) * (JdL J L).degree a =
      ∑ x : W, G (part x) * J.degree x := by
  rw [Fintype.sum_sum_type]
  have h1 : ∑ e : {e : W × W // e ∈ L}, G (partdL part L (Sum.inr e)) * (JdL J L).degree (Sum.inr e)
      = ∑ x : W, G (part x) * (lkL L x).ncard := by
    rw [← sum_leaf J part L hL (fun x => G (part x))]
    apply Finset.sum_congr rfl; intro e _
    rw [degd J part L hL, ncard_nbr_leaf J part L hL]; simp [partd_inr J part L hL]
  rw [h1, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _
  rw [partd_inl J part L hL, degd J part L hL, ← mul_add, deg_eq_ncard J x, deg_split J part L hL x]
lemma hyp2_d (hdeg : ∀ u, part u = none → J.degree u = Δ) :
    ∀ a, partdL part L a = none → (JdL J L).degree a = Δ := by
  intro a ha
  rcases a with u | e
  · rw [degd J part L hL, ncard_nbr_U J part L hL ha, ← deg_eq_ncard J u]; exact hdeg u ha
  · exact absurd ha (partd_inr_ne J part L hL e)
lemma deg_le_inl (x : W) : (JdL J L).degree (Sum.inl x) ≤ J.degree x := by
  rw [degd J part L hL, deg_eq_ncard J x, deg_split J part L hL x]; omega
lemma deg_inr (e : {e : W × W // e ∈ L}) : (JdL J L).degree (Sum.inr e) = 1 := by
  rw [degd J part L hL, ncard_nbr_leaf J part L hL]
lemma hyp5_d : (JdL J L).edgeFinset.card = J.edgeFinset.card := by
  have h := sumdeg_filter J part L hL (fun _ => 1)
  simp only [one_mul] at h
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges, SimpleGraph.sum_degrees_eq_twice_card_edges] at h
  omega
lemma hyp6_d (h6 : ∀ i, (∑ v, if part v = some i then J.degree v else 0) % 2 = Δ * p i % 2) :
    ∀ i, (∑ a, if partdL part L a = some i then (JdL J L).degree a else 0) % 2 = Δ * p i % 2 := by
  intro i
  have h := sumdeg_filter J part L hL (fun o => if o = some i then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul] at h
  rw [h]; exact h6 i
end DetachB
section DetachC
variable {W : Type} [Fintype W] {Δ : ℕ} (J : SimpleGraph W) [DecidableRel J.Adj]
  (part : W → Option (Fin 4)) (L : Set (W × W))
  (hL : ∀ e ∈ L, part e.1 = none ∧ J.Adj e.1 e.2 ∧ part e.2 ≠ none) (p : Fin 4 → ℕ)
include hL
lemma cut_le (S' : Finset (WdL L))
    (hcons : ∀ e : {e : W × W // e ∈ L},
      (Sum.inr e ∈ S' ↔ Sum.inl e.1.2 ∈ S')) :
    ∑ v ∈ (Finset.univ.filter fun x : W => (Sum.inl x : WdL L) ∈ S'),
        {w | J.Adj v w ∧ (v ∈ (Finset.univ.filter fun x : W => (Sum.inl x : WdL L) ∈ S') ↔
          w ∉ (Finset.univ.filter fun x : W => (Sum.inl x : WdL L) ∈ S'))}.ncard ≤
      ∑ v ∈ S', {w | (JdL J L).Adj v w ∧ (v ∈ S' ↔ w ∉ S')}.ncard := by
  set S := (Finset.univ.filter fun x : W => (Sum.inl x : WdL L) ∈ S') with hS
  rw [RepairD.sum_ncard_eq, RepairD.sum_ncard_eq]
  let ψ : W × W → WdL L × WdL L := fun q =>
    if h : (q.1, q.2) ∈ L then (Sum.inl q.1, Sum.inr ⟨(q.1, q.2), h⟩)
    else if h' : (q.2, q.1) ∈ L then (Sum.inr ⟨(q.2, q.1), h'⟩, Sum.inl q.2)
    else (Sum.inl q.1, Sum.inl q.2)
  have hinj : Function.Injective ψ := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    by_cases h1 : (x, y) ∈ L <;> by_cases h2 : (y, x) ∈ L <;>
      by_cases h1' : (x', y') ∈ L <;> by_cases h2' : (y', x') ∈ L <;>
      simp [ψ, h1, h2, h1', h2'] at h <;> simp_all
  apply Set.ncard_le_ncard_of_injOn ψ _ hinj.injOn (Set.toFinite _)
  rintro ⟨x, y⟩ ⟨hx, hadj, hiff⟩
  simp only at hx hadj hiff
  have hxS : (Sum.inl x : WdL L) ∈ S' := by simpa [hS] using hx
  have hyS : (Sum.inl y : WdL L) ∉ S' := by
    intro hy; apply (hiff.1 hx); simpa [hS] using hy
  by_cases h1 : (x, y) ∈ L
  · have : ψ (x, y) = (Sum.inl x, Sum.inr ⟨(x, y), h1⟩) := by simp [ψ, h1]
    rw [this]
    refine ⟨hxS, (jd_lr J part L hL).2 rfl, ?_⟩
    constructor
    · intro _ hm; exact hyS ((hcons ⟨(x, y), h1⟩).1 hm)
    · intro _; exact hxS
  · by_cases h2 : (y, x) ∈ L
    · have : ψ (x, y) = (Sum.inr ⟨(y, x), h2⟩, Sum.inl y) := by simp [ψ, h1, h2]
      rw [this]
      refine ⟨(hcons ⟨(y, x), h2⟩).2 hxS, (jd_rl J part L hL).2 rfl, ?_⟩
      constructor
      · intro _; exact hyS
      · intro _; exact (hcons ⟨(y, x), h2⟩).2 hxS
    · have : ψ (x, y) = (Sum.inl x, Sum.inl y) := by simp [ψ, h1, h2]
      rw [this]
      refine ⟨hxS, (jd_ll J part L hL).2 ⟨hadj, h1, h2⟩, ?_⟩
      constructor
      · intro _; exact hyS
      · intro _; exact hxS
lemma adj_piW {a b : WdL L} (h : (JdL J L).Adj a b) : J.Adj (piWL L a) (piWL L b) := by
  rcases a with x | e <;> rcases b with y | e'
  · exact ((jd_ll J part L hL).1 h).1
  · have h' := (jd_lr J part L hL).1 h
    have := link_adj J part L hL e'.2
    simp only [piWL, Sum.elim_inl, Sum.elim_inr, id]
    rw [h'] at this; exact this
  · have h' := (jd_rl J part L hL).1 h
    have := link_adj J part L hL e.2
    simp only [piWL, Sum.elim_inl, Sum.elim_inr, id]
    rw [h'] at this; exact this.symm
  · exact absurd h (jd_rr J part L hL)
lemma nbr_inj {a b b' : WdL L} (h : (JdL J L).Adj a b) (h' : (JdL J L).Adj a b')
    (e : piWL L b = piWL L b') : b = b' := by
  rcases a with x | e0
  · rcases b with y | e1 <;> rcases b' with y' | e2
    · simp only [piWL, Sum.elim_inl, id] at e; rw [e]
    · have h1 := (jd_ll J part L hL).1 h
      have h2 := (jd_lr J part L hL).1 h'
      simp only [piWL, Sum.elim_inl, Sum.elim_inr, id] at e
      exfalso; apply h1.2.1
      have h3 : (e2.1 : W × W) = (x, y) := Prod.ext_iff.2 ⟨h2, e.symm⟩
      have := e2.2; rw [h3] at this
      exact this
    · have h1 := (jd_lr J part L hL).1 h
      have h2 := (jd_ll J part L hL).1 h'
      simp only [piWL, Sum.elim_inl, Sum.elim_inr, id] at e
      exfalso; apply h2.2.1
      have h3 : (e1.1 : W × W) = (x, y') := Prod.ext_iff.2 ⟨h1, e⟩
      have := e1.2; rw [h3] at this
      exact this
    · have h1 := (jd_lr J part L hL).1 h
      have h2 := (jd_lr J part L hL).1 h'
      simp only [piWL, Sum.elim_inr] at e
      congr 1
      exact Subtype.ext (Prod.ext_iff.2 ⟨h1.trans h2.symm, e⟩)
  · rcases b with y | e1 <;> rcases b' with y' | e2
    · have h1 := (jd_rl J part L hL).1 h
      have h2 := (jd_rl J part L hL).1 h'
      rw [← h1, ← h2]
    all_goals exact absurd ‹_› (jd_rr J part L hL)
lemma d_le (S' : Finset (WdL L))
    (hcons : ∀ e : {e : W × W // e ∈ L},
      (Sum.inr e ∈ S' ↔ Sum.inl e.1.2 ∈ S')) (v : WdL L) :
    {w | (JdL J L).Adj v w ∧ (v ∈ S' ↔ w ∉ S')}.ncard ≤
      {y | J.Adj (piWL L v) y ∧
        (piWL L v ∈ (Finset.univ.filter fun x : W => (Sum.inl x : WdL L) ∈ S') ↔
          y ∉ (Finset.univ.filter fun x : W => (Sum.inl x : WdL L) ∈ S'))}.ncard := by
  have hmem : ∀ w : WdL L, (w ∈ S' ↔ piWL L w ∈
      (Finset.univ.filter fun x : W => (Sum.inl x : WdL L) ∈ S')) := by
    intro w
    rcases w with x | e
    · simp [piWL]
    · simp only [piWL, Sum.elim_inr, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hcons e
  apply Set.ncard_le_ncard_of_injOn (piWL L) _ _ (Set.toFinite _)
  · rintro w ⟨hw, hiff⟩
    refine ⟨adj_piW J part L hL hw, ?_⟩
    rw [← hmem v, ← hmem w]; exact hiff
  · intro w hw w' hw' hww
    exact nbr_inj J part L hL hw.1 hw'.1 hww
lemma cons_aux (S' : Finset (WdL L)) (I : Finset (Fin 4))
    (hS' : ∀ a i, partdL part L a = some i → (a ∈ S' ↔ i ∈ I)) :
    (∀ v i, part v = some i →
      (v ∈ (Finset.univ.filter fun x : W => (Sum.inl x : WdL L) ∈ S') ↔ i ∈ I)) ∧
    (∀ e : {e : W × W // e ∈ L}, (Sum.inr e ∈ S' ↔ Sum.inl e.1.2 ∈ S')) ∧
    ({v | v ∈ S' ∧ partdL part L v = none}.ncard =
      {v | v ∈ (Finset.univ.filter fun x : W => (Sum.inl x : WdL L) ∈ S') ∧ part v = none}.ncard) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v i hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hS' (Sum.inl v) i hv
  · intro e
    obtain ⟨i, hi⟩ := link_some J part L hL e.2
    exact (hS' (Sum.inr e) i hi).trans (hS' (Sum.inl e.1.2) i hi).symm
  · have : {v | v ∈ S' ∧ partdL part L v = none} =
        Sum.inl '' {v | v ∈ (Finset.univ.filter fun x : W => (Sum.inl x : WdL L) ∈ S') ∧ part v = none} := by
      ext a
      rcases a with x | e
      · simp [partd_inl J part L hL]
      · simp only [Set.mem_setOf_eq, Set.mem_image]
        constructor
        · rintro ⟨_, h⟩; exact absurd h (partd_inr_ne J part L hL e)
        · rintro ⟨_, _, h⟩; exact absurd h (by simp)
    rw [this, Set.ncard_image_of_injective _ Sum.inl_injective]
lemma cutOdd_d (h : CutOdd Δ J part p) : CutOdd Δ (JdL J L) (partdL part L) p := by
  intro S' I hS' hpar
  obtain ⟨h1, h2, h3⟩ := cons_aux J part L hL S' I hS'
  rw [h3] at hpar
  exact (h _ I h1 hpar).trans (cut_le J part L hL S' h2)
lemma cutEven_d (h : CutEven Δ J part p) : CutEven Δ (JdL J L) (partdL part L) p := by
  intro S' I hS' hpar v
  obtain ⟨h1, h2, h3⟩ := cons_aux J part L hL S' I hS'
  rw [h3] at hpar
  exact ((Nat.mul_le_mul_left 2 (d_le J part L hL S' h2 v)).trans (h _ I h1 hpar _)).trans (cut_le J part L hL S' h2)
end DetachC
section DetachD
variable {W : Type} [Fintype W] {Δ : ℕ} (J : SimpleGraph W) [DecidableRel J.Adj]
  (part : W → Option (Fin 4)) (L : Set (W × W))
  (hL : ∀ e ∈ L, part e.1 = none ∧ J.Adj e.1 e.2 ∧ part e.2 ≠ none) (p : Fin 4 → ℕ)
include hL
lemma fd_inl (f : W → W → Fin Δ) (x : W) (b : WdL L)
    (hb : (JdL J L).Adj (Sum.inl x) b) : fdL L f (Sum.inl x) b = f x (piWL L b) := by
  rcases b with y | e
  · rfl
  · have h := (jd_lr J part L hL).1 hb
    simp only [fdL, piWL, Sum.elim_inr]
    rw [← h]
lemma col_d {f : W → W → Fin Δ} (hf : Col J f) : Col (JdL J L) (fdL L f) := by
  constructor
  · intro a b hab
    rcases a with x | e <;> rcases b with y | e'
    · exact hf.1 x y ((jd_ll J part L hL).1 hab).1
    · rfl
    · rfl
    · exact absurd hab (jd_rr J part L hL)
  · intro a b b' hb hb' h
    rcases a with x | e
    · rw [fd_inl J part L hL f x b hb, fd_inl J part L hL f x b' hb'] at h
      exact nbr_inj J part L hL hb hb' (hf.2 x _ _ (adj_piW J part L hL hb) (adj_piW J part L hL hb') h)
    · rcases b with y | e1 <;> rcases b' with y' | e2
      · rw [← (jd_rl J part L hL).1 hb, ← (jd_rl J part L hL).1 hb']
      all_goals exact absurd ‹_› (jd_rr J part L hL)
lemma cov_d_iff {f : W → W → Fin Δ} (hf : Col J f) (c : Fin Δ) {u : W} (hu : part u = none) :
    Cov (JdL J L) (fdL L f) c (Sum.inl u) ↔ Cov J f c u := by
  constructor
  · rintro ⟨b, hb, hc⟩
    rw [fd_inl J part L hL f u b hb] at hc
    exact ⟨piWL L b, adj_piW J part L hL hb, hc⟩
  · rintro ⟨y, hy, hc⟩
    by_cases hl : (u, y) ∈ L
    · refine ⟨Sum.inr ⟨(u, y), hl⟩, (jd_lr J part L hL).2 rfl, ?_⟩
      simpa [fdL] using hc
    · refine ⟨Sum.inl y, (jd_ll J part L hL).2 ⟨hy, hl, fun h' => ?_⟩, hc⟩
      obtain ⟨i, hi⟩ := link_some J part L hL h'
      simp only at hi; rw [hu] at hi; exact absurd hi (by simp)
lemma cov_inr_iff (f : W → W → Fin Δ) (c : Fin Δ) (e : {e : W × W // e ∈ L}) :
    Cov (JdL J L) (fdL L f) c (Sum.inr e) ↔ f e.1.1 e.1.2 = c := by
  constructor
  · rintro ⟨b, hb, hc⟩
    rcases b with y | e'
    · exact hc
    · exact absurd hb (jd_rr J part L hL)
  · intro h; exact ⟨Sum.inl e.1.1, (jd_rl J part L hL).2 rfl, h⟩
lemma not_both {f : W → W → Fin Δ} (hf : Col J f) (c : Fin Δ) {x : W} (hx : part x ≠ none)
    (hcov : Cov (JdL J L) (fdL L f) c (Sum.inl x))
    (e : {e : W × W // e ∈ L}) (he : e.1.2 = x) (hc : f e.1.1 e.1.2 = c) : False := by
  obtain ⟨b, hb, hbc⟩ := hcov
  rw [fd_inl J part L hL f x b hb] at hbc
  have h1 : J.Adj x e.1.1 := by
    have := (link_adj J part L hL e.2).symm; rw [he] at this; exact this
  have h2 : f x e.1.1 = c := by
    have h5 := hf.1 _ _ (link_adj J part L hL e.2).symm
    rw [he] at h5 hc
    exact h5.trans hc
  have h3 : piWL L b = e.1.1 := hf.2 x _ _ (adj_piW J part L hL hb) h1 (hbc.trans h2.symm)
  rcases b with y | e''
  · have hb' := (jd_ll J part L hL).1 hb
    apply hb'.2.2
    have h4 : y = e.1.1 := h3
    have h5 : (e.1 : W × W) = (y, x) := Prod.ext_iff.2 ⟨h4.symm, he⟩
    have := e.2; rw [h5] at this; exact this
  · have h4 := (jd_lr J part L hL).1 hb
    have := link_none J part L hL e''.2
    rw [h4] at this; exact hx this
lemma cnt_d_eq {f : W → W → Fin Δ} (hf : Col J f) (c : Fin Δ) (i : Fin 4) :
    cnt (JdL J L) (fdL L f) c (fun a => partdL part L a = some i) =
      cnt J f c (fun x => part x = some i) := by
  unfold cnt
  apply Set.ncard_congr (fun a _ => piWL L a)
  · rintro a ⟨ha1, ha2⟩
    rcases a with x | e
    · refine ⟨ha1, ?_⟩
      obtain ⟨b, hb, hc⟩ := ha2
      rw [fd_inl J part L hL f x b hb] at hc
      exact ⟨piWL L b, adj_piW J part L hL hb, hc⟩
    · refine ⟨ha1, ?_⟩
      have := (cov_inr_iff J part L hL f c e).1 ha2
      refine ⟨e.1.1, (link_adj J part L hL e.2).symm, ?_⟩
      show f e.1.2 e.1.1 = c
      rw [hf.1 _ _ (link_adj J part L hL e.2).symm]; exact this
  · rintro a a' ⟨ha1, ha2⟩ ⟨ha1', ha2'⟩ h
    rcases a with x | e <;> rcases a' with x' | e'
    · exact congrArg Sum.inl h
    · exfalso
      have hx : part x ≠ none := by have h0 : part x = some i := ha1; rw [h0]; simp
      exact not_both J part L hL hf c hx ha2 e' h.symm ((cov_inr_iff J part L hL f c e').1 ha2')
    · exfalso
      have hx : part x' ≠ none := by have h0 : part x' = some i := ha1'; rw [h0]; simp
      exact not_both J part L hL hf c hx ha2' e h ((cov_inr_iff J part L hL f c e).1 ha2)
    · have h1 := (cov_inr_iff J part L hL f c e).1 ha2
      have h2 := (cov_inr_iff J part L hL f c e').1 ha2'
      simp only [piWL, Sum.elim_inr] at h
      have h3 : e.1.1 = e'.1.1 := by
        have a1 : J.Adj e.1.2 e.1.1 := (link_adj J part L hL e.2).symm
        have a2 : J.Adj e.1.2 e'.1.1 := by rw [h]; exact (link_adj J part L hL e'.2).symm
        have : f e.1.2 e.1.1 = f e.1.2 e'.1.1 := by
          rw [hf.1 _ _ a1, h1, ← h2, h, hf.1 _ _ (link_adj J part L hL e'.2).symm]
        exact hf.2 _ _ _ a1 a2 this
      congr 1
      exact Subtype.ext (Prod.ext_iff.2 ⟨h3, h⟩)
  · rintro x ⟨hx1, y, hy, hc⟩
    by_cases hl : (y, x) ∈ L
    · refine ⟨Sum.inr ⟨(y, x), hl⟩, ⟨?_, ?_⟩, rfl⟩
      · exact hx1
      · rw [cov_inr_iff J part L hL]; simp only; rw [hf.1 _ _ hy.symm]; exact hc
    · have hxn : part x ≠ none := by rw [hx1]; simp
      refine ⟨Sum.inl x, ⟨hx1, Sum.inl y, (jd_ll J part L hL).2 ⟨hy, fun h' => hxn (link_none J part L hL h'), hl⟩, hc⟩, rfl⟩
lemma near_d (h : Near Δ J part p) : Near Δ (JdL J L) (partdL part L) p := by
  obtain ⟨f, hf, hb⟩ := h
  refine ⟨fdL L f, col_d J part L hL hf, ?_⟩
  have : {c | ¬ RepairD.Good (JdL J L) (partdL part L) p (fdL L f) c} = {c | ¬ RepairD.Good J part p f c} := by
    ext c
    simp only [Set.mem_setOf_eq, RepairD.Good]
    apply not_congr
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun u hu => (cov_d_iff J part L hL hf c hu).1 (h1 (Sum.inl u) hu), fun i => ?_⟩
      have := h2 i
      rwa [cnt_d_eq J part L hL hf c i] at this
    · rintro ⟨h1, h2⟩
      refine ⟨fun a ha => ?_, fun i => ?_⟩
      · rcases a with u | e
        · exact (cov_d_iff J part L hL hf c ha).2 (h1 u ha)
        · exact absurd ha (partd_inr_ne J part L hL e)
      · rw [cnt_d_eq J part L hL hf c i]; exact h2 i
  rw [this]; exact hb
end DetachD
end
end OverfullExplicit.Leaves.RepairA.Det
end
section
namespace OverfullExplicit.Leaves.RepairA.Det
open Finset Classical
open OverfullExplicit.Leaves.B1.B1
open OverfullExplicit.Leaves.Repair
open OverfullExplicit.Leaves.Repair.RepairD (cnt Good Near CutOdd CutEven deg_eq_ncard
  card_filter_eq_ncard ncard_cov)
noncomputable section
section HallSum
theorem hall_sum {X Y : Type*} [Fintype X] [Fintype Y] (r : X → Y → Prop)
    [∀ x y, Decidable (r x y)] (hcard : Fintype.card X = Fintype.card Y) (a b : ℕ)
    (hab : Fintype.card X ≤ a + b)
    (hX : ∀ x, a ≤ (univ.filter fun y => r x y).card)
    (hY : ∀ y, b ≤ (univ.filter fun x => r x y).card) :
    ∃ σ : X ≃ Y, ∀ x, r x (σ x) := by
  classical
  set s := Fintype.card X with hs
  let t : X → Finset Y := fun x => univ.filter fun y => r x y
  have hall : ∀ S : Finset X, S.card ≤ (S.biUnion t).card := by
    intro S
    by_cases hS : S.card ≤ a
    · rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simp
      · calc S.card ≤ (t x).card := by have := hX x; simp only [t]; omega
          _ ≤ (S.biUnion t).card := card_le_card (subset_biUnion_of_mem t hx)
    · have : S.biUnion t = univ := by
        apply eq_univ_of_forall
        intro y
        by_contra hy
        have hsub : S ⊆ univ.filter fun x => ¬ r x y := by
          intro x hx
          simp only [mem_filter, mem_univ, true_and]
          intro hxy
          apply hy
          exact mem_biUnion.2 ⟨x, hx, by simp [t, hxy]⟩
        have h1 := card_le_card hsub
        have h2 := card_filter_add_card_filter_not (s := (univ : Finset X)) (fun x => r x y)
        have h3 := hY y
        simp only [card_univ] at h2
        omega
      rw [this]; have := card_le_univ S; simp only [card_univ]; omega
  obtain ⟨f, hinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  have hb : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩
  refine ⟨Equiv.ofBijective f hb, fun x => ?_⟩
  have := hf x
  simpa [t] using this
end HallSum
section Reattach
variable {W : Type} [Fintype W] (J : SimpleGraph W) [DecidableRel J.Adj]
  (part : W → Option (Fin 4)) (L : Set (W × W))
def JrL (D : Finset W) : SimpleGraph (WdL L) where
  Adj a b := match a, b with
    | Sum.inl x, Sum.inl y => J.Adj x y ∧ ((x, y) ∉ L ∨ x ∈ D) ∧ ((y, x) ∉ L ∨ y ∈ D)
    | Sum.inl x, Sum.inr e => e.1.1 = x ∧ x ∉ D
    | Sum.inr e, Sum.inl x => e.1.1 = x ∧ x ∉ D
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    intro a b h
    rcases a with x | e <;> rcases b with y | e' <;>
      first | exact ⟨h.1.symm, h.2.2, h.2.1⟩ | exact h⟩
  loopless := ⟨by
    intro a h
    rcases a with x | e
    · exact h.1.ne rfl
    · exact h⟩
variable {J part L}
lemma jr_empty (hL : ∀ e ∈ L, part e.1 = none ∧ J.Adj e.1 e.2 ∧ part e.2 ≠ none) :
    JrL J L ∅ = JdL J L := by
  ext a b
  rcases a with x | e <;> rcases b with y | e'
  · show (J.Adj x y ∧ ((x, y) ∉ L ∨ x ∈ (∅ : Finset W)) ∧ ((y, x) ∉ L ∨ y ∈ (∅ : Finset W))) ↔
      (J.Adj x y ∧ (x, y) ∉ L ∧ (y, x) ∉ L)
    simp
  · show (e'.1.1 = x ∧ x ∉ (∅ : Finset W)) ↔ e'.1.1 = x
    simp
  · show (e.1.1 = y ∧ y ∉ (∅ : Finset W)) ↔ e.1.1 = y
    simp
  · exact Iff.rfl
end Reattach
section Step
variable {W : Type} [Fintype W] {J : SimpleGraph W} [DecidableRel J.Adj]
  {part : W → Option (Fin 4)} {L : Set (W × W)}
def reF {Δ : ℕ} (L : Set (W × W)) (f : WdL L → WdL L → Fin Δ) (u : W) (τ : W → Fin Δ) :
    WdL L → WdL L → Fin Δ
  | Sum.inl x, Sum.inl y =>
      if x = u ∧ (u, y) ∈ L then τ y else if y = u ∧ (u, x) ∈ L then τ x else f (Sum.inl x) (Sum.inl y)
  | a, b => f a b
set_option maxHeartbeats 4000000 in
theorem step_re (hL : ∀ e ∈ L, part e.1 = none ∧ J.Adj e.1 e.2 ∧ part e.2 ≠ none)
    (hsame : ∀ e ∈ L, ∀ e' ∈ L, e.1 = e'.1 → part e.2 = part e'.2)
    {Δ : ℕ} {D : Finset W} {u : W} (hu : part u = none) (huD : u ∉ D)
    {f : WdL L → WdL L → Fin Δ} (hf : Col (JrL J L D) f) (K dm : ℕ)
    (hsz : ∀ c, {a | Cov (JrL J L D) f c a}.ncard ≤ K)
    (hdm : ∀ w, (u, w) ∈ L → J.degree w ≤ dm)
    (hk : dm + K ≤ (univ.filter fun w => (u, w) ∈ L).card) :
    ∃ f', Col (JrL J L (insert u D)) f' ∧
      ∀ (q : WdL L → Prop), (∀ e : {e : W × W // e ∈ L}, e.1.1 = u →
          ∀ e' : {e : W × W // e ∈ L}, e'.1.1 = u → (q (Sum.inr e) ↔ q (Sum.inl e'.1.2))) →
        ∀ c, {a | q a ∧ Cov (JrL J L (insert u D)) f' c a}.ncard =
          {a | q a ∧ Cov (JrL J L D) f c a}.ncard := by
  set N := univ.filter fun w => (u, w) ∈ L with hN
  have hmemN : ∀ w, w ∈ N ↔ (u, w) ∈ L := fun w => by simp [hN]
  set G0 := JrL J L D
  set G1 := JrL J L (insert u D)
  let lf : {w // w ∈ N} → {e : W × W // e ∈ L} := fun w => ⟨(u, w.1), (hmemN w.1).1 w.2⟩
  let col : {w // w ∈ N} → Fin Δ := fun w => f (Sum.inl u) (Sum.inr (lf w))
  have hadjlf : ∀ w, G0.Adj (Sum.inl u) (Sum.inr (lf w)) := fun w => ⟨rfl, huD⟩
  have hcolinj : Function.Injective col := by
    intro w w' h
    have := hf.2 (Sum.inl u) _ _ (hadjlf w) (hadjlf w') h
    have h2 := congrArg (fun a : WdL L => match a with | Sum.inr e => e.1.2 | Sum.inl x => x) this
    exact Subtype.ext h2
  set C := univ.image col with hC
  have hCcard : Fintype.card {w // w ∈ N} = Fintype.card {c // c ∈ C} := by
    rw [Fintype.card_coe, Fintype.card_coe, hC, card_image_of_injective _ hcolinj, card_univ,
      Fintype.card_coe]
  obtain ⟨σ, hσ⟩ := hall_sum (fun (w : {w // w ∈ N}) (c : {c // c ∈ C}) => ¬ Cov G0 f c.1 (Sum.inl w.1))
    hCcard (N.card - dm) (N.card - K)
    (by rw [Fintype.card_coe]; omega)
    (by
      intro w
      have h1 : (univ.filter fun c : {c // c ∈ C} => Cov G0 f c.1 (Sum.inl w.1)).card ≤ dm := by
        have e1 : (univ.filter fun c : {c // c ∈ C} => Cov G0 f c.1 (Sum.inl w.1)).card ≤
            (univ.filter fun c : Fin Δ => Cov G0 f c (Sum.inl w.1)).card :=
          card_le_card_of_injOn Subtype.val (fun c hc => by simpa using hc)
            (fun a _ b _ h => Subtype.ext h)
        have e2 : (univ.filter fun c : Fin Δ => Cov G0 f c (Sum.inl w.1)).card ≤ J.degree w.1 := by
          rw [card_filter_eq_ncard, ncard_cov G0 hf, deg_eq_ncard, deg_eq_ncard]
          apply Set.ncard_le_ncard_of_injOn (fun a : WdL L => match a with | Sum.inl y => y | Sum.inr e => e.1.1)
          · intro a ha
            rcases a with y | e
            · exact ha.1
            · exfalso
              have h' : e.1.1 = w.1 := ha.1
              have := (hL e.1 e.2).1
              rw [h'] at this
              exact (hL _ ((hmemN w.1).1 w.2)).2.2 this
          · intro a ha b hb hab
            rcases a with y | e <;> rcases b with y' | e'
            · simp only at hab; rw [hab]
            · exfalso; have h' : e'.1.1 = w.1 := hb.1; have := (hL e'.1 e'.2).1; rw [h'] at this
              exact (hL _ ((hmemN w.1).1 w.2)).2.2 this
            · exfalso; have h' : e.1.1 = w.1 := ha.1; have := (hL e.1 e.2).1; rw [h'] at this
              exact (hL _ ((hmemN w.1).1 w.2)).2.2 this
            · exfalso; have h' : e.1.1 = w.1 := ha.1; have := (hL e.1 e.2).1; rw [h'] at this
              exact (hL _ ((hmemN w.1).1 w.2)).2.2 this
        have e3 := hdm w.1 ((hmemN w.1).1 w.2)
        omega
      have h2 := card_filter_add_card_filter_not (s := (univ : Finset {c // c ∈ C}))
        (fun c => Cov G0 f c.1 (Sum.inl w.1))
      have hNC : N.card = C.card := by rw [← Fintype.card_coe, hCcard, Fintype.card_coe]
      rw [card_univ, Fintype.card_coe] at h2
      omega)
    (by
      intro c
      have h1 : (univ.filter fun w : {w // w ∈ N} => Cov G0 f c.1 (Sum.inl w.1)).card ≤ K := by
        refine le_trans ?_ (hsz c.1)
        rw [← card_filter_eq_ncard]
        apply card_le_card_of_injOn (fun w : {w // w ∈ N} => (Sum.inl w.1 : WdL L))
        · intro w hw; simpa using hw
        · intro a _ b _ h; exact Subtype.ext (Sum.inl.inj h)
      have h2 := card_filter_add_card_filter_not (s := (univ : Finset {w // w ∈ N}))
        (fun w => Cov G0 f c.1 (Sum.inl w.1))
      rw [card_univ, Fintype.card_coe] at h2
      omega)
  set τ : W → Fin Δ := fun w => if h : w ∈ N then (σ ⟨w, h⟩).1 else f (Sum.inl u) (Sum.inl u)
    with hτ
  have hτN : ∀ w (h : w ∈ N), τ w = (σ ⟨w, h⟩).1 := fun w h => by simp [hτ, h]
  have hτC : ∀ w, w ∈ N → ∃ w', τ w = col w' := by
    intro w h
    have hm : (σ ⟨w, h⟩).1 ∈ univ.image col := (σ ⟨w, h⟩).2
    obtain ⟨w', -, hw'⟩ := mem_image.1 hm
    exact ⟨w', by rw [hτN w h, hw']⟩
  have hτinj : ∀ w w', w ∈ N → w' ∈ N → τ w = τ w' → w = w' := by
    intro w w' h h' he
    rw [hτN w h, hτN w' h'] at he
    have := σ.injective (Subtype.ext he)
    exact congrArg Subtype.val this
  have hτfree : ∀ w (h : w ∈ N), ¬ Cov G0 f (τ w) (Sum.inl w) := by
    intro w h; rw [hτN w h]; exact hσ ⟨w, h⟩
  have hτsurj : ∀ w' : {w // w ∈ N}, ∃ w, ∃ h : w ∈ N, τ w = col w' := by
    intro w'
    obtain ⟨x, hx⟩ := σ.surjective ⟨col w', by rw [hC]; exact mem_image_of_mem _ (mem_univ _)⟩
    exact ⟨x.1, x.2, by rw [hτN x.1 x.2]; simp [hx]⟩
  set f' := reF L f u τ with hf'
  have hUL : ∀ y, (y, u) ∉ L := fun y h => (hL _ h).2.2 hu
  have hG1ll : ∀ x y, G1.Adj (Sum.inl x) (Sum.inl y) ↔ J.Adj x y ∧
      ((x, y) ∉ L ∨ x ∈ insert u D) ∧ ((y, x) ∉ L ∨ y ∈ insert u D) := fun _ _ => Iff.rfl
  have hG0ll : ∀ x y, G0.Adj (Sum.inl x) (Sum.inl y) ↔ J.Adj x y ∧
      ((x, y) ∉ L ∨ x ∈ D) ∧ ((y, x) ∉ L ∨ y ∈ D) := fun _ _ => Iff.rfl
  have hagree : ∀ x y, ¬ (x = u ∧ (u, y) ∈ L) → ¬ (y = u ∧ (u, x) ∈ L) →
      (G1.Adj (Sum.inl x) (Sum.inl y) ↔ G0.Adj (Sum.inl x) (Sum.inl y)) := by
    intro x y h1 h2
    rw [hG1ll, hG0ll]
    constructor
    · rintro ⟨ha, hb, hc⟩
      refine ⟨ha, ?_, ?_⟩
      · rcases hb with hb | hb
        · exact Or.inl hb
        · rcases mem_insert.1 hb with rfl | hb
          · left; intro hxy; exact h1 ⟨rfl, hxy⟩
          · exact Or.inr hb
      · rcases hc with hc | hc
        · exact Or.inl hc
        · rcases mem_insert.1 hc with rfl | hc
          · left; intro hyx; exact h2 ⟨rfl, hyx⟩
          · exact Or.inr hc
    · rintro ⟨ha, hb, hc⟩
      exact ⟨ha, hb.imp_right (fun h => mem_insert_of_mem h), hc.imp_right (fun h => mem_insert_of_mem h)⟩
  have hnewadj : ∀ w, (u, w) ∈ L → G1.Adj (Sum.inl u) (Sum.inl w) := by
    intro w hw
    rw [hG1ll]
    exact ⟨(hL _ hw).2.1, Or.inr (mem_insert_self _ _), Or.inl (hUL w)⟩
  have hf'eq : ∀ x y, ¬ (x = u ∧ (u, y) ∈ L) → ¬ (y = u ∧ (u, x) ∈ L) →
      f' (Sum.inl x) (Sum.inl y) = f (Sum.inl x) (Sum.inl y) := by
    intro x y h1 h2
    show (if x = u ∧ (u, y) ∈ L then τ y else if y = u ∧ (u, x) ∈ L then τ x
      else f (Sum.inl x) (Sum.inl y)) = f (Sum.inl x) (Sum.inl y)
    rw [if_neg h1, if_neg h2]
  have hf'u : ∀ w, (u, w) ∈ L → f' (Sum.inl u) (Sum.inl w) = τ w := by
    intro w hw
    show (if u = u ∧ (u, w) ∈ L then τ w else if w = u ∧ (u, u) ∈ L then τ u
      else f (Sum.inl u) (Sum.inl w)) = τ w
    rw [if_pos ⟨rfl, hw⟩]
  have hf'w : ∀ w, (u, w) ∈ L → f' (Sum.inl w) (Sum.inl u) = τ w := by
    intro w hw
    have hwu : w ≠ u := fun h => (hL _ hw).2.2 (h ▸ hu)
    show (if w = u ∧ (u, u) ∈ L then τ u else if u = u ∧ (u, w) ∈ L then τ w
      else f (Sum.inl w) (Sum.inl u)) = τ w
    rw [if_neg (fun h => hwu h.1), if_pos ⟨rfl, hw⟩]
  have hleafu : ∀ e : {e : W × W // e ∈ L}, e.1.1 = u → ∀ b, ¬ G1.Adj (Sum.inr e) b := by
    intro e he b hb
    rcases b with y | e'
    · exact hb.2 (he ▸ hb.1 ▸ mem_insert_self _ _)
    · exact hb
  have hcolleaf : ∀ e : {e : W × W // e ∈ L}, e.1.1 = u →
      ∃ w : {w // w ∈ N}, f (Sum.inl u) (Sum.inr e) = col w ∧ lf w = e := by
    intro e he
    refine ⟨⟨e.1.2, (hmemN _).2 (by have := e.2; rw [← he]; exact this)⟩, ?_, ?_⟩
    · simp only [col, lf]
      congr 2
      exact Subtype.ext (Prod.ext he rfl)
    · exact Subtype.ext (Prod.ext he.symm rfl)
  have hpartU : ∀ w, (u, w) ∈ L → w ≠ u := fun w hw h => (hL _ hw).2.2 (h ▸ hu)
  have hcase : ∀ a b, G1.Adj a b → (∃ w, (u, w) ∈ L ∧ ((a = Sum.inl u ∧ b = Sum.inl w) ∨
      (a = Sum.inl w ∧ b = Sum.inl u))) ∨ (G0.Adj a b ∧ f' a b = f a b) := by
    intro a b hab
    rcases a with x | e <;> rcases b with y | e'
    · by_cases h1 : x = u ∧ (u, y) ∈ L
      · left; exact ⟨y, h1.2, Or.inl ⟨by rw [h1.1], rfl⟩⟩
      · by_cases h2 : y = u ∧ (u, x) ∈ L
        · left; exact ⟨x, h2.2, Or.inr ⟨rfl, by rw [h2.1]⟩⟩
        · right; exact ⟨(hagree x y h1 h2).1 hab, hf'eq x y h1 h2⟩
    · right
      have h' : e'.1.1 = x ∧ x ∉ insert u D := hab
      exact ⟨⟨h'.1, fun h => h'.2 (mem_insert_of_mem h)⟩, rfl⟩
    · right
      have h' : e.1.1 = y ∧ y ∉ insert u D := hab
      exact ⟨⟨h'.1, fun h => h'.2 (mem_insert_of_mem h)⟩, rfl⟩
    · exact absurd hab id
  have hold : ∀ a b, G0.Adj a b → ¬ (∃ e : {e : W × W // e ∈ L}, e.1.1 = u ∧
      ((a = Sum.inl u ∧ b = Sum.inr e) ∨ (a = Sum.inr e ∧ b = Sum.inl u))) →
      G1.Adj a b ∧ f' a b = f a b := by
    intro a b hab hno
    rcases a with x | e <;> rcases b with y | e'
    · have h1 : ¬ (x = u ∧ (u, y) ∈ L) := by
        rintro ⟨rfl, hxy⟩
        rcases ((hG0ll x y).1 hab).2.1 with h | h
        · exact h hxy
        · exact huD h
      have h2 : ¬ (y = u ∧ (u, x) ∈ L) := by
        rintro ⟨rfl, hyx⟩
        rcases ((hG0ll x y).1 hab).2.2 with h | h
        · exact h hyx
        · exact huD h
      exact ⟨(hagree x y h1 h2).2 hab, hf'eq x y h1 h2⟩
    · have h' : e'.1.1 = x ∧ x ∉ D := hab
      have hxu : x ≠ u := by
        rintro rfl; exact hno ⟨e', h'.1, Or.inl ⟨rfl, rfl⟩⟩
      exact ⟨⟨h'.1, fun h => (mem_insert.1 h).elim hxu h'.2⟩, rfl⟩
    · have h' : e.1.1 = y ∧ y ∉ D := hab
      have hyu : y ≠ u := by
        rintro rfl; exact hno ⟨e, h'.1, Or.inr ⟨rfl, rfl⟩⟩
      exact ⟨⟨h'.1, fun h => (mem_insert.1 h).elim hyu h'.2⟩, rfl⟩
    · exact absurd hab id
  have hleafτ : ∀ e : {e : W × W // e ∈ L}, e.1.1 = u →
      ∃ w, w ∈ N ∧ τ w = f (Sum.inl u) (Sum.inr e) := by
    intro e he
    obtain ⟨w0, hw0, -⟩ := hcolleaf e he
    obtain ⟨w, hw, hτw⟩ := hτsurj w0
    exact ⟨w, hw, by rw [hτw, hw0]⟩
  have hcol' : Col G1 f' := by
    constructor
    · intro a b hab
      rcases hcase a b hab with ⟨w, hw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h0, hfe⟩
      · rw [hf'u w hw, hf'w w hw]
      · rw [hf'u w hw, hf'w w hw]
      · rcases hcase b a hab.symm with ⟨w, hw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h0', hfe'⟩
        · exact absurd h0 (by
            intro h; rcases ((hG0ll w u).1 h).2.2 with h' | h'
            · exact h' hw
            · exact huD h')
        · exact absurd h0 (by
            intro h; rcases ((hG0ll u w).1 h).2.1 with h' | h'
            · exact h' hw
            · exact huD h')
        · rw [hfe, hfe']; exact hf.1 a b h0
    · intro a b b' hb hb' he
      rcases hcase a b hb with ⟨w, hw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h0, hfe⟩ <;>
        rcases hcase _ b' hb' with ⟨w', hw', ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩ | ⟨h0', hfe'⟩
      · rw [hf'u w hw, hf'u w' hw'] at he
        rw [hτinj w w' ((hmemN w).2 hw) ((hmemN w').2 hw') he]
      · exact absurd (Sum.inl.inj h1) (Ne.symm (hpartU w' hw'))
      ·
        rw [hf'u w hw, hfe'] at he
        obtain ⟨w0, hw0⟩ := hτC w ((hmemN w).2 hw)
        rw [hw0] at he
        have := hf.2 (Sum.inl u) _ _ (hadjlf w0) h0' he
        rw [← this] at hb'
        exact (hleafu (lf w0) rfl _ hb'.symm).elim
      · exact absurd (Sum.inl.inj h1) (hpartU w hw)
      · rfl
      · rw [hf'w w hw, hfe'] at he
        exact (hτfree w ((hmemN w).2 hw) ⟨b', h0', he.symm⟩).elim
      · subst h1
        rw [hfe, hf'u w' hw'] at he
        obtain ⟨w0, hw0⟩ := hτC w' ((hmemN w').2 hw')
        rw [hw0] at he
        have := hf.2 (Sum.inl u) _ _ h0 (hadjlf w0) he
        rw [this] at hb
        exact (hleafu (lf w0) rfl _ hb.symm).elim
      · subst h1
        rw [hfe, hf'w w' hw'] at he
        exact (hτfree w' ((hmemN w').2 hw') ⟨b, h0, he⟩).elim
      · rw [hfe, hfe'] at he
        exact hf.2 a b b' h0 h0' he
  refine ⟨f', hcol', ?_⟩
  intro q hq c
  let pos : {e : W × W // e ∈ L} → W := fun e =>
    if h : e.1.1 = u then (hleafτ e h).choose else e.1.2
  have hpos : ∀ e (h : e.1.1 = u), pos e ∈ N ∧ τ (pos e) = f (Sum.inl u) (Sum.inr e) := by
    intro e h
    simp only [pos, dif_pos h]
    exact (hleafτ e h).choose_spec
  let ψ : WdL L → WdL L := fun a => match a with
    | Sum.inr e => if e.1.1 = u then Sum.inl (pos e) else Sum.inr e
    | Sum.inl x => Sum.inl x
  have hψleaf : ∀ e : {e : W × W // e ∈ L}, e.1.1 = u → ψ (Sum.inr e) = Sum.inl (pos e) := by
    intro e h; simp only [ψ, if_pos h]
  have hψother : ∀ a, (∀ e : {e : W × W // e ∈ L}, e.1.1 = u → a ≠ Sum.inr e) → ψ a = a := by
    intro a ha
    rcases a with x | e
    · rfl
    · simp only [ψ]; rw [if_neg (fun h => ha e h rfl)]
  have hqpos : ∀ e : {e : W × W // e ∈ L}, e.1.1 = u → (q (Sum.inr e) ↔ q (Sum.inl (pos e))) := by
    intro e he
    have hm := (hpos e he).1
    have := hq e he ⟨(u, pos e), (hmemN _).1 hm⟩ rfl
    exact this
  symm
  apply Set.ncard_congr (fun a _ => ψ a)
  · rintro a ⟨hqa, b, hab, hfab⟩
    by_cases hal : ∃ e : {e : W × W // e ∈ L}, e.1.1 = u ∧ a = Sum.inr e
    · obtain ⟨e, he, rfl⟩ := hal
      rw [hψleaf e he]
      refine ⟨(hqpos e he).1 hqa, Sum.inl u, ?_, ?_⟩
      · exact (hnewadj _ ((hmemN _).1 (hpos e he).1)).symm
      · rw [hf'w _ ((hmemN _).1 (hpos e he).1), (hpos e he).2]
        rcases b with y | e'
        · have h' : e.1.1 = y ∧ y ∉ D := hab
          have hy : y = u := h'.1.symm.trans he
          subst hy
          rw [hf.1 _ _ hab] at hfab
          exact hfab
        · exact absurd hab id
    · push Not at hal
      rw [hψother a (fun e he h => hal e he h)]
      refine ⟨hqa, ?_⟩
      by_cases hleafpair : ∃ e : {e : W × W // e ∈ L}, e.1.1 = u ∧
          ((a = Sum.inl u ∧ b = Sum.inr e) ∨ (a = Sum.inr e ∧ b = Sum.inl u))
      · obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, -⟩⟩ := hleafpair
        · obtain ⟨w, hw, hτw⟩ := hleafτ e he
          exact ⟨Sum.inl w, hnewadj w ((hmemN w).1 hw), by rw [hf'u w ((hmemN w).1 hw), hτw, hfab]⟩
        · exact absurd rfl (hal e he)
      · obtain ⟨h1, h2⟩ := hold a b hab hleafpair
        exact ⟨b, h1, by rw [h2, hfab]⟩
  · rintro a a' ⟨-, ha⟩ ⟨-, ha'⟩ heq
    by_cases hal : ∃ e : {e : W × W // e ∈ L}, e.1.1 = u ∧ a = Sum.inr e
    · obtain ⟨e, he, rfl⟩ := hal
      by_cases hal' : ∃ e : {e : W × W // e ∈ L}, e.1.1 = u ∧ a' = Sum.inr e
      · obtain ⟨e', he', rfl⟩ := hal'
        simp only [hψleaf e he, hψleaf e' he'] at heq
        have h1 := (hpos e he).2
        have h2 := (hpos e' he').2
        rw [Sum.inl.inj heq] at h1
        have := hf.2 (Sum.inl u) (Sum.inr e) (Sum.inr e') (show G0.Adj (Sum.inl u) (Sum.inr e) from
          ⟨he, huD⟩) (show G0.Adj (Sum.inl u) (Sum.inr e') from ⟨he', huD⟩) (h1.symm.trans h2)
        exact this
      · push Not at hal'
        rw [hψleaf e he, hψother a' (fun e he h => hal' e he h)] at heq
        exfalso
        rw [← heq] at ha'
        obtain ⟨b, hb, hfb⟩ := ha'
        obtain ⟨b0, hb0, hfb0⟩ := ha
        have hc : c = f (Sum.inl u) (Sum.inr e) := by
          rcases b0 with y | e'
          · have h' : e.1.1 = y ∧ y ∉ D := hb0
            rw [← hfb0, hf.1 _ _ hb0]
            congr 1; rw [← h'.1, he]
          · exact absurd hb0 id
        exact hτfree _ (hpos e he).1 ⟨b, hb, by rw [(hpos e he).2, ← hc, hfb]⟩
    · push Not at hal
      rw [hψother a (fun e he h => hal e he h)] at heq
      by_cases hal' : ∃ e : {e : W × W // e ∈ L}, e.1.1 = u ∧ a' = Sum.inr e
      · obtain ⟨e', he', rfl⟩ := hal'
        rw [hψleaf e' he'] at heq
        exfalso
        rw [heq] at ha
        obtain ⟨b, hb, hfb⟩ := ha
        obtain ⟨b0, hb0, hfb0⟩ := ha'
        have hc : c = f (Sum.inl u) (Sum.inr e') := by
          rcases b0 with y | e''
          · have h' : e'.1.1 = y ∧ y ∉ D := hb0
            rw [← hfb0, hf.1 _ _ hb0]
            congr 1; rw [← h'.1, he']
          · exact absurd hb0 id
        exact hτfree _ (hpos e' he').1 ⟨b, hb, by rw [(hpos e' he').2, ← hc, hfb]⟩
      · push Not at hal'
        rw [hψother a' (fun e he h => hal' e he h)] at heq
        exact heq
  · rintro a' ⟨hqa', b', hab', hfab'⟩
    rcases hcase a' b' hab' with ⟨w, hw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h0, hfe⟩
    ·
      refine ⟨Sum.inl u, ⟨hqa', ?_⟩, rfl⟩
      rw [hf'u w hw] at hfab'
      obtain ⟨w0, hw0⟩ := hτC w ((hmemN w).2 hw)
      exact ⟨Sum.inr (lf w0), hadjlf w0, by rw [← hfab', hw0]⟩
    ·
      rw [hf'w w hw] at hfab'
      obtain ⟨w0, hw0⟩ := hτC w ((hmemN w).2 hw)
      have hl0 : (lf w0).1.1 = u := rfl
      refine ⟨Sum.inr (lf w0), ⟨?_, ⟨Sum.inl u, (hadjlf w0).symm, ?_⟩⟩, ?_⟩
      · have := hpos (lf w0) hl0
        have hpe : pos (lf w0) = w := hτinj _ _ this.1 ((hmemN w).2 hw) (by rw [this.2, hw0])
        rw [hqpos (lf w0) hl0, hpe]; exact hqa'
      · rw [← hf.1 _ _ (hadjlf w0)]; rw [← hfab', hw0]
      · rw [hψleaf _ hl0]
        have := hpos (lf w0) hl0
        rw [hτinj _ _ this.1 ((hmemN w).2 hw) (by rw [this.2, hw0])]
    · have hnl : ∀ e : {e : W × W // e ∈ L}, e.1.1 = u → a' ≠ Sum.inr e := by
        intro e he h; rw [h] at hab'; exact hleafu e he _ hab'
      refine ⟨a', ⟨hqa', b', h0, by rw [← hfe]; exact hfab'⟩, hψother a' hnl⟩
end Step
section Lift
variable {W : Type} [Fintype W] {J : SimpleGraph W} [DecidableRel J.Adj]
  {part : W → Option (Fin 4)} {L : Set (W × W)}
theorem reattach_all (hL : ∀ e ∈ L, part e.1 = none ∧ J.Adj e.1 e.2 ∧ part e.2 ≠ none)
    (hsame : ∀ e ∈ L, ∀ e' ∈ L, e.1 = e'.1 → part e.2 = part e'.2)
    {Δ : ℕ} {g : WdL L → WdL L → Fin Δ} (hg : Col (JdL J L) g) (K dm : ℕ)
    (hsz : ∀ c, {a | Cov (JdL J L) g c a}.ncard ≤ K)
    (hdm : ∀ w, part w ≠ none → J.degree w ≤ dm)
    (hk : ∀ u, part u = none → dm + K ≤ (univ.filter fun w => (u, w) ∈ L).card) :
    ∃ f : W → W → Fin Δ, Col J f ∧ ∀ c i, cnt J f c (fun v => part v = some i) =
      cnt (JdL J L) g c (fun a => partdL part L a = some i) := by
  have hind : ∀ T : Finset W, (∀ u ∈ T, part u = none) →
      ∃ f', Col (JrL J L T) f' ∧ (∀ c, {a | Cov (JrL J L T) f' c a}.ncard =
        {a | Cov (JdL J L) g c a}.ncard) ∧
        ∀ c i, {a | partdL part L a = some i ∧ Cov (JrL J L T) f' c a}.ncard =
          {a | partdL part L a = some i ∧ Cov (JdL J L) g c a}.ncard := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      rw [jr_empty hL]
      exact ⟨g, hg, fun _ => rfl, fun _ _ => rfl⟩
    | insert u T hu ih =>
      intro hT
      obtain ⟨f', hf', hc', hp'⟩ := ih (fun v hv => hT v (mem_insert_of_mem hv))
      have hU := hT u (mem_insert_self _ _)
      obtain ⟨f'', hf'', hcnt⟩ := step_re hL hsame hU hu hf' K dm
        (fun c => by rw [hc' c]; exact hsz c) (fun w hw => hdm w (hL _ hw).2.2) (hk u hU)
      refine ⟨f'', hf'', fun c => ?_, fun c i => ?_⟩
      · have := hcnt (fun _ => True) (fun _ _ _ _ => Iff.rfl) c
        simp only [true_and] at this
        rw [this, hc' c]
      · have := hcnt (fun a => partdL part L a = some i)
          (fun e he e' he' => by
            show part e.1.2 = some i ↔ part e'.1.2 = some i
            rw [hsame _ e.2 _ e'.2 (by rw [he, he'])]) c
        rw [this, hp' c i]
  obtain ⟨f', hf', -, hp'⟩ := hind (univ.filter fun u => part u = none) (fun u hu => by simpa using hu)
  set T := univ.filter fun u => part u = none
  have hadj : ∀ x y, (JrL J L T).Adj (Sum.inl x) (Sum.inl y) ↔ J.Adj x y := by
    intro x y
    show (J.Adj x y ∧ ((x, y) ∉ L ∨ x ∈ T) ∧ ((y, x) ∉ L ∨ y ∈ T)) ↔ J.Adj x y
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_, ?_⟩
      · by_cases hxy : (x, y) ∈ L
        · right; simpa [T] using (hL _ hxy).1
        · left; exact hxy
      · by_cases hyx : (y, x) ∈ L
        · right; simpa [T] using (hL _ hyx).1
        · left; exact hyx
  have hnoleaf : ∀ x (e : {e : W × W // e ∈ L}), ¬ (JrL J L T).Adj (Sum.inl x) (Sum.inr e) := by
    intro x e h
    have h' : e.1.1 = x ∧ x ∉ T := h
    apply h'.2
    have := (hL e.1 e.2).1
    rw [h'.1] at this
    simpa [T] using this
  have hcov : ∀ c x, Cov J (fun x y => f' (Sum.inl x) (Sum.inl y)) c x ↔
      Cov (JrL J L T) f' c (Sum.inl x) := by
    intro c x
    constructor
    · rintro ⟨y, hy, hc⟩; exact ⟨Sum.inl y, (hadj x y).2 hy, hc⟩
    · rintro ⟨b, hb, hc⟩
      rcases b with y | e
      · exact ⟨y, (hadj x y).1 hb, hc⟩
      · exact absurd hb (hnoleaf x e)
  refine ⟨fun x y => f' (Sum.inl x) (Sum.inl y), ⟨fun v w h => hf'.1 _ _ ((hadj v w).2 h),
    fun v w w' h h' he => Sum.inl.inj (hf'.2 _ _ _ ((hadj v w).2 h) ((hadj v w').2 h') he)⟩,
    fun c i => ?_⟩
  rw [cnt, cnt, ← hp' c i]
  have : {a | partdL part L a = some i ∧ Cov (JrL J L T) f' c a} =
      Sum.inl '' {v | part v = some i ∧ Cov J (fun x y => f' (Sum.inl x) (Sum.inl y)) c v} := by
    ext a
    rcases a with x | e
    · simp only [Set.mem_setOf_eq, Set.mem_image, Sum.inl.injEq, exists_eq_right]
      rw [hcov]; rfl
    · simp only [Set.mem_setOf_eq, Set.mem_image]
      constructor
      · rintro ⟨-, b, hb, -⟩
        rcases b with y | e'
        · exact absurd hb.symm (hnoleaf y e)
        · exact absurd hb id
      · rintro ⟨_, _, h⟩; exact absurd h (by simp)
  rw [this, Set.ncard_image_of_injective _ Sum.inl_injective]
end Lift
end
end OverfullExplicit.Leaves.RepairA.Det
end
section
namespace OverfullExplicit.Leaves.RepairA
open Finset Classical
open OverfullExplicit.Leaves.B1.B1
open OverfullExplicit.Leaves.Repair
open OverfullExplicit.Leaves.Repair.RepairD (cnt Good Near CutOdd CutEven deg_eq_ncard
  card_filter_eq_ncard ncard_cov cov_of_deg sum_cnt)
noncomputable section
def RepairRect (uU lL eE : ℝ) (Δ₁ : ℕ) : Prop :=
  ∀ (Δ : ℕ), Δ₁ ≤ Δ →
  ∀ (W : Type) [Fintype W] (J : SimpleGraph W) [DecidableRel J.Adj]
    (part : W → Option (Fin 4)) (p : Fin 4 → ℕ),
  let col : (W → W → Fin Δ) → Prop := fun f => (∀ v w, J.Adj v w → f v w = f w v) ∧
    ∀ v w w', J.Adj v w → J.Adj v w' → f v w = f v w' → w = w'
  let cov : (W → W → Fin Δ) → Fin Δ → W → Prop := fun f c v => ∃ w, J.Adj v w ∧ f v w = c
  let good : (W → W → Fin Δ) → Fin Δ → Prop := fun f c => (∀ u, part u = none → cov f c u) ∧
    ∀ i, ({v | part v = some i ∧ cov f c v}.ncard + p i) % 2 = 0
  (∀ x y, J.Adj x y → part x = none ∨ part y = none ∨ part x ≠ part y) →
  (∀ u, part u = none → J.degree u = Δ) → ({u | part u = none}.ncard : ℝ) ≤ uU * Δ →
  (∀ v, part v ≠ none → (J.degree v : ℝ) ≤ lL * Δ) → (J.edgeFinset.card : ℝ) ≤ eE * Δ ^ 2 →
  (∀ i, (∑ v, if part v = some i then J.degree v else 0) % 2 = Δ * p i % 2) →
  (∃ f, col f ∧ {c | ¬ good f c}.ncard ≤ 2) →
  (∀ (S : Finset W) (I : Finset (Fin 4)), (∀ v i, part v = some i → (v ∈ S ↔ i ∈ I)) →
    let d : W → ℕ := fun v => {w | J.Adj v w ∧ (v ∈ S ↔ w ∉ S)}.ncard
    ({v | v ∈ S ∧ part v = none}.ncard + ∑ i ∈ I, p i) % 2 = 1 → Δ ≤ ∑ v ∈ S, d v) →
  (∀ (S : Finset W) (I : Finset (Fin 4)), (∀ v i, part v = some i → (v ∈ S ↔ i ∈ I)) →
    let d : W → ℕ := fun v => {w | J.Adj v w ∧ (v ∈ S ↔ w ∉ S)}.ncard
    ({v | v ∈ S ∧ part v = none}.ncard + ∑ i ∈ I, p i) % 2 = 0 → ∀ v, 2 * d v ≤ ∑ v ∈ S, d v) →
  ∃ f, col f ∧ ∀ c, good f c
section Home
variable {W : Type} [Fintype W] (J : SimpleGraph W) (part : W → Option (Fin 4))
def lnk (u : W) (l : Fin 4) : ℕ := (univ.filter fun w => J.Adj u w ∧ part w = some l).card
def home (u : W) : Fin 4 :=
  (exists_max_image (univ : Finset (Fin 4)) (lnk J part u) univ_nonempty).choose
lemma lnk_le_home (u : W) (l : Fin 4) : lnk J part u l ≤ lnk J part u (home J part u) :=
  (exists_max_image (univ : Finset (Fin 4)) (lnk J part u) univ_nonempty).choose_spec.2 l (mem_univ _)
def Lh : Set (W × W) := {e | part e.1 = none ∧ J.Adj e.1 e.2 ∧ part e.2 = some (home J part e.1)}
def lamd : Det.WdL (Lh J part) → Fin 4
  | Sum.inl v => (part v).getD (home J part v)
  | Sum.inr e => (part e.1.2).getD 0
variable {J part}
lemma Lh_spec : ∀ e ∈ Lh J part, part e.1 = none ∧ J.Adj e.1 e.2 ∧ part e.2 ≠ none := by
  intro e he; exact ⟨he.1, he.2.1, by rw [he.2.2]; simp⟩
lemma Lh_same : ∀ e ∈ Lh J part, ∀ e' ∈ Lh J part, e.1 = e'.1 → part e.2 = part e'.2 := by
  intro e he e' he' h; rw [he.2.2, he'.2.2, h]
lemma lamd_spec : ∀ a l, Det.partdL part (Lh J part) a = some l → lamd J part a = l := by
  intro a l h
  rcases a with v | e
  · have h' : part v = some l := h
    simp [lamd, h']
  · have h' : part e.1.2 = some l := h
    simp [lamd, h']
lemma home_big {u : W} :
    J.degree u ≤ 4 * lnk J part u (home J part u) + (univ.filter fun w => part w = none).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsplit : J.neighborFinset u ⊆ (univ.filter fun w => part w = none) ∪
      (univ : Finset (Fin 4)).biUnion (fun l => univ.filter fun w => J.Adj u w ∧ part w = some l) := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    cases hpw : part w with
    | none => exact mem_union_left _ (by simp [hpw])
    | some l => exact mem_union_right _ (mem_biUnion.2 ⟨l, mem_univ _, by simp [hw, hpw]⟩)
  refine (card_le_card hsplit).trans ((card_union_le _ _).trans ?_)
  have := card_biUnion_le (s := (univ : Finset (Fin 4)))
    (t := fun l => univ.filter fun w => J.Adj u w ∧ part w = some l)
  have h2 : ∑ l : Fin 4, (univ.filter fun w => J.Adj u w ∧ part w = some l).card ≤
      ∑ _l : Fin 4, lnk J part u (home J part u) := sum_le_sum (fun l _ => lnk_le_home J part u l)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
  omega
lemma card_links (u : W) (hu : part u = none) :
    (univ.filter fun w => (u, w) ∈ Lh J part).card = lnk J part u (home J part u) := by
  unfold lnk; congr 1; ext w; simp [Lh, hu]
end Home
section Main
variable {W : Type} [Fintype W] {J : SimpleGraph W} [DecidableRel J.Adj]
  {part : W → Option (Fin 4)}
lemma card_priv {u : W} (hu : part u = none) :
    lnk J part u (home J part u) ≤ (univ.filter (Priv (Det.JdL J (Lh J part))
      (Det.partdL part (Lh J part)) (lamd J part) (Sum.inl u))).card := by
  rw [← card_links u hu]
  apply card_le_card_of_injOn (fun w => if h : (u, w) ∈ Lh J part then
    (Sum.inr ⟨(u, w), h⟩ : Det.WdL (Lh J part)) else Sum.inl u)
  · intro w hw
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hw ⊢
    rw [dif_pos hw]
    refine ⟨(rfl : u = u), ?_, ?_⟩
    · intro b hb
      rcases b with y | e'
      · have : u = y := hb; rw [this]
      · exact absurd hb id
    · show part w = some ((part u).getD (home J part u))
      rw [hu, Option.getD_none]; exact hw.2.2
  · intro w hw w' hw' h
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hw hw'
    simp only [dif_pos hw, dif_pos hw'] at h
    have := congrArg Subtype.val (Sum.inr.inj h)
    exact (Prod.mk.inj this).2
lemma card_pend {u : W} (hu : part u = none) :
    lnk J part u (home J part u) ≤ (univ.filter fun w => (Det.JdL J (Lh J part)).Adj (Sum.inl u) w ∧
      Det.partdL part (Lh J part) w = some (lamd J part (Sum.inl u)) ∧
      (Det.JdL J (Lh J part)).degree w = 1).card := by
  refine (card_priv hu).trans (card_le_card ?_)
  intro a ha
  simp only [mem_filter, mem_univ, true_and] at ha ⊢
  refine ⟨ha.1, ha.2.2, ?_⟩
  rw [deg_eq_ncard]
  have : {b | (Det.JdL J (Lh J part)).Adj a b} = {Sum.inl u} := by
    ext b
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    exact ⟨fun hb => ha.2.1 b hb, fun hb => hb ▸ ha.1.symm⟩
  rw [this, Set.ncard_singleton]
end Main
end
end OverfullExplicit.Leaves.RepairA
end
section
namespace OverfullExplicit.Leaves.RepairA
open Finset Classical
open OverfullExplicit.Leaves.B1.B1
open OverfullExplicit.Leaves.Repair
open OverfullExplicit.Leaves.Repair.RepairD
open OverfullExplicit.Leaves.Repair.RepairD.KempeB1
noncomputable section
section PrepRoundC
variable {V : Type} [Fintype V] {G : SimpleGraph V} {part : V → Option (Fin 4)} {lam : V → Fin 4}
  {Δ : ℕ}
def HelpHyp (G : SimpleGraph V) (part : V → Option (Fin 4)) (lam : V → Fin 4) (Δ a b : ℕ) : Prop :=
  ∀ u, part u = none → b * Δ + 3 * a ≤ a * (univ.filter (Priv G part lam u)).card
lemma suit_countC (H : SwHyp G part lam Δ) {a b : ℕ} (hH : HelpHyp G part lam Δ a b)
    (hab1 : 4 * b * Δ + 12 * a ≤ 3 * a * Δ) (hab2 : 2 * b * Δ + 6 * a ≤ a * Δ)
    {g : V → V → Fin Δ} (hc : Col G g) (s sb p : Fin Δ) (prev : Bool) (z z' : V) :
    b * Δ ≤ a * (univ.filter (SuitR G part lam g s sb p prev z z')).card := by
  set S := (univ.filter (SuitR G part lam g s sb p prev z z')).card with hS
  by_cases hz : part z = none
  ·
    have h1 := card_privcol (lam := lam) (part := part) hc z (g := g)
    have h2 := hH z hz
    have h3 := card_sdiff_three (univ.filter fun h : Fin Δ => ∃ ℓ, Priv G part lam z ℓ ∧ g z ℓ = h) s sb p
    have hsub : ((univ.filter fun h : Fin Δ => ∃ ℓ, Priv G part lam z ℓ ∧ g z ℓ = h).filter
        fun h => h ≠ s ∧ h ≠ sb ∧ h ≠ p) ⊆ univ.filter (SuitR G part lam g s sb p prev z z') := by
      intro h hh
      simp only [mem_filter, mem_univ, true_and] at hh ⊢
      exact ⟨hh.2.1, hh.2.2.1, hh.2.2.2, ⟨fun _ => hh.1, fun h' => absurd hz h'⟩,
        fun _ h' => absurd hz h'⟩
    have := card_le_card hsub
    have hPS : (univ.filter (Priv G part lam z)).card ≤ S + 3 := by omega
    have := Nat.mul_le_mul_left a hPS
    nlinarith
  · have hdz := H.hlab z hz
    have ha := card_absent hc z (g := g)
    by_cases hpz : prev = true ∧ part z' ≠ none
    · have hdz' := H.hlab z' hpz.2
      have ha' := card_absent hc z' (g := g)
      have hsub : ((univ.filter fun h : Fin Δ => ¬ Cov G g h z ∧ ¬ Cov G g h z').filter
          fun h => h ≠ s ∧ h ≠ sb ∧ h ≠ p) ⊆ univ.filter (SuitR G part lam g s sb p prev z z') := by
        intro h hh
        simp only [mem_filter, mem_univ, true_and] at hh ⊢
        exact ⟨hh.2.1, hh.2.2.1, hh.2.2.2, ⟨fun h' => absurd h' hz, fun _ => hh.1.1⟩,
          fun _ _ _ => hh.1.2⟩
      have h3 := card_sdiff_three (univ.filter fun h : Fin Δ => ¬ Cov G g h z ∧ ¬ Cov G g h z') s sb p
      have hu : (univ.filter fun h : Fin Δ => ¬ Cov G g h z) ⊆
          (univ.filter fun h : Fin Δ => ¬ Cov G g h z ∧ ¬ Cov G g h z') ∪
            (univ.filter fun h : Fin Δ => Cov G g h z') := by
        intro h hh
        simp only [mem_filter, mem_univ, true_and, mem_union] at hh ⊢
        by_cases e : Cov G g h z'
        · right; exact e
        · left; exact ⟨hh, e⟩
      have h4 := (card_le_card hu).trans (card_union_le _ _)
      have h5 : (univ.filter fun h : Fin Δ => Cov G g h z').card = G.degree z' := by
        rw [card_filter_eq_ncard]; exact ncard_cov G hc z'
      have := card_le_card hsub
      have hS2 : Δ ≤ 2 * S + 6 := by omega
      have := Nat.mul_le_mul_left a hS2
      nlinarith
    · have hsub : ((univ.filter fun h : Fin Δ => ¬ Cov G g h z).filter
          fun h => h ≠ s ∧ h ≠ sb ∧ h ≠ p) ⊆ univ.filter (SuitR G part lam g s sb p prev z z') := by
        intro h hh
        simp only [mem_filter, mem_univ, true_and] at hh ⊢
        refine ⟨hh.2.1, hh.2.2.1, hh.2.2.2, ⟨fun h' => absurd h' hz, fun _ => hh.1⟩, ?_⟩
        intro hp _ hz'
        exact absurd ⟨hp, hz'⟩ hpz
      have h3 := card_sdiff_three (univ.filter fun h : Fin Δ => ¬ Cov G g h z) s sb p
      have := card_le_card hsub
      have hS3 : 3 * Δ ≤ 4 * S + 12 := by omega
      have := Nat.mul_le_mul_left a hS3
      nlinarith
lemma exists_helperC {ι : Type} {a b : ℕ} (T : Finset ι) (P : ι → Fin Δ → Prop) (hΔ : 0 < Δ)
    (hT : ∀ t ∈ T, b * Δ ≤ a * (univ.filter (P t)).card) :
    ∃ h, b * T.card ≤ a * (T.filter fun t => P t h).card := by
  by_contra hno
  push Not at hno
  have h1 : ∑ h : Fin Δ, a * (T.filter fun t => P t h).card < ∑ _h : Fin Δ, b * T.card :=
    sum_lt_sum_of_nonempty ⟨⟨0, hΔ⟩, mem_univ _⟩ (fun h _ => hno h)
  have h2 : ∑ h : Fin Δ, (T.filter fun t => P t h).card = ∑ t ∈ T, (univ.filter (P t)).card := by
    simp only [card_filter]; exact sum_comm
  rw [← mul_sum, h2, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
  have h3 : ∑ t ∈ T, b * Δ ≤ ∑ t ∈ T, a * (univ.filter (P t)).card := sum_le_sum hT
  rw [sum_const, smul_eq_mul, ← mul_sum] at h3
  nlinarith
lemma card_own_cross (H : SwHyp G part lam Δ) {Q : Type} (Tw : Finset Q) (zf mf : Q → V)
    (hadj : ∀ t ∈ Tw, G.Adj (zf t) (mf t)) (hlamne : ∀ t ∈ Tw, lam (zf t) ≠ lam (mf t))
    (hcross : ∀ t ∈ Tw, ∀ t' ∈ Tw, lam (zf t) ≠ lam (mf t'))
    (hinj : ∀ t ∈ Tw, ∀ t' ∈ Tw, zf t = zf t' → mf t = mf t' → t = t')
    (hinj' : ∀ t ∈ Tw, ∀ t' ∈ Tw, mf t = mf t' → zf t = zf t' → t = t')
    (prev : Bool) (a : V) :
    (Tw.filter fun t => Own G part lam (zf t) a ∨ (prev = true ∧ Own G part lam (mf t) a)).card ≤ Δ := by
  set S := Tw.filter fun t => Own G part lam (zf t) a ∨ (prev = true ∧ Own G part lam (mf t) a) with hSdef
  rcases S.eq_empty_or_nonempty with he | ⟨t0, ht0⟩
  · rw [he]; simp
  obtain ⟨ht0T, ht0o⟩ := mem_filter.1 ht0
  obtain ⟨w, m, hwm, hlw, hOw⟩ : ∃ w m, G.Adj w m ∧ lam w ≠ lam m ∧ Own G part lam w a := by
    rcases ht0o with h | h
    · exact ⟨zf t0, mf t0, hadj t0 ht0T, hlamne t0 ht0T, h⟩
    · exact ⟨mf t0, zf t0, (hadj t0 ht0T).symm, (hlamne t0 ht0T).symm, h.2⟩
  have hrole : ∀ t ∈ S, zf t = w ∨ mf t = w := by
    intro t ht
    obtain ⟨htT, hto⟩ := mem_filter.1 ht
    rcases hto with h | h
    · exact Or.inl (own_eq H (hadj t htT) (hlamne t htT) hwm hlw h hOw)
    · exact Or.inr (own_eq H (hadj t htT).symm (hlamne t htT).symm hwm hlw h.2 hOw)
  have hsub : S ⊆ Tw.filter (fun t => zf t = w) ∪ Tw.filter (fun t => mf t = w) := by
    intro t ht
    have htT := (mem_filter.1 ht).1
    rcases hrole t ht with h | h
    · exact mem_union_left _ (mem_filter.2 ⟨htT, h⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨htT, h⟩)
  by_cases hz : ∃ t1 ∈ Tw, zf t1 = w
  · obtain ⟨t1, ht1, he1⟩ := hz
    have hm : Tw.filter (fun t => mf t = w) = ∅ := by
      rw [filter_eq_empty_iff]
      intro t ht he
      exact hcross t1 ht1 t ht (by rw [he1, he])
    rw [hm, union_empty] at hsub
    exact (card_le_card hsub).trans (card_role H Tw zf mf hadj hinj w)
  · push Not at hz
    have hz' : Tw.filter (fun t => zf t = w) = ∅ := by
      rw [filter_eq_empty_iff]; exact hz
    rw [hz', empty_union] at hsub
    exact (card_le_card hsub).trans
      (card_role H Tw mf zf (fun t ht => (hadj t ht).symm) hinj' w)
set_option maxHeartbeats 2000000 in
theorem prepRoundC (H : SwHyp G part lam Δ) {a b : ℕ} (hH : HelpHyp G part lam Δ a b)
    (hab1 : 4 * b * Δ + 12 * a ≤ 3 * a * Δ) (hab2 : 2 * b * Δ + 6 * a ≤ a * Δ)
    {g : V → V → Fin Δ} (hc : Col G g) {s sb : Fin Δ}
    (hssb : s ≠ sb) {Q : Type} (Tw : Finset Q) (zf mf : Q → V) (pf : Q → Fin Δ) (prev : Bool)
    (hadj : ∀ t ∈ Tw, G.Adj (zf t) (mf t)) (hlamne : ∀ t ∈ Tw, lam (zf t) ≠ lam (mf t))
    (hcross : ∀ t ∈ Tw, ∀ t' ∈ Tw, lam (zf t) ≠ lam (mf t'))
    (hinj : ∀ t ∈ Tw, ∀ t' ∈ Tw, zf t = zf t' → mf t = mf t' → t = t')
    (hinj' : ∀ t ∈ Tw, ∀ t' ∈ Tw, mf t = mf t' → zf t = zf t' → t = t')
    (hps : ∀ t ∈ Tw, pf t ≠ s)
    (hprev : prev = true → ∀ t ∈ Tw, Prep G part lam g s (mf t)) (Ucard : ℕ)
    (hUc : (univ.filter fun u => part u = none).card ≤ Ucard) :
    ∃ g', Col G g' ∧ SamePar G part g g' ∧ ∃ Tw' ⊆ Tw,
      b * Tw.card ≤ a * ((if prev then 4 else 2) * Tw'.card +
        (12 * Δ + if prev then 4 * Ucard else 0)) ∧
      ∀ t ∈ Tw', Prep G part lam g' s (zf t) ∧ (prev = true → Prep G part lam g' s (mf t)) ∧
        (∀ x y, g x y = pf t → g' x y = pf t) ∧
        (∀ v, Prep G part lam g sb v → Prep G part lam g' sb v) := by
  have hΔ := H.hΔ
  obtain ⟨h, hh⟩ := exists_helperC Tw (fun t h => SuitR G part lam g s sb (pf t) prev (zf t) (mf t) h)
    (by omega) (fun t _ => suit_countC H hH hab1 hab2 hc s sb (pf t) prev (zf t) (mf t))
  set Ts := Tw.filter (fun t => SuitR G part lam g s sb (pf t) prev (zf t) (mf t) h) with hTs
  have hTsT : Ts ⊆ Tw := filter_subset _ _
  have hsuit : ∀ t ∈ Ts, SuitR G part lam g s sb (pf t) prev (zf t) (mf t) h :=
    fun t ht => (mem_filter.1 ht).2
  rcases Ts.eq_empty_or_nonempty with hemp | ⟨t0, ht0⟩
  · refine ⟨g, hc, SamePar.refl _ _ _, ∅, empty_subset _, ?_, fun t ht => absurd ht (by simp)⟩
    rw [hemp, card_empty, mul_zero] at hh; exact hh.trans (Nat.zero_le _)
  have hsh : s ≠ h := (hsuit t0 ht0).1.symm
  set tgt : Q → Option V := fun t => tgtE G part lam g s h (zf t) with htgtdef
  set prot : Q → Option V := fun t => if prev then protE G part lam g s h (zf t) (mf t) else none
    with hprotdef
  have htgt : ∀ t ∈ Ts, ∀ a, tgt t = some a → IsEnd G g s h a := by
    intro t ht a ha
    obtain ⟨-, h1, h2⟩ := tgtE_own ha
    have hS := (hsuit t ht).2.2.2.1
    by_cases hz : part (zf t) = none
    · obtain ⟨hp, he⟩ := h1 hz
      exact priv_end hc hsh hp (Or.inl he)
    · obtain ⟨rfl, hcs⟩ := h2 hz
      exact Or.inl ⟨hcs, hS.2 hz⟩
  have hprot : ∀ t ∈ Ts, ∀ a, prot t = some a → IsEnd G g s h a := by
    intro t ht a ha
    by_cases hp : prev = true
    · simp only [hprotdef, hp, if_true] at ha
      obtain ⟨-, h1, h2⟩ := protE_own ha
      have hP := hprev hp t (hTsT ht)
      by_cases hz : part (mf t) = none
      · obtain ⟨hp', he⟩ := h1 hz
        exact priv_end hc hsh hp' (Or.inr he)
      · obtain ⟨rfl, -, hch⟩ := h2 hz
        exact Or.inr ⟨hch, hP.2 hz⟩
    · simp only [hprotdef, hp, if_false] at ha
      simp at ha
  have hk : ∀ t ∈ Ts, (tgt t).toFinset.card + (prot t).toFinset.card ≤ (if prev then 2 else 1) := by
    intro t _
    have h1 : (tgt t).toFinset.card ≤ 1 := by cases tgt t <;> simp
    by_cases hp : prev = true
    · have h2 : (prot t).toFinset.card ≤ 1 := by cases prot t <;> simp
      simp only [hp, if_true]; omega
    · have h2 : prot t = none := by simp [hprotdef, hp]
      simp only [h2, Option.toFinset_none, card_empty, hp, if_false]
      simp only [Bool.not_eq_true] at hp
      rw [hp] at *; simp only [Bool.false_eq_true, if_false]; omega
  have hown_t : ∀ t a, tgt t = some a → Own G part lam (zf t) a := fun t a ha => (tgtE_own ha).1
  have hown_p : ∀ t a, prot t = some a → Own G part lam (mf t) a := by
    intro t a ha
    by_cases hp : prev = true
    · simp only [hprotdef, hp, if_true] at ha; exact (protE_own ha).1
    · simp [hprotdef, hp] at ha
  have hB : ∀ B : Finset V, B.card ≤ 12 →
      (Ts.filter fun t => (∃ a ∈ B, tgt t = some a) ∨ (∃ a ∈ B, prot t = some a)).card ≤ 12 * Δ := by
    intro B hBc
    have hsub : (Ts.filter fun t => (∃ a ∈ B, tgt t = some a) ∨ (∃ a ∈ B, prot t = some a)) ⊆
        B.biUnion (fun a => Tw.filter (fun t => Own G part lam (zf t) a ∨
          (prev = true ∧ Own G part lam (mf t) a))) := by
      intro t ht
      rw [mem_filter] at ht
      simp only [mem_biUnion]
      rcases ht.2 with ⟨a, ha, he⟩ | ⟨a, ha, he⟩
      · exact ⟨a, ha, mem_filter.2 ⟨hTsT ht.1, Or.inl (hown_t t a he)⟩⟩
      · refine ⟨a, ha, mem_filter.2 ⟨hTsT ht.1, Or.inr ⟨?_, hown_p t a he⟩⟩⟩
        by_contra hp
        simp [hprotdef, hp] at he
    refine (card_le_card hsub).trans ((card_biUnion_le).trans ?_)
    have hper : ∀ a ∈ B, (Tw.filter (fun t => Own G part lam (zf t) a ∨
        (prev = true ∧ Own G part lam (mf t) a))).card ≤ Δ :=
      fun a _ => card_own_cross H Tw zf mf hadj hlamne hcross hinj hinj' prev a
    refine (sum_le_sum hper).trans ?_
    rw [sum_const, smul_eq_mul]
    nlinarith
  have hP : (Ts.filter fun t => ∃ a a', tgt t = some a ∧ prot t = some a' ∧
      (a' = a ∨ a' = iota G g s h a)).card ≤ (if prev then 4 * Ucard else 0) := by
    by_cases hp : prev = true
    swap
    · have : (Ts.filter fun t => ∃ a a', tgt t = some a ∧ prot t = some a' ∧
          (a' = a ∨ a' = iota G g s h a)) = ∅ := by
        rw [filter_eq_empty_iff]
        rintro t - ⟨a, a', -, ha', -⟩
        simp [hprotdef, hp] at ha'
      rw [this]; simp
    simp only [hp, if_true]
    set O := Ts.filter fun t => ∃ a a', tgt t = some a ∧ prot t = some a' ∧
      (a' = a ∨ a' = iota G g s h a) with hO
    set L := univ.filter fun ℓ => ∃ u, part u = none ∧ Priv G part lam u ℓ ∧ (g u ℓ = s ∨ g u ℓ = h)
      with hL
    have hLc : L.card ≤ 2 * (univ.filter fun u => part u = none).card := card_privL H hc s h
    have hmaps : ∀ t ∈ O, (tgt t).getD (zf t) ∈ L ∪ L.image (iota G g s h) := by
      intro t ht
      obtain ⟨htTs, a, a', ha, ha', hpath⟩ := mem_filter.1 ht
      rw [ha, Option.getD_some]
      have hae := htgt t htTs a ha
      by_cases hz : part (zf t) = none
      · obtain ⟨hpz, he⟩ := (tgtE_own ha).2.1 hz
        exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, zf t, hz, hpz, Or.inr he⟩)
      ·
        simp only [hprotdef, hp, if_true] at ha'
        have hm : part (mf t) = none := by
          by_contra hm
          exact hz ((protE_own ha').2.2 hm).2.1
        obtain ⟨hpm, he⟩ := (protE_own ha').2.1 hm
        have ha'L : a' ∈ L := mem_filter.2 ⟨mem_univ _, mf t, hm, hpm, Or.inl he⟩
        rcases hpath with e | e
        · rw [← e]; exact mem_union_left _ ha'L
        · apply mem_union_right
          rw [mem_image]
          exact ⟨a', ha'L, by rw [e, iota_inv hc hsh hae]⟩
    have hinjO : ∀ t1 ∈ O, ∀ t2 ∈ O, (tgt t1).getD (zf t1) = (tgt t2).getD (zf t2) → t1 = t2 := by
      intro t1 h1 t2 h2 he
      obtain ⟨h1T, a1, a1', ha1, ha1', hp1⟩ := mem_filter.1 h1
      obtain ⟨h2T, a2, a2', ha2, ha2', hp2⟩ := mem_filter.1 h2
      rw [ha1, ha2, Option.getD_some, Option.getD_some] at he
      subst he
      have t1T := hTsT h1T
      have t2T := hTsT h2T
      have hz : zf t1 = zf t2 := own_eq H (hadj t1 t1T) (hlamne t1 t1T) (hadj t2 t2T) (hlamne t2 t2T)
        (hown_t t1 _ ha1) (hown_t t2 _ ha2)
      have k1 : a1' = iota G g s h a1 := by
        rcases hp1 with e | e
        · exfalso; rw [e] at ha1'
          exact own_cross H (hadj t1 t1T) (hlamne t1 t1T) (hown_t t1 _ ha1) (hown_p t1 _ ha1')
        · exact e
      have k2 : a2' = iota G g s h a1 := by
        rcases hp2 with e | e
        · exfalso; rw [e] at ha2'
          exact own_cross H (hadj t2 t2T) (hlamne t2 t2T) (hown_t t2 _ ha2) (hown_p t2 _ ha2')
        · exact e
      have hm : mf t1 = mf t2 := own_eq H (hadj t1 t1T).symm (hlamne t1 t1T).symm (hadj t2 t2T).symm
        (hlamne t2 t2T).symm (hown_p t1 _ ha1') (by rw [k1, ← k2]; exact hown_p t2 _ ha2')
      exact hinj t1 t1T t2 t2T hz hm
    have := card_le_card_of_injOn (fun t => (tgt t).getD (zf t)) hmaps hinjO
    have h2 := card_union_le L (L.image (iota G g s h))
    have h3 := card_image_le (s := L) (f := iota G g s h)
    omega
  obtain ⟨F, hcolF, hparF, T', hT'Ts, hcard, hsucc⟩ := round hc part
    (fun a ha => end_lab H hc ha) hsh Ts tgt prot htgt hprot
    (12 * Δ) (if prev then 4 * Ucard else 0) (if prev then 2 else 1) hk hB hP
  refine ⟨sw g s h F, hcolF, hparF, T', hT'Ts.trans hTsT, ?_, ?_⟩
  · have e1 : 2 ^ (if prev then 2 else 1) = (if prev then 4 else 2) := by split_ifs <;> rfl
    rw [e1] at hcard
    have hh' : b * Tw.card ≤ a * Ts.card := hh
    refine hh'.trans (Nat.mul_le_mul_left a ?_)
    split_ifs at hcard ⊢ <;> omega
  · intro t ht
    have htTs := hT'Ts ht
    have hS := hsuit t htTs
    obtain ⟨hs1, hs2, hs3, hS4, hS5⟩ := hS
    obtain ⟨hF1, hF2⟩ := hsucc t ht
    refine ⟨?_, ?_, ?_, ?_⟩
    ·
      by_cases hz : part (zf t) = none
      · obtain ⟨a, ha⟩ := tgtE_some (s := s) hz hS4
        obtain ⟨hpa, hea⟩ := (tgtE_own ha).2.1 hz
        refine ⟨fun _ => ⟨a, hpa, ?_⟩, fun h' => absurd hz h'⟩
        have hFa := hF1 a ha
        have e1 : sw g s h F a (zf t) = s := by
          simp only [sw, if_pos hFa]
          rw [hc.1 a (zf t) hpa.1.symm, hea, Equiv.swap_apply_right]
        rw [hcolF.1 (zf t) a hpa.1]; exact e1
      · refine ⟨fun h' => absurd h' hz, fun _ => ?_⟩
        by_cases hcs : Cov G g s (zf t)
        · have ht' : tgt t = some (zf t) := by
            simp only [htgtdef, tgtE, if_neg hz, if_pos hcs]
          have hFz := hF1 _ ht'
          rw [sw_cov, if_pos hFz, Equiv.swap_apply_left]
          exact hS4.2 hz
        · exact sw_cov_both F hcs (hS4.2 hz)
    ·
      intro hp
      have hP0 := hprev hp t (hTsT htTs)
      by_cases hm : part (mf t) = none
      · obtain ⟨a, ha⟩ := protE_some (h := h) (z := zf t) hm hP0
        obtain ⟨hpa, hea⟩ := (protE_own ha).2.1 hm
        have hpr : prot t = some a := by simp only [hprotdef, hp, if_true]; exact ha
        have hFa := hF2 a hpr
        refine ⟨fun _ => ⟨a, hpa, ?_⟩, fun h' => absurd hm h'⟩
        have e1 : sw g s h F a (mf t) = s := by
          simp only [sw, if_neg hFa]
          rw [hc.1 a (mf t) hpa.1.symm, hea]
        rw [hcolF.1 (mf t) a hpa.1]; exact e1
      · refine ⟨fun h' => absurd h' hm, fun _ => ?_⟩
        by_cases hz : part (zf t) = none
        · by_cases hch : Cov G g h (mf t)
          · have hpr : prot t = some (mf t) := by
              simp only [hprotdef, hp, if_true]; exact protE_some' hm hz hch
            have hFm := hF2 _ hpr
            rw [sw_cov, if_neg hFm]; exact hP0.2 hm
          · exact sw_cov_both F (hP0.2 hm) hch
        · exact sw_cov_both F (hP0.2 hm) (hS5 hp hz hm)
    · intro x y he
      exact sw_edge_other F (hps t (hTsT htTs)) (Ne.symm hs3) he
    · intro v hv
      exact prep_other hc F (Ne.symm hssb) (fun e => hs2 e.symm) hv
end PrepRoundC
section MarkedC
variable {V : Type} [Fintype V] {G : SimpleGraph V} {part : V → Option (Fin 4)} {lam : V → Fin 4}
  {Δ : ℕ}
set_option maxHeartbeats 4000000 in
theorem toggle_markedC (C : ℕ) {a b' : ℕ} (H : SwHyp G part lam Δ) (hH : HelpHyp G part lam Δ a b')
    (hab1 : 4 * b' * Δ + 12 * a ≤ 3 * a * Δ) (hab2 : 2 * b' * Δ + 6 * a ≤ a * Δ)
    (hchain : ∀ T0 T1 T2 T3 : ℕ, b' * T0 ≤ a * (2 * T1 + 12 * Δ) → b' * T1 ≤ a * (4 * T2 + 13 * Δ) →
      b' * T2 ≤ a * (2 * T3 + 12 * Δ) → b' * T3 ≤ a * (13 * Δ) → C * Δ ≤ 2 * T0 + 2 * Δ + 102 → False)
    {g : V → V → Fin Δ} (hc : Col G g) {i j : Fin 4}
    (hij : i ≠ j) {b c : Fin Δ} (hbc : b ≠ c)
    (hmark : C * Δ < (darts G lam i j).card) (hE : 4 * G.edgeFinset.card ≤ Δ ^ 2)
    (hUc : 4 * (univ.filter fun u => part u = none).card ≤ Δ) :
    ∃ g', Col G g' ∧ ∀ c' l, cnt G g' c' (fun v => part v = some l) % 2 =
      (cnt G g c' (fun v => part v = some l) +
        if (c' = b ∨ c' = c) ∧ (l = i ∨ l = j) then 1 else 0) % 2 := by
  have hΔ := H.hΔ
  obtain ⟨g0, hc0, hpar0, hbal⟩ := balance part hc (G := G)
  have hsmall : ∀ p, covn G g0 p ≤ Δ / 2 + 51 := by
    intro p
    have h1 := covn_le_avg hc0 hbal p
    have h2 : Δ * covn G g0 p ≤ Δ * (Δ / 2 + 51) := by
      have : 2 * G.edgeFinset.card ≤ Δ * (Δ / 2) + Δ := by
        have := Nat.div_add_mod Δ 2
        have : Δ ^ 2 = Δ * Δ := by ring
        nlinarith [Nat.mod_lt Δ (show 0 < 2 by norm_num)]
      calc Δ * covn G g0 p ≤ 2 * G.edgeFinset.card + 50 * Δ := h1
        _ ≤ Δ * (Δ / 2) + Δ + 50 * Δ := by omega
        _ = Δ * (Δ / 2 + 51) := by ring
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  obtain ⟨d0, -⟩ : (darts G lam i j).Nonempty := by
    rw [← card_pos]; omega
  set Q := Σ _ : Fin Δ, ℕ
  set Tw : Finset Q := (univ.filter fun p : Fin Δ => p ≠ b ∧ p ≠ c).sigma
    (fun p => range (((dartsC G lam g0 i j) p).card / 2)) with hTw
  have hmemTw : ∀ t ∈ Tw, t.1 ≠ b ∧ t.1 ≠ c ∧ 2 * t.2 + 1 < ((dartsC G lam g0 i j) t.1).card := by
    intro t ht
    rw [hTw, mem_sigma, mem_filter, mem_range] at ht
    refine ⟨ht.1.2.1, ht.1.2.2, ?_⟩
    have := Nat.div_mul_le_self ((dartsC G lam g0 i j) t.1).card 2
    omega
  set e1 : Q → V × V := fun t => (dartN G lam g0 i j d0) t.1 (2 * t.2)
  set e2 : Q → V × V := fun t => (dartN G lam g0 i j d0) t.1 (2 * t.2 + 1)
  have he1 : ∀ t ∈ Tw, e1 t ∈ (dartsC G lam g0 i j) t.1 := fun t ht => dartN_mem (by have := hmemTw t ht; omega)
  have he2 : ∀ t ∈ Tw, e2 t ∈ (dartsC G lam g0 i j) t.1 := fun t ht => dartN_mem (hmemTw t ht).2.2
  have hD : ∀ {d : V × V} {p : Fin Δ}, d ∈ (dartsC G lam g0 i j) p → G.Adj d.1 d.2 ∧ lam d.1 = i ∧ lam d.2 = j ∧
      g0 d.1 d.2 = p := by
    intro d p hd
    simp only [dartsC, darts, mem_filter, mem_univ, true_and] at hd
    exact ⟨hd.1.1, hd.1.2.1, hd.1.2.2, hd.2⟩
  have hinj1 : ∀ t ∈ Tw, ∀ t' ∈ Tw, e1 t = e1 t' → t = t' := by
    intro t ht t' ht' he
    obtain ⟨hp, hn⟩ := dartN_inj (by have := hmemTw t ht; omega) (by have := hmemTw t' ht'; omega) he
    obtain ⟨p, n⟩ := t; obtain ⟨p', n'⟩ := t'
    simp only at hp hn; subst hp
    have : n = n' := by omega
    subst this; rfl
  have hinj2 : ∀ t ∈ Tw, ∀ t' ∈ Tw, e2 t = e2 t' → t = t' := by
    intro t ht t' ht' he
    obtain ⟨hp, hn⟩ := dartN_inj (hmemTw t ht).2.2 (hmemTw t' ht').2.2 he
    obtain ⟨p, n⟩ := t; obtain ⟨p', n'⟩ := t'
    simp only at hp hn; subst hp
    have : n = n' := by omega
    subst this; rfl
  have hne12 : ∀ t ∈ Tw, e1 t ≠ e2 t := by
    intro t ht he
    have := (dartN_inj (by have := hmemTw t ht; omega) (hmemTw t ht).2.2 he).2
    omega
  have hcardTw : C * Δ ≤ 2 * Tw.card + 2 * Δ + 102 := by
    have hsum : (darts G lam i j).card = ∑ p : Fin Δ, ((dartsC G lam g0 i j) p).card := by
      rw [card_eq_sum_card_fiberwise (f := fun d => g0 d.1 d.2) (t := univ) (fun _ _ => mem_univ _)]
      rfl
    have hTwc : Tw.card = ∑ p ∈ univ.filter (fun p : Fin Δ => p ≠ b ∧ p ≠ c), ((dartsC G lam g0 i j) p).card / 2 := by
      rw [hTw, card_sigma]; simp
    have hsplit : ∑ p : Fin Δ, ((dartsC G lam g0 i j) p).card ≤
        ∑ p ∈ univ.filter (fun p : Fin Δ => p ≠ b ∧ p ≠ c), (2 * (((dartsC G lam g0 i j) p).card / 2) + 1) +
          (((dartsC G lam g0 i j) b).card + ((dartsC G lam g0 i j) c).card) := by
      rw [← sum_filter_add_sum_filter_not univ (fun p : Fin Δ => p ≠ b ∧ p ≠ c)]
      apply add_le_add
      · apply sum_le_sum; intro p _; have := Nat.div_add_mod ((dartsC G lam g0 i j) p).card 2
        have := Nat.mod_lt ((dartsC G lam g0 i j) p).card (show 0 < 2 by norm_num); omega
      · have hsub : univ.filter (fun p : Fin Δ => ¬ (p ≠ b ∧ p ≠ c)) ⊆ {b, c} := by
          intro p hp
          simp only [mem_filter, mem_univ, true_and, not_and_or, not_not] at hp
          rcases hp with rfl | rfl <;> simp
        calc ∑ p ∈ univ.filter (fun p : Fin Δ => ¬ (p ≠ b ∧ p ≠ c)), ((dartsC G lam g0 i j) p).card
            ≤ ∑ p ∈ ({b, c} : Finset (Fin Δ)), ((dartsC G lam g0 i j) p).card := sum_le_sum_of_subset hsub
          _ = ((dartsC G lam g0 i j) b).card + ((dartsC G lam g0 i j) c).card := by rw [sum_pair hbc]
    have hb := (card_dartsC_le hc0 i j b (lam := lam)).trans (hsmall b)
    have hc' := (card_dartsC_le hc0 i j c (lam := lam)).trans (hsmall c)
    rw [sum_add_distrib, ← mul_sum, ← hTwc] at hsplit
    have h1 : ∑ p ∈ univ.filter (fun p : Fin Δ => p ≠ b ∧ p ≠ c), 1 ≤ Δ := by
      rw [sum_const, smul_eq_mul, mul_one]
      exact (card_filter_le _ _).trans (by simp)
    have : Δ / 2 ≤ Δ := Nat.div_le_self _ _
    omega
  set x1 : Q → V := fun t => (e1 t).1
  set y1 : Q → V := fun t => (e1 t).2
  set x2 : Q → V := fun t => (e2 t).1
  set y2 : Q → V := fun t => (e2 t).2
  have hU4 : (univ.filter fun u => part u = none).card ≤ Δ / 4 := by omega
  have hlne : ∀ t ∈ Tw, lam (x1 t) ≠ lam (y1 t) ∧ lam (x2 t) ≠ lam (y2 t) := by
    intro t ht
    obtain ⟨-, a1, b1, -⟩ := hD (he1 t ht)
    obtain ⟨-, a2, b2, -⟩ := hD (he2 t ht)
    exact ⟨by simp only [x1, y1]; rw [a1, b1]; exact hij, by simp only [x2, y2]; rw [a2, b2]; exact hij⟩
  have hcr1 : ∀ t ∈ Tw, ∀ t' ∈ Tw, lam (x1 t) ≠ lam (y1 t') := by
    intro t ht t' ht'
    obtain ⟨-, a1, -, -⟩ := hD (he1 t ht)
    obtain ⟨-, -, b1, -⟩ := hD (he1 t' ht')
    simp only [x1, y1]; rw [a1, b1]; exact hij
  have hcr2 : ∀ t ∈ Tw, ∀ t' ∈ Tw, lam (y1 t) ≠ lam (x1 t') := fun t ht t' ht' e =>
    hcr1 t' ht' t ht e.symm
  have hcr3 : ∀ t ∈ Tw, ∀ t' ∈ Tw, lam (x2 t) ≠ lam (y2 t') := by
    intro t ht t' ht'
    obtain ⟨-, a1, -, -⟩ := hD (he2 t ht)
    obtain ⟨-, -, b1, -⟩ := hD (he2 t' ht')
    simp only [x2, y2]; rw [a1, b1]; exact hij
  have hcr4 : ∀ t ∈ Tw, ∀ t' ∈ Tw, lam (y2 t) ≠ lam (x2 t') := fun t ht t' ht' e =>
    hcr3 t' ht' t ht e.symm
  obtain ⟨g1, hc1, hpar1, Tw1, hTw1, hcard1, hs1⟩ := prepRoundC H hH hab1 hab2 hc0 hbc Tw x1 y1 (fun t => t.1) false
    (fun t ht => (hD (he1 t ht)).1) (fun t ht => (hlne t ht).1) hcr1
    (fun t ht t' ht' h1 h2 => hinj1 t ht t' ht' (Prod.ext h1 h2))
    (fun t ht t' ht' h1 h2 => hinj1 t ht t' ht' (Prod.ext h2 h1))
    (fun t ht => (hmemTw t ht).1) (by simp) (Δ / 4) hU4
  obtain ⟨g2, hc2, hpar2, Tw2, hTw2, hcard2, hs2⟩ := prepRoundC H hH hab1 hab2 hc1 hbc Tw1 y1 x1 (fun t => t.1) true
    (fun t ht => (hD (he1 t (hTw1 ht))).1.symm) (fun t ht => (hlne t (hTw1 ht)).1.symm)
    (fun t ht t' ht' => hcr2 t (hTw1 ht) t' (hTw1 ht'))
    (fun t ht t' ht' h1 h2 => hinj1 t (hTw1 ht) t' (hTw1 ht') (Prod.ext h2 h1))
    (fun t ht t' ht' h1 h2 => hinj1 t (hTw1 ht) t' (hTw1 ht') (Prod.ext h1 h2))
    (fun t ht => (hmemTw t (hTw1 ht)).1) (fun _ t ht => (hs1 t ht).1) (Δ / 4) hU4
  obtain ⟨g3, hc3, hpar3, Tw3, hTw3, hcard3, hs3⟩ := prepRoundC H hH hab1 hab2 hc2 (Ne.symm hbc) Tw2 x2 y2
    (fun t => t.1) false
    (fun t ht => (hD (he2 t (hTw1 (hTw2 ht)))).1) (fun t ht => (hlne t (hTw1 (hTw2 ht))).2)
    (fun t ht t' ht' => hcr3 t (hTw1 (hTw2 ht)) t' (hTw1 (hTw2 ht')))
    (fun t ht t' ht' h1 h2 => hinj2 t (hTw1 (hTw2 ht)) t' (hTw1 (hTw2 ht')) (Prod.ext h1 h2))
    (fun t ht t' ht' h1 h2 => hinj2 t (hTw1 (hTw2 ht)) t' (hTw1 (hTw2 ht')) (Prod.ext h2 h1))
    (fun t ht => (hmemTw t (hTw1 (hTw2 ht))).2.1) (by simp) (Δ / 4) hU4
  obtain ⟨g4, hc4, hpar4, Tw4, hTw4, hcard4, hs4⟩ := prepRoundC H hH hab1 hab2 hc3 (Ne.symm hbc) Tw3 y2 x2
    (fun t => t.1) true
    (fun t ht => (hD (he2 t (hTw1 (hTw2 (hTw3 ht))))).1.symm)
    (fun t ht => (hlne t (hTw1 (hTw2 (hTw3 ht)))).2.symm)
    (fun t ht t' ht' => hcr4 t (hTw1 (hTw2 (hTw3 ht))) t' (hTw1 (hTw2 (hTw3 ht'))))
    (fun t ht t' ht' h1 h2 => hinj2 t (hTw1 (hTw2 (hTw3 ht))) t' (hTw1 (hTw2 (hTw3 ht'))) (Prod.ext h2 h1))
    (fun t ht t' ht' h1 h2 => hinj2 t (hTw1 (hTw2 (hTw3 ht))) t' (hTw1 (hTw2 (hTw3 ht'))) (Prod.ext h1 h2))
    (fun t ht => (hmemTw t (hTw1 (hTw2 (hTw3 ht)))).2.1) (fun _ t ht => (hs3 t ht).1) (Δ / 4) hU4
  obtain ⟨t, ht⟩ : Tw4.Nonempty := by
    rw [← card_pos]
    by_contra h0
    have h0' : Tw4.card = 0 := by omega
    simp only [if_true, Bool.false_eq_true, if_false] at hcard1 hcard2 hcard3 hcard4
    rw [h0'] at hcard4
    have hq : 4 * (Δ / 4) ≤ Δ := Nat.mul_div_le Δ 4
    exact hchain Tw.card Tw1.card Tw2.card Tw3.card
      (hcard1.trans (Nat.mul_le_mul_left a (by omega)))
      (hcard2.trans (Nat.mul_le_mul_left a (by omega)))
      (hcard3.trans (Nat.mul_le_mul_left a (by omega)))
      (hcard4.trans (Nat.mul_le_mul_left a (by omega))) hcardTw
  have ht3 := hTw4 ht
  have ht2 := hTw3 ht3
  have ht1 := hTw2 ht2
  have ht0 := hTw1 ht1
  obtain ⟨hD1a, hD1b, hD1c, hD1d⟩ := hD (he1 t ht0)
  obtain ⟨hD2a, hD2b, hD2c, hD2d⟩ := hD (he2 t ht0)
  have P1 : Prep G part lam g4 b (x1 t) :=
    (hs4 t ht).2.2.2 _ ((hs3 t ht3).2.2.2 _ ((hs2 t ht2).2.1 rfl))
  have P2 : Prep G part lam g4 b (y1 t) :=
    (hs4 t ht).2.2.2 _ ((hs3 t ht3).2.2.2 _ (hs2 t ht2).1)
  have P3 : Prep G part lam g4 c (x2 t) := (hs4 t ht).2.1 rfl
  have P4 : Prep G part lam g4 c (y2 t) := (hs4 t ht).1
  have E1 : g4 (x1 t) (y1 t) = t.1 :=
    (hs4 t ht).2.2.1 _ _ ((hs3 t ht3).2.2.1 _ _ ((hs2 t ht2).2.2.1 _ _ ((hs1 t ht1).2.2.1 _ _ hD1d)))
  have E2 : g4 (x2 t) (y2 t) = t.1 :=
    (hs4 t ht).2.2.1 _ _ ((hs3 t ht3).2.2.1 _ _ ((hs2 t ht2).2.2.1 _ _ ((hs1 t ht1).2.2.1 _ _ hD2d)))
  have hm := hmemTw t ht0
  obtain ⟨g5, hc5, hpar5⟩ := toggle_twin H hc4 hbc hm.1 hm.2.1 hij hD1a hD2a hD1b hD1c hD2b hD2c E1 E2
    (hne12 t ht0) P1 P2 P3 P4
  refine ⟨g5, hc5, fun c' l => ?_⟩
  rw [hpar5 c' l, Nat.add_mod, hpar4 c' l, hpar3 c' l, hpar2 c' l, hpar1 c' l, hpar0 c' l,
    ← Nat.add_mod]
end MarkedC
end
end OverfullExplicit.Leaves.RepairA
end
section
namespace OverfullExplicit.Leaves.RepairA
open Finset Classical
open OverfullExplicit.Leaves.B1.B1
open OverfullExplicit.Leaves.Repair
open OverfullExplicit.Leaves.Repair.RepairD
noncomputable section
class MarkC : Type where
  C : ℕ
  a : ℕ
  b : ℕ
  hC : 1 ≤ C
section GenC
variable [MarkC] {V : Type} [Fintype V] {G : SimpleGraph V} {part : V → Option (Fin 4)}
  {lam : V → Fin 4} {Δ : ℕ}
def MkC (G : SimpleGraph V) (lam : V → Fin 4) (Δ : ℕ) (i j : Fin 4) : Prop :=
  i ≠ j ∧ MarkC.C * Δ < (darts G lam i j).card
structure SwHypC (G : SimpleGraph V) (part : V → Option (Fin 4)) (lam : V → Fin 4) (Δ : ℕ) :
    Prop where
  sw : SwHyp G part lam Δ
  help : HelpHyp G part lam Δ MarkC.a MarkC.b
  hab1 : 4 * MarkC.b * Δ + 12 * MarkC.a ≤ 3 * MarkC.a * Δ
  hab2 : 2 * MarkC.b * Δ + 6 * MarkC.a ≤ MarkC.a * Δ
  chain : ∀ T0 T1 T2 T3 : ℕ, MarkC.b * T0 ≤ MarkC.a * (2 * T1 + 12 * Δ) →
    MarkC.b * T1 ≤ MarkC.a * (4 * T2 + 13 * Δ) → MarkC.b * T2 ≤ MarkC.a * (2 * T3 + 12 * Δ) →
    MarkC.b * T3 ≤ MarkC.a * (13 * Δ) → MarkC.C * Δ ≤ 2 * T0 + 2 * Δ + 102 → False
lemma tog_of_mkC (H : SwHypC G part lam Δ) (hE : 4 * G.edgeFinset.card ≤ Δ ^ 2)
    (hUc : 4 * (univ.filter fun u => part u = none).card ≤ Δ) {i j : Fin 4} (h : MkC G lam Δ i j) :
    Tog G part Δ i j := by
  intro b c hbc g hg
  obtain ⟨g', hg', hp⟩ := toggle_markedC MarkC.C H.sw H.help H.hab1 H.hab2 H.chain hg h.1 hbc h.2 hE hUc
  refine ⟨g', hg', fun c' l => ?_⟩
  rw [hp c' l]
  unfold ind
  by_cases hl1 : l = i
  · subst hl1
    have : l ≠ j := h.1
    split_ifs <;> simp_all
  · by_cases hl2 : l = j
    · subst hl2; split_ifs <;> simp_all
    · split_ifs <;> simp_all
lemma tog_eqvC (H : SwHypC G part lam Δ) (hE : 4 * G.edgeFinset.card ≤ Δ ^ 2)
    (hUc : 4 * (univ.filter fun u => part u = none).card ≤ Δ) {i j : Fin 4}
    (h : Relation.EqvGen (MkC G lam Δ) i j) : Tog G part Δ i j := by
  induction h with
  | rel a b hab => exact tog_of_mkC H hE hUc hab
  | refl a => exact tog_refl a
  | symm a b _ ih => exact tog_symm ih
  | trans a b c _ _ ih1 ih2 => exact tog_trans ih1 ih2
set_option maxHeartbeats 1000000 in
lemma fix_stepC (H : SwHypC G part lam Δ) (hE : 4 * G.edgeFinset.card ≤ Δ ^ 2)
    (hUc : 4 * (univ.filter fun u => part u = none).card ≤ Δ) (p : Fin 4 → ℕ) (c0 : Fin Δ) :
    ∀ n (g : V → V → Fin Δ), Col G g → MergedGood G part (MkC G lam Δ) p g →
      (badN G part (MkC G lam Δ) p c0 g).card = n →
      ∃ g', Col G g' ∧ MergedGood G part (MkC G lam Δ) p g' ∧
        (badN G part (MkC G lam Δ) p c0 g').card = 0 := by
  set R := MkC G lam Δ
  intro n
  induction n with
  | zero => intro g hg hm hn; exact ⟨g, hg, hm, hn⟩
  | succ n ih =>
    intro g hg hm hn
    obtain ⟨⟨c, i⟩, hci⟩ : (badN G part R p c0 g).Nonempty := by rw [← card_pos]; omega
    obtain ⟨hcc0, hri, hodd⟩ : c ≠ c0 ∧ RepairD.rep R i ≠ i ∧
        (cnt G g c (fun v => part v = some i) + p i) % 2 = 1 := (mem_filter.1 hci).2
    obtain ⟨g', hg', hp'⟩ := tog_eqvC H hE hUc (eqv_rep R i) c c0 hcc0 g hg
    have hrr : RepairD.rep R (RepairD.rep R i) = RepairD.rep R i :=
      (rep_eq_of_eqv R (eqv_rep R i)).symm
    have hterm : ∀ c' k, (cnt G g' c' (fun v => part v = some k) + p k) % 2 =
        ((cnt G g c' (fun v => part v = some k) + p k) +
          (if c' = c ∨ c' = c0 then ind k i + ind k (RepairD.rep R i) else 0)) % 2 := by
      intro c' k
      rw [Nat.add_mod, hp' c' k]
      split_ifs <;> omega
    apply ih g' hg'
    · intro c' r
      rw [sum_mod_congr _ _ _ _ (fun k _ => hterm c' k), Nat.add_mod, hm c' r, zero_add]
      split_ifs
      · rw [Nat.mod_mod, sum_ind_group]
      · simp
    ·
      have hδ : ∀ c' k, c' ≠ c0 → RepairD.rep R k ≠ k →
          (cnt G g' c' (fun v => part v = some k) + p k) % 2 =
            ((cnt G g c' (fun v => part v = some k) + p k) + (if c' = c ∧ k = i then 1 else 0)) % 2 := by
        intro c' k hc' hk
        rw [hterm c' k]
        have hk2 : k ≠ RepairD.rep R i := by intro e; apply hk; rw [e, hrr]
        by_cases e1 : c' = c
        · subst e1
          by_cases e2 : k = i
          · subst e2; simp [ind, hri.symm, Ne.symm hri]
          · simp [ind, e2, hk2]
        · simp [ind, e1, hc', hk2]
      have : badN G part R p c0 g' = (badN G part R p c0 g).erase (c, i) := by
        ext ⟨c', k⟩
        simp only [badN, mem_filter, mem_univ, true_and, mem_erase, ne_eq, Prod.mk.injEq]
        constructor
        · rintro ⟨h1, h2, h3⟩
          rw [hδ c' k h1 h2] at h3
          by_cases e : c' = c ∧ k = i
          · obtain ⟨rfl, rfl⟩ := e
            rw [if_pos ⟨rfl, rfl⟩] at h3; omega
          · rw [if_neg e] at h3; exact ⟨e, h1, h2, by omega⟩
        · rintro ⟨hne, h1, h2, h3⟩
          refine ⟨h1, h2, ?_⟩
          rw [hδ c' k h1 h2, if_neg hne]; omega
      rw [this, card_erase_of_mem hci, hn]; rfl
theorem fix_fineC (H : SwHypC G part lam Δ) (hE : 4 * G.edgeFinset.card ≤ Δ ^ 2)
    (hUc : 4 * (univ.filter fun u => part u = none).card ≤ Δ) (p : Fin 4 → ℕ)
    (h6 : ∀ i, (∑ v, if part v = some i then G.degree v else 0) % 2 = Δ * p i % 2)
    {g : V → V → Fin Δ} (hg : Col G g) (hm : MergedGood G part (MkC G lam Δ) p g) :
    ∃ g' : V → V → Fin Δ, Col G g' ∧ ∀ c i, (cnt G g' c (fun v => part v = some i) + p i) % 2 = 0 := by
  have hΔ := H.sw.hΔ
  set R := MkC G lam Δ
  set c0 : Fin Δ := ⟨0, by omega⟩
  obtain ⟨g', hg', hm', hb'⟩ := fix_stepC H hE hUc p c0 _ g hg hm rfl
  refine ⟨g', hg', ?_⟩
  have hgood : ∀ c i, c ≠ c0 → RepairD.rep R i ≠ i →
      (cnt G g' c (fun v => part v = some i) + p i) % 2 = 0 := by
    intro c i hc hi
    by_contra hne
    have hmem : (c, i) ∈ badN G part R p c0 g' := by
      simp only [badN, mem_filter, mem_univ, true_and]; exact ⟨hc, hi, by omega⟩
    rw [card_eq_zero] at hb'; rw [hb'] at hmem; simp at hmem
  have hcol : ∀ i, RepairD.rep R i ≠ i → (cnt G g' c0 (fun v => part v = some i) + p i) % 2 = 0 := by
    intro i hi
    have hsum := sum_cnt G hg' (fun v => part v = some i)
    have hs : (∑ c, (cnt G g' c (fun v => part v = some i) + p i)) % 2 = 0 := by
      rw [sum_add_distrib, hsum, Nat.add_mod, h6 i]
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      rw [← Nat.add_mod]; omega
    rw [← sum_erase_add _ _ (mem_univ c0), Nat.add_mod] at hs
    have hrest : (∑ c ∈ univ.erase c0, (cnt G g' c (fun v => part v = some i) + p i)) % 2 = 0 := by
      rw [Finset.sum_nat_mod]
      rw [sum_congr rfl (fun c hc => hgood c i (ne_of_mem_erase hc) hi)]
      simp
    rw [hrest, zero_add, Nat.mod_mod] at hs
    exact hs
  intro c i
  by_cases hi : RepairD.rep R i = i
  ·
    have h0 := hm' c i
    have hmem : i ∈ univ.filter (fun k => RepairD.rep R k = i) := mem_filter.2 ⟨mem_univ _, hi⟩
    have hsplit := sum_erase_add (univ.filter (fun k => RepairD.rep R k = i))
      (fun k => cnt G g' c (fun v => part v = some k) + p k) hmem
    rw [← hsplit, Nat.add_mod] at h0
    have hrest : (∑ k ∈ (univ.filter (fun k => RepairD.rep R k = i)).erase i,
        (cnt G g' c (fun v => part v = some k) + p k)) % 2 = 0 := by
      rw [Finset.sum_nat_mod]
      have : ∀ k ∈ (univ.filter (fun k => RepairD.rep R k = i)).erase i,
          (cnt G g' c (fun v => part v = some k) + p k) % 2 = 0 := by
        intro k hk
        have hk1 := ne_of_mem_erase hk
        have hk2 := (mem_filter.1 (mem_of_mem_erase hk)).2
        have hkr : RepairD.rep R k ≠ k := by rw [hk2]; exact Ne.symm hk1
        by_cases hc : c = c0
        · rw [hc]; exact hcol k hkr
        · exact hgood c k hc hkr
      rw [sum_congr rfl this]; simp
    rw [hrest, zero_add, Nat.mod_mod] at h0
    exact h0
  · by_cases hc : c = c0
    · rw [hc]; exact hcol i hi
    · exact hgood c i hc hi
end GenC
end
end OverfullExplicit.Leaves.RepairA
end
section
namespace OverfullExplicit.Leaves.RepairA.MrgC
open Finset Classical
open OverfullExplicit.Leaves.B1.B1
open OverfullExplicit.Leaves.Repair
open OverfullExplicit.Leaves.Repair.RepairD (cnt Good Near CutOdd CutEven deg_eq_ncard
  card_filter_eq_ncard ncard_cov cov_of_deg sum_cnt)
open OverfullExplicit.Leaves.RepairA
noncomputable section
variable [MarkC]
section Defs
variable {V : Type} [Fintype V] (G : SimpleGraph V) (part : V → Option (Fin 4)) (lam : V → Fin 4)
  (Δ : ℕ)
def grp (v : V) : Fin 4 := RepairD.rep (MkC G lam Δ) (lam v)
def crossN (v : V) : Finset V := univ.filter fun y => G.Adj v y ∧ grp G lam Δ y ≠ grp G lam Δ v
def Qs : Finset V := univ.filter fun v => Δ < 2 ^ 36 * (crossN G lam Δ v).card
abbrev LfT (f : V → V → Fin Δ) : Type :=
  {x : V × Fin Δ // x.1 ∈ Qs G lam Δ ∧ part x.1 ≠ none ∧ ¬ Cov G f x.2 x.1}
abbrev VS (f : V → V → Fin Δ) : Type := V ⊕ LfT G part lam Δ f
def JS (f : V → V → Fin Δ) : SimpleGraph (VS G part lam Δ f) where
  Adj a b := match a, b with
    | Sum.inl x, Sum.inl y => G.Adj x y
    | Sum.inl x, Sum.inr l => l.1.1 = x
    | Sum.inr l, Sum.inl x => l.1.1 = x
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    intro a b h
    rcases a with x | e <;> rcases b with y | e' <;> first | exact h.symm | exact h⟩
  loopless := ⟨by
    intro a h
    rcases a with x | e
    · exact h.ne rfl
    · exact h⟩
def Kept (x y : V) : Prop := x ∈ Qs G lam Δ ∨ y ∈ Qs G lam Δ ∨ grp G lam Δ x ≠ grp G lam Δ y
def JP (f : V → V → Fin Δ) : SimpleGraph (VS G part lam Δ f) where
  Adj a b := match a, b with
    | Sum.inl x, Sum.inl y => G.Adj x y ∧ Kept G lam Δ x y
    | Sum.inl x, Sum.inr l => l.1.1 = x
    | Sum.inr l, Sum.inl x => l.1.1 = x
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    intro a b h
    rcases a with x | e <;> rcases b with y | e' <;>
      first | exact ⟨h.1.symm, by unfold Kept at h ⊢; tauto⟩ | exact h⟩
  loopless := ⟨by
    intro a h
    rcases a with x | e
    · exact h.1.ne rfl
    · exact h⟩
def partP (f : V → V → Fin Δ) : VS G part lam Δ f → Option (Fin 4)
  | Sum.inl v => if v ∈ Qs G lam Δ then none else some (grp G lam Δ v)
  | Sum.inr l => some (grp G lam Δ l.1.1)
def Chg (v : V) : Prop := (part v = none ↔ v ∉ Qs G lam Δ)
def pP (p : Fin 4 → ℕ) (r : Fin 4) : ℕ :=
  (∑ i ∈ univ.filter (fun i => RepairD.rep (MkC G lam Δ) i = r), p i) +
    (univ.filter fun v => Chg G part lam Δ v ∧ grp G lam Δ v = r).card
end Defs
section Basic
variable {V : Type} [Fintype V] {G : SimpleGraph V} {part : V → Option (Fin 4)} {lam : V → Fin 4}
  {Δ : ℕ} {f : V → V → Fin Δ}
lemma js_rr {l l' : LfT G part lam Δ f} : ¬ (JS G part lam Δ f).Adj (Sum.inr l) (Sum.inr l') := id
lemma jp_le : JP G part lam Δ f ≤ JS G part lam Δ f := by
  intro a b h
  rcases a with x | e <;> rcases b with y | e'
  · exact h.1
  · exact h
  · exact h
  · exact h
lemma lf_Q (l : LfT G part lam Δ f) : l.1.1 ∈ Qs G lam Δ := l.2.1
lemma lf_lab (l : LfT G part lam Δ f) : part l.1.1 ≠ none := l.2.2.1
lemma kept_Q {x y : V} (hx : x ∈ Qs G lam Δ) : Kept G lam Δ x y := Or.inl hx
lemma js_nbr_inl (v : V) : {b | (JS G part lam Δ f).Adj (Sum.inl v) b} =
    Sum.inl '' {y | G.Adj v y} ∪ Sum.inr '' {l : LfT G part lam Δ f | l.1.1 = v} := by
  ext b
  rcases b with y | l
  · simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_image, Sum.inl.injEq, exists_eq_right,
      reduceCtorEq, and_false, exists_false, or_false]
    exact Iff.rfl
  · simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_image, reduceCtorEq, and_false,
      exists_false, Sum.inr.injEq, exists_eq_right, false_or]
    exact Iff.rfl
lemma ncard_leaves (hf : Col G f) {v : V} (hv : v ∈ Qs G lam Δ) (hlab : part v ≠ none) :
    {l : LfT G part lam Δ f | l.1.1 = v}.ncard + G.degree v = Δ := by
  have h1 : {l : LfT G part lam Δ f | l.1.1 = v}.ncard =
      (univ.filter fun c : Fin Δ => ¬ Cov G f c v).card := by
    rw [← card_filter_eq_ncard]
    apply card_bij (fun l _ => l.1.2)
    · intro l hl
      simp only [mem_filter, mem_univ, true_and] at hl ⊢
      have := l.2.2.2; rw [hl] at this; exact this
    · intro l hl l' hl' he
      simp only [mem_filter, mem_univ, true_and] at hl hl'
      exact Subtype.ext (Prod.ext (hl.trans hl'.symm) he)
    · intro c hc
      simp only [mem_filter, mem_univ, true_and] at hc
      exact ⟨⟨(v, c), hv, hlab, hc⟩, by simp, rfl⟩
  rw [h1]
  have h2 := ncard_cov G hf v
  rw [← card_filter_eq_ncard] at h2
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin Δ))) (fun c => Cov G f c v)
  rw [card_univ, Fintype.card_fin] at this
  omega
lemma ncard_leaves_U {v : V} (hv : part v = none) :
    {l : LfT G part lam Δ f | l.1.1 = v}.ncard = 0 := by
  rw [Set.ncard_eq_zero]
  ext l
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  exact lf_lab l (h ▸ hv)
lemma deg_js_inl (v : V) : (JS G part lam Δ f).degree (Sum.inl v) =
    G.degree v + {l : LfT G part lam Δ f | l.1.1 = v}.ncard := by
  rw [deg_eq_ncard, js_nbr_inl, Set.ncard_union_eq, Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective, deg_eq_ncard]
  · rw [Set.disjoint_left]; rintro _ ⟨y, -, rfl⟩ ⟨l, -, h⟩; exact absurd h (by simp)
lemma deg_js_inr (l : LfT G part lam Δ f) : (JS G part lam Δ f).degree (Sum.inr l) = 1 := by
  rw [deg_eq_ncard]
  have : {b | (JS G part lam Δ f).Adj (Sum.inr l) b} = {Sum.inl l.1.1} := by
    ext b
    rcases b with y | l'
    · simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, Sum.inl.injEq]
      exact ⟨fun h => (show l.1.1 = y from h).symm, fun h => (show l.1.1 = y from h.symm)⟩
    · simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, reduceCtorEq, iff_false]
      exact js_rr
  rw [this, Set.ncard_singleton]
lemma jp_adj_Q {q : V} (hq : q ∈ Qs G lam Δ) (b : VS G part lam Δ f) :
    (JP G part lam Δ f).Adj (Sum.inl q) b ↔ (JS G part lam Δ f).Adj (Sum.inl q) b := by
  rcases b with y | l
  · exact ⟨fun h => h.1, fun h => ⟨h, kept_Q hq⟩⟩
  · exact Iff.rfl
lemma deg_jp_Q {q : V} (hq : q ∈ Qs G lam Δ) :
    (JP G part lam Δ f).degree (Sum.inl q) = (JS G part lam Δ f).degree (Sum.inl q) := by
  rw [deg_eq_ncard, deg_eq_ncard]
  congr 1; ext b; exact jp_adj_Q hq b
lemma deg_jp_inr (l : LfT G part lam Δ f) : (JP G part lam Δ f).degree (Sum.inr l) = 1 := by
  rw [← deg_js_inr l, deg_eq_ncard, deg_eq_ncard]
  congr 1; ext b
  rcases b with y | l'
  · exact Iff.rfl
  · exact Iff.rfl
end Basic
section QBound
variable {V : Type} [Fintype V] {G : SimpleGraph V} {part : V → Option (Fin 4)} {lam : V → Fin 4}
  {Δ : ℕ}
lemma cross_darts :
    (univ.filter fun d : V × V => G.Adj d.1 d.2 ∧ grp G lam Δ d.2 ≠ grp G lam Δ d.1).card ≤
      12 * (MarkC.C * Δ) := by
  set Dc := univ.filter fun d : V × V => G.Adj d.1 d.2 ∧ grp G lam Δ d.2 ≠ grp G lam Δ d.1
  rw [card_eq_sum_card_fiberwise (f := fun d : V × V => (lam d.1, lam d.2)) (t := univ)
    (fun _ _ => mem_univ _)]
  have hfib : ∀ τ : Fin 4 × Fin 4, (Dc.filter fun d => (lam d.1, lam d.2) = τ).card ≤
      if τ.1 = τ.2 then 0 else MarkC.C * Δ := by
    rintro ⟨i, j⟩
    by_cases hr : RepairD.rep (MkC G lam Δ) i = RepairD.rep (MkC G lam Δ) j
    · have : (Dc.filter fun d => (lam d.1, lam d.2) = (i, j)) = ∅ := by
        rw [filter_eq_empty_iff]
        intro d hd he
        simp only [Dc, mem_filter, mem_univ, true_and] at hd
        simp only [Prod.mk.injEq] at he
        apply hd.2
        simp only [grp, he.1, he.2, hr]
      rw [this]; simp
    · have hij : i ≠ j := fun h => hr (by rw [h])
      have hmk : ¬ MkC G lam Δ i j := fun h => hr (RepairD.rep_eq_of_eqv _ (Relation.EqvGen.rel _ _ h))
      simp only [hij, if_false]
      have hle : (Dc.filter fun d => (lam d.1, lam d.2) = (i, j)) ⊆ darts G lam i j := by
        intro d hd
        simp only [Dc, mem_filter, mem_univ, true_and, Prod.mk.injEq] at hd
        simp only [darts, mem_filter, mem_univ, true_and]
        exact ⟨hd.1.1, hd.2.1, hd.2.2⟩
      refine (card_le_card hle).trans ?_
      by_contra hlt
      exact hmk ⟨hij, by omega⟩
  calc ∑ τ : Fin 4 × Fin 4, (Dc.filter fun d => (lam d.1, lam d.2) = τ).card
      ≤ ∑ τ : Fin 4 × Fin 4, (if τ.1 = τ.2 then 0 else MarkC.C * Δ) := sum_le_sum (fun τ _ => hfib τ)
    _ = 12 * (MarkC.C * Δ) := by
      rw [← sum_filter_add_sum_filter_not univ (fun τ : Fin 4 × Fin 4 => τ.1 = τ.2)]
      rw [sum_congr rfl (fun τ hτ => if_pos (mem_filter.1 hτ).2),
        sum_congr rfl (fun τ hτ => if_neg (mem_filter.1 hτ).2)]
      simp only [sum_const_zero, sum_const, smul_eq_mul, zero_add]
      congr 1
lemma sum_crossN :
    ∑ v, (crossN G lam Δ v).card =
      (univ.filter fun d : V × V => G.Adj d.1 d.2 ∧ grp G lam Δ d.2 ≠ grp G lam Δ d.1).card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro v _
  apply card_bij (fun y _ => (v, y))
  · intro y hy
    simp only [crossN, mem_filter, mem_univ, true_and] at hy ⊢
    exact ⟨hy, trivial⟩
  · intro y _ y' _ h; exact (Prod.mk.inj h).2
  · intro d hd
    simp only [mem_filter, mem_univ, true_and] at hd
    refine ⟨d.2, ?_, ?_⟩
    · simp only [crossN, mem_filter, mem_univ, true_and]; rw [← hd.2]; exact hd.1
    · exact Prod.ext hd.2.symm rfl
lemma card_Qs (hΔ : 0 < Δ) : (Qs G lam Δ).card ≤ 12 * MarkC.C * 2 ^ 36 := by
  have h1 : (Qs G lam Δ).card * Δ ≤ ∑ v ∈ Qs G lam Δ, 2 ^ 36 * (crossN G lam Δ v).card := by
    rw [card_eq_sum_ones, sum_mul, one_mul]
    apply sum_le_sum
    intro v hv
    exact (mem_filter.1 hv).2.le
  have h2 : ∑ v ∈ Qs G lam Δ, 2 ^ 36 * (crossN G lam Δ v).card ≤ 2 ^ 36 * (12 * (MarkC.C * Δ)) := by
    rw [← mul_sum]
    apply Nat.mul_le_mul_left
    calc ∑ v ∈ Qs G lam Δ, (crossN G lam Δ v).card ≤ ∑ v, (crossN G lam Δ v).card :=
          sum_le_sum_of_subset (subset_univ _)
      _ ≤ _ := by rw [sum_crossN]; exact cross_darts
  have : (Qs G lam Δ).card * Δ ≤ (12 * MarkC.C * 2 ^ 36) * Δ := by
    have := h1.trans h2
    calc (Qs G lam Δ).card * Δ ≤ 2 ^ 36 * (12 * (MarkC.C * Δ)) := this
      _ = (12 * MarkC.C * 2 ^ 36) * Δ := by ring
  exact Nat.le_of_mul_le_mul_right this hΔ
end QBound
section Restr
variable {X : Type} [Fintype X] {Δ : ℕ}
lemma restr_par {K K' : SimpleGraph X} (hle : K' ≤ K) {h : X → X → Fin Δ} (hc : Col K h)
    (q : X → Prop) (hq : ∀ a b, K.Adj a b → ¬ K'.Adj a b → (q a ↔ q b)) (c : Fin Δ) :
    cnt K' h c q % 2 = cnt K h c q % 2 := by
  have hcov' : ∀ a, Cov K' h c a → Cov K h c a := fun a ⟨b, hb, hbc⟩ => ⟨b, hle hb, hbc⟩
  set S := univ.filter fun a => q a ∧ Cov K h c a
  set S' := univ.filter fun a => q a ∧ Cov K' h c a
  have hsub : S' ⊆ S := by
    intro a ha; simp only [S, S', mem_filter, mem_univ, true_and] at ha ⊢
    exact ⟨ha.1, hcov' a ha.2⟩
  let pt : X → X := fun a => if hh : Cov K h c a then hh.choose else a
  have hpt : ∀ a, Cov K h c a → K.Adj a (pt a) ∧ h a (pt a) = c := by
    intro a ha; simp only [pt, dif_pos ha]; exact ha.choose_spec
  have hD : Even (S \ S').card := by
    apply RepairD.even_of_invol (S \ S') pt
    · intro a ha
      simp only [S, S', mem_sdiff, mem_filter, mem_univ, true_and, not_and] at ha ⊢
      obtain ⟨⟨hqa, hca⟩, hna⟩ := ha
      obtain ⟨hadj, hcol⟩ := hpt a hca
      have hnK' : ¬ K'.Adj a (pt a) := fun h' => hna hqa ⟨pt a, h', hcol⟩
      have hqb := (hq a (pt a) hadj hnK').1 hqa
      refine ⟨⟨hqb, ⟨a, hadj.symm, by rw [hc.1 _ _ hadj.symm]; exact hcol⟩⟩, fun _ ⟨b, hb, hbc⟩ => ?_⟩
      have := hc.2 (pt a) b a (hle hb) hadj.symm (by rw [hbc, hc.1 _ _ hadj.symm, hcol])
      rw [this] at hb
      exact hnK' hb.symm
    · intro a ha
      simp only [S, S', mem_sdiff, mem_filter, mem_univ, true_and] at ha
      obtain ⟨hadj, hcol⟩ := hpt a ha.1.2
      have hcb : Cov K h c (pt a) := ⟨a, hadj.symm, by rw [hc.1 _ _ hadj.symm]; exact hcol⟩
      obtain ⟨hadj2, hcol2⟩ := hpt (pt a) hcb
      exact hc.2 (pt a) _ a hadj2 hadj.symm (by rw [hcol2, hc.1 _ _ hadj.symm, hcol])
    · intro a ha h'
      simp only [S, S', mem_sdiff, mem_filter, mem_univ, true_and] at ha
      have := (hpt a ha.1.2).1
      rw [h'] at this
      exact this.ne rfl
  have e1 : cnt K h c q = S.card := by
    unfold cnt; rw [← card_filter_eq_ncard]; congr 1; ext a; simp [S]
  have e2 : cnt K' h c q = S'.card := by
    unfold cnt; rw [← card_filter_eq_ncard]; congr 1; ext a; simp [S']
  rw [e1, e2, ← card_sdiff_add_card_eq_card hsub]
  obtain ⟨k, hk⟩ := hD
  omega
end Restr
section Cong
variable {V : Type} [Fintype V] {G : SimpleGraph V} {part : V → Option (Fin 4)} {lam : V → Fin 4}
  {Δ : ℕ} {f : V → V → Fin Δ}
def rst (h : VS G part lam Δ f → VS G part lam Δ f → Fin Δ) : V → V → Fin Δ :=
  fun x y => h (Sum.inl x) (Sum.inl y)
lemma rst_col {h : VS G part lam Δ f → VS G part lam Δ f → Fin Δ} (hh : Col (JS G part lam Δ f) h) :
    Col G (rst h) :=
  ⟨fun v w hvw => hh.1 (Sum.inl v) (Sum.inl w) hvw,
    fun v w w' h1 h2 he => Sum.inl.inj (hh.2 (Sum.inl v) (Sum.inl w) (Sum.inl w') h1 h2 he)⟩
lemma js_cov_inl_nQ {h : VS G part lam Δ f → VS G part lam Δ f → Fin Δ} {v : V}
    (hv : v ∉ Qs G lam Δ) (c : Fin Δ) :
    Cov (JS G part lam Δ f) h c (Sum.inl v) ↔ Cov G (rst h) c v := by
  constructor
  · rintro ⟨b, hb, hbc⟩
    rcases b with y | l
    · exact ⟨y, hb, hbc⟩
    · exfalso; have : l.1.1 = v := hb; exact hv (this ▸ lf_Q l)
  · rintro ⟨y, hy, hc⟩; exact ⟨Sum.inl y, hy, hc⟩
lemma lam_of_part (hlam : ∀ v l, part v = some l → lam v = l) {v : V} {i : Fin 4}
    (h : part v = some i) : grp G lam Δ v = RepairD.rep (MkC G lam Δ) i := by
  simp only [grp, hlam v i h]
lemma leafcount (hf : Col G f) {h : VS G part lam Δ f → VS G part lam Δ f → Fin Δ}
    (hh : Col (JS G part lam Δ f) h) {q : V} (hq : q ∈ Qs G lam Δ) (hlab : part q ≠ none)
    (c : Fin Δ) :
    (univ.filter fun l : LfT G part lam Δ f => l.1.1 = q ∧ h (Sum.inl q) (Sum.inr l) = c).card =
      if Cov G (rst h) c q then 0 else 1 := by
  have hdeg : (JS G part lam Δ f).degree (Sum.inl q) = Δ := by
    rw [deg_js_inl, add_comm]; exact ncard_leaves hf hq hlab
  obtain ⟨b, hb, hbc⟩ := cov_of_deg (JS G part lam Δ f) hh hdeg c
  have huniq : ∀ b', (JS G part lam Δ f).Adj (Sum.inl q) b' → h (Sum.inl q) b' = c → b' = b :=
    fun b' hb' he => hh.2 _ _ _ hb' hb (he.trans hbc.symm)
  rcases b with y | l0
  · have hcov : Cov G (rst h) c q := ⟨y, hb, hbc⟩
    rw [if_pos hcov, card_eq_zero, filter_eq_empty_iff]
    rintro l - ⟨hl, hlc⟩
    have := huniq (Sum.inr l) (show l.1.1 = q from hl) hlc
    exact absurd this (by simp)
  · have hcov : ¬ Cov G (rst h) c q := by
      rintro ⟨y, hy, hyc⟩
      have := huniq (Sum.inl y) hy hyc
      exact absurd this (by simp)
    rw [if_neg hcov, card_eq_one]
    refine ⟨l0, ?_⟩
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨hl, hlc⟩
      exact Sum.inr.inj (huniq (Sum.inr l) (show l.1.1 = q from hl) hlc)
    · rintro rfl; exact ⟨hb, hbc⟩
lemma cong (hf : Col G f) (hlam : ∀ v l, part v = some l → lam v = l)
    (hU : ∀ u, part u = none → G.degree u = Δ)
    {h : VS G part lam Δ f → VS G part lam Δ f → Fin Δ} (hh : Col (JS G part lam Δ f) h)
    (c : Fin Δ) (r : Fin 4) :
    cnt (JS G part lam Δ f) h c (fun a => partP G part lam Δ f a = some r) % 2 =
      ((∑ i ∈ univ.filter (fun i => RepairD.rep (MkC G lam Δ) i = r),
          cnt G (rst h) c (fun v => part v = some i)) +
        (univ.filter fun v => Chg G part lam Δ v ∧ grp G lam Δ v = r).card) % 2 := by
  have hg := rst_col hh
  have hL : cnt (JS G part lam Δ f) h c (fun a => partP G part lam Δ f a = some r) =
      ∑ v, ((if v ∉ Qs G lam Δ ∧ grp G lam Δ v = r ∧ Cov G (rst h) c v then 1 else 0) +
        (if grp G lam Δ v = r then
          (univ.filter fun l : LfT G part lam Δ f => l.1.1 = v ∧ h (Sum.inl v) (Sum.inr l) = c).card
          else 0)) := by
    rw [RepairD.cnt_eq_sum, Fintype.sum_sum_type, sum_add_distrib]
    congr 1
    · apply sum_congr rfl; intro v _
      by_cases hv : v ∈ Qs G lam Δ
      · simp [partP, hv]
      · simp only [partP, if_neg hv, Option.some.injEq]
        rw [js_cov_inl_nQ hv]
        by_cases h1 : grp G lam Δ v = r <;> by_cases h2 : Cov G (rst h) c v <;> simp [h1, h2, hv]
    · rw [← sum_fiberwise_of_maps_to (g := fun l : LfT G part lam Δ f => l.1.1) (t := univ)
        (fun _ _ => mem_univ _)]
      apply sum_congr rfl; intro v _
      have hcov : ∀ l : LfT G part lam Δ f, l.1.1 = v →
          (Cov (JS G part lam Δ f) h c (Sum.inr l) ↔ h (Sum.inl v) (Sum.inr l) = c) := by
        intro l hl
        constructor
        · rintro ⟨b, hb, hbc⟩
          rcases b with y | l'
          · have hy : l.1.1 = y := hb
            have hvy : y = v := hy.symm.trans hl
            subst hvy
            rw [← hbc]
            exact hh.1 _ _ (show (JS G part lam Δ f).Adj (Sum.inl y) (Sum.inr l) from hy)
          · exact absurd hb id
        · intro he
          refine ⟨Sum.inl v, show l.1.1 = v from hl, ?_⟩
          rw [hh.1 _ _ (show (JS G part lam Δ f).Adj (Sum.inr l) (Sum.inl v) from hl)]; exact he
      by_cases h1 : grp G lam Δ v = r
      · rw [if_pos h1, card_filter, sum_filter]
        apply sum_congr rfl; intro l _
        by_cases hl : l.1.1 = v
        · rw [if_pos hl]
          simp only [partP, hl, h1, true_and]
          by_cases h2 : h (Sum.inl v) (Sum.inr l) = c
          · rw [if_pos ((hcov l hl).2 h2), if_pos h2]
          · rw [if_neg (fun h' => h2 ((hcov l hl).1 h')), if_neg h2]
        · rw [if_neg hl, if_neg (fun h' => hl h'.1)]
      · rw [if_neg h1]
        apply sum_eq_zero; intro l hl
        simp only [mem_filter, mem_univ, true_and] at hl
        simp only [partP, hl, Option.some.injEq, h1, false_and, if_false]
  have hR : (∑ i ∈ univ.filter (fun i => RepairD.rep (MkC G lam Δ) i = r),
        cnt G (rst h) c (fun v => part v = some i)) +
      (univ.filter fun v => Chg G part lam Δ v ∧ grp G lam Δ v = r).card =
      ∑ v, ((if part v ≠ none ∧ grp G lam Δ v = r ∧ Cov G (rst h) c v then 1 else 0) +
        (if Chg G part lam Δ v ∧ grp G lam Δ v = r then 1 else 0)) := by
    rw [sum_add_distrib, card_filter]
    congr 1
    simp only [RepairD.cnt_eq_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro v _
    cases hpv : part v with
    | none => simp
    | some k =>
      have hk := lam_of_part (G := G) (Δ := Δ) hlam hpv
      rw [hk]
      by_cases hc : Cov G (rst h) c v
      · simp only [hc, and_true, Option.some.injEq]
        rw [Finset.sum_ite_eq]
        simp
      · simp [hc]
  rw [hL, hR, Finset.sum_nat_mod]
  conv_rhs => rw [Finset.sum_nat_mod]
  congr 1
  apply sum_congr rfl
  intro v _
  have hzero : (v ∉ Qs G lam Δ ∨ part v = none) →
      (univ.filter fun l : LfT G part lam Δ f => l.1.1 = v ∧ h (Sum.inl v) (Sum.inr l) = c).card = 0 := by
    intro hv
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro l - ⟨hl, -⟩
    rcases hv with hv | hv
    · exact hv (hl ▸ lf_Q l)
    · exact lf_lab l (hl ▸ hv)
  by_cases hgv : grp G lam Δ v = r
  · by_cases hQ : v ∈ Qs G lam Δ
    · by_cases hp : part v = none
      · rw [hzero (Or.inr hp)]
        simp [hgv, hQ, hp, Chg]
      · rw [leafcount hf hh hQ hp c]
        by_cases hc : Cov G (rst h) c v <;> simp [hgv, hQ, hp, hc, Chg]
    · rw [hzero (Or.inl hQ)]
      by_cases hp : part v = none
      · have hc : Cov G (rst h) c v := cov_of_deg G hg (hU v hp) c
        simp [hgv, hQ, hp, hc, Chg]
      · by_cases hc : Cov G (rst h) c v <;> simp [hgv, hQ, hp, hc, Chg]
  · simp [hgv]
end Cong
section Hyps
variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {part : V → Option (Fin 4)} {lam : V → Fin 4} {Δ : ℕ} {f : V → V → Fin Δ}
def fS (f : V → V → Fin Δ) : VS G part lam Δ f → VS G part lam Δ f → Fin Δ
  | Sum.inl x, Sum.inl y => f x y
  | Sum.inl _, Sum.inr l => l.1.2
  | Sum.inr l, _ => l.1.2
lemma fS_col (hf : Col G f) : Col (JS G part lam Δ f) (fS f) := by
  constructor
  · intro a b hab
    rcases a with x | l <;> rcases b with y | l'
    · exact hf.1 x y hab
    · rfl
    · rfl
    · exact absurd hab id
  · intro a b b' hb hb' he
    rcases a with x | l
    · rcases b with y | l1 <;> rcases b' with y' | l2
      · exact congrArg Sum.inl (hf.2 x y y' hb hb' he)
      · exfalso
        have h2 : l2.1.1 = x := hb'
        have : ¬ Cov G f l2.1.2 x := h2 ▸ l2.2.2.2
        exact this ⟨y, hb, he⟩
      · exfalso
        have h1 : l1.1.1 = x := hb
        have : ¬ Cov G f l1.1.2 x := h1 ▸ l1.2.2.2
        exact this ⟨y', hb', he.symm⟩
      · have h1 : l1.1.1 = x := hb
        have h2 : l2.1.1 = x := hb'
        exact congrArg Sum.inr (Subtype.ext (Prod.ext (h1.trans h2.symm) he))
    · rcases b with y | l1 <;> rcases b' with y' | l2
      · have h1 : l.1.1 = y := hb
        have h2 : l.1.1 = y' := hb'
        rw [← h1, ← h2]
      all_goals exact absurd ‹_› id
lemma col_restr {X : Type} {K K' : SimpleGraph X} (hle : K' ≤ K) {h : X → X → Fin Δ} (hc : Col K h) :
    Col K' h := ⟨fun a b hab => hc.1 a b (hle hab), fun a b b' h1 h2 he => hc.2 a b b' (hle h1) (hle h2) he⟩
lemma dropped_closed (r : Fin 4) : ∀ a b, (JS G part lam Δ f).Adj a b → ¬ (JP G part lam Δ f).Adj a b →
    (partP G part lam Δ f a = some r ↔ partP G part lam Δ f b = some r) := by
  intro a b hab hnab
  rcases a with x | l <;> rcases b with y | l'
  · have hk : ¬ Kept G lam Δ x y := fun hk => hnab ⟨hab, hk⟩
    simp only [Kept, not_or, not_not] at hk
    simp only [partP, if_neg hk.1, if_neg hk.2.1, hk.2.2]
  · exact absurd hab hnab
  · exact absurd hab hnab
  · exact absurd hab id
lemma deg_js_Q (hf : Col G f) (hU : ∀ u, part u = none → G.degree u = Δ) {q : V}
    (hq : q ∈ Qs G lam Δ) : (JS G part lam Δ f).degree (Sum.inl q) = Δ := by
  rw [deg_js_inl]
  by_cases hp : part q = none
  · rw [ncard_leaves_U hp, hU q hp]; rfl
  · rw [add_comm]; exact ncard_leaves hf hq hp
lemma cong_JP (hf : Col G f) (hlam : ∀ v l, part v = some l → lam v = l)
    (hU : ∀ u, part u = none → G.degree u = Δ)
    {h : VS G part lam Δ f → VS G part lam Δ f → Fin Δ} (hh : Col (JS G part lam Δ f) h)
    (c : Fin Δ) (r : Fin 4) :
    cnt (JP G part lam Δ f) h c (fun a => partP G part lam Δ f a = some r) % 2 =
      ((∑ i ∈ univ.filter (fun i => RepairD.rep (MkC G lam Δ) i = r),
          cnt G (rst h) c (fun v => part v = some i)) +
        (univ.filter fun v => Chg G part lam Δ v ∧ grp G lam Δ v = r).card) % 2 := by
  rw [restr_par jp_le hh _ (dropped_closed r) c]
  exact cong hf hlam hU hh c r
lemma sum_good_mod {p : Fin 4 → ℕ} {g : V → V → Fin Δ} {c : Fin Δ}
    (hgood : ∀ i, (cnt G g c (fun v => part v = some i) + p i) % 2 = 0) (r : Fin 4) :
    ((∑ i ∈ univ.filter (fun i => RepairD.rep (MkC G lam Δ) i = r),
        cnt G g c (fun v => part v = some i)) +
      ∑ i ∈ univ.filter (fun i => RepairD.rep (MkC G lam Δ) i = r), p i) % 2 = 0 := by
  rw [← sum_add_distrib, Finset.sum_nat_mod]
  rw [sum_congr rfl (fun i _ => hgood i)]
  simp
lemma near_JP (hf : Col G f) (hlam : ∀ v l, part v = some l → lam v = l)
    (hU : ∀ u, part u = none → G.degree u = Δ) {p : Fin 4 → ℕ}
    (hbad : {c | ¬ Good G part p f c}.ncard ≤ 2) :
    Col (JP G part lam Δ f) (fS f) ∧
      {c | ¬ Good (JP G part lam Δ f) (partP G part lam Δ f) (pP G part lam Δ p) (fS f) c}.ncard ≤ 2 := by
  have hcS := fS_col hf (part := part) (lam := lam)
  refine ⟨col_restr jp_le hcS, le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) hbad⟩
  intro c hc
  simp only [Set.mem_setOf_eq] at hc ⊢
  intro hgood
  apply hc
  refine ⟨fun a ha => ?_, fun r => ?_⟩
  · rcases a with q | l
    · have hq : q ∈ Qs G lam Δ := by
        by_contra hq; simp [partP, hq] at ha
      apply cov_of_deg _ (col_restr jp_le hcS)
      rw [deg_jp_Q hq, deg_js_Q hf hU hq]
    · simp [partP] at ha
  · have h1 := cong_JP hf hlam hU hcS c r
    have h2 := sum_good_mod (lam := lam) (Δ := Δ) hgood.2 r
    show (cnt (JP G part lam Δ f) (fS f) c (fun a => partP G part lam Δ f a = some r) +
      pP G part lam Δ p r) % 2 = 0
    rw [Nat.add_mod, h1, pP]
    have e : rst (G := G) (part := part) (lam := lam) (fS f) = f := rfl
    rw [e]
    omega
lemma hyp6_JP (hf : Col G f) (hlam : ∀ v l, part v = some l → lam v = l)
    (hU : ∀ u, part u = none → G.degree u = Δ) {p : Fin 4 → ℕ}
    (h6 : ∀ i, (∑ v, if part v = some i then G.degree v else 0) % 2 = Δ * p i % 2) (r : Fin 4) :
    (∑ a, if partP G part lam Δ f a = some r then (JP G part lam Δ f).degree a else 0) % 2 =
      Δ * pP G part lam Δ p r % 2 := by
  have hcS := fS_col hf (part := part) (lam := lam)
  have hcP := col_restr jp_le hcS
  have hs := sum_cnt (JP G part lam Δ f) hcP (fun a => partP G part lam Δ f a = some r)
  rw [← hs, Finset.sum_nat_mod]
  rw [sum_congr rfl (fun c _ => cong_JP hf hlam hU hcS c r)]
  rw [← Finset.sum_nat_mod, sum_add_distrib, sum_comm]
  have e : rst (G := G) (part := part) (lam := lam) (fS f) = f := rfl
  rw [e]
  simp only [sum_cnt G hf, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Nat.add_mod, Finset.sum_nat_mod, sum_congr rfl (fun i _ => h6 i), ← Finset.sum_nat_mod,
    ← mul_sum, ← Nat.add_mod, ← mul_add, pP]
end Hyps
section Hyps2
variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {part : V → Option (Fin 4)} {lam : V → Fin 4} {Δ : ℕ} {f : V → V → Fin Δ}
lemma hyp1_JP : ∀ a b, (JP G part lam Δ f).Adj a b → partP G part lam Δ f a = none ∨
    partP G part lam Δ f b = none ∨ partP G part lam Δ f a ≠ partP G part lam Δ f b := by
  intro a b hab
  rcases a with x | l <;> rcases b with y | l'
  · by_cases hx : x ∈ Qs G lam Δ
    · left; simp [partP, hx]
    · by_cases hy : y ∈ Qs G lam Δ
      · right; left; simp [partP, hy]
      · right; right
        have hk := hab.2
        simp only [Kept, hx, hy, false_or] at hk
        simp only [partP, if_neg hx, if_neg hy, ne_eq, Option.some.injEq]
        exact hk
  · left
    have h : l'.1.1 = x := hab
    simp [partP, ← h, lf_Q l']
  · right; left
    have h : l.1.1 = y := hab
    simp [partP, ← h, lf_Q l]
  · exact absurd hab id
lemma partP_none {a : VS G part lam Δ f} (h : partP G part lam Δ f a = none) :
    ∃ q, q ∈ Qs G lam Δ ∧ a = Sum.inl q := by
  rcases a with q | l
  · by_cases hq : q ∈ Qs G lam Δ
    · exact ⟨q, hq, rfl⟩
    · simp [partP, hq] at h
  · simp [partP] at h
lemma hyp2_JP (hf : Col G f) (hU : ∀ u, part u = none → G.degree u = Δ) :
    ∀ a, partP G part lam Δ f a = none → (JP G part lam Δ f).degree a = Δ := by
  intro a ha
  obtain ⟨q, hq, rfl⟩ := partP_none ha
  rw [deg_jp_Q hq, deg_js_Q hf hU hq]
lemma hyp3_JP (hΔ : 48 * MarkC.C * 2 ^ 70 ≤ Δ) :
    ({a | partP G part lam Δ f a = none}.ncard : ℝ) ≤ 1 / 2 ^ 35 * Δ := by
  have hC1 : 1 ≤ MarkC.C := MarkC.hC
  have hset : {a | partP G part lam Δ f a = none} = Sum.inl '' (Qs G lam Δ : Set V) := by
    ext a
    rcases a with q | l
    · by_cases hq : q ∈ Qs G lam Δ <;> simp [partP, hq]
    · simp [partP]
  rw [hset, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_coe_finset]
  have hQ := card_Qs (G := G) (lam := lam) (Δ := Δ) (by omega)
  have h1 : 2 ^ 35 * (Qs G lam Δ).card ≤ Δ := by
    calc 2 ^ 35 * (Qs G lam Δ).card ≤ 2 ^ 35 * (12 * MarkC.C * 2 ^ 36) := Nat.mul_le_mul_left _ hQ
      _ ≤ Δ := by norm_num at hΔ ⊢; omega
  have h2 : (2 : ℝ) ^ 35 * (Qs G lam Δ).card ≤ Δ := by exact_mod_cast h1
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  linarith
lemma jp_nbr_nQ {v : V} (hv : v ∉ Qs G lam Δ) :
    {b | (JP G part lam Δ f).Adj (Sum.inl v) b} ⊆
      Sum.inl '' ((Qs G lam Δ : Set V) ∪ (crossN G lam Δ v : Set V)) := by
  intro b hb
  rcases b with y | l
  · have hb' := hb.2
    refine ⟨y, ?_, rfl⟩
    simp only [Kept, hv, false_or] at hb'
    rcases hb' with hy | hy
    · left; exact hy
    · right
      simp only [crossN, coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
      exact ⟨hb.1, Ne.symm hy⟩
  · exfalso; have h : l.1.1 = v := hb; exact hv (h ▸ lf_Q l)
lemma deg_jp_nQ_le {v : V} (hv : v ∉ Qs G lam Δ) :
    (JP G part lam Δ f).degree (Sum.inl v) ≤ (Qs G lam Δ).card + (crossN G lam Δ v).card := by
  rw [deg_eq_ncard]
  refine (Set.ncard_le_ncard (jp_nbr_nQ hv) (Set.toFinite _)).trans ?_
  rw [Set.ncard_image_of_injective _ Sum.inl_injective]
  refine (Set.ncard_union_le _ _).trans ?_
  rw [Set.ncard_coe_finset, Set.ncard_coe_finset]
lemma hyp4_JP (hΔ : 48 * MarkC.C * 2 ^ 70 ≤ Δ) :
    ∀ a, partP G part lam Δ f a ≠ none → ((JP G part lam Δ f).degree a : ℝ) ≤ 1 / 2 ^ 35 * Δ := by
  have hC1 : 1 ≤ MarkC.C := MarkC.hC
  intro a ha
  have hkey : 2 ^ 35 * (JP G part lam Δ f).degree a ≤ Δ := by
    rcases a with v | l
    · have hv : v ∉ Qs G lam Δ := by
        intro hv; apply ha; simp [partP, hv]
      have h1 := deg_jp_nQ_le (part := part) (f := f) hv
      have h2 : ¬ Δ < 2 ^ 36 * (crossN G lam Δ v).card := by
        intro h; exact hv (mem_filter.2 ⟨mem_univ _, h⟩)
      have hQ := card_Qs (G := G) (lam := lam) (Δ := Δ) (by omega)
      have : 2 ^ 36 * (JP G part lam Δ f).degree (Sum.inl v) ≤ 2 ^ 36 * (12 * MarkC.C * 2 ^ 36) + Δ := by
        calc 2 ^ 36 * (JP G part lam Δ f).degree (Sum.inl v)
            ≤ 2 ^ 36 * ((Qs G lam Δ).card + (crossN G lam Δ v).card) := Nat.mul_le_mul_left _ h1
          _ = 2 ^ 36 * (Qs G lam Δ).card + 2 ^ 36 * (crossN G lam Δ v).card := by ring
          _ ≤ 2 ^ 36 * (12 * MarkC.C * 2 ^ 36) + Δ := by
            have := Nat.mul_le_mul_left (2 ^ 36) hQ
            omega
      norm_num at this hΔ ⊢
      omega
    · rw [deg_jp_inr]; norm_num at hΔ ⊢; omega
  have h2 : (2 : ℝ) ^ 35 * ((JP G part lam Δ f).degree a : ℝ) ≤ Δ := by exact_mod_cast hkey
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  linarith
lemma card_LfT : Fintype.card (LfT G part lam Δ f) ≤ (Qs G lam Δ).card * Δ := by
  have : Fintype.card (LfT G part lam Δ f) ≤ Fintype.card {x : V × Fin Δ // x.1 ∈ Qs G lam Δ} := by
    apply Fintype.card_le_of_injective (fun l => (⟨l.1, l.2.1⟩ : {x : V × Fin Δ // x.1 ∈ Qs G lam Δ}))
    intro a b h
    have := congrArg Subtype.val h
    exact Subtype.ext this
  refine this.trans (le_of_eq ?_)
  rw [Fintype.card_subtype]
  rw [show (univ.filter fun x : V × Fin Δ => x.1 ∈ Qs G lam Δ) = Qs G lam Δ ×ˢ univ by
    ext x; simp]
  rw [card_product, card_univ, Fintype.card_fin]
lemma deg_jp_nQ_le' {v : V} (hv : v ∉ Qs G lam Δ) :
    (JP G part lam Δ f).degree (Sum.inl v) ≤
      (univ.filter fun y => y ∈ Qs G lam Δ ∧ G.Adj v y).card + (crossN G lam Δ v).card := by
  rw [deg_eq_ncard]
  have hsub : {b | (JP G part lam Δ f).Adj (Sum.inl v) b} ⊆
      Sum.inl '' (((univ.filter fun y => y ∈ Qs G lam Δ ∧ G.Adj v y) : Finset V) ∪
        (crossN G lam Δ v : Set V)) := by
    intro b hb
    rcases b with y | l
    · have hb' := hb.2
      refine ⟨y, ?_, rfl⟩
      simp only [Kept, hv, false_or] at hb'
      rcases hb' with hy | hy
      · left; simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]; exact ⟨hy, hb.1⟩
      · right
        simp only [crossN, coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
        exact ⟨hb.1, Ne.symm hy⟩
    · exfalso; have h : l.1.1 = v := hb; exact hv (h ▸ lf_Q l)
  refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
  rw [Set.ncard_image_of_injective _ Sum.inl_injective]
  refine (Set.ncard_union_le _ _).trans ?_
  rw [Set.ncard_coe_finset, Set.ncard_coe_finset]
lemma hyp5_JP (hΔ : 48 * MarkC.C * 2 ^ 70 ≤ Δ) (hdeg : ∀ v, G.degree v ≤ Δ) (hf : Col G f)
    (hU : ∀ u, part u = none → G.degree u = Δ) :
    ((JP G part lam Δ f).edgeFinset.card : ℝ) ≤ 1 / 2 ^ 35 * Δ ^ 2 := by
  have hC1 : 1 ≤ MarkC.C := MarkC.hC
  have hQ := card_Qs (G := G) (lam := lam) (Δ := Δ) (by omega)
  set Qn : V → ℕ := fun v => (univ.filter fun y => y ∈ Qs G lam Δ ∧ G.Adj v y).card with hQn
  have hdv : ∀ v, (JP G part lam Δ f).degree (Sum.inl v) ≤
      (crossN G lam Δ v).card + Qn v + (if v ∈ Qs G lam Δ then Δ else 0) := by
    intro v
    by_cases hv : v ∈ Qs G lam Δ
    · rw [if_pos hv, deg_jp_Q hv, deg_js_Q hf hU hv]; omega
    · rw [if_neg hv]
      have := deg_jp_nQ_le' (part := part) (f := f) hv
      simp only [hQn]; omega
  have hsumQn : ∑ v, Qn v ≤ (Qs G lam Δ).card * Δ := by
    have : ∑ v, Qn v = ∑ y ∈ Qs G lam Δ, G.degree y := by
      simp only [hQn, card_filter]
      rw [sum_comm]
      rw [← sum_filter_add_sum_filter_not univ (fun y => y ∈ Qs G lam Δ)]
      have h0 : ∑ y ∈ univ.filter (fun y => y ∉ Qs G lam Δ),
          ∑ v, (if y ∈ Qs G lam Δ ∧ G.Adj v y then 1 else 0) = 0 := by
        apply sum_eq_zero; intro y hy
        simp only [mem_filter, mem_univ, true_and] at hy
        simp [hy]
      rw [h0, add_zero]
      have hfilt : univ.filter (fun y => y ∈ Qs G lam Δ) = Qs G lam Δ := by ext; simp
      rw [hfilt]
      apply sum_congr rfl; intro y hy
      simp only [hy, true_and]
      rw [← card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext v; simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
    rw [this]
    calc ∑ y ∈ Qs G lam Δ, G.degree y ≤ ∑ _y ∈ Qs G lam Δ, Δ := sum_le_sum (fun y _ => hdeg y)
      _ = (Qs G lam Δ).card * Δ := by rw [sum_const, smul_eq_mul]
  have hsum : 2 * (JP G part lam Δ f).edgeFinset.card ≤ 12 * (MarkC.C * Δ) + 3 * ((Qs G lam Δ).card * Δ) := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges, Fintype.sum_sum_type]
    have h1 : ∑ v, (JP G part lam Δ f).degree (Sum.inl v) ≤
        ∑ v, ((crossN G lam Δ v).card + Qn v + (if v ∈ Qs G lam Δ then Δ else 0)) :=
      sum_le_sum (fun v _ => hdv v)
    rw [sum_add_distrib, sum_add_distrib, sum_crossN] at h1
    have h2 : ∑ v, (if v ∈ Qs G lam Δ then Δ else 0) = (Qs G lam Δ).card * Δ := by
      rw [← sum_filter, sum_const, smul_eq_mul]
      congr 2; ext; simp
    have h3 : ∑ l : LfT G part lam Δ f, (JP G part lam Δ f).degree (Sum.inr l) ≤
        (Qs G lam Δ).card * Δ := by
      rw [sum_congr rfl (fun l _ => deg_jp_inr l), sum_const, card_univ, smul_eq_mul, mul_one]
      exact card_LfT
    have h4 := cross_darts (G := G) (lam := lam) (Δ := Δ)
    omega
  have hkey : 2 ^ 35 * (JP G part lam Δ f).edgeFinset.card ≤ Δ ^ 2 := by
    have h5 : 2 * (2 ^ 35 * (JP G part lam Δ f).edgeFinset.card) ≤
        2 ^ 35 * (12 * (MarkC.C * Δ) + 3 * ((12 * MarkC.C * 2 ^ 36) * Δ)) := by
      have := Nat.mul_le_mul_left (2 ^ 35) hsum
      have h6 : 3 * ((Qs G lam Δ).card * Δ) ≤ 3 * ((12 * MarkC.C * 2 ^ 36) * Δ) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hQ)
      calc 2 * (2 ^ 35 * (JP G part lam Δ f).edgeFinset.card)
          = 2 ^ 35 * (2 * (JP G part lam Δ f).edgeFinset.card) := by ring
        _ ≤ 2 ^ 35 * (12 * (MarkC.C * Δ) + 3 * ((Qs G lam Δ).card * Δ)) := this
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    have h7 : 2 ^ 35 * (12 * (MarkC.C * Δ) + 3 * ((12 * MarkC.C * 2 ^ 36) * Δ)) ≤ 2 * Δ ^ 2 := by
      have : 2 ^ 35 * (12 * (MarkC.C * Δ) + 3 * ((12 * MarkC.C * 2 ^ 36) * Δ)) =
          (3 * 2 ^ 37 * MarkC.C + 9 * 2 ^ 73 * MarkC.C) * Δ := by ring
      rw [this, sq]
      have : 3 * 2 ^ 37 * MarkC.C + 9 * 2 ^ 73 * MarkC.C ≤ 2 * Δ := by norm_num at hΔ ⊢; omega
      nlinarith
    omega
  have h2 : (2 : ℝ) ^ 35 * ((JP G part lam Δ f).edgeFinset.card : ℝ) ≤ (Δ : ℝ) ^ 2 := by
    exact_mod_cast hkey
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  linarith
end Hyps2
section CutGen
variable {X : Type} [Fintype X] (K : SimpleGraph X)
def ec (S : Finset X) : ℕ := ∑ v ∈ S, {w | K.Adj v w ∧ (v ∈ S ↔ w ∉ S)}.ncard
def dS (S : Finset X) (a : X) : ℕ := {w | K.Adj a w ∧ (a ∈ S ↔ w ∉ S)}.ncard
def drt (S : Finset X) : Finset (X × X) := univ.filter fun q => q.1 ∈ S ∧ K.Adj q.1 q.2 ∧ q.2 ∉ S
variable {K}
lemma ec_eq (S : Finset X) : ec K S = (drt K S).card := by
  unfold ec drt
  rw [RepairD.sum_ncard_eq, ← card_filter_eq_ncard]
  congr 1
  ext q
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, h3.1 h1⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, ⟨fun _ => h3, fun _ => h1⟩⟩
lemma deg_split2 (S : Finset X) (a : X) :
    (univ.filter fun w => K.Adj a w ∧ w ∈ S).card + (univ.filter fun w => K.Adj a w ∧ w ∉ S).card =
      K.degree a := by
  rw [← card_union_of_disjoint, ← SimpleGraph.card_neighborFinset_eq_degree]
  · congr 1; ext w; simp only [mem_union, mem_filter, mem_univ, true_and,
      SimpleGraph.mem_neighborFinset]
    tauto
  · rw [Finset.disjoint_left]; intro w h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2; exact h2.2 h1.2
lemma card_drt_tgt (S : Finset X) (a : X) :
    ((drt K S).filter fun q => q.2 = a).card = if a ∈ S then 0 else
      (univ.filter fun w => K.Adj a w ∧ w ∈ S).card := by
  split_ifs with ha
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro q hq he
    simp only [drt, mem_filter, mem_univ, true_and] at hq
    exact hq.2.2 (he ▸ ha)
  · apply card_bij (fun q _ => q.1)
    · intro q hq
      simp only [drt, mem_filter, mem_univ, true_and] at hq ⊢
      exact ⟨by rw [← hq.2]; exact hq.1.2.1.symm, hq.1.1⟩
    · intro q hq q' hq' he
      simp only [drt, mem_filter, mem_univ, true_and] at hq hq'
      exact Prod.ext he (hq.2.trans hq'.2.symm)
    · intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw
      exact ⟨(w, a), by simp only [drt, mem_filter, mem_univ, true_and]; exact ⟨⟨hw.2, hw.1.symm, ha⟩, trivial⟩, rfl⟩
lemma card_drt_src (S : Finset X) (a : X) :
    ((drt K S).filter fun q => q.1 = a).card = if a ∈ S then
      (univ.filter fun w => K.Adj a w ∧ w ∉ S).card else 0 := by
  split_ifs with ha
  · apply card_bij (fun q _ => q.2)
    · intro q hq
      simp only [drt, mem_filter, mem_univ, true_and] at hq ⊢
      exact ⟨by rw [← hq.2]; exact hq.1.2.1, hq.1.2.2⟩
    · intro q hq q' hq' he
      simp only [drt, mem_filter, mem_univ, true_and] at hq hq'
      exact Prod.ext (hq.2.trans hq'.2.symm) he
    · intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw
      exact ⟨(a, w), by simp only [drt, mem_filter, mem_univ, true_and]; exact ⟨⟨ha, hw.1, hw.2⟩, trivial⟩, rfl⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro q hq he
    simp only [drt, mem_filter, mem_univ, true_and] at hq
    exact ha (he ▸ hq.1)
lemma ec_toggle (S : Finset X) (a : X) :
    ec K (if a ∈ S then S.erase a else insert a S) + 2 * dS K S a = ec K S + K.degree a := by
  rw [ec_eq, ec_eq]
  have hd := deg_split2 (K := K) S a
  by_cases ha : a ∈ S
  · rw [if_pos ha]
    have hdS : dS K S a = (univ.filter fun w => K.Adj a w ∧ w ∉ S).card := by
      unfold dS; rw [← card_filter_eq_ncard]; congr 1; ext w; simp [ha]
    have e1 := card_filter_add_card_filter_not (s := drt K S) (fun q => q.1 = a)
    have e2 := card_filter_add_card_filter_not (s := drt K (S.erase a)) (fun q => q.2 = a)
    have e3 : (drt K S).filter (fun q => ¬ q.1 = a) = (drt K (S.erase a)).filter (fun q => ¬ q.2 = a) := by
      ext q
      simp only [drt, mem_filter, mem_univ, true_and, mem_erase]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        exact ⟨⟨⟨h4, h1⟩, h2, fun h => h3 h.2⟩, fun h => h3 (h ▸ ha)⟩
      · rintro ⟨⟨⟨h1, h1'⟩, h2, h3⟩, h4⟩
        exact ⟨⟨h1', h2, fun h => h3 ⟨h4, h⟩⟩, h1⟩
    have e4 := card_drt_src (K := K) S a
    rw [if_pos ha] at e4
    have e5 := card_drt_tgt (K := K) (S.erase a) a
    rw [if_neg (by simp)] at e5
    have e6 : (univ.filter fun w => K.Adj a w ∧ w ∈ S.erase a).card =
        (univ.filter fun w => K.Adj a w ∧ w ∈ S).card := by
      congr 1; ext w; simp only [mem_filter, mem_univ, true_and, mem_erase]
      constructor
      · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, (K.ne_of_adj h1).symm, h2⟩
    rw [e3] at e1
    omega
  · rw [if_neg ha]
    have hdS : dS K S a = (univ.filter fun w => K.Adj a w ∧ w ∈ S).card := by
      unfold dS; rw [← card_filter_eq_ncard]; congr 1; ext w; simp [ha]
    have e1 := card_filter_add_card_filter_not (s := drt K S) (fun q => q.2 = a)
    have e2 := card_filter_add_card_filter_not (s := drt K (insert a S)) (fun q => q.1 = a)
    have e3 : (drt K S).filter (fun q => ¬ q.2 = a) = (drt K (insert a S)).filter (fun q => ¬ q.1 = a) := by
      ext q
      simp only [drt, mem_filter, mem_univ, true_and, mem_insert, not_or]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        exact ⟨⟨Or.inr h1, h2, h4, h3⟩, fun h => ha (h ▸ h1)⟩
      · rintro ⟨⟨h1, h2, h3, h3'⟩, h4⟩
        exact ⟨⟨h1.resolve_left h4, h2, h3'⟩, h3⟩
    have e4 := card_drt_tgt (K := K) S a
    rw [if_neg ha] at e4
    have e5 := card_drt_src (K := K) (insert a S) a
    rw [if_pos (mem_insert_self _ _)] at e5
    have e6 : (univ.filter fun w => K.Adj a w ∧ w ∉ insert a S).card =
        (univ.filter fun w => K.Adj a w ∧ w ∉ S).card := by
      congr 1; ext w; simp only [mem_filter, mem_univ, true_and, mem_insert, not_or]
      constructor
      · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, (K.ne_of_adj h1).symm, h2⟩
    rw [e3] at e1
    omega
lemma ec_toggle' (S T : Finset X) (a : X) (hT : ∀ b, b ∈ T ↔ (b ∈ S ↔ b ≠ a)) :
    ec K T + 2 * dS K S a = ec K S + K.degree a := by
  have : T = (if a ∈ S then S.erase a else insert a S) := by
    ext b
    rw [hT b]
    split_ifs with ha
    · simp only [mem_erase]
      by_cases hb : b = a
      · subst hb; simp [ha]
      · simp [hb]
    · simp only [mem_insert]
      by_cases hb : b = a
      · subst hb; simp [ha]
      · simp [hb]
  rw [this]; exact ec_toggle S a
lemma dS_le_deg (S : Finset X) (a : X) : dS K S a ≤ K.degree a := by
  unfold dS; rw [deg_eq_ncard]
  exact Set.ncard_le_ncard (fun w hw => hw.1) (Set.toFinite _)
end CutGen
section CutT
variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {part : V → Option (Fin 4)} {lam : V → Fin 4} {Δ : ℕ} {f : V → V → Fin Δ}
def Ql (G : SimpleGraph V) (part : V → Option (Fin 4)) (lam : V → Fin 4) (Δ : ℕ) (v : V) : Prop :=
  v ∈ Qs G lam Δ ∧ part v ≠ none
def Sof (f : V → V → Fin Δ) (S' : Finset (VS G part lam Δ f)) (I' : Finset (Fin 4)) : Finset V :=
  univ.filter fun v => if Ql G part lam Δ v then grp G lam Δ v ∈ I' else (Sum.inl v : VS G part lam Δ f) ∈ S'
def Iof (G : SimpleGraph V) (lam : V → Fin 4) (Δ : ℕ) (I' : Finset (Fin 4)) : Finset (Fin 4) :=
  univ.filter fun i => RepairD.rep (MkC G lam Δ) i ∈ I'
def Mof (f : V → V → Fin Δ) (S' : Finset (VS G part lam Δ f)) (I' : Finset (Fin 4)) : Finset V :=
  univ.filter fun q => Ql G part lam Δ q ∧ ¬ (((Sum.inl q : VS G part lam Δ f) ∈ S') ↔ grp G lam Δ q ∈ I')
def S2of (f : V → V → Fin Δ) (S' : Finset (VS G part lam Δ f)) (I' : Finset (Fin 4)) :
    Finset (VS G part lam Δ f) :=
  univ.filter fun a => match a with
    | Sum.inl v => v ∈ Sof f S' I'
    | Sum.inr l => grp G lam Δ l.1.1 ∈ I'
variable (hlam : ∀ v l, part v = some l → lam v = l)
  {S' : Finset (VS G part lam Δ f)} {I' : Finset (Fin 4)}
  (hcp : ∀ a r, partP G part lam Δ f a = some r → (a ∈ S' ↔ r ∈ I'))
include hlam hcp
lemma mem_S_nQ {v : V} (hv : v ∉ Qs G lam Δ) : v ∈ Sof f S' I' ↔ grp G lam Δ v ∈ I' := by
  have hnq : ¬ Ql G part lam Δ v := fun h => hv h.1
  simp only [Sof, mem_filter, mem_univ, true_and, if_neg hnq]
  exact hcp (Sum.inl v) _ (by simp [partP, hv])
lemma mem_S_Ql {v : V} (hv : Ql G part lam Δ v) : v ∈ Sof f S' I' ↔ grp G lam Δ v ∈ I' := by
  simp only [Sof, mem_filter, mem_univ, true_and, if_pos hv]
lemma compat_S : ∀ v i, part v = some i → (v ∈ Sof f S' I' ↔ i ∈ Iof G lam Δ I') := by
  intro v i hv
  have hg : grp G lam Δ v = RepairD.rep (MkC G lam Δ) i := lam_of_part hlam hv
  simp only [Iof, mem_filter, mem_univ, true_and, ← hg]
  by_cases hQ : v ∈ Qs G lam Δ
  · exact mem_S_Ql hlam hcp ⟨hQ, by rw [hv]; simp⟩
  · exact mem_S_nQ hlam hcp hQ
lemma kept_of_cross {x y : V} (hxy : G.Adj x y) (hx : x ∈ Sof f S' I') (hy : y ∉ Sof f S' I') :
    Kept G lam Δ x y := by
  by_contra hk
  simp only [Kept, not_or, not_not] at hk
  apply hy
  rw [mem_S_nQ hlam hcp hk.2.1, ← hk.2.2, ← mem_S_nQ hlam hcp hk.1]
  exact hx
lemma mem_S2_inl (v : V) : (Sum.inl v : VS G part lam Δ f) ∈ S2of f S' I' ↔ v ∈ Sof f S' I' := by
  simp [S2of]
lemma mem_S2_inr (l : LfT G part lam Δ f) :
    (Sum.inr l : VS G part lam Δ f) ∈ S2of f S' I' ↔ grp G lam Δ l.1.1 ∈ I' := by
  simp [S2of]
lemma ec_S2 : ec (JP G part lam Δ f) (S2of f S' I') = ec G (Sof f S' I') := by
  rw [ec_eq, ec_eq]
  symm
  apply card_bij (fun q _ => ((Sum.inl q.1 : VS G part lam Δ f), (Sum.inl q.2 : VS G part lam Δ f)))
  · intro q hq
    simp only [drt, mem_filter, mem_univ, true_and] at hq ⊢
    refine ⟨(mem_S2_inl hlam hcp q.1).2 hq.1, ⟨hq.2.1, kept_of_cross hlam hcp hq.2.1 hq.1 hq.2.2⟩,
      fun h => hq.2.2 ((mem_S2_inl hlam hcp q.2).1 h)⟩
  · intro q _ q' _ h
    simp only [Prod.mk.injEq, Sum.inl.injEq] at h
    exact Prod.ext h.1 h.2
  · rintro ⟨a, b⟩ hab
    simp only [drt, mem_filter, mem_univ, true_and] at hab
    obtain ⟨ha, hadj, hb⟩ := hab
    rcases a with x | l <;> rcases b with y | l'
    · refine ⟨(x, y), ?_, rfl⟩
      simp only [drt, mem_filter, mem_univ, true_and]
      exact ⟨(mem_S2_inl hlam hcp x).1 ha, hadj.1, fun h => hb ((mem_S2_inl hlam hcp y).2 h)⟩
    · exfalso
      have h' : l'.1.1 = x := hadj
      have hql : Ql G part lam Δ x := h' ▸ ⟨lf_Q l', lf_lab l'⟩
      apply hb
      rw [mem_S2_inr hlam hcp, h', ← mem_S_Ql hlam hcp hql, ← mem_S2_inl hlam hcp]
      exact ha
    · exfalso
      have h' : l.1.1 = y := hadj
      have hql : Ql G part lam Δ y := h' ▸ ⟨lf_Q l, lf_lab l⟩
      apply hb
      rw [mem_S2_inl hlam hcp, mem_S_Ql hlam hcp hql, ← h', ← mem_S2_inr hlam hcp]
      exact ha
    · exact absurd hadj id
lemma mem_S'_iff (a : VS G part lam Δ f) :
    a ∈ S' ↔ (a ∈ S2of f S' I' ↔ ∀ q, a = Sum.inl q → q ∉ Mof f S' I') := by
  rcases a with v | l
  · rw [mem_S2_inl hlam hcp]
    by_cases hql : Ql G part lam Δ v
    · rw [mem_S_Ql hlam hcp hql]
      simp only [Mof, mem_filter, mem_univ, true_and, Sum.inl.injEq, forall_eq', hql, true_and,
        not_not]
      tauto
    · have hM : v ∉ Mof f S' I' := by simp [Mof, hql]
      simp only [Sof, mem_filter, mem_univ, true_and, if_neg hql, Sum.inl.injEq, forall_eq', hM,
        not_false_eq_true, iff_true]
  · rw [mem_S2_inr hlam hcp]
    simp only [reduceCtorEq, false_implies, implies_true, iff_true]
    exact hcp (Sum.inr l) _ rfl
lemma S'_eq_S2 (hM : Mof f S' I' = ∅) : S' = S2of f S' I' := by
  ext a
  rw [mem_S'_iff hlam hcp a]
  simp [hM]
lemma S'_eq_toggle {q : V} (hM : Mof f S' I' = {q}) :
    ∀ b, b ∈ S' ↔ (b ∈ S2of f S' I' ↔ b ≠ Sum.inl q) := by
  intro a
  rw [mem_S'_iff hlam hcp a, hM]
  by_cases ha : a = Sum.inl q
  · subst ha; simp
  · have : ∀ q', a = Sum.inl q' → q' ∉ ({q} : Finset V) := by
      rintro q' rfl; simp only [mem_singleton]; rintro rfl; exact ha rfl
    have e : (∀ q', a = Sum.inl q' → q' ∉ ({q} : Finset V)) ↔ True := iff_true_intro this
    rw [e]; simp [ha]
lemma dS_S2_Ql {q : V} (hq : Ql G part lam Δ q) :
    dS (JP G part lam Δ f) (S2of f S' I') (Sum.inl q) = dS G (Sof f S' I') q := by
  unfold dS
  have : {w | (JP G part lam Δ f).Adj (Sum.inl q) w ∧
      ((Sum.inl q : VS G part lam Δ f) ∈ S2of f S' I' ↔ w ∉ S2of f S' I')} =
      Sum.inl '' {w | G.Adj q w ∧ (q ∈ Sof f S' I' ↔ w ∉ Sof f S' I')} := by
    ext b
    rcases b with y | l
    · simp only [Set.mem_setOf_eq, Set.mem_image, Sum.inl.injEq, exists_eq_right,
        mem_S2_inl hlam hcp]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, kept_Q hq.1⟩, h.2⟩⟩
    · simp only [Set.mem_setOf_eq, Set.mem_image, reduceCtorEq, and_false, exists_false, iff_false]
      rintro ⟨hadj, hc⟩
      have h' : l.1.1 = q := hadj
      rw [mem_S2_inl hlam hcp, mem_S2_inr hlam hcp, h', mem_S_Ql hlam hcp hq] at hc
      tauto
  rw [this, Set.ncard_image_of_injective _ Sum.inl_injective]
lemma dS_S2_nQ {v : V} (hv : v ∉ Qs G lam Δ) :
    dS (JP G part lam Δ f) (S2of f S' I') (Sum.inl v) ≤ dS G (Sof f S' I') v := by
  unfold dS
  apply Set.ncard_le_ncard_of_injOn (fun b : VS G part lam Δ f => match b with
    | Sum.inl y => y | Sum.inr l => l.1.1)
  · intro b hb
    rcases b with y | l
    · simp only [Set.mem_setOf_eq, mem_S2_inl hlam hcp] at hb ⊢
      exact ⟨hb.1.1, hb.2⟩
    · exfalso; have h' : l.1.1 = v := hb.1; exact hv (h' ▸ lf_Q l)
  · intro b hb b' hb' he
    rcases b with y | l <;> rcases b' with y' | l'
    · simp only at he; rw [he]
    · exfalso; have h' : l'.1.1 = v := hb'.1; exact hv (h' ▸ lf_Q l')
    · exfalso; have h' : l.1.1 = v := hb.1; exact hv (h' ▸ lf_Q l)
    · exfalso; have h' : l.1.1 = v := hb.1; exact hv (h' ▸ lf_Q l)
lemma ec_ge_leaves : (univ.filter fun l : LfT G part lam Δ f => l.1.1 ∈ Mof f S' I').card ≤
    ec (JP G part lam Δ f) S' := by
  rw [ec_eq]
  apply card_le_card_of_injOn (fun l : LfT G part lam Δ f =>
    if (Sum.inl l.1.1 : VS G part lam Δ f) ∈ S' then ((Sum.inl l.1.1 : VS G part lam Δ f), Sum.inr l)
    else (Sum.inr l, Sum.inl l.1.1))
  · intro l hl
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hl
    simp only [Mof, mem_filter, mem_univ, true_and] at hl
    have hr : (Sum.inr l : VS G part lam Δ f) ∈ S' ↔ grp G lam Δ l.1.1 ∈ I' :=
      hcp (Sum.inr l) _ rfl
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, drt]
    split_ifs with h
    · exact ⟨h, (rfl : l.1.1 = l.1.1), fun h' => hl.2 (by tauto)⟩
    · exact ⟨by tauto, (rfl : l.1.1 = l.1.1), h⟩
  · intro l _ l' _ he
    simp only at he
    split_ifs at he with h1 h2 h2
    · exact Sum.inr.inj (Prod.mk.inj he).2
    · exact absurd (Prod.mk.inj he).1 (by simp)
    · exact absurd (Prod.mk.inj he).1 (by simp)
    · exact Sum.inr.inj (Prod.mk.inj he).1
end CutT
section CutPar
variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {part : V → Option (Fin 4)} {lam : V → Fin 4} {Δ : ℕ} {f : V → V → Fin Δ}
lemma sum_over_groups {β : Type} [AddCommMonoid β] (I' : Finset (Fin 4)) (F : Fin 4 → β) :
    ∑ r ∈ I', ∑ i ∈ univ.filter (fun i => RepairD.rep (MkC G lam Δ) i = r), F i =
      ∑ i ∈ Iof G lam Δ I', F i := by
  rw [← sum_fiberwise_of_maps_to (s := Iof G lam Δ I') (t := I') (g := RepairD.rep (MkC G lam Δ))
    (fun i hi => (mem_filter.1 hi).2)]
  apply sum_congr rfl; intro r hr
  apply sum_congr _ (fun _ _ => rfl)
  ext i; simp only [Iof, mem_filter, mem_univ, true_and]
  constructor
  · intro h; exact ⟨h ▸ hr, h⟩
  · intro h; exact h.2
variable (hlam : ∀ v l, part v = some l → lam v = l)
  {S' : Finset (VS G part lam Δ f)} {I' : Finset (Fin 4)}
  (hcp : ∀ a r, partP G part lam Δ f a = some r → (a ∈ S' ↔ r ∈ I'))
include hlam hcp
lemma par_eq (p : Fin 4 → ℕ) :
    ({a | a ∈ S' ∧ partP G part lam Δ f a = none}.ncard + ∑ r ∈ I', pP G part lam Δ p r) % 2 =
      ({v | v ∈ Sof f S' I' ∧ part v = none}.ncard + ∑ i ∈ Iof G lam Δ I', p i +
        (Mof f S' I').card) % 2 := by
  have hA : {a | a ∈ S' ∧ partP G part lam Δ f a = none}.ncard =
      ∑ v, (if v ∈ Qs G lam Δ ∧ (Sum.inl v : VS G part lam Δ f) ∈ S' then 1 else 0) := by
    have : {a | a ∈ S' ∧ partP G part lam Δ f a = none} =
        Sum.inl '' {v | v ∈ Qs G lam Δ ∧ (Sum.inl v : VS G part lam Δ f) ∈ S'} := by
      ext a
      rcases a with v | l
      · by_cases hv : v ∈ Qs G lam Δ <;> simp [partP, hv, and_comm]
      · simp [partP]
    rw [this, Set.ncard_image_of_injective _ Sum.inl_injective, ← card_filter_eq_ncard, card_filter]
    exact sum_congr rfl (fun _ _ => by split_ifs <;> rfl)
  have hB : {v | v ∈ Sof f S' I' ∧ part v = none}.ncard =
      ∑ v, (if v ∈ Sof f S' I' ∧ part v = none then 1 else 0) := by
    rw [← card_filter_eq_ncard, card_filter]
    exact sum_congr rfl (fun _ _ => by split_ifs <;> rfl)
  have hp' : ∑ r ∈ I', pP G part lam Δ p r = ∑ i ∈ Iof G lam Δ I', p i +
      ∑ v, (if Chg G part lam Δ v ∧ grp G lam Δ v ∈ I' then 1 else 0) := by
    unfold pP
    rw [sum_add_distrib, sum_over_groups]
    congr 1
    rw [← card_filter]
    rw [card_eq_sum_card_fiberwise (f := grp G lam Δ) (t := I')
      (fun v hv => (mem_filter.1 hv).2.2)]
    apply sum_congr rfl; intro r hr
    congr 1; ext v; simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hr⟩, h2⟩
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  have hM : (Mof f S' I').card = ∑ v, (if v ∈ Mof f S' I' then 1 else 0) := by
    rw [← card_filter]; congr 1; ext; simp
  rw [hA, hB, hp', hM]
  have key : (∑ v, (if v ∈ Qs G lam Δ ∧ (Sum.inl v : VS G part lam Δ f) ∈ S' then 1 else 0) +
      ∑ v, (if Chg G part lam Δ v ∧ grp G lam Δ v ∈ I' then 1 else 0)) % 2 =
      (∑ v, (if v ∈ Sof f S' I' ∧ part v = none then 1 else 0) +
        ∑ v, (if v ∈ Mof f S' I' then 1 else 0)) % 2 := by
    rw [← sum_add_distrib, ← sum_add_distrib, Finset.sum_nat_mod]
    conv_rhs => rw [Finset.sum_nat_mod]
    congr 1; apply sum_congr rfl; intro v _
    by_cases hQ : v ∈ Qs G lam Δ
    · by_cases hp : part v = none
      · have hnql : ¬ Ql G part lam Δ v := fun h => h.2 hp
        have hS : v ∈ Sof f S' I' ↔ (Sum.inl v : VS G part lam Δ f) ∈ S' := by
          simp [Sof, hnql]
        have hnm : v ∉ Mof f S' I' := by simp [Mof, hnql]
        by_cases h1 : (Sum.inl v : VS G part lam Δ f) ∈ S' <;> simp [hQ, hp, Chg, hS, h1, hnm]
      · have hql : Ql G part lam Δ v := ⟨hQ, hp⟩
        have hS := mem_S_Ql (f := f) hlam hcp hql
        have hm : v ∈ Mof f S' I' ↔ ¬ ((Sum.inl v : VS G part lam Δ f) ∈ S' ↔ grp G lam Δ v ∈ I') := by
          simp [Mof, hql]
        by_cases h1 : (Sum.inl v : VS G part lam Δ f) ∈ S' <;>
          by_cases h2 : grp G lam Δ v ∈ I' <;> simp [hQ, hp, Chg, hS, h1, h2, hm]
    · have hS := mem_S_nQ (f := f) hlam hcp hQ
      have hnm : v ∉ Mof f S' I' := by rw [Mof, mem_filter]; intro h; exact hQ h.2.1.1
      by_cases hp : part v = none
      · by_cases h2 : grp G lam Δ v ∈ I' <;> simp [hQ, hp, Chg, hS, h2, hnm]
      · simp [hQ, hp, Chg, hnm]
  omega
end CutPar
section CutMain
variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {part : V → Option (Fin 4)} {lam : V → Fin 4} {Δ : ℕ} {f : V → V → Fin Δ}
lemma card_leaves_q (hf : Col G f) (hlab4 : ∀ v, part v ≠ none → 4 * G.degree v ≤ Δ) {q : V}
    (hq : Ql G part lam Δ q) :
    3 * Δ ≤ 4 * (univ.filter fun l : LfT G part lam Δ f => l.1.1 = q).card := by
  have h1 := ncard_leaves (part := part) (lam := lam) hf hq.1 hq.2
  rw [← card_filter_eq_ncard] at h1
  have h2 := hlab4 q hq.2
  omega
lemma leaves_M_one (hf : Col G f) (hlab4 : ∀ v, part v ≠ none → 4 * G.degree v ≤ Δ)
    {M : Finset V} (hM : ∀ q ∈ M, Ql G part lam Δ q) (hne : M.Nonempty) :
    3 * Δ ≤ 4 * (univ.filter fun l : LfT G part lam Δ f => l.1.1 ∈ M).card := by
  obtain ⟨q1, hq1⟩ := hne
  have hsub1 : (univ.filter fun l : LfT G part lam Δ f => l.1.1 = q1) ⊆
      univ.filter fun l : LfT G part lam Δ f => l.1.1 ∈ M := by
    intro l hl; simp only [mem_filter, mem_univ, true_and] at hl ⊢; rw [hl]; exact hq1
  exact (card_leaves_q (f := f) hf hlab4 (hM q1 hq1)).trans (Nat.mul_le_mul_left 4 (card_le_card hsub1))
lemma leaves_M_two (hf : Col G f) (hlab4 : ∀ v, part v ≠ none → 4 * G.degree v ≤ Δ)
    {M : Finset V} (hM : ∀ q ∈ M, Ql G part lam Δ q) (h2 : 2 ≤ M.card) :
    2 * (3 * Δ) ≤ 4 * (univ.filter fun l : LfT G part lam Δ f => l.1.1 ∈ M).card := by
  obtain ⟨q1, hq1⟩ : M.Nonempty := by rw [← card_pos]; omega
  obtain ⟨q2, hq2, hne⟩ := exists_mem_ne (by omega : 1 < M.card) q1
  have hsub2 : (univ.filter fun l : LfT G part lam Δ f => l.1.1 = q1) ∪
      (univ.filter fun l : LfT G part lam Δ f => l.1.1 = q2) ⊆
      univ.filter fun l : LfT G part lam Δ f => l.1.1 ∈ M := by
    intro l hl
    simp only [mem_union, mem_filter, mem_univ, true_and] at hl ⊢
    rcases hl with h | h <;> rw [h]
    · exact hq1
    · exact hq2
  have hdisj : Disjoint (univ.filter fun l : LfT G part lam Δ f => l.1.1 = q1)
      (univ.filter fun l : LfT G part lam Δ f => l.1.1 = q2) := by
    rw [Finset.disjoint_left]; intro l h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact hne (h2.symm.trans h1)
  have h3 := card_le_card hsub2
  rw [card_union_of_disjoint hdisj] at h3
  have c1 := card_leaves_q (f := f) hf hlab4 (hM q1 hq1)
  have c2 := card_leaves_q (f := f) hf hlab4 (hM q2 hq2)
  calc 2 * (3 * Δ) = 3 * Δ + 3 * Δ := by ring
    _ ≤ 4 * (univ.filter fun l : LfT G part lam Δ f => l.1.1 = q1).card +
        4 * (univ.filter fun l : LfT G part lam Δ f => l.1.1 = q2).card := add_le_add c1 c2
    _ = 4 * ((univ.filter fun l : LfT G part lam Δ f => l.1.1 = q1).card +
        (univ.filter fun l : LfT G part lam Δ f => l.1.1 = q2).card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 4 h3
theorem cutOdd_JP (hf : Col G f) (hlam : ∀ v l, part v = some l → lam v = l)
    (hU : ∀ u, part u = none → G.degree u = Δ)
    (hlab4 : ∀ v, part v ≠ none → 4 * G.degree v ≤ Δ) {p : Fin 4 → ℕ}
    (hco : CutOdd Δ G part p) (hce : CutEven Δ G part p) :
    CutOdd Δ (JP G part lam Δ f) (partP G part lam Δ f) (pP G part lam Δ p) := by
  intro S' I' hcp hpar
  rw [par_eq hlam hcp p] at hpar
  have hcS := compat_S (f := f) hlam hcp
  have hMQ : ∀ q ∈ Mof f S' I', Ql G part lam Δ q := fun q hq => (mem_filter.1 hq).2.1
  have hge := ec_ge_leaves hlam hcp
  show Δ ≤ ec (JP G part lam Δ f) S'
  rcases Nat.lt_or_ge (Mof f S' I').card 1 with h0 | h1
  · have hM0 : Mof f S' I' = ∅ := card_eq_zero.1 (by omega)
    rw [hM0, card_empty, add_zero] at hpar
    rw [S'_eq_S2 hlam hcp hM0, ec_S2 hlam hcp]
    exact hco _ _ hcS hpar
  rcases Nat.lt_or_ge (Mof f S' I').card 2 with h2 | h2
  · obtain ⟨q, hq⟩ := card_eq_one.1 (by omega : (Mof f S' I').card = 1)
    have hql := hMQ q (by rw [hq]; exact mem_singleton_self q)
    rw [hq, card_singleton] at hpar
    have hev : ({v | v ∈ Sof f S' I' ∧ part v = none}.ncard + ∑ i ∈ Iof G lam Δ I', p i) % 2 = 0 := by
      omega
    have hc := hce _ _ hcS hev q
    have ht := ec_toggle' (K := JP G part lam Δ f) (S2of f S' I') S' (Sum.inl q)
      (S'_eq_toggle hlam hcp hq)
    rw [dS_S2_Ql hlam hcp hql, ec_S2 hlam hcp,
      deg_jp_Q hql.1, deg_js_Q hf hU hql.1] at ht
    change 2 * dS G (Sof f S' I') q ≤ ec G (Sof f S' I') at hc
    omega
  · have hlv := leaves_M_two (f := f) hf hlab4 hMQ h2
    omega
theorem cutEven_JP (hf : Col G f) (hlam : ∀ v l, part v = some l → lam v = l)
    (hU : ∀ u, part u = none → G.degree u = Δ)
    (hlab4 : ∀ v, part v ≠ none → 4 * G.degree v ≤ Δ) (hΔ : 48 * MarkC.C * 2 ^ 70 ≤ Δ) {p : Fin 4 → ℕ}
    (hco : CutOdd Δ G part p) (hce : CutEven Δ G part p) :
    CutEven Δ (JP G part lam Δ f) (partP G part lam Δ f) (pP G part lam Δ p) := by
  have hC1 : 1 ≤ MarkC.C := MarkC.hC
  intro S' I' hcp hpar a
  show 2 * dS (JP G part lam Δ f) S' a ≤ ec (JP G part lam Δ f) S'
  have hMQ : ∀ q ∈ Mof f S' I', Ql G part lam Δ q := fun q hq => (mem_filter.1 hq).2.1
  have hge := ec_ge_leaves hlam hcp
  have hbig : (Mof f S' I').Nonempty → 3 * Δ ≤ 4 * ec (JP G part lam Δ f) S' := by
    intro hne
    have := leaves_M_one (f := f) hf hlab4 hMQ hne
    omega
  rcases a with v | l
  · by_cases hvQ : v ∈ Qs G lam Δ
    ·
      set T' := if (Sum.inl v : VS G part lam Δ f) ∈ S' then S'.erase (Sum.inl v) else insert (Sum.inl v) S'
      have hnone : partP G part lam Δ f (Sum.inl v) = none := by simp [partP, hvQ]
      have hcpT : ∀ b r, partP G part lam Δ f b = some r → (b ∈ T' ↔ r ∈ I') := by
        intro b r hb
        have hbv : b ≠ Sum.inl v := by rintro rfl; rw [hnone] at hb; exact absurd hb (by simp)
        simp only [T']
        split_ifs <;> simp [hbv, hcp b r hb]
      have hparT : ({b | b ∈ T' ∧ partP G part lam Δ f b = none}.ncard + ∑ r ∈ I', pP G part lam Δ p r) % 2 = 1 := by
        have e1 : {b | b ∈ T' ∧ partP G part lam Δ f b = none}.ncard =
            (T'.filter fun b => partP G part lam Δ f b = none).card := by
          rw [← card_filter_eq_ncard]; congr 1; ext; simp
        have e2 : {b | b ∈ S' ∧ partP G part lam Δ f b = none}.ncard =
            (S'.filter fun b => partP G part lam Δ f b = none).card := by
          rw [← card_filter_eq_ncard]; congr 1; ext; simp
        rw [e1]; rw [e2] at hpar
        simp only [T']
        split_ifs with hm
        · rw [filter_erase, card_erase_of_mem (mem_filter.2 ⟨hm, hnone⟩)]
          have : 0 < (S'.filter fun b => partP G part lam Δ f b = none).card :=
            card_pos.2 ⟨_, mem_filter.2 ⟨hm, hnone⟩⟩
          omega
        · rw [filter_insert, if_pos hnone, card_insert_of_notMem (fun h => hm (mem_filter.1 h).1)]
          omega
      have hodd := cutOdd_JP hf hlam hU hlab4 hco hce T' I' hcpT hparT
      change Δ ≤ ec (JP G part lam Δ f) T' at hodd
      have hTm : ∀ b, b ∈ T' ↔ (b ∈ S' ↔ b ≠ Sum.inl v) := by
        intro b
        simp only [T']
        split_ifs with hm
        · rw [mem_erase]
          by_cases hb : b = Sum.inl v
          · subst hb; simp [hm]
          · simp [hb]
        · rw [mem_insert]
          by_cases hb : b = Sum.inl v
          · subst hb; simp [hm]
          · simp [hb]
      have ht := ec_toggle' (K := JP G part lam Δ f) S' T' (Sum.inl v) hTm
      rw [deg_jp_Q hvQ, deg_js_Q hf hU hvQ] at ht
      omega
    · rcases (Mof f S' I').eq_empty_or_nonempty with hM0 | hne
      · rw [par_eq hlam hcp p, hM0, card_empty, add_zero] at hpar
        have hc := hce _ _ (compat_S (f := f) hlam hcp) hpar v
        change 2 * dS G (Sof f S' I') v ≤ ec G (Sof f S' I') at hc
        have h1 := dS_S2_nQ (f := f) hlam hcp hvQ
        rw [S'_eq_S2 hlam hcp hM0, ec_S2 hlam hcp]
        omega
      · have h1 := hbig hne
        have h2 := dS_le_deg (K := JP G part lam Δ f) S' (Sum.inl v)
        have h3 : 2 ^ 35 * (JP G part lam Δ f).degree (Sum.inl v) ≤ Δ := by
          have := hyp4_JP (G := G) (part := part) (lam := lam) (f := f) hΔ (Sum.inl v)
            (by simp only [partP, if_neg hvQ]; exact Option.some_ne_none _)
          have h' : (2 : ℝ) ^ 35 * ((JP G part lam Δ f).degree (Sum.inl v) : ℝ) ≤ Δ := by
            rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at this; linarith
          exact_mod_cast h'
        omega
  ·
    have h2 := dS_le_deg (K := JP G part lam Δ f) S' (Sum.inr l)
    rw [deg_jp_inr] at h2
    by_cases h0 : dS (JP G part lam Δ f) S' (Sum.inr l) = 0
    · omega
    ·
      have hcross : ∃ b, (JP G part lam Δ f).Adj (Sum.inr l) b ∧ ((Sum.inr l : VS G part lam Δ f) ∈ S' ↔ b ∉ S') := by
        by_contra hno
        push Not at hno
        apply h0
        unfold dS
        rw [Set.ncard_eq_zero]
        ext b; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hb, hc⟩
        exact (hno b hb).elim (fun h => by tauto) (fun h => by tauto)
      obtain ⟨b, hb, hbc⟩ := hcross
      rcases b with q | l'
      · have hq : l.1.1 = q := hb
        have hql : Ql G part lam Δ q := hq ▸ ⟨lf_Q l, lf_lab l⟩
        have hr : (Sum.inr l : VS G part lam Δ f) ∈ S' ↔ grp G lam Δ l.1.1 ∈ I' := hcp (Sum.inr l) _ rfl
        have hqM : q ∈ Mof f S' I' := by
          simp only [Mof, mem_filter, mem_univ, true_and]
          refine ⟨hql, ?_⟩
          rw [hq] at hr
          tauto
        have := hbig ⟨q, hqM⟩
        have : 100 ≤ Δ := by omega
        omega
      · exact absurd hb id
end CutMain
section Post
variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {part : V → Option (Fin 4)} {lam : V → Fin 4} {Δ : ℕ} {f : V → V → Fin Δ}
def Dr (G : SimpleGraph V) (lam : V → Fin 4) (Δ : ℕ) (x y : V) : Prop :=
  G.Adj x y ∧ x ∉ Qs G lam Δ ∧ y ∉ Qs G lam Δ ∧ grp G lam Δ x = grp G lam Δ y
lemma Dr_symm {x y : V} (h : Dr G lam Δ x y) : Dr G lam Δ y x :=
  ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩
def Ex (G : SimpleGraph V) (part : V → Option (Fin 4)) (lam : V → Fin 4) (Δ : ℕ)
    (f : V → V → Fin Δ) (P : V → V → Prop) (hP : ∀ x y, P x y → P y x) :
    SimpleGraph (VS G part lam Δ f) where
  Adj a b := ∃ x y, a = Sum.inl x ∧ b = Sum.inl y ∧ Dr G lam Δ x y ∧ P x y
  symm := ⟨fun a b ⟨x, y, ha, hb, hd, hp⟩ => ⟨y, x, hb, ha, Dr_symm hd, hP x y hp⟩⟩
  loopless := ⟨fun a ⟨x, y, ha, hb, hd, _⟩ => by
    rw [ha] at hb; exact hd.1.ne (Sum.inl.inj hb)⟩
def P1 (part : V → Option (Fin 4)) (x y : V) : Prop := part x = none ∧ part y = none
def P2 (G : SimpleGraph V) (x y : V) : Prop := G.degree x ≠ 1 ∧ G.degree y ≠ 1
def J1 (G : SimpleGraph V) (part : V → Option (Fin 4)) (lam : V → Fin 4) (Δ : ℕ)
    (f : V → V → Fin Δ) : SimpleGraph (VS G part lam Δ f) :=
  JP G part lam Δ f ⊔ Ex G part lam Δ f (P1 part) (fun _ _ h => ⟨h.2, h.1⟩)
def J2 (G : SimpleGraph V) (part : V → Option (Fin 4)) (lam : V → Fin 4) (Δ : ℕ)
    (f : V → V → Fin Δ) : SimpleGraph (VS G part lam Δ f) :=
  J1 G part lam Δ f ⊔ Ex G part lam Δ f (P2 G) (fun _ _ h => ⟨h.2, h.1⟩)
lemma ex_le {P : V → V → Prop} {hP : ∀ x y, P x y → P y x} :
    Ex G part lam Δ f P hP ≤ JS G part lam Δ f := by
  rintro a b ⟨x, y, rfl, rfl, hd, -⟩; exact hd.1
lemma J2_le : J2 G part lam Δ f ≤ JS G part lam Δ f :=
  sup_le (sup_le jp_le ex_le) ex_le
lemma closed_ex {P : V → V → Prop} {hP : ∀ x y, P x y → P y x} (r : Fin 4) :
    ∀ a b, (Ex G part lam Δ f P hP).Adj a b →
      (partP G part lam Δ f a = some r ↔ partP G part lam Δ f b = some r) := by
  rintro a b ⟨x, y, rfl, rfl, hd, -⟩
  simp only [partP, if_neg hd.2.1, if_neg hd.2.2.1, hd.2.2.2]
lemma greedy_step {J J' : SimpleGraph (VS G part lam Δ f)} (hle : J ≤ J') {g : VS G part lam Δ f → VS G part lam Δ f → Fin Δ}
    (hg : Col J g)
    (hdeg : ∀ u v, J'.Adj u v → ¬ J.Adj u v → {w | J'.Adj u w}.ncard + {w | J'.Adj v w}.ncard ≤ Δ + 1)
    (hcl : ∀ r a b, J'.Adj a b → ¬ J.Adj a b →
      (partP G part lam Δ f a = some r ↔ partP G part lam Δ f b = some r)) :
    ∃ g', Col J' g' ∧ ∀ c r, cnt J' g' c (fun a => partP G part lam Δ f a = some r) % 2 =
      cnt J g c (fun a => partP G part lam Δ f a = some r) % 2 := by
  obtain ⟨g', h1, -, -, h4⟩ := RepairD.greedy _ J J' g rfl hle hg hdeg
  exact ⟨g', h1, fun c r => h4 _ (hcl r) c⟩
lemma nbr_JS_nQ {x : V} (hx : x ∉ Qs G lam Δ) :
    {w | (JS G part lam Δ f).Adj (Sum.inl x) w} = Sum.inl '' {y | G.Adj x y} := by
  rw [js_nbr_inl]
  have : {l : LfT G part lam Δ f | l.1.1 = x} = ∅ := by
    ext l; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro h; exact hx (h ▸ lf_Q l)
  rw [this, Set.image_empty, Set.union_empty]
lemma nQ_of_deg1 (hΔ : 2 ^ 36 ≤ Δ) {y : V} (hy : G.degree y = 1) : y ∉ Qs G lam Δ := by
  intro hq
  have h1 := (mem_filter.1 hq).2
  have h2 : (crossN G lam Δ y).card ≤ G.degree y := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    apply card_le_card
    intro w hw; simp only [crossN, mem_filter, mem_univ, true_and] at hw
    exact (SimpleGraph.mem_neighborFinset _ _ _).2 hw.1
  rw [hy] at h2
  have : 2 ^ 36 * (crossN G lam Δ y).card ≤ 2 ^ 36 := by
    calc 2 ^ 36 * (crossN G lam Δ y).card ≤ 2 ^ 36 * 1 := Nat.mul_le_mul_left _ h2
      _ = 2 ^ 36 := by ring
  omega
end Post
section Post2
variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {part : V → Option (Fin 4)} {lam : V → Fin 4} {Δ : ℕ} {f : V → V → Fin Δ}
lemma jp_deg_nat (hΔ : 48 * MarkC.C * 2 ^ 70 ≤ Δ) {v : V} (hv : v ∉ Qs G lam Δ) :
    2 ^ 35 * (JP G part lam Δ f).degree (Sum.inl v) ≤ Δ := by
  have hC1 : 1 ≤ MarkC.C := MarkC.hC
  have h1 := deg_jp_nQ_le (part := part) (f := f) hv
  have h2 : ¬ Δ < 2 ^ 36 * (crossN G lam Δ v).card := by
    intro h; exact hv (mem_filter.2 ⟨mem_univ _, h⟩)
  have hQ := card_Qs (G := G) (lam := lam) (Δ := Δ) (by omega)
  have : 2 ^ 36 * (JP G part lam Δ f).degree (Sum.inl v) ≤ 2 ^ 36 * (12 * MarkC.C * 2 ^ 36) + Δ := by
    calc 2 ^ 36 * (JP G part lam Δ f).degree (Sum.inl v)
        ≤ 2 ^ 36 * ((Qs G lam Δ).card + (crossN G lam Δ v).card) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ 36 * (Qs G lam Δ).card + 2 ^ 36 * (crossN G lam Δ v).card := by ring
      _ ≤ 2 ^ 36 * (12 * MarkC.C * 2 ^ 36) + Δ := by
        have := Nat.mul_le_mul_left (2 ^ 36) hQ
        omega
  norm_num at this hΔ ⊢
  omega
lemma not_kept_of_Dr {x y : V} (h : Dr G lam Δ x y) : ¬ Kept G lam Δ x y := by
  simp only [Kept, not_or, not_not]; exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
lemma Dr_of_not_kept {x y : V} (hxy : G.Adj x y) (h : ¬ Kept G lam Δ x y) : Dr G lam Δ x y := by
  simp only [Kept, not_or, not_not] at h; exact ⟨hxy, h.1, h.2.1, h.2.2⟩
theorem post_repair (hf : Col G f) (hlam : ∀ v l, part v = some l → lam v = l)
    (hU : ∀ u, part u = none → G.degree u = Δ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (hlab4 : ∀ v, part v ≠ none → 4 * G.degree v ≤ Δ)
    (hUc : 4 * (univ.filter fun u => part u = none).card ≤ Δ)
    (hpend : ∀ u, part u = none → ∀ y, part y ≠ none →
      G.degree y ≤ (univ.filter fun w => G.Adj u w ∧ part w = some (lam u) ∧ G.degree w = 1).card)
    (hΔ : 48 * MarkC.C * 2 ^ 70 ≤ Δ) {p : Fin 4 → ℕ} {g'' : VS G part lam Δ f → VS G part lam Δ f → Fin Δ}
    (hg : Col (JP G part lam Δ f) g'')
    (hgood : ∀ c, Good (JP G part lam Δ f) (partP G part lam Δ f) (pP G part lam Δ p) g'' c) :
    ∃ g : V → V → Fin Δ, Col G g ∧ MergedGood G part (MkC G lam Δ) p g := by
  have hC1 : 1 ≤ MarkC.C := MarkC.hC
  have hΔ36 : 2 ^ 36 ≤ Δ := by norm_num at hΔ ⊢; omega
  obtain ⟨g1, hg1, hp1⟩ := greedy_step (J := JP G part lam Δ f) (J' := J1 G part lam Δ f) le_sup_left hg
    (by
      rintro a b hab hnab
      rcases hab with hab | ⟨x, y, rfl, rfl, hd, hu⟩
      · exact absurd hab hnab
      have hb : ∀ z, z ∉ Qs G lam Δ → {w | (J1 G part lam Δ f).Adj (Sum.inl z) w}.ncard ≤
          (JP G part lam Δ f).degree (Sum.inl z) + (univ.filter fun u => part u = none).card := by
        intro z hz
        have hsub : {w | (J1 G part lam Δ f).Adj (Sum.inl z) w} ⊆ {w | (JP G part lam Δ f).Adj (Sum.inl z) w} ∪
            Sum.inl '' ((univ.filter fun u => part u = none : Finset V) : Set V) := by
          rintro w (hw | ⟨x', y', hx', rfl, -, hP⟩)
          · left; exact hw
          · right; exact ⟨y', by simp [hP.2], rfl⟩
        refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans ?_)
        rw [Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_coe_finset, deg_eq_ncard]
      have h1 := hb x hd.2.1
      have h2 := hb y hd.2.2.1
      have h3 := jp_deg_nat (part := part) (f := f) hΔ hd.2.1
      have h4 := jp_deg_nat (part := part) (f := f) hΔ hd.2.2.1
      omega)
    (fun r a b hab hnab => by
      rcases hab with hab | hab
      · exact absurd hab hnab
      · exact closed_ex r a b hab)
  obtain ⟨g2, hg2, hp2⟩ := greedy_step (J := J1 G part lam Δ f) (J' := J2 G part lam Δ f) le_sup_left hg1
    (by
      rintro a b hab hnab
      rcases hab with hab | ⟨x, y, rfl, rfl, hd, hP⟩
      · exact absurd hab hnab
      have hnU : ¬ (part x = none ∧ part y = none) := by
        intro h; exact hnab (Or.inr ⟨x, y, rfl, rfl, hd, h⟩)
      have hsub : ∀ z, z ∉ Qs G lam Δ → {w | (J2 G part lam Δ f).Adj (Sum.inl z) w} ⊆
          Sum.inl '' {y | G.Adj z y ∧ ¬ (Dr G lam Δ z y ∧ G.degree y = 1)} := by
        intro z hz w hw
        have hwS : w ∈ {w | (JS G part lam Δ f).Adj (Sum.inl z) w} := J2_le hw
        rw [nbr_JS_nQ hz] at hwS
        obtain ⟨y', hy', rfl⟩ := hwS
        refine ⟨y', ⟨hy', fun ⟨hd', hdeg1⟩ => ?_⟩, rfl⟩
        rcases hw with (hw | ⟨x'', y'', hx'', hy'', hd'', hP''⟩) | ⟨x'', y'', hx'', hy'', hd'', hP''⟩
        · exact not_kept_of_Dr hd' hw.2
        · have : y'' = y' := (Sum.inl.inj hy'').symm
          subst this
          have := hU y'' hP''.2
          omega
        · have : y'' = y' := (Sum.inl.inj hy'').symm
          subst this
          exact hP''.2 hdeg1
      have hcard : ∀ z, z ∉ Qs G lam Δ → {w | (J2 G part lam Δ f).Adj (Sum.inl z) w}.ncard ≤ G.degree z := by
        intro z hz
        refine (Set.ncard_le_ncard (hsub z hz) (Set.toFinite _)).trans ?_
        rw [Set.ncard_image_of_injective _ Sum.inl_injective, deg_eq_ncard]
        exact Set.ncard_le_ncard (fun w hw => hw.1) (Set.toFinite _)
      have hcardU : ∀ z, z ∉ Qs G lam Δ → part z = none →
          {w | (J2 G part lam Δ f).Adj (Sum.inl z) w}.ncard +
            (univ.filter fun w => G.Adj z w ∧ part w = some (lam z) ∧ G.degree w = 1).card ≤ Δ := by
        intro z hz hu
        set Pd := univ.filter fun w => G.Adj z w ∧ part w = some (lam z) ∧ G.degree w = 1
        have hsplit : {y | G.Adj z y ∧ ¬ (Dr G lam Δ z y ∧ G.degree y = 1)} ∪ (Pd : Set V) ⊆
            {y | G.Adj z y} := by
          rintro y (hy | hy)
          · exact hy.1
          · simp only [Pd, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hy; exact hy.1
        have hdisj : Disjoint {y | G.Adj z y ∧ ¬ (Dr G lam Δ z y ∧ G.degree y = 1)} (Pd : Set V) := by
          rw [Set.disjoint_left]
          rintro y ⟨hy1, hy2⟩ hy
          simp only [Pd, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hy
          apply hy2
          refine ⟨⟨hy1, hz, nQ_of_deg1 hΔ36 hy.2.2, ?_⟩, hy.2.2⟩
          simp only [grp, hlam y _ hy.2.1]
        have h1 := Set.ncard_le_ncard hsplit (Set.toFinite _)
        rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), Set.ncard_coe_finset,
          ← deg_eq_ncard, hU z hu] at h1
        have h2 := Set.ncard_le_ncard (hsub z hz) (Set.toFinite _)
        rw [Set.ncard_image_of_injective _ Sum.inl_injective] at h2
        omega
      have hx := hd.2.1
      have hy := hd.2.2.1
      by_cases hux : part x = none
      · have hly : part y ≠ none := fun h => hnU ⟨hux, h⟩
        have := hcardU x hx hux
        have := hcard y hy
        have := hpend x hux y hly
        omega
      · by_cases huy : part y = none
        · have := hcardU y hy huy
          have := hcard x hx
          have := hpend y huy x hux
          omega
        · have := hcard x hx
          have := hcard y hy
          have := hlab4 x hux
          have := hlab4 y huy
          omega)
    (fun r a b hab hnab => by
      rcases hab with hab | hab
      · exact absurd hab hnab
      · exact closed_ex r a b hab)
  obtain ⟨g3, hg3, hp3⟩ := greedy_step (J := J2 G part lam Δ f) (J' := JS G part lam Δ f) J2_le hg2
    (by
      rintro a b hab hnab
      rcases a with x | l <;> rcases b with y | l'
      · have hnk : ¬ Kept G lam Δ x y := fun hk => hnab (Or.inl (Or.inl ⟨hab, hk⟩))
        have hd := Dr_of_not_kept (G := G) (lam := lam) (Δ := Δ) (show G.Adj x y from hab) hnk
        have hp2 : ¬ P2 G x y := fun h => hnab (Or.inr ⟨x, y, rfl, rfl, hd, h⟩)
        have e1 : {w | (JS G part lam Δ f).Adj (Sum.inl x) w}.ncard = G.degree x := by
          rw [nbr_JS_nQ hd.2.1, Set.ncard_image_of_injective _ Sum.inl_injective, deg_eq_ncard]
        have e2 : {w | (JS G part lam Δ f).Adj (Sum.inl y) w}.ncard = G.degree y := by
          rw [nbr_JS_nQ hd.2.2.1, Set.ncard_image_of_injective _ Sum.inl_injective, deg_eq_ncard]
        rw [e1, e2]
        simp only [P2, not_and_or, not_not] at hp2
        have := hdeg x
        have := hdeg y
        omega
      · exact absurd (Or.inl (Or.inl hab)) hnab
      · exact absurd (Or.inl (Or.inl hab)) hnab
      · exact absurd hab id)
    (fun r a b hab hnab => by
      rcases a with x | l <;> rcases b with y | l'
      · have hnk : ¬ Kept G lam Δ x y := fun hk => hnab (Or.inl (Or.inl ⟨hab, hk⟩))
        have hd := Dr_of_not_kept (G := G) (lam := lam) (Δ := Δ) (show G.Adj x y from hab) hnk
        simp only [partP, if_neg hd.2.1, if_neg hd.2.2.1, hd.2.2.2]
      · exact absurd (Or.inl (Or.inl hab)) hnab
      · exact absurd (Or.inl (Or.inl hab)) hnab
      · exact absurd hab id)
  refine ⟨rst g3, rst_col hg3, fun c r => ?_⟩
  have hc := cong hf hlam hU hg3 c r
  rw [hp3, hp2, hp1] at hc
  have hgd := (hgood c).2 r
  have hsum := sum_add_distrib (s := univ.filter (fun i => RepairD.rep (MkC G lam Δ) i = r))
    (f := fun i => cnt G (rst g3) c (fun v => part v = some i)) (g := p)
  rw [hsum]
  unfold pP at hgd
  change (cnt (JP G part lam Δ f) g'' c (fun a => partP G part lam Δ f a = some r) +
    ((∑ i ∈ univ.filter (fun i => RepairD.rep (MkC G lam Δ) i = r), p i) +
      (univ.filter fun v => Chg G part lam Δ v ∧ grp G lam Δ v = r).card)) % 2 = 0 at hgd
  omega
end Post2
section Main
variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {part : V → Option (Fin 4)} {lam : V → Fin 4} {Δ : ℕ}
theorem merge_main (hR : RepairD.R2r4) (hlam : ∀ v l, part v = some l → lam v = l)
    (hU : ∀ u, part u = none → G.degree u = Δ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (hlab4 : ∀ v, part v ≠ none → 4 * G.degree v ≤ Δ)
    (hUc : 4 * (univ.filter fun u => part u = none).card ≤ Δ)
    (hpend : ∀ u, part u = none → ∀ y, part y ≠ none →
      G.degree y ≤ (univ.filter fun w => G.Adj u w ∧ part w = some (lam u) ∧ G.degree w = 1).card)
    (hΔ : 48 * MarkC.C * 2 ^ 70 ≤ Δ) {p : Fin 4 → ℕ}
    (h6 : ∀ i, (∑ v, if part v = some i then G.degree v else 0) % 2 = Δ * p i % 2)
    (hco : CutOdd Δ G part p) (hce : CutEven Δ G part p) (hnear : Near Δ G part p) :
    ∃ g : V → V → Fin Δ, Col G g ∧ MergedGood G part (MkC G lam Δ) p g := by
  have hC1 : 1 ≤ MarkC.C := MarkC.hC
  obtain ⟨f, hf, hbad⟩ := hnear
  obtain ⟨hcolP, hbadP⟩ := near_JP (lam := lam) hf hlam hU hbad
  have h51 : 2 ^ 51 ≤ Δ := by norm_num at hΔ ⊢; omega
  obtain ⟨g'', hg'', hgood⟩ := hR Δ h51 (VS G part lam Δ f) (JP G part lam Δ f) (partP G part lam Δ f)
    (pP G part lam Δ p) hyp1_JP (hyp2_JP hf hU) (hyp3_JP hΔ) (hyp4_JP hΔ) (hyp5_JP hΔ hdeg hf hU)
    (hyp6_JP hf hlam hU h6) ⟨fS f, hcolP, hbadP⟩ (cutOdd_JP hf hlam hU hlab4 hco hce)
    (cutEven_JP hf hlam hU hlab4 hΔ hco hce)
  exact post_repair hf hlam hU hdeg hlab4 hUc hpend hΔ hg'' hgood
end Main
end
end OverfullExplicit.Leaves.RepairA.MrgC
end
section
namespace OverfullExplicit.Leaves.RepairA
open Finset Classical
open OverfullExplicit.Leaves.B1.B1
open OverfullExplicit.Leaves.Repair
open OverfullExplicit.Leaves.Repair.RepairD (cnt Good Near CutOdd CutEven deg_eq_ncard
  card_filter_eq_ncard ncard_cov cov_of_deg sum_cnt)
noncomputable section
section MainC
variable {W : Type} [Fintype W] {J : SimpleGraph W} [DecidableRel J.Adj]
  {part : W → Option (Fin 4)}
set_option maxHeartbeats 4000000 in
theorem repairRectC (hR : RepairD.R2r4) (C a b Δ₁ : ℕ) (hC : 1 ≤ C) (hΔ₁ : 48 * C * 2 ^ 70 ≤ Δ₁)
    {uU lL eE : ℝ} (hl0 : 0 ≤ lL) (he0 : 0 ≤ eE)
    (hu : uU ≤ 1 / 6) (hl : lL ≤ 1 / 4) (he : eE ≤ 1 / 4)
    (hH : lL + 2 * eE + 1 / 100 ≤ (1 - uU) / 4)
    (hhelp : ∀ Δ L U : ℕ, Δ₁ ≤ Δ → Δ ≤ 4 * L + U → (U : ℝ) ≤ uU * Δ → b * Δ + 3 * a ≤ a * L)
    (hab1 : ∀ Δ : ℕ, Δ₁ ≤ Δ → 4 * b * Δ + 12 * a ≤ 3 * a * Δ)
    (hab2 : ∀ Δ : ℕ, Δ₁ ≤ Δ → 2 * b * Δ + 6 * a ≤ a * Δ)
    (hchain : ∀ Δ : ℕ, Δ₁ ≤ Δ → ∀ T0 T1 T2 T3 : ℕ, b * T0 ≤ a * (2 * T1 + 12 * Δ) →
      b * T1 ≤ a * (4 * T2 + 13 * Δ) → b * T2 ≤ a * (2 * T3 + 12 * Δ) →
      b * T3 ≤ a * (13 * Δ) → C * Δ ≤ 2 * T0 + 2 * Δ + 102 → False) :
    RepairRect uU lL eE Δ₁ := by
  letI : MarkC := ⟨C, a, b, hC⟩
  intro Δ hΔ₀ W _ J _ part p col cov good h1 h2 h3 h4 h5 h6 hnear hco hce
  have hΔ : 48 * MarkC.C * 2 ^ 70 ≤ Δ := hΔ₁.trans hΔ₀
  have hΔr : (48 * 2 ^ 70 : ℝ) ≤ Δ := by
    have : 48 * 2 ^ 70 ≤ Δ := le_trans (by change 48 * 1 * 2 ^ 70 ≤ 48 * C * 2 ^ 70; gcongr) hΔ
    exact_mod_cast this
  have hΔpos : (0 : ℝ) < Δ := by linarith
  have hΔ1000 : 1000 ≤ Δ := by
    have : 48 * 2 ^ 70 ≤ Δ := le_trans (by change 48 * 1 * 2 ^ 70 ≤ 48 * C * 2 ^ 70; gcongr) hΔ
    norm_num at this ⊢; omega
  set U := univ.filter fun u : W => part u = none with hUdef
  have hUn : ({u | part u = none}.ncard : ℝ) = U.card := by
    have : {u | part u = none}.ncard = U.card := by
      rw [hUdef, ← Set.ncard_coe_finset]; congr 1; ext; simp
    rw [this]
  have hUr : (U.card : ℝ) ≤ uU * Δ := by rw [← hUn]; exact h3
  have hU6 : 6 * U.card ≤ Δ := by
    have : (6 * U.card : ℝ) ≤ Δ := by nlinarith
    exact_mod_cast this
  have hlab4 : ∀ v, part v ≠ none → 4 * J.degree v ≤ Δ := by
    intro v hv
    have := h4 v hv
    have : (4 * J.degree v : ℝ) ≤ Δ := by nlinarith
    exact_mod_cast this
  have hE4 : 4 * J.edgeFinset.card ≤ Δ ^ 2 := by
    have : (4 * J.edgeFinset.card : ℝ) ≤ (Δ : ℝ) ^ 2 := by nlinarith [sq_nonneg (Δ : ℝ)]
    exact_mod_cast this
  have hdegJ : ∀ v, J.degree v ≤ Δ := by
    intro v
    by_cases hv : part v = none
    · rw [h2 v hv]
    · have := hlab4 v hv; omega
  set dm : ℕ := ⌊lL * Δ⌋₊ + 1 with hdm
  set K : ℕ := ⌊2 * eE * Δ + 50⌋₊ with hK
  have hdmle : ∀ v, part v ≠ none → J.degree v ≤ dm := fun v hv =>
    (Nat.le_floor (h4 v hv)).trans (Nat.le_succ _)
  have hnum : 4 * (dm + K) + U.card ≤ Δ := by
    have e1 : (⌊lL * Δ⌋₊ : ℝ) ≤ lL * Δ := Nat.floor_le (by positivity)
    have e2 : (K : ℝ) ≤ 2 * eE * Δ + 50 := Nat.floor_le (by positivity)
    have : (4 * (dm + K) + U.card : ℝ) ≤ Δ := by
      have hdmr : (dm : ℝ) = ⌊lL * Δ⌋₊ + 1 := by simp [hdm]
      rw [hdmr]
      nlinarith
    exact_mod_cast this
  have hlnk : ∀ u, part u = none → Δ ≤ 4 * lnk J part u (home J part u) + U.card := by
    intro u hu
    have h := home_big (J := J) (part := part) (u := u)
    have e : J.degree u = Δ := h2 u hu
    calc Δ = J.degree u := e.symm
      _ ≤ _ := by convert h using 2
  set L := Lh J part with hL
  have hLs := Lh_spec (J := J) (part := part)
  set G := Det.JdL J L
  set ptd := Det.partdL part L
  set lm := lamd J part
  have hlam : ∀ a l, ptd a = some l → lm a = l := lamd_spec
  have hUd : ∀ a, ptd a = none → G.degree a = Δ := Det.hyp2_d J part L hLs h2
  have hdegd : ∀ a, G.degree a ≤ Δ := by
    intro a
    rcases a with v | e
    · exact (Det.deg_le_inl J part L hLs v).trans (hdegJ v)
    · rw [Det.deg_inr J part L hLs e]; omega
  have hlab4d : ∀ a, ptd a ≠ none → 4 * G.degree a ≤ Δ := by
    intro a ha
    rcases a with v | e
    · exact (Nat.mul_le_mul_left 4 (Det.deg_le_inl J part L hLs v)).trans (hlab4 v ha)
    · rw [Det.deg_inr J part L hLs e]; omega
  have hlabdm : ∀ a, ptd a ≠ none → G.degree a ≤ dm := by
    intro a ha
    rcases a with v | e
    · exact (Det.deg_le_inl J part L hLs v).trans (hdmle v ha)
    · rw [Det.deg_inr J part L hLs e]; omega
  have hUcard : (univ.filter fun a => ptd a = none).card = U.card := by
    apply card_bij (fun a _ => match a with | Sum.inl v => v | Sum.inr e => e.1.1)
    · intro a ha
      rcases a with v | e
      · have ha' : part v = none := by simpa [ptd, Det.partdL] using ha
        simpa [hUdef] using ha'
      · exfalso; simp only [mem_filter, mem_univ, true_and] at ha
        exact Det.partd_inr_ne J part L hLs e ha
    · intro a ha b hb h
      rcases a with v | e <;> rcases b with v' | e'
      · simp only at h; rw [h]
      all_goals exfalso
      all_goals simp only [mem_filter, mem_univ, true_and] at ha hb
      · exact Det.partd_inr_ne J part L hLs e' hb
      · exact Det.partd_inr_ne J part L hLs e ha
      · exact Det.partd_inr_ne J part L hLs e ha
    · intro v hv
      have hv' : part v = none := by simpa [hUdef] using hv
      exact ⟨Sum.inl v, by simpa [ptd, Det.partdL] using hv', rfl⟩
  have hUcd : 4 * (univ.filter fun a => ptd a = none).card ≤ Δ := by rw [hUcard]; omega
  have hpendd : ∀ a, ptd a = none → ∀ y, ptd y ≠ none →
      G.degree y ≤ (univ.filter fun w => G.Adj a w ∧ ptd w = some (lm a) ∧ G.degree w = 1).card := by
    intro a ha y hy
    rcases a with u | e
    · have hu : part u = none := ha
      refine (hlabdm y hy).trans (le_trans ?_ (card_pend hu))
      have := hlnk u hu
      omega
    · exact absurd ha (Det.partd_inr_ne J part L hLs e)
  have hco' : CutOdd Δ J part p := hco
  have hce' : CutEven Δ J part p := hce
  have hnear' : Near Δ J part p := hnear
  have h6d := Det.hyp6_d J part L hLs p h6
  obtain ⟨g, hg, hm⟩ := MrgC.merge_main hR hlam hUd hdegd hlab4d hUcd hpendd hΔ h6d
    (Det.cutOdd_d J part L hLs p hco') (Det.cutEven_d J part L hLs p hce')
    (Det.near_d J part L hLs p hnear')
  have hpriv : ∀ a, ptd a = none → Δ + 15 ≤ 5 * (univ.filter (Priv G ptd lm a)).card := by
    intro a ha
    rcases a with u | e
    · have hu : part u = none := ha
      have h1 : lnk J part u (home J part u) ≤ (univ.filter (Priv G ptd lm (Sum.inl u))).card :=
        card_priv hu
      have h2 := hlnk u hu
      omega
    · exact absurd ha (Det.partd_inr_ne J part L hLs e)
  have hSw0 : SwHyp G ptd lm Δ := ⟨hUd, hdegd, hlam, hlab4d, hpriv, by omega⟩
  have hhelpd : HelpHyp G ptd lm Δ MarkC.a MarkC.b := by
    intro a' ha'
    rcases a' with u | e
    · have hu : part u = none := ha'
      have h1 : lnk J part u (home J part u) ≤ (univ.filter (Priv G ptd lm (Sum.inl u))).card :=
        card_priv hu
      have h2 := hhelp Δ _ _ hΔ₀ (hlnk u hu) hUr
      exact h2.trans (Nat.mul_le_mul_left _ h1)
    · exact absurd ha' (Det.partd_inr_ne J part L hLs e)
  have hSw : SwHypC G ptd lm Δ := ⟨hSw0, hhelpd, hab1 Δ hΔ₀, hab2 Δ hΔ₀, hchain Δ hΔ₀⟩
  have hEd : 4 * G.edgeFinset.card ≤ Δ ^ 2 := by
    rw [Det.hyp5_d J part L hLs]; exact hE4
  obtain ⟨g', hg', hgood'⟩ := fix_fineC hSw hEd hUcd p h6d hg hm
  obtain ⟨g'', hg'', hpar'', hbal⟩ := balance ptd hg' (G := G)
  have hsz : ∀ c, {a | Cov G g'' c a}.ncard ≤ K := by
    intro c
    have h1 := covn_le_avg hg'' hbal c
    rw [Det.hyp5_d J part L hLs] at h1
    apply Nat.le_floor
    have h1r : (Δ : ℝ) * covn G g'' c ≤ 2 * J.edgeFinset.card + 50 * Δ := by exact_mod_cast h1
    have : (covn G g'' c : ℝ) ≤ 2 * eE * Δ + 50 := by
      rw [← mul_le_mul_iff_of_pos_left hΔpos]
      nlinarith
    exact this
  have hk : ∀ u, part u = none → dm + K ≤ (univ.filter fun w => (u, w) ∈ L).card := by
    intro u hu
    rw [card_links u hu]
    have := hlnk u hu
    omega
  obtain ⟨f, hf, hcnt⟩ := Det.reattach_all hLs Lh_same hg'' K dm hsz hdmle hk
  refine ⟨f, hf, fun c => ⟨fun u hu => cov_of_deg J hf (h2 u hu) c, fun i => ?_⟩⟩
  show (cnt J f c (fun v => part v = some i) + p i) % 2 = 0
  rw [hcnt c i, Nat.add_mod]
  change (cnt G g'' c (fun a => ptd a = some i) % 2 + p i % 2) % 2 = 0
  rw [hpar'' c i, ← Nat.add_mod]
  exact hgood' c i
theorem repairRect_P3 (hR : RepairD.R2r4) {uU lL eE : ℝ} (hl0 : 0 ≤ lL) (he0 : 0 ≤ eE)
    (hu : uU ≤ 39 / 1000) (hl : lL ≤ 1 / 4) (he : eE ≤ 1 / 4)
    (hH : lL + 2 * eE + 1 / 100 ≤ (1 - uU) / 4) :
    RepairRect uU lL eE (48 * 150000 * 2 ^ 70) := by
  refine repairRectC hR 150000 25 6 _ (by norm_num) le_rfl hl0 he0 (by linarith) hl he hH ?_ ?_ ?_ ?_
  · intro Δ L U hΔ h1 h2
    have hΔr : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
    have h6 : (1000 * U : ℝ) ≤ 39 * Δ := by nlinarith
    have h6' : 1000 * U ≤ 39 * Δ := by exact_mod_cast h6
    norm_num at hΔ; omega
  · intro Δ hΔ; norm_num at hΔ; omega
  · intro Δ hΔ; norm_num at hΔ; omega
  · intro Δ hΔ T0 T1 T2 T3 h1 h2 h3 h4 h5
    norm_num at hΔ; omega
end MainC
end
end OverfullExplicit.Leaves.RepairA
end

theorem OMA.solution : OMA.R_wp_1_factorization_conjecture_R2_H2_R2_H2_R1_H1_R1.H3 := by
  intro hR
  have hR' : OverfullExplicit.Leaves.Repair.RepairD.R2r4 := by
    intro D hD W _ J _ a p α col cov good h1 h2 h3 h4 h5 h6 hn h7 h8
    refine hR D hD W J a p (fun x y hxy => ?_) h2 h3 h4 h5 h6 hn ?_
    · rcases h1 x y hxy with h | h | h
      · exact Or.inl h
      · by_cases hx : a x = none
        · exact Or.inl hx
        · exact Or.inr (fun e => hx (e.trans h))
      · exact Or.inr h
    · intro S I r hSI hp d
      split_ifs with hr
      · subst hr; exact h7 S I hSI hp
      · have h0 : r = 0 := by omega
        subst h0; exact h8 S I hSI hp
  have hP := OverfullExplicit.Leaves.RepairA.repairRect_P3 hR' (uU := 0.03) (lL := 0.13) (eE := 0.033)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro D hD W _ J _ a p x col cv gd h1 h2 h3 h4 h5 h6 h7 h8
  refine hP D (le_trans (by norm_num) hD) W J a p (fun x y hxy => ?_) h2 h3 h4 h5 h6 h7 ?_ ?_
  · rcases h1 x y hxy with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · intro S I hSI d hp
    have := h8 S I 1 hSI hp
    simpa only [↓reduceIte] using this
  · intro S I hSI d hp
    have := h8 S I 0 hSI hp
    simpa only [zero_ne_one, ↓reduceIte] using this
