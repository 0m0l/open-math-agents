import OMAReductions.R_wp_overfull_conjecture_R3_H1_R1_H2_R1
import Mathlib
/-
Proof of step `wp-overfull-conjecture.R3.H1.R1.H2.R1.H3`: the assembly step (H3) of its parent reduction.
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
def Jn (y z : X) : Prop := ℓ y = ℓ z ∧ (sg (ℓ y) → σ y + σ z = 0)
structure OT (T : Finset X) (x : ℕ → X) (m : ℕ) : Prop where
  mem : ∀ j < m, x j ∈ T
  dist : ∀ j < m, ∀ j' < m, j ≠ j' → x j ≠ x j' ∧ x j ≠ ι (x j')
  chain : ∀ j, j + 1 < m → Jn ℓ σ sg (ι (x j)) (x (j + 1))
structure Good (T : Finset X) : Prop where
  cl : ∀ x ∈ T, ι x ∈ T
  inv : ∀ x ∈ T, ι (ι x) = x
  ne : ∀ x ∈ T, ι x ≠ x
  sgn : ∀ x ∈ T, sg (ℓ x) → σ x = 1 ∨ σ x = -1
def Bal (T : Finset X) : Prop :=
  (∀ o, Even (T.filter (fun z => ℓ z = o)).card) ∧
  ∀ o, sg o → ∑ z ∈ T.filter (fun z => ℓ z = o), σ z = 0
def Used (x : ℕ → X) (m : ℕ) : Finset X :=
  (range m).image x ∪ (range m).image (fun j => ι (x j))
variable {ι ℓ σ sg}
omit [DecidableEq Λ] in
lemma used_sum {T : Finset X} (hG : Good ι ℓ σ sg T) {x : ℕ → X} {m : ℕ}
    (ot : OT ι ℓ σ sg T x m) {M : Type*} [AddCommMonoid M] (g : X → M) :
    ∑ z ∈ Used ι x m, g z = ∑ j ∈ range m, (g (x j) + g (ι (x j))) := by
  unfold Used
  rw [sum_union, sum_image, sum_image, sum_add_distrib]
  · intro j hj j' hj' h
    by_contra hne
    have h1 := ot.dist j (by simpa using hj) j' (by simpa using hj') hne
    apply h1.1
    have := congrArg ι h
    simpa [hG.inv _ (ot.mem j (by simpa using hj)), hG.inv _ (ot.mem j' (by simpa using hj'))] using this
  · intro j hj j' hj' h
    by_contra hne
    exact (ot.dist j (by simpa using hj) j' (by simpa using hj') hne).1 h
  · rw [Finset.disjoint_left]
    intro z hz hz'
    simp only [mem_image, mem_range] at hz hz'
    obtain ⟨j, hj, rfl⟩ := hz
    obtain ⟨j', hj', hjj⟩ := hz'
    by_cases h : j = j'
    · subst h
      exact hG.ne _ (ot.mem j hj) hjj
    · exact (ot.dist j hj j' hj' h).2 hjj.symm
omit [DecidableEq Λ] in
lemma used_sub {T : Finset X} (hG : Good ι ℓ σ sg T) {x : ℕ → X} {m : ℕ}
    (ot : OT ι ℓ σ sg T x m) : Used ι x m ⊆ T := by
  intro z hz
  simp only [Used, mem_union, mem_image, mem_range] at hz
  rcases hz with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact ot.mem j hj
  · exact hG.cl _ (ot.mem j hj)
lemma step {T : Finset X} (hG : Good ι ℓ σ sg T) (hB : Bal ℓ σ sg T) {x : ℕ → X} {m : ℕ}
    (ot : OT ι ℓ σ sg T x m) (hm : 1 ≤ m) :
    Jn ℓ σ sg (ι (x (m - 1))) (x 0) ∨
      ∃ z ∈ T, z ∉ Used ι x m ∧ Jn ℓ σ sg (ι (x (m - 1))) z := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  by_contra hcon
  push Not at hcon
  obtain ⟨hcl, hext⟩ := hcon
  have hxm : x m' ∈ T := ot.mem m' (by omega)
  have hyT : ι (x m') ∈ T := hG.cl _ hxm
  have hx0 : x 0 ∈ T := ot.mem 0 (by omega)
  have hsub := used_sub hG ot
  have hdecomp : ∀ (g : X → ℤ), ∑ z ∈ T, g z =
      ∑ z ∈ Used ι x (m' + 1), g z + ∑ z ∈ T \ Used ι x (m' + 1), g z := by
    intro g
    rw [add_comm, sum_sdiff hsub]
  have hused : ∀ g : X → ℤ, ∑ z ∈ Used ι x (m' + 1), g z =
      g (x 0) + ∑ j ∈ range m', (g (x (j + 1)) + g (ι (x j))) + g (ι (x m')) := by
    intro g
    rw [used_sum hG ot, sum_add_distrib, sum_range_succ' (fun j => g (x j)) m',
      sum_range_succ (fun j => g (ι (x j))) m', sum_add_distrib]
    ring
  set y := ι (x m') with hy
  set o := ℓ y with ho
  by_cases hsg : sg o
  ·
    set g : X → ℤ := fun z => if ℓ z = o then σ z else 0 with hg
    have hnet : ∑ z ∈ T, g z = 0 := by
      simp only [hg]
      rw [← sum_filter]
      exact hB.2 o hsg
    have hσy : σ y = 1 ∨ σ y = -1 := hG.sgn y hyT hsg
    have hrem : ∑ z ∈ T \ Used ι x (m' + 1), g z =
        σ y * (((T \ Used ι x (m' + 1)).filter (fun z => ℓ z = o)).card : ℤ) := by
      have : ∀ z ∈ T \ Used ι x (m' + 1), g z = if ℓ z = o then σ y else 0 := by
        intro z hz
        rw [mem_sdiff] at hz
        simp only [hg]
        by_cases hzo : ℓ z = o
        · simp only [hzo, if_true]
          have hn := hext z hz.1 hz.2
          have hσz : σ z = 1 ∨ σ z = -1 := hG.sgn z hz.1 (by rw [hzo]; exact hsg)
          have : ¬ (σ y + σ z = 0) := by
            intro h0
            apply hn
            exact ⟨by rw [← ho, hzo], fun _ => h0⟩
          rcases hσy with h | h <;> rcases hσz with h' | h' <;> simp_all
        · simp [hzo]
      rw [sum_congr rfl this, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    have hpair : ∀ j ∈ range m', g (x (j + 1)) + g (ι (x j)) = 0 := by
      intro j hj
      rw [mem_range] at hj
      obtain ⟨hl, hs⟩ := ot.chain j (by omega)
      simp only [hg]
      by_cases h : ℓ (ι (x j)) = o
      · have h2 : ℓ (x (j + 1)) = o := by rw [← hl]; exact h
        simp only [h, h2, if_true]
        have := hs (by rw [h]; exact hsg)
        linarith
      · have h2 : ¬ ℓ (x (j + 1)) = o := by rw [← hl]; exact h
        simp [h, h2]
    have heq := hdecomp g
    rw [hnet, hrem, hused g, sum_eq_zero hpair] at heq
    have hgy : g y = σ y := by simp only [hg]; exact if_pos ho.symm
    rw [hgy] at heq
    have hc : (0 : ℤ) ≤ (((T \ Used ι x (m' + 1)).filter (fun z => ℓ z = o)).card : ℤ) := Int.natCast_nonneg _
    generalize (((T \ Used ι x (m' + 1)).filter (fun z => ℓ z = o)).card : ℤ) = c at heq hc
    by_cases h0 : ℓ (x 0) = o
    · have hσx : σ (x 0) = 1 ∨ σ (x 0) = -1 := hG.sgn _ hx0 (by rw [h0]; exact hsg)
      apply hcl
      refine ⟨by rw [← ho, h0], fun _ => ?_⟩
      simp only [hg, h0, if_true] at heq
      rcases hσy with h | h <;> rcases hσx with h' | h' <;> rw [h, h'] at heq <;> rw [h, h'] <;>
        nlinarith
    · simp only [hg, h0, if_false] at heq
      rcases hσy with h | h <;> rw [h] at heq <;> nlinarith
  ·
    set g : X → ℤ := fun z => if ℓ z = o then 1 else 0 with hg
    have hev : Even (∑ z ∈ T, g z) := by
      have := (hB.1 o)
      have h2 : ∑ z ∈ T, g z = ((T.filter (fun z => ℓ z = o)).card : ℤ) := by
        simp only [hg, Finset.sum_boole]
      rw [h2]
      exact_mod_cast this
    have hrem : ∑ z ∈ T \ Used ι x (m' + 1), g z = 0 := by
      apply sum_eq_zero
      intro z hz
      rw [mem_sdiff] at hz
      simp only [hg]
      by_cases hzo : ℓ z = o
      · exfalso
        exact hext z hz.1 hz.2 ⟨by rw [← ho, hzo], fun h => absurd h hsg⟩
      · simp [hzo]
    have hpair : ∀ j ∈ range m', g (x (j + 1)) + g (ι (x j)) = 2 * g (ι (x j)) := by
      intro j hj
      rw [mem_range] at hj
      obtain ⟨hl, hs⟩ := ot.chain j (by omega)
      simp only [hg, ← hl]
      split_ifs <;> simp
    have hgy : g y = 1 := by simp only [hg]; exact if_pos ho.symm
    have hg0 : g (x 0) = 0 ∨ g (x 0) = 1 := by
      simp only [hg]; split_ifs <;> simp
    have heq := hdecomp g
    rw [hrem, hused g, sum_congr rfl hpair, ← mul_sum, hgy] at heq
    rw [add_zero] at heq
    rw [heq] at hev
    obtain ⟨r, hr⟩ := hev
    have h0 : g (x 0) = 1 := by
      rcases hg0 with h | h
      · exfalso; rw [h] at hr; omega
      · exact h
    have h0' : ℓ (x 0) = o := by
      by_contra hne
      simp [hg, hne] at h0
    apply hcl
    exact ⟨by rw [← ho, h0'], fun h => absurd h hsg⟩
def CT (ι : X → X) (ℓ : X → Λ) (σ : X → ℤ) (sg : Λ → Prop) (T : Finset X) (x : ℕ → X) (m : ℕ) : Prop :=
  OT ι ℓ σ sg T x m ∧ 1 ≤ m ∧ Jn ℓ σ sg (ι (x (m - 1))) (x 0)
lemma exists_closed {T : Finset X} (hG : Good ι ℓ σ sg T) (hB : Bal ℓ σ sg T)
    (hne : T.Nonempty) : ∃ x m, CT ι ℓ σ sg T x m := by
  obtain ⟨z0, hz0⟩ := hne
  have key : ∀ r, ∀ (x : ℕ → X) (m : ℕ), (T \ Used ι x m).card = r → OT ι ℓ σ sg T x m → 1 ≤ m →
      ∃ x m, CT ι ℓ σ sg T x m := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro x m hr ot hm
      rcases step hG hB ot hm with h | ⟨z, hzT, hzU, hj⟩
      · exact ⟨x, m, ot, hm, h⟩
      · set x' : ℕ → X := fun j => if j = m then z else x j with hx'
        have hx'm : x' m = z := by simp [hx']
        have hx'lt : ∀ j, j < m → x' j = x j := by
          intro j hj; simp [hx', Nat.ne_of_lt hj]
        have hzι : ι z ∈ T := hG.cl z hzT
        have ot' : OT ι ℓ σ sg T x' (m + 1) := by
          refine ⟨?_, ?_, ?_⟩
          · intro j hj
            by_cases h : j = m
            · subst h; rw [hx'm]; exact hzT
            · rw [hx'lt j (by omega)]; exact ot.mem j (by omega)
          · intro j hj j' hj' hne
            by_cases h1 : j = m
            · subst h1
              have h2 : j' < j := by omega
              rw [hx'm, hx'lt j' h2]
              constructor
              · intro h; apply hzU
                simp only [Used, mem_union, mem_image, mem_range]
                exact Or.inl ⟨j', h2, h.symm⟩
              · intro h; apply hzU
                simp only [Used, mem_union, mem_image, mem_range]
                exact Or.inr ⟨j', h2, h.symm⟩
            · by_cases h2 : j' = m
              · subst h2
                have h1' : j < j' := by omega
                rw [hx'm, hx'lt j h1']
                constructor
                · intro h; apply hzU
                  simp only [Used, mem_union, mem_image, mem_range]
                  exact Or.inl ⟨j, h1', h⟩
                · intro h; apply hzU
                  simp only [Used, mem_union, mem_image, mem_range]
                  refine Or.inr ⟨j, h1', ?_⟩
                  have := congrArg ι h
                  rw [hG.inv _ hzT] at this
                  exact this
              · rw [hx'lt j (by omega), hx'lt j' (by omega)]
                exact ot.dist j (by omega) j' (by omega) hne
          · intro j hjj
            by_cases h : j + 1 = m
            · have hj' : j = m - 1 := by omega
              subst hj'
              rw [hx'lt (m - 1) (by omega), h, hx'm]
              exact hj
            · rw [hx'lt j (by omega), hx'lt (j + 1) (by omega)]
              exact ot.chain j (by omega)
        have hsub1 : Used ι x m ⊆ Used ι x' (m + 1) := by
          intro w hw
          simp only [Used, mem_union, mem_image, mem_range] at hw ⊢
          rcases hw with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
          · exact Or.inl ⟨j, by omega, hx'lt j hj⟩
          · exact Or.inr ⟨j, by omega, by rw [hx'lt j hj]⟩
        have hz' : z ∈ Used ι x' (m + 1) := by
          simp only [Used, mem_union, mem_image, mem_range]
          exact Or.inl ⟨m, by omega, hx'm⟩
        have hlt : (T \ Used ι x' (m + 1)).card < r := by
          rw [← hr]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset (sdiff_subset_sdiff (subset_refl T) hsub1)]
          exact ⟨z, by simp [hzT, hzU], by simp [hz']⟩
        exact ih _ hlt x' (m + 1) rfl ot' (by omega)
  exact key _ (fun _ => z0) 1 rfl
    ⟨fun j hj => by simpa using hz0, fun j hj j' hj' h => by omega, fun j hj => by omega⟩ le_rfl
lemma cyc_sum {T : Finset X} {x : ℕ → X} {m : ℕ} (ct : CT ι ℓ σ sg T x m)
    (Φ Ψ : X → ℤ) (h : ∀ y z, Jn ℓ σ sg y z → Φ z = Ψ y) :
    ∑ j ∈ range m, Φ (x j) = ∑ j ∈ range m, Ψ (ι (x j)) := by
  obtain ⟨ot, hm, hcl⟩ := ct
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hcl
  rw [sum_range_succ' (fun j => Φ (x j)) m', sum_range_succ (fun j => Ψ (ι (x j))) m']
  have : ∑ j ∈ range m', Φ (x (j + 1)) = ∑ j ∈ range m', Ψ (ι (x j)) := by
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    exact h _ _ (ot.chain j (by omega))
  rw [this, h _ _ hcl]
lemma shortcut {T : Finset X} {x : ℕ → X} {m : ℕ} (ct : CT ι ℓ σ sg T x m) {p q : ℕ}
    (hpq : p < q) (hq : q < m) (hl : ℓ (ι (x p)) = ℓ (ι (x q)))
    (hs : sg (ℓ (ι (x p))) → σ (ι (x p)) = σ (ι (x q))) :
    CT ι ℓ σ sg T (fun t => x (p + 1 + t)) (q - p) := by
  obtain ⟨ot, hm, hcl⟩ := ct
  refine ⟨⟨?_, ?_, ?_⟩, by omega, ?_⟩
  · intro j hj; exact ot.mem _ (by omega)
  · intro j hj j' hj' hne
    exact ot.dist _ (by omega) _ (by omega) (by omega)
  · intro j hj
    have := ot.chain (p + 1 + j) (by omega)
    simpa [add_assoc] using this
  · have hc := ot.chain p (by omega)
    have hqq : p + 1 + (q - p - 1) = q := by omega
    simp only [hqq]
    obtain ⟨hl1, hs1⟩ := hc
    refine ⟨by rw [← hl1]; exact hl.symm, fun hsg => ?_⟩
    have h2 := hs1 (by rw [hl]; exact hsg)
    have h3 := hs (by rw [hl]; exact hsg)
    linarith
lemma visit_inj {T : Finset X} {x : ℕ → X} {m : ℕ} (ct : CT ι ℓ σ sg T x m)
    (hmin : ∀ x' m', CT ι ℓ σ sg T x' m' → m ≤ m') {p q : ℕ} (hpq : p < q) (hq : q < m)
    (hl : ℓ (ι (x p)) = ℓ (ι (x q)))
    (hs : sg (ℓ (ι (x p))) → σ (ι (x p)) = σ (ι (x q))) : False := by
  have h := hmin _ _ (shortcut ct hpq hq hl hs)
  omega
lemma min_closed {T : Finset X} (hG : Good ι ℓ σ sg T) (hB : Bal ℓ σ sg T)
    (hne : T.Nonempty) :
    ∃ x m, CT ι ℓ σ sg T x m ∧ ∀ x' m', CT ι ℓ σ sg T x' m' → m ≤ m' := by
  classical
  obtain ⟨x, m, h⟩ := exists_closed hG hB hne
  have hex : ∃ m, ∃ x, CT ι ℓ σ sg T x m := ⟨m, x, h⟩
  obtain ⟨x, hx⟩ := Nat.find_spec hex
  exact ⟨x, Nat.find hex, hx, fun x' m' h' => Nat.find_min' hex ⟨x', h'⟩⟩
lemma extraction [DecidablePred sg] {T : Finset X} (hG : Good ι ℓ σ sg T) (hB : Bal ℓ σ sg T)
    (hne : T.Nonempty) :
    ∃ P ⊆ T, P.Nonempty ∧ (∀ z ∈ P, ι z ∈ P) ∧ Bal ℓ σ sg P ∧
      ∀ o, (P.filter (fun z => ℓ z = o)).card ≤ if sg o then 4 else 2 := by
  obtain ⟨x, m, ct, hmin⟩ := min_closed hG hB hne
  have ot := ct.1
  have hm : 1 ≤ m := ct.2.1
  have hcount : ∀ o, (((Used ι x m).filter (fun z => ℓ z = o)).card : ℤ) =
      2 * ∑ j ∈ range m, (if ℓ (ι (x j)) = o then (1 : ℤ) else 0) := by
    intro o
    rw [← Finset.sum_boole, used_sum hG ot, sum_add_distrib,
      cyc_sum ct (fun z => if ℓ z = o then (1 : ℤ) else 0) (fun z => if ℓ z = o then (1 : ℤ) else 0)
        (fun y z h => by simp only [h.1]), two_mul]
  have hnet : ∀ o, sg o → ∑ z ∈ (Used ι x m).filter (fun z => ℓ z = o), σ z = 0 := by
    intro o hso
    rw [sum_filter, used_sum hG ot, sum_add_distrib]
    rw [cyc_sum ct (fun z => if ℓ z = o then σ z else 0) (fun z => -(if ℓ z = o then σ z else 0))
      (fun y z h => by
        obtain ⟨h1, h2⟩ := h
        by_cases hyo : ℓ y = o
        · have hzo : ℓ z = o := by rw [← h1]; exact hyo
          simp only [hyo, hzo, if_true]
          have := h2 (by rw [hyo]; exact hso)
          linarith
        · have hzo : ¬ ℓ z = o := by rw [← h1]; exact hyo
          simp [hyo, hzo]), sum_neg_distrib]
    ring
  have hVn : ∀ o, ((range m).filter (fun j => ℓ (ι (x j)) = o)).card =
      ∑ j ∈ range m, (if ℓ (ι (x j)) = o then 1 else 0) := by
    intro o; exact Finset.card_filter _ _
  have hV1 : ∀ o, ¬ sg o → ((range m).filter (fun j => ℓ (ι (x j)) = o)).card ≤ 1 := by
    intro o hso
    apply Finset.card_le_one.2
    intro a ha b hb
    simp only [mem_filter, mem_range] at ha hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact visit_inj ct hmin h hb.1 (by rw [ha.2, hb.2]) (fun hs => (hso (ha.2 ▸ hs)).elim)
    · exact visit_inj ct hmin h ha.1 (by rw [ha.2, hb.2]) (fun hs => (hso (hb.2 ▸ hs)).elim)
  have hV2 : ∀ o, sg o → ((range m).filter (fun j => ℓ (ι (x j)) = o)).card ≤ 2 := by
    intro o hso
    have h2 : ((range m).filter (fun j => ℓ (ι (x j)) = o)).card ≤ ({1, -1} : Finset ℤ).card := by
      apply Finset.card_le_card_of_injOn (fun j => σ (ι (x j)))
      · intro j hj
        simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hj
        have := hG.sgn (ι (x j)) (hG.cl _ (ot.mem j hj.1)) (by rw [hj.2]; exact hso)
        simpa using this
      · intro a ha b hb heq
        simp only [coe_filter, mem_range, Set.mem_setOf_eq] at ha hb
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact visit_inj ct hmin h hb.1 (by rw [ha.2, hb.2]) (fun _ => heq)
        · exact visit_inj ct hmin h ha.1 (by rw [ha.2, hb.2]) (fun _ => heq.symm)
    simpa using h2
  refine ⟨Used ι x m, used_sub hG ot, ⟨x 0, ?_⟩, ?_, ⟨?_, hnet⟩, ?_⟩
  · simp only [Used, mem_union, mem_image, mem_range]
    exact Or.inl ⟨0, by omega, rfl⟩
  · intro z hz
    simp only [Used, mem_union, mem_image, mem_range] at hz ⊢
    rcases hz with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · exact Or.inr ⟨j, hj, rfl⟩
    · exact Or.inl ⟨j, hj, (hG.inv _ (ot.mem j hj)).symm⟩
  · intro o
    have h := hcount o
    have h' : ((Used ι x m).filter (fun z => ℓ z = o)).card =
        2 * ((range m).filter (fun j => ℓ (ι (x j)) = o)).card := by
      rw [hVn]; exact_mod_cast h
    rw [h']
    exact ⟨_, by ring⟩
  · intro o
    have h := hcount o
    have h' : ((Used ι x m).filter (fun z => ℓ z = o)).card =
        2 * ((range m).filter (fun j => ℓ (ι (x j)) = o)).card := by
      rw [hVn]; exact_mod_cast h
    rw [h']
    by_cases hso : sg o
    · rw [if_pos hso]; have := hV2 o hso; omega
    · rw [if_neg hso]; have := hV1 o hso; omega
lemma good_sdiff {T P : Finset X} (hG : Good ι ℓ σ sg T) (hP : P ⊆ T) (hcl : ∀ z ∈ P, ι z ∈ P) :
    Good ι ℓ σ sg (T \ P) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [mem_sdiff] at hz ⊢
    refine ⟨hG.cl z hz.1, fun h => hz.2 ?_⟩
    have := hcl _ h
    rwa [hG.inv z hz.1] at this
  · intro z hz; exact hG.inv z (mem_sdiff.1 hz).1
  · intro z hz; exact hG.ne z (mem_sdiff.1 hz).1
  · intro z hz; exact hG.sgn z (mem_sdiff.1 hz).1
lemma bal_sdiff {T P : Finset X} (hB : Bal ℓ σ sg T) (hP : P ⊆ T) (hBP : Bal ℓ σ sg P) :
    Bal ℓ σ sg (T \ P) := by
  have hf : ∀ o, (T \ P).filter (fun z => ℓ z = o) = T.filter (fun z => ℓ z = o) \ P.filter (fun z => ℓ z = o) := by
    intro o; ext z; simp only [mem_filter, mem_sdiff]; tauto
  have hs : ∀ o, P.filter (fun z => ℓ z = o) ⊆ T.filter (fun z => ℓ z = o) := by
    intro o z hz; simp only [mem_filter] at hz ⊢; exact ⟨hP hz.1, hz.2⟩
  refine ⟨fun o => ?_, fun o hso => ?_⟩
  · rw [hf o, Finset.card_sdiff_of_subset (hs o)]
    obtain ⟨a, ha⟩ := hB.1 o
    obtain ⟨b, hb⟩ := hBP.1 o
    have := Finset.card_le_card (hs o)
    exact ⟨a - b, by omega⟩
  · have h1 := Finset.sum_sdiff (f := σ) (hs o)
    have h2 := hB.2 o hso
    have h3 := hBP.2 o hso
    rw [hf o]
    linarith
lemma exists_piece [DecidablePred sg] (w : X → ℤ) :
    ∀ n, ∀ T : Finset X, T.card = n → Good ι ℓ σ sg T → Bal ℓ σ sg T → 0 < ∑ z ∈ T, w z →
      ∃ P ⊆ T, (∀ z ∈ P, ι z ∈ P) ∧ Bal ℓ σ sg P ∧
        (∀ o, (P.filter (fun z => ℓ z = o)).card ≤ if sg o then 4 else 2) ∧ 0 < ∑ z ∈ P, w z := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hn hG hB hpos
    have hne : T.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      simp at hpos
    obtain ⟨P, hPT, hPne, hPcl, hPB, hPcnt⟩ := extraction hG hB hne
    by_cases hw : 0 < ∑ z ∈ P, w z
    · exact ⟨P, hPT, hPcl, hPB, hPcnt, hw⟩
    · have hsum : ∑ z ∈ T \ P, w z + ∑ z ∈ P, w z = ∑ z ∈ T, w z := Finset.sum_sdiff hPT
      have hlt : (T \ P).card < n := by
        rw [← hn]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
        obtain ⟨z, hz⟩ := hPne
        exact ⟨z, hPT hz, by simp [hz]⟩
      obtain ⟨Q, hQ, h1, h2, h3, h4⟩ :=
        ih _ hlt (T \ P) rfl (good_sdiff hG hPT hPcl) (bal_sdiff hB hPT hPB) (by linarith)
      exact ⟨Q, hQ.trans Finset.sdiff_subset, h1, h2, h3, h4⟩
lemma card_le_labels [DecidablePred sg] {P : Finset X} (L : Finset Λ) (hL : ∀ z ∈ P, ℓ z ∈ L)
    (hc : ∀ o, (P.filter (fun z => ℓ z = o)).card ≤ if sg o then 4 else 2) :
    P.card ≤ ∑ o ∈ L, (if sg o then 4 else 2) := by
  rw [Finset.card_eq_sum_card_fiberwise hL]
  exact Finset.sum_le_sum fun o _ => hc o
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
lemma sum_mod_card (S : Finset W) (f : W → ℤ) (h : ∀ v ∈ S, f v = 1 ∨ f v = -1) :
    (∑ v ∈ S, f v) % 2 = (S.card : ℤ) % 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha]
    have h1 := ih (fun v hv => h v (mem_insert_of_mem hv))
    have h2 := h a (mem_insert_self a s)
    push_cast
    omega
lemma sum_even_of_card_even (S : Finset W) (f : W → ℤ) (h : ∀ v ∈ S, f v = 1 ∨ f v = -1)
    (he : Even S.card) : (∑ v ∈ S, f v) % 2 = 0 := by
  rw [sum_mod_card S f h]
  obtain ⟨r, hr⟩ := he
  rw [hr]; push_cast; omega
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
structure Hyp (J : SimpleGraph W) (part : W → Option (Fin k)) (signed : Fin k → Bool)
    (sgn : W → ℤ) (f : W → W → Fin Δ) : Prop where
  sgn1 : ∀ v i, part v = some i → signed i = true → sgn v = 1 ∨ sgn v = -1
  parf : ∀ i c c', MM J f c (QP part i) (fun _ => 1) % 2 = MM J f c' (QP part i) (fun _ => 1) % 2
def SG (signed : Fin k → Bool) (Sg : Fin k → Prop) : Option (Fin k) → Prop :=
  fun o => ∃ i, o = some i ∧ signed i = true ∧ Sg i
variable {part : W → Option (Fin k)} {signed : Fin k → Bool} {sgn : W → ℤ} {d : Fin k → ℤ}
  {f g : W → W → Fin Δ} {a b : Fin Δ}
lemma ends_good (hc : Col J g) (hab : a ≠ b) (hH : Hyp J part signed sgn f) (Sg : Fin k → Prop) :
    Good (iota J g a b) part (fun v => eps J g a b v * sgn v) (SG signed Sg)
      (univ.filter (IsEnd J g a b)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact (iota_spec hc hab hx).2.1
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    exact iota_inv hc hab hx
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    exact (iota_spec hc hab hx).1
  · intro x hx hsg
    simp only [mem_filter, mem_univ, true_and] at hx
    obtain ⟨i, hi, hsi, _⟩ := hsg
    have h1 := eps_end hx
    have h2 := hH.sgn1 x i hi hsi
    show eps J g a b x * sgn x = 1 ∨ eps J g a b x * sgn x = -1
    rcases h1 with h | h <;> rcases h2 with h' | h' <;> simp [h, h']
lemma ends_bal (hI : Inv J part signed sgn d f g) (hH : Hyp J part signed sgn f) (hab : a ≠ b)
    (Sg : Fin k → Prop)
    (hfix : ∀ i, signed i = true → Sg i → ∀ c, MM J g c (QP part i) sgn = d i) :
    Bal part (fun v => eps J g a b v * sgn v) (SG signed Sg) (univ.filter (IsEnd J g a b)) := by
  constructor
  · intro o
    cases o with
    | none =>
      have : (univ.filter (IsEnd J g a b)).filter (fun z => part z = none) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro z hz
        simp only [mem_filter, mem_univ, true_and] at hz
        intro hp
        have h1 := hI.U a z hp
        have h2 := hI.U b z hp
        unfold IsEnd at hz
        tauto
      rw [this]; simp
    | some i =>
      have h1 := K1 (J := J) (g := g) (a := a) (b := b) (QP part i) (fun _ => 1)
      have h2 := sum_mod_card ((univ.filter (IsEnd J g a b)).filter (fun z => part z = some i))
        (eps J g a b) (fun v hv => by
          simp only [mem_filter, mem_univ, true_and] at hv
          exact eps_end hv.1)
      rw [sum_filter] at h2
      have h3 : ∑ v ∈ univ.filter (IsEnd J g a b), (if part v = some i then eps J g a b v else 0) =
          MM J g a (QP part i) (fun _ => 1) - MM J g b (QP part i) (fun _ => 1) := by
        rw [← h1]; apply sum_congr rfl; intro v _; simp [QP]
      rw [h3] at h2
      have h4 := hI.par i a
      have h5 := hI.par i b
      have h6 := hH.parf i a b
      apply Nat.even_iff.2
      omega
  · rintro o ⟨i, rfl, hsi, hSg⟩
    have h1 := K1 (J := J) (g := g) (a := a) (b := b) (QP part i) sgn
    rw [sum_filter]
    have : ∑ v ∈ univ.filter (IsEnd J g a b), (if QP part i v then eps J g a b v * sgn v else 0) = 0 := by
      rw [h1, hfix i hsi hSg a, hfix i hsi hSg b]; ring
    convert this using 3
    exact Iff.rfl
lemma X_even (hH : Hyp J part signed sgn f) {g : W → W → Fin Δ} {a b : Fin Δ} {P : Finset W}
    (hPe : ∀ v ∈ P, IsEnd J g a b v) (i : Fin k) (w : W → ℤ)
    (hw : ∀ v ∈ P, part v = some i → eps J g a b v * w v = 1 ∨ eps J g a b v * w v = -1)
    (hev : Even (P.filter (fun v => part v = some i)).card) :
    (∑ v ∈ P, if QP part i v then eps J g a b v * w v else 0) % 2 = 0 := by
  have : (∑ v ∈ P, if QP part i v then eps J g a b v * w v else 0) =
      ∑ v ∈ P.filter (fun v => part v = some i), eps J g a b v * w v := by
    rw [sum_filter]; apply sum_congr rfl; intro v _; simp only [QP]; split_ifs <;> simp_all
  rw [this]
  exact sum_even_of_card_even _ _ (fun v hv => hw v (mem_filter.1 hv).1 (mem_filter.1 hv).2) hev
lemma pswitch (hI : Inv J part signed sgn d f g) (hH : Hyp J part signed sgn f) (hab : a ≠ b)
    {P : Finset W} (hPE : P ⊆ univ.filter (IsEnd J g a b))
    (hcl : ∀ v ∈ P, iota J g a b v ∈ P)
    (hev : ∀ i, Even (P.filter (fun v => part v = some i)).card) :
    ∃ g', Inv J part signed sgn d f g' ∧ ∀ c q w, MM J g' c q w = MM J g c q w +
      ((if c = a then -(∑ v ∈ P, if q v then eps J g a b v * w v else 0) else 0) +
       (if c = b then (∑ v ∈ P, if q v then eps J g a b v * w v else 0) else 0)) := by
  have hPe : ∀ v ∈ P, IsEnd J g a b v := fun v hv => by
    have := hPE hv; simpa using this
  obtain ⟨g', hcol, hcov⟩ := switch_main hI.col hab P hPe hcl
  have hM := fun c q w => MM_switch hab hPe hcov q w c
  refine ⟨g', ⟨hcol, ?_, ?_, ?_, ?_⟩, hM⟩
  · intro c u hu
    have hu' : u ∉ P := by
      intro h
      have := hPe u h
      have h1 := hI.U a u hu
      have h2 := hI.U b u hu
      unfold IsEnd at this
      tauto
    rw [hcov, if_neg hu']
    exact hI.U c u hu
  · intro i c
    have hX := X_even hH hPe i (fun _ => 1) (fun v hv _ => by simpa using eps_end (hPe v hv)) (hev i)
    rw [hM]
    have h0 := hI.par i c
    split_ifs <;> omega
  · intro i hi c
    have hX := X_even hH hPe i sgn (fun v hv hp => by
      have h1 := eps_end (hPe v hv)
      have h2 := hH.sgn1 v i hp hi
      rcases h1 with h | h <;> rcases h2 with h' | h' <;> simp [h, h']) (hev i)
    rw [hM]
    have h0 := hI.evn i hi c
    split_ifs <;> omega
  · intro i hi
    have : ∀ c, MM J g' c (QP part i) sgn = MM J g c (QP part i) sgn +
        ((if c = a then -(∑ v ∈ P, if QP part i v then eps J g a b v * sgn v else 0) else 0) +
         (if c = b then (∑ v ∈ P, if QP part i v then eps J g a b v * sgn v else 0) else 0)) :=
      fun c => hM c _ _
    rw [sum_congr rfl (fun c _ => this c), sum_add_distrib, sum_add_distrib, hI.tot i hi]
    simp [sum_ite_eq', hab]
lemma piece_switch (hH : Hyp J part signed sgn f) (hI : Inv J part signed sgn d f g) (hab : a ≠ b)
    (Sg : Fin k → Prop) (hfix : ∀ i, signed i = true → Sg i → ∀ c, MM J g c (QP part i) sgn = d i)
    (q : W → Prop) (w : W → ℤ) (hpos : MM J g b q w < MM J g a q w) :
    ∃ g' : W → W → Fin Δ, ∃ P : Finset W, Inv J part signed sgn d f g' ∧
      (∀ i, signed i = true → Sg i → ∀ c, MM J g' c (QP part i) sgn = d i) ∧
      (∀ v ∈ P, IsEnd J g a b v) ∧
      (∀ o, (P.filter (fun z => part z = o)).card ≤ if SG signed Sg o then 4 else 2) ∧
      0 < ∑ v ∈ P, (if q v then eps J g a b v * w v else 0) ∧
      ∀ c, MM J g' c q w = MM J g c q w +
        ((if c = a then -(∑ v ∈ P, if q v then eps J g a b v * w v else 0) else 0) +
         (if c = b then (∑ v ∈ P, if q v then eps J g a b v * w v else 0) else 0)) := by
  obtain ⟨P, hPE, hcl, hPB, hcnt, hPpos⟩ := exists_piece
    (fun v => if q v then eps J g a b v * w v else 0) _ _ rfl (ends_good hI.col hab hH Sg)
    (ends_bal hI hH hab Sg hfix) (by rw [K1]; linarith)
  obtain ⟨g', hI', hM'⟩ := pswitch hI hH hab hPE hcl (fun j => hPB.1 (some j))
  refine ⟨g', P, hI', fun j hj hSg c => ?_, fun v hv => by simpa using hPE hv, hcnt, hPpos,
    fun c => hM' c q w⟩
  have hx : ∑ v ∈ P, (if QP part j v then eps J g a b v * sgn v else 0) = 0 := by
    refine Eq.trans ?_ (hPB.2 (some j) ⟨j, rfl, hj, hSg⟩)
    rw [sum_filter]
    apply sum_congr rfl; intro v _; simp only [QP]; split_ifs <;> simp_all
  rw [hM' c, hx]
  simp only [neg_zero, ite_self, add_zero]
  exact hfix j hj hSg c
end Main
end B1
namespace B1
section Phase
open Classical
variable {W : Type*} [Fintype W] {J : SimpleGraph W} {Δ k : ℕ}
  {part : W → Option (Fin k)} {signed : Fin k → Bool} {sgn : W → ℤ} {d : Fin k → ℤ}
  {f g : W → W → Fin Δ} {a b : Fin Δ}
def Q1 (J : SimpleGraph W) (part : W → Option (Fin k)) (signed : Fin k → Bool) (sgn : W → ℤ)
    (d : Fin k → ℤ) (f : W → W → Fin Δ) (t : ℕ) (g : W → W → Fin Δ) : Prop :=
  Inv J part signed sgn d f g ∧
    ∀ i : Fin k, signed i = true → i.val < t → ∀ c, MM J g c (QP part i) sgn = d i
lemma phase1_step (hH : Hyp J part signed sgn f) {t : ℕ} {g : W → W → Fin Δ}
    (hg : Q1 J part signed sgn d f t g) : ∃ g', Q1 J part signed sgn d f (t + 1) g' := by
  by_cases hex : ∃ i : Fin k, i.val = t ∧ signed i = true
  swap
  · refine ⟨g, hg.1, fun i hi hlt c => ?_⟩
    by_cases h : i.val < t
    · exact hg.2 i hi h c
    · exfalso; exact hex ⟨i, by omega, hi⟩
  obtain ⟨i, hit, his⟩ := hex
  obtain ⟨g0, hg0S, hmin⟩ := Set.exists_min_image {g' | Q1 J part signed sgn d f t g'}
    (fun g' => ∑ c, (MM J g' c (QP part i) sgn - d i) ^ 2) (Set.toFinite _) ⟨g, hg⟩
  have hQ : Q1 J part signed sgn d f t g0 := hg0S
  have hzero : ∀ c, MM J g0 c (QP part i) sgn = d i := by
    by_contra hne
    push Not at hne
    obtain ⟨c0, hc0⟩ := hne
    obtain ⟨δ, hδ⟩ : ∃ δ : Fin Δ → ℤ, ∀ c, δ c = MM J g0 c (QP part i) sgn - d i :=
      ⟨_, fun _ => rfl⟩
    have hsum : ∑ c, δ c = 0 := by
      rw [sum_congr rfl (fun c _ => hδ c), sum_sub_distrib, hQ.1.tot i his]; simp
    have hev : ∀ c, δ c % 2 = 0 := fun c => by rw [hδ]; exact hQ.1.evn i his c
    have hδ0 : δ c0 ≠ 0 := by rw [hδ]; intro h; exact hc0 (by linarith)
    have hpos : ∃ a, 0 < δ a := by
      by_contra h
      push Not at h
      have := (sum_eq_zero_iff_of_nonpos (fun c _ => h c)).1 hsum c0 (mem_univ _)
      exact hδ0 this
    have hneg : ∃ b, δ b < 0 := by
      by_contra h
      push Not at h
      have := (sum_eq_zero_iff_of_nonneg (fun c _ => h c)).1 hsum c0 (mem_univ _)
      exact hδ0 this
    obtain ⟨a, ha⟩ := hpos
    obtain ⟨b, hb⟩ := hneg
    have hab : a ≠ b := by rintro rfl; linarith
    have ha2 : 2 ≤ δ a := by have := hev a; omega
    have hb2 : δ b ≤ -2 := by have := hev b; omega
    obtain ⟨g', P, hI', hfix', hPe, hcnt, hPpos, hM'⟩ := piece_switch hH hQ.1 hab
      (fun j : Fin k => j.val < t) (fun j hj hSg c => hQ.2 j hj hSg c) (QP part i) sgn
      (by linarith [hδ a, hδ b])
    have hnotSG : ¬ SG signed (fun j : Fin k => j.val < t) (some i) := by
      rintro ⟨j, hj, _, hjt⟩
      have : j = i := (Option.some_injective _ hj).symm
      subst this; omega
    have hcard2 : (P.filter (fun z => part z = some i)).card ≤ 2 := by
      have := hcnt (some i); rwa [if_neg hnotSG] at this
    obtain ⟨τ, hτ⟩ : ∃ τ : ℤ, τ = ∑ v ∈ P, (if QP part i v then eps J g0 a b v * sgn v else 0) :=
      ⟨_, rfl⟩
    have hτle : τ ≤ 2 := by
      have e : τ = ∑ v ∈ P.filter (fun z => part z = some i), eps J g0 a b v * sgn v := by
        rw [hτ, sum_filter]; apply sum_congr rfl; intro v _; simp only [QP]; split_ifs <;> simp_all
      have h1 : ∑ v ∈ P.filter (fun z => part z = some i), eps J g0 a b v * sgn v ≤
          (P.filter (fun z => part z = some i)).card • (1 : ℤ) := by
        apply Finset.sum_le_card_nsmul
        intro v hv
        simp only [mem_filter] at hv
        have h1 := eps_end (hPe v hv.1)
        have h2 := hH.sgn1 v i hv.2 his
        rcases h1 with h | h <;> rcases h2 with h' | h' <;> simp [h, h']
      rw [e]
      simp only [nsmul_eq_mul, mul_one] at h1
      have : ((P.filter (fun z => part z = some i)).card : ℤ) ≤ 2 := by exact_mod_cast hcard2
      linarith
    have hle := hmin g' ⟨hI', hfix'⟩
    exact absurd hle (not_le.2 (sq_drop (fun c => MM J g0 c (QP part i) sgn - d i)
      (fun c => MM J g' c (QP part i) sgn - d i) hab τ (fun c => by rw [hM' c, ← hτ]; ring)
      (hτ ▸ hPpos) (by linarith [hδ a, hδ b])))
  exact ⟨g0, hQ.1, fun j hj hjt c => by
    by_cases h : j.val < t
    · exact hQ.2 j hj h c
    · have : j = i := Fin.ext (by omega)
      subst this; exact hzero c⟩
lemma phase1 (hH : Hyp J part signed sgn f) (hf : Inv J part signed sgn d f f) :
    ∀ t, ∃ g, Q1 J part signed sgn d f t g := by
  intro t
  induction t with
  | zero => exact ⟨f, hf, fun i _ h => absurd h (by omega)⟩
  | succ t ih => obtain ⟨g, hg⟩ := ih; exact phase1_step hH hg
end Phase
end B1
namespace B1
section Phase2
open Classical
variable {W : Type*} [Fintype W] {J : SimpleGraph W} {Δ k : ℕ}
  {part : W → Option (Fin k)} {signed : Fin k → Bool} {sgn : W → ℤ} {d : Fin k → ℤ}
  {f g : W → W → Fin Δ} {a b : Fin Δ}
def Q2 (J : SimpleGraph W) (part : W → Option (Fin k)) (signed : Fin k → Bool) (sgn : W → ℤ)
    (d : Fin k → ℤ) (f : W → W → Fin Δ) (g : W → W → Fin Δ) : Prop :=
  Inv J part signed sgn d f g ∧ ∀ i : Fin k, signed i = true → ∀ c, MM J g c (QP part i) sgn = d i
lemma label_sum (signed : Fin k → Bool) :
    ∑ o ∈ (univ : Finset (Fin k)).image some, (if SG signed (fun _ => True) o then 4 else 2) =
      2 * k + 2 * (univ.filter (fun i => signed i = true)).card := by
  rw [sum_image (fun x _ y _ h => Option.some_injective _ h)]
  have : ∀ j : Fin k, (if SG signed (fun _ => True) (some j) then 4 else 2) =
      2 + (if signed j = true then 2 else 0) := by
    intro j
    by_cases h : signed j = true
    · have : SG signed (fun _ => True) (some j) := ⟨j, rfl, h, trivial⟩
      simp [this, h]
    · have : ¬ SG signed (fun _ => True) (some j) := by
        rintro ⟨i, hi, hs, _⟩
        have := Option.some_injective _ hi
        subst this; exact h hs
      simp [this, h]
  rw [sum_congr rfl (fun j _ => this j), sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    ← sum_filter, sum_const]
  simp [mul_comm]
lemma phase2 (hH : Hyp J part signed sgn f) {g1 : W → W → Fin Δ}
    (hg1 : Q2 J part signed sgn d f g1) :
    ∃ g, Q2 J part signed sgn d f g ∧ ∀ a b : Fin Δ,
      MM J g a (fun _ => True) (fun _ => 1) ≤ MM J g b (fun _ => True) (fun _ => 1) +
        2 * (k + (univ.filter (fun i => signed i = true)).card) := by
  obtain ⟨g0, hQ, hmin⟩ := Set.exists_min_image {g' | Q2 J part signed sgn d f g'}
    (fun g' => ∑ c, (MM J g' c (fun _ => True) (fun _ : W => (1 : ℤ))) ^ 2) (Set.toFinite _) ⟨g1, hg1⟩
  refine ⟨g0, hQ, fun a b => ?_⟩
  by_contra hcon
  push Not at hcon
  have hab : a ≠ b := by
    rintro rfl; have : (0 : ℤ) ≤ 2 * (k + (univ.filter (fun i => signed i = true)).card) := by positivity
    linarith
  obtain ⟨g', P, hI', hfix', hPe, hcnt, hPpos, hM'⟩ := piece_switch hH hQ.1 hab (fun _ => True)
    (fun j hj _ c => hQ.2 j hj c) (fun _ => True) (fun _ => 1) (by linarith)
  simp only [if_pos trivial, mul_one] at hPpos hM'
  obtain ⟨τ, hτ⟩ : ∃ τ : ℤ, τ = ∑ v ∈ P, eps J g0 a b v := ⟨_, rfl⟩
  have hcard : P.card ≤ 2 * k + 2 * (univ.filter (fun i => signed i = true)).card := by
    rw [← label_sum signed]
    apply card_le_labels _ _ hcnt
    intro z hz
    have hze := hPe z hz
    rw [mem_image]
    cases hp : part z with
    | none =>
      exfalso
      have h1 := hQ.1.U a z hp
      have h2 := hQ.1.U b z hp
      unfold IsEnd at hze; tauto
    | some j => exact ⟨j, mem_univ _, rfl⟩
  have hτle : τ ≤ P.card := by
    have h1 : ∑ v ∈ P, eps J g0 a b v ≤ P.card • (1 : ℤ) := by
      apply Finset.sum_le_card_nsmul
      intro v hv
      have := eps_end (hPe v hv)
      rcases this with h | h <;> simp [h]
    simpa [hτ] using h1
  have hτB : τ ≤ 2 * (k + (univ.filter (fun i => signed i = true)).card) := by
    have : (P.card : ℤ) ≤ 2 * k + 2 * (univ.filter (fun i => signed i = true)).card := by
      exact_mod_cast hcard
    linarith
  exact absurd (hmin g' ⟨hI', fun j hj c => hfix' j hj trivial c⟩) (not_le.2 (sq_drop
    (fun c => MM J g0 c (fun _ => True) (fun _ : W => (1 : ℤ)))
    (fun c => MM J g' c (fun _ => True) (fun _ : W => (1 : ℤ))) hab τ (fun c => by rw [hM' c, ← hτ]) (hτ ▸ hPpos)
    (by linarith)))
end Phase2
end B1
namespace B1
open Classical
def H6 : Prop :=
  ∀ (Δ k : ℕ) (W : Type) [Fintype W] (J : SimpleGraph W) [DecidableRel J.Adj]
    (part : W → Option (Fin k)) (signed : Fin k → Bool) (sgn : W → ℤ) (d : Fin k → ℤ)
    (f : W → W → Fin Δ),
  let col : (W → W → Fin Δ) → Prop := fun f => (∀ v w, J.Adj v w → f v w = f w v) ∧
    ∀ v w w', J.Adj v w → J.Adj v w' → f v w = f v w' → w = w'
  let cov : (W → W → Fin Δ) → Fin Δ → W → Prop := fun f c v => ∃ w, J.Adj v w ∧ f v w = c
  let n : (W → W → Fin Δ) → Fin Δ → Fin k → ℕ := fun f c i => {v | part v = some i ∧ cov f c v}.ncard
  let s : (W → W → Fin Δ) → Fin Δ → Fin k → ℤ := fun f c i =>
    ∑ᶠ v ∈ {v | part v = some i ∧ cov f c v}, sgn v
  col f → (∀ c u, part u = none → cov f c u) → (∀ i c c', n f c i % 2 = n f c' i % 2) →
  (∀ i, signed i → (∀ v, part v = some i → sgn v = 1 ∨ sgn v = -1) ∧
    (∀ c, (s f c i - d i) % 2 = 0) ∧ ∑ c, s f c i = Δ * d i) →
  ∃ g, col g ∧ (∀ c u, part u = none → cov g c u) ∧ (∀ i c, n g c i % 2 = n f c i % 2) ∧
    (∀ i c, signed i → s g c i = d i) ∧
    ∀ c c', {v | cov g c v}.ncard ≤ {v | cov g c' v}.ncard +
      2 * (k + (Finset.univ.filter fun i => signed i).card)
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
lemma finsum_eq_MM (g : W → W → Fin Δ) (c : Fin Δ) (q : W → Prop) (w : W → ℤ) :
    ∑ᶠ v ∈ ({v | q v ∧ Cov J g c v} : Set W), w v = MM J g c q w := by
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
  unfold MM
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext v; simp
end Conv
theorem main : H6 := by
  intro Δ k W _ J _ part signed sgn d f col cov n s hcol hU hpar hsig
  have hn : ∀ g c i, (n g c i : ℤ) = MM J g c (QP part i) (fun _ => 1) := fun g c i =>
    ncard_eq_MM g c (QP part i)
  have hs : ∀ g c i, s g c i = MM J g c (QP part i) sgn := fun g c i =>
    finsum_eq_MM g c (QP part i) sgn
  have hH : Hyp J part signed sgn f := by
    refine ⟨fun v i hv hi => (hsig i hi).1 v hv, fun i c c' => ?_⟩
    rw [← hn, ← hn]
    have := hpar i c c'
    omega
  have hf : Inv J part signed sgn d f f := by
    refine ⟨hcol, hU, fun i c => rfl, fun i hi c => ?_, fun i hi => ?_⟩
    · rw [← hs]; exact (hsig i hi).2.1 c
    · simp only [← hs]; exact_mod_cast (hsig i hi).2.2
  obtain ⟨g1, hg1⟩ := phase1 hH hf k
  have hQ2 : Q2 J part signed sgn d f g1 := ⟨hg1.1, fun i hi c => hg1.2 i hi i.isLt c⟩
  obtain ⟨g, hg, hsize⟩ := phase2 hH hQ2
  refine ⟨g, hg.1.col, hg.1.U, fun i c => ?_, fun i c hi => ?_, fun c c' => ?_⟩
  · have := hg.1.par i c
    rw [← hn, ← hn] at this
    omega
  · rw [hs]; exact hg.2 i hi c
  · have h1 := hsize c c'
    have e1 : (({v | cov g c v} : Set W).ncard : ℤ) = MM J g c (fun _ => True) (fun _ => 1) := by
      have := ncard_eq_MM (J := J) g c (fun _ => True)
      simp only [true_and] at this; exact this
    have e2 : (({v | cov g c' v} : Set W).ncard : ℤ) = MM J g c' (fun _ => True) (fun _ => 1) := by
      have := ncard_eq_MM (J := J) g c' (fun _ => True)
      simp only [true_and] at this; exact this
    have : (({v | cov g c v} : Set W).ncard : ℤ) ≤ ({v | cov g c' v} : Set W).ncard +
        2 * (k + (univ.filter (fun i => signed i = true)).card) := by
      rw [e1, e2]; exact h1
    have h3 : (({v | cov g c v} : Set W).ncard) ≤ ({v | cov g c' v} : Set W).ncard +
        2 * (k + (univ.filter (fun i => signed i = true)).card) := by exact_mod_cast this
    convert h3 using 4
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
end Defs
namespace KempeB1
open SimpleGraph OverfullExplicit.Leaves.B1.B1
section KempeExtra
open Classical
variable {W : Type*} [Fintype W] {J : SimpleGraph W} {Δ : ℕ} {g : W → W → Fin Δ}
end KempeExtra
end KempeB1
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
end DetachB
section DetachC
variable {W : Type} [Fintype W] {Δ : ℕ} (J : SimpleGraph W) [DecidableRel J.Adj]
  (part : W → Option (Fin 4)) (p : Fin 4 → ℕ)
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
end
end RepairD
end OverfullExplicit.Leaves.Repair
end
section
namespace OverfullExplicit.Palette.Bridges
namespace OMA.R_wp_overfull_conjecture_R1_H1_R1_H1_R1_H4_R1
end OMA.R_wp_overfull_conjecture_R1_H1_R1_H1_R1_H4_R1
end OverfullExplicit.Palette.Bridges
namespace OverfullExplicit.Palette.Cut
open Finset
variable {V : Type} [Fintype V]
def CovW (bip : Bool) (side : V → Bool) : Finset (V × Bool) :=
  open Classical in Finset.univ.filter fun p => bip = true → p.2 = side p.1
def CovAdj (H : SimpleGraph V) (p q : V × Bool) : Prop := H.Adj p.1 q.1 ∧ p.2 ≠ q.2
noncomputable def eC (H : SimpleGraph V) (X Y : Finset (V × Bool)) : ℕ :=
  open Classical in ((X ×ˢ Y).filter fun pq => CovAdj H pq.1 pq.2).card
end OverfullExplicit.Palette.Cut
end
section
namespace OverfullExplicit.AsmWrap
namespace Assembly
open SimpleGraph
def BalanceThm : Prop :=
  ∀ (Δ k : ℕ) (W : Type) [Fintype W] (J : SimpleGraph W) [DecidableRel J.Adj]
    (part : W → Option (Fin k)) (signed : Fin k → Bool) (sgn : W → ℤ) (d : Fin k → ℤ)
    (f : W → W → Fin Δ),
  let col : (W → W → Fin Δ) → Prop := fun f => (∀ v w, J.Adj v w → f v w = f w v) ∧
    ∀ v w w', J.Adj v w → J.Adj v w' → f v w = f v w' → w = w'
  let cov : (W → W → Fin Δ) → Fin Δ → W → Prop := fun f c v => ∃ w, J.Adj v w ∧ f v w = c
  let n : (W → W → Fin Δ) → Fin Δ → Fin k → ℕ := fun f c i => {v | part v = some i ∧ cov f c v}.ncard
  let s : (W → W → Fin Δ) → Fin Δ → Fin k → ℤ := fun f c i =>
    ∑ᶠ v ∈ {v | part v = some i ∧ cov f c v}, sgn v
  col f → (∀ c u, part u = none → cov f c u) → (∀ i c c', n f c i % 2 = n f c' i % 2) →
  (∀ i, signed i → (∀ v, part v = some i → sgn v = 1 ∨ sgn v = -1) ∧
    (∀ c, (s f c i - d i) % 2 = 0) ∧ ∑ c, s f c i = Δ * d i) →
  ∃ g, col g ∧ (∀ c u, part u = none → cov g c u) ∧ (∀ i c, n g c i % 2 = n f c i % 2) ∧
    (∀ i c, signed i → s g c i = d i) ∧
    ∀ c c', {v | cov g c v}.ncard ≤ {v | cov g c' v}.ncard +
      2 * (k + (Finset.univ.filter fun i => signed i).card)
def PCol {V : Type} (G : SimpleGraph V) {Δ : ℕ} (f : V → V → Fin Δ) : Prop :=
  (∀ v w, G.Adj v w → f v w = f w v) ∧
    ∀ v w w', G.Adj v w → G.Adj v w' → f v w = f v w' → w = w'
def Colourable {V : Type} (G : SimpleGraph V) (Δ : ℕ) : Prop := ∃ f : V → V → Fin Δ, PCol G f
noncomputable def AM {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (part : W → Option (Fin 5)) (bip : Fin 5 → Bool) (side : W → Bool) : Matrix W W ℝ :=
  fun x y => if H.Adj x y ∧ part x = part y ∧ part x ≠ none ∧
    (∀ i, part x = some i → bip i → side x ≠ side y) then 1 else 0
def CovP {W : Type} [Fintype W] (part : W → Option (Fin 5)) (bip : Fin 5 → Bool) (side : W → Bool)
    (i : Fin 5) : Finset (W × Bool) :=
  Finset.univ.filter (fun p => part p.1 = some i ∧ (bip i = true → p.2 = side p.1))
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
abbrev Leaf {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (Δ : ℕ) : Type :=
  Σ v : W, Fin (Δ - H.degree v)
def bdry {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (Δ : ℕ) (A : W → W → Prop) :
    SimpleGraph (W ⊕ Leaf H Δ) where
  Adj x y := match x, y with
    | Sum.inl a, Sum.inl b => H.Adj a b ∧ ¬ (A a b ∨ A b a)
    | Sum.inl a, Sum.inr l => l.1 = a
    | Sum.inr l, Sum.inl a => l.1 = a
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    intro x y h
    rcases x with a | l <;> rcases y with b | l' <;> simp_all [or_comm, SimpleGraph.adj_comm]⟩
  loopless := ⟨by
    intro x h
    rcases x with a | l <;> simp_all⟩
lemma bdry_anti {W : Type} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj] {Δ : ℕ}
    {A B : W → W → Prop} (hAB : ∀ a b, A a b → B a b) : bdry H Δ B ≤ bdry H Δ A := by
  rintro (a | l) (b | l') h
  · have h' : H.Adj a b ∧ ¬ (B a b ∨ B b a) := h
    exact ⟨h'.1, fun h'' => h'.2 (h''.imp (hAB a b) (hAB b a))⟩
  all_goals exact h
lemma bdry_new {W : Type} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj] {Δ : ℕ}
    {A B : W → W → Prop} {p q : W ⊕ Leaf H Δ} (h : (bdry H Δ A).Adj p q)
    (h' : ¬ (bdry H Δ B).Adj p q) : ∃ a b, p = Sum.inl a ∧ q = Sum.inl b ∧ (B a b ∨ B b a) := by
  rcases p with a | l <;> rcases q with b | l'
  · have h1 : H.Adj a b := (h : H.Adj a b ∧ _).1
    exact ⟨a, b, rfl, rfl, by_contra fun hn => h' ⟨h1, hn⟩⟩
  all_goals exact absurd h h'
open OverfullExplicit.Leaves.B1.B1 (Cov)
open Classical in
lemma card_Cov {X : Type} [Fintype X] {J : SimpleGraph X} [DecidableRel J.Adj] {Δ : ℕ}
    {g : X → X → Fin Δ} (hg : PCol J g) (v : X) :
    (Finset.univ.filter (fun c => Cov J g c v)).card = J.degree v := by
  rw [← OverfullExplicit.Leaves.Repair.RepairD.ncard_cov J hg v, ← Set.ncard_coe_finset]
  congr 1; ext; simp
open Classical in
lemma card_notCov {X : Type} [Fintype X] {J : SimpleGraph X} [DecidableRel J.Adj] {Δ : ℕ}
    {g : X → X → Fin Δ} (hg : PCol J g) (v : X) :
    (Finset.univ.filter (fun c => ¬ Cov J g c v)).card = Δ - J.degree v := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin Δ)))
    (fun c => Cov J g c v)
  rw [card_Cov hg] at h
  simp only [Finset.card_univ, Fintype.card_fin] at h
  omega
def Cg {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) : SimpleGraph W where
  Adj x y := H.Adj x y ∧ gp.part x = gp.part y ∧ gp.part x ≠ none ∧
    ∀ i, gp.part x = some i → gp.bip i = true → gp.side x ≠ gp.side y
  symm := ⟨by
    intro x y ⟨h1, h2, h3, h4⟩
    refine ⟨h1.symm, h2.symm, ?_, ?_⟩
    · rw [← h2]; exact h3
    · intro i hi hb
      rw [← h2] at hi
      exact (h4 i hi hb).symm⟩
  loopless := ⟨by
    intro x h
    exact H.loopless.irrefl x h.1⟩
def Jp {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) : SimpleGraph (W ⊕ Leaf H H.maxDegree) :=
  bdry H H.maxDegree (Cg gp).Adj
section BdryGen
variable {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] (Δ : ℕ)
  (A : W → W → Prop) [∀ a b, Decidable (A a b)]
open Classical in
lemma bdry_degree_inl (v : W) :
    (bdry H Δ A).degree (Sum.inl v) =
      (Finset.univ.filter (fun w => H.Adj v w ∧ ¬ (A v w ∨ A w v))).card + (Δ - H.degree v) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter, Fintype.sum_sum_type]
  congr 1
  · rw [Finset.card_filter]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    exact if_congr Iff.rfl rfl rfl
  · have : ∀ l : Leaf H Δ, (if (bdry H Δ A).Adj (Sum.inl v) (Sum.inr l) then 1 else 0) =
        if l.1 = v then 1 else 0 := fun l => by
      have hh : (bdry H Δ A).Adj (Sum.inl v) (Sum.inr l) ↔ l.1 = v := Iff.rfl
      by_cases h : l.1 = v <;> simp [h, hh]
    simp only [this]
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_boole]
    rw [Finset.sum_eq_single v]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ v) h
open Classical in
lemma bdry_degree_inr (l : Leaf H Δ) : (bdry H Δ A).degree (Sum.inr l) = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_one]
  refine ⟨Sum.inl l.1, ?_⟩
  ext w
  rcases w with b | l'
  · simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, Sum.inl.injEq]
    exact ⟨fun h => (show l.1 = b from h).symm, fun h => (show l.1 = b from h.symm)⟩
  · simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    exact ⟨fun h => h.elim, fun h => by cases h⟩
end BdryGen
lemma Cg_adj_iff {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (x y : W) :
    (Cg gp).Adj x y ↔ H.Adj x y ∧ gp.part x = gp.part y ∧ gp.part x ≠ none ∧
      ∀ i, gp.part x = some i → gp.bip i = true → gp.side x ≠ gp.side y := Iff.rfl
lemma Cg_le {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) : Cg gp ≤ H := fun _ _ h => h.1
open Classical in
lemma AM_eq {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (x y : W) :
    AM H gp.part gp.bip gp.side x y = if (Cg gp).Adj x y then 1 else 0 := by
  classical
  unfold AM
  by_cases h : H.Adj x y ∧ gp.part x = gp.part y ∧ gp.part x ≠ none ∧
      ∀ i, gp.part x = some i → gp.bip i = true → gp.side x ≠ gp.side y
  · rw [if_pos h]; exact (if_pos (show (Cg gp).Adj x y from h)).symm
  · rw [if_neg h]; exact (if_neg (show ¬ (Cg gp).Adj x y from h)).symm
lemma Jp_adj_inl {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (a b : W) : (Jp gp).Adj (Sum.inl a) (Sum.inl b) ↔ (H \ Cg gp).Adj a b := by
  show H.Adj a b ∧ ¬ ((Cg gp).Adj a b ∨ (Cg gp).Adj b a) ↔ _
  rw [SimpleGraph.sdiff_adj, (Cg gp).adj_comm b a, or_self]
open Classical in
lemma Jp_degree_inl {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (v : W) :
    (Jp gp).degree (Sum.inl v) = (H \ Cg gp).degree v + (H.maxDegree - H.degree v) := by
  rw [show (Jp gp).degree (Sum.inl v) = _ from bdry_degree_inl H H.maxDegree _ v,
    ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  congr 2
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, (Cg gp).adj_comm w v, or_self,
    mem_neighborFinset, sdiff_adj]
lemma degree_split {W : Type} [Fintype W] [DecidableEq W] (H C : SimpleGraph W) [DecidableRel H.Adj]
    [DecidableRel C.Adj] [DecidableRel (H \ C).Adj] (hC : C ≤ H) (v : W) :
    H.degree v = (H \ C).degree v + C.degree v := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    add_comm, ← Finset.card_union_of_disjoint]
  · congr 1
    ext w
    simp only [mem_neighborFinset, Finset.mem_union, sdiff_adj]
    constructor
    · intro h; by_cases hc : C.Adj v w
      · exact Or.inl hc
      · exact Or.inr ⟨h, hc⟩
    · rintro (h | h)
      · exact hC h
      · exact h.1
  · rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [mem_neighborFinset, sdiff_adj] at h1 h2
    exact h2.2 h1
noncomputable def Pal {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (g : (W ⊕ Leaf H H.maxDegree) → (W ⊕ Leaf H H.maxDegree) → Fin H.maxDegree)
    (v : W) : Finset (Fin H.maxDegree) := by
  classical exact Finset.univ.filter (fun c => ¬ Cov (Jp gp) g c (Sum.inl v))
lemma mem_Pal {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (g : (W ⊕ Leaf H H.maxDegree) → (W ⊕ Leaf H H.maxDegree) → Fin H.maxDegree)
    (v : W) (c : Fin H.maxDegree) : c ∈ Pal gp g v ↔ ¬ Cov (Jp gp) g c (Sum.inl v) := by
  unfold Pal; simp
open Classical in
lemma card_Pal {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (g : (W ⊕ Leaf H H.maxDegree) → (W ⊕ Leaf H H.maxDegree) → Fin H.maxDegree)
    (hg : PCol (Jp gp) g) (v : W) : (Pal gp g v).card = (Cg gp).degree v := by
  have h3 : Pal gp g v = Finset.univ.filter (fun c => ¬ Cov (Jp gp) g c (Sum.inl v)) := by
    unfold Pal; congr
  rw [h3, card_notCov hg, Jp_degree_inl]
  have h5 := degree_split H (Cg gp) (Cg_le gp) v
  have h6 := H.degree_le_maxDegree v
  omega
open Classical in
lemma induce_degree {W : Type} [Fintype W] (K : SimpleGraph W) (S : Set W) (v : S)
    (hcl : ∀ w, K.Adj v.1 w → w ∈ S) : (K.induce S).degree v = K.degree v.1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => w.1) (fun w hw => ?_) (fun a _ b _ h => Subtype.ext h) ?_
  · simpa using hw
  · intro w hw
    have hw' : K.Adj v.1 w := by simpa using hw
    exact ⟨⟨w, hcl w hw'⟩, by simpa using hw', rfl⟩
open Classical in
lemma AM_sum_eq {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (v : W) :
    ∑ w, AM H gp.part gp.bip gp.side v w = (((Cg gp).degree v : ℕ) : ℝ) := by
  simp only [AM_eq]
  rw [Finset.sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
open Classical in
lemma Cg_deg_ge {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (v : W) (hv : gp.part v ≠ none) :
    (H.maxDegree : ℝ) - gp.hv ≤ (((Cg gp).degree v : ℕ) : ℝ) := by
  have := gp.hdeg v hv
  rw [AM_sum_eq] at this
  exact this
def PS {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (i : Fin 5) : Set W := {v | gp.part v = some i}
open Classical in
lemma Ci_degree {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (i : Fin 5) (v : PS gp i) :
    ((Cg gp).induce (PS gp i)).degree v = (Cg gp).degree v.1 := by
  apply induce_degree
  intro w hw
  have := ((Cg_adj_iff gp _ _).1 hw).2.1
  show gp.part w = some i
  rw [← this]; exact v.2
theorem glue_E8 {W : Type} (H C : SimpleGraph W) (hC : C ≤ H) {Δ : ℕ} (hΔ : 0 < Δ)
    (P : W → Finset (Fin Δ)) (fC fJ : W → W → Fin Δ) (hfC : PCol C fC)
    (hP : ∀ v c, c ∈ P v ↔ ∃ w, C.Adj v w ∧ fC v w = c)
    (hfJ : PCol (H \ C) fJ) (hJP : ∀ v w, (H \ C).Adj v w → fJ v w ∉ P v) :
    Colourable H Δ := by
  classical
  refine ⟨fun v w => if C.Adj v w then fC v w else fJ v w, ?_, ?_⟩
  · intro v w h
    by_cases hc : C.Adj v w
    · simp [hc, hc.symm, hfC.1 v w hc]
    · have hc' : ¬ C.Adj w v := fun h' => hc h'.symm
      have : (H \ C).Adj v w := by rw [SimpleGraph.sdiff_adj]; exact ⟨h, hc⟩
      simp [hc, hc', hfJ.1 v w this]
  · intro v w w' h h' e
    by_cases hc : C.Adj v w <;> by_cases hc' : C.Adj v w'
    · simp only [hc, hc', if_true] at e
      exact hfC.2 v w w' hc hc' e
    · exfalso
      have : (H \ C).Adj v w' := by rw [SimpleGraph.sdiff_adj]; exact ⟨h', hc'⟩
      simp only [hc, hc', if_true, if_false] at e
      exact hJP v w' this (by rw [← e]; exact (hP v _).2 ⟨w, hc, rfl⟩)
    · exfalso
      have : (H \ C).Adj v w := by rw [SimpleGraph.sdiff_adj]; exact ⟨h, hc⟩
      simp only [hc, hc', if_true, if_false] at e
      exact hJP v w this (by rw [e]; exact (hP v _).2 ⟨w', hc', rfl⟩)
    · have h1 : (H \ C).Adj v w := by rw [SimpleGraph.sdiff_adj]; exact ⟨h, hc⟩
      have h2 : (H \ C).Adj v w' := by rw [SimpleGraph.sdiff_adj]; exact ⟨h', hc'⟩
      simp only [hc, hc', if_false] at e
      exact hfJ.2 v w w' h1 h2 e
lemma ncard_sub {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (i : Fin 5) (q : W → Prop) :
    ({v : PS gp i | q v.1} : Set (PS gp i)).ncard = ({v : W | gp.part v = some i ∧ q v} : Set W).ncard := by
  rw [← Set.ncard_image_of_injective _ (Subtype.val_injective (p := fun v => v ∈ PS gp i))]
  congr 1
  ext w
  simp only [Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨v.2, hv⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨w, h1⟩, h2, rfl⟩
lemma sdiff_inst_eq {α : Type} {i1 i2 : DecidableEq α} {s t : Finset α} :
    @SDiff.sdiff _ (@Finset.instSDiff _ i1) s t = @SDiff.sdiff _ (@Finset.instSDiff _ i2) s t := by
  obtain rfl : i1 = i2 := Subsingleton.elim _ _
  rfl
open Classical in
lemma PS_card_gt {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (i : Fin 5) (v0 : W) (hv0 : gp.part v0 = some i) :
    (H.maxDegree : ℝ) - gp.hv < (Fintype.card (PS gp i) : ℝ) := by
  classical
  have hv0' : v0 ∈ PS gp i := hv0
  have hdeg := Cg_deg_ge gp v0 (by rw [hv0]; simp)
  have hCi := Ci_degree gp i ⟨v0, hv0'⟩
  have hlt := ((Cg gp).induce (PS gp i)).degree_lt_card_verts ⟨v0, hv0'⟩
  rw [hCi] at hlt
  have : (((Cg gp).degree v0 : ℕ) : ℝ) < (Fintype.card (PS gp i) : ℝ) := by exact_mod_cast hlt
  linarith
lemma h_small {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) : 4 * gp.hv ≤ (H.maxDegree : ℝ) := gp.hsmall
lemma used_le_three {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (hm : Fintype.card W < 3 * H.maxDegree) :
    (Finset.univ.filter (fun i : Fin 5 => ∃ v, gp.part v = some i)).card ≤ 3 := by
  classical
  by_contra hcon
  push Not at hcon
  set U := Finset.univ.filter (fun i : Fin 5 => ∃ v, gp.part v = some i) with hU
  have hdisj : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → Disjoint (Finset.univ.filter (fun v => gp.part v = some i))
      (Finset.univ.filter (fun v => gp.part v = some j)) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1] at h2
    exact hij (Option.some.inj h2)
  have hsum : ∑ i ∈ U, (Finset.univ.filter (fun v => gp.part v = some i)).card ≤ Fintype.card W := by
    rw [← Finset.card_biUnion hdisj]
    exact (Finset.card_le_univ _)
  have hbig : ∀ i ∈ U, (H.maxDegree : ℝ) - gp.hv <
      ((Finset.univ.filter (fun v => gp.part v = some i)).card : ℝ) := by
    intro i hi
    obtain ⟨v0, hv0⟩ := (by simpa [hU] using hi : ∃ v, gp.part v = some i)
    have := PS_card_gt gp i v0 hv0
    have e : Fintype.card (PS gp i) = (Finset.univ.filter (fun v => gp.part v = some i)).card := by
      rw [Fintype.card_subtype]; congr 1; ext v; simp only [PS, Set.mem_setOf_eq]
    rw [e] at this; exact this
  have hsumr : (U.card : ℝ) * ((H.maxDegree : ℝ) - gp.hv) ≤ (Fintype.card W : ℝ) := by
    have h1 : (U.card : ℝ) * ((H.maxDegree : ℝ) - gp.hv) ≤
        ∑ i ∈ U, ((Finset.univ.filter (fun v => gp.part v = some i)).card : ℝ) := by
      rw [← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ (fun i hi => (hbig i hi).le)
    have h2 : (∑ i ∈ U, ((Finset.univ.filter (fun v => gp.part v = some i)).card : ℝ)) ≤
        (Fintype.card W : ℝ) := by exact_mod_cast hsum
    linarith
  have hsm := h_small gp
  have hU4 : (4 : ℝ) ≤ U.card := by exact_mod_cast hcon
  have hmr : (Fintype.card W : ℝ) < 3 * H.maxDegree := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ Fintype.card W := Nat.cast_nonneg _
  have hΔ0 : (0 : ℝ) ≤ H.maxDegree := Nat.cast_nonneg _
  have hh0 := gp.hv0
  nlinarith
section Cuts
variable {X : Type} [Fintype X] [DecidableEq X] (D : SimpleGraph X) [DecidableRel D.Adj]
def cutN (S : Finset X) : ℕ := ∑ a, ∑ b, if a ∈ S ∧ b ∉ S ∧ D.Adj a b then 1 else 0
def pN (S : Finset X) : ℕ := ∑ a, ∑ b, if a ∈ S ∧ b ∈ S ∧ D.Adj a b then 1 else 0
def dN (S : Finset X) (v : X) : ℕ := ∑ w, if D.Adj v w ∧ (v ∈ S ↔ w ∉ S) then 1 else 0
lemma dN_compl (S : Finset X) (v : X) : dN D Sᶜ v = dN D S v := by
  unfold dN
  refine Finset.sum_congr rfl (fun w _ => ?_)
  by_cases h : D.Adj v w <;> by_cases h1 : v ∈ S <;> by_cases h2 : w ∈ S <;> simp [h, h1, h2]
lemma cutN_eq_sum (S : Finset X) : cutN D S = ∑ v ∈ S, dN D S v := by
  unfold cutN dN
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => a ∈ S)]
  have h1 : ∑ a ∈ Finset.univ.filter (fun a => ¬ a ∈ S), ∑ b, (if a ∈ S ∧ b ∉ S ∧ D.Adj a b then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    simp only [Finset.mem_filter] at ha
    apply Finset.sum_eq_zero
    intro b _
    simp [ha.2]
  rw [h1, add_zero]
  have : Finset.univ.filter (fun a => a ∈ S) = S := by ext; simp
  rw [this]
  refine Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b _ => ?_))
  by_cases h : D.Adj a b <;> by_cases hb : b ∈ S <;> simp [ha, h, hb]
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
lemma toggle_insert (S : Finset X) (v : X) (hv : v ∉ S) :
    cutN D (insert v S) + 2 * dN D S v = cutN D S + D.degree v := by
  have key : ∀ a b : X, (if a ∈ insert v S ∧ b ∉ insert v S ∧ D.Adj a b then 1 else 0) +
      (if b = v ∧ a ∈ S ∧ D.Adj a b then 1 else 0) =
      (if a ∈ S ∧ b ∉ S ∧ D.Adj a b then 1 else 0) + (if a = v ∧ b ∉ S ∧ D.Adj a b then 1 else 0) := by
    intro a b
    by_cases hav : a = v <;> by_cases hbv : b = v
    · subst hav; subst hbv; simp
    · subst hav; simp [hv, hbv]
    · subst hbv; by_cases h1 : a ∈ S <;> by_cases h2 : D.Adj a b <;> simp [hav, hv, h1, h2]
    · simp [hav, hbv]
  have e1 : cutN D (insert v S) + ∑ a, ∑ b, (if b = v ∧ a ∈ S ∧ D.Adj a b then 1 else 0) =
      cutN D S + ∑ a, ∑ b, (if a = v ∧ b ∉ S ∧ D.Adj a b then 1 else 0) := by
    unfold cutN
    have h := Finset.sum_congr rfl (fun a (_ : a ∈ Finset.univ) =>
      Finset.sum_congr rfl (fun b (_ : b ∈ Finset.univ) => key a b))
    simp only [Finset.sum_add_distrib] at h
    exact h
  have hA : ∑ a, ∑ b, (if b = v ∧ a ∈ S ∧ D.Adj a b then 1 else 0) = dN D S v := by
    unfold dN
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_eq_single v]
    · have hc : D.Adj a v ↔ D.Adj v a := D.adj_comm a v
      by_cases h1 : a ∈ S <;> by_cases h2 : D.Adj v a <;> simp [h1, h2, hv, hc]
    · intro b _ hb; simp [hb]
    · simp
  have hB : ∑ a, ∑ b, (if a = v ∧ b ∉ S ∧ D.Adj a b then 1 else 0) + dN D S v = D.degree v := by
    have e : ∑ a, ∑ b, (if a = v ∧ b ∉ S ∧ D.Adj a b then 1 else 0) =
        ∑ b, if b ∉ S ∧ D.Adj v b then 1 else 0 := by
      rw [Finset.sum_eq_single v]
      · simp
      · intro a _ ha; simp [ha]
      · simp
    unfold dN
    rw [e, ← Finset.sum_add_distrib, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter,
      Finset.card_filter]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    by_cases h1 : w ∈ S <;> by_cases h2 : D.Adj v w <;> simp [h1, h2, hv]
  omega
lemma toggle_erase (S : Finset X) (v : X) (hv : v ∈ S) :
    cutN D (S.erase v) + 2 * dN D S v = cutN D S + D.degree v := by
  have h := toggle_insert D Sᶜ v (by simpa using hv)
  have e : (S.erase v)ᶜ = insert v Sᶜ := by
    ext x; simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert]; tauto
  have c1 := cutN_compl D (S.erase v)
  have c2 := cutN_compl D S
  rw [e] at c1
  rw [dN_compl] at h
  omega
end Cuts
section CovGen
variable {X : Type} [Fintype X] [DecidableEq X]
open Classical in
lemma even_matched (R : X → X → Prop) (hs : ∀ a b, R a b → R b a) (hf : ∀ a b b', R a b → R a b' → b = b')
    (hi : ∀ a, ¬ R a a) :
    Even ({v | ∃ w, R v w} : Set X).ncard := by
  classical
  let Rg : SimpleGraph X := ⟨fun a b => R a b, ⟨fun a b h => hs a b h⟩, ⟨fun a h => hi a h⟩⟩
  have hdeg : ∀ v, Rg.degree v = if ∃ w, R v w then 1 else 0 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases h : ∃ w, R v w
    · obtain ⟨w, hw⟩ := h
      rw [if_pos ⟨w, hw⟩, Finset.card_eq_one]
      refine ⟨w, ?_⟩
      ext b
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      exact ⟨fun hb => hf v b w hb hw, fun hb => hb ▸ hw⟩
    · rw [if_neg h, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro b hb
      exact h ⟨b, by simpa using hb⟩
  have := Rg.sum_degrees_eq_twice_card_edges
  simp only [hdeg] at this
  rw [Finset.sum_boole] at this
  have e : ({v | ∃ w, R v w} : Set X).ncard = (Finset.univ.filter (fun v => ∃ w, R v w)).card := by
    rw [← Set.ncard_coe_finset]; congr; ext; simp
  rw [e]
  exact ⟨Rg.edgeFinset.card, by simpa [two_mul] using this⟩
lemma cov_parity_sub {J J' : SimpleGraph X} (hle : J ≤ J') {Δ : ℕ} {g : X → X → Fin Δ}
    (hg : PCol J' g) (q : X → Prop) (hq : ∀ u v, J'.Adj u v → ¬ J.Adj u v → (q u ↔ q v)) (c : Fin Δ) :
    ({v | q v ∧ Cov J' g c v} : Set X).ncard % 2 = ({v | q v ∧ Cov J g c v} : Set X).ncard % 2 := by
  set N : Set X := {v | ∃ w, q v ∧ J'.Adj v w ∧ ¬ J.Adj v w ∧ g v w = c} with hN
  have hB : ({v | q v ∧ Cov J' g c v} : Set X) = {v | q v ∧ Cov J g c v} ∪ N := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_union, hN, Cov]
    constructor
    · rintro ⟨h1, w, hw, hgw⟩
      by_cases hj : J.Adj v w
      · exact Or.inl ⟨h1, w, hj, hgw⟩
      · exact Or.inr ⟨w, h1, hw, hj, hgw⟩
    · rintro (⟨h1, w, hw, hfw⟩ | ⟨w, h1, hw, -, hgw⟩)
      · exact ⟨h1, w, hle hw, hfw⟩
      · exact ⟨h1, w, hw, hgw⟩
  have hdisj : Disjoint ({v | q v ∧ Cov J g c v} : Set X) N := by
    rw [Set.disjoint_left]
    rintro v ⟨-, w, hw, hfw⟩ ⟨w', -, hw', hnw', hgw'⟩
    obtain rfl := hg.2 v w w' (hle hw) hw' (hfw.trans hgw'.symm)
    exact hnw' hw
  have hNe : Even N.ncard := even_matched (fun v w => q v ∧ J'.Adj v w ∧ ¬ J.Adj v w ∧ g v w = c)
    (fun a b ⟨h1, h2, h3, h4⟩ => ⟨(hq a b h2 h3).1 h1, h2.symm, fun h => h3 h.symm,
      (hg.1 a b h2).symm.trans h4⟩)
    (fun a b b' ⟨_, h2, _, h4⟩ ⟨_, h2', _, h4'⟩ => hg.2 a b b' h2 h2' (h4.trans h4'.symm))
    (fun a ⟨_, h2, _⟩ => J'.loopless.irrefl a h2)
  rw [hB, Set.ncard_union_eq hdisj]
  obtain ⟨t, ht⟩ := hNe
  omega
end CovGen
section FiltLemmas
variable {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
open Classical in
lemma filt_x (x y : W) (hxy : H.Adj x y) :
    (Finset.univ.filter (fun w => H.Adj x w ∧ ¬ (s(x, w) = s(x, y) ∨ s(w, x) = s(x, y)))).card =
      H.degree x - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_erase_of_mem
    ((SimpleGraph.mem_neighborFinset _ _ _).2 hxy)]
  congr 1; ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
    SimpleGraph.mem_neighborFinset]
  have hne : x ≠ y := hxy.ne
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    rintro rfl; exact h2 (Or.inl rfl)
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    intro h
    simp only [Sym2.eq_iff] at h
    tauto
open Classical in
lemma filt_y (x y : W) (hxy : H.Adj x y) :
    (Finset.univ.filter (fun w => H.Adj y w ∧ ¬ (s(y, w) = s(x, y) ∨ s(w, y) = s(x, y)))).card =
      H.degree y - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_erase_of_mem
    ((SimpleGraph.mem_neighborFinset _ _ _).2 hxy.symm)]
  congr 1; ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
    SimpleGraph.mem_neighborFinset]
  have hne : x ≠ y := hxy.ne
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    rintro rfl; exact h2 (Or.inr (by rw [Sym2.eq_swap]))
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    intro h
    simp only [Sym2.eq_iff] at h
    tauto
open Classical in
lemma filt_other (x y v : W) (hx : v ≠ x) (hy : v ≠ y) :
    (Finset.univ.filter (fun w => H.Adj v w ∧ ¬ (s(v, w) = s(x, y) ∨ s(w, v) = s(x, y)))).card =
      H.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1; ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    intro h'
    simp only [Sym2.eq_iff] at h'
    tauto
end FiltLemmas
open Classical in
lemma exists_Dcol {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (x y : W) (hxy : H.Adj x y) (hΔ : 0 < H.maxDegree)
    (hc : Colourable (H.deleteEdges {s(x, y)}) H.maxDegree) :
    ∃ F : (W ⊕ Leaf H H.maxDegree) → (W ⊕ Leaf H H.maxDegree) → Fin H.maxDegree,
      PCol (bdry H H.maxDegree (fun a b => s(a, b) = s(x, y))) F ∧
      (∀ v, v ≠ x → v ≠ y → ∀ c, Cov (bdry H H.maxDegree (fun a b => s(a, b) = s(x, y))) F c (Sum.inl v)) ∧
      (Finset.univ.filter (fun c => ¬ Cov (bdry H H.maxDegree (fun a b => s(a, b) = s(x, y))) F c
        (Sum.inl x))).card ≤ 1 ∧
      (Finset.univ.filter (fun c => ¬ Cov (bdry H H.maxDegree (fun a b => s(a, b) = s(x, y))) F c
        (Sum.inl y))).card ≤ 1 := by
  set Δ := H.maxDegree with hΔdef
  set H' := H.deleteEdges {s(x, y)} with hH'
  obtain ⟨c₀, hs, hp⟩ := hc
  have hH'adj : ∀ a b, H'.Adj a b ↔ H.Adj a b ∧ ¬ s(a, b) = s(x, y) := by
    intro a b; simp [hH', SimpleGraph.deleteEdges_adj]
  set D := bdry H Δ (fun a b => s(a, b) = s(x, y)) with hD
  have hDadj : ∀ a b, D.Adj (Sum.inl a) (Sum.inl b) ↔ H'.Adj a b := by
    intro a b
    show H.Adj a b ∧ ¬ (s(a, b) = s(x, y) ∨ s(b, a) = s(x, y)) ↔ _
    rw [hH'adj, Sym2.eq_swap (a := b) (b := a)]
    simp
  have hdegle : ∀ v, H'.degree v ≤ H.degree v := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    apply Finset.card_le_card
    intro w hw
    simp only [SimpleGraph.mem_neighborFinset] at hw ⊢
    exact ((hH'adj _ _).1 hw).1
  have hι : ∀ v, ∃ ι : Fin (Δ - H.degree v) → Fin Δ, Function.Injective ι ∧
      ∀ j w, H'.Adj v w → c₀ v w ≠ ι j := by
    intro v
    have hcard := card_notCov (J := H') ⟨hs, hp⟩ v
    have hle : Fintype.card (Fin (Δ - H.degree v)) ≤
        Fintype.card ↥(Finset.univ.filter (fun c => ¬ Cov H' c₀ c v)) := by
      rw [Fintype.card_fin, Fintype.card_coe, hcard]
      have := hdegle v
      omega
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
    refine ⟨fun j => (e j).1, fun a b h => e.injective (Subtype.ext h), ?_⟩
    intro j w hw heq
    have := (e j).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this ⟨w, hw, heq⟩
  choose ι hιinj hιmiss using hι
  let FL : W → Leaf H Δ → Fin Δ := fun a l =>
    if h : l.1 = a then ι a ⟨l.2.1, by rw [← h]; exact l.2.2⟩ else ⟨0, hΔ⟩
  let F : (W ⊕ Leaf H Δ) → (W ⊕ Leaf H Δ) → Fin Δ := fun p q =>
    match p, q with
    | Sum.inl a, Sum.inl b => c₀ a b
    | Sum.inl a, Sum.inr l => FL a l
    | Sum.inr l, Sum.inl a => FL a l
    | Sum.inr _, Sum.inr _ => ⟨0, hΔ⟩
  have hFL_inj : ∀ a (l l' : Leaf H Δ), l.1 = a → l'.1 = a → FL a l = FL a l' → l = l' := by
    intro a l l' h h' e
    simp only [FL, dif_pos h, dif_pos h'] at e
    have := hιinj a e
    obtain ⟨a1, j⟩ := l
    obtain ⟨a2, j'⟩ := l'
    simp only at h h'
    subst h; subst h'
    simp only [Fin.mk.injEq] at this
    rw [Fin.ext this]
  have hFL_miss : ∀ a (l : Leaf H Δ), l.1 = a → ∀ w, H'.Adj a w → c₀ a w ≠ FL a l := by
    intro a l h w hw
    simp only [FL, dif_pos h]
    exact hιmiss a _ w hw
  have hPCol : PCol D F := by
    refine ⟨?_, ?_⟩
    · intro p q hpq
      rcases p with a | l <;> rcases q with b | l'
      · exact (hs a b ((hDadj a b).1 hpq) : c₀ a b = c₀ b a)
      · rfl
      · rfl
      · exact (hpq : False).elim
    · intro p q q' hq hq' e
      rcases p with a | l
      · rcases q with b | m <;> rcases q' with b' | m'
        · exact congrArg Sum.inl (hp a b b' ((hDadj a b).1 hq) ((hDadj a b').1 hq') (e : c₀ a b = c₀ a b'))
        · exfalso
          have hm' : m'.1 = a := hq'
          exact hFL_miss a m' hm' b ((hDadj a b).1 hq) e
        · exfalso
          have hm : m.1 = a := hq
          exact hFL_miss a m hm b' ((hDadj a b').1 hq') e.symm
        · have hm : m.1 = a := hq
          have hm' : m'.1 = a := hq'
          exact congrArg Sum.inr (hFL_inj a m m' hm hm' e)
      · have h1 : q = Sum.inl l.1 := by
          rcases q with b | m
          · exact congrArg Sum.inl (show b = l.1 from (show l.1 = b from hq).symm)
          · exact (hq : False).elim
        have h2 : q' = Sum.inl l.1 := by
          rcases q' with b | m
          · exact congrArg Sum.inl (show b = l.1 from (show l.1 = b from hq').symm)
          · exact (hq' : False).elim
        rw [h1, h2]
  have hdegD : ∀ v, D.degree (Sum.inl v) = Δ - (if v = x ∨ v = y then 1 else 0) := by
    intro v
    rw [bdry_degree_inl]
    have hd := H.degree_le_maxDegree v
    by_cases hv : v = x ∨ v = y
    · rw [if_pos hv]
      rcases hv with rfl | rfl
      · rw [filt_x H v y hxy]
        have : 1 ≤ H.degree v := Finset.card_pos.2 ⟨y, by simpa using hxy⟩
        omega
      · rw [filt_y H x v hxy]
        have : 1 ≤ H.degree v := Finset.card_pos.2 ⟨x, by simpa using hxy.symm⟩
        omega
    · rw [if_neg hv, filt_other H x y v (by tauto) (by tauto)]
      omega
  refine ⟨F, hPCol, ?_, ?_, ?_⟩
  · intro v hx hy c
    refine OverfullExplicit.Leaves.Repair.RepairD.cov_of_deg _ hPCol (u := Sum.inl v) ?_ c
    rw [hdegD, if_neg (by tauto)]; rfl
  · have := card_notCov hPCol (Sum.inl x)
    rw [this, hdegD, if_pos (Or.inl rfl)]; omega
  · have := card_notCov hPCol (Sum.inl y)
    rw [this, hdegD, if_pos (Or.inr rfl)]; omega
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
open Classical in
lemma pairs_eq_twice_edges (X : Finset V) :
    ((X ×ˢ X).filter (fun p => G.Adj p.1 p.2)).card = 2 * (G.induce (X : Set V)).edgeFinset.card := by
  rw [← SimpleGraph.dart_card_eq_twice_card_edges, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun d _ => (d.fst.1, d.snd.1)) ?_ ?_ ?_
  · intro d _
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨d.fst.2, d.snd.2⟩, d.adj⟩
  · intro d1 _ d2 _ h
    simp only [Prod.mk.injEq] at h
    apply SimpleGraph.Dart.ext
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨⟨(⟨p.1, hp.1.1⟩, ⟨p.2, hp.1.2⟩), hp.2⟩, Finset.mem_univ _, rfl⟩
end PairsEarly
lemma mulmod2 (a c : ℕ) : (a * (c % 2)) % 2 = (c * a) % 2 := by
  rcases Nat.mod_two_eq_zero_or_one c with h | h
  · obtain ⟨k, hk⟩ : ∃ k, c = 2 * k := ⟨c / 2, by omega⟩
    subst hk; simp [Nat.mul_mod, mul_comm]
  · obtain ⟨k, hk⟩ : ∃ k, c = 2 * k + 1 := ⟨c / 2, by omega⟩
    subst hk; rw [h, mul_one, show (2*k+1)*a = a + 2*(k*a) by ring]; omega
section BoundaryData
variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
  (gp : GoodPart H)
def Ain (a b : W) : Prop := gp.part a = gp.part b ∧ gp.part a ≠ none
instance Ain.dec (a b : W) : Decidable (Ain gp a b) := by unfold Ain; infer_instance
noncomputable def J0 : SimpleGraph (W ⊕ Leaf H H.maxDegree) := bdry H H.maxDegree (Ain gp)
lemma Ain_symm (a b : W) : Ain gp a b → Ain gp b a := by
  rintro ⟨h1, h2⟩
  exact ⟨h1.symm, by rw [← h1]; exact h2⟩
lemma Cg_Ain {a b : W} (h : (Cg gp).Adj a b) : Ain gp a b := ⟨h.2.1, h.2.2.1⟩
lemma J0_le_Jp : J0 gp ≤ Jp gp := bdry_anti fun _ _ => Cg_Ain gp
open Classical in
lemma J0_degree_U (v : W) (hv : gp.part v = none) : (J0 gp).degree (Sum.inl v) = H.maxDegree := by
  classical
  unfold J0
  rw [bdry_degree_inl]
  have : (Finset.univ.filter (fun w => H.Adj v w ∧ ¬ (Ain gp v w ∨ Ain gp w v))).card = H.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      rintro (h1 | h1)
      · exact h1.2 hv
      · exact h1.2 (by rw [h1.1]; exact hv)
  rw [this]
  have := H.degree_le_maxDegree v
  omega
open Classical in
lemma Jp_degree_inl' (v : W) : (Jp gp).degree (Sum.inl v) = H.maxDegree - (Cg gp).degree v := by
  rw [Jp_degree_inl]
  have h5 := degree_split H (Cg gp) (Cg_le gp) v
  have h6 := H.degree_le_maxDegree v
  omega
open Classical in
lemma Jp_degree_inr (l : Leaf H H.maxDegree) : (Jp gp).degree (Sum.inr l) = 1 :=
  bdry_degree_inr H H.maxDegree _ l
open Classical in
lemma degree_mono_of_le {X : Type} [Fintype X] {G G' : SimpleGraph X} (h : G ≤ G') (v : X) :
    G.degree v ≤ G'.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_le_card
  intro w hw
  simp only [SimpleGraph.mem_neighborFinset] at hw ⊢
  exact h hw
open Classical in
lemma J0_degree_nonU (v : W) (hv : gp.part v ≠ none) : ((J0 gp).degree (Sum.inl v) : ℝ) ≤ gp.hv := by
  have h1 := degree_mono_of_le (J0_le_Jp gp) (Sum.inl v)
  rw [Jp_degree_inl'] at h1
  have h2 := Cg_deg_ge gp v hv
  have h3 : (((J0 gp).degree (Sum.inl v) : ℕ) : ℝ) ≤ ((H.maxDegree - (Cg gp).degree v : ℕ) : ℝ) :=
    Nat.cast_le.2 h1
  have h4 : (Cg gp).degree v ≤ H.maxDegree := by
    have := degree_split H (Cg gp) (Cg_le gp) v
    have := H.degree_le_maxDegree v
    omega
  rw [Nat.cast_sub h4] at h3
  linarith
open Classical in
lemma sum_deg_Jp_le :
    (∑ p : W ⊕ Leaf H H.maxDegree, (((Jp gp).degree p : ℕ) : ℝ)) ≤
      gp.hE + gp.hu * H.maxDegree := by
  rw [Fintype.sum_sum_type]
  have hl : ∑ l : Leaf H H.maxDegree, (((Jp gp).degree (Sum.inr l) : ℕ) : ℝ) =
      (Fintype.card (Leaf H H.maxDegree) : ℝ) := by
    simp [Jp_degree_inr]
  have hcard : Fintype.card (Leaf H H.maxDegree) = ∑ v : W, (H.maxDegree - H.degree v) := by
    simp [Fintype.card_sigma]
  have hcardR : (Fintype.card (Leaf H H.maxDegree) : ℝ) = ∑ v : W, ((H.maxDegree : ℝ) - H.degree v) := by
    rw [hcard, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [Nat.cast_sub (H.degree_le_maxDegree v)]
  have hv : ∀ v : W, (((Jp gp).degree (Sum.inl v) : ℕ) : ℝ) ≤
      (if gp.part v = none then (H.maxDegree : ℝ) else 0) +
      (if gp.part v ≠ none then (H.maxDegree : ℝ) - ∑ w, AM H gp.part gp.bip gp.side v w else 0) := by
    intro v
    by_cases hv : gp.part v = none
    · simp only [hv, if_true, ne_eq, not_true_eq_false, if_false, add_zero]
      have := Jp_degree_inl' gp v
      have : (Jp gp).degree (Sum.inl v) ≤ H.maxDegree := by omega
      exact_mod_cast this
    · simp only [hv, if_false, ne_eq, not_false_eq_true, if_true, zero_add]
      have h2 := Jp_degree_inl' gp v
      have h4 : (Cg gp).degree v ≤ H.maxDegree := by
        have := degree_split H (Cg gp) (Cg_le gp) v
        have := H.degree_le_maxDegree v
        omega
      rw [h2, Nat.cast_sub h4, AM_sum_eq]
  have hsumv : ∑ v : W, (((Jp gp).degree (Sum.inl v) : ℕ) : ℝ) ≤
      gp.hu * H.maxDegree + ∑ v ∈ Finset.univ.filter (fun v => gp.part v ≠ none),
        ((H.maxDegree : ℝ) - ∑ w, AM H gp.part gp.bip gp.side v w) := by
    refine (Finset.sum_le_sum (fun v _ => hv v)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_filter]
    refine add_le_add ?_ le_rfl
    have : ∑ v : W, (if gp.part v = none then (H.maxDegree : ℝ) else 0) =
        ((Finset.univ.filter (fun v => gp.part v = none)).card : ℝ) * H.maxDegree := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [this]
    have hU := gp.hU
    have e : ({v | gp.part v = none} : Set W).ncard = (Finset.univ.filter (fun v => gp.part v = none)).card := by
      rw [Set.ncard_eq_toFinset_card']; simp
    rw [e] at hU
    exact mul_le_mul_of_nonneg_right hU (Nat.cast_nonneg _)
  have hdef := gp.hdef
  rw [hl, hcardR]
  linarith
end BoundaryData
section Labels
variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
  (gp : GoodPart H) (lab : Fin 5 → Fin 4)
def pl : W ⊕ Leaf H H.maxDegree → Option (Fin 4) :=
  Sum.elim (fun v => (gp.part v).map lab) (fun _ => some 3)
structure LabOK : Prop where
  inj : ∀ v w i j, gp.part v = some i → gp.part w = some j → lab i = lab j → i = j
  lt3 : ∀ v i, gp.part v = some i → (lab i).val < 3
variable {gp lab}
lemma pl_inl_none (v : W) : pl gp lab (Sum.inl v) = none ↔ gp.part v = none := by
  simp [pl]
lemma pl_inl_eq (hl : LabOK gp lab) (v w : W) :
    pl gp lab (Sum.inl v) = pl gp lab (Sum.inl w) ↔ gp.part v = gp.part w := by
  simp only [pl, Sum.elim_inl]
  rcases hv : gp.part v with _ | i <;> rcases hw : gp.part w with _ | j
  · simp
  · simp
  · simp
  · simp only [Option.map_some, Option.some.injEq]
    constructor
    · intro h; exact hl.inj v w i j hv hw h
    · intro h; rw [h]
lemma pl_inl_ne3 (hl : LabOK gp lab) (v : W) : pl gp lab (Sum.inl v) ≠ some 3 := by
  simp only [pl, Sum.elim_inl]
  rcases hv : gp.part v with _ | i
  · simp
  · simp only [Option.map_some, ne_eq, Option.some.injEq]
    intro h
    have := hl.lt3 v i hv
    rw [h] at this
    simp at this
lemma pl_inr (l : Leaf H H.maxDegree) : pl gp lab (Sum.inr l) = some 3 := rfl
lemma J0_label_adj (hl : LabOK gp lab) :
    ∀ x y, (J0 gp).Adj x y → pl gp lab x = none ∨ pl gp lab y = none ∨ pl gp lab x ≠ pl gp lab y := by
  intro x y h
  rcases x with a | l <;> rcases y with b | l'
  · have h' : H.Adj a b ∧ ¬ (Ain gp a b ∨ Ain gp b a) := h
    by_cases ha : gp.part a = none
    · left; exact (pl_inl_none a).2 ha
    · right; right
      intro he
      rw [pl_inl_eq hl] at he
      exact h'.2 (Or.inl ⟨he, ha⟩)
  · right; right
    rw [pl_inr]; exact pl_inl_ne3 hl a
  · right; right
    rw [pl_inr]; exact (pl_inl_ne3 hl b).symm
  · exact (h : False).elim
open Classical in
lemma J0_pl_none_degree (v : W ⊕ Leaf H H.maxDegree) (hv : pl gp lab v = none) :
    (J0 gp).degree v = H.maxDegree := by
  rcases v with a | l
  · exact J0_degree_U gp a ((pl_inl_none a).1 hv)
  · exact absurd hv (by simp [pl])
open Classical in
lemma J0_degree_part (v : W) (hv : gp.part v ≠ none) :
    (J0 gp).degree (Sum.inl v) +
      (Finset.univ.filter (fun w => H.Adj v w ∧ gp.part w = gp.part v)).card = H.maxDegree := by
  unfold J0
  rw [bdry_degree_inl]
  have hF : (Finset.univ.filter (fun w => H.Adj v w ∧ ¬ (Ain gp v w ∨ Ain gp w v))) =
      (H.neighborFinset v).filter (fun w => ¬ gp.part w = gp.part v) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun h => h2 (Or.inr ⟨h, ?_⟩)⟩
      rw [h]; exact hv
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rintro (h | h)
      · exact h2 h.1.symm
      · exact h2 h.1
  have hC : (Finset.univ.filter (fun w => H.Adj v w ∧ gp.part w = gp.part v)) =
      (H.neighborFinset v).filter (fun w => gp.part w = gp.part v) := by
    ext w; simp [SimpleGraph.mem_neighborFinset]
  rw [hF, hC]
  have h1 := Finset.card_filter_add_card_filter_not (s := H.neighborFinset v) (fun w => gp.part w = gp.part v)
  rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
  have h2 := H.degree_le_maxDegree v
  omega
open Classical in
noncomputable def pp (gp : GoodPart H) (lab : Fin 5 → Fin 4) : Fin 4 → ℕ := fun j =>
  if j = 3 then Fintype.card W % 2
  else (Finset.univ.filter (fun v : W => pl gp lab (Sum.inl v) = some j)).card % 2
lemma pN_even (S : Finset W) : Even (pN H S) := by
  rw [pN_eq_card, pairs_eq_twice_edges]
  exact ⟨_, by ring⟩
open Classical in
lemma J0_parity (hl : LabOK gp lab) (j : Fin 4) :
    (∑ p : W ⊕ Leaf H H.maxDegree, if pl gp lab p = some j then (J0 gp).degree p else 0) % 2 =
      H.maxDegree * pp gp lab j % 2 := by
  rw [Fintype.sum_sum_type]
  by_cases hj : j = 3
  · subst hj
    have h1 : ∑ v : W, (if pl gp lab (Sum.inl v) = some 3 then (J0 gp).degree (Sum.inl v) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro v _; rw [if_neg (pl_inl_ne3 hl v)]
    have h2 : ∑ l : Leaf H H.maxDegree, (if pl gp lab (Sum.inr l) = some 3 then (J0 gp).degree (Sum.inr l) else 0)
        = ∑ v : W, (H.maxDegree - H.degree v) := by
      have : ∀ l : Leaf H H.maxDegree, (if pl gp lab (Sum.inr l) = some 3 then (J0 gp).degree (Sum.inr l) else 0) = 1 := by
        intro l; rw [pl_inr, if_pos rfl]; exact bdry_degree_inr H H.maxDegree _ l
      simp only [this, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      simp [Fintype.card_sigma]
    rw [h1, h2, zero_add]
    have h3 := H.sum_degrees_eq_twice_card_edges
    have h4 : ∑ v : W, (H.maxDegree - H.degree v) + ∑ v : W, H.degree v = ∑ v : W, H.maxDegree := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun v _ => by have := H.degree_le_maxDegree v; omega)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h4
    simp only [pp, if_true]
    rw [h3] at h4
    have := mulmod2 H.maxDegree (Fintype.card W)
    omega
  · have h2 : ∑ l : Leaf H H.maxDegree, (if pl gp lab (Sum.inr l) = some j then (J0 gp).degree (Sum.inr l) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro l _
      rw [pl_inr, if_neg]
      intro h; exact hj (Option.some.inj h).symm
    rw [h2, add_zero]
    set Vj := Finset.univ.filter (fun v : W => pl gp lab (Sum.inl v) = some j) with hVj
    have hsum : ∑ v : W, (if pl gp lab (Sum.inl v) = some j then (J0 gp).degree (Sum.inl v) else 0) =
        ∑ v ∈ Vj, (J0 gp).degree (Sum.inl v) := by
      rw [hVj, Finset.sum_filter]
    rw [hsum]
    have hmem : ∀ v ∈ Vj, gp.part v ≠ none := by
      intro v hv
      simp only [hVj, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      intro h
      rw [← pl_inl_none] at h
      rw [hv] at h; exact absurd h (by simp)
    have hdeg : ∀ v ∈ Vj, (J0 gp).degree (Sum.inl v) + (Finset.univ.filter (fun w => H.Adj v w ∧ gp.part w = gp.part v)).card = H.maxDegree :=
      fun v hv => J0_degree_part (gp := gp) v (hmem v hv)
    have hc : ∀ v ∈ Vj, (Finset.univ.filter (fun w => H.Adj v w ∧ gp.part w = gp.part v)).card =
        ∑ w, (if v ∈ Vj ∧ w ∈ Vj ∧ H.Adj v w then 1 else 0) := by
      intro v hv
      rw [← Finset.card_filter]
      congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨hv, ?_, h1⟩
        simp only [hVj, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        rw [← hv, pl_inl_eq hl]; exact h2
      · rintro ⟨-, h2, h1⟩
        refine ⟨h1, ?_⟩
        simp only [hVj, Finset.mem_filter, Finset.mem_univ, true_and] at hv h2
        have := (pl_inl_eq hl w v).1 (h2.trans hv.symm)
        exact this
    have hsumc : ∑ v ∈ Vj, (Finset.univ.filter (fun w => H.Adj v w ∧ gp.part w = gp.part v)).card = pN H Vj := by
      unfold pN
      rw [Finset.sum_congr rfl hc]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => a ∈ Vj)]
      have : ∑ a ∈ Finset.univ.filter (fun a => ¬ a ∈ Vj), ∑ b, (if a ∈ Vj ∧ b ∈ Vj ∧ H.Adj a b then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero; intro a ha
        simp only [Finset.mem_filter] at ha
        apply Finset.sum_eq_zero; intro b _; simp [ha.2]
      rw [this, add_zero]
      have h' : Finset.univ.filter (fun a => a ∈ Vj) = Vj := by ext; simp
      rw [h']
    have hev := pN_even (H := H) Vj
    have htot : ∑ v ∈ Vj, (J0 gp).degree (Sum.inl v) + pN H Vj = Vj.card * H.maxDegree := by
      rw [← hsumc, ← Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl hdeg]
      simp
    simp only [pp, if_neg hj]
    obtain ⟨t, ht⟩ := hev
    have := mulmod2 H.maxDegree Vj.card
    have e : (Finset.univ.filter (fun v : W => pl gp lab (Sum.inl v) = some j)) = Vj := hVj.symm
    rw [e]
    omega
lemma PCol_mono {X : Type} {G G' : SimpleGraph X} {Δ : ℕ} {f : X → X → Fin Δ} (h : G ≤ G')
    (hf : PCol G' f) : PCol G f :=
  ⟨fun v w hvw => hf.1 v w (h hvw), fun v w w' h1 h2 e => hf.2 v w w' (h h1) (h h2) e⟩
lemma exists_Cg_edge {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (hm : Fintype.card W < 3 * H.maxDegree) : ∃ x y, (Cg gp).Adj x y := by
  classical
  obtain ⟨v, hv⟩ := gp.hne
  have h1 := Cg_deg_ge gp v hv
  have h2 := gp.h6
  have hpos : 0 < (Cg gp).degree v := by
    have : (0 : ℝ) < ((Cg gp).degree v : ℕ) := by
      have hm0 : (0 : ℝ) ≤ Fintype.card W := Nat.cast_nonneg _
      linarith
    exact_mod_cast this
  obtain ⟨y, hy⟩ := (SimpleGraph.degree_pos_iff_exists_adj _ _).1 hpos
  exact ⟨v, y, hy⟩
lemma J0_le_De {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (x y : W) (hxy : (Cg gp).Adj x y) :
    J0 gp ≤ bdry H H.maxDegree (fun a b => s(a, b) = s(x, y)) := by
  refine bdry_anti fun c d hcd => ?_
  rcases Sym2.eq_iff.1 hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Cg_Ain gp hxy
  · exact Ain_symm gp _ _ (Cg_Ain gp hxy)
end Labels
section E7
variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
  (gp : GoodPart H) (lab : Fin 5 → Fin 4)
def GoodCol (f : (W ⊕ Leaf H H.maxDegree) → (W ⊕ Leaf H H.maxDegree) → Fin H.maxDegree)
    (c : Fin H.maxDegree) : Prop :=
  (∀ u, pl gp lab u = none → Cov (J0 gp) f c u) ∧
    ∀ i, (({v | pl gp lab v = some i ∧ Cov (J0 gp) f c v} : Set _).ncard + pp gp lab i) % 2 = 0
variable {gp lab}
open Classical in
lemma J0_E7 (hl : LabOK gp lab) (hm : Fintype.card W < 3 * H.maxDegree)
    (hΔ : 0 < H.maxDegree)
    (hmin : ∀ e ∈ H.edgeSet, Colourable (H.deleteEdges {e}) H.maxDegree) :
    ∃ f, PCol (J0 gp) f ∧ ({c | ¬ GoodCol gp lab f c} : Set (Fin H.maxDegree)).ncard ≤ 2 := by
  obtain ⟨x, y, hxy⟩ := exists_Cg_edge gp hm
  have hH : H.Adj x y := Cg_le gp hxy
  obtain ⟨F, hF, hcov, hx, hy⟩ := exists_Dcol H x y hH hΔ (hmin _ (H.mem_edgeSet.2 hH))
  set De := bdry H H.maxDegree (fun a b => s(a, b) = s(x, y)) with hDe
  have hle : J0 gp ≤ De := J0_le_De gp x y hxy
  refine ⟨F, PCol_mono hle hF, ?_⟩
  have hnew : ∀ p q, De.Adj p q → ¬ (J0 gp).Adj p q →
      pl gp lab p = pl gp lab q ∧ pl gp lab p ≠ none := by
    intro p q h h'
    obtain ⟨a, b, rfl, rfl, hA⟩ := bdry_new h h'
    have hA : Ain gp a b := hA.elim id (Ain_symm gp _ _)
    exact ⟨(pl_inl_eq hl a b).2 hA.1, fun hn => hA.2 ((pl_inl_none a).1 hn)⟩
  set exc : Finset (Fin H.maxDegree) :=
    Finset.univ.filter (fun c => ¬ Cov De F c (Sum.inl x)) ∪
      Finset.univ.filter (fun c => ¬ Cov De F c (Sum.inl y)) with hexc
  have hgood : ∀ c, c ∉ exc → GoodCol gp lab F c := by
    intro c hc
    have hall : ∀ v : W, Cov De F c (Sum.inl v) := by
      intro v
      by_cases hvx : v = x
      · subst hvx; by_contra h; exact hc (Finset.mem_union_left _ (by simpa using h))
      by_cases hvy : v = y
      · subst hvy; by_contra h; exact hc (Finset.mem_union_right _ (by simpa using h))
      exact hcov v hvx hvy c
    refine ⟨fun u hu => ?_, fun j => ?_⟩
    · rcases u with v | l
      · obtain ⟨w, hw, hFw⟩ := hall v
        exact ⟨w, by_contra fun hn => (hnew _ _ hw hn).2 hu, hFw⟩
      · exact absurd hu (by simp [pl])
    have h1 : ({v | pl gp lab v = some j ∧ Cov De F c v} : Set _).ncard % 2 =
        ({v | pl gp lab v = some j ∧ Cov (J0 gp) F c v} : Set _).ncard % 2 :=
      cov_parity_sub hle hF _ (fun u v h h' => by rw [(hnew u v h h').1]) c
    by_cases hj : j = 3
    ·
      subst hj
      have hT : Even ({v | ∃ w, De.Adj v w ∧ F v w = c} : Set _).ncard :=
        even_matched (fun v w => De.Adj v w ∧ F v w = c)
          (fun a b ⟨h1, h2⟩ => ⟨h1.symm, (hF.1 a b h1).symm.trans h2⟩)
          (fun a b b' ⟨h1, h2⟩ ⟨h1', h2'⟩ => hF.2 a b b' h1 h1' (h2.trans h2'.symm))
          (fun a ⟨h1, _⟩ => De.loopless.irrefl a h1)
      have hsplit : ({v | ∃ w, De.Adj v w ∧ F v w = c} : Set _) =
          Set.range Sum.inl ∪ {v | pl gp lab v = some 3 ∧ Cov De F c v} := by
        ext (a | l)
        · simp only [Set.mem_union, Set.mem_range, exists_apply_eq_apply, true_or, iff_true]
          exact hall a
        · simp [pl, Cov]
      have hdisj : Disjoint (Set.range (Sum.inl : W → W ⊕ Leaf H H.maxDegree))
          {v | pl gp lab v = some 3 ∧ Cov De F c v} := by
        rw [Set.disjoint_left]; rintro _ ⟨a, rfl⟩ ⟨h, -⟩; exact pl_inl_ne3 hl a h
      rw [hsplit, Set.ncard_union_eq hdisj, Set.ncard_range_of_injective Sum.inl_injective,
        Nat.card_eq_fintype_card] at hT
      simp only [pp, if_true]
      obtain ⟨t, ht⟩ := hT
      omega
    ·
      have hS : ({v | pl gp lab v = some j ∧ Cov De F c v} : Set _) =
          Sum.inl '' ↑(Finset.univ.filter (fun v : W => pl gp lab (Sum.inl v) = some j)) := by
        ext (a | l)
        · simp only [Set.mem_setOf_eq, Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and,
            Sum.inl.injEq, exists_eq_right]
          exact ⟨fun h => h.1, fun h => ⟨h, hall a⟩⟩
        · simp [pl, Ne.symm hj]
      rw [hS, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_coe_finset] at h1
      simp only [pp, if_neg hj]
      omega
  refine le_trans (Set.ncard_le_ncard (t := (exc : Set (Fin H.maxDegree))) ?_ (Set.toFinite _)) ?_
  · intro c hc
    by_contra hcx
    exact hc (hgood c hcx)
  · rw [Set.ncard_coe_finset]; exact (Finset.card_union_le _ _).trans (by omega)
end E7
section Dcut
variable {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
def Dg : SimpleGraph (W ⊕ Leaf H H.maxDegree) := bdry H H.maxDegree (fun _ _ => False)
open Classical in
lemma Dg_adj_inl (a b : W) : (Dg H).Adj (Sum.inl a) (Sum.inl b) ↔ H.Adj a b := by
  show H.Adj a b ∧ ¬ (False ∨ False) ↔ _
  simp
open Classical in
lemma Dg_degree_inl (v : W) : (Dg H).degree (Sum.inl v) = H.maxDegree := by
  have h := bdry_degree_inl H H.maxDegree (fun _ _ => False) v
  have e : (Finset.univ.filter (fun w => H.Adj v w ∧ ¬ ((fun _ _ => False : W → W → Prop) v w ∨
      (fun _ _ => False : W → W → Prop) w v))).card = H.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext w
    simp
  rw [e] at h
  have := H.degree_le_maxDegree v
  show (bdry H H.maxDegree (fun _ _ => False)).degree (Sum.inl v) = _
  omega
open Classical in
lemma Dg_degree_inr (l : Leaf H H.maxDegree) : (Dg H).degree (Sum.inr l) = 1 := by
  classical
  exact bdry_degree_inr H H.maxDegree _ l
open Classical in
lemma pN_Dg_map (X : Finset W) :
    pN (Dg H) (X.map Function.Embedding.inl) = pN H X := by
  unfold pN
  rw [Fintype.sum_sum_type]
  have h2 : ∀ l : Leaf H H.maxDegree, (∑ q : W ⊕ Leaf H H.maxDegree,
      if Sum.inr l ∈ X.map Function.Embedding.inl ∧ q ∈ X.map Function.Embedding.inl ∧
        (Dg H).Adj (Sum.inr l) q then 1 else 0) = 0 := by
    intro l; apply Finset.sum_eq_zero; intro q _; simp
  simp only [h2, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Fintype.sum_sum_type]
  have h3 : ∀ l : Leaf H H.maxDegree, ((if (Sum.inl a : W ⊕ Leaf H H.maxDegree) ∈ X.map Function.Embedding.inl ∧
      (Sum.inr l : W ⊕ Leaf H H.maxDegree) ∈ X.map Function.Embedding.inl ∧
      (Dg H).Adj (Sum.inl a) (Sum.inr l) then 1 else 0 : ℕ)) = 0 := by
    intro l; simp
  simp only [h3, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  by_cases h : a ∈ X ∧ b ∈ X ∧ H.Adj a b
  · rw [if_pos h, if_pos]
    refine ⟨by simpa using h.1, by simpa using h.2.1, (Dg_adj_inl H a b).2 h.2.2⟩
  · rw [if_neg h, if_neg]
    rintro ⟨h1, h2, h3⟩
    exact h ⟨by simpa using h1, by simpa using h2, (Dg_adj_inl H a b).1 h3⟩
open Classical in
lemma cutN_Dg_map (X : Finset W) :
    cutN (Dg H) (X.map Function.Embedding.inl) + pN H X = H.maxDegree * X.card := by
  have h := deg_sum (Dg H) (X.map Function.Embedding.inl)
  rw [pN_Dg_map] at h
  rw [Finset.sum_map] at h
  have h2 : ∑ x ∈ X, (Dg H).degree ((Function.Embedding.inl : W ↪ W ⊕ Leaf H H.maxDegree) x) =
      X.card * H.maxDegree := by
    exact Finset.sum_const_nat (fun x _ => Dg_degree_inl H x)
  rw [h2] at h
  rw [mul_comm] at h
  omega
open Classical in
lemma cut_ge_of_odd (hfeas : ∀ X : Finset W, Odd X.card →
      ((X ×ˢ X).filter (fun p => H.Adj p.1 p.2)).card ≤ H.maxDegree * (X.card - 1))
    (X : Finset W) (hX : Odd X.card) :
    H.maxDegree ≤ cutN (Dg H) (X.map Function.Embedding.inl) := by
  have h1 := cutN_Dg_map H X
  have h2 := hfeas X hX
  rw [← pN_eq_card] at h2
  obtain ⟨j, hj⟩ : ∃ j, X.card = j + 1 := ⟨X.card - 1, by have := hX.pos; omega⟩
  rw [hj] at h1 h2
  simp only [Nat.add_sub_cancel] at h2
  nlinarith
open Classical in
lemma dN_le_two (hfeas : ∀ X : Finset W, Odd X.card →
      ((X ×ˢ X).filter (fun p => H.Adj p.1 p.2)).card ≤ H.maxDegree * (X.card - 1))
    (X : Finset W) (hX : Even X.card) (p : W ⊕ Leaf H H.maxDegree) :
    2 * dN (Dg H) (X.map Function.Embedding.inl) p ≤ cutN (Dg H) (X.map Function.Embedding.inl) := by
  set S := X.map (Function.Embedding.inl : W ↪ W ⊕ Leaf H H.maxDegree) with hS
  rcases p with a | l
  · by_cases ha : a ∈ X
    · have hmem : (Sum.inl a : W ⊕ Leaf H H.maxDegree) ∈ S := by simp [hS, ha]
      have h1 := toggle_erase (Dg H) S (Sum.inl a) hmem
      have e : S.erase (Sum.inl a) = (X.erase a).map Function.Embedding.inl := by
        ext p; rcases p with b | l <;> simp [hS]
      rw [e, Dg_degree_inl] at h1
      have hodd : Odd (X.erase a).card := by
        rw [Finset.card_erase_of_mem ha]
        obtain ⟨t, ht⟩ := hX
        have : 0 < X.card := Finset.card_pos.2 ⟨a, ha⟩
        exact ⟨t - 1, by omega⟩
      have := cut_ge_of_odd H hfeas _ hodd
      omega
    · have hmem : (Sum.inl a : W ⊕ Leaf H H.maxDegree) ∉ S := by simp [hS, ha]
      have h1 := toggle_insert (Dg H) S (Sum.inl a) hmem
      have e : insert (Sum.inl a) S = (insert a X).map Function.Embedding.inl := by
        ext p; rcases p with b | l <;> simp [hS]
      rw [e, Dg_degree_inl] at h1
      have hodd : Odd (insert a X).card := by
        rw [Finset.card_insert_of_notMem ha]
        obtain ⟨t, ht⟩ := hX
        exact ⟨t, by omega⟩
      have := cut_ge_of_odd H hfeas _ hodd
      omega
  ·
    have ht := toggle_insert (Dg H) S (Sum.inr l) (by simp [hS])
    rw [Dg_degree_inr] at ht
    have hcut := cutN_Dg_map H X
    obtain ⟨t, ht'⟩ := hX
    obtain ⟨s, hs⟩ := pN_even (H := H) X
    have hmul : H.maxDegree * (t + t) = H.maxDegree * t + H.maxDegree * t := by ring
    rw [hs, ht', ← hS] at hcut
    omega
end Dcut
section CutTransfer
variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
  {gp : GoodPart H} {lab : Fin 5 → Fin 4}
def Compat (gp : GoodPart H) (lab : Fin 5 → Fin 4) (S : Finset (W ⊕ Leaf H H.maxDegree))
    (I : Finset (Fin 4)) : Prop := ∀ v i, pl gp lab v = some i → (v ∈ S ↔ i ∈ I)
lemma J0_adj_iff_Dg (hl : LabOK gp lab) {S : Finset (W ⊕ Leaf H H.maxDegree)} {I : Finset (Fin 4)}
    (hc : Compat gp lab S I) (p q : W ⊕ Leaf H H.maxDegree) :
    ((J0 gp).Adj p q ∧ (p ∈ S ↔ q ∉ S)) ↔ ((Dg H).Adj p q ∧ (p ∈ S ↔ q ∉ S)) := by
  rcases p with a | l <;> rcases q with b | l'
  · constructor
    · rintro ⟨h, h2⟩
      exact ⟨(Dg_adj_inl H a b).2 ((h : H.Adj a b ∧ ¬ (Ain gp a b ∨ Ain gp b a)).1), h2⟩
    · rintro ⟨h, h2⟩
      refine ⟨⟨(Dg_adj_inl H a b).1 h, ?_⟩, h2⟩
      have key : Ain gp a b → False := by
        rintro ⟨h1, h3⟩
        obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 h3
        have e1 : pl gp lab (Sum.inl a) = some (lab i) := by simp [pl, hi]
        have e2 : pl gp lab (Sum.inl b) = some (lab i) := by simp [pl, ← h1, hi]
        have := hc _ _ e1
        have := hc _ _ e2
        simp_all
      rintro (h' | h')
      · exact key h'
      · exact key (Ain_symm gp _ _ h')
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
open Classical in
lemma d_eq_dN (hl : LabOK gp lab) {S : Finset (W ⊕ Leaf H H.maxDegree)} {I : Finset (Fin 4)}
    (hc : Compat gp lab S I) (v : W ⊕ Leaf H H.maxDegree) :
    ({w | (J0 gp).Adj v w ∧ (v ∈ S ↔ w ∉ S)} : Set _).ncard = dN (Dg H) S v := by
  have e : ({w | (J0 gp).Adj v w ∧ (v ∈ S ↔ w ∉ S)} : Set (W ⊕ Leaf H H.maxDegree)) =
      ↑(Finset.univ.filter (fun w => (Dg H).Adj v w ∧ (v ∈ S ↔ w ∉ S))) := by
    ext w
    simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_univ, true_and]
    exact J0_adj_iff_Dg hl hc v w
  rw [e, Set.ncard_coe_finset, Finset.card_filter]
  rfl
open Classical in
lemma compat_card (hl : LabOK gp lab) (Y : Finset W) (I : Finset (Fin 4))
    (hY : ∀ a i, pl gp lab (Sum.inl a) = some i → (a ∈ Y ↔ i ∈ I)) :
    Y.card = (Y.filter (fun a => pl gp lab (Sum.inl a) = none)).card +
      ∑ i ∈ I, (Finset.univ.filter (fun a : W => pl gp lab (Sum.inl a) = some i)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun a => pl gp lab (Sum.inl a))
    (t := (Finset.univ : Finset (Option (Fin 4)))) (fun _ _ => Finset.mem_univ _)]
  rw [Fintype.sum_option]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 4 => i ∈ I)]
  have h1 : Finset.univ.filter (fun i : Fin 4 => i ∈ I) = I := by ext; simp
  rw [h1]
  have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin 4 => ¬ i ∈ I),
      (Y.filter (fun a => pl gp lab (Sum.inl a) = some i)).card = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro a ha
    simp only [Finset.mem_filter] at ha
    exact hi ((hY a i ha.2).1 ha.1)
  rw [h2, add_zero]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨(hY a i h).2 hi, h⟩
open Classical in
lemma orig_parity (hl : LabOK gp lab) {S : Finset (W ⊕ Leaf H H.maxDegree)} {I : Finset (Fin 4)}
    (hc : Compat gp lab S I) :
    ((Finset.univ.filter (fun a : W => (Sum.inl a : W ⊕ Leaf H H.maxDegree) ∈ S)).card +
        (if (3 : Fin 4) ∈ I then Fintype.card W else 0)) % 2 =
      ((({v | v ∈ S ∧ pl gp lab v = none} : Set (W ⊕ Leaf H H.maxDegree)).ncard) +
        ∑ i ∈ I, pp gp lab i) % 2 := by
  set Y := Finset.univ.filter (fun a : W => (Sum.inl a : W ⊕ Leaf H H.maxDegree) ∈ S) with hY
  have hcard := compat_card hl Y I (fun a i hi => by
    simp only [hY, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hc _ _ hi)
  have hU : (Y.filter (fun a => pl gp lab (Sum.inl a) = none)).card =
      ({v | v ∈ S ∧ pl gp lab v = none} : Set (W ⊕ Leaf H H.maxDegree)).ncard := by
    have e : ({v | v ∈ S ∧ pl gp lab v = none} : Set (W ⊕ Leaf H H.maxDegree)) =
        Sum.inl '' (↑(Y.filter (fun a => pl gp lab (Sum.inl a) = none)) : Set W) := by
      ext p
      rcases p with a | l
      · simp [hY]
      · simp [pl]
    rw [e, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_coe_finset]
  have hV3 : (Finset.univ.filter (fun a : W => pl gp lab (Sum.inl a) = some 3)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact pl_inl_ne3 hl a ha
  have hterm : ∀ i : Fin 4, ((Finset.univ.filter (fun a : W => pl gp lab (Sum.inl a) = some i)).card +
      (if i = 3 then Fintype.card W else 0)) % 2 = pp gp lab i % 2 := by
    intro i
    by_cases hi : i = 3
    · subst hi
      simp only [hV3, pp, if_true, zero_add]
      omega
    · simp [pp, hi]
  have hsum : (∑ i ∈ I, ((Finset.univ.filter (fun a : W => pl gp lab (Sum.inl a) = some i)).card +
      (if i = 3 then Fintype.card W else 0))) % 2 = (∑ i ∈ I, pp gp lab i) % 2 := by
    rw [Finset.sum_nat_mod, Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.sum_nat_mod]
  rw [Finset.sum_add_distrib] at hsum
  have h3 : ∑ i ∈ I, (if i = 3 then Fintype.card W else 0) = if (3 : Fin 4) ∈ I then Fintype.card W else 0 := by
    rw [Finset.sum_ite_eq']
  rw [h3] at hsum
  omega
open Classical in
lemma cut_reduce (hl : LabOK gp lab) {S : Finset (W ⊕ Leaf H H.maxDegree)} {I : Finset (Fin 4)}
    (hc : Compat gp lab S I) :
    ∃ X : Finset W, cutN (Dg H) S = cutN (Dg H) (X.map Function.Embedding.inl) ∧
      (∀ v, dN (Dg H) S v = dN (Dg H) (X.map Function.Embedding.inl) v) ∧
      X.card % 2 = ((({v | v ∈ S ∧ pl gp lab v = none} : Set (W ⊕ Leaf H H.maxDegree)).ncard) +
        ∑ i ∈ I, pp gp lab i) % 2 := by
  have hpar := orig_parity hl hc
  set Xo := Finset.univ.filter (fun a : W => (Sum.inl a : W ⊕ Leaf H H.maxDegree) ∈ S) with hXo
  have hleaf : ∀ l : Leaf H H.maxDegree, (Sum.inr l : W ⊕ Leaf H H.maxDegree) ∈ S ↔ (3 : Fin 4) ∈ I :=
    fun l => hc _ _ (pl_inr l)
  by_cases h3 : (3 : Fin 4) ∈ I
  · refine ⟨Xoᶜ, ?_, ?_, ?_⟩
    · have e : Sᶜ = Xoᶜ.map Function.Embedding.inl := by
        ext p; rcases p with a | l
        · simp [hXo]
        · simp [(hleaf l).2 h3]
      rw [← cutN_compl (Dg H) S, e]
    · intro v
      have e : Sᶜ = Xoᶜ.map Function.Embedding.inl := by
        ext p; rcases p with a | l
        · simp [hXo]
        · simp [(hleaf l).2 h3]
      rw [← dN_compl (Dg H) S, e]
    · rw [Finset.card_compl]
      have : Xo.card ≤ Fintype.card W := Finset.card_le_univ _
      simp only [h3, if_true] at hpar
      omega
  · refine ⟨Xo, ?_, ?_, ?_⟩
    · have e : S = Xo.map Function.Embedding.inl := by
        ext p; rcases p with a | l
        · simp [hXo]
        · simp only [Finset.mem_map, Function.Embedding.inl_apply, reduceCtorEq, and_false,
            exists_false, iff_false]
          intro h; exact h3 ((hleaf l).1 h)
      rw [← e]
    · intro v
      have e : S = Xo.map Function.Embedding.inl := by
        ext p; rcases p with a | l
        · simp [hXo]
        · simp only [Finset.mem_map, Function.Embedding.inl_apply, reduceCtorEq, and_false,
            exists_false, iff_false]
          intro h; exact h3 ((hleaf l).1 h)
      rw [← e]
    · simp only [h3, if_false, add_zero] at hpar
      exact hpar
lemma repair_cut_odd (hl : LabOK gp lab)
    (hfeas : ∀ X : Finset W, Odd X.card →
      ((X ×ˢ X).filter (fun p => H.Adj p.1 p.2)).card ≤ H.maxDegree * (X.card - 1))
    (S : Finset (W ⊕ Leaf H H.maxDegree)) (I : Finset (Fin 4)) (hc : Compat gp lab S I)
    (hodd : ((({v | v ∈ S ∧ pl gp lab v = none} : Set (W ⊕ Leaf H H.maxDegree)).ncard) +
        ∑ i ∈ I, pp gp lab i) % 2 = 1) :
    H.maxDegree ≤ ∑ v ∈ S, ({w | (J0 gp).Adj v w ∧ (v ∈ S ↔ w ∉ S)} : Set _).ncard := by
  classical
  obtain ⟨X, h1, h2, h3⟩ := cut_reduce hl hc
  have : ∑ v ∈ S, ({w | (J0 gp).Adj v w ∧ (v ∈ S ↔ w ∉ S)} : Set _).ncard = cutN (Dg H) S := by
    rw [cutN_eq_sum]
    exact Finset.sum_congr rfl (fun v _ => d_eq_dN hl hc v)
  rw [this, h1]
  exact cut_ge_of_odd H hfeas X (Nat.odd_iff.2 (by omega))
lemma repair_cut_even (hl : LabOK gp lab)
    (hfeas : ∀ X : Finset W, Odd X.card →
      ((X ×ˢ X).filter (fun p => H.Adj p.1 p.2)).card ≤ H.maxDegree * (X.card - 1))
    (S : Finset (W ⊕ Leaf H H.maxDegree)) (I : Finset (Fin 4)) (hc : Compat gp lab S I)
    (heven : ((({v | v ∈ S ∧ pl gp lab v = none} : Set (W ⊕ Leaf H H.maxDegree)).ncard) +
        ∑ i ∈ I, pp gp lab i) % 2 = 0) (v : W ⊕ Leaf H H.maxDegree) :
    2 * ({w | (J0 gp).Adj v w ∧ (v ∈ S ↔ w ∉ S)} : Set _).ncard ≤
      ∑ v ∈ S, ({w | (J0 gp).Adj v w ∧ (v ∈ S ↔ w ∉ S)} : Set _).ncard := by
  classical
  obtain ⟨X, h1, h2, h3⟩ := cut_reduce hl hc
  have : ∑ v ∈ S, ({w | (J0 gp).Adj v w ∧ (v ∈ S ↔ w ∉ S)} : Set _).ncard = cutN (Dg H) S := by
    rw [cutN_eq_sum]
    exact Finset.sum_congr rfl (fun v _ => d_eq_dN hl hc v)
  rw [this, h1, d_eq_dN hl hc v, h2]
  exact dN_le_two H hfeas X (Nat.even_iff.2 (by omega)) v
end CutTransfer
open Classical in
lemma exists_lab {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (hm : Fintype.card W < 3 * H.maxDegree) : ∃ lab : Fin 5 → Fin 4, LabOK gp lab := by
  set U := Finset.univ.filter (fun i : Fin 5 => ∃ v, gp.part v = some i) with hU
  have hc := used_le_three gp hm
  have hle : Fintype.card U ≤ Fintype.card (Fin 3) := by
    simpa [Fintype.card_coe] using hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  refine ⟨fun i => if h : i ∈ U then Fin.castSucc (e ⟨i, h⟩) else 0, ?_, ?_⟩
  · intro v w i j hv hw h
    have hi : i ∈ U := by simp [hU]; exact ⟨v, hv⟩
    have hj : j ∈ U := by simp [hU]; exact ⟨w, hw⟩
    simp only [hi, hj, dif_pos, Fin.castSucc_inj] at h
    have := e.injective h
    simpa using this
  · intro v i hv
    have hi : i ∈ U := by simp [hU]; exact ⟨v, hv⟩
    simp only [hi, dif_pos, Fin.coe_castSucc]
    exact (e ⟨i, hi⟩).2
section Post
variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
  {gp : GoodPart H} {lab : Fin 5 → Fin 4}
lemma new_edge_Ain {a b : W} (h : (Jp gp).Adj (Sum.inl a) (Sum.inl b))
    (h' : ¬ (J0 gp).Adj (Sum.inl a) (Sum.inl b)) : Ain gp a b := by
  obtain ⟨a', b', ha, hb, hA⟩ := bdry_new h h'
  cases ha; cases hb
  exact hA.elim id (Ain_symm gp _ _)
open Classical in
lemma greedy_deg (hm : Fintype.card W < 3 * H.maxDegree) :
    ∀ p q, (Jp gp).Adj p q → ¬ (J0 gp).Adj p q →
      (Jp gp).degree p + (Jp gp).degree q ≤ H.maxDegree + 1 := by
  intro p q h h'
  rcases p with a | l <;> rcases q with b | l'
  · have hA := new_edge_Ain h h'
    have hb : gp.part b ≠ none := by
      have := hA.2; rw [hA.1] at this; exact this
    have h1 := Cg_deg_ge gp a hA.2
    have h2 := Cg_deg_ge gp b hb
    have h3 := h_small gp
    have hmr : (Fintype.card W : ℝ) < 3 * H.maxDegree := by exact_mod_cast hm
    have d1 := Jp_degree_inl' gp a
    have d2 := Jp_degree_inl' gp b
    have c1 : (Cg gp).degree a ≤ H.maxDegree := by
      have := degree_split H (Cg gp) (Cg_le gp) a
      have := H.degree_le_maxDegree a
      omega
    have c2 : (Cg gp).degree b ≤ H.maxDegree := by
      have := degree_split H (Cg gp) (Cg_le gp) b
      have := H.degree_le_maxDegree b
      omega
    rw [d1, d2]
    have e1 : (((H.maxDegree - (Cg gp).degree a : ℕ)) : ℝ) ≤ gp.hv := by
      rw [Nat.cast_sub c1]; linarith
    have e2 : (((H.maxDegree - (Cg gp).degree b : ℕ)) : ℝ) ≤ gp.hv := by
      rw [Nat.cast_sub c2]; linarith
    have hΔ0 : (0 : ℝ) ≤ H.maxDegree := Nat.cast_nonneg _
    have : (((H.maxDegree - (Cg gp).degree a + (H.maxDegree - (Cg gp).degree b) : ℕ)) : ℝ) ≤
        (H.maxDegree + 1 : ℕ) := by
      push_cast
      nlinarith
    exact_mod_cast this
  · exact absurd h (fun hh => h' hh)
  · exact absurd h (fun hh => h' hh)
  · exact absurd h (fun hh => h' hh)
lemma new_edge_pl (hl : LabOK gp lab) {p q : W ⊕ Leaf H H.maxDegree} (h : (Jp gp).Adj p q)
    (h' : ¬ (J0 gp).Adj p q) : pl gp lab p = pl gp lab q := by
  rcases p with a | l <;> rcases q with b | l'
  · exact (pl_inl_eq hl a b).2 (new_edge_Ain h h').1
  all_goals exact absurd h h'
end Post
section SignedSum
variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
  {gp : GoodPart H}
def sgnF (gp : GoodPart H) : W ⊕ Leaf H H.maxDegree → ℤ :=
  Sum.elim (fun a => if gp.side a = true then 1 else -1) (fun _ => 0)
open Classical in
lemma bip_deg_balance (i0 : Fin 5) (hb : gp.bip i0 = true) :
    ∑ v : W, (if gp.part v = some i0 ∧ gp.side v = true then (Cg gp).degree v else 0) =
      ∑ v : W, (if gp.part v = some i0 ∧ gp.side v = false then (Cg gp).degree v else 0) := by
  have hdeg : ∀ v : W, (Cg gp).degree v = ∑ w : W, if (Cg gp).Adj v w then 1 else 0 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
      Finset.card_filter]
  have e1 : ∀ v : W, (if gp.part v = some i0 ∧ gp.side v = true then (Cg gp).degree v else 0) =
      ∑ w : W, if (gp.part v = some i0 ∧ gp.side v = true) ∧ (Cg gp).Adj v w then 1 else 0 := by
    intro v
    by_cases h : gp.part v = some i0 ∧ gp.side v = true
    · rw [if_pos h, hdeg]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      by_cases hh : (Cg gp).Adj v w <;> simp [h, hh]
    · rw [if_neg h]; simp [h]
  have e2 : ∀ v : W, (if gp.part v = some i0 ∧ gp.side v = false then (Cg gp).degree v else 0) =
      ∑ w : W, if (gp.part v = some i0 ∧ gp.side v = false) ∧ (Cg gp).Adj v w then 1 else 0 := by
    intro v
    by_cases h : gp.part v = some i0 ∧ gp.side v = false
    · rw [if_pos h, hdeg]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      by_cases hh : (Cg gp).Adj v w <;> simp [h, hh]
    · rw [if_neg h]; simp [h]
  simp only [e1, e2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun v _ => ?_))
  have key : ((gp.part v = some i0 ∧ gp.side v = true) ∧ (Cg gp).Adj v w) ↔
      ((gp.part w = some i0 ∧ gp.side w = false) ∧ (Cg gp).Adj w v) := by
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hp := (Cg_adj_iff gp _ _).1 h3
      have hs := hp.2.2.2 i0 h1 hb
      refine ⟨⟨by rw [← hp.2.1]; exact h1, ?_⟩, h3.symm⟩
      rw [h2] at hs
      cases hw : gp.side w
      · rfl
      · exact absurd (by rw [hw]) hs
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hp := (Cg_adj_iff gp _ _).1 h3
      have hs := hp.2.2.2 i0 h1 hb
      refine ⟨⟨by rw [← hp.2.1]; exact h1, ?_⟩, h3.symm⟩
      rw [h2] at hs
      cases hv : gp.side v
      · exact absurd (by rw [hv]) hs
      · rfl
  by_cases h : (gp.part v = some i0 ∧ gp.side v = true) ∧ (Cg gp).Adj v w
  · rw [if_pos h, if_pos (key.1 h)]
  · rw [if_neg h, if_neg (fun h' => h (key.2 h'))]
end SignedSum
section Balance
variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
  {gp : GoodPart H} {lab : Fin 5 → Fin 4}
open Classical in
noncomputable def signedF (gp : GoodPart H) (lab : Fin 5 → Fin 4) : Fin 4 → Bool := fun j =>
  decide (∃ i : Fin 5, lab i = j ∧ gp.bip i = true ∧ ∃ v, gp.part v = some i)
open Classical in
noncomputable def ddF (gp : GoodPart H) (lab : Fin 5 → Fin 4) : Fin 4 → ℤ := fun j =>
  ∑ a ∈ Finset.univ.filter (fun a : W => pl gp lab (Sum.inl a) = some j), sgnF gp (Sum.inl a)
lemma finsum_eq_sum_ite {X : Type} [Fintype X] (P : X → Prop) [DecidablePred P] (f : X → ℤ) :
    ∑ᶠ v ∈ {v | P v}, f v = ∑ v, if P v then f v else 0 := by
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
  rw [← Finset.sum_filter]
  congr 1
  ext v; simp
open Classical in
lemma signed_pl (hl : LabOK gp lab) {j : Fin 4} (hj : signedF gp lab j = true) :
    ∃ i0, gp.bip i0 = true ∧ lab i0 = j ∧
      (∃ v, gp.part v = some i0) ∧
      ∀ p : W ⊕ Leaf H H.maxDegree, pl gp lab p = some j ↔ ∃ a, p = Sum.inl a ∧ gp.part a = some i0 := by
  unfold signedF at hj
  rw [decide_eq_true_iff] at hj
  obtain ⟨i0, hi0, hb, v0, hv0⟩ := hj
  refine ⟨i0, hb, hi0, ⟨v0, hv0⟩, ?_⟩
  intro p
  rcases p with a | l
  · constructor
    · intro h
      simp only [pl, Sum.elim_inl] at h
      rcases hp : gp.part a with _ | i1
      · rw [hp] at h; simp at h
      · rw [hp] at h
        simp only [Option.map_some, Option.some.injEq] at h
        have := hl.inj a v0 i1 i0 hp hv0 (h.trans hi0.symm)
        exact ⟨a, rfl, by rw [hp, this]⟩
    · rintro ⟨a', he, hp⟩
      cases he
      simp [pl, hp, hi0]
  · constructor
    · intro h
      have h3 : (3 : Fin 4) = j := Option.some.inj h
      have := hl.lt3 v0 i0 hv0
      rw [hi0, ← h3] at this
      simp at this
    · rintro ⟨a, he, -⟩; cases he
lemma sgnF_pm1 (hl : LabOK gp lab) {j : Fin 4} (hj : signedF gp lab j = true)
    (v : W ⊕ Leaf H H.maxDegree) (hv : pl gp lab v = some j) : sgnF gp v = 1 ∨ sgnF gp v = -1 := by
  obtain ⟨i0, -, -, -, hp⟩ := signed_pl hl hj
  obtain ⟨a, rfl, -⟩ := (hp v).1 hv
  simp only [sgnF, Sum.elim_inl]
  by_cases h : gp.side a = true <;> simp [h]
open Classical in
lemma s_sum (hl : LabOK gp lab) {j : Fin 4} (hj : signedF gp lab j = true)
    {g : (W ⊕ Leaf H H.maxDegree) → (W ⊕ Leaf H H.maxDegree) → Fin H.maxDegree}
    (hg : PCol (Jp gp) g) :
    ∑ c : Fin H.maxDegree, (∑ᶠ v ∈ {v | pl gp lab v = some j ∧ Cov (Jp gp) g c v}, sgnF gp v) =
      (H.maxDegree : ℤ) * ddF gp lab j := by
  obtain ⟨i0, hb, hi0, -, hp⟩ := signed_pl hl hj
  have hfs : ∀ c : Fin H.maxDegree, (∑ᶠ v ∈ {v | pl gp lab v = some j ∧ Cov (Jp gp) g c v}, sgnF gp v) =
      ∑ v : W ⊕ Leaf H H.maxDegree, if (pl gp lab v = some j ∧ Cov (Jp gp) g c v) then sgnF gp v else 0 :=
    fun c => finsum_eq_sum_ite _ _
  simp only [hfs]
  rw [Finset.sum_comm]
  have hcol : ∀ p : W ⊕ Leaf H H.maxDegree,
      ∑ c : Fin H.maxDegree, (if (pl gp lab p = some j ∧ Cov (Jp gp) g c p) then sgnF gp p else 0) =
        if pl gp lab p = some j then sgnF gp p * (((Jp gp).degree p : ℕ) : ℤ) else 0 := by
    intro p
    by_cases hpj : pl gp lab p = some j
    · simp only [hpj, true_and, if_true]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rw [mul_comm]
      congr 2
      exact_mod_cast card_Cov hg p
    · simp [hpj]
  simp only [hcol]
  rw [Fintype.sum_sum_type]
  have hleaf : ∀ l : Leaf H H.maxDegree, (if pl gp lab (Sum.inr l) = some j then sgnF gp (Sum.inr l) *
      (((Jp gp).degree (Sum.inr l) : ℕ) : ℤ) else 0) = 0 := by
    intro l
    rw [if_neg]
    intro h
    obtain ⟨a, he, -⟩ := (hp _).1 h
    cases he
  simp only [hleaf, Finset.sum_const_zero, add_zero]
  have hinl : ∀ a : W, (if pl gp lab (Sum.inl a) = some j then sgnF gp (Sum.inl a) *
      (((Jp gp).degree (Sum.inl a) : ℕ) : ℤ) else 0) =
      (if pl gp lab (Sum.inl a) = some j then sgnF gp (Sum.inl a) * (H.maxDegree : ℤ) else 0) -
      (if gp.part a = some i0 then sgnF gp (Sum.inl a) * (((Cg gp).degree a : ℕ) : ℤ) else 0) := by
    intro a
    have hiff : pl gp lab (Sum.inl a) = some j ↔ gp.part a = some i0 := by
      rw [hp]; constructor
      · rintro ⟨a', he, h⟩; cases he; exact h
      · intro h; exact ⟨a, rfl, h⟩
    by_cases h : gp.part a = some i0
    · rw [if_pos (hiff.2 h), if_pos (hiff.2 h), if_pos h, Jp_degree_inl']
      have hc : (Cg gp).degree a ≤ H.maxDegree := by
        have := degree_split H (Cg gp) (Cg_le gp) a
        have := H.degree_le_maxDegree a
        omega
      rw [Nat.cast_sub hc]; ring
    · rw [if_neg (fun hh => h (hiff.1 hh)), if_neg (fun hh => h (hiff.1 hh)), if_neg h]; simp
  simp only [hinl]
  rw [Finset.sum_sub_distrib]
  have h0 : ∑ a : W, (if gp.part a = some i0 then sgnF gp (Sum.inl a) * (((Cg gp).degree a : ℕ) : ℤ) else 0) = 0 := by
    have hbal := bip_deg_balance (gp := gp) i0 hb
    have : ∀ a : W, (if gp.part a = some i0 then sgnF gp (Sum.inl a) * (((Cg gp).degree a : ℕ) : ℤ) else 0) =
        (((if gp.part a = some i0 ∧ gp.side a = true then (Cg gp).degree a else 0 : ℕ)) : ℤ) -
        (((if gp.part a = some i0 ∧ gp.side a = false then (Cg gp).degree a else 0 : ℕ)) : ℤ) := by
      intro a
      by_cases h : gp.part a = some i0
      · cases hs : gp.side a <;> simp [sgnF, hs, h]
      · simp [h]
    simp only [this]
    rw [Finset.sum_sub_distrib]
    have := congrArg (fun n : ℕ => (n : ℤ)) hbal
    simp only [Nat.cast_sum] at this
    rw [this]; ring
  rw [h0, sub_zero]
  unfold ddF
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  by_cases h : pl gp lab (Sum.inl a) = some j
  · simp [h, mul_comm]
  · simp [h]
lemma sum_sgn_eq (T : Finset W) :
    ∃ t : ℤ, ∑ a ∈ T, sgnF gp (Sum.inl a) = 2 * t + (T.card : ℤ) := by
  refine ⟨∑ a ∈ T, (if gp.side a = true then (0 : ℤ) else -1), ?_⟩
  rw [Finset.mul_sum, Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  by_cases h : gp.side a = true <;> simp [sgnF, h]
open Classical in
lemma s_parity (hl : LabOK gp lab) {j : Fin 4} (hj : signedF gp lab j = true)
    {g : (W ⊕ Leaf H H.maxDegree) → (W ⊕ Leaf H H.maxDegree) → Fin H.maxDegree}
    (c : Fin H.maxDegree)
    (hpar : ({v | pl gp lab v = some j ∧ Cov (Jp gp) g c v} : Set (W ⊕ Leaf H H.maxDegree)).ncard % 2 =
      pp gp lab j % 2) :
    ((∑ᶠ v ∈ {v | pl gp lab v = some j ∧ Cov (Jp gp) g c v}, sgnF gp v) - ddF gp lab j) % 2 = 0 := by
  obtain ⟨i0, hb, hi0, ⟨v0, hv0⟩, hp⟩ := signed_pl hl hj
  have hj3 : j ≠ 3 := by
    intro h3
    have := hl.lt3 v0 i0 hv0
    rw [hi0, h3] at this
    simp at this
  set T : Finset W := Finset.univ.filter (fun a => pl gp lab (Sum.inl a) = some j ∧ Cov (Jp gp) g c (Sum.inl a)) with hT
  have hs : (∑ᶠ v ∈ {v | pl gp lab v = some j ∧ Cov (Jp gp) g c v}, sgnF gp v) =
      ∑ a ∈ T, sgnF gp (Sum.inl a) := by
    rw [finsum_eq_sum_ite, Fintype.sum_sum_type]
    have hleaf : ∀ l : Leaf H H.maxDegree, (if (pl gp lab (Sum.inr l) = some j ∧ Cov (Jp gp) g c (Sum.inr l))
        then sgnF gp (Sum.inr l) else 0) = 0 := by
      intro l; rw [if_neg]; intro h
      obtain ⟨a, he, -⟩ := (hp _).1 h.1; cases he
    simp only [hleaf, Finset.sum_const_zero, add_zero]
    rw [hT, Finset.sum_filter]
  have hcard : ({v | pl gp lab v = some j ∧ Cov (Jp gp) g c v} : Set (W ⊕ Leaf H H.maxDegree)).ncard = T.card := by
    have e : ({v | pl gp lab v = some j ∧ Cov (Jp gp) g c v} : Set (W ⊕ Leaf H H.maxDegree)) = Sum.inl '' (↑T : Set W) := by
      ext p
      rcases p with a | l
      · simp [hT]
      · simp only [Set.mem_setOf_eq, Set.mem_image]
        constructor
        · rintro ⟨h, -⟩; obtain ⟨a, he, -⟩ := (hp _).1 h; cases he
        · rintro ⟨a, -, he⟩; cases he
    rw [e, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_coe_finset]
  rw [hcard] at hpar
  set V : Finset W := Finset.univ.filter (fun a : W => pl gp lab (Sum.inl a) = some j) with hV
  have hpp : pp gp lab j = V.card % 2 := by simp [pp, hj3, hV]
  obtain ⟨t, ht⟩ := sum_sgn_eq (gp := gp) T
  obtain ⟨t', ht'⟩ := sum_sgn_eq (gp := gp) V
  have hd : ddF gp lab j = ∑ a ∈ V, sgnF gp (Sum.inl a) := rfl
  rw [hs, hd, ht, ht']
  rw [hpp] at hpar
  omega
open Classical in
lemma Cg_degree_none (v : W) (hv : gp.part v = none) : (Cg gp).degree v = 0 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  rw [SimpleGraph.mem_neighborFinset] at hw
  exact hw.2.2.1 hv
open Classical in
theorem balance_apply (hB : BalanceThm) (hl : LabOK gp lab)
    {g₁ : (W ⊕ Leaf H H.maxDegree) → (W ⊕ Leaf H H.maxDegree) → Fin H.maxDegree}
    (hg : PCol (Jp gp) g₁)
    (hpar : ∀ c j, ({v | pl gp lab v = some j ∧ Cov (Jp gp) g₁ c v} : Set (W ⊕ Leaf H H.maxDegree)).ncard % 2 =
      pp gp lab j % 2) :
    ∃ g₂ : (W ⊕ Leaf H H.maxDegree) → (W ⊕ Leaf H H.maxDegree) → Fin H.maxDegree, PCol (Jp gp) g₂ ∧
      (∀ c j, ({v | pl gp lab v = some j ∧ Cov (Jp gp) g₂ c v} : Set (W ⊕ Leaf H H.maxDegree)).ncard % 2 =
        pp gp lab j % 2) ∧
      (∀ j, signedF gp lab j = true → ∀ c,
        (∑ᶠ v ∈ {v | pl gp lab v = some j ∧ Cov (Jp gp) g₂ c v}, sgnF gp v) = ddF gp lab j) ∧
      (∀ c c', ({v | Cov (Jp gp) g₂ c v} : Set (W ⊕ Leaf H H.maxDegree)).ncard ≤
        ({v | Cov (Jp gp) g₂ c' v} : Set (W ⊕ Leaf H H.maxDegree)).ncard + 14) := by
  have hU : ∀ c u, pl gp lab u = none → Cov (Jp gp) g₁ c u := by
    intro c u hu
    rcases u with v | l
    · have hv := (pl_inl_none v).1 hu
      refine OverfullExplicit.Leaves.Repair.RepairD.cov_of_deg _ hg (u := Sum.inl v) ?_ c
      rw [Jp_degree_inl', Cg_degree_none v hv]; simp
    · exact absurd hu (by simp [pl])
  have key := hB H.maxDegree 4 (W ⊕ Leaf H H.maxDegree) (Jp gp) (pl gp lab) (signedF gp lab)
    (sgnF gp) (ddF gp lab) g₁
  obtain ⟨g₂, hg₂, -, hpar₂, hsg, hbal⟩ := key hg hU (fun i c c' => (hpar c i).trans (hpar c' i).symm)
    (fun i hi => ⟨fun v hv => sgnF_pm1 hl hi v hv, fun c => s_parity hl hi c (hpar c i),
      s_sum hl hi hg⟩)
  refine ⟨g₂, hg₂, fun c j => (hpar₂ j c).trans (hpar c j), fun j hj c => hsg j c hj, ?_⟩
  intro c c'
  have hcard : (Finset.univ.filter fun i : Fin 4 => signedF gp lab i = true).card ≤ 3 := by
    have hsub : (Finset.univ.filter fun i : Fin 4 => signedF gp lab i = true) ⊆
        Finset.univ.filter (fun j : Fin 4 => j.val < 3) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      obtain ⟨i0, -, hi0, ⟨v0, hv0⟩, -⟩ := signed_pl hl hj
      have := hl.lt3 v0 i0 hv0
      rwa [hi0] at this
    exact (Finset.card_le_card hsub).trans (by decide)
  have h : ({v | Cov (Jp gp) g₂ c v} : Set (W ⊕ Leaf H H.maxDegree)).ncard ≤
      ({v | Cov (Jp gp) g₂ c' v} : Set (W ⊕ Leaf H H.maxDegree)).ncard +
      2 * (4 + (Finset.univ.filter fun i : Fin 4 => signedF gp lab i = true).card) := hbal c c'
  omega
end Balance
section Ready
variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
  {gp : GoodPart H} {lab : Fin 5 → Fin 4}
lemma pl_eq_part (hl : LabOK gp lab) {i : Fin 5} {v0 : W} (hv0 : gp.part v0 = some i) (a : W) :
    pl gp lab (Sum.inl a) = some (lab i) ↔ gp.part a = some i := by
  constructor
  · intro h
    simp only [pl, Sum.elim_inl] at h
    rcases hp : gp.part a with _ | i1
    · rw [hp] at h; simp at h
    · rw [hp] at h
      simp only [Option.map_some, Option.some.injEq] at h
      rw [hl.inj a v0 i1 i hp hv0 h]
  · intro h; simp [pl, h]
open Classical in
lemma PR_ord (hl : LabOK gp lab) {i : Fin 5} (hi : gp.bip i = false) {v0 : W} (hv0 : gp.part v0 = some i)
    {g : (W ⊕ Leaf H H.maxDegree) → (W ⊕ Leaf H H.maxDegree) → Fin H.maxDegree} (c : Fin H.maxDegree)
    (hpar : ({v | pl gp lab v = some (lab i) ∧ Cov (Jp gp) g c v} : Set (W ⊕ Leaf H H.maxDegree)).ncard % 2 =
      pp gp lab (lab i) % 2) :
    Even ({v : W | gp.part v = some i ∧ ¬ Cov (Jp gp) g c (Sum.inl v)} : Set W).ncard := by
  have hj3 : lab i ≠ 3 := by
    intro h3; have := hl.lt3 v0 i hv0; rw [h3] at this; simp at this
  set Vi : Set W := {v | gp.part v = some i} with hVi
  set Ci : Set W := {v | gp.part v = some i ∧ Cov (Jp gp) g c (Sum.inl v)} with hCi
  have hsub : Ci ⊆ Vi := fun v hv => hv.1
  have hset : ({v : W | gp.part v = some i ∧ ¬ Cov (Jp gp) g c (Sum.inl v)} : Set W) = Vi \ Ci := by
    ext v; simp only [hVi, hCi, Set.mem_setOf_eq, Set.mem_diff]; tauto
  rw [hset, Set.ncard_diff hsub (Set.toFinite _)]
  have hn : ({v | pl gp lab v = some (lab i) ∧ Cov (Jp gp) g c v} : Set (W ⊕ Leaf H H.maxDegree)).ncard = Ci.ncard := by
    have e : ({v | pl gp lab v = some (lab i) ∧ Cov (Jp gp) g c v} : Set (W ⊕ Leaf H H.maxDegree)) = Sum.inl '' Ci := by
      ext p
      rcases p with a | l
      · simp only [Set.mem_setOf_eq, Set.mem_image, hCi]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨a, ⟨(pl_eq_part hl hv0 a).1 h1, h2⟩, rfl⟩
        · rintro ⟨a', ⟨h1, h2⟩, he⟩; cases he; exact ⟨(pl_eq_part hl hv0 _).2 h1, h2⟩
      · simp only [Set.mem_setOf_eq, Set.mem_image, pl_inr]
        constructor
        · rintro ⟨h, -⟩; exact absurd (Option.some.inj h).symm hj3
        · rintro ⟨a, -, he⟩; cases he
    rw [e, Set.ncard_image_of_injective _ Sum.inl_injective]
  have hpp : pp gp lab (lab i) = Vi.ncard % 2 := by
    simp only [pp, if_neg hj3]
    congr 1
    rw [Set.ncard_eq_toFinset_card' Vi]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset, hVi, Set.mem_setOf_eq]
    exact pl_eq_part hl hv0 a
  rw [hn, hpp] at hpar
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Nat.even_iff]
  omega
open Classical in
lemma sum_sgn_card (T : Finset W) :
    ∑ a ∈ T, sgnF gp (Sum.inl a) =
      ((T.filter (fun a => gp.side a = true)).card : ℤ) - ((T.filter (fun a => gp.side a = false)).card : ℤ) := by
  simp only [sgnF, Sum.elim_inl]
  rw [Finset.sum_ite]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg]
  have : T.filter (fun a => ¬ gp.side a = true) = T.filter (fun a => gp.side a = false) := by
    ext a; simp
  rw [this]; ring
open Classical in
lemma PR_bip (hl : LabOK gp lab) {i : Fin 5} (hi : gp.bip i = true) {v0 : W} (hv0 : gp.part v0 = some i)
    {g : (W ⊕ Leaf H H.maxDegree) → (W ⊕ Leaf H H.maxDegree) → Fin H.maxDegree} (c : Fin H.maxDegree)
    (hs : (∑ᶠ v ∈ {v | pl gp lab v = some (lab i) ∧ Cov (Jp gp) g c v}, sgnF gp v) = ddF gp lab (lab i)) :
    ({v : W | gp.part v = some i ∧ gp.side v = true ∧ ¬ Cov (Jp gp) g c (Sum.inl v)} : Set W).ncard =
      ({v : W | gp.part v = some i ∧ gp.side v = false ∧ ¬ Cov (Jp gp) g c (Sum.inl v)} : Set W).ncard := by
  have hj3 : lab i ≠ 3 := by
    intro h3; have := hl.lt3 v0 i hv0; rw [h3] at this; simp at this
  set Tc : Finset W := Finset.univ.filter (fun a => gp.part a = some i ∧ Cov (Jp gp) g c (Sum.inl a)) with hTc
  set V : Finset W := Finset.univ.filter (fun a => gp.part a = some i) with hV
  have hs1 : (∑ᶠ v ∈ {v | pl gp lab v = some (lab i) ∧ Cov (Jp gp) g c v}, sgnF gp v) =
      ∑ a ∈ Tc, sgnF gp (Sum.inl a) := by
    rw [finsum_eq_sum_ite, Fintype.sum_sum_type]
    have hleaf : ∀ l : Leaf H H.maxDegree, (if (pl gp lab (Sum.inr l) = some (lab i) ∧ Cov (Jp gp) g c (Sum.inr l))
        then sgnF gp (Sum.inr l) else 0) = 0 := by
      intro l; rw [if_neg]; intro h
      exact hj3 (Option.some.inj h.1).symm
    simp only [hleaf, Finset.sum_const_zero, add_zero]
    rw [hTc, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have := pl_eq_part hl hv0 a
    by_cases h : gp.part a = some i
    · simp [h, this]
    · have h' : ¬ pl gp lab (Sum.inl a) = some (lab i) := fun hh => h (this.1 hh)
      simp [h, h']
  have hs2 : ddF gp lab (lab i) = ∑ a ∈ V, sgnF gp (Sum.inl a) := by
    unfold ddF
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext a; simp only [hV, Finset.mem_filter, Finset.mem_univ, true_and]; exact pl_eq_part hl hv0 a
  rw [hs1, hs2, sum_sgn_card, sum_sgn_card] at hs
  have sub1 : Tc.filter (fun a => gp.side a = true) ⊆ V.filter (fun a => gp.side a = true) := by
    intro a ha; simp only [hTc, hV, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; tauto
  have sub2 : Tc.filter (fun a => gp.side a = false) ⊆ V.filter (fun a => gp.side a = false) := by
    intro a ha; simp only [hTc, hV, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; tauto
  have c1 := Finset.card_le_card sub1
  have c2 := Finset.card_le_card sub2
  have e1 : ({v : W | gp.part v = some i ∧ gp.side v = true ∧ ¬ Cov (Jp gp) g c (Sum.inl v)} : Set W) =
      ↑((V.filter (fun a => gp.side a = true)) \ (Tc.filter (fun a => gp.side a = true))) := by
    ext a; simp only [hTc, hV, Set.mem_setOf_eq, Finset.coe_sdiff, Set.mem_diff, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have e2 : ({v : W | gp.part v = some i ∧ gp.side v = false ∧ ¬ Cov (Jp gp) g c (Sum.inl v)} : Set W) =
      ↑((V.filter (fun a => gp.side a = false)) \ (Tc.filter (fun a => gp.side a = false))) := by
    ext a; simp only [hTc, hV, Set.mem_setOf_eq, Finset.coe_sdiff, Set.mem_diff, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  rw [e1, e2, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_sdiff_of_subset sub1,
    Finset.card_sdiff_of_subset sub2]
  omega
end Ready
lemma fam_irrel {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) {Δ : ℕ} (fam : ∀ i, PS gp i → PS gp i → Fin Δ) (j i : Fin 5) (hj : j = i)
    (x y : W) (hxj : gp.part x = some j) (hyj : gp.part y = some j) (hxi : gp.part x = some i)
    (hyi : gp.part y = some i) : fam j ⟨x, hxj⟩ ⟨y, hyj⟩ = fam i ⟨x, hxi⟩ ⟨y, hyi⟩ := by
  subst hj; rfl
section OneFactor
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
end OneFactor
end Assembly
end OverfullExplicit.AsmWrap
end
section
namespace OverfullExplicit.AsmWrap.Assembly
open SimpleGraph
open OverfullExplicit.Leaves.B1.B1 (Cov)
open Classical in
lemma sum_deg_Jp_le_U {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) :
    (∑ p : W ⊕ Leaf H H.maxDegree, (((Jp gp).degree p : ℕ) : ℝ)) ≤
      ((Finset.univ.filter (fun v => gp.part v = none)).card : ℝ) * H.maxDegree + gp.hE := by
  classical
  rw [Fintype.sum_sum_type]
  have hl : ∑ l : Leaf H H.maxDegree, (((Jp gp).degree (Sum.inr l) : ℕ) : ℝ) =
      (Fintype.card (Leaf H H.maxDegree) : ℝ) := by
    simp [Jp_degree_inr]
  have hcard : Fintype.card (Leaf H H.maxDegree) = ∑ v : W, (H.maxDegree - H.degree v) := by
    simp [Fintype.card_sigma]
  have hcardR : (Fintype.card (Leaf H H.maxDegree) : ℝ) = ∑ v : W, ((H.maxDegree : ℝ) - H.degree v) := by
    rw [hcard, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [Nat.cast_sub (H.degree_le_maxDegree v)]
  have hv : ∀ v : W, (((Jp gp).degree (Sum.inl v) : ℕ) : ℝ) ≤
      (if gp.part v = none then (H.maxDegree : ℝ) else 0) +
      (if gp.part v ≠ none then (H.maxDegree : ℝ) - ∑ w, AM H gp.part gp.bip gp.side v w else 0) := by
    intro v
    by_cases hv : gp.part v = none
    · simp only [hv, if_true, ne_eq, not_true_eq_false, if_false, add_zero]
      have := Jp_degree_inl' gp v
      have : (Jp gp).degree (Sum.inl v) ≤ H.maxDegree := by omega
      exact_mod_cast this
    · simp only [hv, if_false, ne_eq, not_false_eq_true, if_true, zero_add]
      have h2 := Jp_degree_inl' gp v
      have h4 : (Cg gp).degree v ≤ H.maxDegree := by
        have := degree_split H (Cg gp) (Cg_le gp) v
        have := H.degree_le_maxDegree v
        omega
      rw [h2, Nat.cast_sub h4, AM_sum_eq]
  have hsumv : ∑ v : W, (((Jp gp).degree (Sum.inl v) : ℕ) : ℝ) ≤
      ((Finset.univ.filter (fun v => gp.part v = none)).card : ℝ) * H.maxDegree +
        ∑ v ∈ Finset.univ.filter (fun v => gp.part v ≠ none),
        ((H.maxDegree : ℝ) - ∑ w, AM H gp.part gp.bip gp.side v w) := by
    refine (Finset.sum_le_sum (fun v _ => hv v)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_filter]
    refine add_le_add (le_of_eq ?_) le_rfl
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hdef := gp.hdef
  rw [hl, hcardR]
  linarith
open Classical in
lemma PR_cnt_U {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H)
    {g : (W ⊕ Leaf H H.maxDegree) → (W ⊕ Leaf H H.maxDegree) → Fin H.maxDegree} (hg : PCol (Jp gp) g)
    (hbal : ∀ c c', ({v | Cov (Jp gp) g c v} : Set (W ⊕ Leaf H H.maxDegree)).ncard ≤
      ({v | Cov (Jp gp) g c' v} : Set (W ⊕ Leaf H H.maxDegree)).ncard + 14) (c : Fin H.maxDegree) :
    (({v : W | gp.part v ≠ none ∧ Cov (Jp gp) g c (Sum.inl v)} : Set W).ncard : ℝ) ≤
      gp.hE / H.maxDegree + 14 := by
  have hΔ0 : 0 < H.maxDegree := gp.hΔ0
  set U := Finset.univ.filter (fun v : W => gp.part v = none) with hU
  set Cn : Fin H.maxDegree → ℕ := fun c =>
    (Finset.univ.filter (fun p : W ⊕ Leaf H H.maxDegree => Cov (Jp gp) g c p)).card with hCn
  have hCn' : ∀ c, ({v | Cov (Jp gp) g c v} : Set (W ⊕ Leaf H H.maxDegree)).ncard = Cn c := by
    intro c
    rw [Set.ncard_eq_toFinset_card']
    congr 1; ext p; simp
  have hsum : ∑ c, Cn c = ∑ p : W ⊕ Leaf H H.maxDegree, (Jp gp).degree p := by
    simp only [hCn, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [← Finset.card_filter]
    exact card_Cov hg p
  have hUcov : ∀ v ∈ U, ∀ c, Cov (Jp gp) g c (Sum.inl v) := by
    intro v hv c
    have hvn : gp.part v = none := (Finset.mem_filter.mp hv).2
    have hdeg0 : (Cg gp).degree v = 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      exact hw.2.2.1 hvn
    have hd : (Jp gp).degree (Sum.inl v) = H.maxDegree := by rw [Jp_degree_inl' gp v, hdeg0]; simp
    have hc := card_Cov hg (Sum.inl v)
    rw [hd] at hc
    have : Finset.univ.filter (fun c => Cov (Jp gp) g c (Sum.inl v)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [hc]; simp
    have hmem := Finset.mem_univ c
    rw [← this, Finset.mem_filter] at hmem
    exact hmem.2
  set N : Fin H.maxDegree → Finset W := fun c =>
    Finset.univ.filter (fun v => gp.part v ≠ none ∧ Cov (Jp gp) g c (Sum.inl v)) with hN
  have hNc : ∀ c, ({v : W | gp.part v ≠ none ∧ Cov (Jp gp) g c (Sum.inl v)} : Set W).ncard = (N c).card := by
    intro c
    rw [Set.ncard_eq_toFinset_card']
    congr 1; ext v; simp [hN]
  have hge : ∀ c, U.card + (N c).card ≤ Cn c := by
    intro c
    have hdisj : Disjoint (U.map (Function.Embedding.inl (β := Leaf H H.maxDegree)))
        ((N c).map (Function.Embedding.inl (β := Leaf H H.maxDegree))) := by
      rw [Finset.disjoint_left]
      intro p hp hp'
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨w, hw, hvw⟩ := Finset.mem_map.mp hp'
      have : w = v := Sum.inl_injective hvw
      subst this
      exact (Finset.mem_filter.mp hw).2.1 (Finset.mem_filter.mp hv).2
    have hsub : U.map (Function.Embedding.inl (β := Leaf H H.maxDegree)) ∪
        (N c).map (Function.Embedding.inl (β := Leaf H H.maxDegree)) ⊆
        Finset.univ.filter (fun p : W ⊕ Leaf H H.maxDegree => Cov (Jp gp) g c p) := by
      intro p hp
      rcases Finset.mem_union.mp hp with h | h
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUcov v hv c⟩
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.2⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map] at this
    exact this
  have hreal : (∑ c, ((Cn c : ℕ) : ℝ)) ≤ (U.card : ℝ) * H.maxDegree + gp.hE := by
    have h1 : (∑ c, ((Cn c : ℕ) : ℝ)) = ∑ p : W ⊕ Leaf H H.maxDegree, (((Jp gp).degree p : ℕ) : ℝ) := by
      exact_mod_cast hsum
    rw [h1]
    exact sum_deg_Jp_le_U gp
  have hΔr : (0 : ℝ) < H.maxDegree := by exact_mod_cast hΔ0
  have hmin : ∃ c₀, ((Cn c₀ : ℕ) : ℝ) ≤ U.card + gp.hE / H.maxDegree := by
    by_contra hno
    push Not at hno
    have : Nonempty (Fin H.maxDegree) := ⟨⟨0, hΔ0⟩⟩
    have : ∑ c : Fin H.maxDegree, ((U.card : ℝ) + gp.hE / H.maxDegree) < ∑ c, ((Cn c : ℕ) : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun c _ => hno c)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    have e : (H.maxDegree : ℝ) * ((U.card : ℝ) + gp.hE / H.maxDegree) = U.card * H.maxDegree + gp.hE := by
      field_simp
    linarith
  obtain ⟨c₀, hc₀⟩ := hmin
  have h1 : Cn c ≤ Cn c₀ + 14 := by
    have := hbal c c₀; rw [hCn', hCn'] at this; exact this
  have h2 := hge c
  rw [hNc]
  have h3 : ((Cn c : ℕ) : ℝ) ≤ ((Cn c₀ : ℕ) : ℝ) + 14 := by exact_mod_cast h1
  have h4 : ((U.card : ℕ) : ℝ) + ((N c).card : ℝ) ≤ ((Cn c : ℕ) : ℝ) := by exact_mod_cast h2
  linarith
end OverfullExplicit.AsmWrap.Assembly
end
section
namespace OverfullExplicit.Partition
namespace SparsePartition
open Finset
def cover {V : Type*} (H : SimpleGraph V) : SimpleGraph (V × Bool) where
  Adj p q := H.Adj p.1 q.1 ∧ p.2 ≠ q.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, Ne.symm h.2⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩
theorem cover_adj_iff {V : Type*} (H : SimpleGraph V) (p q : V × Bool) :
    (cover H).Adj p q ↔ H.Adj p.1 q.1 ∧ p.2 ≠ q.2 := Iff.rfl
instance cover_decRel {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj] :
    DecidableRel (cover H).Adj := fun p q =>
  inferInstanceAs (Decidable (H.Adj p.1 q.1 ∧ p.2 ≠ q.2))
theorem bool_eq_of_ne_of_ne {x y z : Bool} (hx : x ≠ z) (hy : y ≠ z) : x = y := by
  cases x <;> cases y <;> cases z <;> simp_all
def flipE (V : Type*) : V × Bool ≃ V × Bool where
  toFun p := (p.1, !p.2)
  invFun p := (p.1, !p.2)
  left_inv p := by simp
  right_inv p := by simp
@[simp] theorem flipE_apply {V : Type*} (p : V × Bool) : flipE V p = (p.1, !p.2) := rfl
theorem flipE_flipE {V : Type*} (p : V × Bool) : flipE V (flipE V p) = p := by simp
theorem cover_flip_adj {V : Type*} (H : SimpleGraph V) (p q : V × Bool) :
    (cover H).Adj p q ↔ (cover H).Adj (flipE V p) (flipE V q) := by
  simp only [cover_adj_iff, flipE_apply]
  cases p.2 <;> cases q.2 <;> simp
section P9
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {a : V → V → ℝ} {W : Finset V} {side : V → Bool} {m Δ h t : ℝ}
end P9
section Assembly
variable {V : Type*} [Fintype V] [DecidableEq V] {I : Type*}
variable (lt : I → I → Prop) (c : V × Bool → I)
open Classical in
noncomputable def mcell (v : V) : I := if lt (c (v, true)) (c (v, false)) then c (v, true) else c (v, false)
open Classical in
noncomputable def sidef (v : V) : Bool := if lt (c (v, true)) (c (v, false)) then true else false
variable {lt c}
theorem c_sidef (v : V) : c (v, sidef lt c v) = mcell lt c v := by
  unfold sidef mcell
  split_ifs <;> rfl
theorem mcell_eq_of_pair (htri : ∀ a b : I, a ≠ b → lt a b ∨ lt b a) (hasy : ∀ a b, lt a b → ¬ lt b a)
    {v w : V} (h : (c (w, false) = c (v, false) ∧ c (w, true) = c (v, true)) ∨
      (c (w, false) = c (v, true) ∧ c (w, true) = c (v, false))) : mcell lt c w = mcell lt c v := by
  unfold mcell
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]
    by_cases e : c (v, true) = c (v, false)
    · rw [e]
    · have hl := htri _ _ e
      by_cases hv : lt (c (v, true)) (c (v, false))
      · have := hasy _ _ hv
        simp [hv, this]
      · have hv' : lt (c (v, false)) (c (v, true)) := hl.resolve_left hv
        simp [hv, hv']
theorem mcell_eq (htri : ∀ a b : I, a ≠ b → lt a b ∨ lt b a) (hasy : ∀ a b, lt a b → ¬ lt b a)
    (hst : ∀ p q, c p = c q → c (flipE V p) = c (flipE V q)) {v w : V} {s s' : Bool}
    (h : c (w, s) = c (v, s')) : mcell lt c w = mcell lt c v := by
  have h2 := hst _ _ h
  simp only [flipE_apply] at h2
  apply mcell_eq_of_pair htri hasy
  cases s <;> cases s' <;> simp_all
theorem exists_lift (htri : ∀ a b : I, a ≠ b → lt a b ∨ lt b a) (hasy : ∀ a b, lt a b → ¬ lt b a)
    (hst : ∀ p q, c p = c q → c (flipE V p) = c (flipE V q)) {v w : V}
    (h : mcell lt c w = mcell lt c v) : ∃ s s', c (w, s) = c (v, s') :=
  ⟨sidef lt c w, sidef lt c v, by rw [c_sidef (lt := lt) (c := c) w, c_sidef (lt := lt) (c := c) v, h]⟩
theorem sidef_eq_of_bip {v : V} (hb : c (v, false) ≠ c (v, true)) {s : Bool}
    (hs : c (v, s) = mcell lt c v) : s = sidef lt c v := by
  rw [← c_sidef (lt := lt) (c := c) v] at hs
  by_contra hne
  apply hb
  have : s = !sidef lt c v := by cases s <;> cases h : sidef lt c v <;> simp_all
  rw [this] at hs
  cases h : sidef lt c v <;> simp_all
theorem bip_iff (htri : ∀ a b : I, a ≠ b → lt a b ∨ lt b a) (hasy : ∀ a b, lt a b → ¬ lt b a)
    (hst : ∀ p q, c p = c q → c (flipE V p) = c (flipE V q)) {v w : V}
    (h : mcell lt c w = mcell lt c v) : c (w, false) ≠ c (w, true) ↔ c (v, false) ≠ c (v, true) := by
  have h1 : c (w, sidef lt c w) = c (v, sidef lt c v) := by rw [c_sidef (lt := lt) (c := c) w, c_sidef (lt := lt) (c := c) v, h]
  have h2 := hst _ _ h1
  simp only [flipE_apply] at h2
  have key : ∀ u : V, c (u, false) = c (u, true) ↔ c (u, sidef lt c u) = c (u, !sidef lt c u) := by
    intro u; cases sidef lt c u <;> simp [eq_comm]
  rw [ne_eq, ne_eq, key w, key v, h1, h2]
end Assembly
section Assemble
variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {I : Type*} [DecidableEq I] {c : V × Bool → I} {Δ n s t : ℝ} {lt : I → I → Prop}
noncomputable def Amat (H : SimpleGraph V) [DecidableRel H.Adj] (part : V → Option (Fin 5))
    (bip : Fin 5 → Bool) (side : V → Bool) : Matrix V V ℝ :=
  fun x y => if H.Adj x y ∧ part x = part y ∧ part x ≠ none ∧
    (∀ i, part x = some i → bip i → side x ≠ side y) then 1 else 0
theorem Amat_nonneg (part : V → Option (Fin 5)) (bip : Fin 5 → Bool) (side : V → Bool) (x y : V) :
    0 ≤ Amat H part bip side x y := by
  unfold Amat; split_ifs <;> norm_num
end Assemble
end SparsePartition
namespace SparsePartition
end SparsePartition
namespace SparsePartition
variable {s : ℝ} {u : ℝ → ℝ}
end SparsePartition
namespace SparsePartition
open Finset
end SparsePartition
namespace SparsePartition
end SparsePartition
end OverfullExplicit.Partition
namespace OverfullExplicit.Partition
namespace SparsePartition
open Finset
end SparsePartition
namespace SparsePartition
end SparsePartition
end OverfullExplicit.Partition
end
section
namespace OverfullExplicit.Partition
namespace EPart
open Finset SparsePartition
variable {V : Type*} [Fintype V] [DecidableEq V]
section Defs
variable (H : SimpleGraph V) [DecidableRel H.Adj] {I : Type*} [DecidableEq I]
def Stab (c : V × Bool → I) : Prop := ∀ p q, c p = c q → c (flipE V p) = c (flipE V q)
noncomputable def sZ (c : V × Bool → I) (R : Finset V) (w : V) : ℕ :=
  (univ.filter fun v => v ∉ R ∧ H.Adj w v ∧ c (w, false) ≠ c (v, true)).card
noncomputable def Z2 (c : V × Bool → I) (R : Finset V) : ℕ :=
  ∑ w ∈ univ.filter (fun w => w ∉ R), sZ H c R w
noncomputable def e2 (Y : Finset V) : ℕ := ∑ w ∈ Y, (Y.filter (H.Adj w)).card
def cellS (c : V × Bool → I) (R : Finset V) (i : I) : Finset (V × Bool) :=
  univ.filter fun z => z.1 ∉ R ∧ c z = i
def cutC (X Y : Finset (V × Bool)) : ℕ :=
  ((X ×ˢ Y).filter fun pq => (cover H).Adj pq.1 pq.2).card
def BalB (W : Finset (V × Bool)) (b τ : ℝ) : Prop :=
  ∀ X ⊆ W, b ≤ (X.card : ℝ) → b ≤ ((W \ X).card : ℝ) → τ ≤ (cutC H X (W \ X) : ℝ)
noncomputable def idegS (c : V × Bool → I) (R : Finset V) (z : V × Bool) : ℕ :=
  (univ.filter fun y : V × Bool => y.1 ∉ R ∧ (cover H).Adj z y ∧ c y = c z).card
noncomputable def prune (c : V × Bool → I) (R : Finset V) (a : ℝ) : Finset V :=
  R ∪ univ.filter fun w => w ∉ R ∧ a < (sZ H c R w : ℝ)
noncomputable def newP (c : V × Bool → I) (R : Finset V) (a : ℝ) : Finset V :=
  univ.filter fun w => w ∉ R ∧ a < (sZ H c R w : ℝ)
end Defs
section Basic
variable {H : SimpleGraph V} [DecidableRel H.Adj] {I : Type*} [DecidableEq I] {c : V × Bool → I}
theorem split_symm (hst : Stab c) {w v : V} : c (w, false) ≠ c (v, true) ↔ c (v, false) ≠ c (w, true) := by
  constructor
  · intro h h'
    apply h
    have := hst _ _ h'
    simpa [eq_comm] using this
  · intro h h'
    apply h
    have := hst _ _ h'
    simpa [eq_comm] using this
theorem prune_eq (R : Finset V) (a : ℝ) : prune H c R a = R ∪ newP H c R a := rfl
theorem sZ_anti (c : V × Bool → I) {R R' : Finset V} (h : R ⊆ R') (w : V) :
    sZ H c R' w ≤ sZ H c R w := by
  unfold sZ
  apply card_le_card
  intro v hv
  simp only [mem_filter, mem_univ, true_and] at hv ⊢
  exact ⟨fun h' => hv.1 (h h'), hv.2⟩
theorem sZ_prune_le (R : Finset V) (a : ℝ) (w : V) (hw : w ∉ prune H c R a) :
    (sZ H c (prune H c R a) w : ℝ) ≤ a := by
  have hwR : w ∉ R := fun h => hw (mem_union_left _ h)
  have h1 : ¬ a < (sZ H c R w : ℝ) := fun h =>
    hw (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hwR, h⟩))
  have h2 : (sZ H c (prune H c R a) w : ℝ) ≤ sZ H c R w := by
    exact_mod_cast sZ_anti c subset_union_left w
  push Not at h1
  linarith
theorem e2_le_sq (Y : Finset V) : (e2 H Y : ℝ) ≤ (Y.card : ℝ) ^ 2 := by
  unfold e2
  have : ∑ w ∈ Y, (Y.filter (H.Adj w)).card ≤ ∑ _w ∈ Y, Y.card :=
    sum_le_sum fun w _ => card_filter_le _ _
  rw [sum_const, smul_eq_mul] at this
  have h : (∑ w ∈ Y, ((Y.filter (H.Adj w)).card : ℝ)) ≤ (Y.card : ℝ) * Y.card := by
    exact_mod_cast this
  push_cast
  nlinarith
theorem e2_union {Y N : Finset V} (h : Disjoint Y N) : e2 H Y + e2 H N ≤ e2 H (Y ∪ N) := by
  unfold e2
  rw [sum_union h]
  apply add_le_add
  · apply sum_le_sum; intro w _; apply card_le_card; intro v hv
    simp only [mem_filter, mem_union] at hv ⊢; exact ⟨Or.inl hv.1, hv.2⟩
  · apply sum_le_sum; intro w _; apply card_le_card; intro v hv
    simp only [mem_filter, mem_union] at hv ⊢; exact ⟨Or.inr hv.1, hv.2⟩
theorem e2_mono {Y Y' : Finset V} (h : Y ⊆ Y') : e2 H Y ≤ e2 H Y' := by
  unfold e2
  calc ∑ w ∈ Y, (Y.filter (H.Adj w)).card ≤ ∑ w ∈ Y, (Y'.filter (H.Adj w)).card :=
        sum_le_sum fun w _ => card_le_card (filter_subset_filter _ h)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)
end Basic
section Inv
variable {H : SimpleGraph V} [DecidableRel H.Adj] {I : Type*} [DecidableEq I] {c : V × Bool → I}
structure InvA (H : SimpleGraph V) [DecidableRel H.Adj] (U0 : Finset V) (a : ℝ) (c : V × Bool → I)
    (R : Finset V) (M2 Sg : ℝ) : Prop where
  sub : U0 ⊆ R
  j1 : a * ((R \ U0).card : ℝ) ≤ Sg
  j2 : 2 * Sg + (Z2 H c R : ℝ) ≤ M2 + (e2 H (R \ U0) : ℝ)
  j3 : Sg + (Z2 H c R : ℝ) ≤ M2
theorem Z2_eq (R : Finset V) : (Z2 H c R : ℝ) =
    ∑ w, ∑ v, if w ∉ R ∧ v ∉ R ∧ (H.Adj w v ∧ c (w, false) ≠ c (v, true)) then (1 : ℝ) else 0 := by
  unfold Z2 sZ
  push_cast
  rw [sum_filter]
  apply sum_congr rfl
  intro w _
  rw [card_filter]
  push_cast
  by_cases hw : w ∈ R <;> simp [hw]
theorem sum_mem_eq (N : Finset V) (f : V → ℝ) : ∑ w ∈ N, f w = ∑ w, if w ∈ N then f w else 0 := by
  rw [← sum_filter]; congr 1; ext w; simp
theorem sum_sZ_eq (R N : Finset V) : (∑ w ∈ N, (sZ H c R w : ℝ)) =
    ∑ w, ∑ v, if w ∈ N ∧ v ∉ R ∧ (H.Adj w v ∧ c (w, false) ≠ c (v, true)) then (1 : ℝ) else 0 := by
  rw [sum_mem_eq]
  apply sum_congr rfl
  intro w _
  by_cases hw : w ∈ N
  · simp only [hw, if_true, true_and, sZ]
    rw [card_filter]; push_cast; rfl
  · simp [hw]
theorem e2_eq (N : Finset V) : (e2 H N : ℝ) =
    ∑ w, ∑ v, if w ∈ N ∧ v ∈ N ∧ H.Adj w v then (1 : ℝ) else 0 := by
  unfold e2
  push_cast
  rw [sum_mem_eq]
  apply sum_congr rfl
  intro w _
  by_cases hw : w ∈ N
  · simp only [hw, if_true, true_and]
    rw [card_filter]; push_cast; rw [sum_mem_eq]
    apply sum_congr rfl; intro v _; by_cases hv : v ∈ N <;> simp [hv]
  · simp [hw]
theorem InvA.prune {U0 : Finset V} {a : ℝ} {R : Finset V} {M2 Sg : ℝ} (hI : InvA H U0 a c R M2 Sg)
    (hst : Stab c) :
    InvA H U0 a c (EPart.prune H c R a) M2 (Sg + ∑ w ∈ newP H c R a, (sZ H c R w : ℝ)) := by
  set N := newP H c R a with hN
  set R' := EPart.prune H c R a with hR'
  have hNR : ∀ w, w ∈ N → w ∉ R := fun w hw => (mem_filter.mp hw).2.1
  have hR'm : ∀ w, w ∈ R' ↔ w ∈ R ∨ w ∈ N := fun w => by rw [hR', prune_eq, mem_union]
  have tri : ∀ x, (x ∈ R ∧ x ∈ R' ∧ x ∉ N) ∨ (x ∉ R ∧ x ∈ R' ∧ x ∈ N) ∨ (x ∉ R ∧ x ∉ R' ∧ x ∉ N) := by
    intro x
    by_cases h1 : x ∈ R
    · exact Or.inl ⟨h1, (hR'm x).mpr (Or.inl h1), fun h => hNR x h h1⟩
    · by_cases h2 : x ∈ N
      · exact Or.inr (Or.inl ⟨h1, (hR'm x).mpr (Or.inr h2), h2⟩)
      · exact Or.inr (Or.inr ⟨h1, fun h => ((hR'm x).mp h).elim h1 h2, h2⟩)
  have spsymm : ∀ w v, (H.Adj w v ∧ c (w, false) ≠ c (v, true)) ↔
      (H.Adj v w ∧ c (v, false) ≠ c (w, true)) := by
    intro w v
    rw [split_symm hst, H.adj_comm]
  set X2 : ℝ := ∑ w, ∑ v, if w ∈ N ∧ v ∉ R' ∧ (H.Adj w v ∧ c (w, false) ≠ c (v, true))
    then (1 : ℝ) else 0 with hX2
  set X1 : ℝ := ∑ w, ∑ v, if w ∉ R' ∧ v ∈ N ∧ (H.Adj w v ∧ c (w, false) ≠ c (v, true))
    then (1 : ℝ) else 0 with hX1
  set XN : ℝ := ∑ w, ∑ v, if w ∈ N ∧ v ∈ N ∧ (H.Adj w v ∧ c (w, false) ≠ c (v, true))
    then (1 : ℝ) else 0 with hXN
  have h12 : X1 = X2 := by
    rw [hX1, hX2, sum_comm]
    apply sum_congr rfl; intro w _; apply sum_congr rfl; intro v _
    by_cases h : v ∉ R' ∧ w ∈ N ∧ (H.Adj v w ∧ c (v, false) ≠ c (w, true))
    · rw [if_pos h, if_pos ⟨h.2.1, h.1, (spsymm v w).mp h.2.2⟩]
    · rw [if_neg h, if_neg]; rintro ⟨h1, h2, h3⟩; exact h ⟨h2, h1, (spsymm w v).mp h3⟩
  have hZ : (Z2 H c R : ℝ) = (Z2 H c R' : ℝ) + X1 + X2 + XN := by
    rw [Z2_eq, Z2_eq, hX1, hX2, hXN, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro w _
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro v _
    rcases tri w with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
    rcases tri v with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;>
    by_cases h : (H.Adj w v ∧ c (w, false) ≠ c (v, true)) <;>
    simp [a1, a2, a3, b1, b2, b3, h]
  have hS : (∑ w ∈ N, (sZ H c R w : ℝ)) = X2 + XN := by
    rw [sum_sZ_eq, hX2, hXN, ← sum_add_distrib]
    apply sum_congr rfl; intro w _
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro v _
    rcases tri w with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
    rcases tri v with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;>
    by_cases h : (H.Adj w v ∧ c (w, false) ≠ c (v, true)) <;>
    simp [a1, a2, a3, b1, b2, b3, h]
  have hXNe : XN ≤ (e2 H N : ℝ) := by
    rw [e2_eq, hXN]
    apply sum_le_sum; intro w _; apply sum_le_sum; intro v _
    by_cases h : w ∈ N ∧ v ∈ N ∧ (H.Adj w v ∧ c (w, false) ≠ c (v, true))
    · rw [if_pos h, if_pos ⟨h.1, h.2.1, h.2.2.1⟩]
    · rw [if_neg h]; split_ifs <;> norm_num
  have hX20 : 0 ≤ X2 := sum_nonneg fun w _ => sum_nonneg fun v _ => by split_ifs <;> norm_num
  have hdisj : Disjoint (R \ U0) N := by
    rw [disjoint_left]; intro w hw hwN; exact hNR w hwN (mem_sdiff.mp hw).1
  have hsplit : R' \ U0 = (R \ U0) ∪ N := by
    ext w
    simp only [mem_sdiff, mem_union, hR'm]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr h1
    · rintro (⟨h1, h2⟩ | h1)
      · exact ⟨Or.inl h1, h2⟩
      · exact ⟨Or.inr h1, fun h => hNR w h1 (hI.sub h)⟩
  have he : (e2 H (R \ U0) : ℝ) + e2 H N ≤ e2 H (R' \ U0) := by
    rw [hsplit]; exact_mod_cast e2_union hdisj
  have hc : ((R' \ U0).card : ℝ) = ((R \ U0).card : ℝ) + N.card := by
    rw [hsplit, card_union_of_disjoint hdisj]; push_cast; ring
  have hN1 : a * (N.card : ℝ) ≤ ∑ w ∈ N, (sZ H c R w : ℝ) := by
    have := card_nsmul_le_sum N (fun w => (sZ H c R w : ℝ)) a
      (fun w hw => (mem_filter.mp hw).2.2.le)
    rw [nsmul_eq_mul] at this; linarith
  refine ⟨hI.sub.trans (fun w hw => (hR'm w).mpr (Or.inl hw)), ?_, ?_, ?_⟩
  · rw [hc]; have := hI.j1; nlinarith
  · have := hI.j2; rw [hS]; linarith
  · have := hI.j3; rw [hS]; linarith
theorem InvA.refine {U0 : Finset V} {a : ℝ} {R : Finset V} {M2 Sg : ℝ} (hI : InvA H U0 a c R M2 Sg)
    {J : Type*} [DecidableEq J] {c' : V × Bool → J} {K : ℝ}
    (hK : (Z2 H c' R : ℝ) ≤ Z2 H c R + K) : InvA H U0 a c' R (M2 + K) Sg :=
  ⟨hI.sub, hI.j1, by have := hI.j2; linarith, by have := hI.j3; linarith⟩
noncomputable def newSet (H : SimpleGraph V) [DecidableRel H.Adj] (c : V × Bool → I)
    {J : Type*} [DecidableEq J] (c' : V × Bool → J) (R : Finset V) : Finset (V × V) :=
  univ.filter fun wv => wv.1 ∉ R ∧ wv.2 ∉ R ∧ H.Adj wv.1 wv.2 ∧ c (wv.1, false) = c (wv.2, true) ∧
    c' (wv.1, false) ≠ c' (wv.2, true)
theorem Z2_le_new {J : Type*} [DecidableEq J] (c' : V × Bool → J) (R : Finset V) :
    (Z2 H c' R : ℝ) ≤ Z2 H c R + (newSet H c c' R).card := by
  rw [Z2_eq, Z2_eq]
  have e : ((newSet H c c' R).card : ℝ) = ∑ w, ∑ v, if w ∉ R ∧ v ∉ R ∧ H.Adj w v ∧
      c (w, false) = c (v, true) ∧ c' (w, false) ≠ c' (v, true) then (1 : ℝ) else 0 := by
    unfold newSet
    rw [card_filter]; push_cast
    rw [← Fintype.sum_prod_type']
  rw [e, ← sum_add_distrib]
  apply sum_le_sum; intro w _
  rw [← sum_add_distrib]
  apply sum_le_sum; intro v _
  by_cases hw : w ∈ R <;> by_cases hv : v ∈ R <;> by_cases ha : H.Adj w v <;>
    by_cases h2 : c (w, false) = c (v, true) <;> by_cases h3 : c' (w, false) = c' (v, true) <;>
    simp [hw, hv, ha, h2, h3]
def refineS (c : V × Bool → I) (S : Finset (V × Bool)) : V × Bool → I × Bool × Bool :=
  fun x => (c x, decide (x ∈ S), decide (flipE V x ∈ S))
theorem stab_refineS (hst : Stab c) (S : Finset (V × Bool)) : Stab (refineS c S) := by
  intro p q h
  simp only [refineS, Prod.mk.injEq, decide_eq_decide] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨hst p q h1, ?_, ?_⟩
  · simpa using h3
  · simpa using h2
theorem new_sheet_le (R : Finset V) (i : I) (S : Finset (V × Bool))
    (hS : S ⊆ cellS c R i) (b : Bool) :
    ((univ.filter fun wv : V × V => wv.1 ∉ R ∧ wv.2 ∉ R ∧ H.Adj wv.1 wv.2 ∧
      c (wv.1, b) = c (wv.2, !b) ∧ ((wv.1, b) ∈ S ↔ (wv.2, !b) ∉ S)).card) ≤
      cutC H S (cellS c R i \ S) := by
  unfold cutC
  have hSi : ∀ x ∈ S, x.1 ∉ R ∧ c x = i := fun x hx => by
    have := hS hx; simp only [cellS, mem_filter, mem_univ, true_and] at this; exact this
  let f : V × V → (V × Bool) × (V × Bool) := fun wv =>
    if (wv.1, b) ∈ S then ((wv.1, b), (wv.2, !b)) else ((wv.2, !b), (wv.1, b))
  apply card_le_card_of_injOn f
  · intro wv hwv
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hwv
    obtain ⟨h1, h2, h3, h4, h5⟩ := hwv
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq, cover_adj_iff, mem_sdiff, cellS,
      mem_filter, mem_univ, true_and, f]
    by_cases hw : (wv.1, b) ∈ S
    · rw [if_pos hw]
      have hv := h5.mp hw
      have := (hSi _ hw).2
      refine ⟨⟨hw, ⟨h2, ?_⟩, hv⟩, h3, by cases b <;> simp⟩
      rw [← h4]; exact this
    · rw [if_neg hw]
      have hv : (wv.2, !b) ∈ S := by by_contra hv; exact hw (h5.mpr hv)
      have := (hSi _ hv).2
      refine ⟨⟨hv, ⟨h1, ?_⟩, hw⟩, h3.symm, by cases b <;> simp⟩
      rw [h4]; exact this
  · intro x hx y hy hxy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    simp only [f] at hxy
    by_cases hx1 : (x.1, b) ∈ S <;> by_cases hy1 : (y.1, b) ∈ S <;>
      simp only [hx1, hy1, if_true, if_false, Prod.mk.injEq] at hxy
    · exact Prod.ext hxy.1.1 hxy.2.1
    · cases b <;> simp at hxy
    · cases b <;> simp at hxy
    · exact Prod.ext hxy.2.1 hxy.1.1
theorem new_refineS_le (hst : Stab c) (R : Finset V) (i : I) (S : Finset (V × Bool))
    (hS : S ⊆ cellS c R i) :
    ((newSet H c (refineS c S) R).card : ℝ) ≤ 2 * cutC H S (cellS c R i \ S) ∧
    ((∀ x, flipE V x ∈ S ↔ x ∈ S) →
      ((newSet H c (refineS c S) R).card : ℝ) ≤ cutC H S (cellS c R i \ S)) := by
  have h0 := new_sheet_le (H := H) (c := c) R i S hS false
  have h1 := new_sheet_le (H := H) (c := c) R i S hS true
  set A0 := (univ.filter fun wv : V × V => wv.1 ∉ R ∧ wv.2 ∉ R ∧ H.Adj wv.1 wv.2 ∧
      c (wv.1, false) = c (wv.2, !false) ∧ ((wv.1, false) ∈ S ↔ (wv.2, !false) ∉ S)) with hA0
  set A1 := (univ.filter fun wv : V × V => wv.1 ∉ R ∧ wv.2 ∉ R ∧ H.Adj wv.1 wv.2 ∧
      c (wv.1, true) = c (wv.2, !true) ∧ ((wv.1, true) ∈ S ↔ (wv.2, !true) ∉ S)) with hA1
  have hsub : newSet H c (refineS c S) R ⊆ A0 ∪ A1 := by
    intro wv hwv
    simp only [newSet, refineS, mem_filter, mem_univ, true_and, ne_eq, Prod.mk.injEq,
      decide_eq_decide, not_and] at hwv
    obtain ⟨h1, h2, h3, h4, h5⟩ := hwv
    have h4' : c (wv.1, true) = c (wv.2, false) := by
      have := hst _ _ h4; simpa using this
    simp only [hA0, hA1, mem_union, mem_filter, mem_univ, true_and, Bool.not_false, Bool.not_true]
    by_cases e : ((wv.1, false) ∈ S ↔ (wv.2, true) ∈ S)
    · right
      refine ⟨h1, h2, h3, h4', ?_⟩
      have := h5 h4 e
      simp only [flipE_apply, Bool.not_false, Bool.not_true] at this
      tauto
    · left
      exact ⟨h1, h2, h3, h4, by tauto⟩
  refine ⟨?_, ?_⟩
  · have := (card_le_card hsub).trans (card_union_le A0 A1)
    have h' : ((newSet H c (refineS c S) R).card : ℝ) ≤ A0.card + A1.card := by exact_mod_cast this
    have h0' : (A0.card : ℝ) ≤ cutC H S (cellS c R i \ S) := by exact_mod_cast h0
    have h1' : (A1.card : ℝ) ≤ cutC H S (cellS c R i \ S) := by exact_mod_cast h1
    linarith
  · intro hinv
    have hsub' : newSet H c (refineS c S) R ⊆ A0 := by
      intro wv hwv
      rcases mem_union.mp (hsub hwv) with h | h
      · exact h
      · simp only [hA0, hA1, mem_filter, mem_univ, true_and, Bool.not_false, Bool.not_true] at h ⊢
        obtain ⟨h1, h2, h3, h4, h5⟩ := h
        refine ⟨h1, h2, h3, ?_, ?_⟩
        · have := hst _ _ h4; simpa using this
        · have e1 := hinv (wv.1, false)
          have e2 := hinv (wv.2, true)
          simp only [flipE_apply, Bool.not_false, Bool.not_true] at e1 e2
          rw [← e1, ← e2]; exact h5
    have := card_le_card hsub'
    have h' : ((newSet H c (refineS c S) R).card : ℝ) ≤ A0.card := by exact_mod_cast this
    have h0' : (A0.card : ℝ) ≤ cutC H S (cellS c R i \ S) := by exact_mod_cast h0
    linarith
end Inv
section Root
theorem root_le {ρ m u y : ℝ} (hρ : 0 < ρ) (hm : 0 < m) (hmρ : 2 * m < ρ ^ 2)
    (hu : m < ρ * u - u ^ 2 / 2) (h1 : ρ * y ≤ m + y ^ 2 / 2) (h2 : ρ * y ≤ 2 * m) : y ≤ u := by
  by_contra hyu
  push Not at hyu
  set yc := 2 * m / ρ with hyc
  have hyyc : y ≤ yc := by rw [hyc, le_div_iff₀ hρ]; linarith
  have hfyc : m < ρ * yc - yc ^ 2 / 2 := by
    rw [hyc]
    have e : ρ * (2 * m / ρ) - (2 * m / ρ) ^ 2 / 2 = 2 * m - 2 * m ^ 2 / ρ ^ 2 := by
      field_simp
    rw [e]
    have : 2 * m ^ 2 / ρ ^ 2 < m := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have key : (yc - u) * (ρ * y - y ^ 2 / 2 - m) = (yc - y) * (ρ * u - u ^ 2 / 2 - m) +
      (y - u) * (ρ * yc - yc ^ 2 / 2 - m) + (y - u) * (yc - y) * (yc - u) / 2 := by ring
  have t1 : 0 ≤ (yc - y) * (ρ * u - u ^ 2 / 2 - m) := mul_nonneg (by linarith) (by linarith)
  have t2 : 0 < (y - u) * (ρ * yc - yc ^ 2 / 2 - m) := mul_pos (by linarith) (by linarith)
  have t3 : 0 ≤ (y - u) * (yc - y) * (yc - u) / 2 := by
    have := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ y - u) (by linarith : (0:ℝ) ≤ yc - y))
      (by linarith : (0:ℝ) ≤ yc - u)
    linarith
  have hpos : 0 < (yc - u) * (ρ * y - y ^ 2 / 2 - m) := by rw [key]; linarith
  have hneg : (yc - u) * (ρ * y - y ^ 2 / 2 - m) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  linarith
theorem root_le_abs {ρ m u Y M Δ : ℝ} (hΔ : 0 < Δ) (hρ : 0 < ρ) (hm : 0 < m) (hmρ : 2 * m < ρ ^ 2)
    (hu : m < ρ * u - u ^ 2 / 2) (hM : M ≤ m * Δ ^ 2)
    (h1 : ρ * Δ * Y ≤ M + Y ^ 2 / 2) (h2 : ρ * Δ * Y ≤ 2 * M) : Y ≤ u * Δ := by
  have hy := root_le (y := Y / Δ) hρ hm hmρ hu ?_ ?_
  · rwa [div_le_iff₀ hΔ] at hy
  · have e : ρ * (Y / Δ) = (ρ * Δ * Y) / Δ ^ 2 := by field_simp
    have e2 : m + (Y / Δ) ^ 2 / 2 = (m * Δ ^ 2 + Y ^ 2 / 2) / Δ ^ 2 := by field_simp
    rw [e, e2]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  · have e : ρ * (Y / Δ) = (ρ * Δ * Y) / Δ ^ 2 := by field_simp
    have e2 : 2 * m = (2 * (m * Δ ^ 2)) / Δ ^ 2 := by field_simp
    rw [e, e2]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
theorem InvA.root_ineq {H : SimpleGraph V} [DecidableRel H.Adj] {I : Type*} [DecidableEq I]
    {c : V × Bool → I} {U0 R : Finset V} {a M2 Sg : ℝ} (hI : InvA H U0 a c R M2 Sg) :
    a * ((R \ U0).card : ℝ) ≤ M2 / 2 + ((R \ U0).card : ℝ) ^ 2 / 2 ∧
    a * ((R \ U0).card : ℝ) ≤ M2 := by
  have h1 := hI.j1
  have h2 := hI.j2
  have h3 := hI.j3
  have he := e2_le_sq (H := H) (R \ U0)
  have hZ : (0 : ℝ) ≤ Z2 H c R := Nat.cast_nonneg _
  constructor <;> linarith
end Root
section Cells
variable {H : SimpleGraph V} [DecidableRel H.Adj] {I : Type*} [DecidableEq I] {c : V × Bool → I}
theorem mem_cellS {R : Finset V} {i : I} {z : V × Bool} : z ∈ cellS c R i ↔ z.1 ∉ R ∧ c z = i := by
  simp [cellS]
theorem idegS_add_sZ (R : Finset V) (v : V) :
    idegS H c R (v, false) + sZ H c R v = (univ.filter fun u => u ∉ R ∧ H.Adj v u).card := by
  have e1 : idegS H c R (v, false) =
      ((univ.filter fun u => u ∉ R ∧ H.Adj v u).filter fun u => c (u, true) = c (v, false)).card := by
    unfold idegS
    apply card_bij (fun y _ => y.1)
    · intro y hy
      simp only [mem_filter, mem_univ, true_and, cover_adj_iff] at hy ⊢
      have hy2 : y.2 = true := by cases h : y.2 <;> simp_all
      refine ⟨⟨hy.1, hy.2.1.1⟩, ?_⟩
      have : y = (y.1, true) := Prod.ext rfl hy2
      rw [← this]; exact hy.2.2
    · intro y hy y' hy' h
      simp only [mem_filter, mem_univ, true_and, cover_adj_iff] at hy hy'
      have h2 : y.2 = true := by cases h : y.2 <;> simp_all
      have h2' : y'.2 = true := by cases h : y'.2 <;> simp_all
      exact Prod.ext h (h2.trans h2'.symm)
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu
      refine ⟨(u, true), ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and, cover_adj_iff]
      exact ⟨hu.1.1, ⟨hu.1.2, by simp⟩, hu.2⟩
  have e2 : sZ H c R v =
      ((univ.filter fun u => u ∉ R ∧ H.Adj v u).filter fun u => ¬ c (u, true) = c (v, false)).card := by
    unfold sZ
    congr 1; ext u; simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, fun h => h3 h.symm⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, fun h => h3 h.symm⟩
  rw [e1, e2, card_filter_add_card_filter_not]
theorem idegS_flip (hst : Stab c) (R : Finset V) (z : V × Bool) :
    idegS H c R (flipE V z) = idegS H c R z := by
  have key : ∀ z, idegS H c R (flipE V z) ≤ idegS H c R z := by
    intro z
    unfold idegS
    apply card_le_card_of_injOn (flipE V)
    · intro y hy
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
      refine ⟨by simpa using hy.1, ?_, ?_⟩
      · have := (cover_flip_adj H (flipE V z) y).mp hy.2.1
        rwa [flipE_flipE] at this
      · have := hst _ _ hy.2.2
        rwa [flipE_flipE] at this
    · intro y _ y' _ h
      exact (flipE V).injective h
  apply le_antisymm (key z)
  have := key (flipE V z)
  rwa [flipE_flipE] at this
theorem idegS_eq_false (hst : Stab c) (R : Finset V) (v : V) (b : Bool) :
    idegS H c R (v, b) = idegS H c R (v, false) := by
  cases b
  · rfl
  · have := idegS_flip (H := H) hst R (v, false)
    simpa using this
theorem idegS_ge (hst : Stab c) (R : Finset V) (v : V) (b : Bool) :
    (H.degree v : ℝ) - R.card - sZ H c R v ≤ idegS H c R (v, b) := by
  rw [idegS_eq_false hst]
  have h1 := idegS_add_sZ (H := H) (c := c) R v
  have h2 : H.degree v = (univ.filter fun u => u ∉ R ∧ H.Adj v u).card +
      (univ.filter fun u => u ∈ R ∧ H.Adj v u).card := by
    rw [← card_union_of_disjoint]
    · rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext u
      simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_filter, mem_univ, true_and]; tauto
    · rw [disjoint_left]; intro u h h'
      exact (mem_filter.mp h).2.1 (mem_filter.mp h').2.1
  have h3 : (univ.filter fun u => u ∈ R ∧ H.Adj v u).card ≤ R.card :=
    card_le_card fun u hu => (mem_filter.mp hu).2.1
  have h1' : (idegS H c R (v, false) : ℝ) + sZ H c R v =
      (univ.filter fun u => u ∉ R ∧ H.Adj v u).card := by exact_mod_cast h1
  have h2' : (H.degree v : ℝ) = (univ.filter fun u => u ∉ R ∧ H.Adj v u).card +
      (univ.filter fun u => u ∈ R ∧ H.Adj v u).card := by exact_mod_cast h2
  have h3' : ((univ.filter fun u => u ∈ R ∧ H.Adj v u).card : ℝ) ≤ R.card := by exact_mod_cast h3
  linarith
theorem idegS_le_sheet (R : Finset V) (i : I) (z : V × Bool) (hz : z ∈ cellS c R i) :
    idegS H c R z ≤ ((cellS c R i).filter fun y => y.2 = !z.2).card := by
  unfold idegS
  apply card_le_card
  intro y hy
  simp only [mem_filter, mem_univ, true_and, cover_adj_iff, mem_cellS] at hy hz ⊢
  refine ⟨⟨hy.1, by rw [hy.2.2, hz.2]⟩, ?_⟩
  have := hy.2.1.2
  cases h : z.2 <;> cases h' : y.2 <;> simp_all
theorem two_delta_le_card (R : Finset V) (i : I) {δ : ℝ} (hδ : 0 < δ)
    (hdeg : ∀ z ∈ cellS c R i, δ ≤ (idegS H c R z : ℝ)) {z0 : V × Bool} (hz0 : z0 ∈ cellS c R i) :
    2 * δ ≤ ((cellS c R i).card : ℝ) := by
  have h0 := hdeg z0 hz0
  have hpos : 0 < idegS H c R z0 := by
    have : (0 : ℝ) < idegS H c R z0 := lt_of_lt_of_le hδ h0
    exact_mod_cast this
  obtain ⟨y, hy⟩ := card_pos.mp hpos
  have hy' := hy
  simp only [idegS, mem_filter, mem_univ, true_and, cover_adj_iff] at hy'
  have hz0' := mem_cellS.mp hz0
  have hyc : y ∈ cellS c R i := mem_cellS.mpr ⟨hy'.1, by rw [hy'.2.2, hz0'.2]⟩
  have hy2 : y.2 = !z0.2 := by
    have := hy'.2.1.2
    cases h : z0.2 <;> cases h' : y.2 <;> simp_all
  have a1 := idegS_le_sheet (H := H) R i z0 hz0
  have a2 := idegS_le_sheet (H := H) R i y hyc
  rw [hy2, Bool.not_not] at a2
  have hsplit := card_filter_add_card_filter_not (s := cellS c R i) (fun y => y.2 = !z0.2)
  have e : ((cellS c R i).filter fun y => ¬ y.2 = !z0.2) = (cellS c R i).filter fun y => y.2 = z0.2 := by
    ext x; simp only [mem_filter]; cases x.2 <;> cases z0.2 <;> simp
  rw [e] at hsplit
  have b1 : δ ≤ (((cellS c R i).filter fun y => y.2 = !z0.2).card : ℝ) :=
    h0.trans (by exact_mod_cast a1)
  have b2 : δ ≤ (((cellS c R i).filter fun y' => y'.2 = z0.2).card : ℝ) :=
    (hdeg y hyc).trans (by exact_mod_cast a2)
  have : (((cellS c R i).filter fun y => y.2 = !z0.2).card : ℝ) +
      ((cellS c R i).filter fun y => y.2 = z0.2).card = (cellS c R i).card := by exact_mod_cast hsplit
  linarith
theorem cutC_eq (X Y : Finset (V × Bool)) :
    cutC H X Y = ∑ x ∈ X, (Y.filter ((cover H).Adj x)).card := by
  unfold cutC
  rw [card_filter, sum_product]
  apply sum_congr rfl; intro x _
  rw [card_filter]
theorem cutC_comm (X Y : Finset (V × Bool)) : cutC H X Y = cutC H Y X := by
  unfold cutC
  apply card_bij (fun pq _ => pq.swap)
  · intro pq h
    simp only [mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at h ⊢
    exact ⟨⟨h.1.2, h.1.1⟩, h.2.symm⟩
  · intro a _ b _ h; exact Prod.swap_injective h
  · intro pq h
    refine ⟨pq.swap, ?_, by simp⟩
    simp only [mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at h ⊢
    exact ⟨⟨h.1.2, h.1.1⟩, h.2.symm⟩
theorem auto_cut (R : Finset V) (i : I) {δ : ℝ}
    (hdeg : ∀ z ∈ cellS c R i, δ ≤ (idegS H c R z : ℝ)) (X : Finset (V × Bool))
    (hX : X ⊆ cellS c R i) :
    (X.card : ℝ) * δ - (X.card : ℝ) ^ 2 / 2 ≤ cutC H X (cellS c R i \ X) := by
  set W := cellS c R i with hW
  rw [cutC_eq]
  have hx : ∀ x ∈ X, (idegS H c R x : ℝ) ≤ ((W \ X).filter ((cover H).Adj x)).card +
      (X.filter ((cover H).Adj x)).card := by
    intro x hxX
    have hxW := mem_cellS.mp (hX hxX)
    have : idegS H c R x ≤ ((W \ X).filter ((cover H).Adj x) ∪ X.filter ((cover H).Adj x)).card := by
      unfold idegS
      apply card_le_card
      intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      have hyW : y ∈ W := mem_cellS.mpr ⟨hy.1, by rw [hy.2.2, hxW.2]⟩
      simp only [mem_union, mem_filter, mem_sdiff]
      by_cases hyX : y ∈ X
      · exact Or.inr ⟨hyX, hy.2.1⟩
      · exact Or.inl ⟨⟨hyW, hyX⟩, hy.2.1⟩
    have h2 := card_union_le ((W \ X).filter ((cover H).Adj x)) (X.filter ((cover H).Adj x))
    exact_mod_cast this.trans h2
  set X0 := X.filter (fun y => y.2 = false) with hX0
  set X1 := X.filter (fun y => ¬ y.2 = false) with hX1
  have hinner : ∀ x ∈ X, (X.filter ((cover H).Adj x)).card ≤ if x.2 = false then X1.card else X0.card := by
    intro x _
    split_ifs with hx2
    · apply card_le_card; intro y hy
      simp only [hX1, mem_filter, cover_adj_iff] at hy ⊢
      refine ⟨hy.1, ?_⟩; have := hy.2.2; rw [hx2] at this; simpa using this.symm
    · apply card_le_card; intro y hy
      simp only [hX0, mem_filter, cover_adj_iff] at hy ⊢
      refine ⟨hy.1, ?_⟩; have := hy.2.2
      cases h : x.2 <;> cases h' : y.2 <;> simp_all
  have hsum : (∑ x ∈ X, ((X.filter ((cover H).Adj x)).card : ℝ)) ≤ 2 * ((X0.card : ℝ) * X1.card) := by
    calc (∑ x ∈ X, ((X.filter ((cover H).Adj x)).card : ℝ))
        ≤ ∑ x ∈ X, ((if x.2 = false then X1.card else X0.card : ℕ) : ℝ) :=
          sum_le_sum fun x hx => by exact_mod_cast hinner x hx
      _ = ∑ x ∈ X0, (X1.card : ℝ) + ∑ x ∈ X1, (X0.card : ℝ) := by
          rw [← sum_filter_add_sum_filter_not X (fun y => y.2 = false)]
          congr 1
          · apply sum_congr rfl; intro x hx; rw [(mem_filter.mp hx).2]; simp
          · apply sum_congr rfl; intro x hx; rw [if_neg (mem_filter.mp hx).2]
      _ = 2 * ((X0.card : ℝ) * X1.card) := by rw [sum_const, sum_const]; simp; ring
  have hcard : (X0.card : ℝ) + X1.card = X.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := X) (fun y => y.2 = false)
  have hdegsum : (X.card : ℝ) * δ ≤ ∑ x ∈ X, (idegS H c R x : ℝ) := by
    have := card_nsmul_le_sum X (fun x => (idegS H c R x : ℝ)) δ (fun x hx => hdeg x (hX hx))
    rwa [nsmul_eq_mul] at this
  have hsplit : (∑ x ∈ X, (idegS H c R x : ℝ)) ≤ (∑ x ∈ X, (((W \ X).filter ((cover H).Adj x)).card : ℝ)) +
      ∑ x ∈ X, ((X.filter ((cover H).Adj x)).card : ℝ) := by
    rw [← sum_add_distrib]; exact sum_le_sum hx
  push_cast
  nlinarith [sq_nonneg ((X0.card : ℝ) - X1.card)]
end Cells
noncomputable def wcount (part : V → Option (Fin 5)) (bip : Fin 5 → Bool) : ℕ :=
  ∑ i ∈ univ.filter (fun i : Fin 5 => ∃ v, part v = some i), if bip i = true then 2 else 1
section Export
variable {H : SimpleGraph V} [DecidableRel H.Adj] {I : Type*} [DecidableEq I] {c : V × Bool → I}
  {lt : I → I → Prop}
theorem class_big (hst : Stab c) (htri : ∀ a b : I, a ≠ b → lt a b ∨ lt b a)
    (hasy : ∀ a b, lt a b → ¬ lt b a) (R : Finset V) (v : V) :
    idegS H c R (v, sidef lt c v) ≤
      (univ.filter fun w => w ∉ R ∧ mcell lt c w = mcell lt c v).card := by
  unfold idegS
  apply card_le_card_of_injOn Prod.fst
  · intro y hy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
    refine ⟨hy.1, ?_⟩
    exact mcell_eq htri hasy hst (s := y.2) (s' := sidef lt c v) hy.2.2
  · intro y hy y' hy' h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy hy'
    have := bool_eq_of_ne_of_ne (Ne.symm ((cover_adj_iff H _ y).mp hy.2.1).2)
      (Ne.symm ((cover_adj_iff H _ y').mp hy'.2.1).2)
    exact Prod.ext h this
theorem labels5 (hst : Stab c) (htri : ∀ a b : I, a ≠ b → lt a b ∨ lt b a)
    (hasy : ∀ a b, lt a b → ¬ lt b a) (R : Finset V) {δ : ℝ}
    (hδ : (Fintype.card V : ℝ) / 6 < δ) (hdeg : ∀ v, v ∉ R → δ ≤ (idegS H c R (v, sidef lt c v) : ℝ)) :
    ∃ lab : V → Fin 5, ∀ u v, u ∉ R → v ∉ R → (lab u = lab v ↔ mcell lt c u = mcell lt c v) := by
  classical
  set Mset : Finset I := (univ.filter fun v => v ∉ R).image (mcell lt c) with hM
  have hMcard : Mset.card ≤ 5 := by
    by_contra hcon
    push Not at hcon
    have hsum := Finset.card_eq_sum_card_image (mcell lt c) (univ.filter fun v => v ∉ R)
    rw [← hM] at hsum
    have hle : (univ.filter fun v => v ∉ R).card ≤ Fintype.card V := card_le_univ _
    have hge : ∀ i ∈ Mset, δ ≤
        (((univ.filter fun v => v ∉ R).filter fun x => mcell lt c x = i).card : ℝ) := by
      intro i hi
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hi
      have hv' := (mem_filter.mp hv).2
      refine (hdeg v hv').trans ?_
      have := class_big (H := H) hst htri hasy R v
      refine (Nat.cast_le.mpr this).trans (le_of_eq ?_)
      congr 2
      ext w
      simp only [mem_filter, mem_univ, true_and]
    have h1 : (Mset.card : ℝ) * δ ≤ ((univ.filter fun v => v ∉ R).card : ℝ) := by
      rw [hsum]
      push_cast
      calc (Mset.card : ℝ) * δ = ∑ _i ∈ Mset, δ := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := sum_le_sum hge
    have h2 : ((univ.filter fun v => v ∉ R).card : ℝ) ≤ Fintype.card V := by exact_mod_cast hle
    have h3 : (6 : ℝ) ≤ Mset.card := by exact_mod_cast hcon
    have hn0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    nlinarith
  refine ⟨fun v => if h : mcell lt c v ∈ Mset then Fin.castLE hMcard (Mset.equivFin ⟨mcell lt c v, h⟩)
    else 0, ?_⟩
  intro u v hu hv
  have hu' : mcell lt c u ∈ Mset := mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, hu⟩, rfl⟩
  have hv' : mcell lt c v ∈ Mset := mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩
  simp only [hu', hv', dite_true]
  constructor
  · intro h
    have := (Mset.equivFin).injective (Fin.castLE_injective hMcard h)
    exact congrArg Subtype.val this
  · intro h
    congr 2
    exact Subtype.ext h
theorem export_partS (hst : Stab c) {U0 R : Finset V} {a s M2 Sg Δ θ b τ : ℝ}
    (hI : InvA H U0 a c R M2 Sg) (hsurv : ∀ w, w ∉ R → (sZ H c R w : ℝ) ≤ s)
    (hdU0 : ∀ w, w ∉ U0 → (1 - θ) * Δ ≤ (H.degree w : ℝ)) (hΔ : (H.maxDegree : ℝ) = Δ)
    (hbig : (Fintype.card V : ℝ) / 6 < (1 - θ) * Δ - R.card - s)
    (hRn : (R.card : ℝ) < Fintype.card V)
    (hb : 0 < b) (hcut : ∀ i, BalB H (cellS c R i) b τ) :
    ∃ (part : V → Option (Fin 5)) (bip : Fin 5 → Bool) (side : V → Bool),
      (∀ v, part v = none ↔ v ∈ R) ∧ (∃ v, part v ≠ none) ∧
      (∀ v, part v ≠ none → Δ - (θ * Δ + R.card + s) ≤ ∑ w, Amat H part bip side v w) ∧
      (∑ v ∈ univ.filter (fun v => part v ≠ none), (Δ - ∑ w, Amat H part bip side v w)) +
          ∑ v, (Δ - (H.degree v : ℝ)) ≤
        2 * ∑ v ∈ univ.filter (fun v => v ∉ R), (Δ - (H.degree v : ℝ)) + R.card * Δ + M2 -
          2 * a * (R \ U0).card ∧
      (∀ (i : Fin 5) (X : Finset (V × Bool)),
        X ⊆ univ.filter (fun p => part p.1 = some i ∧ (bip i = true → p.2 = side p.1)) →
        b ≤ X.card →
        b ≤ ((univ.filter (fun p => part p.1 = some i ∧ (bip i = true → p.2 = side p.1))) \ X).card →
        τ ≤ ((X ×ˢ ((univ.filter (fun p => part p.1 = some i ∧
          (bip i = true → p.2 = side p.1))) \ X)).filter
          (fun pq => H.Adj pq.1.1 pq.2.1 ∧ pq.1.2 ≠ pq.2.2)).card) ∧
      ∀ L : Finset I, (∀ l ∈ L, ∃ z : V × Bool, z.1 ∉ R ∧ c z = l) → L.card ≤ wcount part bip := by
  classical
  let lt : I → I → Prop := WellOrderingRel
  have htri : ∀ a b : I, a ≠ b → lt a b ∨ lt b a := by
    intro a b hne
    rcases trichotomous_of WellOrderingRel a b with h | h | h
    · exact Or.inl h
    · exact absurd h hne
    · exact Or.inr h
  have hasy : ∀ a b : I, lt a b → ¬ lt b a := fun a b h => asymm h
  have hdegH : ∀ v, (H.degree v : ℝ) ≤ Δ := by
    intro v; rw [← hΔ]; exact_mod_cast H.degree_le_maxDegree v
  have hideg : ∀ v, v ∉ R → ∀ t : Bool, (1 - θ) * Δ - R.card - s ≤ (idegS H c R (v, t) : ℝ) := by
    intro v hv t
    have h1 := idegS_ge (H := H) hst R v t
    have h2 := hsurv v hv
    have h3 := hdU0 v (fun h => hv (hI.sub h))
    linarith
  obtain ⟨lab, hlab⟩ := labels5 (H := H) (lt := lt) hst htri hasy R hbig
    (fun v hv => hideg v hv _)
  obtain ⟨part, hpn, hps⟩ : ∃ part : V → Option (Fin 5), (∀ v, part v = none ↔ v ∈ R) ∧
      (∀ v i, part v = some i ↔ v ∉ R ∧ lab v = i) := by
    refine ⟨fun v => if v ∈ R then none else some (lab v), ?_, ?_⟩
    · intro v; by_cases h : v ∈ R <;> simp [h]
    · intro v i; by_cases h : v ∈ R <;> simp [h]
  obtain ⟨bip, hbip⟩ : ∃ bip : Fin 5 → Bool, ∀ i, bip i = true ↔
      ∃ v, v ∉ R ∧ lab v = i ∧ c (v, false) ≠ c (v, true) :=
    ⟨fun i => decide (∃ v, v ∉ R ∧ lab v = i ∧ c (v, false) ≠ c (v, true)), by simp⟩
  have F3 : ∀ p q : V × Bool, p.1 ∉ R → q.1 ∉ R → c p = mcell lt c p.1 → c q = c p →
      (cover H).Adj p q → Amat H part bip (sidef lt c) p.1 q.1 = 1 := by
    intro p q hpU hqU hcp hcq hadj
    have hm : mcell lt c q.1 = mcell lt c p.1 := mcell_eq htri hasy hst (s := q.2) (s' := p.2) hcq
    have hl : lab p.1 = lab q.1 := (hlab _ _ hpU hqU).mpr hm.symm
    unfold Amat
    rw [if_pos]
    refine ⟨((cover_adj_iff H p q).mp hadj).1, ?_, ?_, ?_⟩
    · rw [(hps _ _).mpr ⟨hpU, rfl⟩, (hps _ _).mpr ⟨hqU, hl.symm⟩]
    · rw [(hps _ _).mpr ⟨hpU, rfl⟩]; simp
    · intro i hi hbi
      obtain ⟨hpU', hli⟩ := (hps _ _).mp hi
      obtain ⟨w, hwU, hlw, hcw⟩ := (hbip i).mp hbi
      have hmw : mcell lt c w = mcell lt c p.1 := (hlab _ _ hwU hpU).mp (by rw [hlw, hli])
      have hbp : c (p.1, false) ≠ c (p.1, true) := (bip_iff htri hasy hst hmw).mp hcw
      have hbq : c (q.1, false) ≠ c (q.1, true) := (bip_iff htri hasy hst hm).mpr hbp
      have e1 : p.2 = sidef lt c p.1 := sidef_eq_of_bip hbp (by rw [← hcp])
      have e2 : q.2 = sidef lt c q.1 := sidef_eq_of_bip hbq (by rw [hm, ← hcp]; exact hcq)
      rw [← e1, ← e2]
      exact ((cover_adj_iff H p q).mp hadj).2
  have hdegA : ∀ v, v ∉ R → (idegS H c R (v, false) : ℝ) ≤ ∑ w, Amat H part bip (sidef lt c) v w := by
    intro v hvU
    set z : V × Bool := (v, sidef lt c v) with hz
    have hcz : c z = mcell lt c z.1 := c_sidef v
    set N := (univ.filter fun y : V × Bool => y.1 ∉ R ∧ (cover H).Adj z y ∧ c y = c z) with hN
    have hinj : Set.InjOn Prod.fst (N : Set (V × Bool)) := by
      intro y hy y' hy' h
      simp only [hN, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy hy'
      have := bool_eq_of_ne_of_ne (Ne.symm ((cover_adj_iff H z y).mp hy.2.1).2)
        (Ne.symm ((cover_adj_iff H z y').mp hy'.2.1).2)
      exact Prod.ext h this
    have hid : idegS H c R z = idegS H c R (v, false) := idegS_eq_false (H := H) hst R v _
    have hNA : (N.card : ℝ) ≤ ∑ w, Amat H part bip (sidef lt c) v w := by
      calc (N.card : ℝ) = ∑ y ∈ N, Amat H part bip (sidef lt c) v y.1 := by
            rw [Finset.card_eq_sum_ones]; push_cast
            apply sum_congr rfl
            intro y hy
            simp only [hN, mem_filter, mem_univ, true_and] at hy
            exact (F3 z y hvU hy.1 hcz hy.2.2 hy.2.1).symm
        _ = ∑ w ∈ N.image Prod.fst, Amat H part bip (sidef lt c) v w := by
            rw [sum_image hinj]
        _ ≤ ∑ w, Amat H part bip (sidef lt c) v w :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ => Amat_nonneg _ _ _ _ _)
    have : (N.card : ℝ) = idegS H c R (v, false) := by rw [← hid]; rfl
    linarith
  have hpU : ∀ v, part v ≠ none ↔ v ∉ R := fun v => by rw [ne_eq, hpn]
  refine ⟨part, bip, sidef lt c, hpn, ?_, ?_, ?_, ?_, ?_⟩
  ·
    by_contra hcon
    push Not at hcon
    have hall : R = univ := by
      ext v; simp only [mem_univ, iff_true]; exact (hpn v).mp (hcon v)
    rw [hall, card_univ] at hRn
    exact lt_irrefl _ hRn
  ·
    intro v hv
    have hvU := (hpU v).mp hv
    have h1 := hdegA v hvU
    have h2 := hideg v hvU false
    linarith
  ·
    have hA : ∑ v ∈ univ.filter (fun v => part v ≠ none), (Δ - ∑ w, Amat H part bip (sidef lt c) v w) ≤
        ∑ v ∈ univ.filter (fun v => v ∉ R), (Δ - (idegS H c R (v, false) : ℝ)) := by
      have e : univ.filter (fun v => part v ≠ none) = univ.filter (fun v => v ∉ R) := by
        ext v; simp [hpU]
      rw [e]
      apply sum_le_sum
      intro v hv
      have := hdegA v (mem_filter.mp hv).2
      linarith
    have hloc : ∀ v, (Δ - (idegS H c R (v, false) : ℝ)) = (Δ - H.degree v) +
        ((univ.filter fun u => u ∈ R ∧ H.Adj v u).card : ℝ) + sZ H c R v := by
      intro v
      have h1 := idegS_add_sZ (H := H) (c := c) R v
      have h2 : H.degree v = (univ.filter fun u => u ∉ R ∧ H.Adj v u).card +
          (univ.filter fun u => u ∈ R ∧ H.Adj v u).card := by
        rw [← card_union_of_disjoint]
        · rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext u
          simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_filter, mem_univ, true_and]; tauto
        · rw [disjoint_left]; intro u h h'
          exact (mem_filter.mp h).2.1 (mem_filter.mp h').2.1
      have h1' : (idegS H c R (v, false) : ℝ) + sZ H c R v =
          (univ.filter fun u => u ∉ R ∧ H.Adj v u).card := by exact_mod_cast h1
      have h2' : (H.degree v : ℝ) = (univ.filter fun u => u ∉ R ∧ H.Adj v u).card +
          (univ.filter fun u => u ∈ R ∧ H.Adj v u).card := by exact_mod_cast h2
      linarith
    set P := univ.filter (fun v : V => v ∉ R) with hP
    have hsumP : ∑ v ∈ P, (Δ - (idegS H c R (v, false) : ℝ)) = ∑ v ∈ P, (Δ - (H.degree v : ℝ)) +
        ∑ v ∈ P, ((univ.filter fun u => u ∈ R ∧ H.Adj v u).card : ℝ) + (Z2 H c R : ℝ) := by
      rw [sum_congr rfl (fun v _ => hloc v), sum_add_distrib, sum_add_distrib]
      unfold Z2; push_cast; rfl
    have hPR : ∑ v ∈ P, ((univ.filter fun u => u ∈ R ∧ H.Adj v u).card : ℝ) =
        ∑ u ∈ R, ((univ.filter fun v => v ∉ R ∧ H.Adj u v).card : ℝ) := by
      have : ∑ v ∈ P, (univ.filter fun u => u ∈ R ∧ H.Adj v u).card =
          ∑ u ∈ R, (univ.filter fun v => v ∉ R ∧ H.Adj u v).card := by
        have e1 : ∀ v, (univ.filter fun u => u ∈ R ∧ H.Adj v u).card = (R.filter (H.Adj v)).card := by
          intro v; congr 1; ext u; simp
        have e2 : ∀ u, (univ.filter fun v => v ∉ R ∧ H.Adj u v).card = (P.filter (H.Adj u)).card := by
          intro u; congr 1; ext v; simp [hP]
        simp only [e1, e2, card_filter]
        rw [sum_comm]
        apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
        simp [H.adj_comm]
      exact_mod_cast this
    have hRd : ∀ u, ((univ.filter fun v => v ∉ R ∧ H.Adj u v).card : ℝ) =
        H.degree u - (R.filter (H.Adj u)).card := by
      intro u
      have h2 : H.degree u = (univ.filter fun v => v ∉ R ∧ H.Adj u v).card + (R.filter (H.Adj u)).card := by
        rw [← card_union_of_disjoint]
        · rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext v
          simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_filter, mem_univ, true_and]; tauto
        · rw [disjoint_left]; intro v h h'
          exact (mem_filter.mp h).2.1 (mem_filter.mp h').1
      have : (H.degree u : ℝ) = (univ.filter fun v => v ∉ R ∧ H.Adj u v).card +
          (R.filter (H.Adj u)).card := by exact_mod_cast h2
      linarith
    have he2R : ∑ u ∈ R, ((R.filter (H.Adj u)).card : ℝ) = (e2 H R : ℝ) := by
      unfold e2; push_cast; rfl
    have hsplitall : ∑ v, (Δ - (H.degree v : ℝ)) = ∑ v ∈ P, (Δ - (H.degree v : ℝ)) +
        ∑ v ∈ R, (Δ - (H.degree v : ℝ)) := by
      rw [hP, ← sum_filter_add_sum_filter_not univ (fun v : V => v ∉ R)]
      congr 1
      apply sum_congr _ (fun _ _ => rfl)
      ext v; simp
    have hRsum : ∑ u ∈ R, ((univ.filter fun v => v ∉ R ∧ H.Adj u v).card : ℝ) =
        ∑ u ∈ R, (H.degree u : ℝ) - (e2 H R : ℝ) := by
      rw [sum_congr rfl (fun u _ => hRd u), sum_sub_distrib, he2R]
    have hRΔ : ∑ u ∈ R, (H.degree u : ℝ) ≤ R.card * Δ := by
      have := sum_le_sum (s := R) (fun u _ => hdegH u)
      rwa [sum_const, nsmul_eq_mul] at this
    have hRΔ' : 0 ≤ ∑ u ∈ R, (Δ - (H.degree u : ℝ)) := sum_nonneg fun u _ => by linarith [hdegH u]
    have hRe : (e2 H (R \ U0) : ℝ) ≤ e2 H R := by exact_mod_cast e2_mono (H := H) sdiff_subset
    have j1 := hI.j1
    have j2 := hI.j2
    have hRexp : ∑ v ∈ R, (Δ - (H.degree v : ℝ)) = R.card * Δ - ∑ v ∈ R, (H.degree v : ℝ) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    linarith
  ·
    intro i X hX h1 h2
    set Wi : Finset (V × Bool) :=
      univ.filter (fun p => part p.1 = some i ∧ (bip i = true → p.2 = sidef lt c p.1)) with hWi
    by_cases hi : ∃ u, part u = some i
    swap
    · exfalso
      push Not at hi
      have hX0 : X = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro p hp
        have := (mem_filter.mp (hX hp)).2.1
        exact hi p.1 this
      rw [hX0] at h1
      simp only [card_empty, Nat.cast_zero] at h1
      linarith
    obtain ⟨u, hu⟩ := hi
    obtain ⟨huU, hlu⟩ := (hps _ _).mp hu
    set i0 := mcell lt c u with hi0
    have hW : Wi = cellS c R i0 := by
      ext p
      rw [mem_cellS]
      simp only [hWi, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hp, hb⟩
        obtain ⟨hpU, hlp⟩ := (hps _ _).mp hp
        have hm : mcell lt c p.1 = i0 := (hlab _ _ hpU huU).mp (by rw [hlp, hlu])
        refine ⟨hpU, ?_⟩
        by_cases hB : bip i = true
        · have e := hb hB
          have : p = (p.1, sidef lt c p.1) := Prod.ext rfl e
          rw [this, c_sidef (lt := lt) (c := c), hm]
        · have hne : c (p.1, false) = c (p.1, true) := by
            by_contra hne
            exact hB ((hbip i).mpr ⟨p.1, hpU, hlp, hne⟩)
          rw [← hm, ← c_sidef (lt := lt) (c := c) p.1]
          have : p = (p.1, p.2) := rfl
          rw [this]
          cases p.2 <;> cases sidef lt c p.1 <;> simp [hne]
      · rintro ⟨hpU, hcp⟩
        have hm : mcell lt c p.1 = mcell lt c u :=
          mcell_eq htri hasy hst (s := p.2) (s' := sidef lt c u)
            (by rw [c_sidef (lt := lt) (c := c) u]; exact hcp)
        have hl : lab p.1 = i := by rw [(hlab _ _ hpU huU).mpr hm, hlu]
        refine ⟨(hps _ _).mpr ⟨hpU, hl⟩, fun hB => ?_⟩
        obtain ⟨w, hwU, hlw, hcw⟩ := (hbip i).mp hB
        have hmw : mcell lt c w = mcell lt c p.1 := (hlab _ _ hwU hpU).mp (by rw [hlw, hl])
        have hbp : c (p.1, false) ≠ c (p.1, true) := (bip_iff htri hasy hst hmw).mp hcw
        exact sidef_eq_of_bip hbp (by rw [hm]; exact hcp)
    rw [hW] at hX h2 ⊢
    exact hcut i0 X hX h1 h2
  ·
    intro L hL
    have hpart : ∀ v, v ∉ R → part v = some (lab v) := fun v hv => (hps v _).mpr ⟨hv, rfl⟩
    let f : I → Fin 5 := fun l =>
      if h : ∃ z : V × Bool, z.1 ∉ R ∧ c z = l then lab h.choose.1 else 0
    have hf : ∀ l ∈ L, ∃ z : V × Bool, z.1 ∉ R ∧ c z = l ∧ f l = lab z.1 := by
      intro l hl
      have h := hL l hl
      exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2, by simp only [f, dif_pos h]⟩
    have hmaps : ∀ l ∈ L, f l ∈ univ.filter (fun i : Fin 5 => ∃ v, part v = some i) := by
      intro l hl
      obtain ⟨z, hz, -, hfz⟩ := hf l hl
      exact mem_filter.mpr ⟨mem_univ _, z.1, by rw [hpart z.1 hz, hfz]⟩
    rw [card_eq_sum_card_fiberwise hmaps, wcount]
    apply sum_le_sum
    intro i hi
    obtain ⟨w, hw⟩ := (mem_filter.mp hi).2
    have hwR : w ∉ R := ((hps w i).mp hw).1
    have hwl : lab w = i := ((hps w i).mp hw).2
    have hsub : L.filter (fun l => f l = i) ⊆ {c (w, false), c (w, true)} := by
      intro l hl
      obtain ⟨hlL, hfl⟩ := mem_filter.mp hl
      obtain ⟨z, hz, hcz, hfz⟩ := hf l hlL
      have hm : mcell lt c z.1 = mcell lt c w := (hlab _ _ hz hwR).mp (by rw [← hfz, hfl, hwl])
      obtain ⟨s1, s2, hs⟩ := exists_lift htri hasy hst hm
      rw [← hcz]
      have hz' : z = (z.1, z.2) := rfl
      by_cases hs12 : z.2 = s1
      · rw [hz', hs12, hs]; cases s2 <;> simp
      · have hz2 : z.2 = !s1 := by
          revert hs12; cases z.2 <;> cases s1 <;> simp
        have hf2 := hst _ _ hs
        simp only [flipE_apply] at hf2
        rw [hz', hz2, hf2]; cases s2 <;> simp
    by_cases hb : bip i = true
    · rw [if_pos hb]
      exact (card_le_card hsub).trans (card_le_two)
    · rw [if_neg hb]
      have he : c (w, false) = c (w, true) := by
        by_contra hne; exact hb ((hbip i).mpr ⟨w, hwR, hwl, hne⟩)
      have : ({c (w, false), c (w, true)} : Finset I) = {c (w, false)} := by rw [he]; simp
      rw [this] at hsub
      exact (card_le_card hsub).trans (by simp)
end Export
end EPart
end OverfullExplicit.Partition
end
section
namespace OverfullExplicit.Partition
namespace EPart
open Finset SparsePartition
variable {V : Type*} [Fintype V] [DecidableEq V]
section Helpers
variable {H : SimpleGraph V} [DecidableRel H.Adj] {I : Type*} [DecidableEq I] {c : V × Bool → I}
theorem stab_const : Stab (fun _ : V × Bool => ()) := fun _ _ _ => rfl
theorem Z2_const (R : Finset V) : Z2 H (fun _ : V × Bool => ()) R = 0 := by
  unfold Z2 sZ
  apply sum_eq_zero
  intro w _
  rw [card_eq_zero, filter_eq_empty_iff]
  intro v _ h
  exact h.2.2 rfl
theorem exists_surv {R R' : Finset V} (S : Finset (V × Bool))
    (hS : ∀ z ∈ S, z.1 ∉ R) (hcard : 2 * ((R' \ R).card : ℝ) < S.card) : ∃ z ∈ S, z.1 ∉ R' := by
  by_contra hcon
  push Not at hcon
  have hsub : S ⊆ (R' \ R) ×ˢ (univ : Finset Bool) := by
    intro z hz
    rw [mem_product, mem_sdiff]
    exact ⟨⟨hcon z hz, hS z hz⟩, mem_univ _⟩
  have := card_le_card hsub
  rw [card_product, card_univ, Fintype.card_bool] at this
  have : (S.card : ℝ) ≤ ((R' \ R).card : ℝ) * 2 := by exact_mod_cast this
  linarith
theorem sZ_coarse {J : Type*} [DecidableEq J] {c' : V × Bool → J} (R : Finset V)
    (hco : ∀ x y : V × Bool, x.1 ∉ R → y.1 ∉ R → c' x = c' y → c x = c y) (w : V) (hw : w ∉ R) :
    sZ H c R w ≤ sZ H c' R w := by
  unfold sZ
  apply card_le_card
  intro v hv
  simp only [mem_filter, mem_univ, true_and] at hv ⊢
  exact ⟨hv.1, hv.2.1, fun h => hv.2.2 (hco _ _ hw hv.1 h)⟩
theorem prune_coarse {J : Type*} [DecidableEq J] {c' : V × Bool → J} (R : Finset V) (a : ℝ)
    (hco : ∀ x y : V × Bool, x.1 ∉ R → y.1 ∉ R → c' x = c' y → c x = c y) :
    prune H c R a ⊆ prune H c' R a := by
  intro w hw
  rw [prune_eq, mem_union] at hw ⊢
  rcases hw with h | h
  · exact Or.inl h
  · right
    obtain ⟨-, h1, h2⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨mem_univ _, h1, lt_of_lt_of_le h2 ?_⟩
    exact_mod_cast sZ_coarse (H := H) R hco w h1
theorem idegS_state (hst : Stab c) {U0 R : Finset V} (hUR : U0 ⊆ R) {a Δ θ : ℝ}
    (hsurv : ∀ w, w ∉ R → (sZ H c R w : ℝ) ≤ a)
    (hdU0 : ∀ w, w ∉ U0 → (1 - θ) * Δ ≤ (H.degree w : ℝ)) (z : V × Bool) (hz : z.1 ∉ R) :
    (1 - θ) * Δ - R.card - a ≤ (idegS H c R z : ℝ) := by
  have h1 := idegS_ge (H := H) hst R z.1 z.2
  have h2 := hsurv z.1 hz
  have h3 := hdU0 z.1 (fun h => hz (hUR h))
  have : (z.1, z.2) = z := rfl
  rw [this] at h1
  linarith
theorem card_cell_le_flip (R : Finset V) (i : I)
    (h : ∀ z ∈ cellS c R i, flipE V z ∉ cellS c R i) :
    ((cellS c R i).card : ℝ) ≤ Fintype.card V := by
  have hdisj : Disjoint (cellS c R i) ((cellS c R i).image (flipE V)) := by
    rw [disjoint_left]
    intro z hz hz'
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz'
    exact h y hy hz
  have h1 := card_le_univ ((cellS c R i) ∪ (cellS c R i).image (flipE V))
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ (flipE V).injective,
    Fintype.card_prod, Fintype.card_bool] at h1
  have : ((cellS c R i).card : ℝ) + (cellS c R i).card ≤ (Fintype.card V : ℝ) * 2 := by
    exact_mod_cast h1
  linarith
theorem card_cell_le_two (R : Finset V) {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {δ : ℝ} (hδ : 0 < δ) (hdeg : ∀ z : V × Bool, z.1 ∉ R → δ ≤ (idegS H c R z : ℝ))
    {zj zk : V × Bool} (hzj : zj ∈ cellS c R j) (hzk : zk ∈ cellS c R k) :
    ((cellS c R i).card : ℝ) ≤ 2 * Fintype.card V - 4 * δ := by
  have hd : ∀ l, ∀ z ∈ cellS c R l, δ ≤ (idegS H c R z : ℝ) :=
    fun l z hz => hdeg z (mem_cellS.mp hz).1
  have hj := two_delta_le_card (H := H) R j hδ (hd j) hzj
  have hk := two_delta_le_card (H := H) R k hδ (hd k) hzk
  have disj : ∀ l l' : I, l ≠ l' → Disjoint (cellS c R l) (cellS c R l') := by
    intro l l' hl
    rw [disjoint_left]
    intro z h h'
    exact hl ((mem_cellS.mp h).2.symm.trans (mem_cellS.mp h').2)
  have hu := card_le_univ (cellS c R i ∪ cellS c R j ∪ cellS c R k)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨disj i k hik, disj j k hjk⟩),
    card_union_of_disjoint (disj i j hij), Fintype.card_prod, Fintype.card_bool] at hu
  have : ((cellS c R i).card : ℝ) + (cellS c R j).card + (cellS c R k).card ≤
      (Fintype.card V : ℝ) * 2 := by exact_mod_cast hu
  linarith
theorem concave_quad {s lo hi δ T : ℝ} (hs1 : lo ≤ s) (hs2 : s ≤ hi)
    (hlo : T ≤ lo * δ - lo ^ 2 / 2) (hhi : T ≤ hi * δ - hi ^ 2 / 2) : T ≤ s * δ - s ^ 2 / 2 := by
  rcases eq_or_lt_of_le (hs1.trans hs2) with h | h
  · have : s = lo := le_antisymm (h ▸ hs2) hs1
    rw [this]; exact hlo
  · have key : (hi - lo) * (s * δ - s ^ 2 / 2) = (hi - s) * (lo * δ - lo ^ 2 / 2) +
        (s - lo) * (hi * δ - hi ^ 2 / 2) + (s - lo) * (hi - s) * (hi - lo) / 2 := by ring
    have t1 := mul_le_mul_of_nonneg_left hlo (by linarith : (0:ℝ) ≤ hi - s)
    have t2 := mul_le_mul_of_nonneg_left hhi (by linarith : (0:ℝ) ≤ s - lo)
    have t3 : 0 ≤ (s - lo) * (hi - s) * (hi - lo) / 2 := by
      have := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ s - lo) (by linarith : (0:ℝ) ≤ hi - s))
        (by linarith : (0:ℝ) ≤ hi - lo)
      linarith
    have : (hi - lo) * T ≤ (hi - lo) * (s * δ - s ^ 2 / 2) := by rw [key]; nlinarith
    exact le_of_mul_le_mul_left this (by linarith)
theorem balB_auto (R : Finset V) (i : I) {δ b Wm T : ℝ}
    (hdeg : ∀ z ∈ cellS c R i, δ ≤ (idegS H c R z : ℝ)) (hW : ((cellS c R i).card : ℝ) ≤ Wm)
    (hlo : T ≤ b * δ - b ^ 2 / 2) (hhi : T ≤ Wm / 2 * δ - (Wm / 2) ^ 2 / 2) :
    BalB H (cellS c R i) b T := by
  intro X hX h1 h2
  set W := cellS c R i
  have hsum : (X.card : ℝ) + (W \ X).card = W.card := by
    rw [card_sdiff_of_subset hX]
    have := card_le_card hX
    push_cast [this]; ring
  by_cases hle : (X.card : ℝ) ≤ (W \ X).card
  · have hc := auto_cut (H := H) R i hdeg X hX
    have hq := concave_quad (s := (X.card : ℝ)) h1 (by linarith) hlo hhi
    linarith
  · have hY : W \ X ⊆ W := sdiff_subset
    have hc := auto_cut (H := H) R i hdeg (W \ X) hY
    have e : W \ (W \ X) = X := Finset.sdiff_sdiff_eq_self hX
    rw [e, ← cutC_comm] at hc
    have hq := concave_quad (s := ((W \ X).card : ℝ)) h2 (by linarith) hlo hhi
    linarith
theorem cutC_sum {W X Y : Finset (V × Bool)} (hX : X ⊆ W) (hY : Y ⊆ W) :
    (cutC H X Y : ℝ) = ∑ p ∈ W, ∑ q ∈ W,
      if (cover H).Adj p q ∧ p ∈ X ∧ q ∈ Y then (1 : ℝ) else 0 := by
  unfold cutC
  have e : (X ×ˢ Y).filter (fun pq => (cover H).Adj pq.1 pq.2) =
      (W ×ˢ W).filter (fun pq => (cover H).Adj pq.1 pq.2 ∧ pq.1 ∈ X ∧ pq.2 ∈ Y) := by
    ext pq
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨hX h1, hY h2⟩, h3, h1, h2⟩
    · rintro ⟨-, h3, h1, h2⟩; exact ⟨⟨h1, h2⟩, h3⟩
  rw [e, card_filter, sum_product]
  push_cast
  rfl
theorem sum_flip {W : Finset (V × Bool)} (hW : ∀ z, flipE V z ∈ W ↔ z ∈ W) (f : V × Bool → ℝ) :
    ∑ p ∈ W, f (flipE V p) = ∑ p ∈ W, f p :=
  sum_nbij' (flipE V) (flipE V) (fun a ha => (hW a).mpr ha) (fun a ha => (hW a).mpr ha)
    (fun a _ => flipE_flipE a) (fun a _ => flipE_flipE a) (fun _ _ => rfl)
theorem cut_submod {W S : Finset (V × Bool)} (hW : ∀ z, flipE V z ∈ W ↔ z ∈ W) (hS : S ⊆ W) :
    (cutC H (S.filter fun z => flipE V z ∈ S) (W \ S.filter fun z => flipE V z ∈ S) : ℝ) +
      cutC H (W.filter fun z => z ∉ S ∧ flipE V z ∉ S) (W \ W.filter fun z => z ∉ S ∧ flipE V z ∉ S) ≤
      2 * cutC H S (W \ S) := by
  set A := S.filter fun z => flipE V z ∈ S with hA
  set B := W.filter fun z => z ∉ S ∧ flipE V z ∉ S with hB
  have hAW : A ⊆ W := (filter_subset _ _).trans hS
  have hBW : B ⊆ W := filter_subset _ _
  rw [cutC_comm (H := H) B]
  rw [cutC_sum hAW sdiff_subset, cutC_sum sdiff_subset hBW, cutC_sum hS sdiff_subset]
  have hflip : (∑ p ∈ W, ∑ q ∈ W, if (cover H).Adj p q ∧ p ∈ S ∧ q ∈ W \ S then (1 : ℝ) else 0) =
      ∑ p ∈ W, ∑ q ∈ W, if (cover H).Adj p q ∧ flipE V p ∈ S ∧ flipE V q ∈ W \ S then (1 : ℝ) else 0 := by
    rw [← sum_flip hW]
    apply sum_congr rfl; intro p _
    rw [← sum_flip hW]
    apply sum_congr rfl; intro q _
    simp only [(cover_flip_adj H p q).symm]
  rw [two_mul]
  nth_rewrite 2 [hflip]
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum; intro p hp
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum; intro q hq
  have hpW : flipE V p ∈ W := (hW p).mpr hp
  have hqW : flipE V q ∈ W := (hW q).mpr hq
  have mA : ∀ z, z ∈ A ↔ z ∈ S ∧ flipE V z ∈ S := fun z => by rw [hA, mem_filter]
  have mB : ∀ z, z ∈ W → (z ∈ B ↔ z ∉ S ∧ flipE V z ∉ S) := fun z hz => by
    rw [hB, mem_filter]; tauto
  have mWA : q ∈ W \ A ↔ ¬ (q ∈ S ∧ flipE V q ∈ S) := by rw [mem_sdiff, mA]; tauto
  have mWB : p ∈ W \ B ↔ ¬ (p ∉ S ∧ flipE V p ∉ S) := by rw [mem_sdiff, mB p hp]; tauto
  have mWS : q ∈ W \ S ↔ q ∉ S := by rw [mem_sdiff]; tauto
  have mWS' : flipE V q ∈ W \ S ↔ flipE V q ∉ S := by rw [mem_sdiff]; tauto
  simp only [mA, mWA, mWB, mB q hq, mWS, mWS']
  by_cases ha : (cover H).Adj p q <;> by_cases s1 : p ∈ S <;> by_cases s2 : flipE V p ∈ S <;>
    by_cases t1 : q ∈ S <;> by_cases t2 : flipE V q ∈ S <;>
    simp only [ha, s1, s2, t1, t2, true_and, and_true, false_and, and_false, not_true, not_false_eq_true,
      if_true, if_false, and_self, not_and, imp_false] <;> norm_num
end Helpers
section Out
variable (H : SimpleGraph V) [DecidableRel H.Adj]
structure OutE (part : V → Option (Fin 5)) (bip : Fin 5 → Bool) (side : V → Bool)
    (Δ θ σ ρ x0 τ m u : ℝ) : Prop where
  low : ∀ v, (H.degree v : ℝ) < (1 - θ) * Δ → part v = none
  hU : (({v | part v = none} : Set V).ncard : ℝ) ≤ (x0 + u) * Δ
  hne : ∃ v, part v ≠ none
  hdeg : ∀ v, part v ≠ none →
    Δ - ((θ + σ) * Δ + (({v | part v = none} : Set V).ncard : ℝ)) ≤ ∑ w, Amat H part bip side v w
  hdef : (∑ v ∈ univ.filter (fun v => part v ≠ none), (Δ - ∑ w, Amat H part bip side v w)) +
      ∑ v, (Δ - (H.degree v : ℝ)) ≤
    2 * ∑ v, (Δ - (H.degree v : ℝ)) + (1 - 2 * ρ) * (({v | part v = none} : Set V).ncard : ℝ) * Δ +
      (2 * ρ * x0 + 2 * m) * Δ ^ 2
  hcut : ∀ (i : Fin 5) (X : Finset (V × Bool)),
    X ⊆ univ.filter (fun p => part p.1 = some i ∧ (bip i = true → p.2 = side p.1)) →
    Δ / 4 ≤ X.card →
    Δ / 4 ≤ ((univ.filter (fun p => part p.1 = some i ∧ (bip i = true → p.2 = side p.1))) \ X).card →
    τ * Δ ^ 2 ≤ ((X ×ˢ ((univ.filter (fun p => part p.1 = some i ∧
      (bip i = true → p.2 = side p.1))) \ X)).filter
      (fun pq => H.Adj pq.1.1 pq.2.1 ∧ pq.1.2 ≠ pq.2.2)).card
  hdefS : (∑ v ∈ univ.filter (fun v => part v ≠ none), (Δ - ∑ w, Amat H part bip side v w)) +
      ∑ v, (Δ - (H.degree v : ℝ)) ≤
    2 * ∑ v ∈ univ.filter (fun v => part v ≠ none), (Δ - (H.degree v : ℝ)) +
      (1 - 2 * ρ) * (({v | part v = none} : Set V).ncard : ℝ) * Δ + (2 * ρ * x0 + 2 * m) * Δ ^ 2
variable {H} {I : Type*} [DecidableEq I] {c : V × Bool → I}
noncomputable def lowSet (H : SimpleGraph V) [DecidableRel H.Adj] (θ Δ : ℝ) : Finset V :=
  univ.filter fun v => (H.degree v : ℝ) < (1 - θ) * Δ
theorem not_lowSet {θ Δ : ℝ} {v : V} (hv : v ∉ lowSet H θ Δ) : (1 - θ) * Δ ≤ (H.degree v : ℝ) := by
  simp only [lowSet, mem_filter, mem_univ, true_and, not_lt] at hv; exact hv
theorem out_of_state (hst : Stab c) {R : Finset V} {Δ θ σ ρ x0 τ m u M2 Sg : ℝ}
    (hΔ : (H.maxDegree : ℝ) = Δ) (hΔ0 : 0 < Δ) (hρ : 0 ≤ ρ) (hσ0 : 0 ≤ σ) (hσρ : σ ≤ ρ)
    (hn : (Fintype.card V : ℝ) < 3 * Δ)
    (hU0 : ((lowSet H θ Δ).card : ℝ) ≤ x0 * Δ)
    (hI : InvA H (lowSet H θ Δ) (ρ * Δ) c R M2 Sg)
    (hsurv : ∀ w, w ∉ R → (sZ H c R w : ℝ) ≤ σ * Δ)
    (hY : ((R \ lowSet H θ Δ).card : ℝ) ≤ u * Δ) (hM : M2 ≤ 2 * m * Δ ^ 2)
    (hsmall : θ + ρ + x0 + u ≤ 1 / 2) (hu1 : x0 + u < 1)
    (hcut : ∀ i, BalB H (cellS c R i) (Δ / 4) (τ * Δ ^ 2))
    (L : Finset I) (hL : ∀ l ∈ L, ∃ z : V × Bool, z.1 ∉ R ∧ c z = l) :
    ∃ part bip side, OutE H part bip side Δ θ σ ρ x0 τ m u ∧ L.card ≤ wcount part bip := by
  set U0 := lowSet H θ Δ with hU0def
  have hR : (R.card : ℝ) ≤ (x0 + u) * Δ := by
    have h1 : R.card = (R \ U0).card + U0.card := by
      rw [card_sdiff_of_subset hI.sub]
      have := card_le_card hI.sub
      omega
    have : (R.card : ℝ) = (R \ U0).card + U0.card := by exact_mod_cast h1
    linarith
  have hne : Nonempty V := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    have : H.maxDegree = 0 := by simp [SimpleGraph.maxDegree]
    rw [this] at hΔ; simp at hΔ; linarith
  have hΔn : Δ < Fintype.card V := by
    rw [← hΔ]; exact_mod_cast H.maxDegree_lt_card_verts
  have hRn : (R.card : ℝ) < Fintype.card V := by nlinarith
  have hbig : (Fintype.card V : ℝ) / 6 < (1 - θ) * Δ - R.card - σ * Δ := by nlinarith
  obtain ⟨part, bip, side, h1, h2, h3, h4S, h5, h6⟩ := export_partS (H := H) hst (U0 := U0) (θ := θ)
    hI hsurv (fun w hw => not_lowSet hw) hΔ hbig hRn (by positivity) hcut
  have hdegH : ∀ v, (H.degree v : ℝ) ≤ Δ := by
    intro v; rw [← hΔ]; exact_mod_cast H.degree_le_maxDegree v
  have hfilt : univ.filter (fun v => part v ≠ none) = univ.filter (fun v => v ∉ R) := by
    ext v; simp [h1]
  have hsplit : ∑ v, (Δ - (H.degree v : ℝ)) =
      ∑ v ∈ univ.filter (fun v => v ∉ R), (Δ - (H.degree v : ℝ)) +
      ∑ v ∈ univ.filter (fun v => ¬ (v ∉ R)), (Δ - (H.degree v : ℝ)) :=
    (sum_filter_add_sum_filter_not univ (fun v : V => v ∉ R) _).symm
  have hR0 : 0 ≤ ∑ v ∈ univ.filter (fun v => ¬ (v ∉ R)), (Δ - (H.degree v : ℝ)) :=
    sum_nonneg fun v _ => by linarith [hdegH v]
  have h4 : (∑ v ∈ univ.filter (fun v => part v ≠ none), (Δ - ∑ w, Amat H part bip side v w)) +
      ∑ v, (Δ - (H.degree v : ℝ)) ≤
      2 * ∑ v, (Δ - (H.degree v : ℝ)) + R.card * Δ + M2 - 2 * (ρ * Δ) * (R \ U0).card := by
    linarith
  have hUn : (({v | part v = none} : Set V).ncard : ℝ) = R.card := by
    have : ({v | part v = none} : Set V) = ↑R := by ext v; simp [h1]
    rw [this, Set.ncard_coe_finset]
  refine ⟨part, bip, side, ⟨?_, ?_, h2, ?_, ?_, ?_, ?_⟩, h6 L hL⟩
  · intro v hv
    rw [h1]; apply hI.sub
    simp only [hU0def, lowSet, mem_filter, mem_univ, true_and]; exact hv
  · rw [hUn]; exact hR
  · intro v hv
    have := h3 v hv
    rw [hUn]; linarith
  · rw [hUn]
    have hRU : ((R \ U0).card : ℝ) = R.card - U0.card := by
      rw [card_sdiff_of_subset hI.sub]
      have := card_le_card hI.sub
      push_cast [this]; ring
    rw [hRU] at h4
    have hx := mul_le_mul_of_nonneg_left hU0 (by positivity : (0 : ℝ) ≤ 2 * ρ * Δ)
    nlinarith
  · intro i X hX hX1 hX2
    exact h5 i X hX hX1 hX2
  · rw [hUn, hfilt]
    have hRU : ((R \ U0).card : ℝ) = R.card - U0.card := by
      rw [card_sdiff_of_subset hI.sub]
      have := card_le_card hI.sub
      push_cast [this]; ring
    rw [hRU] at h4S
    rw [hfilt] at h4S
    have hx := mul_le_mul_of_nonneg_left hU0 (by positivity : (0 : ℝ) ≤ 2 * ρ * Δ)
    nlinarith
theorem out_of_state_k (L : Finset I) (hL : ∀ l ∈ L, ∃ z : V × Bool, z.1 ∉ R ∧ c z = l)
    {k : ℕ} (hk : k ≤ L.card) (hst : Stab c) {Δ θ σ ρ x0 τ m u M2 Sg : ℝ}
    (hΔ : (H.maxDegree : ℝ) = Δ) (hΔ0 : 0 < Δ) (hρ : 0 ≤ ρ) (hσ0 : 0 ≤ σ) (hσρ : σ ≤ ρ)
    (hn : (Fintype.card V : ℝ) < 3 * Δ)
    (hU0 : ((lowSet H θ Δ).card : ℝ) ≤ x0 * Δ)
    (hI : InvA H (lowSet H θ Δ) (ρ * Δ) c R M2 Sg)
    (hsurv : ∀ w, w ∉ R → (sZ H c R w : ℝ) ≤ σ * Δ)
    (hY : ((R \ lowSet H θ Δ).card : ℝ) ≤ u * Δ) (hM : M2 ≤ 2 * m * Δ ^ 2)
    (hsmall : θ + ρ + x0 + u ≤ 1 / 2) (hu1 : x0 + u < 1)
    (hcut : ∀ i, BalB H (cellS c R i) (Δ / 4) (τ * Δ ^ 2)) :
    ∃ part bip side, OutE H part bip side Δ θ σ ρ x0 τ m u ∧ k ≤ wcount part bip := by
  obtain ⟨p, b, s, h, hc⟩ := out_of_state hst hΔ hΔ0 hρ hσ0 hσρ hn hU0 hI hsurv hY hM hsmall hu1
    hcut L hL
  exact ⟨p, b, s, h, hk.trans hc⟩
end Out
section Main
variable {H : SimpleGraph V} [DecidableRel H.Adj] {I : Type*} [DecidableEq I] {c : V × Bool → I}
theorem card_R_le {U0 R : Finset V} (hUR : U0 ⊆ R) {x0 u Δ : ℝ} (hU0 : (U0.card : ℝ) ≤ x0 * Δ)
    (hY : ((R \ U0).card : ℝ) ≤ u * Δ) : (R.card : ℝ) ≤ (x0 + u) * Δ := by
  have h1 : R.card = (R \ U0).card + U0.card := by
    rw [card_sdiff_of_subset hUR]; have := card_le_card hUR; omega
  have : (R.card : ℝ) = (R \ U0).card + U0.card := by exact_mod_cast h1
  linarith
theorem card_sdiff_le_of {U0 R R' : Finset V} (h1 : U0 ⊆ R) : (R' \ R).card ≤ (R' \ U0).card :=
  card_le_card (sdiff_subset_sdiff (subset_refl _) h1)
theorem ideg_bound (hst : Stab c) {U0 R : Finset V} (hUR : U0 ⊆ R) {θ ρ x0 u Δ : ℝ}
    (hsurv : ∀ w, w ∉ R → (sZ H c R w : ℝ) ≤ ρ * Δ)
    (hdU0 : ∀ w, w ∉ U0 → (1 - θ) * Δ ≤ (H.degree w : ℝ))
    (hU0 : (U0.card : ℝ) ≤ x0 * Δ) (hY : ((R \ U0).card : ℝ) ≤ u * Δ) (z : V × Bool) (hz : z.1 ∉ R) :
    (1 - θ - ρ - x0 - u) * Δ ≤ (idegS H c R z : ℝ) := by
  have h1 := idegS_state (H := H) hst hUR hsurv hdU0 z hz
  have h2 := card_R_le hUR hU0 hY
  nlinarith
theorem two_others {J : Type*} {a b d : J} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (j : J) :
    ∃ k l, (k = a ∨ k = b ∨ k = d) ∧ (l = a ∨ l = b ∨ l = d) ∧ k ≠ l ∧ j ≠ k ∧ j ≠ l := by
  by_cases hja : j = a
  · subst hja; exact ⟨b, d, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hbd, hab, had⟩
  · by_cases hjb : j = b
    · subst hjb; exact ⟨a, d, Or.inl rfl, Or.inr (Or.inr rfl), had, Ne.symm hab, hbd⟩
    · exact ⟨a, b, Or.inl rfl, Or.inr (Or.inl rfl), hab, hja, hjb⟩
structure EConOne (θ ρ x0 τ1 τP u2 uP u3 : ℝ) : Prop where
  θ0 : 0 ≤ θ
  ρ0 : 0 < ρ
  x00 : 0 ≤ x0
  τ10 : 0 < τ1
  u20 : 0 ≤ u2
  uP0 : 0 ≤ uP
  u2le : u2 ≤ u3
  uPle : uP ≤ u3
  q2 : τ1 < ρ ^ 2
  qP : 2 * τ1 < ρ ^ 2
  r2 : τ1 / 2 < ρ * u2 - u2 ^ 2 / 2
  rP : τ1 < ρ * uP - uP ^ 2 / 2
  small : θ + ρ + x0 + u3 ≤ 1 / 2
  shore : 8 * u3 < 1
  dP : 3 / 4 ≤ 1 - θ - ρ - x0 - uP
  cP1 : τP ≤ 1 / 4 * (1 - θ - ρ - x0 - uP) - (1 / 4) ^ 2 / 2
  cP2 : τP ≤ 3 / 2 * (1 - θ - ρ - x0 - uP) - (3 / 2) ^ 2 / 2
theorem balB_auto_units (R : Finset V) (i : I) {Δ δ w T : ℝ} (hΔ : 0 < Δ)
    (hdeg : ∀ z ∈ cellS c R i, δ * Δ ≤ (idegS H c R z : ℝ)) (hW : ((cellS c R i).card : ℝ) ≤ w * Δ)
    (hlo : T ≤ 1 / 4 * δ - (1 / 4) ^ 2 / 2) (hhi : T ≤ w / 2 * δ - (w / 2) ^ 2 / 2) :
    BalB H (cellS c R i) (Δ / 4) (T * Δ ^ 2) := by
  apply balB_auto (H := H) R i hdeg hW
  · have := mul_le_mul_of_nonneg_right hlo (by positivity : (0:ℝ) ≤ Δ ^ 2)
    nlinarith
  · have := mul_le_mul_of_nonneg_right hhi (by positivity : (0:ℝ) ≤ Δ ^ 2)
    nlinarith
set_option maxHeartbeats 1000000 in
theorem stage_one {θ ρ x0 τ1 τP u2 uP u3 : ℝ} (hc : EConOne θ ρ x0 τ1 τP u2 uP u3)
    (hΔ0 : 0 < H.maxDegree) (hn : (Fintype.card V : ℝ) < 3 * H.maxDegree)
    (hU0 : ((lowSet H θ H.maxDegree).card : ℝ) ≤ x0 * H.maxDegree) :
    (∃ part bip side, OutE H part bip side H.maxDegree θ 0 ρ x0 τ1 0 0) ∨
    (∃ part bip side, OutE H part bip side H.maxDegree θ ρ ρ x0 τP τ1 uP ∧ 2 ≤ wcount part bip) ∨
    ∃ (c1 : V × Bool → Unit × Bool × Bool) (R1 : Finset V) (M2 Sg : ℝ) (zA zB : V × Bool),
      Stab c1 ∧ InvA H (lowSet H θ H.maxDegree) (ρ * H.maxDegree) c1 R1 M2 Sg ∧
      (∀ w, w ∉ R1 → (sZ H c1 R1 w : ℝ) ≤ ρ * H.maxDegree) ∧
      ((R1 \ lowSet H θ H.maxDegree).card : ℝ) ≤ u2 * H.maxDegree ∧
      M2 ≤ 2 * (τ1 / 2) * (H.maxDegree : ℝ) ^ 2 ∧
      zA.1 ∉ R1 ∧ zB.1 ∉ R1 ∧ c1 zA ≠ c1 zB ∧ (∀ z, c1 z = c1 zA ∨ c1 z = c1 zB) ∧
      (∀ z, c1 (flipE V z) = c1 z) := by
  classical
  set Δ : ℝ := (H.maxDegree : ℝ) with hΔdef
  have hΔ : (H.maxDegree : ℝ) = Δ := rfl
  have hΔp : 0 < Δ := by rw [hΔdef]; exact_mod_cast hΔ0
  set U0 := lowSet H θ Δ with hU0def
  have hdU0 : ∀ w, w ∉ U0 → (1 - θ) * Δ ≤ (H.degree w : ℝ) := fun w hw => not_lowSet hw
  have hρ := hc.ρ0
  set a := ρ * Δ with ha
  have ha0 : 0 ≤ a := by positivity
  let c0 : V × Bool → Unit := fun _ => ()
  have hst0 : Stab c0 := stab_const
  have hI0 : InvA H U0 a c0 U0 0 0 := by
    refine ⟨subset_refl _, by simp, ?_, ?_⟩
    · rw [Z2_const]; simp
    · rw [Z2_const]; simp
  have hsurv0 : ∀ w, w ∉ U0 → (sZ H c0 U0 w : ℝ) ≤ a := by
    intro w _
    have : sZ H c0 U0 w = 0 := by
      unfold sZ; rw [card_eq_zero, filter_eq_empty_iff]; intro v _ h; exact h.2.2 rfl
    rw [this]; simpa using ha0
  set W0 := cellS c0 U0 () with hW0
  have hW0m : ∀ z, z ∈ W0 ↔ z.1 ∉ U0 := fun z => by rw [hW0, mem_cellS]; simp
  have hW0f : ∀ z, flipE V z ∈ W0 ↔ z ∈ W0 := fun z => by rw [hW0m, hW0m]; simp
  have hsm := hc.small
  have hx0 := hc.x00
  have hθ := hc.θ0
  have hu2 := hc.u20
  have huP := hc.uP0
  have hu3 : 0 ≤ u3 := hu2.trans hc.u2le
  have hu1 : x0 + u3 < 1 := by linarith
  by_cases hB0 : BalB H W0 (Δ / 4) (τ1 * Δ ^ 2)
  ·
    left
    have hsurv00 : ∀ w, w ∉ U0 → (sZ H c0 U0 w : ℝ) ≤ 0 * Δ := by
      intro w _
      have : sZ H c0 U0 w = 0 := by
        unfold sZ; rw [card_eq_zero, filter_eq_empty_iff]; intro v _ h; exact h.2.2 rfl
      rw [this]; simp
    refine (fun h => by obtain ⟨p, b, s, h, -⟩ := h; exact ⟨p, b, s, h⟩)
      (out_of_state_k (c := c0) (σ := 0) (m := 0) (τ := τ1) (k := 0) ∅ (fun l hl => absurd hl (Finset.notMem_empty l))
        (Nat.zero_le _) hst0 hΔ hΔp hρ.le le_rfl hρ.le hn hU0 hI0 hsurv00 (u := 0)
      (by rw [hU0def, Finset.sdiff_self]; simp) (by simp) (by linarith) (by linarith) ?_)
    intro i
    have : i = () := rfl
    rw [this]; exact hB0
  right
  obtain ⟨S, hS, hS1, hS2, hS3⟩ : ∃ S ⊆ W0, Δ / 4 ≤ (S.card : ℝ) ∧ Δ / 4 ≤ ((W0 \ S).card : ℝ) ∧
      (cutC H S (W0 \ S) : ℝ) < τ1 * Δ ^ 2 := by
    unfold BalB at hB0; push Not at hB0; exact hB0
  set cP := refineS c0 S with hcP
  have hstP : Stab cP := stab_refineS hst0 S
  have nP := (new_refineS_le (H := H) hst0 U0 () S hS).1
  have hIP' := hI0.refine (K := ((newSet H c0 cP U0).card : ℝ)) (Z2_le_new (H := H) (c := c0) cP U0)
  set RP := prune H cP U0 a with hRP
  have hIP := hIP'.prune hstP
  have hsurvP : ∀ w, w ∉ RP → (sZ H cP RP w : ℝ) ≤ a := fun w hw => sZ_prune_le U0 a w hw
  have hMP : 0 + ((newSet H c0 cP U0).card : ℝ) ≤ 2 * τ1 * Δ ^ 2 := by linarith
  have hYP : ((RP \ U0).card : ℝ) ≤ uP * Δ := by
    obtain ⟨r1, r2⟩ := hIP.root_ineq
    exact root_le_abs (M := (0 + ((newSet H c0 cP U0).card : ℝ)) / 2) hΔp hρ hc.τ10 hc.qP hc.rP
      (by linarith [hMP])
      (by linarith [r1, show ρ * Δ * ((RP \ U0).card : ℝ) = a * ((RP \ U0).card : ℝ) from rfl])
      (by linarith [r2, show ρ * Δ * ((RP \ U0).card : ℝ) = a * ((RP \ U0).card : ℝ) from rfl])
  have hY3P : ((RP \ U0).card : ℝ) ≤ u3 * Δ := hYP.trans (by nlinarith [hc.uPle])
  have hsh : 2 * ((RP \ U0).card : ℝ) < Δ / 4 := by nlinarith [hc.shore]
  obtain ⟨x, hxS, hxR⟩ := exists_surv (R := U0) (R' := RP) S
    (fun z hz => (hW0m z).mp (hS hz)) (by linarith)
  obtain ⟨y, hyS, hyR⟩ := exists_surv (R := U0) (R' := RP) (W0 \ S)
    (fun z hz => (hW0m z).mp (mem_sdiff.mp hz).1) (by linarith)
  set A := S.filter fun z => flipE V z ∈ S with hA
  set B := W0.filter fun z => z ∉ S ∧ flipE V z ∉ S with hB
  by_cases hAB : (∃ z ∈ A, z.1 ∉ RP) ∧ (∃ z ∈ B, z.1 ∉ RP)
  ·
    obtain ⟨⟨zA, hzA, hzAR⟩, ⟨zB, hzB, hzBR⟩⟩ := hAB
    have hsub := cut_submod (H := H) hW0f hS
    have hAW : A ⊆ W0 := (filter_subset _ _).trans hS
    have hBW : B ⊆ W0 := filter_subset _ _
    have mA : ∀ z, z ∈ A ↔ z ∈ S ∧ flipE V z ∈ S := fun z => by rw [hA, mem_filter]
    have mB : ∀ z, z ∈ B ↔ z ∈ W0 ∧ z ∉ S ∧ flipE V z ∉ S := fun z => by rw [hB, mem_filter]
    have hAinv : ∀ z, flipE V z ∈ A ↔ z ∈ A := by
      intro z; rw [mA, mA, flipE_flipE]; tauto
    have hBinv : ∀ z, flipE V z ∈ B ↔ z ∈ B := by
      intro z; rw [mB, mB, flipE_flipE, hW0f]; tauto
    have hzAS : zA ∈ S := ((mA zA).mp hzA).1
    have hzBS : zB ∉ S := ((mB zB).mp hzB).2.1
    obtain ⟨A', hA'W, hA'inv, hA'cut, hsep, hdet⟩ : ∃ A' : Finset (V × Bool), A' ⊆ W0 ∧
        (∀ z, flipE V z ∈ A' ↔ z ∈ A') ∧ (cutC H A' (W0 \ A') : ℝ) ≤ cutC H S (W0 \ S) ∧
        ((zA ∈ A' ∧ zB ∉ A') ∨ (zA ∉ A' ∧ zB ∈ A')) ∧
        (∀ p q : V × Bool, p ∈ W0 → q ∈ W0 → (p ∈ S ↔ q ∈ S) → (flipE V p ∈ S ↔ flipE V q ∈ S) →
          (p ∈ A' ↔ q ∈ A')) := by
      by_cases hcmp : cutC H A (W0 \ A) ≤ cutC H B (W0 \ B)
      · refine ⟨A, hAW, hAinv, ?_, Or.inl ⟨hzA, fun h => hzBS ((mA zB).mp h).1⟩, ?_⟩
        · have : (cutC H A (W0 \ A) : ℝ) ≤ cutC H B (W0 \ B) := by exact_mod_cast hcmp
          linarith
        · intro p q _ _ h1 h2; rw [mA, mA, h1, h2]
      · refine ⟨B, hBW, hBinv, ?_, Or.inr ⟨fun h => ((mB zA).mp h).2.1 hzAS, hzB⟩, ?_⟩
        · have : (cutC H B (W0 \ B) : ℝ) ≤ cutC H A (W0 \ A) := by
            push Not at hcmp; exact_mod_cast hcmp.le
          linarith
        · intro p q hp hq h1 h2; rw [mB, mB, h1, h2]; tauto
    set c1 := refineS c0 A' with hc1
    have hst1 : Stab c1 := stab_refineS hst0 A'
    have n1 := (new_refineS_le (H := H) hst0 U0 () A' hA'W).2 hA'inv
    have hI1' := hI0.refine (K := ((newSet H c0 c1 U0).card : ℝ)) (Z2_le_new (H := H) (c := c0) c1 U0)
    set R1 := prune H c1 U0 a with hR1
    have hI1 := hI1'.prune hst1
    have hsurv1 : ∀ w, w ∉ R1 → (sZ H c1 R1 w : ℝ) ≤ a := fun w hw => sZ_prune_le U0 a w hw
    have hM1 : 0 + ((newSet H c0 c1 U0).card : ℝ) ≤ 2 * (τ1 / 2) * Δ ^ 2 := by linarith
    have hY1 : ((R1 \ U0).card : ℝ) ≤ u2 * Δ := by
      obtain ⟨r1, r2⟩ := hI1.root_ineq
      exact root_le_abs (M := (0 + ((newSet H c0 c1 U0).card : ℝ)) / 2) hΔp hρ (by linarith [hc.τ10])
        (by linarith [hc.q2]) hc.r2 (by linarith [hM1])
        (by linarith [r1, show ρ * Δ * ((R1 \ U0).card : ℝ) = a * ((R1 \ U0).card : ℝ) from rfl])
        (by linarith [r2, show ρ * Δ * ((R1 \ U0).card : ℝ) = a * ((R1 \ U0).card : ℝ) from rfl])
    have hco : ∀ p q : V × Bool, p.1 ∉ U0 → q.1 ∉ U0 → cP p = cP q → c1 p = c1 q := by
      intro p q hp hq h
      have hpW := (hW0m p).mpr hp
      have hqW := (hW0m q).mpr hq
      simp only [hcP, refineS, Prod.mk.injEq, decide_eq_decide] at h
      obtain ⟨-, h1, h2⟩ := h
      have e1 := hdet p q hpW hqW h1 h2
      show ((), decide (p ∈ A'), decide (flipE V p ∈ A')) = ((), decide (q ∈ A'), decide (flipE V q ∈ A'))
      simp only [hA'inv, Prod.mk.injEq, decide_eq_decide, true_and]
      exact ⟨e1, e1⟩
    have hR1P : R1 ⊆ RP := prune_coarse (H := H) U0 a hco
    have hzAR1 : zA.1 ∉ R1 := fun h => hzAR (hR1P h)
    have hzBR1 : zB.1 ∉ R1 := fun h => hzBR (hR1P h)
    have hlab1 : c1 zA ≠ c1 zB := by
      intro h
      have h' : ((), decide (zA ∈ A'), decide (flipE V zA ∈ A')) =
          ((), decide (zB ∈ A'), decide (flipE V zB ∈ A')) := h
      simp only [Prod.mk.injEq, decide_eq_decide] at h'
      rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 (h'.2.1.mp h1)
      · exact h1 (h'.2.1.mpr h2)
    have hkey : ∀ z, c1 z = ((), decide (z ∈ A'), decide (z ∈ A')) := by
      intro z
      show ((), decide (z ∈ A'), decide (flipE V z ∈ A')) = _
      simp only [hA'inv]
    have htwo : ∀ z : V × Bool, c1 z = c1 zA ∨ c1 z = c1 zB := by
      intro z
      rw [hkey, hkey, hkey]
      rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> by_cases hz : z ∈ A' <;> simp [hz, h1, h2]
    have hflip : ∀ z, c1 (flipE V z) = c1 z := by
      intro z; rw [hkey, hkey]; simp only [hA'inv]
    exact Or.inr ⟨c1, R1, _, _, zA, zB, hst1, hI1, hsurv1, hY1, hM1, hzAR1, hzBR1, hlab1, htwo, hflip⟩
  ·
    left
    have lab : ∀ z, cP z = ((), decide (z ∈ S), decide (flipE V z ∈ S)) := fun z => rfl
    obtain ⟨xC, hxCR, hxCS, hxCf⟩ : ∃ z : V × Bool, z.1 ∉ RP ∧ z ∈ S ∧ flipE V z ∉ S := by
      rcases not_and_or.mp hAB with hnA | hnB
      · refine ⟨x, hxR, hxS, fun h => hnA ⟨x, mem_filter.mpr ⟨hxS, h⟩, hxR⟩⟩
      · have hyS' := mem_sdiff.mp hyS
        have hfy : flipE V y ∈ S := by
          by_contra h; exact hnB ⟨y, mem_filter.mpr ⟨hyS'.1, hyS'.2, h⟩, hyR⟩
        refine ⟨flipE V y, by simpa using hyR, hfy, ?_⟩
        rw [flipE_flipE]; exact hyS'.2
    set lC : Unit × Bool × Bool := ((), true, false) with hlC
    set lD : Unit × Bool × Bool := ((), false, true) with hlD
    have hxCl : cP xC = lC := by rw [lab, decide_eq_true hxCS, decide_eq_false hxCf]
    have hfxCl : cP (flipE V xC) = lD := by
      rw [lab, flipE_flipE, decide_eq_false hxCf, decide_eq_true hxCS]
    have hxCc : xC ∈ cellS cP RP lC := mem_cellS.mpr ⟨hxCR, hxCl⟩
    have hfxCc : flipE V xC ∈ cellS cP RP lD := mem_cellS.mpr ⟨by simpa using hxCR, hfxCl⟩
    have hdegP : ∀ z : V × Bool, z.1 ∉ RP → (1 - θ - ρ - x0 - uP) * Δ ≤ (idegS H cP RP z : ℝ) :=
      ideg_bound hstP hIP.sub hsurvP hdU0 hU0 hYP
    have hdP := hc.dP
    have hδP : 0 < (1 - θ - ρ - x0 - uP) * Δ := by nlinarith
    have hCD : lC ≠ lD := by simp [hlC, hlD]
    refine out_of_state_k (c := cP) {lC, lD} (by
      intro l hl
      simp only [mem_insert, mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact ⟨xC, hxCR, hxCl⟩
      · exact ⟨flipE V xC, by simpa using hxCR, hfxCl⟩) (by rw [card_pair hCD]) hstP hΔ hΔp hρ.le hρ.le le_rfl hn hU0 hIP hsurvP hYP hMP
      (by linarith [hc.uPle]) (by linarith [hc.uPle]) ?_
    intro j
    apply balB_auto_units (H := H) RP j (δ := 1 - θ - ρ - x0 - uP) (w := 3) hΔp
      (fun z hz => hdegP z (mem_cellS.mp hz).1) ?_ hc.cP1 (by have := hc.cP2; norm_num at this ⊢; linarith)
    by_cases hjC : j = lC
    · rw [hjC]
      have := card_cell_le_flip (c := cP) RP lC (by
        intro z hz hz'
        have h1 := (mem_cellS.mp hz).2
        have h2 := (mem_cellS.mp hz').2
        rw [lab, hlC] at h1
        rw [lab, flipE_flipE, hlC] at h2
        simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2
        exact h1.2.2 h2.2.1)
      linarith
    · by_cases hjD : j = lD
      · rw [hjD]
        have := card_cell_le_flip (c := cP) RP lD (by
          intro z hz hz'
          have h1 := (mem_cellS.mp hz).2
          have h2 := (mem_cellS.mp hz').2
          rw [lab, hlD] at h1
          rw [lab, flipE_flipE, hlD] at h2
          simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2
          exact h1.2.1 h2.2.2)
        linarith
      · have := card_cell_le_two (H := H) (c := cP) RP hjC hjD hCD hδP hdegP hxCc hfxCc
        nlinarith
end Main
end EPart
end OverfullExplicit.Partition
end
section
namespace OverfullExplicit.Partition
namespace EPart
open Finset
noncomputable def θk (k : ℕ) : ℝ := 1 / (8 * (k : ℝ))
noncomputable def x0k (k : ℕ) : ℝ := 13 / (5 * (k : ℝ))
theorem lowSet_card_le {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {k : ℕ} (hk : 0 < k) (hn : (Fintype.card V : ℝ) < 3 * H.maxDegree)
    (hX : (((Finset.univ.filter fun v => (H.degree v : ℝ) < (1 - 1 / (8 * (k : ℝ))) * H.maxDegree).card : ℕ) : ℝ) ≤
      13 / (15 * (k : ℝ)) * Fintype.card V) :
    ((lowSet H (θk k) H.maxDegree).card : ℝ) ≤ x0k k * H.maxDegree := by
  have e : lowSet H (θk k) H.maxDegree =
      Finset.univ.filter fun v => (H.degree v : ℝ) < (1 - 1 / (8 * (k : ℝ))) * H.maxDegree := rfl
  rw [e]
  refine hX.trans ?_
  unfold x0k
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have : 13 / (15 * (k : ℝ)) * Fintype.card V ≤ 13 / (15 * (k : ℝ)) * (3 * H.maxDegree) :=
    mul_le_mul_of_nonneg_left hn.le (by positivity)
  have e2 : 13 / (15 * (k : ℝ)) * (3 * H.maxDegree) = 13 / (5 * (k : ℝ)) * H.maxDegree := by
    field_simp; ring
  linarith
end EPart
end OverfullExplicit.Partition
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
variable {J part}
end Home
section Main
variable {W : Type} [Fintype W] {J : SimpleGraph W} [DecidableRel J.Adj]
  {part : W → Option (Fin 4)}
end Main
end
end OverfullExplicit.Leaves.RepairA
end
section
namespace OverfullExplicit.AsmWrap.Assembly
open SimpleGraph
open OverfullExplicit.Leaves.B1.B1 (Cov)
open OverfullExplicit.Partition.EPart (OutE lowSet θk x0k lowSet_card_le)
open Classical in
def ShoreCutD {V : Type} [Fintype V] (H : SimpleGraph V) (bip : Bool) (side : V → Bool) (Δ τ : ℝ) :
    Prop :=
  ∀ X ⊆ OverfullExplicit.Palette.Cut.CovW bip side, Δ / 4 ≤ X.card →
    Δ / 4 ≤ (OverfullExplicit.Palette.Cut.CovW bip side \ X).card →
    τ * Δ ^ 2 ≤ OverfullExplicit.Palette.Cut.eC H X (OverfullExplicit.Palette.Cut.CovW bip side \ X)
def PalTolE (N : ℕ) (δ τ γ : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (Δ : ℕ)
    (P : V → Finset (Fin Δ)) (bip : Bool) (side : V → Bool),
    2 ^ N ≤ Δ → (Fintype.card V : ℝ) < 3 * Δ →
    (bip → ∀ u v, H.Adj u v → side u ≠ side v) →
    ShoreCutD H bip side Δ τ →
    (∀ v, (P v).card = H.degree v ∧ (Δ : ℝ) ≤ (P v).card + δ * Δ) →
    (∀ c, if bip then {v | side v ∧ c ∈ P v}.ncard = {v | side v = false ∧ c ∈ P v}.ncard ∧
        ({v | side v ∧ c ∉ P v}.ncard : ℝ) ≤ γ * Δ ∧
        ({v | side v = false ∧ c ∉ P v}.ncard : ℝ) ≤ γ * Δ
      else Even {v | c ∈ P v}.ncard ∧ ({v | c ∉ P v}.ncard : ℝ) ≤ γ * Δ) →
    ∃ f : V → V → Fin Δ, (∀ u v, H.Adj u v → f u v = f v u) ∧
      (∀ u v w, H.Adj u v → H.Adj u w → f u v = f u w → v = w) ∧
      ∀ v c, c ∈ P v ↔ ∃ w, H.Adj v w ∧ f v w = c
def PalTolEs (N : ℕ) (δ τ γ s : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (Δ : ℕ)
    (P : V → Finset (Fin Δ)) (bip : Bool) (side : V → Bool),
    2 ^ N ≤ Δ → (Fintype.card V : ℝ) < 3 * Δ →
    (bip → ∀ u v, H.Adj u v → side u ≠ side v) →
    ShoreCutD H bip side Δ τ →
    ((OverfullExplicit.Palette.Cut.CovW bip side).card : ℝ) ≤ s * Δ →
    (∀ v, (P v).card = H.degree v ∧ (Δ : ℝ) ≤ (P v).card + δ * Δ) →
    (∀ c, if bip then {v | side v ∧ c ∈ P v}.ncard = {v | side v = false ∧ c ∈ P v}.ncard ∧
        ({v | side v ∧ c ∉ P v}.ncard : ℝ) ≤ γ * Δ ∧
        ({v | side v = false ∧ c ∉ P v}.ncard : ℝ) ≤ γ * Δ
      else Even {v | c ∈ P v}.ncard ∧ ({v | c ∉ P v}.ncard : ℝ) ≤ γ * Δ) →
    ∃ f : V → V → Fin Δ, (∀ u v, H.Adj u v → f u v = f v u) ∧
      (∀ u v w, H.Adj u v → H.Adj u w → f u v = f u w → v = w) ∧
      ∀ v c, c ∈ P v ↔ ∃ w, H.Adj v w ∧ f v w = c
structure PalOKE {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (N : ℕ) (δ τ γ : ℝ) : Prop where
  hcut : ∀ (i : Fin 5) (X : Finset (W × Bool)), X ⊆ CovP gp.part gp.bip gp.side i →
    (H.maxDegree : ℝ) / 4 ≤ X.card →
    (H.maxDegree : ℝ) / 4 ≤ (CovP gp.part gp.bip gp.side i \ X).card →
    τ * (H.maxDegree : ℝ) ^ 2 ≤
      ((X ×ˢ (CovP gp.part gp.bip gp.side i \ X)).filter
        (fun pq => H.Adj pq.1.1 pq.2.1 ∧ pq.1.2 ≠ pq.2.2)).card
  hvδ : gp.hv ≤ δ * H.maxDegree
  hbig : 2 ^ N ≤ H.maxDegree
  hpal : gp.hE / H.maxDegree + 14 ≤ γ * H.maxDegree
def PaletteReadyU {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (g : (W ⊕ Leaf H H.maxDegree) → (W ⊕ Leaf H H.maxDegree) → Fin H.maxDegree) :
    Prop :=
  PCol (Jp gp) g ∧
  (∀ c, (({v : W | gp.part v ≠ none ∧ Cov (Jp gp) g c (Sum.inl v)} : Set W).ncard : ℝ) ≤
    gp.hE / H.maxDegree + 14) ∧
  (∀ c i, gp.bip i = false →
    Even ({v : W | gp.part v = some i ∧ ¬ Cov (Jp gp) g c (Sum.inl v)} : Set W).ncard) ∧
  (∀ c i, gp.bip i = true →
    ({v : W | gp.part v = some i ∧ gp.side v = true ∧ ¬ Cov (Jp gp) g c (Sum.inl v)} : Set W).ncard =
    ({v : W | gp.part v = some i ∧ gp.side v = false ∧ ¬ Cov (Jp gp) g c (Sum.inl v)} : Set W).ncard)
open Classical in
lemma shoreCut_partE {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) {N : ℕ} {δ τ γ : ℝ} (pk : PalOKE gp N δ τ γ) (i : Fin 5) :
    ShoreCutD ((Cg gp).induce (PS gp i)) (gp.bip i) (fun v => gp.side v.1) H.maxDegree τ := by
  intro X hX h1 h2
  set C := OverfullExplicit.Palette.Cut.CovW (gp.bip i) (fun v : PS gp i => gp.side v.1) with hC
  let φ : PS gp i × Bool ↪ W × Bool := ⟨fun p => (p.1.1, p.2), fun p q h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) h.2⟩
  have hmemC : ∀ p : PS gp i × Bool, p ∈ C ↔ (gp.bip i = true → p.2 = gp.side p.1.1) := by
    intro p
    simp [hC, OverfullExplicit.Palette.Cut.CovW]
  have hCmap : C.map φ = CovP gp.part gp.bip gp.side i := by
    ext q
    simp only [Finset.mem_map, CovP, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1.2, (hmemC p).1 hp⟩
    · rintro ⟨hq1, hq2⟩
      exact ⟨(⟨q.1, hq1⟩, q.2), (hmemC _).2 hq2, rfl⟩
  have hsub : X.map φ ⊆ CovP gp.part gp.bip gp.side i := by
    rw [← hCmap]; exact Finset.map_subset_map.2 hX
  have hdiff : CovP gp.part gp.bip gp.side i \ X.map φ = (C \ X).map φ := by
    rw [← hCmap, Finset.map_sdiff]
  have key := pk.hcut i (X.map φ) hsub (by rw [Finset.card_map]; exact h1)
    (by rw [hdiff, Finset.card_map]; exact le_of_le_of_eq h2 (congrArg (fun s => ((Finset.card s : ℕ) : ℝ)) sdiff_inst_eq))
  refine key.trans (le_of_eq ?_)
  rw [hdiff]
  unfold OverfullExplicit.Palette.Cut.eC
  norm_cast
  symm
  refine Finset.card_bij (fun pq _ => (φ pq.1, φ pq.2)) ?_ ?_ ?_
  · intro pq hpq
    simp only [Finset.mem_filter, Finset.mem_product] at hpq ⊢
    obtain ⟨⟨hp, hq⟩, hadj⟩ := hpq
    refine ⟨⟨Finset.mem_map_of_mem _ hp,
      Finset.mem_map_of_mem _ (sdiff_inst_eq ▸ hq)⟩, ?_, hadj.2⟩
    exact ((Cg_adj_iff gp _ _).1 hadj.1).1
  · intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (φ.injective h.1) (φ.injective h.2)
  · rintro ⟨a, b⟩ hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map] at hq
    obtain ⟨⟨⟨x, hx, hxa⟩, ⟨y, hy, hyb⟩⟩, hadj, hne⟩ := hq
    subst hxa hyb
    refine ⟨(x, y), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hx, sdiff_inst_eq ▸ hy⟩, ?_, hne⟩
    have hxC := (hmemC x).1 (hX hx)
    have hyC := (hmemC y).1 (Finset.mem_sdiff.1 hy).1
    show (Cg gp).Adj x.1.1 y.1.1
    rw [Cg_adj_iff]
    refine ⟨hadj, by rw [x.1.2, y.1.2], by rw [x.1.2]; simp, ?_⟩
    intro j hj hb
    have hji : j = i := Option.some.inj (hj.symm.trans x.1.2)
    subst hji
    rw [← hxC hb, ← hyC hb]
    exact hne
open Classical in
lemma covW_card_PS {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (i : Fin 5) :
    (OverfullExplicit.Palette.Cut.CovW (gp.bip i) (fun v : PS gp i => gp.side v.1)).card =
      (CovP gp.part gp.bip gp.side i).card := by
  set C := OverfullExplicit.Palette.Cut.CovW (gp.bip i) (fun v : PS gp i => gp.side v.1) with hC
  let φ : PS gp i × Bool ↪ W × Bool := ⟨fun p => (p.1.1, p.2), fun p q h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) h.2⟩
  have hmemC : ∀ p : PS gp i × Bool, p ∈ C ↔ (gp.bip i = true → p.2 = gp.side p.1.1) := by
    intro p
    simp [hC, OverfullExplicit.Palette.Cut.CovW]
  have hCmap : C.map φ = CovP gp.part gp.bip gp.side i := by
    ext q
    simp only [Finset.mem_map, CovP, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1.2, (hmemC p).1 hp⟩
    · rintro ⟨hq1, hq2⟩
      exact ⟨(⟨q.1, hq1⟩, q.2), (hmemC _).2 hq2, rfl⟩
  rw [← hCmap, Finset.card_map]
theorem part_colouringEs {N : ℕ} {δ τ γ s : ℝ} (hPal : PalTolEs N δ τ γ s)
    {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (pk : PalOKE gp N δ τ γ)
    (hcovs : ∀ i, ((CovP gp.part gp.bip gp.side i).card : ℝ) ≤ s * H.maxDegree)
    (g : (W ⊕ Leaf H H.maxDegree) → (W ⊕ Leaf H H.maxDegree) → Fin H.maxDegree)
    (hg : PaletteReadyU gp g) (i : Fin 5) :
    ∃ f : PS gp i → PS gp i → Fin H.maxDegree, PCol ((Cg gp).induce (PS gp i)) f ∧
      ∀ (v : PS gp i) c, c ∈ Pal gp g v.1 ↔ ∃ w, ((Cg gp).induce (PS gp i)).Adj v w ∧ f v w = c := by
  classical
  by_cases hne : ∃ v0, gp.part v0 = some i
  swap
  · refine ⟨fun v => (hne ⟨v.1, v.2⟩).elim, ⟨fun v => (hne ⟨v.1, v.2⟩).elim, fun v => (hne ⟨v.1, v.2⟩).elim⟩,
      fun v => (hne ⟨v.1, v.2⟩).elim⟩
  have key := hPal (PS gp i) ((Cg gp).induce (PS gp i))
    H.maxDegree (fun v => Pal gp g v.1) (gp.bip i) (fun v => gp.side v.1)
  have hm3r : (Fintype.card W : ℝ) < 3 * H.maxDegree := by exact_mod_cast gp.hm3
  have hcardV : (Fintype.card (PS gp i) : ℝ) < 3 * H.maxDegree := by
    have : Fintype.card (PS gp i) ≤ Fintype.card W := Fintype.card_subtype_le _
    have : (Fintype.card (PS gp i) : ℝ) ≤ Fintype.card W := by exact_mod_cast this
    linarith
  have hvδ := pk.hvδ
  obtain ⟨f, hf1, hf2, hf3⟩ := key pk.hbig hcardV
    (fun hb u v huv => ((Cg_adj_iff gp _ _).1 huv).2.2.2 i u.2 hb)
    (shoreCut_partE gp pk i)
    (by rw [covW_card_PS gp i]; exact hcovs i)
    (by
      intro v
      refine ⟨?_, ?_⟩
      · rw [card_Pal gp g hg.1 v.1, Ci_degree gp i v]
      · have := Cg_deg_ge gp v.1 (by rw [v.2]; simp)
        have e : (Pal gp g v.1).card = (Cg gp).degree v.1 := card_Pal gp g hg.1 v.1
        rw [e]
        linarith)
    (by
      intro c
      have hcov : (({v : PS gp i | c ∉ Pal gp g v.1} : Set (PS gp i)).ncard : ℝ) ≤
          γ * H.maxDegree := by
        have e := ncard_sub gp i (fun w => c ∉ Pal gp g w)
        have e2 : ({w : W | gp.part w = some i ∧ c ∉ Pal gp g w} : Set W).ncard ≤
            ({w : W | gp.part w ≠ none ∧ Cov (Jp gp) g c (Sum.inl w)} : Set W).ncard := by
          apply Set.ncard_le_ncard _ (Set.toFinite _)
          intro w hw
          have := hw.2
          rw [mem_Pal, not_not] at this
          exact ⟨by rw [hw.1]; simp, this⟩
        have h3 := hg.2.1 c
        have h4 : (({v : PS gp i | c ∉ Pal gp g v.1} : Set (PS gp i)).ncard : ℝ) ≤
            (({w : W | gp.part w ≠ none ∧ Cov (Jp gp) g c (Sum.inl w)} : Set W).ncard : ℝ) := by
          exact_mod_cast e.le.trans e2
        have := pk.hpal
        linarith
      show if gp.bip i = true then _ else _
      by_cases hb : gp.bip i = true
      · rw [if_pos hb]
        refine ⟨?_, ?_, ?_⟩
        · have e1 := ncard_sub gp i (fun w => gp.side w = true ∧ c ∈ Pal gp g w)
          have e2 := ncard_sub gp i (fun w => gp.side w = false ∧ c ∈ Pal gp g w)
          have := hg.2.2.2 c i hb
          simp only [mem_Pal] at e1 e2 ⊢
          rw [e1, e2]; exact this
        · refine le_trans ?_ hcov
          have hsub : {v : PS gp i | gp.side v.1 = true ∧ c ∉ Pal gp g v.1} ⊆
              {v : PS gp i | c ∉ Pal gp g v.1} := fun v hv => hv.2
          exact_mod_cast Set.ncard_le_ncard hsub (Set.toFinite _)
        · refine le_trans ?_ hcov
          have hsub : {v : PS gp i | gp.side v.1 = false ∧ c ∉ Pal gp g v.1} ⊆
              {v : PS gp i | c ∉ Pal gp g v.1} := fun v hv => hv.2
          exact_mod_cast Set.ncard_le_ncard hsub (Set.toFinite _)
      · rw [if_neg hb]
        have hb' : gp.bip i = false := by simpa using hb
        refine ⟨?_, hcov⟩
        have e := ncard_sub gp i (fun w => c ∈ Pal gp g w)
        have := hg.2.2.1 c i hb'
        simp only [mem_Pal] at e ⊢
        rw [e]; exact this)
  exact ⟨f, ⟨hf1, hf2⟩, hf3⟩
theorem glue_stepEs {N : ℕ} {δ τ γ s : ℝ} (hPal : PalTolEs N δ τ γ s)
    {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (gp : GoodPart H) (pk : PalOKE gp N δ τ γ)
    (hcovs : ∀ i, ((CovP gp.part gp.bip gp.side i).card : ℝ) ≤ s * H.maxDegree)
    (g : (W ⊕ Leaf H H.maxDegree) → (W ⊕ Leaf H H.maxDegree) → Fin H.maxDegree)
    (hg : PaletteReadyU gp g) : Colourable H H.maxDegree := by
  classical
  have hΔ : 0 < H.maxDegree := gp.hΔ0
  choose fam hfam using part_colouringEs hPal gp pk hcovs g hg
  let fC : W → W → Fin H.maxDegree := fun x y =>
    if h : ∃ i, gp.part x = some i ∧ gp.part y = some i then
      fam h.choose ⟨x, h.choose_spec.1⟩ ⟨y, h.choose_spec.2⟩ else ⟨0, hΔ⟩
  have fC_eq : ∀ i x y (hx : gp.part x = some i) (hy : gp.part y = some i),
      fC x y = fam i ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro i x y hx hy
    have h : ∃ i, gp.part x = some i ∧ gp.part y = some i := ⟨i, hx, hy⟩
    show (if h : ∃ i, gp.part x = some i ∧ gp.part y = some i then
      fam h.choose ⟨x, h.choose_spec.1⟩ ⟨y, h.choose_spec.2⟩ else ⟨0, hΔ⟩) = _
    rw [dif_pos h]
    apply fam_irrel
    have h1 : gp.part x = some h.choose := h.choose_spec.1
    exact (Option.some.inj (hx.symm.trans h1)).symm
  have hpart : ∀ x y, (Cg gp).Adj x y → ∃ i, gp.part x = some i ∧ gp.part y = some i := by
    intro x y hxy
    obtain ⟨-, h2, h3, -⟩ := hxy
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 h3
    exact ⟨i, hi, by rw [← h2]; exact hi⟩
  have hfC : PCol (Cg gp) fC := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      obtain ⟨i, hx, hy⟩ := hpart x y hxy
      rw [fC_eq i x y hx hy, fC_eq i y x hy hx]
      exact (hfam i).1.1 ⟨x, hx⟩ ⟨y, hy⟩ hxy
    · intro x y y' hxy hxy'
      obtain ⟨i, hx, hy⟩ := hpart x y hxy
      obtain ⟨i', hx', hy'⟩ := hpart x y' hxy'
      have : i' = i := by rw [hx] at hx'; exact (Option.some.inj hx').symm
      subst this
      intro e
      rw [fC_eq i' x y hx hy, fC_eq i' x y' hx hy'] at e
      have := (hfam i').1.2 ⟨x, hx⟩ ⟨y, hy⟩ ⟨y', hy'⟩ hxy hxy' e
      exact congrArg Subtype.val this
  have hP : ∀ v c, c ∈ Pal gp g v ↔ ∃ w, (Cg gp).Adj v w ∧ fC v w = c := by
    intro v c
    rcases hv : gp.part v with _ | i
    · constructor
      · intro hc
        exfalso
        have h1 := card_Pal gp g hg.1 v
        have h2 : (Cg gp).degree v = 0 := by
          rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw
          rw [mem_neighborFinset] at hw
          exact (hw.2.2.1) hv
        have : 0 < (Pal gp g v).card := Finset.card_pos.2 ⟨c, hc⟩
        omega
      · rintro ⟨w, hw, -⟩
        exact absurd hv hw.2.2.1
    · rw [(hfam i).2 ⟨v, hv⟩ c]
      constructor
      · rintro ⟨w, hw, e⟩
        refine ⟨w.1, hw, ?_⟩
        rw [fC_eq i v w.1 hv w.2]; exact e
      · rintro ⟨w, hw, e⟩
        obtain ⟨i', hx', hy'⟩ := hpart v w hw
        have : i' = i := by rw [hv] at hx'; exact (Option.some.inj hx').symm
        subst this
        refine ⟨⟨w, hy'⟩, hw, ?_⟩
        rw [← fC_eq i' v w hv hy']; exact e
  have hfJ : PCol (H \ Cg gp) (fun x y => g (Sum.inl x) (Sum.inl y)) := by
    refine ⟨fun v w h => hg.1.1 _ _ ((Jp_adj_inl gp v w).2 h), ?_⟩
    intro v w w' h h' e
    exact Sum.inl_injective (hg.1.2 _ _ _ ((Jp_adj_inl gp v w).2 h) ((Jp_adj_inl gp v w').2 h') e)
  have hJP : ∀ v w, (H \ Cg gp).Adj v w → g (Sum.inl v) (Sum.inl w) ∉ Pal gp g v := by
    intro v w h hc
    rw [mem_Pal] at hc
    exact hc ⟨Sum.inl w, (Jp_adj_inl gp v w).2 h, rfl⟩
  exact glue_E8 H (Cg gp) (Cg_le gp) hΔ (Pal gp g) fC _ hfC hP hfJ hJP
structure RepOKR {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (uR lR eR : ℝ) (Δ₁ : ℕ) : Prop where
  hΔbig : Δ₁ ≤ H.maxDegree
  hlΔ : 1 ≤ lR * (H.maxDegree : ℝ)
  hvl : gp.hv ≤ lR * (H.maxDegree : ℝ)
  huU : gp.hu ≤ uR * (H.maxDegree : ℝ)
  hEe : gp.hE + gp.hu * H.maxDegree ≤ 2 * (eR * (H.maxDegree : ℝ) ^ 2)
section RepR
variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
  {gp : GoodPart H} {lab : Fin 5 → Fin 4}
open Classical in
theorem repair_applyR {uR lR eR : ℝ} {Δ₁ : ℕ}
    (hR : OverfullExplicit.Leaves.RepairA.RepairRect uR lR eR Δ₁) (hr : RepOKR gp uR lR eR Δ₁)
    (hl : LabOK gp lab) (hm : Fintype.card W < 3 * H.maxDegree)
    (hmin : ∀ e ∈ H.edgeSet, Colourable (H.deleteEdges {e}) H.maxDegree)
    (hfeas : ∀ X : Finset W, Odd X.card →
      ((X ×ˢ X).filter (fun p => H.Adj p.1 p.2)).card ≤ H.maxDegree * (X.card - 1)) :
    ∃ f, PCol (J0 gp) f ∧ ∀ c, GoodCol gp lab f c := by
  have hΔ0 : 0 < H.maxDegree := gp.hΔ0
  have key := hR H.maxDegree hr.hΔbig (W ⊕ Leaf H H.maxDegree) (J0 gp) (pl gp lab) (pp gp lab)
  refine key (J0_label_adj hl) (fun u hu => J0_pl_none_degree u hu) ?_ ?_ ?_
    (fun i => J0_parity hl i) ?_ ?_ ?_
  · have e : ({u : W ⊕ Leaf H H.maxDegree | pl gp lab u = none} : Set _) =
        Sum.inl '' ({v : W | gp.part v = none} : Set W) := by
      ext u
      rcases u with a | l
      · simp [pl]
      · simp [pl]
    rw [e, Set.ncard_image_of_injective _ Sum.inl_injective]
    have h1 : ((({v : W | gp.part v = none} : Set W).ncard : ℕ) : ℝ) ≤ gp.hu := gp.hU
    have h2 := hr.huU
    linarith
  · intro v hv
    have h2 := hr.hvl
    have h3 := hr.hlΔ
    rcases v with a | l
    · have := J0_degree_nonU gp a (fun h => hv ((pl_inl_none a).2 h))
      linarith
    · have : (J0 gp).degree (Sum.inr l) = 1 := bdry_degree_inr H H.maxDegree _ l
      rw [this]; simpa using h3
  · have hs := (J0 gp).sum_degrees_eq_twice_card_edges
    have h1 : (∑ p : W ⊕ Leaf H H.maxDegree, (((J0 gp).degree p : ℕ) : ℝ)) ≤
        ∑ p : W ⊕ Leaf H H.maxDegree, (((Jp gp).degree p : ℕ) : ℝ) :=
      Finset.sum_le_sum (fun p _ => by exact_mod_cast degree_mono_of_le (J0_le_Jp gp) p)
    have h2 := sum_deg_Jp_le gp
    have hs' : (∑ p : W ⊕ Leaf H H.maxDegree, (((J0 gp).degree p : ℕ) : ℝ)) =
        2 * (((J0 gp).edgeFinset.card : ℕ) : ℝ) := by exact_mod_cast hs
    have h3 := hr.hEe
    linarith
  · obtain ⟨f, hf, hbad⟩ := J0_E7 hl hm hΔ0 hmin
    exact ⟨f, hf, hbad⟩
  · intro S I hc d hodd
    exact repair_cut_odd hl hfeas S I hc hodd
  · intro S I hc d heven v
    exact repair_cut_even hl hfeas S I hc heven v
end RepR
theorem boundary_stepE {uR lR eR : ℝ} {Δ₁ : ℕ}
    (hR : OverfullExplicit.Leaves.RepairA.RepairRect uR lR eR Δ₁) (hB : BalanceThm)
    {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (hm : Fintype.card W < 3 * H.maxDegree)
    (hmin : ∀ e ∈ H.edgeSet, Colourable (H.deleteEdges {e}) H.maxDegree)
    (hfeas : ∀ X : Finset W, Odd X.card →
      ((X ×ˢ X).filter (fun p => H.Adj p.1 p.2)).card ≤ H.maxDegree * (X.card - 1))
    (gp : GoodPart H) (hr : RepOKR gp uR lR eR Δ₁) : ∃ g, PaletteReadyU gp g := by
  classical
  obtain ⟨lab, hl⟩ := exists_lab gp hm
  obtain ⟨f₁, hf₁, hgood⟩ := repair_applyR hR hr hl hm hmin hfeas
  obtain ⟨g₁, hg₁, -, -, hparG⟩ := OverfullExplicit.Leaves.Repair.RepairD.greedy _ (J0 gp) (Jp gp) f₁
    rfl (J0_le_Jp gp) hf₁ (fun u v h h' => by
      simpa only [OverfullExplicit.Leaves.Repair.RepairD.deg_eq_ncard] using greedy_deg hm u v h h')
  have hpar : ∀ c j, ({v | pl gp lab v = some j ∧ Cov (Jp gp) g₁ c v} : Set (W ⊕ Leaf H H.maxDegree)).ncard % 2 =
      pp gp lab j % 2 := by
    intro c j
    have h1 : ({v | pl gp lab v = some j ∧ Cov (Jp gp) g₁ c v} : Set _).ncard % 2 =
        ({v | pl gp lab v = some j ∧ Cov (J0 gp) f₁ c v} : Set _).ncard % 2 :=
      hparG (fun v => pl gp lab v = some j) (fun u v h h' => by rw [new_edge_pl hl h h']) c
    have h2 := (hgood c).2 j
    omega
  obtain ⟨g₂, hg₂, hpar₂, hsg, hbal⟩ := balance_apply hB hl hg₁ hpar
  refine ⟨g₂, hg₂, PR_cnt_U gp hg₂ hbal, ?_, ?_⟩
  · intro c i hi
    by_cases hne : ∃ v0, gp.part v0 = some i
    · obtain ⟨v0, hv0⟩ := hne
      exact PR_ord hl hi hv0 c (hpar₂ c (lab i))
    · have : ({v : W | gp.part v = some i ∧ ¬ Cov (Jp gp) g₂ c (Sum.inl v)} : Set W) = ∅ := by
        ext v; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h, -⟩; exact hne ⟨v, h⟩
      rw [this]; simp
  · intro c i hi
    by_cases hne : ∃ v0, gp.part v0 = some i
    · obtain ⟨v0, hv0⟩ := hne
      have hj : signedF gp lab (lab i) = true := by
        unfold signedF; rw [decide_eq_true_iff]; exact ⟨i, rfl, hi, v0, hv0⟩
      exact PR_bip hl hi hv0 c (hsg (lab i) hj c)
    · have e1 : ({v : W | gp.part v = some i ∧ gp.side v = true ∧ ¬ Cov (Jp gp) g₂ c (Sum.inl v)} : Set W) = ∅ := by
        ext v; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h, -⟩; exact hne ⟨v, h⟩
      have e2 : ({v : W | gp.part v = some i ∧ gp.side v = false ∧ ¬ Cov (Jp gp) g₂ c (Sum.inl v)} : Set W) = ∅ := by
        ext v; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h, -⟩; exact hne ⟨v, h⟩
      rw [e1, e2]
noncomputable def cE (F ρ x0 m u : ℝ) : ℝ := 2 * F + (1 - 2 * ρ) * (x0 + u) + (2 * ρ * x0 + 2 * m)
structure BrOK (F θ σ ρ x0 m u uR lR eR δ γ ΔP : ℝ) : Prop where
  hv0 : 0 ≤ θ + σ + x0 + u
  hv4 : 4 * (θ + σ + x0 + u) ≤ 1
  hρ : 2 * ρ ≤ 1
  hu0 : 0 ≤ x0 + u
  hm0 : 0 ≤ 2 * ρ * x0 + 2 * m
  huR : x0 + u ≤ uR
  hlR : θ + σ + x0 + u ≤ lR
  heR : cE F ρ x0 m u + (x0 + u) ≤ 2 * eR
  hδ : θ + σ + x0 + u ≤ δ
  hΔP : 0 < ΔP
  hγ : cE F ρ x0 m u + 14 / ΔP ≤ γ
def brτ (τ1 τ2 τP τ3 : ℝ) : Fin 4 → ℝ := ![τ1, τ2, τP, τ3]
section CellSize
variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
open Classical in
lemma Cg_deg_le_cell (gp : GoodPart H) (i : Fin 5) (v : W) (hv : gp.part v = some i) :
    (Cg gp).degree v ≤ (Finset.univ.filter fun w => gp.part w = some i ∧ w ≠ v ∧
      (gp.bip i = true → gp.side w ≠ gp.side v)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_le_card
  intro w hw
  rw [SimpleGraph.mem_neighborFinset] at hw
  obtain ⟨h1, h2, h3, h4⟩ := hw
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨by rw [← h2, hv], fun h => H.loopless.irrefl _ (h ▸ h1), fun hb => (h4 i hv hb).symm⟩
open Classical in
lemma cell_def_le (gp : GoodPart H) (i : Fin 5) :
    ∑ v ∈ Finset.univ.filter (fun v => gp.part v = some i),
      ((H.maxDegree : ℝ) - (Cg gp).degree v) ≤ gp.hE := by
  have hdef := gp.hdef
  have hnn : ∀ v, 0 ≤ (H.maxDegree : ℝ) - (Cg gp).degree v := by
    intro v
    have := degree_split H (Cg gp) (Cg_le gp) v
    have := H.degree_le_maxDegree v
    have : (Cg gp).degree v ≤ H.maxDegree := by omega
    have : ((Cg gp).degree v : ℝ) ≤ H.maxDegree := by exact_mod_cast this
    linarith
  have h1 : ∑ v ∈ Finset.univ.filter (fun v => gp.part v = some i),
      ((H.maxDegree : ℝ) - (Cg gp).degree v) ≤
      ∑ v ∈ Finset.univ.filter (fun v => gp.part v ≠ none),
      ((H.maxDegree : ℝ) - ∑ w, AM H gp.part gp.bip gp.side v w) := by
    simp_rw [AM_sum_eq]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun v _ _ => hnn v)
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rw [hv]; simp
  have h2 : 0 ≤ ∑ v, ((H.maxDegree : ℝ) - H.degree v) := by
    refine Finset.sum_nonneg (fun v _ => ?_)
    have : (H.degree v : ℝ) ≤ H.maxDegree := by exact_mod_cast H.degree_le_maxDegree v
    linarith
  linarith
lemma side_ge_real {Δ x y c δ : ℝ} (hΔ : 0 < Δ) (hδ : δ < 1) (hx : (1 - δ) * Δ ≤ x)
    (h : x * (Δ - y) ≤ c * Δ ^ 2) (hc : 0 ≤ c) : (1 - c / (1 - δ)) * Δ ≤ y := by
  have h1δ : 0 < 1 - δ := by linarith
  by_cases hy : Δ ≤ y
  · have : 0 ≤ c / (1 - δ) := div_nonneg hc h1δ.le
    nlinarith
  · push Not at hy
    have h2 : (1 - δ) * Δ * (Δ - y) ≤ c * Δ ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_right hx (by linarith)) h
    have h3 : (Δ - y) ≤ c / (1 - δ) * Δ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h1δ]; nlinarith
    nlinarith
open Classical in
lemma cell_card_ge (gp : GoodPart H) {c δ : ℝ} (hc : 0 ≤ c) (hδ : δ < 1)
    (hE : gp.hE ≤ c * (H.maxDegree : ℝ) ^ 2) (hvδ : gp.hv ≤ δ * H.maxDegree)
    (i : Fin 5) (v0 : W) (hv0 : gp.part v0 = some i) :
    (if gp.bip i = true then (2 : ℝ) else 1) * ((1 - c / (1 - δ)) * H.maxDegree) ≤
      ((Finset.univ.filter fun v => gp.part v = some i).card : ℝ) := by
  have hΔ : (0 : ℝ) < H.maxDegree := by exact_mod_cast gp.hΔ0
  set Δ : ℝ := (H.maxDegree : ℝ) with hΔdef
  set C := Finset.univ.filter fun v => gp.part v = some i with hC
  have hdefC := cell_def_le gp i
  have hdegge : ∀ v ∈ C, (1 - δ) * Δ ≤ (Cg gp).degree v := by
    intro v hv
    have hv' : gp.part v = some i := (Finset.mem_filter.mp hv).2
    have := Cg_deg_ge gp v (by rw [hv']; simp)
    linarith
  by_cases hb : gp.bip i = true
  ·
    set t := gp.side v0 with ht
    set S := C.filter fun v => gp.side v = t with hS
    set T := C.filter fun v => gp.side v ≠ t with hT
    have hle : ∀ v ∈ S, ((Cg gp).degree v : ℝ) ≤ T.card := by
      intro v hv
      have hv' := Finset.mem_filter.mp hv
      have hvi : gp.part v = some i := (Finset.mem_filter.mp hv'.1).2
      have h1 := Cg_deg_le_cell gp i v hvi
      have hsub : (Finset.univ.filter fun w => gp.part w = some i ∧ w ≠ v ∧
          (gp.bip i = true → gp.side w ≠ gp.side v)) ⊆ T := by
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hT, hC] at hw ⊢
        exact ⟨hw.1, by rw [← hv'.2]; exact hw.2.2 hb⟩
      exact_mod_cast h1.trans (Finset.card_le_card hsub)
    have hle' : ∀ v ∈ T, ((Cg gp).degree v : ℝ) ≤ S.card := by
      intro v hv
      have hv' := Finset.mem_filter.mp hv
      have hvi : gp.part v = some i := (Finset.mem_filter.mp hv'.1).2
      have h1 := Cg_deg_le_cell gp i v hvi
      have hsub : (Finset.univ.filter fun w => gp.part w = some i ∧ w ≠ v ∧
          (gp.bip i = true → gp.side w ≠ gp.side v)) ⊆ S := by
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hS, hC] at hw ⊢
        refine ⟨hw.1, ?_⟩
        have := hw.2.2 hb
        cases h1 : gp.side w <;> cases h2 : gp.side v <;> cases h3 : t <;> simp_all
      exact_mod_cast h1.trans (Finset.card_le_card hsub)
    have hv0S : v0 ∈ S := by simp [hS, hC, hv0, ht]
    have hT0 : (1 - δ) * Δ ≤ T.card := (hdegge v0 (Finset.mem_filter.mp hv0S).1).trans (hle v0 hv0S)
    have hTne : T.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne] at hT0
      simp at hT0
      have : (0 : ℝ) < (1 - δ) * Δ := mul_pos (by linarith) hΔ
      linarith
    obtain ⟨w0, hw0⟩ := hTne
    have hSge : (1 - δ) * Δ ≤ S.card := (hdegge w0 (Finset.mem_filter.mp hw0).1).trans (hle' w0 hw0)
    have hsumS : (S.card : ℝ) * (Δ - T.card) ≤ c * Δ ^ 2 := by
      have h1 : ∑ v ∈ S, (Δ - ((Cg gp).degree v : ℝ)) ≤ gp.hE := by
        refine le_trans ?_ hdefC
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun v _ _ => ?_)
        have := degree_split H (Cg gp) (Cg_le gp) v
        have := H.degree_le_maxDegree v
        have : (Cg gp).degree v ≤ H.maxDegree := by omega
        have : ((Cg gp).degree v : ℝ) ≤ H.maxDegree := by exact_mod_cast this
        linarith
      have h2 : (S.card : ℝ) * (Δ - T.card) ≤ ∑ v ∈ S, (Δ - ((Cg gp).degree v : ℝ)) := by
        rw [← nsmul_eq_mul]
        exact Finset.card_nsmul_le_sum _ _ _ (fun v hv => by linarith [hle v hv])
      linarith
    have hTge := side_ge_real hΔ hδ hSge hsumS hc
    have hsumT : (T.card : ℝ) * (Δ - S.card) ≤ c * Δ ^ 2 := by
      have h1 : ∑ v ∈ T, (Δ - ((Cg gp).degree v : ℝ)) ≤ gp.hE := by
        refine le_trans ?_ hdefC
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun v _ _ => ?_)
        have := degree_split H (Cg gp) (Cg_le gp) v
        have := H.degree_le_maxDegree v
        have : (Cg gp).degree v ≤ H.maxDegree := by omega
        have : ((Cg gp).degree v : ℝ) ≤ H.maxDegree := by exact_mod_cast this
        linarith
      have h2 : (T.card : ℝ) * (Δ - S.card) ≤ ∑ v ∈ T, (Δ - ((Cg gp).degree v : ℝ)) := by
        rw [← nsmul_eq_mul]
        exact Finset.card_nsmul_le_sum _ _ _ (fun v hv => by linarith [hle' v hv])
      linarith
    have hSge' := side_ge_real hΔ hδ hT0 hsumT hc
    have hST : S.card + T.card = C.card := by
      rw [hS, hT]; exact Finset.card_filter_add_card_filter_not _
    have hST' : (S.card : ℝ) + T.card = C.card := by exact_mod_cast hST
    rw [if_pos hb]
    linarith
  ·
    have hle : ∀ v ∈ C, ((Cg gp).degree v : ℝ) ≤ C.card := by
      intro v hv
      have hvi : gp.part v = some i := (Finset.mem_filter.mp hv).2
      have h1 := Cg_deg_le_cell gp i v hvi
      have hsub : (Finset.univ.filter fun w => gp.part w = some i ∧ w ≠ v ∧
          (gp.bip i = true → gp.side w ≠ gp.side v)) ⊆ C := by
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hC] at hw ⊢
        exact hw.1
      exact_mod_cast h1.trans (Finset.card_le_card hsub)
    have hv0C : v0 ∈ C := by simp [hC, hv0]
    have hCge : (1 - δ) * Δ ≤ C.card := (hdegge v0 hv0C).trans (hle v0 hv0C)
    have hsumC : (C.card : ℝ) * (Δ - C.card) ≤ c * Δ ^ 2 := by
      have h2 : (C.card : ℝ) * (Δ - C.card) ≤ ∑ v ∈ C, (Δ - ((Cg gp).degree v : ℝ)) := by
        rw [← nsmul_eq_mul]
        exact Finset.card_nsmul_le_sum _ _ _ (fun v hv => by linarith [hle v hv])
      linarith
    rw [if_neg hb, one_mul]
    exact side_ge_real hΔ hδ hCge hsumC hc
open Classical in
lemma covP_le_wcells (gp : GoodPart H) {a : ℝ} (k : ℕ) (ha : 0 ≤ a)
    (hcell : ∀ i v0, gp.part v0 = some i → (if gp.bip i = true then (2 : ℝ) else 1) *
      (a * H.maxDegree) ≤ ((Finset.univ.filter fun v => gp.part v = some i).card : ℝ))
    (hk : k ≤ OverfullExplicit.Partition.EPart.wcount gp.part gp.bip) (i : Fin 5) :
    ((CovP gp.part gp.bip gp.side i).card : ℝ) ≤
      2 * ((Fintype.card W : ℝ) - ((k : ℝ) - 1) * (a * H.maxDegree)) := by
  set U := Finset.univ.filter fun i : Fin 5 => ∃ v, gp.part v = some i with hU
  set Cc : Fin 5 → Finset W := fun j => Finset.univ.filter fun v => gp.part v = some j with hCc
  set w : Fin 5 → ℝ := fun j => if gp.bip j = true then (2 : ℝ) else 1 with hw
  set A : ℝ := a * H.maxDegree with hA
  have hA0 : 0 ≤ A := mul_nonneg ha (Nat.cast_nonneg _)
  have hwc : (OverfullExplicit.Partition.EPart.wcount gp.part gp.bip : ℝ) = ∑ j ∈ U, w j := by
    unfold OverfullExplicit.Partition.EPart.wcount
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [hw]
  have hdisj : ∀ j ∈ (Finset.univ : Finset (Fin 5)), ∀ j' ∈ (Finset.univ : Finset (Fin 5)), j ≠ j' →
      Disjoint (Cc j) (Cc j') := by
    intro j _ j' _ hjj
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [hCc, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1] at h2; exact hjj (Option.some.inj h2)
  have hsum : ∑ j, ((Cc j).card : ℝ) ≤ Fintype.card W := by
    have := Finset.card_biUnion hdisj
    have h2 := Finset.card_le_univ (Finset.univ.biUnion Cc)
    rw [this] at h2
    exact_mod_cast h2
  have hge : ∀ j ∈ U, w j * A ≤ ((Cc j).card : ℝ) := by
    intro j hj
    obtain ⟨v, hv⟩ := (by simpa [hU] using hj : ∃ v, gp.part v = some j)
    exact hcell j v hv
  have hsumU : ∑ j ∈ U, ((Cc j).card : ℝ) ≤ Fintype.card W :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Nat.cast_nonneg _)) hsum
  have hall : (∑ j ∈ U, w j) * A ≤ Fintype.card W := by
    rw [Finset.sum_mul]; exact (Finset.sum_le_sum hge).trans hsumU
  have hk' : (k : ℝ) ≤ ∑ j ∈ U, w j := by rw [← hwc]; exact_mod_cast hk
  have hw1 : ∀ j, 1 ≤ w j := fun j => by simp only [hw]; split_ifs <;> norm_num
  by_cases hi : i ∈ U
  · have hrest : ((Cc i).card : ℝ) + (∑ j ∈ U.erase i, w j) * A ≤ Fintype.card W := by
      have h1 : (∑ j ∈ U.erase i, w j) * A ≤ ∑ j ∈ U.erase i, ((Cc j).card : ℝ) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum (fun j hj => hge j (Finset.mem_of_mem_erase hj))
      have h2 : ((Cc i).card : ℝ) + ∑ j ∈ U.erase i, ((Cc j).card : ℝ) = ∑ j ∈ U, ((Cc j).card : ℝ) :=
        Finset.add_sum_erase U (fun j => ((Cc j).card : ℝ)) hi
      linarith
    have hsplit : w i + ∑ j ∈ U.erase i, w j = ∑ j ∈ U, w j := Finset.add_sum_erase U w hi
    by_cases hb : gp.bip i = true
    ·
      have hcov : (CovP gp.part gp.bip gp.side i).card ≤ (Cc i).card := by
        refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
        · intro p hp
          simp only [CovP, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp
          simp [hCc, hp.1]
        · intro p hp q hq h
          simp only [CovP, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp hq
          exact Prod.ext h (by rw [hp.2 hb, hq.2 hb, h])
      have hcovr : ((CovP gp.part gp.bip gp.side i).card : ℝ) ≤ (Cc i).card := by exact_mod_cast hcov
      have hwi : w i = 2 := by simp [hw, hb]
      nlinarith
    · have hcov : (CovP gp.part gp.bip gp.side i).card ≤ 2 * (Cc i).card := by
        have hsub : CovP gp.part gp.bip gp.side i ⊆ (Cc i) ×ˢ (Finset.univ : Finset Bool) := by
          intro p hp
          simp only [CovP, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp [hCc, hp.1]
        have := Finset.card_le_card hsub
        rw [Finset.card_product, Finset.card_univ, Fintype.card_bool] at this
        omega
      have hcovr : ((CovP gp.part gp.bip gp.side i).card : ℝ) ≤ 2 * (Cc i).card := by exact_mod_cast hcov
      have hwi : w i = 1 := by simp [hw, hb]
      nlinarith
  · have hempty : CovP gp.part gp.bip gp.side i = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      simp only [CovP, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact hi (by simp [hU]; exact ⟨p.1, hp.1⟩)
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    nlinarith
end CellSize
def brk : Fin 4 → ℕ := ![1, 2, 2, 3]
structure CovOK (δ γ s : ℝ) (k : ℕ) : Prop where
  hδ : δ < 1
  hγ : 0 ≤ γ
  ha : 0 ≤ 1 - γ / (1 - δ)
  hs : 2 * (3 - ((k : ℝ) - 1) * (1 - γ / (1 - δ))) ≤ s
open Classical in
lemma covP_of_count {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) {N : ℕ} {δ τ γ s : ℝ} (pk : PalOKE gp N δ τ γ) (k : ℕ) (hc : CovOK δ γ s k)
    (hk : k ≤ OverfullExplicit.Partition.EPart.wcount gp.part gp.bip) (i : Fin 5) :
    ((CovP gp.part gp.bip gp.side i).card : ℝ) ≤ s * H.maxDegree := by
  have hΔ : (0 : ℝ) < H.maxDegree := by exact_mod_cast gp.hΔ0
  have hE : gp.hE ≤ γ * (H.maxDegree : ℝ) ^ 2 := by
    have h := pk.hpal
    have h1 : gp.hE / H.maxDegree ≤ γ * H.maxDegree := by linarith
    rw [div_le_iff₀ hΔ] at h1; nlinarith
  have hcell := fun j v0 hv0 => cell_card_ge gp hc.hγ hc.hδ hE pk.hvδ j v0 hv0
  have h := covP_le_wcells gp k hc.ha hcell hk i
  have hn : (Fintype.card W : ℝ) < 3 * H.maxDegree := by exact_mod_cast gp.hm3
  have hs := hc.hs
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have : 2 * ((Fintype.card W : ℝ) - ((k : ℝ) - 1) * ((1 - γ / (1 - δ)) * H.maxDegree)) ≤
      2 * (3 - ((k : ℝ) - 1) * (1 - γ / (1 - δ))) * H.maxDegree := by nlinarith
  nlinarith
end OverfullExplicit.AsmWrap.Assembly
end
section
namespace OverfullExplicit.Partition
namespace EPart
open Finset SparsePartition
variable {V : Type*} [Fintype V] [DecidableEq V]
section Seq
variable {H : SimpleGraph V} [DecidableRel H.Adj] {I : Type*} [DecidableEq I] {c : V × Bool → I}
set_option maxHeartbeats 1000000 in
theorem InvA.pruneN {U0 : Finset V} {a : ℝ} {R : Finset V} {M2 Sg : ℝ} (hI : InvA H U0 a c R M2 Sg)
    (hst : Stab c) (N : Finset V) (hNR : ∀ w, w ∈ N → w ∉ R)
    (hNa : ∀ w, w ∈ N → a ≤ (sZ H c R w : ℝ)) :
    InvA H U0 a c (R ∪ N) M2 (Sg + ∑ w ∈ N, (sZ H c R w : ℝ)) ∧
    2 * (Sg + ∑ w ∈ N, (sZ H c R w : ℝ)) + (Z2 H c (R ∪ N) : ℝ) ≤
      2 * Sg + (Z2 H c R : ℝ) + (e2 H N : ℝ) := by
  set R' := R ∪ N with hR'
  have hR'm : ∀ w, w ∈ R' ↔ w ∈ R ∨ w ∈ N := fun w => by rw [hR', mem_union]
  have tri : ∀ x, (x ∈ R ∧ x ∈ R' ∧ x ∉ N) ∨ (x ∉ R ∧ x ∈ R' ∧ x ∈ N) ∨ (x ∉ R ∧ x ∉ R' ∧ x ∉ N) := by
    intro x
    by_cases h1 : x ∈ R
    · exact Or.inl ⟨h1, (hR'm x).mpr (Or.inl h1), fun h => hNR x h h1⟩
    · by_cases h2 : x ∈ N
      · exact Or.inr (Or.inl ⟨h1, (hR'm x).mpr (Or.inr h2), h2⟩)
      · exact Or.inr (Or.inr ⟨h1, fun h => ((hR'm x).mp h).elim h1 h2, h2⟩)
  have spsymm : ∀ w v, (H.Adj w v ∧ c (w, false) ≠ c (v, true)) ↔
      (H.Adj v w ∧ c (v, false) ≠ c (w, true)) := by
    intro w v
    rw [split_symm hst, H.adj_comm]
  set X2 : ℝ := ∑ w, ∑ v, if w ∈ N ∧ v ∉ R' ∧ (H.Adj w v ∧ c (w, false) ≠ c (v, true))
    then (1 : ℝ) else 0 with hX2
  set X1 : ℝ := ∑ w, ∑ v, if w ∉ R' ∧ v ∈ N ∧ (H.Adj w v ∧ c (w, false) ≠ c (v, true))
    then (1 : ℝ) else 0 with hX1
  set XN : ℝ := ∑ w, ∑ v, if w ∈ N ∧ v ∈ N ∧ (H.Adj w v ∧ c (w, false) ≠ c (v, true))
    then (1 : ℝ) else 0 with hXN
  have h12 : X1 = X2 := by
    rw [hX1, hX2, sum_comm]
    apply sum_congr rfl; intro w _; apply sum_congr rfl; intro v _
    by_cases h : v ∉ R' ∧ w ∈ N ∧ (H.Adj v w ∧ c (v, false) ≠ c (w, true))
    · rw [if_pos h, if_pos ⟨h.2.1, h.1, (spsymm v w).mp h.2.2⟩]
    · rw [if_neg h, if_neg]; rintro ⟨h1, h2, h3⟩; exact h ⟨h2, h1, (spsymm w v).mp h3⟩
  have hZ : (Z2 H c R : ℝ) = (Z2 H c R' : ℝ) + X1 + X2 + XN := by
    rw [Z2_eq, Z2_eq, hX1, hX2, hXN, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro w _
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro v _
    rcases tri w with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
    rcases tri v with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;>
    by_cases h : (H.Adj w v ∧ c (w, false) ≠ c (v, true)) <;>
    simp [a1, a2, a3, b1, b2, b3, h]
  have hS : (∑ w ∈ N, (sZ H c R w : ℝ)) = X2 + XN := by
    rw [sum_sZ_eq, hX2, hXN, ← sum_add_distrib]
    apply sum_congr rfl; intro w _
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro v _
    rcases tri w with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
    rcases tri v with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;>
    by_cases h : (H.Adj w v ∧ c (w, false) ≠ c (v, true)) <;>
    simp [a1, a2, a3, b1, b2, b3, h]
  have hXNe : XN ≤ (e2 H N : ℝ) := by
    rw [e2_eq, hXN]
    apply sum_le_sum; intro w _; apply sum_le_sum; intro v _
    by_cases h : w ∈ N ∧ v ∈ N ∧ (H.Adj w v ∧ c (w, false) ≠ c (v, true))
    · rw [if_pos h, if_pos ⟨h.1, h.2.1, h.2.2.1⟩]
    · rw [if_neg h]; split_ifs <;> norm_num
  have hX20 : 0 ≤ X2 := sum_nonneg fun w _ => sum_nonneg fun v _ => by split_ifs <;> norm_num
  have hdisj : Disjoint (R \ U0) N := by
    rw [disjoint_left]; intro w hw hwN; exact hNR w hwN (mem_sdiff.mp hw).1
  have hsplit : R' \ U0 = (R \ U0) ∪ N := by
    ext w
    simp only [mem_sdiff, mem_union, hR'm]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr h1
    · rintro (⟨h1, h2⟩ | h1)
      · exact ⟨Or.inl h1, h2⟩
      · exact ⟨Or.inr h1, fun h => hNR w h1 (hI.sub h)⟩
  have he : (e2 H (R \ U0) : ℝ) + e2 H N ≤ e2 H (R' \ U0) := by
    rw [hsplit]; exact_mod_cast e2_union hdisj
  have hc : ((R' \ U0).card : ℝ) = ((R \ U0).card : ℝ) + N.card := by
    rw [hsplit, card_union_of_disjoint hdisj]; push_cast; ring
  have hN1 : a * (N.card : ℝ) ≤ ∑ w ∈ N, (sZ H c R w : ℝ) := by
    have := card_nsmul_le_sum N (fun w => (sZ H c R w : ℝ)) a (fun w hw => hNa w hw)
    rw [nsmul_eq_mul] at this; linarith
  refine ⟨⟨hI.sub.trans (fun w hw => (hR'm w).mpr (Or.inl hw)), ?_, ?_, ?_⟩, ?_⟩
  · rw [hc]; have := hI.j1; nlinarith
  · have := hI.j2; rw [hS]; linarith
  · have := hI.j3; rw [hS]; linarith
  · rw [hS]; linarith
theorem e2_singleton (v : V) : e2 H {v} = 0 := by
  simp [e2]
theorem prune_seq (hst : Stab c) {U0 : Finset V} {a : ℝ} (B : ℝ) :
    ∀ (n : ℕ) (R : Finset V) (M2 Sg : ℝ), (univ \ R).card = n → InvA H U0 a c R M2 Sg →
      2 * Sg + (Z2 H c R : ℝ) ≤ B →
      ∃ (R' : Finset V) (Sg' : ℝ), R ⊆ R' ∧ InvA H U0 a c R' M2 Sg' ∧
        2 * Sg' + (Z2 H c R' : ℝ) ≤ B ∧ ∀ w, w ∉ R' → (sZ H c R' w : ℝ) ≤ a := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro R M2 Sg hn hI hQ
    by_cases hex : ∃ v, v ∉ R ∧ a < (sZ H c R v : ℝ)
    · obtain ⟨v, hvR, hva⟩ := hex
      obtain ⟨hI', hQ'⟩ := hI.pruneN hst {v} (fun w hw => by rw [mem_singleton] at hw; rw [hw]; exact hvR)
        (fun w hw => by rw [mem_singleton] at hw; rw [hw]; exact hva.le)
      rw [e2_singleton] at hQ'
      have hlt : (univ \ (R ∪ {v})).card < n := by
        rw [← hn]
        apply card_lt_card
        refine ⟨sdiff_subset_sdiff subset_rfl subset_union_left, ?_⟩
        intro h
        have hv : v ∈ univ \ R := mem_sdiff.mpr ⟨mem_univ _, hvR⟩
        have := (mem_sdiff.mp (h hv)).2
        exact this (mem_union_right _ (mem_singleton_self v))
      obtain ⟨R', Sg', hRR', hI'', hQ'', hs⟩ := ih _ hlt (R ∪ {v}) M2 _ rfl hI' (by push_cast at hQ'; linarith)
      exact ⟨R', Sg', subset_union_left.trans hRR', hI'', hQ'', hs⟩
    · push Not at hex
      exact ⟨R, Sg, subset_rfl, hI, hQ, fun w hw => hex w hw⟩
end Seq
end EPart
end OverfullExplicit.Partition
end
section
namespace OverfullExplicit.AsmWrap.Assembly
open SimpleGraph
open OverfullExplicit.Leaves.B1.B1 (Cov)
open OverfullExplicit.Partition.EPart (OutE lowSet θk x0k lowSet_card_le)
open Classical in
theorem goodPart_of_outE4 {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {part : W → Option (Fin 5)} {bip : Fin 5 → Bool} {side : W → Bool}
    {θ σ ρ x0 τ m u uR lR eR δ γ : ℝ} {Δ₁ N : ℕ}
    (hO : OutE H part bip side H.maxDegree θ σ ρ x0 τ m u) (hθ : 0 ≤ θ)
    (hK : BrOK (3 * θ) θ σ ρ x0 m u uR lR eR δ γ (2 ^ N))
    (hΔ0 : 0 < H.maxDegree) (hm : Fintype.card W < 3 * H.maxDegree)
    (hΔ₁ : Δ₁ ≤ H.maxDegree) (hl1 : 1 ≤ lR * (Δ₁ : ℝ)) (hN : 2 ^ N ≤ H.maxDegree) :
    ∃ gp : GoodPart H, RepOKR gp uR lR eR Δ₁ ∧ PalOKE gp N δ τ γ ∧ gp.part = part ∧ gp.bip = bip := by
  have hΔr : (0 : ℝ) < (H.maxDegree : ℝ) := by exact_mod_cast hΔ0
  have hmr : (Fintype.card W : ℝ) < 3 * (H.maxDegree : ℝ) := by exact_mod_cast hm
  have hΔ₁r : (Δ₁ : ℝ) ≤ (H.maxDegree : ℝ) := by exact_mod_cast hΔ₁
  have hNr : (2 : ℝ) ^ N ≤ (H.maxDegree : ℝ) := by exact_mod_cast hN
  set Δ : ℝ := (H.maxDegree : ℝ) with hΔdef
  set Ucard : ℝ := (({v | part v = none} : Set W).ncard : ℝ) with hUc
  have hU0 : 0 ≤ Ucard := Nat.cast_nonneg _
  have hU := hO.hU
  have hS0 : 0 ≤ ∑ v, (Δ - H.degree v) := by
    refine Finset.sum_nonneg (fun v _ => ?_)
    have : (H.degree v : ℝ) ≤ H.maxDegree := by exact_mod_cast H.degree_le_maxDegree v
    linarith
  have hdefE : (∑ v ∈ Finset.univ.filter (fun v => part v ≠ none),
      (Δ - ∑ w, AM H part bip side v w)) + ∑ v, (Δ - H.degree v) ≤
      cE (3 * θ) ρ x0 m u * Δ ^ 2 := by
    have h1 := hO.hdefS
    have hSP : ∑ v ∈ Finset.univ.filter (fun v => part v ≠ none), (Δ - (H.degree v : ℝ)) ≤
        (3 * θ) * Δ ^ 2 := by
      calc ∑ v ∈ Finset.univ.filter (fun v => part v ≠ none), (Δ - (H.degree v : ℝ))
          ≤ ∑ _v ∈ Finset.univ.filter (fun v => part v ≠ none), θ * Δ := by
            apply Finset.sum_le_sum
            intro v hv
            have hpv := (Finset.mem_filter.mp hv).2
            have : ¬ ((H.degree v : ℝ) < (1 - θ) * Δ) := fun h => hpv (hO.low v h)
            push Not at this
            linarith
        _ = ((Finset.univ.filter (fun v => part v ≠ none)).card : ℝ) * (θ * Δ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card W : ℝ) * (θ * Δ) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast Finset.card_le_univ _
        _ ≤ (3 * Δ) * (θ * Δ) := mul_le_mul_of_nonneg_right hmr.le (by positivity)
        _ = (3 * θ) * Δ ^ 2 := by ring
    have h2 : (1 - 2 * ρ) * Ucard * Δ ≤ (1 - 2 * ρ) * ((x0 + u) * Δ) * Δ := by
      have : 0 ≤ 1 - 2 * ρ := by linarith [hK.hρ]
      have := mul_le_mul_of_nonneg_left hU this
      exact mul_le_mul_of_nonneg_right this hΔr.le
    have e : cE (3 * θ) ρ x0 m u * Δ ^ 2 = 2 * ((3 * θ) * Δ ^ 2) + (1 - 2 * ρ) * ((x0 + u) * Δ) * Δ +
        (2 * ρ * x0 + 2 * m) * Δ ^ 2 := by unfold cE; ring
    rw [e]
    exact h1.trans (by linarith)
  have hv4 := hK.hv4
  have hv0' : 0 ≤ (θ + σ + x0 + u) * Δ := mul_nonneg hK.hv0 hΔr.le
  let gp : GoodPart H :=
    { part := part, bip := bip, side := side
      hv := (θ + σ + x0 + u) * Δ
      hu := (x0 + u) * Δ
      hE := cE (3 * θ) ρ x0 m u * Δ ^ 2
      hv0 := hv0'
      hU := hU
      hne := hO.hne
      hdeg := by
        intro v hv
        refine le_trans ?_ (hO.hdeg v hv)
        have : Ucard ≤ (x0 + u) * Δ := hU
        nlinarith
      hdef := hdefE
      h6 := by nlinarith
      hΔ0 := hΔ0
      hm3 := hm
      hsmall := by nlinarith }
  refine ⟨gp, ?_, ?_, rfl, rfl⟩
  · have hlR0 : 0 ≤ lR := le_trans hK.hv0 hK.hlR
    refine ⟨hΔ₁, ?_, ?_, ?_, ?_⟩
    · exact hl1.trans (mul_le_mul_of_nonneg_left hΔ₁r hlR0)
    · exact mul_le_mul_of_nonneg_right hK.hlR hΔr.le
    · exact mul_le_mul_of_nonneg_right hK.huR hΔr.le
    · show cE (3 * θ) ρ x0 m u * Δ ^ 2 + (x0 + u) * Δ * Δ ≤ 2 * (eR * Δ ^ 2)
      have := mul_le_mul_of_nonneg_right hK.heR (sq_nonneg Δ)
      nlinarith
  · refine ⟨hO.hcut, mul_le_mul_of_nonneg_right hK.hδ hΔr.le, hN, ?_⟩
    show cE (3 * θ) ρ x0 m u * Δ ^ 2 / Δ + 14 ≤ γ * Δ
    have e : cE (3 * θ) ρ x0 m u * Δ ^ 2 / Δ = cE (3 * θ) ρ x0 m u * Δ := by field_simp
    rw [e]
    have hP0 : (0 : ℝ) < 2 ^ N := by positivity
    have h14 : 14 ≤ 14 / (2 : ℝ) ^ N * Δ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hP0]; nlinarith
    have := mul_le_mul_of_nonneg_right hK.hγ hΔr.le
    nlinarith
end OverfullExplicit.AsmWrap.Assembly
end
section
namespace OverfullExplicit.Partition
namespace EPart
open Finset SparsePartition
variable {V : Type*} [Fintype V] [DecidableEq V]
section Cross
variable (H : SimpleGraph V) [DecidableRel H.Adj]
noncomputable def crossN (W S : Finset (V × Bool)) (z : V × Bool) : ℕ :=
  (W.filter fun y => (cover H).Adj z y ∧ (z ∈ S ↔ y ∉ S)).card
variable {H}
theorem sum_crossN {W S : Finset (V × Bool)} (hS : S ⊆ W) :
    (∑ z ∈ W, (crossN H W S z : ℝ)) = 2 * cutC H S (W \ S) := by
  have h1 := cutC_sum (H := H) hS (sdiff_subset (s := W) (t := S))
  have h2 := cutC_sum (H := H) (sdiff_subset (s := W) (t := S)) hS
  have hc : (cutC H S (W \ S) : ℝ) = cutC H (W \ S) S := by exact_mod_cast cutC_comm (H := H) S (W \ S)
  rw [two_mul]
  nth_rewrite 2 [hc]
  rw [h1, h2, ← sum_add_distrib]
  apply sum_congr rfl; intro p hp
  rw [← sum_add_distrib]
  unfold crossN
  rw [card_filter]; push_cast
  apply sum_congr rfl; intro q hq
  by_cases ha : (cover H).Adj p q <;> by_cases s1 : p ∈ S <;> by_cases s2 : q ∈ S <;>
    simp [ha, s1, s2, hp, hq]
theorem pair_cross {W S K : Finset (V × Bool)} (hW : ∀ y, flipE V y ∈ W ↔ y ∈ W) (z : V × Bool)
    (hK : ∀ y ∈ W, (y ∈ S ↔ z ∈ S) → (flipE V y ∈ S ↔ flipE V z ∈ S) → y ∈ K) :
    ((W.filter fun y => (cover H).Adj z y).card : ℝ) ≤
      crossN H W S z + crossN H W S (flipE V z) + (K.filter fun y => (cover H).Adj z y).card := by
  set X1 := W.filter fun y => (cover H).Adj z y ∧ (z ∈ S ↔ y ∉ S) with hX1
  set X2 := W.filter fun y => (cover H).Adj (flipE V z) y ∧ (flipE V z ∈ S ↔ y ∉ S) with hX2
  have hsub : (W.filter fun y => (cover H).Adj z y) ⊆
      (X1 ∪ X2.image (flipE V)) ∪ K.filter fun y => (cover H).Adj z y := by
    intro y hy
    rw [mem_filter] at hy
    obtain ⟨hyW, hadj⟩ := hy
    by_cases c1 : (z ∈ S ↔ y ∉ S)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hyW, hadj, c1⟩))
    · by_cases c2 : (flipE V z ∈ S ↔ flipE V y ∉ S)
      · refine mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨flipE V y, ?_, flipE_flipE y⟩))
        exact mem_filter.mpr ⟨(hW y).mpr hyW, (cover_flip_adj H z y).mp hadj, c2⟩
      · refine mem_union_right _ (mem_filter.mpr ⟨hK y hyW ?_ ?_, hadj⟩)
        · tauto
        · tauto
  have a1 := card_le_card hsub
  have a2 := card_union_le (X1 ∪ X2.image (flipE V)) (K.filter fun y => (cover H).Adj z y)
  have a3 := card_union_le X1 (X2.image (flipE V))
  have a4 : (X2.image (flipE V)).card ≤ X2.card := card_image_le
  unfold crossN
  rw [← hX1, ← hX2]
  have : (W.filter fun y => (cover H).Adj z y).card ≤
      X1.card + X2.card + (K.filter fun y => (cover H).Adj z y).card := by omega
  exact_mod_cast this
theorem bip_sum (K : Finset (V × Bool)) :
    (∑ z ∈ K, ((K.filter fun y => (cover H).Adj z y).card : ℝ)) ≤ (K.card : ℝ) ^ 2 / 2 := by
  set K1 := K.filter fun y => y.2 = true with hK1
  set K0 := K.filter fun y => ¬ (y.2 = true) with hK0
  have hcard : K1.card + K0.card = K.card := card_filter_add_card_filter_not _
  have hsplit := sum_filter_add_sum_filter_not K (fun y : V × Bool => y.2 = true)
    (fun z => ((K.filter fun y => (cover H).Adj z y).card : ℝ))
  rw [← hsplit]
  have b1 : ∑ z ∈ K1, ((K.filter fun y => (cover H).Adj z y).card : ℝ) ≤ ∑ _z ∈ K1, (K0.card : ℝ) := by
    apply sum_le_sum; intro z hz
    have hz2 := (mem_filter.mp hz).2
    have : (K.filter fun y => (cover H).Adj z y) ⊆ K0 := by
      intro y hy
      rw [mem_filter] at hy ⊢
      refine ⟨hy.1, ?_⟩
      have := ((cover_adj_iff H z y).mp hy.2).2
      rw [hz2] at this
      intro h; exact this h.symm
    exact_mod_cast card_le_card this
  have b0 : ∑ z ∈ K0, ((K.filter fun y => (cover H).Adj z y).card : ℝ) ≤ ∑ _z ∈ K0, (K1.card : ℝ) := by
    apply sum_le_sum; intro z hz
    have hz2 := (mem_filter.mp hz).2
    have : (K.filter fun y => (cover H).Adj z y) ⊆ K1 := by
      intro y hy
      rw [mem_filter] at hy ⊢
      refine ⟨hy.1, ?_⟩
      have := ((cover_adj_iff H z y).mp hy.2).2
      cases hz : z.2 <;> cases hy2 : y.2 <;> simp_all
    exact_mod_cast card_le_card this
  rw [sum_const, nsmul_eq_mul] at b1 b0
  have hc : (K1.card : ℝ) + K0.card = K.card := by exact_mod_cast hcard
  have e : (∑ z ∈ K.filter (fun y : V × Bool => y.2 = true), ((K.filter fun y => (cover H).Adj z y).card : ℝ)) +
      ∑ z ∈ K.filter (fun y : V × Bool => ¬ (y.2 = true)), ((K.filter fun y => (cover H).Adj z y).card : ℝ) ≤
      2 * (K1.card * K0.card) := by
    rw [← hK1, ← hK0]; linarith
  have hc2 : ((K1.card : ℝ) + K0.card) ^ 2 = (K.card : ℝ) ^ 2 := by rw [hc]
  linarith [sq_nonneg ((K1.card : ℝ) - K0.card)]
theorem class_cross {W S K : Finset (V × Bool)} (hW : ∀ y, flipE V y ∈ W ↔ y ∈ W) {δ : ℝ}
    (hdeg : ∀ z ∈ K, δ ≤ ((W.filter fun y => (cover H).Adj z y).card : ℝ))
    (hK : ∀ z ∈ K, ∀ y ∈ W, (y ∈ S ↔ z ∈ S) → (flipE V y ∈ S ↔ flipE V z ∈ S) → y ∈ K) :
    (K.card : ℝ) * δ - (K.card : ℝ) ^ 2 / 2 ≤
      ∑ z ∈ K, ((crossN H W S z : ℝ) + crossN H W S (flipE V z)) := by
  have h1 : ∀ z ∈ K, δ - ((K.filter fun y => (cover H).Adj z y).card : ℝ) ≤
      (crossN H W S z : ℝ) + crossN H W S (flipE V z) := by
    intro z hz
    have := pair_cross (H := H) (S := S) hW z (hK z hz)
    linarith [hdeg z hz]
  have h2 := sum_le_sum h1
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at h2
  have h3 := bip_sum (H := H) K
  linarith
end Cross
section Round
variable {H : SimpleGraph V} [DecidableRel H.Adj] {I : Type*} [DecidableEq I] {c : V × Bool → I}
def roundS (W S : Finset (V × Bool)) (o : Bool) : Finset (V × Bool) :=
  W.filter fun z => (z ∈ S ∧ flipE V z ∉ S) ∨ ((z ∈ S ↔ flipE V z ∈ S) ∧ z.2 = o)
theorem mem_roundS {W S : Finset (V × Bool)} {o : Bool} {z : V × Bool} :
    z ∈ roundS W S o ↔ z ∈ W ∧ ((z ∈ S ∧ flipE V z ∉ S) ∨ ((z ∈ S ↔ flipE V z ∈ S) ∧ z.2 = o)) := by
  unfold roundS; rw [mem_filter]
theorem roundS_xor {W S : Finset (V × Bool)} (hW : ∀ y, flipE V y ∈ W ↔ y ∈ W) (o : Bool)
    {z : V × Bool} (hz : z ∈ W) : z ∈ roundS W S o ↔ flipE V z ∉ roundS W S o := by
  have hz' := (hW z).mpr hz
  unfold roundS
  simp only [mem_filter, hz, hz', true_and, flipE_flipE]
  obtain ⟨x, b⟩ := z
  simp only [flipE_apply]
  cases b <;> by_cases h1 : (x, false) ∈ S <;> by_cases h2 : (x, true) ∈ S <;> cases o <;>
    simp [h1, h2]
abbrev newP2 (H : SimpleGraph V) [DecidableRel H.Adj] (c : V × Bool → I) {J : Type*} [DecidableEq J]
    (c' : V × Bool → J) (R : Finset V) (w v : V) : Prop :=
  w ∉ R ∧ v ∉ R ∧ H.Adj w v ∧ c (w, false) = c (v, true) ∧ c' (w, false) ≠ c' (v, true)
theorem newSet_card_eq {J : Type*} [DecidableEq J] (c' : V × Bool → J) (R : Finset V) :
    ((newSet H c c' R).card : ℝ) = ∑ w, ∑ v, if newP2 H c c' R w v then (1 : ℝ) else 0 := by
  unfold newSet newP2
  rw [card_filter]; push_cast
  rw [← Fintype.sum_prod_type']
theorem cut_pairs (X Y : Finset (V × Bool)) :
    (cutC H X Y : ℝ) = ∑ w, ∑ v, ∑ b : Bool, ∑ b' : Bool,
      if (cover H).Adj (w, b) (v, b') ∧ (w, b) ∈ X ∧ (v, b') ∈ Y then (1 : ℝ) else 0 := by
  rw [cutC_sum (W := univ) (subset_univ X) (subset_univ Y)]
  simp only [Fintype.sum_prod_type]
  apply sum_congr rfl; intro w _
  exact sum_comm
theorem round_pt (hinv : ∀ z, c (flipE V z) = c z) (R : Finset V) (i : I) {S : Finset (V × Bool)}
    (hS : S ⊆ cellS c R i) (w v : V) :
    (if newP2 H c (refineS c (roundS (cellS c R i) S false)) R w v then (1 : ℝ) else 0) +
      (if newP2 H c (refineS c (roundS (cellS c R i) S true)) R w v then (1 : ℝ) else 0) ≤
    (∑ b : Bool, ∑ b' : Bool,
      ((if (cover H).Adj (w, b) (v, b') ∧ (w, b) ∈ S ∧ (v, b') ∈ cellS c R i \ S then (1 : ℝ) else 0) +
        (if (cover H).Adj (w, b) (v, b') ∧ (w, b) ∈ cellS c R i \ S ∧ (v, b') ∈ S then (1 : ℝ) else 0))) +
    2 * ((if (w, false) ∈ S ∧ (w, true) ∈ S ∧ (v, false) ∈ S ∧ (v, true) ∈ S then (1 : ℝ) else 0) +
      (if (w, false) ∈ cellS c R i ∧ (w, false) ∉ S ∧ (w, true) ∉ S ∧ (v, false) ∈ cellS c R i ∧
        (v, false) ∉ S ∧ (v, true) ∉ S then (1 : ℝ) else 0)) := by
  set W := cellS c R i with hWdef
  have hcT : ∀ x, c (x, true) = c (x, false) := fun x => hinv (x, false)
  have mW : ∀ x b, (x, b) ∈ W ↔ x ∉ R ∧ c (x, false) = i := by
    intro x b; rw [hWdef, mem_cellS]; cases b <;> simp [hcT]
  have hR0 : 0 ≤ ∑ b : Bool, ∑ b' : Bool,
      ((if (cover H).Adj (w, b) (v, b') ∧ (w, b) ∈ S ∧ (v, b') ∈ W \ S then (1 : ℝ) else 0) +
        (if (cover H).Adj (w, b) (v, b') ∧ (w, b) ∈ W \ S ∧ (v, b') ∈ S then (1 : ℝ) else 0)) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  have hQ0 : 0 ≤ 2 * ((if (w, false) ∈ S ∧ (w, true) ∈ S ∧ (v, false) ∈ S ∧ (v, true) ∈ S then (1 : ℝ) else 0) +
      (if (w, false) ∈ W ∧ (w, false) ∉ S ∧ (w, true) ∉ S ∧ (v, false) ∈ W ∧
        (v, false) ∉ S ∧ (v, true) ∉ S then (1 : ℝ) else 0)) := by positivity
  by_cases hm : w ∉ R ∧ v ∉ R ∧ H.Adj w v ∧ c (w, false) = i ∧ c (v, false) = i
  · obtain ⟨hw, hv, ha, hwi, hvi⟩ := hm
    have mS : ∀ x b, (x, b) ∈ S → (x, b) ∈ W := fun x b h => hS h
    have hwW : ∀ b, (w, b) ∈ W := fun b => (mW w b).mpr ⟨hw, hwi⟩
    have hvW : ∀ b, (v, b) ∈ W := fun b => (mW v b).mpr ⟨hv, hvi⟩
    by_cases s1 : (w, false) ∈ S <;> by_cases s2 : (w, true) ∈ S <;> by_cases s3 : (v, false) ∈ S <;>
      by_cases s4 : (v, true) ∈ S <;>
      simp only [newP2, refineS, Prod.mk.injEq, ne_eq, mem_roundS, flipE_apply, hwW, hvW,
        Bool.not_true, Bool.not_false, s1, s2, s3, s4] <;>
      simp [ hwW, hvW, cover_adj_iff, Fintype.sum_bool, ha, hw, hv, hwi, hvi, hcT,
        s1, s2, s3, s4] <;> norm_num
  · have h0 : ∀ o, ¬ newP2 H c (refineS c (roundS W S o)) R w v := by
      intro o hn
      obtain ⟨hw, hv, ha, heq, hne⟩ := hn
      apply hne
      have hcv : c (v, true) = c (v, false) := hcT v
      by_cases hwi : c (w, false) = i
      · exact absurd ⟨hw, hv, ha, hwi, by rw [← hcv, ← heq, hwi]⟩ hm
      · have hnW : ∀ x, (x = w ∨ x = v) → ∀ b, (x, b) ∉ W := by
          rintro x (rfl | rfl) b hx
          · exact hwi ((mW x b).mp hx).2
          · exact hwi (by rw [heq, hcv]; exact ((mW x b).mp hx).2)
        have hr : ∀ x, (x = w ∨ x = v) → ∀ b, (x, b) ∉ roundS W S o := by
          intro x hx b h; exact hnW x hx b (mem_filter.mp h).1
        simp only [refineS, flipE_apply, Prod.mk.injEq]
        refine ⟨heq, ?_, ?_⟩ <;> simp [hr w (Or.inl rfl), hr v (Or.inr rfl)]
    rw [if_neg (h0 false), if_neg (h0 true)]
    linarith
theorem card_filter_fst (P : V → Prop) [DecidablePred P] :
    ((univ : Finset (V × Bool)).filter (fun z => P z.1)).card = 2 * (univ.filter P).card := by
  have e : ((univ : Finset (V × Bool)).filter (fun z => P z.1)) = (univ.filter P) ×ˢ (univ : Finset Bool) := by
    ext z; simp
  rw [e, card_product, card_univ, Fintype.card_bool, mul_comm]
theorem sum_sq_ind (P : V → Prop) [DecidablePred P] :
    (∑ w, ∑ v, if P w ∧ P v then (1 : ℝ) else 0) = ((univ.filter P).card : ℝ) ^ 2 := by
  have : ∀ w v, (if P w ∧ P v then (1 : ℝ) else 0) = (if P w then 1 else 0) * (if P v then 1 else 0) := by
    intro w v; by_cases h1 : P w <;> by_cases h2 : P v <;> simp [h1, h2]
  simp only [this, ← mul_sum, ← sum_mul]
  rw [card_filter]; push_cast; ring
theorem round_new (hinv : ∀ z, c (flipE V z) = c z) (R : Finset V) (i : I) {S : Finset (V × Bool)}
    (hS : S ⊆ cellS c R i) :
    ((newSet H c (refineS c (roundS (cellS c R i) S false)) R).card : ℝ) +
      (newSet H c (refineS c (roundS (cellS c R i) S true)) R).card ≤
    2 * cutC H S (cellS c R i \ S) +
      2 * (((univ.filter fun w => (w, false) ∈ S ∧ (w, true) ∈ S).card : ℝ) ^ 2 +
        ((univ.filter fun w => (w, false) ∈ cellS c R i ∧ (w, false) ∉ S ∧ (w, true) ∉ S).card : ℝ) ^ 2) := by
  set W := cellS c R i with hWdef
  have hc : (cutC H S (W \ S) : ℝ) = cutC H (W \ S) S := by exact_mod_cast cutC_comm (H := H) S (W \ S)
  rw [newSet_card_eq, newSet_card_eq, two_mul (cutC H S (W \ S) : ℝ)]
  nth_rewrite 2 [hc]
  rw [cut_pairs, cut_pairs, ← sum_sq_ind, ← sum_sq_ind]
  have hpt := round_pt (H := H) hinv R i hS
  rw [← hWdef] at hpt
  simp only [← sum_add_distrib, mul_sum]
  apply sum_le_sum; intro w _
  apply sum_le_sum; intro v _
  refine (hpt w v).trans (le_of_eq ?_)
  simp only [sum_add_distrib]
  simp only [and_assoc]
end Round
section Num
theorem conc_f {δ T y0 y1 y : ℝ} (h0 : T ≤ y0 * (δ - y0 / 2)) (h1 : T ≤ y1 * (δ - y1 / 2))
    (hy0 : y0 ≤ y) (hy1 : y ≤ y1) : T ≤ y * (δ - y / 2) := by
  rcases eq_or_lt_of_le (hy0.trans hy1) with he | hlt
  · have : y = y0 := le_antisymm (hy1.trans (le_of_eq he.symm)) hy0
    rw [this]; exact h0
  · have key : (y1 - y0) * (y * (δ - y / 2)) = (y1 - y) * (y0 * (δ - y0 / 2)) +
        (y - y0) * (y1 * (δ - y1 / 2)) + (y1 - y0) * (y - y0) * (y1 - y) / 2 := by ring
    have p1 : (y1 - y) * T ≤ (y1 - y) * (y0 * (δ - y0 / 2)) := mul_le_mul_of_nonneg_left h0 (by linarith)
    have p2 : (y - y0) * T ≤ (y - y0) * (y1 * (δ - y1 / 2)) := mul_le_mul_of_nonneg_left h1 (by linarith)
    have p3 : 0 ≤ (y1 - y0) * (y - y0) * (y1 - y) / 2 := by
      have := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ y1 - y0) (by linarith : (0:ℝ) ≤ y - y0))
        (by linarith : (0:ℝ) ≤ y1 - y)
      linarith
    have : (y1 - y0) * T ≤ (y1 - y0) * (y * (δ - y / 2)) := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
theorem conc_g {δ zs z : ℝ} (h1 : zs ≤ z) (h2 : z ≤ δ - zs) : zs * (δ - zs) ≤ z * (δ - z) := by
  linarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
theorem round_num {δ τ2 t zs kA kB d xA xB xC : ℝ}
    (hzs : 2 * τ2 ≤ zs * (δ - zs)) (h3z : 3 * zs ≤ δ) (htz : t ≤ δ - zs)
    (hymin : 2 * τ2 ≤ (1 / 4 - 2 * t) * (δ - (1 / 4 - 2 * t) / 2))
    (hcU : 2 * τ2 ≤ (3 - 2 * δ + zs) * (δ - (3 - 2 * δ + zs) / 2))
    (hkA : 0 ≤ kA) (hkB : 0 ≤ kB)
    (hxA0 : 0 ≤ xA) (hxA : (kA * δ - kA ^ 2 / 2) / 2 ≤ xA)
    (hxB0 : 0 ≤ xB) (hxB : (kB * δ - kB ^ 2 / 2) / 2 ≤ xB)
    (hxC0 : 0 ≤ xC) (hxC : d * δ - d ^ 2 / 2 ≤ xC)
    (hsum : xA + xB + xC < 2 * τ2)
    (h1 : 1 / 4 ≤ kA + d) (h2 : 1 / 4 ≤ kB + d) (hW : kA + kB + 2 * d ≤ 6 - 2 * δ)
    (hcase : kA < 2 * t ∨ kB < 2 * t) : kA + kB < 2 * zs := by
  have hfC : ∀ y, 1 / 4 - 2 * t ≤ y → y ≤ 3 - 2 * δ + zs → 2 * τ2 ≤ y * (δ - y / 2) :=
    fun y a b => conc_f hymin hcU a b
  have eA : (kA * δ - kA ^ 2 / 2) / 2 = (kA / 2) * (δ - kA / 2) := by ring
  have eB : (kB * δ - kB ^ 2 / 2) / 2 = (kB / 2) * (δ - kB / 2) := by ring
  have hA : kA < 2 * zs := by
    by_contra hc
    push Not at hc
    by_cases hle : kA / 2 ≤ δ - zs
    · have := conc_g (δ := δ) (by linarith : zs ≤ kA / 2) hle
      linarith
    · have hBs : kB < 2 * t := by
        rcases hcase with h | h
        · linarith
        · exact h
      have := hfC d (by linarith) (by linarith)
      linarith
  have hB : kB < 2 * zs := by
    by_contra hc
    push Not at hc
    by_cases hle : kB / 2 ≤ δ - zs
    · have := conc_g (δ := δ) (by linarith : zs ≤ kB / 2) hle
      linarith
    · have hAs : kA < 2 * t := by
        rcases hcase with h | h
        · exact h
        · linarith
      have := hfC d (by linarith) (by linarith)
      linarith
  by_contra hc
  push Not at hc
  have hs := conc_g (δ := δ) (zs := zs) (z := kA / 2 + kB / 2) (by linarith) (by linarith)
  have hab : 0 ≤ (kA / 2) * (kB / 2) := by positivity
  linarith
theorem round_numΔ {Δ δ τ2 t zs KA KB D XA XB XC : ℝ} (hΔ : 0 < Δ)
    (hzs : 2 * τ2 ≤ zs * (δ - zs)) (h3z : 3 * zs ≤ δ) (htz : t ≤ δ - zs)
    (hymin : 2 * τ2 ≤ (1 / 4 - 2 * t) * (δ - (1 / 4 - 2 * t) / 2))
    (hcU : 2 * τ2 ≤ (3 - 2 * δ + zs) * (δ - (3 - 2 * δ + zs) / 2))
    (hkA : 0 ≤ KA) (hkB : 0 ≤ KB)
    (hxA0 : 0 ≤ XA) (hxA : (KA * (δ * Δ) - KA ^ 2 / 2) / 2 ≤ XA)
    (hxB0 : 0 ≤ XB) (hxB : (KB * (δ * Δ) - KB ^ 2 / 2) / 2 ≤ XB)
    (hxC0 : 0 ≤ XC) (hxC : D * (δ * Δ) - D ^ 2 / 2 ≤ XC)
    (hsum : XA + XB + XC < 2 * τ2 * Δ ^ 2)
    (h1 : Δ / 4 ≤ KA + D) (h2 : Δ / 4 ≤ KB + D) (hW : KA + KB + 2 * D ≤ (6 - 2 * δ) * Δ)
    (hcase : KA < 2 * t * Δ ∨ KB < 2 * t * Δ) : KA + KB < 2 * zs * Δ := by
  have hΔ2 : 0 < Δ ^ 2 := by positivity
  have r := round_num (kA := KA / Δ) (kB := KB / Δ) (d := D / Δ) (xA := XA / Δ ^ 2) (xB := XB / Δ ^ 2)
    (xC := XC / Δ ^ 2) hzs h3z htz hymin hcU (by positivity) (by positivity) (by positivity)
    (by rw [le_div_iff₀ hΔ2]; field_simp; field_simp at hxA; linarith)
    (by positivity)
    (by rw [le_div_iff₀ hΔ2]; field_simp; field_simp at hxB; linarith)
    (by positivity)
    (by rw [le_div_iff₀ hΔ2]; field_simp; linarith)
    (by rw [← add_div, ← add_div, div_lt_iff₀ hΔ2]; linarith)
    (by rw [← add_div, le_div_iff₀ hΔ]; linarith)
    (by rw [← add_div, le_div_iff₀ hΔ]; linarith)
    (by rw [show KA / Δ + KB / Δ + 2 * (D / Δ) = (KA + KB + 2 * D) / Δ by field_simp, div_le_iff₀ hΔ];
        linarith)
    (by rcases hcase with h | h
        · left; rw [div_lt_iff₀ hΔ]; linarith
        · right; rw [div_lt_iff₀ hΔ]; linarith)
  rw [← add_div, div_lt_iff₀ hΔ] at r
  linarith
end Num
structure ECon5 (θ ρ x0 τ1 τ2 τP τ3 u2 uP u3 m3 t zs : ℝ) : Prop where
  one : EConOne θ ρ x0 τ1 τP u2 uP u3
  u2le : u2 ≤ u3
  uPle : uP ≤ u3
  small : θ + ρ + x0 + u3 ≤ 1 / 2
  shore : 8 * u3 < 1
  c31 : τ3 ≤ 1 / 4 * (1 - θ - ρ - x0 - u3) - (1 / 4) ^ 2 / 2
  c32 : τ3 ≤ (3 - 2 * (1 - θ - ρ - x0 - u3)) * (1 - θ - ρ - x0 - u3) -
    (3 - 2 * (1 - θ - ρ - x0 - u3)) ^ 2 / 2
  r3s : m3 + u2 ^ 2 / 2 ≤ ρ * u3
  hm3 : τ1 / 2 + τ2 / 2 + zs ^ 2 / 2 ≤ m3
  htu : u3 < t
  hzs0 : 0 ≤ zs
  hzs : 2 * τ2 ≤ zs * ((1 - θ - ρ - x0 - u2) - zs)
  h3z : 3 * zs ≤ 1 - θ - ρ - x0 - u2
  htz : t ≤ (1 - θ - ρ - x0 - u2) - zs
  hymin : 2 * τ2 ≤ (1 / 4 - 2 * t) * ((1 - θ - ρ - x0 - u2) - (1 / 4 - 2 * t) / 2)
  hcU : 2 * τ2 ≤ (3 - 2 * (1 - θ - ρ - x0 - u2) + zs) *
    ((1 - θ - ρ - x0 - u2) - (3 - 2 * (1 - θ - ρ - x0 - u2) + zs) / 2)
section Main5
variable {H : SimpleGraph V} [DecidableRel H.Adj]
set_option maxHeartbeats 1000000 in
theorem finish3 {θ ρ x0 τ1 τ2 τP τ3 u2 uP u3 m3 t zs : ℝ}
    (hc5 : ECon5 θ ρ x0 τ1 τ2 τP τ3 u2 uP u3 m3 t zs)
    (hΔ0 : 0 < H.maxDegree) (hn : (Fintype.card V : ℝ) < 3 * H.maxDegree)
    (hU0 : ((lowSet H θ H.maxDegree).card : ℝ) ≤ x0 * H.maxDegree)
    {J : Type*} [DecidableEq J] {c2 : V × Bool → J} (hst2 : Stab c2) {R1 : Finset V} {M2 Sg : ℝ}
    (hI2' : InvA H (lowSet H θ H.maxDegree) (ρ * H.maxDegree) c2 R1 M2 Sg)
    (hY1 : ((R1 \ lowSet H θ H.maxDegree).card : ℝ) ≤ u2 * H.maxDegree)
    (hM : M2 ≤ 2 * m3 * (H.maxDegree : ℝ) ^ 2)
    (hlab : ∀ R2 : Finset V, R1 ⊆ R2 → ((R2 \ R1).card : ℝ) ≤ u3 * H.maxDegree →
      ∃ x y z : V × Bool, x.1 ∉ R2 ∧ y.1 ∉ R2 ∧ z.1 ∉ R2 ∧ c2 x ≠ c2 y ∧ c2 x ≠ c2 z ∧ c2 y ≠ c2 z) :
    ∃ part bip side, OutE H part bip side H.maxDegree θ ρ ρ x0 τ3 m3 u3 ∧ 3 ≤ wcount part bip := by
  classical
  set Δ : ℝ := (H.maxDegree : ℝ) with hΔdef
  have hΔ : (H.maxDegree : ℝ) = Δ := rfl
  have hΔp : 0 < Δ := by rw [hΔdef]; exact_mod_cast hΔ0
  set U0 := lowSet H θ Δ with hU0def
  have hdU0 : ∀ w, w ∉ U0 → (1 - θ) * Δ ≤ (H.degree w : ℝ) := fun w hw => not_lowSet hw
  have hc := hc5.one
  have hρ := hc.ρ0
  set a := ρ * Δ with ha
  have hsm := hc5.small
  have hx0 := hc.x00
  have hθ := hc.θ0
  have hu2 := hc.u20
  have hu3 : 0 ≤ u3 := hu2.trans hc5.u2le
  have hu1 : x0 + u3 < 1 := by linarith
  obtain ⟨R2, Sg2, hR12, hI2, hQ2, hsurv2⟩ := prune_seq (H := H) hst2
    (M2 + (e2 H (R1 \ U0) : ℝ)) _ R1 _ _ rfl hI2' hI2'.j2
  have hY2 : ((R2 \ U0).card : ℝ) ≤ u3 * Δ := by
    have j1 := hI2.j1
    have hZ0 : (0 : ℝ) ≤ Z2 H c2 R2 := Nat.cast_nonneg _
    have he := e2_le_sq (H := H) (R1 \ U0)
    have hY10 : (0 : ℝ) ≤ ((R1 \ U0).card : ℝ) := Nat.cast_nonneg _
    have hYsq : ((R1 \ U0).card : ℝ) ^ 2 ≤ (u2 * Δ) ^ 2 := pow_le_pow_left₀ hY10 hY1 2
    have hlin : ρ * Δ * ((R2 \ U0).card : ℝ) ≤ ρ * u3 * Δ ^ 2 := by
      have h3s := hc5.r3s
      have : ρ * Δ * ((R2 \ U0).card : ℝ) ≤ (m3 + u2 ^ 2 / 2) * Δ ^ 2 := by
        have e : (u2 * Δ) ^ 2 = u2 ^ 2 * Δ ^ 2 := by ring
        linarith
      have := mul_le_mul_of_nonneg_right h3s (sq_nonneg Δ)
      linarith
    have hρΔ : 0 < ρ * Δ := by positivity
    have e : ρ * u3 * Δ ^ 2 = ρ * Δ * (u3 * Δ) := by ring
    rw [e] at hlin
    exact le_of_mul_le_mul_left hlin hρΔ
  have hU0R1 : U0 ⊆ R1 := hI2'.sub
  have hd12 : ((R2 \ R1).card : ℝ) ≤ u3 * Δ := by
    have : ((R2 \ R1).card : ℝ) ≤ (R2 \ U0).card := by exact_mod_cast card_sdiff_le_of hU0R1
    linarith
  obtain ⟨x2, y2, z3, hx2R, hy2R, hz3R, d12, d13, d23⟩ := hlab R2 hR12 hd12
  set δ3 := 1 - θ - ρ - x0 - u3 with hδ3
  have hdeg2 : ∀ z : V × Bool, z.1 ∉ R2 → δ3 * Δ ≤ (idegS H c2 R2 z : ℝ) :=
    ideg_bound hst2 hI2.sub hsurv2 hdU0 hU0 hY2
  have hδ3p : 0 < δ3 * Δ := by
    have : (1 : ℝ) / 2 ≤ δ3 := by rw [hδ3]; linarith
    exact mul_pos (by linarith) hΔp
  have hsurvk : ∀ k, (k = c2 x2 ∨ k = c2 y2 ∨ k = c2 z3) → ∃ z, z ∈ cellS c2 R2 k := by
    rintro k (rfl | rfl | rfl)
    · exact ⟨x2, mem_cellS.mpr ⟨hx2R, rfl⟩⟩
    · exact ⟨y2, mem_cellS.mpr ⟨hy2R, rfl⟩⟩
    · exact ⟨z3, mem_cellS.mpr ⟨hz3R, rfl⟩⟩
  refine out_of_state_k (c := c2) {c2 x2, c2 y2, c2 z3} (by
    intro l hl
    simp only [mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact ⟨x2, hx2R, rfl⟩
    · exact ⟨y2, hy2R, rfl⟩
    · exact ⟨z3, hz3R, rfl⟩) (by rw [card_eq_three.mpr ⟨_, _, _, d12, d13, d23, rfl⟩])
    hst2 hΔ hΔp hρ.le hρ.le le_rfl hn hU0 hI2 hsurv2 hY2 hM hsm hu1 ?_
  intro j
  obtain ⟨k, l, hk, hl, hkl, hjk, hjl⟩ := two_others d12 d13 d23 j
  obtain ⟨zk, hzk⟩ := hsurvk k hk
  obtain ⟨zl, hzl⟩ := hsurvk l hl
  have hcj := card_cell_le_two (H := H) (c := c2) R2 hjk hjl hkl hδ3p hdeg2 hzk hzl
  have e : 2 * (3 - 2 * δ3) / 2 = 3 - 2 * δ3 := by ring
  apply balB_auto_units (H := H) R2 j (δ := δ3) (w := 2 * (3 - 2 * δ3)) hΔp
    (fun z hz => hdeg2 z (mem_cellS.mp hz).1) (by linarith) hc5.c31
  rw [e]; exact hc5.c32
theorem sum_flip_map {K K' : Finset (V × Bool)} (hKK : ∀ z, flipE V z ∈ K' ↔ z ∈ K) (f : V × Bool → ℝ) :
    ∑ z ∈ K, f (flipE V z) = ∑ z ∈ K', f z :=
  sum_nbij' (flipE V) (flipE V) (fun a ha => (hKK a).mpr ha)
    (fun a ha => by rw [← hKK, flipE_flipE]; exact ha)
    (fun a _ => flipE_flipE a) (fun a _ => flipE_flipE a) (fun _ _ => rfl)
theorem card_flip_map {K K' : Finset (V × Bool)} (hKK : ∀ z, flipE V z ∈ K' ↔ z ∈ K) :
    K.card = K'.card := by
  have := sum_flip_map (V := V) hKK (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at this
  exact_mod_cast this
variable {I : Type*} [DecidableEq I] {c : V × Bool → I}
set_option maxHeartbeats 4000000 in
theorem two_stage5 {θ ρ x0 τ1 τ2 τP τ3 u2 uP u3 m3 t zs : ℝ}
    (hc5 : ECon5 θ ρ x0 τ1 τ2 τP τ3 u2 uP u3 m3 t zs)
    (hΔ0 : 0 < H.maxDegree) (hn : (Fintype.card V : ℝ) < 3 * H.maxDegree)
    (hU0 : ((lowSet H θ H.maxDegree).card : ℝ) ≤ x0 * H.maxDegree)
    {c1 : V × Bool → Unit × Bool × Bool} {R1 : Finset V} {M2 Sg : ℝ} {zA zB : V × Bool}
    (hst1 : Stab c1) (hI1 : InvA H (lowSet H θ H.maxDegree) (ρ * H.maxDegree) c1 R1 M2 Sg)
    (hsurv1 : ∀ w, w ∉ R1 → (sZ H c1 R1 w : ℝ) ≤ ρ * H.maxDegree)
    (hY1 : ((R1 \ lowSet H θ H.maxDegree).card : ℝ) ≤ u2 * H.maxDegree)
    (hM1 : M2 ≤ 2 * (τ1 / 2) * (H.maxDegree : ℝ) ^ 2)
    (hzAR1 : zA.1 ∉ R1) (hzBR1 : zB.1 ∉ R1) (hlab1 : c1 zA ≠ c1 zB)
    (hflip1 : ∀ z, c1 (flipE V z) = c1 z) :
    (∃ part bip side, OutE H part bip side H.maxDegree θ ρ ρ x0 τ2 (τ1 / 2) u2 ∧ 2 ≤ wcount part bip) ∨
    (∃ part bip side, OutE H part bip side H.maxDegree θ ρ ρ x0 τ3 m3 u3 ∧ 3 ≤ wcount part bip) := by
  classical
  set Δ : ℝ := (H.maxDegree : ℝ) with hΔdef
  have hΔ : (H.maxDegree : ℝ) = Δ := rfl
  have hΔp : 0 < Δ := by rw [hΔdef]; exact_mod_cast hΔ0
  set U0 := lowSet H θ Δ with hU0def
  have hdU0 : ∀ w, w ∉ U0 → (1 - θ) * Δ ≤ (H.degree w : ℝ) := fun w hw => not_lowSet hw
  have hc := hc5.one
  have hρ := hc.ρ0
  have hsm := hc5.small
  have hx0 := hc.x00
  have hθ := hc.θ0
  have hu2 := hc.u20
  have hu3 : 0 ≤ u3 := hu2.trans hc5.u2le
  by_cases hB1 : ∀ i, BalB H (cellS c1 R1 i) (Δ / 4) (τ2 * Δ ^ 2)
  · left
    exact out_of_state_k (c := c1) {c1 zA, c1 zB} (by
      intro l hl
      simp only [mem_insert, mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact ⟨zA, hzAR1, rfl⟩
      · exact ⟨zB, hzBR1, rfl⟩) (by rw [card_pair hlab1]) hst1 hΔ hΔp hρ.le hρ.le le_rfl hn hU0 hI1
      hsurv1 hY1 hM1 (by linarith [hc5.u2le]) (by linarith [hc5.u2le]) hB1
  right
  push Not at hB1
  obtain ⟨i, hi⟩ := hB1
  obtain ⟨S', hS', hS'1, hS'2, hS'3⟩ : ∃ S' ⊆ cellS c1 R1 i, Δ / 4 ≤ (S'.card : ℝ) ∧
      Δ / 4 ≤ ((cellS c1 R1 i \ S').card : ℝ) ∧ (cutC H S' (cellS c1 R1 i \ S') : ℝ) < τ2 * Δ ^ 2 := by
    unfold BalB at hi; push Not at hi; exact hi
  set W := cellS c1 R1 i with hWdef
  have hWm : ∀ z, z ∈ W ↔ z.1 ∉ R1 ∧ c1 z = i := fun z => by rw [hWdef, mem_cellS]
  have hWf : ∀ y, flipE V y ∈ W ↔ y ∈ W := by
    intro y; rw [hWm, hWm, hflip1]; simp
  have hU0R1 : U0 ⊆ R1 := hI1.sub
  set δ2 := 1 - θ - ρ - x0 - u2 with hδ2
  have hdeg1 : ∀ z : V × Bool, z.1 ∉ R1 → δ2 * Δ ≤ (idegS H c1 R1 z : ℝ) :=
    ideg_bound hst1 hU0R1 hsurv1 hdU0 hU0 hY1
  have hδ2h : (1 : ℝ) / 2 ≤ δ2 := by rw [hδ2]; linarith [hc5.u2le]
  have hδ2p : 0 < δ2 * Δ := mul_pos (by linarith) hΔp
  have hu3δ : u3 < δ2 := by linarith [hc5.shore]
  obtain ⟨z0, hz0R, hz0i⟩ : ∃ z0 : V × Bool, z0.1 ∉ R1 ∧ c1 z0 ≠ i := by
    by_cases h : c1 zA = i
    · exact ⟨zB, hzBR1, fun h' => hlab1 (h.trans h'.symm)⟩
    · exact ⟨zA, hzAR1, h⟩
  set Wj := cellS c1 R1 (c1 z0) with hWj
  have hz0c : z0 ∈ Wj := mem_cellS.mpr ⟨hz0R, rfl⟩
  have hcardj := two_delta_le_card (H := H) R1 (c1 z0) hδ2p
    (fun z hz => hdeg1 z (mem_cellS.mp hz).1) hz0c
  have hz3 : ∀ R2 : Finset V, ((R2 \ R1).card : ℝ) ≤ u3 * Δ → ∃ z3 ∈ Wj, z3.1 ∉ R2 := by
    intro R2 hd
    exact exists_surv (R := R1) (R' := R2) Wj (fun z hz => (mem_cellS.mp hz).1) (by linarith [mul_lt_mul_of_pos_right hu3δ hΔp])
  set KA := S'.filter fun z => flipE V z ∈ S' with hKA
  set K10 := S'.filter fun z => ¬ (flipE V z ∈ S') with hK10
  set KB := (W \ S').filter fun z => ¬ (flipE V z ∈ S') with hKB
  set K01 := (W \ S').filter fun z => flipE V z ∈ S' with hK01
  have hS'c : KA.card + K10.card = S'.card := card_filter_add_card_filter_not _
  have hWSc : K01.card + KB.card = (W \ S').card := card_filter_add_card_filter_not _
  have hmA : ∀ z, z ∈ KA ↔ z ∈ S' ∧ flipE V z ∈ S' := fun z => by rw [hKA, mem_filter]
  have hm10 : ∀ z, z ∈ K10 ↔ z ∈ S' ∧ flipE V z ∉ S' := fun z => by rw [hK10, mem_filter]
  have hmB : ∀ z, z ∈ KB ↔ z ∈ W ∧ z ∉ S' ∧ flipE V z ∉ S' := fun z => by
    rw [hKB, mem_filter, mem_sdiff, and_assoc]
  have hm01 : ∀ z, z ∈ K01 ↔ z ∈ W ∧ z ∉ S' ∧ flipE V z ∈ S' := fun z => by
    rw [hK01, mem_filter, mem_sdiff, and_assoc]
  have h1001 : ∀ z, flipE V z ∈ K01 ↔ z ∈ K10 := by
    intro z; rw [hm01, hm10, flipE_flipE, hWf]
    exact ⟨fun ⟨_, h2, h3⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨hS' h1, h2, h1⟩⟩
  have hc1001 : K10.card = K01.card := card_flip_map (V := V) h1001
  have hAinv : ∀ z, flipE V z ∈ KA ↔ z ∈ KA := by intro z; rw [hmA, hmA, flipE_flipE]; tauto
  have hBinv : ∀ z, flipE V z ∈ KB ↔ z ∈ KB := by intro z; rw [hmB, hmB, flipE_flipE, hWf]; tauto
  have hAW : KA ⊆ W := fun z hz => hS' ((hmA z).mp hz).1
  have hBW : KB ⊆ W := fun z hz => ((hmB z).mp hz).1
  have hAB : Disjoint KA KB :=
    disjoint_left.mpr (fun z h1 h2 => ((hmB z).mp h2).2.1 ((hmA z).mp h1).1)
  have hm3 := hc5.hm3
  have hm3Δ := mul_le_mul_of_nonneg_right hm3 (sq_nonneg Δ)
  have hzs2 : 0 ≤ zs ^ 2 * Δ ^ 2 := by positivity
  have hcutS : (cutC H S' (W \ S') : ℝ) < τ2 * Δ ^ 2 := hS'3
  have htuΔ : u3 * Δ < t * Δ := mul_lt_mul_of_pos_right hc5.htu hΔp
  by_cases hbig : 2 * t * Δ ≤ (KA.card : ℝ) ∧ 2 * t * Δ ≤ (KB.card : ℝ)
  ·
    obtain ⟨hA2, hB2⟩ := hbig
    have hBeq : W.filter (fun z => z ∉ S' ∧ flipE V z ∉ S') = KB := by
      ext z; rw [mem_filter, hmB]
    have hsub := cut_submod (H := H) hWf hS'
    rw [← hKA, hBeq] at hsub
    obtain ⟨A', hA'W, hA'inv, hA'cut, hA'1, hA'2⟩ : ∃ A' : Finset (V × Bool), A' ⊆ W ∧
        (∀ z, flipE V z ∈ A' ↔ z ∈ A') ∧ (cutC H A' (W \ A') : ℝ) ≤ cutC H S' (W \ S') ∧
        2 * t * Δ ≤ (A'.card : ℝ) ∧ 2 * t * Δ ≤ ((W \ A').card : ℝ) := by
      by_cases hcmp : cutC H KA (W \ KA) ≤ cutC H KB (W \ KB)
      · refine ⟨KA, hAW, hAinv, ?_, hA2, ?_⟩
        · have : (cutC H KA (W \ KA) : ℝ) ≤ cutC H KB (W \ KB) := by exact_mod_cast hcmp
          linarith
        · have h' : KB ⊆ W \ KA := fun z hz => mem_sdiff.mpr ⟨hBW hz, disjoint_right.mp hAB hz⟩
          have : (KB.card : ℝ) ≤ (W \ KA).card := by exact_mod_cast card_le_card h'
          linarith
      · refine ⟨KB, hBW, hBinv, ?_, hB2, ?_⟩
        · have : (cutC H KB (W \ KB) : ℝ) ≤ cutC H KA (W \ KA) := by
            push Not at hcmp; exact_mod_cast hcmp.le
          linarith
        · have h' : KA ⊆ W \ KB := fun z hz => mem_sdiff.mpr ⟨hAW hz, disjoint_left.mp hAB hz⟩
          have : (KA.card : ℝ) ≤ (W \ KB).card := by exact_mod_cast card_le_card h'
          linarith
    set c2 := refineS c1 A' with hc2
    have hst2 : Stab c2 := stab_refineS hst1 A'
    have n2 := (new_refineS_le (H := H) hst1 R1 i A' hA'W).2 hA'inv
    have hI2' := hI1.refine (K := ((newSet H c1 c2 R1).card : ℝ)) (Z2_le_new (H := H) (c := c1) c2 R1)
    refine finish3 hc5 hΔ0 hn hU0 hst2 hI2' hY1 (by linarith) ?_
    intro R2 hR12 hd
    obtain ⟨x2, hx2A, hx2R⟩ := exists_surv (R := R1) (R' := R2) A'
      (fun z hz => ((hWm z).mp (hA'W hz)).1) (by linarith)
    obtain ⟨y2, hy2A, hy2R⟩ := exists_surv (R := R1) (R' := R2) (W \ A')
      (fun z hz => ((hWm z).mp (mem_sdiff.mp hz).1).1) (by linarith)
    obtain ⟨z3, hz3c, hz3R⟩ := hz3 R2 hd
    have lab2 : ∀ z, c2 z = (c1 z, decide (z ∈ A'), decide (flipE V z ∈ A')) := fun z => rfl
    have hx2i : c1 x2 = i := ((hWm x2).mp (hA'W hx2A)).2
    have hy2i : c1 y2 = i := ((hWm y2).mp (mem_sdiff.mp hy2A).1).2
    have hy2A' : y2 ∉ A' := (mem_sdiff.mp hy2A).2
    have hz3i : c1 z3 = c1 z0 := (mem_cellS.mp hz3c).2
    refine ⟨x2, y2, z3, hx2R, hy2R, hz3R, ?_, ?_, ?_⟩
    · rw [lab2, lab2, decide_eq_true hx2A, decide_eq_false hy2A']; simp
    · rw [lab2, lab2, hx2i, hz3i]; intro h; exact hz0i (Prod.mk.inj h).1.symm
    · rw [lab2, lab2, hy2i, hz3i]; intro h; exact hz0i (Prod.mk.inj h).1.symm
  ·
    have hcase : (KA.card : ℝ) < 2 * t * Δ ∨ (KB.card : ℝ) < 2 * t * Δ := by
      by_contra h
      push Not at h
      exact hbig h
    have hdegW : ∀ z ∈ W, δ2 * Δ ≤ ((W.filter fun y => (cover H).Adj z y).card : ℝ) := by
      intro z hz
      have hzi := ((hWm z).mp hz).2
      have e : (W.filter fun y => (cover H).Adj z y) =
          univ.filter (fun y => y.1 ∉ R1 ∧ (cover H).Adj z y ∧ c1 y = c1 z) := by
        ext y; simp only [mem_filter, mem_univ, true_and, hWm, hzi]; exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, c, b⟩, fun ⟨a, c, b⟩ => ⟨⟨a, b⟩, c⟩⟩
      rw [e]; exact hdeg1 z ((hWm z).mp hz).1
    have hsumW := sum_crossN (H := H) hS'
    have hsplit : ∑ z ∈ W, (crossN H W S' z : ℝ) = ∑ z ∈ KA, (crossN H W S' z : ℝ) +
        ∑ z ∈ K10, (crossN H W S' z : ℝ) + (∑ z ∈ K01, (crossN H W S' z : ℝ) +
        ∑ z ∈ KB, (crossN H W S' z : ℝ)) := by
      rw [← sum_sdiff hS', add_comm, ← sum_filter_add_sum_filter_not S' (fun z => flipE V z ∈ S'),
        ← sum_filter_add_sum_filter_not (W \ S') (fun z => flipE V z ∈ S')]
    have cA := class_cross (H := H) (S := S') (K := KA) hWf (fun z hz => hdegW z (hAW hz)) (by
      intro z hz y hy h1 h2; rw [hmA] at hz ⊢; exact ⟨h1.mpr hz.1, h2.mpr hz.2⟩)
    rw [sum_add_distrib, sum_flip_map (V := V) hAinv (fun z => (crossN H W S' z : ℝ))] at cA
    have cB := class_cross (H := H) (S := S') (K := KB) hWf (fun z hz => hdegW z (hBW hz)) (by
      intro z hz y hy h1 h2; rw [hmB] at hz ⊢
      exact ⟨hy, fun h => hz.2.1 (h1.mp h), fun h => hz.2.2 (h2.mp h)⟩)
    rw [sum_add_distrib, sum_flip_map (V := V) hBinv (fun z => (crossN H W S' z : ℝ))] at cB
    have h10W : K10 ⊆ W := fun z hz => hS' ((hm10 z).mp hz).1
    have cC := class_cross (H := H) (S := S') (K := K10) hWf (fun z hz => hdegW z (h10W hz)) (by
      intro z hz y hy h1 h2; rw [hm10] at hz ⊢
      exact ⟨h1.mpr hz.1, fun h => hz.2 (h2.mp h)⟩)
    rw [sum_add_distrib, sum_flip_map (V := V) h1001 (fun z => (crossN H W S' z : ℝ))] at cC
    have n0 : ∀ K : Finset (V × Bool), 0 ≤ ∑ z ∈ K, (crossN H W S' z : ℝ) :=
      fun K => sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hS'c' : (KA.card : ℝ) + K10.card = S'.card := by exact_mod_cast hS'c
    have hWSc' : (K01.card : ℝ) + KB.card = (W \ S').card := by exact_mod_cast hWSc
    have hc1001' : (K10.card : ℝ) = K01.card := by exact_mod_cast hc1001
    have hWcard : ((W \ S').card : ℝ) + S'.card = W.card := by
      exact_mod_cast card_sdiff_add_card_eq_card hS'
    have hdisj : Disjoint W Wj := disjoint_left.mpr (fun z h1 h2 =>
      hz0i (((mem_cellS.mp h2).2).symm.trans ((hWm z).mp h1).2))
    have htot : ((W ∪ Wj).card : ℝ) ≤ 2 * Fintype.card V := by
      have := card_le_univ (W ∪ Wj)
      rw [Fintype.card_prod, Fintype.card_bool, mul_comm] at this
      exact_mod_cast this
    rw [card_union_of_disjoint hdisj] at htot
    push_cast at htot
    have hsmall := round_numΔ (Δ := Δ) (δ := δ2) (KA := KA.card) (KB := KB.card) (D := K10.card)
      (XA := ∑ z ∈ KA, (crossN H W S' z : ℝ)) (XB := ∑ z ∈ KB, (crossN H W S' z : ℝ))
      (XC := ∑ z ∈ K10, (crossN H W S' z : ℝ) + ∑ z ∈ K01, (crossN H W S' z : ℝ))
      hΔp hc5.hzs hc5.h3z hc5.htz hc5.hymin hc5.hcU (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (n0 _) (by linarith) (n0 _) (by linarith) (by linarith [n0 K10, n0 K01]) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) hcase
    have hr := round_new (H := H) hflip1 R1 i hS'
    rw [← hWdef] at hr
    have eA : KA = (univ : Finset (V × Bool)).filter
        (fun z => (fun w => (w, false) ∈ S' ∧ (w, true) ∈ S') z.1) := by
      ext ⟨x, b⟩; rw [hmA]; cases b <;> simp [and_comm]
    have eB : KB = (univ : Finset (V × Bool)).filter
        (fun z => (fun w => (w, false) ∈ W ∧ (w, false) ∉ S' ∧ (w, true) ∉ S') z.1) := by
      ext ⟨x, b⟩; rw [hmB]
      cases b
      · simp
      · have := hWf (x, true); simp only [flipE_apply, Bool.not_true] at this
        simp [this]; exact fun _ => and_comm
    have cA2 := card_filter_fst (V := V) (fun w => (w, false) ∈ S' ∧ (w, true) ∈ S')
    have cB2 := card_filter_fst (V := V) (fun w => (w, false) ∈ W ∧ (w, false) ∉ S' ∧ (w, true) ∉ S')
    rw [← eA] at cA2
    rw [← eB] at cB2
    have cA3 : (KA.card : ℝ) = 2 * (univ.filter fun w => (w, false) ∈ S' ∧ (w, true) ∈ S').card := by
      exact_mod_cast cA2
    have cB3 : (KB.card : ℝ) = 2 * (univ.filter fun w =>
        (w, false) ∈ W ∧ (w, false) ∉ S' ∧ (w, true) ∉ S').card := by exact_mod_cast cB2
    have hKA0 : (0 : ℝ) ≤ KA.card := Nat.cast_nonneg _
    have hKB0 : (0 : ℝ) ≤ KB.card := Nat.cast_nonneg _
    have hsq : ((KA.card : ℝ) + KB.card) ^ 2 < (2 * zs * Δ) ^ 2 := by
      have := add_nonneg hKA0 hKB0
      exact pow_lt_pow_left₀ hsmall this (by norm_num)
    have hNsum : ((newSet H c1 (refineS c1 (roundS W S' false)) R1).card : ℝ) +
        (newSet H c1 (refineS c1 (roundS W S' true)) R1).card < 2 * (τ2 * Δ ^ 2 + zs ^ 2 * Δ ^ 2) := by
      have hsq' := hsq
      have hAB0 := mul_nonneg hKA0 hKB0
      rw [cA3, cB3] at hsq' hAB0
      linarith
    obtain ⟨o, ho⟩ : ∃ o : Bool,
        ((newSet H c1 (refineS c1 (roundS W S' o)) R1).card : ℝ) < τ2 * Δ ^ 2 + zs ^ 2 * Δ ^ 2 := by
      by_cases hle : ((newSet H c1 (refineS c1 (roundS W S' false)) R1).card : ℝ) ≤
          (newSet H c1 (refineS c1 (roundS W S' true)) R1).card
      · exact ⟨false, by linarith⟩
      · exact ⟨true, by push Not at hle; linarith⟩
    set c2 := refineS c1 (roundS W S' o) with hc2
    have hst2 : Stab c2 := stab_refineS hst1 _
    have hI2' := hI1.refine (K := ((newSet H c1 c2 R1).card : ℝ)) (Z2_le_new (H := H) (c := c1) c2 R1)
    refine finish3 hc5 hΔ0 hn hU0 hst2 hI2' hY1 (by linarith) ?_
    intro R2 hR12 hd
    have hWbig : 2 * ((R2 \ R1).card : ℝ) < W.card := by linarith [mul_lt_mul_of_pos_right hc5.shore hΔp]
    obtain ⟨x, hxW, hxR⟩ := exists_surv (R := R1) (R' := R2) W
      (fun z hz => ((hWm z).mp hz).1) hWbig
    obtain ⟨z3, hz3c, hz3R⟩ := hz3 R2 hd
    have hxi : c1 x = i := ((hWm x).mp hxW).2
    have hz3i : c1 z3 = c1 z0 := (mem_cellS.mp hz3c).2
    have lab2 : ∀ z, c2 z = (c1 z, decide (z ∈ roundS W S' o), decide (flipE V z ∈ roundS W S' o)) :=
      fun z => rfl
    have hxor := roundS_xor hWf o (S := S') hxW
    refine ⟨x, flipE V x, z3, hxR, by simpa using hxR, hz3R, ?_, ?_, ?_⟩
    · rw [lab2, lab2]; intro h
      have h2 := congrArg (fun p => p.2.1) h
      simp only [decide_eq_decide] at h2
      exact iff_not_self (h2.symm.trans hxor)
    · rw [lab2, lab2, hxi, hz3i]; intro h; exact hz0i (Prod.mk.inj h).1.symm
    · rw [lab2, lab2, hflip1, hxi, hz3i]; intro h; exact hz0i (Prod.mk.inj h).1.symm
theorem partitionE5 {θ ρ x0 τ1 τ2 τP τ3 u2 uP u3 m3 t zs : ℝ}
    (hc5 : ECon5 θ ρ x0 τ1 τ2 τP τ3 u2 uP u3 m3 t zs)
    (hΔ0 : 0 < H.maxDegree) (hn : (Fintype.card V : ℝ) < 3 * H.maxDegree)
    (hU0 : ((lowSet H θ H.maxDegree).card : ℝ) ≤ x0 * H.maxDegree) :
    (∃ part bip side, OutE H part bip side H.maxDegree θ 0 ρ x0 τ1 0 0) ∨
    (∃ part bip side, OutE H part bip side H.maxDegree θ ρ ρ x0 τ2 (τ1 / 2) u2 ∧ 2 ≤ wcount part bip) ∨
    (∃ part bip side, OutE H part bip side H.maxDegree θ ρ ρ x0 τP τ1 uP ∧ 2 ≤ wcount part bip) ∨
    (∃ part bip side, OutE H part bip side H.maxDegree θ ρ ρ x0 τ3 m3 u3 ∧ 3 ≤ wcount part bip) := by
  rcases stage_one hc5.one hΔ0 hn hU0 with h | h |
    ⟨c1, R1, M2, Sg, zA, zB, hst1, hI1, hsurv1, hY1, hM1, hzA, hzB, hlab1, -, hflip⟩
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))
  · rcases two_stage5 hc5 hΔ0 hn hU0 hst1 hI1 hsurv1 hY1 hM1 hzA hzB hlab1 hflip with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
end Main5
def PartitionThmEw5 (θ ρ x0 τ1 τ2 τP τ3 u2 uP u3 m3 : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
    0 < H.maxDegree → (Fintype.card V : ℝ) < 3 * H.maxDegree →
    ((lowSet H θ H.maxDegree).card : ℝ) ≤ x0 * H.maxDegree →
    (∃ part bip side, OutE H part bip side H.maxDegree θ 0 ρ x0 τ1 0 0) ∨
    (∃ part bip side, OutE H part bip side H.maxDegree θ ρ ρ x0 τ2 (τ1 / 2) u2 ∧ 2 ≤ wcount part bip) ∨
    (∃ part bip side, OutE H part bip side H.maxDegree θ ρ ρ x0 τP τ1 uP ∧ 2 ≤ wcount part bip) ∨
    (∃ part bip side, OutE H part bip side H.maxDegree θ ρ ρ x0 τ3 m3 u3 ∧ 3 ≤ wcount part bip)
theorem partitionThmEw5 {θ ρ x0 τ1 τ2 τP τ3 u2 uP u3 m3 t zs : ℝ}
    (hc5 : ECon5 θ ρ x0 τ1 τ2 τP τ3 u2 uP u3 m3 t zs) :
    PartitionThmEw5 θ ρ x0 τ1 τ2 τP τ3 u2 uP u3 m3 :=
  fun _ _ _ _ _ hΔ0 hn hU0 => partitionE5 hc5 hΔ0 hn hU0
end EPart
end OverfullExplicit.Partition
end
section
namespace OverfullExplicit.AsmWrap.Assembly
open SimpleGraph
open OverfullExplicit.Leaves.B1.B1 (Cov)
open OverfullExplicit.Partition.EPart (OutE lowSet θk x0k lowSet_card_le)
structure EConsts5 (N0 k Δ₁ N : ℕ) (ρ τ1 τ2 τP τ3 u2 uP u3 m3 uR lR eR : ℝ)
    (δ γ : Fin 4 → ℝ) : Prop where
  k0 : 0 < k
  N0Δ₁ : 3 * Δ₁ ≤ N0
  N0N : 3 * 2 ^ N ≤ N0
  hl1 : 1 ≤ lR * (Δ₁ : ℝ)
  b0 : BrOK (3 * θk k) (θk k) 0 ρ (x0k k) 0 0 uR lR eR (δ 0) (γ 0) (2 ^ N)
  b1 : BrOK (3 * θk k) (θk k) ρ ρ (x0k k) (τ1 / 2) u2 uR lR eR (δ 1) (γ 1) (2 ^ N)
  b2 : BrOK (3 * θk k) (θk k) ρ ρ (x0k k) τ1 uP uR lR eR (δ 2) (γ 2) (2 ^ N)
  b3 : BrOK (3 * θk k) (θk k) ρ ρ (x0k k) m3 u3 uR lR eR (δ 3) (γ 3) (2 ^ N)
end OverfullExplicit.AsmWrap.Assembly
end
section
open OverfullExplicit
namespace OverfullExplicit.Final
open OverfullExplicit.AsmWrap in
theorem hB : Assembly.BalanceThm := OverfullExplicit.Leaves.B1.B1.main
end OverfullExplicit.Final
end

namespace OMATail
open OverfullExplicit.AsmWrap.Assembly
open OverfullExplicit.Partition.EPart (OutE lowSet θk x0k lowSet_card_le partitionThmEw5)

/-- G2 + G3 (`stepG23_E5c`) with the Cao–Chen facts given for the graph at hand. -/
theorem stepG23' {k Δ₁ N : ℕ} {ρ τ1 τ2 τP τ3 u2 uP u3 m3 uR lR eR : ℝ} {δ γ s : Fin 4 → ℝ}
    (hP : OverfullExplicit.Partition.EPart.PartitionThmEw5 (θk k) ρ (x0k k) τ1 τ2 τP τ3 u2 uP u3 m3)
    (hR : OverfullExplicit.Leaves.RepairA.RepairRect uR lR eR Δ₁) (hB : BalanceThm)
    (hPal : ∀ b : Fin 4, PalTolEs N (δ b) (brτ τ1 τ2 τP τ3 b) (γ b) (s b))
    (hK : EConsts5 (3 * 2 ^ N) k Δ₁ N ρ τ1 τ2 τP τ3 u2 uP u3 m3 uR lR eR δ γ)
    (hC : ∀ b : Fin 4, CovOK (δ b) (γ b) (s b) (brk b))
    {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (hΔ₁ : Δ₁ ≤ H.maxDegree) (hNΔ : 2 ^ N ≤ H.maxDegree) (hm : Fintype.card W < 3 * H.maxDegree)
    (hnc : ¬ Colourable H H.maxDegree)
    (hmin : ∀ e ∈ H.edgeSet, Colourable (H.deleteEdges {e}) H.maxDegree)
    (hfeas : ∀ X : Finset W, Odd X.card →
      ((X ×ˢ X).filter (fun p => H.Adj p.1 p.2)).card ≤ H.maxDegree * (X.card - 1))
    (hS : (k : ℝ) * ∑ v, ((H.maxDegree : ℝ) - H.degree v) ≤ (Fintype.card W : ℝ) * H.maxDegree)
    (hX : (((Finset.univ.filter fun v => (H.degree v : ℝ) < (1 - 1 / (8 * (k : ℝ))) * H.maxDegree).card : ℕ) : ℝ) ≤
      13 / (15 * (k : ℝ)) * Fintype.card W) : False := by
  have hΔ0 : 0 < H.maxDegree := lt_of_lt_of_le (by positivity) hNΔ
  have hmr : (Fintype.card W : ℝ) < 3 * H.maxDegree := by exact_mod_cast hm
  have hθ : 0 ≤ θk k := by unfold θk; positivity
  have hlow := lowSet_card_le hK.k0 hmr hX
  have finish : ∀ (b : Fin 4) {part : W → Option (Fin 5)} {bip : Fin 5 → Bool} {side : W → Bool}
      {σ m u : ℝ}, OutE H part bip side H.maxDegree (θk k) σ ρ (x0k k) (brτ τ1 τ2 τP τ3 b) m u →
      BrOK (3 * θk k) (θk k) σ ρ (x0k k) m u uR lR eR (δ b) (γ b) (2 ^ N) →
      brk b ≤ OverfullExplicit.Partition.EPart.wcount part bip → False := by
    intro b part bip side σ m u hO hb hcnt
    obtain ⟨gp, hr, pk, hpart, hbipe⟩ :=
      goodPart_of_outE4 (N := N) hO hθ (by exact_mod_cast hb) hΔ0 hm hΔ₁ hK.hl1 hNΔ
    obtain ⟨g, hg⟩ := boundary_stepE hR hB H hm hmin hfeas gp hr
    exact hnc (glue_stepEs (hPal b) H gp pk
      (covP_of_count gp pk (brk b) (hC b) (by rw [hpart, hbipe]; exact hcnt)) g hg)
  have hone : ∀ (part : W → Option (Fin 5)) (bip : Fin 5 → Bool), (∃ v, part v ≠ none) →
      1 ≤ OverfullExplicit.Partition.EPart.wcount part bip := by
    intro part bip ⟨v, hv⟩
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hv
    unfold OverfullExplicit.Partition.EPart.wcount
    have hmem : i ∈ Finset.univ.filter (fun i : Fin 5 => ∃ v, part v = some i) := by
      simp; exact ⟨v, hi⟩
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => Nat.zero_le _) hmem)
    split_ifs <;> norm_num
  rcases hP W H hΔ0 hmr hlow with ⟨p, bp, _, h⟩ | ⟨_, _, _, h, hc⟩ | ⟨_, _, _, h, hc⟩ | ⟨_, _, _, h, hc⟩
  · exact finish 0 h hK.b0 (hone p bp h.hne)
  · exact finish 1 h hK.b1 hc
  · exact finish 2 h hK.b2 hc
  · exact finish 3 h hK.b3 hc

/-- the branch tolerances (rounded up) -/
noncomputable def δQ : Fin 4 → ℝ := ![1.3e-6, 0.1156, 0.1162, 0.1506]
noncomputable def γQ : Fin 4 → ℝ := ![1.6e-6, 5.48e-4, 1.1e-3, 0.0355]
noncomputable def sQ : Fin 4 → ℝ := ![6, 4.002, 4.003, 2.168]

theorem econ_Q : OverfullExplicit.Partition.EPart.ECon5 (θk 2100000) (23 / 200) (x0k 2100000) (125 / 10 ^ 6)
    (772 / 10 ^ 5) (17 / 100) (17 / 100) (546 / 10 ^ 6) (11 / 10 ^ 4) (355 / 10 ^ 4) (40815 / 10 ^ 7) (2 / 25)
    (1783 / 10 ^ 5) := by
  unfold θk x0k
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> norm_num
  all_goals norm_num

theorem econsts_Q :
    EConsts5 (3 * 2 ^ 97) 2100000 (3 * 2 ^ 94) 97 (23 / 200) (125 / 10 ^ 6) (772 / 10 ^ 5) (17 / 100) (17 / 100)
      (546 / 10 ^ 6) (11 / 10 ^ 4) (355 / 10 ^ 4) (40815 / 10 ^ 7) 0.036 0.151 0.036 δQ γQ := by
  have hP : (0 : ℝ) < 2 ^ 97 := by positivity
  refine ⟨by norm_num, by norm_num, le_rfl, by norm_num, ?_, ?_, ?_, ?_⟩
  all_goals
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hP, ?_⟩
    all_goals
      try simp only [δQ, γQ, cE, θk, x0k, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Nat.cast_pow, Nat.cast_ofNat]
      norm_num

theorem covok_Q (b : Fin 4) : CovOK (δQ b) (γQ b) (sQ b) (brk b) := by
  fin_cases b <;>
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [δQ, γQ, sQ, brk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Nat.cast_pow, Nat.cast_ofNat,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    norm_num


open OverfullExplicit.Palette.Cut in
theorem palQ (hPal : OMA.R_wp_overfull_conjecture_R3_H1_R1_H2_R1.H2) (b : Fin 4) :
    PalTolEs 97 (δQ b) (brτ (125 / 10 ^ 6) (772 / 10 ^ 5) (17 / 100) (17 / 100) b) (γQ b) (sQ b) := by
  intro V _ _ G _ Δ P bip side hN hV3 hbip hcut hW hP hcol
  have hC : CovW bip side = Finset.univ.filter fun p : V × Bool => bip → p.2 = side p.1 := by
    ext p; simp [CovW]
  have key := hPal b V G Δ P bip side hN hV3 hbip
  fin_cases b <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, δQ, γQ, sQ, brτ] at key hW hP hcol hcut ⊢
    obtain ⟨f, ⟨h1, h2⟩, h3⟩ := key (fun X hX k1 k2 => by
        have := hcut X (by rw [hC]; exact hX) k1 (by
          convert k2 using 3
          ext p; simp [CovW])
        unfold eC CovAdj at this
        convert this using 3
        all_goals first | (ext p; simp [CovW]; done) | norm_num) (by rw [← hC]; norm_num at hW ⊢; exact hW) (fun v => by norm_num at hP ⊢; exact hP v)
      (fun c => by
        have := hcol c
        cases bip
        · norm_num at this ⊢; exact this
        · simp only [if_true] at this ⊢
          refine ⟨this.1, fun s => ?_⟩
          cases s
          · norm_num at this ⊢; exact this.2.2
          · norm_num at this ⊢; exact this.2.1)
    exact ⟨f, h1, h2, h3⟩

end OMATail

open OMATail OverfullExplicit.AsmWrap.Assembly in
theorem OMA.solution : OMA.R_wp_overfull_conjecture_R3_H1_R1_H2_R1.H3 := by
  intro hRep hPal W _ H _ D n h97 hm hmin hfeas hS hX
  classical
  have hR : OverfullExplicit.Leaves.RepairA.RepairRect 0.036 0.151 0.036 (3 * 2 ^ 94) := by
    intro Δ hΔ W' _ J _ a p col cov good h1 h2 h3 h4 h5 h6 hn h7 h8
    exact hRep Δ hΔ W' J a p (fun x y hxy => by
        rcases h1 x y hxy with h | h | h
        · exact Or.inl h
        · by_cases hx : a x = none
          · exact Or.inl hx
          · exact Or.inr (fun e => hx (e.trans h))
        · exact Or.inr h) h2 h3 h4 h5 h6 hn (fun S I r hSI hp => by
        intro d
        split_ifs with hr
        · subst hr; exact h7 S I hSI hp
        · have h0 : r = 0 := by omega
          subst h0; exact h8 S I hSI hp)
  by_contra hno
  have e1 : (1 : ℝ) - 1 / (8 * ((2100000 : ℕ) : ℝ)) = 1 - 1 / 16800000 := by norm_num
  have e2 : (13 : ℝ) / (15 * ((2100000 : ℕ) : ℝ)) = 13 / 31500000 := by norm_num
  exact stepG23' (k := 2100000) (N := 97) (OverfullExplicit.Partition.EPart.partitionThmEw5 econ_Q) hR OverfullExplicit.Final.hB (palQ hPal)
    econsts_Q covok_Q H (by omega) h97 hm (fun ⟨f, hf⟩ => hno ⟨f, hf⟩) (fun e he => hmin e he) hfeas
    (by push_cast; exact hS) (by rw [e1, e2]; exact hX)
