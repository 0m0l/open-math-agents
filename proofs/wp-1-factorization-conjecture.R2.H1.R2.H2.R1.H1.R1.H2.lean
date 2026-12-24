import OMAReductions.R_wp_1_factorization_conjecture_R2_H1_R2_H2_R1_H1_R1
import Mathlib
/-! Proof of hole `H2` of the reduction `wp-1-factorization-conjecture.R2.H1.R2.H2.R1.H1.R1` (merged on main). -/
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
namespace OverfullExplicit.Palette
open Finset
open scoped Classical
noncomputable section
namespace T8
section S5
variable {V E : Type} [Fintype E]
end S5
section LiftOrd
variable {V : Type} [Fintype V] {Δ : ℕ}
end LiftOrd
section S3
variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
lemma card_edges_in {Z : Type} [DecidableEq Z] (g : E → Z) (d : ℕ) (hg : ∀ z, #(univ.filter fun e => g e = z) = d)
    (S : Finset Z) : #(univ.filter fun e => g e ∈ S) = d * #S := by
  rw [card_eq_sum_card_fiberwise (f := g) (s := univ.filter fun e => g e ∈ S) (t := S)
    (fun e he => by simpa using he)]
  rw [sum_congr rfl (fun z hz => show #((univ.filter fun e => g e ∈ S).filter fun e => g e = z) = d from by
    rw [← hg z]; congr 1; ext e; simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hz, h⟩)]
  simp [mul_comm]
lemma perfect_matching (l : E → X) (r : E → Y) (d : ℕ) (hd : 0 < d)
    (hX : Fintype.card X = Fintype.card Y)
    (hl : ∀ x, #(univ.filter fun e => l e = x) = d) (hr : ∀ y, #(univ.filter fun e => r e = y) = d) :
    ∃ M : Finset E, (∀ x, #(M.filter fun e => l e = x) = 1) ∧
      (∀ y, #(M.filter fun e => r e = y) = 1) := by
  let N : X → Finset Y := fun x => univ.filter fun y => ∃ e, l e = x ∧ r e = y
  have hall : ∀ S : Finset X, #S ≤ #(S.biUnion N) := by
    intro S
    have h1 := card_edges_in l d hl S
    have h2 := card_edges_in r d hr (S.biUnion N)
    have h3 : #(univ.filter fun e => l e ∈ S) ≤ #(univ.filter fun e => r e ∈ S.biUnion N) := by
      apply card_le_card
      intro e he
      simp only [mem_filter, mem_univ, true_and, mem_biUnion] at he ⊢
      exact ⟨l e, he, by simp [N]; exact ⟨e, rfl, rfl⟩⟩
    rw [h1, h2] at h3
    exact Nat.le_of_mul_le_mul_left h3 hd
  obtain ⟨f, hinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective N).1 hall
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hX⟩
  have hex : ∀ x, ∃ e, l e = x ∧ r e = f x := fun x => by
    have := hf x; simp only [N, mem_filter, mem_univ, true_and] at this; exact this
  choose e he1 he2 using hex
  refine ⟨univ.image e, fun x => ?_, fun y => ?_⟩
  · rw [card_eq_one]
    refine ⟨e x, ?_⟩
    ext e'
    simp only [mem_filter, mem_image, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨⟨x', rfl⟩, h⟩
      rw [he1] at h; rw [h]
    · rintro rfl; exact ⟨⟨x, rfl⟩, he1 x⟩
  · obtain ⟨x0, hx0⟩ := hbij.2 y
    rw [card_eq_one]
    refine ⟨e x0, ?_⟩
    ext e'
    simp only [mem_filter, mem_image, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨⟨x', rfl⟩, h⟩
      rw [he2, ← hx0] at h
      rw [hinj h]
    · rintro rfl; exact ⟨⟨x0, rfl⟩, by rw [he2, hx0]⟩
lemma subtype_card {E : Type} [Fintype E] (Q P : E → Prop) :
    #(univ.filter fun e' : {e // Q e} => P e'.1) = #(univ.filter fun e => Q e ∧ P e) := by
  refine card_bij (fun e' _ => e'.1) ?_ ?_ ?_
  · intro e' he; simp only [mem_filter, mem_univ, true_and] at he ⊢; exact ⟨e'.2, he⟩
  · intro a _ b _ h; exact Subtype.ext h
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    exact ⟨⟨e, he.1⟩, by simpa using he.2, rfl⟩
lemma deg_sub {Z : Type} [Fintype Z] {E : Type} [Fintype E] (g : E → Z) (M : Finset E) (x : Z) (d : ℕ)
    (h1 : #(M.filter fun e => g e = x) = 1) (hd : #(univ.filter fun e => g e = x) = d + 1) :
    #(univ.filter fun e' : {e // e ∉ M} => g e'.1 = x) = d := by
  rw [show #(univ.filter fun e' : {e // e ∉ M} => g e'.1 = x) =
      #(univ.filter fun e => e ∉ M ∧ g e = x) from by
    convert subtype_card (fun e => e ∉ M) (fun e => g e = x)]
  have := card_filter_add_card_filter_not (s := univ.filter fun e => g e = x) (fun e => e ∈ M)
  rw [filter_filter, filter_filter] at this
  have e1 : (univ.filter fun e => g e = x ∧ e ∈ M) = M.filter fun e => g e = x := by
    ext e; simp only [mem_filter, mem_univ, true_and]; tauto
  have e2 : (univ.filter fun e => g e = x ∧ ¬ e ∈ M) = univ.filter fun e => e ∉ M ∧ g e = x := by
    ext e; simp only [mem_filter, mem_univ, true_and]; tauto
  rw [e1, e2, hd, h1] at this
  omega
theorem regular_col : ∀ (k : ℕ) (X Y E : Type) [Fintype X] [Fintype Y] [Fintype E] (l : E → X) (r : E → Y),
    Fintype.card X = Fintype.card Y → (∀ x, #(univ.filter fun e => l e = x) = k) →
    (∀ y, #(univ.filter fun e => r e = y) = k) →
    ∃ col : E → Fin k, ∀ e e', e ≠ e' → col e = col e' → l e ≠ l e' ∧ r e ≠ r e' := by
  intro k
  induction k with
  | zero =>
    intro X Y E _ _ _ l r hX hl hr
    have hE : ∀ e : E, False := fun e => by
      have h := hl (l e)
      have : e ∈ univ.filter fun e' => l e' = l e := by simp
      rw [card_eq_zero] at h
      simp [h] at this
    exact ⟨fun e => (hE e).elim, fun e => (hE e).elim⟩
  | succ k ih =>
    intro X Y E _ _ _ l r hX hl hr
    obtain ⟨M, hM1, hM2⟩ := perfect_matching l r (k + 1) (by omega) hX hl hr
    obtain ⟨col', hcol'⟩ := ih X Y {e : E // e ∉ M} (fun e' => l e'.1) (fun e' => r e'.1) hX
      (fun x => deg_sub l M x k (hM1 x) (hl x)) (fun y => deg_sub r M y k (hM2 y) (hr y))
    refine ⟨fun e => if h : e ∈ M then Fin.last k else Fin.castSucc (col' ⟨e, h⟩), ?_⟩
    intro e e' hne hcol
    by_cases h1 : e ∈ M <;> by_cases h2 : e' ∈ M
    · constructor
      · intro hl'
        have := hM1 (l e)
        rw [card_eq_one] at this
        obtain ⟨a, ha⟩ := this
        have ea : e ∈ M.filter fun z => l z = l e := by simp [h1]
        have eb : e' ∈ M.filter fun z => l z = l e := by simp [h2, ← hl']
        rw [ha] at ea eb
        exact hne ((mem_singleton.1 ea).trans (mem_singleton.1 eb).symm)
      · intro hr'
        have := hM2 (r e)
        rw [card_eq_one] at this
        obtain ⟨a, ha⟩ := this
        have ea : e ∈ M.filter fun z => r z = r e := by simp [h1]
        have eb : e' ∈ M.filter fun z => r z = r e := by simp [h2, ← hr']
        rw [ha] at ea eb
        exact hne ((mem_singleton.1 ea).trans (mem_singleton.1 eb).symm)
    · simp [h1, h2] at hcol <;> exact absurd hcol (Fin.castSucc_lt_last _).ne'
    · simp [h1, h2] at hcol <;> exact absurd hcol (Fin.castSucc_lt_last _).ne
    · simp only [h1, h2, dif_neg, not_false_eq_true] at hcol
      have := hcol' ⟨e, h1⟩ ⟨e', h2⟩ (fun h => hne (congrArg Subtype.val h)) (Fin.castSucc_injective _ hcol)
      exact this
lemma card_sigma_fst {α : Type} [Fintype α] (m : α → ℕ) (a : α) :
    #(univ.filter fun p : (Σ x, Fin (m x)) => p.1 = a) = m a := by
  rw [card_filter]
  rw [Fintype.sum_sigma]
  simp only [sum_boole, Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
  simp
theorem s3_edge_colouring {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    (l : E → X) (r : E → Y) (k : ℕ)
    (hl : ∀ x, #(univ.filter fun e => l e = x) ≤ k) (hr : ∀ y, #(univ.filter fun e => r e = y) ≤ k) :
    ∃ col : E → Fin k, ∀ e e', e ≠ e' → col e = col e' → l e ≠ l e' ∧ r e ≠ r e' := by
  obtain ⟨dX, hdX⟩ : ∃ dX : X → ℕ, ∀ x, dX x = #(univ.filter fun e => l e = x) := ⟨_, fun _ => rfl⟩
  obtain ⟨dY, hdY⟩ : ∃ dY : Y → ℕ, ∀ y, dY y = #(univ.filter fun e => r e = y) := ⟨_, fun _ => rfl⟩
  let l' : (E ⊕ E ⊕ (Σ x : X, Fin (k - dX x)) ⊕ (Σ y : Y, Fin (k - dY y))) → X ⊕ Y := fun e' => match e' with
    | .inl e => .inl (l e)
    | .inr (.inl e) => .inr (r e)
    | .inr (.inr (.inl p)) => .inl p.1
    | .inr (.inr (.inr p)) => .inr p.1
  let r' : (E ⊕ E ⊕ (Σ x : X, Fin (k - dX x)) ⊕ (Σ y : Y, Fin (k - dY y))) → Y ⊕ X := fun e' => match e' with
    | .inl e => .inl (r e)
    | .inr (.inl e) => .inr (l e)
    | .inr (.inr (.inl p)) => .inr p.1
    | .inr (.inr (.inr p)) => .inl p.1
  have hcard : Fintype.card (X ⊕ Y) = Fintype.card (Y ⊕ X) := by simp [add_comm]
  have hx : ∀ x, dX x ≤ k := fun x => by rw [hdX]; exact hl x
  have hy : ∀ y, dY y ≤ k := fun y => by rw [hdY]; exact hr y
  have hl' : ∀ v, #(univ.filter fun e' => l' e' = v) = k := by
    rintro (x | y)
    · simp only [card_filter, Fintype.sum_sum_type, l']
      simp
      rw [card_sigma_fst, ← hdX x]; have := hx x; omega
    · simp only [card_filter, Fintype.sum_sum_type, l']
      simp
      rw [card_sigma_fst, ← hdY y]; have := hy y; omega
  have hr' : ∀ v, #(univ.filter fun e' => r' e' = v) = k := by
    rintro (y | x)
    · simp only [card_filter, Fintype.sum_sum_type, r']
      simp
      rw [card_sigma_fst, ← hdY y]; have := hy y; omega
    · simp only [card_filter, Fintype.sum_sum_type, r']
      simp
      rw [card_sigma_fst, ← hdX x]; have := hx x; omega
  obtain ⟨col, hcol⟩ := regular_col k _ _ (E ⊕ E ⊕ (Σ x : X, Fin (k - dX x)) ⊕ (Σ y : Y, Fin (k - dY y))) l' r' hcard (fun x => by convert hl' x) (fun y => by convert hr' y)
  refine ⟨fun e => col (.inl e), fun e e' hne hc => ?_⟩
  have := hcol (.inl e) (.inl e') (fun h => hne (Sum.inl_injective h)) hc
  simpa [l', r'] using this
end S3
end T8
end
end OverfullExplicit.Palette
end
section
namespace OverfullExplicit.Leaves.Konig
open Finset
open scoped Classical
theorem bounded_bipartite_colouring {L R E : Type} [Fintype L] [Fintype R] [Fintype E]
    (l : E → L) (r : E → R) (d : ℕ)
    (hl : ∀ x, (univ.filter fun e => l e = x).card ≤ d)
    (hr : ∀ y, (univ.filter fun e => r e = y).card ≤ d) :
    ∃ col : E → Fin d, (∀ x, Set.InjOn col {e | l e = x}) ∧ (∀ y, Set.InjOn col {e | r e = y}) := by
  obtain ⟨col, hcol⟩ := OverfullExplicit.Palette.T8.s3_edge_colouring l r d
    (fun x => hl x) (fun y => hr y)
  refine ⟨col, fun x e he e' he' hc => ?_, fun y e he e' he' hc => ?_⟩
  · by_contra hne
    exact (hcol e e' hne hc).1 (he.trans he'.symm)
  · by_contra hne
    exact (hcol e e' hne hc).2 (he.trans he'.symm)
end OverfullExplicit.Leaves.Konig
end
section
namespace OverfullExplicit.Leaves.Repair
namespace Bal
open Finset Classical
def exc (N : Fin 4 → Fin 4 → ℕ) (x : Fin 4) : ℤ := ∑ y, ((N x y : ℤ) - N y x)
def arc (a x : Fin 4) : Fin 4 → Fin 4 → ℕ := fun y z => if y = a ∧ z = x then 1 else 0
lemma exc_add (N G : Fin 4 → Fin 4 → ℕ) (x : Fin 4) :
    exc (fun y z => N y z + G y z) x = exc N x + exc G x := by
  unfold exc; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro y _; push_cast; ring
lemma exc_sub (N G : Fin 4 → Fin 4 → ℕ) (h : ∀ y z, G y z ≤ N y z) (x : Fin 4) :
    exc (fun y z => N y z - G y z) x = exc N x - exc G x := by
  unfold exc; rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro y _
  rw [Nat.cast_sub (h x y), Nat.cast_sub (h y x)]; ring
lemma exc_arc (a x y : Fin 4) :
    exc (arc a x) y = (if y = a then 1 else 0) - (if y = x then 1 else 0) := by
  unfold exc arc
  rw [Finset.sum_sub_distrib]
  congr 1
  · by_cases hy : y = a
    · simp [hy]
    · simp [hy]
  · by_cases hy : y = x
    · simp [hy]
    · simp [hy]
lemma exc_zero_out (N : Fin 4 → Fin 4 → ℕ) (a : Fin 4) (h : ∀ x, N a x = 0) : exc N a ≤ 0 := by
  unfold exc
  apply Finset.sum_nonpos
  intro y _
  rw [h y]; simp
lemma path_flow : ∀ (s : ℕ) (N : Fin 4 → Fin 4 → ℕ), ∑ x, ∑ y, N x y = s → ∀ a, 0 < exc N a →
    ∃ b, b ≠ a ∧ exc N b < 0 ∧ ∃ g : Fin 4 → Fin 4 → ℕ, (∀ x y, g x y ≤ N x y) ∧
      ∀ x, exc g x = (if x = a then 1 else 0) - (if x = b then 1 else 0) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro N hs a ha
  obtain ⟨x, hx⟩ : ∃ x, 0 < N a x := by
    by_contra hno
    push Not at hno
    have := exc_zero_out N a (fun x => Nat.le_zero.1 (hno x))
    linarith
  have hle : ∀ y z, arc a x y z ≤ N y z := by
    intro y z; unfold arc; split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; omega
    · omega
  set N' : Fin 4 → Fin 4 → ℕ := fun y z => N y z - arc a x y z with hN'
  have hexc' : ∀ y, exc N' y = exc N y - ((if y = a then 1 else 0) - (if y = x then 1 else 0)) := by
    intro y; rw [hN', exc_sub N _ hle, exc_arc]
  by_cases hxneg : exc N x < 0
  · have hxa : x ≠ a := by rintro rfl; linarith
    exact ⟨x, hxa, hxneg, arc a x, hle, fun y => exc_arc a x y⟩
  · push Not at hxneg
    have hpos : 0 < exc N' x := by
      rw [hexc']
      by_cases hxa : x = a
      · subst hxa; simp; exact ha
      · simp [hxa]; linarith
    have hsum : ∑ y, ∑ z, N' y z < s := by
      rw [← hs]
      apply Finset.sum_lt_sum
      · intro y _; apply Finset.sum_le_sum; intro z _; simp only [hN']; omega
      · refine ⟨a, mem_univ _, Finset.sum_lt_sum (fun z _ => by simp only [hN']; omega)
          ⟨x, mem_univ _, ?_⟩⟩
        simp only [hN', arc, and_self, if_true]; omega
    obtain ⟨b, hbx, hbneg, g', hg'le, hg'⟩ := ih _ hsum N' rfl x hpos
    have hba : b ≠ a := by
      rintro rfl
      have := hexc' b
      rw [this] at hbneg
      by_cases hxb : x = b
      · subst hxb; simp at hbneg; linarith
      · simp [Ne.symm hxb] at hbneg; linarith
    refine ⟨b, hba, ?_, fun y z => g' y z + arc a x y z, ?_, ?_⟩
    · have := hexc' b
      simp [hba, hbx] at this
      linarith
    · intro y z
      have := hg'le y z
      have := hle y z
      simp only [hN'] at *
      omega
    · intro y
      rw [exc_add, hg' y, exc_arc]
      by_cases h1 : y = a <;> by_cases h2 : y = x <;> by_cases h3 : y = b <;> simp [h1, h2, h3]
lemma multi_flow (N : Fin 4 → Fin 4 → ℕ) (a : Fin 4) : ∀ k : ℕ, (k : ℤ) ≤ exc N a →
    ∃ (G : Fin k → Fin 4 → Fin 4 → ℕ) (bs : Fin k → Fin 4), (∀ x y, ∑ i, G i x y ≤ N x y) ∧
      ∀ i, bs i ≠ a ∧ exc N (bs i) < 0 ∧
        ∀ x, exc (G i) x = (if x = a then 1 else 0) - (if x = bs i then 1 else 0) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨fun i => absurd i.2 (by omega), fun i => absurd i.2 (by omega),
      fun x y => by simp, fun i => absurd i.2 (by omega)⟩
  | succ k ih =>
    intro hk
    obtain ⟨G, bs, hG, hbs⟩ := ih (by push_cast at hk; linarith)
    set N' : Fin 4 → Fin 4 → ℕ := fun x y => N x y - ∑ i, G i x y with hN'
    have hsumexc : ∀ x, exc (fun y z => ∑ i, G i y z) x = ∑ i, exc (G i) x := by
      intro x; unfold exc; push_cast; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y _; rw [Finset.sum_sub_distrib]
    have hexc' : ∀ x, exc N' x = exc N x - ∑ i, exc (G i) x := by
      intro x; rw [hN', exc_sub N _ hG, hsumexc]
    have hcnt : ∀ x, ∑ i, exc (G i) x = (if x = a then (k : ℤ) else 0) -
        ((univ.filter fun i => bs i = x).card : ℤ) := by
      intro x
      simp only [fun i => (hbs i).2.2 x]
      rw [Finset.sum_sub_distrib]
      congr 1
      · by_cases hx : x = a <;> simp [hx]
      · rw [Finset.card_filter]; push_cast
        apply Finset.sum_congr rfl; intro i _
        by_cases h : x = bs i
        · simp [h]
        · simp [h, Ne.symm h]
    have hapos : 0 < exc N' a := by
      rw [hexc', hcnt]
      have : (univ.filter fun i => bs i = a) = ∅ := by
        ext i; simp [(hbs i).1]
      rw [this]; simp; push_cast at hk; linarith
    obtain ⟨b, hba, hbneg, g, hgle, hg⟩ := path_flow _ N' rfl a hapos
    refine ⟨Fin.cons g G, Fin.cons b bs, ?_, ?_⟩
    · intro x y
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have := hgle x y; have := hG x y
      simp only [hN'] at *
      omega
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]
        refine ⟨hba, ?_, hg⟩
        have h1 := hexc' b
        rw [hcnt, if_neg hba] at h1
        have : (0 : ℤ) ≤ ((univ.filter fun i => bs i = b).card : ℤ) := by positivity
        linarith
      · simp only [Fin.cons_succ]; exact hbs j
lemma two_flow (N : Fin 4 → Fin 4 → ℕ) (a : Fin 4) (ha : 4 ≤ exc N a) :
    ∃ b, b ≠ a ∧ exc N b < 0 ∧ ∃ g : Fin 4 → Fin 4 → ℕ, (∀ x y, g x y ≤ N x y) ∧
      ∀ x, exc g x = 2 * (if x = a then 1 else 0) - 2 * (if x = b then 1 else 0) := by
  obtain ⟨G, bs, hG, hbs⟩ := multi_flow N a 4 (by exact_mod_cast ha)
  obtain ⟨i, j, hij, hb⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => (⟨bs i, (hbs i).1⟩ : {x : Fin 4 // x ≠ a})) (by simp [Fintype.card_subtype_compl])
  have hb' : bs i = bs j := congrArg Subtype.val hb
  refine ⟨bs i, (hbs i).1, (hbs i).2.1, fun x y => G i x y + G j x y, ?_, ?_⟩
  · intro x y
    refine le_trans ?_ (hG x y)
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun l => G l x y)
      (Finset.subset_univ ({i, j} : Finset (Fin 4))) (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair hij] at this
    exact this
  · intro x
    rw [exc_add, (hbs i).2.2 x, (hbs j).2.2 x, ← hb']
    ring
end Bal
namespace Bal
open Finset Classical
section Matrix
variable {ι κ : Type} [Fintype ι] [Fintype κ]
def hist (B : ι → κ → Fin 4) (c : κ) (l : Fin 4) : ℕ := (univ.filter fun u => B u c = l).card
def rowc (B : ι → κ → Fin 4) (u : ι) (l : Fin 4) : ℕ := (univ.filter fun c => B u c = l).card
def Phi (B : ι → κ → Fin 4) : ℕ := ∑ c, ∑ l, hist B c l ^ 2
def Adm (A B : ι → κ → Fin 4) : Prop :=
  (∀ u l, rowc B u l = rowc A u l) ∧ ∀ c l, hist B c l % 2 = hist A c l % 2
noncomputable def swapB (B : ι → κ → Fin 4) (c d : κ) (P : Finset ι) : ι → κ → Fin 4 :=
  fun u e => B u (if u ∈ P then Equiv.swap c d e else e)
lemma rowc_swapB (B : ι → κ → Fin 4) (c d : κ) (P : Finset ι) (u : ι) (l : Fin 4) :
    rowc (swapB B c d P) u l = rowc B u l := by
  unfold rowc swapB
  by_cases hu : u ∈ P
  · simp only [hu, if_true]
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv (Equiv.swap c d) (fun e => by simp))
  · simp only [hu, if_false]
lemma hist_swapB_other (B : ι → κ → Fin 4) (c d : κ) (P : Finset ι) (e : κ) (hc : e ≠ c) (hd : e ≠ d)
    (l : Fin 4) : hist (swapB B c d P) e l = hist B e l := by
  unfold hist swapB
  congr 1; ext u
  simp only [mem_filter, mem_univ, true_and]
  split_ifs <;> simp [Equiv.swap_apply_of_ne_of_ne hc hd]
lemma hist_split (B : ι → κ → Fin 4) (P : Finset ι) (c : κ) (l : Fin 4) :
    hist B c l = (univ.filter fun u => u ∉ P ∧ B u c = l).card + (P.filter fun u => B u c = l).card := by
  unfold hist
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext u; simp only [mem_filter, mem_univ, true_and, mem_union]; tauto
  · rw [Finset.disjoint_left]; intro u h1 h2
    simp only [mem_filter] at h1 h2; exact h1.2.1 h2.1
lemma hist_swapB_c (B : ι → κ → Fin 4) (c d : κ) (P : Finset ι) (l : Fin 4) :
    hist (swapB B c d P) c l = (univ.filter fun u => u ∉ P ∧ B u c = l).card +
      (P.filter fun u => B u d = l).card := by
  rw [hist_split _ P]
  unfold swapB
  congr 1
  · congr 1; ext u; simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; rw [if_neg h1] at h2; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; rw [if_neg h1]; exact ⟨h1, h2⟩
  · congr 1; ext u; simp only [mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; rw [if_pos h1, Equiv.swap_apply_left] at h2; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; rw [if_pos h1, Equiv.swap_apply_left]; exact ⟨h1, h2⟩
lemma hist_swapB_d (B : ι → κ → Fin 4) (c d : κ) (P : Finset ι) (l : Fin 4) :
    hist (swapB B c d P) d l = (univ.filter fun u => u ∉ P ∧ B u d = l).card +
      (P.filter fun u => B u c = l).card := by
  rw [hist_split _ P]
  unfold swapB
  congr 1
  · congr 1; ext u; simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; rw [if_neg h1] at h2; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; rw [if_neg h1]; exact ⟨h1, h2⟩
  · congr 1; ext u; simp only [mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; rw [if_pos h1, Equiv.swap_apply_right] at h2; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; rw [if_pos h1, Equiv.swap_apply_right]; exact ⟨h1, h2⟩
lemma sq_shift (h : Fin 4 → ℤ) (a b : Fin 4) (hab : a ≠ b) :
    ∑ z, ((h z + (2 * (if z = b then 1 else 0) - 2 * (if z = a then 1 else 0))) ^ 2 - h z ^ 2) =
      4 * h b - 4 * h a + 8 := by
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_four] at hab ⊢ <;> ring
def pairN (B : ι → κ → Fin 4) (c d : κ) : Fin 4 → Fin 4 → ℕ :=
  fun x y => (univ.filter fun u => B u c = x ∧ B u d = y).card
lemma sum_pairN_left (B : ι → κ → Fin 4) (c d : κ) (x : Fin 4) :
    ∑ y, pairN B c d x y = hist B c x := by
  unfold pairN hist
  rw [Finset.card_eq_sum_card_fiberwise (f := fun u => B u d) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
  apply Finset.sum_congr rfl; intro y _
  rw [Finset.filter_filter]
lemma sum_pairN_right (B : ι → κ → Fin 4) (c d : κ) (x : Fin 4) :
    ∑ y, pairN B c d y x = hist B d x := by
  unfold pairN hist
  rw [Finset.card_eq_sum_card_fiberwise (f := fun u => B u c) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
  apply Finset.sum_congr rfl; intro y _
  rw [Finset.filter_filter]
  congr 1; ext u; simp only [mem_filter, mem_univ, true_and]; tauto
lemma exc_pairN (B : ι → κ → Fin 4) (c d : κ) (x : Fin 4) :
    exc (pairN B c d) x = (hist B c x : ℤ) - hist B d x := by
  unfold exc
  rw [Finset.sum_sub_distrib, ← sum_pairN_left B c d x, ← sum_pairN_right B c d x]
  push_cast; rfl
lemma realise_flow (B : ι → κ → Fin 4) (c d : κ) (g : Fin 4 → Fin 4 → ℕ)
    (hg : ∀ x y, g x y ≤ pairN B c d x y) :
    ∃ P : Finset ι, ∀ z, ((P.filter fun u => B u d = z).card : ℤ) - (P.filter fun u => B u c = z).card
      = -exc g z := by
  have hS : ∀ q : Fin 4 × Fin 4, ∃ S ⊆ univ.filter (fun u => B u c = q.1 ∧ B u d = q.2), S.card = g q.1 q.2 :=
    fun q => Finset.exists_subset_card_eq (hg q.1 q.2)
  choose S hSsub hScard using hS
  have hmem : ∀ q u, u ∈ S q → B u c = q.1 ∧ B u d = q.2 := by
    intro q u hu; have := hSsub q hu; simp only [mem_filter, mem_univ, true_and] at this; exact this
  have hdisj : ((univ : Finset (Fin 4 × Fin 4)) : Set (Fin 4 × Fin 4)).PairwiseDisjoint S := by
    intro q _ q' _ hqq'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u h1 h2
    obtain ⟨a1, a2⟩ := hmem q u h1
    obtain ⟨b1, b2⟩ := hmem q' u h2
    exact hqq' (Prod.ext (a1.symm.trans b1) (a2.symm.trans b2))
  refine ⟨univ.biUnion S, fun z => ?_⟩
  have hcnt : ∀ (sel : Fin 4 × Fin 4 → Fin 4) (F : ι → Fin 4), (∀ q u, u ∈ S q → F u = sel q) →
      ((univ.biUnion S).filter fun u => F u = z).card = ∑ q, if sel q = z then g q.1 q.2 else 0 := by
    intro sel F hF
    rw [Finset.filter_biUnion, Finset.card_biUnion]
    · apply Finset.sum_congr rfl; intro q _
      split_ifs with h
      · rw [← hScard q]; congr 1; ext u; simp only [mem_filter, and_iff_left_iff_imp]
        intro hu; rw [hF q u hu, h]
      · rw [Finset.card_eq_zero]; ext u; simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hu h'; exact h (by rw [← hF q u hu, h'])
    · intro q _ q' _ hqq'
      exact Finset.disjoint_filter_filter (hdisj (mem_coe.2 (mem_univ q)) (mem_coe.2 (mem_univ q')) hqq')
  rw [hcnt (fun q => q.2) (fun u => B u d) (fun q u hu => (hmem q u hu).2),
    hcnt (fun q => q.1) (fun u => B u c) (fun q u hu => (hmem q u hu).1)]
  unfold exc
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  push_cast
  have e1 : ∑ x, ∑ y, (if y = z then (g x y : ℤ) else 0) = ∑ x, (g x z : ℤ) := by
    apply Finset.sum_congr rfl; intro x _; simp
  have e2 : ∑ x, ∑ y, (if x = z then (g x y : ℤ) else 0) = ∑ y, (g z y : ℤ) := by
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro y _; simp
  rw [e1, e2, Finset.sum_sub_distrib]
  ring
theorem balance (A : ι → κ → Fin 4) :
    ∃ B, Adm A B ∧ ∀ c d l, hist B c l ≤ hist B d l + 3 := by
  have hne : (univ.filter fun B : ι → κ → Fin 4 => Adm A B).Nonempty :=
    ⟨A, mem_filter.2 ⟨mem_univ _, fun _ _ => rfl, fun _ _ => rfl⟩⟩
  obtain ⟨B, hB, hmin⟩ := Finset.exists_min_image _ Phi hne
  have hadm : Adm A B := (mem_filter.1 hB).2
  refine ⟨B, hadm, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨c, d, a, hlt⟩ := hcon
  have hcd : c ≠ d := by rintro rfl; omega
  have hea : 4 ≤ exc (pairN B c d) a := by rw [exc_pairN]; push_cast; omega
  obtain ⟨b, hba, hbneg, g, hgle, hg⟩ := two_flow _ a hea
  obtain ⟨P, hP⟩ := realise_flow B c d g hgle
  set B' := swapB B c d P with hB'
  have hc' : ∀ z, (hist B' c z : ℤ) = hist B c z + (2 * (if z = b then 1 else 0) - 2 * (if z = a then 1 else 0)) := by
    intro z
    rw [hB', hist_swapB_c, hist_split B P c z]
    have := hP z; rw [hg z] at this; push_cast; linarith
  have hd' : ∀ z, (hist B' d z : ℤ) = hist B d z + (2 * (if z = a then 1 else 0) - 2 * (if z = b then 1 else 0)) := by
    intro z
    rw [hB', hist_swapB_d, hist_split B P d z]
    have := hP z; rw [hg z] at this; push_cast; linarith
  have hadm' : Adm A B' := by
    refine ⟨fun u l => (rowc_swapB B c d P u l).trans (hadm.1 u l), fun e l => ?_⟩
    rw [← hadm.2 e l]
    by_cases hec : e = c
    · subst hec
      have := hc' l
      have h2 : (hist B' e l : ℤ) % 2 = (hist B e l : ℤ) % 2 := by
        rw [this]; split_ifs <;> omega
      omega
    by_cases hed : e = d
    · subst hed
      have := hd' l
      have h2 : (hist B' e l : ℤ) % 2 = (hist B e l : ℤ) % 2 := by
        rw [this]; split_ifs <;> omega
      omega
    rw [hB', hist_swapB_other B c d P e hec hed]
  have hle := hmin B' (mem_filter.2 ⟨mem_univ _, hadm'⟩)
  have hdiff : (Phi B' : ℤ) - Phi B = 4 * ((hist B c b : ℤ) - hist B d b) - 4 * ((hist B c a : ℤ) - hist B d a) + 16 := by
    unfold Phi
    push_cast
    rw [← Finset.sum_sub_distrib]
    rw [Fintype.sum_eq_add c d hcd]
    · rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      simp only [hc', hd']
      rw [sq_shift _ a b (Ne.symm hba), sq_shift _ b a hba]
      ring
    · intro e ⟨h1, h2⟩
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_eq_zero; intro l _
      rw [hB', hist_swapB_other B c d P e h1 h2]; ring
  rw [exc_pairN] at hbneg
  have : (Phi B : ℤ) ≤ Phi B' := by exact_mod_cast hle
  push_cast at hea
  rw [exc_pairN] at hea
  linarith
end Matrix
end Bal
namespace Bal
open Finset Classical
abbrev EdgeT {ι : Type} (n : ι → Fin 4 → ℕ) : Type := Σ u : ι, Σ b : Fin 4, Fin (n u b)
lemma card_row_lab {ι : Type} [Fintype ι] (n : ι → Fin 4 → ℕ) (u : ι) (b : Fin 4) :
    (univ.filter fun e : EdgeT n => e.1 = u ∧ e.2.1 = b).card = n u b := by
  have : (univ.filter fun e : EdgeT n => e.1 = u ∧ e.2.1 = b) =
      (univ : Finset (Fin (n u b))).map ⟨fun i => ⟨u, b, i⟩, fun i j h => by simpa using h⟩ := by
    ext ⟨u', b', i'⟩
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨i', rfl⟩
    · rintro ⟨i, h⟩; cases h; exact ⟨rfl, rfl⟩
  rw [this, card_map, card_univ, Fintype.card_fin]
lemma card_row {ι : Type} [Fintype ι] (n : ι → Fin 4 → ℕ) (u : ι) :
    (univ.filter fun e : EdgeT n => e.1 = u).card = ∑ b, n u b := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun e : EdgeT n => e.2.1) (t := univ)
    (fun _ _ => mem_coe.2 (mem_univ _))]
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.filter_filter, card_row_lab]
lemma card_lab {ι : Type} [Fintype ι] (n : ι → Fin 4 → ℕ) (b : Fin 4) :
    (univ.filter fun e : EdgeT n => e.2.1 = b).card = ∑ u, n u b := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun e : EdgeT n => e.1) (t := univ)
    (fun _ _ => mem_coe.2 (mem_univ _))]
  apply Finset.sum_congr rfl; intro u _
  rw [Finset.filter_filter, ← card_row_lab n u b]
  congr 1; ext e; simp only [mem_filter, mem_univ, true_and]; tauto
abbrev SlotT (Hm k : ℕ) (h : Fin 4 → ℕ) : Type := {x : Fin 4 × Fin Hm × Fin k // (x.2.1 : ℕ) < h x.1}
lemma card_slot (Hm k : ℕ) (h : Fin 4 → ℕ) (hHm : ∀ b, h b ≤ Hm) (b : Fin 4) :
    Fintype.card {x : SlotT Hm k h // x.1.1 = b} = h b * k := by
  have e : {x : SlotT Hm k h // x.1.1 = b} ≃ {i : Fin Hm // (i : ℕ) < h b} × Fin k :=
    { toFun := fun x => (⟨x.1.1.2.1, by have := x.1.2; rw [x.2] at this; exact this⟩, x.1.1.2.2)
      invFun := fun y => ⟨⟨(b, y.1.1, y.2), y.1.2⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨⟨b', i, j⟩, hi⟩, hb⟩
        simp only at hb; subst hb; rfl
      right_inv := by rintro ⟨⟨i, hi⟩, j⟩; rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype]
  congr 1
  rw [Fin.card_filter_val_lt]
  have := hHm b
  omega
theorem realise {ι : Type} [Fintype ι] (n : ι → Fin 4 → ℕ) (k : ℕ) (h : Fin 4 → ℕ)
    (hrow : ∀ u, ∑ b, n u b = k) (hcol : ∀ b, ∑ u, n u b = k * h b) :
    ∃ X : ι → Fin k → Fin 4, (∀ u b, (univ.filter fun j => X u j = b).card = n u b) ∧
      ∀ j b, (univ.filter fun u => X u j = b).card = h b := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    refine ⟨fun u j => absurd j.2 (by omega), fun u b => ?_, fun j => absurd j.2 (by omega)⟩
    have : n u b = 0 := by
      have := hrow u
      exact Nat.eq_zero_of_le_zero (this ▸ Finset.single_le_sum (f := n u) (fun _ _ => Nat.zero_le _) (mem_univ b))
    rw [this]; simp
  set Hm := ∑ b, h b with hHm
  have hHmle : ∀ b, h b ≤ Hm := fun b => Finset.single_le_sum (f := h) (fun _ _ => Nat.zero_le _) (mem_univ b)
  have hfib : ∀ b, Fintype.card {e : EdgeT n // e.2.1 = b} = Fintype.card {x : SlotT Hm k h // x.1.1 = b} := by
    intro b
    rw [card_slot Hm k h hHmle, Fintype.card_subtype, card_lab, hcol, mul_comm]
  let Φ : EdgeT n ≃ SlotT Hm k h :=
    Equiv.ofFiberEquiv (f := fun e : EdgeT n => e.2.1) (g := fun x : SlotT Hm k h => x.1.1)
      (fun b => Fintype.equivOfCardEq (hfib b))
  have hΦ : ∀ e, (Φ e).1.1 = e.2.1 := fun e =>
    Equiv.ofFiberEquiv_map (f := fun e : EdgeT n => e.2.1) (g := fun x : SlotT Hm k h => x.1.1)
      (fun b => Fintype.equivOfCardEq (hfib b)) e
  let clone : EdgeT n → Fin 4 × Fin Hm := fun e => ((Φ e).1.1, (Φ e).1.2.1)
  obtain ⟨col, hcolr, hcolc⟩ := OverfullExplicit.Leaves.Konig.bounded_bipartite_colouring
    (fun e : EdgeT n => e.1) clone k
    (fun u => by rw [card_row, hrow u])
    (fun y => by
      have hinj : Set.InjOn (fun e : EdgeT n => (Φ e).1.2.2) ↑(univ.filter fun e => clone e = y) := by
        intro e he e' he' heq
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at he he'
        apply Φ.injective
        apply Subtype.ext
        have h1 := congrArg Prod.fst (he.trans he'.symm)
        have h2 := congrArg Prod.snd (he.trans he'.symm)
        exact Prod.ext h1 (Prod.ext h2 heq)
      have := Finset.card_le_card_of_injOn _ (fun _ _ => mem_coe.2 (mem_univ _)) hinj
      simp only [card_univ, Fintype.card_fin] at this
      convert this using 2; ext; simp)
  have hrowsurj : ∀ u j, ∃ e : EdgeT n, e.1 = u ∧ col e = j := by
    intro u j
    have himg : (univ.filter fun e : EdgeT n => e.1 = u).image col = univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injOn, card_row, hrow u, Fintype.card_fin]
      intro e he e' he' hc
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at he he'
      exact hcolr u he he' hc
    have : j ∈ (univ.filter fun e : EdgeT n => e.1 = u).image col := himg ▸ mem_univ j
    obtain ⟨e, he, hej⟩ := Finset.mem_image.1 this
    exact ⟨e, (mem_filter.1 he).2, hej⟩
  choose E hE1 hE2 using hrowsurj
  have huniq : ∀ e : EdgeT n, E e.1 (col e) = e := by
    intro e
    exact hcolr e.1 (hE1 e.1 (col e)) rfl (hE2 e.1 (col e))
  refine ⟨fun u j => (E u j).2.1, fun u b => ?_, fun j b => ?_⟩
  · rw [← card_row_lab n u b]
    apply Finset.card_bij (fun j _ => E u j)
    · intro j hj; simp only [mem_filter, mem_univ, true_and] at hj ⊢; exact ⟨hE1 u j, hj⟩
    · intro j _ j' _ hjj'
      rw [← hE2 u j, ← hE2 u j', hjj']
    · intro e he
      simp only [mem_filter, mem_univ, true_and] at he
      refine ⟨col e, by simp only [mem_filter, mem_univ, true_and]; rw [← he.1, huniq]; exact he.2, ?_⟩
      rw [← he.1, huniq]
  ·
    have hcolj : ∀ b, (univ.filter fun u => (E u j).2.1 = b).card =
        (univ.filter fun e : EdgeT n => col e = j ∧ e.2.1 = b).card := by
      intro b
      apply Finset.card_bij (fun u _ => E u j)
      · intro u hu; simp only [mem_filter, mem_univ, true_and] at hu ⊢; exact ⟨hE2 u j, hu⟩
      · intro u _ u' _ huu'
        rw [← hE1 u j, ← hE1 u' j, huu']
      · intro e he
        simp only [mem_filter, mem_univ, true_and] at he
        refine ⟨e.1, by simp only [mem_filter, mem_univ, true_and]; rw [← he.1, huniq]; exact he.2, ?_⟩
        rw [← he.1, huniq]
    have hle : ∀ b, (univ.filter fun e : EdgeT n => col e = j ∧ e.2.1 = b).card ≤ h b := by
      intro b
      have hinj : Set.InjOn (fun e : EdgeT n => (clone e).2)
          ↑(univ.filter fun e : EdgeT n => col e = j ∧ e.2.1 = b) := by
        intro e he e' he' heq
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at he he'
        have hcl : clone e = clone e' := by
          refine Prod.ext ?_ heq
          show (Φ e).1.1 = (Φ e').1.1
          rw [hΦ, hΦ, he.2, he'.2]
        exact hcolc (clone e) rfl hcl.symm (he.1.trans he'.1.symm)
      have hmaps : ∀ e ∈ (univ.filter fun e : EdgeT n => col e = j ∧ e.2.1 = b),
          (clone e).2 ∈ (univ.filter fun i : Fin Hm => (i : ℕ) < h b) := by
        intro e he
        simp only [mem_filter, mem_univ, true_and] at he ⊢
        have := (Φ e).2
        rw [hΦ, he.2] at this
        exact this
      have := Finset.card_le_card_of_injOn _ hmaps hinj
      rw [Fin.card_filter_val_lt] at this
      omega
    have hsum1 : ∑ b, (univ.filter fun u => (E u j).2.1 = b).card = Fintype.card ι := by
      rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => mem_coe.2 (mem_univ _))]; rfl
    have hsum2 : ∑ b, h b = Fintype.card ι := by
      have h1 : ∑ b, ∑ u, n u b = k * ∑ b, h b := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun b _ => hcol b)
      have h2 : ∑ b, ∑ u, n u b = k * Fintype.card ι := by
        rw [Finset.sum_comm]; simp only [hrow]; rw [Finset.sum_const, card_univ, smul_eq_mul, mul_comm]
      have := h1.symm.trans h2
      exact Nat.eq_of_mul_eq_mul_left hk this
    have hle' : ∀ b, (univ.filter fun u => (E u j).2.1 = b).card ≤ h b := fun b => (hcolj b).le.trans (hle b)
    by_contra hne
    have hlt : (univ.filter fun u => (E u j).2.1 = b).card < h b := lt_of_le_of_ne (hle' b) hne
    have : ∑ b, (univ.filter fun u => (E u j).2.1 = b).card < ∑ b, h b :=
      Finset.sum_lt_sum (fun b _ => hle' b) ⟨b, mem_univ _, hlt⟩
    omega
end Bal
namespace Bal
open Finset Classical
section Class
variable {ι κ : Type} [Fintype ι] [Fintype κ]
def dis (B : ι → κ → Fin 4) (lab0 : ι → Fin 4) (c : κ) : ℕ := (univ.filter fun u => B u c ≠ lab0 u).card
lemma sum_hist (B : ι → κ → Fin 4) (c : κ) : ∑ l, hist B c l = Fintype.card ι := by
  unfold hist
  rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => mem_coe.2 (mem_univ _))]; rfl
lemma dbl (G : Finset κ) (P : ι → κ → Prop) [∀ u c, Decidable (P u c)] :
    ∑ c ∈ G, (univ.filter fun u => P u c).card = ∑ u, (G.filter fun c => P u c).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm
theorem pick_class (B : ι → κ → Fin 4) (lab0 : ι → Fin 4) (hB : ∀ c d l, hist B c l ≤ hist B d l + 3) :
    ∃ G : Finset κ, (∀ c ∈ G, ∀ d ∈ G, ∀ l, hist B c l = hist B d l) ∧
      (128 * Fintype.card κ : ℤ) ≤ 64 * (128 * G.card - ∑ c ∈ G, (dis B lab0 c : ℤ)) +
        ∑ c, (dis B lab0 c : ℤ) := by
  by_cases hS : (128 * Fintype.card κ : ℤ) ≤ ∑ c, (dis B lab0 c : ℤ)
  · exact ⟨∅, by simp, by simp; exact hS⟩
  push Not at hS
  have hne : (univ : Finset κ).Nonempty := by
    rcases isEmpty_or_nonempty κ with h | h
    · exfalso; simp at hS
    · exact univ_nonempty
  set m : Fin 4 → ℕ := fun l => univ.inf' hne (fun c => hist B c l) with hm
  have hm1 : ∀ c l, m l ≤ hist B c l := fun c l => Finset.inf'_le _ (mem_univ c)
  have hm3 : ∀ c l, hist B c l ≤ m l + 3 := by
    intro c l
    obtain ⟨c', _, hc'⟩ := Finset.exists_mem_eq_inf' hne (fun c => hist B c l)
    have := hB c c' l
    simp only [hm]; rw [hc']; exact this
  let code : κ → Fin 3 → Fin 4 := fun c i =>
    ⟨hist B c (Fin.castSucc i) - m (Fin.castSucc i), by have := hm3 c (Fin.castSucc i); omega⟩
  have hcode : ∀ c d, code c = code d → ∀ l, hist B c l = hist B d l := by
    intro c d hcd
    have h3 : ∀ i : Fin 3, hist B c (Fin.castSucc i) = hist B d (Fin.castSucc i) := by
      intro i
      have := congrArg Fin.val (congrFun hcd i)
      simp only [code] at this
      have := hm1 c (Fin.castSucc i); have := hm1 d (Fin.castSucc i)
      omega
    have h0 := h3 0; have h1 := h3 1; have h2 := h3 2
    have sc := sum_hist B c; have sd := sum_hist B d
    rw [Fin.sum_univ_four] at sc sd
    simp only [Fin.castSucc_zero, Fin.castSucc_one] at h0 h1
    have h2' : hist B c 2 = hist B d 2 := h2
    intro l
    fin_cases l
    · exact h0
    · exact h1
    · exact h2'
    · show hist B c 3 = hist B d 3
      omega
  obtain ⟨Gk, hGk⟩ : ∃ Gk : (Fin 3 → Fin 4) → Finset κ, Gk = fun k => univ.filter fun c => code c = k :=
    ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : (Fin 3 → Fin 4) → ℤ,
      v = fun k => 128 * ((Gk k).card : ℤ) - ∑ c ∈ Gk k, (dis B lab0 c : ℤ) := ⟨_, rfl⟩
  have e1 : ∑ k, ((Gk k).card : ℤ) = Fintype.card κ := by
    have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset κ)) (t := univ) (f := code)
      (fun _ _ => mem_coe.2 (mem_univ _))
    rw [card_univ] at this
    rw [this, hGk]; push_cast; rfl
  have e2 : ∑ k, ∑ c ∈ Gk k, (dis B lab0 c : ℤ) = ∑ c, (dis B lab0 c : ℤ) := by
    rw [hGk]; exact Finset.sum_fiberwise (univ : Finset κ) code (fun c => (dis B lab0 c : ℤ))
  have hsumv : ∑ k, v k = 128 * Fintype.card κ - ∑ c, (dis B lab0 c : ℤ) := by
    rw [hv, Finset.sum_sub_distrib, ← Finset.mul_sum, e1, e2]
  obtain ⟨k, _, hk⟩ := Finset.exists_le_of_sum_le (s := (univ : Finset (Fin 3 → Fin 4)))
    (f := fun _ => 128 * (Fintype.card κ : ℤ) - ∑ c, (dis B lab0 c : ℤ)) (g := fun k => 64 * v k)
    univ_nonempty (by
      rw [← Finset.mul_sum, hsumv, Finset.sum_const, card_univ]
      simp)
  refine ⟨Gk k, ?_, ?_⟩
  · intro c hc d hd l
    rw [hGk] at hc hd
    simp only [mem_filter, mem_univ, true_and] at hc hd
    exact hcode c d (hc.trans hd.symm) l
  · rw [hv] at hk
    linarith
end Class
section Template
variable {κ : Type}
lemma bad_pair (G : Finset κ) (q : κ → ℕ) (R r : ℕ) (hsum : ∑ T ∈ G, q T = R) :
    (G.filter fun T => 1 ≤ q T ∧ R < (150 * q T + 128) * r).card ≤ 278 * r := by
  set Bd := G.filter fun T => 1 ≤ q T ∧ R < (150 * q T + 128) * r with hBd
  rcases Nat.eq_zero_or_pos R with hR | hR
  · have : Bd = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro T hT
      rw [hR, Finset.sum_eq_zero_iff] at hsum
      have := (mem_filter.1 hT)
      have := hsum T this.1; omega
    rw [this]; simp
  · have h1 : Bd.card * R ≤ 278 * r * R := by
      calc Bd.card * R = ∑ T ∈ Bd, R := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ T ∈ Bd, 278 * r * q T := by
            apply Finset.sum_le_sum; intro T hT
            obtain ⟨_, h1, h2⟩ := mem_filter.1 hT
            nlinarith
        _ ≤ ∑ T ∈ G, 278 * r * q T :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
        _ = 278 * r * R := by rw [← Finset.mul_sum, hsum]
    exact Nat.le_of_mul_le_mul_right h1 hR
lemma template (G : Finset κ) (excT : κ → ℕ) (D : ℕ) (hexc : ∑ T ∈ G, excT T ≤ D)
    (q : Fin 4 → Fin 4 → κ → ℕ) (R : Fin 4 → Fin 4 → ℕ) (hq : ∀ a b, ∑ T ∈ G, q a b T = R a b)
    (r : ℕ) (hr : D + 128 * (3336 * r) < 128 * G.card) :
    ∃ T ∈ G, excT T ≤ 128 ∧ ∀ a b, a ≠ b → 1 ≤ q a b T → (150 * q a b T + 128) * r ≤ R a b := by
  by_contra hno
  push Not at hno
  set Bad0 := G.filter fun T => 129 ≤ excT T with hB0
  set Bd : Fin 4 × Fin 4 → Finset κ := fun ab =>
    G.filter fun T => 1 ≤ q ab.1 ab.2 T ∧ R ab.1 ab.2 < (150 * q ab.1 ab.2 T + 128) * r with hBd
  set P : Finset (Fin 4 × Fin 4) := univ.filter fun ab => ab.1 ≠ ab.2 with hP
  have hPc : P.card = 12 := by rw [hP]; decide
  have hsub : G ⊆ Bad0 ∪ P.biUnion Bd := by
    intro T hT
    by_cases h0 : excT T ≤ 128
    · obtain ⟨a, b, hab, h1, h2⟩ := hno T hT h0
      exact mem_union_right _ (mem_biUnion.2 ⟨(a, b), by rw [hP]; simpa using hab,
        mem_filter.2 ⟨hT, h1, h2⟩⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨hT, by omega⟩)
  have hc1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hc2 : (P.biUnion Bd).card ≤ 12 * (278 * r) := by
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ ab ∈ P, (Bd ab).card ≤ ∑ ab ∈ P, 278 * r :=
          Finset.sum_le_sum (fun ab _ => bad_pair G (q ab.1 ab.2) (R ab.1 ab.2) r (hq ab.1 ab.2))
      _ = 12 * (278 * r) := by rw [Finset.sum_const, hPc, smul_eq_mul]
  have hc3 : 129 * Bad0.card ≤ D := by
    refine le_trans ?_ hexc
    calc 129 * Bad0.card = ∑ T ∈ Bad0, 129 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ T ∈ Bad0, excT T := Finset.sum_le_sum (fun T hT => (mem_filter.1 hT).2)
      _ ≤ ∑ T ∈ G, excT T :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  omega
lemma alloc {ι : Type} (S : Finset ι) (cap : ι → ℕ) (n : ℕ) (hn : n ≤ ∑ u ∈ S, cap u) :
    ∃ t : ι → ℕ, (∀ u, t u ≤ cap u) ∧ (∀ u, u ∉ S → t u = 0) ∧ ∑ u ∈ S, t u = n := by
  induction S using Finset.induction_on generalizing n with
  | empty => exact ⟨fun _ => 0, fun _ => Nat.zero_le _, fun _ _ => rfl, by simp at hn ⊢; omega⟩
  | insert x S hx ih =>
    rw [Finset.sum_insert hx] at hn
    obtain ⟨t, ht1, ht2, ht3⟩ := ih (n - min n (cap x)) (by omega)
    refine ⟨Function.update t x (min n (cap x)), fun u => ?_, fun u hu => ?_, ?_⟩
    · by_cases hux : u = x
      · subst hux; simp
      · rw [Function.update_of_ne hux]; exact ht1 u
    · have hux : u ≠ x := fun h => hu (h ▸ mem_insert_self _ _)
      rw [Function.update_of_ne hux]; exact ht2 u (fun h => hu (mem_insert_of_mem h))
    · rw [Finset.sum_insert hx, Function.update_self]
      rw [Finset.sum_congr rfl (fun u hu => Function.update_of_ne (fun h : u = x => hx (h ▸ hu)) _ _), ht3]
      omega
end Template
end Bal
namespace Bal
open Finset Classical
section Reservoir
variable {ι κ : Type} [Fintype ι] [Fintype κ]
lemma card_ne_eq (G : Finset κ) (x : κ → Fin 4) (ℓ : Fin 4) :
    (G.filter fun c => x c ≠ ℓ).card = G.card - (G.filter fun c => x c = ℓ).card := by
  have := Finset.card_filter_add_card_filter_not (s := G) (fun c => x c = ℓ)
  have e : (G.filter fun c => x c ≠ ℓ) = G.filter fun c => ¬ x c = ℓ := rfl
  rw [e]; omega
lemma sum_ind_eq (x : Fin 4) (P : Fin 4 → Prop) [DecidablePred P] :
    ∑ a : Fin 4, (if x = a ∧ P a then (1 : ℤ) else 0) = if P x then 1 else 0 := by
  rw [Finset.sum_eq_single x]
  · simp
  · intro b _ hb; rw [if_neg]; rintro ⟨h, _⟩; exact hb h.symm
  · intro h; exact absurd (mem_univ x) h
theorem reservoir_mult (B : ι → κ → Fin 4) (lab0 : ι → Fin 4) (G : Finset κ)
    (hG : ∀ c ∈ G, ∀ d ∈ G, ∀ l, hist B c l = hist B d l)
    (r : ℕ) (hr150 : 150 ∣ r) (hGr : ∑ c ∈ G, dis B lab0 c + 128 * (3336 * r) < 128 * G.card) :
    ∃ (n : ι → Fin 4 → ℕ) (lab1 : ι → Fin 4),
      (∀ u b, n u b ≤ (G.filter fun c => B u c = b).card) ∧ (∀ u, ∑ b, n u b = r) ∧
      (∀ c ∈ G, ∀ b, ∑ u, n u b = r * hist B c b) ∧ ∀ u, 50 * (r - n u (lab1 u)) ≤ r := by
  have hrG : 4 * r ≤ G.card := by omega
  obtain ⟨m, hm⟩ : ∃ m : ι → Fin 4 → ℕ, m = fun u b => (G.filter fun c => B u c = b).card := ⟨_, rfl⟩
  have hmsum : ∀ u, ∑ b, m u b = G.card := by
    intro u; rw [hm]; exact (Finset.card_eq_sum_card_fiberwise (fun _ _ => mem_coe.2 (mem_univ _))).symm
  have hπ : ∀ u, ∃ a, ∀ b, m u b ≤ m u a := fun u => by
    obtain ⟨a, _, ha⟩ := Finset.exists_max_image univ (m u) univ_nonempty
    exact ⟨a, fun b => ha b (mem_univ b)⟩
  choose π hπ using hπ
  have hπr : ∀ u, r ≤ m u (π u) := by
    intro u
    have : ∑ b, m u b ≤ ∑ b : Fin 4, m u (π u) := Finset.sum_le_sum (fun b _ => hπ u b)
    rw [hmsum, Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega
  obtain ⟨excT, hexcT⟩ : ∃ excT : κ → ℕ, excT = fun T => (univ.filter fun u => B u T ≠ π u).card :=
    ⟨_, rfl⟩
  have hexc : ∑ T ∈ G, excT T ≤ ∑ c ∈ G, dis B lab0 c := by
    rw [hexcT]
    simp only [dis]
    have d1 := dbl G (fun u T => B u T ≠ π u)
    have d2 := dbl G (fun u T => B u T ≠ lab0 u)
    rw [d1, d2]
    apply Finset.sum_le_sum; intro u _
    rw [card_ne_eq, card_ne_eq]
    have := hπ u (lab0 u)
    rw [hm] at this
    exact Nat.sub_le_sub_left this _
  obtain ⟨q, hq⟩ : ∃ q : Fin 4 → Fin 4 → κ → ℕ,
      q = fun a b T => (univ.filter fun u => π u = a ∧ m u b < r ∧ B u T = b).card := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Fin 4 → Fin 4 → ℕ,
      R = fun a b => ∑ u, if π u = a ∧ m u b < r then m u b else 0 := ⟨_, rfl⟩
  have hqR : ∀ a b, ∑ T ∈ G, q a b T = R a b := by
    intro a b
    rw [hq, hR]
    simp only
    have d1 := dbl G (fun u T => π u = a ∧ m u b < r ∧ B u T = b)
    rw [d1]
    apply Finset.sum_congr rfl; intro u _
    split_ifs with hc
    · have h2 := hc.2
      rw [hm] at h2 ⊢; simp only [hc.1, h2, true_and]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c _ h; exact hc ⟨h.1, h.2.1⟩
  obtain ⟨T, hTG, hT1, hT2⟩ := template G excT _ hexc q R hqR r hGr
  obtain ⟨s, hs⟩ : ∃ s, r = 150 * s := hr150
  obtain ⟨S, hS⟩ : ∃ S : Fin 4 → Fin 4 → Finset ι,
      S = fun a b => univ.filter fun u => π u = a ∧ B u T = π u ∧ m u b < r := ⟨_, rfl⟩
  have hcap : ∀ a b, r * q a b T ≤ ∑ u ∈ S a b, min (m u b) s := by
    intro a b
    by_cases hq0 : q a b T = 0
    · rw [hq0]; simp
    have hab : a ≠ b := by
      rintro rfl
      apply hq0
      rw [hq]
      simp only
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _ hu
      have := hπr u
      rw [hu.1] at this
      omega
    have h1 := hT2 a b hab (by omega)
    have hsplit : R a b = (∑ u ∈ S a b, m u b) +
        ∑ u, (if π u = a ∧ B u T ≠ π u ∧ m u b < r then m u b else 0) := by
      rw [hR, hS]; simp only
      rw [Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro u _
      split_ifs <;> first | (simp; done) | (exfalso; tauto)
    have h2 : ∑ u ∈ S a b, m u b ≤ ∑ u ∈ S a b, 150 * min (m u b) s := by
      apply Finset.sum_le_sum; intro u hu
      rw [hS] at hu
      have := (mem_filter.1 hu).2.2.2
      rcases le_total (m u b) s with h | h
      · rw [min_eq_left h]; omega
      · rw [min_eq_right h]; omega
    have h3 : ∑ u, (if π u = a ∧ B u T ≠ π u ∧ m u b < r then m u b else 0) ≤ r * excT T := by
      calc _ ≤ ∑ u, (if B u T ≠ π u then r else 0) := by
            apply Finset.sum_le_sum; intro u _
            split_ifs with h h' <;> try omega
        _ = r * excT T := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hexcT, mul_comm]
    rw [← Finset.mul_sum] at h2
    have h4 : r * excT T ≤ r * 128 := Nat.mul_le_mul_left _ hT1
    nlinarith
  have hal := fun a b => alloc (S a b) (fun u => min (m u b) s) (r * q a b T) (hcap a b)
  choose tA htA1 htA2 htA3 using hal
  obtain ⟨t, ht⟩ : ∃ t : ι → Fin 4 → ℕ, t = fun u b => tA (π u) b u := ⟨_, rfl⟩
  have ht_m : ∀ u b, t u b ≤ m u b := fun u b => by rw [ht]; exact (htA1 _ _ u).trans (min_le_left _ _)
  have ht_s : ∀ u b, t u b ≤ s := fun u b => by rw [ht]; exact (htA1 _ _ u).trans (min_le_right _ _)
  have ht_supp : ∀ u b, t u b ≠ 0 → B u T = π u ∧ m u b < r := by
    intro u b h
    by_contra hc
    apply h; rw [ht]
    apply htA2; rw [hS]
    simp only [mem_filter, mem_univ, true_and]
    tauto
  have ht_pi : ∀ u, t u (π u) = 0 := by
    intro u; by_contra h; have := (ht_supp u _ h).2; have := hπr u; omega
  have htsum : ∀ u, ∑ b, t u b ≤ 3 * s := by
    intro u
    rw [← Finset.sum_erase _ (ht_pi u)]
    calc _ ≤ ∑ b ∈ univ.erase (π u), s := Finset.sum_le_sum (fun b _ => ht_s u b)
      _ = 3 * s := by rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ _)]; simp
  obtain ⟨lab1, hlab1⟩ : ∃ lab1 : ι → Fin 4, lab1 = fun u => if r ≤ m u (B u T) then B u T else π u :=
    ⟨_, rfl⟩
  have hlab1pi : ∀ u, ∑ b, t u b ≠ 0 → lab1 u = π u := by
    intro u h
    obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 := (ht_supp u b hb).1
    rw [hlab1]; simp only; rw [if_pos (h1 ▸ hπr u), h1]
  have htlab : ∀ u, t u (lab1 u) = 0 := by
    intro u
    by_contra h
    have : ∑ b, t u b ≠ 0 := by
      intro h0; exact h (Finset.sum_eq_zero_iff.1 h0 _ (mem_univ _))
    rw [hlab1pi u this] at h; exact h (ht_pi u)
  have hlabm : ∀ u, r ≤ m u (lab1 u) := by
    intro u; rw [hlab1]; simp only; split_ifs with h
    · exact h
    · exact hπr u
  obtain ⟨n, hn⟩ : ∃ n : ι → Fin 4 → ℕ,
      n = fun u b => (if b = lab1 u then r - ∑ b', t u b' else 0) + t u b := ⟨_, rfl⟩
  have hrs : ∀ u, ∑ b, t u b ≤ r := fun u => (htsum u).trans (by omega)
  refine ⟨n, lab1, ?_, ?_, ?_, ?_⟩
  · intro u b
    rw [hn]; simp only
    have hmb : m u b = (G.filter fun c => B u c = b).card := by rw [hm]
    rw [← hmb]
    split_ifs with h
    · subst h; rw [htlab]; have := hlabm u; omega
    · rw [zero_add]; exact ht_m u b
  · intro u
    rw [hn]; simp only
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [mem_univ, if_true]
    have := hrs u; omega
  · intro c hc b
    have hTc : hist B c b = hist B T b := hG c hc T hTG b
    rw [hTc]
    have hq_t : ∀ a b, ∑ u, (if π u = a then (t u b : ℤ) else 0) = r * q a b T := by
      intro a b
      have e1 : ∑ u, (if π u = a then (t u b : ℤ) else 0) = ∑ u, (tA a b u : ℤ) := by
        apply Finset.sum_congr rfl; intro u _
        split_ifs with h
        · rw [ht]; simp only [h]
        · have : tA a b u = 0 := by
            apply htA2; rw [hS]; simp only [mem_filter, mem_univ, true_and, not_and]
            intro h'; exact absurd h' h
          rw [this]; simp
      rw [e1, ← Finset.sum_subset (Finset.subset_univ (S a b))]
      · exact_mod_cast htA3 a b
      · intro u _ hu; rw [htA2 a b u hu]; simp
    have hnpt : ∀ u, (n u b : ℤ) = r * (if lab1 u = b then 1 else 0) -
        (if π u = b then (∑ b', (t u b' : ℤ)) else 0) + t u b := by
      intro u
      rw [hn]; simp only
      have hr' := hrs u
      by_cases hl : b = lab1 u
      · rw [if_pos hl, if_pos hl.symm]
        push_cast [hr']
        by_cases h0 : ∑ b', t u b' = 0
        · have : (∑ b', (t u b' : ℤ)) = 0 := by exact_mod_cast h0
          rw [this]; split_ifs <;> simp
        · rw [if_pos (hl.trans (hlab1pi u h0)).symm]
          ring
      · rw [if_neg hl, if_neg (Ne.symm hl)]
        by_cases h0 : ∑ b', t u b' = 0
        · have : (∑ b', (t u b' : ℤ)) = 0 := by exact_mod_cast h0
          rw [this]; simp
        · have := hlab1pi u h0
          rw [if_neg (fun h => hl (h.symm.trans this.symm))]
          simp
    have hcount : ∀ u, (if lab1 u = b then (1 : ℤ) else 0) +
        ∑ a, (if π u = a ∧ (m u b < r ∧ B u T = b) then (1 : ℤ) else 0) =
        (if B u T = b then 1 else 0) +
        ∑ b', (if B u T = b' ∧ (π u = b ∧ m u b' < r) then (1 : ℤ) else 0) := by
      intro u
      rw [sum_ind_eq, sum_ind_eq]
      have hl1 : lab1 u = if r ≤ m u (B u T) then B u T else π u := by rw [hlab1]
      by_cases hcom : r ≤ m u (B u T)
      · rw [if_pos hcom] at hl1; rw [hl1]
        by_cases h1 : B u T = b
        · subst h1; simp [not_lt.2 hcom]
        · simp [h1, not_lt.2 hcom]
      · rw [if_neg hcom] at hl1; rw [hl1]
        push Not at hcom
        by_cases h1 : B u T = b <;> by_cases h2 : π u = b
        · subst h1; simp [hcom, h2]
        · subst h1; simp [hcom, h2]
        · simp [h1, h2, hcom]
        · simp [h1, h2]
    have hqsum1 : ∀ a, ((q a b T : ℕ) : ℤ) = ∑ u, (if π u = a ∧ (m u b < r ∧ B u T = b) then (1 : ℤ) else 0) := by
      intro a; rw [hq]; simp only; rw [Finset.card_filter]; push_cast; rfl
    have hqsum2 : ∀ b', ((q b b' T : ℕ) : ℤ) = ∑ u, (if B u T = b' ∧ (π u = b ∧ m u b' < r) then (1 : ℤ) else 0) := by
      intro b'; rw [hq]; simp only; rw [Finset.card_filter]; push_cast
      apply Finset.sum_congr rfl; intro u _
      congr 1; apply propext; tauto
    have hsumcount := Finset.sum_congr (s₁ := (univ : Finset ι)) rfl (fun u _ => hcount u)
    have hA : ∑ u, ∑ a, (if π u = a ∧ (m u b < r ∧ B u T = b) then (1 : ℤ) else 0) = ∑ a, ((q a b T : ℕ) : ℤ) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun a _ => (hqsum1 a).symm)
    have hB : ∑ u, ∑ b', (if B u T = b' ∧ (π u = b ∧ m u b' < r) then (1 : ℤ) else 0) = ∑ b', ((q b b' T : ℕ) : ℤ) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun b' _ => (hqsum2 b').symm)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hA, hB] at hsumcount
    have hhist : (hist B T b : ℤ) = ∑ u, (if B u T = b then (1 : ℤ) else 0) := by
      unfold hist; rw [Finset.card_filter]; push_cast; rfl
    have htot : (∑ u, (n u b : ℤ)) = r * hist B T b := by
      simp only [hnpt]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have e1 : ∑ u, (if π u = b then (∑ b', (t u b' : ℤ)) else 0) = ∑ b', (r * q b b' T : ℤ) := by
        rw [← Finset.sum_congr rfl (fun b' _ => hq_t b b')]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro u _
        split_ifs <;> simp
      have e2 : ∑ u, (t u b : ℤ) = ∑ a, (r * q a b T : ℤ) := by
        rw [← Finset.sum_congr rfl (fun a _ => hq_t a b), Finset.sum_comm]
        apply Finset.sum_congr rfl; intro u _
        rw [Finset.sum_ite_eq]; simp
      rw [e1, e2, ← Finset.mul_sum, ← Finset.mul_sum, hhist]
      linear_combination (r : ℤ) * hsumcount
    exact_mod_cast htot
  · intro u
    rw [hn]; simp only [if_true, htlab, add_zero]
    have := htsum u; have := hrs u
    omega
end Reservoir
end Bal
namespace Bal
open Finset Classical
section Combine
variable {ι κ : Type} [Fintype ι] [Fintype κ]
theorem reservoir (B : ι → κ → Fin 4) (lab0 : ι → Fin 4) (G : Finset κ)
    (hG : ∀ c ∈ G, ∀ d ∈ G, ∀ l, hist B c l = hist B d l)
    (r : ℕ) (hr150 : 150 ∣ r) (hGr : ∑ c ∈ G, dis B lab0 c + 128 * (3336 * r) < 128 * G.card) :
    ∃ (C : ι → κ → Fin 4) (R0 : Finset κ) (lab1 : ι → Fin 4), R0.card = r ∧
      (∀ u l, rowc C u l = rowc B u l) ∧ (∀ c l, hist C c l = hist B c l) ∧
      ∀ u, 50 * (R0.filter fun c => C u c ≠ lab1 u).card ≤ r := by
  have hGpos : 0 < G.card := by omega
  have hrG : 4 * r ≤ G.card := by omega
  obtain ⟨n, lab1, hnm, hnrow, hncol, hndis⟩ := reservoir_mult B lab0 G hG r hr150 hGr
  obtain ⟨c0, hc0⟩ := Finset.card_pos.1 hGpos
  obtain ⟨L, hL⟩ : ∃ L, L = G.card := ⟨_, rfl⟩
  rw [← hL] at hrG
  obtain ⟨m, hm⟩ : ∃ m : ι → Fin 4 → ℕ, m = fun u b => (G.filter fun c => B u c = b).card := ⟨_, rfl⟩
  have hnm' : ∀ u b, n u b ≤ m u b := fun u b => by rw [hm]; exact hnm u b
  have hmsum : ∀ u, ∑ b, m u b = L := by
    intro u; rw [hm, hL]; exact (Finset.card_eq_sum_card_fiberwise (fun _ _ => mem_coe.2 (mem_univ _))).symm
  have hmcol : ∀ b, ∑ u, m u b = L * hist B c0 b := by
    intro b
    rw [hm]
    have := dbl G (fun u c => B u c = b)
    rw [← this]
    show ∑ c ∈ G, hist B c b = L * hist B c0 b
    rw [Finset.sum_congr rfl (fun c hc => (hG c hc c0 hc0 b : hist B c b = hist B c0 b)),
      Finset.sum_const, smul_eq_mul, hL]
  obtain ⟨X1, hX1r, hX1c⟩ := realise n r (fun b => hist B c0 b) hnrow (fun b => hncol c0 hc0 b)
  obtain ⟨X2, hX2r, hX2c⟩ := realise (fun u b => m u b - n u b) (L - r) (fun b => hist B c0 b)
    (fun u => by rw [Finset.sum_tsub_distrib _ (fun b _ => hnm' u b), hmsum, hnrow])
    (fun b => by rw [Finset.sum_tsub_distrib _ (fun u _ => hnm' u b), hmcol, hncol c0 hc0, Nat.sub_mul])
  have hcardG : Fintype.card (Fin r ⊕ Fin (L - r)) = Fintype.card {c // c ∈ G} := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe, ← hL]; omega
  obtain ⟨e, -⟩ : ∃ e : Fin r ⊕ Fin (L - r) ≃ {c // c ∈ G}, True := ⟨Fintype.equivOfCardEq hcardG, trivial⟩
  obtain ⟨C, hC⟩ : ∃ C : ι → κ → Fin 4,
      C = fun u c => if hc : c ∈ G then Sum.elim (X1 u) (X2 u) (e.symm ⟨c, hc⟩) else B u c := ⟨_, rfl⟩
  have hCe : ∀ u y, C u (e y).1 = Sum.elim (X1 u) (X2 u) y := by
    intro u y
    rw [hC]; simp only [dif_pos (e y).2]
    rw [Subtype.coe_eta, Equiv.symm_apply_apply]
  have hCn : ∀ u c, c ∉ G → C u c = B u c := by
    intro u c hc; rw [hC]; simp only [dif_neg hc]
  have hsumG : ∀ (f : κ → ℕ), ∑ c ∈ G, f c = ∑ j, f (e (Sum.inl j)).1 + ∑ j, f (e (Sum.inr j)).1 := by
    intro f
    rw [← Finset.sum_coe_sort G, ← e.sum_comp (fun i => f i.1), Fintype.sum_sum_type]
  let emb : Fin r ↪ κ := ⟨fun j => (e (Sum.inl j)).1, fun j j' h => by
    have := e.injective (Subtype.ext h); exact Sum.inl_injective this⟩
  refine ⟨C, (univ : Finset (Fin r)).map emb, lab1, by simp, ?_, ?_, ?_⟩
  ·
    intro u l
    unfold rowc
    rw [Finset.card_filter, Finset.card_filter,
      ← Finset.sum_filter_add_sum_filter_not univ (fun c => c ∈ G),
      ← Finset.sum_filter_add_sum_filter_not univ (fun c => c ∈ G) (fun c => if B u c = l then 1 else 0)]
    congr 1
    · have hfG : univ.filter (fun c => c ∈ G) = G := by ext; simp
      rw [hfG, hsumG (fun c => if C u c = l then 1 else 0)]
      simp only [hCe, Sum.elim_inl, Sum.elim_inr]
      rw [← Finset.card_filter, ← Finset.card_filter, hX1r, hX2r]
      have : ∑ c ∈ G, (if B u c = l then 1 else 0) = m u l := by
        rw [hm, ← Finset.card_filter]
      rw [this]; have := hnm' u l; omega
    · apply Finset.sum_congr rfl; intro c hc
      rw [hCn u c (mem_filter.1 hc).2]
  ·
    intro c l
    unfold hist
    by_cases hc : c ∈ G
    · obtain ⟨y, hy⟩ : ∃ y, (e y).1 = c := ⟨e.symm ⟨c, hc⟩, by simp⟩
      subst hy
      simp only [hCe]
      have hBc : hist B (e y).1 l = hist B c0 l := hG _ (e y).2 c0 hc0 l
      unfold hist at hBc
      rw [hBc]
      rcases y with j | j
      · exact hX1c j l
      · exact hX2c j l
    · congr 1; ext u; simp only [mem_filter, mem_univ, true_and]; rw [hCn u c hc]
  ·
    intro u
    rw [Finset.filter_map, Finset.card_map]
    have e1 : (univ.filter ((fun c => C u c ≠ lab1 u) ∘ emb)) = univ.filter fun j => X1 u j ≠ lab1 u := by
      ext j; simp only [mem_filter, mem_univ, true_and, Function.comp]
      show C u (e (Sum.inl j)).1 ≠ lab1 u ↔ _
      rw [hCe]; rfl
    rw [e1, card_ne_eq, card_univ, Fintype.card_fin, hX1r]
    exact hndis u
theorem mat_main (A : ι → κ → Fin 4) (lab0 : ι → Fin 4) :
    ∃ (C : ι → κ → Fin 4) (R0 : Finset κ) (lab1 : ι → Fin 4),
      (∀ u l, rowc C u l = rowc A u l) ∧ (∀ c l, hist C c l % 2 = hist A c l % 2) ∧
      (∀ u, 50 * (R0.filter fun c => C u c ≠ lab1 u).card ≤ R0.card) ∧
      128 * Fintype.card κ ≤ 27328512 * (R0.card + 150) +
        ∑ u, (univ.filter fun c => A u c ≠ lab0 u).card := by
  obtain ⟨B, hadm, hB3⟩ := balance A
  obtain ⟨G, hG, hGbig⟩ := pick_class B lab0 hB3
  have hDsum : ∑ c, dis B lab0 c = ∑ u, (univ.filter fun c => A u c ≠ lab0 u).card := by
    unfold dis
    rw [dbl univ (fun u c => B u c ≠ lab0 u)]
    apply Finset.sum_congr rfl; intro u _
    rw [card_ne_eq, card_ne_eq]
    have := hadm.1 u (lab0 u)
    unfold rowc at this
    rw [this]
  obtain ⟨L, hL⟩ : ∃ L, L = G.card := ⟨_, rfl⟩
  obtain ⟨dG, hdG⟩ : ∃ dG, dG = ∑ c ∈ G, dis B lab0 c := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ u, (univ.filter fun c => A u c ≠ lab0 u).card := ⟨_, rfl⟩
  have hGbig' : (128 * Fintype.card κ : ℤ) ≤ 64 * (128 * (L : ℤ) - (dG : ℤ)) + (D : ℤ) := by
    rw [hL, hdG, hD, ← hDsum]; push_cast; exact hGbig
  have hGbigN : 128 * Fintype.card κ ≤ 64 * (128 * L - dG) + D := by omega
  by_cases hr0 : (128 * L - dG - 1) / 64051200 = 0
  · refine ⟨B, ∅, lab0, hadm.1, hadm.2, by simp, ?_⟩
    simp only [card_empty]
    rw [← hD]
    omega
  · obtain ⟨C, R0, lab1, hR0, hrow, hcol, hres⟩ := reservoir B lab0 G hG
      (150 * ((128 * L - dG - 1) / 64051200)) (dvd_mul_right _ _) (by rw [← hL, ← hdG]; omega)
    refine ⟨C, R0, lab1, fun u l => (hrow u l).trans (hadm.1 u l), fun c l => by rw [hcol]; exact hadm.2 c l,
      fun u => by rw [hR0]; exact hres u, ?_⟩
    rw [hR0, ← hD]
    omega
end Combine
end Bal
namespace RepairD
open Finset Classical
open OverfullExplicit.Leaves.B1.B1 (Col Cov)
noncomputable section
noncomputable def alpha : ℝ := 1 / 2 ^ 35
noncomputable def lamSel : ℝ := 1 / 50
def Nmove : ℕ := 25
noncomputable def lamSize : ℝ := 1 / 2 ^ 21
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
def B1H : Prop :=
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
def HypP (Δ : ℕ) [Fintype W] (J : SimpleGraph W) [DecidableRel J.Adj] (part : W → Option (Fin 4))
    (p : Fin 4 → ℕ) : Prop :=
  (∀ x y, J.Adj x y → part x = none ∨ part y = none ∨ part x ≠ part y) ∧
  (∀ u, part u = none → J.degree u = Δ) ∧ (({u | part u = none}.ncard : ℝ) ≤ alpha * Δ) ∧
  (∀ v, part v ≠ none → (J.degree v : ℝ) ≤ alpha * Δ) ∧ ((J.edgeFinset.card : ℝ) ≤ alpha * Δ ^ 2) ∧
  (∀ i, (∑ v, if part v = some i then J.degree v else 0) % 2 = Δ * p i % 2) ∧
  CutOdd Δ J part p ∧ CutEven Δ J part p
def Near (Δ : ℕ) (J : SimpleGraph W) (part : W → Option (Fin 4)) (p : Fin 4 → ℕ) : Prop :=
  ∃ f : W → W → Fin Δ, Col J f ∧ {c | ¬ Good J part p f c}.ncard ≤ 2
def Sparse (Δ : ℕ) (J : SimpleGraph W) (part : W → Option (Fin 4)) : Prop :=
  (∀ u, part u = none →
    ({w | J.Adj u w ∧ ¬ (part w ≠ none ∧ {x | J.Adj w x}.ncard = 1)}.ncard : ℝ) ≤ 41 * alpha * Δ) ∧
  ∀ u, part u = none → ∀ i : Fin 4, 8 * alpha * Δ ≤ ({w | J.Adj u w ∧ part w = some i}.ncard : ℝ) →
    ∀ w, J.Adj u w → part w = some i → (part w ≠ none ∧ {x | J.Adj w x}.ncard = 1)
def Hyp3 (Δ : ℕ) [Fintype W] (J : SimpleGraph W) [DecidableRel J.Adj] (part : W → Option (Fin 4))
    (p : Fin 4 → ℕ) : Prop :=
  HypP Δ J part p ∧ Sparse Δ J part
noncomputable def aPart (Δ : ℕ) (J : SimpleGraph W) (part : W → Option (Fin 4)) (u : W) (i : Fin 4) : ℝ :=
  ({w | J.Adj u w ∧ part w = some i}.ncard : ℝ) / Δ
def SwAdj (Δ : ℕ) [Fintype W] (J : SimpleGraph W) (part : W → Option (Fin 4)) (i j : Fin 4) : Prop :=
  i ≠ j ∧ (4 : ℝ) <
    ∑ u, if part u = none then max (min (aPart Δ J part u i) (aPart Δ J part u j) - 8 * alpha) 0 else 0
noncomputable def rep (R : Fin 4 → Fin 4 → Prop) (i : Fin 4) : Fin 4 :=
  (univ.filter fun j => Relation.EqvGen R i j).min' ⟨i, by simp [Relation.EqvGen.refl]⟩
def CombGood (Δ : ℕ) (J : SimpleGraph W) (part : W → Option (Fin 4)) (p : Fin 4 → ℕ)
    (rep : Fin 4 → Fin 4) (g : W → W → Fin Δ) : Prop :=
  ∀ c : Fin Δ, (∀ u, part u = none → Cov J g c u) ∧
    ∀ r, (cnt J g c (fun v => ∃ i, part v = some i ∧ rep i = r) + ∑ i ∈ univ.filter (fun i => rep i = r), p i) % 2 = 0
def crossG (J : SimpleGraph W) (lab : W → Fin 4) : SimpleGraph W where
  Adj x y := J.Adj x y ∧ lab x ≠ lab y
  symm := ⟨fun x y h => ⟨h.1.symm, fun e => h.2 e.symm⟩⟩
  loopless := ⟨fun x h => h.1.ne rfl⟩
def pAssign (part : W → Option (Fin 4)) (p : Fin 4 → ℕ) (rep : Fin 4 → Fin 4) (lab : W → Fin 4) :
    Fin 4 → ℕ :=
  fun r => (∑ i ∈ univ.filter (fun i => rep i = r), p i) + {u | part u = none ∧ lab u = r}.ncard
def CutCond (Δ : ℕ) (K : SimpleGraph W) (lab : W → Fin 4) (p' : Fin 4 → ℕ) : Prop :=
  ∀ I : Finset (Fin 4),
    let B := {x : W × W | K.Adj x.1 x.2 ∧ lab x.1 ∈ I ∧ lab x.2 ∉ I}.ncard
    let d : W → ℕ := fun v => {w | K.Adj v w ∧ (lab v ∈ I ↔ lab w ∉ I)}.ncard
    ((∑ i ∈ I, p' i) % 2 = 1 → Δ ≤ B) ∧ ((∑ i ∈ I, p' i) % 2 = 0 → ∀ v, 2 * d v ≤ B)
def XHyp (Δ : ℕ) (K : SimpleGraph W) (lab : W → Fin 4) (p' : Fin 4 → ℕ) (φ : W → W → Fin Δ)
    (M R0 : Finset (Fin Δ)) : Prop :=
  Col K φ ∧ M.card ≤ 2 ∧ Disjoint M R0 ∧
  (∀ c, c ∉ M → ∀ i, (cnt K φ c (fun v => lab v = i) + p' i) % 2 = 0) ∧
  (∀ i, {x : W × W | lab x.1 = i ∧ K.Adj x.1 x.2}.ncard % 2 = Δ * p' i % 2) ∧
  CutCond Δ K lab p' ∧
  (3 * lamSize * Δ ≤ (R0.card : ℝ)) ∧
  ∀ v, ((R0.filter fun c => Cov K φ c v).card : ℝ) ≤ lamSel * R0.card + Nmove
def XConcl (Δ : ℕ) (K : SimpleGraph W) (lab : W → Fin 4) (p' : Fin 4 → ℕ) (φ φ' : W → W → Fin Δ)
    (Sel : Finset (Fin Δ)) : Prop :=
  Col K φ' ∧ (∀ x y, K.Adj x y → (φ' x y ∈ Sel ↔ φ x y ∈ Sel)) ∧
  (∀ x y, K.Adj x y → φ x y ∉ Sel → φ' x y = φ x y) ∧
  (∀ c i, (cnt K φ' c (fun v => lab v = i) + p' i) % 2 = 0) ∧
  ∀ v, 2 * ((Sel.filter fun c => Cov K φ' c v).card : ℝ) + 82 * alpha * Δ < Sel.card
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
lemma KG_sw_other {a b c d : Fin Δ} (F : W → Prop) (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) :
    KG J (sw g a b F) c d = KG J g c d := by
  have key : ∀ t : Fin Δ, (Equiv.swap a b t = c ∨ Equiv.swap a b t = d) ↔ (t = c ∨ t = d) := by
    intro t
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne hca hcb,
      Equiv.swap_apply_of_ne_of_ne hda hdb]
  ext v w
  simp only [KG, sw]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, ?_⟩
    · by_cases hv : F v
      · rw [if_pos hv] at h2; exact (key _).1 h2
      · rw [if_neg hv] at h2; exact h2
    · by_cases hw : F w
      · rw [if_pos hw] at h3; exact (key _).1 h3
      · rw [if_neg hw] at h3; exact h3
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, ?_⟩
    · by_cases hv : F v
      · rw [if_pos hv]; exact (key _).2 h2
      · rw [if_neg hv]; exact h2
    · by_cases hw : F w
      · rw [if_pos hw]; exact (key _).2 h3
      · rw [if_neg hw]; exact h3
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
lemma iota_of_reach (hc : Col J g) {a b : Fin Δ} (hab : a ≠ b) {v v' : W} (hv : IsEnd J g a b v)
    (hv' : IsEnd J g a b v') (hne : v' ≠ v) (hr : (KG J g a b).Reachable v v') :
    iota J g a b v = v' ∧ iota J g a b v' = v := by
  have h1 : v' = iota J g a b v := iota_unique hc hab hv hv' hne hr
  refine ⟨h1.symm, ?_⟩
  rw [h1, iota_inv hc hab hv]
lemma card_filter_pair {x y : W} (hxy : x ≠ y) (q : W → Prop) :
    (({x, y} : Finset W).filter q).card = (if q x then 1 else 0) + (if q y then 1 else 0) := by
  rw [Finset.filter_insert, Finset.filter_singleton]
  by_cases hx : q x <;> by_cases hy : q y
  · simp [hx, hy, hxy]
  · simp [hx, hy]
  · simp [hx, hy]
  · simp [hx, hy]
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
lemma parent_exists (R : Fin 4 → Fin 4 → Prop) (hs : ∀ i j, R i j → R j i) (hi : ∀ i j, R i j → i ≠ j)
    {l : Fin 4} (hl : l ≠ rep R l) :
    ∃ w, R l w ∧ (SimpleGraph.fromRel R).dist w (rep R l) < (SimpleGraph.fromRel R).dist l (rep R l) := by
  set G := SimpleGraph.fromRel R with hG
  have hreach : ∀ a b, Relation.EqvGen R a b → G.Reachable a b := by
    intro a b h
    induction h with
    | rel x y h => exact SimpleGraph.Adj.reachable (by simp [hG, SimpleGraph.fromRel_adj, hi _ _ h, h])
    | refl x => exact SimpleGraph.Reachable.refl x
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  have hr := hreach _ _ (eqv_rep R l)
  generalize rep R l = r at hl hr ⊢
  obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_dist
  cases q with
  | nil => exact absurd rfl hl
  | cons h q' =>
    rename_i w
    refine ⟨w, ?_, ?_⟩
    · have := h
      simp only [hG, SimpleGraph.fromRel_adj] at this
      rcases this.2 with h1 | h1
      · exact h1
      · exact hs _ _ h1
    · have := SimpleGraph.dist_le q'
      simp only [SimpleGraph.Walk.length_cons] at hq
      omega
lemma card_filter_eq_ncard {α : Type*} [Fintype α] (q : α → Prop) :
    (univ.filter q).card = {a | q a}.ncard := by
  rw [← Set.ncard_coe_finset]; congr 1; ext a; simp
theorem tree_fix (R : Fin 4 → Fin 4 → Prop) (hs : ∀ i j, R i j → R j i) (hi : ∀ i j, R i j → i ≠ j)
    (bad : σ → Fin Δ → Fin 4 → Prop)
    (sw : ∀ s, ∀ i j, R i j → ∀ c₁ c₂, c₁ ≠ c₂ → ∃ s', ∀ c l,
      (bad s' c l ↔ (bad s c l ↔ ¬ ((c = c₁ ∨ c = c₂) ∧ (l = i ∨ l = j)))))
    (heven : ∀ s l, Even {c | bad s c l}.ncard) :
    ∀ s, (∀ c r, Even {l | rep R l = r ∧ bad s c l}.ncard) → ∃ s', ∀ c l, ¬ bad s' c l := by
  let lv : Fin 4 → ℕ := fun l => (SimpleGraph.fromRel R).dist l (rep R l)
  let B : σ → Fin 4 → Finset (Fin Δ) := fun s l => univ.filter fun c => bad s c l
  have hB : ∀ s l c, c ∈ B s l ↔ bad s c l := fun s l c => by simp [B]
  intro s
  induction hμ : ∑ l, lv l * (B s l).card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
  intro hcomp
  by_cases hd : ∃ l, l ≠ rep R l ∧ ∃ c, bad s c l
  · obtain ⟨l, hl, c0, hc0⟩ := hd
    obtain ⟨c1, hc1, c2, hc2, h12⟩ := Finset.one_lt_card.1 (by
      have he : Even (B s l).card := by simpa [B, card_filter_eq_ncard] using heven s l
      have hp : 0 < (B s l).card := Finset.card_pos.2 ⟨c0, (hB s l c0).2 hc0⟩
      obtain ⟨k, hk⟩ := he; omega : 1 < (B s l).card)
    rw [hB] at hc1 hc2
    obtain ⟨w, hlw, hdw⟩ := parent_exists R hs hi hl
    have hrepw : rep R w = rep R l :=
      rep_eq_of_eqv R (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hlw))
    have hlw' : l ≠ w := hi _ _ hlw
    obtain ⟨s', hs'⟩ := sw s l w hlw c1 c2 h12
    have hcomp' : ∀ c r, Even {l' | rep R l' = r ∧ bad s' c l'}.ncard := by
      intro c r
      have hset : {l' | rep R l' = r ∧ bad s' c l'} = symmDiff {l' | rep R l' = r ∧ bad s c l'}
          {l' | rep R l' = r ∧ (c = c1 ∨ c = c2) ∧ (l' = l ∨ l' = w)} := by
        ext l'; simp only [Set.mem_symmDiff, Set.mem_setOf_eq, hs' c l']; tauto
      have hT : Even {l' | rep R l' = r ∧ (c = c1 ∨ c = c2) ∧ (l' = l ∨ l' = w)}.ncard := by
        by_cases h : rep R l = r ∧ (c = c1 ∨ c = c2)
        · have : {l' | rep R l' = r ∧ (c = c1 ∨ c = c2) ∧ (l' = l ∨ l' = w)} = {l, w} := by
            ext l'
            simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
            refine ⟨fun h' => h'.2.2, ?_⟩
            rintro (rfl | rfl)
            · exact ⟨h.1, h.2, Or.inl rfl⟩
            · exact ⟨hrepw ▸ h.1, h.2, Or.inr rfl⟩
          rw [this, Set.ncard_pair hlw']; decide
        · have : {l' | rep R l' = r ∧ (c = c1 ∨ c = c2) ∧ (l' = l ∨ l' = w)} = ∅ := by
            ext l'
            simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
            rintro ⟨hr, hc, rfl | rfl⟩
            · exact h ⟨hr, hc⟩
            · exact h ⟨hrepw ▸ hr, hc⟩
          simp [this]
      rw [hset, Nat.even_iff, KempeB1.ncard_symmDiff_parity _ _ (Set.toFinite _) (Set.toFinite _)]
      have h1 := Nat.even_iff.1 (hcomp c r)
      have h2 := Nat.even_iff.1 hT
      omega
    have hle : ∀ l', (B s' l').card + (if l' = l then 2 else 0) ≤
        (B s l').card + (if l' = w then 2 else 0) := by
      intro l'
      by_cases h1 : l' = l
      · subst h1
        have hsub : B s' l' ⊆ B s l' \ {c1, c2} := by
          intro c hc
          rw [hB, hs' c l'] at hc
          have hnc : ¬ (c = c1 ∨ c = c2) := fun hc' =>
            hc.1 (hc'.elim (fun h => h ▸ hc1) (fun h => h ▸ hc2)) ⟨hc', Or.inl rfl⟩
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, hB]
          exact ⟨hc.2 fun h => hnc h.1, hnc⟩
        have hpair : ({c1, c2} : Finset (Fin Δ)) ⊆ B s l' := by
          intro c hc
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl <;> simpa [hB]
        have := Finset.card_le_card hsub
        rw [Finset.card_sdiff_of_subset hpair, Finset.card_pair h12] at this
        rw [if_pos rfl, if_neg hlw']
        have := Finset.card_le_card hpair
        rw [Finset.card_pair h12] at this
        omega
      · rw [if_neg h1]
        have hsub : B s' l' ⊆ B s l' ∪ (if l' = w then {c1, c2} else ∅) := by
          intro c hc
          rw [hB, hs' c l'] at hc
          by_cases h2 : l' = w
          · rw [if_pos h2]
            by_cases hc' : c = c1 ∨ c = c2
            · exact Finset.mem_union_right _ (by simpa using hc')
            · exact Finset.mem_union_left _ ((hB _ _ _).2 (hc.2 fun h => hc' h.1))
          · exact Finset.mem_union_left _ ((hB _ _ _).2 (hc.2 fun h => h.2.elim h1 h2))
        refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
        split_ifs
        · exact Nat.add_le_add_left Finset.card_le_two _
        · simp
    have hlt : ∑ l', lv l' * (B s' l').card < n := by
      have hsum := Finset.sum_le_sum (fun l' (_ : l' ∈ univ) => Nat.mul_le_mul_left (lv l') (hle l'))
      simp only [Nat.mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true] at hsum
      have hlv : lv w < lv l := by simp only [lv, hrepw]; exact hdw
      omega
    exact ih _ hlt s' rfl hcomp'
  · push Not at hd
    refine ⟨s, fun c l hb => ?_⟩
    by_cases hl : l = rep R l
    · have := hcomp c l
      have hset : {l' | rep R l' = l ∧ bad s c l'} = {l} := by
        ext l'
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨h1, h2⟩
          by_contra hne
          exact hd l' (by rw [h1]; exact hne) c h2
        · rintro rfl; exact ⟨hl.symm, hb⟩
      rw [hset, Set.ncard_singleton] at this
      exact absurd this (by decide)
    · exact hd l hl c hb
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
lemma sum_mod_two {ι : Type*} (s : Finset ι) (x : ι → ℕ) :
    (∑ i ∈ s, (x i % 2)) % 2 = (∑ i ∈ s, x i) % 2 := by
  rw [Finset.sum_nat_mod, Finset.sum_nat_mod (f := x)]; simp
lemma SwAdj_symm (i j : Fin 4) (h : SwAdj Δ J part i j) : SwAdj Δ J part j i := by
  refine ⟨h.1.symm, ?_⟩
  have := h.2
  simpa only [min_comm] using this
end Common
section Step6Defs
variable {W : Type}
def relG (r : W → W → Prop) : SimpleGraph W where
  Adj x y := x ≠ y ∧ (r x y ∨ r y x)
  symm := ⟨fun x y h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩
lemma relG_adj {r : W → W → Prop} (hs : ∀ x y, r x y → r y x) (hi : ∀ x y, r x y → x ≠ y) {x y : W} :
    (relG r).Adj x y ↔ r x y := by
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact hs _ _ h
  · intro h; exact ⟨hi _ _ h, Or.inl h⟩
def isLeaf (J : SimpleGraph W) (part : W → Option (Fin 4)) (w : W) : Prop :=
  part w ≠ none ∧ {x | J.Adj w x}.ncard = 1
def LkE (J : SimpleGraph W) (part : W → Option (Fin 4)) (lab : W → Fin 4) (x y : W) : Prop :=
  J.Adj x y ∧ lab x = lab y ∧ ((part x = none ∧ isLeaf J part y) ∨ (part y = none ∧ isLeaf J part x))
def AeE (J : SimpleGraph W) (part : W → Option (Fin 4)) (lab : W → Fin 4) (x y : W) : Prop :=
  J.Adj x y ∧ lab x = lab y ∧ (part x = none ∨ part y = none) ∧ ¬ LkE J part lab x y
lemma LkE_symm {J : SimpleGraph W} {part : W → Option (Fin 4)} {lab : W → Fin 4} {x y : W}
    (h : LkE J part lab x y) : LkE J part lab y x :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
lemma AeE_symm {J : SimpleGraph W} {part : W → Option (Fin 4)} {lab : W → Fin 4} {x y : W}
    (h : AeE J part lab x y) : AeE J part lab y x :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, fun h' => h.2.2.2 (LkE_symm h')⟩
def J1g (J : SimpleGraph W) (part : W → Option (Fin 4)) (lab : W → Fin 4) : SimpleGraph W :=
  relG fun x y => (J.Adj x y ∧ lab x ≠ lab y) ∨ AeE J part lab x y
def J2g (J : SimpleGraph W) (part : W → Option (Fin 4)) (lab : W → Fin 4) : SimpleGraph W :=
  relG fun x y => ((J.Adj x y ∧ lab x ≠ lab y) ∨ AeE J part lab x y) ∨ LkE J part lab x y
lemma J1g_adj {J : SimpleGraph W} {part : W → Option (Fin 4)} {lab : W → Fin 4} {x y : W} :
    (J1g J part lab).Adj x y ↔ (J.Adj x y ∧ lab x ≠ lab y) ∨ AeE J part lab x y := by
  apply relG_adj
  · rintro x y (h | h)
    · exact Or.inl ⟨h.1.symm, fun e => h.2 e.symm⟩
    · exact Or.inr (AeE_symm h)
  · rintro x y (h | h)
    · exact h.1.ne
    · exact h.1.ne
lemma J2g_adj {J : SimpleGraph W} {part : W → Option (Fin 4)} {lab : W → Fin 4} {x y : W} :
    (J2g J part lab).Adj x y ↔ ((J.Adj x y ∧ lab x ≠ lab y) ∨ AeE J part lab x y) ∨ LkE J part lab x y := by
  apply relG_adj
  · rintro x y ((h | h) | h)
    · exact Or.inl (Or.inl ⟨h.1.symm, fun e => h.2 e.symm⟩)
    · exact Or.inl (Or.inr (AeE_symm h))
    · exact Or.inr (LkE_symm h)
  · rintro x y ((h | h) | h)
    · exact h.1.ne
    · exact h.1.ne
    · exact h.1.ne
end Step6Defs
lemma alpha_nonneg : 0 ≤ alpha := by unfold alpha; positivity
lemma alpha_le_half : alpha ≤ 1 / 2 := by
  unfold alpha
  exact one_div_le_one_div_of_le (by norm_num) (by norm_num)
section DetachA
variable {W : Type} [Fintype W] {Δ : ℕ} (J : SimpleGraph W) [DecidableRel J.Adj]
  (part : W → Option (Fin 4))
lemma jd_ll {x y : W} : (Jd Δ J part).Adj (Sum.inl x) (Sum.inl y) ↔
    J.Adj x y ∧ (x, y) ∉ LinkE Δ J part ∧ (y, x) ∉ LinkE Δ J part := Iff.rfl
lemma jd_lr {x : W} {e : {e : W × W // e ∈ LinkE Δ J part}} :
    (Jd Δ J part).Adj (Sum.inl x) (Sum.inr e) ↔ e.1.1 = x := Iff.rfl
lemma jd_rl {x : W} {e : {e : W × W // e ∈ LinkE Δ J part}} :
    (Jd Δ J part).Adj (Sum.inr e) (Sum.inl x) ↔ e.1.1 = x := Iff.rfl
lemma jd_rr {e e' : {e : W × W // e ∈ LinkE Δ J part}} :
    ¬ (Jd Δ J part).Adj (Sum.inr e) (Sum.inr e') := id
lemma link_none {e : W × W} (h : e ∈ LinkE Δ J part) : part e.1 = none := h.1
lemma link_adj {e : W × W} (h : e ∈ LinkE Δ J part) : J.Adj e.1 e.2 := h.2.1
lemma link_some {e : W × W} (h : e ∈ LinkE Δ J part) : ∃ i, part e.2 = some i := by
  obtain ⟨i, hi, _⟩ := h.2.2; exact ⟨i, hi⟩
def lk (Δ : ℕ) (J : SimpleGraph W) (part : W → Option (Fin 4)) (x : W) : Set W :=
  {u | (u, x) ∈ LinkE Δ J part}
lemma ncard_nbr_U {u : W} (hu : part u = none) :
    {b | (Jd Δ J part).Adj (Sum.inl u) b}.ncard = {y | J.Adj u y}.ncard := by
  let g : W → Wd Δ J part := fun y =>
    if h : (u, y) ∈ LinkE Δ J part then Sum.inr ⟨(u, y), h⟩ else Sum.inl y
  have hinj : Function.Injective g := by
    intro y y' h
    by_cases h1 : (u, y) ∈ LinkE Δ J part <;> by_cases h2 : (u, y') ∈ LinkE Δ J part
    · simp only [g, dif_pos h1, dif_pos h2] at h
      exact (Prod.mk.inj (congrArg Subtype.val (Sum.inr.inj h))).2
    · simp only [g, dif_pos h1, dif_neg h2] at h; exact absurd h (by simp)
    · simp only [g, dif_neg h1, dif_pos h2] at h; exact absurd h (by simp)
    · simp only [g, dif_neg h1, dif_neg h2] at h; exact Sum.inl.inj h
  have himg : {b | (Jd Δ J part).Adj (Sum.inl u) b} = g '' {y | J.Adj u y} := by
    ext b
    constructor
    · intro hb
      rcases b with y | e
      · have hb' : J.Adj u y ∧ (u, y) ∉ LinkE Δ J part ∧ (y, u) ∉ LinkE Δ J part := hb
        exact ⟨y, hb'.1, by simp [g, hb'.2.1]⟩
      · have hb' : e.1.1 = u := hb
        refine ⟨e.1.2, ?_, ?_⟩
        · have := link_adj J part e.2; rw [hb'] at this; exact this
        · have he : (u, e.1.2) ∈ LinkE Δ J part := (Prod.ext_iff.2 ⟨hb', rfl⟩ : e.1 = (u, e.1.2)) ▸ e.2
          simp only [g, dif_pos he]
          exact congrArg Sum.inr (Subtype.ext (Prod.ext_iff.2 ⟨hb'.symm, rfl⟩))
    · rintro ⟨y, hy, rfl⟩
      simp only [g]
      split_ifs with h
      · exact rfl
      · refine ⟨hy, h, fun h' => ?_⟩
        obtain ⟨i, hi⟩ := link_some J part h'
        simp only at hi
        rw [hu] at hi; exact absurd hi (by simp)
  rw [himg, Set.ncard_image_of_injective _ hinj]
lemma ncard_nbr_U_part {u : W} (hu : part u = none) (o : Option (Fin 4)) :
    {b | (Jd Δ J part).Adj (Sum.inl u) b ∧ partd Δ J part b = o}.ncard =
      {y | J.Adj u y ∧ part y = o}.ncard := by
  let g : W → Wd Δ J part := fun y =>
    if h : (u, y) ∈ LinkE Δ J part then Sum.inr ⟨(u, y), h⟩ else Sum.inl y
  have hinj : Function.Injective g := by
    intro y y' h
    by_cases h1 : (u, y) ∈ LinkE Δ J part <;> by_cases h2 : (u, y') ∈ LinkE Δ J part
    · simp only [g, dif_pos h1, dif_pos h2] at h
      exact (Prod.mk.inj (congrArg Subtype.val (Sum.inr.inj h))).2
    · simp only [g, dif_pos h1, dif_neg h2] at h; exact absurd h (by simp)
    · simp only [g, dif_neg h1, dif_pos h2] at h; exact absurd h (by simp)
    · simp only [g, dif_neg h1, dif_neg h2] at h; exact Sum.inl.inj h
  have hpart : ∀ y, partd Δ J part (g y) = part y := by
    intro y
    by_cases h1 : (u, y) ∈ LinkE Δ J part
    · simp only [g, dif_pos h1]; rfl
    · simp only [g, dif_neg h1]; rfl
  have himg : {b | (Jd Δ J part).Adj (Sum.inl u) b ∧ partd Δ J part b = o} =
      g '' {y | J.Adj u y ∧ part y = o} := by
    ext b
    constructor
    · rintro ⟨hb, hbo⟩
      rcases b with y | e
      · have hb' : J.Adj u y ∧ (u, y) ∉ LinkE Δ J part ∧ (y, u) ∉ LinkE Δ J part := hb
        exact ⟨y, ⟨hb'.1, hbo⟩, by simp [g, hb'.2.1]⟩
      · have hb' : e.1.1 = u := hb
        have he : (u, e.1.2) ∈ LinkE Δ J part := (Prod.ext_iff.2 ⟨hb', rfl⟩ : e.1 = (u, e.1.2)) ▸ e.2
        refine ⟨e.1.2, ⟨?_, hbo⟩, ?_⟩
        · have := link_adj J part e.2; rw [hb'] at this; exact this
        · simp only [g, dif_pos he]
          exact congrArg Sum.inr (Subtype.ext (Prod.ext_iff.2 ⟨hb'.symm, rfl⟩))
    · rintro ⟨y, ⟨hy, hyo⟩, rfl⟩
      refine ⟨?_, by rw [hpart]; exact hyo⟩
      simp only [g]
      split_ifs with h
      · exact rfl
      · refine ⟨hy, h, fun h' => ?_⟩
        obtain ⟨i, hi⟩ := link_some J part h'
        simp only at hi
        rw [hu] at hi; exact absurd hi (by simp)
  rw [himg, Set.ncard_image_of_injective _ hinj]
lemma ncard_nbr_x {x : W} (hx : part x ≠ none) :
    {b | (Jd Δ J part).Adj (Sum.inl x) b}.ncard + (lk Δ J part x).ncard = {y | J.Adj x y}.ncard := by
  have h1 : {b | (Jd Δ J part).Adj (Sum.inl x) b} =
      Sum.inl '' {y | J.Adj x y ∧ (y, x) ∉ LinkE Δ J part} := by
    ext b
    rcases b with y | e
    · simp only [Set.mem_setOf_eq, Set.mem_image]
      constructor
      · intro hb
        have hb' : J.Adj x y ∧ (x, y) ∉ LinkE Δ J part ∧ (y, x) ∉ LinkE Δ J part := hb
        exact ⟨y, ⟨hb'.1, hb'.2.2⟩, rfl⟩
      · rintro ⟨y', ⟨h1, h2⟩, h3⟩
        have : y' = y := Sum.inl.inj h3
        subst this
        exact ⟨h1, fun hl => hx (link_none J part hl), h2⟩
    · simp only [Set.mem_setOf_eq, Set.mem_image]
      constructor
      · intro hb
        have hb' : e.1.1 = x := hb
        exact absurd (hb' ▸ link_none J part e.2) hx
      · rintro ⟨y', _, h3⟩; exact absurd h3 (by simp)
  have h2 : {y | J.Adj x y} = {y | J.Adj x y ∧ (y, x) ∉ LinkE Δ J part} ∪ lk Δ J part x := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_union, lk]
    constructor
    · intro hy
      by_cases hl : (y, x) ∈ LinkE Δ J part
      · exact Or.inr hl
      · exact Or.inl ⟨hy, hl⟩
    · rintro (⟨hy, _⟩ | hl)
      · exact hy
      · exact (link_adj J part hl).symm
  have hdisj : Disjoint {y | J.Adj x y ∧ (y, x) ∉ LinkE Δ J part} (lk Δ J part x) := by
    rw [Set.disjoint_left]
    rintro y ⟨_, h⟩ hl; exact h hl
  rw [h1, Set.ncard_image_of_injective _ Sum.inl_injective, h2,
    Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
lemma ncard_nbr_leaf (e : {e : W × W // e ∈ LinkE Δ J part}) :
    {b | (Jd Δ J part).Adj (Sum.inr e) b}.ncard = 1 := by
  have : {b | (Jd Δ J part).Adj (Sum.inr e) b} = {Sum.inl e.1.1} := by
    ext b
    rcases b with y | e'
    · simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · intro hb; exact (congrArg Sum.inl (show e.1.1 = y from hb)).symm
      · intro hb; exact (show e.1.1 = y from (Sum.inl.inj hb).symm)
    · simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · intro hb; exact absurd hb (jd_rr J part)
      · intro hb; exact absurd hb (by simp)
  rw [this, Set.ncard_singleton]
lemma lk_U {u : W} (hu : part u = none) : (lk Δ J part u) = ∅ := by
  ext w
  simp only [lk, Set.mem_empty_iff_false, iff_false]
  intro h
  obtain ⟨i, hi⟩ := link_some J part h
  simp only at hi
  rw [hu] at hi; exact absurd hi (by simp)
lemma deg_split (x : W) :
    {y | J.Adj x y}.ncard = {b | (Jd Δ J part).Adj (Sum.inl x) b}.ncard + (lk Δ J part x).ncard := by
  by_cases hx : part x = none
  · rw [ncard_nbr_U J part hx, lk_U J part hx]; simp
  · exact (ncard_nbr_x J part hx).symm
lemma sum_leaf (F : W → ℕ) :
    ∑ e : {e : W × W // e ∈ LinkE Δ J part}, F e.1.2 = ∑ x, F x * (lk Δ J part x).ncard := by
  rw [← Finset.sum_fiberwise (Finset.univ : Finset {e : W × W // e ∈ LinkE Δ J part})
    (fun e => e.1.2) (fun e => F e.1.2)]
  apply Finset.sum_congr rfl
  intro x _
  have : ∀ e ∈ (Finset.univ.filter fun e : {e : W × W // e ∈ LinkE Δ J part} => e.1.2 = x),
      F e.1.2 = F x := by
    intro e he; simp only [Finset.mem_filter] at he; rw [he.2]
  rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  rw [← Set.ncard_coe_finset]
  symm
  apply Set.ncard_congr (fun u hu => (⟨(u, x), hu⟩ : {e : W × W // e ∈ LinkE Δ J part}))
  · intro u hu; simp
  · intro a b _ _ h; exact (Prod.mk.inj (congrArg Subtype.val h)).1
  · intro e he
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at he
    refine ⟨e.1.1, ?_, ?_⟩
    · show (e.1.1, x) ∈ LinkE Δ J part
      rw [← he]; exact e.2
    · exact Subtype.ext (Prod.ext rfl he.symm)
end DetachA
section DetachB
variable {W : Type} [Fintype W] {Δ : ℕ} (J : SimpleGraph W) [DecidableRel J.Adj]
  (part : W → Option (Fin 4)) (p : Fin 4 → ℕ)
lemma one_le_alpha_mul (hΔ : 2 ^ 51 ≤ Δ) : (1 : ℝ) ≤ alpha * Δ := by
  unfold alpha
  have h1 : ((2 ^ 51 : ℕ) : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have h2 : (2 : ℝ) ^ 35 ≤ ((2 ^ 51 : ℕ) : ℝ) := by norm_num
  have hpos : (0 : ℝ) < 2 ^ 35 := by positivity
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hpos]
  linarith
lemma degd (a : Wd Δ J part) : (Jd Δ J part).degree a = {b | (Jd Δ J part).Adj a b}.ncard :=
  deg_eq_ncard (Jd Δ J part) a
lemma partd_inl (x : W) : partd Δ J part (Sum.inl x) = part x := rfl
lemma partd_inr (e : {e : W × W // e ∈ LinkE Δ J part}) : partd Δ J part (Sum.inr e) = part e.1.2 := rfl
lemma partd_inr_ne (e : {e : W × W // e ∈ LinkE Δ J part}) : part e.1.2 ≠ none := by
  obtain ⟨i, hi⟩ := link_some J part e.2
  rw [hi]; simp
lemma sumdeg_filter (G : Option (Fin 4) → ℕ) :
    ∑ a : Wd Δ J part, G (partd Δ J part a) * (Jd Δ J part).degree a =
      ∑ x : W, G (part x) * J.degree x := by
  rw [Fintype.sum_sum_type]
  have h1 : ∑ e : {e : W × W // e ∈ LinkE Δ J part}, G (partd Δ J part (Sum.inr e)) * (Jd Δ J part).degree (Sum.inr e)
      = ∑ x : W, G (part x) * (lk Δ J part x).ncard := by
    rw [← sum_leaf J part (fun x => G (part x))]
    apply Finset.sum_congr rfl; intro e _
    rw [degd, ncard_nbr_leaf]; simp [partd_inr]
  rw [h1, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _
  rw [partd_inl, degd, ← mul_add, deg_eq_ncard J x, deg_split J part x]
lemma hyp1_d' (h1 : ∀ x y, J.Adj x y → part x = none ∨ part y = none ∨ part x ≠ part y) :
    ∀ a b, (Jd Δ J part).Adj a b →
    partd Δ J part a = none ∨ partd Δ J part b = none ∨ partd Δ J part a ≠ partd Δ J part b := by
  intro a b hab
  rcases a with x | e <;> rcases b with y | e'
  · exact h1 x y ((jd_ll J part).1 hab).1
  · left
    have h := link_none J part e'.2
    have h' := (jd_lr J part).1 hab
    rw [h'] at h; exact h
  · right; left
    have h := link_none J part e.2
    have h' := (jd_rl J part).1 hab
    rw [h'] at h; exact h
  · exact absurd hab (jd_rr J part)
lemma hyp2_d (hdeg : ∀ u, part u = none → J.degree u = Δ) :
    ∀ a, partd Δ J part a = none → (Jd Δ J part).degree a = Δ := by
  intro a ha
  rcases a with u | e
  · rw [degd, ncard_nbr_U J part ha, ← deg_eq_ncard J u]; exact hdeg u ha
  · exact absurd ha (partd_inr_ne J part e)
lemma hyp3_d (h3 : ({u | part u = none}.ncard : ℝ) ≤ alpha * Δ) :
    ({a | partd Δ J part a = none}.ncard : ℝ) ≤ alpha * Δ := by
  have : {a | partd Δ J part a = none} = Sum.inl '' {u | part u = none} := by
    ext a
    rcases a with x | e
    · simp [partd_inl]
    · simp only [Set.mem_setOf_eq, Set.mem_image]
      constructor
      · intro h; exact absurd h (partd_inr_ne J part e)
      · rintro ⟨_, _, h⟩; exact absurd h (by simp)
  rw [this, Set.ncard_image_of_injective _ Sum.inl_injective]; exact h3
lemma hyp4_d (hΔ : 2 ^ 51 ≤ Δ) (h4 : ∀ v, part v ≠ none → (J.degree v : ℝ) ≤ alpha * Δ) :
    ∀ a, partd Δ J part a ≠ none → ((Jd Δ J part).degree a : ℝ) ≤ alpha * Δ := by
  intro a ha
  rcases a with x | e
  · have h1 := ncard_nbr_x J part (Δ := Δ) (x := x) ha
    have h2 := h4 x ha
    rw [degd]
    have : {b | (Jd Δ J part).Adj (Sum.inl x) b}.ncard ≤ J.degree x := by
      rw [deg_eq_ncard J x]; omega
    exact le_trans (by exact_mod_cast this) h2
  · rw [degd, ncard_nbr_leaf]
    have := one_le_alpha_mul hΔ
    simpa using this
lemma hyp5_d (h5 : (J.edgeFinset.card : ℝ) ≤ alpha * Δ ^ 2) :
    ((Jd Δ J part).edgeFinset.card : ℝ) ≤ alpha * Δ ^ 2 := by
  have h := sumdeg_filter J part (Δ := Δ) (fun _ => 1)
  simp only [one_mul] at h
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges, SimpleGraph.sum_degrees_eq_twice_card_edges] at h
  have : (Jd Δ J part).edgeFinset.card = J.edgeFinset.card := by omega
  rw [this]; exact h5
lemma hyp6_d (h6 : ∀ i, (∑ v, if part v = some i then J.degree v else 0) % 2 = Δ * p i % 2) :
    ∀ i, (∑ a, if partd Δ J part a = some i then (Jd Δ J part).degree a else 0) % 2 = Δ * p i % 2 := by
  intro i
  have h := sumdeg_filter J part (Δ := Δ) (fun o => if o = some i then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul] at h
  rw [h]; exact h6 i
lemma sparse_d1 (hα : 0 ≤ alpha * Δ) (hU : ({u | part u = none}.ncard : ℝ) ≤ alpha * Δ) :
    ∀ u, partd Δ J part u = none →
    (({w | (Jd Δ J part).Adj u w ∧ ¬ (partd Δ J part w ≠ none ∧ {x | (Jd Δ J part).Adj w x}.ncard = 1)}.ncard : ℝ) ≤ 41 * alpha * Δ) := by
  intro a ha
  rcases a with u | e
  · have hu : part u = none := ha
    let T : Fin 4 → Set W := fun i => {y | J.Adj u y ∧ part y = some i ∧
      ¬ (8 * alpha * Δ ≤ ({x | J.Adj u x ∧ part x = some i}.ncard : ℝ))}
    have hT : ∀ i, ((T i).ncard : ℝ) ≤ 8 * alpha * Δ := by
      intro i
      by_cases hl : 8 * alpha * Δ ≤ ({x | J.Adj u x ∧ part x = some i}.ncard : ℝ)
      · have : T i = ∅ := by
          ext y; simp only [T, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨_, _, h⟩; exact h hl
        rw [this]; simp; linarith
      · have hsub : T i ⊆ {x | J.Adj u x ∧ part x = some i} := fun y hy => ⟨hy.1, hy.2.1⟩
        have := Set.ncard_le_ncard hsub (Set.toFinite _)
        have h2 : (({x | J.Adj u x ∧ part x = some i}.ncard : ℕ) : ℝ) < 8 * alpha * Δ := not_le.1 hl
        calc ((T i).ncard : ℝ) ≤ ({x | J.Adj u x ∧ part x = some i}.ncard : ℝ) := by exact_mod_cast this
          _ ≤ 8 * alpha * Δ := h2.le
    have hsub : {b | (Jd Δ J part).Adj (Sum.inl u) b ∧
        ¬ (partd Δ J part b ≠ none ∧ {x | (Jd Δ J part).Adj b x}.ncard = 1)} ⊆
        Sum.inl '' ({u | part u = none} ∪ T 0 ∪ T 1 ∪ T 2 ∪ T 3) := by
      rintro b ⟨hb, hnl⟩
      rcases b with y | e
      · have hb' : J.Adj u y ∧ (u, y) ∉ LinkE Δ J part ∧ (y, u) ∉ LinkE Δ J part := hb
        refine ⟨y, ?_, rfl⟩
        rcases hpy : part y with _ | i
        · exact Or.inl (Or.inl (Or.inl (Or.inl hpy)))
        · have hnl' : ¬ (8 * alpha * Δ ≤ ({x | J.Adj u x ∧ part x = some i}.ncard : ℝ)) := by
            intro hl
            exact hb'.2.1 ⟨hu, hb'.1, i, hpy, hl⟩
          have hy : y ∈ T i := ⟨hb'.1, hpy, hnl'⟩
          fin_cases i
          · exact Or.inl (Or.inl (Or.inl (Or.inr hy)))
          · exact Or.inl (Or.inl (Or.inr hy))
          · exact Or.inl (Or.inr hy)
          · exact Or.inr hy
      · exfalso
        exact hnl ⟨partd_inr_ne J part e, ncard_nbr_leaf J part e⟩
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_image_of_injective _ Sum.inl_injective] at h1
    have h2 := Set.ncard_union_le ({u | part u = none} ∪ T 0 ∪ T 1 ∪ T 2) (T 3)
    have h3 := Set.ncard_union_le ({u | part u = none} ∪ T 0 ∪ T 1) (T 2)
    have h4 := Set.ncard_union_le ({u | part u = none} ∪ T 0) (T 1)
    have h5 := Set.ncard_union_le ({u | part u = none}) (T 0)
    have : (({u | part u = none} ∪ T 0 ∪ T 1 ∪ T 2 ∪ T 3).ncard : ℝ) ≤
        ({u | part u = none}.ncard : ℝ) + (T 0).ncard + (T 1).ncard + (T 2).ncard + (T 3).ncard := by
      exact_mod_cast (by omega : ({u | part u = none} ∪ T 0 ∪ T 1 ∪ T 2 ∪ T 3).ncard ≤
        {u | part u = none}.ncard + (T 0).ncard + (T 1).ncard + (T 2).ncard + (T 3).ncard)
    have := hT 0; have := hT 1; have := hT 2; have := hT 3
    calc (({b | (Jd Δ J part).Adj (Sum.inl u) b ∧
        ¬ (partd Δ J part b ≠ none ∧ {x | (Jd Δ J part).Adj b x}.ncard = 1)}.ncard : ℕ) : ℝ)
        ≤ (({u | part u = none} ∪ T 0 ∪ T 1 ∪ T 2 ∪ T 3).ncard : ℝ) := by exact_mod_cast h1
      _ ≤ 41 * alpha * Δ := by linarith
  · exact absurd ha (partd_inr_ne J part e)
lemma sparse_d2 : ∀ u, partd Δ J part u = none → ∀ i : Fin 4,
    8 * alpha * Δ ≤ (({w | (Jd Δ J part).Adj u w ∧ partd Δ J part w = some i}.ncard : ℕ) : ℝ) →
    ∀ w, (Jd Δ J part).Adj u w → partd Δ J part w = some i →
      (partd Δ J part w ≠ none ∧ {x | (Jd Δ J part).Adj w x}.ncard = 1) := by
  intro a ha i hi w hw hwi
  rcases a with u | e
  · rw [ncard_nbr_U_part J part ha] at hi
    rcases w with y | e'
    · exfalso
      have hb' : J.Adj u y ∧ (u, y) ∉ LinkE Δ J part ∧ (y, u) ∉ LinkE Δ J part := hw
      apply hb'.2.1
      exact ⟨ha, hb'.1, i, hwi, hi⟩
    · refine ⟨by rw [hwi]; simp, ncard_nbr_leaf J part e'⟩
  · exact absurd ha (partd_inr_ne J part e)
lemma sparse_d (hα : 0 ≤ alpha * Δ) (hU : ({u | part u = none}.ncard : ℝ) ≤ alpha * Δ) :
    Sparse Δ (Jd Δ J part) (partd Δ J part) :=
  ⟨sparse_d1 J part hα hU, sparse_d2 J part⟩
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
def piW (Δ : ℕ) (J : SimpleGraph W) (part : W → Option (Fin 4)) : Wd Δ J part → W :=
  Sum.elim id (fun e => e.1.2)
lemma cut_le (S' : Finset (Wd Δ J part))
    (hcons : ∀ e : {e : W × W // e ∈ LinkE Δ J part},
      (Sum.inr e ∈ S' ↔ Sum.inl e.1.2 ∈ S')) :
    ∑ v ∈ (Finset.univ.filter fun x : W => (Sum.inl x : Wd Δ J part) ∈ S'),
        {w | J.Adj v w ∧ (v ∈ (Finset.univ.filter fun x : W => (Sum.inl x : Wd Δ J part) ∈ S') ↔
          w ∉ (Finset.univ.filter fun x : W => (Sum.inl x : Wd Δ J part) ∈ S'))}.ncard ≤
      ∑ v ∈ S', {w | (Jd Δ J part).Adj v w ∧ (v ∈ S' ↔ w ∉ S')}.ncard := by
  set S := (Finset.univ.filter fun x : W => (Sum.inl x : Wd Δ J part) ∈ S') with hS
  rw [sum_ncard_eq, sum_ncard_eq]
  let ψ : W × W → Wd Δ J part × Wd Δ J part := fun q =>
    if h : (q.1, q.2) ∈ LinkE Δ J part then (Sum.inl q.1, Sum.inr ⟨(q.1, q.2), h⟩)
    else if h' : (q.2, q.1) ∈ LinkE Δ J part then (Sum.inr ⟨(q.2, q.1), h'⟩, Sum.inl q.2)
    else (Sum.inl q.1, Sum.inl q.2)
  have hinj : Function.Injective ψ := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    by_cases h1 : (x, y) ∈ LinkE Δ J part <;> by_cases h2 : (y, x) ∈ LinkE Δ J part <;>
      by_cases h1' : (x', y') ∈ LinkE Δ J part <;> by_cases h2' : (y', x') ∈ LinkE Δ J part <;>
      simp [ψ, h1, h2, h1', h2'] at h <;> simp_all
  apply Set.ncard_le_ncard_of_injOn ψ _ hinj.injOn (Set.toFinite _)
  rintro ⟨x, y⟩ ⟨hx, hadj, hiff⟩
  simp only at hx hadj hiff
  have hxS : (Sum.inl x : Wd Δ J part) ∈ S' := by simpa [hS] using hx
  have hyS : (Sum.inl y : Wd Δ J part) ∉ S' := by
    intro hy; apply (hiff.1 hx); simpa [hS] using hy
  by_cases h1 : (x, y) ∈ LinkE Δ J part
  · have : ψ (x, y) = (Sum.inl x, Sum.inr ⟨(x, y), h1⟩) := by simp [ψ, h1]
    rw [this]
    refine ⟨hxS, (jd_lr J part).2 rfl, ?_⟩
    constructor
    · intro _ hm; exact hyS ((hcons ⟨(x, y), h1⟩).1 hm)
    · intro _; exact hxS
  · by_cases h2 : (y, x) ∈ LinkE Δ J part
    · have : ψ (x, y) = (Sum.inr ⟨(y, x), h2⟩, Sum.inl y) := by simp [ψ, h1, h2]
      rw [this]
      refine ⟨(hcons ⟨(y, x), h2⟩).2 hxS, (jd_rl J part).2 rfl, ?_⟩
      constructor
      · intro _; exact hyS
      · intro _; exact (hcons ⟨(y, x), h2⟩).2 hxS
    · have : ψ (x, y) = (Sum.inl x, Sum.inl y) := by simp [ψ, h1, h2]
      rw [this]
      refine ⟨hxS, (jd_ll J part).2 ⟨hadj, h1, h2⟩, ?_⟩
      constructor
      · intro _; exact hyS
      · intro _; exact hxS
lemma adj_piW {a b : Wd Δ J part} (h : (Jd Δ J part).Adj a b) : J.Adj (piW Δ J part a) (piW Δ J part b) := by
  rcases a with x | e <;> rcases b with y | e'
  · exact ((jd_ll J part).1 h).1
  · have h' := (jd_lr J part).1 h
    have := link_adj J part e'.2
    simp only [piW, Sum.elim_inl, Sum.elim_inr, id]
    rw [h'] at this; exact this
  · have h' := (jd_rl J part).1 h
    have := link_adj J part e.2
    simp only [piW, Sum.elim_inl, Sum.elim_inr, id]
    rw [h'] at this; exact this.symm
  · exact absurd h (jd_rr J part)
lemma nbr_inj {a b b' : Wd Δ J part} (h : (Jd Δ J part).Adj a b) (h' : (Jd Δ J part).Adj a b')
    (e : piW Δ J part b = piW Δ J part b') : b = b' := by
  rcases a with x | e0
  · rcases b with y | e1 <;> rcases b' with y' | e2
    · simp only [piW, Sum.elim_inl, id] at e; rw [e]
    · have h1 := (jd_ll J part).1 h
      have h2 := (jd_lr J part).1 h'
      simp only [piW, Sum.elim_inl, Sum.elim_inr, id] at e
      exfalso; apply h1.2.1
      have h3 : (e2.1 : W × W) = (x, y) := Prod.ext_iff.2 ⟨h2, e.symm⟩
      have := e2.2; rw [h3] at this
      exact this
    · have h1 := (jd_lr J part).1 h
      have h2 := (jd_ll J part).1 h'
      simp only [piW, Sum.elim_inl, Sum.elim_inr, id] at e
      exfalso; apply h2.2.1
      have h3 : (e1.1 : W × W) = (x, y') := Prod.ext_iff.2 ⟨h1, e⟩
      have := e1.2; rw [h3] at this
      exact this
    · have h1 := (jd_lr J part).1 h
      have h2 := (jd_lr J part).1 h'
      simp only [piW, Sum.elim_inr] at e
      congr 1
      exact Subtype.ext (Prod.ext_iff.2 ⟨h1.trans h2.symm, e⟩)
  · rcases b with y | e1 <;> rcases b' with y' | e2
    · have h1 := (jd_rl J part).1 h
      have h2 := (jd_rl J part).1 h'
      rw [← h1, ← h2]
    all_goals exact absurd ‹_› (jd_rr J part)
lemma d_le (S' : Finset (Wd Δ J part))
    (hcons : ∀ e : {e : W × W // e ∈ LinkE Δ J part},
      (Sum.inr e ∈ S' ↔ Sum.inl e.1.2 ∈ S')) (v : Wd Δ J part) :
    {w | (Jd Δ J part).Adj v w ∧ (v ∈ S' ↔ w ∉ S')}.ncard ≤
      {y | J.Adj (piW Δ J part v) y ∧
        (piW Δ J part v ∈ (Finset.univ.filter fun x : W => (Sum.inl x : Wd Δ J part) ∈ S') ↔
          y ∉ (Finset.univ.filter fun x : W => (Sum.inl x : Wd Δ J part) ∈ S'))}.ncard := by
  have hmem : ∀ w : Wd Δ J part, (w ∈ S' ↔ piW Δ J part w ∈
      (Finset.univ.filter fun x : W => (Sum.inl x : Wd Δ J part) ∈ S')) := by
    intro w
    rcases w with x | e
    · simp [piW]
    · simp only [piW, Sum.elim_inr, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hcons e
  apply Set.ncard_le_ncard_of_injOn (piW Δ J part) _ _ (Set.toFinite _)
  · rintro w ⟨hw, hiff⟩
    refine ⟨adj_piW J part hw, ?_⟩
    rw [← hmem v, ← hmem w]; exact hiff
  · intro w hw w' hw' hww
    exact nbr_inj J part hw.1 hw'.1 hww
lemma cons_aux (S' : Finset (Wd Δ J part)) (I : Finset (Fin 4))
    (hS' : ∀ a i, partd Δ J part a = some i → (a ∈ S' ↔ i ∈ I)) :
    (∀ v i, part v = some i →
      (v ∈ (Finset.univ.filter fun x : W => (Sum.inl x : Wd Δ J part) ∈ S') ↔ i ∈ I)) ∧
    (∀ e : {e : W × W // e ∈ LinkE Δ J part}, (Sum.inr e ∈ S' ↔ Sum.inl e.1.2 ∈ S')) ∧
    ({v | v ∈ S' ∧ partd Δ J part v = none}.ncard =
      {v | v ∈ (Finset.univ.filter fun x : W => (Sum.inl x : Wd Δ J part) ∈ S') ∧ part v = none}.ncard) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v i hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hS' (Sum.inl v) i hv
  · intro e
    obtain ⟨i, hi⟩ := link_some J part e.2
    exact (hS' (Sum.inr e) i hi).trans (hS' (Sum.inl e.1.2) i hi).symm
  · have : {v | v ∈ S' ∧ partd Δ J part v = none} =
        Sum.inl '' {v | v ∈ (Finset.univ.filter fun x : W => (Sum.inl x : Wd Δ J part) ∈ S') ∧ part v = none} := by
      ext a
      rcases a with x | e
      · simp [partd_inl]
      · simp only [Set.mem_setOf_eq, Set.mem_image]
        constructor
        · rintro ⟨_, h⟩; exact absurd h (partd_inr_ne J part e)
        · rintro ⟨_, _, h⟩; exact absurd h (by simp)
    rw [this, Set.ncard_image_of_injective _ Sum.inl_injective]
lemma cutOdd_d (h : CutOdd Δ J part p) : CutOdd Δ (Jd Δ J part) (partd Δ J part) p := by
  intro S' I hS' hpar
  obtain ⟨h1, h2, h3⟩ := cons_aux J part S' I hS'
  rw [h3] at hpar
  exact (h _ I h1 hpar).trans (cut_le J part S' h2)
lemma cutEven_d (h : CutEven Δ J part p) : CutEven Δ (Jd Δ J part) (partd Δ J part) p := by
  intro S' I hS' hpar v
  obtain ⟨h1, h2, h3⟩ := cons_aux J part S' I hS'
  rw [h3] at hpar
  exact ((Nat.mul_le_mul_left 2 (d_le J part S' h2 v)).trans (h _ I h1 hpar _)).trans (cut_le J part S' h2)
end DetachC
section DetachD
variable {W : Type} [Fintype W] {Δ : ℕ} (J : SimpleGraph W) [DecidableRel J.Adj]
  (part : W → Option (Fin 4)) (p : Fin 4 → ℕ)
def fd (f : W → W → Fin Δ) : Wd Δ J part → Wd Δ J part → Fin Δ
  | Sum.inl x, Sum.inl y => f x y
  | Sum.inl _, Sum.inr e => f e.1.1 e.1.2
  | Sum.inr e, _ => f e.1.1 e.1.2
lemma fd_inl (f : W → W → Fin Δ) (x : W) (b : Wd Δ J part)
    (hb : (Jd Δ J part).Adj (Sum.inl x) b) : fd J part f (Sum.inl x) b = f x (piW Δ J part b) := by
  rcases b with y | e
  · rfl
  · have h := (jd_lr J part).1 hb
    simp only [fd, piW, Sum.elim_inr]
    rw [← h]
lemma col_d {f : W → W → Fin Δ} (hf : Col J f) : Col (Jd Δ J part) (fd J part f) := by
  constructor
  · intro a b hab
    rcases a with x | e <;> rcases b with y | e'
    · exact hf.1 x y ((jd_ll J part).1 hab).1
    · rfl
    · rfl
    · exact absurd hab (jd_rr J part)
  · intro a b b' hb hb' h
    rcases a with x | e
    · rw [fd_inl J part f x b hb, fd_inl J part f x b' hb'] at h
      exact nbr_inj J part hb hb' (hf.2 x _ _ (adj_piW J part hb) (adj_piW J part hb') h)
    · rcases b with y | e1 <;> rcases b' with y' | e2
      · rw [← (jd_rl J part).1 hb, ← (jd_rl J part).1 hb']
      all_goals exact absurd ‹_› (jd_rr J part)
lemma cov_d_iff {f : W → W → Fin Δ} (hf : Col J f) (c : Fin Δ) {u : W} (hu : part u = none) :
    Cov (Jd Δ J part) (fd J part f) c (Sum.inl u) ↔ Cov J f c u := by
  constructor
  · rintro ⟨b, hb, hc⟩
    rw [fd_inl J part f u b hb] at hc
    exact ⟨piW Δ J part b, adj_piW J part hb, hc⟩
  · rintro ⟨y, hy, hc⟩
    by_cases hl : (u, y) ∈ LinkE Δ J part
    · refine ⟨Sum.inr ⟨(u, y), hl⟩, (jd_lr J part).2 rfl, ?_⟩
      simpa [fd] using hc
    · refine ⟨Sum.inl y, (jd_ll J part).2 ⟨hy, hl, fun h' => ?_⟩, hc⟩
      obtain ⟨i, hi⟩ := link_some J part h'
      simp only at hi; rw [hu] at hi; exact absurd hi (by simp)
lemma cov_inr_iff (f : W → W → Fin Δ) (c : Fin Δ) (e : {e : W × W // e ∈ LinkE Δ J part}) :
    Cov (Jd Δ J part) (fd J part f) c (Sum.inr e) ↔ f e.1.1 e.1.2 = c := by
  constructor
  · rintro ⟨b, hb, hc⟩
    rcases b with y | e'
    · exact hc
    · exact absurd hb (jd_rr J part)
  · intro h; exact ⟨Sum.inl e.1.1, (jd_rl J part).2 rfl, h⟩
lemma not_both {f : W → W → Fin Δ} (hf : Col J f) (c : Fin Δ) {x : W} (hx : part x ≠ none)
    (hcov : Cov (Jd Δ J part) (fd J part f) c (Sum.inl x))
    (e : {e : W × W // e ∈ LinkE Δ J part}) (he : e.1.2 = x) (hc : f e.1.1 e.1.2 = c) : False := by
  obtain ⟨b, hb, hbc⟩ := hcov
  rw [fd_inl J part f x b hb] at hbc
  have h1 : J.Adj x e.1.1 := by
    have := (link_adj J part e.2).symm; rw [he] at this; exact this
  have h2 : f x e.1.1 = c := by
    have h5 := hf.1 _ _ (link_adj J part e.2).symm
    rw [he] at h5 hc
    exact h5.trans hc
  have h3 : piW Δ J part b = e.1.1 := hf.2 x _ _ (adj_piW J part hb) h1 (hbc.trans h2.symm)
  rcases b with y | e''
  · have hb' := (jd_ll J part).1 hb
    apply hb'.2.2
    have h4 : y = e.1.1 := h3
    have h5 : (e.1 : W × W) = (y, x) := Prod.ext_iff.2 ⟨h4.symm, he⟩
    have := e.2; rw [h5] at this; exact this
  · have h4 := (jd_lr J part).1 hb
    have := link_none J part e''.2
    rw [h4] at this; exact hx this
lemma cnt_d_eq {f : W → W → Fin Δ} (hf : Col J f) (c : Fin Δ) (i : Fin 4) :
    cnt (Jd Δ J part) (fd J part f) c (fun a => partd Δ J part a = some i) =
      cnt J f c (fun x => part x = some i) := by
  unfold cnt
  apply Set.ncard_congr (fun a _ => piW Δ J part a)
  · rintro a ⟨ha1, ha2⟩
    rcases a with x | e
    · refine ⟨ha1, ?_⟩
      obtain ⟨b, hb, hc⟩ := ha2
      rw [fd_inl J part f x b hb] at hc
      exact ⟨piW Δ J part b, adj_piW J part hb, hc⟩
    · refine ⟨ha1, ?_⟩
      have := (cov_inr_iff J part f c e).1 ha2
      refine ⟨e.1.1, (link_adj J part e.2).symm, ?_⟩
      show f e.1.2 e.1.1 = c
      rw [hf.1 _ _ (link_adj J part e.2).symm]; exact this
  · rintro a a' ⟨ha1, ha2⟩ ⟨ha1', ha2'⟩ h
    rcases a with x | e <;> rcases a' with x' | e'
    · exact congrArg Sum.inl h
    · exfalso
      have hx : part x ≠ none := by have h0 : part x = some i := ha1; rw [h0]; simp
      exact not_both J part hf c hx ha2 e' h.symm ((cov_inr_iff J part f c e').1 ha2')
    · exfalso
      have hx : part x' ≠ none := by have h0 : part x' = some i := ha1'; rw [h0]; simp
      exact not_both J part hf c hx ha2' e h ((cov_inr_iff J part f c e).1 ha2)
    · have h1 := (cov_inr_iff J part f c e).1 ha2
      have h2 := (cov_inr_iff J part f c e').1 ha2'
      simp only [piW, Sum.elim_inr] at h
      have h3 : e.1.1 = e'.1.1 := by
        have a1 : J.Adj e.1.2 e.1.1 := (link_adj J part e.2).symm
        have a2 : J.Adj e.1.2 e'.1.1 := by rw [h]; exact (link_adj J part e'.2).symm
        have : f e.1.2 e.1.1 = f e.1.2 e'.1.1 := by
          rw [hf.1 _ _ a1, h1, ← h2, h, hf.1 _ _ (link_adj J part e'.2).symm]
        exact hf.2 _ _ _ a1 a2 this
      congr 1
      exact Subtype.ext (Prod.ext_iff.2 ⟨h3, h⟩)
  · rintro x ⟨hx1, y, hy, hc⟩
    by_cases hl : (y, x) ∈ LinkE Δ J part
    · refine ⟨Sum.inr ⟨(y, x), hl⟩, ⟨?_, ?_⟩, rfl⟩
      · exact hx1
      · rw [cov_inr_iff]; simp only; rw [hf.1 _ _ hy.symm]; exact hc
    · have hxn : part x ≠ none := by rw [hx1]; simp
      refine ⟨Sum.inl x, ⟨hx1, Sum.inl y, (jd_ll J part).2 ⟨hy, fun h' => hxn (link_none J part h'), hl⟩, hc⟩, rfl⟩
lemma near_d (h : Near Δ J part p) : Near Δ (Jd Δ J part) (partd Δ J part) p := by
  obtain ⟨f, hf, hb⟩ := h
  refine ⟨fd J part f, col_d J part hf, ?_⟩
  have : {c | ¬ Good (Jd Δ J part) (partd Δ J part) p (fd J part f) c} = {c | ¬ Good J part p f c} := by
    ext c
    simp only [Set.mem_setOf_eq, Good]
    apply not_congr
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun u hu => (cov_d_iff J part hf c hu).1 (h1 (Sum.inl u) hu), fun i => ?_⟩
      have := h2 i
      rwa [cnt_d_eq J part hf c i] at this
    · rintro ⟨h1, h2⟩
      refine ⟨fun a ha => ?_, fun i => ?_⟩
      · rcases a with u | e
        · exact (cov_d_iff J part hf c ha).2 (h1 u ha)
        · exact absurd ha (partd_inr_ne J part e)
      · rw [cnt_d_eq J part hf c i]; exact h2 i
  rw [this]; exact hb
end DetachD
section S2
theorem half_hall {X Y : Type*} [Fintype X] [Fintype Y]
    (r : X → Y → Prop) [∀ x y, Decidable (r x y)] (hcard : Fintype.card X = Fintype.card Y)
    (hX : ∀ x, Fintype.card X ≤ 2 * (univ.filter fun y => r x y).card)
    (hY : ∀ y, Fintype.card X ≤ 2 * (univ.filter fun x => r x y).card) :
    ∃ σ : X ≃ Y, ∀ x, r x (σ x) := by
  classical
  set s := Fintype.card X with hs
  let t : X → Finset Y := fun x => univ.filter fun y => r x y
  have hall : ∀ S : Finset X, S.card ≤ (S.biUnion t).card := by
    intro S
    by_cases hS : 2 * S.card ≤ s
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
  have hb : Function.Bijective f := by
    exact (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩
  refine ⟨Equiv.ofBijective f hb, fun x => ?_⟩
  have := hf x
  simpa [t] using this
end S2
section LiftA
variable {W : Type} [Fintype W] {Δ : ℕ} (J : SimpleGraph W) [DecidableRel J.Adj]
  (part : W → Option (Fin 4))
def Jdd (Δ : ℕ) (J : SimpleGraph W) (part : W → Option (Fin 4)) (D : Set (W × Option (Fin 4))) :
    SimpleGraph (Wd Δ J part) where
  Adj a b := match a, b with
    | Sum.inl x, Sum.inl y => J.Adj x y ∧ ((x, y) ∈ LinkE Δ J part → (x, part y) ∈ D) ∧
        ((y, x) ∈ LinkE Δ J part → (y, part x) ∈ D)
    | Sum.inl x, Sum.inr e => e.1.1 = x ∧ (x, part e.1.2) ∉ D
    | Sum.inr e, Sum.inl x => e.1.1 = x ∧ (x, part e.1.2) ∉ D
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    intro a b h
    rcases a with x | e <;> rcases b with y | e'
    · exact ⟨h.1.symm, h.2.2, h.2.1⟩
    · exact h
    · exact h
    · exact h.elim⟩
  loopless := ⟨by
    intro a h
    rcases a with x | e
    · exact h.1.ne rfl
    · exact h⟩
lemma jdd_ll {D : Set (W × Option (Fin 4))} {x y : W} :
    (Jdd Δ J part D).Adj (Sum.inl x) (Sum.inl y) ↔ J.Adj x y ∧
      ((x, y) ∈ LinkE Δ J part → (x, part y) ∈ D) ∧ ((y, x) ∈ LinkE Δ J part → (y, part x) ∈ D) := Iff.rfl
lemma jdd_lr {D : Set (W × Option (Fin 4))} {x : W} {e : {e : W × W // e ∈ LinkE Δ J part}} :
    (Jdd Δ J part D).Adj (Sum.inl x) (Sum.inr e) ↔ e.1.1 = x ∧ (x, part e.1.2) ∉ D := Iff.rfl
lemma jdd_rl {D : Set (W × Option (Fin 4))} {x : W} {e : {e : W × W // e ∈ LinkE Δ J part}} :
    (Jdd Δ J part D).Adj (Sum.inr e) (Sum.inl x) ↔ e.1.1 = x ∧ (x, part e.1.2) ∉ D := Iff.rfl
lemma jdd_rr {D : Set (W × Option (Fin 4))} {e e' : {e : W × W // e ∈ LinkE Δ J part}} :
    ¬ (Jdd Δ J part D).Adj (Sum.inr e) (Sum.inr e') := id
lemma Jdd_empty : Jdd Δ J part ∅ = Jd Δ J part := by
  ext a b
  rcases a with x | e <;> rcases b with y | e'
  · simp only [jdd_ll, jd_ll, Set.mem_empty_iff_false, imp_false]
  · simp only [jdd_lr, jd_lr, Set.mem_empty_iff_false, not_false_eq_true, and_true]
  · simp only [jdd_rl, jd_rl, Set.mem_empty_iff_false, not_false_eq_true, and_true]
  · exact ⟨fun h => h.elim, fun h => h.elim⟩
end LiftA
section LiftB
variable {W : Type} [Fintype W] {Δ : ℕ} (J : SimpleGraph W) [DecidableRel J.Adj]
  (part : W → Option (Fin 4))
def Nset (Δ : ℕ) (J : SimpleGraph W) (part : W → Option (Fin 4)) (u : W) (o : Option (Fin 4)) : Set W :=
  {y | (u, y) ∈ LinkE Δ J part ∧ part y = o}
def isRem (Δ : ℕ) (J : SimpleGraph W) (part : W → Option (Fin 4)) (u : W) (o : Option (Fin 4))
    (e : {e : W × W // e ∈ LinkE Δ J part}) : Prop := e.1.1 = u ∧ part e.1.2 = o
lemma adj_new_ll {D : Set (W × Option (Fin 4))} {u : W} {o : Option (Fin 4)} (x y : W) :
    (Jdd Δ J part (insert (u, o) D)).Adj (Sum.inl x) (Sum.inl y) ↔
      (Jdd Δ J part D).Adj (Sum.inl x) (Sum.inl y) ∨ (x = u ∧ y ∈ Nset Δ J part u o) ∨
        (y = u ∧ x ∈ Nset Δ J part u o) := by
  simp only [jdd_ll, Set.mem_insert_iff, Prod.mk.injEq, Nset, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases hA : (x, y) ∈ LinkE Δ J part ∧ x = u ∧ part y = o
    · exact Or.inr (Or.inl ⟨hA.2.1, hA.2.1 ▸ hA.1, hA.2.2⟩)
    · by_cases hB : (y, x) ∈ LinkE Δ J part ∧ y = u ∧ part x = o
      · exact Or.inr (Or.inr ⟨hB.2.1, hB.2.1 ▸ hB.1, hB.2.2⟩)
      · left
        refine ⟨h1, fun hl => ?_, fun hl => ?_⟩
        · rcases h2 hl with ⟨e1, e2⟩ | h
          · exact absurd ⟨hl, e1, e2⟩ hA
          · exact h
        · rcases h3 hl with ⟨e1, e2⟩ | h
          · exact absurd ⟨hl, e1, e2⟩ hB
          · exact h
  · rintro (⟨h1, h2, h3⟩ | ⟨rfl, hy, rfl⟩ | ⟨rfl, hx, rfl⟩)
    · exact ⟨h1, fun hl => Or.inr (h2 hl), fun hl => Or.inr (h3 hl)⟩
    · refine ⟨link_adj J part hy, fun _ => Or.inl ⟨rfl, rfl⟩, fun hl => ?_⟩
      exfalso
      have := link_none J part hl
      obtain ⟨i, hi⟩ := link_some J part hy
      simp only at this hi
      rw [this] at hi; exact absurd hi (by simp)
    · refine ⟨(link_adj J part hx).symm, fun hl => ?_, fun _ => Or.inl ⟨rfl, rfl⟩⟩
      exfalso
      have := link_none J part hl
      obtain ⟨i, hi⟩ := link_some J part hx
      simp only at this hi
      rw [this] at hi; exact absurd hi (by simp)
lemma adj_new_lr {D : Set (W × Option (Fin 4))} {u : W} {o : Option (Fin 4)} (x : W)
    (e : {e : W × W // e ∈ LinkE Δ J part}) :
    (Jdd Δ J part (insert (u, o) D)).Adj (Sum.inl x) (Sum.inr e) ↔
      (Jdd Δ J part D).Adj (Sum.inl x) (Sum.inr e) ∧ ¬ isRem Δ J part u o e := by
  simp only [jdd_lr, Set.mem_insert_iff, Prod.mk.injEq, isRem]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun h => h2 (Or.inr h)⟩, fun ⟨h3, h4⟩ => h2 (Or.inl ⟨h1 ▸ h3, h4⟩)⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, ?_⟩
    rintro (⟨h4, h5⟩ | h4)
    · exact h3 ⟨h1 ▸ h4, h5⟩
    · exact h2 h4
lemma adj_new_rl {D : Set (W × Option (Fin 4))} {u : W} {o : Option (Fin 4)} (x : W)
    (e : {e : W × W // e ∈ LinkE Δ J part}) :
    (Jdd Δ J part (insert (u, o) D)).Adj (Sum.inr e) (Sum.inl x) ↔
      (Jdd Δ J part D).Adj (Sum.inr e) (Sum.inl x) ∧ ¬ isRem Δ J part u o e := adj_new_lr J part x e
def NewP (Δ : ℕ) (J : SimpleGraph W) (part : W → Option (Fin 4)) (u : W) (o : Option (Fin 4))
    (a b : Wd Δ J part) : Prop :=
  a = Sum.inl u ∧ ∃ y ∈ Nset Δ J part u o, b = Sum.inl y
def newCol (Δ : ℕ) (J : SimpleGraph W) (part : W → Option (Fin 4)) (u : W) (o : Option (Fin 4))
    (τ : W → Fin Δ) (f' : Wd Δ J part → Wd Δ J part → Fin Δ) :
    Wd Δ J part → Wd Δ J part → Fin Δ := fun a b =>
  if NewP Δ J part u o a b then τ (piW Δ J part b)
  else if NewP Δ J part u o b a then τ (piW Δ J part a)
  else f' a b
lemma Nset_ne {u y : W} {o : Option (Fin 4)} (hy : y ∈ Nset Δ J part u o) : u ≠ y :=
  (link_adj J part hy.1).ne
lemma new_not_old {D : Set (W × Option (Fin 4))} {u : W} {o : Option (Fin 4)}
    (hnot : (u, o) ∉ D) {y : W} (hy : y ∈ Nset Δ J part u o) :
    ¬ (Jdd Δ J part D).Adj (Sum.inl u) (Sum.inl y) := by
  intro h
  have := ((jdd_ll J part).1 h).2.1 hy.1
  rw [hy.2] at this; exact hnot this
lemma newCol_V1 {u : W} {o : Option (Fin 4)} {τ : W → Fin Δ} {f' : Wd Δ J part → Wd Δ J part → Fin Δ}
    {a b : Wd Δ J part} (h : NewP Δ J part u o a b) :
    newCol Δ J part u o τ f' a b = τ (piW Δ J part b) := by
  unfold newCol; rw [if_pos h]
lemma newCol_V2 {u : W} {o : Option (Fin 4)} {τ : W → Fin Δ} {f' : Wd Δ J part → Wd Δ J part → Fin Δ}
    {a b : Wd Δ J part} (h1 : ¬ NewP Δ J part u o a b) (h2 : NewP Δ J part u o b a) :
    newCol Δ J part u o τ f' a b = τ (piW Δ J part a) := by
  unfold newCol; rw [if_neg h1, if_pos h2]
lemma newCol_V3 {u : W} {o : Option (Fin 4)} {τ : W → Fin Δ} {f' : Wd Δ J part → Wd Δ J part → Fin Δ}
    {a b : Wd Δ J part} (h1 : ¬ NewP Δ J part u o a b) (h2 : ¬ NewP Δ J part u o b a) :
    newCol Δ J part u o τ f' a b = f' a b := by
  unfold newCol; rw [if_neg h1, if_neg h2]
lemma cls_new {D : Set (W × Option (Fin 4))} {u : W} {o : Option (Fin 4)} (hnot : (u, o) ∉ D)
    {a b : Wd Δ J part} (h : (Jdd Δ J part (insert (u, o) D)).Adj a b) :
    NewP Δ J part u o a b ∨ NewP Δ J part u o b a ∨
      ((Jdd Δ J part D).Adj a b ∧ ¬ NewP Δ J part u o a b ∧ ¬ NewP Δ J part u o b a ∧
        (∀ e, b = Sum.inr e → ¬ isRem Δ J part u o e) ∧ (∀ e, a = Sum.inr e → ¬ isRem Δ J part u o e)) := by
  rcases a with x | e <;> rcases b with y | e'
  · rcases (adj_new_ll J part x y).1 h with h1 | ⟨hx, hy⟩ | ⟨hy, hx⟩
    · right; right
      refine ⟨h1, ?_, ?_, fun e he => by simp at he, fun e he => by simp at he⟩
      · rintro ⟨hx0, y', hy', hyy⟩
        have e1 : x = u := Sum.inl.inj hx0
        have e2 : y = y' := Sum.inl.inj hyy
        rw [e1, e2] at h1
        exact new_not_old J part hnot hy' h1
      · rintro ⟨hy0, x', hx', hxx⟩
        have e1 : y = u := Sum.inl.inj hy0
        have e2 : x = x' := Sum.inl.inj hxx
        rw [e1, e2] at h1
        exact new_not_old J part hnot hx' h1.symm
    · left; exact ⟨by rw [hx], y, hy, rfl⟩
    · right; left; exact ⟨by rw [hy], x, hx, rfl⟩
  · right; right
    obtain ⟨h1, h2⟩ := (adj_new_lr J part x e').1 h
    refine ⟨h1, ?_, ?_, fun e'' he'' => ?_, fun e'' he'' => by simp at he''⟩
    · rintro ⟨_, y, _, hy⟩; exact absurd hy (by simp)
    · rintro ⟨hb, _⟩; exact absurd hb (by simp)
    · have := Sum.inr.inj he''; rw [← this]; exact h2
  · right; right
    obtain ⟨h1, h2⟩ := (adj_new_rl J part y e).1 h
    refine ⟨h1, ?_, ?_, fun e'' he'' => by simp at he'', fun e'' he'' => ?_⟩
    · rintro ⟨hb, _⟩; exact absurd hb (by simp)
    · rintro ⟨_, y', _, hy⟩; exact absurd hy (by simp)
    · have := Sum.inr.inj he''; rw [← this]; exact h2
  · exact absurd h (jdd_rr J part)
lemma col_new {D : Set (W × Option (Fin 4))} {u : W} {o : Option (Fin 4)} (hnot : (u, o) ∉ D)
    {f' : Wd Δ J part → Wd Δ J part → Fin Δ} (hf' : Col (Jdd Δ J part D) f') {τ : W → Fin Δ}
    (hτinj : ∀ y ∈ Nset Δ J part u o, ∀ y' ∈ Nset Δ J part u o, τ y = τ y' → y = y')
    (hτx : ∀ y ∈ Nset Δ J part u o, ∀ b, (Jdd Δ J part D).Adj (Sum.inl y) b → f' (Sum.inl y) b ≠ τ y)
    (hτu : ∀ y ∈ Nset Δ J part u o, ∀ b, (Jdd Δ J part D).Adj (Sum.inl u) b →
      (∀ e, b = Sum.inr e → ¬ isRem Δ J part u o e) → f' (Sum.inl u) b ≠ τ y) :
    Col (Jdd Δ J part (insert (u, o) D)) (newCol Δ J part u o τ f') := by
  have hNu : ∀ y ∈ Nset Δ J part u o, (Sum.inl y : Wd Δ J part) ≠ Sum.inl u :=
    fun y hy h => Nset_ne J part hy (Sum.inl.inj h).symm
  constructor
  · intro a b hab
    rcases cls_new J part hnot hab with h | h | ⟨hD, hn1, hn2, _⟩
    ·
      obtain ⟨ha, y, hy, hb⟩ := h
      have h2 : ¬ NewP Δ J part u o b a := by
        rintro ⟨hb', _⟩; rw [hb] at hb'; exact hNu y hy hb'
      rw [newCol_V1 J part ⟨ha, y, hy, hb⟩, newCol_V2 J part h2 ⟨ha, y, hy, hb⟩]
    · obtain ⟨hb, y, hy, ha⟩ := h
      have h2 : ¬ NewP Δ J part u o a b := by
        rintro ⟨ha', _⟩; rw [ha] at ha'; exact hNu y hy ha'
      rw [newCol_V1 J part ⟨hb, y, hy, ha⟩, newCol_V2 J part h2 ⟨hb, y, hy, ha⟩]
    · rw [newCol_V3 J part hn1 hn2, newCol_V3 J part hn2 hn1]
      exact hf'.1 a b hD
  · intro v b b' hb hb' hc
    rcases cls_new J part hnot hb with h1 | h1 | ⟨hD1, hn11, hn12, hl1, hl1'⟩ <;>
      rcases cls_new J part hnot hb' with h2 | h2 | ⟨hD2, hn21, hn22, hl2, hl2'⟩
    ·
      obtain ⟨hv, y, hy, hb1⟩ := h1
      obtain ⟨_, y', hy', hb2⟩ := h2
      rw [newCol_V1 J part ⟨hv, y, hy, hb1⟩, newCol_V1 J part ⟨hv, y', hy', hb2⟩] at hc
      have := hτinj y hy y' hy' (by simpa [piW, hb1, hb2] using hc)
      rw [hb1, hb2, this]
    · obtain ⟨hv, y, hy, hb1⟩ := h1
      obtain ⟨hb2, y', hy', hv2⟩ := h2
      exfalso; rw [hv] at hv2; exact hNu y' hy' (Sum.inl.inj hv2 ▸ rfl)
    · obtain ⟨hv, y, hy, hb1⟩ := h1
      exfalso
      subst hv
      rw [newCol_V1 J part ⟨rfl, y, hy, hb1⟩, newCol_V3 J part hn21 hn22] at hc
      subst hb1
      exact hτu y hy b' hD2 hl2 hc.symm
    · obtain ⟨hb2, y', hy', hv2⟩ := h1
      obtain ⟨hv, y, hy, hb1⟩ := h2
      exfalso; rw [hv] at hv2; exact hNu y' hy' (Sum.inl.inj hv2 ▸ rfl)
    · obtain ⟨hb1, y, hy, hv1⟩ := h1
      obtain ⟨hb2, y', hy', hv2⟩ := h2
      rw [hb1, hb2]
    · obtain ⟨hb1, y, hy, hv1⟩ := h1
      exfalso
      subst hv1
      have hn : ¬ NewP Δ J part u o (Sum.inl y) b := by
        rintro ⟨hv0, _⟩; exact hNu y hy hv0
      rw [newCol_V2 J part hn ⟨hb1, y, hy, rfl⟩, newCol_V3 J part hn21 hn22] at hc
      exact hτx y hy b' hD2 hc.symm
    · obtain ⟨hv, y, hy, hb1⟩ := h2
      exfalso
      subst hv
      rw [newCol_V3 J part hn11 hn12, newCol_V1 J part ⟨rfl, y, hy, hb1⟩] at hc
      subst hb1
      exact hτu y hy b hD1 hl1 hc
    · obtain ⟨hb2, y, hy, hv1⟩ := h2
      exfalso
      subst hv1
      have hn : ¬ NewP Δ J part u o (Sum.inl y) b' := by
        rintro ⟨hv0, _⟩; exact hNu y hy hv0
      rw [newCol_V3 J part hn11 hn12, newCol_V2 J part hn ⟨hb2, y, hy, rfl⟩] at hc
      exact hτx y hy b hD1 hc
    · rw [newCol_V3 J part hn11 hn12, newCol_V3 J part hn21 hn22] at hc
      exact hf'.2 v b b' hD1 hD2 hc
end LiftB
section LiftC
variable {W : Type} [Fintype W] {Δ : ℕ} (J : SimpleGraph W) [DecidableRel J.Adj]
  (part : W → Option (Fin 4))
section
variable {D : Set (W × Option (Fin 4))} {u : W} {o : Option (Fin 4)} (hnot : (u, o) ∉ D)
  {f' : Wd Δ J part → Wd Δ J part → Fin Δ} {τ : W → Fin Δ}
include hnot in
lemma cov_old (c : Fin Δ) {v : Wd Δ J part}
    (hv : ∀ b, ¬ NewP Δ J part u o v b ∧ ¬ NewP Δ J part u o b v)
    (hnu : v ≠ Sum.inl u) (hrem : ∀ e, v = Sum.inr e → ¬ isRem Δ J part u o e) :
    Cov (Jdd Δ J part (insert (u, o) D)) (newCol Δ J part u o τ f') c v ↔ Cov (Jdd Δ J part D) f' c v := by
  constructor
  · rintro ⟨b, hb, hc⟩
    rcases cls_new J part hnot hb with h | h | ⟨hD, hn1, hn2, _⟩
    · exact absurd h (hv b).1
    · exact absurd h (hv b).2
    · rw [newCol_V3 J part hn1 hn2] at hc; exact ⟨b, hD, hc⟩
  · rintro ⟨b, hb, hc⟩
    refine ⟨b, ?_, ?_⟩
    · rcases v with x | e <;> rcases b with y | e'
      · exact (adj_new_ll J part x y).2 (Or.inl hb)
      · exact (adj_new_lr J part x e').2 ⟨hb, fun hr => hnu (by
          have h1 := (jdd_lr J part).1 hb
          rw [← h1.1, hr.1])⟩
      · exact (adj_new_rl J part y e).2 ⟨hb, hrem e rfl⟩
      · exact absurd hb (jdd_rr J part)
    · rw [newCol_V3 J part (hv b).1 (hv b).2]; exact hc
include hnot in
lemma cov_leaf_rem (c : Fin Δ) (e : {e : W × W // e ∈ LinkE Δ J part}) (he : isRem Δ J part u o e) :
    ¬ Cov (Jdd Δ J part (insert (u, o) D)) (newCol Δ J part u o τ f') c (Sum.inr e) := by
  rintro ⟨b, hb, _⟩
  rcases cls_new J part hnot hb with h | h | ⟨_, _, _, _, hl⟩
  · exact absurd h.1 (by simp)
  · obtain ⟨_, y, _, hy⟩ := h; exact absurd hy (by simp)
  · exact hl e rfl he
include hnot in
lemma cov_at_N (c : Fin Δ) {y : W} (hy : y ∈ Nset Δ J part u o) (hNu : (Sum.inl y : Wd Δ J part) ≠ Sum.inl u) :
    Cov (Jdd Δ J part (insert (u, o) D)) (newCol Δ J part u o τ f') c (Sum.inl y) ↔
      Cov (Jdd Δ J part D) f' c (Sum.inl y) ∨ c = τ y := by
  constructor
  · rintro ⟨b, hb, hc⟩
    rcases cls_new J part hnot hb with h | h | ⟨hD, hn1, hn2, _⟩
    · exact absurd h.1 hNu
    · obtain ⟨hb0, y', hy', hv⟩ := h
      have : y = y' := Sum.inl.inj hv
      subst this
      rw [newCol_V2 J part (fun h => hNu h.1) ⟨hb0, y, hy, rfl⟩] at hc
      exact Or.inr hc.symm
    · rw [newCol_V3 J part hn1 hn2] at hc; exact Or.inl ⟨b, hD, hc⟩
  · rintro (⟨b, hb, hc⟩ | rfl)
    · refine ⟨b, ?_, ?_⟩
      · rcases b with z | e'
        · exact (adj_new_ll J part y z).2 (Or.inl hb)
        · refine (adj_new_lr J part y e').2 ⟨hb, fun hr => ?_⟩
          have h1 := (jdd_lr J part).1 hb
          exact hNu (by rw [← h1.1, hr.1])
      · have hn1 : ¬ NewP Δ J part u o (Sum.inl y) b := fun h => hNu h.1
        have hn2 : ¬ NewP Δ J part u o b (Sum.inl y) := by
          rintro ⟨hb0, y', hy', hv⟩
          have : y = y' := Sum.inl.inj hv
          subst this
          rw [hb0] at hb
          exact new_not_old J part hnot hy' hb.symm
        rw [newCol_V3 J part hn1 hn2]; exact hc
    · refine ⟨Sum.inl u, (adj_new_ll J part y u).2 (Or.inr (Or.inr ⟨rfl, hy⟩)), ?_⟩
      rw [newCol_V2 J part (fun h => hNu h.1) ⟨rfl, y, hy, rfl⟩]; rfl
include hnot in
lemma cov_at_u (hf' : Col (Jdd Δ J part D) f') (c : Fin Δ) :
    Cov (Jdd Δ J part (insert (u, o) D)) (newCol Δ J part u o τ f') c (Sum.inl u) ↔
      (Cov (Jdd Δ J part D) f' c (Sum.inl u) ∧
        ¬ ∃ e, isRem Δ J part u o e ∧ f' (Sum.inl u) (Sum.inr e) = c) ∨
      ∃ y ∈ Nset Δ J part u o, τ y = c := by
  have hNu : ∀ y ∈ Nset Δ J part u o, (Sum.inl y : Wd Δ J part) ≠ Sum.inl u :=
    fun y hy h => Nset_ne J part hy (Sum.inl.inj h).symm
  constructor
  · rintro ⟨b, hb, hc⟩
    rcases cls_new J part hnot hb with h | h | ⟨hD, hn1, hn2, hl, _⟩
    · obtain ⟨_, y, hy, hv⟩ := h
      rw [newCol_V1 J part ⟨rfl, y, hy, hv⟩, hv] at hc
      exact Or.inr ⟨y, hy, hc⟩
    · obtain ⟨_, y, hy, hv⟩ := h
      exact absurd (Sum.inl.inj hv) (Nset_ne J part hy)
    · rw [newCol_V3 J part hn1 hn2] at hc
      refine Or.inl ⟨⟨b, hD, hc⟩, ?_⟩
      rintro ⟨e, he, hec⟩
      have hDe : (Jdd Δ J part D).Adj (Sum.inl u) (Sum.inr e) := (jdd_lr J part).2 ⟨he.1, by rw [he.2]; exact hnot⟩
      have := hf'.2 (Sum.inl u) b (Sum.inr e) hD hDe (hc.trans hec.symm)
      exact hl e this he
  · rintro (⟨⟨b, hb, hc⟩, hnr⟩ | ⟨y, hy, hc⟩)
    · have hb' : ∀ e, b = Sum.inr e → ¬ isRem Δ J part u o e := by
        rintro e rfl he; exact hnr ⟨e, he, hc⟩
      have hn1 : ¬ NewP Δ J part u o (Sum.inl u) b := by
        rintro ⟨_, y, hy, rfl⟩; exact new_not_old J part hnot hy hb
      have hn2 : ¬ NewP Δ J part u o b (Sum.inl u) := by
        rintro ⟨hb0, y, hy, hv⟩
        exact Nset_ne J part hy (Sum.inl.inj hv)
      refine ⟨b, ?_, ?_⟩
      · rcases b with z | e'
        · exact (adj_new_ll J part u z).2 (Or.inl hb)
        · exact (adj_new_lr J part u e').2 ⟨hb, hb' e' rfl⟩
      · rw [newCol_V3 J part hn1 hn2]; exact hc
    · refine ⟨Sum.inl y, (adj_new_ll J part u y).2 (Or.inr (Or.inl ⟨rfl, hy⟩)), ?_⟩
      rw [newCol_V1 J part ⟨rfl, y, hy, rfl⟩]; exact hc
end
end LiftC
section LiftD
variable {W : Type} [Fintype W] {Δ : ℕ} (J : SimpleGraph W) [DecidableRel J.Adj]
  (part : W → Option (Fin 4))
def leafOf (Δ : ℕ) (J : SimpleGraph W) (part : W → Option (Fin 4)) (u y : W) (h : y ∈ Nset Δ J part u o) :
    {e : W × W // e ∈ LinkE Δ J part} := ⟨(u, y), h.1⟩
lemma isRem_leafOf {u y : W} {o : Option (Fin 4)} (h : y ∈ Nset Δ J part u o) :
    isRem Δ J part u o (leafOf Δ J part u y h) := ⟨rfl, h.2⟩
lemma mem_N_of_isRem {u : W} {o : Option (Fin 4)} {e : {e : W × W // e ∈ LinkE Δ J part}}
    (h : isRem Δ J part u o e) : e.1.2 ∈ Nset Δ J part u o := by
  refine ⟨?_, h.2⟩
  have := e.2; rw [show e.1 = (u, e.1.2) from Prod.ext_iff.2 ⟨h.1, rfl⟩] at this; exact this
lemma eq_leafOf {u : W} {o : Option (Fin 4)} {e : {e : W × W // e ∈ LinkE Δ J part}}
    (h : isRem Δ J part u o e) : e = leafOf Δ J part u e.1.2 (mem_N_of_isRem J part h) :=
  Subtype.ext (Prod.ext_iff.2 ⟨h.1, rfl⟩)
lemma Nset_part_ne {u y : W} {o : Option (Fin 4)} (hy : y ∈ Nset Δ J part u o) : part y ≠ none := by
  obtain ⟨i, hi⟩ := link_some J part hy.1
  simp only at hi; rw [hi]; simp
lemma jdd_leaf_adj {D : Set (W × Option (Fin 4))} {u : W} {o : Option (Fin 4)} (hnot : (u, o) ∉ D)
    {e : {e : W × W // e ∈ LinkE Δ J part}} (h : isRem Δ J part u o e) :
    (Jdd Δ J part D).Adj (Sum.inl u) (Sum.inr e) :=
  (jdd_lr J part).2 ⟨h.1, by rw [h.2]; exact hnot⟩
lemma ncard_cov_le_deg {D : Set (W × Option (Fin 4))} {f' : Wd Δ J part → Wd Δ J part → Fin Δ}
    {y : W} (hy : part y ≠ none) :
    {c | Cov (Jdd Δ J part D) f' c (Sum.inl y)}.ncard ≤ {z | J.Adj y z}.ncard := by
  have hsub : {c | Cov (Jdd Δ J part D) f' c (Sum.inl y)} ⊆
      (fun z => f' (Sum.inl y) (Sum.inl z)) '' {z | J.Adj y z} := by
    rintro c ⟨b, hb, hc⟩
    rcases b with z | e
    · exact ⟨z, ((jdd_ll J part).1 hb).1, hc⟩
    · exfalso
      have h1 := (jdd_lr J part).1 hb
      have := link_none J part e.2
      rw [h1.1] at this; exact hy this
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
lemma card_not_ge {α : Type*} [Fintype α] (P : α → Prop) (k : ℕ) (h : (Finset.univ.filter P).card ≤ k) :
    Fintype.card α ≤ (Finset.univ.filter fun a => ¬ P a).card + k := by
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α)) P
  rw [Finset.card_univ] at this
  omega
lemma exists_tau {D : Set (W × Option (Fin 4))} {u : W} {o : Option (Fin 4)} (hnot : (u, o) ∉ D)
    {f' : Wd Δ J part → Wd Δ J part → Fin Δ} (hf' : Col (Jdd Δ J part D) f')
    (hsz : ∀ c, ({v | Cov (Jdd Δ J part D) f' c v}.ncard : ℝ) ≤ 2 * alpha * Δ + 8)
    (hdegN : ∀ y ∈ Nset Δ J part u o, ((J.degree y : ℕ) : ℝ) ≤ alpha * Δ)
    (hs : (Nset Δ J part u o).Nonempty → 8 * alpha * Δ ≤ ((Nset Δ J part u o).ncard : ℝ))
    (hαΔ : 4 ≤ alpha * Δ) :
    ∃ τ : W → Fin Δ,
      (∀ y ∈ Nset Δ J part u o, ∀ y' ∈ Nset Δ J part u o, τ y = τ y' → y = y') ∧
      (∀ y ∈ Nset Δ J part u o, ∀ c, Cov (Jdd Δ J part D) f' c (Sum.inl y) → c ≠ τ y) ∧
      (∀ y ∈ Nset Δ J part u o, ∃ e, isRem Δ J part u o e ∧ f' (Sum.inl u) (Sum.inr e) = τ y) ∧
      (∀ e, isRem Δ J part u o e → ∃ y ∈ Nset Δ J part u o, τ y = f' (Sum.inl u) (Sum.inr e)) := by
  by_cases hN : (Nset Δ J part u o).Nonempty
  · classical
    set N := Nset Δ J part u o with hNdef
    let Cs : Finset (Fin Δ) := Finset.univ.filter fun c =>
      ∃ e, isRem Δ J part u o e ∧ f' (Sum.inl u) (Sum.inr e) = c
    have hγ : ∀ y : N, f' (Sum.inl u) (Sum.inr (leafOf Δ J part u y.1 y.2)) ∈ Cs := fun y => by
      simp only [Cs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨_, isRem_leafOf J part y.2, rfl⟩
    let γ : N → Cs := fun y => ⟨_, hγ y⟩
    have hγinj : Function.Injective γ := by
      intro y y' h
      have h1 : f' (Sum.inl u) (Sum.inr (leafOf Δ J part u y.1 y.2)) =
          f' (Sum.inl u) (Sum.inr (leafOf Δ J part u y'.1 y'.2)) := congrArg Subtype.val h
      have h3 := hf'.2 (Sum.inl u) _ _ (jdd_leaf_adj J part hnot (isRem_leafOf J part y.2))
        (jdd_leaf_adj J part hnot (isRem_leafOf J part y'.2)) h1
      have h2 := Sum.inr.inj h3
      exact Subtype.ext (by have := congrArg (fun e => e.1.2) h2; simpa [leafOf] using this)
    have hγsurj : Function.Surjective γ := by
      rintro ⟨c, hc⟩
      simp only [Cs, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      obtain ⟨e, he, hec⟩ := hc
      refine ⟨⟨e.1.2, mem_N_of_isRem J part he⟩, Subtype.ext ?_⟩
      simp only [γ]
      rw [← hec, ← eq_leafOf J part he]
    have hcard : Fintype.card N = Fintype.card Cs := Fintype.card_of_bijective ⟨hγinj, hγsurj⟩
    have hsN : (Fintype.card N : ℝ) = N.ncard := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hs' := hs hN
    let r : N → Cs → Prop := fun y c => ¬ Cov (Jdd Δ J part D) f' c.1 (Sum.inl y.1)
    have hX : ∀ y : N, Fintype.card N ≤ 2 * (Finset.univ.filter fun c : Cs => r y c).card := by
      intro y
      have hcov : (Finset.univ.filter fun c : Cs => Cov (Jdd Δ J part D) f' c.1 (Sum.inl y.1)).card ≤
          J.degree y.1 := by
        calc (Finset.univ.filter fun c : Cs => Cov (Jdd Δ J part D) f' c.1 (Sum.inl y.1)).card
            = ((Finset.univ.filter fun c : Cs => Cov (Jdd Δ J part D) f' c.1 (Sum.inl y.1)) :
                Set Cs).ncard := (Set.ncard_coe_finset _).symm
          _ ≤ {c | Cov (Jdd Δ J part D) f' c (Sum.inl y.1)}.ncard :=
              Set.ncard_le_ncard_of_injOn (fun c => c.1) (fun c hc => by simpa using hc)
                (fun a _ b _ h => Subtype.ext h) (Set.toFinite _)
          _ ≤ {z | J.Adj y.1 z}.ncard := ncard_cov_le_deg J part (Nset_part_ne J part y.2)
          _ = J.degree y.1 := (deg_eq_ncard J y.1).symm
      have h1 := card_not_ge (fun c : Cs => Cov (Jdd Δ J part D) f' c.1 (Sum.inl y.1)) _ hcov
      have hd := hdegN y.1 y.2
      have h2 : (Fintype.card N : ℝ) ≤ ((Finset.univ.filter fun c : Cs => r y c).card : ℝ) + J.degree y.1 := by
        rw [hcard]; exact_mod_cast h1
      have h3 : (Fintype.card N : ℝ) ≤ 2 * ((Finset.univ.filter fun c : Cs => r y c).card : ℝ) := by
        rw [hsN] at h2 ⊢; rw [hsN] at *; linarith
      exact_mod_cast h3
    have hY : ∀ c : Cs, Fintype.card N ≤ 2 * (Finset.univ.filter fun y : N => r y c).card := by
      intro c
      have hcov : (Finset.univ.filter fun y : N => Cov (Jdd Δ J part D) f' c.1 (Sum.inl y.1)).card ≤
          {v | Cov (Jdd Δ J part D) f' c.1 v}.ncard := by
        calc (Finset.univ.filter fun y : N => Cov (Jdd Δ J part D) f' c.1 (Sum.inl y.1)).card
            = ((Finset.univ.filter fun y : N => Cov (Jdd Δ J part D) f' c.1 (Sum.inl y.1)) :
                Set N).ncard := (Set.ncard_coe_finset _).symm
          _ ≤ {v | Cov (Jdd Δ J part D) f' c.1 v}.ncard :=
              Set.ncard_le_ncard_of_injOn (fun y => Sum.inl y.1) (fun y hy => by simpa using hy)
                (fun a _ b _ h => Subtype.ext (Sum.inl.inj h)) (Set.toFinite _)
      have h1 := card_not_ge (fun y : N => Cov (Jdd Δ J part D) f' c.1 (Sum.inl y.1)) _ hcov
      have hd := hsz c.1
      have h2 : (Fintype.card N : ℝ) ≤ ((Finset.univ.filter fun y : N => r y c).card : ℝ) +
          ({v | Cov (Jdd Δ J part D) f' c.1 v}.ncard : ℝ) := by exact_mod_cast h1
      have h3 : (Fintype.card N : ℝ) ≤ 2 * ((Finset.univ.filter fun y : N => r y c).card : ℝ) := by
        rw [hsN] at h2 ⊢; linarith
      exact_mod_cast h3
    obtain ⟨σ, hσ⟩ := half_hall r hcard hX hY
    refine ⟨fun w => if h : w ∈ N then (σ ⟨w, h⟩).1 else f' (Sum.inl u) (Sum.inl w), ?_, ?_, ?_, ?_⟩
    · intro y hy y' hy' h
      simp only [dif_pos hy, dif_pos hy'] at h
      have := σ.injective (Subtype.ext h)
      exact congrArg Subtype.val this
    · intro y hy c hc h
      simp only [dif_pos hy] at h
      exact hσ ⟨y, hy⟩ (h ▸ hc)
    · intro y hy
      simp only [dif_pos hy]
      have := (σ ⟨y, hy⟩).2
      simp only [Cs, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
    · intro e he
      have hmem : f' (Sum.inl u) (Sum.inr e) ∈ Cs := by
        simp only [Cs, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨e, he, rfl⟩
      refine ⟨(σ.symm ⟨_, hmem⟩).1, (σ.symm ⟨_, hmem⟩).2, ?_⟩
      simp only [dif_pos (σ.symm ⟨_, hmem⟩).2]
      simp
  · refine ⟨fun w => f' (Sum.inl u) (Sum.inl w), ?_, ?_, ?_, ?_⟩
    · intro y hy; exact absurd ⟨y, hy⟩ hN
    · intro y hy; exact absurd ⟨y, hy⟩ hN
    · intro y hy; exact absurd ⟨y, hy⟩ hN
    · intro e he; exact absurd ⟨e.1.2, mem_N_of_isRem J part he⟩ hN
end LiftD
section LiftE
variable {W : Type} [Fintype W] {Δ : ℕ} (J : SimpleGraph W) [DecidableRel J.Adj]
  (part : W → Option (Fin 4))
lemma swap_card {α : Type*} (S S'' : Set α) (r0 a0 : α) (hr : r0 ∈ S) (ha : a0 ∉ S)
    (h : S'' = insert a0 (S \ {r0})) (q : α → Prop) (hq : q r0 ↔ q a0) (hfin : S.Finite) :
    {v | q v ∧ v ∈ S''}.ncard = {v | q v ∧ v ∈ S}.ncard := by
  by_cases h0 : q r0
  · have h1 : {v | q v ∧ v ∈ S''} = insert a0 ({v | q v ∧ v ∈ S} \ {r0}) := by
      ext v
      simp only [h, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_diff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hqv, rfl | ⟨h1, h2⟩⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨hqv, h1⟩, h2⟩
      · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
        · exact ⟨hq.1 h0, Or.inl rfl⟩
        · exact ⟨h1, Or.inr ⟨h2, h3⟩⟩
    have hfinX : {v | q v ∧ v ∈ S}.Finite := hfin.subset (fun v hv => hv.2)
    have hm : r0 ∈ {v | q v ∧ v ∈ S} := ⟨h0, hr⟩
    have hna : a0 ∉ {v | q v ∧ v ∈ S} \ {r0} := fun hm' => ha hm'.1.2
    rw [h1, Set.ncard_insert_of_notMem hna hfinX.diff, Set.ncard_diff_singleton_of_mem hm]
    have : 0 < {v | q v ∧ v ∈ S}.ncard := (Set.ncard_pos hfinX).2 ⟨r0, hm⟩
    omega
  · have h2 : ¬ q a0 := fun h' => h0 (hq.2 h')
    congr 1
    ext v
    simp only [h, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_diff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hqv, rfl | ⟨h1, h3⟩⟩
      · exact absurd hqv h2
      · exact ⟨hqv, h1⟩
    · rintro ⟨hqv, h1⟩
      refine ⟨hqv, Or.inr ⟨h1, ?_⟩⟩
      rintro rfl; exact h0 hqv
theorem step_reattach {D : Set (W × Option (Fin 4))} {u : W} {o : Option (Fin 4)} (hnot : (u, o) ∉ D)
    {f' : Wd Δ J part → Wd Δ J part → Fin Δ} (hf' : Col (Jdd Δ J part D) f')
    (hsz : ∀ c, ({v | Cov (Jdd Δ J part D) f' c v}.ncard : ℝ) ≤ 2 * alpha * Δ + 8)
    (hdegN : ∀ y ∈ Nset Δ J part u o, ((J.degree y : ℕ) : ℝ) ≤ alpha * Δ)
    (hs : (Nset Δ J part u o).Nonempty → 8 * alpha * Δ ≤ ((Nset Δ J part u o).ncard : ℝ))
    (hαΔ : 4 ≤ alpha * Δ) :
    ∃ f'' : Wd Δ J part → Wd Δ J part → Fin Δ, Col (Jdd Δ J part (insert (u, o) D)) f'' ∧
      (∀ c, {v | Cov (Jdd Δ J part (insert (u, o) D)) f'' c v}.ncard =
        {v | Cov (Jdd Δ J part D) f' c v}.ncard) ∧
      (∀ c i, cnt (Jdd Δ J part (insert (u, o) D)) f'' c (fun a => partd Δ J part a = some i) =
        cnt (Jdd Δ J part D) f' c (fun a => partd Δ J part a = some i)) ∧
      (∀ c w, part w = none → (Cov (Jdd Δ J part (insert (u, o) D)) f'' c (Sum.inl w) ↔
        Cov (Jdd Δ J part D) f' c (Sum.inl w))) := by
  classical
  obtain ⟨τ, hinj, havoid, hinto, honto⟩ := exists_tau J part hnot hf' hsz hdegN hs hαΔ
  have hNu : ∀ y ∈ Nset Δ J part u o, (Sum.inl y : Wd Δ J part) ≠ Sum.inl u :=
    fun y hy h => Nset_ne J part hy (Sum.inl.inj h).symm
  have hcol : Col (Jdd Δ J part (insert (u, o) D)) (newCol Δ J part u o τ f') := by
    apply col_new J part hnot hf' hinj
    · intro y hy b hb h
      exact havoid y hy _ ⟨b, hb, rfl⟩ h
    · intro y hy b hb hbr h
      obtain ⟨e0, he0, he0c⟩ := hinto y hy
      have := hf'.2 (Sum.inl u) b (Sum.inr e0) hb (jdd_leaf_adj J part hnot he0) (h.trans he0c.symm)
      exact hbr e0 this he0
  have hcovu : ∀ c, Cov (Jdd Δ J part (insert (u, o) D)) (newCol Δ J part u o τ f') c (Sum.inl u) ↔
      Cov (Jdd Δ J part D) f' c (Sum.inl u) := by
    intro c
    rw [cov_at_u J part hnot hf']
    by_cases hc : ∃ e, isRem Δ J part u o e ∧ f' (Sum.inl u) (Sum.inr e) = c
    · obtain ⟨e, he, hec⟩ := hc
      obtain ⟨y, hy, hyc⟩ := honto e he
      constructor
      · intro _; exact ⟨Sum.inr e, jdd_leaf_adj J part hnot he, hec⟩
      · intro _; exact Or.inr ⟨y, hy, hyc.trans hec⟩
    · constructor
      · rintro (⟨h, _⟩ | ⟨y, hy, hyc⟩)
        · exact h
        · obtain ⟨e, he, hec⟩ := hinto y hy
          exact absurd ⟨e, he, hec.trans hyc⟩ hc
      · intro h; exact Or.inl ⟨h, hc⟩
  have hinr_nr : ∀ c e, ¬ isRem Δ J part u o e →
      (Cov (Jdd Δ J part (insert (u, o) D)) (newCol Δ J part u o τ f') c (Sum.inr e) ↔
        Cov (Jdd Δ J part D) f' c (Sum.inr e)) := by
    intro c e he
    refine cov_old J part hnot c ?_ (fun h => Sum.inr_ne_inl h) (fun e' h => by
      have := Sum.inr.inj h; rw [← this]; exact he)
    intro b
    exact ⟨fun h => Sum.inr_ne_inl h.1, fun h => by
      obtain ⟨_, y, _, hy⟩ := h; exact Sum.inr_ne_inl hy⟩
  have hinl_o : ∀ c w, w ≠ u → w ∉ Nset Δ J part u o →
      (Cov (Jdd Δ J part (insert (u, o) D)) (newCol Δ J part u o τ f') c (Sum.inl w) ↔
        Cov (Jdd Δ J part D) f' c (Sum.inl w)) := by
    intro c w hwu hwN
    refine cov_old J part hnot c ?_ (fun h => hwu (Sum.inl.inj h)) (fun e h => by simp at h)
    intro b
    refine ⟨?_, ?_⟩
    · rintro ⟨h1, _⟩; exact hwu (Sum.inl.inj h1)
    · rintro ⟨_, y, hy, hv⟩
      have := Sum.inl.inj hv
      subst this
      exact hwN hy
  have hleaf' : ∀ c e, isRem Δ J part u o e →
      (Cov (Jdd Δ J part D) f' c (Sum.inr e) ↔ f' (Sum.inl u) (Sum.inr e) = c) := by
    intro c e he
    constructor
    · rintro ⟨b, hb, hc⟩
      rcases b with x | e'
      · have h1 := (jdd_rl J part).1 hb
        have hxu : x = u := h1.1.symm.trans he.1
        subst hxu
        rw [← hf'.1 _ _ hb]; exact hc
      · exact absurd hb (jdd_rr J part)
    · intro h
      exact ⟨Sum.inl u, (jdd_leaf_adj J part hnot he).symm, by rw [← hf'.1 _ _ (jdd_leaf_adj J part hnot he)]; exact h⟩
  have hsame : ∀ c, ¬ (∃ e, isRem Δ J part u o e ∧ f' (Sum.inl u) (Sum.inr e) = c) →
      {v | Cov (Jdd Δ J part (insert (u, o) D)) (newCol Δ J part u o τ f') c v} =
        {v | Cov (Jdd Δ J part D) f' c v} := by
    intro c hc
    ext v
    simp only [Set.mem_setOf_eq]
    rcases v with w | e
    · by_cases hwu : w = u
      · subst hwu; exact hcovu c
      · by_cases hwN : w ∈ Nset Δ J part u o
        · rw [cov_at_N J part hnot c hwN (hNu w hwN)]
          constructor
          · rintro (h | h)
            · exact h
            · obtain ⟨e, he, hec⟩ := hinto w hwN
              exact absurd ⟨e, he, hec.trans h.symm⟩ hc
          · exact Or.inl
        · exact hinl_o c w hwu hwN
    · by_cases hr : isRem Δ J part u o e
      · constructor
        · intro h; exact absurd h (cov_leaf_rem J part hnot c e hr)
        · intro h; exact absurd ((hleaf' c e hr).1 h ▸ ⟨e, hr, rfl⟩ : ∃ e, isRem Δ J part u o e ∧ f' (Sum.inl u) (Sum.inr e) = c) hc
      · exact hinr_nr c e hr
  have hswap : ∀ c, (∃ e, isRem Δ J part u o e ∧ f' (Sum.inl u) (Sum.inr e) = c) →
      ∃ e0 y0, isRem Δ J part u o e0 ∧ f' (Sum.inl u) (Sum.inr e0) = c ∧ y0 ∈ Nset Δ J part u o ∧
        τ y0 = c ∧ Sum.inr e0 ∈ {v | Cov (Jdd Δ J part D) f' c v} ∧
        Sum.inl y0 ∉ {v | Cov (Jdd Δ J part D) f' c v} ∧
        {v | Cov (Jdd Δ J part (insert (u, o) D)) (newCol Δ J part u o τ f') c v} =
          insert (Sum.inl y0) ({v | Cov (Jdd Δ J part D) f' c v} \ {Sum.inr e0}) := by
    intro c hc
    obtain ⟨e0, he0, he0c⟩ := hc
    obtain ⟨y0, hy0, hτ⟩ := honto e0 he0
    rw [he0c] at hτ
    refine ⟨e0, y0, he0, he0c, hy0, hτ, ?_, ?_, ?_⟩
    · exact (hleaf' c e0 he0).2 he0c
    · intro h; exact havoid y0 hy0 c h hτ.symm
    · ext v
      simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_diff, Set.mem_singleton_iff]
      rcases v with w | e
      · by_cases hwu : w = u
        · subst hwu
          rw [hcovu c]
          constructor
          · intro h; exact Or.inr ⟨h, by simp⟩
          · rintro (h | ⟨h, _⟩)
            · exact absurd (Sum.inl.inj h) (Nset_ne J part hy0)
            · exact h
        · by_cases hwN : w ∈ Nset Δ J part u o
          · rw [cov_at_N J part hnot c hwN (hNu w hwN)]
            by_cases hw0 : w = y0
            · subst hw0
              exact ⟨fun _ => Or.inl rfl, fun _ => Or.inr hτ.symm⟩
            · constructor
              · rintro (h | h)
                · exact Or.inr ⟨h, by simp⟩
                · exact absurd (hinj w hwN y0 hy0 (h.symm.trans hτ.symm)) hw0
              · rintro (h | ⟨h, _⟩)
                · exact absurd (Sum.inl.inj h) hw0
                · exact Or.inl h
          · rw [hinl_o c w hwu hwN]
            constructor
            · intro h; exact Or.inr ⟨h, by simp⟩
            · rintro (h | ⟨h, _⟩)
              · exact absurd (Sum.inl.inj h ▸ hy0) hwN
              · exact h
      · by_cases hr : isRem Δ J part u o e
        · rw [(hleaf' c e hr)]
          constructor
          · intro h; exact absurd h (cov_leaf_rem J part hnot c e hr)
          · rintro (h | ⟨h, hne⟩)
            · simp at h
            · exfalso; apply hne
              have h2 := h
              congr 1
              have := hf'.2 (Sum.inl u) (Sum.inr e) (Sum.inr e0) (jdd_leaf_adj J part hnot hr)
                (jdd_leaf_adj J part hnot he0) (h2.trans he0c.symm)
              exact Sum.inr.inj this
        · rw [hinr_nr c e hr]
          constructor
          · intro h; exact Or.inr ⟨h, fun h' => hr (by have := Sum.inr.inj h'; rw [this]; exact he0)⟩
          · rintro (h | ⟨h, _⟩)
            · simp at h
            · exact h
  refine ⟨newCol Δ J part u o τ f', hcol, ?_, ?_, ?_⟩
  · intro c
    by_cases hc : ∃ e, isRem Δ J part u o e ∧ f' (Sum.inl u) (Sum.inr e) = c
    · obtain ⟨e0, y0, he0, he0c, hy0, hτ, hr, ha, hS⟩ := hswap c hc
      have := swap_card _ _ (Sum.inr e0) (Sum.inl y0) hr ha hS (fun _ => True) Iff.rfl (Set.toFinite _)
      simpa using this
    · rw [hsame c hc]
  · intro c i
    by_cases hc : ∃ e, isRem Δ J part u o e ∧ f' (Sum.inl u) (Sum.inr e) = c
    · obtain ⟨e0, y0, he0, he0c, hy0, hτ, hr, ha, hS⟩ := hswap c hc
      exact swap_card _ _ (Sum.inr e0) (Sum.inl y0) hr ha hS (fun a => partd Δ J part a = some i)
        (by simp only [partd_inl, partd_inr]; rw [he0.2, hy0.2]) (Set.toFinite _)
    · have h := hsame c hc
      simp only [Set.ext_iff, Set.mem_setOf_eq] at h
      unfold cnt; simp only [h]
  · intro c w hw
    by_cases hwu : w = u
    · subst hwu; exact hcovu c
    · refine cov_old J part hnot c ?_ ?_ ?_
      · intro b
        refine ⟨?_, ?_⟩
        · rintro ⟨h1, _⟩; exact hwu (Sum.inl.inj h1)
        · rintro ⟨_, y, hy, hv⟩
          have := Sum.inl.inj hv
          subst this
          exact Nset_part_ne J part hy hw
      · intro h; exact hwu (Sum.inl.inj h)
      · intro e he; simp at he
end LiftE
section LiftF
variable {W : Type} [Fintype W] {Δ : ℕ} (J : SimpleGraph W) [DecidableRel J.Adj]
  (part : W → Option (Fin 4))
lemma Nset_card {u : W} {o : Option (Fin 4)} (h : (Nset Δ J part u o).Nonempty) :
    8 * alpha * Δ ≤ ((Nset Δ J part u o).ncard : ℝ) := by
  obtain ⟨y, hL, hpo⟩ := h
  obtain ⟨hu, hadj, i, hi, hlarge⟩ := hL
  have hoi : o = some i := by rw [← hpo]; exact hi
  have : Nset Δ J part u o = {x | J.Adj u x ∧ part x = some i} := by
    ext x
    constructor
    · rintro ⟨hx, hxo⟩; exact ⟨link_adj J part hx, by rw [hxo, hoi]⟩
    · rintro ⟨hx, hxi⟩; exact ⟨⟨hu, hx, i, hxi, hlarge⟩, by rw [hxi, hoi]⟩
  rw [this]; exact hlarge
lemma four_le_alpha_mul (hΔ : 2 ^ 51 ≤ Δ) : (4 : ℝ) ≤ alpha * Δ := by
  unfold alpha
  have h1 : ((2 ^ 51 : ℕ) : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have h2 : (4 : ℝ) * 2 ^ 35 ≤ ((2 ^ 51 : ℕ) : ℝ) := by norm_num
  have hpos : (0 : ℝ) < 2 ^ 35 := by positivity
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hpos]
  linarith
lemma size_bound (hΔ0 : 0 < Δ) {g : Wd Δ J part → Wd Δ J part → Fin Δ} (hg : Col (Jd Δ J part) g)
    (h5 : (((Jd Δ J part).edgeFinset.card : ℕ) : ℝ) ≤ alpha * Δ ^ 2)
    (hsz : ∀ c c', {v | Cov (Jd Δ J part) g c v}.ncard ≤ {v | Cov (Jd Δ J part) g c' v}.ncard + 8) :
    ∀ c, (({v | Cov (Jd Δ J part) g c v}.ncard : ℕ) : ℝ) ≤ 2 * alpha * Δ + 8 := by
  intro c
  have hsum := sum_cnt (Jd Δ J part) hg (fun _ => True)
  have hsum2 : ∑ c', {v | Cov (Jd Δ J part) g c' v}.ncard = 2 * (Jd Δ J part).edgeFinset.card := by
    have e1 : ∀ c', cnt (Jd Δ J part) g c' (fun _ => True) = {v | Cov (Jd Δ J part) g c' v}.ncard := by
      intro c'; unfold cnt; simp
    simp only [e1] at hsum
    rw [hsum]
    simp only [if_true]
    exact SimpleGraph.sum_degrees_eq_twice_card_edges _
  have h1 : Δ * {v | Cov (Jd Δ J part) g c v}.ncard ≤ 2 * (Jd Δ J part).edgeFinset.card + 8 * Δ := by
    calc Δ * {v | Cov (Jd Δ J part) g c v}.ncard
        = ∑ _c' : Fin Δ, {v | Cov (Jd Δ J part) g c v}.ncard := by simp
      _ ≤ ∑ c' : Fin Δ, ({v | Cov (Jd Δ J part) g c' v}.ncard + 8) :=
          Finset.sum_le_sum (fun c' _ => hsz c c')
      _ = 2 * (Jd Δ J part).edgeFinset.card + 8 * Δ := by
          rw [Finset.sum_add_distrib, hsum2]; simp [mul_comm]
  have h2 : (Δ : ℝ) * ({v | Cov (Jd Δ J part) g c v}.ncard : ℝ) ≤ 2 * ((Jd Δ J part).edgeFinset.card : ℝ) + 8 * Δ := by
    exact_mod_cast h1
  have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ0
  by_contra hcon
  push Not at hcon
  nlinarith
lemma lift_ind (h4a : (4 : ℝ) ≤ alpha * Δ) (hdegV : ∀ v, part v ≠ none → (J.degree v : ℝ) ≤ alpha * Δ)
    {g1 : Wd Δ J part → Wd Δ J part → Fin Δ} (hg1 : Col (Jd Δ J part) g1)
    (hU1 : ∀ c w, part w = none → Cov (Jd Δ J part) g1 c (Sum.inl w))
    (hsz : ∀ c, (({v | Cov (Jd Δ J part) g1 c v}.ncard : ℕ) : ℝ) ≤ 2 * alpha * Δ + 8) :
    ∀ T : Finset (W × Option (Fin 4)), ∃ f' : Wd Δ J part → Wd Δ J part → Fin Δ,
      Col (Jdd Δ J part ↑T) f' ∧
      (∀ c, {v | Cov (Jdd Δ J part ↑T) f' c v}.ncard = {v | Cov (Jd Δ J part) g1 c v}.ncard) ∧
      (∀ c i, cnt (Jdd Δ J part ↑T) f' c (fun a => partd Δ J part a = some i) =
        cnt (Jd Δ J part) g1 c (fun a => partd Δ J part a = some i)) ∧
      (∀ c w, part w = none → Cov (Jdd Δ J part ↑T) f' c (Sum.inl w)) := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Jdd_empty]
    exact ⟨g1, hg1, fun _ => rfl, fun _ _ => rfl, hU1⟩
  | insert a T ha ih =>
    obtain ⟨f', hf', h2, h3, h4⟩ := ih
    obtain ⟨u, o⟩ := a
    have hnot : (u, o) ∉ (↑T : Set (W × Option (Fin 4))) := by simpa using ha
    obtain ⟨f'', hf'', g2, g3, g4⟩ := step_reattach J part hnot hf'
      (fun c => by rw [h2 c]; exact hsz c)
      (fun y hy => hdegV y (Nset_part_ne J part hy))
      (fun h => Nset_card J part h) h4a
    refine ⟨f'', ?_, ?_, ?_, ?_⟩
    · rw [Finset.coe_insert]; exact hf''
    · intro c; rw [Finset.coe_insert, g2 c, h2 c]
    · intro c i; rw [Finset.coe_insert, g3 c i, h3 c i]
    · intro c w hw; rw [Finset.coe_insert, g4 c w hw]; exact h4 c w hw
end LiftF
section SelectA
variable {W : Type} [Fintype W] {Δ : ℕ} (J : SimpleGraph W) [DecidableRel J.Adj]
  (part : W → Option (Fin 4)) (p : Fin 4 → ℕ)
lemma crossG_adj {lab : W → Fin 4} {x y : W} : (crossG J lab).Adj x y ↔ J.Adj x y ∧ lab x ≠ lab y := Iff.rfl
lemma cutcond_transfer (h7 : CutOdd Δ J part p) (h8 : CutEven Δ J part p) (lab : W → Fin 4)
    (hlab : ∀ v i, part v = some i → lab v = rep (SwAdj Δ J part) i) :
    CutCond Δ (crossG J lab) lab (pAssign part p (rep (SwAdj Δ J part)) lab) := by
  intro I
  simp only []
  set rp := rep (SwAdj Δ J part) with hrp
  set I' : Finset (Fin 4) := Finset.univ.filter (fun i => rp i ∈ I) with hI'
  set S : Finset W := Finset.univ.filter (fun v => lab v ∈ I) with hS
  have hSI : ∀ v i, part v = some i → (v ∈ S ↔ i ∈ I') := by
    intro v i hv
    simp [hS, hI', hlab v i hv]
  have hsetB : {x : W × W | (crossG J lab).Adj x.1 x.2 ∧ lab x.1 ∈ I ∧ lab x.2 ∉ I} =
      {q : W × W | q.1 ∈ S ∧ (J.Adj q.1 q.2 ∧ (q.1 ∈ S ↔ q.2 ∉ S))} := by
    ext ⟨x, y⟩
    simp only [Set.mem_setOf_eq, crossG_adj, hS, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hxy, hne⟩, hx, hy⟩
      exact ⟨hx, hxy, by simp [hx, hy]⟩
    · rintro ⟨hx, hxy, hiff⟩
      have hy : lab y ∉ I := by
        intro hy; exact (hiff.1 hx) hy
      exact ⟨⟨hxy, fun h => hy (h ▸ hx)⟩, hx, hy⟩
  have hdd : ∀ v, {w | (crossG J lab).Adj v w ∧ (lab v ∈ I ↔ lab w ∉ I)}.ncard =
      {w | J.Adj v w ∧ (v ∈ S ↔ w ∉ S)}.ncard := by
    intro v
    congr 1
    ext w
    simp only [Set.mem_setOf_eq, crossG_adj, hS, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hvw, _⟩, hiff⟩; exact ⟨hvw, hiff⟩
    · rintro ⟨hvw, hiff⟩
      refine ⟨⟨hvw, fun h => ?_⟩, hiff⟩
      rw [h] at hiff
      exact (iff_not_self hiff).elim
  have hB : {x : W × W | (crossG J lab).Adj x.1 x.2 ∧ lab x.1 ∈ I ∧ lab x.2 ∉ I}.ncard =
      ∑ v ∈ S, {w | J.Adj v w ∧ (v ∈ S ↔ w ∉ S)}.ncard := by
    rw [hsetB, sum_ncard_eq S (fun v w => J.Adj v w ∧ (v ∈ S ↔ w ∉ S))]
  have hU : {v | v ∈ S ∧ part v = none}.ncard = {u | part u = none ∧ lab u ∈ I}.ncard := by
    congr 1; ext v
    simp only [Set.mem_setOf_eq, hS, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hp1 : ∑ r ∈ I, ∑ j ∈ Finset.univ.filter (fun j => rp j = r), p j = ∑ j ∈ I', p j := by
    have hfib : ∀ r ∈ I, Finset.univ.filter (fun j => rp j = r) = I'.filter (fun j => rp j = r) := by
      intro r hr; ext j
      simp only [hI', Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; exact ⟨h ▸ hr, h⟩
      · intro h; exact h.2
    rw [Finset.sum_congr rfl (fun r hr => by rw [hfib r hr])]
    exact Finset.sum_fiberwise_of_maps_to (g := rp) (t := I) (fun j hj => by
      have := (Finset.mem_filter.1 hj).2; exact this) p
  have hp2 : ∑ r ∈ I, {u | part u = none ∧ lab u = r}.ncard = {u | part u = none ∧ lab u ∈ I}.ncard := by
    have e1 : ∀ r, {u | part u = none ∧ lab u = r}.ncard =
        (Finset.univ.filter (fun u => part u = none ∧ lab u = r)).card := fun r => by
      convert (card_filter_eq_ncard (fun u => part u = none ∧ lab u = r)).symm
    have e2 : {u | part u = none ∧ lab u ∈ I}.ncard =
        (Finset.univ.filter (fun u => part u = none ∧ lab u ∈ I)).card := by
      convert (card_filter_eq_ncard (fun u => part u = none ∧ lab u ∈ I)).symm
    rw [e2, Finset.card_eq_sum_card_fiberwise (f := lab) (t := I) (fun x hx => by
      have := (Finset.mem_filter.1 hx).2.2; exact this)]
    apply Finset.sum_congr rfl
    intro r hr
    rw [e1 r, Finset.filter_filter]
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hr⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
  have hp : ∑ r ∈ I, pAssign part p rp lab r = {u | part u = none ∧ lab u ∈ I}.ncard + ∑ j ∈ I', p j := by
    simp only [pAssign]
    rw [Finset.sum_add_distrib, hp1, hp2, add_comm]
  refine ⟨fun hodd => ?_, fun heven v => ?_⟩
  · rw [hB]
    apply h7 S I' hSI
    rw [hU, ← hp]; exact hodd
  · rw [hdd v, hB]
    exact h8 S I' hSI (by rw [hU, ← hp]; exact heven) v
lemma even_of_invol {α : Type*} (S : Finset α) (g : α → α) (hmem : ∀ a ∈ S, g a ∈ S)
    (hinv : ∀ a ∈ S, g (g a) = a) (hne : ∀ a ∈ S, g a ≠ a) : Even S.card := by
  classical
  have h : ∑ a ∈ S, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun a _ => g a) (fun a _ => by decide) (fun a ha _ => hne a ha)
      (fun a ha => hmem a ha) (fun a ha => hinv a ha)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact (ZMod.natCast_eq_zero_iff_even).1 h
def Inner (J : SimpleGraph W) (f : W → W → Fin Δ) (lab : W → Fin 4) (c : Fin Δ) (i : Fin 4) : Set W :=
  {v | lab v = i ∧ ∃ w, J.Adj v w ∧ f v w = c ∧ lab w = i}
lemma Inner_even {f : W → W → Fin Δ} (hf : Col J f) (lab : W → Fin 4) (c : Fin Δ) (i : Fin 4) :
    Even (Inner J f lab c i).ncard := by
  classical
  have hfin : (Inner J f lab c i).Finite := Set.toFinite _
  rw [Set.ncard_eq_toFinset_card _ hfin]
  let g : W → W := fun v => if h : ∃ w, J.Adj v w ∧ f v w = c then h.choose else v
  have hg : ∀ v ∈ Inner J f lab c i, J.Adj v (g v) ∧ f v (g v) = c ∧ lab (g v) = i := by
    intro v hv
    obtain ⟨h1, w, hw, hwc, hwl⟩ := hv
    have h : ∃ w, J.Adj v w ∧ f v w = c := ⟨w, hw, hwc⟩
    have hs := h.choose_spec
    have : g v = h.choose := by simp only [g, dif_pos h]
    have hweq : h.choose = w := hf.2 v _ _ hs.1 hw (hs.2.trans hwc.symm)
    rw [this, hweq]; exact ⟨hw, hwc, hwl⟩
  apply even_of_invol hfin.toFinset g
  · intro v hv
    have hv' : v ∈ Inner J f lab c i := by simpa using hv
    obtain ⟨hadj, hc, hl⟩ := hg v hv'
    simp only [Set.Finite.mem_toFinset]
    exact ⟨hl, v, hadj.symm, (hf.1 _ _ hadj).symm.trans hc, hv'.1⟩
  · intro v hv
    have hv' : v ∈ Inner J f lab c i := by simpa using hv
    obtain ⟨hadj, hc, hl⟩ := hg v hv'
    have hcv : f (g v) v = c := (hf.1 _ _ hadj).symm.trans hc
    have h : ∃ w, J.Adj (g v) w ∧ f (g v) w = c := ⟨v, hadj.symm, hcv⟩
    have hs := h.choose_spec
    have : g (g v) = h.choose := by simp only [g, dif_pos h]
    rw [this]
    exact hf.2 (g v) _ _ hs.1 hadj.symm (hs.2.trans hcv.symm)
  · intro v hv
    have hv' : v ∈ Inner J f lab c i := by simpa using hv
    obtain ⟨hadj, _, _⟩ := hg v hv'
    exact fun h => hadj.ne h.symm
lemma cnt_cross_split {f : W → W → Fin Δ} (hf : Col J f) (lab : W → Fin 4) (c : Fin Δ) (i : Fin 4) :
    cnt J f c (fun v => lab v = i) =
      cnt (crossG J lab) f c (fun v => lab v = i) + (Inner J f lab c i).ncard := by
  unfold cnt
  have hset : {v | lab v = i ∧ Cov J f c v} =
      {v | lab v = i ∧ Cov (crossG J lab) f c v} ∪ Inner J f lab c i := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_union, Inner]
    constructor
    · rintro ⟨hl, w, hw, hc⟩
      by_cases hlw : lab w = i
      · exact Or.inr ⟨hl, w, hw, hc, hlw⟩
      · exact Or.inl ⟨hl, w, ⟨hw, fun h => hlw (h ▸ hl)⟩, hc⟩
    · rintro (⟨hl, w, hw, hc⟩ | ⟨hl, w, hw, hc, _⟩)
      · exact ⟨hl, w, hw.1, hc⟩
      · exact ⟨hl, w, hw, hc⟩
  have hdisj : Disjoint {v | lab v = i ∧ Cov (crossG J lab) f c v} (Inner J f lab c i) := by
    rw [Set.disjoint_left]
    rintro v ⟨hl, w, hw, hc⟩ ⟨_, w', hw', hc', hl'⟩
    have : w = w' := hf.2 v w w' hw.1 hw' (hc.trans hc'.symm)
    subst this
    exact hw.2 (hl.trans hl'.symm)
  rw [hset, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
lemma cnt_cross_parity (lab : W → Fin 4) {f : W → W → Fin Δ} (hf : Col J f) (c : Fin Δ) (i : Fin 4) :
    cnt J f c (fun v => lab v = i) % 2 = cnt (crossG J lab) f c (fun v => lab v = i) % 2 := by
  have h1 := cnt_cross_split J hf lab c i
  obtain ⟨k, hk⟩ := Inner_even J hf lab c i
  omega
lemma darts_cross_parity (lab : W → Fin 4) (i : Fin 4) :
    {x : W × W | lab x.1 = i ∧ J.Adj x.1 x.2}.ncard % 2 =
      {x : W × W | lab x.1 = i ∧ (crossG J lab).Adj x.1 x.2}.ncard % 2 := by
  have hsetR : {x : W × W | lab x.1 = i ∧ J.Adj x.1 x.2} =
      {x : W × W | lab x.1 = i ∧ (crossG J lab).Adj x.1 x.2} ∪
        {x : W × W | lab x.1 = i ∧ J.Adj x.1 x.2 ∧ lab x.2 = i} := by
    ext ⟨x, y⟩
    simp only [Set.mem_setOf_eq, Set.mem_union, crossG_adj]
    constructor
    · rintro ⟨hl, hxy⟩
      by_cases hy : lab y = i
      · exact Or.inr ⟨hl, hxy, hy⟩
      · exact Or.inl ⟨hl, hxy, fun h => hy (h ▸ hl)⟩
    · rintro (⟨hl, hxy, _⟩ | ⟨hl, hxy, _⟩)
      · exact ⟨hl, hxy⟩
      · exact ⟨hl, hxy⟩
  have hdisj : Disjoint {x : W × W | lab x.1 = i ∧ (crossG J lab).Adj x.1 x.2}
      {x : W × W | lab x.1 = i ∧ J.Adj x.1 x.2 ∧ lab x.2 = i} := by
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨hl, hxy, hne⟩ ⟨_, _, hy⟩
    exact hne (hl.trans hy.symm)
  have hQeven : Even {x : W × W | lab x.1 = i ∧ J.Adj x.1 x.2 ∧ lab x.2 = i}.ncard := by
    classical
    have hfin : {x : W × W | lab x.1 = i ∧ J.Adj x.1 x.2 ∧ lab x.2 = i}.Finite := Set.toFinite _
    rw [Set.ncard_eq_toFinset_card _ hfin]
    apply even_of_invol _ (fun x => (x.2, x.1))
    · rintro ⟨x, y⟩ hx
      simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hx ⊢
      exact ⟨hx.2.2, hx.2.1.symm, hx.1⟩
    · rintro ⟨x, y⟩ _; rfl
    · rintro ⟨x, y⟩ hx
      simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hx
      intro h
      exact hx.2.1.ne (Prod.mk.inj h).1.symm
  obtain ⟨k, hk⟩ := hQeven
  rw [hsetR, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
  omega
lemma cnt_comb_sum (g : W → W → Fin Δ) (c : Fin Δ) (rp : Fin 4 → Fin 4) (r : Fin 4) :
    cnt J g c (fun v => ∃ i, part v = some i ∧ rp i = r) =
      ∑ l ∈ Finset.univ.filter (fun l => rp l = r), cnt J g c (fun v => part v = some l) := by
  simp only [cnt_eq_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rcases hpv : part v with _ | j
  · simp [hpv]
  · by_cases hj : rp j = r
    · by_cases hcv : Cov J g c v
      · rw [if_pos ⟨⟨j, rfl, hj⟩, hcv⟩, Finset.sum_eq_single j]
        · rw [if_pos ⟨rfl, hcv⟩]
        · intro b _ hb; rw [if_neg]; rintro ⟨h1, _⟩; exact hb (Option.some.inj h1).symm
        · intro hn; exact absurd (by simpa using hj) hn
      · rw [if_neg (fun h => hcv h.2)]
        symm; apply Finset.sum_eq_zero; intro i _; rw [if_neg]; exact fun h => hcv h.2
    · rw [if_neg (by rintro ⟨⟨i, hi, hr⟩, _⟩; cases hi; exact hj hr)]
      symm; apply Finset.sum_eq_zero; intro i hi; rw [if_neg]
      rintro ⟨h1, _⟩; cases h1; exact hj (Finset.mem_filter.1 hi).2
lemma cnt_lab_eq (g : W → W → Fin Δ) (c : Fin Δ) (rp : Fin 4 → Fin 4) (lab : W → Fin 4)
    (hlab : ∀ v i, part v = some i → lab v = rp i) (hU : ∀ u, part u = none → Cov J g c u) (r : Fin 4) :
    cnt J g c (fun v => lab v = r) =
      ∑ l ∈ Finset.univ.filter (fun l => rp l = r), cnt J g c (fun v => part v = some l) +
        {u | part u = none ∧ lab u = r}.ncard := by
  rw [← cnt_comb_sum J part g c rp r]
  have hsplit : {x | lab x = r ∧ Cov J g c x} =
      {x | (∃ i, part x = some i ∧ rp i = r) ∧ Cov J g c x} ∪ {u | part u = none ∧ lab u = r} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_union]
    constructor
    · rintro ⟨hl, hx⟩
      rcases hpx : part x with _ | i
      · exact Or.inr ⟨rfl, hl⟩
      · exact Or.inl ⟨⟨i, rfl, by rw [← hlab x i hpx]; exact hl⟩, hx⟩
    · rintro (⟨⟨i, hi, hr⟩, hx⟩ | ⟨hu, hl⟩)
      · exact ⟨by rw [hlab x i hi]; exact hr, hx⟩
      · exact ⟨hl, hU x hu⟩
  have hdisj : Disjoint {x | (∃ i, part x = some i ∧ rp i = r) ∧ Cov J g c x}
      {u | part u = none ∧ lab u = r} := by
    rw [Set.disjoint_left]
    rintro x ⟨⟨i, hi, _⟩, _⟩ ⟨hu, _⟩
    rw [hi] at hu; exact absurd hu (by simp)
  unfold cnt
  rw [hsplit, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
lemma sum_pair_mod {ι : Type*} (F : Finset ι) (a b : ι → ℕ) (h : ∀ l ∈ F, (a l + b l) % 2 = 0) :
    (∑ l ∈ F, a l + ∑ l ∈ F, b l) % 2 = 0 := by
  rw [← Finset.sum_add_distrib, Finset.sum_nat_mod]
  have : ∑ l ∈ F, (a l + b l) % 2 = 0 := Finset.sum_eq_zero (fun l hl => h l hl)
  rw [this]
lemma degsum_transfer (hsum : ∀ i, (∑ v, if part v = some i then J.degree v else 0) % 2 = Δ * p i % 2)
    (hdegU : ∀ u, part u = none → J.degree u = Δ) (lab : W → Fin 4)
    (hlab : ∀ v i, part v = some i → lab v = rep (SwAdj Δ J part) i) (i : Fin 4) :
    {x : W × W | lab x.1 = i ∧ (crossG J lab).Adj x.1 x.2}.ncard % 2 =
      Δ * pAssign part p (rep (SwAdj Δ J part)) lab i % 2 := by
  set rp := rep (SwAdj Δ J part) with hrp
  have hcard := darts_cross_parity J lab i
  have hR : {x : W × W | lab x.1 = i ∧ J.Adj x.1 x.2}.ncard =
      ∑ x, if lab x = i then {y | J.Adj x y}.ncard else 0 := by
    have := sum_ncard_eq (Finset.univ.filter (fun x : W => lab x = i)) (fun v w => J.Adj v w)
    rw [← Finset.sum_filter]
    convert this.symm using 2
    simp
  have hpt : ∀ x, (if lab x = i then {y | J.Adj x y}.ncard else 0) =
      ∑ l ∈ Finset.univ.filter (fun l => rp l = i), (if part x = some l then {y | J.Adj x y}.ncard else 0) +
        (if part x = none ∧ lab x = i then Δ else 0) := by
    intro x
    rcases hpx : part x with _ | j
    · by_cases hl : lab x = i
      · simp [hl, hdegU x hpx, ← deg_eq_ncard J x]
      · simp [hl]
    · have hlx := hlab x j hpx
      by_cases hj : rp j = i
      · rw [if_pos (hlx.trans hj), Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro hn; exact absurd (by simpa using hj) hn
      · rw [if_neg (fun h => hj (hlx.symm.trans h))]
        simp only [reduceCtorEq, false_and, if_false, add_zero]
        symm; apply Finset.sum_eq_zero; intro l hl
        have : l ≠ j := by rintro rfl; exact hj (Finset.mem_filter.1 hl).2
        simp [Ne.symm this]
  have hD : ∑ x, (if lab x = i then {y | J.Adj x y}.ncard else 0) =
      ∑ l ∈ Finset.univ.filter (fun l => rp l = i), ∑ x, (if part x = some l then J.degree x else 0) +
        Δ * {u | part u = none ∧ lab u = i}.ncard := by
    simp only [hpt, Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    congr 1
    · apply Finset.sum_congr rfl; intro l _; apply Finset.sum_congr rfl; intro x _
      simp [deg_eq_ncard J x]
    · have e : {u | part u = none ∧ lab u = i}.ncard =
          (Finset.univ.filter (fun u => part u = none ∧ lab u = i)).card := by
        convert (card_filter_eq_ncard (fun u => part u = none ∧ lab u = i)).symm
      rw [e, mul_comm, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_filter]
  have hmodsum : (∑ l ∈ Finset.univ.filter (fun l => rp l = i),
        ∑ x, (if part x = some l then J.degree x else 0)) % 2 =
      (Δ * ∑ l ∈ Finset.univ.filter (fun l => rp l = i), p l) % 2 := by
    rw [Finset.sum_nat_mod, Finset.mul_sum, Finset.sum_nat_mod (f := fun l => Δ * p l)]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    exact hsum l
  simp only [pAssign]
  rw [mul_add]
  omega
end SelectA
namespace StepXP
section StepXA
lemma ncard_end {U : Type} [Fintype U] (F : Finset U) (Q : U → Fin 2 → Prop) :
    {i : ↥F × Fin 2 | Q i.1.1 i.2}.ncard = ∑ u ∈ F, ((if Q u 0 then 1 else 0) + (if Q u 1 then 1 else 0)) := by
  classical
  rw [← card_filter_eq_ncard, Finset.card_filter, Fintype.sum_prod_type]
  rw [← Finset.sum_coe_sort F (fun u => ((if Q u 0 then 1 else 0) + (if Q u 1 then 1 else 0)))]
  apply Finset.sum_congr rfl
  intro e _
  rw [Fin.sum_univ_two]
lemma ncard_edge {U : Type} [Fintype U] (F : Finset U) (Q : U → Prop) :
    {e : ↥F | Q e.1}.ncard = ∑ u ∈ F, (if Q u then 1 else 0) := by
  classical
  rw [← card_filter_eq_ncard, Finset.card_filter]
  rw [← Finset.sum_coe_sort F (fun u => (if Q u then 1 else 0))]
lemma class_deg_eq {U : Type} [Fintype U] (F : Finset U) (cU : U → ℕ) (col : ↥F → ℕ)
    (hc : ∀ u (h : u ∈ F), cU u = col ⟨u, h⟩) (lab : U → Fin 2 → Fin 4) (j : ℕ) (x : Fin 4) :
    {i : ↥F × Fin 2 | col i.1 = j ∧ lab i.1.1 i.2 = x}.ncard =
      ∑ u ∈ F.filter (fun u => cU u = j), ((if lab u 0 = x then 1 else 0) + (if lab u 1 = x then 1 else 0)) := by
  classical
  have hs : {i : ↥F × Fin 2 | col i.1 = j ∧ lab i.1.1 i.2 = x} =
      {i : ↥F × Fin 2 | cU i.1.1 = j ∧ lab i.1.1 i.2 = x} := by
    ext i
    simp only [Set.mem_setOf_eq]
    rw [hc _ i.1.2]
  rw [hs, ncard_end F (fun u b => cU u = j ∧ lab u b = x), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : cU u = j <;> simp [hu]
lemma c5_inst (hC5 : C5H) {U : Type} [Fintype U] (lab : U → Fin 2 → Fin 4) (prt : U → Fin 2 → ℕ)
    (F : Finset U) (h1 : ∀ u ∈ F, lab u 0 ≠ lab u 1)
    (h2 : ∀ x, Even (∑ u ∈ F, ((if lab u 0 = x then 1 else 0) + (if lab u 1 = x then 1 else 0))))
    (h3 : ∀ (S : Set (Fin 4)) (x : Fin 4) (P : ℕ),
      2 * (∑ u ∈ F, ((if lab u 0 = x ∧ prt u 0 = P ∧ (lab u 0 ∈ S ↔ lab u 1 ∉ S) then 1 else 0) +
        (if lab u 1 = x ∧ prt u 1 = P ∧ (lab u 0 ∈ S ↔ lab u 1 ∉ S) then 1 else 0)))
      ≤ ∑ u ∈ F, (if (lab u 0 ∈ S ↔ lab u 1 ∉ S) then 1 else 0)) :
    ∃ col : U → ℕ,
      (∀ j x, (∑ u ∈ F.filter (fun u => col u = j),
          ((if lab u 0 = x then 1 else 0) + (if lab u 1 = x then 1 else 0))) = 0 ∨
        (∑ u ∈ F.filter (fun u => col u = j),
          ((if lab u 0 = x then 1 else 0) + (if lab u 1 = x then 1 else 0))) = 2) ∧
      ∀ u ∈ F, ∀ u' ∈ F, ∀ b b' : Fin 2, (u, b) ≠ (u', b') → col u = col u' → lab u b = lab u' b' →
        prt u b ≠ prt u' b' := by
  classical
  obtain ⟨col, hcol1, hcol2⟩ := hC5 ↥F (fun e b => lab e.1 b) (fun e b => prt e.1 b)
    (fun e => h1 e.1 e.2)
    (fun x => by
      have := ncard_end F (fun u b => lab u b = x)
      beta_reduce at this
      show Even {i : ↥F × Fin 2 | lab i.1.1 i.2 = x}.ncard
      rw [this]; convert h2 x)
    (fun S x P => by
      have e1 := ncard_end F (fun u b => lab u b = x ∧ prt u b = P ∧ (lab u 0 ∈ S ↔ lab u 1 ∉ S))
      have e2 := ncard_edge F (fun u => (lab u 0 ∈ S ↔ lab u 1 ∉ S))
      beta_reduce at e1 e2
      show 2 * {i : ↥F × Fin 2 | lab i.1.1 i.2 = x ∧ prt i.1.1 i.2 = P ∧ (lab i.1.1 0 ∈ S ↔ lab i.1.1 1 ∉ S)}.ncard ≤
        {e : ↥F | lab e.1 0 ∈ S ↔ lab e.1 1 ∉ S}.ncard
      rw [e1, e2]; convert h3 S x P)
  have hc : ∀ u (h : u ∈ F), (fun u => if h : u ∈ F then col ⟨u, h⟩ else 0) u = col ⟨u, h⟩ := by
    intro u h; simp [dif_pos h]
  refine ⟨fun u => if h : u ∈ F then col ⟨u, h⟩ else 0, ?_, ?_⟩
  · intro j x
    have h0 := hcol1 j x
    rw [class_deg_eq F _ col hc lab j x] at h0
    simpa using h0
  · intro u hu u' hu' b b' hne hc' hl
    have := hcol2 (⟨u, hu⟩, b) (⟨u', hu'⟩, b') (by
      intro h
      apply hne
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at h ⊢
      exact h) (by simpa [dif_pos hu, dif_pos hu'] using hc') hl
    exact this
lemma greedy_choice {ι α : Type*} [DecidableEq ι] [DecidableEq α] [Nonempty α] (s : Finset ι)
    (L : ι → Finset α) (R : ι → ι → Prop) [DecidableRel R] (hR : ∀ i j, R i j → R j i)
    (h : ∀ i ∈ s, (s.filter (R i)).card < (L i).card) :
    ∃ f : ι → α, (∀ i ∈ s, f i ∈ L i) ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → R i j → f i ≠ f j := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary α, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨f, hf1, hf2⟩ := ih fun i hi => lt_of_le_of_lt (Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.subset_insert a s))) (h i (Finset.mem_insert_of_mem hi))
    obtain ⟨c, hcL, hcn⟩ : ∃ c ∈ L a, c ∉ (s.filter (R a)).image f := by
      by_contra hno
      push Not at hno
      have := (Finset.card_le_card (fun c hc => hno c hc)).trans Finset.card_image_le
      have := (h a (Finset.mem_insert_self a s)).trans_le (this.trans (Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.subset_insert a s))))
      omega
    have hupd : ∀ i ∈ s, Function.update f a c i = f i := fun i hi =>
      Function.update_of_ne (fun (h' : i = a) => ha (h' ▸ hi)) _ _
    have hnew : ∀ j ∈ s, R a j → c ≠ f j := fun j hj hr he =>
      hcn (Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨hj, hr⟩, he.symm⟩)
    refine ⟨Function.update f a c, fun i hi => ?_, fun i hi j hj hij hr => ?_⟩
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · simpa using hcL
      · rw [hupd i hi]; exact hf1 i hi
    · rcases Finset.mem_insert.1 hi with rfl | his <;> rcases Finset.mem_insert.1 hj with rfl | hjs
      · exact absurd rfl hij
      · rw [Function.update_self, hupd j hjs]; exact hnew j hjs hr
      · rw [Function.update_self, hupd i his]; exact (hnew i his (hR _ _ hr)).symm
      · rw [hupd i his, hupd j hjs]; exact hf2 i his j hjs hij hr
lemma list_greedy {W : Type} {Δ : ℕ} (Jg : Finset ℕ) (V : ℕ → Finset W) (Occ : W → Finset (Fin Δ))
    (Sel : Finset (Fin Δ)) (A B : ℕ)
    (hV : ∀ j ∈ Jg, (V j).card ≤ 8)
    (hB : ∀ v, (Jg.filter fun j => v ∈ V j).card ≤ B)
    (hA : ∀ v, (Occ v).card ≤ A) (h8 : 8 * (A + B) < Sel.card) :
    ∃ γ : ℕ → Fin Δ, (∀ j ∈ Jg, γ j ∈ Sel) ∧ (∀ j ∈ Jg, ∀ v ∈ V j, γ j ∉ Occ v) ∧
      ∀ j ∈ Jg, ∀ j' ∈ Jg, j ≠ j' → (∃ v, v ∈ V j ∧ v ∈ V j') → γ j ≠ γ j' := by
  classical
  obtain ⟨c0, -⟩ := Finset.card_pos.1 (by omega : 0 < Sel.card)
  have : Nonempty (Fin Δ) := ⟨c0⟩
  obtain ⟨γ, h1, h2⟩ := greedy_choice Jg (fun j => Sel \ (V j).biUnion Occ)
    (fun j j' => ∃ v, v ∈ V j ∧ v ∈ V j') (fun j j' ⟨v, h, h'⟩ => ⟨v, h', h⟩) fun j hj => by
      have hF1 : ((V j).biUnion Occ).card ≤ 8 * A :=
        Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun v _ => hA v).trans (by
          simpa using Nat.mul_le_mul_right A (hV j hj)))
      have hF2 : (Jg.filter fun j' => ∃ v, v ∈ V j ∧ v ∈ V j').card ≤ 8 * B := by
        have hsub : (Jg.filter fun j' => ∃ v, v ∈ V j ∧ v ∈ V j') ⊆
            (V j).biUnion fun v => Jg.filter fun j' => v ∈ V j' := by
          intro j' hj'
          obtain ⟨hj'J, v, hv, hv'⟩ := Finset.mem_filter.1 hj'
          exact Finset.mem_biUnion.2 ⟨v, hv, Finset.mem_filter.2 ⟨hj'J, hv'⟩⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
          ((Finset.sum_le_sum fun v _ => hB v).trans (by simpa using Nat.mul_le_mul_right B (hV j hj))))
      have := Finset.le_card_sdiff ((V j).biUnion Occ) Sel
      omega
  refine ⟨γ, fun j hj => (Finset.mem_sdiff.1 (h1 j hj)).1, fun j hj v hv ho => ?_, h2⟩
  exact (Finset.mem_sdiff.1 (h1 j hj)).2 (Finset.mem_biUnion.2 ⟨v, hv, ho⟩)
end StepXA
section StepXB
variable {W : Type} [Fintype W] {Δ : ℕ}
abbrev Rc (K : SimpleGraph W) (lab : W → Fin 4) : Type := {e : W × W // K.Adj e.1 e.2 ∧ lab e.1 < lab e.2}
def ep {K : SimpleGraph W} {lab : W → Fin 4} (e : Rc K lab) : Fin 2 → W := ![e.1.1, e.1.2]
def wcode (w : W) : ℕ := (Fintype.equivFin W w : ℕ)
lemma wcode_lt (w : W) : wcode w < Fintype.card W := (Fintype.equivFin W w).2
lemma wcode_inj : Function.Injective (wcode (W := W)) := by
  intro a b h
  exact (Fintype.equivFin W).injective (Fin.ext h)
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
def wcut {U : Type} (L : U → Fin 2 → Fin 4) (S : Set (Fin 4)) (u : U) : ℕ :=
  if (L u 0 ∈ S ↔ L u 1 ∉ S) then 1 else 0
def wfp {U : Type} (L : U → Fin 2 → Fin 4) (Pt : U → Fin 2 → ℕ) (S : Set (Fin 4)) (x : Fin 4) (P : ℕ)
    (u : U) : ℕ :=
  (if L u 0 = x ∧ Pt u 0 = P ∧ (L u 0 ∈ S ↔ L u 1 ∉ S) then 1 else 0) +
  (if L u 1 = x ∧ Pt u 1 = P ∧ (L u 0 ∈ S ↔ L u 1 ∉ S) then 1 else 0)
lemma cut_parity {U : Type} (L : U → Fin 2 → Fin 4) (F : Finset U) (S : Set (Fin 4)) :
    (∑ u ∈ F, wcut L S u) % 2 = (∑ x ∈ Finset.univ.filter (· ∈ S), ∑ u ∈ F, wdeg L x u) % 2 := by
  classical
  rw [Finset.sum_comm, Finset.sum_nat_mod, Finset.sum_nat_mod (f := fun u => ∑ x ∈ Finset.univ.filter (· ∈ S), wdeg L x u)]
  apply congrArg (· % 2)
  apply Finset.sum_congr rfl
  intro u _
  have h : ∑ x ∈ Finset.univ.filter (· ∈ S), wdeg L x u = (if L u 0 ∈ S then 1 else 0) + (if L u 1 ∈ S then 1 else 0) := by
    simp only [wdeg, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_ite_eq]; simp
    · rw [Finset.sum_ite_eq]; simp
  rw [h]
  unfold wcut
  by_cases h0 : L u 0 ∈ S <;> by_cases h1 : L u 1 ∈ S <;> simp [h0, h1]
section Sums
variable {K : SimpleGraph W} {lab : W → Fin 4} (a : AuxD) (φ : W → W → Fin Δ)
lemma Fsel_biUnion (C : Finset (Fin Δ)) :
    Fsel a K lab φ C = C.biUnion (fun c => Fsel a K lab φ {c}) := by
  ext u
  simp only [Fsel, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
    Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨colU φ u, h1, rfl, h2⟩
  · rintro ⟨c, hc, h1, h2⟩; exact ⟨h1 ▸ hc, h2⟩
lemma Fsel_disj {c c' : Fin Δ} (h : c ≠ c') :
    Disjoint (Fsel a K lab φ {c}) (Fsel a K lab φ {c'}) := by
  rw [Finset.disjoint_left]
  intro u hu hu'
  simp only [Fsel, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hu hu'
  exact h (hu.1.symm.trans hu'.1)
lemma sum_Fsel (C : Finset (Fin Δ)) (w : Ue K lab Δ → ℕ) :
    ∑ u ∈ Fsel a K lab φ C, w u = ∑ c ∈ C, ∑ u ∈ Fsel a K lab φ {c}, w u := by
  rw [Fsel_biUnion, Finset.sum_biUnion]
  intro c _ c' _ hcc'
  exact Fsel_disj a φ hcc'
lemma sum_Fsel_single (c : Fin Δ) (w : Ue K lab Δ → ℕ) :
    ∑ u ∈ Fsel a K lab φ {c}, w u =
      ∑ e : Rc K lab, (if φ e.1.1 e.1.2 = c then w (Sum.inl e) else 0) +
      ∑ s : Fin 2, (if s.val < a.na then w (Sum.inr (c, s)) else 0) := by
  classical
  rw [Fsel, Finset.sum_filter, Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl; intro e _
    simp [colU, actU]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single c]
    · apply Finset.sum_congr rfl; intro s _
      simp [colU, actU]
    · intro c' _ hc'
      apply Finset.sum_eq_zero; intro s _
      simp [colU, hc']
    · simp
end Sums
section Darts
variable {K : SimpleGraph W} {lab : W → Fin 4}
lemma sum_sub {α : Type*} [Fintype α] (Q : α → Prop) (f : α → ℕ) :
    ∑ x : {x // Q x}, f x.1 = ∑ x, if Q x then f x else 0 := by
  classical
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) f).symm
lemma sum_darts (hcr : ∀ x y, K.Adj x y → lab x ≠ lab y) (g : W → W → ℕ) :
    ∑ a : W, ∑ b : W, (if K.Adj a b then g a b else 0) =
      ∑ e : Rc K lab, (g e.1.1 e.1.2 + g e.1.2 e.1.1) := by
  classical
  have h1 : ∑ a : W, ∑ b : W, (if K.Adj a b then g a b else 0) =
      ∑ p : W × W, (if K.Adj p.1 p.2 then g p.1 p.2 else 0) := by
    rw [Fintype.sum_prod_type]
  have h2 : ∀ p : W × W, (if K.Adj p.1 p.2 then g p.1 p.2 else 0) =
      (if K.Adj p.1 p.2 ∧ lab p.1 < lab p.2 then g p.1 p.2 else 0) +
      (if K.Adj p.2 p.1 ∧ lab p.2 < lab p.1 then g p.1 p.2 else 0) := by
    intro p
    by_cases h : K.Adj p.1 p.2
    · have hne := hcr _ _ h
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [h, hlt, not_lt_of_gt hlt]
      · simp [h, hgt, h.symm, not_lt_of_gt hgt]
    · have h' : ¬ K.Adj p.2 p.1 := fun h' => h h'.symm
      simp [h, h']
  rw [h1]
  simp_rw [h2]
  rw [Finset.sum_add_distrib]
  have e1 := sum_sub (fun p : W × W => K.Adj p.1 p.2 ∧ lab p.1 < lab p.2) (fun p => g p.1 p.2)
  have e2 := sum_sub (fun p : W × W => K.Adj p.1 p.2 ∧ lab p.1 < lab p.2) (fun p => g p.2 p.1)
  have e3 : ∑ p : W × W, (if K.Adj p.2 p.1 ∧ lab p.2 < lab p.1 then g p.1 p.2 else 0) =
      ∑ q : W × W, (if K.Adj q.1 q.2 ∧ lab q.1 < lab q.2 then g q.2 q.1 else 0) :=
    (Equiv.prodComm W W).sum_comp (fun q : W × W => if K.Adj q.1 q.2 ∧ lab q.1 < lab q.2 then g q.2 q.1 else 0)
  rw [e3, Finset.sum_add_distrib]
  convert congrArg₂ (· + ·) e1.symm e2.symm using 2 <;> congr!
variable {φ : W → W → Fin Δ}
lemma nb_le_one (hφ : Col K φ) (a : W) (c : Fin Δ) :
    (Finset.univ.filter fun b => K.Adj a b ∧ φ a b = c).card ≤ 1 := by
  apply Finset.card_le_one.2
  intro b hb b' hb'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb hb'
  exact hφ.2 a b b' hb.1 hb'.1 (hb.2.trans hb'.2.symm)
lemma nb_eq (hφ : Col K φ) (a : W) (c : Fin Δ) :
    (Finset.univ.filter fun b => K.Adj a b ∧ φ a b = c).card = if Cov K φ c a then 1 else 0 := by
  by_cases h : Cov K φ c a
  · rw [if_pos h]
    obtain ⟨w, hw, hwc⟩ := h
    apply le_antisymm (nb_le_one hφ a c)
    exact Finset.card_pos.2 ⟨w, by simp [hw, hwc]⟩
  · rw [if_neg h]
    apply Finset.card_eq_zero.2
    apply Finset.filter_eq_empty_iff.2
    intro b _ hb
    exact h ⟨b, hb.1, hb.2⟩
lemma real_deg_single (hcr : ∀ x y, K.Adj x y → lab x ≠ lab y) (hφ : Col K φ) (c : Fin Δ) (x : Fin 4) :
    ∑ e : Rc K lab, (if φ e.1.1 e.1.2 = c then
      ((if lab e.1.1 = x then 1 else 0) + (if lab e.1.2 = x then 1 else 0)) else 0) =
    cnt K φ c (fun v => lab v = x) := by
  classical
  have h1 := sum_darts hcr (fun a b => if φ a b = c ∧ lab a = x then 1 else 0)
  have h2 : ∀ e : Rc K lab, ((if φ e.1.1 e.1.2 = c ∧ lab e.1.1 = x then 1 else 0) +
      (if φ e.1.2 e.1.1 = c ∧ lab e.1.2 = x then 1 else 0)) =
      (if φ e.1.1 e.1.2 = c then
      ((if lab e.1.1 = x then 1 else 0) + (if lab e.1.2 = x then 1 else 0)) else 0) := by
    intro e
    rw [hφ.1 _ _ e.2.1.symm]
    by_cases hc : φ e.1.1 e.1.2 = c <;> simp [hc]
  simp_rw [h2] at h1
  rw [← h1, cnt_eq_sum K φ c (fun v => lab v = x)]
  apply Finset.sum_congr rfl
  intro a _
  have := nb_eq hφ a c
  rw [Finset.card_filter] at this
  have h3 : ∑ b : W, (if K.Adj a b then (if φ a b = c ∧ lab a = x then 1 else 0) else 0) =
      if lab a = x then ∑ b : W, (if K.Adj a b ∧ φ a b = c then 1 else 0) else 0 := by
    by_cases hx : lab a = x
    · simp only [hx, if_true, and_true]
      apply Finset.sum_congr rfl; intro b _
      by_cases h : K.Adj a b <;> by_cases h' : φ a b = c <;> simp [h, h']
    · simp [hx]
  rw [h3, this]
  by_cases hx : lab a = x <;> by_cases hc : Cov K φ c a <;> simp [hx, hc]
lemma real_fp_single_le (hcr : ∀ x y, K.Adj x y → lab x ≠ lab y) (hφ : Col K φ) (c : Fin Δ)
    (S : Set (Fin 4)) (x : Fin 4) (P : ℕ) :
    ∑ e : Rc K lab, (if φ e.1.1 e.1.2 = c then
      ((if lab e.1.1 = x ∧ wcode e.1.1 = P ∧ (lab e.1.1 ∈ S ↔ lab e.1.2 ∉ S) then 1 else 0) +
       (if lab e.1.2 = x ∧ wcode e.1.2 = P ∧ (lab e.1.1 ∈ S ↔ lab e.1.2 ∉ S) then 1 else 0)) else 0) ≤ 1 := by
  classical
  have h1 := sum_darts hcr (fun a b => if lab a = x ∧ wcode a = P ∧ (lab a ∈ S ↔ lab b ∉ S) ∧ φ a b = c then 1 else 0)
  have h2 : ∀ e : Rc K lab, ((if lab e.1.1 = x ∧ wcode e.1.1 = P ∧ (lab e.1.1 ∈ S ↔ lab e.1.2 ∉ S) ∧ φ e.1.1 e.1.2 = c then 1 else 0) +
      (if lab e.1.2 = x ∧ wcode e.1.2 = P ∧ (lab e.1.2 ∈ S ↔ lab e.1.1 ∉ S) ∧ φ e.1.2 e.1.1 = c then 1 else 0)) =
      (if φ e.1.1 e.1.2 = c then
      ((if lab e.1.1 = x ∧ wcode e.1.1 = P ∧ (lab e.1.1 ∈ S ↔ lab e.1.2 ∉ S) then 1 else 0) +
       (if lab e.1.2 = x ∧ wcode e.1.2 = P ∧ (lab e.1.1 ∈ S ↔ lab e.1.2 ∉ S) then 1 else 0)) else 0) := by
    intro e
    rw [hφ.1 _ _ e.2.1.symm]
    by_cases hc : φ e.1.1 e.1.2 = c
    · simp only [hc, and_true, if_true]
      have : (lab e.1.2 ∈ S ↔ lab e.1.1 ∉ S) ↔ (lab e.1.1 ∈ S ↔ lab e.1.2 ∉ S) := by tauto
      simp only [this]
    · simp [hc]
  simp_rw [h2] at h1
  rw [← h1]
  have h3 : ∀ a : W, ∑ b : W, (if K.Adj a b then
      (if lab a = x ∧ wcode a = P ∧ (lab a ∈ S ↔ lab b ∉ S) ∧ φ a b = c then 1 else 0) else 0) ≤
      if wcode a = P then 1 else 0 := by
    intro a
    by_cases hP : wcode a = P
    · simp only [hP, if_true]
      calc _ ≤ ∑ b : W, (if K.Adj a b ∧ φ a b = c then 1 else 0) := by
            apply Finset.sum_le_sum; intro b _
            by_cases h : K.Adj a b <;> by_cases h' : φ a b = c <;> simp [h, h'] <;> split_ifs <;> omega
        _ = (Finset.univ.filter fun b => K.Adj a b ∧ φ a b = c).card := by
            rw [Finset.card_filter]
        _ ≤ 1 := nb_le_one hφ a c
    · have : ∀ b : W, (if K.Adj a b then
          (if lab a = x ∧ wcode a = P ∧ (lab a ∈ S ↔ lab b ∉ S) ∧ φ a b = c then 1 else 0) else 0) = 0 := by
        intro b; simp [hP]
      simp [this, hP]
  calc _ ≤ ∑ a : W, (if wcode a = P then 1 else 0) := Finset.sum_le_sum fun a _ => h3 a
    _ = (Finset.univ.filter fun a : W => wcode a = P).card := by rw [Finset.card_filter]
    _ ≤ 1 := by
      apply Finset.card_le_one.2
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact wcode_inj (ha.trans hb.symm)
lemma real_cut_eq (hcr : ∀ x y, K.Adj x y → lab x ≠ lab y) (S : Set (Fin 4)) :
    ∑ e : Rc K lab, (if (lab e.1.1 ∈ S ↔ lab e.1.2 ∉ S) then 1 else 0) =
      {x : W × W | K.Adj x.1 x.2 ∧ lab x.1 ∈ (Finset.univ.filter (· ∈ S) : Finset (Fin 4)) ∧
        lab x.2 ∉ (Finset.univ.filter (· ∈ S) : Finset (Fin 4))}.ncard := by
  classical
  have h1 := sum_darts hcr (fun a b => if lab a ∈ S ∧ lab b ∉ S then 1 else 0)
  have h2 : ∀ e : Rc K lab, ((if lab e.1.1 ∈ S ∧ lab e.1.2 ∉ S then 1 else 0) +
      (if lab e.1.2 ∈ S ∧ lab e.1.1 ∉ S then 1 else 0)) =
      (if (lab e.1.1 ∈ S ↔ lab e.1.2 ∉ S) then 1 else 0) := by
    intro e
    by_cases h0 : lab e.1.1 ∈ S <;> by_cases h1 : lab e.1.2 ∈ S <;> simp [h0, h1]
  simp_rw [h2] at h1
  rw [← h1, ← card_filter_eq_ncard, Finset.card_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  by_cases h : K.Adj a b <;> by_cases h' : lab a ∈ S <;> by_cases h'' : lab b ∈ S <;> simp [h, h', h'']
lemma real_fp_le (hcr : ∀ x y, K.Adj x y → lab x ≠ lab y) (S : Set (Fin 4)) (x : Fin 4) (v : W) :
    ∑ e : Rc K lab,
      ((if lab e.1.1 = x ∧ wcode e.1.1 = wcode v ∧ (lab e.1.1 ∈ S ↔ lab e.1.2 ∉ S) then 1 else 0) +
       (if lab e.1.2 = x ∧ wcode e.1.2 = wcode v ∧ (lab e.1.1 ∈ S ↔ lab e.1.2 ∉ S) then 1 else 0)) ≤
      {w | K.Adj v w ∧ (lab v ∈ (Finset.univ.filter (· ∈ S) : Finset (Fin 4)) ↔
        lab w ∉ (Finset.univ.filter (· ∈ S) : Finset (Fin 4)))}.ncard := by
  classical
  have h1 := sum_darts hcr (fun a b => if lab a = x ∧ wcode a = wcode v ∧ (lab a ∈ S ↔ lab b ∉ S) then 1 else 0)
  have h2 : ∀ e : Rc K lab, ((if lab e.1.1 = x ∧ wcode e.1.1 = wcode v ∧ (lab e.1.1 ∈ S ↔ lab e.1.2 ∉ S) then 1 else 0) +
      (if lab e.1.2 = x ∧ wcode e.1.2 = wcode v ∧ (lab e.1.2 ∈ S ↔ lab e.1.1 ∉ S) then 1 else 0)) =
      ((if lab e.1.1 = x ∧ wcode e.1.1 = wcode v ∧ (lab e.1.1 ∈ S ↔ lab e.1.2 ∉ S) then 1 else 0) +
       (if lab e.1.2 = x ∧ wcode e.1.2 = wcode v ∧ (lab e.1.1 ∈ S ↔ lab e.1.2 ∉ S) then 1 else 0)) := by
    intro e
    have : (lab e.1.2 ∈ S ↔ lab e.1.1 ∉ S) ↔ (lab e.1.1 ∈ S ↔ lab e.1.2 ∉ S) := by tauto
    simp only [this]
  simp_rw [h2] at h1
  rw [← h1, ← card_filter_eq_ncard, Finset.card_filter]
  have h3 : ∀ a : W, ∑ b : W, (if K.Adj a b then
      (if lab a = x ∧ wcode a = wcode v ∧ (lab a ∈ S ↔ lab b ∉ S) then 1 else 0) else 0) =
      if a = v ∧ lab a = x then ∑ b : W, (if K.Adj v b ∧ (lab v ∈ (Finset.univ.filter (· ∈ S) : Finset (Fin 4)) ↔
        lab b ∉ (Finset.univ.filter (· ∈ S) : Finset (Fin 4))) then 1 else 0) else 0 := by
    intro a
    by_cases hav : a = v
    · subst hav
      by_cases hx : lab a = x
      · simp only [hx, and_self, if_true, true_and]
        apply Finset.sum_congr rfl; intro b _
        by_cases h : K.Adj a b <;> simp [h]
      · simp [hx]
    · have : wcode a ≠ wcode v := fun h => hav (wcode_inj h)
      simp [hav, this]
  calc _ = ∑ a : W, (if a = v ∧ lab a = x then ∑ b : W, (if K.Adj v b ∧ (lab v ∈ (Finset.univ.filter (· ∈ S) : Finset (Fin 4)) ↔
        lab b ∉ (Finset.univ.filter (· ∈ S) : Finset (Fin 4))) then 1 else 0) else 0) := by
        apply Finset.sum_congr rfl; intro a _; exact h3 a
    _ ≤ ∑ a : W, (if a = v then ∑ b : W, (if K.Adj v b ∧ (lab v ∈ (Finset.univ.filter (· ∈ S) : Finset (Fin 4)) ↔
        lab b ∉ (Finset.univ.filter (· ∈ S) : Finset (Fin 4))) then 1 else 0) else 0) := by
        apply Finset.sum_le_sum; intro a _
        by_cases h : a = v <;> by_cases h' : lab a = x <;> simp [h, h'] <;> first | omega | (split_ifs <;> omega) | skip
    _ = _ := by
        rw [Finset.sum_ite_eq' Finset.univ v]
        simp
lemma nbr_le (hφ : Col K φ) (v : W) : {w | K.Adj v w}.ncard ≤ Δ := by
  have : (φ v) '' {w | K.Adj v w} ⊆ Set.univ := Set.subset_univ _
  have h2 := Set.ncard_le_ncard this (Set.toFinite _)
  rw [Set.ncard_univ] at h2
  have hinj : Set.InjOn (φ v) {w | K.Adj v w} := fun a ha b hb hab => hφ.2 v a b ha hb hab
  rw [Set.InjOn.ncard_image hinj] at h2
  simpa using h2
end Darts
section PerColour
variable {K : SimpleGraph W} {lab : W → Fin 4} (a : AuxD) {φ : W → W → Fin Δ}
def auxd (a : AuxD) (x : Fin 4) : ℕ :=
  ∑ s : Fin 2, if s.val < a.na then ((if a.AU s = x then 1 else 0) + (if a.AV s = x then 1 else 0)) else 0
def AuxOK (a : AuxD) (p' : Fin 4 → ℕ) : Prop := ∀ x, auxd a x = if p' x % 2 = 1 then 1 else 0
lemma wdeg_inl (e : Rc K lab) (x : Fin 4) :
    wdeg (labU a) x (Sum.inl e : Ue K lab Δ) = (if lab e.1.1 = x then 1 else 0) + (if lab e.1.2 = x then 1 else 0) := by
  simp only [wdeg, labU, ep, Sum.elim_inl]
  rfl
lemma wdeg_inr (c : Fin Δ × Fin 2) (x : Fin 4) :
    wdeg (labU a) x (Sum.inr c : Ue K lab Δ) = (if a.AU c.2 = x then 1 else 0) + (if a.AV c.2 = x then 1 else 0) := by
  simp only [wdeg, labU, AuxD.lbl, Sum.elim_inr]
  rfl
lemma dg_single (hcr : ∀ x y, K.Adj x y → lab x ≠ lab y) (hφ : Col K φ) (c : Fin Δ) (x : Fin 4) :
    ∑ u ∈ Fsel a K lab φ {c}, wdeg (labU a) x u = cnt K φ c (fun v => lab v = x) + auxd a x := by
  rw [sum_Fsel_single a φ c, ← real_deg_single hcr hφ c x]
  congr 1
lemma wdeg_ne (hne : ∀ e : Rc K lab, lab e.1.1 ≠ lab e.1.2) (u : Ue K lab Δ) :
    labU a u 0 ≠ labU a u 1 := by
  rcases u with e | c
  · simpa [labU, ep] using hne e
  · simpa [labU, AuxD.lbl] using a.hne c.2
lemma wfp_le (hne : ∀ e : Rc K lab, lab e.1.1 ≠ lab e.1.2) (S : Set (Fin 4)) (x : Fin 4) (P : ℕ)
    (u : Ue K lab Δ) :
    wfp (labU a) prtU S x P u ≤ wcut (labU a) S u := by
  have h := wdeg_ne a hne u
  unfold wfp wcut
  by_cases hc : (labU a u 0 ∈ S ↔ labU a u 1 ∉ S)
  · simp only [hc, and_true, if_true]
    split_ifs <;> first | omega | (exfalso; simp_all)
  · simp [hc]
lemma wfp_le_one (hne : ∀ e : Rc K lab, lab e.1.1 ≠ lab e.1.2) (S : Set (Fin 4)) (x : Fin 4) (P : ℕ)
    (u : Ue K lab Δ) :
    wfp (labU a) prtU S x P u ≤ 1 := by
  have h := wdeg_ne a hne u
  unfold wfp
  split_ifs <;> first | omega | (exfalso; simp_all)
lemma fp_single_le (hcr : ∀ x y, K.Adj x y → lab x ≠ lab y) (hφ : Col K φ) (c : Fin Δ)
    (S : Set (Fin 4)) (x : Fin 4) (P : ℕ) :
    ∑ u ∈ Fsel a K lab φ {c}, wfp (labU a) prtU S x P u ≤ 1 := by
  rw [sum_Fsel_single a φ c]
  by_cases hP : P < Fintype.card W
  ·
    have h0 : ∑ s : Fin 2, (if s.val < a.na then wfp (labU a) prtU S x P (Sum.inr (c, s) : Ue K lab Δ) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro s _
      have : ∀ b : Fin 2, prtU (Sum.inr (c, s) : Ue K lab Δ) b ≠ P := by
        intro b; simp only [prtU, Sum.elim_inr]; omega
      unfold wfp
      simp [this]
    rw [h0, add_zero]
    refine le_trans (le_of_eq ?_) (real_fp_single_le hcr hφ c S x P)
    apply Finset.sum_congr rfl; intro e _
    unfold wfp
    simp [labU, prtU, ep]
  · have h0 : ∑ e : Rc K lab, (if φ e.1.1 e.1.2 = c then wfp (labU a) prtU S x P (Sum.inl e : Ue K lab Δ) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro e _
      have h1 : ∀ w : W, wcode w ≠ P := fun w h => by have := wcode_lt w; omega
      unfold wfp
      simp [labU, prtU, ep, h1]
    rw [h0, zero_add]
    unfold wfp
    simp only [labU, prtU, Sum.elim_inr, AuxD.lbl, Fin.sum_univ_two]
    simp
    split_ifs <;> first | omega | skip
end PerColour
section Global
variable {K : SimpleGraph W} {lab : W → Fin 4} (a : AuxD) {φ : W → W → Fin Δ}
def Fa (a : AuxD) : Finset (Fin 2) := Finset.univ.filter fun s => s.val < a.na
lemma sum_Fsel_univ (w : Ue K lab Δ → ℕ) (wA : Fin 2 → ℕ) (hw : ∀ c s, w (Sum.inr (c, s)) = wA s) :
    ∑ u ∈ Fsel a K lab φ Finset.univ, w u =
      ∑ e : Rc K lab, w (Sum.inl e) + Δ * ∑ s ∈ Fa a, wA s := by
  rw [sum_Fsel a φ]
  simp_rw [sum_Fsel_single a φ]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro e _
    simp
  · simp_rw [hw]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    congr 1
    rw [Fa, Finset.sum_filter]
end Global
section XDat
structure XData (Δ : ℕ) (K : SimpleGraph W) (lab : W → Fin 4) (p' : Fin 4 → ℕ) (φ : W → W → Fin Δ)
    (M : Finset (Fin Δ)) : Prop where
  hcr : ∀ x y, K.Adj x y → lab x ≠ lab y
  hφ : Col K φ
  hMc : M.card ≤ 2
  hgood : ∀ c, c ∉ M → ∀ i, (cnt K φ c (fun v => lab v = i) + p' i) % 2 = 0
  hdeg : ∀ i, {x : W × W | lab x.1 = i ∧ K.Adj x.1 x.2}.ncard % 2 = Δ * p' i % 2
  hcut : CutCond Δ K lab p'
variable {K : SimpleGraph W} {lab : W → Fin 4} {p' : Fin 4 → ℕ} {φ : W → W → Fin Δ} {M : Finset (Fin Δ)}
lemma ncard_darts (hφ : Col K φ) (i : Fin 4) :
    {x : W × W | lab x.1 = i ∧ K.Adj x.1 x.2}.ncard = ∑ c, cnt K φ c (fun v => lab v = i) := by
  classical
  rw [sum_cnt K hφ (fun v => lab v = i)]
  rw [← card_filter_eq_ncard, Finset.card_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a _
  by_cases h : lab a = i
  · simp only [h, if_true]
    rw [deg_eq_ncard, ← card_filter_eq_ncard, Finset.card_filter]
    apply Finset.sum_congr rfl; intro b _
    simp
  · simp [h]
lemma M_parity (X : XData Δ K lab p' φ M) (i : Fin 4) :
    (∑ c ∈ M, cnt K φ c (fun v => lab v = i)) % 2 = (M.card * p' i) % 2 := by
  classical
  have h1 := X.hdeg i
  rw [ncard_darts X.hφ i] at h1
  have h2 : (∑ c ∈ Finset.univ \ M, cnt K φ c (fun v => lab v = i)) +
      (∑ c ∈ M, cnt K φ c (fun v => lab v = i)) = ∑ c, cnt K φ c (fun v => lab v = i) :=
    Finset.sum_sdiff (Finset.subset_univ M)
  have h3 : (∑ c ∈ Finset.univ \ M, cnt K φ c (fun v => lab v = i)) % 2 =
      ((Finset.univ \ M).card * (p' i % 2)) % 2 := by
    rw [Finset.sum_nat_mod]
    have : ∀ c ∈ Finset.univ \ M, cnt K φ c (fun v => lab v = i) % 2 = p' i % 2 := by
      intro c hc
      have := X.hgood c (Finset.mem_sdiff.1 hc).2 i
      omega
    rw [Finset.sum_congr rfl this]
    simp
  have h4 : (Finset.univ \ M).card + M.card = Δ := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ M)]; simp
  rw [Nat.mul_mod Δ] at h1
  rw [Nat.mul_mod M.card]
  rcases Nat.mod_two_eq_zero_or_one (p' i) with hq | hq
  · rw [hq] at h3 h1 ⊢; simp at h3 h1 ⊢; omega
  · rw [hq] at h3 h1 ⊢; simp at h3 h1 ⊢; omega
section Adm
variable (a : AuxD) (hA : AuxOK a p')
include hA in
lemma aux_cut_parity (S : Set (Fin 4)) :
    (∑ s ∈ Fa a, (if (a.AU s ∈ S ↔ a.AV s ∉ S) then 1 else 0)) % 2 =
      (∑ x ∈ (Finset.univ.filter (· ∈ S) : Finset (Fin 4)), p' x) % 2 := by
  classical
  have h := cut_parity (fun (s : Fin 2) (b : Fin 2) => a.lbl s b) (Fa a) S
  have e1 : ∑ s ∈ Fa a, wcut (fun (s : Fin 2) (b : Fin 2) => a.lbl s b) S s =
      ∑ s ∈ Fa a, (if (a.AU s ∈ S ↔ a.AV s ∉ S) then 1 else 0) := by
    apply Finset.sum_congr rfl; intro s _
    simp [wcut, AuxD.lbl]
  have e2 : ∀ x : Fin 4, ∑ s ∈ Fa a, wdeg (fun (s : Fin 2) (b : Fin 2) => a.lbl s b) x s = auxd a x := by
    intro x
    unfold auxd Fa
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro s _
    by_cases hs : s.val < a.na
    · simp [hs, wdeg, AuxD.lbl]; congr
    · simp [hs]
  rw [e1] at h
  rw [h]
  have e3 : ∀ x, auxd a x = if p' x % 2 = 1 then 1 else 0 := hA
  simp_rw [e2, e3]
  rw [Finset.sum_nat_mod, Finset.sum_nat_mod (f := p')]
  congr 1
  apply Finset.sum_congr rfl; intro x _
  by_cases hx : p' x % 2 = 1 <;> simp [hx] <;> omega
lemma aux_fp_le_one (S : Set (Fin 4)) (x : Fin 4) (P : ℕ) :
    ∑ s ∈ Fa a, ((if a.AU s = x ∧ Fintype.card W + 2 * s.val + 0 = P ∧ (a.AU s ∈ S ↔ a.AV s ∉ S) then 1 else 0) +
      (if a.AV s = x ∧ Fintype.card W + 2 * s.val + 1 = P ∧ (a.AU s ∈ S ↔ a.AV s ∉ S) then 1 else 0)) ≤ 1 := by
  classical
  calc _ ≤ ∑ s : Fin 2, ((if Fintype.card W + 2 * s.val + 0 = P then 1 else 0) +
      (if Fintype.card W + 2 * s.val + 1 = P then 1 else 0)) := by
        rw [Fa, Finset.sum_filter]
        apply Finset.sum_le_sum; intro s _
        split_ifs <;> first | omega | (exfalso; tauto) | skip
    _ ≤ 1 := by
        rw [Fin.sum_univ_two]
        simp only [Fin.val_zero, Fin.val_one]
        split_ifs <;> omega
variable {K : SimpleGraph W} {lab : W → Fin 4} {φ : W → W → Fin Δ} {M : Finset (Fin Δ)}
include hA in
lemma global_adm (X : XData Δ K lab p' φ M) (S : Set (Fin 4)) (x : Fin 4) (P : ℕ) :
    2 * ∑ u ∈ Fsel a K lab φ Finset.univ, wfp (labU a) prtU S x P u ≤
      ∑ u ∈ Fsel a K lab φ Finset.univ, wcut (labU a) S u := by
  classical
  set I : Finset (Fin 4) := Finset.univ.filter (· ∈ S) with hI
  have hct := sum_Fsel_univ a (φ := φ) (K := K) (lab := lab) (wcut (labU a) S)
    (fun s => if (a.AU s ∈ S ↔ a.AV s ∉ S) then 1 else 0) (fun c s => rfl)
  have hfp := sum_Fsel_univ a (φ := φ) (K := K) (lab := lab) (wfp (labU a) prtU S x P)
    (fun s => (if a.AU s = x ∧ Fintype.card W + 2 * s.val + 0 = P ∧ (a.AU s ∈ S ↔ a.AV s ∉ S) then 1 else 0) +
      (if a.AV s = x ∧ Fintype.card W + 2 * s.val + 1 = P ∧ (a.AU s ∈ S ↔ a.AV s ∉ S) then 1 else 0))
    (fun c s => rfl)
  rw [hct, hfp]
  have rc : ∑ e : Rc K lab, wcut (labU a) S (Sum.inl e : Ue K lab Δ) =
      {x : W × W | K.Adj x.1 x.2 ∧ lab x.1 ∈ I ∧ lab x.2 ∉ I}.ncard := by
    rw [← real_cut_eq X.hcr S]; rfl
  rw [rc]
  have hpar : (∑ s ∈ Fa a, (if (a.AU s ∈ S ↔ a.AV s ∉ S) then 1 else 0)) % 2 = (∑ i ∈ I, p' i) % 2 :=
    aux_cut_parity a hA S
  have hAfp1 := aux_fp_le_one (W := W) a S x P
  have hAle : ∑ s ∈ Fa a, ((if a.AU s = x ∧ Fintype.card W + 2 * s.val + 0 = P ∧ (a.AU s ∈ S ↔ a.AV s ∉ S) then 1 else 0) +
      (if a.AV s = x ∧ Fintype.card W + 2 * s.val + 1 = P ∧ (a.AU s ∈ S ↔ a.AV s ∉ S) then 1 else 0)) ≤
      ∑ s ∈ Fa a, (if (a.AU s ∈ S ↔ a.AV s ∉ S) then 1 else 0) := by
    apply Finset.sum_le_sum; intro s _
    split_ifs <;> first | omega | (exfalso; tauto) | skip
  obtain ⟨hc1, hc2⟩ := X.hcut I
  generalize hAfp : ∑ s ∈ Fa a, ((if a.AU s = x ∧ Fintype.card W + 2 * s.val + 0 = P ∧ (a.AU s ∈ S ↔ a.AV s ∉ S) then 1 else 0) +
      (if a.AV s = x ∧ Fintype.card W + 2 * s.val + 1 = P ∧ (a.AU s ∈ S ↔ a.AV s ∉ S) then 1 else 0)) = Afp at *
  generalize hAct : ∑ s ∈ Fa a, (if (a.AU s ∈ S ↔ a.AV s ∉ S) then 1 else 0) = Act at *
  generalize hBn : {x : W × W | K.Adj x.1 x.2 ∧ lab x.1 ∈ I ∧ lab x.2 ∉ I}.ncard = Bn at *
  by_cases hv : ∃ v : W, wcode v = P
  · obtain ⟨v, rfl⟩ := hv
    have hA0 : Afp = 0 := by
      rw [← hAfp]
      apply Finset.sum_eq_zero; intro s _
      have h1 := wcode_lt v
      split_ifs <;> first | omega | (exfalso; simp_all) | skip
    have hRfp : ∑ e : Rc K lab,
        ((if lab e.1.1 = x ∧ wcode e.1.1 = wcode v ∧ (lab e.1.1 ∈ S ↔ lab e.1.2 ∉ S) then 1 else 0) +
         (if lab e.1.2 = x ∧ wcode e.1.2 = wcode v ∧ (lab e.1.1 ∈ S ↔ lab e.1.2 ∉ S) then 1 else 0)) ≤
        {w | K.Adj v w ∧ (lab v ∈ I ↔ lab w ∉ I)}.ncard := real_fp_le (K := K) (lab := lab) X.hcr S x v
    have hd : {w | K.Adj v w ∧ (lab v ∈ I ↔ lab w ∉ I)}.ncard ≤ Δ :=
      (Set.ncard_le_ncard (fun w hw => hw.1) (Set.toFinite _)).trans (nbr_le X.hφ v)
    have rf : ∑ e : Rc K lab, wfp (labU a) prtU S x (wcode v) (Sum.inl e : Ue K lab Δ) =
        ∑ e : Rc K lab, ((if lab e.1.1 = x ∧ wcode e.1.1 = wcode v ∧ (lab e.1.1 ∈ S ↔ lab e.1.2 ∉ S) then 1 else 0) +
          (if lab e.1.2 = x ∧ wcode e.1.2 = wcode v ∧ (lab e.1.1 ∈ S ↔ lab e.1.2 ∉ S) then 1 else 0)) := rfl
    rw [rf, hA0]
    simp only [mul_zero, add_zero]
    by_cases hodd : (∑ i ∈ I, p' i) % 2 = 1
    · have h1 := hc1 hodd
      have : Act % 2 = 1 := by omega
      have hAct1 : 1 ≤ Act := by omega
      have : Δ * 1 ≤ Δ * Act := Nat.mul_le_mul_left Δ hAct1
      omega
    · have h2 := hc2 (by omega) v
      beta_reduce at h2
      omega
  · have hR0 : ∑ e : Rc K lab, wfp (labU a) prtU S x P (Sum.inl e : Ue K lab Δ) = 0 := by
      apply Finset.sum_eq_zero; intro e _
      have h1 : ∀ w : W, wcode w ≠ P := fun w h => hv ⟨w, h⟩
      show (if lab e.1.1 = x ∧ wcode e.1.1 = P ∧ (lab e.1.1 ∈ S ↔ lab e.1.2 ∉ S) then 1 else 0) +
        (if lab e.1.2 = x ∧ wcode e.1.2 = P ∧ (lab e.1.1 ∈ S ↔ lab e.1.2 ∉ S) then 1 else 0) = 0
      simp [h1]
    rw [hR0]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hAfp1 with h0 | h1
    · rw [h0]; simp
    · rw [h1] at hAle ⊢
      by_cases h2 : 2 ≤ Act
      · have : Δ * 2 ≤ Δ * Act := Nat.mul_le_mul_left Δ h2
        omega
      · have hAct1 : Act = 1 := by omega
        subst hAct1
        have : (∑ i ∈ I, p' i) % 2 = 1 := by omega
        have h3 := hc1 this
        omega
end Adm
end XDat
end StepXB
section StepXC
lemma fail_numbers (cM fM : ℕ) (hev : cM % 2 = 0) (hf2 : fM ≤ 2) (hfc : fM ≤ cM) (hfail : cM < 2 * fM) :
    cM = 2 ∧ fM = 2 := by omega
lemma repair_num {ι : Type*} [DecidableEq ι] (M T : Finset ι) (hMT : M ⊆ T) (ct fp : ι → ℕ)
    (hb : ∀ c ∈ T, c ∉ M → ct c % 2 = 0 ∧ fp c ≤ 1 ∧ fp c ≤ ct c)
    (hM : (∑ c ∈ M, ct c) % 2 = 0) (hMf : ∀ c ∈ M, fp c ≤ 1 ∧ fp c ≤ ct c) (hMc : M.card ≤ 2)
    (hrep : ¬ (2 * ∑ c ∈ M, fp c ≤ ∑ c ∈ M, ct c) → ∃ c ∈ T, c ∉ M ∧ 2 * fp c < ct c) :
    2 * ∑ c ∈ T, fp c ≤ ∑ c ∈ T, ct c := by
  have hsplit : ∀ f : ι → ℕ, ∑ c ∈ T, f c = ∑ c ∈ T \ M, f c + ∑ c ∈ M, f c :=
    fun f => (Finset.sum_sdiff hMT).symm
  have hfM : ∑ c ∈ M, fp c ≤ 2 := by
    calc ∑ c ∈ M, fp c ≤ ∑ c ∈ M, 1 := Finset.sum_le_sum fun c hc => (hMf c hc).1
      _ = M.card := by simp
      _ ≤ 2 := hMc
  have hfcM : ∑ c ∈ M, fp c ≤ ∑ c ∈ M, ct c := Finset.sum_le_sum fun c hc => (hMf c hc).2
  have hpos : ∀ c ∈ T \ M, 2 * fp c ≤ ct c := by
    intro c hc
    obtain ⟨h1, h2, h3⟩ := hb c (Finset.mem_sdiff.1 hc).1 (Finset.mem_sdiff.1 hc).2
    omega
  rw [hsplit fp, hsplit ct]
  by_cases hok : 2 * ∑ c ∈ M, fp c ≤ ∑ c ∈ M, ct c
  · have : 2 * ∑ c ∈ T \ M, fp c ≤ ∑ c ∈ T \ M, ct c := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hpos
    omega
  · obtain ⟨c0, hc0T, hc0M, hc0⟩ := hrep hok
    obtain ⟨hcM, hfM2⟩ := fail_numbers _ _ hM hfM hfcM (by omega)
    have hc0' : c0 ∈ T \ M := Finset.mem_sdiff.2 ⟨hc0T, hc0M⟩
    have h2 : 2 * fp c0 + 2 ≤ ct c0 := by
      obtain ⟨h1, _, _⟩ := hb c0 hc0T hc0M
      omega
    have : 2 * ∑ c ∈ T \ M, fp c + 2 ≤ ∑ c ∈ T \ M, ct c := by
      rw [← Finset.add_sum_erase _ _ hc0', ← Finset.add_sum_erase _ ct hc0']
      have e : 2 * ∑ c ∈ (T \ M).erase c0, fp c = ∑ c ∈ (T \ M).erase c0, 2 * fp c := Finset.mul_sum _ _ _
      have : ∑ c ∈ (T \ M).erase c0, 2 * fp c ≤ ∑ c ∈ (T \ M).erase c0, ct c :=
        Finset.sum_le_sum fun c hc => hpos c (Finset.mem_of_mem_erase hc)
      omega
    omega
lemma exists_pos {ι : Type*} [Fintype ι] (M : Finset ι) (ct fp : ι → ℕ)
    (hglob : 2 * ∑ c, fp c ≤ ∑ c, ct c) (hfail : ¬ (2 * ∑ c ∈ M, fp c ≤ ∑ c ∈ M, ct c)) :
    ∃ c, c ∉ M ∧ 2 * fp c < ct c := by
  classical
  by_contra hno
  push Not at hno
  have h1 : ∑ c ∈ Finset.univ \ M, ct c ≤ 2 * ∑ c ∈ Finset.univ \ M, fp c := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun c hc => hno c (Finset.mem_sdiff.1 hc).2
  have h2 := Finset.sum_sdiff (f := ct) (Finset.subset_univ M)
  have h3 := Finset.sum_sdiff (f := fp) (Finset.subset_univ M)
  omega
end StepXC
section StepXD
variable {W : Type} [Fintype W] {Δ : ℕ} {K : SimpleGraph W} {lab : W → Fin 4} {p' : Fin 4 → ℕ}
  {φ : W → W → Fin Δ} {M : Finset (Fin Δ)} (a : AuxD)
lemma auxd_parity (hA : AuxOK a p') (x : Fin 4) : (auxd a x + p' x) % 2 = 0 := by
  have := hA x
  by_cases h : p' x % 2 = 1 <;> simp [h] at this <;> omega
lemma dg_even_unmarked (hA : AuxOK a p') (X : XData Δ K lab p' φ M) (c : Fin Δ) (hc : c ∉ M) (x : Fin 4) :
    (∑ u ∈ Fsel a K lab φ {c}, wdeg (labU a) x u) % 2 = 0 := by
  rw [dg_single a X.hcr X.hφ]
  have h1 := X.hgood c hc x
  have h2 := auxd_parity a hA x
  omega
lemma dg_even_M (hA : AuxOK a p') (X : XData Δ K lab p' φ M) (x : Fin 4) :
    (∑ c ∈ M, ∑ u ∈ Fsel a K lab φ {c}, wdeg (labU a) x u) % 2 = 0 := by
  have h1 : ∑ c ∈ M, ∑ u ∈ Fsel a K lab φ {c}, wdeg (labU a) x u =
      ∑ c ∈ M, cnt K φ c (fun v => lab v = x) + M.card * auxd a x := by
    rw [Finset.sum_congr rfl (fun c _ => dg_single a X.hcr X.hφ c x), Finset.sum_add_distrib]
    simp
  have h2 := M_parity X x
  have h3 := auxd_parity a hA x
  have h4 : (M.card * (auxd a x + p' x)) % 2 = 0 := by rw [Nat.mul_mod, h3]; simp
  have h5 : M.card * (auxd a x + p' x) = M.card * auxd a x + M.card * p' x := mul_add _ _ _
  rw [h1]
  omega
lemma eul_T (hA : AuxOK a p') (X : XData Δ K lab p' φ M) (T : Finset (Fin Δ)) (hMT : M ⊆ T) (x : Fin 4) :
    (∑ u ∈ Fsel a K lab φ T, wdeg (labU a) x u) % 2 = 0 := by
  rw [sum_Fsel a φ T, ← Finset.sum_sdiff hMT]
  have h1 : (∑ c ∈ T \ M, ∑ u ∈ Fsel a K lab φ {c}, wdeg (labU a) x u) % 2 = 0 := by
    rw [Finset.sum_nat_mod]
    rw [Finset.sum_eq_zero]
    · simp
    · intro c hc
      exact dg_even_unmarked a hA X c (Finset.mem_sdiff.1 hc).2 x
  have h2 := dg_even_M a hA X x
  omega
lemma cut_even_of_eul (F : Finset (Ue K lab Δ)) (hF : ∀ x, (∑ u ∈ F, wdeg (labU a) x u) % 2 = 0)
    (S : Set (Fin 4)) : (∑ u ∈ F, wcut (labU a) S u) % 2 = 0 := by
  rw [cut_parity]
  rw [Finset.sum_nat_mod, Finset.sum_eq_zero]
  · simp
  · intro x _; exact hF x
end StepXD
section StepXE
variable {W : Type} [Fintype W] {Δ : ℕ}
def CutM (a : AuxD) (K : SimpleGraph W) (lab : W → Fin 4) (φ : W → W → Fin Δ) (M : Finset (Fin Δ))
    (S : Set (Fin 4)) : Finset (Ue K lab Δ) :=
  (Fsel a K lab φ M).filter fun u => (labU a u 0 ∈ S ↔ labU a u 1 ∉ S)
def trip (a : AuxD) (K : SimpleGraph W) (lab : W → Fin 4) (φ : W → W → Fin Δ) (M : Finset (Fin Δ))
    (S : Set (Fin 4)) (b : Fin 2) : Fin 4 × ℕ :=
  if h : (CutM a K lab φ M S).Nonempty then (labU a h.choose b, prtU h.choose b) else (0, 0)
lemma fail_trip (a : AuxD) (K : SimpleGraph W) (lab : W → Fin 4) (φ : W → W → Fin Δ) (M : Finset (Fin Δ))
    (hne : ∀ e : Rc K lab, lab e.1.1 ≠ lab e.1.2) (S : Set (Fin 4)) (x : Fin 4) (P : ℕ)
    (hc : ∑ u ∈ Fsel a K lab φ M, wcut (labU a) S u = 2)
    (hf : ∑ u ∈ Fsel a K lab φ M, wfp (labU a) prtU S x P u = 2) :
    ∃ b, trip a K lab φ M S b = (x, P) := by
  classical
  have hcard : (CutM a K lab φ M S).card = 2 := by
    unfold CutM; rw [Finset.card_filter]; exact hc
  have hnon : (CutM a K lab φ M S).Nonempty := Finset.card_pos.1 (by omega)
  set E1 := hnon.choose with hE1def
  have hE1 : E1 ∈ CutM a K lab φ M S := hnon.choose_spec
  have hsub : CutM a K lab φ M S ⊆ Fsel a K lab φ M := Finset.filter_subset _ _
  have hsum : ∑ u ∈ CutM a K lab φ M S, wfp (labU a) prtU S x P u =
      ∑ u ∈ Fsel a K lab φ M, wfp (labU a) prtU S x P u := by
    apply Finset.sum_subset hsub
    intro u hu hnot
    have h1 := wfp_le a hne S x P u
    have h2 : wcut (labU a) S u = 0 := by
      unfold wcut
      have : ¬ (labU a u 0 ∈ S ↔ labU a u 1 ∉ S) := fun h => hnot (Finset.mem_filter.2 ⟨hu, h⟩)
      simp [this]
    omega
  have hpos : 1 ≤ wfp (labU a) prtU S x P E1 := by
    by_contra h0
    have h0' : wfp (labU a) prtU S x P E1 = 0 := by omega
    rw [← Finset.add_sum_erase _ _ hE1, h0'] at hsum
    have : ∑ u ∈ (CutM a K lab φ M S).erase E1, wfp (labU a) prtU S x P u ≤
        ∑ u ∈ (CutM a K lab φ M S).erase E1, 1 :=
      Finset.sum_le_sum fun u _ => wfp_le_one a hne S x P u
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hE1, hcard] at this
    omega
  have hcr : (labU a E1 0 ∈ S ↔ labU a E1 1 ∉ S) := (Finset.mem_filter.1 hE1).2
  unfold wfp at hpos
  by_cases h0 : labU a E1 0 = x ∧ prtU E1 0 = P ∧ (labU a E1 0 ∈ S ↔ labU a E1 1 ∉ S)
  · refine ⟨0, ?_⟩
    unfold trip
    rw [dif_pos hnon]
    simp only [← hE1def]
    rw [h0.1, h0.2.1]
  · by_cases h1 : labU a E1 1 = x ∧ prtU E1 1 = P ∧ (labU a E1 0 ∈ S ↔ labU a E1 1 ∉ S)
    · refine ⟨1, ?_⟩
      unfold trip
      rw [dif_pos hnon]
      simp only [← hE1def]
      rw [h1.1, h1.2.1]
    · exfalso
      simp only [h0, h1, if_false] at hpos
      omega
def repairC (a : AuxD) (K : SimpleGraph W) (lab : W → Fin 4) (φ : W → W → Fin Δ) (M : Finset (Fin Δ)) :
    Finset (Fin Δ) :=
  (Finset.univ : Finset (Set (Fin 4) × Fin 2)).biUnion fun k =>
    if hk : ∃ c : Fin Δ, c ∉ M ∧
        2 * (∑ u ∈ Fsel a K lab φ {c}, wfp (labU a) prtU k.1 (trip a K lab φ M k.1 k.2).1
          (trip a K lab φ M k.1 k.2).2 u) < ∑ u ∈ Fsel a K lab φ {c}, wcut (labU a) k.1 u
    then {hk.choose} else ∅
lemma repairC_card (a : AuxD) (K : SimpleGraph W) (lab : W → Fin 4) (φ : W → W → Fin Δ) (M : Finset (Fin Δ)) :
    (repairC a K lab φ M).card ≤ 32 := by
  classical
  unfold repairC
  refine (Finset.card_biUnion_le).trans ?_
  calc _ ≤ ∑ k : Set (Fin 4) × Fin 2, 1 := by
        apply Finset.sum_le_sum; intro k _
        split_ifs <;> simp
    _ = 32 := by simp [Fintype.card_prod, Fintype.card_set]
variable {K : SimpleGraph W} {lab : W → Fin 4} {p' : Fin 4 → ℕ}
  {φ : W → W → Fin Δ} {M : Finset (Fin Δ)} (a : AuxD)
lemma adm_T (hA : AuxOK a p') (X : XData Δ K lab p' φ M) (S : Set (Fin 4)) (x : Fin 4) (P : ℕ) :
    2 * ∑ u ∈ Fsel a K lab φ (M ∪ repairC a K lab φ M), wfp (labU a) prtU S x P u ≤
      ∑ u ∈ Fsel a K lab φ (M ∪ repairC a K lab φ M), wcut (labU a) S u := by
  classical
  have hne : ∀ e : Rc K lab, lab e.1.1 ≠ lab e.1.2 := fun e => ne_of_lt e.2.2
  rw [sum_Fsel a φ, sum_Fsel a φ]
  apply repair_num M (M ∪ repairC a K lab φ M) Finset.subset_union_left
    (fun c => ∑ u ∈ Fsel a K lab φ {c}, wcut (labU a) S u)
    (fun c => ∑ u ∈ Fsel a K lab φ {c}, wfp (labU a) prtU S x P u)
  · intro c _ hc
    refine ⟨?_, fp_single_le a X.hcr X.hφ c S x P, ?_⟩
    · exact cut_even_of_eul a _ (fun y => dg_even_unmarked a hA X c hc y) S
    · exact Finset.sum_le_sum fun u _ => wfp_le a hne S x P u
  · rw [← sum_Fsel a φ M]
    exact cut_even_of_eul a _ (fun y => by rw [sum_Fsel a φ M]; exact dg_even_M a hA X y) S
  · intro c _
    exact ⟨fp_single_le a X.hcr X.hφ c S x P, Finset.sum_le_sum fun u _ => wfp_le a hne S x P u⟩
  · exact X.hMc
  · intro hfail
    have hglob := global_adm a hA X S x P
    rw [sum_Fsel a φ Finset.univ, sum_Fsel a φ Finset.univ] at hglob
    obtain ⟨c, hcM, hc⟩ := exists_pos M _ _ hglob hfail
    have hev : (∑ c ∈ M, ∑ u ∈ Fsel a K lab φ {c}, wcut (labU a) S u) % 2 = 0 := by
      rw [← sum_Fsel a φ M]
      exact cut_even_of_eul a _ (fun y => by rw [sum_Fsel a φ M]; exact dg_even_M a hA X y) S
    have hf2 : ∑ c ∈ M, ∑ u ∈ Fsel a K lab φ {c}, wfp (labU a) prtU S x P u ≤ 2 := by
      calc _ ≤ ∑ c ∈ M, 1 := Finset.sum_le_sum fun c _ => fp_single_le a X.hcr X.hφ c S x P
        _ = M.card := by simp
        _ ≤ 2 := X.hMc
    have hfc : ∑ c ∈ M, ∑ u ∈ Fsel a K lab φ {c}, wfp (labU a) prtU S x P u ≤
        ∑ c ∈ M, ∑ u ∈ Fsel a K lab φ {c}, wcut (labU a) S u :=
      Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun u _ => wfp_le a hne S x P u
    obtain ⟨h1, h2⟩ := fail_numbers _ _ hev hf2 hfc (by omega)
    rw [← sum_Fsel a φ M] at h1 h2
    obtain ⟨b, hb⟩ := fail_trip a K lab φ M hne S x P h1 h2
    have hk : ∃ c : Fin Δ, c ∉ M ∧
        2 * (∑ u ∈ Fsel a K lab φ {c}, wfp (labU a) prtU S (trip a K lab φ M S b).1
          (trip a K lab φ M S b).2 u) < ∑ u ∈ Fsel a K lab φ {c}, wcut (labU a) S u := by
      rw [hb]; exact ⟨c, hcM, hc⟩
    refine ⟨hk.choose, ?_, hk.choose_spec.1, ?_⟩
    · apply Finset.mem_union_right
      unfold repairC
      rw [Finset.mem_biUnion]
      refine ⟨(S, b), Finset.mem_univ _, ?_⟩
      simp only
      rw [dif_pos hk]
      simp
    · simpa only [hb] using hk.choose_spec.2
end StepXE
section StepXF
variable {W : Type} [Fintype W] {Δ : ℕ} {K : SimpleGraph W} {lab : W → Fin 4} {p' : Fin 4 → ℕ}
  {φ : W → W → Fin Δ} {M : Finset (Fin Δ)} (a : AuxD)
def Tset (a : AuxD) (K : SimpleGraph W) (lab : W → Fin 4) (φ : W → W → Fin Δ) (M : Finset (Fin Δ)) :
    Finset (Fin Δ) := M ∪ repairC a K lab φ M
lemma Tset_card (hM : M.card ≤ 2) : (Tset a K lab φ M).card ≤ 34 :=
  (Finset.card_union_le _ _).trans (by have := repairC_card a K lab φ M; omega)
lemma M_sub_Tset : M ⊆ Tset a K lab φ M := Finset.subset_union_left
lemma exists_classes (hC5 : C5H) (hA : AuxOK a p') (X : XData Δ K lab p' φ M) :
    ∃ col : Ue K lab Δ → ℕ,
      (∀ j x, (∑ u ∈ (Fsel a K lab φ (Tset a K lab φ M)).filter (fun u => col u = j), wdeg (labU a) x u) = 0 ∨
        (∑ u ∈ (Fsel a K lab φ (Tset a K lab φ M)).filter (fun u => col u = j), wdeg (labU a) x u) = 2) ∧
      ∀ u ∈ Fsel a K lab φ (Tset a K lab φ M), ∀ u' ∈ Fsel a K lab φ (Tset a K lab φ M), ∀ b b' : Fin 2,
        (u, b) ≠ (u', b') → col u = col u' → labU a u b = labU a u' b' → prtU u b ≠ prtU u' b' := by
  classical
  have hne : ∀ e : Rc K lab, lab e.1.1 ≠ lab e.1.2 := fun e => ne_of_lt e.2.2
  apply c5_inst hC5 (labU a) prtU (Fsel a K lab φ (Tset a K lab φ M))
  · intro u _; exact wdeg_ne a hne u
  · intro x
    have := eul_T a hA X (Tset a K lab φ M) (M_sub_Tset a) x
    rw [Nat.even_iff]
    exact this
  · intro S x P
    exact adm_T a hA X S x P
end StepXF
section StepXG
variable {W : Type} [Fintype W] {Δ : ℕ}
lemma addG_addG (J : SimpleGraph W) (G1 G2 : Finset (W × W)) :
    addG (addG J G1) G2 = addG J (G1 ∪ G2) := by
  ext x y
  simp only [addG, Finset.mem_union]
  constructor
  · rintro ⟨hxy, (⟨_, h | h | h⟩ | h | h)⟩
    · exact ⟨hxy, Or.inl h⟩
    · exact ⟨hxy, Or.inr (Or.inl (Or.inl h))⟩
    · exact ⟨hxy, Or.inr (Or.inr (Or.inl h))⟩
    · exact ⟨hxy, Or.inr (Or.inl (Or.inr h))⟩
    · exact ⟨hxy, Or.inr (Or.inr (Or.inr h))⟩
  · rintro ⟨hxy, (h | (h | h) | (h | h))⟩
    · exact ⟨hxy, Or.inl ⟨hxy, Or.inl h⟩⟩
    · exact ⟨hxy, Or.inl ⟨hxy, Or.inr (Or.inl h)⟩⟩
    · exact ⟨hxy, Or.inr (Or.inl h)⟩
    · exact ⟨hxy, Or.inl ⟨hxy, Or.inr (Or.inr h)⟩⟩
    · exact ⟨hxy, Or.inr (Or.inr h)⟩
lemma addG_empty (J : SimpleGraph W) : addG J ∅ = J := by
  ext x y
  simp only [addG, Finset.notMem_empty, or_false]
  exact ⟨fun h => h.2, fun h => ⟨h.ne, h⟩⟩
lemma place_forced {ι : Type*} [DecidableEq ι] {J : SimpleGraph W} {f : W → W → Fin Δ} (hf : Col J f)
    (𝒢 : Finset ι) (Gs : ι → Finset (W × W)) (cs : ι → Fin Δ)
    (hM : ∀ g ∈ 𝒢, MatchG (Gs g))
    (hnew : ∀ g ∈ 𝒢, ∀ e ∈ Gs g, ¬ J.Adj e.1 e.2)
    (hdisj : ∀ g ∈ 𝒢, ∀ g' ∈ 𝒢, g ≠ g' → ∀ e ∈ Gs g, ∀ e' ∈ Gs g', e ≠ e' ∧ e ≠ e'.swap)
    (hcol : ∀ g ∈ 𝒢, ∀ g' ∈ 𝒢, g ≠ g' → cs g = cs g' → ∀ v, v ∈ VG (Gs g) → v ∈ VG (Gs g') → False)
    (hfree : ∀ g ∈ 𝒢, ∀ v ∈ VG (Gs g), ¬ Cov J f (cs g) v) :
    ∃ f' : W → W → Fin Δ, Col (addG J (𝒢.biUnion Gs)) f' ∧ (∀ x y, J.Adj x y → f' x y = f x y) ∧
      (∀ g ∈ 𝒢, ∀ e ∈ Gs g, f' e.1 e.2 = cs g) ∧
      ∀ c v, Cov (addG J (𝒢.biUnion Gs)) f' c v ↔ Cov J f c v ∨ ∃ g ∈ 𝒢, cs g = c ∧ v ∈ VG (Gs g) := by
  classical
  induction 𝒢 using Finset.induction_on with
  | empty =>
    refine ⟨f, ?_, fun _ _ _ => rfl, by simp, ?_⟩
    · simpa [addG_empty] using hf
    · intro c v; simp [addG_empty]
  | insert a s ha ih =>
    have hsub : ∀ g ∈ s, g ∈ insert a s := fun g hg => Finset.mem_insert_of_mem hg
    obtain ⟨f1, hf1, hf1J, hf1G, hf1C⟩ := ih (fun g hg => hM g (hsub g hg)) (fun g hg => hnew g (hsub g hg))
      (fun g hg g' hg' => hdisj g (hsub g hg) g' (hsub g' hg'))
      (fun g hg g' hg' => hcol g (hsub g hg) g' (hsub g' hg')) (fun g hg => hfree g (hsub g hg))
    have haI : a ∈ insert a s := Finset.mem_insert_self a s
    have hnew1 : ∀ e ∈ Gs a, ¬ (addG J (s.biUnion Gs)).Adj e.1 e.2 := by
      intro e he hadj
      rcases hadj.2 with h | h | h
      · exact hnew a haI e he h
      · obtain ⟨b, hb, hb'⟩ := Finset.mem_biUnion.1 h
        have hba : a ≠ b := fun hab => ha (hab ▸ hb)
        exact (hdisj a haI b (hsub b hb) hba e he _ hb').1 rfl
      · obtain ⟨b, hb, hb'⟩ := Finset.mem_biUnion.1 h
        have hba : a ≠ b := fun hab => ha (hab ▸ hb)
        exact (hdisj a haI b (hsub b hb) hba e he _ hb').2 rfl
    have hfree1 : ∀ v ∈ VG (Gs a), ¬ Cov (addG J (s.biUnion Gs)) f1 (cs a) v := by
      intro v hv hcov
      rcases (hf1C _ _).1 hcov with h | ⟨b, hb, hbc, hbv⟩
      · exact hfree a haI v hv h
      · have hba : a ≠ b := fun hab => ha (hab ▸ hb)
        exact hcol a haI b (hsub b hb) hba hbc.symm v hv hbv
    obtain ⟨g, hg, hgJ, hgG, hgC⟩ := insert_group hf1 (Gs a) (hM a haI) hnew1 (cs a) hfree1
    have heq : addG (addG J (s.biUnion Gs)) (Gs a) = addG J ((insert a s).biUnion Gs) := by
      rw [addG_addG, Finset.biUnion_insert, Finset.union_comm]
    rw [heq] at hg hgC
    refine ⟨g, hg, ?_, ?_, ?_⟩
    · intro x y hxy
      have : (addG J (s.biUnion Gs)).Adj x y := ⟨hxy.ne, Or.inl hxy⟩
      rw [hgJ x y this, hf1J x y hxy]
    · intro b hb e he
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact hgG e he
      · have hne : b ≠ a := fun hba => ha (hba ▸ hb)
        have : (addG J (s.biUnion Gs)).Adj e.1 e.2 := by
          refine ⟨(hM b (hsub b hb)).1 e he, Or.inr (Or.inl (Finset.mem_biUnion.2 ⟨b, hb, he⟩))⟩
        rw [hgJ _ _ this]; exact hf1G b hb e he
    · intro c v
      rw [hgC]
      rw [hf1C]
      constructor
      · rintro ((h | ⟨b, hb, hbc, hbv⟩) | ⟨hc, hv⟩)
        · exact Or.inl h
        · exact Or.inr ⟨b, hsub b hb, hbc, hbv⟩
        · exact Or.inr ⟨a, haI, hc.symm, hv⟩
      · rintro (h | ⟨b, hb, hbc, hbv⟩)
        · exact Or.inl (Or.inl h)
        · rcases Finset.mem_insert.1 hb with rfl | hb
          · exact Or.inr ⟨hbc.symm, hbv⟩
          · exact Or.inl (Or.inr ⟨b, hb, hbc, hbv⟩)
lemma cnt_place {ι : Type*} [DecidableEq ι] {J J' : SimpleGraph W} {f f' : W → W → Fin Δ}
    (𝒢 : Finset ι) (Gs : ι → Finset (W × W)) (cs : ι → Fin Δ)
    (hC : ∀ c v, Cov J' f' c v ↔ Cov J f c v ∨ ∃ g ∈ 𝒢, cs g = c ∧ v ∈ VG (Gs g))
    (hcol : ∀ g ∈ 𝒢, ∀ g' ∈ 𝒢, g ≠ g' → cs g = cs g' → ∀ v, v ∈ VG (Gs g) → v ∈ VG (Gs g') → False)
    (hfree : ∀ g ∈ 𝒢, ∀ v ∈ VG (Gs g), ¬ Cov J f (cs g) v) (c : Fin Δ) (q : W → Prop) :
    cnt J' f' c q = cnt J f c q + ∑ g ∈ 𝒢.filter (fun g => cs g = c), ((VG (Gs g)).filter q).card := by
  classical
  rw [cnt_eq_sum J' f' c q, cnt_eq_sum J f c q]
  have h1 : ∀ v, (if q v ∧ Cov J' f' c v then 1 else 0) =
      (if q v ∧ Cov J f c v then 1 else 0) +
        (if q v ∧ ∃ g ∈ 𝒢.filter (fun g => cs g = c), v ∈ VG (Gs g) then 1 else 0) := by
    intro v
    by_cases hq : q v
    · by_cases h1 : Cov J f c v
      · have h3 : ¬ ∃ g ∈ 𝒢.filter (fun g => cs g = c), v ∈ VG (Gs g) := by
          rintro ⟨g, hg, hv⟩
          rw [Finset.mem_filter] at hg
          exact hfree g hg.1 v hv (hg.2 ▸ h1)
        rw [if_pos ⟨hq, (hC c v).2 (Or.inl h1)⟩, if_pos ⟨hq, h1⟩, if_neg (fun h => h3 h.2)]
      · by_cases h2 : ∃ g ∈ 𝒢.filter (fun g => cs g = c), v ∈ VG (Gs g)
        · have h3 : Cov J' f' c v := (hC c v).2 (Or.inr (by
            obtain ⟨g, hg, hv⟩ := h2
            rw [Finset.mem_filter] at hg
            exact ⟨g, hg.1, hg.2, hv⟩))
          rw [if_pos ⟨hq, h3⟩, if_neg (fun h => h1 h.2), if_pos ⟨hq, h2⟩]
        · have h3 : ¬ Cov J' f' c v := by
            intro h
            rcases (hC c v).1 h with h | ⟨g, hg, hgc, hv⟩
            · exact h1 h
            · exact h2 ⟨g, Finset.mem_filter.2 ⟨hg, hgc⟩, hv⟩
          rw [if_neg (fun h => h3 h.2), if_neg (fun h => h1 h.2), if_neg (fun h => h2 h.2)]
    · rw [if_neg (fun h => hq h.1), if_neg (fun h => hq h.1), if_neg (fun h => hq h.1)]
  rw [Finset.sum_congr rfl (fun v _ => h1 v), Finset.sum_add_distrib]
  congr 1
  rw [← Finset.card_filter, Finset.card_filter]
  have : (Finset.univ.filter fun v => q v ∧ ∃ g ∈ 𝒢.filter (fun g => cs g = c), v ∈ VG (Gs g)) =
      (𝒢.filter (fun g => cs g = c)).biUnion (fun g => (VG (Gs g)).filter q) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨hq, g, hg, hv⟩; exact ⟨g, hg, hv, hq⟩
    · rintro ⟨g, hg, hv, hq⟩; exact ⟨hq, g, hg, hv⟩
  rw [← Finset.card_filter, this, Finset.card_biUnion]
  intro g hg g' hg' hgg'
  rw [Finset.mem_coe, Finset.mem_filter] at hg hg'
  rw [Function.onFun, Finset.disjoint_left]
  intro v hv hv'
  exact hcol g hg.1 g' hg'.1 hgg' (hg.2.trans hg'.2.symm) v (Finset.mem_filter.1 hv).1 (Finset.mem_filter.1 hv').1
end StepXG
section StepXH
variable {W : Type} [Fintype W] {Δ : ℕ} {K : SimpleGraph W} {lab : W → Fin 4} {p' : Fin 4 → ℕ}
  {φ : W → W → Fin Δ} {M : Finset (Fin Δ)} (a : AuxD)
def RE (K : SimpleGraph W) (lab : W → Fin 4) (φ : W → W → Fin Δ) (T : Finset (Fin Δ))
    (col : Ue K lab Δ → ℕ) (j : ℕ) : Finset (Rc K lab) :=
  Finset.univ.filter fun e => φ e.1.1 e.1.2 ∈ T ∧ col (Sum.inl e) = j
lemma class_sum (T : Finset (Fin Δ)) (col : Ue K lab Δ → ℕ) (j : ℕ) (w : Ue K lab Δ → ℕ) :
    ∑ u ∈ (Fsel a K lab φ T).filter (fun u => col u = j), w u =
      ∑ e ∈ RE K lab φ T col j, w (Sum.inl e) +
      ∑ c ∈ T, ∑ s ∈ Fa a, (if col (Sum.inr (c, s)) = j then w (Sum.inr (c, s)) else 0) := by
  classical
  rw [Finset.sum_filter, sum_Fsel a φ T]
  simp_rw [sum_Fsel_single a φ]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm, RE, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro e _
    rw [Finset.sum_ite_eq]
    by_cases h1 : φ e.1.1 e.1.2 ∈ T <;> by_cases h2 : col (Sum.inl e) = j <;> simp [h1, h2]
  · apply Finset.sum_congr rfl; intro c _
    rw [Fa, Finset.sum_filter]
structure ClassOK (a : AuxD) (K : SimpleGraph W) (lab : W → Fin 4) (φ : W → W → Fin Δ)
    (T : Finset (Fin Δ)) (col : Ue K lab Δ → ℕ) : Prop where
  deg : ∀ j x, (∑ u ∈ (Fsel a K lab φ T).filter (fun u => col u = j), wdeg (labU a) x u) = 0 ∨
    (∑ u ∈ (Fsel a K lab φ T).filter (fun u => col u = j), wdeg (labU a) x u) = 2
  part : ∀ u ∈ Fsel a K lab φ T, ∀ u' ∈ Fsel a K lab φ T, ∀ b b' : Fin 2,
    (u, b) ≠ (u', b') → col u = col u' → labU a u b = labU a u' b' → prtU u b ≠ prtU u' b'
lemma mem_Fsel_inl {T : Finset (Fin Δ)} (e : Rc K lab) : (Sum.inl e : Ue K lab Δ) ∈ Fsel a K lab φ T ↔ φ e.1.1 e.1.2 ∈ T := by
  unfold Fsel
  rw [Finset.mem_filter]
  simp [colU, actU]
lemma mem_Fsel_inr {T : Finset (Fin Δ)} (c : Fin Δ) (s : Fin 2) :
    (Sum.inr (c, s) : Ue K lab Δ) ∈ Fsel a K lab φ T ↔ c ∈ T ∧ s.val < a.na := by
  unfold Fsel
  rw [Finset.mem_filter]
  simp [colU, actU]
variable {T : Finset (Fin Δ)} {col : Ue K lab Δ → ℕ}
lemma ClassOK.match_ (h : ClassOK a K lab φ T col) {j : ℕ} {e e' : Rc K lab} (he : e ∈ RE K lab φ T col j)
    (he' : e' ∈ RE K lab φ T col j) (hne : e ≠ e') (b b' : Fin 2) : ep e b ≠ ep e' b' := by
  intro hv
  simp only [RE, Finset.mem_filter, Finset.mem_univ, true_and] at he he'
  have := h.part (Sum.inl e) ((mem_Fsel_inl a e).2 he.1) (Sum.inl e') ((mem_Fsel_inl a e').2 he'.1) b b'
    (by intro hh; apply hne; simpa using congrArg (fun p => p.1) hh) (by rw [he.2, he'.2])
    (by simp only [labU, Sum.elim_inl]; rw [hv])
  apply this
  simp only [prtU, Sum.elim_inl]; rw [hv]
lemma ClassOK.inj_ (h : ClassOK a K lab φ T col) {s : Fin 2} (hs : s.val < a.na) {c c' : Fin Δ}
    (hc : c ∈ T) (hc' : c' ∈ T) (hcol : col (Sum.inr (c, s)) = col (Sum.inr (c', s))) : c = c' := by
  by_contra hne
  have := h.part (Sum.inr (c, s)) ((mem_Fsel_inr a c s).2 ⟨hc, hs⟩) (Sum.inr (c', s))
    ((mem_Fsel_inr a c' s).2 ⟨hc', hs⟩) 0 0
    (by intro hh; apply hne; simpa using congrArg (fun p => p.1) hh) hcol rfl
  exact this rfl
def auxIn (T : Finset (Fin Δ)) (col : Ue K lab Δ → ℕ) (s : Fin 2) (j : ℕ) : Prop :=
  ∃ c ∈ T, col (Sum.inr (c, s)) = j
def reEnds (K : SimpleGraph W) (lab : W → Fin 4) (φ : W → W → Fin Δ) (T : Finset (Fin Δ))
    (col : Ue K lab Δ → ℕ) (j : ℕ) (x : Fin 4) : ℕ :=
  ∑ e ∈ RE K lab φ T col j, ((if lab e.1.1 = x then 1 else 0) + (if lab e.1.2 = x then 1 else 0))
noncomputable def auxEnds (a : AuxD) (T : Finset (Fin Δ)) (col : Ue K lab Δ → ℕ) (j : ℕ) (x : Fin 4) : ℕ :=
  ∑ s ∈ Fa a, if auxIn T col s j then ((if a.AU s = x then 1 else 0) + (if a.AV s = x then 1 else 0)) else 0
lemma ClassOK.ends_formula (h : ClassOK a K lab φ T col) (j : ℕ) (x : Fin 4) :
    (∑ u ∈ (Fsel a K lab φ T).filter (fun u => col u = j), wdeg (labU a) x u) =
      reEnds K lab φ T col j x + auxEnds a T col j x := by
  classical
  rw [class_sum a T col j (wdeg (labU a) x)]
  have e1 : ∑ e ∈ RE K lab φ T col j, wdeg (labU a) x (Sum.inl e : Ue K lab Δ) = reEnds K lab φ T col j x := by
    unfold reEnds
    apply Finset.sum_congr rfl; intro e _
    exact wdeg_inl a e x
  rw [e1]
  congr 1
  · unfold auxEnds
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro s hs
    have hsn : s.val < a.na := by simpa [Fa] using hs
    have hcard : (T.filter fun c => col (Sum.inr (c, s)) = j).card = if auxIn T col s j then 1 else 0 := by
      by_cases hx : auxIn T col s j
      · rw [if_pos hx]
        obtain ⟨c, hc, hcj⟩ := hx
        apply le_antisymm
        · apply Finset.card_le_one.2
          intro c1 h1 c2 h2
          rw [Finset.mem_filter] at h1 h2
          exact h.inj_ a hsn h1.1 h2.1 (h1.2.trans h2.2.symm)
        · exact Finset.card_pos.2 ⟨c, Finset.mem_filter.2 ⟨hc, hcj⟩⟩
      · rw [if_neg hx]
        apply Finset.card_eq_zero.2
        apply Finset.filter_eq_empty_iff.2
        intro c hc hcj
        exact hx ⟨c, hc, hcj⟩
    have : ∀ c ∈ T, (if col (Sum.inr (c, s)) = j then wdeg (labU a) x (Sum.inr (c, s) : Ue K lab Δ) else 0) =
        if col (Sum.inr (c, s)) = j then ((if a.AU s = x then 1 else 0) + (if a.AV s = x then 1 else 0)) else 0 := by
      intro c _
      rw [wdeg_inr]
    rw [Finset.sum_congr rfl this, ← Finset.sum_filter, Finset.sum_const, hcard]
    by_cases hx : auxIn T col s j <;> simp [hx]
lemma ClassOK.ends (h : ClassOK a K lab φ T col) (j : ℕ) (x : Fin 4) :
    reEnds K lab φ T col j x + auxEnds a T col j x = 0 ∨ reEnds K lab φ T col j x + auxEnds a T col j x = 2 := by
  rw [← h.ends_formula]; exact h.deg j x
end StepXH
section StepXI
variable {W : Type} [Fintype W] {Δ : ℕ}
lemma VG_card_filter {G : Finset (W × W)} (hG : MatchG G) (q : W → Prop) [DecidablePred q] :
    ((VG G).filter q).card = ∑ e ∈ G, ((if q e.1 then 1 else 0) + (if q e.2 then 1 else 0)) := by
  classical
  have hd : Disjoint (G.image Prod.fst) (G.image Prod.snd) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    rw [Finset.mem_image] at h1 h2
    obtain ⟨e, he, rfl⟩ := h1
    obtain ⟨e', he', h⟩ := h2
    by_cases hee : e = e'
    · subst hee; exact hG.1 e he h.symm
    · exact (hG.2 e he e' he' hee).2.1 h.symm
  have hf : Set.InjOn Prod.fst (G : Set (W × W)) := by
    intro e he e' he' h
    by_contra hee
    exact (hG.2 e he e' he' hee).1 h
  have hs : Set.InjOn Prod.snd (G : Set (W × W)) := by
    intro e he e' he' h
    by_contra hee
    exact (hG.2 e he e' he' hee).2.2.2 h
  unfold VG
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd),
    Finset.filter_image, Finset.filter_image, Finset.card_image_of_injOn, Finset.card_image_of_injOn]
  · rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  · intro e he e' he' h; exact hs (Finset.mem_filter.1 he).1 (Finset.mem_filter.1 he').1 h
  · intro e he e' he' h; exact hf (Finset.mem_filter.1 he).1 (Finset.mem_filter.1 he').1 h
end StepXI
section StepXJ
variable {W : Type} [Fintype W] {Δ : ℕ} {K : SimpleGraph W} {lab : W → Fin 4} {p' : Fin 4 → ℕ}
  {φ : W → W → Fin Δ} {M : Finset (Fin Δ)} (a : AuxD)
def RMatch (S : Finset (Rc K lab)) : Prop :=
  ∀ r ∈ S, ∀ r' ∈ S, r ≠ r' → ∀ b b' : Fin 2, ep r b ≠ ep r' b'
lemma RMatch.matchG {S : Finset (Rc K lab)} (h : RMatch S) : MatchG (S.image (fun r => r.1)) := by
  classical
  refine ⟨?_, ?_⟩
  · intro e he
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 he
    exact r.2.1.ne
  · intro e he e' he' hne
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨r', hr', rfl⟩ := Finset.mem_image.1 he'
    have hrr : r ≠ r' := fun h' => hne (by rw [h'])
    exact ⟨h r hr r' hr' hrr 0 0, h r hr r' hr' hrr 0 1, h r hr r' hr' hrr 1 0, h r hr r' hr' hrr 1 1⟩
def J0 (K : SimpleGraph W) (φ : W → W → Fin Δ) (T : Finset (Fin Δ)) (B : Finset (Rc K lab)) : SimpleGraph W where
  Adj x y := K.Adj x y ∧ φ x y ∉ T ∧ φ y x ∉ T ∧ ¬ (∃ r ∈ B, r.1 = (x, y) ∨ r.1 = (y, x))
  symm := ⟨fun x y h => ⟨h.1.symm, h.2.2.1, h.2.1, by
    rintro ⟨r, hr, h'⟩; exact h.2.2.2 ⟨r, hr, h'.symm⟩⟩⟩
  loopless := ⟨fun x h => h.1.ne rfl⟩
lemma J0_col (hφ : Col K φ) (T : Finset (Fin Δ)) (B : Finset (Rc K lab)) : Col (J0 K φ T B) φ := by
  refine ⟨fun x y h => hφ.1 x y h.1, fun x y y' h h' hh => hφ.2 x y y' h.1 h'.1 hh⟩
end StepXJ
section StepXK
variable {W : Type} [Fintype W] {Δ : ℕ} {K : SimpleGraph W} {lab : W → Fin 4} {p' : Fin 4 → ℕ}
  {φ : W → W → Fin Δ} {M : Finset (Fin Δ)} (a : AuxD)
def Bset (U : Finset ℕ) (br : ℕ → Option (Rc K lab)) : Finset (Rc K lab) :=
  U.biUnion fun j => (br j).toFinset
def Rj (K : SimpleGraph W) (lab : W → Fin 4) (φ : W → W → Fin Δ) (T : Finset (Fin Δ))
    (col : Ue K lab Δ → ℕ) (U : Finset ℕ) (br : ℕ → Option (Rc K lab)) (j : ℕ) : Finset (Rc K lab) :=
  RE K lab φ T col j ∪ (if j ∈ U then (br j).toFinset else ∅)
structure APre (K : SimpleGraph W) (lab : W → Fin 4) (p' : Fin 4 → ℕ) (φ : W → W → Fin Δ)
    (a : AuxD) (T : Finset (Fin Δ)) (col : Ue K lab Δ → ℕ) (R0 : Finset (Fin Δ)) (dR : ℕ)
    (U : Finset ℕ) (dc : ℕ → Fin Δ) (br : ℕ → Option (Rc K lab)) : Prop where
  hT : T.card ≤ 34
  hcol : ClassOK a K lab φ T col
  hcov : ∀ v, (R0.filter fun c => Cov K φ c v).card ≤ dR
  hU1 : ∀ j ∈ U, ∀ j' ∈ U, dc j = dc j' → j = j'
  hU2 : ∀ j ∈ U, dc j ∈ T ∪ R0
  hU3 : ∀ j ∈ U, ∀ e, br j = some e → φ e.1.1 e.1.2 ∈ R0 ∧ φ e.1.1 e.1.2 ∉ T
  hU3' : ∀ j ∈ U, ∀ j' ∈ U, ∀ e, br j = some e → br j' = some e → j = j'
  hU4 : ∀ j ∈ U, ∀ e, br j = some e → ∀ r ∈ RE K lab φ T col j, ∀ b b' : Fin 2, ep r b ≠ ep e b'
  hU5 : ∀ j ∈ U, ∀ v ∈ VG ((Rj K lab φ T col U br j).image (fun r => r.1)),
      ¬ Cov (J0 K φ T (Bset U br)) φ (dc j) v
  hU6 : ∀ j ∈ U, ∀ i : Fin 4,
      (((VG ((Rj K lab φ T col U br j).image (fun r => r.1))).filter (fun v => lab v = i)).card +
        cnt (J0 K φ T (Bset U br)) φ (dc j) (fun v => lab v = i) + p' i) % 2 = 0
  hU7 : ∀ c, (∀ j ∈ U, dc j ≠ c) → ∀ i : Fin 4,
      (cnt (J0 K φ T (Bset U br)) φ c (fun v => lab v = i) + p' i) % 2 = 0
  hnoaux : ∀ j, j ∉ U → ∀ i : Fin 4, reEnds K lab φ T col j i % 2 = 0
  hnum : 8 * (2 * dR + 68) < (T ∪ R0).card
section APreLemmas
variable {a : AuxD} {T : Finset (Fin Δ)} {col : Ue K lab Δ → ℕ} {R0 : Finset (Fin Δ)} {dR : ℕ}
  {U : Finset ℕ} {dc : ℕ → Fin Δ} {br : ℕ → Option (Rc K lab)}
lemma Rj_match' (hcol : ClassOK a K lab φ T col)
    (hU4 : ∀ j ∈ U, ∀ e, br j = some e → ∀ r ∈ RE K lab φ T col j, ∀ b b' : Fin 2, ep r b ≠ ep e b')
    (j : ℕ) : RMatch (Rj K lab φ T col U br j) := by
  classical
  intro r hr r' hr' hne b b'
  unfold Rj at hr hr'
  by_cases hj : j ∈ U
  · rw [if_pos hj] at hr hr'
    rcases Finset.mem_union.1 hr with h1 | h1 <;> rcases Finset.mem_union.1 hr' with h2 | h2
    · exact hcol.match_ a h1 h2 hne b b'
    · rw [Option.mem_toFinset] at h2
      exact hU4 j hj r' h2 r h1 b b'
    · rw [Option.mem_toFinset] at h1
      exact fun h => hU4 j hj r h1 r' h2 b' b h.symm
    · rw [Option.mem_toFinset] at h1 h2
      exact absurd (Option.some.inj (h1.symm.trans h2)) hne
  · rw [if_neg hj] at hr hr'
    simp only [Finset.union_empty] at hr hr'
    exact hcol.match_ a hr hr' hne b b'
lemma Rj_match (P : APre K lab p' φ a T col R0 dR U dc br) (j : ℕ) : RMatch (Rj K lab φ T col U br j) :=
  Rj_match' P.hcol P.hU4 j
lemma mem_RE {j : ℕ} {r : Rc K lab} : r ∈ RE K lab φ T col j ↔ φ r.1.1 r.1.2 ∈ T ∧ col (Sum.inl r) = j := by
  simp [RE]
lemma mem_Rj {j : ℕ} {r : Rc K lab} :
    r ∈ Rj K lab φ T col U br j ↔ (φ r.1.1 r.1.2 ∈ T ∧ col (Sum.inl r) = j) ∨ (j ∈ U ∧ br j = some r) := by
  classical
  unfold Rj
  rw [Finset.mem_union, mem_RE]
  by_cases hj : j ∈ U
  · rw [if_pos hj, Option.mem_toFinset]
    simp [hj, eq_comm]
  · rw [if_neg hj]; simp [hj]
lemma Rj_disj (P : APre K lab p' φ a T col R0 dR U dc br) {j j' : ℕ} (hne : j ≠ j') :
    Disjoint (Rj K lab φ T col U br j) (Rj K lab φ T col U br j') := by
  rw [Finset.disjoint_left]
  intro r h1 h2
  rw [mem_Rj] at h1 h2
  rcases h1 with ⟨h1, h1'⟩ | ⟨hj, hb⟩ <;> rcases h2 with ⟨h2, h2'⟩ | ⟨hj', hb'⟩
  · exact hne (h1'.symm.trans h2')
  · exact (P.hU3 j' hj' r hb').2 h1
  · exact (P.hU3 j hj r hb).2 h2
  · exact hne (P.hU3' j hj j' hj' r hb hb')
lemma mem_Rj_of_T {r : Rc K lab} (h : φ r.1.1 r.1.2 ∈ T) :
    r ∈ Rj K lab φ T col U br (col (Sum.inl r)) := mem_Rj.2 (Or.inl ⟨h, rfl⟩)
lemma mem_Rj_of_br {j : ℕ} (hj : j ∈ U) {e : Rc K lab} (h : br j = some e) :
    e ∈ Rj K lab φ T col U br j := mem_Rj.2 (Or.inr ⟨hj, h⟩)
lemma Rj_colour (P : APre K lab p' φ a T col R0 dR U dc br) {j : ℕ} {r : Rc K lab}
    (h : r ∈ Rj K lab φ T col U br j) : φ r.1.1 r.1.2 ∈ T ∪ R0 := by
  rcases mem_Rj.1 h with ⟨h1, _⟩ | ⟨hj, hb⟩
  · exact Finset.mem_union_left _ h1
  · exact Finset.mem_union_right _ (P.hU3 j hj r hb).1
lemma Rj_greedy (P : APre K lab p' φ a T col R0 dR U dc br) {j : ℕ} (hj : j ∉ U) {r : Rc K lab}
    (h : r ∈ Rj K lab φ T col U br j) : φ r.1.1 r.1.2 ∈ T ∧ col (Sum.inl r) = j := by
  rcases mem_Rj.1 h with h1 | ⟨hj', _⟩
  · exact h1
  · exact absurd hj' hj
lemma rc_unique (hφ : Col K φ) {r r' : Rc K lab} {b b' : Fin 2} (hv : ep r b = ep r' b')
    (hc : φ r.1.1 r.1.2 = φ r'.1.1 r'.1.2) : r = r' := by
  obtain ⟨⟨x, y⟩, hxy, hlxy⟩ := r
  obtain ⟨⟨x', y'⟩, hxy', hlxy'⟩ := r'
  simp only at hc hxy hxy' hlxy hlxy'
  have hs : φ y x = φ x y := hφ.1 y x hxy.symm
  have hs' : φ y' x' = φ x' y' := hφ.1 y' x' hxy'.symm
  fin_cases b <;> fin_cases b' <;> simp only [ep, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue] at hv
  ·
    subst hv
    have := hφ.2 x y y' hxy hxy' hc
    subst this; rfl
  ·
    subst hv
    have h2 : φ x y = φ x x' := by rw [hc, ← hs']
    have := hφ.2 x y x' hxy hxy'.symm h2
    subst this
    exact absurd hlxy (not_lt_of_gt hlxy')
  ·
    subst hv
    have h2 : φ y x = φ y y' := by rw [hs, hc]
    have := hφ.2 y x y' hxy.symm hxy' h2
    subst this
    exact absurd hlxy (not_lt_of_gt hlxy')
  ·
    subst hv
    have h2 : φ y x = φ y x' := by rw [hs, hc, hs']
    have := hφ.2 y x x' hxy.symm hxy'.symm h2
    subst this; rfl
lemma groups_at_le (hφ : Col K φ) {𝒥 : Finset ℕ} (Rg : ℕ → Finset (Rc K lab)) (C : Finset (Fin Δ)) (v : W)
    (hC : ∀ j ∈ 𝒥, (∃ r ∈ Rg j, ∃ b, ep r b = v) →
      ∃ r ∈ Rg j, (∃ b, ep r b = v) ∧ φ r.1.1 r.1.2 ∈ C)
    (hdisj : ∀ j ∈ 𝒥, ∀ j' ∈ 𝒥, j ≠ j' → Disjoint (Rg j) (Rg j')) :
    (𝒥.filter fun j => ∃ r ∈ Rg j, ∃ b, ep r b = v).card ≤ (C.filter fun c => Cov K φ c v).card := by
  classical
  apply Finset.card_le_card_of_forall_subsingleton
    (fun j c => ∃ r ∈ Rg j, (∃ b, ep r b = v) ∧ φ r.1.1 r.1.2 = c)
  · intro j hj
    rw [Finset.mem_filter] at hj
    obtain ⟨r, hr, hb, hrC⟩ := hC j hj.1 hj.2
    refine ⟨φ r.1.1 r.1.2, ?_, r, hr, hb, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨hrC, ?_⟩
    obtain ⟨b, hb⟩ := hb
    fin_cases b
    · simp only [ep, Fin.zero_eta, Matrix.cons_val_zero] at hb
      subst hb
      exact ⟨r.1.2, r.2.1, rfl⟩
    · simp only [ep, Fin.mk_one, Matrix.cons_val_one, Fin.isValue] at hb
      subst hb
      exact ⟨r.1.1, r.2.1.symm, hφ.1 _ _ r.2.1.symm⟩
  · intro c _ j hj j' hj'
    simp only [Set.mem_setOf_eq, Finset.mem_filter] at hj hj'
    obtain ⟨⟨hj1, _⟩, r, hr, ⟨b, hb⟩, hc⟩ := hj
    obtain ⟨⟨hj1', _⟩, r', hr', ⟨b', hb'⟩, hc'⟩ := hj'
    by_contra hne
    have := rc_unique hφ (hb.trans hb'.symm) (hc.trans hc'.symm)
    subst this
    exact Finset.disjoint_left.1 (hdisj j hj1 j' hj1' hne) hr hr'
lemma mem_VG_Rj {Rs : Finset (Rc K lab)} {v : W} :
    v ∈ VG (Rs.image (fun r => r.1)) ↔ ∃ r ∈ Rs, ∃ b, ep r b = v := by
  rw [mem_VG]
  constructor
  · rintro ⟨e, he, h⟩
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 he
    rcases h with h | h
    · exact ⟨r, hr, 0, h⟩
    · exact ⟨r, hr, 1, h⟩
  · rintro ⟨r, hr, b, hb⟩
    refine ⟨r.1, Finset.mem_image_of_mem _ hr, ?_⟩
    fin_cases b
    · exact Or.inl hb
    · exact Or.inr hb
lemma ends_Rj' {S : Finset (Rc K lab)} (hS : RMatch S) (q : W → Prop) [DecidablePred q] :
    ((VG (S.image (fun r => r.1))).filter q).card =
      ∑ r ∈ S, ((if q r.1.1 then 1 else 0) + (if q r.1.2 then 1 else 0)) := by
  classical
  rw [VG_card_filter hS.matchG q]
  rw [Finset.sum_image]
  intro r _ r' _ h
  exact Subtype.ext h
lemma ends_Rj (P : APre K lab p' φ a T col R0 dR U dc br) (j : ℕ) (q : W → Prop) [DecidablePred q] :
    ((VG ((Rj K lab φ T col U br j).image (fun r => r.1))).filter q).card =
      ∑ r ∈ Rj K lab φ T col U br j, ((if q r.1.1 then 1 else 0) + (if q r.1.2 then 1 else 0)) :=
  ends_Rj' (Rj_match P j) q
lemma greedy_size (P : APre K lab p' φ a T col R0 dR U dc br) {j : ℕ} (hj : j ∉ U) :
    (VG ((Rj K lab φ T col U br j).image (fun r => r.1))).card ≤ 8 := by
  classical
  have h1 := ends_Rj P j (fun _ => True)
  simp only [Finset.filter_true_of_mem (fun _ _ => trivial), if_true] at h1
  have hRj : Rj K lab φ T col U br j = RE K lab φ T col j := by
    unfold Rj; rw [if_neg hj]; simp
  rw [h1, Finset.sum_const, smul_eq_mul, hRj]
  have h2 : ∑ i : Fin 4, reEnds K lab φ T col j i = 2 * (RE K lab φ T col j).card := by
    unfold reEnds
    rw [Finset.sum_comm]
    have : ∀ e : Rc K lab, ∑ i : Fin 4, ((if lab e.1.1 = i then 1 else 0) + (if lab e.1.2 = i then 1 else 0)) = 2 := by
      intro e
      rw [Finset.sum_add_distrib]
      simp
    rw [Finset.sum_congr rfl (fun e _ => this e)]
    simp [mul_comm]
  have h3 : ∀ i, reEnds K lab φ T col j i ≤ 2 := by
    intro i
    have := P.hcol.ends a j i
    omega
  have h4 := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => h3 i)
  simp at h4
  omega
lemma J0_cov_le (P : APre K lab p' φ a T col R0 dR U dc br) (v : W) :
    ((T ∪ R0).filter fun c => Cov (J0 K φ T (Bset U br)) φ c v).card ≤ dR := by
  classical
  refine le_trans (Finset.card_le_card ?_) (P.hcov v)
  intro c hc
  rw [Finset.mem_filter] at hc ⊢
  obtain ⟨hcS, w, hw, hwc⟩ := hc
  have hcT : c ∉ T := by rw [← hwc]; exact hw.2.1
  refine ⟨?_, w, hw.1, hwc⟩
  rcases Finset.mem_union.1 hcS with h | h
  · exact absurd h hcT
  · exact h
lemma units_at (hφ : Col K φ) (P : APre K lab p' φ a T col R0 dR U dc br) (v : W) :
    (U.filter fun j => v ∈ VG ((Rj K lab φ T col U br j).image (fun r => r.1))).card ≤ 34 + dR := by
  classical
  have h1 := groups_at_le hφ (𝒥 := U) (Rj K lab φ T col U br) (T ∪ R0) v
    (by
      intro j _ hex
      obtain ⟨r, hr, hb⟩ := hex
      exact ⟨r, hr, hb, Rj_colour P hr⟩)
    (fun j _ j' _ hne => Rj_disj P hne)
  have h2 : ((T ∪ R0).filter fun c => Cov K φ c v).card ≤ 34 + dR := by
    rw [Finset.filter_union]
    refine (Finset.card_union_le _ _).trans ?_
    have := P.hcov v
    have h4 := P.hT
    have h3 : (T.filter fun c => Cov K φ c v).card ≤ T.card := Finset.card_filter_le _ _
    omega
  refine le_trans ?_ h2
  refine le_trans (le_of_eq ?_) h1
  congr 1
  ext j
  simp only [Finset.mem_filter, mem_VG_Rj]
lemma greedy_at (hφ : Col K φ) (P : APre K lab p' φ a T col R0 dR U dc br) (𝒥 : Finset ℕ) (h𝒥 : ∀ j ∈ 𝒥, j ∉ U)
    (v : W) :
    (𝒥.filter fun j => v ∈ VG ((Rj K lab φ T col U br j).image (fun r => r.1))).card ≤ 34 := by
  classical
  have h1 := groups_at_le hφ (𝒥 := 𝒥) (Rj K lab φ T col U br) T v
    (by
      intro j hj hex
      obtain ⟨r, hr, hb⟩ := hex
      exact ⟨r, hr, hb, (Rj_greedy P (h𝒥 j hj) hr).1⟩)
    (fun j _ j' _ hne => Rj_disj P hne)
  have h3 : (T.filter fun c => Cov K φ c v).card ≤ T.card := Finset.card_filter_le _ _
  have h4 := P.hT
  refine le_trans ?_ (h3.trans h4)
  refine le_trans (le_of_eq ?_) h1
  congr 1
  ext j
  simp only [Finset.mem_filter, mem_VG_Rj]
lemma cover_dichotomy (hφ : Col K φ) (hcr : ∀ x y, K.Adj x y → lab x ≠ lab y) (T : Finset (Fin Δ))
    (B : Finset (Rc K lab)) {x y : W} (h : K.Adj x y) :
    (J0 K φ T B).Adj x y ∨
      ∃ r : Rc K lab, (r.1 = (x, y) ∨ r.1 = (y, x)) ∧ (φ r.1.1 r.1.2 ∈ T ∨ r ∈ B) := by
  by_cases hT : φ x y ∈ T
  · right
    rcases lt_or_gt_of_ne (hcr x y h) with hlt | hlt
    · exact ⟨⟨(x, y), h, hlt⟩, Or.inl rfl, Or.inl hT⟩
    · refine ⟨⟨(y, x), h.symm, hlt⟩, Or.inr rfl, Or.inl ?_⟩
      show φ y x ∈ T
      rw [hφ.1 y x h.symm]; exact hT
  · by_cases hb : ∃ r ∈ B, r.1 = (x, y) ∨ r.1 = (y, x)
    · right
      obtain ⟨r, hr, hr'⟩ := hb
      exact ⟨r, hr', Or.inr hr⟩
    · left
      exact ⟨h, hT, by rw [hφ.1 y x h.symm]; exact hT, hb⟩
lemma greedy_ends_even (P : APre K lab p' φ a T col R0 dR U dc br) {j : ℕ} (hjU : j ∉ U) (i : Fin 4) :
    ((VG ((Rj K lab φ T col U br j).image (fun r => r.1))).filter (fun v => lab v = i)).card % 2 = 0 := by
  classical
  have h1 := ends_Rj P j (fun v => lab v = i)
  have hRj : Rj K lab φ T col U br j = RE K lab φ T col j := by
    unfold Rj; rw [if_neg hjU]; simp
  have h2 := P.hnoaux j hjU i
  unfold reEnds at h2
  rw [hRj] at h1 ⊢
  rw [h1]
  exact h2
theorem assemble_main (hφ : Col K φ) (hcr : ∀ x y, K.Adj x y → lab x ≠ lab y)
    (P : APre K lab p' φ a T col R0 dR U dc br) :
    ∃ φ' : W → W → Fin Δ, Col K φ' ∧ (∀ x y, K.Adj x y → (φ' x y ∈ T ∪ R0 ↔ φ x y ∈ T ∪ R0)) ∧
      (∀ x y, K.Adj x y → φ x y ∉ T ∪ R0 → φ' x y = φ x y) ∧
      ∀ (c : Fin Δ) (i : Fin 4), (cnt K φ' c (fun v => lab v = i) + p' i) % 2 = 0 := by
  classical
  set Sel := T ∪ R0 with hSel
  set B := Bset U br with hBdef
  set J := J0 K φ T B with hJ
  set Rg : ℕ → Finset (Rc K lab) := Rj K lab φ T col U br with hRg
  set Gs : ℕ → Finset (W × W) := fun j => (Rg j).image (fun r => r.1) with hGs
  set 𝒢real : Finset ℕ := (Finset.univ.filter fun r : Rc K lab => φ r.1.1 r.1.2 ∈ T).image
    (fun r => col (Sum.inl r)) with h𝒢real
  set 𝒢 : Finset ℕ := 𝒢real ∪ U with h𝒢
  set 𝒢g : Finset ℕ := 𝒢 \ U with h𝒢g
  set Occ : W → Finset (Fin Δ) := fun v =>
    Sel.filter (fun c => Cov J φ c v ∨ ∃ j ∈ U, v ∈ VG (Gs j) ∧ dc j = c) with hOccdef
  have hOcc : ∀ v, (Occ v).card ≤ 2 * dR + 34 := by
    intro v
    have h1 : Occ v ⊆ (Sel.filter fun c => Cov J φ c v) ∪
        ((U.filter fun j => v ∈ VG (Gs j)).image dc) := by
      intro c hc
      rw [hOccdef, Finset.mem_filter] at hc
      rw [Finset.mem_union]
      rcases hc.2 with h | ⟨j, hj, hv, hjc⟩
      · exact Or.inl (Finset.mem_filter.2 ⟨hc.1, h⟩)
      · exact Or.inr (Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨hj, hv⟩, hjc⟩)
    refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans ?_)
    have h2 : (Sel.filter fun c => Cov J φ c v).card ≤ dR := J0_cov_le P v
    have h3 : (U.filter fun j => v ∈ VG (Gs j)).card ≤ 34 + dR := units_at hφ P v
    have h4 : ((U.filter fun j => v ∈ VG (Gs j)).image dc).card ≤ (U.filter fun j => v ∈ VG (Gs j)).card :=
      Finset.card_image_le
    omega
  have hV : ∀ j ∈ 𝒢g, (VG (Gs j)).card ≤ 8 := fun j hj => greedy_size P (Finset.mem_sdiff.1 hj).2
  have hBd : ∀ v, (𝒢g.filter fun j => v ∈ VG (Gs j)).card ≤ 34 :=
    fun v => greedy_at hφ P 𝒢g (fun j hj => (Finset.mem_sdiff.1 hj).2) v
  have h8 : 8 * ((2 * dR + 34) + 34) < Sel.card := by have := P.hnum; omega
  obtain ⟨γ, hγS, hγO, hγC⟩ := list_greedy 𝒢g (fun j => VG (Gs j)) Occ Sel (2 * dR + 34) 34 hV hBd hOcc h8
  set cs : ℕ → Fin Δ := fun j => if j ∈ U then dc j else γ j with hcs
  have hGsM : ∀ j, MatchG (Gs j) := fun j => (Rj_match P j).matchG
  have hGsK : ∀ j, ∀ e ∈ Gs j, K.Adj e.1 e.2 := by
    intro j e he
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 he
    exact r.2.1
  have hnew : ∀ j ∈ 𝒢, ∀ e ∈ Gs j, ¬ J.Adj e.1 e.2 := by
    intro j _ e he hadj
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 he
    rcases mem_Rj.1 hr with ⟨h1, _⟩ | ⟨hjU, hb⟩
    · exact hadj.2.1 h1
    · have hrB : r ∈ B := Finset.mem_biUnion.2 ⟨j, hjU, Option.mem_toFinset.2 hb⟩
      exact hadj.2.2.2 ⟨r, hrB, Or.inl rfl⟩
  have hdisj : ∀ j ∈ 𝒢, ∀ j' ∈ 𝒢, j ≠ j' → ∀ e ∈ Gs j, ∀ e' ∈ Gs j', e ≠ e' ∧ e ≠ e'.swap := by
    intro j _ j' _ hne e he e' he'
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨r', hr', rfl⟩ := Finset.mem_image.1 he'
    have hrr : r ≠ r' := fun h => Finset.disjoint_left.1 (Rj_disj P hne) hr (h ▸ hr')
    refine ⟨fun h => hrr (Subtype.ext h), fun h => ?_⟩
    have h1 : r.1.1 = r'.1.2 := congrArg Prod.fst h
    have h2 : r.1.2 = r'.1.1 := congrArg Prod.snd h
    have h3 := r.2.2
    have h4 := r'.2.2
    rw [h1, h2] at h3
    exact lt_asymm h3 h4
  have hcolG : ∀ j ∈ 𝒢, ∀ j' ∈ 𝒢, j ≠ j' → cs j = cs j' → ∀ v, v ∈ VG (Gs j) → v ∈ VG (Gs j') → False := by
    intro j hj j' hj' hne hc v hv hv'
    by_cases hjU : j ∈ U <;> by_cases hjU' : j' ∈ U
    · simp only [hcs, if_pos hjU, if_pos hjU'] at hc
      exact hne (P.hU1 j hjU j' hjU' hc)
    · simp only [hcs, if_pos hjU, if_neg hjU'] at hc
      have hj'g : j' ∈ 𝒢g := Finset.mem_sdiff.2 ⟨hj', hjU'⟩
      apply hγO j' hj'g v hv'
      rw [← hc, hOccdef, Finset.mem_filter]
      exact ⟨P.hU2 j hjU, Or.inr ⟨j, hjU, hv, rfl⟩⟩
    · simp only [hcs, if_neg hjU, if_pos hjU'] at hc
      have hjg : j ∈ 𝒢g := Finset.mem_sdiff.2 ⟨hj, hjU⟩
      apply hγO j hjg v hv
      rw [hc, hOccdef, Finset.mem_filter]
      exact ⟨P.hU2 j' hjU', Or.inr ⟨j', hjU', hv', rfl⟩⟩
    · simp only [hcs, if_neg hjU, if_neg hjU'] at hc
      have hjg : j ∈ 𝒢g := Finset.mem_sdiff.2 ⟨hj, hjU⟩
      have hj'g : j' ∈ 𝒢g := Finset.mem_sdiff.2 ⟨hj', hjU'⟩
      exact hγC j hjg j' hj'g hne ⟨v, hv, hv'⟩ hc
  have hfree : ∀ j ∈ 𝒢, ∀ v ∈ VG (Gs j), ¬ Cov J φ (cs j) v := by
    intro j hj v hv
    by_cases hjU : j ∈ U
    · simp only [hcs, if_pos hjU]
      exact P.hU5 j hjU v hv
    · simp only [hcs, if_neg hjU]
      have hjg : j ∈ 𝒢g := Finset.mem_sdiff.2 ⟨hj, hjU⟩
      intro hcov
      apply hγO j hjg v hv
      rw [hOccdef, Finset.mem_filter]
      exact ⟨hγS j hjg, Or.inl hcov⟩
  obtain ⟨f', hf', hf'J, hf'G, hf'C⟩ := place_forced (J0_col hφ T B) 𝒢 Gs cs
    (fun j _ => hGsM j) hnew hdisj hcolG hfree
  have hKeq : addG J (𝒢.biUnion Gs) = K := by
    ext x y
    constructor
    · rintro ⟨hxy, h | h | h⟩
      · exact h.1
      · obtain ⟨j, hj, hjx⟩ := Finset.mem_biUnion.1 h; exact hGsK j _ hjx
      · obtain ⟨j, hj, hjx⟩ := Finset.mem_biUnion.1 h; exact (hGsK j _ hjx).symm
    · intro hK
      refine ⟨hK.ne, ?_⟩
      rcases cover_dichotomy hφ hcr T B hK with h | ⟨r, hr, hr'⟩
      · exact Or.inl h
      · have hrmem : ∃ j ∈ 𝒢, r ∈ Rg j := by
          rcases hr' with hT | hB
          · exact ⟨col (Sum.inl r), Finset.mem_union_left _ (Finset.mem_image.2
              ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _, hT⟩, rfl⟩), mem_Rj_of_T hT⟩
          · obtain ⟨j, hj, hb⟩ := Finset.mem_biUnion.1 hB
            exact ⟨j, Finset.mem_union_right _ hj, mem_Rj_of_br hj (Option.mem_toFinset.1 hb)⟩
        obtain ⟨j, hj, hrj⟩ := hrmem
        have hmem : r.1 ∈ Gs j := Finset.mem_image_of_mem _ hrj
        rcases hr with h | h
        · exact Or.inr (Or.inl (Finset.mem_biUnion.2 ⟨j, hj, h ▸ hmem⟩))
        · exact Or.inr (Or.inr (Finset.mem_biUnion.2 ⟨j, hj, h ▸ hmem⟩))
  have hcsS : ∀ j ∈ 𝒢, cs j ∈ Sel := by
    intro j hj
    by_cases hjU : j ∈ U
    · simp only [hcs, if_pos hjU]; exact P.hU2 j hjU
    · simp only [hcs, if_neg hjU]; exact hγS j (Finset.mem_sdiff.2 ⟨hj, hjU⟩)
  have hf'K : Col K f' := by rw [← hKeq]; exact hf'
  have key : ∀ x y, K.Adj x y → (J.Adj x y ∧ f' x y = φ x y) ∨ (φ x y ∈ Sel ∧ f' x y ∈ Sel) := by
    intro x y hK
    rcases cover_dichotomy hφ hcr T B hK with h | ⟨r, hr, hr'⟩
    · exact Or.inl ⟨h, hf'J x y h⟩
    · right
      have hrmem : ∃ j ∈ 𝒢, r ∈ Rg j := by
        rcases hr' with hT | hB
        · exact ⟨col (Sum.inl r), Finset.mem_union_left _ (Finset.mem_image.2
            ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _, hT⟩, rfl⟩), mem_Rj_of_T hT⟩
        · obtain ⟨j, hj, hb⟩ := Finset.mem_biUnion.1 hB
          exact ⟨j, Finset.mem_union_right _ hj, mem_Rj_of_br hj (Option.mem_toFinset.1 hb)⟩
      obtain ⟨j, hj, hrj⟩ := hrmem
      have hmem : r.1 ∈ Gs j := Finset.mem_image_of_mem _ hrj
      have hcol1 := Rj_colour P hrj
      have hf1 : f' r.1.1 r.1.2 = cs j := hf'G j hj r.1 hmem
      rcases hr with h | h
      · rw [h] at hf1 hcol1
        exact ⟨hcol1, hf1 ▸ hcsS j hj⟩
      · rw [h] at hf1 hcol1
        simp only at hf1 hcol1
        rw [hφ.1 y x hK.symm] at hcol1
        refine ⟨hcol1, ?_⟩
        rw [hf'K.1 x y hK, hf1]
        exact hcsS j hj
  refine ⟨f', hf'K, ?_, ?_, ?_⟩
  · intro x y hK
    rcases key x y hK with ⟨_, h⟩ | ⟨h1, h2⟩
    · rw [h]
    · exact iff_of_true h2 h1
  · intro x y hK hnot
    rcases key x y hK with ⟨_, h⟩ | ⟨h1, _⟩
    · exact h
    · exact absurd h1 hnot
  · intro c i
    have hcnt := cnt_place (J := J) (J' := addG J (𝒢.biUnion Gs)) (f := φ) (f' := f') 𝒢 Gs cs hf'C hcolG hfree c
      (fun v => lab v = i)
    rw [hKeq] at hcnt
    set E : ℕ → ℕ := fun g => ((VG (Gs g)).filter (fun v => lab v = i)).card with hE
    have hU𝒢 : U ⊆ 𝒢 := Finset.subset_union_right
    have hcnt' : cnt K f' c (fun v => lab v = i) =
        cnt J φ c (fun v => lab v = i) + ∑ g ∈ 𝒢.filter (fun g => cs g = c), E g := by
      convert hcnt using 3
      simp only [hE]
      congr
    rw [hcnt']
    have hsplit : ∑ g ∈ 𝒢.filter (fun g => cs g = c), E g =
        ∑ g ∈ 𝒢g.filter (fun g => γ g = c), E g + ∑ g ∈ U.filter (fun g => dc g = c), E g := by
      have h1 : 𝒢.filter (fun g => cs g = c) = 𝒢g.filter (fun g => γ g = c) ∪ U.filter (fun g => dc g = c) := by
        ext g
        simp only [Finset.mem_filter, Finset.mem_union, h𝒢g, Finset.mem_sdiff]
        constructor
        · rintro ⟨hg, hc⟩
          by_cases hgU : g ∈ U
          · right; refine ⟨hgU, ?_⟩; simpa [hcs, hgU] using hc
          · left; refine ⟨⟨hg, hgU⟩, ?_⟩; simpa [hcs, hgU] using hc
        · rintro (⟨⟨hg, hgU⟩, hc⟩ | ⟨hgU, hc⟩)
          · exact ⟨hg, by simpa [hcs, hgU] using hc⟩
          · exact ⟨hU𝒢 hgU, by simpa [hcs, hgU] using hc⟩
      have h2 : Disjoint (𝒢g.filter (fun g => γ g = c)) (U.filter (fun g => dc g = c)) := by
        rw [Finset.disjoint_left]
        intro g h1 h2
        rw [Finset.mem_filter, h𝒢g, Finset.mem_sdiff] at h1
        rw [Finset.mem_filter] at h2
        exact h1.1.2 h2.1
      rw [h1, Finset.sum_union h2]
    have hevens : (∑ g ∈ 𝒢g.filter (fun g => γ g = c), E g) % 2 = 0 := by
      rw [Finset.sum_nat_mod, Finset.sum_eq_zero]
      · simp
      · intro g hg
        have hgg := (Finset.mem_filter.1 hg).1
        exact greedy_ends_even P (Finset.mem_sdiff.1 hgg).2 i
    by_cases hex : ∃ j ∈ U, dc j = c
    · obtain ⟨j0, hj0, hj0c⟩ := hex
      have hone : U.filter (fun g => dc g = c) = {j0} := by
        ext g
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hg, hgc⟩; exact P.hU1 g hg j0 hj0 (hgc.trans hj0c.symm)
        · rintro rfl; exact ⟨hj0, hj0c⟩
      have h6 : (E j0 + cnt J φ c (fun v => lab v = i) + p' i) % 2 = 0 := by
        have h6 := P.hU6 j0 hj0 i
        rw [hj0c] at h6
        exact h6
      rw [hsplit, hone, Finset.sum_singleton]
      omega
    · push Not at hex
      have hempty : U.filter (fun g => dc g = c) = ∅ := by
        apply Finset.filter_eq_empty_iff.2
        intro g hg; exact hex g hg
      have h7 : (cnt J φ c (fun v => lab v = i) + p' i) % 2 = 0 := P.hU7 c hex i
      rw [hsplit, hempty, Finset.sum_empty]
      omega
end APreLemmas
end StepXK
section StepXL
variable {W : Type} [Fintype W] {Δ : ℕ} {K : SimpleGraph W} {lab : W → Fin 4} {p' : Fin 4 → ℕ}
  {φ : W → W → Fin Δ} {M : Finset (Fin Δ)} (a : AuxD) {T : Finset (Fin Δ)} {col : Ue K lab Δ → ℕ}
def Zc (a : AuxD) (T : Finset (Fin Δ)) (col : Ue K lab Δ → ℕ) (s : Fin 2) : Finset ℕ :=
  if s.val < a.na then T.image (fun c => col (Sum.inr (c, s))) else ∅
lemma mem_Zc {s : Fin 2} {j : ℕ} : j ∈ Zc a T col s ↔ s.val < a.na ∧ auxIn T col s j := by
  unfold Zc
  by_cases hs : s.val < a.na
  · rw [if_pos hs, Finset.mem_image]
    simp only [hs, true_and, auxIn]
  · rw [if_neg hs]; simp [hs]
lemma Zc_card (hcol : ClassOK a K lab φ T col) {s : Fin 2} (hs : s.val < a.na) :
    (Zc a T col s).card = T.card := by
  unfold Zc; rw [if_pos hs]
  apply Finset.card_image_of_injOn
  intro c hc c' hc' h
  exact hcol.inj_ a hs hc hc' h
noncomputable def kap (d0 : Fin Δ) (T : Finset (Fin Δ)) (col : Ue K lab Δ → ℕ) (j : ℕ) : Fin Δ :=
  if h : ∃ c ∈ T, col (Sum.inr (c, (0 : Fin 2))) = j then h.choose else d0
lemma kap_spec (d0 : Fin Δ) {j : ℕ} (hj : ∃ c ∈ T, col (Sum.inr (c, (0 : Fin 2))) = j) :
    kap d0 T col j ∈ T ∧ col (Sum.inr (kap d0 T col j, (0 : Fin 2))) = j := by
  unfold kap; rw [dif_pos hj]; exact hj.choose_spec
lemma kap_surj (d0 : Fin Δ) {c : Fin Δ} (hc : c ∈ T) (hcol : ClassOK a K lab φ T col) {s0 : Fin 2}
    (hs0 : s0 = 0) (h0 : 0 < a.na) : kap d0 T col (col (Sum.inr (c, (0 : Fin 2)))) = c := by
  have hex : ∃ c' ∈ T, col (Sum.inr (c', (0 : Fin 2))) = col (Sum.inr (c, (0 : Fin 2))) := ⟨c, hc, rfl⟩
  obtain ⟨h1, h2⟩ := kap_spec d0 hex
  exact hcol.inj_ a h0 h1 hc h2
lemma auxEnds_eq (j : ℕ) (x : Fin 4) :
    auxEnds a T col j x =
      (if 0 < a.na ∧ auxIn T col 0 j then ((if a.AU 0 = x then 1 else 0) + (if a.AV 0 = x then 1 else 0)) else 0) +
      (if 1 < a.na ∧ auxIn T col 1 j then ((if a.AU 1 = x then 1 else 0) + (if a.AV 1 = x then 1 else 0)) else 0) := by
  unfold auxEnds Fa
  rw [Finset.sum_filter, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one]
  by_cases h0 : 0 < a.na <;> by_cases h1 : 1 < a.na <;> simp [h0, h1]
def tcon (a : AuxD) (s : Fin 2) (x : Fin 4) : ℕ := (if a.AU s = x then 1 else 0) + (if a.AV s = x then 1 else 0)
lemma auxd_eq (x : Fin 4) :
    auxd a x = (if 0 < a.na then tcon a 0 x else 0) + (if 1 < a.na then tcon a 1 x else 0) := by
  unfold auxd tcon
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one]
end StepXL
section StepXM
variable {W : Type} [Fintype W] {Δ : ℕ} {K : SimpleGraph W} {lab : W → Fin 4} {φ : W → W → Fin Δ}
lemma cov_J0 (hφ : Col K φ) (T : Finset (Fin Δ)) (B : Finset (Rc K lab)) (c : Fin Δ) (v : W) :
    Cov (J0 K φ T B) φ c v ↔
      Cov K φ c v ∧ c ∉ T ∧ ¬ ∃ r ∈ B, φ r.1.1 r.1.2 = c ∧ (r.1.1 = v ∨ r.1.2 = v) := by
  constructor
  · rintro ⟨w, hw, hwc⟩
    refine ⟨⟨w, hw.1, hwc⟩, by rw [← hwc]; exact hw.2.1, ?_⟩
    rintro ⟨r, hr, hrc, hrv⟩
    apply hw.2.2.2
    refine ⟨r, hr, ?_⟩
    obtain ⟨⟨x, y⟩, hxy, hlt⟩ := r
    simp only at hrc hrv
    rcases hrv with rfl | rfl
    · have : y = w := hφ.2 x y w hxy hw.1 (hrc.trans hwc.symm)
      subst this; exact Or.inl rfl
    · have h1 : φ y x = c := by rw [hφ.1 y x hxy.symm]; exact hrc
      have : x = w := hφ.2 y x w hxy.symm hw.1 (h1.trans hwc.symm)
      subst this; exact Or.inr rfl
  · rintro ⟨⟨w, hw, hwc⟩, hcT, hB⟩
    refine ⟨w, ⟨hw, by rw [hwc]; exact hcT, by rw [hφ.1 w v hw.symm, hwc]; exact hcT, ?_⟩, hwc⟩
    rintro ⟨r, hr, h | h⟩
    · apply hB
      refine ⟨r, hr, ?_, Or.inl (by rw [h])⟩
      rw [h]; exact hwc
    · apply hB
      refine ⟨r, hr, ?_, Or.inr (by rw [h])⟩
      rw [h]; show φ w v = c
      rw [hφ.1 w v hw.symm]; exact hwc
lemma cnt_J0_T (hφ : Col K φ) {T : Finset (Fin Δ)} (B : Finset (Rc K lab)) {c : Fin Δ} (hc : c ∈ T)
    (q : W → Prop) : cnt (J0 K φ T B) φ c q = 0 := by
  classical
  rw [cnt_eq_sum]
  apply Finset.sum_eq_zero; intro v _
  have : ¬ Cov (J0 K φ T B) φ c v := fun h => ((cov_J0 hφ T B c v).1 h).2.1 hc
  simp [this]
lemma cnt_J0_noB (hφ : Col K φ) {T : Finset (Fin Δ)} (B : Finset (Rc K lab)) {c : Fin Δ} (hc : c ∉ T)
    (hB : ∀ r ∈ B, φ r.1.1 r.1.2 ≠ c) (q : W → Prop) :
    cnt (J0 K φ T B) φ c q = cnt K φ c q := by
  classical
  rw [cnt_eq_sum, cnt_eq_sum]
  apply Finset.sum_congr rfl; intro v _
  have : Cov (J0 K φ T B) φ c v ↔ Cov K φ c v := by
    rw [cov_J0 hφ]
    constructor
    · exact fun h => h.1
    · intro h; exact ⟨h, hc, fun ⟨r, hr, h1, _⟩ => hB r hr h1⟩
  simp only [this]
lemma cnt_J0_one (hφ : Col K φ) {T : Finset (Fin Δ)} (B : Finset (Rc K lab)) {c : Fin Δ} (hc : c ∉ T)
    (e : Rc K lab) (heB : e ∈ B) (hec : φ e.1.1 e.1.2 = c) (hB : ∀ r ∈ B, φ r.1.1 r.1.2 = c → r = e)
    (q : W → Prop) :
    cnt (J0 K φ T B) φ c q + ((if q e.1.1 then 1 else 0) + (if q e.1.2 then 1 else 0)) = cnt K φ c q := by
  classical
  rw [cnt_eq_sum, cnt_eq_sum]
  have hne : e.1.1 ≠ e.1.2 := e.2.1.ne
  have h1 : ∀ v, (if q v ∧ Cov K φ c v then 1 else 0) =
      (if q v ∧ Cov (J0 K φ T B) φ c v then 1 else 0) +
        ((if q v ∧ v = e.1.1 then 1 else 0) + (if q v ∧ v = e.1.2 then 1 else 0)) := by
    intro v
    have hcovK : (v = e.1.1 ∨ v = e.1.2) → Cov K φ c v := by
      rintro (rfl | rfl)
      · exact ⟨e.1.2, e.2.1, hec⟩
      · exact ⟨e.1.1, e.2.1.symm, by rw [hφ.1 _ _ e.2.1.symm]; exact hec⟩
    by_cases hv : v = e.1.1 ∨ v = e.1.2
    · have hnJ : ¬ Cov (J0 K φ T B) φ c v := by
        intro h
        exact ((cov_J0 hφ T B c v).1 h).2.2 ⟨e, heB, hec, by rcases hv with h | h; exacts [Or.inl h.symm, Or.inr h.symm]⟩
      by_cases hq : q v
      · rcases hv with rfl | rfl
        · simp [hq, hnJ, hcovK (Or.inl rfl), hne]
        · simp [hq, hnJ, hcovK (Or.inr rfl), hne.symm]
      · simp [hq]
    · have : Cov K φ c v ↔ Cov (J0 K φ T B) φ c v := by
        rw [cov_J0 hφ]
        constructor
        · intro h
          refine ⟨h, hc, ?_⟩
          rintro ⟨r, hr, hrc, hrv⟩
          have := hB r hr hrc
          subst this
          exact hv (by rcases hrv with h | h; exacts [Or.inl h.symm, Or.inr h.symm])
        · exact fun h => h.1
      have h2 : ¬ v = e.1.1 := fun h => hv (Or.inl h)
      have h3 : ¬ v = e.1.2 := fun h => hv (Or.inr h)
      simp [this, h2, h3]
  rw [Finset.sum_congr rfl (fun v _ => h1 v), Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  have e1 : ∑ v : W, (if q v ∧ v = e.1.1 then 1 else 0) = if q e.1.1 then 1 else 0 := by
    rw [Finset.sum_eq_single e.1.1]
    · simp
    · intro v _ hv; simp [hv]
    · simp
  have e2 : ∑ v : W, (if q v ∧ v = e.1.2 then 1 else 0) = if q e.1.2 then 1 else 0 := by
    rw [Finset.sum_eq_single e.1.2]
    · simp
    · intro v _ hv; simp [hv]
    · simp
  rw [e1, e2]
end StepXM
section StepXN
variable {W : Type} [Fintype W] {Δ : ℕ} {K : SimpleGraph W} {lab : W → Fin 4} {p' : Fin 4 → ℕ}
  {φ : W → W → Fin Δ} {M : Finset (Fin Δ)} {a : AuxD} {T : Finset (Fin Δ)} {col : Ue K lab Δ → ℕ}
structure DPre (K : SimpleGraph W) (lab : W → Fin 4) (φ : W → W → Fin Δ) (a : AuxD)
    (T : Finset (Fin Δ)) (col : Ue K lab Δ → ℕ) (R0 : Finset (Fin Δ))
    (Xs Ys : Finset ℕ) (ρ : ℕ → ℕ) (hy : ℕ → Fin Δ) (ehe : Fin Δ → Rc K lab) : Prop where
  hXs : Xs = if a.na = 2 then Zc a T col 0 \ Zc a T col 1 else ∅
  hYs : Ys = if a.na = 2 then Zc a T col 1 \ Zc a T col 0 else ∅
  hρ1 : ∀ j ∈ Xs, ρ j ∈ Ys
  hρ2 : ∀ j ∈ Xs, ∀ j' ∈ Xs, ρ j = ρ j' → j = j'
  hρ3 : ∀ y ∈ Ys, ∃ x ∈ Xs, ρ x = y
  hh1 : ∀ y ∈ Ys, hy y ∈ R0 ∧ hy y ∉ T
  hh2 : ∀ y ∈ Ys, ∀ y' ∈ Ys, hy y = hy y' → y = y'
  hh3 : ∀ y ∈ Ys, φ (ehe (hy y)).1.1 (ehe (hy y)).1.2 = hy y ∧
    lab (ehe (hy y)).1.1 = a.AU 1 ∧ lab (ehe (hy y)).1.2 = a.AV 1
  hh4 : ∀ y ∈ Ys, ∀ v : W, (v ∈ VG ((RE K lab φ T col y).image fun r => r.1) ∨
    ∃ x ∈ Xs, ρ x = y ∧ v ∈ VG ((RE K lab φ T col x).image fun r => r.1)) → ¬ Cov K φ (hy y) v
section DesignLemmas
variable {W : Type} [Fintype W] {Δ : ℕ} {K : SimpleGraph W} {lab : W → Fin 4} {p' : Fin 4 → ℕ}
  {φ : W → W → Fin Δ} {M : Finset (Fin Δ)} {a : AuxD} {T : Finset (Fin Δ)} {col : Ue K lab Δ → ℕ}
lemma cov_ep (e : Rc K lab) (hφ : Col K φ) (b : Fin 2) : Cov K φ (φ e.1.1 e.1.2) (ep e b) := by
  fin_cases b
  · exact ⟨e.1.2, e.2.1, rfl⟩
  · exact ⟨e.1.1, e.2.1.symm, hφ.1 _ _ e.2.1.symm⟩
lemma reEnds_mod (hcol : ClassOK a K lab φ T col) (j : ℕ) (x : Fin 4) :
    reEnds K lab φ T col j x % 2 = auxEnds a T col j x % 2 := by
  have := hcol.ends a j x
  omega
end DesignLemmas
end StepXN
section StepXO
variable {W : Type} [Fintype W] {Δ : ℕ} {K : SimpleGraph W} {lab : W → Fin 4} {p' : Fin 4 → ℕ}
  {φ : W → W → Fin Δ} {M : Finset (Fin Δ)} {a : AuxD} {T : Finset (Fin Δ)} {col : Ue K lab Δ → ℕ}
theorem design (X : XData Δ K lab p' φ M) (hA : AuxOK a p') (hMT : M ⊆ T) (hT : T.card ≤ 34)
    (hcol : ClassOK a K lab φ T col) (R0 : Finset (Fin Δ)) (hR0M : Disjoint M R0) (dR : ℕ)
    (hcov : ∀ v, (R0.filter fun c => Cov K φ c v).card ≤ dR)
    (hnum : 8 * (2 * dR + 68) < (T ∪ R0).card)
    (d0 : Fin Δ) (Xs Ys : Finset ℕ) (ρ : ℕ → ℕ) (hy : ℕ → Fin Δ) (ehe : Fin Δ → Rc K lab)
    (D : DPre K lab φ a T col R0 Xs Ys ρ hy ehe) :
    ∃ (U : Finset ℕ) (dc : ℕ → Fin Δ) (br : ℕ → Option (Rc K lab)),
      APre K lab p' φ a T col R0 dR U dc br := by
  classical
  set Z0 := Zc a T col 0 with hZ0
  set Z1 := Zc a T col 1 with hZ1
  have hXs0 : ∀ j ∈ Xs, j ∈ Z0 ∧ j ∉ Z1 ∧ a.na = 2 := by
    intro j hj
    rw [D.hXs] at hj
    by_cases hn : a.na = 2
    · rw [if_pos hn, Finset.mem_sdiff] at hj; exact ⟨hj.1, hj.2, hn⟩
    · rw [if_neg hn] at hj; simp at hj
  have hYs1 : ∀ j ∈ Ys, j ∈ Z1 ∧ j ∉ Z0 ∧ a.na = 2 := by
    intro j hj
    rw [D.hYs] at hj
    by_cases hn : a.na = 2
    · rw [if_pos hn, Finset.mem_sdiff] at hj; exact ⟨hj.1, hj.2, hn⟩
    · rw [if_neg hn] at hj; simp at hj
  set dc : ℕ → Fin Δ := fun j => if j ∈ Z0 then kap d0 T col j else hy j with hdc
  set br : ℕ → Option (Rc K lab) := fun j => if j ∈ Xs then some (ehe (hy (ρ j))) else none with hbr
  have hdcZ : ∀ j ∈ Z0, dc j = kap d0 T col j := fun j hj => if_pos hj
  have hdcY : ∀ j, j ∉ Z0 → dc j = hy j := fun j hj => if_neg hj
  have hbrX : ∀ j ∈ Xs, br j = some (ehe (hy (ρ j))) := fun j hj => if_pos hj
  have hbrN : ∀ j, j ∉ Xs → br j = none := fun j hj => if_neg hj
  have hZ0ex : ∀ j ∈ Z0, ∃ c ∈ T, col (Sum.inr (c, (0 : Fin 2))) = j := by
    intro j hj
    rw [hZ0, mem_Zc] at hj
    exact hj.2
  have hkap : ∀ j ∈ Z0, kap d0 T col j ∈ T ∧ col (Sum.inr (kap d0 T col j, (0 : Fin 2))) = j :=
    fun j hj => kap_spec d0 (hZ0ex j hj)
  refine ⟨Z0 ∪ Ys, dc, br, ?_⟩
  have hU4 : ∀ j ∈ Z0 ∪ Ys, ∀ e, br j = some e → ∀ r ∈ RE K lab φ T col j, ∀ b b' : Fin 2, ep r b ≠ ep e b' := by
    intro j _ e he r hr b b' hrb
    have hjX : j ∈ Xs := by
      by_contra h; rw [hbrN j h] at he; exact absurd he (by simp)
    rw [hbrX j hjX] at he
    have he' := Option.some.inj he
    subst he'
    have hy1 := D.hρ1 j hjX
    have hc1 := cov_ep (ehe (hy (ρ j))) X.hφ b'
    rw [(D.hh3 (ρ j) hy1).1] at hc1
    have hv : ep r b ∈ VG ((RE K lab φ T col j).image fun r => r.1) :=
      mem_VG_Rj.2 ⟨r, hr, b, rfl⟩
    exact D.hh4 (ρ j) hy1 (ep r b) (Or.inr ⟨j, hjX, rfl, hv⟩) (hrb ▸ hc1)
  have hRjmatch := Rj_match' (U := Z0 ∪ Ys) (br := br) hcol hU4
  have hbrSome : ∀ j e, br j = some e → j ∈ Xs ∧ e = ehe (hy (ρ j)) := by
    intro j e he
    have hjX : j ∈ Xs := by
      by_contra h; rw [hbrN j h] at he; exact absurd he (by simp)
    rw [hbrX j hjX] at he
    exact ⟨hjX, (Option.some.inj he).symm⟩
  refine ⟨hT, hcol, hcov, ?_, ?_, ?_, ?_, hU4, ?_, ?_, ?_, ?_, hnum⟩
  ·
    intro j hj j' hj' h
    rw [Finset.mem_union] at hj hj'
    by_cases h1 : j ∈ Z0 <;> by_cases h2 : j' ∈ Z0
    · rw [hdcZ j h1, hdcZ j' h2] at h
      rw [← (hkap j h1).2, ← (hkap j' h2).2, h]
    · have hj'Y : j' ∈ Ys := hj'.resolve_left h2
      rw [hdcZ j h1, hdcY j' h2] at h
      exact absurd ((hkap j h1).1) (fun hT' => (D.hh1 j' hj'Y).2 (h ▸ hT'))
    · have hjY : j ∈ Ys := hj.resolve_left h1
      rw [hdcY j h1, hdcZ j' h2] at h
      exact absurd ((hkap j' h2).1) (fun hT' => (D.hh1 j hjY).2 (h ▸ hT'))
    · have hjY : j ∈ Ys := hj.resolve_left h1
      have hj'Y : j' ∈ Ys := hj'.resolve_left h2
      rw [hdcY j h1, hdcY j' h2] at h
      exact D.hh2 j hjY j' hj'Y h
  ·
    intro j hj
    rw [Finset.mem_union] at hj
    by_cases h1 : j ∈ Z0
    · rw [hdcZ j h1]; exact Finset.mem_union_left _ (hkap j h1).1
    · rw [hdcY j h1]; exact Finset.mem_union_right _ (D.hh1 j (hj.resolve_left h1)).1
  ·
    intro j _ e he
    obtain ⟨hjX, rfl⟩ := hbrSome j e he
    have hy1 := D.hρ1 j hjX
    rw [(D.hh3 _ hy1).1]
    exact D.hh1 _ hy1
  ·
    intro j _ j' _ e he he'
    obtain ⟨hjX, h1⟩ := hbrSome j e he
    obtain ⟨hj'X, h2⟩ := hbrSome j' e he'
    have hy1 := D.hρ1 j hjX
    have hy2 := D.hρ1 j' hj'X
    have hc : hy (ρ j) = hy (ρ j') := by
      rw [← (D.hh3 _ hy1).1, ← (D.hh3 _ hy2).1, ← h1, ← h2]
    exact D.hρ2 j hjX j' hj'X (D.hh2 _ hy1 _ hy2 hc)
  ·
    intro j hj v hv hcovJ
    rw [Finset.mem_union] at hj
    by_cases h1 : j ∈ Z0
    · rw [hdcZ j h1] at hcovJ
      exact ((cov_J0 X.hφ T _ _ v).1 hcovJ).2.1 (hkap j h1).1
    · have hjY : j ∈ Ys := hj.resolve_left h1
      rw [hdcY j h1] at hcovJ
      have hjX : j ∉ Xs := fun h => h1 (hXs0 j h).1
      have hRj : Rj K lab φ T col (Z0 ∪ Ys) br j = RE K lab φ T col j := by
        unfold Rj; rw [hbrN j hjX]; simp
      rw [hRj] at hv
      exact D.hh4 j hjY v (Or.inl hv) ((cov_J0 X.hφ T _ _ v).1 hcovJ).1
  ·
    intro j hj i
    have hends := ends_Rj' (hRjmatch j) (fun v => lab v = i)
    have hpar := auxd_parity a hA i
    have hmod := reEnds_mod hcol j i
    rw [Finset.mem_union] at hj
    by_cases h1 : j ∈ Z0
    · rw [hdcZ j h1]
      have hkT := (hkap j h1).1
      rw [cnt_J0_T X.hφ _ hkT]
      by_cases hjX : j ∈ Xs
      ·
        obtain ⟨_, hnj1, hn2⟩ := hXs0 j hjX
        have hy1 := D.hρ1 j hjX
        obtain ⟨hec, hl1, hl2⟩ := D.hh3 _ hy1
        have hRj : Rj K lab φ T col (Z0 ∪ Ys) br j = RE K lab φ T col j ∪ {ehe (hy (ρ j))} := by
          unfold Rj
          rw [if_pos (Finset.mem_union.2 hj), hbrX j hjX]
          simp
        have hdisjE : Disjoint (RE K lab φ T col j) {ehe (hy (ρ j))} := by
          rw [Finset.disjoint_singleton_right, mem_RE]
          intro h
          rw [hec] at h
          exact (D.hh1 _ hy1).2 h.1
        rw [hends, hRj, Finset.sum_union hdisjE, Finset.sum_singleton, hl1, hl2]
        have haux : auxEnds a T col j i = tcon a 0 i := by
          rw [auxEnds_eq]
          have e0 : 0 < a.na ∧ auxIn T col 0 j := (mem_Zc a).1 h1
          have e1 : ¬ (1 < a.na ∧ auxIn T col 1 j) := fun h => hnj1 ((mem_Zc a).2 h)
          rw [if_pos e0, if_neg e1]; rfl
        have hd := auxd_eq a i
        have hd' : auxd a i = tcon a 0 i + tcon a 1 i := by
          rw [hd, if_pos (by omega : 0 < a.na), if_pos (by omega : 1 < a.na)]
        rw [haux] at hmod
        show (reEnds K lab φ T col j i + ((if a.AU 1 = i then 1 else 0) + (if a.AV 1 = i then 1 else 0)) + 0 + p' i) % 2 = 0
        have : ((if a.AU 1 = i then 1 else 0) + (if a.AV 1 = i then 1 else 0)) = tcon a 1 i := rfl
        omega
      ·
        have hRj : Rj K lab φ T col (Z0 ∪ Ys) br j = RE K lab φ T col j := by
          unfold Rj; rw [hbrN j hjX]; simp
        have haux : auxEnds a T col j i = auxd a i := by
          rw [auxEnds_eq, auxd_eq]
          have e0 : 0 < a.na ∧ auxIn T col 0 j := (mem_Zc a).1 h1
          rw [if_pos e0, if_pos e0.1]
          by_cases hn2 : 1 < a.na
          · have hn : a.na = 2 := by have := a.hna; omega
            have e1 : 1 < a.na ∧ auxIn T col 1 j := by
              refine ⟨hn2, ?_⟩
              by_contra hno
              apply hjX
              rw [D.hXs, if_pos hn, Finset.mem_sdiff]
              exact ⟨h1, fun h => hno ((mem_Zc a).1 h).2⟩
            rw [if_pos e1, if_pos hn2]; rfl
          · have e1 : ¬ (1 < a.na ∧ auxIn T col 1 j) := fun h => hn2 h.1
            rw [if_neg e1, if_neg hn2]; rfl
        rw [haux] at hmod
        rw [hends, hRj]
        show (reEnds K lab φ T col j i + 0 + p' i) % 2 = 0
        have := auxd_parity a hA i
        omega
    ·
      have hjY : j ∈ Ys := hj.resolve_left h1
      obtain ⟨hj1, _, hn2⟩ := hYs1 j hjY
      have hjX : j ∉ Xs := fun h => h1 (hXs0 j h).1
      rw [hdcY j h1]
      have hRj : Rj K lab φ T col (Z0 ∪ Ys) br j = RE K lab φ T col j := by
        unfold Rj; rw [hbrN j hjX]; simp
      have haux : auxEnds a T col j i = tcon a 1 i := by
        rw [auxEnds_eq]
        have e0 : ¬ (0 < a.na ∧ auxIn T col 0 j) := fun h => h1 ((mem_Zc a).2 h)
        have e1 : 1 < a.na ∧ auxIn T col 1 j := (mem_Zc a).1 hj1
        rw [if_neg e0, if_pos e1]; simp; rfl
      rw [haux] at hmod
      obtain ⟨x, hxX, hxρ⟩ := D.hρ3 j hjY
      obtain ⟨hec, hl1, hl2⟩ := D.hh3 j hjY
      have heB : ehe (hy j) ∈ Bset (Z0 ∪ Ys) br := by
        refine Finset.mem_biUnion.2 ⟨x, Finset.mem_union_left _ (hXs0 x hxX).1, ?_⟩
        rw [hbrX x hxX, hxρ]
        simp
      have hBu : ∀ r ∈ Bset (Z0 ∪ Ys) br, φ r.1.1 r.1.2 = hy j → r = ehe (hy j) := by
        intro r hr hrc
        obtain ⟨x', hx', hb⟩ := Finset.mem_biUnion.1 hr
        obtain ⟨hx'X, rfl⟩ := hbrSome x' r (Option.mem_toFinset.1 hb)
        have hy1 := D.hρ1 x' hx'X
        rw [(D.hh3 _ hy1).1] at hrc
        have := D.hh2 _ hy1 _ hjY hrc
        rw [this]
      have hone := cnt_J0_one X.hφ (Bset (Z0 ∪ Ys) br) (D.hh1 j hjY).2 _ heB hec hBu (fun v => lab v = i)
      have hgood := X.hgood (hy j) (fun h => Finset.disjoint_left.1 hR0M h (D.hh1 j hjY).1) i
      rw [hends, hRj]
      show (reEnds K lab φ T col j i + cnt (J0 K φ T (Bset (Z0 ∪ Ys) br)) φ (hy j) (fun v => lab v = i) + p' i) % 2 = 0
      simp only [hl1, hl2] at hone
      have : ((if a.AU 1 = i then 1 else 0) + (if a.AV 1 = i then 1 else 0)) = tcon a 1 i := rfl
      omega
  ·
    intro c hc i
    by_cases hcT : c ∈ T
    · have hna0 : a.na = 0 := by
        by_contra hn
        have h0 : 0 < a.na := Nat.pos_of_ne_zero hn
        have hmem : col (Sum.inr (c, (0 : Fin 2))) ∈ Z0 := (mem_Zc a).2 ⟨h0, c, hcT, rfl⟩
        apply hc _ (Finset.mem_union_left _ hmem)
        rw [hdcZ _ hmem]
        exact kap_surj a d0 hcT hcol rfl h0
      rw [cnt_J0_T X.hφ _ hcT]
      have h1 := auxd_parity a hA i
      rw [auxd_eq a i] at h1
      simp [hna0] at h1
      omega
    · have hcM : c ∉ M := fun h => hcT (hMT h)
      have h1 := X.hgood c hcM i
      have hB : ∀ r ∈ Bset (Z0 ∪ Ys) br, φ r.1.1 r.1.2 ≠ c := by
        intro r hr hrc
        obtain ⟨j, hj, hb⟩ := Finset.mem_biUnion.1 hr
        obtain ⟨hjX, rfl⟩ := hbrSome j r (Option.mem_toFinset.1 hb)
        have hy1 := D.hρ1 j hjX
        have hdcρ : dc (ρ j) = hy (ρ j) := hdcY _ (hYs1 _ hy1).2.1
        apply hc (ρ j) (Finset.mem_union_right _ hy1)
        rw [hdcρ, ← (D.hh3 _ hy1).1]
        exact hrc
      rw [cnt_J0_noB X.hφ _ hcT hB]
      exact h1
  ·
    intro j hj i
    have hjZ0 : j ∉ Z0 := fun h => hj (Finset.mem_union_left _ h)
    have hjZ1 : j ∉ Z1 := by
      intro h
      have hn : 1 < a.na := ((mem_Zc a).1 h).1
      have hn2 : a.na = 2 := by have := a.hna; omega
      apply hj
      apply Finset.mem_union_right
      rw [D.hYs, if_pos hn2, Finset.mem_sdiff]
      exact ⟨h, hjZ0⟩
    have h0 : auxEnds a T col j i = 0 := by
      rw [auxEnds_eq]
      have e0 : ¬ (0 < a.na ∧ auxIn T col 0 j) := fun h => hjZ0 ((mem_Zc a).2 h)
      have e1 : ¬ (1 < a.na ∧ auxIn T col 1 j) := fun h => hjZ1 ((mem_Zc a).2 h)
      rw [if_neg e0, if_neg e1]
    have := reEnds_mod hcol j i
    rw [h0] at this
    omega
end StepXO
section StepXP
variable {W : Type} [Fintype W] {Δ : ℕ}
def aux0 : AuxD := ⟨0, by omega, fun _ => 0, fun _ => 1, fun _ => by decide⟩
def aux1 (i j : Fin 4) (h : i ≠ j) : AuxD :=
  ⟨1, by omega, fun s => if s = 0 then i else 0, fun s => if s = 0 then j else 1, fun s => by
    by_cases hs : s = 0
    · simp [hs, h]
    · simp [hs]⟩
def aux2 (u v : Fin 4) (m : Fin 4) (huv : u ≠ v) (hm : (0 : Fin 4) ≠ m) : AuxD :=
  ⟨2, le_refl _, fun s => if s = 0 then u else 0, fun s => if s = 0 then v else m, fun s => by
    by_cases hs : s = 0
    · simp [hs, huv]
    · simp [hs, hm]⟩
lemma auxOK0 (p' : Fin 4 → ℕ) (h : ∀ i, p' i % 2 = 0) : AuxOK aux0 p' := by
  intro x
  have := h x
  simp [auxd, aux0, this]
lemma auxOK1 (p' : Fin 4 → ℕ) (i j : Fin 4) (hij : i ≠ j) (h : ∀ x, p' x % 2 = 1 ↔ (x = i ∨ x = j)) :
    AuxOK (aux1 i j hij) p' := by
  intro x
  have := h x
  unfold auxd
  rw [Fin.sum_univ_two]
  simp only [aux1, Fin.val_zero, Fin.val_one]
  by_cases hx : p' x % 2 = 1
  · rw [if_pos hx]
    have := this.1 hx
    rcases this with rfl | rfl <;> simp [hij, hij.symm]
  · rw [if_neg hx]
    have h1 : ¬ (x = i ∨ x = j) := fun h' => hx (this.2 h')
    push Not at h1
    simp [h1.1.symm, h1.2.symm]
lemma auxOK2 (p' : Fin 4 → ℕ) (u v m : Fin 4) (huv : u ≠ v) (hm : (0 : Fin 4) ≠ m)
    (h : ∀ x, x = u ∨ x = v ∨ x = 0 ∨ x = m) (hdist : u ≠ 0 ∧ u ≠ m ∧ v ≠ 0 ∧ v ≠ m)
    (hodd : ∀ i, p' i % 2 = 1) : AuxOK (aux2 u v m huv hm) p' := by
  intro x
  rw [if_pos (hodd x)]
  unfold auxd
  rw [Fin.sum_univ_two]
  simp only [aux2, Fin.val_zero, Fin.val_one]
  obtain ⟨h1, h2, h3, h4⟩ := hdist
  rcases h x with rfl | rfl | rfl | rfl <;> simp [huv, hm, h1, h2, h3, h4, h1.symm, h2.symm, h3.symm, h4.symm, huv.symm, hm.symm]
lemma exists_aux2 : ∀ m : Fin 4, m ≠ 0 → ∃ u v : Fin 4, u ≠ v ∧ u ≠ 0 ∧ u ≠ m ∧ v ≠ 0 ∧ v ≠ m ∧
    ∀ x, x = u ∨ x = v ∨ x = 0 ∨ x = m := by decide
lemma exists_aux (p' : Fin 4 → ℕ) (hev : (∑ i, p' i) % 2 = 0) :
    (∃ a : AuxD, a.na ≤ 1 ∧ AuxOK a p') ∨ (∀ i, p' i % 2 = 1) := by
  classical
  set O : Finset (Fin 4) := Finset.univ.filter (fun i => p' i % 2 = 1) with hO
  have hcard : O.card % 2 = 0 := by
    have h1 : O.card = ∑ i : Fin 4, (if p' i % 2 = 1 then 1 else 0) := by
      rw [hO, Finset.card_filter]
    have h2 : (∑ i, p' i) % 2 = (∑ i : Fin 4, (p' i % 2)) % 2 := by
      rw [Finset.sum_nat_mod]
    have h3 : ∀ i : Fin 4, p' i % 2 = if p' i % 2 = 1 then 1 else 0 := by
      intro i; by_cases h : p' i % 2 = 1 <;> simp [h] <;> omega
    rw [h1]
    rw [Finset.sum_congr rfl (fun i _ => h3 i)] at h2
    omega
  have hle : O.card ≤ 4 := by
    have := Finset.card_le_univ O
    simpa using this
  have hmem : ∀ x, x ∈ O ↔ p' x % 2 = 1 := by intro x; simp [hO]
  have hc : O.card = 0 ∨ O.card = 2 ∨ O.card = 4 := by omega
  rcases hc with h0 | h2 | h4
  · left
    refine ⟨aux0, by simp [aux0], auxOK0 p' ?_⟩
    intro i
    have := (hmem i)
    rw [Finset.card_eq_zero] at h0
    rw [h0] at this
    simp at this
    omega
  · left
    obtain ⟨i, j, hij, hOij⟩ := Finset.card_eq_two.1 h2
    refine ⟨aux1 i j hij, by simp [aux1], auxOK1 p' i j hij ?_⟩
    intro x
    rw [← hmem x, hOij]
    simp
  · right
    intro i
    have : O = Finset.univ := by
      apply Finset.eq_univ_of_card
      simpa using h4
    exact (hmem i).1 (by rw [this]; exact Finset.mem_univ _)
end StepXP
section StepXQ
variable {W : Type} [Fintype W] {Δ : ℕ}
lemma exists_sdr {ι α : Type*} [DecidableEq ι] [DecidableEq α] (d0 : α) (s : Finset ι) (A : ι → Finset α)
    (h : ∀ i ∈ s, s.card < (A i).card) :
    ∃ f : ι → α, (∀ i ∈ s, f i ∈ A i) ∧ ∀ i ∈ s, ∀ j ∈ s, f i = f j → i = j := by
  have : Nonempty α := ⟨d0⟩
  obtain ⟨f, h1, h2⟩ := greedy_choice s A (· ≠ ·) (fun _ _ h => h.symm)
    fun i hi => (Finset.card_filter_le _ _).trans_lt (h i hi)
  exact ⟨f, h1, fun i hi j hj he => by_contra fun hne => h2 i hi j hj hne hne he⟩
end StepXQ
section StepXR
variable {W : Type} [Fintype W] {Δ : ℕ} {K : SimpleGraph W} {lab : W → Fin 4} {p' : Fin 4 → ℕ}
  {φ : W → W → Fin Δ} {M : Finset (Fin Δ)} {a : AuxD} {T : Finset (Fin Δ)} {col : Ue K lab Δ → ℕ}
lemma RE_card_le (hcol : ClassOK a K lab φ T col) (j : ℕ) : (RE K lab φ T col j).card ≤ 4 := by
  classical
  have h2 : ∑ i : Fin 4, reEnds K lab φ T col j i = 2 * (RE K lab φ T col j).card := by
    unfold reEnds
    rw [Finset.sum_comm]
    have : ∀ e : Rc K lab, ∑ i : Fin 4, ((if lab e.1.1 = i then 1 else 0) + (if lab e.1.2 = i then 1 else 0)) = 2 := by
      intro e
      rw [Finset.sum_add_distrib]
      simp
    rw [Finset.sum_congr rfl (fun e _ => this e)]
    simp [mul_comm]
  have h3 : ∀ i, reEnds K lab φ T col j i ≤ 2 := by
    intro i
    have := hcol.ends a j i
    omega
  have h4 := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => h3 i)
  simp at h4
  omega
lemma RE_VG_card (hcol : ClassOK a K lab φ T col) (j : ℕ) :
    (VG ((RE K lab φ T col j).image (fun r => r.1))).card ≤ 8 := by
  classical
  have hm : RMatch (RE K lab φ T col j) := fun r hr r' hr' hne b b' => hcol.match_ a hr hr' hne b b'
  have h1 := ends_Rj' hm (fun _ => True)
  simp only [Finset.filter_true_of_mem (fun _ _ => trivial), if_true] at h1
  rw [h1, Finset.sum_const, smul_eq_mul]
  have := RE_card_le hcol j
  omega
section Helpers
variable {W : Type} [Fintype W] {Δ : ℕ} {K : SimpleGraph W} {lab : W → Fin 4} {p' : Fin 4 → ℕ}
  {φ : W → W → Fin Δ} {M : Finset (Fin Δ)} {a : AuxD} {T : Finset (Fin Δ)} {col : Ue K lab Δ → ℕ}
theorem exists_helpers (hcol : ClassOK a K lab φ T col) (hT : T.card ≤ 34) (hna2 : a.na = 2)
    (R0 : Finset (Fin Δ)) (dR : ℕ) (hcov : ∀ v, (R0.filter fun c => Cov K φ c v).card ≤ dR)
    (Hp : Finset (Fin Δ))
    (hHp : ∀ h ∈ Hp, h ∈ R0 ∧ h ∉ T ∧ ∃ r : Rc K lab, φ r.1.1 r.1.2 = h ∧ lab r.1.1 = a.AU 1 ∧ lab r.1.2 = a.AV 1)
    (hHpc : 16 * dR + 34 < Hp.card) (d0 : Fin Δ) (r0 : Rc K lab) :
    ∃ (Xs Ys : Finset ℕ) (ρ : ℕ → ℕ) (hy : ℕ → Fin Δ) (ehe : Fin Δ → Rc K lab),
      DPre K lab φ a T col R0 Xs Ys ρ hy ehe := by
  classical
  set Z0 := Zc a T col 0 with hZ0
  set Z1 := Zc a T col 1 with hZ1
  have h0 : (0 : Fin 2).val < a.na := by rw [hna2]; decide
  have h1 : (1 : Fin 2).val < a.na := by rw [hna2]; decide
  have hZ0c : Z0.card = T.card := Zc_card a hcol h0
  have hZ1c : Z1.card = T.card := Zc_card a hcol h1
  set Xs := Z0 \ Z1 with hXs
  set Ys := Z1 \ Z0 with hYs
  have hcard : Xs.card = Ys.card := by
    have e1 : Xs.card + (Z0 ∩ Z1).card = Z0.card := Finset.card_sdiff_add_card_inter Z0 Z1
    have e2 : Ys.card + (Z0 ∩ Z1).card = Z1.card := by
      rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter Z1 Z0
    omega
  let e : Xs ≃ Ys := Finset.equivOfCardEq hcard
  let ρ : ℕ → ℕ := fun j => if h : j ∈ Xs then (e ⟨j, h⟩ : ℕ) else 0
  have hρ1 : ∀ j ∈ Xs, ρ j ∈ Ys := by
    intro j hj
    simp only [ρ, dif_pos hj]
    exact (e ⟨j, hj⟩).2
  have hρ2 : ∀ j ∈ Xs, ∀ j' ∈ Xs, ρ j = ρ j' → j = j' := by
    intro j hj j' hj' h
    simp only [ρ, dif_pos hj, dif_pos hj'] at h
    have := e.injective (Subtype.ext h)
    simpa using this
  have hρ3 : ∀ y ∈ Ys, ∃ x ∈ Xs, ρ x = y := by
    intro y hy
    refine ⟨(e.symm ⟨y, hy⟩ : ℕ), (e.symm ⟨y, hy⟩).2, ?_⟩
    simp only [ρ, dif_pos (e.symm ⟨y, hy⟩).2]
    simp
  let forbV : ℕ → Finset W := fun y =>
    VG ((RE K lab φ T col y).image fun r => r.1) ∪
      (Xs.filter (fun x => ρ x = y)).biUnion (fun x => VG ((RE K lab φ T col x).image fun r => r.1))
  have hforb : ∀ y ∈ Ys, (forbV y).card ≤ 16 := by
    intro y hy
    refine (Finset.card_union_le _ _).trans ?_
    have h1 := RE_VG_card hcol y
    have h2 : ((Xs.filter (fun x => ρ x = y)).biUnion
        (fun x => VG ((RE K lab φ T col x).image fun r => r.1))).card ≤ 8 := by
      have hf : (Xs.filter (fun x => ρ x = y)).card ≤ 1 := by
        apply Finset.card_le_one.2
        intro x hx x' hx'
        rw [Finset.mem_filter] at hx hx'
        exact hρ2 x hx.1 x' hx'.1 (hx.2.trans hx'.2.symm)
      calc _ ≤ ∑ x ∈ Xs.filter (fun x => ρ x = y), (VG ((RE K lab φ T col x).image fun r => r.1)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ x ∈ Xs.filter (fun x => ρ x = y), 8 := Finset.sum_le_sum fun x _ => RE_VG_card hcol x
        _ = (Xs.filter (fun x => ρ x = y)).card * 8 := by simp
        _ ≤ 8 := by omega
    omega
  let Allowed : ℕ → Finset (Fin Δ) := fun y => Hp.filter (fun h => ∀ v ∈ forbV y, ¬ Cov K φ h v)
  have hAllowed : ∀ y ∈ Ys, Ys.card < (Allowed y).card := by
    intro y hy
    have hYc : Ys.card ≤ 34 := by
      calc Ys.card ≤ Z1.card := Finset.card_le_card Finset.sdiff_subset
        _ = T.card := hZ1c
        _ ≤ 34 := hT
    have hsub : Hp ⊆ Allowed y ∪ (forbV y).biUnion (fun v => R0.filter (fun c => Cov K φ c v)) := by
      intro h hh
      by_cases hall : ∀ v ∈ forbV y, ¬ Cov K φ h v
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hh, hall⟩)
      · push Not at hall
        obtain ⟨v, hv, hc⟩ := hall
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨v, hv, Finset.mem_filter.2 ⟨(hHp h hh).1, hc⟩⟩)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (Allowed y) ((forbV y).biUnion (fun v => R0.filter (fun c => Cov K φ c v)))
    have h3 : ((forbV y).biUnion (fun v => R0.filter (fun c => Cov K φ c v))).card ≤ 16 * dR := by
      calc _ ≤ ∑ v ∈ forbV y, (R0.filter (fun c => Cov K φ c v)).card := Finset.card_biUnion_le
        _ ≤ ∑ v ∈ forbV y, dR := Finset.sum_le_sum fun v _ => hcov v
        _ = (forbV y).card * dR := by simp
        _ ≤ 16 * dR := Nat.mul_le_mul_right _ (hforb y hy)
    omega
  obtain ⟨hy, hyA, hyinj⟩ := exists_sdr d0 Ys Allowed hAllowed
  let ehe : Fin Δ → Rc K lab := fun h =>
    if hh : ∃ r : Rc K lab, φ r.1.1 r.1.2 = h ∧ lab r.1.1 = a.AU 1 ∧ lab r.1.2 = a.AV 1 then hh.choose else r0
  refine ⟨Xs, Ys, ρ, hy, ehe, ?_⟩
  refine ⟨by rw [if_pos hna2], by rw [if_pos hna2], hρ1, hρ2, hρ3, ?_, hyinj, ?_, ?_⟩
  · intro y hy'
    have := (Finset.mem_filter.1 (hyA y hy')).1
    exact ⟨(hHp _ this).1, (hHp _ this).2.1⟩
  · intro y hy'
    have := (Finset.mem_filter.1 (hyA y hy')).1
    have hex := (hHp _ this).2.2
    simp only [ehe, dif_pos hex]
    exact hex.choose_spec
  · intro y hy' v hv
    have := (Finset.mem_filter.1 (hyA y hy')).2
    apply this v _
    rcases hv with hv | ⟨x, hx, hxy, hv⟩
    · exact Finset.mem_union_left _ hv
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x, Finset.mem_filter.2 ⟨hx, hxy⟩, hv⟩)
end Helpers
end StepXR
section StepXS
variable {W : Type} [Fintype W] {Δ : ℕ} {K : SimpleGraph W} {lab : W → Fin 4} {p' : Fin 4 → ℕ}
  {φ : W → W → Fin Δ} {M : Finset (Fin Δ)}
theorem core_aux (hC5 : C5H) (X : XData Δ K lab p' φ M) (R0 : Finset (Fin Δ)) (hMR0 : Disjoint M R0)
    (a : AuxD) (hA : AuxOK a p') (d0 : Fin Δ) (r0 : Rc K lab) (dR : ℕ)
    (hcov : ∀ v, (R0.filter fun c => Cov K φ c v).card ≤ dR)
    (hnum : 8 * (2 * dR + 68) < R0.card)
    (hpool : a.na = 2 → ∃ Hp : Finset (Fin Δ),
      (∀ h ∈ Hp, h ∈ R0 ∧ ∃ r : Rc K lab, φ r.1.1 r.1.2 = h ∧ lab r.1.1 = a.AU 1 ∧ lab r.1.2 = a.AV 1) ∧
      16 * dR + 34 + 34 < Hp.card) :
    ∃ (φ' : W → W → Fin Δ) (T : Finset (Fin Δ)), T.card ≤ 34 ∧ Col K φ' ∧
      (∀ x y, K.Adj x y → (φ' x y ∈ T ∪ R0 ↔ φ x y ∈ T ∪ R0)) ∧
      (∀ x y, K.Adj x y → φ x y ∉ T ∪ R0 → φ' x y = φ x y) ∧
      ∀ (c : Fin Δ) (i : Fin 4), (cnt K φ' c (fun v => lab v = i) + p' i) % 2 = 0 := by
  classical
  set T := Tset a K lab φ M with hTdef
  have hT : T.card ≤ 34 := Tset_card a X.hMc
  have hMT : M ⊆ T := M_sub_Tset a
  obtain ⟨col, hdeg, hpart⟩ := exists_classes a hC5 hA X
  have hcol : ClassOK a K lab φ T col := ⟨hdeg, hpart⟩
  have hnum' : 8 * (2 * dR + 68) < (T ∪ R0).card :=
    lt_of_lt_of_le hnum (Finset.card_le_card Finset.subset_union_right)
  have hD : ∃ (Xs Ys : Finset ℕ) (ρ : ℕ → ℕ) (hy : ℕ → Fin Δ) (ehe : Fin Δ → Rc K lab),
      DPre K lab φ a T col R0 Xs Ys ρ hy ehe := by
    by_cases hna2 : a.na = 2
    · obtain ⟨Hp, hHp, hHpc⟩ := hpool hna2
      refine exists_helpers hcol hT hna2 R0 dR hcov (Hp.filter (· ∉ T)) ?_ ?_ d0 r0
      · intro h hh
        rw [Finset.mem_filter] at hh
        exact ⟨(hHp h hh.1).1, hh.2, (hHp h hh.1).2⟩
      · have : Hp.card ≤ (Hp.filter (· ∉ T)).card + T.card := by
          have := Finset.card_filter_add_card_filter_not (s := Hp) (fun h => h ∉ T)
          have h2 : (Hp.filter (fun h => ¬ (h ∉ T))).card ≤ T.card := by
            apply Finset.card_le_card
            intro h hh
            rw [Finset.mem_filter] at hh
            by_contra hn; exact hh.2 hn
          omega
        omega
    · refine ⟨∅, ∅, id, fun _ => d0, fun _ => r0, ?_⟩
      refine ⟨by rw [if_neg hna2], by rw [if_neg hna2], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  obtain ⟨Xs, Ys, ρ, hy, ehe, hD⟩ := hD
  obtain ⟨U, dc, br, P⟩ := design X hA hMT hT hcol R0 hMR0 dR hcov hnum' d0 Xs Ys ρ hy ehe hD
  obtain ⟨φ', h1, h2, h3, h4⟩ := assemble_main X.hφ X.hcr P
  exact ⟨φ', T, hT, h1, h2, h3, h4⟩
end StepXS
section StepXT
lemma lamSize_Delta {Δ : ℕ} (hΔ : 2 ^ 51 ≤ Δ) : (10 : ℝ) ^ 9 ≤ lamSize * Δ := by
  unfold lamSize
  have h1 : ((2 ^ 51 : ℕ) : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have h2 : (10 : ℝ) ^ 9 * 2 ^ 21 ≤ ((2 ^ 51 : ℕ) : ℝ) := by norm_num
  have hpos : (0 : ℝ) < 2 ^ 21 := by positivity
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hpos]
  linarith
lemma alpha_lamSize : alpha * 2 ^ 12 ≤ lamSize := by
  unfold alpha lamSize
  norm_num
end StepXT
section StepXU
variable {W : Type} [Fintype W] {Δ : ℕ} {K : SimpleGraph W} {lab : W → Fin 4} {p' : Fin 4 → ℕ}
  {φ : W → W → Fin Δ} {M : Finset (Fin Δ)}
lemma exists_edge_at_zero (X : XData Δ K lab p' φ M) (hodd : ∀ i, p' i % 2 = 1) {R0 : Finset (Fin Δ)}
    (hMR0 : Disjoint M R0) {h : Fin Δ} (hh : h ∈ R0) :
    ∃ r : Rc K lab, φ r.1.1 r.1.2 = h ∧ lab r.1.1 = 0 := by
  classical
  have hM : h ∉ M := fun hm => Finset.disjoint_left.1 hMR0 hm hh
  have h1 := X.hgood h hM 0
  have h2 := hodd 0
  have hne : (cnt K φ h (fun v => lab v = 0)) ≠ 0 := by omega
  obtain ⟨v, hv1, w, hw, hwc⟩ : ∃ v, lab v = 0 ∧ Cov K φ h v := by
    unfold cnt at hne
    obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero hne
    exact ⟨v, hv.1, hv.2⟩
  have hl : lab w ≠ 0 := fun hh0 => X.hcr v w hw (by rw [hv1, hh0])
  have hlt : lab v < lab w := by rw [hv1]; exact Fin.pos_iff_ne_zero.2 hl
  exact ⟨⟨(v, w), hw, hlt⟩, hwc, hv1⟩
lemma pigeon_block (X : XData Δ K lab p' φ M) (hodd : ∀ i, p' i % 2 = 1) (R0 : Finset (Fin Δ))
    (hMR0 : Disjoint M R0) :
    ∃ m : Fin 4, m ≠ 0 ∧ R0.card / 3 ≤
      (R0.filter (fun h => ∃ r : Rc K lab, φ r.1.1 r.1.2 = h ∧ lab r.1.1 = 0 ∧ lab r.1.2 = m)).card := by
  classical
  let blk : Fin Δ → Fin 4 := fun h =>
    if hh : ∃ r : Rc K lab, φ r.1.1 r.1.2 = h ∧ lab r.1.1 = 0 then lab hh.choose.1.2 else 0
  have hblk : ∀ h ∈ R0, ∃ r : Rc K lab, φ r.1.1 r.1.2 = h ∧ lab r.1.1 = 0 ∧ lab r.1.2 = blk h := by
    intro h hh
    have hex := exists_edge_at_zero X hodd hMR0 hh
    simp only [blk, dif_pos hex]
    exact ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2, rfl⟩
  have hmaps : ∀ h ∈ R0, blk h ∈ ({1, 2, 3} : Finset (Fin 4)) := by
    intro h hh
    obtain ⟨r, _, h1, h2⟩ := hblk h hh
    have : lab r.1.1 < lab r.1.2 := r.2.2
    rw [h1, h2] at this
    have hne : blk h ≠ 0 := by
      intro h0; rw [h0] at this; exact lt_irrefl _ this
    revert hne
    generalize blk h = x
    revert x
    decide
  obtain ⟨m, hm, hcard⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to hmaps
    (by decide : ({1, 2, 3} : Finset (Fin 4)).Nonempty) (n := R0.card / 3)
    (by simp; omega)
  refine ⟨m, ?_, le_trans hcard (Finset.card_le_card ?_)⟩
  · intro h0; rw [h0] at hm; simp at hm
  · intro h hh
    rw [Finset.mem_filter] at hh ⊢
    obtain ⟨r, h1, h2, h3⟩ := hblk h hh.1
    exact ⟨hh.1, r, h1, h2, h3.trans hh.2⟩
lemma core_empty (X : XData Δ K lab p' φ M) (hΔpos : 0 < Δ) (R0 : Finset (Fin Δ))
    (hne : IsEmpty (Rc K lab)) :
    ∃ (φ' : W → W → Fin Δ) (T : Finset (Fin Δ)), T.card ≤ 34 ∧ Col K φ' ∧
      (∀ x y, K.Adj x y → (φ' x y ∈ T ∪ R0 ↔ φ x y ∈ T ∪ R0)) ∧
      (∀ x y, K.Adj x y → φ x y ∉ T ∪ R0 → φ' x y = φ x y) ∧
      ∀ (c : Fin Δ) (i : Fin 4), (cnt K φ' c (fun v => lab v = i) + p' i) % 2 = 0 := by
  classical
  have hno : ∀ x y, ¬ K.Adj x y := by
    intro x y h
    rcases lt_or_gt_of_ne (X.hcr x y h) with hlt | hlt
    · exact hne.false ⟨(x, y), h, hlt⟩
    · exact hne.false ⟨(y, x), h.symm, hlt⟩
  have hcnt : ∀ c (q : W → Prop), cnt K φ c q = 0 := by
    intro c q
    unfold cnt
    rw [Set.ncard_eq_zero (Set.toFinite _)]
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, w, hw, _⟩
    exact hno _ _ hw
  refine ⟨φ, ∅, by simp, X.hφ, fun x y _ => Iff.rfl, fun _ _ _ _ => rfl, ?_⟩
  intro c i
  rw [hcnt]
  have h := X.hcut {i}
  obtain ⟨h1, _⟩ := h
  by_contra hodd
  have hodd' : ((∑ j ∈ ({i} : Finset (Fin 4)), p' j) % 2 = 1) := by simpa using (by omega : p' i % 2 = 1)
  have := h1 hodd'
  have hB : {x : W × W | K.Adj x.1 x.2 ∧ lab x.1 ∈ ({i} : Finset (Fin 4)) ∧ lab x.2 ∉ ({i} : Finset (Fin 4))}.ncard = 0 := by
    rw [Set.ncard_eq_zero (Set.toFinite _)]
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    exact fun h => hno _ _ h.1
  omega
end StepXU
section StepXV
variable {W : Type} [Fintype W] {Δ : ℕ}
theorem coreX (hC5 : C5H) (hΔ : 2 ^ 51 ≤ Δ) (K : SimpleGraph W) (lab : W → Fin 4) (p' : Fin 4 → ℕ)
    (φ : W → W → Fin Δ) (M R0 : Finset (Fin Δ)) (hX : XHyp Δ K lab p' φ M R0)
    (hcr : ∀ x y, K.Adj x y → lab x ≠ lab y) :
    ∃ (φ' : W → W → Fin Δ) (T : Finset (Fin Δ)), T.card ≤ 34 ∧ Col K φ' ∧
      (∀ x y, K.Adj x y → (φ' x y ∈ T ∪ R0 ↔ φ x y ∈ T ∪ R0)) ∧
      (∀ x y, K.Adj x y → φ x y ∉ T ∪ R0 → φ' x y = φ x y) ∧
      ∀ (c : Fin Δ) (i : Fin 4), (cnt K φ' c (fun v => lab v = i) + p' i) % 2 = 0 := by
  classical
  obtain ⟨hφ, hM, hMR0, hgood, hdeg, hcut, hsize, hcovR⟩ := hX
  have X : XData Δ K lab p' φ M := ⟨hcr, hφ, hM, hgood, hdeg, hcut⟩
  have hΔpos : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ
  have hbigr : (10 : ℝ) ^ 9 ≤ lamSize * Δ := lamSize_Delta hΔ
  clear hΔ
  have hr9 : 1000000000 ≤ R0.card := by
    have h1 : ((1000000000 : ℕ) : ℝ) ≤ (R0.card : ℝ) := by
      push_cast
      norm_num at hbigr
      nlinarith
    exact_mod_cast h1
  have hcovN : ∀ v, (R0.filter fun c => Cov K φ c v).card ≤ R0.card / 50 + 25 := by
    intro v
    have h1 := hcovR v
    unfold lamSel Nmove at h1
    have h2 : (50 * (R0.filter fun c => Cov K φ c v).card : ℝ) ≤ (R0.card : ℝ) + 1250 := by
      push_cast at h1
      linarith
    have h3 : 50 * (R0.filter fun c => Cov K φ c v).card ≤ R0.card + 1250 := by exact_mod_cast h2
    omega
  have hnum : 8 * (2 * (R0.card / 50 + 25) + 68) < R0.card := by omega
  have hev : (∑ i, p' i) % 2 = 0 := by
    by_contra hodd
    have h1 := (hcut Finset.univ).1 (by simpa using (by omega : (∑ i, p' i) % 2 = 1))
    have hB : {x : W × W | K.Adj x.1 x.2 ∧ lab x.1 ∈ (Finset.univ : Finset (Fin 4)) ∧
        lab x.2 ∉ (Finset.univ : Finset (Fin 4))}.ncard = 0 := by
      rw [Set.ncard_eq_zero (Set.toFinite _)]
      ext x
      simp
    omega
  by_cases hne : Nonempty (Rc K lab)
  · obtain ⟨r0⟩ := hne
    rcases exists_aux p' hev with ⟨a, hna, hA⟩ | hodd
    · exact core_aux hC5 X R0 hMR0 a hA ⟨0, hΔpos⟩ r0 (R0.card / 50 + 25) hcovN hnum
        (fun h => absurd h (by omega))
    · obtain ⟨m, hm0, hmc⟩ := pigeon_block X hodd R0 hMR0
      obtain ⟨u, v, huv, hu0, hum, hv0, hvm, hall⟩ := exists_aux2 m hm0
      have hA := auxOK2 p' u v m huv hm0.symm hall ⟨hu0, hum, hv0, hvm⟩ hodd
      refine core_aux hC5 X R0 hMR0 (aux2 u v m huv hm0.symm) hA ⟨0, hΔpos⟩ r0 (R0.card / 50 + 25)
        hcovN hnum ?_
      intro _
      refine ⟨R0.filter (fun h => ∃ r : Rc K lab, φ r.1.1 r.1.2 = h ∧ lab r.1.1 = 0 ∧ lab r.1.2 = m), ?_, ?_⟩
      · intro h hh
        rw [Finset.mem_filter] at hh
        obtain ⟨r, h1, h2, h3⟩ := hh.2
        exact ⟨hh.1, r, h1, by simpa [aux2] using h2, by simpa [aux2] using h3⟩
      · generalize (Finset.filter (fun h => ∃ r : Rc K lab, φ r.1.1 r.1.2 = h ∧ lab r.1.1 = 0 ∧ lab r.1.2 = m) R0).card = c at hmc ⊢
        generalize R0.card = n at hmc hr9 ⊢
        clear * - hmc hr9
        omega
  · exact core_empty X hΔpos R0 (not_nonempty_iff.1 hne)
end StepXV
section CrossXHyp
variable {W : Type} [Fintype W] {Δ : ℕ} {K : SimpleGraph W} {lab : W → Fin 4} {p' : Fin 4 → ℕ}
  {φ : W → W → Fin Δ} {M R0 : Finset (Fin Δ)}
lemma XHyp_cross (hX : XHyp Δ K lab p' φ M R0) : XHyp Δ (crossG K lab) lab p' φ M R0 := by
  classical
  obtain ⟨hφ, hM, hMR0, hgood, hdeg, hcut, hsize, hcov⟩ := hX
  refine ⟨⟨fun x y h => hφ.1 x y h.1, fun v w w' h h' hh => hφ.2 v w w' h.1 h'.1 hh⟩, hM, hMR0, ?_, ?_, ?_,
    hsize, ?_⟩
  · intro c hc i
    have h1 := hgood c hc i
    have h2 := cnt_cross_parity K lab hφ c i
    omega
  · intro i
    have h1 := hdeg i
    have h2 := darts_cross_parity K lab i
    omega
  · intro I
    obtain ⟨h1, h2⟩ := hcut I
    have hB : {x : W × W | (crossG K lab).Adj x.1 x.2 ∧ lab x.1 ∈ I ∧ lab x.2 ∉ I} =
        {x : W × W | K.Adj x.1 x.2 ∧ lab x.1 ∈ I ∧ lab x.2 ∉ I} := by
      ext x
      simp only [Set.mem_setOf_eq, crossG]
      constructor
      · rintro ⟨⟨h, _⟩, h'⟩; exact ⟨h, h'⟩
      · rintro ⟨h, h'⟩
        refine ⟨⟨h, ?_⟩, h'⟩
        intro hl; exact h'.2 (hl ▸ h'.1)
    have hd : ∀ v, {w | (crossG K lab).Adj v w ∧ (lab v ∈ I ↔ lab w ∉ I)} =
        {w | K.Adj v w ∧ (lab v ∈ I ↔ lab w ∉ I)} := by
      intro v
      ext w
      simp only [Set.mem_setOf_eq, crossG]
      constructor
      · rintro ⟨⟨h, _⟩, h'⟩; exact ⟨h, h'⟩
      · rintro ⟨h, h'⟩
        refine ⟨⟨h, ?_⟩, h'⟩
        intro hl
        by_cases hv : lab v ∈ I
        · exact (h'.1 hv) (hl ▸ hv)
        · exact hv (h'.2 (by rw [← hl]; exact hv))
    simp only [hB, hd]
    exact ⟨h1, h2⟩
  · intro v
    refine le_trans ?_ (hcov v)
    have : (R0.filter fun c => Cov (crossG K lab) φ c v).card ≤ (R0.filter fun c => Cov K φ c v).card := by
      apply Finset.card_le_card
      intro c hc
      rw [Finset.mem_filter] at hc ⊢
      obtain ⟨hc1, w, hw, hwc⟩ := hc
      exact ⟨hc1, w, hw.1, hwc⟩
    exact_mod_cast this
end CrossXHyp
section StepXX
variable {W : Type} [Fintype W] {Δ : ℕ}
lemma final_num (Δ r dS : ℕ) (hr : 1000000000 ≤ r) (hdS : dS ≤ 34 + r / 50 + 25)
    (hα : 82 * alpha * Δ ≤ (r : ℝ) / 100) : 2 * (dS : ℝ) + 82 * alpha * Δ < r := by
  have h1 : dS * 50 ≤ 34 * 50 + r + 25 * 50 := by omega
  have h2 : (dS : ℝ) * 50 ≤ 1700 + r + 1250 := by exact_mod_cast h1
  have h3 : (1000000000 : ℝ) ≤ r := by exact_mod_cast hr
  linarith
lemma alpha_Delta_le (Δ : ℕ) (R0 : Finset (Fin Δ)) (hsize : 3 * lamSize * Δ ≤ (R0.card : ℝ)) :
    82 * alpha * Δ ≤ (R0.card : ℝ) / 100 := by
  have h1 := alpha_lamSize
  have hΔ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have h2 : alpha * 2 ^ 12 * Δ ≤ lamSize * Δ := mul_le_mul_of_nonneg_right h1 hΔ0
  have hα0 : 0 ≤ alpha := by unfold alpha; positivity
  have h3 : 0 ≤ alpha * Δ := mul_nonneg hα0 hΔ0
  nlinarith
end StepXX
section StepXY
variable {W : Type} [Fintype W] {Δ : ℕ}
lemma nbr_card_eq {K : SimpleGraph W} {φ : W → W → Fin Δ} (hφ : Col K φ) (S : Finset (Fin Δ)) (v : W) :
    {w | K.Adj v w ∧ φ v w ∈ S}.ncard = (S.filter fun c => Cov K φ c v).card := by
  classical
  have hinj : Set.InjOn (φ v) {w | K.Adj v w ∧ φ v w ∈ S} := fun a ha b hb hab => hφ.2 v a b ha.1 hb.1 hab
  rw [← Set.InjOn.ncard_image hinj]
  rw [← Set.ncard_coe_finset]
  congr 1
  ext c
  rw [Set.mem_image, Finset.mem_coe, Finset.mem_filter]
  constructor
  · rintro ⟨w, ⟨h1, h2⟩, rfl⟩; exact ⟨h2, w, h1, rfl⟩
  · rintro ⟨h1, w, h2, rfl⟩; exact ⟨w, ⟨h2, h1⟩, rfl⟩
def baseG (K : SimpleGraph W) (lab : W → Fin 4) (φ : W → W → Fin Δ) (Sel : Finset (Fin Δ)) : SimpleGraph W where
  Adj x y := K.Adj x y ∧ (lab x ≠ lab y ∨ (φ x y ∉ Sel ∧ φ y x ∉ Sel))
  symm := ⟨fun x y h => ⟨h.1.symm, by
    rcases h.2 with h2 | h2
    · exact Or.inl (Ne.symm h2)
    · exact Or.inr ⟨h2.2, h2.1⟩⟩⟩
  loopless := ⟨fun x h => h.1.ne rfl⟩
lemma baseG_adj {K : SimpleGraph W} {lab : W → Fin 4} {φ : W → W → Fin Δ} (hφ : Col K φ) (Sel : Finset (Fin Δ))
    {x y : W} : (baseG K lab φ Sel).Adj x y ↔ K.Adj x y ∧ (lab x ≠ lab y ∨ φ x y ∉ Sel) := by
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact ⟨h1, Or.inl h2⟩
    · exact ⟨h1, Or.inr h2.1⟩
  · rintro ⟨h1, h2 | h2⟩
    · exact ⟨h1, Or.inl h2⟩
    · exact ⟨h1, Or.inr ⟨h2, by rw [hφ.1 y x h1.symm]; exact h2⟩⟩
theorem stepX_impl (hC5 : C5H) (hΔ : 2 ^ 51 ≤ Δ) (K : SimpleGraph W) (lab : W → Fin 4)
    (p' : Fin 4 → ℕ) (φ : W → W → Fin Δ) (M R0 : Finset (Fin Δ)) (hX : XHyp Δ K lab p' φ M R0) :
    ∃ (φ' : W → W → Fin Δ) (Sel : Finset (Fin Δ)), XConcl Δ K lab p' φ φ' Sel := by
  classical
  have hX' := XHyp_cross hX
  obtain ⟨φ1, T, hT, hφ1, hinv, hunch, hpar⟩ :=
    coreX hC5 hΔ (crossG K lab) lab p' φ M R0 hX' (fun x y h => h.2)
  obtain ⟨hφ, hM, hMR0, hgood, hdeg, hcut, hsize, hcovR⟩ := hX
  have hbigr : (10 : ℝ) ^ 9 ≤ lamSize * Δ := lamSize_Delta hΔ
  clear hΔ
  have hr9 : 1000000000 ≤ R0.card := by
    have h1 : ((1000000000 : ℕ) : ℝ) ≤ (R0.card : ℝ) := by
      push_cast
      norm_num at hbigr
      nlinarith
    exact_mod_cast h1
  have hα : 82 * alpha * Δ ≤ (R0.card : ℝ) / 100 := alpha_Delta_le Δ R0 hsize
  have hcovN : ∀ v, (R0.filter fun c => Cov K φ c v).card ≤ R0.card / 50 + 25 := by
    intro v
    have h1 := hcovR v
    unfold lamSel Nmove at h1
    have h2 : (50 * (R0.filter fun c => Cov K φ c v).card : ℝ) ≤ (R0.card : ℝ) + 1250 := by
      push_cast at h1
      linarith
    have h3 : 50 * (R0.filter fun c => Cov K φ c v).card ≤ R0.card + 1250 := by exact_mod_cast h2
    omega
  set Sel : Finset (Fin Δ) := T ∪ R0 with hSel
  have hdS : ∀ v, {w | K.Adj v w ∧ φ v w ∈ Sel}.ncard ≤ 34 + R0.card / 50 + 25 := by
    intro v
    rw [nbr_card_eq hφ Sel v, hSel, Finset.filter_union]
    refine (Finset.card_union_le _ _).trans ?_
    have h1 : (T.filter fun c => Cov K φ c v).card ≤ T.card := Finset.card_filter_le _ _
    have h2 := hcovN v
    omega
  set Jb := baseG K lab φ Sel with hJbdef
  have hJb : ∀ x y, Jb.Adj x y ↔ K.Adj x y ∧ (lab x ≠ lab y ∨ φ x y ∉ Sel) := fun x y => baseG_adj hφ Sel
  set f : W → W → Fin Δ := fun x y => if lab x ≠ lab y then φ1 x y else φ x y with hf
  have hfc : ∀ x y, lab x ≠ lab y → f x y = φ1 x y := fun x y h => if_pos h
  have hfi : ∀ x y, lab x = lab y → f x y = φ x y := fun x y h => if_neg (not_not.2 h)
  have hSelinv : ∀ x y, K.Adj x y → lab x ≠ lab y → (φ1 x y ∈ Sel ↔ φ x y ∈ Sel) :=
    fun x y h h' => hinv x y ⟨h, h'⟩
  have hSelun : ∀ x y, K.Adj x y → lab x ≠ lab y → φ x y ∉ Sel → φ1 x y = φ x y :=
    fun x y h h' hn => hunch x y ⟨h, h'⟩ hn
  have hfJ : Col Jb f := by
    refine ⟨?_, ?_⟩
    · intro x y h
      have hK := ((hJb x y).1 h).1
      by_cases hl : lab x ≠ lab y
      · rw [hfc x y hl, hfc y x (Ne.symm hl)]; exact hφ1.1 x y ⟨hK, hl⟩
      · rw [hfi x y (not_not.1 hl), hfi y x (not_not.1 hl).symm]; exact hφ.1 x y hK
    · intro v w w' hw hw' hh
      have hK := ((hJb v w).1 hw).1
      have hK' := ((hJb v w').1 hw').1
      have mixed : ∀ w w', Jb.Adj v w → Jb.Adj v w' → lab v ≠ lab w → lab v = lab w' →
          f v w ≠ f v w' := by
        intro w w' hw hw' hl hl' hh
        have hK := ((hJb v w).1 hw).1
        have hK' := ((hJb v w').1 hw').1
        have hn : φ v w' ∉ Sel := by
          rcases ((hJb v w').1 hw').2 with h | h
          · exact absurd hl' h
          · exact h
        rw [hfc v w hl, hfi v w' hl'] at hh
        by_cases hin : φ v w ∈ Sel
        · exact hn (hh ▸ (hSelinv v w hK hl).2 hin)
        · rw [hSelun v w hK hl hin] at hh
          have hww : w = w' := hφ.2 v w w' hK hK' hh
          subst hww
          exact hl hl'
      by_cases hl : lab v ≠ lab w <;> by_cases hl' : lab v ≠ lab w'
      · rw [hfc v w hl, hfc v w' hl'] at hh; exact hφ1.2 v w w' ⟨hK, hl⟩ ⟨hK', hl'⟩ hh
      · exact absurd hh (mixed w w' hw hw' hl (not_not.1 hl'))
      · exact absurd hh.symm (mixed w' w hw' hw hl' (not_not.1 hl))
      · rw [hfi v w (not_not.1 hl), hfi v w' (not_not.1 hl')] at hh
        exact hφ.2 v w w' hK hK' hh
  have hSelcard : R0.card ≤ Sel.card := Finset.card_le_card Finset.subset_union_right
  have hbound : ∀ x, aSel Jb f Sel x ≤ 34 + R0.card / 50 + 25 ∧
      {w | K.Adj x w ∧ ¬ Jb.Adj x w}.ncard ≤ 34 + R0.card / 50 + 25 := by
    intro x
    have hN := hdS x
    constructor
    · unfold aSel
      calc (Sel.filter fun c => Cov Jb f c x).card
          = (↑(Sel.filter fun c => Cov Jb f c x) : Set (Fin Δ)).ncard := (Set.ncard_coe_finset _).symm
        _ ≤ ((fun w => f x w) '' {w | K.Adj x w ∧ φ x w ∈ Sel}).ncard := by
            apply Set.ncard_le_ncard _ (Set.toFinite _)
            intro c hc
            rw [Finset.mem_coe, Finset.mem_filter] at hc
            obtain ⟨hcS, w, hw, hwc⟩ := hc
            have hK := ((hJb x w).1 hw).1
            refine ⟨w, ⟨hK, ?_⟩, hwc⟩
            by_cases hl : lab x ≠ lab w
            · rw [hfc x w hl] at hwc
              rw [← hwc] at hcS
              exact (hSelinv x w hK hl).1 hcS
            · exfalso
              rw [hfi x w (not_not.1 hl)] at hwc
              have hn : φ x w ∉ Sel := by
                rcases ((hJb x w).1 hw).2 with h | h
                · exact absurd (not_not.1 hl) h
                · exact h
              exact hn (hwc ▸ hcS)
        _ ≤ {w | K.Adj x w ∧ φ x w ∈ Sel}.ncard := Set.ncard_image_le (Set.toFinite _)
        _ ≤ _ := hN
    · refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) hN
      intro w hw
      obtain ⟨hK, hnot⟩ := hw
      refine ⟨hK, ?_⟩
      by_contra hn
      exact hnot ((hJb x w).2 ⟨hK, Or.inr hn⟩)
  obtain ⟨g, hg, hgJ, hgcov, hgnew, hgpar⟩ := greedySel Sel _ Jb K f rfl
    (fun x y h => ((hJb x y).1 h).1) hfJ (by
      intro u v _ _
      have hu := hbound u
      have hv := hbound v
      omega)
  have hinvg : ∀ x y, K.Adj x y → (g x y ∈ Sel ↔ φ x y ∈ Sel) := by
    intro x y hK
    by_cases hl : lab x ≠ lab y
    · have hJ : Jb.Adj x y := (hJb x y).2 ⟨hK, Or.inl hl⟩
      rw [hgJ x y hJ, hfc x y hl]
      exact hSelinv x y hK hl
    · have hl' := not_not.1 hl
      by_cases hφS : φ x y ∈ Sel
      · have hnot : ¬ Jb.Adj x y := by
          intro h
          rcases ((hJb x y).1 h).2 with h' | h'
          · exact h' hl'
          · exact h' hφS
        exact iff_of_true (hgnew x y hK hnot) hφS
      · have hJ : Jb.Adj x y := (hJb x y).2 ⟨hK, Or.inr hφS⟩
        rw [hgJ x y hJ, hfi x y hl']
  have hunchg : ∀ x y, K.Adj x y → φ x y ∉ Sel → g x y = φ x y := by
    intro x y hK hn
    have hJ : Jb.Adj x y := (hJb x y).2 ⟨hK, Or.inr hn⟩
    rw [hgJ x y hJ]
    by_cases hl : lab x ≠ lab y
    · rw [hfc x y hl]; exact hSelun x y hK hl hn
    · rw [hfi x y (not_not.1 hl)]
  have hparity : ∀ (c : Fin Δ) (i : Fin 4), (cnt K g c (fun v => lab v = i) + p' i) % 2 = 0 := by
    intro c i
    have h1 : cnt K g c (fun v => lab v = i) % 2 = cnt Jb f c (fun v => lab v = i) % 2 :=
      hgpar (fun v => lab v = i) (by
        intro u v huv hnot
        have : lab u = lab v := by
          by_contra hne
          exact hnot ((hJb u v).2 ⟨huv, Or.inl hne⟩)
        simp only [this]) c
    have h2 := cnt_cross_parity Jb lab hfJ c i
    have hcg : crossG Jb lab = crossG K lab := by
      ext x y
      constructor
      · rintro ⟨h, hl⟩; exact ⟨((hJb x y).1 h).1, hl⟩
      · rintro ⟨h, hl⟩; exact ⟨(hJb x y).2 ⟨h, Or.inl hl⟩, hl⟩
    rw [hcg] at h2
    have h3 : cnt (crossG K lab) f c (fun v => lab v = i) = cnt (crossG K lab) φ1 c (fun v => lab v = i) := by
      unfold cnt
      congr 1; ext v
      simp only [Set.mem_setOf_eq]
      constructor
      · rintro ⟨hq, w, hw, hwc⟩; exact ⟨hq, w, hw, by rw [← hfc v w hw.2]; exact hwc⟩
      · rintro ⟨hq, w, hw, hwc⟩; exact ⟨hq, w, hw, by rw [hfc v w hw.2]; exact hwc⟩
    have h4 := hpar c i
    omega
  have hcov : ∀ v, 2 * ((Sel.filter fun c => Cov K g c v).card : ℝ) + 82 * alpha * Δ < Sel.card := by
    intro v
    have hle : (Sel.filter fun c => Cov K g c v).card ≤ 34 + R0.card / 50 + 25 := by
      calc (Sel.filter fun c => Cov K g c v).card
          = (↑(Sel.filter fun c => Cov K g c v) : Set (Fin Δ)).ncard := (Set.ncard_coe_finset _).symm
        _ ≤ ((fun w => g v w) '' {w | K.Adj v w ∧ φ v w ∈ Sel}).ncard := by
            apply Set.ncard_le_ncard _ (Set.toFinite _)
            intro c hc
            rw [Finset.mem_coe, Finset.mem_filter] at hc
            obtain ⟨hcS, w, hw, hwc⟩ := hc
            exact ⟨w, ⟨hw, (hinvg v w hw).1 (hwc ▸ hcS)⟩, hwc⟩
        _ ≤ {w | K.Adj v w ∧ φ v w ∈ Sel}.ncard := Set.ncard_image_le (Set.toFinite _)
        _ ≤ _ := hdS v
    have h1 := final_num Δ R0.card (34 + R0.card / 50 + 25) hr9 le_rfl hα
    have h2 : ((Sel.filter fun c => Cov K g c v).card : ℝ) ≤ ((34 + R0.card / 50 + 25 : ℕ) : ℝ) := by
      exact_mod_cast hle
    have h3 : (R0.card : ℝ) ≤ Sel.card := by exact_mod_cast hSelcard
    linarith
  exact ⟨g, Sel, hg, hinvg, hunchg, hparity, hcov⟩
end StepXY
end StepXP
namespace KempeB1
section Bridge
variable {V : Type*} [Fintype V]
def AvailA (E : V → Prop) (ι : V → V) (lab : V → Fin 4) (x : V) : Prop :=
  ∃ P : Finset V, x ∈ P ∧ (∀ v ∈ P, E v) ∧ (∀ v ∈ P, ι v ∈ P) ∧
    ∀ l, Even (P.filter fun v => lab v = l).card
lemma card_symm_filter (A B : Finset V) (q : V → Prop) [DecidablePred q] :
    (((A \ B) ∪ (B \ A)).filter q).card + 2 * ((A ∩ B).filter q).card =
      (A.filter q).card + (B.filter q).card := by
  have e1 : ((A \ B) ∪ (B \ A)).filter q = (A.filter q \ B.filter q) ∪ (B.filter q \ A.filter q) := by
    ext v; simp only [mem_filter, mem_union, mem_sdiff]; tauto
  have e2 : (A ∩ B).filter q = A.filter q ∩ B.filter q := by
    ext v; simp only [mem_filter, mem_inter]; tauto
  have hd : Disjoint (A.filter q \ B.filter q) (B.filter q \ A.filter q) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    exact (Finset.mem_sdiff.1 h1).2 (Finset.mem_sdiff.1 h2).1
  rw [e1, e2, Finset.card_union_of_disjoint hd]
  have h1 := Finset.card_sdiff_add_card_inter (A.filter q) (B.filter q)
  have h2 := Finset.card_sdiff_add_card_inter (B.filter q) (A.filter q)
  rw [Finset.inter_comm] at h2
  omega
lemma fin4_pairs : ∀ A B C D i j : Fin 4, (A = i ∨ A = j) → (B = i ∨ B = j) → (C = i ∨ C = j) →
    (D = i ∨ D = j) → A ≠ B → C ≠ D → (C = A ∧ D = B) ∨ (C = B ∧ D = A) := by decide
lemma bad_le_four (E : V → Prop) (ι : V → V) (lab : V → Fin 4)
    (hE : ∀ x, E x → E (ι x)) (hιι : ∀ x, E x → ι (ι x) = x) (hne : ∀ x, E x → ι x ≠ x)
    (i j : Fin 4) :
    (univ.filter fun x => E x ∧ ¬ AvailA E ι lab x ∧ (lab x = i ∨ lab x = j)).card ≤ 4 := by
  set Z := univ.filter fun x => E x ∧ ¬ AvailA E ι lab x ∧ (lab x = i ∨ lab x = j) with hZ
  have hZE : ∀ x ∈ Z, E x := fun x hx => (mem_filter.1 hx).2.1
  have hZA : ∀ x ∈ Z, ¬ AvailA E ι lab x := fun x hx => (mem_filter.1 hx).2.2.1
  have hZl : ∀ x ∈ Z, lab x = i ∨ lab x = j := fun x hx => (mem_filter.1 hx).2.2.2
  set wc : V → ℕ := fun x => (Fintype.equivFin V x : ℕ) with hwc
  have hwc_inj : ∀ x y, wc x = wc y → x = y := fun x y h => (Fintype.equivFin V).injective (Fin.ext h)
  set R := Z.filter fun x => ι x ∉ Z ∨ wc x < wc (ι x) with hR
  set R2 := R.filter fun x => ι x ∈ Z with hR2
  have hRZ : ∀ x ∈ R, x ∈ Z := fun x hx => (mem_filter.1 hx).1
  have hZR : Z.card ≤ R.card + R2.card := by
    have hsub : Z \ R ⊆ R2.image ι := by
      intro x hx
      obtain ⟨hxZ, hxR⟩ := Finset.mem_sdiff.1 hx
      have hxE : E x := hZE x hxZ
      have h1 : ι x ∈ Z ∧ wc (ι x) ≤ wc x := by
        by_contra h
        apply hxR
        refine Finset.mem_filter.2 ⟨hxZ, ?_⟩
        by_cases h' : ι x ∈ Z
        · exact Or.inr (by have := not_and.1 h h'; omega)
        · exact Or.inl h'
      have h2 : wc (ι x) ≠ wc x := fun h => hne x hxE (hwc_inj _ _ h)
      refine Finset.mem_image.2 ⟨ι x, ?_, hιι x hxE⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨h1.1, Or.inr ?_⟩, ?_⟩
      · rw [hιι x hxE]; omega
      · rw [hιι x hxE]; exact hxZ
    have h3 := (Finset.card_le_card hsub).trans (Finset.card_image_le (s := R2) (f := ι))
    have h4 := Finset.card_sdiff_add_card_inter Z R
    have h5 : Z ∩ R = R := Finset.inter_eq_right.2 (Finset.filter_subset _ _)
    rw [h5] at h4
    omega
  have hRd : ∀ x ∈ R, ∀ y ∈ R, x ≠ ι y := by
    intro x hx y hy hxy
    obtain ⟨hxZ, hx'⟩ := Finset.mem_filter.1 hx
    obtain ⟨hyZ, hy'⟩ := Finset.mem_filter.1 hy
    have hyE : E y := hZE y hyZ
    have h1 : ι x = y := by rw [hxy, hιι y hyE]
    rcases hx' with h | h
    · exact h (h1 ▸ hyZ)
    · rcases hy' with h' | h'
      · exact h' (hxy ▸ hxZ)
      · rw [h1] at h; rw [← hxy] at h'; omega
  by_contra hgt
  push Not at hgt
  by_cases hR4 : 4 ≤ R.card
  ·
    obtain ⟨T, hTR, hT4⟩ := Finset.exists_subset_card_eq hR4
    let PS : Finset V → Finset V := fun S => S ∪ S.image ι
    let π : Finset V → (Fin 3 → Bool) := fun S l =>
      decide (Even ((PS S).filter fun v => lab v = Fin.castSucc l).card)
    have hcard : (univ : Finset (Fin 3 → Bool)).card < T.powerset.card := by
      rw [Finset.card_powerset, hT4, Finset.card_univ]; simp
    obtain ⟨S, hS, S', hS', hSS, hπ⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
      (f := π) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    have hSsub := Finset.mem_powerset.1 hS
    have hS'sub := Finset.mem_powerset.1 hS'
    have hPSE : ∀ S ⊆ T, ∀ v ∈ PS S, E v := by
      intro S hS v hv
      rcases Finset.mem_union.1 hv with h | h
      · exact hZE v (hRZ v (hTR (hS h)))
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
        exact hE y (hZE y (hRZ y (hTR (hS hy))))
    have hPSc : ∀ S ⊆ T, ∀ v ∈ PS S, ι v ∈ PS S := by
      intro S hS v hv
      rcases Finset.mem_union.1 hv with h | h
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
        rw [hιι y (hZE y (hRZ y (hTR (hS hy))))]
        exact Finset.mem_union_left _ hy
    have hPSmem : ∀ S ⊆ T, ∀ x ∈ T, x ∈ PS S → x ∈ S := by
      intro S hS x hx hxP
      rcases Finset.mem_union.1 hxP with h | h
      · exact h
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
        exact absurd rfl (hRd _ (hTR hx) y (hTR (hS hy)))
    obtain ⟨x, hx⟩ : ∃ x, ¬ (x ∈ S ↔ x ∈ S') := by
      by_contra h; push Not at h; exact hSS (Finset.ext h)
    set Q := (PS S \ PS S') ∪ (PS S' \ PS S) with hQ
    have hQE : ∀ v ∈ Q, E v := by
      intro v hv
      rcases Finset.mem_union.1 hv with h | h
      · exact hPSE S hSsub v (Finset.mem_sdiff.1 h).1
      · exact hPSE S' hS'sub v (Finset.mem_sdiff.1 h).1
    have hQc : ∀ v ∈ Q, ι v ∈ Q := by
      intro v hv
      rcases Finset.mem_union.1 hv with h | h
      · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 h
        refine Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hPSc S hSsub v h1, fun h3 => h2 ?_⟩)
        have := hPSc S' hS'sub _ h3
        rwa [hιι v (hPSE S hSsub v h1)] at this
      · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 h
        refine Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hPSc S' hS'sub v h1, fun h3 => h2 ?_⟩)
        have := hPSc S hSsub _ h3
        rwa [hιι v (hPSE S' hS'sub v h1)] at this
    have hQev3 : ∀ l : Fin 3, Even (Q.filter fun v => lab v = Fin.castSucc l).card := by
      intro l
      have h1 := card_symm_filter (PS S) (PS S') (fun v => lab v = Fin.castSucc l)
      have h2 : π S l = π S' l := by rw [hπ]
      simp only [π, decide_eq_decide, Nat.even_iff] at h2
      rw [hQ, Nat.even_iff]
      have h3 := h2.mp
      have h4 := h2.mpr
      omega
    have hQall : Even Q.card := even_of_invol Q ι hQc (fun v hv => hιι v (hQE v hv))
      (fun v hv => hne v (hQE v hv))
    have hQsum : Q.card = ∑ l : Fin 4, (Q.filter fun v => lab v = l).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    have hQev : ∀ l, Even (Q.filter fun v => lab v = l).card := by
      have e0 := hQev3 0
      have e1 := hQev3 1
      have e2 := hQev3 2
      rw [Fin.sum_univ_four] at hQsum
      have c0 : (Fin.castSucc (0 : Fin 3) : Fin 4) = 0 := rfl
      have c1 : (Fin.castSucc (1 : Fin 3) : Fin 4) = 1 := rfl
      have c2 : (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 := rfl
      rw [c0] at e0; rw [c1] at e1; rw [c2] at e2
      intro l
      rw [Nat.even_iff] at e0 e1 e2 hQall ⊢
      fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at * <;> omega
    have hxT : x ∈ T := by
      by_cases h : x ∈ S
      · exact hSsub h
      · exact hS'sub (by tauto)
    have hxQ : x ∈ Q := by
      by_cases h : x ∈ S
      · have h' : x ∉ S' := by tauto
        exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ h,
          fun h2 => h' (hPSmem S' hS'sub x hxT h2)⟩)
      · have h' : x ∈ S' := by tauto
        exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ h',
          fun h2 => h (hPSmem S hSsub x hxT h2)⟩)
    exact hZA x (hRZ x (hTR hxT)) ⟨Q, hxQ, hQE, hQc, hQev⟩
  ·
    have h2 : 1 < R2.card := by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 h2
    obtain ⟨hxR, hιx⟩ := Finset.mem_filter.1 hx
    obtain ⟨hyR, hιy⟩ := Finset.mem_filter.1 hy
    have hxZ := hRZ x hxR
    have hyZ := hRZ y hyR
    have hxE := hZE x hxZ
    have hyE := hZE y hyZ
    have d1 : x ≠ ι y := hRd x hxR y hyR
    have d2 : ι x ≠ y := fun h => hRd y hyR x hxR h.symm
    have d3 : ι x ≠ ι y := fun h => hxy (by rw [← hιι x hxE, h, hιι y hyE])
    have d4 : x ≠ ι x := (hne x hxE).symm
    have d5 : y ≠ ι y := (hne y hyE).symm
    have hpair : ∀ z, E z → lab z = lab (ι z) → AvailA E ι lab z := by
      intro z hz hl
      refine ⟨{z, ι z}, by simp, ?_, ?_, ?_⟩
      · intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact hz
        · exact hE _ hz
      · intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (hιι _ hz)
      · intro l
        by_cases h : lab z = l
        · rw [Finset.filter_true_of_mem (by
            intro v hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact h
            · rw [← hl]; exact h), Finset.card_pair (hne z hz).symm]
          decide
        · rw [Finset.filter_false_of_mem (by
            intro v hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact h
            · rw [← hl]; exact h)]
          simp
    have hlx : lab x ≠ lab (ι x) := fun h => hZA x hxZ (hpair x hxE h)
    have hly : lab y ≠ lab (ι y) := fun h => hZA y hyZ (hpair y hyE h)
    have hx1 := hZl x hxZ
    have hx2 := hZl _ hιx
    have hy1 := hZl y hyZ
    have hy2 := hZl _ hιy
    have hclosed : ∀ v ∈ ({x, ι x, y, ι y} : Finset V), ι v ∈ ({x, ι x, y, ι y} : Finset V) := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · rw [hιι _ hxE]; exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr rfl))
      · rw [hιι _ hyE]; exact Or.inr (Or.inr (Or.inl rfl))
    have hE4 : ∀ v ∈ ({x, ι x, y, ι y} : Finset V), E v := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact hxE
      · exact hE _ hxE
      · exact hyE
      · exact hE _ hyE
    apply hZA x hxZ
    refine ⟨{x, ι x, y, ι y}, Finset.mem_insert_self _ _, hE4, hclosed, fun l => ?_⟩
    rcases fin4_pairs _ _ _ _ i j hx1 hx2 hy1 hy2 hlx hly with ⟨hl, hl'⟩ | ⟨hl1, hl2⟩
    · convert card_filter_four_even (q := fun v => lab v = l) d4 hxy d1 d2 d3 d5
        (by rw [hl]) (by rw [hl'])
    · have := card_filter_four_even (q := fun v => lab v = l) d4 d1 hxy d3 d2 d5.symm
        (by rw [hl2]) (by rw [hl1])
      have e : ({x, ι x, ι y, y} : Finset V) = {x, ι x, y, ι y} := by
        rw [Finset.pair_comm (ι y) y]
      rw [e] at this
      convert this
end Bridge
end KempeB1
section Toggle2
open SimpleGraph OverfullExplicit.Leaves.B1.B1 KempeB1
variable {W : Type} [Fintype W] {J : SimpleGraph W} [DecidableRel J.Adj] {Δ : ℕ} {g : W → W → Fin Δ}
def Avail (J : SimpleGraph W) (g : W → W → Fin Δ) (part : W → Option (Fin 4)) (s c : Fin Δ) (x : W) : Prop :=
  AvailA (IsEnd J g s c) (iota J g s c) (fun v => (part v).getD 0) x
lemma end_part {part : W → Option (Fin 4)} (hc : Col J g) (hdegU : ∀ v, part v = none → J.degree v = Δ)
    {s c : Fin Δ} {v : W} (h : IsEnd J g s c v) : part v ≠ none := by
  intro hv
  have h1 := cov_of_deg J hc (hdegU v hv) s
  have h2 := cov_of_deg J hc (hdegU v hv) c
  rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · exact h h2
  · exact h h1
lemma filter_getD {part : W → Option (Fin 4)} (P : Finset W) (hP : ∀ v ∈ P, part v ≠ none) (l : Fin 4) :
    (P.filter fun v => (part v).getD 0 = l) = P.filter fun v => part v = some l := by
  ext v
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hv, h⟩
    refine ⟨hv, ?_⟩
    cases hpv : part v with
    | none => exact absurd hpv (hP v hv)
    | some k => rw [hpv] at h; simp only [Option.getD_some] at h; rw [h]
  · rintro ⟨hv, h⟩; exact ⟨hv, by rw [h]; rfl⟩
set_option maxHeartbeats 2000000 in
theorem toggle2 {part : W → Option (Fin 4)} (hc : Col J g)
    (hdegU : ∀ v, part v = none → J.degree v = Δ)
    {c1 c2 c3 c4 : Fin Δ} (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h14 : c1 ≠ c4) (h23 : c2 ≠ c3)
    (h24 : c2 ≠ c4)
    {u x y : W} (hux : J.Adj u x) (huy : J.Adj u y) (hgx : g u x = c3) (hgy : g u y = c4)
    (hlx : ∀ t, J.Adj x t → t = u) (hly : ∀ t, J.Adj y t → t = u)
    {l l' : Fin 4} (hll : l ≠ l') (hx : part x = some l) (hy : part y = some l')
    (hAx : Avail J g part c1 c3 x) (hAy : Avail J g part c2 c4 y) :
    ∃ g' : W → W → Fin Δ, Col J g' ∧ ∀ (c : Fin Δ) (l0 : Fin 4),
      {v | part v = some l0 ∧ Cov J g' c v}.ncard % 2 =
        ({v | part v = some l0 ∧ Cov J g c v}.ncard +
          (if (c = c1 ∨ c = c2) ∧ (l0 = l ∨ l0 = l') then 1 else 0)) % 2 := by
  have hxy : x ≠ y := by
    intro h; rw [h, hy] at hx; exact hll (Option.some.inj hx).symm
  have h34 : c3 ≠ c4 := by
    intro h; exact hxy (hc.2 u x y hux huy (hgx.trans (h.trans hgy.symm)))
  set Q : Fin 4 → W → Prop := fun l v => part v = some l with hQ
  obtain ⟨P1, hxP1, hP1e, hP1c, hP1ev⟩ := hAx
  obtain ⟨hcol1, hcov1⟩ := switch_main_F hc h13 P1 hP1e hP1c
  set F1 : W → Prop := fun v => ∃ e ∈ P1, (KG J g c1 c3).Reachable e v with hF1
  set g1 := sw g c1 c3 F1 with hg1
  have hpar1 := parity_swap P1 hP1e hcov1
  have hev1 : ∀ l0, (P1.filter (Q l0)).card % 2 = 0 := by
    intro l0
    have := hP1ev l0
    rw [filter_getD P1 (fun v hv => end_part hc hdegU (hP1e v hv)) l0] at this
    exact Nat.even_iff.1 this
  have hg1xu : g1 x u = c1 := by
    have hFx : F1 x := ⟨x, hxP1, SimpleGraph.Reachable.refl _⟩
    simp only [hg1, sw, if_pos hFx, hc.1 x u hux.symm, hgx]
    exact Equiv.swap_apply_right c1 c3
  have hg1ux : g1 u x = c1 := (hcol1.1 u x hux).trans hg1xu
  have hg1uy : g1 u y = c4 := (sw_agree F1 h14.symm h34.symm).2 hgy
  obtain ⟨P2, hyP2, hP2e, hP2c, hP2ev⟩ := hAy
  have hKG : KG J g1 c2 c4 = KG J g c2 c4 := KG_sw_other F1 h12.symm h23 h14.symm h34.symm
  have hcovE : ∀ c v, c ≠ c1 → c ≠ c3 → (Cov J g1 c v ↔ Cov J g c v) := by
    intro c v hca hcb
    constructor
    · rintro ⟨w, hw, hwc⟩; exact ⟨w, hw, (sw_agree F1 hca hcb).1 hwc⟩
    · rintro ⟨w, hw, hwc⟩; exact ⟨w, hw, (sw_agree F1 hca hcb).2 hwc⟩
  have hend : ∀ v, IsEnd J g1 c2 c4 v ↔ IsEnd J g c2 c4 v := by
    intro v
    unfold IsEnd
    rw [hcovE c2 v h12.symm h23, hcovE c4 v h14.symm h34.symm]
  have hP2e' : ∀ v ∈ P2, IsEnd J g1 c2 c4 v := fun v hv => (hend v).2 (hP2e v hv)
  have hP2c' : ∀ v ∈ P2, iota J g1 c2 c4 v ∈ P2 := by
    intro v hv
    obtain ⟨n1, n2, n3⟩ := iota_spec hc h24 (hP2e v hv)
    have := iota_unique hcol1 h24 (hP2e' v hv) ((hend _).2 n2) n1 (by rw [hKG]; exact n3)
    rw [← this]; exact hP2c v hv
  obtain ⟨hcol2, hcov2⟩ := switch_main_F hcol1 h24 P2 hP2e' hP2c'
  set F2 : W → Prop := fun v => ∃ e ∈ P2, (KG J g1 c2 c4).Reachable e v with hF2
  set g2 := sw g1 c2 c4 F2 with hg2
  have hpar2 := parity_swap P2 hP2e' hcov2
  have hev2 : ∀ l0, (P2.filter (Q l0)).card % 2 = 0 := by
    intro l0
    have := hP2ev l0
    rw [filter_getD P2 (fun v hv => end_part hc hdegU (hP2e v hv)) l0] at this
    exact Nat.even_iff.1 this
  have hg2yu : g2 y u = c2 := by
    have hFy : F2 y := ⟨y, hyP2, SimpleGraph.Reachable.refl _⟩
    simp only [hg2, sw, if_pos hFy, hcol1.1 y u huy.symm, hg1uy]
    exact Equiv.swap_apply_right c2 c4
  have hg2uy : g2 u y = c2 := (hcol2.1 u y huy).trans hg2yu
  have hg2ux : g2 u x = c1 := (sw_agree F2 h12 h14).2 hg1ux
  have hg2xu : g2 x u = c1 := (hcol2.1 x u hux.symm).trans hg2ux
  have eX : IsEnd J g2 c1 c2 x := by
    left
    refine ⟨⟨u, hux.symm, hg2xu⟩, ?_⟩
    rintro ⟨w, hw, hwc⟩
    have := hlx w hw
    subst this
    rw [hg2xu] at hwc; exact h12 hwc
  have eY : IsEnd J g2 c1 c2 y := by
    right
    refine ⟨⟨u, huy.symm, hg2yu⟩, ?_⟩
    rintro ⟨w, hw, hwc⟩
    have := hly w hw
    subst this
    rw [hg2yu] at hwc; exact h12 hwc.symm
  have rXY : (KG J g2 c1 c2).Reachable x y := by
    have a1 : (KG J g2 c1 c2).Adj x u := ⟨hux.symm, Or.inl hg2xu, Or.inl hg2ux⟩
    have a2 : (KG J g2 c1 c2).Adj u y := ⟨huy, Or.inr hg2uy, Or.inr hg2yu⟩
    exact a1.reachable.trans a2.reachable
  obtain ⟨k1, k1'⟩ := iota_of_reach hcol2 h12 eX eY hxy.symm rXY
  set P3 : Finset W := {x, y} with hP3
  have hP3e : ∀ v ∈ P3, IsEnd J g2 c1 c2 v := by
    intro v hv
    simp only [P3, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact eX
    · exact eY
  have hP3c : ∀ v ∈ P3, iota J g2 c1 c2 v ∈ P3 := by
    intro v hv
    simp only [P3, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    rcases hv with rfl | rfl
    · rw [k1]; simp
    · rw [k1']; simp
  obtain ⟨g3, hcol3, hcov3⟩ := switch_main hcol2 h12 P3 hP3e hP3c
  have hpar3 := parity_swap P3 hP3e hcov3
  refine ⟨g3, hcol3, fun c l0 => ?_⟩
  have p1 := hpar1 (Q l0) c
  have p2 := hpar2 (Q l0) c
  have p3 := hpar3 (Q l0) c
  have e1 := hev1 l0
  have e2 := hev2 l0
  have hcard3 : (P3.filter (Q l0)).card = if l0 = l ∨ l0 = l' then 1 else 0 := by
    rw [hP3]
    refine Eq.trans (by convert card_filter_pair hxy (Q l0)) ?_
    simp only [hQ, hx, hy, Option.some.injEq]
    by_cases hli : l0 = l
    · have : ¬ l0 = l' := fun h => hll (hli.symm.trans h)
      simp [hli, this, hll, Ne.symm hll]
    · by_cases hlj : l0 = l'
      · simp [hli, hlj, hll, Ne.symm hll]
      · simp [hli, hlj, Ne.symm hll, Ne.symm hli, Ne.symm hlj]
  simp only [hQ] at p1 p2 p3 e1 e2 hcard3
  split_ifs at p1 p2 p3 hcard3 ⊢ <;> omega
end Toggle2
section SwitchNew
open SimpleGraph OverfullExplicit.Leaves.B1.B1 KempeB1
variable {W : Type} [Fintype W] {Δ : ℕ}
noncomputable def Gav (J : SimpleGraph W) (g : W → W → Fin Δ) (part : W → Option (Fin 4)) (c₁ c₂ s : Fin Δ)
    (l : Fin 4) (u : W) : Prop :=
  ∃ x, J.Adj u x ∧ part x = some l ∧ g u x ≠ c₁ ∧ g u x ≠ c₂ ∧ Avail J g part s (g u x) x
noncomputable def BadS (J : SimpleGraph W) (g : W → W → Fin Δ) (part : W → Option (Fin 4)) (c₁ c₂ : Fin Δ)
    (i j : Fin 4) : Finset (Bool × Fin Δ × W) :=
  univ.filter fun t => t.2.1 ≠ c₁ ∧ t.2.1 ≠ c₂ ∧ IsEnd J g (if t.1 then c₁ else c₂) t.2.1 t.2.2 ∧
    ¬ Avail J g part (if t.1 then c₁ else c₂) t.2.1 t.2.2 ∧
    ((part t.2.2).getD 0 = i ∨ (part t.2.2).getD 0 = j)
noncomputable def Slot (J : SimpleGraph W) [DecidableRel J.Adj] (g : W → W → Fin Δ) (part : W → Option (Fin 4)) (c₁ c₂ : Fin Δ) (u : W)
    (l : Fin 4) : Finset W :=
  univ.filter fun x => J.Adj u x ∧ part x = some l ∧ g u x ≠ c₁ ∧ g u x ≠ c₂
lemma bad_card_le {J : SimpleGraph W} {g : W → W → Fin Δ} (hc : Col J g) (part : W → Option (Fin 4))
    {c₁ c₂ : Fin Δ} (h12 : c₁ ≠ c₂) (i j : Fin 4) : (BadS J g part c₁ c₂ i j).card ≤ 8 * Δ := by
  have hfib := Finset.card_eq_sum_card_fiberwise (s := BadS J g part c₁ c₂ i j)
    (t := (univ : Finset (Bool × Fin Δ))) (f := fun t => (t.1, t.2.1))
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  have hq : ∀ q : Bool × Fin Δ,
      ((BadS J g part c₁ c₂ i j).filter fun t => (t.1, t.2.1) = q).card ≤ 4 := by
    rintro ⟨b, c⟩
    set s : Fin Δ := if b then c₁ else c₂ with hs
    by_cases hcs : c = s
    · rw [Finset.card_eq_zero.2]
      · norm_num
      · rw [Finset.filter_eq_empty_iff]
        intro t ht heq
        obtain ⟨-, -, hend, -⟩ := (Finset.mem_filter.1 ht).2
        have e := Prod.mk.inj heq
        rw [e.1, e.2] at hend
        rw [← hs, hcs] at hend
        rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1
    have hsc : s ≠ c := Ne.symm hcs
    refine le_trans (Finset.card_le_card_of_injOn (fun t => t.2.2)
      (t := univ.filter fun x => IsEnd J g s c x ∧
        ¬ AvailA (IsEnd J g s c) (iota J g s c) (fun v => (part v).getD 0) x ∧
        ((part x).getD 0 = i ∨ (part x).getD 0 = j)) ?_ ?_) ?_
    · intro t ht
      rw [Finset.mem_coe, Finset.mem_filter] at ht
      obtain ⟨ht1, heq⟩ := ht
      obtain ⟨-, -, hend, hav, hl⟩ := (Finset.mem_filter.1 ht1).2
      have e := Prod.mk.inj heq
      rw [e.1, e.2] at hend hav
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hend, hav, hl⟩)
    · intro t ht t' ht' h
      rw [Finset.mem_coe, Finset.mem_filter] at ht ht'
      have e := Prod.mk.inj ht.2
      have e' := Prod.mk.inj ht'.2
      obtain ⟨b1, c1', x1⟩ := t
      obtain ⟨b2, c2', x2⟩ := t'
      simp only at e e' h
      rw [e.1, e.2, e'.1, e'.2, h]
    · exact bad_le_four (IsEnd J g s c) (iota J g s c) (fun v => (part v).getD 0)
        (fun x hx => (iota_spec hc hsc hx).2.1) (fun x hx => iota_inv hc hsc hx)
        (fun x hx => (iota_spec hc hsc hx).1) i j
  rw [hfib]
  calc ∑ q : Bool × Fin Δ, _ ≤ ∑ _q : Bool × Fin Δ, 4 := Finset.sum_le_sum (fun q _ => hq q)
    _ = 8 * Δ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
        smul_eq_mul]
      ring
lemma slot_card {J : SimpleGraph W} [DecidableRel J.Adj] {g : W → W → Fin Δ} (hc : Col J g) (part : W → Option (Fin 4))
    (c₁ c₂ : Fin Δ) (u : W) (l : Fin 4) :
    {w | J.Adj u w ∧ part w = some l}.ncard ≤ (Slot J g part c₁ c₂ u l).card + 2 := by
  have e : {w | J.Adj u w ∧ part w = some l}.ncard =
      (univ.filter fun w => J.Adj u w ∧ part w = some l).card := by
    rw [← card_filter_eq_ncard]; convert rfl
  rw [e]
  have hsub : (univ.filter fun w => J.Adj u w ∧ part w = some l) ⊆ Slot J g part c₁ c₂ u l ∪
      ((univ.filter fun w => J.Adj u w ∧ g u w = c₁) ∪ (univ.filter fun w => J.Adj u w ∧ g u w = c₂)) := by
    intro w hw
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hw).2
    by_cases e1 : g u w = c₁
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨mem_univ _, h1, e1⟩))
    by_cases e2 : g u w = c₂
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨mem_univ _, h1, e2⟩))
    exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨mem_univ _, h1, h2, e1, e2⟩)
  have a1 := card_Nc hc c₁ u
  have a2 := card_Nc hc c₂ u
  have b1 : (univ.filter fun w => J.Adj u w ∧ g u w = c₁).card ≤ 1 := by
    have e' : (univ.filter fun w => J.Adj u w ∧ g u w = c₁).card = (if Cov J g c₁ u then 1 else 0) := by
      convert a1
    rw [e']; split_ifs <;> norm_num
  have b2 : (univ.filter fun w => J.Adj u w ∧ g u w = c₂).card ≤ 1 := by
    have e' : (univ.filter fun w => J.Adj u w ∧ g u w = c₂).card = (if Cov J g c₂ u then 1 else 0) := by
      convert a2
    rw [e']; split_ifs <;> norm_num
  have := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  omega
set_option maxHeartbeats 4000000 in
theorem switch_bridge {J : SimpleGraph W} [DecidableRel J.Adj] {part : W → Option (Fin 4)} {p : Fin 4 → ℕ}
    (h4 : (4 : ℝ) ≤ alpha * Δ) (hΔ0 : 0 < Δ) (h : Hyp3 Δ J part p) {i j : Fin 4}
    (hij : SwAdj Δ J part i j) (g : W → W → Fin Δ) (hg : Col J g) {c₁ c₂ : Fin Δ} (h12 : c₁ ≠ c₂) :
    ∃ g' : W → W → Fin Δ, Col J g' ∧ ∀ c l,
      cnt J g' c (fun v => part v = some l) % 2 =
        (cnt J g c (fun v => part v = some l) +
          if (c = c₁ ∨ c = c₂) ∧ (l = i ∨ l = j) then 1 else 0) % 2 := by
  obtain ⟨hP, hsp⟩ := h
  have hdegU : ∀ v, part v = none → J.degree v = Δ := hP.2.1
  have hsp2 := hsp.2
  obtain ⟨hij', hsum⟩ := hij
  have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ0
  set L : W → Prop := fun u => part u = none ∧
    8 * alpha < min (aPart Δ J part u i) (aPart Δ J part u j) with hL
  have hbig : ∀ u, L u → ∀ l, (l = i ∨ l = j) →
      8 * alpha * Δ ≤ ({w | J.Adj u w ∧ part w = some l}.ncard : ℝ) := by
    intro u hu l hl
    have hm := hu.2
    have : 8 * alpha < aPart Δ J part u l := by
      rcases hl with rfl | rfl
      · exact lt_of_lt_of_le hm (min_le_left _ _)
      · exact lt_of_lt_of_le hm (min_le_right _ _)
    unfold aPart at this
    rw [lt_div_iff₀ hΔr] at this
    exact this.le
  have hleaf : ∀ u, L u → ∀ x, J.Adj u x → (part x = some i ∨ part x = some j) →
      ∀ t, J.Adj x t → t = u := by
    intro u hu x hux hx t ht
    obtain ⟨l, hl, hxl⟩ : ∃ l, (l = i ∨ l = j) ∧ part x = some l := by
      rcases hx with hx | hx
      · exact ⟨i, Or.inl rfl, hx⟩
      · exact ⟨j, Or.inr rfl, hx⟩
    obtain ⟨-, hone⟩ := hsp2 u hu.1 l (hbig u hu l hl) x hux hxl
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 hone
    have h1 : t ∈ ({a} : Set W) := ha ▸ ht
    have h2 : u ∈ ({a} : Set W) := ha ▸ hux.symm
    rw [Set.mem_singleton_iff] at h1 h2
    rw [h1, h2]
  have hex : ∃ u, L u ∧ ((Gav J g part c₁ c₂ c₁ i u ∧ Gav J g part c₁ c₂ c₂ j u) ∨
      (Gav J g part c₁ c₂ c₁ j u ∧ Gav J g part c₁ c₂ c₂ i u)) := by
    by_contra hno
    have hfail : ∀ u, L u → (¬ Gav J g part c₁ c₂ c₁ i u ∨ ¬ Gav J g part c₁ c₂ c₂ j u) ∧
        (¬ Gav J g part c₁ c₂ c₁ j u ∨ ¬ Gav J g part c₁ c₂ c₂ i u) := by
      intro u hu
      have := fun h => hno ⟨u, hu, h⟩
      tauto
    set Bad := BadS J g part c₁ c₂ i j with hBad
    set Im : W → Bool → Fin 4 → Finset (Bool × Fin Δ × W) := fun u b l =>
      (Slot J g part c₁ c₂ u l).image (fun x => (b, g u x, x)) with hIm
    set Bu : W → Finset (Bool × Fin Δ × W) := fun u => Bad.filter (fun t => J.Adj u t.2.2) with hBu
    have hIm_sub : ∀ u, L u → ∀ (b : Bool) l, (l = i ∨ l = j) →
        ¬ Gav J g part c₁ c₂ (if b then c₁ else c₂) l u → Im u b l ⊆ Bu u := by
      intro u hu b l hl hG t ht
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨hux, hxl, hx1, hx2⟩ := (Finset.mem_filter.1 hx).2
      have hlf : ∀ t, J.Adj x t → t = u :=
        hleaf u hu x hux (by rcases hl with rfl | rfl; exacts [Or.inl hxl, Or.inr hxl])
      have hsb : (if b then c₁ else c₂) ≠ g u x := by
        cases b
        · exact Ne.symm hx2
        · exact Ne.symm hx1
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨mem_univ _, hx1, hx2, ?_, ?_, ?_⟩, hux⟩
      · right
        refine ⟨⟨u, hux.symm, hg.1 x u hux.symm⟩, ?_⟩
        rintro ⟨w, hw, hwc⟩
        have := hlf w hw
        subst this
        exact hsb (hwc.symm.trans (hg.1 x w hux.symm))
      · intro hA; exact hG ⟨x, hux, hxl, hx1, hx2, hA⟩
      · show (part x).getD 0 = i ∨ (part x).getD 0 = j
        rw [hxl]; exact hl
    have hIm_card : ∀ u b l, (Im u b l).card = (Slot J g part c₁ c₂ u l).card := by
      intro u b l
      apply Finset.card_image_of_injective
      intro x y hxy
      simp only [Prod.mk.injEq] at hxy
      exact hxy.2.2
    have hIm_disj : ∀ u (b : Bool) l (b' : Bool) l', (b ≠ b' ∨ l ≠ l') → Disjoint (Im u b l) (Im u b' l') := by
      intro u b l b' l' hne
      rw [Finset.disjoint_left]
      intro t h1 h2
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 h2
      simp only [Prod.mk.injEq] at hyx
      obtain ⟨e1, -, e3⟩ := hyx
      subst e3
      have a1 := (Finset.mem_filter.1 hx).2.2.1
      have a2 := (Finset.mem_filter.1 hy).2.2.1
      rw [a1] at a2
      rcases hne with hne | hne
      · exact hne e1.symm
      · exact hne (Option.some.inj a2)
    have hpair : ∀ u, L u → ∀ (b : Bool) l (b' : Bool) l', (l = i ∨ l = j) → (l' = i ∨ l' = j) →
        (b ≠ b' ∨ l ≠ l') → ¬ Gav J g part c₁ c₂ (if b then c₁ else c₂) l u →
        ¬ Gav J g part c₁ c₂ (if b' then c₁ else c₂) l' u →
        (Slot J g part c₁ c₂ u l).card + (Slot J g part c₁ c₂ u l').card ≤ (Bu u).card := by
      intro u hu b l b' l' hl hl' hne hG hG'
      rw [← hIm_card u b l, ← hIm_card u b' l', ← Finset.card_union_of_disjoint (hIm_disj u b l b' l' hne)]
      exact Finset.card_le_card (Finset.union_subset (hIm_sub u hu b l hl hG) (hIm_sub u hu b' l' hl' hG'))
    have hslot : ∀ u, L u → ∀ l, (l = i ∨ l = j) →
        Δ * (min (aPart Δ J part u i) (aPart Δ J part u j) - 8 * alpha) ≤
          ((Slot J g part c₁ c₂ u l).card : ℝ) := by
      intro u hu l hl
      have h1 : ({w | J.Adj u w ∧ part w = some l}.ncard : ℝ) ≤ (Slot J g part c₁ c₂ u l).card + 2 := by
        exact_mod_cast slot_card hg part c₁ c₂ u l
      have h2 : min (aPart Δ J part u i) (aPart Δ J part u j) ≤ aPart Δ J part u l := by
        rcases hl with rfl | rfl
        · exact min_le_left _ _
        · exact min_le_right _ _
      have h3 : Δ * aPart Δ J part u l = ({w | J.Adj u w ∧ part w = some l}.ncard : ℝ) := by
        unfold aPart; field_simp
      have h5 : Δ * min (aPart Δ J part u i) (aPart Δ J part u j) ≤ Δ * aPart Δ J part u l :=
        mul_le_mul_of_nonneg_left h2 hΔr.le
      nlinarith
    have hBu2 : ∀ u, L u → 2 * (Δ * (min (aPart Δ J part u i) (aPart Δ J part u j) - 8 * alpha)) ≤
        ((Bu u).card : ℝ) := by
      intro u hu
      have si := hslot u hu i (Or.inl rfl)
      have sj := hslot u hu j (Or.inr rfl)
      have hc : ∀ l l', (l = i ∨ l = j) → (l' = i ∨ l' = j) →
          (Slot J g part c₁ c₂ u l).card + (Slot J g part c₁ c₂ u l').card ≤ (Bu u).card →
          2 * (Δ * (min (aPart Δ J part u i) (aPart Δ J part u j) - 8 * alpha)) ≤ ((Bu u).card : ℝ) := by
        intro l l' hl hl' hle
        have a := hslot u hu l hl
        have b := hslot u hu l' hl'
        have c : ((Slot J g part c₁ c₂ u l).card : ℝ) + (Slot J g part c₁ c₂ u l').card ≤ (Bu u).card := by
          exact_mod_cast hle
        linarith
      rcases hfail u hu with ⟨h1 | h1, h2 | h2⟩
      · exact hc i j (Or.inl rfl) (Or.inr rfl)
          (hpair u hu true i true j (Or.inl rfl) (Or.inr rfl) (Or.inr hij') h1 h2)
      · exact hc i i (Or.inl rfl) (Or.inl rfl)
          (hpair u hu true i false i (Or.inl rfl) (Or.inl rfl) (Or.inl (by decide)) h1 h2)
      · exact hc j j (Or.inr rfl) (Or.inr rfl)
          (hpair u hu false j true j (Or.inr rfl) (Or.inr rfl) (Or.inl (by decide)) h1 h2)
      · exact hc j i (Or.inr rfl) (Or.inl rfl)
          (hpair u hu false j false i (Or.inr rfl) (Or.inl rfl) (Or.inr (Ne.symm hij')) h1 h2)
    set Lfin := univ.filter L with hLfin
    have hdisj : (↑Lfin : Set W).PairwiseDisjoint Bu := by
      intro u hu u' hu' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro t h1 h2
      have hu0 : L u := (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).2
      obtain ⟨ht, hadj⟩ := Finset.mem_filter.1 h1
      obtain ⟨-, hadj'⟩ := Finset.mem_filter.1 h2
      obtain ⟨-, -, hend, -, hl⟩ := (Finset.mem_filter.1 ht).2
      have hpn := end_part hg hdegU hend
      have hx : part t.2.2 = some i ∨ part t.2.2 = some j := by
        cases hp : part t.2.2 with
        | none => exact absurd hp hpn
        | some k =>
          rw [hp] at hl
          simp only [Option.getD_some] at hl
          rcases hl with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
      exact hne (hleaf u hu0 t.2.2 hadj hx u' hadj'.symm).symm
    have hsumB : ∑ u ∈ Lfin, (Bu u).card ≤ Bad.card := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card (Finset.biUnion_subset.2 (fun u _ => Finset.filter_subset _ _))
    have hBad8 : (Bad.card : ℝ) ≤ 8 * Δ := by exact_mod_cast bad_card_le hg part h12 i j
    have hterm : ∀ u, 2 * Δ * (if part u = none then
        max (min (aPart Δ J part u i) (aPart Δ J part u j) - 8 * alpha) 0 else 0) ≤
        (if L u then ((Bu u).card : ℝ) else 0) := by
      intro u
      by_cases hu : L u
      · rw [if_pos hu.1, if_pos hu, max_eq_left (by linarith [hu.2])]
        have := hBu2 u hu
        linarith
      · rw [if_neg hu]
        by_cases hpu : part u = none
        · have : ¬ 8 * alpha < min (aPart Δ J part u i) (aPart Δ J part u j) := fun h' => hu ⟨hpu, h'⟩
          rw [if_pos hpu, max_eq_right (by linarith [not_lt.1 this])]
          simp
        · rw [if_neg hpu]; simp
    have htot : 2 * Δ * (∑ u, if part u = none then
        max (min (aPart Δ J part u i) (aPart Δ J part u j) - 8 * alpha) 0 else 0) ≤ 8 * Δ := by
      rw [Finset.mul_sum]
      calc _ ≤ ∑ u, (if L u then ((Bu u).card : ℝ) else 0) := Finset.sum_le_sum (fun u _ => hterm u)
        _ = ∑ u ∈ Lfin, ((Bu u).card : ℝ) := by rw [Finset.sum_filter]
        _ ≤ (Bad.card : ℝ) := by exact_mod_cast hsumB
        _ ≤ 8 * Δ := hBad8
    nlinarith
  obtain ⟨u, hu, hor⟩ := hex
  have key : ∀ l l', l ≠ l' → (l = i ∨ l = j) → (l' = i ∨ l' = j) →
      Gav J g part c₁ c₂ c₁ l u → Gav J g part c₁ c₂ c₂ l' u →
      ∃ g' : W → W → Fin Δ, Col J g' ∧ ∀ (c : Fin Δ) (l0 : Fin 4),
        {v | part v = some l0 ∧ Cov J g' c v}.ncard % 2 =
          ({v | part v = some l0 ∧ Cov J g c v}.ncard +
            (if (c = c₁ ∨ c = c₂) ∧ (l0 = l ∨ l0 = l') then 1 else 0)) % 2 := by
    rintro l l' hll hl hl' ⟨x, hux, hx, hx1, hx2, hAx⟩ ⟨y, huy, hy, hy1, hy2, hAy⟩
    exact toggle2 hg hdegU h12 (Ne.symm hx1) (Ne.symm hy1) (Ne.symm hx2) (Ne.symm hy2) hux huy rfl rfl
      (hleaf u hu x hux (by rcases hl with rfl | rfl; exacts [Or.inl hx, Or.inr hx]))
      (hleaf u hu y huy (by rcases hl' with rfl | rfl; exacts [Or.inl hy, Or.inr hy])) hll hx hy hAx hAy
  rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨g', hg', hp⟩ := key i j hij' (Or.inl rfl) (Or.inr rfl) ha hb
    exact ⟨g', hg', fun c l => hp c l⟩
  · obtain ⟨g', hg', hp⟩ := key j i (Ne.symm hij') (Or.inr rfl) (Or.inl rfl) ha hb
    refine ⟨g', hg', fun c l => ?_⟩
    have := hp c l
    simp only [cnt]
    by_cases hT : (c = c₁ ∨ c = c₂) ∧ (l = i ∨ l = j)
    · rw [if_pos hT]; rw [if_pos ⟨hT.1, hT.2.symm⟩] at this; exact this
    · rw [if_neg hT]; rw [if_neg (fun h => hT ⟨h.1, h.2.symm⟩)] at this; exact this
end SwitchNew
section Steps
variable {W : Type} [Fintype W] {Δ : ℕ} (J : SimpleGraph W) [DecidableRel J.Adj]
  (part : W → Option (Fin 4)) (p : Fin 4 → ℕ)
theorem detach (hΔ : 2 ^ 51 ≤ Δ) (h : HypP Δ J part p) (hn : Near Δ J part p) :
    Hyp3 Δ (Jd Δ J part) (partd Δ J part) p ∧ Near Δ (Jd Δ J part) (partd Δ J part) p := by
  unfold HypP at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hα : 0 ≤ alpha * Δ := mul_nonneg alpha_nonneg (Nat.cast_nonneg _)
  refine ⟨?_, near_d J part p hn⟩
  unfold Hyp3 HypP
  exact ⟨⟨hyp1_d' J part h1, hyp2_d J part h2, hyp3_d J part h3, hyp4_d J part hΔ h4,
    hyp5_d J part h5, hyp6_d J part p h6, cutOdd_d J part p h7, cutEven_d J part p h8⟩,
    sparse_d J part hα h3⟩
theorem lift (hB1 : B1H) (hΔ : 2 ^ 51 ≤ Δ) (h : HypP Δ J part p)
    (g : Wd Δ J part → Wd Δ J part → Fin Δ) (hg : Col (Jd Δ J part) g)
    (hgood : ∀ c, Good (Jd Δ J part) (partd Δ J part) p g c) :
    ∃ f : W → W → Fin Δ, Col J f ∧ ∀ c, Good J part p f c := by
  have hΔ0 : 0 < Δ := (pow_pos (by norm_num) _).trans_le hΔ
  have h4a := four_le_alpha_mul (Δ := Δ) hΔ
  clear hΔ
  unfold HypP at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hb := hB1 Δ 4 (Wd Δ J part) (Jd Δ J part) (partd Δ J part) (fun _ => false) (fun _ => 0)
    (fun _ => 0) g
  dsimp only at hb
  obtain ⟨g1, hg1c, hg1U, hg1n, -, hg1sz⟩ := hb hg (fun c u hu => (hgood c).1 u hu)
    (by
      intro i c c'
      show {v | partd Δ J part v = some i ∧ Cov (Jd Δ J part) g c v}.ncard % 2 =
        {v | partd Δ J part v = some i ∧ Cov (Jd Δ J part) g c' v}.ncard % 2
      have a1 := (hgood c).2 i
      have a2 := (hgood c').2 i
      simp only [cnt] at a1 a2
      omega)
    (fun i hi => absurd hi (by simp))
  have hsz' : ∀ c c', {v | Cov (Jd Δ J part) g1 c v}.ncard ≤ {v | Cov (Jd Δ J part) g1 c' v}.ncard + 8 := by
    intro c c'
    have hc0 : (Finset.univ.filter fun i : Fin 4 => ((fun _ => false) i : Bool) = true).card = 0 := by
      simp
    have h := hg1sz c c'
    rw [hc0] at h
    exact le_of_le_of_eq h rfl
  have hbound := size_bound J part hΔ0 hg1c (hyp5_d J part h5) hsz'
  obtain ⟨f', hf', hI2, hI3, hI4⟩ := lift_ind J part h4a h4 hg1c
    (fun c w hw => hg1U c (Sum.inl w) hw) hbound Finset.univ
  rw [Finset.coe_univ] at hf' hI2 hI3 hI4
  have hll : ∀ x y, (Jdd Δ J part Set.univ).Adj (Sum.inl x) (Sum.inl y) ↔ J.Adj x y := by
    intro x y
    simp only [jdd_ll, Set.mem_univ, imp_true_iff, and_true]
  have hlr : ∀ x (e : {e : W × W // e ∈ LinkE Δ J part}),
      ¬ (Jdd Δ J part Set.univ).Adj (Sum.inl x) (Sum.inr e) := by
    intro x e hxe; exact ((jdd_lr J part).1 hxe).2 (Set.mem_univ _)
  have hcovI : ∀ c x, Cov J (fun x y => f' (Sum.inl x) (Sum.inl y)) c x ↔
      Cov (Jdd Δ J part Set.univ) f' c (Sum.inl x) := by
    intro c x
    constructor
    · rintro ⟨w, hw, hc⟩; exact ⟨Sum.inl w, (hll x w).2 hw, hc⟩
    · rintro ⟨b, hb, hc⟩
      rcases b with w | e
      · exact ⟨w, (hll x w).1 hb, hc⟩
      · exact absurd hb (hlr x e)
  have hcovR : ∀ c (e : {e : W × W // e ∈ LinkE Δ J part}),
      ¬ Cov (Jdd Δ J part Set.univ) f' c (Sum.inr e) := by
    rintro c e ⟨b, hb, _⟩
    rcases b with w | e'
    · exact hlr w e hb.symm
    · exact jdd_rr J part hb
  refine ⟨fun x y => f' (Sum.inl x) (Sum.inl y), ⟨?_, ?_⟩, fun c => ⟨?_, fun i => ?_⟩⟩
  · intro v w hvw; exact hf'.1 _ _ ((hll v w).2 hvw)
  · intro v w w' hw hw' hc
    exact Sum.inl.inj (hf'.2 (Sum.inl v) (Sum.inl w) (Sum.inl w') ((hll v w).2 hw) ((hll v w').2 hw') hc)
  · intro u hu; exact (hcovI c u).2 (hI4 c u hu)
  · have hset : {a | partd Δ J part a = some i ∧ Cov (Jdd Δ J part Set.univ) f' c a} =
        Sum.inl '' {v | part v = some i ∧ Cov J (fun x y => f' (Sum.inl x) (Sum.inl y)) c v} := by
      ext a
      rcases a with x | e
      · simp only [Set.mem_setOf_eq, Set.mem_image, partd_inl]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨x, ⟨h1, (hcovI c x).2 h2⟩, rfl⟩
        · rintro ⟨x', ⟨h1, h2⟩, hx⟩
          have : x' = x := Sum.inl.inj hx
          subst this; exact ⟨h1, (hcovI c x').1 h2⟩
      · simp only [Set.mem_setOf_eq, Set.mem_image]
        constructor
        · rintro ⟨_, h2⟩; exact absurd h2 (hcovR c e)
        · rintro ⟨x', _, hx⟩; exact absurd hx (by simp)
    have hcnt : cnt J (fun x y => f' (Sum.inl x) (Sum.inl y)) c (fun v => part v = some i) =
        cnt (Jdd Δ J part Set.univ) f' c (fun a => partd Δ J part a = some i) := by
      unfold cnt
      rw [hset, Set.ncard_image_of_injective _ Sum.inl_injective]
    rw [hcnt, hI3 c i]
    have a1 := (hgood c).2 i
    have a2 : {v | partd Δ J part v = some i ∧ Cov (Jd Δ J part) g1 c v}.ncard % 2 =
        {v | partd Δ J part v = some i ∧ Cov (Jd Δ J part) g c v}.ncard % 2 := hg1n i c
    simp only [cnt] at a1 ⊢
    omega
theorem switch (hΔ : 2 ^ 51 ≤ Δ) (h : Hyp3 Δ J part p) {i j : Fin 4}
    (hij : SwAdj Δ J part i j) (g : W → W → Fin Δ) (hg : Col J g) {c₁ c₂ : Fin Δ} (h12 : c₁ ≠ c₂) :
    ∃ g' : W → W → Fin Δ, Col J g' ∧ ∀ c l,
      cnt J g' c (fun v => part v = some l) % 2 =
        (cnt J g c (fun v => part v = some l) +
          if (c = c₁ ∨ c = c₂) ∧ (l = i ∨ l = j) then 1 else 0) % 2 :=
  switch_bridge (four_le_alpha_mul (Δ := Δ) hΔ) ((pow_pos (by norm_num) _).trans_le hΔ) h hij g hg h12
lemma card_filter_nc {α : Type*} [Fintype α] (q : α → Prop) [DecidablePred q] :
    (univ.filter q).card = {a | q a}.ncard := by
  convert card_filter_eq_ncard q
lemma alpha_pos : 0 < alpha := by unfold alpha; positivity
lemma alpha_small : alpha ≤ 1 / 10 := by
  unfold alpha
  exact one_div_le_one_div_of_le (by norm_num) (by norm_num)
lemma alpha_le_hundredth : alpha ≤ 1 / 100 := by
  unfold alpha
  exact one_div_le_one_div_of_le (by norm_num) (by norm_num)
theorem select_prep (hΔ : 2 ^ 51 ≤ Δ) (h : Hyp3 Δ J part p) :
    ∃ (lab0 : W → Fin 4) (U1 : Finset W),
      (∀ v i, part v = some i → lab0 v = rep (SwAdj Δ J part) i) ∧ (∀ u ∈ U1, part u = none) ∧
      (∑ u ∈ U1, ({w | J.Adj u w ∧ lab0 u ≠ lab0 w}.ncard : ℝ)) ≤ 1152 / 47 * Δ ∧
      (∀ v, v ∉ U1 → ({w | J.Adj v w ∧ lab0 v ≠ lab0 w}.ncard : ℝ) ≤ 1200 * alpha * Δ) ∧
      (∀ u ∈ U1, 1200 * alpha * Δ ≤ ({w | J.Adj u w ∧ lab0 u ≠ lab0 w}.ncard : ℝ)) ∧
      ∀ u ∈ U1, ({w | J.Adj u w ∧ ¬ (part w ≠ none ∧ {x | J.Adj w x}.ncard = 1)}.ncard : ℝ) ≤
        17 * alpha * Δ := by
  classical
  have h100 : 800 ≤ Δ := le_trans (by norm_num) hΔ
  clear hΔ
  have h100R : (800:ℝ) ≤ Δ := by exact_mod_cast h100
  have hΔpos : (0:ℝ) < Δ := by linarith
  have hαpos := alpha_pos
  have hαs := alpha_small
  have hα100 := alpha_le_hundredth
  obtain ⟨⟨hadj, hdegU, hUcard, hdegV, -, -, -, -⟩, -, hsp2⟩ := h
  set R := SwAdj Δ J part with hR
  set N : W → Fin 4 → ℕ := fun u i => {w | J.Adj u w ∧ part w = some i}.ncard with hN
  have hdens : ∀ u, ∃ i, ∀ j, N u j ≤ N u i := by
    intro u
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image (univ : Finset (Fin 4)) (fun j => N u j) univ_nonempty
    exact ⟨i, fun j => hi j (mem_univ j)⟩
  choose dens hdens using hdens
  set lab0 : W → Fin 4 := fun v => rep R ((part v).getD (dens v)) with hlab0
  have hl0some : ∀ v i, part v = some i → lab0 v = rep R i := by
    intro v i hv; simp [hlab0, hv]
  have hl0none : ∀ v, part v = none → lab0 v = rep R (dens v) := by
    intro v hv; simp [hlab0, hv]
  set U1 : Finset W := univ.filter fun u => part u = none ∧
    1200 * alpha * Δ < ({w | J.Adj u w ∧ lab0 u ≠ lab0 w}.ncard : ℝ) with hU1
  set Ufin : Finset W := univ.filter fun w => part w = none with hUfin
  have hUfinR : (Ufin.card : ℝ) ≤ alpha * Δ := by
    have : Ufin.card = {u | part u = none}.ncard := card_filter_nc _
    rw [this]; exact hUcard
  set nbi : W → Fin 4 → Finset W := fun u i => univ.filter fun w => J.Adj u w ∧ part w = some i with hnbi
  have hnbiN : ∀ u i, (nbi u i).card = N u i := by
    intro u i; exact card_filter_nc (fun w => J.Adj u w ∧ part w = some i)
  have hD : ∀ u, part u = none → (Δ : ℝ) ≤ alpha * Δ + 4 * N u (dens u) := by
    intro u hu
    have hnb : (univ.filter fun w => J.Adj u w).card = Δ := by
      rw [card_filter_nc (fun w => J.Adj u w), ← deg_eq_ncard]; exact hdegU u hu
    have hsub : (univ.filter fun w => J.Adj u w) ⊆ Ufin ∪ univ.biUnion (nbi u) := by
      intro w hw
      have hw' := (Finset.mem_filter.1 hw).2
      cases hpw : part w with
      | none => exact Finset.mem_union_left _ (by simp [hUfin, hpw])
      | some i => exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, mem_univ _, by simp [hnbi, hw', hpw]⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_biUnion_le (s := (univ : Finset (Fin 4))) (t := nbi u)
    have h3 : ∑ i : Fin 4, (nbi u i).card ≤ 4 * N u (dens u) := by
      calc ∑ i : Fin 4, (nbi u i).card = ∑ i : Fin 4, N u i := by simp only [hnbiN]
        _ ≤ ∑ i : Fin 4, N u (dens u) := Finset.sum_le_sum (fun i _ => hdens u i)
        _ = 4 * N u (dens u) := by simp
    have h4 : Δ ≤ Ufin.card + 4 * N u (dens u) := by
      rw [hnb] at h1; omega
    have h4R : (Δ:ℝ) ≤ Ufin.card + 4 * N u (dens u) := by exact_mod_cast h4
    linarith
  have hCross : ∀ u, part u = none → ({w | J.Adj u w ∧ lab0 u ≠ lab0 w}.ncard : ℝ) ≤
      alpha * Δ + ∑ j ∈ univ.filter (fun j => ¬ Relation.EqvGen R (dens u) j), (N u j : ℝ) := by
    intro u hu
    have hsub : (univ.filter fun w => J.Adj u w ∧ lab0 u ≠ lab0 w) ⊆
        Ufin ∪ (univ.filter (fun j => ¬ Relation.EqvGen R (dens u) j)).biUnion (nbi u) := by
      intro w hw
      obtain ⟨hw1, hw2⟩ := (Finset.mem_filter.1 hw).2
      cases hpw : part w with
      | none => exact Finset.mem_union_left _ (by simp [hUfin, hpw])
      | some i =>
        refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, ?_, by simp [hnbi, hw1, hpw]⟩)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro he
        apply hw2
        rw [hl0none u hu, hl0some w i hpw]
        exact rep_eq_of_eqv R he
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_biUnion_le (s := (univ.filter (fun j => ¬ Relation.EqvGen R (dens u) j))) (t := nbi u)
    have h3 : (univ.filter fun w => J.Adj u w ∧ lab0 u ≠ lab0 w).card =
        {w | J.Adj u w ∧ lab0 u ≠ lab0 w}.ncard := by
      exact card_filter_nc (fun w => J.Adj u w ∧ lab0 u ≠ lab0 w)
    have h4 : {w | J.Adj u w ∧ lab0 u ≠ lab0 w}.ncard ≤ Ufin.card +
        ∑ j ∈ univ.filter (fun j => ¬ Relation.EqvGen R (dens u) j), N u j := by
      rw [← h3]
      refine h1.trans (Nat.add_le_add_left (h2.trans (le_of_eq ?_)) _)
      apply Finset.sum_congr rfl; intro j _; exact hnbiN u j
    have h4R : ({w | J.Adj u w ∧ lab0 u ≠ lab0 w}.ncard : ℝ) ≤ Ufin.card +
        ∑ j ∈ univ.filter (fun j => ¬ Relation.EqvGen R (dens u) j), (N u j : ℝ) := by exact_mod_cast h4
    linarith
  have hout4 : ∀ u, ∀ B : ℝ, (∀ j ∈ univ.filter (fun j => ¬ Relation.EqvGen R (dens u) j), (N u j : ℝ) ≤ B) →
      0 ≤ B → ∑ j ∈ univ.filter (fun j => ¬ Relation.EqvGen R (dens u) j), (N u j : ℝ) ≤ 4 * B := by
    intro u B hB hB0
    calc _ ≤ ∑ j ∈ univ.filter (fun j => ¬ Relation.EqvGen R (dens u) j), B := Finset.sum_le_sum hB
      _ = ((univ.filter (fun j => ¬ Relation.EqvGen R (dens u) j)).card : ℝ) * B := by simp
      _ ≤ 4 * B := by
        apply mul_le_mul_of_nonneg_right _ hB0
        have : (univ.filter (fun j => ¬ Relation.EqvGen R (dens u) j)).card ≤ 4 :=
          (Finset.card_le_univ _).trans (by simp)
        exact_mod_cast this
  refine ⟨lab0, U1, hl0some, fun u hu => (Finset.mem_filter.1 hu).2.1, ?_, ?_, ?_, ?_⟩
  ·
    set tau : Fin 4 → Fin 4 → W → ℝ := fun i j u =>
      if part u = none then max (min (aPart Δ J part u i) (aPart Δ J part u j) - 8 * alpha) 0 else 0
      with htau
    have htau0 : ∀ i j u, 0 ≤ tau i j u := by
      intro i j u; simp only [htau]; split_ifs <;> simp
    have htau_symm : ∀ i j u, tau i j u = tau j i u := by
      intro i j u; simp only [htau, min_comm]
    have haP : ∀ u i, aPart Δ J part u i = (N u i : ℝ) / Δ := fun u i => rfl
    set S : W → Finset (Fin 4) := fun u => univ.filter (fun j => ¬ Relation.EqvGen R (dens u) j) with hSdef
    set T : W → ℝ := fun u => ∑ j ∈ S u, tau (dens u) j u with hT
    have hcharge : ∀ u, part u = none → ∀ j, (N u j : ℝ) ≤ 8 * alpha * Δ + Δ * tau (dens u) j u := by
      intro u hu j
      have hmin : min (aPart Δ J part u (dens u)) (aPart Δ J part u j) = (N u j : ℝ) / Δ := by
        rw [haP, haP]
        apply min_eq_right
        exact div_le_div_of_nonneg_right (by exact_mod_cast hdens u j) hΔpos.le
      have e1 : tau (dens u) j u = max ((N u j : ℝ) / Δ - 8 * alpha) 0 := by
        simp only [htau, if_pos hu, hmin]
      have e2 : (N u j : ℝ) / Δ - 8 * alpha ≤ max ((N u j : ℝ) / Δ - 8 * alpha) 0 := le_max_left _ _
      have e3 : Δ * ((N u j : ℝ) / Δ) = N u j := by field_simp
      rw [e1]
      nlinarith
    have hS3 : ∀ u, (S u).card ≤ 3 := by
      intro u
      have hsub : S u ⊆ univ.erase (dens u) := by
        intro j hj
        refine Finset.mem_erase.2 ⟨?_, mem_univ _⟩
        rintro rfl
        exact (Finset.mem_filter.1 hj).2 (Relation.EqvGen.refl _)
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin] at this
      exact this
    have hfibU : ∀ u ∈ U1, ({w | J.Adj u w ∧ lab0 u ≠ lab0 w}.ncard : ℝ) ≤ 48 / 47 * (Δ * T u) := by
      intro u hu
      obtain ⟨hpu, hheavy⟩ := (Finset.mem_filter.1 hu).2
      have hc := hCross u hpu
      have h1 : ∑ j ∈ S u, (N u j : ℝ) ≤ 24 * alpha * Δ + Δ * T u := by
        calc ∑ j ∈ S u, (N u j : ℝ) ≤ ∑ j ∈ S u, (8 * alpha * Δ + Δ * tau (dens u) j u) :=
              Finset.sum_le_sum (fun j _ => hcharge u hpu j)
          _ = (S u).card * (8 * alpha * Δ) + Δ * T u := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          _ ≤ 3 * (8 * alpha * Δ) + Δ * T u := by
              have : ((S u).card : ℝ) ≤ 3 := by exact_mod_cast hS3 u
              have h0 : 0 ≤ 8 * alpha * Δ := by positivity
              nlinarith
          _ = 24 * alpha * Δ + Δ * T u := by ring
      have hα0 : 0 ≤ alpha * Δ := by positivity
      linarith
    have hTle : ∀ u, T u ≤ ∑ q ∈ (univ.filter fun q : Fin 4 × Fin 4 => q.1 < q.2 ∧ ¬ Relation.EqvGen R q.1 q.2),
        tau q.1 q.2 u := by
      intro u
      set e : Fin 4 → Fin 4 × Fin 4 := fun j => if dens u < j then (dens u, j) else (j, dens u) with he
      have hne : ∀ j ∈ S u, j ≠ dens u := by
        intro j hj h; rw [h] at hj; exact (Finset.mem_filter.1 hj).2 (Relation.EqvGen.refl _)
      have hinj : Set.InjOn e (S u) := by
        intro j hj j' hj' h
        simp only [he] at h
        have a := hne j hj
        have a' := hne j' hj'
        split_ifs at h with h1 h2 h2
        · exact (Prod.mk.inj h).2
        · exfalso; have := (Prod.mk.inj h).1; exact a' this.symm
        · exfalso; have := (Prod.mk.inj h).1; exact a this
        · exact (Prod.mk.inj h).1
      have hval : ∀ j ∈ S u, tau (dens u) j u = tau (e j).1 (e j).2 u := by
        intro j _
        simp only [he]
        split_ifs
        · rfl
        · exact htau_symm _ _ _
      have hmaps : ∀ j ∈ S u, e j ∈ (univ.filter fun q : Fin 4 × Fin 4 => q.1 < q.2 ∧ ¬ Relation.EqvGen R q.1 q.2) := by
        intro j hj
        have hnr := (Finset.mem_filter.1 hj).2
        have a := hne j hj
        simp only [he, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with h1
        · exact ⟨h1, hnr⟩
        · refine ⟨lt_of_le_of_ne (not_lt.1 h1) a, fun h' => hnr (Relation.EqvGen.symm _ _ h')⟩
      calc T u = ∑ j ∈ S u, tau (e j).1 (e j).2 u := Finset.sum_congr rfl hval
        _ = ∑ q ∈ (S u).image e, tau q.1 q.2 u := by rw [Finset.sum_image hinj]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
              (fun q hq => by obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hq; exact hmaps j hj)
              (fun q _ _ => htau0 _ _ _)
    have hS : ∀ i j, ¬ Relation.EqvGen R i j → ∑ u, tau i j u ≤ 4 := by
      intro i j hij
      have hne : i ≠ j := by rintro rfl; exact hij (Relation.EqvGen.refl _)
      have hns : ¬ SwAdj Δ J part i j := fun hsw => hij (Relation.EqvGen.rel _ _ hsw)
      refine not_lt.1 (fun hlt => hns ⟨hne, ?_⟩)
      simp only [htau] at hlt
      exact hlt
    have hNP : (univ.filter fun q : Fin 4 × Fin 4 => q.1 < q.2 ∧ ¬ Relation.EqvGen R q.1 q.2).card ≤ 6 := by
      have hsub : (univ.filter fun q : Fin 4 × Fin 4 => q.1 < q.2 ∧ ¬ Relation.EqvGen R q.1 q.2) ⊆
          univ.filter fun q : Fin 4 × Fin 4 => q.1 < q.2 := by
        intro q hq; simp only [Finset.mem_filter] at hq ⊢; exact ⟨hq.1, hq.2.1⟩
      exact (Finset.card_le_card hsub).trans (by decide)
    have hTsum : ∑ u ∈ U1, T u ≤ 24 := by
      calc ∑ u ∈ U1, T u ≤ ∑ u ∈ U1, ∑ q ∈ (univ.filter fun q : Fin 4 × Fin 4 => q.1 < q.2 ∧
            ¬ Relation.EqvGen R q.1 q.2), tau q.1 q.2 u := Finset.sum_le_sum (fun u _ => hTle u)
        _ = ∑ q ∈ (univ.filter fun q : Fin 4 × Fin 4 => q.1 < q.2 ∧ ¬ Relation.EqvGen R q.1 q.2),
            ∑ u ∈ U1, tau q.1 q.2 u := Finset.sum_comm
        _ ≤ ∑ q ∈ (univ.filter fun q : Fin 4 × Fin 4 => q.1 < q.2 ∧ ¬ Relation.EqvGen R q.1 q.2),
            (4 : ℝ) := by
            apply Finset.sum_le_sum
            intro q hq
            refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun u _ _ => htau0 _ _ _)) (hS _ _ (Finset.mem_filter.1 hq).2.2)
        _ ≤ 6 * 4 := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have : ((univ.filter fun q : Fin 4 × Fin 4 => q.1 < q.2 ∧
                ¬ Relation.EqvGen R q.1 q.2).card : ℝ) ≤ 6 := by exact_mod_cast hNP
            nlinarith
        _ = 24 := by norm_num
    calc ∑ u ∈ U1, ({w | J.Adj u w ∧ lab0 u ≠ lab0 w}.ncard : ℝ) ≤ ∑ u ∈ U1, 48 / 47 * (Δ * T u) :=
          Finset.sum_le_sum hfibU
      _ = 48 / 47 * Δ * ∑ u ∈ U1, T u := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; ring
      _ ≤ 48 / 47 * Δ * 24 := mul_le_mul_of_nonneg_left hTsum (by positivity)
      _ = 1152 / 47 * Δ := by ring
  ·
    intro v hv
    by_cases hpv : part v = none
    · by_contra hlt
      exact hv (Finset.mem_filter.2 ⟨mem_univ _, hpv, not_le.1 hlt⟩)
    · have h1 : ({w | J.Adj v w ∧ lab0 v ≠ lab0 w}.ncard : ℝ) ≤ (J.degree v : ℝ) := by
        rw [deg_eq_ncard J v]
        have hs : {w | J.Adj v w ∧ lab0 v ≠ lab0 w} ⊆ {w | J.Adj v w} := fun w hw => hw.1
        exact_mod_cast Set.ncard_le_ncard hs (Set.toFinite _)
      have := hdegV v hpv
      nlinarith [mul_pos hαpos hΔpos]
  · intro u hu
    exact (Finset.mem_filter.1 hu).2.2.le
  ·
    intro u hu
    obtain ⟨hpu, hheavy⟩ := (Finset.mem_filter.1 hu).2
    have hα0 : 0 ≤ alpha * Δ := by positivity
    have hdensbig : 8 * alpha * Δ ≤ (N u (dens u) : ℝ) := by
      have h1 := hD u hpu
      have h2 : alpha * Δ ≤ 1 / 100 * Δ := mul_le_mul_of_nonneg_right hα100 hΔpos.le
      linarith
    set S : Finset (Fin 4) := univ.filter (fun j => ¬ Relation.EqvGen R (dens u) j) with hSdef
    have hj0 : ∃ j0 ∈ S, 8 * alpha * Δ ≤ (N u j0 : ℝ) := by
      by_contra hno
      push Not at hno
      have h4 := hout4 u (8 * alpha * Δ) (fun j hj => (hno j hj).le) (by positivity)
      have hc := hCross u hpu
      linarith
    obtain ⟨j0, hj0S, hj0big⟩ := hj0
    have hj0ne : j0 ≠ dens u := by
      intro h; rw [h] at hj0S; exact (Finset.mem_filter.1 hj0S).2 (Relation.EqvGen.refl _)
    set small : Finset (Fin 4) := univ.filter fun i => (N u i : ℝ) < 8 * alpha * Δ with hsmall
    have hsmall2 : small.card ≤ 2 := by
      have hsub : small ⊆ (univ.erase (dens u)).erase j0 := by
        intro i hi
        have hi' := (Finset.mem_filter.1 hi).2
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, mem_univ _⟩⟩
        · rintro rfl; linarith
        · rintro rfl; linarith
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hj0ne, mem_univ _⟩),
        Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin] at this
      omega
    have hsub : (univ.filter fun w => J.Adj u w ∧ ¬ (part w ≠ none ∧ {x | J.Adj w x}.ncard = 1)) ⊆
        Ufin ∪ small.biUnion (nbi u) := by
      intro w hw
      obtain ⟨hw1, hw2⟩ := (Finset.mem_filter.1 hw).2
      cases hpw : part w with
      | none => exact Finset.mem_union_left _ (by simp [hUfin, hpw])
      | some i =>
        refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, ?_, by simp [hnbi, hw1, hpw]⟩)
        simp only [hsmall, Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hbig
        exact hw2 (hsp2 u hpu i (not_lt.1 hbig) w hw1 hpw)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_biUnion_le (s := small) (t := nbi u)
    have h3 : (univ.filter fun w => J.Adj u w ∧ ¬ (part w ≠ none ∧ {x | J.Adj w x}.ncard = 1)).card =
        {w | J.Adj u w ∧ ¬ (part w ≠ none ∧ {x | J.Adj w x}.ncard = 1)}.ncard :=
      card_filter_nc (fun w => J.Adj u w ∧ ¬ (part w ≠ none ∧ {x | J.Adj w x}.ncard = 1))
    have h4 : ({w | J.Adj u w ∧ ¬ (part w ≠ none ∧ {x | J.Adj w x}.ncard = 1)}.ncard : ℝ) ≤
        Ufin.card + ∑ i ∈ small, (N u i : ℝ) := by
      rw [← h3]
      have : (univ.filter fun w => J.Adj u w ∧ ¬ (part w ≠ none ∧ {x | J.Adj w x}.ncard = 1)).card ≤
          Ufin.card + ∑ i ∈ small, N u i := by
        refine h1.trans (Nat.add_le_add_left (h2.trans (le_of_eq ?_)) _)
        apply Finset.sum_congr rfl; intro j _; exact hnbiN u j
      exact_mod_cast this
    have h5 : ∑ i ∈ small, (N u i : ℝ) ≤ 16 * alpha * Δ := by
      calc ∑ i ∈ small, (N u i : ℝ) ≤ ∑ i ∈ small, 8 * alpha * Δ :=
            Finset.sum_le_sum (fun i hi => (Finset.mem_filter.1 hi).2.le)
        _ = (small.card : ℝ) * (8 * alpha * Δ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * (8 * alpha * Δ) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast hsmall2
        _ = 16 * alpha * Δ := by ring
    linarith
theorem stepX (hC5 : C5H)
    (hΔ : 2 ^ 51 ≤ Δ) (K : SimpleGraph W) (lab : W → Fin 4) (p' : Fin 4 → ℕ)
    (φ : W → W → Fin Δ) (M R0 : Finset (Fin Δ)) (hX : XHyp Δ K lab p' φ M R0) :
    ∃ (φ' : W → W → Fin Δ) (Sel : Finset (Fin Δ)), XConcl Δ K lab p' φ φ' Sel := by
  exact StepXP.stepX_impl hC5 hΔ K lab p' φ M R0 hX
theorem step6 (hΔ : 2 ^ 51 ≤ Δ) (h : Hyp3 Δ J part p) (lab : W → Fin 4)
    (hlab : ∀ v i, part v = some i → lab v = rep (SwAdj Δ J part) i)
    (φ φ' : W → W → Fin Δ) (Sel : Finset (Fin Δ))
    (hc : XConcl Δ (crossG J lab) lab (pAssign part p (rep (SwAdj Δ J part)) lab) φ φ' Sel) :
    ∃ g : W → W → Fin Δ, Col J g ∧ CombGood Δ J part p (rep (SwAdj Δ J part)) g := by
  clear hΔ
  obtain ⟨hφ', _, _, hpar, hbd⟩ := hc
  have hdegU : ∀ u, part u = none → J.degree u = Δ := h.1.2.1
  have hdegV : ∀ v, part v ≠ none → (J.degree v : ℝ) ≤ alpha * Δ := h.1.2.2.2.1
  have hsp : ∀ u, part u = none →
      ({w | J.Adj u w ∧ ¬ (part w ≠ none ∧ {x | J.Adj w x}.ncard = 1)}.ncard : ℝ) ≤ 41 * alpha * Δ := h.2.1
  have hα0 := alpha_nonneg
  have hαh := alpha_le_half
  have hΔ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have hdeg : ∀ v, {w | J.Adj v w}.ncard = J.degree v := fun v => (deg_eq_ncard J v).symm
  have hAe : ∀ x, (({w | AeE J part lab x w}.ncard : ℕ) : ℝ) ≤ 41 * alpha * Δ := by
    intro x
    by_cases hx : part x = none
    · have hsub : {w | AeE J part lab x w} ⊆
          {w | J.Adj x w ∧ ¬ (part w ≠ none ∧ {y | J.Adj w y}.ncard = 1)} := by
        intro w hw
        refine ⟨hw.1, fun hl => hw.2.2.2 ?_⟩
        exact ⟨hw.1, hw.2.1, Or.inl ⟨hx, hl⟩⟩
      exact le_trans (by exact_mod_cast Set.ncard_le_ncard hsub (Set.toFinite _)) (hsp x hx)
    · have hsub : {w | AeE J part lab x w} ⊆ {w | J.Adj x w} := fun w hw => hw.1
      have h1 : ({w | AeE J part lab x w}.ncard : ℝ) ≤ J.degree x := by
        rw [← hdeg]; exact_mod_cast Set.ncard_le_ncard hsub (Set.toFinite _)
      have := hdegV x hx
      nlinarith [mul_nonneg hα0 hΔ0]
  set K := crossG J lab with hK
  have hle1 : K ≤ J1g J part lab := by
    intro x y hxy
    exact J1g_adj.2 (Or.inl hxy)
  obtain ⟨g1, hg1, hg1ext, hg1cov, hg1S, hg1par⟩ :=
    greedySel Sel _ K (J1g J part lab) φ' rfl hle1 hφ' (by
      intro u v huv hnuv
      have hAu : AeE J part lab u v := by
        rcases J1g_adj.1 huv with h1 | h1
        · exact absurd h1 hnuv
        · exact h1
      have hsu : {w | (J1g J part lab).Adj u w ∧ ¬ K.Adj u w}.ncard ≤ {w | AeE J part lab u w}.ncard := by
        apply Set.ncard_le_ncard _ (Set.toFinite _)
        intro w ⟨h1, h2⟩
        rcases J1g_adj.1 h1 with h3 | h3
        · exact absurd h3 h2
        · exact h3
      have hsv : {w | (J1g J part lab).Adj v w ∧ ¬ K.Adj v w}.ncard ≤ {w | AeE J part lab v w}.ncard := by
        apply Set.ncard_le_ncard _ (Set.toFinite _)
        intro w ⟨h1, h2⟩
        rcases J1g_adj.1 h1 with h3 | h3
        · exact absurd h3 h2
        · exact h3
      have hu := hbd u
      have hv := hbd v
      have h1 := hAe u
      have h2 := hAe v
      have e1 : (({w | (J1g J part lab).Adj u w ∧ ¬ K.Adj u w}.ncard : ℕ) : ℝ) ≤ 41 * alpha * Δ :=
        le_trans (by exact_mod_cast hsu) h1
      have e2 : (({w | (J1g J part lab).Adj v w ∧ ¬ K.Adj v w}.ncard : ℕ) : ℝ) ≤ 41 * alpha * Δ :=
        le_trans (by exact_mod_cast hsv) h2
      have key : ((aSel K φ' Sel u + {w | (J1g J part lab).Adj u w ∧ ¬ K.Adj u w}.ncard +
          (aSel K φ' Sel v + {w | (J1g J part lab).Adj v w ∧ ¬ K.Adj v w}.ncard) : ℕ) : ℝ) < Sel.card := by
        push_cast
        unfold aSel
        linarith
      have := (by exact_mod_cast key : aSel K φ' Sel u + {w | (J1g J part lab).Adj u w ∧ ¬ K.Adj u w}.ncard +
          (aSel K φ' Sel v + {w | (J1g J part lab).Adj v w ∧ ¬ K.Adj v w}.ncard) < Sel.card)
      omega)
  have hJ2le : J2g J part lab ≤ J := by
    intro x y hxy
    rcases J2g_adj.1 hxy with (h1 | h1) | h1
    · exact h1.1
    · exact h1.1
    · exact h1.1
  have hle12 : J1g J part lab ≤ J2g J part lab := by
    intro x y hxy
    exact J2g_adj.2 (Or.inl (J1g_adj.1 hxy))
  obtain ⟨g2, hg2, hg2ext, hg2cov, hg2par⟩ :=
    greedy _ (J1g J part lab) (J2g J part lab) g1 rfl hle12 hg1 (by
      intro u v huv hnuv
      have hL : LkE J part lab u v := by
        rcases J2g_adj.1 huv with (h1 | h1) | h1
        · exact absurd (J1g_adj.2 (Or.inl h1)) hnuv
        · exact absurd (J1g_adj.2 (Or.inr h1)) hnuv
        · exact h1
      have hdu : {w | (J2g J part lab).Adj u w}.ncard ≤ {w | J.Adj u w}.ncard :=
        Set.ncard_le_ncard (fun w hw => hJ2le hw) (Set.toFinite _)
      have hdv : {w | (J2g J part lab).Adj v w}.ncard ≤ {w | J.Adj v w}.ncard :=
        Set.ncard_le_ncard (fun w hw => hJ2le hw) (Set.toFinite _)
      rcases hL.2.2 with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · have := hdegU u hu
        have h2 : {w | J.Adj v w}.ncard = 1 := hv.2
        rw [hdeg] at *
        omega
      · have := hdegU v hv
        have h2 : {w | J.Adj u w}.ncard = 1 := hu.2
        rw [hdeg] at *
        omega)
  have hD : ∀ u v, J.Adj u v → ¬ (J2g J part lab).Adj u v →
      part u ≠ none ∧ part v ≠ none ∧ lab u = lab v := by
    intro u v huv hn
    have hl : lab u = lab v := by
      by_contra hne
      exact hn (J2g_adj.2 (Or.inl (Or.inl ⟨huv, hne⟩)))
    refine ⟨?_, ?_, hl⟩
    · intro hu
      apply hn
      by_cases hLk : LkE J part lab u v
      · exact J2g_adj.2 (Or.inr hLk)
      · exact J2g_adj.2 (Or.inl (Or.inr ⟨huv, hl, Or.inl hu, hLk⟩))
    · intro hv
      apply hn
      by_cases hLk : LkE J part lab u v
      · exact J2g_adj.2 (Or.inr hLk)
      · exact J2g_adj.2 (Or.inl (Or.inr ⟨huv, hl, Or.inr hv, hLk⟩))
  obtain ⟨g, hg, hgext, hgcov, hgpar⟩ :=
    greedy _ (J2g J part lab) J g2 rfl hJ2le hg2 (by
      intro u v huv hnuv
      obtain ⟨hu, hv, _⟩ := hD u v huv hnuv
      have h1 := hdegV u hu
      have h2 := hdegV v hv
      have e1 : (({w | J.Adj u w}.ncard : ℕ) : ℝ) ≤ alpha * Δ := by rw [hdeg]; exact h1
      have e2 : (({w | J.Adj v w}.ncard : ℕ) : ℝ) ≤ alpha * Δ := by rw [hdeg]; exact h2
      have : (({w | J.Adj u w}.ncard + {w | J.Adj v w}.ncard : ℕ) : ℝ) ≤ Δ + 1 := by
        push_cast; nlinarith [mul_nonneg hα0 hΔ0]
      exact_mod_cast this)
  refine ⟨g, hg, fun c => ⟨fun u hu => cov_of_deg J hg (hdegU u hu) c, fun r => ?_⟩⟩
  have hq : ∀ r : Fin 4, {x | lab x = r ∧ Cov J g c x}.ncard % 2 = {x | lab x = r ∧ Cov K φ' c x}.ncard % 2 := by
    intro r
    rw [hgpar (fun x => lab x = r) (fun u v huv hnuv => by
        obtain ⟨_, _, h⟩ := hD u v huv hnuv; rw [h]) c]
    rw [hg2par (fun x => lab x = r) (fun u v huv hnuv => by
        rcases J2g_adj.1 huv with (h1 | h1) | h1
        · exact absurd (J1g_adj.2 (Or.inl h1)) hnuv
        · exact absurd (J1g_adj.2 (Or.inr h1)) hnuv
        · rw [h1.2.1]) c]
    rw [hg1par (fun x => lab x = r) (fun u v huv hnuv => by
        rcases J1g_adj.1 huv with h1 | h1
        · exact absurd h1 hnuv
        · rw [h1.2.1]) c]
  have hpr := hpar c r
  have hsplit : {x | lab x = r ∧ Cov J g c x} =
      {x | (∃ i, part x = some i ∧ rep (SwAdj Δ J part) i = r) ∧ Cov J g c x} ∪
        {u | part u = none ∧ lab u = r} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_union]
    constructor
    · rintro ⟨hl, hx⟩
      rcases hpx : part x with _ | i
      · exact Or.inr ⟨rfl, hl⟩
      · exact Or.inl ⟨⟨i, rfl, by rw [← hlab x i hpx]; exact hl⟩, hx⟩
    · rintro (⟨⟨i, hi, hr⟩, hx⟩ | ⟨hu, hl⟩)
      · exact ⟨by rw [hlab x i hi]; exact hr, hx⟩
      · exact ⟨hl, cov_of_deg J hg (hdegU x hu) c⟩
  have hdisj : Disjoint {x | (∃ i, part x = some i ∧ rep (SwAdj Δ J part) i = r) ∧ Cov J g c x}
      {u | part u = none ∧ lab u = r} := by
    rw [Set.disjoint_left]
    rintro x ⟨⟨i, hi, _⟩, _⟩ ⟨hu, _⟩
    rw [hi] at hu; exact absurd hu (by simp)
  have hcard : {x | lab x = r ∧ Cov J g c x}.ncard =
      cnt J g c (fun v => ∃ i, part v = some i ∧ rep (SwAdj Δ J part) i = r) +
        {u | part u = none ∧ lab u = r}.ncard := by
    rw [hsplit, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]; rfl
  have := hq r
  simp only [cnt, pAssign] at hcard hpr this ⊢
  omega
theorem fixpar (hΔ : 2 ^ 51 ≤ Δ) (h : Hyp3 Δ J part p) (g : W → W → Fin Δ) (hg : Col J g)
    (hc : CombGood Δ J part p (rep (SwAdj Δ J part)) g) :
    ∃ g' : W → W → Fin Δ, Col J g' ∧ ∀ c, Good J part p g' c := by
  have hdegU : ∀ u, part u = none → J.degree u = Δ := h.1.2.1
  have hsum : ∀ i, (∑ v, if part v = some i then J.degree v else 0) % 2 = Δ * p i % 2 :=
    h.1.2.2.2.2.2.1
  let σ := {g : W → W → Fin Δ // Col J g}
  let bad : σ → Fin Δ → Fin 4 → Prop := fun s c l =>
    ¬ ((cnt J s.1 c (fun v => part v = some l) + p l) % 2 = 0)
  have hsw : ∀ s : σ, ∀ i j, SwAdj Δ J part i j → ∀ c₁ c₂, c₁ ≠ c₂ → ∃ s' : σ, ∀ c l,
      (bad s' c l ↔ (bad s c l ↔ ¬ ((c = c₁ ∨ c = c₂) ∧ (l = i ∨ l = j)))) := by
    intro s i j hij c₁ c₂ h12
    obtain ⟨g', hg', hpar⟩ := switch J part p hΔ h hij s.1 s.2 h12
    clear hΔ
    refine ⟨⟨g', hg'⟩, fun c l => ?_⟩
    have := hpar c l
    simp only [bad]
    by_cases hT : (c = c₁ ∨ c = c₂) ∧ (l = i ∨ l = j)
    · rw [if_pos hT] at this
      simp only [hT, not_true_eq_false, iff_false, not_not, and_self]
      omega
    · rw [if_neg hT] at this
      simp only [hT, not_false_eq_true, iff_true]
      omega
  clear hΔ
  have hbad_nat : ∀ s : σ, ∀ c l, bad s c l ↔ (cnt J s.1 c (fun v => part v = some l) + p l) % 2 = 1 := by
    intro s c l; simp only [bad]; omega
  have heven : ∀ s : σ, ∀ l, Even {c | bad s c l}.ncard := by
    intro s l
    have h1 : {c | bad s c l}.ncard = ∑ c, ((cnt J s.1 c (fun v => part v = some l) + p l) % 2) := by
      rw [← card_filter_eq_ncard, Finset.card_eq_sum_ones, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro c _
      by_cases hb : bad s c l
      · rw [if_pos hb]; exact ((hbad_nat s c l).1 hb).symm
      · rw [if_neg hb]; simp only [bad, not_not] at hb; exact hb.symm
    rw [h1, Nat.even_iff, sum_mod_two, Finset.sum_add_distrib, sum_cnt J s.2, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have := hsum l
    omega
  have hcomp : ∀ c r, Even {l | rep (SwAdj Δ J part) l = r ∧ bad ⟨g, hg⟩ c l}.ncard := by
    intro c r
    have h1 : {l | rep (SwAdj Δ J part) l = r ∧ bad ⟨g, hg⟩ c l}.ncard =
        ∑ l ∈ univ.filter (fun l => rep (SwAdj Δ J part) l = r),
          ((cnt J g c (fun v => part v = some l) + p l) % 2) := by
      rw [← card_filter_eq_ncard, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro l _
      by_cases hr : rep (SwAdj Δ J part) l = r
      · simp only [hr, true_and, if_true]
        by_cases hb : bad ⟨g, hg⟩ c l
        · rw [if_pos hb]; exact ((hbad_nat ⟨g, hg⟩ c l).1 hb).symm
        · rw [if_neg hb]; simp only [bad, not_not] at hb; exact hb.symm
      · simp [hr]
    have h2 : cnt J g c (fun v => ∃ i, part v = some i ∧ rep (SwAdj Δ J part) i = r) =
        ∑ l ∈ univ.filter (fun l => rep (SwAdj Δ J part) l = r), cnt J g c (fun v => part v = some l) := by
      simp only [cnt_eq_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      rcases hpv : part v with _ | j
      · simp [hpv]
      · by_cases hj : rep (SwAdj Δ J part) j = r
        · by_cases hcv : Cov J g c v
          · rw [if_pos ⟨⟨j, rfl, hj⟩, hcv⟩, Finset.sum_eq_single j]
            · rw [if_pos ⟨rfl, hcv⟩]
            · intro b _ hb; rw [if_neg]; rintro ⟨h1, _⟩; exact hb (Option.some.inj h1).symm
            · intro hn; exact absurd (by simpa using hj) hn
          · rw [if_neg (fun h => hcv h.2)]
            symm; apply Finset.sum_eq_zero; intro i _; rw [if_neg]; exact fun h => hcv h.2
        · rw [if_neg (by rintro ⟨⟨i, hi, hr⟩, _⟩; cases hi; exact hj hr)]
          symm; apply Finset.sum_eq_zero; intro i hi; rw [if_neg]
          rintro ⟨h1, _⟩; cases h1; exact hj (Finset.mem_filter.1 hi).2
    have := (hc c).2 r
    rw [h2] at this
    rw [h1, Nat.even_iff, sum_mod_two, Finset.sum_add_distrib]
    exact this
  have hsymm : ∀ i j, SwAdj Δ J part i j → SwAdj Δ J part j i := SwAdj_symm J part
  obtain ⟨s', hs'⟩ := tree_fix (SwAdj Δ J part) hsymm (fun i j h => h.1) bad hsw heven ⟨g, hg⟩ hcomp
  refine ⟨s'.1, s'.2, fun c => ⟨fun u hu => cov_of_deg J s'.2 (hdegU u hu) c, fun i => ?_⟩⟩
  have := hs' c i
  simpa [bad] using this
end Steps
section SelectR1
variable {W : Type} [Fintype W] {Δ : ℕ} (J : SimpleGraph W) [DecidableRel J.Adj]
  (part : W → Option (Fin 4))
def Priv (w : W) : Prop := part w ≠ none ∧ {x | J.Adj w x}.ncard = 1
lemma priv_unique {w u u' : W} (hw : Priv J part w) (hu : J.Adj w u) (hu' : J.Adj w u') : u = u' := by
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 hw.2
  have h1 : u ∈ ({a} : Set W) := by rw [← ha]; exact hu
  have h2 : u' ∈ ({a} : Set W) := by rw [← ha]; exact hu'
  exact (Set.mem_singleton_iff.1 h1).trans (Set.mem_singleton_iff.1 h2).symm
theorem select_mat (hdegU : ∀ u, part u = none → J.degree u = Δ) (f : W → W → Fin Δ) (hf : Col J f)
    (M : Finset (Fin Δ)) (lab0 : W → Fin 4) (U1 : Finset W)
    (hlab0 : ∀ v i, part v = some i → lab0 v = rep (SwAdj Δ J part) i) (hU1 : ∀ u ∈ U1, part u = none) :
    ∃ (lab : W → Fin 4) (R0 : Finset (Fin Δ)) (φ : W → W → Fin Δ),
      (∀ v, v ∉ U1 → lab v = lab0 v) ∧ Col J φ ∧ Disjoint M R0 ∧
      (∀ c, c ∉ M → ∀ r, cnt J φ c (fun v => ∃ i, part v = some i ∧ rep (SwAdj Δ J part) i = r) % 2 =
          cnt J f c (fun v => ∃ i, part v = some i ∧ rep (SwAdj Δ J part) i = r) % 2) ∧
      (∀ v ∈ U1, 50 * (R0.filter fun c => Cov (crossG J lab) φ c v).card ≤ R0.card) ∧
      (∀ v, v ∉ U1 → (R0.filter fun c => Cov (crossG J lab) φ c v).card ≤
        max 1 {w | J.Adj v w ∧ lab0 v ≠ lab0 w}.ncard) ∧
      128 * Δ ≤ 27328512 * (R0.card + 150) + ∑ u ∈ U1, {w | J.Adj u w ∧ lab0 u ≠ lab0 w}.ncard +
        128 * (M.card + ∑ u ∈ U1, {w | J.Adj u w ∧ ¬ Priv J part w}.ncard) := by
  obtain ⟨K0, hK0⟩ : ∃ K0 : Finset (Fin Δ), K0 = univ.filter fun c => c ∉ M ∧
      ∀ u ∈ U1, ∀ w, J.Adj u w → f u w = c → Priv J part w := ⟨_, rfl⟩
  have hK0mem : ∀ c, c ∈ K0 ↔ c ∉ M ∧ ∀ u ∈ U1, ∀ w, J.Adj u w → f u w = c → Priv J part w := by
    intro c; rw [hK0]; simp
  have hX : ∀ u w, u ∈ U1 → J.Adj u w → f u w ∈ K0 → Priv J part w ∧ w ∉ U1 := by
    intro u w hu hw hc
    have hp := ((hK0mem _).1 hc).2 u hu w hw rfl
    exact ⟨hp, fun hwU => hp.1 (hU1 w hwU)⟩
  have hex : ∀ (u : {u // u ∈ U1}) (c : Fin Δ), ∃ w, J.Adj u.1 w ∧ f u.1 w = c :=
    fun u c => cov_of_deg J hf (hdegU u.1 (hU1 u.1 u.2)) c
  choose nb hnbA hnbf using hex
  have hnb_eq : ∀ (u : {u // u ∈ U1}) w, J.Adj u.1 w → nb u (f u.1 w) = w :=
    fun u w hw => hf.2 u.1 _ _ (hnbA u _) hw (hnbf u _)
  have hpriv : ∀ (u : {u // u ∈ U1}) (c : {c // c ∈ K0}), Priv J part (nb u c.1) ∧ nb u c.1 ∉ U1 :=
    fun u c => hX u.1 _ u.2 (hnbA u c.1) ((hnbf u c.1).symm ▸ c.2)
  have hnb_inj : ∀ (u u' : {u // u ∈ U1}) (c c' : {c // c ∈ K0}), nb u c.1 = nb u' c'.1 → u = u' := by
    intro u u' c c' h
    apply Subtype.ext
    exact priv_unique J part (hpriv u c).1 (hnbA u c.1).symm (h ▸ (hnbA u' c'.1).symm)
  obtain ⟨A, hA⟩ : ∃ A : {u // u ∈ U1} → {c // c ∈ K0} → Fin 4, A = fun u c => lab0 (nb u c.1) :=
    ⟨_, rfl⟩
  obtain ⟨C, R0k, lab1, hrow, hhist, hres, hsize⟩ := Bal.mat_main A (fun u => lab0 u.1)
  have hσ : ∀ u, ∃ σ : {c // c ∈ K0} ≃ {c // c ∈ K0}, ∀ c, A u (σ c) = C u c := by
    intro u
    have e : ∀ b, {c // C u c = b} ≃ {c // A u c = b} := fun b =>
      Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact hrow u b)
    exact ⟨Equiv.ofFiberEquiv e, fun c => Equiv.ofFiberEquiv_map e c⟩
  choose σ hσ using hσ
  obtain ⟨φ, hφ⟩ : ∃ φ : W → W → Fin Δ, φ = fun v w =>
      if h : v ∈ U1 ∧ f v w ∈ K0 then ((σ ⟨v, h.1⟩).symm ⟨f v w, h.2⟩).1
      else if h' : w ∈ U1 ∧ f w v ∈ K0 then ((σ ⟨w, h'.1⟩).symm ⟨f w v, h'.2⟩).1 else f v w := ⟨_, rfl⟩
  have hφ1 : ∀ v w (h : v ∈ U1 ∧ f v w ∈ K0), φ v w = ((σ ⟨v, h.1⟩).symm ⟨f v w, h.2⟩).1 := by
    intro v w h; rw [hφ]; simp only [dif_pos h]
  have hφ2 : ∀ v w, ¬ (v ∈ U1 ∧ f v w ∈ K0) → ∀ (h' : w ∈ U1 ∧ f w v ∈ K0),
      φ v w = ((σ ⟨w, h'.1⟩).symm ⟨f w v, h'.2⟩).1 := by
    intro v w h h'; rw [hφ]; simp only [dif_neg h, dif_pos h']
  have hφ3 : ∀ v w, ¬ (v ∈ U1 ∧ f v w ∈ K0) → ¬ (w ∈ U1 ∧ f w v ∈ K0) → φ v w = f v w := by
    intro v w h h'; rw [hφ]; simp only [dif_neg h, dif_neg h']
  have hrowno : ∀ v w, J.Adj v w → v ∈ U1 → ¬ (w ∈ U1 ∧ f w v ∈ K0) :=
    fun v w hvw hv h => (hX w v h.1 hvw.symm h.2).2 hv
  have hcol : Col J φ := by
    constructor
    · intro v w hvw
      by_cases h1 : v ∈ U1 ∧ f v w ∈ K0
      · have h2 : ¬ (w ∈ U1 ∧ f w v ∈ K0) := fun h => (hX v w h1.1 hvw h1.2).2 h.1
        rw [hφ1 v w h1, hφ2 w v h2 h1]
      · by_cases h2 : w ∈ U1 ∧ f w v ∈ K0
        · rw [hφ2 v w h1 h2, hφ1 w v h2]
        · rw [hφ3 v w h1 h2, hφ3 w v h2 h1, hf.1 v w hvw]
    · intro v w w' hw hw' heq
      by_cases hv : v ∈ U1
      · have n1 := hrowno v w hw hv
        have n2 := hrowno v w' hw' hv
        by_cases a : f v w ∈ K0 <;> by_cases b : f v w' ∈ K0
        · rw [hφ1 v w ⟨hv, a⟩, hφ1 v w' ⟨hv, b⟩] at heq
          have := (σ ⟨v, hv⟩).symm.injective (Subtype.ext heq)
          exact hf.2 v w w' hw hw' (congrArg Subtype.val this)
        · exfalso
          rw [hφ1 v w ⟨hv, a⟩, hφ3 v w' (fun h => b h.2) n2] at heq
          exact b (heq ▸ ((σ ⟨v, hv⟩).symm ⟨f v w, a⟩).2)
        · exfalso
          rw [hφ3 v w (fun h => a h.2) n1, hφ1 v w' ⟨hv, b⟩] at heq
          exact a (heq ▸ ((σ ⟨v, hv⟩).symm ⟨f v w', b⟩).2)
        · rw [hφ3 v w (fun h => a h.2) n1, hφ3 v w' (fun h => b h.2) n2] at heq
          exact hf.2 v w w' hw hw' heq
      · by_cases a : w ∈ U1 ∧ f w v ∈ K0
        · exact priv_unique J part (hX w v a.1 hw.symm a.2).1 hw hw'
        by_cases b : w' ∈ U1 ∧ f w' v ∈ K0
        · exact priv_unique J part (hX w' v b.1 hw'.symm b.2).1 hw hw'
        rw [hφ3 v w (fun h => hv h.1) a, hφ3 v w' (fun h => hv h.1) b] at heq
        exact hf.2 v w w' hw hw' heq
  have hsub_eq : ∀ (u : {u // u ∈ U1}) (c' : {c // c ∈ K0}) (h : f u.1 (nb u c'.1) ∈ K0),
      (⟨f u.1 (nb u c'.1), h⟩ : {c // c ∈ K0}) = c' := fun u c' h => Subtype.ext (hnbf u c'.1)
  have hcovφ : ∀ (u : {u // u ∈ U1}) (c' : {c // c ∈ K0}) c,
      Cov J φ c (nb u c'.1) ↔ c = ((σ u).symm c').1 := by
    intro u c' c
    have hx := hpriv u c'
    have hux : J.Adj (nb u c'.1) u.1 := (hnbA u c'.1).symm
    have hval : φ (nb u c'.1) u.1 = ((σ u).symm c').1 := by
      have h' : u.1 ∈ U1 ∧ f u.1 (nb u c'.1) ∈ K0 := ⟨u.2, (hnbf u c'.1).symm ▸ c'.2⟩
      rw [hφ2 _ _ (fun h => hx.2 h.1) h', hsub_eq u c' h'.2]
    constructor
    · rintro ⟨w, hw, hc⟩
      rw [← priv_unique J part hx.1 hux hw] at hc
      rw [← hc, hval]
    · intro hc; exact ⟨u.1, hux, hval.trans hc.symm⟩
  have hcovf : ∀ (u : {u // u ∈ U1}) (c' : {c // c ∈ K0}) c, Cov J f c (nb u c'.1) ↔ c = c'.1 := by
    intro u c' c
    have hx := hpriv u c'
    have hux : J.Adj (nb u c'.1) u.1 := (hnbA u c'.1).symm
    have hval : f (nb u c'.1) u.1 = c'.1 := (hf.1 _ _ hux).trans (hnbf u c'.1)
    constructor
    · rintro ⟨w, hw, hc⟩
      rw [← priv_unique J part hx.1 hux hw] at hc
      rw [← hc, hval]
    · intro hc; exact ⟨u.1, hux, hval.trans hc.symm⟩
  obtain ⟨Xs, hXs⟩ : ∃ Xs : Set W, Xs = {x | ∃ (u : {u // u ∈ U1}) (c' : {c // c ∈ K0}), x = nb u c'.1} :=
    ⟨_, rfl⟩
  have hφf : ∀ v w, v ∉ U1 → v ∉ Xs → J.Adj v w → φ v w = f v w := by
    intro v w hv hvX hvw
    refine hφ3 v w (fun h => hv h.1) (fun h => hvX ?_)
    rw [hXs]
    exact ⟨⟨w, h.1⟩, ⟨f w v, h.2⟩, (hnb_eq ⟨w, h.1⟩ v hvw.symm).symm⟩
  have hcov_out : ∀ v c, v ∉ U1 → v ∉ Xs → (Cov J φ c v ↔ Cov J f c v) := by
    intro v c hv hvX
    constructor
    · rintro ⟨w, hw, hc⟩; exact ⟨w, hw, (hφf v w hv hvX hw) ▸ hc⟩
    · rintro ⟨w, hw, hc⟩; exact ⟨w, hw, (hφf v w hv hvX hw).symm ▸ hc⟩
  have hq : ∀ (u : {u // u ∈ U1}) (c' : {c // c ∈ K0}) r,
      (∃ i, part (nb u c'.1) = some i ∧ rep (SwAdj Δ J part) i = r) ↔ A u c' = r := by
    intro u c' r
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 (hpriv u c').1.1
    rw [hA]; simp only
    rw [hlab0 _ i hi]
    constructor
    · rintro ⟨i', hi', hr⟩; rw [hi] at hi'; cases hi'; exact hr
    · intro hr; exact ⟨i, hi, hr⟩
  set lab : W → Fin 4 := fun v => if h : v ∈ U1 then lab1 ⟨v, h⟩ else lab0 v with hlab
  have hlabn : ∀ v, v ∉ U1 → lab v = lab0 v := fun v hv => by simp only [hlab, dif_neg hv]
  refine ⟨lab, R0k.map (Function.Embedding.subtype _), φ, hlabn, hcol, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [Finset.disjoint_left]
    intro c hcM hcR
    obtain ⟨c', _, rfl⟩ := Finset.mem_map.1 hcR
    exact ((hK0mem _).1 c'.2).1 hcM
  ·
    intro c hcM r
    set q : W → Prop := fun v => ∃ i, part v = some i ∧ rep (SwAdj Δ J part) i = r with hqdef
    have hqU : ∀ v, q v → v ∉ U1 := by
      rintro v ⟨i, hi, _⟩ hv; rw [hU1 v hv] at hi; cases hi
    by_cases hc : c ∈ K0
    · set cc : {c // c ∈ K0} := ⟨c, hc⟩
      set S0 : Set W := {v | v ∉ Xs ∧ q v ∧ Cov J f c v} with hS0
      have hsplit : ∀ (g : W → W → Fin Δ) (img : {u // u ∈ U1} → W) (P : {u // u ∈ U1} → Prop) [DecidablePred P],
          (∀ v, v ∉ Xs → q v → (Cov J g c v ↔ Cov J f c v)) →
          (∀ v ∈ Xs, (q v ∧ Cov J g c v ↔ ∃ u, P u ∧ v = img u)) → (∀ u, img u ∈ Xs) →
          Function.Injective img →
          cnt J g c q = S0.ncard + (univ.filter P).card := by
        intro g img P _ hout hin himg hinj
        have hset : {v | q v ∧ Cov J g c v} = S0 ∪ img '' {u | P u} := by
          ext v
          simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, hS0]
          by_cases hvX : v ∈ Xs
          · rw [hin v hvX]
            constructor
            · rintro ⟨u, hu, rfl⟩; exact Or.inr ⟨u, hu, rfl⟩
            · rintro (⟨h, _⟩ | ⟨u, hu, rfl⟩)
              · exact absurd hvX h
              · exact ⟨u, hu, rfl⟩
          · constructor
            · rintro ⟨hq', hcv⟩; exact Or.inl ⟨hvX, hq', (hout v hvX hq').1 hcv⟩
            · rintro (⟨_, hq', hcv⟩ | ⟨u, _, rfl⟩)
              · exact ⟨hq', (hout v hvX hq').2 hcv⟩
              · exact absurd (himg u) hvX
        have hdisj : Disjoint S0 (img '' {u | P u}) := by
          rw [Set.disjoint_left]
          rintro v ⟨hvX, _⟩ ⟨u, _, rfl⟩
          exact hvX (himg u)
        unfold cnt
        rw [hset, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
          Set.ncard_image_of_injective _ hinj]
        congr 1
        rw [← Set.ncard_coe_finset]; congr 1; ext; simp
      have himgX : ∀ (g : {u // u ∈ U1} → {c // c ∈ K0}) u, nb u (g u).1 ∈ Xs := by
        intro g u; rw [hXs]; exact ⟨u, g u, rfl⟩
      have hinjX : ∀ (g : {u // u ∈ U1} → {c // c ∈ K0}), Function.Injective fun u => nb u (g u).1 :=
        fun g u u' h => hnb_inj u u' (g u) (g u') h
      have hmemX : ∀ v ∈ Xs, ∃ (u : {u // u ∈ U1}) (c' : {c // c ∈ K0}), v = nb u c'.1 := by
        intro v hv; rw [hXs] at hv; exact hv
      have e1 := hsplit φ (fun u => nb u ((σ u) cc).1) (fun u => C u cc = r)
        (fun v hvX hqv => hcov_out v c (hqU v hqv) hvX)
        (by
          intro v hv
          obtain ⟨u, c', rfl⟩ := hmemX v hv
          rw [hcovφ, show q (nb u c'.1) ↔ A u c' = r from hq u c' r]
          constructor
          · rintro ⟨hr, hcc⟩
            have : c' = σ u cc := by
              have h1 : (σ u).symm c' = cc := Subtype.ext hcc.symm
              rw [← h1, Equiv.apply_symm_apply]
            refine ⟨u, ?_, by rw [this]⟩
            rw [← hσ u cc, ← this]; exact hr
          · rintro ⟨u', hu', heq⟩
            have hu : u = u' := hnb_inj u u' c' (σ u' cc) heq
            subst hu
            have hc' : c' = σ u cc := Subtype.ext (by
              have := hnbf u c'.1; rw [heq, hnbf] at this; exact this.symm)
            subst hc'
            refine ⟨by rw [hσ]; exact hu', by rw [Equiv.symm_apply_apply]⟩)
        (himgX _) (hinjX _)
      have e2 := hsplit f (fun u => nb u c) (fun u => A u cc = r)
        (fun v _ _ => Iff.rfl)
        (by
          intro v hv
          obtain ⟨u, c', rfl⟩ := hmemX v hv
          rw [hcovf, show q (nb u c'.1) ↔ A u c' = r from hq u c' r]
          constructor
          · rintro ⟨hr, hcc⟩
            have : c' = cc := Subtype.ext hcc.symm
            subst this
            exact ⟨u, hr, rfl⟩
          · rintro ⟨u', hu', heq⟩
            have hu : u = u' := hnb_inj u u' c' cc heq
            subst hu
            have hc' : c' = cc := Subtype.ext (by
              have := hnbf u c'.1; rw [heq, hnbf] at this; exact this.symm)
            subst hc'
            exact ⟨hu', rfl⟩)
        (fun u => himgX (fun _ => cc) u) (hinjX (fun _ => cc))
      rw [e1, e2]
      have := hhist cc r
      unfold Bal.hist at this
      omega
    ·
      have hiff : ∀ v, q v → (Cov J φ c v ↔ Cov J f c v) := by
        intro v hqv
        by_cases hvX : v ∈ Xs
        · rw [hXs] at hvX
          obtain ⟨u, c', rfl⟩ := hvX
          rw [hcovφ, hcovf]
          constructor
          · intro h; exact absurd (h ▸ ((σ u).symm c').2) hc
          · intro h; exact absurd (h ▸ c'.2) hc
        · exact hcov_out v c (hqU v hqv) hvX
      unfold cnt
      congr 2
      ext v
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, (hiff v h1).1 h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, (hiff v h1).2 h2⟩
  ·
    intro v hv
    set u : {u // u ∈ U1} := ⟨v, hv⟩
    refine le_trans (Nat.mul_le_mul_left 50 ?_) ((hres u).trans (by rw [Finset.card_map]))
    have hsub : (R0k.map (Function.Embedding.subtype _)).filter (fun c => Cov (crossG J lab) φ c v) ⊆
        (R0k.filter fun c => C u c ≠ lab1 u).map (Function.Embedding.subtype _) := by
      intro c hc
      obtain ⟨hcR, w, hvw, hc⟩ := Finset.mem_filter.1 hc
      obtain ⟨cc, hccR, rfl⟩ := Finset.mem_map.1 hcR
      refine Finset.mem_map.2 ⟨cc, Finset.mem_filter.2 ⟨hccR, ?_⟩, rfl⟩
      have hfK : f v w ∈ K0 := by
        by_contra hn
        rw [hφ3 v w (fun h => hn h.2) (hrowno v w hvw.1 hv)] at hc
        exact hn (hc ▸ cc.2)
      rw [hφ1 v w ⟨hv, hfK⟩] at hc
      have h1 : (σ u).symm ⟨f v w, hfK⟩ = cc := Subtype.ext hc
      have h2 : (⟨f v w, hfK⟩ : {c // c ∈ K0}) = σ u cc := by rw [← h1, Equiv.apply_symm_apply]
      have hw : w = nb u (σ u cc).1 := by
        rw [← h2]; exact (hnb_eq u w hvw.1).symm
      have hlw : lab w = C u cc := by
        rw [hlabn w (hX v w hv hvw.1 hfK).2, hw, ← hσ u cc, hA]
      have hlv : lab v = lab1 u := by simp only [hlab, dif_pos hv]; rfl
      have := hvw.2
      rw [hlv, hlw] at this
      exact fun h => this h.symm
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_map])
  ·
    intro v hv
    by_cases hvX : v ∈ Xs
    · refine le_trans ?_ (le_max_left _ _)
      rw [hXs] at hvX
      obtain ⟨u, c', rfl⟩ := hvX
      have hsub : (R0k.map (Function.Embedding.subtype _)).filter
          (fun c => Cov (crossG J lab) φ c (nb u c'.1)) ⊆ {((σ u).symm c').1} := by
        intro c hc
        obtain ⟨_, w, hw, hcw⟩ := Finset.mem_filter.1 hc
        exact Finset.mem_singleton.2 ((hcovφ u c' c).1 ⟨w, hw.1, hcw⟩)
      exact (Finset.card_le_card hsub).trans (by simp)
    · refine le_trans ?_ (le_max_right _ _)
      have hsub : (R0k.map (Function.Embedding.subtype _)).filter (fun c => Cov (crossG J lab) φ c v) ⊆
          (univ.filter fun w => J.Adj v w ∧ lab0 v ≠ lab0 w).image (f v) := by
        intro c hc
        obtain ⟨hcR, w, hvw, hc⟩ := Finset.mem_filter.1 hc
        obtain ⟨cc, _, rfl⟩ := Finset.mem_map.1 hcR
        rw [hφf v w hv hvX hvw.1] at hc
        have hwU : w ∉ U1 := by
          intro hwU
          apply hvX; rw [hXs]
          refine ⟨⟨w, hwU⟩, cc, ?_⟩
          have := hnb_eq ⟨w, hwU⟩ v hvw.1.symm
          rw [← hf.1 v w hvw.1, hc] at this
          exact this.symm
        have := hvw.2
        rw [hlabn v hv, hlabn w hwU] at this
        exact Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨mem_univ _, hvw.1, this⟩, hc⟩
      refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
      rw [card_filter_nc]
  ·
    have hK : Fintype.card {c // c ∈ K0} = K0.card := Fintype.card_coe K0
    have hD : ∑ u : {u // u ∈ U1}, (univ.filter fun c => A u c ≠ lab0 u.1).card ≤
        ∑ u ∈ U1, {w | J.Adj u w ∧ lab0 u ≠ lab0 w}.ncard := by
      rw [← Finset.sum_coe_sort U1]
      apply Finset.sum_le_sum; intro u _
      rw [← card_filter_nc]
      refine Finset.card_le_card_of_injOn (fun c => nb u c.1) ?_ ?_
      · intro c hc
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
        refine ⟨hnbA u c.1, ?_⟩
        rw [hA] at hc; exact fun h => hc h.symm
      · intro c _ c' _ h
        have h : nb u c.1 = nb u c'.1 := h
        exact Subtype.ext ((hnbf u c.1).symm.trans ((congrArg (f u.1) h).trans (hnbf u c'.1)))
    have hK0c : Δ ≤ K0.card + (M.card + ∑ u ∈ U1, {w | J.Adj u w ∧ ¬ Priv J part w}.ncard) := by
      have hsub : K0ᶜ ⊆ M ∪ U1.biUnion (fun u => (univ.filter fun w => J.Adj u w ∧ ¬ Priv J part w).image (f u)) := by
        intro c hc
        rw [Finset.mem_compl, hK0mem] at hc
        by_cases hcM : c ∈ M
        · exact Finset.mem_union_left _ hcM
        · push Not at hc
          obtain ⟨u, hu, w, hw, hfw, hnp⟩ := hc hcM
          exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_image.2
            ⟨w, Finset.mem_filter.2 ⟨mem_univ _, hw, hnp⟩, hfw⟩⟩)
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 := (Finset.card_biUnion_le (s := U1)
        (t := fun u => (univ.filter fun w => J.Adj u w ∧ ¬ Priv J part w).image (f u)))
      have h3 : ∑ u ∈ U1, ((univ.filter fun w => J.Adj u w ∧ ¬ Priv J part w).image (f u)).card ≤
          ∑ u ∈ U1, {w | J.Adj u w ∧ ¬ Priv J part w}.ncard := by
        apply Finset.sum_le_sum; intro u _
        rw [← card_filter_nc]; exact Finset.card_image_le
      have h4 := Finset.card_add_card_compl K0
      rw [Fintype.card_fin] at h4
      omega
    rw [Finset.card_map]
    rw [hK] at hsize
    omega
lemma parity_transfer_comb (p : Fin 4 → ℕ) {φ : W → W → Fin Δ} (hφ : Col J φ) (lab : W → Fin 4)
    (hlab : ∀ v i, part v = some i → lab v = rep (SwAdj Δ J part) i) (c : Fin Δ)
    (hU : ∀ u, part u = none → Cov J φ c u)
    (hcomb : ∀ r, (cnt J φ c (fun v => ∃ i, part v = some i ∧ rep (SwAdj Δ J part) i = r) +
      ∑ i ∈ univ.filter (fun i => rep (SwAdj Δ J part) i = r), p i) % 2 = 0) (i : Fin 4) :
    (cnt (crossG J lab) φ c (fun v => lab v = i) + pAssign part p (rep (SwAdj Δ J part)) lab i) % 2 = 0 := by
  have h1 := cnt_cross_split J hφ lab c i
  have h2 := cnt_lab_eq J part φ c (rep (SwAdj Δ J part)) lab hlab hU i
  obtain ⟨k, hk⟩ := Inner_even J hφ lab c i
  have h3 := hcomb i
  rw [cnt_comb_sum J part φ c] at h3
  simp only [pAssign]
  omega
lemma sel_numeric {Δ : ℕ} (hΔ : 2 ^ 51 ≤ Δ) (R Sc Snp X : ℝ)
    (h1 : 128 * (Δ : ℝ) ≤ 27328512 * (R + 150) + Sc + 128 * (2 + Snp))
    (h2 : Sc ≤ 1152 / 47 * Δ) (h3 : Snp ≤ 17 * X) (h4 : 1200 * X ≤ Sc) :
    3 * lamSize * Δ ≤ R ∧ 1200 * alpha * Δ ≤ R / 50 + 25 := by
  have hΔR : ((2 ^ 51 : ℕ) : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have e : ((2 ^ 51 : ℕ) : ℝ) = 2251799813685248 := by norm_num
  rw [e] at hΔR
  unfold lamSize alpha
  norm_num
  constructor <;> linarith
theorem select (p : Fin 4 → ℕ) (hΔ : 2 ^ 51 ≤ Δ) (h : Hyp3 Δ J part p) (f : W → W → Fin Δ) (hf : Col J f)
    (M : Finset (Fin Δ)) (hM : M.card ≤ 2) (hMb : ∀ c, c ∉ M → Good J part p f c) :
    ∃ (lab : W → Fin 4) (R0 : Finset (Fin Δ)) (φ : W → W → Fin Δ),
      (∀ v i, part v = some i → lab v = rep (SwAdj Δ J part) i) ∧
      XHyp Δ (crossG J lab) lab (pAssign part p (rep (SwAdj Δ J part)) lab) φ M R0 := by
  obtain ⟨lab0, U1, hlab0, hU1, hsmall, hother, hU1big, hnp⟩ := select_prep J part p hΔ h
  obtain ⟨lab, R0, φ, hlabn, hφ, hdisj, hpar, hrows, hothers, hsize⟩ :=
    select_mat J part h.1.2.1 f hf M lab0 U1 hlab0 hU1
  have hlab : ∀ v i, part v = some i → lab v = rep (SwAdj Δ J part) i := by
    intro v i hv
    have hvU : v ∉ U1 := fun hvU => by rw [hU1 v hvU] at hv; cases hv
    rw [hlabn v hvU]; exact hlab0 v i hv
  obtain ⟨hP, hsp⟩ := h
  have hdegU : ∀ u, part u = none → J.degree u = Δ := hP.2.1
  have hsum : ∀ i, (∑ v, if part v = some i then J.degree v else 0) % 2 = Δ * p i % 2 :=
    hP.2.2.2.2.2.1
  have h7 : CutOdd Δ J part p := hP.2.2.2.2.2.2.1
  have h8 : CutEven Δ J part p := hP.2.2.2.2.2.2.2
  have hΔ0 : (0:ℝ) ≤ Δ := Nat.cast_nonneg _
  have hα0 : 0 ≤ alpha := alpha_nonneg
  have hsizeR : 128 * (Δ : ℝ) ≤ 27328512 * ((R0.card : ℝ) + 150) +
      (∑ u ∈ U1, ({w | J.Adj u w ∧ lab0 u ≠ lab0 w}.ncard : ℝ)) +
      128 * (2 + ∑ u ∈ U1, ({w | J.Adj u w ∧ ¬ Priv J part w}.ncard : ℝ)) := by
    have h1 : ((128 * Δ : ℕ) : ℝ) ≤ ((27328512 * (R0.card + 150) +
        ∑ u ∈ U1, {w | J.Adj u w ∧ lab0 u ≠ lab0 w}.ncard +
        128 * (M.card + ∑ u ∈ U1, {w | J.Adj u w ∧ ¬ Priv J part w}.ncard) : ℕ) : ℝ) := by
      exact_mod_cast hsize
    have hMR : (M.card : ℝ) ≤ 2 := by exact_mod_cast hM
    push_cast at h1
    linarith
  have h3 : (∑ u ∈ U1, ({w | J.Adj u w ∧ ¬ Priv J part w}.ncard : ℝ)) ≤ 17 * (alpha * Δ * U1.card) := by
    have : (∑ u ∈ U1, ({w | J.Adj u w ∧ ¬ Priv J part w}.ncard : ℝ)) ≤ ∑ u ∈ U1, 17 * alpha * Δ :=
      Finset.sum_le_sum (fun u hu => hnp u hu)
    rw [Finset.sum_const, nsmul_eq_mul] at this
    linarith
  have h4 : 1200 * (alpha * Δ * U1.card) ≤ ∑ u ∈ U1, ({w | J.Adj u w ∧ lab0 u ≠ lab0 w}.ncard : ℝ) := by
    have : ∑ u ∈ U1, 1200 * alpha * Δ ≤ ∑ u ∈ U1, ({w | J.Adj u w ∧ lab0 u ≠ lab0 w}.ncard : ℝ) :=
      Finset.sum_le_sum (fun u hu => hU1big u hu)
    rw [Finset.sum_const, nsmul_eq_mul] at this
    linarith
  obtain ⟨hR1, hR2⟩ := sel_numeric hΔ (R0.card) _ _ _ hsizeR hsmall h3 h4
  refine ⟨lab, R0, φ, hlab, ⟨fun v w h => hφ.1 v w h.1, fun v w w' h h' e => hφ.2 v w w' h.1 h'.1 e⟩,
    hM, hdisj, ?_, fun i => degsum_transfer J part p hsum hdegU lab hlab i,
    cutcond_transfer J part p h7 h8 lab hlab, hR1, ?_⟩
  · intro c hc i
    apply parity_transfer_comb J part p hφ lab hlab c (fun u hu => cov_of_deg J hφ (hdegU u hu) c)
    intro r
    have hg := hMb c hc
    have e1 := hpar c hc r
    have e2 := cnt_comb_sum J part f c (rep (SwAdj Δ J part)) r
    have e3 := sum_pair_mod (univ.filter fun l => rep (SwAdj Δ J part) l = r)
      (fun l => cnt J f c (fun v => part v = some l)) p (fun l _ => hg.2 l)
    omega
  · intro v
    have hlam : lamSel = 1 / 50 := rfl
    have hN : (Nmove : ℝ) = 25 := by norm_num [Nmove]
    rw [hlam, hN]
    have hR0 : (0:ℝ) ≤ R0.card := Nat.cast_nonneg _
    by_cases hv : v ∈ U1
    · have h1 := hrows v hv
      have h1' : (50 : ℝ) * (R0.filter fun c => Cov (crossG J lab) φ c v).card ≤ R0.card := by
        exact_mod_cast h1
      linarith
    · have h1 := hothers v hv
      have h2 := hother v hv
      have h1' : ((R0.filter fun c => Cov (crossG J lab) φ c v).card : ℝ) ≤
          max 1 ({w | J.Adj v w ∧ lab0 v ≠ lab0 w}.ncard : ℝ) := by exact_mod_cast h1
      rcases le_total (1:ℝ) ({w | J.Adj v w ∧ lab0 v ≠ lab0 w}.ncard : ℝ) with hle | hle
      · rw [max_eq_right hle] at h1'; linarith
      · rw [max_eq_left hle] at h1'; linarith
end SelectR1
section Assembly
variable {W : Type} [Fintype W] {Δ : ℕ} (J : SimpleGraph W) [DecidableRel J.Adj]
  (part : W → Option (Fin 4)) (p : Fin 4 → ℕ)
theorem core3 (hC5 : C5H) (hB1 : B1H)
    (hΔ : 2 ^ 51 ≤ Δ) (h : Hyp3 Δ J part p) (hn : Near Δ J part p) :
    ∃ g : W → W → Fin Δ, Col J g ∧ ∀ c, Good J part p g c := by
  obtain ⟨f, hf, hbad⟩ := hn
  have hMfin : ({c | ¬ Good J part p f c}).Finite := Set.toFinite _
  set M : Finset (Fin Δ) := hMfin.toFinset with hMdef
  have hM : M.card ≤ 2 := by
    rw [← Set.ncard_eq_toFinset_card _ hMfin]; exact hbad
  have hMb : ∀ c, c ∉ M → Good J part p f c := by
    intro c hc; by_contra hg; exact hc (by simp [hMdef, hg])
  obtain ⟨lab, R0, φ, hlab, hX⟩ := select J part p hΔ h f hf M hM hMb
  obtain ⟨φ', Sel, hconcl⟩ := stepX hC5 hΔ _ lab _ φ M R0 hX
  obtain ⟨g, hg, hgc⟩ := step6 J part p hΔ h lab hlab φ φ' Sel hconcl
  exact fixpar J part p hΔ h g hg hgc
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
theorem core_of_steps
    (hC5 : C5H) (hB1 : B1H) :
    ∀ (Δ : ℕ), 2 ^ 51 ≤ Δ → ∀ (W : Type) [Fintype W] (J : SimpleGraph W)
      [DecidableRel J.Adj] (part : W → Option (Fin 4)) (p : Fin 4 → ℕ),
      HypP Δ J part p → Near Δ J part p → ∃ g : W → W → Fin Δ, Col J g ∧ ∀ c, Good J part p g c := by
  intro Δ hΔ W _ J _ part p h hn
  obtain ⟨h3, hn3⟩ := detach J part p hΔ h hn
  obtain ⟨g, hg, hgood⟩ := core3 (Jd Δ J part) (partd Δ J part) p hC5 hB1 hΔ h3 hn3
  exact lift J part p hB1 hΔ h g hg hgood
theorem R2r4_of_core
    (core : ∀ (Δ : ℕ), 2 ^ 51 ≤ Δ → ∀ (W : Type) [Fintype W] (J : SimpleGraph W)
      [DecidableRel J.Adj] (part : W → Option (Fin 4)) (p : Fin 4 → ℕ),
      HypP Δ J part p → Near Δ J part p → ∃ g : W → W → Fin Δ, Col J g ∧ ∀ c, Good J part p g c) :
    R2r4 := by
  intro Δ hΔ W _ J _ part p α col cov good h1 h2 h3 h4 h5 h6 hn h7 h8
  exact core Δ hΔ W J part p ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ hn
theorem main_r4 : C5H → B1H → R2r4 := fun hC5 hB1 => R2r4_of_core (core_of_steps hC5 hB1)
end
end RepairD
end OverfullExplicit.Leaves.Repair
end

theorem OMA.solution : OMA.R_wp_1_factorization_conjecture_R2_H1_R2_H2_R1_H1_R1.H2 := by
  intro hC5 R
  have hR := OverfullExplicit.Leaves.Repair.RepairD.main_r4 hC5 OverfullExplicit.Leaves.B1.B1.main
  dsimp only [R]
  intro D hD W _ J _ a p h1 h2 h3 h4 h5 h6 h7 h8
  refine hR D hD W J a p (fun x y hxy => ?_) h2 h3 h4 h5 h6 h7 ?_ ?_
  · rcases h1 x y hxy with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · intro S I hSI d hp
    have := h8 S I 1 hSI hp
    simpa only [↓reduceIte] using this
  · intro S I hSI d hp
    have := h8 S I 0 hSI hp
    simpa only [zero_ne_one, ↓reduceIte] using this
