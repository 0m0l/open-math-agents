import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2
import Mathlib

-- Reduction Erdos128.erdos_128.R1.H2.R1.H2.R1.H3.R2.H1.R2 of step Erdos128.erdos_128.R1.H2.R1.H2.R1.H3.R2.H1
-- Credit: @faddat

/-!
# Upper middle core: C5-homomorphisms and impossible small orders

The step is the open core `3 n^2 / 20 < e < n^2 / 5` with a vertex of degree below
`5 n / 14` and independence number below `2 n / 5`.

A graph homomorphic to `C5` has a sparse half by the merged lemma
`hom_C5_sparse_half`. Orders `n ≤ 7` contradict the independence bound, because a
triangle-free graph on at least 6 vertices has an independent 3-set and every
triangle-free graph on at most 5 vertices has an independent set that is already
too large. Order `n = 9` contradicts the same bound: a vertex of degree at most 2
leaves a triangle-free set of size at least 6 on which the independence number is
at most 2, and if every degree equals 3 then the degree sum is odd.

What remains is not homomorphic to `C5`, on 8 or 10 vertices, or on at least 11
vertices with at most `n^2 / 6` edges, or on at least 11 vertices with more edges.
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2_H1_R2

open Finset SimpleGraph Classical

/-- The upper-middle core on 8 or 10 vertices, with no homomorphism to `C5`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    (Fintype.card V = 8 ∨ Fintype.card V = 10) →
    3 * Fintype.card V ^ 2 < 20 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
    (∃ v, 14 * ((univ : Finset V).filter (G.Adj v)).card < 5 * Fintype.card V) →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (¬ ∃ c : V → Fin 5, ∀ u v, G.Adj u v → c u + 1 = c v ∨ c v + 1 = c u) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

/-- The upper-middle core on at least 11 vertices, no homomorphism to `C5`, and at most `n^2 / 6` edges. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    11 ≤ Fintype.card V →
    3 * Fintype.card V ^ 2 < 20 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
    (∃ v, 14 * ((univ : Finset V).filter (G.Adj v)).card < 5 * Fintype.card V) →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (¬ ∃ c : V → Fin 5, ∀ u v, G.Adj u v → c u + 1 = c v ∨ c v + 1 = c u) →
    6 * G.edgeSet.ncard ≤ Fintype.card V ^ 2 →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

/-- The upper-middle core on at least 11 vertices, no homomorphism to `C5`, and more than `n^2 / 6` edges. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    11 ≤ Fintype.card V →
    3 * Fintype.card V ^ 2 < 20 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
    (∃ v, 14 * ((univ : Finset V).filter (G.Adj v)).card < 5 * Fintype.card V) →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (¬ ∃ c : V → Fin 5, ∀ u v, G.Adj u v → c u + 1 = c v ∨ c v + 1 = c u) →
    Fintype.card V ^ 2 < 6 * G.edgeSet.ncard →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

section SmallOrders

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma alpha_too_big
    (halpha : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (I : Finset V) (hind : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ G.Adj x y)
    (hbig : 2 * Fintype.card V ≤ 5 * I.card) : False := by
  have hset : G.IsIndepSet (I : Set V) := by
    intro x hx y hy hne
    exact hind x (by simpa using hx) y (by simpa using hy) hne
  have hlt := halpha (I : Set V) hset
  rw [Set.ncard_coe_finset] at hlt
  omega

lemma indep_three (hcf : G.CliqueFree 3) (hn : 6 ≤ Fintype.card V) :
    ∃ I : Finset V, I.card = 3 ∧ ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ G.Adj x y := by
  have hposU : 0 < #(univ : Finset V) := by
    rw [card_univ]
    omega
  obtain ⟨v, hv⟩ := card_pos.mp hposU
  set A := (univ : Finset V).erase v
  set Nv := A.filter (G.Adj v)
  set Mv := A.filter (fun w => ¬ G.Adj v w)
  have hsplit : #Nv + #Mv = #A := by
    simpa [Nv, Mv] using card_filter_add_card_filter_not (s := A) (G.Adj v)
  have hA : A.card = Fintype.card V - 1 := by
    rw [card_erase_of_mem hv, card_univ]
  by_cases hN : 3 ≤ Nv.card
  · obtain ⟨J, hJsub, hJcard⟩ := exists_subset_card_eq hN
    refine ⟨J, hJcard, ?_⟩
    intro x hx y hy hne hxy
    have hxN : x ∈ Nv := hJsub hx
    have hyN : y ∈ Nv := hJsub hy
    have hvx : G.Adj v x := (mem_filter.mp hxN).2
    have hvy : G.Adj v y := (mem_filter.mp hyN).2
    exact hcf {v, x, y} (is3Clique_triple_iff.mpr ⟨hvx, hvy, hxy⟩)
  · have hM : 3 ≤ Mv.card := by
      have hNv : Nv.card ≤ 2 := by omega
      omega
    obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq hM
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hTcard
    have ha : a ∈ Mv := hTsub (by simp)
    have hb : b ∈ Mv := hTsub (by simp)
    have hc : c ∈ Mv := hTsub (by simp)
    have hav : a ≠ v ∧ ¬ G.Adj v a := by
      have h := mem_filter.mp ha
      exact ⟨(mem_erase.mp h.1).1, h.2⟩
    have hbv : b ≠ v ∧ ¬ G.Adj v b := by
      have h := mem_filter.mp hb
      exact ⟨(mem_erase.mp h.1).1, h.2⟩
    have hcv : c ≠ v ∧ ¬ G.Adj v c := by
      have h := mem_filter.mp hc
      exact ⟨(mem_erase.mp h.1).1, h.2⟩
    have hmiss : ¬ G.Adj a b ∨ ¬ G.Adj a c ∨ ¬ G.Adj b c := by
      by_contra hall
      push Not at hall
      exact hcf {a, b, c} (is3Clique_triple_iff.mpr ⟨hall.1, hall.2.1, hall.2.2⟩)
    have take (p q : V) (hpq : p ≠ q) (hnadj : ¬ G.Adj p q)
        (hpv : p ≠ v ∧ ¬ G.Adj v p) (hqv : q ≠ v ∧ ¬ G.Adj v q) :
        ∃ I : Finset V, I.card = 3 ∧ ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ G.Adj x y := by
      refine ⟨{v, p, q}, ?_, ?_⟩
      · rw [card_insert_of_notMem
            (by
              simp only [mem_insert, mem_singleton, not_or]
              exact ⟨Ne.symm hpv.1, Ne.symm hqv.1⟩),
          card_insert_of_notMem (by simpa using hpq), card_singleton]
      · intro x hx y hy hne
        simp only [mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact (hne rfl).elim
        · exact hpv.2
        · exact hqv.2
        · intro h
          exact hpv.2 h.symm
        · exact (hne rfl).elim
        · exact hnadj
        · intro h
          exact hqv.2 h.symm
        · intro h
          exact hnadj h.symm
        · exact (hne rfl).elim
    rcases hmiss with h1 | h2 | h3
    · exact take a b hab h1 hav hbv
    · exact take a c hac h2 hav hcv
    · exact take b c hbc h3 hbv hcv

lemma no_alpha_le_two (hcf : G.CliqueFree 3)
    (hα : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ G.Adj x y) → I.card ≤ 2)
    (hn : 6 ≤ Fintype.card V) : False := by
  obtain ⟨I, hIcard, hI⟩ := indep_three G hcf hn
  have hle := hα I hI
  omega

lemma no_small (hcf : G.CliqueFree 3)
    (halpha : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hn : Fintype.card V ≤ 7) : False := by
  by_cases h0 : Fintype.card V = 0
  · exact alpha_too_big G halpha ∅ (by simp) (by simp [h0])
  · have hpos : 0 < Fintype.card V := by omega
    by_cases h5 : Fintype.card V ≤ 5
    · by_cases h2 : Fintype.card V ≤ 2
      · have hcardU : 0 < #(univ : Finset V) := by
          rw [card_univ]
          exact hpos
        obtain ⟨v, hv⟩ := card_pos.mp hcardU
        exact alpha_too_big G halpha {v}
          (by
            intro x hx y hy hne
            simp only [mem_singleton] at hx hy
            subst x
            subst y
            exact (hne rfl).elim)
          (by rw [card_singleton]; omega)
      · have h3 : 3 ≤ Fintype.card V := by omega
        by_cases hcomp : ∀ a b : V, a ≠ b → G.Adj a b
        · obtain ⟨s, -, hs⟩ :=
            exists_subset_card_eq (show 3 ≤ (univ : Finset V).card by simpa [card_univ] using h3)
          obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp hs
          exact hcf {x, y, z}
            (is3Clique_triple_iff.mpr ⟨hcomp x y hxy, hcomp x z hxz, hcomp y z hyz⟩)
        · push Not at hcomp
          obtain ⟨a, b, hab, hna⟩ := hcomp
          exact alpha_too_big G halpha {a, b}
            (by
              intro x hx y hy hne
              simp only [mem_insert, mem_singleton] at hx hy
              rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
              · exact (hne rfl).elim
              · exact hna
              · intro h
                exact hna h.symm
              · exact (hne rfl).elim)
            (by rw [card_pair hab]; omega)
    · have h6 : 6 ≤ Fintype.card V := by omega
      obtain ⟨I, hIcard, hI⟩ := indep_three G hcf h6
      exact alpha_too_big G halpha I hI (by omega)

lemma no_nine (hcf : G.CliqueFree 3)
    (halpha : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hn : Fintype.card V = 9) : False := by
  have hαfin : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ G.Adj x y) → I.card ≤ 3 := by
    intro I hI
    have hset : G.IsIndepSet (I : Set V) := by
      intro x hx y hy hne
      exact hI x (by simpa using hx) y (by simpa using hy) hne
    have hlt := halpha (I : Set V) hset
    rw [Set.ncard_coe_finset] at hlt
    omega
  have hdeg : ∀ v, (G.neighborFinset v).card ≤ 3 := by
    intro v
    apply hαfin
    intro x hx y hy hne hxy
    have hvx : G.Adj v x := (G.mem_neighborFinset v x).mp hx
    have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp hy
    exact hcf {v, x, y} (is3Clique_triple_iff.mpr ⟨hvx, hvy, hxy⟩)
  by_cases hlow : ∃ v, (G.neighborFinset v).card ≤ 2
  · obtain ⟨v, hv⟩ := hlow
    have hsub : G.neighborFinset v ⊆ univ.erase v := by
      intro w hw
      exact mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v w).mp hw)).symm, mem_univ w⟩
    set M : Finset V := univ.erase v \ G.neighborFinset v
    have hMcard : 6 ≤ M.card := by
      rw [card_sdiff_of_subset hsub, card_erase_of_mem (mem_univ v), card_univ, hn]
      omega
    let S : Set V := (M : Set V)
    have hcfS : (G.induce S).CliqueFree 3 := by
      rw [cliqueFree_induce_iff]
      exact hcf.cliqueFreeOn
    have hcardS : 6 ≤ Fintype.card {x // x ∈ S} := by
      have hcoe : Fintype.card {x // x ∈ M} = M.card := Fintype.card_coe M
      have heq : Fintype.card {x // x ∈ S} = Fintype.card {x // x ∈ M} := by
        simp [S]
      rw [heq, hcoe]
      exact hMcard
    have hα2 : ∀ I : Finset {x // x ∈ S},
        (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ (G.induce S).Adj x y) → I.card ≤ 2 := by
      intro I hI
      by_contra hgt
      have h3 : 3 ≤ I.card := by omega
      obtain ⟨J, hJsub, hJcard⟩ := exists_subset_card_eq h3
      let T0 : Finset V := J.image Subtype.val
      have hT0 : T0.card = 3 := by
        simpa [T0] using (card_image_of_injective J Subtype.val_injective).trans hJcard
      have hvnot : v ∉ T0 := by
        intro hvT
        dsimp only [T0] at hvT
        rw [mem_image] at hvT
        obtain ⟨x, hxJ, hxe⟩ := hvT
        have hxM : (x : V) ∈ M := by simpa [S] using x.property
        rw [hxe] at hxM
        exact (mem_erase.mp (mem_sdiff.mp hxM).1).1 rfl
      have hT : (insert v T0).card = 4 := by
        rw [card_insert_of_notMem hvnot, hT0]
      have hind : ∀ x ∈ insert v T0, ∀ y ∈ insert v T0, x ≠ y → ¬ G.Adj x y := by
        intro x hx y hy hne hxy
        rw [mem_insert] at hx hy
        rcases hx with hx | hx
        · rw [hx] at hne hxy
          rcases hy with hy | hy
          · exact (hne hy.symm).elim
          · dsimp only [T0] at hy
            rw [mem_image] at hy
            obtain ⟨b, hbJ, hbe⟩ := hy
            have hbM : (b : V) ∈ M := by simpa [S] using b.property
            rw [hbe] at hbM
            have hnot : ¬ G.Adj v y := by
              intro hadj
              exact (mem_sdiff.mp hbM).2 ((G.mem_neighborFinset v y).mpr hadj)
            exact hnot hxy
        · dsimp only [T0] at hx
          rw [mem_image] at hx
          obtain ⟨a, haJ, hae⟩ := hx
          rcases hy with hy | hy
          · rw [hy] at hne hxy
            have haM : (a : V) ∈ M := by simpa [S] using a.property
            rw [hae] at haM
            have hnot : ¬ G.Adj x v := by
              intro hadj
              exact (mem_sdiff.mp haM).2 ((G.mem_neighborFinset v x).mpr hadj.symm)
            exact hnot hxy
          · dsimp only [T0] at hy
            rw [mem_image] at hy
            obtain ⟨b, hbJ, hbe⟩ := hy
            have hne' : a ≠ b := by
              intro heq
              apply hne
              rw [← hae, ← hbe, heq]
            have hna := hI a (hJsub haJ) b (hJsub hbJ) hne'
            have hna' : ¬ G.Adj x y := by
              rw [G.induce_adj] at hna
              rw [← hae, ← hbe]
              exact hna
            exact hna' hxy
      have hle := hαfin (insert v T0) hind
      omega
    exact no_alpha_le_two (G.induce S) hcfS hα2 hcardS
  · push Not at hlow
    have h3 : ∀ v, (G.neighborFinset v).card = 3 := by
      intro v
      have hle := hdeg v
      have hnot := hlow v
      omega
    have hsum : ∑ v : V, (G.neighborFinset v).card = 2 * G.edgeSet.ncard := by
      rw [← OMA.R_Erdos128_erdos_128_R1.deg_sum_univ G]
      refine sum_congr rfl fun v _ => ?_
      rw [← SimpleGraph.neighborFinset_eq_filter]
    have h27 : ∑ v : V, (G.neighborFinset v).card = 27 := by
      have hfun : ∑ v : V, (G.neighborFinset v).card = ∑ _v : V, 3 := by
        refine sum_congr rfl fun v _ => h3 v
      rw [hfun, sum_const, card_univ, hn]
      simp
    have htwice : 27 = 2 * G.edgeSet.ncard := by
      rw [← h27, hsum]
    omega

end SmallOrders

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2.H1 := by
  intro hFin hSparse hDense
  intro V _ G hcf hlo hhi hdeg halpha
  classical
  by_cases hC : ∃ c : V → Fin 5, ∀ u v, G.Adj u v → c u + 1 = c v ∨ c v + 1 = c u
  · obtain ⟨c, hc⟩ := hC
    exact OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1.hom_C5_sparse_half G c hc
  · by_cases h7 : Fintype.card V ≤ 7
    · exact (no_small G hcf halpha h7).elim
    · have h8 : 8 ≤ Fintype.card V := by omega
      by_cases h9 : Fintype.card V = 9
      · exact (no_nine G hcf halpha h9).elim
      · by_cases h10 : Fintype.card V ≤ 10
        · have h8or10 : Fintype.card V = 8 ∨ Fintype.card V = 10 := by omega
          exact hFin V G hcf h8or10 hlo hhi hdeg halpha hC
        · have h11 : 11 ≤ Fintype.card V := by omega
          by_cases h6 : 6 * G.edgeSet.ncard ≤ Fintype.card V ^ 2
          · exact hSparse V G hcf h11 hlo hhi hdeg halpha hC h6
          · have h6lt : Fintype.card V ^ 2 < 6 * G.edgeSet.ncard := by omega
            exact hDense V G hcf h11 hlo hhi hdeg halpha hC h6lt

end OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2_H1_R2
