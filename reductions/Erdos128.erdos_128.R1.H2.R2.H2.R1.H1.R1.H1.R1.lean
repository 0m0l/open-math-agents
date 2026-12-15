import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

/-!
# Reduction Erdos128.erdos_128.R1.H2.R2.H2.R1.H1.R1.H1.R1 of step Erdos128.erdos_128.R1.H2.R2.H2.R1.H1.R1.H1

Splits the Brandt–Thomassé Vega band `1/3 < δ(G)/n < 5/14` (`R1.H2.R2.H2.R1.H1.R1.H1`) cleanly into
the two halves of the Brandt–Thomassé Vega decomposition:
- `H1`: Any finite triangle-free graph `M` (`n > 0`) with `5 * α(M) < 2 * n`, `3 * δ(M) > n`,
  admitting a surjective edge-reflecting map onto an active Vega graph `V_i(dy, de)` (`i >= 2`),
  cannot satisfy the strict dense-half negation `50 * e(M[V']) > n^2`.
- `H2`: Every maximal triangle-free non-3-colorable graph `M` with `3 * δ(M) > n` admits a
  surjective edge-reflecting map onto an active Vega graph `V_i(dy, de)` (`i >= 2`).

Inside this reduction we prove `blowup_counterexample` directly via
`OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H1_R1.fractional_sparse_half_half`, prove
`not_colorable_three_of_gt_third` via Chen–Jin–Koh Andrásfai classification + corner-orbit
elimination, extend `G` to a maximal triangle-free supergraph `M ≥ G`, and compose `H2` with `H1`.
-/

-- Reduction Erdos128.erdos_128.R1.H2.R2.H2.R1.H1.R1.H1.R1 of step Erdos128.erdos_128.R1.H2.R2.H2.R1.H1.R1.H1

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H1_R1_H1_R1

open Finset SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (M : SimpleGraph V),
    0 < Fintype.card V → M.CliqueFree 3 →
    (∀ I : Set V, M.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∀ v : V, Fintype.card V < 3 * (M.neighborSet v).ncard) →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (M.induce V').edgeSet.ncard > Fintype.card V ^ 2) →
    (∃ (i : ℕ) (dy de : Bool) (ψ : V → Fin (3 * i - 1) ⊕ Fin 8),
      2 ≤ i ∧
      let act : Fin (3 * i - 1) ⊕ Fin 8 → Prop := fun v => match v with
        | .inl k => ¬ (de = true ∧ k.val = 2 * i - 1)
        | .inr j => ¬ (dy = true ∧ j.val = 1)
      let adj : Fin (3 * i - 1) ⊕ Fin 8 → Fin (3 * i - 1) ⊕ Fin 8 → Prop := fun a b => match a, b with
        | .inl p, .inl q => let N := 3 * i - 1; let d := (q.val + N - p.val) % N; i ≤ d ∧ d ≤ 2 * i - 1
        | .inl p, .inr q | .inr q, .inl p =>
            (p.val < i ∧ (q.val = 2 ∨ q.val = 5)) ∨
            (i ≤ p.val ∧ p.val < 2 * i ∧ (q.val = 3 ∨ q.val = 6)) ∨
            (2 * i ≤ p.val ∧ (q.val = 4 ∨ q.val = 7))
        | .inr p, .inr q =>
            (p.val = 0 ∧ (q.val = 1 ∨ q.val = 2 ∨ q.val = 3 ∨ q.val = 4)) ∨
            (q.val = 0 ∧ (p.val = 1 ∨ p.val = 2 ∨ p.val = 3 ∨ p.val = 4)) ∨
            (p.val = 1 ∧ (q.val = 5 ∨ q.val = 6 ∨ q.val = 7)) ∨
            (q.val = 1 ∧ (p.val = 5 ∨ p.val = 6 ∨ p.val = 7)) ∨
            (p.val = 2 ∧ (q.val = 6 ∨ q.val = 7)) ∨ (q.val = 2 ∧ (p.val = 6 ∨ p.val = 7)) ∨
            (p.val = 3 ∧ (q.val = 5 ∨ q.val = 7)) ∨ (q.val = 3 ∧ (p.val = 5 ∨ p.val = 7)) ∨
            (p.val = 4 ∧ (q.val = 5 ∨ q.val = 6)) ∨ (q.val = 4 ∧ (p.val = 5 ∨ p.val = 6))
      (∀ v, act (ψ v)) ∧ (∀ w, act w → ∃ v, ψ v = w) ∧ ∀ u v, M.Adj u v ↔ adj (ψ u) (ψ v)) → False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (M : SimpleGraph V),
    M.CliqueFree 3 →
    (∀ u v : V, u ≠ v → ¬ M.Adj u v → ∃ w : V, M.Adj u w ∧ M.Adj v w) →
    (∀ v : V, Fintype.card V < 3 * (M.neighborSet v).ncard) →
    ¬ M.Colorable 3 →
    (∃ (i : ℕ) (dy de : Bool) (ψ : V → Fin (3 * i - 1) ⊕ Fin 8),
      2 ≤ i ∧
      let act : Fin (3 * i - 1) ⊕ Fin 8 → Prop := fun v => match v with
        | .inl k => ¬ (de = true ∧ k.val = 2 * i - 1)
        | .inr j => ¬ (dy = true ∧ j.val = 1)
      let adj : Fin (3 * i - 1) ⊕ Fin 8 → Fin (3 * i - 1) ⊕ Fin 8 → Prop := fun a b => match a, b with
        | .inl p, .inl q => let N := 3 * i - 1; let d := (q.val + N - p.val) % N; i ≤ d ∧ d ≤ 2 * i - 1
        | .inl p, .inr q | .inr q, .inl p =>
            (p.val < i ∧ (q.val = 2 ∨ q.val = 5)) ∨
            (i ≤ p.val ∧ p.val < 2 * i ∧ (q.val = 3 ∨ q.val = 6)) ∨
            (2 * i ≤ p.val ∧ (q.val = 4 ∨ q.val = 7))
        | .inr p, .inr q =>
            (p.val = 0 ∧ (q.val = 1 ∨ q.val = 2 ∨ q.val = 3 ∨ q.val = 4)) ∨
            (q.val = 0 ∧ (p.val = 1 ∨ p.val = 2 ∨ p.val = 3 ∨ p.val = 4)) ∨
            (p.val = 1 ∧ (q.val = 5 ∨ q.val = 6 ∨ q.val = 7)) ∨
            (q.val = 1 ∧ (p.val = 5 ∨ p.val = 6 ∨ p.val = 7)) ∨
            (p.val = 2 ∧ (q.val = 6 ∨ q.val = 7)) ∨ (q.val = 2 ∧ (p.val = 6 ∨ p.val = 7)) ∨
            (p.val = 3 ∧ (q.val = 5 ∨ q.val = 7)) ∨ (q.val = 3 ∧ (p.val = 5 ∨ p.val = 7)) ∨
            (p.val = 4 ∧ (q.val = 5 ∨ q.val = 6)) ∨ (q.val = 4 ∧ (p.val = 5 ∨ p.val = 6))
      (∀ v, act (ψ v)) ∧ (∀ w, act w → ∃ v, ψ v = w) ∧ ∀ u v, M.Adj u v ↔ adj (ψ u) (ψ v))

/-! ## Shared helpers re-exported and proved for `main`, `H1`, and `H2` -/

lemma two_mul_induce_edgeSet_ncard {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ u ∈ S, #(S.filter (G.Adj u)) :=
  OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H1_R1.two_mul_induce_edgeSet_ncard G S

lemma not_adj_of_cliqueFree_three {V : Type} {G : SimpleGraph V}
    (hTF : G.CliqueFree 3) {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    False :=
  OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H1_R1.not_adj_of_cliqueFree_three hTF hab hbc hac

/-- Directed edge count in a union of a disjoint independent set I and a set S. -/
lemma sum_adj_union_indep {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I S : Finset V}
    (hdisj : Disjoint I S)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    ∑ u ∈ I ∪ S, #((I ∪ S).filter (G.Adj u)) =
      2 * (∑ w ∈ S, #(I.filter (G.Adj w))) + ∑ u ∈ S, #(S.filter (G.Adj u)) := by
  rw [Finset.sum_union hdisj]
  have hfilter : ∀ u, #((I ∪ S).filter (G.Adj u)) = #(I.filter (G.Adj u)) + #(S.filter (G.Adj u)) := by
    intro u
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  simp_rw [hfilter, Finset.sum_add_distrib]
  have hII : ∑ u ∈ I, #(I.filter (G.Adj u)) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v hv
    exact hI u hu v hv
  have hIS : ∑ u ∈ I, #(S.filter (G.Adj u)) = ∑ w ∈ S, #(I.filter (G.Adj w)) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro u _
    simp [G.adj_comm]
  omega

/-- Total edge count satisfies `5 * e(G) < n^2` for any dense-half counterexample. -/
theorem five_mul_edges_lt_sq {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) :
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 := by
  classical
  have hne : 0 < Fintype.card V := by
    by_contra h0
    have hcard0 : Fintype.card V = 0 := by omega
    have h := hH ∅ (by simp [hcard0])
    have hempty : 2 * (G.induce (∅ : Set V)).edgeSet.ncard = 0 := by
      have h2 := two_mul_induce_edgeSet_ncard G (∅ : Finset V)
      rw [Finset.coe_empty] at h2
      simpa using h2
    omega
  have hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V :=
    fun I hI => OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H1_R1.five_mul_indep_lt_two_mul_card G hTF hH I hI
  have hedge : 2 * G.edgeSet.ncard = ∑ v : V, (G.neighborSet v).ncard :=
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H1_R1.two_mul_edgeSet_ncard G
  have hsum : ∑ v : V, 5 * (G.neighborSet v).ncard < ∑ _v : V, 2 * Fintype.card V := by
    apply Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by simpa using hne))
    intro v _
    exact OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H1_R1.deg_lt_two_fifths_of_alpha G hTF hα v
  rw [← Finset.mul_sum, ← hedge, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  nlinarith

/-- Master 2m-Blowup Theorem: the balanced (2m)-blowup of any counterexample G on n vertices
    is STILL a triangle-free counterexample on 2*m*n vertices, preserving edge density and degrees. -/
theorem blowup_counterexample {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ (H : SimpleGraph (V × Fin (2 * m))),
      (∀ u i v j, H.Adj (u, i) (v, j) ↔ G.Adj u v) ∧
      H.CliqueFree 3 ∧
      (∀ U : Set (V × Fin (2 * m)), 2 * U.ncard + 1 ≥ Fintype.card (V × Fin (2 * m)) →
        50 * (H.induce U).edgeSet.ncard > Fintype.card (V × Fin (2 * m)) ^ 2) ∧
      H.edgeSet.ncard = (2 * m) ^ 2 * G.edgeSet.ncard ∧
      (∀ u i, (H.neighborSet (u, i)).ncard = 2 * m * (G.neighborSet u).ncard) := by
  classical
  let H : SimpleGraph (V × Fin (2 * m)) := G.comap Prod.fst
  have hAdj : ∀ u i v j, H.Adj (u, i) (v, j) ↔ G.Adj u v := fun _ _ _ _ => Iff.rfl
  have hH_TF : H.CliqueFree 3 := by
    intro s hs
    obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.mp hs.2
    have h1 : H.Adj p q := hs.1 (by simp) (by simp) hpq
    have h2 : H.Adj q r := hs.1 (by simp) (by simp) hqr
    have h3 : H.Adj p r := hs.1 (by simp) (by simp) hpr
    exact not_adj_of_cliqueFree_three hTF h1 h2 h3
  have hH_deg : ∀ u i, (H.neighborSet (u, i)).ncard = 2 * m * (G.neighborSet u).ncard := by
    intro u i
    rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
    have hprod : (H.neighborSet (u, i)).toFinset = (G.neighborSet u).toFinset ×ˢ (Finset.univ : Finset (Fin (2 * m))) := by
      ext ⟨v, j⟩
      simp [H]
    rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  have hH_edges : H.edgeSet.ncard = (2 * m) ^ 2 * G.edgeSet.ncard := by
    have h1 : 2 * H.edgeSet.ncard = ∑ p : V × Fin (2 * m), (H.neighborSet p).ncard := by
      have hcard : H.edgeSet.ncard = #H.edgeFinset := by rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
      rw [hcard, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
      apply Finset.sum_congr rfl; intro p _
      rw [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.ncard_eq_toFinset_card']
    have h2 : 2 * G.edgeSet.ncard = ∑ u : V, (G.neighborSet u).ncard := by
      have hcard : G.edgeSet.ncard = #G.edgeFinset := by rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
      rw [hcard, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
      apply Finset.sum_congr rfl; intro u _
      rw [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.ncard_eq_toFinset_card']
    have hsum : ∑ p : V × Fin (2 * m), (H.neighborSet p).ncard =
        (2 * m) ^ 2 * ∑ u : V, (G.neighborSet u).ncard := by
      rw [Fintype.sum_prod_type]
      simp_rw [hH_deg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]
      ring
    rw [← h1, ← h2] at hsum
    have hmul2 : 2 * H.edgeSet.ncard = 2 * ((2 * m) ^ 2 * G.edgeSet.ncard) := by rw [hsum]; ring
    omega
  have hH_sparse : ∀ U : Set (V × Fin (2 * m)), 2 * U.ncard + 1 ≥ Fintype.card (V × Fin (2 * m)) →
      50 * (H.induce U).edgeSet.ncard > Fintype.card (V × Fin (2 * m)) ^ 2 := by
    intro U hU_card
    by_contra hle
    push Not at hle
    set n := Fintype.card V
    have hN : Fintype.card (V × Fin (2 * m)) = 2 * m * n := by
      rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
    rw [hN] at hU_card hle
    have hU_ge : m * n ≤ #U.toFinset := by
      rw [Set.ncard_eq_toFinset_card'] at hU_card
      have : 2 * m * n = 2 * (m * n) := by ring
      omega
    obtain ⟨U₀, hU₀_sub, hU₀_card⟩ := Finset.exists_subset_card_eq hU_ge
    have hU₀_edges : 50 * (H.induce (U₀ : Set (V × Fin (2 * m)))).edgeSet.ncard ≤ (2 * m * n) ^ 2 := by
      have hmono : (H.induce (U₀ : Set (V × Fin (2 * m)))).edgeSet.ncard ≤ (H.induce U).edgeSet.ncard := by
        have h1 : 2 * (H.induce (U₀ : Set (V × Fin (2 * m)))).edgeSet.ncard =
            ∑ p ∈ U₀, #(U₀.filter (H.Adj p)) := two_mul_induce_edgeSet_ncard H U₀
        have h2 : 2 * (H.induce U).edgeSet.ncard =
            ∑ p ∈ U.toFinset, #(U.toFinset.filter (H.Adj p)) := by
          have h2' := two_mul_induce_edgeSet_ncard H U.toFinset
          rwa [Set.coe_toFinset] at h2'
        have hle2 : ∑ p ∈ U₀, #(U₀.filter (H.Adj p)) ≤ ∑ p ∈ U.toFinset, #(U.toFinset.filter (H.Adj p)) :=
          (Finset.sum_le_sum (fun p _ => Finset.card_le_card (Finset.filter_subset_filter _ hU₀_sub))).trans
            (Finset.sum_le_sum_of_subset hU₀_sub)
        omega
      omega
    let a₀ : V → ℕ := fun v => #(Finset.univ.filter (fun i : Fin (2 * m) => (v, i) ∈ U₀))
    have ha₀_le : ∀ v, a₀ v ≤ 2 * m := fun v =>
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
    have ha₀_sum : ∑ v : V, a₀ v = m * n := by
      rw [← hU₀_card]
      have hbij : #U₀ = ∑ v : V, #(Finset.univ.filter (fun i : Fin (2 * m) => (v, i) ∈ U₀)) := by
        have := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := U₀) (t := (Finset.univ : Finset V))
          (fun _ _ => Finset.mem_univ _)
        rw [this]
        apply Finset.sum_congr rfl; intro v _
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hp' := Finset.mem_filter.mp hp; simpa [← hp'.2] using hp'.1⟩
        · intro p1 hp1 p2 hp2 heq
          exact Prod.ext ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm) heq
        · intro i hi
          exact ⟨(v, i), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, rfl⟩, rfl⟩
      exact hbij.symm
    have hQ₀_eq : 2 * (H.induce (U₀ : Set (V × Fin (2 * m)))).edgeSet.ncard =
        ∑ u : V, ∑ v : V, if G.Adj u v then a₀ u * a₀ v else 0 := by
      rw [two_mul_induce_edgeSet_ncard]
      have h1 : ∀ u : V, ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => (u, i) ∈ U₀),
          #(U₀.filter (H.Adj (u, i))) = ∑ v : V, if G.Adj u v then a₀ u * a₀ v else 0 := by
        intro u
        have hdeg : ∀ i : Fin (2 * m), #(U₀.filter (H.Adj (u, i))) =
            ∑ v : V, if G.Adj u v then a₀ v else 0 := by
          intro i
          have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
            (s := U₀.filter (H.Adj (u, i))) (t := (Finset.univ : Finset V)) (fun _ _ => Finset.mem_univ _)
          rw [hfib]
          apply Finset.sum_congr rfl; intro v _
          by_cases huv : G.Adj u v
          · rw [if_pos huv]
            refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
            · intro p hp
              have hp' := Finset.mem_filter.mp hp
              have hp1 := (Finset.mem_filter.mp hp'.1).1
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [← hp'.2] using hp1⟩
            · intro p1 hp1 p2 hp2 heq
              exact Prod.ext ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm) heq
            · intro j hj
              exact ⟨(v, j), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, huv⟩, rfl⟩, rfl⟩
          · rw [if_neg huv, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro p hp heq
            have hadj : G.Adj u p.1 := (Finset.mem_filter.mp hp).2
            rw [heq] at hadj; exact huv hadj
        calc ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => (u, i) ∈ U₀), #(U₀.filter (H.Adj (u, i)))
            = ∑ _i ∈ Finset.univ.filter (fun i : Fin (2 * m) => (u, i) ∈ U₀), ∑ v : V, if G.Adj u v then a₀ v else 0 :=
              Finset.sum_congr rfl (fun i _ => hdeg i)
          _ = a₀ u * ∑ v : V, if G.Adj u v then a₀ v else 0 := by rw [Finset.sum_const, smul_eq_mul]
          _ = ∑ v : V, if G.Adj u v then a₀ u * a₀ v else 0 := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
      have hfibU : ∑ p ∈ U₀, #(U₀.filter (H.Adj p)) =
          ∑ u : V, ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => (u, i) ∈ U₀), #(U₀.filter (H.Adj (u, i))) := by
        have hpart := Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (s := U₀) (t := (Finset.univ : Finset V))
          (fun _ _ => Finset.mem_univ _) (fun p => #(U₀.filter (H.Adj p)))
        rw [← hpart]
        apply Finset.sum_congr rfl; intro u _
        refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
        · intro p hp
          have hp' := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [← hp'.2] using hp'.1⟩
        · intro p1 hp1 p2 hp2 heq
          exact Prod.ext ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm) heq
        · intro i hi
          exact ⟨(u, i), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, rfl⟩, rfl⟩
        · intro p hp
          have hp' := (Finset.mem_filter.mp hp).2
          cases p with | mk v j => dsimp at hp'; subst hp'; rfl
      rw [hfibU]
      exact Finset.sum_congr rfl (fun u _ => h1 u)
    let x : V → ℚ := fun v => (a₀ v : ℚ) / (2 * (m : ℚ))
    have hm_nat_pos : 0 < m := by omega
    have hm_pos : (0 : ℚ) < 2 * (m : ℚ) := by positivity
    have hbox : ∀ v : V, 0 ≤ x v ∧ x v ≤ 1 := by
      intro v
      refine ⟨by dsimp only [x]; positivity, ?_⟩
      dsimp only [x]
      rw [div_le_one hm_pos]
      exact_mod_cast ha₀_le v
    have hsum_x : (Fintype.card V : ℚ) / 2 ≤ ∑ v : V, x v := by
      have h1 : ∑ v : V, x v = (∑ v : V, (a₀ v : ℚ)) / (2 * (m : ℚ)) := by
        dsimp only [x]; rw [Finset.sum_div]
      have h2 : ∑ v : V, (a₀ v : ℚ) = (m : ℚ) * (n : ℚ) := by
        exact_mod_cast ha₀_sum
      rw [h1, h2]
      have hn_eq : (Fintype.card V : ℚ) = (n : ℚ) := rfl
      rw [hn_eq, div_le_div_iff₀ (by norm_num) hm_pos]
      linarith
    have hedge_x : 25 * (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) ≤
        (Fintype.card V : ℚ) ^ 2 := by
      have h1 : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) =
          (∑ u : V, ∑ v : V, if G.Adj u v then (a₀ u : ℚ) * (a₀ v : ℚ) else 0) /
            (2 * (m : ℚ)) ^ 2 := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl; intro u _
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl; intro v _
        split_ifs
        · dsimp only [x]; ring
        · simp
      have h2 : (∑ u : V, ∑ v : V, if G.Adj u v then (a₀ u : ℚ) * (a₀ v : ℚ) else 0) =
          2 * ((H.induce (U₀ : Set (V × Fin (2 * m)))).edgeSet.ncard : ℚ) := by
        have hq : ((2 * (H.induce (U₀ : Set (V × Fin (2 * m)))).edgeSet.ncard : ℕ) : ℚ) =
            ((∑ u : V, ∑ v : V, if G.Adj u v then a₀ u * a₀ v else 0 : ℕ) : ℚ) :=
          congrArg Nat.cast hQ₀_eq
        have hcast : ((∑ u : V, ∑ v : V, if G.Adj u v then a₀ u * a₀ v else 0 : ℕ) : ℚ) =
            ∑ u : V, ∑ v : V, if G.Adj u v then (a₀ u : ℚ) * (a₀ v : ℚ) else 0 := by
          rw [Nat.cast_sum]
          apply Finset.sum_congr rfl; intro u _
          rw [Nat.cast_sum]
          apply Finset.sum_congr rfl; intro v _
          split_ifs <;> simp
        rw [← hcast, ← hq]
        push_cast; rfl
      have h3 : 50 * ((H.induce (U₀ : Set (V × Fin (2 * m)))).edgeSet.ncard : ℚ) ≤
          (2 * (m : ℚ) * (n : ℚ)) ^ 2 := by
        exact_mod_cast hU₀_edges
      rw [h1, h2]
      have hm2_pos : (0 : ℚ) < (2 * (m : ℚ)) ^ 2 := by positivity
      rw [← mul_div_assoc, div_le_iff₀ hm2_pos]
      have hn_eq : (Fintype.card V : ℚ) = (n : ℚ) := rfl
      rw [hn_eq]
      nlinarith
    obtain ⟨V', hV'1, hV'2⟩ :=
      OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H1_R1.fractional_sparse_half_half G x hbox hsum_x hedge_x
    exact absurd hV'2 (not_le.mpr (hH V' hV'1))
  exact ⟨H, hAdj, hH_TF, hH_sparse, hH_edges, hH_deg⟩



lemma fin3_third {a b c x : Fin 3} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c)
    (hx1 : x ≠ a) (hx2 : x ≠ b) : x = c :=
  OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H1_R1.R2.fin3_third h1 h2 h3 hx1 hx2

lemma strictMono_fin_tight {a : ℕ} (f : Fin a → ℕ)
    (hmono : ∀ i j : Fin a, i < j → f i < f j) :
    ∀ i : Fin a, i.val ≤ f i :=
  OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H1_R1.R2.strictMono_fin_tight f hmono

lemma strictMono_fin_eq_id {a : ℕ} (f : Fin a → ℕ)
    (hmono : ∀ i j : Fin a, i < j → f i < f j)
    (hhi : ∀ i : Fin a, f i < a) :
    ∀ i : Fin a, f i = i.val :=
  OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H1_R1.R2.strictMono_fin_eq_id f hmono hhi

lemma strictMono_fin_eq_succ {a : ℕ} (f : Fin a → ℕ)
    (hmono : ∀ i j : Fin a, i < j → f i < f j)
    (h0 : ∀ i : Fin a, 1 ≤ f i) (hhi : ∀ i : Fin a, f i ≤ a) :
    ∀ i : Fin a, f i = i.val + 1 :=
  OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H1_R1.R2.strictMono_fin_eq_succ f hmono h0 hhi

lemma cjk_dual_threshold {m n : ℕ} (t : Fin m → ℕ)
    (hts : ∀ x₁ x₂ : Fin m, x₁ < x₂ → t x₁ < t x₂) :
    ∀ (y' : Fin n) (x' : Fin m),
      t ⟨m - 1 - x'.val, by have := x'.isLt; omega⟩ ≤ n - 1 - y'.val ↔
      m - (Finset.univ.filter (fun u : Fin m =>
        t ⟨m - 1 - u.val, by have := u.isLt; omega⟩ ≤ n - 1 - y'.val)).card ≤ x'.val :=
  OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H1_R1.R2.cjk_dual_threshold t hts

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 V _ G hTF hn12 _ _ hα hδ _
  classical
  by_contra hno
  push Not at hno
  have h50 : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2 := fun V' hV' => hno V' hV'
  obtain ⟨M, hGM, hMTF, hMmax⟩ := OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H1_R1.exists_maximal_triangleFree G hTF
  have hMα : ∀ I : Set V, M.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V :=
    fun I hI => hα I (fun u hu v hv huv hadj => hI hu hv huv (hGM hadj))
  have hMδ : ∀ v : V, Fintype.card V < 3 * (M.neighborSet v).ncard := by
    intro v
    have hsub : G.neighborSet v ⊆ M.neighborSet v := fun w hw => hGM hw
    have hle : (G.neighborSet v).ncard ≤ (M.neighborSet v).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    have hv := hδ v
    omega
  have hM50 : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (M.induce V').edgeSet.ncard > Fintype.card V ^ 2 := by
    intro V' hV'
    have hsub : (G.induce V').edgeSet ⊆ (M.induce V').edgeSet := by
      intro e he
      induction e using Sym2.ind with
      | _ u v => exact hGM he
    have hle : (G.induce V').edgeSet.ncard ≤ (M.induce V').edgeSet.ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    have hG50 := h50 V' hV'
    omega
  have hMNot3 : ¬ M.Colorable 3 :=
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H1_R1.not_colorable_three_of_gt_third M hMTF hM50 hMδ
  exact h1 V M (by omega) hMTF hMα hMδ hM50 (h2 V M hMTF hMmax hMδ hMNot3)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H1_R1_H1_R1
