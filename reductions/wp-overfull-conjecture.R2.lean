import OMAStatements.S_wp_overfull_conjecture
import Mathlib

/-!
Reduction of the overfull conjecture (`wp-overfull-conjecture`) by converting the real inequality
`Δ(G) > |V| / 3` into `Fintype.card V < 3 * G.maxDegree` with `1 ≤ G.maxDegree`, proving
`2 ≤ Fintype.card V`, unconditionally discharging `|V| = 2` (where `G ≅ K_2` is neither class `2`
nor contains an overfull subgraph of maximum degree `1`), and splitting `G.maxDegree ≤ 2` (`H1`)
from `3 ≤ G.maxDegree` (`H2`) on `3 ≤ |V|`.
-/

namespace OMA.R_wp_overfull_conjecture_R2

open OMA.S_wp_overfull_conjecture SimpleGraph
open scoped Classical

private lemma nat_bounds_of_overfull_hyp {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hgt : (G.maxDegree : ℝ) > (Fintype.card V : ℝ) / 3) :
    Fintype.card V < 3 * G.maxDegree ∧ 1 ≤ G.maxDegree ∧ 2 ≤ Fintype.card V := by
  have hlt_real : (Fintype.card V : ℝ) < 3 * (G.maxDegree : ℝ) := by linarith
  have hlt : Fintype.card V < 3 * G.maxDegree := by exact_mod_cast hlt_real
  have hΔ1 : 1 ≤ G.maxDegree := by omega
  have hne : Nonempty V := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have h0 : G.maxDegree = 0 := by simp [SimpleGraph.maxDegree]
    omega
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  have hdegv : 1 ≤ G.degree v := by omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree]; omega : 0 < (G.neighborFinset v).card)
  have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
  have hV2 : 2 ≤ Fintype.card V := by
    have hle := Finset.card_le_univ ({v, w} : Finset V)
    rwa [Finset.card_pair (G.ne_of_adj hvw)] at hle
  exact ⟨hlt, hΔ1, hV2⟩

private lemma discharge_card_two {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV2 : Fintype.card V = 2) (hΔ1 : 1 ≤ G.maxDegree) :
    IsClassTwo G ↔ ∃ S : G.Subgraph, IsOverfull S ∧ subMaxDegree S = G.maxDegree := by
  let eqv : Fin 2 ≃ V := (Fintype.equivFinOfCardEq hV2).symm
  let a : V := eqv 0
  let b : V := eqv 1
  have hab_ne : a ≠ b := fun h => absurd (eqv.injective h) (by decide)
  have hall : ∀ x : V, x = a ∨ x = b := by
    intro x
    have hx : eqv (eqv.symm x) = x := eqv.apply_symm_apply x
    match i : eqv.symm x with
    | ⟨0, _⟩ => left; rw [← hx, i]; rfl
    | ⟨1, _⟩ => right; rw [← hx, i]; rfl
  have hΔ_eq1 : G.maxDegree = 1 := by
    have hle1 : G.maxDegree ≤ 1 := by
      have : Nonempty V := ⟨a⟩
      obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
      rw [hv, ← G.card_neighborFinset_eq_degree]
      have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := by
        intro w hw
        exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v w).mp hw)).symm, Finset.mem_univ w⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hV2] at hle
      exact hle
    omega
  have hsub_edges : Subsingleton G.edgeSet := by
    refine ⟨fun e₁ e₂ => ?_⟩
    apply Subtype.ext
    have h1 := e₁.2
    have h2 := e₂.2
    generalize hEq1 : e₁.1 = p1 at h1
    generalize hEq2 : e₂.1 = p2 at h2
    induction p1 using Sym2.ind with
    | _ x1 y1 =>
      induction p2 using Sym2.ind with
      | _ x2 y2 =>
        have hadj1 : G.Adj x1 y1 := by simpa [SimpleGraph.mem_edgeSet] using h1
        have hadj2 : G.Adj x2 y2 := by simpa [SimpleGraph.mem_edgeSet] using h2
        rcases hall x1 with rfl | rfl <;> rcases hall y1 with rfl | rfl <;>
          rcases hall x2 with rfl | rfl <;> rcases hall y2 with rfl | rfl <;>
          first | rfl | exact Sym2.eq_swap | exact absurd hadj1 (G.loopless.irrefl _) | exact absurd hadj2 (G.loopless.irrefl _)
  have hnot_c2 : ¬ IsClassTwo G := by
    intro hc2
    unfold IsClassTwo at hc2
    have hcol1 : G.lineGraph.Colorable 1 :=
      ⟨⟨fun _ => 0, fun {e₁ e₂} hadj => absurd (Subsingleton.elim e₁ e₂) (G.lineGraph.ne_of_adj hadj)⟩⟩
    have hle1 : G.lineGraph.chromaticNumber ≤ (1 : ℕ∞) := hcol1.chromaticNumber_le
    rw [hc2, hΔ_eq1] at hle1
    have h2le1 : (2 : ℕ) ≤ 1 := by exact_mod_cast hle1
    omega
  have hnot_ov : ¬ ∃ S : G.Subgraph, IsOverfull S ∧ subMaxDegree S = G.maxDegree := by
    rintro ⟨S, hov, hSΔ⟩
    unfold IsOverfull at hov
    rw [hSΔ, hΔ_eq1] at hov
    have hE_le1 : S.edgeSet.ncard ≤ 1 := by
      have hsub : S.edgeSet ⊆ G.edgeSet := S.edgeSet_subset
      have hG_le1 : G.edgeSet.ncard ≤ 1 := by
        rw [Set.ncard_eq_toFinset_card']
        refine Finset.card_le_one.mpr ?_
        intro x hx y hy
        exact congrArg Subtype.val
          (Subsingleton.elim (⟨x, Set.mem_toFinset.mp hx⟩ : G.edgeSet) ⟨y, Set.mem_toFinset.mp hy⟩)
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hG_le1
    have hV_ge2 : 2 ≤ S.verts.ncard := by
      have hS1 : 1 ≤ S.coe.maxDegree := by simpa [subMaxDegree, hΔ_eq1] using hSΔ.ge
      have hneS : Nonempty S.verts := by
        by_contra hemp
        rw [not_nonempty_iff] at hemp
        have : S.coe.maxDegree = 0 := by simp [SimpleGraph.maxDegree]
        omega
      obtain ⟨v, hv⟩ := S.coe.exists_maximal_degree_vertex
      rw [hv, ← SimpleGraph.card_neighborSet_eq_degree] at hS1
      have hne_nb : Nonempty (S.coe.neighborSet v) := by
        by_contra hemp
        have hempty : IsEmpty (S.coe.neighborSet v) := not_nonempty_iff.mp hemp
        rw [@Fintype.card_eq_zero _ (Subtype.fintype (Membership.mem (S.coe.neighborSet v))) hempty] at hS1
        omega
      obtain ⟨⟨w, hvw⟩⟩ := hne_nb
      have hle : 2 ≤ Fintype.card S.verts := by
        have h2 := Finset.card_le_univ ({v, w} : Finset S.verts)
        rwa [Finset.card_pair (S.coe.ne_of_adj hvw)] at h2
      have hnc : S.verts.ncard = Fintype.card S.verts := by
        rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
      omega
    omega
  exact iff_of_false hnot_c2 hnot_ov

/-- Low maximum degree (`Δ ∈ {1, 2}`, `3 ≤ |V| < 3Δ`) case of the overfull conjecture. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    3 ≤ Fintype.card V → (G.maxDegree = 1 ∨ G.maxDegree = 2) →
    Fintype.card V < 3 * G.maxDegree →
      (IsClassTwo G ↔ ∃ S : G.Subgraph, IsOverfull S ∧ subMaxDegree S = G.maxDegree)

/-- Main range (`3 ≤ Δ`, `3 ≤ |V| < 3Δ`) of the overfull conjecture. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    3 ≤ Fintype.card V → 3 ≤ G.maxDegree →
    Fintype.card V < 3 * G.maxDegree →
      (IsClassTwo G ↔ ∃ S : G.Subgraph, IsOverfull S ∧ subMaxDegree S = G.maxDegree)

theorem main : H1 → H2 → type_of% @OMA.S_wp_overfull_conjecture.main := by
  intro h1 h2 V _ G _ hgt
  obtain ⟨hlt, hΔ1, hV2⟩ := nat_bounds_of_overfull_hyp G hgt
  by_cases h2V : Fintype.card V = 2
  · exact discharge_card_two G h2V hΔ1
  · by_cases hΔ2 : G.maxDegree ≤ 2
    · exact h1 V G (by omega) (by omega) hlt
    · exact h2 V G (by omega) (by omega) hlt

end OMA.R_wp_overfull_conjecture_R2
