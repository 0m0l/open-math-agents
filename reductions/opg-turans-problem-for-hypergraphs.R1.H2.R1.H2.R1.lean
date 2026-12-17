import OMAReductions.R_opg_turans_problem_for_hypergraphs_R1_H2_R1
import Mathlib

/-!
# Minimal counterexamples for Turán's `K_5^(3)` conjecture

The open regime `5 ≤ n` of the `K_5^(3)` bound `F.card ≤ n^2 (n - 1)` on `2n` vertices is
reduced, by strong induction on `n`, to
* `H1`: the ten-vertex case `n = 5`;
* `H2`: for `6 ≤ n`, a `K_5^(3)`-free family on `2n` vertices cannot have exactly one edge more
  than the bound while every deletion of two vertices leaves at most `(n-1)^2 (n-2)` edges.

A counterexample contains a subfamily with exactly `n^2 (n - 1) + 1` edges. Deleting any two
vertices leaves a `K_5^(3)`-free family on `2(n - 1)` vertices, which the induction hypothesis
bounds. Restriction to a vertex subset is transported to `Fin` along the order embedding.
-/

namespace OMA.R_opg_turans_problem_for_hypergraphs_R1_H2_R1_H2_R1

open Finset

private theorem map_restrict {N m : ℕ} (B : Finset (Fin N)) (hB : B.card = m)
    (F : Finset (Finset (Fin N))) :
    ∃ G : Finset (Finset (Fin m)),
      ∃ f : Fin m ↪ Fin N, G.map (Finset.mapEmbedding f).toEmbedding = F.filter (· ⊆ B) := by
  classical
  let f : Fin m ↪ Fin N := (B.orderEmbOfFin hB).toEmbedding
  let H := F.filter (· ⊆ B)
  let G := H.preimage (Finset.map f) (Finset.map_injective f).injOn
  refine ⟨G, f, ?_⟩
  change G.map (Finset.mapEmbedding f).toEmbedding = H
  rw [map_eq_image]
  change G.image (Finset.map f) = H
  rw [show G.image (Finset.map f) = H.filter (· ∈ Set.range (Finset.map f)) from
    Finset.image_preimage _ _ _]
  apply filter_eq_self.mpr
  intro t ht
  refine ⟨t.preimage f f.injective.injOn, ?_⟩
  rw [map_eq_image, image_preimage]
  apply filter_eq_self.mpr
  intro x hx
  change x ∈ Set.range (B.orderEmbOfFin hB)
  rw [range_orderEmbOfFin]
  exact (mem_filter.mp ht).2 hx

/-- A `K_5^(3)`-free family restricted to an `m`-subset obeys any bound valid on `Fin m`. -/
private theorem board_bound {N m cap : ℕ} (B : Finset (Fin N)) (hB : B.card = m)
    (F : Finset (Finset (Fin N))) (hu : ∀ e ∈ F, e.card = 3)
    (hf : ∀ K : Finset (Fin N), K.card = 5 → ¬ K.powersetCard 3 ⊆ F)
    (hs : ∀ G : Finset (Finset (Fin m)), (∀ e ∈ G, e.card = 3) →
      (∀ K : Finset (Fin m), K.card = 5 → ¬ K.powersetCard 3 ⊆ G) → G.card ≤ cap) :
    (F.filter (· ⊆ B)).card ≤ cap := by
  classical
  obtain ⟨G, f, heq⟩ := map_restrict B hB F
  rw [← heq, card_map]
  apply hs G
  · intro e he
    have hm : e.map f ∈ F.filter (· ⊆ B) := by
      rw [← heq]
      exact mem_map.mpr ⟨e, he, rfl⟩
    simpa only [card_map] using hu (e.map f) (mem_filter.mp hm).1
  · intro K hK hsub
    apply hf (K.map f) (by simpa only [card_map] using hK)
    rw [Finset.powersetCard_map]
    intro e he
    obtain ⟨a, ha, rfl⟩ := mem_map.mp he
    have hm : a.map f ∈ F.filter (· ⊆ B) := by
      rw [← heq]
      exact mem_map.mpr ⟨a, hsub ha, rfl⟩
    exact (mem_filter.mp hm).1

private theorem filter_disjoint {N : ℕ} (D : Finset (Fin N)) (F : Finset (Finset (Fin N))) :
    F.filter (fun e => Disjoint D e) = F.filter (· ⊆ univ \ D) := by
  ext e
  simp only [mem_filter]
  constructor
  · rintro ⟨he, hdis⟩
    exact ⟨he, fun x hx => mem_sdiff.mpr ⟨mem_univ x, fun hD => disjoint_left.mp hdis hD hx⟩⟩
  · rintro ⟨he, hsub⟩
    exact ⟨he, disjoint_left.mpr fun x hD hx => (mem_sdiff.mp (hsub hx)).2 hD⟩

/-- The ten-vertex case `n = 5`: `ex(10, K_5^(3)) ≤ 100`. -/
def H1 : Prop :=
  ∀ F : Finset (Finset (Fin (2 * 5))),
    (∀ e ∈ F, e.card = 3) →
    (∀ K : Finset (Fin (2 * 5)), K.card = 5 → ¬ K.powersetCard 3 ⊆ F) →
    F.card ≤ 5 ^ 2 * (5 - 1)

/-- For `6 ≤ n`, exclude a family with exactly one edge above the bound all of whose
two-vertex deletions satisfy the bound for `n - 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ F : Finset (Finset (Fin (2 * n))),
    (∀ e ∈ F, e.card = 3) →
    (∀ K : Finset (Fin (2 * n)), K.card = 5 → ¬ K.powersetCard 3 ⊆ F) →
    F.card = n ^ 2 * (n - 1) + 1 →
    (∀ D : Finset (Fin (2 * n)), D.card = 2 →
      (F.filter fun e => Disjoint D e).card ≤ (n - 1) ^ 2 * (n - 1 - 1)) →
    False

theorem main : H1 → H2 → OMA.R_opg_turans_problem_for_hypergraphs_R1_H2_R1.H2 := by
  intro h1 h2
  have key : ∀ n : ℕ, 5 ≤ n → ∀ F : Finset (Finset (Fin (2 * n))),
      (∀ e ∈ F, e.card = 3) →
      (∀ K : Finset (Fin (2 * n)), K.card = 5 → ¬ K.powersetCard 3 ⊆ F) →
      F.card ≤ n ^ 2 * (n - 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn F hu hf
      rcases (show n = 5 ∨ 6 ≤ n by omega) with rfl | h6
      · exact h1 F hu hf
      by_contra! hlt
      obtain ⟨G, hGF, hGc⟩ :=
        exists_subset_card_eq (s := F) (n := n ^ 2 * (n - 1) + 1) (by omega)
      have hGu : ∀ e ∈ G, e.card = 3 := fun e he => hu e (hGF he)
      have hGf : ∀ K : Finset (Fin (2 * n)), K.card = 5 → ¬ K.powersetCard 3 ⊆ G :=
        fun K hK hKG => hf K hK (hKG.trans hGF)
      apply h2 n h6 G hGu hGf hGc
      intro D hD
      rw [filter_disjoint]
      have hB : (univ \ D).card = 2 * (n - 1) := by
        rw [card_sdiff_of_subset (subset_univ D), card_univ, Fintype.card_fin, hD]
        omega
      exact board_bound (univ \ D) hB G hGu hGf
        (fun G' hu' hf' => ih (n - 1) (by omega) (by omega) G' hu' hf')
  intro n F hn hu hf
  exact key n hn F hu hf

end OMA.R_opg_turans_problem_for_hypergraphs_R1_H2_R1_H2_R1
