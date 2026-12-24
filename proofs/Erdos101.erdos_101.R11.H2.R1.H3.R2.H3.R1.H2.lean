import OMAReductions.R_Erdos101_erdos_101_R11_H2_R1_H3_R2_H3_R1
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite

/-!
# Tripartite triangle removal for edge-disjoint triples

Given an edge-disjoint collection `A` of ordered triples in `P × P × P` of size at least
`c * |P| ^ 2`, we form the tripartite simple graph `TripartiteFromTriangles.graph T` on
`↥P ⊕ ↥P ⊕ ↥P`, apply `TripartiteFromTriangles.farFromTriangleFree` and the triangle
removal lemma, and project the resulting 3-cliques back to triples `B` supported by `A`.
-/

-- Credit: @longvvy

namespace OMA.Proof.Erdos101_R11_H2_R1_H3_R2_H3_R1_H2

open Finset SimpleGraph SimpleGraph.TripartiteFromTriangles
open scoped Classical

private noncomputable def packTriples (P : Finset (ℝ × ℝ))
    (A : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (hmem : ∀ u ∈ A, u.1 ∈ P ∧ u.2.1 ∈ P ∧ u.2.2 ∈ P) : Finset (↥P × ↥P × ↥P) :=
  A.attach.image fun u =>
    (⟨u.1.1, (hmem u.1 u.2).1⟩, ⟨u.1.2.1, (hmem u.1 u.2).2.1⟩, ⟨u.1.2.2, (hmem u.1 u.2).2.2⟩)

private lemma packTriples_card {P : Finset (ℝ × ℝ)}
    {A : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))}
    (hmem : ∀ u ∈ A, u.1 ∈ P ∧ u.2.1 ∈ P ∧ u.2.2 ∈ P) :
    (packTriples P A hmem).card = A.card := by
  unfold packTriples
  rw [card_image_of_injective, card_attach]
  intro u v huv
  apply Subtype.ext
  have h1 := congrArg (fun x : ↥P × ↥P × ↥P => x.1.val) huv
  have h2 := congrArg (fun x : ↥P × ↥P × ↥P => x.2.1.val) huv
  have h3 := congrArg (fun x : ↥P × ↥P × ↥P => x.2.2.val) huv
  exact Prod.ext h1 (Prod.ext h2 h3)

private lemma mem_packTriples_iff {P : Finset (ℝ × ℝ)}
    {A : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))}
    (hmem : ∀ u ∈ A, u.1 ∈ P ∧ u.2.1 ∈ P ∧ u.2.2 ∈ P)
    {q : ↥P × ↥P × ↥P} :
    q ∈ packTriples P A hmem ↔ (q.1.val, q.2.1.val, q.2.2.val) ∈ A := by
  unfold packTriples
  rw [mem_image]
  constructor
  · rintro ⟨⟨u, hu⟩, _, rfl⟩
    exact hu
  · intro hq
    refine ⟨⟨(q.1.val, q.2.1.val, q.2.2.val), hq⟩, mem_attach _ _, ?_⟩
    exact Prod.ext (Subtype.ext rfl) (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))

private lemma packTriples_disjoint {P : Finset (ℝ × ℝ)}
    {A : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))}
    (hmem : ∀ u ∈ A, u.1 ∈ P ∧ u.2.1 ∈ P ∧ u.2.2 ∈ P)
    (hdis : ∀ u ∈ A, ∀ v ∈ A, u ≠ v →
      ¬ ((u.1 = v.1 ∧ u.2.1 = v.2.1) ∨ (u.1 = v.1 ∧ u.2.2 = v.2.2) ∨
        (u.2.1 = v.2.1 ∧ u.2.2 = v.2.2))) :
    ExplicitDisjoint (packTriples P A hmem) where
  inj₀ := by
    intro a b c a' h₁ h₂
    rw [mem_packTriples_iff] at h₁ h₂
    by_contra hne
    have hne' : (a.val, b.val, c.val) ≠ (a'.val, b.val, c.val) := by
      intro h; exact hne (Subtype.ext (congrArg Prod.fst h))
    exact hdis _ h₁ _ h₂ hne' (Or.inr (Or.inr ⟨rfl, rfl⟩))
  inj₁ := by
    intro a b c b' h₁ h₂
    rw [mem_packTriples_iff] at h₁ h₂
    by_contra hne
    have hne' : (a.val, b.val, c.val) ≠ (a.val, b'.val, c.val) := by
      intro h; exact hne (Subtype.ext (congrArg (fun x => x.2.1) h))
    exact hdis _ h₁ _ h₂ hne' (Or.inr (Or.inl ⟨rfl, rfl⟩))
  inj₂ := by
    intro a b c c' h₁ h₂
    rw [mem_packTriples_iff] at h₁ h₂
    by_contra hne
    have hne' : (a.val, b.val, c.val) ≠ (a.val, b.val, c'.val) := by
      intro h; exact hne (Subtype.ext (congrArg (fun x => x.2.2) h))
    exact hdis _ h₁ _ h₂ hne' (Or.inl ⟨rfl, rfl⟩)

theorem solution_H2 : OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R2_H3_R1.H2 := by
  intro c hc
  let δ := triangleRemovalBound (c / 9)
  have hδ : 0 < δ := triangleRemovalBound_pos (by positivity)
  refine ⟨27 * δ, by positivity, 0, ?_⟩
  intro P A _ hA hmem hdis
  let T := packTriples P A hmem
  have : ExplicitDisjoint T := packTriples_disjoint hmem hdis
  have hTcard : T.card = A.card := packTriples_card hmem
  have hfar : (graph T).FarFromTriangleFree (c / 9) := by
    apply TripartiteFromTriangles.farFromTriangleFree
    rw [hTcard, Fintype.card_coe]
    have hsq : ((P.card : ℝ) + (P.card : ℝ) + (P.card : ℝ)) ^ 2 = 9 * (P.card : ℝ) ^ 2 := by ring
    push_cast
    rw [hsq]
    linarith only [hA]
  have hlow := hfar.le_card_cliqueFinset
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe] at hlow
  let Q := (univ : Finset (↥P × ↥P × ↥P)).filter fun q => toTriangle q ∈ (graph T).cliqueFinset 3
  let B := Q.image fun q => (q.1.val, q.2.1.val, q.2.2.val)
  have hcover : (graph T).cliqueFinset 3 ⊆ Q.image toTriangle := by
    intro s hs
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ :=
      SimpleGraph.is3Clique_iff.mp (mem_cliqueFinset_iff.mp hs)
    obtain ⟨a, b, c', he, _, _, _⟩ := graph_triple hxy hxz hyz
    have hto : toTriangle (a, b, c') = {x, y, z} := he.trans (by ext v; simp)
    refine mem_image.mpr ⟨(a, b, c'), mem_filter.mpr ⟨mem_univ _, hto ▸ hs⟩, hto⟩
  have hBcard : ((graph T).cliqueFinset 3).card ≤ B.card := by
    refine (card_le_card hcover).trans (card_image_le.trans ?_)
    have hinj : Function.Injective (fun q : ↥P × ↥P × ↥P => (q.1.val, q.2.1.val, q.2.2.val)) := by
      rintro ⟨a, b, e⟩ ⟨a', b', e'⟩ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg (fun x => x.2.1) heq
      have h3 := congrArg (fun x => x.2.2) heq
      exact Prod.ext (Subtype.ext h1) (Prod.ext (Subtype.ext h2) (Subtype.ext h3))
    rw [card_image_of_injective _ hinj]
  refine ⟨B, ?_, ?_⟩
  · have hcube : (27 * δ) * (P.card : ℝ) ^ 3 =
        δ * ((P.card : ℝ) + ((P.card : ℝ) + (P.card : ℝ))) ^ 3 := by ring
    push_cast at hlow
    have hBcast : (((graph T).cliqueFinset 3).card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hBcard
    linarith only [hlow, hBcast, hcube]
  · intro t ht
    obtain ⟨q, hqQ, rfl⟩ := mem_image.mp ht
    have hcliq : (graph T).IsNClique 3 (toTriangle q) :=
      mem_cliqueFinset_iff.mp (mem_filter.mp hqQ).2
    have hpair := hcliq.isClique
    have h0 : Sum.inl q.1 ∈ (toTriangle q : Set (↥P ⊕ ↥P ⊕ ↥P)) :=
      mem_coe.mpr (by show Sum.inl q.1 ∈ ({Sum.inl q.1, Sum.inr (Sum.inl q.2.1), Sum.inr (Sum.inr q.2.2)} : Finset (↥P ⊕ ↥P ⊕ ↥P)); simp)
    have h1 : Sum.inr (Sum.inl q.2.1) ∈ (toTriangle q : Set (↥P ⊕ ↥P ⊕ ↥P)) :=
      mem_coe.mpr (by show Sum.inr (Sum.inl q.2.1) ∈ ({Sum.inl q.1, Sum.inr (Sum.inl q.2.1), Sum.inr (Sum.inr q.2.2)} : Finset (↥P ⊕ ↥P ⊕ ↥P)); simp)
    have h2 : Sum.inr (Sum.inr q.2.2) ∈ (toTriangle q : Set (↥P ⊕ ↥P ⊕ ↥P)) :=
      mem_coe.mpr (by show Sum.inr (Sum.inr q.2.2) ∈ ({Sum.inl q.1, Sum.inr (Sum.inl q.2.1), Sum.inr (Sum.inr q.2.2)} : Finset (↥P ⊕ ↥P ⊕ ↥P)); simp)
    have h01 : (graph T).Adj (Sum.inl q.1) (Sum.inr (Sum.inl q.2.1)) := hpair h0 h1 (by simp)
    have h02 : (graph T).Adj (Sum.inl q.1) (Sum.inr (Sum.inr q.2.2)) := hpair h0 h2 (by simp)
    have h12 : (graph T).Adj (Sum.inr (Sum.inl q.2.1)) (Sum.inr (Sum.inr q.2.2)) := hpair h1 h2 (by simp)
    obtain ⟨c₁, hc₁⟩ := Graph.in₀₁_iff.mp h01
    obtain ⟨b₂, hb₂⟩ := Graph.in₀₂_iff.mp h02
    obtain ⟨a₃, ha₃⟩ := Graph.in₁₂_iff.mp h12
    rw [mem_packTriples_iff] at hc₁ hb₂ ha₃
    exact ⟨_, hc₁, _, hb₂, _, ha₃, rfl, rfl, rfl, rfl, rfl, rfl⟩

end OMA.Proof.Erdos101_R11_H2_R1_H3_R2_H3_R1_H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R2_H3_R1.H2 :=
  OMA.Proof.Erdos101_R11_H2_R1_H3_R2_H3_R1_H2.solution_H2
