import OMAReductions.R_arxiv_2309_16252_R3_H2_R1_H3_R1

/-!
Two-generation by maximal-subgroup incidence.
Credit: @Gonhog-Creator

Separate the explicit permutation family from the remaining simple groups.
For the latter, count pairs in two conjugacy-invariant samples. Taking both
samples to be the entire group gives the standard maximal-subgroup zeta
criterion at 2. Taking two classes meeting no common maximal subgroup
gives a zero sum, as in the invariable generation approach of Guralnick
and Malle. No classification or generation theorem is assumed in the count.
-/

namespace OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R1_H1_R1

open Finset
open scoped Classical

def H1 : Prop := ∀ n : ℕ, 5 ≤ n → ∃ a b : alternatingGroup (Fin n),
    Subgroup.closure ({a,b} : Set (alternatingGroup (Fin n))) = ⊤

def H2 : Prop := ∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G],
    commutator G = ⊤ →
    (∀ n : ℕ, 5 ≤ n → ¬ Nonempty (alternatingGroup (Fin n) ≃* G)) →
    ∃ X Y : Finset G,
      (∀ g : G, ∀ x ∈ X, g * x * g⁻¹ ∈ X) ∧
      (∀ g : G, ∀ y ∈ Y, g * y * g⁻¹ ∈ Y) ∧
      ∑ M ∈ (univ : Finset (Subgroup G)).filter IsCoatom,
        (X.filter (· ∈ M)).card * (Y.filter (· ∈ M)).card < X.card * Y.card

lemma pair_bound {G : Type} [Group G] [Fintype G] (X Y : Finset G)
    (h : ∑ M ∈ (univ : Finset (Subgroup G)).filter IsCoatom,
        (X.filter (· ∈ M)).card * (Y.filter (· ∈ M)).card < X.card * Y.card) :
    ∃ a b : G, Subgroup.closure ({a,b} : Set G) = ⊤ := by
  let S := (univ : Finset (Subgroup G)).filter IsCoatom
  let B (M : Subgroup G) := (X.filter (· ∈ M)) ×ˢ (Y.filter (· ∈ M))
  by_contra! bad
  have cover : X ×ˢ Y ⊆ S.biUnion B := by
    rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨M, hm, hle⟩ :=
      (eq_top_or_exists_le_coatom (Subgroup.closure ({a,b} : Set G))).resolve_left (bad a b)
    have haM : a ∈ M := hle (Subgroup.subset_closure (by simp : a ∈ ({a,b} : Set G)))
    have hbM : b ∈ M := hle (Subgroup.subset_closure (by simp : b ∈ ({a,b} : Set G)))
    exact mem_biUnion.mpr ⟨M, mem_filter.mpr ⟨mem_univ _, hm⟩,
      mem_product.mpr ⟨mem_filter.mpr ⟨ha,haM⟩, mem_filter.mpr ⟨hb,hbM⟩⟩⟩
  apply (not_le.mpr h)
  calc
    X.card * Y.card = (X ×ˢ Y).card := by rw [card_product]
    _ ≤ (S.biUnion B).card := card_le_card cover
    _ ≤ ∑ M ∈ S, (B M).card := card_biUnion_le
    _ = _ := by simp only [B, S, card_product]

theorem main : H1 → H2 → OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R1.H1 := by
  intro ha ho G inst fin simple perfect
  let := Fintype.ofFinite G
  by_cases h : ∃ n : ℕ, 5 ≤ n ∧ Nonempty (alternatingGroup (Fin n) ≃* G)
  · obtain ⟨n, hn, ⟨e⟩⟩ := h
    obtain ⟨a,b,hab⟩ := ha n hn
    refine ⟨e a, e b, ?_⟩
    have he := MonoidHom.map_closure e.toMonoidHom ({a,b} : Set (alternatingGroup (Fin n)))
    rw [hab, Subgroup.map_top_of_surjective _ e.surjective, Set.image_pair] at he
    exact he.symm
  · obtain ⟨X,Y,_,_,hc⟩ := ho G perfect (fun n hn e => h ⟨n,hn,e⟩)
    exact pair_bound X Y hc

end OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R1_H1_R1
