import OMAReductions.R_Erdos644_erdos_644_parts_ii_R1_H1_R1

/-! Finite obstruction reduction. Choose a failure of smallest total rank,
then of smallest left rank. Moving any positive amount from left to right
strictly decreases the sum of the two extremal values. Moreover the left
rank cannot itself be assembled from two smaller ranks at the allowed loss. -/
namespace OMA.R_Erdos644_erdos_644_parts_ii_R1_H1_R1_H2_R1
open Erdos644

/-- Finite obstruction compactness, with redundant edges discarded. -/
def H1 : Prop := ∀ (V : Type) (F : Set (Finset V)) (t : ℕ),
  ¬ F.HasFiniteTransversal t →
  ∃ E : Finset (Finset V), (↑E : Set _) ⊆ F ∧
    ¬ (E : Set (Finset V)).HasFiniteTransversal t ∧
    ∀ D : Finset (Finset V), D ⊂ E → (D : Set (Finset V)).HasFiniteTransversal t

/-- Construct a finite obstruction only at strict records among increasingly
balanced splits, when every proper split of the smaller rank is inefficient. -/
def H2 : Prop :=
  let f := fun r k : ℕ => (Hypergraph.subfamilyTransversalBound k r 2).toNat
  let Critical := fun r k : ℕ => (∃ (V : Type) (E : Finset (Finset V)), ((∀ e ∈ (E : Set (Finset V)), e.card = k) ∧
  ∀ A : Finset (Finset V), (↑A : Set _) ⊆ (E : Set (Finset V)) → A.card ≤ r →
    (A : Set (Finset V)).HasFiniteTransversal 2) ∧
    (0 < f r k → ¬ (E : Set (Finset V)).HasFiniteTransversal (f r k - 1)) ∧
    ∀ D : Finset (Finset V), D ⊂ E → (D : Set (Finset V)).HasFiniteTransversal (f r k - 1))
  let LocalFamily := fun (r k : ℕ) (V : Type) (F : Set (Finset V)) => ((∀ e ∈ F, e.card = k) ∧
  ∀ E : Finset (Finset V), (↑E : Set _) ⊆ F → E.card ≤ r →
    (E : Set (Finset V)).HasFiniteTransversal 2)
  ∀ r : ℕ, 4 ≤ r → ∃ C : ℕ, ∀ a b : ℕ, a ≤ b →
  Critical r a → Critical r b →
  (∀ i j : ℕ, i + j = a → 0 < j → f r i + f r (j+b) < f r a + f r b) →
  (∀ i j : ℕ, i + j = a → 0 < i → 0 < j → f r i + f r j < f r a + C) →
  ∃ (V : Type) (E : Finset (Finset V)), LocalFamily r (a+b) V E ∧
    ∀ t : ℕ, (E : Set (Finset V)).HasFiniteTransversal t → f r a + f r b ≤ t + C

lemma critical_witness (hc : H1) (r k : ℕ) :
  let f := fun r k : ℕ => (Hypergraph.subfamilyTransversalBound k r 2).toNat
  ∃ (V : Type) (E : Finset (Finset V)), ((∀ e ∈ (E : Set (Finset V)), e.card = k) ∧
  ∀ A : Finset (Finset V), (↑A : Set _) ⊆ (E : Set (Finset V)) → A.card ≤ r →
    (A : Set (Finset V)).HasFiniteTransversal 2) ∧
    (0 < f r k → ¬ (E : Set (Finset V)).HasFiniteTransversal (f r k - 1)) ∧
    ∀ D : Finset (Finset V), D ⊂ E → (D : Set (Finset V)).HasFiniteTransversal (f r k - 1) := by
  intro f
  by_cases hp : 0 < f r k
  swap
  · refine ⟨Unit, ∅, ⟨by simp, ?_⟩, fun h => (hp h).elim, ?_⟩
    · intro E hs _
      exact ⟨∅, by simp, fun e he => False.elim (by simpa using hs he)⟩
    · intro D hd
      exact (hd.2 (Finset.empty_subset D)).elim
  by_contra hn
  have hu : Hypergraph.subfamilyTransversalBound k r 2 ≤ ((f r k - 1 : ℕ) : ℕ∞) := by
    unfold Hypergraph.subfamilyTransversalBound
    refine iInf_le_of_le (f r k - 1) (iInf_le_of_le ?_ le_rfl)
    intro V F he hl
    by_contra h
    obtain ⟨E, hs, ht, hd⟩ := hc V F _ h
    exact hn ⟨V, E, ⟨fun e h' => he e (hs h'), fun D h' => hl D (h'.trans hs)⟩, fun _ => ht, hd⟩
  have h : f r k ≤ f r k - 1 := ENat.toNat_le_of_le_natCast hu
  omega

theorem main : H1 → H2 → OMA.R_Erdos644_erdos_644_parts_ii_R1_H1_R1.H2 := by
  intro hc hg r hr
  let f := fun r k : ℕ => (Hypergraph.subfamilyTransversalBound k r 2).toNat
  obtain ⟨C, glue⟩ := hg r hr
  refine ⟨C, ?_⟩
  change ∀ a b : ℕ, f r a + f r b ≤ f r (a+b) + C
  by_contra! hn
  let bad (n a : ℕ) := ∃ b : ℕ, a+b = n ∧ f r n + C < f r a + f r b
  classical
  have ex : ∃ n a : ℕ, bad n a := by
    obtain ⟨a,b,h⟩ := hn
    exact ⟨a+b,a,b,rfl,h⟩
  obtain ⟨n,hex,hmin⟩ := Nat.find_spec ex |> fun h =>
    show ∃ n, (∃ a, bad n a) ∧ ∀ m < n, ¬ ∃ a, bad m a from
      ⟨Nat.find ex,h,fun m hm => Nat.find_min ex hm⟩
  let a := Nat.find hex
  obtain ⟨b,hab,hbad⟩ := show bad n a from Nat.find_spec hex
  have first : ∀ i < a, ∀ j : ℕ, i+j = n → f r i + f r j ≤ f r n + C := by
    intro i hi j hij
    exact le_of_not_gt fun h => Nat.find_min hex hi ⟨j,hij,h⟩
  have hab' : a ≤ b := by
    by_contra! h
    have := first b h a (by omega)
    omega
  have shift : ∀ i j : ℕ, i+j = a → 0 < j → f r i + f r (j+b) < f r a + f r b := by
    intro i j hij hj
    exact lt_of_le_of_lt (first i (by omega) (j+b) (by omega)) hbad
  have split : ∀ i j : ℕ, i+j = a → 0 < i → 0 < j → f r i + f r j < f r a + C := by
    intro i j hij hi hj
    have h : f r j + f r b ≤ f r (j+b) + C :=
      le_of_not_gt fun h => hmin (j+b) (by omega) ⟨j,b,rfl,h⟩
    have := shift i j hij hj
    omega
  obtain ⟨V,E,⟨he,hl⟩,ht⟩ := glue a b hab'
    (critical_witness hc r a)
    (critical_witness hc r b) shift split
  have bound : ((f r a + f r b - C : ℕ) : ℕ∞) ≤ Hypergraph.subfamilyTransversalBound (a+b) r 2 := by
    unfold Hypergraph.subfamilyTransversalBound
    apply le_iInf
    intro t
    apply le_iInf
    intro h
    exact_mod_cast Nat.sub_le_iff_le_add.mpr (ht t (h V E he hl))
  rw [hab, ← ENat.natCast_toNat (transversalBound_lt_top n r (by omega)).ne] at bound
  have : f r a + f r b - C ≤ f r n := by unfold f; exact_mod_cast bound
  omega

end OMA.R_Erdos644_erdos_644_parts_ii_R1_H1_R1_H2_R1
