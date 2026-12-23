import OMAStatements.S_arxiv_2310_05248
import Mathlib

/-!
For right degrees at most three, a proposed set T of path ends carries
a sparse family of pairs and triples. Repeated pairs may be suppressed
for counting incidences but retain their full cost in the function f.
On a minimal set failing the half-size estimate, deleting a leaf together
with one other vertex is impossible. The remaining incidence count
forces a union of cycles with a single leaf on each triple.
-/

namespace OMA.R_arxiv_2310_05248_R2
open Finset OMA.S_arxiv_2310_05248

/-- Two local deletion rules on a minimal obstruction. -/
def H1 : Prop :=
  ∀ (m n : ℕ) (N : Fin n → Finset (Fin m)) (U : Finset (Fin m)) (C : Finset (Fin n)),
    let f := fun S : Finset (Fin m) => (univ.filter fun y => 2 ≤ (N y ∩ S).card).card
    let bad := fun U : Finset (Fin m) => ∀ S ⊆ U, 2*S.card+1 < U.card+2*f S
    let B := fun y => N y ∩ U
    let D := fun x => (C.filter fun y => x ∈ B y).card
    let L := fun y => ((B y).filter fun x => D x = 1).card
    bad U → (∀ V ⊂ U, ¬ bad V) →
    ((∀ y ∈ C, 2 ≤ (B y).card ∧ (B y).card ≤ 3) ∧
    (∀ y, 2 ≤ (B y).card → y ∈ C ∨
      (B y).card = 2 ∧ ∃ z ∈ C, B y = B z) ∧
    (∑ y ∈ C, ((B y).card - 1)) ≤ U.card) →
    (∀ x ∈ U, 1 ≤ D x) ∧ (∀ y ∈ C, L y + 2 ≤ (B y).card)

/-- In a sparse family, the cost of the leaves uses up the entire degree surplus. -/
def H2 : Prop :=
  ∀ (m n : ℕ) (N : Fin n → Finset (Fin m)) (U : Finset (Fin m)) (C : Finset (Fin n)),
    let B := fun y => N y ∩ U
    let D := fun x => (C.filter fun y => x ∈ B y).card
    let L := fun y => ((B y).filter fun x => D x = 1).card
    (∀ y ∈ C, 2 ≤ (B y).card) →
    (∑ y ∈ C, ((B y).card - 1)) ≤ U.card →
    ((∀ x ∈ U, 1 ≤ D x) ∧ (∀ y ∈ C, L y + 2 ≤ (B y).card)) →
    (∀ x ∈ U, D x = 1 ∨ D x = 2) ∧
    (∀ y ∈ C, L y + 2 = (B y).card)

/-- Extract a sparse set of terminals from an optimal path cover. -/
def H3 : Prop :=
  ∀ (m n : ℕ) (G : SimpleGraph (Fin m ⊕ Fin n)),
    (∀ a b : Fin m, ¬ G.Adj (Sum.inl a) (Sum.inl b)) →
    (∀ a b : Fin n, ¬ G.Adj (Sum.inr a) (Sum.inr b)) →
    ∀ N : Fin n → Finset (Fin m),
    (∀ y x, x ∈ N y ↔ G.Adj (Sum.inl x) (Sum.inr y)) →
    (∀ y, (N y).card ≤ 3) →
    ¬ (∃ (k : ℕ) (start finish : Fin k → Fin m ⊕ Fin n)
      (paths : ∀ i, G.Path (start i) (finish i)),
      k ≤ deficiency G ∧
      (∀ i j, i ≠ j → List.Disjoint (paths i).val.support (paths j).val.support) ∧
      ∀ x : Fin m, ∃ i, Sum.inl x ∈ (paths i).val.support) →
    let f := fun S : Finset (Fin m) => (univ.filter fun y => 2 ≤ (N y ∩ S).card).card
    let bad := fun U : Finset (Fin m) => ∀ S ⊆ U, 2*S.card+1 < U.card+2*f S
    ∃ T, bad T ∧ ∀ U ⊆ T, ∃ C : Finset (Fin n),
    let B := fun y => N y ∩ U
    (∀ y ∈ C, 2 ≤ (B y).card ∧ (B y).card ≤ 3) ∧
    (∀ y, 2 ≤ (B y).card → y ∈ C ∨
      (B y).card = 2 ∧ ∃ z ∈ C, B y = B z) ∧
    (∑ y ∈ C, ((B y).card - 1)) ≤ U.card

/-- Large neighborhoods or a residual cycle obstruction. -/
def H4 : Prop :=
  ∀ (m n : ℕ) (G : SimpleGraph (Fin m ⊕ Fin n)),
    (∀ a b : Fin m, ¬ G.Adj (Sum.inl a) (Sum.inl b)) →
    (∀ a b : Fin n, ¬ G.Adj (Sum.inr a) (Sum.inr b)) →
    ∀ N : Fin n → Finset (Fin m),
    (∀ y x, x ∈ N y ↔ G.Adj (Sum.inl x) (Sum.inr y)) →
    let f := fun S : Finset (Fin m) => (univ.filter fun y => 2 ≤ (N y ∩ S).card).card
    let bad := fun U : Finset (Fin m) => ∀ S ⊆ U, 2*S.card+1 < U.card+2*f S
    ((∃ y, 4 ≤ (N y).card) ∨
      ∃ (U : Finset (Fin m)) (C : Finset (Fin n)),
    let B := fun y => N y ∩ U
    let D := fun x => (C.filter fun y => x ∈ B y).card
    let L := fun y => ((B y).filter fun x => D x = 1).card
    bad U ∧ (∀ V ⊂ U, ¬ bad V) ∧
    (∀ y ∈ C, 2 ≤ (B y).card ∧ (B y).card ≤ 3) ∧
    (∀ y, 2 ≤ (B y).card → y ∈ C ∨
      (B y).card = 2 ∧ ∃ z ∈ C, B y = B z) ∧
    (∑ y ∈ C, ((B y).card - 1)) ≤ U.card ∧
    (∀ x ∈ U, D x = 1 ∨ D x = 2) ∧
    (∀ y ∈ C, L y + 2 = (B y).card)) →
    ∃ (k : ℕ) (start finish : Fin k → Fin m ⊕ Fin n)
      (paths : ∀ i, G.Path (start i) (finish i)),
      k ≤ deficiency G ∧
      (∀ i j, i ≠ j → List.Disjoint (paths i).val.support (paths j).val.support) ∧
      ∀ x : Fin m, ∃ i, Sum.inl x ∈ (paths i).val.support

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2310_05248.main := by
  classical
  intro peel count extract finish m n G left right
  let N := fun y : Fin n => univ.filter fun x : Fin m => G.Adj (Sum.inl x) (Sum.inr y)
  have hn : ∀ y x, x ∈ N y ↔ G.Adj (Sum.inl x) (Sum.inr y) := by simp [N]
  by_contra fail
  apply fail
  apply finish m n G left right N hn
  by_cases large : ∃ y, 4 ≤ (N y).card
  · exact Or.inl large
  right
  push Not at large
  obtain ⟨T,ht,sparse⟩ := extract m n G left right N hn (fun y => by specialize large y; omega) fail
  let f := fun S : Finset (Fin m) => (univ.filter fun y => 2 ≤ (N y ∩ S).card).card
  let bad := fun U : Finset (Fin m) => ∀ S ⊆ U, 2*S.card+1 < U.card+2*f S
  let W := T.powerset.filter bad
  obtain ⟨U,hu,mn⟩ := exists_min_image W card
    ⟨T,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ht⟩⟩
  obtain ⟨htU,bu⟩ := mem_filter.mp hu
  have minimal : ∀ V ⊂ U, ¬ bad V := by
    intro V sub bv
    apply (not_lt_of_ge (mn V (mem_filter.mpr ⟨mem_powerset.mpr
      (sub.1.trans (mem_powerset.mp htU)),bv⟩))) (card_lt_card sub)
  obtain ⟨C,hc⟩ := sparse U (mem_powerset.mp htU)
  have h := peel m n N U C bu minimal hc
  exact ⟨U,C,bu,minimal,hc.1,hc.2.1,hc.2.2,
    count m n N U C (fun y hy => (hc.1 y hy).1) hc.2.2 h⟩

end OMA.R_arxiv_2310_05248_R2
