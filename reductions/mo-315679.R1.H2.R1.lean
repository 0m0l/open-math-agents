import OMAReductions.R_mo_315679_R1
import Mathlib.Combinatorics.Hall.Finite

/-! Split the prime-product matching condition into small-set expansion
and the absence of empty rectangles between two large sets. -/

namespace OMA.R_mo_315679_R1_H2_R1

open Finset

private theorem perm_of_expansion_and_crossing {α : Type*} [Fintype α] [DecidableEq α]
    (R : α → α → Prop) [DecidableRel R] (symm : ∀ ⦃i j⦄, R i j → R j i)
    (small : ∀ s : Finset α, 2*s.card ≤ Fintype.card α →
      s.card ≤ (s.biUnion fun i => univ.filter (R i)).card)
    (cross : ∀ s t : Finset α, Fintype.card α < 2*s.card →
      Fintype.card α < 2*t.card → ∃ i ∈ s, ∃ j ∈ t, R i j) :
    ∃ σ : Equiv.Perm α, ∀ i, R i (σ i) := by
  let nbr : α → Finset α := fun i => univ.filter (R i)
  have hall : ∀ s : Finset α, s.card ≤ (s.biUnion nbr).card := by
    intro s
    by_cases hsize : 2*s.card ≤ Fintype.card α
    · exact small s hsize
    by_contra! hdef
    let t := (s.biUnion nbr)ᶜ
    have htcard : t.card = Fintype.card α-(s.biUnion nbr).card := by
      rw [show t=(s.biUnion nbr)ᶜ by rfl,card_compl]
    have noEdge (i : α) (hi : i ∈ s) (j : α) (hj : j ∈ t) : ¬ R i j := by
      intro hij
      have hnot : j ∉ s.biUnion nbr := Finset.mem_compl.mp hj
      exact hnot (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,hij⟩⟩)
    by_cases ht : 2*t.card ≤ Fintype.card α
    · have hsub : t.biUnion nbr ⊆ sᶜ := by
        intro i hi
        obtain ⟨j,hj,hji⟩ := mem_biUnion.mp hi
        apply Finset.mem_compl.mpr
        intro his
        exact noEdge i his j hj (symm (mem_filter.mp hji).2)
      have hl : t.card ≤ (t.biUnion nbr).card := small t ht
      have hu := card_le_card hsub
      rw [card_compl] at hu
      have hsLe := card_le_univ s
      omega
    · obtain ⟨i,hi,j,hj,hij⟩ := cross s t (by omega) (by omega)
      exact noEdge i hi j hj hij
  obtain ⟨f,hinj,hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' nbr).mp hall
  exact ⟨Equiv.ofBijective f ⟨hinj,Finite.surjective_of_injective hinj⟩,
    fun i => (mem_filter.mp (hf i)).2⟩

/-- Up to half the vertices, every set has at least as many neighbors as elements. -/
def H1 : Prop :=
  ∀ n : ℕ, 9 ≤ n →
    let V := {i : Fin n // 3 < Nat.nth Nat.Prime i.val ∧ Nat.nth Nat.Prime i.val % 3 = 2}
    ∀ s : Finset V, 2*s.card ≤ Fintype.card V →
      s.card ≤ (s.biUnion fun i =>
        (Finset.univ : Finset V).filter fun j =>
          Nat.Prime (Nat.nth Nat.Prime i.val.val * Nat.nth Nat.Prime j.val.val - 2)).card

/-- Any two sets of more than half the vertices have a prime-product edge. -/
def H2 : Prop :=
  ∀ n : ℕ, 9 ≤ n →
    let V := {i : Fin n // 3 < Nat.nth Nat.Prime i.val ∧ Nat.nth Nat.Prime i.val % 3 = 2}
    ∀ s t : Finset V, Fintype.card V < 2*s.card → Fintype.card V < 2*t.card →
      ∃ i ∈ s, ∃ j ∈ t, Nat.Prime (Nat.nth Nat.Prime i.val.val * Nat.nth Nat.Prime j.val.val - 2)

theorem main : H1 → H2 → OMA.R_mo_315679_R1.H2 := by
  intro small cross n hn
  let V := {i : Fin n // 3 < Nat.nth Nat.Prime i.val ∧ Nat.nth Nat.Prime i.val % 3 = 2}
  let R : V → V → Prop := fun i j =>
    Nat.Prime (Nat.nth Nat.Prime i.val.val * Nat.nth Nat.Prime j.val.val - 2)
  have symm : ∀ ⦃i j⦄, R i j → R j i := by
    intro i j h
    simpa only [R,Nat.mul_comm] using h
  exact perm_of_expansion_and_crossing R symm (small n hn) (cross n hn)

end OMA.R_mo_315679_R1_H2_R1

