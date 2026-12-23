import OMAReductions.R_mo_210811_R1_H2_R1
namespace OMA.R_mo_210811_R1_H2_R1_H1_R1
def H1 : Prop :=
  ∀ (m : ℕ), 7 ≤ m →
    ∀ (B : SimpleGraph (Fin m)) [DecidableRel B.Adj],
      B.Connected →
      (∀ x : Fin m, OMA.S_mo_210811.comps B {x} = 1) →
      (∀ X : Finset (Fin m), X.Nonempty →
        OMA.S_mo_210811.comps B X ≤ 2 * X.card) →
      (∃ x : Fin m, 4 ≤ B.degree x) →
      (∃ A : Finset (Fin m), 2 ≤ A.card ∧
        ∀ x ∈ A, ∃ L : Finset (Fin m), 3 ≤ L.card ∧
          (∀ y ∈ L, B.Adj x y) ∧
          (∀ y ∈ L, ∀ z ∈ L, y ≠ z → ¬ B.Adj y z)) →
      (∀ u v : Fin m, B.Adj u v →
        ∃ X : Finset (Fin m), 2 ≤ X.card ∧ u ∉ X ∧ v ∉ X ∧
          OMA.S_mo_210811.comps B X = 2 * X.card ∧
          OMA.S_mo_210811.comps (B.deleteEdges {s(u, v)}) X =
            2 * X.card + 1) →
      (∀ v : Fin m, B.degree v ≤ 4) → False

def H2 : Prop :=
  ∀ (m : ℕ), 7 ≤ m →
    ∀ (B : SimpleGraph (Fin m)) [DecidableRel B.Adj],
      B.Connected →
      (∀ x : Fin m, OMA.S_mo_210811.comps B {x} = 1) →
      (∀ X : Finset (Fin m), X.Nonempty →
        OMA.S_mo_210811.comps B X ≤ 2 * X.card) →
      (∃ x : Fin m, 4 ≤ B.degree x) →
      (∃ A : Finset (Fin m), 2 ≤ A.card ∧
        ∀ x ∈ A, ∃ L : Finset (Fin m), 3 ≤ L.card ∧
          (∀ y ∈ L, B.Adj x y) ∧
          (∀ y ∈ L, ∀ z ∈ L, y ≠ z → ¬ B.Adj y z)) →
      (∀ u v : Fin m, B.Adj u v →
        ∃ X : Finset (Fin m), 2 ≤ X.card ∧ u ∉ X ∧ v ∉ X ∧
          OMA.S_mo_210811.comps B X = 2 * X.card ∧
          OMA.S_mo_210811.comps (B.deleteEdges {s(u, v)}) X =
            2 * X.card + 1) →
      (∃ v : Fin m, 5 ≤ B.degree v) → False

theorem main : H1 → H2 → OMA.R_mo_210811_R1_H2_R1.H1 := by
  intro h1 h2 m hm B inst hG hconn hbound hdegree hA hwit
  by_cases h : ∀ v, B.degree v ≤ 4
  · exact h1 m hm B hG hconn hbound hdegree hA hwit h
  · push_neg at h
    obtain ⟨v,hv⟩ := h
    exact h2 m hm B hG hconn hbound hdegree hA hwit ⟨v,by omega⟩
end OMA.R_mo_210811_R1_H2_R1_H1_R1

