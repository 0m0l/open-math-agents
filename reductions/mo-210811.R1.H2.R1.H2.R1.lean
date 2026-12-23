-- Credit: @Qwert-ly, for the preceding endblock reduction.
import OMAReductions.R_mo_210811_R1_H2_R1
namespace OMA.R_mo_210811_R1_H2_R1_H2_R1
def H1 : Prop :=
  ∀ (m : ℕ), 7 ≤ m →
    ∀ (B : SimpleGraph (Fin m)) [DecidableRel B.Adj] (r : Fin m),
      B.Connected →
      (∀ x : Fin m, OMA.S_mo_210811.comps B {x} = 1) →
      (∀ X : Finset (Fin m), X.Nonempty →
        OMA.S_mo_210811.comps B X ≤ X.card + (X.erase r).card) →
      (∃ x : Fin m, x ≠ r ∧ 4 ≤ B.degree x) →
      (∃ A : Finset (Fin m), r ∉ A ∧ 2 ≤ A.card ∧
        ∀ x ∈ A, ∃ L : Finset (Fin m), 3 ≤ L.card ∧
          (∀ y ∈ L, B.Adj x y) ∧
          (∀ y ∈ L, ∀ z ∈ L, y ≠ z → ¬ B.Adj y z)) →
      (∀ u v : Fin m, B.Adj u v →
        ∃ X : Finset (Fin m), (X = {r} ∨ 2 ≤ X.card) ∧
          u ∉ X ∧ v ∉ X ∧
          OMA.S_mo_210811.comps B X = X.card + (X.erase r).card ∧
          OMA.S_mo_210811.comps (B.deleteEdges {s(u, v)}) X =
            X.card + (X.erase r).card + 1) →
      ((∀ v : Fin m, B.degree v ≤ 4) ∧ B.degree r ≤ 3) → False

def H2 : Prop :=
  ∀ (m : ℕ), 7 ≤ m →
    ∀ (B : SimpleGraph (Fin m)) [DecidableRel B.Adj] (r : Fin m),
      B.Connected →
      (∀ x : Fin m, OMA.S_mo_210811.comps B {x} = 1) →
      (∀ X : Finset (Fin m), X.Nonempty →
        OMA.S_mo_210811.comps B X ≤ X.card + (X.erase r).card) →
      (∃ x : Fin m, x ≠ r ∧ 4 ≤ B.degree x) →
      (∃ A : Finset (Fin m), r ∉ A ∧ 2 ≤ A.card ∧
        ∀ x ∈ A, ∃ L : Finset (Fin m), 3 ≤ L.card ∧
          (∀ y ∈ L, B.Adj x y) ∧
          (∀ y ∈ L, ∀ z ∈ L, y ≠ z → ¬ B.Adj y z)) →
      (∀ u v : Fin m, B.Adj u v →
        ∃ X : Finset (Fin m), (X = {r} ∨ 2 ≤ X.card) ∧
          u ∉ X ∧ v ∉ X ∧
          OMA.S_mo_210811.comps B X = X.card + (X.erase r).card ∧
          OMA.S_mo_210811.comps (B.deleteEdges {s(u, v)}) X =
            X.card + (X.erase r).card + 1) →
      ((∃ v : Fin m, 5 ≤ B.degree v) ∨ 4 ≤ B.degree r) → False

theorem main : H1 → H2 → OMA.R_mo_210811_R1_H2_R1.H2 := by
  intro h1 h2 m hm B inst r hG hconn hbound hdegree hA hwit
  by_cases h : (∀ v : Fin m, B.degree v ≤ 4) ∧ B.degree r ≤ 3
  · exact h1 m hm B r hG hconn hbound hdegree hA hwit h
  · by_cases hh : ∀ v : Fin m, B.degree v ≤ 4
    · exact h2 m hm B r hG hconn hbound hdegree hA hwit (.inr (by
        have hroot : ¬ B.degree r ≤ 3 := fun h' => h ⟨hh,h'⟩
        omega))
    · push_neg at hh
      obtain ⟨v,hv⟩ := hh
      exact h2 m hm B r hG hconn hbound hdegree hA hwit (.inl ⟨v,by omega⟩)
end OMA.R_mo_210811_R1_H2_R1_H2_R1

