import OMAReductions.R_mo_408200_R1

namespace OMA.R_mo_408200_R1_H4_R1

open OMA.S_mo_408200

/-- Configurations of size `0 < n ≤ 6`: either directly 5-colorable (`n ≤ 5`) or vacuously impossible by minimum degree 5 and `K_5`-freeness (`n = 6`). -/
def H1 : Prop :=
  ∀ (n : ℕ) (R : Fin n → Rectangle), 0 < n → n ≤ 6 →
    (∀ i k, IsAlgebraic ℚ ((R i).origin k) ∧
      IsAlgebraic ℚ ((R i).firstSide k) ∧ IsAlgebraic ℚ ((R i).secondSide k)) →
    (∀ i j, i ≠ j → Disjoint (interior (R i).points) (interior (R j).points)) →
    (∀ f : Fin 5 ↪ Fin n, ∃ i j, i ≠ j ∧ ¬ Touch (R (f i)) (R (f j))) →
    (∀ i, ∃ neighbors : Fin 5 ↪ Fin n, ∀ k, neighbors k ≠ i ∧ Touch (R i) (R (neighbors k))) →
    ∃ color : Fin n → Fin 5, ∀ i j, i ≠ j → Touch (R i) (R j) → color i ≠ color j

/-- Remaining configurations of size `7 ≤ n`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (R : Fin n → Rectangle), 7 ≤ n →
    (∀ i k, IsAlgebraic ℚ ((R i).origin k) ∧
      IsAlgebraic ℚ ((R i).firstSide k) ∧ IsAlgebraic ℚ ((R i).secondSide k)) →
    (∀ i j, i ≠ j → Disjoint (interior (R i).points) (interior (R j).points)) →
    (∀ f : Fin 5 ↪ Fin n, ∃ i j, i ≠ j ∧ ¬ Touch (R (f i)) (R (f j))) →
    (∀ i, ∃ neighbors : Fin 5 ↪ Fin n, ∀ k, neighbors k ≠ i ∧ Touch (R i) (R (neighbors k))) →
    ∃ color : Fin n → Fin 5, ∀ i j, i ≠ j → Touch (R i) (R j) → color i ≠ color j

theorem main : H1 → H2 → OMA.R_mo_408200_R1.H4 := by
  intro h1 h2 n R hn halg hdisj hk5 hdeg
  by_cases hle : n ≤ 6
  · exact h1 n R hn hle halg hdisj hk5 hdeg
  · exact h2 n R (by omega) halg hdisj hk5 hdeg

end OMA.R_mo_408200_R1_H4_R1
