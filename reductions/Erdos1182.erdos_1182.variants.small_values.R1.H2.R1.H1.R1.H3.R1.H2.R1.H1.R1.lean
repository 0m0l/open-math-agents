import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1

/-!
# Splitting regime 1 of the order-ten split by the size of the S-neighbourhoods

The parent step fixes a triangle-free graph `C` on `Fin 19` with `deg ≤ 8`, a
degree-8 vertex `v` whose neighbourhood is `{0..7}` (hence independent), `{8..11}`
independent, and no independent 9-set; it asks for ten vertices whose induced
graph is a subgraph of the fixed 12-edge pattern `H` on positions `0..9`.

Write `S = {0..7}` and `R = {8..18} \ {v}`.  Since `S` is independent and no
independent 9-set exists, every `r ∈ R` has a neighbour in `S`.  The pattern `H`
has only two degree-one positions (`6`, `7`) and the pair `(8,9)` isolated from
`0..7`, so the construction splits by how many elements of `S` two vertices of `R`
may share.

Either some two distinct vertices of `R` cover at most two elements of `S`, or
every two distinct vertices of `R` cover at least three.  These are the two
complementary regimes below, and `main` splits on them.
-/

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1

open SimpleGraph Finset
open scoped Classical

/-- `H1`: some two distinct vertices of `R` cover at most two elements of `S`. -/
def H1 : Prop :=
  ∀ (C : SimpleGraph (Fin 19)),
    C.CliqueFree 3 →
    (∀ x, C.degree x ≤ 8) →
    (∃ v : Fin 19, C.degree v = 8 ∧ (∀ i : Fin 19, i.val < 8 → C.Adj v i) ∧
      ∃ x : Fin 19, 8 ≤ x.val ∧ x ≠ v ∧
      ∃ y : Fin 19, 8 ≤ y.val ∧ y ≠ v ∧ x ≠ y ∧
        (((C.neighborFinset x) ∩ Finset.Icc 0 7) ∪
          ((C.neighborFinset y) ∩ Finset.Icc 0 7)).card ≤ 2) →
    (∀ I : Finset (Fin 19), I.card = 9 → ¬ C.IsIndepSet (I : Set (Fin 19))) →
    (∀ i j : Fin 19, i.val < 8 → j.val < 8 → ¬ C.Adj i j) →
    (∀ i j : Fin 19, 8 ≤ i.val → i.val < 12 → 8 ≤ j.val → j.val < 12 → ¬ C.Adj i j) →
    ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- `H2`: the complementary regime: every two distinct vertices of `R` cover at least
three elements of `S`. -/
def H2 : Prop :=
  ∀ (C : SimpleGraph (Fin 19)),
    C.CliqueFree 3 →
    (∀ x, C.degree x ≤ 8) →
    (∃ v : Fin 19, C.degree v = 8 ∧ (∀ i : Fin 19, i.val < 8 → C.Adj v i) ∧
      ∀ x : Fin 19, 8 ≤ x.val → x ≠ v →
      ∀ y : Fin 19, 8 ≤ y.val → y ≠ v → x ≠ y →
        3 ≤ (((C.neighborFinset x) ∩ Finset.Icc 0 7) ∪
          ((C.neighborFinset y) ∩ Finset.Icc 0 7)).card) →
    (∀ I : Finset (Fin 19), I.card = 9 → ¬ C.IsIndepSet (I : Set (Fin 19))) →
    (∀ i j : Fin 19, i.val < 8 → j.val < 8 → ¬ C.Adj i j) →
    (∀ i j : Fin 19, 8 ≤ i.val → i.val < 12 → 8 ≤ j.val → j.val < 12 → ¬ C.Adj i j) →
    ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- The two regimes are complementary, so `main` is a case split on the hub vertex `v`. -/
theorem main : H1 → H2 →
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 C ht hmax hdeg hno9 hS hB
  obtain ⟨v, hvdeg, hvadj⟩ := hdeg
  by_cases hex : ∃ x : Fin 19, 8 ≤ x.val ∧ x ≠ v ∧
      ∃ y : Fin 19, 8 ≤ y.val ∧ y ≠ v ∧ x ≠ y ∧
        (((C.neighborFinset x) ∩ Finset.Icc 0 7) ∪
          ((C.neighborFinset y) ∩ Finset.Icc 0 7)).card ≤ 2
  · exact h1 C ht hmax ⟨v, hvdeg, hvadj, hex⟩ hno9 hS hB
  · push Not at hex
    exact h2 C ht hmax ⟨v, hvdeg, hvadj, hex⟩ hno9 hS hB

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
