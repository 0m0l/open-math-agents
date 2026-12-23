import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H3_R1

/-! Reduction `OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H3_R1_H2_R1`:
Splits `R2.H3.R1.H3.R1.H2` (`D_b = 5`, `20 ≤ n`, `10 ≤ u`, `|D₀| + 10 ≤ u`) into:
- `H1`: Solvable all-`n` Theorem E regimes (`(|C₀| ≤ |B₀| + |B₁| ∧ |B_{≥3}| ≤ b - u) ∨ (B₀ = ∅ ∧ |C₀| ≤ |B₁| ∧ |B_{≥3}| ≤ b - u + 1)`).
- `H2`: Narrowed open leaf excluding all Theorem E (`C₀ = ∅` and `C₀ ≠ ∅`) and König-Delta regimes. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H3_R1_H2_R1

open Finset
open scoped Classical

/-- H1: Theorem E `B_{≥3}`-peeling (`C₀ ≠ ∅` with `|C₀| ≤ |B₀| + |B₁|`, plus `B₀ = ∅ ∧ |B_{≥3}| ≤ b - u + 1`) for `D_b = 5`. -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    20 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ b ∈ L,
      let U := Finset.univ \ b
      let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
      let Bhigh := b.filter (fun x => 3 ≤ (LU.filter (fun e => x ∈ e)).card)
      let B0 := b.filter (fun x => (LU.filter (fun e => x ∈ e)).card = 0)
      let B1 := b.filter (fun x => (LU.filter (fun e => x ∈ e)).card = 1)
      let C0 := U.filter (fun y => (LU.filter (fun e => y ∈ e ∧ (e ∩ b).Nonempty)).card = 0 ∧
        (LU.filter (fun e => y ∈ e)).card = U.card - 1)
      n ≤ 2 * b.card ∧ 10 ≤ U.card ∧
      (∀ x ∈ b, (LU.filter (fun e => x ∈ e)).card ≤ 5) ∧
      (∃ x ∈ b, (LU.filter (fun e => x ∈ e)).card = 5) ∧
      ((C0.card ≤ B0.card + B1.card ∧ Bhigh.card ≤ b.card - U.card) ∨
       (B0 = ∅ ∧ C0.card ≤ B1.card ∧ Bhigh.card ≤ b.card - U.card + 1))) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: Narrowed open leaf for `D_b = 5` excluding all Theorem E and König-Delta regimes. -/
def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    20 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    (¬ ∃ b ∈ L, n ≤ b.card + 6) →
    (∃ b ∈ L,
      let U := Finset.univ \ b
      let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
      let Bhigh := b.filter (fun x => 3 ≤ (LU.filter (fun e => x ∈ e)).card)
      let B0 := b.filter (fun x => (LU.filter (fun e => x ∈ e)).card = 0)
      let B1 := b.filter (fun x => (LU.filter (fun e => x ∈ e)).card = 1)
      let D0 := U.filter (fun y => (LU.filter (fun e => y ∈ e ∧ (e ∩ b).Nonempty)).card = 0)
      let C0 := U.filter (fun y => (LU.filter (fun e => y ∈ e ∧ (e ∩ b).Nonempty)).card = 0 ∧
        (LU.filter (fun e => y ∈ e)).card = U.card - 1)
      n ≤ 2 * b.card ∧ 10 ≤ U.card ∧ D0.card + 10 ≤ U.card ∧
      (∀ x ∈ b, (LU.filter (fun e => x ∈ e)).card ≤ 5) ∧
      (∃ x ∈ b, (LU.filter (fun e => x ∈ e)).card = 5) ∧
      b.card + 1 < (3 * U.card + 9) / 2 ∧
      (∀ a ∈ LU, (a ∩ U).card + 3 ≤ U.card) ∧ b.card + 1 ≤ LU.card ∧
      ¬ (C0.card ≤ B0.card + B1.card ∧ Bhigh.card ≤ b.card - U.card) ∧
      ¬ (B0 = ∅ ∧ C0.card ≤ B1.card ∧ Bhigh.card ≤ b.card - U.card + 1) ∧
      ¬ (C0 = ∅ ∧ B0 = ∅ ∧ B1 = ∅ ∧ Bhigh.card ≤ b.card - U.card + 2) ∧
      ¬ ((∀ y ∈ U, 5 ≤ (LU.filter (fun e => y ∈ e ∧ (e ∩ b).Nonempty)).card) ∧
         (∀ x ∈ b, (U.filter (fun y => ¬ ∃ a ∈ LU, x ∈ a ∧ y ∈ a)).card ≤ b.card - 5))) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H3_R1.H2 := by
  intro h1 h2 n L hn hsize hlin hcov hcore hnoNear _ ⟨b, hb, h2b, hu, hD0, hdeg, ⟨xD, hxDb, hxDeq⟩, hup, hcap, hLU, hnotA, hnotB⟩
  let U := Finset.univ \ b
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  let Bhigh := b.filter (fun x => 3 ≤ (LU.filter (fun e => x ∈ e)).card)
  let B0 := b.filter (fun x => (LU.filter (fun e => x ∈ e)).card = 0)
  let B1 := b.filter (fun x => (LU.filter (fun e => x ∈ e)).card = 1)
  let C0 := U.filter (fun y => (LU.filter (fun e => y ∈ e ∧ (e ∩ b).Nonempty)).card = 0 ∧
    (LU.filter (fun e => y ∈ e)).card = U.card - 1)
  by_cases hE1 : C0.card ≤ B0.card + B1.card ∧ Bhigh.card ≤ b.card - U.card
  · exact h1 n L hn hsize hlin hcov ⟨b, hb, h2b, hu, hdeg, ⟨xD, hxDb, hxDeq⟩, Or.inl hE1⟩
  · by_cases hE2 : B0 = ∅ ∧ C0.card ≤ B1.card ∧ Bhigh.card ≤ b.card - U.card + 1
    · exact h1 n L hn hsize hlin hcov ⟨b, hb, h2b, hu, hdeg, ⟨xD, hxDb, hxDeq⟩, Or.inr hE2⟩
    · have hnotE3 : ¬ (C0 = ∅ ∧ B0 = ∅ ∧ B1 = ∅ ∧ Bhigh.card ≤ b.card - U.card + 2) :=
        fun ⟨hC0, hB0, hB1, hBh⟩ => hnotA ⟨hC0, Or.inr ⟨hB0, hB1, hBh⟩⟩
      exact h2 n L hn hsize hlin hcov hcore hnoNear
        ⟨b, hb, h2b, hu, hD0, hdeg, ⟨xD, hxDb, hxDeq⟩, hup, hcap, hLU, hE1, hE2, hnotE3, hnotB⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H3_R1_H2_R1
