import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1

/-! Reduction `OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H3_R1`:
Splits `R2.H3.R1.H3` (`D_b = 5`, `20 ≤ n`, `10 ≤ u`) into:
- `H1`: Solvable all-`n` structural regime (`B_{≥3}`-peeling on `C₀ = ∅` OR König-Delta `∀ y ∈ U, 5 ≤ hitB(y)` + `∀ x ∈ b, row_G(x) ≤ |b| - 5`)
- `H2`: Narrowed open leaf with explicit `|D₀| + 10 ≤ u` and negation of `H1` regimes. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H3_R1

open Finset
open scoped Classical

private lemma card_D0_add_two_mul_deg_le_U {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    {x : Fin n} (hxB : x ∈ B) :
    let U := Finset.univ \ B
    let LU := (L.erase B).filter (fun e => 2 ≤ (e ∩ U).card)
    let D0 := U.filter (fun y => (LU.filter (fun e => y ∈ e ∧ (e ∩ B).Nonempty)).card = 0)
    D0.card + 2 * (LU.filter (fun e => x ∈ e)).card ≤ U.card := by
  intro U LU D0
  let Tx := LU.filter (fun e => x ∈ e)
  have hdisj : (Tx : Set (Finset (Fin n))).PairwiseDisjoint (fun a => a ∩ U) := by
    intro a₁ ha₁ a₂ ha₂ hne
    refine Finset.disjoint_left.mpr fun w hw1 hw2 => ?_
    have ha1L := Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁).1).1
    have ha2L := Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂).1).1
    have hx1 := (Finset.mem_filter.mp ha₁).2
    have hx2 := (Finset.mem_filter.mp ha₂).2
    have hwU : w ∈ U := (Finset.mem_inter.mp hw1).2
    have hwx : w ≠ x := fun h => (Finset.mem_sdiff.mp hwU).2 (h ▸ hxB)
    have hsub : ({x, w} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hx1, hx2⟩
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw1).1, (Finset.mem_inter.mp hw2).1⟩
    have h2 : 2 ≤ (a₁ ∩ a₂).card := by
      calc 2 = ({x, w} : Finset (Fin n)).card := (Finset.card_pair hwx.symm).symm
        _ ≤ (a₁ ∩ a₂).card := Finset.card_le_card hsub
    have h1 := hlin a₁ ha1L a₂ ha2L hne
    omega
  have hbi_sub : Tx.biUnion (fun a => a ∩ U) ⊆ U := fun w hw => by
    obtain ⟨a, _, hwa⟩ := Finset.mem_biUnion.mp hw
    exact (Finset.mem_inter.mp hwa).2
  have hD0_disj : Disjoint D0 (Tx.biUnion (fun a => a ∩ U)) :=
    Finset.disjoint_left.mpr fun w hwD hwU => by
      obtain ⟨a, haTx, hwa⟩ := Finset.mem_biUnion.mp hwU
      have haLU := (Finset.mem_filter.mp haTx).1
      have hxa := (Finset.mem_filter.mp haTx).2
      have hwa' := (Finset.mem_inter.mp hwa).1
      have hpos : 0 < (LU.filter (fun e => w ∈ e ∧ (e ∩ B).Nonempty)).card :=
        Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haLU, hwa', ⟨x, Finset.mem_inter.mpr ⟨hxa, hxB⟩⟩⟩⟩
      have h0 := (Finset.mem_filter.mp hwD).2
      omega
  have hbi_ge : 2 * Tx.card ≤ (Tx.biUnion (fun a => a ∩ U)).card := by
    calc 2 * Tx.card = Tx.sum (fun _ => 2) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ Tx.sum (fun a => (a ∩ U).card) :=
          Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
      _ = (Tx.biUnion (fun a => a ∩ U)).card := (Finset.card_biUnion hdisj).symm
  have hunion : D0 ∪ Tx.biUnion (fun a => a ∩ U) ⊆ U :=
    Finset.union_subset (Finset.filter_subset _ _) hbi_sub
  have hcard := (Finset.card_union_of_disjoint hD0_disj).symm.trans_le (Finset.card_le_card hunion)
  change D0.card + 2 * Tx.card ≤ U.card
  omega

/-- H1: Solvable `B_{≥3}`-peeling (`C₀ = ∅`) and König-Delta (`∀ y ∈ U, 5 ≤ hitB(y)`) regimes for `D_b = 5`. -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    20 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    (¬ ∃ b ∈ L, n ≤ b.card + 6) →
    (∀ b ∈ L, n ≤ 2 * b.card →
      ∃ x ∈ b, 5 ≤ (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card) →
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
      b.card + 1 < (3 * U.card + 9) / 2 ∧
      (∀ a ∈ LU, (a ∩ U).card + 3 ≤ U.card) ∧
      b.card + 1 ≤ LU.card ∧
      ((C0 = ∅ ∧ (Bhigh.card ≤ b.card - U.card ∨ (B0 = ∅ ∧ B1 = ∅ ∧ Bhigh.card ≤ b.card - U.card + 2))) ∨
       ((∀ y ∈ U, 5 ≤ (LU.filter (fun e => y ∈ e ∧ (e ∩ b).Nonempty)).card) ∧
        (∀ x ∈ b, (U.filter (fun y => ¬ ∃ a ∈ LU, x ∈ a ∧ y ∈ a)).card ≤ b.card - 5)))) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: Narrowed open leaf for `D_b = 5` (`|D₀| + 10 ≤ u`, excluding `H1` regimes). -/
def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    20 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    (¬ ∃ b ∈ L, n ≤ b.card + 6) →
    (∀ b ∈ L, n ≤ 2 * b.card →
      ∃ x ∈ b, 5 ≤ (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card) →
    (∃ b ∈ L,
      let U := Finset.univ \ b
      let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
      let Bhigh := b.filter (fun x => 3 ≤ (LU.filter (fun e => x ∈ e)).card)
      let B0 := b.filter (fun x => (LU.filter (fun e => x ∈ e)).card = 0)
      let B1 := b.filter (fun x => (LU.filter (fun e => x ∈ e)).card = 1)
      let D0 := U.filter (fun y => (LU.filter (fun e => y ∈ e ∧ (e ∩ b).Nonempty)).card = 0)
      let C0 := U.filter (fun y => (LU.filter (fun e => y ∈ e ∧ (e ∩ b).Nonempty)).card = 0 ∧
        (LU.filter (fun e => y ∈ e)).card = U.card - 1)
      n ≤ 2 * b.card ∧ 10 ≤ U.card ∧
      D0.card + 10 ≤ U.card ∧
      (∀ x ∈ b, (LU.filter (fun e => x ∈ e)).card ≤ 5) ∧
      (∃ x ∈ b, (LU.filter (fun e => x ∈ e)).card = 5) ∧
      b.card + 1 < (3 * U.card + 9) / 2 ∧
      (∀ a ∈ LU, (a ∩ U).card + 3 ≤ U.card) ∧
      b.card + 1 ≤ LU.card ∧
      ¬ (C0 = ∅ ∧ (Bhigh.card ≤ b.card - U.card ∨ (B0 = ∅ ∧ B1 = ∅ ∧ Bhigh.card ≤ b.card - U.card + 2))) ∧
      ¬ ((∀ y ∈ U, 5 ≤ (LU.filter (fun e => y ∈ e ∧ (e ∩ b).Nonempty)).card) ∧
         (∀ x ∈ b, (U.filter (fun y => ¬ ∃ a ∈ LU, x ∈ a ∧ y ∈ a)).card ≤ b.card - 5))) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1.H3 := by
  intro h1 h2 n L hn hsize hlin hcov hcore hnoNear hall ⟨b, hb, h2b, hu, hdeg, ⟨xD, hxDb, hxDeq⟩, hup, hcap, hLU⟩
  let U := Finset.univ \ b
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  let Bhigh := b.filter (fun x => 3 ≤ (LU.filter (fun e => x ∈ e)).card)
  let B0 := b.filter (fun x => (LU.filter (fun e => x ∈ e)).card = 0)
  let B1 := b.filter (fun x => (LU.filter (fun e => x ∈ e)).card = 1)
  let C0 := U.filter (fun y => (LU.filter (fun e => y ∈ e ∧ (e ∩ b).Nonempty)).card = 0 ∧
    (LU.filter (fun e => y ∈ e)).card = U.card - 1)
  by_cases hA : C0 = ∅ ∧ (Bhigh.card ≤ b.card - U.card ∨ (B0 = ∅ ∧ B1 = ∅ ∧ Bhigh.card ≤ b.card - U.card + 2))
  · exact h1 n L hn hsize hlin hcov hcore hnoNear hall
      ⟨b, hb, h2b, hu, hdeg, ⟨xD, hxDb, hxDeq⟩, hup, hcap, hLU, Or.inl hA⟩
  · by_cases hB : (∀ y ∈ U, 5 ≤ (LU.filter (fun e => y ∈ e ∧ (e ∩ b).Nonempty)).card) ∧
        (∀ x ∈ b, (U.filter (fun y => ¬ ∃ a ∈ LU, x ∈ a ∧ y ∈ a)).card ≤ b.card - 5)
    · exact h1 n L hn hsize hlin hcov hcore hnoNear hall
        ⟨b, hb, h2b, hu, hdeg, ⟨xD, hxDb, hxDeq⟩, hup, hcap, hLU, Or.inr hB⟩
    · have hD0_le := card_D0_add_two_mul_deg_le_U hlin hxDb
      have hD0_bound : (U.filter (fun y => (LU.filter (fun e => y ∈ e ∧ (e ∩ b).Nonempty)).card = 0)).card + 10 ≤ U.card := by
        dsimp only at hD0_le
        change (U.filter (fun y => (LU.filter (fun e => y ∈ e ∧ (e ∩ b).Nonempty)).card = 0)).card +
          2 * (LU.filter (fun e => xD ∈ e)).card ≤ U.card at hD0_le
        change (LU.filter (fun e => xD ∈ e)).card = 5 at hxDeq
        omega
      exact h2 n L hn hsize hlin hcov hcore hnoNear hall
        ⟨b, hb, h2b, hu, hD0_bound, hdeg, ⟨xD, hxDb, hxDeq⟩, hup, hcap, hLU, hA, hB⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H3_R1
