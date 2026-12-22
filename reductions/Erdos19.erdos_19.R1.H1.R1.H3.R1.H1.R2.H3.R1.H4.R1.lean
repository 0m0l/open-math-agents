import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1

/-! Reduction `OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1`:
Uniformly closes the exact Chang-Lawler upper band `q_CL(u, D_b) ≤ |b| + 1` for ALL `6 ≤ D_b`
at once via `E19ChangLawler.color_LU_chang_lawler` + `E19LargeBlockR2.color_of_k_le_b_add_one`,
and splits the remaining narrow band (`|b| + 1 < q_CL(u, D_b)`) into:
- `H1`: `q_CL(u, D_b) ≤ n - 1` with Theorem E (`B_{≥3}`-peeling for `|C₀| ≤ |B₀| + |B₁|`) or König-Delta.
- `H2`: Narrowed open leaf with explicit `6 ≤ D_b`, `|D₀| + 2 * D_b ≤ u`, `|b| + 1 < q_CL(u, D_b)`, and negation of `H1`. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1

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
    have h2 : 2 ≤ (a₁ ∩ a₂).card := (Finset.card_pair hwx.symm).symm.trans_le (Finset.card_le_card hsub)
    have h1 := hlin a₁ ha1L a₂ ha2L hne; omega
  have hbi_sub : Tx.biUnion (fun a => a ∩ U) ⊆ U := fun w hw => by
    obtain ⟨a, _, hwa⟩ := Finset.mem_biUnion.mp hw; exact (Finset.mem_inter.mp hwa).2
  have hD0_disj : Disjoint D0 (Tx.biUnion (fun a => a ∩ U)) :=
    Finset.disjoint_left.mpr fun w hwD hwU => by
      obtain ⟨a, haTx, hwa⟩ := Finset.mem_biUnion.mp hwU
      have hpos : 0 < (LU.filter (fun e => w ∈ e ∧ (e ∩ B).Nonempty)).card :=
        Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp haTx).1,
          (Finset.mem_inter.mp hwa).1, ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp haTx).2, hxB⟩⟩⟩⟩
      have h0 := (Finset.mem_filter.mp hwD).2; omega
  have hbi_ge : 2 * Tx.card ≤ (Tx.biUnion (fun a => a ∩ U)).card := by
    calc 2 * Tx.card = Tx.sum (fun _ => 2) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ Tx.sum (fun a => (a ∩ U).card) := Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
      _ = (Tx.biUnion (fun a => a ∩ U)).card := (Finset.card_biUnion hdisj).symm
  have hunion : D0 ∪ Tx.biUnion (fun a => a ∩ U) ⊆ U := Finset.union_subset (Finset.filter_subset _ _) hbi_sub
  have hcard := (Finset.card_union_of_disjoint hD0_disj).symm.trans_le (Finset.card_le_card hunion)
  change D0.card + 2 * Tx.card ≤ U.card; omega

/-- H1: Uniform `6 ≤ D_b` solvable regime (`q_CL(u, D_b) ≤ n - 1` with Theorem E or König-Delta). -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    24 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ b ∈ L, ∃ Db : ℕ,
      let U := Finset.univ \ b
      let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
      let Bhigh := b.filter (fun x => 3 ≤ (LU.filter (fun e => x ∈ e)).card)
      let B0 := b.filter (fun x => (LU.filter (fun e => x ∈ e)).card = 0)
      let B1 := b.filter (fun x => (LU.filter (fun e => x ∈ e)).card = 1)
      let C0 := U.filter (fun y => (LU.filter (fun e => y ∈ e ∧ (e ∩ b).Nonempty)).card = 0 ∧
        (LU.filter (fun e => y ∈ e)).card = U.card - 1)
      let qCL := (3 * U.card - 5 + 3 * min (Db - 1) ((U.card - 2) / 2)) / 2 + 1
      n ≤ 2 * b.card ∧ 12 ≤ U.card ∧ 6 ≤ Db ∧ qCL ≤ n - 1 ∧
      (∀ x ∈ b, (LU.filter (fun e => x ∈ e)).card ≤ Db) ∧
      (∃ x ∈ b, (LU.filter (fun e => x ∈ e)).card = Db) ∧
      (((C0.card ≤ B0.card + B1.card ∧ Bhigh.card ≤ b.card - U.card) ∨
        (B0 = ∅ ∧ C0.card ≤ B1.card ∧ Bhigh.card ≤ b.card - U.card + 1) ∨
        (C0 = ∅ ∧ B0 = ∅ ∧ B1 = ∅ ∧ Bhigh.card ≤ b.card - U.card + 2)) ∨
       ((∀ y ∈ U, Db ≤ (LU.filter (fun e => y ∈ e ∧ (e ∩ b).Nonempty)).card) ∧
        (∀ x ∈ b, (U.filter (fun y => ¬ ∃ a ∈ LU, x ∈ a ∧ y ∈ a)).card ≤ b.card - Db)))) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: Narrowed `6 ≤ D_b` open leaf (`|D₀| + 2 * D_b ≤ u`, `|b| + 1 < q_CL(u, D_b)`, excluding `H1`). -/
def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    24 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    (¬ ∃ b ∈ L, n ≤ b.card + 6) →
    (∃ b ∈ L, ∃ Db : ℕ,
      let U := Finset.univ \ b
      let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
      let Bhigh := b.filter (fun x => 3 ≤ (LU.filter (fun e => x ∈ e)).card)
      let B0 := b.filter (fun x => (LU.filter (fun e => x ∈ e)).card = 0)
      let B1 := b.filter (fun x => (LU.filter (fun e => x ∈ e)).card = 1)
      let D0 := U.filter (fun y => (LU.filter (fun e => y ∈ e ∧ (e ∩ b).Nonempty)).card = 0)
      let C0 := U.filter (fun y => (LU.filter (fun e => y ∈ e ∧ (e ∩ b).Nonempty)).card = 0 ∧
        (LU.filter (fun e => y ∈ e)).card = U.card - 1)
      let qCL := (3 * U.card - 5 + 3 * min (Db - 1) ((U.card - 2) / 2)) / 2 + 1
      n ≤ 2 * b.card ∧ 12 ≤ U.card ∧ 6 ≤ Db ∧ D0.card + 2 * Db ≤ U.card ∧
      (∀ x ∈ b, (LU.filter (fun e => x ∈ e)).card ≤ Db) ∧
      (∃ x ∈ b, (LU.filter (fun e => x ∈ e)).card = Db) ∧
      b.card + 1 < qCL ∧ (∀ a ∈ LU, (a ∩ U).card + 3 ≤ U.card) ∧ b.card + 1 ≤ LU.card ∧
      ¬ (qCL ≤ n - 1 ∧
        (((C0.card ≤ B0.card + B1.card ∧ Bhigh.card ≤ b.card - U.card) ∨
          (B0 = ∅ ∧ C0.card ≤ B1.card ∧ Bhigh.card ≤ b.card - U.card + 1) ∨
          (C0 = ∅ ∧ B0 = ∅ ∧ B1 = ∅ ∧ Bhigh.card ≤ b.card - U.card + 2)) ∨
         ((∀ y ∈ U, Db ≤ (LU.filter (fun e => y ∈ e ∧ (e ∩ b).Nonempty)).card) ∧
          (∀ x ∈ b, (U.filter (fun y => ¬ ∃ a ∈ LU, x ∈ a ∧ y ∈ a)).card ≤ b.card - Db))))) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1.H4 := by
  intro h1 h2 n L hn24 hsize hlin hcov hcore hnoNear ⟨b, hb, h2b⟩ hall6
  obtain ⟨hu12, ⟨x₆, hx₆b, hx₆ge⟩, _, hcap, hLU⟩ := hall6 b hb h2b
  let U := Finset.univ \ b
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  have hbu : b.card + U.card = n := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
    rw [Finset.card_univ, Fintype.card_fin] at this; dsimp only [U]; omega
  have hbne : b.Nonempty := ⟨x₆, hx₆b⟩
  let degs := b.image (fun x => (LU.filter (fun e => x ∈ e)).card)
  have hdegs_ne : degs.Nonempty := hbne.image _
  let Db := degs.max' hdegs_ne
  have hdeg_le : ∀ x ∈ b, (LU.filter (fun e => x ∈ e)).card ≤ Db := fun x hxb =>
    Finset.le_max' degs _ (Finset.mem_image.mpr ⟨x, hxb, rfl⟩)
  have hDb_mem : Db ∈ degs := Finset.max'_mem degs hdegs_ne
  obtain ⟨xD, hxDb, hxDeq⟩ := Finset.mem_image.mp hDb_mem
  have hDb6 : 6 ≤ Db := by
    have := hdeg_le x₆ hx₆b
    change 6 ≤ (LU.filter (fun e => x₆ ∈ e)).card at hx₆ge; omega
  let qCL := (3 * U.card - 5 + 3 * min (Db - 1) ((U.card - 2) / 2)) / 2 + 1
  have hq_big : 3 * ((U.card - 3) / 2) + min (Db - 1) ((U.card - 3) / 3) + 1 ≤ qCL := by
    dsimp only [qCL]; omega
  have hq_two : 3 * U.card - 5 + 3 * min (Db - 1) ((U.card - 2) / 2) < 2 * qCL := by
    dsimp only [qCL]; omega
  have hdeg_succ : ∀ x ∈ b, (LU.filter (fun e => x ∈ e)).card ≤ (Db - 1) + 1 := fun x hxb => by
    have := hdeg_le x hxb; omega
  by_cases hbig_q : qCL ≤ b.card + 1
  · obtain ⟨cU, hcU⟩ := E19ChangLawler.color_LU_chang_lawler (db := Db - 1) (q := qCL) L b hb hlin hdeg_succ
      (by change 12 ≤ U.card at hu12; change 2 ≤ U.card; omega) hq_big hq_two
    have hu12U : 12 ≤ U.card := hu12
    have hb_ge_u2 : U.card + 2 ≤ b.card := by
      dsimp only [qCL] at hbig_q; omega
    exact E19LargeBlockR2.color_of_k_le_b_add_one L b hb hsize hlin hcov ⟨cU, hcU⟩ hbig_q
      (by change 3 ≤ U.card; omega) (by change U.card ≤ b.card; omega)
      (E19LargeBlockR2.quad_of_u7_b_ge_u_add2 (by change 7 ≤ U.card; omega) hb_ge_u2)
  · let Bhigh := b.filter (fun x => 3 ≤ (LU.filter (fun e => x ∈ e)).card)
    let B0 := b.filter (fun x => (LU.filter (fun e => x ∈ e)).card = 0)
    let B1 := b.filter (fun x => (LU.filter (fun e => x ∈ e)).card = 1)
    let C0 := U.filter (fun y => (LU.filter (fun e => y ∈ e ∧ (e ∩ b).Nonempty)).card = 0 ∧
      (LU.filter (fun e => y ∈ e)).card = U.card - 1)
    by_cases hsolv : qCL ≤ n - 1 ∧
        (((C0.card ≤ B0.card + B1.card ∧ Bhigh.card ≤ b.card - U.card) ∨
          (B0 = ∅ ∧ C0.card ≤ B1.card ∧ Bhigh.card ≤ b.card - U.card + 1) ∨
          (C0 = ∅ ∧ B0 = ∅ ∧ B1 = ∅ ∧ Bhigh.card ≤ b.card - U.card + 2)) ∨
         ((∀ y ∈ U, Db ≤ (LU.filter (fun e => y ∈ e ∧ (e ∩ b).Nonempty)).card) ∧
          (∀ x ∈ b, (U.filter (fun y => ¬ ∃ a ∈ LU, x ∈ a ∧ y ∈ a)).card ≤ b.card - Db)))
    · exact h1 n L hn24 hsize hlin hcov ⟨b, hb, Db, h2b, hu12, hDb6, hsolv.1, hdeg_le, ⟨xD, hxDb, hxDeq⟩, hsolv.2⟩
    · have hD0_le := card_D0_add_two_mul_deg_le_U hlin hxDb
      have hD0_bound : (U.filter (fun y => (LU.filter (fun e => y ∈ e ∧ (e ∩ b).Nonempty)).card = 0)).card + 2 * Db ≤ U.card := by
        dsimp only at hD0_le
        change (U.filter (fun y => (LU.filter (fun e => y ∈ e ∧ (e ∩ b).Nonempty)).card = 0)).card +
          2 * (LU.filter (fun e => xD ∈ e)).card ≤ U.card at hD0_le
        omega
      have hbq_lt : b.card + 1 < qCL := by omega
      exact h2 n L hn24 hsize hlin hcov hcore hnoNear
        ⟨b, hb, Db, h2b, hu12, hDb6, hD0_bound, hdeg_le, ⟨xD, hxDb, hxDeq⟩, hbq_lt, hcap, hLU, hsolv⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1
