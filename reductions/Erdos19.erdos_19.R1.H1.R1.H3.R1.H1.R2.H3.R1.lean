import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2

/-! Reduction `OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1`:
Applies exact Chang-Lawler (`db = 2, 3, 4`) + `color_of_k_le_b_add_one` to close the entire
upper band `q_CL(u, D_b) ≤ |b| + 1` for `D_b ∈ {3, 4, 5}`, and splits `R2.H3` cleanly into:
- `H1`: `D_b = 3` (`14 ≤ n`, `7 ≤ u`, `|b| + 1 < (3u + 3) / 2`)
- `H2`: `D_b = 4` (`16 ≤ n`, `8 ≤ u`, `|b| + 1 < (3u + 6) / 2`)
- `H3`: `D_b = 5` (`20 ≤ n`, `10 ≤ u`, `|b| + 1 < (3u + 9) / 2`)
- `H4`: `6 ≤ D_b` (`24 ≤ n`, `12 ≤ u`, `∀ b ∈ L, n ≤ 2|b| → ∃ x ∈ b, 6 ≤ deg_{LU}(x)`). -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1

open Finset
open scoped Classical

private lemma two_mul_deg_LU_le_U {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    {x : Fin n} (hxB : x ∈ B) :
    let U := Finset.univ \ B
    let LU := (L.erase B).filter (fun e => 2 ≤ (e ∩ U).card)
    2 * (LU.filter (fun e => x ∈ e)).card ≤ U.card := by
  intro U LU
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
  calc 2 * Tx.card = Tx.sum (fun _ => 2) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ Tx.sum (fun a => (a ∩ U).card) :=
        Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    _ = (Tx.biUnion (fun a => a ∩ U)).card := (Finset.card_biUnion hdisj).symm
    _ ≤ U.card := Finset.card_le_card hbi_sub

/-- H1: `D_b = 3` narrow band (`14 ≤ n`, `7 ≤ u`, `|b| + 1 < (3u + 3) / 2`). -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    14 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    (¬ ∃ b ∈ L, n ≤ b.card + 6) →
    (∀ b ∈ L, n ≤ 2 * b.card →
      ∃ x ∈ b, 3 ≤ (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card) →
    (∃ b ∈ L,
      let U := Finset.univ \ b
      let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
      n ≤ 2 * b.card ∧ 7 ≤ U.card ∧
      (∀ x ∈ b, (LU.filter (fun e => x ∈ e)).card ≤ 3) ∧
      (∃ x ∈ b, (LU.filter (fun e => x ∈ e)).card = 3) ∧
      b.card + 1 < (3 * U.card + 3) / 2 ∧
      (∀ a ∈ LU, (a ∩ U).card + 3 ≤ U.card) ∧
      b.card + 1 ≤ LU.card) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: `D_b = 4` narrow band (`16 ≤ n`, `8 ≤ u`, `|b| + 1 < (3u + 6) / 2`). -/
def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    16 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    (¬ ∃ b ∈ L, n ≤ b.card + 6) →
    (∀ b ∈ L, n ≤ 2 * b.card →
      ∃ x ∈ b, 4 ≤ (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card) →
    (∃ b ∈ L,
      let U := Finset.univ \ b
      let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
      n ≤ 2 * b.card ∧ 8 ≤ U.card ∧
      (∀ x ∈ b, (LU.filter (fun e => x ∈ e)).card ≤ 4) ∧
      (∃ x ∈ b, (LU.filter (fun e => x ∈ e)).card = 4) ∧
      b.card + 1 < (3 * U.card + 6) / 2 ∧
      (∀ a ∈ LU, (a ∩ U).card + 3 ≤ U.card) ∧
      b.card + 1 ≤ LU.card) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H3: `D_b = 5` narrow band (`20 ≤ n`, `10 ≤ u`, `|b| + 1 < (3u + 9) / 2`). -/
def H3 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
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
      n ≤ 2 * b.card ∧ 10 ≤ U.card ∧
      (∀ x ∈ b, (LU.filter (fun e => x ∈ e)).card ≤ 5) ∧
      (∃ x ∈ b, (LU.filter (fun e => x ∈ e)).card = 5) ∧
      b.card + 1 < (3 * U.card + 9) / 2 ∧
      (∀ a ∈ LU, (a ∩ U).card + 3 ≤ U.card) ∧
      b.card + 1 ≤ LU.card) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H4: High-degree `6 ≤ D_b` regime (`24 ≤ n`, `12 ≤ u`). -/
def H4 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    24 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    (¬ ∃ b ∈ L, n ≤ b.card + 6) →
    (∃ b ∈ L, n ≤ 2 * b.card) →
    (∀ b ∈ L, n ≤ 2 * b.card →
      let U := Finset.univ \ b
      let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
      12 ≤ U.card ∧
      (∃ x ∈ b, 6 ≤ (LU.filter (fun e => x ∈ e)).card) ∧
      b.card < (3 * U.card - 5 + 3 * ((U.card - 2) / 2)) / 2 ∧
      (∀ a ∈ LU, (a ∩ U).card + 3 ≤ U.card) ∧
      b.card + 1 ≤ LU.card) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2.H3 := by
  intro h1 h2 h3 h4 n L hn14 hsize hlin hcov hcore hnoNear hbig hall3
  have hu_eq : ∀ b : Finset (Fin n), (Finset.univ \ b).card = n - b.card := fun b => by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  have hu7 : ∀ b ∈ L, 7 ≤ (Finset.univ \ b).card := fun b hb => by
    have hnot : ¬ n ≤ b.card + 6 := fun h => hnoNear ⟨b, hb, h⟩
    have := hu_eq b; omega
  have hall_ge3 : ∀ b ∈ L, n ≤ 2 * b.card →
      ∃ x ∈ b, 3 ≤ (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card :=
    fun b hb h2b => (hall3 b hb h2b).1
  -- 1. Check D_b = 3
  by_cases hD3 : ∃ b ∈ L, n ≤ 2 * b.card ∧
      ∀ x ∈ b, (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card ≤ 3
  · obtain ⟨b, hb, h2b, hdeg3⟩ := hD3
    have hu := hu7 b hb
    have hbu := hu_eq b
    have hobs := hall3 b hb h2b
    obtain ⟨x₃, hx₃b, hx₃ge⟩ := hobs.1
    have hx₃eq : (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x₃ ∈ e)).card = 3 := by
      have := hdeg3 x₃ hx₃b; omega
    let q3 := (3 * (Finset.univ \ b).card + 3) / 2
    obtain ⟨cU, hcU⟩ := E19ChangLawler.color_LU_chang_lawler (db := 2) (q := q3) L b hb hlin hdeg3
      (by omega) (by dsimp only [q3]; omega) (by dsimp only [q3]; omega)
    by_cases hbig3 : q3 ≤ b.card + 1
    · have hb_ge_u2 : (Finset.univ \ b).card + 2 ≤ b.card := by dsimp only [q3] at hbig3; omega
      exact E19LargeBlockR2.color_of_k_le_b_add_one L b hb hsize hlin hcov ⟨cU, hcU⟩ hbig3
        (by omega) (by omega) (E19LargeBlockR2.quad_of_u7_b_ge_u_add2 hu hb_ge_u2)
    · exact h1 n L hn14 hsize hlin hcov hcore hnoNear hall_ge3
        ⟨b, hb, h2b, hu, hdeg3, ⟨x₃, hx₃b, hx₃eq⟩, by dsimp only [q3] at hbig3; omega,
          fun a ha => by rw [hbu]; exact hobs.2.2.1 a ha, hobs.2.2.2⟩
  have hall_ge4 : ∀ b ∈ L, n ≤ 2 * b.card →
      ∃ x ∈ b, 4 ≤ (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card := by
    intro b hb h2b
    by_contra hno; push Not at hno
    exact hD3 ⟨b, hb, h2b, fun x hx => by have := hno x hx; omega⟩
  have hu8 : ∀ b ∈ L, n ≤ 2 * b.card → 8 ≤ (Finset.univ \ b).card := fun b hb h2b => by
    obtain ⟨x, hxb, hx4⟩ := hall_ge4 b hb h2b
    have h2 := two_mul_deg_LU_le_U hlin hxb
    omega
  have hn16 : 16 ≤ n := by
    obtain ⟨b, hb, h2b⟩ := hbig
    have := hu8 b hb h2b; have := hu_eq b; omega
  -- 2. Check D_b = 4
  by_cases hD4 : ∃ b ∈ L, n ≤ 2 * b.card ∧
      ∀ x ∈ b, (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card ≤ 4
  · obtain ⟨b, hb, h2b, hdeg4⟩ := hD4
    have hu := hu8 b hb h2b
    have hbu := hu_eq b
    have hobs := hall3 b hb h2b
    obtain ⟨x₄, hx₄b, hx₄ge⟩ := hall_ge4 b hb h2b
    have hx₄eq : (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x₄ ∈ e)).card = 4 := by
      have := hdeg4 x₄ hx₄b; omega
    let q4 := (3 * (Finset.univ \ b).card + 6) / 2
    obtain ⟨cU, hcU⟩ := E19ChangLawler.color_LU_chang_lawler (db := 3) (q := q4) L b hb hlin hdeg4
      (by omega) (by dsimp only [q4]; omega) (by dsimp only [q4]; omega)
    by_cases hbig4 : q4 ≤ b.card + 1
    · have hb_ge_u2 : (Finset.univ \ b).card + 2 ≤ b.card := by dsimp only [q4] at hbig4; omega
      exact E19LargeBlockR2.color_of_k_le_b_add_one L b hb hsize hlin hcov ⟨cU, hcU⟩ hbig4
        (by omega) (by omega) (E19LargeBlockR2.quad_of_u7_b_ge_u_add2 (by omega) hb_ge_u2)
    · exact h2 n L hn16 hsize hlin hcov hcore hnoNear hall_ge4
        ⟨b, hb, h2b, hu, hdeg4, ⟨x₄, hx₄b, hx₄eq⟩, by dsimp only [q4] at hbig4; omega,
          fun a ha => by rw [hbu]; exact hobs.2.2.1 a ha, hobs.2.2.2⟩
  have hall_ge5 : ∀ b ∈ L, n ≤ 2 * b.card →
      ∃ x ∈ b, 5 ≤ (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card := by
    intro b hb h2b
    by_contra hno; push Not at hno
    exact hD4 ⟨b, hb, h2b, fun x hx => by have := hno x hx; omega⟩
  have hu10 : ∀ b ∈ L, n ≤ 2 * b.card → 10 ≤ (Finset.univ \ b).card := fun b hb h2b => by
    obtain ⟨x, hxb, hx5⟩ := hall_ge5 b hb h2b
    have h2 := two_mul_deg_LU_le_U hlin hxb
    omega
  have hn20 : 20 ≤ n := by
    obtain ⟨b, hb, h2b⟩ := hbig
    have := hu10 b hb h2b; have := hu_eq b; omega
  -- 3. Check D_b = 5
  by_cases hD5 : ∃ b ∈ L, n ≤ 2 * b.card ∧
      ∀ x ∈ b, (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card ≤ 5
  · obtain ⟨b, hb, h2b, hdeg5⟩ := hD5
    have hu := hu10 b hb h2b
    have hbu := hu_eq b
    have hobs := hall3 b hb h2b
    obtain ⟨x₅, hx₅b, hx₅ge⟩ := hall_ge5 b hb h2b
    have hx₅eq : (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x₅ ∈ e)).card = 5 := by
      have := hdeg5 x₅ hx₅b; omega
    let q5 := (3 * (Finset.univ \ b).card + 9) / 2
    obtain ⟨cU, hcU⟩ := E19ChangLawler.color_LU_chang_lawler (db := 4) (q := q5) L b hb hlin hdeg5
      (by omega) (by dsimp only [q5]; omega) (by dsimp only [q5]; omega)
    by_cases hbig5 : q5 ≤ b.card + 1
    · have hb_ge_u2 : (Finset.univ \ b).card + 2 ≤ b.card := by dsimp only [q5] at hbig5; omega
      exact E19LargeBlockR2.color_of_k_le_b_add_one L b hb hsize hlin hcov ⟨cU, hcU⟩ hbig5
        (by omega) (by omega) (E19LargeBlockR2.quad_of_u7_b_ge_u_add2 (by omega) hb_ge_u2)
    · exact h3 n L hn20 hsize hlin hcov hcore hnoNear hall_ge5
        ⟨b, hb, h2b, hu, hdeg5, ⟨x₅, hx₅b, hx₅eq⟩, by dsimp only [q5] at hbig5; omega,
          fun a ha => by rw [hbu]; exact hobs.2.2.1 a ha, hobs.2.2.2⟩
  have hall_ge6 : ∀ b ∈ L, n ≤ 2 * b.card →
      ∃ x ∈ b, 6 ≤ (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card := by
    intro b hb h2b
    by_contra hno; push Not at hno
    exact hD5 ⟨b, hb, h2b, fun x hx => by have := hno x hx; omega⟩
  have hu12 : ∀ b ∈ L, n ≤ 2 * b.card → 12 ≤ (Finset.univ \ b).card := fun b hb h2b => by
    obtain ⟨x, hxb, hx6⟩ := hall_ge6 b hb h2b
    have h2 := two_mul_deg_LU_le_U hlin hxb
    omega
  have hn24 : 24 ≤ n := by
    obtain ⟨b, hb, h2b⟩ := hbig
    have := hu12 b hb h2b; have := hu_eq b; omega
  exact h4 n L hn24 hsize hlin hcov hcore hnoNear hbig (fun b hb h2b => by
    have hbu := hu_eq b
    have hobs := hall3 b hb h2b
    refine ⟨hu12 b hb h2b, hall_ge6 b hb h2b, ?_, ?_, hobs.2.2.2⟩
    · rw [hbu]; exact hobs.2.1
    · intro a ha; rw [hbu]; exact hobs.2.2.1 a ha)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1
