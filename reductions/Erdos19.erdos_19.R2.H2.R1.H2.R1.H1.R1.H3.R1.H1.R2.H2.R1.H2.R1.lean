import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1

/-! Reduction `OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1`:
Splits `R2.H2.R1.H2` into:
- `H1`: `|C₀| ≤ |B₀ ∪ B₁| + 1 ∨ |C₀| ≤ |B₀ ∪ B₁| + (|b| - |U|) + |W₃|` (solvable unconditionally for all `n ≥ 20`),
- `H2`: `42 ≤ n ∧ 21 ≤ |U| ∧ 11 ≤ |D₀| ∧ 11 ≤ |C₀| ∧ 10 ≤ |W₃| ∧ |B₀ ∪ B₁| + 2 ≤ |C₀| ∧ |B₀ ∪ B₁| + (|b| - |U|) + |W₃| < |C₀|`. -/

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1

open Finset
open scoped Classical

private lemma hitB_degree_sum_bound {n : ℕ} (L : Finset (Finset (Fin n))) (B : Finset (Fin n))
    (hB : B ∈ L) (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hdb : ∀ x ∈ B, (((L.erase B).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ B)).card)).filter (fun e => x ∈ e)).card ≤ 2) :
    let U := Finset.univ \ B
    let LU := (L.erase B).filter (fun e => 2 ≤ (e ∩ U).card)
    let D0 := U.filter (fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ B).Nonempty)).card = 0)
    let W3 := U.filter (fun y => 3 ≤ (LU.filter (fun a => y ∈ a ∧ (a ∩ B).Nonempty)).card)
    let B01 := B.filter (fun x => (LU.filter (fun e => x ∈ e)).card ≤ 1)
    4 * (B.card - B01.card) ≤ 4 * (U.card - D0.card - W3.card) + W3.card * (W3.card - 1) := by
  intro U LU D0 W3 B01
  let Fhit := LU.filter (fun a => (a ∩ B).Nonempty)
  let B2 := B.filter (fun x => (LU.filter (fun e => x ∈ e)).card = 2)
  let W12 := (U \ D0) \ W3
  have hLU_sub_L : ∀ a ∈ LU, a ∈ L ∧ a ≠ B := fun a ha => by
    have h1 := (Finset.mem_filter.mp ha).1
    exact ⟨Finset.mem_of_mem_erase h1, Finset.ne_of_mem_erase h1⟩
  have haB_le1 : ∀ a ∈ LU, (a ∩ B).card ≤ 1 := fun a ha =>
    hlin a (hLU_sub_L a ha).1 B hB (hLU_sub_L a ha).2
  have haU_ge2 : ∀ a ∈ LU, 2 ≤ (a ∩ U).card := fun a ha => (Finset.mem_filter.mp ha).2
  -- 1. B2.card = B.card - B01.card
  have hB2_card : B2.card = B.card - B01.card := by
    have hdisj : Disjoint B01 B2 := Finset.disjoint_filter.mpr fun x _ h1 h2 => by omega
    have hunion : B01 ∪ B2 = B := by
      ext x; simp only [Finset.mem_union, B01, B2, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        have h : (LU.filter (fun e => x ∈ e)).card ≤ 2 := hdb x hx
        by_cases h1 : (LU.filter (fun e => x ∈ e)).card ≤ 1
        · exact Or.inl ⟨hx, h1⟩
        · exact Or.inr ⟨hx, by omega⟩
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion] at hsum; omega
  -- 2. Double-count ∑_{a ∈ Fhit} |a ∩ U| = ∑_{y ∈ U \ D0} hitB(y)
  have hsum_Fhit_U : (Fhit.sum fun a => (a ∩ U).card) =
      ((U \ D0).sum fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ B).Nonempty)).card) := by
    have h1 : (Fhit.sum fun a => (a ∩ U).card) =
        U.sum fun y => (Fhit.filter (fun a => y ∈ a)).card := by
      trans (Fhit.sum fun a => (U.filter (fun y => y ∈ a)).card)
      · refine Finset.sum_congr rfl fun a _ => ?_
        congr 1; ext y; simp only [Finset.mem_inter, Finset.mem_filter, and_comm]
      · simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [Finset.sum_comm]
    rw [h1]
    have hfilt : ∀ y : Fin n, (Fhit.filter (fun a => y ∈ a)).card =
        (LU.filter (fun a => y ∈ a ∧ (a ∩ B).Nonempty)).card := fun y => by
      congr 1; ext a; simp only [Fhit, Finset.mem_filter]; tauto
    simp_rw [hfilt]
    have hD0_sub : D0 ⊆ U := Finset.filter_subset _ _
    rw [← Finset.sum_sdiff hD0_sub]
    have hzero : (D0.sum fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ B).Nonempty)).card) = 0 :=
      Finset.sum_eq_zero fun y hy => (Finset.mem_filter.mp hy).2
    omega
  -- 3. Lower bound: 4 * B2.card ≤ ∑_{a ∈ Fhit} |a ∩ U|
  have hLB : 4 * B2.card ≤ Fhit.sum fun a => (a ∩ U).card := by
    have hbi : B2.biUnion (fun x => LU.filter (fun a => x ∈ a)) ⊆ Fhit := by
      intro a ha
      obtain ⟨x, hxB2, ha_in⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨haLU, hxa⟩ := Finset.mem_filter.mp ha_in
      exact Finset.mem_filter.mpr ⟨haLU, ⟨x, Finset.mem_inter.mpr ⟨hxa, (Finset.mem_filter.mp hxB2).1⟩⟩⟩
    have hdisj : (B2 : Set (Fin n)).PairwiseDisjoint (fun x => LU.filter (fun a => x ∈ a)) := by
      intro x₁ hx₁ x₂ hx₂ hne
      refine Finset.disjoint_left.mpr fun a ha1 ha2 => ?_
      have hx1a := (Finset.mem_filter.mp ha1).2
      have hx2a := (Finset.mem_filter.mp ha2).2
      have haLU := (Finset.mem_filter.mp ha1).1
      have hx1B := (Finset.mem_filter.mp hx₁).1
      have hx2B := (Finset.mem_filter.mp hx₂).1
      have h2 : 2 ≤ (a ∩ B).card := by
        have hsub : ({x₁, x₂} : Finset (Fin n)) ⊆ a ∩ B := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hx1a, hx1B⟩
          · exact Finset.mem_inter.mpr ⟨hx2a, hx2B⟩
        calc 2 = ({x₁, x₂} : Finset (Fin n)).card := (Finset.card_pair hne).symm
          _ ≤ (a ∩ B).card := Finset.card_le_card hsub
      have := haB_le1 a haLU; omega
    calc 4 * B2.card = B2.sum (fun _ => 4) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ B2.sum (fun x => (LU.filter (fun a => x ∈ a)).sum (fun a => (a ∩ U).card)) := by
        refine Finset.sum_le_sum fun x hx => ?_
        have h2 : (LU.filter (fun a => x ∈ a)).card = 2 := (Finset.mem_filter.mp hx).2
        calc 4 = (LU.filter (fun a => x ∈ a)).sum (fun _ => 2) := by
              rw [Finset.sum_const, smul_eq_mul, h2]
          _ ≤ (LU.filter (fun a => x ∈ a)).sum (fun a => (a ∩ U).card) :=
              Finset.sum_le_sum fun a ha => haU_ge2 a (Finset.mem_filter.mp ha).1
      _ = (B2.biUnion (fun x => LU.filter (fun a => x ∈ a))).sum (fun a => (a ∩ U).card) :=
          (Finset.sum_biUnion hdisj).symm
      _ ≤ Fhit.sum (fun a => (a ∩ U).card) :=
          Finset.sum_le_sum_of_subset hbi
  -- 4. Partition U \ D0 = W12 ∪ W3
  have hW3_sub : W3 ⊆ U \ D0 := fun y hy => by
    obtain ⟨hyU, hge3⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_sdiff.mpr ⟨hyU, fun hyD0 => by
      have h0 := (Finset.mem_filter.mp hyD0).2; omega⟩
  have hW12_card : W12.card = U.card - D0.card - W3.card := by
    have hD0_sub : D0 ⊆ U := Finset.filter_subset _ _
    have h1 := Finset.card_sdiff_add_card_eq_card hD0_sub
    have h2 := Finset.card_sdiff_add_card_eq_card hW3_sub
    dsimp only [W12]; omega
  have hsum_split : ((U \ D0).sum fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ B).Nonempty)).card) =
      (W12.sum fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ B).Nonempty)).card) +
      (W3.sum fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ B).Nonempty)).card) := by
    rw [← Finset.sum_sdiff hW3_sub]
  -- 5. Bound ∑_{y ∈ W12} hitB(y) ≤ 2 * W12.card
  have hW12_sum : (W12.sum fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ B).Nonempty)).card) ≤ 2 * W12.card := by
    calc (W12.sum fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ B).Nonempty)).card)
        ≤ W12.sum (fun _ => 2) := by
          refine Finset.sum_le_sum fun y hy => ?_
          have hyU : y ∈ U := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).1
          have hy_not_W3 : y ∉ W3 := (Finset.mem_sdiff.mp hy).2
          by_contra hgt
          exact hy_not_W3 (Finset.mem_filter.mpr ⟨hyU, by omega⟩)
      _ = 2 * W12.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- 6. Bound ∑_{y ∈ W3} hitB(y) = ∑_{a ∈ Fhit} |a ∩ W3| ≤ 2 * W12.card + W3.card * (W3.card - 1)
  have hW3_eq : (W3.sum fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ B).Nonempty)).card) =
      Fhit.sum (fun a => (a ∩ W3).card) := by
    have hfilt : ∀ y : Fin n, (LU.filter (fun a => y ∈ a ∧ (a ∩ B).Nonempty)).card =
        (Fhit.filter (fun a => y ∈ a)).card := fun y => by
      congr 1; ext a; simp only [Fhit, Finset.mem_filter]; tauto
    simp_rw [hfilt, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    have hset : W3.filter (fun y => y ∈ a) = a ∩ W3 := by
      ext y; simp only [Finset.mem_filter, Finset.mem_inter, and_comm]
    rw [hset, Finset.card_eq_sum_ones]
  have hW12_eq : (W12.sum fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ B).Nonempty)).card) =
      Fhit.sum (fun a => (a ∩ W12).card) := by
    have hfilt : ∀ y : Fin n, (LU.filter (fun a => y ∈ a ∧ (a ∩ B).Nonempty)).card =
        (Fhit.filter (fun a => y ∈ a)).card := fun y => by
      congr 1; ext a; simp only [Fhit, Finset.mem_filter]; tauto
    simp_rw [hfilt, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    have hset : W12.filter (fun y => y ∈ a) = a ∩ W12 := by
      ext y; simp only [Finset.mem_filter, Finset.mem_inter, and_comm]
    rw [hset, Finset.card_eq_sum_ones]
  let F1 := Fhit.filter (fun a => (a ∩ W3).card = 1)
  let F2 := Fhit.filter (fun a => 2 ≤ (a ∩ W3).card)
  have hFhit_W3_split : Fhit.sum (fun a => (a ∩ W3).card) =
      F1.sum (fun a => (a ∩ W3).card) + F2.sum (fun a => (a ∩ W3).card) := by
    have hsub : F1 ∪ F2 ⊆ Fhit := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hdisj : Disjoint F1 F2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    rw [← Finset.sum_sdiff hsub]
    have hzero : ((Fhit \ (F1 ∪ F2)).sum fun a => (a ∩ W3).card) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      obtain ⟨haF, ha_not⟩ := Finset.mem_sdiff.mp ha
      have h1 : (a ∩ W3).card ≠ 1 := fun h => ha_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haF, h⟩))
      have h2 : ¬ 2 ≤ (a ∩ W3).card := fun h => ha_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haF, h⟩))
      omega
    rw [hzero, zero_add, Finset.sum_union hdisj]
  have hF1_bound : F1.sum (fun a => (a ∩ W3).card) ≤ 2 * W12.card := by
    have h1 : F1.sum (fun a => (a ∩ W3).card) ≤ F1.sum (fun a => (a ∩ W12).card) := by
      refine Finset.sum_le_sum fun a ha => ?_
      obtain ⟨haF, hcard1⟩ := Finset.mem_filter.mp ha
      have haLU := (Finset.mem_filter.mp haF).1
      have haB := (Finset.mem_filter.mp haF).2
      have h2U := haU_ge2 a haLU
      have hsub : a ∩ U ⊆ (a ∩ W12) ∪ (a ∩ W3) := by
        intro y hy
        obtain ⟨hya, hyU⟩ := Finset.mem_inter.mp hy
        by_cases hyW3 : y ∈ W3
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hya, hyW3⟩)
        · have hy_not_D0 : y ∉ D0 := fun hyD0 => by
            have h0 := (Finset.mem_filter.mp hyD0).2
            have hpos : 0 < (LU.filter (fun e => y ∈ e ∧ (e ∩ B).Nonempty)).card :=
              Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haLU, hya, haB⟩⟩
            omega
          exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hya,
            Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hyU, hy_not_D0⟩, hyW3⟩⟩)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    calc F1.sum (fun a => (a ∩ W3).card)
        ≤ F1.sum (fun a => (a ∩ W12).card) := h1
      _ ≤ Fhit.sum (fun a => (a ∩ W12).card) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = W12.sum (fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ B).Nonempty)).card) := hW12_eq.symm
      _ ≤ 2 * W12.card := hW12_sum
  have hF2_bound : F2.sum (fun a => (a ∩ W3).card) ≤ W3.card * (W3.card - 1) := by
    have hdisj : (F2 : Set (Finset (Fin n))).PairwiseDisjoint (fun a => (a ∩ W3).offDiag) := by
      intro a₁ ha₁ a₂ ha₂ hne
      refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
      obtain ⟨h11, h12, hne_p⟩ := Finset.mem_offDiag.mp hp1
      obtain ⟨h21, h22, _⟩ := Finset.mem_offDiag.mp hp2
      have ha1L := (hLU_sub_L a₁ (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁).1).1).1
      have ha2L := (hLU_sub_L a₂ (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂).1).1).1
      have hsub : ({p.1, p.2} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h11).1, (Finset.mem_inter.mp h21).1⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h12).1, (Finset.mem_inter.mp h22).1⟩
      have h2 : 2 ≤ (a₁ ∩ a₂).card := by
        calc 2 = ({p.1, p.2} : Finset (Fin n)).card := (Finset.card_pair hne_p).symm
          _ ≤ (a₁ ∩ a₂).card := Finset.card_le_card hsub
      have h1 := hlin a₁ ha1L a₂ ha2L hne
      omega
    have hbi_sub : F2.biUnion (fun a => (a ∩ W3).offDiag) ⊆ W3.offDiag := by
      intro p hp
      obtain ⟨a, _, hp_in⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨hp1, hp2, hne⟩ := Finset.mem_offDiag.mp hp_in
      exact Finset.mem_offDiag.mpr ⟨(Finset.mem_inter.mp hp1).2, (Finset.mem_inter.mp hp2).2, hne⟩
    calc F2.sum (fun a => (a ∩ W3).card)
        ≤ F2.sum (fun a => (a ∩ W3).offDiag.card) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hge2 : 2 ≤ (a ∩ W3).card := (Finset.mem_filter.mp ha).2
          rw [Finset.offDiag_card]
          have hsq : (a ∩ W3).card + (a ∩ W3).card ≤ (a ∩ W3).card * (a ∩ W3).card := by
            calc (a ∩ W3).card + (a ∩ W3).card = 2 * (a ∩ W3).card := by ring
              _ ≤ (a ∩ W3).card * (a ∩ W3).card := Nat.mul_le_mul_right _ hge2
          omega
      _ = (F2.biUnion (fun a => (a ∩ W3).offDiag)).card := (Finset.card_biUnion hdisj).symm
      _ ≤ W3.offDiag.card := Finset.card_le_card hbi_sub
      _ = W3.card * (W3.card - 1) := by
          rw [Finset.offDiag_card]
          cases hW3 : W3.card with
          | zero => simp
          | succ m => simp [Nat.mul_succ]
  -- Combine all pieces!
  have _ := hsize
  omega

/-- H1: Solvable `k ≤ 1` or `k ≤ (|b| - |U|) + |W₃|` regime of `R2.H2.R1.H2` (all `n ≥ 20`). -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    20 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    (¬ ∃ b ∈ L, n ≤ b.card + 6) →
    (∀ b ∈ L, n ≤ 2 * b.card →
      ∃ x ∈ b, 2 ≤ (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card) →
    (∃ b ∈ L,
      let U := Finset.univ \ b
      let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
      let D0 := U.filter (fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0)
      let C0 := D0.filter (fun y => (LU.filter (fun a => y ∈ a)).card = U.card - 1)
      let W3 := U.filter (fun y => 3 ≤ (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card)
      let B01 := b.filter (fun x => (LU.filter (fun e => x ∈ e)).card ≤ 1)
      n ≤ 2 * b.card ∧ 10 ≤ U.card ∧ (∀ x ∈ b, (LU.filter (fun e => x ∈ e)).card ≤ 2) ∧
      b.card + 1 < (3 * U.card) / 2 ∧ (∀ a ∈ LU, (a ∩ U).card + 3 ≤ U.card) ∧
      b.card + 1 ≤ LU.card ∧ 2 ≤ D0.card ∧ D0.card + 6 ≤ U.card ∧
      1 ≤ C0.card ∧ 5 * C0.card ≤ 3 * U.card + 1 ∧ B01.card < D0.card ∧
      (C0.card ≤ B01.card + 1 ∨ C0.card ≤ B01.card + (b.card - U.card) + W3.card)) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: High-cutoff `n ≥ 42`, `u ≥ 21`, `|C₀| ≥ 11`, `|W₃| ≥ 10`, `|B₀ ∪ B₁| + (|b| - |U|) + |W₃| < |C₀|` leaf. -/
def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    42 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    (¬ ∃ b ∈ L, n ≤ b.card + 6) →
    (∀ b ∈ L, n ≤ 2 * b.card →
      ∃ x ∈ b, 2 ≤ (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card) →
    (∃ b ∈ L,
      let U := Finset.univ \ b
      let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
      let D0 := U.filter (fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0)
      let C0 := D0.filter (fun y => (LU.filter (fun a => y ∈ a)).card = U.card - 1)
      let W3 := U.filter (fun y => 3 ≤ (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card)
      let B01 := b.filter (fun x => (LU.filter (fun e => x ∈ e)).card ≤ 1)
      n ≤ 2 * b.card ∧ 21 ≤ U.card ∧ (∀ x ∈ b, (LU.filter (fun e => x ∈ e)).card ≤ 2) ∧
      b.card + 1 < (3 * U.card) / 2 ∧ (∀ a ∈ LU, (a ∩ U).card + 3 ≤ U.card) ∧
      b.card + 1 ≤ LU.card ∧ 11 ≤ D0.card ∧ D0.card + 6 ≤ U.card ∧
      11 ≤ C0.card ∧ 5 * C0.card ≤ 3 * U.card + 1 ∧ 10 ≤ W3.card ∧
      B01.card < D0.card ∧ B01.card + 2 ≤ C0.card ∧
      B01.card + (b.card - U.card) + W3.card < C0.card) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2 n L hn20 hsize hlin hcov hcore hnoNear hall_ge2
  rintro ⟨B, hB, h2B, hu10, hdb, hbu, hspan, hLUcard, hd2, hd6, hc1, h5c, hB01_lt, _hbans⟩
  set U := Finset.univ \ B
  set LU := (L.erase B).filter (fun e => 2 ≤ (e ∩ U).card)
  set D0 := U.filter (fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ B).Nonempty)).card = 0)
  set C0 := D0.filter (fun y => (LU.filter (fun a => y ∈ a)).card = U.card - 1)
  set W3 := U.filter (fun y => 3 ≤ (LU.filter (fun a => y ∈ a ∧ (a ∩ B).Nonempty)).card)
  set B01 := B.filter (fun x => (LU.filter (fun e => x ∈ e)).card ≤ 1)
  by_cases hcase : C0.card ≤ B01.card + 1 ∨ C0.card ≤ B01.card + (B.card - U.card) + W3.card
  · exact h1 n L hn20 hsize hlin hcov hcore hnoNear hall_ge2
      ⟨B, hB, h2B, hu10, hdb, hbu, hspan, hLUcard, hd2, hd6, hc1, h5c, hB01_lt, hcase⟩
  have hnot1 : ¬ C0.card ≤ B01.card + 1 := fun h => hcase (Or.inl h)
  have hnot2 : ¬ C0.card ≤ B01.card + (B.card - U.card) + W3.card := fun h => hcase (Or.inr h)
  have hC0_ge2 : B01.card + 2 ≤ C0.card := by omega
  have hC0_gt : B01.card + (B.card - U.card) + W3.card < C0.card := by omega
  have hUn : U.card + B.card = n := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
    rw [Finset.card_univ, Fintype.card_fin] at h; exact h
  have hub : U.card ≤ B.card := by omega
  have hC0_le_D0 : C0.card ≤ D0.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hDW_disj : Disjoint D0 W3 := Finset.disjoint_filter.mpr fun _ _ h0 h3 => by omega
  have hDW_le_U : D0.card + W3.card ≤ U.card := by
    rw [← Finset.card_union_of_disjoint hDW_disj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hB01_le_B : B01.card ≤ B.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hdeg := hitB_degree_sum_bound L B hB hsize hlin hdb
  change 4 * (B.card - B01.card) ≤ 4 * (U.card - D0.card - W3.card) + W3.card * (W3.card - 1) at hdeg
  have hW3_ge10 : 10 ≤ W3.card := by
    by_contra hlt
    have hle9 : W3.card ≤ 9 := by omega
    have hmul : W3.card * (W3.card - 1) ≤ 8 * W3.card := by
      have : W3.card - 1 ≤ 8 := by omega
      calc W3.card * (W3.card - 1) ≤ W3.card * 8 := Nat.mul_le_mul_left _ this
        _ = 8 * W3.card := mul_comm _ _
    omega
  have hC0_ge11 : 11 ≤ C0.card := by omega
  have hD0_ge11 : 11 ≤ D0.card := by omega
  have hU_ge21 : 21 ≤ U.card := by omega
  have hn_ge42 : 42 ≤ n := by omega
  exact h2 n L hn_ge42 hsize hlin hcov hcore hnoNear hall_ge2
    ⟨B, hB, h2B, hU_ge21, hdb, hbu, hspan, hLUcard, hD0_ge11, hd6, hC0_ge11, h5c, hW3_ge10,
      hB01_lt, hC0_ge2, hC0_gt⟩

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1
