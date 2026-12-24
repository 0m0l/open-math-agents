import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R2_H1_R1
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic

/-!
# Oblique Non-Focal `W`-Incidence Restoration, Secant-vs-Tangent Split, and Tangent Cutoff
Reduces `OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R2_H1_R1.H1` (`DirStep 1`):
1. Proves strict double density `2 * η * |S| < |W|` with `3 * |W| ≤ 2 * (|S| - 1)` and reconstructs
   the true `W`-incident oblique non-focal 4-point line stars (`≥ (3 * η / 4) * |S|` per point).
2. Splits `W` into `H1` (`W`-secant web `B2` with three-web transversality at density `η ^ 2 / 16`)
   vs `H2` (`W`-tangent / external-triple web `B1` at density `η ^ 2 / 2` with `E`-pair cap).
3. Proves the strict tangent-regime density barrier `3 * η ^ 2 < (1 - 2 * η) ^ 2`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R2_H1_R1_H1_R1

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

private lemma line_coord_eq_of_pair {p₁ p₂ : ℝ²} (hne : p₁ ≠ p₂) (j : Fin 2)
    (hj : p₁ j = p₂ j) : ∀ q : ℝ², q ∈ line[ℝ, p₁, p₂] ↔ q j = p₁ j := by
  intro q; constructor
  · intro hq; rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hq; rcases hq with ⟨t, rfl⟩
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [hj]; ring
  · intro hq; rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at hj hq
    · have h1 : p₂ 1 - p₁ 1 ≠ 0 := fun h0 => hne (by
        ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]; exacts [hj, by linarith])
      refine ⟨(q 1 - p₁ 1) / (p₂ 1 - p₁ 1), ?_⟩
      ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, AffineMap.lineMap_apply_module,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exacts [by rw [hq, ← hj]; ring, by field_simp [h1]; ring]
    · have h0 : p₂ 0 - p₁ 0 ≠ 0 := fun h0 => hne (by
        ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]; exacts [by linarith, hj])
      refine ⟨(q 0 - p₁ 0) / (p₂ 0 - p₁ 0), ?_⟩
      ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, AffineMap.lineMap_apply_module,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exacts [by field_simp [h0]; ring, by rw [hq, ← hj]; ring]

private lemma card_through_pt_le_one {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    {p z : ℝ²} (hpz : p ≠ z) (hA : ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (A.filter (fun L => z ∈ L)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun L₁ hL₁ L₂ hL₂ => ?_
  obtain ⟨h₁, hz₁⟩ := Finset.mem_filter.mp hL₁; obtain ⟨h₂, hz₂⟩ := Finset.mem_filter.mp hL₂
  exact (OMA.R_Erdos101_erdos_101_R1.line_through (hA L₁ h₁).2 (hA L₁ h₁).1 hz₁ hpz).symm.trans
    (OMA.R_Erdos101_erdos_101_R1.line_through (hA L₂ h₂).2 (hA L₂ h₂).1 hz₂ hpz)

private lemma card_axis_through_le_one {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    {p : ℝ²} (j : Fin 2) (hA : ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (A.filter (fun L => ∃ x ∈ L, ∃ y ∈ L, x ≠ y ∧ x j = y j)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun L₁ hL₁ L₂ hL₂ => ?_
  obtain ⟨h₁, x₁, hx₁, y₁, hy₁, hne₁, heq₁⟩ := Finset.mem_filter.mp hL₁
  obtain ⟨h₂, x₂, hx₂, y₂, hy₂, hne₂, heq₂⟩ := Finset.mem_filter.mp hL₂
  have hL₁eq := (OMA.R_Erdos101_erdos_101_R1.line_through (hA L₁ h₁).2 hx₁ hy₁ hne₁).symm
  have hL₂eq := (OMA.R_Erdos101_erdos_101_R1.line_through (hA L₂ h₂).2 hx₂ hy₂ hne₂).symm
  have hp₁ := (line_coord_eq_of_pair hne₁ j heq₁ p).mp (by rw [← hL₁eq]; exact (hA L₁ h₁).1)
  have hp₂ := (line_coord_eq_of_pair hne₂ j heq₂ p).mp (by rw [← hL₂eq]; exact (hA L₂ h₂).1)
  ext w; rw [hL₁eq, hL₂eq, line_coord_eq_of_pair hne₁ j heq₁, line_coord_eq_of_pair hne₂ j heq₂, ← hp₁, ← hp₂]

private lemma oblique_star_deg {S : Finset ℝ²} {q r s p : ℝ²} {η : ℝ} (h20 : (20 : ℝ) ≤ (S.card : ℝ) * η)
    (hpqr : p ∉ line[ℝ, q, r]) (hprs : p ∉ line[ℝ, r, s]) (hpsq : p ∉ line[ℝ, s, q])
    {A : Finset (AffineSubspace ℝ ℝ²)} (hAc : η * (S.card : ℝ) ≤ (A.card : ℝ))
    (hA : ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    let All4 := (OMA.R_Erdos101_erdos_101_R1.four_lines_finite S).toFinset
    let Bobl := All4.filter (fun L => q ∉ L ∧ r ∉ L ∧ s ∉ L ∧ ∀ x ∈ L, ∀ y ∈ L, x ≠ y → x 0 ≠ y 0 ∧ x 1 ≠ y 1)
    (3 * η / 4) * (S.card : ℝ) ≤ ((Bobl.filter (fun L => p ∈ L)).card : ℝ) := by
  intro All4 Bobl
  obtain ⟨hpq, hpr, hps⟩ := OMA.R_Erdos101_erdos_101_R1_H1_R3.focal_vertex_ne_of_not_mem_side hpqr hprs hpsq
  let Fq := A.filter (fun L => q ∈ L); let Fr := A.filter (fun L => r ∈ L); let Fs := A.filter (fun L => s ∈ L)
  let F0 := A.filter (fun L => ∃ x ∈ L, ∃ y ∈ L, x ≠ y ∧ x 0 = y 0)
  let F1 := A.filter (fun L => ∃ x ∈ L, ∃ y ∈ L, x ≠ y ∧ x 1 = y 1)
  have hsub : A ⊆ Bobl.filter (fun L => p ∈ L) ∪ Fq ∪ Fr ∪ Fs ∪ F0 ∪ F1 := by
    intro L hLA; simp only [Finset.mem_union]
    by_cases hqL : q ∈ L
    · left; left; left; left; right; exact Finset.mem_filter.mpr ⟨hLA, hqL⟩
    by_cases hrL : r ∈ L
    · left; left; left; right; exact Finset.mem_filter.mpr ⟨hLA, hrL⟩
    by_cases hsL : s ∈ L
    · left; left; right; exact Finset.mem_filter.mpr ⟨hLA, hsL⟩
    by_cases hv : ∃ x ∈ L, ∃ y ∈ L, x ≠ y ∧ x 0 = y 0
    · left; right; exact Finset.mem_filter.mpr ⟨hLA, hv⟩
    by_cases hh : ∃ x ∈ L, ∃ y ∈ L, x ≠ y ∧ x 1 = y 1
    · right; exact Finset.mem_filter.mpr ⟨hLA, hh⟩
    · left; left; left; left; left
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, hqL, hrL, hsL, ?_⟩, (hA L hLA).1⟩
      · exact (OMA.R_Erdos101_erdos_101_R1.four_lines_finite S).mem_toFinset.mpr (hA L hLA).2
      · exact fun x hx y hy hne => ⟨fun e => hv ⟨x, hx, y, hy, hne, e⟩, fun e => hh ⟨x, hx, y, hy, hne, e⟩⟩
  have hcard5 : A.card ≤ (Bobl.filter (fun L => p ∈ L)).card + 5 := by
    have hc1 := Finset.card_union_le (Bobl.filter (fun L => p ∈ L) ∪ Fq ∪ Fr ∪ Fs ∪ F0) F1
    have hc2 := Finset.card_union_le (Bobl.filter (fun L => p ∈ L) ∪ Fq ∪ Fr ∪ Fs) F0
    have hc3 := Finset.card_union_le (Bobl.filter (fun L => p ∈ L) ∪ Fq ∪ Fr) Fs
    have hc4 := Finset.card_union_le (Bobl.filter (fun L => p ∈ L) ∪ Fq) Fr
    have hc5 := Finset.card_union_le (Bobl.filter (fun L => p ∈ L)) Fq
    have hca := Finset.card_le_card hsub
    have h1 := card_through_pt_le_one hpq hA; have h2 := card_through_pt_le_one hpr hA
    have h3 := card_through_pt_le_one hps hA; have h4 := card_axis_through_le_one 0 hA
    have h5 := card_axis_through_le_one 1 hA
    dsimp only [Fq, Fr, Fs, F0, F1] at hca hc1 hc2 hc3 hc4 hc5; omega
  have hcard5R : (A.card : ℝ) ≤ ((Bobl.filter (fun L => p ∈ L)).card : ℝ) + 5 := by exact_mod_cast hcard5
  linarith

private lemma sum_offDiag_on_lines_le {S : Finset ℝ²} {K : Finset (AffineSubspace ℝ ℝ²)}
    (hK : ∀ L ∈ K, ∃ a b : ℝ², L = line[ℝ, a, b]) :
    ∑ L ∈ K, (S.filter (fun p => p ∈ L)).offDiag.card ≤ S.offDiag.card := by
  let fib : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L => (S.filter (fun p => p ∈ L)).offDiag
  have hdisj : (K : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint fib := by
    intro L₁ hL₁ L₂ hL₂ hne; apply Finset.disjoint_left.mpr; intro pq hp₁ hp₂
    obtain ⟨hx₁, hy₁, hxy⟩ := Finset.mem_offDiag.mp hp₁; obtain ⟨hx₂, hy₂, _⟩ := Finset.mem_offDiag.mp hp₂
    obtain ⟨a₁, b₁, rfl⟩ := hK L₁ hL₁; obtain ⟨a₂, b₂, rfl⟩ := hK L₂ hL₂
    exact hne ((affineSpan_pair_eq_of_mem_of_mem_of_ne (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hy₁).2 hxy).symm.trans
      (affineSpan_pair_eq_of_mem_of_mem_of_ne (Finset.mem_filter.mp hx₂).2 (Finset.mem_filter.mp hy₂).2 hxy))
  have hsub : K.biUnion fib ⊆ S.offDiag := fun pq hpq => by
    obtain ⟨L, _, hpqL⟩ := Finset.mem_biUnion.mp hpq; obtain ⟨hx, hy, hxy⟩ := Finset.mem_offDiag.mp hpqL
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hy).1, hxy⟩
  exact (Finset.card_biUnion hdisj).symm.trans_le (Finset.card_le_card hsub)

private lemma secant_witness_of_mem {S W U : Finset ℝ²} {q r s : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hUW : U ⊆ W) (hWS : W ⊆ S) (hqL : q ∉ L) (hrL : r ∉ L) (hsL : s ∉ L)
    (hL4 : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (h2 : 2 ≤ (W.filter (fun p => p ∈ L)).card) (hU : (U.filter (fun p => p ∈ L)).Nonempty) :
    (W.filter (fun p => p ∈ L)).card ≤ 4 ∧
    ∃ u ∈ U, ∃ v ∈ W, u ≠ v ∧ L = line[ℝ, u, v] ∧ ∀ z ∈ ({q, r, s} : Finset ℝ²), line[ℝ, z, u] ≠ line[ℝ, z, v] := by
  have hle4 := (Finset.card_le_card (Finset.filter_subset_filter _ hWS)).trans_eq (OMA.R_Erdos101_erdos_101_R1.four_points hL4)
  obtain ⟨u, hu⟩ := hU; obtain ⟨huU, huL⟩ := Finset.mem_filter.mp hu
  have huWL : u ∈ W.filter (fun p => p ∈ L) := Finset.mem_filter.mpr ⟨hUW huU, huL⟩
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem huWL]; omega : 0 < ((W.filter (fun p => p ∈ L)).erase u).card)
  obtain ⟨hvu, hvWL⟩ := Finset.mem_erase.mp hv; obtain ⟨hvW, hvL⟩ := Finset.mem_filter.mp hvWL
  have hLuv := (OMA.R_Erdos101_erdos_101_R1.line_through hL4 huL hvL hvu.symm).symm
  refine ⟨hle4, u, huU, v, hvW, hvu.symm, hLuv, fun z hz heq => ?_⟩
  have hznot : z ∉ L := by simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
  have hzeq := affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ z u)
    (by rw [heq]; exact right_mem_affineSpan_pair ℝ z v) hvu.symm
  exact hznot (by rw [hLuv, hzeq]; exact left_mem_affineSpan_pair ℝ z u)

private lemma web_symm {W : Finset ℝ²} {q r s : ℝ²}
    (hd12 : Disjoint (W.image (fun p => line[ℝ, q, p])) (W.image (fun p => line[ℝ, r, p])))
    (hd23 : Disjoint (W.image (fun p => line[ℝ, r, p])) (W.image (fun p => line[ℝ, s, p])))
    (hd31 : Disjoint (W.image (fun p => line[ℝ, s, p])) (W.image (fun p => line[ℝ, q, p])))
    (hW12 : W.card ≤ (W.image (fun p => line[ℝ, q, p])).card * (W.image (fun p => line[ℝ, r, p])).card)
    (hW23 : W.card ≤ (W.image (fun p => line[ℝ, r, p])).card * (W.image (fun p => line[ℝ, s, p])).card)
    (hW31 : W.card ≤ (W.image (fun p => line[ℝ, s, p])).card * (W.image (fun p => line[ℝ, q, p])).card) :
    ∀ x ∈ ({q, r, s} : Finset ℝ²), ∀ y ∈ ({q, r, s} : Finset ℝ²), x ≠ y →
      Disjoint (W.image (fun p => line[ℝ, x, p])) (W.image (fun p => line[ℝ, y, p])) ∧
      W.card ≤ (W.image (fun p => line[ℝ, x, p])).card * (W.image (fun p => line[ℝ, y, p])).card := by
  intro x hx y hy hne; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  exacts [False.elim (hne rfl), ⟨hd12, hW12⟩, ⟨hd31.symm, by rw [mul_comm]; exact hW31⟩,
    ⟨hd12.symm, by rw [mul_comm]; exact hW12⟩, False.elim (hne rfl), ⟨hd23, hW23⟩,
    ⟨hd31, hW31⟩, ⟨hd23.symm, by rw [mul_comm]; exact hW23⟩, False.elim (hne rfl)]

private lemma web_dichotomy {S W : Finset ℝ²} {q r s : ℝ²} {η : ℝ}
    (hη : 0 < η) (hS20 : 20 / η ≤ (S.card : ℝ)) (hWS : W ⊆ S) (hW2η : 2 * η * (S.card : ℝ) < (W.card : ℝ))
    (hWside : ∀ p ∈ W, p ∉ line[ℝ, q, r] ∧ p ∉ line[ℝ, r, s] ∧ p ∉ line[ℝ, s, q])
    (hWdeg : ∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * (S.card : ℝ) ≤ (A.card : ℝ) ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    let n : ℝ := S.card; let rich := linesWithPointsFor 4 (S : Set ℝ²)
    let V : Finset ℝ² := {q, r, s}; let E := S \ (W ∪ V)
    let NF := fun L : AffineSubspace ℝ ℝ² => (∀ z ∈ V, z ∉ L) ∧ L ∈ rich
    (∃ U : Finset ℝ², ∃ B2 : Finset (AffineSubspace ℝ ℝ²), U ⊆ W ∧ η * n < (U.card : ℝ) ∧
      (η ^ 2 / 16) * n ^ 2 < (B2.card : ℝ) ∧ 12 * B2.card ≤ S.card * (S.card - 1) ∧
      (∀ p ∈ S, 3 * (B2.filter (fun L => p ∈ L)).card ≤ S.card - 1) ∧
      (∀ p ∈ U, (η / 4) * n ≤ ((B2.filter (fun L => p ∈ L)).card : ℝ)) ∧
      (∀ L ∈ B2, NF L ∧ (∀ x ∈ L, ∀ y ∈ L, x ≠ y → x 0 ≠ y 0 ∧ x 1 ≠ y 1) ∧
        2 ≤ (W.filter (fun p => p ∈ L)).card ∧ (W.filter (fun p => p ∈ L)).card ≤ 4 ∧
        ∃ u ∈ U, ∃ v ∈ W, u ≠ v ∧ L = line[ℝ, u, v] ∧ ∀ z ∈ V, line[ℝ, z, u] ≠ line[ℝ, z, v])) ∨
    (3 * η ^ 2 < (1 - 2 * η) ^ 2 ∧
      ∃ U : Finset ℝ², ∃ B1 : Finset (AffineSubspace ℝ ℝ²), U ⊆ W ∧ η * n < (U.card : ℝ) ∧
      (η ^ 2 / 2) * n ^ 2 < (B1.card : ℝ) ∧ 6 * B1.card ≤ E.card * (E.card - 1) ∧
      (∀ p ∈ U, (η / 2) * n ≤ ((B1.filter (fun L => p ∈ L)).card : ℝ) ∧ 3 * (B1.filter (fun L => p ∈ L)).card ≤ E.card) ∧
      (∀ L ∈ B1, NF L ∧ (∀ x ∈ L, ∀ y ∈ L, x ≠ y → x 0 ≠ y 0 ∧ x 1 ≠ y 1) ∧
        (U.filter (fun p => p ∈ L)).card = 1 ∧ (W.filter (fun p => p ∈ L)).card = 1 ∧ (E.filter (fun p => p ∈ L)).card = 3)) := by
  intro n rich V E NF
  have hSpos : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le (div_pos (by norm_num) hη) hS20
  have h20 : (20 : ℝ) ≤ (S.card : ℝ) * η := (div_le_iff₀ hη).mp hS20
  let All4 := (OMA.R_Erdos101_erdos_101_R1.four_lines_finite S).toFinset
  let Bobl := All4.filter (fun L => q ∉ L ∧ r ∉ L ∧ s ∉ L ∧ ∀ x ∈ L, ∀ y ∈ L, x ≠ y → x 0 ≠ y 0 ∧ x 1 ≠ y 1)
  let Bsec := Bobl.filter (fun L => 2 ≤ (W.filter (fun p => p ∈ L)).card)
  let Btan := Bobl.filter (fun L => (W.filter (fun p => p ∈ L)).card = 1)
  let Wsec := W.filter (fun p => (η / 4) * (S.card : ℝ) ≤ ((Bsec.filter (fun L => p ∈ L)).card : ℝ))
  let Wtan := W.filter (fun p => (η / 2) * (S.card : ℝ) ≤ ((Btan.filter (fun L => p ∈ L)).card : ℝ))
  have hWcov : W ⊆ Wsec ∪ Wtan := by
    intro p hp; obtain ⟨A, hAc, hA⟩ := hWdeg p hp; obtain ⟨h1, h2, h3⟩ := hWside p hp
    have hdeg_obl := oblique_star_deg h20 h1 h2 h3 hAc hA
    have hlcov : Bobl.filter (fun L => p ∈ L) ⊆ Bsec.filter (fun L => p ∈ L) ∪ Btan.filter (fun L => p ∈ L) := by
      intro L hL; obtain ⟨hLb, hpL⟩ := Finset.mem_filter.mp hL
      have hge1 : 1 ≤ (W.filter (fun x => x ∈ L)).card := Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpL⟩⟩
      rcases (show (W.filter (fun x => x ∈ L)).card = 1 ∨ 2 ≤ (W.filter (fun x => x ∈ L)).card by omega) with c1 | c2
      exacts [Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hLb, c1⟩, hpL⟩),
        Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hLb, c2⟩, hpL⟩)]
    have hlsum : ((Bobl.filter (fun L => p ∈ L)).card : ℝ) ≤
        ((Bsec.filter (fun L => p ∈ L)).card : ℝ) + ((Btan.filter (fun L => p ∈ L)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hlcov).trans (Finset.card_union_le _ _)
    by_cases hs : (η / 4) * (S.card : ℝ) ≤ ((Bsec.filter (fun L => p ∈ L)).card : ℝ)
    exacts [Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hs⟩),
      Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, by linarith⟩)]
  have hWsum : (W.card : ℝ) ≤ (Wsec.card : ℝ) + (Wtan.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hWcov).trans (Finset.card_union_le Wsec Wtan)
  by_cases hsec_gt : η * (S.card : ℝ) < (Wsec.card : ℝ)
  · left
    let B2 := Bsec.filter (fun L => (Wsec.filter (fun p => p ∈ L)).Nonempty)
    have hWsecW : Wsec ⊆ W := Finset.filter_subset _ _
    have hB2_star : ∀ p ∈ Wsec, B2.filter (fun L => p ∈ L) = Bsec.filter (fun L => p ∈ L) := by
      intro p hp; ext L; simp only [B2, Finset.mem_filter]
      exact ⟨fun ⟨⟨hLs, _⟩, hpL⟩ => ⟨hLs, hpL⟩, fun ⟨hLs, hpL⟩ => ⟨⟨hLs, ⟨p, Finset.mem_filter.mpr ⟨hp, hpL⟩⟩⟩, hpL⟩⟩
    have hUdeg : ∀ p ∈ Wsec, (η / 4) * (S.card : ℝ) ≤ ((B2.filter (fun L => p ∈ L)).card : ℝ) := by
      intro p hp; rw [hB2_star p hp]; exact (Finset.mem_filter.mp hp).2
    have hB2_rich : ∀ L ∈ B2, L ∈ rich := fun L hL => (OMA.R_Erdos101_erdos_101_R1.four_lines_finite S).mem_toFinset.mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).1).1
    have h4B2 : ∑ p ∈ Wsec, (B2.filter (fun L => p ∈ L)).card ≤ 4 * B2.card :=
      calc ∑ p ∈ Wsec, (B2.filter (fun L => p ∈ L)).card
          = ∑ L ∈ B2, (Wsec.filter (fun p => p ∈ L)).card :=
              Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
                (fun (p : ℝ²) (L : AffineSubspace ℝ ℝ²) => p ∈ L)
        _ ≤ ∑ _L ∈ B2, 4 := Finset.sum_le_sum fun L hL =>
              (Finset.card_le_card (Finset.filter_subset_filter _ (hWsecW.trans hWS))).trans_eq
                (OMA.R_Erdos101_erdos_101_R1.four_points (hB2_rich L hL))
        _ = 4 * B2.card := by simp [mul_comm]
    have h4B2R : (∑ p ∈ Wsec, ((B2.filter (fun L => p ∈ L)).card : ℝ)) ≤ 4 * (B2.card : ℝ) := by exact_mod_cast h4B2
    have hlowR : (Wsec.card : ℝ) * ((η / 4) * (S.card : ℝ)) ≤ ∑ p ∈ Wsec, ((B2.filter (fun L => p ∈ L)).card : ℝ) := by
      calc (Wsec.card : ℝ) * ((η / 4) * (S.card : ℝ)) = ∑ _p ∈ Wsec, (η / 4) * (S.card : ℝ) := by simp
        _ ≤ ∑ p ∈ Wsec, ((B2.filter (fun L => p ∈ L)).card : ℝ) := Finset.sum_le_sum hUdeg
    have hstrict := mul_lt_mul_of_pos_right hsec_gt (mul_pos (show 0 < η / 4 by positivity) hSpos)
    have hB2_quad : (η ^ 2 / 16) * (S.card : ℝ) ^ 2 < (B2.card : ℝ) := by
      linarith [show (η * (S.card : ℝ)) * ((η / 4) * (S.card : ℝ)) = (η ^ 2 / 4) * (S.card : ℝ) ^ 2 by ring]
    refine ⟨Wsec, B2, hWsecW, hsec_gt, hB2_quad, OMA.R_Erdos101_erdos_101_R1.pair_bound hB2_rich,
      fun p hp => OMA.R_Erdos101_erdos_101_R1.pencil_bound hB2_rich hp, hUdeg, fun L hL => ?_⟩
    obtain ⟨hLs, hUne⟩ := Finset.mem_filter.mp hL; obtain ⟨hLb, h2W⟩ := Finset.mem_filter.mp hLs
    obtain ⟨hLall, hqL, hrL, hsL, hobl⟩ := Finset.mem_filter.mp hLb
    have hL4 : L ∈ rich := (OMA.R_Erdos101_erdos_101_R1.four_lines_finite S).mem_toFinset.mp hLall
    have hNF : NF L := ⟨fun z hz => by
      simp only [V, Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption, hL4⟩
    obtain ⟨hle4, hsecw⟩ := secant_witness_of_mem hWsecW hWS hqL hrL hsL hL4 h2W hUne
    exact ⟨hNF, hobl, h2W, hle4, hsecw⟩
  · right
    have htan_gt : η * (S.card : ℝ) < (Wtan.card : ℝ) := by linarith
    let B1 := Btan.filter (fun L => (Wtan.filter (fun p => p ∈ L)).Nonempty)
    have hWtanW : Wtan ⊆ W := Finset.filter_subset _ _
    have hB1_star : ∀ p ∈ Wtan, B1.filter (fun L => p ∈ L) = Btan.filter (fun L => p ∈ L) := by
      intro p hp; ext L; simp only [B1, Finset.mem_filter]
      exact ⟨fun ⟨⟨hLt, _⟩, hpL⟩ => ⟨hLt, hpL⟩, fun ⟨hLt, hpL⟩ => ⟨⟨hLt, ⟨p, Finset.mem_filter.mpr ⟨hp, hpL⟩⟩⟩, hpL⟩⟩
    have hUdeg1 : ∀ p ∈ Wtan, (η / 2) * (S.card : ℝ) ≤ ((B1.filter (fun L => p ∈ L)).card : ℝ) := by
      intro p hp; rw [hB1_star p hp]; exact (Finset.mem_filter.mp hp).2
    have hB1_rich : ∀ L ∈ B1, L ∈ rich := fun L hL => (OMA.R_Erdos101_erdos_101_R1.four_lines_finite S).mem_toFinset.mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).1).1
    have hU1 : ∀ L ∈ B1, (Wtan.filter (fun p => p ∈ L)).card = 1 := fun L hL => by
      obtain ⟨hLt, hUne⟩ := Finset.mem_filter.mp hL
      have hle := (Finset.card_le_card (Finset.filter_subset_filter _ hWtanW)).trans_eq (Finset.mem_filter.mp hLt).2
      have hge := Finset.card_pos.mpr hUne; omega
    have hE3 : ∀ L ∈ B1, (E.filter (fun p => p ∈ L)).card = 3 := fun L hL => by
      obtain ⟨hLt, _⟩ := Finset.mem_filter.mp hL; obtain ⟨hLb, hW1⟩ := Finset.mem_filter.mp hLt
      obtain ⟨_, hqL, hrL, hsL, _⟩ := Finset.mem_filter.mp hLb
      let WL := W.filter (fun p => p ∈ L); let EL := E.filter (fun p => p ∈ L)
      have hdisj : Disjoint WL EL := Finset.disjoint_left.mpr fun x hxW hxE =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxE).1).2 (Finset.mem_union_left _ (Finset.mem_filter.mp hxW).1)
      have hunion : WL ∪ EL = S.filter (fun p => p ∈ L) := by
        ext x; simp only [WL, EL, E, V, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
          Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun h => ?_, fun ⟨hxS, hxL⟩ => ?_⟩
        · rcases h with ⟨hxW, hxL⟩ | ⟨⟨hxS, _⟩, hxL⟩; exacts [⟨hWS hxW, hxL⟩, ⟨hxS, hxL⟩]
        · by_cases hxW : x ∈ W
          · exact Or.inl ⟨hxW, hxL⟩
          · refine Or.inr ⟨⟨hxS, fun h => ?_⟩, hxL⟩
            rcases h with hW' | rfl | rfl | rfl; exacts [hxW hW', hqL hxL, hrL hxL, hsL hxL]
      have hc := Finset.card_union_of_disjoint hdisj
      rw [hunion, OMA.R_Erdos101_erdos_101_R1.four_points (hB1_rich L hL)] at hc
      dsimp only [WL, EL] at hc; rw [hW1] at hc; omega
    have hinc : ∑ p ∈ Wtan, (B1.filter (fun L => p ∈ L)).card = B1.card :=
      calc ∑ p ∈ Wtan, (B1.filter (fun L => p ∈ L)).card
          = ∑ L ∈ B1, (Wtan.filter (fun p => p ∈ L)).card :=
              Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
                (fun (p : ℝ²) (L : AffineSubspace ℝ ℝ²) => p ∈ L)
        _ = ∑ _L ∈ B1, 1 := Finset.sum_congr rfl hU1
        _ = B1.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    have hincR : (∑ p ∈ Wtan, ((B1.filter (fun L => p ∈ L)).card : ℝ)) = (B1.card : ℝ) := by exact_mod_cast hinc
    have hsum_ge : (Wtan.card : ℝ) * ((η / 2) * (S.card : ℝ)) ≤ (B1.card : ℝ) := by
      calc (Wtan.card : ℝ) * ((η / 2) * (S.card : ℝ)) = ∑ _p ∈ Wtan, (η / 2) * (S.card : ℝ) := by simp
        _ ≤ ∑ p ∈ Wtan, ((B1.filter (fun L => p ∈ L)).card : ℝ) := Finset.sum_le_sum hUdeg1
        _ = (B1.card : ℝ) := hincR
    have hstrict := mul_lt_mul_of_pos_right htan_gt (mul_pos (half_pos hη) hSpos)
    have hB1_quad : (η ^ 2 / 2) * (S.card : ℝ) ^ 2 < (B1.card : ℝ) := by
      linarith [show (η * (S.card : ℝ)) * ((η / 2) * (S.card : ℝ)) = (η ^ 2 / 2) * (S.card : ℝ) ^ 2 by ring]
    have hspanB1 : ∀ L ∈ B1, ∃ a b : ℝ², L = line[ℝ, a, b] := fun L hL => by
      obtain ⟨⟨a, _, b, _, _, hLeq⟩, _⟩ := hB1_rich L hL; exact ⟨a, b, hLeq.symm⟩
    have h6L : ∀ L ∈ B1, (E.filter (fun p => p ∈ L)).offDiag.card = 6 := fun L hL => by
      rw [Finset.offDiag_card, hE3 L hL]
    have h6B1 : 6 * B1.card ≤ E.card * (E.card - 1) := by
      calc 6 * B1.card = ∑ L ∈ B1, (E.filter (fun p => p ∈ L)).offDiag.card := by
              rw [Finset.sum_congr rfl h6L, Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ E.offDiag.card := sum_offDiag_on_lines_le hspanB1
        _ = E.card * (E.card - 1) := by rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
    have hE_pen : ∀ p ∈ Wtan, 3 * (B1.filter (fun L => p ∈ L)).card ≤ E.card := fun p hp => by
      let pen := B1.filter (fun L => p ∈ L); let oth := fun L : AffineSubspace ℝ ℝ² => E.filter (fun x => x ∈ L)
      have hpW : p ∈ W := hWtanW hp
      have hdisj : (pen : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint oth := by
        intro L₁ hL₁ L₂ hL₂ hne; obtain ⟨h₁, hp₁⟩ := Finset.mem_filter.mp hL₁; obtain ⟨h₂, hp₂⟩ := Finset.mem_filter.mp hL₂
        apply Finset.disjoint_left.mpr; intro x hx₁ hx₂; obtain ⟨hxE, hxL₁⟩ := Finset.mem_filter.mp hx₁
        have hpx : p ≠ x := fun e => (Finset.mem_sdiff.mp hxE).2 (Finset.mem_union_left _ (e ▸ hpW))
        exact hne ((OMA.R_Erdos101_erdos_101_R1.line_through (hB1_rich L₁ h₁) hp₁ hxL₁ hpx).symm.trans
          (OMA.R_Erdos101_erdos_101_R1.line_through (hB1_rich L₂ h₂) hp₂ (Finset.mem_filter.mp hx₂).2 hpx))
      have hsub : pen.biUnion oth ⊆ E := fun x hx => by
        obtain ⟨_, _, hxL⟩ := Finset.mem_biUnion.mp hx; exact (Finset.mem_filter.mp hxL).1
      have h3pen : ∀ L ∈ pen, (oth L).card = 3 := fun L hL => hE3 L (Finset.mem_filter.mp hL).1
      calc 3 * pen.card = ∑ L ∈ pen, (oth L).card := by
              rw [Finset.sum_congr rfl h3pen, Finset.sum_const, smul_eq_mul, mul_comm]
        _ = (pen.biUnion oth).card := (Finset.card_biUnion hdisj).symm
        _ ≤ E.card := Finset.card_le_card hsub
    have hE_le : E.card ≤ (S \ W).card := Finset.card_le_card fun x hx =>
      Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, fun hxW => (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ hxW)⟩
    have h6R : 6 * (B1.card : ℝ) ≤ ((S \ W).card : ℝ) ^ 2 := by
      exact_mod_cast (by rw [sq]; exact h6B1.trans ((Nat.mul_le_mul_left E.card (Nat.sub_le E.card 1)).trans
        (Nat.mul_le_mul hE_le hE_le)) : 6 * B1.card ≤ (S \ W).card ^ 2)
    have hpart : ((S \ W).card : ℝ) + (W.card : ℝ) = (S.card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hWS
    have hSW_lt : ((S \ W).card : ℝ) < (1 - 2 * η) * (S.card : ℝ) := by linarith
    have hsq : ((S \ W).card : ℝ) ^ 2 < ((1 - 2 * η) * (S.card : ℝ)) ^ 2 := by
      apply sq_lt_sq' _ hSW_lt; linarith [Nat.cast_nonneg (α := ℝ) (S \ W).card]
    have hcut : 3 * η ^ 2 < (1 - 2 * η) ^ 2 := by
      apply (mul_lt_mul_iff_left₀ (sq_pos_of_pos hSpos)).mp
      calc 3 * η ^ 2 * (S.card : ℝ) ^ 2 = 6 * ((η ^ 2 / 2) * (S.card : ℝ) ^ 2) := by ring
        _ < 6 * (B1.card : ℝ) := by linarith
        _ ≤ ((S \ W).card : ℝ) ^ 2 := h6R
        _ < ((1 - 2 * η) * (S.card : ℝ)) ^ 2 := hsq
        _ = (1 - 2 * η) ^ 2 * (S.card : ℝ) ^ 2 := by ring
    refine ⟨hcut, Wtan, B1, hWtanW, htan_gt, hB1_quad, h6B1,
      fun p hp => ⟨hUdeg1 p hp, hE_pen p hp⟩, fun L hL => ?_⟩
    obtain ⟨hLt, _⟩ := Finset.mem_filter.mp hL; obtain ⟨hLb, h1W⟩ := Finset.mem_filter.mp hLt
    obtain ⟨_, hqL, hrL, hsL, hobl⟩ := Finset.mem_filter.mp hLb
    have hNF : NF L := ⟨fun z hz => by
      simp only [V, Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption,
      hB1_rich L hL⟩
    exact ⟨hNF, hobl, hU1 L hL, h1W, hE3 L hL⟩

/-- Oblique non-focal `W`-secant rich web `B2` at quadratic density `η ^ 2 / 16` on `U ⊆ W` (`η * |S| < |U|`),
with three-web secant transversality alongside the positive-slope family `Adir`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 3 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ S W U : Finset ℝ², N ≤ S.card → U ⊆ W → W ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
  let n : ℝ := S.card; let rich := linesWithPointsFor 4 (S : Set ℝ²)
  let cnt := fun (X : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) => (X.filter (fun p => p ∈ L)).card
  let deg := fun (B : Finset (AffineSubspace ℝ ℝ²)) (p : ℝ²) => (B.filter (fun L => p ∈ L)).card
  η * n < U.card → 2 * η * n < W.card → 3 * W.card ≤ 2 * (S.card - 1) →
  ∀ q r s : ℝ², q ∈ S → r ∈ S → s ∈ S → ¬ Collinear ℝ ({q, r, s} : Set ℝ²) →
  let V : Finset ℝ² := {q, r, s}
  let P := fun x : ℝ² => W.image (fun p => line[ℝ, x, p])
  let NF := fun L : AffineSubspace ℝ ℝ² => (∀ z ∈ V, z ∉ L) ∧ L ∈ rich
  (∀ p ∈ W, p ∉ line[ℝ, q, r] ∧ p ∉ line[ℝ, r, s] ∧ p ∉ line[ℝ, s, q] ∧ ∀ z ∈ V, line[ℝ, z, p] ∈ rich) →
  (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * n ≤ A.card ∧ ∀ L ∈ A, p ∈ L ∧ L ∈ rich) →
  (∀ x ∈ V, ∀ y ∈ V, x ≠ y → Disjoint (P x) (P y) ∧ W.card ≤ (P x).card * (P y).card) →
  (∀ z ∈ V, η * n ≤ (P z).card ∧ 3 * (P z).card ≤ S.card - 1) →
  2 * (P q).card < W.card → W.card ≤ 3 * (P q).card → (∃ L ∈ P q, 3 ≤ cnt W L) → W.card ≤ 2 * (P r).card →
  ∀ Adir B2 : Finset (AffineSubspace ℝ ℝ²), (3 * η ^ 2 / 64) * n ^ 2 ≤ Adir.card →
  (∀ p ∈ S, 3 * deg Adir p ≤ S.card - 1) →
  (∀ L ∈ Adir, NF L ∧ ∀ x ∈ L, ∀ y ∈ L, x ≠ y → 0 < (x 0 - y 0) * (x 1 - y 1)) →
  (η ^ 2 / 16) * n ^ 2 < B2.card → 12 * B2.card ≤ S.card * (S.card - 1) →
  (∀ p ∈ S, 3 * deg B2 p ≤ S.card - 1) → (∀ p ∈ U, (η / 4) * n ≤ deg B2 p) →
  (∀ L ∈ B2, NF L ∧ (∀ x ∈ L, ∀ y ∈ L, x ≠ y → x 0 ≠ y 0 ∧ x 1 ≠ y 1) ∧ 2 ≤ cnt W L ∧ cnt W L ≤ 4 ∧
    ∃ u ∈ U, ∃ v ∈ W, u ≠ v ∧ L = line[ℝ, u, v] ∧ ∀ z ∈ V, line[ℝ, z, u] ≠ line[ℝ, z, v]) →
  ∀ t : ℝ, (∀ p ∈ S, ∀ b ∈ S, p 0 + t * p 1 = b 0 + t * b 1 → p = b) →
  ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
    c * n ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

/-- Oblique non-focal `W`-tangent / external-triple web `B1` at quadratic density `η ^ 2 / 2` on `U ⊆ W`
under the strict density cutoff `3 * η ^ 2 < (1 - 2 * η) ^ 2`, with `6 * |B1| ≤ |E| * (|E| - 1)`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 3 → 3 * η ^ 2 < (1 - 2 * η) ^ 2 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ S W U : Finset ℝ², N ≤ S.card → U ⊆ W → W ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
  let n : ℝ := S.card; let rich := linesWithPointsFor 4 (S : Set ℝ²)
  let cnt := fun (X : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) => (X.filter (fun p => p ∈ L)).card
  let deg := fun (B : Finset (AffineSubspace ℝ ℝ²)) (p : ℝ²) => (B.filter (fun L => p ∈ L)).card
  η * n < U.card → 2 * η * n < W.card → 3 * W.card ≤ 2 * (S.card - 1) →
  ∀ q r s : ℝ², q ∈ S → r ∈ S → s ∈ S → ¬ Collinear ℝ ({q, r, s} : Set ℝ²) →
  let V : Finset ℝ² := {q, r, s}; let E := S \ (W ∪ V)
  let P := fun x : ℝ² => W.image (fun p => line[ℝ, x, p])
  let NF := fun L : AffineSubspace ℝ ℝ² => (∀ z ∈ V, z ∉ L) ∧ L ∈ rich
  (∀ p ∈ W, p ∉ line[ℝ, q, r] ∧ p ∉ line[ℝ, r, s] ∧ p ∉ line[ℝ, s, q] ∧ ∀ z ∈ V, line[ℝ, z, p] ∈ rich) →
  (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * n ≤ A.card ∧ ∀ L ∈ A, p ∈ L ∧ L ∈ rich) →
  (∀ x ∈ V, ∀ y ∈ V, x ≠ y → Disjoint (P x) (P y) ∧ W.card ≤ (P x).card * (P y).card) →
  (∀ z ∈ V, η * n ≤ (P z).card ∧ 3 * (P z).card ≤ S.card - 1) →
  2 * (P q).card < W.card → W.card ≤ 3 * (P q).card → (∃ L ∈ P q, 3 ≤ cnt W L) → W.card ≤ 2 * (P r).card →
  ∀ Adir B1 : Finset (AffineSubspace ℝ ℝ²), (3 * η ^ 2 / 64) * n ^ 2 ≤ Adir.card →
  (∀ p ∈ S, 3 * deg Adir p ≤ S.card - 1) →
  (∀ L ∈ Adir, NF L ∧ ∀ x ∈ L, ∀ y ∈ L, x ≠ y → 0 < (x 0 - y 0) * (x 1 - y 1)) →
  (η ^ 2 / 2) * n ^ 2 < B1.card → 6 * B1.card ≤ E.card * (E.card - 1) →
  (∀ p ∈ U, (η / 2) * n ≤ deg B1 p ∧ 3 * deg B1 p ≤ E.card) →
  (∀ L ∈ B1, NF L ∧ (∀ x ∈ L, ∀ y ∈ L, x ≠ y → x 0 ≠ y 0 ∧ x 1 ≠ y 1) ∧
    cnt U L = 1 ∧ cnt W L = 1 ∧ cnt E L = 3) →
  ∀ t : ℝ, (∀ p ∈ S, ∀ b ∈ S, p 0 + t * p 1 = b 0 + t * b 1 → p = b) →
  ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
    c * n ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R2_H1_R1.H1 := by
  intro h1 h2 η hη hη3
  obtain ⟨d₁, c₁, hc₁, N₁, hN₁⟩ := h1 η hη hη3
  by_cases hcut : 3 * η ^ 2 < (1 - 2 * η) ^ 2
  · obtain ⟨d₂, c₂, hc₂, N₂, hN₂⟩ := h2 η hη hη3 hcut
    refine ⟨max d₁ d₂, min c₁ c₂, lt_min hc₁ hc₂, max (max N₁ N₂) (Nat.ceil (20 / η) + 1), ?_⟩
    intro S W hS hWS h5 _ q r s hq hr hs hnc hWlines hWdeg P1 P2 P3
      hd12 hd23 hd31 hP1c hP2c hP3c h3P1 h3P2 h3P3 hW12 hW23 hW31 h2P1 h3P1W hL3 h2P2 _
      A0 Adir hAdirA0 hA0 _ _ hAdir_quad hslope t ht
    have hN1S : N₁ ≤ S.card := le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ _)) hS
    have hN2S : N₂ ≤ S.card := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ _)) hS
    have hS20 : 20 / η ≤ (S.card : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (Nat.le_of_succ_le (le_trans (le_max_right _ _) hS)))
    have h2P1R : (2 : ℝ) * (P1.card : ℝ) < (W.card : ℝ) := by exact_mod_cast h2P1
    have hW2η : 2 * η * (S.card : ℝ) < (W.card : ℝ) := by linarith
    have h3W : 3 * W.card ≤ 2 * (S.card - 1) := by omega
    have hWweb : ∀ p ∈ W, p ∉ line[ℝ, q, r] ∧ p ∉ line[ℝ, r, s] ∧ p ∉ line[ℝ, s, q] ∧
        ∀ z ∈ ({q, r, s} : Finset ℝ²), line[ℝ, z, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) := fun p hp => by
      obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hWlines p hp; refine ⟨w1, w2, w3, fun z hz => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl; exacts [w4, w5, w6]
    have hVz : ∀ z ∈ ({q, r, s} : Finset ℝ²),
        η * (S.card : ℝ) ≤ ((W.image (fun p => line[ℝ, z, p])).card : ℝ) ∧
        3 * (W.image (fun p => line[ℝ, z, p])).card ≤ S.card - 1 := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl; exacts [⟨hP1c, h3P1⟩, ⟨hP2c, h3P2⟩, ⟨hP3c, h3P3⟩]
    have hAdir_pen : ∀ p ∈ S, 3 * (Adir.filter (fun L => p ∈ L)).card ≤ S.card - 1 :=
      fun p hp => OMA.R_Erdos101_erdos_101_R1.pencil_bound (fun L hL => (hA0 L (hAdirA0 hL)).2.2.2) hp
    have hAdir_prop : ∀ L ∈ Adir,
        ((∀ z ∈ ({q, r, s} : Finset ℝ²), z ∉ L) ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
        ∀ x ∈ L, ∀ y ∈ L, x ≠ y → 0 < (x 0 - y 0) * (x 1 - y 1) := fun L hL => by
      obtain ⟨hqL, hrL, hsL, hL4⟩ := hA0 L (hAdirA0 hL)
      refine ⟨⟨fun z hz => ?_, hL4⟩, fun x hx y hy hxy => by simpa only [one_mul] using hslope L hL x hx y hy hxy⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
    rcases web_dichotomy hη hS20 hWS hW2η
        (fun p hp => ⟨(hWlines p hp).1, (hWlines p hp).2.1, (hWlines p hp).2.2.1⟩) hWdeg with
      ⟨U, B2, hUW, hUgt, hB2q, h12B2, hB2pen, hB2deg, hB2L⟩ | ⟨_, U, B1, hUW, hUgt, hB1q, h6B1, hB1deg, hB1L⟩
    · obtain ⟨F, hF0, hFd, hFc⟩ :=
        hN₁ S W U hN1S hUW hWS h5 hUgt hW2η h3W q r s hq hr hs hnc hWweb hWdeg
          (web_symm hd12 hd23 hd31 hW12 hW23 hW31) hVz h2P1 h3P1W hL3 h2P2
          Adir B2 hAdir_quad hAdir_pen hAdir_prop hB2q h12B2 hB2pen hB2deg hB2L t ht
      exact ⟨F, hF0, hFd.trans (le_max_left d₁ d₂),
        (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) (Nat.cast_nonneg _)).trans hFc⟩
    · obtain ⟨F, hF0, hFd, hFc⟩ :=
        hN₂ S W U hN2S hUW hWS h5 hUgt hW2η h3W q r s hq hr hs hnc hWweb hWdeg
          (web_symm hd12 hd23 hd31 hW12 hW23 hW31) hVz h2P1 h3P1W hL3 h2P2
          Adir B1 hAdir_quad hAdir_pen hAdir_prop hB1q h6B1 hB1deg hB1L t ht
      exact ⟨F, hF0, hFd.trans (le_max_right d₁ d₂),
        (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) (Nat.cast_nonneg _)).trans hFc⟩
  · refine ⟨d₁, c₁, hc₁, max N₁ (Nat.ceil (20 / η) + 1), ?_⟩
    intro S W hS hWS h5 _ q r s hq hr hs hnc hWlines hWdeg P1 P2 P3
      hd12 hd23 hd31 hP1c hP2c hP3c h3P1 h3P2 h3P3 hW12 hW23 hW31 h2P1 h3P1W hL3 h2P2 _
      A0 Adir hAdirA0 hA0 _ _ hAdir_quad hslope t ht
    have hN1S : N₁ ≤ S.card := le_trans (le_max_left _ _) hS
    have hS20 : 20 / η ≤ (S.card : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (Nat.le_of_succ_le (le_trans (le_max_right _ _) hS)))
    have h2P1R : (2 : ℝ) * (P1.card : ℝ) < (W.card : ℝ) := by exact_mod_cast h2P1
    have hW2η : 2 * η * (S.card : ℝ) < (W.card : ℝ) := by linarith
    have h3W : 3 * W.card ≤ 2 * (S.card - 1) := by omega
    have hWweb : ∀ p ∈ W, p ∉ line[ℝ, q, r] ∧ p ∉ line[ℝ, r, s] ∧ p ∉ line[ℝ, s, q] ∧
        ∀ z ∈ ({q, r, s} : Finset ℝ²), line[ℝ, z, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) := fun p hp => by
      obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hWlines p hp; refine ⟨w1, w2, w3, fun z hz => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl; exacts [w4, w5, w6]
    have hVz : ∀ z ∈ ({q, r, s} : Finset ℝ²),
        η * (S.card : ℝ) ≤ ((W.image (fun p => line[ℝ, z, p])).card : ℝ) ∧
        3 * (W.image (fun p => line[ℝ, z, p])).card ≤ S.card - 1 := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl; exacts [⟨hP1c, h3P1⟩, ⟨hP2c, h3P2⟩, ⟨hP3c, h3P3⟩]
    have hAdir_pen : ∀ p ∈ S, 3 * (Adir.filter (fun L => p ∈ L)).card ≤ S.card - 1 :=
      fun p hp => OMA.R_Erdos101_erdos_101_R1.pencil_bound (fun L hL => (hA0 L (hAdirA0 hL)).2.2.2) hp
    have hAdir_prop : ∀ L ∈ Adir,
        ((∀ z ∈ ({q, r, s} : Finset ℝ²), z ∉ L) ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
        ∀ x ∈ L, ∀ y ∈ L, x ≠ y → 0 < (x 0 - y 0) * (x 1 - y 1) := fun L hL => by
      obtain ⟨hqL, hrL, hsL, hL4⟩ := hA0 L (hAdirA0 hL)
      refine ⟨⟨fun z hz => ?_, hL4⟩, fun x hx y hy hxy => by simpa only [one_mul] using hslope L hL x hx y hy hxy⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
    rcases web_dichotomy hη hS20 hWS hW2η
        (fun p hp => ⟨(hWlines p hp).1, (hWlines p hp).2.1, (hWlines p hp).2.2.1⟩) hWdeg with
      ⟨U, B2, hUW, hUgt, hB2q, h12B2, hB2pen, hB2deg, hB2L⟩ | ⟨hcut', _⟩
    · exact hN₁ S W U hN1S hUW hWS h5 hUgt hW2η h3W q r s hq hr hs hnc hWweb hWdeg
        (web_symm hd12 hd23 hd31 hW12 hW23 hW31) hVz h2P1 h3P1W hL3 h2P2
        Adir B2 hAdir_quad hAdir_pen hAdir_prop hB2q h12B2 hB2pen hB2deg hB2L t ht
    · exact False.elim (hcut hcut')

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R2_H1_R1_H1_R1
