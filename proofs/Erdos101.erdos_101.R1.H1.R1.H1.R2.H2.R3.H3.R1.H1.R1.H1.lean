import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R3_H3_R1_H1_R1
import Mathlib

/-! Each line contributes at least two pivot–point pairs, and a distinct pair determines its
line. Cauchy–Schwarz bounds the second moment of the point degrees. Removing the diagonal
then leaves enough ordered pairs of pivots with a common neighbor to apply averaging. -/

open EuclideanGeometry Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R3_H3_R1_H1_R1.H1 := by
  classical
  intro s hs
  refine ⟨2 * s ^ 2, ?_⟩
  intro n hn V Vhi hVn hsub hsparse Ghi hG hhit hthree hline
  have hnpos : 0 < n :=
    (Nat.mul_pos (by decide : 0 < 2) (pow_pos (by omega : 0 < s) 2)).trans_le hn
  let R (y x : ℝ²) : Prop := y ≠ x ∧ line[ℝ, x, y] ∈ Ghi
  let D (y : ℝ²) := Vhi.filter (R y)
  let E := ∑ y ∈ V, (D y).card
  let Q := ∑ y ∈ V, (D y).card ^ 2

  -- A line through a pivot supplies all its other points as neighbors of that pivot.
  let P := (V ×ˢ Vhi).filter (fun z => R z.1 z.2)
  have hP : P.card = E := by
    simp only [P, E, D, Finset.card_filter, Finset.sum_product]
  let S (L : AffineSubspace ℝ ℝ²) (z : ℝ² × ℝ²) : Prop := L = line[ℝ, z.2, z.1]
  have hlineDegree (L : AffineSubspace ℝ ℝ²) (hL : L ∈ Ghi) :
      2 ≤ (P.filter (S L)).card := by
    obtain ⟨x, hx, hxL⟩ := hhit L hL
    let A := V.filter (fun y => y ∈ L)
    let f : ℝ² ↪ ℝ² × ℝ² := ⟨fun y => (y, x), fun _ _ h => congrArg Prod.fst h⟩
    have hxA : x ∈ A := Finset.mem_filter.mpr ⟨hsub hx, hxL⟩
    have hcard : 2 ≤ (A.erase x).card := by
      have h := Finset.card_erase_add_one hxA
      have h' : 3 ≤ A.card := hthree L hL
      omega
    have hmap : (A.erase x).map f ⊆ P.filter (S L) := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨hyx, hyA⟩ := Finset.mem_erase.mp hy
      obtain ⟨hyV, hyL⟩ := Finset.mem_filter.mp hyA
      have heq : line[ℝ, x, y] = L := by
        obtain ⟨a, b, rfl⟩ := hline L hL
        exact affineSpan_pair_eq_of_mem_of_mem_of_ne hxL hyL hyx.symm
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hyV, hx⟩, hyx, heq ▸ hL⟩,
          heq.symm⟩
    have h := Finset.card_le_card hmap
    rw [Finset.card_map] at h
    exact hcard.trans h
  have hElo : 2 * Ghi.card ≤ E := by
    calc
      2 * Ghi.card = ∑ _L ∈ Ghi, 2 := by simp [mul_comm]
      _ ≤ ∑ L ∈ Ghi, (P.filter (S L)).card := Finset.sum_le_sum hlineDegree
      _ = ∑ z ∈ P, (Ghi.filter (fun L => S L z)).card :=
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow S
      _ ≤ ∑ _z ∈ P, 1 := by
        apply Finset.sum_le_sum
        intro z _
        exact Finset.card_le_one.mpr fun L hL L' hL' =>
          (Finset.mem_filter.mp hL).2.trans (Finset.mem_filter.mp hL').2.symm
      _ = E := by simpa using hP
  have hEhi : 2 * E ≤ n ^ 2 := by
    calc
      2 * E = 2 * P.card := by rw [hP]
      _ ≤ 2 * (V ×ˢ Vhi).card := Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)
      _ = V.card * (2 * Vhi.card) := by rw [Finset.card_product]; ring
      _ ≤ n * n := Nat.mul_le_mul hVn (hsparse.trans hVn)
      _ = n ^ 2 := (pow_two n).symm

  -- Count triples consisting of a point and an ordered pair of distinct pivot neighbors.
  let Y (x₁ x₂ : ℝ²) := V.filter (fun y => R y x₁ ∧ R y x₂)
  let W := ∑ z ∈ Vhi.offDiag, (Y z.1 z.2).card
  have hW : W = ∑ y ∈ V, (D y).offDiag.card := by
    calc
      W = ∑ y ∈ V, (Vhi.offDiag.filter (fun z => R y z.1 ∧ R y z.2)).card :=
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (fun (z : ℝ² × ℝ²) y => R y z.1 ∧ R y z.2)
      _ = ∑ y ∈ V, (D y).offDiag.card := by
        apply Finset.sum_congr rfl
        intro y _
        congr 1
        ext z
        simp only [Finset.mem_filter, Finset.mem_offDiag, D]
        tauto
  have hQ : Q = W + E := by
    rw [hW, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.offDiag_card, pow_two]
    exact (Nat.sub_add_cancel (Nat.le_mul_self _)).symm

  have hE : 4 * n ^ 2 ≤ 3 * s * E := by
    calc
      4 * n ^ 2 = 2 * (2 * n ^ 2) := by ring
      _ ≤ 2 * (3 * s * Ghi.card) := Nat.mul_le_mul_left _ hG
      _ = 3 * s * (2 * Ghi.card) := by ring
      _ ≤ 3 * s * E := Nat.mul_le_mul_left _ hElo
  have hCS : E ^ 2 ≤ n * Q :=
    (sq_sum_le_card_mul_sum_sq (s := V) (f := fun y => (D y).card)).trans
      (Nat.mul_le_mul_right _ hVn)
  have hQlo : 16 * n ^ 3 ≤ 9 * (s ^ 2 * Q) := by
    apply Nat.le_of_mul_le_mul_right _ hnpos
    calc
      (16 * n ^ 3) * n = (4 * n ^ 2) ^ 2 := by ring
      _ ≤ (3 * s * E) ^ 2 := Nat.pow_le_pow_left hE 2
      _ = (9 * s ^ 2) * E ^ 2 := by ring
      _ ≤ (9 * s ^ 2) * (n * Q) := Nat.mul_le_mul_left _ hCS
      _ = (9 * (s ^ 2 * Q)) * n := by ring
  have hEsmall : 4 * (s ^ 2 * E) ≤ n ^ 3 := by
    calc
      4 * (s ^ 2 * E) = (2 * s ^ 2) * (2 * E) := by ring
      _ ≤ n * n ^ 2 := Nat.mul_le_mul hn hEhi
      _ = n ^ 3 := by ring

  have hpairs : ∃ z ∈ Vhi.offDiag, 6 * n ≤ s ^ 2 * (Y z.1 z.2).card := by
    by_contra! h
    have hsum : s ^ 2 * W ≤ Vhi.offDiag.card * (6 * n) := by
      simp only [W, Finset.mul_sum]
      calc
        _ ≤ ∑ _z ∈ Vhi.offDiag, 6 * n := Finset.sum_le_sum (fun z hz => (h z hz).le)
        _ = _ := by simp
    have hpairCard : 4 * Vhi.offDiag.card ≤ n ^ 2 := by
      calc
        4 * Vhi.offDiag.card ≤ 4 * (Vhi.card * Vhi.card) := by
          rw [Finset.offDiag_card]
          exact Nat.mul_le_mul_left _ (Nat.sub_le ..)
        _ = (2 * Vhi.card) ^ 2 := by ring
        _ ≤ n ^ 2 := Nat.pow_le_pow_left (hsparse.trans hVn) 2
    have hWsmall : 4 * (s ^ 2 * W) ≤ 6 * n ^ 3 := by
      calc
        _ ≤ 4 * (Vhi.offDiag.card * (6 * n)) := Nat.mul_le_mul_left _ hsum
        _ = (4 * Vhi.offDiag.card) * (6 * n) := by ring
        _ ≤ n ^ 2 * (6 * n) := Nat.mul_le_mul_right _ hpairCard
        _ = _ := by ring
    have hsplit : s ^ 2 * Q = s ^ 2 * W + s ^ 2 * E := by rw [hQ, mul_add]
    have hn3 : 0 < n ^ 3 := pow_pos hnpos _
    omega
  obtain ⟨⟨x₁, x₂⟩, hz, hY⟩ := hpairs
  obtain ⟨hx₁, hx₂, hne⟩ := Finset.mem_offDiag.mp hz
  refine ⟨x₁, hx₁, x₂, hx₂, hne, Y x₁ x₂, Finset.filter_subset _ _, hY, ?_⟩
  intro y hy
  obtain ⟨_, ⟨hy₁, hL₁⟩, hy₂, hL₂⟩ := Finset.mem_filter.mp hy
  exact ⟨hy₁, hy₂, hL₁, hL₂⟩
