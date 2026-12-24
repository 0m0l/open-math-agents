import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R2_H2_R2_H2_R1

-- Credit: @NathanNT
open Finset
open scoped Classical

-- The integer quotients telescope, so no error accumulates from rounding.
private lemma quotient_step (n q : ℕ) (hq : 0 < q) :
    n / (q + 1) ^ 2 + n / (q + 1) ≤ n / q := by
  have h : n / (q + 1) ^ 2 * (q + 1) ≤ n / (q + 1) := by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos q)).mpr
    rw [mul_assoc, ← sq]
    exact Nat.div_mul_le_self _ _
  apply (Nat.le_div_iff_mul_le hq).mpr
  rw [add_mul]
  calc
    _ ≤ n / (q + 1) + n / (q + 1) * q :=
      Nat.add_le_add_right ((Nat.mul_le_mul_left _ (Nat.le_succ q)).trans h) _
    _ = n / (q + 1) * (q + 1) := by rw [mul_add, mul_one, add_comm]
    _ ≤ n := Nat.div_mul_le_self _ _

private lemma quotient_sum (n D r : ℕ) (hD : 0 < D) :
    (∑ i ∈ range r, n / (D + i + 1) ^ 2) + n / (D + r) ≤ n / D := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [sum_range_succ, ← Nat.add_assoc D r 1, add_assoc]
      exact (Nat.add_le_add_left (quotient_step n (D + r) (by omega)) _).trans ih

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R2_H2_R2_H2_R1.H1 := by
  intro L K
  let D := 2 * K * L + 1
  have hD : 0 < D := Nat.succ_pos _
  refine ⟨D, L, ?_⟩
  intro N hN
  let A := (range N).filter fun m =>
    ∃ j : ℕ, 0 < j ∧ j ≤ L ∧ ∃ q : ℕ, D < q ∧ q ^ 2 ∣ m + j
  let F := fun j i : ℕ =>
    (Icc 1 (2 * N / (D + i + 1) ^ 2)).image fun v => (D + i + 1) ^ 2 * v - j
  have cover : A ⊆ (Icc 1 L).biUnion fun j => (range (2 * N)).biUnion (F j) := by
    intro m hm
    obtain ⟨hm, j, hj, hjL, q, hq, hd⟩ := mem_filter.mp hm
    have hmN := mem_range.mp hm
    have hmn : m + j ≤ 2 * N := by omega
    have hq' : q ≤ m + j :=
      Nat.le_of_dvd (by omega) ((dvd_pow_self q (by decide : 2 ≠ 0)).trans hd)
    obtain ⟨v, hv⟩ := hd
    refine mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj, hjL⟩, mem_biUnion.mpr
      ⟨q - D - 1, mem_range.mpr (by omega), ?_⟩⟩
    dsimp [F]
    rw [show D + (q - D - 1) + 1 = q by omega]
    refine mem_image.mpr ⟨v, mem_Icc.mpr ⟨?_, ?_⟩, by omega⟩
    · by_contra! h
      have hv0 : v = 0 := by omega
      rw [hv0, mul_zero] at hv
      omega
    · apply (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < q) 2)).mpr
      rwa [mul_comm, ← hv]
  have hcard : A.card ≤ L * (2 * N / D) := by
    calc
      _ ≤ ∑ j ∈ Icc 1 L, ((range (2 * N)).biUnion (F j)).card :=
        (card_le_card cover).trans card_biUnion_le
      _ ≤ ∑ _j ∈ Icc 1 L, 2 * N / D := by
        refine sum_le_sum fun j _ => card_biUnion_le.trans ?_
        have htail := quotient_sum (2 * N) D (2 * N) hD
        apply le_trans _ (le_trans (Nat.le_add_right _ _) htail)
        refine sum_le_sum fun i _ => ?_
        simpa [F] using (card_image_le (s := Icc 1 (2 * N / (D + i + 1) ^ 2))
          (f := fun v => (D + i + 1) ^ 2 * v - j))
      _ = _ := by simp
  change K * A.card ≤ N
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    _ ≤ 2 * (K * (L * (2 * N / D))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcard)
    _ = 2 * K * L * (2 * N / D) := by simp [mul_assoc]
    _ ≤ D * (2 * N / D) := Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ ≤ 2 * N := Nat.mul_div_le _ _
