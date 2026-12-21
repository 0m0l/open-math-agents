import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H1_R1

-- Credit: @NathanNT
open Finset

-- The diagonal costs at most half the ordered pairs in each large set.
private lemma offdiag_lb {α : Type} (V : Finset α) (x : ℝ)
    (hx : 2 ≤ x) (hV : x ≤ V.card) : x ^ 2 / 2 ≤ (V.offDiag.card : ℝ) := by
  have two : (2 : ℝ) ≤ V.card := hx.trans hV
  have one : 1 ≤ V.card := by exact_mod_cast (show (1 : ℝ) ≤ V.card by linarith)
  have hsub : V.card ≤ V.card * V.card := by
    simpa using Nat.mul_le_mul_left V.card one
  rw [offDiag_card, Nat.cast_sub hsub, Nat.cast_mul]
  have h := pow_le_pow_left₀ (by linarith : 0 ≤ x) hV 2
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ V.card by positivity)
    (sub_nonneg.mpr two)]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H1_R1.H2 := by
  intro a ha
  obtain ⟨N,hN⟩ := exists_nat_gt (2 / a)
  refine ⟨a ^ 3 / 4, by positivity, N + 1, ?_⟩
  intro α β iα iβ U D W hu hd hw
  have hp : (0 : ℝ) < U.card := by exact_mod_cast (by omega : 0 < U.card)
  have hlarge : 2 ≤ a * (U.card : ℝ) := by
    rw [mul_comm, ← div_le_iff₀ ha]
    exact hN.le.trans (by exact_mod_cast (by omega : N ≤ U.card))
  -- Count triples (p,q,n) first by the pair, then by the set containing it.
  let L (r : α × α) := D.filter fun n => r.1 ∈ W n ∧ r.2 ∈ W n
  have hsum : (∑ r ∈ U.offDiag, ((L r).card : ℝ)) =
      ∑ n ∈ D, ((W n).offDiag.card : ℝ) := by
    unfold L
    simp only [← sum_boole]
    rw [sum_comm]
    apply sum_congr rfl
    intro n hn
    rw [sum_boole]
    have eq : U.offDiag.filter (fun r => r.1 ∈ W n ∧ r.2 ∈ W n) = (W n).offDiag := by
      ext r
      simp only [mem_filter, mem_offDiag]
      exact ⟨fun h => ⟨h.2.1,h.2.2,h.1.2.2⟩,
        fun h => ⟨⟨(hw n hn).1 h.1,(hw n hn).1 h.2.1,h.2.2⟩,h.1,h.2.1⟩⟩
    rw [eq]
  by_contra! h
  have impossible : a ^ 3 / 2 * (U.card : ℝ) ^ 4 ≤ a ^ 3 / 4 * (U.card : ℝ) ^ 4 := by
    calc
      _ = (a * (U.card : ℝ) ^ 2) * ((a * U.card) ^ 2 / 2) := by ring
      _ ≤ (D.card : ℝ) * ((a * U.card) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right hd (by positivity)
      _ = ∑ _n ∈ D, (a * U.card) ^ 2 / 2 := by simp
      _ ≤ ∑ n ∈ D, ((W n).offDiag.card : ℝ) :=
        sum_le_sum fun n hn => offdiag_lb _ _ hlarge (hw n hn).2
      _ = _ := hsum.symm
      _ ≤ ∑ _r ∈ U.offDiag, a ^ 3 / 4 * (U.card : ℝ) ^ 2 := by
        apply sum_le_sum
        intro r hr
        obtain ⟨h1,h2,hne⟩ := mem_offDiag.mp hr
        exact (h r.1 h1 r.2 h2 hne).le
      _ = (U.offDiag.card : ℝ) * (a ^ 3 / 4 * (U.card : ℝ) ^ 2) := by
        rw [sum_const,nsmul_eq_mul]
      _ ≤ (U.card : ℝ) ^ 2 * (a ^ 3 / 4 * (U.card : ℝ) ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [offDiag_card,sq]
        exact_mod_cast Nat.sub_le (U.card * U.card) U.card
      _ = _ := by ring
  linarith [show 0 < a ^ 3 * (U.card : ℝ) ^ 4 by positivity]
