import OMAStatements.S_arxiv_2501_12865
import Mathlib

lemma OMA.S2501.lower (p S N P : ℝ) (hp : 2 < p) (hS : 0 < S) (hN : 0 < N) (hPN : N ≤ P)
    (hsob : P ≤ S ^ (-p / 2) * N ^ (p / 2)) : S ^ (p / (p - 2)) ≤ N := by
  have h1 : N ≤ S ^ (-p / 2) * N ^ (p / 2) := le_trans hPN hsob
  have hSp : 0 < S ^ (p / 2) := Real.rpow_pos_of_pos hS _
  have h2 : S ^ (p / 2) * N ≤ N ^ (p / 2) := by
    have := mul_le_mul_of_nonneg_left h1 hSp.le
    rw [← mul_assoc, ← Real.rpow_add hS] at this
    have e0 : p / 2 + -p / 2 = 0 := by ring
    rw [e0, Real.rpow_zero, one_mul] at this
    exact this
  have h3 : S ^ (p / 2) ≤ N ^ ((p - 2) / 2) := by
    have e : N ^ (p / 2) = N ^ ((p - 2) / 2) * N := by
      rw [← Real.rpow_add_one hN.ne']; ring_nf
    rw [e] at h2
    exact le_of_mul_le_mul_right h2 hN
  have hq : 0 < 2 / (p - 2) := div_pos (by norm_num) (by linarith)
  have h4 := Real.rpow_le_rpow (Real.rpow_pos_of_pos hS _).le h3 hq.le
  rw [← Real.rpow_mul hS.le, ← Real.rpow_mul hN.le] at h4
  have e1 : p / 2 * (2 / (p - 2)) = p / (p - 2) := by field_simp
  have e2 : (p - 2) / 2 * (2 / (p - 2)) = 1 := by
    have : p - 2 ≠ 0 := by linarith
    field_simp
  rw [e1, e2, Real.rpow_one] at h4
  exact h4

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_12865.main := by
  intro k p b S hp hp4 hb hS N D P hN hD hne hneg hsob
  have hDs : 0 ≤ ∑ j, D j := Finset.sum_nonneg (fun j _ => hD j)
  have hPN : ∀ i, N i ≤ P i := by
    intro i
    have := hne i
    have : 0 ≤ b * D i * (∑ j, D j) := by have := hD i; positivity
    linarith
  have hsumP : ∑ i, P i = ∑ i, N i + b * (∑ j, D j) * (∑ j, D j) := by
    rw [← Finset.sum_congr rfl (fun i _ => hne i), Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum]
  have hp0 : 0 < p := by linarith
  have hc : 0 < (p - 2) / (4 * p) := div_pos (by linarith) (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · have hlow : ∀ i, S ^ (p / (p - 2)) ≤ N i :=
      fun i => OMA.S2501.lower p S (N i) (P i) hp hS (hN i) (hPN i) (hsob i)
    have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hlow i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    rw [mul_comm ((↑(k + 1) : ℝ)) _, mul_assoc]
    exact mul_le_mul_of_nonneg_left this hc.le
  · have hs := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i (_ : i ∈ Finset.univ) => hneg i)
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hs
    have e : (∑ i, N i) / 4 - (1 / p - 1 / 4) * (∑ i, P i) - (p - 2) / (4 * p) * (∑ i, N i) =
        (2 * (∑ i, N i) - (4 - p) * (∑ i, P i)) / (4 * p) := by
      field_simp; ring
    have : 0 ≤ (2 * (∑ i, N i) - (4 - p) * (∑ i, P i)) / (4 * p) :=
      div_nonneg (by linarith) (by linarith)
    linarith
  · unfold OMA.S_arxiv_2501_12865.energy
    rw [hsumP]
    have e : (∑ i, N i) / 2 + b / 4 * (∑ i, D i) ^ 2 -
        ((∑ i, N i) + b * (∑ j, D j) * (∑ j, D j)) / p -
        ((∑ i, N i) / 4 - (1 / p - 1 / 4) * ((∑ i, N i) + b * (∑ j, D j) * (∑ j, D j))) = 0 := by
      field_simp; ring
    linarith
