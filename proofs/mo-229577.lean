import OMAStatements.S_mo_229577
import Mathlib

namespace OMA_H_S
open OMA.S_mo_229577

lemma form (n r : ℕ) (bX bM : ℕ → ℤ) (hr : 1 ≤ r) (hn : r ≤ n)
    (h : ∀ j ∈ Finset.Ico 1 r, ∀ i, 2 * (n - r) < i → i + 2 * j ≤ 2 * n → bM i = 0) :
    eulerPoly (2 * n) (blowupBetti bX bM r) = eulerPoly (2 * n) bX + ((r - 1 : ℕ) : ℤ) * eulerPoly (2 * (n - r)) bM := by
  unfold eulerPoly blowupBetti
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  have key : ∀ j ∈ Finset.Ico 1 r, (∑ k ∈ Finset.range (2*n+1), (-1:ℤ)^k * (if 2 * j ≤ k then bM (k - 2 * j) else 0))
      = ∑ k ∈ Finset.range (2*(n-r)+1), (-1:ℤ)^k * bM k := by
    intro j hj
    have hj' := Finset.mem_Ico.1 hj
    have e : 2*n+1 = 2*j + (2*n+1-2*j) := by omega
    rw [e, Finset.sum_range_add]
    have z : (∑ k ∈ Finset.range (2*j), (-1:ℤ)^k * (if 2 * j ≤ k then bM (k - 2 * j) else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have := Finset.mem_range.1 hk
      rw [if_neg (by omega), mul_zero]
    rw [z, zero_add]
    symm
    rw [← Finset.sum_subset (Finset.range_subset_range.2 (show 2*(n-r)+1 ≤ 2*n+1-2*j by omega))]
    · apply Finset.sum_congr rfl
      intro k _
      rw [if_pos (by omega), pow_add, pow_mul]
      simp
    · intro k hk hk'
      rw [Finset.mem_range] at hk hk'
      rw [if_pos (by omega), Nat.add_sub_cancel_left, h j hj k (by omega) (by omega), mul_zero]
  rw [Finset.sum_congr rfl key, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Finset.mul_sum]

lemma cau (a b : ℕ) (f g : ℕ → ℤ) (hf : ∀ i, a < i → f i = 0) (hg : ∀ j, b < j → g j = 0) :
    ∑ k ∈ Finset.range (a+b+1), ∑ i ∈ Finset.range (k+1), f i * g (k-i)
      = (∑ i ∈ Finset.range (a+1), f i) * ∑ j ∈ Finset.range (b+1), g j := by
  rw [Finset.sum_range_diag_flip (a+b+1) (fun i j => f i * g j), Finset.sum_mul]
  rw [← Finset.sum_subset (Finset.range_subset_range.2 (show a+1 ≤ a+b+1 by omega))]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mul_sum]
    symm
    apply Finset.sum_subset (Finset.range_subset_range.2 (show b+1 ≤ a+b+1-i by omega))
    intro j _ hj
    rw [Finset.mem_range] at hj
    rw [hg j (by omega), mul_zero]
  · intro i _ hi
    rw [Finset.mem_range] at hi
    apply Finset.sum_eq_zero
    intro j _
    rw [hf i (by omega), zero_mul]

lemma cp (n m : ℕ) (h : m ≤ n) : eulerPoly (2*m) (bCP n) = (m:ℤ)+1 := by
  unfold eulerPoly
  induction m with
  | zero => simp [bCP]
  | succ m ih =>
    rw [show 2*(m+1)+1 = 2*m+1+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih (by omega)]
    have h1 : bCP n (2*m+1) = 0 := by
      unfold bCP; rw [if_neg (by omega)]
    have h2 : bCP n (2*m+1+1) = 1 := by
      unfold bCP; rw [if_pos (by omega)]
    have h3 : (-1:ℤ)^(2*m+1+1) = 1 := by
      rw [show 2*m+1+1 = 2*(m+1) by ring, pow_mul]; simp
    rw [h1, h2, h3]
    push_cast; ring

end OMA_H_S

open OMA.S_mo_229577 in
theorem OMA.solution : type_of% @OMA.S_mo_229577.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n r bX bM k
    refine ⟨by simp [blowupBetti], ?_, ?_⟩
    · intro h
      unfold blowupBetti
      have : 0 ≤ ∑ j ∈ Finset.Ico 1 r, if 2 * j ≤ k then bM (k - 2 * j) else 0 := by
        apply Finset.sum_nonneg
        intro j _
        split
        · exact h _
        · exact le_rfl
      omega
    · intro hr hn
      by_cases h : ∀ j ∈ Finset.Ico 1 r, ∀ i, 2 * (n - r) < i → i + 2 * j ≤ 2 * n → bM i = 0
      · exact Or.inl (OMA_H_S.form n r bX bM hr hn h)
      · right
        push Not at h
        exact h
  · intro a b bX bF hX hF
    constructor
    · unfold eulerPoly cauchyBetti
      rw [← OMA_H_S.cau a b (fun i => (-1:ℤ)^i * bX i) (fun i => (-1:ℤ)^i * bF i)
        (fun i hi => by simp [hX i hi]) (fun i hi => by simp [hF i hi])]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have : (-1:ℤ)^k = (-1)^i * (-1)^(k-i) := by
        rw [← pow_add]; congr 1; omega
      rw [this]; ring
    · exact OMA_H_S.cau a b bX bF hX hF
  · intro n hn
    have h1 := OMA_H_S.cp n n le_rfl
    have h2 : eulerPoly (2 * n) (blowupBetti (bCP n) bPt n) = (n : ℤ) + 1 + ((n : ℤ) - 1) := by
      rw [OMA_H_S.form n n (bCP n) bPt (by omega) le_rfl, h1]
      · have : eulerPoly (2 * (n - n)) bPt = 1 := by simp [eulerPoly, bPt]
        rw [this, Nat.cast_sub (by omega : 1 ≤ n)]
        simp
      · intro j _ i hi _
        cases i with
        | zero => omega
        | succ i => rfl
    refine ⟨h2, h1, ?_, ?_⟩
    · rw [h1, h2]
      intro h
      have h3 : ((n:ℤ)+1) ∣ 2 := by
        have := dvd_sub (dvd_mul_left ((n:ℤ)+1) 2) h
        have e : 2 * ((n:ℤ)+1) - ((n:ℤ)+1+((n:ℤ)-1)) = 2 := by ring
        rwa [e] at this
      have := Int.le_of_dvd (by norm_num) h3
      omega
    · rw [h2, show eulerPoly 2 (bCP 1) = 2 from OMA_H_S.cp 1 1 le_rfl, OMA_H_S.cp (n-1) (n-1) le_rfl,
        Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast; ring
  · intro bF
    have a : blowupBetti (bCP 2) bPt 2 0 = 1 := by decide
    have b : blowupBetti (bCP 2) bPt 2 2 = 2 := by decide
    have c : blowupBetti (bCP 2) bPt 2 4 = 1 := by decide
    refine ⟨a, b, c, ?_⟩
    intro hF h
    have h0 := h 0 (by omega)
    have h2 := h 2 (by omega)
    have h4 := h 4 (by omega)
    rw [a] at h0
    rw [b] at h2
    rw [c] at h4
    simp [cauchyBetti, Finset.sum_range_succ, bCP] at h0 h2 h4
    have := hF 4
    omega
