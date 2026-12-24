import OMAReductions.R_oeis_a338687_R1

-- Step oeis-a338687.R1.H1: hypothesis H1 of reduction oeis-a338687.R1
-- Credit: @Stewasev
-- H1 := ∀ n : ℕ, 5000 < n → n ≤ 1000000 → 0 < a n

namespace OMA.P_oeis_a338687_R1_H1

open OMA.S_oeis_a338687

private def zMask (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1 <<< (lo * lo / 7)
  | n + 2 =>
    let half := (n + 2) / 2
    zMask lo half ||| zMask (lo + half) (n + 2 - half)

private def yMask (Z : ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => Z <<< (lo * lo)
  | n + 2 =>
    let half := (n + 2) / 2
    yMask Z lo half ||| yMask Z (lo + half) (n + 2 - half)

private def xMask (S : ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => S <<< (lo * lo * lo * lo)
  | n + 2 =>
    let half := (n + 2) / 2
    xMask S lo half ||| xMask S (lo + half) (n + 2 - half)

private def mask995k : ℕ := (1 <<< 995000) - 1

private def allMask : ℕ :=
  let Z := zMask 2 2644
  let S := yMask Z 1 1000
  xMask S 0 14

private theorem testBit_one_shiftLeft (k m : ℕ) :
    (1 <<< k).testBit m = true → m = k := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  simp [eq_comm]

private theorem zMask_sound (len lo k : ℕ) (h : (zMask lo len).testBit k = true) :
    ∃ z, lo ≤ z ∧ z ^ 2 / 7 = k := by
  induction len using Nat.strong_induction_on generalizing lo with
  | h len ih =>
    match len with
    | 0 => simp [zMask] at h
    | 1 =>
      simp only [zMask] at h
      have hk := testBit_one_shiftLeft _ _ h
      exact ⟨lo, le_rfl, by simpa [sq] using hk.symm⟩
    | n + 2 =>
      simp only [zMask, Nat.testBit_lor, Bool.or_eq_true] at h
      have h1 : (n + 2) / 2 < n + 2 := by omega
      have h2 : n + 2 - (n + 2) / 2 < n + 2 := by omega
      rcases h with hL | hR
      · exact ih _ h1 lo hL
      · obtain ⟨z, hz, heq⟩ := ih _ h2 (lo + (n + 2) / 2) hR
        exact ⟨z, by omega, heq⟩

private theorem yMask_sound (Z : ℕ) (len lo m : ℕ) (h : (yMask Z lo len).testBit m = true) :
    ∃ y k, lo ≤ y ∧ y ^ 2 + k = m ∧ Z.testBit k = true := by
  induction len using Nat.strong_induction_on generalizing lo with
  | h len ih =>
    match len with
    | 0 => simp [yMask] at h
    | 1 =>
      simp only [yMask, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨lo, m - lo * lo, le_rfl, ?_, h.2⟩
      have := h.1
      rw [sq]
      omega
    | n + 2 =>
      simp only [yMask, Nat.testBit_lor, Bool.or_eq_true] at h
      have h1 : (n + 2) / 2 < n + 2 := by omega
      have h2 : n + 2 - (n + 2) / 2 < n + 2 := by omega
      rcases h with hL | hR
      · exact ih _ h1 lo hL
      · obtain ⟨y, k, hy, heq, hk⟩ := ih _ h2 (lo + (n + 2) / 2) hR
        exact ⟨y, k, by omega, heq, hk⟩

private theorem xMask_sound (S : ℕ) (len lo n : ℕ) (h : (xMask S lo len).testBit n = true) :
    ∃ x m, lo ≤ x ∧ x ^ 4 + m = n ∧ S.testBit m = true := by
  induction len using Nat.strong_induction_on generalizing lo with
  | h len ih =>
    match len with
    | 0 => simp [xMask] at h
    | 1 =>
      simp only [xMask, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨lo, n - lo * lo * lo * lo, le_rfl, ?_, h.2⟩
      have h4 : lo ^ 4 = lo * lo * lo * lo := by ring
      have := h.1
      omega
    | m + 2 =>
      simp only [xMask, Nat.testBit_lor, Bool.or_eq_true] at h
      have h1 : (m + 2) / 2 < m + 2 := by omega
      have h2 : m + 2 - (m + 2) / 2 < m + 2 := by omega
      rcases h with hL | hR
      · exact ih _ h1 lo hL
      · obtain ⟨x, k, hx, heq, hk⟩ := ih _ h2 (lo + (m + 2) / 2) hR
        exact ⟨x, k, by omega, heq, hk⟩

set_option maxHeartbeats 4000000 in
private theorem allMask_ok : ((allMask >>> 5001) &&& mask995k) == mask995k := by
  decide +kernel

private theorem finite_sols (n : ℕ) : {t : ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2}.Finite := by
  apply (Finset.finite_toSet
    (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (7 * n + 7))).subset
  rintro ⟨x, y, z⟩ h
  simp only [Set.mem_ofPred_eq, P] at h
  obtain ⟨hy, hz, he⟩ := h
  have hx4 : x ≤ x ^ 4 := Nat.le_self_pow (by norm_num) x
  have hy2 : y ≤ y ^ 2 := Nat.le_self_pow (by norm_num) y
  have hz2 : z ≤ z ^ 2 := Nat.le_self_pow (by norm_num) z
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
  omega

end OMA.P_oeis_a338687_R1_H1

theorem OMA.solution : OMA.R_oeis_a338687_R1.H1 := by
  intro n hlo hhi
  have heq : ((OMA.P_oeis_a338687_R1_H1.allMask >>> 5001) &&& OMA.P_oeis_a338687_R1_H1.mask995k) =
      OMA.P_oeis_a338687_R1_H1.mask995k := beq_iff_eq.mp OMA.P_oeis_a338687_R1_H1.allMask_ok
  have hj : n - 5001 < 995000 := by omega
  have hmask : OMA.P_oeis_a338687_R1_H1.mask995k.testBit (n - 5001) = true := by
    rw [OMA.P_oeis_a338687_R1_H1.mask995k, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hj
  have hbit : OMA.P_oeis_a338687_R1_H1.allMask.testBit n = true := by
    have h1 := congrArg (fun x => x.testBit (n - 5001)) heq
    rw [Nat.testBit_and, Nat.testBit_shiftRight, hmask, Bool.and_true] at h1
    rwa [show 5001 + (n - 5001) = n by omega] at h1
  obtain ⟨x, m, _, hxm, hm⟩ := OMA.P_oeis_a338687_R1_H1.xMask_sound _ 14 0 n hbit
  obtain ⟨y, k, hy, hyk, hk⟩ := OMA.P_oeis_a338687_R1_H1.yMask_sound _ 1000 1 m hm
  obtain ⟨z, hz, hzk⟩ := OMA.P_oeis_a338687_R1_H1.zMask_sound 2644 2 k hk
  refine (Set.ncard_pos (OMA.P_oeis_a338687_R1_H1.finite_sols n)).mpr ?_
  refine ⟨(x, y, z), hy, hz, ?_⟩
  dsimp only
  omega
