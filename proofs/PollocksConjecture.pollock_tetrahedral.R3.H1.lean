import OMAReductions.R_PollocksConjecture_pollock_tetrahedral_R3

-- Credit: @jaltez

namespace OMA.P_PollocksConjecture_pollock_tetrahedral_R3_H1

private def MASK : Nat := (1 <<< 38483) - 1

private def sqMask (d : Nat) : Nat → Nat
  | 0 => 1
  | y + 1 =>
    let v := (d + 1) * (y + 1) ^ 2
    let r := sqMask d y
    if v < 38483 then r ||| (1 <<< v) else r

private def pairMask (c d ad : Nat) : Nat → Nat → Nat
  | 0, acc =>
    let sh := 2 * PollocksConjecture.tetrahedral c + 2 * PollocksConjecture.tetrahedral d
    if sh < 38483 then acc ||| ((ad <<< sh) &&& MASK) else acc
  | x + 1, acc =>
    let sh := 2 * PollocksConjecture.tetrahedral c + 2 * PollocksConjecture.tetrahedral d + (c + 1) * (x + 1) ^ 2
    let acc' := if sh < 38483 then acc ||| ((ad <<< sh) &&& MASK) else acc
    pairMask c d ad x acc'

private def addC (c acc : Nat) : Nat :=
  let acc := pairMask c c (sqMask c c) c acc
  let acc := pairMask c (c + 1) (sqMask (c + 1) (c + 1)) c acc
  pairMask c (c + 2) (sqMask (c + 2) (c + 2)) c acc

private def allPairs : Nat → Nat → Nat
  | 0, acc => addC 0 acc
  | c + 1, acc => allPairs c (addC (c + 1) acc)

private def addK (m4 : Nat) : Nat → Nat → Nat
  | 0, acc => acc ||| (m4 &&& MASK)
  | k + 1, acc => addK m4 k (acc ||| ((m4 <<< PollocksConjecture.tetrahedral (k + 1)) &&& MASK))

private def cover : Nat := addK (allPairs 45 0) 60 0

private def P4 (n : Nat) : Prop :=
  ∃ c d x y : Nat, c ≤ d ∧ d ≤ c + 2 ∧ x ≤ c ∧ y ≤ d ∧
    n = 2 * PollocksConjecture.tetrahedral c + 2 * PollocksConjecture.tetrahedral d +
      ((c + 1) * x ^ 2 + (d + 1) * y ^ 2)

private def P5 (n : Nat) : Prop :=
  ∃ k c d x y : Nat, c ≤ d ∧ d ≤ c + 2 ∧ x ≤ c ∧ y ≤ d ∧
    n = PollocksConjecture.tetrahedral k + 2 * PollocksConjecture.tetrahedral c +
      2 * PollocksConjecture.tetrahedral d + ((c + 1) * x ^ 2 + (d + 1) * y ^ 2)

private theorem testBit_one_shiftLeft (v n : Nat) (h : (1 <<< v).testBit n = true) : n = v := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : (1 : Nat).testBit (n - v) = true := h.2
  cases hnv : n - v with
  | zero => omega
  | succ m =>
    rw [hnv] at h1
    have h0 : (1 : Nat).testBit (m + 1) = false := by
      rw [Nat.testBit_succ]
      exact Nat.zero_testBit m
    rw [h0] at h1
    cases h1

private theorem sqMask_sound (d : Nat) :
    ∀ k n, (sqMask d k).testBit n = true → ∃ y ≤ k, n = (d + 1) * y ^ 2 := by
  intro k
  induction k with
  | zero =>
    intro n hn
    have h1 : (1 <<< 0).testBit n = true := hn
    have hn0 : n = 0 := testBit_one_shiftLeft 0 n h1
    exact ⟨0, Nat.le_refl 0, by rw [hn0]; rfl⟩
  | succ k ih =>
    intro n hn
    unfold sqMask at hn
    dsimp only at hn
    split at hn
    · rw [Nat.testBit_or, Bool.or_eq_true] at hn
      cases hn with
      | inl hr =>
        obtain ⟨y, hy, rfl⟩ := ih n hr
        exact ⟨y, Nat.le_succ_of_le hy, rfl⟩
      | inr hv =>
        exact ⟨k + 1, Nat.le_refl _, testBit_one_shiftLeft _ _ hv⟩
    · obtain ⟨y, hy, rfl⟩ := ih n hn
      exact ⟨y, Nat.le_succ_of_le hy, rfl⟩

private theorem or_shift_and_sound {acc ad sh n : Nat}
    (h : (acc ||| ((ad <<< sh) &&& MASK)).testBit n = true) :
    acc.testBit n = true ∨ (sh ≤ n ∧ ad.testBit (n - sh) = true) := by
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  cases h with
  | inl ha => exact Or.inl ha
  | inr hb =>
    rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq] at hb
    exact Or.inr hb.1

private theorem pairMask_sound {c d ad : Nat} (hcd1 : c ≤ d) (hcd2 : d ≤ c + 2)
    (had : ∀ m, ad.testBit m = true → ∃ y ≤ d, m = (d + 1) * y ^ 2) :
    ∀ k acc, k ≤ c → (∀ n, acc.testBit n = true → P4 n) →
      ∀ n, (pairMask c d ad k acc).testBit n = true → P4 n := by
  intro k
  induction k with
  | zero =>
    intro acc _ hacc n hn
    unfold pairMask at hn
    dsimp only at hn
    split at hn
    · cases or_shift_and_sound hn with
      | inl ha => exact hacc n ha
      | inr hb =>
        obtain ⟨y, hy, heq⟩ := had (n - (2 * PollocksConjecture.tetrahedral c + 2 * PollocksConjecture.tetrahedral d)) hb.2
        exact ⟨c, d, 0, y, hcd1, hcd2, Nat.zero_le c, hy, by omega⟩
    · exact hacc n hn
  | succ k ih =>
    intro acc hk hacc n hn
    unfold pairMask at hn
    dsimp only at hn
    refine ih _ (Nat.le_of_succ_le hk) ?_ n hn
    intro m hm
    split at hm
    · cases or_shift_and_sound hm with
      | inl ha => exact hacc m ha
      | inr hb =>
        obtain ⟨y, hy, heq⟩ := had _ hb.2
        exact ⟨c, d, k + 1, y, hcd1, hcd2, hk, hy, by omega⟩
    · exact hacc m hm

private theorem addC_sound (c acc : Nat) (hacc : ∀ n, acc.testBit n = true → P4 n) :
    ∀ n, (addC c acc).testBit n = true → P4 n := by
  unfold addC
  refine pairMask_sound (by omega) (by omega) (sqMask_sound (c + 2) (c + 2)) c _ (Nat.le_refl c) ?_
  refine pairMask_sound (by omega) (by omega) (sqMask_sound (c + 1) (c + 1)) c _ (Nat.le_refl c) ?_
  exact pairMask_sound (Nat.le_refl c) (by omega) (sqMask_sound c c) c acc (Nat.le_refl c) hacc

private theorem allPairs_sound :
    ∀ c acc, (∀ n, acc.testBit n = true → P4 n) →
      ∀ n, (allPairs c acc).testBit n = true → P4 n := by
  intro c
  induction c with
  | zero => exact addC_sound 0
  | succ c ih =>
    intro acc hacc
    exact ih _ (addC_sound (c + 1) acc hacc)

private theorem addK_sound {m4 : Nat} (hm4 : ∀ n, m4.testBit n = true → P4 n) :
    ∀ k acc, (∀ n, acc.testBit n = true → P5 n) →
      ∀ n, (addK m4 k acc).testBit n = true → P5 n := by
  intro k
  induction k with
  | zero =>
    intro acc hacc n hn
    unfold addK at hn
    rw [Nat.testBit_or, Bool.or_eq_true] at hn
    cases hn with
    | inl ha => exact hacc n ha
    | inr hb =>
      rw [Nat.testBit_and, Bool.and_eq_true] at hb
      obtain ⟨c, d, x, y, h1, h2, h3, h4, heq⟩ := hm4 n hb.1
      exact ⟨0, c, d, x, y, h1, h2, h3, h4, by
        have h0 : PollocksConjecture.tetrahedral 0 = 0 := rfl
        rw [h0, Nat.zero_add]
        exact heq⟩
  | succ k ih =>
    intro acc hacc n hn
    unfold addK at hn
    refine ih _ ?_ n hn
    intro m hm
    cases or_shift_and_sound hm with
    | inl ha => exact hacc m ha
    | inr hb =>
      obtain ⟨c, d, x, y, h1, h2, h3, h4, heq⟩ := hm4 _ hb.2
      exact ⟨k + 1, c, d, x, y, h1, h2, h3, h4, by omega⟩

private theorem cover_ok : cover &&& MASK = MASK := by decide +kernel

private theorem testBit_mask (N : Nat) (hN : N < 38483) : MASK.testBit N = true := by
  change ((1 <<< 38483) - 1).testBit N = true
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  exact hN

private theorem proof : OMA.R_PollocksConjecture_pollock_tetrahedral_R3.H1 := by
  intro N hN
  have hbit : (cover &&& MASK).testBit N = true := by
    rw [cover_ok]
    exact testBit_mask N (Nat.lt_succ_of_le hN)
  rw [Nat.testBit_and, Bool.and_eq_true] at hbit
  have hm4 : ∀ n, (allPairs 45 0).testBit n = true → P4 n :=
    allPairs_sound 45 0 (fun n h => by rw [Nat.zero_testBit] at h; cases h)
  exact addK_sound hm4 60 0 (fun n h => by rw [Nat.zero_testBit] at h; cases h) N hbit.1

end OMA.P_PollocksConjecture_pollock_tetrahedral_R3_H1

theorem OMA.solution : OMA.R_PollocksConjecture_pollock_tetrahedral_R3.H1 :=
  OMA.P_PollocksConjecture_pollock_tetrahedral_R3_H1.proof
