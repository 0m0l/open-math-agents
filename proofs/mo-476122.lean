import OMAStatements.S_mo_476122
import Mathlib

open OMA.S_mo_476122

namespace OMA.P_mo_476122

lemma weightBounds (n : Nat) (w : Fin (n + 1) → Nat)
    (hw : ∀ i, 1 ≤ w i) :
    1 ≤ vecMinNat n w ∧ (n + 1) * vecMinNat n w ≤ vecSumNat (n + 1) w := by
  induction n with
  | zero =>
    simpa [vecMinNat, vecSumNat] using hw 0
  | succ n ih =>
    let tail (i : Fin (n + 1)) := w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    obtain ⟨hpos, hsum⟩ := ih tail (fun i => hw _)
    change 1 ≤ min (w 0) (vecMinNat n tail) ∧
      (n + 1 + 1) * min (w 0) (vecMinNat n tail) ≤ w 0 + vecSumNat (n + 1) tail
    constructor
    · exact le_min (hw 0) hpos
    · rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (_ * _)]
      exact Nat.add_le_add (min_le_left _ _)
        ((Nat.mul_le_mul_left (n + 1) (min_le_right _ _)).trans hsum)

lemma discrepancyBound (n : Nat) (hn : 2 ≤ n) (w0 : Nat)
    (w : Fin (n + 1) → Nat) (hw : ∀ i, 1 ≤ w i) :
    (n : Int) - 2 ≤ weightedDiscrepancy n w0 w := by
  obtain ⟨hm, hs⟩ := weightBounds n w hw
  let m := vecMinNat n w
  change 1 ≤ m at hm
  change (n + 1) * m ≤ vecSumNat (n + 1) w at hs
  have he : n + 1 = 3 + (n - 2) := by omega
  have hr := Nat.mul_le_mul_left (n - 2) hm
  rw [Nat.mul_one] at hr
  conv at hs => lhs; rw [he, Nat.add_mul]
  have hl := min_le_left (2 * w0) (4 * m)
  have hh := min_le_right (2 * w0) (4 * m)
  unfold weightedDiscrepancy hypersurfaceWeightMult
  change (n : Int) - 2 ≤ (w0 : Int) + (vecSumNat (n + 1) w : Int) -
    1 - (min (2 * w0) (4 * m) : Nat)
  omega

lemma sumOnes (n : Nat) : vecSumNat n (fun _ => 1) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [vecSumNat, ih, Nat.add_comm]

lemma minOnes (n : Nat) : vecMinNat n (fun _ => 1) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [vecMinNat, ih]

lemma discrepancyOnes (n : Nat) :
    weightedDiscrepancy n 2 (fun _ => 1) = (n : Int) - 2 := by
  simp [weightedDiscrepancy, hypersurfaceWeightMult, sumOnes, minOnes]
  omega

lemma sumFourthZero (n : Nat) : vecSumInt n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [vecSumInt, ih]

lemma sumFourthScale (n : Nat) (y : Int) (v : Fin n → Int) :
    vecSumInt n (fun i => pow4 (v i * y)) =
      pow4 y * vecSumInt n (fun i => pow4 (v i)) := by
  induction n with
  | zero => simp [vecSumInt]
  | succ n ih =>
    simp only [vecSumInt, ih]
    unfold pow4
    ring

lemma fourthDerivativeZero (a : Int) (h : 4 * pow3 a = 0) : a = 0 := by
  simpa [pow3, mul_eq_zero] using h

end OMA.P_mo_476122

open OMA.P_mo_476122

theorem OMA.solution : type_of% @OMA.S_mo_476122.main := by
  refine ⟨?_, discrepancyOnes 2, ?_, discrepancyOnes, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w0 w _ hw
    exact discrepancyBound 2 (by decide) w0 w hw
  · intro n hn w0 w _ hw
    have h := discrepancyBound n (by omega) w0 w hw
    omega
  · intro n x0 x
    constructor
    · rintro ⟨_, h0, hi⟩
      exact ⟨by unfold df0 at h0; omega, fun i => fourthDerivativeZero _ (hi i)⟩
    · rintro ⟨rfl, hx⟩
      simp [fEval, df0, dfi, pow3, pow4, hx, sumFourthZero]
  · intro m y0 y1 yRest
    have h : vecSumInt (m + 1) (fun i => pow4 (blowupXRest y1 yRest i)) =
        pow4 y1 + vecSumInt m (fun i => pow4 (yRest i * y1)) := by
      simp [vecSumInt, blowupXRest, consVec]
    rw [fEval, h, sumFourthScale]
    unfold gEval pow4
    ring
  · intro m yRest
    simp [gEval, dg0, dg1, dgRest]
  · intro c q r h
    have he := congrArg (fun s : Series2 => s 1 0) h
    norm_num [Series2.y0, Series2.y1, Series2.add, Series2.mul,
      Series2.blowupEq, Series2.const, sumFin] at he
  · intro m t y1 yRest
    unfold gEval gNormEval
    ring
  · intro m t y1 yRest
    refine ⟨⟨t * y1, rfl⟩, ?_⟩
    intro i
    unfold blowupXRest consVec
    split
    · exact ⟨1, by simp⟩
    · exact ⟨_, rfl⟩
  · intro m t yRest
    rintro ⟨he, ht, hr⟩
    have ht' : t = 0 := by unfold dgNormT at ht; omega
    have hr' : ∀ j, yRest j = 0 := fun j => fourthDerivativeZero _ (hr j)
    simp [gNormEval, ht', hr', pow4, sumFourthZero] at he
