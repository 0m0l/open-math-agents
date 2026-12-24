import OMAStatements.S_mo_476122
import Mathlib

namespace OMA.H476122
open OMA.S_mo_476122

theorem vsumNat_ge : ∀ (n : Nat) (w : Fin n → Nat) (k : Nat), (∀ i, k ≤ w i) → n * k ≤ vecSumNat n w
  | 0, _, _, _ => by simp [vecSumNat]
  | n+1, w, k, h => by
    simp only [vecSumNat]
    have h1 := vsumNat_ge n (fun i => w ⟨i.val+1, Nat.succ_lt_succ i.isLt⟩) k (fun i => h _)
    have h2 := h ⟨0, Nat.zero_lt_succ n⟩
    rw [Nat.succ_mul]; omega

theorem vecMin_le : ∀ (n : Nat) (w : Fin (n+1) → Nat) (i : Fin (n+1)), vecMinNat n w ≤ w i
  | 0, w, ⟨i, hi⟩ => by
    have : i = 0 := by omega
    subst this; simp [vecMinNat]
  | n+1, w, ⟨i, hi⟩ => by
    simp only [vecMinNat]
    cases i with
    | zero => exact min_le_left _ _
    | succ i => exact le_trans (min_le_right _ _) (vecMin_le n _ ⟨i, by omega⟩)

theorem le_vecMin : ∀ (n : Nat) (w : Fin (n+1) → Nat) (k : Nat), (∀ i, k ≤ w i) → k ≤ vecMinNat n w
  | 0, _, _, h => h _
  | n+1, _, k, h => le_min (h _) (le_vecMin n _ k (fun _ => h _))

theorem sum_one : ∀ n : Nat, vecSumNat n (fun _ => 1) = n
  | 0 => rfl
  | n+1 => by simp only [vecSumNat]; rw [sum_one n]; omega

theorem min_one : ∀ n : Nat, vecMinNat n (fun _ => 1) = 1
  | 0 => rfl
  | n+1 => by simp only [vecMinNat]; rw [min_one n]; rfl

theorem vsum_nonneg : ∀ (n : Nat) (v : Fin n → Int), (∀ i, 0 ≤ v i) → 0 ≤ vecSumInt n v
  | 0, v, h => by simp [vecSumInt]
  | n+1, v, h => by
    simp only [vecSumInt]
    have := vsum_nonneg n (fun i => v ⟨i.val+1, Nat.succ_lt_succ i.isLt⟩) (fun i => h _)
    have := h ⟨0, Nat.zero_lt_succ n⟩
    omega

theorem vsum_zero : ∀ (n : Nat) (v : Fin n → Int), (∀ i, v i = 0) → vecSumInt n v = 0
  | 0, v, h => by simp [vecSumInt]
  | n+1, v, h => by
    simp only [vecSumInt]
    rw [vsum_zero n _ (fun i => h _), h]; simp

theorem vsum_mul : ∀ (n : Nat) (c : Int) (v : Fin n → Int), vecSumInt n (fun i => c * v i) = c * vecSumInt n v
  | 0, c, v => by simp [vecSumInt]
  | n+1, c, v => by
    simp only [vecSumInt]
    rw [vsum_mul n c]; ring

theorem pow4_nonneg (a : Int) : 0 ≤ pow4 a := by
  unfold pow4
  have : a*a*a*a = (a*a)^2 := by ring
  rw [this]; positivity

theorem blow_sum (m : Nat) (y1 : Int) (yRest : Fin m → Int) :
    vecSumInt (m+1) (fun i => pow4 (blowupXRest y1 yRest i)) =
      pow4 y1 + pow4 y1 * vecSumInt m (fun j => pow4 (yRest j)) := by
  rw [← vsum_mul]
  simp only [vecSumInt]
  refine congrArg₂ (·+·) ?_ ?_
  · simp [blowupXRest, consVec]
  · refine congrArg (vecSumInt m) ?_
    funext i; simp [blowupXRest, consVec, pow4]; ring

theorem disc0 (n : Nat) (hn : 2 ≤ n) (w0 : Nat)
    (M m S : Nat) (hm1 : 1 ≤ m) (hs : (n + 1) * m ≤ S) (a1 : M ≤ 2 * w0) (a2 : M ≤ 4 * m)
    (a3 : M = 2 * w0 ∨ M = 4 * m) :
    (n : Int) - 2 ≤ (w0 + S : Int) - 1 - (M : Int) := by
  have h4 : n + m ≤ n * m + 1 := by nlinarith
  rw [Nat.add_mul] at hs
  rcases a3 with a3 | a3 <;> omega

theorem disc (n : Nat) (hn : 2 ≤ n) (w0 : Nat) (w : Fin (n + 1) → Nat)
    (hw : ∀ i, 1 ≤ w i) :
    (n : Int) - 2 ≤ weightedDiscrepancy n w0 w := by
  unfold weightedDiscrepancy hypersurfaceWeightMult
  exact disc0 n hn w0 _ _ _ (le_vecMin n w 1 hw) (vsumNat_ge (n+1) w _ (vecMin_le n w))
    (min_le_left _ _) (min_le_right _ _) (min_choice _ _)

end OMA.H476122

open OMA.S_mo_476122 OMA.H476122 in
theorem OMA.solution : type_of% @OMA.S_mo_476122.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w0 w _ hw
    have := disc 2 le_rfl w0 w hw
    simpa using this
  · unfold weightedDiscrepancy hypersurfaceWeightMult
    rw [sum_one, min_one]; rfl
  · intro n hn w0 w _ hw
    have := disc n (by omega) w0 w hw
    omega
  · intro n
    unfold weightedDiscrepancy hypersurfaceWeightMult
    rw [sum_one, min_one]; push_cast; omega
  · intro n x0 x
    constructor
    · rintro ⟨hf, hd, hi⟩
      refine ⟨by unfold df0 at hd; omega, fun i => ?_⟩
      have := hi i
      simpa [dfi, pow3] using this
    · rintro ⟨h0, hx⟩
      refine ⟨?_, by simp [df0, h0], fun i => by simp [dfi, pow3, hx]⟩
      unfold fEval
      rw [vsum_zero n _ (fun i => by simp [pow4, hx])]; simp [h0]
  · intro m y0 y1 yRest
    unfold fEval gEval
    rw [blow_sum]
    unfold pow4; ring
  · intro m yRest
    simp [gEval, dg0, dg1, dgRest]
  · intro c q r h
    have := congrFun (congrFun h 1) 0
    simp [Series2.add, Series2.mul, Series2.y0, Series2.y1, Series2.blowupEq,
      Series2.const, sumFin] at this
  · intro m t y1 yRest
    unfold gEval gNormEval; ring
  · intro m t y1 yRest
    refine ⟨⟨t * y1, rfl⟩, fun i => ?_⟩
    unfold blowupXRest consVec
    split_ifs
    · exact ⟨1, by ring⟩
    · exact ⟨_, rfl⟩
  · intro m t yRest
    rintro ⟨h1, h2, _⟩
    unfold gNormEval at h1
    unfold dgNormT at h2
    have ht : t = 0 := by omega
    subst ht
    have := vsum_nonneg m _ (fun j => pow4_nonneg (yRest j))
    omega
