import OMAStatements.S_mo_124910
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Ring.Divisibility.Basic

open OMA.S_mo_124910

namespace OMA.P_mo_124910

lemma constantProduct (d : ℕ) (c : ℚ) : finProdQ d (fun _ => c) = c ^ d := by
  induction d with
  | zero => simp [finProdQ]
  | succ d ih => rw [finProdQ, ih, pow_succ, mul_comm]

lemma constantSum (d : ℕ) (k : ℤ) : finSumZ d (fun _ => k) = (d : ℤ) * k := by
  induction d with
  | zero => simp [finSumZ]
  | succ d ih =>
    rw [finSumZ, ih, Nat.cast_succ]
    ring

end OMA.P_mo_124910

open OMA.P_mo_124910

theorem OMA.solution : type_of% @OMA.S_mo_124910.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b PX PY fPull gPull fPush hPush deg hX hY push
    rcases hX with ⟨addX, _, smulX, smulXR, _, _⟩
    rcases hY with ⟨addY, _, smulY, _, nondegY, _⟩
    have equalY (s t : Fin b → ℚ) (h : ∀ y, PY s y = PY t y) : s = t := by
      have hz := nondegY (fun i => s i + (-1 : ℚ) * t i) (by
        intro y
        rw [addY, smulY, h y]
        ring)
      funext i
      have hi := congrFun hz i
      linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro adj x
      apply equalY
      intro y
      exact (push x y).trans (adj x y).symm
    · intro _
      constructor
      · intro u v
        apply equalY
        intro y
        rw [push, addX, addY, push u y, push v y]
      · intro c u
        apply equalY
        intro y
        rw [push, smulX, smulY, push u y]
    · intro h u
      apply equalY
      intro y
      rw [push, h u y, smulY]
    · intro h x
      apply nondegY
      intro y
      rw [push, h y]
      simpa using smulXR 0 x (gPull y)
  · intro M
    have adj (u v : ℚ × ℚ) :
        weilPairing (mat2Apply (mat2Dual M) u) v = weilPairing u (mat2Apply M v) := by
      simp only [weilPairing, mat2Apply, mat2Dual]
      ring
    refine ⟨?_, adj, ?_, ?_, ?_⟩
    · intro u v
      simp only [weilPairing, mat2Apply, mat2Det]
      ring
    · intro N h
      have h₁ := (h (1, 0) (0, 1)).trans (adj (1, 0) (0, 1)).symm
      have h₂ := (h (0, 1) (0, 1)).trans (adj (0, 1) (0, 1)).symm
      have h₃ := (h (1, 0) (1, 0)).trans (adj (1, 0) (1, 0)).symm
      have h₄ := (h (0, 1) (1, 0)).trans (adj (0, 1) (1, 0)).symm
      simp [weilPairing, mat2Apply, mat2Dual] at h₁ h₂ h₃ h₄
      apply Prod.ext <;> apply Prod.ext <;> dsimp [mat2Dual] <;> linarith
    · intro u
      apply Prod.ext <;> simp only [mat2Apply, mat2Dual, mat2Det] <;> ring
    · intro u
      apply Prod.ext <;> simp only [mat2Apply, mat2Dual, mat2Det] <;> ring
  · intro d
    have productPower (d : ℕ) (u : Fin d → ℚ) (m : ℕ) :
        finProdQ d (fun i => u i ^ m) = (finProdQ d u) ^ m := by
      induction d with
      | zero => simp [finProdQ]
      | succ d ih => simp only [finProdQ, ih, mul_pow]
    refine ⟨?_, productPower d, ?_, constantProduct d, ?_, constantSum d⟩
    · induction d with
      | zero => simp [finProdQ]
      | succ d ih =>
        intro u v
        simp only [finProdQ, ih]
        ring
    · intro u m h
      rw [← productPower d u m]
      simp only [h, constantProduct, one_pow]
    · intro q
      induction d with
      | zero => simp [finProdQ, finSumN]
      | succ d ih =>
        intro v
        simp only [finProdQ, finSumN, ih, pow_add]
  · intro l d xs
    constructor
    · intro h
      induction d with
      | zero =>
        intro n
        simp [finSumZ]
      | succ d ih =>
        intro n
        simp only [finSumZ]
        rw [show xs 0 (n + 1) + finSumZ d (fun i => xs i.succ (n + 1)) -
            (xs 0 n + finSumZ d (fun i => xs i.succ n)) =
            (xs 0 (n + 1) - xs 0 n) +
              (finSumZ d (fun i => xs i.succ (n + 1)) - finSumZ d (fun i => xs i.succ n)) by ring]
        exact dvd_add (h 0 n) (ih (fun i => xs i.succ) (fun i => h i.succ) n)
    · intro y h
      refine ⟨?_, fun n => constantSum d (y n)⟩
      intro n
      dsimp
      rw [← mul_sub]
      obtain ⟨k, hk⟩ := h n
      exact ⟨(d : ℤ) * k, by rw [hk]; ring⟩
