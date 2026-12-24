import OMAStatements.S_mo_301314
import Mathlib

open scoped BigOperators
open OMA.S_mo_301314

theorem OMA.solution : type_of% @OMA.S_mo_301314.main := by
  intro r m n U X P N C
  have hx : positivePart X - negativePart X = X := by
    ext k j
    change max (X k j) 0 - max (-X k j) 0 = X k j
    by_cases h : 0 ≤ X k j
    · simp
    · simp
  have hAbs : positivePart X + negativePart X = X.map (fun x => |x|) := by
    ext k j
    change max (X k j) 0 + max (-X k j) 0 = |X k j|
    by_cases h : 0 ≤ X k j
    · simp
    · simp
  have hsub : P - N = U * X := by
    rw [← Matrix.mul_sub, hx]
  have hadd : P + N = U * X.map (fun x => |x|) := by
    rw [← Matrix.mul_add, hAbs]
  have hentry (i : Fin r) (j : Fin n) :
      C i j = max (P i j - N i j) 0 - P i j := by
    have hs := congrArg (fun M : Matrix (Fin r) (Fin n) ℝ => M i j) hsub
    change P i j - N i j = (U * X) i j at hs
    change max ((U * X) i j) 0 - P i j = _
    rw [hs]
  have hmin (i : Fin r) (j : Fin n) : C i j = -min (P i j) (N i j) := by grind
  refine ⟨?_, hmin, ?_, ?_⟩
  · constructor
    · intro h i j
      have hz : C i j = 0 := by rw [h]; rfl
      by_cases hPN : P i j ≤ N i j
      · grind
      · grind
    · intro h
      ext i j
      change C i j = 0
      obtain ⟨hp, hn, h0 | h0⟩ := h i j
      · grind
      · grind
  · intro i j
    have hs := congrArg (fun M : Matrix (Fin r) (Fin n) ℝ => M i j) hsub
    have ha := congrArg (fun M : Matrix (Fin r) (Fin n) ℝ => M i j) hadd
    change P i j - N i j = (U * X) i j at hs
    change P i j + N i j = (U * X.map (fun x => |x|)) i j at ha
    by_cases h : P i j ≤ N i j
    · grind
    · grind
  · intro A B hA hB hU hX
    have hsum (Y : Matrix (Fin m) (Fin n) ℝ) (hY : ∀ k j, |Y k j| ≤ B)
        (i : Fin r) (j : Fin n) : |(U * Y) i j| ≤ (m : ℝ) * A * B := by
      calc
        _ ≤ ∑ k : Fin m, |U i k * Y k j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin m, A * B := by
          apply Finset.sum_le_sum
          intro k _
          rw [abs_mul]
          exact mul_le_mul (hU i k) (hY k j) (abs_nonneg _) hA
        _ = _ := by simp [mul_assoc]
    have hp (i : Fin r) (j : Fin n) : |P i j| ≤ (m : ℝ) * A * B := by
      apply hsum
      intro k l
      change |max (X k l) 0| ≤ B
      grind
    have hn (i : Fin r) (j : Fin n) : |N i j| ≤ (m : ℝ) * A * B := by
      apply hsum
      intro k l
      change |max (-X k l) 0| ≤ B
      grind
    have hc (i : Fin r) (j : Fin n) : |C i j| ≤ (m : ℝ) * A * B := by
      rw [hmin, abs_neg]
      by_cases h : P i j ≤ N i j
      · grind
      · grind
    calc
      _ ≤ ∑ _i : Fin r, ∑ _j : Fin n, ((m : ℝ) * A * B) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        have hh := abs_le.mp (hc i j)
        nlinarith
      _ = _ := by simp [mul_assoc]
