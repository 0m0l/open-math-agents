import OMAStatements.S_mo_245014
import Mathlib

namespace OMA.MO245014

open OMA.S_mo_245014

open OMA.S_mo_245014

theorem main' : 
    ((∀ f : Series, commOp dOp xMul f = f) ∧
      (∀ (n : Nat) (f : Series), 1 ≤ n →
        dOp (xPowMul n f) = pAdd (pScale (n : Int) (xPowMul (n - 1) f)) (xPowMul n (dOp f)))) ∧
    ((∀ (lam : Int) (f : Series), commOp (hOp lam) eOp f = pScale 2 (eOp f)) ∧
      (∀ (lam : Int) (f : Series), commOp (hOp lam) (fOp lam) f = pScale (-2) (fOp lam f)) ∧
      (∀ (lam : Int) (f : Series), commOp eOp (fOp lam) f = hOp lam f) ∧
      (∀ (lam : Int) (f : Series), casimirOp lam f = pScale (lam * (lam + 2)) f) ∧
      (∀ (lam : Nat) (f : Series), (∀ k, lam < k → f k = 0) →
        (∀ k, lam < k → eOp f k = 0) ∧
        (∀ k, lam < k → hOp (lam : Int) f k = 0) ∧
        (∀ k, lam < k → fOp (lam : Int) f k = 0))) ∧
    ((∀ (n : Nat) (x y z : Int), 1 ≤ n →
        (n : Int) * intPow x (n - 1) = 0 →
        (n : Int) * intPow y (n - 1) = 0 →
        -((n : Int) * intPow z (n - 1)) = 0 →
        x = 0 ∧ y = 0 ∧ z = 0) ∧
      (∀ (n : Nat) (x y z : Int), 1 ≤ n →
        x * ((n : Int) * intPow x (n - 1)) +
        y * ((n : Int) * intPow y (n - 1)) +
        z * (-((n : Int) * intPow z (n - 1))) =
        (n : Int) * (intPow x n + intPow y n - intPow z n)) ∧
      (∀ (n : Nat) (x y z : Int),
        intPow y (n - 1) * ((n : Int) * intPow x (n - 1)) -
        intPow x (n - 1) * ((n : Int) * intPow y (n - 1)) = 0 ∧
        intPow z (n - 1) * ((n : Int) * intPow x (n - 1)) +
        intPow x (n - 1) * (-((n : Int) * intPow z (n - 1))) = 0 ∧
        intPow z (n - 1) * ((n : Int) * intPow y (n - 1)) +
        intPow y (n - 1) * (-((n : Int) * intPow z (n - 1))) = 0) ∧
      (∀ (n k : Nat), 1 ≤ n →
        fermatOp n ((k * n : Nat) : Int) (oneMinusXPow n k) = zeroSeries))
    := by
  have HK : ∀ (lam : Int) (f : OMA.S_mo_245014.Series) (k : Nat),
      OMA.S_mo_245014.hOp lam f k = (lam - 2 * (k : Int)) * f k := by
    intro lam f k
    cases k with
    | zero =>
      show lam * f 0 - 2 * 0 = (lam - 2 * ((0 : Nat) : Int)) * f 0
      push_cast
      ring
    | succ j =>
      show lam * f (j + 1) - 2 * (((j + 1 : Nat) : Int) * f (j + 1))
          = (lam - 2 * ((j + 1 : Nat) : Int)) * f (j + 1)
      ring
  have F0 : ∀ (lam : Int) (f : OMA.S_mo_245014.Series), OMA.S_mo_245014.fOp lam f 0 = 0 := by
    intro lam f
    show lam * 0 - 0 = 0
    ring
  have FS : ∀ (lam : Int) (f : OMA.S_mo_245014.Series) (k : Nat),
      OMA.S_mo_245014.fOp lam f (k + 1) = (lam - (k : Int)) * f k := by
    intro lam f k
    cases k with
    | zero =>
      show lam * f 0 - 0 = (lam - ((0 : Nat) : Int)) * f 0
      push_cast
      ring
    | succ j =>
      show lam * f (j + 1) - ((j + 1 : Nat) : Int) * f (j + 1)
          = (lam - ((j + 1 : Nat) : Int)) * f (j + 1)
      ring
  have hB : ∀ (n : Nat) (f : OMA.S_mo_245014.Series), 1 ≤ n →
      OMA.S_mo_245014.dOp (OMA.S_mo_245014.xPowMul n f)
        = OMA.S_mo_245014.pAdd (OMA.S_mo_245014.pScale (n : Int) (OMA.S_mo_245014.xPowMul (n - 1) f)) (OMA.S_mo_245014.xPowMul n (OMA.S_mo_245014.dOp f)) := by
    intro n f hn
    funext k
    show ((k + 1 : Nat) : Int) * (if k + 1 < n then 0 else f (k + 1 - n))
        = (n : Int) * (if k < n - 1 then 0 else f (k - (n - 1)))
          + (if k < n then 0 else ((k - n + 1 : Nat) : Int) * f (k - n + 1))
    by_cases h1 : k + 1 < n
    · rw [if_pos h1, if_pos (by omega : k < n - 1), if_pos (by omega : k < n)]
      ring
    · by_cases h2 : k < n
      · have e1 : k + 1 - n = k - (n - 1) := by omega
        have e2 : ((k + 1 : Nat) : Int) = (n : Int) := by omega
        rw [if_neg h1, if_neg (by omega : ¬ k < n - 1), if_pos h2, e1, e2]
        ring
      · have e1 : k - (n - 1) = k + 1 - n := by omega
        have e3 : k - n + 1 = k + 1 - n := by omega
        have e5 : ((k + 1 - n : Nat) : Int) = ((k + 1 : Nat) : Int) - (n : Int) := by omega
        rw [if_neg h1, if_neg (by omega : ¬ k < n - 1), if_neg h2, e1, e3, e5]
        ring
  have IP0 : ∀ (m : Nat) (x : Int), OMA.S_mo_245014.intPow x m = 0 → x = 0 := by
    intro m
    induction m with
    | zero =>
      intro x h
      have h' : (1 : Int) = 0 := h
      omega
    | succ m ih =>
      intro x h
      have h' : x * OMA.S_mo_245014.intPow x m = 0 := h
      rcases mul_eq_zero.mp h' with h1 | h1
      · exact h1
      · exact ih x h1
  have NZ : ∀ (n : Nat) (w : Int), 1 ≤ n → (n : Int) * OMA.S_mo_245014.intPow w (n - 1) = 0 → w = 0 := by
    intro n w hn h
    have hn' : (n : Int) ≠ 0 := by omega
    rcases mul_eq_zero.mp h with h1 | h1
    · exact absurd h1 hn'
    · exact IP0 _ w h1
  have IPS : ∀ (n : Nat) (w : Int), 1 ≤ n → OMA.S_mo_245014.intPow w n = w * OMA.S_mo_245014.intPow w (n - 1) := by
    intro n w hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    show w * OMA.S_mo_245014.intPow w m = w * OMA.S_mo_245014.intPow w (m + 1 - 1)
    rw [Nat.add_sub_cancel]
  have hFer : ∀ (n k : Nat), 1 ≤ n →
      OMA.S_mo_245014.fermatOp n ((k * n : Nat) : Int) (OMA.S_mo_245014.oneMinusXPow n k) = OMA.S_mo_245014.zeroSeries := by
    intro n k hn
    induction k with
    | zero =>
      have DU : ∀ j : Nat, OMA.S_mo_245014.dOp OMA.S_mo_245014.unitSeries j = 0 := by
        intro j
        show ((j + 1 : Nat) : Int) * (if j + 1 == 0 then 1 else 0) = 0
        simp
      funext j
      show (OMA.S_mo_245014.dOp OMA.S_mo_245014.unitSeries j - (if j < n then 0 else OMA.S_mo_245014.dOp OMA.S_mo_245014.unitSeries (j - n)))
          + ((0 * n : Nat) : Int) * OMA.S_mo_245014.xPowMul (n - 1) OMA.S_mo_245014.unitSeries j = 0
      have e2 : (if j < n then (0 : Int) else OMA.S_mo_245014.dOp OMA.S_mo_245014.unitSeries (j - n)) = 0 := by
        by_cases h : j < n
        · rw [if_pos h]
        · rw [if_neg h]
          exact DU (j - n)
      have e3 : ((0 * n : Nat) : Int) = 0 := by simp
      rw [DU j, e2, e3]
      ring
    | succ k ih =>
      have ih1 : ∀ j : Nat, OMA.S_mo_245014.dOp (OMA.S_mo_245014.oneMinusXPow n k) j - OMA.S_mo_245014.xPowMul n (OMA.S_mo_245014.dOp (OMA.S_mo_245014.oneMinusXPow n k)) j
          + ((k * n : Nat) : Int) * OMA.S_mo_245014.xPowMul (n - 1) (OMA.S_mo_245014.oneMinusXPow n k) j = 0 := fun j => congrFun ih j
      have ih2 : ∀ j : Nat, OMA.S_mo_245014.xPowMul n (OMA.S_mo_245014.dOp (OMA.S_mo_245014.oneMinusXPow n k)) j - OMA.S_mo_245014.xPowMul n (OMA.S_mo_245014.xPowMul n (OMA.S_mo_245014.dOp (OMA.S_mo_245014.oneMinusXPow n k))) j
          + ((k * n : Nat) : Int) * OMA.S_mo_245014.xPowMul n (OMA.S_mo_245014.xPowMul (n - 1) (OMA.S_mo_245014.oneMinusXPow n k)) j = 0 := by
        intro j
        show (if j < n then 0 else OMA.S_mo_245014.dOp (OMA.S_mo_245014.oneMinusXPow n k) (j - n))
            - (if j < n then 0 else OMA.S_mo_245014.xPowMul n (OMA.S_mo_245014.dOp (OMA.S_mo_245014.oneMinusXPow n k)) (j - n))
            + ((k * n : Nat) : Int) * (if j < n then 0 else OMA.S_mo_245014.xPowMul (n - 1) (OMA.S_mo_245014.oneMinusXPow n k) (j - n)) = 0
        by_cases h : j < n
        · rw [if_pos h, if_pos h, if_pos h]
          ring
        · rw [if_neg h, if_neg h, if_neg h]
          exact ih1 (j - n)
      have Pa : ∀ j : Nat, OMA.S_mo_245014.dOp (OMA.S_mo_245014.pSub (OMA.S_mo_245014.oneMinusXPow n k) (OMA.S_mo_245014.xPowMul n (OMA.S_mo_245014.oneMinusXPow n k))) j
          = OMA.S_mo_245014.dOp (OMA.S_mo_245014.oneMinusXPow n k) j - ((n : Int) * OMA.S_mo_245014.xPowMul (n - 1) (OMA.S_mo_245014.oneMinusXPow n k) j + OMA.S_mo_245014.xPowMul n (OMA.S_mo_245014.dOp (OMA.S_mo_245014.oneMinusXPow n k)) j) := by
        intro j
        have e' : ((j + 1 : Nat) : Int) * OMA.S_mo_245014.xPowMul n (OMA.S_mo_245014.oneMinusXPow n k) (j + 1)
            = (n : Int) * OMA.S_mo_245014.xPowMul (n - 1) (OMA.S_mo_245014.oneMinusXPow n k) j + OMA.S_mo_245014.xPowMul n (OMA.S_mo_245014.dOp (OMA.S_mo_245014.oneMinusXPow n k)) j :=
          congrFun (hB n (OMA.S_mo_245014.oneMinusXPow n k) hn) j
        show ((j + 1 : Nat) : Int) * ((OMA.S_mo_245014.oneMinusXPow n k) (j + 1) - OMA.S_mo_245014.xPowMul n (OMA.S_mo_245014.oneMinusXPow n k) (j + 1))
            = ((j + 1 : Nat) : Int) * (OMA.S_mo_245014.oneMinusXPow n k) (j + 1)
              - ((n : Int) * OMA.S_mo_245014.xPowMul (n - 1) (OMA.S_mo_245014.oneMinusXPow n k) j + OMA.S_mo_245014.xPowMul n (OMA.S_mo_245014.dOp (OMA.S_mo_245014.oneMinusXPow n k)) j)
        linear_combination (-1 : Int) * e'
      have Pb : ∀ j : Nat, OMA.S_mo_245014.xPowMul n (OMA.S_mo_245014.dOp (OMA.S_mo_245014.pSub (OMA.S_mo_245014.oneMinusXPow n k) (OMA.S_mo_245014.xPowMul n (OMA.S_mo_245014.oneMinusXPow n k)))) j
          = OMA.S_mo_245014.xPowMul n (OMA.S_mo_245014.dOp (OMA.S_mo_245014.oneMinusXPow n k)) j - ((n : Int) * OMA.S_mo_245014.xPowMul n (OMA.S_mo_245014.xPowMul (n - 1) (OMA.S_mo_245014.oneMinusXPow n k)) j
              + OMA.S_mo_245014.xPowMul n (OMA.S_mo_245014.xPowMul n (OMA.S_mo_245014.dOp (OMA.S_mo_245014.oneMinusXPow n k))) j) := by
        intro j
        show (if j < n then 0 else OMA.S_mo_245014.dOp (OMA.S_mo_245014.pSub (OMA.S_mo_245014.oneMinusXPow n k) (OMA.S_mo_245014.xPowMul n (OMA.S_mo_245014.oneMinusXPow n k))) (j - n))
            = (if j < n then 0 else OMA.S_mo_245014.dOp (OMA.S_mo_245014.oneMinusXPow n k) (j - n))
              - ((n : Int) * (if j < n then 0 else OMA.S_mo_245014.xPowMul (n - 1) (OMA.S_mo_245014.oneMinusXPow n k) (j - n))
                + (if j < n then 0 else OMA.S_mo_245014.xPowMul n (OMA.S_mo_245014.dOp (OMA.S_mo_245014.oneMinusXPow n k)) (j - n)))
        by_cases h : j < n
        · rw [if_pos h, if_pos h, if_pos h, if_pos h]
          ring
        · rw [if_neg h, if_neg h, if_neg h, if_neg h]
          exact Pa (j - n)
      have Pc : ∀ j : Nat, OMA.S_mo_245014.xPowMul (n - 1) (OMA.S_mo_245014.pSub (OMA.S_mo_245014.oneMinusXPow n k) (OMA.S_mo_245014.xPowMul n (OMA.S_mo_245014.oneMinusXPow n k))) j
          = OMA.S_mo_245014.xPowMul (n - 1) (OMA.S_mo_245014.oneMinusXPow n k) j - OMA.S_mo_245014.xPowMul (n - 1) (OMA.S_mo_245014.xPowMul n (OMA.S_mo_245014.oneMinusXPow n k)) j := by
        intro j
        show (if j < n - 1 then 0 else ((OMA.S_mo_245014.oneMinusXPow n k) (j - (n - 1)) - OMA.S_mo_245014.xPowMul n (OMA.S_mo_245014.oneMinusXPow n k) (j - (n - 1))))
            = (if j < n - 1 then 0 else (OMA.S_mo_245014.oneMinusXPow n k) (j - (n - 1)))
              - (if j < n - 1 then 0 else OMA.S_mo_245014.xPowMul n (OMA.S_mo_245014.oneMinusXPow n k) (j - (n - 1)))
        by_cases h : j < n - 1
        · have a1 : (if j < n - 1 then (0 : Int)
              else ((OMA.S_mo_245014.oneMinusXPow n k) (j - (n - 1)) - OMA.S_mo_245014.xPowMul n (OMA.S_mo_245014.oneMinusXPow n k) (j - (n - 1)))) = 0 := if_pos h
          have a2 : (if j < n - 1 then (0 : Int) else (OMA.S_mo_245014.oneMinusXPow n k) (j - (n - 1))) = 0 := if_pos h
          have a3 : (if j < n - 1 then (0 : Int) else OMA.S_mo_245014.xPowMul n (OMA.S_mo_245014.oneMinusXPow n k) (j - (n - 1))) = 0 := if_pos h
          linarith
        · rw [if_neg h, if_neg h, if_neg h]
      have Pd : ∀ j : Nat, OMA.S_mo_245014.xPowMul (n - 1) (OMA.S_mo_245014.xPowMul n (OMA.S_mo_245014.oneMinusXPow n k)) j
          = OMA.S_mo_245014.xPowMul n (OMA.S_mo_245014.xPowMul (n - 1) (OMA.S_mo_245014.oneMinusXPow n k)) j := by
        intro j
        show (if j < n - 1 then 0 else (if j - (n - 1) < n then 0 else (OMA.S_mo_245014.oneMinusXPow n k) (j - (n - 1) - n)))
            = (if j < n then 0 else (if j - n < n - 1 then 0 else (OMA.S_mo_245014.oneMinusXPow n k) (j - n - (n - 1))))
        by_cases h1 : j < n - 1
        · rw [if_pos h1, if_pos (by omega : j < n)]
        · by_cases h2 : j - (n - 1) < n
          · rw [if_neg h1, if_pos h2]
            by_cases h3 : j < n
            · rw [if_pos h3]
            · rw [if_neg h3, if_pos (by omega : j - n < n - 1)]
          · have e : j - (n - 1) - n = j - n - (n - 1) := by omega
            rw [if_neg h1, if_neg h2, if_neg (by omega : ¬ j < n),
              if_neg (by omega : ¬ j - n < n - 1), e]
      funext j
      show (OMA.S_mo_245014.dOp (OMA.S_mo_245014.pSub (OMA.S_mo_245014.oneMinusXPow n k) (OMA.S_mo_245014.xPowMul n (OMA.S_mo_245014.oneMinusXPow n k))) j - OMA.S_mo_245014.xPowMul n (OMA.S_mo_245014.dOp (OMA.S_mo_245014.pSub (OMA.S_mo_245014.oneMinusXPow n k) (OMA.S_mo_245014.xPowMul n (OMA.S_mo_245014.oneMinusXPow n k)))) j)
          + (((k + 1) * n : Nat) : Int) * OMA.S_mo_245014.xPowMul (n - 1) (OMA.S_mo_245014.pSub (OMA.S_mo_245014.oneMinusXPow n k) (OMA.S_mo_245014.xPowMul n (OMA.S_mo_245014.oneMinusXPow n k))) j = 0
      have ec : (((k + 1) * n : Nat) : Int) = ((k * n : Nat) : Int) + (n : Int) := by
        push_cast
        ring
      rw [Pa j, Pb j, Pc j, Pd j]
      linear_combination ih1 j - ih2 j
        + (OMA.S_mo_245014.xPowMul (n - 1) (OMA.S_mo_245014.oneMinusXPow n k) j - OMA.S_mo_245014.xPowMul n (OMA.S_mo_245014.xPowMul (n - 1) (OMA.S_mo_245014.oneMinusXPow n k)) j) * ec
  refine ⟨⟨?_, hB⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, hFer⟩
  · intro f
    funext k
    cases k with
    | zero =>
      show ((0 + 1 : Nat) : Int) * f 0 - 0 = f 0
      push_cast
      ring
    | succ j =>
      show ((j + 1 + 1 : Nat) : Int) * f (j + 1) - ((j + 1 : Nat) : Int) * f (j + 1) = f (j + 1)
      push_cast
      ring
  · intro lam f
    funext k
    show OMA.S_mo_245014.hOp lam (OMA.S_mo_245014.eOp f) k - ((k + 1 : Nat) : Int) * OMA.S_mo_245014.hOp lam f (k + 1)
        = 2 * (((k + 1 : Nat) : Int) * f (k + 1))
    rw [HK, HK]
    show (lam - 2 * (k : Int)) * (((k + 1 : Nat) : Int) * f (k + 1))
        - ((k + 1 : Nat) : Int) * ((lam - 2 * ((k + 1 : Nat) : Int)) * f (k + 1)) = _
    push_cast
    ring
  · intro lam f
    funext k
    cases k with
    | zero =>
      show OMA.S_mo_245014.hOp lam (OMA.S_mo_245014.fOp lam f) 0 - OMA.S_mo_245014.fOp lam (OMA.S_mo_245014.hOp lam f) 0 = -2 * OMA.S_mo_245014.fOp lam f 0
      rw [HK, F0, F0]
      ring
    | succ j =>
      show OMA.S_mo_245014.hOp lam (OMA.S_mo_245014.fOp lam f) (j + 1) - OMA.S_mo_245014.fOp lam (OMA.S_mo_245014.hOp lam f) (j + 1)
          = -2 * OMA.S_mo_245014.fOp lam f (j + 1)
      rw [HK, FS, FS, HK]
      push_cast
      ring
  · intro lam f
    funext k
    cases k with
    | zero =>
      show ((0 + 1 : Nat) : Int) * OMA.S_mo_245014.fOp lam f (0 + 1) - OMA.S_mo_245014.fOp lam (OMA.S_mo_245014.eOp f) 0 = OMA.S_mo_245014.hOp lam f 0
      rw [FS, F0, HK]
      push_cast
      ring
    | succ j =>
      show ((j + 1 + 1 : Nat) : Int) * OMA.S_mo_245014.fOp lam f (j + 1 + 1) - OMA.S_mo_245014.fOp lam (OMA.S_mo_245014.eOp f) (j + 1)
          = OMA.S_mo_245014.hOp lam f (j + 1)
      rw [FS, FS, HK]
      show ((j + 1 + 1 : Nat) : Int) * ((lam - ((j + 1 : Nat) : Int)) * f (j + 1))
          - (lam - (j : Int)) * (((j + 1 : Nat) : Int) * f (j + 1)) = _
      push_cast
      ring
  · intro lam f
    funext k
    cases k with
    | zero =>
      show OMA.S_mo_245014.hOp lam (OMA.S_mo_245014.hOp lam f) 0 + 2 * OMA.S_mo_245014.hOp lam f 0 + 4 * OMA.S_mo_245014.fOp lam (OMA.S_mo_245014.eOp f) 0
          = lam * (lam + 2) * f 0
      rw [HK, HK, F0]
      push_cast
      ring
    | succ j =>
      show OMA.S_mo_245014.hOp lam (OMA.S_mo_245014.hOp lam f) (j + 1) + 2 * OMA.S_mo_245014.hOp lam f (j + 1)
          + 4 * OMA.S_mo_245014.fOp lam (OMA.S_mo_245014.eOp f) (j + 1) = lam * (lam + 2) * f (j + 1)
      rw [HK, HK, FS]
      show (lam - 2 * ((j + 1 : Nat) : Int)) * ((lam - 2 * ((j + 1 : Nat) : Int)) * f (j + 1))
          + 2 * ((lam - 2 * ((j + 1 : Nat) : Int)) * f (j + 1))
          + 4 * ((lam - (j : Int)) * (((j + 1 : Nat) : Int) * f (j + 1))) = _
      push_cast
      ring
  · intro lam f hf
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      show ((k + 1 : Nat) : Int) * f (k + 1) = 0
      rw [hf (k + 1) (by omega), mul_zero]
    · intro k hk
      rw [HK, hf k hk, mul_zero]
    · intro k hk
      cases k with
      | zero => omega
      | succ j =>
        rw [FS]
        by_cases h : lam < j
        · rw [hf j h, mul_zero]
        · have e : lam = j := by omega
          rw [e, sub_self, zero_mul]
  · intro n x y z hn hx hy hz
    exact ⟨NZ n x hn hx, NZ n y hn hy, NZ n z hn (neg_eq_zero.mp hz)⟩
  · intro n x y z hn
    rw [IPS n x hn, IPS n y hn, IPS n z hn]
    ring
  · intro n x y z
    exact ⟨by ring, by ring, by ring⟩

end OMA.MO245014

theorem OMA.solution : type_of% @OMA.S_mo_245014.main := by
  exact OMA.MO245014.main'
