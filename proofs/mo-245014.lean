import OMAStatements.S_mo_245014

namespace OMA.S_mo_245014_Proof

open OMA.S_mo_245014

private lemma intPow_eq_zero {x : Int} {m : Nat} (h : intPow x m = 0) : x = 0 := by
  induction m with
  | zero => simp [intPow] at h
  | succ m ih =>
    simp only [intPow] at h
    rcases Int.mul_eq_zero.mp h with rfl | h'
    · rfl
    · exact ih h'

private lemma dOp_xPowMul (n : Nat) (f : Series) (hn : 1 ≤ n) :
    dOp (xPowMul n f) = pAdd (pScale (n : Int) (xPowMul (n - 1) f)) (xPowMul n (dOp f)) := by
  funext k
  simp only [dOp, xPowMul, pAdd, pScale]
  by_cases h1 : k + 1 < n
  · have h2 : k < n - 1 := by omega
    have h3 : k < n := by omega
    simp only [h1, h2, h3, ↓reduceIte]
    ring
  · by_cases h2 : k < n
    · have h3 : ¬(k < n - 1) := by omega
      have h4 : k + 1 - n = 0 := by omega
      have h5 : k - (n - 1) = 0 := by omega
      have h6 : k + 1 = n := by omega
      simp only [h1, h2, h3, h4, h5, ↓reduceIte]
      rw [h6]
      ring
    · have h3 : ¬(k < n - 1) := by omega
      have h4 : k + 1 - n = k - n + 1 := by omega
      have h5 : k - (n - 1) = k - n + 1 := by omega
      simp only [h1, h2, h3, h4, h5, ↓reduceIte]
      have hcast : ((k - n + 1 : Nat) : Int) + (n : Int) = ((k + 1 : Nat) : Int) := by omega
      rw [← hcast]
      ring

private lemma dOp_pSub (f g : Series) : dOp (pSub f g) = pSub (dOp f) (dOp g) := by
  funext k
  simp only [dOp, pSub]
  ring

private lemma xPowMul_pSub (n : Nat) (f g : Series) :
    xPowMul n (pSub f g) = pSub (xPowMul n f) (xPowMul n g) := by
  funext k
  simp only [xPowMul, pSub]
  split <;> ring

private lemma fermatOp_oneMinusXPow (n k : Nat) (hn : 1 ≤ n) :
    fermatOp n ((k * n : Nat) : Int) (oneMinusXPow n k) = zeroSeries := by
  induction k with
  | zero =>
    funext m
    simp only [fermatOp, oneMinusXPow, pAdd, pSub, pScale, dOp, xPowMul, unitSeries, zeroSeries,
      Nat.cast_zero, zero_mul, add_zero]
    split <;> simp_all
  | succ k ih =>
    funext m
    have hih := congrFun ih m
    have hih_shift : ∀ j, fermatOp n ((k * n : Nat) : Int) (oneMinusXPow n k) j = 0 :=
      fun j => congrFun ih j
    have hd : dOp (oneMinusXPow n (k + 1)) =
        pSub (dOp (oneMinusXPow n k))
          (pAdd (pScale (n : Int) (xPowMul (n - 1) (oneMinusXPow n k)))
            (xPowMul n (dOp (oneMinusXPow n k)))) := by
      rw [oneMinusXPow, dOp_pSub, dOp_xPowMul n _ hn]
    have hfm : ∀ j, dOp (oneMinusXPow n k) j - xPowMul n (dOp (oneMinusXPow n k)) j =
        -((k * n : Nat) : Int) * xPowMul (n - 1) (oneMinusXPow n k) j := by
      intro j
      have hj := hih_shift j
      simp only [fermatOp, pAdd, pSub, pScale] at hj
      rw [neg_mul]
      omega
    have hd_val : dOp (oneMinusXPow n (k + 1)) m =
        -(((k + 1) * n : Nat) : Int) * xPowMul (n - 1) (oneMinusXPow n k) m := by
      have h1 := congrFun hd m
      simp only [pSub, pAdd, pScale] at h1
      have h2 := hfm m
      have hcast : ((k * n : Nat) : Int) + (n : Int) = (((k + 1) * n : Nat) : Int) := by
        push_cast; ring
      rw [h1]
      calc
        dOp (oneMinusXPow n k) m - ((n : Int) * xPowMul (n - 1) (oneMinusXPow n k) m +
            xPowMul n (dOp (oneMinusXPow n k)) m)
            = (dOp (oneMinusXPow n k) m - xPowMul n (dOp (oneMinusXPow n k)) m) -
              (n : Int) * xPowMul (n - 1) (oneMinusXPow n k) m := by ring
        _ = -((k * n : Nat) : Int) * xPowMul (n - 1) (oneMinusXPow n k) m -
              (n : Int) * xPowMul (n - 1) (oneMinusXPow n k) m := by rw [h2]
        _ = -(((k * n : Nat) : Int) + (n : Int)) * xPowMul (n - 1) (oneMinusXPow n k) m := by ring
        _ = -(((k + 1) * n : Nat) : Int) * xPowMul (n - 1) (oneMinusXPow n k) m := by rw [hcast]
    simp only [fermatOp, pAdd, pSub, pScale, zeroSeries]
    rw [hd_val]
    have hshift_d : xPowMul n (dOp (oneMinusXPow n (k + 1))) m =
        -(((k + 1) * n : Nat) : Int) * xPowMul n (xPowMul (n - 1) (oneMinusXPow n k)) m := by
      simp only [xPowMul]
      split
      · ring
      · have h1 := congrFun hd (m - n)
        simp only [pSub, pAdd, pScale] at h1
        have h2 := hfm (m - n)
        have hcast : ((k * n : Nat) : Int) + (n : Int) = (((k + 1) * n : Nat) : Int) := by
          push_cast; ring
        rw [h1]
        calc
          dOp (oneMinusXPow n k) (m - n) -
              ((n : Int) * xPowMul (n - 1) (oneMinusXPow n k) (m - n) +
                xPowMul n (dOp (oneMinusXPow n k)) (m - n))
              = (dOp (oneMinusXPow n k) (m - n) - xPowMul n (dOp (oneMinusXPow n k)) (m - n)) -
                (n : Int) * xPowMul (n - 1) (oneMinusXPow n k) (m - n) := by ring
          _ = -((k * n : Nat) : Int) * xPowMul (n - 1) (oneMinusXPow n k) (m - n) -
                (n : Int) * xPowMul (n - 1) (oneMinusXPow n k) (m - n) := by rw [h2]
          _ = -(((k * n : Nat) : Int) + (n : Int)) *
                xPowMul (n - 1) (oneMinusXPow n k) (m - n) := by ring
          _ = -(((k + 1) * n : Nat) : Int) *
                xPowMul (n - 1) (oneMinusXPow n k) (m - n) := by rw [hcast]
    have hcomm : xPowMul (n - 1) (xPowMul n (oneMinusXPow n k)) m =
        xPowMul n (xPowMul (n - 1) (oneMinusXPow n k)) m := by
      simp only [xPowMul]
      by_cases h1 : m < n - 1
      · have h2 : m < n := by omega
        simp [h1, h2]
      · by_cases h2 : m < n
        · have h3 : m - (n - 1) < n := by omega
          simp [h1, h2, h3]
        · by_cases h3 : m - (n - 1) < n
          · have h4 : m - n < n - 1 := by omega
            simp [h1, h2, h3, h4]
          · have h4 : ¬(m - n < n - 1) := by omega
            have h5 : m - (n - 1) - n = m - n - (n - 1) := by omega
            simp [h1, h2, h3, h4, h5]
    rw [hshift_d, oneMinusXPow, xPowMul_pSub, pSub, hcomm]
    ring

end OMA.S_mo_245014_Proof

theorem OMA.solution : type_of% @OMA.S_mo_245014.main := by
  open OMA.S_mo_245014 OMA.S_mo_245014_Proof in
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro f
    funext k
    cases k <;> simp [commOp, pSub, dOp, xMul] <;> ring
  · exact dOp_xPowMul
  · intro lam f
    funext k
    cases k <;> simp [commOp, pSub, pScale, hOp, eOp, dOp, xMul] <;> ring
  · intro lam f
    funext k
    cases k with
    | zero => simp [commOp, pSub, pScale, hOp, fOp, dOp, xMul]
    | succ k =>
      cases k <;> simp [commOp, pSub, pScale, hOp, fOp, dOp, xMul] <;> ring
  · intro lam f
    funext k
    cases k with
    | zero => simp [commOp, pSub, pScale, hOp, eOp, fOp, dOp, xMul]
    | succ k =>
      cases k <;> simp [commOp, pSub, pScale, hOp, eOp, fOp, dOp, xMul] <;> ring
  · intro lam f
    funext k
    cases k with
    | zero => simp [casimirOp, pAdd, pSub, pScale, hOp, eOp, fOp, dOp, xMul]; ring
    | succ k =>
      cases k <;> simp [casimirOp, pAdd, pSub, pScale, hOp, eOp, fOp, dOp, xMul] <;> ring
  · intro lam f hf
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      simp only [eOp, dOp, hf (k + 1) (by omega), mul_zero]
    · intro k hk
      cases k with
      | zero => omega
      | succ k =>
        simp only [hOp, pSub, pScale, xMul, dOp, hf (k + 1) hk, mul_zero, sub_zero]
    · intro k hk
      cases k with
      | zero => omega
      | succ k =>
        cases k with
        | zero =>
          have hlam : lam = 0 := by omega
          subst hlam
          simp [fOp, pSub, pScale, xMul, dOp]
        | succ k =>
          simp only [fOp, pSub, pScale, xMul, dOp]
          by_cases hkl : lam < k + 1
          · rw [hf (k + 1) hkl]; ring
          · have heq : lam = k + 1 := by omega
            subst heq
            push_cast
            ring
  · intro n x y z hn hx hy hz
    have hn0 : (n : Int) ≠ 0 := by omega
    have hx0 : intPow x (n - 1) = 0 := (Int.mul_eq_zero.mp hx).resolve_left hn0
    have hy0 : intPow y (n - 1) = 0 := (Int.mul_eq_zero.mp hy).resolve_left hn0
    have hz0 : intPow z (n - 1) = 0 := (Int.mul_eq_zero.mp (by omega)).resolve_left hn0
    exact ⟨intPow_eq_zero hx0, intPow_eq_zero hy0, intPow_eq_zero hz0⟩
  · intro n x y z hn
    cases n with
    | zero => omega
    | succ n =>
      simp only [Nat.add_sub_cancel, intPow]
      ring
  · intro n x y z
    exact ⟨by ring, by ring, by ring⟩
  · exact fermatOp_oneMinusXPow
