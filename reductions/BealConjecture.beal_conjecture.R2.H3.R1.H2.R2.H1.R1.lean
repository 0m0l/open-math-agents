import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2

/-! # Edwards residue conditions for the mixed dyadic square. -/

-- Credit: @papr1ka2
-- Apache-2.0
-- Edwards, J. reine angew. Math. 571 (2004), 213–236.
-- Numbering and signs follow Freitas and Stoll, Theorem 2.1 and Table 3
-- in The generalized Fermat equation x² + y³ = z²⁵.

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H1_R1

/-- A necessary residue condition for the square coordinate of any primitive
signed (2,3,5) triple with fourth-divisible X and odd Z. From the 27 Edwards
forms, 19 fail the mod-four test. Forms 3,4,17,18 give zero mod 29;
9,13 give the first mod-31 list; 21 and 24 give the two final alternatives.
The same sign must be used at every modulus. -/
def H1 : Prop := ∀ X Y Z : ℤ, Y.natAbs.Coprime Z.natAbs →
  X^2+Y^3+Z^5=0 → 4 ∣ X → Odd Z → ∃ w : ℤ, (w = X ∨ w = -X) ∧
    let r (m : ℕ) : ZMod m := w
    r 29 = 0 ∨
    (r 31).val ∈ [0,3,10,11,13,14,17,18,20,21,28] ∨
    ((r 31).val ∈ [0,1,2,6,8,10,11,13,14,19,21,25] ∧
      (((r 11).val ∈ [0,3,5,7,9] ∧ (r 25).val ∈ [0,1,5,7,8,9,16,17,18,20,24]) ∨
       ((r 7).val ∈ [0,1,3,5] ∧ (r 9).val ∈ [0,4,6,8] ∧ (r 11).val ∈ [0,3,4,5,6])))

/-- No signed power of two meets this residue condition. The bound 420
is a common period of two at the six odd moduli. -/
def H2 : Prop := ∀ (negative : Bool) (k : Fin 420),
  let r (m : ℕ) : ZMod m := if negative then -(2^k.val) else 2^k.val
  ¬ (
    r 29 = 0 ∨
    (r 31).val ∈ [0,3,10,11,13,14,17,18,20,21,28] ∨
    ((r 31).val ∈ [0,1,2,6,8,10,11,13,14,19,21,25] ∧
      (((r 11).val ∈ [0,3,5,7,9] ∧ (r 25).val ∈ [0,1,5,7,8,9,16,17,18,20,24]) ∨
       ((r 7).val ∈ [0,1,3,5] ∧ (r 9).val ∈ [0,4,6,8] ∧ (r 11).val ∈ [0,3,4,5,6]))))

lemma periodic {m : ℕ} (period : (2 : ZMod m)^420=1) (k : ℕ) :
    (2 : ZMod m)^k = 2^(k%420) := by
  conv_lhs => rw [← Nat.mod_add_div k 420]
  rw [pow_add, pow_mul, period, one_pow, mul_one]

set_option maxRecDepth 4096 in
theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2.H1 := by
  intro profiles sieve a b m ha hb _ oddb hab _ eqn
  have hm : 2 ≤ m := by
    by_contra! h
    have hlim := Nat.pow_le_pow_right (by decide : 0 < 2) (show m ≤ 1 by omega)
    have hsq := Nat.pow_le_pow_left hlim 2
    have hcube : 8 ≤ a^3 := Nat.pow_le_pow_left (show 2 ≤ a by omega) 3
    omega
  let X := (2 : ℤ)^m
  have signedEq : X^2+(-(a:ℤ))^3+(-(b:ℤ))^5=0 := by
    have e : (a:ℤ)^3+(b:ℤ)^5=((2:ℤ)^m)^2 := by exact_mod_cast eqn
    dsimp [X]; linarith
  have hfour : (4:ℤ) ∣ X := by
    change (2:ℤ)^2 ∣ (2:ℤ)^m
    exact pow_dvd_pow 2 hm
  obtain ⟨w,sign,fits⟩ := profiles X (-a) (-b)
    (by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hab) signedEq hfour
    (by exact (show Odd (b : ℤ) from by exact_mod_cast Nat.odd_iff.mpr oddb).neg)
  obtain ⟨s,hw⟩ : ∃ s : Bool, w = (if s then -X else X) := by
    rcases sign with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  have residue (q : ℕ) (per : (2:ZMod q)^420=1) :
      (w : ZMod q) = if s then -(2^(m%420)) else 2^(m%420) := by
    cases s <;> simp [hw, X, periodic per m]
  have reject := sieve s ⟨m%420,Nat.mod_lt _ (by decide)⟩
  dsimp only at fits reject
  apply reject
  simpa only [residue 7 (by decide +kernel), residue 9 (by decide +kernel), residue 11 (by decide +kernel),
    residue 25 (by decide +kernel), residue 29 (by decide +kernel), residue 31 (by decide +kernel)] using fits

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H1_R1
