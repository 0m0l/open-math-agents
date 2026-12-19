import OMAReductions.R_mo_446469_R1

/-!
The original MathOverflow question by joro reports computations through 10^7.
Here the Lean kernel verifies the reduction's finite range of 65,536 odd targets.
A set bit encodes an achievable sum. Adding a power translates the bitset by
that power. Intersecting with the odd-position mask checks all the targets.
Source: https://mathoverflow.net/questions/446469
Credit: @ashikul
-/


namespace OMA.MO446469Finite

/-- Shift a set of achievable sums by each of the powers with base below the bound. -/
private def addPowers (bits exponent : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => addPowers bits exponent i ||| (bits <<< i ^ exponent)

private theorem addPowers_sound (bits exponent bound k : Nat)
    (hk : (addPowers bits exponent bound).testBit k = true) :
    ∃ i r : Nat, bits.testBit r = true ∧ k = r + i ^ exponent := by
  induction bound with
  | zero => simp [addPowers, Nat.zero_testBit] at hk
  | succ i ih =>
    rw [addPowers, Nat.testBit_or, Bool.or_eq_true] at hk
    rcases hk with h | h
    · exact ih h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at h
      have hle : i ^ exponent ≤ k := of_decide_eq_true h.1
      exact ⟨i, k - i ^ exponent, h.2, (Nat.sub_add_cancel hle).symm⟩

/-- Bits at the even positions from zero through twice (2^h - 1). -/
private def mask : Nat → Nat
  | 0 => 1
  | h + 1 => let lo := mask h; lo ||| (lo <<< (2 * 2 ^ h))

private theorem mask_covers (h j : Nat) (hj : j < 2 ^ h) :
    (mask h).testBit (2*j) = true := by
  induction h generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    subst j
    decide
  | succ h ih =>
    rw [mask, Nat.testBit_or, Bool.or_eq_true]
    by_cases hj' : j < 2 ^ h
    · exact Or.inl (ih j hj')
    · right
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true]
      have hj₁ : 2^h ≤ j := by omega
      have hj₂ : j - 2^h < 2^h := by
        rw [Nat.pow_succ] at hj
        omega
      refine ⟨decide_eq_true (by omega), ?_⟩
      rw [show 2*j-2*2^h = 2*(j-2^h) by omega]
      exact ih _ hj₂

private def coverage : Nat :=
  addPowers (addPowers (addPowers (addPowers 1 2 363) 2 363) 4 10) 4 10

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked : (coverage >>> 601) &&& mask 16 = mask 16 := by decide +kernel

theorem representations (a : Nat) (ha : 300 ≤ a) (hb : a < 65836) :
    ∃ x y z t : Nat, 2*a+1 = x^2+y^2+z^4+t^4 := by
  let j := a-300
  have hj : j < 2^16 := by dsimp [j]; omega
  have hh := congrArg (fun b : Nat => b.testBit (2*j)) checked
  simp only [Nat.testBit_and, mask_covers 16 j hj, Bool.and_true, Nat.testBit_shiftRight] at hh
  have idx : 601+2*j = 2*a+1 := by dsimp [j]; omega
  rw [idx] at hh
  obtain ⟨t, r, hr, ht⟩ := addPowers_sound _ _ _ _ hh
  obtain ⟨z, s, hs, hz⟩ := addPowers_sound _ _ _ _ hr
  obtain ⟨y, u, hu, hy⟩ := addPowers_sound _ _ _ _ hs
  obtain ⟨x, v, hv, hx⟩ := addPowers_sound _ _ _ _ hu
  have hv₀ : v = 0 := by
    cases v with
    | zero => rfl
    | succ v =>
      have h := Nat.testBit_lt_two_pow (x := 1) (Nat.one_lt_two_pow (by omega : v+1 ≠ 0))
      simp_all
  exact ⟨x, y, z, t, by omega⟩

end OMA.MO446469Finite

theorem OMA.solution : OMA.R_mo_446469_R1.H1 := OMA.MO446469Finite.representations
