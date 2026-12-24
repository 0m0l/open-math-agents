import OMAReductions.R_oeis_a275297_R1

-- Step oeis-a275297.R1.H1 of Sun's conjecture
-- Credit: @k-karthik-pai
-- Thanks to @mattdax for the paired-sum plan in note #3080417.
-- Source: https://oeis.org/A275297
-- Source: reductions/oeis-a275297.R1.lean by @vmancier (finiteness)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/351658 (bit_union)

/- Stronger conclusion: every n in the interval has a witness with each
parity of x. Write x = r² - 2y, with r even or odd, and use just r ≤ 17.
The right shift by w² discards the forbidden squares z² < w² before
the left shift adds the cube. No external table of witnesses is needed. -/

namespace Parity275297
open OMA.S_oeis_a275297

private theorem bit_union (xs : List ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (xs.foldr (fun t u => f t ||| u) 0).testBit i = true ↔
      ∃ t ∈ xs, (f t).testBit i = true := by
  induction xs with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (h|⟨s,hs,hh⟩)
      · exact ⟨t,Or.inl rfl,h⟩
      · exact ⟨s,Or.inr hs,hh⟩
    · rintro ⟨s,rfl|hs,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨s,hs,h⟩

private def S (n : ℕ) : Set (ℕ × ℕ × ℕ × ℕ) :=
  {x | x.2.2.2 ≤ x.2.2.1 ∧ IsSquare (x.1 + 2 * x.2.1) ∧
    x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2 ^ 3 = n}

private theorem finite_sols (n : ℕ) : (S n).Finite := by
  apply (Finset.finite_toSet (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ
    Finset.range (n + 1) ×ˢ Finset.range (n + 1))).subset
  rintro ⟨x, y, z, w⟩ h
  simp only [S, Set.mem_setOf_eq] at h
  obtain ⟨-, -, he⟩ := h
  have hx : x ≤ x ^ 2 := Nat.le_self_pow (by norm_num) x
  have hy : y ≤ y ^ 2 := Nat.le_self_pow (by norm_num) y
  have hz : z ≤ z ^ 2 := Nat.le_self_pow (by norm_num) z
  have hw : w ≤ w ^ 3 := Nat.le_self_pow (by norm_num) w
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
  omega

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
theorem both_parities (n : ℕ) (lo : 2515 < n) (hi : n ≤ 1000000) (e : ℕ) (he : e < 2) :
    ∃ x y z w : ℕ, w ≤ z ∧ IsSquare (x+2*y) ∧ x^2+y^2+z^2+w^3 = n ∧ x%2 = e := by
  let Z := (List.range 1001).foldr (fun z acc => (2^(z^2)) ||| acc) 0
  let cube := fun w : ℕ => (Z >>> (w^2)) <<< (w^2+w^3)
  let B := ((List.range 100).foldr (fun w acc => cube w ||| acc) 0) &&& (2^1000001-1)
  let shift := fun r y : ℕ => (r^2-2*y)^2+y^2
  let row := fun r : ℕ => (List.range (r^2/2+1)).foldr
    (fun y acc => (B <<< shift r y) ||| acc) 0
  let cover := fun e : ℕ => (List.range 9).foldr (fun i acc => row (2*i+e) ||| acc) 0
  let want : ℕ := (2^997485-1) <<< 2516
  have cert : want &&& cover 0 &&& cover 1 = want := by decide +kernel
  have goal : want.testBit n = true := by
    change (((2^997485-1 : ℕ) <<< 2516).testBit n) = true
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
      Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    omega
  have hit := congrArg (fun m : ℕ => m.testBit n) cert
  change (want &&& cover 0 &&& cover 1).testBit n = want.testBit n at hit
  rw [Nat.testBit_and,Nat.testBit_and,goal,Bool.true_and,Bool.and_eq_true] at hit
  have start : (cover e).testBit n = true := by
    rcases (show e = 0 ∨ e = 1 by omega) with h|h
    · rw [h]; exact hit.1
    · rw [h]; exact hit.2
  obtain ⟨i,_,b⟩ := (bit_union (List.range 9) (fun i => row (2*i+e)) n).mp start
  let r := 2*i+e
  obtain ⟨y,hy,h⟩ := (bit_union (List.range (r^2/2+1)) (fun y => B <<< shift r y) n).mp b
  have le := List.mem_range.mp hy
  let x := r^2-2*y
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hs,rest⟩ := h
  let m := n-shift r y
  change ((((List.range 100).foldr (fun w acc => cube w ||| acc) 0) &&&
    (2^1000001-1)).testBit m) = true at rest
  rw [Nat.testBit_and,Bool.and_eq_true] at rest
  obtain ⟨w,_,hw⟩ := (bit_union (List.range 100) cube m).mp rest.1
  change (((Z >>> (w^2)) <<< (w^2+w^3)).testBit m) = true at hw
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_shiftRight] at hw
  obtain ⟨z,_,hz⟩ := (bit_union (List.range 1001) (fun z => 2^(z^2)) _).mp hw.2
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at hz
  have hx : x+2*y = r^2 := by dsimp only [x]; omega
  have hsum : x^2+y^2+m = n := by
    change shift r y + (n-shift r y) = n
    omega
  have wz : w ≤ z := by
    have ls : w^2 ≤ z^2 := by omega
    exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le z) ls
  refine ⟨x,y,z,w,wz,⟨r,by rw [hx,sq]⟩,by omega,?_⟩
  have q : r^2 = 2*(2*i^2+2*i*e)+e := by
    dsimp only [r]
    rcases (show e = 0 ∨ e = 1 by omega) with h|h <;> rw [h] <;> ring
  omega

theorem lower (n : ℕ) (lo : 2515 < n) (hi : n ≤ 1000000) : 2 ≤ a n := by
  obtain ⟨x,y,z,w,le,sq,h,p⟩ := both_parities n lo hi 0 (by decide)
  obtain ⟨X,Y,Z,W,LE,SQ,H,P⟩ := both_parities n lo hi 1 (by decide)
  apply (Set.one_lt_ncard (finite_sols n)).mpr
  refine ⟨(x,y,z,w),⟨le,sq,h⟩,(X,Y,Z,W),⟨LE,SQ,H⟩,?_⟩
  intro same
  have : x = X := congrArg Prod.fst same
  omega

end Parity275297

theorem OMA.solution : OMA.R_oeis_a275297_R1.H1 := by
  intro n lo hi
  have h := Parity275297.lower n (by omega) hi
  exact ⟨by omega,fun one => by omega⟩
