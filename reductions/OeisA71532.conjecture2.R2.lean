import FormalConjectures.OEIS.«71532»

/-! Pair the increments in the (3/2)-power walk. A single cell of the
twelve-part partition of the orbit (3/8)(9/4)^j determines both increments.
A pair contributes +2 on cells 3,10,11, and -2 on their reflected cells
8,1,0. Only cells 2,6,7 can give an odd-index local minimum.
Credit: @LudovicTuncay -/
namespace OMA.R_OeisA71532_conjecture2_R2
open Finset OeisA71532

theorem step (n : ℕ) : a (n+1) = a n - (-1:ℤ)^(3^(n+1)/2^(n+1)) := by
  simp [a, sum_Icc_succ_top (show 1 ≤ n+1 by omega)]
  ring

theorem signs (j : ℕ) :
    let b := 3^(2*j+2) / 2^(2*j+1)
    a (2*j+1) = a (2*j) - (-1:ℤ)^((b%12)/3%2) ∧
    a (2*j+2) = a (2*j+1) - (-1:ℤ)^((b%12)/2%2) := by
  intro b
  have hb : b / 3 = 3^(2*j+1) / 2^(2*j+1) := by
    dsimp [b]
    rw [Nat.div_div_eq_div_mul, pow_succ (3:ℕ) (2*j+1), Nat.mul_div_mul_right _ _ (by decide : 0 < 3)]
  have hs : b / 2 = 3^(2*j+2) / 2^(2*j+2) := by
    dsimp [b]
    rw [Nat.div_div_eq_div_mul, pow_succ (2:ℕ) (2*j+1)]
  constructor
  · rw [step, ← hb, neg_one_pow_eq_pow_mod_two (b/3)]
    congr 2
    omega
  · rw [show 2*j+2 = (2*j+1)+1 by omega, step, ← hs, neg_one_pow_eq_pow_mod_two (b/2)]
    congr 2
    omega

theorem paired :
    let c := (fun j : ℕ => 3^(2*j+2) / 2^(2*j+1) % 12)
    let d := (fun n : ℕ => ∑ j ∈ range n, (if c j ∈ ([3,10,11] : List ℕ) then (1:ℤ) else if c j ∈ ([0,1,8] : List ℕ) then -1 else 0))
    ∀ n : ℕ, a (2*n) = 2*d n := by
  intro c d n
  induction n with
  | zero => simp [a,d]
  | succ n ih =>
    obtain ⟨hl,hr⟩ := signs n
    change a (2*n+1) = a (2*n) - (-1:ℤ)^((c n)/3%2) at hl
    change a (2*n+2) = a (2*n+1) - (-1:ℤ)^((c n)/2%2) at hr
    rw [Nat.mul_succ, hr, hl, ih]
    dsimp [d]
    rw [sum_range_succ]
    have h : c n < 12 := Nat.mod_lt _ (by decide)
    generalize c n = v at *
    interval_cases v <;> norm_num <;> ring

/-- A signed discrepancy of the paired orbit at even times. -/
def H1 : Prop :=
  let c := (fun j : ℕ => 3^(2*j+2) / 2^(2*j+1) % 12)
  let d := (fun n : ℕ => ∑ j ∈ range n, (if c j ∈ ([3,10,11] : List ℕ) then (1:ℤ) else if c j ∈ ([0,1,8] : List ℕ) then -1 else 0))
  ∃ K : ℕ, ∀ j ≥ K, Real.sqrt (2*(j:ℝ)) < 2*(d j : ℝ)

/-- Only downward-then-upward pairs need an additional one-unit margin. -/
def H2 : Prop :=
  let c := (fun j : ℕ => 3^(2*j+2) / 2^(2*j+1) % 12)
  let d := (fun n : ℕ => ∑ j ∈ range n, (if c j ∈ ([3,10,11] : List ℕ) then (1:ℤ) else if c j ∈ ([0,1,8] : List ℕ) then -1 else 0))
  ∃ K : ℕ, ∀ j ≥ K, c j ∈ ([2,6,7] : List ℕ) →
    Real.sqrt (2*(j:ℝ)+1) < 2*(d j : ℝ)-1

theorem main : H1 → H2 → type_of% @OeisA71532.conjecture2 := by
  let c := (fun j : ℕ => 3^(2*j+2) / 2^(2*j+1) % 12)
  let d := (fun n : ℕ => ∑ j ∈ range n, (if c j ∈ ([3,10,11] : List ℕ) then (1:ℤ) else if c j ∈ ([0,1,8] : List ℕ) then -1 else 0))
  rintro ⟨K,hK⟩ ⟨L,hL⟩
  have even (j : ℕ) (hj : K ≤ j) : Real.sqrt (2*(j:ℝ)) < (a (2*j):ℝ) := by
    rw [paired j]
    simp only [Int.cast_mul, Int.cast_ofNat]
    exact hK j hj
  refine ⟨2*(max K L), ?_⟩
  intro n hn
  let j := n/2
  have hKj : K ≤ j := by dsimp [j]; omega
  have hLj : L ≤ j := by dsimp [j]; omega
  have hjcase : n=2*j ∨ n=2*j+1 := by dsimp [j]; omega
  rcases hjcase with he | ho
  · rw [he]
    simpa using even j hKj
  rw [ho]
  push_cast
  obtain ⟨hl,hr⟩ := signs j
  change a (2*j+1) = a (2*j) - (-1:ℤ)^((c j)/3%2) at hl
  change a (2*j+2) = a (2*j+1) - (-1:ℤ)^((c j)/2%2) at hr
  have e := even j hKj
  have e' := even (j+1) (by omega)
  rw [Nat.mul_succ] at e'
  push_cast at e'
  have advance : Real.sqrt (2*(j:ℝ)+1) ≤ Real.sqrt (2*(j:ℝ))+1 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 2*(j:ℝ) by positivity),
      Real.sq_sqrt (show 0 ≤ 2*(j:ℝ)+1 by positivity),
      Real.sqrt_nonneg (2*(j:ℝ)), Real.sqrt_nonneg (2*(j:ℝ)+1)]
  have later : Real.sqrt (2*(j:ℝ)+1) ≤ Real.sqrt (2*((j:ℝ)+1)) :=
    Real.sqrt_le_sqrt (by linarith)
  have hc : c j < 12 := Nat.mod_lt _ (by decide)
  by_cases hv : c j ∈ ([2,6,7] : List ℕ)
  · have v := hL j hLj hv
    have low : (c j)/3%2 = 0 := by
      simp at hv
      rcases hv with h|h|h <;> rw [h] <;> decide
    rw [low,pow_zero,paired j] at hl
    rw [hl]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
    exact v
  · have cases : (c j)/3%2 = 1 ∨ (c j)/2%2 = 0 := by
      generalize c j = x at *
      interval_cases x <;> simp_all
    rcases cases with first | second
    · rw [first,pow_one] at hl
      rw [hl]
      push_cast
      linarith
    · rw [second,pow_zero] at hr
      have z := congrArg (fun x : ℤ => (x:ℝ)) hr
      push_cast at z
      linarith

end OMA.R_OeisA71532_conjecture2_R2
