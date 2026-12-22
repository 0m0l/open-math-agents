import OMAReductions.R_OeisA303656_conjecture_R1
import Mathlib.Analysis.Fourier.ZMod

-- Reduction OeisA303656.conjecture.R1.H2.R3 of step OeisA303656.conjecture.R1.H2
-- Credit: @Falcury

namespace OMA.R_OeisA303656_conjecture_R1_H2_R3

open Finset AddChar
open scoped Classical

/-- All four terms are below 2X. The positive Fourier coefficient therefore
detects an actual representation, without a cyclic alias. -/
private lemma four_sum (X n : ℕ) (hX : 0 < X) (hn : n < 2 * X) :
    let M := 8 * X
    letI : NeZero M := ⟨by dsimp [M]; omega⟩
    let I := range (2 * X)
    let W (f : ℕ → ℕ) (r : ZMod M) :=
      ∑ a ∈ I.filter (fun a => f a < 2 * X), ZMod.stdAddChar ((f a : ZMod M) * r)
    0 < (∑ r : ZMod M,
      (W (fun a => a^2) r ^ 2 * W (fun c => 3^c) r * W (fun d => 5^d) r *
        ZMod.stdAddChar (-(n : ZMod M) * r)).re) → OeisA303656.A n := by
  intro M I W h
  let inst : NeZero M := ⟨by dsimp [M]; omega⟩
  by_contra fail
  have hz : (∑ r : ZMod M, W (fun a => a^2) r ^ 2 * W (fun c => 3^c) r *
      W (fun d => 5^d) r * ZMod.stdAddChar (-(n : ZMod M) * r)) = 0 := by
    have sqC (z : ℂ) : z^2 = z*z := sq z
    simp only [sqC, W, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro d hd
    rw [sum_comm]
    apply sum_eq_zero
    intro c hc
    rw [sum_comm]
    apply sum_eq_zero
    intro b hb
    rw [sum_comm]
    apply sum_eq_zero
    intro a ha
    have hlt : a^2 + b^2 + 3^c + 5^d < M := by
      replace ha := (mem_filter.mp ha).2
      replace hb := (mem_filter.mp hb).2
      replace hc := (mem_filter.mp hc).2
      replace hd := (mem_filter.mp hd).2
      dsimp [M]
      omega
    have hne : ((↑(a^2 + b^2 + 3^c + 5^d : ℕ) : ZMod M) + -(n : ZMod M)) ≠ 0 := by
      intro e
      have he := congrArg ZMod.val (sub_eq_zero.mp (show
        (↑(a^2 + b^2 + 3^c + 5^d : ℕ) : ZMod M) - n = 0 by rw [sub_eq_add_neg]; exact e))
      rw [ZMod.val_natCast_of_lt hlt, ZMod.val_natCast_of_lt (by dsimp [M]; omega : n < M)] at he
      exact fail ⟨a,b,c,d,he.symm⟩
    simp only [← map_add_eq_mul, ← add_mul, ← Nat.cast_add]
    exact sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar M hne)
  rw [← Complex.re_sum, hz, Complex.zero_re] at h
  exact lt_irrefl _ h

/-- A one-sided block moment below one rules out even a single deficit
as large as the corresponding positive main term. -/
private lemma minor_moment (I : Finset ℕ) (A D : ℕ → ℝ) (L : ℝ) (p : ℕ)
    (h : ∑ m ∈ I, (max 0 (-D m) / max L (A m)) ^ p < 1)
    (n : ℕ) (hn : n ∈ I) (hL : 0 < L) (ha : L ≤ A n) : 0 < A n + D n := by
  by_contra! hbad
  have hall (m : ℕ) : 0 ≤ max 0 (-D m) / max L (A m) :=
    div_nonneg (le_max_left _ _) (hL.le.trans (le_max_left _ _))
  have hs := (single_le_sum (f := fun m => (max 0 (-D m) / max L (A m)) ^ p)
    (fun m _ => pow_nonneg (hall m) _) hn).trans_lt h
  rw [max_eq_right ha] at hs
  have hdiv : 1 ≤ max 0 (-D n) / A n :=
    (one_le_div (hL.trans_le ha)).mpr ((show A n ≤ -D n by linarith).trans (le_max_right _ _))
  exact hs.not_ge (one_le_pow₀ hdiv)

/-- Small-denominator arcs, with distance measured in frequency bins. -/
def H1 : Prop :=
  ∀ k : ℕ, 8 ≤ k →
    let X := 2^k
    let M := 8 * X
    let I := range (2 * X)
    let W (f : ℕ → ℕ) (r : ZMod M) :=
      ∑ a ∈ I.filter (fun a => f a < 2 * X), ZMod.stdAddChar ((f a : ZMod M) * r)
    let P (r : ZMod M) := ∃ q : ℕ, 1 ≤ q ∧ q ≤ k ∧
      (((q : ZMod M) * r).val ≤ k ∨ (-((q : ZMod M) * r)).val ≤ k)
    let F (n : ℕ) (r : ZMod M) :=
      (W (fun a => a^2) r ^ 2 * W (fun c => 3^c) r * W (fun d => 5^d) r *
        ZMod.stdAddChar (-(n : ZMod M) * r)).re
    let A (n : ℕ) := ∑ r : ZMod M with P r, F n r
    ∀ n : ℕ, 500 < n → X ≤ n → n < 2*X → (M : ℝ) * k / 2 ≤ A n

/-- Normalized one-sided minor arc moment over a whole dyadic block.
The denominator is regularized independently of major arc positivity. -/
def H2 : Prop :=
  ∀ k : ℕ, 8 ≤ k →
    let X := 2^k
    let M := 8 * X
    let I := range (2 * X)
    let W (f : ℕ → ℕ) (r : ZMod M) :=
      ∑ a ∈ I.filter (fun a => f a < 2 * X), ZMod.stdAddChar ((f a : ZMod M) * r)
    let P (r : ZMod M) := ∃ q : ℕ, 1 ≤ q ∧ q ≤ k ∧
      (((q : ZMod M) * r).val ≤ k ∨ (-((q : ZMod M) * r)).val ≤ k)
    let F (n : ℕ) (r : ZMod M) :=
      (W (fun a => a^2) r ^ 2 * W (fun c => 3^c) r * W (fun d => 5^d) r *
        ZMod.stdAddChar (-(n : ZMod M) * r)).re
    let A (n : ℕ) := ∑ r : ZMod M with P r, F n r
    let D (n : ℕ) := ∑ r : ZMod M with ¬ P r, F n r
    ∑ n ∈ Ico (max X 501) (2*X), (max 0 (-D n) / max ((M : ℝ)*k/2) (A n)) ^ (k^2) < 1

theorem main : H1 → H2 → OMA.R_OeisA303656_conjecture_R1.H2 := by
  intro major minor n hn
  let k := Nat.log 2 n
  have hk : 8 ≤ k := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  let X := 2^k
  let M := 8 * X
  let I := range (2 * X)
  let W (f : ℕ → ℕ) (r : ZMod M) :=
    ∑ a ∈ I.filter (fun a => f a < 2 * X), ZMod.stdAddChar ((f a : ZMod M) * r)
  let P (r : ZMod M) := ∃ q : ℕ, 1 ≤ q ∧ q ≤ k ∧
    (((q : ZMod M) * r).val ≤ k ∨ (-((q : ZMod M) * r)).val ≤ k)
  let F (n : ℕ) (r : ZMod M) :=
    (W (fun a => a^2) r ^ 2 * W (fun c => 3^c) r * W (fun d => 5^d) r *
      ZMod.stdAddChar (-(n : ZMod M) * r)).re
  let A (n : ℕ) := ∑ r : ZMod M with P r, F n r
  let D (m : ℕ) := ∑ r : ZMod M with ¬ P r, F m r
  have hx : X ≤ n := Nat.pow_log_le_self _ (by omega)
  have hy : n < 2*X := by
    simpa [X, k, pow_succ, mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hm : 0 < M := by dsimp [M, X]; positivity
  have hs := minor_moment (Ico (max X 501) (2*X)) A D ((M : ℝ)*k/2) (k^2)
    (minor k hk) n (mem_Ico.mpr ⟨by omega,hy⟩) (by positivity) (major k hk n hn hx hy)
  unfold A D at hs
  rw [sum_filter_add_sum_filter_not] at hs
  exact four_sum X n (by dsimp [X]; positivity) hy hs

end OMA.R_OeisA303656_conjecture_R1_H2_R3
