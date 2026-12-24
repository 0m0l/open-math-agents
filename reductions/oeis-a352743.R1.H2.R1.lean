import OMAReductions.R_oeis_a352743_R1

-- Reduction oeis-a352743.R1.H2.R1 of step oeis-a352743.R1.H2
-- Credit: @Falcury

namespace OMA.R_oeis_a352743_R1_H2_R1

open OMA.S_oeis_a352743 OMA.R_oeis_a352743_R1
open ZMod AddChar Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6192e9a2d81f6d98629913a94f0c95269d64a6a/proofs/mo-278904.lean#L1763-L1768 (via LTS Wiki)
theorem std_character_sum (q : ℕ) [NeZero q] (t : ZMod q) :
    (∑ x : ZMod q, stdAddChar (t * x)) = if t = 0 then (q : ℂ) else 0 := by
  split_ifs with ht
  · subst t
    simp [ZMod.card]
  · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar q ht)

/-- Fourier orthogonality turns a sine correlation into a signed count. -/
lemma pair_bias (m : ℕ) [NeZero m] (x y : ℕ) :
    2 * (∑ a : ZMod m, (stdAddChar ((x : ZMod m) * a)).im *
      (stdAddChar ((y : ZMod m) * a)).im) =
    (if x ≡ y [MOD m] then (m : ℝ) else 0) -
      (if m ∣ y+x then (m : ℝ) else 0) := by
  have prod (u v : ZMod m) :
      2 * ((stdAddChar u).im * (stdAddChar v).im) =
      (stdAddChar (u-v)).re - (stdAddChar (v+u)).re := by
    rw [sub_eq_add_neg u v, map_add_eq_mul, map_neg_eq_conj, map_add_eq_mul]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [Finset.mul_sum]
  simp_rw [prod, ← sub_mul, ← add_mul]
  rw [sum_sub_distrib, ← Complex.re_sum, ← Complex.re_sum, std_character_sum,
    std_character_sum]
  simp only [sub_eq_zero, ZMod.natCast_eq_natCast_iff, ← Nat.cast_add,
    ZMod.natCast_eq_zero_iff, apply_ite Complex.re, Complex.natCast_re, Complex.zero_re]

lemma twice_nonpos (x : ℝ) : 2 * x ≤ 0 ↔ x ≤ 0 := by constructor <;> intro hx <;> linarith

lemma sign_iff (m n : ℕ) [NeZero m] :
    (∑ k ∈ Icc 1 n, ∑ a : ZMod (m),
      (stdAddChar ((p k : ZMod (m)) * a)).im *
      (stdAddChar ((p (k+1) : ZMod (m)) * a)).im) ≤ 0 ↔
    ((Icc 1 n).filter (fun k => p k ≡ p (k+1) [MOD m])).card ≤
      ((Icc 1 n).filter (fun k => m ∣ p (k+1)+p k)).card := by
  rw [← twice_nonpos, Finset.mul_sum]
  simp_rw [pair_bias]
  rw [sum_sub_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, sub_nonpos]
  have pos : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  rw [mul_le_mul_iff_left₀ pos, Nat.cast_le]

/-- At fixed modulus it suffices to check only hits of that modulus.
Every other new transition contributes zero or a negative amount. -/
lemma propagate_hits (m : ℕ) [NeZero m]
    (hit : ∀ n : ℕ, 1 ≤ n → m ∣ p (n+1)-p n →
      (∑ k ∈ Icc 1 n, ∑ a : ZMod (m),
      (stdAddChar ((p k : ZMod (m)) * a)).im *
      (stdAddChar ((p (k+1) : ZMod (m)) * a)).im) ≤ 0) (n : ℕ) :
    (∑ k ∈ Icc 1 n, ∑ a : ZMod (m),
      (stdAddChar ((p k : ZMod (m)) * a)).im *
      (stdAddChar ((p (k+1) : ZMod (m)) * a)).im) ≤ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : m ∣ p (n+1+1)-p (n+1)
    · exact hit (n+1) (Nat.succ_pos n) h
    have ne : ¬ p (n+1) ≡ p (n+1+1) [MOD m] :=
      fun z => h ((Nat.modEq_iff_dvd' (stepP (Nat.succ_pos n)).le).mp z)
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n)]
    apply add_nonpos ih
    rw [← twice_nonpos, pair_bias, if_neg ne]
    split <;> simp

/-- Lag-one sine correlation at the prime level. -/
def H1 : Prop := ∀ (q : ℕ) [NeZero q], q.Prime → q ≠ 2 →
  ∀ n : ℕ, 1 ≤ n → q ∣ p (n+1)-p n →
    (∑ k ∈ Icc 1 n, ∑ a : ZMod (q),
      (stdAddChar ((p k : ZMod (q)) * a)).im *
      (stdAddChar ((p (k+1) : ZMod (q)) * a)).im) ≤ 0

/-- The extra frequencies at each lift have nonpositive aggregate
correlation whenever the new power divides the final gap. Frequencies
divisible by q reproduce exactly the sum at the previous level. -/
def H2 : Prop := ∀ (q : ℕ) [NeZero q], q.Prime → q ≠ 2 →
  ∀ e n : ℕ, 1 ≤ n → q^(e+2) ∣ p (n+1)-p n →
    (∑ k ∈ Icc 1 n, ∑ a : ZMod (q^(e+2)),
      (stdAddChar ((p k : ZMod (q^(e+2))) * a)).im *
      (stdAddChar ((p (k+1) : ZMod (q^(e+2))) * a)).im) ≤
    (∑ k ∈ Icc 1 n, ∑ a : ZMod (q^(e+1)),
      (stdAddChar ((p k : ZMod (q^(e+1))) * a)).im *
      (stdAddChar ((p (k+1) : ZMod (q^(e+1))) * a)).im)

theorem main : H1 → H2 → OMA.R_oeis_a352743_R1.H2 := by
  intro base lift n q _ hq odd _
  let : NeZero q := ⟨hq.ne_zero⟩
  have allLevels (e n : ℕ) :
      (∑ k ∈ Icc 1 n, ∑ a : ZMod (q^(e+1)),
      (stdAddChar ((p k : ZMod (q^(e+1))) * a)).im *
      (stdAddChar ((p (k+1) : ZMod (q^(e+1))) * a)).im) ≤ 0 := by
    induction e generalizing n with
    | zero =>
      have atPrime (r : ℕ) [NeZero r] (hr : r = q) :
          (∑ k ∈ Icc 1 n, ∑ a : ZMod (r),
      (stdAddChar ((p k : ZMod (r)) * a)).im *
      (stdAddChar ((p (k+1) : ZMod (r)) * a)).im) ≤ 0 := by
        subst r
        exact propagate_hits q (base q hq odd) n
      exact atPrime (q^(0+1)) (by simp)
    | succ e ih =>
      apply propagate_hits (q^(e+2))
      intro t ht hd
      exact (lift q hq odd e t ht hd).trans (ih t)
  apply Finset.sum_le_sum
  intro e _
  exact (sign_iff (q^(e+1)) n).mp (allLevels e n)

end OMA.R_oeis_a352743_R1_H2_R1
