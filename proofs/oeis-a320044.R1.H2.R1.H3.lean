import OMAReductions.R_oeis_a320044_R1_H2_R1

-- Credit: @vavo
open Finset Complex ZMod AddChar
open scoped ComplexConjugate

namespace CubicCorrelation

variable {p : ℕ} [NeZero p]

private theorem conj_character (y : ZMod p) :
    conj (stdAddChar y) = stdAddChar (-y) := by
  rw [stdAddChar_apply, ← Circle.coe_inv_eq_conj, stdAddChar_apply,
    AddChar.map_neg_eq_inv]

private theorem differencing (f : ZMod p → ZMod p) :
    (‖∑ x, stdAddChar (f x)‖ ^ 2 : ℝ) =
    (∑ h : ZMod p, ∑ x : ZMod p, stdAddChar (f (h+x) - f x)).re := by
  have hs : (∑ x, stdAddChar (f x)) * conj (∑ x, stdAddChar (f x)) =
      ∑ h : ZMod p, ∑ x : ZMod p, stdAddChar (f (h+x) - f x) := by
    rw [map_sum, Finset.mul_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_mul]
    calc
      _ = ∑ y : ZMod p, stdAddChar (f y - f x) := by
        simp only [conj_character, sub_eq_add_neg, map_add_eq_mul]
      _ = _ := (Fintype.sum_equiv (Equiv.addRight x)
          (fun h => stdAddChar (f (h+x) - f x)) (fun y => stdAddChar (f y - f x))
          (fun _ => rfl)).symm
  rw [Complex.mul_conj] at hs
  simpa only [Complex.ofReal_re, Complex.sq_norm] using congrArg Complex.re hs

private theorem linear_sum (a b : ZMod p) (ha : a ≠ 0) :
    ∑ x : ZMod p, stdAddChar (a*x+b) = 0 := by
  simp only [map_add_eq_mul, ← Finset.sum_mul]
  rw [show ∑ x : ZMod p, stdAddChar (a*x) = 0 from
    sum_eq_zero_of_ne_one (isPrimitive_stdAddChar p ha), zero_mul]


private theorem quadratic_sq [Fact p.Prime] (a b c : ZMod p)
    (ha : a ≠ 0) (htwo : (2 : ZMod p) ≠ 0) :
    ‖∑ x : ZMod p, stdAddChar (a*x^2+b*x+c)‖ ^ 2 = (p : ℝ) := by
  rw [differencing (fun x : ZMod p => a*x^2+b*x+c)]
  rw [Finset.sum_eq_single (0 : ZMod p)]
  · simp [ZMod.card]
  · intro h _ hne
    convert linear_sum (2*a*h) (a*h^2+b*h) (mul_ne_zero (mul_ne_zero htwo ha) hne) using 1
    apply Finset.sum_congr rfl
    intro x _
    congr 1
    ring
  · simp

private theorem numerical_bound (x : ℝ) (hx : 400000 ≤ x) :
    x+(x-1)*Real.sqrt x ≤ (x/24)^2 := by
  have h : Real.sqrt x ≤ x/625 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · linarith
    · nlinarith [mul_nonneg (show 0 ≤ x-390625 by linarith) (show 0 ≤ x by linarith)]
  have hb := mul_le_mul_of_nonneg_left h (show 0 ≤ x-1 by linarith)
  nlinarith [mul_nonneg (show 0 ≤ x-400000 by linarith) (show 0 ≤ x by linarith)]


private theorem cubic_norm [Fact p.Prime] (a b : ZMod p)
    (ha : a ≠ 0) (htwo : (2 : ZMod p) ≠ 0) (hthree : (3 : ZMod p) ≠ 0)
    (hp : 400000 ≤ (p : ℝ)) :
    ‖∑ x : ZMod p, stdAddChar (a*x^3+b*x)‖ ≤ (p : ℝ)/24 := by
  let C (h : ZMod p) := ∑ x : ZMod p, stdAddChar
    ((a*(h+x)^3+b*(h+x))-(a*x^3+b*x))
  have hz : C 0 = p := by simp [C, ZMod.card]
  have hn (h : ZMod p) (hh : h ≠ 0) : ‖C h‖ = Real.sqrt p := by
    have he : C h = ∑ x : ZMod p, stdAddChar
        ((3*a*h)*x^2 + (3*a*h^2)*x + (a*h^3+b*h)) := by
      apply Finset.sum_congr rfl
      intro x _
      congr 1
      ring
    rw [he, ← Real.sqrt_sq (norm_nonneg _),
      quadratic_sq _ _ _ (mul_ne_zero (mul_ne_zero hthree ha) hh) htwo]
  have hc : (∑ h, C h).re ≤ (p:ℝ) + (p-1)*Real.sqrt p := by
    calc
      _ ≤ ‖∑ h, C h‖ := Complex.re_le_norm _
      _ ≤ ∑ h, ‖C h‖ := norm_sum_le _ _
      _ = _ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), hz]
        have hs : ∀ h ∈ (Finset.univ : Finset (ZMod p)).erase 0,
            ‖C h‖ = Real.sqrt p := fun h hh => hn h (Finset.mem_erase.mp hh).1
        rw [Finset.sum_congr rfl hs, Finset.sum_const]
        have hp' : 0 < p := NeZero.pos p
        simp [Finset.card_erase_of_mem, ZMod.card, nsmul_eq_mul, Nat.cast_sub hp']
  have hs := differencing (fun x : ZMod p => a*x^3+b*x)
  change _ = (∑ h, C h).re at hs
  have H := hs.le.trans (hc.trans (numerical_bound _ hp))
  nlinarith [norm_nonneg (∑ x : ZMod p, stdAddChar (a*x^3+b*x))]


private theorem imag_product [Fact p.Prime] (a b : ZMod p) (ha : a ≠ 0)
    (htwo : (2 : ZMod p) ≠ 0) (hthree : (3 : ZMod p) ≠ 0) (hp : 400000 ≤ (p : ℝ)) :
    ∑ x : ZMod p, (stdAddChar (b*x)).im * (stdAddChar (a*x^3)).im ≤ (p : ℝ)/24 := by
  let S (t : ZMod p) := ∑ x : ZMod p, stdAddChar (a*x^3+t*x)
  have step (x : ZMod p) :
      2*((stdAddChar (b*x)).im * (stdAddChar (a*x^3)).im) =
        (stdAddChar (a*x^3+(-b)*x)).re - (stdAddChar (a*x^3+b*x)).re := by
    simp only [neg_mul, map_add_eq_mul, ← conj_character, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  have eq : 2*(∑ x : ZMod p, (stdAddChar (b*x)).im * (stdAddChar (a*x^3)).im) =
      (S (-b)).re - (S b).re := by
    simp only [S, Complex.re_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, step]
  have H := (Complex.re_le_norm (S (-b))).trans (cubic_norm a (-b) ha htwo hthree hp)
  have L := (abs_le.mp ((Complex.abs_re_le_norm (S b)).trans (cubic_norm a b ha htwo hthree hp))).1
  linarith

private theorem char_im_nat (n : ℕ) :
    (stdAddChar (n : ZMod p)).im = Real.sin (2 * Real.pi * n / p) := by
  have he := ZMod.stdAddChar_coe (N := p) (n : ℤ)
  rw [Int.cast_natCast] at he
  rw [he]
  push_cast
  rw [show (2 * (Real.pi : ℂ) * I * n / p) =
      ((2 * Real.pi * n / p : ℝ) : ℂ) * I by push_cast; ring]
  simp [Complex.exp_im]

private theorem fin_char (k : Fin p) : (ZMod.finEquiv p k) = (k.val : ZMod p) := by
  cases p with
  | zero => exact Fin.elim0 k
  | succ n =>
    apply Fin.ext
    exact (Nat.mod_eq_of_lt k.isLt).symm


private theorem sine_bound (p : ℕ) (hprime : p.Prime) (hp : 400000 ≤ p) (i j : Fin 24) :
    ∑ x : Fin p,
      Real.sin (2 * Real.pi * (2*(i.val : ℝ)+1) * (x.val : ℝ) / (p : ℝ)) *
      Real.sin (2 * Real.pi * (2*(j.val : ℝ)+1) * ((x.val^3 % p : ℕ) : ℝ) / (p : ℝ))
    ≤ (p : ℝ)/24 := by
  let : Fact p.Prime := ⟨hprime⟩
  let a := 2*j.val+1
  let b := 2*i.val+1
  have small (n : ℕ) (hn : 0 < n) (hnp : n < p) : (n : ZMod p) ≠ 0 := by
    intro h
    exact (not_le_of_gt hnp) (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have ha := small a (by dsimp [a]; omega) (by dsimp [a]; have := j.isLt; omega)
  have ht : (2 : ZMod p) ≠ 0 := small 2 (by decide) (by omega)
  have hth : (3 : ZMod p) ≠ 0 := small 3 (by decide) (by omega)
  have H := imag_product (a : ZMod p) (b : ZMod p) ha ht hth (by exact_mod_cast hp)
  refine le_trans (le_of_eq ?_) H
  apply Fintype.sum_equiv (ZMod.finEquiv p).toEquiv
  intro x
  change _ = (stdAddChar ((b : ZMod p) * ZMod.finEquiv p x)).im *
    (stdAddChar ((a : ZMod p) * (ZMod.finEquiv p x)^3)).im
  rw [fin_char]
  have hmod : ((x.val^3 % p : ℕ) : ZMod p) = (x.val : ZMod p)^3 := by simp
  rw [← hmod, ← Nat.cast_mul, ← Nat.cast_mul, char_im_nat, char_im_nat]
  push_cast
  dsimp [a,b]
  push_cast
  congr 2 <;> ring

end CubicCorrelation

theorem OMA.solution : OMA.R_oeis_a320044_R1_H2_R1.H3 := CubicCorrelation.sine_bound
