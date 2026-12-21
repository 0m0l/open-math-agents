import OMAStatements.S_oeis_a386831
import Mathlib

/-!
An alternative to @vivanpoddar's factorial proof for https://oeis.org/A386831.
We prove a three-term relation by extracting the coefficient of an Euler derivative.
Combining its shifts then gives the longer conjectured recurrence of R. J. Mathar.
-/

open PowerSeries OMA.S_oeis_a386831

noncomputable section
namespace OMA.GF386831

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a333093.lean#L424-L429 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/mo-59653.R1.lean#L34-L43 (via LTS Wiki)
lemma diagonal (n u d w : ℕ) (hu : 2 ≤ u) (t c : ℤ) (Z : PowerSeries ℤ)
    (hz : (1 - C c * X) * Z = 1) :
    coeff n ((1 + C t * X : PowerSeries ℤ)^(u*n+d) * Z^((u-1)*n+w)) =
      ∑ k ∈ Finset.range (n+1), t^k * c^(n-k) * ((u*n+d).choose k : ℤ) *
        ((u*n+w-k-1).choose (n-k) : ℤ) := by
  rw [show (1 + C t * X : PowerSeries ℤ)^(u*n+d) =
    rescale t (((1 + Polynomial.X)^(u*n+d) : Polynomial ℤ) : PowerSeries ℤ) by simp,
    coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [coeff_rescale, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow, Nat.sub_mul, one_mul]
  have := Finset.mem_range.mp hk
  have hle := Nat.mul_le_mul_right n hu
  rw [two_mul] at hle
  cases hm : u*n-n+w with
  | zero => simp [show n = 0 by omega]
  | succ m =>
    have h := congrArg (rescale c) (mk_add_choose_mul_one_sub_pow_eq_one ℤ m)
    rw [map_mul, map_pow, map_sub, map_one, rescale_X] at h
    have hp : (1 - C c * X)^(m+1) * Z^(m+1) = 1 := by rw [← mul_pow, hz, one_pow]
    rw [← left_inv_eq_right_inv h hp, coeff_rescale, coeff_mk,
      Nat.choose_symm_add (a := m), show m+(n-k) = u*n+w-k-1 by omega]
    ac_rfl


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a162548.lean#L100-L107 (via LTS Wiki)
/-- Euler coefficient cancellation, applied to A^(a+1) Z^b R with B Z = 1. -/
lemma euler (a b m : ℕ) (A B Z t c R : PowerSeries ℤ)
    (ha : derivative ℤ A = t) (hb : derivative ℤ B = -c) (hz : B * Z = 1) :
    coeff (m+1) (A^a * Z^(b+1) *
      (X * (((a+1 : PowerSeries ℤ) * t * B + c * (b : PowerSeries ℤ) * A) * R + A * B * derivative ℤ R)
       - (m+1 : PowerSeries ℤ) * A * B * R)) = 0 := by
  have dz : derivative ℤ Z = c * Z^2 := by
    have h := congrArg (derivative ℤ) hz
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hb, derivative_one] at h
    linear_combination Z * h - derivative ℤ Z * hz
  have dp (k : ℕ) : derivative ℤ (Z^k) = k * c * Z^(k+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, dz, ih, Nat.cast_succ]
      ring
  let f := A^(a+1) * Z^b * R
  have h : coeff (m+1) (X * derivative ℤ f - C (↑(m+1 : ℕ) : ℤ) * f) = 0 := by
    rw [map_sub, coeff_succ_X_mul, coeff_derivative, coeff_C_mul]
    push_cast
    ring
  rw [← h]
  congr 1
  dsimp only [f]
  rw [Derivation.leibniz, Derivation.leibniz, dp, Derivation.leibniz_pow, ha,
    Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one, map_natCast]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  linear_combination A^a * Z^b *
    (X * (((a : PowerSeries ℤ)+1) * t * R + A * derivative ℤ R) - ((m : PowerSeries ℤ)+1) * A * R) * hz

/-- Move a lag of j places into the multiplier of one common series. -/
lemma shift (u v d w n j : ℕ) (A B Z : PowerSeries ℤ) (hz : B * Z = 1)
    (hj : j ≤ 2) (hn : 2 ≤ n) :
    coeff n (A^(u*(n-2)+d) * Z^(v*n+w) * (X^j * A^(u*(2-j)) * B^(v*j))) =
      coeff (n-j) (A^(u*(n-j)+d) * Z^(v*(n-j)+w)) := by
  have h : Z^(v*n+w) * B^(v*j) = Z^(v*(n-j)+w) := by
    calc
      _ = Z^(v*(n-j)+w) * (B * Z)^(v*j) := by
        have e : v*(n-j)+w+v*j = v*n+w := by
          rw [add_right_comm, ← Nat.mul_add, Nat.sub_add_cancel (hj.trans hn)]
        rw [mul_pow, show Z^(v*n+w) = Z^(v*(n-j)+w) * Z^(v*j) by rw [← pow_add, e]]
        ring
      _ = _ := by simp [hz]
  have e : u*(n-2)+d+u*(2-j) = u*(n-j)+d := by
    rw [add_right_comm, ← Nat.mul_add, show n-2+(2-j)=n-j by omega]
  rw [show A^(u*(n-2)+d) * Z^(v*n+w) * (X^j * A^(u*(2-j)) * B^(v*j)) =
    X^j * (A^(u*(n-2)+d + u*(2-j)) * (Z^(v*n+w) * B^(v*j))) by rw [pow_add]; ring,
    h, e, coeff_X_pow_mul', if_pos (hj.trans hn)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a177111.lean#L183-L185 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a386831.lean#L939-L949 (via LTS Wiki)
set_option maxHeartbeats 4000000 in
/-- The shorter recurrence of @vivanpoddar, including the index n = 2. -/
theorem three (n : ℕ) (hn : 2 ≤ n) :
    (24*(n : ℤ)*(3*(n : ℤ)-2)*(3*(n : ℤ)-1)*(731*(n : ℤ)^2-1963*(n : ℤ)+1320)) * a n
      + (-5886743*(n : ℤ)^5+25437502*(n : ℤ)^4-40795693*(n : ℤ)^3+30039782*(n : ℤ)^2-10121040*(n : ℤ)+1267200) * a (n-1)
      + (-3240*(2*(n : ℤ)-3)*(4*(n : ℤ)-5)*(4*(n : ℤ)-3)*(731*(n : ℤ)^2-501*(n : ℤ)+88)) * a (n-2) = 0 := by
  let A : PowerSeries ℤ := 1 + C (3 : ℤ) * X
  let B : PowerSeries ℤ := 1 - C (2 : ℤ) * X
  let Z := rescale (2 : ℤ) (invOneSubPow ℤ 1).val
  have hz : B * Z = 1 := by
    have h := congrArg (rescale (2 : ℤ)) (invOneSubPow ℤ 1).inv_val
    rw [invOneSubPow_inv_eq_one_sub_pow, pow_one, map_mul, map_sub, map_one, rescale_X] at h
    exact h
  let P := A^(4*(n-2)+1) * Z^(3*n+1)
  let T (j : ℕ) := (X : PowerSeries ℤ)^j * A^(4*(2-j)) * B^(3*j)
  have term (j : ℕ) (hj : j ≤ 2) (q : ℤ) :
      coeff n (P * (C q * T j)) = q * a (n-j) := by
    rw [mul_left_comm, coeff_C_mul]
    dsimp only [P, T]
    rw [shift 4 3 1 1 n j A B Z hz hj hn]
    have h := diagonal (n-j) 4 1 1 (by decide) 3 2 Z hz
    simpa [A, a, Nat.sub_sub] using congrArg (q * ·) h
  have ha : derivative ℤ A = C (3 : ℤ) := by
    dsimp only [A]
    rw [map_add, derivative_one, Derivation.leibniz, derivative_C, derivative_X]
    simp
  have hb : derivative ℤ B = - C (2 : ℤ) := by
    dsimp only [B]
    rw [map_sub, derivative_one, Derivation.leibniz, derivative_C, derivative_X]
    simp
  let y : ℤ := n
  let R : PowerSeries ℤ := C (-24*(y-1)*(3*y-2)*(3*y-1)*(731*y^2-1963*y+1320))
    + C (-586993*y^5+1262690*y^4-191435*y^3-1090790*y^2+695088*y-126720) * X
    + C (5*(y-1)*(12268373*y^4-36945792*y^3+38963623*y^2-16676892*y+2486880)) * X^2
    + C (-5*(28145693*y^5-83608500*y^4+79952075*y^3-21062820*y^2-5779648*y+2238720)) * X^3
    + C (15*(52587409*y^5-202282535*y^4+297771695*y^3-209593225*y^2+70456656*y-8965440)) * X^4
    + C (-18*(52976301*y^5-193918150*y^4+261126945*y^3-158842160*y^2+43124424*y-4340160)) * X^5
    + C (108*(9084137*y^5-36776610*y^4+55720215*y^3-38895240*y^2+12326458*y-1433520)) * X^6
  have he := euler (4*(n-2)+1) (3*n+1-1) (n-1) A B Z (C 3) (C 2) R ha hb hz
  have h1 : 1 ≤ n := by omega
  have hv : 1 ≤ 3*n+1 := by omega
  rw [Nat.sub_add_cancel h1, Nat.sub_add_cancel hv] at he
  have cert :
      X * (((↑(4*(n-2)+1 : ℕ)+1 : PowerSeries ℤ) * C (3 : ℤ) * B
        + C (2 : ℤ) * ((3*n+1-1 : ℕ) : PowerSeries ℤ) * A) * R + A * B * derivative ℤ R)
        - (↑(n-1 : ℕ)+1 : PowerSeries ℤ) * A * B * R =
        C ((y-1) * (24*y*(3*y-2)*(3*y-1)*(731*y^2-1963*y+1320))) * T 0
        + C ((y-1) * (-5886743*y^5+25437502*y^4-40795693*y^3+30039782*y^2-10121040*y+1267200)) * T 1
        + C ((y-1) * (-3240*(2*y-3)*(4*y-5)*(4*y-3)*(731*y^2-501*y+88))) * T 2 := by
    simp only [R, Derivation.map_add, Derivation.leibniz, Derivation.leibniz_pow,
      derivative_C, derivative_X, smul_eq_mul, nsmul_eq_mul]
    norm_num [A, B, T, y, Nat.cast_sub hn, Nat.cast_sub h1, Nat.cast_sub hv]
    ring
  rw [cert, mul_add P, mul_add P, map_add, map_add, term 0 (by decide),
    term 1 (by decide), term 2 (by decide), Nat.sub_zero] at he
  dsimp only [y] at he
  apply mul_left_cancel₀ (show (n : ℤ)-1 ≠ 0 by omega)
  rw [mul_zero]
  linear_combination he

end OMA.GF386831

open OMA.GF386831

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a386831.lean#L951-L981 (via LTS Wiki)
set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a386831.main := by
  intro n hn
  have h₀ := three n (by omega)
  have h₁ := three (n-1) (by omega)
  have h₂ := three (n-2) (by omega)
  push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega), Nat.sub_sub] at h₁ h₂
  have hp : (731*(n : ℤ)^2-3425*(n : ℤ)+4014)*(731*(n : ℤ)^2-1963*(n : ℤ)+1320) ≠ 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n-4, by omega⟩
    push_cast
    ring_nf
    positivity
  apply mul_left_cancel₀ hp
  rw [mul_zero]
  linear_combination (781*(731*(n : ℤ)^2-3425*(n : ℤ)+4014)) * h₀
    + (27*(26343047*(n : ℤ)^2-97083678*(n : ℤ)+83870160)) * h₁
    + (5033745*(731*(n : ℤ)^2-1963*(n : ℤ)+1320)) * h₂
