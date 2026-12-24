import OMAStatements.S_oeis_a386834
import Mathlib

-- Original proof credit: @hermitokatt (Lean proof with Claude Code)

/-!
Joint shorter proof by Gemini 4 Neon & Codex (GPT-6.2 Astra) for @qwe75983.
Target: `oeis-a386834` (shorter optimization)
Compresses the Zeilberger order-2 telescoping certificate proof by expressing all
shifted binomial ratios directly over `ℚ` and closing the telescoping identity by
`field_simp; ring` instead of an expanded 74KB `linear_combination`.
-/

namespace OMA.A386834Short

open OMA.S_oeis_a386834

private theorem diag_q (M K : ℕ) :
    (M.choose K : ℚ) = ((K : ℚ) + 1) / ((M : ℚ) + 1) * ((M + 1).choose (K + 1) : ℚ) := by
  have h : ((M : ℚ) + 1) * (M.choose K : ℚ) = ((M + 1).choose (K + 1) : ℚ) * ((K : ℚ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq M K
  have hM : (M : ℚ) + 1 ≠ 0 := by positivity
  field_simp [hM]; linarith

private theorem diag_up_q (M K : ℕ) :
    ((M + 1).choose (K + 1) : ℚ) = ((M : ℚ) + 1) / ((K : ℚ) + 1) * (M.choose K : ℚ) := by
  have h : ((M : ℚ) + 1) * (M.choose K : ℚ) = ((M + 1).choose (K + 1) : ℚ) * ((K : ℚ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq M K
  have hK : (K : ℚ) + 1 ≠ 0 := by positivity
  field_simp [hK]; linarith

private theorem vert_q (M K : ℕ) :
    (M.choose K : ℚ) = ((M : ℚ) + 1 - K) / ((M : ℚ) + 1) * ((M + 1).choose K : ℚ) := by
  have h : (M.choose K : ℚ) * ((M : ℚ) + 1) = ((M + 1).choose K : ℚ) * ((M : ℚ) + 1 - K) := by
    rcases Nat.lt_or_ge (M + 1) K with hlt | hle
    · rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (by omega : M < K)]; simp
    · have e : ((M.choose K * (M + 1) : ℕ) : ℚ) = (((M + 1).choose K * (M + 1 - K) : ℕ) : ℚ) := by
        exact_mod_cast Nat.choose_mul_succ_eq M K
      push_cast [Nat.cast_sub hle] at e; linarith
  have hM : (M : ℚ) + 1 ≠ 0 := by positivity
  field_simp [hM]; linarith

private theorem vert_up_q (M K : ℕ) (hKM : K ≤ M) :
    ((M + 1).choose K : ℚ) = ((M : ℚ) + 1) / ((M : ℚ) + 1 - K) * (M.choose K : ℚ) := by
  have h := vert_q M K
  have hM : (M : ℚ) + 1 ≠ 0 := by positivity
  have hsub : (M : ℚ) + 1 - K ≠ 0 := by
    have : (K : ℚ) ≤ (M : ℚ) := by exact_mod_cast hKM
    linarith
  field_simp [hM, hsub] at h ⊢; linarith

private theorem jup_q (M K : ℕ) :
    (M.choose (K + 1) : ℚ) = ((M : ℚ) - K) / ((K : ℚ) + 1) * (M.choose K : ℚ) := by
  have h : (M.choose (K + 1) : ℚ) * ((K : ℚ) + 1) = (M.choose K : ℚ) * ((M : ℚ) - K) := by
    rcases Nat.lt_or_ge M K with hlt | hle
    · rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (by omega : M < K + 1)]; simp
    · have e : ((M.choose (K + 1) * (K + 1) : ℕ) : ℚ) = ((M.choose K * (M - K) : ℕ) : ℚ) := by
        exact_mod_cast Nat.choose_succ_right_eq M K
      push_cast [Nat.cast_sub hle] at e; linarith
  have hK : (K : ℚ) + 1 ≠ 0 := by positivity
  field_simp [hK]; linarith

private def F (m j : ℕ) : ℤ :=
  ((4 * m + 5).choose (3 * m + 4 + j) : ℤ) * ((3 * m + 2 + j).choose j : ℤ)

private def K (m : ℤ) : ℤ :=
  24 * (m + 1) * (m + 2) * (m + 3) * (2 * m + 5) * (3 * m + 4) * (3 * m + 5) * (4 * m + 11)

def c0 (m : ℤ) : ℤ :=
  16 * (2 * m + 3) * (4 * m + 7) * (4 * m + 9) * (77 * m ^ 3 + 577 * m ^ 2 + 1436 * m + 1188)

def c1 (m : ℤ) : ℤ :=
  37345*m^6 + 444779*m^5 + 2169837*m^4 + 5544205*m^3 + 7816610*m^2 + 5758776*m + 1729728

def c2 (m : ℤ) : ℤ :=
  -3 * (m + 3) * (3 * m + 7) * (3 * m + 8) * (77 * m ^ 3 + 346 * m ^ 2 + 513 * m + 252)

private def hc (m j : ℤ) : ℤ :=
  j * (j * (j * (j * (j * (j * (m * (m * (m * (m * (m * (-2079 * m - 23895) - 111945) - 273141) - 365400) - 253668) - 71280) + m * (m * (m * (m * (m * (m * (-9394 * m - 129376) - 746200) - 2327704) - 4220902) - 4421320) - 2456016) - 551232) + m * (m * (m * (m * (m * (m * (m * (139755 * m + 2203949) + 15141903) + 59245475) + 144494154) + 225039248) + 218575308) + 120994224) + 29196288) + m * (m * (m * (m * (m * (m * (m * (m * (1399860 * m + 25187928) + 200161660) + 921951550) + 2712144754) + 5283412414) + 6814364134) + 5609902348) + 2674285944) + 562323168) + m * (m * (m * (m * (m * (m * (m * (m * (m * (5041575 * m + 101779011) + 918331353) + 4875516283) + 16862008785) + 39683049145) + 64337623851) + 70935432373) + 50887303092) + 21443800308) + 4030413552) + m * (m * (m * (m * (m * (m * (m * (m * (m * (m * (8320158 * m + 186184872) + 1879944012) + 11303397690) + 44956837014) + 124164710760) + 242939955912) + 336678094698) + 323817606816) + 205831068204) + 77813511768) + 13254230880) + m * (m * (m * (m * (m * (m * (m * (m * (m * (m * (m * (5295213 * m + 130078791) + 1453001841) + 9757842615) + 43877011275) + 139174267293) + 319340830923) + 534184586181) + 646734457188) + 552911031648) + 317014732584) + 109517313600) + 17251242624

private def hpoly (m j : ℤ) : ℤ :=
  j * hc m j

private def H (m j : ℕ) : ℤ :=
  hpoly m j * ((4 * m + 12).choose (3 * m + 9 + j) : ℤ) * ((3 * m + 2 + j).choose j : ℤ)

private def rx0 (m j : ℚ) := ((3 * m + 5 + j : ℚ) / (4 * m + 6)) * ((3 * m + 6 + j : ℚ) / (4 * m + 7)) *
    ((3 * m + 7 + j : ℚ) / (4 * m + 8)) * ((m + 2 - j) / (4 * m + 9))

private def rx1 (m j : ℚ) := ((3 * m + 8 + j : ℚ) / (4 * m + 10)) * ((3 * m + 9 + j : ℚ) / (4 * m + 11)) *
    ((m + 3 - j : ℚ) / (4 * m + 12))

private def rx2 (m j : ℚ) := ((4 * m + 13 : ℚ) / (3 * m + 10 + j))

private def rxu (m j : ℚ) := ((m + 3 - j : ℚ) / (3 * m + 10 + j))

private def ry1 (m j : ℚ) := ((3 * m + 5 + j : ℚ) / (3 * m + 5)) * ((3 * m + 4 + j : ℚ) / (3 * m + 4)) *
    ((3 * m + 3 + j : ℚ) / (3 * m + 3))

private def ry2 (m j : ℚ) := ((3 * m + 8 + j : ℚ) / (3 * m + 8)) * ((3 * m + 7 + j : ℚ) / (3 * m + 7)) *
    ((3 * m + 6 + j : ℚ) / (3 * m + 6))

private def ryu (m j : ℚ) := ((3 * m + 3 + j : ℚ) / (j + 1))

private theorem hx1 (m j : ℕ) : ((4 * m + 9).choose (3 * m + 7 + j) : ℚ) =
    ((3 * m + 8 + j : ℚ) / (4 * m + 10)) * ((3 * m + 9 + j : ℚ) / (4 * m + 11)) *
    ((m + 3 - j : ℚ) / (4 * m + 12)) * ((4 * m + 12).choose (3 * m + 9 + j) : ℚ) := by
  rw [diag_q (4 * m + 9) (3 * m + 7 + j),
    show 4 * m + 9 + 1 = 4 * m + 10 by ring, show 3 * m + 7 + j + 1 = 3 * m + 8 + j by ring,
    diag_q (4 * m + 10) (3 * m + 8 + j),
    show 4 * m + 10 + 1 = 4 * m + 11 by ring, show 3 * m + 8 + j + 1 = 3 * m + 9 + j by ring,
    vert_q (4 * m + 11) (3 * m + 9 + j), show 4 * m + 11 + 1 = 4 * m + 12 by ring]
  push_cast; ring

private theorem hx0 (m j : ℕ) : ((4 * m + 5).choose (3 * m + 4 + j) : ℚ) =
    ((3 * m + 5 + j : ℚ) / (4 * m + 6)) * ((3 * m + 6 + j : ℚ) / (4 * m + 7)) *
    ((3 * m + 7 + j : ℚ) / (4 * m + 8)) * ((m + 2 - j : ℚ) / (4 * m + 9)) *
    ((4 * m + 9).choose (3 * m + 7 + j) : ℚ) := by
  rw [diag_q (4 * m + 5) (3 * m + 4 + j),
    show 4 * m + 5 + 1 = 4 * m + 6 by ring, show 3 * m + 4 + j + 1 = 3 * m + 5 + j by ring,
    diag_q (4 * m + 6) (3 * m + 5 + j),
    show 4 * m + 6 + 1 = 4 * m + 7 by ring, show 3 * m + 5 + j + 1 = 3 * m + 6 + j by ring,
    diag_q (4 * m + 7) (3 * m + 6 + j),
    show 4 * m + 7 + 1 = 4 * m + 8 by ring, show 3 * m + 6 + j + 1 = 3 * m + 7 + j by ring,
    vert_q (4 * m + 8) (3 * m + 7 + j), show 4 * m + 8 + 1 = 4 * m + 9 by ring]
  push_cast; ring

private theorem hx2 (m j : ℕ) : ((4 * m + 13).choose (3 * m + 10 + j) : ℚ) =
    ((4 * m + 13 : ℚ) / (3 * m + 10 + j)) * ((4 * m + 12).choose (3 * m + 9 + j) : ℚ) := by
  rw [show 4 * m + 13 = (4 * m + 12) + 1 by ring, show 3 * m + 10 + j = (3 * m + 9 + j) + 1 by ring,
    diag_up_q (4 * m + 12) (3 * m + 9 + j)]
  push_cast; ring

private theorem hxu (m j : ℕ) : ((4 * m + 12).choose (3 * m + 10 + j) : ℚ) =
    ((m + 3 - j : ℚ) / (3 * m + 10 + j)) * ((4 * m + 12).choose (3 * m + 9 + j) : ℚ) := by
  rw [show 3 * m + 10 + j = (3 * m + 9 + j) + 1 by ring, jup_q (4 * m + 12) (3 * m + 9 + j)]
  push_cast; ring

private theorem hy1 (m j : ℕ) : ((3 * m + 5 + j).choose j : ℚ) =
    ((3 * m + 5 + j : ℚ) / (3 * m + 5)) * ((3 * m + 4 + j : ℚ) / (3 * m + 4)) *
    ((3 * m + 3 + j : ℚ) / (3 * m + 3)) * ((3 * m + 2 + j).choose j : ℚ) := by
  rw [show 3 * m + 5 + j = (3 * m + 4 + j) + 1 by ring, vert_up_q (3 * m + 4 + j) j (by omega),
    show 3 * m + 4 + j = (3 * m + 3 + j) + 1 by ring, vert_up_q (3 * m + 3 + j) j (by omega),
    show 3 * m + 3 + j = (3 * m + 2 + j) + 1 by ring, vert_up_q (3 * m + 2 + j) j (by omega)]
  push_cast; ring

private theorem hy2 (m j : ℕ) : ((3 * m + 8 + j).choose j : ℚ) =
    ((3 * m + 8 + j : ℚ) / (3 * m + 8)) * ((3 * m + 7 + j : ℚ) / (3 * m + 7)) *
    ((3 * m + 6 + j : ℚ) / (3 * m + 6)) * ((3 * m + 5 + j).choose j : ℚ) := by
  rw [show 3 * m + 8 + j = (3 * m + 7 + j) + 1 by ring, vert_up_q (3 * m + 7 + j) j (by omega),
    show 3 * m + 7 + j = (3 * m + 6 + j) + 1 by ring, vert_up_q (3 * m + 6 + j) j (by omega),
    show 3 * m + 6 + j = (3 * m + 5 + j) + 1 by ring, vert_up_q (3 * m + 5 + j) j (by omega)]
  push_cast; ring

private theorem hyu (m j : ℕ) : ((3 * m + 3 + j).choose (j + 1) : ℚ) =
    ((3 * m + 3 + j : ℚ) / (j + 1)) * ((3 * m + 2 + j).choose j : ℚ) := by
  rw [show 3 * m + 3 + j = (3 * m + 2 + j) + 1 by ring, diag_up_q (3 * m + 2 + j) j]
  push_cast; ring

private def p0 (m j : ℚ) : ℚ := 6 * (m + 1) * (3 * m + 4) * (3 * m + 5) * (j - m - 3) * (j - m - 2) * (j + 3 * m + 5) * (j + 3 * m + 6) * (j + 3 * m + 7) * (j + 3 * m + 8) * (j + 3 * m + 9) * (77 * m ^ 3 + 577 * m ^ 2 + 1436 * m + 1188)

private theorem term0 (m j : ℕ) : (K m : ℚ) * (c0 m : ℚ) * (rx0 m j * rx1 m j) = p0 m j := by
  simp only [rx0, rx1, K, c0, p0]
  push_cast
  field_simp
  ring

private def p1 (m j : ℚ) : ℚ := -(m + 2) * (j - m - 3) * (j + 3 * m + 3) * (j + 3 * m + 4) * (j + 3 * m + 5) * (j + 3 * m + 8) * (j + 3 * m + 9) * (37345 * m ^ 6 + 444779 * m ^ 5 + 2169837 * m ^ 4 + 5544205 * m ^ 3 + 7816610 * m ^ 2 + 5758776 * m + 1729728)

private theorem term1 (m j : ℕ) : (K m : ℚ) * (c1 m : ℚ) * (rx1 m j * ry1 m j) = p1 m j := by
  simp only [rx1, ry1, K, c1, p1]
  push_cast
  field_simp
  ring

private def p2 (m j : ℚ) : ℚ := -8 * (m + 3) ^ 2 * (2 * m + 5) * (4 * m + 11) * (4 * m + 13) * (j + 3 * m + 3) * (j + 3 * m + 4) * (j + 3 * m + 5) * (j + 3 * m + 6) * (j + 3 * m + 7) * (j + 3 * m + 8) * (77 * m ^ 3 + 346 * m ^ 2 + 513 * m + 252)

private theorem term2 (m j : ℕ) : ((j : ℚ) + 3*m + 10) * ((K m : ℚ) * (c2 m : ℚ) * (rx2 m j * (ry2 m j * ry1 m j))) = p2 m j := by
  simp only [rx2, ry2, ry1, K, c2, p2]
  push_cast
  field_simp
  ring

private def p3 (m j : ℚ) : ℚ := -(j - m - 3) * (j + 3 * m + 3)

private theorem term3 (m j : ℕ) : ((j : ℚ) + 3*m + 10) * ((j+1) * (rxu m j * ryu m j)) = p3 m j := by
  simp only [rxu, ryu, p3]
  field_simp
  ring

private theorem scalar_polynomial (m j : ℕ) : ((j : ℚ) + 3*m + 10) * (p0 m j + p1 m j) + p2 m j =
      (hc m (j+1) : ℚ) * p3 m j - ((j : ℚ) + 3*m + 10) * (hpoly m j : ℚ) := by
  unfold p0 p1 p2 p3 hpoly hc
  push_cast
  ring

private theorem coefficient_identity (m j : ℕ) :
    (K m : ℚ) * ((c0 m : ℚ) * (rx0 m j * rx1 m j) +
      (c1 m : ℚ) * (rx1 m j * ry1 m j) + (c2 m : ℚ) * (rx2 m j * (ry2 m j * ry1 m j))) =
    (hpoly m (j+1) : ℚ) * (rxu m j * ryu m j) - (hpoly m j : ℚ) := by
  have D : (j : ℚ) + 3*m + 10 ≠ 0 := by positivity
  apply mul_left_cancel₀ D
  have polynomial := scalar_polynomial m j
  unfold hpoly
  push_cast only [Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_natCast]
  unfold hpoly at polynomial
  push_cast only [Int.cast_mul, Int.cast_natCast] at polynomial
  linear_combination ((j : ℚ) + 3*m + 10) * (term0 m j + term1 m j) + term2 m j -
    (hc m (j+1) : ℚ) * term3 m j + polynomial

private theorem lift_coefficients (k a b c h g r₀ r₁ r₂ s₁ s₂ u v x y : ℚ)
    (e : k * (a * (r₀*r₁) + b * (r₁*s₁) + c * (r₂*(s₂*s₁))) =
      h * (u*v) - g) :
    k * (a * ((r₀ * (r₁*x))*y) + b * ((r₁*x)*(s₁*y)) + c * ((r₂*x)*(s₂*(s₁*y)))) =
      h * (u*x) * (v*y) - g*x*y := by
  linear_combination (x*y)*e

private theorem tele (m j : ℕ) :
    K m * (c0 m * F m j + c1 m * F (m + 1) j + c2 m * F (m + 2) j) = H m (j + 1) - H m j := by
  suffices hq : ((K m * (c0 m * F m j + c1 m * F (m + 1) j + c2 m * F (m + 2) j) : ℤ) : ℚ) =
      ((H m (j + 1) - H m j : ℤ) : ℚ) by exact_mod_cast hq
  unfold F H
  rw [show 4 * (m + 1) + 5 = 4 * m + 9 by ring, show 3 * (m + 1) + 4 + j = 3 * m + 7 + j by ring,
    show 3 * (m + 1) + 2 + j = 3 * m + 5 + j by ring, show 4 * (m + 2) + 5 = 4 * m + 13 by ring,
    show 3 * (m + 2) + 4 + j = 3 * m + 10 + j by ring, show 3 * (m + 2) + 2 + j = 3 * m + 8 + j by ring,
    show 3 * m + 9 + (j + 1) = 3 * m + 10 + j by ring, show 3 * m + 2 + (j + 1) = 3 * m + 3 + j by ring]
  push_cast
  rw [hx0, hx1, hx2, hxu, hy2, hy1, hyu]
  apply lift_coefficients
  exact coefficient_identity m j

private theorem F_zero (m j : ℕ) (h : m + 2 ≤ j) : F m j = 0 := by
  unfold F
  rw [Nat.choose_eq_zero_of_lt (by omega : 4 * m + 5 < 3 * m + 4 + j)]
  simp

private theorem sum_ext (m d : ℕ) :
    ∑ j ∈ Finset.range (m + 2 + d), F m j = ∑ j ∈ Finset.range (m + 2), F m j := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← add_assoc, Finset.sum_range_succ, ih, F_zero m (m + 2 + d) (by omega), add_zero]

private theorem a_eq (m : ℕ) : a (m + 1) = ∑ j ∈ Finset.range (m + 2), F m j := by
  unfold a
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  unfold F
  rw [show m + 1 + 1 - 1 - j = m + 1 - j by omega,
    show 4 * (m + 1) - (m + 1 - j) - 1 = 3 * m + 2 + j by omega,
    show m + 1 - (m + 1 - j) = j by omega,
    Nat.choose_symm_of_eq_add (show 4 * (m + 1) + 1 = (m + 1 - j) + (3 * m + 4 + j) by omega),
    show 4 * (m + 1) + 1 = 4 * m + 5 by ring]

theorem Z (m : ℕ) : c0 m * a (m + 1) + c1 m * a (m + 2) + c2 m * a (m + 3) = 0 := by
  have key : ∑ j ∈ Finset.range (m + 4),
      K m * (c0 m * F m j + c1 m * F (m + 1) j + c2 m * F (m + 2) j) = 0 := by
    rw [Finset.sum_congr rfl (fun j _ => tele m j), Finset.sum_range_sub]
    unfold H hpoly
    rw [Nat.choose_eq_zero_of_lt (show 4 * m + 12 < 3 * m + 9 + (m + 4) by omega)]
    simp
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at key
  have h0 := a_eq m
  have h1 := a_eq (m + 1)
  have h2 := a_eq (m + 2)
  rw [← sum_ext m 2, show m + 2 + 2 = m + 4 by ring] at h0
  rw [← sum_ext (m + 1) 1, show m + 1 + 2 + 1 = m + 4 by ring, show m + 1 + 1 = m + 2 by ring] at h1
  rw [show m + 2 + 2 = m + 4 by ring, show m + 2 + 1 = m + 3 by ring] at h2
  have hK : K m ≠ 0 := by unfold K; positivity
  refine (mul_eq_zero.mp ?_).resolve_left hK
  linear_combination K m * c0 m * h0 + K m * c1 m * h1 + K m * c2 m * h2 + key

end OMA.A386834Short

open OMA.S_oeis_a386834 OMA.A386834Short in
theorem OMA.solution : type_of% @OMA.S_oeis_a386834.main := by
  intro n hn
  rcases Nat.lt_or_ge n 4 with h4 | h4
  · obtain rfl : n = 3 := by omega
    decide
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
      show m + 4 - 3 = m + 1 by omega]
    have z0 := OMA.A386834Short.Z m
    have z1 := OMA.A386834Short.Z (m + 1)
    rw [show m + 1 + 1 = m + 2 by ring, show m + 1 + 2 = m + 3 by ring,
      show m + 1 + 3 = m + 4 by ring] at z1
    unfold OMA.A386834Short.c0 OMA.A386834Short.c1 OMA.A386834Short.c2 at z0 z1
    push_cast at z0 z1 ⊢
    have hd : (77 * (m : ℤ) ^ 3 + 577 * (m : ℤ) ^ 2 + 1436 * (m : ℤ) + 1188) ≠ 0 := by positivity
    refine (mul_eq_zero.mp ?_).resolve_left hd
    linear_combination (-6 * (39221117 * (m : ℤ) + 105934708)) * z0 +
      (-(16543753 * (m : ℤ) + 39179079)) * z1
