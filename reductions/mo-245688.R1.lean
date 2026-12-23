import OMAStatements.S_mo_245688

/-!
A two-descent search for simultaneous rational circle ordinates.
The first step uses the duplication formula on the cubic with roots 0, 1, r².
The second step is a search for three explicit squares in two rational variables.
The converse below shows that this search keeps every witness to the original question.
-/

namespace OMA.R_mo_245688_R1

open OMA.S_mo_245688

def H1 : Prop :=
  ∀ r x y : ℚ, y ^ 2 = x * (x - 1) * (x - r ^ 2) → x ^ 2 - r ^ 2 ≠ 0 →
    let t := 2 * y / (x ^ 2 - r ^ 2)
    IsSine t ∧ IsSine (r * t)

def H2 : Prop :=
  ∃ r x : ℚ, r ≠ 0 ∧ x ^ 2 - r ^ 2 ≠ 0 ∧
    let c := x * (x - 1) * (x - r ^ 2)
    let d := x ^ 2 - r ^ 2
    c ≠ 0 ∧ IsSquare c ∧ IsSquare (d ^ 2 - 4 * (1 + r) ^ 2 * c) ∧
      IsSquare (d ^ 2 - 4 * (1 - r) ^ 2 * c)

private theorem sine_of_square {d w z : ℚ} (hd : d ≠ 0) (h : d^2 - w^2 = z^2) :
    IsSine (w / d) := by
  refine ⟨z / d, ?_⟩
  field_simp
  nlinarith

theorem main : H1 → H2 → type_of% @OMA.S_mo_245688.main := by
  intro h₁ h₂
  obtain ⟨r, x, hr, hd, hc, ⟨y, hy⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩ := h₂
  let d := x ^ 2 - r ^ 2
  let t := 2 * y / d
  have hcurve : y ^ 2 = x * (x - 1) * (x - r ^ 2) := by simpa [sq] using hy.symm
  have hy0 : y ≠ 0 := by intro h; apply hc; rw [← hcurve, h]; norm_num
  have ht : t ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hy0) hd
  obtain ⟨hs, hrs⟩ := h₁ r x y hcurve hd
  refine ⟨t, r*t, ht, mul_ne_zero hr ht, hs, hrs, ?_, ?_⟩
  · rw [show t + r*t = (2 * (1+r) * y) / d by dsimp [t]; ring]
    apply sine_of_square hd (z := a)
    linear_combination ha - 4 * (1+r)^2 * hcurve
  · rw [show t - r*t = (2 * (1-r) * y) / d by dsimp [t]; ring]
    apply sine_of_square hd (z := b)
    linear_combination hb - 4 * (1-r)^2 * hcurve

/-- A point in the original search supplies all three squares after halving.
The roots of the two complementary squares may be chosen nonnegative. -/
theorem search_complete {u v : ℚ} (hu : u ≠ 0) (hv : v ≠ 0)
    (su : IsSine u) (sv : IsSine v) (sp : IsSine (u+v)) (sm : IsSine (u-v)) : H2 := by
  obtain ⟨a₀, ha₀⟩ := su
  obtain ⟨b₀, hb₀⟩ := sv
  obtain ⟨p, hp⟩ := sp
  obtain ⟨q, hq⟩ := sm
  let a := |a₀|
  let b := |b₀|
  have ha : a^2 = 1-u^2 := by simpa [a, sq_abs, ← sq] using ha₀.symm
  have hb : b^2 = 1-v^2 := by simpa [b, sq_abs, ← sq] using hb₀.symm
  have hAB : 0 < a+b := by
    have ha0 : 0 ≤ a := abs_nonneg _
    have hb0 : 0 ≤ b := abs_nonneg _
    by_contra! h
    have za : a = 0 := by linarith
    have zb : b = 0 := by linarith
    rw [za] at ha
    rw [zb] at hb
    nlinarith [sq_nonneg p, sq_nonneg q]
  let X := (1+a)*(1+b)
  let Y := X*(a+b)
  have hY : Y ≠ 0 := by
    have ha0 : 0 ≤ a := abs_nonneg _
    have hb0 : 0 ≤ b := abs_nonneg _
    dsimp only [Y, X]
    positivity
  have hX₁ : X-u^2 = (1+a)*(a+b) := by dsimp [X]; nlinarith [ha]
  have hX₂ : X-v^2 = (1+b)*(a+b) := by dsimp [X]; nlinarith [hb]
  have hC : Y^2 = X*(X-u^2)*(X-v^2) := by rw [hX₁,hX₂]; dsimp [X,Y]; ring
  have hD : X^2-u^2*v^2 = 2*Y := by
    rw [show u^2 = 1-a^2 by linarith, show v^2 = 1-b^2 by linarith]
    dsimp [X,Y]
    ring
  let r := v/u
  let x := X/u^2
  let y := Y/u^3
  let d := x^2-r^2
  have curve : x*(x-1)*(x-r^2) = y^2 := by
    dsimp [x,r,y]
    field_simp
    linear_combination -hC
  have dup : d*u = 2*y := by
    dsimp [d,x,r,y]
    field_simp
    linear_combination hD
  have hy : y ≠ 0 := div_ne_zero hY (pow_ne_zero _ hu)
  have hd : d ≠ 0 := by intro hz; rw [hz, zero_mul] at dup; exact hy (by linarith)
  refine ⟨r, x, div_ne_zero hv hu, hd, ?_, ?_, ?_, ?_⟩
  · rw [curve]
    exact pow_ne_zero _ hy
  · exact ⟨y, by simpa only [sq] using curve⟩
  · refine ⟨d*p, ?_⟩
    rw [curve]
    change d^2 - 4*(1+r)^2*y^2 = _
    have hr : r*u = v := div_mul_cancel₀ _ hu
    have ht : 2*(1+r)*y = d*(u+v) := by rw [← hr]; linear_combination -(1+r)*dup
    calc
      _ = d^2 - (2*(1+r)*y)^2 := by ring
      _ = (d*p)*(d*p) := by rw [ht]; linear_combination d^2 * hp
  · refine ⟨d*q, ?_⟩
    rw [curve]
    change d^2 - 4*(1-r)^2*y^2 = _
    have hr : r*u = v := div_mul_cancel₀ _ hu
    have ht : 2*(1-r)*y = d*(u-v) := by rw [← hr]; linear_combination -(1-r)*dup
    calc
      _ = d^2 - (2*(1-r)*y)^2 := by ring
      _ = (d*q)*(d*q) := by rw [ht]; linear_combination d^2 * hq

end OMA.R_mo_245688_R1
