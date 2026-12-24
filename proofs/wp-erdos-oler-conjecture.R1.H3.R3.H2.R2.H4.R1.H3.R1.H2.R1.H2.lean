import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H3_R1_H2_R1
import Mathlib

/-!
# The minimum area of a separated triangle on a small circle
An algebraic argument by Codex (gpt-6) for the triangle data from drdedge's
Claude Code-assisted Erdős–Oler formalization. The determinant is twice
the area. If its square is below 3/4, the circumradius formula forces all
three squared sides into [1,3]. Heron's polynomial on this cube has a
nonnegative expansion after subtracting 3.
-/

namespace EOArea
private lemma coords (A B : ℂ) : dist A B ^ 2 =
    (A.re-B.re)^2 + (A.im-B.im)^2 := by
  rw [dist_eq_norm_sub, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [sq]

private lemma cube (x y z d : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (h : x*y*z < 4*d^2) (hh : 4*d^2 = 4*x*y - (x+y-z)^2) :
    3 ≤ 4*d^2 := by
  by_contra! bad
  have m : x*y*z < 3 := h.trans bad
  have xy : x ≤ x*y := by nlinarith
  have yx : y ≤ x*y := by nlinarith
  have u : x*y ≤ x*y*z := by nlinarith
  have v : z ≤ x*y*z := by nlinarith
  have ax : x ≤ 3 := by linarith
  have ay : y ≤ 3 := by linarith
  have az : z ≤ 3 := by linarith
  nlinarith only [hh,bad,mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr ax),
    mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr ay),
    mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr az),
    mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy),
    mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hz),
    mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hz)]

private lemma radius (A B C O : ℂ) (R : ℝ) (a : dist A O = R)
    (b : dist B O = R) (c : dist C O = R) :
    (dist A B ^ 2)*(dist A C ^ 2)*(dist B C ^ 2) =
      4*((star (B-A)*(C-A)).im)^2*R^2 := by
  let x := dist A B ^ 2
  let y := dist A C ^ 2
  let f := (B.re-A.re)*(C.re-A.re)+(B.im-A.im)*(C.im-A.im)
  let p := (B.re-A.re)*(O.re-A.re)+(B.im-A.im)*(O.im-A.im)
  let q := (C.re-A.re)*(O.re-A.re)+(C.im-A.im)*(O.im-A.im)
  let d := (star (B-A)*(C-A)).im
  have hb := congrArg (fun r : ℝ => r^2) (b.trans a.symm)
  have hc := congrArg (fun r : ℝ => r^2) (c.trans a.symm)
  simp only [coords] at hb hc
  have hp : 2*p=x := by unfold p x; rw [coords]; linarith
  have hq : 2*q=y := by unfold q y; rw [coords]; linarith
  have hf : dist B C ^ 2=x+y-2*f := by unfold x y f; simp only [coords]; ring
  have gram : d^2 * R^2 = y*p^2+x*q^2-2*f*p*q := by
    rw [← a]
    unfold x y p q f d
    simp [coords,Complex.mul_im]
    ring
  change x*y*(dist B C ^ 2) = 4*d^2*R^2
  rw [hf, mul_assoc (4:ℝ), gram, show p=x/2 by linarith, show q=y/2 by linarith]
  ring

theorem triangle : ∀ (A B C O : ℂ) (R : ℝ),
    1 ≤ dist A B → 1 ≤ dist A C → 1 ≤ dist B C →
    R < 1 → dist A O = R → dist B O = R → dist C O = R →
    0 < (star (B-A)*(C-A)).im →
    0 ≤ 2/Real.sqrt 3 * (star (B-A)*(C-A)).im - 1 := by
  intro A B C O R ab ac bc hr a b c hd
  let d := (star (B-A)*(C-A)).im
  have hp : 0 < d := hd
  have t : R^2 < 1 := by nlinarith [show 0 ≤ R from a ▸ dist_nonneg]
  have low : 3 ≤ 4*d^2 := by
    refine cube (dist A B ^ 2) (dist A C ^ 2) (dist B C ^ 2) d
      (by nlinarith) (by nlinarith) (by nlinarith) ?_ ?_
    · rw [radius A B C O R a b c]
      change 4*d^2*R^2 < 4*d^2
      exact mul_lt_of_lt_one_right (by positivity) t
    · unfold d
      simp [coords, Complex.mul_im]
      ring
  have hs : Real.sqrt 3 ≤ 2*d := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  rw [sub_nonneg, div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
  exact hs
end EOArea
theorem OMA.solution : OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H3_R1_H2_R1.H2 := EOArea.triangle
