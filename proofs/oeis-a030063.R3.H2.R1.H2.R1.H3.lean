import OMAReductions.R_oeis_a030063_R3_H2_R1_H2_R1
import Mathlib

/-!
Strict ordering of the first terms propagates through the inhomogeneous
recurrences. The first term on the larger side is also smaller than the
second term on the smaller side.
-/

private lemma start {a b d r u v : ℤ} (ha : 0 < a) (hab : a < b) (hbd : b < d)
    (hr : 0 < r) (hu : 0 < u) (hv : 0 < v) (hr' : r*r = a*b+1)
    (hu' : u*u = a*d+1) (hv' : v*v = b*d+1) (h : d ≠ a+b+2*r) :
    u-a < v-b := by
  let A := a+b+d+2*a*b*d
  let B := 2*r*u*v
  have hid : (A-B)*(A+B) = (d-a-b)^2-4*r*r := by
    unfold A B
    linear_combination -4*(u*v)^2 * hr' - 4*(a*b+1)*v^2 * hu' -
      4*(a*b+1)*(a*d+1) * hv' + 4*hr'
  have hb : 0 < b := by omega
  have hd : 3 ≤ d := by omega
  have hB : 0 < B := by unfold B; positivity
  have big : 4*r*r < A+B := by
    unfold A
    nlinarith only [ha,hb,hd,hB,hr',mul_nonneg (mul_pos ha hb).le (show 0 ≤ d-2 by omega)]
  have hgap : 4*r*r ≤ (d-a-b)^2 := by
    by_cases hAB : A < B
    · have hlt : 0 < A+B := by nlinarith
      nlinarith only [hid,big,sq_nonneg (d-a-b),
        mul_nonpos_of_nonpos_of_nonneg (show A-B+1 ≤ 0 by omega) hlt.le]
    · have hlt : 0 < A+B := by nlinarith
      nlinarith only [hid,mul_nonneg (show 0 ≤ A-B by omega) hlt.le]
  have har : a < r := by nlinarith
  have hg : a+b+2*r < d := by
    by_contra! hle
    nlinarith only [hgap,mul_pos (show 0 < a+b+2*r-d by omega) (show 0 < d-a-b+2*r by omega)]
  have h2u : 2*u < d+a-b := by
    by_contra! hle
    nlinarith only [hu',hr',mul_pos (show 0 < d-a-b-2*r by omega)
      (show 0 < d-a-b+2*r by omega),mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ 2*u+(d+a-b) by omega)]
  by_contra! hle
  nlinarith only [hu',hv',mul_pos (sub_pos.mpr hab) (show 0 < d+a-b-2*u by omega),
    mul_nonneg (show 0 ≤ u+b-a-v by omega) (show 0 ≤ u+b-a+v by omega)]

theorem OMA.solution : OMA.R_oeis_a030063_R3_H2_R1_H2_R1.H3 := by
  intro a b d r u v ha hab hbd hr hu hv hr' hu' hv' f g f0 f1 fr g0 g1 gr m n hm hn he h
  have hb : 0 < b := by omega
  have hd : 0 < d := by omega
  have hstart := start ha hab hbd hr hu hv hr' hu' hv' h
  have hau : a < u := by nlinarith
  have hvd : v < d := by
    nlinarith only [hv',hd,hbd,hv,show 3 ≤ d by omega,
      mul_nonneg (show 0 ≤ d-b-1 by omega) hd.le]
  have grow (k : ℕ) : 0 ≤ f k ∧ f k < f (k+1) := by
    induction k with
    | zero => simp only [zero_add]; omega
    | succ k ih =>
      have hp : 1 ≤ d * f (k+1) := Int.mul_pos hd (by omega)
      constructor
      · omega
      · rw [fr]
        nlinarith only [ih.2,ha,mul_le_mul_of_nonneg_left hp ha.le]
  have compare (k : ℕ) : f k ≤ g k ∧ g k-f k < g (k+1)-f (k+1) := by
    induction k with
    | zero => simp only [zero_add]; omega
    | succ k ih =>
      have hfk := grow k
      have hp : 1 ≤ d * f (k+1) := Int.mul_pos hd (by omega)
      constructor
      · omega
      · rw [fr, gr]
        nlinarith only [ih.2,
          mul_nonneg (show 0 ≤ b*d by positivity) (show 0 ≤ g (k+1)-f (k+1) by omega),
          mul_nonneg (show 0 ≤ b-a by omega) (show 0 ≤ 4*(d*f (k+1))-2 by omega)]
  have hmono : StrictMono f := strictMono_nat_of_lt_succ (fun k => (grow k).2)
  have hl : f n < g n := by
    cases n with
    | zero => omega
    | succ k => have := compare k; omega
  have hnm : n < m := hmono.lt_iff_lt.mp (hl.trans_eq he.symm)
  refine ⟨?_,hnm⟩
  by_contra! hn2
  have hn1 : n = 1 := by omega
  have hh : f 2 ≤ f m := hmono.monotone (by omega)
  have hbig : d < f 2 := by
    rw [fr 0, f0, f1]
    nlinarith only [hd, ha, hau, show a < d by omega,
      mul_nonneg (show 0 ≤ a*d by positivity) (show 0 ≤ u-a-1 by omega),
      mul_nonneg (show 0 ≤ a-1 by omega) hd.le]
  subst n
  omega
