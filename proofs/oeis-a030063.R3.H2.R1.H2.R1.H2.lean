import OMAReductions.R_oeis_a030063_R3_H2_R1_H2_R1
import Mathlib

/-!
If the recurrence values agree then the quadratic polynomials
m u − m² a and n v − n² b agree modulo d. For small indices
they agree in the integers. Taking a difference of squares
then forces both indices and both entries to be equal.
-/

private lemma residue {a d u : ℤ} {f : ℕ → ℤ} (h0 : f 0 = 0) (h1 : f 1 = u-a)
    (hr : ∀ k : ℕ, f (k+2) = (4*a*d+2)*f (k+1) - f k - 2*a) (m : ℕ) :
    ∃ t : ℤ, f m = (m:ℤ)*u - (m:ℤ)^2*a + d*t := by
  induction m using Nat.twoStepInduction with
  | zero => exact ⟨0, by simp [h0]⟩
  | one => exact ⟨0, by simp [h1]⟩
  | more m ih ih' =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨s,hs⟩ := ih'
    refine ⟨4*a*f (m+1)+2*s-t, ?_⟩
    rw [hr m, ht, hs]
    push_cast
    ring

private lemma small {a b d u v m n : ℤ} (ha : 0 < a) (hab : a < b) (hbd : b < d)
    (hu : 0 < u) (hv : 0 < v) (hu' : u*u = a*d+1) (hv' : v*v = b*d+1)
    (hn : 0 < n) (hnm : n ≤ m) (h : 16*b*m^2 ≤ d) {s t : ℤ}
    (he : m*u-m^2*a+d*s = n*v-n^2*b+d*t) : False := by
  have hb : 0 < b := by omega
  have hd : 0 < d := by omega
  have hm : 0 < m := by omega
  have huv : u < v := by
    nlinarith only [hu',hv',hu,hv,mul_pos (sub_pos.mpr hab) hd]
  have hmv : 3*(m*v) < d := by
    have hbd' : 2 ≤ b*d := by
      nlinarith only [hb,hbd,hd, show 2 ≤ b by omega]
    by_contra! hle
    nlinarith only [mul_le_mul_of_nonneg_right h hd.le,
      congrArg (fun x => m^2*x) hv',
      mul_pos (show 0 < m^2 by positivity) (show 0 < 7*(b*d)-9 by omega),
      mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ 3*(m*v)+d by omega)]
  have hmu := mul_lt_mul_of_pos_left huv hm
  have hnv := mul_le_mul_of_nonneg_right hnm hv.le
  have hu0 := mul_pos hm hu
  have hv0 := mul_pos hn hv
  have hs : n^2 ≤ m^2 := by nlinarith only [hn,hnm]
  have ham := mul_lt_mul_of_pos_right hab (show 0 < m^2 by positivity)
  have han := mul_le_mul_of_nonneg_left hs hb.le
  have ha0 := mul_pos (show 0 < m^2 by positivity) ha
  have hb0 := mul_pos (show 0 < n^2 by positivity) hb
  have hm2 := mul_le_mul_of_nonneg_right (show 1 ≤ b by omega) (sq_nonneg m)
  have hadd : m*u-m^2*a = n*v-n^2*b := by
    rcases lt_trichotomy s t with hst|hst|hst
    · exfalso
      linarith only [he,ham,han,ha0,hb0,h,hmu,hmv,hu0,hv0,hd,
        mul_le_mul_of_nonneg_left (show s+1 ≤ t by omega) hd.le]
    · rw [hst] at he; exact add_right_cancel he
    · exfalso
      linarith only [he,ham,han,ha0,hb0,h,hnv,hmv,hu0,hv0,hd,
        mul_le_mul_of_nonneg_left (show t+1 ≤ s by omega) hd.le]
  let T := m^2*a-n^2*b
  let L := d-m*u-n*v
  have hl : m^2 < L := by
    unfold L
    linarith only [hm2,h,hmv,hmu,hnv,hd]
  have hid : T*L = n^2-m^2 := by
    unfold T L
    linear_combination (m*u+n*v)*hadd - m^2*hu' + n^2*hv'
  have hl0 : 0 < L := (sq_nonneg m).trans_lt hl
  rcases lt_trichotomy T 0 with ht|ht|ht
  · linarith only [hl,hid,mul_le_mul_of_nonneg_right (show T ≤ -1 by omega) hl0.le,
      sq_nonneg n]
  · have hmn : m = n := by
      rw [ht,zero_mul] at hid
      nlinarith only [hid,hm,hn,hnm]
    subst n
    unfold T at ht
    linarith only [ht,ham]
  · linarith only [hid,hs,mul_pos ht hl0]

theorem OMA.solution : OMA.R_oeis_a030063_R3_H2_R1_H2_R1.H2 := by
  intro a b d u v ha hab hbd hu hv hu' hv' f g f0 f1 fr g0 g1 gr m n hn hnm he
  obtain ⟨s,hs⟩ := residue f0 f1 fr m
  obtain ⟨t,ht⟩ := residue g0 g1 gr n
  by_contra! h
  exact small ha hab hbd hu hv hu' hv' (show (0:ℤ) < n by omega)
    (show (n:ℤ) ≤ m by omega) h (hs.symm.trans (he.trans ht))
