import OMAReductions.R_oeis_a030063_R3_H1_R1
import Mathlib

/-!
Dujella's gap for a Diophantine quadruple. The norm calculation gives a
dichotomy. If d is small enough, b,c,d must form an Euler triple.
The missing square ad+1 then falls strictly between consecutive squares.
-/

private lemma root {a d : ℤ} (ha : 0 < a) (hd : 0 < d) (h : IsSquare (a*d+1)) :
    ∃ u : ℤ, 0 < u ∧ u*u = a*d+1 := by
  obtain ⟨x,hx⟩ := h
  refine ⟨|x|,abs_pos.mpr (by intro h0; rw [h0] at hx; nlinarith),?_⟩
  rw [← sq,sq_abs,sq,hx]

private lemma regular {b c d t v w : ℤ} (hb : 0 < b) (hbc : b < c) (hcd : c < d)
    (ht : 0 < t) (hv : 0 < v) (hw : 0 < w)
    (ht' : t*t = b*c+1) (hv' : v*v = b*d+1) (hw' : w*w = c*d+1)
    (h : d ≤ 4*b*c) : d = b+c+2*t := by
  have hc : 0 < c := by omega
  have hd : 0 < d := by omega
  let A := b+c+d+2*b*c*d
  let B := 2*t*v*w
  have hp := mul_pos hb hc
  have hh : b*c*d < t*v*w := by
    have hh1 : (b*c)*(b*d)*(c*d) < (t*t)*(v*v)*(w*w) := by
      rw [ht',hv',hw']
      gcongr <;> omega
    by_contra! hle
    nlinarith only [hh1, mul_self_le_mul_self (show 0 ≤ t*v*w by positivity) hle]
  have hbig : 4*b*c*d < A+B := by unfold A B; linarith
  have hid : (A-B)*(A+B) = (d-b-c)^2-4*t*t := by
    unfold A B
    linear_combination -4*(v*w)^2*ht' - 4*(b*c+1)*w^2*hv' -
      4*(b*c+1)*(b*d+1)*hw' + 4*ht'
  have h₀ : 0 < A+B := lt_trans (by positivity) hbig
  have h₁ : 4*t*t < A+B := by
    nlinarith only [hbig, ht', mul_nonneg (show 0 ≤ b*c-1 by omega)
      (show 0 ≤ d-1 by omega),show 3 ≤ d by omega]
  have h₂ : (d-b-c)^2 < A+B := by
    nlinarith only [hbig,mul_le_mul_of_nonneg_right h hd.le,
      mul_pos (show 0 < b+c by omega) (show 0 < 2*d-b-c by omega)]
  have he : A = B := by
    rcases lt_trichotomy A B with hlt|heq|hlt
    · nlinarith only [hid,h₁,sq_nonneg (d-b-c),
        mul_nonpos_of_nonpos_of_nonneg (show A-B+1 ≤ 0 by omega) h₀.le]
    · exact heq
    · nlinarith only [hid,h₂,sq_nonneg t,mul_nonneg (show 0 ≤ A-B-1 by omega) h₀.le]
  have hbt : b < t := by nlinarith
  rw [he] at hid
  have hz : (d-b-c-2*t)*(d-b-c+2*t) = 0 := by nlinarith
  have := (mul_eq_zero.mp hz).resolve_right (by omega)
  omega

theorem OMA.solution : OMA.R_oeis_a030063_R3_H1_R1.H1 := by
  intro a b c d ha hab hbc hcd hr hs ht hu hv hw
  have hb : 0 < b := by omega
  have hc : 0 < c := by omega
  have hd : 0 < d := by omega
  obtain ⟨r,hr,hr'⟩ := root ha hb hr
  obtain ⟨s,hs,hs'⟩ := root ha hc hs
  obtain ⟨t,ht,ht'⟩ := root hb hc ht
  obtain ⟨u,hu,hu'⟩ := root ha hd hu
  obtain ⟨v,hv,hv'⟩ := root hb hd hv
  obtain ⟨w,hw,hw'⟩ := root hc hd hw
  by_contra! h
  have he := regular hb hbc hcd ht hv hw ht' hv' hw' h
  have hhi : a*t < r*s := by
    have hid : (r*s)^2-(a*t)^2 = a*(b+c-a)+1 := by
      linear_combination s^2*hr' + (a*b+1)*hs' - a^2*ht'
    by_contra! hle
    nlinarith only [hid,mul_pos ha (show 0 < b+c-a by omega),
      mul_self_le_mul_self (mul_pos hr hs).le hle]
  have hlo : (r-1)*(s-1) < a*t := by
    have h₁ : (r-1)^2 ≤ a*b := by nlinarith only [hr,hr']
    have h₂ : (s-1)^2 ≤ a*c := by nlinarith only [hs,hs']
    by_contra! hle
    nlinarith only [mul_le_mul h₁ h₂ (sq_nonneg _) (mul_pos ha hb).le,
      mul_self_le_mul_self (mul_pos ha ht).le hle,congrArg (fun x => a^2*x) ht',
      show 0 < a^2 by positivity]
  rw [he] at hu'
  have h₁ : u < r+s := by
    by_contra! hle
    nlinarith only [hu',hr',hs',hhi,mul_self_le_mul_self (show 0 ≤ r+s by omega) hle]
  have h₂ : r+s-1 < u := by
    by_contra! hle
    nlinarith only [hu',hr',hs',hlo,mul_self_le_mul_self hu.le hle]
  omega
