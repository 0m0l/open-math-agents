import OMAStatements.S_arxiv_2503_11847
import Mathlib

open OMA.S_arxiv_2503_11847

private lemma radiusDer {t : ℝ} (ht : 0 < t) :
    HasDerivAt rearRadius (rearRadius t / (2*t)) t := by
  have hp := Real.pi_pos
  have h := ((hasDerivAt_id t).div_const (2*Real.pi)).sqrt (by dsimp; positivity : t / (2*Real.pi) ≠ 0)
  have hs := Real.sq_sqrt (by positivity : 0 ≤ t / (2*Real.pi))
  have hr : 0 < Real.sqrt (t / (2*Real.pi)) := by positivity
  unfold rearRadius
  convert h using 1 <;> dsimp at *
  field_simp at hs ⊢
  nlinarith

private lemma norms (c s k : ℝ) (h : s^2+c^2=1) :
    (c-k*s)^2+(s+k*c)^2=1+k^2 := by
  linear_combination (1+k^2)*h

private lemma geom (r c s k d : ℝ) (h : s^2+c^2=1) (hd : d^2=1+k^2) (hn : d ≠ 0) :
    (r*c+(c-k*s)/d)^2+(r*s+(s+k*c)/d)^2=1+r^2+2*r/d := by
  field_simp
  linear_combination (r^2*d^2+2*r*d+1+k^2)*h - hd

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_11847.main := by
  intro t ht
  have hp := Real.pi_pos
  have hpos : 0 < t := by linarith
  let r := rearRadius t
  let a := r/(2*t)
  have hr : 0 < r := by dsimp [r,rearRadius]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have har : a*(2*t)=r := by dsimp [a]; field_simp
  have h := radiusDer hpos
  have hx : deriv rearX t = a*(Real.cos t-2*t*Real.sin t) := by
    unfold rearX
    have hd := (h.mul (Real.hasDerivAt_cos t)).deriv
    change deriv (rearRadius * Real.cos) t = _
    rw [hd]
    grind
  have hy : deriv rearY t = a*(Real.sin t+2*t*Real.cos t) := by
    unfold rearY
    have hd := (h.mul (Real.hasDerivAt_sin t)).deriv
    change deriv (rearRadius * Real.sin) t = _
    rw [hd]
    grind
  let d := Real.sqrt (1+(2*t)^2)
  have hd : 0 < d := by dsimp [d]; positivity
  have hs : d^2=1+(2*t)^2 := Real.sq_sqrt (by positivity)
  have hn := Real.sin_sq_add_cos_sq t
  have speed : Real.sqrt ((a*(Real.cos t-2*t*Real.sin t))^2+(a*(Real.sin t+2*t*Real.cos t))^2)=a*d := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
    rw [mul_pow,mul_pow,mul_pow,hs,← mul_add, norms _ _ _ hn]
  have rs : r^2=t/(2*Real.pi) := Real.sq_sqrt (by positivity)
  have ht2 : Real.sqrt (2*t/Real.pi)=2*r := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
    rw [mul_pow,rs]; ring
  unfold frontRadius
  simp only [hx,hy,speed,rearX,rearY]
  rw [mul_div_mul_left _ _ ha.ne', mul_div_mul_left _ _ ha.ne']
  change Real.sqrt ((r*_+_)^2+(r*_+_)^2)=_
  rw [geom _ _ _ _ _ hn hs hd.ne',rs,ht2]
  dsimp [d]; ring_nf
