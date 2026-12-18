import OMAStatements.S_mo_349306
import Mathlib
open OMA.S_mo_349306 MeasureTheory

private theorem dc (a m u : ℝ) (hu : 0 < u) : HasDerivAt (curve a m) (rate a m u) u :=
  (Real.hasDerivAt_rpow_const (p := m⁻¹) (Or.inl hu.ne')).const_mul a

private theorem jac (a b c m n p u v : ℝ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < 1-u-v) :
    (∑ l : Fin 3, (crossProduct (deriv (fun s => chart a b c m n p s v) u)
      (deriv (chart a b c m n p u) v) l)^2) =
    (rate b n v * rate c p (1-u-v))^2 + (rate a m u * rate c p (1-u-v))^2 + (rate a m u * rate b n v)^2 := by
  have gu := (((hasDerivAt_id' u).const_sub 1).sub_const v)
  have gv := (hasDerivAt_id' v).const_sub (1-u)
  have du : HasDerivAt (fun s => chart a b c m n p s v)
      ![rate a m u, 0, -(rate c p (1-u-v))] u := by
    apply hasDerivAt_pi.mpr
    intro l
    fin_cases l
    · exact dc _ _ _ hu
    · exact hasDerivAt_const _ _
    · simpa [chart, Function.comp_def] using (dc c p _ hw).comp u gu
  have dv : HasDerivAt (chart a b c m n p u)
      ![0, rate b n v, -(rate c p (1-u-v))] v := by
    apply hasDerivAt_pi.mpr
    intro l
    fin_cases l
    · exact hasDerivAt_const _ _
    · exact dc _ _ _ hv
    · simpa [chart, Function.comp_def] using (dc c p _ hw).comp v gv
  rw [du.deriv, dv.deriv, cross_apply, Fin.sum_univ_three]
  simp <;> ring

private theorem recover (a m u : ℝ) (ha : 0 < a) (hm : 0 < m) (hu : 0 ≤ u) :
    (curve a m u / a)^m = u := by
  simp [curve, ha.ne', Real.rpow_inv_rpow hu hm.ne']

private theorem signedSq (i j : Bool) (a b m n u v : ℝ) :
    (rate (sgn i * a) m u * rate (sgn j * b) n v)^2 = (rate a m u * rate b n v)^2 := by
  cases i <;> cases j <;> simp [rate, sgn]

private theorem even_convert (x a : ℝ) (m : ℕ) (ha : 0 < a) (hm : Even m) :
    (x/a)^m = (|x|/a)^(m : ℝ) := by
  calc
    (x/a)^m = |x/a|^m := (Even.pow_abs hm (x/a)).symm
    _ = (|x|/a)^m := by rw [abs_div, abs_of_pos ha]
    _ = (|x|/a)^(m : ℝ) := (Real.rpow_natCast _ _).symm

theorem OMA.solution : type_of% @OMA.S_mo_349306.main := by
  intro a b c m n p ha hb hc hm2 hn2 hp2 hem hen hep hmn hnp hmp hab hbc hac
  constructor
  · intro x y z
    rw [even_convert x a m ha hem, even_convert y b n hb hen, even_convert z c p hc hep]
    have hx := Real.rpow_nonneg (div_nonneg (abs_nonneg x) ha.le) (m : ℝ)
    have hy := Real.rpow_nonneg (div_nonneg (abs_nonneg y) hb.le) (n : ℝ)
    have hz := Real.rpow_nonneg (div_nonneg (abs_nonneg z) hc.le) (p : ℝ)
    constructor
    · intro h
      refine ⟨_, _, hx, hy, by linarith, ?_, ?_, ?_⟩
      · rw [curve, Real.rpow_rpow_inv (by positivity) (by positivity)]; field_simp
      · rw [curve, Real.rpow_rpow_inv (by positivity) (by positivity)]; field_simp
      · rw [show 1 - (|x|/a)^(m:ℝ) - (|y|/b)^(n:ℝ) = (|z|/c)^(p:ℝ) by linarith,
          curve, Real.rpow_rpow_inv (by positivity) (by positivity)]; field_simp
    · rintro ⟨u,v,hu,hv,ht,hx',hy',hz'⟩
      rw [hx', hy', hz', recover _ _ _ ha (by positivity) hu,
        recover _ _ _ hb (by positivity) hv, recover _ _ _ hc (by positivity) (by linarith)]
      ring
  · let I := ∫⁻ q in triangle, ENNReal.ofReal (Real.sqrt
        ((rate b n q.2 * rate c p (1-q.1-q.2))^2 +
         (rate a m q.1 * rate c p (1-q.1-q.2))^2 + (rate a m q.1 * rate b n q.2)^2))
    have H (i j k : Bool) : patchArea (chart (sgn i * a) (sgn j * b) (sgn k * c) m n p) = I := by
      unfold patchArea I
      apply setLIntegral_congr_fun (by unfold triangle; measurability)
      intro q hq
      obtain ⟨hu,hv,ht⟩ := hq
      have hw : 0 < 1-q.1-q.2 := by linarith
      change ENNReal.ofReal (Real.sqrt (∑ l : Fin 3,
        (crossProduct (deriv (fun u => chart (sgn i * a) (sgn j * b) (sgn k * c) m n p u q.2) q.1)
          (deriv (chart (sgn i * a) (sgn j * b) (sgn k * c) m n p q.1) q.2) l)^2)) = _
      rw [jac _ _ _ _ _ _ _ _ hu hv hw]
      rw [signedSq, signedSq, signedSq]
    change surfaceArea a b c m n p = 8 * I
    simp only [surfaceArea, Fintype.sum_bool, H]
    ring
