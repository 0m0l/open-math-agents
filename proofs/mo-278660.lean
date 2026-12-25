import OMAStatements.S_mo_278660

open OMA.S_mo_278660

theorem OMA.solution : type_of% @OMA.S_mo_278660.main := by
  have hdet (u v : Fin 2 → ℂ) :
      Complex.normSq (herm2 u v) + Complex.normSq (holVol2 u v) =
        (Complex.normSq (u 0) + Complex.normSq (u 1)) *
        (Complex.normSq (v 0) + Complex.normSq (v 1)) := by
    simp [herm2, holVol2, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
    ring
  have hd (e f : Fin 3 → ℝ) (t : ℝ) (i : Fin 3) :
      deriv (fun s => greatCirc e f s i) t =
        -Real.sin t * e i + Real.cos t * f i :=
    (((Real.hasDerivAt_cos t).mul_const (e i)).add
      ((Real.hasDerivAt_sin t).mul_const (f i))).deriv
  refine ⟨?_, hdet, ?_, ?_⟩
  · intro e f he hf hef
    have hlen (a b : ℝ) :
        dot3 (fun i => a * e i + b * f i) (fun i => a * e i + b * f i) =
          a ^ 2 + b ^ 2 := by
      calc
        _ = a ^ 2 * dot3 e e + b ^ 2 * dot3 f f + 2 * a * b * dot3 e f := by
          unfold dot3
          ring
        _ = _ := by rw [he, hf, hef]; ring
    have hs (t : ℝ) :
        dot3 (fun i => deriv (fun s => greatCirc e f s i) t)
          (fun i => deriv (fun s => greatCirc e f s i) t) = 1 := by
      simp only [hd]
      rw [hlen]
      nlinarith [Real.sin_sq_add_cos_sq t]
    refine ⟨?_, hs, ?_, ?_, ?_, ?_⟩
    · intro t
      unfold greatCirc
      rw [hlen]
      nlinarith [Real.sin_sq_add_cos_sq t]
    · simp [hs]
    · intro t i
      rw [show (fun s => deriv (fun r => greatCirc e f r i) s) =
        (fun s => -Real.sin s * e i + Real.cos s * f i) from funext fun s => hd e f s i]
      calc
        _ = -Real.cos t * e i + -Real.sin t * f i :=
          ((((Real.hasDerivAt_sin t).neg).mul_const (e i)).add
            ((Real.hasDerivAt_cos t).mul_const (f i))).deriv
        _ = _ := by unfold greatCirc; ring
    · calc
        _ = dot3 e e * dot3 f f - dot3 e f ^ 2 := by
          simp [dot3, cross3] <;> ring
        _ = _ := by rw [he, hf, hef] <;> norm_num
    · intro t
      simp [dot3, cross3, greatCirc] <;> ring
  · intro u v hu hv
    have h := hdet u v
    rw [hu, hv, one_mul] at h
    simp only [Complex.normSq_apply] at h
    have ha := sq_nonneg (herm2 u v).re
    have hb := sq_nonneg (herm2 u v).im
    have hc := sq_nonneg (holVol2 u v).im
    have hd' := sq_nonneg (holVol2 u v).re
    constructor
    · nlinarith [sq_nonneg ((holVol2 u v).re - 1)]
    · constructor
      · intro hr
        rw [hr] at h
        refine ⟨?_, ?_, ?_, hr⟩ <;> nlinarith
      · exact fun h => h.2.2.2
  · simp [holVol2, herm2]
