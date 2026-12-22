import OMAStatements.S_mo_258033

open OMA.S_mo_258033

namespace OMA.P_mo_258033

def L2 : P →ₗ[ℝ] (P → ℝ) where
  toFun v := fun q => -v.2 * q.1 + v.1 * q.2
  map_add' v w := by
    funext q
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    ring
  map_smul' c v := by
    funext q
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, Pi.smul_apply]
    ring

lemma ham_L2 (v : P) : Ham v (L2 v) := by
  refine ⟨?_, fun p => ⟨?_, ?_⟩⟩
  · show ContDiff ℝ ⊤ (fun q : P => -v.2 * q.1 + v.1 * q.2)
    fun_prop
  · show deriv (fun t => -v.2 * t + v.1 * p.2) p.1 = -v.2
    have h : HasDerivAt (fun t => -v.2 * t + v.1 * p.2) (-v.2) p.1 := by
      simpa using ((hasDerivAt_id p.1).const_mul (-v.2)).add_const (v.1 * p.2)
    exact h.deriv
  · show deriv (fun t => -v.2 * p.1 + v.1 * t) p.2 = v.1
    have h : HasDerivAt (fun t => -v.2 * p.1 + v.1 * t) (v.1) p.2 := by
      simpa using ((hasDerivAt_id p.2).const_mul (v.1)).const_add (-v.2 * p.1)
    exact h.deriv

end OMA.P_mo_258033

open OMA.P_mo_258033 in
theorem OMA.solution : type_of% @OMA.S_mo_258033.main := by
  refine ⟨⟨L2, ham_L2⟩, ?_, ⟨L2.comp (LinearMap.inr ℝ ℝ ℝ), fun b => ham_L2 (0, b), ?_⟩, ?_⟩
  · rintro ⟨L, hL, hb⟩
    have h := hb (1, 0) (0, 1) (0, 0)
    unfold bracket at h
    rw [((hL (1, 0)).2 (0, 0)).1, ((hL (1, 0)).2 (0, 0)).2,
      ((hL (0, 1)).2 (0, 0)).1, ((hL (0, 1)).2 (0, 0)).2] at h
    norm_num at h
  · intro b c p
    have hb := ham_L2 (0, b)
    have hc := ham_L2 (0, c)
    unfold bracket
    show dx (L2 (0, b)) p * dy (L2 (0, c)) p - dy (L2 (0, b)) p * dx (L2 (0, c)) p = 0
    rw [(hb.2 p).1, (hb.2 p).2, (hc.2 p).1, (hc.2 p).2]
    ring
  · rintro ⟨L, hL, hper⟩
    obtain ⟨hcd, hdx⟩ := hL 1
    set f := L 1 with hf
    have hd : Differentiable ℝ f := hcd.differentiable (by simp)
    have hd1 : Differentiable ℝ (fun t : ℝ => f (t, 0)) := by fun_prop
    have hconst := is_const_of_deriv_eq_zero (f := fun t : ℝ => f (t, 0) + t)
      (hd1.add differentiable_id) (by
        intro t
        have h1 : HasDerivAt (fun t : ℝ => f (t, 0)) (-1) t := by
          have e : deriv (fun s : ℝ => f (s, 0)) t = -1 := by
            have := (hdx (t, 0)).1
            simpa [dx] using this
          rw [← e]
          exact (hd1 t).hasDerivAt
        have h2 : HasDerivAt (fun t : ℝ => f (t, 0) + t) (-1 + 1) t := h1.add (hasDerivAt_id' t)
        rw [h2.deriv]
        norm_num) 1 0
    have hp := hper 1 1 0 (0, 0)
    simp at hp hconst
    linarith
