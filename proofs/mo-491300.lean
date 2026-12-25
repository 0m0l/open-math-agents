import OMAStatements.S_mo_491300
import Mathlib

open OMA.S_mo_491300

theorem OMA.solution : type_of% @OMA.S_mo_491300.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Skew-symmetry, alternating, nondegeneracy, det = -1
    intro u v
    refine ⟨by unfold polSymp; ring, by unfold polSymp; ring, ?_, ?_⟩
    · intro h
      have h1 := h (0, 1)
      have h2 := h (1, 0)
      unfold polSymp at h1 h2
      simp only [mul_one, mul_zero, sub_zero, zero_sub, mul_neg] at h1 h2
      have hu1 : u.1 = 0 := (mul_eq_zero.mp h1).resolve_left Complex.I_ne_zero
      have hu2 : u.2 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp h2)).resolve_left Complex.I_ne_zero
      exact Prod.ext hu1 hu2
    · rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_sub,
        mul_neg, neg_neg, Complex.I_mul_I]
  · -- (2) Diagonal pullback equals -2 Im(a * conj b)
    intro a b; unfold polSymp
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;> ring
  · -- (3) Anti-holomorphic involution σ(z, w) = (conj w, conj z)
    intro p u v
    refine ⟨by unfold diagConj; ext <;> simp, ?_, ?_⟩
    · unfold diagConj
      exact ⟨fun h => (congr_arg Prod.snd h).symm, fun h => Prod.ext (by rw [h, star_star]) h.symm⟩
    · unfold polSymp diagConj
      simp only [star_mul, star_sub, Complex.star_def, Complex.conj_I]; ring
  · -- (4) Fubini-Study mixed derivative ∂_z ∂_w log(1 + z w) = (1 + z w)^{-2}
    intro z w hslit
    have hinner : ∀ s : ℂ, 1 + s * w ∈ Complex.slitPlane →
        deriv (fun t : ℂ => Complex.log (1 + s * t)) w = s / (1 + s * w) := fun s hs => by
      have hin : HasDerivAt (fun t : ℂ => 1 + s * t) s w := by
        simpa using ((hasDerivAt_id' w).const_mul s).const_add 1
      have h := hin.clog hs
      exact h.deriv
    have hopen : IsOpen {s : ℂ | 1 + s * w ∈ Complex.slitPlane} :=
      Complex.isOpen_slitPlane.preimage (continuous_const.add (continuous_id.mul continuous_const))
    have hev : (fun s : ℂ => deriv (fun t : ℂ => Complex.log (1 + s * t)) w) =ᶠ[nhds z]
        fun s : ℂ => s / (1 + s * w) := by
      filter_upwards [hopen.mem_nhds hslit] with s hs
      exact hinner s hs
    rw [hev.deriv_eq]
    have hden : HasDerivAt (fun s : ℂ => 1 + s * w) w z := by
      simpa using ((hasDerivAt_id' z).mul_const w).const_add 1
    have hne : 1 + z * w ≠ 0 := Complex.slitPlane_ne_zero hslit
    have hq := (hasDerivAt_id' z).fun_div hden hne
    rw [hq.deriv]; unfold fsPol
    have hval : (1 * (1 + z * w) - z * w) / (1 + z * w) ^ 2 = ((1 + z * w) ^ 2)⁻¹ := by
      field_simp [hne]; ring
    exact hval
  · -- (5) Diagonal inclusion and properness of {1 + z w ∈ slitPlane}
    refine ⟨fun z => ?_, ⟨(1, -1), by norm_num⟩⟩
    have hz : 1 + z * star z = ((1 + Complex.normSq z : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj]; push_cast; rfl
    refine ⟨?_, ?_⟩
    · rw [hz]; exact Complex.ofReal_mem_slitPlane.mpr (by linarith [Complex.normSq_nonneg z])
    · unfold fsPol; rw [hz]; push_cast; rfl
