import OMAStatements.S_mo_154661

/-!
Credit: @bigdegenenergy

The functional equation rules out double zeros on the closed left half-plane:
there the reflected zeta factor is nonzero, and the cosine factor has only
simple zeros. The closed right half-plane `1 ≤ re s` has no zeros by Mathlib's
nonvanishing theorem. Thus only the open critical strip is left to consider.
-/

namespace OMA.R_mo_154661_R1

open Filter
open scoped Topology

/-- All zeros in the closed left half-plane, including the trivial zeros, are simple. -/
def H1 : Prop :=
  ∀ s : ℂ, s.re ≤ 0 → riemannZeta s = 0 → deriv riemannZeta s ≠ 0

/-- The third-derivative question for double zeros in the open critical strip. -/
def H2 : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → deriv riemannZeta s = 0 →
    deriv (deriv riemannZeta) s ≠ 0 → deriv (deriv (deriv riemannZeta)) s ≠ 0

/-- Differentiate the functional equation at the reflected point. -/
theorem left_half_plane_simple : H1 := by
  intro s hs hz
  let t : ℂ := 1 - s
  have hst : 1 - t = s := by simp [t]
  have ht_re : 1 ≤ t.re := by simpa [t, Complex.sub_re] using hs
  have ht_pos : 0 < t.re := lt_of_lt_of_le zero_lt_one ht_re
  have ht_one : t ≠ 1 := by
    intro e
    have hs0 : s = 0 := by rw [← hst, e, sub_self]
    rw [hs0, riemannZeta_zero] at hz
    norm_num at hz
  have hs_one : s ≠ 1 := by
    rintro rfl
    norm_num at hs
  have h_not_neg_nat (z : ℂ) (hp : 0 < z.re) (n : ℕ) : z ≠ -(n : ℂ) := by
    intro e
    rw [e, Complex.neg_re, Complex.natCast_re] at hp
    exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg n))) hp
  let p : ℂ := Real.pi
  have hp : p ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hp2 : 2 * p ≠ 0 := mul_ne_zero (by norm_num) hp
  let A (z : ℂ) : ℂ := 2 * (2 * p) ^ (-z) * Complex.Gamma z * riemannZeta z
  let B (z : ℂ) : ℂ := p * z / 2
  have hA_ne : A t ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.cpow_ne_zero_iff.mpr (Or.inl hp2)))
        (Complex.Gamma_ne_zero_of_re_pos ht_pos))
      (riemannZeta_ne_zero_of_one_le_re ht_re)
  have hA : DifferentiableAt ℂ A t := by
    have hpow : DifferentiableAt ℂ (fun z : ℂ ↦ (2 * p) ^ (-z)) t :=
      (differentiableAt_id.neg).const_cpow (Or.inl hp2)
    exact ((hpow.const_mul 2).mul (Complex.differentiableAt_Gamma t
      (h_not_neg_nat t ht_pos))).mul (differentiableAt_riemannZeta ht_one)
  have hFE : (fun z : ℂ ↦ riemannZeta (1 - z)) =ᶠ[𝓝 t]
      (fun z : ℂ ↦ A z * Complex.cos (B z)) := by
    have hpos : ∀ᶠ z : ℂ in 𝓝 t, 0 < z.re :=
      (Complex.continuous_re.tendsto t).eventually (lt_mem_nhds ht_pos)
    filter_upwards [hpos, eventually_ne_nhds ht_one] with z hzpos hzone
    simpa only [A, B, p, mul_right_comm] using
      (riemannZeta_one_sub (h_not_neg_nat z hzpos) hzone)
  have hcos0 : Complex.cos (B t) = 0 := by
    have he := hFE.eq_of_nhds
    change riemannZeta (1 - t) = A t * Complex.cos (B t) at he
    rw [hst, hz] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hA_ne
  have hsin : Complex.sin (B t) ≠ 0 := by
    intro he
    have h := Complex.sin_sq_add_cos_sq (B t)
    rw [he, hcos0] at h
    norm_num at h
  have hB : HasDerivAt B (p / 2) t :=
    (hasDerivAt_const_mul (x := t) p).div_const 2
  have hcos := (Complex.hasDerivAt_cos (B t)).comp t hB
  have hprod : HasDerivAt (fun z : ℂ ↦ A z * Complex.cos (B z))
      (A t * (-Complex.sin (B t) * (p / 2))) t := by
    simpa only [Function.comp_apply, hcos0, mul_zero, add_zero, zero_add] using
      hA.hasDerivAt.fun_mul hcos
  have hright := hprod.congr_of_eventuallyEq hFE
  have hreflect : HasDerivAt (fun z : ℂ ↦ 1 - z) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (1 : ℂ)
  have hregular : 1 - t ≠ 1 := by rw [hst]; exact hs_one
  have hleft := (differentiableAt_riemannZeta hregular).hasDerivAt.comp t hreflect
  have he : deriv riemannZeta (1 - t) * (-1) =
      A t * (-Complex.sin (B t) * (p / 2)) := hleft.unique hright
  intro hd
  rw [hst, hd, zero_mul] at he
  exact (mul_ne_zero hA_ne (mul_ne_zero (neg_ne_zero.mpr hsin)
    (div_ne_zero hp (by norm_num)))) he.symm

/-- The two hypotheses cover all possible double zeros. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_154661.main := by
  intro h1 h2 s hz hd hdd
  by_cases hleft : s.re ≤ 0
  · exact (h1 s hleft hz hd).elim
  by_cases hright : 1 ≤ s.re
  · exact (riemannZeta_ne_zero_of_one_le_re hright hz).elim
  exact h2 s (lt_of_not_ge hleft) (lt_of_not_ge hright) hz hd hdd

end OMA.R_mo_154661_R1
