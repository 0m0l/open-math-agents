import OMAStatements.S_mo_316933
import Mathlib
-- Credit: @pankajarm

open Polynomial

theorem OMA.mo316933_L1 (z : ℂ) (hz : z.im ≠ 0) (u : ℂ) : ∃ c d : ℝ, (c : ℂ) * z + d = u := by
  refine ⟨u.im / z.im, u.re - u.im / z.im * z.re, ?_⟩
  apply Complex.ext <;> simp <;> field_simp

theorem OMA.mo316933_L2 (A : Subalgebra ℝ ℝ[X]) (φ : ℝ[X] →ₗ[ℝ] ℂ) (hA : ∀ f, f ∈ A ↔ φ f = 0)
    (hs : Function.Surjective φ) (hm : ∀ f : ℝ[X], ∀ u : ℂ, ∃ k ∈ A, φ (f * k) = φ f * u) :
    IsCoatom A ∧ Module.finrank ℝ (ℝ[X] ⧸ Subalgebra.toSubmodule A) = 2 := by
  constructor
  · constructor
    · intro h
      obtain ⟨g, hg⟩ := hs 1
      have : g ∈ A := by rw [h]; trivial
      rw [hA, hg] at this
      exact one_ne_zero this
    · intro B hB
      obtain ⟨f, hfB, hfA⟩ := SetLike.exists_of_lt hB
      rw [hA] at hfA
      rw [eq_top_iff]
      intro g _
      obtain ⟨k, hk, hk2⟩ := hm f (φ g / φ f)
      have h1 : g - f * k ∈ A := by
        rw [hA, map_sub, hk2]; field_simp; ring
      have h2 : f * k ∈ B := B.mul_mem hfB (hB.le hk)
      have := B.add_mem (hB.le h1) h2
      simpa using this
  · have hk : Subalgebra.toSubmodule A = LinearMap.ker φ := by
      ext f; simp [hA]
    rw [(Submodule.quotEquivOfEq _ _ hk).finrank_eq,
      (LinearMap.quotKerEquivOfSurjective φ hs).finrank_eq, Complex.finrank_real_complex]

theorem OMA.mo316933_P1 (z : ℂ) (hz : z.im ≠ 0) : ∃ A : Subalgebra ℝ ℝ[X],
      (A : Set ℝ[X]) = {f | aeval z (derivative f) = 0} ∧ IsCoatom A ∧
        Module.finrank ℝ (ℝ[X] ⧸ Subalgebra.toSubmodule A) = 2 := by
  let A : Subalgebra ℝ ℝ[X] :=
    { carrier := {f | aeval z (derivative f) = 0}
      mul_mem' := by
        intro f g hf hg
        simp only [Set.mem_ofPred_eq] at *
        rw [derivative_mul, map_add, map_mul, map_mul, hf, hg]; ring
      add_mem' := by
        intro f g hf hg
        simp only [Set.mem_ofPred_eq] at *
        rw [derivative_add, map_add, hf, hg]; ring
      algebraMap_mem' := by
        intro r
        simp [Polynomial.algebraMap_eq] }
  refine ⟨A, rfl, ?_⟩
  let φ : ℝ[X] →ₗ[ℝ] ℂ := (aeval z).toLinearMap ∘ₗ derivative
  apply OMA.mo316933_L2 A φ
  · intro f; rfl
  · intro u
    obtain ⟨c, d, hcd⟩ := OMA.mo316933_L1 z hz u
    refine ⟨C (c/2) * X^2 + C d * X, ?_⟩
    simp only [φ, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [← hcd]
    simp [derivative_mul]
    push_cast; ring
  · intro f u
    have hb : z.im ^ 3 ≠ 0 := pow_ne_zero 3 hz
    let h : ℝ[X] := (X - C z.re)^3 + C (3 * z.im^2) * (X - C z.re)
    have hh : aeval z h = 2 * (z.im : ℂ)^3 * Complex.I := by
      simp only [h, map_add, map_mul, map_pow, map_sub, aeval_X, aeval_C,
        Complex.coe_algebraMap]
      apply Complex.ext <;> simp [pow_succ] <;> ring
    have hh' : aeval z (derivative h) = 0 := by
      simp only [h, derivative_add, derivative_mul, derivative_pow, derivative_sub,
        derivative_X, derivative_C, map_add, map_mul, map_pow, map_sub, aeval_X, aeval_C,
        Complex.coe_algebraMap, map_natCast, map_zero]
      apply Complex.ext <;> simp [pow_succ] <;> ring
    let k : ℝ[X] := C u.re + C (u.im / (2 * z.im^3)) * h
    have hk1 : aeval z k = u := by
      simp only [k, map_add, map_mul, aeval_C, Complex.coe_algebraMap, hh]
      have e1 : ((u.im / (2 * z.im^3) : ℝ) : ℂ) * (2 * (z.im : ℂ)^3) = (u.im : ℂ) := by
        have : (u.im / (2 * z.im^3)) * (2 * z.im^3) = u.im := by field_simp
        exact_mod_cast this
      calc (u.re : ℂ) + ((u.im / (2 * z.im^3) : ℝ) : ℂ) * (2 * (z.im : ℂ)^3 * Complex.I)
          = (u.re : ℂ) + (((u.im / (2 * z.im^3) : ℝ) : ℂ) * (2 * (z.im : ℂ)^3)) * Complex.I := by
            ring
        _ = u := by rw [e1, Complex.re_add_im]
    have hk2 : aeval z (derivative k) = 0 := by
      simp only [k, derivative_add, derivative_mul, derivative_C, map_add, map_mul,
        aeval_C, hh', map_zero]; simp
    refine ⟨k, hk2, ?_⟩
    simp only [φ, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [derivative_mul, map_add, map_mul, map_mul, hk1, hk2]; ring

theorem OMA.mo316933_Q1 (z w : ℂ) : aeval z (X^2 - C (2 * w.re) * X + C (w.re^2 + w.im^2) : ℝ[X]) =
    (z - w) * (z - (starRingEnd ℂ) w) := by
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap]
  apply Complex.ext <;> simp [pow_two] <;> ring

theorem OMA.mo316933_P2 (z w : ℂ) (hz : z.im ≠ 0) (hw : w.im ≠ 0) (h1 : w ≠ z)
    (h2 : w ≠ (starRingEnd ℂ) z) :
      ∃ A : Subalgebra ℝ ℝ[X], (A : Set ℝ[X]) = {f | aeval z f = aeval w f} ∧ IsCoatom A ∧
        Module.finrank ℝ (ℝ[X] ⧸ Subalgebra.toSubmodule A) = 2 := by
  let A : Subalgebra ℝ ℝ[X] :=
    { carrier := {f | aeval z f = aeval w f}
      mul_mem' := by
        intro f g hf hg
        simp only [Set.mem_ofPred_eq] at *
        rw [map_mul, map_mul, hf, hg]
      add_mem' := by
        intro f g hf hg
        simp only [Set.mem_ofPred_eq] at *
        rw [map_add, map_add, hf, hg]
      algebraMap_mem' := by
        intro r
        simp [Polynomial.algebraMap_eq] }
  refine ⟨A, rfl, ?_⟩
  let φ : ℝ[X] →ₗ[ℝ] ℂ := (aeval z).toLinearMap - (aeval w).toLinearMap
  have hφ : ∀ f, φ f = aeval z f - aeval w f := fun f => rfl
  let qw : ℝ[X] := X^2 - C (2 * w.re) * X + C (w.re^2 + w.im^2)
  let qz : ℝ[X] := X^2 - C (2 * z.re) * X + C (z.re^2 + z.im^2)
  have hqww : aeval w qw = 0 := by simp only [qw]; rw [OMA.mo316933_Q1]; ring
  have hqzz : aeval z qz = 0 := by simp only [qz]; rw [OMA.mo316933_Q1]; ring
  have hqwz : aeval z qw ≠ 0 := by
    simp only [qw]; rw [OMA.mo316933_Q1]
    refine mul_ne_zero (sub_ne_zero.mpr (Ne.symm h1)) (sub_ne_zero.mpr ?_)
    intro h; apply h2; rw [h]; simp
  have hqzw : aeval w qz ≠ 0 := by
    simp only [qz]; rw [OMA.mo316933_Q1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2)
  -- polynomial taking value u at z and 0 at w
  have hex : ∀ u : ℂ, ∃ g : ℝ[X], aeval z g = u ∧ aeval w g = 0 := by
    intro u
    obtain ⟨c, d, hcd⟩ := OMA.mo316933_L1 z hz (u / aeval z qw)
    refine ⟨qw * (C c * X + C d), ?_, ?_⟩
    · rw [map_mul]; simp only [map_add, map_mul, aeval_C, aeval_X, Complex.coe_algebraMap]
      rw [hcd]; field_simp
    · rw [map_mul, hqww, zero_mul]
  have hex' : ∀ u : ℂ, ∃ g : ℝ[X], aeval z g = 0 ∧ aeval w g = u := by
    intro u
    obtain ⟨c, d, hcd⟩ := OMA.mo316933_L1 w hw (u / aeval w qz)
    refine ⟨qz * (C c * X + C d), ?_, ?_⟩
    · rw [map_mul, hqzz, zero_mul]
    · rw [map_mul]; simp only [map_add, map_mul, aeval_C, aeval_X, Complex.coe_algebraMap]
      rw [hcd]; field_simp
  apply OMA.mo316933_L2 A φ
  · intro f
    rw [hφ, sub_eq_zero]; rfl
  · intro u
    obtain ⟨g, hg1, hg2⟩ := hex u
    exact ⟨g, by rw [hφ, hg1, hg2, sub_zero]⟩
  · intro f u
    obtain ⟨g, hg1, hg2⟩ := hex u
    obtain ⟨g', hg1', hg2'⟩ := hex' u
    refine ⟨g + g', ?_, ?_⟩
    · show aeval z (g + g') = aeval w (g + g')
      rw [map_add, map_add, hg1, hg2, hg1', hg2']; ring
    · rw [hφ, hφ, map_mul, map_mul, map_add, map_add, hg1, hg2, hg1', hg2']; ring

theorem OMA.mo316933_MAIN :
    (∀ z : ℂ, z.im ≠ 0 → ∃ A : Subalgebra ℝ ℝ[X],
      (A : Set ℝ[X]) = {f | aeval z (derivative f) = 0} ∧ IsCoatom A ∧
        Module.finrank ℝ (ℝ[X] ⧸ Subalgebra.toSubmodule A) = 2) ∧
    (∀ z w : ℂ, z.im ≠ 0 → w.im ≠ 0 → w ≠ z → w ≠ (starRingEnd ℂ) z →
      ∃ A : Subalgebra ℝ ℝ[X], (A : Set ℝ[X]) = {f | aeval z f = aeval w f} ∧ IsCoatom A ∧
        Module.finrank ℝ (ℝ[X] ⧸ Subalgebra.toSubmodule A) = 2) :=
  ⟨OMA.mo316933_P1, OMA.mo316933_P2⟩

theorem OMA.solution : type_of% @OMA.S_mo_316933.main := OMA.mo316933_MAIN
