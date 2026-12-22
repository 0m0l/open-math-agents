import OMAStatements.S_mo_243233
import Mathlib

namespace P14mo243233
open OMA.S_mo_243233 Filter Topology

theorem isLeast_img (p : ℝ) : IsLeast ((fun b => b * p) '' Set.Icc (-1) 1) (-|p|) := by
  constructor
  · rcases le_total 0 p with hp | hp
    · exact ⟨-1, ⟨le_refl _, by norm_num⟩, by rw [abs_of_nonneg hp]; ring⟩
    · exact ⟨1, ⟨by norm_num, le_refl _⟩, by rw [abs_of_nonpos hp]; ring⟩
  · rintro _ ⟨b, ⟨hb1, hb2⟩, rfl⟩
    have hb : |b| ≤ 1 := abs_le.mpr ⟨hb1, hb2⟩
    have h1 : |b * p| ≤ |p| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hb
    have := neg_abs_le (b * p)
    linarith

theorem Fval (r p : ℝ) : F r p = |p| + r - 1 := by
  unfold F
  rw [(isLeast_img p).csInf_eq]
  ring

noncomputable def up (y : ℝ) : ℝ := 1 - Real.exp (-1 + y)
noncomputable def um (y : ℝ) : ℝ := 1 - Real.exp (-1 - y)

theorem hup (x : ℝ) : HasDerivAt up (-Real.exp (-1 + x)) x := by
  have h := ((hasDerivAt_id x).const_add (-1)).exp.const_sub 1
  unfold up
  simpa using h

theorem hum (x : ℝ) : HasDerivAt um (Real.exp (-1 - x)) x := by
  have h := ((hasDerivAt_id x).neg.const_add (-1)).exp.const_sub 1
  unfold um
  simpa [sub_eq_add_neg] using h

theorem u_eq_up {y : ℝ} (hy : 0 ≤ y) : u y = up y := by
  simp [u, up, abs_of_nonneg hy]

theorem u_eq_um {y : ℝ} (hy : y ≤ 0) : u y = um y := by
  simp [u, um, abs_of_nonpos hy, sub_eq_add_neg]

theorem Fzero (x : ℝ) (hx : x ≠ 0) (φ : ℝ → ℝ) (hφ : DifferentiableAt ℝ φ x)
    (h : IsLocalExtr (fun y => u y - φ y) x) : F (u x) (deriv φ x) = 0 := by
  rw [Fval]
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hu : HasDerivAt u (Real.exp (-1 - x)) x := by
      apply (hum x).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hneg] with y hy
      exact u_eq_um (le_of_lt hy)
    have h0 := h.hasDerivAt_eq_zero (hu.sub hφ.hasDerivAt)
    have hd : deriv φ x = Real.exp (-1 - x) := by linarith
    rw [hd, abs_of_pos (Real.exp_pos _), u_eq_um hneg.le, um]
    ring
  · have hu : HasDerivAt u (-Real.exp (-1 + x)) x := by
      apply (hup x).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hpos] with y hy
      exact u_eq_up (le_of_lt hy)
    have h0 := h.hasDerivAt_eq_zero (hu.sub hφ.hasDerivAt)
    have hd : deriv φ x = -Real.exp (-1 + x) := by linarith
    rw [hd, abs_neg, abs_of_pos (Real.exp_pos _), u_eq_up hpos.le, up]
    ring

theorem right_within (φ : ℝ → ℝ) (hφ : DifferentiableAt ℝ φ 0) :
    HasDerivWithinAt (fun y => u y - φ y) (-Real.exp (-1 + 0) - deriv φ 0) (Set.Ici 0) 0 := by
  have h := ((hup 0).sub hφ.hasDerivAt).hasDerivWithinAt (s := Set.Ici 0)
  apply h.congr
  · intro y hy
    simp [u_eq_up (show (0:ℝ) ≤ y from hy)]
  · simp [u_eq_up (le_refl (0:ℝ))]

theorem left_within (φ : ℝ → ℝ) (hφ : DifferentiableAt ℝ φ 0) :
    HasDerivWithinAt (fun y => u y - φ y) (Real.exp (-1 - 0) - deriv φ 0) (Set.Iic 0) 0 := by
  have h := ((hum 0).sub hφ.hasDerivAt).hasDerivWithinAt (s := Set.Iic 0)
  apply h.congr
  · intro y hy
    simp [u_eq_um (show y ≤ (0:ℝ) from hy)]
  · simp [u_eq_um (le_refl (0:ℝ))]

theorem one_mem : (1 : ℝ) ∈ posTangentConeAt (Set.Ici (0:ℝ)) 0 := by
  apply mem_posTangentConeAt_of_segment_subset
  intro z hz
  rw [segment_eq_Icc (by norm_num)] at hz
  exact hz.1

theorem negone_mem : (-1 : ℝ) ∈ posTangentConeAt (Set.Iic (0:ℝ)) 0 := by
  apply mem_posTangentConeAt_of_segment_subset
  intro z hz
  rw [segment_symm, segment_eq_Icc (by norm_num)] at hz
  simp only [zero_add] at hz
  exact hz.2

theorem max_zero (φ : ℝ → ℝ) (hφ : DifferentiableAt ℝ φ 0)
    (h : IsLocalMax (fun y => u y - φ y) 0) :
    -Real.exp (-1) ≤ deriv φ 0 ∧ deriv φ 0 ≤ Real.exp (-1) := by
  have h1 := (h.on (Set.Ici 0)).hasFDerivWithinAt_nonpos (right_within φ hφ) one_mem
  have h2 := (h.on (Set.Iic 0)).hasFDerivWithinAt_nonpos (left_within φ hφ) negone_mem
  simp at h1 h2
  constructor <;> linarith

theorem min_zero (φ : ℝ → ℝ) (hφ : DifferentiableAt ℝ φ 0)
    (h : IsLocalMin (fun y => u y - φ y) 0) : False := by
  have h1 := (h.on (Set.Ici 0)).hasFDerivWithinAt_nonneg (right_within φ hφ) one_mem
  have h2 := (h.on (Set.Iic 0)).hasFDerivWithinAt_nonneg (left_within φ hφ) negone_mem
  simp at h1 h2
  have := Real.exp_pos (-1)
  linarith

end P14mo243233

open P14mo243233 OMA.S_mo_243233 in
theorem OMA.solution : type_of% @OMA.S_mo_243233.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold u
    fun_prop
  · simp [u]
  · simp [u]
  · intro x _ φ hφ h
    by_cases hx : x = 0
    · subst hx
      obtain ⟨h1, h2⟩ := max_zero φ hφ h
      rw [Fval]
      have : |deriv φ 0| ≤ Real.exp (-1) := abs_le.mpr ⟨h1, h2⟩
      simp only [u, abs_zero, add_zero]
      linarith
    · rw [Fzero x hx φ hφ (Or.inr h)]
  · intro x _ φ hφ h
    by_cases hx : x = 0
    · subst hx
      exact (min_zero φ hφ h).elim
    · rw [Fzero x hx φ hφ (Or.inl h)]
