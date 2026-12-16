import OMAStatements.S_mo_384365
import Mathlib.Tactic.Linarith

open OMA.S_mo_384365

namespace OMA.P_mo_384365

open Complex

lemma int_sqrt_zero (a b : ℤ) (h : (a : ℝ) * Real.sqrt 2 = b) : a = 0 := by
  by_contra ha
  exact (irrational_sqrt_two.intCast_mul ha).ne_int b h

lemma eq_zero_of_int_sqrt (x : ℝ) (a b : ℤ) (ha : x = a)
    (hb : x * Real.sqrt 2 = b) : x = 0 := by
  subst x
  simp [int_sqrt_zero a b hb]

lemma one_mem_first : (1 : ℂ) ∈ Λ₁ := ⟨1, 0, by simp⟩
lemma I_mem_first : I ∈ Λ₁ := ⟨0, 1, by simp⟩
lemma zero_mem_first : (0 : ℂ) ∈ Λ₁ := ⟨0, 0, by simp⟩
lemma one_mem_second : (1 : ℂ) ∈ Λ₂ := ⟨1, 0, by simp⟩
lemma sqrt_I_mem_second : (Real.sqrt 2 : ℂ) * I ∈ Λ₂ := ⟨0, 1, by simp⟩
lemma zero_mem_second : (0 : ℂ) ∈ Λ₂ := ⟨0, 0, by simp⟩

lemma lattice_hom_zero (α : ℂ) (h : ∀ z ∈ Λ₁, α * z ∈ Λ₂) : α = 0 := by
  obtain ⟨a, b, hab⟩ := h 1 one_mem_first
  obtain ⟨c, d, hcd⟩ := h I I_mem_first
  have ha := congrArg Complex.re hab
  have hb := congrArg Complex.im hab
  have hc := congrArg Complex.re hcd
  have hd := congrArg Complex.im hcd
  simp [Complex.mul_re, Complex.mul_im] at ha hb hc hd
  have hb0 : b = 0 := int_sqrt_zero b (-c) (by
    rw [Int.cast_neg]
    linarith only [hb, hc])
  have hd0 : d = 0 := int_sqrt_zero d a (hd.symm.trans ha)
  apply Complex.ext
  · simpa [hd0] using hd
  · simpa [hb0] using hb

lemma diagonal (H : Matrix (Fin 2) (Fin 2) ℂ) (hH : H ∈ NS) :
    H 0 1 = 0 ∧ H 1 0 = 0 := by
  have h01 (z w : ℂ) (hz : z ∈ Λ₁) (hw : w ∈ Λ₂) :
      ∃ a : ℤ, (H 0 1 * z * starRingEnd ℂ w).im = a := by
    simpa using hH z 0 hz zero_mem_first 0 w zero_mem_second hw
  have h10 (z w : ℂ) (hz : z ∈ Λ₂) (hw : w ∈ Λ₁) :
      ∃ a : ℤ, (H 1 0 * z * starRingEnd ℂ w).im = a := by
    simpa using hH 0 w zero_mem_first hw z 0 hz zero_mem_second
  constructor
  · obtain ⟨a, ha⟩ := h01 1 1 one_mem_first one_mem_second
    obtain ⟨b, hb⟩ := h01 I 1 I_mem_first one_mem_second
    obtain ⟨c, hc⟩ := h01 1 _ one_mem_first sqrt_I_mem_second
    obtain ⟨d, hd⟩ := h01 I _ I_mem_first sqrt_I_mem_second
    simp [Complex.mul_re, Complex.mul_im] at ha hb hc hd
    apply Complex.ext
    · exact eq_zero_of_int_sqrt _ b (-c) hb (by
        rw [Int.cast_neg]
        linarith only [hc])
    · exact eq_zero_of_int_sqrt _ a d ha (by linarith only [hd])
  · obtain ⟨a, ha⟩ := h10 1 1 one_mem_second one_mem_first
    obtain ⟨b, hb⟩ := h10 1 I one_mem_second I_mem_first
    obtain ⟨c, hc⟩ := h10 _ 1 sqrt_I_mem_second one_mem_first
    obtain ⟨d, hd⟩ := h10 _ I sqrt_I_mem_second I_mem_first
    simp [Complex.mul_re, Complex.mul_im] at ha hb hc hd
    apply Complex.ext
    · exact eq_zero_of_int_sqrt _ (-b) c (by
        rw [Int.cast_neg]
        linarith only [hb]) (by linarith only [hc])
    · exact eq_zero_of_int_sqrt _ a d ha (by linarith only [hd])

end OMA.P_mo_384365

theorem OMA.solution : type_of% @OMA.S_mo_384365.main := by
  open OMA.P_mo_384365 in
  refine ⟨lattice_hom_zero, diagonal, ?_⟩
  intro h
  have span_zero (H : Matrix (Fin 2) (Fin 2) ℂ) (hH : H ∈ Submodule.span ℂ NS) :
      H 0 1 = 0 := by
    induction hH using Submodule.span_induction with
    | mem H hH => exact (OMA.P_mo_384365.diagonal H hH).1
    | zero => rfl
    | add H K _ _ hH hK =>
        change H 0 1 + K 0 1 = 0
        simp [hH, hK]
    | smul c H _ hH =>
        change c * H 0 1 = 0
        simp [hH]
  have hz := span_zero dz1_wedge_dz2bar h
  exact one_ne_zero (by simpa [dz1_wedge_dz2bar] using hz : (1 : ℂ) = 0)
