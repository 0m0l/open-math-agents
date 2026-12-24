import OMAReductions.R_mo_488066_R1

-- Reduction mo-488066.R1.H2.R1 of step mo-488066.R1.H2
-- Credit: @qixingyiguan

namespace OMA.R_mo_488066_R1_H2_R1

open OMA.S_mo_488066

private theorem dist_sq (z a : ℂ) :
    dist z a ^ 2 = (z.re - a.re) ^ 2 + (z.im - a.im) ^ 2 := by
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

private theorem dist_mem {K : Subfield ℝ} {a b : ℂ} (ha : a.re ∈ K ∧ a.im ∈ K) (hb : b.re ∈ K ∧ b.im ∈ K) :
    dist a b ^ 2 ∈ K := by
  rw [dist_sq]
  exact K.add_mem (K.pow_mem (K.sub_mem ha.1 hb.1) 2) (K.pow_mem (K.sub_mem ha.2 hb.2) 2)

private theorem drawn_locus {K : Subfield ℝ} {a b : ℂ} {S : Set ℂ}
    (ha : a.re ∈ K ∧ a.im ∈ K) (hb : b.re ∈ K ∧ b.im ∈ K) (hne : a ≠ b) (hs : IsDrawn a b S) :
    ∃ A B C D : ℝ, A ∈ K ∧ B ∈ K ∧ C ∈ K ∧ D ∈ K ∧
      (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) ∧
      S = {z : ℂ | A * (z.re ^ 2 + z.im ^ 2) + B * z.re + C * z.im + D = 0} := by
  rcases hs with rfl | rfl
  · have hx := K.sub_mem hb.1 ha.1
    have hy := K.sub_mem hb.2 ha.2
    have hdir : b.re - a.re ≠ 0 ∨ b.im - a.im ≠ 0 := by
      by_contra! h
      exact hne (Complex.ext (sub_eq_zero.mp h.1).symm (sub_eq_zero.mp h.2).symm)
    refine ⟨0, b.im - a.im, -(b.re - a.re),
      (b.re - a.re) * a.im - (b.im - a.im) * a.re,
      K.zero_mem, hy, K.neg_mem hx, K.sub_mem (K.mul_mem hx ha.2) (K.mul_mem hy ha.1), ?_, ?_⟩
    · exact Or.inr (hdir.symm.imp_right neg_ne_zero.mpr)
    ext z
    change (∃ t : ℝ, z = a + (t : ℂ) * (b - a)) ↔ _ = (0 : ℝ)
    constructor
    · rintro ⟨t, rfl⟩
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
      ring
    · intro h
      rcases hdir with hdx | hdy
      · refine ⟨(z.re - a.re) / (b.re - a.re), Complex.ext ?_ ?_⟩
        · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.sub_re, zero_mul, sub_zero]
          field_simp
          ring
        · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.sub_im, zero_mul, add_zero]
          field_simp
          linarith
      · refine ⟨(z.im - a.im) / (b.im - a.im), Complex.ext ?_ ?_⟩
        · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.sub_re, zero_mul, sub_zero]
          field_simp
          linarith
        · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.sub_im, zero_mul, add_zero]
          field_simp
          ring
  · have ht : (2 : ℝ) ∈ K := by simp
    refine ⟨1, -(2 * a.re), -(2 * a.im), a.re ^ 2 + a.im ^ 2 - dist b a ^ 2,
      K.one_mem, K.neg_mem (K.mul_mem ht ha.1), K.neg_mem (K.mul_mem ht ha.2),
      K.sub_mem (K.add_mem (K.pow_mem ha.1 2) (K.pow_mem ha.2 2)) (dist_mem hb ha),
      Or.inl one_ne_zero, ?_⟩
    ext z
    change dist z a = dist b a ↔ _ = (0 : ℝ)
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq z a]
    constructor <;> intro h <;> linarith

/-- Elimination for two distinct real loci over a field closed under square roots. -/
def H1 : Prop :=
  ∀ K : Subfield ℝ, (∀ x : ℝ, x ∈ K → Real.sqrt x ∈ K) →
    ∀ S T : Set ℂ,
      (∃ A B C D : ℝ, A ∈ K ∧ B ∈ K ∧ C ∈ K ∧ D ∈ K ∧
        (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) ∧
        S = {z : ℂ | A * (z.re ^ 2 + z.im ^ 2) + B * z.re + C * z.im + D = 0}) →
      (∃ A B C D : ℝ, A ∈ K ∧ B ∈ K ∧ C ∈ K ∧ D ∈ K ∧
        (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) ∧
        T = {z : ℂ | A * (z.re ^ 2 + z.im ^ 2) + B * z.re + C * z.im + D = 0}) →
      S ≠ T → ∀ z ∈ S, z ∈ T → z.re ∈ K ∧ z.im ∈ K

/-- Arithmetic obstruction for the quadratrix. The only transcendental operation
required here is solving one scalar equation in the parameter of the curve. -/
def H2 : Prop :=
  ∃ K : Subfield ℝ, (∀ x : ℝ, x ∈ K → Real.sqrt x ∈ K) ∧
    (∀ x : ℝ, x ∈ K → x ^ 3 ≠ 2) ∧
    ∀ A B C D : ℝ, A ∈ K → B ∈ K → C ∈ K → D ∈ K →
      (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) →
      ∀ t : ℝ, t ≠ 0 → |t| < Real.pi →
        A * ((t * Real.cot t) ^ 2 + t ^ 2) + B * (t * Real.cot t) + C * t + D = 0 →
        t * Real.cot t ∈ K ∧ t ∈ K

theorem main : H1 → H2 → OMA.R_mo_488066_R1.H2 := by
  rintro h1 ⟨K, hsqrt, hcube, hcurve⟩
  have closed : ∀ z : ℂ, Constructible z → z.re ∈ K ∧ z.im ∈ K := by
    intro z hz
    induction hz with
    | zero => simp
    | one => simp
    | inter _ _ _ _ hab hcd hS hT hne hzS hzT ia ib ic id' =>
      exact h1 K hsqrt _ _ (drawn_locus ia ib hab hS) (drawn_locus ic id' hcd hT)
        hne _ hzS hzT
    | quadratrix_inter _ _ hab hS hzS hzQ ia ib =>
      obtain ⟨A, B, C, D, hA, hB, hC, hD, hne, rfl⟩ := drawn_locus ia ib hab hS
      obtain ⟨t, ht, hpi, rfl⟩ := hzQ
      simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.add_im,
        Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im,
        neg_zero, add_zero, zero_add] at hzS ⊢
      exact hcurve A B C D hA hB hC hD hne t ht hpi hzS
  intro a b ha hb _ h
  have ht : (2 : ℝ) ∈ K := by simp
  have he : (dist a b ^ 2) ^ 2 / 2 = dist a b := by
    linear_combination (dist a b / 2) * h
  exact hcube _ (he ▸ K.div_mem (K.pow_mem (dist_mem (closed a ha) (closed b hb)) 2) ht :
    dist a b ∈ K) h

end OMA.R_mo_488066_R1_H2_R1
