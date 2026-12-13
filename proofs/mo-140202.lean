import OMAStatements.S_mo_140202

open OMA.S_mo_140202
open scoped ComplexConjugate NNReal

namespace OMA.P_mo_140202

lemma dense_dom (E : ℕ → ℝ) : Dense (dom E : Set L2) := by
  classical
  intro y
  apply mem_closure_of_tendsto (lp.hasSum_single (by norm_num) y)
  apply Filter.Eventually.of_forall
  intro s
  apply Submodule.sum_mem
  intro i hi
  change Memℓp (fun j => (E j : ℂ) * (lp.single 2 i (y i) : L2) j) 2
  convert lp.memℓp (lp.single 2 i ((E i : ℂ) * y i) : L2) using 1
  ext j
  by_cases h : j = i
  · subst j; simp
  · simp [Pi.single_eq_of_ne h]

lemma symm_diag (E : ℕ → ℝ) (x y : dom E) :
    inner ℂ (H0 E x) (y : L2) = inner ℂ (x : L2) (H0 E y) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1
  funext i
  change inner ℂ ((E i : ℂ) * (x : L2) i) ((y : L2) i) =
    inner ℂ ((x : L2) i) ((E i : ℂ) * (y : L2) i)
  simp [RCLike.inner_apply, mul_comm, mul_left_comm] <;> ring

noncomputable def shift (E : ℕ → ℝ) (t : ℝ) : dom E →ₗ[ℂ] L2 :=
  H0 E + ((t : ℂ) * Complex.I) • (dom E).subtype

lemma shift_coord (E : ℕ → ℝ) (t : ℝ) (x : dom E) (i : ℕ) :
    shift E t x i = ((E i : ℂ) + (t : ℂ) * Complex.I) * (x : L2) i := by
  change (H0 E x + ((t : ℂ) * Complex.I) • (x : L2)) i = _
  simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  change (E i : ℂ) * (x : L2) i + _ = _
  ring

lemma bound_im (e t : ℝ) : |t| ≤ ‖(e : ℂ) + (t : ℂ) * Complex.I‖ := by
  simpa using Complex.abs_im_le_norm ((e : ℂ) + (t : ℂ) * Complex.I)

lemma bound_re (e t : ℝ) : ‖(e : ℂ)‖ ≤ ‖(e : ℂ) + (t : ℂ) * Complex.I‖ := by
  simpa [Complex.norm_real] using Complex.abs_re_le_norm ((e : ℂ) + (t : ℂ) * Complex.I)

lemma shift_bounds (E : ℕ → ℝ) (t : ℝ) (x : dom E) :
    ‖H0 E x‖ ≤ ‖shift E t x‖ ∧ |t| * ‖(x : L2)‖ ≤ ‖shift E t x‖ := by
  constructor
  · apply lp.norm_mono (by norm_num)
    intro i
    rw [shift_coord]
    change ‖(E i : ℂ) * (x : L2) i‖ ≤ _
    simp only [norm_mul]
    gcongr
    exact bound_re _ _
  · rw [← Real.norm_eq_abs, ← norm_smul t (x : L2)]
    apply lp.norm_mono (by norm_num)
    intro i
    rw [shift_coord]
    simp only [lp.coeFn_smul, Pi.smul_apply, norm_smul, norm_mul, Real.norm_eq_abs]
    gcongr
    exact bound_im _ _

lemma shift_bij (E : ℕ → ℝ) (t : ℝ) (ht : t ≠ 0) :
    Function.Bijective (shift E t) := by
  have ht' : 0 < |t| := abs_pos.mpr ht
  constructor
  · intro x y h
    have hh : shift E t (x-y) = 0 := by rw [map_sub, h, sub_self]
    have hnorm := (shift_bounds E t (x-y)).2
    rw [hh, norm_zero] at hnorm
    have hz : ‖((x-y : dom E) : L2)‖ = 0 := by
      nlinarith [norm_nonneg ((x-y : dom E) : L2)]
    exact sub_eq_zero.mp (Subtype.ext (norm_eq_zero.mp hz))
  · intro y
    let d (i : ℕ) := (E i : ℂ) + (t : ℂ) * Complex.I
    have hd (i : ℕ) : d i ≠ 0 := by
      exact norm_pos_iff.mp (ht'.trans_le (bound_im (E i) t))
    let f (i : ℕ) := y i / d i
    have heq (i : ℕ) : d i * f i = y i := by dsimp [f]; field_simp [hd i]
    have hi (i : ℕ) : |t| * ‖f i‖ ≤ ‖y i‖ := by
      rw [← heq i, norm_mul]
      exact mul_le_mul_of_nonneg_right (bound_im _ _) (norm_nonneg _)
    have hmem : Memℓp f 2 := by
      apply ((lp.memℓp y).norm.const_smul (|t|⁻¹ : ℝ)).mono
      intro i
      change ‖f i‖ ≤ |t|⁻¹ * ‖y i‖
      rw [← div_eq_inv_mul, le_div_iff₀ ht', mul_comm]
      exact hi i
    let x : L2 := ⟨f, hmem⟩
    have hx : x ∈ dom E := by
      change Memℓp (fun i => (E i : ℂ) * f i) 2
      apply (lp.memℓp y).mono'
      intro i
      rw [← heq i, norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (bound_re _ _) (norm_nonneg _)
    refine ⟨⟨x,hx⟩, lp.ext (funext fun i => ?_)⟩
    rw [shift_coord]
    exact heq i

lemma surj_shift (E : ℕ → ℝ) (V : dom E →ₗ[ℂ] L2) (a b t : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : t ≠ 0) (hq : a + b / |t| < 1)
    (hV : ∀ x : dom E, ‖V x‖ ≤ a * ‖H0 E x‖ + b * ‖(x : L2)‖) :
    ∀ y : L2, ∃ x : dom E, (H0 E + V) x + ((t : ℂ) * Complex.I) • (x : L2) = y := by
  let R := (LinearEquiv.ofBijective (shift E t) (shift_bij E t ht)).symm
  have hR (y : L2) : shift E t (R y) = y := (LinearEquiv.ofBijective (shift E t) (shift_bij E t ht)).apply_symm_apply y
  let q : ℝ≥0 := ⟨a + b / |t|, by positivity⟩
  have hVR (y : L2) : ‖V (R y)‖ ≤ (q : ℝ) * ‖y‖ := by
    obtain ⟨h₁,h₂⟩ := shift_bounds E t (R y)
    rw [hR] at h₁ h₂
    have h₃ : ‖(R y : L2)‖ ≤ ‖y‖ / |t| := by
      rw [le_div_iff₀ (abs_pos.mpr ht), mul_comm]
      exact h₂
    refine (hV _).trans ?_
    calc
      _ ≤ a * ‖y‖ + b * (‖y‖ / |t|) := by gcongr
      _ = _ := by change _ = (a + b / |t|) * ‖y‖; ring
  intro y
  let F : L2 → L2 := fun v => y - V (R v)
  have hF : ContractingWith q F := by
    refine ⟨hq, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    simp only [F, dist_eq_norm, ← map_sub]
    rw [show y - V (R u) - (y - V (R v)) = -(V (R (u-v))) by simp <;> abel, norm_neg]
    exact hVR (u-v)
  let v := hF.fixedPoint
  have hv : F v = v := hF.fixedPoint_isFixedPt
  refine ⟨R v, ?_⟩
  change H0 E (R v) + V (R v) + _ = _
  have hs : H0 E (R v) + ((t : ℂ) * Complex.I) • (R v : L2) = v := hR v
  change y - V (R v) = v at hv
  calc
    _ = (H0 E (R v) + ((t : ℂ) * Complex.I) • (R v : L2)) + V (R v) := by abel
    _ = y := by rw [hs]; exact (sub_eq_iff_eq_add.mp hv).symm

end OMA.P_mo_140202

open OMA.P_mo_140202

theorem OMA.solution : type_of% @OMA.S_mo_140202.main := by
  intro E V a b ha ha' hb hV hs
  let A : L2 →ₗ.[ℂ] L2 := ⟨dom E, H0 E + V⟩
  have hd : Dense (A.domain : Set L2) := dense_dom E
  have hS : A.IsFormalAdjoint A := by
    intro x y
    change inner ℂ (H0 E x + V x) (y : L2) = inner ℂ (x : L2) (H0 E y + V y)
    rw [inner_add_left, inner_add_right, symm_diag, hs]
  let t := (b+1)/(1-a)
  have ht : 0 < t := by dsimp [t]; positivity
  have htq : a + b / |t| < 1 := by
    rw [abs_of_pos ht]
    have h : b / t < 1-a := by
      rw [div_lt_iff₀ ht]
      calc
        b < b+1 := by linarith
        _ = (1-a)*t := by
          dsimp [t]
          rw [mul_comm, div_mul_cancel₀ _ (by linarith : 1-a ≠ 0)]
    linarith
  have hp := surj_shift E V a b t ha hb ht.ne' htq hV
  have hm := surj_shift E V a b (-t) ha hb (neg_ne_zero.mpr ht.ne') (by simpa using htq) hV
  change A.adjoint = A
  apply le_antisymm _ (hS.le_adjoint hd)
  have haux (y : A.adjoint.domain) : ∃ x : A.domain, (x : L2) = (y : L2) := by
    obtain ⟨x,hx⟩ := hp (A.adjoint y + ((t : ℂ) * Complex.I) • (y : L2))
    refine ⟨x, ?_⟩
    have hinner (d : A.domain) :
        inner ℂ ((y : L2) - (x : L2)) (A d + (((-t : ℝ) : ℂ) * Complex.I) • (d : L2)) = 0 := by
      rw [inner_sub_left, inner_add_right, inner_add_right, ← A.adjoint_isFormalAdjoint hd y d,
        ← hS x d, inner_smul_right, inner_smul_right]
      have hh := congrArg (fun z : L2 => inner ℂ z (d : L2)) hx
      simp only [inner_add_left, inner_smul_left, map_mul, Complex.conj_ofReal,
        Complex.conj_I, Complex.ofReal_neg] at hh ⊢
      change inner ℂ (A x) (d : L2) + _ = _ at hh
      linear_combination -hh
    obtain ⟨d, hh⟩ := hm ((y : L2) - (x : L2))
    have hh' := hinner d
    rw [show A d + (((-t : ℝ) : ℂ) * Complex.I) • (d : L2) = _ from hh] at hh'
    exact (sub_eq_zero.mp (inner_self_eq_zero.mp hh')).symm
  refine ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨x,hx⟩ := haux ⟨y,hy⟩
    change (x : L2) = y at hx
    exact hx ▸ x.2
  · intro x y hxy
    exact LinearPMap.adjoint_apply_eq hd _ (fun d => by
      rw [hS y d, hxy])
