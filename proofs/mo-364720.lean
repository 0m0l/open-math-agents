import OMAStatements.S_mo_364720

open WithLp OMA.S_mo_364720
open scoped InnerProductSpace

namespace HalfCovariance

private lemma half_ne : half ≠ 0 := by norm_num [half]

private lemma one_sub_half : (1 : ℂ) - half = half := by
  rw [half, ← Complex.ofReal_one, ← Complex.ofReal_sub]
  congr 1
  norm_num

private noncomputable def opposite (v : Modes) : Modes :=
  ⟨fun n => star (v n), memℓp_norm_iff.mp (by simpa only [norm_star] using (lp.memℓp v).norm)⟩

private lemma opposite_apply (v : Modes) (n : ℕ) : opposite v n = star (v n) := rfl

private lemma opposite_involutive (v : Modes) : opposite (opposite v) = v := by
  ext n
  simp [opposite_apply]

private lemma opposite_zero : opposite (0 : Modes) = 0 := by
  ext n
  simp [opposite_apply]

private lemma opposite_norm (v : Modes) : ‖opposite v‖ = ‖v‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num) (opposite v), lp.norm_eq_tsum_rpow (by norm_num) v]
  simp only [opposite_apply, norm_star]

private noncomputable def reflection (x : Space) : Space :=
  toLp 2 (star x.fst, toLp 2 (opposite x.snd.snd, opposite x.snd.fst))

private noncomputable def cov : Space →ₗ[ℂ] Space where
  toFun x := toLp 2 (half • x.fst, toLp 2 (x.snd.fst, 0))
  map_add' x y := by
    apply (WithLp.ext_iff (p := 2)).mpr
    apply Prod.ext
    · change half • (x.fst + y.fst) = half • x.fst + half • y.fst
      exact smul_add _ _ _
    · apply (WithLp.ext_iff (p := 2)).mpr
      change (x.snd.fst + y.snd.fst, (0 : Modes)) = (x.snd.fst + y.snd.fst, 0 + 0)
      simp
  map_smul' a x := by
    apply (WithLp.ext_iff (p := 2)).mpr
    apply Prod.ext
    · change half * (a * x.fst) = a * (half * x.fst)
      ring
    · apply (WithLp.ext_iff (p := 2)).mpr
      change (a • x.snd.fst, (0 : Modes)) = (a • x.snd.fst, a • 0)
      simp

private lemma cov_apply (x : Space) :
    cov x = toLp 2 (half • x.fst, toLp 2 (x.snd.fst, 0)) := rfl

private lemma reflection_twice (x : Space) : reflection (reflection x) = x := by
  apply (WithLp.ext_iff (p := 2)).mpr
  apply Prod.ext
  · change star (star x.fst) = x.fst
    simp
  · apply (WithLp.ext_iff (p := 2)).mpr
    change (opposite (opposite x.snd.fst), opposite (opposite x.snd.snd)) =
      (x.snd.fst, x.snd.snd)
    simp [opposite_involutive]

private lemma reflection_norm (x : Space) : ‖reflection x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [reflection, WithLp.prod_norm_sq_eq_of_L2, opposite_norm, add_comm]

private lemma opposite_affine (a b : ℂ) (x y : Modes) :
    opposite (a • x + b • y) = star a • opposite x + star b • opposite y := by
  ext n
  change star (a * x n + b * y n) = star a * star (x n) + star b * star (y n)
  simp [star_add, star_mul, mul_comm]

private lemma reflection_affine (a b : ℂ) (x y : Space) :
    reflection (a • x + b • y) = star a • reflection x + star b • reflection y := by
  apply (WithLp.ext_iff (p := 2)).mpr
  apply Prod.ext
  · change star (a * x.fst + b * y.fst) =
      star a * star x.fst + star b * star y.fst
    simp [star_add, star_mul, mul_comm]
  · apply (WithLp.ext_iff (p := 2)).mpr
    apply Prod.ext
    · exact opposite_affine a b x.snd.snd y.snd.snd
    · exact opposite_affine a b x.snd.fst y.snd.fst

private lemma self_dual (x : Space) : reflection (cov (reflection x)) = x - cov x := by
  apply (WithLp.ext_iff (p := 2)).mpr
  apply Prod.ext
  · change star (half * star x.fst) = x.fst - half * x.fst
    rw [star_mul, star_star, show star half = half by simp [half]]
    unfold half
    push_cast
    ring
  · apply (WithLp.ext_iff (p := 2)).mpr
    change (opposite (0 : Modes), opposite (opposite x.snd.snd)) =
      (x.snd.fst - x.snd.fst, x.snd.snd - 0)
    simp [opposite_zero, opposite_involutive]

private lemma self_adjoint (x y : Space) : ⟪cov x, y⟫_ℂ = ⟪x, cov y⟫_ℂ := by
  simp [cov_apply, half, Complex.conj_ofNat]
  ring

private lemma half_spectrum (x : Space) : cov x = half • x ↔ ∃ z : ℂ, x = line z := by
  constructor
  · intro h
    have hx := congrArg (fun v : Space => v.snd.fst) h
    have hy := congrArg (fun v : Space => v.snd.snd) h
    change x.snd.fst = half • x.snd.fst at hx
    change 0 = half • x.snd.snd at hy
    have hx' : half • x.snd.fst = 0 := by
      rw [← one_sub_half, sub_smul, one_smul, sub_eq_zero]
      exact hx
    have hx₀ := (smul_eq_zero.mp hx').resolve_left half_ne
    have hy₀ := (smul_eq_zero.mp hy.symm).resolve_left half_ne
    refine ⟨x.fst, ?_⟩
    apply (WithLp.ext_iff (p := 2)).mpr
    apply Prod.ext
    · rfl
    · apply (WithLp.ext_iff (p := 2)).mpr
      exact Prod.ext hx₀ hy₀
  · rintro ⟨z, rfl⟩
    apply (WithLp.ext_iff (p := 2)).mpr
    apply Prod.ext
    · rfl
    · apply (WithLp.ext_iff (p := 2)).mpr
      change ((0 : Modes), (0 : Modes)) = (half • 0, half • 0)
      simp

private lemma cov_bounds (x : Space) :
    0 ≤ (⟪x, cov x⟫_ℂ).re ∧ (⟪x, cov x⟫_ℂ).re ≤ ‖x‖ ^ 2 ∧ ‖cov x‖ ≤ ‖x‖ := by
  have hinner : (⟪x, cov x⟫_ℂ).re = (1 / 2 : ℝ) * ‖x.fst‖ ^ 2 + ‖x.snd.fst‖ ^ 2 := by
    simp [cov_apply, half, inner_self_eq_norm_sq_to_K,
      Complex.mul_re, ← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hn : ‖x‖ ^ 2 = ‖x.fst‖ ^ 2 + (‖x.snd.fst‖ ^ 2 + ‖x.snd.snd‖ ^ 2) := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  have hc : ‖cov x‖ ^ 2 = ((1 / 2 : ℝ) * ‖x.fst‖) ^ 2 + ‖x.snd.fst‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖half • x.fst‖ ^ 2 + ‖toLp 2 (x.snd.fst, (0 : Modes))‖ ^ 2 = _
    rw [WithLp.prod_norm_sq_eq_of_L2]
    norm_num [half, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨by rw [hinner]; positivity, ?_, ?_⟩
  · rw [hinner, hn]
    nlinarith [sq_nonneg ‖x.fst‖, sq_nonneg ‖x.snd.snd‖]
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hc, hn]
    nlinarith [sq_nonneg ‖x.fst‖, sq_nonneg ‖x.snd.snd‖]

private lemma no_pairing :
    ¬ ∃ (B : Modes →ₗ[ℂ] Modes) (W : (Modes × Modes) ≃ₗ[ℂ] Space),
      ∀ x : Modes × Modes, cov (W x) = W (B x.1, x.2 - B x.2) := by
  rintro ⟨B, W, hW⟩
  let e := W.symm (line 1)
  have he : W e = line 1 := W.apply_symm_apply _
  have he0 : e ≠ 0 := by
    intro hz
    rw [hz, map_zero] at he
    have hz' := congrArg WithLp.fst he
    norm_num [line] at hz'
  have hhalf : cov (W e) = half • W e := by
    rw [he]
    exact (half_spectrum _).mpr ⟨1, rfl⟩
  have hparts : (B e.1, e.2 - B e.2) = half • e := by
    apply W.injective
    rw [← hW, map_smul]
    exact hhalf
  have h0 := congrArg Prod.fst hparts
  have h1 := congrArg Prod.snd hparts
  have h1' : B e.2 = half • e.2 := by
    change e.2 - B e.2 = half • e.2 at h1
    have hh := congrArg (fun t : Modes => e.2 - t) h1
    rw [sub_sub_cancel] at hh
    calc
      B e.2 = e.2 - half • e.2 := hh
      _ = ((1 : ℂ) - half) • e.2 := by rw [sub_smul, one_smul]
      _ = half • e.2 := by rw [one_sub_half]
  obtain ⟨v, hv, hB⟩ : ∃ v : Modes, v ≠ 0 ∧ B v = half • v := by
    by_cases hh : e.1 = 0
    · refine ⟨e.2, ?_, h1'⟩
      intro hh'
      exact he0 (Prod.ext hh hh')
    · exact ⟨e.1, hh, h0⟩
  have ha : cov (W (v, 0)) = half • W (v, 0) := by
    rw [hW, hB, map_zero, sub_zero, ← map_smul]
    simp
  have hb : cov (W (0, v)) = half • W (0, v) := by
    rw [hW, hB, map_zero]
    change W (0, v - half • v) = half • W (0, v)
    have heq : v - half • v = half • v := by
      calc
        _ = ((1 : ℂ) - half) • v := by rw [sub_smul, one_smul]
        _ = _ := by rw [one_sub_half]
    rw [heq, ← map_smul]
    simp
  obtain ⟨a, ha⟩ := (half_spectrum _).mp ha
  obtain ⟨b, hb⟩ := (half_spectrum _).mp hb
  have hz : b ≠ 0 := by
    intro hb0
    have hl : line 0 = 0 := rfl
    rw [hb0, hl] at hb
    have hpair : ((0 : Modes), v) = 0 := W.injective (hb.trans (map_zero W).symm)
    exact hv (congrArg Prod.snd hpair)
  have hs : W (b • (v, 0) : Modes × Modes) = W (a • (0, v) : Modes × Modes) := by
    rw [map_smul, map_smul, ha, hb]
    apply (WithLp.ext_iff (p := 2)).mpr
    apply Prod.ext
    · change b * a = a * b
      ring
    · simp [line]
  have hs' := congrArg Prod.fst (W.injective hs)
  have hvz : b • v = 0 := by simpa using hs'
  exact hv ((smul_eq_zero.mp hvz).resolve_left hz)

end HalfCovariance

open HalfCovariance in
theorem OMA.solution : type_of% @OMA.S_mo_364720.main := by
  exact ⟨cov, reflection, fun x => ⟨reflection_twice x, reflection_norm x⟩, reflection_affine,
    self_dual, self_adjoint, cov_bounds, half_spectrum, no_pairing⟩
