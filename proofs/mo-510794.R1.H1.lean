import OMAReductions.R_mo_510794_R1

/- Credit to @bigdegenenergy. -/

open OMA.S_mo_510794
open scoped ContDiff RealInnerProductSpace

private noncomputable def vec (x y z : ℝ) : E3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x,y,z]

@[local simp] private theorem vec0 (x y z : ℝ) : vec x y z 0 = x := rfl
@[local simp] private theorem vec1 (x y z : ℝ) : vec x y z 1 = y := rfl
@[local simp] private theorem vec2 (x y z : ℝ) : vec x y z 2 = z := rfl

private theorem inner3 (v w : E3) :
    inner ℝ v w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, add_assoc,
    mul_comm]

private theorem smooth_vec {f g h : E2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (fun p => vec (f p) (g p) (h p)) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact hf
  · exact hg
  · exact hh

private theorem pcoord {u : E2 → E3} {p : E2} (hu : DifferentiableAt ℝ u p)
    (i : Fin 3) (j : Fin 2) :
    pderiv2 j u p i = fderiv ℝ (fun q => u q i) p (EuclideanSpace.single j 1) := by
  change _ = fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ u) p _
  rw [((EuclideanSpace.proj i).hasFDerivAt.comp p hu.hasFDerivAt).fderiv]
  rfl

private noncomputable def den (a : ℝ) (p : E2) : ℝ :=
  1 + a^2 * (p 0 ^ 2 + p 1 ^ 2)

private theorem den_pos (a : ℝ) (p : E2) : 0 < den a p := by
  unfold den
  positivity

private noncomputable def chart (a B R c e : ℝ) (p : E2) : E3 :=
  vec (B * p 0 / den a p) (B * p 1 / den a p)
    (c + e * R * (1 - a^2 * (p 0 ^ 2 + p 1 ^ 2)) / den a p)

private theorem smooth_chart (a B R c e : ℝ) : ContDiff ℝ ∞ (chart a B R c e) := by
  have h (i : Fin 2) : ContDiff ℝ ∞ (fun p : E2 => p i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff (n := ∞)
  have hd : ContDiff ℝ ∞ (den a) := by
    unfold den
    exact contDiff_const.add (contDiff_const.mul (((h 0).pow 2).add ((h 1).pow 2)))
  have h₀ := fun p => (den_pos a p).ne'
  apply smooth_vec
  · exact (contDiff_const.mul (h 0)).div hd h₀
  · exact (contDiff_const.mul (h 1)).div hd h₀
  · exact contDiff_const.add ((contDiff_const.mul (contDiff_const.sub
      (contDiff_const.mul (((h 0).pow 2).add ((h 1).pow 2))))).div hd h₀)

private theorem directional_div {f g : E2 → ℝ} {A C : E2 →L[ℝ] ℝ}
    {p : E2} (hf : HasFDerivAt f A p) (hg : HasFDerivAt g C p) (hn : g p ≠ 0)
    (v : E2) :
    fderiv ℝ (fun q => f q / g q) p v = (A v * g p - f p * C v) / g p ^ 2 := by
  simp only [div_eq_mul_inv] at ⊢
  have h := hf.mul ((hasFDerivAt_inv' hn).comp p hg)
  change fderiv ℝ (f * (Inv.inv ∘ g)) p v = _
  rw [h.fderiv]
  simp [ContinuousLinearMap.mulLeftRight_apply, smul_eq_mul, Function.comp_apply]
  field_simp <;> ring

private noncomputable def col0 (a B e : ℝ) (p : E2) : E3 :=
  (B / den a p ^ 2) • vec (1 + a^2 * (p 1 ^ 2 - p 0 ^ 2))
    (-2 * a^2 * p 0 * p 1) (-2 * e * a * p 0)

private noncomputable def col1 (a B e : ℝ) (p : E2) : E3 :=
  (B / den a p ^ 2) • vec (-2 * a^2 * p 0 * p 1)
    (1 + a^2 * (p 0 ^ 2 - p 1 ^ 2)) (-2 * e * a * p 1)

set_option maxHeartbeats 1000000 in
private theorem cols (a R c e : ℝ) (p : E2) :
    pderiv2 0 (chart a (2*a*R) R c e) p = col0 a (2*a*R) e p ∧
    pderiv2 1 (chart a (2*a*R) R c e) p = col1 a (2*a*R) e p := by
  let X : E2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let Y : E2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  let S : E2 →L[ℝ] ℝ := (2 * p 0) • X + (2 * p 1) • Y
  have hS : HasFDerivAt (fun q : E2 => q 0 ^ 2 + q 1 ^ 2) S p := by
    let h := ((X.hasFDerivAt (x := p)).pow 2).add ((Y.hasFDerivAt (x := p)).pow 2)
    change HasFDerivAt ((fun q => X q ^ 2) + (fun q => Y q ^ 2))
      ((2 * X p) • X + (2 * Y p) • Y) p
    have htwo : (2 : ℕ) - 1 = 1 := rfl
    simpa only [htwo, pow_one, nsmul_eq_mul, Nat.cast_ofNat] using h
  have hD : HasFDerivAt (den a) (a^2 • S) p :=
    (hasFDerivAt_const_add_iff 1).2 (hS.const_mul (a^2))
  have hZ := ((hS.const_mul (a^2)).const_sub 1).const_mul (e * R)
  have hdiff := (smooth_chart a (2*a*R) R c e).differentiable (by simp : ∞ ≠ 0) p
  have d₀ (j : Fin 2) := directional_div (X.hasFDerivAt.const_mul (2*a*R)) hD
    (den_pos a p).ne' (EuclideanSpace.single j 1)
  have d₁ (j : Fin 2) := directional_div (Y.hasFDerivAt.const_mul (2*a*R)) hD
    (den_pos a p).ne' (EuclideanSpace.single j 1)
  have d₂ (j : Fin 2) := directional_div hZ hD (den_pos a p).ne' (EuclideanSpace.single j 1)
  have hx (v : E2) : X v = v 0 := rfl
  have hy (v : E2) : Y v = v 1 := rfl
  have hz' := fderiv_const_add (𝕜 := ℝ) (f := fun q : E2 =>
    e * R * (1 - a^2 * (q 0 ^ 2 + q 1 ^ 2)) / den a q) (x := p) c
  have hz (j : Fin 2) := (pcoord hdiff 2 j).trans
    ((congrArg (fun L : E2 →L[ℝ] ℝ => L (EuclideanSpace.single j 1)) hz').trans (d₂ j))
  have H₀ (j : Fin 2) := (pcoord hdiff 0 j).trans (d₀ j)
  have H₁ (j : Fin 2) := (pcoord hdiff 1 j).trans (d₁ j)
  constructor <;> apply PiLp.ext <;> intro i <;> fin_cases i
  all_goals
    first | change (_ : E3) 0 = (_ : E3) 0; rw [H₀]
          | change (_ : E3) 1 = (_ : E3) 1; rw [H₁]
          | change (_ : E3) 2 = (_ : E3) 2; rw [hz]
    norm_num [col0, col1, hx, hy, S, PiLp.single_apply, Pi.single_apply,
      PiLp.smul_apply, smul_eq_mul, den]
    <;> ring

private noncomputable def metricFactor (a R : ℝ) (p : E2) : ℝ :=
  (2*a*R / den a p)^2

set_option maxHeartbeats 2000000 in
private theorem chart_forms (a R c e : ℝ) (he : e = 1 ∨ e = -1) (hR : 0 < R) (p : E2) :
    let u := chart a (2*a*R) R c e
    let C := chart a (2*a*R) R 0 e p
    let U := pderiv2 0 u p
    let V := pderiv2 1 u p
    let m := metricFactor a R p
    inner ℝ U U = m ∧ inner ℝ V V = m ∧ inner ℝ U V = 0 ∧
      inner ℝ U C = 0 ∧ inner ℝ V C = 0 ∧ cross3 U V = (m * (e / R)) • C := by
  dsimp only
  rw [(cols a R c e p).1, (cols a R c e p).2]
  have hd := (den_pos a p).ne'
  rcases he with rfl | rfl <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, PiLp.ext (fun i => ?_)⟩ <;>
    try fin_cases i
  all_goals
    try (first | change (_ : E3) 0 = (_ : E3) 0
               | change (_ : E3) 1 = (_ : E3) 1
               | change (_ : E3) 2 = (_ : E3) 2)
    simp only [inner3, show ∀ v w : E3, cross3 v w =
      vec (v 1 * w 2 - v 2 * w 1) (v 2 * w 0 - v 0 * w 2) (v 0 * w 1 - v 1 * w 0)
        from fun _ _ => rfl,
      col0, col1, chart, metricFactor, PiLp.smul_apply, smul_eq_mul, vec0, vec1, vec2,
      zero_add]
    field_simp [hd, hR.ne']
    unfold den
    <;> ring

private theorem basis_two (v : E2) :
    v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
  apply PiLp.ext
  intro i
  fin_cases i <;>
    norm_num [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Pi.single_apply]

private theorem injective_chart (a R c e : ℝ) (ha : 0 < a) (hR : 0 < R)
    (he : e = 1 ∨ e = -1) (p : E2) :
    Function.Injective (fderiv ℝ (chart a (2*a*R) R c e) p) := by
  let u := chart a (2*a*R) R c e
  let A := fderiv ℝ u p
  let U := pderiv2 0 u p
  let V := pderiv2 1 u p
  let m := metricFactor a R p
  obtain ⟨hE, hG, hF, _, _, _⟩ := chart_forms a R c e he hR p
  change inner ℝ U U = m at hE
  change inner ℝ V V = m at hG
  change inner ℝ U V = 0 at hF
  have hm : 0 < m := by
    unfold m metricFactor
    positivity [den_pos a p]
  have hA (v : E2) : A v = v 0 • U + v 1 • V := by
    conv_lhs => rw [basis_two v]
    rw [map_add, map_smul, map_smul]
    rfl
  intro v w hvw
  change A v = A w at hvw
  have h (q : E3) : inner ℝ (v 0 • U + v 1 • V) q =
      inner ℝ (w 0 • U + w 1 • V) q := by rw [← hA, ← hA, hvw]
  have hF' : inner ℝ V U = 0 := by rw [real_inner_comm, hF]
  have h0 := h U
  have h1 := h V
  simp only [inner_add_left, real_inner_smul_left, hE, hF, hF', hG, mul_zero,
    zero_add, add_zero] at h0 h1
  apply PiLp.ext
  intro i
  fin_cases i
  · exact (mul_right_cancel₀ hm.ne' h0)
  · exact (mul_right_cancel₀ hm.ne' h1)

/- Differentiate the orthogonality of each chart tangent with the centered radius vector.
   The centered and translated charts have the same first derivatives. -/
private theorem second_form (a R c e : ℝ) (hR : 0 < R) (he : e = 1 ∨ e = -1)
    (j : Fin 2) (p : E2) :
    let u := chart a (2*a*R) R c e
    let C := chart a (2*a*R) R 0 e
    inner ℝ (pderiv2 j (pderiv2 j u) p) (C p) = -metricFactor a R p := by
  let u := chart a (2*a*R) R c e
  let C := chart a (2*a*R) R 0 e
  change inner ℝ (pderiv2 j (pderiv2 j u) p) (C p) = _
  have hu : ContDiff ℝ ∞ u := smooth_chart ..
  have hC : ContDiff ℝ ∞ C := smooth_chart ..
  have hj : ContDiff ℝ 1 (pderiv2 j u) :=
    (ContDiff.contDiff_fderiv_apply (m := 1) hu (by decide)).comp
      (contDiff_id.prodMk (contDiff_const (c := EuclideanSpace.single j (1 : ℝ))))
  have hOrth : (fun q => inner ℝ (pderiv2 j u q) (C q)) = (fun _ => 0) := by
    funext q
    obtain ⟨_, _, _, h0, h1, _⟩ := chart_forms a R c e he hR q
    fin_cases j
    · exact h0
    · exact h1
  have hSame : pderiv2 j C p = pderiv2 j u p := by
    fin_cases j
    · exact (cols a R 0 e p).1.trans (cols a R c e p).1.symm
    · exact (cols a R 0 e p).2.trans (cols a R c e p).2.symm
  have hMetric : inner ℝ (pderiv2 j u p) (pderiv2 j u p) = metricFactor a R p := by
    obtain ⟨h0, h1, _⟩ := chart_forms a R c e he hR p
    fin_cases j
    · exact h0
    · exact h1
  have h := fderiv_inner_apply ℝ (hj.differentiable (by simp) p)
    (hC.differentiable (by simp) p) (EuclideanSpace.single j 1)
  rw [hOrth] at h
  change (fderiv ℝ (Function.const E2 (0 : ℝ)) p) _ =
    inner ℝ (pderiv2 j u p) (pderiv2 j C p) +
      inner ℝ (pderiv2 j (pderiv2 j u) p) (C p) at h
  simp only [fderiv_const, Pi.zero_apply, zero_apply, hSame, hMetric] at h
  linarith

set_option maxHeartbeats 1000000 in
private theorem curvature_chart (a R c e : ℝ) (ha : 0 < a) (hR : 0 < R)
    (he : e = 1 ∨ e = -1) (p : E2) : absMeanCurv (chart a (2*a*R) R c e) p = 1 / R := by
  let u := chart a (2*a*R) R c e
  let C := chart a (2*a*R) R 0 e p
  let m := metricFactor a R p
  have hm : 0 < m := by
    unfold m metricFactor
    positivity [den_pos a p]
  obtain ⟨hE, hG, hF, _, _, hCross⟩ := chart_forms a R c e he hR p
  change inner ℝ (pderiv2 0 u p) (pderiv2 0 u p) = m at hE
  change inner ℝ (pderiv2 1 u p) (pderiv2 1 u p) = m at hG
  change inner ℝ (pderiv2 0 u p) (pderiv2 1 u p) = 0 at hF
  change cross3 (pderiv2 0 u p) (pderiv2 1 u p) = (m * (e / R)) • C at hCross
  have hn : (1 / Real.sqrt (m * m)) • ((m * (e / R)) • C) = (e / R) • C := by
    rw [← pow_two, Real.sqrt_sq hm.le, smul_smul]
    congr 1
    field_simp [hm.ne']
  have hL : inner ℝ (pderiv2 0 (pderiv2 0 u) p) C = -m := second_form a R c e hR he 0 p
  have hN : inner ℝ (pderiv2 1 (pderiv2 1 u) p) C = -m := second_form a R c e hR he 1 p
  change absMeanCurv u p = _
  unfold absMeanCurv
  dsimp only
  rw [hE, hF, hG, hCross]
  simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero, mul_zero, zero_mul]
  rw [hn, real_inner_smul_right, real_inner_smul_right, hL, hN]
  rw [show (m * (e / R * -m) + m * (e / R * -m)) / (2 * (m * m)) = -(e / R) by
    field_simp [hm.ne', hR.ne'] <;> ring]
  rw [abs_neg, abs_div, abs_of_pos hR]
  rcases he with rfl | rfl <;> norm_num

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_mo_510794_R1.H1 := by
  intro r a z e hr ha he
  let B := r * (1 + a^2)
  let R := B / (2*a)
  let c := z + e * (r * a - R)
  have hR : 0 < R := by unfold R B; positivity
  have hB : 2*a*R = B := by unfold R; field_simp [ha.ne']
  have hEq : (fun p : E2 =>
      vec (B * p 0 / den a p) (B * p 1 / den a p)
        (z + e * (r * a * (1 - (p 0 ^ 2 + p 1 ^ 2)) / den a p))) =
      chart a (2*a*R) R c e := by
    rw [hB]
    funext p
    unfold chart
    congr 1
    unfold c R B
    field_simp [ha.ne', (den_pos a p).ne']
    unfold den
    ring
  change ContDiff ℝ ∞ _ ∧ _
  dsimp only
  change ContDiff ℝ ∞ (fun p : E2 => vec (B * p 0 / den a p) (B * p 1 / den a p)
        (z + e * (r * a * (1 - (p 0 ^ 2 + p 1 ^ 2)) / den a p))) ∧ _
  let v : E2 → E3 := fun p => vec (B * p 0 / den a p) (B * p 1 / den a p)
        (z + e * (r * a * (1 - (p 0 ^ 2 + p 1 ^ 2)) / den a p))
  change ContDiff ℝ ∞ v ∧ (∀ p ∈ D2, Function.Injective (fderiv ℝ v p)) ∧
    (∀ p ∈ D2, absMeanCurv v p = 2*a / B)
  change v = chart a (2*a*R) R c e at hEq
  rw [hEq]
  refine ⟨smooth_chart .., fun p _ => injective_chart a R c e ha hR he p, fun p _ => ?_⟩
  rw [curvature_chart a R c e ha hR he p]
  simp [R]
