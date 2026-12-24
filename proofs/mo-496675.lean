import OMAStatements.S_mo_496675

open Metric Set VectorField
open scoped ContDiff Manifold RealInnerProductSpace
open OMA.S_mo_496675

noncomputable section

namespace OMA.P_mo_496675

private theorem innerCoords (a b : Q) :
    ⟪a, b⟫ = a.re * b.re + a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK := by
  simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]
  ring

private theorem inner_right (a b q : Q) :
    ⟪a * q, b * q⟫ = Quaternion.normSq q * ⟪a, b⟫ := by
  simp only [innerCoords, Quaternion.normSq_def', Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul]
  ring

private theorem inner_left (a b q : Q) :
    ⟪q * a, q * b⟫ = Quaternion.normSq q * ⟪a, b⟫ := by
  simp only [innerCoords, Quaternion.normSq_def', Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul]
  ring

private theorem unitSq (q : Group) : Quaternion.normSq (q : Q) = 1 := by
  rw [Quaternion.normSq_eq_norm_mul_self, mem_sphere_zero_iff_norm.1 q.property, one_mul]

private theorem unit_inv (q : Group) : ((q⁻¹ : Group) : Q) = star (q : Q) := by
  rw [Metric.unitSphere.coe_inv, Quaternion.inv_def, unitSq, inv_one, one_smul]

private theorem groupLie : LieGroup (𝓡 3) ∞ Group where
  contMDiff_mul := by
    apply ContMDiff.codRestrict_sphere
    let c : Group → Q := (↑)
    have hm : ContMDiff ((𝓘(ℝ, Q)).prod 𝓘(ℝ, Q)) 𝓘(ℝ, Q) ∞
        (fun z : Q × Q => z.1 * z.2) := by
      rw [contMDiff_iff]
      exact ⟨continuous_mul, fun _ _ => contDiff_mul.contDiffOn⟩
    have hc : ContMDiff ((𝓡 3).prod (𝓡 3)) ((𝓘(ℝ, Q)).prod 𝓘(ℝ, Q)) ∞ (Prod.map c c) :=
      contMDiff_coe_sphere.prodMap contMDiff_coe_sphere
    exact hm.comp hc
  contMDiff_inv := by
    apply ContMDiff.codRestrict_sphere
    change ContMDiff (𝓡 3) 𝓘(ℝ, Q) ∞ (fun a : Group => ((a⁻¹ : Group) : Q))
    simp only [unit_inv]
    let : StarModule ℝ Q := ⟨fun r a => by
      ext <;> simp only [Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
        Quaternion.imK_star, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
        Quaternion.imK_smul, star_trivial, smul_neg]⟩
    exact (starL' ℝ : Q ≃L[ℝ] Q).contDiff.contMDiff.comp contMDiff_coe_sphere

private theorem group_connected : IsConnected (sphere (0 : Q) 1) := by
  have hr : 1 < Module.rank ℝ Q := by
    rw [← Module.finrank_eq_rank, Quaternion.finrank_eq_four]
    norm_num
  exact (isPathConnected_sphere hr (0 : Q) (by norm_num : (0 : ℝ) ≤ 1)).isConnected

private theorem bracket_closed (u v : Q) (_ : u ∈ imaginary) (_ : v ∈ imaginary) :
    quatBracket u v ∈ imaginary := by
  change (u * v - v * u).re = 0
  simp only [Quaternion.re_sub, Quaternion.re_mul]
  ring

private theorem bracket_nonabelian : quatBracket axis transverse ≠ 0 := by
  intro h
  have hk := congrArg (fun q : Q => q.imK) h
  change (quatBracket axis transverse).imK = 0 at hk
  simp only [quatBracket, Quaternion.imK_sub, Quaternion.imK_mul] at hk
  norm_num [axis, transverse] at hk

private theorem double_commutator (u v : Q) (hu : u ∈ imaginary) (hv : v ∈ imaginary) :
    quatBracket u (quatBracket u v) =
      (4 * ⟪u, v⟫) • u - (4 * Quaternion.normSq u) • v := by
  change u.re = 0 at hu
  change v.re = 0 at hv
  ext <;> simp only [quatBracket, innerCoords, Quaternion.normSq_def', Quaternion.re_mul,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_smul,
    Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, Quaternion.re_sub,
    Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub, hu, hv, smul_eq_mul] <;> ring

private theorem group_simple (W : Submodule ℝ Q) (hW : W ≤ imaginary)
    (hIdeal : ∀ u v : Q, u ∈ W → v ∈ imaginary → quatBracket u v ∈ W) :
    W = ⊥ ∨ W = imaginary := by
  by_cases h : W = ⊥
  · exact Or.inl h
  · right
    have hExists : ∃ u : Q, u ∈ W ∧ u ≠ 0 := by
      by_contra! hall
      apply h (le_antisymm ?_ bot_le)
      intro u hu
      rw [hall u hu]
      exact (⊥ : Submodule ℝ Q).zero_mem
    obtain ⟨u, hu, hne⟩ := hExists
    apply le_antisymm hW
    intro v hv
    have hb := hIdeal u v hu hv
    have hbb := hIdeal u (quatBracket u v) hu (hW hb)
    rw [double_commutator u v (hW hu) hv] at hbb
    have hm := W.sub_mem (W.smul_mem (4 * ⟪u, v⟫) hu) hbb
    rw [sub_sub_cancel] at hm
    have hn : 4 * Quaternion.normSq u ≠ 0 := by
      rw [Quaternion.normSq_eq_norm_mul_self]
      exact mul_ne_zero (by norm_num) (mul_ne_zero (norm_ne_zero_iff.mpr hne) (norm_ne_zero_iff.mpr hne))
    have hv' := W.smul_mem (4 * Quaternion.normSq u)⁻¹ hm
    rwa [smul_smul, inv_mul_cancel₀ hn, one_smul] at hv'

private theorem metric_smooth (s : ℝ) : ContDiff ℝ ∞ (fun z : Ambient × Ambient × Ambient =>
    metric s z.1 z.2.1 z.2.2) := by
  unfold metric verticalPart
  exact ContDiff.add (by fun_prop) (contDiff_const.mul (ContDiff.inner ℝ (by fun_prop) (by fun_prop)))

private theorem metric_symm (s : ℝ) (p V W : Ambient) : metric s p V W = metric s p W V := by
  unfold metric
  rw [real_inner_comm]
  ring

private theorem metric_add (s : ℝ) (p V V' W : Ambient) :
    metric s p (V + V') W = metric s p V W + metric s p V' W := by
  have he : (verticalPart p (V + V')).2.2 = (verticalPart p V).2.2 + (verticalPart p V').2.2 := by
    simp only [verticalPart, Prod.fst_add, Prod.snd_add, mul_add, add_smul]
    abel
  simp only [metric, he, Prod.fst_add, Prod.snd_add, inner_add_left]
  ring

private theorem metric_smul (s : ℝ) (p : Ambient) (c : ℝ) (V W : Ambient) :
    metric s p (c • V) W = c * metric s p V W := by
  have he : (verticalPart p (c • V)).2.2 = c • (verticalPart p V).2.2 := by
    simp only [verticalPart, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_add, smul_smul]
    rw [mul_left_comm]
  simp only [metric, he, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_left]
  ring

private theorem metric_positive (s : ℝ) (hs : 0 < s) (p V : Ambient) (hV : V ≠ 0) :
    0 < metric s p V V := by
  by_contra! h
  unfold metric at h
  have hinner := real_inner_self_nonneg (x := (verticalPart p V).2.2)
  have hscaled := mul_nonneg hs.le hinner
  have ha : V.1 * V.1 = 0 := by nlinarith [mul_self_nonneg V.2.1]
  have hb : V.2.1 * V.2.1 = 0 := by nlinarith [mul_self_nonneg V.1]
  have hc' : s * ⟪(verticalPart p V).2.2, (verticalPart p V).2.2⟫ = 0 := by linarith
  have hc := (mul_eq_zero.mp hc').resolve_left hs.ne'
  have hx := mul_self_eq_zero.mp ha
  have hy := mul_self_eq_zero.mp hb
  have hz : (verticalPart p V).2.2 = 0 := by
    by_contra hh
    exact (real_inner_self_pos.mpr hh).ne' hc
  have hv : V.2.2 = 0 := by simpa [verticalPart, hy] using hz
  exact hV (Prod.ext hx (Prod.ext hy hv))

private theorem metric_invariant (s : ℝ) (p : Total) (q : Group) (V W : Ambient) :
    metric s (embedding (action q p)) (rightMul q V) (rightMul q W) = metric s (embedding p) V W := by
  have hp : embedding (action q p) = rightMul q (embedding p) := rfl
  have hshift (p V : Ambient) : (verticalPart (rightMul q p) (rightMul q V)).2.2 =
      (verticalPart p V).2.2 * (q : Q) := by
    simp [verticalPart, rightMul, add_mul, mul_assoc]
  rw [hp]
  unfold metric
  rw [hshift, hshift, inner_right, unitSq, one_mul]
  rfl

private theorem vertical_metric (s : ℝ) (p : Ambient) (u v : Q) :
    metric s p (0, 0, u) (0, 0, v) = s * ⟪u, v⟫ := by simp [metric, verticalPart]

private theorem vertical_left_invariant (s : ℝ) (q : Group) (p : Ambient) (u v : Q) :
    metric s p (0, 0, (q : Q) * u) (0, 0, (q : Q) * v) = metric s p (0, 0, u) (0, 0, v) := by
  rw [vertical_metric, vertical_metric, inner_left, unitSq, one_mul]

private theorem metric_split (p V : Ambient) :
    V = V.1 • hX p + V.2.1 • hY p + verticalPart p V := by
  rcases V with ⟨a, b, v⟩
  apply Prod.ext
  · simp [hX, hY, verticalPart]
  · apply Prod.ext
    · simp [hX, hY, verticalPart]
    · simp [hX, hY, verticalPart, smul_smul, mul_comm, add_left_comm]

private theorem axis_tangent (q : Q) : ⟪q, axis * q⟫ = 0 := by
  calc
    ⟪q, axis * q⟫ = ⟪1 * q, axis * q⟫ := by rw [one_mul]
    _ = 0 := by
      rw [inner_right]
      have h : ⟪(1 : Q), axis⟫ = 0 := by
        rw [Quaternion.inner_def, one_mul, Quaternion.re_star]
        rfl
      rw [h, mul_zero]

private theorem horizontal_tangent (p : Ambient) (i : Fin 2) : tangent p (horizontal i p) := by
  fin_cases i
  · simp [horizontal, hX, tangent]
  · simp [horizontal, hY, tangent, real_inner_smul_right, axis_tangent]

private theorem vertical_projection_tangent (p V : Ambient) (hV : tangent p V) :
    tangent p (verticalPart p V) := by
  change ⟪p.2.2, V.2.2⟫ = 0 at hV
  simp [tangent, verticalPart, inner_add_right, real_inner_smul_right, hV, axis_tangent]

private theorem horizontal_projects (p : Ambient) (i : Fin 2) :
    ((horizontal i p).1, (horizontal i p).2.1) = if i = 0 then (1, 0) else (0, 1) := by
  fin_cases i <;> simp [horizontal, hX, hY]

private theorem horizontal_shift_zero (p : Ambient) (i : Fin 2) :
    (verticalPart p (horizontal i p)).2.2 = 0 := by
  fin_cases i <;> simp [horizontal, hX, hY, verticalPart]

private theorem horizontal_ortho (s : ℝ) (p : Ambient) (i : Fin 2) (v : Q) :
    metric s p (horizontal i p) (0, 0, v) = 0 := by simp [metric, horizontal_shift_zero]

private theorem horizontal_norm (s : ℝ) (p : Ambient) (i j : Fin 2) :
    metric s p (horizontal i p) (horizontal j p) = if i = j then 1 else 0 := by
  simp only [metric, horizontal_shift_zero, inner_zero_left, mul_zero, add_zero]
  fin_cases i <;> fin_cases j <;> simp [horizontal, hX, hY]

private theorem fund_tangent (p : Ambient) (u : Q) (hu : u.re = 0) : tangent p (fund u p) := by
  change ⟪p.2.2, p.2.2 * u⟫ = 0
  calc
    ⟪p.2.2, p.2.2 * u⟫ = ⟪p.2.2 * 1, p.2.2 * u⟫ := by rw [mul_one]
    _ = 0 := by rw [inner_left]; simp [Quaternion.inner_def, hu]

private theorem fund_spans (p : Total) (v : Q) (hv : tangent (embedding p) (0, 0, v)) :
    ∃ u : Q, u.re = 0 ∧ fund u (embedding p) = (0, 0, v) := by
  let q : Group := p.2.2
  let u : Q := (↑(q⁻¹) : Q) * v
  have hi : (q : Q) * (↑(q⁻¹) : Q) = 1 := by
    change ((q * q⁻¹ : Group) : Q) = 1
    simp
  have hvu : (q : Q) * u = v := by
    change (q : Q) * ((↑(q⁻¹) : Q) * v) = v
    rw [← mul_assoc, hi, one_mul]
  refine ⟨u, ?_, ?_⟩
  · have h := inner_left 1 u (q : Q)
    rw [mul_one, hvu, unitSq, one_mul] at h
    change ⟪(q : Q), v⟫ = 0 at hv
    simpa [Quaternion.inner_def] using h.symm.trans hv
  · change ((0, 0, (q : Q) * u) : Ambient) = (0, 0, v)
    rw [hvu]

private theorem fund_derivative (p : Ambient) (u : Q) :
    HasDerivAt (fun t : ℝ => p.2.2 * NormedSpace.exp (t • u)) (fund u p).2.2 0 := by
  have h := (hasDerivAt_exp_smul_const u (0 : ℝ)).const_mul p.2.2
  simpa [fund] using h

private theorem fund_exponential (u : Q) (hu : u.re = 0) (t : ℝ) :
    NormedSpace.exp (t • u) ∈ sphere (0 : Q) 1 := by
  letI : NormedAlgebra ℚ Q := NormedAlgebra.restrictScalars ℚ ℝ Q
  let w := t • u
  have hstar : star w = -w := by
    ext <;> simp [w, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg,
      Quaternion.imK_neg, Quaternion.re_smul, hu]
  have he : NormedSpace.exp w * star (NormedSpace.exp w) = 1 := by
    rw [NormedSpace.star_exp, hstar, ← NormedSpace.exp_add_of_commute (Commute.refl w).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]
  have h := congrArg (fun q : Q => q.re) he
  change (NormedSpace.exp w * star (NormedSpace.exp w)).re = 1 at h
  rw [Quaternion.self_mul_star, Quaternion.re_coe, Quaternion.normSq_eq_norm_mul_self] at h
  apply mem_sphere_zero_iff_norm.2
  change ‖NormedSpace.exp w‖ = 1
  nlinarith [norm_nonneg (NormedSpace.exp w)]

private theorem fderiv_tail (p w : Ambient) : fderiv ℝ (fun v : Ambient => v.2.2) p w = w.2.2 := by
  rw [(hasFDerivAt_snd (𝕜 := ℝ) (p := p)).snd.fderiv]
  rfl

private theorem fderiv_head (p w : Ambient) : fderiv ℝ (fun v : Ambient => v.1) p w = w.1 := by
  rw [fderiv_fst]
  rfl

private theorem angular_deriv (F : Ambient → Q) (p : Ambient) (hF : DifferentiableAt ℝ F p)
    (a b : ℝ) (w : Ambient) :
    fderiv ℝ (fun z => (a, b, F z)) p w = (0, 0, fderiv ℝ F p w) := by
  rw [((hasFDerivAt_const a p).prodMk ((hasFDerivAt_const b p).prodMk hF.hasFDerivAt)).fderiv]
  rfl

private theorem fderiv_fund (p w : Ambient) (u : Q) :
    fderiv ℝ (fund u) p w = (0, 0, w.2.2 * u) := by
  change fderiv ℝ (fun z : Ambient => ((0, 0, z.2.2 * u) : Ambient)) p w = _
  rw [angular_deriv _ p (by fun_prop)]
  have hd : DifferentiableAt ℝ (fun z : Ambient => z.2.2) p := by fun_prop
  rw [fderiv_mul_const' hd u]
  simp [fderiv_tail]

private theorem fderiv_hY (p w : Ambient) :
    fderiv ℝ hY p w = (0, 0, -(p.1 • (axis * w.2.2) + w.1 • (axis * p.2.2))) := by
  change fderiv ℝ (fun z : Ambient => ((0, 1, -(z.1 • (axis * z.2.2))) : Ambient)) p w = _
  rw [angular_deriv _ p (by fun_prop)]
  have he : fderiv ℝ (fun z : Ambient => -(z.1 • (axis * z.2.2))) p =
      -(fderiv ℝ (fun z : Ambient => z.1 • (axis * z.2.2)) p) := fderiv_neg
  rw [he, fderiv_fun_smul (by fun_prop) (by fun_prop), fderiv_const_mul (by fun_prop)]
  simp [fderiv_tail, fderiv_head]

private theorem fderiv_hX (p w : Ambient) : fderiv ℝ hX p w = 0 := by
  change (fderiv ℝ (Function.const Ambient ((1, 0, 0) : Ambient)) p) w = 0
  rw [fderiv_const]
  rfl

private theorem bracketXY (p : Ambient) : lieBracket ℝ hX hY p = (0, 0, -(axis * p.2.2)) := by
  rw [lieBracket, fderiv_hY]
  simp [hX, fderiv_hX]

private theorem bracketYX (p : Ambient) : lieBracket ℝ hY hX p = (0, 0, axis * p.2.2) := by
  rw [lieBracket_swap, bracketXY]
  simp

private theorem bracket_horizontal_fund (p : Ambient) (i : Fin 2) (u : Q) :
    lieBracket ℝ (horizontal i) (fund u) p = 0 := by
  fin_cases i
  · simp [horizontal, lieBracket, fderiv_fund, hX, fderiv_hX]
  · simp [horizontal, lieBracket, fderiv_fund, fderiv_hY, hY, fund, mul_assoc]

private theorem bracket_fund_horizontal (p : Ambient) (i : Fin 2) (u : Q) :
    lieBracket ℝ (fund u) (horizontal i) p = 0 := by
  rw [lieBracket_swap, bracket_horizontal_fund, neg_zero]

private theorem bracket_fund_fund (p : Ambient) (u v : Q) :
    lieBracket ℝ (fund u) (fund v) p = (0, 0, p.2.2 * u * v - p.2.2 * v * u) := by
  simp [lieBracket, fderiv_fund, fund]

private theorem bracket_restriction (p : Ambient) (u v : Q) :
    lieBracket ℝ (fund u) (fund v) p = fund (quatBracket u v) p := by
  rw [bracket_fund_fund]
  simp [fund, quatBracket, mul_sub, mul_assoc]

private theorem dMetric_fund (s : ℝ) (p : Ambient) (i : Fin 2) (u v : Q) :
    fderiv ℝ (fun z => metric s z (fund u z) (fund v z)) p (horizontal i p) = 0 := by
  have e : (fun z => metric s z (fund u z) (fund v z)) =
      (fun z : Ambient => ⟪z.2.2, z.2.2⟫ * (s * ⟪u, v⟫)) := by
    funext z
    change metric s z (0, 0, z.2.2 * u) (0, 0, z.2.2 * v) = _
    rw [vertical_metric s, inner_left, Quaternion.inner_self]
    ring
  rw [e, fderiv_mul_const (by exact DifferentiableAt.inner ℝ (by fun_prop) (by fun_prop))]
  have h (p w : Ambient) : fderiv ℝ (fun z : Ambient => ⟪z.2.2, z.2.2⟫) p w =
      ⟪p.2.2, w.2.2⟫ + ⟪w.2.2, p.2.2⟫ := by
    rw [fderiv_inner_apply ℝ (by fun_prop) (by fun_prop), fderiv_tail]
  have ht : ⟪p.2.2, (horizontal i p).2.2⟫ = 0 := horizontal_tangent p i
  have ht' : ⟪(horizontal i p).2.2, p.2.2⟫ = 0 := (real_inner_comm _ _).trans ht
  rw [smul_apply, h, ht, ht', add_zero, smul_zero]

private theorem koszul_zero (s : ℝ) (i : Fin 2) (p : Ambient) (u v : Q) : koszul s i p u v = 0 := by
  have hL (u : Q) : (fun z => metric s z (fund u z) (horizontal i z)) = fun _ : Ambient => 0 := by
    funext z
    rw [metric_symm s]
    exact horizontal_ortho s _ _ _
  have hR (u : Q) : (fun z => metric s z (horizontal i z) (fund u z)) = fun _ : Ambient => 0 := by
    funext z
    exact horizontal_ortho s _ _ _
  simp only [koszul, hL, hR, dMetric_fund s,
    bracket_horizontal_fund, bracket_fund_horizontal, bracket_fund_fund, horizontal_ortho s]
  simp [metric, verticalPart]

private theorem metric_smul_right (s : ℝ) (p : Ambient) (c : ℝ) (V W : Ambient) :
    metric s p V (c • W) = c * metric s p V W := by
  rw [metric_symm s p V, metric_smul s, metric_symm s p W]

private theorem mixed_adjoint (s : ℝ) (p : Ambient) (i j : Fin 2) (u : Q) :
    metric s p (oneillHV s p i u) (horizontal j p) = -metric s p (fund u p) (oneillHH p i j) := by
  rw [oneillHV, Fin.sum_univ_two, metric_add, metric_smul, metric_smul,
    horizontal_norm, horizontal_norm]
  fin_cases j <;> simp

private theorem oneill_diag (p : Ambient) (i : Fin 2) : oneillHH p i i = 0 := by
  simp [oneillHH, verticalPart]

private theorem oneill_01 (p : Ambient) :
    oneillHH p 0 1 = (1 / 2 : ℝ) • ((0, 0, -(axis * p.2.2)) : Ambient) := by
  simp [oneillHH, horizontal, bracketXY, verticalPart]

private theorem oneill_10 (p : Ambient) :
    oneillHH p 1 0 = (1 / 2 : ℝ) • ((0, 0, axis * p.2.2) : Ambient) := by
  simp [oneillHH, horizontal, bracketYX, verticalPart]

private def curvaturePair (p : Ambient) (u : Q) : ℝ := ⟪p.2.2 * u, axis * p.2.2⟫

private theorem mixed_0 (s : ℝ) (p : Ambient) (u : Q) :
    oneillHV s p 0 u = (s * curvaturePair p u / 2) • hY p := by
  rw [oneillHV, Fin.sum_univ_two, oneill_diag, oneill_01, metric_smul_right s]
  simp [fund, metric, verticalPart, horizontal, curvaturePair, div_eq_mul_inv, mul_comm]

private theorem mixed_1 (s : ℝ) (p : Ambient) (u : Q) :
    oneillHV s p 1 u = (-(s * curvaturePair p u / 2)) • hX p := by
  rw [oneillHV, Fin.sum_univ_two, oneill_diag, oneill_10, metric_smul_right s]
  simp [fund, metric, verticalPart, horizontal, curvaturePair, div_eq_mul_inv, mul_comm]

private theorem contraction_eq (s : ℝ) (p : Ambient) (u : Q) :
    contraction s p u u = (s * curvaturePair p u) ^ 2 / 2 := by
  have h0 : metric s p (hX p) (hX p) = 1 := by simpa [horizontal] using horizontal_norm s p 0 0
  have h1 : metric s p (hY p) (hY p) = 1 := by simpa [horizontal] using horizontal_norm s p 1 1
  rw [contraction, Fin.sum_univ_two, mixed_0 s, mixed_1 s, metric_smul s, metric_smul s,
    metric_smul_right s, metric_smul_right s, h0, h1]
  ring

private def rotationQ : Q := ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩

private def rotation : Group := by
  refine ⟨rotationQ, mem_sphere_zero_iff_norm.2 ?_⟩
  have hh : Quaternion.normSq rotationQ = 1 := by
    rw [Quaternion.normSq_def']
    norm_num [rotationQ]
  rw [Quaternion.normSq_eq_norm_mul_self] at hh
  nlinarith [norm_nonneg rotationQ]

private theorem rotation_adjoint :
    (rotation : Q) * axis * ((rotation⁻¹ : Group) : Q) = transverse := by
  rw [unit_inv]
  change rotationQ * axis * star rotationQ = transverse
  ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] <;>
    norm_num [rotationQ, axis, transverse]

private def basePoint : Total := (0, 0, 1)

private theorem base_curvature : curvaturePair (embedding basePoint) axis = 1 := by
  change ⟪(1 : Q) * axis, axis * (1 : Q)⟫ = 1
  rw [one_mul, mul_one, Quaternion.inner_self, Quaternion.normSq_def']
  norm_num [axis]

private theorem rotated_curvature : curvaturePair (embedding (action rotation basePoint)) axis = 0 := by
  change ⟪((1 : Q) * rotationQ) * axis, axis * ((1 : Q) * rotationQ)⟫ = 0
  simp only [one_mul, innerCoords, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul]
  norm_num [rotationQ, axis]

private theorem transverse_curvature : curvaturePair (embedding basePoint) transverse = 0 := by
  change ⟪(1 : Q) * transverse, axis * (1 : Q)⟫ = 0
  rw [one_mul, mul_one, innerCoords]
  norm_num [transverse, axis]

private theorem base_fund_metric (s : ℝ) (u : Q) :
    metric s (embedding basePoint) (fund u (embedding basePoint)) (fund u (embedding basePoint)) =
      s * ⟪u, u⟫ := by
  change metric s (embedding basePoint) (0, 0, 1 * u) (0, 0, 1 * u) = _
  rw [one_mul, vertical_metric s]

theorem application : type_of% @OMA.S_mo_496675.main := by
  intro s hs
  refine ⟨⟨groupLie, isCompact_sphere _ _, group_connected, bracket_restriction, bracket_closed,
    bracket_nonabelian, group_simple, metric_smooth s, metric_symm s, metric_add s, metric_smul s,
    metric_positive s hs, metric_invariant s, vertical_metric s, vertical_left_invariant s,
    metric_split, horizontal_tangent, vertical_projection_tangent, horizontal_projects,
    horizontal_ortho s, horizontal_norm s, fund_tangent, fund_spans, fund_exponential,
    fund_derivative, ?_, mixed_adjoint s⟩, ?_⟩
  · exact fun p i u v _ _ => koszul_zero s i (embedding p) u v
  · refine ⟨basePoint, rotation, axis, rfl, ?_, ?_, ?_⟩
    · rw [contraction_eq s, contraction_eq s, base_curvature, rotated_curvature]
      simpa using (div_pos (sq_pos_of_pos hs) (by norm_num : (0 : ℝ) < 2)).ne'
    · dsimp only
      rw [rotation_adjoint]
      refine ⟨rfl, ?_⟩
      rw [contraction_eq s, contraction_eq s, base_curvature, transverse_curvature]
      simpa using (div_pos (sq_pos_of_pos hs) (by norm_num : (0 : ℝ) < 2)).ne'
    · rintro ⟨c, hc⟩
      have hi := hc axis axis rfl rfl
      have hj := hc transverse transverse rfl rfl
      rw [contraction_eq s, base_curvature, base_fund_metric] at hi
      rw [contraction_eq s, transverse_curvature, base_fund_metric] at hj
      simp only [innerCoords] at hi hj
      norm_num [axis, transverse] at hi
      have hj' : (0 : ℝ) = c * s := by simpa [transverse] using hj
      have hpos := div_pos (sq_pos_of_pos hs) (by norm_num : (0 : ℝ) < 2)
      linarith

end OMA.P_mo_496675

theorem OMA.solution : type_of% @OMA.S_mo_496675.main :=
  OMA.P_mo_496675.application
