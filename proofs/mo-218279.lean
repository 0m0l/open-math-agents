import OMAStatements.S_mo_218279

namespace OMA.S_mo_218279
open NormedSpace Set
noncomputable section

private theorem raw_nonzero (p q : H) : rawTurn p q ≠ 0 := by
  classical
  by_cases h : p.im + q.im ≠ 0
  · simp [rawTurn,h]
  · by_cases k : p.imI = 0 ∧ p.imJ = 0
    · intro eqn
      have u := congrArg (fun v : H => v.imI) eqn
      simp only [rawTurn, if_neg h, if_pos k] at u
      change (1:ℝ) = 0 at u
      norm_num at u
    · intro eqn
      have a := congrArg (fun v : H => v.imJ) eqn
      have b := congrArg (fun v : H => v.imI) eqn
      simp only [rawTurn, if_neg h, if_neg k] at a b
      change p.imI = 0 at a
      change -p.imJ = 0 at b
      exact k ⟨a, by linarith⟩

private theorem turn_norm (p q : H) : ‖turn p q‖ = 1 := by
  simp [turn, norm_smul,
    norm_ne_zero_iff.mpr (raw_nonzero p q)]

private theorem raw_intertwines {p q : H} (hr : p.re = q.re) (hn : ‖p‖ = ‖q‖) :
    rawTurn p q * p = q * rawTurn p q := by
  have ns : Quaternion.normSq p = Quaternion.normSq q := by
    simp only [Quaternion.normSq_eq_norm_mul_self, hn]
  rw [Quaternion.normSq_def', Quaternion.normSq_def'] at ns
  classical
  rw [hr] at ns
  by_cases h : p.im + q.im ≠ 0
  · simp only [rawTurn, if_pos h]
    ext <;> simp [hr] <;> nlinarith only [ns]
  · have eqn := not_ne_iff.mp h
    have hi := congrArg (fun z : H => z.imI) eqn
    have hj := congrArg (fun z : H => z.imJ) eqn
    have hk := congrArg (fun z : H => z.imK) eqn
    change p.imI + q.imI = 0 at hi
    change p.imJ + q.imJ = 0 at hj
    change p.imK + q.imK = 0 at hk
    have ai : q.imI = -p.imI := by linarith
    have aj : q.imJ = -p.imJ := by linarith
    have ak : q.imK = -p.imK := by linarith
    by_cases k : p.imI = 0 ∧ p.imJ = 0
    · simp only [rawTurn, if_neg h, if_pos k]
      apply Quaternion.ext
      · rw [Quaternion.re_mul, Quaternion.re_mul]; simp [pole,ai,k.1]
      · rw [Quaternion.imI_mul, Quaternion.imI_mul]; simp [pole,hr]
      · rw [Quaternion.imJ_mul, Quaternion.imJ_mul]; simp [pole,ak]
      · rw [Quaternion.imK_mul, Quaternion.imK_mul]; simp [pole,aj]
    · simp only [rawTurn, if_neg h, if_neg k]
      apply Quaternion.ext
      · rw [Quaternion.re_mul, Quaternion.re_mul]; simp [perpendicular,ai,aj]; ring
      · rw [Quaternion.imI_mul, Quaternion.imI_mul]; simp [perpendicular,ak,hr]; ring
      · rw [Quaternion.imJ_mul, Quaternion.imJ_mul]; simp [perpendicular,ak,hr]; ring
      · rw [Quaternion.imK_mul, Quaternion.imK_mul]; simp [perpendicular,ai,aj]; ring

private theorem turn_moves {p q : H} (hr : p.re = q.re) (hn : ‖p‖ = ‖q‖) :
    turn p q * p * (turn p q)⁻¹ = q := by
  have nz : turn p q ≠ 0 := norm_ne_zero_iff.mp (by rw [turn_norm]; norm_num)
  have e : turn p q * p = q * turn p q := by
    simp only [turn, smul_mul_assoc, mul_smul_comm, raw_intertwines hr hn]
  rw [e, mul_assoc, mul_inv_cancel₀ nz, mul_one]

private theorem axis_norm (r θ : ℝ) (hr : 0 ≤ r) : ‖axis r θ‖ = r := by
  have e := Quaternion.normSq_eq_norm_mul_self (axis r θ)
  rw [Quaternion.normSq_def'] at e
  change 0 ^ 2 + (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 + 0 ^ 2 = _ at e
  nlinarith [Real.sin_sq_add_cos_sq θ, congrArg (fun a : ℝ => r^2*a) (Real.sin_sq_add_cos_sq θ),
    norm_nonneg (axis r θ)]

private theorem candidate_norm (p q : H) (t : ℝ) :
    ‖candidate p q t‖ = Real.sqrt (‖p‖^2 + ‖q‖^2 + 2 * ‖p‖ * ‖q‖ * Real.cos t) := by
  have e := Quaternion.normSq_eq_norm_mul_self (candidate p q t)
  rw [Quaternion.normSq_def'] at e
  change (0+0)^2 + (‖p‖ * Real.cos 0 + ‖q‖ * Real.cos t)^2 +
    (‖p‖ * Real.sin 0 + ‖q‖ * Real.sin t)^2 + (0+0)^2 =
    ‖candidate p q t‖ * ‖candidate p q t‖ at e
  simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, zero_add] at e
  have sqn : ‖p‖^2 + ‖q‖^2 + 2 * ‖p‖ * ‖q‖ * Real.cos t = ‖candidate p q t‖^2 := by
    nlinarith [congrArg (fun a : ℝ => ‖q‖^2*a) (Real.sin_sq_add_cos_sq t)]
  rw [sqn, Real.sqrt_sq (norm_nonneg _)]

private theorem re_abs (x : H) : |x.re| ≤ ‖x‖ := by
  have h := Quaternion.normSq_eq_norm_mul_self x
  rw [Quaternion.normSq_def'] at h
  rw [abs_le]
  constructor <;> nlinarith [norm_nonneg x, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]

private theorem real_bracket {C K u : ℝ} (hu : |u| ≤ 1) :
    C + K*u ∈ uIcc (C-K) (C+K) := by
  have hv := abs_le.mp hu
  have u₁ : 0 ≤ 1 + u := by linarith [hv.1]
  have u₂ : 0 ≤ 1 - u := by linarith [hv.2]
  by_cases h : 0 ≤ K
  · exact mem_uIcc_of_le (by nlinarith [mul_nonneg h u₁]) (by nlinarith [mul_nonneg h u₂])
  · rw [uIcc_comm]
    have hk : 0 ≤ -K := by linarith
    exact mem_uIcc_of_le (by nlinarith [mul_nonneg hk u₂]) (by nlinarith [mul_nonneg hk u₁])

private theorem find_angle {p q : H} (hp : p.re = 0) (hq : q.re = 0)
    (np : ‖p‖ ≠ 0) (nq : ‖q‖ ≠ 0) :
    ∃ t ∈ Icc (0 : ℝ) Real.pi, traceAt p q t = (target p q).re := by
  let u : H := (‖p‖⁻¹ • p) * (‖q‖⁻¹ • q)
  have hu : ‖u‖ = 1 := by simp [u,norm_mul,norm_smul,np,nq]
  have absu : |u.re| ≤ 1 := by simpa only [hu] using re_abs u
  have eval : (target p q).re = Real.cos ‖p‖ * Real.cos ‖q‖ +
        (Real.sin ‖p‖ * Real.sin ‖q‖) * u.re := by
    simp [target,spin,u,hp,hq,div_eq_mul_inv]
    ring
  have lo : traceAt p q 0 = Real.cos (‖p‖ + ‖q‖) := by
    unfold traceAt
    rw [Real.cos_zero, mul_one, show ‖p‖^2+‖q‖^2+2*‖p‖*‖q‖ = (‖p‖+‖q‖)^2 by ring,
      Real.sqrt_sq (by positivity)]
  have hi : traceAt p q Real.pi = Real.cos (‖p‖ - ‖q‖) := by
    unfold traceAt
    rw [Real.cos_pi, show ‖p‖^2+‖q‖^2+2*‖p‖*‖q‖ * (-1) = (‖p‖-‖q‖)^2 by ring,
      Real.sqrt_sq_eq_abs, Real.cos_abs]
  have mid : (target p q).re ∈ uIcc (traceAt p q 0) (traceAt p q Real.pi) := by
    rw [lo,hi,Real.cos_add,Real.cos_sub,eval]
    exact real_bracket absu
  have ct : Continuous (traceAt p q) := by unfold traceAt; fun_prop
  obtain ⟨t,ht,he⟩ := intermediate_value_uIcc ct.continuousOn mid
  exact ⟨t,by simpa [uIcc_of_le Real.pi_pos.le] using ht,he⟩

private theorem spin_eq {p : H} (hp : p.re = 0) : spin p = exp p :=
  (Quaternion.exp_of_re_eq_zero p hp).symm

private theorem spin_unit {p : H} (hp : p.re = 0) : ‖spin p‖ = 1 := by
  simp [spin_eq hp, Quaternion.norm_exp,hp]

private theorem spin_re {p : H} (hp : p.re = 0) : (spin p).re = Real.cos ‖p‖ := by
  simp [spin,hp]

private theorem block_identity {p q : H} (hp : p.re = 0) (hq : q.re = 0)
    {t : ℝ} (ht : traceAt p q t = (target p q).re) :
    ‖leftTurn p q t‖ = 1 ∧ ‖rightTurn p q t‖ = 1 ∧
    exp p * exp q = exp (leftTurn p q t * p * (leftTurn p q t)⁻¹ +
      rightTurn p q t * q * (rightTurn p q t)⁻¹) := by
  let x := axis ‖p‖ 0
  let y := axis ‖q‖ t
  let a := turn p x
  let b := turn q y
  let c := turn (spin (x+y)) (target p q)
  have hxy : (x+y).re = 0 := by change (0:ℝ)+0 = 0; ring
  have ha : a*p*a⁻¹ = x := turn_moves (hp.trans (by rfl)) (axis_norm _ _ (norm_nonneg _)).symm
  have hb : b*q*b⁻¹ = y := turn_moves (hq.trans (by rfl)) (axis_norm _ _ (norm_nonneg _)).symm
  have hc : c * spin (x+y) * c⁻¹ = target p q := by
    apply turn_moves
    · rw [spin_re hxy]
      change Real.cos ‖candidate p q t‖ = _
      rw [candidate_norm]
      exact ht
    · rw [spin_unit hxy]
      simp [target,norm_mul,spin_unit hp,spin_unit hq]
  have cn : c ≠ 0 := norm_ne_zero_iff.mp (by change ‖turn _ _‖ ≠ 0; rw [turn_norm]; norm_num)
  refine ⟨by simp [leftTurn,norm_mul,turn_norm], by simp [rightTurn,norm_mul,turn_norm], ?_⟩
  change exp p * exp q = exp ((c*a)*p*(c*a)⁻¹ + (c*b)*q*(c*b)⁻¹)
  have rearr (s z : H) : (c*s)*z*(c*s)⁻¹ = c*(s*z*s⁻¹)*c⁻¹ := by
    simp [mul_inv_rev,mul_assoc]
  let +nondep : NormedAlgebra ℚ H := .restrictScalars ℚ ℝ H
  rw [rearr, rearr, ha, hb, ← add_mul, ← mul_add, exp_conj _ _ cn, ← spin_eq hxy, hc]
  exact (congrArg₂ (· * ·) (spin_eq hp) (spin_eq hq)).symm

end
end OMA.S_mo_218279

open OMA.S_mo_218279 in
theorem OMA.solution : type_of% @OMA.S_mo_218279.main := by
  intro Jx Jy Jz w₁ w₂ hx _ _ e _
  dsimp only
  have nonzero (w : ℝ) : ‖gen e Jx Jy w‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    intro eqn
    have h := congrArg (fun z : H => z.imI) eqn
    change -Jx = 0 at h
    exact hx (by linarith)
  refine ⟨find_angle rfl rfl (nonzero _) (nonzero _), ?_⟩
  intro t ht
  obtain ⟨hu,hv,he⟩ := block_identity rfl rfl ht
  refine ⟨hu,hv,Prod.ext ?_ he⟩
  change Complex.exp _ * Complex.exp _ = Complex.exp _
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
