import OMAStatements.S_mo_147419
import Mathlib

-- Proof of mo-147419: E[(D^H T D)^k] entrywise via walk expansion and E|z|^(2m) = m! v^m (polar coordinates).

namespace P6M147419

open MeasureTheory ProbabilityTheory Real

theorem radial (s : ℝ) (hs : 0 < s) (m : ℕ) :
    ∫ p in polarCoord.target, p.1 • ((2 * π * s)⁻¹ * (p.1 ^ 2) ^ m * rexp (-(p.1 ^ 2) / (2 * s)))
      = (m.factorial : ℝ) * (2 * s) ^ m := by
  have hcongr : ∀ p ∈ polarCoord.target,
      p.1 • ((2 * π * s)⁻¹ * (p.1 ^ 2) ^ m * rexp (-(p.1 ^ 2) / (2 * s)))
        = (2 * π * s)⁻¹ * (p.1 ^ ((2 * m + 1 : ℕ) : ℝ) * rexp (-(1 / (2 * s)) * p.1 ^ (2 : ℝ))) := by
    intro p hp
    have h1 : 0 < p.1 := hp.1
    rw [Real.rpow_natCast, Real.rpow_two]
    simp only [smul_eq_mul]
    have : -(p.1 ^ 2) / (2 * s) = -(1 / (2 * s)) * p.1 ^ 2 := by ring
    rw [this, ← pow_mul, pow_succ]
    ring
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hcongr]
  rw [integral_const_mul]
  rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hprod := integral_prod_mul (μ := volume.restrict (Set.Ioi (0:ℝ)))
    (ν := volume.restrict (Set.Ioo (-π) π))
    (fun r : ℝ => r ^ ((2 * m + 1 : ℕ) : ℝ) * rexp (-(1 / (2 * s)) * r ^ (2 : ℝ)))
    (fun _ : ℝ => (1 : ℝ))
  simp only [mul_one] at hprod
  rw [hprod]
  rw [integral_rpow_mul_exp_neg_mul_rpow (by norm_num)
    (by have := (Nat.cast_nonneg (α := ℝ) (2 * m + 1)); linarith) (by positivity)]
  have hvol : (∫ _ in Set.Ioo (-π) π, (1 : ℝ)) = 2 * π := by
    simp [Measure.real_def, Real.volume_Ioo, Real.pi_pos.le]
    ring
  rw [hvol]
  have hq : (((2 * m + 1 : ℕ) : ℝ) + 1) / 2 = (m : ℝ) + 1 := by push_cast; ring
  rw [hq, Real.Gamma_nat_eq_factorial]
  have hb : (1 / (2 * s)) ^ (-((m : ℝ) + 1)) = (2 * s) ^ (m + 1) := by
    rw [Real.rpow_neg (by positivity), one_div, Real.inv_rpow (by positivity), inv_inv,
      show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hb' : (1 / (2 * s)) ^ (-(((2 * m + 1 : ℕ) : ℝ) + 1) / 2) = (2 * s) ^ (m + 1) := by
    rw [neg_div, hq]; exact hb
  rw [hb']
  rw [pow_succ]
  field_simp

theorem moment2 (s : NNReal) (hs : s ≠ 0) (m : ℕ) :
    ∫ p : ℝ × ℝ, (p.1 ^ 2 + p.2 ^ 2) ^ m ∂((gaussianReal 0 s).prod (gaussianReal 0 s))
      = (m.factorial : ℝ) * (2 * (s : ℝ)) ^ m := by
  have hs' : (0 : ℝ) < s := lt_of_le_of_ne s.2 (fun h => hs (NNReal.coe_eq_zero.1 h.symm))
  rw [gaussianReal_of_var_ne_zero 0 hs,
    prod_withDensity (measurable_gaussianPDF 0 s) (measurable_gaussianPDF 0 s),
    ← Measure.volume_eq_prod]
  have hmeas : Measurable (fun z : ℝ × ℝ => gaussianPDF 0 s z.1 * gaussianPDF 0 s z.2) :=
    ((measurable_gaussianPDF 0 s).comp measurable_fst).mul
      ((measurable_gaussianPDF 0 s).comp measurable_snd)
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
    (ae_of_all _ (fun z => ENNReal.mul_lt_top gaussianPDF_lt_top gaussianPDF_lt_top))]
  rw [← integral_comp_polarCoord_symm, ← radial (s : ℝ) hs' m]
  refine setIntegral_congr_fun polarCoord.open_target.measurableSet (fun p _ => ?_)
  simp only [polarCoord_symm_apply, ENNReal.toReal_mul, toReal_gaussianPDF, gaussianPDFReal,
    sub_zero, smul_eq_mul]
  have hc : (p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2 = p.1 ^ 2 := by
    nlinarith [sin_sq_add_cos_sq p.2]
  rw [hc]
  have hsq : (√(2 * π * (s : ℝ)))⁻¹ * (√(2 * π * (s : ℝ)))⁻¹ = (2 * π * (s : ℝ))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  have he : rexp (-(p.1 * cos p.2) ^ 2 / (2 * (s : ℝ))) * rexp (-(p.1 * sin p.2) ^ 2 / (2 * (s : ℝ)))
      = rexp (-(p.1 ^ 2) / (2 * (s : ℝ))) := by
    rw [← Real.exp_add, ← hc]
    congr 1
    ring
  calc p.1 * ((√(2 * π * ↑s))⁻¹ * rexp (-(p.1 * cos p.2) ^ 2 / (2 * ↑s)) *
        ((√(2 * π * ↑s))⁻¹ * rexp (-(p.1 * sin p.2) ^ 2 / (2 * ↑s))) * (p.1 ^ 2) ^ m)
      = p.1 * (((√(2 * π * (s : ℝ)))⁻¹ * (√(2 * π * (s : ℝ)))⁻¹) *
        (rexp (-(p.1 * cos p.2) ^ 2 / (2 * (s : ℝ))) * rexp (-(p.1 * sin p.2) ^ 2 / (2 * (s : ℝ))))
        * (p.1 ^ 2) ^ m) := by ring
    _ = _ := by rw [hsq, he]; ring


theorem moment_all (s : NNReal) (m : ℕ) :
    ∫ p : ℝ × ℝ, (p.1 ^ 2 + p.2 ^ 2) ^ m ∂((gaussianReal 0 s).prod (gaussianReal 0 s))
      = (m.factorial : ℝ) * (2 * (s : ℝ)) ^ m := by
  by_cases hs : s = 0
  · subst hs
    rw [gaussianReal_zero_var, Measure.dirac_prod_dirac, integral_dirac]
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp
    · simp [zero_pow (Nat.pos_iff_ne_zero.1 h)]
  · exact moment2 s hs m

theorem integrable_block (s : NNReal) (m : ℕ) :
    Integrable (fun p : ℝ × ℝ => (p.1 ^ 2 + p.2 ^ 2) ^ m)
      ((gaussianReal 0 s).prod (gaussianReal 0 s)) := by
  by_cases hs : s = 0
  · subst hs
    rw [gaussianReal_zero_var, Measure.dirac_prod_dirac]
    exact integrable_dirac (by simp)
  · apply Integrable.of_integral_ne_zero
    rw [moment2 s hs m]
    have hs' : (0 : ℝ) < s := lt_of_le_of_ne s.2 (fun h => hs (NNReal.coe_eq_zero.1 h.symm))
    positivity

def blockMap (d : ℕ) : (Fin d → ℝ × ℝ) → (Fin d × Fin 2 → ℝ) :=
  fun w p => if p.2 = 0 then (w p.1).1 else (w p.1).2

theorem measurable_blockMap (d : ℕ) : Measurable (blockMap d) := by
  apply measurable_pi_lambda
  intro p
  by_cases h : p.2 = 0
  · simp only [blockMap, h, if_true]
    exact measurable_fst.comp (measurable_pi_apply _)
  · simp only [blockMap, h, if_false]
    exact measurable_snd.comp (measurable_pi_apply _)

theorem map_blockMap (d : ℕ) (s : NNReal) :
    (Measure.pi (fun _ : Fin d => (gaussianReal 0 s).prod (gaussianReal 0 s))).map (blockMap d)
      = Measure.pi (fun _ : Fin d × Fin 2 => gaussianReal 0 s) := by
  symm
  apply Measure.pi_eq
  intro S hS
  rw [Measure.map_apply (measurable_blockMap d) (MeasurableSet.univ_pi hS)]
  have : blockMap d ⁻¹' (Set.univ.pi S) = Set.univ.pi (fun l => S (l, 0) ×ˢ S (l, 1)) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, blockMap, Prod.forall,
      Fin.forall_fin_two]
    simp
  rw [this, Measure.pi_pi]
  simp only [Measure.prod_prod]
  rw [Fintype.prod_prod_type]
  simp [Fin.prod_univ_two]

theorem block_integral (d : ℕ) (v : NNReal) (mm : Fin d → ℕ) :
    ∫ x, (∏ l, (x (l, 0) ^ 2 + x (l, 1) ^ 2) ^ mm l) ∂(OMA.S_mo_147419.sampleMeasure d v)
      = ∏ l, ((mm l).factorial * (v : ℝ) ^ mm l) := by
  unfold OMA.S_mo_147419.sampleMeasure
  rw [← map_blockMap d (v / 2), integral_map (measurable_blockMap d).aemeasurable
    (by fun_prop)]
  have : ∀ w : Fin d → ℝ × ℝ, (∏ l, (blockMap d w (l, 0) ^ 2 + blockMap d w (l, 1) ^ 2) ^ mm l)
      = ∏ l, ((fun l (p : ℝ × ℝ) => (p.1 ^ 2 + p.2 ^ 2) ^ mm l) l (w l)) := by
    intro w
    simp [blockMap]
  simp_rw [this]
  have h := integral_fintype_prod_eq_prod (f := fun l (p : ℝ × ℝ) => (p.1 ^ 2 + p.2 ^ 2) ^ mm l)
    (μ := fun _ : Fin d => (gaussianReal 0 (v / 2)).prod (gaussianReal 0 (v / 2)))
  try simp only at h
  rw [h]
  refine Finset.prod_congr rfl (fun l _ => ?_)
  rw [moment_all]
  congr 2
  push_cast
  ring

theorem block_integrable (d : ℕ) (v : NNReal) (mm : Fin d → ℕ) :
    Integrable (fun x => (∏ l, (x (l, 0) ^ 2 + x (l, 1) ^ 2) ^ mm l))
      (OMA.S_mo_147419.sampleMeasure d v) := by
  unfold OMA.S_mo_147419.sampleMeasure
  rw [← map_blockMap d (v / 2), integrable_map_measure (by fun_prop)
    (measurable_blockMap d).aemeasurable]
  have : (fun x : Fin d × Fin 2 → ℝ => (∏ l, (x (l, 0) ^ 2 + x (l, 1) ^ 2) ^ mm l)) ∘ blockMap d
      = fun w => ∏ l, ((fun l (p : ℝ × ℝ) => (p.1 ^ 2 + p.2 ^ 2) ^ mm l) l (w l)) := by
    ext w
    simp [blockMap]
  rw [this]
  exact Integrable.fintype_prod (fun l => integrable_block (v / 2) (mm l))

theorem pow_walk {R : Type*} [CommSemiring R] {d : ℕ} (M : Matrix (Fin d) (Fin d) R) (k : ℕ)
    (i j : Fin d) :
    (M ^ k) i j = ∑ a : Fin (k + 1) → Fin d,
      if a 0 = i ∧ a (Fin.last k) = j then ∏ t : Fin k, M (a t.castSucc) (a t.succ) else 0 := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    rw [← (Equiv.funUnique (Fin 1) (Fin d)).symm.sum_comp]
    by_cases h : i = j
    · subst h; simp [Fin.last]
    · rw [if_neg h]; symm
      apply Finset.sum_eq_zero
      intro x _
      rw [if_neg]
      rintro ⟨h1, h2⟩
      apply h
      simp [Fin.last] at h1 h2
      rw [← h1, ← h2]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih]
    rw [← (Fin.snocEquiv (fun _ : Fin (k + 2) => Fin d)).sum_comp, Fintype.sum_prod_type]
    have hP : ∀ (b : Fin (k + 1) → Fin d) (l : Fin d),
        (∏ t : Fin (k + 1), M (Fin.snoc (α := fun _ : Fin (k + 2) => Fin d) b l t.castSucc)
          (Fin.snoc (α := fun _ : Fin (k + 2) => Fin d) b l t.succ))
        = (∏ t : Fin k, M (b t.castSucc) (b t.succ)) * M (b (Fin.last k)) l := by
      intro b l
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl (fun t _ => ?_)
        simp only [Fin.snoc_castSucc]
        rw [← Fin.castSucc_fin_succ, Fin.snoc_castSucc]
      · simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
    have h0 : ∀ (b : Fin (k + 1) → Fin d) (l : Fin d),
        Fin.snoc (α := fun _ : Fin (k + 2) => Fin d) b l 0 = b 0 := by
      intro b l
      have := Fin.snoc_castSucc (α := fun _ => Fin d) l b 0
      simpa using this
    simp only [Fin.snocEquiv_apply, Fin.snoc_last, h0]
    simp only [hP]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    by_cases hb : b 0 = i
    · simp [hb]
    · simp [hb]


theorem shift_prod {k : ℕ} (f : Fin (k + 1) → ℂ) (h : f 0 = f (Fin.last k)) :
    (∏ t : Fin k, f t.succ) = ∏ t : Fin k, f t.castSucc := by
  have h1 := Fin.prod_univ_succ f
  have h2 := Fin.prod_univ_castSucc f
  by_cases h0 : f 0 = 0
  · cases k with
    | zero => simp
    | succ n =>
      rw [Finset.prod_eq_zero (Finset.mem_univ (Fin.last n)) (by rw [Fin.succ_last, ← h, h0]),
        Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (n + 1))) (by simpa using h0)]
  · rw [← h] at h2
    have := h1.symm.trans h2
    rw [mul_comm (∏ t : Fin k, f t.castSucc)] at this
    exact mul_left_cancel₀ h0 this

theorem prod_fiber {k d : ℕ} (a : Fin (k + 1) → Fin d) (g : Fin d → ℝ) :
    (∏ t : Fin k, g (a t.castSucc))
      = ∏ l, g l ^ (Finset.univ.filter (fun t : Fin k => a t.castSucc = l)).card := by
  rw [← Finset.prod_fiberwise Finset.univ (fun t : Fin k => a t.castSucc)
    (fun t => g (a t.castSucc))]
  refine Finset.prod_congr rfl (fun l _ => ?_)
  rw [Finset.prod_congr rfl (fun t ht => by rw [(Finset.mem_filter.1 ht).2]), Finset.prod_const]

theorem z_eq (d : ℕ) (x : OMA.S_mo_147419.Samples d) (l : Fin d) :
    OMA.S_mo_147419.z d x l = (x (l, 0) : ℂ) + (x (l, 1) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [OMA.S_mo_147419.z]

theorem closed_walk_prod (d k : ℕ) (T : Matrix (Fin d) (Fin d) ℂ) (x : OMA.S_mo_147419.Samples d)
    (a : Fin (k + 1) → Fin d) (ha : a 0 = a (Fin.last k)) :
    (∏ t : Fin k, OMA.S_mo_147419.scaled d T x (a t.castSucc) (a t.succ))
      = (∏ t : Fin k, T (a t.castSucc) (a t.succ)) *
        ((∏ l, (x (l, 0) ^ 2 + x (l, 1) ^ 2) ^
          (Finset.univ.filter (fun t : Fin k => a t.castSucc = l)).card : ℝ) : ℂ) := by
  set zz := OMA.S_mo_147419.z d x with hzz
  have e1 : (∏ t : Fin k, OMA.S_mo_147419.scaled d T x (a t.castSucc) (a t.succ))
      = (∏ t : Fin k, T (a t.castSucc) (a t.succ)) *
        ((∏ t : Fin k, star (zz (a t.castSucc))) * ∏ t : Fin k, zz (a t.succ)) := by
    simp only [OMA.S_mo_147419.scaled, Finset.prod_mul_distrib]
    ring
  rw [e1, shift_prod (fun t => zz (a t)) (by simp [ha]), ← Finset.prod_mul_distrib]
  congr 1
  rw [Complex.ofReal_prod]
  have e2 : ∀ t : Fin k, star (zz (a t.castSucc)) * zz (a t.castSucc)
      = ((fun l => x (l, 0) ^ 2 + x (l, 1) ^ 2) (a t.castSucc) : ℝ) := by
    intro t
    rw [show star (zz (a t.castSucc)) = (starRingEnd ℂ) (zz (a t.castSucc)) from rfl,
      ← Complex.normSq_eq_conj_mul_self]
    simp [hzz, OMA.S_mo_147419.z, Complex.normSq_mk, sq]
  simp_rw [e2]
  rw [← Complex.ofReal_prod, prod_fiber a (fun l => x (l, 0) ^ 2 + x (l, 1) ^ 2)]
  push_cast
  rfl

theorem conj_pow {d : ℕ} (D M : Matrix (Fin d) (Fin d) ℂ) (hD : D * D = 1) (k : ℕ) :
    (D * M * D) ^ k = D * M ^ k * D := by
  induction k with
  | zero => simp [hD]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc D * M ^ k * D * (D * M * D) = D * M ^ k * (D * D) * M * D := by
          simp only [Matrix.mul_assoc]
      _ = D * (M ^ k * M) * D := by rw [hD]; simp only [Matrix.mul_one, Matrix.mul_assoc]

theorem continuous_entry (d k : ℕ) (T : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    Continuous (fun x : OMA.S_mo_147419.Samples d =>
      ((OMA.S_mo_147419.scaled d T x) ^ k) i j) := by
  have hz : ∀ l, Continuous (fun x : OMA.S_mo_147419.Samples d => OMA.S_mo_147419.z d x l) := by
    intro l
    simp_rw [z_eq]
    fun_prop
  have hs : Continuous (fun x : OMA.S_mo_147419.Samples d => OMA.S_mo_147419.scaled d T x) := by
    apply continuous_pi; intro a
    apply continuous_pi; intro b
    simp only [OMA.S_mo_147419.scaled]
    exact ((continuous_star.comp (hz a)).mul continuous_const).mul (hz b)
  exact (continuous_apply j).comp ((continuous_apply i).comp (hs.pow k))

theorem offdiag (d k : ℕ) (T : Matrix (Fin d) (Fin d) ℂ) (v : NNReal) (i j : Fin d)
    (hij : i ≠ j) :
    MeasureTheory.integral (OMA.S_mo_147419.sampleMeasure d v)
      (fun x => ((OMA.S_mo_147419.scaled d T x) ^ k) i j) = 0 := by
  classical
  let f : Fin d × Fin 2 → ℝ → ℝ := fun p => if p.1 = j then (fun y : ℝ => -y) else id
  let σ : OMA.S_mo_147419.Samples d → OMA.S_mo_147419.Samples d := fun a p => f p (a p)
  have hneg : MeasurePreserving (fun y : ℝ => -y) (gaussianReal 0 (v / 2)) (gaussianReal 0 (v / 2)) :=
    ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩
  have hpi : MeasurePreserving σ (OMA.S_mo_147419.sampleMeasure d v)
      (OMA.S_mo_147419.sampleMeasure d v) := by
    apply measurePreserving_pi
    intro p
    by_cases hp : p.1 = j
    · simp only [f, hp, if_true]; exact hneg
    · simp only [f, hp, if_false]; exact MeasurePreserving.id _
  set F := fun x : OMA.S_mo_147419.Samples d => ((OMA.S_mo_147419.scaled d T x) ^ k) i j with hF
  have hcont := continuous_entry d k T i j
  have hmap : MeasureTheory.integral (OMA.S_mo_147419.sampleMeasure d v) F
      = MeasureTheory.integral (OMA.S_mo_147419.sampleMeasure d v) (fun x => F (σ x)) := by
    conv_lhs => rw [← hpi.map_eq]
    rw [integral_map hpi.measurable.aemeasurable hcont.aestronglyMeasurable]
  let ε : Fin d → ℂ := fun l => if l = j then -1 else 1
  have hD : Matrix.diagonal ε * Matrix.diagonal ε = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext l; simp only [ε]; split_ifs <;> simp
  have hsc : ∀ x, OMA.S_mo_147419.scaled d T (σ x)
      = Matrix.diagonal ε * OMA.S_mo_147419.scaled d T x * Matrix.diagonal ε := by
    intro x
    ext a b
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, OMA.S_mo_147419.scaled, ε]
    have hza : ∀ l, OMA.S_mo_147419.z d (σ x) l
        = (if l = j then -1 else 1) * OMA.S_mo_147419.z d x l := by
      intro l
      by_cases hl : l = j
      · simp only [hl, if_true]
        apply Complex.ext <;> simp [OMA.S_mo_147419.z, σ, f]
      · simp only [hl, if_false, one_mul]
        apply Complex.ext <;> simp [OMA.S_mo_147419.z, σ, f, hl]
    rw [hza a, hza b]
    split_ifs <;> simp <;> ring
  have hFσ : ∀ x, F (σ x) = - F x := by
    intro x
    simp only [hF, hsc x]
    rw [conj_pow _ _ hD k]
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, ε, if_neg hij]
    simp
  simp_rw [hFσ, integral_neg] at hmap
  have := hmap
  rw [eq_neg_iff_add_eq_zero, ← two_mul] at this
  exact (mul_eq_zero.1 this).resolve_left two_ne_zero

theorem diag (d k : ℕ) (T : Matrix (Fin d) (Fin d) ℂ) (v : NNReal) (i : Fin d) :
    MeasureTheory.integral (OMA.S_mo_147419.sampleMeasure d v)
      (fun x => ((OMA.S_mo_147419.scaled d T x) ^ k) i i)
      = OMA.S_mo_147419.closedWalkMoment d k T v i := by
  classical
  simp_rw [pow_walk]
  simp_rw [← Finset.sum_filter]
  have hterm : ∀ a ∈ Finset.univ.filter (fun a : Fin (k + 1) → Fin d => a 0 = i ∧ a (Fin.last k) = i),
      ∀ x : OMA.S_mo_147419.Samples d,
      (∏ t : Fin k, OMA.S_mo_147419.scaled d T x (a t.castSucc) (a t.succ))
        = (∏ t : Fin k, T (a t.castSucc) (a t.succ)) *
          ((∏ l, (x (l, 0) ^ 2 + x (l, 1) ^ 2) ^
            (Finset.univ.filter (fun t : Fin k => a t.castSucc = l)).card : ℝ) : ℂ) := by
    intro a ha x
    have ha' := (Finset.mem_filter.1 ha).2
    exact closed_walk_prod d k T x a (ha'.1.trans ha'.2.symm)
  rw [integral_finset_sum]
  · unfold OMA.S_mo_147419.closedWalkMoment
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    have hval : ∫ x, ((∏ l, (x (l, 0) ^ 2 + x (l, 1) ^ 2) ^
          (Finset.univ.filter (fun t : Fin k => a t.castSucc = l)).card : ℝ) : ℂ)
          ∂(OMA.S_mo_147419.sampleMeasure d v)
        = ((∏ l, (((Finset.univ.filter (fun t : Fin k => a t.castSucc = l)).card).factorial *
            (v : ℝ) ^ (Finset.univ.filter (fun t : Fin k => a t.castSucc = l)).card) : ℝ) : ℂ) := by
      rw [integral_complex_ofReal, block_integral]
    rw [integral_congr_ae (ae_of_all _ (hterm a ha)), integral_const_mul]
    simp only [hval]
    have hsum : (∑ l, (Finset.univ.filter (fun t : Fin k => a t.castSucc = l)).card) = k := by
      rw [← Finset.card_eq_sum_card_fiberwise (fun t _ => Finset.mem_univ _)]
      simp
    push_cast
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
    ring
  · intro a ha
    simp_rw [hterm a ha]
    exact ((block_integrable d v _).ofReal).const_mul _

end P6M147419

theorem OMA.solution : type_of% @OMA.S_mo_147419.main := by
  intro d k T v i j
  split_ifs with hij
  · subst hij; exact P6M147419.diag d k T v i
  · exact P6M147419.offdiag d k T v i j hij
