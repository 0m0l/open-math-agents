import OMAStatements.S_mo_440556

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace Mo440556

open OMA.S_mo_440556

noncomputable def sq (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2 ^ 2

def cc (i : Fin 2) (p : ℝ × ℝ) : ℝ := if i = 0 then p.1 else p.2

noncomputable def U (p : ℝ × ℝ) : ℝ := sq p ^ (1 / 4 : ℝ) - 1

noncomputable def G (i : Fin 2) (p : ℝ × ℝ) : ℝ := 1 / 2 * sq p ^ (-(3 / 4) : ℝ) * cc i p

noncomputable def H (i j : Fin 2) (p : ℝ × ℝ) : ℝ :=
  1 / 2 * sq p ^ (-(3 / 4) : ℝ) * (if i = j then 1 else 0) -
    3 / 4 * sq p ^ (-(7 / 4) : ℝ) * cc i p * cc j p

noncomputable def A (p : ℝ × ℝ) (i j : Fin 2) : ℝ :=
  (if i = j then 1 else 0) + cc i p * cc j p / sq p

lemma continuous_sq : Continuous sq := by unfold sq; fun_prop

lemma sq_nonneg' (p : ℝ × ℝ) : 0 ≤ sq p := by unfold sq; positivity

lemma sq_pos {p : ℝ × ℝ} (hp : p ≠ 0) : 0 < sq p := by
  rcases (sq_nonneg' p).lt_or_eq with h | h
  · exact h
  · exfalso
    unfold sq at h
    have h1 : p.1 ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg p.2]) (sq_nonneg _)
    have h2 : p.2 ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg p.1]) (sq_nonneg _)
    exact hp (Prod.ext (pow_eq_zero_iff (by norm_num) |>.1 h1)
      (pow_eq_zero_iff (by norm_num) |>.1 h2))

lemma measurableSet_unitDisk : MeasurableSet unitDisk :=
  measurableSet_lt (by fun_prop) measurable_const

lemma hasFDerivAt_sq (p : ℝ × ℝ) :
    HasFDerivAt sq ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2).add
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 2)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp

lemma hasFDerivAt_sq_rpow (c : ℝ) {p : ℝ × ℝ} (hp : p ≠ 0) :
    HasFDerivAt (fun q => sq q ^ c)
      ((c * sq p ^ (c - 1) * (2 * p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (c * sq p ^ (c - 1) * (2 * p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h := (hasFDerivAt_sq p).rpow_const (p := c) (Or.inl (sq_pos hp).ne')
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp; ring

lemma hasFDerivAt_U {p : ℝ × ℝ} (hp : p ≠ 0) :
    HasFDerivAt U (G 0 p • ContinuousLinearMap.fst ℝ ℝ ℝ +
      G 1 p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h := (hasFDerivAt_sq_rpow (1 / 4) hp).sub_const 1
  have e : (1 / 4 : ℝ) - 1 = -(3 / 4) := by norm_num
  show HasFDerivAt (fun q => sq q ^ (1 / 4 : ℝ) - 1) _ p
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [G, cc, e]; ring

lemma cc_zero : cc 0 = Prod.fst := by funext q; simp [cc]
lemma cc_one : cc 1 = Prod.snd := by funext q; simp [cc]

lemma hasFDerivAt_G (i : Fin 2) {p : ℝ × ℝ} (hp : p ≠ 0) :
    HasFDerivAt (G i) (H i 0 p • ContinuousLinearMap.fst ℝ ℝ ℝ +
      H i 1 p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have e : (-(3 / 4) : ℝ) - 1 = -(7 / 4) := by norm_num
  have hr := (hasFDerivAt_sq_rpow (-(3 / 4)) hp).const_mul (1 / 2 : ℝ)
  fin_cases i
  · have h := hr.mul (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
    show HasFDerivAt (fun q => 1 / 2 * sq q ^ (-(3 / 4) : ℝ) * cc 0 q) _ p
    rw [cc_zero]
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [H, cc, e]; ring
  · have h := hr.mul (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
    show HasFDerivAt (fun q => 1 / 2 * sq q ^ (-(3 / 4) : ℝ) * cc 1 q) _ p
    rw [cc_one]
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [H, cc, e]; ring

lemma slice_fst {F F0 F1 : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (h : HasFDerivAt F (F0 p • ContinuousLinearMap.fst ℝ ℝ ℝ +
      F1 p • ContinuousLinearMap.snd ℝ ℝ ℝ) p) :
    HasDerivAt (fun t => F (t, p.2)) (F0 p) p.1 := by
  obtain ⟨a, b⟩ := p
  have h2 : HasDerivAt (fun t : ℝ => ((t, b) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) a :=
    (hasDerivAt_id' a).prodMk (hasDerivAt_const a b)
  exact (h.comp_hasDerivAt a h2).congr_deriv (by simp)

lemma slice_snd {F F0 F1 : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (h : HasFDerivAt F (F0 p • ContinuousLinearMap.fst ℝ ℝ ℝ +
      F1 p • ContinuousLinearMap.snd ℝ ℝ ℝ) p) :
    HasDerivAt (fun t => F (p.1, t)) (F1 p) p.2 := by
  obtain ⟨a, b⟩ := p
  have h2 : HasDerivAt (fun t : ℝ => ((a, t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) b :=
    (hasDerivAt_const b a).prodMk (hasDerivAt_id' b)
  exact (h.comp_hasDerivAt b h2).congr_deriv (by simp)

lemma fderiv_apply_coordVec {F F0 F1 : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (h : HasFDerivAt F (F0 p • ContinuousLinearMap.fst ℝ ℝ ℝ +
      F1 p • ContinuousLinearMap.snd ℝ ℝ ℝ) p) (i : Fin 2) :
    fderiv ℝ F p (coordVec i) = (if i = 0 then F0 p else F1 p) := by
  rw [h.fderiv]
  fin_cases i <;> simp [coordVec]

/-! ### The equation -/

lemma pde {p : ℝ × ℝ} (hp : p ≠ 0) : ∑ i : Fin 2, ∑ j : Fin 2, A p i j * H i j p = 0 := by
  have hs := sq_pos hp
  have e : sq p ^ (-(7 / 4) : ℝ) = sq p ^ (-(3 / 4) : ℝ) / sq p := by
    rw [show (-(7 / 4) : ℝ) = -(3 / 4) - 1 by norm_num, Real.rpow_sub hs, Real.rpow_one]
  simp only [Fin.sum_univ_two, A, H, cc, e]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, if_false]
  have hsq : sq p = p.1 ^ 2 + p.2 ^ 2 := rfl
  field_simp
  rw [hsq]
  ring

/-! ### Ellipticity -/

lemma elliptic (x : ℝ × ℝ) :
    (∀ i j : Fin 2, A x i j = A x j i) ∧
    ∀ ξ : Fin 2 → ℝ,
      1 * ∑ i : Fin 2, ξ i ^ 2 ≤ ∑ i : Fin 2, ∑ j : Fin 2, A x i j * ξ i * ξ j ∧
      ∑ i : Fin 2, ∑ j : Fin 2, A x i j * ξ i * ξ j ≤ 2 * ∑ i : Fin 2, ξ i ^ 2 := by
  refine ⟨fun i j => ?_, fun ξ => ?_⟩
  · simp only [A]
    rw [mul_comm (cc i x)]
    by_cases hij : i = j
    · subst hij; rfl
    · rw [if_neg hij, if_neg (Ne.symm hij)]
  · have hq : ∑ i : Fin 2, ∑ j : Fin 2, A x i j * ξ i * ξ j =
        (ξ 0 ^ 2 + ξ 1 ^ 2) + (x.1 * ξ 0 + x.2 * ξ 1) ^ 2 / sq x := by
      simp only [Fin.sum_univ_two, A, cc]
      simp only [Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, if_false]
      ring
    rw [hq]
    simp only [Fin.sum_univ_two]
    have hn : 0 ≤ (x.1 * ξ 0 + x.2 * ξ 1) ^ 2 / sq x := div_nonneg (sq_nonneg _) (sq_nonneg' x)
    have hle : (x.1 * ξ 0 + x.2 * ξ 1) ^ 2 / sq x ≤ ξ 0 ^ 2 + ξ 1 ^ 2 := by
      rcases (sq_nonneg' x).lt_or_eq with hs | hs
      · rw [div_le_iff₀ hs]
        unfold sq
        nlinarith [sq_nonneg (x.1 * ξ 1 - x.2 * ξ 0)]
      · rw [← hs, div_zero]; positivity
    constructor <;> linarith

/-! ### Integrability of negative powers of |x| on the disk -/

lemma mem_disk_norm_le {p : ℝ × ℝ} (hp : p ∈ unitDisk) : ‖p‖ ≤ 1 := by
  simp only [unitDisk, mem_setOf_eq] at hp
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  refine max_le ?_ ?_
  · exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg p.2])
  · exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg p.1])

lemma norm_sq_le_sq (p : ℝ × ℝ) : ‖p‖ ^ 2 ≤ sq p := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  unfold sq
  rcases le_total |p.1| |p.2| with h | h
  · rw [max_eq_right h, sq_abs]; nlinarith [sq_nonneg p.1]
  · rw [max_eq_left h, sq_abs]; nlinarith [sq_nonneg p.2]

lemma integrableOn_sq_rpow {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    IntegrableOn (fun p => sq p ^ (-β)) unitDisk := by
  set f : ℝ → ℝ := fun y => if y ≤ 1 then y ^ (-(2 * β)) else 0 with hf
  have hrad : Integrable (fun p : ℝ × ℝ => f ‖p‖) := by
    rw [integrable_fun_norm_addHaar volume]
    have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
    rw [hdim]
    have h1 : IntegrableOn (fun y : ℝ => y ^ (2 - 1) • f y) (Ioc 0 1) := by
      have hi : IntegrableOn (fun y : ℝ => y ^ (1 - 2 * β)) (Ioc 0 1) :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith)).1
      refine hi.congr_fun (fun y hy => ?_) measurableSet_Ioc
      simp only [hf, if_pos hy.2, smul_eq_mul]
      norm_num
      rw [Real.rpow_sub hy.1, Real.rpow_one, Real.rpow_neg hy.1.le]
      field_simp
    have h2 : IntegrableOn (fun y : ℝ => y ^ (2 - 1) • f y) (Ioi 1) := by
      refine (integrableOn_zero (s := Ioi (1 : ℝ)) (μ := volume)).congr_fun
        (fun y hy => ?_) measurableSet_Ioi
      simp only [hf, if_neg (not_le.2 (show (1 : ℝ) < y from hy)), smul_zero]
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact h1.union h2
  have hmeas : AEStronglyMeasurable (fun p => sq p ^ (-β)) (volume.restrict unitDisk) :=
    (continuous_sq.measurable.pow_const _).aestronglyMeasurable
  refine Integrable.mono' hrad.integrableOn hmeas ?_
  refine (ae_restrict_iff' measurableSet_unitDisk).2 (Eventually.of_forall fun p hp => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (sq_nonneg' p) _)]
  simp only [hf, if_pos (mem_disk_norm_le hp)]
  by_cases h0 : p = 0
  · subst h0
    simp [sq, Real.zero_rpow (by linarith : -β ≠ 0), Real.zero_rpow (by linarith : -(2 * β) ≠ 0)]
  · have hn : 0 < ‖p‖ := norm_pos_iff.2 h0
    have hn2 : 0 < ‖p‖ ^ 2 := by positivity
    calc sq p ^ (-β) ≤ (‖p‖ ^ 2) ^ (-β) :=
          Real.rpow_le_rpow_of_nonpos hn2 (norm_sq_le_sq p) (by linarith)
      _ = ‖p‖ ^ (-(2 * β)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; norm_num

/-! ### Pointwise bounds -/

lemma abs_cc_le (i : Fin 2) (p : ℝ × ℝ) : |cc i p| ≤ sq p ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  apply Real.abs_le_sqrt
  fin_cases i <;> simp [cc, sq] <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]

lemma abs_cc_mul_le (i j : Fin 2) (p : ℝ × ℝ) : |cc i p * cc j p| ≤ sq p := by
  rw [abs_mul]
  fin_cases i <;> fin_cases j <;> simp [cc, sq] <;>
    nlinarith [sq_abs p.1, sq_abs p.2, sq_nonneg (|p.1| - |p.2|), abs_nonneg p.1, abs_nonneg p.2]

lemma G_bound (i : Fin 2) (p : ℝ × ℝ) : |G i p| ≤ 1 / 2 * sq p ^ (-(1 / 4) : ℝ) := by
  by_cases h0 : p = 0
  · subst h0; simp [G, sq, cc, Real.zero_rpow (by norm_num : (-(3 / 4) : ℝ) ≠ 0),
      Real.zero_rpow (by norm_num : (-(1 / 4) : ℝ) ≠ 0)]
  · have hs := sq_pos h0
    rw [G, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_nonneg (Real.rpow_nonneg hs.le _), mul_assoc]
    gcongr
    calc sq p ^ (-(3 / 4) : ℝ) * |cc i p| ≤ sq p ^ (-(3 / 4) : ℝ) * sq p ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left (abs_cc_le i p) (Real.rpow_nonneg hs.le _)
      _ = sq p ^ (-(1 / 4) : ℝ) := by rw [← Real.rpow_add hs]; norm_num

lemma G_sq_bound (i : Fin 2) (p : ℝ × ℝ) : G i p ^ 2 ≤ 1 / 4 * sq p ^ (-(1 / 2) : ℝ) := by
  have h := G_bound i p
  have h2 : G i p ^ 2 ≤ (1 / 2 * sq p ^ (-(1 / 4) : ℝ)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  refine h2.trans (le_of_eq ?_)
  rw [mul_pow, ← Real.rpow_natCast (sq p ^ (-(1 / 4) : ℝ)) 2, ← Real.rpow_mul (sq_nonneg' p)]
  norm_num

lemma H_bound (i j : Fin 2) (p : ℝ × ℝ) : |H i j p| ≤ 5 / 4 * sq p ^ (-(3 / 4) : ℝ) := by
  by_cases h0 : p = 0
  · subst h0; simp [H, sq, cc, Real.zero_rpow (by norm_num : (-(3 / 4) : ℝ) ≠ 0),
      Real.zero_rpow (by norm_num : (-(7 / 4) : ℝ) ≠ 0)]
  · have hs := sq_pos h0
    have e : sq p ^ (-(7 / 4) : ℝ) = sq p ^ (-(3 / 4) : ℝ) / sq p := by
      rw [show (-(7 / 4) : ℝ) = -(3 / 4) - 1 by norm_num, Real.rpow_sub hs, Real.rpow_one]
    have ht : 0 < sq p ^ (-(3 / 4) : ℝ) := Real.rpow_pos_of_pos hs _
    have hd : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
    have hc := abs_cc_mul_le i j p
    rw [H, e]
    have h1 : |1 / 2 * sq p ^ (-(3 / 4) : ℝ) * (if i = j then 1 else 0)| ≤
        1 / 2 * sq p ^ (-(3 / 4) : ℝ) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 * sq p ^ (-(3 / 4) : ℝ))]
      nlinarith
    have h2 : |3 / 4 * (sq p ^ (-(3 / 4) : ℝ) / sq p) * cc i p * cc j p| ≤
        3 / 4 * sq p ^ (-(3 / 4) : ℝ) := by
      rw [mul_assoc, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 / 4 * (sq p ^ (-(3 / 4) : ℝ) / sq p))]
      calc 3 / 4 * (sq p ^ (-(3 / 4) : ℝ) / sq p) * |cc i p * cc j p|
          ≤ 3 / 4 * (sq p ^ (-(3 / 4) : ℝ) / sq p) * sq p :=
            mul_le_mul_of_nonneg_left hc (by positivity)
        _ = 3 / 4 * sq p ^ (-(3 / 4) : ℝ) := by field_simp
    calc |1 / 2 * sq p ^ (-(3 / 4) : ℝ) * (if i = j then 1 else 0) -
          3 / 4 * (sq p ^ (-(3 / 4) : ℝ) / sq p) * cc i p * cc j p|
        ≤ |1 / 2 * sq p ^ (-(3 / 4) : ℝ) * (if i = j then 1 else 0)| +
          |3 / 4 * (sq p ^ (-(3 / 4) : ℝ) / sq p) * cc i p * cc j p| := abs_sub _ _
      _ ≤ 5 / 4 * sq p ^ (-(3 / 4) : ℝ) := by linarith

lemma continuous_U : Continuous U := by
  unfold U
  exact (continuous_sq.rpow_const fun _ => Or.inr (by norm_num)).sub continuous_const

lemma continuousAt_G (i : Fin 2) {p : ℝ × ℝ} (hp : p ≠ 0) : ContinuousAt (G i) p :=
  (hasFDerivAt_G i hp).continuousAt

lemma continuousAt_H (i j : Fin 2) {p : ℝ × ℝ} (hp : p ≠ 0) : ContinuousAt (H i j) p := by
  have hs := (sq_pos hp).ne'
  have h1 : ContinuousAt (fun q => sq q ^ (-(3 / 4) : ℝ)) p :=
    continuous_sq.continuousAt.rpow_const (Or.inl hs)
  have h2 : ContinuousAt (fun q => sq q ^ (-(7 / 4) : ℝ)) p :=
    continuous_sq.continuousAt.rpow_const (Or.inl hs)
  have hci : Continuous (cc i) := by fin_cases i <;> simp [cc_zero, cc_one] <;> fun_prop
  have hcj : Continuous (cc j) := by fin_cases j <;> simp [cc_zero, cc_one] <;> fun_prop
  unfold H
  exact ((continuousAt_const.mul h1).mul continuousAt_const).sub
    (((continuousAt_const.mul h2).mul hci.continuousAt).mul hcj.continuousAt)

lemma measurable_G (i : Fin 2) : Measurable (G i) := by
  have hci : Continuous (cc i) := by fin_cases i <;> simp [cc_zero, cc_one] <;> fun_prop
  unfold G
  exact (measurable_const.mul (continuous_sq.measurable.pow_const _)).mul hci.measurable

lemma measurable_H (i j : Fin 2) : Measurable (H i j) := by
  have hci : Continuous (cc i) := by fin_cases i <;> simp [cc_zero, cc_one] <;> fun_prop
  have hcj : Continuous (cc j) := by fin_cases j <;> simp [cc_zero, cc_one] <;> fun_prop
  unfold H
  exact ((measurable_const.mul (continuous_sq.measurable.pow_const _)).mul measurable_const).sub
    (((measurable_const.mul (continuous_sq.measurable.pow_const _)).mul hci.measurable).mul
      hcj.measurable)

lemma integrableOn_G (i : Fin 2) : IntegrableOn (G i) unitDisk :=
  Integrable.mono' ((integrableOn_sq_rpow (β := 1 / 4) (by norm_num) (by norm_num)).const_mul (1 / 2))
    (measurable_G i).aestronglyMeasurable
    (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; simpa using G_bound i p)

lemma integrableOn_G_sq (i : Fin 2) : IntegrableOn (fun p => G i p ^ 2) unitDisk :=
  Integrable.mono' ((integrableOn_sq_rpow (β := 1 / 2) (by norm_num) (by norm_num)).const_mul (1 / 4))
    ((measurable_G i).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; simpa using G_sq_bound i p)

lemma integrableOn_H (i j : Fin 2) : IntegrableOn (H i j) unitDisk :=
  Integrable.mono' ((integrableOn_sq_rpow (β := 3 / 4) (by norm_num) (by norm_num)).const_mul (5 / 4))
    (measurable_H i j).aestronglyMeasurable
    (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; simpa using H_bound i j p)

/-! ### Integration by parts along lines avoiding the origin -/

lemma ae_ne_zero : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by
  rw [ae_iff]; simp

lemma slice_compact_fst {φ : ℝ × ℝ → ℝ} (hcs : HasCompactSupport φ) (y : ℝ) :
    HasCompactSupport fun t => φ (t, y) := by
  refine HasCompactSupport.intro (hcs.image continuous_fst) fun t ht => ?_
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  exact ht ⟨(t, y), hmem, rfl⟩

lemma slice_compact_snd {φ : ℝ × ℝ → ℝ} (hcs : HasCompactSupport φ) (x : ℝ) :
    HasCompactSupport fun t => φ (x, t) := by
  refine HasCompactSupport.intro (hcs.image continuous_snd) fun t ht => ?_
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  exact ht ⟨(x, t), hmem, rfl⟩

lemma ibp_fst (F F' φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (hd : ∀ p : ℝ × ℝ, p.2 ≠ 0 → HasDerivAt (fun t => F (t, p.2)) (F' p) p.1)
    (hcF : ∀ y : ℝ, y ≠ 0 → Continuous fun t => F (t, y))
    (hcF' : ∀ y : ℝ, y ≠ 0 → Continuous fun t => F' (t, y))
    (hi1 : Integrable fun p => F p * fderiv ℝ φ p ((1 : ℝ), (0 : ℝ)))
    (hi2 : Integrable fun p => F' p * φ p) :
    ∫ p, F p * fderiv ℝ φ p ((1 : ℝ), (0 : ℝ)) = - ∫ p, F' p * φ p := by
  rw [Measure.volume_eq_prod] at hi1 hi2 ⊢
  rw [integral_prod_symm _ hi1, integral_prod_symm _ hi2, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_zero] with y hy
  set v : ℝ → ℝ := fun s => φ (s, y) with hv_def
  have hvd : ContDiff ℝ ∞ v := hφ.comp (contDiff_id.prodMk contDiff_const)
  have hv : ∀ t, HasDerivAt v (fderiv ℝ φ (t, y) ((1 : ℝ), (0 : ℝ))) t := by
    intro t
    have h2 : HasDerivAt (fun s : ℝ => ((s, y) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t y)
    exact ((hφ.differentiable (by simp)) (t, y)).hasFDerivAt.comp_hasDerivAt t h2
  have hderiv : deriv v = fun t => fderiv ℝ φ (t, y) ((1 : ℝ), (0 : ℝ)) :=
    funext fun t => (hv t).deriv
  have hvcs : HasCompactSupport v := slice_compact_fst hcs y
  have hv'cs : HasCompactSupport (deriv v) := hvcs.deriv
  have hv'c : Continuous (deriv v) := hvd.continuous_deriv (by simp)
  rw [hderiv] at hv'cs hv'c
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun t => F (t, y)) (v := v)
    (u' := fun t => F' (t, y)) (v' := fun t => fderiv ℝ φ (t, y) ((1 : ℝ), (0 : ℝ)))
    (fun t _ => hd (t, y) hy) (fun t _ => hv t)
    (((hcF y hy).mul hv'c).integrable_of_hasCompactSupport hv'cs.mul_left)
    (((hcF' y hy).mul hvd.continuous).integrable_of_hasCompactSupport hvcs.mul_left)
    (((hcF y hy).mul hvd.continuous).integrable_of_hasCompactSupport hvcs.mul_left)
  simpa [hv_def] using key

lemma ibp_snd (F F' φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (hd : ∀ p : ℝ × ℝ, p.1 ≠ 0 → HasDerivAt (fun t => F (p.1, t)) (F' p) p.2)
    (hcF : ∀ x : ℝ, x ≠ 0 → Continuous fun t => F (x, t))
    (hcF' : ∀ x : ℝ, x ≠ 0 → Continuous fun t => F' (x, t))
    (hi1 : Integrable fun p => F p * fderiv ℝ φ p ((0 : ℝ), (1 : ℝ)))
    (hi2 : Integrable fun p => F' p * φ p) :
    ∫ p, F p * fderiv ℝ φ p ((0 : ℝ), (1 : ℝ)) = - ∫ p, F' p * φ p := by
  rw [Measure.volume_eq_prod] at hi1 hi2 ⊢
  rw [integral_prod _ hi1, integral_prod _ hi2, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_zero] with x hx
  set v : ℝ → ℝ := fun s => φ (x, s) with hv_def
  have hvd : ContDiff ℝ ∞ v := hφ.comp (contDiff_const.prodMk contDiff_id)
  have hv : ∀ t, HasDerivAt v (fderiv ℝ φ (x, t) ((0 : ℝ), (1 : ℝ))) t := by
    intro t
    have h2 : HasDerivAt (fun s : ℝ => ((x, s) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
    exact ((hφ.differentiable (by simp)) (x, t)).hasFDerivAt.comp_hasDerivAt t h2
  have hderiv : deriv v = fun t => fderiv ℝ φ (x, t) ((0 : ℝ), (1 : ℝ)) :=
    funext fun t => (hv t).deriv
  have hvcs : HasCompactSupport v := slice_compact_snd hcs x
  have hv'cs : HasCompactSupport (deriv v) := hvcs.deriv
  have hv'c : Continuous (deriv v) := hvd.continuous_deriv (by simp)
  rw [hderiv] at hv'cs hv'c
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun t => F (x, t)) (v := v)
    (u' := fun t => F' (x, t)) (v' := fun t => fderiv ℝ φ (x, t) ((0 : ℝ), (1 : ℝ)))
    (fun t _ => hd (x, t) hx) (fun t _ => hv t)
    (((hcF x hx).mul hv'c).integrable_of_hasCompactSupport hv'cs.mul_left)
    (((hcF' x hx).mul hvd.continuous).integrable_of_hasCompactSupport hvcs.mul_left)
    (((hcF x hx).mul hvd.continuous).integrable_of_hasCompactSupport hvcs.mul_left)
  simpa [hv_def] using key

lemma ne_zero_of_snd {p : ℝ × ℝ} (h : p.2 ≠ 0) : p ≠ 0 := fun h0 => h (by rw [h0]; rfl)
lemma ne_zero_of_fst {p : ℝ × ℝ} (h : p.1 ≠ 0) : p ≠ 0 := fun h0 => h (by rw [h0]; rfl)

lemma cont_slice_fst {F : ℝ × ℝ → ℝ} (hF : ∀ p : ℝ × ℝ, p ≠ 0 → ContinuousAt F p) {y : ℝ}
    (hy : y ≠ 0) : Continuous fun t => F (t, y) :=
  continuous_iff_continuousAt.2 fun t =>
    ContinuousAt.comp (f := fun s : ℝ => ((s, y) : ℝ × ℝ)) (x := t)
      (hF (t, y) (ne_zero_of_snd (p := (t, y)) hy)) (by fun_prop)

lemma cont_slice_snd {F : ℝ × ℝ → ℝ} (hF : ∀ p : ℝ × ℝ, p ≠ 0 → ContinuousAt F p) {x : ℝ}
    (hx : x ≠ 0) : Continuous fun t => F (x, t) :=
  continuous_iff_continuousAt.2 fun t =>
    ContinuousAt.comp (f := fun s : ℝ => ((x, s) : ℝ × ℝ)) (x := t)
      (hF (x, t) (ne_zero_of_fst (p := (x, t)) hx)) (by fun_prop)

/-- Outside the disk, a test function supported in the disk and its derivative vanish. -/
lemma vanish_outside {φ : ℝ × ℝ → ℝ} (hsupp : tsupport φ ⊆ unitDisk) {x : ℝ × ℝ}
    (hx : x ∉ unitDisk) : φ x = 0 ∧ fderiv ℝ φ x = 0 := by
  have hnot : x ∉ tsupport φ := fun h => hx (hsupp h)
  have hev : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hnot
  exact ⟨hev.eq_of_nhds, by rw [hev.fderiv_eq]; simp⟩

lemma weak_identity (F F' φ : ℝ × ℝ → ℝ) (i : Fin 2) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (hsupp : tsupport φ ⊆ unitDisk)
    (hF : IntegrableOn F unitDisk) (hF' : IntegrableOn F' unitDisk)
    (hF0 : i = 0 → ∀ p : ℝ × ℝ, p.2 ≠ 0 → HasDerivAt (fun t => F (t, p.2)) (F' p) p.1)
    (hF1 : i = 1 → ∀ p : ℝ × ℝ, p.1 ≠ 0 → HasDerivAt (fun t => F (p.1, t)) (F' p) p.2)
    (hc0 : ∀ y : ℝ, y ≠ 0 → Continuous fun t => F (t, y))
    (hc0' : ∀ y : ℝ, y ≠ 0 → Continuous fun t => F' (t, y))
    (hc1 : ∀ x : ℝ, x ≠ 0 → Continuous fun t => F (x, t))
    (hc1' : ∀ x : ℝ, x ≠ 0 → Continuous fun t => F' (x, t)) :
    ∫ x in unitDisk, F x * fderiv ℝ φ x (coordVec i) = - ∫ x in unitDisk, F' x * φ x := by
  obtain ⟨C1, hC1⟩ := (hφ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hcs.fderiv (𝕜 := ℝ))
  obtain ⟨C0, hC0⟩ := hφ.continuous.bounded_above_of_compact_support hcs
  have hz1 : ∀ x, x ∉ unitDisk → F x * fderiv ℝ φ x (coordVec i) = 0 := fun x hx => by
    rw [(vanish_outside hsupp hx).2]; simp
  have hz2 : ∀ x, x ∉ unitDisk → F' x * φ x = 0 := fun x hx => by
    rw [(vanish_outside hsupp hx).1]; simp
  have hi1 : Integrable fun x => F x * fderiv ℝ φ x (coordVec i) := by
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero ?_ hz1
    refine (hF.mul_bdd (c := C1) ?_ ?_)
    · exact ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      calc ‖fderiv ℝ φ x (coordVec i)‖ ≤ ‖fderiv ℝ φ x‖ * ‖coordVec i‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ C1 * 1 := by
            gcongr
            · exact (norm_nonneg _).trans (hC1 x)
            · exact hC1 x
            · fin_cases i <;> simp [coordVec]
        _ = C1 := mul_one _
  have hi2 : Integrable fun x => F' x * φ x := by
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero ?_ hz2
    exact hF'.mul_bdd hφ.continuous.aestronglyMeasurable (Eventually.of_forall hC0)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz1,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz2]
  fin_cases i
  · simpa [coordVec] using ibp_fst F F' φ hφ hcs (hF0 rfl) hc0 hc0' (by simpa [coordVec] using hi1) hi2
  · simpa [coordVec] using ibp_snd F F' φ hφ hcs (hF1 rfl) hc1 hc1' (by simpa [coordVec] using hi1) hi2


theorem main_proof : type_of% @OMA.S_mo_440556.main := by
  have intU : IntegrableOn U unitDisk :=
    continuous_U.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)
      |>.mono_set (fun p hp => by simpa using mem_disk_norm_le hp)
  refine ⟨A, fun _ => 0, U, fun _ => 0, G, H, ?_, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_,
    fun i => ⟨integrableOn_G i, integrableOn_G_sq i⟩, integrableOn_H, ?_, ?_, ?_, ?_⟩
  · exact ⟨1, 2, one_pos, fun x _ => elliptic x⟩
  · exact continuous_U.continuousOn
  · intro x hx
    simp [U, show sq x = 1 from hx]
  · exact (continuous_U.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 1)
      |>.mono_set (fun p hp => by simpa using mem_disk_norm_le hp)
  · intro φ hφ hcs hsupp i
    exact weak_identity U (G i) φ i hφ hcs hsupp intU (integrableOn_G i)
      (fun hi p hp => by subst hi; exact slice_fst (hasFDerivAt_U (ne_zero_of_snd hp)))
      (fun hi p hp => by subst hi; exact slice_snd (hasFDerivAt_U (ne_zero_of_fst hp)))
      (fun _ _ => continuous_U.comp (continuous_id.prodMk continuous_const))
      (fun _ hy => cont_slice_fst (fun _ hp => continuousAt_G i hp) hy)
      (fun _ _ => continuous_U.comp (continuous_const.prodMk continuous_id))
      (fun _ hx => cont_slice_snd (fun _ hp => continuousAt_G i hp) hx)
  · intro φ hφ hcs hsupp i j
    exact weak_identity (G i) (H i j) φ j hφ hcs hsupp (integrableOn_G i) (integrableOn_H i j)
      (fun hj p hp => by subst hj; exact slice_fst (hasFDerivAt_G i (ne_zero_of_snd hp)))
      (fun hj p hp => by subst hj; exact slice_snd (hasFDerivAt_G i (ne_zero_of_fst hp)))
      (fun _ hy => cont_slice_fst (fun _ hp => continuousAt_G i hp) hy)
      (fun _ hy => cont_slice_fst (fun _ hp => continuousAt_H i j hp) hy)
      (fun _ hx => cont_slice_snd (fun _ hp => continuousAt_G i hp) hx)
      (fun _ hx => cont_slice_snd (fun _ hp => continuousAt_H i j hp) hx)
  · intro x _ hx
    refine ⟨?_, fun i j => ?_, by simpa using pde hx⟩
    · show ContDiffAt ℝ 2 (fun q => sq q ^ (1 / 4 : ℝ) - 1) x
      exact ((by unfold sq; fun_prop : ContDiff ℝ 2 sq).contDiffAt.rpow_const_of_ne
        (sq_pos hx).ne').sub contDiffAt_const
    · have hev : (fun y => fderiv ℝ U y (coordVec i)) =ᶠ[𝓝 x] G i := by
        filter_upwards [isOpen_ne.mem_nhds hx] with y hy
        rw [fderiv_apply_coordVec (hasFDerivAt_U hy) i]
        fin_cases i <;> simp
      rw [hev.fderiv_eq, fderiv_apply_coordVec (hasFDerivAt_G i hx) j]
      fin_cases j <;> simp
  · exact ⟨0, by simp [unitDisk], by simp [U, sq]⟩

end Mo440556

theorem OMA.solution : type_of% @OMA.S_mo_440556.main := Mo440556.main_proof
