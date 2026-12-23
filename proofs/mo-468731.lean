import OMAStatements.S_mo_468731
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

open Filter MeasureTheory ProbabilityTheory OMA.S_mo_468731
open scoped ENNReal Topology

namespace OMA.ExponentialBarrier

private noncomputable def ν : Measure ℝ := expMeasure 1

private instance : IsProbabilityMeasure ν := isProbabilityMeasure_expMeasure one_pos

private noncomputable def q0 (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ ↦ ν

private instance (n : ℕ) : IsProbabilityMeasure (q0 n) := by
  unfold q0
  infer_instance

private theorem q1 (n k : ℕ) :
    Measurable (fun x : Fin n → ℝ ↦ prefixSum x k) := by
  unfold prefixSum
  exact Finset.measurable_sum _ fun i _ ↦ by split_ifs <;> fun_prop

private theorem q2 (n : ℕ) : MeasurableSet (barrierEvent n) := by
  have he : barrierEvent n =
      ⋂ (k : ℕ) (_ : 0 < k) (_ : k ≤ n),
        {x | (k : ℝ) + Real.sqrt k * Real.sqrt n ≤ prefixSum x k} := by
    ext x
    simp [barrierEvent]
  rw [he]
  exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_le measurable_const (q1 n k)

private theorem q3 (a : ℝ) (ha : 0 ≤ a) :
    ν (Set.Ioi a) = ENNReal.ofReal (Real.exp (-a)) := by
  have h := cdf_expMeasure_eq (r := 1) one_pos a
  change cdf ν a = _ at h
  rw [cdf_eq_real, if_pos ha, one_mul] at h
  have ht : ν.real (Set.Ioi a) = Real.exp (-a) := by
    rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, h, sub_sub_cancel]
  rw [← ht, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν _)]

private theorem q4 (n : ℕ) : ∀ᵐ x ∂q0 n, ∀ i, 0 < x i := by
  have hz : ν (Set.Iic 0) = 0 := by
    have h := q3 0 le_rfl
    simp only [neg_zero, Real.exp_zero, ENNReal.ofReal_one] at h
    rw [← Set.compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top ν _), measure_univ, h,
      tsub_self]
  have hp : ∀ᵐ x ∂ν, 0 < x := by rwa [ae_iff, show {x : ℝ | ¬ 0 < x} = Set.Iic 0 by ext; simp]
  exact ae_all_iff.mpr fun i ↦
    (measurePreserving_eval (fun _ : Fin n ↦ ν) i).quasiMeasurePreserving.ae hp

private def q5 (n : ℕ) : Set (Fin n → ℝ) :=
  barrierEvent n ∩ Set.pi Set.univ (fun _ ↦ Set.Ioi 0)

private theorem q6 (n : ℕ) : MeasurableSet (q5 n) :=
  (q2 n).inter (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)

private theorem q7 (n : ℕ) :
    q0 n (q5 n) = q0 n (barrierEvent n) := by
  apply measure_congr
  filter_upwards [q4 n] with x hx
  rw [eq_iff_iff]
  change x ∈ q5 n ↔ x ∈ barrierEvent n
  simp [q5, Set.mem_pi, hx]

private theorem q8 {n k : ℕ} (x : Fin (n + 1) → ℝ) (hk : 0 < k)
    (hx : ∀ i, 0 ≤ x i) : x 0 ≤ prefixSum x k := by
  unfold prefixSum
  rw [Fin.sum_univ_succ]
  rw [if_pos (show (0 : Fin (n + 1)).val < k from hk)]
  apply le_add_of_nonneg_right
  exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> simp [hx]

private theorem q9 (n : ℕ) : 0 < barrierProbability n := by
  change 0 < (q0 n (barrierEvent n)).toReal
  apply ENNReal.toReal_pos _ (measure_ne_top (q0 n) _)
  cases n with
  | zero =>
      have he : barrierEvent 0 = Set.univ := by
        apply Set.eq_univ_of_forall
        intro x k hk hkn
        omega
      rw [he, measure_univ]
      exact one_ne_zero
  | succ n =>
      let a : Fin (n + 1) → ℝ := fun i ↦ if i = 0 then 2 * (n + 1 : ℕ) else 0
      let S := Set.pi Set.univ fun i ↦ Set.Ioi (a i)
      have ha (i : Fin (n + 1)) : 0 ≤ a i := by dsimp [a]; split_ifs <;> positivity
      have hS : S ⊆ barrierEvent (n + 1) := by
        intro x hx k hk hkn
        have hx' (i : Fin (n + 1)) : a i < x i := hx i (Set.mem_univ _)
        have h0 := hx' 0
        simp [a] at h0
        have hp := q8 x hk (fun i ↦ (ha i).trans (hx' i).le)
        have hkR : (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hkn
        have hs := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hkR)
          (Real.sqrt_nonneg ((n + 1 : ℕ) : ℝ))
        rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at hs
        push_cast at hkR hs ⊢
        linarith only [hkR, hs, hp, h0]
      refine (lt_of_lt_of_le ?_ (measure_mono hS)).ne'
      unfold S q0
      rw [Measure.pi_pi]
      simp_rw [q3 _ (ha _)]
      exact bot_lt_iff_ne_bot.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦
        (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')

private theorem q10 (n : ℕ) : barrierProbability n ≤ 1 := by
  change (q0 n).real (barrierEvent n) ≤ 1
  exact measureReal_le_one

private theorem q11 :
    (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (x / 2)) ∂ν) = 2 := by
  have hpdf : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
  change (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (x / 2))
    ∂volume.withDensity (exponentialPDF 1)) = 2
  rw [lintegral_withDensity_eq_lintegral_mul _ hpdf (by fun_prop)]
  have he (x : ℝ) : exponentialPDF 1 x * ENNReal.ofReal (Real.exp (x / 2)) =
      2 * exponentialPDF (1 / 2) x := by
    by_cases hx : 0 ≤ x
    · rw [exponentialPDF_of_nonneg hx, exponentialPDF_of_nonneg hx, one_mul, one_mul,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      have htwo : ENNReal.ofReal 2 = 2 := by norm_num
      rw [← htwo, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc]
      norm_num
      congr 2
      ring
    · rw [exponentialPDF_of_neg (lt_of_not_ge hx), exponentialPDF_of_neg (lt_of_not_ge hx),
        zero_mul, mul_zero]
  simp_rw [Pi.mul_apply, he]
  have hm : Measurable (exponentialPDF (1 / 2)) :=
    (measurable_exponentialPDFReal (1 / 2)).ennreal_ofReal
  rw [lintegral_const_mul 2 hm,
    lintegral_exponentialPDF_eq_one (by norm_num), mul_one]

private theorem q12 (n : ℕ) :
    (∫⁻ x : Fin n → ℝ, ENNReal.ofReal (Real.exp ((∑ i, x i) / 2)) ∂q0 n) = 2 ^ n := by
  let f (x : ℝ) := ENNReal.ofReal (Real.exp (x / 2))
  have hf : Measurable f := by dsimp [f]; fun_prop
  have he (x : Fin n → ℝ) : ENNReal.ofReal (Real.exp ((∑ i, x i) / 2)) = ∏ i, f (x i) := by
    rw [Finset.sum_div, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _)]
  simp_rw [he]
  have hi : iIndepFun (fun (i : Fin n) x ↦ f (x i)) (q0 n) :=
    iIndepFun_pi (fun _ : Fin n ↦ hf.aemeasurable (μ := ν))
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hi
    (fun i ↦ hf.comp (measurable_pi_apply i))]
  have hl (i : Fin n) : (∫⁻ x, f (x i) ∂q0 n) = 2 := by
    exact ((measurePreserving_eval (fun _ : Fin n ↦ ν) i).lintegral_comp hf).trans q11
  simp [hl]

private theorem q13 (n : ℕ) :
    Real.log (barrierProbability n) ≤ (n : ℝ) * (Real.log 2 - 1) := by
  let f (x : Fin n → ℝ) := ENNReal.ofReal (Real.exp ((∑ i, x i) / 2))
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hb : barrierEvent n ⊆ {x | ENNReal.ofReal (Real.exp n) ≤ f x} := by
    intro x hx
    by_cases hn : n = 0
    · subst n
      simp [f]
    · have h := hx n (Nat.pos_of_ne_zero hn) le_rfl
      simp only [prefixSum, Fin.isLt, if_true, Real.mul_self_sqrt (Nat.cast_nonneg n)] at h
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
  have h := mul_meas_ge_le_lintegral (μ := q0 n) hf (ENNReal.ofReal (Real.exp n))
  have hb' : ENNReal.ofReal (Real.exp n) * q0 n (barrierEvent n) ≤ 2 ^ n :=
    calc
      _ ≤ ENNReal.ofReal (Real.exp n) * q0 n {x | ENNReal.ofReal (Real.exp n) ≤ f x} :=
        mul_le_mul_right (measure_mono hb) _
      _ ≤ 2 ^ n := h.trans_eq (q12 n)
  have hr := ENNReal.toReal_mono (by simp : (2 : ℝ≥0∞) ^ n ≠ ⊤) hb'
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_pow,
    ENNReal.toReal_ofNat] at hr
  change Real.exp (n : ℝ) * barrierProbability n ≤ (2 : ℝ) ^ n at hr
  have hl := Real.log_le_log (mul_pos (Real.exp_pos _) (q9 _)) hr
  rw [Real.log_mul (Real.exp_ne_zero _) (q9 _).ne', Real.log_exp,
    Real.log_pow] at hl
  linarith

private theorem q14 : Antitone barrierProbability := by
  intro n N hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  let e : Fin n ⊕ Fin d ≃ Fin (n + d) := finSumFinEquiv
  let restr (x : Fin (n + d) → ℝ) (i : Fin n) := x (i.castAdd d)
  have h₁ := measurePreserving_piCongrLeft (fun _ : Fin n ⊕ Fin d ↦ ν) e.symm
  have h₂ := measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin d ↦ ν)
  have h₃ : MeasurePreserving Prod.fst ((q0 n).prod (q0 d)) (q0 n) :=
    measurePreserving_fst
  have hcomp := h₃.comp (h₂.comp h₁)
  have he : Prod.fst ∘ (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin d ↦ ℝ) ∘
      MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e.symm) = restr := by
    funext x i
    change MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e.symm x (Sum.inl i) = x (i.castAdd d)
    simpa [e] using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℝ) e.symm x (e (.inl i))
  have hr : MeasurePreserving restr (q0 (n + d)) (q0 n) := he ▸ hcomp
  have hsub : barrierEvent (n + d) ⊆ restr ⁻¹' barrierEvent n := by
    intro x hx k hk hkn
    have hh := hx k hk (hkn.trans (Nat.le_add_right n d))
    have heq : prefixSum (restr x) k = prefixSum x k := by
      unfold prefixSum
      rw [Fin.sum_univ_add]
      have hzero (i : Fin d) : ¬ n + i.val < k := by omega
      simp [hzero, restr]
    change (k : ℝ) + Real.sqrt k * Real.sqrt n ≤ prefixSum (restr x) k
    rw [heq]
    apply le_trans _ hh
    have hs : (n : ℝ) ≤ ((n + d : ℕ) : ℝ) := by exact_mod_cast hn
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt hs) (Real.sqrt_nonneg _)) _
  change (q0 (n + d) (barrierEvent (n + d))).toReal ≤ (q0 n (barrierEvent n)).toReal
  apply ENNReal.toReal_mono (measure_ne_top (q0 n) _)
  exact (measure_mono hsub).trans_eq (hr.measure_preimage (q2 n).nullMeasurableSet)

private theorem q15 (m n : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (Fin m) (Fin n) ℝ)
      (Measure.pi fun _ : Fin m × Fin n ↦ ν) (Measure.pi fun _ : Fin m ↦ q0 n) := by
  let e := MeasurableEquiv.curry (Fin m) (Fin n) ℝ
  apply MeasurePreserving.symm e.symm
  refine ⟨e.symm.measurable, (Measure.pi_eq (μ := fun _ : Fin m × Fin n ↦ ν) ?_).symm⟩
  intro s hs
  have he : e.symm ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ (fun r : Fin m ↦ Set.pi Set.univ fun i : Fin n ↦ s (r, i)) := by
    ext x
    simp [e, MeasurableEquiv.coe_curry_symm, Function.uncurry, Set.mem_pi]
  rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs), he, Measure.pi_pi,
    Fintype.prod_prod_type]
  simp only [q0, Measure.pi_pi]

private def q16 (n m : ℕ) (x : Fin (n * m + 1) → ℝ) (r : Fin m) (i : Fin n) : ℝ :=
  x (finProdFinEquiv (i, r)).succ

private theorem q17 (n m : ℕ) :
    MeasurePreserving (fun x : Fin (n * m + 1) → ℝ ↦ (x 0, q16 n m x))
      (q0 (n * m + 1)) (ν.prod (Measure.pi fun _ : Fin m ↦ q0 n)) := by
  let e : Fin m × Fin n ≃ Fin (n * m) := (Equiv.prodComm _ _).trans finProdFinEquiv
  have h₁ := measurePreserving_piFinSuccAbove (fun _ : Fin (n * m + 1) ↦ ν) 0
  have h₂ := measurePreserving_piCongrLeft (fun _ : Fin m × Fin n ↦ ν) e.symm
  have h₃ := q15 m n
  have h := ((MeasurePreserving.id ν).prod (h₃.comp h₂)).comp h₁
  change MeasurePreserving _ (Measure.pi fun _ : Fin (n * m + 1) ↦ ν) _
  convert h using 1
  funext x
  apply Prod.ext
  · rfl
  · funext r i
    change x (finProdFinEquiv (i, r)).succ =
      MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e.symm (fun j ↦ x j.succ) (r, i)
    simpa [e] using
      (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℝ) e.symm (fun j ↦ x j.succ) (e (r, i))).symm

private noncomputable def q18 (n : ℕ) : ℝ := 1 + 2 * Real.sqrt ((n : ℝ) + 1)

/-- For `j` complete layers, the first coordinate covers the difference between
the long barrier and the sum of the `m` shorter barriers at time `j`. -/
private theorem q19 {n m k j : ℕ} (hm : 0 < m) (hj : j ≤ n)
    (hk : k ≤ (j + 1) * m) :
    (k : ℝ) + Real.sqrt k * Real.sqrt (n * m + 1 : ℕ) ≤
      (m : ℝ) * ((j : ℝ) + Real.sqrt j * Real.sqrt n + q18 n) := by
  have hkR : (k : ℝ) ≤ ((j : ℝ) + 1) * m := by exact_mod_cast hk
  have hNR : ((n * m + 1 : ℕ) : ℝ) ≤ ((n : ℝ) + 1) * m := by
    push_cast
    rw [add_mul, one_mul]
    linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm]
  have hprod := mul_le_mul hkR hNR (Nat.cast_nonneg _) (by positivity)
  have hs := Real.sqrt_le_sqrt hprod
  rw [Real.sqrt_mul (Nat.cast_nonneg k),
    show (((j : ℝ) + 1) * m) * (((n : ℝ) + 1) * m) =
      (m : ℝ)^2 * (((j : ℝ) + 1) * ((n : ℝ) + 1)) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg m)] at hs
  have hjR : (j : ℝ) ≤ n := by exact_mod_cast hj
  have hshort : Real.sqrt (((j : ℝ) + 1) * ((n : ℝ) + 1)) ≤
      Real.sqrt j * Real.sqrt n + 2 * Real.sqrt ((n : ℝ) + 1) := by
    have he : (Real.sqrt (j : ℝ) * Real.sqrt (n : ℝ)) ^ 2 = (j : ℝ) * n := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg j), Real.sq_sqrt (Nat.cast_nonneg n)]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt (show 0 ≤ (n : ℝ) + 1 by positivity),
      mul_nonneg (show 0 ≤ Real.sqrt (j : ℝ) * Real.sqrt (n : ℝ) by positivity)
        (Real.sqrt_nonneg ((n : ℝ) + 1))]
  have hs' := hs.trans (mul_le_mul_of_nonneg_left hshort (Nat.cast_nonneg m))
  unfold q18
  linarith only [hkR, hs']

private theorem q20 {n m k j : ℕ} (x : Fin (n * m + 1) → ℝ)
    (hk : 0 < k) (hj : j * m ≤ k - 1) (hx : ∀ r i, 0 ≤ q16 n m x r i) :
    x 0 + (∑ r : Fin m, prefixSum (q16 n m x r) j) ≤ prefixSum x k := by
  unfold prefixSum
  rw [Fin.sum_univ_succ]
  rw [if_pos (show (0 : Fin (n * m + 1)).val < k from hk)]
  apply add_le_add_right
  let f (i : Fin (n * m)) := if i.succ.val < k then x i.succ else 0
  change _ ≤ ∑ i, f i
  rw [← (finProdFinEquiv (m := n) (n := m)).sum_comp f, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro r _
  change (if i.val < j then q16 n m x r i else 0) ≤
    if (finProdFinEquiv (i, r)).succ.val < k then q16 n m x r i else 0
  by_cases hi : i.val < j
  · have him : (i.val + 1) * m ≤ j * m := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul] at him
    have hr := r.isLt
    have hindex : (finProdFinEquiv (i, r)).succ.val < k := by
      change r.val + m * i.val + 1 < k
      rw [mul_comm m i.val]
      omega
    rw [if_pos hi, if_pos hindex]
  · rw [if_neg hi]
    split_ifs
    · exact hx r i
    · exact le_rfl

/-- Interleave `m` paths of length `n` and place a large increment before the first layer. -/
private theorem q21 (n m : ℕ) (hm : 0 < m) :
    Real.exp (-(m : ℝ) * q18 n) * barrierProbability n ^ m ≤
      barrierProbability (n * m + 1) := by
  let a := (m : ℝ) * q18 n
  let S := Set.Ioi a ×ˢ Set.pi Set.univ (fun _ : Fin m ↦ q5 n)
  let F (x : Fin (n * m + 1) → ℝ) := (x 0, q16 n m x)
  have hS : MeasurableSet S := measurableSet_Ioi.prod
    (MeasurableSet.univ_pi fun _ ↦ q6 n)
  have hsub : F ⁻¹' S ⊆ barrierEvent (n * m + 1) := by
    intro x hx k hk hkN
    have hx0 : a < x 0 := hx.1
    have hpaths (r : Fin m) : q16 n m x r ∈ q5 n := hx.2 r (Set.mem_univ _)
    let j := (k - 1) / m
    have hjm : j * m ≤ k - 1 := Nat.div_mul_le_self _ _
    have hj : j ≤ n := by
      by_contra! h
      have hh := Nat.mul_lt_mul_of_pos_right h hm
      omega
    have hjk : k ≤ (j + 1) * m := by
      have hh : k - 1 < (j + 1) * m := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self j)
      omega
    have hpre (r : Fin m) : (j : ℝ) + Real.sqrt j * Real.sqrt n ≤
        prefixSum (q16 n m x r) j := by
      by_cases hj0 : j = 0
      · simp [hj0, prefixSum]
      · exact (hpaths r).1 j (Nat.pos_of_ne_zero hj0) hj
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun r _ ↦ hpre r)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hprefix := q20 x hk hjm (fun r i ↦
      le_of_lt ((hpaths r).2 i (Set.mem_univ i)))
    have hgap := q19 hm hj hjk
    change (k : ℝ) + Real.sqrt k * Real.sqrt (n * m + 1 : ℕ) ≤ prefixSum x k
    dsimp [a] at hx0
    linarith only [hgap, hx0, hsum, hprefix]
  have ha : 0 ≤ a := by dsimp [a, q18]; positivity
  have hmeasure : ENNReal.ofReal (Real.exp (-a)) * q0 n (barrierEvent n) ^ m ≤
      q0 (n * m + 1) (barrierEvent (n * m + 1)) := by
    have he := (q17 n m).measure_preimage hS.nullMeasurableSet
    change q0 (n * m + 1) (F ⁻¹' S) = _ at he
    rw [show S = _ from rfl, Measure.prod_prod, q3 _ ha, Measure.pi_pi] at he
    simp only [q7, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at he
    exact he.symm.le.trans (measure_mono hsub)
  have hr := ENNReal.toReal_mono (measure_ne_top (q0 (n * m + 1)) _) hmeasure
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_pow] at hr
  change Real.exp (-(m : ℝ) * q18 n) * (q0 n (barrierEvent n)).toReal ^ m ≤
    (q0 (n * m + 1) (barrierEvent (n * m + 1))).toReal
  simpa only [a, neg_mul] using hr

private noncomputable def q22 (n : ℕ) := -Real.log (barrierProbability n)

private theorem q23 : Monotone q22 := by
  intro n N h
  exact neg_le_neg (Real.log_le_log (q9 N) (q14 h))

private theorem q24 (n : ℕ) : 0 ≤ q22 n :=
  neg_nonneg.mpr (Real.log_nonpos (q9 n).le (q10 n))

private theorem q25 (n m : ℕ) (hm : 0 < m) :
    q22 (n * m + 1) ≤ (m : ℝ) * (q22 n + q18 n) := by
  have h := Real.log_le_log (mul_pos (Real.exp_pos _) (pow_pos (q9 n) _))
    (q21 n m hm)
  rw [Real.log_mul (Real.exp_ne_zero _) (pow_ne_zero _ (q9 n).ne'),
    Real.log_exp, Real.log_pow] at h
  dsimp [q22]
  linarith only [h]

private theorem q26 :
    Tendsto (fun n : ℕ ↦ q18 n / (n : ℝ)) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hn' : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_right zero_le_one) hn
  have hs : Tendsto (fun n : ℕ ↦ (Real.sqrt ((n : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hn')
  have hi : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have h : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) +
      2 * ((1 + 1 / (n : ℝ)) * (Real.sqrt ((n : ℝ) + 1))⁻¹)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using hi.add
      ((tendsto_const_nhds (x := (2 : ℝ))).mul
        (((tendsto_const_nhds (x := (1 : ℝ))).add hi).mul hs))
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hr : 0 < Real.sqrt ((n : ℝ) + 1) := by positivity
  unfold q18
  field_simp [hnR.ne', hr.ne']
  nlinarith only [Real.sq_sqrt (show 0 ≤ (n : ℝ) + 1 by positivity)]

/-- The sublinear q18 q22 lets the infimum of the corrected finite-length
costs determine the limiting q22 per increment. -/
private theorem q27 :
    ∃ C : ℝ, 0 < C ∧ Tendsto (fun n : ℕ ↦ Real.log (barrierProbability n) / (n : ℝ))
      atTop (𝓝 (-C)) := by
  let slope (n : ℕ) := (q22 n + q18 n) / (n : ℝ)
  let S := slope '' Set.Ioi (0 : ℕ)
  let C := sInf S
  have hlower (n : ℕ) (hn : 0 < n) : 1 - Real.log 2 ≤ slope n := by
    apply (le_div_iff₀ (show 0 < (n : ℝ) by exact_mod_cast hn)).2
    have h := q13 n
    have hb : 0 ≤ q18 n := by unfold q18; positivity
    unfold q22
    linarith only [h, hb]
  have hbound : ∀ a ∈ S, 1 - Real.log 2 ≤ a := by
    rintro a ⟨n, hn, rfl⟩
    exact hlower n hn
  have hS : S.Nonempty := ⟨slope 1, 1, Nat.one_pos, rfl⟩
  have hB : BddBelow S := ⟨_, hbound⟩
  have hc : 0 < C := by
    have hl := Real.log_lt_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num) (by norm_num)
    exact (by linarith only [hl] : 0 < 1 - Real.log 2).trans_le (le_csInf hS hbound)
  have hconv : Tendsto (fun n : ℕ ↦ q22 n / (n : ℝ)) atTop (𝓝 C) := by
    apply tendsto_order.mpr
    constructor
    · intro t ht
      have herror := (tendsto_order.mp q26).2 (C - t) (sub_pos.mpr ht)
      filter_upwards [herror, eventually_gt_atTop (0 : ℕ)] with n hnerr hn
      have hnC : C ≤ slope n := csInf_le hB ⟨n, hn, rfl⟩
      dsimp [slope] at hnC
      rw [add_div] at hnC
      linarith only [hnC, hnerr]
    · intro t ht
      obtain ⟨_, ⟨n, hn, rfl⟩, hnt⟩ := exists_lt_of_csInf_lt hS ht
      have herror := (tendsto_order.mp
        (tendsto_const_div_atTop_nhds_zero_nat (q22 n + q18 n))).2
        (t - slope n) (sub_pos.mpr hnt)
      filter_upwards [herror, eventually_gt_atTop (0 : ℕ)] with N hNerr hN
      let m := N / n + 1
      have hm : 0 < m := Nat.succ_pos _
      have hNm : N < m * n := (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self _)
      have hcost : q22 N ≤ (m : ℝ) * (q22 n + q18 n) :=
        (q23 (by rw [Nat.mul_comm]; omega : N ≤ n * m + 1)).trans
          (q25 n m hm)
      have hcount : (m : ℝ) ≤ (N : ℝ) / (n : ℝ) + 1 := by
        dsimp [m]
        rw [Nat.cast_add, Nat.cast_one]
        exact add_le_add_left Nat.cast_div_le _
      have hsum : 0 ≤ q22 n + q18 n :=
        add_nonneg (q24 n) (by unfold q18; positivity)
      have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
      have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
      have hle : q22 N / (N : ℝ) ≤ slope n + (q22 n + q18 n) / (N : ℝ) := by
        apply (div_le_iff₀ hNR).2
        calc
          _ ≤ ((N : ℝ) / (n : ℝ) + 1) * (q22 n + q18 n) :=
            hcost.trans (mul_le_mul_of_nonneg_right hcount hsum)
          _ = _ := by dsimp [slope]; field_simp
      linarith only [hle, hNerr]
  refine ⟨C, hc, ?_⟩
  simpa only [q22, neg_div, neg_neg] using hconv.neg

end OMA.ExponentialBarrier

theorem OMA.solution : type_of% @OMA.S_mo_468731.main := by
  exact OMA.ExponentialBarrier.q27
