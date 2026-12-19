import OMAStatements.S_mo_466096

open OMA.S_mo_466096
open MeasureTheory Set Filter
open scoped Interval Topology

namespace OMA.P_mo_466096

noncomputable def xval (v : Vel 2) (t : ℝ) := ∫ r in (0 : ℝ)..t, v r 0

lemma coordCont (v : Vel 2) (h : Continuous v) (i : Fin 2) :
    Continuous (fun t => v t i) := (continuous_apply i).comp h

lemma xderiv (v : Vel 2) (h : Continuous v) (t : ℝ) :
    HasDerivAt (xval v) (v t 0) t := by
  exact intervalIntegral.integral_hasDerivAt_right ((coordCont v h 0).intervalIntegrable _ _)
    (coordCont v h 0).aestronglyMeasurable.stronglyMeasurableAtFilter (coordCont v h 0).continuousAt

lemma xcont (v : Vel 2) (h : Continuous v) : Continuous (xval v) :=
  continuous_iff_continuousAt.mpr fun t => (xderiv v h t).continuousAt

lemma xsig (v : Vel 2) (h : Continuous v) (n : ℕ) (t : ℝ) :
    signature v 0 t (List.replicate n 0) = xval v t ^ n / (n.factorial : ℝ) := by
  induction n generalizing t with
  | zero => simp [signature]
  | succ n ih =>
    rw [List.replicate_succ, signature]
    simp_rw [ih]
    have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hd : ∀ r : ℝ, HasDerivAt (fun x => xval v x ^ (n+1) / ((n+1).factorial : ℝ))
        (xval v r ^ n / (n.factorial : ℝ) * v r 0) r := by
      intro r
      convert! ((xderiv v h r).pow (n+1)).div_const ((n+1).factorial : ℝ) using 1
      all_goals try rfl
      all_goals try simp [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
      all_goals try field_simp
      all_goals try ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (((xcont v h).pow n |>.div_const (n.factorial : ℝ)).mul (coordCont v h 0) |>.intervalIntegrable _ _)]
    simp [xval]

lemma moment (v u : Vel 2) (hv : Continuous v) (hu : Continuous u) (n : ℕ)
    (h : signature v 0 1 (1 :: List.replicate n 0) = signature u 0 1 (1 :: List.replicate n 0)) :
    (∫ t in (0 : ℝ)..1, xval v t ^ n * v t 1) = ∫ t in (0 : ℝ)..1, xval u t ^ n * u t 1 := by
  simp only [signature, xsig _ hv, xsig _ hu] at h
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  simp_rw [div_eq_mul_inv, mul_right_comm _ ((n.factorial : ℝ)⁻¹), intervalIntegral.integral_mul_const] at h
  exact mul_right_cancel₀ (inv_ne_zero hf) h

lemma polyMoment (v u : Vel 2) (hv : Continuous v) (hu : Continuous u) (p : Polynomial ℝ)
    (h : ∀ w, w.length ≤ p.natDegree + 1 → signature v 0 1 w = signature u 0 1 w) :
    (∫ t in (0 : ℝ)..1, p.eval (xval v t) * v t 1) =
      ∫ t in (0 : ℝ)..1, p.eval (xval u t) * u t 1 := by
  simp_rw [Polynomial.eval_eq_sum_range, Finset.sum_mul, mul_assoc]
  rw [intervalIntegral.integral_finsetSum, intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro n hn
    simp_rw [intervalIntegral.integral_const_mul]
    rw [moment v u hv hu n (h _ (by have hn' := Finset.mem_range.mp hn; simp; omega))]
  all_goals intro n hn; exact (continuous_const.mul (((xcont _ (by assumption)).pow n).mul
    (coordCont _ (by assumption) 1))).intervalIntegrable _ _

lemma speedBound (v : Fin 2 → ℝ) (i : Fin 2) : |v i| ≤ speed v := by
  apply Real.abs_le_sqrt
  exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)

lemma speedCont (v : Vel 2) (h : Continuous v) : Continuous (fun t => speed (v t)) := by
  unfold speed
  exact Continuous.sqrt (continuous_finset_sum _ fun i _ => (coordCont v h i).pow 2)

lemma absX (v : Vel 2) (h : Continuous v) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    |xval v t| ≤ ∫ r in (0 : ℝ)..1, speed (v r) := by
  calc
    |xval v t| ≤ ∫ r in (0 : ℝ)..t, |v r 0| := intervalIntegral.abs_integral_le_integral_abs ht.1
    _ ≤ ∫ r in (0 : ℝ)..t, speed (v r) := intervalIntegral.integral_mono ht.1
      ((coordCont v h 0).abs.intervalIntegrable _ _) ((speedCont v h).intervalIntegrable _ _)
      (fun r => speedBound (v r) 0)
    _ ≤ ∫ r in (0 : ℝ)..1, speed (v r) := intervalIntegral.integral_mono_interval (le_refl _) ht.1 ht.2
      (Filter.Eventually.of_forall fun r => Real.sqrt_nonneg _) ((speedCont v h).intervalIntegrable _ _)

noncomputable def osc (A : ℝ) : Vel 2 := fun t i => if i = 0 then 1 else A * Real.cos (A^4 * t)

lemma oscCont (A : ℝ) : Continuous (osc A) := by
  apply continuous_pi
  intro i
  by_cases hi : i = 0 <;> simp [osc, hi] <;> fun_prop

lemma oscX (A t : ℝ) : xval (osc A) t = t := by simp [xval, osc]

lemma oscHolder (A : ℝ) (hA : 1 ≤ A) : HolderBound 1 (3/4 : ℝ) 3 (signature (osc A)) := by
  intro s t hs hst ht e he
  let D := t-s
  let q := D ^ (1/4 : ℝ)
  have hD : 0 ≤ D := sub_nonneg.mpr hst
  have hD1 : D ≤ 1 := by dsimp [D]; linarith
  have hq : 0 ≤ q := Real.rpow_nonneg hD _
  have hq4 : q^4 = D := by
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD]
    norm_num
  have hq3 : q^3 = D ^ (3/4 : ℝ) := by
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD]
    norm_num
  have hq1 : q ≤ 1 := by
    dsimp [q]
    simpa using Real.rpow_le_rpow hD hD1 (by norm_num : (0:ℝ) ≤ 1/4)
  have hd3 : D ≤ q^3 := by rw [← hq4, pow_succ]; nlinarith [mul_nonneg (pow_nonneg hq 3) (sub_nonneg.mpr hq1)]
  let Y := ∫ r in s..t, osc A r 1
  have hy1 : |Y| ≤ A*D := by
    calc
      |Y| ≤ ∫ r in s..t, |osc A r 1| := intervalIntegral.abs_integral_le_integral_abs hst
      _ ≤ ∫ _ in s..t, A := intervalIntegral.integral_mono hst
        ((coordCont _ (oscCont A) 1).abs.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) (fun r => by
          simp [osc, abs_mul, abs_of_nonneg (show 0 ≤ A by linarith)]
          nlinarith [Real.abs_cos_le_one (A^4*r)])
      _ = A*D := by simp [D, mul_comm]
  have hy2 : |Y| ≤ 2/A^3 := by
    have ha : A^4 ≠ 0 := by positivity
    dsimp [Y]
    simp only [osc, Fin.isValue, show (1 : Fin 2) ≠ 0 by decide, if_false]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left Real.cos ha, integral_cos]
    simp only [smul_eq_mul, abs_mul, abs_of_nonneg (show 0 ≤ A by linarith), abs_inv, abs_of_nonneg (show 0 ≤ A^4 by positivity)]
    have hb : |Real.sin (A ^ 4 * t) - Real.sin (A ^ 4 * s)| ≤ 2 := by
      exact abs_le.mpr ⟨by linarith [(abs_le.mp (Real.abs_sin_le_one (A^4*t))).1, (abs_le.mp (Real.abs_sin_le_one (A^4*s))).2], by linarith [(abs_le.mp (Real.abs_sin_le_one (A^4*t))).2, (abs_le.mp (Real.abs_sin_le_one (A^4*s))).1]⟩
    calc
      A * ((A ^ 4)⁻¹ * |Real.sin (A ^ 4 * t) - Real.sin (A ^ 4 * s)|) ≤ A * ((A ^ 4)⁻¹ * 2) := by gcongr
      _ = 2/A^3 := by field_simp <;> ring
  have hy : |Y| ≤ 2*q^3 := by
    by_cases h : A*q ≤ 1
    · rw [← hq4] at hy1
      calc
        |Y| ≤ A*q^4 := hy1
        _ = (A*q)*q^3 := by ring
        _ ≤ 2*q^3 := by gcongr; linarith
    · have hh : 1 ≤ (A*q)^3 := by nlinarith [pow_le_pow_left₀ (show 0 ≤ (1:ℝ) by norm_num) (show 1 ≤ A*q by linarith) 3]
      rw [mul_pow] at hh
      apply hy2.trans
      apply (div_le_iff₀ (show 0 < A^3 by positivity)).2
      nlinarith
  let z : Vel 2 := fun _ i => ∫ r in s..t, osc A r i
  refine ⟨z, continuous_const, ?_, ?_⟩
  · have hz : speed (z 0) ≤ D + |Y| := by
      unfold speed
      rw [Fin.sum_univ_two]
      have hz0 : z 0 0 = D := by simp [z, osc, D]
      rw [hz0]
      change √(D^2 + Y^2) ≤ D + |Y|
      apply Real.sqrt_le_iff.mpr
      constructor
      · positivity
      · nlinarith [abs_mul_abs_self Y, mul_nonneg hD (abs_nonneg Y)]
    change (∫ _ in (0:ℝ)..1, speed (z 0)) ≤ _
    rw [intervalIntegral.integral_const]
    simp only [sub_zero, one_smul]
    rw [← hq3]
    linarith
  · intro w hw
    cases w with
    | nil => rfl
    | cons i w =>
      have hw' : w = [] := List.length_eq_zero_iff.mp (by simpa only [List.length_cons, Nat.succ_le_succ_iff, Nat.le_zero] using hw)
      subst w
      simp [signature, z]

end OMA.P_mo_466096

open OMA.P_mo_466096

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466096.main) := by
  intro h
  obtain ⟨C, hC, hc⟩ := h 2 (3/4) (by norm_num) (by norm_num)
  let R := 3*C+1
  let A := 32*(R+1)
  have hR : 1 ≤ R := by dsimp [R]; linarith
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have hA4 : 2 ≤ A^4 := by
    have : 2 ≤ A := by dsimp [A]; linarith
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) this 4]
  have hbase : ⌊((3/4 : ℝ)⁻¹)⌋₊ = 1 := by norm_num
  let u := osc A
  have hu := oscCont A
  have hH := oscHolder A hA
  have hl : IsLift (3/4 : ℝ) (signature u) := by
    refine ⟨fun _ => u, 3, fun _ => hu, ?_, ?_⟩
    · intro j; rw [hbase]; exact hH
    · intros; exact tendsto_const_nhds
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-R) R
    (fun t => Real.cos (A^4*t)) (by fun_prop) (1/8) (by norm_num)
  have hbn : HolderBound ⌊((3/4 : ℝ)⁻¹)⌋₊ (3/4 : ℝ) 3 (signature u) := by rw [hbase]; exact hH
  obtain ⟨v, hv, hlen, hsig⟩ := hc (signature u) 3 (by norm_num) hl hbn (p.natDegree+1)
    0 1 (by norm_num) (by norm_num) (by norm_num) 1 (by norm_num)
  have hlen' : (∫ r in (0:ℝ)..1, speed (v r)) ≤ R := by simpa [R, mul_comm] using hlen
  have hm := polyMoment v u hv hu p hsig
  have hvB : (∫ t in (0:ℝ)..1, p.eval (xval v t)*v t 1) ≤ 2*R := by
    calc
      _ ≤ ∫ t in (0:ℝ)..1, 2*speed (v t) := intervalIntegral.integral_mono_on (by norm_num)
        (by apply Continuous.intervalIntegrable; exact (p.continuous.comp (xcont v hv)).mul (coordCont v hv 1))
        ((continuous_const.mul (speedCont v hv)).intervalIntegrable _ _) (fun t ht => by
          have hx := (absX v hv t ht).trans hlen'
          have hh := hp (xval v t) (abs_le.mp hx)
          have hh' : |p.eval (xval v t)| ≤ 2 := by
            have hb := abs_le.mp (Real.abs_cos_le_one (A^4*xval v t))
            have hb' := abs_le.mp hh.le
            exact abs_le.mpr ⟨by linarith [hb.1, hb'.1], by linarith [hb.2, hb'.2]⟩
          calc
            _ ≤ |p.eval (xval v t)*v t 1| := le_abs_self _
            _ = |p.eval (xval v t)| * |v t 1| := abs_mul _ _
            _ ≤ _ := mul_le_mul hh' (speedBound _ _) (abs_nonneg _) (by norm_num))
      _ ≤ _ := by rw [intervalIntegral.integral_const_mul]; linarith
  have hc2 : (1/4:ℝ) ≤ ∫ t in (0:ℝ)..1, Real.cos (A^4*t)^2 := by
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x ^ 2) (by positivity : A^4 ≠ 0), integral_cos_sq]
    simp only [mul_zero, mul_one, Real.cos_zero, Real.sin_zero, smul_eq_mul]
    have hb : -1 ≤ Real.cos (A^4) * Real.sin (A^4) := by
      have := abs_mul (Real.cos (A^4)) (Real.sin (A^4))
      have hh : |Real.cos (A^4)| * |Real.sin (A^4)| ≤ 1 := by
        nlinarith [mul_le_mul (Real.abs_cos_le_one (A^4)) (Real.abs_sin_le_one (A^4)) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)]
      linarith [neg_abs_le (Real.cos (A^4) * Real.sin (A^4))]
    rw [inv_mul_eq_div]
    apply (le_div_iff₀ (by positivity : 0 < A^4)).2
    linarith
  have huB : A*(1/8) ≤ ∫ t in (0:ℝ)..1, p.eval (xval u t)*u t 1 := by
    calc
      _ ≤ A*((∫ t in (0:ℝ)..1, Real.cos (A^4*t)^2) - 1/8) := by gcongr; linarith
      _ = ∫ t in (0:ℝ)..1, A*(Real.cos (A^4*t)^2 - 1/8) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (continuous_const.intervalIntegrable _ _)]
        simp
      _ ≤ _ := intervalIntegral.integral_mono_on (by norm_num)
        (by apply Continuous.intervalIntegrable; fun_prop)
        ((p.continuous.comp (xcont u hu) |>.mul (coordCont u hu 1)).intervalIntegrable _ _)
        (fun t ht => by
          change A*(Real.cos (A^4*t)^2 - 1/8) ≤ p.eval (xval (osc A) t) * osc A t 1
          rw [oscX]
          simp only [osc, show (1:Fin 2) ≠ 0 by decide, if_false]
          have ht' : t ∈ Icc (-R) R := ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have hh := hp t ht'
          have hmul : |(p.eval t - Real.cos (A^4*t)) * Real.cos (A^4*t)| ≤ 1/8 := by
            rw [abs_mul]
            nlinarith [mul_le_mul hh.le (Real.abs_cos_le_one (A^4*t)) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/8)]
          have hx := (abs_le.mp hmul).1
          have hh' : Real.cos (A^4*t)^2 - 1/8 ≤ p.eval t * Real.cos (A^4*t) := by nlinarith
          simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left hh' (show 0 ≤ A by linarith))
  rw [hm] at hvB
  dsimp [A] at huB
  linarith
