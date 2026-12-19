import OMAStatements.S_mo_136223

open Finset Real MeasureTheory Set OMA.S_mo_136223

namespace BesselEval

noncomputable def P (a : ℝ) (n : ℕ) : ℝ := (ascPochhammer ℝ n).eval a
noncomputable def R (a b : ℝ) (n : ℕ) : ℝ := P a n / Gamma (b + n)
noncomputable def D (f : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ range (n+1), (n.choose k : ℝ) * (-1 : ℝ)^k * f k
noncomputable def E (z : ℝ) (n : ℕ) : ℝ := z^n / (n.factorial : ℝ)
noncomputable def K (a b z : ℝ) (n : ℕ) : ℝ := R a b n * E z n

lemma ps (a : ℝ) (n : ℕ) : P a (n+1) = P a n * (a+n) := by
  simp [P, ascPochhammer_succ_right]

lemma gs (b : ℝ) (hb : 0 < b) (n : ℕ) : Gamma (b + (↑(n+1) : ℝ)) = (b+n) * Gamma (b+n) := by
  rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Gamma_add_one (by positivity)]

lemma gp (a : ℝ) (ha : 0 < a) (n : ℕ) : Gamma (a+n) = Gamma a * P a n := by
  induction n with
  | zero => simp [P]
  | succ n ih => rw [gs a ha, ps, ih]; ring

lemma diff (a b : ℝ) (hb : 0 < b) (n : ℕ) : R a b n - R a b (n+1) = (b-a) * R a (b+1) n := by
  unfold R
  rw [ps, gs b hb, show b+1+(n:ℝ) = b+n+1 by ring, Gamma_add_one (by positivity)]
  have h : 0 < Gamma (b+n) := Gamma_pos_of_pos (by positivity)
  field_simp
  ring

lemma ds (f : ℕ → ℝ) (n : ℕ) : D f (n+1) = D (fun k => f k - f (k+1)) n := by
  unfold D
  rw [sum_range_succ', show (n+1).choose 0 = 1 by simp]
  simp only [Nat.cast_one, pow_zero, mul_one, one_mul, Nat.choose_succ_succ, Nat.cast_add, add_mul]
  rw [sum_add_distrib]
  have h : (∑ k ∈ range (n+1), (n.choose (k+1) : ℝ) * (-1:ℝ)^(k+1) * f (k+1)) + f 0 =
      ∑ k ∈ range (n+1), (n.choose k : ℝ) * (-1:ℝ)^k * f k := by
    rw [sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero, zero_mul, zero_mul, add_zero]
    conv_rhs => rw [sum_range_succ']
    simp
  simp_rw [mul_sub, sum_sub_distrib, pow_succ]
  simp only [pow_succ] at h
  have hn : (∑ k ∈ range (n+1), (n.choose k : ℝ) * ((-1:ℝ)^k * -1) * f (k+1)) =
      -(∑ k ∈ range (n+1), (n.choose k : ℝ) * (-1:ℝ)^k * f (k+1)) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intros
    ring
  rw [hn]
  linarith

lemma dr (a b : ℝ) (hb : 0 < b) (n : ℕ) : D (R a b) n = R (b-a) b n := by
  induction n generalizing b with
  | zero => simp [D, R, P]
  | succ n ih =>
    rw [ds]
    simp_rw [diff a b hb]
    have e : D (fun k => (b-a) * R a (b+1) k) n = (b-a) * D (R a (b+1)) n := by
      unfold D
      rw [mul_sum]
      apply sum_congr rfl
      intros
      ring
    rw [e, ih (b+1) (by positivity)]
    unfold R P
    rw [ascPochhammer_succ_left]
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_one, Nat.cast_succ]
    rw [show b + ((n:ℝ)+1) = b+1+n by ring, show b-a+1 = b+1-a by ring, mul_div_assoc]

lemma eSum (z : ℝ) : HasSum (E z) (exp z) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (NormedSpace.expSeries_div_summable z).hasSum

lemma eAbs (z : ℝ) (n : ℕ) : ‖E z n‖ = E |z| n := by
  simp [E, norm_div, norm_pow, Real.norm_eq_abs]

lemma eSumm (z : ℝ) : Summable (fun n => ‖E z n‖) := by
  simp_rw [eAbs]
  exact (eSum |z|).summable

lemma eNonneg {z : ℝ} (hz : 0 ≤ z) (n : ℕ) : 0 ≤ E z n := by unfold E; positivity

lemma kSumm (a b z : ℝ) (hb : 0 < b) : Summable (fun n => ‖K a b z n‖) := by
  let C := 1 + |a| / b
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hG : 0 < Gamma b := Gamma_pos_of_pos hb
  have hR (n : ℕ) : |R a b n| ≤ (Gamma b)⁻¹ * C^n := by
    induction n with
    | zero => simp [R, P, abs_of_pos hG]
    | succ n ih =>
      have hbn : 0 < b + (n:ℝ) := by positivity
      have hGn : 0 < Gamma (b+n) := Gamma_pos_of_pos hbn
      have hre : R a b (n+1) = R a b n * ((a+n)/(b+n)) := by
        unfold R
        rw [ps, gs b hb]
        field_simp
      have hratio : |a+(n:ℝ)| / (b+n) ≤ C := by
        apply (div_le_iff₀ hbn).2
        calc
          |a+(n:ℝ)| ≤ |a| + (n:ℝ) := by simpa using abs_add_le a (n:ℝ)
          _ ≤ C * (b+n) := by
            dsimp [C]
            have hn : 0 ≤ |a| / b * (n:ℝ) := by positivity
            have he : |a| / b * b = |a| := div_mul_cancel₀ _ hb.ne'
            linarith only [hn, he, hb]
      rw [hre, abs_mul, abs_div, abs_of_pos hbn, pow_succ, ← mul_assoc]
      exact mul_le_mul ih hratio (by positivity) (by positivity)
  apply ((eSum (C * |z|)).summable.mul_left (Gamma b)⁻¹).of_norm_bounded
  intro n
  rw [norm_norm, K, norm_mul, eAbs, Real.norm_eq_abs]
  calc
    |R a b n| * E |z| n ≤ ((Gamma b)⁻¹ * C^n) * E |z| n :=
      mul_le_mul_of_nonneg_right (hR n) (eNonneg (abs_nonneg _) n)
    _ = (Gamma b)⁻¹ * E (C * |z|) n := by unfold E; rw [mul_pow]; ring

lemma kEq (a b z : ℝ) : regularizedKummer a b z = ∑' n, K a b z n := by
  unfold regularizedKummer
  congr 1
  ext n
  unfold K R P E
  ring

lemma kt (a b z : ℝ) (hb : 0 < b) :
    exp z * regularizedKummer a b (-z) = regularizedKummer (b-a) b z := by
  rw [kEq, kEq, ← (eSum z).tsum_eq, mul_comm,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (kSumm a b (-z) hb) (eSumm z)]
  apply tsum_congr
  intro n
  unfold K
  rw [← dr a b hb n]
  unfold D
  rw [sum_mul]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n := by simpa using hk
  have hc := Nat.choose_mul_factorial_mul_factorial hk'
  have hc' : (n.choose k : ℝ) * (k.factorial:ℝ) * ((n-k).factorial:ℝ) = (n.factorial:ℝ) := by exact_mod_cast hc
  have hkn : z^k * z^(n-k) = z^n := by rw [← pow_add, Nat.add_sub_of_le hk']
  unfold E
  rw [neg_eq_neg_one_mul, mul_pow]
  have hfn : (n.factorial:ℝ) ≠ 0 := by positivity
  have hfk : (k.factorial:ℝ) ≠ 0 := by positivity
  have hfnk : ((n-k).factorial:ℝ) ≠ 0 := by positivity
  field_simp
  linear_combination (R a b k * (n.choose k : ℝ) * k.factorial * (n-k).factorial) * hkn -
    (R a b k * z^k * z^(n-k)) * hc'

noncomputable def J (b y : ℝ) (k : ℕ) : ℝ := E y k / Gamma (b+k)
noncomputable def H (b x : ℝ) : ℝ := x^(2*b-1) * exp (-x^2)
noncomputable def T (b w t : ℝ) (i : ℕ × ℕ) (x : ℝ) : ℝ := H b x * (E (t*x) i.1 * J b (-(w*x)^2) i.2)
noncomputable def G (b w t x : ℝ) : ℝ := H b x * (exp (t*x) * ∑' k, J b (-(w*x)^2) k)
noncomputable def C (b w t : ℝ) (n : ℕ) : ℝ :=
  Gamma (b+(n:ℝ)/2) * E t n * regularizedKummer (-(n:ℝ)/2) b (w^2)

lemma gLower (b : ℝ) (hb : 0 < b) (k : ℕ) :
    Gamma b * min b 1 ^ k * (k.factorial : ℝ) ≤ Gamma (b+k) := by
  have hd : 0 < min b 1 := lt_min hb one_pos
  induction k with
  | zero => simp
  | succ k ih =>
    rw [gs b hb, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    have hh : min b 1 * ((k:ℝ)+1) ≤ b+k := by
      have h := mul_le_mul_of_nonneg_right (min_le_right b (1:ℝ)) (Nat.cast_nonneg k : 0 ≤ (k:ℝ))
      linarith [min_le_left b (1:ℝ)]
    calc
      _ = (min b 1 * ((k:ℝ)+1)) * (Gamma b * min b 1 ^ k * k.factorial) := by ring
      _ ≤ (b+k) * Gamma (b+k) := mul_le_mul hh ih (by have := Gamma_pos_of_pos hb; positivity) (by positivity)

lemma jBound (b y : ℝ) (hb : 0 < b) (hy : 0 ≤ y) (k : ℕ) :
    ‖J b (-(y^2)) k‖ ≤ (exp (y / sqrt (min b 1)) / Gamma b) * E (y / sqrt (min b 1)) k := by
  let d := min b 1
  let v := y / sqrt d
  have hd : 0 < d := lt_min hb one_pos
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hG := Gamma_pos_of_pos hb
  have hGk : 0 < Gamma (b+k) := Gamma_pos_of_pos (by positivity)
  have hsq : v^2*d = y^2 := by
    dsimp [v]; rw [div_pow, sq_sqrt hd.le, div_mul_cancel₀ _ hd.ne']
  have hk : E v k ≤ exp v := by
    rw [← (eSum v).tsum_eq]
    exact (eSum v).summable.le_tsum k (fun n _ => eNonneg hv n)
  change _ ≤ (exp v / Gamma b) * E v k
  rw [J, norm_div, eAbs, abs_neg, abs_of_nonneg (sq_nonneg y), norm_of_nonneg hGk.le]
  calc
    E (y^2) k / Gamma (b+k) ≤ E (y^2) k / (Gamma b * d^k * k.factorial) :=
      div_le_div_of_nonneg_left (eNonneg (sq_nonneg y) k) (by positivity) (gLower b hb k)
    _ = (E v k / Gamma b) * E v k := by
      unfold E
      rw [← hsq, mul_pow, ← pow_mul, Nat.mul_comm 2 k, pow_mul, pow_two]
      have hf : (k.factorial : ℝ) ≠ 0 := by positivity
      have hdk : d^k ≠ 0 := by positivity
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hk hG.le) (eNonneg hv k)

lemma pt (b w t x : ℝ) (hb : 0 < b) (hw : 0 ≤ w) (hx : 0 < x) :
    (Summable fun i => ‖T b w t i x‖) ∧
    (∑' i, ‖T b w t i x‖) ≤ (Gamma b)⁻¹ * (x^(2*b-1) * exp (-x^2+(|t|+2*(w / sqrt (min b 1)))*x)) := by
  let v := (w*x) / sqrt (min b 1)
  let u := |t| * x
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hG := Gamma_pos_of_pos hb
  have hH : 0 ≤ H b x := by unfold H; positivity
  let B : ℕ × ℕ → ℝ := fun i => E u i.1 * E v i.2
  let c := H b x * (exp v / Gamma b)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hB : Summable B := Summable.mul_of_nonneg (eSum u).summable (eSum v).summable
    (eNonneg hu) (eNonneg hv)
  have hle (i : ℕ × ℕ) : ‖T b w t i x‖ ≤ c * B i := by
    rw [T, norm_mul, norm_mul, norm_of_nonneg hH, eAbs, abs_mul, abs_of_pos hx]
    calc
      _ ≤ H b x * (E u i.1 * ((exp v / Gamma b) * E v i.2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (jBound b (w*x) hb (by positivity) i.2)
          (eNonneg hu _)) hH
      _ = _ := by dsimp [c, B]; ring
  have hs := (hB.mul_left c).of_nonneg_of_le (fun i => norm_nonneg (T b w t i x)) hle
  refine ⟨hs, (hs.tsum_le_tsum hle (hB.mul_left c)).trans_eq ?_⟩
  rw [tsum_mul_left, hB.tsum_prod]
  change c * (∑' n, ∑' k, E u n * E v k) = _
  simp only [tsum_mul_left, (eSum v).tsum_eq, tsum_mul_right, (eSum u).tsum_eq]
  have he : (|t|+2*(w / sqrt (min b 1)))*x = u+v+v := by dsimp [u,v]; ring
  rw [he]
  simp only [exp_add]
  dsimp only [c, H]
  ring

lemma exchange {ι : Type} [Countable ι] {m : Measure ℝ} (F : ι → ℝ → ℝ)
    (hF : ∀ i, Measurable (F i)) {g : ℝ → ℝ} (hg : Integrable g m)
    (h : ∀ᵐ x ∂m, (Summable fun i => ‖F i x‖) ∧ (∑' i, ‖F i x‖) ≤ g x) :
    Integrable (fun x => ∑' i, F i x) m ∧
    (Summable fun i => ‖∫ x, F i x ∂m‖) ∧
    (∫ x, (∑' i, F i x) ∂m) = ∑' i, ∫ x, F i x ∂m := by
  have hf : ∀ i, AEStronglyMeasurable (F i) m := fun i => (hF i).aestronglyMeasurable
  have hn : ∀ i, Measurable (fun x => ‖F i x‖) := fun i => (hF i).norm
  have hs := h.mono fun x hx => hx.1
  have hi : Integrable (fun x => ∑' i, ‖F i x‖) m := by
    apply hg.mono' (Measurable.tsum hn).aestronglyMeasurable
    filter_upwards [h] with x hx
    rw [norm_of_nonneg (tsum_nonneg fun i => norm_nonneg _)]
    exact hx.2
  have hi' : Integrable (fun x => ∑' i, F i x) m := by
    apply hg.mono' (Measurable.tsum hF).aestronglyMeasurable
    filter_upwards [h] with x hx
    exact (norm_tsum_le_tsum_norm hx.1).trans hx.2
  have ht := hasSum_integral_of_dominated_convergence (fun i x => ‖F i x‖) hf
    (fun i => Filter.Eventually.of_forall fun _ => le_rfl) hs hi
    (hs.mono fun x hx => (summable_norm_iff.mp hx).hasSum)
  have ht' := hasSum_integral_of_dominated_convergence (fun i x => ‖F i x‖)
    (fun i => (hn i).aestronglyMeasurable)
    (fun i => Filter.Eventually.of_forall fun x => norm_of_nonneg (norm_nonneg (F i x)) |>.le)
    hs hi (hs.mono fun x hx => hx.hasSum)
  exact ⟨hi', ht'.summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_integral_le_integral_norm _), ht.tsum_eq.symm⟩

lemma envelope (b A : ℝ) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ => x^(2*b-1) * exp (-x^2 + A*x)) (Ioi 0) := by
  have hi := (integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)
    (show -1 < 2*b-1 by linarith)).const_mul (exp (A^2/2))
  apply hi.mono' (by fun_prop)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  have hx' : 0 < x := hx
  rw [norm_of_nonneg (by positivity), mul_left_comm, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hx'.le _)
  apply exp_le_exp.mpr
  nlinarith [sq_nonneg (x-A)]

lemma moment (d : ℝ) (hd : -1 < d) :
    (∫ x in Ioi (0:ℝ), x^d * exp (-x^2)) = Gamma ((d+1)/2) / 2 := by
  simpa only [Real.rpow_two, one_div_mul_eq_div] using
    integral_rpow_mul_exp_neg_rpow (p := 2) (by norm_num) hd

lemma termInt (b w t : ℝ) (hb : 0 < b) (n k : ℕ) :
    (∫ x in Ioi (0:ℝ), T b w t (n,k) x) =
      (Gamma (b+(n:ℝ)/2) * E t n / 2) * K (b+(n:ℝ)/2) b (-(w^2)) k := by
  let d := 2*b-1 + ((n+2*k:ℕ):ℝ)
  have hd : -1 < d := by
    dsimp [d]
    linarith [Nat.cast_nonneg (α := ℝ) (n+2*k)]
  calc
    _ = ∫ x in Ioi (0:ℝ), (E t n * J b (-(w^2)) k) * (x^d * exp (-x^2)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hx' : 0 < x := hx
      unfold T H J E
      dsimp [d]
      rw [rpow_add hx', rpow_natCast, pow_add, pow_mul, mul_pow, mul_pow, ← neg_mul, mul_pow]
      ring
    _ = _ := by
      rw [integral_const_mul, moment d hd]
      have he : (d+1)/2 = b+(n:ℝ)/2+k := by push_cast [d]; ring
      rw [he, gp (b+(n:ℝ)/2) (by positivity)]
      unfold K R J
      ring

lemma pointSum (b w t x : ℝ) (hs : Summable fun i => ‖T b w t i x‖) :
    (∑' i, T b w t i x) = G b w t x := by
  rw [(summable_norm_iff.mp hs).tsum_prod]
  let L := ∑' k, J b (-(w*x)^2) k
  calc
    (∑' n, ∑' k, H b x * (E (t*x) n * J b (-(w*x)^2) k)) =
          ∑' n, H b x * (E (t*x) n * L) := by
      apply tsum_congr
      intro n
      dsimp [L]
      simp only [tsum_mul_left]
    _ = H b x * ((∑' n, E (t*x) n) * L) := by
      rw [tsum_mul_left, tsum_mul_right]
    _ = _ := by rw [(eSum (t*x)).tsum_eq]; rfl

lemma groupSum {A : ℕ × ℕ → ℝ} (hs : Summable fun i => ‖A i‖) :
    (Summable fun n => ‖∑' k, A (n,k)‖) ∧ (∑' i, A i) = ∑' n, ∑' k, A (n,k) := by
  exact ⟨hs.prod.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_tsum_le_tsum_norm (hs.prod_factor n)),
    (summable_norm_iff.mp hs).tsum_prod⟩

lemma normalized (b w t : ℝ) (hb : 0 < b) (hw : 0 ≤ w) :
    IntegrableOn (G b w t) (Ioi 0) ∧ (Summable fun n => |C b w t n|) ∧
    (∫ x in Ioi (0:ℝ), G b w t x) = (exp (-(w^2))/2) * ∑' n, C b w t n := by
  obtain ⟨hi, hs, he⟩ := exchange (m := volume.restrict (Ioi 0)) (T b w t)
    (fun i => by unfold T H J E; fun_prop)
    ((envelope b (|t|+2*(w / sqrt (min b 1))) hb).const_mul (Gamma b)⁻¹)
    (by filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
        exact pt b w t x hb hw hx)
  have hpoint : EqOn (fun x => ∑' i, T b w t i x) (G b w t) (Ioi 0) :=
    fun x hx => pointSum b w t x (pt b w t x hb hw hx).1
  refine ⟨IntegrableOn.congr_fun hi hpoint measurableSet_Ioi, ?_⟩
  obtain ⟨hs', he'⟩ := groupSum hs
  have hrow (n : ℕ) : (∑' k, ∫ x in Ioi (0:ℝ), T b w t (n,k) x) = (exp (-(w^2))/2) * C b w t n := by
    simp_rw [termInt b w t hb n, tsum_mul_left, ← kEq]
    have hz := kt (b+(n:ℝ)/2) b (w^2) hb
    rw [show b-(b+(n:ℝ)/2) = -(n:ℝ)/2 by ring] at hz
    rw [C, ← hz]
    have hex : exp (-(w^2)) * exp (w^2) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    calc
      _ = (exp (-(w^2)) * exp (w^2)) * (Gamma (b+(n:ℝ)/2) * E t n / 2 *
        regularizedKummer (b+(n:ℝ)/2) b (-(w^2))) := by rw [hex, one_mul]
      _ = _ := by ring
  simp_rw [hrow] at hs' he'
  refine ⟨?_, ?_⟩
  · simp_rw [norm_mul, Real.norm_eq_abs] at hs'
    exact (summable_mul_left_iff (show |exp (-(w^2))/2| ≠ 0 by positivity)).mp hs'
  · rw [← setIntegral_congr_fun measurableSet_Ioi hpoint, he, he', tsum_mul_left]

end BesselEval

open BesselEval

theorem OMA.solution : type_of% @OMA.S_mo_136223.main := by
  intro p σ μ r hp hσ hr hr1
  let b := p/2
  let q := 1 / (sqrt 2 * σ)
  let w := π*r/q
  let t := 2*q*μ
  have hb : 0 < b := by dsimp [b]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hw : 0 < w := by dsimp [w]; positivity
  have hq2 : q^2 = 1 / (2 * σ^2) := by
    dsimp [q]
    rw [div_pow, one_pow, mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  obtain ⟨hi, hs, he⟩ := normalized b w t hb hw.le
  let B := w^(b-1) / q^b * exp (-(q*μ)^2)
  let f : ℝ → ℝ := fun s => exp (-((s-μ)^2/(2*σ^2))) * besselJ (b-1) (2*π*r*s) * s^b
  have hf : EqOn (fun s => B * G b w t (q*s)) f (Ioi 0) := by
    intro s hs
    have hsp : 0 < s := hs
    have hqs : 0 < q*s := mul_pos hq hsp
    have hws : 2*π*r*s/2 = w*(q*s) := by
      dsimp [w]; field_simp
    have hex : -((s-μ)^2/(2*σ^2)) = -(q*s)^2 + t*(q*s) + -(q*μ)^2 := by
      rw [div_eq_mul_one_div, ← hq2]
      dsimp [t]; ring
    have hpow : s^b = (q*s)^b / q^b := by
      rw [mul_rpow hq.le hsp.le, mul_comm, mul_div_cancel_right₀ _ (rpow_pos_of_pos hq _).ne']
    have hwr : (w*(q*s)).rpow (b-1) = w^(b-1) * (q*s)^(b-1) := mul_rpow hw.le hqs.le
    have hJ : (∑' k, J b (-(w*(q*s))^2) k) =
        ∑' k : ℕ, (-(w*(q*s))^2)^k / ((k.factorial:ℝ)*Gamma (b-1+k+1)) := by
      apply tsum_congr
      intro k
      unfold J E
      rw [div_div, show b-1+(k:ℝ)+1 = b+k by ring]
    dsimp only [B, f, G, H]
    unfold besselJ
    rw [hws, hex, exp_add, exp_add, hpow, hwr, hJ,
      show 2*b-1 = (b-1)+b by ring, rpow_add hqs]
    ring
  have hic : IntegrableOn (fun s => G b w t (q*s)) (Ioi 0) := by
    apply (integrableOn_Ioi_comp_mul_left_iff (G b w t) 0 hq).2
    simpa using hi
  have hfI : IntegrableOn f (Ioi 0) := IntegrableOn.congr_fun (hic.const_mul B) hf measurableSet_Ioi
  have hfE : (∫ s in Ioi (0:ℝ), f s) =
      (w^(b-1) * exp (-(q*μ)^2-w^2) / (2*q^(b-1+2))) * ∑' n, C b w t n := by
    rw [← setIntegral_congr_fun measurableSet_Ioi hf, integral_const_mul,
      integral_comp_mul_left_Ioi (G b w t) 0 hq, mul_zero, smul_eq_mul, he]
    dsimp only [B]
    rw [show -(q*μ)^2-w^2 = -(q*μ)^2 + -(w^2) by ring, exp_add,
      show b-1+2 = b+1 by ring, rpow_add hq, rpow_one]
    ring
  have hc : (fun n : ℕ => Gamma (b - 1 + 1 + (n:ℝ)/2) * t^n *
        regularizedKummer (-(n:ℝ)/2) (b-1+1) (w^2) / (n.factorial:ℝ)) = C b w t := by
    ext n
    rw [sub_add_cancel]
    unfold C E
    ring
  change IntegrableOn f (Ioi 0) ∧ (Summable fun n => |(fun n : ℕ => Gamma (b - 1 + 1 + (n:ℝ)/2) * t^n *
        regularizedKummer (-(n:ℝ)/2) (b-1+1) (w^2) / (n.factorial:ℝ)) n|) ∧ _
  refine ⟨hfI, ?_⟩
  change _ ∧ (2*π/(r^b-1)) * (∫ s in Ioi (0:ℝ), f s) = (2*π/(r^b-1)) *
    (w^(b-1) * exp (-(q*μ)^2-w^2) / (2*q^(b-1+2))) * ∑' n, (fun n : ℕ => Gamma (b - 1 + 1 + (n:ℝ)/2) * t^n *
        regularizedKummer (-(n:ℝ)/2) (b-1+1) (w^2) / (n.factorial:ℝ)) n
  rw [hc, hfE, mul_assoc]
  exact ⟨hs, rfl⟩
