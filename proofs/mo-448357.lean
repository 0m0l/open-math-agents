import OMAStatements.S_mo_448357

namespace OMA.S_mo_448357
open MeasureTheory Real

lemma memI (u b : ℝ) (m : ℤ) (h1 : |b - m*π| ≤ π/2) (h2 : |Real.sin b| < u) :
    b ∈ Set.Ioo (m*π - π*u/2) (m*π + π*u/2) := by
  have hs : |Real.sin (b - m*π)| = |Real.sin b| := by
    rw [Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have := Real.mul_abs_le_abs_sin h1
  rw [hs] at this
  have hpi := Real.pi_pos
  have : |b - m*π| < π*u/2 := by
    have h3 : 2 / π * |b - m*π| < u := lt_of_le_of_lt this h2
    rw [div_mul_eq_mul_div, div_lt_iff₀ hpi] at h3
    linarith
  rw [abs_lt] at this
  constructor <;> linarith

lemma angle (ψ u : ℝ) (hu : 0 ≤ u) :
    unifAngle {a | |Real.sin (a + ψ)| < u} ≤ ENNReal.ofReal (3/2 * u) := by
  have hpi := Real.pi_pos
  set n : ℤ := ⌊ψ/π + 1/2⌋ with hn
  have hn1 : (n:ℝ) ≤ ψ/π + 1/2 := Int.floor_le _
  have hn2 : ψ/π + 1/2 < n + 1 := Int.lt_floor_add_one _
  have e1 : (n:ℝ)*π ≤ ψ + π/2 := by
    have := mul_le_mul_of_nonneg_right hn1 hpi.le
    rw [add_mul, div_mul_cancel₀ _ hpi.ne'] at this; linarith
  have e2 : ψ + π/2 < (n:ℝ)*π + π := by
    have := mul_lt_mul_of_pos_right hn2 hpi
    rw [add_mul, div_mul_cancel₀ _ hpi.ne'] at this; linarith
  let I : ℤ → Set ℝ := fun m => Set.Ioo (m*π - π*u/2) (m*π + π*u/2)
  have hsub : {a | |Real.sin (a + ψ)| < u} ∩ Set.Ico 0 (2*π) ⊆
      (fun a => a + ψ) ⁻¹' (I n ∪ I (n+1) ∪ I (n+2)) := by
    rintro a ⟨ha, ha0, ha1⟩
    simp only [Set.mem_setOf_eq] at ha
    simp only [Set.mem_preimage, Set.mem_union]
    by_cases c1 : a + ψ < n*π + π/2
    · left; left
      apply memI u _ n _ ha
      rw [abs_le]; constructor <;> linarith
    by_cases c2 : a + ψ < n*π + 3*π/2
    · left; right
      apply memI u _ (n+1) _ ha
      push_cast
      rw [abs_le]; constructor <;> nlinarith
    · right
      apply memI u _ (n+2) _ ha
      push_cast
      rw [abs_le]; constructor <;> nlinarith
  have hvol : volume ({a | |Real.sin (a + ψ)| < u} ∩ Set.Ico 0 (2*π)) ≤ ENNReal.ofReal (3*(π*u)) := by
    calc _ ≤ volume ((fun a => a + ψ) ⁻¹' (I n ∪ I (n+1) ∪ I (n+2))) := measure_mono hsub
      _ = volume (I n ∪ I (n+1) ∪ I (n+2)) := measure_preimage_add_right _ _ _
      _ ≤ volume (I n) + volume (I (n+1)) + volume (I (n+2)) := by
          refine (measure_union_le _ _).trans ?_
          gcongr
          exact measure_union_le _ _
      _ = ENNReal.ofReal (3*(π*u)) := by
          have hI : ∀ m : ℤ, volume (I m) = ENNReal.ofReal (π*u) := by
            intro m; simp only [I, Real.volume_Ioo]; congr 1; ring
          have hpu : 0 ≤ π*u := by positivity
          rw [hI, hI, hI, ← ENNReal.ofReal_add hpu hpu, ← ENNReal.ofReal_add (by positivity) hpu]
          congr 1; ring
  unfold unifAngle
  rw [Measure.smul_apply, Measure.restrict_apply' measurableSet_Ico, smul_eq_mul]
  calc _ ≤ ENNReal.ofReal (1 / (2 * π)) * ENNReal.ofReal (3*(π*u)) := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp

def extz {t : ℕ} (x : Fin t → ℝ) : ℕ → ℝ := fun j => if h : j < t then x ⟨j, h⟩ else 0

lemma extz_meas (t : ℕ) : Measurable (extz (t := t)) := by
  apply measurable_pi_lambda
  intro j
  by_cases h : j < t
  · simp only [extz, h, dif_pos]; exact measurable_pi_apply _
  · simp only [extz, h, dif_neg, not_false_eq_true]; exact measurable_const

noncomputable def stp (q : ℝ × ℝ) (a : ℝ) : ℝ × ℝ :=
  let s : ℝ := if q.1 * cos a + q.2 * sin a ≤ 0 then 1 else -1
  (q.1 + s * cos a, q.2 + s * sin a)

noncomputable def gp : ℕ → (ℕ → ℝ) → ℝ × ℝ
  | 0, _ => (0, 0)
  | k+1, θ => stp (gp k θ) (θ k)

lemma gp_congr (k : ℕ) (θ θ' : ℕ → ℝ) (h : ∀ i < k, θ i = θ' i) : gp k θ = gp k θ' := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have := ih (fun i hi => h i (by omega))
    simp only [gp, this, h k (by omega)]

lemma stp_meas : Measurable (fun p : (ℝ × ℝ) × ℝ => stp p.1 p.2) := by
  unfold stp
  have hc : Measurable fun p : (ℝ × ℝ) × ℝ => cos p.2 := Real.measurable_cos.comp measurable_snd
  have hs : Measurable fun p : (ℝ × ℝ) × ℝ => sin p.2 := Real.measurable_sin.comp measurable_snd
  have h1 : Measurable fun p : (ℝ × ℝ) × ℝ => p.1.1 := measurable_fst.fst
  have h2 : Measurable fun p : (ℝ × ℝ) × ℝ => p.1.2 := measurable_fst.snd
  have hS : Measurable fun p : (ℝ × ℝ) × ℝ =>
      (if p.1.1 * cos p.2 + p.1.2 * sin p.2 ≤ 0 then (1:ℝ) else -1) :=
    Measurable.ite (measurableSet_le ((h1.mul hc).add (h2.mul hs)) measurable_const)
      measurable_const measurable_const
  exact (h1.add (hS.mul hc)).prodMk (h2.add (hS.mul hs))

lemma gp_meas (k : ℕ) : Measurable (gp k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    exact stp_meas.comp (ih.prodMk (measurable_pi_apply k))

noncomputable def greedy : Strategy where
  choice n y := decide ((gp n (extz y)).1 * cos (y (Fin.last n)) +
      (gp n (extz y)).2 * sin (y (Fin.last n)) ≤ 0)
  meas n := by
    apply measurable_to_bool
    have h0 := (gp_meas n).comp (extz_meas (n+1))
    have hl : Measurable fun y : Fin (n+1) → ℝ => y (Fin.last n) := measurable_pi_apply _
    have := measurableSet_le (g := fun _ => (0:ℝ)) ((h0.fst.mul (Real.measurable_cos.comp hl)).add
      (h0.snd.mul (Real.measurable_sin.comp hl))) measurable_const
    convert this using 1
    ext y; simp

lemma pos_greedy (θ : ℕ → ℝ) (k : ℕ) : pos greedy θ k = gp k θ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : gp k (extz (fun i : Fin (k+1) => θ i)) = gp k θ :=
      gp_congr _ _ _ (fun i hi => by simp [extz, show i < k+1 by omega])
    rw [pos, ih]
    simp only [gp, greedy, h1, Fin.val_last, stp]
    split_ifs <;> simp_all

instance : IsProbabilityMeasure unifAngle := by
  constructor
  unfold unifAngle
  rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Ico, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
  have := Real.pi_pos
  rw [sub_zero]; field_simp; simp

lemma pi_succ (n : ℕ) (f : (Fin (n+1) → ℝ) → ENNReal) (hf : Measurable f) :
    ∫⁻ y, f y ∂(Measure.pi fun _ => unifAngle) =
      ∫⁻ x, ∫⁻ a, f (Fin.snoc x a) ∂unifAngle ∂(Measure.pi fun _ : Fin n => unifAngle) := by
  have hm := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => unifAngle) (Fin.last n)).symm
  rw [← hm.lintegral_comp hf, lintegral_prod_symm]
  · congr 1; ext x; congr 1; ext a
    congr 1
    simp [MeasurableEquiv.piFinSuccAbove]
    rfl
  · exact (hf.comp (MeasurableEquiv.measurable _)).aemeasurable

def nsq (q : ℝ × ℝ) : ℝ := q.1 ^ 2 + q.2 ^ 2

lemma nsq_stp (q : ℝ × ℝ) (a : ℝ) :
    nsq (stp q a) = nsq q + 1 - 2 * |q.1 * cos a + q.2 * sin a| := by
  have h := Real.cos_sq_add_sin_sq a
  unfold nsq stp
  split_ifs with hd
  · rw [abs_of_nonpos hd]; simp only; nlinarith
  · rw [abs_of_pos (lt_of_not_ge hd)]; simp only; nlinarith

lemma nsq_stp_le (q : ℝ × ℝ) (a : ℝ) : nsq (stp q a) ≤ nsq q + 1 := by
  rw [nsq_stp]; have := abs_nonneg (q.1 * cos a + q.2 * sin a); linarith

lemma step_small (L : ℝ) (hL : 0 ≤ L) (M : ℝ) (q : ℝ × ℝ) (hq : nsq q < M) :
    ∫⁻ a, ENNReal.ofReal (exp (L * nsq (stp q a))) ∂unifAngle ≤
      ENNReal.ofReal (exp (L * (M + 1))) := by
  calc _ ≤ ∫⁻ _, ENNReal.ofReal (exp (L * (M + 1))) ∂unifAngle := by
        apply lintegral_mono; intro a
        apply ENNReal.ofReal_le_ofReal; apply exp_le_exp.mpr
        have := nsq_stp_le q a
        exact mul_le_mul_of_nonneg_left (by linarith) hL
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

lemma step_big (L : ℝ) (hL : 1 ≤ L) (q : ℝ × ℝ) (hq : (6 * exp L) ^ 2 ≤ nsq q) :
    ∫⁻ a, ENNReal.ofReal (exp (L * nsq (stp q a))) ∂unifAngle ≤
      ENNReal.ofReal (exp (L * nsq q)) := by
  set z : ℂ := ⟨q.2, q.1⟩ with hz
  set ψ := Complex.arg z
  have hc : ‖z‖ * cos ψ = q.2 := Complex.norm_mul_cos_arg z
  have hs : ‖z‖ * sin ψ = q.1 := Complex.norm_mul_sin_arg z
  have hn0 : 0 ≤ ‖z‖ := norm_nonneg _
  have hN : ‖z‖ ^ 2 = nsq q := by
    have := Real.cos_sq_add_sin_sq ψ
    unfold nsq; rw [← hc, ← hs]; nlinarith
  have heL := exp_pos L
  have hz6 : 6 * exp L ≤ ‖z‖ := by nlinarith
  have hd : ∀ a, q.1 * cos a + q.2 * sin a = ‖z‖ * sin (a + ψ) := by
    intro a; rw [Real.sin_add, ← hc, ← hs]; ring
  set N := nsq q
  set u := exp (-L) / 3 with hu
  have hu0 : 0 ≤ u := by positivity
  have hLu : exp L * exp (-L) = 1 := by rw [← exp_add]; simp
  set S := {a : ℝ | |sin (a + ψ)| < u}
  have hSm : MeasurableSet S :=
    measurableSet_lt (Real.continuous_sin.comp (continuous_id.add continuous_const)).abs.measurable
      measurable_const
  set A := exp (L * (N + 1))
  set B := exp (-4 * L)
  have hpt : ∀ a, ENNReal.ofReal (exp (L * nsq (stp q a))) ≤
      S.indicator (fun _ => ENNReal.ofReal A) a + ENNReal.ofReal (A * B) := by
    intro a
    rw [nsq_stp, hd]
    by_cases ha : a ∈ S
    · rw [Set.indicator_of_mem ha]
      refine le_trans ?_ le_self_add
      apply ENNReal.ofReal_le_ofReal; apply exp_le_exp.mpr
      have := abs_nonneg (‖z‖ * sin (a + ψ))
      nlinarith
    · rw [Set.indicator_of_notMem ha, zero_add]
      apply ENNReal.ofReal_le_ofReal
      rw [← exp_add]; apply exp_le_exp.mpr
      simp only [S, Set.mem_setOf_eq, not_lt] at ha
      have h2 : 2 ≤ |‖z‖ * sin (a + ψ)| := by
        rw [abs_mul, abs_of_nonneg hn0]
        have : 6 * exp L * u ≤ ‖z‖ * |sin (a + ψ)| :=
          mul_le_mul hz6 ha hu0 hn0
        have : 6 * exp L * u = 2 := by rw [hu]; field_simp; linarith [hLu]
        linarith
      nlinarith
  have hang : unifAngle S ≤ ENNReal.ofReal (3/2 * u) := angle ψ u hu0
  calc _ ≤ ∫⁻ a, (S.indicator (fun _ => ENNReal.ofReal A) a + ENNReal.ofReal (A * B)) ∂unifAngle :=
        lintegral_mono hpt
    _ = ENNReal.ofReal A * unifAngle S + ENNReal.ofReal (A * B) := by
        rw [lintegral_add_right _ measurable_const, lintegral_indicator_const hSm,
          lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal (3/2 * u) + ENNReal.ofReal (A * B) := by gcongr
    _ = ENNReal.ofReal (A * (3/2 * u) + A * B) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (show (0:ℝ) ≤ A by positivity)]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have e1 : A * (3/2 * u) = exp (L * N) / 2 := by
          simp only [A, hu]; rw [show L * (N + 1) = L * N + L by ring, exp_add]
          field_simp; nlinarith [hLu, exp_pos (L*N)]
        have e2 : A * B = exp (L * N) * exp (-(3 * L)) := by
          simp only [A, B]; rw [← exp_add, ← exp_add]; congr 1; ring
        have e3 : exp (-(3 * L)) ≤ 1 / 2 := by
          have h4 : 4 ≤ exp (3 * L) := by linarith [add_one_le_exp (3 * L)]
          rw [exp_neg]
          rw [inv_le_comm₀ (exp_pos _) (by norm_num)]; linarith
        rw [e1, e2]
        have := exp_pos (L * N)
        nlinarith

noncomputable def W (L r : ℝ) (n : ℕ) (x : Fin n → ℝ) : ENNReal :=
  if ∀ k < n, nsq (gp k (extz x)) < r ^ 2 then ENNReal.ofReal (exp (L * nsq (gp n (extz x))))
  else ENNReal.ofReal (exp (L * r ^ 2))

lemma nsq_meas (n k : ℕ) : Measurable fun x : Fin n → ℝ => nsq (gp k (extz x)) := by
  have h := (gp_meas k).comp (extz_meas n)
  unfold nsq
  exact (h.fst.pow_const 2).add (h.snd.pow_const 2)

lemma W_meas (L r : ℝ) (n : ℕ) : Measurable (W L r n) := by
  unfold W
  refine Measurable.ite ?_ ?_ measurable_const
  · have : {x : Fin n → ℝ | ∀ k < n, nsq (gp k (extz x)) < r ^ 2} =
        ⋂ k ∈ Finset.range n, {x | nsq (gp k (extz x)) < r ^ 2} := by ext; simp
    rw [this]
    exact Finset.measurableSet_biInter _ (fun k _ => measurableSet_lt (nsq_meas n k) measurable_const)
  · exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul (nsq_meas n n)))

lemma extz_snoc_lt {n : ℕ} (x : Fin n → ℝ) (a : ℝ) (j : ℕ) (hj : j < n) :
    extz (Fin.snoc x a : Fin (n+1) → ℝ) j = extz x j := by
  simp [extz, hj, Fin.snoc, show j < n + 1 by omega, Fin.castLT]

lemma gp_snoc {n : ℕ} (x : Fin n → ℝ) (a : ℝ) (k : ℕ) (hk : k ≤ n) :
    gp k (extz (Fin.snoc x a : Fin (n+1) → ℝ)) = gp k (extz x) :=
  gp_congr _ _ _ (fun i hi => extz_snoc_lt x a i (by omega))

lemma gp_snoc_succ {n : ℕ} (x : Fin n → ℝ) (a : ℝ) :
    gp (n+1) (extz (Fin.snoc x a : Fin (n+1) → ℝ)) = stp (gp n (extz x)) a := by
  show stp _ _ = _
  rw [gp_snoc x a n le_rfl]
  congr 1
  simp [extz, Fin.snoc]

lemma W_step (L r : ℝ) (hL : 1 ≤ L) (n : ℕ) (x : Fin n → ℝ) :
    ∫⁻ a, W L r (n+1) (Fin.snoc x a) ∂unifAngle ≤
      W L r n x + ENNReal.ofReal (exp (L * ((6 * exp L) ^ 2 + 1))) := by
  by_cases h : ∀ k < n, nsq (gp k (extz x)) < r ^ 2
  · by_cases h2 : nsq (gp n (extz x)) < r ^ 2
    · have hW : ∀ a, W L r (n+1) (Fin.snoc x a) =
          ENNReal.ofReal (exp (L * nsq (stp (gp n (extz x)) a))) := by
        intro a; unfold W
        rw [if_pos, gp_snoc_succ]
        intro k hk
        rw [gp_snoc x a k (by omega)]
        rcases Nat.lt_or_ge k n with hk' | hk'
        · exact h k hk'
        · rw [show k = n by omega]; exact h2
      simp_rw [hW]
      have hWn : W L r n x = ENNReal.ofReal (exp (L * nsq (gp n (extz x)))) := by
        unfold W; rw [if_pos h]
      rw [hWn]
      by_cases h3 : (6 * exp L) ^ 2 ≤ nsq (gp n (extz x))
      · exact (step_big L hL _ h3).trans le_self_add
      · exact (step_small L (by linarith) _ _ (lt_of_not_ge h3)).trans le_add_self
    · have hW : ∀ a, W L r (n+1) (Fin.snoc x a) = ENNReal.ofReal (exp (L * r ^ 2)) := by
        intro a; unfold W
        rw [if_neg]
        intro hh
        have := hh n (by omega)
        rw [gp_snoc x a n le_rfl] at this
        exact h2 this
      simp_rw [hW]
      rw [lintegral_const, measure_univ, mul_one]
      refine le_trans ?_ le_self_add
      unfold W; rw [if_pos h]
      apply ENNReal.ofReal_le_ofReal; apply exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (le_of_not_gt h2) (by linarith)
  · have hW : ∀ a, W L r (n+1) (Fin.snoc x a) = ENNReal.ofReal (exp (L * r ^ 2)) := by
      intro a; unfold W
      rw [if_neg]
      intro hh
      apply h
      intro k hk
      have := hh k (by omega)
      rwa [gp_snoc x a k (by omega)] at this
    simp_rw [hW]
    rw [lintegral_const, measure_univ, mul_one]
    refine le_trans ?_ le_self_add
    unfold W; rw [if_neg h]

lemma W_int (L r : ℝ) (hL : 1 ≤ L) (n : ℕ) :
    ∫⁻ x, W L r n x ∂(Measure.pi fun _ : Fin n => unifAngle) ≤
      1 + n * ENNReal.ofReal (exp (L * ((6 * exp L) ^ 2 + 1))) := by
  induction n with
  | zero =>
    have : ∀ x : Fin 0 → ℝ, W L r 0 x = 1 := by
      intro x; unfold W
      rw [if_pos (fun k hk => absurd hk (Nat.not_lt_zero k))]
      simp [gp, nsq]
    simp_rw [this]
    rw [lintegral_const, measure_univ]; simp
  | succ n ih =>
    rw [pi_succ _ _ (W_meas L r (n+1))]
    calc _ ≤ ∫⁻ x, (W L r n x + ENNReal.ofReal (exp (L * ((6 * exp L) ^ 2 + 1))))
          ∂(Measure.pi fun _ : Fin n => unifAngle) := lintegral_mono (fun x => W_step L r hL n x)
      _ = ∫⁻ x, W L r n x ∂(Measure.pi fun _ : Fin n => unifAngle) +
          ENNReal.ofReal (exp (L * ((6 * exp L) ^ 2 + 1))) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ _ := by
        push_cast; rw [add_mul, one_mul, ← add_assoc]; gcongr

lemma surv_iff (r : ℝ) (t : ℕ) (θ : Fin t → ℝ) :
    Survives greedy r t θ ↔ ∀ k ≤ t, nsq (gp k (extz θ)) < r ^ 2 := by
  unfold Survives; simp only [pos_greedy]; rfl

lemma fail_bound (L r : ℝ) (hL : 1 ≤ L) (t : ℕ) :
    ENNReal.ofReal (exp (L * r ^ 2)) *
      (Measure.pi fun _ : Fin t => unifAngle) {θ | ¬ Survives greedy r t θ} ≤
      1 + t * ENNReal.ofReal (exp (L * ((6 * exp L) ^ 2 + 1))) := by
  refine le_trans ?_ (W_int L r hL t)
  refine le_trans ?_ (mul_meas_ge_le_lintegral (W_meas L r t) (ENNReal.ofReal (exp (L * r ^ 2))))
  refine mul_le_mul_right (measure_mono ?_) _
  intro θ hθ
  simp only [Set.mem_setOf_eq, surv_iff, not_forall, not_lt] at hθ ⊢
  obtain ⟨k, hk, hk2⟩ := hθ
  unfold W
  split_ifs with h
  · apply ENNReal.ofReal_le_ofReal; apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    rcases Nat.lt_or_ge k t with h' | h'
    · exact absurd (h k h') (not_lt.mpr hk2)
    · obtain rfl : k = t := by omega
      exact hk2
  · exact le_rfl

lemma surv_ge (L r : ℝ) (hL : 1 ≤ L) (t : ℕ)
    (h : 1 + t * exp (L * ((6 * exp L) ^ 2 + 1)) ≤ exp (L * r ^ 2) / 2) :
    (2 : ENNReal)⁻¹ ≤ (Measure.pi fun _ : Fin t => unifAngle) {θ | Survives greedy r t θ} := by
  set μ := (Measure.pi fun _ : Fin t => unifAngle)
  set S := {θ | Survives greedy r t θ}
  have hf := fail_bound L r hL t
  have hcS : {θ | ¬ Survives greedy r t θ} = Sᶜ := rfl
  rw [hcS] at hf
  set V := ENNReal.ofReal (exp (L * r ^ 2))
  have hV0 : V ≠ 0 := by simp [V, exp_pos]
  have hVT : V ≠ ⊤ := ENNReal.ofReal_ne_top
  have h1 : 1 + (t : ENNReal) * ENNReal.ofReal (exp (L * ((6 * exp L) ^ 2 + 1))) ≤ V * 2⁻¹ := by
    have : V * 2⁻¹ = ENNReal.ofReal (exp (L * r ^ 2) / 2) := by
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (exp_pos _).le, ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp [V]
    rw [this, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (by norm_num) (by positivity)]
    exact ENNReal.ofReal_le_ofReal h
  have h2 : μ Sᶜ ≤ 2⁻¹ := (ENNReal.mul_le_mul_iff_right hV0 hVT).mp (hf.trans h1)
  have h3 : (1 : ENNReal) ≤ μ S + 2⁻¹ := by
    have := measure_univ_le_add_compl (μ := μ) S
    rw [measure_univ] at this
    exact this.trans (by gcongr)
  rw [← ENNReal.one_sub_inv_two]
  exact tsub_le_iff_right.mpr h3

end OMA.S_mo_448357

open OMA.S_mo_448357 Real MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448357.main) := by
  rintro ⟨c, C, R, hc, hC, hR, h⟩
  set L := C + 1 with hLdef
  have hL : 1 ≤ L := by linarith
  set K := exp (L * ((6 * exp L) ^ 2 + 1)) with hK
  have hK1 : 1 ≤ K := one_le_exp (by positivity)
  set r := R + log (16 * K) with hr
  have hl0 : 0 < log (16 * K) := log_pos (by linarith)
  have hrR : R < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hr2 : log (16 * K) < r ^ 2 := by nlinarith
  have hexr : 16 * K < exp (r ^ 2) := by
    rw [← exp_log (show (0:ℝ) < 16 * K by positivity)]; exact exp_lt_exp.mpr hr2
  set E := exp (L * r ^ 2) with hE
  have hEsplit : E = exp (C * r ^ 2) * exp (r ^ 2) := by
    rw [hE, ← exp_add]; congr 1; ring
  have hC1 : 1 ≤ exp (C * r ^ 2) := one_le_exp (by positivity)
  have hE16 : 16 * K ≤ E := by rw [hEsplit]; nlinarith [exp_pos (r^2)]
  set T := ⌊E / (4 * K)⌋₊ with hT
  have hT1 : (T : ℝ) ≤ E / (4 * K) := Nat.floor_le (by positivity)
  have hT2 : E / (4 * K) - 1 < T := by have := Nat.lt_floor_add_one (E / (4 * K)); linarith
  have hEK : E / (4 * K) ≥ 4 * exp (C * r ^ 2) := by
    rw [ge_iff_le, le_div_iff₀ (by positivity), hEsplit]; nlinarith [exp_pos (C * r ^ 2)]
  -- each P(survive t) ≥ 1/2 for t < T
  have hsurv : ∀ t ∈ Finset.range T, (2 : ENNReal)⁻¹ ≤
      (Measure.pi fun _ : Fin t => unifAngle) {θ | Survives greedy r t θ} := by
    intro t ht
    rw [Finset.mem_range] at ht
    apply surv_ge L r hL t
    have htT : (t : ℝ) ≤ T := by exact_mod_cast ht.le
    have : (t : ℝ) * K ≤ E / 4 := by
      calc (t : ℝ) * K ≤ (E / (4 * K)) * K := by gcongr; linarith
        _ = E / 4 := by field_simp
    rw [← hK, ← hE]; linarith
  have hexp : (T : ENNReal) * 2⁻¹ ≤ expectedExit greedy r := by
    unfold expectedExit
    refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.range T))
    refine le_trans ?_ (Finset.sum_le_sum hsurv)
    simp
  obtain ⟨h1, h2⟩ := h r hrR
  by_cases htop : (⨆ σ : Strategy, expectedExit σ r) = ⊤
  · have : optTime r = 0 := by unfold optTime; rw [htop]; rfl
    rw [this, log_zero] at h1
    have : 0 < c * r ^ 2 := by positivity
    linarith
  · have hle : expectedExit greedy r ≤ ⨆ σ : Strategy, expectedExit σ r := le_iSup (fun σ => expectedExit σ r) greedy
    have hopt : (T : ℝ) / 2 ≤ optTime r := by
      unfold optTime
      have := ENNReal.toReal_mono htop (hexp.trans hle)
      refine le_trans (le_of_eq ?_) this
      simp [ENNReal.toReal_mul, div_eq_mul_inv]
    have hTbig : exp (C * r ^ 2) < (T : ℝ) / 2 := by linarith
    have : C * r ^ 2 < log (optTime r) := by
      rw [lt_log_iff_exp_lt (by linarith [exp_pos (C * r ^ 2)])]; linarith
    linarith
