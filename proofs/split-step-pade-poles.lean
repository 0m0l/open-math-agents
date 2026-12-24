import OMAStatements.S_split_step_pade_poles

open OMA.S_split_step_pade_poles

open Polynomial MeasureTheory Filter Topology Asymptotics

namespace SplitStep

/-- `√(1+z) - 1`. -/
noncomputable def u (z : ℂ) : ℂ := (1 + z) ^ (1 / 2 : ℂ) - 1

lemma u_rel (z : ℂ) : u z ^ 2 + 2 * u z = z := by
  have h := Complex.cpow_nat_inv_pow (1 + z) (n := 2) (by norm_num)
  have h2 : ((1 + z) ^ (1 / 2 : ℂ)) ^ 2 = 1 + z := by
    rw [one_div]; exact_mod_cast h
  unfold u
  linear_combination h2

lemma u_zero : u 0 = 0 := by simp [u]

lemma u_cont : ContinuousAt u 0 := by
  unfold u
  have : ContinuousAt (fun z : ℂ => (1 + z) ^ (1 / 2 : ℂ)) 0 := by
    have h : ContinuousAt (fun z : ℂ => 1 + z) 0 := by fun_prop
    exact h.cpow continuousAt_const (by simp)
  exact this.sub continuousAt_const

lemma u_bigO : u =O[𝓝 0] fun z : ℂ => z := by
  have h : Tendsto (fun z => ‖u z + 2‖) (𝓝 0) (𝓝 2) := by
    have := (u_cont.add (continuousAt_const (y := (2 : ℂ)))).norm
    simpa [ContinuousAt, u_zero] using this
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), 1 < ‖u z + 2‖ := h.eventually (lt_mem_nhds (by norm_num))
  refine IsBigO.of_bound 1 ?_
  filter_upwards [h1] with z hz
  have e : ‖z‖ = ‖u z‖ * ‖u z + 2‖ := by
    rw [← norm_mul]; congr 1; linear_combination -u_rel z
  rw [e]
  nlinarith [norm_nonneg (u z)]

lemma poly_O1 (V : ℂ[X]) : (fun z => V.eval z) =O[𝓝 0] fun _ : ℂ => (1 : ℂ) :=
  (V.continuous.continuousAt (x := (0 : ℂ))).isBigO_one ℂ

lemma u_O1 : u =O[𝓝 0] fun _ : ℂ => (1 : ℂ) := u_cont.isBigO_one ℂ

lemma poly_Oz (V : ℂ[X]) (h : V.eval 0 = 0) : (fun z => V.eval z) =O[𝓝 0] fun z : ℂ => z := by
  obtain ⟨W, rfl⟩ : X ∣ V := by rwa [X_dvd_iff, coeff_zero_eq_eval_zero]
  have := (isBigO_refl (fun z : ℂ => z) (𝓝 0)).mul (poly_O1 W)
  simpa using this

/-- polynomial approximations of the square root -/
lemma V_exists (M : ℕ) : ∃ V : ℂ[X], V.eval 0 = 0 ∧
    (fun z => u z - V.eval z) =O[𝓝 0] fun z : ℂ => z ^ M := by
  induction M with
  | zero => exact ⟨0, by simp, by simpa using u_O1⟩
  | succ M ih =>
    obtain ⟨V, h0, hV⟩ := ih
    refine ⟨C (1 / 2) * (X - V ^ 2), by simp [h0], ?_⟩
    have h1 : (fun z => u z + V.eval z) =O[𝓝 0] fun z : ℂ => z := u_bigO.add (poly_Oz V h0)
    have h2 := (hV.mul h1).const_mul_left (-1 / 2 : ℂ)
    refine (h2.congr_left ?_).congr_right ?_
    · intro z
      simp only [eval_mul, eval_C, eval_sub, eval_X, eval_pow]
      linear_combination (-1 / 2 : ℂ) * u_rel z
    · intro z; ring

lemma coeff_zero_of_O (M : ℕ) (P : ℂ[X])
    (h : (fun z => P.eval z) =O[𝓝 0] fun z : ℂ => z ^ M) : X ^ M ∣ P := by
  induction M with
  | zero => simp
  | succ m ih =>
    obtain ⟨Q, rfl⟩ := ih (h.trans (by
      have := (isBigO_refl (fun z : ℂ => z ^ m) (𝓝 0)).mul
        ((continuous_id.continuousAt (x := (0 : ℂ))).isBigO_one ℂ)
      simpa [pow_succ] using this))
    have hQ : (fun z => Q.eval z) =O[𝓝[≠] 0] fun z : ℂ => z := by
      obtain ⟨K, hK⟩ := (h.mono (nhdsWithin_le_nhds (s := {0}ᶜ))).bound
      refine IsBigO.of_bound K ?_
      filter_upwards [hK, self_mem_nhdsWithin] with z hz hz0
      have hz0 : z ≠ 0 := hz0
      have hp : 0 < ‖z‖ ^ m := by positivity
      simp only [eval_mul, eval_pow, eval_X, norm_mul, norm_pow, pow_succ] at hz
      refine le_of_mul_le_mul_left ?_ hp
      linarith
    have t1 : Tendsto (fun z => Q.eval z) (𝓝[≠] 0) (𝓝 0) :=
      hQ.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)
    have t2 : Tendsto (fun z => Q.eval z) (𝓝[≠] 0) (𝓝 (Q.eval 0)) :=
      (Q.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
    have h0 := tendsto_nhds_unique t2 t1
    rw [pow_succ]
    exact mul_dvd_mul_left _ (by rwa [X_dvd_iff, coeff_zero_eq_eval_zero])

lemma pow_sub_O (M : ℕ) (V : ℂ[X])
    (hV : (fun z => u z - V.eval z) =O[𝓝 0] fun z : ℂ => z ^ M) (k : ℕ) :
    (fun z => u z ^ k - V.eval z ^ k) =O[𝓝 0] fun z : ℂ => z ^ M := by
  induction k with
  | zero => simpa using isBigO_zero _ _
  | succ k ih =>
    have a := u_O1.mul ih
    have b := hV.mul (poly_O1 (V ^ k))
    simp only [one_mul, mul_one] at a b
    refine (a.add b).congr_left ?_
    intro z
    simp only [eval_pow]
    ring

lemma exp_O (M : ℕ) (V : ℂ[X]) (l : ℂ)
    (hV : (fun z => u z - V.eval z) =O[𝓝 0] fun z : ℂ => z ^ M) :
    (fun z => Complex.exp (l * u z) -
      ∑ k ∈ Finset.range M, l ^ k * V.eval z ^ k / (k.factorial : ℂ)) =O[𝓝 0]
      fun z : ℂ => z ^ M := by
  have ht : Tendsto (fun z => l * u z) (𝓝 0) (𝓝 0) := by
    have := u_cont.tendsto.const_mul l
    simpa [u_zero] using this
  have h1 := (Complex.exp_sub_sum_range_isBigO_pow M).comp_tendsto ht
  have h2 : (fun z => (l * u z) ^ M) =O[𝓝 0] fun z : ℂ => z ^ M :=
    (u_bigO.const_mul_left l).pow M
  have h3 := h1.trans h2
  have h4 : (fun z => ∑ k ∈ Finset.range M,
      (l ^ k / (k.factorial : ℂ)) * (u z ^ k - V.eval z ^ k)) =O[𝓝 0] fun z : ℂ => z ^ M :=
    IsBigO.fun_sum fun k _ => (pow_sub_O M V hV k).const_mul_left _
  refine (h3.add h4).congr_left ?_
  intro z
  simp only [Function.comp, mul_sub, Finset.sum_sub_distrib]
  have : ∑ i ∈ Finset.range M, (l * u z) ^ i / (i.factorial : ℂ)
      = ∑ i ∈ Finset.range M, l ^ i / (i.factorial : ℂ) * u z ^ i :=
    Finset.sum_congr rfl fun i _ => by rw [mul_pow]; ring
  have h' : ∑ i ∈ Finset.range M, l ^ i * V.eval z ^ i / (i.factorial : ℂ)
      = ∑ i ∈ Finset.range M, l ^ i / (i.factorial : ℂ) * V.eval z ^ i :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [this, h']
  ring

/-- the `z^j` coefficient of `q(z) exp(L V(z))`, as a polynomial in `L` -/
noncomputable def F (V : ℂ[X]) (M : ℕ) (q : ℂ[X]) (j : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range M, C ((q * V ^ k).coeff j / (k.factorial : ℂ)) * X ^ k

lemma F_eval (V : ℂ[X]) (M : ℕ) (q : ℂ[X]) (j : ℕ) (l : ℂ) :
    (F V M q j).eval l =
      (∑ k ∈ Finset.range M, C (l ^ k / (k.factorial : ℂ)) * (q * V ^ k)).coeff j := by
  simp only [F, eval_finsetSum, finsetSum_coeff, coeff_C_mul, eval_mul, eval_C, eval_pow, eval_X]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma coeff_big (V : ℂ[X]) (h0 : V.eval 0 = 0) (q : ℂ[X]) (j M : ℕ) (h : j < M) :
    (q * V ^ M).coeff j = 0 := by
  have hV : X ∣ V := by rwa [X_dvd_iff, coeff_zero_eq_eval_zero]
  exact X_pow_dvd_iff.1 ((pow_dvd_pow_of_dvd hV M).mul_left q) j h

lemma F_deriv (V : ℂ[X]) (h0 : V.eval 0 = 0) (M : ℕ) (q : ℂ[X]) (j : ℕ) (h : j < M) :
    derivative (F V M q j) = F V M (q * V) j := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  unfold F
  rw [derivative_sum, Finset.sum_range_succ', Finset.sum_range_succ]
  have e : (q * V * V ^ m).coeff j = 0 := by
    rw [mul_assoc, ← pow_succ']; exact coeff_big V h0 q j _ h
  rw [e]
  simp only [pow_zero, mul_one, derivative_C, zero_div, C_0, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [derivative_C_mul_X_pow]
  have : (q * V * V ^ k) = q * V ^ (k + 1) := by ring
  rw [this, Nat.factorial_succ, Nat.add_sub_cancel]
  congr 2
  have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have h2 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast k.succ_ne_zero
  push_cast
  field_simp

lemma F_add (V : ℂ[X]) (M : ℕ) (q r : ℂ[X]) (j : ℕ) :
    F V M (q + r) j = F V M q j + F V M r j := by
  unfold F
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← add_mul, ← C_add, add_mul, coeff_add, add_div]

/-- the operator `D² + 2D` -/
noncomputable def T (P : ℂ[X]) : ℂ[X] := derivative (derivative P) + 2 * derivative P

lemma F_T (V : ℂ[X]) (h0 : V.eval 0 = 0) (M : ℕ) (hV : X ^ M ∣ V ^ 2 + 2 * V - X)
    (q : ℂ[X]) (j : ℕ) (h : j < M) : T (F V M q j) = F V M (q * X) j := by
  have e : T (F V M q j) = F V M (q * X + q * (V ^ 2 + 2 * V - X)) j := by
    unfold T
    rw [F_deriv V h0 M q j h, F_deriv V h0 M _ j h]
    have : q * X + q * (V ^ 2 + 2 * V - X) = q * V * V + (q * V + q * V) := by ring
    rw [this, F_add, F_add]; ring
  rw [e, F_add]
  have : F V M (q * (V ^ 2 + 2 * V - X)) j = 0 := by
    unfold F
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [X_pow_dvd_iff.1 ((hV.mul_left q).mul_right (V ^ k)) j h]
    simp
  rw [this, add_zero]

lemma F_X_succ (V : ℂ[X]) (M : ℕ) (q : ℂ[X]) (j : ℕ) : F V M (q * X) (j + 1) = F V M q j := by
  unfold F
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show q * X * V ^ k = q * V ^ k * X by ring, coeff_mul_X]

lemma F_X_zero (V : ℂ[X]) (M : ℕ) (q : ℂ[X]) : F V M (q * X) 0 = 0 := by
  unfold F
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [show q * X * V ^ k = q * V ^ k * X by ring, coeff_mul_X_zero]; simp

/-- All the algebraic data extracted from the Padé condition. -/
lemma data (t : ℝ) (n : ℕ) (p q : ℂ[X]) (hq0 : q.eval 0 = 1)
    (hpade : (fun z : ℂ => q.eval z * Complex.exp (Complex.I * (t : ℂ) *
        ((1 + z) ^ (1 / 2 : ℂ) - 1)) - p.eval z) =O[𝓝 0] fun z : ℂ => z ^ (2 * n + 1)) :
    ∃ P : ℕ → ℂ[X], P 0 = 1 ∧ T (P 0) = 0 ∧ (∀ j, j + 1 ≤ 2 * n → T (P (j + 1)) = P j) ∧
      (∀ j ≤ 2 * n, (P j).eval 0 = q.coeff j) ∧
      (∀ j ≤ 2 * n, (P j).eval (Complex.I * t) = p.coeff j) := by
  obtain ⟨V, h0, hV⟩ := V_exists (2 * n + 1)
  have hdvd : X ^ (2 * n + 1) ∣ V ^ 2 + 2 * V - X := by
    apply coeff_zero_of_O
    have a := (pow_sub_O _ V hV 2).add (hV.const_mul_left 2)
    refine a.neg_left.congr_left ?_
    intro z
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
    linear_combination -u_rel z
  have hP0 : F V (2 * n + 1) q 0 = 1 := by
    unfold F
    rw [Finset.sum_range_succ', Finset.sum_eq_zero]
    · simp [coeff_zero_eq_eval_zero, hq0]
    · intro k _
      rw [coeff_big V h0 q 0 (k + 1) (by omega)]; simp
  refine ⟨F V (2 * n + 1) q, hP0, ?_, ?_, ?_, ?_⟩
  · rw [hP0]; simp [T]
  · intro j hj
    rw [F_T V h0 _ hdvd q _ (by omega), F_X_succ]
  · intro j _
    rw [F_eval, Finset.sum_range_succ', Finset.sum_eq_zero]
    · simp
    · intro k _; simp
  · intro j hj
    rw [F_eval]
    have key : X ^ (2 * n + 1) ∣ p - ∑ k ∈ Finset.range (2 * n + 1),
        C ((Complex.I * t) ^ k / (k.factorial : ℂ)) * (q * V ^ k) := by
      apply coeff_zero_of_O
      have a := (poly_O1 q).mul (exp_O _ V (Complex.I * t) hV)
      simp only [one_mul] at a
      refine (a.sub hpade).congr_left ?_
      intro z
      simp only [eval_sub, eval_finsetSum, eval_mul, eval_C, eval_pow, u, mul_sub, Finset.mul_sum]
      have : ∑ i ∈ Finset.range (2 * n + 1), eval z q *
            ((Complex.I * t) ^ i * eval z V ^ i / (i.factorial : ℂ))
          = ∑ i ∈ Finset.range (2 * n + 1), (Complex.I * t) ^ i / (i.factorial : ℂ) *
            (eval z q * eval z V ^ i) :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [this]
      ring
    have := X_pow_dvd_iff.1 key j (by omega)
    rw [coeff_sub, sub_eq_zero] at this
    exact this.symm

noncomputable def ev (P : ℂ[X]) (x s : ℝ) : ℂ :=
  P.eval (Complex.I * s - x) * Complex.exp (Complex.I * s - x)

/-- product measure on `(0,∞) × (0,t]` -/
noncomputable def mu (t : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioc 0 t))

noncomputable def ker (P Q : ℂ[X]) (z : ℝ × ℝ) : ℂ :=
  ev P z.1 z.2 * (starRingEnd ℂ) (ev Q z.1 z.2)

noncomputable def ip (t : ℝ) (P Q : ℂ[X]) : ℂ := ∫ z, ker P Q z ∂(mu t)

lemma bound (t : ℝ) (P : ℂ[X]) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x s : ℝ, 0 ≤ x → 0 ≤ s → s ≤ t →
    ‖P.eval (Complex.I * s - x)‖ ≤ K * Real.exp (x / 4) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨a, ha, hA⟩ := hP
    obtain ⟨b, hb, hB⟩ := hQ
    refine ⟨a + b, by positivity, fun x s hx hs hst => ?_⟩
    rw [eval_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hA x s hx hs hst) (hB x s hx hs hst))
  | monomial k a =>
    refine ⟨‖a‖ * (4 ^ k * k.factorial * Real.exp (t / 4)), ?_, fun x s hx hs hst => ?_⟩
    · positivity
    · have h1 : ‖Complex.I * s - x‖ ≤ t + x := by
        refine (norm_sub_le _ _).trans ?_
        simp [abs_of_nonneg hx, abs_of_nonneg hs, hst]
      have h0 : 0 ≤ t + x := by linarith
      have h2 := Real.pow_div_factorial_le_exp ((t + x) / 4) (by positivity) k
      have hk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
      rw [div_le_iff₀ hk, div_pow, div_le_iff₀ (by positivity)] at h2
      rw [eval_monomial, norm_mul, norm_pow, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc ‖Complex.I * s - x‖ ^ k ≤ (t + x) ^ k := pow_le_pow_left₀ (norm_nonneg _) h1 k
        _ ≤ _ := h2
        _ = _ := by rw [add_div, Real.exp_add]; ring

lemma ker_bound (t : ℝ) (P Q : ℂ[X]) : ∃ K : ℝ, ∀ x s : ℝ, 0 ≤ x → 0 ≤ s → s ≤ t →
    ‖ker P Q (x, s)‖ ≤ K * Real.exp (-1 * x) := by
  obtain ⟨a, ha, hA⟩ := bound t P
  obtain ⟨b, hb, hB⟩ := bound t Q
  refine ⟨a * b, fun x s hx hs hst => ?_⟩
  have e : ‖Complex.exp (Complex.I * s - x)‖ = Real.exp (-x) := by
    rw [Complex.norm_exp]; simp
  simp only [ker, ev, norm_mul, RCLike.norm_conj, e]
  calc _ ≤ (a * Real.exp (x / 4) * Real.exp (-x)) * (b * Real.exp (x / 4) * Real.exp (-x)) := by
        gcongr
        · exact hA x s hx hs hst
        · exact hB x s hx hs hst
    _ = a * b * Real.exp (-(3 / 2) * x) := by
        have : Real.exp (-(3 / 2) * x) = Real.exp (x / 4) * Real.exp (-x) *
          (Real.exp (x / 4) * Real.exp (-x)) := by
          simp only [← Real.exp_add]; congr 1; ring
        rw [this]; ring
    _ ≤ _ := by gcongr; norm_num

lemma ev_cont (P : ℂ[X]) : Continuous fun z : ℝ × ℝ => ev P z.1 z.2 := by
  unfold ev; fun_prop

lemma ker_cont (P Q : ℂ[X]) : Continuous (ker P Q) :=
  (ev_cont P).mul (Complex.continuous_conj.comp (ev_cont Q))

lemma ker_int (t : ℝ) (P Q : ℂ[X]) : Integrable (ker P Q) (mu t) := by
  obtain ⟨K, hK⟩ := ker_bound t P Q
  have h1 : Integrable (fun x : ℝ => K * Real.exp (-1 * x)) (volume.restrict (Set.Ioi 0)) :=
    (integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul K
  have h2 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.Ioc 0 t)) :=
    integrable_const _
  have h3 := h1.mul_prod h2
  refine Integrable.mono' h3 (ker_cont P Q).aestronglyMeasurable ?_
  rw [mu, Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with z hz
  have := hK z.1 z.2 (le_of_lt hz.1) (le_of_lt hz.2.1) hz.2.2
  simpa using this

lemma ip_add_left (t : ℝ) (P Q R : ℂ[X]) : ip t (P + Q) R = ip t P R + ip t Q R := by
  unfold ip
  rw [← integral_add (ker_int t P R) (ker_int t Q R)]
  congr 1; ext z; simp only [ker, ev, eval_add]; ring

lemma ip_C_left (t : ℝ) (c : ℂ) (P R : ℂ[X]) : ip t (C c * P) R = c * ip t P R := by
  unfold ip
  rw [← integral_const_mul]
  congr 1; ext z; simp only [ker, ev, eval_mul, eval_C]; ring

lemma ip_conj (t : ℝ) (P Q : ℂ[X]) : ip t P Q = (starRingEnd ℂ) (ip t Q P) := by
  unfold ip
  rw [← integral_conj]
  congr 1; ext z; simp only [ker, map_mul, Complex.conj_conj]; ring

lemma ip_add_right (t : ℝ) (P Q R : ℂ[X]) : ip t R (P + Q) = ip t R P + ip t R Q := by
  rw [ip_conj, ip_add_left, map_add, ← ip_conj, ← ip_conj]

lemma ip_C_right (t : ℝ) (c : ℂ) (P R : ℂ[X]) :
    ip t R (C c * P) = (starRingEnd ℂ) c * ip t R P := by
  rw [ip_conj, ip_C_left, map_mul, ← ip_conj]

lemma ip_zero_left (t : ℝ) (R : ℂ[X]) : ip t 0 R = 0 := by
  have := ip_C_left t 0 0 R
  simpa using this

lemma ip_zero_right (t : ℝ) (R : ℂ[X]) : ip t R 0 = 0 := by
  rw [ip_conj, ip_zero_left, map_zero]

lemma ip_pos (t : ℝ) (ht : 0 < t) (P : ℂ[X]) (hP : P ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ip t P P = r := by
  have e : ∀ z, ker P P z = ((‖ev P z.1 z.2‖ ^ 2 : ℝ) : ℂ) := by
    intro z; simp only [ker]; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hi : Integrable (fun z : ℝ × ℝ => ‖ev P z.1 z.2‖ ^ 2) (mu t) := by
    have := (ker_int t P P).norm
    refine this.congr (Eventually.of_forall fun z => ?_)
    simp [e]
  refine ⟨∫ z, ‖ev P z.1 z.2‖ ^ 2 ∂(mu t), ?_, ?_⟩
  · have h0 : 0 ≤ ∫ z, ‖ev P z.1 z.2‖ ^ 2 ∂(mu t) := integral_nonneg fun z => by positivity
    refine lt_of_le_of_ne h0 fun h => hP ?_
    have h1 := (integral_eq_zero_iff_of_nonneg (fun z => by positivity) hi).1 h.symm
    have h2 : (fun z : ℝ × ℝ => ‖ev P z.1 z.2‖ ^ 2) =ᵐ[volume.restrict
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) t)] 0 := by
      unfold mu at h1
      rw [Measure.prod_restrict] at h1
      exact ae_restrict_of_ae_restrict_of_subset
        (Set.prod_mono subset_rfl Set.Ioo_subset_Ioc_self) h1
    have h3 := Measure.eqOn_open_of_ae_eq h2 (isOpen_Ioi.prod isOpen_Ioo)
      ((ev_cont P).norm.pow 2).continuousOn continuousOn_const
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hinf : (Set.Ioi (0 : ℝ)).Infinite := Set.Ioi_infinite 0
    have inj : Set.InjOn (fun x : ℝ => Complex.I * ((t / 2 : ℝ) : ℂ) - x) (Set.Ioi 0) := by
      intro x _ y _ hxy
      have : (x : ℂ) = y := by simpa using hxy
      exact_mod_cast this
    refine (hinf.image inj).mono ?_
    rintro _ ⟨x, hx, rfl⟩
    have := h3 (show ((x, t / 2) : ℝ × ℝ) ∈ _ from ⟨hx, by constructor <;> simp <;> linarith⟩)
    simpa [ev, Complex.exp_ne_zero] using this
  · unfold ip
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall e)

/-- derivative of `e^L P(L)` -/
noncomputable def D (P : ℂ[X]) : ℂ[X] := derivative P + P

lemma ev_ds (P : ℂ[X]) (x s : ℝ) :
    HasDerivAt (fun s : ℝ => ev P x s) (Complex.I * ev (D P) x s) s := by
  have h1 : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ) - x) Complex.I s := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I).sub_const (x : ℂ)
  have h2 := (P.hasDerivAt (Complex.I * s - x)).comp s h1
  have h3 := h2.mul h1.cexp
  refine h3.congr_deriv ?_
  simp only [ev, D, eval_add, Function.comp]; ring

lemma ev_dx (P : ℂ[X]) (x s : ℝ) :
    HasDerivAt (fun x : ℝ => ev P x s) (-ev (D P) x s) x := by
  have h1 : HasDerivAt (fun x : ℝ => Complex.I * (s : ℂ) - x) (-1) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_sub (Complex.I * (s : ℂ))
  have h2 := (P.hasDerivAt (Complex.I * s - x)).comp x h1
  have h3 := h2.mul h1.cexp
  refine h3.congr_deriv ?_
  simp only [ev, D, eval_add, Function.comp]; ring

lemma ip_green (t : ℝ) (ht : 0 < t) (P Q : ℂ[X]) :
    ip t (D (D P)) Q - ip t P (D (D Q)) =
      -Complex.I * (P.eval (Complex.I * t) * (starRingEnd ℂ) (Q.eval (Complex.I * t))
        - P.eval 0 * (starRingEnd ℂ) (Q.eval 0)) := by
  have hint := (ker_int t (D (D P)) Q).sub (ker_int t P (D (D Q)))
  unfold ip
  rw [← integral_sub (ker_int t (D (D P)) Q) (ker_int t P (D (D Q)))]
  set W : ℝ → ℂ := fun x => ∫ s in Set.Ioc 0 t, (ker (D (D P)) Q (x, s) - ker P (D (D Q)) (x, s))
    with hW
  have e1 : ∫ z, (ker (D (D P)) Q z - ker P (D (D Q)) z) ∂(mu t) = ∫ x in Set.Ioi 0, W x :=
    integral_prod _ hint
  have hWi : IntegrableOn W (Set.Ioi 0) := hint.integral_prod_left
  -- inner integral
  have hWv : ∀ x, W x = -Complex.I * ((ker (D P) Q (x, t) + ker P (D Q) (x, t))
      - (ker (D P) Q (x, 0) + ker P (D Q) (x, 0))) := by
    intro x
    have hd : ∀ s ∈ Set.uIcc 0 t, HasDerivAt
        (fun s : ℝ => -Complex.I * (ker (D P) Q (x, s) + ker P (D Q) (x, s)))
        (ker (D (D P)) Q (x, s) - ker P (D (D Q)) (x, s)) s := by
      intro s _
      have a := (ev_ds (D P) x s).mul (ev_ds Q x s).star
      have b := (ev_ds P x s).mul (ev_ds (D Q) x s).star
      refine ((a.add b).const_mul (-Complex.I)).congr_deriv ?_
      simp only [ker, ← starRingEnd_apply, map_mul, Complex.conj_I]
      linear_combination (-(ev (D (D P)) x s * (starRingEnd ℂ) (ev Q x s))
        + ev P x s * (starRingEnd ℂ) (ev (D (D Q)) x s)) * Complex.I_mul_I
    have hc : Continuous fun s : ℝ => ker (D (D P)) Q (x, s) - ker P (D (D Q)) (x, s) :=
      ((ker_cont _ _).comp (by fun_prop)).sub ((ker_cont _ _).comp (by fun_prop))
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 t)
    rw [hW]
    simp only
    rw [← intervalIntegral.integral_of_le ht.le, this]
    ring
  set R : ℝ → ℂ := fun x => Complex.I * (ker P Q (x, t) - ker P Q (x, 0)) with hR
  have kd : ∀ x s : ℝ, HasDerivAt (fun x => ker P Q (x, s))
      (-(ker (D P) Q (x, s) + ker P (D Q) (x, s))) x := by
    intro x s
    refine ((ev_dx P x s).mul (ev_dx Q x s).star).congr_deriv ?_
    simp only [ker, ← starRingEnd_apply, map_neg]; ring
  have hRd : ∀ x, HasDerivAt R (W x) x := by
    intro x
    refine (((kd x t).sub (kd x 0)).const_mul Complex.I).congr_deriv ?_
    rw [hWv]; ring
  have kt : ∀ s, 0 ≤ s → s ≤ t → Tendsto (fun x => ker P Q (x, s)) atTop (𝓝 0) := by
    intro s hs hst
    obtain ⟨K, hK⟩ := ker_bound t P Q
    have : Tendsto (fun x : ℝ => K * Real.exp (-1 * x)) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul K
      simpa using this
    refine squeeze_zero_norm' ?_ this
    filter_upwards [eventually_ge_atTop 0] with x hx using hK x s hx hs hst
  have hRt : Tendsto R atTop (𝓝 0) := by
    simpa using ((kt t ht.le le_rfl).sub (kt 0 le_rfl ht.le)).const_mul Complex.I
  have fin := integral_Ioi_of_hasDerivAt_of_tendsto (hRd 0).continuousAt.continuousWithinAt
    (fun x _ => hRd x) hWi hRt
  have e2 : ∀ s : ℝ, ker P Q (0, s) = P.eval (Complex.I * s) *
      (starRingEnd ℂ) (Q.eval (Complex.I * s)) := by
    intro s
    have : Complex.exp (Complex.I * s) * (starRingEnd ℂ) (Complex.exp (Complex.I * s)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp]; simp
    simp only [ker, ev, map_mul, Complex.ofReal_zero, sub_zero]
    linear_combination (P.eval (Complex.I * s) *
      (starRingEnd ℂ) (Q.eval (Complex.I * s))) * this
  rw [e1, fin, hR]
  simp only [e2, Complex.ofReal_zero, mul_zero]
  ring

lemma D_D (P : ℂ[X]) : D (D P) = T P + P := by
  simp only [D, T, derivative_add]; ring

lemma ip_T (t : ℝ) (ht : 0 < t) (P Q : ℂ[X]) :
    ip t (T P) Q - ip t P (T Q) =
      -Complex.I * (P.eval (Complex.I * t) * (starRingEnd ℂ) (Q.eval (Complex.I * t))
        - P.eval 0 * (starRingEnd ℂ) (Q.eval 0)) := by
  rw [← ip_green t ht, D_D, D_D, ip_add_left, ip_add_right]; ring

lemma T_add (P Q : ℂ[X]) : T (P + Q) = T P + T Q := by
  simp only [T, derivative_add]; ring

lemma T_C (c : ℂ) (P : ℂ[X]) : T (C c * P) = C c * T P := by
  simp only [T, derivative_C_mul]; ring

/-- partial sums `∑_{j<m} c^j P_j` -/
noncomputable def G (P : ℕ → ℂ[X]) (c : ℂ) (m : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.range m, C (c ^ j) * P j

lemma G_succ (P : ℕ → ℂ[X]) (c : ℂ) (m : ℕ) : G P c (m + 1) = G P c m + C (c ^ m) * P m :=
  Finset.sum_range_succ _ _

lemma G_zero (P : ℕ → ℂ[X]) (c : ℂ) : G P c 0 = 0 := Finset.sum_range_zero _

lemma T_G (P : ℕ → ℂ[X]) (c : ℂ) (N : ℕ) (h0 : T (P 0) = 0)
    (h : ∀ j, j + 1 ≤ N → T (P (j + 1)) = P j) (m : ℕ) (hm : m ≤ N) :
    T (G P c (m + 1)) = C c * G P c m := by
  induction m with
  | zero => rw [G_succ, G_zero, zero_add, T_C, h0]; simp
  | succ m ih =>
    rw [G_succ, T_add, ih (by omega), T_C, h m hm, G_succ, pow_succ, C_mul]; ring

lemma G_ne (P : ℕ → ℂ[X]) (c : ℂ) (hc : c ≠ 0) (N : ℕ) (h1 : P 0 = 1) (h0 : T (P 0) = 0)
    (h : ∀ j, j + 1 ≤ N → T (P (j + 1)) = P j) (m : ℕ) (hm : m ≤ N) :
    G P c (m + 1) ≠ 0 := by
  induction m with
  | zero => rw [G_succ, G_zero, h1]; simp
  | succ m ih =>
    intro e
    have := T_G P c N h0 h (m + 1) hm
    rw [e] at this
    have z : T 0 = 0 := by simp [T]
    rw [z] at this
    rcases mul_eq_zero.1 this.symm with a | a
    · exact hc (C_eq_zero.1 a)
    · exact ih (by omega) a

lemma ip_G_left (t : ℝ) (P : ℕ → ℂ[X]) (c : ℂ) (m : ℕ) (R : ℂ[X])
    (h : ∀ j < m, ip t (P j) R = 0) : ip t (G P c m) R = 0 := by
  induction m with
  | zero => rw [G_zero, ip_zero_left]
  | succ m ih =>
    rw [G_succ, ip_add_left, ih fun j hj => h j (by omega), ip_C_left, h m (by omega)]; simp

lemma ip_G_right (t : ℝ) (P : ℕ → ℂ[X]) (c : ℂ) (m : ℕ) (R : ℂ[X])
    (h : ∀ j < m, ip t R (P j) = 0) : ip t R (G P c m) = 0 := by
  rw [ip_conj, ip_G_left t P c m R fun j hj => by rw [ip_conj, h j hj, map_zero], map_zero]

lemma G_eval (P : ℕ → ℂ[X]) (r : ℂ[X]) (c l : ℂ) (n : ℕ) (hr : r.natDegree ≤ n)
    (h : ∀ j ≤ n, (P j).eval l = r.coeff j) : (G P c (n + 1)).eval l = r.eval c := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hr), G, eval_finsetSum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [eval_mul, eval_C, h j (by have := Finset.mem_range.1 hj; omega), mul_comm]

theorem final (t : ℝ) (ht : 0 < t) (n : ℕ) (p q : ℂ[X])
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) (hq0 : q.eval 0 = 1)
    (hpade : (fun z : ℂ => q.eval z * Complex.exp (Complex.I * (t : ℂ) *
        ((1 + z) ^ (1 / 2 : ℂ) - 1)) - p.eval z) =O[𝓝 0] fun z : ℂ => z ^ (2 * n + 1))
    (c : ℂ) (hc : q.eval c = 0) : c.im < 0 := by
  obtain ⟨P, h1, hT0, hT, hz, ht'⟩ := data t n p q hq0 hpade
  have hc0 : c ≠ 0 := by rintro rfl; rw [hq0] at hc; exact one_ne_zero hc
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    rcases n with _ | m
    · exfalso
      rw [eq_C_of_natDegree_le_zero hq, eval_C] at hq0 hc
      rw [hq0] at hc; exact one_ne_zero hc
    · exact ⟨m, rfl⟩
  set n := m + 1 with hn
  -- orthogonality
  have orth : ∀ k a, n ≤ a → a + k < 2 * n → ip t (P a) (P k) = 0 := by
    intro k
    induction k with
    | zero =>
      intro a ha hk
      have := ip_T t ht (P (a + 1)) (P 0)
      rw [hT a (by omega), hT0, ip_zero_right, hz (a + 1) (by omega), ht' (a + 1) (by omega),
        coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < a + 1),
        coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < a + 1)] at this
      simpa using this
    | succ k ih =>
      intro a ha hk
      have := ip_T t ht (P (a + 1)) (P (k + 1))
      rw [hT a (by omega), hT k (by omega), ih (a + 1) (by omega) (by omega),
        hz (a + 1) (by omega), ht' (a + 1) (by omega),
        coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < a + 1),
        coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < a + 1)] at this
      simpa using this
  have on : ∀ k < n, ip t (P n) (P k) = 0 := fun k hk => orth k n le_rfl (by omega)
  have on' : ∀ k < n, ip t (P k) (P n) = 0 := fun k hk => by rw [ip_conj, on k hk, map_zero]
  have e0 : (G P c (n + 1)).eval 0 = 0 := by
    rw [G_eval P q c 0 n hq fun j hj => hz j (by omega), hc]
  have et : (G P c (n + 1)).eval (Complex.I * t) = p.eval c :=
    G_eval P p c _ n hp fun j hj => ht' j (by omega)
  have hTG := T_G P c (2 * n) hT0 hT n (by omega)
  obtain ⟨r, hr, hrG⟩ := ip_pos t ht (G P c n) (G_ne P c hc0 (2 * n) h1 hT0 hT m (by omega))
  have main := ip_T t ht (G P c (n + 1)) (G P c (n + 1))
  rw [hTG, e0, et, ip_C_left, ip_C_right, G_succ P c n, ip_add_left, ip_add_right, ip_C_left,
    ip_C_right, hrG, ip_G_left t P c n _ on', ip_G_right t P c n _ on, Complex.mul_conj] at main
  have im := congrArg Complex.im main
  simp at im
  have hns := Complex.normSq_nonneg (p.eval c)
  have key : 2 * c.im * r = -Complex.normSq (p.eval c) := by linarith
  have hle : c.im ≤ 0 := by
    by_contra hcon
    have := mul_pos (not_le.1 hcon) hr
    linarith
  refine lt_of_le_of_ne hle fun hi => ?_
  have hpc : p.eval c = 0 := by
    rw [hi] at key
    exact Complex.normSq_eq_zero.1 (by linarith)
  have van : ∀ k < n, ip t (G P c n) (P k) = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      have := ip_T t ht (G P c (n + 1)) (P 0)
      rw [hTG, e0, et, hpc, hT0, ip_zero_right, ip_C_left] at this
      simpa [hc0] using this
    | succ k ih =>
      intro hk
      have := ip_T t ht (G P c (n + 1)) (P (k + 1))
      rw [hTG, e0, et, hpc, hT k (by omega), ip_C_left, G_succ P c n, ip_add_left, ip_C_left,
        on k (by omega), ih (by omega)] at this
      simpa [hc0] using this
  have := ip_G_right t P c n _ van
  rw [hrG] at this
  exact hr.ne' (by exact_mod_cast this)

end SplitStep

theorem OMA.solution : type_of% @OMA.S_split_step_pade_poles.main := by
  intro t ht n p q hp hq hq0 hpade c hc
  exact SplitStep.final t ht n p q hp hq hq0 hpade c hc
