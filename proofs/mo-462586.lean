import OMAStatements.S_mo_462586

open PowerSeries

lemma ratio_mono (a : ℕ → ℝ) (hpos : ∀ n, 0 < a n)
    (hlc : ∀ n, a (n + 1) ^ 2 ≤ a n * a (n + 2)) :
    ∀ k n, k ≤ n → a (k + 1) * a n ≤ a k * a (n + 1) := by
  intro k n h
  induction n, h using Nat.le_induction with
  | base => exact le_of_eq (mul_comm _ _)
  | succ n hn ih =>
    have h1 := hpos n
    have h2 := hpos (n + 1)
    have h3 := hpos k
    have h4 := hlc n
    have h5 := mul_le_mul_of_nonneg_right ih h2.le
    have h6 := mul_le_mul_of_nonneg_left h4 h3.le
    refine le_of_mul_le_mul_left ?_ h1
    nlinarith

lemma inv_conv (a : ℕ → ℝ) (h0 : a 0 = 1) (M : ℕ) :
    ∑ k ∈ Finset.range (M + 1), coeff k (PowerSeries.mk a)⁻¹ * a (M - k) = if M = 0 then 1 else 0 := by
  have hc : constantCoeff (PowerSeries.mk a) ≠ 0 := by
    simp [h0]
  have h := congrArg (coeff M) (PowerSeries.inv_mul_cancel (PowerSeries.mk a) hc)
  rw [coeff_mul, coeff_one] at h
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simpa using h

lemma kaluza (a : ℕ → ℝ) (h0 : a 0 = 1) (hpos : ∀ n, 0 < a n)
    (hlc : ∀ n, a (n + 1) ^ 2 ≤ a n * a (n + 2)) :
    ∀ n, 1 ≤ n → coeff n (PowerSeries.mk a)⁻¹ ≤ 0 := by
  have hd0 : coeff 0 (PowerSeries.mk a)⁻¹ = 1 := by
    have : constantCoeff (PowerSeries.mk a) ≠ 0 := by simp [h0]
    have h := PowerSeries.constantCoeff_inv (PowerSeries.mk a)
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [h]; simp [h0]
  set d : ℕ → ℝ := fun n => coeff n (PowerSeries.mk a)⁻¹ with hd
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have h1 := inv_conv a h0 1
      simp [Finset.sum_range_succ, h0, hd0] at h1
      have := hpos 1
      show d 1 ≤ 0
      simp only [hd]
      linarith
    · have hI1 := inv_conv a h0 (N + 1)
      have hI0 := inv_conv a h0 N
      have hneg : ∀ k, 1 ≤ k → k ≤ N → d k ≤ 0 := fun k hk hkN => ih k (by omega) hk
      have hI1' : ∑ k ∈ Finset.range (N + 1 + 1), d k * a (N + 1 - k) = 0 := by
        simpa using hI1
      have hI0' : ∑ k ∈ Finset.range (N + 1), d k * a (N - k) = 0 := by
        have : N ≠ 0 := by omega
        simpa [this] using hI0
      rw [Finset.sum_range_succ', Finset.sum_range_succ] at hI1'
      rw [Finset.sum_range_succ'] at hI0'
      have e1 : d 0 = 1 := hd0
      simp only [Nat.add_sub_add_right, Nat.sub_self, Nat.sub_zero, h0, e1, mul_one, one_mul] at hI1' hI0'
      have hb : ∀ k ∈ Finset.range N, a (N + 1) * (d (k + 1) * a (N - (k + 1)))
          ≤ a N * (d (k + 1) * a (N - k)) := by
        intro k hk
        have hk' := Finset.mem_range.mp hk
        have hr := ratio_mono a hpos hlc (N - (k + 1)) N (by omega)
        have he : N - (k + 1) + 1 = N - k := by omega
        rw [he] at hr
        have hdk := hneg (k + 1) (by omega) (by omega)
        have := mul_le_mul_of_nonpos_left hr hdk
        nlinarith
      have hsum := Finset.sum_le_sum hb
      rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
      have hN1 := hpos N
      have hN2 := hpos (N + 1)
      show d (N + 1) ≤ 0
      have h3 : a N * (∑ k ∈ Finset.range N, d (k + 1) * a (N - k)) ≥ - (a (N + 1) * a N) := by
        nlinarith
      have h4 : ∑ k ∈ Finset.range N, d (k + 1) * a (N - k) ≥ - a (N + 1) := by
        by_contra hcon
        push Not at hcon
        have := mul_lt_mul_of_pos_left hcon hN1
        nlinarith
      linarith

/-- coefficients of the series of `(1 - x)^(-1/2)` -/
noncomputable def bco : ℕ → ℝ
  | 0 => 1
  | n + 1 => bco n * (2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))

lemma bco_pos : ∀ n, 0 < bco n := by
  intro n
  induction n with
  | zero => simp [bco]
  | succ n ih =>
    simp only [bco]
    positivity

lemma bco_deriv :
    (1 - X : PowerSeries ℝ) * (C (2 : ℝ) * (d⁄dX ℝ (PowerSeries.mk bco))) = PowerSeries.mk bco := by
  ext n
  rcases n with _ | m
  · simp only [sub_mul, one_mul, map_sub, coeff_zero_X_mul]
    rw [coeff_C_mul, coeff_derivative]
    simp [bco]
  · rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul, coeff_C_mul, coeff_C_mul,
      coeff_derivative, coeff_derivative]
    simp only [coeff_mk, bco]
    push_cast
    field_simp
    ring

lemma bco_sq : (1 - X : PowerSeries ℝ) * (PowerSeries.mk bco * PowerSeries.mk bco) = 1 := by
  have h : d⁄dX ℝ ((1 - X : PowerSeries ℝ) * (PowerSeries.mk bco * PowerSeries.mk bco))
      = d⁄dX ℝ (1 : PowerSeries ℝ) := by
    have hB := bco_deriv
    have e : (C (2 : ℝ) : PowerSeries ℝ) = 2 := map_ofNat C 2
    rw [e] at hB
    simp only [Derivation.leibniz, smul_eq_mul, map_sub, derivative_one, derivative_X]
    linear_combination (PowerSeries.mk bco) * hB
  refine derivative.ext h ?_
  simp [bco]


lemma pow_coeff_nonneg (f : PowerSeries ℝ) (hf : ∀ n, 0 ≤ coeff n f) :
    ∀ (m n : ℕ), 0 ≤ coeff n (f ^ m) := by
  intro m
  induction m with
  | zero =>
    intro n
    simp only [pow_zero, coeff_one]
    split_ifs <;> norm_num
  | succ m ih =>
    intro n
    rw [pow_succ, coeff_mul]
    exact Finset.sum_nonneg (fun p _ => mul_nonneg (ih _) (hf _))

lemma sqrt_series (a : ℕ → ℝ) (h0 : a 0 = 1) (hpos : ∀ n, 0 < a n)
    (hlc : ∀ n, a (n + 1) ^ 2 ≤ a n * a (n + 2)) :
    ∃ s : ℕ → ℝ, (∀ n, 0 ≤ s n) ∧
      ∀ n, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, s p.1 * s p.2 = a n := by
  set A : PowerSeries ℝ := PowerSeries.mk a with hAdef
  have hA : constantCoeff A ≠ 0 := by simp [hAdef, h0]
  have hAinv : A * A⁻¹ = 1 := PowerSeries.mul_inv_cancel A hA
  set C : PowerSeries ℝ := 1 - A⁻¹ with hCdef
  have hc0 : constantCoeff C = 0 := by
    simp [hCdef, hAdef, h0]
  have hCnn : ∀ n, 0 ≤ coeff n C := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [coeff_zero_eq_constantCoeff_apply, hc0]
    · have := kaluza a h0 hpos hlc n hn
      rw [hCdef, map_sub, coeff_one, if_neg (by omega)]
      linarith
  have hsub : HasSubst C := HasSubst.of_constantCoeff_zero' hc0
  set S : PowerSeries ℝ := PowerSeries.subst C (PowerSeries.mk bco) with hSdef
  have hSnn : ∀ n, 0 ≤ coeff n S := by
    intro n
    rw [hSdef, coeff_subst' hsub]
    have hfin := coeff_subst_finite' hsub (PowerSeries.mk bco) n
    rw [finsum_eq_sum _ hfin]
    refine Finset.sum_nonneg (fun m _ => ?_)
    rw [coeff_mk, smul_eq_mul]
    exact mul_nonneg (bco_pos m).le (pow_coeff_nonneg C hCnn m n)
  have h1 : (1 - C) * (S * S) = 1 := by
    have := congrArg (substAlgHom hsub) bco_sq
    simp only [map_mul, map_sub, map_one, substAlgHom_X hsub] at this
    rw [hSdef, ← coe_substAlgHom hsub]
    exact this
  have h2 : S * S = A := by
    have e : 1 - C = A⁻¹ := by rw [hCdef]; ring
    rw [e] at h1
    calc S * S = A * (A⁻¹ * (S * S)) := by rw [← mul_assoc, hAinv, one_mul]
      _ = A := by rw [h1, mul_one]
  refine ⟨fun n => coeff n S, hSnn, fun n => ?_⟩
  have := congrArg (coeff n) h2
  rw [coeff_mul] at this
  simpa [hAdef] using this

open MeasureTheory Set in
lemma G_integrable (β k : ℝ) (hβ : 0 < β) (hk : 0 < k) :
    IntegrableOn (fun t : ℝ => t ^ (β - 1) * Real.exp (-(k * t))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := β - 1) (b := k)
    (by linarith) one_pos hk
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_one, neg_mul]

open MeasureTheory Set in
lemma G_integral (β k : ℝ) (hβ : 0 < β) (hk : 0 < k) :
    ∫ t in Ioi (0 : ℝ), t ^ (β - 1) * Real.exp (-(k * t)) = k ^ (-β) * Real.Gamma β := by
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hβ hk, one_div, Real.inv_rpow hk.le, Real.rpow_neg hk.le]

open MeasureTheory Set in
lemma lin_comb_integral (f1 f2 f3 f4 f5 f6 : ℝ → ℝ) (l : ℝ)
    (h1 : IntegrableOn f1 (Ioi 0)) (h2 : IntegrableOn f2 (Ioi 0)) (h3 : IntegrableOn f3 (Ioi 0))
    (h4 : IntegrableOn f4 (Ioi 0)) (h5 : IntegrableOn f5 (Ioi 0)) (h6 : IntegrableOn f6 (Ioi 0)) :
    (∫ t in Ioi (0 : ℝ), (l ^ 2 * (f1 t - f2 t) - 2 * l * (f3 t - f4 t) + (f5 t - f6 t)))
      = l ^ 2 * ((∫ t in Ioi (0 : ℝ), f1 t) - ∫ t in Ioi (0 : ℝ), f2 t)
        - 2 * l * ((∫ t in Ioi (0 : ℝ), f3 t) - ∫ t in Ioi (0 : ℝ), f4 t)
        + ((∫ t in Ioi (0 : ℝ), f5 t) - ∫ t in Ioi (0 : ℝ), f6 t) := by
  have i12 : Integrable (fun t => f1 t - f2 t) (volume.restrict (Ioi 0)) := h1.sub h2
  have i34 : Integrable (fun t => f3 t - f4 t) (volume.restrict (Ioi 0)) := h3.sub h4
  have i56 : Integrable (fun t => f5 t - f6 t) (volume.restrict (Ioi 0)) := h5.sub h6
  have j12 : Integrable (fun t => l ^ 2 * (f1 t - f2 t)) (volume.restrict (Ioi 0)) :=
    i12.const_mul _
  have j34 : Integrable (fun t => 2 * l * (f3 t - f4 t)) (volume.restrict (Ioi 0)) :=
    i34.const_mul _
  have j : Integrable (fun t => l ^ 2 * (f1 t - f2 t) - 2 * l * (f3 t - f4 t))
      (volume.restrict (Ioi 0)) := j12.sub j34
  rw [integral_add j i56, integral_sub j12 j34, integral_const_mul, integral_const_mul,
    integral_sub h1 h2, integral_sub h3 h4, integral_sub h5 h6]

open MeasureTheory Set in
lemma Delta_logconv (β p r : ℝ) (hβ : 0 < β) (hp : 0 < p) (hr : 1 < r) :
    (r ^ (-β) - (r + p) ^ (-β)) ^ 2 ≤
      ((r - 1) ^ (-β) - (r - 1 + p) ^ (-β)) * ((r + 1) ^ (-β) - (r + 1 + p) ^ (-β)) := by
  have hr1 : 0 < r - 1 := by linarith
  have hr0 : 0 < r := by linarith
  have hGam : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  -- notation
  set G : ℝ → ℝ → ℝ := fun k t => t ^ (β - 1) * Real.exp (-(k * t)) with hG
  have hGi : ∀ k, 0 < k → IntegrableOn (G k) (Ioi 0) := fun k hk => G_integrable β k hβ hk
  have hGint : ∀ k, 0 < k → ∫ t in Ioi (0 : ℝ), G k t = k ^ (-β) * Real.Gamma β :=
    fun k hk => G_integral β k hβ hk
  have main : ∀ l : ℝ, 0 ≤ ((r - 1) ^ (-β) - (r - 1 + p) ^ (-β)) * (l * l)
      + (-2 * ((r ^ (-β) - (r + p) ^ (-β)))) * l + ((r + 1) ^ (-β) - (r + 1 + p) ^ (-β)) := by
    intro l
    set F : ℝ → ℝ := fun t => l ^ 2 * (G (r - 1) t - G (r - 1 + p) t)
        - 2 * l * (G r t - G (r + p) t) + (G (r + 1) t - G (r + 1 + p) t) with hF
    have hFi : IntegrableOn F (Ioi 0) := by
      have a1 := hGi (r - 1) hr1
      have a2 := hGi (r - 1 + p) (by linarith)
      have a3 := hGi r hr0
      have a4 := hGi (r + p) (by linarith)
      have a5 := hGi (r + 1) (by linarith)
      have a6 := hGi (r + 1 + p) (by linarith)
      exact (((a1.sub a2).const_mul (l ^ 2)).sub ((a3.sub a4).const_mul (2 * l))).add (a5.sub a6)
    have hFint : ∫ t in Ioi (0 : ℝ), F t = Real.Gamma β *
        (l ^ 2 * ((r - 1) ^ (-β) - (r - 1 + p) ^ (-β)) - 2 * l * (r ^ (-β) - (r + p) ^ (-β))
          + ((r + 1) ^ (-β) - (r + 1 + p) ^ (-β))) := by
      have a1 := hGi (r - 1) hr1
      have a2 := hGi (r - 1 + p) (by linarith)
      have a3 := hGi r hr0
      have a4 := hGi (r + p) (by linarith)
      have a5 := hGi (r + 1) (by linarith)
      have a6 := hGi (r + 1 + p) (by linarith)
      have := lin_comb_integral (G (r - 1)) (G (r - 1 + p)) (G r) (G (r + p)) (G (r + 1))
        (G (r + 1 + p)) l a1 a2 a3 a4 a5 a6
      simp only [hF]
      rw [this, hGint _ hr1, hGint _ (by linarith), hGint _ hr0, hGint _ (by linarith),
        hGint _ (by linarith), hGint _ (by linarith)]
      ring
    have hFnn : 0 ≤ ∫ t in Ioi (0 : ℝ), F t := by
      refine setIntegral_nonneg measurableSet_Ioi (fun t ht => ?_)
      have ht0 : 0 < t := ht
      have hy : Real.exp (-(p * t)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith
      have hfac : F t = t ^ (β - 1) * Real.exp (-((r - 1) * t)) * (1 - Real.exp (-(p * t)))
          * (l - Real.exp (-t)) ^ 2 := by
        simp only [hF, hG]
        have e1 : Real.exp (-((r - 1 + p) * t)) = Real.exp (-((r - 1) * t)) * Real.exp (-(p * t)) := by
          rw [← Real.exp_add]; ring_nf
        have e2 : Real.exp (-(r * t)) = Real.exp (-((r - 1) * t)) * Real.exp (-t) := by
          rw [← Real.exp_add]; ring_nf
        have e3 : Real.exp (-((r + p) * t)) = Real.exp (-((r - 1) * t)) * Real.exp (-t)
            * Real.exp (-(p * t)) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        have e4 : Real.exp (-((r + 1) * t)) = Real.exp (-((r - 1) * t)) * Real.exp (-t)
            * Real.exp (-t) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        have e5 : Real.exp (-((r + 1 + p) * t)) = Real.exp (-((r - 1) * t)) * Real.exp (-t)
            * Real.exp (-t) * Real.exp (-(p * t)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
        rw [e1, e2, e3, e4, e5]
        ring
      rw [hfac]
      have := Real.rpow_nonneg ht0.le (β - 1)
      have := Real.exp_pos (-((r - 1) * t))
      have : 0 ≤ 1 - Real.exp (-(p * t)) := by linarith
      positivity
    rw [hFint] at hFnn
    have := (mul_nonneg_iff_of_pos_left hGam).mp hFnn
    nlinarith
  have hd := discrim_le_zero main
  simp only [discrim] at hd
  nlinarith

lemma wrap_conv (p : ℕ) [NeZero p] (s a : ℕ → ℝ) (hs : ∀ n, 0 ≤ s n) (hsum : Summable s)
    (hconv : ∀ n, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, s x.1 * s x.2 = a n)
    (k : ZMod p) :
    ∑ j : ZMod p, (∑' n : ℕ, if (n : ZMod p) = j then s n else 0) *
        (∑' n : ℕ, if (n : ZMod p) = k - j then s n else 0)
      = ∑' t : ℕ, if (t : ZMod p) = k then a t else 0 := by
  classical
  set f : ZMod p → ℕ → ℝ := fun j n => if (n : ZMod p) = j then s n else 0 with hf
  have hfnn : ∀ j n, 0 ≤ f j n := by
    intro j n
    simp only [hf]
    split_ifs
    · exact hs n
    · exact le_refl _
  have hfle : ∀ j n, f j n ≤ s n := by
    intro j n
    simp only [hf]
    split_ifs
    · exact le_refl _
    · exact hs n
  have hfsum : ∀ j, Summable (f j) := fun j =>
    Summable.of_nonneg_of_le (hfnn j) (hfle j) hsum
  have hfnorm : ∀ j, Summable (fun n => ‖f j n‖) := by
    intro j
    refine (hfsum j).congr (fun n => ?_)
    rw [Real.norm_of_nonneg (hfnn j n)]
  have h1 : ∀ j : ZMod p, (∑' n : ℕ, f j n) * (∑' n : ℕ, f (k - j) n)
      = ∑' t : ℕ, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal t, f j x.1 * f (k - j) x.2 := by
    intro j
    exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hfnorm j) (hfnorm (k - j))
  have h2 : ∀ j : ZMod p, Summable (fun t : ℕ => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal t,
      f j x.1 * f (k - j) x.2) := by
    intro j
    exact summable_sum_mul_antidiagonal_of_summable_norm' (hfnorm j) (hfsum j)
      (hfnorm (k - j)) (hfsum (k - j))
  have h3 : ∀ t : ℕ, ∑ j : ZMod p, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal t,
      f j x.1 * f (k - j) x.2 = if (t : ZMod p) = k then a t else 0 := by
    intro t
    rw [Finset.sum_comm]
    have h4 : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal t,
        ∑ j : ZMod p, f j x.1 * f (k - j) x.2
          = if (t : ZMod p) = k then s x.1 * s x.2 else 0 := by
      intro x hx
      have hxt : x.1 + x.2 = t := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      rw [Finset.sum_eq_single (x.1 : ZMod p)]
      · simp only [hf, if_true]
        have : ((x.2 : ℕ) : ZMod p) = k - (x.1 : ZMod p) ↔ (t : ZMod p) = k := by
          rw [← hxt]
          push_cast
          constructor <;> intro h <;> linear_combination h
        by_cases hc : (t : ZMod p) = k
        · rw [if_pos (this.mpr hc), if_pos hc]
        · rw [if_neg (fun h => hc (this.mp h)), if_neg hc, mul_zero]
      · intro j _ hj
        simp only [hf]
        rw [if_neg (fun h => hj h.symm), zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl h4]
    by_cases hc : (t : ZMod p) = k
    · simp only [if_pos hc]
      exact hconv t
    · simp [hc]
  calc ∑ j : ZMod p, (∑' n : ℕ, f j n) * (∑' n : ℕ, f (k - j) n)
      = ∑ j : ZMod p, ∑' t : ℕ, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal t,
          f j x.1 * f (k - j) x.2 := Finset.sum_congr rfl (fun j _ => h1 j)
    _ = ∑' t : ℕ, ∑ j : ZMod p, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal t,
          f j x.1 * f (k - j) x.2 := (Summable.tsum_finsetSum (fun j _ => h2 j)).symm
    _ = ∑' t : ℕ, if (t : ZMod p) = k then a t else 0 := tsum_congr h3

noncomputable def useq (β : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (-β)

noncomputable def bseq (β : ℝ) (p n : ℕ) : ℝ := useq β n - useq β (n + p)

lemma useq_pos (β : ℝ) (n : ℕ) : 0 < useq β n := by
  unfold useq
  positivity

lemma bseq_pos (β : ℝ) (hβ : 0 < β) (p : ℕ) (hp : 1 ≤ p) (n : ℕ) : 0 < bseq β p n := by
  unfold bseq useq
  have h : ((n : ℝ) + 1) < (((n + p : ℕ) : ℝ) + 1) := by
    push_cast
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have := Real.rpow_lt_rpow_of_neg (by positivity) h (neg_lt_zero.mpr hβ)
  linarith

lemma bseq_logconv (β : ℝ) (hβ : 0 < β) (p : ℕ) (hp : 1 ≤ p) (n : ℕ) :
    bseq β p (n + 1) ^ 2 ≤ bseq β p n * bseq β p (n + 2) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h := Delta_logconv β (p : ℝ) ((n : ℝ) + 2) hβ hp' (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith)
  unfold bseq useq
  have e1 : (((n + 1 : ℕ) : ℝ) + 1) = (n : ℝ) + 2 := by push_cast; ring
  have e2 : (((n + 1 + p : ℕ) : ℝ) + 1) = (n : ℝ) + 2 + p := by push_cast; ring
  have e3 : (((n : ℕ) : ℝ) + 1) = (n : ℝ) + 2 - 1 := by ring
  have e4 : (((n + p : ℕ) : ℝ) + 1) = (n : ℝ) + 2 - 1 + p := by push_cast; ring
  have e5 : (((n + 2 : ℕ) : ℝ) + 1) = (n : ℝ) + 2 + 1 := by push_cast; ring
  have e6 : (((n + 2 + p : ℕ) : ℝ) + 1) = (n : ℝ) + 2 + 1 + p := by push_cast; ring
  rw [e1, e2, e3, e4, e5, e6]
  exact h

lemma useq_summable (β : ℝ) (hβ : 1 < β) : Summable (useq β) := by
  have h : Summable (fun n : ℕ => (n : ℝ) ^ (-β)) := Real.summable_nat_rpow.mpr (by linarith)
  have h2 := (summable_nat_add_iff 1).mpr h
  refine h2.congr (fun n => ?_)
  simp only [useq]
  push_cast
  rfl

lemma bseq_summable (β : ℝ) (hβ : 1 < β) (p : ℕ) : Summable (bseq β p) := by
  have h := useq_summable β hβ
  exact h.sub ((summable_nat_add_iff p).mpr h)

lemma bseq_wrap (β : ℝ) (hβ : 1 < β) (p : ℕ) [NeZero p] (k : ZMod p) :
    ∑' t : ℕ, (if (t : ZMod p) = k then bseq β p t else 0) = useq β k.val := by
  classical
  set F : ℕ → ℝ := fun t => if (t : ZMod p) = k then useq β t else 0 with hF
  have hFs : Summable F := by
    refine Summable.of_nonneg_of_le (fun t => ?_) (fun t => ?_) (useq_summable β hβ)
    · simp only [hF]; split_ifs
      · exact (useq_pos β t).le
      · exact le_refl _
    · simp only [hF]; split_ifs
      · exact le_refl _
      · exact (useq_pos β t).le
  have h1 : ∀ t : ℕ, (if (t : ZMod p) = k then bseq β p t else 0) = F t - F (t + p) := by
    intro t
    simp only [hF, bseq]
    have : (((t + p : ℕ)) : ZMod p) = (t : ZMod p) := by
      push_cast
      rw [ZMod.natCast_self, add_zero]
    rw [this]
    split_ifs <;> ring
  rw [tsum_congr h1, Summable.tsum_sub hFs ((summable_nat_add_iff p).mpr hFs)]
  have h2 := hFs.sum_add_tsum_nat_add p
  have h3 : ∑ i ∈ Finset.range p, F i = useq β k.val := by
    rw [Finset.sum_eq_single k.val]
    · simp [hF]
    · intro b _ hb
      simp only [hF]
      rw [if_neg]
      intro h
      apply hb
      have := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt] at this
      · exact this
      · exact Finset.mem_range.mp ‹_›
    · intro h
      exact absurd (Finset.mem_range.mpr (ZMod.val_lt k)) h
  linarith

lemma zipf_sqrt (p : ℕ) [NeZero p] (β : ℝ) (hβ : 1 < β) :
    ∃ D : ZMod p → ℝ, (∀ k, 0 ≤ D k) ∧ ∑ k, D k = 1 ∧
      ∀ k, ∑ j, D j * D (k - j) = (useq β k.val) / ∑ j : ZMod p, useq β j.val := by
  classical
  have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
  have hβ0 : 0 < β := by linarith
  have hb : ∀ n, 0 < bseq β p n := bseq_pos β hβ0 p hp1
  set b0 := bseq β p 0 with hb0
  set a : ℕ → ℝ := fun n => bseq β p n / b0 with ha
  have ha0 : a 0 = 1 := by simp only [ha]; exact div_self (hb 0).ne'
  have hapos : ∀ n, 0 < a n := fun n => div_pos (hb n) (hb 0)
  have halc : ∀ n, a (n + 1) ^ 2 ≤ a n * a (n + 2) := by
    intro n
    simp only [ha]
    rw [div_pow, ← mul_div_mul_comm, ← sq]
    exact div_le_div_of_nonneg_right (bseq_logconv β hβ0 p hp1 n) (sq_nonneg _)
  obtain ⟨s, hsnn, hsconv⟩ := sqrt_series a ha0 hapos halc
  have hs0 : s 0 = 1 := by
    have h := hsconv 0
    simp at h
    rw [ha0] at h
    nlinarith [hsnn 0]
  have hsle : ∀ n, s n ≤ a n := by
    intro n
    have h := hsconv n
    have hmem : ((n, 0) : ℕ × ℕ) ∈ Finset.HasAntidiagonal.antidiagonal n :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)
    have := Finset.single_le_sum (f := fun x : ℕ × ℕ => s x.1 * s x.2)
      (fun x _ => mul_nonneg (hsnn _) (hsnn _)) hmem
    simp only [hs0, mul_one] at this
    linarith
  have hasum : Summable a := (bseq_summable β hβ p).div_const b0
  have hssum : Summable s := Summable.of_nonneg_of_le hsnn hsle hasum
  set D0 : ZMod p → ℝ := fun k => ∑' n : ℕ, if (n : ZMod p) = k then s n else 0 with hD0
  have hD0nn : ∀ k, 0 ≤ D0 k := by
    intro k
    exact tsum_nonneg (fun n => by split_ifs; exact hsnn n; exact le_refl _)
  have hD0conv : ∀ k, ∑ j, D0 j * D0 (k - j) = useq β k.val / b0 := by
    intro k
    have h := wrap_conv p s a hsnn hssum hsconv k
    have h2 : ∑' t : ℕ, (if (t : ZMod p) = k then a t else 0)
        = (∑' t : ℕ, (if (t : ZMod p) = k then bseq β p t else 0)) / b0 := by
      rw [← tsum_div_const]
      refine tsum_congr (fun t => ?_)
      simp only [ha]
      split_ifs <;> simp
    rw [bseq_wrap β hβ p k] at h2
    simpa only [hD0] using h.trans h2
  set Z : ℝ := ∑ j : ZMod p, useq β j.val with hZ
  have hZpos : 0 < Z := by
    apply Finset.sum_pos (fun j _ => useq_pos β _)
    exact Finset.univ_nonempty
  set c : ℝ := Real.sqrt (b0 / Z) with hc
  have hc2 : c * c = b0 / Z := Real.mul_self_sqrt (div_nonneg (hb 0).le hZpos.le)
  have hcnn : 0 ≤ c := Real.sqrt_nonneg _
  have hconv : ∀ k, ∑ j, (c * D0 j) * (c * D0 (k - j)) = useq β k.val / Z := by
    intro k
    have : ∑ j, (c * D0 j) * (c * D0 (k - j)) = (c * c) * ∑ j, D0 j * D0 (k - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    rw [this, hD0conv k, hc2]
    have : b0 ≠ 0 := (hb 0).ne'
    field_simp
  have hSnn : 0 ≤ ∑ k, c * D0 k := Finset.sum_nonneg (fun k _ => mul_nonneg hcnn (hD0nn k))
  have hS2 : (∑ k, c * D0 k) * (∑ k, c * D0 k) = 1 := by
    have h1 : ∑ k, ∑ j, (c * D0 j) * (c * D0 (k - j)) = (∑ k, c * D0 k) * (∑ k, c * D0 k) := by
      rw [Finset.sum_comm]
      have : ∀ j : ZMod p, ∑ k, (c * D0 j) * (c * D0 (k - j)) = (c * D0 j) * ∑ k, c * D0 k := by
        intro j
        rw [← Finset.mul_sum]
        congr 1
        exact Fintype.sum_equiv (Equiv.subRight j) _ _ (fun _ => rfl)
      rw [Finset.sum_congr rfl (fun j _ => this j), ← Finset.sum_mul]
    have h2 : ∑ k, ∑ j, (c * D0 j) * (c * D0 (k - j)) = 1 := by
      rw [Finset.sum_congr rfl (fun k _ => hconv k), ← Finset.sum_div]
      exact div_self hZpos.ne'
    rw [← h1, h2]
  refine ⟨fun k => c * D0 k, fun k => mul_nonneg hcnn (hD0nn k), ?_, hconv⟩
  nlinarith [hS2, hSnn]

theorem OMA.solution : type_of% @OMA.S_mo_462586.main := by
  intro p _ _ β hβ
  obtain ⟨D, hD1, hD2, hD3⟩ := zipf_sqrt p β hβ
  refine ⟨D, hD1, hD2, fun k => ?_⟩
  rw [hD3 k]
  rfl
