import OMAStatements.S_mo_181698
open MeasureTheory Set Filter Topology
namespace OMA.S181698

noncomputable def G (n : ℕ) (t : ℝ) : ℝ :=
  -(Real.exp (-(t ^ 2 / 2)) * ∑ l ∈ Finset.range (n + 1), (t ^ 2 / 2) ^ l / (l.factorial : ℝ))

lemma hasDerivAt_expsq (t : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2 / 2))) (Real.exp (-(t ^ 2 / 2)) * (-t)) t := by
  have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-t) t := by
    have := ((hasDerivAt_pow 2 t).div_const 2).neg
    have h : (fun t:ℝ => -(t^2/2)) = -(fun x => x^2/2) := by funext x; rfl
    rw [h]; exact this.congr_deriv (by push_cast; ring)
  exact h1.exp

lemma hasDerivAt_G (n : ℕ) (t : ℝ) :
    HasDerivAt (G n) (t * Real.exp (-(t ^ 2 / 2)) * (t ^ 2 / 2) ^ n / (n.factorial : ℝ)) t := by
  have he := hasDerivAt_expsq t
  induction n with
  | zero =>
    have : G 0 = fun t => -Real.exp (-(t ^ 2 / 2)) := by
      funext t; simp [G]
    rw [this]
    exact he.neg.congr_deriv (by simp; ring)
  | succ n ih =>
    have hG : G (n+1) = fun t => G n t - Real.exp (-(t ^ 2 / 2)) * ((t ^ 2 / 2) ^ (n+1) / ((n+1).factorial : ℝ)) := by
      funext t; simp only [G]; rw [Finset.sum_range_succ]; ring
    rw [hG]
    have hp := (((hasDerivAt_pow 2 t).div_const 2).pow (n+1)).div_const ((n+1).factorial : ℝ)
    refine (ih.sub (he.mul hp)).congr_deriv ?_
    rw [Nat.factorial_succ]; push_cast
    simp only [Pi.pow_apply]
    have : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp; ring

lemma tendsto_G (n : ℕ) : Tendsto (G n) atTop (𝓝 0) := by
  have h2 : Tendsto (fun t : ℝ => t ^ 2 / 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num)).atTop_div_const (by norm_num)
  have : Tendsto (fun t : ℝ => -(∑ l ∈ Finset.range (n + 1),
      ((t ^ 2 / 2) ^ l * Real.exp (-(t ^ 2 / 2))) / (l.factorial : ℝ))) atTop (𝓝 (-(∑ l ∈ Finset.range (n+1), (0:ℝ) / (l.factorial : ℝ)))) := by
    apply Tendsto.neg
    apply tendsto_finsetSum
    intro l _
    exact ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero l).comp h2).div_const _
  simp only [zero_div, Finset.sum_const_zero, neg_zero] at this
  refine this.congr (fun t => ?_)
  simp only [G, Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intro l _; ring

lemma integral_incGamma (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    ∫ t in Ioi β, t * Real.exp (-(t ^ 2 / 2)) * (t ^ 2 / 2) ^ n / (n.factorial : ℝ)
      = Real.exp (-(β ^ 2 / 2)) * ∑ l ∈ Finset.range (n + 1), (β ^ 2 / 2) ^ l / (l.factorial : ℝ) := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ => hasDerivAt_G n t) _ (tendsto_G n)]
  · simp [G]
  · intro t ht
    have : 0 ≤ t := hβ.trans ht.le
    positivity

lemma integrableOn_incGamma (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    IntegrableOn (fun t => t * Real.exp (-(t ^ 2 / 2)) * (t ^ 2 / 2) ^ n / (n.factorial : ℝ)) (Ioi β) := by
  refine integrableOn_Ioi_deriv_of_nonneg' (fun t _ => hasDerivAt_G n t) ?_ (tendsto_G n)
  intro t ht
  have : 0 ≤ t := hβ.trans ht.le
  positivity

lemma hasSum_exp_series (u : ℝ) : HasSum (fun n : ℕ => u ^ n / (n.factorial : ℝ)) (Real.exp u) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp u

lemma hasSum_of_antidiag {T : ℕ × ℕ → ℝ} (hT : ∀ p, 0 ≤ T p) {S : ℝ}
    (h : HasSum (fun n => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, T p) S) : HasSum T S := by
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  rw [← e.hasSum_iff]
  have hinner : ∀ n, ∑' y : Finset.HasAntidiagonal.antidiagonal n, (T ∘ e) ⟨n, y⟩ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, T p := by
    intro n
    rw [← Finset.tsum_subtype]; rfl
  have hs : Summable (T ∘ e) := by
    refine (summable_sigma_of_nonneg (f := T ∘ e) (fun x => hT _)).2 ⟨fun n => (Summable.of_finite), ?_⟩
    simp only [hinner]; exact h.summable
  have := hs.hasSum.sigma (fun n => (hs.sigma_factor n).hasSum)
  simp only [hinner] at this
  rw [h.unique this]; exact hs.hasSum


noncomputable def qn (α β : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-(α ^ 2 / 2)) * (α ^ 2 / 2) ^ n / (n.factorial : ℝ) *
    (Real.exp (-(β ^ 2 / 2)) * ∑ l ∈ Finset.range (n + 1), (β ^ 2 / 2) ^ l / (l.factorial : ℝ))

lemma qn_nonneg (α β : ℝ) (n : ℕ) : 0 ≤ qn α β n := by
  unfold qn; positivity

lemma qn_le (α β : ℝ) (n : ℕ) : qn α β n ≤ Real.exp (-(α ^ 2 / 2)) * ((α ^ 2 / 2) ^ n / (n.factorial : ℝ)) := by
  unfold qn
  have h1 : Real.exp (-(β ^ 2 / 2)) * ∑ l ∈ Finset.range (n + 1), (β ^ 2 / 2) ^ l / (l.factorial : ℝ) ≤ 1 := by
    have := Real.sum_le_exp_of_nonneg (x := β ^ 2 / 2) (by positivity) (n + 1)
    calc _ ≤ Real.exp (-(β ^ 2 / 2)) * Real.exp (β ^ 2 / 2) := by gcongr
      _ = 1 := by rw [← Real.exp_add]; simp
  have h2 : 0 ≤ Real.exp (-(α ^ 2 / 2)) * (α ^ 2 / 2) ^ n / (n.factorial : ℝ) := by positivity
  calc _ ≤ Real.exp (-(α ^ 2 / 2)) * (α ^ 2 / 2) ^ n / (n.factorial : ℝ) * 1 := by gcongr
    _ = _ := by ring

lemma summable_qn (α β : ℝ) : Summable (qn α β) :=
  Summable.of_nonneg_of_le (qn_nonneg α β) (qn_le α β)
    ((Real.summable_pow_div_factorial _).mul_left _)

lemma Q1_hasSum (α : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    HasSum (qn α β) (∫ t in Ioi β, t * Real.exp (-(t ^ 2 + α ^ 2) / 2) *
      (∑' n : ℕ, (α * t / 2) ^ (2 * n) / (n.factorial : ℝ) ^ 2)) := by
  set h : ℕ → ℝ → ℝ := fun n t => (Real.exp (-(α ^ 2 / 2)) * (α ^ 2 / 2) ^ n / (n.factorial : ℝ)) *
    (t * Real.exp (-(t ^ 2 / 2)) * (t ^ 2 / 2) ^ n / (n.factorial : ℝ)) with hh
  have hint : ∀ n, Integrable (h n) (volume.restrict (Ioi β)) := fun n =>
    (integrableOn_incGamma n hβ).const_mul _
  have hval : ∀ n, ∫ t in Ioi β, h n t = qn α β n := by
    intro n; rw [hh]; dsimp only; rw [integral_const_mul, integral_incGamma n hβ]; rfl
  have hnorm : ∀ n, ∫ t in Ioi β, ‖h n t‖ = ∫ t in Ioi β, h n t := by
    intro n
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => Real.norm_of_nonneg ?_)
    have : 0 ≤ t := hβ.trans (le_of_lt ht)
    rw [hh]; positivity
  have hpt : (fun t => t * Real.exp (-(t ^ 2 + α ^ 2) / 2) *
      (∑' n : ℕ, (α * t / 2) ^ (2 * n) / (n.factorial : ℝ) ^ 2)) = fun t => ∑' n, h n t := by
    funext t
    rw [hh]; dsimp only
    rw [← tsum_mul_left]; congr 1; funext n
    have he : Real.exp (-(t ^ 2 + α ^ 2) / 2) = Real.exp (-(α ^ 2 / 2)) * Real.exp (-(t ^ 2 / 2)) := by
      rw [← Real.exp_add]; ring_nf
    have hp : (α * t / 2) ^ (2 * n) = (α ^ 2 / 2) ^ n * (t ^ 2 / 2) ^ n := by
      rw [pow_mul, ← mul_pow]; ring_nf
    rw [he, hp]; ring
  rw [hpt]
  have := hasSum_integral_of_summable_integral_norm hint (by simp_rw [hnorm, hval]; exact summable_qn α β)
  simp_rw [hval] at this
  exact this


lemma moment_eq (d : ℝ) (m : ℕ) :
    (fun x : ℝ => x ^ (2 * m) * Real.exp (-d * x ^ 2)) =
      fun x : ℝ => x ^ (((2 * m : ℕ) : ℝ)) * Real.exp (-d * x ^ 2) := by
  funext x; rw [Real.rpow_natCast]

lemma integrableOn_moment {d : ℝ} (hd : 0 < d) (m : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ (2 * m) * Real.exp (-d * x ^ 2)) (Ioi 0) := by
  rw [moment_eq]
  exact integrableOn_rpow_mul_exp_neg_mul_sq hd (by have : (0:ℝ) ≤ ((2 * m : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)

lemma integral_moment {d : ℝ} (hd : 0 < d) (m : ℕ) :
    ∫ x in Ioi (0:ℝ), x ^ (2 * m) * Real.exp (-d * x ^ 2)
      = Real.Gamma (1 / 2 + m) / (2 * d ^ ((1:ℝ) / 2 + m)) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := ((2 * m : ℕ) : ℝ)) (b := d)
    (by norm_num) (by have : (0:ℝ) ≤ ((2 * m : ℕ) : ℝ) := Nat.cast_nonneg _; linarith) hd
  have e2 : (fun x : ℝ => x ^ (((2 * m : ℕ) : ℝ)) * Real.exp (-d * x ^ (2:ℝ))) =
      fun x : ℝ => x ^ (((2 * m : ℕ) : ℝ)) * Real.exp (-d * x ^ 2) := by
    funext x; rw [Real.rpow_two]
  rw [e2] at h
  rw [moment_eq, h]
  push_cast
  rw [show -(2 * (m:ℝ) + 1) / 2 = -(1/2 + m) by ring, show (2 * (m:ℝ) + 1) / 2 = 1/2 + m by ring,
    Real.rpow_neg hd.le]
  have : 0 < d ^ ((1:ℝ) / 2 + m) := Real.rpow_pos_of_pos hd _
  field_simp


lemma tsum_qn_le_one (α β : ℝ) : ∑' n, qn α β n ≤ 1 := by
  have := hasSum_le (qn_le α β) (summable_qn α β).hasSum
    ((hasSum_exp_series (α ^ 2 / 2)).mul_left (Real.exp (-(α ^ 2 / 2))))
  rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this

lemma Fn_eq (a b c x : ℝ) (n : ℕ) :
    Real.exp (-a * x ^ 2) * qn (b * x) (c * x) n =
      ∑ l ∈ Finset.range (n + 1), ((b ^ 2 / 2) ^ n * (c ^ 2 / 2) ^ l / ((n.factorial : ℝ) * (l.factorial : ℝ))) *
        (x ^ (2 * (n + l)) * Real.exp (-(a + (b ^ 2 + c ^ 2) / 2) * x ^ 2)) := by
  have hE : Real.exp (-a * x ^ 2) * Real.exp (-((b * x) ^ 2 / 2)) * Real.exp (-((c * x) ^ 2 / 2)) =
      Real.exp (-(a + (b ^ 2 + c ^ 2) / 2) * x ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  unfold qn
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro l _
  rw [← hE]
  have h1 : (n.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (l.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma term_eq (a b c : ℝ) (k l : ℕ) :
    ((b ^ 2 / 2) ^ (k + l) * (c ^ 2 / 2) ^ l / (((k + l).factorial : ℝ) * (l.factorial : ℝ))) *
      (Real.Gamma (1 / 2 + ((k + l + l : ℕ) : ℝ)) /
        (2 * (a + (b ^ 2 + c ^ 2) / 2) ^ ((1:ℝ) / 2 + ((k + l + l : ℕ) : ℝ))))
    = b ^ (2 * k + 2 * l) * c ^ (2 * l)
              * Real.Gamma (1 / 2 + (k : ℝ) + 2 * (l : ℝ)) /
            ((2 : ℝ) ^ (k + 2 * l + 1) * (l.factorial : ℝ)
              * Real.Gamma ((l : ℝ) + (k : ℝ) + 1)
              * (a + (b ^ 2 + c ^ 2) / 2) ^ ((1 : ℝ) / 2 + (k : ℝ) + 2 * (l : ℝ))) := by
  rw [show (l : ℝ) + (k : ℝ) + 1 = ((k + l : ℕ) : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]
  rw [show (1 : ℝ) / 2 + ((k + l + l : ℕ) : ℝ) = 1 / 2 + (k : ℝ) + 2 * (l : ℝ) by push_cast; ring]
  have h1 : ((k + l).factorial : ℝ) ≠ 0 := by positivity
  have h2 : (l.factorial : ℝ) ≠ 0 := by positivity
  rw [div_pow, div_pow, ← pow_mul, ← pow_mul,
    show (2:ℝ) ^ (k + 2 * l + 1) = 2 ^ (k + l) * 2 ^ l * 2 by ring]
  field_simp
  ring

end OMA.S181698

open OMA.S181698 in
theorem OMA.solution : type_of% @OMA.S_mo_181698.main := by
  intro a b c ha hb hc
  dsimp only
  have hd : 0 < a + (b ^ 2 + c ^ 2) / 2 := by positivity
  refine hasSum_of_antidiag ?_ ?_
  · intro p
    have h1 := Real.Gamma_pos_of_pos (show (0:ℝ) < 1 / 2 + (p.1 : ℝ) + 2 * (p.2 : ℝ) by positivity)
    have h2 := Real.Gamma_pos_of_pos (show (0:ℝ) < (p.2 : ℝ) + (p.1 : ℝ) + 1 by positivity)
    have h3 := Real.rpow_pos_of_pos hd ((1 : ℝ) / 2 + (p.1 : ℝ) + 2 * (p.2 : ℝ))
    positivity
  have hcont : ∀ n, Continuous (fun x : ℝ => Real.exp (-a * x ^ 2) * qn (b * x) (c * x) n) := by
    intro n; unfold qn; fun_prop
  have hint : Integrable (fun x : ℝ => ∑' n, Real.exp (-a * x ^ 2) * qn (b * x) (c * x) n)
      (volume.restrict (Ioi (0:ℝ))) := by
    refine Integrable.mono' (integrable_exp_neg_mul_sq ha).integrableOn ?_ ?_
    · exact (Measurable.tsum (fun n => (hcont n).measurable)).aestronglyMeasurable
    · refine Eventually.of_forall (fun x => ?_)
      rw [tsum_mul_left, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (tsum_nonneg (qn_nonneg _ _)))]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (tsum_qn_le_one _ _)
  have hD := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioi (0:ℝ)))
    (F := fun n x => Real.exp (-a * x ^ 2) * qn (b * x) (c * x) n)
    (f := fun x => Real.exp (-a * x ^ 2) * ∫ t in Ioi (c * x), t * Real.exp (-(t ^ 2 + (b * x) ^ 2) / 2) *
      ∑' n : ℕ, (b * x * t / 2) ^ (2 * n) / (n.factorial : ℝ) ^ 2)
    (fun n x => Real.exp (-a * x ^ 2) * qn (b * x) (c * x) n)
    (fun n => (hcont n).aestronglyMeasurable)
    (fun n => Eventually.of_forall (fun x => le_of_eq (Real.norm_of_nonneg
      (mul_nonneg (Real.exp_pos _).le (qn_nonneg _ _ _)))))
    (Eventually.of_forall (fun x => (summable_qn _ _).mul_left _))
    hint
    (by
      refine ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx => ?_)
      have hx' : (0:ℝ) < x := hx
      exact (Q1_hasSum (b * x) (by positivity)).mul_left _)
  have hval : ∀ n : ℕ, ∫ x in Ioi (0:ℝ), Real.exp (-a * x ^ 2) * qn (b * x) (c * x) n =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        (b ^ (2 * p.1 + 2 * p.2) * c ^ (2 * p.2)
              * Real.Gamma (1 / 2 + (p.1 : ℝ) + 2 * (p.2 : ℝ)) /
            ((2 : ℝ) ^ (p.1 + 2 * p.2 + 1) * (p.2.factorial : ℝ)
              * Real.Gamma ((p.2 : ℝ) + (p.1 : ℝ) + 1)
              * (a + (b ^ 2 + c ^ 2) / 2) ^ ((1 : ℝ) / 2 + (p.1 : ℝ) + 2 * (p.2 : ℝ)))) := by
    intro n
    simp only [Fn_eq a b c _ n]
    rw [integral_finset_sum _ (fun l _ => (integrableOn_moment hd (n + l)).const_mul _)]
    simp only [integral_const_mul, integral_moment hd]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [← Finset.sum_range_reflect (fun k => _ ) (n + 1)]
    refine Finset.sum_congr rfl (fun l hl => ?_)
    have hl' : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    obtain ⟨k, rfl⟩ : ∃ k, n = l + k := ⟨n - l, by omega⟩
    rw [show l + k + 1 - 1 - l = k by omega, show l + k - l = k by omega]
    exact term_eq a b c l k
  rw [funext hval] at hD
  exact hD
