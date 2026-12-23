import OMAStatements.S_mo_194610

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

namespace OMA.P_mo_194610

open OMA.S_mo_194610

lemma square_interval_integral_le {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : MemLp g 2 (volume.restrict (Ioc a b))) :
    (∫ x in a..b, g x) ^ 2 ≤ (b - a) * ∫ x in a..b, (g x) ^ 2 := by
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  have hconst : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 μ := memLp_const _
  have hconj : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff_eq_conjExponent (by norm_num)]
    norm_num
  have hle := integral_mul_norm_le_Lp_mul_Lq (μ := μ) hconj
    (f := g) (g := fun _ : ℝ ↦ (1 : ℝ)) (by simpa using hg) (by simpa using hconst)
  have hlength : (∫ _ : ℝ, (1 : ℝ) ∂μ) = b - a := by
    simp [μ, integral_const, measureReal_def, Real.volume_Ioc, sub_nonneg.mpr hab]
  have hbound : ‖∫ x, g x ∂μ‖ ≤
      √(∫ x, (g x) ^ 2 ∂μ) * √(b - a) := by
    apply (norm_integral_le_integral_norm _).trans
    simpa only [norm_one, mul_one, Real.one_rpow, Real.rpow_two, one_pow, Real.norm_eq_abs,
      sq_abs, ← Real.sqrt_eq_rpow, hlength] using hle
  have henergy : 0 ≤ ∫ x, (g x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hbound
  rw [mul_pow, Real.sq_sqrt henergy, Real.sq_sqrt (sub_nonneg.mpr hab),
    Real.norm_eq_abs, sq_abs, mul_comm] at hs
  simpa only [intervalIntegral.integral_of_le hab] using hs

lemma integral_square_derivative {T : ℝ≥0} (g : Derivatives T) :
    (∫ x in (0 : ℝ)..(T : ℝ), (g x) ^ 2) = ‖g‖ ^ 2 := by
  rw [intervalIntegral.integral_of_le (f := fun x ↦ (g x) ^ 2)
    (μ := volume) (show (0 : ℝ) ≤ (T : ℝ) from T.2), ← real_inner_self_eq_norm_sq,
    L2.inner_def]
  simp [Real.norm_eq_abs, sq_abs]

lemma integral_increment_square {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {s t : ℝ≥0} (hst : s ≤ t) :
    (∫ ω, (B t ω - B s ω) ^ 2 ∂P) = (t : ℝ) - (s : ℝ) := by
  let D : Ω → ℝ := fun ω ↦ B t ω - B s ω
  have hD : HasLaw D (gaussianReal 0 (nndist (t : ℝ) (s : ℝ))) P :=
    hB.hasLaw_sub t s
  have hm : (∫ ω, D ω ∂P) = 0 := hD.integral_eq.trans integral_id_gaussianReal
  have hv := hD.variance_eq
  rw [variance_eq_integral hD.aemeasurable, hm, variance_id_gaussianReal] at hv
  simpa only [D, sub_zero, coe_nndist, Real.dist_eq, abs_of_nonneg
    (sub_nonneg.mpr (show (s : ℝ) ≤ (t : ℝ) from hst))] using hv

lemma expected_energy_bound {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {T : ℝ≥0} (hT : 0 < T)
    (G : Ω → Derivatives T) (hG : MemLp G 2 P)
    (hrep : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T →
      B t ω = ∫ s in (0 : ℝ)..(t : ℝ), G ω s)
    (n : ℕ) (hn : n ≠ 0) :
    (n : ℝ) ≤ ∫ ω, ‖G ω‖ ^ 2 ∂P := by
  let d : ℝ≥0 := T / n
  let u (k : ℕ) : ℝ≥0 := k * d
  have hd : 0 < d := div_pos hT (by exact_mod_cast Nat.pos_of_ne_zero hn)
  have hu0 : u 0 = 0 := by simp [u]
  have hun : u n = T := by
    have hn' : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn
    dsimp [u, d]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hn']
  have hu : Monotone u := by
    intro i j hij
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) zero_le
  have hstep (k : ℕ) : (u (k + 1) : ℝ) - (u k : ℝ) = d := by
    push_cast [u]
    ring
  let inc (k : ℕ) (ω : Ω) : ℝ := (B (u (k + 1)) ω - B (u k) ω) ^ 2
  have hinc_int (k : ℕ) : Integrable (inc k) P := by
    exact (memLp_two_iff_integrable_sq
      (hB.hasLaw_sub (u (k + 1)) (u k)).aemeasurable.aestronglyMeasurable).mp
      (hB.hasLaw_sub (u (k + 1)) (u k)).hasGaussianLaw.memLp_two
  have hinc_mean (k : ℕ) : (∫ ω, inc k ω ∂P) = d :=
    (integral_increment_square hB (hu (Nat.le_succ k))).trans (hstep k)
  have henergy := hG.integrable_norm_pow (p := 2) (by norm_num)
  have hbound : ∀ᵐ ω ∂P, (∑ k ∈ Finset.range n, inc k ω) ≤ (d : ℝ) * ‖G ω‖ ^ 2 := by
    filter_upwards [hrep] with ω hω
    let g := G ω
    have hslice (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ T) :
        MemLp (g : ℝ → ℝ) 2 (volume.restrict (Ioc a b)) :=
      (Lp.memLp g).mono_measure (Measure.restrict_mono_set _ (Ioc_subset_Ioc ha hb))
    have hg (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
        IntervalIntegrable (g : ℝ → ℝ) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
        ((hslice a b ha hb).integrable (by norm_num))
    have hg_sq (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
        IntervalIntegrable (fun x ↦ g x ^ 2) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
        ((memLp_two_iff_integrable_sq (hslice a b ha hb).1).1 (hslice a b ha hb))
    have hT' (k : ℕ) (hk : k ≤ n) : u k ≤ T := hun ▸ hu hk
    have hcomp (k : ℕ) (hk : k < n) :
        inc k ω ≤ (d : ℝ) * ∫ x in (u k : ℝ)..(u (k + 1) : ℝ), g x ^ 2 := by
      have hk₀ := hT' k hk.le
      have hk₁ := hT' (k + 1) hk
      have hmono : (u k : ℝ) ≤ (u (k + 1) : ℝ) := hu (Nat.le_succ _)
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hg 0 (u k) le_rfl (u k).2 hk₀)
        (hg (u k) (u (k + 1)) (u k).2 hmono hk₁)
      have heq : B (u (k + 1)) ω - B (u k) ω =
          ∫ x in (u k : ℝ)..(u (k + 1) : ℝ), g x := by
        rw [hω _ hk₁, hω _ hk₀, ← hadd, add_sub_cancel_left]
      simpa only [inc, heq, hstep] using
        square_interval_integral_le hmono (hslice (u k) (u (k + 1)) (u k).2 hk₁)
    calc
      (∑ k ∈ Finset.range n, inc k ω) ≤
          ∑ k ∈ Finset.range n, (d : ℝ) * ∫ x in (u k : ℝ)..(u (k + 1) : ℝ), g x ^ 2 :=
        Finset.sum_le_sum fun k hk ↦ hcomp k (Finset.mem_range.mp hk)
      _ = (d : ℝ) * ‖G ω‖ ^ 2 := by
        rw [← Finset.mul_sum, intervalIntegral.sum_integral_adjacent_intervals]
        · simpa only [hu0, hun, NNReal.coe_zero] using
            congrArg (fun x : ℝ ↦ (d : ℝ) * x) (integral_square_derivative g)
        · intro k hk
          exact hg_sq _ _ (u k).2 (hu (Nat.le_succ _)) (hT' _ hk)
  have hmean := integral_mono_ae
    (integrable_finsetSum _ (fun k _ ↦ hinc_int k))
    (henergy.const_mul (d : ℝ)) hbound
  rw [integral_finsetSum _ (fun k _ ↦ hinc_int k), integral_const_mul] at hmean
  simp only [hinc_mean, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hmean
  rw [mul_comm (n : ℝ) (d : ℝ)] at hmean
  exact le_of_mul_le_mul_left hmean (show (0 : ℝ) < (d : ℝ) from hd)

end OMA.P_mo_194610

theorem OMA.solution : type_of% @OMA.S_mo_194610.main := by
  intro Ω _ P B hB T hT h
  obtain ⟨G, hG, hrep⟩ := h
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (∫ ω, ‖G ω‖ ^ 2 ∂P))
  have hnpos : (0 : ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn
  exact (not_lt_of_ge (OMA.P_mo_194610.expected_energy_bound hB hT G hG hrep n
    (by exact_mod_cast (ne_of_gt hnpos)))) (lt_of_le_of_lt (le_max_right _ _) hn)
