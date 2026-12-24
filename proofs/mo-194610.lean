import OMAStatements.S_mo_194610

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

namespace OMA.P_mo_194610

open OMA.S_mo_194610

lemma expected_energy_bound {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {T : ℝ≥0} (hT : 0 < T)
    (G : Ω → Derivatives T) (hG : MemLp G 2 P)
    (hrep : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T →
      B t ω = ∫ s in (0 : ℝ)..(t : ℝ), G ω s)
    (n : ℕ) (hn : n ≠ 0) :
    (n : ℝ) ≤ ∫ ω, ‖G ω‖ ^ 2 ∂P := by
  let d : ℝ≥0 := T / n
  let u (k : ℕ) : ℝ := k * d
  have hd : (0 : ℝ) < d := by
    have : 0 < d := div_pos hT (by positivity)
    exact this
  have hun : u n = T := by
    have : (n : ℝ) ≠ 0 := by positivity
    simp [u, d]
    field_simp
  have hu : Monotone u := fun i j hij ↦ by dsimp [u]; gcongr
  let s (k : ℕ) := Ioc (u k) (u (k + 1))
  have hs (k : ℕ) : MeasurableSet (s k) := measurableSet_Ioc
  let inc (k : ℕ) (ω : Ω) : ℝ := B ((k + 1 : ℕ) * d) ω - B (k * d) ω
  have hlaw (k : ℕ) := hB.hasLaw_sub ((k + 1 : ℕ) * d) (k * d)
  have hint (k : ℕ) : Integrable (fun ω ↦ inc k ω ^ 2) P :=
    (hlaw k).hasGaussianLaw.memLp_two.integrable_sq
  have hmean (k : ℕ) : (∫ ω, inc k ω ^ 2 ∂P) = d := by
    have h := (hlaw k).variance_eq
    rw [variance_of_integral_eq_zero (hlaw k).aemeasurable
      ((hlaw k).integral_eq.trans integral_id_gaussianReal), variance_id_gaussianReal] at h
    refine h.trans ?_
    simp [Real.dist_eq, add_mul]
  have hbound : ∀ᵐ ω ∂P, (∑ k ∈ Finset.range n, inc k ω ^ 2) ≤ (d : ℝ) * ‖G ω‖ ^ 2 := by
    filter_upwards [hrep] with ω hω
    have hsub (k : ℕ) (hk : k < n) : s k ⊆ Ioc (0 : ℝ) T :=
      Ioc_subset_Ioc (by positivity) (hun ▸ hu hk)
    let v (k : Fin n) : Derivatives T :=
      (√(d : ℝ))⁻¹ • indicatorConstLp 2 (hs k) (measure_ne_top _ _) 1
    have hv : Orthonormal ℝ v := by
      rw [orthonormal_iff_ite]
      intro i j
      simp only [v, real_inner_smul_left, real_inner_smul_right,
        L2.real_inner_indicatorConstLp_one_indicatorConstLp_one]
      split_ifs with h
      · subst h
        have : u (i + 1) - u i = d := by simp [u, add_mul]
        rw [inter_self, measureReal_restrict_apply (hs _), inter_eq_left.2 (hsub _ i.2),
          Real.volume_real_Ioc_of_le (hu (Nat.le_succ _)), this]
        field_simp
        simp
      · have : s i ∩ s j = ∅ :=
          (hu.pairwise_disjoint_on_Ioc_succ (Fin.val_injective.ne h)).inter_eq
        simp [this]
    have hinner (k : Fin n) : inner ℝ (v k) (G ω) = (√(d : ℝ))⁻¹ * inc k ω := by
      have hle (j : ℕ) (hj : j ≤ n) : j * d ≤ T := by
        have : u j ≤ T := hun ▸ hu hj
        exact this
      have hi (j : ℕ) (hj : j ≤ n) : IntervalIntegrable (G ω) volume 0 (u j) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).2
          (IntegrableOn.mono_set ((Lp.memLp (G ω)).integrable one_le_two)
            (Ioc_subset_Ioc le_rfl (hun ▸ hu hj)))
      simp only [v, inc, real_inner_smul_left, L2.inner_indicatorConstLp_one]
      rw [Measure.restrict_restrict_of_subset (hsub _ k.2), hω _ (hle _ k.2),
        hω _ (hle _ k.2.le), ← intervalIntegral.integral_of_le (hu (Nat.le_succ _)),
        ← intervalIntegral.integral_interval_sub_left (hi _ k.2) (hi _ k.2.le)]
      rfl
    have h := hv.sum_inner_products_le (G ω) (s := Finset.univ)
    simp only [hinner, norm_mul, mul_pow, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt hd.le, ← Finset.mul_sum] at h
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ inc k ω ^ 2)] at h
    exact (inv_mul_le_iff₀ hd).1 h
  have h := integral_mono_ae (integrable_finsetSum _ fun k _ ↦ hint k)
    ((hG.integrable_norm_pow two_ne_zero).const_mul (d : ℝ)) hbound
  rw [integral_finsetSum _ fun k _ ↦ hint k, integral_const_mul] at h
  simp only [hmean, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  rw [mul_comm] at h
  exact le_of_mul_le_mul_left h hd

end OMA.P_mo_194610

theorem OMA.solution : type_of% @OMA.S_mo_194610.main := by
  intro Ω _ P B hB T hT ⟨G, hG, hrep⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (∫ ω, ‖G ω‖ ^ 2 ∂P)
  have : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  exact hn.not_ge (OMA.P_mo_194610.expected_energy_bound hB hT G hG hrep n
    (by exact_mod_cast this.ne'))
