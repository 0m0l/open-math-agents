import OMAStatements.S_mo_303603

open OMA.S_mo_303603 MeasureTheory BoundedContinuousFunction Filter Topology Set

namespace OMA.P_mo_303603

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

def U (p : Prop) : Set (X →ᵇ ℝ) := {u | ‖u‖ ≤ 1 ∧ (p → LipschitzWith 1 u)}

noncomputable def I (μ : ProbabilityMeasure X) (u : X →ᵇ ℝ) : ℝ := ∫ x, u x ∂(μ : Measure X)

noncomputable def D (p : Prop) (μ ν : ProbabilityMeasure X) :=
  sSup ((fun u => I μ u - I ν u) '' U p)

lemma zero_mem (p : Prop) : (0 : X →ᵇ ℝ) ∈ U p := by
  refine ⟨by simp, fun _ => ?_⟩
  apply LipschitzWith.mk_one
  intro x y
  simp

lemma neg_mem {p : Prop} {u : X →ᵇ ℝ} (h : u ∈ U p) : -u ∈ U p := by
  exact ⟨by simpa using h.1, fun hp => by simpa using (h.2 hp).neg⟩

lemma I_bound (μ : ProbabilityMeasure X) (u : X →ᵇ ℝ) : |I μ u| ≤ ‖u‖ := by
  exact u.norm_integral_le_norm (μ : Measure X)

lemma I_neg (μ : ProbabilityMeasure X) (u : X →ᵇ ℝ) : I μ (-u) = -I μ u := by
  simp [I, integral_neg]

lemma I_diff (μ : ProbabilityMeasure X) (u v : X →ᵇ ℝ) :
    |I μ u - I μ v| ≤ ‖u-v‖ := by
  have h := I_bound μ (u-v)
  simpa [I, integral_sub (u.integrable _) (v.integrable _)] using h

lemma bounded (p : Prop) (μ ν : ProbabilityMeasure X) :
    BddAbove ((fun u => I μ u - I ν u) '' U p) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have h₁ := (abs_le.mp (I_bound μ u)).2
  have h₂ := (abs_le.mp (I_bound ν u)).1
  linarith [hu.1]

lemma lower {p : Prop} {μ ν : ProbabilityMeasure X} {u : X →ᵇ ℝ} (hu : u ∈ U p) :
    I μ u - I ν u ≤ D p μ ν := le_csSup (bounded p μ ν) ⟨u, hu, rfl⟩

lemma upper {p : Prop} {μ ν : ProbabilityMeasure X} {r : ℝ}
    (h : ∀ u ∈ U p, I μ u - I ν u ≤ r) : D p μ ν ≤ r :=
  csSup_le ⟨_, ⟨0, zero_mem p, rfl⟩⟩ (by rintro _ ⟨u, hu, rfl⟩; exact h u hu)

lemma nonneg (p : Prop) (μ ν : ProbabilityMeasure X) : 0 ≤ D p μ ν := by
  simpa [I] using (lower (μ := μ) (ν := ν) (zero_mem p))

lemma lower_abs {p : Prop} {μ ν : ProbabilityMeasure X} {u : X →ᵇ ℝ} (hu : u ∈ U p) :
    |I μ u - I ν u| ≤ D p μ ν := by
  have h := lower (μ := μ) (ν := ν) (neg_mem hu)
  rw [I_neg, I_neg] at h
  exact abs_le.mpr ⟨by linarith, lower hu⟩

lemma symm (p : Prop) (μ ν : ProbabilityMeasure X) : D p μ ν = D p ν μ := by
  apply le_antisymm <;> apply upper <;> intro u hu
  · have h := lower_abs (μ := ν) (ν := μ) hu
    linarith [(abs_le.mp h).1]
  · have h := lower_abs (μ := μ) (ν := ν) hu
    linarith [(abs_le.mp h).1]

lemma diag (p : Prop) (μ : ProbabilityMeasure X) : D p μ μ = 0 :=
  le_antisymm (upper (by intros; simp)) (nonneg p μ μ)

lemma triangle (p : Prop) (μ ν κ : ProbabilityMeasure X) : D p μ κ ≤ D p μ ν + D p ν κ :=
  upper (fun u hu => by linarith [lower (μ := μ) (ν := ν) hu, lower (μ := ν) (ν := κ) hu])

lemma prod_I (μ ν : ProbabilityMeasure X) (u : X →ᵇ ℝ) :
    (∫ z : X × X, (u z.1 - u z.2) ∂((μ : Measure X).prod (ν : Measure X))) =
      I μ u - I ν u := by
  rw [integral_sub ((u.integrable _).comp_fst _) ((u.integrable _).comp_snd _),
    integral_fun_fst, integral_fun_snd]
  simp [I]

lemma d_eq (p : Prop) (F : Set (X × X →ᵇ ℝ)) (hF : ∀ f, f ∈ F ↔
    ∃ u ∈ U p, ∀ x y, f (x,y) = u x - u y) (μ ν : ProbabilityMeasure X) :
    dF F μ ν = D p μ ν := by
  unfold dF D
  congr 1
  ext r
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨u, hu, he⟩ := (hF f).mp hf
    exact ⟨u, hu, by change I μ u - I ν u = _; rw [← prod_I]; congr 1; funext z; exact (he z.1 z.2).symm⟩
  · rintro ⟨u, hu, rfl⟩
    let f := u.compContinuous ⟨Prod.fst, continuous_fst⟩ - u.compContinuous ⟨Prod.snd, continuous_snd⟩
    exact ⟨f, (hF f).mpr ⟨u, hu, fun _ _ => rfl⟩, prod_I μ ν u⟩

lemma forward (p : Prop) (μ : ProbabilityMeasure X) (ν : ℕ → ProbabilityMeasure X)
    (h : Tendsto (fun n => D p μ (ν n)) atTop (𝓝 0)) : Tendsto ν atTop (𝓝 μ) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hf ⟨L, hL⟩
  let u : X →ᵇ ℝ := ⟨⟨f, hL.continuous⟩, hf⟩
  let K : ℝ := max 1 (max ‖u‖ (L : ℝ))
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have huK : ‖u‖ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hLK : (L : ℝ) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  let v := K⁻¹ • u
  have hv : v ∈ U p := by
    refine ⟨?_, fun _ => ?_⟩
    · change ‖K⁻¹ • u‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hK), inv_mul_le_iff₀ hK, mul_one]
      exact huK
    · apply LipschitzWith.mk_one
      intro x y
      change dist (K⁻¹ * f x) (K⁻¹ * f y) ≤ dist x y
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hK), inv_mul_le_iff₀ hK]
      exact (by simpa [Real.dist_eq] using hL.dist_le_mul x y : |f x-f y| ≤ (L : ℝ)*dist x y).trans
        (mul_le_mul_of_nonneg_right hLK dist_nonneg)
  have he (a : ProbabilityMeasure X) : I a v = K⁻¹ * I a u := by
    exact integral_const_mul _ _
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ (by simpa using h.const_mul K)
  intro n
  have hh := lower_abs (μ := ν n) (ν := μ) hv
  rw [symm p (ν n) μ, he, he, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hK),
    inv_mul_le_iff₀ hK] at hh
  simpa [Real.dist_eq, I, u, mul_comm] using hh

lemma metric (p : Prop) : IsMetricOn (D (X := X) p) := by
  refine ⟨nonneg p, symm p, ?_, triangle p⟩
  intro μ ν
  constructor
  · intro h
    have ht : Tendsto (fun _ : ℕ => D p μ ν) atTop (𝓝 0) := h ▸ tendsto_const_nhds
    exact tendsto_nhds_unique (forward p μ (fun _ => ν) ht) tendsto_const_nhds
  · rintro rfl
    exact diag p μ

lemma backward (μ : ProbabilityMeasure X) (ν : ℕ → ProbabilityMeasure X)
    (h : Tendsto ν atTop (𝓝 μ)) : Tendsto (fun n => D True μ (ν n)) atTop (𝓝 0) := by
  have hc : IsCompact (closure (U (X := X) True)) := by
    apply arzela_ascoli (Set.Icc (-1 : ℝ) 1) isCompact_Icc
    · intro u x hu
      exact abs_le.mp ((u.norm_coe_le_norm x).trans hu.1)
    · apply UniformEquicontinuous.equicontinuous
      rw [Metric.uniformEquicontinuous_iff]
      exact fun ε hε => ⟨ε, hε, fun x y hxy u => lt_of_le_of_lt ((u.property.2 trivial).dist_le_mul x y |>.trans_eq (by simp)) hxy⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨t, ht, htf, hcover⟩ := exists_finite_cover_balls_of_isCompact_closure hc (show 0 < ε / 4 by positivity)
  have hh := (htf.eventually_all).mpr (fun u _ => (Metric.tendsto_nhds.mp
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h u)) (ε/4) (by positivity))
  filter_upwards [hh] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (nonneg True μ (ν n))]
  refine lt_of_le_of_lt (upper (r := 3*ε/4) ?_) (by linarith)
  intro u hu
  obtain ⟨v, hv, huv⟩ := Set.mem_iUnion₂.mp (hcover hu)
  have hv' : |I (ν n) v - I μ v| < ε / 4 := by simpa [Real.dist_eq, I] using hn v hv
  have hdist : ‖u-v‖ < ε/4 := by simpa [Metric.mem_ball, dist_eq_norm] using huv
  linarith [(abs_le.mp (I_diff μ u v)).2, (abs_le.mp (I_diff (ν n) u v)).1, (abs_lt.mp hv').1]

end OMA.P_mo_303603

open OMA.P_mo_303603

theorem OMA.solution : type_of% @OMA.S_mo_303603.main := by
  intro X _ _ _ _
  have htv : dF (FTV X) = D False := by
    funext μ ν
    apply d_eq
    intro f
    simp [FTV, U]
  have hbl : dF (FBL X) = D True := by
    funext μ ν
    apply d_eq
    intro f
    simp [FBL, U, and_assoc]
  rw [htv, hbl]
  refine ⟨metric False, metric True, forward False, fun μ ν => ⟨forward True μ ν, backward μ ν⟩, ?_⟩
  intro μ
  refine ⟨diag False μ, diag True μ, fun ν hn => ⟨?_, ?_⟩⟩
  · exact lt_of_le_of_ne (nonneg False μ ν) (Ne.symm (fun h => hn ((metric False).2.2.1 μ ν |>.mp h).symm))
  · exact lt_of_le_of_ne (nonneg True μ ν) (Ne.symm (fun h => hn ((metric True).2.2.1 μ ν |>.mp h).symm))
