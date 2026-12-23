import OMAStatements.S_mo_486856

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace MO486856

local instance instMeasC : MeasurableSpace C(unitInterval, ℝ) := borel _
local instance instBorelC : BorelSpace C(unitInterval, ℝ) := ⟨rfl⟩

abbrev Paths := {w : C(unitInterval, ℝ) // w 0 = 0}

def IsWienerLaw (μ : Measure Paths) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ (I : Finset ℝ≥0) (hI : ∀ t ∈ I, t ≤ 1),
      HasLaw
        (fun (w : Paths) (t : I) =>
          w.val ⟨(t.val : ℝ), t.val.property, by exact_mod_cast hI t.val t.property⟩)
        (BrownianReal.projectiveFamily I) μ

/-! ### Section 1.1: Borel structure of continuous paths and Gaussian law uniqueness -/

abbrev RatUnit := {q : ℚ // (q : ℝ) ∈ Set.Icc (0 : ℝ) 1}

lemma continuous_cmap_eval (t : unitInterval) : Continuous (fun w : C(unitInterval, ℝ) => w t) :=
  continuous_eval_const t

lemma closedBall_continuousMap_eq_iInter (w₀ : C(unitInterval, ℝ)) (r : ℝ) (hr : 0 ≤ r) :
    Metric.closedBall w₀ r =
      ⋂ q : RatUnit, {w : C(unitInterval, ℝ) | |w ⟨(q.val : ℝ), q.property⟩ -
        w₀ ⟨(q.val : ℝ), q.property⟩| ≤ r} := by
  ext w
  simp only [Metric.mem_closedBall, Set.mem_iInter]
  constructor
  · intro hw q
    change |w ⟨(q.val : ℝ), q.property⟩ - w₀ ⟨(q.val : ℝ), q.property⟩| ≤ r
    rw [← Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist ⟨(q.val : ℝ), q.property⟩).trans hw
  · intro hq
    refine (ContinuousMap.dist_le hr).mpr fun t => ?_
    have hdense : ∀ ε > (0 : ℝ), ∃ q : RatUnit, |(q.val : ℝ) - t.val| < ε := by
      intro ε hε
      set a : ℝ := max 0 (t.val - ε / 2)
      set b : ℝ := min 1 (t.val + ε / 2)
      have hab : a < b := by
        simp only [a, b, lt_min_iff, max_lt_iff]
        refine ⟨⟨by linarith, by linarith [t.2.2]⟩,
          ⟨by linarith [t.2.1], by linarith⟩⟩
      obtain ⟨q, haq, hqb⟩ := exists_rat_btwn hab
      have hqI : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(le_max_left _ _).trans haq.le, hqb.le.trans (min_le_left _ _)⟩
      refine ⟨⟨q, hqI⟩, abs_lt.mpr ⟨?_, ?_⟩⟩
      · have := (le_max_right 0 (t.val - ε / 2)).trans_lt haq; linarith
      · have := hqb.trans_le (min_le_right 1 (t.val + ε / 2)); linarith
    have hcont : Continuous (fun s : unitInterval => |w s - w₀ s|) :=
      (w.continuous.sub w₀.continuous).abs
    rw [Real.dist_eq]
    by_contra hlt
    have hpos : 0 < |w t - w₀ t| - r := sub_pos.mpr (lt_of_not_ge hlt)
    rw [Metric.continuous_iff] at hcont
    obtain ⟨δ, hδ, hclose⟩ := hcont t (|w t - w₀ t| - r) hpos
    obtain ⟨q, hqδ⟩ := hdense δ hδ
    let s : unitInterval := ⟨(q.val : ℝ), q.property⟩
    have hst : dist s t < δ := by rwa [Subtype.dist_eq, Real.dist_eq]
    have h1 := hclose s hst
    rw [Real.dist_eq] at h1
    have h2 : |w s - w₀ s| ≤ r := hq q
    linarith [(abs_lt.mp h1).1]

lemma borel_continuousMap_eq_comap :
    (borel C(unitInterval, ℝ)) =
      MeasurableSpace.comap (fun (w : C(unitInterval, ℝ)) (t : unitInterval) => w t)
        MeasurableSpace.pi := by
  apply le_antisymm
  · refine MeasurableSpace.generateFrom_le fun U hU => ?_
    let m₁ : MeasurableSpace C(unitInterval, ℝ) :=
      MeasurableSpace.comap (fun (w : C(unitInterval, ℝ)) (t : unitInterval) => w t)
        MeasurableSpace.pi
    have hcb : ∀ (w₀ : C(unitInterval, ℝ)) (r : ℝ), 0 ≤ r →
        @MeasurableSet C(unitInterval, ℝ) m₁ (Metric.closedBall w₀ r) := by
      intro w₀ r hr
      rw [closedBall_continuousMap_eq_iInter w₀ r hr]
      refine @MeasurableSet.iInter _ _ m₁ _ _ fun q => ?_
      let t : unitInterval := ⟨(q.val : ℝ), q.property⟩
      have heval : @Measurable C(unitInterval, ℝ) ℝ m₁ _ (fun w => w t) :=
        (measurable_pi_apply t).comp (comap_measurable _)
      have hfn : @Measurable C(unitInterval, ℝ) ℝ m₁ _ (fun w => |w t - w₀ t|) :=
        (heval.sub measurable_const).abs
      exact hfn measurableSet_Iic
    have hob : ∀ (w₀ : C(unitInterval, ℝ)) (r : ℝ),
        @MeasurableSet C(unitInterval, ℝ) m₁ (Metric.ball w₀ r) := by
      intro w₀ r
      by_cases hr : r ≤ 0
      · rw [Metric.ball_eq_empty.mpr hr]; exact @MeasurableSet.empty _ m₁
      · have hr' : 0 < r := lt_of_not_ge hr
        have heq : Metric.ball w₀ r =
            ⋃ n : ℕ, Metric.closedBall w₀ (max 0 (r - 1 / ((n : ℝ) + 1))) := by
          ext w
          simp only [Metric.mem_ball, Set.mem_iUnion, Metric.mem_closedBall]
          constructor
          · intro hw
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hw)
            exact ⟨n, le_max_of_le_right (by linarith)⟩
          · rintro ⟨n, hn⟩
            have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
            exact hn.trans_lt (max_lt hr' (by linarith))
        rw [heq]
        exact @MeasurableSet.iUnion _ _ m₁ _ _ fun n => hcb w₀ _ (le_max_left _ _)
    have hchoose : ∀ u : U, ∃ r : ℝ, Metric.ball u.1 r ⊆ U ∧ u.1 ∈ Metric.ball u.1 r :=
      fun u => by
        obtain ⟨r, hr, hsub⟩ := (@Metric.isOpen_iff C(unitInterval, ℝ) _ U).mp hU u.1 u.2
        exact ⟨r, hsub, Metric.mem_ball_self hr⟩
    choose rad hrad_sub hrad_mem using hchoose
    have hUeq : U = ⋃ u : U, Metric.ball u.1 (rad u) :=
      Set.Subset.antisymm (fun w hw => Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hrad_mem ⟨w, hw⟩⟩)
        (Set.iUnion_subset fun u => hrad_sub u)
    obtain ⟨S, hSc, hSeq⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun u : U => Metric.ball u.1 (rad u)) (fun _ => Metric.isOpen_ball)
    have : Countable S := hSc.to_subtype
    rw [hUeq, ← hSeq, Set.biUnion_eq_iUnion]
    exact @MeasurableSet.iUnion _ _ m₁ _ _ fun s => hob s.1.1 (rad s.1)
  · rw [MeasurableSpace.comap_le_iff_le_map]
    exact (measurable_pi_lambda _ fun t => (continuous_cmap_eval t).measurable).le_map

lemma measurable_paths_eq_comap :
    (inferInstance : MeasurableSpace Paths) =
      MeasurableSpace.comap (fun (w : Paths) (t : unitInterval) => w.val t)
        MeasurableSpace.pi := by
  change MeasurableSpace.comap Subtype.val (borel C(unitInterval, ℝ)) = _
  rw [borel_continuousMap_eq_comap, MeasurableSpace.comap_comp]
  rfl

lemma paths_comap_eq {Ω : Type*} (F : Ω → Paths) :
    MeasurableSpace.comap F (inferInstance : MeasurableSpace Paths) =
      MeasurableSpace.comap (fun (ω : Ω) (t : unitInterval) => (F ω).val t)
        MeasurableSpace.pi := by
  rw [measurable_paths_eq_comap, MeasurableSpace.comap_comp]
  rfl

lemma measurable_toContinuousMap {Ω : Type*} [MeasurableSpace Ω]
    {F : Ω → C(unitInterval, ℝ)} (hF : ∀ t : unitInterval, Measurable (fun ω => F ω t)) :
    Measurable F := by
  change Measurable[_, borel C(unitInterval, ℝ)] F
  rw [borel_continuousMap_eq_comap, measurable_iff_comap_le, MeasurableSpace.comap_comp]
  exact (measurable_pi_lambda _ hF).comap_le

lemma measurable_toPaths {Ω : Type*} [MeasurableSpace Ω]
    {F : Ω → Paths} (hF : ∀ t : unitInterval, Measurable (fun ω => (F ω).val t)) :
    Measurable F :=
  (measurable_toContinuousMap hF).subtype_mk

lemma measurable_paths_eval (t : unitInterval) : Measurable (fun w : Paths => w.val t) :=
  (continuous_cmap_eval t).measurable.comp measurable_subtype_coe

lemma paths_measure_eq_of_finset (ν₁ ν₂ : Measure Paths)
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h : ∀ I : Finset unitInterval,
      ν₁.map (fun (w : Paths) (t : I) => w.val t) =
        ν₂.map (fun (w : Paths) (t : I) => w.val t)) :
    ν₁ = ν₂ := by
  let cyls : Set (Set Paths) :=
    {A | ∃ (I : Finset unitInterval) (S : Set (I → ℝ)),
      MeasurableSet S ∧ A = (fun (w : Paths) (t : I) => w.val t) ⁻¹' S}
  have hpi : IsPiSystem cyls := by
    rintro A₁ ⟨I₁, S₁, hS₁, rfl⟩ A₂ ⟨I₂, S₂, hS₂, rfl⟩ _
    classical
    let I : Finset unitInterval := I₁ ∪ I₂
    let p₁ : (I → ℝ) → (I₁ → ℝ) := fun f t => f ⟨t.1, Finset.mem_union_left I₂ t.2⟩
    let p₂ : (I → ℝ) → (I₂ → ℝ) := fun f t => f ⟨t.1, Finset.mem_union_right I₁ t.2⟩
    have hp₁ : Measurable p₁ := measurable_pi_lambda _ fun _ => measurable_pi_apply _
    have hp₂ : Measurable p₂ := measurable_pi_lambda _ fun _ => measurable_pi_apply _
    exact ⟨I, p₁ ⁻¹' S₁ ∩ p₂ ⁻¹' S₂, (hp₁ hS₁).inter (hp₂ hS₂), rfl⟩
  have hgen : (inferInstance : MeasurableSpace Paths) = MeasurableSpace.generateFrom cyls := by
    apply le_antisymm
    · rw [measurable_paths_eq_comap, MeasurableSpace.pi_eq_generateFrom_projections,
        MeasurableSpace.comap_generateFrom]
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨_, ⟨t, B, hB, rfl⟩, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ?_
      refine ⟨{t}, (fun f : ({t} : Finset unitInterval) → ℝ => f ⟨t, Finset.mem_singleton_self t⟩)
        ⁻¹' B, (measurable_pi_apply _) hB, rfl⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨I, S, hS, rfl⟩
      exact (measurable_pi_lambda _ fun t => measurable_paths_eval t.1) hS
  refine ext_of_generate_finite cyls hgen hpi (fun A hA => ?_) (by simp)
  obtain ⟨I, S, hS, rfl⟩ := hA
  have hm : Measurable (fun (w : Paths) (t : I) => w.val t) :=
    measurable_pi_lambda _ fun t => measurable_paths_eval t.1
  rw [← Measure.map_apply hm hS, h I, Measure.map_apply hm hS]

lemma memLp_two_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 ν) :
    MemLp (fun ω => ∑ i ∈ s, f i ω) 2 ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isGaussian_memLp_eval {ι : Type*} [Fintype ι]
    (ν : Measure (ι → ℝ)) [IsGaussian ν] (i : ι) :
    MemLp (fun x : ι → ℝ => x i) 2 ν := by
  have hG : IsGaussian (ν.map (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i)) :=
    ProbabilityTheory.isGaussian_map (μ := ν)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i)
  have hlaw : HasGaussianLaw (fun x : ι → ℝ => x i) ν := ⟨hG⟩
  exact hlaw.memLp_two

lemma dual_pi_expand {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : StrongDual ℝ (ι → ℝ)) (x : ι → ℝ) :
    L x = ∑ i : ι, L (Pi.single i 1) * x i := by
  have hx : x = ∑ i : ι, x i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  calc L x = L (∑ i : ι, x i • Pi.single i (1 : ℝ)) := congrArg L hx
    _ = ∑ i : ι, L (Pi.single i 1) * x i := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]

lemma isGaussian_dual_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : Measure (ι → ℝ)) [IsGaussian ν] (L : StrongDual ℝ (ι → ℝ)) :
    ∫ x : ι → ℝ, L x ∂ν = ∑ i : ι, L (Pi.single i 1) * ∫ x, x i ∂ν := by
  have h : (fun x : ι → ℝ => L x) = fun x => ∑ i : ι, L (Pi.single i 1) * x i :=
    funext (dual_pi_expand L)
  rw [h, integral_finsetSum _ fun i _ =>
    ((isGaussian_memLp_eval ν i).integrable one_le_two).const_mul _]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

lemma isGaussian_dual_variance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : Measure (ι → ℝ)) [IsGaussian ν] (L : StrongDual ℝ (ι → ℝ)) :
    Var[L; ν] = ∑ i : ι, ∑ j : ι,
      L (Pi.single i 1) * L (Pi.single j 1) * cov[fun x => x i, fun x => x j; ν] := by
  rw [← covariance_self L.continuous.aemeasurable]
  let g : ι → (ι → ℝ) → ℝ := fun i x => L (Pi.single i 1) * x i
  have hmem : ∀ i : ι, MemLp (g i) 2 ν := fun i =>
    (isGaussian_memLp_eval ν i).const_mul (L (Pi.single i 1))
  have hfun : (L : (ι → ℝ) → ℝ) = ∑ i : ι, g i := by
    ext x; rw [Finset.sum_apply]; exact dual_pi_expand L x
  have hsum : MemLp (∑ i : ι, g i) 2 ν := by
    have : (∑ i : ι, g i) = fun x => ∑ i : ι, g i x := by ext x; simp
    rw [this]; exact memLp_two_finset_sum Finset.univ fun i _ => hmem i
  calc cov[L, L; ν] = cov[∑ i : ι, g i, ∑ j : ι, g j; ν] := by rw [hfun]
    _ = ∑ i : ι, cov[g i, ∑ j : ι, g j; ν] := covariance_sum_left hmem hsum
    _ = ∑ i : ι, ∑ j : ι, L (Pi.single i 1) * L (Pi.single j 1) *
          cov[fun x => x i, fun x => x j; ν] := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [covariance_sum_right hmem (hmem i)]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [g]
        rw [covariance_const_mul_left, covariance_const_mul_right]
        ring

lemma finset_gaussian_eq_of_mean_cov {ι : Type*} [Fintype ι]
    (ν₁ ν₂ : Measure (ι → ℝ)) [IsGaussian ν₁] [IsGaussian ν₂]
    (hm : ∀ i : ι, ∫ x, x i ∂ν₁ = ∫ x, x i ∂ν₂)
    (hc : ∀ i j : ι, cov[fun x => x i, fun x => x j; ν₁] =
      cov[fun x => x i, fun x => x j; ν₂]) :
    ν₁ = ν₂ := by
  classical
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [IsGaussian.charFunDual_eq, IsGaussian.charFunDual_eq]
  have h1 : ∫ x : ι → ℝ, (L x : ℂ) ∂ν₁ = ∫ x : ι → ℝ, (L x : ℂ) ∂ν₂ := by
    rw [integral_complex_ofReal, integral_complex_ofReal,
      isGaussian_dual_integral ν₁ L, isGaussian_dual_integral ν₂ L]
    simp_rw [hm]
  have h2 : Var[L; ν₁] = Var[L; ν₂] := by
    rw [isGaussian_dual_variance ν₁ L, isGaussian_dual_variance ν₂ L]
    simp_rw [hc]
  rw [h1, h2]

/-! ### Section 1.2: Existence of Wiener measure via Levy-Ciesielski series -/

abbrev LCIdx := Unit ⊕ (Σ n : ℕ, Fin (2 ^ n))

noncomputable def binMeas (n j : ℕ) (t : ℝ) : ℝ :=
  max 0 (min t (((j : ℝ) + 1) / (2 : ℝ) ^ n) - (j : ℝ) / (2 : ℝ) ^ n)

lemma binMeas_nonneg (n j : ℕ) (t : ℝ) : 0 ≤ binMeas n j t := le_max_left _ _

lemma binMeas_le (n j : ℕ) (t : ℝ) : binMeas n j t ≤ 1 / (2 : ℝ) ^ n := by
  refine max_le (by positivity) ?_
  have h : min t (((j : ℝ) + 1) / (2 : ℝ) ^ n) ≤ ((j : ℝ) + 1) / (2 : ℝ) ^ n :=
    min_le_right _ _
  have h2 : ((j : ℝ) + 1) / (2 : ℝ) ^ n - (j : ℝ) / (2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n := by ring
  linarith

lemma binMeas_add_split (n k : ℕ) (t : ℝ) :
    binMeas (n + 1) (2 * k) t + binMeas (n + 1) (2 * k + 1) t = binMeas n k t := by
  unfold binMeas
  set d : ℝ := (2 : ℝ) ^ n
  have hd : 0 < d := by positivity
  have hpow : (2 : ℝ) ^ (n + 1) = 2 * d := by rw [pow_succ]; ring
  have ha : ((2 * k : ℕ) : ℝ) / (2 * d) = (k : ℝ) / d := by push_cast; field_simp
  have hm1 : (((2 * k : ℕ) : ℝ) + 1) / (2 * d) = ((k : ℝ) + 1 / 2) / d := by
    push_cast; field_simp
  have hm2 : ((2 * k + 1 : ℕ) : ℝ) / (2 * d) = ((k : ℝ) + 1 / 2) / d := by
    push_cast; field_simp
  have hb : (((2 * k + 1 : ℕ) : ℝ) + 1) / (2 * d) = ((k : ℝ) + 1) / d := by
    push_cast; field_simp; ring
  change max 0 (min t ((((2 * k : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (n + 1)) -
      ((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)) +
    max 0 (min t ((((2 * k + 1 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (n + 1)) -
      ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)) =
    max 0 (min t (((k : ℝ) + 1) / d) - (k : ℝ) / d)
  rw [hpow, ha, hm1, hm2, hb]
  set a : ℝ := (k : ℝ) / d
  set m : ℝ := ((k : ℝ) + 1 / 2) / d
  set b : ℝ := ((k : ℝ) + 1) / d
  have ham : a < m := div_lt_div_of_pos_right (by linarith) hd
  have hmb : m < b := div_lt_div_of_pos_right (by linarith) hd
  by_cases h1 : t ≤ a
  · rw [min_eq_left (h1.trans ham.le), min_eq_left (h1.trans (ham.trans hmb).le),
      max_eq_left (sub_nonpos.mpr h1), max_eq_left (sub_nonpos.mpr (h1.trans ham.le)), add_zero]
  · by_cases h2 : t ≤ m
    · rw [min_eq_left h2, min_eq_left (h2.trans hmb.le),
        max_eq_right (by linarith), max_eq_left (sub_nonpos.mpr h2), add_zero]
    · by_cases h3 : t ≤ b
      · rw [min_eq_right (le_of_not_ge h2), min_eq_left h3,
          max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
        ring
      · rw [min_eq_right (le_of_not_ge h2), min_eq_right (le_of_not_ge h3),
          max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
        ring

noncomputable def schauder (n : ℕ) (k : Fin (2 ^ n)) (t : ℝ) : ℝ :=
  Real.sqrt ((2 : ℝ) ^ n) *
    (binMeas (n + 1) (2 * k.val) t - binMeas (n + 1) (2 * k.val + 1) t)

lemma continuous_schauder (n : ℕ) (k : Fin (2 ^ n)) : Continuous (schauder n k) := by
  unfold schauder binMeas
  fun_prop

lemma schauder_zero (n : ℕ) (k : Fin (2 ^ n)) : schauder n k 0 = 0 := by
  have h0 : ∀ m j : ℕ, binMeas m j 0 = 0 := fun m j => by
    unfold binMeas
    have hj : 0 ≤ (j : ℝ) / (2 : ℝ) ^ m := by positivity
    have hj1 : 0 ≤ ((j : ℝ) + 1) / (2 : ℝ) ^ m := by positivity
    rw [min_eq_left hj1, max_eq_left (by linarith)]
  simp [schauder, h0]

lemma schauder_nonneg (n : ℕ) (k : Fin (2 ^ n)) (t : ℝ) : 0 ≤ schauder n k t := by
  refine mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr ?_)
  unfold binMeas
  set d : ℝ := (2 : ℝ) ^ (n + 1)
  have hd : 0 < d := by positivity
  set a : ℝ := ((2 * k.val : ℕ) : ℝ) / d
  set m : ℝ := (((2 * k.val : ℕ) : ℝ) + 1) / d
  have hm' : ((2 * k.val + 1 : ℕ) : ℝ) / d = m := by simp [m]
  set b : ℝ := (((2 * k.val + 1 : ℕ) : ℝ) + 1) / d
  rw [hm']
  have hba : b - m = m - a := by simp only [a, m, b]; push_cast; ring
  refine max_le (le_max_left _ _) ?_
  by_cases htm : t ≤ m
  · exact (sub_nonpos.mpr (min_le_of_left_le htm)).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right 0 (min t m - a))
    rw [min_eq_right (le_of_not_ge htm)]
    have := min_le_right t b
    linarith

lemma schauder_le (n : ℕ) (k : Fin (2 ^ n)) (t : ℝ) :
    schauder n k t ≤ (Real.sqrt 2)⁻¹ ^ n := by
  have h1 : binMeas (n + 1) (2 * k.val) t - binMeas (n + 1) (2 * k.val + 1) t ≤
      1 / (2 : ℝ) ^ (n + 1) := by
    have := binMeas_le (n + 1) (2 * k.val) t
    have := binMeas_nonneg (n + 1) (2 * k.val + 1) t
    linarith
  have hspow : ∀ r : ℕ, Real.sqrt ((2 : ℝ) ^ r) = (Real.sqrt 2) ^ r := fun r => by
    induction r with
    | zero => simp
    | succ m ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  calc schauder n k t
      ≤ Real.sqrt ((2 : ℝ) ^ n) * (1 / (2 : ℝ) ^ (n + 1)) :=
        mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt ((2 : ℝ) ^ n) * (1 / (2 : ℝ) ^ n) := by
        gcongr
        · norm_num
        · exact Nat.le_succ n
    _ = (Real.sqrt 2)⁻¹ ^ n := by
        rw [hspow n, inv_pow]
        have hs : (Real.sqrt 2) ^ n ≠ 0 := by positivity
        have h2 : (2 : ℝ) ^ n = (Real.sqrt 2) ^ n * (Real.sqrt 2) ^ n := by
          rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
        rw [h2]; field_simp

lemma schauder_eq_zero_of_outside (n : ℕ) (k : Fin (2 ^ n)) {t : ℝ}
    (ht : t ≤ (k.val : ℝ) / (2 : ℝ) ^ n ∨ ((k.val : ℝ) + 1) / (2 : ℝ) ^ n ≤ t) :
    schauder n k t = 0 := by
  unfold schauder binMeas
  set d : ℝ := (2 : ℝ) ^ n
  have hd : 0 < d := by positivity
  have hpow : (2 : ℝ) ^ (n + 1) = 2 * d := by rw [pow_succ]; ring
  have ha : ((2 * k.val : ℕ) : ℝ) / (2 * d) = (k.val : ℝ) / d := by push_cast; field_simp
  have hm1 : (((2 * k.val : ℕ) : ℝ) + 1) / (2 * d) = ((k.val : ℝ) + 1 / 2) / d := by
    push_cast; field_simp
  have hm2 : ((2 * k.val + 1 : ℕ) : ℝ) / (2 * d) = ((k.val : ℝ) + 1 / 2) / d := by
    push_cast; field_simp
  have hb : (((2 * k.val + 1 : ℕ) : ℝ) + 1) / (2 * d) = ((k.val : ℝ) + 1) / d := by
    push_cast; field_simp; ring
  rw [hpow, ha, hm1, hm2, hb]
  rcases ht with hle | hge
  · have h1 : t ≤ ((k.val : ℝ) + 1 / 2) / d :=
      hle.trans (div_le_div_of_nonneg_right (by linarith) hd.le)
    have h2 : t ≤ ((k.val : ℝ) + 1) / d :=
      hle.trans (div_le_div_of_nonneg_right (by linarith) hd.le)
    rw [min_eq_left h1, min_eq_left h2, max_eq_left (by linarith), max_eq_left (by linarith),
      sub_self, mul_zero]
  · have h1 : ((k.val : ℝ) + 1 / 2) / d ≤ t :=
      (div_le_div_of_nonneg_right (by linarith) hd.le).trans hge
    rw [min_eq_right h1, min_eq_right hge]
    have hpos1 : 0 ≤ ((k.val : ℝ) + 1 / 2) / d - (k.val : ℝ) / d :=
      sub_nonneg.mpr (div_le_div_of_nonneg_right (by linarith) hd.le)
    have hpos2 : 0 ≤ ((k.val : ℝ) + 1) / d - ((k.val : ℝ) + 1 / 2) / d :=
      sub_nonneg.mpr (div_le_div_of_nonneg_right (by linarith) hd.le)
    rw [max_eq_right hpos1, max_eq_right hpos2]
    have hsub : ((k.val : ℝ) + 1 / 2) / d - (k.val : ℝ) / d -
        (((k.val : ℝ) + 1) / d - ((k.val : ℝ) + 1 / 2) / d) = 0 := by ring
    rw [hsub, mul_zero]

lemma sum_schauder_le (n : ℕ) (t : ℝ) :
    ∑ k : Fin (2 ^ n), schauder n k t ≤ (Real.sqrt 2)⁻¹ ^ n := by
  by_cases h0 : t ≤ 0
  · rw [Finset.sum_eq_zero fun k _ =>
      schauder_eq_zero_of_outside n k (Or.inl (h0.trans (by positivity)))]
    positivity
  · have ht0 : 0 < t := lt_of_not_ge h0
    set m : ℕ := Nat.floor (t * (2 : ℝ) ^ n)
    by_cases hm : m < 2 ^ n
    · rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin (2 ^ n))]
      · exact schauder_le n ⟨m, hm⟩ t
      · intro k _ hne
        refine schauder_eq_zero_of_outside n k ?_
        have hd : 0 < (2 : ℝ) ^ n := by positivity
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · right
          have hkm : ((k.val : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast hlt
          exact (div_le_iff₀ hd).mpr (hkm.trans (Nat.floor_le (by positivity)))
        · left
          have hmk : ((m : ℝ) + 1) ≤ (k.val : ℝ) := by exact_mod_cast hgt
          exact (le_div_iff₀ hd).mpr ((Nat.lt_floor_add_one _).le.trans hmk)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · positivity
      · intro k _
        refine schauder_eq_zero_of_outside n k (Or.inr ?_)
        have hd : 0 < (2 : ℝ) ^ n := by positivity
        have hkm : ((k.val : ℝ) + 1) ≤ (m : ℝ) := by
          have : k.val + 1 ≤ m := k.isLt.trans_le (le_of_not_gt hm)
          exact_mod_cast this
        exact (div_le_iff₀ hd).mpr (hkm.trans (Nat.floor_le (by positivity)))

lemma schauder_parseval_partial (N : ℕ) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    s * t + ∑ n ∈ Finset.range N, ∑ k : Fin (2 ^ n), schauder n k s * schauder n k t =
      (2 : ℝ) ^ N * ∑ j : Fin (2 ^ N), binMeas N j.val s * binMeas N j.val t := by
  induction N with
  | zero =>
    have hb0 : ∀ {u : ℝ}, u ∈ Set.Icc (0 : ℝ) 1 → binMeas 0 0 u = u := fun {u} hu => by
      simp [binMeas, min_eq_left hu.2, max_eq_right hu.1]
    simp [hb0 hs, hb0 ht]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    have hpair : ∑ j : Fin (2 ^ (n + 1)), binMeas (n + 1) j.val s * binMeas (n + 1) j.val t =
        ∑ k : Fin (2 ^ n), (binMeas (n + 1) (2 * k.val) s * binMeas (n + 1) (2 * k.val) t +
          binMeas (n + 1) (2 * k.val + 1) s * binMeas (n + 1) (2 * k.val + 1) t) := by
      let e : Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n + 1)) :=
        { toFun := fun p => ⟨2 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
          invFun := fun j => ⟨⟨j.val / 2, by have := j.isLt; omega⟩,
            ⟨j.val % 2, Nat.mod_lt _ (by omega)⟩⟩
          left_inv := fun p => by
            ext <;> simp <;> have := p.2.isLt <;> omega
          right_inv := fun j => by ext; simp; omega }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [e, Fin.sum_univ_two]
    rw [hpair, pow_succ, show (2 : ℝ) ^ n * 2 = 2 * (2 : ℝ) ^ n from mul_comm _ _,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [schauder]
    have hsq : Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt ((2 : ℝ) ^ n) = (2 : ℝ) ^ n :=
      Real.mul_self_sqrt (by positivity)
    rw [← binMeas_add_split n k.val s, ← binMeas_add_split n k.val t]
    calc (2 : ℝ) ^ n * ((binMeas (n + 1) (2 * k.val) s + binMeas (n + 1) (2 * k.val + 1) s) *
            (binMeas (n + 1) (2 * k.val) t + binMeas (n + 1) (2 * k.val + 1) t)) +
          Real.sqrt ((2 : ℝ) ^ n) *
              (binMeas (n + 1) (2 * k.val) s - binMeas (n + 1) (2 * k.val + 1) s) *
            (Real.sqrt ((2 : ℝ) ^ n) *
              (binMeas (n + 1) (2 * k.val) t - binMeas (n + 1) (2 * k.val + 1) t))
        = (2 : ℝ) ^ n * ((binMeas (n + 1) (2 * k.val) s + binMeas (n + 1) (2 * k.val + 1) s) *
            (binMeas (n + 1) (2 * k.val) t + binMeas (n + 1) (2 * k.val + 1) t)) +
          (Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt ((2 : ℝ) ^ n)) *
            ((binMeas (n + 1) (2 * k.val) s - binMeas (n + 1) (2 * k.val + 1) s) *
              (binMeas (n + 1) (2 * k.val) t - binMeas (n + 1) (2 * k.val + 1) t)) := by ring
      _ = 2 * (2 : ℝ) ^ n *
          (binMeas (n + 1) (2 * k.val) s * binMeas (n + 1) (2 * k.val) t +
            binMeas (n + 1) (2 * k.val + 1) s * binMeas (n + 1) (2 * k.val + 1) t) := by
          rw [hsq]; ring

lemma sum_binMeas_eq (N : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ∑ j : Fin (2 ^ N), binMeas N j.val u = u := by
  have htel : ∀ m : ℕ, m ≤ 2 ^ N →
      ∑ j ∈ Finset.range m, binMeas N j u = min u ((m : ℝ) / (2 : ℝ) ^ N) := by
    intro m hm
    induction m with
    | zero => simp [hu.1]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm)]
      unfold binMeas
      have hd : 0 < (2 : ℝ) ^ N := by positivity
      set a : ℝ := (k : ℝ) / (2 : ℝ) ^ N
      set b : ℝ := ((k : ℝ) + 1) / (2 : ℝ) ^ N
      have hab : a < b := div_lt_div_of_pos_right (by linarith) hd
      have hcast : ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N = b := by simp [b]
      rw [hcast]
      by_cases h1 : u ≤ a
      · rw [min_eq_left h1, min_eq_left (h1.trans hab.le), max_eq_left (by linarith), add_zero]
      · rw [min_eq_right (le_of_not_ge h1)]
        have hpos : 0 ≤ min u b - a :=
          sub_nonneg.mpr (le_min (le_of_not_ge h1) hab.le)
        rw [max_eq_right hpos]; ring
  rw [Fin.sum_univ_eq_sum_range (fun j => binMeas N j u), htel (2 ^ N) le_rfl, Nat.cast_pow,
    Nat.cast_ofNat,
    div_self (by positivity), min_eq_left hu.2]

lemma tendsto_schauder_parseval {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto
      (fun N : ℕ =>
        s * t + ∑ n ∈ Finset.range N, ∑ k : Fin (2 ^ n), schauder n k s * schauder n k t)
      atTop (𝓝 (min s t)) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N₀, fun N hN => ?_⟩
  rw [Real.dist_eq, schauder_parseval_partial N hs ht]
  have hu : min s t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min hs.1 ht.1, (min_le_left s t).trans hs.2⟩
  set d : ℝ := (2 : ℝ) ^ N
  have hd : 0 < d := by positivity
  have hdiff : d * (∑ j : Fin (2 ^ N), binMeas N j.val s * binMeas N j.val t) - min s t =
      ∑ j : Fin (2 ^ N),
        (d * (binMeas N j.val s * binMeas N j.val t) - binMeas N j.val (min s t)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_binMeas_eq N hu]
  rw [hdiff]
  set m : ℕ := Nat.floor (min s t * d)
  have hterm_eq : ∀ j : Fin (2 ^ N), j.val ≠ m →
      d * (binMeas N j.val s * binMeas N j.val t) - binMeas N j.val (min s t) = 0 := by
    intro j hj
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · have hle : ((j.val : ℝ) + 1) / d ≤ min s t := by
        have hjm : (j.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
        exact (div_le_iff₀ hd).mpr (hjm.trans (Nat.floor_le (mul_nonneg hu.1 hd.le)))
      have heval : ∀ v : ℝ, min s t ≤ v → binMeas N j.val v = 1 / d := fun v hv => by
        unfold binMeas
        change max 0 (min v (((j.val : ℝ) + 1) / d) - (j.val : ℝ) / d) = 1 / d
        rw [min_eq_right (hle.trans hv)]
        have hsub : ((j.val : ℝ) + 1) / d - (j.val : ℝ) / d = 1 / d := by ring
        rw [hsub, max_eq_right (by positivity)]
      rw [heval s (min_le_left s t), heval t (min_le_right s t), heval (min s t) le_rfl]
      field_simp; ring
    · have hge : min s t ≤ (j.val : ℝ) / d := by
        have hmj : (m : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hgt
        exact (le_div_iff₀ hd).mpr ((Nat.lt_floor_add_one _).le.trans hmj)
      have hzero : ∀ v : ℝ, v ≤ (j.val : ℝ) / d → binMeas N j.val v = 0 := fun v hv => by
        unfold binMeas
        have hv1 : v ≤ ((j.val : ℝ) + 1) / d :=
          hv.trans (div_le_div_of_nonneg_right (by linarith) hd.le)
        change max 0 (min v (((j.val : ℝ) + 1) / d) - (j.val : ℝ) / d) = 0
        rw [min_eq_left hv1, max_eq_left (by linarith)]
      rw [hzero (min s t) hge]
      rcases min_cases s t with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1] at hge; rw [hzero s hge]; ring
      · rw [h1] at hge; rw [hzero t hge]; ring
  have hle_inv :
      |∑ j : Fin (2 ^ N),
          (d * (binMeas N j.val s * binMeas N j.val t) - binMeas N j.val (min s t))| ≤ 1 / d := by
    by_cases hm : m < 2 ^ N
    · rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin (2 ^ N))]
      · have ha0 : 0 ≤ d * (binMeas N m s * binMeas N m t) :=
          mul_nonneg hd.le (mul_nonneg (binMeas_nonneg _ _ _) (binMeas_nonneg _ _ _))
        have ha1 : d * (binMeas N m s * binMeas N m t) ≤ 1 / d := by
          calc d * (binMeas N m s * binMeas N m t)
              ≤ d * ((1 / d) * (1 / d)) := by
                gcongr
                · exact binMeas_nonneg _ _ _
                · exact binMeas_le N m s
                · exact binMeas_le N m t
            _ = 1 / d := by field_simp
        have hb0 : 0 ≤ binMeas N m (min s t) := binMeas_nonneg _ _ _
        have hb1 : binMeas N m (min s t) ≤ 1 / d := binMeas_le N m (min s t)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · intro j _ hne; exact hterm_eq j (Fin.val_ne_of_ne hne)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero fun j _ => hterm_eq j (ne_of_lt (j.isLt.trans_le (le_of_not_gt hm))),
        abs_zero]
      positivity
  have hpow_eq : 1 / d = (1 / 2 : ℝ) ^ N := by simp [d, one_div, inv_pow]
  have hmon : (1 / 2 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ N₀ :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hN
  linarith

lemma stdGaussian_pos_tail {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 1).real {x : ℝ | a < x} ≤ Real.exp (-a ^ 2 / 2) := by
  have hint : Integrable (fun x : ℝ => Real.exp (a * x)) (gaussianReal 0 1) := by
    have h := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) a
    simpa using h
  have hmgf : ∫ x : ℝ, Real.exp (a * x) ∂(gaussianReal 0 1) = Real.exp (a ^ 2 / 2) := by
    have := mgf_gaussianReal (p := gaussianReal 0 1) (μ := 0) (v := 1) (X := id) (by simp) a
    simpa [mgf] using this
  have hsub : {x : ℝ | a < x} ⊆ {x : ℝ | Real.exp (a ^ 2) ≤ Real.exp (a * x)} := by
    intro x (hx : a < x)
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le)
    hint (Real.exp (a ^ 2))
  rw [hmgf] at hmark
  refine (measureReal_mono hsub).trans ?_
  have h3 : Real.exp (-a ^ 2) * (Real.exp (a ^ 2) *
      (gaussianReal 0 1).real {x : ℝ | Real.exp (a ^ 2) ≤ Real.exp (a * x)}) ≤
      Real.exp (-a ^ 2) * Real.exp (a ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left hmark (Real.exp_pos _).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← Real.exp_add] at h3
  exact h3.trans_eq (by congr 1; ring)

lemma stdGaussian_abs_tail {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 1) {x : ℝ | a < |x|} ≤ ENNReal.ofReal (2 * Real.exp (-a ^ 2 / 2)) := by
  have hpos : (gaussianReal 0 1) {x : ℝ | a < x} ≤ ENNReal.ofReal (Real.exp (-a ^ 2 / 2)) := by
    rw [← ofReal_measureReal (s := {x : ℝ | a < x})]
    exact ENNReal.ofReal_le_ofReal (stdGaussian_pos_tail ha)
  have hneg : (gaussianReal 0 1) {x : ℝ | a < -x} ≤ ENNReal.ofReal (Real.exp (-a ^ 2 / 2)) := by
    have hmap : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
      simpa using (gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0)))
    have heq : (gaussianReal 0 1) {x : ℝ | a < -x} = (gaussianReal 0 1) (Set.Ioi a) := by
      conv_rhs => rw [← hmap]
      rw [Measure.map_apply measurable_neg measurableSet_Ioi]
      rfl
    rw [heq]; exact hpos
  have hunion : {x : ℝ | a < |x|} ⊆ {x : ℝ | a < x} ∪ {x : ℝ | a < -x} :=
    fun x (hx : a < |x|) => lt_abs.mp hx
  calc (gaussianReal 0 1) {x : ℝ | a < |x|}
      ≤ (gaussianReal 0 1) {x : ℝ | a < x} + (gaussianReal 0 1) {x : ℝ | a < -x} :=
        (measure_mono hunion).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (Real.exp (-a ^ 2 / 2)) + ENNReal.ofReal (Real.exp (-a ^ 2 / 2)) :=
        add_le_add hpos hneg
    _ = ENNReal.ofReal (2 * Real.exp (-a ^ 2 / 2)) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

noncomputable def lcMeasure : Measure (LCIdx → ℝ) :=
  Measure.infinitePi (fun _ : LCIdx => gaussianReal 0 1)

def lcIdPath : C(unitInterval, ℝ) := ⟨fun t => t.val, continuous_subtype_val⟩

noncomputable def lcSchauderPath (n : ℕ) (k : Fin (2 ^ n)) : C(unitInterval, ℝ) :=
  ⟨fun t => schauder n k t.val, (continuous_schauder n k).comp continuous_subtype_val⟩

noncomputable def lcLevel (n : ℕ) (ω : LCIdx → ℝ) : C(unitInterval, ℝ) :=
  ∑ k : Fin (2 ^ n), ω (Sum.inr ⟨n, k⟩) • lcSchauderPath n k

def lcBad (n : ℕ) : Set (LCIdx → ℝ) :=
  {ω | ∃ k : Fin (2 ^ n), 2 * ((n : ℝ) + 1) < |ω (Sum.inr ⟨n, k⟩)|}

lemma lcLevel_norm_of_not_bad {n : ℕ} {ω : LCIdx → ℝ} (hω : ω ∉ lcBad n) :
    ‖lcLevel n ω‖ ≤ 2 * ((n : ℝ) + 1) * (Real.sqrt 2)⁻¹ ^ n := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  simp only [lcLevel, ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, lcSchauderPath, ContinuousMap.coe_mk]
  have hle : ∀ k : Fin (2 ^ n), |ω (Sum.inr ⟨n, k⟩)| ≤ 2 * ((n : ℝ) + 1) := by
    intro k; by_contra hk; exact hω ⟨k, lt_of_not_ge hk⟩
  calc |∑ k : Fin (2 ^ n), ω (Sum.inr ⟨n, k⟩) * schauder n k t.val|
      ≤ ∑ k : Fin (2 ^ n), |ω (Sum.inr ⟨n, k⟩) * schauder n k t.val| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin (2 ^ n), |ω (Sum.inr ⟨n, k⟩)| * schauder n k t.val := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [abs_mul, abs_of_nonneg (schauder_nonneg n k t.val)]
    _ ≤ ∑ k : Fin (2 ^ n), (2 * ((n : ℝ) + 1)) * schauder n k t.val :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hle k) (schauder_nonneg n k t.val)
    _ = 2 * ((n : ℝ) + 1) * ∑ k : Fin (2 ^ n), schauder n k t.val := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * ((n : ℝ) + 1) * (Real.sqrt 2)⁻¹ ^ n :=
        mul_le_mul_of_nonneg_left (sum_schauder_le n t.val) (by positivity)

lemma summable_lcBound :
    Summable (fun n : ℕ => 2 * ((n : ℝ) + 1) * (Real.sqrt 2)⁻¹ ^ n) := by
  have hr : ‖(Real.sqrt 2)⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have h1 : Summable (fun n : ℕ => (n : ℝ) * (Real.sqrt 2)⁻¹ ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have h2 : Summable (fun n : ℕ => (Real.sqrt 2)⁻¹ ^ n) :=
    summable_geometric_of_norm_lt_one hr
  have h3 := (h1.add h2).mul_left 2
  refine h3.congr fun n => by ring

def lcGood : Set (LCIdx → ℝ) := ⋃ N : ℕ, ⋂ n ≥ N, (lcBad n)ᶜ

lemma measurableSet_lcGood : MeasurableSet lcGood := by
  refine MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => MeasurableSet.compl ?_
  have : lcBad n =
      ⋃ k : Fin (2 ^ n), {ω : LCIdx → ℝ | 2 * ((n : ℝ) + 1) < |ω (Sum.inr ⟨n, k⟩)|} := by
    ext ω; simp [lcBad]
  rw [this]
  exact MeasurableSet.iUnion fun k =>
    (continuous_abs.measurable.comp (measurable_pi_apply (Sum.inr (⟨n, k⟩ : Σ m : ℕ,
      Fin (2 ^ m))))) measurableSet_Ioi

lemma exp_two_ge_five : (5 : ℝ) ≤ Real.exp 2 := by
  have h := Real.add_one_le_exp (0.5 : ℝ)
  have h0 : 0 ≤ Real.exp 0.5 := (Real.exp_pos _).le
  have h1 : (2.25 : ℝ) ≤ Real.exp 1 := by
    have he1 : Real.exp 1 = Real.exp 0.5 * Real.exp 0.5 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith

lemma lcMeasure_compl_lcGood : lcMeasure lcGoodᶜ = 0 := by
  have hsub : lcGoodᶜ = limsup lcBad atTop := by
    rw [limsup_eq_iInf_iSup_of_nat]
    ext ω; simp [lcGood]
  rw [hsub]
  refine measure_limsup_atTop_eq_zero (ne_of_lt ?_)
  have hq : 2 * Real.exp (-2) < 1 := by
    rw [Real.exp_neg]
    calc 2 * (Real.exp 2)⁻¹ ≤ 2 * (5 : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) exp_two_ge_five) (by norm_num)
      _ < 1 := by norm_num
  have hle : ∀ n : ℕ, lcMeasure (lcBad n) ≤
      ENNReal.ofReal (2 * (2 * Real.exp (-2)) ^ n) := by
    intro n
    have hunion : lcBad n = ⋃ k : Fin (2 ^ n),
        {ω : LCIdx → ℝ | 2 * ((n : ℝ) + 1) < |ω (Sum.inr ⟨n, k⟩)|} := by
      ext ω; simp [lcBad]
    rw [hunion]
    calc lcMeasure (⋃ k : Fin (2 ^ n),
            {ω : LCIdx → ℝ | 2 * ((n : ℝ) + 1) < |ω (Sum.inr ⟨n, k⟩)|})
        ≤ ∑ k : Fin (2 ^ n),
            lcMeasure {ω : LCIdx → ℝ | 2 * ((n : ℝ) + 1) < |ω (Sum.inr ⟨n, k⟩)|} :=
          measure_iUnion_fintype_le _ _
      _ = ∑ _k : Fin (2 ^ n), (gaussianReal 0 1) {x : ℝ | 2 * ((n : ℝ) + 1) < |x|} := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hmap := Measure.infinitePi_map_eval (fun _ : LCIdx => gaussianReal 0 1)
            (Sum.inr ⟨n, k⟩)
          have hset : MeasurableSet {x : ℝ | 2 * ((n : ℝ) + 1) < |x|} :=
            continuous_abs.measurable measurableSet_Ioi
          have hmp := Measure.map_apply
            (μ := Measure.infinitePi (fun _ : LCIdx => gaussianReal 0 1))
            (measurable_pi_apply (Sum.inr ⟨n, k⟩)) hset
          rw [hmap] at hmp
          exact hmp.symm
      _ ≤ ∑ _k : Fin (2 ^ n),
            ENNReal.ofReal (2 * Real.exp (-(2 * ((n : ℝ) + 1)) ^ 2 / 2)) :=
          Finset.sum_le_sum fun _ _ => stdGaussian_abs_tail (by positivity)
      _ = ENNReal.ofReal ((2 : ℝ) ^ n * (2 * Real.exp (-(2 * ((n : ℝ) + 1)) ^ 2 / 2))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            ← ENNReal.ofReal_nsmul, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ ENNReal.ofReal (2 * (2 * Real.exp (-2)) ^ n) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hpn : (2 * Real.exp (-2)) ^ n = (2 : ℝ) ^ n * Real.exp ((n : ℝ) * (-2)) := by
            rw [mul_pow, ← Real.exp_nat_mul]
          rw [hpn]
          have hexp : Real.exp (-(2 * ((n : ℝ) + 1)) ^ 2 / 2) ≤ Real.exp ((n : ℝ) * (-2)) :=
            Real.exp_le_exp.mpr (by nlinarith)
          calc (2 : ℝ) ^ n * (2 * Real.exp (-(2 * ((n : ℝ) + 1)) ^ 2 / 2))
              ≤ (2 : ℝ) ^ n * (2 * Real.exp ((n : ℝ) * (-2))) := by gcongr
            _ = 2 * ((2 : ℝ) ^ n * Real.exp ((n : ℝ) * (-2))) := by ring
  have hsum : Summable (fun n : ℕ => 2 * (2 * Real.exp (-2)) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) hq).mul_left 2
  calc ∑' n : ℕ, lcMeasure (lcBad n)
      ≤ ∑' n : ℕ, ENNReal.ofReal (2 * (2 * Real.exp (-2)) ^ n) := ENNReal.tsum_le_tsum hle
    _ = ENNReal.ofReal (∑' n : ℕ, 2 * (2 * Real.exp (-2)) ^ n) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

noncomputable def lcPartial (N : ℕ) (ω : LCIdx → ℝ) : C(unitInterval, ℝ) :=
  ω (Sum.inl ()) • lcIdPath + ∑ n ∈ Finset.range N, lcLevel n ω

lemma summable_lcLevel_of_good {ω : LCIdx → ℝ} (hω : ω ∈ lcGood) :
    Summable (fun n : ℕ => lcLevel n ω) := by
  simp only [lcGood, Set.mem_iUnion, Set.mem_iInter, Set.mem_compl_iff] at hω
  obtain ⟨N, hN⟩ := hω
  refine Summable.of_norm_bounded_eventually_nat summable_lcBound ?_
  exact eventually_atTop.mpr ⟨N, fun n hn => lcLevel_norm_of_not_bad (hN n hn)⟩

noncomputable def lcPath (ω : LCIdx → ℝ) : Paths :=
  ⟨lcGood.indicator (fun ω' => ω' (Sum.inl ()) • lcIdPath + ∑' n : ℕ, lcLevel n ω') ω, by
    by_cases hω : ω ∈ lcGood
    · rw [Set.indicator_of_mem hω, ContinuousMap.add_apply]
      have h0a : (ω (Sum.inl ()) • lcIdPath) 0 = 0 := by simp [lcIdPath]
      rw [h0a, zero_add]
      have hev := (ContinuousMap.evalCLM ℝ (0 : unitInterval)).map_tsum
        (summable_lcLevel_of_good hω)
      change (ContinuousMap.evalCLM ℝ (0 : unitInterval)) (∑' n : ℕ, lcLevel n ω) = 0
      rw [hev]
      convert tsum_zero with n; simp [lcLevel, lcSchauderPath, schauder_zero]
    · simp [Set.indicator_of_notMem hω]⟩

lemma tendsto_lcPartial_eval {ω : LCIdx → ℝ} (hω : ω ∈ lcGood) (t : unitInterval) :
    Tendsto (fun N : ℕ => (lcPartial N ω) t) atTop (𝓝 ((lcPath ω).val t)) := by
  have hsum := (summable_lcLevel_of_good hω).hasSum.tendsto_sum_nat
  have hadd := (tendsto_const_nhds (x := ω (Sum.inl ()) • lcIdPath)).add hsum
  have hev := ((continuous_cmap_eval t).tendsto _).comp hadd
  have heq : (fun N : ℕ => (lcPartial N ω) t) =
      (fun w : C(unitInterval, ℝ) => w t) ∘
        (fun N : ℕ => ω (Sum.inl ()) • lcIdPath + ∑ i ∈ Finset.range N, lcLevel i ω) := rfl
  rw [heq]
  simpa only [lcPath, Set.indicator_of_mem hω] using hev

lemma measurable_lcPartial_eval (N : ℕ) (t : unitInterval) :
    Measurable (fun ω : LCIdx → ℝ => (lcPartial N ω) t) := by
  simp only [lcPartial, lcLevel, lcIdPath, lcSchauderPath, ContinuousMap.add_apply,
    ContinuousMap.smul_apply, ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, ContinuousMap.coe_mk]
  refine ((measurable_pi_apply _).mul measurable_const).add ?_
  exact Finset.measurable_sum _ fun n _ => Finset.measurable_sum _ fun k _ =>
    (measurable_pi_apply _).mul measurable_const

lemma measurable_lcPath : Measurable lcPath := by
  refine measurable_toPaths fun t => ?_
  have hmN : ∀ N : ℕ, Measurable (fun ω : LCIdx → ℝ =>
      lcGood.indicator (fun ω' => (lcPartial N ω') t) ω) :=
    fun N => (measurable_lcPartial_eval N t).indicator measurableSet_lcGood
  refine measurable_of_tendsto_metrizable hmN (tendsto_pi_nhds.mpr fun ω => ?_)
  by_cases hω : ω ∈ lcGood
  · simpa [Set.indicator_of_mem hω] using tendsto_lcPartial_eval hω t
  · simp [lcPath, Set.indicator_of_notMem hω]

lemma integral_cexp_finset_lcMeasure (F : Finset LCIdx) (a : LCIdx → ℝ) :
    ∫ ω : LCIdx → ℝ, Complex.exp ((∑ i ∈ F, a i * ω i : ℝ) * Complex.I) ∂lcMeasure =
      Complex.exp (-(∑ i ∈ F, (a i) ^ 2 : ℝ) / 2) := by
  classical
  have hmap := Measure.infinitePi_map_restrict (fun _ : LCIdx => gaussianReal 0 1) (I := F)
  let g : (F → ℝ) → ℂ := fun x => ∏ i : F, Complex.exp ((a i.1 * x i : ℝ) * Complex.I)
  have hrew : ∫ ω : LCIdx → ℝ,
      Complex.exp ((∑ i ∈ F, a i * ω i : ℝ) * Complex.I) ∂lcMeasure =
      ∫ x : F → ℝ, g x ∂(Measure.pi fun _ : F => gaussianReal 0 1) := by
    rw [← hmap, integral_map (measurable_pi_lambda _ fun i => measurable_pi_apply i.1).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [g, ← Complex.exp_sum]
    congr 1
    rw [← Finset.sum_attach F]
    push_cast
    rw [Finset.sum_mul]
    rfl
  rw [hrew]
  have hprod := MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : F => gaussianReal 0 1)
    (f := fun (i : F) (y : ℝ) => Complex.exp ((a i.1 * y : ℝ) * Complex.I))
  change ∫ x : F → ℝ, ∏ i : F, Complex.exp ((a i.1 * x i : ℝ) * Complex.I)
    ∂(Measure.pi fun _ : F => gaussianReal 0 1) = _
  rw [hprod]
  have h1 : ∀ i : F, ∫ y : ℝ, Complex.exp ((a i.1 * y : ℝ) * Complex.I) ∂(gaussianReal 0 1) =
      Complex.exp (-(a i.1 : ℂ) ^ 2 / 2) := by
    intro i
    have hcf := charFun_gaussianReal (μ := 0) (v := 1) (a i.1)
    rw [charFun_apply_real] at hcf
    simpa [neg_div] using hcf
  simp_rw [h1, ← Complex.exp_sum]
  congr 1
  change (∑ i : F, -(a i.1 : ℂ) ^ 2 / 2) = -(↑(∑ i ∈ F, (a i) ^ 2) : ℂ) / 2
  rw [← Finset.sum_div]
  congr 1
  rw [← Finset.sum_attach F]
  push_cast
  rw [Finset.sum_neg_distrib]
  rfl

lemma exists_isWienerLaw : ∃ μ : Measure Paths, IsWienerLaw μ := by
  classical
  have : IsProbabilityMeasure lcMeasure := by unfold lcMeasure; infer_instance
  let μ : Measure Paths := lcMeasure.map lcPath
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map measurable_lcPath.aemeasurable
  refine ⟨μ, inferInstance, fun I hI => ?_⟩
  let uOf : I → unitInterval := fun t =>
    ⟨(t.val : ℝ), t.val.property, by exact_mod_cast hI t.val t.property⟩
  let ev : Paths → (I → ℝ) := fun w t => w.val (uOf t)
  have hev : Measurable ev := measurable_pi_lambda _ fun t => measurable_paths_eval (uOf t)
  refine ⟨hev.aemeasurable, ?_⟩
  have : IsGaussian (BrownianReal.projectiveFamily I) :=
    BrownianReal.isGaussian_projectiveFamily I
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  let c : I → ℝ := fun t => L (Pi.single t 1)
  have hrhs : charFunDual (BrownianReal.projectiveFamily I) L =
      Complex.exp (-(∑ s : I, ∑ t : I, c s * c t * min (uOf s).val (uOf t).val : ℝ) / 2) := by
    rw [IsGaussian.charFunDual_eq, integral_complex_ofReal,
      isGaussian_dual_integral (BrownianReal.projectiveFamily I) L,
      isGaussian_dual_variance (BrownianReal.projectiveFamily I) L]
    have h0 : ∑ t : I, L (Pi.single t 1) *
        ∫ x : I → ℝ, x t ∂(BrownianReal.projectiveFamily I) = 0 :=
      Finset.sum_eq_zero fun t _ => by
        rw [BrownianReal.integral_eval_projectiveFamily, mul_zero]
    have hv : ∑ s : I, ∑ t : I, L (Pi.single s 1) * L (Pi.single t 1) *
        cov[fun x : I → ℝ => x s, fun x => x t; BrownianReal.projectiveFamily I] =
        ∑ s : I, ∑ t : I, c s * c t * min (uOf s).val (uOf t).val := by
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      rw [BrownianReal.covariance_eval_projectiveFamily]
      simp [c, uOf, NNReal.coe_min]
    rw [h0, hv]
    simp [neg_div]
  rw [hrhs, charFunDual_apply, Measure.map_map hev measurable_lcPath,
    integral_map (hev.comp measurable_lcPath).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
  let gN : ℕ → (LCIdx → ℝ) → ℂ := fun N ω =>
    Complex.exp ((∑ t : I, c t * (lcPartial N ω) (uOf t) : ℝ) * Complex.I)
  have hae_good : ∀ᵐ ω ∂lcMeasure, ω ∈ lcGood :=
    mem_ae_iff.mpr lcMeasure_compl_lcGood
  have hlim_int : Tendsto (fun N : ℕ => ∫ ω, gN N ω ∂lcMeasure) atTop
      (𝓝 (∫ ω, Complex.exp ((L ((ev ∘ lcPath) ω) : ℝ) * Complex.I) ∂lcMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_
      (integrable_const _) ?_ ?_
    · intro N
      have hsum_m : Measurable (fun ω : LCIdx → ℝ => ∑ t : I, c t * (lcPartial N ω) (uOf t)) :=
        Finset.measurable_sum _ fun t _ => measurable_const.mul (measurable_lcPartial_eval N _)
      exact (Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp hsum_m).mul
          measurable_const)).aestronglyMeasurable
    · intro N; exact ae_of_all _ fun ω => (Complex.norm_exp_ofReal_mul_I _).le
    · filter_upwards [hae_good] with ω hω
      change Tendsto (fun N : ℕ => Complex.exp ((∑ t : I, c t * (lcPartial N ω) (uOf t) : ℝ) *
        Complex.I)) atTop (𝓝 (Complex.exp ((L (ev (lcPath ω)) : ℝ) * Complex.I)))
      rw [dual_pi_expand L (ev (lcPath ω))]
      refine (Complex.continuous_exp.tendsto _).comp
        (((Complex.continuous_ofReal.tendsto _).comp ?_).mul tendsto_const_nhds)
      exact tendsto_finsetSum _ fun t _ =>
        (tendsto_lcPartial_eval hω (uOf t)).const_mul (c t)
  have hdisj_img : ∀ N : ℕ, Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) fun n =>
      (Finset.univ : Finset (Fin (2 ^ n))).image fun k => (Sum.inr ⟨n, k⟩ : LCIdx) := by
    intro N n₁ _ n₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx₁ hx₂
    obtain ⟨k₁, rfl⟩ := hx₁; obtain ⟨k₂, hk⟩ := hx₂
    exact hne (Sigma.mk.inj (Sum.inr.inj hk)).1.symm
  have hinj_img : ∀ n : ℕ, Set.InjOn (fun k : Fin (2 ^ n) => (Sum.inr ⟨n, k⟩ : LCIdx))
      ↑(Finset.univ : Finset (Fin (2 ^ n))) := by
    intro n k₁ _ k₂ _ h
    exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2
  have hgN_eq : ∀ N : ℕ, ∫ ω, gN N ω ∂lcMeasure =
      Complex.exp (-(∑ s : I, ∑ t : I, c s * c t *
        ((uOf s).val * (uOf t).val + ∑ n ∈ Finset.range N, ∑ k : Fin (2 ^ n),
          schauder n k (uOf s).val * schauder n k (uOf t).val) : ℝ) / 2) := by
    intro N
    let FN : Finset LCIdx := insert (Sum.inl ())
      ((Finset.range N).biUnion fun n =>
        (Finset.univ : Finset (Fin (2 ^ n))).image fun k => (Sum.inr ⟨n, k⟩ : LCIdx))
    let a : LCIdx → ℝ := fun idx =>
      match idx with
      | Sum.inl () => ∑ t : I, c t * (uOf t).val
      | Sum.inr ⟨n, k⟩ => ∑ t : I, c t * schauder n k (uOf t).val
    have hnot : (Sum.inl () : LCIdx) ∉ (Finset.range N).biUnion fun n =>
        (Finset.univ : Finset (Fin (2 ^ n))).image fun k => (Sum.inr ⟨n, k⟩ : LCIdx) := by
      simp
    have hsum_lin : ∀ ω : LCIdx → ℝ,
        ∑ t : I, c t * (lcPartial N ω) (uOf t) = ∑ i ∈ FN, a i * ω i := by
      intro ω
      rw [Finset.sum_insert hnot, Finset.sum_biUnion (hdisj_img N)]
      have himg : ∀ n ∈ Finset.range N,
          ∑ i ∈ (Finset.univ : Finset (Fin (2 ^ n))).image
            (fun k => (Sum.inr ⟨n, k⟩ : LCIdx)), a i * ω i =
          ∑ k : Fin (2 ^ n), (∑ t : I, c t * schauder n k (uOf t).val) *
            ω (Sum.inr ⟨n, k⟩) := fun n _ => Finset.sum_image (hinj_img n)
      rw [Finset.sum_congr rfl himg]
      simp only [a, lcPartial, lcLevel, lcIdPath, lcSchauderPath, ContinuousMap.add_apply,
        ContinuousMap.smul_apply, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ContinuousMap.coe_mk, mul_add,
        Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun t _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ => by ring
    have hsum_sq : ∑ i ∈ FN, (a i) ^ 2 = ∑ s : I, ∑ t : I, c s * c t *
        ((uOf s).val * (uOf t).val + ∑ n ∈ Finset.range N, ∑ k : Fin (2 ^ n),
          schauder n k (uOf s).val * schauder n k (uOf t).val) := by
      rw [Finset.sum_insert hnot, Finset.sum_biUnion (hdisj_img N)]
      have himg : ∀ n ∈ Finset.range N,
          ∑ i ∈ (Finset.univ : Finset (Fin (2 ^ n))).image
            (fun k => (Sum.inr ⟨n, k⟩ : LCIdx)), (a i) ^ 2 =
          ∑ k : Fin (2 ^ n), (∑ t : I, c t * schauder n k (uOf t).val) ^ 2 :=
        fun n _ => Finset.sum_image (hinj_img n)
      rw [Finset.sum_congr rfl himg]
      have hsq_exp : ∀ f : I → ℝ, (∑ t : I, c t * f t) ^ 2 =
          ∑ s : I, ∑ t : I, c s * c t * (f s * f t) := fun f => by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
      simp only [a, hsq_exp, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      trans ∑ n ∈ Finset.range N, ∑ s : I, ∑ t : I, ∑ k : Fin (2 ^ n),
          c s * c t * (schauder n k (uOf s).val * schauder n k (uOf t).val)
      · refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
    simp_rw [gN, hsum_lin]
    rw [integral_cexp_finset_lcMeasure, hsum_sq]
  have hlim_rhs : Tendsto (fun N : ℕ => ∫ ω, gN N ω ∂lcMeasure) atTop
      (𝓝 (Complex.exp (-(∑ s : I, ∑ t : I, c s * c t *
        min (uOf s).val (uOf t).val : ℝ) / 2))) := by
    simp_rw [hgN_eq]
    refine (Complex.continuous_exp.tendsto _).comp
      (((Complex.continuous_ofReal.tendsto _).comp ?_).neg.div_const 2)
    exact tendsto_finsetSum _ fun s _ => tendsto_finsetSum _ fun t _ =>
      (tendsto_schauder_parseval (uOf s).2 (uOf t).2).const_mul (c s * c t)
  exact tendsto_nhds_unique hlim_int hlim_rhs

lemma measureReal_map_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} {f : α → β} (hf : Measurable f) {S : Set β} (hS : MeasurableSet S) :
    (ν.map f).real S = ν.real (f ⁻¹' S) := by
  simp only [Measure.real, Measure.map_apply hf hS]

lemma integrable_fintype_prod {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {ν : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (ν i)]
    {f : ∀ i, α i → ℝ} (hf : ∀ i, Integrable (f i) (ν i)) :
    Integrable (fun x : ∀ i, α i => ∏ i, f i (x i)) (Measure.pi ν) := by
  refine ⟨(Finset.aestronglyMeasurable_fun_prod _ fun i _ =>
    (hf i).aestronglyMeasurable.comp_quasiMeasurePreserving
      (measurePreserving_eval ν i).quasiMeasurePreserving), ?_⟩
  change (∫⁻ x : ∀ i, α i, ‖∏ i, f i (x i)‖ₑ ∂Measure.pi ν) < ⊤
  have h1 : ∀ x : ∀ i, α i, ‖∏ i, f i (x i)‖ₑ = ENNReal.ofReal (∏ i, ‖f i (x i)‖) := fun x => by
    rw [← ofReal_norm]; simp [Real.norm_eq_abs]
  simp_rw [h1]
  let gM : ℕ → ∀ i, α i → ℝ := fun M i y => min (M : ℝ) ‖f i y‖
  have hgM_int : ∀ M, Integrable (fun x : ∀ i, α i => ∏ i, gM M i (x i)) (Measure.pi ν) :=
    fun M => Integrable.of_bound
      (Finset.aestronglyMeasurable_fun_prod _ fun i _ =>
        ((continuous_const.min continuous_norm).comp_aestronglyMeasurable
          (hf i).aestronglyMeasurable).comp_quasiMeasurePreserving
          (measurePreserving_eval ν i).quasiMeasurePreserving)
      ((M : ℝ) ^ Fintype.card ι) (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ =>
          le_min (by positivity) (norm_nonneg _))]
        exact (Finset.prod_le_prod (fun i _ => le_min (by positivity) (norm_nonneg _))
          (fun i _ => min_le_left _ _)).trans_eq (by simp))
  have hmono : ∀ᵐ x ∂Measure.pi ν,
      Monotone (fun M : ℕ => ENNReal.ofReal (∏ i, gM M i (x i))) :=
    ae_of_all _ fun x M₁ M₂ hle => ENNReal.ofReal_le_ofReal (Finset.prod_le_prod
      (fun i _ => le_min (by positivity) (norm_nonneg _))
      (fun i _ => min_le_min_right _ (by exact_mod_cast hle)))
  have hsup : ∀ x : ∀ i, α i,
      ENNReal.ofReal (∏ i, ‖f i (x i)‖) = ⨆ M : ℕ, ENNReal.ofReal (∏ i, gM M i (x i)) := fun x => by
    obtain ⟨M₀, hM₀⟩ := exists_nat_ge (∑ i, ‖f i (x i)‖)
    refine le_antisymm ?_ (iSup_le fun M => ENNReal.ofReal_le_ofReal (Finset.prod_le_prod
      (fun i _ => le_min (by positivity) (norm_nonneg _)) (fun i _ => min_le_right _ _)))
    have heqM : (∏ i, gM M₀ i (x i)) = ∏ i, ‖f i (x i)‖ := Finset.prod_congr rfl fun i _ =>
      min_eq_right ((Finset.single_le_sum (fun j _ => norm_nonneg (f j (x j)))
        (Finset.mem_univ i)).trans hM₀)
    rw [← heqM]; exact le_iSup (fun M : ℕ => ENNReal.ofReal (∏ i, gM M i (x i))) M₀
  simp_rw [hsup]
  rw [lintegral_iSup' (fun M => (hgM_int M).aestronglyMeasurable.aemeasurable.ennreal_ofReal) hmono]
  refine lt_of_le_of_lt (iSup_le fun M => ?_)
    (ENNReal.ofReal_lt_top (r := ∏ i, ∫ y, ‖f i y‖ ∂(ν i)))
  rw [← ofReal_integral_eq_lintegral_ofReal (hgM_int M)
    (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => le_min (by positivity) (norm_nonneg _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpr := MeasureTheory.integral_fintype_prod_eq_prod (μ := ν) (f := fun i y => gM M i y)
  change (∫ x : ∀ i, α i, ∏ i, gM M i (x i) ∂Measure.pi ν) ≤ _
  rw [hpr]
  exact Finset.prod_le_prod (fun i _ => integral_nonneg fun y =>
    le_min (by positivity) (norm_nonneg _))
    (fun i _ => integral_mono ((hf i).norm.mono'
      ((continuous_const.min continuous_norm).comp_aestronglyMeasurable (hf i).aestronglyMeasurable)
      (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (le_min (by positivity) (norm_nonneg _))]; exact min_le_right _ _))
      (hf i).norm fun y => min_le_right _ _)

lemma integrable_mul_of_le_one {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {g f : Ω → ℝ} (hg : Integrable g ν) (hfm : Measurable f)
    (hnn : ∀ ω, 0 ≤ f ω) (hle : ∀ ω, f ω ≤ 1) :
    Integrable (fun ω => g ω * f ω) ν :=
  hg.norm.mono' (hg.aestronglyMeasurable.mul hfm.aestronglyMeasurable) (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn ω), ← Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg (g ω)) (hle ω))

/-! ### Section 1.3: Gaussian and invariance properties of Wiener and bridge laws -/

def toNN (t : unitInterval) : ℝ≥0 := ⟨t.val, t.2.1⟩

lemma toNN_le_one (t : unitInterval) : toNN t ≤ 1 := by exact_mod_cast t.2.2

lemma wiener_isGaussianProcess {μ : Measure Paths} (hμ : IsWienerLaw μ) :
    IsGaussianProcess (fun (t : unitInterval) (w : Paths) => w.val t) μ := by
  classical
  have := hμ.1
  refine ⟨fun I => ?_⟩
  let J : Finset ℝ≥0 := I.image toNN
  have hJ : ∀ r ∈ J, r ≤ 1 := by
    intro r hr
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hr
    exact toNN_le_one t
  have hlaw := hμ.2 J hJ
  have : IsGaussian (BrownianReal.projectiveFamily J) :=
    BrownianReal.isGaussian_projectiveFamily J
  let L : (J → ℝ) →L[ℝ] (I → ℝ) :=
    ContinuousLinearMap.pi fun t =>
      ContinuousLinearMap.proj (⟨toNN t.1, Finset.mem_image_of_mem toNN t.2⟩ : J)
  have hmap : μ.map (fun (w : Paths) (t : I) => w.val t.1) =
      (BrownianReal.projectiveFamily J).map L := by
    rw [← hlaw.map_eq, Measure.map_map L.continuous.measurable
      (measurable_pi_lambda _ fun _ => measurable_paths_eval _)]
    rfl
  refine ⟨?_⟩
  change IsGaussian (μ.map (fun (w : Paths) (t : I) => w.val t.1))
  rw [hmap]
  exact ProbabilityTheory.isGaussian_map L

lemma wiener_integral_eval {μ : Measure Paths} (hμ : IsWienerLaw μ) (t : unitInterval) :
    ∫ w : Paths, w.val t ∂μ = 0 := by
  let I : Finset ℝ≥0 := {toNN t}
  have hI : ∀ r ∈ I, r ≤ 1 := fun r hr => by
    rw [Finset.mem_singleton.mp hr]; exact toNN_le_one t
  have hlaw := hμ.2 I hI
  let idx : I := ⟨toNN t, Finset.mem_singleton_self _⟩
  have h := BrownianReal.integral_eval_projectiveFamily I idx
  rw [← hlaw.map_eq, integral_map hlaw.aemeasurable
    ((continuous_apply idx).aestronglyMeasurable)] at h
  exact h

lemma wiener_cov_eval {μ : Measure Paths} (hμ : IsWienerLaw μ) (s t : unitInterval) :
    cov[fun w : Paths => w.val s, fun w : Paths => w.val t; μ] = min s.val t.val := by
  classical
  let I : Finset ℝ≥0 := {toNN s, toNN t}
  have hI : ∀ r ∈ I, r ≤ 1 := fun r hr => by
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact toNN_le_one s
    · rw [Finset.mem_singleton.mp hr']; exact toNN_le_one t
  have hlaw := hμ.2 I hI
  let is : I := ⟨toNN s, Finset.mem_insert_self _ _⟩
  let it : I := ⟨toNN t, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have h := BrownianReal.covariance_eval_projectiveFamily I is it
  rw [← hlaw.map_eq, covariance_map (continuous_apply is).aestronglyMeasurable
    (continuous_apply it).aestronglyMeasurable hlaw.aemeasurable] at h
  have hmin : (((min is.val it.val : ℝ≥0) : ℝ)) = min s.val t.val :=
    NNReal.coe_min (toNN s) (toNN t)
  rw [← hmin, ← h]; rfl

lemma wiener_memLp_eval {μ : Measure Paths} (hμ : IsWienerLaw μ) (t : unitInterval) :
    MemLp (fun w : Paths => w.val t) 2 μ :=
  ((wiener_isGaussianProcess hμ).hasGaussianLaw_eval t).memLp_two

lemma wiener_integrable_eval {μ : Measure Paths} (hμ : IsWienerLaw μ) (t : unitInterval) :
    Integrable (fun w : Paths => w.val t) μ := by
  have := hμ.1
  exact (wiener_memLp_eval hμ t).integrable one_le_two

lemma wiener_inc_hasLaw {μ : Measure Paths} (hμ : IsWienerLaw μ)
    {s t : unitInterval} (hst : s < t) :
    HasLaw (fun w : Paths => (Real.sqrt (t.val - s.val))⁻¹ * (w.val t - w.val s))
      (gaussianReal 0 1) μ := by
  classical
  have := hμ.1
  have hd : 0 < t.val - s.val := sub_pos.mpr hst
  let f : Paths → ℝ := fun w => (Real.sqrt (t.val - s.val))⁻¹ * (w.val t - w.val s)
  have hfm : Measurable f :=
    measurable_const.mul ((measurable_paths_eval t).sub (measurable_paths_eval s))
  have hGP : IsGaussianProcess (fun (_ : Unit) => f) μ :=
    (wiener_isGaussianProcess hμ).of_isGaussianProcess fun _ => by
      let J : Finset unitInterval := {s, t}
      let is : J := ⟨s, Finset.mem_insert_self _ _⟩
      let it : J := ⟨t, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      exact ⟨J, (Real.sqrt (t.val - s.val))⁻¹ •
        (ContinuousLinearMap.proj it - ContinuousLinearMap.proj is),
        fun w => by
          rw [smul_apply, sub_apply,
            ContinuousLinearMap.proj_apply, ContinuousLinearMap.proj_apply]
          rfl⟩
  have hG : HasGaussianLaw f μ := hGP.hasGaussianLaw_eval ()
  refine ⟨hfm.aemeasurable, ?_⟩
  rw [hG.map_eq_gaussianReal]
  have hmean : ∫ w, f w ∂μ = 0 := by
    simp only [f]
    rw [integral_const_mul, integral_sub (wiener_integrable_eval hμ t)
      (wiener_integrable_eval hμ s),
      wiener_integral_eval hμ t, wiener_integral_eval hμ s, sub_zero, mul_zero]
  have hvar : Var[f; μ] = 1 := by
    rw [← covariance_self hfm.aemeasurable]
    simp only [f]
    have hms := wiener_memLp_eval hμ s
    have hmt := wiener_memLp_eval hμ t
    have hsub_fn : (fun w : Paths => w.val t - w.val s) = (fun w : Paths =>
      w.val t) - (fun w : Paths => w.val s) := rfl
    rw [covariance_const_mul_left, covariance_const_mul_right, hsub_fn,
      covariance_sub_left hmt hms (hmt.sub hms),
      covariance_sub_right hmt hmt hms, covariance_sub_right hms hmt hms,
      wiener_cov_eval hμ t t, wiener_cov_eval hμ t s,
      wiener_cov_eval hμ s t, wiener_cov_eval hμ s s,
      min_self, min_self, min_eq_right (show s.val ≤ t.val from hst.le),
        min_eq_left (show s.val ≤ t.val from hst.le)]
    have hsq : Real.sqrt (t.val - s.val) * Real.sqrt (t.val - s.val) = t.val - s.val :=
      Real.mul_self_sqrt hd.le
    have hne : Real.sqrt (t.val - s.val) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
    field_simp
    nlinarith [hsq]
  rw [hmean]
  congr 1
  ext
  simpa using hvar

lemma map_paths_eq_of_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure Paths} [IsProbabilityMeasure μ]
    (hGμ : IsGaussianProcess (fun (t : unitInterval) (w : Paths) => w.val t) μ)
    (hmμ : ∀ t : unitInterval, ∫ w, w.val t ∂μ = 0)
    {F : Ω → Paths} (hFm : Measurable F)
    (hGF : IsGaussianProcess (fun (t : unitInterval) (ω : Ω) => (F ω).val t) P)
    (hmF : ∀ t : unitInterval, ∫ ω, (F ω).val t ∂P = 0)
    (hcF : ∀ s t : unitInterval,
      cov[fun ω => (F ω).val s, fun ω => (F ω).val t; P] =
        cov[fun w => w.val s, fun w => w.val t; μ]) :
    P.map F = μ := by
  have : IsProbabilityMeasure (P.map F) := Measure.isProbabilityMeasure_map hFm.aemeasurable
  refine paths_measure_eq_of_finset (P.map F) μ fun I => ?_
  have hev : Measurable (fun (w : Paths) (t : I) => w.val t.1) :=
    measurable_pi_lambda _ fun t => measurable_paths_eval t.1
  rw [Measure.map_map hev hFm]
  have : IsGaussian (P.map (fun ω (t : I) => (F ω).val t.1)) :=
    (hGF.hasGaussianLaw I).isGaussian_map
  have : IsGaussian (μ.map (fun w (t : I) => w.val t.1)) :=
    (hGμ.hasGaussianLaw I).isGaussian_map
  exact @finset_gaussian_eq_of_mean_cov I _ _ _
    (hGF.hasGaussianLaw I).isGaussian_map (hGμ.hasGaussianLaw I).isGaussian_map
    (fun i => by
      rw [integral_map (hev.comp hFm).aemeasurable (continuous_apply i).aestronglyMeasurable,
        integral_map hev.aemeasurable (continuous_apply i).aestronglyMeasurable]
      exact (hmF i.1).trans (hmμ i.1).symm)
    (fun i j => by
      rw [covariance_map (continuous_apply i).aestronglyMeasurable
          (continuous_apply j).aestronglyMeasurable (hev.comp hFm).aemeasurable,
        covariance_map (continuous_apply i).aestronglyMeasurable
          (continuous_apply j).aestronglyMeasurable hev.aemeasurable]
      exact hcF i.1 j.1)

def negPath (w : Paths) : Paths := ⟨-w.val, by simp [w.2]⟩

lemma negPath_invol (w : Paths) : negPath (negPath w) = w := by ext t; simp [negPath]

lemma measurable_negPath : Measurable negPath :=
  measurable_toPaths fun t => (measurable_paths_eval t).neg

def unitRev (t : unitInterval) : unitInterval :=
  ⟨1 - t.val, by linarith [t.2.2], by linarith [t.2.1]⟩

def revPath (w : Paths) : Paths :=
  ⟨⟨fun t => w.val (unitRev t) - w.val 1,
    (w.val.continuous.comp ((continuous_const.sub continuous_subtype_val).subtype_mk _)).sub
      continuous_const⟩,
    by
      have h1 : unitRev 0 = 1 := by ext; simp [unitRev]
      change w.val (unitRev 0) - w.val 1 = 0
      rw [h1, sub_self]⟩

def negRevPath (w : Paths) : Paths := negPath (revPath w)

lemma measurable_negRevPath : Measurable negRevPath :=
  measurable_toPaths fun t =>
    ((measurable_paths_eval (unitRev t)).sub (measurable_paths_eval 1)).neg

def bridgeMap (w : Paths) : Paths :=
  ⟨⟨fun t => w.val t - t.val * w.val 1,
    w.val.continuous.sub (continuous_subtype_val.mul continuous_const)⟩,
    by simp [w.2]⟩

lemma bridgeMap_neg (w : Paths) : bridgeMap (negPath w) = negPath (bridgeMap w) := by
  ext t; change -(w.val t) - t.val * -(w.val 1) = -(w.val t - t.val * w.val 1); ring

lemma bridgeMap_eval_one (w : Paths) : (bridgeMap w).val 1 = 0 := by
  change w.val 1 - 1 * w.val 1 = 0; ring

lemma measurable_bridgeMap : Measurable bridgeMap :=
  measurable_toPaths fun t =>
    (measurable_paths_eval t).sub (measurable_const.mul (measurable_paths_eval 1))

noncomputable def bridgeLaw (μ : Measure Paths) : Measure Paths := μ.map bridgeMap

lemma bridgeLaw_isProb {μ : Measure Paths} (hμ : IsWienerLaw μ) :
    IsProbabilityMeasure (bridgeLaw μ) := by
  have := hμ.1
  exact Measure.isProbabilityMeasure_map
    (measurable_bridgeMap).aemeasurable

lemma bridgeLaw_eval_one_ae {μ : Measure Paths} (_hμ : IsWienerLaw μ) :
    ∀ᵐ b ∂(bridgeLaw μ), b.val 1 = 0 := by
  have hbm := measurable_bridgeMap
  have hs : MeasurableSet {b : Paths | b.val 1 = 0} :=
    (measurable_paths_eval 1) (measurableSet_singleton 0)
  rw [ae_iff]
  change (bridgeLaw μ) {b : Paths | b.val 1 = 0}ᶜ = 0
  unfold bridgeLaw
  rw [Measure.map_apply hbm hs.compl]
  convert measure_empty (μ := μ)
  ext w; simp [bridgeMap_eval_one]

lemma bridgeMap_isGaussianProcess {μ : Measure Paths} (hμ : IsWienerLaw μ) :
    IsGaussianProcess (fun (t : unitInterval) (w : Paths) => (bridgeMap w).val t) μ := by
  classical
  refine (wiener_isGaussianProcess hμ).of_isGaussianProcess fun t => ?_
  let J : Finset unitInterval := {t, 1}
  let it : J := ⟨t, Finset.mem_insert_self _ _⟩
  let i1 : J := ⟨1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  exact ⟨J, ContinuousLinearMap.proj it - t.val • ContinuousLinearMap.proj i1, fun _ => rfl⟩

lemma bridgeLaw_isGaussianProcess {μ : Measure Paths} (hμ : IsWienerLaw μ) :
    IsGaussianProcess (fun (t : unitInterval) (b : Paths) => b.val t) (bridgeLaw μ) := by
  refine ⟨fun I => ⟨?_⟩⟩
  have hbm := measurable_bridgeMap
  have hev : Measurable (fun (b : Paths) (t : I) => b.val t.1) :=
    measurable_pi_lambda _ fun t => measurable_paths_eval t.1
  change IsGaussian ((bridgeLaw μ).map (fun (b : Paths) (t : I) => b.val t.1))
  unfold bridgeLaw
  rw [Measure.map_map hev hbm]
  exact ((bridgeMap_isGaussianProcess hμ).hasGaussianLaw I).isGaussian_map

lemma bridgeLaw_integral_eval {μ : Measure Paths} (hμ : IsWienerLaw μ) (t : unitInterval) :
    ∫ b : Paths, b.val t ∂(bridgeLaw μ) = 0 := by
  have := hμ.1
  have hbm := measurable_bridgeMap
  unfold bridgeLaw
  rw [integral_map hbm.aemeasurable (measurable_paths_eval t).aestronglyMeasurable]
  change ∫ w : Paths, w.val t - t.val * w.val 1 ∂μ = 0
  rw [integral_sub (wiener_integrable_eval hμ t)
      ((wiener_integrable_eval hμ 1).const_mul _),
    integral_const_mul, wiener_integral_eval hμ t, wiener_integral_eval hμ 1]
  ring

lemma bridgeMap_cov_eval {μ : Measure Paths} (hμ : IsWienerLaw μ) (s t : unitInterval) :
    cov[fun w : Paths => (bridgeMap w).val s, fun w : Paths => (bridgeMap w).val t; μ] =
      min s.val t.val - s.val * t.val := by
  have := hμ.1
  change cov[(fun w : Paths => w.val s) - (fun w : Paths => s.val * w.val 1),
    (fun w : Paths => w.val t) - (fun w : Paths => t.val * w.val 1); μ] = _
  have hms := wiener_memLp_eval hμ s
  have hmt := wiener_memLp_eval hμ t
  have hm1 := wiener_memLp_eval hμ 1
  rw [covariance_sub_left hms (hm1.const_mul _) (hmt.sub (hm1.const_mul _)),
    covariance_sub_right hms hmt (hm1.const_mul _),
    covariance_sub_right (hm1.const_mul _) hmt (hm1.const_mul _),
    covariance_const_mul_right, covariance_const_mul_left, covariance_const_mul_left,
      covariance_const_mul_right,
    wiener_cov_eval hμ s t, wiener_cov_eval hμ s 1, wiener_cov_eval hμ 1 t,
    wiener_cov_eval hμ 1 1,
    min_eq_left (show s.val ≤ (1 : unitInterval).val from s.2.2),
      min_eq_right (show t.val ≤ (1 : unitInterval).val from t.2.2), min_self]
  change min s.val t.val - t.val * s.val - (s.val * t.val - s.val * (t.val * 1)) =
    min s.val t.val - s.val * t.val; ring

lemma bridgeLaw_cov_eval {μ : Measure Paths} (hμ : IsWienerLaw μ) (s t : unitInterval) :
    cov[fun b : Paths => b.val s, fun b : Paths => b.val t; bridgeLaw μ] =
      min s.val t.val - s.val * t.val := by
  have hbm := measurable_bridgeMap
  unfold bridgeLaw
  rw [covariance_map (measurable_paths_eval s).aestronglyMeasurable
    (measurable_paths_eval t).aestronglyMeasurable hbm.aemeasurable]
  exact bridgeMap_cov_eval hμ s t

lemma wiener_map_neg {μ : Measure Paths} (hμ : IsWienerLaw μ) :
    μ.map negPath = μ := by
  classical
  have := hμ.1
  refine map_paths_eq_of_gaussian
    (wiener_isGaussianProcess hμ) (wiener_integral_eval hμ)
    (measurable_negPath)
    ((wiener_isGaussianProcess hμ).of_isGaussianProcess fun t =>
      ⟨{t}, -ContinuousLinearMap.proj ⟨t, Finset.mem_singleton_self t⟩, fun _ => rfl⟩)
    (fun t => by
      change ∫ w : Paths, -(w.val t) ∂μ = 0
      rw [integral_neg, wiener_integral_eval hμ t, neg_zero])
    (fun s t => by
      change cov[-(fun w : Paths => w.val s), -(fun w : Paths => w.val t); μ] = _
      rw [covariance_neg_left, covariance_neg_right, neg_neg])

lemma bridgeLaw_map_neg {μ : Measure Paths} (hμ : IsWienerLaw μ) :
    (bridgeLaw μ).map negPath = bridgeLaw μ := by
  have hnm := measurable_negPath
  have hbm := measurable_bridgeMap
  unfold bridgeLaw
  rw [Measure.map_map hnm hbm, show negPath ∘ bridgeMap = bridgeMap ∘ negPath from
    funext fun w => (bridgeMap_neg w).symm, ← Measure.map_map hbm hnm,
    wiener_map_neg hμ]

lemma wiener_map_negRev {μ : Measure Paths} (hμ : IsWienerLaw μ) :
    μ.map negRevPath = μ := by
  classical
  have := hμ.1
  have hm := measurable_negRevPath
  have hGP : IsGaussianProcess (fun (t : unitInterval) (w : Paths) => (negRevPath w).val t) μ :=
    (wiener_isGaussianProcess hμ).of_isGaussianProcess fun t => by
      let J : Finset unitInterval := {unitRev t, 1}
      let ir : J := ⟨unitRev t, Finset.mem_insert_self _ _⟩
      let i1 : J := ⟨1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      exact ⟨J, ContinuousLinearMap.proj i1 - ContinuousLinearMap.proj ir,
        fun w => by
          rw [sub_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.proj_apply]
          change -(w.val (unitRev t) - w.val 1) = w.val 1 - w.val (unitRev t)
          ring⟩
  refine map_paths_eq_of_gaussian
    (wiener_isGaussianProcess hμ) (wiener_integral_eval hμ)
    hm hGP
    (fun t => by
      change ∫ w : Paths, -(w.val (unitRev t) - w.val 1) ∂μ = 0
      rw [integral_neg, integral_sub (wiener_integrable_eval hμ _)
          (wiener_integrable_eval hμ 1),
        wiener_integral_eval hμ, wiener_integral_eval hμ]; ring)
    (fun s t => by
      change cov[-((fun w : Paths => w.val (unitRev s)) - (fun w : Paths => w.val 1)),
        -((fun w : Paths => w.val (unitRev t)) - (fun w : Paths => w.val 1)); μ] = _
      have hms := wiener_memLp_eval hμ (unitRev s)
      have hmt := wiener_memLp_eval hμ (unitRev t)
      have hm1 := wiener_memLp_eval hμ 1
      rw [covariance_neg_left, covariance_neg_right, neg_neg,
        covariance_sub_left hms hm1 (hmt.sub hm1),
        covariance_sub_right hms hmt hm1, covariance_sub_right hm1 hmt hm1,
        wiener_cov_eval hμ, wiener_cov_eval hμ, wiener_cov_eval hμ, wiener_cov_eval hμ,
        wiener_cov_eval hμ,
        min_eq_left (show (unitRev s).val ≤ (1 : unitInterval).val from (unitRev s).2.2),
          min_eq_right (show (unitRev t).val ≤ (1 : unitInterval).val from (unitRev t).2.2),
          min_self]
      change min (1 - s.val) (1 - t.val) - (1 - s.val) - ((1 - t.val) - 1) = min s.val t.val
      rcases le_total s.val t.val with h | h
      · rw [min_eq_left h, min_eq_right (by linarith : 1 - t.val ≤ 1 - s.val)]; ring
      · rw [min_eq_right h, min_eq_left (by linarith : 1 - s.val ≤ 1 - t.val)]; ring)

/-! ### Section 1.4: Partition factorization into independent increments and bridges -/

structure PartGrid (m : ℕ) where
  pts : Fin (m + 1) → unitInterval
  h0 : pts 0 = 0
  hlast : pts (Fin.last m) = 1
  hmono : StrictMono pts

def PartGrid.len {m : ℕ} (g : PartGrid m) (i : Fin m) : ℝ :=
  (g.pts i.succ).val - (g.pts i.castSucc).val

lemma PartGrid.len_pos {m : ℕ} (g : PartGrid m) (i : Fin m) : 0 < g.len i :=
  sub_pos.mpr (g.hmono Fin.castSucc_lt_succ)

def PartGrid.interp {m : ℕ} (g : PartGrid m) (i : Fin m) (u : unitInterval) : unitInterval :=
  ⟨(1 - u.val) * (g.pts i.castSucc).val + u.val * (g.pts i.succ).val,
    add_nonneg (mul_nonneg (sub_nonneg.mpr u.2.2) (g.pts _).2.1)
      (mul_nonneg u.2.1 (g.pts _).2.1),
    calc (1 - u.val) * (g.pts i.castSucc).val + u.val * (g.pts i.succ).val
        ≤ (1 - u.val) * 1 + u.val * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (g.pts _).2.2 (sub_nonneg.mpr u.2.2))
            (mul_le_mul_of_nonneg_left (g.pts _).2.2 u.2.1)
      _ = 1 := by ring⟩

lemma PartGrid.interp_val {m : ℕ} (g : PartGrid m) (i : Fin m) (u : unitInterval) :
    (g.interp i u).val = (g.pts i.castSucc).val + u.val * g.len i := by
  simp only [PartGrid.interp, PartGrid.len]; ring

lemma PartGrid.interp_continuous {m : ℕ} (g : PartGrid m) (i : Fin m) :
    Continuous (g.interp i) :=
  (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
    (continuous_subtype_val.mul continuous_const)).subtype_mk _

noncomputable def unifGrid (m : ℕ) (hm : 0 < m) : PartGrid m where
  pts k := ⟨(k.val : ℝ) / (m : ℝ), by positivity,
    (div_le_one (by exact_mod_cast hm)).mpr (by exact_mod_cast Nat.le_of_lt_succ k.isLt)⟩
  h0 := by ext; simp
  hlast := by ext; simp [Fin.last, div_self (show (m : ℝ) ≠ 0 by exact_mod_cast hm.ne')]
  hmono j k hjk := by
    change (j.val : ℝ) / (m : ℝ) < (k.val : ℝ) / (m : ℝ)
    exact div_lt_div_of_pos_right (by exact_mod_cast (show j.val < k.val from hjk)) (by
      exact_mod_cast hm)

lemma unifGrid_len {m : ℕ} (hm : 0 < m) (i : Fin m) :
    (unifGrid m hm).len i = 1 / (m : ℝ) := by
  simp only [PartGrid.len, unifGrid, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

def twoGrid (τ : unitInterval) (h0 : 0 < τ.val) (h1 : τ.val < 1) : PartGrid 2 where
  pts k := match k with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => τ
    | ⟨2, _⟩ => 1
  h0 := rfl
  hlast := rfl
  hmono j k hjk := by
    fin_cases j <;> fin_cases k <;> simp_all

noncomputable def gridInc {m : ℕ} (g : PartGrid m) (w : Paths) (i : Fin m) : ℝ :=
  (Real.sqrt (g.len i))⁻¹ * (w.val (g.pts i.succ) - w.val (g.pts i.castSucc))

noncomputable def gridBridge {m : ℕ} (g : PartGrid m) (w : Paths) (i : Fin m) : Paths :=
  ⟨⟨fun u => (Real.sqrt (g.len i))⁻¹ *
      (w.val (g.interp i u) -
        ((1 - u.val) * w.val (g.pts i.castSucc) + u.val * w.val (g.pts i.succ))),
    continuous_const.mul ((w.val.continuous.comp (g.interp_continuous i)).sub
      (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)))⟩,
    by
      have h0 : g.interp i 0 = g.pts i.castSucc := by ext; simp [PartGrid.interp]
      change (Real.sqrt (g.len i))⁻¹ *
        (w.val (g.interp i 0) - ((1 - 0) * w.val (g.pts i.castSucc) + 0 * _)) = 0
      simp [h0]⟩

noncomputable def gridBlock {m : ℕ} (g : PartGrid m) (w : Paths) (i : Fin m) : Paths :=
  ⟨⟨fun u => (Real.sqrt (g.len i))⁻¹ * (w.val (g.interp i u) - w.val (g.pts i.castSucc)),
    continuous_const.mul ((w.val.continuous.comp (g.interp_continuous i)).sub continuous_const)⟩,
    by
      have h0 : g.interp i 0 = g.pts i.castSucc := by ext; simp [PartGrid.interp]
      change (Real.sqrt (g.len i))⁻¹ * (w.val (g.interp i 0) - w.val (g.pts i.castSucc)) = 0
      simp [h0]⟩

def blockFromIncBridge (p : ℝ × Paths) : Paths :=
  ⟨⟨fun u => u.val * p.1 + p.2.val u,
    (continuous_subtype_val.mul continuous_const).add p.2.val.continuous⟩,
    by simp [p.2.2]⟩

lemma measurable_blockFromIncBridge : Measurable blockFromIncBridge :=
  measurable_toPaths fun u =>
    (measurable_const.mul measurable_fst).add
      ((measurable_paths_eval u).comp measurable_snd)

lemma gridBlock_eq_fromIncBridge {m : ℕ} (g : PartGrid m) (w : Paths) (i : Fin m) :
    gridBlock g w i = blockFromIncBridge (gridInc g w i, gridBridge g w i) := by
  ext u
  simp only [gridBlock, blockFromIncBridge, gridInc, gridBridge, ContinuousMap.coe_mk]
  ring

def bridgeZero (b : Paths) : Paths :=
  ⟨⟨fun u => b.val u - u.val * b.val 1,
    b.val.continuous.sub (continuous_subtype_val.mul continuous_const)⟩,
    by simp [b.2]⟩

lemma bridgeZero_eq_self {b : Paths} (hb : b.val 1 = 0) : bridgeZero b = b := by
  ext u; change b.val u - u.val * b.val 1 = b.val u; rw [hb]; ring

lemma bridgeZero_eval_one (b : Paths) : (bridgeZero b).val 1 = 0 := by
  change b.val 1 - 1 * b.val 1 = 0; ring

lemma bridgeZero_neg (b : Paths) : bridgeZero (negPath b) = negPath (bridgeZero b) := by
  ext u; change -(b.val u) - u.val * -(b.val 1) = -(b.val u - u.val * b.val 1); ring

def unitClamp (x : ℝ) : unitInterval :=
  ⟨max 0 (min 1 x), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma continuous_unitClamp : Continuous unitClamp :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

lemma unitClamp_of_le_zero {x : ℝ} (hx : x ≤ 0) : unitClamp x = 0 := by
  ext; change max 0 (min 1 x) = 0
  rw [min_eq_right (hx.trans (by norm_num)), max_eq_left hx]

lemma unitClamp_of_mem {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : (unitClamp x).val = x := by
  change max 0 (min 1 x) = x; rw [min_eq_right hx1, max_eq_right hx0]

lemma unitClamp_of_one_le {x : ℝ} (hx : 1 ≤ x) : unitClamp x = 1 := by
  ext; change max 0 (min 1 x) = 1
  rw [min_eq_left hx, max_eq_right (by norm_num)]

noncomputable def gridRecon {m : ℕ} (g : PartGrid m)
    (p : (Fin m → ℝ) × (Fin m → Paths)) : Paths :=
  ⟨⟨fun t => ∑ i : Fin m, Real.sqrt (g.len i) *
      ((unitClamp ((t.val - (g.pts i.castSucc).val) / g.len i)).val * p.1 i +
        (bridgeZero (p.2 i)).val (unitClamp ((t.val - (g.pts i.castSucc).val) / g.len i))),
    continuous_finsetSum _ fun i _ => continuous_const.mul
      (((continuous_subtype_val.comp (continuous_unitClamp.comp
          ((continuous_subtype_val.sub continuous_const).div_const _))).mul continuous_const).add
        ((bridgeZero (p.2 i)).val.continuous.comp (continuous_unitClamp.comp
          ((continuous_subtype_val.sub continuous_const).div_const _))))⟩,
    by
      change (∑ i : Fin m, Real.sqrt (g.len i) *
        ((unitClamp (((0 : ℝ) - (g.pts i.castSucc).val) / g.len i)).val * p.1 i +
          (bridgeZero (p.2 i)).val
            (unitClamp (((0 : ℝ) - (g.pts i.castSucc).val) / g.len i)))) = 0
      refine Finset.sum_eq_zero fun i _ => ?_
      have hcl : unitClamp (((0 : ℝ) - (g.pts i.castSucc).val) / g.len i) = 0 :=
        unitClamp_of_le_zero (div_nonpos_of_nonpos_of_nonneg
          (by linarith [(g.pts i.castSucc).2.1]) (g.len_pos i).le)
      change Real.sqrt (g.len i) *
        ((unitClamp (((0 : ℝ) - (g.pts i.castSucc).val) / g.len i)).val * p.1 i +
          (bridgeZero (p.2 i)).val (unitClamp (((0 : ℝ) - (g.pts i.castSucc).val) / g.len i))) = 0
      have hbz0 : (bridgeZero (p.2 i)).val 0 = 0 := (bridgeZero (p.2 i)).2
      rw [hcl, hbz0]; change Real.sqrt (g.len i) * ((0 : ℝ) * p.1 i + 0) = 0; ring⟩

lemma measurable_gridRecon {m : ℕ} (g : PartGrid m) : Measurable (gridRecon g) := by
  refine measurable_toPaths fun t => ?_
  change Measurable (fun p : (Fin m → ℝ) × (Fin m → Paths) =>
    ∑ i : Fin m, Real.sqrt (g.len i) *
      ((unitClamp ((t.val - (g.pts i.castSucc).val) / g.len i)).val * p.1 i +
        (bridgeZero (p.2 i)).val (unitClamp ((t.val - (g.pts i.castSucc).val) / g.len i))))
  refine Finset.univ.measurable_sum fun i _ => measurable_const.mul ?_
  let u : unitInterval := unitClamp ((t.val - (g.pts i.castSucc).val) / g.len i)
  refine (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add ?_
  exact ((measurable_paths_eval u).comp ((measurable_pi_apply i).comp measurable_snd)).sub
    (measurable_const.mul
      ((measurable_paths_eval 1).comp ((measurable_pi_apply i).comp measurable_snd)))

lemma gridRecon_neg {m : ℕ} (g : PartGrid m) (ξ : Fin m → ℝ) (b : Fin m → Paths) :
    gridRecon g (-ξ, fun i => negPath (b i)) = negPath (gridRecon g (ξ, b)) := by
  ext t
  simp only [gridRecon, ContinuousMap.coe_mk, Pi.neg_apply, bridgeZero_neg]
  change ∑ i : Fin m, Real.sqrt (g.len i) *
      ((unitClamp _).val * -(ξ i) + -((bridgeZero (b i)).val (unitClamp _))) =
    -∑ i : Fin m, Real.sqrt (g.len i) *
      ((unitClamp _).val * ξ i + (bridgeZero (b i)).val (unitClamp _))
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma gridRecon_sub_inc {m : ℕ} (g : PartGrid m)
    (ξ δ : Fin m → ℝ) (b : Fin m → Paths) (t : unitInterval) :
    (gridRecon g (ξ - δ, b)).val t =
      (gridRecon g (ξ, b)).val t - (gridRecon g (δ, fun _ => ⟨0, rfl⟩)).val t := by
  have hz0 : ∀ u : unitInterval, (bridgeZero (⟨0, rfl⟩ : Paths)).val u = 0 := fun u => by
    change (0 : ℝ) - u.val * 0 = 0; ring
  simp only [gridRecon, ContinuousMap.coe_mk, Pi.sub_apply, hz0, add_zero,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma gridBridge_eval_one {m : ℕ} (g : PartGrid m) (w : Paths) (i : Fin m) :
    (gridBridge g w i).val 1 = 0 := by
  have h1 : g.interp i 1 = g.pts i.succ := by ext; simp [PartGrid.interp]
  change (Real.sqrt (g.len i))⁻¹ * (w.val (g.interp i 1) - ((1 - 1) * _ + 1 * _)) = 0
  simp [h1]

lemma gridRecon_left_inv {m : ℕ} (g : PartGrid m) (w : Paths) :
    gridRecon g (gridInc g w, gridBridge g w) = w := by
  ext t
  simp only [gridRecon, ContinuousMap.coe_mk]
  have hterm : ∀ i : Fin m,
      Real.sqrt (g.len i) *
        ((unitClamp ((t.val - (g.pts i.castSucc).val) / g.len i)).val * gridInc g w i +
          (bridgeZero (gridBridge g w i)).val
            (unitClamp ((t.val - (g.pts i.castSucc).val) / g.len i))) =
      w.val ⟨min (g.pts i.succ).val (max (g.pts i.castSucc).val t.val),
        le_min (g.pts i.succ).2.1 ((g.pts i.castSucc).2.1.trans (le_max_left _ _)),
        (min_le_left _ _).trans (g.pts i.succ).2.2⟩ - w.val (g.pts i.castSucc) := by
    intro i
    rw [bridgeZero_eq_self (gridBridge_eval_one g w i)]
    set u : unitInterval := unitClamp ((t.val - (g.pts i.castSucc).val) / g.len i)
    simp only [gridInc, gridBridge, ContinuousMap.coe_mk]
    have hpos := g.len_pos i
    have hsr : Real.sqrt (g.len i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hsimp : Real.sqrt (g.len i) *
        (u.val * ((Real.sqrt (g.len i))⁻¹ * (w.val (g.pts i.succ) - w.val (g.pts i.castSucc))) +
          (Real.sqrt (g.len i))⁻¹ *
            (w.val (g.interp i u) -
              ((1 - u.val) * w.val (g.pts i.castSucc) + u.val * w.val (g.pts i.succ)))) =
        w.val (g.interp i u) - w.val (g.pts i.castSucc) := by
      field_simp; ring
    rw [hsimp]
    congr 2
    ext
    rw [g.interp_val i u]
    have hle : (g.pts i.castSucc).val ≤ (g.pts i.succ).val := sub_nonneg.mp hpos.le
    change (g.pts i.castSucc).val + u.val * g.len i =
      min (g.pts i.succ).val (max (g.pts i.castSucc).val t.val)
    by_cases h1 : t.val ≤ (g.pts i.castSucc).val
    · have hu0 : u.val = 0 := congrArg Subtype.val (unitClamp_of_le_zero
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le))
      rw [hu0, max_eq_left h1, min_eq_right hle]; ring
    · by_cases h2 : t.val ≤ (g.pts i.succ).val
      · have hum : u.val = (t.val - (g.pts i.castSucc).val) / g.len i :=
          unitClamp_of_mem (div_nonneg (by linarith) hpos.le)
            ((div_le_one hpos).mpr (by unfold PartGrid.len; linarith))
        rw [hum, div_mul_cancel₀ _ hpos.ne', max_eq_right (le_of_not_ge h1), min_eq_right h2]
        ring
      · have hu1 : u.val = 1 := congrArg Subtype.val (unitClamp_of_one_le
          ((one_le_div hpos).mpr (by unfold PartGrid.len; linarith)))
        rw [hu1, max_eq_right (le_of_not_ge h1), min_eq_left (le_of_not_ge h2)]
        unfold PartGrid.len; ring
  simp_rw [hterm]
  let f : ℕ → ℝ := fun k =>
    if hk : k < m + 1 then
      w.val ⟨min (g.pts ⟨k, hk⟩).val t.val,
        le_min (g.pts ⟨k, hk⟩).2.1 t.2.1, (min_le_left _ _).trans (g.pts ⟨k, hk⟩).2.2⟩
    else 0
  have hfeq : ∀ i : Fin m,
      w.val ⟨min (g.pts i.succ).val (max (g.pts i.castSucc).val t.val),
        le_min (g.pts i.succ).2.1 ((g.pts i.castSucc).2.1.trans (le_max_left _ _)),
        (min_le_left _ _).trans (g.pts i.succ).2.2⟩ - w.val (g.pts i.castSucc) =
      f (i.val + 1) - f i.val := by
    intro i
    have h1 : i.val + 1 < m + 1 := Nat.succ_lt_succ i.isLt
    have h0 : i.val < m + 1 := Nat.lt_succ_of_lt i.isLt
    simp only [f, dif_pos h1, dif_pos h0]
    have hle : (g.pts i.castSucc).val ≤ (g.pts i.succ).val := sub_nonneg.mp (g.len_pos i).le
    have hcs : g.pts ⟨i.val, h0⟩ = g.pts i.castSucc := rfl
    have hsc : g.pts ⟨i.val + 1, h1⟩ = g.pts i.succ := rfl
    simp_rw [hcs, hsc]
    by_cases ht : t.val ≤ (g.pts i.castSucc).val
    · have ha : min (g.pts i.succ).val (max (g.pts i.castSucc).val t.val) =
          (g.pts i.castSucc).val := by rw [max_eq_left ht, min_eq_right hle]
      have hb : min (g.pts i.succ).val t.val = t.val := min_eq_right (ht.trans hle)
      have hc : min (g.pts i.castSucc).val t.val = t.val := min_eq_right ht
      simp_rw [ha, hb, hc]; ring
    · have ht' : (g.pts i.castSucc).val ≤ t.val := le_of_not_ge ht
      have ha : min (g.pts i.succ).val (max (g.pts i.castSucc).val t.val) =
          min (g.pts i.succ).val t.val := by rw [max_eq_right ht']
      have hc : min (g.pts i.castSucc).val t.val = (g.pts i.castSucc).val := min_eq_left ht'
      simp_rw [ha, hc]
  simp_rw [hfeq]
  rw [Fin.sum_univ_eq_sum_range (fun k => f (k + 1) - f k), Finset.sum_range_sub]
  simp only [f, dif_pos (Nat.lt_succ_self m), dif_pos (Nat.zero_lt_succ m)]
  have hlast : (g.pts ⟨m, Nat.lt_succ_self m⟩).val = 1 := congrArg Subtype.val g.hlast
  have hzero : (g.pts ⟨0, Nat.zero_lt_succ m⟩).val = 0 := congrArg Subtype.val g.h0
  have hm1 : (⟨min (g.pts ⟨m, Nat.lt_succ_self m⟩).val t.val,
      le_min (g.pts _).2.1 t.2.1, (min_le_left _ _).trans (g.pts _).2.2⟩ : unitInterval) = t := by
    ext; change min (g.pts ⟨m, Nat.lt_succ_self m⟩).val t.val = t.val; rw [hlast,
      min_eq_right t.2.2]
  have hm0 : (⟨min (g.pts ⟨0, Nat.zero_lt_succ m⟩).val t.val,
      le_min (g.pts _).2.1 t.2.1, (min_le_left _ _).trans (g.pts _).2.2⟩ : unitInterval) = 0 := by
    ext; change min (g.pts ⟨0, Nat.zero_lt_succ m⟩).val t.val = 0; rw [hzero, min_eq_left t.2.1]
  rw [hm1, hm0, w.2, sub_zero]

lemma gridRecon_pts {m : ℕ} (g : PartGrid m) (ξ : Fin m → ℝ) (b : Fin m → Paths)
    (k : Fin (m + 1)) :
    (gridRecon g (ξ, b)).val (g.pts k) =
      ∑ i : Fin m, if i.val < k.val then Real.sqrt (g.len i) * ξ i else 0 := by
  simp only [gridRecon, ContinuousMap.coe_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hik : i.val < k.val
  · rw [if_pos hik]
    have hle : (g.pts i.succ).val ≤ (g.pts k).val :=
      g.hmono.monotone (show i.succ ≤ k from Nat.succ_le_of_lt hik)
    have hcl : unitClamp (((g.pts k).val - (g.pts i.castSucc).val) / g.len i) = 1 :=
      unitClamp_of_one_le ((one_le_div (g.len_pos i)).mpr (by unfold PartGrid.len; linarith))
    rw [hcl, bridgeZero_eval_one]; simp
  · rw [if_neg hik]
    have hle : (g.pts k).val ≤ (g.pts i.castSucc).val :=
      g.hmono.monotone (show k ≤ i.castSucc from le_of_not_gt hik)
    have hcl : unitClamp (((g.pts k).val - (g.pts i.castSucc).val) / g.len i) = 0 :=
      unitClamp_of_le_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) (g.len_pos i).le)
    rw [hcl, (bridgeZero (b i)).2]; simp

lemma gridRecon_interp {m : ℕ} (g : PartGrid m) (ξ : Fin m → ℝ) (b : Fin m → Paths)
    (j : Fin m) (u : unitInterval) :
    (gridRecon g (ξ, b)).val (g.interp j u) =
      (gridRecon g (ξ, b)).val (g.pts j.castSucc) +
        Real.sqrt (g.len j) * (u.val * ξ j + (bridgeZero (b j)).val u) := by
  rw [gridRecon_pts]
  simp only [gridRecon, ContinuousMap.coe_mk]
  have hsplit : ∀ i : Fin m,
      Real.sqrt (g.len i) *
        ((unitClamp (((g.interp j u).val - (g.pts i.castSucc).val) / g.len i)).val * ξ i +
          (bridgeZero (b i)).val
            (unitClamp (((g.interp j u).val - (g.pts i.castSucc).val) / g.len i))) =
      (if i.val < j.val then Real.sqrt (g.len i) * ξ i else 0) +
        (if i = j then Real.sqrt (g.len j) * (u.val * ξ j + (bridgeZero (b j)).val u) else 0) := by
    intro i
    have hju0 : (g.pts j.castSucc).val ≤ (g.interp j u).val := by
      rw [g.interp_val]; linarith [mul_nonneg u.2.1 (g.len_pos j).le]
    have hju1 : (g.interp j u).val ≤ (g.pts j.succ).val := by
      have := mul_le_mul_of_nonneg_right u.2.2 (g.len_pos j).le; rw [g.interp_val]; unfold
        PartGrid.len at this ⊢; linarith
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · have hne : i ≠ j := Fin.ne_of_val_ne hlt.ne
      rw [if_pos hlt, if_neg hne, add_zero]
      have hle : (g.pts i.succ).val ≤ (g.pts j.castSucc).val :=
        g.hmono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
      have hcl : unitClamp (((g.interp j u).val - (g.pts i.castSucc).val) / g.len i) = 1 :=
        unitClamp_of_one_le ((one_le_div (g.len_pos i)).mpr (by unfold PartGrid.len; linarith))
      rw [hcl, bridgeZero_eval_one]; simp
    · have hij : i = j := Fin.ext heq
      subst hij
      rw [if_neg (lt_irrefl _), if_pos rfl, zero_add]
      have hq : ((g.interp i u).val - (g.pts i.castSucc).val) / g.len i = u.val := by
        rw [g.interp_val, add_sub_cancel_left, mul_div_cancel_right₀ _ (g.len_pos i).ne']
      have hcl : unitClamp (((g.interp i u).val - (g.pts i.castSucc).val) / g.len i) = u := by
        ext; rw [hq, unitClamp_of_mem u.2.1 u.2.2]
      rw [hcl]
    · have hne : i ≠ j := Fin.ne_of_val_ne hgt.ne'
      rw [if_neg (not_lt.mpr hgt.le), if_neg hne, add_zero]
      have hle : (g.pts j.succ).val ≤ (g.pts i.castSucc).val :=
        g.hmono.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
      have hcl : unitClamp (((g.interp j u).val - (g.pts i.castSucc).val) / g.len i) = 0 :=
        unitClamp_of_le_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) (g.len_pos i).le)
      rw [hcl, (bridgeZero (b i)).2]; simp
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

lemma gridBridge_hasLaw {μ : Measure Paths} (hμ : IsWienerLaw μ)
    {m : ℕ} (g : PartGrid m) (i : Fin m) :
    HasLaw (fun w : Paths => gridBridge g w i) (bridgeLaw μ) μ := by
  classical
  have := hμ.1
  have := bridgeLaw_isProb hμ
  have hpos := g.len_pos i
  have hm : Measurable (fun w : Paths => gridBridge g w i) :=
    measurable_toPaths fun u => measurable_const.mul
      ((measurable_paths_eval (g.interp i u)).sub
        ((measurable_const.mul (measurable_paths_eval _)).add
          (measurable_const.mul (measurable_paths_eval _))))
  have hGP : IsGaussianProcess
      (fun (u : unitInterval) (w : Paths) => (gridBridge g w i).val u) μ :=
    (wiener_isGaussianProcess hμ).of_isGaussianProcess fun u => by
      let J : Finset unitInterval := {g.interp i u, g.pts i.castSucc, g.pts i.succ}
      let iu : J := ⟨g.interp i u, by simp [J]⟩
      let ia : J := ⟨g.pts i.castSucc, by simp [J]⟩
      let ib : J := ⟨g.pts i.succ, by simp [J]⟩
      exact ⟨J, (Real.sqrt (g.len i))⁻¹ •
        (ContinuousLinearMap.proj iu -
          ((1 - u.val) • ContinuousLinearMap.proj ia + u.val • ContinuousLinearMap.proj ib)),
        fun _ => rfl⟩
  refine ⟨hm.aemeasurable, ?_⟩
  refine map_paths_eq_of_gaussian
    (bridgeLaw_isGaussianProcess hμ)
    (bridgeLaw_integral_eval hμ)
    hm hGP
    (fun u => by
      change ∫ w : Paths, (Real.sqrt (g.len i))⁻¹ *
        (w.val (g.interp i u) - ((1 - u.val) * w.val (g.pts i.castSucc) +
          u.val * w.val (g.pts i.succ))) ∂μ = 0
      have hi := wiener_integrable_eval hμ
      rw [integral_const_mul,
        integral_sub (f := fun w : Paths => w.val (g.interp i u))
          (g := fun w : Paths =>
            (1 - u.val) * w.val (g.pts i.castSucc) + u.val * w.val (g.pts i.succ))
          (hi _) (((hi _).const_mul _).add ((hi _).const_mul _)),
        integral_add (f := fun w : Paths => (1 - u.val) * w.val (g.pts i.castSucc))
          (g := fun w : Paths => u.val * w.val (g.pts i.succ))
          ((hi _).const_mul _) ((hi _).const_mul _),
        integral_const_mul, integral_const_mul,
        wiener_integral_eval hμ, wiener_integral_eval hμ, wiener_integral_eval hμ]
      ring)
    (fun u v => by
      rw [bridgeLaw_cov_eval hμ u v]
      let a := g.pts i.castSucc
      let b := g.pts i.succ
      let su := g.interp i u
      let sv := g.interp i v
      have hma := wiener_memLp_eval hμ a
      have hmb := wiener_memLp_eval hμ b
      have hmu := wiener_memLp_eval hμ su
      have hmv := wiener_memLp_eval hμ sv
      have hlinu : MemLp ((fun w : Paths => (1 - u.val) * w.val a) + (fun w : Paths =>
        u.val * w.val b)) 2 μ :=
        (hma.const_mul _).add (hmb.const_mul _)
      have hlinv : MemLp ((fun w : Paths => (1 - v.val) * w.val a) + (fun w : Paths =>
        v.val * w.val b)) 2 μ :=
        (hma.const_mul _).add (hmb.const_mul _)
      change cov[fun w : Paths => (Real.sqrt (g.len i))⁻¹ *
          (((fun w' : Paths => w'.val su) - ((fun w' : Paths => (1 - u.val) * w'.val a) +
            (fun w' : Paths => u.val * w'.val b))) w),
        fun w : Paths => (Real.sqrt (g.len i))⁻¹ *
          (((fun w' : Paths => w'.val sv) - ((fun w' : Paths => (1 - v.val) * w'.val a) +
            (fun w' : Paths => v.val * w'.val b))) w); μ] = _
      rw [covariance_const_mul_left, covariance_const_mul_right,
        covariance_sub_left hmu hlinu (hmv.sub hlinv),
        covariance_sub_right hmu hmv hlinv,
        covariance_sub_right hlinu hmv hlinv,
        covariance_add_right hmu (hma.const_mul _) (hmb.const_mul _),
        covariance_add_left (hma.const_mul _) (hmb.const_mul _) hmv,
        covariance_add_left (hma.const_mul _) (hmb.const_mul _) hlinv,
        covariance_add_right (hma.const_mul _) (hma.const_mul _) (hmb.const_mul _),
        covariance_add_right (hmb.const_mul _) (hma.const_mul _) (hmb.const_mul _)]
      simp only [covariance_const_mul_left, covariance_const_mul_right, wiener_cov_eval hμ]
      have hau : a.val ≤ su.val := by
        rw [g.interp_val]; linarith [mul_nonneg u.2.1 hpos.le]
      have hub : su.val ≤ b.val := by
        have := mul_le_mul_of_nonneg_right u.2.2 hpos.le
        rw [g.interp_val]; unfold PartGrid.len at this ⊢; linarith
      have hav : a.val ≤ sv.val := by
        rw [g.interp_val]; linarith [mul_nonneg v.2.1 hpos.le]
      have hvb : sv.val ≤ b.val := by
        have := mul_le_mul_of_nonneg_right v.2.2 hpos.le
        rw [g.interp_val]; unfold PartGrid.len at this ⊢; linarith
      have hab : a.val ≤ b.val := hau.trans hub
      rw [min_eq_right hau, min_eq_left hub, min_eq_left hav, min_eq_right hvb,
        min_self, min_eq_left hab, min_eq_right hab, min_self]
      have huv : min su.val sv.val = a.val + min u.val v.val * g.len i := by
        rw [g.interp_val, g.interp_val]
        rcases le_total u.val v.val with h | h
        · rw [min_eq_left h, min_eq_left (by nlinarith [hpos.le])]
        · rw [min_eq_right h, min_eq_right (by nlinarith [hpos.le])]
      rw [huv]
      have hsr : Real.sqrt (g.len i) * Real.sqrt (g.len i) = g.len i :=
        Real.mul_self_sqrt hpos.le
      have hne : Real.sqrt (g.len i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hsu : su.val = a.val + u.val * g.len i := g.interp_val i u
      have hsv : sv.val = a.val + v.val * g.len i := g.interp_val i v
      have hmid : a.val + min u.val v.val * g.len i - ((1 - v.val) * a.val + v.val * su.val) -
          ((1 - u.val) * a.val + u.val * sv.val -
            ((1 - v.val) * ((1 - u.val) * a.val) + v.val * ((1 - u.val) * a.val) +
              ((1 - v.val) * (u.val * a.val) + v.val * (u.val * b.val)))) =
          (min u.val v.val - u.val * v.val) * g.len i := by
        rw [hsu, hsv]; dsimp only [a, b, PartGrid.len]; ring
      rw [hmid]; field_simp; rw [Real.sq_sqrt hpos.le]; ring)

lemma wiener_grid_hasLaw {μ : Measure Paths} (hμ : IsWienerLaw μ) {m : ℕ} (g : PartGrid m) :
    HasLaw (fun w : Paths => (gridInc g w, gridBridge g w))
      ((Measure.pi fun _ : Fin m => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin m => bridgeLaw μ)) μ := by
  classical
  have := hμ.1
  have := bridgeLaw_isProb hμ
  let T := Fin m ⊕ Fin m
  let S : T → Type := fun idx => Sum.casesOn idx (fun _ => Unit) (fun _ => unitInterval)
  let X : (idx : T) → S idx → Paths → ℝ := fun idx =>
    match idx with
    | Sum.inl i => fun _ w => gridInc g w i
    | Sum.inr i => fun u w => (gridBridge g w i).val u
  have hGP : IsGaussianProcess (fun (p : Σ idx : T, S idx) (w : Paths) => X p.1 p.2 w) μ := by
    refine (wiener_isGaussianProcess hμ).of_isGaussianProcess fun p => ?_
    rcases p with ⟨idx, sv⟩
    rcases idx with i | i
    · let J : Finset unitInterval := {g.pts i.castSucc, g.pts i.succ}
      let ia : J := ⟨g.pts i.castSucc, by simp [J]⟩
      let ib : J := ⟨g.pts i.succ, by simp [J]⟩
      exact ⟨J, (Real.sqrt (g.len i))⁻¹ •
        (ContinuousLinearMap.proj ib - ContinuousLinearMap.proj ia),
        fun w => by
          rw [smul_apply, sub_apply,
            ContinuousLinearMap.proj_apply, ContinuousLinearMap.proj_apply]
          rfl⟩
    · let u : unitInterval := sv
      let J : Finset unitInterval := {g.interp i u, g.pts i.castSucc, g.pts i.succ}
      let iu : J := ⟨g.interp i u, by simp [J]⟩
      let ia : J := ⟨g.pts i.castSucc, by simp [J]⟩
      let ib : J := ⟨g.pts i.succ, by simp [J]⟩
      exact ⟨J, (Real.sqrt (g.len i))⁻¹ •
        (ContinuousLinearMap.proj iu -
          ((1 - u.val) • ContinuousLinearMap.proj ia + u.val • ContinuousLinearMap.proj ib)),
        fun w => by
          rw [smul_apply, sub_apply, add_apply,
            smul_apply, smul_apply,
            ContinuousLinearMap.proj_apply, ContinuousLinearMap.proj_apply,
            ContinuousLinearMap.proj_apply]
          rfl⟩
  have hmeasX : ∀ (idx : T) (s : S idx), AEMeasurable (X idx s) μ := fun idx _ => by
    rcases idx with i | i
    · exact (measurable_const.mul ((measurable_paths_eval _).sub
        (measurable_paths_eval _))).aemeasurable
    · exact (measurable_const.mul ((measurable_paths_eval _).sub
        ((measurable_const.mul (measurable_paths_eval _)).add
          (measurable_const.mul (measurable_paths_eval _))))).aemeasurable
  have hcov_inc_inc : ∀ {i j : Fin m}, i < j →
      cov[(fun w : Paths => w.val (g.pts i.succ)) - (fun w : Paths => w.val (g.pts i.castSucc)),
        (fun w : Paths => w.val (g.pts j.succ)) - (fun w : Paths => w.val (g.pts j.castSucc));
        μ] = 0 := by
    intro i j hij
    have hmp := wiener_memLp_eval hμ
    have hai : (g.pts i.castSucc).val ≤ (g.pts i.succ).val := sub_nonneg.mp (g.len_pos i).le
    have haj : (g.pts j.castSucc).val ≤ (g.pts j.succ).val := sub_nonneg.mp (g.len_pos j).le
    have hbi_aj : (g.pts i.succ).val ≤ (g.pts j.castSucc).val := by
      have hle : i.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hij
      rcases hle.lt_or_eq with hlt | heq
      · exact (g.hmono hlt).le
      · exact (congrArg (fun k => (g.pts k).val) heq).le
    rw [covariance_sub_right ((hmp _).sub (hmp _)) (hmp _) (hmp _),
      covariance_sub_left (hmp _) (hmp _) (hmp _),
      covariance_sub_left (hmp _) (hmp _) (hmp _),
      wiener_cov_eval hμ, wiener_cov_eval hμ, wiener_cov_eval hμ, wiener_cov_eval hμ,
      min_eq_left (hbi_aj.trans haj), min_eq_left (hai.trans (hbi_aj.trans haj)),
      min_eq_left hbi_aj, min_eq_left (hai.trans hbi_aj), sub_self]
  have hcov_br_pt : ∀ (i : Fin m) (u r : unitInterval),
      (r.val ≤ (g.pts i.castSucc).val ∨ (g.pts i.succ).val ≤ r.val) →
      cov[fun w : Paths => (gridBridge g w i).val u, fun w : Paths => w.val r; μ] = 0 := by
    intro i u r hr
    let a := g.pts i.castSucc; let b := g.pts i.succ; let su := g.interp i u
    have hma := wiener_memLp_eval hμ a
    have hmb := wiener_memLp_eval hμ b
    have hmu := wiener_memLp_eval hμ su
    have hmr := wiener_memLp_eval hμ r
    have hau : a.val ≤ su.val := by
      rw [g.interp_val]; linarith [mul_nonneg u.2.1 (g.len_pos i).le]
    have hub : su.val ≤ b.val := by
      have := mul_le_mul_of_nonneg_right u.2.2 (g.len_pos i).le; rw [g.interp_val]; unfold
        PartGrid.len at this ⊢; linarith
    change cov[fun w : Paths => (Real.sqrt (g.len i))⁻¹ *
      (((fun w' : Paths => w'.val su) - ((fun w' : Paths =>
        (1 - u.val) * w'.val a) + (fun w' : Paths => u.val * w'.val b))) w),
        fun w => w.val r; μ] = 0
    have hlin : MemLp ((fun w : Paths => (1 - u.val) * w.val a) + (fun w : Paths =>
      u.val * w.val b)) 2 μ := (hma.const_mul _).add (hmb.const_mul _)
    rw [covariance_const_mul_left,
      covariance_sub_left hmu hlin hmr,
      covariance_add_left (hma.const_mul _) (hmb.const_mul _) hmr,
      covariance_const_mul_left, covariance_const_mul_left,
      wiener_cov_eval hμ, wiener_cov_eval hμ, wiener_cov_eval hμ]
    rcases hr with hle | hge
    · rw [min_eq_right (hle.trans hau), min_eq_right hle,
        min_eq_right (hle.trans (hau.trans hub))]; ring
    · rw [min_eq_left (hub.trans hge), min_eq_left ((hau.trans hub).trans hge),
        min_eq_left hge]
      have hsu : su.val = a.val + u.val * g.len i := g.interp_val i u
      rw [hsu]; dsimp only [a, b, PartGrid.len]; ring
  have hsep : ∀ {i j : Fin m}, i ≠ j →
      ∀ r : unitInterval, (g.pts j.castSucc).val ≤ r.val → r.val ≤ (g.pts j.succ).val →
        r.val ≤ (g.pts i.castSucc).val ∨ (g.pts i.succ).val ≤ r.val := by
    intro i j hij r h1 h2
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · right
      exact (show (g.pts i.succ).val ≤ (g.pts j.castSucc).val from
        g.hmono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)).trans h1
    · left
      exact h2.trans (show (g.pts j.succ).val ≤ (g.pts i.castSucc).val from
        g.hmono.monotone (Fin.succ_le_castSucc_iff.mpr hgt))
  have hcov0 : ∀ t₁ t₂ : T, t₁ ≠ t₂ → ∀ (s₁ : S t₁) (s₂ : S t₂),
      cov[X t₁ s₁, X t₂ s₂; μ] = 0 := by
    intro t₁ t₂ hne s₁ s₂
    have hmp := wiener_memLp_eval hμ
    have hpt_in : ∀ (j : Fin m) (u : unitInterval),
        (g.pts j.castSucc).val ≤ (g.interp j u).val ∧
          (g.interp j u).val ≤ (g.pts j.succ).val := fun j u =>
      ⟨by rw [g.interp_val]; linarith [mul_nonneg u.2.1 (g.len_pos j).le],
        by
          have := mul_le_mul_of_nonneg_right u.2.2 (g.len_pos j).le
          rw [g.interp_val]; unfold PartGrid.len at this ⊢; linarith⟩
    have hab : ∀ j : Fin m, (g.pts j.castSucc).val ≤ (g.pts j.succ).val := fun j =>
      sub_nonneg.mp (g.len_pos j).le
    have hbr_inc : ∀ (i j : Fin m) (u : unitInterval),
        cov[fun w : Paths => (gridBridge g w i).val u, fun w : Paths => gridInc g w j; μ] = 0 := by
      intro i j u
      have hmbr : MemLp (fun w : Paths => (gridBridge g w i).val u) 2 μ :=
        ((hmp _).sub (((hmp _).const_mul _).add ((hmp _).const_mul _))).const_mul _
      change cov[fun w : Paths => (gridBridge g w i).val u,
        fun w : Paths => (Real.sqrt (g.len j))⁻¹ *
          (((fun w' : Paths => w'.val (g.pts j.succ)) - (fun w' : Paths =>
            w'.val (g.pts j.castSucc))) w); μ] = 0
      rw [covariance_const_mul_right, covariance_sub_right hmbr (hmp _) (hmp _)]
      by_cases hij : i = j
      · rw [hij, hcov_br_pt j u _ (Or.inr le_rfl), hcov_br_pt j u _ (Or.inl le_rfl), sub_zero,
          mul_zero]
      · rw [hcov_br_pt i u _ (hsep hij _ (hab j) le_rfl),
          hcov_br_pt i u _ (hsep hij _ le_rfl (hab j)), sub_zero, mul_zero]
    rcases t₁ with i | i <;> rcases t₂ with j | j
    · have hij : i ≠ j := fun h => hne (congrArg Sum.inl h)
      change cov[fun w : Paths => (Real.sqrt (g.len i))⁻¹ *
          (((fun w' : Paths => w'.val (g.pts i.succ)) - (fun w' : Paths =>
            w'.val (g.pts i.castSucc))) w),
        fun w : Paths => (Real.sqrt (g.len j))⁻¹ *
          (((fun w' : Paths => w'.val (g.pts j.succ)) - (fun w' : Paths =>
            w'.val (g.pts j.castSucc))) w); μ] = 0
      rw [covariance_const_mul_left, covariance_const_mul_right]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [hcov_inc_inc hlt, mul_zero, mul_zero]
      · rw [covariance_comm, hcov_inc_inc hgt, mul_zero, mul_zero]
    · rw [covariance_comm]; exact hbr_inc j i s₂
    · exact hbr_inc i j s₁
    · have hij : i ≠ j := fun h => hne (congrArg Sum.inr h)
      have hmbr : MemLp (fun w : Paths => (gridBridge g w i).val s₁) 2 μ :=
        ((hmp _).sub (((hmp _).const_mul _).add ((hmp _).const_mul _))).const_mul _
      change cov[fun w : Paths => (gridBridge g w i).val s₁,
        fun w : Paths => (Real.sqrt (g.len j))⁻¹ *
          (((fun w' : Paths => w'.val (g.interp j s₂)) - ((fun w' : Paths =>
            (1 - s₂.val) * w'.val (g.pts j.castSucc)) +
            (fun w' : Paths => s₂.val * w'.val (g.pts j.succ)))) w); μ] = 0
      have hlin2 : MemLp ((fun w : Paths =>
        (1 - s₂.val) * w.val (g.pts j.castSucc)) + (fun w : Paths =>
        s₂.val * w.val (g.pts j.succ))) 2 μ := ((hmp _).const_mul _).add ((hmp _).const_mul _)
      rw [covariance_const_mul_right,
        covariance_sub_right hmbr (hmp _) hlin2,
        covariance_add_right hmbr ((hmp _).const_mul _) ((hmp _).const_mul _),
        covariance_const_mul_right, covariance_const_mul_right,
        hcov_br_pt i s₁ _ (hsep hij _ (hpt_in j s₂).1 (hpt_in j s₂).2),
        hcov_br_pt i s₁ _ (hsep hij _ le_rfl (hab j)),
        hcov_br_pt i s₁ _ (hsep hij _ (hab j) le_rfl)]
      ring
  have hind : iIndepFun (m := fun idx : T => MeasurableSpace.pi)
      (fun (idx : T) (w : Paths) (s : S idx) => X idx s w) μ :=
    hGP.iIndepFun_of_covariance_eq_zero hmeasX hcov0
  let E : T → Type := fun idx => Sum.casesOn idx (fun _ => ℝ) (fun _ => Paths)
  let mE : ∀ idx : T, MeasurableSpace (E idx) := fun idx =>
    match idx with | Sum.inl _ => inferInstance | Sum.inr _ => inferInstance
  let Y : (idx : T) → Paths → E idx := fun idx =>
    match idx with
    | Sum.inl i => fun w => gridInc g w i
    | Sum.inr i => fun w => gridBridge g w i
  have hcomap : (fun idx : T => MeasurableSpace.comap (Y idx) (mE idx)) =
      (fun idx : T => MeasurableSpace.comap (fun (w : Paths) (s : S idx) => X idx s w)
        MeasurableSpace.pi) := by
    funext idx
    rcases idx with i | i
    · let e : ℝ ≃ᵐ (Unit → ℝ) := (MeasurableEquiv.funUnique Unit ℝ).symm
      change MeasurableSpace.comap (fun w : Paths => gridInc g w i) inferInstance =
        MeasurableSpace.comap (e ∘ fun w : Paths => gridInc g w i) inferInstance
      rw [← MeasurableSpace.comap_comp, e.measurableEmbedding.comap_eq]
    · exact paths_comap_eq (fun w : Paths => gridBridge g w i)
  have hindY : iIndepFun (m := mE) Y μ := by
    change iIndep (fun idx : T => MeasurableSpace.comap (Y idx) (mE idx)) μ
    rw [hcomap]
    exact hind
  have hmInc : ∀ i : Fin m, Measurable (fun w : Paths => gridInc g w i) := fun i =>
    measurable_const.mul ((measurable_paths_eval _).sub (measurable_paths_eval _))
  have hmBr : ∀ i : Fin m, Measurable (fun w : Paths => gridBridge g w i) := fun i =>
    measurable_toPaths fun u => measurable_const.mul ((measurable_paths_eval _).sub
      ((measurable_const.mul (measurable_paths_eval _)).add
        (measurable_const.mul (measurable_paths_eval _))))
  have hmY : ∀ idx : T, @Measurable _ _ _ (mE idx) (Y idx) := fun idx => by
    rcases idx with i | i
    · exact hmInc i
    · exact hmBr i
  have hmp_inc : Measure.map (fun w : Paths => gridInc g w) μ =
      Measure.pi (fun _ : Fin m => gaussianReal 0 1) := by
    have hi : iIndepFun (fun i (w : Paths) => gridInc g w i) μ :=
      hindY.precomp Sum.inl_injective
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i => (hmInc i).aemeasurable).mp hi]
    congr 1; funext i
    exact (wiener_inc_hasLaw hμ (g.hmono Fin.castSucc_lt_succ)).map_eq
  have hmp_br : Measure.map (fun w : Paths => gridBridge g w) μ =
      Measure.pi (fun _ : Fin m => bridgeLaw μ) := by
    have hi : iIndepFun (fun i (w : Paths) => gridBridge g w i) μ :=
      hindY.precomp Sum.inr_injective
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i => (hmBr i).aemeasurable).mp hi]
    congr 1; funext i
    exact (gridBridge_hasLaw hμ g i).map_eq
  let sL : Finset T := Finset.univ.image Sum.inl
  let sR : Finset T := Finset.univ.image Sum.inr
  have hdisj : Disjoint sL sR := by simp [sL, sR, Finset.disjoint_left]
  have hind_pair : IndepFun (fun w : Paths => gridInc g w) (fun w : Paths => gridBridge g w) μ := by
    have h0 := hindY.indepFun_finset sL sR hdisj hmY
    let f₁ : (∀ idx : sL, E idx.1) → (Fin m → ℝ) :=
      fun x i => x ⟨Sum.inl i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    let f₂ : (∀ idx : sR, E idx.1) → (Fin m → Paths) :=
      fun x i => x ⟨Sum.inr i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    have hf₁ : @Measurable _ _ (@MeasurableSpace.pi _ _ fun idx : sL => mE idx.1) _ f₁ :=
      @measurable_pi_lambda _ _ _ (@MeasurableSpace.pi _ _ fun idx : sL => mE idx.1) _ f₁ fun i =>
        @measurable_pi_apply _ _ (fun idx : sL => mE idx.1)
          ⟨Sum.inl i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    have hf₂ : @Measurable _ _ (@MeasurableSpace.pi _ _ fun idx : sR => mE idx.1) _ f₂ :=
      @measurable_pi_lambda _ _ _ (@MeasurableSpace.pi _ _ fun idx : sR => mE idx.1) _ f₂ fun i =>
        @measurable_pi_apply _ _ (fun idx : sR => mE idx.1)
          ⟨Sum.inr i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    exact h0.comp hf₁ hf₂
  have hm_pair : Measurable (fun w : Paths => (gridInc g w, gridBridge g w)) :=
    (measurable_pi_lambda _ hmInc).prodMk (measurable_pi_lambda _ hmBr)
  refine ⟨hm_pair.aemeasurable, ?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map
    (measurable_pi_lambda _ hmInc).aemeasurable
    (measurable_pi_lambda _ hmBr).aemeasurable).mp hind_pair, hmp_inc, hmp_br]

lemma measurable_gridInc {m : ℕ} (g : PartGrid m) : Measurable (gridInc g) :=
  measurable_pi_lambda _ fun i => measurable_const.mul
    ((measurable_paths_eval (g.pts i.succ)).sub (measurable_paths_eval (g.pts i.castSucc)))

lemma measurable_gridBridge {m : ℕ} (g : PartGrid m) : Measurable (gridBridge g) :=
  measurable_pi_lambda _ fun i => measurable_toPaths fun u => measurable_const.mul
    ((measurable_paths_eval (g.interp i u)).sub
      ((measurable_const.mul (measurable_paths_eval (g.pts i.castSucc))).add
        (measurable_const.mul (measurable_paths_eval (g.pts i.succ)))))

lemma measurable_gridIncBridge {m : ℕ} (g : PartGrid m) :
    Measurable (fun w : Paths => (gridInc g w, gridBridge g w)) :=
  (measurable_gridInc g).prodMk (measurable_gridBridge g)

lemma wiener_grid_eq_map {μ : Measure Paths} (hμ : IsWienerLaw μ) {m : ℕ} (g : PartGrid m) :
    ((Measure.pi fun _ : Fin m => gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin m => bridgeLaw μ)).map (gridRecon g) = μ := by
  have hlaw := wiener_grid_hasLaw hμ g
  rw [← hlaw.map_eq, Measure.map_map (measurable_gridRecon g) (measurable_gridIncBridge g)]
  have hid : gridRecon g ∘ (fun w : Paths => (gridInc g w, gridBridge g w)) = id :=
    funext (gridRecon_left_inv g)
  rw [hid, Measure.map_id]

lemma wiener_single_factor {μ : Measure Paths} (hμ : IsWienerLaw μ) :
    ((gaussianReal 0 1).prod (bridgeLaw μ)).map blockFromIncBridge = μ := by
  let g1 : PartGrid 1 := unifGrid 1 Nat.one_pos
  have hlaw := wiener_grid_hasLaw hμ g1
  have := hμ.1
  have := bridgeLaw_isProb hμ
  let proj : (Fin 1 → ℝ) × (Fin 1 → Paths) → ℝ × Paths := fun p => (p.1 0, p.2 0)
  have hpm : Measurable proj :=
    ((measurable_pi_apply 0).comp measurable_fst).prodMk
      ((measurable_pi_apply 0).comp measurable_snd)
  have hmp : ((Measure.pi fun _ : Fin 1 => gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin 1 => bridgeLaw μ)).map proj =
      (gaussianReal 0 1).prod (bridgeLaw μ) := by
    change ((Measure.pi fun _ : Fin 1 => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin 1 => bridgeLaw μ)).map
        (Prod.map (fun x : Fin 1 → ℝ => x 0) (fun b : Fin 1 → Paths => b 0)) = _
    rw [← Measure.map_prod_map _ _ (measurable_pi_apply (0 : Fin 1)) (measurable_pi_apply (0 : Fin
      1)),
      (measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0).map_eq,
      (measurePreserving_eval (fun _ : Fin 1 => bridgeLaw μ) 0).map_eq]
  have hbm := measurable_blockFromIncBridge
  rw [← hmp, Measure.map_map hbm hpm, ← hlaw.map_eq,
    Measure.map_map (hbm.comp hpm) (measurable_gridIncBridge g1)]
  have hid : (blockFromIncBridge ∘ proj) ∘ (fun w : Paths => (gridInc g1 w, gridBridge g1 w)) =
      id := by
    funext w
    change blockFromIncBridge (gridInc g1 w 0, gridBridge g1 w 0) = w
    rw [← gridBlock_eq_fromIncBridge g1 w 0]
    ext u
    have hlen : g1.len 0 = 1 := by simp [g1, unifGrid_len]
    have hp0 : g1.pts (0 : Fin 1).castSucc = 0 := g1.h0
    have hint : g1.interp 0 u = u := by
      ext; rw [g1.interp_val, hp0, hlen]; change (0 : ℝ) + u.val * 1 = u.val; ring
    change (Real.sqrt (g1.len 0))⁻¹ * (w.val (g1.interp 0 u) -
      w.val (g1.pts (0 : Fin 1).castSucc)) = w.val u
    rw [hlen, hint, hp0, w.2, Real.sqrt_one, inv_one, one_mul, sub_zero]
  rw [hid, Measure.map_id]

lemma wiener_gridBlocks_map {μ : Measure Paths} (hμ : IsWienerLaw μ)
    {m : ℕ} (g : PartGrid m) :
    μ.map (gridBlock g) = Measure.pi (fun _ : Fin m => μ) := by
  have := hμ.1
  have := bridgeLaw_isProb hμ
  have hlaw := wiener_grid_hasLaw hμ g
  have hsf := wiener_single_factor hμ
  let combine : (Fin m → ℝ) × (Fin m → Paths) → (Fin m → Paths) :=
    fun p i => blockFromIncBridge (p.1 i, p.2 i)
  have hcm : Measurable combine := measurable_pi_lambda _ fun i =>
    (measurable_blockFromIncBridge).comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  have hcomp : gridBlock g = combine ∘ (fun w : Paths => (gridInc g w, gridBridge g w)) := by
    ext w i u; exact congrArg (fun p : Paths => p.val u) (gridBlock_eq_fromIncBridge g w i)
  rw [hcomp, ← Measure.map_map hcm (measurable_gridIncBridge g), hlaw.map_eq]
  let zipE : (Fin m → ℝ) × (Fin m → Paths) ≃ᵐ (Fin m → ℝ × Paths) :=
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ Paths (Fin m)).symm
  have hmp_zip : MeasurePreserving zipE
      ((Measure.pi fun _ : Fin m => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin m => bridgeLaw μ))
      (Measure.pi fun _ : Fin m => (gaussianReal 0 1).prod (bridgeLaw μ)) :=
    (measurePreserving_arrowProdEquivProdArrow ℝ Paths (Fin m)
      (fun _ => gaussianReal 0 1) (fun _ => bridgeLaw μ)).symm
  have hcf : combine = (fun q i => blockFromIncBridge (q i)) ∘ zipE := rfl
  have hpm_b : Measurable (fun (q : Fin m → ℝ × Paths) (i : Fin m) => blockFromIncBridge (q i)) :=
    measurable_pi_lambda _ fun i => measurable_blockFromIncBridge.comp (measurable_pi_apply i)
  rw [hcf, ← Measure.map_map hpm_b zipE.measurable, hmp_zip.map_eq]
  have hpi := (MeasureTheory.measurePreserving_pi _ _
    (fun _ : Fin m => (⟨measurable_blockFromIncBridge, hsf⟩ :
      MeasurePreserving blockFromIncBridge ((gaussianReal 0 1).prod (bridgeLaw μ)) μ))).map_eq
  exact hpi

/-! ### Section 1.5: Gaussian density, Cameron-Martin lower bounds, chi-square and Levy tails -/

noncomputable def stdPhi (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

lemma stdPhi_eq (x : ℝ) :
    stdPhi x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  rw [stdPhi, gaussianPDFReal_def]; simp only [sub_zero, NNReal.coe_one, mul_one]

lemma stdPhi_pos (x : ℝ) : 0 < stdPhi x := by
  rw [stdPhi_eq]; positivity

lemma stdPhi_nonneg (x : ℝ) : 0 ≤ stdPhi x := (stdPhi_pos x).le

lemma continuous_stdPhi : Continuous stdPhi := by
  have : stdPhi = fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) :=
    funext stdPhi_eq
  rw [this]; fun_prop

lemma stdPhi_shift (x δ : ℝ) :
    stdPhi (x + δ) = stdPhi x * Real.exp (-δ * x - δ ^ 2 / 2) := by
  rw [stdPhi_eq, stdPhi_eq, mul_assoc, ← Real.exp_add]
  congr 2; ring

lemma stdPhi_anti_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    stdPhi b ≤ stdPhi a := by
  rw [stdPhi_eq, stdPhi_eq]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)

lemma integral_stdGaussian (f : ℝ → ℝ) :
    ∫ x : ℝ, f x ∂(gaussianReal 0 1) = ∫ x : ℝ, stdPhi x * f x := by
  simpa [stdPhi, smul_eq_mul] using
    (integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) (f := f) one_ne_zero)

lemma stdGaussian_shift_integral (δ : ℝ) {f : ℝ → ℝ} (_ : Measurable f)
    (_ : ∀ x, 0 ≤ f x) (_ : ∀ x, f x ≤ 1) :
    ∫ x : ℝ, f (x - δ) ∂(gaussianReal 0 1) =
      Real.exp (-δ ^ 2 / 2) *
        ∫ x : ℝ, Real.exp (-δ * x) * f x ∂(gaussianReal 0 1) := by
  rw [integral_stdGaussian, integral_stdGaussian]
  have htr := integral_add_right_eq_self (μ := volume)
    (fun y : ℝ => stdPhi (y + δ) * f y) (-δ)
  simp only [← sub_eq_add_neg, sub_add_cancel] at htr
  rw [htr, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [stdPhi_shift]
  have : Real.exp (-δ * y - δ ^ 2 / 2) = Real.exp (-δ ^ 2 / 2) * Real.exp (-δ * y) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [this]; ring

lemma gaussian_pi_shift_integral : ∀ (m : ℕ) (δ : Fin m → ℝ) {f : (Fin m → ℝ) → ℝ},
    Measurable f → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
    ∫ x : Fin m → ℝ, f (x - δ) ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1) =
      Real.exp (-(∑ i : Fin m, (δ i) ^ 2) / 2) *
        ∫ x : Fin m → ℝ, Real.exp (-(∑ i : Fin m, δ i * x i)) * f x
          ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1)
  | 0, δ, f, _, _, _ => by
    have hsub : ∀ x : Fin 0 → ℝ, x - δ = x := fun x => funext fun i => Fin.elim0 i
    simp [hsub]
  | n + 1, δ, f, hf, hnn, hb => by
    let γ : Measure ℝ := gaussianReal 0 1
    let γn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => γ
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hmp : MeasurePreserving e.symm (γ.prod γn)
        (Measure.pi fun _ : Fin (n + 1) => γ) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => γ) 0).symm
    let δ₀ : ℝ := δ 0
    let δ' : Fin n → ℝ := Fin.tail δ
    have hsub_e : ∀ (y : ℝ) (z : Fin n → ℝ), e.symm (y, z) - δ = e.symm (y - δ₀, z - δ') := by
      intro y z; ext i
      refine Fin.cases ?_ ?_ i
      · change (e.symm (y, z)) 0 - δ 0 = (e.symm (y - δ₀, z - δ')) 0; simp [e, δ₀]
      · intro j; change (e.symm (y, z)) j.succ - δ j.succ = (e.symm (y - δ₀,
          z - δ')) j.succ; simp [e, δ', Fin.tail]
    have hdot_e : ∀ (y : ℝ) (z : Fin n → ℝ),
        -(∑ i : Fin (n + 1), δ i * (e.symm (y, z)) i) =
          (-δ₀ * y) + (-(∑ j : Fin n, δ' j * z j)) := by
      intro y z
      rw [Fin.sum_univ_succ]
      have h0e : (e.symm (y, z)) 0 = y := by simp [e]
      have hse : ∀ j : Fin n, (e.symm (y, z)) j.succ = z j := fun j => by simp [e]
      simp_rw [h0e, hse]; simp only [δ₀, δ', Fin.tail]; ring
    have hsq_e : -(∑ i : Fin (n + 1), (δ i) ^ 2) / 2 =
        (-δ₀ ^ 2 / 2) + (-(∑ j : Fin n, (δ' j) ^ 2) / 2) := by
      rw [Fin.sum_univ_succ]; simp only [δ₀, δ', Fin.tail]; ring
    have hint_lhs : Integrable (fun p : ℝ × (Fin n → ℝ) => f (e.symm p - δ)) (γ.prod γn) :=
      Integrable.of_bound ((hf.comp (e.symm.measurable.sub measurable_const)).aestronglyMeasurable)
        1 (ae_of_all _ fun p => by
          rw [Real.norm_of_nonneg (hnn _)]; exact hb _)
    have hexp_int : Integrable (fun p : ℝ × (Fin n → ℝ) =>
        Real.exp (-(∑ i : Fin (n + 1), δ i * (e.symm p) i))) (γ.prod γn) := by
      have h1 : Integrable (fun y : ℝ => Real.exp (-δ₀ * y)) γ := by
        simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-δ₀)
      have h2 : Integrable (fun z : Fin n → ℝ =>
          ∏ j : Fin n, Real.exp (-δ' j * z j)) γn :=
        integrable_fintype_prod (ν := fun _ : Fin n => γ) (f := fun j r => Real.exp (-δ' j * r))
          fun j => by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-δ' j)
      have h12 : Integrable (fun p : ℝ × (Fin n → ℝ) =>
          Real.exp (-δ₀ * p.1) * ∏ j : Fin n, Real.exp (-δ' j * p.2 j)) (γ.prod γn) :=
        h1.mul_prod h2
      refine h12.congr (ae_of_all _ fun p => ?_)
      dsimp only; rw [← Real.exp_sum, ← Real.exp_add, hdot_e]; simp [Finset.sum_neg_distrib]
    have hint_rhs : Integrable (fun p : ℝ × (Fin n → ℝ) =>
        Real.exp (-(∑ i : Fin (n + 1), δ i * (e.symm p) i)) * f (e.symm p)) (γ.prod γn) :=
      integrable_mul_of_le_one hexp_int (hf.comp e.symm.measurable) (fun _ => hnn _) (fun _ => hb _)
    rw [← hmp.integral_comp e.symm.measurableEmbedding (fun x => f (x - δ)),
      ← hmp.integral_comp e.symm.measurableEmbedding
        (fun x => Real.exp (-(∑ i : Fin (n + 1), δ i * x i)) * f x)]
    change ∫ p : ℝ × (Fin n → ℝ), f (e.symm p - δ) ∂(γ.prod γn) =
      Real.exp (-(∑ i : Fin (n + 1), (δ i) ^ 2) / 2) *
        ∫ p : ℝ × (Fin n → ℝ),
          Real.exp (-(∑ i : Fin (n + 1), δ i * (e.symm p) i)) * f (e.symm p) ∂(γ.prod γn)
    rw [integral_prod _ hint_lhs, integral_prod _ hint_rhs]
    let g_in : ℝ → ℝ := fun y =>
      ∫ z : Fin n → ℝ, Real.exp (-(∑ j : Fin n, δ' j * z j)) * f (e.symm (y, z)) ∂γn
    have hstep1 : ∀ y : ℝ, ∫ z : Fin n → ℝ, f (e.symm (y, z) - δ) ∂γn =
        Real.exp (-(∑ j : Fin n, (δ' j) ^ 2) / 2) * g_in (y - δ₀) := by
      intro y
      simp_rw [hsub_e]
      exact gaussian_pi_shift_integral n δ'
        (hf.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id)))
        (fun z => hnn _) (fun z => hb _)
    simp_rw [hstep1]
    rw [integral_const_mul]
    have hM_eq : ∫ z : Fin n → ℝ, Real.exp (-(∑ j : Fin n, δ' j * z j)) ∂γn =
        Real.exp ((∑ j : Fin n, (δ' j) ^ 2) / 2) := by
      have := gaussian_pi_shift_integral n δ' (f := fun _ => (1 : ℝ)) measurable_const
        (fun _ => by norm_num) (fun _ => le_rfl)
      simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at this
      have h2 := congrArg (fun r => Real.exp ((∑ j : Fin n, (δ' j) ^ 2) / 2) * r) this
      have hz : (∑ j : Fin n, (δ' j) ^ 2) / 2 + -(∑ j : Fin n, (δ' j) ^ 2) / 2 = 0 := by ring
      rw [mul_one, ← mul_assoc, ← Real.exp_add, hz, Real.exp_zero, one_mul] at h2
      exact h2.symm
    let M : ℝ := Real.exp ((∑ j : Fin n, (δ' j) ^ 2) / 2)
    have hMpos : 0 < M := Real.exp_pos _
    have hg_nn : ∀ y : ℝ, 0 ≤ g_in y / M := fun y =>
      div_nonneg (integral_nonneg fun z => mul_nonneg (Real.exp_pos _).le (hnn _)) hMpos.le
    have hg_le : ∀ y : ℝ, g_in y / M ≤ 1 := fun y => by
      refine (div_le_one hMpos).mpr ?_
      change g_in y ≤ Real.exp ((∑ j : Fin n, (δ' j) ^ 2) / 2)
      rw [← hM_eq]
      refine integral_mono_of_nonneg (ae_of_all _ fun z =>
        mul_nonneg (Real.exp_pos _).le (hnn _)) ?_
        (ae_of_all _ fun z => mul_le_of_le_one_right (Real.exp_pos _).le (hb _))
      have h2 : Integrable (fun z : Fin n → ℝ => ∏ j : Fin n, Real.exp (-(δ' j * z j))) γn :=
        integrable_fintype_prod (ν := fun _ : Fin n => γ) fun j => by
          simpa [neg_mul] using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-δ' j)
      exact h2.congr (ae_of_all _ fun z => by dsimp only; rw [← Real.exp_sum,
        Finset.sum_neg_distrib])
    have hg_m : Measurable (fun y : ℝ => g_in y / M) := by
      refine (StronglyMeasurable.integral_prod_right' (f := fun p : ℝ × (Fin n → ℝ) =>
        Real.exp (-(∑ j : Fin n, δ' j * p.2 j)) * f (e.symm p)) ?_).measurable.div
        measurable_const
      refine (Measurable.mul ?_ ?_).stronglyMeasurable
      · exact Real.continuous_exp.measurable.comp
          (Finset.measurable_sum _ fun j _ => measurable_const.mul
            ((measurable_pi_apply j).comp measurable_snd)).neg
      · exact hf.comp e.symm.measurable
    have h1d := stdGaussian_shift_integral δ₀ hg_m hg_nn hg_le
    have hrew1 : ∫ y : ℝ, g_in (y - δ₀) ∂γ = M * ∫ y : ℝ, g_in (y - δ₀) / M ∂γ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp [g_in, mul_div_cancel₀ _ hMpos.ne']
    rw [hrew1, h1d]
    have hrew2 : M * (Real.exp (-δ₀ ^ 2 / 2) *
        ∫ y : ℝ, Real.exp (-δ₀ * y) * (g_in y / M) ∂γ) =
        Real.exp (-δ₀ ^ 2 / 2) * ∫ y : ℝ, Real.exp (-δ₀ * y) * g_in y ∂γ := by
      have : ∫ y : ℝ, Real.exp (-δ₀ * y) * g_in y ∂γ =
          M * ∫ y : ℝ, Real.exp (-δ₀ * y) * (g_in y / M) ∂γ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun y => by
          have := hMpos.ne'; field_simp)
      rw [this]; ring
    have hfix : Real.exp (-(∑ j : Fin n, (δ' j) ^ 2) / 2) *
        (M * (Real.exp (-δ₀ ^ 2 / 2) * ∫ y : ℝ, Real.exp (-δ₀ * y) * (g_in y / M) ∂γ)) =
        Real.exp (-(∑ i : Fin (n + 1), (δ i) ^ 2) / 2) *
          ∫ y : ℝ, ∫ z : Fin n → ℝ,
            Real.exp (-(∑ i : Fin (n + 1), δ i * (e.symm (y, z)) i)) *
              f (e.symm (y, z)) ∂γn ∂γ := by
      rw [hrew2, ← mul_assoc, ← Real.exp_add, add_comm, ← hsq_e]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp_rw [hdot_e, Real.exp_add, mul_assoc]
      rw [integral_const_mul]
    exact hfix

lemma cosh_two_le (u : ℝ) : 2 ≤ Real.exp (-u) + Real.exp u := by
  have h1 : Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : Real.exp u = Real.exp (u / 2) * Real.exp (u / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (-u) = Real.exp (-(u / 2)) * Real.exp (-(u / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsq : 0 ≤ (Real.exp (u / 2) - Real.exp (-(u / 2))) ^ 2 := sq_nonneg _
  nlinarith

def IsGridLinear {m : ℕ} (g : PartGrid m) (h : Paths) : Prop :=
  ∀ (i : Fin m) (u : unitInterval),
    h.val (g.interp i u) =
      (1 - u.val) * h.val (g.pts i.castSucc) + u.val * h.val (g.pts i.succ)

noncomputable def gridEnergy {m : ℕ} (g : PartGrid m) (h : Paths) : ℝ :=
  ∑ i : Fin m, (h.val (g.pts i.succ) - h.val (g.pts i.castSucc)) ^ 2 / g.len i

lemma sum_sq_gridInc {m : ℕ} (g : PartGrid m) (h : Paths) :
    ∑ i : Fin m, (gridInc g h i) ^ 2 = gridEnergy g h := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [gridInc, mul_pow, inv_pow, Real.sq_sqrt (g.len_pos i).le, div_eq_inv_mul]

lemma gridRecon_inc_of_linear {m : ℕ} (g : PartGrid m) {h : Paths} (hh : IsGridLinear g h) :
    gridRecon g (gridInc g h, fun _ => ⟨0, rfl⟩) = h := by
  have hbr : gridBridge g h = fun _ => ⟨0, rfl⟩ := by
    ext i u; simp [gridBridge, hh i u]
  simpa [hbr] using gridRecon_left_inv g h

lemma measurableSet_sup_lt (h : Paths) (r : ℝ) :
    MeasurableSet {w : Paths | ∀ t : unitInterval, |w.val t - h.val t| < r} := by
  have heq : {w : Paths | ∀ t : unitInterval, |w.val t - h.val t| < r} = Metric.ball h r := by
    ext w
    simp only [Metric.mem_ball, Subtype.dist_eq]
    by_cases hr : 0 < r
    · rw [ContinuousMap.dist_lt_iff hr]
      exact forall_congr' fun t => by rw [Real.dist_eq]
    · constructor
      · intro hw; exact absurd (lt_of_le_of_lt (abs_nonneg _) (hw 0)) hr
      · intro hw; exact absurd (lt_of_le_of_lt dist_nonneg hw) hr
  rw [heq]; exact Metric.isOpen_ball.measurableSet

lemma prod_gaussian_bridge_cm_lower {μ : Measure Paths} (hμ : IsWienerLaw μ)
    {m : ℕ} (δ : Fin m → ℝ) {A : Set ((Fin m → ℝ) × (Fin m → Paths))}
    (hAm : MeasurableSet A)
    (hsym : ∀ ξ b, (ξ, b) ∈ A → (-ξ, fun i => negPath (b i)) ∈ A) :
    Real.exp (-(∑ i : Fin m, (δ i) ^ 2) / 2) *
        ((Measure.pi fun _ : Fin m => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin m => bridgeLaw μ)).real A ≤
      ((Measure.pi fun _ : Fin m => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin m => bridgeLaw μ)).real {p | (p.1 - δ, p.2) ∈ A} := by
  have := hμ.1
  have := bridgeLaw_isProb hμ
  let γm : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m => gaussianReal 0 1
  let βm : Measure (Fin m → Paths) := Measure.pi fun _ : Fin m => bridgeLaw μ
  let f : (Fin m → ℝ) × (Fin m → Paths) → ℝ := A.indicator fun _ => (1 : ℝ)
  have hfm : Measurable f := measurable_const.indicator hAm
  have hf_nn : ∀ p, 0 ≤ f p := fun p => Set.indicator_nonneg (fun _ _ => by norm_num) p
  have hf_le : ∀ p, f p ≤ 1 := fun p => Set.indicator_le_self' (fun _ _ => by norm_num) p
  have hAm' : MeasurableSet {p : (Fin m → ℝ) × (Fin m → Paths) | (p.1 - δ, p.2) ∈ A} :=
    ((measurable_fst.sub measurable_const).prodMk measurable_snd) hAm
  have hrhs : (γm.prod βm).real {p | (p.1 - δ, p.2) ∈ A} =
      Real.exp (-(∑ i : Fin m, (δ i) ^ 2) / 2) *
        ∫ p : (Fin m → ℝ) × (Fin m → Paths),
          Real.exp (-(∑ i : Fin m, δ i * p.1 i)) * f p ∂(γm.prod βm) := by
    rw [← integral_indicator_one hAm']
    have hint1 : Integrable (fun p : (Fin m → ℝ) × (Fin m → Paths) => f (p.1 - δ, p.2))
        (γm.prod βm) :=
      Integrable.of_bound ((measurable_const.indicator hAm').aestronglyMeasurable) 1
        (ae_of_all _ fun p => by rw [Real.norm_of_nonneg (hf_nn _)]; exact hf_le _)
    have hexp : Integrable (fun p : (Fin m → ℝ) × (Fin m → Paths) =>
        Real.exp (-(∑ i : Fin m, δ i * p.1 i))) (γm.prod βm) := by
      have h1 : Integrable (fun ξ : Fin m → ℝ => ∏ i : Fin m, Real.exp (-(δ i * ξ i))) γm :=
        integrable_fintype_prod (ν := fun _ : Fin m => gaussianReal 0 1) fun i => by
          simpa [neg_mul] using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-δ i)
      exact (h1.comp_fst βm).congr (ae_of_all _ fun p => by
        change (∏ i : Fin m, Real.exp (-(δ i * p.1 i))) = Real.exp (-(∑ i : Fin m, δ i * p.1 i))
        rw [← Real.exp_sum, Finset.sum_neg_distrib])
    have hint2 : Integrable (fun p : (Fin m → ℝ) × (Fin m → Paths) =>
        Real.exp (-(∑ i : Fin m, δ i * p.1 i)) * f p) (γm.prod βm) :=
      integrable_mul_of_le_one hexp hfm hf_nn hf_le
    change ∫ p : (Fin m → ℝ) × (Fin m → Paths), f (p.1 - δ, p.2) ∂(γm.prod βm) = _
    rw [integral_prod_symm _ hint1, integral_prod_symm _ hint2]
    have hslice : ∀ b : Fin m → Paths, ∫ ξ : Fin m → ℝ, f (ξ - δ, b) ∂γm =
        Real.exp (-(∑ i : Fin m, (δ i) ^ 2) / 2) *
          ∫ ξ : Fin m → ℝ, Real.exp (-(∑ i : Fin m, δ i * ξ i)) * f (ξ, b) ∂γm :=
      fun b => gaussian_pi_shift_integral m δ
        (hfm.comp (measurable_id.prodMk measurable_const))
        (fun ξ => hf_nn _) (fun ξ => hf_le _)
    simp_rw [hslice]
    rw [integral_const_mul]
  rw [hrhs]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  let inv : (Fin m → ℝ) × (Fin m → Paths) → (Fin m → ℝ) × (Fin m → Paths) :=
    fun p => (-p.1, fun i => negPath (p.2 i))
  have hinvm : Measurable inv :=
    measurable_fst.neg.prodMk (measurable_pi_lambda _ fun i =>
      (measurable_negPath).comp
        ((measurable_pi_apply i).comp measurable_snd))
  have hmp_γ : MeasurePreserving (fun (ξ : Fin m → ℝ) (i : Fin m) => -(ξ i)) γm γm :=
    MeasureTheory.measurePreserving_pi _ _ fun _ =>
      ⟨measurable_neg, by simpa using (gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0)))⟩
  have hmp_β : MeasurePreserving (fun (b : Fin m → Paths) (i : Fin m) => negPath (b i)) βm βm :=
    MeasureTheory.measurePreserving_pi _ _ fun _ =>
      ⟨measurable_negPath, bridgeLaw_map_neg hμ⟩
  have hmp_inv : (γm.prod βm).map inv = γm.prod βm :=
    (hmp_γ.prod hmp_β).map_eq
  have hf_inv : ∀ p, f (inv p) = f p := fun p => by
    by_cases hp : p ∈ A
    · have hp' : inv p ∈ A := hsym p.1 p.2 hp
      simp [f, Set.indicator_of_mem hp, Set.indicator_of_mem hp']
    · have hp' : inv p ∉ A := fun h => hp (by
        have := hsym (-p.1) (fun i => negPath (p.2 i)) h
        simpa [negPath_invol] using this)
      simp [f, Set.indicator_of_notMem hp, Set.indicator_of_notMem hp']
  let g1 : (Fin m → ℝ) × (Fin m → Paths) → ℝ :=
    fun p => Real.exp (-(∑ i : Fin m, δ i * p.1 i)) * f p
  let g2 : (Fin m → ℝ) × (Fin m → Paths) → ℝ :=
    fun p => Real.exp (∑ i : Fin m, δ i * p.1 i) * f p
  have hg_eq : ∫ p, g2 p ∂(γm.prod βm) = ∫ p, g1 p ∂(γm.prod βm) := by
    conv_rhs => rw [← hmp_inv]
    have hg1m : Measurable g1 := (Real.continuous_exp.measurable.comp
      (Finset.measurable_sum _ fun i _ => measurable_const.mul
        ((measurable_pi_apply i).comp measurable_fst)).neg).mul hfm
    rw [integral_map hinvm.aemeasurable hg1m.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    change Real.exp (∑ i : Fin m, δ i * p.1 i) * f p = Real.exp (-(∑ i : Fin m,
      δ i * (-(p.1 i)))) * f (inv p)
    simp [hf_inv p, Finset.sum_neg_distrib]
  have hint_g1 : Integrable g1 (γm.prod βm) := by
    have h1 : Integrable (fun ξ : Fin m → ℝ => ∏ i : Fin m, Real.exp (-(δ i * ξ i))) γm :=
      integrable_fintype_prod (ν := fun _ : Fin m => gaussianReal 0 1) fun i => by
        simpa [neg_mul] using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-δ i)
    have he : Integrable (fun p : (Fin m → ℝ) × (Fin m → Paths) =>
        Real.exp (-(∑ i : Fin m, δ i * p.1 i))) (γm.prod βm) :=
      (h1.comp_fst βm).congr (ae_of_all _ fun p => by
        change (∏ i : Fin m, Real.exp (-(δ i * p.1 i))) = Real.exp (-(∑ i : Fin m, δ i * p.1 i))
        rw [← Real.exp_sum, Finset.sum_neg_distrib])
    exact integrable_mul_of_le_one he hfm hf_nn hf_le
  have hint_g2 : Integrable g2 (γm.prod βm) := by
    have h1 : Integrable (fun ξ : Fin m → ℝ => ∏ i : Fin m, Real.exp (δ i * ξ i)) γm :=
      integrable_fintype_prod (ν := fun _ : Fin m => gaussianReal 0 1) fun i => by
        simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (δ i)
    have he : Integrable (fun p : (Fin m → ℝ) × (Fin m → Paths) =>
        Real.exp (∑ i : Fin m, δ i * p.1 i)) (γm.prod βm) :=
      (h1.comp_fst βm).congr (ae_of_all _ fun p => by
        change (∏ i : Fin m, Real.exp (δ i * p.1 i)) = Real.exp (∑ i : Fin m, δ i * p.1 i)
        rw [← Real.exp_sum])
    exact integrable_mul_of_le_one he hfm hf_nn hf_le
  have hsum_ge : 2 * (γm.prod βm).real A ≤ ∫ p, (g1 p + g2 p) ∂(γm.prod βm) := by
    rw [← integral_indicator_one hAm, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun p => mul_nonneg (by norm_num) (hf_nn p))
      (hint_g1.add hint_g2) (ae_of_all _ fun p => ?_)

    have hc := cosh_two_le (∑ i : Fin m, δ i * p.1 i)
    have hnn := hf_nn p
    change 2 * f p ≤ g1 p + g2 p
    simp only [g1, g2]; nlinarith
  rw [integral_add hint_g1 hint_g2, hg_eq] at hsum_ge
  change (γm.prod βm).real A ≤ ∫ p, g1 p ∂(γm.prod βm)
  linarith

lemma wiener_cm_lower {μ : Measure Paths} (hμ : IsWienerLaw μ)
    {m : ℕ} (g : PartGrid m) {h : Paths} (hh : IsGridLinear g h) (r : ℝ) :
    Real.exp (-(gridEnergy g h) / 2) *
        μ.real {w : Paths | ∀ t : unitInterval, |w.val t| < r} ≤
      μ.real {w : Paths | ∀ t : unitInterval, |w.val t - h.val t| < r} := by
  have hrec := wiener_grid_eq_map hμ g
  have hrm := measurable_gridRecon g
  let S0 : Set Paths := {w | ∀ t : unitInterval, |w.val t| < r}
  let Sh : Set Paths := {w | ∀ t : unitInterval, |w.val t - h.val t| < r}
  have hS0 : MeasurableSet S0 := by
    simpa [S0] using measurableSet_sup_lt (⟨0, rfl⟩ : Paths) r
  have hSh : MeasurableSet Sh := measurableSet_sup_lt h r
  let A : Set ((Fin m → ℝ) × (Fin m → Paths)) := gridRecon g ⁻¹' S0
  have hpre : gridRecon g ⁻¹' Sh = {p | (p.1 - gridInc g h, p.2) ∈ A} := by
    ext p
    change (∀ t : unitInterval, |(gridRecon g p).val t - h.val t| < r) ↔
      (∀ t : unitInterval, |(gridRecon g (p.1 - gridInc g h, p.2)).val t| < r)
    refine forall_congr' fun t => ?_
    rw [gridRecon_sub_inc, gridRecon_inc_of_linear g hh]
  have hsym : ∀ ξ b, (ξ, b) ∈ A → (-ξ, fun i => negPath (b i)) ∈ A := by
    intro ξ b hA t
    change |(gridRecon g (-ξ, fun i => negPath (b i))).val t| < r
    rw [gridRecon_neg]
    change |-(gridRecon g (ξ, b)).val t| < r
    rw [abs_neg]; exact hA t
  conv_lhs => rw [← hrec]
  conv_rhs => rw [← hrec]
  rw [measureReal_map_apply hrm hS0, measureReal_map_apply hrm hSh, hpre, ← sum_sq_gridInc]
  exact prod_gaussian_bridge_cm_lower hμ (gridInc g h)
    (hrm hS0) hsym

lemma bridge_cm_lower {μ : Measure Paths} (hμ : IsWienerLaw μ)
    {m : ℕ} (g : PartGrid m) {h : Paths} (hh : IsGridLinear g h) (hh1 : h.val 1 = 0) (r : ℝ) :
    Real.exp (-(gridEnergy g h) / 2) *
        (bridgeLaw μ).real {b : Paths | ∀ t : unitInterval, |b.val t| < r} ≤
      (bridgeLaw μ).real {b : Paths | ∀ t : unitInterval, |b.val t - h.val t| < r} := by
  have hrec := wiener_grid_eq_map hμ g
  have hrm := measurable_gridRecon g
  have hbm := measurable_bridgeMap
  let S0 : Set Paths := {b | ∀ t : unitInterval, |b.val t| < r}
  let Sh : Set Paths := {b | ∀ t : unitInterval, |b.val t - h.val t| < r}
  have hS0 : MeasurableSet S0 := by
    simpa [S0] using measurableSet_sup_lt (⟨0, rfl⟩ : Paths) r
  have hSh : MeasurableSet Sh := measurableSet_sup_lt h r
  let A : Set ((Fin m → ℝ) × (Fin m → Paths)) := (bridgeMap ∘ gridRecon g) ⁻¹' S0
  have hpre : (bridgeMap ∘ gridRecon g) ⁻¹' Sh = {p | (p.1 - gridInc g h, p.2) ∈ A} := by
    ext p
    refine forall_congr' fun t => ?_
    have heq : (bridgeMap (gridRecon g (p.1 - gridInc g h, p.2))).val t =
        (bridgeMap (gridRecon g p)).val t - h.val t := by
      change (gridRecon g (p.1 - gridInc g h, p.2)).val t -
          t.val * (gridRecon g (p.1 - gridInc g h, p.2)).val 1 =
        ((gridRecon g p).val t - t.val * (gridRecon g p).val 1) - h.val t
      rw [gridRecon_sub_inc, gridRecon_sub_inc, gridRecon_inc_of_linear g hh, hh1]
      ring
    change |(bridgeMap (gridRecon g p)).val t - h.val t| < r ↔
      |(bridgeMap (gridRecon g (p.1 - gridInc g h, p.2))).val t| < r
    rw [heq]
  have hsym : ∀ ξ b, (ξ, b) ∈ A → (-ξ, fun i => negPath (b i)) ∈ A := by
    intro ξ b hA t
    change |(bridgeMap (gridRecon g (-ξ, fun i => negPath (b i)))).val t| < r
    rw [gridRecon_neg, bridgeMap_neg]
    change |-(bridgeMap (gridRecon g (ξ, b))).val t| < r
    rw [abs_neg]; exact hA t
  unfold bridgeLaw
  rw [measureReal_map_apply hbm hS0, measureReal_map_apply hbm hSh]
  conv_lhs => rw [← hrec]
  conv_rhs => rw [← hrec]
  rw [measureReal_map_apply hrm (hbm hS0), measureReal_map_apply hrm (hbm hSh)]
  change Real.exp (-(gridEnergy g h) / 2) * ((Measure.pi fun _ : Fin m =>
    gaussianReal 0 1).prod (Measure.pi fun _ : Fin m =>
    bridgeLaw μ)).real A ≤ ((Measure.pi fun _ : Fin m =>
    gaussianReal 0 1).prod (Measure.pi fun _ : Fin m =>
    bridgeLaw μ)).real ((bridgeMap ∘ gridRecon g) ⁻¹' Sh)
  rw [hpre, ← sum_sq_gridInc]
  exact prod_gaussian_bridge_cm_lower hμ (gridInc g h)
    ((hbm.comp hrm) hS0) hsym

lemma stdGaussian_drift_lower (δ K : ℝ) {S : Set ℝ} (hSm : MeasurableSet S)
    (hbound : ∀ x ∈ S, δ * x ≤ K) :
    Real.exp (-K - δ ^ 2 / 2) * (gaussianReal 0 1).real S ≤
      (gaussianReal 0 1).real {x : ℝ | x - δ ∈ S} := by
  let f : ℝ → ℝ := S.indicator fun _ => (1 : ℝ)
  have hfm : Measurable f := measurable_const.indicator hSm
  have hSm' : MeasurableSet {x : ℝ | x - δ ∈ S} := (measurable_id.sub measurable_const) hSm
  have h1 := stdGaussian_shift_integral δ hfm
    (fun x => Set.indicator_nonneg (fun _ _ => by norm_num) x)
    (fun x => Set.indicator_le_self' (fun _ _ => by norm_num) x)
  have hrhs : (gaussianReal 0 1).real {x : ℝ | x - δ ∈ S} =
      ∫ x : ℝ, f (x - δ) ∂(gaussianReal 0 1) := (integral_indicator_one hSm').symm
  have hlhs : (gaussianReal 0 1).real S = ∫ x : ℝ, f x ∂(gaussianReal 0 1) :=
    (integral_indicator_one hSm).symm
  rw [hrhs, h1, hlhs,
    show Real.exp (-K - δ ^ 2 / 2) = Real.exp (-δ ^ 2 / 2) * Real.exp (-K) from by
      rw [← Real.exp_add]; congr 1; ring,
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [← integral_const_mul]
  have hexp : Integrable (fun x : ℝ => Real.exp (-δ * x)) (gaussianReal 0 1) := by
    simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-δ)
  refine integral_mono_of_nonneg
    (ae_of_all _ fun x => mul_nonneg (Real.exp_pos _).le
      (Set.indicator_nonneg (fun _ _ => by norm_num) x))
    (integrable_mul_of_le_one hexp hfm
      (fun x => Set.indicator_nonneg (fun _ _ => by norm_num) x)
      (fun x => Set.indicator_le_self' (fun _ _ => by norm_num) x))
    (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ S
  · simp only [f, Set.indicator_of_mem hx, mul_one]
    exact Real.exp_le_exp.mpr (by linarith [hbound x hx])
  · simp [f, Set.indicator_of_notMem hx]

lemma chisq_mgf_single :
    ∫ x : ℝ, Real.exp ((12 / 25 : ℝ) * x ^ 2) ∂(gaussianReal 0 1) = 5 ∧
      Integrable (fun x : ℝ => Real.exp ((12 / 25 : ℝ) * x ^ 2)) (gaussianReal 0 1) := by
  have hpdf : ∀ x : ℝ, stdPhi x * Real.exp ((12 / 25 : ℝ) * x ^ 2) =
      5 * gaussianPDFReal 0 25 x := by
    intro x
    rw [stdPhi_eq, gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_ofNat]
    have hsr : Real.sqrt (2 * Real.pi * 25) = 5 * Real.sqrt (2 * Real.pi) := by
      rw [mul_comm (2 * Real.pi) 25, Real.sqrt_mul (by norm_num),
        show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsr, mul_inv, mul_assoc, ← Real.exp_add]
    have hex : -x ^ 2 / 2 + 12 / 25 * x ^ 2 = -x ^ 2 / (2 * 25) := by ring
    rw [hex]; ring
  have h1 : ∫ x : ℝ, gaussianPDFReal 0 25 x = 1 := by
    have := integral_gaussianReal_eq_integral_smul (μ := 0) (v := 25)
      (f := fun _ : ℝ => (1 : ℝ)) (by norm_num)
    simpa using this.symm
  have hval : ∫ x : ℝ, Real.exp ((12 / 25 : ℝ) * x ^ 2) ∂(gaussianReal 0 1) = 5 := by
    rw [integral_stdGaussian]
    simp_rw [hpdf]
    rw [integral_const_mul, h1, mul_one]
  refine ⟨hval, ?_⟩
  have hnorm : ∫ x : ℝ, (5 : ℝ)⁻¹ * Real.exp ((12 / 25 : ℝ) * x ^ 2) ∂(gaussianReal 0 1) = 1 := by
    rw [integral_const_mul, hval, inv_mul_cancel₀ (by norm_num)]
  have hi := integrable_of_integral_eq_one hnorm
  simpa using hi.const_mul (5 : ℝ)

lemma chisq_tail (m : ℕ) (u : ℝ) :
    (Measure.pi fun _ : Fin m => gaussianReal 0 1).real
        {ξ : Fin m → ℝ | u < ∑ i : Fin m, (ξ i) ^ 2} ≤
      Real.exp (-(12 / 25 : ℝ) * u) * (5 : ℝ) ^ m := by
  let γm : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m => gaussianReal 0 1
  have hprod_eq : ∀ ξ : Fin m → ℝ,
      Real.exp ((12 / 25 : ℝ) * ∑ i : Fin m, (ξ i) ^ 2) =
        ∏ i : Fin m, Real.exp ((12 / 25 : ℝ) * (ξ i) ^ 2) := fun ξ => by
    rw [← Real.exp_sum, Finset.mul_sum]
  have hint : Integrable (fun ξ : Fin m → ℝ =>
      Real.exp ((12 / 25 : ℝ) * ∑ i : Fin m, (ξ i) ^ 2)) γm :=
    (integrable_fintype_prod fun _ => chisq_mgf_single.2).congr
      (ae_of_all _ fun ξ => (hprod_eq ξ).symm)
  have hmgf : ∫ ξ : Fin m → ℝ, Real.exp ((12 / 25 : ℝ) * ∑ i : Fin m, (ξ i) ^ 2) ∂γm =
      (5 : ℝ) ^ m := by
    simp_rw [hprod_eq]
    have hp := MeasureTheory.integral_fintype_prod_eq_prod
      (μ := fun _ : Fin m => gaussianReal 0 1)
      (f := fun (_ : Fin m) (x : ℝ) => Real.exp ((12 / 25 : ℝ) * x ^ 2))
    change ∫ ξ : Fin m → ℝ, ∏ i : Fin m, Real.exp ((12 / 25 : ℝ) * (ξ i) ^ 2) ∂γm = _
    rw [hp]
    simp [chisq_mgf_single.1]
  have hsub : {ξ : Fin m → ℝ | u < ∑ i : Fin m, (ξ i) ^ 2} ⊆
      {ξ | Real.exp ((12 / 25 : ℝ) * u) ≤
        Real.exp ((12 / 25 : ℝ) * ∑ i : Fin m, (ξ i) ^ 2)} :=
    fun ξ (hξ : u < _) => Real.exp_le_exp.mpr (by linarith)
  have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le)
    hint (Real.exp ((12 / 25 : ℝ) * u))
  rw [hmgf] at hmark
  refine (measureReal_mono hsub).trans ?_
  have h3 := mul_le_mul_of_nonneg_left hmark (Real.exp_pos (-(12 / 25 : ℝ) * u)).le
  rw [← mul_assoc, ← Real.exp_add] at h3
  have hz : -(12 / 25 : ℝ) * u + (12 / 25 : ℝ) * u = 0 := by ring
  rwa [hz, Real.exp_zero, one_mul] at h3

lemma wiener_pos_sup_tail {μ : Measure Paths} (hμ : IsWienerLaw μ) {Λ : ℝ} (hΛ : 0 < Λ) :
    μ.real {w : Paths | ∃ t : unitInterval, Λ < w.val t} ≤ 2 * Real.exp (-Λ ^ 2 / 2) := by
  have := hμ.1
  let A : ℕ → Set Paths := fun n =>
    {w | ∃ k : Fin (2 ^ n + 1), Λ < w.val ((unifGrid (2 ^ n) (by positivity)).pts k)}
  have hA_bound : ∀ n : ℕ, μ.real (A n) ≤ 2 * Real.exp (-Λ ^ 2 / 2) := by
    intro n
    let M : ℕ := 2 ^ n
    have hM : 0 < M := by positivity
    let g : PartGrid M := unifGrid M hM
    let F : Fin (M + 1) → Set Paths := fun k =>
      {w | (∀ j : Fin (M + 1), j < k → w.val (g.pts j) ≤ Λ) ∧ Λ < w.val (g.pts k)}
    let G : Fin (M + 1) → Set Paths := fun k =>
      F k ∩ {w | 0 ≤ w.val 1 - w.val (g.pts k)}
    have hFm : ∀ k, MeasurableSet (F k) := fun k => by
      have h1 : {w : Paths | ∀ j : Fin (M + 1), j < k → w.val (g.pts j) ≤ Λ} =
          ⋂ j : Fin (M + 1), ⋂ (_ : j < k), {w | w.val (g.pts j) ≤ Λ} := by ext w; simp
      change MeasurableSet ({w : Paths | ∀ j : Fin (M + 1), j < k → w.val (g.pts j) ≤ Λ} ∩
        {w : Paths | Λ < w.val (g.pts k)})
      rw [h1]
      exact (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        (measurable_paths_eval (g.pts j)) measurableSet_Iic).inter
        ((measurable_paths_eval (g.pts k)) measurableSet_Ioi)
    have hGm : ∀ k, MeasurableSet (G k) := fun k =>
      (hFm k).inter (((measurable_paths_eval 1).sub (measurable_paths_eval _)) measurableSet_Ici)
    have hFdisj : Pairwise (fun k₁ k₂ => Disjoint (F k₁) (F k₂)) := by
      intro k₁ k₂ hne
      refine Set.disjoint_left.mpr fun w hw₁ hw₂ => ?_
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [hw₂.1 k₁ hlt, hw₁.2]
      · linarith [hw₁.1 k₂ hgt, hw₂.2]
    have hGdisj : Pairwise (fun k₁ k₂ => Disjoint (G k₁) (G k₂)) :=
      fun k₁ k₂ hne => (hFdisj hne).mono Set.inter_subset_left Set.inter_subset_left
    have hA_eq : A n = ⋃ k : Fin (M + 1), F k := by
      ext w
      simp only [A, Set.mem_iUnion]
      constructor
      · rintro ⟨k, hk⟩
        classical
        have hex : ∃ m : ℕ, ∃ hm : m < M + 1, Λ < w.val (g.pts ⟨m, hm⟩) := ⟨k.val, k.isLt, hk⟩
        let m₀ := Nat.find hex
        obtain ⟨hm₀, hlt₀⟩ := Nat.find_spec hex
        refine ⟨⟨m₀, hm₀⟩, fun j hj => ?_, hlt₀⟩
        by_contra hnj
        exact Nat.find_min hex hj ⟨j.isLt, lt_of_not_ge hnj⟩
      · rintro ⟨k, _, hk⟩; exact ⟨k, hk⟩
    have hG_sub : (⋃ k : Fin (M + 1), G k) ⊆ {w : Paths | Λ < w.val 1} := by
      intro w hw
      simp only [Set.mem_iUnion] at hw
      obtain ⟨k, hFk, hinc⟩ := hw
      have h1 : Λ < w.val (g.pts k) := hFk.2
      have h2 : 0 ≤ w.val 1 - w.val (g.pts k) := hinc
      change Λ < w.val 1; linarith
    have hGF : ∀ k : Fin (M + 1), (1 / 2 : ℝ) * μ.real (F k) ≤ μ.real (G k) := by
      intro k
      by_cases hk0 : k = 0
      · subst hk0
        have hemp : F 0 = ∅ := by
          ext w; simp only [F, Set.mem_empty_iff_false, iff_false]
          rintro ⟨_, h⟩; rw [g.h0, w.2] at h; linarith
        simp [G, hemp]
      · by_cases hkM : k = Fin.last M
        · subst hkM
          have heq : G (Fin.last M) = F (Fin.last M) := by
            ext w; refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
            change 0 ≤ w.val 1 - w.val (g.pts (Fin.last M))
            rw [g.hlast, sub_self]
          rw [heq]; linarith [measureReal_nonneg (μ := μ) (s := F (Fin.last M))]
        · have hk_pos : 0 < (g.pts k).val := by
            have := g.hmono (Fin.pos_of_ne_zero hk0); rwa [g.h0] at this
          have hk_lt1 : (g.pts k).val < 1 := by
            have : k < Fin.last M := lt_of_le_of_ne (Fin.le_last k) hkM
            have := g.hmono this; rwa [g.hlast] at this
          have hinc_law := (wiener_grid_hasLaw
            hμ g)
          let γM : Measure (Fin M → ℝ) := Measure.pi fun _ : Fin M => gaussianReal 0 1
          have hmap_inc : μ.map (gridInc g) = γM := by
            have h1 := hinc_law.map_eq
            have hfst : ((Measure.pi fun _ : Fin M => gaussianReal 0 1).prod
                (Measure.pi fun _ : Fin M => bridgeLaw μ)).map Prod.fst = γM := by
              have := bridgeLaw_isProb hμ
              simp [γM]
            rw [← h1, Measure.map_map measurable_fst (measurable_gridIncBridge g)] at hfst
            exact hfst
          let sL : Finset (Fin M) := Finset.univ.filter fun i => i.val < k.val
          let sR : Finset (Fin M) := Finset.univ.filter fun i => k.val ≤ i.val
          have hdisj : Disjoint sL sR := by
            refine Finset.disjoint_left.mpr fun i h1 h2 => ?_
            simp only [sL, sR, Finset.mem_filter] at h1 h2; omega
          have hind_coord : iIndepFun (fun (i : Fin M) (ξ : Fin M → ℝ) => ξ i) γM :=
            iIndepFun_pi fun _ => aemeasurable_id
          have hind_LR := hind_coord.indepFun_finset sL sR hdisj fun _ => measurable_pi_apply _
          let sumL : (sL → ℝ) → (Fin (M + 1) → ℝ) := fun x j =>
            ∑ i : sL, if i.1.val < j.val then Real.sqrt (g.len i.1) * x i else 0
          let sumR : (sR → ℝ) → ℝ := fun y => ∑ i : sR, Real.sqrt (g.len i.1) * y i
          let SL : Set (sL → ℝ) :=
            {x | (∀ j : Fin (M + 1), j < k → sumL x j ≤ Λ) ∧ Λ < sumL x k}
          let SR : Set (sR → ℝ) := {y | 0 ≤ sumR y}
          have hsumLm : ∀ j : Fin (M + 1), Measurable (fun x : sL → ℝ => sumL x j) :=
            fun j => Finset.measurable_sum _ fun i _ => by
              by_cases h : i.1.val < j.val
              · simp only [if_pos h]; exact measurable_const.mul (measurable_pi_apply i)
              · simp only [if_neg h]; exact measurable_const
          have hSLm : MeasurableSet SL := by
            have heqL : {x : sL → ℝ | ∀ j : Fin (M + 1), j < k → sumL x j ≤ Λ} =
                ⋂ j : Fin (M + 1), ⋂ (_ : j < k), {x | sumL x j ≤ Λ} := by ext x; simp
            change MeasurableSet ({x : sL → ℝ | ∀ j : Fin (M + 1), j < k → sumL x j ≤ Λ} ∩
              {x : sL → ℝ | Λ < sumL x k})
            rw [heqL]
            exact (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
              (hsumLm j) measurableSet_Iic).inter ((hsumLm k) measurableSet_Ioi)
          have hSRm : MeasurableSet SR :=
            (Finset.measurable_sum _ fun i _ =>
              measurable_const.mul (measurable_pi_apply i)) measurableSet_Ici
          have hpts_eq : ∀ (w : Paths) (j : Fin (M + 1)),
              w.val (g.pts j) = ∑ i : Fin M,
                if i.val < j.val then Real.sqrt (g.len i) * gridInc g w i else 0 := by
            intro w j
            have := gridRecon_pts g (gridInc g w) (gridBridge g w) j
            rwa [gridRecon_left_inv] at this
          have hF_pre : F k = gridInc g ⁻¹' ((fun ξ (i : sL) => ξ i.1) ⁻¹' SL) := by
            ext w
            have hsum_eq : ∀ j : Fin (M + 1), j ≤ k →
                w.val (g.pts j) = sumL (fun i : sL => gridInc g w i.1) j := by
              intro j hjk
              rw [hpts_eq w j]
              simp only [sumL]
              rw [Finset.sum_coe_sort sL
                (fun i => if i.val < j.val then Real.sqrt (g.len i) * gridInc g w i else 0)]
              symm
              refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
              simp only [sL, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              have : ¬ i.val < j.val := by have : j.val ≤ k.val := hjk; omega
              rw [if_neg this]
            change ((∀ j < k, w.val (g.pts j) ≤ Λ) ∧ Λ < w.val (g.pts k)) ↔
              ((∀ j < k, sumL (fun i : sL => gridInc g w i.1) j ≤ Λ) ∧
                Λ < sumL (fun i : sL => gridInc g w i.1) k)
            rw [← hsum_eq k le_rfl]
            exact and_congr_left' (forall_congr' fun j =>
              imp_congr_right fun hj => by rw [hsum_eq j hj.le])
          have hR_pre : {w : Paths | 0 ≤ w.val 1 - w.val (g.pts k)} =
              gridInc g ⁻¹' ((fun ξ (i : sR) => ξ i.1) ⁻¹' SR) := by
            ext w
            have hdiff : w.val 1 - w.val (g.pts k) = sumR (fun i : sR => gridInc g w i.1) := by
              rw [← g.hlast, hpts_eq w (Fin.last M), hpts_eq w k, ← Finset.sum_sub_distrib]
              simp only [sumR]
              rw [Finset.sum_coe_sort sR (fun i => Real.sqrt (g.len i) * gridInc g w i)]
              have hterm : ∀ i : Fin M,
                  (if i.val < (Fin.last M).val then Real.sqrt (g.len i) * gridInc g w i else 0) -
                    (if i.val < k.val then Real.sqrt (g.len i) * gridInc g w i else 0) =
                  if k.val ≤ i.val then Real.sqrt (g.len i) * gridInc g w i else 0 := by
                intro i
                have hil : i.val < (Fin.last M).val := i.isLt
                rw [if_pos hil]
                by_cases h : i.val < k.val
                · rw [if_pos h, if_neg (by omega), sub_self]
                · rw [if_neg h, if_pos (by omega), sub_zero]
              simp_rw [hterm, sR, Finset.sum_filter]
            change 0 ≤ w.val 1 - w.val (g.pts k) ↔ 0 ≤ sumR (fun i : sR => gridInc g w i.1)
            rw [hdiff]
          have hinc_m : Measurable (gridInc g) := measurable_gridInc g
          have hpL : Measurable (fun (ξ : Fin M → ℝ) (i : sL) => ξ i.1) :=
            measurable_pi_lambda _ fun i => measurable_pi_apply i.1
          have hpR : Measurable (fun (ξ : Fin M → ℝ) (i : sR) => ξ i.1) :=
            measurable_pi_lambda _ fun i => measurable_pi_apply i.1
          have hG_eq : μ.real (G k) = μ.real (F k) *
              μ.real {w : Paths | 0 ≤ w.val 1 - w.val (g.pts k)} := by
            change μ.real (F k ∩ {w | 0 ≤ w.val 1 - w.val (g.pts k)}) = _
            rw [hF_pre, hR_pre, ← Set.preimage_inter,
              ← measureReal_map_apply hinc_m ((hpL hSLm).inter (hpR hSRm)),
              ← measureReal_map_apply hinc_m (hpL hSLm),
              ← measureReal_map_apply hinc_m (hpR hSRm), hmap_inc]
            simp only [Measure.real, hind_LR.measure_inter_preimage_eq_mul _ _ hSLm hSRm,
              ENNReal.toReal_mul]
          have hhalf : (1 / 2 : ℝ) ≤ μ.real {w : Paths | 0 ≤ w.val 1 - w.val (g.pts k)} := by
            have hneg := wiener_map_neg hμ
            have hnm := measurable_negPath
            let Sp : Set Paths := {w | 0 ≤ w.val 1 - w.val (g.pts k)}
            let Sn : Set Paths := {w | w.val 1 - w.val (g.pts k) ≤ 0}
            have hSpm : MeasurableSet Sp :=
              ((measurable_paths_eval 1).sub (measurable_paths_eval _)) measurableSet_Ici
            have hSnm : MeasurableSet Sn :=
              ((measurable_paths_eval 1).sub (measurable_paths_eval _)) measurableSet_Iic
            have hsym : μ.real Sn = μ.real Sp := by
              conv_rhs => rw [← hneg]
              rw [measureReal_map_apply hnm hSpm]
              congr 1; ext w
              change w.val 1 - w.val (g.pts k) ≤ 0 ↔ 0 ≤ -(w.val 1) - -(w.val (g.pts k))
              constructor <;> intro h <;> linarith
            have huniv : Set.univ ⊆ Sp ∪ Sn := fun w _ => le_total 0 (w.val 1 - w.val (g.pts k))
            have h1 : (1 : ℝ) ≤ μ.real Sp + μ.real Sn := by
              calc (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
                _ ≤ μ.real (Sp ∪ Sn) := measureReal_mono huniv
                _ ≤ μ.real Sp + μ.real Sn := measureReal_union_le Sp Sn
            change (1 / 2 : ℝ) ≤ μ.real Sp
            linarith
          rw [hG_eq, mul_comm (μ.real (F k))]
          exact mul_le_mul_of_nonneg_right hhalf (measureReal_nonneg (μ := μ) (s := F k))
    have hsum_le : (1 / 2 : ℝ) * μ.real (A n) ≤ μ.real {w : Paths | Λ < w.val 1} := by
      rw [hA_eq, measureReal_iUnion_fintype hFdisj hFm, Finset.mul_sum]
      calc ∑ k : Fin (M + 1), (1 / 2 : ℝ) * μ.real (F k)
          ≤ ∑ k : Fin (M + 1), μ.real (G k) := Finset.sum_le_sum fun k _ => hGF k
        _ = μ.real (⋃ k : Fin (M + 1), G k) := (measureReal_iUnion_fintype hGdisj hGm).symm
        _ ≤ μ.real {w : Paths | Λ < w.val 1} := measureReal_mono hG_sub
    have htail1 : μ.real {w : Paths | Λ < w.val 1} ≤ Real.exp (-Λ ^ 2 / 2) := by
      have hl := wiener_inc_hasLaw hμ (show (0 : unitInterval) < 1 from
        by change (0 : ℝ) < 1; norm_num)
      have heq : μ.real {w : Paths | Λ < w.val 1} = (gaussianReal 0 1).real {x : ℝ | Λ < x} := by
        have hfm1 : Measurable (fun w : Paths =>
            (Real.sqrt ((1 : unitInterval).val - (0 : unitInterval).val))⁻¹ * (w.val 1 -
              w.val 0)) :=
          measurable_const.mul ((measurable_paths_eval 1).sub (measurable_paths_eval 0))
        change μ.real {w | Λ < w.val 1} = (gaussianReal 0 1).real (Set.Ioi Λ)
        rw [← hl.map_eq, measureReal_map_apply hfm1 measurableSet_Ioi]
        congr 1; ext w
        change Λ < w.val 1 ↔ Λ < (Real.sqrt ((1 : ℝ) - 0))⁻¹ * (w.val 1 - w.val 0)
        simp [w.2]
      rw [heq]; exact stdGaussian_pos_tail hΛ.le
    linarith
  have hmono : Monotone A := by
    intro n₁ n₂ hle w ⟨k, hk⟩
    let k' : Fin (2 ^ n₂ + 1) := ⟨k.val * 2 ^ (n₂ - n₁), by
      have h1 : k.val ≤ 2 ^ n₁ := Nat.le_of_lt_succ k.isLt
      have h2 : k.val * 2 ^ (n₂ - n₁) ≤ 2 ^ n₁ * 2 ^ (n₂ - n₁) := Nat.mul_le_mul_right _ h1
      rw [← pow_add, Nat.add_sub_of_le hle] at h2
      exact Nat.lt_succ_of_le h2⟩
    refine ⟨k', ?_⟩
    have hpt : (unifGrid (2 ^ n₂) (by positivity)).pts k' =
        (unifGrid (2 ^ n₁) (by positivity)).pts k := by
      ext
      change ((k.val * 2 ^ (n₂ - n₁) : ℕ) : ℝ) / ((2 ^ n₂ : ℕ) : ℝ) =
        (k.val : ℝ) / ((2 ^ n₁ : ℕ) : ℝ)
      push_cast
      have hpow : (2 : ℝ) ^ n₂ = (2 : ℝ) ^ n₁ * (2 : ℝ) ^ (n₂ - n₁) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      rw [hpow, mul_div_mul_right _ _ (by positivity)]
    rwa [hpt]
  have hunion : {w : Paths | ∃ t : unitInterval, Λ < w.val t} = ⋃ n : ℕ, A n := by
    ext w
    simp only [A, Set.mem_iUnion]
    constructor
    · rintro ⟨t, ht⟩
      have hcont := Metric.continuous_iff.mp w.val.continuous t (w.val t - Λ) (sub_pos.mpr ht)
      obtain ⟨δ, hδ, hclose⟩ := hcont
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
      have hd : 0 < (2 : ℝ) ^ n := by positivity
      let m : ℕ := Nat.floor (t.val * (2 : ℝ) ^ n)
      have hm : m < 2 ^ n + 1 := Nat.lt_succ_of_le (by
        have : (m : ℝ) ≤ (2 : ℝ) ^ n := (Nat.floor_le (mul_nonneg t.2.1 hd.le)).trans
          (mul_le_of_le_one_left hd.le t.2.2)
        exact_mod_cast this)
      let k : Fin (2 ^ n + 1) := ⟨m, hm⟩
      let s := (unifGrid (2 ^ n) (by positivity)).pts k
      have hdist : dist s t < δ := by
        rw [Subtype.dist_eq, Real.dist_eq]
        have hsv : s.val = (m : ℝ) / (2 : ℝ) ^ n := by
          change (m : ℝ) / ((2 ^ n : ℕ) : ℝ) = (m : ℝ) / (2 : ℝ) ^ n; push_cast; rfl
        have hs1 : s.val ≤ t.val := by
          rw [hsv]; exact (div_le_iff₀ hd).mpr (Nat.floor_le (mul_nonneg t.2.1 hd.le))
        have hs2 : t.val < s.val + 1 / (2 : ℝ) ^ n := by
          have : s.val + 1 / (2 : ℝ) ^ n = ((m : ℝ) + 1) / (2 : ℝ) ^ n := by rw [hsv]; ring
          rw [this, lt_div_iff₀ hd]; exact Nat.lt_floor_add_one _
        have hp : 1 / (2 : ℝ) ^ n = (1 / 2 : ℝ) ^ n := by simp [one_div, inv_pow]
        rw [abs_of_nonpos (by linarith)]
        linarith
      have hc := hclose s hdist
      rw [Real.dist_eq] at hc
      exact ⟨n, k, by linarith [(abs_lt.mp hc).1]⟩
    · rintro ⟨n, k, hk⟩; exact ⟨_, hk⟩
  rw [hunion]
  have htend : Tendsto (fun n : ℕ => μ (A n)) atTop (𝓝 (μ (⋃ n : ℕ, A n))) :=
    tendsto_measure_iUnion_atTop hmono
  have htend_r : Tendsto (fun n : ℕ => μ.real (A n)) atTop (𝓝 (μ.real (⋃ n : ℕ, A n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp htend
  exact le_of_tendsto' htend_r hA_bound

lemma wiener_sup_tail {μ : Measure Paths} (hμ : IsWienerLaw μ) {Λ : ℝ} (hΛ : 0 < Λ) :
    μ.real {w : Paths | ∃ t : unitInterval, Λ < |w.val t|} ≤ 4 * Real.exp (-Λ ^ 2 / 2) := by
  have := hμ.1
  let Sp : Set Paths := {w | ∃ t : unitInterval, Λ < w.val t}
  let Sn : Set Paths := {w | ∃ t : unitInterval, Λ < -w.val t}
  have hsub : {w : Paths | ∃ t : unitInterval, Λ < |w.val t|} ⊆ Sp ∪ Sn := by
    rintro w ⟨t, ht⟩
    rcases lt_abs.mp ht with h | h
    · exact Or.inl ⟨t, h⟩
    · exact Or.inr ⟨t, h⟩
  have hSpm : MeasurableSet Sp := by
    have heq : Sp = ⋃ t : unitInterval, {w : Paths | Λ < w.val t} := by ext w; simp [Sp]
    have : IsOpen Sp := heq ▸ isOpen_iUnion fun t => isOpen_lt continuous_const
      ((continuous_eval_const t).comp continuous_subtype_val)
    exact this.measurableSet
  have hneg_eq : μ.real Sn = μ.real Sp := by
    conv_rhs => rw [← wiener_map_neg hμ]
    rw [measureReal_map_apply (measurable_negPath) hSpm]
    rfl
  have hp := wiener_pos_sup_tail hμ hΛ
  calc μ.real {w : Paths | ∃ t : unitInterval, Λ < |w.val t|}
      ≤ μ.real (Sp ∪ Sn) := measureReal_mono hsub
    _ ≤ μ.real Sp + μ.real Sn := measureReal_union_le Sp Sn
    _ = 2 * μ.real Sp := by rw [hneg_eq]; ring
    _ ≤ 4 * Real.exp (-Λ ^ 2 / 2) := by linarith

lemma bridge_sup_tail {μ : Measure Paths} (hμ : IsWienerLaw μ) {Λ : ℝ} (hΛ : 0 < Λ) :
    (bridgeLaw μ).real {b : Paths | ∃ t : unitInterval, Λ < |b.val t|} ≤
      4 * Real.exp (-Λ ^ 2 / 8) := by
  have := hμ.1
  have hbm := measurable_bridgeMap
  have hopen : IsOpen {b : Paths | ∃ t : unitInterval, Λ < |b.val t|} := by
    have heq : {b : Paths | ∃ t : unitInterval, Λ < |b.val t|} =
        ⋃ t : unitInterval, {b : Paths | Λ < |b.val t|} := by ext b; simp
    exact heq ▸ isOpen_iUnion fun t => isOpen_lt continuous_const
      (continuous_abs.comp ((continuous_eval_const t).comp continuous_subtype_val))
  unfold bridgeLaw
  rw [measureReal_map_apply hbm hopen.measurableSet]
  have hsub : bridgeMap ⁻¹' {b : Paths | ∃ t : unitInterval, Λ < |b.val t|} ⊆
      {w : Paths | ∃ t : unitInterval, Λ / 2 < |w.val t|} := by
    rintro w ⟨t, ht⟩
    change Λ < |w.val t - t.val * w.val 1| at ht
    have htri : |w.val t - t.val * w.val 1| ≤ |w.val t| + |w.val 1| := by
      calc |w.val t - t.val * w.val 1|
          ≤ |w.val t| + |t.val * w.val 1| := abs_sub _ _
        _ = |w.val t| + t.val * |w.val 1| := by rw [abs_mul, abs_of_nonneg t.2.1]
        _ ≤ |w.val t| + 1 * |w.val 1| := by gcongr; exact t.2.2
        _ = |w.val t| + |w.val 1| := by ring
    by_cases h1 : Λ / 2 < |w.val t|
    · exact ⟨t, h1⟩
    · exact ⟨1, by linarith⟩
  refine (measureReal_mono hsub).trans ?_
  have hw := wiener_sup_tail hμ
    (half_pos hΛ)
  exact hw.trans_eq (by congr 2; ring)

lemma four_exp_neg6_lt_one : 4 * Real.exp (-6) < 1 := by
  have h125 : (125 : ℝ) ≤ Real.exp 6 := by
    have h5 := exp_two_ge_five
    have he6 : Real.exp 6 = Real.exp 2 * Real.exp 2 * Real.exp 2 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    rw [he6]; nlinarith
  rw [Real.exp_neg]
  calc 4 * (Real.exp 6)⁻¹ ≤ 4 * (125 : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) h125) (by norm_num)
    _ < 1 := by norm_num

lemma wiener_ball4_pos {μ : Measure Paths} (hμ : IsWienerLaw μ) :
    0 < μ.real {w : Paths | ∀ t : unitInterval, |w.val t| < 4} := by
  have := hμ.1
  let S : Set Paths := {w | ∀ t : unitInterval, |w.val t| < 4}
  let T : Set Paths := {w | ∃ t : unitInterval, (3.9 : ℝ) < |w.val t|}
  have huniv : Set.univ ⊆ S ∪ T := by
    intro w _
    by_cases h : ∀ t : unitInterval, |w.val t| < 4
    · exact Or.inl h
    · right
      have ⟨t, ht⟩ : ∃ t : unitInterval, ¬ |w.val t| < 4 := by
        by_contra hall; exact h fun t => by by_contra hnt; exact hall ⟨t, hnt⟩
      exact ⟨t, by linarith⟩
  have h1 : (1 : ℝ) ≤ μ.real S + μ.real T :=
    probReal_univ.symm.trans_le ((measureReal_mono huniv).trans (measureReal_union_le S T))
  have hT : μ.real T ≤ 4 * Real.exp (-6) :=
    (wiener_sup_tail hμ
      (by norm_num : (0 : ℝ) < 3.9)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by norm_num)) (by norm_num))
  linarith [four_exp_neg6_lt_one]

lemma bridge_ball8_pos {μ : Measure Paths} (hμ : IsWienerLaw μ) :
    0 < (bridgeLaw μ).real {b : Paths | ∀ t : unitInterval, |b.val t| < 8} := by
  have := bridgeLaw_isProb hμ
  let S : Set Paths := {b | ∀ t : unitInterval, |b.val t| < 8}
  let T : Set Paths := {b | ∃ t : unitInterval, (7.8 : ℝ) < |b.val t|}
  have huniv : Set.univ ⊆ S ∪ T := by
    intro b _
    by_cases h : ∀ t : unitInterval, |b.val t| < 8
    · exact Or.inl h
    · right
      have ⟨t, ht⟩ : ∃ t : unitInterval, ¬ |b.val t| < 8 := by
        by_contra hall; exact h fun t => by by_contra hnt; exact hall ⟨t, hnt⟩
      exact ⟨t, by linarith⟩
  have h1 : (1 : ℝ) ≤ (bridgeLaw μ).real S + (bridgeLaw μ).real T :=
    probReal_univ.symm.trans_le ((measureReal_mono huniv).trans (measureReal_union_le S T))
  have hT : (bridgeLaw μ).real T ≤ 4 * Real.exp (-6) :=
    (bridge_sup_tail hμ
      (by norm_num : (0 : ℝ) < 7.8)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by norm_num)) (by norm_num))
  linarith [four_exp_neg6_lt_one]

lemma ae_measureReal_ball_pos (ν : Measure Paths) [IsProbabilityMeasure ν]
    {r : ℝ} (hr : 0 < r) :
    ∀ᵐ x ∂ν, 0 < ν.real (Metric.ball x r) := by
  let Z : Set Paths := {x | ν (Metric.ball x r) = 0}
  obtain ⟨t, htc, heq⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : Z => Metric.ball x.1 (r / 2)) (fun _ => Metric.isOpen_ball)
  have hZsub : Z ⊆ ⋃ x ∈ t, Metric.ball x.1 (r / 2) := by
    rw [heq]
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos hr)⟩
  have hZ0 : ν Z = 0 := by
    refine measure_mono_null hZsub ?_
    exact (measure_biUnion_null_iff htc).mpr fun x _ =>
      measure_mono_null (fun y hy => Metric.mem_ball.mpr (by
        have := Metric.mem_ball.mp hy; linarith)) x.2
  have hae : ∀ᵐ x ∂ν, x ∉ Z := mem_ae_iff.mpr (by rwa [Set.compl_ofPred,
    show {x : Paths | ¬ x ∉ Z} = Z from by ext x; simp])
  filter_upwards [hae] with x hx
  exact ENNReal.toReal_pos hx (measure_ne_top ν _)

/-! ### Section 2.1: Discrete shell integrability and piecewise-linear interpolation -/

lemma sum_compl_shell_lt_top {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {G : ℕ → Set Ω}
    {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 < β)
    (htail : ∀ n : ℕ, ν.real (G n)ᶜ ≤ C * Real.exp (-β * ((n : ℝ) + 1))) :
    ∑' n : ℕ, ν (G n)ᶜ < ⊤ := by
  have hq : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hle : ∀ n : ℕ, ν (G n)ᶜ ≤
      ENNReal.ofReal (C * Real.exp (-β) * (Real.exp (-β)) ^ n) := by
    intro n
    rw [← ofReal_measureReal (s := (G n)ᶜ)]
    refine ENNReal.ofReal_le_ofReal ((htail n).trans_eq ?_)
    rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hsum : Summable (fun n : ℕ => C * Real.exp (-β) * (Real.exp (-β)) ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hq).mul_left _
  calc ∑' n : ℕ, ν (G n)ᶜ
      ≤ ∑' n : ℕ, ENNReal.ofReal (C * Real.exp (-β) * (Real.exp (-β)) ^ n) :=
        ENNReal.tsum_le_tsum hle
    _ = ENNReal.ofReal (∑' n : ℕ, C * Real.exp (-β) * (Real.exp (-β)) ^ n) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

lemma ae_exists_shell {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {G : ℕ → Set Ω}
    {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 < β)
    (htail : ∀ n : ℕ, ν.real (G n)ᶜ ≤ C * Real.exp (-β * ((n : ℝ) + 1))) :
    ∀ᵐ ω ∂ν, ∃ n : ℕ, ω ∈ G n := by
  have hfin := sum_compl_shell_lt_top hC hβ htail
  have hlim : ν (limsup (fun n => (G n)ᶜ) atTop) = 0 :=
    measure_limsup_atTop_eq_zero hfin.ne
  have hsub : {ω : Ω | ¬ ∃ n : ℕ, ω ∈ G n} ⊆ limsup (fun n => (G n)ᶜ) atTop := by
    rw [limsup_eq_iInf_iSup_of_nat]
    intro ω hω
    exact Set.mem_iInter.mpr fun N =>
      Set.mem_iUnion₂.mpr ⟨N, le_rfl, fun h => hω ⟨N, h⟩⟩
  exact mem_ae_iff.mpr (measure_mono_null hsub hlim)

lemma integrable_of_shell_bounds {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {F : Ω → ℝ} (hFm : Measurable F) (hFnn : ∀ ω, 0 ≤ F ω)
    {G : ℕ → Set Ω} (hGm : ∀ n, MeasurableSet (G n))
    {A C α β : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hα : 0 < α) (hαβ : α < β)
    (hbound : ∀ n : ℕ, ∀ ω ∈ G n, F ω ≤ A * Real.exp (α * ((n : ℝ) + 1)))
    (htail : ∀ n : ℕ, ν.real (G n)ᶜ ≤ C * Real.exp (-β * ((n : ℝ) + 1))) :
    Integrable F ν := by
  refine ⟨hFm.aestronglyMeasurable, ?_⟩
  change ∫⁻ ω, ‖F ω‖ₑ ∂ν < ⊤
  let c₀ : ENNReal := ENNReal.ofReal (A * Real.exp α)
  let term : ℕ → Ω → ENNReal := fun n =>
    (G n)ᶜ.indicator fun _ => ENNReal.ofReal (A * Real.exp (α * ((n : ℝ) + 2)))
  have hae : ∀ᵐ ω ∂ν, ‖F ω‖ₑ ≤ c₀ + ∑' n : ℕ, term n ω := by
    filter_upwards [ae_exists_shell hC (hα.trans hαβ) htail] with ω hω
    classical
    rw [Real.enorm_eq_ofReal (hFnn ω)]
    let m : ℕ := Nat.find hω
    have hm : ω ∈ G m := Nat.find_spec hω
    by_cases hm0 : m = 0
    · have hm' : ω ∈ G 0 := hm0 ▸ hm
      have hb := hbound 0 ω hm'
      simp only [CharP.cast_eq_zero, zero_add, mul_one] at hb
      exact (ENNReal.ofReal_le_ofReal hb).trans le_self_add
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, m = k + 1 := Nat.exists_eq_succ_of_ne_zero hm0
      have hnk : ω ∈ (G k)ᶜ := fun h => Nat.find_min hω (show k < m by omega) h
      have hb : F ω ≤ A * Real.exp (α * ((k : ℝ) + 2)) := by
        have := hbound m ω hm
        rw [hk] at this; push_cast at this
        convert this using 3; ring
      have htk : ENNReal.ofReal (A * Real.exp (α * ((k : ℝ) + 2))) = term k ω := by
        simp [term, Set.indicator_of_mem hnk]
      exact ((ENNReal.ofReal_le_ofReal hb).trans_eq htk).trans
        ((ENNReal.le_tsum k).trans le_add_self)
  refine (lintegral_mono_ae hae).trans_lt ?_
  rw [lintegral_add_left measurable_const, lintegral_const,
    lintegral_tsum fun n => (measurable_const.indicator (hGm n).compl).aemeasurable]
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν _), ?_⟩
  have hq : Real.exp (α - β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let K : ℝ := A * C * Real.exp (2 * α - β)
  have hle : ∀ n : ℕ, ∫⁻ ω, term n ω ∂ν ≤ ENNReal.ofReal (K * (Real.exp (α - β)) ^ n) := by
    intro n
    simp only [term, lintegral_indicator (hGm n).compl, lintegral_const, MeasurableSet.univ,
      Measure.restrict_apply, Set.univ_inter]
    rw [← ofReal_measureReal (s := (G n)ᶜ),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc A * Real.exp (α * ((n : ℝ) + 2)) * ν.real (G n)ᶜ
        ≤ A * Real.exp (α * ((n : ℝ) + 2)) * (C * Real.exp (-β * ((n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left (htail n) (by positivity)
      _ = K * (Real.exp (α - β)) ^ n := by
          simp only [K, ← Real.exp_nat_mul]
          have : Real.exp (α * ((n : ℝ) + 2)) * Real.exp (-β * ((n : ℝ) + 1)) =
              Real.exp (2 * α - β) * Real.exp ((n : ℝ) * (α - β)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc A * Real.exp (α * ((n : ℝ) + 2)) * (C * Real.exp (-β * ((n : ℝ) + 1)))
              = A * C * (Real.exp (α * ((n : ℝ) + 2)) * Real.exp (-β * ((n : ℝ) + 1))) := by ring
            _ = A * C * (Real.exp (2 * α - β) * Real.exp ((n : ℝ) * (α - β))) := by rw [this]
            _ = A * C * Real.exp (2 * α - β) * Real.exp ((n : ℝ) * (α - β)) := by ring
  have hsum : Summable (fun n : ℕ => K * (Real.exp (α - β)) ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hq).mul_left K
  calc ∑' n : ℕ, ∫⁻ ω, term n ω ∂ν
      ≤ ∑' n : ℕ, ENNReal.ofReal (K * (Real.exp (α - β)) ^ n) := ENNReal.tsum_le_tsum hle
    _ = ENNReal.ofReal (∑' n : ℕ, K * (Real.exp (α - β)) ^ n) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- Piecewise-linear interpolant of `w : Paths` on the uniform grid of `K` subintervals. -/
noncomputable def plInterp (K : ℕ) (hK : 0 < K) (w : Paths) : Paths :=
  let g := unifGrid K hK
  ⟨⟨fun t =>
      let m : ℕ := min (K - 1) (Nat.floor (t.val * (K : ℝ)))
      let i : Fin K := ⟨m, by omega⟩
      let u : ℝ := t.val * (K : ℝ) - (m : ℝ)
      (1 - u) * w.val (g.pts i.castSucc) + u * w.val (g.pts i.succ),
    by
      have heq : (fun t : unitInterval =>
          let m : ℕ := min (K - 1) (Nat.floor (t.val * (K : ℝ)))
          let i : Fin K := ⟨m, by omega⟩
          let u : ℝ := t.val * (K : ℝ) - (m : ℝ)
          (1 - u) * w.val (g.pts i.castSucc) + u * w.val (g.pts i.succ)) =
        fun t : unitInterval => ∑ i : Fin K,
          max 0 (min 1 (t.val * (K : ℝ) - (i.val : ℝ))) *
            (w.val (g.pts i.succ) - w.val (g.pts i.castSucc)) := by
        ext t
        have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
        set m : ℕ := min (K - 1) (Nat.floor (t.val * (K : ℝ)))
        have hmK : m < K := by omega
        have htm0 : (m : ℝ) ≤ t.val * (K : ℝ) := by
          have h1 : (m : ℝ) ≤ (Nat.floor (t.val * (K : ℝ)) : ℝ) := by
            exact_mod_cast Nat.min_le_right (K - 1) _
          exact h1.trans (Nat.floor_le (mul_nonneg t.2.1 hKpos.le))
        have htm1 : t.val * (K : ℝ) ≤ (m : ℝ) + 1 := by
          by_cases hlt : Nat.floor (t.val * (K : ℝ)) ≤ K - 1
          · have hm_eq : m = Nat.floor (t.val * (K : ℝ)) := Nat.min_eq_right hlt
            rw [hm_eq]; exact (Nat.lt_floor_add_one _).le
          · have hm_eq : m = K - 1 := Nat.min_eq_left (by omega)
            have hm1 : (m : ℝ) + 1 = (K : ℝ) := by exact_mod_cast (show m + 1 = K by omega)
            rw [hm1]; exact mul_le_of_le_one_left hKpos.le t.2.2
        have hsplit : ∀ i : Fin K,
            max 0 (min 1 (t.val * (K : ℝ) - (i.val : ℝ))) *
              (w.val (g.pts i.succ) - w.val (g.pts i.castSucc)) =
            (if i.val < m then w.val (g.pts i.succ) - w.val (g.pts i.castSucc) else 0) +
              (if i = ⟨m, hmK⟩ then (t.val * (K : ℝ) - (m : ℝ)) *
                (w.val (g.pts i.succ) - w.val (g.pts i.castSucc)) else 0) := by
          intro i
          rcases lt_trichotomy i.val m with h1 | h2 | h3
          · have him : (i.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h1
            rw [if_pos h1, if_neg (Fin.ne_of_val_ne h1.ne), add_zero,
              min_eq_left (by linarith), max_eq_right (by norm_num), one_mul]
          · have hi : i = ⟨m, hmK⟩ := Fin.ext h2
            subst hi
            rw [if_neg (lt_irrefl _), if_pos rfl, zero_add,
              min_eq_right (by linarith), max_eq_right (by linarith)]
          · have hmi : (m : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast h3
            rw [if_neg (not_lt.mpr h3.le), if_neg (Fin.ne_of_val_ne h3.ne'), add_zero,
              min_eq_right (by linarith), max_eq_left (by linarith), zero_mul]
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        have htel : ∀ r : ℕ, (hr : r ≤ K) →
            (∑ i : Fin K, if i.val < r then
              w.val (g.pts i.succ) - w.val (g.pts i.castSucc) else 0) =
            w.val (g.pts ⟨r, Nat.lt_succ_of_le hr⟩) := by
          intro r hr
          induction r with
          | zero => simp [g.h0, w.2]
          | succ q ih =>
            have hqK : q < K := Nat.lt_of_succ_le hr
            have hstep : ∀ i : Fin K,
                (if i.val < q + 1 then w.val (g.pts i.succ) - w.val (g.pts i.castSucc) else 0) =
                (if i.val < q then w.val (g.pts i.succ) - w.val (g.pts i.castSucc) else 0) +
                  (if i = ⟨q,
                    hqK⟩ then w.val (g.pts i.succ) - w.val (g.pts i.castSucc) else 0) := by
              intro i
              rcases lt_trichotomy i.val q with h1 | h2 | h3
              · rw [if_pos (by omega), if_pos h1, if_neg (Fin.ne_of_val_ne h1.ne), add_zero]
              · rw [if_pos (by omega), if_neg (by omega), if_pos (Fin.ext h2), zero_add]
              · rw [if_neg (by omega), if_neg (by omega), if_neg (Fin.ne_of_val_ne h3.ne'),
                  add_zero]
            simp_rw [hstep, Finset.sum_add_distrib, ih hqK.le, Finset.sum_ite_eq',
              Finset.mem_univ, if_true]
            change w.val (g.pts (⟨q, hqK⟩ : Fin K).castSucc) +
              (w.val (g.pts (⟨q, hqK⟩ : Fin K).succ) -
                w.val (g.pts (⟨q, hqK⟩ : Fin K).castSucc)) =
              w.val (g.pts (⟨q, hqK⟩ : Fin K).succ)
            ring
        rw [htel m hmK.le]
        change (1 - (t.val * (K : ℝ) - (m : ℝ))) * w.val (g.pts (⟨m, hmK⟩ : Fin K).castSucc) +
            (t.val * (K : ℝ) - (m : ℝ)) * w.val (g.pts (⟨m, hmK⟩ : Fin K).succ) =
          w.val (g.pts (⟨m, hmK⟩ : Fin K).castSucc) +
            (t.val * (K : ℝ) - (m : ℝ)) *
              (w.val (g.pts (⟨m, hmK⟩ : Fin K).succ) - w.val (g.pts (⟨m, hmK⟩ : Fin K).castSucc))
        ring
      rw [heq]
      exact continuous_finsetSum _ fun i _ =>
        (continuous_const.max (continuous_const.min
          ((continuous_subtype_val.mul continuous_const).sub continuous_const))).mul
          continuous_const⟩,
    by
      change (1 - ((0 : ℝ) * (K : ℝ) - ((min (K - 1) (Nat.floor ((0 : ℝ) * (K : ℝ))) : ℕ) : ℝ))) *
        w.val ((unifGrid K hK).pts ⟨min (K - 1) (Nat.floor ((0 : ℝ) * (K : ℝ))), _⟩) + _ = 0
      simp [(unifGrid K hK).h0, w.2]⟩

lemma plInterp_on_bin (K : ℕ) (hK : 0 < K) (w : Paths) (i : Fin K) {t : unitInterval}
    (ht0 : ((unifGrid K hK).pts i.castSucc).val ≤ t.val)
    (ht1 : t.val ≤ ((unifGrid K hK).pts i.succ).val) :
    (plInterp K hK w).val t =
      (1 - (t.val * (K : ℝ) - (i.val : ℝ))) * w.val ((unifGrid K hK).pts i.castSucc) +
        (t.val * (K : ℝ) - (i.val : ℝ)) * w.val ((unifGrid K hK).pts i.succ) := by
  let g := unifGrid K hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have h0 : (i.val : ℝ) ≤ t.val * (K : ℝ) := by
    have : (i.val : ℝ) / (K : ℝ) ≤ t.val := ht0
    rwa [div_le_iff₀ hKpos] at this
  have h1 : t.val * (K : ℝ) ≤ (i.val : ℝ) + 1 := by
    have : t.val ≤ ((i.val : ℝ) + 1) / (K : ℝ) := by simpa [g, unifGrid] using ht1
    rwa [le_div_iff₀ hKpos] at this
  set m : ℕ := min (K - 1) (Nat.floor (t.val * (K : ℝ)))
  have hmK : m < K := by omega
  change (1 - (t.val * (K : ℝ) - (m : ℝ))) * w.val (g.pts (⟨m, hmK⟩ : Fin K).castSucc) +
      (t.val * (K : ℝ) - (m : ℝ)) * w.val (g.pts (⟨m, hmK⟩ : Fin K).succ) =
    (1 - (t.val * (K : ℝ) - (i.val : ℝ))) * w.val (g.pts i.castSucc) +
      (t.val * (K : ℝ) - (i.val : ℝ)) * w.val (g.pts i.succ)
  by_cases hlt : t.val * (K : ℝ) < (i.val : ℝ) + 1
  · have hfl : Nat.floor (t.val * (K : ℝ)) = i.val :=
      (Nat.floor_eq_iff (mul_nonneg t.2.1 hKpos.le)).mpr ⟨h0, hlt⟩
    have hmeq : m = i.val := by simp [m, hfl]; omega
    simp [hmeq]
  · have heq : t.val * (K : ℝ) = (i.val : ℝ) + 1 := le_antisymm h1 (le_of_not_gt hlt)
    have hfl : Nat.floor (t.val * (K : ℝ)) = i.val + 1 := by
      rw [heq, show (i.val : ℝ) + 1 = ((i.val + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
    by_cases hi1 : i.val + 1 < K
    · have hmeq : m = i.val + 1 := by simp [m, hfl]; omega
      have hcs : g.pts (⟨m, hmK⟩ : Fin K).castSucc = g.pts i.succ := by
        ext; simp [g, unifGrid, hmeq]
      rw [heq, hcs, show ((m : ℝ)) = (i.val : ℝ) + 1 by exact_mod_cast hmeq]
      ring
    · have hik : i.val = K - 1 := by omega
      have hmeq : m = i.val := by simp [m, hfl]; omega
      simp [hmeq]

lemma plInterp_pts (K : ℕ) (hK : 0 < K) (w : Paths) (k : Fin (K + 1)) :
    (plInterp K hK w).val ((unifGrid K hK).pts k) = w.val ((unifGrid K hK).pts k) := by
  let g := unifGrid K hK
  have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  by_cases hk : k.val < K
  · let i : Fin K := ⟨k.val, hk⟩
    have hcs : g.pts i.castSucc = g.pts k := rfl
    have hkc : i.castSucc = k := Fin.ext rfl
    have := plInterp_on_bin K hK w i (t := g.pts k) (by rw [hcs])
      (g.hmono.monotone (hkc ▸ Fin.castSucc_lt_succ.le))
    rw [this, hcs]
    have hmul : (g.pts k).val * (K : ℝ) = (i.val : ℝ) := by
      change ((k.val : ℝ) / (K : ℝ)) * (K : ℝ) = (k.val : ℝ)
      exact div_mul_cancel₀ _ hKne
    rw [hmul]; ring
  · have hkl : k = Fin.last K := Fin.ext (by simp [Fin.last]; omega)
    subst hkl
    let i : Fin K := ⟨K - 1, by omega⟩
    have hsc : g.pts i.succ = g.pts (Fin.last K) := by
      ext; simp [g, unifGrid, i, Fin.last, show K - 1 + 1 = K by omega]
    have hkl' : i.succ = Fin.last K := Fin.ext (by simp [i, Fin.last]; omega)
    have := plInterp_on_bin K hK w i (t := g.pts (Fin.last K))
      (g.hmono.monotone (hkl' ▸ Fin.castSucc_lt_succ.le)) (by rw [hsc])
    rw [this, hsc]
    have hmul : (g.pts (Fin.last K)).val * (K : ℝ) - (i.val : ℝ) = 1 := by
      rw [g.hlast, show (1 : unitInterval).val = 1 from rfl, one_mul]
      have : (i.val : ℝ) + 1 = (K : ℝ) := by exact_mod_cast (show K - 1 + 1 = K by omega)
      linarith
    rw [hmul]; ring

lemma plInterp_isGridLinear (K : ℕ) (hK : 0 < K) (w : Paths) :
    IsGridLinear (unifGrid K hK) (plInterp K hK w) := by
  intro i u
  let g := unifGrid K hK
  have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have h0 : (g.pts i.castSucc).val ≤ (g.interp i u).val := by
    rw [g.interp_val]; linarith [mul_nonneg u.2.1 (g.len_pos i).le]
  have h1 : (g.interp i u).val ≤ (g.pts i.succ).val := by
    have := mul_le_mul_of_nonneg_right u.2.2 (g.len_pos i).le
    rw [g.interp_val]; unfold PartGrid.len at this ⊢; linarith
  rw [plInterp_on_bin K hK w i h0 h1, plInterp_pts K hK w i.castSucc,
    plInterp_pts K hK w i.succ]
  have hu : (g.interp i u).val * (K : ℝ) - (i.val : ℝ) = u.val := by
    rw [g.interp_val, unifGrid_len hK i]
    change ((i.val : ℝ) / (K : ℝ) + u.val * (1 / (K : ℝ))) * (K : ℝ) - (i.val : ℝ) = u.val
    field_simp; ring
  rw [hu]

lemma plInterp_energy (K : ℕ) (hK : 0 < K) (w : Paths) :
    gridEnergy (unifGrid K hK) (plInterp K hK w) =
      ∑ i : Fin K, (gridInc (unifGrid K hK) w i) ^ 2 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [plInterp_pts, plInterp_pts]
  simp only [gridInc, mul_pow, inv_pow, Real.sq_sqrt ((unifGrid K hK).len_pos i).le,
    div_eq_inv_mul]

lemma plInterp_residual_le (K : ℕ) (hK : 0 < K) (w : Paths) {R : ℝ}
    (hbr : ∀ i : Fin K, ∀ u : unitInterval,
      |(gridBridge (unifGrid K hK) w i).val u| ≤ R * Real.sqrt (K : ℝ))
    (t : unitInterval) :
    |w.val t - (plInterp K hK w).val t| ≤ R := by
  let g := unifGrid K hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  let m : ℕ := min (K - 1) (Nat.floor (t.val * (K : ℝ)))
  let i : Fin K := ⟨m, by omega⟩
  have ht0 : (g.pts i.castSucc).val ≤ t.val := by
    change (m : ℝ) / (K : ℝ) ≤ t.val
    rw [div_le_iff₀ hKpos]
    exact (show (m : ℝ) ≤ (Nat.floor (t.val * (K : ℝ)) : ℝ) by
      exact_mod_cast Nat.min_le_right _ _).trans (Nat.floor_le (mul_nonneg t.2.1 hKpos.le))
  have ht1 : t.val ≤ (g.pts i.succ).val := by
    have hps : (g.pts i.succ).val = ((m : ℝ) + 1) / (K : ℝ) := by
      simp [g, unifGrid, i, Fin.succ]
    rw [hps]
    rw [le_div_iff₀ hKpos]
    by_cases hlt : Nat.floor (t.val * (K : ℝ)) ≤ K - 1
    · have hm_eq : m = Nat.floor (t.val * (K : ℝ)) := Nat.min_eq_right hlt
      rw [hm_eq]; exact (Nat.lt_floor_add_one _).le
    · have hm1 : (m : ℝ) + 1 = (K : ℝ) := by exact_mod_cast (show m + 1 = K by omega)
      rw [hm1]; exact mul_le_of_le_one_left hKpos.le t.2.2
  let uv : ℝ := t.val * (K : ℝ) - (i.val : ℝ)
  have huv0 : 0 ≤ uv := by
    have : (i.val : ℝ) ≤ t.val * (K : ℝ) := (div_le_iff₀ hKpos).mp ht0
    dsimp only [uv]; linarith
  have huv1 : uv ≤ 1 := by
    have : t.val * (K : ℝ) ≤ (i.val : ℝ) + 1 := (le_div_iff₀ hKpos).mp (by simpa [g,
      unifGrid] using ht1)
    linarith
  let u : unitInterval := ⟨uv, huv0, huv1⟩
  have hiu : g.interp i u = t := by
    ext; rw [g.interp_val, unifGrid_len hK i]
    change (i.val : ℝ) / (K : ℝ) + (t.val * (K : ℝ) - (i.val : ℝ)) * (1 / (K : ℝ)) = t.val
    field_simp; ring
  have hres : w.val t - (plInterp K hK w).val t =
      Real.sqrt (g.len i) * (gridBridge g w i).val u := by
    rw [plInterp_on_bin K hK w i ht0 ht1]
    simp only [gridBridge, ContinuousMap.coe_mk, hiu]
    have hne : Real.sqrt (g.len i) ≠ 0 := (Real.sqrt_pos.mpr (g.len_pos i)).ne'
    change w.val t - ((1 - uv) * w.val (g.pts i.castSucc) + uv * w.val (g.pts i.succ)) =
      Real.sqrt (g.len i) * ((Real.sqrt (g.len i))⁻¹ *
        (w.val t - ((1 - uv) * w.val (g.pts i.castSucc) + uv * w.val (g.pts i.succ))))
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  rw [hres, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt (g.len i) * |(gridBridge g w i).val u|
      ≤ Real.sqrt (g.len i) * (R * Real.sqrt (K : ℝ)) :=
        mul_le_mul_of_nonneg_left (hbr i u) (Real.sqrt_nonneg _)
    _ = R := by
        rw [unifGrid_len hK i, one_div, Real.sqrt_inv]
        have hne : Real.sqrt (K : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hKpos).ne'
        field_simp

lemma grid_energy_residual_tail {μ : Measure Paths} (hμ : IsWienerLaw μ) (n : ℕ) :
    let K : ℕ := n + 1
    let g := unifGrid K (Nat.succ_pos n)
    μ.real {w : Paths | 93 * (K : ℝ) < ∑ i : Fin K, (gridInc g w i) ^ 2} +
      μ.real {w : Paths | ∃ (i : Fin K) (u : unitInterval),
        25 * Real.sqrt (K : ℝ) < |(gridBridge g w i).val u|} ≤
      5 * Real.exp (-42 * ((n : ℝ) + 1)) := by
  have := hμ.1
  have := bridgeLaw_isProb hμ
  set K : ℕ := n + 1
  have hK : 0 < K := Nat.succ_pos n
  have hKr : (K : ℝ) = (n : ℝ) + 1 := by simp [K]
  let g := unifGrid K hK
  have hlaw := wiener_grid_hasLaw hμ g
  have hinc_m : Measurable (gridInc g) := measurable_pi_lambda _ fun i =>
    measurable_const.mul ((measurable_paths_eval _).sub (measurable_paths_eval _))
  have hbr_m : Measurable (gridBridge g) := measurable_pi_lambda _ fun i =>
    measurable_toPaths fun u => measurable_const.mul ((measurable_paths_eval _).sub
      ((measurable_const.mul (measurable_paths_eval _)).add
        (measurable_const.mul (measurable_paths_eval _))))
  have hmap_inc : μ.map (gridInc g) = Measure.pi (fun _ : Fin K => gaussianReal 0 1) := by
    have hf : ((Measure.pi fun _ : Fin K => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin K => bridgeLaw μ)).map Prod.fst =
        Measure.pi (fun _ : Fin K => gaussianReal 0 1) := by simp
    rw [← hlaw.map_eq, Measure.map_map measurable_fst (hinc_m.prodMk hbr_m)] at hf
    exact hf
  have hE_set : MeasurableSet {ξ : Fin K → ℝ | 93 * (K : ℝ) < ∑ i : Fin K, (ξ i) ^ 2} :=
    (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2) measurableSet_Ioi
  have hE : μ.real {w : Paths | 93 * (K : ℝ) < ∑ i : Fin K, (gridInc g w i) ^ 2} ≤
      Real.exp (-42 * (K : ℝ)) := by
    have heq : μ.real {w : Paths | 93 * (K : ℝ) < ∑ i : Fin K, (gridInc g w i) ^ 2} =
        (Measure.pi fun _ : Fin K => gaussianReal 0 1).real
          {ξ | 93 * (K : ℝ) < ∑ i : Fin K, (ξ i) ^ 2} := by
      rw [← hmap_inc, measureReal_map_apply hinc_m hE_set]; rfl
    rw [heq]
    calc (Measure.pi fun _ : Fin K => gaussianReal 0 1).real
            {ξ | 93 * (K : ℝ) < ∑ i : Fin K, (ξ i) ^ 2}
        ≤ Real.exp (-(12 / 25 : ℝ) * (93 * (K : ℝ))) * (5 : ℝ) ^ K := chisq_tail K _
      _ ≤ Real.exp (-(12 / 25 : ℝ) * (93 * (K : ℝ))) * (Real.exp 2) ^ K :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) exp_two_ge_five K)
            (Real.exp_pos _).le
      _ = Real.exp (-(1066 / 25 : ℝ) * (K : ℝ)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-42 * (K : ℝ)) := Real.exp_le_exp.mpr (by
          have : (0 : ℝ) ≤ (K : ℝ) := by positivity
          linarith)
  have hR : μ.real {w : Paths | ∃ (i : Fin K) (u : unitInterval),
      25 * Real.sqrt (K : ℝ) < |(gridBridge g w i).val u|} ≤
      4 * Real.exp (-42 * (K : ℝ)) := by
    let Bi : Fin K → Set Paths := fun i =>
      {w | ∃ u : unitInterval, 25 * Real.sqrt (K : ℝ) < |(gridBridge g w i).val u|}
    have hunion : {w : Paths | ∃ (i : Fin K) (u : unitInterval),
        25 * Real.sqrt (K : ℝ) < |(gridBridge g w i).val u|} = ⋃ i : Fin K, Bi i := by
      ext w; simp [Bi]
    rw [hunion]
    have hBi : ∀ i : Fin K, μ.real (Bi i) ≤ 4 * Real.exp (-(625 / 8 : ℝ) * (K : ℝ)) := by
      intro i
      have hbl := gridBridge_hasLaw hμ g i
      have hopen : IsOpen {b : Paths | ∃ u : unitInterval,
          25 * Real.sqrt (K : ℝ) < |b.val u|} := by
        have : {b : Paths | ∃ u : unitInterval, 25 * Real.sqrt (K : ℝ) < |b.val u|} =
            ⋃ u : unitInterval, {b : Paths | 25 * Real.sqrt (K : ℝ) < |b.val u|} := by
          ext b; simp
        rw [this]
        exact isOpen_iUnion fun u : unitInterval => isOpen_lt continuous_const
          (continuous_abs.comp ((continuous_eval_const u).comp continuous_subtype_val))
      have hmbi : Measurable (fun w : Paths => gridBridge g w i) :=
        (measurable_pi_apply i).comp hbr_m
      have heq : μ.real (Bi i) = (bridgeLaw μ).real
          {b | ∃ u : unitInterval, 25 * Real.sqrt (K : ℝ) < |b.val u|} := by
        rw [← hbl.map_eq, measureReal_map_apply hmbi hopen.measurableSet]; rfl
      rw [heq]
      have hpos : 0 < 25 * Real.sqrt (K : ℝ) := by
        have : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
        positivity
      refine (bridge_sup_tail hμ hpos).trans_eq ?_
      congr 2
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    calc μ.real (⋃ i : Fin K, Bi i)
        ≤ ∑ i : Fin K, μ.real (Bi i) := measureReal_iUnion_fintype_le Bi
      _ ≤ ∑ _i : Fin K, 4 * Real.exp (-(625 / 8 : ℝ) * (K : ℝ)) :=
          Finset.sum_le_sum fun i _ => hBi i
      _ = 4 * ((K : ℝ) * Real.exp (-(625 / 8 : ℝ) * (K : ℝ))) := by simp; ring
      _ ≤ 4 * (Real.exp (K : ℝ) * Real.exp (-(625 / 8 : ℝ) * (K : ℝ))) := by
          have hk_exp : (K : ℝ) ≤ Real.exp (K : ℝ) := by linarith [Real.add_one_le_exp (K : ℝ)]
          gcongr
      _ = 4 * Real.exp (-(617 / 8 : ℝ) * (K : ℝ)) := by rw [← Real.exp_add]; congr 2; ring
      _ ≤ 4 * Real.exp (-42 * (K : ℝ)) := by
          have : (0 : ℝ) ≤ (K : ℝ) := by positivity
          gcongr; linarith
  rw [← hKr]; linarith

lemma measurableSet_bridge_le (K : ℕ) (hK : 0 < K) (i : Fin K) (Λ : ℝ) :
    MeasurableSet {w : Paths | ∀ u : unitInterval,
      |(gridBridge (unifGrid K hK) w i).val u| ≤ Λ} := by
  have hcl : IsClosed {b : Paths | ∀ u : unitInterval, |b.val u| ≤ Λ} := by
    have : {b : Paths | ∀ u : unitInterval, |b.val u| ≤ Λ} =
        ⋂ u : unitInterval, {b | |b.val u| ≤ Λ} := by ext b; simp
    rw [this]
    exact isClosed_iInter fun u => isClosed_le
      (continuous_abs.comp ((continuous_eval_const u).comp continuous_subtype_val))
      continuous_const
  have hm : Measurable (fun w : Paths => gridBridge (unifGrid K hK) w i) :=
    measurable_toPaths fun u => measurable_const.mul ((measurable_paths_eval _).sub
      ((measurable_const.mul (measurable_paths_eval _)).add
        (measurable_const.mul (measurable_paths_eval _))))
  exact hm hcl.measurableSet

/-! ### Section 2.2: Inverse (3/4)-moment of the Brownian bridge small-ball functional -/

noncomputable def gamma1 (μ : Measure Paths) (g : Paths) : ℝ :=
  (bridgeLaw μ).real {b : Paths | ∀ t : unitInterval, |b.val t - g.val t| < 60}

lemma gamma1_nonneg (μ : Measure Paths) (g : Paths) : 0 ≤ gamma1 μ g := measureReal_nonneg

lemma gamma1_le_one {μ : Measure Paths} (hμ : IsWienerLaw μ) (g : Paths) : gamma1 μ g ≤ 1 := by
  have := bridgeLaw_isProb hμ
  exact measureReal_le_one

lemma measurable_gamma1 {μ : Measure Paths} (hμ : IsWienerLaw μ) : Measurable (gamma1 μ) := by
  have := bridgeLaw_isProb hμ
  let U : Set (Paths × Paths) := {p | dist p.1 p.2 < 60}
  have hUm : MeasurableSet U := (isOpen_lt continuous_dist continuous_const).measurableSet
  have heq : gamma1 μ = fun g => ∫ b : Paths, U.indicator (fun _ => (1 : ℝ)) (b, g)
      ∂(bridgeLaw μ) := by
    ext g
    have hsec : {b : Paths | ∀ t : unitInterval, |b.val t - g.val t| < 60} =
        {b : Paths | (b, g) ∈ U} := by
      ext b
      simp only [U, Subtype.dist_eq, ContinuousMap.dist_lt_iff (by norm_num : (0 : ℝ) < 60),
        Real.dist_eq]
      rfl
    have hsm : MeasurableSet {b : Paths | (b, g) ∈ U} :=
      (measurable_id.prodMk measurable_const) hUm
    have hind : (fun b : Paths => U.indicator (fun _ => (1 : ℝ)) (b, g)) =
        {b : Paths | (b, g) ∈ U}.indicator (fun _ => (1 : ℝ)) := by
      ext b; by_cases h : (b, g) ∈ U <;> simp [h]
    unfold gamma1
    have h1 : ({b : Paths | (b, g) ∈ U}.indicator (1 : Paths → ℝ)) =
        {b : Paths | (b, g) ∈ U}.indicator (fun _ => (1 : ℝ)) := rfl
    rw [hsec, ← integral_indicator_one hsm, h1, ← hind]
  rw [heq]
  have hsmU : StronglyMeasurable
      (Function.uncurry fun (b g : Paths) => U.indicator (fun _ => (1 : ℝ)) (b, g)) :=
    (measurable_const.indicator hUm).stronglyMeasurable
  exact hsmU.integral_prod_left.measurable

def bridgeGood (n : ℕ) : Set Paths :=
  let K : ℕ := n + 1
  let g := unifGrid K (Nat.succ_pos n)
  {b | (∑ i : Fin K, (gridInc g b i) ^ 2 ≤ 93 * (K : ℝ)) ∧
    (∀ i : Fin K, ∀ u : unitInterval, |(gridBridge g b i).val u| ≤ 25 * Real.sqrt (K : ℝ)) ∧
    b.val 1 = 0}

lemma measurableSet_bridgeGood (n : ℕ) : MeasurableSet (bridgeGood n) := by
  let K : ℕ := n + 1
  let g := unifGrid K (Nat.succ_pos n)
  have h1 : MeasurableSet {b : Paths | ∑ i : Fin K, (gridInc g b i) ^ 2 ≤ 93 * (K : ℝ)} :=
    (Finset.measurable_sum _ fun i _ =>
      (measurable_const.mul ((measurable_paths_eval _).sub (measurable_paths_eval _))).pow_const 2)
      measurableSet_Iic
  have h2 : MeasurableSet {b : Paths | ∀ i : Fin K, ∀ u : unitInterval,
      |(gridBridge g b i).val u| ≤ 25 * Real.sqrt (K : ℝ)} := by
    have : {b : Paths | ∀ i : Fin K, ∀ u : unitInterval,
        |(gridBridge g b i).val u| ≤ 25 * Real.sqrt (K : ℝ)} =
        ⋂ i : Fin K, {b | ∀ u : unitInterval,
          |(gridBridge g b i).val u| ≤ 25 * Real.sqrt (K : ℝ)} := by ext b; simp
    rw [this]
    exact MeasurableSet.iInter fun i =>
      measurableSet_bridge_le K (Nat.succ_pos n) i _
  have h3 : MeasurableSet {b : Paths | b.val 1 = 0} :=
    (measurable_paths_eval 1) (measurableSet_singleton 0)
  exact h1.inter (h2.inter h3)

lemma gamma1_lower_on_good {μ : Measure Paths} (hμ : IsWienerLaw μ) (n : ℕ)
    {g : Paths} (hg : g ∈ bridgeGood n) :
    (bridgeLaw μ).real {b : Paths | ∀ t : unitInterval, |b.val t| < 8} *
        Real.exp (-(93 / 2 : ℝ) * ((n : ℝ) + 1)) ≤
      gamma1 μ g := by
  have := bridgeLaw_isProb hμ
  let K : ℕ := n + 1
  have hK : 0 < K := Nat.succ_pos n
  let P : Paths := plInterp K hK g
  have hPlin : IsGridLinear (unifGrid K hK) P := plInterp_isGridLinear K hK g
  have hP1 : P.val 1 = 0 := by
    have hlast : (unifGrid K hK).pts (Fin.last K) = 1 := (unifGrid K hK).hlast
    rw [← hlast, plInterp_pts, hlast, hg.2.2]
  have hPE : gridEnergy (unifGrid K hK) P ≤ 93 * ((n : ℝ) + 1) := by
    rw [plInterp_energy]; simpa [K] using hg.1
  have hres : ∀ t : unitInterval, |g.val t - P.val t| ≤ 25 :=
    plInterp_residual_le K hK g hg.2.1
  have hsub : {b : Paths | ∀ t : unitInterval, |b.val t - P.val t| < 8} ⊆
      {b : Paths | ∀ t : unitInterval, |b.val t - g.val t| < 60} := by
    intro b hb t
    have h1 := hb t; have h2 := hres t
    have htri : |b.val t - g.val t| ≤ |b.val t - P.val t| + |g.val t - P.val t| := by
      have : b.val t - g.val t = (b.val t - P.val t) - (g.val t - P.val t) := by ring
      rw [this]; exact abs_sub _ _
    linarith
  have hcm := bridge_cm_lower hμ (unifGrid K hK) hPlin hP1 8
  calc (bridgeLaw μ).real {b : Paths | ∀ t : unitInterval, |b.val t| < 8} *
          Real.exp (-(93 / 2 : ℝ) * ((n : ℝ) + 1))
      ≤ Real.exp (-(gridEnergy (unifGrid K hK) P) / 2) *
          (bridgeLaw μ).real {b : Paths | ∀ t : unitInterval, |b.val t| < 8} := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) measureReal_nonneg
    _ ≤ (bridgeLaw μ).real {b : Paths | ∀ t : unitInterval, |b.val t - P.val t| < 8} := hcm
    _ ≤ gamma1 μ g := measureReal_mono hsub

lemma bridgeGood_compl_tail {μ : Measure Paths} (hμ : IsWienerLaw μ) (n : ℕ) :
    (bridgeLaw μ).real (bridgeGood n)ᶜ ≤ 5 * Real.exp (-42 * ((n : ℝ) + 1)) := by
  have := hμ.1
  let K : ℕ := n + 1
  have hK : 0 < K := Nat.succ_pos n
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  let g := unifGrid K hK
  unfold bridgeLaw
  rw [measureReal_map_apply measurable_bridgeMap (measurableSet_bridgeGood n).compl]
  have hsub : bridgeMap ⁻¹' (bridgeGood n)ᶜ ⊆
      {w : Paths | 93 * (K : ℝ) < ∑ i : Fin K, (gridInc g w i) ^ 2} ∪
        {w : Paths | ∃ (i : Fin K) (u : unitInterval),
          25 * Real.sqrt (K : ℝ) < |(gridBridge g w i).val u|} := by
    intro w hw
    have h1 : (bridgeMap w).val 1 = 0 := by change w.val 1 - 1 * w.val 1 = 0; ring
    have hbr_eq : ∀ i : Fin K, gridBridge g (bridgeMap w) i = gridBridge g w i := by
      intro i; ext u
      simp only [gridBridge, bridgeMap, ContinuousMap.coe_mk]
      congr 1
      have := g.interp_val i u
      unfold PartGrid.len at this
      have hlin : (g.interp i u).val =
          (1 - u.val) * (g.pts i.castSucc).val + u.val * (g.pts i.succ).val := by linarith
      rw [hlin]; ring
    have hinc_le : ∑ i : Fin K, (gridInc g (bridgeMap w) i) ^ 2 ≤
        ∑ i : Fin K, (gridInc g w i) ^ 2 := by
      have hinc_i : ∀ i : Fin K,
          gridInc g (bridgeMap w) i = gridInc g w i - (Real.sqrt (K : ℝ))⁻¹ * w.val 1 := by
        intro i
        simp only [gridInc, bridgeMap, ContinuousMap.coe_mk]
        have hl : g.len i = (K : ℝ)⁻¹ := by rw [unifGrid_len hK i, one_div]
        have hsr : (Real.sqrt (g.len i))⁻¹ = Real.sqrt (K : ℝ) := by
          rw [hl, Real.sqrt_inv, inv_inv]
        have hdiff : (g.pts i.succ).val - (g.pts i.castSucc).val = (K : ℝ)⁻¹ := hl
        have hne : Real.sqrt (K : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hKpos).ne'
        have hsq : Real.sqrt (K : ℝ) * (K : ℝ)⁻¹ = (Real.sqrt (K : ℝ))⁻¹ := by
          field_simp; exact Real.sq_sqrt hKpos.le
        calc (Real.sqrt (g.len i))⁻¹ *
              (w.val (g.pts i.succ) - (g.pts i.succ).val * w.val 1 -
                (w.val (g.pts i.castSucc) - (g.pts i.castSucc).val * w.val 1))
            = (Real.sqrt (g.len i))⁻¹ * (w.val (g.pts i.succ) - w.val (g.pts i.castSucc)) -
                (Real.sqrt (g.len i))⁻¹ * ((g.pts i.succ).val -
                  (g.pts i.castSucc).val) * w.val 1 := by
              ring
          _ = (Real.sqrt (g.len i))⁻¹ * (w.val (g.pts i.succ) - w.val (g.pts i.castSucc)) -
                (Real.sqrt (K : ℝ))⁻¹ * w.val 1 := by rw [hsr, hdiff, hsq]
      have hsum_inc : ∑ i : Fin K, gridInc g w i = Real.sqrt (K : ℝ) * w.val 1 := by
        have htel : ∑ i : Fin K, (w.val (g.pts i.succ) - w.val (g.pts i.castSucc)) = w.val 1 := by
          let f : ℕ → ℝ := fun k => if hk : k < K + 1 then w.val (g.pts ⟨k, hk⟩) else 0
          have hf : ∀ i : Fin K,
              w.val (g.pts i.succ) - w.val (g.pts i.castSucc) = f (i.val + 1) - f i.val := by
            intro i
            simp only [f, dif_pos (Nat.succ_lt_succ i.isLt), dif_pos (Nat.lt_succ_of_lt i.isLt)]
            rfl
          simp_rw [hf]
          rw [Fin.sum_univ_eq_sum_range (fun k => f (k + 1) - f k), Finset.sum_range_sub]
          simp only [f, dif_pos (Nat.lt_succ_self K), dif_pos (Nat.zero_lt_succ K)]
          change w.val (g.pts (Fin.last K)) - w.val (g.pts 0) = w.val 1
          rw [g.hlast, g.h0, w.2, sub_zero]
        have hi : ∀ i : Fin K, gridInc g w i =
            Real.sqrt (K : ℝ) * (w.val (g.pts i.succ) - w.val (g.pts i.castSucc)) := fun i => by
          unfold gridInc
          rw [show g.len i = 1 / (K : ℝ) from unifGrid_len hK i, one_div, Real.sqrt_inv, inv_inv]
        simp_rw [hi, ← Finset.mul_sum, htel]
      simp_rw [hinc_i]
      have hexp : ∑ i : Fin K, (gridInc g w i - (Real.sqrt (K : ℝ))⁻¹ * w.val 1) ^ 2 =
          (∑ i : Fin K, (gridInc g w i) ^ 2) - (w.val 1) ^ 2 := by
        have : ∀ i : Fin K, (gridInc g w i - (Real.sqrt (K : ℝ))⁻¹ * w.val 1) ^ 2 =
            (gridInc g w i) ^ 2 - 2 * ((Real.sqrt (K : ℝ))⁻¹ * w.val 1) * gridInc g w i +
              ((Real.sqrt (K : ℝ))⁻¹) ^ 2 * (w.val 1) ^ 2 := fun _ => by ring
        simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_inc]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          inv_pow, Real.sq_sqrt hKpos.le]
        have hne : Real.sqrt (K : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hKpos).ne'
        have hKne : (K : ℝ) ≠ 0 := hKpos.ne'
        field_simp; ring
      rw [hexp]; linarith [sq_nonneg (w.val 1)]
    by_contra hnot
    apply hw
    refine ⟨?_, ?_, h1⟩
    · by_contra hE; exact hnot (Or.inl (lt_of_lt_of_le (lt_of_not_ge hE) hinc_le))
    · intro i u; rw [hbr_eq i]
      by_contra hR; exact hnot (Or.inr ⟨i, u, lt_of_not_ge hR⟩)
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (grid_energy_residual_tail hμ n))

lemma gamma1_ae_pos_and_integrable {μ : Measure Paths} (hμ : IsWienerLaw μ) :
    (∀ᵐ g ∂(bridgeLaw μ), 0 < gamma1 μ g) ∧
      Integrable (fun g : Paths => (gamma1 μ g)⁻¹ ^ ((3 : ℝ) / 4)) (bridgeLaw μ) := by
  have := bridgeLaw_isProb hμ
  set cβ : ℝ := (bridgeLaw μ).real {b : Paths | ∀ t : unitInterval, |b.val t| < 8}
  have hcβ : 0 < cβ := bridge_ball8_pos hμ
  have htail := bridgeGood_compl_tail hμ
  have hae_pos : ∀ᵐ g ∂(bridgeLaw μ), 0 < gamma1 μ g := by
    filter_upwards [ae_exists_shell (by norm_num : (0 : ℝ) ≤ 5) (by norm_num : (0 : ℝ) < 42)
      htail] with g ⟨n, hn⟩
    exact lt_of_lt_of_le (mul_pos hcβ (Real.exp_pos _))
      (gamma1_lower_on_good hμ n hn)
  refine ⟨hae_pos, ?_⟩
  refine integrable_of_shell_bounds
    (((measurable_gamma1 hμ).inv).pow_const _)
    (fun g => Real.rpow_nonneg (inv_nonneg.mpr (gamma1_nonneg μ g)) _)
    (measurableSet_bridgeGood)
    (A := cβ⁻¹ ^ ((3 : ℝ) / 4)) (C := 5) (α := 279 / 8) (β := 42)
    (by positivity) (by norm_num) (by norm_num) (by norm_num)
    (fun n g hg => ?_) htail
  have hlow := gamma1_lower_on_good hμ n hg
  have hpos : 0 < cβ * Real.exp (-(93 / 2 : ℝ) * ((n : ℝ) + 1)) := mul_pos hcβ (Real.exp_pos _)
  calc (gamma1 μ g)⁻¹ ^ ((3 : ℝ) / 4)
      ≤ (cβ * Real.exp (-(93 / 2 : ℝ) * ((n : ℝ) + 1)))⁻¹ ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow (inv_nonneg.mpr (hpos.trans_le hlow).le)
          (inv_anti₀ hpos hlow) (by norm_num)
    _ = cβ⁻¹ ^ ((3 : ℝ) / 4) * Real.exp ((279 / 8 : ℝ) * ((n : ℝ) + 1)) := by
        rw [mul_inv, Real.mul_rpow (by positivity) (by positivity), ← Real.exp_neg,
          ← Real.exp_mul]
        congr 2; ring

/-! ### Section 2.3: Buffer tube Harnack ratio and its (3/4)-moment -/

noncomputable def tubeDen (μ : Measure Paths) (X : Paths) (d : ℝ) : ℝ :=
  μ.real {W : Paths | ∀ t : unitInterval, |d + W.val t - X.val t| < 240}

noncomputable def tubeNum (μ : Measure Paths) (X : Paths) (d : ℝ) : ℝ :=
  μ.real {W : Paths | (∀ t : unitInterval, |d + W.val t - X.val t| < 240) ∧
    d + W.val 1 - X.val 1 ∈ Set.Ioo (120 : ℝ) 180}

noncomputable def halfPt : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

def shiftUnit (τ : unitInterval) (r : unitInterval) : unitInterval :=
  ⟨τ.val + (1 - τ.val) * r.val,
    add_nonneg τ.2.1 (mul_nonneg (sub_nonneg.mpr τ.2.2) r.2.1),
    by nlinarith [τ.2.2, r.2.2]⟩

lemma shiftUnit_continuous (τ : unitInterval) : Continuous (shiftUnit τ) :=
  (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _

def bufGood (n : ℕ) : Set Paths :=
  let K : ℕ := n + 1
  let g := unifGrid K (Nat.succ_pos n)
  {X | (∑ i : Fin K, (gridInc g X i) ^ 2 ≤ 93 * (K : ℝ)) ∧
    (∀ i : Fin K, ∀ u : unitInterval, |(gridBridge g X i).val u| ≤ 25 * Real.sqrt (K : ℝ)) ∧
    |X.val halfPt| ≤ (K : ℝ) / 200 + 10000}

lemma measurableSet_bufGood (n : ℕ) : MeasurableSet (bufGood n) := by
  let K : ℕ := n + 1
  let g := unifGrid K (Nat.succ_pos n)
  have h1 : MeasurableSet {X : Paths | ∑ i : Fin K, (gridInc g X i) ^ 2 ≤ 93 * (K : ℝ)} :=
    (Finset.measurable_sum _ fun i _ =>
      (measurable_const.mul ((measurable_paths_eval _).sub (measurable_paths_eval _))).pow_const 2)
      measurableSet_Iic
  have h2 : MeasurableSet {X : Paths | ∀ i : Fin K, ∀ u : unitInterval,
      |(gridBridge g X i).val u| ≤ 25 * Real.sqrt (K : ℝ)} := by
    have : {X : Paths | ∀ i : Fin K, ∀ u : unitInterval,
        |(gridBridge g X i).val u| ≤ 25 * Real.sqrt (K : ℝ)} =
        ⋂ i : Fin K, {X | ∀ u : unitInterval,
          |(gridBridge g X i).val u| ≤ 25 * Real.sqrt (K : ℝ)} := by ext X; simp
    rw [this]
    exact MeasurableSet.iInter fun i =>
      measurableSet_bridge_le K (Nat.succ_pos n) i _
  have h3 : MeasurableSet {X : Paths | |X.val halfPt| ≤ (K : ℝ) / 200 + 10000} :=
    (continuous_abs.measurable.comp (measurable_paths_eval halfPt)) measurableSet_Iic
  exact h1.inter (h2.inter h3)

lemma bufGood_compl_tail {μ : Measure Paths} (hμ : IsWienerLaw μ) (n : ℕ) :
    μ.real (bufGood n)ᶜ ≤ 7 * Real.exp (-42 * ((n : ℝ) + 1)) := by
  have := hμ.1
  let K : ℕ := n + 1
  have hK : 0 < K := Nat.succ_pos n
  let g := unifGrid K hK
  let B1 : Set Paths := {X | 93 * (K : ℝ) < ∑ i : Fin K, (gridInc g X i) ^ 2}
  let B2 : Set Paths := {X | ∃ (i : Fin K) (u : unitInterval),
    25 * Real.sqrt (K : ℝ) < |(gridBridge g X i).val u|}
  let B3 : Set Paths := {X | (K : ℝ) / 200 + 10000 < |X.val halfPt|}
  have hsub : (bufGood n)ᶜ ⊆ B1 ∪ B2 ∪ B3 := by
    intro X hX
    by_contra h
    apply hX
    refine ⟨?_, ?_, ?_⟩
    · by_contra h1; exact h (Or.inl (Or.inl (lt_of_not_ge h1)))
    · intro i u; by_contra h2; exact h (Or.inl (Or.inr ⟨i, u, lt_of_not_ge h2⟩))
    · by_contra h3; exact h (Or.inr (lt_of_not_ge h3))
  have h12 : μ.real B1 + μ.real B2 ≤ 5 * Real.exp (-42 * ((n : ℝ) + 1)) :=
    grid_energy_residual_tail hμ n
  have h3 : μ.real B3 ≤ 2 * Real.exp (-42 * ((n : ℝ) + 1)) := by
    have hlt : (0 : unitInterval) < halfPt := by change (0 : ℝ) < 1 / 2; norm_num
    have hlaw := wiener_inc_hasLaw hμ hlt
    let a : ℝ := (Real.sqrt (1 / 2 : ℝ))⁻¹ * ((K : ℝ) / 200 + 10000)
    have ha : 0 ≤ a := by positivity
    have hfm : Measurable (fun X : Paths =>
        (Real.sqrt (halfPt.val - (0 : unitInterval).val))⁻¹ * (X.val halfPt - X.val 0)) :=
      measurable_const.mul ((measurable_paths_eval halfPt).sub (measurable_paths_eval 0))
    have hset : MeasurableSet {x : ℝ | a < |x|} :=
      continuous_abs.measurable measurableSet_Ioi
    have heq : μ.real B3 = (gaussianReal 0 1).real {x : ℝ | a < |x|} := by
      rw [← hlaw.map_eq, measureReal_map_apply hfm hset]
      congr 1; ext X
      have hsr : 0 < (Real.sqrt (1 / 2 : ℝ))⁻¹ := by positivity
      change (K : ℝ) / 200 + 10000 < |X.val halfPt| ↔
        a < |(Real.sqrt ((1 / 2 : ℝ) - 0))⁻¹ * (X.val halfPt - X.val 0)|
      rw [sub_zero, X.2, sub_zero, abs_mul, abs_of_pos hsr]
      exact ⟨fun h => mul_lt_mul_of_pos_left h hsr, fun h => lt_of_mul_lt_mul_left h hsr.le⟩
    rw [heq]
    have hst := ENNReal.toReal_mono ENNReal.ofReal_ne_top (stdGaussian_abs_tail ha)
    rw [ENNReal.toReal_ofReal (by positivity)] at hst
    refine (hst : (gaussianReal 0 1).real {x | a < |x|} ≤ _).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have ha2 : a ^ 2 = 2 * ((K : ℝ) / 200 + 10000) ^ 2 := by
      simp only [a, mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      ring
    have hKr : (K : ℝ) = (n : ℝ) + 1 := by simp [K]
    rw [ha2, hKr]
    have hn0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    nlinarith [sq_nonneg (((n : ℝ) + 1) / 200), sq_nonneg (10000 : ℝ)]
  calc μ.real (bufGood n)ᶜ
      ≤ μ.real (B1 ∪ B2 ∪ B3) := measureReal_mono hsub
    _ ≤ μ.real (B1 ∪ B2) + μ.real B3 := measureReal_union_le _ _
    _ ≤ μ.real B1 + μ.real B2 + μ.real B3 :=
      add_le_add (measureReal_union_le (μ := μ) B1 B2) le_rfl
    _ ≤ 7 * Real.exp (-42 * ((n : ℝ) + 1)) := by linarith

/-- Sub-grid of `[0, 1]` containing `0`, `1`, and all rescaled breakpoints `(k/K - τ)/(1 - τ)`. -/
noncomputable def shiftedGrid (K : ℕ) (hK : 0 < K) (τ : unitInterval) (hτ : τ.val ≤ 1 / 2) :
    Σ m : ℕ, PartGrid m := by
  classical
  let T : ℝ := 1 - τ.val
  have hT : 0 < T := by linarith
  let gK := unifGrid K hK
  let S : Finset unitInterval := insert 0 (insert 1
    ((Finset.univ : Finset (Fin (K + 1))).biUnion fun k =>
      if h : τ.val < (gK.pts k).val ∧ (gK.pts k).val < 1 then
        {⟨((gK.pts k).val - τ.val) / T,
          div_nonneg (by linarith [h.1]) hT.le,
          (div_le_one hT).mpr (by simp only [T]; linarith [h.2])⟩}
      else ∅))
  have h0S : (0 : unitInterval) ∈ S := Finset.mem_insert_self 0 _
  have h1S : (1 : unitInterval) ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
  have hcard : 2 ≤ S.card := by
    have hsub : ({0, 1} : Finset unitInterval) ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact h0S
      · rw [Finset.mem_singleton.mp hx']; exact h1S
    have hc2 : ({0, 1} : Finset unitInterval).card = 2 :=
      Finset.card_pair (by intro h; have := congrArg Subtype.val h; norm_num at this)
    exact hc2 ▸ Finset.card_le_card hsub
  let m : ℕ := S.card - 1
  have hm : S.card = m + 1 := by omega
  let emb := S.orderEmbOfFin hm
  refine ⟨m, emb, ?_, ?_, emb.strictMono⟩
  · apply le_antisymm
    · obtain ⟨j, hj⟩ := (Finset.range_orderEmbOfFin S hm).symm.subset h0S |> Set.mem_range.mp
      rw [← hj]; exact emb.monotone (Fin.zero_le j)
    · exact (emb 0).2.1
  · ext
    refine le_antisymm (emb (Fin.last m)).2.2 ?_
    obtain ⟨j, hj⟩ := (Finset.range_orderEmbOfFin S hm).symm.subset h1S |> Set.mem_range.mp
    have hle : emb j ≤ emb (Fin.last m) := emb.monotone (Fin.le_last j)
    rw [hj] at hle; exact hle

lemma shiftedGrid_mem_bin (K : ℕ) (hK : 0 < K) (τ : unitInterval) (hτ : τ.val ≤ 1 / 2)
    (j : Fin (shiftedGrid K hK τ hτ).1) :
    ∃ i : Fin K,
      ((unifGrid K hK).pts i.castSucc).val ≤
        (shiftUnit τ ((shiftedGrid K hK τ hτ).2.pts j.castSucc)).val ∧
      (shiftUnit τ ((shiftedGrid K hK τ hτ).2.pts j.succ)).val ≤
        ((unifGrid K hK).pts i.succ).val := by
  classical
  let g' := (shiftedGrid K hK τ hτ).2
  let gK := unifGrid K hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  let T : ℝ := 1 - τ.val
  have hT : 0 < T := by linarith
  let sa : ℝ := (shiftUnit τ (g'.pts j.castSucc)).val
  let sb : ℝ := (shiftUnit τ (g'.pts j.succ)).val
  have hab : sa < sb := by
    have : (g'.pts j.castSucc).val < (g'.pts j.succ).val := g'.hmono Fin.castSucc_lt_succ
    change τ.val + T * (g'.pts j.castSucc).val < τ.val + T * (g'.pts j.succ).val
    nlinarith
  have hsa0 : 0 ≤ sa := (shiftUnit τ (g'.pts j.castSucc)).2.1
  have hsb1 : sb ≤ 1 := (shiftUnit τ (g'.pts j.succ)).2.2
  have hsa_lt1 : sa < 1 := hab.trans_le hsb1
  let idx : ℕ := Nat.floor (sa * (K : ℝ))
  have hidx : idx < K := by
    have : (idx : ℝ) < (K : ℝ) := (Nat.floor_le (mul_nonneg hsa0 hKpos.le)).trans_lt
      (by nlinarith)
    exact_mod_cast this
  refine ⟨⟨idx, hidx⟩, ?_, ?_⟩
  · change (idx : ℝ) / (K : ℝ) ≤ sa
    rw [div_le_iff₀ hKpos]
    exact Nat.floor_le (mul_nonneg hsa0 hKpos.le)
  · have hps : ((unifGrid K hK).pts (⟨idx, hidx⟩ : Fin K).succ).val =
        ((idx : ℝ) + 1) / (K : ℝ) := by simp [unifGrid, Fin.succ]
    rw [hps]; change sb ≤ ((idx : ℝ) + 1) / (K : ℝ)
    by_contra hgt
    have hlt_sb : ((idx : ℝ) + 1) / (K : ℝ) < sb := lt_of_not_ge hgt
    let k : Fin (K + 1) := ⟨idx + 1, Nat.succ_lt_succ hidx⟩
    have hgk : (gK.pts k).val = ((idx : ℝ) + 1) / (K : ℝ) := by simp [gK, unifGrid, k]
    have hsa_gk : sa < (gK.pts k).val := by
      rw [hgk, lt_div_iff₀ hKpos]; exact Nat.lt_floor_add_one _
    have hτ_gk : τ.val < (gK.pts k).val :=
      (le_add_of_nonneg_right (mul_nonneg hT.le (g'.pts j.castSucc).2.1)).trans_lt hsa_gk
    have hgk_lt1 : (gK.pts k).val < 1 := (hgk ▸ hlt_sb).trans_le hsb1
    let r : unitInterval := ⟨((gK.pts k).val - τ.val) / T,
      div_nonneg (by linarith) hT.le, (div_le_one hT).mpr (by simp only [T]; linarith)⟩
    have hr_mem : ∃ q : Fin ((shiftedGrid K hK τ hτ).1 + 1), g'.pts q = r := by
      let S : Finset unitInterval := insert 0 (insert 1
        ((Finset.univ : Finset (Fin (K + 1))).biUnion fun k' =>
          if h : τ.val < (gK.pts k').val ∧ (gK.pts k').val < 1 then
            {⟨((gK.pts k').val - τ.val) / T,
              div_nonneg (by linarith [h.1]) hT.le,
              (div_le_one hT).mpr (by simp only [T]; linarith [h.2])⟩}
          else ∅))
      have hrS : r ∈ S := by
        refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
        refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, ?_⟩
        rw [dif_pos ⟨hτ_gk, hgk_lt1⟩]
        exact Finset.mem_singleton_self r
      have hrange := Finset.range_orderEmbOfFin S
        (show S.card = (shiftedGrid K hK τ hτ).1 + 1 from by
          change S.card = S.card - 1 + 1
          have : 0 < S.card := Finset.card_pos.mpr ⟨r, hrS⟩
          omega)
      exact Set.mem_range.mp (hrange.symm ▸ hrS)
    obtain ⟨q, hq⟩ := hr_mem
    have haj_r : g'.pts j.castSucc < r := by
      change (g'.pts j.castSucc).val < ((gK.pts k).val - τ.val) / T
      rw [lt_div_iff₀ hT]
      have : sa = τ.val + T * (g'.pts j.castSucc).val := rfl
      linarith
    have hr_bj : r < g'.pts j.succ := by
      change ((gK.pts k).val - τ.val) / T < (g'.pts j.succ).val
      rw [div_lt_iff₀ hT]
      have : sb = τ.val + T * (g'.pts j.succ).val := rfl
      linarith [hgk ▸ hlt_sb]
    rw [← hq] at haj_r hr_bj
    have h1 : j.castSucc < q := g'.hmono.lt_iff_lt.mp haj_r
    have h2 : q < j.succ := g'.hmono.lt_iff_lt.mp hr_bj
    have : j.val < q.val := h1
    have : q.val < j.val + 1 := h2
    omega

lemma harnack_caseA {μ : Measure Paths} (hμ : IsWienerLaw μ) (n : ℕ)
    {X : Paths} (hX : X ∈ bufGood n)
    (τ : unitInterval) (hτ : τ.val ≤ 1 / 2)
    {z : ℝ} (hz : z ∈ Set.Icc (-179 : ℝ) 179) :
    let T : ℝ := 1 - τ.val
    μ.real {w : Paths | ∀ t : unitInterval, |w.val t| < 4} *
        Real.exp (-5553900 - (4743 / 100 : ℝ) * ((n : ℝ) + 1)) ≤
      μ.real {V : Paths |
        (∀ r : unitInterval,
          |z + Real.sqrt T * V.val r - (X.val (shiftUnit τ r) - X.val τ)| < 240) ∧
        z + Real.sqrt T * V.val 1 - (X.val 1 - X.val τ) ∈ Set.Ioo (120 : ℝ) 180} := by
  classical
  have := hμ.1
  let K : ℕ := n + 1
  have hK : 0 < K := Nat.succ_pos n
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  let T : ℝ := 1 - τ.val
  have hT : 1 / 2 ≤ T := by simp only [T]; linarith
  have hTpos : 0 < T := by linarith
  have hTle1 : T ≤ 1 := by simp only [T]; linarith [τ.2.1]
  have hsrT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTpos
  have hsrT_le1 : Real.sqrt T ≤ 1 := Real.sqrt_le_one.mpr hTle1
  let gK := unifGrid K hK
  let P : Paths := plInterp K hK X
  have hres : ∀ t : unitInterval, |X.val t - P.val t| ≤ 25 :=
    plInterp_residual_le K hK X hX.2.1
  have hP1 : P.val 1 = X.val 1 := by
    have hl : gK.pts (Fin.last K) = 1 := gK.hlast
    rw [← hl, plInterp_pts, hl]
  let h : Paths :=
    ⟨⟨fun r => (Real.sqrt T)⁻¹ * (P.val (shiftUnit τ r) - P.val τ + r.val * (150 - z)),
      continuous_const.mul (((P.val.continuous.comp (shiftUnit_continuous τ)).sub
        continuous_const).add (continuous_subtype_val.mul continuous_const))⟩,
      by
        have hs0 : shiftUnit τ 0 = τ := by ext; simp [shiftUnit]
        change (Real.sqrt T)⁻¹ * (P.val (shiftUnit τ 0) - P.val τ + (0 : ℝ) * (150 - z)) = 0
        simp [hs0]⟩
  let m : ℕ := (shiftedGrid K hK τ hτ).1
  let g' : PartGrid m := (shiftedGrid K hK τ hτ).2
  have hbin := fun j : Fin m => shiftedGrid_mem_bin K hK τ hτ j
  let binOf : Fin m → Fin K := fun j => Classical.choose (hbin j)
  have hbin_spec : ∀ j : Fin m,
      (gK.pts (binOf j).castSucc).val ≤ (shiftUnit τ (g'.pts j.castSucc)).val ∧
        (shiftUnit τ (g'.pts j.succ)).val ≤ (gK.pts (binOf j).succ).val :=
    fun j => Classical.choose_spec (hbin j)
  let slope : Fin K → ℝ := fun i =>
    (X.val (gK.pts i.succ) - X.val (gK.pts i.castSucc)) * (K : ℝ)
  have hP_aff : ∀ (i : Fin K) (s : unitInterval),
      (gK.pts i.castSucc).val ≤ s.val → s.val ≤ (gK.pts i.succ).val →
      P.val s = X.val (gK.pts i.castSucc) + (s.val - (i.val : ℝ) / (K : ℝ)) * slope i := by
    intro i s hs0 hs1
    rw [plInterp_on_bin K hK X i hs0 hs1]
    simp only [slope]
    have hKne : (K : ℝ) ≠ 0 := hKpos.ne'
    field_simp; ring
  have hh_lin : IsGridLinear g' h := by
    intro j u
    let i := binOf j
    obtain ⟨ha0, hb1⟩ := hbin_spec j
    let a := g'.pts j.castSucc
    let b := g'.pts j.succ
    let c := g'.interp j u
    have hc_eq : (shiftUnit τ c).val =
        (1 - u.val) * (shiftUnit τ a).val + u.val * (shiftUnit τ b).val := by
      change τ.val + (1 - τ.val) * (g'.interp j u).val =
        (1 - u.val) * (τ.val + (1 - τ.val) * a.val) + u.val * (τ.val + (1 - τ.val) * b.val)
      rw [g'.interp_val]; dsimp only [a, b, PartGrid.len]; ring
    have hca : (shiftUnit τ a).val ≤ (shiftUnit τ c).val := by
      rw [hc_eq]
      have : (shiftUnit τ a).val ≤ (shiftUnit τ b).val := by
        simp only [shiftUnit]
        have : a.val ≤ b.val := (g'.hmono Fin.castSucc_lt_succ).le
        nlinarith
      nlinarith [u.2.1, u.2.2]
    have hcb : (shiftUnit τ c).val ≤ (shiftUnit τ b).val := by
      rw [hc_eq]
      have : (shiftUnit τ a).val ≤ (shiftUnit τ b).val := by
        simp only [shiftUnit]
        have : a.val ≤ b.val := (g'.hmono Fin.castSucc_lt_succ).le
        nlinarith
      nlinarith [u.2.1, u.2.2]
    have hPa := hP_aff i (shiftUnit τ a) ha0 (hca.trans (hcb.trans hb1))
    have hPb := hP_aff i (shiftUnit τ b) (ha0.trans (hca.trans hcb)) hb1
    have hPc := hP_aff i (shiftUnit τ c) (ha0.trans hca) (hcb.trans hb1)
    change (Real.sqrt T)⁻¹ * (P.val (shiftUnit τ c) - P.val τ + c.val * (150 - z)) =
      (1 - u.val) * ((Real.sqrt T)⁻¹ * (P.val (shiftUnit τ a) - P.val τ + a.val * (150 - z))) +
        u.val * ((Real.sqrt T)⁻¹ * (P.val (shiftUnit τ b) - P.val τ + b.val * (150 - z)))
    have hcv : c.val = (1 - u.val) * a.val + u.val * b.val := rfl
    rw [hPa, hPb, hPc, hc_eq, hcv]; ring
  have hE_bound : gridEnergy g' h ≤ (9486 / 100 : ℝ) * ((n : ℝ) + 1) + 11107800 := by
    have hterm : ∀ j : Fin m,
        (h.val (g'.pts j.succ) - h.val (g'.pts j.castSucc)) ^ 2 / g'.len j ≤
          ((102 / 100 : ℝ) * (slope (binOf j)) ^ 2 + 51 * ((150 - z) / T) ^ 2) *
            (T * g'.len j) := by
      intro j
      let i := binOf j
      obtain ⟨ha0, hb1⟩ := hbin_spec j
      let a := g'.pts j.castSucc; let b := g'.pts j.succ
      have hab : (shiftUnit τ a).val ≤ (shiftUnit τ b).val := by
        simp only [shiftUnit]
        have : a.val ≤ b.val := (g'.hmono Fin.castSucc_lt_succ).le
        nlinarith
      have hPa := hP_aff i (shiftUnit τ a) ha0 (hab.trans hb1)
      have hPb := hP_aff i (shiftUnit τ b) (ha0.trans hab) hb1
      have hdiff : h.val b - h.val a =
          Real.sqrt T * g'.len j * (slope i + (150 - z) / T) := by
        change (Real.sqrt T)⁻¹ * (P.val (shiftUnit τ b) - P.val τ + b.val * (150 - z)) -
          (Real.sqrt T)⁻¹ * (P.val (shiftUnit τ a) - P.val τ + a.val * (150 - z)) = _
        rw [hPa, hPb]
        have hsdiff : (shiftUnit τ b).val - (shiftUnit τ a).val = T * g'.len j := by
          simp only [shiftUnit, PartGrid.len, T]; ring
        have hbdiff : b.val - a.val = g'.len j := rfl
        have hsq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hTpos.le
        have hne : Real.sqrt T ≠ 0 := hsrT.ne'
        have hTne : T ≠ 0 := hTpos.ne'
        have h1 : (Real.sqrt T)⁻¹ *
              (X.val (gK.pts i.castSucc) +
                  ((shiftUnit τ b).val - (i.val : ℝ) / (K : ℝ)) * slope i -
                P.val τ + b.val * (150 - z)) -
            (Real.sqrt T)⁻¹ *
              (X.val (gK.pts i.castSucc) +
                  ((shiftUnit τ a).val - (i.val : ℝ) / (K : ℝ)) * slope i -
                P.val τ + a.val * (150 - z)) =
            (Real.sqrt T)⁻¹ * (T * g'.len j * slope i + g'.len j * (150 - z)) := by
          rw [← hsdiff, ← hbdiff]; ring
        rw [h1]
        have h2 : (Real.sqrt T)⁻¹ * (T * g'.len j * slope i + g'.len j * (150 - z)) =
            Real.sqrt T * g'.len j * (slope i + (150 - z) / T) := by
          field_simp; rw [Real.sq_sqrt hTpos.le]
        exact h2
      have hlj : 0 < g'.len j := g'.len_pos j
      have heq : (h.val b - h.val a) ^ 2 / g'.len j =
          (slope i + (150 - z) / T) ^ 2 * (T * g'.len j) := by
        rw [hdiff, mul_pow, mul_pow, Real.sq_sqrt hTpos.le]
        field_simp
      rw [heq]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : 0 ≤ ((1 / 10 : ℝ) * Real.sqrt 2 * slope i -
          5 * Real.sqrt 2 * ((150 - z) / T)) ^ 2 := sq_nonneg _
      nlinarith [sq_nonneg (slope i - 50 * ((150 - z) / T))]
    have hbin_sum : ∀ i : Fin K,
        (∑ j : Fin m, if binOf j = i then T * g'.len j else 0) ≤ gK.len i := by
      intro i
      have hpart : ∀ r : ℕ, (hr : r ≤ m) →
          (∑ j : Fin m, if j.val < r ∧ binOf j = i then T * g'.len j else 0) ≤
            max 0 (min (gK.pts i.succ).val (shiftUnit τ (g'.pts ⟨r, Nat.lt_succ_of_le hr⟩)).val -
              (gK.pts i.castSucc).val) := by
        intro r hr
        induction r with
        | zero => simp
        | succ q ih =>
          have hqm : q < m := Nat.lt_of_succ_le hr
          let jq : Fin m := ⟨q, hqm⟩
          have hstep : ∀ j : Fin m,
              (if j.val < q + 1 ∧ binOf j = i then T * g'.len j else 0) =
              (if j.val < q ∧ binOf j = i then T * g'.len j else 0) +
                (if j = jq then (if binOf jq = i then T * g'.len jq else 0) else 0) := by
            intro j
            rcases lt_trichotomy j.val q with h1 | h2 | h3
            · have hne : j ≠ jq := Fin.ne_of_val_ne h1.ne
              simp [h1, show j.val < q + 1 by omega, hne]
            · have he : j = jq := Fin.ext h2
              subst he; simp [jq]
            · have hne : j ≠ jq := Fin.ne_of_val_ne h3.ne'
              simp [show ¬ j.val < q by omega, show ¬ j.val < q + 1 by omega, hne]
          simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
          have hih := ih hqm.le
          let sa : ℝ := (shiftUnit τ (g'.pts jq.castSucc)).val
          let sb : ℝ := (shiftUnit τ (g'.pts jq.succ)).val
          have hsdiff : sb - sa = T * g'.len jq := by
            simp only [sa, sb, shiftUnit, PartGrid.len, T]; ring
          have hsab : sa ≤ sb := by linarith [mul_pos hTpos (g'.len_pos jq)]
          change _ ≤ max 0 (min (gK.pts i.succ).val sb - (gK.pts i.castSucc).val)
          change _ ≤ max 0 (min (gK.pts i.succ).val sa - (gK.pts i.castSucc).val) at hih
          by_cases hbi : binOf jq = i
          · rw [if_pos hbi]
            obtain ⟨ha0, hb1⟩ := hbi ▸ hbin_spec jq
            rw [min_eq_right (hsab.trans hb1), max_eq_right (by linarith)] at hih
            rw [min_eq_right hb1, max_eq_right (by linarith)]
            linarith
          · rw [if_neg hbi, add_zero]
            exact hih.trans (max_le_max_left 0 (sub_le_sub_right (min_le_min_left _ hsab) _))
      have hall : (∑ j : Fin m, if binOf j = i then T * g'.len j else 0) =
          ∑ j : Fin m, if j.val < m ∧ binOf j = i then T * g'.len j else 0 :=
        Finset.sum_congr rfl fun j _ => by simp [j.isLt]
      rw [hall]
      refine (hpart m le_rfl).trans ?_
      refine max_le (gK.len_pos i).le ?_
      have := min_le_left (gK.pts i.succ).val (shiftUnit τ (g'.pts ⟨m, Nat.lt_succ_self m⟩)).val
      unfold PartGrid.len; linarith
    have htot_len : ∑ j : Fin m, T * g'.len j = T := by
      rw [← Finset.mul_sum]
      have htel : ∑ j : Fin m, g'.len j = 1 := by
        let f : ℕ → ℝ := fun k => if hk : k < m + 1 then (g'.pts ⟨k, hk⟩).val else 0
        have hf : ∀ j : Fin m, g'.len j = f (j.val + 1) - f j.val := fun j => by
          simp only [PartGrid.len, f, dif_pos (Nat.succ_lt_succ j.isLt),
            dif_pos (Nat.lt_succ_of_lt j.isLt)]
          rfl
        simp_rw [hf]
        rw [Fin.sum_univ_eq_sum_range (fun k => f (k + 1) - f k), Finset.sum_range_sub]
        simp only [f, dif_pos (Nat.lt_succ_self m), dif_pos (Nat.zero_lt_succ m)]
        change (g'.pts (Fin.last m)).val - (g'.pts 0).val = 1
        rw [g'.hlast, g'.h0]; norm_num
      rw [htel, mul_one]
    have hslope_sum : ∑ i : Fin K, (slope i) ^ 2 * gK.len i =
        ∑ i : Fin K, (gridInc gK X i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hlen : gK.len i = 1 / (K : ℝ) := unifGrid_len hK i
      have hKne : (K : ℝ) ≠ 0 := hKpos.ne'
      dsimp only [slope, gridInc]
      rw [hlen, one_div, Real.sqrt_inv, inv_inv, mul_pow, mul_pow, Real.sq_sqrt hKpos.le]
      field_simp
    calc gridEnergy g' h
        ≤ ∑ j : Fin m, ((102 / 100 : ℝ) * (slope (binOf j)) ^ 2 + 51 * ((150 - z) / T) ^ 2) *
            (T * g'.len j) := Finset.sum_le_sum fun j _ => hterm j
      _ = (102 / 100 : ℝ) * (∑ j : Fin m, (slope (binOf j)) ^ 2 * (T * g'.len j)) +
            51 * ((150 - z) / T) ^ 2 * (∑ j : Fin m, T * g'.len j) := by
          simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      _ = (102 / 100 : ℝ) *
            (∑ i : Fin K, (slope i) ^ 2 * (∑ j : Fin m, if binOf j = i then T * g'.len j else 0)) +
            51 * (150 - z) ^ 2 / T := by
          congr 1
          · congr 1
            have : ∀ j : Fin m, (slope (binOf j)) ^ 2 * (T * g'.len j) =
                ∑ i : Fin K, (slope i) ^ 2 * (if binOf j = i then T * g'.len j else 0) :=
              fun j => by simp
            simp_rw [this, Finset.mul_sum]; exact Finset.sum_comm
          · rw [htot_len, div_pow]; have := hTpos.ne'; field_simp
      _ ≤ (102 / 100 : ℝ) * (∑ i : Fin K, (slope i) ^ 2 * gK.len i) + 51 * 330 ^ 2 / (1 / 2) := by
          refine add_le_add (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hbin_sum i) (sq_nonneg _))
            (by norm_num)) ?_
          have h150 : (150 - z) ^ 2 ≤ 330 ^ 2 := by nlinarith [hz.1, hz.2]
          calc 51 * (150 - z) ^ 2 / T ≤ 51 * 330 ^ 2 / T := by gcongr
            _ ≤ 51 * 330 ^ 2 / (1 / 2) :=
                div_le_div_of_nonneg_left (by norm_num) (by norm_num) hT
      _ ≤ (102 / 100 : ℝ) * (93 * ((n : ℝ) + 1)) + 11107800 := by
          rw [hslope_sum]
          have h1 : ∑ i : Fin K, (gridInc gK X i) ^ 2 ≤ 93 * ((n : ℝ) + 1) := by
            simpa [K] using hX.1
          linarith
      _ = (9486 / 100 : ℝ) * ((n : ℝ) + 1) + 11107800 := by ring
  have hsub : {V : Paths | ∀ r : unitInterval, |V.val r - h.val r| < 4} ⊆
      {V : Paths |
        (∀ r : unitInterval,
          |z + Real.sqrt T * V.val r - (X.val (shiftUnit τ r) - X.val τ)| < 240) ∧
        z + Real.sqrt T * V.val 1 - (X.val 1 - X.val τ) ∈ Set.Ioo (120 : ℝ) 180} := by
    intro V hV
    have hident : ∀ r : unitInterval,
        z + Real.sqrt T * V.val r - (X.val (shiftUnit τ r) - X.val τ) =
          ((1 - r.val) * z + r.val * 150) + Real.sqrt T * (V.val r - h.val r) -
            (X.val (shiftUnit τ r) - P.val (shiftUnit τ r)) + (X.val τ - P.val τ) := by
      intro r
      have hh_eq : Real.sqrt T * h.val r =
          P.val (shiftUnit τ r) - P.val τ + r.val * (150 - z) := by
        change Real.sqrt T * ((Real.sqrt T)⁻¹ *
          (P.val (shiftUnit τ r) - P.val τ + r.val * (150 - z))) = _
        rw [← mul_assoc, mul_inv_cancel₀ hsrT.ne', one_mul]
      linarith
    have herr : ∀ r : unitInterval, |Real.sqrt T * (V.val r - h.val r)| < 4 := fun r => by
      rw [abs_mul, abs_of_pos hsrT]
      calc Real.sqrt T * |V.val r - h.val r|
          ≤ 1 * |V.val r - h.val r| := mul_le_mul_of_nonneg_right hsrT_le1 (abs_nonneg _)
        _ < 4 := by linarith [hV r]
    refine ⟨fun r => ?_, ?_⟩
    · rw [hident r]
      have hlin : |(1 - r.val) * z + r.val * 150| ≤ 179 := by
        rw [abs_le]
        exact ⟨by nlinarith [hz.1, r.2.1, r.2.2], by nlinarith [hz.2, r.2.1, r.2.2]⟩
      have he := abs_lt.mp (herr r)
      have hr1 := abs_le.mp (hres (shiftUnit τ r))
      have hr2 := abs_le.mp (hres τ)
      have hl := abs_le.mp hlin
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · have hs1 : shiftUnit τ 1 = 1 := by ext; simp [shiftUnit]
      have hid1 := hident 1
      rw [hs1, hP1, sub_self, show (1 : unitInterval).val = 1 from rfl, one_mul] at hid1
      have he := abs_lt.mp (herr 1)
      have hr2 := abs_le.mp (hres τ)
      exact ⟨by linarith, by linarith⟩
  have hcm := wiener_cm_lower hμ g' hh_lin 4
  calc μ.real {w : Paths | ∀ t : unitInterval, |w.val t| < 4} *
          Real.exp (-5553900 - (4743 / 100 : ℝ) * ((n : ℝ) + 1))
      ≤ Real.exp (-(gridEnergy g' h) / 2) *
          μ.real {w : Paths | ∀ t : unitInterval, |w.val t| < 4} := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) measureReal_nonneg
    _ ≤ μ.real {V : Paths | ∀ r : unitInterval, |V.val r - h.val r| < 4} := hcm
    _ ≤ _ := measureReal_mono hsub

def scaleUnit (τ : unitInterval) (u : unitInterval) : unitInterval :=
  ⟨τ.val * u.val, mul_nonneg τ.2.1 u.2.1,
    (mul_le_of_le_one_right τ.2.1 u.2.2).trans τ.2.2⟩

/-- Markov split of `μ` at a deterministic time `τ ∈ (0, 1)`: the rescaled left and right blocks
are independent with law `μ.prod μ`. -/
lemma wiener_two_split_map {μ : Measure Paths} (hμ : IsWienerLaw μ)
    (τ : unitInterval) (h0 : 0 < τ.val) (h1 : τ.val < 1) :
    let g := twoGrid τ h0 h1
    μ.map (fun w : Paths => (gridBlock g w 0, gridBlock g w 1)) = μ.prod μ := by
  have := hμ.1
  let g := twoGrid τ h0 h1
  have hmap := wiener_gridBlocks_map hμ g
  let pairOf : (Fin 2 → Paths) → Paths × Paths := fun f => (f 0, f 1)
  have hpm : Measurable pairOf := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hgb_m : Measurable (gridBlock g) := measurable_pi_lambda _ fun i =>
    measurable_toPaths fun u =>
      measurable_const.mul ((measurable_paths_eval _).sub (measurable_paths_eval _))
  dsimp only
  have hcomp : (fun w : Paths => (gridBlock g w 0, gridBlock g w 1)) = pairOf ∘ gridBlock g := rfl
  rw [hcomp, ← Measure.map_map hpm hgb_m, hmap]
  exact (measurePreserving_finTwoArrow μ).map_eq

lemma twoGrid_blocks_eval (τ : unitInterval) (h0 : 0 < τ.val) (h1 : τ.val < 1) (w : Paths) :
    let g := twoGrid τ h0 h1
    (∀ u : unitInterval, w.val (scaleUnit τ u) = Real.sqrt τ.val * (gridBlock g w 0).val u) ∧
      (∀ r : unitInterval, w.val (shiftUnit τ r) - w.val τ =
        Real.sqrt (1 - τ.val) * (gridBlock g w 1).val r) := by
  let g := twoGrid τ h0 h1
  have hl0 : g.len 0 = τ.val := by change τ.val - 0 = τ.val; ring
  have hl1 : g.len 1 = 1 - τ.val := by change 1 - τ.val = 1 - τ.val; rfl
  refine ⟨fun u => ?_, fun r => ?_⟩
  · have hi : g.interp 0 u = scaleUnit τ u := by
      ext; change (1 - u.val) * 0 + u.val * τ.val = τ.val * u.val; ring
    have hne : Real.sqrt τ.val ≠ 0 := (Real.sqrt_pos.mpr h0).ne'
    change w.val (scaleUnit τ u) = Real.sqrt τ.val *
      ((Real.sqrt (g.len 0))⁻¹ * (w.val (g.interp 0 u) - w.val 0))
    rw [hl0, hi, w.2, sub_zero, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  · have hi : g.interp 1 r = shiftUnit τ r := by
      ext; change (1 - r.val) * τ.val + r.val * 1 = τ.val + (1 - τ.val) * r.val; ring
    have hne : Real.sqrt (1 - τ.val) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr h1)).ne'
    change w.val (shiftUnit τ r) - w.val τ = Real.sqrt (1 - τ.val) *
      ((Real.sqrt (g.len 1))⁻¹ * (w.val (g.interp 1 r) - w.val τ))
    rw [hl1, hi, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

lemma markov_caseA_lower {μ : Measure Paths} (hμ : IsWienerLaw μ)
    (X : Paths) (d q : ℝ) (hq : 0 ≤ q)
    (τ : unitInterval) (hτ : τ.val ≤ 1 / 2)
    (hcaseA : ∀ z ∈ Set.Icc (-179 : ℝ) 179,
      q ≤ μ.real {V : Paths |
        (∀ r : unitInterval,
          |z + Real.sqrt (1 - τ.val) * V.val r - (X.val (shiftUnit τ r) - X.val τ)| < 240) ∧
        z + Real.sqrt (1 - τ.val) * V.val 1 - (X.val 1 - X.val τ) ∈ Set.Ioo (120 : ℝ) 180})
    (_ : Set Paths) (_ : MeasurableSet (Set.univ : Set Paths))
    (_ : True)
    (SL : Set Paths) (hSLm : MeasurableSet SL)
    (hSL_tube : ∀ U ∈ SL,
      (∀ u : unitInterval, |d + Real.sqrt τ.val * U.val u - X.val (scaleUnit τ u)| < 240) ∧
        d + Real.sqrt τ.val * U.val 1 - X.val τ ∈ Set.Icc (-179 : ℝ) 179)
    (h0 : 0 < τ.val) :
    let g := twoGrid τ h0 (by linarith : τ.val < 1)
    q * μ.real {w : Paths | gridBlock g w 0 ∈ SL} ≤
      μ.real {w : Paths | gridBlock g w 0 ∈ SL ∧
        (∀ t : unitInterval, |d + w.val t - X.val t| < 240) ∧
        d + w.val 1 - X.val 1 ∈ Set.Ioo (120 : ℝ) 180} := by
  have := hμ.1
  have h1 : τ.val < 1 := by linarith
  let g := twoGrid τ h0 h1
  let T : ℝ := 1 - τ.val
  let P2 : Set (Paths × Paths) := {p | p.1 ∈ SL ∧
    (∀ r : unitInterval,
      |(d + Real.sqrt τ.val * p.1.val 1 - X.val τ) + Real.sqrt T * p.2.val r -
        (X.val (shiftUnit τ r) - X.val τ)| < 240) ∧
    (d + Real.sqrt τ.val * p.1.val 1 - X.val τ) + Real.sqrt T * p.2.val 1 -
      (X.val 1 - X.val τ) ∈ Set.Ioo (120 : ℝ) 180}
  have hP2m : MeasurableSet P2 := by
    have htube_open : IsOpen {p : Paths × Paths | ∀ r : unitInterval,
        |(d + Real.sqrt τ.val * p.1.val 1 - X.val τ) + Real.sqrt T * p.2.val r -
          (X.val (shiftUnit τ r) - X.val τ)| < 240} := by
      refine Metric.isOpen_iff.mpr fun p hp => ?_
      have hcont : Continuous (fun r : unitInterval =>
          |(d + Real.sqrt τ.val * p.1.val 1 - X.val τ) + Real.sqrt T * p.2.val r -
            (X.val (shiftUnit τ r) - X.val τ)|) :=
        (((continuous_const.add (continuous_const.mul p.2.val.continuous)).sub
          ((X.val.continuous.comp (shiftUnit_continuous τ)).sub continuous_const))).abs
      obtain ⟨r₀, _, hr₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
      set M : ℝ := |(d + Real.sqrt τ.val * p.1.val 1 - X.val τ) + Real.sqrt T * p.2.val r₀ -
        (X.val (shiftUnit τ r₀) - X.val τ)|
      have hM : M < 240 := hp r₀
      refine ⟨(240 - M) / 4, by linarith, fun p' hp' r => ?_⟩
      have hd1 : |p'.1.val 1 - p.1.val 1| < (240 - M) / 4 := by
        rw [← Real.dist_eq]
        exact (ContinuousMap.dist_apply_le_dist 1).trans_lt
          ((le_max_left _ _).trans_lt (Prod.dist_eq (x := p') (y := p) ▸ Metric.mem_ball.mp hp'))
      have hd2 : |p'.2.val r - p.2.val r| < (240 - M) / 4 := by
        rw [← Real.dist_eq]
        exact (ContinuousMap.dist_apply_le_dist r).trans_lt
          ((le_max_right _ _).trans_lt (Prod.dist_eq (x := p') (y := p) ▸ Metric.mem_ball.mp hp'))
      have hsτ : Real.sqrt τ.val ≤ 1 := Real.sqrt_le_one.mpr τ.2.2
      have hsT : Real.sqrt T ≤ 1 := Real.sqrt_le_one.mpr (by simp only [T]; linarith [τ.2.1])
      have hmr : |(d + Real.sqrt τ.val * p.1.val 1 - X.val τ) + Real.sqrt T * p.2.val r -
          (X.val (shiftUnit τ r) - X.val τ)| ≤ M := hr₀ (Set.mem_univ r)
      have he1 : |Real.sqrt τ.val * (p'.1.val 1 - p.1.val 1)| < (240 - M) / 4 := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        nlinarith [abs_nonneg (p'.1.val 1 - p.1.val 1)]
      have he2 : |Real.sqrt T * (p'.2.val r - p.2.val r)| < (240 - M) / 4 := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        nlinarith [abs_nonneg (p'.2.val r - p.2.val r)]
      have hsplit : (d + Real.sqrt τ.val * p'.1.val 1 - X.val τ) + Real.sqrt T * p'.2.val r -
          (X.val (shiftUnit τ r) - X.val τ) =
        ((d + Real.sqrt τ.val * p.1.val 1 - X.val τ) + Real.sqrt T * p.2.val r -
          (X.val (shiftUnit τ r) - X.val τ)) +
        Real.sqrt τ.val * (p'.1.val 1 - p.1.val 1) +
        Real.sqrt T * (p'.2.val r - p.2.val r) := by ring
      rw [hsplit]
      exact abs_lt.mpr
        ⟨by linarith [(abs_le.mp hmr).1, (abs_lt.mp he1).1, (abs_lt.mp he2).1],
          by linarith [(abs_le.mp hmr).2, (abs_lt.mp he1).2, (abs_lt.mp he2).2]⟩
    have hend : Measurable (fun p : Paths × Paths =>
        (d + Real.sqrt τ.val * p.1.val 1 - X.val τ) + Real.sqrt T * p.2.val 1 -
          (X.val 1 - X.val τ)) :=
      (((measurable_const.add (measurable_const.mul
        ((measurable_paths_eval 1).comp measurable_fst))).sub measurable_const).add
        (measurable_const.mul ((measurable_paths_eval 1).comp measurable_snd))).sub measurable_const
    exact (measurable_fst hSLm).inter (htube_open.measurableSet.inter (hend measurableSet_Ioo))
  let splitF : Paths → Paths × Paths := fun w => (gridBlock g w 0, gridBlock g w 1)
  have hsm : Measurable splitF :=
    (measurable_toPaths fun u =>
      measurable_const.mul ((measurable_paths_eval _).sub (measurable_paths_eval _))).prodMk
    (measurable_toPaths fun r =>
      measurable_const.mul ((measurable_paths_eval _).sub (measurable_paths_eval _)))
  have hsp_map : μ.map splitF = μ.prod μ :=
    wiener_two_split_map hμ τ h0 h1
  have hpre_sub : splitF ⁻¹' P2 ⊆
      {w : Paths | gridBlock g w 0 ∈ SL ∧
        (∀ t : unitInterval, |d + w.val t - X.val t| < 240) ∧
        d + w.val 1 - X.val 1 ∈ Set.Ioo (120 : ℝ) 180} := by
    rintro w ⟨hL, hR, hend⟩
    obtain ⟨hevL, hevR⟩ := twoGrid_blocks_eval τ h0 h1 w
    have hwτ : w.val τ = Real.sqrt τ.val * (gridBlock g w 0).val 1 := by
      have hs1 : scaleUnit τ 1 = τ := by ext; simp [scaleUnit]
      simpa [hs1] using hevL 1
    have hw1 : w.val 1 - w.val τ = Real.sqrt T * (gridBlock g w 1).val 1 := by
      have hs1 : shiftUnit τ 1 = 1 := by ext; simp [shiftUnit]
      simpa [hs1] using hevR 1
    refine ⟨hL, fun t => ?_, ?_⟩
    · by_cases ht : t.val ≤ τ.val
      · let u : unitInterval := ⟨t.val / τ.val, div_nonneg t.2.1 h0.le, (div_le_one h0).mpr ht⟩
        have htu : scaleUnit τ u = t := by ext; exact mul_div_cancel₀ t.val h0.ne'
        have := (hSL_tube _ hL).1 u
        rwa [← hevL u, htu] at this
      · have ht' : τ.val ≤ t.val := le_of_not_ge ht
        have hTpos : 0 < T := sub_pos.mpr h1
        let r : unitInterval := ⟨(t.val - τ.val) / T, div_nonneg (by linarith) hTpos.le,
          (div_le_one hTpos).mpr (by simp only [T]; linarith [t.2.2])⟩
        have htr : shiftUnit τ r = t := by
          ext; change τ.val + T * ((t.val - τ.val) / T) = t.val
          rw [mul_div_cancel₀ _ hTpos.ne']; ring
        have hr := hR r
        rw [← hwτ, ← hevR r, htr] at hr
        convert hr using 2; ring
    · rw [← hwτ, ← hw1] at hend
      convert hend using 1; ring
  have hlhs_eq : μ.real {w : Paths | gridBlock g w 0 ∈ SL} = μ.real SL := by
    have : {w : Paths | gridBlock g w 0 ∈ SL} = splitF ⁻¹' (Prod.fst ⁻¹' SL) := rfl
    rw [this, ← measureReal_map_apply hsm (measurable_fst hSLm), hsp_map,
      ← measureReal_map_apply measurable_fst hSLm, Measure.map_fst_prod, measure_univ, one_smul]
  refine le_trans ?_ (measureReal_mono hpre_sub)
  rw [← measureReal_map_apply hsm hP2m, hsp_map, hlhs_eq,
    ← integral_indicator_one hP2m, ← integral_indicator_one hSLm, ← integral_const_mul]
  have hintP2 : Integrable (P2.indicator (1 : Paths × Paths → ℝ)) (μ.prod μ) :=
    (integrable_const (1 : ℝ)).indicator hP2m
  rw [integral_prod (P2.indicator (1 : Paths × Paths → ℝ)) hintP2]
  refine integral_mono_of_nonneg
    (ae_of_all _ fun U => mul_nonneg hq (Set.indicator_nonneg (fun _ _ => by norm_num) U))
    hintP2.integral_prod_left (ae_of_all _ fun U => ?_)
  by_cases hU : U ∈ SL
  · simp only [Set.indicator_of_mem hU, Pi.one_apply, mul_one]
    have hz := (hSL_tube U hU).2
    let SR : Set Paths := {V | (U, V) ∈ P2}
    have hSRm : MeasurableSet SR := (measurable_const.prodMk measurable_id) hP2m
    have hind : (fun V : Paths => P2.indicator (1 : Paths × Paths → ℝ) (U, V)) =
        SR.indicator (1 : Paths → ℝ) := by
      ext V; by_cases h : (U, V) ∈ P2 <;> simp [SR, h]
    rw [hind, integral_indicator_one hSRm]
    refine (hcaseA _ hz).trans (measureReal_mono fun V hV => ⟨hU, hV.1, hV.2⟩)
  · simp only [Set.indicator_of_notMem hU, mul_zero]
    exact integral_nonneg fun V => Set.indicator_nonneg (fun _ _ => by norm_num) (U, V)

lemma half_drift_lower {μ : Measure Paths} (hμ : IsWienerLaw μ)
    (X : Paths) {d : ℝ} (hd : d ∈ Set.Ioo (-240 : ℝ) 240)
    {q : ℝ} (hq : 0 ≤ q)
    (hcaseA : ∀ z ∈ Set.Icc (-179 : ℝ) 179,
      q ≤ μ.real {V : Paths |
        (∀ r : unitInterval,
          |z + Real.sqrt (1 - halfPt.val) * V.val r -
            (X.val (shiftUnit halfPt r) - X.val halfPt)| < 240) ∧
        z + Real.sqrt (1 - halfPt.val) * V.val 1 -
          (X.val 1 - X.val halfPt) ∈ Set.Ioo (120 : ℝ) 180})
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    let E : Set Paths := {W | ∀ s : unitInterval, s.val ≤ 1 / 2 →
      0 < sgn * (-(d + W.val s - X.val s)) ∧ |d + W.val s - X.val s| < 240}
    q * Real.exp (-160 * |X.val halfPt| - 44800) * μ.real E ≤ tubeNum μ X d := by
  have := hμ.1
  have := bridgeLaw_isProb hμ
  have h0 : (0 : ℝ) < halfPt.val := by change (0 : ℝ) < 1 / 2; norm_num
  have h1 : halfPt.val < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  let g := twoGrid halfPt h0 h1
  let SL_mid : Set Paths := {U |
    (∀ u : unitInterval, |d + Real.sqrt halfPt.val * U.val u - X.val (scaleUnit halfPt u)| < 240) ∧
    d + Real.sqrt halfPt.val * U.val 1 - X.val halfPt ∈ Set.Icc (-179 : ℝ) 179}
  let SL_side : Set Paths := {U | ∀ u : unitInterval,
    0 < sgn * (-(d + Real.sqrt halfPt.val * U.val u - X.val (scaleUnit halfPt u))) ∧
      |d + Real.sqrt halfPt.val * U.val u - X.val (scaleUnit halfPt u)| < 240}
  have hopen_tube : IsOpen {U : Paths | ∀ u : unitInterval,
      |d + Real.sqrt halfPt.val * U.val u - X.val (scaleUnit halfPt u)| < 240} := by
    refine Metric.isOpen_iff.mpr fun U hU => ?_
    have hc : Continuous (fun u : unitInterval =>
        |d + Real.sqrt halfPt.val * U.val u - X.val (scaleUnit halfPt u)|) :=
      ((continuous_const.add (continuous_const.mul U.val.continuous)).sub
        (X.val.continuous.comp ((continuous_const.mul continuous_subtype_val).subtype_mk _))).abs
    obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
    set M := |d + Real.sqrt halfPt.val * U.val u₀ - X.val (scaleUnit halfPt u₀)|
    have hM : M < 240 := hU u₀
    refine ⟨(240 - M) / 2, by linarith, fun U' hU' u => ?_⟩
    have hdu : |U'.val u - U.val u| < (240 - M) / 2 := by
      rw [← Real.dist_eq]; exact (ContinuousMap.dist_apply_le_dist u).trans_lt hU'
    have hsr : Real.sqrt halfPt.val ≤ 1 := Real.sqrt_le_one.mpr halfPt.2.2
    have he : |Real.sqrt halfPt.val * (U'.val u - U.val u)| < (240 - M) / 2 := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; nlinarith [abs_nonneg (U'.val u - U.val u)]
    have hmu : |d + Real.sqrt halfPt.val * U.val u - X.val (scaleUnit halfPt u)| ≤ M :=
      hu₀ (Set.mem_univ u)
    have hsp : d + Real.sqrt halfPt.val * U'.val u - X.val (scaleUnit halfPt u) =
        (d + Real.sqrt halfPt.val * U.val u - X.val (scaleUnit halfPt u)) +
          Real.sqrt halfPt.val * (U'.val u - U.val u) := by ring
    rw [hsp]
    exact abs_lt.mpr ⟨by linarith [(abs_le.mp hmu).1, (abs_lt.mp he).1],
      by linarith [(abs_le.mp hmu).2, (abs_lt.mp he).2]⟩
  have hopen_pos : IsOpen {U : Paths | ∀ u : unitInterval,
      0 < sgn * (-(d + Real.sqrt halfPt.val * U.val u - X.val (scaleUnit halfPt u)))} := by
    refine Metric.isOpen_iff.mpr fun U hU => ?_
    have hc : Continuous (fun u : unitInterval =>
        sgn * (-(d + Real.sqrt halfPt.val * U.val u - X.val (scaleUnit halfPt u)))) :=
      continuous_const.mul ((continuous_const.add (continuous_const.mul U.val.continuous)).sub
        (X.val.continuous.comp ((continuous_const.mul continuous_subtype_val).subtype_mk _))).neg
    obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
    set m0 := sgn * (-(d + Real.sqrt halfPt.val * U.val u₀ - X.val (scaleUnit halfPt u₀)))
    have hm0 : 0 < m0 := hU u₀
    refine ⟨m0 / 2, half_pos hm0, fun U' hU' u => ?_⟩
    have hdu : |U'.val u - U.val u| < m0 / 2 := by
      rw [← Real.dist_eq]; exact (ContinuousMap.dist_apply_le_dist u).trans_lt hU'
    have hsr : Real.sqrt halfPt.val ≤ 1 := Real.sqrt_le_one.mpr halfPt.2.2
    have hsgn1 : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have he : |sgn * (-(Real.sqrt halfPt.val * (U'.val u - U.val u)))| < m0 / 2 := by
      rw [abs_mul, hsgn1, one_mul, abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      nlinarith [abs_nonneg (U'.val u - U.val u)]
    have hmu : m0 ≤ sgn * (-(d + Real.sqrt halfPt.val * U.val u - X.val (scaleUnit halfPt u))) :=
      hu₀ (Set.mem_univ u)
    have hsp : sgn * (-(d + Real.sqrt halfPt.val * U'.val u - X.val (scaleUnit halfPt u))) =
        sgn * (-(d + Real.sqrt halfPt.val * U.val u - X.val (scaleUnit halfPt u))) +
          sgn * (-(Real.sqrt halfPt.val * (U'.val u - U.val u))) := by ring
    rw [hsp]; linarith [(abs_lt.mp he).1]
  have hSL_mid_m : MeasurableSet SL_mid :=
    hopen_tube.measurableSet.inter
      (((measurable_const.add (measurable_const.mul (measurable_paths_eval 1))).sub
        measurable_const) measurableSet_Icc)
  have hSL_side_m : MeasurableSet SL_side :=
    (show SL_side = _ ∩ _ from by ext U; exact forall_and) ▸
      hopen_pos.measurableSet.inter hopen_tube.measurableSet
  have hdrift : Real.exp (-160 * |X.val halfPt| - 44800) * μ.real SL_side ≤ μ.real SL_mid := by
    let δ : ℝ := sgn * (80 * Real.sqrt 2)
    have hδ_mul : Real.sqrt halfPt.val * δ = sgn * 80 := by
      have : halfPt.val = 1 / 2 := rfl
      rw [this, one_div, Real.sqrt_inv]
      simp only [δ]
      have hne : Real.sqrt 2 ≠ 0 := by positivity
      field_simp
    have hδ_sq : δ ^ 2 / 2 = 6400 := by
      have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      simp only [δ, mul_pow, hs2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    have hinc_sub : ∀ (ξ : ℝ) (b : Paths),
        blockFromIncBridge (ξ - δ, b) ∈ SL_side → blockFromIncBridge (ξ, b) ∈ SL_mid := by
      intro ξ b hside
      have hshift : ∀ u : unitInterval,
          d + Real.sqrt halfPt.val * (blockFromIncBridge (ξ, b)).val u -
            X.val (scaleUnit halfPt u) =
          (d + Real.sqrt halfPt.val * (blockFromIncBridge (ξ - δ, b)).val u -
            X.val (scaleUnit halfPt u)) + u.val * (sgn * 80) := by
        intro u
        simp only [blockFromIncBridge, ContinuousMap.coe_mk]
        linear_combination u.val * hδ_mul
      refine ⟨fun u => ?_, ?_⟩
      · rw [hshift u]
        obtain ⟨hp, ha⟩ := hside u
        have ha' := abs_lt.mp ha
        rcases hsgn with rfl | rfl
        · exact abs_lt.mpr ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩
        · exact abs_lt.mpr ⟨by nlinarith [u.2.2], by nlinarith [u.2.1]⟩
      · have hs1 : scaleUnit halfPt 1 = halfPt := by ext; simp [scaleUnit]
        have hsh := hshift 1
        rw [hs1, show (1 : unitInterval).val = 1 from rfl, one_mul] at hsh
        rw [hsh]
        obtain ⟨hp, ha⟩ := hside 1
        rw [hs1] at hp ha
        have ha' := abs_lt.mp ha
        rcases hsgn with rfl | rfl
        · exact ⟨by linarith, by linarith⟩
        · exact ⟨by linarith, by linarith⟩
    have hsf := wiener_single_factor hμ
    let A_side : Set (ℝ × Paths) := blockFromIncBridge ⁻¹' SL_side
    let A_mid : Set (ℝ × Paths) := blockFromIncBridge ⁻¹' SL_mid
    have hAsm : MeasurableSet A_side := measurable_blockFromIncBridge hSL_side_m
    have hAmm : MeasurableSet A_mid := measurable_blockFromIncBridge hSL_mid_m
    have hb1_ae : ∀ᵐ b ∂(bridgeLaw μ), b.val 1 = 0 := by
      have hs : MeasurableSet {b : Paths | b.val 1 = 0} :=
        (measurable_paths_eval 1) (measurableSet_singleton 0)
      rw [ae_iff]; change (bridgeLaw μ) {b : Paths | b.val 1 = 0}ᶜ = 0
      unfold bridgeLaw; rw [Measure.map_apply measurable_bridgeMap hs.compl]
      convert measure_empty (μ := μ); ext w
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
      change w.val 1 - 1 * w.val 1 = 0; ring
    conv_lhs => rw [← hsf]
    conv_rhs => rw [← hsf]
    rw [measureReal_map_apply measurable_blockFromIncBridge hSL_side_m,
      measureReal_map_apply measurable_blockFromIncBridge hSL_mid_m,
      ← integral_indicator_one hAsm, ← integral_indicator_one hAmm, ← integral_const_mul]
    have hi1 : Integrable (A_side.indicator (1 : ℝ × Paths → ℝ))
        ((gaussianReal 0 1).prod (bridgeLaw μ)) := (integrable_const 1).indicator hAsm
    have hi2 : Integrable (A_mid.indicator (1 : ℝ × Paths → ℝ))
        ((gaussianReal 0 1).prod (bridgeLaw μ)) := (integrable_const 1).indicator hAmm
    have hps1 := integral_prod_symm (A_side.indicator (1 : ℝ × Paths → ℝ)) hi1
    have hps2 := integral_prod_symm (A_mid.indicator (1 : ℝ × Paths → ℝ)) hi2
    rw [integral_const_mul, hps1, hps2, ← integral_const_mul]
    refine integral_mono_ae (hi1.integral_prod_right.const_mul _) hi2.integral_prod_right ?_
    filter_upwards [hb1_ae] with b hb1
    let Sb : Set ℝ := {ξ | (ξ, b) ∈ A_side}
    let Mb : Set ℝ := {ξ | (ξ, b) ∈ A_mid}
    have hSbm : MeasurableSet Sb := (measurable_id.prodMk measurable_const) hAsm
    have hMbm : MeasurableSet Mb := (measurable_id.prodMk measurable_const) hAmm
    have heq1 : (∫ ξ : ℝ, A_side.indicator (1 : ℝ × Paths → ℝ) (ξ, b) ∂(gaussianReal 0 1)) =
        (gaussianReal 0 1).real Sb := by
      have : (fun ξ => A_side.indicator (1 : ℝ × Paths → ℝ) (ξ, b)) =
          Sb.indicator (1 : ℝ → ℝ) := by ext ξ; by_cases h : (ξ, b) ∈ A_side <;> simp [Sb, h]
      rw [this, integral_indicator_one hSbm]
    have heq2 : (∫ ξ : ℝ, A_mid.indicator (1 : ℝ × Paths → ℝ) (ξ, b) ∂(gaussianReal 0 1)) =
        (gaussianReal 0 1).real Mb := by
      have : (fun ξ => A_mid.indicator (1 : ℝ × Paths → ℝ) (ξ, b)) =
          Mb.indicator (1 : ℝ → ℝ) := by ext ξ; by_cases h : (ξ, b) ∈ A_mid <;> simp [Mb, h]
      rw [this, integral_indicator_one hMbm]
    rw [heq1, heq2]
    have hdl := stdGaussian_drift_lower δ (160 * |X.val halfPt| + 38400) hSbm fun ξ hξ => by
      obtain ⟨hp, _⟩ := hξ 1
      have hs1 : scaleUnit halfPt 1 = halfPt := by ext; simp [scaleUnit]
      have hev : (blockFromIncBridge (ξ, b)).val 1 = ξ := by
        change (1 : ℝ) * ξ + b.val 1 = ξ; rw [hb1]; ring
      rw [hs1, hev] at hp
      have hpr : δ * ξ = 160 * (sgn * (Real.sqrt halfPt.val * ξ)) := by
        have : halfPt.val = 1 / 2 := rfl
        rw [this, one_div, Real.sqrt_inv]; simp only [δ]
        have hne : Real.sqrt 2 ≠ 0 := by positivity
        field_simp; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
      rw [hpr]
      have hx := abs_le.mp (le_refl |X.val halfPt|)
      rcases hsgn with rfl | rfl <;> linarith [hd.1, hd.2, hx.1, hx.2]
    have hexp_eq : -(160 * |X.val halfPt| + 38400) - δ ^ 2 / 2 =
        -160 * |X.val halfPt| - 44800 := by rw [hδ_sq]; ring
    rw [hexp_eq] at hdl
    exact hdl.trans (measureReal_mono fun ξ hξ => hinc_sub ξ b hξ)
  have hmark := markov_caseA_lower
    hμ X d q hq halfPt le_rfl hcaseA Set.univ MeasurableSet.univ trivial
    SL_mid hSL_mid_m (fun _ h => h) h0
  have hL_eq : μ.real {w : Paths | gridBlock g w 0 ∈ SL_mid} = μ.real SL_mid := by
    let splitF : Paths → Paths × Paths := fun w => (gridBlock g w 0, gridBlock g w 1)
    have hsm : Measurable splitF :=
      (measurable_toPaths fun u =>
        measurable_const.mul ((measurable_paths_eval _).sub (measurable_paths_eval _))).prodMk
      (measurable_toPaths fun r =>
        measurable_const.mul ((measurable_paths_eval _).sub (measurable_paths_eval _)))
    have hsp := wiener_two_split_map hμ halfPt h0 h1
    change μ.real (splitF ⁻¹' (Prod.fst ⁻¹' SL_mid)) = μ.real SL_mid
    rw [← measureReal_map_apply hsm (measurable_fst hSL_mid_m), hsp,
      ← measureReal_map_apply measurable_fst hSL_mid_m, Measure.map_fst_prod,
      measure_univ, one_smul]
  have hS_eq : μ.real {w : Paths | gridBlock g w 0 ∈ SL_side} = μ.real SL_side := by
    let splitF : Paths → Paths × Paths := fun w => (gridBlock g w 0, gridBlock g w 1)
    have hsm : Measurable splitF :=
      (measurable_toPaths fun u =>
        measurable_const.mul ((measurable_paths_eval _).sub (measurable_paths_eval _))).prodMk
      (measurable_toPaths fun r =>
        measurable_const.mul ((measurable_paths_eval _).sub (measurable_paths_eval _)))
    have hsp := wiener_two_split_map hμ halfPt h0 h1
    change μ.real (splitF ⁻¹' (Prod.fst ⁻¹' SL_side)) = μ.real SL_side
    rw [← measureReal_map_apply hsm (measurable_fst hSL_side_m), hsp,
      ← measureReal_map_apply measurable_fst hSL_side_m, Measure.map_fst_prod,
      measure_univ, one_smul]
  have hE_sub : {W : Paths | ∀ s : unitInterval, s.val ≤ 1 / 2 →
      0 < sgn * (-(d + W.val s - X.val s)) ∧ |d + W.val s - X.val s| < 240} ⊆
      {w : Paths | gridBlock g w 0 ∈ SL_side} := by
    intro W hW u
    have hev := (twoGrid_blocks_eval halfPt h0 h1 W).1 u
    rw [← hev]
    exact hW (scaleUnit halfPt u) (mul_le_of_le_one_right halfPt.2.1 u.2.2)
  calc q * Real.exp (-160 * |X.val halfPt| - 44800) * μ.real _
      ≤ q * (Real.exp (-160 * |X.val halfPt| - 44800) * μ.real SL_side) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ((measureReal_mono hE_sub).trans_eq hS_eq) (Real.exp_pos _).le)
          hq
    _ ≤ q * μ.real SL_mid := mul_le_mul_of_nonneg_left hdrift hq
    _ = q * μ.real {w : Paths | gridBlock g w 0 ∈ SL_mid} := by rw [hL_eq]
    _ ≤ μ.real {w : Paths | gridBlock g w 0 ∈ SL_mid ∧
          (∀ t : unitInterval, |d + w.val t - X.val t| < 240) ∧
          d + w.val 1 - X.val 1 ∈ Set.Ioo (120 : ℝ) 180} := hmark
    _ ≤ tubeNum μ X d := measureReal_mono fun _ h => h.2

lemma zero_cross_lower {μ : Measure Paths} (hμ : IsWienerLaw μ)
    (X : Paths) (d : ℝ) {q : ℝ} (hq : 0 < q)
    (hcaseA : ∀ (τ : unitInterval), τ.val ≤ 1 / 2 → ∀ z ∈ Set.Icc (-179 : ℝ) 179,
      q ≤ μ.real {V : Paths |
        (∀ r : unitInterval,
          |z + Real.sqrt (1 - τ.val) * V.val r - (X.val (shiftUnit τ r) - X.val τ)| < 240) ∧
        z + Real.sqrt (1 - τ.val) * V.val 1 - (X.val 1 - X.val τ) ∈ Set.Ioo (120 : ℝ) 180}) :
    let E0 : Set Paths := {W | (∀ s : unitInterval, s.val ≤ 1 / 2 → |d + W.val s - X.val s| < 240) ∧
      ∃ s : unitInterval, s.val ≤ 1 / 2 ∧ d + W.val s - X.val s = 0}
    q * μ.real E0 ≤ tubeNum μ X d := by
  have := hμ.1
  let tmk : ∀ (m : ℕ), Fin (2 ^ m + 1) → unitInterval := fun m k =>
    ⟨(k.val : ℝ) / (2 : ℝ) ^ (m + 1), by positivity, (div_le_one (by positivity)).mpr (by
      have h1 : k.val ≤ 2 ^ m := Nat.le_of_lt_succ k.isLt
      have h2 : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)
      exact_mod_cast h1.trans h2)⟩
  have htmk_le : ∀ (m : ℕ) (k : Fin (2 ^ m + 1)), (tmk m k).val ≤ 1 / 2 := fun m k => by
    change (k.val : ℝ) / (2 : ℝ) ^ (m + 1) ≤ 1 / 2
    rw [div_le_div_iff₀ (by positivity) (by norm_num), pow_succ]
    have : (k.val : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    linarith
  let Um : ℕ → Set Paths := fun m =>
    {W | (∀ s : unitInterval, s.val ≤ 1 / 2 → |d + W.val s - X.val s| < 240) ∧
      ∃ k : Fin (2 ^ m + 1), |d + W.val (tmk m k) - X.val (tmk m k)| < 1}
  have hUm_bd : ∀ m : ℕ, q * μ.real (Um m) ≤ tubeNum μ X d := by
    intro m
    let F : Fin (2 ^ m + 1) → Set Paths := fun k =>
      {W | (∀ s : unitInterval, s.val ≤ (tmk m k).val → |d + W.val s - X.val s| < 240) ∧
        (∀ j : Fin (2 ^ m + 1), j < k → 1 ≤ |d + W.val (tmk m j) - X.val (tmk m j)|) ∧
        |d + W.val (tmk m k) - X.val (tmk m k)| < 1}
    let G : Fin (2 ^ m + 1) → Set Paths := fun k =>
      F k ∩ {W | (∀ t : unitInterval, |d + W.val t - X.val t| < 240) ∧
        d + W.val 1 - X.val 1 ∈ Set.Ioo (120 : ℝ) 180}
    have hFdisj : Pairwise (fun k₁ k₂ => Disjoint (F k₁) (F k₂)) := by
      intro k₁ k₂ hne
      refine Set.disjoint_left.mpr fun W h1 h2 => ?_
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [h2.2.1 k₁ hlt, h1.2.2]
      · linarith [h1.2.1 k₂ hgt, h2.2.2]
    have hGdisj : Pairwise (fun k₁ k₂ => Disjoint (G k₁) (G k₂)) :=
      fun k₁ k₂ hne => (hFdisj hne).mono Set.inter_subset_left Set.inter_subset_left
    have htube_m : ∀ a : ℝ, MeasurableSet
        {W : Paths | ∀ s : unitInterval, s.val ≤ a → |d + W.val s - X.val s| < 240} := by
      intro a
      by_cases ha : a < 0
      · have heq : {W : Paths | ∀ s : unitInterval, s.val ≤ a → |d + W.val s - X.val s| < 240} =
            Set.univ := Set.eq_univ_of_forall fun W s hs =>
              absurd hs (not_le_of_gt (ha.trans_le s.2.1))
        rw [heq]; exact MeasurableSet.univ
      · have ha0 : 0 ≤ a := le_of_not_gt ha
        have hop : IsOpen {W : Paths | ∀ s : unitInterval,
            s.val ≤ a → |d + W.val s - X.val s| < 240} := by
          refine Metric.isOpen_iff.mpr fun W hW => ?_
          let Kset : Set unitInterval := {s | s.val ≤ a}
          have hKc : IsCompact Kset := IsCompact.of_isClosed_subset isCompact_univ
            (isClosed_le continuous_subtype_val continuous_const) (Set.subset_univ _)
          have hKne : Kset.Nonempty := ⟨0, ha0⟩
          have hc : Continuous (fun s : unitInterval => |d + W.val s - X.val s|) :=
            ((continuous_const.add W.val.continuous).sub X.val.continuous).abs
          obtain ⟨s₀, hs₀, hmax⟩ := hKc.exists_isMaxOn hKne hc.continuousOn
          set M := |d + W.val s₀ - X.val s₀|
          have hM : M < 240 := hW s₀ hs₀
          refine ⟨(240 - M) / 2, by linarith, fun W' hW' s hs => ?_⟩
          have hd' : |W'.val s - W.val s| < (240 - M) / 2 := by
            rw [← Real.dist_eq]
            exact (ContinuousMap.dist_apply_le_dist s).trans_lt (Metric.mem_ball.mp hW')
          have hms : |d + W.val s - X.val s| ≤ M := isMaxOn_iff.mp hmax s hs
          have hsp : d + W'.val s - X.val s = (d + W.val s - X.val s) + (W'.val s - W.val s) := by
            ring
          rw [hsp]; exact abs_lt.mpr ⟨by linarith [(abs_le.mp hms).1, (abs_lt.mp hd').1],
            by linarith [(abs_le.mp hms).2, (abs_lt.mp hd').2]⟩
        exact hop.measurableSet
    have hGm : ∀ k, MeasurableSet (G k) := fun k => by
      have hFk : MeasurableSet (F k) := by
        have h1 : MeasurableSet {W : Paths | ∀ j : Fin (2 ^ m + 1), j < k →
            1 ≤ |d + W.val (tmk m j) - X.val (tmk m j)|} := by
          have : {W : Paths | ∀ j : Fin (2 ^ m + 1), j < k →
              1 ≤ |d + W.val (tmk m j) - X.val (tmk m j)|} =
              ⋂ j : Fin (2 ^ m + 1), ⋂ (_ : j < k),
                {W : Paths | 1 ≤ |d + W.val (tmk m j) - X.val (tmk m j)|} := by ext W; simp
          rw [this]
          exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
            isClosed_le continuous_const
              (((continuous_const.add ((continuous_eval_const (tmk m j)).comp
                continuous_subtype_val)).sub
                continuous_const).abs) |>.measurableSet
        have h2 : MeasurableSet {W : Paths | |d + W.val (tmk m k) - X.val (tmk m k)| < 1} :=
          (isOpen_lt (((continuous_const.add ((continuous_eval_const (tmk m k)).comp
            continuous_subtype_val)).sub
            continuous_const).abs) continuous_const).measurableSet
        exact (htube_m (tmk m k).val).inter (h1.inter h2)
      have hall : MeasurableSet {W : Paths | ∀ t : unitInterval,
        |d + W.val t - X.val t| < 240} := by
        convert htube_m 1 using 1; ext W
        exact ⟨fun h t _ => h t, fun h t => h t t.2.2⟩
      exact hFk.inter (hall.inter
        (((measurable_const.add (measurable_paths_eval 1)).sub measurable_const)
          measurableSet_Ioo))
    have hUm_sub : Um m ⊆ ⋃ k : Fin (2 ^ m + 1), F k := by
      rintro W ⟨htube, k, hk⟩
      classical
      have hex : ∃ r : ℕ, ∃ hr : r < 2 ^ m + 1,
          |d + W.val (tmk m ⟨r, hr⟩) - X.val (tmk m ⟨r, hr⟩)| < 1 := ⟨k.val, k.isLt, hk⟩
      let r₀ := Nat.find hex
      obtain ⟨hr₀, hlt₀⟩ := Nat.find_spec hex
      refine Set.mem_iUnion.mpr ⟨⟨r₀, hr₀⟩, fun s hs => htube s (hs.trans (htmk_le m ⟨r₀, hr₀⟩)),
        fun j hj => ?_, hlt₀⟩
      by_contra hnj
      exact Nat.find_min hex hj ⟨j.isLt, lt_of_not_ge hnj⟩
    have hGF : ∀ k : Fin (2 ^ m + 1), q * μ.real (F k) ≤ μ.real (G k) := by
      intro k
      by_cases hk0 : k.val = 0
      · have ht0 : tmk m k = 0 := by ext; simp [tmk, hk0]
        by_cases hd1 : |d| < 1
        · have hFuniv : F k = Set.univ := by
            ext W; simp only [F, Set.mem_univ, iff_true, ht0]
            refine ⟨fun s hs => ?_, fun j hj => absurd hj (by
              show ¬ j.val < k.val; omega), ?_⟩
            · have hs0 : s = 0 := by ext; exact le_antisymm hs s.2.1
              rw [hs0, W.2, X.2, add_zero, sub_zero]
              exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hd1).1], by linarith [(abs_lt.mp hd1).2]⟩
            · rw [W.2, X.2]; simpa using hd1
          have hGeq : G k = {W : Paths | (∀ t : unitInterval, |d + W.val t - X.val t| < 240) ∧
              d + W.val 1 - X.val 1 ∈ Set.Ioo (120 : ℝ) 180} := by
            simp [G, hFuniv]
          rw [hFuniv, probReal_univ, mul_one, hGeq]
          have hc0 := hcaseA 0 (by norm_num) d
            ⟨by linarith [(abs_lt.mp hd1).1], by linarith [(abs_lt.mp hd1).2]⟩
          refine hc0.trans (measureReal_mono fun V hV => ?_)
          have hsh : ∀ r : unitInterval, shiftUnit 0 r = r := fun r => by ext; simp [shiftUnit]
          simpa [show (0 : unitInterval).val = 0 from rfl, hsh, X.2] using hV
        · have hFemp : F k = ∅ := by
            ext W
            refine ⟨fun h => hd1 (by have := h.2.2; rwa [ht0, W.2, X.2, add_zero,
              sub_zero] at this),
              False.elim⟩
          simp [G, hFemp]
      · have hτ0 : 0 < (tmk m k).val := by
          change 0 < (k.val : ℝ) / (2 : ℝ) ^ (m + 1)
          have : (0 : ℝ) < (k.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
          positivity
        let τ := tmk m k
        have hτ1 : τ.val < 1 := lt_of_le_of_lt (htmk_le m k) (by norm_num)
        let g := twoGrid τ hτ0 hτ1
        let SL : Set Paths := {U |
          (∀ u : unitInterval, |d + Real.sqrt τ.val * U.val u - X.val (scaleUnit τ u)| < 240) ∧
          (∀ j : Fin (2 ^ m + 1), (hjk : j < k) →
            let uj : unitInterval := ⟨(tmk m j).val / τ.val, div_nonneg (tmk m j).2.1 hτ0.le,
              (div_le_one hτ0).mpr (div_le_div_of_nonneg_right (by exact_mod_cast hjk.le)
                (by positivity))⟩
            1 ≤ |d + Real.sqrt τ.val * U.val uj - X.val (tmk m j)|) ∧
          |d + Real.sqrt τ.val * U.val 1 - X.val τ| < 1}
        have hSLm : MeasurableSet SL := by
          have hop : IsOpen {U : Paths | ∀ u : unitInterval,
              |d + Real.sqrt τ.val * U.val u - X.val (scaleUnit τ u)| < 240} := by
            refine Metric.isOpen_iff.mpr fun U hU => ?_
            have hc : Continuous (fun u : unitInterval =>
                |d + Real.sqrt τ.val * U.val u - X.val (scaleUnit τ u)|) :=
              ((continuous_const.add (continuous_const.mul U.val.continuous)).sub
                (X.val.continuous.comp
                  ((continuous_const.mul continuous_subtype_val).subtype_mk _))).abs
            obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
            set M := |d + Real.sqrt τ.val * U.val u₀ - X.val (scaleUnit τ u₀)|
            have hM : M < 240 := hU u₀
            refine ⟨(240 - M) / 2, by linarith, fun U' hU' u => ?_⟩
            have hdu : |U'.val u - U.val u| < (240 - M) / 2 := by
              rw [← Real.dist_eq]; exact (ContinuousMap.dist_apply_le_dist u).trans_lt hU'
            have hsr : Real.sqrt τ.val ≤ 1 := Real.sqrt_le_one.mpr τ.2.2
            have he : |Real.sqrt τ.val * (U'.val u - U.val u)| < (240 - M) / 2 := by
              rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
              nlinarith [abs_nonneg (U'.val u - U.val u)]
            have hmu : |d + Real.sqrt τ.val * U.val u - X.val (scaleUnit τ u)| ≤ M :=
              isMaxOn_iff.mp hu₀ u (Set.mem_univ u)
            have hsp : d + Real.sqrt τ.val * U'.val u - X.val (scaleUnit τ u) =
                (d + Real.sqrt τ.val * U.val u - X.val (scaleUnit τ u)) +
                  Real.sqrt τ.val * (U'.val u - U.val u) := by ring
            rw [hsp]; exact abs_lt.mpr ⟨by linarith [(abs_le.mp hmu).1, (abs_lt.mp he).1],
              by linarith [(abs_le.mp hmu).2, (abs_lt.mp he).2]⟩
          have h1 : MeasurableSet {U : Paths | ∀ (j : Fin (2 ^ m + 1)) (hjk : j < k),
              let uj : unitInterval := ⟨(tmk m j).val / τ.val, div_nonneg (tmk m j).2.1 hτ0.le,
                (div_le_one hτ0).mpr (div_le_div_of_nonneg_right (by exact_mod_cast hjk.le)
                  (by positivity))⟩
              1 ≤ |d + Real.sqrt τ.val * U.val uj - X.val (tmk m j)|} := by
            have heq : {U : Paths | ∀ (j : Fin (2 ^ m + 1)) (hjk : j < k),
                let uj : unitInterval := ⟨(tmk m j).val / τ.val, div_nonneg (tmk m j).2.1 hτ0.le,
                  (div_le_one hτ0).mpr (div_le_div_of_nonneg_right (by exact_mod_cast hjk.le)
                    (by positivity))⟩
                1 ≤ |d + Real.sqrt τ.val * U.val uj - X.val (tmk m j)|} =
                ⋂ (j : Fin (2 ^ m + 1)) (hjk : j < k),
                  {U : Paths | 1 ≤ |d + Real.sqrt τ.val * U.val
                    ⟨(tmk m j).val / τ.val, div_nonneg (tmk m j).2.1 hτ0.le,
                      (div_le_one hτ0).mpr (div_le_div_of_nonneg_right
                        (by exact_mod_cast hjk.le) (by positivity))⟩ -
                    X.val (tmk m j)|} := by ext U; simp
            rw [heq]
            exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun hjk =>
              (isClosed_le continuous_const
                (((continuous_const.add (continuous_const.mul ((continuous_eval_const _).comp
                  continuous_subtype_val))).sub
                  continuous_const).abs)).measurableSet
          have h2 : MeasurableSet
              {U : Paths | |d + Real.sqrt τ.val * U.val 1 - X.val τ| < 1} :=
            (isOpen_lt (((continuous_const.add (continuous_const.mul ((continuous_eval_const (1 :
              unitInterval)).comp continuous_subtype_val))).sub
              continuous_const).abs) continuous_const).measurableSet
          exact hop.measurableSet.inter (h1.inter h2)
        have hF_eq : F k = {w : Paths | gridBlock g w 0 ∈ SL} := by
          ext w
          have hev := (twoGrid_blocks_eval τ hτ0 hτ1 w).1
          have hs1 : scaleUnit τ 1 = τ := by ext; simp [scaleUnit]
          constructor
          · rintro ⟨ht, hj, hk1⟩
            refine ⟨fun u => ?_, fun j hjk => ?_, ?_⟩
            · rw [← hev u]; exact ht (scaleUnit τ u) (mul_le_of_le_one_right τ.2.1 u.2.2)
            · let uj : unitInterval := ⟨(tmk m j).val / τ.val, div_nonneg (tmk m j).2.1 hτ0.le,
                (div_le_one hτ0).mpr (div_le_div_of_nonneg_right (by exact_mod_cast hjk.le)
                  (by positivity))⟩
              have hsuj : scaleUnit τ uj = tmk m j := by
                ext; exact mul_div_cancel₀ _ hτ0.ne'
              have := hj j hjk
              rwa [← hsuj, hev uj, hsuj] at this
            · have h1e := hev 1; rw [hs1] at h1e; rwa [← h1e]
          · rintro ⟨ht, hj, hk1⟩
            refine ⟨fun s hs => ?_, fun j hjk => ?_, ?_⟩
            · let u : unitInterval := ⟨s.val / τ.val, div_nonneg s.2.1 hτ0.le,
                (div_le_one hτ0).mpr hs⟩
              have hsu : scaleUnit τ u = s := by ext; exact mul_div_cancel₀ _ hτ0.ne'
              have := ht u; rwa [← hev u, hsu] at this
            · let uj : unitInterval := ⟨(tmk m j).val / τ.val, div_nonneg (tmk m j).2.1 hτ0.le,
                (div_le_one hτ0).mpr (div_le_div_of_nonneg_right (by exact_mod_cast hjk.le)
                  (by positivity))⟩
              have hsuj : scaleUnit τ uj = tmk m j := by
                ext; exact mul_div_cancel₀ _ hτ0.ne'
              have hje := hev uj; rw [hsuj] at hje
              have hjj : 1 ≤ |d + Real.sqrt τ.val * (gridBlock g w 0).val uj - X.val (tmk m j)| :=
                hj j hjk
              rwa [← hje] at hjj
            · have := hk1; rwa [← hev 1, hs1] at this
        have hmark := markov_caseA_lower hμ X d q hq.le τ (htmk_le m k) (hcaseA τ (htmk_le m k))
          Set.univ MeasurableSet.univ trivial SL hSLm
          (fun U hU => ⟨hU.1, by
            have := abs_lt.mp hU.2.2; exact ⟨by linarith, by linarith⟩⟩) hτ0
        have hG_eq : G k = {W : Paths | W ∈ F k ∧
            (∀ t : unitInterval, |d + W.val t - X.val t| < 240) ∧
            d + W.val 1 - X.val 1 ∈ Set.Ioo (120 : ℝ) 180} := rfl
        rw [hG_eq, hF_eq]
        exact hmark.trans (measureReal_mono fun W hW => ⟨hW.1, hW.2.1, hW.2.2⟩)
    calc q * μ.real (Um m)
        ≤ q * μ.real (⋃ k : Fin (2 ^ m + 1), F k) :=
          mul_le_mul_of_nonneg_left (measureReal_mono hUm_sub) hq.le
      _ ≤ q * ∑ k : Fin (2 ^ m + 1), μ.real (F k) :=
          mul_le_mul_of_nonneg_left (measureReal_iUnion_fintype_le F) hq.le
      _ = ∑ k : Fin (2 ^ m + 1), q * μ.real (F k) := Finset.mul_sum _ _ _
      _ ≤ ∑ k : Fin (2 ^ m + 1), μ.real (G k) := Finset.sum_le_sum fun k _ => hGF k
      _ = μ.real (⋃ k : Fin (2 ^ m + 1), G k) := (measureReal_iUnion_fintype hGdisj hGm).symm
      _ ≤ tubeNum μ X d := measureReal_mono fun W hw => by
          obtain ⟨_, hk⟩ := Set.mem_iUnion.mp hw; exact hk.2
  let V : ℕ → Set Paths := fun M => ⋂ m ≥ M, Um m
  have hVmono : Monotone V := fun M₁ M₂ hle W hW =>
    Set.mem_iInter₂.mpr fun m hm => Set.mem_iInter₂.mp hW m (hle.trans hm)
  have hE0_sub : {W : Paths |
      (∀ s : unitInterval, s.val ≤ 1 / 2 → |d + W.val s - X.val s| < 240) ∧
      ∃ s : unitInterval, s.val ≤ 1 / 2 ∧ d + W.val s - X.val s = 0} ⊆ ⋃ M : ℕ, V M := by
    rintro W ⟨htube, s₀, hs₀, hz⟩
    have hc : Continuous (fun s : unitInterval => d + W.val s - X.val s) :=
      (continuous_const.add W.val.continuous).sub X.val.continuous
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuous_iff.mp hc s₀ 1 zero_lt_one
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
    refine Set.mem_iUnion.mpr ⟨M, Set.mem_iInter₂.mpr fun m hm => ⟨htube, ?_⟩⟩
    have hd2 : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
    let r : ℕ := Nat.floor (s₀.val * (2 : ℝ) ^ (m + 1))
    have hr : r < 2 ^ m + 1 := Nat.lt_succ_of_le (by
      have : (r : ℝ) ≤ (2 : ℝ) ^ m := (Nat.floor_le (mul_nonneg s₀.2.1 hd2.le)).trans
        (by rw [pow_succ]; nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity])
      exact_mod_cast this)
    let k : Fin (2 ^ m + 1) := ⟨r, hr⟩
    have hdist : dist (tmk m k) s₀ < δ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      have h1 : (tmk m k).val ≤ s₀.val :=
        (div_le_iff₀ hd2).mpr (Nat.floor_le (mul_nonneg s₀.2.1 hd2.le))
      have h2 : s₀.val < (tmk m k).val + 1 / (2 : ℝ) ^ (m + 1) := by
        have : (tmk m k).val + 1 / (2 : ℝ) ^ (m + 1) = ((r : ℝ) + 1) / (2 : ℝ) ^ (m + 1) := by
          simp only [tmk, k]; ring
        rw [this, lt_div_iff₀ hd2]; exact Nat.lt_floor_add_one _
      have hp : 1 / (2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ M := by
        rw [show 1 / (2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ (m + 1) by simp [one_div, inv_pow]]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hm.trans (Nat.le_succ m))
      rw [abs_of_nonpos (by linarith)]; linarith
    have hc' := hclose (tmk m k) hdist
    rw [Real.dist_eq, hz, sub_zero] at hc'
    exact ⟨k, hc'⟩
  have hV_bd : ∀ M : ℕ, q * μ.real (V M) ≤ tubeNum μ X d := fun M =>
    (mul_le_mul_of_nonneg_left (measureReal_mono fun W hW => Set.mem_iInter₂.mp hW M le_rfl)
      hq.le).trans (hUm_bd M)
  have htend : Tendsto (fun M : ℕ => q * μ.real (V M)) atTop
      (𝓝 (q * μ.real (⋃ M : ℕ, V M))) :=
    ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (tendsto_measure_iUnion_atTop hVmono)).const_mul q
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hE0_sub) hq.le).trans
    (le_of_tendsto' htend hV_bd)

noncomputable def bufVal (μ : Measure Paths) (n : ℕ) : ℝ :=
  max 1 (3 * (μ.real {w : Paths | ∀ t : unitInterval, |w.val t| < 4})⁻¹ *
    Real.exp 7198700 * Real.exp ((4823 / 100 : ℝ) * ((n : ℝ) + 1)))

lemma one_le_bufVal (μ : Measure Paths) (n : ℕ) : 1 ≤ bufVal μ n := le_max_left _ _

lemma bufVal_mono {μ : Measure Paths} (hμ : IsWienerLaw μ) : Monotone (bufVal μ) := by
  intro n₁ n₂ hle
  refine max_le_max_left 1 ?_
  have hc : 0 < μ.real {w : Paths | ∀ t : unitInterval, |w.val t| < 4} := wiener_ball4_pos hμ
  have h12 : (n₁ : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast hle
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

lemma tubeDen_le_on_bufGood {μ : Measure Paths} (hμ : IsWienerLaw μ) (n : ℕ)
    {X : Paths} (hX : X ∈ bufGood n) {d : ℝ} (hd : d ∈ Set.Ioo (-240 : ℝ) 240) :
    tubeDen μ X d ≤ bufVal μ n * tubeNum μ X d := by
  have := hμ.1
  let cμ : ℝ := μ.real {w : Paths | ∀ t : unitInterval, |w.val t| < 4}
  have hcμ : 0 < cμ := wiener_ball4_pos hμ
  let q : ℝ := cμ * Real.exp (-5553900 - (4743 / 100 : ℝ) * ((n : ℝ) + 1))
  have hq : 0 < q := mul_pos hcμ (Real.exp_pos _)
  have hcaseA := fun (τ : unitInterval) (hτ : τ.val ≤ 1 / 2)
      (z : ℝ) (hz : z ∈ Set.Icc (-179 : ℝ) 179) =>
    harnack_caseA hμ n hX τ hτ hz
  let Eneg : Set Paths := {W | ∀ s : unitInterval, s.val ≤ 1 / 2 →
    0 < (1 : ℝ) * (-(d + W.val s - X.val s)) ∧ |d + W.val s - X.val s| < 240}
  let Epos : Set Paths := {W | ∀ s : unitInterval, s.val ≤ 1 / 2 →
    0 < (-1 : ℝ) * (-(d + W.val s - X.val s)) ∧ |d + W.val s - X.val s| < 240}
  let E0 : Set Paths := {W | (∀ s : unitInterval, s.val ≤ 1 / 2 → |d + W.val s - X.val s| < 240) ∧
    ∃ s : unitInterval, s.val ≤ 1 / 2 ∧ d + W.val s - X.val s = 0}
  have hcov : {W : Paths | ∀ t : unitInterval, |d + W.val t - X.val t| < 240} ⊆
      Eneg ∪ Epos ∪ E0 := by
    intro W hW
    by_cases hz : ∃ s : unitInterval, s.val ≤ 1 / 2 ∧ d + W.val s - X.val s = 0
    · exact Or.inr ⟨fun s _ => hW s, hz⟩
    · left
      have hne : ∀ s : unitInterval, s.val ≤ 1 / 2 → d + W.val s - X.val s ≠ 0 :=
        fun s hs h => hz ⟨s, hs, h⟩
      let f : ℝ → ℝ := fun r =>
        d + W.val ⟨max 0 (min 1 r), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩ -
          X.val ⟨max 0 (min 1 r), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      have hfc : Continuous f :=
        ((continuous_const.add (W.val.continuous.comp
          ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _))).sub
          (X.val.continuous.comp
            ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _)))
      have hfeq : ∀ s : unitInterval, f s.val = d + W.val s - X.val s := fun s => by
        have hs : (⟨max 0 (min 1 s.val), le_max_left _ _,
            max_le (by norm_num) (min_le_left _ _)⟩ : unitInterval) = s := by
          ext; change max 0 (min 1 s.val) = s.val
          rw [min_eq_right s.2.2, max_eq_right s.2.1]
        simp only [f, hs]
      rcases lt_or_gt_of_ne (hne 0 (by norm_num)) with hlt0 | hgt0
      · left; intro s hs; refine ⟨?_, hW s⟩
        by_contra hns
        have hpos : 0 < d + W.val s - X.val s :=
          lt_of_le_of_ne (by linarith) (hne s hs).symm
        have h0in : (0 : ℝ) ∈ Set.Icc (f 0) (f s.val) :=
          ⟨by have hf0 : f 0 = d + W.val 0 - X.val 0 := hfeq 0; linarith,
            by rw [hfeq]; linarith⟩
        obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc s.2.1 hfc.continuousOn h0in
        let sr : unitInterval := ⟨r, hr.1, hr.2.trans s.2.2⟩
        rw [show r = sr.val from rfl, hfeq sr] at hfr
        exact hne sr (hr.2.trans hs) hfr
      · right; intro s hs; refine ⟨?_, hW s⟩
        by_contra hns
        have hneg : d + W.val s - X.val s < 0 :=
          lt_of_le_of_ne (by linarith) (hne s hs)
        have h0in : (0 : ℝ) ∈ Set.Icc (f s.val) (f 0) :=
          ⟨by rw [hfeq]; linarith,
            by have hf0 : f 0 = d + W.val 0 - X.val 0 := hfeq 0; linarith⟩
        obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc' s.2.1 hfc.continuousOn h0in
        let sr : unitInterval := ⟨r, hr.1, hr.2.trans s.2.2⟩
        rw [show r = sr.val from rfl, hfeq sr] at hfr
        exact hne sr (hr.2.trans hs) hfr
  let p : ℝ := q * Real.exp (-160 * |X.val halfPt| - 44800)
  have hp : 0 < p := mul_pos hq (Real.exp_pos _)
  have h1 : p * μ.real Eneg ≤ tubeNum μ X d :=
    half_drift_lower hμ X hd hq.le (hcaseA halfPt le_rfl) 1 (Or.inl rfl)
  have h2 : p * μ.real Epos ≤ tubeNum μ X d :=
    half_drift_lower hμ X hd hq.le (hcaseA halfPt le_rfl) (-1) (Or.inr rfl)
  have h3 : p * μ.real E0 ≤ tubeNum μ X d := by
    have hexp1 : Real.exp (-160 * |X.val halfPt| - 44800) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [abs_nonneg (X.val halfPt)])
    calc p * μ.real E0
        ≤ q * μ.real E0 := mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right hq.le hexp1) measureReal_nonneg
      _ ≤ tubeNum μ X d := zero_cross_lower hμ X d hq hcaseA
  have hden : p * tubeDen μ X d ≤ 3 * tubeNum μ X d := by
    have hsub : tubeDen μ X d ≤ μ.real Eneg + μ.real Epos + μ.real E0 :=
      (measureReal_mono hcov).trans ((measureReal_union_le _ _).trans
        (add_le_add_left (measureReal_union_le _ _) _))
    have := mul_le_mul_of_nonneg_left hsub hp.le
    linarith
  have hpinv : 3 * p⁻¹ ≤ bufVal μ n := by
    refine le_trans ?_ (le_max_right 1 _)
    simp only [p, q, mul_inv, ← Real.exp_neg]
    have hx : |X.val halfPt| ≤ ((n : ℝ) + 1) / 200 + 10000 := by simpa using hX.2.2
    calc 3 * (cμ⁻¹ * Real.exp (-(-5553900 - 4743 / 100 * ((n : ℝ) + 1))) *
            Real.exp (-(-160 * |X.val halfPt| - 44800)))
        = 3 * cμ⁻¹ * Real.exp (5553900 + 44800 + 160 * |X.val halfPt| +
            4743 / 100 * ((n : ℝ) + 1)) := by
          rw [mul_assoc cμ⁻¹, ← Real.exp_add, ← mul_assoc]; congr 1; congr 1; ring
      _ ≤ 3 * cμ⁻¹ * Real.exp (7198700 + 4823 / 100 * ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      _ = 3 * cμ⁻¹ * Real.exp 7198700 * Real.exp (4823 / 100 * ((n : ℝ) + 1)) := by
          rw [Real.exp_add]; ring
  calc tubeDen μ X d = p⁻¹ * (p * tubeDen μ X d) := by
        rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
    _ ≤ p⁻¹ * (3 * tubeNum μ X d) := mul_le_mul_of_nonneg_left hden (inv_nonneg.mpr hp.le)
    _ = (3 * p⁻¹) * tubeNum μ X d := by ring
    _ ≤ bufVal μ n * tubeNum μ X d :=
        mul_le_mul_of_nonneg_right hpinv measureReal_nonneg

noncomputable def bufBound (μ : Measure Paths) (X : Paths) : ℝ :=
  open Classical in
  if h : ∃ n : ℕ, X ∈ bufGood n then bufVal μ (Nat.find h) else 1

lemma one_le_bufBound (μ : Measure Paths) (X : Paths) : 1 ≤ bufBound μ X := by
  classical
  unfold bufBound
  split_ifs with h
  · exact one_le_bufVal μ _
  · exact le_rfl

lemma measurable_bufBound (μ : Measure Paths) : Measurable (bufBound μ) := by
  classical
  let E : ℕ → Set Paths := fun k => bufGood k \ ⋃ j < k, bufGood j
  have hEm : ∀ k : ℕ, MeasurableSet (E k) := fun k =>
    (measurableSet_bufGood k).diff
      (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
        measurableSet_bufGood j)
  let seq : ℕ → Paths → ℝ := fun N X =>
    (if ∃ k < N, X ∈ bufGood k then 0 else 1) +
      ∑ k ∈ Finset.range N, (E k).indicator (fun _ => bufVal μ k) X
  have hseq_m : ∀ N : ℕ, Measurable (seq N) := fun N => by
    have hU : MeasurableSet {X : Paths | ∃ k < N, X ∈ bufGood k} := by
      have : {X : Paths | ∃ k < N, X ∈ bufGood k} = ⋃ k < N, bufGood k := by ext X; simp
      rw [this]
      exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
        measurableSet_bufGood k
    refine (Measurable.ite hU measurable_const measurable_const).add ?_
    exact Finset.measurable_sum _ fun k _ => measurable_const.indicator (hEm k)
  refine measurable_of_tendsto_metrizable hseq_m (tendsto_pi_nhds.mpr fun X => ?_)
  by_cases hex : ∃ n : ℕ, X ∈ bufGood n
  · let k₀ := Nat.find hex
    have hk₀ : X ∈ E k₀ := ⟨Nat.find_spec hex, by
      simp only [Set.mem_iUnion, not_exists]; exact fun j hj h => Nat.find_min hex hj h⟩
    have hdisj : ∀ k : ℕ, k ≠ k₀ → X ∉ E k := by
      intro k hne hEk
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Nat.find_min hex hlt hEk.1
      · exact hEk.2 (Set.mem_iUnion₂.mpr ⟨k₀, hgt, hk₀.1⟩)
    have hev : ∀ᶠ N : ℕ in atTop, seq N X = bufBound μ X := by
      refine eventually_atTop.mpr ⟨k₀ + 1, fun N hN => ?_⟩
      have hexN : ∃ k < N, X ∈ bufGood k := ⟨k₀, hN, hk₀.1⟩
      simp only [seq, if_pos hexN, zero_add, bufBound, dif_pos hex]
      rw [Finset.sum_eq_single k₀]
      · simp [Set.indicator_of_mem hk₀, k₀]
      · intro k _ hne; simp [Set.indicator_of_notMem (hdisj k hne)]
      · intro h; exact absurd (Finset.mem_range.mpr hN) h
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  · have hev : ∀ N : ℕ, seq N X = bufBound μ X := fun N => by
      have hn1 : ¬ ∃ k < N, X ∈ bufGood k := fun ⟨k, _, hk⟩ => hex ⟨k, hk⟩
      have hn2 : ∀ k, X ∉ E k := fun k hk => hex ⟨k, hk.1⟩
      simp [seq, hn1, hn2, bufBound, hex]
    simp only [hev]; exact tendsto_const_nhds

lemma bufBound_spec_and_integrable {μ : Measure Paths} (hμ : IsWienerLaw μ) :
    (∀ᵐ X ∂μ, ∀ d ∈ Set.Ioo (-240 : ℝ) 240, tubeDen μ X d ≤ bufBound μ X * tubeNum μ X d) ∧
      Integrable (fun X : Paths => (bufBound μ X) ^ ((3 : ℝ) / 4)) μ := by
  classical
  have := hμ.1
  have htail := bufGood_compl_tail hμ
  have hae : ∀ᵐ X ∂μ, ∀ d ∈ Set.Ioo (-240 : ℝ) 240,
      tubeDen μ X d ≤ bufBound μ X * tubeNum μ X d := by
    filter_upwards [ae_exists_shell (by norm_num : (0 : ℝ) ≤ 7) (by norm_num : (0 : ℝ) < 42)
      htail] with X hex d hd
    have hfn : X ∈ bufGood (Nat.find hex) := Nat.find_spec hex
    simpa only [bufBound, dif_pos hex] using
      tubeDen_le_on_bufGood hμ (Nat.find hex) hfn hd
  refine ⟨hae, ?_⟩
  let cμ : ℝ := μ.real {w : Paths | ∀ t : unitInterval, |w.val t| < 4}
  have hcμ : 0 < cμ := wiener_ball4_pos hμ
  let C₀ : ℝ := max 1 (3 * cμ⁻¹ * Real.exp 7198700)
  have hC₀ : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine integrable_of_shell_bounds
    ((measurable_bufBound μ).pow_const _)
    (fun X => Real.rpow_nonneg (zero_le_one.trans (one_le_bufBound μ X)) _)
    (measurableSet_bufGood)
    (A := C₀ ^ ((3 : ℝ) / 4)) (C := 7) (α := 14469 / 400) (β := 42)
    (by positivity) (by norm_num) (by norm_num) (by norm_num)
    (fun n X hX => ?_) htail
  have hex : ∃ k : ℕ, X ∈ bufGood k := ⟨n, hX⟩
  have hle_bv : bufBound μ X ≤ bufVal μ n := by
    simp only [bufBound, dif_pos hex]
    exact bufVal_mono hμ (Nat.find_min' hex hX)
  have hbv_le : bufVal μ n ≤ C₀ * Real.exp ((4823 / 100 : ℝ) * ((n : ℝ) + 1)) := by
    refine max_le ?_ ?_
    · calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ C₀ * Real.exp ((4823 / 100 : ℝ) * ((n : ℝ) + 1)) :=
            mul_le_mul (le_max_left _ _) (Real.one_le_exp (by positivity))
              zero_le_one hC₀.le
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  calc (bufBound μ X) ^ ((3 : ℝ) / 4)
      ≤ (C₀ * Real.exp ((4823 / 100 : ℝ) * ((n : ℝ) + 1))) ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow (zero_le_one.trans (one_le_bufBound μ X))
          (hle_bv.trans hbv_le) (by norm_num)
    _ = C₀ ^ ((3 : ℝ) / 4) * Real.exp ((14469 / 400 : ℝ) * ((n : ℝ) + 1)) := by
        rw [Real.mul_rpow hC₀.le (Real.exp_pos _).le, ← Real.exp_mul]
        congr 2; ring

/-! ### Section 3.1: Single-segment transition kernels and middle-block inequality -/

def bridgeTubeSet : Set (Paths × Paths × ℝ × ℝ) :=
  {q | ∀ s : unitInterval,
    |(1 - s.val) * q.2.2.1 + s.val * q.2.2.2 + (bridgeZero q.1).val s - q.2.1.val s| < 240}

lemma isOpen_bridgeTubeSet : IsOpen bridgeTubeSet := by
  refine Metric.isOpen_iff.mpr fun q hq => ?_
  have hc : Continuous (fun s : unitInterval =>
      |(1 - s.val) * q.2.2.1 + s.val * q.2.2.2 + (bridgeZero q.1).val s - q.2.1.val s|) :=
    (((((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)).add
      (bridgeZero q.1).val.continuous).sub q.2.1.val.continuous).abs
  obtain ⟨s₀, _, hs₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  set M := |(1 - s₀.val) * q.2.2.1 + s₀.val * q.2.2.2 + (bridgeZero q.1).val s₀ - q.2.1.val s₀|
  have hM : M < 240 := hq s₀
  refine ⟨(240 - M) / 8, by linarith, fun q' hq' s => ?_⟩
  have hqb : dist q' q < (240 - M) / 8 := Metric.mem_ball.mp hq'
  have hq1 : dist q'.1 q.1 < (240 - M) / 8 :=
    (le_max_left _ _).trans_lt (Prod.dist_eq (x := q') (y := q) ▸ hqb)
  have hq2 : dist q'.2 q.2 < (240 - M) / 8 :=
    (le_max_right _ _).trans_lt (Prod.dist_eq (x := q') (y := q) ▸ hqb)
  have hq21 : dist q'.2.1 q.2.1 < (240 - M) / 8 :=
    (le_max_left _ _).trans_lt (Prod.dist_eq (x := q'.2) (y := q.2) ▸ hq2)
  have hq3 : dist q'.2.2 q.2.2 < (240 - M) / 8 :=
    (le_max_right _ _).trans_lt (Prod.dist_eq (x := q'.2) (y := q.2) ▸ hq2)
  have hd1 : |q'.1.val s - q.1.val s| < (240 - M) / 8 := by
    rw [← Real.dist_eq]; exact (ContinuousMap.dist_apply_le_dist s).trans_lt hq1
  have hd1e : |q'.1.val 1 - q.1.val 1| < (240 - M) / 8 := by
    rw [← Real.dist_eq]; exact (ContinuousMap.dist_apply_le_dist 1).trans_lt hq1
  have hd2 : |q'.2.1.val s - q.2.1.val s| < (240 - M) / 8 := by
    rw [← Real.dist_eq]; exact (ContinuousMap.dist_apply_le_dist s).trans_lt hq21
  have hdu1 : |q'.2.2.1 - q.2.2.1| < (240 - M) / 8 := by
    rw [← Real.dist_eq]
    exact (le_max_left _ _).trans_lt (Prod.dist_eq (x := q'.2.2) (y := q.2.2) ▸ hq3)
  have hdu2 : |q'.2.2.2 - q.2.2.2| < (240 - M) / 8 := by
    rw [← Real.dist_eq]
    exact (le_max_right _ _).trans_lt (Prod.dist_eq (x := q'.2.2) (y := q.2.2) ▸ hq3)
  have hms : |(1 - s.val) * q.2.2.1 + s.val * q.2.2.2 +
      (bridgeZero q.1).val s - q.2.1.val s| ≤ M := isMaxOn_iff.mp hs₀ s (Set.mem_univ s)
  have hsp : (1 - s.val) * q'.2.2.1 + s.val * q'.2.2.2 + (bridgeZero q'.1).val s - q'.2.1.val s =
      ((1 - s.val) * q.2.2.1 + s.val * q.2.2.2 + (bridgeZero q.1).val s - q.2.1.val s) +
        (1 - s.val) * (q'.2.2.1 - q.2.2.1) + s.val * (q'.2.2.2 - q.2.2.2) +
        (q'.1.val s - q.1.val s) - s.val * (q'.1.val 1 - q.1.val 1) -
        (q'.2.1.val s - q.2.1.val s) := by
    simp only [bridgeZero, ContinuousMap.coe_mk]; ring
  have he1 : |(1 - s.val) * (q'.2.2.1 - q.2.2.1)| ≤ |q'.2.2.1 - q.2.2.1| := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr s.2.2)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [s.2.1])
  have he2 : |s.val * (q'.2.2.2 - q.2.2.2)| ≤ |q'.2.2.2 - q.2.2.2| := by
    rw [abs_mul, abs_of_nonneg s.2.1]; exact mul_le_of_le_one_left (abs_nonneg _) s.2.2
  have he3 : |s.val * (q'.1.val 1 - q.1.val 1)| ≤ |q'.1.val 1 - q.1.val 1| := by
    rw [abs_mul, abs_of_nonneg s.2.1]; exact mul_le_of_le_one_left (abs_nonneg _) s.2.2
  change |((1 - s.val) * q'.2.2.1 + s.val * q'.2.2.2 +
    (bridgeZero q'.1).val s - q'.2.1.val s)| < 240
  rw [hsp]
  exact abs_lt.mpr
    ⟨by linarith [(abs_le.mp hms).1, (abs_le.mp he1).1, (abs_le.mp he2).1, (abs_le.mp he3).2,
        (abs_lt.mp hd1).1, (abs_lt.mp hd2).2, hd1e, hdu1, hdu2],
      by linarith [(abs_le.mp hms).2, (abs_le.mp he1).2, (abs_le.mp he2).2, (abs_le.mp he3).1,
        (abs_lt.mp hd1).2, (abs_lt.mp hd2).1, hd1e, hdu1, hdu2]⟩

noncomputable def bridgeKernel (μ : Measure Paths) (g : Paths) (u₁ u₂ : ℝ) : ℝ :=
  (bridgeLaw μ).real {b : Paths | (b, g, u₁, u₂) ∈ bridgeTubeSet}

lemma bridgeKernel_nonneg (μ : Measure Paths) (g : Paths) (u₁ u₂ : ℝ) :
    0 ≤ bridgeKernel μ g u₁ u₂ := measureReal_nonneg

lemma bridgeKernel_le_one {μ : Measure Paths} (hμ : IsWienerLaw μ) (g : Paths) (u₁ u₂ : ℝ) :
    bridgeKernel μ g u₁ u₂ ≤ 1 := by
  have := bridgeLaw_isProb hμ
  exact measureReal_le_one

lemma measurable_bridgeKernel {μ : Measure Paths} (hμ : IsWienerLaw μ) :
    Measurable (fun p : Paths × ℝ × ℝ => bridgeKernel μ p.1 p.2.1 p.2.2) := by
  have := bridgeLaw_isProb hμ
  have hUm := isOpen_bridgeTubeSet.measurableSet
  have heq : (fun p : Paths × ℝ × ℝ => bridgeKernel μ p.1 p.2.1 p.2.2) =
      fun p => ∫ b : Paths, bridgeTubeSet.indicator (fun _ => (1 : ℝ)) (b, p) ∂(bridgeLaw μ) := by
    ext p
    have hsm : MeasurableSet {b : Paths | (b, p) ∈ bridgeTubeSet} :=
      (measurable_id.prodMk measurable_const) hUm
    have hind : (fun b : Paths => bridgeTubeSet.indicator (fun _ => (1 : ℝ)) (b, p)) =
        {b : Paths | (b, p) ∈ bridgeTubeSet}.indicator (1 : Paths → ℝ) := by
      ext b
      by_cases h : (b, p) ∈ bridgeTubeSet
      · have h' : b ∈ {b : Paths | (b, p) ∈ bridgeTubeSet} := h
        rw [Set.indicator_of_mem h, Set.indicator_of_mem h']; rfl
      · have h' : b ∉ {b : Paths | (b, p) ∈ bridgeTubeSet} := h
        rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
    unfold bridgeKernel; rw [← integral_indicator_one hsm, ← hind]
  rw [heq]
  have hsmU : StronglyMeasurable (Function.uncurry
      fun (b : Paths) (p : Paths × ℝ × ℝ) => bridgeTubeSet.indicator (fun _ => (1 : ℝ)) (b, p)) :=
    (measurable_const.indicator hUm).stronglyMeasurable
  exact hsmU.integral_prod_left.measurable

lemma measurable_bridgeKernel_const {μ : Measure Paths} (hμ : IsWienerLaw μ) (g : Paths) :
    Measurable (fun p : ℝ × ℝ => bridgeKernel μ g p.1 p.2) := by
  have := bridgeLaw_isProb hμ
  let V : Set (Paths × (ℝ × ℝ)) := {q | (q.1, g, q.2.1, q.2.2) ∈ bridgeTubeSet}
  have hVo : IsOpen V := isOpen_bridgeTubeSet.preimage
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have hVm : MeasurableSet V := hVo.measurableSet
  have heq : (fun p : ℝ × ℝ => bridgeKernel μ g p.1 p.2) =
      fun p => ∫ b : Paths, V.indicator (fun _ => (1 : ℝ)) (b, p) ∂(bridgeLaw μ) := by
    ext p
    have hsm : MeasurableSet {b : Paths | (b, g, p.1, p.2) ∈ bridgeTubeSet} :=
      (hVo.preimage (continuous_id.prodMk continuous_const)).measurableSet
    have hind : (fun b : Paths => V.indicator (fun _ => (1 : ℝ)) (b, p)) =
        {b : Paths | (b, g, p.1, p.2) ∈ bridgeTubeSet}.indicator (1 : Paths → ℝ) := by
      ext b
      by_cases h : (b, p) ∈ V
      · have h' : b ∈ {b : Paths | (b, g, p.1, p.2) ∈ bridgeTubeSet} := h
        rw [Set.indicator_of_mem h, Set.indicator_of_mem h']; rfl
      · have h' : b ∉ {b : Paths | (b, g, p.1, p.2) ∈ bridgeTubeSet} := h
        rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
    unfold bridgeKernel; rw [← integral_indicator_one hsm, ← hind]
  rw [heq]
  have hsmV : StronglyMeasurable (Function.uncurry
      fun (b : Paths) (p : ℝ × ℝ) => V.indicator (fun _ => (1 : ℝ)) (b, p)) :=
    (measurable_const.indicator hVm).stronglyMeasurable
  exact hsmV.integral_prod_left.measurable

lemma measurableSet_bridgeTubeSet_slice (g : Paths) (u₁ u₂ : ℝ) :
    MeasurableSet {b : Paths | (b, g, u₁, u₂) ∈ bridgeTubeSet} :=
  (isOpen_bridgeTubeSet.preimage (continuous_id.prodMk continuous_const)).measurableSet

lemma gamma1_le_bridgeKernel {μ : Measure Paths} (hμ : IsWienerLaw μ) (g : Paths)
    {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Set.Ioo (120 : ℝ) 180) (hu₂ : u₂ ∈ Set.Ioo (-180 : ℝ) (-120)) :
    gamma1 μ g ≤ bridgeKernel μ g u₁ u₂ := by
  have := bridgeLaw_isProb hμ
  have hsub : {b : Paths | ∀ s : unitInterval, |b.val s - g.val s| < 60} ∩
      {b : Paths | b.val 1 = 0} ⊆ {b : Paths | (b, g, u₁, u₂) ∈ bridgeTubeSet} := by
    rintro b ⟨hb, hb1⟩ s
    have hbz : (bridgeZero b).val s = b.val s := by
      change b.val s - s.val * b.val 1 = b.val s; rw [hb1]; ring
    change |(1 - s.val) * u₁ + s.val * u₂ + (bridgeZero b).val s - g.val s| < 240
    rw [hbz]
    have h1 := abs_lt.mp (hb s)
    have hl1 : -180 ≤ (1 - s.val) * u₁ + s.val * u₂ := by
      nlinarith [hu₁.1, hu₂.1, s.2.1, s.2.2]
    have hl2 : (1 - s.val) * u₁ + s.val * u₂ ≤ 180 := by
      nlinarith [hu₁.2, hu₂.2, s.2.1, s.2.2]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hnull : (bridgeLaw μ) {b : Paths | b.val 1 = 0}ᶜ = 0 :=
    ae_iff.mp (bridgeLaw_eval_one_ae hμ)
  have heq : (bridgeLaw μ).real ({b : Paths | ∀ s : unitInterval, |b.val s - g.val s| < 60} ∩
      {b : Paths | b.val 1 = 0}) = gamma1 μ g := by
    unfold gamma1 Measure.real
    congr 1
    exact measure_eq_measure_of_null_sdiff Set.inter_subset_left
      (measure_mono_null (fun b hb => fun h1 => hb.2 ⟨hb.1, h1⟩) hnull)
  rw [← heq]
  exact measureReal_mono hsub

noncomputable def pLeft (μ : Measure Paths) (X : Paths) (d u : ℝ) : ℝ :=
  stdPhi (X.val 1 + u - d) * bridgeKernel μ (bridgeMap X) d u

noncomputable def pRight (μ : Measure Paths) (X : Paths) (u d : ℝ) : ℝ :=
  stdPhi (X.val 1 + d - u) * bridgeKernel μ (bridgeMap X) u d

lemma pLeft_nonneg (μ : Measure Paths) (X : Paths) (d u : ℝ) : 0 ≤ pLeft μ X d u :=
  mul_nonneg (stdPhi_pos _).le (bridgeKernel_nonneg _ _ _ _)

lemma pRight_nonneg (μ : Measure Paths) (X : Paths) (u d : ℝ) : 0 ≤ pRight μ X u d :=
  mul_nonneg (stdPhi_pos _).le (bridgeKernel_nonneg _ _ _ _)

lemma pLeft_le_stdPhi {μ : Measure Paths} (hμ : IsWienerLaw μ) (X : Paths) (d u : ℝ) :
    pLeft μ X d u ≤ stdPhi (X.val 1 + u - d) :=
  mul_le_of_le_one_right (stdPhi_pos _).le (bridgeKernel_le_one hμ _ _ _)

lemma pRight_le_stdPhi {μ : Measure Paths} (hμ : IsWienerLaw μ) (X : Paths) (u d : ℝ) :
    pRight μ X u d ≤ stdPhi (X.val 1 + d - u) :=
  mul_le_of_le_one_right (stdPhi_pos _).le (bridgeKernel_le_one hμ _ _ _)

lemma integrableOn_pLeft {μ : Measure Paths} (hμ : IsWienerLaw μ)
    (X : Paths) (d : ℝ) {a b : ℝ} :
    IntegrableOn (fun u => pLeft μ X d u) (Set.Ioo a b) volume := by
  have hm1 : Measurable (fun u : ℝ => stdPhi (X.val 1 + u - d)) :=
    continuous_stdPhi.measurable.comp
      ((measurable_const.add measurable_id).sub measurable_const)
  have hpair : Measurable (fun u : ℝ => (d, u)) :=
    (measurable_const : Measurable fun _ : ℝ => d).prodMk measurable_id
  have hm2 : Measurable (fun u : ℝ => bridgeKernel μ (bridgeMap X) d u) :=
    Measurable.comp (g := fun p : ℝ × ℝ => bridgeKernel μ (bridgeMap X) p.1 p.2)
      (f := fun u : ℝ => (d, u)) (measurable_bridgeKernel_const hμ (bridgeMap X)) hpair
  have hm : Measurable (fun u : ℝ => pLeft μ X d u) := hm1.mul hm2
  have hC : ∀ u : ℝ, stdPhi u ≤ (Real.sqrt (2 * Real.pi))⁻¹ := fun u => by
    rw [stdPhi_eq]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u]))
  have hfin : volume (Set.Ioo a b) ≠ ⊤ := measure_Ioo_lt_top.ne
  have hconst : IntegrableOn (fun _ : ℝ => (Real.sqrt (2 * Real.pi))⁻¹) (Set.Ioo a b) volume :=
    integrableOn_const (hs := hfin)
  exact hconst.mono' hm.aestronglyMeasurable (ae_of_all _ fun u => by
    rw [Real.norm_of_nonneg (pLeft_nonneg μ X d u)]
    exact (pLeft_le_stdPhi hμ X d u).trans (hC _))

lemma integrableOn_pRight {μ : Measure Paths} (hμ : IsWienerLaw μ)
    (X : Paths) (d : ℝ) {a b : ℝ} :
    IntegrableOn (fun u => pRight μ X u d) (Set.Ioo a b) volume := by
  have hm1 : Measurable (fun u : ℝ => stdPhi (X.val 1 + d - u)) :=
    continuous_stdPhi.measurable.comp
      ((measurable_const.add measurable_const).sub measurable_id)
  have hpair : Measurable (fun u : ℝ => (u, d)) :=
    measurable_id.prodMk (measurable_const : Measurable fun _ : ℝ => d)
  have hm2 : Measurable (fun u : ℝ => bridgeKernel μ (bridgeMap X) u d) :=
    Measurable.comp (g := fun p : ℝ × ℝ => bridgeKernel μ (bridgeMap X) p.1 p.2)
      (f := fun u : ℝ => (u, d)) (measurable_bridgeKernel_const hμ (bridgeMap X)) hpair
  have hm : Measurable (fun u : ℝ => pRight μ X u d) := hm1.mul hm2
  have hC : ∀ u : ℝ, stdPhi u ≤ (Real.sqrt (2 * Real.pi))⁻¹ := fun u => by
    rw [stdPhi_eq]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u]))
  have hfin : volume (Set.Ioo a b) ≠ ⊤ := measure_Ioo_lt_top.ne
  have hconst : IntegrableOn (fun _ : ℝ => (Real.sqrt (2 * Real.pi))⁻¹) (Set.Ioo a b) volume :=
    integrableOn_const (hs := hfin)
  exact hconst.mono' hm.aestronglyMeasurable (ae_of_all _ fun u => by
    rw [Real.norm_of_nonneg (pRight_nonneg μ X u d)]
    exact (pRight_le_stdPhi hμ X u d).trans (hC _))

lemma tube_eq_integral_pLeft {μ : Measure Paths} (hμ : IsWienerLaw μ)
    (X : Paths) (d : ℝ) (J : Set ℝ) (hJm : MeasurableSet J)
    (_ : J ⊆ Set.Ioo (-240 : ℝ) 240) :
    μ.real {W : Paths | (∀ s : unitInterval, |d + W.val s - X.val s| < 240) ∧
      d + W.val 1 - X.val 1 ∈ J} =
      ∫ u in J, pLeft μ X d u := by
  have := hμ.1
  have := bridgeLaw_isProb hμ
  have hsf := wiener_single_factor hμ
  let S : Set Paths := {W | (∀ s : unitInterval, |d + W.val s - X.val s| < 240) ∧
    d + W.val 1 - X.val 1 ∈ J}
  have hSm : MeasurableSet S := by
    have hball : {W : Paths | ∀ s : unitInterval, |d + W.val s - X.val s| < 240} =
        {W : Paths | dist W.val (X.val - ContinuousMap.const unitInterval d) < 240} := by
      ext W
      simp only [Set.mem_ofPred_eq, ContinuousMap.dist_lt_iff (by norm_num : (0 : ℝ) < 240)]
      refine forall_congr' fun s => ?_
      rw [Real.dist_eq, ContinuousMap.sub_apply, ContinuousMap.const_apply]
      have he : W.val s - (X.val s - d) = d + W.val s - X.val s := by ring
      rw [he]
    have h1 : MeasurableSet {W : Paths | ∀ s : unitInterval, |d + W.val s - X.val s| < 240} := by
      rw [hball]
      exact (isOpen_lt ((continuous_subtype_val).dist continuous_const)
        continuous_const).measurableSet
    exact h1.inter (((measurable_const.add (measurable_paths_eval 1)).sub measurable_const) hJm)
  let A : Set (ℝ × Paths) := blockFromIncBridge ⁻¹' S
  have hAm : MeasurableSet A := measurable_blockFromIncBridge hSm
  have hS_eq : μ.real S = ((gaussianReal 0 1).prod (bridgeLaw μ)).real A := by
    calc μ.real S = (Measure.map blockFromIncBridge
          ((gaussianReal 0 1).prod (bridgeLaw μ))).real S := by rw [hsf]
      _ = ((gaussianReal 0 1).prod (bridgeLaw μ)).real A :=
          measureReal_map_apply measurable_blockFromIncBridge hSm
  change μ.real S = _
  rw [hS_eq,
    ← integral_indicator_one hAm,
    integral_prod (A.indicator (1 : ℝ × Paths → ℝ)) ((integrable_const (1 : ℝ)).indicator hAm)]
  have hslice : ∀ ξ : ℝ,
      (∫ b : Paths, A.indicator (1 : ℝ × Paths → ℝ) (ξ, b) ∂(bridgeLaw μ)) =
        J.indicator (fun u => bridgeKernel μ (bridgeMap X) d u) (d + ξ - X.val 1) := by
    intro ξ
    let u : ℝ := d + ξ - X.val 1
    have hae : ∀ᵐ b ∂(bridgeLaw μ), A.indicator (1 : ℝ × Paths → ℝ) (ξ, b) =
        J.indicator (fun _ => ({b' : Paths | (b', bridgeMap X, d, u) ∈ bridgeTubeSet}.indicator
          (1 : Paths → ℝ) b)) u := by
      filter_upwards [bridgeLaw_eval_one_ae hμ] with b hb1
      have hbz : ∀ s : unitInterval, (bridgeZero b).val s = b.val s := fun s => by
        change b.val s - s.val * b.val 1 = b.val s; rw [hb1]; ring
      have hev1 : d + (blockFromIncBridge (ξ, b)).val 1 - X.val 1 = u := by
        change d + ((1 : ℝ) * ξ + b.val 1) - X.val 1 = d + ξ - X.val 1; rw [hb1]; ring
      have hiff : (ξ, b) ∈ A ↔ u ∈ J ∧ (b, bridgeMap X, d, u) ∈ bridgeTubeSet := by
        change ((∀ s : unitInterval, |d + (s.val * ξ + b.val s) - X.val s| < 240) ∧
          d + (blockFromIncBridge (ξ, b)).val 1 - X.val 1 ∈ J) ↔ _
        rw [hev1, and_comm]
        refine and_congr_right fun _ => forall_congr' fun s => ?_
        change |d + (s.val * ξ + b.val s) - X.val s| < 240 ↔
          |(1 - s.val) * d + s.val * u + (bridgeZero b).val s -
            (X.val s - s.val * X.val 1)| < 240
        rw [hbz s]
        have he : d + (s.val * ξ + b.val s) - X.val s =
            (1 - s.val) * d + s.val * u + b.val s - (X.val s - s.val * X.val 1) := by
          simp only [u]; ring
        rw [he]
      by_cases hu : u ∈ J
      · by_cases hbt : (b, bridgeMap X, d, u) ∈ bridgeTubeSet
        · have hA : (ξ, b) ∈ A := hiff.mpr ⟨hu, hbt⟩
          have hbt' : b ∈ {b' : Paths | (b', bridgeMap X, d, u) ∈ bridgeTubeSet} := hbt
          rw [Set.indicator_of_mem hA, Set.indicator_of_mem hu, Set.indicator_of_mem hbt']; rfl
        · have hA : (ξ, b) ∉ A := fun h => hbt (hiff.mp h).2
          have hbt' : b ∉ {b' : Paths | (b', bridgeMap X, d, u) ∈ bridgeTubeSet} := hbt
          rw [Set.indicator_of_notMem hA, Set.indicator_of_mem hu, Set.indicator_of_notMem hbt']
      · have hA : (ξ, b) ∉ A := fun h => hu (hiff.mp h).1
        rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem hu]
    rw [integral_congr_ae hae]
    change _ = J.indicator (fun v => bridgeKernel μ (bridgeMap X) d v) u
    by_cases hu : u ∈ J
    · simp only [Set.indicator_of_mem hu]
      have hbm : MeasurableSet {b' : Paths | (b', bridgeMap X, d, u) ∈ bridgeTubeSet} :=
        measurableSet_bridgeTubeSet_slice _ _ _
      rw [integral_indicator_one hbm]; rfl
    · simp only [Set.indicator_of_notMem hu, integral_zero]
  simp_rw [hslice]
  rw [integral_stdGaussian]
  have htr := integral_add_right_eq_self (μ := volume)
    (fun u : ℝ => J.indicator (fun v => pLeft μ X d v) u) (d - X.val 1)
  have hfn : (fun ξ : ℝ => stdPhi ξ *
      J.indicator (fun u => bridgeKernel μ (bridgeMap X) d u) (d + ξ - X.val 1)) =
      fun ξ : ℝ => J.indicator (fun v => pLeft μ X d v) (ξ + (d - X.val 1)) := by
    ext ξ
    have hu : d + ξ - X.val 1 = ξ + (d - X.val 1) := by ring
    rw [hu]
    by_cases h : ξ + (d - X.val 1) ∈ J
    · simp only [Set.indicator_of_mem h, pLeft]
      congr 2; ring
    · simp [Set.indicator_of_notMem h]
  rw [hfn, htr, integral_indicator hJm]

lemma tubeDen_eq_integral {μ : Measure Paths} (hμ : IsWienerLaw μ) (X : Paths) (d : ℝ) :
    tubeDen μ X d = ∫ u in Set.Ioo (-240 : ℝ) 240, pLeft μ X d u := by
  rw [← tube_eq_integral_pLeft
    hμ X d (Set.Ioo (-240) 240) measurableSet_Ioo Set.Subset.rfl]
  unfold tubeDen
  congr 1; ext W
  exact ⟨fun h => ⟨h, abs_lt.mp (h 1)⟩, fun h => h.1⟩

lemma tubeNum_eq_integral {μ : Measure Paths} (hμ : IsWienerLaw μ) (X : Paths) (d : ℝ) :
    tubeNum μ X d = ∫ u in Set.Ioo (120 : ℝ) 180, pLeft μ X d u :=
  tube_eq_integral_pLeft
    hμ X d (Set.Ioo 120 180) measurableSet_Ioo
    (fun _ hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)

lemma pRight_eq_pLeft_negRev {μ : Measure Paths} (hμ : IsWienerLaw μ)
    (X : Paths) (u d : ℝ) :
    pRight μ X u d = pLeft μ (negRevPath X) (-d) (-u) := by
  unfold pRight pLeft
  have h1 : (negRevPath X).val 1 + -u - -d = X.val 1 + d - u := by
    have hr1 : unitRev 1 = 0 := by ext; simp [unitRev]
    change -(X.val (unitRev 1) - X.val 1) + -u - -d = X.val 1 + d - u
    rw [hr1, X.2]; ring
  rw [h1]
  congr 1
  have hbm_nr : ∀ w : Paths, ∀ s : unitInterval,
      (bridgeMap (negRevPath w)).val s = -((bridgeMap w).val (unitRev s)) := fun w s => by
    have hr1 : unitRev 1 = 0 := by ext; simp [unitRev]
    change -(w.val (unitRev s) - w.val 1) - s.val * (-(w.val (unitRev 1) - w.val 1)) =
      -(w.val (unitRev s) - (1 - s.val) * w.val 1)
    rw [hr1, w.2]; ring
  have hbz_bm : ∀ w : Paths, bridgeZero (bridgeMap w) = bridgeMap w := fun w => by
    ext s
    have h1w : (bridgeMap w).val 1 = 0 := by change w.val 1 - 1 * w.val 1 = 0; ring
    change (bridgeMap w).val s - s.val * (bridgeMap w).val 1 = (bridgeMap w).val s
    rw [h1w]; ring
  have hS1 : MeasurableSet {b : Paths | (b, bridgeMap X, u, d) ∈ bridgeTubeSet} :=
    measurableSet_bridgeTubeSet_slice _ _ _
  have hS2 : MeasurableSet {b : Paths | (b, bridgeMap (negRevPath X), -d, -u) ∈ bridgeTubeSet} :=
    measurableSet_bridgeTubeSet_slice _ _ _
  unfold bridgeKernel bridgeLaw
  conv_rhs => rw [← wiener_map_negRev hμ]
  rw [Measure.map_map measurable_bridgeMap measurable_negRevPath,
    measureReal_map_apply measurable_bridgeMap hS1,
    measureReal_map_apply (measurable_bridgeMap.comp measurable_negRevPath) hS2]
  congr 1; ext w
  change (∀ s : unitInterval, |(1 - s.val) * u + s.val * d +
      (bridgeZero (bridgeMap w)).val s - (bridgeMap X).val s| < 240) ↔
    (∀ s : unitInterval, |(1 - s.val) * (-d) + s.val * (-u) +
      (bridgeZero (bridgeMap (negRevPath w))).val s - (bridgeMap (negRevPath X)).val s| < 240)
  simp_rw [hbz_bm, hbm_nr]
  have hlin : ∀ s : unitInterval,
      (1 - s.val) * (-d) + s.val * (-u) + -((bridgeMap w).val (unitRev s)) -
        -((bridgeMap X).val (unitRev s)) =
      -((1 - (unitRev s).val) * u + (unitRev s).val * d +
        (bridgeMap w).val (unitRev s) - (bridgeMap X).val (unitRev s)) := fun s => by
    simp only [unitRev]; ring
  simp_rw [hlin, abs_neg]
  have hinv : ∀ s : unitInterval, unitRev (unitRev s) = s := fun s => by ext; simp [unitRev]
  exact ⟨fun h s => h (unitRev s), fun h s => by simpa [hinv s] using h (unitRev s)⟩

lemma integral_pRight_full {μ : Measure Paths} (hμ : IsWienerLaw μ) (X : Paths) (d : ℝ) :
    ∫ u in Set.Ioo (-240 : ℝ) 240, pRight μ X u d = tubeDen μ (negRevPath X) (-d) := by
  rw [tubeDen_eq_integral hμ]
  simp_rw [pRight_eq_pLeft_negRev hμ]
  let f : ℝ → ℝ := (Set.Ioo (-240 : ℝ) 240).indicator fun v => pLeft μ (negRevPath X) (-d) v
  have h1 : ∫ u in Set.Ioo (-240 : ℝ) 240, pLeft μ (negRevPath X) (-d) (-u) =
      ∫ u : ℝ, f (-u) := by
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    have hiff : -u ∈ Set.Ioo (-240 : ℝ) 240 ↔ u ∈ Set.Ioo (-240 : ℝ) 240 := by
      simp only [Set.mem_Ioo]; constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
    by_cases hu : u ∈ Set.Ioo (-240 : ℝ) 240
    · simp [f, Set.indicator_of_mem hu, Set.indicator_of_mem (hiff.mpr hu)]
    · have hnu : -u ∉ Set.Ioo (-240 : ℝ) 240 := fun h => hu (hiff.mp h)
      simp [f, Set.indicator_of_notMem hu, Set.indicator_of_notMem hnu]
  rw [h1, integral_neg_eq_self f, integral_indicator measurableSet_Ioo]

lemma integral_pRight_sub {μ : Measure Paths} (hμ : IsWienerLaw μ) (X : Paths) (d : ℝ) :
    ∫ u in Set.Ioo (-180 : ℝ) (-120), pRight μ X u d = tubeNum μ (negRevPath X) (-d) := by
  rw [tubeNum_eq_integral hμ]
  simp_rw [pRight_eq_pLeft_negRev hμ]
  let f : ℝ → ℝ := (Set.Ioo (120 : ℝ) 180).indicator fun v => pLeft μ (negRevPath X) (-d) v
  have h1 : ∫ u in Set.Ioo (-180 : ℝ) (-120), pLeft μ (negRevPath X) (-d) (-u) =
      ∫ u : ℝ, f (-u) := by
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    have hiff : -u ∈ Set.Ioo (120 : ℝ) 180 ↔ u ∈ Set.Ioo (-180 : ℝ) (-120) := by
      simp only [Set.mem_Ioo]; constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
    by_cases hu : u ∈ Set.Ioo (-180 : ℝ) (-120)
    · simp [f, Set.indicator_of_mem hu, Set.indicator_of_mem (hiff.mpr hu)]
    · have hnu : -u ∉ Set.Ioo (120 : ℝ) 180 := fun h => hu (hiff.mp h)
      simp [f, Set.indicator_of_notMem hu, Set.indicator_of_notMem hnu]
  rw [h1, integral_neg_eq_self f, integral_indicator measurableSet_Ioo]

noncomputable def psiM (M B η : ℝ) : ℝ :=
  if η ≤ M - 480 then 0
  else if η < M + 240 then min 1 (B * (stdPhi M / stdPhi (η - 240)))
  else 1

lemma psiM_nonneg (M : ℝ) {B : ℝ} (hB : 0 ≤ B) (η : ℝ) : 0 ≤ psiM M B η := by
  unfold psiM
  split_ifs
  · exact le_rfl
  · exact le_min zero_le_one (mul_nonneg hB (div_nonneg (stdPhi_pos _).le (stdPhi_pos _).le))
  · exact zero_le_one

lemma psiM_le_one (M B η : ℝ) : psiM M B η ≤ 1 := by
  unfold psiM
  split_ifs
  · exact zero_le_one
  · exact min_le_left _ _
  · exact le_rfl

lemma measurable_psiM (M : ℝ) : Measurable (fun p : ℝ × ℝ => psiM M p.1 p.2) := by
  unfold psiM
  refine Measurable.ite (measurable_snd measurableSet_Iic) measurable_const ?_
  refine Measurable.ite (measurable_snd measurableSet_Iio) ?_ measurable_const
  exact measurable_const.min (measurable_fst.mul (measurable_const.div
    (continuous_stdPhi.measurable.comp (measurable_snd.sub measurable_const))))

noncomputable def midWeight (μ : Measure Paths) (X₀ : Paths) (η : ℝ) (g₁ X₂ : Paths)
    (d₀ d₃ u₁ u₂ : ℝ) : ℝ :=
  pLeft μ X₀ d₀ u₁ * pRight μ X₂ u₂ d₃ * stdPhi (η + u₂ - u₁) * bridgeKernel μ g₁ u₁ u₂

lemma block_kernel_le_psiM {μ : Measure Paths} (hμ : IsWienerLaw μ)
    {M : ℝ} (hM : 1440 < M)
    {X₀ : Paths} (hX₀ : ∀ d ∈ Set.Ioo (-240 : ℝ) 240,
      tubeDen μ X₀ d ≤ bufBound μ X₀ * tubeNum μ X₀ d)
    (η : ℝ)
    {g₁ : Paths} (hg₁ : 0 < gamma1 μ g₁)
    {X₂ : Paths} (hX₂ : ∀ d ∈ Set.Ioo (-240 : ℝ) 240,
      tubeDen μ (negRevPath X₂) d ≤ bufBound μ (negRevPath X₂) * tubeNum μ (negRevPath X₂) d)
    {d₀ d₃ : ℝ} (hd₀ : d₀ ∈ Set.Ioo (-240 : ℝ) 240) (hd₃ : d₃ ∈ Set.Ioo (-240 : ℝ) 240) :
    let B : ℝ := bufBound μ X₀ * bufBound μ (negRevPath X₂) * (gamma1 μ g₁)⁻¹
    let I : Set ℝ := Set.Ioo (-240 : ℝ) 240
    (∫ u₁ in I, ∫ u₂ in I,
        (if M ≤ η + u₂ - u₁ then (1 : ℝ) else 0) * midWeight μ X₀ η g₁ X₂ d₀ d₃ u₁ u₂) ≤
      psiM M B η * (∫ u₁ in I, ∫ u₂ in I, midWeight μ X₀ η g₁ X₂ d₀ d₃ u₁ u₂) := by
  let B : ℝ := bufBound μ X₀ * bufBound μ (negRevPath X₂) * (gamma1 μ g₁)⁻¹
  let I : Set ℝ := Set.Ioo (-240 : ℝ) 240
  let w : ℝ → ℝ → ℝ := midWeight μ X₀ η g₁ X₂ d₀ d₃
  have hw_nn : ∀ u₁ u₂, 0 ≤ w u₁ u₂ := fun u₁ u₂ =>
    mul_nonneg (mul_nonneg (mul_nonneg (pLeft_nonneg μ X₀ d₀ u₁)
      (pRight_nonneg μ X₂ u₂ d₃)) (stdPhi_pos _).le) (bridgeKernel_nonneg μ g₁ u₁ u₂)
  have hC : ∀ x : ℝ, stdPhi x ≤ (Real.sqrt (2 * Real.pi))⁻¹ := fun x => by
    rw [stdPhi_eq]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))
  have hw_m : Measurable (fun p : ℝ × ℝ => w p.1 p.2) :=
    ((((continuous_stdPhi.measurable.comp
        ((measurable_const.add measurable_fst).sub measurable_const)).mul
      ((measurable_bridgeKernel_const hμ _).comp
        ( (measurable_const.prodMk measurable_fst)))).mul
      ((continuous_stdPhi.measurable.comp
        ((measurable_const.add measurable_const).sub measurable_snd)).mul
      ((measurable_bridgeKernel_const hμ _).comp
        ( (measurable_snd.prodMk measurable_const))))).mul
      (continuous_stdPhi.measurable.comp
        ((measurable_const.add measurable_snd).sub measurable_fst))).mul
      ((measurable_bridgeKernel_const hμ _).comp
        ( measurable_id))
  have hw_int : ∀ u₁ : ℝ, IntegrableOn (fun u₂ => w u₁ u₂) I volume := fun u₁ => by
    have hc : IntegrableOn (fun _ : ℝ => ((Real.sqrt (2 * Real.pi))⁻¹) ^ 3) I volume :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    refine hc.mono' (hw_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun u₂ => ?_)
    rw [Real.norm_of_nonneg (hw_nn u₁ u₂)]
    have h1 := (pLeft_le_stdPhi hμ X₀ d₀ u₁).trans (hC _)
    have h2 := (pRight_le_stdPhi hμ X₂ u₂ d₃).trans (hC _)
    have h3 := hC (η + u₂ - u₁)
    have h4 := bridgeKernel_le_one hμ g₁ u₁ u₂
    calc w u₁ u₂ ≤ pLeft μ X₀ d₀ u₁ * pRight μ X₂ u₂ d₃ * stdPhi (η + u₂ - u₁) * 1 :=
          mul_le_mul_of_nonneg_left h4 (by
            exact mul_nonneg (mul_nonneg (pLeft_nonneg _ _ _ _)
              (pRight_nonneg _ _ _ _)) (stdPhi_pos _).le)
      _ ≤ ((Real.sqrt (2 * Real.pi))⁻¹) ^ 3 := by
          rw [mul_one, pow_succ, pow_two]
          exact mul_le_mul (mul_le_mul h1 h2 (pRight_nonneg _ _ _ _) (by positivity))
            h3 (stdPhi_pos _).le (by positivity)
  have houter_int : IntegrableOn (fun u₁ => ∫ u₂ in I, w u₁ u₂) I volume := by
    have hprod_int : IntegrableOn (fun p : ℝ × ℝ => w p.1 p.2) (I ×ˢ I) (volume.prod volume) := by
      have hc : IntegrableOn (fun _ : ℝ × ℝ => ((Real.sqrt (2 * Real.pi))⁻¹) ^ 3) (I ×ˢ I)
          (volume.prod volume) := integrableOn_const (hs := by
        rw [Measure.prod_prod]
        exact (ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top).ne)
      refine hc.mono' hw_m.aestronglyMeasurable (ae_of_all _ fun p => ?_)
      rw [Real.norm_of_nonneg (hw_nn p.1 p.2)]
      have h1 := (pLeft_le_stdPhi hμ X₀ d₀ p.1).trans (hC _)
      have h2 := (pRight_le_stdPhi hμ X₂ p.2 d₃).trans (hC _)
      have h3 := hC (η + p.2 - p.1)
      have h4 := bridgeKernel_le_one hμ g₁ p.1 p.2
      calc w p.1 p.2 ≤ pLeft μ X₀ d₀ p.1 * pRight μ X₂ p.2 d₃ * stdPhi (η + p.2 - p.1) * 1 :=
            mul_le_mul_of_nonneg_left h4 (mul_nonneg (mul_nonneg
              (pLeft_nonneg _ _ _ _) (pRight_nonneg _ _ _ _))
              (stdPhi_pos _).le)
        _ ≤ ((Real.sqrt (2 * Real.pi))⁻¹) ^ 3 := by
            rw [mul_one, pow_succ, pow_two]
            exact mul_le_mul (mul_le_mul h1 h2 (pRight_nonneg _ _ _ _) (by positivity))
              h3 (stdPhi_pos _).le (by positivity)
    have hpi : Integrable (fun p : ℝ × ℝ => w p.1 p.2)
        ((volume.restrict I).prod (volume.restrict I)) := by
      rw [Measure.prod_restrict]; exact hprod_int
    exact hpi.integral_prod_left
  have htriv : (∫ u₁ in I, ∫ u₂ in I, (if M ≤ η + u₂ - u₁ then (1 : ℝ) else 0) * w u₁ u₂) ≤
      ∫ u₁ in I, ∫ u₂ in I, w u₁ u₂ := by
    refine setIntegral_mono_on ?_ houter_int measurableSet_Ioo fun u₁ _ => ?_
    · refine houter_int.mono' ?_ (ae_of_all _ fun u₁ => ?_)
      · have hm_ind : Measurable (fun p : ℝ × ℝ =>
            (if M ≤ η + p.2 - p.1 then (1 : ℝ) else 0) * w p.1 p.2) :=
          (Measurable.ite (((measurable_const.add measurable_snd).sub measurable_fst)
            measurableSet_Ici) measurable_const measurable_const).mul hw_m
        exact (StronglyMeasurable.integral_prod_right' (ν := volume.restrict I)
          hm_ind.stronglyMeasurable).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (integral_nonneg fun u₂ =>
          mul_nonneg (by split_ifs <;> norm_num) (hw_nn u₁ u₂))]
        refine setIntegral_mono_on ?_ (hw_int u₁) measurableSet_Ioo fun u₂ _ => ?_
        · exact (hw_int u₁).mono' (((Measurable.ite (((measurable_const.add measurable_id).sub
              measurable_const) measurableSet_Ici) measurable_const measurable_const).mul
              (hw_m.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
            (ae_of_all _ fun u₂ => by
              rw [Real.norm_of_nonneg (mul_nonneg (by split_ifs <;> norm_num) (hw_nn u₁ u₂))]
              split_ifs <;> simp [hw_nn u₁ u₂])
        · split_ifs <;> simp [hw_nn u₁ u₂]
    · refine setIntegral_mono_on ?_ (hw_int u₁) measurableSet_Ioo fun u₂ _ => ?_
      · exact (hw_int u₁).mono' (((Measurable.ite (((measurable_const.add measurable_id).sub
            measurable_const) measurableSet_Ici) measurable_const measurable_const).mul
            (hw_m.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
          (ae_of_all _ fun u₂ => by
            rw [Real.norm_of_nonneg (mul_nonneg (by split_ifs <;> norm_num) (hw_nn u₁ u₂))]
            split_ifs <;> simp [hw_nn u₁ u₂])
      · split_ifs <;> simp [hw_nn u₁ u₂]
  have hden_nn : 0 ≤ ∫ u₁ in I, ∫ u₂ in I, w u₁ u₂ :=
    integral_nonneg fun u₁ => integral_nonneg fun u₂ => hw_nn u₁ u₂
  dsimp only
  unfold psiM
  split_ifs with h1 h2
  · rw [zero_mul]
    refine le_of_eq ?_
    refine setIntegral_eq_zero_of_forall_eq_zero fun u₁ hu₁ => ?_
    refine setIntegral_eq_zero_of_forall_eq_zero fun u₂ hu₂ => ?_
    have hlt : ¬ M ≤ η + u₂ - u₁ := by linarith [hu₁.1, hu₂.2]
    rw [if_neg hlt, zero_mul]
  · by_cases hmin : (1 : ℝ) ≤ B * (stdPhi M / stdPhi (η - 240))
    · rw [min_eq_left hmin, one_mul]; exact htriv
    · rw [min_eq_right (le_of_not_ge hmin)]
      have hnum_le : (∫ u₁ in I, ∫ u₂ in I,
          (if M ≤ η + u₂ - u₁ then (1 : ℝ) else 0) * w u₁ u₂) ≤
          stdPhi M * tubeDen μ X₀ d₀ * tubeDen μ (negRevPath X₂) (-d₃) := by
        have hpt : ∀ u₁ u₂ : ℝ,
            (if M ≤ η + u₂ - u₁ then (1 : ℝ) else 0) * w u₁ u₂ ≤
              stdPhi M * pLeft μ X₀ d₀ u₁ * pRight μ X₂ u₂ d₃ := by
          intro u₁ u₂
          split_ifs with hm
          · rw [one_mul]
            have hphi : stdPhi (η + u₂ - u₁) ≤ stdPhi M :=
              stdPhi_anti_nonneg (by linarith) hm
            have hbk : bridgeKernel μ g₁ u₁ u₂ ≤ 1 :=
              bridgeKernel_le_one hμ g₁ u₁ u₂
            calc pLeft μ X₀ d₀ u₁ * pRight μ X₂ u₂ d₃ * stdPhi (η + u₂ - u₁) *
                    bridgeKernel μ g₁ u₁ u₂
                ≤ pLeft μ X₀ d₀ u₁ * pRight μ X₂ u₂ d₃ * stdPhi M * 1 :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hphi (mul_nonneg
                    (pLeft_nonneg _ _ _ _) (pRight_nonneg _ _ _ _)))
                    hbk (bridgeKernel_nonneg _ _ _ _)
                    (mul_nonneg (mul_nonneg (pLeft_nonneg _ _ _ _)
                      (pRight_nonneg _ _ _ _)) (stdPhi_pos _).le)
              _ = stdPhi M * pLeft μ X₀ d₀ u₁ * pRight μ X₂ u₂ d₃ := by ring
          · rw [zero_mul]
            exact mul_nonneg (mul_nonneg (stdPhi_pos _).le (pLeft_nonneg _ _ _ _))
              (pRight_nonneg _ _ _ _)
        have hiL := integrableOn_pLeft
          hμ X₀ d₀ (a := -240) (b := 240)
        have hiR := integrableOn_pRight
          hμ X₂ d₃ (a := -240) (b := 240)
        calc (∫ u₁ in I, ∫ u₂ in I, (if M ≤ η + u₂ - u₁ then (1 : ℝ) else 0) * w u₁ u₂)
            ≤ ∫ u₁ in I, ∫ u₂ in I, stdPhi M * pLeft μ X₀ d₀ u₁ * pRight μ X₂ u₂ d₃ := by
              refine setIntegral_mono_on ?_ ?_ measurableSet_Ioo fun u₁ _ => ?_
              · refine houter_int.mono' ?_ (ae_of_all _ fun u₁ => ?_)
                · exact (StronglyMeasurable.integral_prod_right' (ν := volume.restrict I)
                    (((Measurable.ite (((measurable_const.add measurable_snd).sub measurable_fst)
                      measurableSet_Ici) measurable_const measurable_const).mul
                      hw_m).stronglyMeasurable)).aestronglyMeasurable
                · rw [Real.norm_of_nonneg (integral_nonneg fun u₂ =>
                    mul_nonneg (by split_ifs <;> norm_num) (hw_nn u₁ u₂))]
                  refine setIntegral_mono_on ((hw_int u₁).mono'
                    (((Measurable.ite (((measurable_const.add measurable_id).sub measurable_const)
                      measurableSet_Ici) measurable_const measurable_const).mul
                      (hw_m.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
                    (ae_of_all _ fun u₂ => by
                      rw [Real.norm_of_nonneg (mul_nonneg (by split_ifs <;> norm_num) (hw_nn u₁
                        u₂))]
                      split_ifs <;> simp [hw_nn u₁ u₂])) (hw_int u₁) measurableSet_Ioo
                    fun u₂ _ => by split_ifs <;> simp [hw_nn u₁ u₂]
              · simp_rw [integral_const_mul]
                exact (hiL.const_mul (stdPhi M)).mul_const _
              · refine setIntegral_mono_on ((hw_int u₁).mono'
                  (((Measurable.ite (((measurable_const.add measurable_id).sub measurable_const)
                    measurableSet_Ici) measurable_const measurable_const).mul
                    (hw_m.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
                  (ae_of_all _ fun u₂ => by
                    rw [Real.norm_of_nonneg (mul_nonneg (by split_ifs <;> norm_num) (hw_nn u₁ u₂))]
                    split_ifs <;> simp [hw_nn u₁ u₂]))
                  (hiR.const_mul _) measurableSet_Ioo fun u₂ _ => hpt u₁ u₂
          _ = stdPhi M * (∫ u₁ in I, pLeft μ X₀ d₀ u₁) * (∫ u₂ in I, pRight μ X₂ u₂ d₃) := by
              simp_rw [integral_const_mul, integral_mul_const, ← integral_const_mul]
          _ = stdPhi M * tubeDen μ X₀ d₀ * tubeDen μ (negRevPath X₂) (-d₃) := by
              rw [tubeDen_eq_integral
                  hμ,
                integral_pRight_full hμ]
      let I₁ : Set ℝ := Set.Ioo (120 : ℝ) 180
      let I₂ : Set ℝ := Set.Ioo (-180 : ℝ) (-120)
      have hI₁ : I₁ ⊆ I := fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩
      have hI₂ : I₂ ⊆ I := fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩
      have hden_ge : stdPhi (η - 240) * gamma1 μ g₁ *
          tubeNum μ X₀ d₀ * tubeNum μ (negRevPath X₂) (-d₃) ≤
          ∫ u₁ in I, ∫ u₂ in I, w u₁ u₂ := by
        have hiL1 := integrableOn_pLeft
          hμ X₀ d₀ (a := 120) (b := 180)
        have hiR2 := integrableOn_pRight
          hμ X₂ d₃ (a := -180) (b := -120)
        have hpt : ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂,
            stdPhi (η - 240) * gamma1 μ g₁ * pLeft μ X₀ d₀ u₁ * pRight μ X₂ u₂ d₃ ≤ w u₁ u₂ := by
          intro u₁ hu₁ u₂ hu₂
          have hpos_arg : 0 ≤ η + u₂ - u₁ := by linarith [h1, hu₁.2, hu₂.1]
          have hle_arg : η + u₂ - u₁ ≤ η - 240 := by linarith [hu₁.1, hu₂.2]
          have hphi : stdPhi (η - 240) ≤ stdPhi (η + u₂ - u₁) :=
            stdPhi_anti_nonneg hpos_arg hle_arg
          have hbk : gamma1 μ g₁ ≤ bridgeKernel μ g₁ u₁ u₂ :=
            gamma1_le_bridgeKernel hμ g₁ hu₁ hu₂
          calc stdPhi (η - 240) * gamma1 μ g₁ * pLeft μ X₀ d₀ u₁ * pRight μ X₂ u₂ d₃
              = pLeft μ X₀ d₀ u₁ * pRight μ X₂ u₂ d₃ * (stdPhi (η - 240) * gamma1 μ g₁) := by ring
            _ ≤ pLeft μ X₀ d₀ u₁ * pRight μ X₂ u₂ d₃ *
                  (stdPhi (η + u₂ - u₁) * bridgeKernel μ g₁ u₁ u₂) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hphi hbk hg₁.le (stdPhi_pos _).le)
                  (mul_nonneg (pLeft_nonneg _ _ _ _) (pRight_nonneg _ _ _ _))
            _ = w u₁ u₂ := by simp only [w, midWeight]; ring
        calc stdPhi (η - 240) * gamma1 μ g₁ *
                tubeNum μ X₀ d₀ * tubeNum μ (negRevPath X₂) (-d₃)
            = stdPhi (η - 240) * gamma1 μ g₁ *
                (∫ u₁ in I₁, pLeft μ X₀ d₀ u₁) * (∫ u₂ in I₂, pRight μ X₂ u₂ d₃) := by
              rw [tubeNum_eq_integral
                  hμ,
                integral_pRight_sub hμ]
          _ = ∫ u₁ in I₁, ∫ u₂ in I₂,
                stdPhi (η - 240) * gamma1 μ g₁ * pLeft μ X₀ d₀ u₁ * pRight μ X₂ u₂ d₃ := by
              simp_rw [integral_const_mul, integral_mul_const, ← integral_const_mul]
          _ ≤ ∫ u₁ in I₁, ∫ u₂ in I₂, w u₁ u₂ := by
              refine setIntegral_mono_on ?_ (houter_int.mono_set hI₁ |> fun _ => ?_)
                measurableSet_Ioo fun u₁ hu₁ =>
                setIntegral_mono_on (hiR2.const_mul _) ((hw_int u₁).mono_set hI₂)
                  measurableSet_Ioo fun u₂ hu₂ => hpt u₁ hu₁ u₂ hu₂
              · simp_rw [integral_const_mul]
                exact (hiL1.const_mul _).mul_const _
              · refine (houter_int.mono_set hI₁).mono'
                  (StronglyMeasurable.integral_prod_right' (ν := volume.restrict I₂)
                    hw_m.stronglyMeasurable).aestronglyMeasurable
                  (ae_of_all _ fun u₁ => by
                    rw [Real.norm_of_nonneg (integral_nonneg fun u₂ => hw_nn u₁ u₂)]
                    exact setIntegral_mono_set (hw_int u₁)
                      (ae_of_all _ fun u₂ => hw_nn u₁ u₂) (Eventually.of_forall hI₂))
          _ ≤ ∫ u₁ in I₁, ∫ u₂ in I, w u₁ u₂ := by
              refine setIntegral_mono_on ?_ (houter_int.mono_set hI₁) measurableSet_Ioo
                fun u₁ _ => setIntegral_mono_set (hw_int u₁)
                  (ae_of_all _ fun u₂ => hw_nn u₁ u₂) (Eventually.of_forall hI₂)
              exact (houter_int.mono_set hI₁).mono'
                (StronglyMeasurable.integral_prod_right' (ν := volume.restrict I₂)
                  hw_m.stronglyMeasurable).aestronglyMeasurable
                (ae_of_all _ fun u₁ => by
                  rw [Real.norm_of_nonneg (integral_nonneg fun u₂ => hw_nn u₁ u₂)]
                  exact setIntegral_mono_set (hw_int u₁)
                    (ae_of_all _ fun u₂ => hw_nn u₁ u₂) (Eventually.of_forall hI₂))
          _ ≤ ∫ u₁ in I, ∫ u₂ in I, w u₁ u₂ :=
              setIntegral_mono_set houter_int
                (ae_of_all _ fun u₁ => integral_nonneg fun u₂ => hw_nn u₁ u₂)
                (Eventually.of_forall hI₁)
      have hnd₃ : -d₃ ∈ Set.Ioo (-240 : ℝ) 240 := ⟨by linarith [hd₃.2], by linarith [hd₃.1]⟩
      have hb0 := hX₀ d₀ hd₀
      have hb2 := hX₂ (-d₃) hnd₃
      have hB0 : 0 ≤ bufBound μ X₀ := zero_le_one.trans (one_le_bufBound μ X₀)
      have hB2 : 0 ≤ bufBound μ (negRevPath X₂) :=
        zero_le_one.trans (one_le_bufBound μ (negRevPath X₂))
      have hphi_pos : 0 < stdPhi (η - 240) := stdPhi_pos _
      calc (∫ u₁ in I, ∫ u₂ in I, (if M ≤ η + u₂ - u₁ then (1 : ℝ) else 0) * w u₁ u₂)
          ≤ stdPhi M * (bufBound μ X₀ * tubeNum μ X₀ d₀) *
              (bufBound μ (negRevPath X₂) * tubeNum μ (negRevPath X₂) (-d₃)) :=
            hnum_le.trans (mul_le_mul
              (mul_le_mul_of_nonneg_left hb0 (stdPhi_pos M).le) hb2
              measureReal_nonneg (mul_nonneg (stdPhi_pos M).le
                (mul_nonneg hB0 measureReal_nonneg)))
        _ = B * (stdPhi M / stdPhi (η - 240)) *
              (stdPhi (η - 240) * gamma1 μ g₁ *
                tubeNum μ X₀ d₀ * tubeNum μ (negRevPath X₂) (-d₃)) := by
            simp only [B]
            have h1ne : gamma1 μ g₁ ≠ 0 := hg₁.ne'
            have h2ne : stdPhi (η - 240) ≠ 0 := hphi_pos.ne'
            field_simp
        _ ≤ B * (stdPhi M / stdPhi (η - 240)) * (∫ u₁ in I, ∫ u₂ in I, w u₁ u₂) :=
            mul_le_mul_of_nonneg_left hden_ge (mul_nonneg
              (mul_nonneg (mul_nonneg (zero_le_one.trans (one_le_bufBound μ _))
                (zero_le_one.trans (one_le_bufBound μ _))) (inv_nonneg.mpr hg₁.le))
              (div_nonneg (stdPhi_pos M).le (stdPhi_pos _).le))
  · rw [one_mul]; exact htriv

/-! ### Section 3.2: 3N-block conditional upper bound and uniform large-M decay -/

noncomputable def rN (N : ℕ) : ℝ := 240 / Real.sqrt (3 * (N : ℝ))

lemma rN_pos {N : ℕ} (hN : 1 ≤ N) : 0 < rN N := by
  unfold rN
  have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  positivity

noncomputable def Zj (N : ℕ) (hN : 1 ≤ N) (j : Fin N) (w : Paths) : ℝ :=
  gridInc (unifGrid (3 * N) (by omega)) w ⟨3 * j.val + 1, by omega⟩

lemma integral_shift_fubini3 (W : ℝ → ℝ → ℝ → ℝ) (c₀ c₁ c₂ : ℝ)
    (hWm : Measurable (fun p : ℝ × ℝ × ℝ => W p.1 p.2.1 p.2.2))
    (hW0 : ∀ u₁ u₂ d₃, 0 ≤ W u₁ u₂ d₃)
    (hWdom : ∀ u₁ u₂ d₃,
      W u₁ u₂ d₃ ≤ stdPhi (u₁ + c₀) * stdPhi (u₂ - u₁ + c₁) * stdPhi (d₃ - u₂ + c₂)) :
    (∫ q₂ : ℝ, ∫ u₁ : ℝ, ∫ u₂ : ℝ, W u₁ u₂ (q₂ - c₂ + u₂)) =
      ∫ d₃ : ℝ, ∫ u₁ : ℝ, ∫ u₂ : ℝ, W u₁ u₂ d₃ := by
  have hphi1 : ∀ r : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal (stdPhi (z + r)) = 1 := fun r => by
    rw [lintegral_add_right_eq_self (fun z => ENNReal.ofReal (stdPhi z)) r]
    have h1 : ∫ z : ℝ, stdPhi z = 1 := by
      have := integral_stdGaussian fun _ => (1 : ℝ); simpa using this.symm
    have hint : Integrable stdPhi volume := integrable_of_integral_eq_one h1
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z => (stdPhi_pos z).le), h1,
      ENNReal.ofReal_one]
  have hm3 : Measurable (fun p : ℝ × ℝ × ℝ => W p.2.1 p.2.2 (p.1 - c₂ + p.2.2)) :=
    hWm.comp ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).prodMk
        ((measurable_fst.sub measurable_const).add (measurable_snd.comp measurable_snd))))
  have hswap_enn :
      (∫⁻ q₂ : ℝ, ∫⁻ u₁ : ℝ, ∫⁻ u₂ : ℝ, ENNReal.ofReal (W u₁ u₂ (q₂ - c₂ + u₂))) =
        ∫⁻ d₃ : ℝ, ∫⁻ u₁ : ℝ, ∫⁻ u₂ : ℝ, ENNReal.ofReal (W u₁ u₂ d₃) := by
    have hm_sw1 : AEMeasurable
        (Function.uncurry fun q₂ u₁ : ℝ => ∫⁻ u₂ : ℝ, ENNReal.ofReal (W u₁ u₂ (q₂ - c₂ + u₂)))
        (volume.prod volume) := by
      have h : Measurable (Function.uncurry fun (p : ℝ × ℝ) (u₂ : ℝ) =>
          ENNReal.ofReal (W p.2 u₂ (p.1 - c₂ + u₂))) :=
        (hm3.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).ennreal_ofReal
      exact h.lintegral_prod_right.aemeasurable
    rw [lintegral_lintegral_swap hm_sw1]
    have hin : ∀ u₁ : ℝ,
        (∫⁻ q₂ : ℝ, ∫⁻ u₂ : ℝ, ENNReal.ofReal (W u₁ u₂ (q₂ - c₂ + u₂))) =
          ∫⁻ d₃ : ℝ, ∫⁻ u₂ : ℝ, ENNReal.ofReal (W u₁ u₂ d₃) := fun u₁ => by
      have hm_a : AEMeasurable
          (Function.uncurry fun q₂ u₂ : ℝ => ENNReal.ofReal (W u₁ u₂ (q₂ - c₂ + u₂)))
          (volume.prod volume) :=
        (hm3.comp (measurable_fst.prodMk
          (measurable_const.prodMk measurable_snd))).ennreal_ofReal.aemeasurable
      rw [lintegral_lintegral_swap hm_a]
      have hsh : ∀ u₂ : ℝ, (∫⁻ q₂ : ℝ, ENNReal.ofReal (W u₁ u₂ (q₂ - c₂ + u₂))) =
          ∫⁻ d₃ : ℝ, ENNReal.ofReal (W u₁ u₂ d₃) := fun u₂ => by
        have he : (fun q₂ : ℝ => ENNReal.ofReal (W u₁ u₂ (q₂ - c₂ + u₂))) =
            fun q₂ : ℝ => ENNReal.ofReal (W u₁ u₂ (q₂ + (u₂ - c₂))) := by
          ext q₂
          have hadd : q₂ - c₂ + u₂ = q₂ + (u₂ - c₂) := by ring
          rw [hadd]
        rw [he, lintegral_add_right_eq_self (fun d₃ => ENNReal.ofReal (W u₁ u₂ d₃))]
      simp_rw [hsh]
      have hm_b : AEMeasurable
          (Function.uncurry fun u₂ d₃ : ℝ => ENNReal.ofReal (W u₁ u₂ d₃))
          (volume.prod volume) :=
        (hWm.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal.aemeasurable
      rw [lintegral_lintegral_swap hm_b]
    simp_rw [hin]
    have hm_sw2 : AEMeasurable
        (Function.uncurry fun u₁ d₃ : ℝ => ∫⁻ u₂ : ℝ, ENNReal.ofReal (W u₁ u₂ d₃))
        (volume.prod volume) := by
      have h : Measurable (Function.uncurry fun (p : ℝ × ℝ) (u₂ : ℝ) =>
          ENNReal.ofReal (W p.1 u₂ p.2)) :=
        (hWm.comp ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).ennreal_ofReal
      exact h.lintegral_prod_right.aemeasurable
    rw [lintegral_lintegral_swap hm_sw2]
  have hfinL : (∫⁻ q₂ : ℝ, ∫⁻ u₁ : ℝ, ∫⁻ u₂ : ℝ,
      ENNReal.ofReal (W u₁ u₂ (q₂ - c₂ + u₂))) ≤ 1 := by
    calc (∫⁻ q₂ : ℝ, ∫⁻ u₁ : ℝ, ∫⁻ u₂ : ℝ, ENNReal.ofReal (W u₁ u₂ (q₂ - c₂ + u₂)))
        ≤ ∫⁻ q₂ : ℝ, ∫⁻ u₁ : ℝ, ∫⁻ u₂ : ℝ,
            ENNReal.ofReal (stdPhi q₂) * ENNReal.ofReal (stdPhi (u₁ + c₀)) *
              ENNReal.ofReal (stdPhi (u₂ + (c₁ - u₁))) := by
          refine lintegral_mono fun q₂ => lintegral_mono fun u₁ => lintegral_mono fun u₂ => ?_
          have hd := ENNReal.ofReal_le_ofReal (hWdom u₁ u₂ (q₂ - c₂ + u₂))
          have he1 : q₂ - c₂ + u₂ - u₂ + c₂ = q₂ := by ring
          have he2 : u₂ - u₁ + c₁ = u₂ + (c₁ - u₁) := by ring
          rw [he1, he2, ENNReal.ofReal_mul (mul_nonneg (stdPhi_pos _).le (stdPhi_pos _).le),
            ENNReal.ofReal_mul (stdPhi_pos _).le] at hd
          exact hd.trans_eq (by ac_rfl)
      _ = 1 := by
          have hi : ∀ q₂ u₁ : ℝ, (∫⁻ u₂ : ℝ,
              ENNReal.ofReal (stdPhi q₂) * ENNReal.ofReal (stdPhi (u₁ + c₀)) *
                ENNReal.ofReal (stdPhi (u₂ + (c₁ - u₁)))) =
              ENNReal.ofReal (stdPhi q₂) * ENNReal.ofReal (stdPhi (u₁ + c₀)) := fun q₂ u₁ => by
            have hm_u : Measurable (fun z : ℝ => ENNReal.ofReal (stdPhi (z + (c₁ - u₁)))) :=
              (continuous_stdPhi.measurable.comp
                (measurable_id.add measurable_const)).ennreal_ofReal
            rw [lintegral_const_mul _ hm_u, hphi1, mul_one]
          simp_rw [hi]
          have hm : ∀ q₂ : ℝ, (∫⁻ u₁ : ℝ,
              ENNReal.ofReal (stdPhi q₂) * ENNReal.ofReal (stdPhi (u₁ + c₀))) =
              ENNReal.ofReal (stdPhi q₂) := fun q₂ => by
            have hm_u : Measurable (fun z : ℝ => ENNReal.ofReal (stdPhi (z + c₀))) :=
              (continuous_stdPhi.measurable.comp
                (measurable_id.add measurable_const)).ennreal_ofReal
            rw [lintegral_const_mul _ hm_u, hphi1, mul_one]
          simp_rw [hm]
          simpa using hphi1 0
  have hfinR : (∫⁻ d₃ : ℝ, ∫⁻ u₁ : ℝ, ∫⁻ u₂ : ℝ, ENNReal.ofReal (W u₁ u₂ d₃)) ≤ 1 := by
    rwa [← hswap_enn]
  have htoReal3 : ∀ (V : ℝ → ℝ → ℝ → ℝ),
      Measurable (fun p : ℝ × ℝ × ℝ => V p.1 p.2.1 p.2.2) →
      (∀ a b c, 0 ≤ V a b c) →
      (∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ c : ℝ, ENNReal.ofReal (V a b c)) < ⊤ →
      (∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ, V a b c) =
        (∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ c : ℝ, ENNReal.ofReal (V a b c)).toReal := by
    intro V hVm hV0 hVfin
    have hm_bc : ∀ a, Measurable (fun b : ℝ => ∫⁻ c : ℝ, ENNReal.ofReal (V a b c)) := fun a => by
      have h : Measurable (Function.uncurry fun b c : ℝ => ENNReal.ofReal (V a b c)) :=
        (hVm.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
      exact h.lintegral_prod_right
    have hm_a : Measurable (fun a : ℝ => ∫⁻ b : ℝ, ∫⁻ c : ℝ, ENNReal.ofReal (V a b c)) := by
      have h1 : Measurable (Function.uncurry fun (p : ℝ × ℝ) (c : ℝ) =>
          ENNReal.ofReal (V p.1 p.2 c)) :=
        (hVm.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).ennreal_ofReal
      have h2 : Measurable (Function.uncurry fun a b : ℝ =>
          ∫⁻ c : ℝ, ENNReal.ofReal (V a b c)) := h1.lintegral_prod_right
      exact h2.lintegral_prod_right
    have hae_a : ∀ᵐ a : ℝ, (∫⁻ b : ℝ, ∫⁻ c : ℝ, ENNReal.ofReal (V a b c)) < ⊤ :=
      ae_lt_top hm_a hVfin.ne
    have hcongr : (fun a : ℝ => ∫ b : ℝ, ∫ c : ℝ, V a b c) =ᵐ[volume]
        fun a : ℝ => (∫⁻ b : ℝ, ∫⁻ c : ℝ, ENNReal.ofReal (V a b c)).toReal := by
      filter_upwards [hae_a] with a ha
      have hae_b : ∀ᵐ b : ℝ, (∫⁻ c : ℝ, ENNReal.ofReal (V a b c)) < ⊤ :=
        ae_lt_top (hm_bc a) ha.ne
      have hc2 : (fun b : ℝ => ∫ c : ℝ, V a b c) =ᵐ[volume]
          fun b : ℝ => (∫⁻ c : ℝ, ENNReal.ofReal (V a b c)).toReal := by
        filter_upwards [hae_b] with b _
        have hmc : Measurable (fun c : ℝ => V a b c) :=
          hVm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
        exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun c => hV0 a b c)
          hmc.aestronglyMeasurable
      rw [integral_congr_ae hc2, integral_toReal (hm_bc a).aemeasurable hae_b]
    rw [integral_congr_ae hcongr, integral_toReal hm_a.aemeasurable hae_a]
  rw [htoReal3 (fun q₂ u₁ u₂ => W u₁ u₂ (q₂ - c₂ + u₂)) hm3 (fun _ _ _ => hW0 _ _ _)
        (hfinL.trans_lt ENNReal.one_lt_top),
      htoReal3 (fun d₃ u₁ u₂ => W u₁ u₂ d₃)
        (hWm.comp ((measurable_fst.comp measurable_snd).prodMk
          ((measurable_snd.comp measurable_snd).prodMk measurable_fst)))
        (fun _ _ _ => hW0 _ _ _) (hfinR.trans_lt ENNReal.one_lt_top),
      hswap_enn]

lemma ball_ratio_le_psiM_ae {μ : Measure Paths} (hμ : IsWienerLaw μ)
    {M : ℝ} (hM : 1440 < M) {N : ℕ} (hN : 1 ≤ N) (j : Fin N) :
    let hm : 0 < 3 * N := by omega
    let g := unifGrid (3 * N) hm
    let i₀ : Fin (3 * N) := ⟨3 * j.val, by omega⟩
    let i₁ : Fin (3 * N) := ⟨3 * j.val + 1, by omega⟩
    let i₂ : Fin (3 * N) := ⟨3 * j.val + 2, by omega⟩
    ∀ᵐ x ∂μ,
      μ.real ({y : Paths | y ∈ Metric.ball x (rN N) ∧ M ≤ Zj N hN j y}) /
          μ.real (Metric.ball x (rN N)) ≤
        psiM M (bufBound μ (gridBlock g x i₀) *
          bufBound μ (negRevPath (gridBlock g x i₂)) *
          (gamma1 μ (gridBridge g x i₁))⁻¹) (Zj N hN j x) := by
  classical
  have := hμ.1
  have := bridgeLaw_isProb hμ
  let m : ℕ := 3 * N
  have hm : 0 < m := by omega
  let g := unifGrid m hm
  let i₀ : Fin m := ⟨3 * j.val, by omega⟩
  let i₁ : Fin m := ⟨3 * j.val + 1, by omega⟩
  let i₂ : Fin m := ⟨3 * j.val + 2, by omega⟩
  have hi01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
  have hi02 : i₀ ≠ i₂ := Fin.ne_of_val_ne (by simp [i₀, i₂])
  have hi12 : i₁ ≠ i₂ := Fin.ne_of_val_ne (by simp [i₁, i₂])
  have hlaw := wiener_grid_hasLaw hμ g
  have hinc_m : Measurable (gridInc g) := measurable_pi_lambda _ fun i =>
    measurable_const.mul ((measurable_paths_eval _).sub (measurable_paths_eval _))
  have hbr_m : Measurable (gridBridge g) := measurable_pi_lambda _ fun i =>
    measurable_toPaths fun u => measurable_const.mul ((measurable_paths_eval _).sub
      ((measurable_const.mul (measurable_paths_eval _)).add
        (measurable_const.mul (measurable_paths_eval _))))
  have hgb_law : ∀ i : Fin m, μ.map (fun x : Paths => gridBlock g x i) = μ := by
    intro i
    have hcomp : (fun x : Paths => gridBlock g x i) =
        blockFromIncBridge ∘ (fun p : (Fin m → ℝ) × (Fin m → Paths) => (p.1 i, p.2 i)) ∘
          (fun x : Paths => (gridInc g x, gridBridge g x)) := by
      ext x u; exact congrArg (fun p : Paths => p.val u) (gridBlock_eq_fromIncBridge g x i)
    have hpm : Measurable (fun p : (Fin m → ℝ) × (Fin m → Paths) => (p.1 i, p.2 i)) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
    rw [hcomp, ← Function.comp_assoc,
      ← Measure.map_map (measurable_blockFromIncBridge.comp hpm) (hinc_m.prodMk hbr_m),
      hlaw.map_eq, ← Measure.map_map measurable_blockFromIncBridge hpm]
    have hpm_eq : (fun p : (Fin m → ℝ) × (Fin m → Paths) => (p.1 i, p.2 i)) =
        Prod.map (fun a : Fin m → ℝ => a i) (fun b : Fin m → Paths => b i) := rfl
    rw [hpm_eq, ← Measure.map_prod_map _ _ (measurable_pi_apply i) (measurable_pi_apply i),
      (measurePreserving_eval (fun _ : Fin m => gaussianReal 0 1) i).map_eq,
      (measurePreserving_eval (fun _ : Fin m => bridgeLaw μ) i).map_eq,
      wiener_single_factor hμ]
  have hbr1_law : μ.map (fun x : Paths => gridBridge g x i₁) = bridgeLaw μ := by
    have hpm : Measurable (fun p : (Fin m → ℝ) × (Fin m → Paths) => p.2 i₁) :=
      (measurable_pi_apply i₁).comp measurable_snd
    have hcomp : (fun x : Paths => gridBridge g x i₁) =
        (fun p : (Fin m → ℝ) × (Fin m → Paths) => p.2 i₁) ∘
          (fun x : Paths => (gridInc g x, gridBridge g x)) := rfl
    rw [hcomp, ← Measure.map_map hpm (hinc_m.prodMk hbr_m), hlaw.map_eq,
      show (fun p : (Fin m → ℝ) × (Fin m → Paths) => p.2 i₁) =
        (fun b : Fin m → Paths => b i₁) ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_pi_apply i₁) measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul,
      (measurePreserving_eval (fun _ : Fin m => bridgeLaw μ) i₁).map_eq]
  have hbuf_ae := (bufBound_spec_and_integrable hμ).1
  have hae0 : ∀ᵐ x ∂μ, ∀ d ∈ Set.Ioo (-240 : ℝ) 240,
      tubeDen μ (gridBlock g x i₀) d ≤
        bufBound μ (gridBlock g x i₀) * tubeNum μ (gridBlock g x i₀) d := by
    have hgm0 : Measurable (fun x : Paths => gridBlock g x i₀) :=
      measurable_toPaths fun u =>
        measurable_const.mul ((measurable_paths_eval _).sub (measurable_paths_eval _))
    have h : ∀ᵐ X ∂(μ.map fun x : Paths => gridBlock g x i₀),
        ∀ d ∈ Set.Ioo (-240 : ℝ) 240, tubeDen μ X d ≤ bufBound μ X * tubeNum μ X d := by
      rwa [hgb_law i₀]
    exact ae_of_ae_map hgm0.aemeasurable h
  have hae2 : ∀ᵐ x ∂μ, ∀ d ∈ Set.Ioo (-240 : ℝ) 240,
      tubeDen μ (negRevPath (gridBlock g x i₂)) d ≤
        bufBound μ (negRevPath (gridBlock g x i₂)) *
          tubeNum μ (negRevPath (gridBlock g x i₂)) d := by
    have hgm2 : Measurable (fun x : Paths => gridBlock g x i₂) :=
      measurable_toPaths fun u =>
        measurable_const.mul ((measurable_paths_eval _).sub (measurable_paths_eval _))
    have hmap2 : μ.map (fun x : Paths => negRevPath (gridBlock g x i₂)) = μ := by
      change μ.map (negRevPath ∘ fun x : Paths => gridBlock g x i₂) = μ
      rw [← Measure.map_map measurable_negRevPath hgm2, hgb_law i₂, wiener_map_negRev hμ]
    have h : ∀ᵐ X ∂(μ.map fun x : Paths => negRevPath (gridBlock g x i₂)),
        ∀ d ∈ Set.Ioo (-240 : ℝ) 240, tubeDen μ X d ≤ bufBound μ X * tubeNum μ X d := by
      rwa [hmap2]
    exact ae_of_ae_map (measurable_negRevPath.comp hgm2).aemeasurable h
  have hae1 : ∀ᵐ x ∂μ, 0 < gamma1 μ (gridBridge g x i₁) := by
    have h := (gamma1_ae_pos_and_integrable hμ).1
    rw [← hbr1_law] at h
    exact ae_of_ae_map (((measurable_pi_apply i₁).comp hbr_m).aemeasurable) h
  filter_upwards [hae0, hae1, hae2] with x hX₀ hg₁ hX₂
  let X₀ := gridBlock g x i₀
  let η := Zj N hN j x
  let g₁ := gridBridge g x i₁
  let X₂ := gridBlock g x i₂
  let B : ℝ := bufBound μ X₀ * bufBound μ (negRevPath X₂) * (gamma1 μ g₁)⁻¹
  have hBnn : 0 ≤ B := mul_nonneg (mul_nonneg (zero_le_one.trans (one_le_bufBound μ X₀))
    (zero_le_one.trans (one_le_bufBound μ (negRevPath X₂)))) (inv_nonneg.mpr hg₁.le)
  have hpsi_nn : 0 ≤ psiM M B η := psiM_nonneg M hBnn η
  suffices hmul : μ.real {y : Paths | y ∈ Metric.ball x (rN N) ∧ M ≤ Zj N hN j y} ≤
      psiM M B η * μ.real (Metric.ball x (rN N)) by
    by_cases hpos : 0 < μ.real (Metric.ball x (rN N))
    · exact (div_le_iff₀ hpos).mpr hmul
    · have hz : μ.real (Metric.ball x (rN N)) = 0 :=
        le_antisymm (le_of_not_gt hpos) measureReal_nonneg
      rw [hz, div_zero]; exact hpsi_nn
  let ξx := gridInc g x
  let bx := gridBridge g x
  let γm : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m => gaussianReal 0 1
  let βm : Measure (Fin m → Paths) := Measure.pi fun _ : Fin m => bridgeLaw μ
  let vertOff : (Fin m → ℝ) → ℕ → ℝ := fun ξ k =>
    ∑ l : Fin m, if l.val < k then ξ l - ξx l else 0
  have hσ_eq : ∀ i : Fin m, Real.sqrt (g.len i) = (Real.sqrt (3 * (N : ℝ)))⁻¹ := fun i => by
    rw [unifGrid_len hm i, one_div, Real.sqrt_inv]
    simp [m, Nat.cast_mul]
  have hσ_pos : 0 < (Real.sqrt (3 * (N : ℝ)))⁻¹ := by
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
    positivity
  have hball_iff : ∀ (ξ : Fin m → ℝ) (b : Fin m → Paths),
      gridRecon g (ξ, b) ∈ Metric.ball x (rN N) ↔
        ∀ i : Fin m, (b i, bx i, vertOff ξ i.val, vertOff ξ (i.val + 1)) ∈ bridgeTubeSet := by
    intro ξ b
    have hrN : rN N = 240 * (Real.sqrt (3 * (N : ℝ)))⁻¹ := by unfold rN; ring
    have hdiff : ∀ (i : Fin m) (u : unitInterval),
        (gridRecon g (ξ, b)).val (g.interp i u) - x.val (g.interp i u) =
          (Real.sqrt (3 * (N : ℝ)))⁻¹ *
            ((1 - u.val) * vertOff ξ i.val + u.val * vertOff ξ (i.val + 1) +
              (bridgeZero (b i)).val u - (bx i).val u) := by
      intro i u
      have hx_eq : x = gridRecon g (ξx, bx) := (gridRecon_left_inv g x).symm
      conv_lhs => rw [hx_eq]
      rw [gridRecon_interp, gridRecon_interp, gridRecon_pts, gridRecon_pts]
      have hbzx : (bridgeZero (bx i)).val u = (bx i).val u := by
        change (bx i).val u - u.val * (bx i).val 1 = (bx i).val u
        rw [gridBridge_eval_one g x i]; ring
      rw [hbzx, hσ_eq i]
      have hpt : (∑ l : Fin m, if l.val < i.val then Real.sqrt (g.len l) * ξ l else 0) -
          (∑ l : Fin m, if l.val < i.val then Real.sqrt (g.len l) * ξx l else 0) =
          (Real.sqrt (3 * (N : ℝ)))⁻¹ * vertOff ξ i.val := by
        simp only [vertOff, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        split_ifs <;> simp [hσ_eq l, mul_sub]
      have hnext : vertOff ξ (i.val + 1) = vertOff ξ i.val + (ξ i - ξx i) := by
        simp only [vertOff]
        have hstep : ∀ l : Fin m,
            (if l.val < i.val + 1 then ξ l - ξx l else 0) =
            (if l.val < i.val then ξ l - ξx l else 0) +
              (if l = i then ξ i - ξx i else 0) := fun l => by
          rcases lt_trichotomy l.val i.val with h1 | h2 | h3
          · rw [if_pos (by omega), if_pos h1, if_neg (Fin.ne_of_val_ne h1.ne), add_zero]
          · have hl : l = i := Fin.ext h2; subst hl; simp
          · rw [if_neg (by omega), if_neg (by omega), if_neg (Fin.ne_of_val_ne h3.ne'), add_zero]
        simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have hpt' : (∑ l : Fin m, if l.val < i.castSucc.val then Real.sqrt (g.len l) * ξ l else 0) -
          (∑ l : Fin m, if l.val < i.castSucc.val then Real.sqrt (g.len l) * ξx l else 0) =
          (Real.sqrt (3 * (N : ℝ)))⁻¹ * vertOff ξ i.val := hpt
      have hsub : ((∑ l : Fin m, if l.val < i.castSucc.val then Real.sqrt (g.len l) * ξ l else 0) +
            (Real.sqrt (3 * (N : ℝ)))⁻¹ * (u.val * ξ i + (bridgeZero (b i)).val u)) -
          ((∑ l : Fin m, if l.val < i.castSucc.val then Real.sqrt (g.len l) * ξx l else 0) +
            (Real.sqrt (3 * (N : ℝ)))⁻¹ * (u.val * ξx i + (bx i).val u)) =
          ((∑ l : Fin m, if l.val < i.castSucc.val then Real.sqrt (g.len l) * ξ l else 0) -
            (∑ l : Fin m, if l.val < i.castSucc.val then Real.sqrt (g.len l) * ξx l else 0)) +
          (Real.sqrt (3 * (N : ℝ)))⁻¹ *
            (u.val * (ξ i - ξx i) + (bridgeZero (b i)).val u - (bx i).val u) := by ring
      rw [hsub, hpt', hnext]; ring
    rw [Metric.mem_ball, Subtype.dist_eq, ContinuousMap.dist_lt_iff (rN_pos hN)]
    constructor
    · intro hall i u
      have h := hall (g.interp i u)
      rw [Real.dist_eq, hdiff i u, abs_mul, abs_of_pos hσ_pos, hrN, mul_comm 240] at h
      exact lt_of_mul_lt_mul_left h hσ_pos.le
    · intro hseg t
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      let idx : ℕ := min (m - 1) (Nat.floor (t.val * (m : ℝ)))
      let i : Fin m := ⟨idx, by omega⟩
      have hu0 : 0 ≤ t.val * (m : ℝ) - (idx : ℝ) := by
        have h1 : (idx : ℝ) ≤ (Nat.floor (t.val * (m : ℝ)) : ℝ) := by
          exact_mod_cast Nat.min_le_right _ _
        linarith [Nat.floor_le (mul_nonneg t.2.1 hmpos.le)]
      have hu1 : t.val * (m : ℝ) - (idx : ℝ) ≤ 1 := by
        by_cases hlt : Nat.floor (t.val * (m : ℝ)) ≤ m - 1
        · have : idx = Nat.floor (t.val * (m : ℝ)) := Nat.min_eq_right hlt
          rw [this]; linarith [Nat.lt_floor_add_one (t.val * (m : ℝ))]
        · have : (idx : ℝ) + 1 = (m : ℝ) := by exact_mod_cast (show idx + 1 = m by omega)
          linarith [mul_le_of_le_one_left hmpos.le t.2.2]
      let u : unitInterval := ⟨t.val * (m : ℝ) - (idx : ℝ), hu0, hu1⟩
      have hiu : g.interp i u = t := by
        ext; rw [g.interp_val, unifGrid_len hm i]
        change (idx : ℝ) / (m : ℝ) + (t.val * (m : ℝ) - (idx : ℝ)) * (1 / (m : ℝ)) = t.val
        have := hmpos.ne'; field_simp; ring
      rw [← hiu, Real.dist_eq, hdiff i u, abs_mul, abs_of_pos hσ_pos, hrN, mul_comm 240]
      exact mul_lt_mul_of_pos_left (hseg i u) hσ_pos
  let Kprod : (Fin m → ℝ) → ℝ := fun ξ =>
    ∏ i : Fin m, bridgeKernel μ (bx i) (vertOff ξ i.val) (vertOff ξ (i.val + 1))
  have hvm_off : ∀ k : ℕ, Measurable (fun ξ : Fin m → ℝ => vertOff ξ k) := fun k =>
    Finset.univ.measurable_sum fun l _ => by
      by_cases hlk : l.val < k
      · simp only [if_pos hlk]; exact (measurable_pi_apply l).sub measurable_const
      · simp only [if_neg hlk]; exact measurable_const
  have hKm : Measurable Kprod := Finset.univ.measurable_prod fun i _ => by
    have hpair : Measurable (fun ξ : Fin m → ℝ => (vertOff ξ i.val, vertOff ξ (i.val + 1))) :=
      (hvm_off i.val).prodMk (hvm_off (i.val + 1))
    exact Measurable.comp (g := fun p : ℝ × ℝ => bridgeKernel μ (bx i) p.1 p.2)
      (f := fun ξ : Fin m → ℝ => (vertOff ξ i.val, vertOff ξ (i.val + 1)))
      (measurable_bridgeKernel_const hμ (bx i)) hpair
  have hK_nn : ∀ ξ, 0 ≤ Kprod ξ := fun ξ =>
    Finset.prod_nonneg fun i _ => bridgeKernel_nonneg μ _ _ _
  have hK_le1 : ∀ ξ, Kprod ξ ≤ 1 := fun ξ =>
    Finset.prod_le_one (fun i _ => bridgeKernel_nonneg μ _ _ _)
      (fun i _ => bridgeKernel_le_one hμ _ _ _)
  have hZ_recon : ∀ (ξ : Fin m → ℝ) (b : Fin m → Paths),
      Zj N hN j (gridRecon g (ξ, b)) = ξ i₁ := by
    intro ξ b
    unfold Zj gridInc
    change (Real.sqrt (g.len i₁))⁻¹ *
      ((gridRecon g (ξ, b)).val (g.pts i₁.succ) - (gridRecon g (ξ, b)).val (g.pts i₁.castSucc)) =
      ξ i₁
    have hi1_eq : g.interp i₁ 1 = g.pts i₁.succ := by ext; simp [PartGrid.interp]
    rw [← hi1_eq, gridRecon_interp]
    have hbz1 : (bridgeZero (b i₁)).val 1 = 0 := by change (b i₁).val 1 - 1 * (b i₁).val 1 = 0; ring
    rw [hbz1]
    have hne : Real.sqrt (g.len i₁) ≠ 0 := (Real.sqrt_pos.mpr (g.len_pos i₁)).ne'
    simp [← mul_assoc, inv_mul_cancel₀ hne]
  have hprob_formula : ∀ (φ : ℝ → ℝ), Measurable φ → (∀ r, 0 ≤ φ r) → (∀ r, φ r ≤ 1) →
      (∫ y : Paths, (Metric.ball x (rN N)).indicator (fun y' => φ (Zj N hN j y')) y ∂μ) =
        ∫ ξ : Fin m → ℝ, φ (ξ i₁) * Kprod ξ ∂γm := by
    intro φ hφm hφ0 hφ1
    have hrec := wiener_grid_eq_map hμ g
    have hrm := measurable_gridRecon g
    have hZm : Measurable (Zj N hN j) :=
      measurable_const.mul ((measurable_paths_eval _).sub (measurable_paths_eval _))
    let F : Paths → ℝ := (Metric.ball x (rN N)).indicator fun y' => φ (Zj N hN j y')
    have hFm : Measurable F := (hφm.comp hZm).indicator Metric.isOpen_ball.measurableSet
    change ∫ y, F y ∂μ = _
    rw [← hrec, integral_map hrm.aemeasurable hFm.aestronglyMeasurable]
    have hint : Integrable (F ∘ gridRecon g) (γm.prod βm) :=
      Integrable.of_bound (hFm.comp hrm).aestronglyMeasurable 1 (ae_of_all _ fun p => by
        simp only [Function.comp_apply, F]
        by_cases h : gridRecon g p ∈ Metric.ball x (rN N)
        · simp [Set.indicator_of_mem h, Real.norm_of_nonneg (hφ0 _), hφ1 _]
        · simp [Set.indicator_of_notMem h])
    change (∫ p, (F ∘ gridRecon g) p ∂(γm.prod βm)) = _
    rw [integral_prod (F ∘ gridRecon g) hint]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    have hfn : ∀ b : Fin m → Paths, (F ∘ gridRecon g) (ξ, b) =
        φ (ξ i₁) * ∏ i : Fin m,
          {b' : Paths | (b', bx i, vertOff ξ i.val, vertOff ξ (i.val + 1)) ∈
            bridgeTubeSet}.indicator (fun _ => (1 : ℝ)) (b i) := by
      intro b
      simp only [Function.comp_apply, F]
      by_cases hb : gridRecon g (ξ, b) ∈ Metric.ball x (rN N)
      · rw [Set.indicator_of_mem hb, hZ_recon]
        have hall := (hball_iff ξ b).mp hb
        rw [Finset.prod_eq_one fun i _ => by
          have h' : b i ∈ {b' : Paths |
              (b', bx i, vertOff ξ i.val, vertOff ξ (i.val + 1)) ∈ bridgeTubeSet} := hall i
          exact Set.indicator_of_mem h' _, mul_one]
      · rw [Set.indicator_of_notMem hb]
        have hnot : ¬ ∀ i : Fin m,
            (b i, bx i, vertOff ξ i.val, vertOff ξ (i.val + 1)) ∈ bridgeTubeSet :=
          fun h => hb ((hball_iff ξ b).mpr h)
        have ⟨i, hi⟩ : ∃ i : Fin m,
            (b i, bx i, vertOff ξ i.val, vertOff ξ (i.val + 1)) ∉ bridgeTubeSet := by
          by_contra h; exact hnot fun i => by by_contra hi; exact h ⟨i, hi⟩
        have hi' : b i ∉ {b' : Paths |
            (b', bx i, vertOff ξ i.val, vertOff ξ (i.val + 1)) ∈ bridgeTubeSet} := hi
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi' _), mul_zero]
    simp_rw [hfn]
    rw [integral_const_mul]
    congr 1
    have hp := MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin m => bridgeLaw μ)
      (f := fun (i : Fin m) (b' : Paths) =>
        {b'' : Paths | (b'', bx i, vertOff ξ i.val, vertOff ξ (i.val + 1)) ∈
          bridgeTubeSet}.indicator (fun _ => (1 : ℝ)) b')
    change (∫ b : Fin m → Paths, ∏ i : Fin m,
        {b'' : Paths | (b'', bx i, vertOff ξ i.val, vertOff ξ (i.val + 1)) ∈
          bridgeTubeSet}.indicator (fun _ => (1 : ℝ)) (b i) ∂βm) = Kprod ξ
    rw [hp]
    refine Finset.prod_congr rfl fun i _ =>
      integral_indicator_one (measurableSet_bridgeTubeSet_slice _ _ _)
  have hden_eq : μ.real (Metric.ball x (rN N)) = ∫ ξ : Fin m → ℝ, Kprod ξ ∂γm := by
    have h1 := hprob_formula (fun _ => (1 : ℝ)) measurable_const
      (fun _ => zero_le_one) (fun _ => le_rfl)
    have hind1 : ((Metric.ball x (rN N)).indicator fun _ : Paths => (1 : ℝ)) =
        (Metric.ball x (rN N)).indicator (1 : Paths → ℝ) := rfl
    rw [hind1, integral_indicator_one Metric.isOpen_ball.measurableSet] at h1
    simpa only [one_mul] using h1
  let indM : ℝ → ℝ := fun r => if M ≤ r then 1 else 0
  have hindM_m : Measurable indM :=
    Measurable.ite measurableSet_Ici measurable_const measurable_const
  have hnum_eq : μ.real {y : Paths | y ∈ Metric.ball x (rN N) ∧ M ≤ Zj N hN j y} =
      ∫ ξ : Fin m → ℝ, indM (ξ i₁) * Kprod ξ ∂γm := by
    have h := hprob_formula indM hindM_m (fun r => by simp only [indM]; split_ifs <;> norm_num)
      (fun r => by simp only [indM]; split_ifs <;> norm_num)
    rw [← h]
    let S : Set Paths := {y | y ∈ Metric.ball x (rN N) ∧ M ≤ Zj N hN j y}
    have hSm : MeasurableSet S := Metric.isOpen_ball.measurableSet.inter
      ((measurable_const.mul ((measurable_paths_eval _).sub (measurable_paths_eval _)))
        measurableSet_Ici)
    rw [← integral_indicator_one hSm]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases h1 : y ∈ Metric.ball x (rN N) <;> by_cases h2 : M ≤ Zj N hN j y
    · have hs : y ∈ S := ⟨h1, h2⟩
      rw [Set.indicator_of_mem hs, Set.indicator_of_mem h1]; simp [indM, h2]
    · have hs : y ∉ S := fun h => h2 h.2
      rw [Set.indicator_of_notMem hs, Set.indicator_of_mem h1]; simp [indM, h2]
    · have hs : y ∉ S := fun h => h1 h.1
      rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem h1]
    · have hs : y ∉ S := fun h => h1 h.1
      rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem h1]
  rw [hnum_eq, hden_eq, ← integral_const_mul]
  let P_in : Fin m → Prop := fun i => i = i₀ ∨ i = i₁ ∨ i = i₂
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m => ℝ) P_in
  have hmpSplit : MeasurePreserving eSplit.symm
      ((Measure.pi fun _ : {i : Fin m // P_in i} => gaussianReal 0 1).prod
        (Measure.pi fun _ : {i : Fin m // ¬ P_in i} => gaussianReal 0 1)) γm :=
    (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin m => gaussianReal 0 1) P_in).symm
  let γin := Measure.pi fun _ : {i : Fin m // P_in i} => gaussianReal 0 1
  let γout := Measure.pi fun _ : {i : Fin m // ¬ P_in i} => gaussianReal 0 1
  rw [← hmpSplit.integral_comp eSplit.symm.measurableEmbedding (fun ξ => indM (ξ i₁) * Kprod ξ),
    ← hmpSplit.integral_comp eSplit.symm.measurableEmbedding (fun ξ => psiM M B η * Kprod ξ)]
  have hi_lhs : Integrable (fun p => indM (eSplit.symm p i₁) * Kprod (eSplit.symm p))
      (γin.prod γout) :=
    Integrable.of_bound (((hindM_m.comp ((measurable_pi_apply i₁).comp eSplit.symm.measurable)).mul
      (hKm.comp eSplit.symm.measurable)).aestronglyMeasurable) 1 (ae_of_all _ fun p => by
      have h0 : 0 ≤ indM (eSplit.symm p i₁) := by simp only [indM]; split_ifs <;> norm_num
      have h1 : indM (eSplit.symm p i₁) ≤ 1 := by simp only [indM]; split_ifs <;> norm_num
      rw [Real.norm_of_nonneg (mul_nonneg h0 (hK_nn _))]
      exact mul_le_one₀ h1 (hK_nn _) (hK_le1 _))
  have hi_rhs : Integrable (fun p => psiM M B η * Kprod (eSplit.symm p)) (γin.prod γout) :=
    Integrable.of_bound ((measurable_const.mul (hKm.comp
      eSplit.symm.measurable)).aestronglyMeasurable)
      1 (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (mul_nonneg hpsi_nn (hK_nn _))]
      exact mul_le_one₀ (psiM_le_one M B η) (hK_nn _) (hK_le1 _))
  change ∫ p, indM (eSplit.symm p i₁) * Kprod (eSplit.symm p) ∂(γin.prod γout) ≤
    ∫ p, psiM M B η * Kprod (eSplit.symm p) ∂(γin.prod γout)
  rw [integral_prod_symm _ hi_lhs, integral_prod_symm _ hi_rhs]
  refine integral_mono hi_lhs.integral_prod_right hi_rhs.integral_prod_right fun ζ => ?_
  let s₀ : {i : Fin m // P_in i} := ⟨i₀, Or.inl rfl⟩
  let s₁ : {i : Fin m // P_in i} := ⟨i₁, Or.inr (Or.inl rfl)⟩
  let s₂ : {i : Fin m // P_in i} := ⟨i₂, Or.inr (Or.inr rfl)⟩
  let e3_eq : Fin 3 ≃ {i : Fin m // P_in i} :=
    { toFun := fun k : Fin 3 => match k with | ⟨0, _⟩ => s₀ | ⟨1, _⟩ => s₁ | ⟨2, _⟩ => s₂
      invFun := fun s => if s.1 = i₀ then 0 else if s.1 = i₁ then 1 else 2
      left_inv := fun k => by
        fin_cases k <;> simp [s₀, s₁, s₂, hi01.symm, hi02.symm, hi12.symm]
      right_inv := fun s => by
        rcases s with ⟨i, rfl | rfl | rfl⟩ <;>
          simp [s₀, s₁, s₂, hi01.symm, hi02.symm, hi12.symm] }
  let e3 : (Fin 3 → ℝ) ≃ᵐ ({i : Fin m // P_in i} → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) e3_eq
  have hmp3 : MeasurePreserving e3 (Measure.pi fun _ : Fin 3 => gaussianReal 0 1) γin :=
    measurePreserving_piCongrLeft (fun _ : {i : Fin m // P_in i} => gaussianReal 0 1) _
  let mkXi : ℝ → ℝ → ℝ → (Fin m → ℝ) := fun q₀ q₁ q₂ =>
    eSplit.symm (e3 ![q₀, q₁, q₂], ζ)
  have hmk0 : ∀ q₀ q₁ q₂, mkXi q₀ q₁ q₂ i₀ = q₀ := fun q₀ q₁ q₂ => by
    have hp : P_in i₀ := Or.inl rfl
    change (if h : P_in i₀ then (e3 ![q₀, q₁, q₂]) ⟨i₀, h⟩ else ζ ⟨i₀, h⟩) = q₀
    rw [dif_pos hp]
    have h0 : (e3 ![q₀, q₁, q₂]) (e3_eq 0) = (![q₀, q₁, q₂] : Fin 3 → ℝ) 0 :=
      Equiv.piCongrLeft_apply_apply (fun _ => ℝ) e3_eq ![q₀, q₁, q₂] 0
    exact h0
  have hmk1 : ∀ q₀ q₁ q₂, mkXi q₀ q₁ q₂ i₁ = q₁ := fun q₀ q₁ q₂ => by
    have hp : P_in i₁ := Or.inr (Or.inl rfl)
    change (if h : P_in i₁ then (e3 ![q₀, q₁, q₂]) ⟨i₁, h⟩ else ζ ⟨i₁, h⟩) = q₁
    rw [dif_pos hp]
    have h1 : (e3 ![q₀, q₁, q₂]) (e3_eq 1) = (![q₀, q₁, q₂] : Fin 3 → ℝ) 1 :=
      Equiv.piCongrLeft_apply_apply (fun _ => ℝ) e3_eq ![q₀, q₁, q₂] 1
    exact h1
  have hmk2 : ∀ q₀ q₁ q₂, mkXi q₀ q₁ q₂ i₂ = q₂ := fun q₀ q₁ q₂ => by
    have hp : P_in i₂ := Or.inr (Or.inr rfl)
    change (if h : P_in i₂ then (e3 ![q₀, q₁, q₂]) ⟨i₂, h⟩ else ζ ⟨i₂, h⟩) = q₂
    rw [dif_pos hp]
    have h2 : (e3 ![q₀, q₁, q₂]) (e3_eq 2) = (![q₀, q₁, q₂] : Fin 3 → ℝ) 2 :=
      Equiv.piCongrLeft_apply_apply (fun _ => ℝ) e3_eq ![q₀, q₁, q₂] 2
    exact h2
  have hmk_out : ∀ q₀ q₁ q₂ (i : Fin m) (hi : ¬ P_in i), mkXi q₀ q₁ q₂ i = ζ ⟨i, hi⟩ :=
    fun q₀ q₁ q₂ i hi => by simp [mkXi, eSplit, hi]
  have h3d : ∀ (H : (Fin m → ℝ) → ℝ), Measurable H → (∀ ξ, 0 ≤ H ξ) → (∀ ξ, H ξ ≤ 1) →
      (∫ α, H (eSplit.symm (α, ζ)) ∂γin) =
        ∫ q₂ : ℝ, ∫ q₀ : ℝ, ∫ q₁ : ℝ,
          stdPhi q₀ * stdPhi q₁ * stdPhi q₂ * H (mkXi q₀ q₁ q₂) := by
    intro H hHm hH0 hH1
    rw [← hmp3.integral_comp e3.measurableEmbedding (fun α => H (eSplit.symm (α, ζ)))]
    let γ1 : Measure ℝ := gaussianReal 0 1
    let eA := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
    let eB := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
    have hmpA : MeasurePreserving eA.symm (γ1.prod (Measure.pi fun _ : Fin 2 => γ1))
        (Measure.pi fun _ : Fin 3 => γ1) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => γ1) 0).symm
    have hmpB : MeasurePreserving eB.symm (γ1.prod (Measure.pi fun _ : Fin 1 => γ1))
        (Measure.pi fun _ : Fin 2 => γ1) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin 2 => γ1) 0).symm
    have hmpB1 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ).symm γ1
        (Measure.pi fun _ : Fin 1 => γ1) := by
      refine ⟨(MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurable, Eq.symm ?_⟩
      refine Measure.pi_eq fun s hs => ?_
      rw [Measure.map_apply (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurable
        (MeasurableSet.univ_pi hs), Fin.prod_univ_one]
      have hpre : (MeasurableEquiv.funUnique (Fin 1) ℝ).symm ⁻¹' Set.univ.pi s = s 0 := by
        ext r; simp [Fin.forall_fin_one]
      rw [hpre]
    let toFin3 : ℝ × (ℝ × ℝ) ≃ᵐ (Fin 3 → ℝ) :=
      ((MeasurableEquiv.refl ℝ).prodCongr
        (((MeasurableEquiv.refl ℝ).prodCongr
          (MeasurableEquiv.funUnique (Fin 1) ℝ).symm).trans eB.symm)).trans eA.symm
    have hmpF3 : MeasurePreserving toFin3 (γ1.prod (γ1.prod γ1))
        (Measure.pi fun _ : Fin 3 => γ1) :=
      hmpA.comp ((MeasurePreserving.id γ1).prod (hmpB.comp ((MeasurePreserving.id γ1).prod hmpB1)))
    have hto : ∀ q₀ q₁ q₂ : ℝ, toFin3 (q₀, (q₁, q₂)) = ![q₀, q₁, q₂] := by
      intro q₀ q₁ q₂; ext k; fin_cases k <;> rfl
    rw [← hmpF3.integral_comp toFin3.measurableEmbedding
      (fun v => H (eSplit.symm (e3 v, ζ)))]
    let G : ℝ × (ℝ × ℝ) → ℝ := fun p => H (mkXi p.1 p.2.1 p.2.2)
    have hGm : Measurable G := by
      have hgeq : G = fun p : ℝ × (ℝ × ℝ) => H (eSplit.symm (e3 (toFin3 p), ζ)) := by
        ext p; simp only [G, mkXi, hto]
      rw [hgeq]
      exact hHm.comp (eSplit.symm.measurable.comp
        ((e3.measurable.comp toFin3.measurable).prodMk measurable_const))
    have hGint : Integrable G (γ1.prod (γ1.prod γ1)) :=
      Integrable.of_bound hGm.aestronglyMeasurable 1 (ae_of_all _ fun p => by
        rw [Real.norm_of_nonneg (hH0 _)]; exact hH1 _)
    have hintG_eq : (∫ p : ℝ × (ℝ × ℝ), H (eSplit.symm (e3 (toFin3 p), ζ))
        ∂(γ1.prod (γ1.prod γ1))) = ∫ p, G p ∂(γ1.prod (γ1.prod γ1)) :=
      integral_congr_ae (ae_of_all _ fun p => by simp only [G, mkXi, hto])
    rw [hintG_eq]
    rw [integral_prod _ hGint]
    have hstep : ∀ q₀ : ℝ, ∫ p2 : ℝ × ℝ, G (q₀, p2) ∂(γ1.prod γ1) =
        ∫ q₂ : ℝ, (∫ q₁ : ℝ, stdPhi q₁ * stdPhi q₂ * H (mkXi q₀ q₁ q₂)) := by
      intro q₀
      have hi2 : Integrable (fun p2 : ℝ × ℝ => G (q₀, p2)) (γ1.prod γ1) :=
        Integrable.of_bound (hGm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          1 (ae_of_all _ fun p2 => by rw [Real.norm_of_nonneg (hH0 _)]; exact hH1 _)
      rw [integral_prod_symm _ hi2, integral_stdGaussian]
      refine integral_congr_ae (ae_of_all _ fun q₂ => ?_)
      dsimp only
      rw [integral_stdGaussian, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun q₁ => by simp only [G]; ring)
    simp_rw [hstep]
    rw [integral_stdGaussian]
    have hswap : Integrable (fun p : ℝ × ℝ =>
        stdPhi p.1 * ∫ q₁ : ℝ, stdPhi q₁ * stdPhi p.2 * H (mkXi p.1 q₁ p.2))
        (volume.prod volume) := by
      have hphi_int : Integrable stdPhi volume := by
        have h1 : ∫ r : ℝ, stdPhi r = 1 := by
          have := integral_stdGaussian fun _ => (1 : ℝ); simpa using this.symm
        exact integrable_of_integral_eq_one h1
      have hdom : Integrable (fun p : ℝ × ℝ => stdPhi p.1 * stdPhi p.2) (volume.prod volume) :=
        hphi_int.mul_prod hphi_int
      have hm_in : Measurable (fun p : ℝ × ℝ =>
          stdPhi p.1 * ∫ q₁ : ℝ, stdPhi q₁ * stdPhi p.2 * H (mkXi p.1 q₁ p.2)) :=
        by
        have hm_in : Measurable (fun q : (ℝ × ℝ) × ℝ =>
            stdPhi q.2 * stdPhi q.1.2 * G (q.1.1, q.2, q.1.2)) :=
          (((continuous_stdPhi.measurable.comp measurable_snd).mul
            (continuous_stdPhi.measurable.comp (measurable_snd.comp measurable_fst))).mul
            (hGm.comp ((measurable_fst.comp measurable_fst).prodMk
              (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))))
        have hsm_in : StronglyMeasurable (Function.uncurry fun (p : ℝ × ℝ) (a1 : ℝ) =>
            stdPhi a1 * stdPhi p.2 * G (p.1, a1, p.2)) := hm_in.stronglyMeasurable
        exact (continuous_stdPhi.measurable.comp measurable_fst).mul
          hsm_in.integral_prod_right.measurable
      refine hdom.mono' hm_in.aestronglyMeasurable (ae_of_all _ fun p => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (stdPhi_pos _).le (integral_nonneg fun q₁ =>
        mul_nonneg (mul_nonneg (stdPhi_pos _).le (stdPhi_pos _).le) (hH0 _)))]
      refine mul_le_mul_of_nonneg_left ?_ (stdPhi_pos _).le
      calc (∫ q₁ : ℝ, stdPhi q₁ * stdPhi p.2 * H (mkXi p.1 q₁ p.2))
          ≤ ∫ q₁ : ℝ, stdPhi p.2 * stdPhi q₁ :=
            integral_mono_of_nonneg (ae_of_all _ fun _ =>
                mul_nonneg (mul_nonneg (stdPhi_pos _).le (stdPhi_pos _).le) (hH0 _))
              (hphi_int.const_mul _) (ae_of_all _ fun q₁ => by
                have := hH1 (mkXi p.1 q₁ p.2)
                calc stdPhi q₁ * stdPhi p.2 * H (mkXi p.1 q₁ p.2)
                    ≤ stdPhi q₁ * stdPhi p.2 * 1 :=
                      mul_le_mul_of_nonneg_left this (by
                        exact mul_nonneg (stdPhi_pos _).le (stdPhi_pos _).le)
                  _ = stdPhi p.2 * stdPhi q₁ := by ring)
        _ = stdPhi p.2 := by
            rw [integral_const_mul]
            have h1 : ∫ r : ℝ, stdPhi r = 1 := by
              have := integral_stdGaussian fun _ => (1 : ℝ); simpa using this.symm
            rw [h1, mul_one]
    have hsw : (∫ q₀ : ℝ, stdPhi q₀ * ∫ q₂ : ℝ, ∫ q₁ : ℝ,
          stdPhi q₁ * stdPhi q₂ * H (mkXi q₀ q₁ q₂)) =
        ∫ q₂ : ℝ, ∫ q₀ : ℝ, stdPhi q₀ * ∫ q₁ : ℝ,
          stdPhi q₁ * stdPhi q₂ * H (mkXi q₀ q₁ q₂) := by
      have hpull0 : ∀ q₀ : ℝ, stdPhi q₀ * (∫ q₂ : ℝ, ∫ q₁ : ℝ,
            stdPhi q₁ * stdPhi q₂ * H (mkXi q₀ q₁ q₂)) =
          ∫ q₂ : ℝ, stdPhi q₀ * ∫ q₁ : ℝ, stdPhi q₁ * stdPhi q₂ * H (mkXi q₀ q₁ q₂) :=
        fun q₀ => (integral_const_mul (stdPhi q₀) _).symm
      simp_rw [hpull0]
      exact integral_integral_swap hswap
    rw [hsw]
    refine integral_congr_ae (ae_of_all _ fun q₂ =>
      integral_congr_ae (ae_of_all _ fun q₀ => ?_))
    dsimp only
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun q₁ => by ring)
  let d₀ : ℝ := ∑ l : Fin m, if hl : ¬ P_in l then
    (if l.val < 3 * j.val then ζ ⟨l, hl⟩ - ξx l else 0) else 0
  let outVert : ℝ → ℕ → ℝ := fun d₃ k =>
    if k ≤ 3 * j.val then
      ∑ l : Fin m, if hl : ¬ P_in l then
        (if l.val < k then ζ ⟨l, hl⟩ - ξx l else 0) else 0
    else
      d₃ + ∑ l : Fin m, if hl : ¬ P_in l then
        (if 3 * j.val + 3 ≤ l.val ∧ l.val < k then ζ ⟨l, hl⟩ - ξx l else 0) else 0
  let outFac : ℝ → ℝ := fun d₃ =>
    ∏ i ∈ Finset.univ.filter (fun i : Fin m => ¬ P_in i),
      bridgeKernel μ (bx i) (outVert d₃ i.val) (outVert d₃ (i.val + 1))
  have houtFac_nn : ∀ d₃, 0 ≤ outFac d₃ := fun d₃ =>
    Finset.prod_nonneg fun _ _ => bridgeKernel_nonneg μ _ _ _
  let reparam : (ℝ → ℝ) → ℝ := fun φ =>
    ∫ d₃ : ℝ, outFac d₃ *
      (∫ u₁ : ℝ, ∫ u₂ : ℝ, φ (η + u₂ - u₁) *
        midWeight μ X₀ η g₁ X₂ d₀ d₃ u₁ u₂)
  have hX0_1 : X₀.val 1 = ξx i₀ := by
    dsimp only [X₀]; rw [gridBlock_eq_fromIncBridge g x i₀]
    change (1 : ℝ) * ξx i₀ + (bx i₀).val 1 = ξx i₀
    rw [gridBridge_eval_one g x i₀]; ring
  have hX2_1 : X₂.val 1 = ξx i₂ := by
    dsimp only [X₂]; rw [gridBlock_eq_fromIncBridge g x i₂]
    change (1 : ℝ) * ξx i₂ + (bx i₂).val 1 = ξx i₂
    rw [gridBridge_eval_one g x i₂]; ring
  have hX0_br : bridgeMap X₀ = bx i₀ := by
    ext u
    have h1 := hX0_1
    change X₀.val u - u.val * X₀.val 1 = (bx i₀).val u
    dsimp only [X₀]; rw [show (gridBlock g x i₀).val 1 = ξx i₀ from h1,
      gridBlock_eq_fromIncBridge g x i₀]
    change (u.val * ξx i₀ + (bx i₀).val u) - u.val * ξx i₀ = (bx i₀).val u; ring
  have hX2_br : bridgeMap X₂ = bx i₂ := by
    ext u
    have h1 := hX2_1
    change X₂.val u - u.val * X₂.val 1 = (bx i₂).val u
    dsimp only [X₂]; rw [show (gridBlock g x i₂).val 1 = ξx i₂ from h1,
      gridBlock_eq_fromIncBridge g x i₂]
    change (u.val * ξx i₂ + (bx i₂).val u) - u.val * ξx i₂ = (bx i₂).val u; ring
  have hK_fac : ∀ u₁ u₂ d₃ : ℝ,
      let q₀ := ξx i₀ + u₁ - d₀
      let q₁ := η + u₂ - u₁
      let q₂ := ξx i₂ + d₃ - u₂
      stdPhi q₀ * stdPhi q₁ * stdPhi q₂ * Kprod (mkXi q₀ q₁ q₂) =
        outFac d₃ * midWeight μ X₀ η g₁ X₂ d₀ d₃ u₁ u₂ := by
    intro u₁ u₂ d₃ q₀ q₁ q₂
    have hη : η = ξx i₁ := rfl
    let ξ := mkXi q₀ q₁ q₂
    have hvo0 : vertOff ξ (3 * j.val) = d₀ := by
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : P_in l
      · have hnl : ¬ l.val < 3 * j.val := by
          rcases hl with rfl | rfl | rfl <;> simp [i₀, i₁, i₂]
        rw [if_neg hnl, dif_neg (not_not.mpr hl)]
      · rw [dif_pos hl]; dsimp only [ξ]; rw [hmk_out q₀ q₁ q₂ l hl]
    have hvo1 : vertOff ξ (3 * j.val + 1) = u₁ := by
      have : vertOff ξ (3 * j.val + 1) = vertOff ξ (3 * j.val) + (ξ i₀ - ξx i₀) := by
        simp only [vertOff]
        have hs : ∀ l : Fin m, (if l.val < 3 * j.val + 1 then ξ l - ξx l else 0) =
            (if l.val < 3 * j.val then ξ l - ξx l else 0) +
              (if l = i₀ then ξ i₀ - ξx i₀ else 0) := fun l => by
          by_cases he : l = i₀
          · subst he; simp [i₀]
          · have hne : l.val ≠ 3 * j.val := fun h => he (Fin.ext h)
            rw [if_neg he, add_zero]
            by_cases h : l.val < 3 * j.val
            · rw [if_pos h, if_pos (by omega)]
            · rw [if_neg h, if_neg (by omega)]
        simp_rw [hs, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [this, hvo0, show ξ i₀ = q₀ from hmk0 q₀ q₁ q₂]; simp only [q₀]; ring
    have hvo2 : vertOff ξ (3 * j.val + 2) = u₂ := by
      have : vertOff ξ (3 * j.val + 2) = vertOff ξ (3 * j.val + 1) + (ξ i₁ - ξx i₁) := by
        simp only [vertOff]
        have hs : ∀ l : Fin m, (if l.val < 3 * j.val + 2 then ξ l - ξx l else 0) =
            (if l.val < 3 * j.val + 1 then ξ l - ξx l else 0) +
              (if l = i₁ then ξ i₁ - ξx i₁ else 0) := fun l => by
          by_cases he : l = i₁
          · subst he; simp [i₁]
          · have hne : l.val ≠ 3 * j.val + 1 := fun h => he (Fin.ext h)
            rw [if_neg he, add_zero]
            by_cases h : l.val < 3 * j.val + 1
            · rw [if_pos h, if_pos (by omega)]
            · rw [if_neg h, if_neg (by omega)]
        simp_rw [hs, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [this, hvo1, show ξ i₁ = q₁ from hmk1 q₀ q₁ q₂]; simp only [q₁, hη]; ring
    have hvo3 : vertOff ξ (3 * j.val + 3) = d₃ := by
      have : vertOff ξ (3 * j.val + 3) = vertOff ξ (3 * j.val + 2) + (ξ i₂ - ξx i₂) := by
        simp only [vertOff]
        have hs : ∀ l : Fin m, (if l.val < 3 * j.val + 3 then ξ l - ξx l else 0) =
            (if l.val < 3 * j.val + 2 then ξ l - ξx l else 0) +
              (if l = i₂ then ξ i₂ - ξx i₂ else 0) := fun l => by
          by_cases he : l = i₂
          · subst he; simp [i₂]
          · have hne : l.val ≠ 3 * j.val + 2 := fun h => he (Fin.ext h)
            rw [if_neg he, add_zero]
            by_cases h : l.val < 3 * j.val + 2
            · rw [if_pos h, if_pos (by omega)]
            · rw [if_neg h, if_neg (by omega)]
        simp_rw [hs, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [this, hvo2, show ξ i₂ = q₂ from hmk2 q₀ q₁ q₂]; simp only [q₂]; ring
    have hvo_out : ∀ k : ℕ, (k ≤ 3 * j.val ∨ 3 * j.val + 3 ≤ k) →
        vertOff ξ k = outVert d₃ k := by
      intro k hk
      rcases hk with hle | hge
      · simp only [outVert, if_pos hle, vertOff]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : P_in l
        · have hnl : ¬ l.val < k := by rcases hl with rfl | rfl | rfl <;> simp [i₀, i₁,
            i₂] <;> omega
          rw [if_neg hnl, dif_neg (not_not.mpr hl)]
        · rw [dif_pos hl]; dsimp only [ξ]; rw [hmk_out q₀ q₁ q₂ l hl]
      · simp only [outVert, if_neg (show ¬ k ≤ 3 * j.val by omega), ← hvo3, vertOff,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : P_in l
        · have hl3 : l.val < 3 * j.val + 3 := by
            rcases hl with rfl | rfl | rfl <;> simp [i₀, i₁, i₂]
          rw [dif_neg (not_not.mpr hl), add_zero, if_pos (hl3.trans_le hge), if_pos hl3]
        · rw [dif_pos hl]; dsimp only [ξ]; rw [hmk_out q₀ q₁ q₂ l hl]
          by_cases h1 : l.val < 3 * j.val + 3
          · rw [if_pos (h1.trans_le hge), if_pos h1, if_neg (by omega), add_zero]
          · by_cases h2 : l.val < k
            · rw [if_pos h2, if_neg h1, if_pos ⟨by omega, h2⟩, zero_add]
            · rw [if_neg h2, if_neg h1, if_neg (by omega), add_zero]
    have hprod_split : Kprod ξ = outFac d₃ *
        (bridgeKernel μ (bx i₀) d₀ u₁ * bridgeKernel μ (bx i₁) u₁ u₂ *
          bridgeKernel μ (bx i₂) u₂ d₃) := by
      simp only [Kprod]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m => ¬ P_in i)]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hni : ¬ P_in i := (Finset.mem_filter.mp hi).2
        have hne0 : i.val ≠ 3 * j.val := fun h => hni (Or.inl (Fin.ext h))
        have hne1 : i.val ≠ 3 * j.val + 1 := fun h => hni (Or.inr (Or.inl (Fin.ext h)))
        have hne2 : i.val ≠ 3 * j.val + 2 := fun h => hni (Or.inr (Or.inr (Fin.ext h)))
        rw [hvo_out i.val (by omega), hvo_out (i.val + 1) (by omega)]
      · have hfilt : Finset.univ.filter (fun i : Fin m => ¬ ¬ P_in i) = {i₀, i₁, i₂} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not,
            Finset.mem_insert, Finset.mem_singleton, P_in]
        rw [hfilt, Finset.prod_insert (by simp [hi01, hi02]),
          Finset.prod_insert (by simp [hi12]), Finset.prod_singleton]
        change bridgeKernel μ (bx i₀) (vertOff ξ (3 * j.val)) (vertOff ξ (3 * j.val + 1)) *
          (bridgeKernel μ (bx i₁) (vertOff ξ (3 * j.val + 1)) (vertOff ξ (3 * j.val + 2)) *
            bridgeKernel μ (bx i₂) (vertOff ξ (3 * j.val + 2)) (vertOff ξ (3 * j.val + 3))) = _
        rw [hvo0, hvo1, hvo2, hvo3]; ring
    rw [hprod_split]
    simp only [midWeight, pLeft, pRight, hX0_1, hX2_1, hX0_br, hX2_br, q₀, q₁, q₂, g₁]
    ring
  have hbk_supp0 : ∀ (gr : Paths), gr.val 1 = 0 → ∀ (a b : ℝ),
      bridgeKernel μ gr a b ≠ 0 → a ∈ Set.Ioo (-240 : ℝ) 240 ∧ b ∈ Set.Ioo (-240 : ℝ) 240 := by
    intro gr hgr1 a b hne
    have hne_set : ∃ p : Paths, (p, gr, a, b) ∈ bridgeTubeSet := by
      by_contra h
      have hemp : {p : Paths | (p, gr, a, b) ∈ bridgeTubeSet} = ∅ := by
        ext p; exact ⟨fun hp => h ⟨p, hp⟩, False.elim⟩
      apply hne; unfold bridgeKernel; simp [hemp]
    obtain ⟨p, hp⟩ := hne_set
    have h0 := hp 0; have h1 := hp 1
    have hbz0 : (bridgeZero p).val 0 = 0 := (bridgeZero p).2
    have hbz1 : (bridgeZero p).val 1 = 0 := by change p.val 1 - 1 * p.val 1 = 0; ring
    have ha : |a| < 240 := by
      change |(1 - (0 : ℝ)) * a + (0 : ℝ) * b + (bridgeZero p).val 0 - gr.val 0| < 240 at h0
      rw [hbz0, gr.2] at h0; simpa using h0
    have hb : |b| < 240 := by
      change |(1 - (1 : ℝ)) * a + (1 : ℝ) * b + (bridgeZero p).val 1 - gr.val 1| < 240 at h1
      rw [hbz1, hgr1] at h1; simpa using h1
    exact ⟨abs_lt.mp ha, abs_lt.mp hb⟩
  have hmid_supp : ∀ d₀' d₃ u₁ u₂ : ℝ,
      midWeight μ X₀ η g₁ X₂ d₀' d₃ u₁ u₂ ≠ 0 →
        d₀' ∈ Set.Ioo (-240 : ℝ) 240 ∧ d₃ ∈ Set.Ioo (-240 : ℝ) 240 ∧
          u₁ ∈ Set.Ioo (-240 : ℝ) 240 ∧ u₂ ∈ Set.Ioo (-240 : ℝ) 240 := by
    intro d₀' d₃ u₁ u₂ hne
    have h0ne : bridgeKernel μ (bridgeMap X₀) d₀' u₁ ≠ 0 := fun h =>
      hne (by simp [midWeight, pLeft, h])
    have h2ne : bridgeKernel μ (bridgeMap X₂) u₂ d₃ ≠ 0 := fun h =>
      hne (by simp [midWeight, pRight, h])
    have h01 := hbk_supp0 (bridgeMap X₀) (by rw [hX0_br]; exact gridBridge_eval_one g x i₀)
      d₀' u₁ h0ne
    have h23 := hbk_supp0 (bridgeMap X₂) (by rw [hX2_br]; exact gridBridge_eval_one g x i₂)
      u₂ d₃ h2ne
    exact ⟨h01.1, h23.2, h01.2, h23.1⟩
  have hrep_eq : ∀ (φ : ℝ → ℝ), Measurable φ → (∀ r, 0 ≤ φ r) → (∀ r, φ r ≤ 1) →
      (∫ α, φ (eSplit.symm (α, ζ) i₁) * Kprod (eSplit.symm (α, ζ)) ∂γin) =
        ∫ d₃ : ℝ, outFac d₃ *
          (∫ u₁ in Set.Ioo (-240 : ℝ) 240, ∫ u₂ in Set.Ioo (-240 : ℝ) 240,
            φ (η + u₂ - u₁) * midWeight μ X₀ η g₁ X₂ d₀ d₃ u₁ u₂) := by
    intro φ hφm hφ0 hφ1
    rw [h3d (fun ξ => φ (ξ i₁) * Kprod ξ) ((hφm.comp (measurable_pi_apply i₁)).mul hKm)
      (fun ξ => mul_nonneg (hφ0 _) (hK_nn _))
      (fun ξ => mul_le_one₀ (hφ1 _) (hK_nn _) (hK_le1 _))]
    let W : ℝ → ℝ → ℝ → ℝ := fun u₁ u₂ d₃ =>
      outFac d₃ * (φ (η + u₂ - u₁) * midWeight μ X₀ η g₁ X₂ d₀ d₃ u₁ u₂)
    have hstep_q : (∫ q₂ : ℝ, ∫ q₀ : ℝ, ∫ q₁ : ℝ,
        stdPhi q₀ * stdPhi q₁ * stdPhi q₂ *
          (φ ((mkXi q₀ q₁ q₂) i₁) * Kprod (mkXi q₀ q₁ q₂))) =
        ∫ q₂ : ℝ, ∫ u₁ : ℝ, ∫ u₂ : ℝ, W u₁ u₂ (q₂ - ξx i₂ + u₂) := by
      refine integral_congr_ae (ae_of_all _ fun q₂ => ?_)
      have htr0 := integral_add_right_eq_self (μ := volume)
        (fun u₁ : ℝ => ∫ u₂ : ℝ, W u₁ u₂ (q₂ - ξx i₂ + u₂)) (d₀ - ξx i₀)
      dsimp only at htr0 ⊢
      rw [← htr0]
      refine integral_congr_ae (ae_of_all _ fun q₀ => ?_)
      let u₁ : ℝ := q₀ + (d₀ - ξx i₀)
      have htr1 := integral_add_right_eq_self (μ := volume)
        (fun u₂ : ℝ => W u₁ u₂ (q₂ - ξx i₂ + u₂)) (u₁ - η)
      dsimp only at htr1 ⊢
      rw [← htr1]
      refine integral_congr_ae (ae_of_all _ fun q₁ => ?_)
      let u₂ : ℝ := q₁ + (u₁ - η)
      let d₃ : ℝ := q₂ - ξx i₂ + u₂
      have hq0 : q₀ = ξx i₀ + u₁ - d₀ := by simp only [u₁]; ring
      have hq1 : q₁ = η + u₂ - u₁ := by simp only [u₂]; ring
      have hq2 : q₂ = ξx i₂ + d₃ - u₂ := by simp only [d₃]; ring
      have hkf := hK_fac u₁ u₂ d₃
      simp only [← hq0, ← hq1, ← hq2] at hkf
      have hm1 := hmk1 q₀ q₁ q₂
      calc stdPhi q₀ * stdPhi q₁ * stdPhi q₂ *
              (φ ((mkXi q₀ q₁ q₂) i₁) * Kprod (mkXi q₀ q₁ q₂))
          = φ q₁ * (stdPhi q₀ * stdPhi q₁ * stdPhi q₂ * Kprod (mkXi q₀ q₁ q₂)) := by
            rw [hm1]; ring
        _ = φ (η + u₂ - u₁) * (outFac d₃ * midWeight μ X₀ η g₁ X₂ d₀ d₃ u₁ u₂) := by
            rw [hkf, ← hq1]
        _ = W u₁ u₂ d₃ := by simp only [W]; ring
    rw [hstep_q]
    have hout_le1 : ∀ d₃, outFac d₃ ≤ 1 := fun d₃ =>
      Finset.prod_le_one (fun _ _ => bridgeKernel_nonneg μ _ _ _)
        (fun _ _ => bridgeKernel_le_one hμ _ _ _)
    have hov_m : ∀ k : ℕ, Measurable (fun d₃ : ℝ => outVert d₃ k) := fun k => by
      by_cases hk : k ≤ 3 * j.val
      · simp only [outVert, if_pos hk]; exact measurable_const
      · simp only [outVert, if_neg hk]; exact measurable_id.add measurable_const
    have hout_m : Measurable outFac :=
      (Finset.univ.filter fun i : Fin m => ¬ P_in i).measurable_prod fun i _ =>
        Measurable.comp (g := fun p : ℝ × ℝ => bridgeKernel μ (bx i) p.1 p.2)
          (f := fun d₃ : ℝ => (outVert d₃ i.val, outVert d₃ (i.val + 1)))
          (measurable_bridgeKernel_const hμ (bx i))
          ((hov_m i.val).prodMk (hov_m (i.val + 1)))
    have hWm : Measurable (fun p : ℝ × ℝ × ℝ => W p.1 p.2.1 p.2.2) := by
      refine (hout_m.comp (measurable_snd.comp measurable_snd)).mul
        ((hφm.comp ((measurable_const.add (measurable_fst.comp measurable_snd)).sub
          measurable_fst)).mul ?_)
      have hbk1 : Measurable (fun p : ℝ × ℝ × ℝ => bridgeKernel μ (bridgeMap X₀) d₀ p.1) :=
        Measurable.comp (g := fun q : ℝ × ℝ => bridgeKernel μ (bridgeMap X₀) q.1 q.2)
          (f := fun p : ℝ × ℝ × ℝ => (d₀, p.1))
          (measurable_bridgeKernel_const hμ (bridgeMap X₀))
          ((measurable_const : Measurable fun _ : ℝ × ℝ × ℝ => d₀).prodMk measurable_fst)
      have hbk2 : Measurable (fun p : ℝ × ℝ × ℝ => bridgeKernel μ (bridgeMap X₂) p.2.1 p.2.2) :=
        Measurable.comp (g := fun q : ℝ × ℝ => bridgeKernel μ (bridgeMap X₂) q.1 q.2)
          (f := fun p : ℝ × ℝ × ℝ => (p.2.1, p.2.2))
          (measurable_bridgeKernel_const hμ (bridgeMap X₂)) measurable_snd
      have hbk3 : Measurable (fun p : ℝ × ℝ × ℝ => bridgeKernel μ g₁ p.1 p.2.1) :=
        Measurable.comp (g := fun q : ℝ × ℝ => bridgeKernel μ g₁ q.1 q.2)
          (f := fun p : ℝ × ℝ × ℝ => (p.1, p.2.1))
          (measurable_bridgeKernel_const hμ g₁)
          (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      have hpL : Measurable (fun p : ℝ × ℝ × ℝ => pLeft μ X₀ d₀ p.1) :=
        (continuous_stdPhi.measurable.comp
          ((measurable_const.add measurable_fst).sub measurable_const)).mul hbk1
      have hpR : Measurable (fun p : ℝ × ℝ × ℝ => pRight μ X₂ p.2.1 p.2.2) :=
        (continuous_stdPhi.measurable.comp
          ((measurable_const.add (measurable_snd.comp measurable_snd)).sub
            (measurable_fst.comp measurable_snd))).mul hbk2
      have hph : Measurable (fun p : ℝ × ℝ × ℝ => stdPhi (η + p.2.1 - p.1)) :=
        continuous_stdPhi.measurable.comp
          ((measurable_const.add (measurable_fst.comp measurable_snd)).sub measurable_fst)
      exact ((hpL.mul hpR).mul hph).mul hbk3
    have hW_nn : ∀ u₁ u₂ d₃, 0 ≤ W u₁ u₂ d₃ := fun u₁ u₂ d₃ =>
      mul_nonneg (houtFac_nn d₃) (mul_nonneg (hφ0 _) (mul_nonneg (mul_nonneg (mul_nonneg
        (pLeft_nonneg _ _ _ _) (pRight_nonneg _ _ _ _))
        (stdPhi_pos _).le) (bridgeKernel_nonneg _ _ _ _)))
    have hW_dom : ∀ u₁ u₂ d₃, W u₁ u₂ d₃ ≤
        stdPhi (X₀.val 1 + u₁ - d₀) * stdPhi (η + u₂ - u₁) * stdPhi (X₂.val 1 + d₃ - u₂) := by
      intro u₁ u₂ d₃
      have h1 := hout_le1 d₃
      have h2 := hφ1 (η + u₂ - u₁)
      have h3 := pLeft_le_stdPhi hμ X₀ d₀ u₁
      have h4 := pRight_le_stdPhi hμ X₂ u₂ d₃
      have h5 := bridgeKernel_le_one hμ g₁ u₁ u₂
      have hm_le : midWeight μ X₀ η g₁ X₂ d₀ d₃ u₁ u₂ ≤
          stdPhi (X₀.val 1 + u₁ - d₀) * stdPhi (η + u₂ - u₁) * stdPhi (X₂.val 1 + d₃ - u₂) := by
        calc pLeft μ X₀ d₀ u₁ * pRight μ X₂ u₂ d₃ * stdPhi (η + u₂ - u₁) *
                bridgeKernel μ g₁ u₁ u₂
            ≤ stdPhi (X₀.val 1 + u₁ - d₀) * stdPhi (X₂.val 1 + d₃ - u₂) *
                stdPhi (η + u₂ - u₁) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right
                (mul_le_mul h3 h4 (pRight_nonneg _ _ _ _) (stdPhi_pos _).le)
                (stdPhi_pos _).le) h5 (bridgeKernel_nonneg _ _ _ _)
                (mul_nonneg (mul_nonneg (stdPhi_pos _).le (stdPhi_pos _).le) (stdPhi_pos _).le)
          _ = _ := by ring
      calc W u₁ u₂ d₃ ≤ 1 * (1 * midWeight μ X₀ η g₁ X₂ d₀ d₃ u₁ u₂) :=
            mul_le_mul h1 (mul_le_mul h2 le_rfl (by
              exact mul_nonneg (mul_nonneg (mul_nonneg (pLeft_nonneg _ _ _ _)
                (pRight_nonneg _ _ _ _)) (stdPhi_pos _).le)
                (bridgeKernel_nonneg _ _ _ _)) zero_le_one)
              (mul_nonneg (hφ0 _) (mul_nonneg (mul_nonneg (mul_nonneg
                (pLeft_nonneg _ _ _ _) (pRight_nonneg _ _ _ _))
                (stdPhi_pos _).le) (bridgeKernel_nonneg _ _ _ _))) zero_le_one
        _ ≤ _ := by simpa using hm_le
    have hsw3 := integral_shift_fubini3 W (X₀.val 1 - d₀) η (ξx i₂) hWm hW_nn
      (fun u₁ u₂ d₃ => by
        refine (hW_dom u₁ u₂ d₃).trans_eq ?_
        rw [hX2_1]
        have h1 : X₀.val 1 + u₁ - d₀ = u₁ + (X₀.val 1 - d₀) := by ring
        have h2 : η + u₂ - u₁ = u₂ - u₁ + η := by ring
        have h3 : ξx i₂ + d₃ - u₂ = d₃ - u₂ + ξx i₂ := by ring
        rw [h1, h2, h3])
    rw [hsw3]
    refine integral_congr_ae (ae_of_all _ fun d₃ => ?_)
    have hpull : (∫ u₁ : ℝ, ∫ u₂ : ℝ, W u₁ u₂ d₃) =
        outFac d₃ * ∫ u₁ : ℝ, ∫ u₂ : ℝ,
          φ (η + u₂ - u₁) * midWeight μ X₀ η g₁ X₂ d₀ d₃ u₁ u₂ := by
      have hi : ∀ u₁ : ℝ, (∫ u₂ : ℝ, W u₁ u₂ d₃) =
          outFac d₃ * ∫ u₂ : ℝ, φ (η + u₂ - u₁) * midWeight μ X₀ η g₁ X₂ d₀ d₃ u₁ u₂ :=
        fun u₁ => integral_const_mul (outFac d₃) _
      simp_rw [hi]; exact integral_const_mul (outFac d₃) _
    dsimp only
    rw [hpull]
    let I0 : Set ℝ := Set.Ioo (-240 : ℝ) 240
    have hin_supp : ∀ u₁ : ℝ,
        (∫ u₂ : ℝ, φ (η + u₂ - u₁) * midWeight μ X₀ η g₁ X₂ d₀ d₃ u₁ u₂) =
          ∫ u₂ in I0, φ (η + u₂ - u₁) * midWeight μ X₀ η g₁ X₂ d₀ d₃ u₁ u₂ := fun u₁ => by
      rw [← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (ae_of_all _ fun u₂ => ?_)
      dsimp only
      by_cases hu₂ : u₂ ∈ I0
      · rw [Set.indicator_of_mem hu₂]
      · rw [Set.indicator_of_notMem hu₂]
        by_cases hmw : midWeight μ X₀ η g₁ X₂ d₀ d₃ u₁ u₂ = 0
        · rw [hmw, mul_zero]
        · exact absurd (hmid_supp d₀ d₃ u₁ u₂ hmw).2.2.2 hu₂
    simp_rw [hin_supp]
    have hout_supp : (∫ u₁ : ℝ, ∫ u₂ in I0,
        φ (η + u₂ - u₁) * midWeight μ X₀ η g₁ X₂ d₀ d₃ u₁ u₂) =
        ∫ u₁ in I0, ∫ u₂ in I0,
          φ (η + u₂ - u₁) * midWeight μ X₀ η g₁ X₂ d₀ d₃ u₁ u₂ := by
      rw [← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (ae_of_all _ fun u₁ => ?_)
      dsimp only
      by_cases hu₁ : u₁ ∈ I0
      · rw [Set.indicator_of_mem hu₁]
      · rw [Set.indicator_of_notMem hu₁]
        refine setIntegral_eq_zero_of_forall_eq_zero fun u₂ _ => ?_
        by_cases hmw : midWeight μ X₀ η g₁ X₂ d₀ d₃ u₁ u₂ = 0
        · rw [hmw, mul_zero]
        · exact absurd (hmid_supp d₀ d₃ u₁ u₂ hmw).2.2.1 hu₁
    rw [hout_supp]
  have hlhs_rep := hrep_eq indM hindM_m
    (fun r => by simp only [indM]; split_ifs <;> norm_num)
    (fun r => by simp only [indM]; split_ifs <;> norm_num)
  have hrhs_rep := hrep_eq (fun _ => 1) measurable_const
    (fun _ => zero_le_one) (fun _ => le_rfl)
  simp only [one_mul] at hrhs_rep
  have hconst_pull : (∫ α, psiM M B η * Kprod (eSplit.symm (α, ζ)) ∂γin) =
      psiM M B η * ∫ α, Kprod (eSplit.symm (α, ζ)) ∂γin := integral_const_mul _ _
  rw [hlhs_rep, hconst_pull, hrhs_rep, ← integral_const_mul]
  have hpt_d3 : ∀ d₃ : ℝ,
      outFac d₃ * (∫ u₁ in Set.Ioo (-240 : ℝ) 240, ∫ u₂ in Set.Ioo (-240 : ℝ) 240,
        indM (η + u₂ - u₁) * midWeight μ X₀ η g₁ X₂ d₀ d₃ u₁ u₂) ≤
      psiM M B η * (outFac d₃ * (∫ u₁ in Set.Ioo (-240 : ℝ) 240,
        ∫ u₂ in Set.Ioo (-240 : ℝ) 240, midWeight μ X₀ η g₁ X₂ d₀ d₃ u₁ u₂)) := by
    intro d₃
    by_cases hd : d₀ ∈ Set.Ioo (-240 : ℝ) 240 ∧ d₃ ∈ Set.Ioo (-240 : ℝ) 240
    · rw [← mul_assoc, mul_comm (psiM M B η) (outFac d₃), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (block_kernel_le_psiM hμ hM hX₀ η hg₁ hX₂ hd.1 hd.2)
        (houtFac_nn d₃)
    · have hzero : ∀ u₁ u₂, midWeight μ X₀ η g₁ X₂ d₀ d₃ u₁ u₂ = 0 := fun u₁ u₂ => by
        by_contra hne
        have hs := hmid_supp d₀ d₃ u₁ u₂ hne
        exact hd ⟨hs.1, hs.2.1⟩
      simp [hzero]
  have hint_d3 : ∀ (φ : ℝ → ℝ), Measurable φ → (∀ r, 0 ≤ φ r) → (∀ r, φ r ≤ 1) →
      Integrable (fun d₃ : ℝ => outFac d₃ *
        (∫ u₁ in Set.Ioo (-240 : ℝ) 240, ∫ u₂ in Set.Ioo (-240 : ℝ) 240,
          φ (η + u₂ - u₁) * midWeight μ X₀ η g₁ X₂ d₀ d₃ u₁ u₂)) volume := by
    intro φ hφm hφ0 hφ1
    have hov_m : ∀ k : ℕ, Measurable (fun d₃ : ℝ => outVert d₃ k) := fun k => by
      by_cases hk : k ≤ 3 * j.val
      · simp only [outVert, if_pos hk]; exact measurable_const
      · simp only [outVert, if_neg hk]; exact measurable_id.add measurable_const
    have hout_m : Measurable outFac :=
      (Finset.univ.filter fun i : Fin m => ¬ P_in i).measurable_prod fun i _ =>
        Measurable.comp (g := fun p : ℝ × ℝ => bridgeKernel μ (bx i) p.1 p.2)
          (f := fun d₃ : ℝ => (outVert d₃ i.val, outVert d₃ (i.val + 1)))
          (measurable_bridgeKernel_const hμ (bx i))
          ((hov_m i.val).prodMk (hov_m (i.val + 1)))
    have hout_le1 : ∀ d₃, outFac d₃ ≤ 1 := fun d₃ =>
      Finset.prod_le_one (fun _ _ => bridgeKernel_nonneg μ _ _ _)
        (fun _ _ => bridgeKernel_le_one hμ _ _ _)
    let C : ℝ := 480 * (480 * ((Real.sqrt (2 * Real.pi))⁻¹) ^ 3)
    have hdom : Integrable ((Set.Ioo (-240 : ℝ) 240).indicator fun _ => C) volume :=
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)).integrable_indicator measurableSet_Ioo
    have hmw3 : Measurable (fun p : ℝ × ℝ × ℝ =>
        φ (η + p.2.2 - p.2.1) * midWeight μ X₀ η g₁ X₂ d₀ p.1 p.2.1 p.2.2) := by
      have hbk1 : Measurable (fun p : ℝ × ℝ × ℝ => bridgeKernel μ (bridgeMap X₀) d₀ p.2.1) :=
        Measurable.comp (g := fun q : ℝ × ℝ => bridgeKernel μ (bridgeMap X₀) q.1 q.2)
          (f := fun p : ℝ × ℝ × ℝ => (d₀, p.2.1))
          (measurable_bridgeKernel_const hμ (bridgeMap X₀))
          ((measurable_const : Measurable fun _ : ℝ × ℝ × ℝ => d₀).prodMk
            (measurable_fst.comp measurable_snd))
      have hbk2 : Measurable (fun p : ℝ × ℝ × ℝ => bridgeKernel μ (bridgeMap X₂) p.2.2 p.1) :=
        Measurable.comp (g := fun q : ℝ × ℝ => bridgeKernel μ (bridgeMap X₂) q.1 q.2)
          (f := fun p : ℝ × ℝ × ℝ => (p.2.2, p.1))
          (measurable_bridgeKernel_const hμ (bridgeMap X₂))
          ((measurable_snd.comp measurable_snd).prodMk measurable_fst)
      have hbk3 : Measurable (fun p : ℝ × ℝ × ℝ => bridgeKernel μ g₁ p.2.1 p.2.2) :=
        Measurable.comp (g := fun q : ℝ × ℝ => bridgeKernel μ g₁ q.1 q.2)
          (f := fun p : ℝ × ℝ × ℝ => (p.2.1, p.2.2))
          (measurable_bridgeKernel_const hμ g₁) measurable_snd
      have hpL : Measurable (fun p : ℝ × ℝ × ℝ => pLeft μ X₀ d₀ p.2.1) :=
        (continuous_stdPhi.measurable.comp
          ((measurable_const.add (measurable_fst.comp measurable_snd)).sub measurable_const)).mul
          hbk1
      have hpR : Measurable (fun p : ℝ × ℝ × ℝ => pRight μ X₂ p.2.2 p.1) :=
        (continuous_stdPhi.measurable.comp
          ((measurable_const.add measurable_fst).sub (measurable_snd.comp measurable_snd))).mul
          hbk2
      have hph : Measurable (fun p : ℝ × ℝ × ℝ => stdPhi (η + p.2.2 - p.2.1)) :=
        continuous_stdPhi.measurable.comp
          ((measurable_const.add (measurable_snd.comp measurable_snd)).sub
            (measurable_fst.comp measurable_snd))
      have hφc : Measurable (fun p : ℝ × ℝ × ℝ => φ (η + p.2.2 - p.2.1)) :=
        hφm.comp ((measurable_const.add (measurable_snd.comp measurable_snd)).sub
          (measurable_fst.comp measurable_snd))
      exact hφc.mul (((hpL.mul hpR).mul hph).mul hbk3)
    have hgm : Measurable (fun d₃ : ℝ => outFac d₃ *
        (∫ u₁ in Set.Ioo (-240 : ℝ) 240, ∫ u₂ in Set.Ioo (-240 : ℝ) 240,
          φ (η + u₂ - u₁) * midWeight μ X₀ η g₁ X₂ d₀ d₃ u₁ u₂)) := by
      have hs1 : StronglyMeasurable (Function.uncurry fun (p : ℝ × ℝ) (u₂ : ℝ) =>
          φ (η + u₂ - p.2) * midWeight μ X₀ η g₁ X₂ d₀ p.1 p.2 u₂) :=
        (hmw3.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable
      have hs2 : StronglyMeasurable (Function.uncurry fun d₃ u₁ : ℝ =>
          ∫ u₂ in Set.Ioo (-240 : ℝ) 240,
            φ (η + u₂ - u₁) * midWeight μ X₀ η g₁ X₂ d₀ d₃ u₁ u₂) :=
        hs1.integral_prod_right
      exact hout_m.mul hs2.integral_prod_right.measurable
    refine hdom.mono' hgm.aestronglyMeasurable (ae_of_all _ fun d₃ => ?_)
    have hC0 : ∀ r : ℝ, stdPhi r ≤ (Real.sqrt (2 * Real.pi))⁻¹ := fun r => by
      rw [stdPhi_eq]; exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r]))
    by_cases hd₃ : d₃ ∈ Set.Ioo (-240 : ℝ) 240
    · rw [Set.indicator_of_mem hd₃]
      have hpt : ∀ u₁ u₂, φ (η + u₂ - u₁) * midWeight μ X₀ η g₁ X₂ d₀ d₃ u₁ u₂ ≤
          ((Real.sqrt (2 * Real.pi))⁻¹) ^ 3 := fun u₁ u₂ => by
        have h1 := hφ1 (η + u₂ - u₁)
        have h2 := (pLeft_le_stdPhi hμ X₀ d₀ u₁).trans (hC0 _)
        have h3 := (pRight_le_stdPhi hμ X₂ u₂ d₃).trans (hC0 _)
        have h4 := hC0 (η + u₂ - u₁)
        have h5 := bridgeKernel_le_one hμ g₁ u₁ u₂
        calc φ (η + u₂ - u₁) * midWeight μ X₀ η g₁ X₂ d₀ d₃ u₁ u₂
            ≤ 1 * (pLeft μ X₀ d₀ u₁ * pRight μ X₂ u₂ d₃ * stdPhi (η + u₂ - u₁) * 1) :=
              mul_le_mul h1 (mul_le_mul_of_nonneg_left h5 (mul_nonneg (mul_nonneg
                (pLeft_nonneg _ _ _ _) (pRight_nonneg _ _ _ _))
                (stdPhi_pos _).le))
                (mul_nonneg (mul_nonneg (mul_nonneg (pLeft_nonneg _ _ _ _)
                  (pRight_nonneg _ _ _ _)) (stdPhi_pos _).le)
                  (bridgeKernel_nonneg _ _ _ _)) zero_le_one
          _ ≤ ((Real.sqrt (2 * Real.pi))⁻¹) ^ 3 := by
              rw [one_mul, mul_one, pow_succ, pow_two]
              exact mul_le_mul (mul_le_mul h2 h3 (pRight_nonneg _ _ _ _)
                (by positivity)) h4 (stdPhi_pos _).le (by positivity)
      have hnn : ∀ u₁ u₂, 0 ≤ φ (η + u₂ - u₁) * midWeight μ X₀ η g₁ X₂ d₀ d₃ u₁ u₂ :=
        fun u₁ u₂ => mul_nonneg (hφ0 _) (mul_nonneg (mul_nonneg (mul_nonneg
          (pLeft_nonneg _ _ _ _) (pRight_nonneg _ _ _ _))
          (stdPhi_pos _).le) (bridgeKernel_nonneg _ _ _ _))
      rw [Real.norm_of_nonneg (mul_nonneg (houtFac_nn d₃)
        (integral_nonneg fun u₁ => integral_nonneg fun u₂ => hnn u₁ u₂))]
      have hin_le : ∀ u₁ : ℝ, (∫ u₂ in Set.Ioo (-240 : ℝ) 240,
          φ (η + u₂ - u₁) * midWeight μ X₀ η g₁ X₂ d₀ d₃ u₁ u₂) ≤
          480 * ((Real.sqrt (2 * Real.pi))⁻¹) ^ 3 := fun u₁ => by
        by_cases hi : IntegrableOn (fun u₂ =>
            φ (η + u₂ - u₁) * midWeight μ X₀ η g₁ X₂ d₀ d₃ u₁ u₂) (Set.Ioo (-240) 240) volume
        · calc _ ≤ ∫ _u₂ in Set.Ioo (-240 : ℝ) 240, ((Real.sqrt (2 * Real.pi))⁻¹) ^ 3 :=
                setIntegral_mono_on hi (integrableOn_const (hs := measure_Ioo_lt_top.ne))
                  measurableSet_Ioo fun u₂ _ => hpt u₁ u₂
            _ = 480 * ((Real.sqrt (2 * Real.pi))⁻¹) ^ 3 := by
                rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo,
                  max_eq_left (by norm_num)]; norm_num
        · rw [integral_undef hi]; positivity
      have hout_le : (∫ u₁ in Set.Ioo (-240 : ℝ) 240, ∫ u₂ in Set.Ioo (-240 : ℝ) 240,
          φ (η + u₂ - u₁) * midWeight μ X₀ η g₁ X₂ d₀ d₃ u₁ u₂) ≤ C := by
        by_cases hi : IntegrableOn (fun u₁ => ∫ u₂ in Set.Ioo (-240 : ℝ) 240,
            φ (η + u₂ - u₁) * midWeight μ X₀ η g₁ X₂ d₀ d₃ u₁ u₂) (Set.Ioo (-240) 240) volume
        · calc _ ≤ ∫ _u₁ in Set.Ioo (-240 : ℝ) 240,
                  480 * ((Real.sqrt (2 * Real.pi))⁻¹) ^ 3 :=
                setIntegral_mono_on hi (integrableOn_const (hs := measure_Ioo_lt_top.ne))
                  measurableSet_Ioo fun u₁ _ => hin_le u₁
            _ = C := by
                simp only [C]; rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo,
                  max_eq_left (by norm_num)]; norm_num
        · rw [integral_undef hi]; positivity
      exact (mul_le_of_le_one_left (integral_nonneg fun u₁ => integral_nonneg fun u₂ => hnn u₁ u₂)
        (hout_le1 d₃)).trans hout_le
    · have hz : ∀ u₁ u₂, midWeight μ X₀ η g₁ X₂ d₀ d₃ u₁ u₂ = 0 := fun u₁ u₂ => by
        by_contra hne; exact hd₃ (hmid_supp d₀ d₃ u₁ u₂ hne).2.1
      simp [Set.indicator_of_notMem hd₃, hz]
  have hint_rhs : Integrable (fun d₃ : ℝ => psiM M B η * (outFac d₃ *
      (∫ u₁ in Set.Ioo (-240 : ℝ) 240, ∫ u₂ in Set.Ioo (-240 : ℝ) 240,
        midWeight μ X₀ η g₁ X₂ d₀ d₃ u₁ u₂))) volume := by
    simpa only [one_mul] using
      (hint_d3 (fun _ => 1) measurable_const (fun _ => zero_le_one) (fun _ => le_rfl)).const_mul
        (psiM M B η)
  exact integral_mono (hint_d3 indM hindM_m
    (fun r => by simp only [indM]; split_ifs <;> norm_num)
    (fun r => by simp only [indM]; split_ifs <;> norm_num)) hint_rhs hpt_d3

/-! ### Section 3.3: Integrating `psiM` over `η ~ N(0, 1)` and choosing `M` -/

noncomputable def pTail (M : ℝ) : ℝ := (gaussianReal 0 1).real (Set.Ici M)

lemma pTail_eq_integral (M : ℝ) : pTail M = ∫ x in Set.Ici M, stdPhi x := by
  unfold pTail
  rw [← integral_indicator_one measurableSet_Ici, integral_stdGaussian,
    ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ Set.Ici M <;> simp [hx]

lemma pTail_pos (M : ℝ) : 0 < pTail M := by
  have hphi_int : Integrable stdPhi volume := by
    have h1 : ∫ r : ℝ, stdPhi r = 1 := by
      have := integral_stdGaussian fun _ => (1 : ℝ); simpa using this.symm
    exact integrable_of_integral_eq_one h1
  rw [pTail_eq_integral]
  have hsub : Set.Icc (max M 0) (max M 0 + 1) ⊆ Set.Ici M :=
    fun x hx => (le_max_left M 0).trans hx.1
  calc (0 : ℝ) < stdPhi (max M 0 + 1) := stdPhi_pos _
    _ = ∫ _x in Set.Icc (max M 0) (max M 0 + 1), stdPhi (max M 0 + 1) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc]; simp
    _ ≤ ∫ x in Set.Icc (max M 0) (max M 0 + 1), stdPhi x :=
        setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
          hphi_int.integrableOn measurableSet_Icc
          fun x hx => stdPhi_anti_nonneg ((le_max_right M 0).trans hx.1) hx.2
    _ ≤ ∫ x in Set.Ici M, stdPhi x :=
        setIntegral_mono_set hphi_int.integrableOn
          (ae_of_all _ fun x => (stdPhi_pos x).le) (Eventually.of_forall hsub)

lemma stdPhi_le_five_mul_pTail {M : ℝ} (hM : 1 ≤ M) :
    stdPhi M ≤ 5 * M * pTail M := by
  have hphi_int : Integrable stdPhi volume := by
    have h1 : ∫ r : ℝ, stdPhi r = 1 := by
      have := integral_stdGaussian fun _ => (1 : ℝ); simpa using this.symm
    exact integrable_of_integral_eq_one h1
  have hMpos : 0 < M := by linarith
  have hsub : Set.Icc M (M + M⁻¹) ⊆ Set.Ici M := fun x hx => hx.1
  have hlow : M⁻¹ * stdPhi (M + M⁻¹) ≤ pTail M := by
    rw [pTail_eq_integral]
    calc M⁻¹ * stdPhi (M + M⁻¹)
        = ∫ _x in Set.Icc M (M + M⁻¹), stdPhi (M + M⁻¹) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc, add_sub_cancel_left,
            max_eq_left (by positivity)]
      _ ≤ ∫ x in Set.Icc M (M + M⁻¹), stdPhi x :=
          setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
            hphi_int.integrableOn measurableSet_Icc
            fun x hx => stdPhi_anti_nonneg (hMpos.le.trans hx.1) hx.2
      _ ≤ ∫ x in Set.Ici M, stdPhi x :=
          setIntegral_mono_set hphi_int.integrableOn
            (ae_of_all _ fun x => (stdPhi_pos x).le) (Eventually.of_forall hsub)
  have hsh : stdPhi (M + M⁻¹) ≥ Real.exp (-(3 / 2 : ℝ)) * stdPhi M := by
    rw [stdPhi_shift M M⁻¹, mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (stdPhi_pos M).le
    have h1 : M⁻¹ * M = 1 := inv_mul_cancel₀ hMpos.ne'
    have h2 : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
    have h3 : (M⁻¹) ^ 2 ≤ 1 := by nlinarith [inv_nonneg.mpr hMpos.le]
    linarith
  have he5 : (5 : ℝ)⁻¹ ≤ Real.exp (-(3 / 2 : ℝ)) := by
    rw [Real.exp_neg]
    refine inv_anti₀ (Real.exp_pos _) ?_
    have h8 : Real.exp (1 / 8 : ℝ) ≤ 8 / 7 := by
      have h := Real.add_one_le_exp (-(1 / 8 : ℝ))
      rw [Real.exp_neg] at h
      have hp := Real.exp_pos (1 / 8 : ℝ)
      have hm := mul_le_mul_of_nonneg_left h hp.le
      rw [mul_inv_cancel₀ hp.ne'] at hm; linarith
    calc Real.exp (3 / 2 : ℝ) = (Real.exp (1 / 8 : ℝ)) ^ (12 : ℕ) := by
          rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (8 / 7 : ℝ) ^ (12 : ℕ) := pow_le_pow_left₀ (Real.exp_pos _).le h8 12
      _ ≤ 5 := by norm_num
  have hcomb : (5 * M)⁻¹ * stdPhi M ≤ pTail M := by
    calc (5 * M)⁻¹ * stdPhi M = M⁻¹ * ((5 : ℝ)⁻¹ * stdPhi M) := by rw [mul_inv]; ring
      _ ≤ M⁻¹ * (Real.exp (-(3 / 2 : ℝ)) * stdPhi M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he5 (stdPhi_pos M).le)
            (by positivity)
      _ ≤ M⁻¹ * stdPhi (M + M⁻¹) := mul_le_mul_of_nonneg_left hsh (by positivity)
      _ ≤ pTail M := hlow
  have := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 5 * M)
  rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at this

lemma min_le_rpow_three_quarters {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    min X Y ≤ X ^ ((3 : ℝ) / 4) * Y ^ ((1 : ℝ) / 4) := by
  let Z := min X Y
  have hZ : 0 < Z := lt_min hX hY
  calc Z = Z ^ ((3 : ℝ) / 4 + (1 : ℝ) / 4) := by norm_num
    _ = Z ^ ((3 : ℝ) / 4) * Z ^ ((1 : ℝ) / 4) := Real.rpow_add hZ _ _
    _ ≤ X ^ ((3 : ℝ) / 4) * Y ^ ((1 : ℝ) / 4) :=
        mul_le_mul (Real.rpow_le_rpow hZ.le (min_le_left X Y) (by norm_num))
          (Real.rpow_le_rpow hZ.le (min_le_right X Y) (by norm_num))
          (by positivity) (by positivity)

lemma integral_psiM_le {M : ℝ} (hM : 1440 < M) {B : ℝ} (hB : 1 ≤ B) :
    ∫ η : ℝ, psiM M B η ∂(gaussianReal 0 1) ≤
      (Real.exp (-240 * M) +
        3600 * Real.exp 144000 * M * Real.exp (-60 * M) * B ^ ((3 : ℝ) / 4)) * pTail M := by
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hphi_int : Integrable stdPhi volume := by
    have h1 : ∫ r : ℝ, stdPhi r = 1 := by
      have := integral_stdGaussian fun _ => (1 : ℝ); simpa using this.symm
    exact integrable_of_integral_eq_one h1
  have hpm : Measurable (fun η : ℝ => psiM M B η) :=
    (measurable_psiM M).comp (measurable_const.prodMk measurable_id)
  rw [integral_stdGaussian]
  let f : ℝ → ℝ := fun η => stdPhi η * psiM M B η
  have hf_int : Integrable f volume := hphi_int.mono'
    (continuous_stdPhi.measurable.mul hpm).aestronglyMeasurable
    (ae_of_all _ fun η => by
      rw [Real.norm_of_nonneg (mul_nonneg (stdPhi_pos η).le (psiM_nonneg M hBpos.le η))]
      exact mul_le_of_le_one_right (stdPhi_pos η).le (psiM_le_one M B η))
  have hsplit : ∫ η : ℝ, f η =
      (∫ η in Set.Ioo (M - 480) (M + 240), f η) + (∫ η in Set.Ici (M + 240), f η) := by
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ici,
      ← integral_add (hf_int.indicator measurableSet_Ioo) (hf_int.indicator measurableSet_Ici)]
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    by_cases h1 : η ≤ M - 480
    · have hn1 : η ∉ Set.Ioo (M - 480) (M + 240) := fun h => not_lt.mpr h1 h.1
      have hn2 : η ∉ Set.Ici (M + 240) := fun h => by
        have : M + 240 ≤ η := h; linarith
      simp [f, psiM, if_pos h1, Set.indicator_of_notMem hn1, Set.indicator_of_notMem hn2]
    · by_cases h2 : η < M + 240
      · have hm1 : η ∈ Set.Ioo (M - 480) (M + 240) := ⟨lt_of_not_ge h1, h2⟩
        have hn2 : η ∉ Set.Ici (M + 240) := not_le.mpr h2
        simp [Set.indicator_of_mem hm1, Set.indicator_of_notMem hn2]
      · have hn1 : η ∉ Set.Ioo (M - 480) (M + 240) := fun h => h2 h.2
        have hm2 : η ∈ Set.Ici (M + 240) := le_of_not_gt h2
        simp [Set.indicator_of_notMem hn1, Set.indicator_of_mem hm2]
  rw [hsplit]
  have hreg3 : ∫ η in Set.Ici (M + 240), f η ≤ Real.exp (-240 * M) * pTail M := by
    have hle : ∫ η in Set.Ici (M + 240), f η ≤ ∫ η in Set.Ici (M + 240), stdPhi η :=
      setIntegral_mono_on hf_int.integrableOn hphi_int.integrableOn measurableSet_Ici
        fun η _ => mul_le_of_le_one_right (stdPhi_pos η).le (psiM_le_one M B η)
    have hsh : ∫ η in Set.Ici (M + 240), stdPhi η = ∫ u in Set.Ici M, stdPhi (u + 240) := by
      rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici,
        ← integral_add_right_eq_self (fun η => (Set.Ici (M + 240)).indicator stdPhi η) 240]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      have hiff : u + 240 ∈ Set.Ici (M + 240) ↔ u ∈ Set.Ici M :=
        ⟨fun h => by change M + 240 ≤ u + 240 at h; change M ≤ u; linarith,
          fun h => by change M ≤ u at h; change M + 240 ≤ u + 240; linarith⟩
      by_cases hu : u ∈ Set.Ici M
      · simp [Set.indicator_of_mem hu, Set.indicator_of_mem (hiff.mpr hu)]
      · have hnu : u + 240 ∉ Set.Ici (M + 240) := fun h => hu (hiff.mp h)
        simp [Set.indicator_of_notMem hu, Set.indicator_of_notMem hnu]
    refine hle.trans ?_
    rw [hsh, pTail_eq_integral, ← integral_const_mul]
    refine setIntegral_mono_on
      ((hphi_int.comp_add_right 240).integrableOn)
      (hphi_int.integrableOn.const_mul _) measurableSet_Ici fun u (hu : M ≤ u) => ?_
    rw [stdPhi_shift u 240, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (stdPhi_pos u).le
  let KM : ℝ := 3600 * Real.exp 144000 * M
  have hKM_pos : 0 < KM := by positivity
  have hmills : stdPhi M ≤ 5 * M * pTail M :=
    stdPhi_le_five_mul_pTail
      (by linarith)
  have hreg2_A : ∫ η in Set.Ioo (M - 480) (M + 240), f η ≤
      KM * pTail M * Real.exp (480 * M) := by
    have hsub1 : ∫ η in Set.Ioo (M - 480) (M + 240), f η ≤
        (∫ η in Set.Ioo (M - 480) M, stdPhi η) + pTail M := by
      rw [pTail_eq_integral,
        ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
        ← integral_indicator measurableSet_Ici,
        ← integral_add (hphi_int.indicator measurableSet_Ioo)
          (hphi_int.indicator measurableSet_Ici)]
      refine integral_mono (hf_int.indicator measurableSet_Ioo)
        ((hphi_int.indicator measurableSet_Ioo).add (hphi_int.indicator measurableSet_Ici))
        fun η => ?_
      by_cases h : η ∈ Set.Ioo (M - 480) (M + 240)
      · rw [Set.indicator_of_mem h]
        have hfl : f η ≤ stdPhi η :=
          mul_le_of_le_one_right (stdPhi_pos η).le (psiM_le_one M B η)
        by_cases hm : η < M
        · have h1 : η ∈ Set.Ioo (M - 480) M := ⟨h.1, hm⟩
          have h2 : η ∉ Set.Ici M := not_le.mpr hm
          simpa [Set.indicator_of_mem h1, Set.indicator_of_notMem h2] using hfl
        · have h1 : η ∉ Set.Ioo (M - 480) M := fun h' => hm h'.2
          have h2 : η ∈ Set.Ici M := le_of_not_gt hm
          simpa [Set.indicator_of_notMem h1, Set.indicator_of_mem h2] using hfl
      · rw [Set.indicator_of_notMem h]
        exact add_nonneg (Set.indicator_nonneg (fun r _ => (stdPhi_pos r).le) η)
          (Set.indicator_nonneg (fun r _ => (stdPhi_pos r).le) η)
    have hmid : ∫ η in Set.Ioo (M - 480) M, stdPhi η ≤
        480 * stdPhi M * Real.exp (480 * M) := by
      have hsh : stdPhi (M - 480) ≤ stdPhi M * Real.exp (480 * M) := by
        have := stdPhi_shift M (-480)
        rw [show M + (-480) = M - 480 by ring] at this
        rw [this]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (stdPhi_pos M).le
      calc (∫ η in Set.Ioo (M - 480) M, stdPhi η)
          ≤ ∫ _η in Set.Ioo (M - 480) M, stdPhi (M - 480) :=
            setIntegral_mono_on hphi_int.integrableOn
              (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo
              fun η hη => stdPhi_anti_nonneg (by linarith) hη.1.le
        _ = 480 * stdPhi (M - 480) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo,
              show M - (M - 480) = 480 by ring, max_eq_left (by norm_num)]
        _ ≤ 480 * (stdPhi M * Real.exp (480 * M)) :=
            mul_le_mul_of_nonneg_left hsh (by norm_num)
        _ = 480 * stdPhi M * Real.exp (480 * M) := by ring
    have hp_pos : 0 < pTail M := pTail_pos M
    have he1 : (1 : ℝ) ≤ Real.exp (480 * M) := Real.one_le_exp (by linarith)
    have he14 : (1 : ℝ) ≤ Real.exp 144000 := Real.one_le_exp (by norm_num)
    calc (∫ η in Set.Ioo (M - 480) (M + 240), f η)
        ≤ 480 * (5 * M * pTail M) * Real.exp (480 * M) + 1 * pTail M * Real.exp (480 * M) := by
          have h1 : 480 * stdPhi M * Real.exp (480 * M) ≤
              480 * (5 * M * pTail M) * Real.exp (480 * M) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmills (by norm_num))
              (Real.exp_pos _).le
          have h2 : pTail M ≤ 1 * pTail M * Real.exp (480 * M) := by
            rw [one_mul]; exact le_mul_of_one_le_right hp_pos.le he1
          linarith
      _ = (2400 * M + 1) * pTail M * Real.exp (480 * M) := by ring
      _ ≤ KM * pTail M * Real.exp (480 * M) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hp_pos.le)
            (Real.exp_pos _).le
          simp only [KM]; nlinarith
  have hreg2_B : ∫ η in Set.Ioo (M - 480) (M + 240), f η ≤
      KM * pTail M * (B * Real.exp (-240 * M)) := by
    have hpt : ∀ η ∈ Set.Ioo (M - 480) (M + 240),
        f η ≤ B * stdPhi M * Real.exp 144000 * Real.exp (-240 * M) := by
      intro η hη
      have hps : psiM M B η ≤ B * (stdPhi M / stdPhi (η - 240)) := by
        simp only [psiM, if_neg (not_le.mpr hη.1), if_pos hη.2]
        exact min_le_right _ _
      have hrat : stdPhi η / stdPhi (η - 240) ≤ Real.exp 144000 * Real.exp (-240 * M) := by
        have hsh := stdPhi_shift (η - 240) 240
        rw [show η - 240 + 240 = η by ring] at hsh
        rw [hsh, mul_div_cancel_left₀ _ (stdPhi_pos _).ne', ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [hη.1])
      calc stdPhi η * psiM M B η
          ≤ stdPhi η * (B * (stdPhi M / stdPhi (η - 240))) :=
            mul_le_mul_of_nonneg_left hps (stdPhi_pos η).le
        _ = B * stdPhi M * (stdPhi η / stdPhi (η - 240)) := by ring
        _ ≤ B * stdPhi M * (Real.exp 144000 * Real.exp (-240 * M)) :=
            mul_le_mul_of_nonneg_left hrat (mul_nonneg (zero_le_one.trans hB) (stdPhi_pos M).le)
        _ = B * stdPhi M * Real.exp 144000 * Real.exp (-240 * M) := by ring
    calc (∫ η in Set.Ioo (M - 480) (M + 240), f η)
        ≤ ∫ _η in Set.Ioo (M - 480) (M + 240),
            B * stdPhi M * Real.exp 144000 * Real.exp (-240 * M) :=
          setIntegral_mono_on hf_int.integrableOn
            (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo hpt
      _ = 720 * (B * stdPhi M * Real.exp 144000 * Real.exp (-240 * M)) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo,
            show M + 240 - (M - 480) = 720 by ring, max_eq_left (by norm_num)]
      _ ≤ 720 * (B * (5 * M * pTail M) * Real.exp 144000 * Real.exp (-240 * M)) := by
          gcongr
      _ = KM * pTail M * (B * Real.exp (-240 * M)) := by simp only [KM]; ring
  have hp_pos : 0 < pTail M := pTail_pos M
  have hreg2 : ∫ η in Set.Ioo (M - 480) (M + 240), f η ≤
      KM * Real.exp (-60 * M) * B ^ ((3 : ℝ) / 4) * pTail M := by
    have hmin : ∫ η in Set.Ioo (M - 480) (M + 240), f η ≤
        KM * pTail M * min (B * Real.exp (-240 * M)) (Real.exp (480 * M)) := by
      rw [mul_min_of_nonneg _ _ (by positivity)]
      exact le_min hreg2_B hreg2_A
    refine hmin.trans ?_
    calc KM * pTail M * min (B * Real.exp (-240 * M)) (Real.exp (480 * M))
        ≤ KM * pTail M *
            ((B * Real.exp (-240 * M)) ^ ((3 : ℝ) / 4) *
              (Real.exp (480 * M)) ^ ((1 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left
            (min_le_rpow_three_quarters (by positivity) (Real.exp_pos _)) (by positivity)
      _ = KM * Real.exp (-60 * M) * B ^ ((3 : ℝ) / 4) * pTail M := by
          rw [Real.mul_rpow hBpos.le (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_mul]
          have : B ^ ((3 : ℝ) / 4) * Real.exp (-240 * M * (3 / 4)) *
              Real.exp (480 * M * (1 / 4)) =
              B ^ ((3 : ℝ) / 4) * (Real.exp (-240 * M * (3 / 4)) *
                Real.exp (480 * M * (1 / 4))) := by ring
          rw [this, ← Real.exp_add]
          have hex : -240 * M * (3 / 4) + 480 * M * (1 / 4) = -60 * M := by ring
          rw [hex]; ring
  calc (∫ η in Set.Ioo (M - 480) (M + 240), f η) + (∫ η in Set.Ici (M + 240), f η)
      ≤ KM * Real.exp (-60 * M) * B ^ ((3 : ℝ) / 4) * pTail M +
          Real.exp (-240 * M) * pTail M := add_le_add hreg2 hreg3
    _ = (Real.exp (-240 * M) + KM * Real.exp (-60 * M) * B ^ ((3 : ℝ) / 4)) * pTail M := by ring

lemma exists_threshold_half {μ : Measure Paths} (hμ : IsWienerLaw μ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (N : ℕ) (hN : 1 ≤ N) (j : Fin N),
      ∫ x : Paths,
        μ.real {y : Paths | y ∈ Metric.ball x (rN N) ∧ M ≤ Zj N hN j y} /
          μ.real (Metric.ball x (rN N)) ∂μ ≤ (1 / 2 : ℝ) * pTail M := by
  have := hμ.1
  have := bridgeLaw_isProb hμ
  have hintB := (bufBound_spec_and_integrable hμ).2
  have hintG := (gamma1_ae_pos_and_integrable hμ).2
  let IB : ℝ := ∫ X : Paths, (bufBound μ X) ^ ((3 : ℝ) / 4) ∂μ
  let IG : ℝ := ∫ g : Paths, (gamma1 μ g)⁻¹ ^ ((3 : ℝ) / 4) ∂(bridgeLaw μ)
  have hIB_nn : 0 ≤ IB := integral_nonneg fun X =>
    Real.rpow_nonneg (zero_le_one.trans (one_le_bufBound μ X)) _
  have hIG_nn : 0 ≤ IG := integral_nonneg fun g =>
    Real.rpow_nonneg (inv_nonneg.mpr measureReal_nonneg) _
  let Cstar : ℝ := IB * IB * IG
  have hCstar_nn : 0 ≤ Cstar := by positivity
  let M : ℝ := max 3000 (1 + Real.log (1 + 14400 * Real.exp 144000 * Cstar))
  have hM1440 : 1440 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hcoef : Real.exp (-240 * M) +
      3600 * Real.exp 144000 * M * Real.exp (-60 * M) * Cstar ≤ 1 / 2 := by
    have hM3000 : (3000 : ℝ) ≤ M := le_max_left _ _
    have h1 : Real.exp (-240 * M) ≤ 1 / 4 := by
      have he2 : (4 : ℝ) ≤ Real.exp 2 := by
        have := Real.add_one_le_exp (1 : ℝ)
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 : ℝ)]
      have : Real.exp (-240 * M) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
      refine this.trans ?_
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) he2
    have h2 : 3600 * Real.exp 144000 * M * Real.exp (-60 * M) * Cstar ≤ 1 / 4 := by
      have hM_exp : M ≤ Real.exp M := by linarith [Real.add_one_le_exp M]
      have hlog : Real.log (1 + 14400 * Real.exp 144000 * Cstar) ≤ M := by
        linarith [le_max_right (3000 : ℝ) (1 + Real.log (1 + 14400 * Real.exp 144000 * Cstar))]
      have hexpM : 4 * (3600 * Real.exp 144000 * Cstar) ≤ Real.exp M := by
        calc 4 * (3600 * Real.exp 144000 * Cstar)
            ≤ 1 + 14400 * Real.exp 144000 * Cstar := by linarith
          _ = Real.exp (Real.log (1 + 14400 * Real.exp 144000 * Cstar)) :=
              (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp M := Real.exp_le_exp.mpr hlog
      have h59 : M * Real.exp (-60 * M) ≤ (Real.exp M)⁻¹ := by
        calc M * Real.exp (-60 * M) ≤ Real.exp M * Real.exp (-60 * M) :=
              mul_le_mul_of_nonneg_right hM_exp (Real.exp_pos _).le
          _ = Real.exp (-59 * M) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-M) := Real.exp_le_exp.mpr (by linarith)
          _ = (Real.exp M)⁻¹ := Real.exp_neg M
      calc 3600 * Real.exp 144000 * M * Real.exp (-60 * M) * Cstar
          = (3600 * Real.exp 144000 * Cstar) * (M * Real.exp (-60 * M)) := by ring
        _ ≤ (3600 * Real.exp 144000 * Cstar) * (Real.exp M)⁻¹ :=
            mul_le_mul_of_nonneg_left h59 (by positivity)
        _ ≤ ((1 / 4 : ℝ) * Real.exp M) * (Real.exp M)⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 1 / 4 := by rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos M).ne', mul_one]
    linarith
  refine ⟨M, by linarith, fun N hN j => ?_⟩
  let m : ℕ := 3 * N
  have hm : 0 < m := by omega
  let g := unifGrid m hm
  let i₀ : Fin m := ⟨3 * j.val, by omega⟩
  let i₁ : Fin m := ⟨3 * j.val + 1, by omega⟩
  let i₂ : Fin m := ⟨3 * j.val + 2, by omega⟩
  have hi01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
  have hi02 : i₀ ≠ i₂ := Fin.ne_of_val_ne (by simp [i₀, i₂])
  have hi12 : i₁ ≠ i₂ := Fin.ne_of_val_ne (by simp [i₁, i₂])
  let Bx : Paths → ℝ := fun x =>
    bufBound μ (gridBlock g x i₀) * bufBound μ (negRevPath (gridBlock g x i₂)) *
      (gamma1 μ (gridBridge g x i₁))⁻¹
  have hae := ball_ratio_le_psiM_ae hμ hM1440 hN j
  have hBxm : Measurable Bx :=
    (((measurable_bufBound μ).comp (measurable_toPaths fun u =>
        measurable_const.mul ((measurable_paths_eval _).sub (measurable_paths_eval _)))).mul
      ((measurable_bufBound μ).comp (measurable_negRevPath.comp (measurable_toPaths fun u =>
        measurable_const.mul ((measurable_paths_eval _).sub (measurable_paths_eval _)))))).mul
      ((measurable_gamma1 hμ).comp (measurable_toPaths fun u =>
        measurable_const.mul ((measurable_paths_eval _).sub
          ((measurable_const.mul (measurable_paths_eval _)).add
            (measurable_const.mul (measurable_paths_eval _)))))).inv
  have hZm : Measurable (Zj N hN j) :=
    measurable_const.mul ((measurable_paths_eval _).sub (measurable_paths_eval _))
  have hpsim : Measurable (fun x : Paths => psiM M (Bx x) (Zj N hN j x)) :=
    (measurable_psiM M).comp (hBxm.prodMk hZm)
  have hpsi_int : Integrable (fun x : Paths => psiM M (Bx x) (Zj N hN j x)) μ :=
    Integrable.of_bound hpsim.aestronglyMeasurable 1 (ae_of_all _ fun x => by
      have hB0 : 0 ≤ Bx x := mul_nonneg (mul_nonneg
        (zero_le_one.trans (one_le_bufBound μ _))
        (zero_le_one.trans (one_le_bufBound μ _))) (inv_nonneg.mpr measureReal_nonneg)
      rw [Real.norm_of_nonneg (psiM_nonneg M hB0 _)]
      exact psiM_le_one M _ _)
  have hstep1 : (∫ x : Paths,
      μ.real {y : Paths | y ∈ Metric.ball x (rN N) ∧ M ≤ Zj N hN j y} /
        μ.real (Metric.ball x (rN N)) ∂μ) ≤
      ∫ x : Paths, psiM M (Bx x) (Zj N hN j x) ∂μ :=
    integral_mono_of_nonneg (ae_of_all _ fun x => div_nonneg measureReal_nonneg measureReal_nonneg)
      hpsi_int hae
  let quad : Paths → (Paths × Paths × Paths) × ℝ := fun x =>
    ((gridBlock g x i₀, negRevPath (gridBlock g x i₂), gridBridge g x i₁), Zj N hN j x)
  let ν3 : Measure (Paths × Paths × Paths) := μ.prod (μ.prod (bridgeLaw μ))
  have hquad_map : μ.map quad = ν3.prod (gaussianReal 0 1) := by
    have hlaw := wiener_grid_hasLaw hμ g
    let ext6 : (Fin m → ℝ) × (Fin m → Paths) → ((ℝ × Paths) × (ℝ × Paths) × Paths) × ℝ :=
      fun p => (((p.1 i₀, p.2 i₀), (p.1 i₂, p.2 i₂), p.2 i₁), p.1 i₁)
    let build4 : ((ℝ × Paths) × (ℝ × Paths) × Paths) × ℝ → (Paths × Paths × Paths) × ℝ :=
      fun q => ((blockFromIncBridge q.1.1, negRevPath (blockFromIncBridge q.1.2.1), q.1.2.2), q.2)
    have hq_eq : quad = build4 ∘ ext6 ∘ (fun x : Paths => (gridInc g x, gridBridge g x)) := by
      ext x : 1
      simp only [quad, build4, ext6, Function.comp_apply,
        ← gridBlock_eq_fromIncBridge g x i₀, ← gridBlock_eq_fromIncBridge g x i₂]
      rfl
    have hext_m : Measurable ext6 :=
      (((((measurable_pi_apply i₀).comp measurable_fst).prodMk
          ((measurable_pi_apply i₀).comp measurable_snd)).prodMk
        ((((measurable_pi_apply i₂).comp measurable_fst).prodMk
            ((measurable_pi_apply i₂).comp measurable_snd)).prodMk
          ((measurable_pi_apply i₁).comp measurable_snd))).prodMk
        ((measurable_pi_apply i₁).comp measurable_fst))
    have hbuild_m : Measurable build4 :=
      (((measurable_blockFromIncBridge.comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_negRevPath.comp (measurable_blockFromIncBridge.comp
            (measurable_fst.comp (measurable_snd.comp measurable_fst)))).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_fst)))).prodMk measurable_snd)
    have hgb_pair : Measurable (fun x : Paths => (gridInc g x, gridBridge g x)) :=
      (measurable_pi_lambda _ fun i =>
        measurable_const.mul ((measurable_paths_eval _).sub (measurable_paths_eval _))).prodMk
      (measurable_pi_lambda _ fun i => measurable_toPaths fun u =>
        measurable_const.mul ((measurable_paths_eval _).sub
          ((measurable_const.mul (measurable_paths_eval _)).add
            (measurable_const.mul (measurable_paths_eval _)))))
    rw [hq_eq, ← Function.comp_assoc,
      ← Measure.map_map (hbuild_m.comp hext_m) hgb_pair, hlaw.map_eq,
      ← Measure.map_map hbuild_m hext_m]
    let γ1 := gaussianReal 0 1
    let β := bridgeLaw μ
    have hind_γ : iIndepFun (fun (i : Fin m) (ξ : Fin m → ℝ) => ξ i)
        (Measure.pi fun _ : Fin m => γ1) := iIndepFun_pi fun _ => aemeasurable_id
    have hind_β : iIndepFun (fun (i : Fin m) (b : Fin m → Paths) => b i)
        (Measure.pi fun _ : Fin m => β) := iIndepFun_pi fun _ => aemeasurable_id
    let f3 : Fin 3 ↪ Fin m :=
      ⟨fun k => match k with | ⟨0, _⟩ => i₀ | ⟨1, _⟩ => i₁ | ⟨2, _⟩ => i₂,
        fun a b hab => by
          fin_cases a <;> fin_cases b
          · rfl
          · exact absurd hab hi01
          · exact absurd hab hi02
          · exact absurd hab.symm hi01
          · rfl
          · exact absurd hab hi12
          · exact absurd hab.symm hi02
          · exact absurd hab.symm hi12
          · rfl⟩
    have hmap_γ3 : (Measure.pi fun _ : Fin m => γ1).map (fun ξ => (ξ i₀, ξ i₂, ξ i₁)) =
        γ1.prod (γ1.prod γ1) := by
      have hi3 : iIndepFun (fun (k : Fin 3) (ξ : Fin m → ℝ) => ξ (f3 k))
          (Measure.pi fun _ : Fin m => γ1) := hind_γ.precomp f3.injective
      have hmp3 : (Measure.pi fun _ : Fin m => γ1).map (fun ξ (k : Fin 3) => ξ (f3 k)) =
          Measure.pi fun _ : Fin 3 => γ1 := by
        rw [(iIndepFun_iff_map_fun_eq_pi_map fun k =>
          (measurable_pi_apply (f3 k)).aemeasurable).mp hi3]
        congr 1; funext k
        exact (measurePreserving_eval (fun _ : Fin m => γ1) (f3 k)).map_eq
      let shuf : (Fin 3 → ℝ) → ℝ × ℝ × ℝ := fun v => (v 0, v 2, v 1)
      have hsh_m : Measurable shuf :=
        (measurable_pi_apply 0).prodMk ((measurable_pi_apply 2).prodMk (measurable_pi_apply 1))
      have hcomp : (fun ξ : Fin m → ℝ => (ξ i₀, ξ i₂, ξ i₁)) =
          shuf ∘ (fun ξ (k : Fin 3) => ξ (f3 k)) := rfl
      rw [hcomp, ← Measure.map_map hsh_m (measurable_pi_lambda _ fun k =>
        measurable_pi_apply (f3 k)), hmp3]
      symm; refine Measure.ext_prod₃ fun {A B C} hA hB hC => ?_
      rw [Measure.map_apply hsh_m (hA.prod (hB.prod hC))]
      have hpre : shuf ⁻¹' (A ×ˢ B ×ˢ C) =
          (Set.univ : Set (Fin 3)).pi (![A, C, B]) := by
        ext v; simp only [shuf, Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi,
          Fin.forall_fin_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
          IsEmpty.forall_iff, and_true]; tauto
      rw [hpre, Measure.pi_pi, Fin.prod_univ_three, Measure.prod_prod, Measure.prod_prod]
      have hv2 : (![A, C, B] : Fin 3 → _) 2 = B := rfl
      rw [hv2]; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; ac_rfl
    have hmap_β3 : (Measure.pi fun _ : Fin m => β).map (fun b => (b i₀, b i₂, b i₁)) =
        β.prod (β.prod β) := by
      have hi3 : iIndepFun (fun (k : Fin 3) (b : Fin m → Paths) => b (f3 k))
          (Measure.pi fun _ : Fin m => β) := hind_β.precomp f3.injective
      have hmp3 : (Measure.pi fun _ : Fin m => β).map (fun b (k : Fin 3) => b (f3 k)) =
          Measure.pi fun _ : Fin 3 => β := by
        rw [(iIndepFun_iff_map_fun_eq_pi_map fun k =>
          (measurable_pi_apply (f3 k)).aemeasurable).mp hi3]
        congr 1; funext k
        exact (measurePreserving_eval (fun _ : Fin m => β) (f3 k)).map_eq
      let shuf : (Fin 3 → Paths) → Paths × Paths × Paths := fun v => (v 0, v 2, v 1)
      have hsh_m : Measurable shuf :=
        (measurable_pi_apply 0).prodMk ((measurable_pi_apply 2).prodMk (measurable_pi_apply 1))
      have hcomp : (fun b : Fin m → Paths => (b i₀, b i₂, b i₁)) =
          shuf ∘ (fun b (k : Fin 3) => b (f3 k)) := rfl
      rw [hcomp, ← Measure.map_map hsh_m (measurable_pi_lambda _ fun k =>
        measurable_pi_apply (f3 k)), hmp3]
      symm; refine Measure.ext_prod₃ fun {A B C} hA hB hC => ?_
      rw [Measure.map_apply hsh_m (hA.prod (hB.prod hC))]
      have hpre : shuf ⁻¹' (A ×ˢ B ×ˢ C) =
          (Set.univ : Set (Fin 3)).pi (![A, C, B]) := by
        ext v; simp only [shuf, Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi,
          Fin.forall_fin_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
          IsEmpty.forall_iff, and_true]; tauto
      rw [hpre, Measure.pi_pi, Fin.prod_univ_three, Measure.prod_prod, Measure.prod_prod]
      have hv2 : (![A, C, B] : Fin 3 → _) 2 = B := rfl
      rw [hv2]; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; ac_rfl
    let rearr : (ℝ × ℝ × ℝ) × (Paths × Paths × Paths) →
        ((ℝ × Paths) × (ℝ × Paths) × Paths) × ℝ :=
      fun p => (((p.1.1, p.2.1), (p.1.2.1, p.2.2.1), p.2.2.2), p.1.2.2)
    have hrm : Measurable rearr := by fun_prop
    have hext_eq : ext6 = rearr ∘
        Prod.map (fun ξ : Fin m → ℝ => (ξ i₀, ξ i₂, ξ i₁))
          (fun b : Fin m → Paths => (b i₀, b i₂, b i₁)) := rfl
    have hrearr_map : ((γ1.prod (γ1.prod γ1)).prod (β.prod (β.prod β))).map rearr =
        (((γ1.prod β).prod ((γ1.prod β).prod β)).prod γ1) := by
      let eR : (ℝ × ℝ × ℝ) × (Paths × Paths × Paths) ≃ᵐ
        ((ℝ × Paths) × (ℝ × Paths) × Paths) × ℝ :=
      { toFun := rearr
        invFun := fun q => ((q.1.1.1, q.1.2.1.1, q.2), (q.1.1.2, q.1.2.1.2, q.1.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        measurable_toFun := hrm
        measurable_invFun := by
          refine ((Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)).prodMk
            (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)))
          · exact measurable_fst.comp (measurable_fst.comp measurable_fst)
          · exact measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
          · exact measurable_snd
          · exact measurable_snd.comp (measurable_fst.comp measurable_fst)
          · exact measurable_snd.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
          · exact measurable_snd.comp (measurable_snd.comp measurable_fst) }
      have hsym : (((γ1.prod β).prod ((γ1.prod β).prod β)).prod γ1).map eR.symm =
          (γ1.prod (γ1.prod γ1)).prod (β.prod (β.prod β)) := by
        let lhsM := (((γ1.prod β).prod ((γ1.prod β).prod β)).prod γ1).map eR.symm
        have hrect : ∀ (A0 A2 A1 : Set ℝ) (B0 B2 B1 : Set Paths),
            MeasurableSet A0 → MeasurableSet A2 → MeasurableSet A1 →
            MeasurableSet B0 → MeasurableSet B2 → MeasurableSet B1 →
            lhsM ((A0 ×ˢ (A2 ×ˢ A1)) ×ˢ (B0 ×ˢ (B2 ×ˢ B1))) =
              (γ1.prod (γ1.prod γ1)) (A0 ×ˢ (A2 ×ˢ A1)) *
                (β.prod (β.prod β)) (B0 ×ˢ (B2 ×ˢ B1)) := by
          intro A0 A2 A1 B0 B2 B1 hA0 hA2 hA1 hB0 hB2 hB1
          rw [Measure.map_apply eR.symm.measurable
            ((hA0.prod (hA2.prod hA1)).prod (hB0.prod (hB2.prod hB1)))]
          have hpre : eR.symm ⁻¹' ((A0 ×ˢ (A2 ×ˢ A1)) ×ˢ (B0 ×ˢ (B2 ×ˢ B1))) =
              (((A0 ×ˢ B0) ×ˢ ((A2 ×ˢ B2) ×ˢ B1)) ×ˢ A1) := by
            ext q; simp [eR, Set.mem_prod]; tauto
          rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
            Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
            Measure.prod_prod]
          ac_rfl
        symm
        refine Measure.prod_eq fun S T hS hT => ?_
        have hfixT : ∀ (B0 B2 B1 : Set Paths),
            MeasurableSet B0 → MeasurableSet B2 → MeasurableSet B1 →
            lhsM (S ×ˢ (B0 ×ˢ (B2 ×ˢ B1))) =
              (γ1.prod (γ1.prod γ1)) S * (β.prod (β.prod β)) (B0 ×ˢ (B2 ×ˢ B1)) := by
          intro B0 B2 B1 hB0 hB2 hB1
          let m1 : Measure (ℝ × ℝ × ℝ) :=
            (lhsM.restrict (Set.univ ×ˢ (B0 ×ˢ (B2 ×ˢ B1)))).map Prod.fst
          let m2 : Measure (ℝ × ℝ × ℝ) :=
            ((β.prod (β.prod β)) (B0 ×ˢ (B2 ×ˢ B1))) • (γ1.prod (γ1.prod γ1))
          have : IsFiniteMeasure m2 := ⟨by
            dsimp only [m2]; rw [Measure.smul_apply, smul_eq_mul]
            exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)⟩
          have hm12 : m1 = m2 := by
            symm
            refine Measure.ext_prod₃ fun {A0 A2 A1} hA0 hA2 hA1 => ?_
            simp only [m1, m2, Measure.smul_apply, smul_eq_mul,
              Measure.map_apply measurable_fst (hA0.prod (hA2.prod hA1)),
              Measure.restrict_apply (measurable_fst (hA0.prod (hA2.prod hA1)))]
            have hset : Prod.fst ⁻¹' (A0 ×ˢ (A2 ×ˢ A1)) ∩ Set.univ ×ˢ (B0 ×ˢ (B2 ×ˢ B1)) =
                (A0 ×ˢ (A2 ×ˢ A1)) ×ˢ (B0 ×ˢ (B2 ×ˢ B1)) := by ext p; simp [Set.mem_prod]
            rw [hset, hrect A0 A2 A1 B0 B2 B1 hA0 hA2 hA1 hB0 hB2 hB1]
            ac_rfl
          have hS12 := congrArg (fun ν : Measure (ℝ × ℝ × ℝ) => ν S) hm12
          simp only [m1, m2, Measure.smul_apply, smul_eq_mul,
            Measure.map_apply measurable_fst hS, Measure.restrict_apply (measurable_fst hS)] at hS12
          have hset : Prod.fst ⁻¹' S ∩ Set.univ ×ˢ (B0 ×ˢ (B2 ×ˢ B1)) =
              S ×ˢ (B0 ×ˢ (B2 ×ˢ B1)) := by ext p; simp [Set.mem_prod]
          rw [hset] at hS12; rw [hS12, mul_comm]
        let n1 : Measure (Paths × Paths × Paths) := (lhsM.restrict (S ×ˢ Set.univ)).map Prod.snd
        let n2 : Measure (Paths × Paths × Paths) :=
          ((γ1.prod (γ1.prod γ1)) S) • (β.prod (β.prod β))
        have : IsFiniteMeasure n2 := ⟨by
          dsimp only [n2]; rw [Measure.smul_apply, smul_eq_mul]
          exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)⟩
        have hn12 : n1 = n2 := by
          symm
          refine Measure.ext_prod₃ fun {B0 B2 B1} hB0 hB2 hB1 => ?_
          simp only [n1, n2, Measure.smul_apply, smul_eq_mul,
            Measure.map_apply measurable_snd (hB0.prod (hB2.prod hB1)),
            Measure.restrict_apply (measurable_snd (hB0.prod (hB2.prod hB1)))]
          have hset : Prod.snd ⁻¹' (B0 ×ˢ (B2 ×ˢ B1)) ∩ S ×ˢ Set.univ =
              S ×ˢ (B0 ×ˢ (B2 ×ˢ B1)) := by ext p; simp [Set.mem_prod, and_comm]
          rw [hset, hfixT B0 B2 B1 hB0 hB2 hB1]
        have hT12 := congrArg (fun ν : Measure (Paths × Paths × Paths) => ν T) hn12
        simp only [n1, n2, Measure.smul_apply, smul_eq_mul,
          Measure.map_apply measurable_snd hT, Measure.restrict_apply (measurable_snd hT)] at hT12
        have hset : Prod.snd ⁻¹' T ∩ S ×ˢ Set.univ = S ×ˢ T := by
          ext p; simp [Set.mem_prod, and_comm]
        rw [hset] at hT12; exact hT12
      calc ((γ1.prod (γ1.prod γ1)).prod (β.prod (β.prod β))).map rearr
          = ((((γ1.prod β).prod ((γ1.prod β).prod β)).prod γ1).map eR.symm).map eR := by
            rw [← hsym]; rfl
        _ = ((γ1.prod β).prod ((γ1.prod β).prod β)).prod γ1 := by
            rw [Measure.map_map eR.measurable eR.symm.measurable]
            have hid : (eR : _ → _) ∘ (eR.symm : _ → _) = id := funext eR.right_inv
            rw [hid, Measure.map_id]
    rw [hext_eq, ← Measure.map_map hrm
        (((measurable_pi_apply i₀).prodMk ((measurable_pi_apply i₂).prodMk
            (measurable_pi_apply i₁))).prodMap
          ((measurable_pi_apply i₀).prodMk ((measurable_pi_apply i₂).prodMk
            (measurable_pi_apply i₁)))),
      ← Measure.map_prod_map _ _
        ((measurable_pi_apply i₀).prodMk ((measurable_pi_apply i₂).prodMk
          (measurable_pi_apply i₁)))
        ((measurable_pi_apply i₀).prodMk ((measurable_pi_apply i₂).prodMk
          (measurable_pi_apply i₁))),
      hmap_γ3, hmap_β3, hrearr_map]
    have hsf := wiener_single_factor hμ
    have hsf_nr : (γ1.prod β).map (negRevPath ∘ blockFromIncBridge) = μ := by
      rw [← Measure.map_map measurable_negRevPath measurable_blockFromIncBridge, hsf,
        wiener_map_negRev hμ]
    have hb_eq : build4 = Prod.map
        (Prod.map blockFromIncBridge (Prod.map (negRevPath ∘ blockFromIncBridge) id)) id := rfl
    rw [hb_eq, ← Measure.map_prod_map _ _
        (measurable_blockFromIncBridge.prodMap
          ((measurable_negRevPath.comp measurable_blockFromIncBridge).prodMap
            measurable_id)) measurable_id,
      Measure.map_id,
      ← Measure.map_prod_map _ _ measurable_blockFromIncBridge
        ((measurable_negRevPath.comp measurable_blockFromIncBridge).prodMap
          measurable_id),
      ← Measure.map_prod_map _ _ (measurable_negRevPath.comp
        measurable_blockFromIncBridge) measurable_id,
      Measure.map_id, hsf, hsf_nr]
  let B3 : Paths × Paths × Paths → ℝ := fun t =>
    bufBound μ t.1 * bufBound μ t.2.1 * (gamma1 μ t.2.2)⁻¹
  have hB3m : Measurable B3 :=
    (((measurable_bufBound μ).comp measurable_fst).mul
      ((measurable_bufBound μ).comp (measurable_fst.comp measurable_snd))).mul
      ((measurable_gamma1 hμ).comp (measurable_snd.comp measurable_snd)).inv
  have hquad_m : Measurable quad :=
    (((measurable_toPaths fun u =>
        measurable_const.mul ((measurable_paths_eval _).sub (measurable_paths_eval _))).prodMk
      ((measurable_negRevPath.comp (measurable_toPaths fun u =>
          measurable_const.mul ((measurable_paths_eval _).sub (measurable_paths_eval _)))).prodMk
        (measurable_toPaths fun u => measurable_const.mul ((measurable_paths_eval _).sub
          ((measurable_const.mul (measurable_paths_eval _)).add
            (measurable_const.mul (measurable_paths_eval _))))))).prodMk hZm)
  have hpsi_rewrite : (∫ x : Paths, psiM M (Bx x) (Zj N hN j x) ∂μ) =
      ∫ t : Paths × Paths × Paths, (∫ η : ℝ, psiM M (B3 t) η ∂(gaussianReal 0 1)) ∂ν3 := by
    let F : (Paths × Paths × Paths) × ℝ → ℝ := fun q => psiM M (B3 q.1) q.2
    have hFm : Measurable F :=
      (measurable_psiM M).comp ((hB3m.comp measurable_fst).prodMk measurable_snd)
    have hFint : Integrable F (ν3.prod (gaussianReal 0 1)) :=
      Integrable.of_bound hFm.aestronglyMeasurable 1 (ae_of_all _ fun q => by
        have h0 : 0 ≤ B3 q.1 := mul_nonneg (mul_nonneg
          (zero_le_one.trans (one_le_bufBound μ _))
          (zero_le_one.trans (one_le_bufBound μ _))) (inv_nonneg.mpr measureReal_nonneg)
        rw [Real.norm_of_nonneg (psiM_nonneg M h0 _)]
        exact psiM_le_one M _ _)
    have : (∫ x : Paths, psiM M (Bx x) (Zj N hN j x) ∂μ) =
        ∫ q, F q ∂(μ.map quad) :=
      (integral_map hquad_m.aemeasurable hFm.aestronglyMeasurable).symm
    rw [this, hquad_map, integral_prod _ hFint]
  have h1le_B3 : ∀ᵐ t ∂ν3, 1 ≤ B3 t := by
    have hg1 : ∀ᵐ g' ∂(bridgeLaw μ), 1 ≤ (gamma1 μ g')⁻¹ := by
      filter_upwards [(gamma1_ae_pos_and_integrable hμ).1] with g' hg'
      exact one_le_inv_iff₀.mpr ⟨hg', measureReal_le_one⟩
    have h2 : ∀ᵐ p : Paths × Paths ∂(μ.prod (bridgeLaw μ)), 1 ≤ (gamma1 μ p.2)⁻¹ :=
      Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hg1
    have h3 : ∀ᵐ t : Paths × Paths × Paths ∂ν3, 1 ≤ (gamma1 μ t.2.2)⁻¹ :=
      Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually h2
    filter_upwards [h3] with t ht
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_bufBound μ t.1) (one_le_bufBound μ t.2.1)) ht
  have hB3_int : Integrable (fun t : Paths × Paths × Paths => (B3 t) ^ ((3 : ℝ) / 4)) ν3 ∧
      (∫ t : Paths × Paths × Paths, (B3 t) ^ ((3 : ℝ) / 4) ∂ν3) = Cstar := by
    have hfac : ∀ t : Paths × Paths × Paths, (B3 t) ^ ((3 : ℝ) / 4) =
        (bufBound μ t.1) ^ ((3 : ℝ) / 4) *
          ((bufBound μ t.2.1) ^ ((3 : ℝ) / 4) * (gamma1 μ t.2.2)⁻¹ ^ ((3 : ℝ) / 4)) := by
      intro t
      simp only [B3]
      have hb1 : 0 ≤ bufBound μ t.1 := zero_le_one.trans (one_le_bufBound μ t.1)
      have hb2 : 0 ≤ bufBound μ t.2.1 := zero_le_one.trans (one_le_bufBound μ t.2.1)
      have hg3 : 0 ≤ (gamma1 μ t.2.2)⁻¹ := inv_nonneg.mpr measureReal_nonneg
      rw [mul_assoc, Real.mul_rpow hb1 (mul_nonneg hb2 hg3), Real.mul_rpow hb2 hg3]
    simp_rw [hfac]
    have hi23 : Integrable (fun p : Paths × Paths =>
        (bufBound μ p.1) ^ ((3 : ℝ) / 4) * (gamma1 μ p.2)⁻¹ ^ ((3 : ℝ) / 4))
        (μ.prod (bridgeLaw μ)) := hintB.mul_prod hintG
    refine ⟨hintB.mul_prod hi23, ?_⟩
    have hp1 := integral_prod_mul (μ := μ) (ν := μ.prod (bridgeLaw μ))
      (fun x : Paths => (bufBound μ x) ^ ((3 : ℝ) / 4))
      (fun p : Paths × Paths =>
        (bufBound μ p.1) ^ ((3 : ℝ) / 4) * (gamma1 μ p.2)⁻¹ ^ ((3 : ℝ) / 4))
    have hp2 := integral_prod_mul (μ := μ) (ν := bridgeLaw μ)
      (fun x : Paths => (bufBound μ x) ^ ((3 : ℝ) / 4))
      (fun g' : Paths => (gamma1 μ g')⁻¹ ^ ((3 : ℝ) / 4))
    change (∫ t, _ ∂(μ.prod (μ.prod (bridgeLaw μ)))) = Cstar
    rw [hp1, hp2]
    simp only [Cstar, IB, IG]; ring
  let KM : ℝ := 3600 * Real.exp 144000 * M
  have hstep2 : (∫ t : Paths × Paths × Paths,
      (∫ η : ℝ, psiM M (B3 t) η ∂(gaussianReal 0 1)) ∂ν3) ≤
      (Real.exp (-240 * M) + KM * Real.exp (-60 * M) * Cstar) * pTail M := by
    have hrhs_int : Integrable (fun t : Paths × Paths × Paths =>
        (Real.exp (-240 * M) + KM * Real.exp (-60 * M) * (B3 t) ^ ((3 : ℝ) / 4)) * pTail M) ν3 :=
      ((integrable_const _).add (hB3_int.1.const_mul _)).mul_const _
    calc (∫ t, (∫ η, psiM M (B3 t) η ∂(gaussianReal 0 1)) ∂ν3)
        ≤ ∫ t, (Real.exp (-240 * M) + KM * Real.exp (-60 * M) * (B3 t) ^ ((3 : ℝ) / 4)) *
            pTail M ∂ν3 := by
          refine integral_mono_of_nonneg (ae_of_all _ fun t => integral_nonneg fun η =>
            psiM_nonneg M (mul_nonneg (mul_nonneg
              (zero_le_one.trans (one_le_bufBound μ _))
              (zero_le_one.trans (one_le_bufBound μ _))) (inv_nonneg.mpr measureReal_nonneg)) η)
            hrhs_int ?_
          filter_upwards [h1le_B3] with t ht
          exact integral_psiM_le hM1440 ht
      _ = (Real.exp (-240 * M) + KM * Real.exp (-60 * M) * Cstar) * pTail M := by
          rw [integral_mul_const, integral_add (integrable_const _) (hB3_int.1.const_mul _),
            integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, hB3_int.2]
  refine hstep1.trans ?_
  rw [hpsi_rewrite]
  exact hstep2.trans (mul_le_mul_of_nonneg_right hcoef
    (pTail_pos M).le)

/-! ### Section 4: Chebyshev concentration, Cantor-like union, and failure of differentiation -/

def ANM (N : ℕ) (hN : 1 ≤ N) (M : ℝ) : Set Paths :=
  {y | (∑ j : Fin N, if M ≤ Zj N hN j y then (1 : ℝ) else 0) ≤
    (3 / 4 : ℝ) * pTail M * (N : ℝ)}

lemma measurableSet_ANM (N : ℕ) (hN : 1 ≤ N) (M : ℝ) : MeasurableSet (ANM N hN M) := by
  have hm : Measurable (fun y : Paths =>
      ∑ j : Fin N, if M ≤ Zj N hN j y then (1 : ℝ) else 0) :=
    Finset.univ.measurable_sum fun j _ => Measurable.ite
      ((measurable_const.mul ((measurable_paths_eval _).sub (measurable_paths_eval _)))
        measurableSet_Ici) measurable_const measurable_const
  exact hm measurableSet_Iic

lemma measureReal_ANM_le {μ : Measure Paths} (hμ : IsWienerLaw μ)
    (N : ℕ) (hN : 1 ≤ N) (M : ℝ) :
    μ.real (ANM N hN M) ≤ 16 / (pTail M * (N : ℝ)) := by
  have := hμ.1
  have := bridgeLaw_isProb hμ
  have hp : 0 < pTail M := pTail_pos M
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  let m : ℕ := 3 * N
  have hm : 0 < m := by omega
  let g := unifGrid m hm
  have hlaw := wiener_grid_hasLaw hμ g
  let emb : Fin N ↪ Fin m :=
    ⟨fun j => ⟨3 * j.val + 1, by omega⟩, fun j₁ j₂ h => Fin.ext (by
      have := Fin.val_eq_of_eq h; simp at this; omega)⟩
  have hZ_map : μ.map (fun y : Paths => fun j : Fin N => Zj N hN j y) =
      Measure.pi (fun _ : Fin N => gaussianReal 0 1) := by
    have hinc_m : Measurable (gridInc g) := measurable_pi_lambda _ fun i =>
      measurable_const.mul ((measurable_paths_eval _).sub (measurable_paths_eval _))
    have hbr_m : Measurable (gridBridge g) := measurable_pi_lambda _ fun i =>
      measurable_toPaths fun u => measurable_const.mul ((measurable_paths_eval _).sub
        ((measurable_const.mul (measurable_paths_eval _)).add
          (measurable_const.mul (measurable_paths_eval _))))
    have hmap_inc : μ.map (gridInc g) = Measure.pi (fun _ : Fin m => gaussianReal 0 1) := by
      have hf : ((Measure.pi fun _ : Fin m => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin m => bridgeLaw μ)).map Prod.fst =
          Measure.pi (fun _ : Fin m => gaussianReal 0 1) := by simp
      rw [← hlaw.map_eq, Measure.map_map measurable_fst (hinc_m.prodMk hbr_m)] at hf
      exact hf
    let sel : (Fin m → ℝ) → (Fin N → ℝ) := fun ξ j => ξ (emb j)
    have hsel_m : Measurable sel := measurable_pi_lambda _ fun j => measurable_pi_apply (emb j)
    have hcomp : (fun (y : Paths) (j : Fin N) => Zj N hN j y) = sel ∘ gridInc g := rfl
    rw [hcomp, ← Measure.map_map hsel_m hinc_m, hmap_inc]
    have hind : iIndepFun (fun (j : Fin N) (ξ : Fin m → ℝ) => ξ (emb j))
        (Measure.pi fun _ : Fin m => gaussianReal 0 1) :=
      (iIndepFun_pi (μ := fun _ : Fin m => gaussianReal 0 1)
        fun _ => aemeasurable_id).precomp emb.injective
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun j =>
      (measurable_pi_apply (emb j)).aemeasurable).mp hind]
    congr 1; funext j
    exact (measurePreserving_eval (fun _ : Fin m => gaussianReal 0 1) (emb j)).map_eq
  let γN := Measure.pi fun _ : Fin N => gaussianReal 0 1
  let v : ℝ → ℝ := fun r => (if M ≤ r then (1 : ℝ) else 0) - pTail M
  have hvm : Measurable v :=
    (Measurable.ite measurableSet_Ici measurable_const measurable_const).sub measurable_const
  have hv_bdd : ∀ r : ℝ, |v r| ≤ 1 := fun r => by
    have hp1 : pTail M ≤ 1 := measureReal_le_one
    simp only [v]; split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hv_mean : ∫ r : ℝ, v r ∂(gaussianReal 0 1) = 0 := by
    have hind : ∀ r : ℝ, (if M ≤ r then (1 : ℝ) else 0) =
        (Set.Ici M).indicator (1 : ℝ → ℝ) r := fun r => by
      by_cases h : M ≤ r <;> simp [h]
    simp_rw [v, hind]
    have hiM : Integrable ((Set.Ici M).indicator (1 : ℝ → ℝ)) (gaussianReal 0 1) :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Ici
    rw [integral_sub hiM (integrable_const _),
      integral_indicator_one measurableSet_Ici, integral_const, probReal_univ, smul_eq_mul, one_mul]
    exact sub_self _
  have hv_sq : ∫ r : ℝ, (v r) ^ 2 ∂(gaussianReal 0 1) ≤ pTail M := by
    have hexp : ∀ r : ℝ, (v r) ^ 2 =
        (1 - 2 * pTail M) * (Set.Ici M).indicator (1 : ℝ → ℝ) r + (pTail M) ^ 2 := fun r => by
      by_cases h : M ≤ r
      · simp only [v, if_pos h, Set.indicator_of_mem (Set.mem_Ici.mpr h), Pi.one_apply]; ring
      · simp only [v, if_neg h, Set.indicator_of_notMem (show r ∉ Set.Ici M from h)]; ring
    simp_rw [hexp]
    have hiM : Integrable ((Set.Ici M).indicator (1 : ℝ → ℝ)) (gaussianReal 0 1) :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Ici
    rw [integral_add (hiM.const_mul _) (integrable_const _),
      integral_const_mul, integral_indicator_one measurableSet_Ici, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
    change (1 - 2 * pTail M) * pTail M + (pTail M) ^ 2 ≤ pTail M
    nlinarith [sq_nonneg (pTail M)]
  have hvar_sum : ∫ z : Fin N → ℝ, (∑ j : Fin N, v (z j)) ^ 2 ∂γN ≤ (N : ℝ) * pTail M := by
    have hsq_exp : ∀ z : Fin N → ℝ, (∑ j : Fin N, v (z j)) ^ 2 =
        ∑ i : Fin N, ∑ j : Fin N, v (z i) * v (z j) := fun z => by
      rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    have hij_int : ∀ i j : Fin N, Integrable (fun z : Fin N → ℝ => v (z i) * v (z j)) γN :=
      fun i j => Integrable.of_bound
        (((hvm.comp (measurable_pi_apply i)).mul
          (hvm.comp (measurable_pi_apply j))).aestronglyMeasurable) 1
        (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_one₀ (hv_bdd _) (abs_nonneg _) (hv_bdd _))
    have hcross : ∀ i j : Fin N, i ≠ j →
        ∫ z : Fin N → ℝ, v (z i) * v (z j) ∂γN = 0 := by
      intro i j hij
      have hind : IndepFun (fun z : Fin N → ℝ => v (z i)) (fun z : Fin N → ℝ => v (z j)) γN :=
        ((iIndepFun_pi (μ := fun _ : Fin N => gaussianReal 0 1)
          fun _ => aemeasurable_id).indepFun hij).comp hvm hvm
      rw [hind.integral_fun_mul_eq_mul_integral
        (hvm.comp (measurable_pi_apply i)).aestronglyMeasurable
        (hvm.comp (measurable_pi_apply j)).aestronglyMeasurable]
      have hmi : ∫ z : Fin N → ℝ, v (z i) ∂γN = 0 := by
        rw [← (measurePreserving_eval (fun _ : Fin N => gaussianReal 0 1) i).map_eq] at hv_mean
        rwa [integral_map (measurable_pi_apply i).aemeasurable hvm.aestronglyMeasurable] at hv_mean
      rw [hmi, zero_mul]
    have hdiag : ∀ i : Fin N, ∫ z : Fin N → ℝ, v (z i) * v (z i) ∂γN ≤ pTail M := fun i => by
      have hmp := (measurePreserving_eval (fun _ : Fin N => gaussianReal 0 1) i).map_eq
      have : ∫ z : Fin N → ℝ, (v (z i)) ^ 2 ∂γN = ∫ r : ℝ, (v r) ^ 2 ∂(gaussianReal 0 1) := by
        rw [← hmp, integral_map (measurable_pi_apply i).aemeasurable
          (hvm.pow_const 2).aestronglyMeasurable]
      simpa only [sq] using this.trans_le hv_sq
    simp_rw [hsq_exp]
    rw [integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => hij_int i j]
    calc (∑ i : Fin N, ∫ z : Fin N → ℝ, ∑ j : Fin N, v (z i) * v (z j) ∂γN)
        = ∑ i : Fin N, ∫ z : Fin N → ℝ, v (z i) * v (z i) ∂γN := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_finsetSum _ fun j _ => hij_int i j, Finset.sum_eq_single i]
          · intro j _ hji; exact hcross i j hji.symm
          · intro h; exact absurd (Finset.mem_univ i) h
      _ ≤ ∑ _i : Fin N, pTail M := Finset.sum_le_sum fun i _ => hdiag i
      _ = (N : ℝ) * pTail M := by simp
  let S : Set (Fin N → ℝ) := {z | ((1 / 4 : ℝ) * pTail M * (N : ℝ)) ^ 2 ≤
    (∑ j : Fin N, v (z j)) ^ 2}
  have hSm : MeasurableSet S :=
    ((Finset.measurable_sum _ fun j _ => hvm.comp (measurable_pi_apply j)).pow_const 2)
      measurableSet_Ici
  have hANM_le : μ.real (ANM N hN M) ≤ γN.real S := by
    have hZm : Measurable (fun (y : Paths) (j : Fin N) => Zj N hN j y) :=
      measurable_pi_lambda _ fun j =>
        measurable_const.mul ((measurable_paths_eval _).sub (measurable_paths_eval _))
    change μ.real (ANM N hN M) ≤ (Measure.pi fun _ : Fin N => gaussianReal 0 1).real S
    rw [← hZ_map, measureReal_map_apply hZm hSm]
    refine measureReal_mono fun y (hy : _ ≤ (3 / 4 : ℝ) * pTail M * (N : ℝ)) => ?_
    change ((1 / 4 : ℝ) * pTail M * (N : ℝ)) ^ 2 ≤ (∑ j : Fin N, v (Zj N hN j y)) ^ 2
    have hsum : ∑ j : Fin N, v (Zj N hN j y) =
        (∑ j : Fin N, if M ≤ Zj N hN j y then (1 : ℝ) else 0) - (N : ℝ) * pTail M := by
      simp [v, Finset.sum_sub_distrib]
    have hneg : ∑ j : Fin N, v (Zj N hN j y) ≤ -((1 / 4 : ℝ) * pTail M * (N : ℝ)) := by linarith
    have hpos : 0 < (1 / 4 : ℝ) * pTail M * (N : ℝ) := by positivity
    nlinarith
  have hsum_int : Integrable (fun z : Fin N → ℝ => (∑ j : Fin N, v (z j)) ^ 2) γN :=
    Integrable.of_bound
      ((Finset.measurable_sum _ fun j _ => hvm.comp (measurable_pi_apply j)).pow_const
        2).aestronglyMeasurable ((N : ℝ) ^ 2)
      (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hb : |∑ j : Fin N, v (z j)| ≤ (N : ℝ) :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun j _ => hv_bdd (z j)).trans (by simp))
        exact sq_le_sq.mpr (by rwa [abs_of_pos hNpos]))
  have hcheb := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    hsum_int (((1 / 4 : ℝ) * pTail M * (N : ℝ)) ^ 2)
  have ht : 0 < ((1 / 4 : ℝ) * pTail M * (N : ℝ)) ^ 2 := by positivity
  have hS_le : γN.real S ≤ 16 / (pTail M * (N : ℝ)) := by
    have h1 : ((1 / 4 : ℝ) * pTail M * (N : ℝ)) ^ 2 * γN.real S ≤ (N : ℝ) * pTail M :=
      hcheb.trans hvar_sum
    rw [le_div_iff₀ (by positivity)]
    have h2 : γN.real S * (pTail M * (N : ℝ)) * ((1 / 16 : ℝ) * pTail M * (N : ℝ)) ≤
        16 * ((1 / 16 : ℝ) * pTail M * (N : ℝ)) := by linarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  exact hANM_le.trans hS_le

lemma avg_density_ANM_ge_third {μ : Measure Paths} (hμ : IsWienerLaw μ)
    {M : ℝ} (N : ℕ) (hN : 1 ≤ N)
    (hhalf : ∀ j : Fin N,
      ∫ x : Paths,
        μ.real {y : Paths | y ∈ Metric.ball x (rN N) ∧ M ≤ Zj N hN j y} /
          μ.real (Metric.ball x (rN N)) ∂μ ≤ (1 / 2 : ℝ) * pTail M) :
    (1 / 3 : ℝ) ≤ ∫ x : Paths,
      μ.real (ANM N hN M ∩ Metric.ball x (rN N)) / μ.real (Metric.ball x (rN N)) ∂μ := by
  have := hμ.1
  have hp : 0 < pTail M := pTail_pos M
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hmeas_ball : ∀ (S : Set Paths), MeasurableSet S →
      Measurable (fun x : Paths => μ.real (S ∩ Metric.ball x (rN N))) := fun S hSm => by
    let U : Set (Paths × Paths) := {p | p.1 ∈ S ∧ dist p.1 p.2 < rN N}
    have hUm : MeasurableSet U :=
      (measurable_fst hSm).inter (isOpen_lt continuous_dist continuous_const).measurableSet
    have heq : (fun x : Paths => μ.real (S ∩ Metric.ball x (rN N))) =
        fun x => ∫ y : Paths, U.indicator (fun _ => (1 : ℝ)) (y, x) ∂μ := by
      ext x
      have hxm : MeasurableSet (S ∩ Metric.ball x (rN N)) :=
        hSm.inter Metric.isOpen_ball.measurableSet
      have hind : (fun y : Paths => U.indicator (fun _ => (1 : ℝ)) (y, x)) =
          (S ∩ Metric.ball x (rN N)).indicator (1 : Paths → ℝ) := by
        ext y
        have hiff : (y, x) ∈ U ↔ y ∈ S ∩ Metric.ball x (rN N) := Iff.rfl
        by_cases h : y ∈ S ∩ Metric.ball x (rN N)
        · rw [Set.indicator_of_mem (hiff.mpr h), Set.indicator_of_mem h]; rfl
        · rw [Set.indicator_of_notMem (h ∘ hiff.mp), Set.indicator_of_notMem h]
      rw [hind, integral_indicator_one hxm]
    rw [heq]
    have hsmU : StronglyMeasurable
        (Function.uncurry fun (y x : Paths) => U.indicator (fun _ => (1 : ℝ)) (y, x)) :=
      (measurable_const.indicator hUm).stronglyMeasurable
    exact hsmU.integral_prod_left.measurable
  have hrat_int : ∀ (S : Set Paths), MeasurableSet S →
      Integrable (fun x : Paths =>
        μ.real (S ∩ Metric.ball x (rN N)) / μ.real (Metric.ball x (rN N))) μ := fun S hSm => by
    have hbm : Measurable (fun x : Paths => μ.real (Metric.ball x (rN N))) := by
      simpa using hmeas_ball Set.univ MeasurableSet.univ
    refine Integrable.of_bound (((hmeas_ball S hSm).div hbm).aestronglyMeasurable) 1
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg)]
    by_cases h0 : 0 < μ.real (Metric.ball x (rN N))
    · exact (div_le_one h0).mpr (measureReal_mono Set.inter_subset_right)
    · have : μ.real (Metric.ball x (rN N)) = 0 :=
        le_antisymm (le_of_not_gt h0) measureReal_nonneg
      rw [this, div_zero]; exact zero_le_one
  let Sj : Fin N → Set Paths := fun j => {y | M ≤ Zj N hN j y}
  have hSjm : ∀ j : Fin N, MeasurableSet (Sj j) := fun j =>
    (measurable_const.mul ((measurable_paths_eval _).sub (measurable_paths_eval _)))
      measurableSet_Ici
  have hpt_compl : ∀ x : Paths,
      (3 / 4 : ℝ) * pTail M * (N : ℝ) *
        (μ.real ((ANM N hN M)ᶜ ∩ Metric.ball x (rN N)) / μ.real (Metric.ball x (rN N))) ≤
      ∑ j : Fin N, μ.real (Sj j ∩ Metric.ball x (rN N)) / μ.real (Metric.ball x (rN N)) := by
    intro x
    rw [← Finset.sum_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ measureReal_nonneg
    have h1 : (3 / 4 : ℝ) * pTail M * (N : ℝ) * μ.real ((ANM N hN M)ᶜ ∩ Metric.ball x (rN N)) =
        ∫ y : Paths, ((ANM N hN M)ᶜ ∩ Metric.ball x (rN N)).indicator
          (fun _ => (3 / 4 : ℝ) * pTail M * (N : ℝ)) y ∂μ := by
      rw [integral_indicator_const _
        ((measurableSet_ANM N hN M).compl.inter
          Metric.isOpen_ball.measurableSet), smul_eq_mul, mul_comm]
    have h2 : (∑ j : Fin N, μ.real (Sj j ∩ Metric.ball x (rN N))) =
        ∫ y : Paths, ∑ j : Fin N,
          (Sj j ∩ Metric.ball x (rN N)).indicator (fun _ => (1 : ℝ)) y ∂μ := by
      rw [integral_finsetSum _ fun j _ => (integrable_const (1 : ℝ)).indicator
        ((hSjm j).inter Metric.isOpen_ball.measurableSet)]
      exact Finset.sum_congr rfl fun j _ =>
        (integral_indicator_one ((hSjm j).inter Metric.isOpen_ball.measurableSet)).symm
    rw [h1, h2]
    refine integral_mono
      ((integrable_const _).indicator
        ((measurableSet_ANM N hN M).compl.inter
          Metric.isOpen_ball.measurableSet))
      (integrable_finsetSum _ fun j _ => (integrable_const (1 : ℝ)).indicator
        ((hSjm j).inter Metric.isOpen_ball.measurableSet))
      fun y => ?_
    by_cases hy : y ∈ (ANM N hN M)ᶜ ∩ Metric.ball x (rN N)
    · rw [Set.indicator_of_mem hy]
      have hgt : (3 / 4 : ℝ) * pTail M * (N : ℝ) <
          ∑ j : Fin N, if M ≤ Zj N hN j y then (1 : ℝ) else 0 := lt_of_not_ge hy.1
      have heq : (∑ j : Fin N,
          (Sj j ∩ Metric.ball x (rN N)).indicator (fun _ => (1 : ℝ)) y) =
          ∑ j : Fin N, if M ≤ Zj N hN j y then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : M ≤ Zj N hN j y
        · have hm : y ∈ Sj j ∩ Metric.ball x (rN N) := ⟨hj, hy.2⟩
          simp [Set.indicator_of_mem hm, if_pos hj]
        · have hm : y ∉ Sj j ∩ Metric.ball x (rN N) := fun h => hj h.1
          simp [Set.indicator_of_notMem hm, if_neg hj]
      rw [heq]; exact hgt.le
    · rw [Set.indicator_of_notMem hy]
      exact Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => zero_le_one) y
  have hcompl_le : ∫ x : Paths,
      μ.real ((ANM N hN M)ᶜ ∩ Metric.ball x (rN N)) / μ.real (Metric.ball x (rN N)) ∂μ ≤
      2 / 3 := by
    have hmul := integral_mono
      ((hrat_int (ANM N hN M)ᶜ (measurableSet_ANM N hN M).compl).const_mul
        ((3 / 4 : ℝ) * pTail M * (N : ℝ)))
      (integrable_finsetSum _ fun j _ => hrat_int (Sj j) (hSjm j)) hpt_compl
    rw [integral_const_mul, integral_finsetSum _ fun j _ => hrat_int (Sj j) (hSjm j)] at hmul
    have hsum_le : (∑ j : Fin N, ∫ x : Paths,
        μ.real (Sj j ∩ Metric.ball x (rN N)) / μ.real (Metric.ball x (rN N)) ∂μ) ≤
        (N : ℝ) * ((1 / 2 : ℝ) * pTail M) := by
      calc _ ≤ ∑ _j : Fin N, (1 / 2 : ℝ) * pTail M := Finset.sum_le_sum fun j _ => by
              have hset : ∀ x : Paths, Sj j ∩ Metric.ball x (rN N) =
                  {y | y ∈ Metric.ball x (rN N) ∧ M ≤ Zj N hN j y} := fun x => by
                ext y; exact and_comm
              simp_rw [hset]; exact hhalf j
        _ = (N : ℝ) * ((1 / 2 : ℝ) * pTail M) := by simp
    have hcomb := hmul.trans hsum_le
    have hpos : 0 < pTail M * (N : ℝ) := mul_pos hp hNpos
    have h3 : (∫ x : Paths, μ.real ((ANM N hN M)ᶜ ∩ Metric.ball x (rN N)) /
        μ.real (Metric.ball x (rN N)) ∂μ) * ((3 / 4 : ℝ) * (pTail M * (N : ℝ))) ≤
        (2 / 3 : ℝ) * ((3 / 4 : ℝ) * (pTail M * (N : ℝ))) := by linarith
    exact le_of_mul_le_mul_right h3 (by positivity)
  have hA_m := measurableSet_ANM N hN M
  have hsum_one : ∫ x : Paths,
      (μ.real (ANM N hN M ∩ Metric.ball x (rN N)) / μ.real (Metric.ball x (rN N)) +
        μ.real ((ANM N hN M)ᶜ ∩ Metric.ball x (rN N)) / μ.real (Metric.ball x (rN N))) ∂μ = 1 := by
    have hae : ∀ᵐ x ∂μ,
        μ.real (ANM N hN M ∩ Metric.ball x (rN N)) / μ.real (Metric.ball x (rN N)) +
          μ.real ((ANM N hN M)ᶜ ∩ Metric.ball x (rN N)) / μ.real (Metric.ball x (rN N)) = 1 := by
      filter_upwards [ae_measureReal_ball_pos μ (rN_pos hN)] with x hx
      rw [← add_div]
      have hdisj : Disjoint (ANM N hN M ∩ Metric.ball x (rN N))
          ((ANM N hN M)ᶜ ∩ Metric.ball x (rN N)) :=
        Set.disjoint_left.mpr fun y h1 h2 => h2.1 h1.1
      rw [← measureReal_union hdisj (hA_m.compl.inter Metric.isOpen_ball.measurableSet)]
      have hu : (ANM N hN M ∩ Metric.ball x (rN N)) ∪ ((ANM N hN M)ᶜ ∩ Metric.ball x (rN N)) =
          Metric.ball x (rN N) := by
        ext y; by_cases h : y ∈ ANM N hN M <;> simp [h]
      rw [hu, div_self hx.ne']
    rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, mul_one]
  rw [integral_add (hrat_int _ hA_m) (hrat_int _ hA_m.compl)] at hsum_one
  linarith

theorem main_false :
    ¬ (∀ (μ : Measure Paths), IsWienerLaw μ →
      ∀ (f : Paths → ℝ), Integrable f μ →
        ∀ᵐ x ∂μ,
          Tendsto
            (fun r : ℝ =>
              (∫ y in Metric.ball x r, |f y - f x| ∂μ) / μ.real (Metric.ball x r))
            (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))) := by
  intro hmain
  obtain ⟨μ, hμ⟩ := exists_isWienerLaw
  have := hμ.1
  obtain ⟨M, _, hhalf⟩ := exists_threshold_half hμ
  have hp : 0 < pTail M := pTail_pos M
  have hexN : ∀ k : ℕ, ∃ N : ℕ, k + 1 ≤ N ∧
      16 / (pTail M * (N : ℝ)) ≤ (1 / 12 : ℝ) * (1 / 2 : ℝ) ^ k := by
    intro k
    obtain ⟨n, hn⟩ := exists_nat_gt (16 * 12 * (2 : ℝ) ^ k / pTail M)
    let N : ℕ := max (k + 1) n
    have hN1 : k + 1 ≤ N := le_max_left _ _
    have hNn : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right (k + 1) n
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one ((Nat.succ_pos k).trans_le hN1))
    refine ⟨N, hN1, ?_⟩
    rw [div_le_iff₀ (mul_pos hp hNpos)]
    have hgt : 16 * 12 * (2 : ℝ) ^ k < pTail M * (N : ℝ) := by
      have := (div_lt_iff₀ hp).mp (hn.trans_le hNn)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hgt.le
      (show (0 : ℝ) ≤ (1 / 12 : ℝ) * (1 / 2 : ℝ) ^ k by positivity)
    have hlhs : (1 / 12 : ℝ) * (1 / 2 : ℝ) ^ k * (16 * 12 * (2 : ℝ) ^ k) = 16 := by
      have hp2 : (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
      calc (1 / 12 : ℝ) * (1 / 2 : ℝ) ^ k * (16 * 12 * (2 : ℝ) ^ k)
          = 16 * ((1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k) := by ring
        _ = 16 := by rw [hp2, mul_one]
    linarith
  choose Nk hNk_ge hNk_small using hexN
  have hNk1 : ∀ k : ℕ, 1 ≤ Nk k := fun k => (Nat.le_add_left 1 k).trans (hNk_ge k)
  let A : Set Paths := ⋃ k : ℕ, ANM (Nk k) (hNk1 k) M
  have hAm : MeasurableSet A :=
    MeasurableSet.iUnion fun k => measurableSet_ANM (Nk k) (hNk1 k) M
  have hA_le : μ.real A ≤ 1 / 6 := by
    have hgeom : Summable (fun k : ℕ => (1 / 12 : ℝ) * (1 / 2 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have htsum : (∑' k : ℕ, (1 / 12 : ℝ) * (1 / 2 : ℝ) ^ k) = 1 / 6 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    have hENN : μ A ≤ ENNReal.ofReal (1 / 6) := by
      calc μ A ≤ ∑' k : ℕ, μ (ANM (Nk k) (hNk1 k) M) := measure_iUnion_le _
        _ ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 12 : ℝ) * (1 / 2 : ℝ) ^ k) :=
            ENNReal.tsum_le_tsum fun k => by
              rw [← ofReal_measureReal]
              exact ENNReal.ofReal_le_ofReal
                ((measureReal_ANM_le
                  hμ (Nk k) (hNk1 k) M).trans (hNk_small k))
        _ = ENNReal.ofReal (∑' k : ℕ, (1 / 12 : ℝ) * (1 / 2 : ℝ) ^ k) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hgeom).symm
        _ = ENNReal.ofReal (1 / 6) := by rw [htsum]
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hENN
    rwa [ENNReal.toReal_ofReal (by norm_num)] at this
  let f : Paths → ℝ := A.indicator fun _ => (1 : ℝ)
  have hf_int : Integrable f μ := (integrable_const (1 : ℝ)).indicator hAm
  have hae_diff := hmain μ hμ f hf_int
  have hrk_tend : Tendsto (fun k : ℕ => rN (Nk k)) (atTop : Filter ℕ) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k => rN_pos (hNk1 k)⟩
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    obtain ⟨K, hK⟩ := exists_nat_gt ((240 / ε) ^ 2)
    refine ⟨K, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (rN_pos (hNk1 k))]
    unfold rN
    have hNk_gt : (240 / ε) ^ 2 < 3 * (Nk k : ℝ) := by
      have h1 : (K : ℝ) < (Nk k : ℝ) := by
        exact_mod_cast (Nat.lt_succ_of_le hk).trans_le (hNk_ge k)
      linarith [hK.trans h1]
    have hsr : 240 / ε < Real.sqrt (3 * (Nk k : ℝ)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 240 / ε)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hNk_gt
    rw [div_lt_iff₀ (by linarith [show 0 < 240 / ε by positivity])]
    have := (div_lt_iff₀ hε).mp hsr
    linarith
  let D : ℕ → Paths → ℝ := fun k x =>
    Aᶜ.indicator (fun x' => μ.real (A ∩ Metric.ball x' (rN (Nk k))) /
      μ.real (Metric.ball x' (rN (Nk k)))) x
  have hDm : ∀ k : ℕ, Measurable (D k) := fun k => by
    have hmb : ∀ S : Set Paths, MeasurableSet S →
        Measurable (fun x : Paths => μ.real (S ∩ Metric.ball x (rN (Nk k)))) := fun S hSm => by
      let U : Set (Paths × Paths) := {p | p.1 ∈ S ∧ dist p.1 p.2 < rN (Nk k)}
      have hUm : MeasurableSet U :=
        (measurable_fst hSm).inter (isOpen_lt continuous_dist continuous_const).measurableSet
      have heq : (fun x : Paths => μ.real (S ∩ Metric.ball x (rN (Nk k)))) =
          fun x => ∫ y : Paths, U.indicator (fun _ => (1 : ℝ)) (y, x) ∂μ := by
        ext x
        have hind : (fun y : Paths => U.indicator (fun _ => (1 : ℝ)) (y, x)) =
            (S ∩ Metric.ball x (rN (Nk k))).indicator (1 : Paths → ℝ) := by
          ext y
          have hiff : (y, x) ∈ U ↔ y ∈ S ∩ Metric.ball x (rN (Nk k)) := Iff.rfl
          by_cases h : y ∈ S ∩ Metric.ball x (rN (Nk k))
          · rw [Set.indicator_of_mem (hiff.mpr h), Set.indicator_of_mem h]; rfl
          · rw [Set.indicator_of_notMem (h ∘ hiff.mp), Set.indicator_of_notMem h]
        rw [hind, integral_indicator_one (hSm.inter Metric.isOpen_ball.measurableSet)]
      rw [heq]
      have hsmU : StronglyMeasurable
          (Function.uncurry fun (y x : Paths) => U.indicator (fun _ => (1 : ℝ)) (y, x)) :=
        (measurable_const.indicator hUm).stronglyMeasurable
      exact hsmU.integral_prod_left.measurable
    have hbm : Measurable (fun x : Paths => μ.real (Metric.ball x (rN (Nk k)))) := by
      simpa using hmb Set.univ MeasurableSet.univ
    exact ((hmb A hAm).div hbm).indicator hAm.compl
  have hD_nn : ∀ k x, 0 ≤ D k x := fun k x =>
    Set.indicator_nonneg (fun _ _ => div_nonneg measureReal_nonneg measureReal_nonneg) x
  have hD_le1 : ∀ k x, D k x ≤ 1 := fun k x => by
    by_cases hx : x ∈ Aᶜ
    · simp only [D, Set.indicator_of_mem hx]
      by_cases h0 : 0 < μ.real (Metric.ball x (rN (Nk k)))
      · exact (div_le_one h0).mpr (measureReal_mono Set.inter_subset_right)
      · have : μ.real (Metric.ball x (rN (Nk k))) = 0 :=
          le_antisymm (le_of_not_gt h0) measureReal_nonneg
        rw [this, div_zero]; exact zero_le_one
    · simp [D, Set.indicator_of_notMem hx]
  have hD_tend : ∀ᵐ x ∂μ, Tendsto (fun k : ℕ => D k x) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hae_diff] with x hx
    by_cases hxA : x ∈ Aᶜ
    · have hfx : f x = 0 := Set.indicator_of_notMem hxA _
      have heq : ∀ k : ℕ, D k x =
          (∫ y in Metric.ball x (rN (Nk k)), |f y - f x| ∂μ) /
            μ.real (Metric.ball x (rN (Nk k))) := fun k => by
        simp only [D, Set.indicator_of_mem hxA, hfx, sub_zero]
        congr 1
        have hfn : ∀ y : Paths, |f y| = A.indicator (fun _ => (1 : ℝ)) y := fun y => by
          by_cases hy : y ∈ A <;> simp [f, hy]
        simp_rw [hfn]
        rw [setIntegral_indicator hAm, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
      simp_rw [heq]
      exact hx.comp hrk_tend
    · simp [D, Set.indicator_of_notMem hxA]
  have hint_tend : Tendsto (fun k : ℕ => ∫ x : Paths, D k x ∂μ) atTop (𝓝 (0 : ℝ)) := by
    have := tendsto_integral_of_dominated_convergence (fun _ : Paths => (1 : ℝ))
      (fun k => (hDm k).aestronglyMeasurable) (integrable_const 1)
      (fun k => ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hD_nn k x)]; exact hD_le1 k x)
      hD_tend
    simpa using this
  have hint_ge : ∀ k : ℕ, (1 / 6 : ℝ) ≤ ∫ x : Paths, D k x ∂μ := by
    intro k
    have hthird := avg_density_ANM_ge_third hμ (Nk k) (hNk1 k) (hhalf (Nk k) (hNk1 k))
    have hsub_A : ANM (Nk k) (hNk1 k) M ⊆ A := fun y hy => Set.mem_iUnion.mpr ⟨k, hy⟩
    let q : Paths → ℝ := fun x =>
      μ.real (ANM (Nk k) (hNk1 k) M ∩ Metric.ball x (rN (Nk k))) /
        μ.real (Metric.ball x (rN (Nk k)))
    have hpt : ∀ x : Paths, q x ≤ D k x + A.indicator (fun _ => (1 : ℝ)) x := by
      intro x
      by_cases hx : x ∈ A
      · have hq1 : q x ≤ 1 := by
          by_cases h0 : 0 < μ.real (Metric.ball x (rN (Nk k)))
          · exact (div_le_one h0).mpr (measureReal_mono Set.inter_subset_right)
          · have : μ.real (Metric.ball x (rN (Nk k))) = 0 :=
              le_antisymm (le_of_not_gt h0) measureReal_nonneg
            simp [q, this]
        have hx' : x ∉ Aᶜ := fun h => h hx
        simp [D, Set.indicator_of_notMem hx', Set.indicator_of_mem hx, hq1]
      · have hx' : x ∈ Aᶜ := hx
        simp only [D, Set.indicator_of_mem hx', Set.indicator_of_notMem hx, add_zero, q]
        exact div_le_div_of_nonneg_right
          (measureReal_mono (Set.inter_subset_inter_left _ hsub_A)) measureReal_nonneg
    have hDint : Integrable (D k) μ :=
      Integrable.of_bound (hDm k).aestronglyMeasurable 1
        (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hD_nn k x)]; exact hD_le1 k x)
    have hle : (∫ x : Paths, q x ∂μ) ≤ (∫ x : Paths, D k x ∂μ) + μ.real A := by
      calc (∫ x : Paths, q x ∂μ)
          ≤ ∫ x : Paths, (D k x + A.indicator (fun _ => (1 : ℝ)) x) ∂μ :=
            integral_mono_of_nonneg
              (ae_of_all _ fun _ => div_nonneg measureReal_nonneg measureReal_nonneg)
              (hDint.add hf_int) (ae_of_all _ hpt)
        _ = (∫ x : Paths, D k x ∂μ) + μ.real A := by
            have hf1 : f = A.indicator (1 : Paths → ℝ) := rfl
            rw [integral_add hDint hf_int, hf1, integral_indicator_one hAm]
    linarith
  have hge0 : (1 / 6 : ℝ) ≤ 0 := ge_of_tendsto' hint_tend hint_ge
  norm_num at hge0

end MO486856

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_486856.main) := MO486856.main_false
