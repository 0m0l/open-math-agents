import OMAStatements.S_mo_332804

open Filter Set Topology Finset
open scoped Manifold ContDiff NNReal

open OMA.S_mo_332804

private lemma euclidean_norm_le_of_coord_le {k : ℕ} {w : EuclideanSpace ℝ (Fin k)} {δ : ℝ}
    (hδ : 0 ≤ δ) (hw : ∀ i : Fin k, |w i| ≤ δ) :
    ‖w‖ ≤ (k : ℝ) * δ := by
  have hsq : ‖w‖ ^ 2 ≤ ((k : ℝ) * δ) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    have h1 : ∑ i : Fin k, ‖w i‖ ^ 2 ≤ ∑ _i : Fin k, δ ^ 2 := by
      refine sum_le_sum fun i _ => ?_
      rw [Real.norm_eq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (w i), hw i]) (hw i)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    by_cases hk : k = 0
    · subst hk; simp at h1 ⊢
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
      nlinarith [sq_nonneg δ]
  have hnonneg := mul_nonneg (Nat.cast_nonneg k) hδ
  nlinarith [norm_nonneg w]

private lemma cube_cover {d k : ℕ} {u₀ : EuclideanSpace ℝ (Fin k)} {r L : ℝ}
    (hr : 0 < r) (hL : 0 ≤ L) (f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (hf : ∀ u v : EuclideanSpace ℝ (Fin k),
      (∀ i, |u i - u₀ i| ≤ r) → (∀ i, |v i - u₀ i| ≤ r) → ‖f u - f v‖ ≤ L * ‖u - v‖)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin d)),
      P.card ≤ (Nat.floor (L * (k : ℝ) * r / ε) + 1) ^ k ∧
      ∀ u : EuclideanSpace ℝ (Fin k), (∀ i, |u i - u₀ i| ≤ r) → ∃ p ∈ P, ‖f u - p‖ < ε := by
  classical
  let N : ℕ := Nat.floor (L * (k : ℝ) * r / ε) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let gridPt : (Fin k → Fin N) → EuclideanSpace ℝ (Fin k) := fun m =>
    WithLp.toLp 2 (fun i : Fin k => u₀ i - r + (2 * ((m i).val : ℝ) + 1) * r / (N : ℝ))
  let P : Finset (EuclideanSpace ℝ (Fin d)) :=
    (Finset.univ : Finset (Fin k → Fin N)).image (fun m => f (gridPt m))
  refine ⟨P, ?_, ?_⟩
  · calc P.card ≤ (Finset.univ : Finset (Fin k → Fin N)).card := card_image_le
      _ = N ^ k := by simp
  · intro u hu
    let m : Fin k → Fin N := fun i =>
      ⟨min (Nat.floor ((u i - (u₀ i - r)) * (N : ℝ) / (2 * r))) (N - 1),
        lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN_pos Nat.one_pos)⟩
    refine ⟨f (gridPt m), Finset.mem_image.mpr ⟨m, Finset.mem_univ m, rfl⟩, ?_⟩
    have hgrid_mem : ∀ i, |gridPt m i - u₀ i| ≤ r := by
      intro i
      have hmi_lt : ((m i).val : ℝ) + 1 ≤ (N : ℝ) := by
        exact_mod_cast (m i).isLt
      have hmi_nonneg : (0 : ℝ) ≤ ((m i).val : ℝ) := Nat.cast_nonneg _
      have hsub : gridPt m i - u₀ i = -r + (2 * ((m i).val : ℝ) + 1) * r / (N : ℝ) := by
        simp [gridPt]
        ring
      rw [hsub, abs_le]
      constructor
      · have : 0 ≤ (2 * ((m i).val : ℝ) + 1) * r / (N : ℝ) := by positivity
        linarith
      · have : (2 * ((m i).val : ℝ) + 1) * r / (N : ℝ) ≤ 2 * r := by
          rw [div_le_iff₀ hN_real]
          nlinarith
        linarith
    have hdist_coord : ∀ i, |(u - gridPt m) i| ≤ r / (N : ℝ) := by
      intro i
      have hui := abs_le.mp (hu i)
      set t : ℝ := (u i - (u₀ i - r)) * (N : ℝ) / (2 * r)
      have ht0 : 0 ≤ t := by
        have : 0 ≤ u i - (u₀ i - r) := by linarith
        positivity
      have htN : t ≤ (N : ℝ) := by
        have : u i - (u₀ i - r) ≤ 2 * r := by linarith
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * r)]
        nlinarith
      have hfloor_bounds : ((m i).val : ℝ) ≤ t ∧ t ≤ ((m i).val : ℝ) + 1 := by
        by_cases hlt : Nat.floor t ≤ N - 1
        · have hmeq : (m i).val = Nat.floor t := min_eq_left hlt
          rw [hmeq]
          exact ⟨Nat.floor_le ht0, le_of_lt (Nat.lt_floor_add_one t)⟩
        · have hge : N - 1 ≤ Nat.floor t := Nat.le_of_not_le hlt
          have hmeq : (m i).val = N - 1 := min_eq_right hge
          rw [hmeq]
          have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
            rw [Nat.cast_sub hN_pos]
            simp
          rw [hN1]
          constructor
          · have : ((N - 1 : ℕ) : ℝ) ≤ (Nat.floor t : ℝ) := by exact_mod_cast hge
            rw [hN1] at this
            exact le_trans this (Nat.floor_le ht0)
          · linarith
      have hdiff : (u - gridPt m) i = (t - (((m i).val : ℝ) + 1 / 2)) * (2 * r / (N : ℝ)) := by
        simp only [PiLp.sub_apply, gridPt, t]
        field_simp [hN_real.ne', hr.ne']
        ring
      rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * r / (N : ℝ))]
      have habs : |t - (((m i).val : ℝ) + 1 / 2)| ≤ 1 / 2 := by
        rw [abs_le]; constructor <;> linarith
      calc |t - (((m i).val : ℝ) + 1 / 2)| * (2 * r / (N : ℝ))
          ≤ (1 / 2) * (2 * r / (N : ℝ)) := by gcongr
        _ = r / (N : ℝ) := by ring
    have hnorm : ‖u - gridPt m‖ ≤ (k : ℝ) * (r / (N : ℝ)) :=
      euclidean_norm_le_of_coord_le (by positivity) hdist_coord
    have hlt_N : L * (k : ℝ) * r / ε < (N : ℝ) := by
      simpa [N] using Nat.lt_floor_add_one (L * (k : ℝ) * r / ε)
    calc ‖f u - f (gridPt m)‖
        ≤ L * ‖u - gridPt m‖ := hf u (gridPt m) hu hgrid_mem
      _ ≤ L * ((k : ℝ) * (r / (N : ℝ))) := mul_le_mul_of_nonneg_left hnorm hL
      _ = L * (k : ℝ) * r / (N : ℝ) := by ring
      _ < ε := by
        rw [div_lt_iff₀ hN_real]
        have := (div_lt_iff₀ hε).mp hlt_N
        linarith

private lemma cube_packing {d k : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {u₀ : EuclideanSpace ℝ (Fin k)} {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (hg_mem : ∀ u : EuclideanSpace ℝ (Fin k), (∀ i, |u i - u₀ i| ≤ r) → g u ∈ S)
    (hg_lb : ∀ u v : EuclideanSpace ℝ (Fin k),
      (∀ i, |u i - u₀ i| ≤ r) → (∀ i, |v i - u₀ i| ≤ r) → c * ‖u - v‖ ≤ ‖g u - g v‖)
    {ε : ℝ} (hε : 0 < ε)
    (hcov : ∃ P : Finset (EuclideanSpace ℝ (Fin d)), ∀ x ∈ S, ∃ p ∈ P, ‖x - p‖ < ε) :
    (c * r / 2) ^ k * (1 / ε ^ k) ≤ (coveringNumber S ε : ℝ) := by
  classical
  let M : ℕ := Nat.floor (c * r / (2 * ε)) + 1
  have hM_le : M ^ k ≤ coveringNumber S ε := by
    unfold coveringNumber
    refine le_csInf ?_ ?_
    · obtain ⟨P, hP⟩ := hcov
      exact ⟨P.card, P, rfl, hP⟩
    · rintro n ⟨P, rfl, hP⟩
      let packPt : (Fin k → Fin M) → EuclideanSpace ℝ (Fin k) := fun m =>
        WithLp.toLp 2 (fun i : Fin k => u₀ i + ((m i).val : ℝ) * (2 * ε / c))
      have hpack_mem : ∀ m : Fin k → Fin M, ∀ i : Fin k, |packPt m i - u₀ i| ≤ r := by
        intro m i
        have hmi_le : ((m i).val : ℝ) ≤ (Nat.floor (c * r / (2 * ε)) : ℝ) := by
          exact_mod_cast Nat.le_of_lt_succ (m i).isLt
        have hmi_le' : ((m i).val : ℝ) ≤ c * r / (2 * ε) :=
          le_trans hmi_le (Nat.floor_le (by positivity))
        have hsub : packPt m i - u₀ i = ((m i).val : ℝ) * (2 * ε / c) := by
          simp [packPt]
        rw [hsub, abs_of_nonneg (by positivity)]
        calc ((m i).val : ℝ) * (2 * ε / c)
            ≤ (c * r / (2 * ε)) * (2 * ε / c) := by gcongr
          _ = r := by field_simp [hc.ne', hε.ne']
      choose φ hφ_mem hφ_dist using fun m : Fin k → Fin M => hP (g (packPt m)) (hg_mem _ (hpack_mem m))
      have hinj : Set.InjOn φ (Finset.univ : Finset (Fin k → Fin M)) := by
        intro m₁ _ m₂ _ hEq
        by_contra hne
        have ⟨i, hi⟩ : ∃ i, m₁ i ≠ m₂ i := by
          by_contra hall
          push Not at hall
          exact hne (funext hall)
        have hval_ne : (m₁ i).val ≠ (m₂ i).val := fun h => hi (Fin.ext h)
        have hdiff_ge : (1 : ℝ) ≤ |((m₁ i).val : ℝ) - ((m₂ i).val : ℝ)| := by
          rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
          · have : ((m₁ i).val : ℝ) + 1 ≤ ((m₂ i).val : ℝ) := by exact_mod_cast hlt
            rw [abs_of_neg (by linarith)]; linarith
          · have : ((m₂ i).val : ℝ) + 1 ≤ ((m₁ i).val : ℝ) := by exact_mod_cast hgt
            rw [abs_of_pos (by linarith)]; linarith
        have hcoord_ge : 2 * ε / c ≤ ‖(packPt m₁ - packPt m₂) i‖ := by
          rw [Real.norm_eq_abs]
          have hsub : (packPt m₁ - packPt m₂) i =
              (((m₁ i).val : ℝ) - ((m₂ i).val : ℝ)) * (2 * ε / c) := by
            simp only [PiLp.sub_apply, packPt]
            ring
          have hstep : (0 : ℝ) < 2 * ε / c := by positivity
          rw [hsub, abs_mul, abs_of_pos hstep]
          nlinarith
        have hnorm_ge : 2 * ε / c ≤ ‖packPt m₁ - packPt m₂‖ :=
          le_trans hcoord_ge (PiLp.norm_apply_le (packPt m₁ - packPt m₂) i)
        have hg_ge : 2 * ε ≤ ‖g (packPt m₁) - g (packPt m₂)‖ := by
          have := hg_lb (packPt m₁) (packPt m₂) (hpack_mem m₁) (hpack_mem m₂)
          have hmul : c * (2 * ε / c) = 2 * ε := by field_simp [hc.ne']
          nlinarith
        have htri : ‖g (packPt m₁) - g (packPt m₂)‖ < 2 * ε := by
          calc ‖g (packPt m₁) - g (packPt m₂)‖
              = ‖(g (packPt m₁) - φ m₁) + (φ m₂ - g (packPt m₂))‖ := by rw [hEq]; abel_nf
            _ ≤ ‖g (packPt m₁) - φ m₁‖ + ‖φ m₂ - g (packPt m₂)‖ := norm_add_le _ _
            _ = ‖g (packPt m₁) - φ m₁‖ + ‖g (packPt m₂) - φ m₂‖ := by rw [norm_sub_rev (φ m₂)]
            _ < ε + ε := add_lt_add (hφ_dist m₁) (hφ_dist m₂)
            _ = 2 * ε := by ring
        linarith
      have hcard := card_le_card_of_injOn φ (fun m _ => hφ_mem m) hinj
      simpa using hcard
  have hM_gt : c * r / (2 * ε) ≤ (M : ℝ) :=
    le_of_lt (by simpa [M] using Nat.lt_floor_add_one (c * r / (2 * ε)))
  have hpow : (c * r / 2) ^ k * (1 / ε ^ k) ≤ (M : ℝ) ^ k := by
    have heq : (c * r / 2) ^ k * (1 / ε ^ k) = (c * r / (2 * ε)) ^ k := by
      rw [one_div, ← div_eq_mul_inv, ← div_pow]
      congr 1
      ring
    rw [heq]
    exact pow_le_pow_left₀ (by positivity) hM_gt k
  exact le_trans hpow (by exact_mod_cast hM_le)

private lemma cube_in_nhds {k : ℕ} {x : EuclideanSpace ℝ (Fin k)} {s : Set (EuclideanSpace ℝ (Fin k))}
    (h : s ∈ 𝓝 x) : ∃ r > (0 : ℝ), ∀ u : EuclideanSpace ℝ (Fin k), (∀ i, |u i - x i| ≤ r) → u ∈ s := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp h
  let r := ρ / (2 * ((k : ℝ) + 1))
  have hr : 0 < r := by positivity
  refine ⟨r, hr, fun u hu => hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  apply lt_of_le_of_lt (euclidean_norm_le_of_coord_le hr.le (w := u - x) hu)
  dsimp only [r]
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_332804.main := by
  intro d k M _ _ _ _ _ ι hι
  -- Part 1: Upper bound via compact subcover of locally Lipschitz coordinate cubes
  have hlocal : ∀ x : M, ∃ (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin k)))
      (r L : ℝ), 0 < r ∧ 0 ≤ L ∧ x ∈ φ.source ∧
      (∀ u : EuclideanSpace ℝ (Fin k), (∀ i, |u i - φ x i| ≤ r) → u ∈ φ.target) ∧
      (∀ u v : EuclideanSpace ℝ (Fin k),
        (∀ i, |u i - φ x i| ≤ r) → (∀ i, |v i - φ x i| ≤ r) →
        ‖ι (φ.symm u) - ι (φ.symm v)‖ ≤ L * ‖u - v‖) := by
    intro x
    let φ := chartAt (EuclideanSpace ℝ (Fin k)) x
    have hcontMDiff : ContMDiffAt (𝓡 k) (𝓡 d) ∞ ι x := hι.contMDiff.contMDiffAt
    have hcd : ContDiffAt ℝ 1 (ι ∘ φ.symm) (φ x) := by
      have h1 := (contMDiffAt_iff.mp hcontMDiff).2
      have h2 : ContDiffWithinAt ℝ ∞ (ι ∘ φ.symm) Set.univ (φ x) := by
        simpa [φ, Function.comp_def, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
          extChartAt, chartAt_self_eq] using h1
      exact (h2.contDiffAt Filter.univ_mem).of_le (by simp)
    obtain ⟨K, s, hs_nhds, hs_lip⟩ := hcd.exists_lipschitzOnWith
    have hst : s ∩ φ.target ∈ 𝓝 (φ x) :=
      Filter.inter_mem hs_nhds (φ.open_target.mem_nhds (φ.map_source (mem_chart_source _ x)))
    obtain ⟨r, hr_pos, hcube_sub⟩ := cube_in_nhds hst
    refine ⟨φ, r, (K : ℝ), hr_pos, NNReal.coe_nonneg K, mem_chart_source _ x,
      fun u hu => (hcube_sub u hu).2, ?_⟩
    intro u v hu hv
    have h := hs_lip.dist_le_mul u (hcube_sub u hu).1 v (hcube_sub v hv).1
    simpa [dist_eq_norm] using h
  choose φ r L hr_pos hL_nonneg hx_src hcube_tgt hcube_lip using hlocal
  let U : M → Set M := fun x =>
    (φ x).source ∩ (φ x) ⁻¹' {u : EuclideanSpace ℝ (Fin k) | ∀ i, |u i - φ x x i| < r x}
  have hU_open : ∀ x : M, IsOpen (U x) := by
    intro x
    have hcube_open : IsOpen {u : EuclideanSpace ℝ (Fin k) | ∀ i, |u i - φ x x i| < r x} := by
      have : {u : EuclideanSpace ℝ (Fin k) | ∀ i, |u i - φ x x i| < r x} =
          ⋂ i : Fin k, {u : EuclideanSpace ℝ (Fin k) | |u i - φ x x i| < r x} := by
        ext u; simp
      rw [this]
      refine isOpen_iInter_of_finite fun i => ?_
      exact isOpen_lt ((PiLp.continuous_apply 2 _ i).sub continuous_const).abs continuous_const
    exact (φ x).continuousOn_toFun.isOpen_inter_preimage (φ x).open_source hcube_open
  have hU_cover : (Set.univ : Set M) ⊆ ⋃ x : M, U x := by
    intro x _
    refine Set.mem_iUnion.mpr ⟨x, hx_src x, ?_⟩
    intro i
    simp [hr_pos x]
  obtain ⟨t, ht_cover⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cover
  have hupper_exist : ∀ ε : ℝ, 0 < ε →
      ∃ P : Finset (EuclideanSpace ℝ (Fin d)),
        (P.card : ℝ) ≤ ∑ x ∈ t, ((Nat.floor (L x * (k : ℝ) * r x / ε) + 1 : ℕ) : ℝ) ^ k ∧
        ∀ y ∈ Set.range ι, ∃ p ∈ P, ‖y - p‖ < ε := by
    intro ε hε
    classical
    choose P hP_card hP_cov using fun x : M =>
      cube_cover (hr_pos x) (hL_nonneg x) (fun u => ι ((φ x).symm u)) (hcube_lip x) hε
    refine ⟨t.biUnion P, ?_, ?_⟩
    · have hcard : (t.biUnion P).card ≤ ∑ x ∈ t, (Nat.floor (L x * (k : ℝ) * r x / ε) + 1) ^ k :=
        le_trans card_biUnion_le (sum_le_sum fun x _ => hP_card x)
      exact_mod_cast hcard
    · rintro _ ⟨y, rfl⟩
      have hy : y ∈ ⋃ x ∈ t, U x := ht_cover (Set.mem_univ y)
      rcases Set.mem_iUnion₂.mp hy with ⟨x, hxt, hy_src, hy_cube⟩
      obtain ⟨p, hp_mem, hp_dist⟩ := hP_cov x (φ x y) (fun i => le_of_lt (hy_cube i))
      refine ⟨p, mem_biUnion.mpr ⟨x, hxt, hp_mem⟩, ?_⟩
      simpa [(φ x).left_inv hy_src] using hp_dist
  -- Part 2: Lower bound via immersion chart at an arbitrary point x₀ ∈ M
  have hlower_chart : ∃ (u₀ : EuclideanSpace ℝ (Fin k)) (r₀ c₀ : ℝ)
      (g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)),
      0 < r₀ ∧ 0 < c₀ ∧
      (∀ u : EuclideanSpace ℝ (Fin k), (∀ i, |u i - u₀ i| ≤ r₀) → g u ∈ Set.range ι) ∧
      (∀ u v : EuclideanSpace ℝ (Fin k),
        (∀ i, |u i - u₀ i| ≤ r₀) → (∀ i, |v i - u₀ i| ≤ r₀) →
        c₀ * ‖u - v‖ ≤ ‖g u - g v‖) := by
    let x₀ : M := Classical.arbitrary M
    obtain ⟨F, _, _, hImm⟩ := hι.isImmersion
    obtain ⟨lp⟩ := hImm.isImmersionAt x₀
    obtain ⟨equiv, hequiv⟩ := lp.property
    have hcod_cd : ContDiffAt ℝ 1 lp.codChart (ι x₀) := by
      have h2 : ContDiffOn ℝ ∞ lp.codChart lp.codChart.source :=
        contMDiffOn_iff_contDiffOn.mp (contMDiffOn_of_mem_maximalAtlas lp.codChart_mem_maximalAtlas)
      exact (h2.contDiffAt (lp.codChart.open_source.mem_nhds lp.mem_codChart_source)).of_le (by simp)
    obtain ⟨K, s, hs_nhds, hs_lip⟩ := hcod_cd.exists_lipschitzOnWith
    let u₀ : EuclideanSpace ℝ (Fin k) := lp.domChart x₀
    let g := fun u : EuclideanSpace ℝ (Fin k) => ι (lp.domChart.symm u)
    have hg_cont : ContinuousAt g u₀ := by
      have hι_cont : ContinuousAt ι x₀ := hι.isEmbedding.continuous.continuousAt
      have hsymm_cont : ContinuousAt lp.domChart.symm u₀ :=
        lp.domChart.continuousOn_invFun.continuousAt
          (lp.domChart.open_target.mem_nhds (lp.domChart.map_source lp.mem_domChart_source))
      have hgu₀ := lp.domChart.left_inv lp.mem_domChart_source
      exact (hgu₀.symm ▸ hι_cont).comp hsymm_cont
    have hnhds : g ⁻¹' s ∩ lp.domChart.target ∈ 𝓝 u₀ := by
      have hgu₀ : g u₀ = ι x₀ := by simp [g, u₀, lp.domChart.left_inv lp.mem_domChart_source]
      refine Filter.inter_mem (hg_cont.preimage_mem_nhds (by rwa [hgu₀])) ?_
      exact lp.domChart.open_target.mem_nhds (lp.domChart.map_source lp.mem_domChart_source)
    obtain ⟨r₀, hr₀_pos, hcube_sub⟩ := cube_in_nhds hnhds
    let Mlip : ℝ := ‖(equiv.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin k) × F)‖ *
      (K : ℝ) + 1
    have hMlip_pos : 0 < Mlip := by positivity
    refine ⟨u₀, r₀, 1 / Mlip, g, hr₀_pos, by positivity, ?_, ?_⟩
    · intro u _
      exact ⟨lp.domChart.symm u, rfl⟩
    · intro u v hu hv
      have hu_mem := hcube_sub u hu
      have hv_mem := hcube_sub v hv
      have heq (w : EuclideanSpace ℝ (Fin k)) (hw : ∀ i, |w i - u₀ i| ≤ r₀) :
          lp.codChart (g w) = equiv (w, 0) := by
        have := hequiv (by simpa [OpenPartialHomeomorph.extend, modelWithCornersSelf_coe] using (hcube_sub w hw).2)
        simpa [g, OpenPartialHomeomorph.extend, modelWithCornersSelf_coe,
          modelWithCornersSelf_coe_symm] using this
      have hnorm_uv : ‖u - v‖ ≤
          ‖(equiv.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin k) × F)‖ *
          ‖lp.codChart (g u) - lp.codChart (g v)‖ := by
        have h1 : (u - v, (0 : F)) = equiv.symm (lp.codChart (g u) - lp.codChart (g v)) := by
          rw [heq u hu, heq v hv, ← map_sub, equiv.symm_apply_apply]
          simp
        have h2 : ‖u - v‖ ≤ ‖(u - v, (0 : F))‖ := le_max_left _ _
        rw [h1] at h2
        exact le_trans h2 (equiv.symm.toContinuousLinearMap.le_opNorm _)
      have hlip_uv : ‖lp.codChart (g u) - lp.codChart (g v)‖ ≤ (K : ℝ) * ‖g u - g v‖ := by
        have h := hs_lip.dist_le_mul (g u) hu_mem.1 (g v) hv_mem.1
        simpa [dist_eq_norm] using h
      have hcomb : ‖u - v‖ ≤ Mlip * ‖g u - g v‖ := by
        have h1 := hnorm_uv.trans (mul_le_mul_of_nonneg_left hlip_uv (norm_nonneg _))
        have h2 := norm_nonneg (g u - g v)
        dsimp only [Mlip]
        nlinarith
      rw [one_div, inv_mul_le_iff₀ hMlip_pos]
      exact hcomb
  obtain ⟨u₀, r₀, c₀, g, hr₀_pos, hc₀_pos, hg_mem, hg_lb⟩ := hlower_chart
  -- Part 3: Assemble =Θ[𝓝[>] 0]
  constructor
  · -- Upper bound: coveringNumber =O[𝓝[>] 0] (1 / ε^k)
    let C : ℝ := ∑ x ∈ t, (L x * (k : ℝ) * r x + 1) ^ k
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε ⟨hε_pos, hε_le⟩
    obtain ⟨P, hP_card, hP_cov⟩ := hupper_exist ε hε_pos
    have hcov_le : (coveringNumber (Set.range ι) ε : ℝ) ≤ (P.card : ℝ) := by
      have : coveringNumber (Set.range ι) ε ≤ P.card :=
        Nat.sInf_le ⟨P, rfl, hP_cov⟩
      exact_mod_cast this
    have hsum_le : ∑ x ∈ t, ((Nat.floor (L x * (k : ℝ) * r x / ε) + 1 : ℕ) : ℝ) ^ k ≤
        C * (1 / ε ^ k) := by
      dsimp only [C]
      rw [sum_mul]
      refine sum_le_sum fun x _ => ?_
      have hterm : ((Nat.floor (L x * (k : ℝ) * r x / ε) + 1 : ℕ) : ℝ) ≤
          (L x * (k : ℝ) * r x + 1) / ε := by
        have hLx : 0 ≤ L x := hL_nonneg x
        have hrx : 0 < r x := hr_pos x
        have hfl : (Nat.floor (L x * (k : ℝ) * r x / ε) : ℝ) ≤ L x * (k : ℝ) * r x / ε :=
          Nat.floor_le (by positivity)
        have h1 : (1 : ℝ) ≤ 1 / ε := (one_le_div hε_pos).mpr hε_le.le
        push_cast
        rw [add_div]
        linarith
      have hpow : ((Nat.floor (L x * (k : ℝ) * r x / ε) + 1 : ℕ) : ℝ) ^ k ≤
          ((L x * (k : ℝ) * r x + 1) / ε) ^ k :=
        pow_le_pow_left₀ (by positivity) hterm k
      calc ((Nat.floor (L x * (k : ℝ) * r x / ε) + 1 : ℕ) : ℝ) ^ k
          ≤ ((L x * (k : ℝ) * r x + 1) / ε) ^ k := hpow
        _ = (L x * (k : ℝ) * r x + 1) ^ k * (1 / ε ^ k) := by rw [div_pow, div_eq_mul_inv, one_div]
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact le_trans hcov_le (le_trans hP_card hsum_le)
  · -- Lower bound: (1 / ε^k) =O[𝓝[>] 0] coveringNumber
    let c₁ : ℝ := (c₀ * r₀ / 2) ^ k
    have hc₁_pos : 0 < c₁ := by positivity
    refine Asymptotics.IsBigO.of_bound (1 / c₁) ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε_pos : 0 < ε)
    obtain ⟨P, _, hP_cov⟩ := hupper_exist ε hε_pos
    have hlb := cube_packing hr₀_pos hc₀_pos g hg_mem hg_lb hε_pos ⟨P, hP_cov⟩
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hgoal : 1 / ε ^ k ≤ (1 / c₁) * (coveringNumber (Set.range ι) ε : ℝ) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hc₁_pos]
      simpa [c₁, mul_comm] using hlb
    exact hgoal
