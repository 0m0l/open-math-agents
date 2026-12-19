import OMAStatements.S_mo_450876

open MeasureTheory Topology Filter Set BoundedContinuousFunction
open scoped ENNReal NNReal

lemma borel_of_le {α : Type*} [t : TopologicalSpace α] [m : MeasurableSpace α] [hb : BorelSpace α] [h2 : T2Space α]
    (t' : TopologicalSpace α) (hle : t' ≤ t) (hp : @PolishSpace α t') : @BorelSpace α t' m := by
  constructor
  apply le_antisymm
  · rw [hb.measurable_eq]; exact borel_anti hle
  · apply MeasurableSpace.generateFrom_le
    intro U hU
    have hcont : @Continuous α α t' t id := continuous_id_of_le hle
    have h := @Continuous.measurableEmbedding α α m t h2 id hb t' hp (@borel α t') (@BorelSpace.mk α t' (@borel α t') rfl) hcont Function.injective_id
    have := (h.measurableSet_image (s := U)).2 (MeasurableSpace.measurableSet_generateFrom hU)
    simpa using this


noncomputable section
namespace OMAD

abbrev I := unitInterval
abbrev Z := I × I

def lam : Measure I := volume

instance : IsProbabilityMeasure lam := by unfold lam; infer_instance

def Dg : Set Z := {p | p.1 = p.2}

lemma Dg_closed : IsClosed Dg := isClosed_eq continuous_fst continuous_snd
lemma Dg_meas : MeasurableSet Dg := Dg_closed.measurableSet

def A (k j : ℕ) : Set I := {x | ⌊((k:ℝ)+1) * (x:ℝ)⌋₊ = j}

lemma A_meas (k j : ℕ) : MeasurableSet (A k j) := by
  have : Measurable (fun x : I => ⌊((k:ℝ)+1) * (x:ℝ)⌋₊) :=
    (measurable_const.mul measurable_subtype_coe).nat_floor
  exact this (measurableSet_singleton j)

lemma A_disj (k : ℕ) : Pairwise (Function.onFun Disjoint (A k)) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hi hj
  exact hij (hi.symm.trans hj)

lemma A_union (k : ℕ) : (⋃ j, A k j) = univ := by
  ext x; simp [A]

def block (k : ℕ) : Measure Z :=
  Measure.sum (fun j => (lam (A k j))⁻¹ • ((lam.restrict (A k j)).prod (lam.restrict (A k j))))

lemma coef (k j : ℕ) : (lam (A k j))⁻¹ • ((lam.restrict (A k j)) univ • lam.restrict (A k j))
    = lam.restrict (A k j) := by
  rw [smul_smul, Measure.restrict_apply_univ]
  by_cases h : lam (A k j) = 0
  · rw [Measure.restrict_eq_zero.2 h, smul_zero]
  · rw [ENNReal.inv_mul_cancel h (measure_ne_top _ _), one_smul]

lemma block_fst (k : ℕ) : (block k).map Prod.fst = lam := by
  rw [block, Measure.map_sum measurable_fst.aemeasurable]
  have : ∀ j, ((lam (A k j))⁻¹ • ((lam.restrict (A k j)).prod (lam.restrict (A k j)))).map Prod.fst
      = lam.restrict (A k j) := by
    intro j
    rw [Measure.map_smul, Measure.map_fst_prod, coef]
  simp_rw [this]
  rw [← Measure.restrict_iUnion (A_disj k) (A_meas k), A_union, Measure.restrict_univ]

lemma block_snd (k : ℕ) : (block k).map Prod.snd = lam := by
  rw [block, Measure.map_sum measurable_snd.aemeasurable]
  have : ∀ j, ((lam (A k j))⁻¹ • ((lam.restrict (A k j)).prod (lam.restrict (A k j)))).map Prod.snd
      = lam.restrict (A k j) := by
    intro j
    rw [Measure.map_smul, Measure.map_snd_prod, coef]
  simp_rw [this]
  rw [← Measure.restrict_iUnion (A_disj k) (A_meas k), A_union, Measure.restrict_univ]

instance (k : ℕ) : IsProbabilityMeasure (block k) := by
  constructor
  have := congrArg (fun m : Measure I => m univ) (block_fst k)
  rw [Measure.map_apply measurable_fst MeasurableSet.univ] at this
  simpa using this

lemma block_Dg (k : ℕ) : block k Dg = 0 := by
  rw [block, Measure.sum_apply _ Dg_meas]
  refine ENNReal.tsum_eq_zero.2 (fun j => ?_)
  rw [Measure.smul_apply, Measure.prod_apply Dg_meas]
  have : ∀ x : I, (lam.restrict (A k j)) (Prod.mk x ⁻¹' Dg) = 0 := by
    intro x
    have : Prod.mk x ⁻¹' Dg = {x} := by ext y; simp [Dg, eq_comm]
    rw [this]
    exact le_antisymm ((Measure.le_iff'.1 Measure.restrict_le_self _).trans (by
      unfold lam; exact (measure_singleton x).le)) zero_le
  simp [this]

lemma block_conc (k : ℕ) : ∀ᵐ p ∂(block k), dist p.1 p.2 < 1 / ((k:ℝ)+1) := by
  have h1 : Measurable (fun p : Z => ⌊((k:ℝ)+1) * (p.1:ℝ)⌋₊) :=
    (measurable_const.mul (measurable_subtype_coe.comp measurable_fst)).nat_floor
  have h2 : Measurable (fun p : Z => ⌊((k:ℝ)+1) * (p.2:ℝ)⌋₊) :=
    (measurable_const.mul (measurable_subtype_coe.comp measurable_snd)).nat_floor
  have hm : MeasurableSet {p : Z | ⌊((k:ℝ)+1) * (p.1:ℝ)⌋₊ = ⌊((k:ℝ)+1) * (p.2:ℝ)⌋₊}ᶜ :=
    (measurableSet_eq_fun h1 h2).compl
  have h0 : block k {p : Z | ⌊((k:ℝ)+1) * (p.1:ℝ)⌋₊ = ⌊((k:ℝ)+1) * (p.2:ℝ)⌋₊}ᶜ = 0 := by
    rw [block, Measure.sum_apply _ hm]
    refine ENNReal.tsum_eq_zero.2 (fun j => ?_)
    rw [Measure.smul_apply, Measure.prod_restrict, Measure.restrict_apply hm]
    have : {p : Z | ⌊((k:ℝ)+1) * (p.1:ℝ)⌋₊ = ⌊((k:ℝ)+1) * (p.2:ℝ)⌋₊}ᶜ ∩ (A k j ×ˢ A k j) = ∅ := by
      ext p
      simp only [A, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, mem_prod, mem_empty_iff_false,
        iff_false]
      rintro ⟨h, h1, h2⟩; exact h (h1.trans h2.symm)
    rw [this]; simp
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with p hp
  simp only [mem_compl_iff, mem_ofPred_eq, not_not] at hp
  have hk : (0:ℝ) < (k:ℝ)+1 := by positivity
  have p10 := p.1.2.1
  have p20 := p.2.2.1
  have a1 := Nat.floor_le (a := ((k:ℝ)+1) * (p.1:ℝ)) (by positivity)
  have a2 := Nat.lt_floor_add_one (((k:ℝ)+1) * (p.1:ℝ))
  have b1 := Nat.floor_le (a := ((k:ℝ)+1) * (p.2:ℝ)) (by positivity)
  have b2 := Nat.lt_floor_add_one (((k:ℝ)+1) * (p.2:ℝ))
  rw [hp] at a1 a2
  rw [Subtype.dist_eq, Real.dist_eq, lt_div_iff₀ hk, ← abs_of_pos hk, ← abs_mul, abs_lt]
  constructor <;> nlinarith

def dmap : I → Z := fun x => (x, x)
lemma dmap_meas : Measurable dmap := measurable_id.prodMk measurable_id
def diagM : Measure Z := lam.map dmap

lemma diagM_fst : diagM.map Prod.fst = lam := by
  rw [diagM, Measure.map_map measurable_fst dmap_meas]; exact Measure.map_id
lemma diagM_snd : diagM.map Prod.snd = lam := by
  rw [diagM, Measure.map_map measurable_snd dmap_meas]; exact Measure.map_id

instance : IsProbabilityMeasure diagM := by
  unfold diagM; exact Measure.isProbabilityMeasure_map dmap_meas.aemeasurable

lemma diagM_Dg : diagM Dg = 1 := by
  rw [diagM, Measure.map_apply dmap_meas Dg_meas]
  have : dmap ⁻¹' Dg = univ := by ext; simp [dmap, Dg]
  rw [this]; simp

lemma block_tendsto (f : Z →ᵇ ℝ) :
    Tendsto (fun k => ∫ p, f p ∂(block k)) atTop (𝓝 (∫ p, f p ∂diagM)) := by
  let g : Z →ᵇ ℝ := f.compContinuous ⟨fun p : Z => (p.1, p.1), by fun_prop⟩
  have hg : ∀ k, ∫ p, g p ∂(block k) = ∫ x, f (x, x) ∂lam := by
    intro k
    have : ∫ x, f (x,x) ∂((block k).map Prod.fst) = ∫ p, f (p.1,p.1) ∂(block k) :=
      integral_map measurable_fst.aemeasurable
        (by fun_prop : Continuous fun x : I => f (x,x)).aestronglyMeasurable
    rw [block_fst] at this; rw [this]; rfl
  have hd : ∫ p, f p ∂diagM = ∫ x, f (x, x) ∂lam := by
    rw [diagM, integral_map dmap_meas.aemeasurable f.continuous.aestronglyMeasurable]; rfl
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε/2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun k hk => ?_⟩
  rw [hd, ← hg k, dist_eq_norm, ← integral_sub (f.integrable _) (g.integrable _)]
  have hb : ∀ᵐ p ∂(block k), ‖f p - g p‖ ≤ ε/2 := by
    filter_upwards [block_conc k] with p hp
    rw [← dist_eq_norm]
    refine (hfδ ?_).le
    show dist p (p.1, p.1) < δ
    rw [Prod.dist_eq]
    simp only [dist_self]
    refine max_lt hδ ?_
    rw [dist_comm]
    have : 1 / ((k:ℝ)+1) ≤ 1 / ((N:ℝ)+1) := by
      have : (N:ℝ) ≤ k := Nat.cast_le.2 hk
      gcongr
    linarith
  calc ‖∫ p, (f p - g p) ∂(block k)‖ ≤ ε/2 * (block k).real univ :=
        norm_integral_le_of_norm_le_const hb
    _ = ε/2 := by simp
    _ < ε := by linarith

def rho (e : ℕ∞) : Measure Z := if e = ⊤ then diagM else block e.toNat

lemma rho_top : rho ⊤ = diagM := by simp [rho]
lemma rho_coe (k : ℕ) : rho k = block k := by simp [rho]

instance (e : ℕ∞) : IsProbabilityMeasure (rho e) := by unfold rho; split_ifs <;> infer_instance

lemma rho_fst (e : ℕ∞) : (rho e).map Prod.fst = lam := by
  unfold rho; split_ifs
  · exact diagM_fst
  · exact block_fst _
lemma rho_snd (e : ℕ∞) : (rho e).map Prod.snd = lam := by
  unfold rho; split_ifs
  · exact diagM_snd
  · exact block_snd _
lemma rho_Dg (e : ℕ∞) : rho e Dg = if e = ⊤ then 1 else 0 := by
  unfold rho; split_ifs
  · exact diagM_Dg
  · exact block_Dg _

lemma rho_cont (f : Z →ᵇ ℝ) : Continuous (fun e : ℕ∞ => ∫ p, f p ∂(rho e)) := by
  rw [continuous_iff_continuousAt]; intro e
  induction e using ENat.recTopCoe with
  | top =>
    rw [ContinuousAt, nhds_top_basis.tendsto_left_iff]
    intro U hU
    have h := block_tendsto f hU
    rw [Filter.mem_map, Filter.mem_atTop_sets] at h
    obtain ⟨N, hN⟩ := h
    refine ⟨N, ENat.natCast_lt_top N, fun e he => ?_⟩
    induction e using ENat.recTopCoe with
    | top => simp only [rho_top]; exact mem_of_mem_nhds (by rw [← rho_top]; exact hU)
    | coe m =>
      have : N ≤ m := by simp only [mem_Ioi, Nat.cast_lt] at he; omega
      have := hN m this
      simpa [rho_coe] using this
  | coe k =>
    rw [ContinuousAt, ENat.nhds_natCast]; exact tendsto_pure_nhds _ _

def cw (j : ℕ) : ℝ≥0∞ := 2⁻¹ ^ (j+1)

lemma cw_sum : ∑' j, cw j = 1 := by
  simp only [cw, pow_succ, ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

lemma cw_ne_top (j : ℕ) : cw j ≠ ⊤ := by
  unfold cw; exact ENNReal.pow_ne_top (by simp)

def Psi (s : ℕ → ℕ∞) : Measure Z := Measure.sum (fun j => cw j • rho (s j))

lemma Psi_fst (s : ℕ → ℕ∞) : (Psi s).map Prod.fst = lam := by
  rw [Psi, Measure.map_sum measurable_fst.aemeasurable]
  simp_rw [Measure.map_smul, rho_fst]
  ext t ht
  rw [Measure.sum_apply _ ht]
  simp [ENNReal.tsum_mul_right, cw_sum]

lemma Psi_snd (s : ℕ → ℕ∞) : (Psi s).map Prod.snd = lam := by
  rw [Psi, Measure.map_sum measurable_snd.aemeasurable]
  simp_rw [Measure.map_smul, rho_snd]
  ext t ht
  rw [Measure.sum_apply _ ht]
  simp [ENNReal.tsum_mul_right, cw_sum]

instance (s : ℕ → ℕ∞) : IsProbabilityMeasure (Psi s) := by
  constructor
  have := congrArg (fun m : Measure I => m univ) (Psi_fst s)
  rw [Measure.map_apply measurable_fst MeasurableSet.univ] at this
  simpa using this

lemma Psi_integral (f : Z →ᵇ ℝ) (s : ℕ → ℕ∞) :
    ∫ p, f p ∂Psi s = ∑' j, (cw j).toReal * ∫ p, f p ∂rho (s j) := by
  have hi : Integrable f (Psi s) := f.integrable _
  rw [Psi] at hi ⊢
  rw [integral_sum_measure hi]
  simp [integral_smul_measure]

lemma Psi_cont_int (f : Z →ᵇ ℝ) : Continuous (fun s => ∫ p, f p ∂Psi s) := by
  simp_rw [Psi_integral]
  have hs : Summable (fun j => (cw j).toReal) :=
    ENNReal.summable_toReal (by rw [cw_sum]; simp)
  refine continuous_tsum (u := fun j => (cw j).toReal * ‖f‖)
    (fun j => continuous_const.mul ((rho_cont f).comp (continuous_apply j))) (hs.mul_right _) ?_
  intro j s
  rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_integral_le_norm (μ := rho (s j)) f)
    ENNReal.toReal_nonneg

lemma Psi_Dg (s : ℕ → ℕ∞) : Psi s Dg = ∑' j, cw j * rho (s j) Dg := by
  rw [Psi, Measure.sum_apply _ Dg_meas]; rfl

lemma upd_tendsto (s0 : ℕ → ℕ∞) :
    Tendsto (fun p : ℕ × ℕ∞ => Function.update s0 p.1 p.2) (atTop ×ˢ ⊤) (𝓝 s0) := by
  rw [tendsto_pi_nhds]
  intro i
  refine tendsto_const_nhds.congr' ?_
  have : ∀ᶠ p : ℕ × ℕ∞ in atTop ×ˢ ⊤, i < p.1 := (eventually_gt_atTop i).prod_inl _
  filter_upwards [this] with p hp
  rw [Function.update_of_ne (by omega)]

lemma abstract_contra {P P' : Type*} [TopologicalSpace P] [T2Space P] [TopologicalSpace P']
    (ι : P' → P) (hι : Continuous ι) (hinj : Function.Injective ι)
    (Ψ : (ℕ → ℕ∞) → P') (hΨ : Continuous (ι ∘ Ψ)) (G : P' → ℝ) (hG : Continuous G)
    (c : ℕ → ℝ) (hc : ∀ j, c j ≠ 0)
    (hjump : ∀ s j (k : ℕ), G (Ψ (Function.update s j k)) + c j = G (Ψ (Function.update s j ⊤)))
    (K : ℕ → Set P') (hK : ∀ n, IsCompact (K n)) (hcov : ∀ s, ∃ n, Ψ s ∈ K n) : False := by
  let F : ℕ → Set (ℕ → ℕ∞) := fun n => (ι ∘ Ψ) ⁻¹' (ι '' K n)
  have hF : ∀ n, IsClosed (F n) := fun n => ((hK n).image hι).isClosed.preimage hΨ
  have hFU : (⋃ n, F n) = univ := by
    ext s; simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := hcov s
    exact ⟨n, ⟨Ψ s, hn, rfl⟩⟩
  have hmemF : ∀ n s, s ∈ F n → Ψ s ∈ K n := by
    intro n s ⟨x, hx, hxe⟩
    rw [hinj hxe] at hx; exact hx
  obtain ⟨n, s0, hs0⟩ := nonempty_interior_of_iUnion_of_closed hF hFU
  have hev := (upd_tendsto s0).eventually (isOpen_interior.mem_nhds hs0)
  rw [Filter.eventually_prod_iff] at hev
  obtain ⟨pa, hpa, pb, hpb, hall⟩ := hev
  obtain ⟨j, hj⟩ := hpa.exists
  have hupd : ∀ e : ℕ∞, Ψ (Function.update s0 j e) ∈ K n := fun e =>
    hmemF n _ (interior_subset (hall hj (by simpa using hpb e)))
  let a : ℕ → P' := fun k => Ψ (Function.update s0 j (k : ℕ∞))
  let q : P' := Ψ (Function.update s0 j ⊤)
  have hlim : Tendsto (ι ∘ a) atTop (𝓝 (ι q)) := by
    have h1 : Continuous (fun e : ℕ∞ => Function.update s0 j e) :=
      continuous_const.update j continuous_id
    exact ((hΨ.comp h1).tendsto ⊤).comp ENat.tendsto_natCast_nhds_top
  have hle : map a atTop ≤ 𝓟 (K n) := by
    rw [le_principal_iff, mem_map]
    exact Filter.Eventually.of_forall (fun k => hupd k)
  obtain ⟨p, hpK, hp⟩ := (hK n).exists_clusterPt hle
  have hp1 : ClusterPt (ι p) (map (ι ∘ a) atTop) := by
    refine hp.map hι.continuousAt ?_
    rw [← Filter.map_map]; exact tendsto_map
  have hpq : p = q := by
    apply hinj
    exact eq_of_nhds_neBot (hp1.mono hlim)
  have hp2 : ClusterPt (G p) (map (G ∘ a) atTop) := by
    refine hp.map hG.continuousAt ?_
    rw [← Filter.map_map]; exact tendsto_map
  have hGa : G ∘ a = fun _ => G q - c j := by
    funext k; simp only [Function.comp_apply, a, q]; rw [← hjump s0 j k]; ring
  rw [hGa, Filter.map_const, hpq] at hp2
  have := eq_of_nhds_neBot (hp2.mono (pure_le_nhds _))
  exact hc j (by linarith)

def PsiP (s : ℕ → ℕ∞) : ProbabilityMeasure Z := ⟨Psi s, inferInstance⟩

lemma PsiP_coe (s : ℕ → ℕ∞) : ((PsiP s : ProbabilityMeasure Z) : Measure Z) = Psi s := rfl

abbrev TP : TopologicalSpace (ProbabilityMeasure Z) := inferInstance

lemma T2P : @T2Space (ProbabilityMeasure Z) TP := inferInstance

lemma PsiP_cont : @Continuous _ _ _ TP PsiP := by
  refine continuous_iff_continuousAt.2 (fun s => ?_)
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 (fun f => ?_)
  exact (Psi_cont_int f).continuousAt

abbrev TW (T : {t : TopologicalSpace Z // t ≤ instTopologicalSpaceProd})
    (hb : @BorelSpace Z T.1 inferInstance) : TopologicalSpace (ProbabilityMeasure Z) :=
  @ProbabilityMeasure.instTopologicalSpace Z _ T.1 (@BorelSpace.opensMeasurable Z T.1 _ hb)

lemma idcont (T : {t : TopologicalSpace Z // t ≤ instTopologicalSpaceProd})
    (hb : @BorelSpace Z T.1 inferInstance) :
    @Continuous _ _ (TW T hb) TP id := by
  refine (@continuous_iff_continuousAt _ _ (TW T hb) TP id).2 (fun π => ?_)
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 (fun f => ?_)
  have hfc : @Continuous Z ℝ T.1 _ f := @Continuous.comp Z Z ℝ T.1 instTopologicalSpaceProd _ _ _ f.continuous (continuous_id_of_le T.2)
  let f' : @BoundedContinuousFunction Z ℝ T.1 _ :=
    @BoundedContinuousFunction.mk Z ℝ T.1 _ (@ContinuousMap.mk Z ℝ T.1 _ f hfc) f.map_bounded'
  have := @Continuous.continuousAt _ _ (TW T hb) _ _ π
    (@ProbabilityMeasure.continuous_integral_boundedContinuousFunction Z T.1 _
    (@BorelSpace.opensMeasurable Z T.1 _ hb) f')
  exact this

def G (π : ProbabilityMeasure Z) : ℝ := ((π : Measure Z) Dg).toReal

lemma Gcont (T : {t : TopologicalSpace Z // t ≤ instTopologicalSpaceProd})
    (hb : @BorelSpace Z T.1 inferInstance) (hc : IsClosed[T.1] Dg) (ho : IsOpen[T.1] Dg) :
    @Continuous _ ℝ (TW T hb) _ G := by
  let g := @BoundedContinuousFunction.indicator Z T.1 Dg ⟨hc, ho⟩
  have := @ProbabilityMeasure.continuous_integral_boundedContinuousFunction Z T.1 _
    (@BorelSpace.opensMeasurable Z T.1 _ hb) g
  convert this using 2 with π
  show _ = ∫ x, Dg.indicator (1 : Z → ℝ) x ∂(π : Measure Z)
  rw [integral_indicator_one Dg_meas]; rfl

lemma cw_ne_zero (j : ℕ) : cw j ≠ 0 := by
  unfold cw; exact pow_ne_zero _ (by simp)

lemma cw_real_ne (j : ℕ) : (cw j).toReal ≠ 0 :=
  (ENNReal.toReal_pos (cw_ne_zero j) (cw_ne_top j)).ne'

lemma jump (s : ℕ → ℕ∞) (j k : ℕ) :
    G (PsiP (Function.update s j k)) + (cw j).toReal = G (PsiP (Function.update s j ⊤)) := by
  have h : Psi (Function.update s j ⊤) Dg = Psi (Function.update s j k) Dg + cw j := by
    rw [Psi_Dg, Psi_Dg]
    have : ∀ i, cw i * rho (Function.update s j ⊤ i) Dg
        = cw i * rho (Function.update s j k i) Dg + (if i = j then cw j else 0) := by
      intro i
      by_cases hi : i = j
      · subst hi; simp [rho_Dg]
      · simp [hi]
    rw [tsum_congr this, ENNReal.tsum_add, tsum_ite_eq]
  unfold G
  rw [PsiP_coe, PsiP_coe, h, ENNReal.toReal_add (measure_ne_top _ _) (cw_ne_top j)]

lemma final (T : {t : TopologicalSpace Z // t ≤ instTopologicalSpaceProd})
    (hb : @BorelSpace Z T.1 inferInstance) (hc : IsClosed[T.1] Dg) (ho : IsOpen[T.1] Dg)
    (K : ℕ → Set (ProbabilityMeasure Z)) (hK : ∀ n, @IsCompact _ (TW T hb) (K n))
    (hU : OMA.S_mo_450876.couplings (⟨lam, inferInstance⟩ : ProbabilityMeasure I)
      (⟨lam, inferInstance⟩ : ProbabilityMeasure I) = ⋃ n, K n) : False := by
  have hcov : ∀ s, ∃ n, PsiP s ∈ K n := by
    intro s
    have : PsiP s ∈ OMA.S_mo_450876.couplings (⟨lam, inferInstance⟩ : ProbabilityMeasure I)
      (⟨lam, inferInstance⟩ : ProbabilityMeasure I) := ⟨Psi_fst s, Psi_snd s⟩
    rw [hU, mem_iUnion] at this
    exact this
  exact @abstract_contra (ProbabilityMeasure Z) (ProbabilityMeasure Z) TP T2P (TW T hb) id
    (idcont T hb) Function.injective_id PsiP PsiP_cont G (Gcont T hb hc ho)
    (fun j => (cw j).toReal) cw_real_ne jump K hK hcov

end OMAD

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450876.main) := by
  intro H
  obtain ⟨t', hle, hpol, hc, ho⟩ := OMAD.Dg_closed.isClopenable
  have hb := @borel_of_le OMAD.Z instTopologicalSpaceProd _ _ _ t' hle hpol
  obtain ⟨K, hK, hU⟩ := H unitInterval unitInterval isClosed_Icc isClosed_Icc t' le_rfl hpol hb
    ⟨OMAD.lam, inferInstance⟩ ⟨OMAD.lam, inferInstance⟩
  exact OMAD.final ⟨t', hle⟩ hb hc ho K hK hU
