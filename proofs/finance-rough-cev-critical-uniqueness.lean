import OMAStatements.S_finance_rough_cev_critical_uniqueness

open OMA.S_finance_rough_cev_critical_uniqueness MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace RC

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  {B : ℝ≥0 → Ω → ℝ}

lemma gauss_exp (c : ℝ) (δ : ℝ≥0) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (c*y - c^2*δ/2)) ∂(gaussianReal 0 δ) = 1 := by
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := δ)) c
  have hi := integrable_exp_mul_gaussianReal (μ := 0) (v := δ) c
  have e : ∀ y : ℝ, Real.exp (c*y - c^2*δ/2) = Real.exp (-(c^2*δ/2)) * Real.exp (c*y) := by
    intro y; rw [← Real.exp_add]; ring_nf
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · simp_rw [e]
    rw [integral_const_mul]
    have h' : ∫ y, Real.exp (c*y) ∂(gaussianReal 0 δ) = Real.exp (δ*c^2/2) := by
      simpa [mgf] using h
    rw [h', ← Real.exp_add]
    simp; ring
  · simp_rw [e]; exact hi.const_mul _
  · exact ae_of_all _ fun y => (Real.exp_pos _).le

lemma exp_step (hB : IsBrownianSetup P 𝓕 B) {s t : ℝ≥0} (hst : s ≤ t) (F : Ω → ℝ≥0∞)
    (hF : Measurable[𝓕 s] F) (c : Ω → ℝ) (hc : Measurable[𝓕 s] c) :
    ∫⁻ ω, F ω * ENNReal.ofReal (Real.exp (c ω * (B t ω - B s ω) - (c ω)^2*((t:ℝ)-s)/2)) ∂P
      = ∫⁻ ω, F ω ∂P := by
  have := hB.prob
  have hBm : ∀ u, Measurable (B u) := fun u => (hB.adapted u).mono (𝓕.le u) le_rfl
  set Δ : Ω → ℝ := fun ω => B t ω - B s ω with hΔ
  set Z : Ω → ℝ≥0∞ × ℝ := fun ω => (F ω, c ω) with hZ
  have hΔm : Measurable Δ := (hBm t).sub (hBm s)
  have hZs : Measurable[𝓕 s] Z := hF.prodMk hc
  have hZm : Measurable Z := hZs.mono (𝓕.le s) le_rfl
  have hind : IndepFun Δ Z P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (hB.indep s t hst) hZs.comap_le
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hΔm.aemeasurable hZm.aemeasurable).1 hind
  have hlaw : P.map Δ = gaussianReal 0 (t - s) := by
    have h := (hB.brownian.hasLaw_sub t s).map_eq
    have e : nndist t.1 s.1 = t - s := by
      apply NNReal.coe_injective
      rw [NNReal.coe_sub hst, coe_nndist, Real.dist_eq, abs_of_nonneg]
      · rfl
      · exact sub_nonneg.2 (by exact_mod_cast hst)
    rw [e] at h
    exact h
  let g : ℝ × (ℝ≥0∞ × ℝ) → ℝ≥0∞ := fun q =>
    q.2.1 * ENNReal.ofReal (Real.exp (q.2.2 * q.1 - (q.2.2)^2*((t:ℝ)-s)/2))
  have hg : Measurable g := by fun_prop
  have h1 : ∫⁻ ω, F ω * ENNReal.ofReal (Real.exp (c ω * (B t ω - B s ω) - (c ω)^2*((t:ℝ)-s)/2)) ∂P
      = ∫⁻ q, g q ∂(P.map (fun ω => (Δ ω, Z ω))) := by
    rw [lintegral_map hg (hΔm.prodMk hZm)]
  rw [h1, hmap, lintegral_prod_symm _ hg.aemeasurable, hlaw]
  have h2 : ∀ z : ℝ≥0∞ × ℝ, ∫⁻ y, g (y, z) ∂(gaussianReal 0 (t-s)) = z.1 := by
    intro z
    simp only [g]
    rw [lintegral_const_mul _ (by fun_prop)]
    have := gauss_exp z.2 (t-s)
    rw [NNReal.coe_sub hst] at this
    rw [this, mul_one]
  simp_rw [h2]
  rw [lintegral_map measurable_fst hZm]

lemma grid_exp (hB : IsBrownianSetup P 𝓕 B) (u : ℕ → ℝ≥0) (hu : Monotone u)
    (c : ℕ → Ω → ℝ) (hc : ∀ j, Measurable[𝓕 (u j)] (c j)) (N : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ j ∈ range N, (c j ω * (B (u (j+1)) ω - B (u j) ω)
      - (c j ω)^2*((u (j+1):ℝ)-u j)/2))) ∂P = 1 := by
  have := hB.prob
  induction N with
  | zero => simp
  | succ N ih =>
    rw [← ih]
    simp_rw [sum_range_succ _ N, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine exp_step hB (hu (Nat.le_succ N)) _ ?_ _ (hc N)
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
    refine Finset.measurable_sum _ fun j hj => ?_
    have hj' : j + 1 ≤ N := by simpa using hj
    have m1 : Measurable[𝓕 (u N)] (c j) := (hc j).mono (𝓕.mono (hu (by omega))) le_rfl
    have m2 : Measurable[𝓕 (u N)] (B (u (j+1))) := (hB.adapted _).mono (𝓕.mono (hu hj')) le_rfl
    have m3 : Measurable[𝓕 (u N)] (B (u j)) := (hB.adapted _).mono (𝓕.mono (hu (by omega))) le_rfl
    exact (m1.mul (m2.sub m3)).sub (((m1.pow_const 2).mul_const _).div_const _)

lemma exists_grid (S : Finset ℝ≥0) : ∃ (u : ℕ → ℝ≥0) (N : ℕ), Monotone u ∧
    (∀ j, u j ≤ S.sup id) ∧ ∀ x ∈ S, ∃ j ≤ N, u j = x := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 0, 0, monotone_const, by simp, by simp⟩
  | insert a S hS ih =>
    obtain ⟨u, N, hu, hb, hx⟩ := ih
    have hle : S.sup id ≤ a := Finset.sup_le fun x hx => (hS x hx).le
    have hsup : (insert a S).sup id = a := by simp [Finset.sup_insert, hle]
    refine ⟨fun j => if j ≤ N then u j else a, N+1, ?_, ?_, ?_⟩
    · intro i j hij
      dsimp only
      split_ifs with h1 h2 h2
      · exact hu hij
      · exact (hb i).trans hle
      · omega
      · exact le_rfl
    · intro j
      rw [hsup]
      dsimp only
      split_ifs
      · exact (hb j).trans hle
      · exact le_rfl
    · intro x hxS
      rcases Finset.mem_insert.1 hxS with rfl | h
      · exact ⟨N+1, le_rfl, by simp⟩
      · obtain ⟨j, hj, e⟩ := hx x h
        exact ⟨j, by omega, by simp [hj, e]⟩

lemma ind_split (u : ℕ → ℝ≥0) (hu : Monotone u) (p q : ℕ) (hpq : p ≤ q) (a s : ℝ) :
    (Set.Ioc (u p : ℝ) (u q)).indicator (fun _ => a) s
      = ∑ j ∈ Ico p q, (Set.Ioc (u j : ℝ) (u (j+1))).indicator (fun _ => a) s := by
  induction q, hpq using Nat.le_induction with
  | base => simp
  | succ q hq ih =>
    rw [Finset.sum_Ico_succ_top hq, ← ih]
    have h1 : (u p : ℝ) ≤ u q := by exact_mod_cast hu hq
    have h2 : (u q : ℝ) ≤ u (q+1) := by exact_mod_cast hu (Nat.le_succ q)
    simp only [Set.indicator, Set.mem_Ioc]
    split_ifs <;> first | (simp; done) | (exfalso; grind)

/-- Grid form of an elementary integrand, and its exponential inequality. -/
lemma simple_exp (hB : IsBrownianSetup P 𝓕 B) (V : SimpleProcess 𝓕) :
    ∃ q : Ω → ℝ, Measurable q ∧ (∀ ω, 0 ≤ q ω) ∧
      (∀ ω, ∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal ((V.val s ω)^2) = ENNReal.ofReal (q ω)) ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp (V.integ B ω - q ω / 2)) ∂P = 1 := by
  obtain ⟨u, N, hu, -, hx⟩ := exists_grid (univ.image V.l ∪ univ.image V.r)
  have hl : ∀ i, ∃ j ≤ N, u j = V.l i := fun i => hx _ (by simp)
  have hr : ∀ i, ∃ j ≤ N, u j = V.r i := fun i => hx _ (by simp)
  choose p hpN hp using hl
  choose q' hqN hq' using hr
  -- make p ≤ q
  let q : Fin V.n → ℕ := fun i => max (p i) (q' i)
  have hq : ∀ i, u (q i) = V.r i := by
    intro i
    rcases le_total (p i) (q' i) with h | h
    · simp [q, h, hq']
    · have h1 : u (q' i) ≤ u (p i) := hu h
      have h2 := V.le i
      simp only [q, max_eq_left h]
      rw [hq', hp] at h1
      rw [hp]
      exact le_antisymm h2 h1
  have hpq : ∀ i, p i ≤ q i := fun i => le_max_left _ _
  have hqN' : ∀ i, q i ≤ N := fun i => max_le (hpN i) (hqN i)
  let c : ℕ → Ω → ℝ := fun j ω => ∑ i, if p i ≤ j ∧ j < q i then V.coef i ω else 0
  have hc : ∀ j, Measurable[𝓕 (u j)] (c j) := by
    intro j
    refine Finset.measurable_sum _ fun i _ => ?_
    by_cases h : p i ≤ j ∧ j < q i
    · simp only [h, and_self, if_true]
      refine (V.meas i).mono (𝓕.mono ?_) le_rfl
      rw [← hp]; exact hu h.1
    · simp only [h, if_false]; exact measurable_const
  have hsw : ∀ (g : ℕ → ℝ) (ω : Ω), ∑ j ∈ range N, c j ω * g j
      = ∑ i, V.coef i ω * ∑ j ∈ Ico (p i) (q i), g j := by
    intro g ω
    simp only [c, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    have : Ico (p i) (q i) = (range N).filter (fun j => p i ≤ j ∧ j < q i) := by
      ext j; simp only [mem_Ico, mem_filter, mem_range]
      have := hqN' i
      constructor <;> intro h <;> omega
    rw [this, sum_filter]
    exact sum_congr rfl fun j _ => by split_ifs <;> simp
  have hint : ∀ ω, V.integ B ω = ∑ j ∈ range N, c j ω * (B (u (j+1)) ω - B (u j) ω) := by
    intro ω
    rw [hsw]
    unfold SimpleProcess.integ
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_Ico_sub (fun j => B (u j) ω) (hpq i), hq, hp]
  have hval : ∀ s ω, V.val s ω
      = ∑ j ∈ range N, (Set.Ioc (u j : ℝ) (u (j+1))).indicator (fun _ => c j ω) s := by
    intro s ω
    have h1 : ∀ j, (Set.Ioc (u j : ℝ) (u (j+1))).indicator (fun _ => c j ω) s
        = c j ω * (Set.Ioc (u j : ℝ) (u (j+1))).indicator (fun _ => (1:ℝ)) s := by
      intro j; simp only [Set.indicator]; split_ifs <;> simp
    simp_rw [h1]
    rw [hsw]
    unfold SimpleProcess.val
    refine sum_congr rfl fun i _ => ?_
    rw [← ind_split u hu _ _ (hpq i), hp, hq]
    simp only [Set.indicator]; split_ifs <;> simp
  have hsq : ∀ s ω, (V.val s ω)^2
      = ∑ j ∈ range N, (Set.Ioc (u j : ℝ) (u (j+1))).indicator (fun _ => (c j ω)^2) s := by
    intro s ω
    rw [hval, sq, sum_mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [sum_eq_single_of_mem j hj]
    · simp only [Set.indicator]; split_ifs <;> simp [sq]
    · intro k _ hkj
      simp only [Set.indicator, Set.mem_Ioc]
      split_ifs with h1 h2 <;> try simp
      exfalso
      rcases lt_or_gt_of_ne hkj with h | h
      · have : (u (k+1) : ℝ) ≤ u j := by exact_mod_cast hu h
        linarith [h1.1, h2.2]
      · have : (u (j+1) : ℝ) ≤ u k := by exact_mod_cast hu h
        linarith [h1.2, h2.1]
  refine ⟨fun ω => ∑ j ∈ range N, (c j ω)^2*((u (j+1):ℝ)-u j), ?_, ?_, ?_, ?_⟩
  · refine Finset.measurable_sum _ fun j _ => ?_
    exact (((hc j).mono (𝓕.le _) le_rfl).pow_const 2).mul_const _
  · intro ω
    refine sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (sub_nonneg.2 ?_)
    exact_mod_cast hu (Nat.le_succ j)
  · intro ω
    simp_rw [hsq]
    have h0 : ∀ s, ENNReal.ofReal (∑ j ∈ range N,
        (Set.Ioc (u j : ℝ) (u (j+1))).indicator (fun _ => (c j ω)^2) s)
        = ∑ j ∈ range N, (Set.Ioc (u j : ℝ) (u (j+1))).indicator
          (fun _ => ENNReal.ofReal ((c j ω)^2)) s := by
      intro s
      rw [ENNReal.ofReal_sum_of_nonneg]
      · refine sum_congr rfl fun j _ => ?_
        simp only [Set.indicator]; split_ifs <;> simp
      · intro j _; exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
    simp_rw [h0]
    rw [lintegral_finsetSum _ (fun j _ => measurable_const.indicator measurableSet_Ioc),
      ENNReal.ofReal_sum_of_nonneg]
    · refine sum_congr rfl fun j _ => ?_
      rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        lintegral_const, Set.inter_eq_left.2, ENNReal.ofReal_mul (sq_nonneg _)]
      · simp
      · intro s hs
        exact lt_of_le_of_lt (u j).2 hs.1
    · intro j _
      refine mul_nonneg (sq_nonneg _) (sub_nonneg.2 ?_)
      exact_mod_cast hu (Nat.le_succ j)
  · rw [← grid_exp hB u hu c hc N]
    refine lintegral_congr fun ω => ?_
    rw [hint, sum_sub_distrib, sum_div]


/-! ### General Itô integrals -/

/-- Squared `L²(0,∞)` size. -/
noncomputable def qv (G : ℝ → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal ((G s ω)^2)

lemma val_meas (V : SimpleProcess 𝓕) : Measurable (Function.uncurry V.val) := by
  unfold SimpleProcess.val Function.uncurry
  refine Finset.measurable_sum _ fun i _ => ?_
  have h : (fun a : ℝ × Ω => (Set.Ioc (V.l i : ℝ) (V.r i)).indicator (fun _ => V.coef i a.2) a.1)
      = (Prod.fst ⁻¹' (Set.Ioc (V.l i : ℝ) (V.r i))).indicator (fun a : ℝ × Ω => V.coef i a.2) := by
    ext a; simp [Set.indicator]
  rw [h]
  exact (((V.meas i).mono (𝓕.le _) le_rfl).comp measurable_snd).indicator
    (measurable_fst measurableSet_Ioc)

lemma val_meas' (V : SimpleProcess 𝓕) (ω : Ω) : Measurable (fun s => V.val s ω) :=
  (val_meas V).comp (measurable_id.prodMk measurable_const)

lemma integ_meas (hB : IsBrownianSetup P 𝓕 B) (V : SimpleProcess 𝓕) :
    Measurable (V.integ B) := by
  unfold SimpleProcess.integ
  refine Finset.measurable_sum _ fun i _ => ?_
  exact ((V.meas i).mono (𝓕.le _) le_rfl).mul
    (((hB.adapted _).mono (𝓕.le _) le_rfl).sub ((hB.adapted _).mono (𝓕.le _) le_rfl))

/-- Multiplication of an elementary integrand by a sufficiently early random factor. -/
def smulF (V : SimpleProcess 𝓕) (η : Ω → ℝ) (h : ∀ i, Measurable[𝓕 (V.l i)] η) :
    SimpleProcess 𝓕 where
  n := V.n
  l := V.l
  r := V.r
  le := V.le
  coef := fun i ω => η ω * V.coef i ω
  meas := fun i => (h i).mul (V.meas i)

lemma smulF_val (V : SimpleProcess 𝓕) (η : Ω → ℝ) (h) (s ω) :
    (smulF V η h).val s ω = η ω * V.val s ω := by
  simp only [smulF, SimpleProcess.val, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Set.indicator]; split_ifs <;> simp

lemma smulF_integ (V : SimpleProcess 𝓕) (η : Ω → ℝ) (h) (ω) :
    (smulF V η h).integ B ω = η ω * V.integ B ω := by
  simp only [smulF, SimpleProcess.integ, mul_sum]
  exact sum_congr rfl fun i _ => by ring

def addS (V W : SimpleProcess 𝓕) : SimpleProcess 𝓕 where
  n := V.n + W.n
  l := Fin.append V.l W.l
  r := Fin.append V.r W.r
  le := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using V.le i
    · simpa using W.le i
  coef := Fin.append V.coef W.coef
  meas := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, Fin.append_left]; exact V.meas i
    · rw [Fin.append_right, Fin.append_right]; exact W.meas i

lemma addS_val (V W : SimpleProcess 𝓕) (s ω) : (addS V W).val s ω = V.val s ω + W.val s ω := by
  change ∑ i : Fin (V.n + W.n), (Set.Ioc ((Fin.append V.l W.l i : ℝ≥0) : ℝ)
    ((Fin.append V.r W.r i : ℝ≥0) : ℝ)).indicator (fun _ => Fin.append V.coef W.coef i ω) s = _
  rw [Fin.sum_univ_add]
  simp [SimpleProcess.val]

lemma addS_integ (V W : SimpleProcess 𝓕) (ω) :
    (addS V W).integ B ω = V.integ B ω + W.integ B ω := by
  change ∑ i : Fin (V.n + W.n), Fin.append V.coef W.coef i ω *
    (B (Fin.append V.r W.r i) ω - B (Fin.append V.l W.l i) ω) = _
  rw [Fin.sum_univ_add]
  simp [SimpleProcess.integ]

lemma ofReal_sq_add (x y : ℝ) :
    ENNReal.ofReal ((x+y)^2) ≤ 2 * ENNReal.ofReal (x^2) + 2 * ENNReal.ofReal (y^2) := by
  have h2 : (2:ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (x-y)])

lemma lint_sq_add {f g : ℝ → ℝ} (hf : Measurable f) :
    ∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal ((f s + g s)^2)
      ≤ 2 * (∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal ((f s)^2))
        + 2 * (∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal ((g s)^2)) := by
  rw [← lintegral_const_mul' _ _ (by simp), ← lintegral_const_mul' _ _ (by simp),
    ← lintegral_add_left (by fun_prop)]
  exact lintegral_mono fun s => ofReal_sq_add _ _

lemma ito_seq {G : ℝ → Ω → ℝ} {I : Ω → ℝ} (hI : IsItoIntegral P 𝓕 B G I) :
    ∃ V : ℕ → SimpleProcess 𝓕, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (((V n).val s ω - G s ω) ^ 2)
        < ENNReal.ofReal ((1/2)^n) ∧ |(V n).integ B ω - I ω| < (1/2)^n := by
  have h := fun n : ℕ => hI (ENNReal.ofReal ((1/2)^n)) (by simp)
  choose V h1 h2 using h
  have hs : ∑' n : ℕ, ENNReal.ofReal ((1/2 : ℝ)^n) ≠ ⊤ :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).tsum_ofReal_ne_top
  have a1 := ae_eventually_notMem (ne_top_of_le_ne_top hs (ENNReal.tsum_le_tsum h1))
  have a2 := ae_eventually_notMem (ne_top_of_le_ne_top hs (ENNReal.tsum_le_tsum h2))
  refine ⟨V, ?_⟩
  filter_upwards [a1, a2] with ω w1 w2
  filter_upwards [w1, w2] with n n1 n2
  simp only [Set.mem_ofPred_eq, not_le] at n1 n2
  exact ⟨n1, (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 n2⟩

lemma ito_exp (hB : IsBrownianSetup P 𝓕 B) {G : ℝ → Ω → ℝ} {I : Ω → ℝ}
    (hG : ∀ ω, Measurable fun s => G s ω) (hI : IsItoIntegral P 𝓕 B G I)
    {E : Set Ω} (hE : MeasurableSet E) (q : Ω → ℝ) (hq0 : ∀ ω ∈ E, 0 ≤ q ω)
    (hq : ∀ ω ∈ E, qv G ω ≤ ENNReal.ofReal (q ω)) :
    ∫⁻ ω in E, ENNReal.ofReal (Real.exp (I ω - q ω)) ∂P ≤ 1 := by
  obtain ⟨V, hV⟩ := ito_seq hI
  choose Q hQm hQ0 hQ hQe using fun n => simple_exp hB (V n)
  let f : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal (Real.exp ((V n).integ B ω - Q n ω / 2))
  have hfm : ∀ n, Measurable (f n) := fun n =>
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((integ_meas hB (V n)).sub ((hQm n).div_const _)))
  have key : ∀ᵐ ω ∂(P.restrict E), ENNReal.ofReal (Real.exp (I ω - q ω))
      ≤ liminf (fun n => f n ω) atTop := by
    rw [ae_restrict_iff' hE]
    filter_upwards [hV] with ω hω hωE
    have hpow : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (I ω - q ω - 2*(1/2)^n)))
        atTop (𝓝 (ENNReal.ofReal (Real.exp (I ω - q ω)))) := by
      refine (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ?_)
      simpa using tendsto_const_nhds.sub (hpow.const_mul 2)
    rw [← hlim.liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards [hω] with n hn
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h1 : ENNReal.ofReal (Q n ω) ≤ ENNReal.ofReal (2*(1/2)^n + 2 * q ω) := by
      rw [← hQ]
      have e : ∀ s, (V n).val s ω = ((V n).val s ω - G s ω) + G s ω := fun s => by ring
      calc ∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal (((V n).val s ω)^2)
          = ∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal ((((V n).val s ω - G s ω) + G s ω)^2) := by
            simp
        _ ≤ _ := lint_sq_add ((val_meas' (V n) ω).sub (hG ω))
        _ ≤ 2 * ENNReal.ofReal ((1/2)^n) + 2 * ENNReal.ofReal (q ω) := by
            gcongr
            · exact hn.1.le
            · exact hq ω hωE
        _ = _ := by
            have h2 : (2:ℝ≥0∞) = ENNReal.ofReal 2 := by simp
            rw [h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_add (by positivity) (by linarith [hq0 ω hωE])]
    have h2 := (ENNReal.ofReal_le_ofReal_iff
      (by have := hq0 ω hωE; positivity)).1 h1
    have h3 := (abs_lt.1 hn.2).1
    have : (0:ℝ) < (1/2)^n := by positivity
    linarith
  calc ∫⁻ ω in E, ENNReal.ofReal (Real.exp (I ω - q ω)) ∂P
      ≤ ∫⁻ ω in E, liminf (fun n => f n ω) atTop ∂P := lintegral_mono_ae key
    _ ≤ liminf (fun n => ∫⁻ ω in E, f n ω ∂P) atTop := lintegral_liminf_le hfm
    _ ≤ liminf (fun _ : ℕ => (1:ℝ≥0∞)) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
        exact (setLIntegral_le_lintegral _ _).trans (hQe n).le
    _ = 1 := by simp

lemma ito_smul {G : ℝ → Ω → ℝ} {I : Ω → ℝ} (a : ℝ) (hI : IsItoIntegral P 𝓕 B G I) :
    IsItoIntegral P 𝓕 B (fun s ω => a * G s ω) (fun ω => a * I ω) := by
  intro ε hε
  set K : ℝ≥0∞ := ENNReal.ofReal (a^2) + ENNReal.ofReal |a| + 1 with hK
  have hK1 : 1 ≤ K := le_add_self
  have hKt : K ≠ ⊤ := by simp [hK]
  have hK0 : K ≠ 0 := (zero_lt_one.trans_le hK1).ne'
  obtain ⟨V, h1, h2⟩ := hI (ε / K) (ENNReal.div_pos hε.ne' hKt)
  have hle : ε / K ≤ ε := ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' hK1)
  refine ⟨smulF V (fun _ => a) (fun _ => measurable_const), ?_, ?_⟩
  · refine (measure_mono ?_).trans (h1.trans hle)
    intro ω hω
    simp only [Set.mem_ofPred_eq, smulF_val] at hω ⊢
    refine ENNReal.div_le_of_le_mul (hω.trans ?_)
    have e : ∀ s, ENNReal.ofReal ((a * V.val s ω - a * G s ω)^2)
        = ENNReal.ofReal (a^2) * ENNReal.ofReal ((V.val s ω - G s ω)^2) := fun s => by
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]; ring_nf
    simp_rw [e]
    rw [lintegral_const_mul' _ _ (by simp), mul_comm]
    gcongr
    rw [hK, add_assoc]; exact le_self_add
  · refine (measure_mono ?_).trans (h2.trans hle)
    intro ω hω
    simp only [Set.mem_ofPred_eq, smulF_integ] at hω ⊢
    refine ENNReal.div_le_of_le_mul (hω.trans ?_)
    rw [← mul_sub, abs_mul, ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
    gcongr
    rw [hK, add_comm (ENNReal.ofReal (a^2)), add_assoc]; exact le_self_add

lemma ito_add {G G' : ℝ → Ω → ℝ} {I I' : Ω → ℝ} (hG : ∀ ω, Measurable fun s => G s ω)
    (hI : IsItoIntegral P 𝓕 B G I) (hI' : IsItoIntegral P 𝓕 B G' I') :
    IsItoIntegral P 𝓕 B (fun s ω => G s ω + G' s ω) (fun ω => I ω + I' ω) := by
  intro ε hε
  by_cases hεt : ε = ⊤
  · obtain ⟨V, -, -⟩ := hI 1 one_pos
    exact ⟨V, by simp [hεt], by simp [hεt]⟩
  have h4 : 0 < ε / 4 := ENNReal.div_pos hε.ne' (by simp)
  obtain ⟨V, h1, h2⟩ := hI (ε/4) h4
  obtain ⟨W, h1', h2'⟩ := hI' (ε/4) h4
  have hquarter : ε/4 + ε/4 + (ε/4 + ε/4) = ε := by
    have : ε/4 = ε/2/2 := by
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ← mul_assoc,
        ← ENNReal.mul_inv (by simp) (by simp)]
      norm_num
    rw [this, ENNReal.add_halves, ENNReal.add_halves]
  have hhalf : ε/4 + ε/4 ≤ ε := by
    calc ε/4 + ε/4 ≤ ε/4 + ε/4 + (ε/4 + ε/4) := le_self_add
      _ = ε := hquarter
  have h4t : ε/4 ≠ ⊤ := (ENNReal.div_lt_top hεt (by simp)).ne
  refine ⟨addS V W, ?_, ?_⟩
  · refine (measure_mono ?_).trans ((measure_union_le _ _).trans ((add_le_add h1 h1').trans hhalf))
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, addS_val] at hω ⊢
    by_contra hcon
    push Not at hcon
    have h5 : ∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal
        ((V.val s ω + W.val s ω - (G s ω + G' s ω))^2) < ε := by
      calc _ = ∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal
            (((V.val s ω - G s ω) + (W.val s ω - G' s ω))^2) := by
            refine lintegral_congr fun s => ?_
            ring_nf
        _ ≤ _ := lint_sq_add ((val_meas' V ω).sub (hG ω))
        _ < (ε/4 + ε/4) + (ε/4 + ε/4) := by
            rw [two_mul, two_mul]
            exact ENNReal.add_lt_add (ENNReal.add_lt_add hcon.1 hcon.1)
              (ENNReal.add_lt_add hcon.2 hcon.2)
        _ = ε := hquarter
    exact absurd hω (not_le.2 h5)
  · refine (measure_mono ?_).trans ((measure_union_le _ _).trans ((add_le_add h2 h2').trans hhalf))
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, addS_integ] at hω ⊢
    by_contra hcon
    push Not at hcon
    have h5 : ENNReal.ofReal |V.integ B ω + W.integ B ω - (I ω + I' ω)| < ε := by
      calc _ ≤ ENNReal.ofReal (|V.integ B ω - I ω| + |W.integ B ω - I' ω|) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have := abs_add_le (V.integ B ω - I ω) (W.integ B ω - I' ω)
            refine le_trans (le_of_eq ?_) this
            ring_nf
        _ = _ := ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
        _ < ε/4 + ε/4 := ENNReal.add_lt_add hcon.1 hcon.2
        _ ≤ ε := hhalf
    exact absurd hω (not_le.2 h5)

lemma ito_congr_ae {G : ℝ → Ω → ℝ} {I I' : Ω → ℝ} (h : I =ᵐ[P] I')
    (hI : IsItoIntegral P 𝓕 B G I) : IsItoIntegral P 𝓕 B G I' := by
  intro ε hε
  obtain ⟨V, h1, h2⟩ := hI ε hε
  refine ⟨V, h1, le_trans (measure_mono_ae ?_) h2⟩
  filter_upwards [h] with ω hω hω'
  change ε ≤ _ at hω'
  change ε ≤ _
  rwa [hω]

lemma ito_abs_exp (hB : IsBrownianSetup P 𝓕 B) {G : ℝ → Ω → ℝ} {I : Ω → ℝ}
    (hG : ∀ ω, Measurable fun s => G s ω) (hI : IsItoIntegral P 𝓕 B G I)
    {E : Set Ω} (hE : MeasurableSet E) {w : ℝ} (hw : 0 < w)
    (hq : ∀ ω ∈ E, qv G ω ≤ ENNReal.ofReal (w^2)) (hIm : AEMeasurable I P) :
    ∫⁻ ω in E, ENNReal.ofReal (Real.exp (|I ω| / w)) ∂P ≤ ENNReal.ofReal (2 * Real.exp 1) := by
  have one : ∀ a : ℝ, a^2 = (1/w)^2 →
      ∫⁻ ω in E, ENNReal.ofReal (Real.exp (a * I ω)) ∂P ≤ ENNReal.ofReal (Real.exp 1) := by
    intro a ha
    have h := ito_exp hB (fun ω => (hG ω).const_mul a) (ito_smul a hI) hE (fun _ => 1)
      (fun _ _ => zero_le_one) (by
        intro ω hω
        have e : ∀ s, ENNReal.ofReal ((a * G s ω)^2)
            = ENNReal.ofReal (a^2) * ENNReal.ofReal ((G s ω)^2) := fun s => by
          rw [← ENNReal.ofReal_mul (sq_nonneg _)]; ring_nf
        unfold qv
        simp_rw [e]
        rw [lintegral_const_mul' _ _ (by simp)]
        calc _ ≤ ENNReal.ofReal (a^2) * ENNReal.ofReal (w^2) := by gcongr; exact hq ω hω
          _ = ENNReal.ofReal 1 := by
            rw [← ENNReal.ofReal_mul (sq_nonneg _), ha]; congr 1; field_simp)
    have e : ∀ ω, ENNReal.ofReal (Real.exp (a * I ω))
        = ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (Real.exp (a * I ω - 1)) := fun ω => by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; ring_nf
    simp_rw [e]
    rw [lintegral_const_mul' _ _ (by simp)]
    calc _ ≤ ENNReal.ofReal (Real.exp 1) * 1 := by gcongr
      _ = _ := mul_one _
  calc ∫⁻ ω in E, ENNReal.ofReal (Real.exp (|I ω| / w)) ∂P
      ≤ ∫⁻ ω in E, (ENNReal.ofReal (Real.exp ((1/w) * I ω))
          + ENNReal.ofReal (Real.exp ((-(1/w)) * I ω))) ∂P := by
        refine lintegral_mono fun ω => ?_
        rcases abs_cases (I ω) with ⟨h, -⟩ | ⟨h, -⟩
        · rw [h]
          refine le_trans (le_of_eq ?_) le_self_add
          congr 2; ring
        · rw [h]
          refine le_trans (le_of_eq ?_) le_add_self
          congr 2; ring
    _ = _ + _ := lintegral_add_left' (by
        exact (ENNReal.measurable_ofReal.comp Real.measurable_exp).comp_aemeasurable
          (hIm.restrict.const_mul _)) _
    _ ≤ ENNReal.ofReal (Real.exp 1) + ENNReal.ofReal (Real.exp 1) :=
        add_le_add (one _ rfl) (one _ (by ring))
    _ = _ := by rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

lemma ito_moment (hB : IsBrownianSetup P 𝓕 B) {G : ℝ → Ω → ℝ} {I : Ω → ℝ}
    (hG : ∀ ω, Measurable fun s => G s ω) (hI : IsItoIntegral P 𝓕 B G I)
    {E : Set Ω} (hE : MeasurableSet E) {w : ℝ} (hw : 0 < w)
    (hq : ∀ ω ∈ E, qv G ω ≤ ENNReal.ofReal (w^2)) (hIm : AEMeasurable I P) (n : ℕ) :
    ∫⁻ ω in E, ENNReal.ofReal (|I ω|^n) ∂P
      ≤ ENNReal.ofReal (2 * Real.exp 1 * n.factorial * w^n) := by
  have h := ito_abs_exp hB hG hI hE hw hq hIm
  have hn : (0:ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  calc ∫⁻ ω in E, ENNReal.ofReal (|I ω|^n) ∂P
      ≤ ∫⁻ ω in E, ENNReal.ofReal (n.factorial * w^n)
          * ENNReal.ofReal (Real.exp (|I ω| / w)) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := Real.pow_div_factorial_le_exp (|I ω| / w) (by positivity) n
        rw [div_le_iff₀ hn, div_pow, div_le_iff₀ (by positivity)] at h1
        linarith
    _ = ENNReal.ofReal (n.factorial * w^n)
          * ∫⁻ ω in E, ENNReal.ofReal (Real.exp (|I ω| / w)) ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (n.factorial * w^n) * ENNReal.ofReal (2 * Real.exp 1) := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

lemma ito_simple (V : SimpleProcess 𝓕) : IsItoIntegral P 𝓕 B V.val (V.integ B) := by
  intro ε hε
  exact ⟨V, by simp [hε.ne'], by simp [hε.ne']⟩


/-! ### Existence for continuous adapted integrands -/

lemma dq_meas (V : SimpleProcess 𝓕) {G : ℝ → Ω → ℝ} (hG : Measurable (Function.uncurry G)) :
    Measurable fun ω => ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal ((V.val s ω - G s ω) ^ 2) := by
  have h : Measurable fun a : ℝ × Ω => ENNReal.ofReal ((V.val a.1 a.2 - G a.1 a.2) ^ 2) :=
    ENNReal.measurable_ofReal.comp (((val_meas V).sub hG).pow_const 2)
  exact h.lintegral_prod_left'

lemma small_prob [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ n, Measurable (f n))
    (h : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 0)) {ε : ℝ≥0∞} (hε : 0 < ε)
    {δ : ℝ≥0∞} (hδ : 0 < δ) : ∀ᶠ n in atTop, P {ω | ε ≤ f n ω} ≤ δ := by
  have h1 : Tendsto (fun n => P {ω | ε ≤ f n ω}) atTop (𝓝 (P ∅)) := by
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty
      (fun n => measurableSet_le measurable_const (hf n)) ?_
    filter_upwards [h] with ω hω
    filter_upwards [hω.eventually_lt_const hε] with n hn
    simp [hn]
  rw [measure_empty] at h1
  exact (h1.eventually_lt_const hδ).mono fun n hn => hn.le

lemma ito_of_seq (hB : IsBrownianSetup P 𝓕 B) (V : ℕ → SimpleProcess 𝓕) {G : ℝ → Ω → ℝ}
    (hG : Measurable (Function.uncurry G)) {I : Ω → ℝ} (hI : Measurable I)
    (h1 : ∀ᵐ ω ∂P, Tendsto (fun n => ∫⁻ s in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (((V n).val s ω - G s ω) ^ 2)) atTop (𝓝 0))
    (h2 : ∀ᵐ ω ∂P, Tendsto (fun n => (V n).integ B ω) atTop (𝓝 (I ω))) :
    IsItoIntegral P 𝓕 B G I := by
  have := hB.prob
  intro ε hε
  have a1 := small_prob (fun n => dq_meas (V n) hG) h1 hε hε
  have a2 := small_prob (P := P) (f := fun n ω => ENNReal.ofReal |(V n).integ B ω - I ω|)
    (fun n => ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp ((integ_meas hB (V n)).sub hI))) (by
      filter_upwards [h2] with ω hω
      have h3 : Tendsto (fun n => |(V n).integ B ω - I ω|) atTop (𝓝 0) := by
        have := (hω.sub_const (I ω)).abs
        simpa using this
      have h4 := (ENNReal.continuous_ofReal.tendsto 0).comp h3
      rw [ENNReal.ofReal_zero] at h4
      exact h4) hε hε
  obtain ⟨n, n1, n2⟩ := (a1.and a2).exists
  exact ⟨V n, n1, n2⟩

lemma ito_exists (hB : IsBrownianSetup P 𝓕 B) (V : ℕ → SimpleProcess 𝓕) {G : ℝ → Ω → ℝ}
    (hG : Measurable (Function.uncurry G))
    (h1 : ∀ᵐ ω ∂P, Tendsto (fun n => ∫⁻ s in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (((V n).val s ω - G s ω) ^ 2)) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ ω ∂P, ∃ l, Tendsto (fun n => (V (ns n)).integ B ω) atTop (𝓝 l) := by
  have := hB.prob
  have hG' : ∀ ω, Measurable fun s => G s ω := fun ω =>
    hG.comp (measurable_id.prodMk measurable_const)
  set d : ℕ → Ω → ℝ≥0∞ := fun n ω => ∫⁻ s in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (((V n).val s ω - G s ω) ^ 2) with hd
  have hdm : ∀ n, Measurable (d n) := fun n => dq_meas (V n) hG
  obtain ⟨ns, hns, hP⟩ := extraction_forall_of_eventually
    (P := fun k n => P {ω | ENNReal.ofReal (((1/4 : ℝ)^k)^2/64) ≤ d n ω} ≤ ENNReal.ofReal ((1/2)^k))
    (fun k => small_prob hdm h1 (by simp) (by simp))
  refine ⟨ns, hns, ?_⟩
  -- increments
  let U : ℕ → SimpleProcess 𝓕 := fun k =>
    addS (V (ns (k+1))) (smulF (V (ns k)) (fun _ => -1) (fun _ => measurable_const))
  have hUv : ∀ k s ω, (U k).val s ω = (V (ns (k+1))).val s ω - (V (ns k)).val s ω := by
    intro k s ω; simp only [U, addS_val, smulF_val]; ring
  have hUi : ∀ k ω, (U k).integ B ω = (V (ns (k+1))).integ B ω - (V (ns k)).integ B ω := by
    intro k ω; simp only [U, addS_integ, smulF_integ]; ring
  have hs1 : Summable fun k : ℕ => (1/2 : ℝ)^k :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have b1 : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∉ {ω | ENNReal.ofReal (((1/4 : ℝ)^k)^2/64) ≤ d (ns k) ω} :=
    ae_eventually_notMem (ne_top_of_le_ne_top hs1.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hP))
  let E : ℕ → Set Ω := fun k => {ω | qv (U k).val ω ≤ ENNReal.ofReal (((1/4 : ℝ)^k)^2)}
  have hEm : ∀ k, MeasurableSet (E k) := by
    intro k
    have h : Measurable (qv (U k).val) := by
      have h : Measurable fun a : ℝ × Ω => ENNReal.ofReal (((U k).val a.1 a.2) ^ 2) :=
        ENNReal.measurable_ofReal.comp ((val_meas (U k)).pow_const 2)
      exact h.lintegral_prod_left'
    exact measurableSet_le h measurable_const
  have b2 : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∈ E k := by
    filter_upwards [b1] with ω hω
    filter_upwards [hω, (tendsto_add_atTop_nat 1).eventually hω] with k k1 k2
    simp only [Set.mem_ofPred_eq, not_le] at k1 k2
    change qv (U k).val ω ≤ _
    have e : qv (U k).val ω = ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal
        ((((V (ns (k+1))).val s ω - G s ω) + -((V (ns k)).val s ω - G s ω))^2) := by
      unfold qv
      refine lintegral_congr fun s => ?_
      rw [hUv]; ring_nf
    rw [e]
    refine (lint_sq_add ((val_meas' _ ω).sub (hG' ω))).trans ?_
    simp only [neg_sq]
    have h2 : (2:ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    calc _ ≤ 2 * ENNReal.ofReal (((1/4 : ℝ)^(k+1))^2/64) + 2 * ENNReal.ofReal (((1/4 : ℝ)^k)^2/64) := by
          gcongr
          exact k2.le
      _ = ENNReal.ofReal (2 * (((1/4 : ℝ)^(k+1))^2/64) + 2 * (((1/4 : ℝ)^k)^2/64)) := by
          rw [h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [pow_succ (1/4 : ℝ) k]
          nlinarith [sq_nonneg ((1/4 : ℝ)^k)]
  have b3 : ∀ k, P (E k ∩ {ω | (1/2 : ℝ)^k ≤ |(U k).integ B ω|})
      ≤ ENNReal.ofReal (2 * Real.exp 1 * (1/2)^k) := by
    intro k
    have h := ito_abs_exp hB (fun ω => val_meas' (U k) ω) (ito_simple (U k)) (hEm k)
      (w := (1/4 : ℝ)^k) (by positivity) (fun ω hω => hω) (integ_meas hB _).aemeasurable
    have hm : MeasurableSet {ω | (1/2 : ℝ)^k ≤ |(U k).integ B ω|} :=
      measurableSet_le measurable_const (continuous_abs.measurable.comp (integ_meas hB _))
    have h3 : ENNReal.ofReal (2^k) * P (E k ∩ {ω | (1/2 : ℝ)^k ≤ |(U k).integ B ω|})
        ≤ ENNReal.ofReal (2 * Real.exp 1) := by
      refine le_trans ?_ h
      rw [← setLIntegral_const]
      refine (setLIntegral_mono' ((hEm k).inter hm) fun ω hω => ?_).trans
        (lintegral_mono_set Set.inter_subset_left)
      refine ENNReal.ofReal_le_ofReal ?_
      have h5 : (2:ℝ)^k ≤ |(U k).integ B ω| / (1/4)^k := by
        rw [le_div_iff₀ (by positivity)]
        refine le_trans (le_of_eq ?_) hω.2
        rw [← mul_pow]; norm_num
      linarith [Real.add_one_le_exp (|(U k).integ B ω| / (1/4)^k)]
    have h2 : (0:ℝ) < 2^k := by positivity
    have h6 : P (E k ∩ {ω | (1/2 : ℝ)^k ≤ |(U k).integ B ω|})
        = ENNReal.ofReal ((1/2)^k) * (ENNReal.ofReal (2^k)
          * P (E k ∩ {ω | (1/2 : ℝ)^k ≤ |(U k).integ B ω|})) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
      norm_num
    rw [h6]
    calc _ ≤ ENNReal.ofReal ((1/2)^k) * ENNReal.ofReal (2 * Real.exp 1) := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
  have b4 := ae_eventually_notMem (ne_top_of_le_ne_top
    ((hs1.mul_left (2 * Real.exp 1)).tsum_ofReal_ne_top) (ENNReal.tsum_le_tsum b3))
  filter_upwards [b2, b4] with ω w1 w2
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist ?_)
  refine Summable.of_norm_bounded_eventually_nat hs1 ?_
  filter_upwards [w1, w2] with k k1 k2
  have : |(U k).integ B ω| < (1/2 : ℝ)^k := by
    by_contra hcon
    exact k2 ⟨k1, not_lt.1 hcon⟩
  rw [Real.norm_of_nonneg dist_nonneg, dist_comm, Real.dist_eq, ← hUi]
  exact this.le

/-- Riemann approximations of `1_(σ,ρ] H`. -/
noncomputable def riem (H : ℝ≥0 → Ω → ℝ) (hH : ∀ t, Measurable[𝓕 t] (H t)) (σ δ : ℝ≥0) (n : ℕ) :
    SimpleProcess 𝓕 where
  n := n
  l := fun i => σ + i * δ
  r := fun i => σ + (i+1) * δ
  le := fun i => by gcongr; exact le_self_add
  coef := fun i => H (σ + i * δ)
  meas := fun i => hH _

lemma riem_val (H : ℝ≥0 → Ω → ℝ) (hH : ∀ t, Measurable[𝓕 t] (H t)) (σ δ : ℝ≥0) (n : ℕ)
    (s : ℝ) (ω : Ω) :
    (s ∉ Set.Ioc (σ : ℝ) (σ + n * δ) → (riem (𝓕 := 𝓕) H hH σ δ n).val s ω = 0) ∧
    (s ∈ Set.Ioc (σ : ℝ) (σ + n * δ) → ∃ r : ℝ≥0, σ ≤ r ∧ (r : ℝ) < s ∧ s ≤ r + δ ∧
      (riem (𝓕 := 𝓕) H hH σ δ n).val s ω = H r ω) := by
  let u : ℕ → ℝ≥0 := fun j => σ + j * δ
  have hu : Monotone u := fun i j hij => by
    simp only [u]; gcongr
  have e : (riem (𝓕 := 𝓕) H hH σ δ n).val s ω
      = ∑ j ∈ range n, (Set.Ioc (u j : ℝ) (u (j+1))).indicator (fun _ => H (u j) ω) s := by
    rw [Finset.sum_range]
    change ∑ i : Fin n, _ = _
    refine sum_congr rfl fun i _ => ?_
    simp [riem, u]
  have h1 := ind_split u hu 0 n (Nat.zero_le _) 1 s
  rw [Nat.Ico_zero_eq_range] at h1
  have hu0 : (u 0 : ℝ) = σ := by simp [u]
  have hun : (u n : ℝ) = σ + n * δ := by simp [u]
  rw [hu0, hun] at h1
  constructor
  · intro hs
    rw [Set.indicator_of_notMem hs] at h1
    rw [e]
    refine sum_eq_zero fun j hj => ?_
    have h2 := (sum_eq_zero_iff_of_nonneg (fun j _ =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) s)).1 h1.symm j hj
    by_contra hcon
    have h3 := Set.mem_of_indicator_ne_zero hcon
    rw [Set.indicator_of_mem h3] at h2
    exact one_ne_zero h2
  · intro hs
    rw [Set.indicator_of_mem hs] at h1
    obtain ⟨j, hj, hj'⟩ := exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero)
    have h3 := Set.mem_of_indicator_ne_zero hj'
    refine ⟨u j, by simp [u], h3.1, ?_, ?_⟩
    · refine h3.2.trans (le_of_eq ?_)
      simp [u]; ring
    · rw [e, sum_eq_single_of_mem j hj, Set.indicator_of_mem h3]
      intro k _ hkj
      refine Set.indicator_of_notMem ?_ _
      intro h2
      rcases lt_or_gt_of_ne hkj with h | h
      · have : (u (k+1) : ℝ) ≤ u j := by exact_mod_cast hu h
        linarith [h3.1, h2.2]
      · have : (u (j+1) : ℝ) ≤ u k := by exact_mod_cast hu h
        linarith [h3.2, h2.1]

/-- `1_(σ,ρ] H` as an integrand on the real line. -/
noncomputable def stepG (H : ℝ≥0 → Ω → ℝ) (σ ρ : ℝ≥0) (s : ℝ) (ω : Ω) : ℝ :=
  (Set.Ioc (σ : ℝ) ρ).indicator (fun s => H s.toNNReal ω) s

lemma H_joint (H : ℝ≥0 → Ω → ℝ) (hc : ∀ ω, Continuous fun t => H t ω)
    (hm : ∀ t, Measurable (H t)) : Measurable fun a : ℝ × Ω => H a.1.toNNReal a.2 := by
  have h : Measurable (Function.uncurry H) :=
    measurable_uncurry_of_continuous_of_measurable hc hm
  exact h.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)

lemma stepG_meas (H : ℝ≥0 → Ω → ℝ) (hc : ∀ ω, Continuous fun t => H t ω)
    (hm : ∀ t, Measurable (H t)) (σ ρ : ℝ≥0) : Measurable (Function.uncurry (stepG H σ ρ)) := by
  have e : Function.uncurry (stepG H σ ρ) = (Prod.fst ⁻¹' (Set.Ioc (σ:ℝ) ρ)).indicator
      (fun a : ℝ × Ω => H a.1.toNNReal a.2) := by
    ext a; simp [stepG, Set.indicator, Function.uncurry]
  rw [e]
  exact (H_joint H hc hm).indicator (measurable_fst measurableSet_Ioc)

lemma step_ito (hB : IsBrownianSetup P 𝓕 B) (H : ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous fun t => H t ω) (hH : ∀ t, Measurable[𝓕 t] (H t))
    {σ ρ : ℝ≥0} (hσρ : σ ≤ ρ) :
    ∃ I : Ω → ℝ, Measurable[𝓕 ρ] I ∧ ∀ η : Ω → ℝ, Measurable[𝓕 σ] η →
      IsItoIntegral P 𝓕 B (fun s ω => η ω * stepG H σ ρ s ω) (fun ω => η ω * I ω) := by
  have := hB.prob
  have hm : ∀ t, Measurable (H t) := fun t => (hH t).mono (𝓕.le t) le_rfl
  let V : ℕ → SimpleProcess 𝓕 := fun n => riem H hH σ ((ρ - σ) / (n+1)) (n+1)
  have hend : ∀ n : ℕ, (σ : ℝ) + ((n+1 : ℕ) : ℝ) * (((ρ - σ) / (n+1) : ℝ≥0) : ℝ) = ρ := by
    intro n
    rw [NNReal.coe_div, NNReal.coe_sub hσρ]
    push_cast
    field_simp
    ring
  -- L² convergence
  have hconv : ∀ ω, Tendsto (fun n => ∫⁻ s in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (((V n).val s ω - stepG H σ ρ s ω) ^ 2)) atTop (𝓝 0) := by
    intro ω
    obtain ⟨M, hM⟩ : ∃ M, ∀ t ∈ Set.Icc σ ρ, |H t ω| ≤ M := by
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := σ) (b := ρ)).exists_bound_of_continuousOn
        (hc ω).continuousOn
      exact ⟨M, fun t ht => hM t ht⟩
    have hz : ∫⁻ s in Set.Ioi (0 : ℝ), (0 : ℝ≥0∞) = 0 := by simp
    rw [← hz]
    refine tendsto_lintegral_of_dominated_convergence
      ((Set.Ioc (σ:ℝ) ρ).indicator fun _ => ENNReal.ofReal ((2*M)^2)) ?_ ?_ ?_ ?_
    · intro n
      exact ENNReal.measurable_ofReal.comp (((val_meas' (V n) ω).sub
        ((stepG_meas H hc hm σ ρ).comp (measurable_id.prodMk measurable_const))).pow_const 2)
    · intro n
      refine ae_of_all _ fun s => ?_
      have hr := riem_val (𝓕 := 𝓕) H hH σ ((ρ - σ) / (n+1)) (n+1) s ω
      rw [hend n] at hr
      by_cases hs : s ∈ Set.Ioc (σ:ℝ) ρ
      · obtain ⟨r, r1, r2, r3, r4⟩ := hr.2 hs
        simp only [stepG, Set.indicator_of_mem hs, V]
        rw [r4]
        refine ENNReal.ofReal_le_ofReal ?_
        have s0 : (0:ℝ) ≤ s := σ.2.trans hs.1.le
        have h1 := hM r ⟨r1, by exact_mod_cast (r2.le.trans hs.2)⟩
        have h2 := hM s.toNNReal ⟨by rw [← NNReal.coe_le_coe, Real.coe_toNNReal s s0]; exact hs.1.le,
          by rw [← NNReal.coe_le_coe, Real.coe_toNNReal s s0]; exact hs.2⟩
        rw [← sq_abs]
        have h3 := abs_sub (H r ω) (H s.toNNReal ω)
        exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
      · simp only [stepG, Set.indicator_of_notMem hs, V]
        rw [hr.1 hs]; simp
    · rw [lintegral_indicator measurableSet_Ioc, lintegral_const]
      refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
      rw [Measure.restrict_restrict measurableSet_Ioc, Measure.restrict_apply_univ]
      exact ((measure_mono Set.inter_subset_left).trans_lt (by simp)).ne
    · refine ae_of_all _ fun s => ?_
      by_cases hs : s ∈ Set.Ioc (σ:ℝ) ρ
      · have s0 : (0:ℝ) ≤ s := σ.2.trans hs.1.le
        have hr := fun n : ℕ => by
          have hr := riem_val (𝓕 := 𝓕) H hH σ ((ρ - σ) / (n+1)) (n+1) s ω
          rw [hend n] at hr
          exact hr.2 hs
        choose r r1 r2 r3 r4 using hr
        have hδ : Tendsto (fun n : ℕ => (((ρ - σ) / (n+1) : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
          have := tendsto_const_div_atTop_nhds_zero_nat (((ρ - σ : ℝ≥0)) : ℝ)
          have := (tendsto_add_atTop_iff_nat 1).2 this
          refine this.congr fun n => ?_
          push_cast; rfl
        have hrt : Tendsto r atTop (𝓝 s.toNNReal) := by
          rw [← NNReal.tendsto_coe, Real.coe_toNNReal s s0]
          have : Tendsto (fun n : ℕ => s - (((ρ - σ) / (n+1) : ℝ≥0) : ℝ)) atTop (𝓝 s) := by
            simpa using tendsto_const_nhds.sub hδ
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le this tendsto_const_nhds
            (fun n => by have := r3 n; simp only; linarith) (fun n => (r2 n).le)
        have h5 := (((hc ω).tendsto s.toNNReal).comp hrt).sub_const (H s.toNNReal ω)
        have h6 := (h5.pow 2)
        simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h6
        have h7 := (ENNReal.continuous_ofReal.tendsto 0).comp h6
        rw [ENNReal.ofReal_zero] at h7
        refine h7.congr fun n => ?_
        simp only [Function.comp, stepG, Set.indicator_of_mem hs, V]
        rw [r4]
      · refine tendsto_const_nhds.congr fun n => ?_
        have hr := riem_val (𝓕 := 𝓕) H hH σ ((ρ - σ) / (n+1)) (n+1) s ω
        rw [hend n] at hr
        simp only [stepG, Set.indicator_of_notMem hs, V]
        rw [hr.1 hs]; simp
  have hGm := stepG_meas H hc hm σ ρ
  obtain ⟨ns, hns, hl⟩ := ito_exists hB V hGm (ae_of_all _ hconv)
  set A : Set Ω := {ω | ∃ l, Tendsto (fun n => (V (ns n)).integ B ω) atTop (𝓝 l)} with hA
  have hA0 : P Aᶜ = 0 := hl
  have hAm : MeasurableSet[𝓕 ρ] A := by
    have := 𝓕.mono (show (0:ℝ≥0) ≤ ρ from ρ.2) _ (hB.complete _ hA0)
    simpa using this.compl
  have hAt : ∀ ω, ∃ l, Tendsto (fun n => A.indicator ((V (ns n)).integ B) ω) atTop (𝓝 l) := by
    intro ω
    by_cases h : ω ∈ A
    · obtain ⟨l, hl⟩ := h
      exact ⟨l, by simpa [Set.indicator_of_mem (show ω ∈ A from ⟨l, hl⟩)] using hl⟩
    · exact ⟨0, by simp [Set.indicator_of_notMem h]⟩
  choose I hI using hAt
  have hVm : ∀ n, Measurable[𝓕 ρ] ((V n).integ B) := by
    intro n
    unfold SimpleProcess.integ
    refine Finset.measurable_sum _ fun i _ => ?_
    have hle : (V n).r i ≤ ρ := by
      have h1 : ((V n).r i : ℝ) ≤ ρ := by
        rw [← hend n]
        simp only [V, riem, NNReal.coe_add, NNReal.coe_mul]
        have : ((i : ℕ) : ℝ) + 1 ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast i.2
        gcongr
        simpa using this
      exact_mod_cast h1
    have hle' := (V n).le i
    exact (((V n).meas i).mono (𝓕.mono (hle'.trans hle)) le_rfl).mul
      (((hB.adapted _).mono (𝓕.mono hle) le_rfl).sub
        ((hB.adapted _).mono (𝓕.mono (hle'.trans hle)) le_rfl))
  have hIm : Measurable[𝓕 ρ] I := by
    refine @measurable_of_tendsto_metrizable _ _ (𝓕 ρ) _ _ _ _ _ _
      (fun n => (hVm (ns n)).indicator hAm) ?_
    exact tendsto_pi_nhds.2 hI
  have hIlim : ∀ᵐ ω ∂P, Tendsto (fun n => (V (ns n)).integ B ω) atTop (𝓝 (I ω)) := by
    filter_upwards [hl] with ω hω
    simpa [Set.indicator_of_mem (show ω ∈ A from hω)] using hI ω
  refine ⟨I, hIm, fun η hη => ?_⟩
  have hηm : Measurable η := hη.mono (𝓕.le σ) le_rfl
  have hηl : ∀ n i, Measurable[𝓕 ((V n).l i)] η := fun n i =>
    hη.mono (𝓕.mono (by simp only [V, riem]; exact le_self_add)) le_rfl
  refine ito_of_seq hB (fun n => smulF (V (ns n)) η (hηl _)) ?_
    (hηm.mul (hIm.mono (𝓕.le ρ) le_rfl)) ?_ ?_
  · exact (hηm.comp measurable_snd).mul hGm
  · refine ae_of_all _ fun ω => ?_
    have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ((η ω)^2))
      ((hconv ω).comp hns.tendsto_atTop) (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h1
    refine h1.congr fun n => ?_
    simp only [Function.comp]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun s => ?_
    rw [smulF_val, ← ENNReal.ofReal_mul (sq_nonneg _)]; ring_nf
  · filter_upwards [hIlim] with ω hω
    simp only [smulF_integ]
    exact hω.const_mul _


/-! ### Deterministic kernel estimates -/

noncomputable def kk (α w u : ℝ) : ℝ :=
  if u ≤ w then 2 * u^(-α) else if u ≤ 2*w then (u-w)^(-α) else 2*w*u^(-α-1)

lemma kk_meas (α w : ℝ) : Measurable (kk α w) := by
  unfold kk
  refine Measurable.ite measurableSet_Iic (by fun_prop) ?_
  exact Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)

lemma kk_nonneg {α w u : ℝ} (hw : 1 ≤ w) (hu : 0 ≤ u) : 0 ≤ kk α w u := by
  unfold kk
  split_ifs with h1 h2
  · positivity
  · exact Real.rpow_nonneg (by linarith) _
  · positivity

lemma kk_int {α e : ℝ} (hα0 : 0 < α) (hα1 : α < 1/2) (he : 1 ≤ e) (he2 : 2*α*e < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ, 1 ≤ w →
      ∫⁻ u in Set.Ioi (1:ℝ), ENNReal.ofReal ((kk α w u^2*u^(1+α))^e)
        ≤ ENNReal.ofReal (C * w^(1+(1-α)*e)) := by
  have he0 : 0 < e := by linarith
  have hae : 1 < (1+α)*e := by nlinarith
  refine ⟨4^e + 2^((1+α)*e)/(1-2*α*e) + 4^e/((1+α)*e-1), ?_, ?_⟩
  · have : 0 < 1-2*α*e := by linarith
    have : 0 < (1+α)*e-1 := by linarith
    positivity
  intro w hw
  have hw0 : 0 < w := by linarith
  have hsub : Set.Ioi (1:ℝ) ⊆ (Set.Ioc 1 w ∪ Set.Ioc w (2*w)) ∪ Set.Ioi (2*w) := by
    intro u hu
    simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi] at hu ⊢
    by_cases h1 : u ≤ w
    · exact Or.inl (Or.inl ⟨hu, h1⟩)
    · by_cases h2 : u ≤ 2*w
      · exact Or.inl (Or.inr ⟨not_le.1 h1, h2⟩)
      · exact Or.inr (not_le.1 h2)
  have p1 : ∫⁻ u in Set.Ioc 1 w, ENNReal.ofReal ((kk α w u^2*u^(1+α))^e)
      ≤ ENNReal.ofReal (4^e * w^(1+(1-α)*e)) := by
    calc _ ≤ ∫⁻ u in Set.Ioc 1 w, ENNReal.ofReal (4^e * w^((1-α)*e)) := by
          refine setLIntegral_mono' measurableSet_Ioc fun u hu => ENNReal.ofReal_le_ofReal ?_
          have hu0 : 0 < u := by linarith [hu.1]
          have e1 : kk α w u^2*u^(1+α) = 4 * u^(1-α) := by
            simp only [kk, hu.2, if_true]
            rw [mul_pow, ← Real.rpow_natCast (u^(-α)) 2, ← Real.rpow_mul hu0.le, mul_assoc,
              ← Real.rpow_add hu0]
            norm_num; ring_nf
          rw [e1, Real.rpow_mul hw0.le, ← Real.mul_rpow (by norm_num) (by positivity)]
          refine Real.rpow_le_rpow (by positivity) ?_ he0.le
          gcongr
          · linarith
          · exact hu.2
      _ = ENNReal.ofReal (4^e * w^((1-α)*e)) * ENNReal.ofReal (w-1) := by
          rw [setLIntegral_const, Real.volume_Ioc]
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.rpow_add hw0, Real.rpow_one]
          have : 0 ≤ 4^e * w^((1-α)*e) := by positivity
          nlinarith
  have p2 : ∫⁻ u in Set.Ioc w (2*w), ENNReal.ofReal ((kk α w u^2*u^(1+α))^e)
      ≤ ENNReal.ofReal (2^((1+α)*e)/(1-2*α*e) * w^(1+(1-α)*e)) := by
    have hr : -1 < -(2*α*e) := by linarith
    have hii : IntervalIntegrable (fun u : ℝ => (u-w)^(-(2*α*e))) volume w (2*w) := by
      have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := w) hr).comp_sub_right w
      have e1 : 0 + w = w := by ring
      have e2 : w + w = 2*w := by ring
      rwa [e1, e2] at h
    have hval : ∫ u in w..(2*w), (u-w)^(-(2*α*e)) = w^(1-2*α*e)/(1-2*α*e) := by
      rw [intervalIntegral.integral_comp_sub_right (fun x => x^(-(2*α*e))) w]
      have e2 : 2*w - w = w := by ring
      rw [sub_self, e2, integral_rpow (Or.inl hr)]
      have e3 : -(2*α*e) + 1 = 1-2*α*e := by ring
      rw [e3, Real.zero_rpow (by linarith), sub_zero]
    calc _ ≤ ∫⁻ u in Set.Ioc w (2*w), ENNReal.ofReal ((2*w)^((1+α)*e))
              * ENNReal.ofReal ((u-w)^(-(2*α*e))) := by
          refine setLIntegral_mono' measurableSet_Ioc fun u hu => ?_
          have hu0 : 0 < u := by linarith [hu.1]
          have huw : 0 < u - w := by linarith [hu.1]
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have e1 : kk α w u^2 = (u-w)^(-(2*α)) := by
            simp only [kk, not_le.2 hu.1, hu.2, if_true, if_false]
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul huw.le]
            norm_num; ring_nf
          rw [e1, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul huw.le,
            ← Real.rpow_mul hu0.le, mul_comm]
          have e4 : -(2*α)*e = -(2*α*e) := by ring
          rw [e4]
          gcongr
          exact hu.2
      _ = ENNReal.ofReal ((2*w)^((1+α)*e)) * ENNReal.ofReal (w^(1-2*α*e)/(1-2*α*e)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hval,
            intervalIntegral.integral_of_le (by linarith),
            ofReal_integral_eq_lintegral_ofReal]
          · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1 hii
          · refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun u hu => ?_)
            exact Real.rpow_nonneg (by linarith [hu.1]) _
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by norm_num) hw0.le]
          congr 1
          have : w^(1+(1-α)*e) = w^((1+α)*e) * w^(1-2*α*e) := by
            rw [← Real.rpow_add hw0]; congr 1; ring
          rw [this]; ring
  have p3 : ∫⁻ u in Set.Ioi (2*w), ENNReal.ofReal ((kk α w u^2*u^(1+α))^e)
      ≤ ENNReal.ofReal (4^e/((1+α)*e-1) * w^(1+(1-α)*e)) := by
    have hr : -((1+α)*e) < -1 := by linarith
    calc _ ≤ ∫⁻ u in Set.Ioi (2*w), ENNReal.ofReal (4^e * w^(2*e))
              * ENNReal.ofReal (u^(-((1+α)*e))) := by
          refine setLIntegral_mono' measurableSet_Ioi fun u hu => ?_
          have hu' : 2*w < u := hu
          have hu0 : 0 < u := by linarith
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          have e1 : kk α w u^2*u^(1+α) = (4*w^(2:ℝ)) * u^(-(1+α)) := by
            simp only [kk, not_le.2 hu', if_false, not_le.2 (show w < u by linarith)]
            rw [mul_pow, mul_pow, ← Real.rpow_natCast (u^(-α-1)) 2, ← Real.rpow_mul hu0.le,
              mul_assoc, ← Real.rpow_add hu0, Real.rpow_two]
            norm_num; left; ring_nf
          rw [e1, Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hw0.le,
            ← Real.rpow_mul hu0.le]
          congr 2; ring
      _ ≤ ∫⁻ u in Set.Ioi w, ENNReal.ofReal (4^e * w^(2*e))
              * ENNReal.ofReal (u^(-((1+α)*e))) :=
          lintegral_mono_set (Set.Ioi_subset_Ioi (by linarith))
      _ = ENNReal.ofReal (4^e * w^(2*e)) * ENNReal.ofReal (w^(1-(1+α)*e)/((1+α)*e-1)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hr hw0)]
          · rw [integral_Ioi_rpow_of_lt hr hw0]
            congr 1
            have e3 : -((1+α)*e) + 1 = 1-(1+α)*e := by ring
            rw [e3, neg_div, ← div_neg]; congr 1; ring
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u hu => ?_)
            exact Real.rpow_nonneg (hw0.le.trans (le_of_lt hu)) _
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have : w^(1+(1-α)*e) = w^(2*e) * w^(1-(1+α)*e) := by
            rw [← Real.rpow_add hw0]; congr 1; ring
          rw [this]; ring
  have h12 : 0 < 1-2*α*e := by linarith
  have h13 : 0 < (1+α)*e-1 := by linarith
  calc _ ≤ _ := lintegral_mono_set hsub
    _ ≤ _ := lintegral_union_le _ _ _
    _ ≤ _ := add_le_add ((lintegral_union_le _ _ _).trans (add_le_add p1 p2)) p3
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

lemma lint_affine {f : ℝ → ℝ≥0∞} (hf : Measurable f) {τ : ℝ} (hτ : 0 < τ) (c : ℝ) :
    ∫⁻ s, f (c - τ⁻¹ * s) = ENNReal.ofReal τ * ∫⁻ u, f u := by
  have h1 : ∫⁻ x, f (c - x) ∂(Measure.map (fun s => τ⁻¹ * s) volume)
      = ∫⁻ s, f (c - τ⁻¹ * s) := by
    exact lintegral_map (f := fun x => f (c - x)) (hf.comp (measurable_const.sub measurable_id))
      (measurable_const_mul _)
  rw [← h1, Real.map_volume_mul_left (inv_ne_zero hτ.ne'), lintegral_smul_measure,
    lintegral_sub_left_eq_self, inv_inv, abs_of_pos hτ, smul_eq_mul]

/-- A function of the rescaled distance to the right end point. -/
lemma lint_rescale {f : ℝ → ℝ≥0∞} (hf : Measurable f) {τ T : ℝ} (hτ : 0 < τ) :
    ∫⁻ s in Set.Ioo 0 T, f ((T-s)/τ+1) ≤ ENNReal.ofReal τ * ∫⁻ u in Set.Ioi (1:ℝ), f u := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lint_affine (hf.indicator measurableSet_Ioi) hτ
    (T/τ+1), ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_mono fun s => ?_
  by_cases hs : s ∈ Set.Ioo 0 T
  · have e : T/τ+1-τ⁻¹*s = (T-s)/τ+1 := by field_simp; ring
    rw [Set.indicator_of_mem hs, e, Set.indicator_of_mem]
    have : 0 < (T-s)/τ := div_pos (by linarith [hs.2]) hτ
    simpa using this
  · rw [Set.indicator_of_notMem hs]; exact zero_le

/-- Values of a step function on the uniform grid. -/
lemma step_sum (c : ℕ → ℝ) (τ : ℝ≥0) (k : ℕ) (s : ℝ) :
    (s ∉ Set.Ioc (0:ℝ) (k*τ) → ∑ i ∈ range k,
      c i * (Set.Ioc ((i:ℝ)*τ) ((i+1)*τ)).indicator (fun _ => (1:ℝ)) s = 0) ∧
    (s ∈ Set.Ioc (0:ℝ) (k*τ) → ∃ i < k, (i:ℝ)*τ < s ∧ s ≤ (i+1)*τ ∧ ∑ i ∈ range k,
      c i * (Set.Ioc ((i:ℝ)*τ) ((i+1)*τ)).indicator (fun _ => (1:ℝ)) s = c i) := by
  let u : ℕ → ℝ≥0 := fun j => j * τ
  have hu : Monotone u := fun i j hij => by simp only [u]; gcongr
  have e : ∀ j : ℕ, Set.Ioc ((j:ℝ)*τ) ((j+1)*τ) = Set.Ioc (u j : ℝ) (u (j+1)) := by
    intro j; simp [u]
  simp_rw [e]
  have h1 := ind_split u hu 0 k (Nat.zero_le _) 1 s
  rw [Nat.Ico_zero_eq_range] at h1
  have hu0 : (u 0 : ℝ) = 0 := by simp [u]
  have hun : (u k : ℝ) = k * τ := by simp [u]
  rw [hu0, hun] at h1
  constructor
  · intro hs
    rw [Set.indicator_of_notMem hs] at h1
    refine sum_eq_zero fun j hj => ?_
    rw [(sum_eq_zero_iff_of_nonneg (fun j _ =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) s)).1 h1.symm j hj, mul_zero]
  · intro hs
    rw [Set.indicator_of_mem hs] at h1
    obtain ⟨j, hj, hj'⟩ := exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero)
    have h3 := Set.mem_of_indicator_ne_zero hj'
    have h3' := h3
    rw [← e] at h3'
    refine ⟨j, by simpa using hj, h3'.1, h3'.2, ?_⟩
    rw [sum_eq_single_of_mem j hj, Set.indicator_of_mem h3, mul_one]
    intro k _ hkj
    rw [Set.indicator_of_notMem, mul_zero]
    intro h2
    rcases lt_or_gt_of_ne hkj with h | h
    · have : (u (k+1) : ℝ) ≤ u j := by exact_mod_cast hu h
      linarith [h3.1, h2.2]
    · have : (u (j+1) : ℝ) ≤ u k := by exact_mod_cast hu h
      linarith [h3.2, h2.1]

/-- The discretised kernel of `y_k`. -/
noncomputable def kap (α : ℝ) (τ : ℝ≥0) (k : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ range k, (((k:ℝ)-i+1)*τ)^(-α) *
    (Set.Ioc ((i:ℝ)*τ) ((i+1)*τ)).indicator (fun _ => (1:ℝ)) s

lemma kap_bounds {α : ℝ} (hα0 : 0 < α) {τ : ℝ≥0} (hτ : 0 < τ) (k : ℕ) (s : ℝ) :
    (s ∉ Set.Ioc (0:ℝ) (k*τ) → kap α τ k s = 0) ∧
    (s ∈ Set.Ioc (0:ℝ) (k*τ) → (((k:ℝ)+1)*τ - s + τ)^(-α) ≤ kap α τ k s ∧
      kap α τ k s ≤ (((k:ℝ)+1)*τ - s)^(-α)) := by
  have h := step_sum (fun i => (((k:ℝ)-i+1)*τ)^(-α)) τ k s
  refine ⟨h.1, fun hs => ?_⟩
  obtain ⟨i, hik, h1, h2, h3⟩ := h.2 hs
  have hτ' : (0:ℝ) < τ := by exact_mod_cast hτ
  have hik' : (i:ℝ) + 1 ≤ k := by exact_mod_cast hik
  unfold kap
  rw [h3]
  have hs2 := hs.2
  constructor
  · refine Real.rpow_le_rpow_of_nonpos ?_ ?_ (by linarith)
    · nlinarith
    · nlinarith
  · refine Real.rpow_le_rpow_of_nonpos ?_ ?_ (by linarith)
    · nlinarith
    · nlinarith

/-- Pointwise comparison of the kernel of `D_r - y_k` with the scale-invariant majorant. -/
lemma ker_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1/2) {τ : ℝ≥0} (hτ : 0 < τ) (k : ℕ)
    {r s : ℝ} (hr : r ≤ ((k:ℝ)+1)*τ) (hs : s ∈ Set.Ioo (0:ℝ) (((k:ℝ)+1)*τ)) :
    |(Set.Ioo 0 r).indicator (fun s => (r-s)^(-α)) s - kap α τ k s|
      ≤ (τ:ℝ)^(-α) * kk α ((((k:ℝ)+1)*τ-r)/τ+1) ((((k:ℝ)+1)*τ-s)/τ+1) := by
  have hτ' : (0:ℝ) < τ := by exact_mod_cast hτ
  set T : ℝ := ((k:ℝ)+1)*τ with hT
  set w := (T-r)/τ+1 with hw
  set u := (T-s)/τ+1 with hu
  have hw1 : 1 ≤ w := by
    have : 0 ≤ (T-r)/τ := div_nonneg (by linarith) hτ'.le
    linarith
  have hu1 : 1 < u := by
    have : 0 < (T-s)/τ := div_pos (by linarith [hs.2]) hτ'
    linarith
  have hu0 : 0 < u := by linarith
  have huT : u * τ = T - s + τ := by rw [hu]; field_simp
  have hwT : w * τ = T - r + τ := by rw [hw]; field_simp
  have hK := kap_bounds hα0 hτ k s
  have hK0 : 0 ≤ kap α τ k s := by
    by_cases h : s ∈ Set.Ioc (0:ℝ) (k*τ)
    · exact le_trans (Real.rpow_nonneg (by nlinarith [hs.2]) _) (hK.2 h).1
    · rw [hK.1 h]
  have hkT : (k:ℝ)*τ = T - τ := by rw [hT]; ring
  by_cases hsr : s < r
  · -- main part
    have hrs : 0 < r - s := by linarith
    have huw : r - s = (u-w)*τ := by rw [sub_mul, huT, hwT]; ring
    have huw0 : 0 < u - w := by
      by_contra hcon
      push Not at hcon
      nlinarith
    rw [Set.indicator_of_mem (show s ∈ Set.Ioo 0 r from ⟨hs.1, hsr⟩)]
    have hle : kap α τ k s ≤ (r-s)^(-α) := by
      by_cases h : s ∈ Set.Ioc (0:ℝ) (k*τ)
      · refine (hK.2 h).2.trans (Real.rpow_le_rpow_of_nonpos hrs ?_ (by linarith))
        linarith
      · rw [hK.1 h]; positivity
    rw [abs_of_nonneg (by linarith)]
    have e1 : (r-s)^(-α) = (τ:ℝ)^(-α) * (u-w)^(-α) := by
      rw [huw, Real.mul_rpow huw0.le hτ'.le, mul_comm]
    unfold kk
    rw [if_neg (by linarith)]
    split_ifs with h2
    · rw [← e1]; linarith
    · have hmem : s ∈ Set.Ioc (0:ℝ) (k*τ) := by
        refine ⟨hs.1, ?_⟩
        rw [hkT]
        push Not at h2
        nlinarith
      have h3 := (hK.2 hmem).1
      have e2 : (T - s + τ)^(-α) = (τ:ℝ)^(-α) * u^(-α) := by
        rw [← huT, Real.mul_rpow hu0.le hτ'.le, mul_comm]
      rw [← hT, e2] at h3
      rw [e1]
      push Not at h2
      have hx : (u-w)^(-α) ≤ u^(-α) * (1 + 2*(w/u)) := by
        have hx0 : 0 < w/u := by positivity
        have hx1 : w/u < 1/2 := by rw [div_lt_iff₀ hu0]; linarith
        have e3 : u - w = u * (1 - w/u) := by field_simp
        rw [e3, Real.mul_rpow hu0.le (by linarith)]
        gcongr
        calc (1-w/u)^(-α) ≤ (1-w/u)^(-1:ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) (by linarith)
          _ = (1-w/u)⁻¹ := Real.rpow_neg_one _
          _ ≤ _ := by
              rw [inv_le_iff_one_le_mul₀ (by linarith)]
              nlinarith
      have e4 : u^(-α-1) = u^(-α) / u := by
        rw [Real.rpow_sub hu0, Real.rpow_one]
      have hp : 0 ≤ (τ:ℝ)^(-α) := by positivity
      have h5 : (τ:ℝ)^(-α) * (u-w)^(-α) - (τ:ℝ)^(-α) * u^(-α)
          ≤ (τ:ℝ)^(-α) * (2*w*u^(-α-1)) := by
        rw [← mul_sub, e4]
        refine mul_le_mul_of_nonneg_left ?_ hp
        have : u^(-α) * (1 + 2*(w/u)) = u^(-α) + 2*w*(u^(-α)/u) := by ring
        linarith
      linarith
  · push Not at hsr
    have huw : u ≤ w := by
      have : (T-s)/τ ≤ (T-r)/τ := by gcongr
      linarith
    rw [Set.indicator_of_notMem (by simp [hsr]), zero_sub, abs_neg, abs_of_nonneg hK0]
    unfold kk
    rw [if_pos huw]
    by_cases h : s ∈ Set.Ioc (0:ℝ) (k*τ)
    · refine (hK.2 h).2.trans ?_
      have h6 := h.2
      rw [hkT] at h6
      have h7 : u*τ/2 ≤ T - s := by rw [huT]; linarith
      calc (((k:ℝ)+1)*τ - s)^(-α) ≤ (u*τ/2)^(-α) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h7 (by linarith)
        _ = (τ:ℝ)^(-α) * (2^α * u^(-α)) := by
            rw [Real.div_rpow (by positivity) (by norm_num), Real.mul_rpow hu0.le hτ'.le,
              Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
            field_simp
        _ ≤ _ := by
            gcongr
            calc (2:ℝ)^α ≤ 2^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = 2 := Real.rpow_one 2
    · rw [hK.1 h]; positivity


/-! ### The difference process -/

/-- Critical exponent. -/
noncomputable def xc (α : ℝ) : ℝ := 1 / (2 * (1 - α))

/-- Data satisfied by the difference of two solutions. -/
structure Core (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (B : ℝ≥0 → Ω → ℝ) (α ν : ℝ)
    (D H : ℝ≥0 → Ω → ℝ) : Prop where
  setup : IsBrownianSetup P 𝓕 B
  a0 : 0 < α
  a1 : α < 1/2
  n0 : 0 < ν
  Dc : ∀ ω, Continuous fun t => D t ω
  Da : ∀ t, Measurable[𝓕 t] (D t)
  Hc : ∀ ω, Continuous fun t => H t ω
  Ha : ∀ t, Measurable[𝓕 t] (H t)
  HD : ∀ t ω, |H t ω| ≤ ν * |D t ω| ^ (xc α)
  ito : ∀ t : ℝ≥0, IsItoIntegral P 𝓕 B
      (fun s ω => (Set.Ioo (0 : ℝ) t).indicator (fun s => ((t:ℝ) - s) ^ (-α)) s * H s.toNNReal ω)
      (D t)

variable {α ν : ℝ} {D H : ℝ≥0 → Ω → ℝ}

lemma xi_ex (h : Core P 𝓕 B α ν D H) (τ : ℝ≥0) (i : ℕ) :
    ∃ I : Ω → ℝ, Measurable[𝓕 ((i+1)*τ)] I ∧ ∀ η : Ω → ℝ, Measurable[𝓕 (i*τ)] η →
      IsItoIntegral P 𝓕 B (fun s ω => η ω * stepG H (i*τ) ((i+1)*τ) s ω) (fun ω => η ω * I ω) :=
  step_ito h.setup H h.Hc h.Ha (by gcongr; exact le_self_add)

noncomputable def xi (h : Core P 𝓕 B α ν D H) (τ : ℝ≥0) (i : ℕ) : Ω → ℝ :=
  Classical.choose (xi_ex h τ i)

lemma xi_ad (h : Core P 𝓕 B α ν D H) (τ : ℝ≥0) (i : ℕ) :
    Measurable[𝓕 ((i+1)*τ)] (xi h τ i) := (Classical.choose_spec (xi_ex h τ i)).1

lemma xi_meas (h : Core P 𝓕 B α ν D H) (τ : ℝ≥0) (i : ℕ) : Measurable (xi h τ i) :=
  (xi_ad h τ i).mono (𝓕.le _) le_rfl

lemma xi_ito (h : Core P 𝓕 B α ν D H) (τ : ℝ≥0) (i : ℕ) (η : Ω → ℝ)
    (hη : Measurable[𝓕 (i*τ)] η) :
    IsItoIntegral P 𝓕 B (fun s ω => η ω * stepG H (i*τ) ((i+1)*τ) s ω)
      (fun ω => η ω * xi h τ i ω) := (Classical.choose_spec (xi_ex h τ i)).2 η hη

/-- Discrete approximation without the last noise step. -/
noncomputable def ys (h : Core P 𝓕 B α ν D H) (τ : ℝ≥0) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ range k, (((k:ℝ)-i+1)*τ)^(-α) * xi h τ i ω

lemma ys_ad (h : Core P 𝓕 B α ν D H) (τ : ℝ≥0) (k : ℕ) : Measurable[𝓕 (k*τ)] (ys h τ k) := by
  unfold ys
  refine Finset.measurable_sum _ fun i hi => ?_
  refine measurable_const.mul ((xi_ad h τ i).mono (𝓕.mono ?_) le_rfl)
  have : i + 1 ≤ k := by simpa using hi
  gcongr
  exact_mod_cast this

lemma ys_meas (h : Core P 𝓕 B α ν D H) (τ : ℝ≥0) (k : ℕ) : Measurable (ys h τ k) :=
  (ys_ad h τ k).mono (𝓕.le _) le_rfl

lemma D_meas (h : Core P 𝓕 B α ν D H) (t : ℝ≥0) : Measurable (D t) := (h.Da t).mono (𝓕.le _) le_rfl
lemma Hmeas (h : Core P 𝓕 B α ν D H) (t : ℝ≥0) : Measurable (H t) := (h.Ha t).mono (𝓕.le _) le_rfl

lemma ito_zero : IsItoIntegral P 𝓕 B (fun _ _ => 0) (fun _ => 0) := by
  let V : SimpleProcess 𝓕 := ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, Fin.elim0, fun i => i.elim0⟩
  have h := ito_simple (P := P) (B := B) V
  have e1 : V.val = fun _ _ => 0 := by ext s ω; simp [SimpleProcess.val, V]
  have e2 : V.integ B = fun _ => 0 := by ext ω; simp [SimpleProcess.integ, V]
  rwa [e1, e2] at h

lemma ito_sum {G : ℕ → ℝ → Ω → ℝ} {I : ℕ → Ω → ℝ} (k : ℕ)
    (hG : ∀ i < k, ∀ ω, Measurable fun s => G i s ω)
    (hI : ∀ i < k, IsItoIntegral P 𝓕 B (G i) (I i)) :
    IsItoIntegral P 𝓕 B (fun s ω => ∑ i ∈ range k, G i s ω) (fun ω => ∑ i ∈ range k, I i ω) := by
  induction k with
  | zero => simpa using ito_zero
  | succ k ih =>
    simp_rw [sum_range_succ]
    refine ito_add (fun ω => Finset.measurable_sum _ fun i hi => ?_)
      (ih (fun i hi => hG i (by omega)) (fun i hi => hI i (by omega))) (hI k (by omega))
    exact hG i (by have := mem_range.1 hi; omega) ω

lemma stepG_meas' (h : Core P 𝓕 B α ν D H) (σ ρ : ℝ≥0) (ω : Ω) :
    Measurable fun s => stepG H σ ρ s ω :=
  (stepG_meas H h.Hc (Hmeas h) σ ρ).comp (measurable_id.prodMk measurable_const)

lemma H_meas' (h : Core P 𝓕 B α ν D H) (ω : Ω) : Measurable fun s : ℝ => H s.toNNReal ω :=
  (H_joint H h.Hc (Hmeas h)).comp (measurable_id.prodMk measurable_const)

lemma kap_meas (τ : ℝ≥0) (k : ℕ) : Measurable (kap α τ k) := by
  unfold kap
  exact Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (measurable_const.indicator measurableSet_Ioc)

lemma ker_meas (r : ℝ) : Measurable fun s => (Set.Ioo 0 r).indicator (fun s => (r-s)^(-α)) s :=
  Measurable.indicator (by fun_prop) measurableSet_Ioo

lemma kap_H (τ : ℝ≥0) (k : ℕ) (s : ℝ) (ω : Ω) :
    ∑ i ∈ range k, (((k:ℝ)-i+1)*τ)^(-α) * stepG H (i*τ) ((i+1)*τ) s ω
      = kap α τ k s * H s.toNNReal ω := by
  unfold kap stepG
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [Set.indicator, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
  split_ifs <;> simp

lemma ito_ys (h : Core P 𝓕 B α ν D H) (τ : ℝ≥0) (k : ℕ) :
    IsItoIntegral P 𝓕 B (fun s ω => kap α τ k s * H s.toNNReal ω) (ys h τ k) := by
  have h1 := ito_sum (P := P) (𝓕 := 𝓕) (B := B)
    (G := fun i s ω => (((k:ℝ)-i+1)*τ)^(-α) * stepG H (i*τ) ((i+1)*τ) s ω)
    (I := fun i ω => (((k:ℝ)-i+1)*τ)^(-α) * xi h τ i ω) k
    (fun i _ ω => (stepG_meas' h _ _ ω).const_mul _)
    (fun i _ => xi_ito h τ i (fun _ => _) measurable_const)
  simp_rw [kap_H] at h1
  exact h1

lemma ito_diff (h : Core P 𝓕 B α ν D H) (τ : ℝ≥0) (k : ℕ) (r : ℝ≥0) :
    IsItoIntegral P 𝓕 B (fun s ω => ((Set.Ioo (0 : ℝ) r).indicator
      (fun s => ((r:ℝ) - s) ^ (-α)) s - kap α τ k s) * H s.toNNReal ω)
      (fun ω => D r ω - ys h τ k ω) := by
  have h1 := ito_add (G := fun s ω => (Set.Ioo (0 : ℝ) r).indicator
      (fun s => ((r:ℝ) - s) ^ (-α)) s * H s.toNNReal ω)
    (fun ω => (ker_meas (r:ℝ)).mul (H_meas' h ω)) (h.ito r)
    (ito_smul (-1) (ito_ys h τ k))
  convert h1 using 3
  · ring
  · ring

/-! ### Parameters -/

/-- Numerical conditions on the moment exponent `N`. -/
structure Par (α : ℝ) (N : ℕ) (θ e b : ℝ) : Prop where
  N0 : 0 < N
  t0 : 0 < θ
  t1 : θ < 1
  tN : θ * N = 2 * xc α
  e1 : 1 ≤ e
  et : e * (1-θ) = 1
  e2 : 2*α*e < 1
  bt : b * θ = 1 + α
  b2 : 1 < b - (1+(1-α)*e)/2 * N
  t8 : 8 * θ ≤ 1 - xc α

lemma xc_bounds (hα0 : 0 < α) (hα1 : α < 1/2) : 0 < xc α ∧ xc α < 1 := by
  unfold xc
  constructor
  · have : 0 < 1 - α := by linarith
    positivity
  · rw [div_lt_one (by linarith)]; linarith

lemma par_exists (hα0 : 0 < α) (hα1 : α < 1/2) : ∃ N θ e b, Par α N θ e b := by
  have hx := xc_bounds hα0 hα1
  have hθ : Tendsto (fun N : ℕ => 2 * xc α / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have he : Tendsto (fun N : ℕ => 1 / (1 - 2 * xc α / N)) atTop (𝓝 1) := by
    have := ((tendsto_const_nhds (x := (1:ℝ))).sub hθ).inv₀ (by norm_num : (1:ℝ) - 0 ≠ 0)
    simpa [one_div] using this
  have hc : 0 < α * (1-2*α) / 4 := by
    have : 0 < 1 - 2*α := by linarith
    positivity
  have c1 : ∀ᶠ N : ℕ in atTop, 2 * xc α / N < (1 - xc α)/8 :=
    hθ.eventually_lt_const (by linarith)
  have c2 : ∀ᶠ N : ℕ in atTop, 2 * α * (1 / (1 - 2 * xc α / N)) < 1 := by
    have := he.const_mul (2*α)
    exact this.eventually_lt_const (by linarith)
  have c3 : ∀ᶠ N : ℕ in atTop, (1+(1-α)*(1 / (1 - 2 * xc α / N)))/2 < 1 - α^2 - α*(1-2*α)/4 := by
    have := ((he.const_mul (1-α)).const_add 1).div_const 2
    exact this.eventually_lt_const (by nlinarith)
  have c4 : ∀ᶠ N : ℕ in atTop, 1 / (α*(1-2*α)/4) < N := tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  obtain ⟨N, h1, h2, h3, h4, h5⟩ := (c1.and (c2.and (c3.and (c4.and (eventually_gt_atTop 0))))).exists
  have hN : (0:ℝ) < N := by exact_mod_cast h5
  have h1' : 0 < 2 * xc α / N := by have := hx.1; positivity
  have h1m : 0 < 1 - 2 * xc α / N := by linarith [hx.1]
  refine ⟨N, 2 * xc α / N, 1 / (1 - 2 * xc α / N), (1-α^2)*N, h5, h1', by linarith [hx.1], ?_, ?_, ?_,
    h2, ?_, ?_, by linarith⟩
  · field_simp
  · rw [le_div_iff₀ h1m]; linarith
  · exact one_div_mul_cancel h1m.ne'
  · unfold xc
    have : (1-α) ≠ 0 := by linarith
    field_simp; ring
  · rw [div_lt_iff₀ hc] at h4
    nlinarith

lemma young_pt {N : ℕ} {θ e b : ℝ} (p : Par α N θ e b) {A z u Λ : ℝ} (hA : 0 ≤ A) (hz : 0 ≤ z)
    (hu : 0 < u) (hΛ : 0 < Λ) :
    A * z^(2*xc α) ≤ Λ^θ * ((A*u^(1+α))^e + Λ⁻¹ * (z^N*u^(-b))) := by
  have h1 := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1-θ) (w₂ := θ)
    (p₁ := (A*u^(1+α))^e) (p₂ := Λ⁻¹ * (z^N*u^(-b))) (by linarith [p.t1]) p.t0.le
    (by positivity) (by positivity) (by ring)
  have e1 : ((A*u^(1+α))^e)^(1-θ) = A*u^(1+α) := by
    rw [← Real.rpow_mul (by positivity), p.et, Real.rpow_one]
  have e2 : (Λ⁻¹ * (z^N*u^(-b)))^θ = (Λ^θ)⁻¹ * (z^(2*xc α) * u^(-(1+α))) := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow hΛ.le, ← Real.rpow_mul hu.le, ← Real.rpow_natCast, ← Real.rpow_mul hz]
    congr 3
    · rw [mul_comm]; exact p.tN
    · rw [← p.bt]; ring
  rw [e1, e2] at h1
  have h2 : A*u^(1+α) * ((Λ^θ)⁻¹ * (z^(2*xc α) * u^(-(1+α)))) = (Λ^θ)⁻¹ * (A * z^(2*xc α)) := by
    rw [Real.rpow_neg hu.le]
    field_simp
  rw [h2, inv_mul_le_iff₀ (by positivity)] at h1
  refine h1.trans ?_
  have a1 : 0 ≤ (A*u^(1+α))^e := by positivity
  have a2 : 0 ≤ Λ⁻¹ * (z^N*u^(-b)) := by positivity
  have := p.t0; have := p.t1
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_of_le_one_left a1 (by linarith))
    (mul_le_of_le_one_left a2 (by linarith))) (by positivity)

/-- The weighted moment functional at scale `τ` on `(0,T)`. -/
noncomputable def Wt (α : ℝ) (D : ℝ≥0 → Ω → ℝ) (N : ℕ) (b τ T : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal τ⁻¹ * ∫⁻ s in Set.Ioo 0 T,
    ENNReal.ofReal ((|D s.toNNReal ω|/τ^(1-α))^N * ((T-s)/τ+1)^(-b))

/-- Generic energy estimate on `{Wt ≤ Λ}`. -/
lemma energy (h : Core P 𝓕 B α ν D H) {N : ℕ} {θ e b : ℝ} (p : Par α N θ e b) {τ T Λ : ℝ}
    (hτ : 0 < τ) (hΛ : 0 < Λ) {ω : Ω} (hW : Wt α D N b τ T ω ≤ ENNReal.ofReal Λ)
    (κ : ℝ → ℝ) (A : ℝ → ℝ) (hA : Measurable A) (hA0 : ∀ u, 1 < u → 0 ≤ A u)
    (hκ : ∀ s ∈ Set.Ioo 0 T, (κ s)^2 ≤ A ((T-s)/τ+1)) :
    ∫⁻ s in Set.Ioo 0 T, ENNReal.ofReal ((κ s * H s.toNNReal ω)^2)
      ≤ ENNReal.ofReal (ν^2 * τ^2 * Λ^θ) *
        ((∫⁻ u in Set.Ioi (1:ℝ), ENNReal.ofReal ((A u * u^(1+α))^e)) + 1) := by
  have hν := h.n0
  have hx := xc_bounds h.a0 h.a1
  set hh := τ^(1-α) with hhh
  have hh0 : 0 < hh := by positivity
  have hscale : hh^(2*xc α) = τ := by
    rw [hhh, ← Real.rpow_mul hτ.le]
    have : (1-α)*(2*xc α) = 1 := by
      unfold xc
      have : (1-α) ≠ 0 := by linarith [h.a1]
      field_simp
    rw [this, Real.rpow_one]
  let F : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal ((A u * u^(1+α))^e)
  have hF : Measurable F := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact (hA.mul (measurable_id.pow_const _)).pow_const _
  have hpt : ∀ s ∈ Set.Ioo 0 T, ENNReal.ofReal ((κ s * H s.toNNReal ω)^2)
      ≤ ENNReal.ofReal (ν^2*τ*Λ^θ) * (F ((T-s)/τ+1) + ENNReal.ofReal Λ⁻¹ *
        ENNReal.ofReal ((|D s.toNNReal ω|/hh)^N * ((T-s)/τ+1)^(-b))) := by
    intro s hs
    have hu : 1 < (T-s)/τ+1 := by
      have : 0 < (T-s)/τ := div_pos (by linarith [hs.2]) hτ
      linarith
    set u := (T-s)/τ+1
    set z := |D s.toNNReal ω|/hh with hz
    have hz0 : 0 ≤ z := by positivity
    have hu0 : 0 < u := by linarith
    have hAu := hA0 u hu
    have hy := young_pt p hAu hz0 hu0 hΛ
    simp only [F]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (H s.toNNReal ω)^2 ≤ ν^2 * (τ * z^(2*xc α)) := by
      have h2 := h.HD s.toNNReal ω
      have h3 : |D s.toNNReal ω| = hh * z := by rw [hz]; field_simp
      calc (H s.toNNReal ω)^2 = |H s.toNNReal ω|^2 := (sq_abs _).symm
        _ ≤ (ν * |D s.toNNReal ω|^(xc α))^2 := by gcongr
        _ = ν^2 * |D s.toNNReal ω|^(2*xc α) := by
            rw [mul_pow, ← Real.rpow_natCast (_ ^ (xc α)) 2, ← Real.rpow_mul (abs_nonneg _)]
            congr 2; push_cast; ring
        _ = _ := by rw [h3, Real.mul_rpow hh0.le hz0, hscale]
    calc (κ s * H s.toNNReal ω)^2 = (κ s)^2 * (H s.toNNReal ω)^2 := by ring
      _ ≤ A u * (ν^2 * (τ * z^(2*xc α))) :=
          mul_le_mul (hκ s hs) h1 (sq_nonneg _) hAu
      _ = ν^2*τ * (A u * z^(2*xc α)) := by ring
      _ ≤ ν^2*τ * (Λ^θ * ((A u*u^(1+α))^e + Λ⁻¹ * (z^N*u^(-b)))) := by gcongr
      _ = _ := by ring
  have hFs : Measurable fun s => F ((T-s)/τ+1) := hF.comp (by fun_prop)
  have hW' : ENNReal.ofReal Λ⁻¹ * ∫⁻ s in Set.Ioo 0 T,
      ENNReal.ofReal ((|D s.toNNReal ω|/hh)^N * ((T-s)/τ+1)^(-b)) ≤ ENNReal.ofReal τ := by
    have e1 : ∀ x : ℝ≥0∞, x = ENNReal.ofReal τ * (ENNReal.ofReal τ⁻¹ * x) := by
      intro x
      rw [← mul_assoc, ← ENNReal.ofReal_mul hτ.le, mul_inv_cancel₀ hτ.ne']; simp
    rw [e1 (∫⁻ s in Set.Ioo 0 T, _)]
    calc _ ≤ ENNReal.ofReal Λ⁻¹ * (ENNReal.ofReal τ * ENNReal.ofReal Λ) := by
          gcongr; exact hW
      _ = _ := by
          rw [← ENNReal.ofReal_mul hτ.le, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp
  calc _ ≤ ∫⁻ s in Set.Ioo 0 T, ENNReal.ofReal (ν^2*τ*Λ^θ) * (F ((T-s)/τ+1) + ENNReal.ofReal Λ⁻¹ *
        ENNReal.ofReal ((|D s.toNNReal ω|/hh)^N * ((T-s)/τ+1)^(-b))) :=
        setLIntegral_mono' measurableSet_Ioo hpt
    _ = ENNReal.ofReal (ν^2*τ*Λ^θ) * ((∫⁻ s in Set.Ioo 0 T, F ((T-s)/τ+1)) + ENNReal.ofReal Λ⁻¹ *
        ∫⁻ s in Set.Ioo 0 T, ENNReal.ofReal ((|D s.toNNReal ω|/hh)^N * ((T-s)/τ+1)^(-b))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hFs,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (ν^2*τ*Λ^θ) * (ENNReal.ofReal τ * (∫⁻ u in Set.Ioi (1:ℝ), F u)
          + ENNReal.ofReal τ) := by
        gcongr
        exact lint_rescale hF hτ
    _ = ENNReal.ofReal (ν^2*τ*Λ^θ) * ENNReal.ofReal τ * ((∫⁻ u in Set.Ioi (1:ℝ), F u) + 1) := by
        ring
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring


/-! ### Uniform moment estimates -/

lemma restrict_T {f : ℝ → ℝ≥0∞} {T : ℝ} (hf : ∀ s, T < s → f s = 0) :
    ∫⁻ s in Set.Ioi (0:ℝ), f s ≤ ∫⁻ s in Set.Ioo 0 T, f s := by
  have hsub : Set.Ioi (0:ℝ) ⊆ Set.Ioo 0 T ∪ ({T} ∪ Set.Ioi T) := by
    intro s hs
    rcases lt_trichotomy s T with h | h | h
    · exact Or.inl ⟨hs, h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have h1 : ∫⁻ s in ({T} : Set ℝ), f s = 0 := setLIntegral_measure_zero _ _ (by simp)
  have h2 : ∫⁻ s in Set.Ioi T, f s = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0) (fun s hs => hf s hs)]
    simp
  calc _ ≤ _ := lintegral_mono_set hsub
    _ ≤ _ := lintegral_union_le _ _ _
    _ ≤ (∫⁻ s in Set.Ioo 0 T, f s) + (0 + 0) := by
        gcongr
        exact (lintegral_union_le _ _ _).trans (by rw [h1, h2])
    _ = _ := by simp

/-- Majorant of the root of the energy of `D_r - y_k`. -/
noncomputable def wr (α ν C θ e τ Λ w : ℝ) : ℝ :=
  ν * τ^(1-α) * (C+1)^(1/2:ℝ) * Λ^(θ/2) * w^((1+(1-α)*e)/2)

lemma half_sq {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : (x^(y/2))^2 = x^y := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; congr 1; push_cast; ring

lemma qv_diff (h : Core P 𝓕 B α ν D H) {N : ℕ} {θ e b : ℝ} (p : Par α N θ e b) {C : ℝ}
    (hC : 0 < C) (hCk : ∀ w : ℝ, 1 ≤ w →
      ∫⁻ u in Set.Ioi (1:ℝ), ENNReal.ofReal ((kk α w u^2*u^(1+α))^e)
        ≤ ENNReal.ofReal (C * w^(1+(1-α)*e))) {τ : ℝ≥0} (hτ : 0 < τ) (k : ℕ) {Λ : ℝ} (hΛ : 0 < Λ)
    {ω : Ω} (hW : Wt α D N b τ (((k:ℝ)+1)*τ) ω ≤ ENNReal.ofReal Λ) (r : ℝ≥0)
    (hr : (r:ℝ) ≤ ((k:ℝ)+1)*τ) :
    qv (fun s ω => ((Set.Ioo (0 : ℝ) r).indicator
      (fun s => ((r:ℝ) - s) ^ (-α)) s - kap α τ k s) * H s.toNNReal ω) ω
      ≤ ENNReal.ofReal ((wr α ν C θ e τ Λ ((((k:ℝ)+1)*τ-r)/τ+1))^2) := by
  have hτ' : (0:ℝ) < τ := by exact_mod_cast hτ
  have hν := h.n0
  set T : ℝ := ((k:ℝ)+1)*τ with hT
  set w := (T-r)/τ+1 with hw
  have hw1 : 1 ≤ w := by
    have : 0 ≤ (T-r)/τ := div_nonneg (by linarith) hτ'.le
    linarith
  set ker : ℝ → ℝ := fun s => (Set.Ioo (0 : ℝ) r).indicator
      (fun s => ((r:ℝ) - s) ^ (-α)) s - kap α τ k s with hker
  have hg1 : 1 ≤ w^(1+(1-α)*e) := by
    refine Real.one_le_rpow hw1 ?_
    have := p.e1; have := h.a1
    have : 0 ≤ (1-α)*e := mul_nonneg (by linarith) (by linarith)
    linarith
  unfold qv
  calc _ ≤ ∫⁻ s in Set.Ioo 0 T, ENNReal.ofReal ((ker s * H s.toNNReal ω)^2) := by
        refine restrict_T fun s hs => ?_
        have h1 : ker s = 0 := by
          simp only [hker]
          rw [Set.indicator_of_notMem (by simp only [Set.mem_Ioo, not_and, not_lt]; intro _; linarith),
            (kap_bounds h.a0 hτ k s).1 (by
              simp only [Set.mem_Ioc, not_and, not_le]; intro _; nlinarith), sub_zero]
        simp [hker] at h1 ⊢
        simp [h1]
    _ = ENNReal.ofReal ((τ:ℝ)^(-(2*α))) * ∫⁻ s in Set.Ioo 0 T,
          ENNReal.ofReal (((τ:ℝ)^α * ker s * H s.toNNReal ω)^2) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun s => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have : (τ:ℝ)^(-(2*α)) * ((τ:ℝ)^α)^2 = 1 := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hτ'.le, ← Real.rpow_add hτ']
          push_cast
          have : -(2*α) + α*2 = 0 := by ring
          rw [this, Real.rpow_zero]
        calc (ker s * H s.toNNReal ω)^2 = 1 * (ker s * H s.toNNReal ω)^2 := by ring
          _ = _ := by rw [← this]; ring
    _ ≤ ENNReal.ofReal ((τ:ℝ)^(-(2*α))) * (ENNReal.ofReal (ν^2 * (τ:ℝ)^2 * Λ^θ) *
        ((∫⁻ u in Set.Ioi (1:ℝ), ENNReal.ofReal ((kk α w u^2 * u^(1+α))^e)) + 1)) := by
        gcongr
        refine energy h p hτ' hΛ hW (fun s => (τ:ℝ)^α * ker s) (fun u => kk α w u^2)
          ((kk_meas α w).pow_const 2) (fun u _ => sq_nonneg _) ?_
        intro s hs
        have h1 := ker_bound h.a0 h.a1 hτ k hr hs
        have h2 : |(τ:ℝ)^α * ker s| ≤ kk α w ((T-s)/τ+1) := by
          rw [abs_mul, abs_of_pos (by positivity)]
          calc _ ≤ (τ:ℝ)^α * ((τ:ℝ)^(-α) * kk α w ((T-s)/τ+1)) := by gcongr
            _ = _ := by
              rw [← mul_assoc, ← Real.rpow_add hτ']; simp
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    _ ≤ ENNReal.ofReal ((τ:ℝ)^(-(2*α))) * (ENNReal.ofReal (ν^2 * (τ:ℝ)^2 * Λ^θ) *
        (ENNReal.ofReal (C * w^(1+(1-α)*e)) + ENNReal.ofReal (w^(1+(1-α)*e)))) := by
        gcongr
        · exact hCk w hw1
        · rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hg1
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        unfold wr
        have e2 : ((τ:ℝ)^(1-α))^2 = (τ:ℝ)^(-(2*α)) * (τ:ℝ)^2 := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hτ'.le, ← Real.rpow_natCast (τ:ℝ) 2,
            ← Real.rpow_add hτ']
          congr 1; push_cast; ring
        rw [mul_pow, mul_pow, mul_pow, mul_pow, half_sq hΛ.le, half_sq (x := C+1) (by positivity),
          Real.rpow_one, half_sq (x := w) (by linarith), e2]
        ring

/-- Majorant of the root of the energy of one noise step. -/
noncomputable def wx (α ν θ e τ Λ : ℝ) : ℝ :=
  ν * τ * (2^((1+α)*e)+1)^(1/2:ℝ) * Λ^(θ/2)

lemma qv_xi (h : Core P 𝓕 B α ν D H) {N : ℕ} {θ e b : ℝ} (p : Par α N θ e b)
    {τ : ℝ≥0} (hτ : 0 < τ) (k : ℕ) {Λ : ℝ} (hΛ : 0 < Λ)
    {ω : Ω} (hW : Wt α D N b τ (((k:ℝ)+1)*τ) ω ≤ ENNReal.ofReal Λ) :
    qv (fun s ω => stepG H (k*τ) ((k+1)*τ) s ω) ω ≤ ENNReal.ofReal ((wx α ν θ e τ Λ)^2) := by
  have hτ' : (0:ℝ) < τ := by exact_mod_cast hτ
  have hν := h.n0
  have ha := h.a0
  have he : 0 < e := by linarith [p.e1]
  set T : ℝ := ((k:ℝ)+1)*τ with hT
  let κ : ℝ → ℝ := (Set.Ioc ((k:ℝ)*τ) T).indicator fun _ => 1
  have hst : ∀ s, stepG H (k*τ) ((k+1)*τ) s ω = κ s * H s.toNNReal ω := by
    intro s
    simp only [stepG, κ, Set.indicator, hT, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add,
      NNReal.coe_one]
    split_ifs <;> simp
  let A : ℝ → ℝ := (Set.Iic (2:ℝ)).indicator fun _ => 1
  have hA0 : ∀ u, 0 ≤ A u := fun u => Set.indicator_nonneg (fun _ _ => zero_le_one) u
  unfold qv
  simp_rw [hst]
  calc _ ≤ ∫⁻ s in Set.Ioo 0 T, ENNReal.ofReal ((κ s * H s.toNNReal ω)^2) := by
        refine restrict_T fun s hs => ?_
        have : κ s = 0 := Set.indicator_of_notMem (by simp [hs]) _
        simp [this]
    _ ≤ ENNReal.ofReal (ν^2 * (τ:ℝ)^2 * Λ^θ) *
        ((∫⁻ u in Set.Ioi (1:ℝ), ENNReal.ofReal ((A u * u^(1+α))^e)) + 1) := by
        refine energy h p hτ' hΛ hW κ A (measurable_const.indicator measurableSet_Iic)
          (fun u _ => hA0 u) ?_
        intro s hs
        by_cases hk : s ∈ Set.Ioc ((k:ℝ)*τ) T
        · have h2 : (T-s)/τ+1 ≤ 2 := by
            have : (T-s)/τ ≤ 1 := by
              rw [div_le_one hτ']
              have := hk.1
              rw [hT]; linarith
            linarith
          simp only [κ, A]
          rw [Set.indicator_of_mem hk, Set.indicator_of_mem (show _ ∈ Set.Iic (2:ℝ) from h2)]
          norm_num
        · simp only [κ]
          rw [Set.indicator_of_notMem hk]
          simpa using hA0 _
    _ ≤ ENNReal.ofReal (ν^2 * (τ:ℝ)^2 * Λ^θ) * (ENNReal.ofReal (2^((1+α)*e)) + 1) := by
        gcongr
        calc _ ≤ ∫⁻ u in Set.Ioi (1:ℝ), (Set.Ioc (1:ℝ) 2).indicator
                (fun _ => ENNReal.ofReal (2^((1+α)*e))) u := by
              refine setLIntegral_mono' measurableSet_Ioi fun u hu => ?_
              have hu1 : 1 < u := hu
              by_cases h2 : u ≤ 2
              · rw [Set.indicator_of_mem (show u ∈ Set.Ioc (1:ℝ) 2 from ⟨hu, h2⟩)]
                refine ENNReal.ofReal_le_ofReal ?_
                simp only [A]
                rw [Set.indicator_of_mem (show _ ∈ Set.Iic (2:ℝ) from h2), one_mul,
                  ← Real.rpow_mul (by linarith)]
                exact Real.rpow_le_rpow (by linarith) h2 (by positivity)
              · simp only [A]
                rw [Set.indicator_of_notMem (by simpa using h2), zero_mul, Real.zero_rpow he.ne']
                simp
          _ ≤ ENNReal.ofReal (2^((1+α)*e)) * volume (Set.Ioc (1:ℝ) 2) := by
              refine (setLIntegral_le_lintegral _ _).trans ?_
              rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const]
          _ = _ := by rw [Real.volume_Ioc]; norm_num
    _ = _ := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        unfold wx
        rw [mul_pow, mul_pow, mul_pow, half_sq hΛ.le, half_sq (by positivity), Real.rpow_one]
        ring

lemma D_joint (h : Core P 𝓕 B α ν D H) : Measurable fun a : ℝ × Ω => D a.1.toNNReal a.2 :=
  H_joint D h.Dc (D_meas h)

lemma Wt_joint (h : Core P 𝓕 B α ν D H) (N : ℕ) (b τ T : ℝ) :
    Measurable fun a : ℝ × Ω =>
      ENNReal.ofReal ((|D a.1.toNNReal a.2|/τ^(1-α))^N * ((T-a.1)/τ+1)^(-b)) := by
  refine ENNReal.measurable_ofReal.comp ?_
  refine Measurable.mul ?_ ?_
  · exact ((continuous_abs.measurable.comp (D_joint h)).div_const _).pow_const _
  · exact ((((measurable_const.sub measurable_fst).div_const _).add_const _).pow_const _)

lemma Wt_meas (h : Core P 𝓕 B α ν D H) (N : ℕ) (b τ T : ℝ) : Measurable (Wt α D N b τ T) := by
  unfold Wt
  exact (Wt_joint h N b τ T).lintegral_prod_left'.const_mul _

lemma Wt_fin (h : Core P 𝓕 B α ν D H) (N : ℕ) {b τ T : ℝ} (hb : 0 ≤ b) (hτ : 0 < τ) (ω : Ω) :
    Wt α D N b τ T ω < ⊤ := by
  unfold Wt
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := T.toNNReal)).exists_bound_of_continuousOn
    (h.Dc ω).continuousOn
  have hhh : 0 < τ^(1-α) := by positivity
  calc _ ≤ ∫⁻ s in Set.Ioo 0 T, ENNReal.ofReal ((M/τ^(1-α))^N) := by
        refine setLIntegral_mono' measurableSet_Ioo fun s hs => ENNReal.ofReal_le_ofReal ?_
        have h1 := hM s.toNNReal ⟨s.toNNReal.2, Real.toNNReal_le_toNNReal hs.2.le⟩
        rw [Real.norm_eq_abs] at h1
        have h2 : 1 ≤ (T-s)/τ+1 := by
          have : 0 < (T-s)/τ := div_pos (by linarith [hs.2]) hτ
          linarith
        have h3 : ((T-s)/τ+1)^(-b) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h2 (by linarith)
        calc _ ≤ (|D s.toNNReal ω|/τ^(1-α))^N * 1 := by gcongr
          _ ≤ _ := by rw [mul_one]; gcongr
    _ < ⊤ := by
        rw [setLIntegral_const, Real.volume_Ioo]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- The event on which the discrete coefficient can feel the origin. -/
def Aev (h : Core P 𝓕 B α ν D H) (τ : ℝ≥0) (k : ℕ) : Set Ω :=
  {ω | |ys h τ k ω| ≤ (τ:ℝ)^(1-α) * (1 + |xi h τ k ω|/τ)}

lemma Aev_meas (h : Core P 𝓕 B α ν D H) (τ : ℝ≥0) (k : ℕ) : MeasurableSet (Aev h τ k) :=
  measurableSet_le (continuous_abs.measurable.comp (ys_meas h τ k))
    (measurable_const.mul (measurable_const.add
      ((continuous_abs.measurable.comp (xi_meas h τ k)).div_const _)))

/-- `{Wt ≤ Λ}` at step `k`. -/
def Sev (α : ℝ) (D : ℝ≥0 → Ω → ℝ) (N : ℕ) (b : ℝ) (τ : ℝ≥0) (k : ℕ) (Λ : ℝ) : Set Ω :=
  {ω | Wt α D N b τ (((k:ℝ)+1)*τ) ω ≤ ENNReal.ofReal Λ}

lemma Sev_meas (h : Core P 𝓕 B α ν D H) (N : ℕ) (b : ℝ) (τ : ℝ≥0) (k : ℕ) (Λ : ℝ) :
    MeasurableSet (Sev α D N b τ k Λ) := measurableSet_le (Wt_meas h N b τ _) measurable_const

/-- Moment constant. -/
noncomputable def cm (n : ℕ) : ℝ := 2 * Real.exp 1 * n.factorial

lemma cm_pos (n : ℕ) : 0 < cm n := by unfold cm; positivity

lemma xi_moment (h : Core P 𝓕 B α ν D H) {N : ℕ} {θ e b : ℝ} (p : Par α N θ e b)
    {τ : ℝ≥0} (hτ : 0 < τ) (k : ℕ) {Λ : ℝ} (hΛ : 0 < Λ) (n : ℕ) :
    ∫⁻ ω in Sev α D N b τ k Λ, ENNReal.ofReal ((|xi h τ k ω|/τ)^n) ∂P
      ≤ ENNReal.ofReal (cm n * (ν * (2^((1+α)*e)+1)^(1/2:ℝ))^n * (Λ^(θ/2))^n) := by
  have hτ' : (0:ℝ) < τ := by exact_mod_cast hτ
  have hν := h.n0
  have hI := xi_ito h τ k (fun _ => 1) measurable_const
  simp only [one_mul] at hI
  have hw : 0 < wx α ν θ e τ Λ := by unfold wx; positivity
  have h1 := ito_moment h.setup (fun ω => stepG_meas' h _ _ ω) hI (Sev_meas h N b τ k Λ) hw
    (fun ω hω => qv_xi h p hτ k hΛ hω) (xi_meas h τ k).aemeasurable n
  calc _ = ∫⁻ ω in Sev α D N b τ k Λ, ENNReal.ofReal (((τ:ℝ)^n)⁻¹)
          * ENNReal.ofReal (|xi h τ k ω|^n) ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [← ENNReal.ofReal_mul (by positivity), div_pow]; congr 1; field_simp
    _ ≤ ENNReal.ofReal (((τ:ℝ)^n)⁻¹) * ENNReal.ofReal (cm n * (wx α ν θ e τ Λ)^n) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact h1
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        unfold wx
        rw [mul_pow, mul_pow, mul_pow, mul_pow]
        field_simp

lemma diff_moment (h : Core P 𝓕 B α ν D H) {N : ℕ} {θ e b : ℝ} (p : Par α N θ e b) {C : ℝ}
    (hC : 0 < C) (hCk : ∀ w : ℝ, 1 ≤ w →
      ∫⁻ u in Set.Ioi (1:ℝ), ENNReal.ofReal ((kk α w u^2*u^(1+α))^e)
        ≤ ENNReal.ofReal (C * w^(1+(1-α)*e))) {τ : ℝ≥0} (hτ : 0 < τ) (k : ℕ) {Λ : ℝ} (hΛ : 0 < Λ)
    (r : ℝ≥0) (hr : (r:ℝ) ≤ ((k:ℝ)+1)*τ) (n : ℕ) :
    ∫⁻ ω in Sev α D N b τ k Λ, ENNReal.ofReal ((|D r ω - ys h τ k ω|/(τ:ℝ)^(1-α))^n) ∂P
      ≤ ENNReal.ofReal (cm n * (ν * (C+1)^(1/2:ℝ))^n * (Λ^(θ/2))^n
        * ((((k:ℝ)+1)*τ-r)/τ+1)^((1+(1-α)*e)/2 * n)) := by
  have hτ' : (0:ℝ) < τ := by exact_mod_cast hτ
  have hν := h.n0
  set w := (((k:ℝ)+1)*τ-r)/τ+1 with hwd
  have hw1 : 1 ≤ w := by
    have : 0 ≤ (((k:ℝ)+1)*τ-r)/τ := div_nonneg (by linarith) hτ'.le
    linarith
  have hw0 : 0 < w := by linarith
  have hw : 0 < wr α ν C θ e τ Λ w := by unfold wr; positivity
  have h1 := ito_moment h.setup (fun ω => ((ker_meas (r:ℝ)).sub (kap_meas τ k)).mul (H_meas' h ω))
    (ito_diff h τ k r) (Sev_meas h N b τ k Λ) hw
    (fun ω hω => qv_diff h p hC hCk hτ k hΛ hω r hr)
    ((D_meas h r).sub (ys_meas h τ k)).aemeasurable n
  calc _ = ∫⁻ ω in Sev α D N b τ k Λ, ENNReal.ofReal ((((τ:ℝ)^(1-α))^n)⁻¹)
          * ENNReal.ofReal (|D r ω - ys h τ k ω|^n) ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [← ENNReal.ofReal_mul (by positivity), div_pow]; congr 1; field_simp
    _ ≤ ENNReal.ofReal ((((τ:ℝ)^(1-α))^n)⁻¹) * ENNReal.ofReal (cm n * (wr α ν C θ e τ Λ w)^n) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact h1
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        unfold wr
        rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.rpow_mul hw0.le, Real.rpow_natCast]
        field_simp

lemma add_pow_two (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    (x+y)^n ≤ 2^n * (x^n + y^n) := by
  rcases le_total x y with h | h
  · calc (x+y)^n ≤ (2*y)^n := by gcongr; linarith
      _ = 2^n * y^n := mul_pow _ _ _
      _ ≤ _ := by gcongr; linarith [pow_nonneg hx n]
  · calc (x+y)^n ≤ (2*x)^n := by gcongr; linarith
      _ = 2^n * x^n := mul_pow _ _ _
      _ ≤ _ := by gcongr; linarith [pow_nonneg hy n]

/-- Self-improving estimate for the weighted moment. -/
lemma W_est (h : Core P 𝓕 B α ν D H) {N : ℕ} {θ e b : ℝ} (p : Par α N θ e b) :
    ∃ K : ℝ, 0 < K ∧ ∀ (τ : ℝ≥0), 0 < τ → ∀ (k : ℕ) (Λ : ℝ), 1 ≤ Λ →
      ∫⁻ ω in Sev α D N b τ k Λ ∩ Aev h τ k, Wt α D N b τ (((k:ℝ)+1)*τ) ω ∂P
        ≤ ENNReal.ofReal (K * Λ^(xc α)) := by
  have hprob := h.setup.prob
  have hν := h.n0
  obtain ⟨C, hC, hCk⟩ := kk_int h.a0 h.a1 p.e1 p.e2
  set c1 := cm N * (ν * (C+1)^(1/2:ℝ))^N with hc1
  set c2 := cm N * (ν * (2^((1+α)*e)+1)^(1/2:ℝ))^N with hc2
  have hc1p : 0 < c1 := by have := cm_pos N; positivity
  have hc2p : 0 < c2 := by have := cm_pos N; positivity
  set K0 := 2^N * (c1 + 2^N * (1 + c2)) with hK0
  have hK0p : 0 < K0 := by positivity
  set g := (1+(1-α)*e)/2 * N with hg
  have hg0 : 0 ≤ g := by
    have h1 := p.e1; have h2 := h.a1
    have : 0 ≤ (1-α)*e := mul_nonneg (by linarith) (by linarith)
    positivity
  have hbg : 1 < b - g := p.b2
  have hx := xc_bounds h.a0 h.a1
  refine ⟨K0 / (b-g-1), div_pos hK0p (by linarith), ?_⟩
  intro τ hτ k Λ hΛ1
  have hτ' : (0:ℝ) < τ := by exact_mod_cast hτ
  have hΛ : 0 < Λ := by linarith
  have hΛx : (Λ^(θ/2))^N = Λ^(xc α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hΛ.le]
    congr 1; linarith [p.tN]
  have hΛ1' : 1 ≤ Λ^(xc α) := Real.one_le_rpow hΛ1 hx.1.le
  set T : ℝ := ((k:ℝ)+1)*τ with hT
  set S := Sev α D N b τ k Λ with hS
  have hSm : MeasurableSet S := Sev_meas h N b τ k Λ
  have hAm := Aev_meas h τ k
  set hh := (τ:ℝ)^(1-α) with hhh
  have hh0 : 0 < hh := by positivity
  -- pointwise in time
  have hpt : ∀ s ∈ Set.Ioo 0 T,
      ∫⁻ ω in S ∩ Aev h τ k, ENNReal.ofReal ((|D s.toNNReal ω|/hh)^N) ∂P
        ≤ ENNReal.ofReal (K0 * Λ^(xc α) * ((T-s)/τ+1)^g) := by
    intro s hs
    have hsr : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs.1.le
    have m1 := diff_moment h p hC hCk hτ k hΛ s.toNNReal (by rw [hsr]; exact hs.2.le) N
    have m2 := xi_moment h p hτ k hΛ N
    rw [hsr, hΛx] at m1
    rw [hΛx] at m2
    have hw1 : 1 ≤ (T-s)/τ+1 := by
      have : 0 < (T-s)/τ := div_pos (by linarith [hs.2]) hτ'
      linarith
    have hwg : 1 ≤ ((T-s)/τ+1)^g := Real.one_le_rpow hw1 hg0
    set wg := ((T-s)/τ+1)^g
    calc _ ≤ ∫⁻ ω in S ∩ Aev h τ k, (ENNReal.ofReal (2^N) *
            ENNReal.ofReal ((|D s.toNNReal ω - ys h τ k ω|/hh)^N)
            + (ENNReal.ofReal (2^N*2^N) + ENNReal.ofReal (2^N*2^N) *
              ENNReal.ofReal ((|xi h τ k ω|/τ)^N))) ∂P := by
          refine setLIntegral_mono' (hSm.inter hAm) fun ω hω => ?_
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hA : |ys h τ k ω| ≤ hh * (1 + |xi h τ k ω|/τ) := hω.2
          have a1 : |D s.toNNReal ω|/hh ≤ |D s.toNNReal ω - ys h τ k ω|/hh
              + (1 + |xi h τ k ω|/τ) := by
            rw [div_le_iff₀ hh0, add_mul, div_mul_cancel₀ _ hh0.ne']
            have := abs_sub_abs_le_abs_sub (D s.toNNReal ω) (ys h τ k ω)
            linarith
          calc _ ≤ (|D s.toNNReal ω - ys h τ k ω|/hh + (1 + |xi h τ k ω|/τ))^N := by gcongr
            _ ≤ 2^N * ((|D s.toNNReal ω - ys h τ k ω|/hh)^N + (1 + |xi h τ k ω|/τ)^N) :=
                add_pow_two _ _ (by positivity) (by positivity) _
            _ ≤ 2^N * ((|D s.toNNReal ω - ys h τ k ω|/hh)^N
                  + 2^N * (1^N + (|xi h τ k ω|/τ)^N)) := by
                gcongr
                exact add_pow_two _ _ (by positivity) (by positivity) _
            _ = _ := by rw [one_pow]; ring
      _ ≤ ∫⁻ ω in S, (ENNReal.ofReal (2^N) *
            ENNReal.ofReal ((|D s.toNNReal ω - ys h τ k ω|/hh)^N)
            + (ENNReal.ofReal (2^N*2^N) + ENNReal.ofReal (2^N*2^N) *
              ENNReal.ofReal ((|xi h τ k ω|/τ)^N))) ∂P :=
          lintegral_mono_set Set.inter_subset_left
      _ = ENNReal.ofReal (2^N) *
            (∫⁻ ω in S, ENNReal.ofReal ((|D s.toNNReal ω - ys h τ k ω|/hh)^N) ∂P)
            + (ENNReal.ofReal (2^N*2^N) * P S + ENNReal.ofReal (2^N*2^N) *
              (∫⁻ ω in S, ENNReal.ofReal ((|xi h τ k ω|/τ)^N) ∂P)) := by
          have mm : Measurable fun ω => ENNReal.ofReal ((|D s.toNNReal ω - ys h τ k ω|/hh)^N) :=
            ENNReal.measurable_ofReal.comp (((continuous_abs.measurable.comp
              ((D_meas h _).sub (ys_meas h τ k))).div_const _).pow_const _)
          rw [lintegral_add_left (mm.const_mul _), lintegral_add_left measurable_const,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const]
      _ ≤ ENNReal.ofReal (2^N) * ENNReal.ofReal (c1 * Λ^(xc α) * wg)
            + (ENNReal.ofReal (2^N*2^N) * 1 + ENNReal.ofReal (2^N*2^N) *
              ENNReal.ofReal (c2 * Λ^(xc α))) := by
          gcongr
          exact prob_le_one
      _ = ENNReal.ofReal (2^N * (c1 * Λ^(xc α) * wg) + (2^N*2^N + 2^N*2^N * (c2 * Λ^(xc α)))) := by
          rw [mul_one, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hK0]
          have hprod : 1 ≤ Λ^(xc α) * wg := one_le_mul_of_one_le_of_one_le hΛ1' hwg
          have h2N : (0:ℝ) < 2^N*2^N := by positivity
          have t1 : 2^N*2^N ≤ 2^N*2^N * (Λ^(xc α) * wg) := le_mul_of_one_le_right h2N.le hprod
          have t2 : 2^N*2^N * (c2 * Λ^(xc α)) ≤ 2^N*2^N * (c2 * Λ^(xc α)) * wg :=
            le_mul_of_one_le_right (by positivity) hwg
          calc _ ≤ 2^N * (c1 * Λ^(xc α) * wg) + (2^N*2^N * (Λ^(xc α) * wg)
                + 2^N*2^N * (c2 * Λ^(xc α)) * wg) := by linarith
            _ = _ := by ring
  -- integrate in time
  have hfm : Measurable fun u : ℝ => ENNReal.ofReal (u^(-(b-g))) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  have hsw := lintegral_lintegral_swap (μ := P.restrict (S ∩ Aev h τ k))
    (ν := volume.restrict (Set.Ioo 0 T))
    (f := fun ω s => ENNReal.ofReal ((|D s.toNNReal ω|/(τ:ℝ)^(1-α))^N * ((T-s)/τ+1)^(-b)))
    ((Wt_joint h N b τ T).comp measurable_swap).aemeasurable
  unfold Wt
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hsw]
  calc _ ≤ ENNReal.ofReal (τ:ℝ)⁻¹ * ∫⁻ s in Set.Ioo 0 T, ENNReal.ofReal (K0 * Λ^(xc α))
          * ENNReal.ofReal (((T-s)/τ+1)^(-(b-g))) := by
        refine mul_le_mul' le_rfl (setLIntegral_mono' (measurableSet_Ioo (a := (0:ℝ)) (b := T))
          fun s hs => ?_)
        have hw1 : 1 ≤ (T-s)/τ+1 := by
          have : 0 < (T-s)/τ := div_pos (by linarith [hs.2]) hτ'
          linarith
        have hw0 : 0 < (T-s)/τ+1 := by linarith
        calc _ = ∫⁻ ω in S ∩ Aev h τ k, ENNReal.ofReal (((T-s)/τ+1)^(-b)) *
              ENNReal.ofReal ((|D s.toNNReal ω|/hh)^N) ∂P := by
              refine lintegral_congr fun ω => ?_
              rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
          _ ≤ ENNReal.ofReal (((T-s)/τ+1)^(-b)) *
              ENNReal.ofReal (K0 * Λ^(xc α) * ((T-s)/τ+1)^g) := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              gcongr
              exact hpt s hs
          _ = _ := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              have : -(b-g) = -b + g := by ring
              rw [this, Real.rpow_add hw0]; ring
    _ ≤ ENNReal.ofReal (τ:ℝ)⁻¹ * (ENNReal.ofReal (K0 * Λ^(xc α)) *
          (ENNReal.ofReal τ * ∫⁻ u in Set.Ioi (1:ℝ), ENNReal.ofReal (u^(-(b-g))))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact lint_rescale hfm hτ'
    _ = _ := by
        have hr : -(b-g) < -1 := by linarith
        rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hr (zero_lt_one' ℝ)),
          integral_Ioi_rpow_of_lt hr (zero_lt_one' ℝ), Real.one_rpow]
        · have hneg : -1/(-(b-g)+1) = 1/(b-g-1) := by
            rw [neg_div, ← div_neg]; congr 1; ring
          have hp : 0 < b-g-1 := by linarith
          rw [hneg, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp
        · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u hu => ?_)
          exact Real.rpow_nonneg ((zero_le_one' ℝ).trans (le_of_lt hu)) _


/-! ### Tails and the remainder estimate -/

lemma geo_sum {K ρ : ℝ} (hK : 0 ≤ K) (h0 : 0 < ρ) (h1 : ρ < 1) (i : ℕ) :
    ∑' j : ℕ, ENNReal.ofReal (K * ρ^(i+j)) = ENNReal.ofReal (K/(1-ρ) * ρ^i) := by
  have hs : Summable fun j : ℕ => K * ρ^(i+j) := by
    simp_rw [pow_add]
    exact ((summable_geometric_of_lt_one h0.le h1).mul_left _).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hs]
  congr 1
  simp_rw [pow_add]
  rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one h0.le h1]
  ring

/-- Dyadic bands of the weighted moment. -/
def Bev (α : ℝ) (D : ℝ≥0 → Ω → ℝ) (N : ℕ) (b : ℝ) (τ : ℝ≥0) (k i : ℕ) : Set Ω :=
  {ω | ENNReal.ofReal (2^i) < Wt α D N b τ (((k:ℝ)+1)*τ) ω} ∩ Sev α D N b τ k (2^(i+1))

lemma Bev_cover (h : Core P 𝓕 B α ν D H) {N : ℕ} {b : ℝ} (hb : 0 ≤ b) {τ : ℝ≥0} (hτ : 0 < τ)
    (k i : ℕ) : (Sev α D N b τ k (2^i))ᶜ ⊆ ⋃ j : ℕ, Bev α D N b τ k (i+j) := by
  intro ω hω
  have hτ' : (0:ℝ) < τ := by exact_mod_cast hτ
  have hfin := Wt_fin h N (T := ((k:ℝ)+1)*τ) hb hτ' ω
  set W := Wt α D N b τ (((k:ℝ)+1)*τ) ω with hW
  have hω' : ENNReal.ofReal (2^i) < W := not_le.1 hω
  have hex : ∃ j : ℕ, W ≤ ENNReal.ofReal (2^(i+j+1)) := by
    obtain ⟨n, hn⟩ := (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).eventually_ge_atTop
      W.toReal |>.exists
    refine ⟨n, ?_⟩
    rw [← ENNReal.ofReal_toReal hfin.ne]
    refine ENNReal.ofReal_le_ofReal (hn.trans ?_)
    exact pow_le_pow_right₀ one_le_two (by omega)
  classical
  refine Set.mem_iUnion.2 ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  change ENNReal.ofReal (2^(i+Nat.find hex)) < W
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
  · rw [h0]; exact hω'
  · have := Nat.find_min hex (Nat.sub_lt h0 one_pos)
    rw [not_le] at this
    have e : i + (Nat.find hex - 1) + 1 = i + Nat.find hex := by omega
    rwa [e] at this

lemma Bev_meas (h : Core P 𝓕 B α ν D H) (N : ℕ) (b : ℝ) (τ : ℝ≥0) (k i : ℕ) :
    MeasurableSet (Bev α D N b τ k i) :=
  (measurableSet_lt measurable_const (Wt_meas h N b τ _)).inter (Sev_meas h N b τ k _)

/-- Decay ratio. -/
noncomputable def rh (α : ℝ) : ℝ := 2^(-((1 - xc α)/8))

lemma rh_bounds (hα0 : 0 < α) (hα1 : α < 1/2) : 0 < rh α ∧ rh α < 1 := by
  have := xc_bounds hα0 hα1
  unfold rh
  exact ⟨by positivity, Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)⟩

lemma rh_pow (n i : ℕ) : ((rh α)^n)^i = ((2:ℝ)^i)^(-((1 - xc α)/8) * n) := by
  unfold rh
  rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast (2:ℝ) i, ← Real.rpow_mul (by norm_num)]
  congr 1; push_cast; ring

lemma band_P (h : Core P 𝓕 B α ν D H) {N : ℕ} {θ e b : ℝ} (p : Par α N θ e b) :
    ∃ K : ℝ, 0 < K ∧ ∀ (τ : ℝ≥0), 0 < τ → ∀ k i : ℕ,
      P (Bev α D N b τ k i ∩ Aev h τ k) ≤ ENNReal.ofReal (K * ((rh α)^8)^i) := by
  obtain ⟨K, hK, hKe⟩ := W_est h p
  have hx := xc_bounds h.a0 h.a1
  refine ⟨K * 2^(xc α), by positivity, ?_⟩
  intro τ hτ k i
  have h1 := hKe τ hτ k (2^(i+1)) (one_le_pow₀ one_le_two)
  have hm := (Bev_meas h N b τ k i).inter (Aev_meas h τ k)
  have h2 : ENNReal.ofReal (2^i) * P (Bev α D N b τ k i ∩ Aev h τ k)
      ≤ ENNReal.ofReal (K * (2^(i+1))^(xc α)) := by
    refine le_trans ?_ h1
    rw [← setLIntegral_const]
    calc _ ≤ ∫⁻ ω in Bev α D N b τ k i ∩ Aev h τ k, Wt α D N b τ (((k:ℝ)+1)*τ) ω ∂P :=
          setLIntegral_mono' hm fun ω hω => hω.1.1.le
      _ ≤ _ := lintegral_mono_set (Set.inter_subset_inter_left _ Set.inter_subset_right)
  have hp : (0:ℝ) < 2^i := by positivity
  have h3 : P (Bev α D N b τ k i ∩ Aev h τ k) = ENNReal.ofReal ((2^i)⁻¹) *
      (ENNReal.ofReal (2^i) * P (Bev α D N b τ k i ∩ Aev h τ k)) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hp.ne']; simp
  rw [h3]
  calc _ ≤ ENNReal.ofReal ((2^i)⁻¹) * ENNReal.ofReal (K * (2^(i+1))^(xc α)) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [rh_pow, pow_succ, Real.mul_rpow hp.le (by norm_num)]
        have : ((2:ℝ)^i)^(-((1 - xc α)/8) * ((8:ℕ):ℝ)) = ((2:ℝ)^i)^(xc α) * ((2:ℝ)^i)⁻¹ := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hp]; congr 1; push_cast; ring
        rw [this]; ring

lemma tail_P (h : Core P 𝓕 B α ν D H) {N : ℕ} {θ e b : ℝ} (p : Par α N θ e b) (hb : 0 ≤ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ (τ : ℝ≥0), 0 < τ → ∀ k i : ℕ,
      P ((Sev α D N b τ k (2^i))ᶜ ∩ Aev h τ k) ≤ ENNReal.ofReal (K * ((rh α)^8)^i) := by
  obtain ⟨K, hK, hKe⟩ := band_P h p
  have hr := rh_bounds h.a0 h.a1
  have r0 : 0 < (rh α)^8 := by have := hr.1; positivity
  have r1 : (rh α)^8 < 1 := pow_lt_one₀ hr.1.le hr.2 (by norm_num)
  refine ⟨K/(1-(rh α)^8), div_pos hK (by linarith), ?_⟩
  intro τ hτ k i
  calc _ ≤ P (⋃ j : ℕ, (Bev α D N b τ k (i+j) ∩ Aev h τ k)) := by
        refine measure_mono ?_
        rw [← Set.iUnion_inter]
        exact Set.inter_subset_inter_left _ (Bev_cover h hb hτ k i)
    _ ≤ ∑' j : ℕ, P (Bev α D N b τ k (i+j) ∩ Aev h τ k) := measure_iUnion_le _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (K * ((rh α)^8)^(i+j)) :=
        ENNReal.tsum_le_tsum fun j => hKe τ hτ k (i+j)
    _ = _ := geo_sum hK.le r0 r1 i

lemma sq_split {z c : ℝ} (hc : 0 < c) : z^2 ≤ c + c⁻¹ * z^4 := by
  rw [← sub_nonneg]
  have : c + c⁻¹ * z^4 - z^2 = c⁻¹ * ((z^2 - c/2)^2 + 3*c^2/4) := by field_simp; ring
  rw [this]; positivity

lemma sq_split_int {f : Ω → ℝ} {E S : Set Ω} (hE : MeasurableSet E) (hES : E ⊆ S) {c : ℝ}
    (hc : 0 < c) : ∫⁻ ω in E, ENNReal.ofReal ((f ω)^2) ∂P
      ≤ ENNReal.ofReal c * P E + ENNReal.ofReal c⁻¹ * ∫⁻ ω in S, ENNReal.ofReal ((f ω)^4) ∂P := by
  calc _ ≤ ∫⁻ ω in E, (ENNReal.ofReal c + ENNReal.ofReal c⁻¹ * ENNReal.ofReal ((f ω)^4)) ∂P := by
        refine setLIntegral_mono' hE fun ω _ => ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by have := pow_nonneg (sq_nonneg (f ω)) 2; have e : (f ω)^4 = ((f ω)^2)^2 := by ring
              rw [e]; positivity)]
        exact ENNReal.ofReal_le_ofReal (sq_split hc)
    _ = ENNReal.ofReal c * P E + ENNReal.ofReal c⁻¹ * ∫⁻ ω in E, ENNReal.ofReal ((f ω)^4) ∂P := by
        rw [lintegral_add_left measurable_const, setLIntegral_const,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := by gcongr

lemma tail_xi (h : Core P 𝓕 B α ν D H) {N : ℕ} {θ e b : ℝ} (p : Par α N θ e b) (hb : 0 ≤ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ (τ : ℝ≥0), 0 < τ → ∀ k i : ℕ,
      ∫⁻ ω in (Sev α D N b τ k (2^i))ᶜ ∩ Aev h τ k, ENNReal.ofReal ((|xi h τ k ω|/τ)^2) ∂P
        ≤ ENNReal.ofReal (K * ((rh α)^2)^i) := by
  obtain ⟨K, hK, hKe⟩ := band_P h p
  have hν := h.n0
  have hr := rh_bounds h.a0 h.a1
  have hx := xc_bounds h.a0 h.a1
  have r0 : 0 < (rh α)^2 := by have := hr.1; positivity
  have r1 : (rh α)^2 < 1 := pow_lt_one₀ hr.1.le hr.2 (by norm_num)
  set c4 := cm 4 * (ν * (2^((1+α)*e)+1)^(1/2:ℝ))^4 with hc4
  have hc4p : 0 < c4 := by have := cm_pos 4; positivity
  set K' := K + c4 * 2^(2*θ) with hK'
  have hK'p : 0 < K' := by positivity
  refine ⟨K'/(1-(rh α)^2), div_pos hK'p (by linarith), ?_⟩
  intro τ hτ k i
  have hband : ∀ n : ℕ, ∫⁻ ω in Bev α D N b τ k n ∩ Aev h τ k,
      ENNReal.ofReal ((|xi h τ k ω|/τ)^2) ∂P ≤ ENNReal.ofReal (K' * ((rh α)^2)^n) := by
    intro n
    have h2n : (0:ℝ) < 2^n := by positivity
    have hc : 0 < (((rh α)^4)^n)⁻¹ := by have := hr.1; positivity
    have h1 := sq_split_int (P := P) (f := fun ω => |xi h τ k ω|/τ)
      ((Bev_meas h N b τ k n).inter (Aev_meas h τ k))
      (S := Sev α D N b τ k (2^(n+1))) (fun ω hω => hω.1.2) hc
    refine h1.trans ?_
    calc _ ≤ ENNReal.ofReal (((rh α)^4)^n)⁻¹ * ENNReal.ofReal (K * ((rh α)^8)^n)
          + ENNReal.ofReal ((((rh α)^4)^n)⁻¹)⁻¹ *
            ENNReal.ofReal (c4 * ((2^(n+1))^(θ/2))^4) := by
          gcongr
          · exact hKe τ hτ k n
          · exact xi_moment h p hτ k (by positivity) 4
      _ = ENNReal.ofReal ((((rh α)^4)^n)⁻¹ * (K * ((rh α)^8)^n)
          + ((rh α)^4)^n * (c4 * ((2^(n+1))^(θ/2))^4)) := by
          have := hr.1
          rw [inv_inv, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hrn := hr.1
          have e1 : (((rh α)^4)^n)⁻¹ * (K * ((rh α)^8)^n) = K * ((rh α)^4)^n := by
            have : ((rh α)^8)^n = ((rh α)^4)^n * ((rh α)^4)^n := by
              rw [← mul_pow]; congr 1; ring
            rw [this]; field_simp
          have e2 : (((2:ℝ)^(n+1))^(θ/2))^4 = 2^(2*θ) * ((2:ℝ)^n)^(2*θ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), pow_succ,
              Real.mul_rpow h2n.le (by norm_num), mul_comm]
            congr 2 <;> · push_cast; ring
          have e3 : ((rh α)^4)^n ≤ ((rh α)^2)^n := by
            gcongr ?_^n
            exact pow_le_pow_of_le_one hrn.le hr.2.le (by norm_num)
          have e4 : ((rh α)^4)^n * ((2:ℝ)^n)^(2*θ) ≤ ((rh α)^2)^n := by
            rw [rh_pow, rh_pow, ← Real.rpow_add h2n]
            refine Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) ?_
            have := p.t8
            push_cast; linarith
          rw [e1, e2, hK']
          have a1 : 0 < c4 * 2^(2*θ) := by positivity
          calc _ = K * ((rh α)^4)^n + c4 * 2^(2*θ) * (((rh α)^4)^n * ((2:ℝ)^n)^(2*θ)) := by ring
            _ ≤ K * ((rh α)^2)^n + c4 * 2^(2*θ) * ((rh α)^2)^n := by gcongr
            _ = _ := by ring
  calc _ ≤ ∫⁻ ω in ⋃ j : ℕ, (Bev α D N b τ k (i+j) ∩ Aev h τ k),
        ENNReal.ofReal ((|xi h τ k ω|/τ)^2) ∂P := by
        refine lintegral_mono_set ?_
        rw [← Set.iUnion_inter]
        exact Set.inter_subset_inter_left _ (Bev_cover h hb hτ k i)
    _ ≤ ∑' j : ℕ, ∫⁻ ω in Bev α D N b τ k (i+j) ∩ Aev h τ k,
        ENNReal.ofReal ((|xi h τ k ω|/τ)^2) ∂P := lintegral_iUnion_le _ _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (K' * ((rh α)^2)^(i+j)) := ENNReal.tsum_le_tsum fun j => hband _
    _ = _ := geo_sum hK'p.le r0 r1 i


/-! ### Remainder and convergence -/

lemma markov {E : Set Ω} (hE : MeasurableSet E) {f : Ω → ℝ≥0∞} {a : ℝ} (ha : 0 < a)
    (hf : ∀ ω ∈ E, ENNReal.ofReal a ≤ f ω) : P E ≤ ENNReal.ofReal a⁻¹ * ∫⁻ ω in E, f ω ∂P := by
  have h1 : ENNReal.ofReal a * P E ≤ ∫⁻ ω in E, f ω ∂P := by
    rw [← setLIntegral_const]; exact setLIntegral_mono' hE hf
  calc P E = ENNReal.ofReal a⁻¹ * (ENNReal.ofReal a * P E) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ ha.ne']; simp
    _ ≤ _ := by gcongr

lemma qv_meas {G : ℝ → Ω → ℝ} (hG : Measurable (Function.uncurry G)) : Measurable (qv G) := by
  have h : Measurable fun a : ℝ × Ω => ENNReal.ofReal ((G a.1 a.2)^2) :=
    ENNReal.measurable_ofReal.comp (hG.pow_const 2)
  exact h.lintegral_prod_left'

/-- Integrands with vanishing energy have integrals converging to zero in probability. -/
lemma conv0 (hB : IsBrownianSetup P 𝓕 B) {G : ℕ → ℝ → Ω → ℝ} {I : ℕ → Ω → ℝ}
    (hG : ∀ n, Measurable (Function.uncurry (G n))) (hI : ∀ n, IsItoIntegral P 𝓕 B (G n) (I n))
    (hIm : ∀ n, Measurable (I n)) (h0 : ∀ ω, Tendsto (fun n => qv (G n) ω) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : Tendsto (fun n => P {ω | ε ≤ |I n ω|}) atTop (𝓝 0) := by
  have := hB.prob
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  by_cases hηt : η = ⊤
  · exact Eventually.of_forall fun n => by simp [hηt]
  obtain ⟨y, hy, hyη⟩ : ∃ y : ℝ, 0 < y ∧ ENNReal.ofReal y + ENNReal.ofReal y ≤ η := by
    refine ⟨η.toReal/2, by have := ENNReal.toReal_pos hη.ne' hηt; positivity, ?_⟩
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves, ENNReal.ofReal_toReal hηt]
  have hc := cm_pos 1
  set w := y * ε / cm 1 with hw
  have hw0 : 0 < w := by positivity
  have h1 := small_prob (P := P) (fun n => qv_meas (hG n)) (ae_of_all _ h0)
    (ε := ENNReal.ofReal (w^2)) (δ := ENNReal.ofReal y) (ENNReal.ofReal_pos.2 (by positivity))
    (by simpa using hy)
  filter_upwards [h1] with n hn
  set E : Set Ω := {ω | qv (G n) ω ≤ ENNReal.ofReal (w^2)} with hE
  have hEm : MeasurableSet E := measurableSet_le (qv_meas (hG n)) measurable_const
  have hJm : MeasurableSet {ω | ε ≤ |I n ω|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hIm n))
  have hmom := ito_moment hB (fun ω => (hG n).comp (measurable_id.prodMk measurable_const))
    (hI n) hEm hw0 (fun ω hω => hω) (hIm n).aemeasurable 1
  calc P {ω | ε ≤ |I n ω|}
      ≤ P ({ω | ENNReal.ofReal (w^2) ≤ qv (G n) ω} ∪ (E ∩ {ω | ε ≤ |I n ω|})) := by
        refine measure_mono fun ω hω => ?_
        rcases le_total (qv (G n) ω) (ENNReal.ofReal (w^2)) with h | h
        · exact Or.inr ⟨h, hω⟩
        · exact Or.inl h
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal y + ENNReal.ofReal y := by
        gcongr
        calc _ ≤ ENNReal.ofReal ε⁻¹ * ∫⁻ ω in E ∩ {ω | ε ≤ |I n ω|},
                ENNReal.ofReal (|I n ω|^1) ∂P :=
              markov (hEm.inter hJm) hε fun ω hω => by
                rw [pow_one]; exact ENNReal.ofReal_le_ofReal hω.2
          _ ≤ ENNReal.ofReal ε⁻¹ * ENNReal.ofReal (cm 1 * w^1) := by
              gcongr
              exact (lintegral_mono_set Set.inter_subset_left).trans hmom
          _ = _ := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1
              rw [hw]; field_simp
    _ ≤ η := hyη

/-- The discrete approximation is small. -/
def Yev (h : Core P 𝓕 B α ν D H) (M : ℝ) (τ : ℝ≥0) (k : ℕ) : Set Ω :=
  {ω | |ys h τ k ω| ≤ M * (τ:ℝ)^(1-α)}

lemma Yev_meas (h : Core P 𝓕 B α ν D H) (M : ℝ) (τ : ℝ≥0) (k : ℕ) : MeasurableSet (Yev h M τ k) :=
  measurableSet_le (continuous_abs.measurable.comp (ys_meas h τ k)) measurable_const

lemma nz_joint (h : Core P 𝓕 B α ν D H) :
    MeasurableSet {a : ℝ × Ω | D a.1.toNNReal a.2 ≠ 0} :=
  (D_joint h) (measurableSet_singleton (0:ℝ)).compl

/-- Energy of one noise step, separating the times where `D` vanishes. -/
lemma qv_xi2 (h : Core P 𝓕 B α ν D H) {N : ℕ} {θ e b : ℝ} (p : Par α N θ e b) (hb : 0 ≤ b)
    {τ : ℝ≥0} (hτ : 0 < τ) (k : ℕ) {Λ R : ℝ} (hΛ : 0 < Λ) (hR : 0 < R)
    {ω : Ω} (hW : Wt α D N b τ (((k:ℝ)+1)*τ) ω ≤ ENNReal.ofReal Λ) :
    qv (fun s ω => stepG H (k*τ) ((k+1)*τ) s ω) ω ≤
      ENNReal.ofReal (ν^2*τ*R^(2*xc α)) * (∫⁻ s in Set.Ioc ((k:ℝ)*τ) (((k:ℝ)+1)*τ),
        {a : ℝ × Ω | D a.1.toNNReal a.2 ≠ 0}.indicator (fun _ => (1:ℝ≥0∞)) (s, ω))
      + ENNReal.ofReal (ν^2*τ^2*R^(2*xc α - N)*(2^b*Λ)) := by
  have hτ' : (0:ℝ) < τ := by exact_mod_cast hτ
  have hν := h.n0
  have hx := xc_bounds h.a0 h.a1
  set T : ℝ := ((k:ℝ)+1)*τ with hT
  set hh := (τ:ℝ)^(1-α) with hhh
  have hh0 : 0 < hh := by positivity
  have hscale : hh^(2*xc α) = τ := by
    rw [hhh, ← Real.rpow_mul hτ'.le]
    have : (1-α)*(2*xc α) = 1 := by
      unfold xc
      have : (1-α) ≠ 0 := by linarith [h.a1]
      field_simp
    rw [this, Real.rpow_one]
  have hkτ : (0:ℝ) ≤ k*τ := by positivity
  set J : ℝ → ℝ≥0∞ := fun s =>
    {a : ℝ × Ω | D a.1.toNNReal a.2 ≠ 0}.indicator (fun _ => (1:ℝ≥0∞)) (s, ω) with hJ
  have hJm : Measurable J :=
    (measurable_const.indicator (nz_joint h)).comp (measurable_id.prodMk measurable_const)
  have h2x : 2 * xc α < N := by
    rw [← p.tN]
    have : (0:ℝ) < N := by exact_mod_cast p.N0
    nlinarith [p.t1]
  have hpt : ∀ s ∈ Set.Ioo ((k:ℝ)*τ) T, ENNReal.ofReal ((stepG H (k*τ) ((k+1)*τ) s ω)^2)
      ≤ ENNReal.ofReal (ν^2*τ*R^(2*xc α)) * J s + ENNReal.ofReal (ν^2*τ*R^(2*xc α - N)*2^b) *
        ENNReal.ofReal ((|D s.toNNReal ω|/hh)^N * ((T-s)/τ+1)^(-b)) := by
    intro s hs
    have e1 : stepG H (k*τ) ((k+1)*τ) s ω = H s.toNNReal ω := by
      unfold stepG
      refine Set.indicator_of_mem ?_ _
      simp only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
      exact ⟨hs.1, hs.2.le⟩
    rw [e1]
    have hH := h.HD s.toNNReal ω
    by_cases hD : D s.toNNReal ω = 0
    · have : H s.toNNReal ω = 0 := by
        rw [hD, abs_zero, Real.zero_rpow hx.1.ne', mul_zero] at hH
        exact abs_nonpos_iff.1 hH
      rw [this]; simp
    · have hJ1 : J s = 1 := Set.indicator_of_mem (show (s, ω) ∈ _ from hD) _
      have hu1 : 1 ≤ (T-s)/τ+1 := by
        have : 0 < (T-s)/τ := div_pos (by linarith [hs.2]) hτ'
        linarith
      have hu2 : (T-s)/τ+1 ≤ 2 := by
        have : (T-s)/τ ≤ 1 := by
          rw [div_le_one hτ']
          have := hs.1
          rw [hT]; linarith
        linarith
      set u := (T-s)/τ+1
      set z := |D s.toNNReal ω|/hh with hz
      have hz0 : 0 < z := div_pos (abs_pos.2 hD) hh0
      have h3 : |D s.toNNReal ω| = hh * z := by rw [hz]; field_simp
      have hH2 : (H s.toNNReal ω)^2 ≤ ν^2 * (τ * z^(2*xc α)) := by
        calc (H s.toNNReal ω)^2 = |H s.toNNReal ω|^2 := (sq_abs _).symm
          _ ≤ (ν * |D s.toNNReal ω|^(xc α))^2 := by gcongr
          _ = ν^2 * |D s.toNNReal ω|^(2*xc α) := by
              rw [mul_pow, ← Real.rpow_natCast (_ ^ (xc α)) 2, ← Real.rpow_mul (abs_nonneg _)]
              congr 2; push_cast; ring
          _ = _ := by rw [h3, Real.mul_rpow hh0.le hz0.le, hscale]
      have hu3 : 1 ≤ 2^b * u^(-b) := by
        rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
        exact Real.rpow_le_rpow (by linarith) hu2 hb
      have hzz : z^(2*xc α) ≤ R^(2*xc α) + R^(2*xc α - N) * z^N := by
        rcases le_total z R with hzR | hzR
        · have : z^(2*xc α) ≤ R^(2*xc α) := Real.rpow_le_rpow hz0.le hzR (by linarith)
          have : 0 ≤ R^(2*xc α - N) * z^N := by positivity
          linarith
        · have e2 : z^(2*xc α) = z^(2*xc α - N) * z^N := by
            rw [← Real.rpow_natCast, ← Real.rpow_add hz0]; congr 1; ring
          have : z^(2*xc α - N) ≤ R^(2*xc α - N) :=
            Real.rpow_le_rpow_of_nonpos hR hzR (by linarith)
          have h5 : z^(2*xc α) ≤ R^(2*xc α - N) * z^N := by rw [e2]; gcongr
          have : 0 ≤ R^(2*xc α) := by positivity
          linarith
      rw [hJ1, mul_one, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal (hH2.trans ?_)
      have h6 : R^(2*xc α - N) * z^N ≤ R^(2*xc α - N) * z^N * (2^b * u^(-b)) :=
        le_mul_of_one_le_right (by positivity) hu3
      calc ν^2 * (τ * z^(2*xc α)) ≤ ν^2 * (τ * (R^(2*xc α)
            + R^(2*xc α - N) * z^N * (2^b * u^(-b)))) := by gcongr; linarith
        _ = _ := by ring
  have hW' : ∫⁻ s in Set.Ioo 0 T, ENNReal.ofReal ((|D s.toNNReal ω|/hh)^N * ((T-s)/τ+1)^(-b))
      ≤ ENNReal.ofReal (τ*Λ) := by
    have e1 : ∀ x : ℝ≥0∞, x = ENNReal.ofReal τ * (ENNReal.ofReal (τ:ℝ)⁻¹ * x) := by
      intro x
      rw [← mul_assoc, ← ENNReal.ofReal_mul hτ'.le, mul_inv_cancel₀ hτ'.ne']; simp
    rw [e1 (∫⁻ s in Set.Ioo 0 T, _), ENNReal.ofReal_mul hτ'.le]
    gcongr
    exact hW
  unfold qv
  calc _ ≤ ∫⁻ s in Set.Ioo 0 T, ENNReal.ofReal ((stepG H (k*τ) ((k+1)*τ) s ω)^2) := by
        refine restrict_T fun s hs => ?_
        have : stepG H (k*τ) ((k+1)*τ) s ω = 0 := by
          unfold stepG
          refine Set.indicator_of_notMem ?_ _
          simp only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one,
            Set.mem_Ioc, not_and, not_le]
          intro _; exact hs
        simp [this]
    _ ≤ ∫⁻ s in Set.Ioo 0 T, (Set.Ioc ((k:ℝ)*τ) T).indicator
          (fun s => ENNReal.ofReal ((stepG H (k*τ) ((k+1)*τ) s ω)^2)) s := by
        refine lintegral_mono fun s => ?_
        by_cases hs : s ∈ Set.Ioc ((k:ℝ)*τ) T
        · rw [Set.indicator_of_mem hs]
        · have : stepG H (k*τ) ((k+1)*τ) s ω = 0 := by
            unfold stepG
            refine Set.indicator_of_notMem ?_ _
            simpa only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one] using hs
          simp [this]
    _ ≤ ∫⁻ s in Set.Ioc ((k:ℝ)*τ) T, ENNReal.ofReal ((stepG H (k*τ) ((k+1)*τ) s ω)^2) := by
        refine (setLIntegral_le_lintegral _ _).trans ?_
        rw [lintegral_indicator measurableSet_Ioc]
    _ = ∫⁻ s in Set.Ioo ((k:ℝ)*τ) T, ENNReal.ofReal ((stepG H (k*τ) ((k+1)*τ) s ω)^2) :=
        setLIntegral_congr Ioo_ae_eq_Ioc.symm
    _ ≤ ∫⁻ s in Set.Ioo ((k:ℝ)*τ) T, (ENNReal.ofReal (ν^2*τ*R^(2*xc α)) * J s
        + ENNReal.ofReal (ν^2*τ*R^(2*xc α - N)*2^b) *
          ENNReal.ofReal ((|D s.toNNReal ω|/hh)^N * ((T-s)/τ+1)^(-b))) :=
        setLIntegral_mono' measurableSet_Ioo hpt
    _ = ENNReal.ofReal (ν^2*τ*R^(2*xc α)) * (∫⁻ s in Set.Ioo ((k:ℝ)*τ) T, J s)
        + ENNReal.ofReal (ν^2*τ*R^(2*xc α - N)*2^b) * ∫⁻ s in Set.Ioo ((k:ℝ)*τ) T,
          ENNReal.ofReal ((|D s.toNNReal ω|/hh)^N * ((T-s)/τ+1)^(-b)) := by
        rw [lintegral_add_left (hJm.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (ν^2*τ*R^(2*xc α)) * (∫⁻ s in Set.Ioc ((k:ℝ)*τ) T, J s)
        + ENNReal.ofReal (ν^2*τ*R^(2*xc α - N)*2^b) * ENNReal.ofReal (τ*Λ) := by
        gcongr
        · exact Set.Ioo_subset_Ioc_self
        · exact (lintegral_mono_set (Set.Ioo_subset_Ioo_left hkτ)).trans hW'
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring

/-- Probability that `D` is nonzero while the discrete approximation is at the critical scale,
averaged over one step. -/
noncomputable def rhoS (h : Core P 𝓕 B α ν D H) (M : ℝ) (τ : ℝ≥0) (k : ℕ) : ℝ≥0∞ :=
  ∫⁻ s in Set.Ioc ((k:ℝ)*τ) (((k:ℝ)+1)*τ), P (Yev h M τ k ∩ {ω | D s.toNNReal ω ≠ 0})

lemma rem_est (h : Core P 𝓕 B α ν D H) {N : ℕ} {θ e b : ℝ} (p : Par α N θ e b) (hb : 0 ≤ b)
    {ε : ℝ} (hε : 0 < ε) : ∃ M K : ℝ, 0 < M ∧ 0 < K ∧ ∀ (τ : ℝ≥0), 0 < τ → ∀ k : ℕ,
      ∫⁻ ω in Aev h τ k, ENNReal.ofReal ((|xi h τ k ω|/τ)^2) ∂P
        ≤ ENNReal.ofReal (5*ε) + ENNReal.ofReal K * (ENNReal.ofReal (τ:ℝ)⁻¹ * rhoS h M τ k) := by
  have hprob := h.setup.prob
  have hν := h.n0
  have hr := rh_bounds h.a0 h.a1
  obtain ⟨K1, hK1, hK1e⟩ := tail_xi h p hb
  obtain ⟨i, hi⟩ : ∃ i : ℕ, K1 * ((rh α)^2)^i ≤ ε := by
    have h1 : Tendsto (fun i : ℕ => K1 * ((rh α)^2)^i) atTop (𝓝 0) := by
      have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (rh α)^2) (sq_nonneg _)
        (pow_lt_one₀ hr.1.le hr.2 (by norm_num))).const_mul K1
      simpa using h2
    exact (h1.eventually_le_const hε).exists
  set Λ : ℝ := 2^i with hΛd
  have hΛ : 0 < Λ := by positivity
  set Q := cm 4 * (ν * (2^((1+α)*e)+1)^(1/2:ℝ))^4 * (Λ^(θ/2))^4 with hQ
  have hQ0 : 0 < Q := by have := cm_pos 4; positivity
  set L := 1 + Q/ε with hL
  have hL1 : 1 ≤ L := by have : 0 < Q/ε := by positivity
                         linarith
  have hL0 : 0 < L := by linarith
  have hLQ : L⁻¹ * Q ≤ ε := by
    rw [inv_mul_le_iff₀ hL0, hL, add_mul, div_mul_cancel₀ _ hε.ne']; linarith
  set c := Q/ε with hc
  have hc0 : 0 < c := by positivity
  have hcQ : c⁻¹ * Q = ε := by rw [hc]; field_simp
  have hc2 := cm_pos 2
  set δ := ε / cm 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have h2x : 2 * xc α < N := by
    rw [← p.tN]
    have : (0:ℝ) < N := by exact_mod_cast p.N0
    nlinarith [p.t1]
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ c * δ⁻¹ * ν^2 * (2^b*Λ) * R^(2*xc α - N) ≤ ε := by
    have h1 : Tendsto (fun R : ℝ => c * δ⁻¹ * ν^2 * (2^b*Λ) * R^(2*xc α - N)) atTop (𝓝 0) := by
      have h2 := (tendsto_rpow_neg_atTop (y := N - 2*xc α) (by linarith)).const_mul
        (c * δ⁻¹ * ν^2 * (2^b*Λ))
      simpa using h2
    obtain ⟨R, h3, h4⟩ := ((h1.eventually_le_const hε).and (eventually_gt_atTop 0)).exists
    exact ⟨R, h4, h3⟩
  refine ⟨1+L, c * δ⁻¹ * ν^2 * R^(2*xc α), by linarith, by positivity, ?_⟩
  intro τ hτ k
  have hτ' : (0:ℝ) < τ := by exact_mod_cast hτ
  set S := Sev α D N b τ k Λ with hS
  have hSm : MeasurableSet S := Sev_meas h N b τ k Λ
  have hAm := Aev_meas h τ k
  set Y := Yev h (1+L) τ k with hY
  have hYm : MeasurableSet Y := Yev_meas h _ τ k
  set ζ : Ω → ℝ := fun ω => |xi h τ k ω|/τ with hζ
  have hζ0 : ∀ ω, 0 ≤ ζ ω := fun ω => by positivity
  set q := qv (fun s ω => stepG H (k*τ) ((k+1)*τ) s ω) with hq
  have hqm : Measurable q := qv_meas (stepG_meas H h.Hc (Hmeas h) _ _)
  set E1 : Set Ω := {ω | q ω ≤ ENNReal.ofReal ((δ^(1/2:ℝ)*τ)^2)} with hE1
  have hE1m : MeasurableSet E1 := measurableSet_le hqm measurable_const
  have hδs : (δ^(1/2:ℝ))^2 = δ := by rw [half_sq hδ0.le, Real.rpow_one]
  have h4 : ∫⁻ ω in S, ENNReal.ofReal ((ζ ω)^4) ∂P ≤ ENNReal.ofReal Q := xi_moment h p hτ k hΛ 4
  -- piece 1
  have P1 : ∫⁻ ω in Sᶜ ∩ Aev h τ k, ENNReal.ofReal ((ζ ω)^2) ∂P ≤ ENNReal.ofReal ε :=
    (hK1e τ hτ k i).trans (ENNReal.ofReal_le_ofReal hi)
  -- piece 2
  have P2 : ∫⁻ ω in S ∩ Aev h τ k ∩ Yᶜ, ENNReal.ofReal ((ζ ω)^2) ∂P ≤ ENNReal.ofReal ε := by
    calc _ ≤ ∫⁻ ω in S ∩ Aev h τ k ∩ Yᶜ, ENNReal.ofReal L⁻¹ * ENNReal.ofReal ((ζ ω)^4) ∂P := by
          refine setLIntegral_mono' ((hSm.inter hAm).inter hYm.compl) fun ω hω => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have a1 : |ys h τ k ω| ≤ (τ:ℝ)^(1-α) * (1 + ζ ω) := hω.1.2
          have a2 : (1+L) * (τ:ℝ)^(1-α) < |ys h τ k ω| := not_le.1 hω.2
          have a3 : 0 < (τ:ℝ)^(1-α) := by positivity
          have a4 : L < ζ ω := by
            by_contra hcon
            push Not at hcon
            nlinarith
          rw [le_inv_mul_iff₀ hL0]
          have a5 : L ≤ (ζ ω)^2 := by nlinarith
          nlinarith [sq_nonneg (ζ ω)]
      _ ≤ ENNReal.ofReal L⁻¹ * ENNReal.ofReal Q := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
          exact (lintegral_mono_set (fun ω hω => hω.1.1)).trans h4
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal hLQ
  -- piece 3
  have P3 : ∫⁻ ω in E1, ENNReal.ofReal ((ζ ω)^2) ∂P ≤ ENNReal.ofReal ε := by
    have hI := xi_ito h τ k (fun _ => 1) measurable_const
    simp only [one_mul] at hI
    have h1 := ito_moment h.setup (fun ω => stepG_meas' h _ _ ω) hI hE1m
      (w := δ^(1/2:ℝ)*τ) (by positivity) (fun ω hω => hω) (xi_meas h τ k).aemeasurable 2
    calc _ = ∫⁻ ω in E1, ENNReal.ofReal (((τ:ℝ)^2)⁻¹) * ENNReal.ofReal (|xi h τ k ω|^2) ∂P := by
          refine lintegral_congr fun ω => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]; simp only [hζ]; rw [div_pow]
          congr 1; field_simp
      _ ≤ ENNReal.ofReal (((τ:ℝ)^2)⁻¹) * ENNReal.ofReal (cm 2 * (δ^(1/2:ℝ)*τ)^2) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
          exact h1
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), mul_pow, hδs]
          congr 1
          rw [hδ]; field_simp
  -- piece 4
  set E2 := S ∩ Y ∩ E1ᶜ with hE2
  have hE2m : MeasurableSet E2 := (hSm.inter hYm).inter hE1m.compl
  have hPE2 : P E2 ≤ ENNReal.ofReal (δ*(τ:ℝ)^2)⁻¹ *
      (ENNReal.ofReal (ν^2*τ*R^(2*xc α)) * rhoS h (1+L) τ k
        + ENNReal.ofReal (ν^2*τ^2*R^(2*xc α - N)*(2^b*Λ))) := by
    refine (markov hE2m (f := q) (a := δ*(τ:ℝ)^2) (by positivity) ?_).trans ?_
    · intro ω hω
      have := (not_le.1 (show ¬ (q ω ≤ ENNReal.ofReal ((δ^(1/2:ℝ)*τ)^2)) from hω.2)).le
      rwa [mul_pow, hδs] at this
    · gcongr
      calc _ ≤ ∫⁻ ω in E2, (ENNReal.ofReal (ν^2*τ*R^(2*xc α)) *
            (∫⁻ s in Set.Ioc ((k:ℝ)*τ) (((k:ℝ)+1)*τ),
              {a : ℝ × Ω | D a.1.toNNReal a.2 ≠ 0}.indicator (fun _ => (1:ℝ≥0∞)) (s, ω))
            + ENNReal.ofReal (ν^2*τ^2*R^(2*xc α - N)*(2^b*Λ))) ∂P :=
            setLIntegral_mono' hE2m fun ω hω => qv_xi2 h p hb hτ k hΛ hR0 hω.1.1
        _ = ENNReal.ofReal (ν^2*τ*R^(2*xc α)) * (∫⁻ ω in E2,
            (∫⁻ s in Set.Ioc ((k:ℝ)*τ) (((k:ℝ)+1)*τ),
              {a : ℝ × Ω | D a.1.toNNReal a.2 ≠ 0}.indicator (fun _ => (1:ℝ≥0∞)) (s, ω)) ∂P)
            + ENNReal.ofReal (ν^2*τ^2*R^(2*xc α - N)*(2^b*Λ)) * P E2 := by
            rw [lintegral_add_right _ measurable_const, setLIntegral_const,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal (ν^2*τ*R^(2*xc α)) * rhoS h (1+L) τ k
            + ENNReal.ofReal (ν^2*τ^2*R^(2*xc α - N)*(2^b*Λ)) * 1 := by
            gcongr
            · have hsw := lintegral_lintegral_swap (μ := P.restrict E2)
                (ν := volume.restrict (Set.Ioc ((k:ℝ)*τ) (((k:ℝ)+1)*τ)))
                (f := fun ω s => {a : ℝ × Ω | D a.1.toNNReal a.2 ≠ 0}.indicator
                  (fun _ => (1:ℝ≥0∞)) (s, ω))
                ((measurable_const.indicator (nz_joint h)).comp measurable_swap).aemeasurable
              rw [hsw]
              unfold rhoS
              refine lintegral_mono fun s => ?_
              have hsm : MeasurableSet {ω | D s.toNNReal ω ≠ 0} :=
                (D_meas h _) (measurableSet_singleton (0:ℝ)).compl
              have e1 : ∀ ω, {a : ℝ × Ω | D a.1.toNNReal a.2 ≠ 0}.indicator
                  (fun _ => (1:ℝ≥0∞)) (s, ω)
                  = {ω | D s.toNNReal ω ≠ 0}.indicator (fun _ => (1:ℝ≥0∞)) ω := by
                intro ω; simp [Set.indicator]
              simp_rw [e1]
              rw [lintegral_indicator hsm, setLIntegral_const, one_mul,
                Measure.restrict_apply hsm]
              refine measure_mono fun ω hω => ⟨hω.2.1.2, hω.1⟩
            · exact prob_le_one
        _ = _ := by rw [mul_one]
  have P4 : ∫⁻ ω in E2, ENNReal.ofReal ((ζ ω)^2) ∂P ≤ ENNReal.ofReal (2*ε)
      + ENNReal.ofReal (c * δ⁻¹ * ν^2 * R^(2*xc α)) *
        (ENNReal.ofReal (τ:ℝ)⁻¹ * rhoS h (1+L) τ k) := by
    refine (sq_split_int (P := P) (f := ζ) hE2m (S := S) (fun ω hω => hω.1.1) hc0).trans ?_
    calc _ ≤ ENNReal.ofReal c * (ENNReal.ofReal (δ*(τ:ℝ)^2)⁻¹ *
      (ENNReal.ofReal (ν^2*τ*R^(2*xc α)) * rhoS h (1+L) τ k
        + ENNReal.ofReal (ν^2*τ^2*R^(2*xc α - N)*(2^b*Λ)))) + ENNReal.ofReal c⁻¹ * ENNReal.ofReal Q := by
          gcongr
      _ = ENNReal.ofReal (c * (δ*(τ:ℝ)^2)⁻¹ * (ν^2*τ*R^(2*xc α))) * rhoS h (1+L) τ k
          + (ENNReal.ofReal (c * (δ*(τ:ℝ)^2)⁻¹ * (ν^2*τ^2*R^(2*xc α - N)*(2^b*Λ)))
            + ENNReal.ofReal (c⁻¹ * Q)) := by
          rw [ENNReal.ofReal_mul (p := c * (δ*(τ:ℝ)^2)⁻¹) (by positivity),
            ENNReal.ofReal_mul (p := c * (δ*(τ:ℝ)^2)⁻¹) (by positivity),
            ENNReal.ofReal_mul hc0.le, ENNReal.ofReal_mul (p := c⁻¹) (by positivity)]
          ring
      _ ≤ ENNReal.ofReal (c * (δ*(τ:ℝ)^2)⁻¹ * (ν^2*τ*R^(2*xc α))) * rhoS h (1+L) τ k
          + (ENNReal.ofReal ε + ENNReal.ofReal ε) := by
          gcongr
          · refine le_trans (le_of_eq ?_) hR
            field_simp
          · exact hcQ.le
      _ = _ := by
          rw [← ENNReal.ofReal_add hε.le hε.le, ← two_mul, add_comm]
          congr 1
          have e5 : c * (δ*(τ:ℝ)^2)⁻¹ * (ν^2*τ*R^(2*xc α))
              = c * δ⁻¹ * ν^2 * R^(2*xc α) * (τ:ℝ)⁻¹ := by field_simp
          rw [e5, ENNReal.ofReal_mul (by positivity), mul_assoc]
  have hcover : Aev h τ k ⊆ (Sᶜ ∩ Aev h τ k) ∪ ((S ∩ Aev h τ k ∩ Yᶜ) ∪ (E1 ∪ E2)) := by
    intro ω hω
    by_cases h1 : ω ∈ S
    · by_cases h2 : ω ∈ Y
      · by_cases h3 : ω ∈ E1
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr ⟨⟨h1, h2⟩, h3⟩))
      · exact Or.inr (Or.inl ⟨⟨h1, hω⟩, h2⟩)
    · exact Or.inl ⟨h1, hω⟩
  calc _ ≤ _ := lintegral_mono_set hcover
    _ ≤ _ := lintegral_union_le _ _ _
    _ ≤ _ := add_le_add P1 ((lintegral_union_le _ _ _).trans
        (add_le_add P2 ((lintegral_union_le _ _ _).trans (add_le_add P3 P4))))
    _ = _ := by
        have : ENNReal.ofReal (5*ε) = ENNReal.ofReal ε + (ENNReal.ofReal ε + (ENNReal.ofReal ε
            + ENNReal.ofReal (2*ε))) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
        rw [this]
        simp only [add_assoc]


/-! ### Passage to the limit -/

lemma step_idx {τ : ℝ≥0} (hτ : 0 < τ) (k : ℕ) {s : ℝ} (hs : s ∈ Set.Ioc (0:ℝ) (k*τ)) :
    ∃ i < k, s ∈ Set.Ioc ((i:ℝ)*τ) (((i:ℝ)+1)*τ) ∧
      ∀ j : ℕ, j ≠ i → s ∉ Set.Ioc ((j:ℝ)*τ) (((j:ℝ)+1)*τ) := by
  obtain ⟨i, hik, h1, h2, -⟩ := (step_sum (fun _ => 1) τ k s).2 hs
  have hτ' : (0:ℝ) < τ := by exact_mod_cast hτ
  refine ⟨i, hik, ⟨h1, h2⟩, fun j hj hc => ?_⟩
  rcases lt_or_gt_of_ne hj with h | h
  · have : (j:ℝ) + 1 ≤ i := by exact_mod_cast h
    have := hc.2
    nlinarith
  · have : (i:ℝ) + 1 ≤ j := by exact_mod_cast h
    have := hc.1
    nlinarith

lemma H_bdd (h : Core P 𝓕 B α ν D H) (t : ℝ≥0) (ω : Ω) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, s ≤ t → |H s.toNNReal ω| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    (h.Hc ω).continuousOn
  refine ⟨M, (norm_nonneg _).trans (hM 0 ⟨le_rfl, t.2⟩), fun s hs => ?_⟩
  exact hM s.toNNReal ⟨s.toNNReal.2, Real.toNNReal_le_iff_le_coe.2 hs⟩

lemma ker_int {a t : ℝ} (ha : -1 < a) (ht : 0 < t) :
    ∫⁻ s in Set.Ioo 0 t, ENNReal.ofReal ((t-s)^a) < ⊤ := by
  have hii : IntervalIntegrable (fun s : ℝ => (t-s)^a) volume 0 t := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) ha).comp_sub_left t
    simpa using h.symm
  have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).1 hii
  have h2 := (h1.mono_set Set.Ioo_subset_Ioc_self)
  exact h2.lintegral_lt_top

lemma diffG_meas (h : Core P 𝓕 B α ν D H) (τ : ℝ≥0) (k : ℕ) (r : ℝ≥0) :
    Measurable (Function.uncurry fun s ω => ((Set.Ioo (0 : ℝ) r).indicator
      (fun s => ((r:ℝ) - s) ^ (-α)) s - kap α τ k s) * H s.toNNReal ω) := by
  have h1 : Measurable fun s : ℝ => (Set.Ioo (0 : ℝ) r).indicator
      (fun s => ((r:ℝ) - s) ^ (-α)) s - kap α τ k s := (ker_meas (r:ℝ)).sub (kap_meas τ k)
  exact (h1.comp measurable_fst).mul (H_joint H h.Hc (Hmeas h))

/-- The discrete approximation converges to `D` in probability. -/
lemma ys_conv (h : Core P 𝓕 B α ν D H) {τ : ℕ → ℝ≥0} (hτ : ∀ n, 0 < τ n)
    (hτ0 : Tendsto (fun n => (τ n : ℝ)) atTop (𝓝 0)) {r : ℝ≥0} (hr : 0 < r) (k : ℕ → ℕ)
    (hk1 : ∀ n, (k n : ℝ) * τ n < r) (hk2 : ∀ n, (r:ℝ) ≤ ((k n:ℝ)+1) * τ n) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P {ω | ε ≤ |D r ω - ys h (τ n) (k n) ω|}) atTop (𝓝 0) := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  refine conv0 h.setup (fun n => diffG_meas h (τ n) (k n) r) (fun n => ito_diff h (τ n) (k n) r)
    (fun n => (D_meas h r).sub (ys_meas h _ _)) ?_ hε
  intro ω
  obtain ⟨M, hM0, hM⟩ := H_bdd h r ω
  have ha : -1 < -(2*α) := by linarith [h.a1]
  have hz : ∫⁻ s in Set.Ioi (0 : ℝ), (0 : ℝ≥0∞) = 0 := by simp
  unfold qv
  rw [← hz]
  have hout : ∀ n, ∀ s ∈ Set.Ioi (0:ℝ), s ∉ Set.Ioo (0:ℝ) r → ((Set.Ioo (0 : ℝ) r).indicator
      (fun s => ((r:ℝ) - s) ^ (-α)) s - kap α (τ n) (k n) s) = 0 := by
    intro n s hs0 hs
    have hsr : (r:ℝ) ≤ s := by
      by_contra hcon
      exact hs ⟨hs0, not_le.1 hcon⟩
    rw [Set.indicator_of_notMem hs, (kap_bounds h.a0 (hτ n) (k n) s).1, sub_zero]
    intro hc
    linarith [hc.2, hk1 n]
  have hin : ∀ n, ∀ s ∈ Set.Ioo (0:ℝ) r, 0 ≤ ((r:ℝ) - s) ^ (-α) - kap α (τ n) (k n) s ∧
      0 ≤ kap α (τ n) (k n) s := by
    intro n s hs
    have hrs : 0 < (r:ℝ) - s := by linarith [hs.2]
    have hτn : (0:ℝ) < τ n := by exact_mod_cast hτ n
    by_cases hc : s ∈ Set.Ioc (0:ℝ) (k n * τ n)
    · have h1 := (kap_bounds h.a0 (hτ n) (k n) s).2 hc
      have h2 : (((k n:ℝ)+1)*τ n - s)^(-α) ≤ ((r:ℝ)-s)^(-α) :=
        Real.rpow_le_rpow_of_nonpos hrs (by linarith [hk2 n]) (by linarith [h.a0])
      refine ⟨by linarith [h1.2], le_trans (Real.rpow_nonneg ?_ _) h1.1⟩
      linarith [hk2 n]
    · rw [(kap_bounds h.a0 (hτ n) (k n) s).1 hc]
      exact ⟨by rw [sub_zero]; positivity, le_rfl⟩
  refine tendsto_lintegral_of_dominated_convergence
    ((Set.Ioo (0:ℝ) r).indicator fun s => ENNReal.ofReal (M^2 * ((r:ℝ)-s)^(-(2*α)))) ?_ ?_ ?_ ?_
  · intro n
    exact ENNReal.measurable_ofReal.comp (((diffG_meas h (τ n) (k n) r).comp
      (measurable_id.prodMk measurable_const)).pow_const 2)
  · intro n
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs0 => ?_)
    by_cases hs : s ∈ Set.Ioo (0:ℝ) r
    · beta_reduce
      rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := hin n s hs
      have h2 := hM s hs.2.le
      have hrs : 0 < (r:ℝ) - s := by linarith [hs.2]
      have h3 : (H s.toNNReal ω)^2 ≤ M^2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      have h4 : (((r:ℝ) - s) ^ (-α) - kap α (τ n) (k n) s)^2 ≤ ((r:ℝ)-s)^(-(2*α)) := by
        have : ((r:ℝ)-s)^(-(2*α)) = (((r:ℝ)-s)^(-α))^2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hrs.le]; congr 1; push_cast; ring
        rw [this]
        exact pow_le_pow_left₀ h1.1 (by linarith [h1.2]) 2
      rw [mul_pow, mul_comm]
      exact mul_le_mul h3 h4 (sq_nonneg _) (sq_nonneg _)
    · beta_reduce
      rw [hout n s hs0 hs]; simp
  · rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
    have : ∀ s, ENNReal.ofReal (M^2 * ((r:ℝ)-s)^(-(2*α)))
        = ENNReal.ofReal (M^2) * ENNReal.ofReal (((r:ℝ)-s)^(-(2*α))) := fun s =>
      ENNReal.ofReal_mul (sq_nonneg _)
    simp_rw [this]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_).ne
    exact (lintegral_mono_set Set.inter_subset_left).trans_lt (ker_int ha hr')
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs0 => ?_)
    by_cases hs : s ∈ Set.Ioo (0:ℝ) r
    · have hrs : 0 < (r:ℝ) - s := by linarith [hs.2]
      have hkl : Tendsto (fun n => kap α (τ n) (k n) s) atTop (𝓝 (((r:ℝ)-s)^(-α))) := by
        have h1 : Tendsto (fun n => ((r:ℝ) - s + 2 * τ n)^(-α)) atTop (𝓝 (((r:ℝ)-s)^(-α))) := by
          have h2 : Tendsto (fun n => (r:ℝ) - s + 2 * τ n) atTop (𝓝 ((r:ℝ)-s)) := by
            simpa using (hτ0.const_mul 2).const_add ((r:ℝ)-s)
          exact h2.rpow_const (Or.inl hrs.ne')
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
        · filter_upwards [hτ0.eventually_lt_const hrs] with n hn
          have hτn : (0:ℝ) < τ n := by exact_mod_cast hτ n
          have hc : s ∈ Set.Ioc (0:ℝ) (k n * τ n) := ⟨hs.1, by linarith [hk2 n]⟩
          refine le_trans ?_ ((kap_bounds h.a0 (hτ n) (k n) s).2 hc).1
          refine Real.rpow_le_rpow_of_nonpos ?_ ?_ (by linarith [h.a0])
          · linarith [hk2 n]
          · linarith [hk1 n]
        · exact Eventually.of_forall fun n => by linarith [(hin n s hs).1]
      have h3 := (((tendsto_const_nhds (x := ((r:ℝ)-s)^(-α))).sub hkl).mul_const
        (H s.toNNReal ω)).pow 2
      rw [sub_self, zero_mul, zero_pow two_ne_zero] at h3
      have h4 := (ENNReal.continuous_ofReal.tendsto 0).comp h3
      rw [ENNReal.ofReal_zero] at h4
      refine h4.congr fun n => ?_
      simp only [Function.comp]
      rw [Set.indicator_of_mem hs]
    · refine tendsto_const_nhds.congr fun n => ?_
      beta_reduce
      rw [hout n s hs0 hs]; simp

/-- The last noise step is negligible. -/
lemma last_conv (h : Core P 𝓕 B α ν D H) {τ : ℕ → ℝ≥0} (hτ : ∀ n, 0 < τ n)
    (hτ0 : Tendsto (fun n => (τ n : ℝ)) atTop (𝓝 0)) {t : ℝ≥0} (k : ℕ → ℕ)
    (hk : ∀ n, ((k n:ℝ)+1) * τ n = t) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P {ω | ε ≤ |(τ n:ℝ)^(-α) * xi h (τ n) (k n) ω|}) atTop (𝓝 0) := by
  refine conv0 h.setup (G := fun n s ω => (τ n:ℝ)^(-α) *
      stepG H (k n*τ n) ((k n+1)*τ n) s ω)
    (fun n => measurable_const.mul (stepG_meas H h.Hc (Hmeas h) _ _))
    (fun n => xi_ito h (τ n) (k n) (fun _ => _) measurable_const)
    (fun n => measurable_const.mul (xi_meas h _ _)) ?_ hε
  intro ω
  obtain ⟨M, hM0, hM⟩ := H_bdd h t ω
  have ha : 0 < 1 - 2*α := by linarith [h.a1]
  have hlim : Tendsto (fun n => ENNReal.ofReal (M^2 * (τ n:ℝ)^(1-2*α))) atTop (𝓝 0) := by
    have h1 := (hτ0.rpow_const (Or.inr ha.le)).const_mul (M^2)
    rw [Real.zero_rpow ha.ne', mul_zero] at h1
    have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
    rw [ENNReal.ofReal_zero] at h2
    exact h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => zero_le) (fun n => ?_)
  have hτn : (0:ℝ) < τ n := by exact_mod_cast hτ n
  unfold qv
  calc _ ≤ ∫⁻ s in Set.Ioi (0:ℝ), (Set.Ioc ((k n:ℝ)*τ n) (((k n:ℝ)+1)*τ n)).indicator
          (fun _ => ENNReal.ofReal (((τ n:ℝ)^(-α) * M)^2)) s := by
        refine lintegral_mono fun s => ?_
        by_cases hs : s ∈ Set.Ioc ((k n:ℝ)*τ n) (((k n:ℝ)+1)*τ n)
        · have e1 : stepG H (k n*τ n) ((k n+1)*τ n) s ω = H s.toNNReal ω := by
            unfold stepG
            refine Set.indicator_of_mem ?_ _
            simpa only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one] using hs
          rw [Set.indicator_of_mem hs]
          beta_reduce
          rw [e1]
          refine ENNReal.ofReal_le_ofReal ?_
          have h2 := hM s (by rw [← hk n]; exact hs.2)
          rw [mul_pow, mul_pow, ← sq_abs (H s.toNNReal ω)]
          gcongr
        · have e1 : stepG H (k n*τ n) ((k n+1)*τ n) s ω = 0 := by
            unfold stepG
            refine Set.indicator_of_notMem ?_ _
            simpa only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one] using hs
          simp [e1]
    _ ≤ ENNReal.ofReal (((τ n:ℝ)^(-α) * M)^2)
          * volume (Set.Ioc ((k n:ℝ)*τ n) (((k n:ℝ)+1)*τ n)) := by
        refine (setLIntegral_le_lintegral _ _).trans ?_
        rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const]
    _ = _ := by
        rw [Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have e2 : (τ n:ℝ)^(1-2*α) = ((τ n:ℝ)^(-α))^2 * τ n := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hτn.le]
          nth_rewrite 3 [← Real.rpow_one (τ n:ℝ)]
          rw [← Real.rpow_add hτn]; congr 1; push_cast; ring
        rw [e2]; ring

/-- `D_s ≠ 0` while the approximation is at the critical scale has vanishing probability. -/
lemma Y_conv (h : Core P 𝓕 B α ν D H) {τ : ℕ → ℝ≥0} (hτ : ∀ n, 0 < τ n)
    (hτ0 : Tendsto (fun n => (τ n : ℝ)) atTop (𝓝 0)) {r : ℝ≥0} (hr : 0 < r) (k : ℕ → ℕ)
    (hk1 : ∀ n, (k n : ℝ) * τ n < r) (hk2 : ∀ n, (r:ℝ) ≤ ((k n:ℝ)+1) * τ n) (M : ℝ) :
    Tendsto (fun n => P (Yev h M (τ n) (k n) ∩ {ω | D r ω ≠ 0})) atTop (𝓝 0) := by
  have hprob := h.setup.prob
  have hDm := D_meas h r
  have hsm : Tendsto (fun j : ℕ => P {ω | 0 < |D r ω| ∧ |D r ω| < 2 * (1/((j:ℝ)+1))}) atTop
      (𝓝 (P ∅)) := by
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty
      (fun j => (measurableSet_lt measurable_const (continuous_abs.measurable.comp hDm)).inter
        (measurableSet_lt (continuous_abs.measurable.comp hDm) measurable_const)) ?_
    refine ae_of_all _ fun ω => ?_
    by_cases h0 : 0 < |D r ω|
    · have h1 : Tendsto (fun j : ℕ => 2 * (1/((j:ℝ)+1))) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
      filter_upwards [h1.eventually_lt_const h0] with j hj
      constructor
      · intro hc; exact absurd hc.2 (not_lt.2 hj.le)
      · intro hc; exact hc.elim
    · refine Eventually.of_forall fun j => ⟨fun hc => absurd hc.1 h0, fun hc => hc.elim⟩
  rw [measure_empty] at hsm
  rw [ENNReal.tendsto_nhds_zero] at hsm ⊢
  intro η hη
  have hη2 : 0 < η/2 := ENNReal.div_pos hη.ne' (by simp)
  obtain ⟨j, hj⟩ := (hsm (η/2) hη2).exists
  set ε : ℝ := 1/((j:ℝ)+1) with hε
  have hε0 : 0 < ε := by positivity
  have h1 := (ENNReal.tendsto_nhds_zero.1 (ys_conv h hτ hτ0 hr k hk1 hk2 hε0)) (η/2) hη2
  have h2 : Tendsto (fun n => M * (τ n:ℝ)^(1-α)) atTop (𝓝 0) := by
    have ha : 0 < 1 - α := by linarith [h.a1]
    have := (hτ0.rpow_const (Or.inr ha.le)).const_mul M
    rwa [Real.zero_rpow ha.ne', mul_zero] at this
  filter_upwards [h1, h2.eventually_lt_const hε0] with n n1 n2
  calc _ ≤ P ({ω | ε ≤ |D r ω - ys h (τ n) (k n) ω|} ∪
        {ω | 0 < |D r ω| ∧ |D r ω| < 2 * ε}) := by
        refine measure_mono fun ω hω => ?_
        by_cases hc : ε ≤ |D r ω - ys h (τ n) (k n) ω|
        · exact Or.inl hc
        · right
          have h3 : |ys h (τ n) (k n) ω| ≤ M * (τ n:ℝ)^(1-α) := hω.1
          have h4 := abs_sub_abs_le_abs_sub (D r ω) (ys h (τ n) (k n) ω)
          exact ⟨abs_pos.2 hω.2, by linarith [not_le.1 hc]⟩
    _ ≤ _ := measure_union_le _ _
    _ ≤ η/2 + η/2 := add_le_add n1 hj
    _ = η := ENNReal.add_halves η

/-- Remainder in the discrete convexity inequality. -/
noncomputable def Rem (h : Core P 𝓕 B α ν D H) (τ : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑ i ∈ range (n+1), ENNReal.ofReal ((((n:ℝ)-i+1)*τ)^(-α) * τ) *
    (Aev h τ i).indicator (fun ω => ENNReal.ofReal ((|xi h τ i ω|/τ)^2)) ω

lemma Rem_meas (h : Core P 𝓕 B α ν D H) (τ : ℝ≥0) (n : ℕ) : Measurable (Rem h τ n) := by
  unfold Rem
  refine Finset.measurable_sum _ fun i _ => measurable_const.mul (Measurable.indicator ?_
    (Aev_meas h τ i))
  exact ENNReal.measurable_ofReal.comp
    (((continuous_abs.measurable.comp (xi_meas h τ i)).div_const _).pow_const _)

/-- Time-dependent form of the averaged probabilities. -/
noncomputable def gS (h : Core P 𝓕 B α ν D H) (t : ℝ) (M : ℝ) (τ : ℝ≥0) (n : ℕ) (s : ℝ) : ℝ≥0∞ :=
  ∑ i ∈ range (n+1), (Set.Ioc ((i:ℝ)*τ) (((i:ℝ)+1)*τ)).indicator
    (fun s => ENNReal.ofReal ((t-s)^(-α)) * P (Yev h M τ i ∩ {ω | D s.toNNReal ω ≠ 0})) s

lemma PY_meas (h : Core P 𝓕 B α ν D H) (M : ℝ) (τ : ℝ≥0) (i : ℕ) :
    Measurable fun s : ℝ => P (Yev h M τ i ∩ {ω | D s.toNNReal ω ≠ 0}) := by
  have := h.setup.prob
  exact measurable_measure_prodMk_left
    ((measurable_snd (Yev_meas h M τ i)).inter (nz_joint h))

lemma gS_meas (h : Core P 𝓕 B α ν D H) (t M : ℝ) (τ : ℝ≥0) (n : ℕ) : Measurable (gS h t M τ n) := by
  unfold gS
  refine Finset.measurable_sum _ fun i _ => Measurable.indicator ?_ measurableSet_Ioc
  exact (ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_id).pow_const _)).mul
    (PY_meas h M τ i)

lemma gS_val (h : Core P 𝓕 B α ν D H) (t M : ℝ) {τ : ℝ≥0} (hτ : 0 < τ) (n : ℕ) (s : ℝ) :
    (s ∉ Set.Ioc (0:ℝ) (((n:ℝ)+1)*τ) → gS h t M τ n s = 0) ∧
    (s ∈ Set.Ioc (0:ℝ) (((n:ℝ)+1)*τ) → ∃ i : ℕ, (i:ℝ)*τ < s ∧ s ≤ ((i:ℝ)+1)*τ ∧ gS h t M τ n s
      = ENNReal.ofReal ((t-s)^(-α)) * P (Yev h M τ i ∩ {ω | D s.toNNReal ω ≠ 0})) := by
  have hτ' : (0:ℝ) < τ := by exact_mod_cast hτ
  constructor
  · intro hs
    refine sum_eq_zero fun i hi => Set.indicator_of_notMem (fun hc => hs ⟨?_, ?_⟩) _
    · exact lt_of_le_of_lt (by positivity) hc.1
    · refine hc.2.trans ?_
      have : (i:ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hi)
      gcongr
  · intro hs
    obtain ⟨i, hi, h1, h2⟩ := step_idx hτ (n+1) (s := s) (by push_cast; exact hs)
    refine ⟨i, h1.1, h1.2, ?_⟩
    unfold gS
    rw [sum_eq_single_of_mem i (mem_range.2 hi), Set.indicator_of_mem h1]
    intro j _ hj
    exact Set.indicator_of_notMem (h2 j hj) _

lemma coef_le (hα0 : 0 < α) {τ : ℝ≥0} (hτ : 0 < τ) {n i : ℕ} (hi : i ≤ n) {s : ℝ}
    (hs : s ∈ Set.Ioo ((i:ℝ)*τ) (((i:ℝ)+1)*τ)) :
    (((n:ℝ)-i+1)*τ)^(-α) ≤ (((n:ℝ)+1)*τ - s)^(-α) := by
  have hτ' : (0:ℝ) < τ := by exact_mod_cast hτ
  have : (i:ℝ) ≤ n := by exact_mod_cast hi
  refine Real.rpow_le_rpow_of_nonpos ?_ ?_ (by linarith)
  · nlinarith [hs.2]
  · nlinarith [hs.1]

/-- The expected remainder tends to zero. -/
lemma Rem_conv (h : Core P 𝓕 B α ν D H) {τ : ℕ → ℝ≥0} (hτ : ∀ n, 0 < τ n)
    (hτ0 : Tendsto (fun n => (τ n : ℝ)) atTop (𝓝 0)) {t : ℝ≥0} (ht : 0 < t)
    (hk : ∀ n : ℕ, ((n:ℝ)+1) * τ n = t) :
    Tendsto (fun n => ∫⁻ ω, Rem h (τ n) n ω ∂P) atTop (𝓝 0) := by
  have hprob := h.setup.prob
  obtain ⟨N, θ, e, b, p⟩ := par_exists h.a0 h.a1
  have hb : 0 ≤ b := by
    have := p.bt; have := p.t0; have := h.a0
    by_contra hc
    push Not at hc
    nlinarith
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have haa : -1 < -α := by linarith [h.a1]
  have hCt := ker_int haa ht'
  set Ct := ∫⁻ s in Set.Ioo (0:ℝ) t, ENNReal.ofReal (((t:ℝ)-s)^(-α)) with hCtd
  -- main bound
  have main : ∀ ε : ℝ, 0 < ε → ∃ M K : ℝ, 0 < K ∧ ∀ n, ∫⁻ ω, Rem h (τ n) n ω ∂P
      ≤ ENNReal.ofReal (5*ε) * Ct + ENNReal.ofReal K * ∫⁻ s in Set.Ioi (0:ℝ), gS h t M (τ n) n s := by
    intro ε hε
    obtain ⟨M, K, hM, hK, hMK⟩ := rem_est h p hb hε
    refine ⟨M, K, hK, fun n => ?_⟩
    have hτn : (0:ℝ) < τ n := by exact_mod_cast hτ n
    set T := τ n
    have hstep : ∀ i ∈ range (n+1), ∫⁻ ω, ENNReal.ofReal ((((n:ℝ)-i+1)*T)^(-α) * T) *
        (Aev h T i).indicator (fun ω => ENNReal.ofReal ((|xi h T i ω|/T)^2)) ω ∂P
        ≤ ENNReal.ofReal (5*ε) * (∫⁻ s in Set.Ioo ((i:ℝ)*T) (((i:ℝ)+1)*T),
            ENNReal.ofReal (((t:ℝ)-s)^(-α)))
          + ENNReal.ofReal K * ∫⁻ s in Set.Ioo ((i:ℝ)*T) (((i:ℝ)+1)*T),
            ENNReal.ofReal (((t:ℝ)-s)^(-α)) * P (Yev h M T i ∩ {ω | D s.toNNReal ω ≠ 0}) := by
      intro i hi
      have hin : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
      set a := (((n:ℝ)-i+1)*T)^(-α) with ha
      have ha0 : 0 ≤ a := by
        have : (i:ℝ) ≤ n := by exact_mod_cast hin
        exact Real.rpow_nonneg (by nlinarith) _
      have hcoef : ∀ s ∈ Set.Ioo ((i:ℝ)*T) (((i:ℝ)+1)*T), a ≤ ((t:ℝ)-s)^(-α) := by
        intro s hs
        rw [← hk n]; exact coef_le h.a0 (hτ n) hin hs
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator (Aev_meas h T i)]
      calc _ ≤ ENNReal.ofReal (a*T) * (ENNReal.ofReal (5*ε)
              + ENNReal.ofReal K * (ENNReal.ofReal (T:ℝ)⁻¹ * rhoS h M T i)) := by
            gcongr; exact hMK T (hτ n) i
        _ = ENNReal.ofReal (5*ε) * (ENNReal.ofReal a * ENNReal.ofReal T)
              + ENNReal.ofReal K * (ENNReal.ofReal a * rhoS h M T i) := by
            have e1 : ENNReal.ofReal (a*T) * ENNReal.ofReal (T:ℝ)⁻¹ = ENNReal.ofReal a := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
            rw [mul_add, ENNReal.ofReal_mul ha0 (q := (T:ℝ))]
            rw [ENNReal.ofReal_mul ha0] at e1
            calc _ = ENNReal.ofReal (5*ε) * (ENNReal.ofReal a * ENNReal.ofReal T)
                + ENNReal.ofReal K * ((ENNReal.ofReal a * ENNReal.ofReal T
                  * ENNReal.ofReal (T:ℝ)⁻¹) * rhoS h M T i) := by ring
              _ = _ := by rw [e1]
        _ ≤ _ := by
            gcongr
            · calc _ = ∫⁻ s in Set.Ioo ((i:ℝ)*T) (((i:ℝ)+1)*T), ENNReal.ofReal a := by
                    rw [setLIntegral_const, Real.volume_Ioo]; congr 2; ring
                _ ≤ _ := setLIntegral_mono' measurableSet_Ioo fun s hs =>
                    ENNReal.ofReal_le_ofReal (hcoef s hs)
            · unfold rhoS
              rw [← setLIntegral_congr (Ioo_ae_eq_Ioc (a := (i:ℝ)*T) (b := ((i:ℝ)+1)*T)),
                ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
              gcongr
              exact hcoef s hs
    have hsum1 : ∑ i ∈ range (n+1), ∫⁻ s in Set.Ioo ((i:ℝ)*T) (((i:ℝ)+1)*T),
        ENNReal.ofReal (((t:ℝ)-s)^(-α)) ≤ Ct := by
      rw [← lintegral_biUnion_finset]
      · refine lintegral_mono_set ?_
        intro s hs
        simp only [Set.mem_iUnion] at hs
        obtain ⟨i, hi, hs⟩ := hs
        have : (i:ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hi)
        refine ⟨lt_of_le_of_lt (by positivity) hs.1, lt_of_lt_of_le hs.2 ?_⟩
        rw [← hk n]; gcongr
      · intro i _ j _ hij
        refine Set.disjoint_left.2 fun s h1 h2 => ?_
        rcases lt_or_gt_of_ne hij with hc | hc
        · have : (i:ℝ) + 1 ≤ j := by exact_mod_cast hc
          have := h1.2; have := h2.1
          nlinarith
        · have : (j:ℝ) + 1 ≤ i := by exact_mod_cast hc
          have := h1.1; have := h2.2
          nlinarith
      · exact fun i _ => measurableSet_Ioo
    have hsum2 : ∑ i ∈ range (n+1), ∫⁻ s in Set.Ioo ((i:ℝ)*T) (((i:ℝ)+1)*T),
        ENNReal.ofReal (((t:ℝ)-s)^(-α)) * P (Yev h M T i ∩ {ω | D s.toNNReal ω ≠ 0})
        ≤ ∫⁻ s in Set.Ioi (0:ℝ), gS h t M T n s := by
      unfold gS
      rw [lintegral_finsetSum]
      · refine sum_le_sum fun i _ => ?_
        rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
        refine lintegral_mono_set fun s hs => ⟨⟨hs.1, hs.2.le⟩, ?_⟩
        exact lt_of_le_of_lt (by positivity) hs.1
      · intro i _
        refine Measurable.indicator ?_ measurableSet_Ioc
        exact (ENNReal.measurable_ofReal.comp
          ((measurable_const.sub measurable_id).pow_const _)).mul (PY_meas h M T i)
    unfold Rem
    rw [lintegral_finsetSum]
    · calc _ ≤ _ := sum_le_sum hstep
        _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        _ ≤ _ := by gcongr
    · intro i _
      refine measurable_const.mul (Measurable.indicator ?_ (Aev_meas h T i))
      exact ENNReal.measurable_ofReal.comp
        (((continuous_abs.measurable.comp (xi_meas h T i)).div_const _).pow_const _)
  -- dominated convergence
  have hg : ∀ M : ℝ, Tendsto (fun n => ∫⁻ s in Set.Ioi (0:ℝ), gS h t M (τ n) n s) atTop (𝓝 0) := by
    intro M
    have hz : ∫⁻ s in Set.Ioi (0 : ℝ), (0 : ℝ≥0∞) = 0 := by simp
    rw [← hz]
    refine tendsto_lintegral_of_dominated_convergence
      ((Set.Ioc (0:ℝ) t).indicator fun s => ENNReal.ofReal (((t:ℝ)-s)^(-α)))
      (fun n => gS_meas h _ _ _ _) ?_ ?_ ?_
    · intro n
      refine ae_of_all _ fun s => ?_
      have hv := gS_val h t M (hτ n) n s
      rw [hk n] at hv
      by_cases hs : s ∈ Set.Ioc (0:ℝ) t
      · obtain ⟨i, -, -, hi⟩ := hv.2 hs
        rw [hi, Set.indicator_of_mem hs]
        exact mul_le_of_le_one_right' prob_le_one
      · rw [hv.1 hs]; exact zero_le
    · rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
      refine ((lintegral_mono_set Set.inter_subset_left).trans_lt ?_).ne
      rw [← setLIntegral_congr (Ioo_ae_eq_Ioc (a := (0:ℝ)) (b := (t:ℝ)))]
      exact hCt
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs0 => ?_)
      by_cases hs : s ∈ Set.Ioc (0:ℝ) t
      · have hv := fun n => (gS_val h t M (hτ n) n s).2 (by rw [hk n]; exact hs)
        choose i i1 i2 i3 using hv
        have hsr : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs.1.le
        have hY := Y_conv h hτ hτ0 (r := s.toNNReal) (Real.toNNReal_pos.2 hs.1) i
          (fun n => by rw [hsr]; exact i1 n) (fun n => by rw [hsr]; exact i2 n) M
        have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (((t:ℝ)-s)^(-α))) hY
          (Or.inr ENNReal.ofReal_ne_top)
        rw [mul_zero] at h2
        exact h2.congr fun n => (i3 n).symm
      · refine tendsto_const_nhds.congr fun n => ?_
        exact ((gS_val h t M (hτ n) n s).1 (by rw [hk n]; exact hs)).symm
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  by_cases hηt : η = ⊤
  · exact Eventually.of_forall fun n => by simp [hηt]
  have hη2 : 0 < η/2 := ENNReal.div_pos hη.ne' (by simp)
  obtain ⟨ε, hε, hεη⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal (5*ε) * Ct ≤ η/2 := by
    have h1 : Tendsto (fun j : ℕ => ENNReal.ofReal (5*(1/((j:ℝ)+1))) * Ct) atTop (𝓝 0) := by
      have h2 : Tendsto (fun j : ℕ => 5*(1/((j:ℝ)+1))) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 5
      have h3 := (ENNReal.continuous_ofReal.tendsto 0).comp h2
      rw [ENNReal.ofReal_zero] at h3
      have h4 := ENNReal.Tendsto.mul_const (b := Ct) h3 (Or.inr hCt.ne)
      rwa [zero_mul] at h4
    obtain ⟨j, hj⟩ := (ENNReal.tendsto_nhds_zero.1 h1 (η/2) hη2).exists
    exact ⟨1/((j:ℝ)+1), by positivity, hj⟩
  obtain ⟨M, K, hK, hb⟩ := main ε hε
  have h5 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal K) (hg M)
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h5
  filter_upwards [ENNReal.tendsto_nhds_zero.1 h5 (η/2) hη2] with n hn
  calc _ ≤ _ := hb n
    _ ≤ η/2 + η/2 := add_le_add hεη hn
    _ = η := ENNReal.add_halves η


/-! ### Discrete Volterra convexity -/

lemma ratio_mono (a : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hlc : ∀ n, a (n+1)^2 ≤ a n * a (n+2)) (m k : ℕ) :
    a (m+1) * a (m+k) ≤ a (m+k+1) * a m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := hlc (m+k)
    have p0 := ha (m+k)
    have p1 := ha (m+k+1)
    have pm := ha m
    have e1 : m + (k+1) = m+k+1 := by ring
    rw [e1]
    have e2 : m+k+1+1 = m+k+2 := by ring
    rw [e2]
    have h2 : a (m+1) * a (m+k) * a (m+k+1) ≤ a (m+k+2) * a m * a (m+k) := by
      calc a (m+1) * a (m+k) * a (m+k+1) ≤ a (m+k+1) * a m * a (m+k+1) :=
            mul_le_mul_of_nonneg_right ih p1.le
        _ = a (m+k+1)^2 * a m := by ring
        _ ≤ a (m+k) * a (m+k+2) * a m := mul_le_mul_of_nonneg_right h1 pm.le
        _ = _ := by ring
    have h3 : (a (m+1) * a (m+k+1)) * a (m+k) ≤ (a (m+k+2) * a m) * a (m+k) := by
      linarith
    exact le_of_mul_le_mul_right h3 p0

lemma kaluza (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hanti : Antitone a)
    (hlc : ∀ n, a (n+1)^2 ≤ a n * a (n+2)) :
    ∃ l : ℕ → ℝ, 0 < l 0 ∧ (∀ n, l (n+1) ≤ 0) ∧ (∀ n, 0 ≤ ∑ i ∈ range (n+1), l i) ∧
      (∀ n, ∑ i ∈ range (n+1), l i * a (n-i) = if n = 0 then 1 else 0) := by
  set A : PowerSeries ℝ := PowerSeries.mk a with hA
  have hc : PowerSeries.constantCoeff A ≠ 0 := by
    simp [hA, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, (ha 0).ne']
  set l : ℕ → ℝ := fun n => PowerSeries.coeff n A⁻¹ with hl
  have hE : ∀ n, ∑ i ∈ range (n+1), l i * a (n-i) = if n = 0 then 1 else 0 := by
    intro n
    have h := congrArg (PowerSeries.coeff n) (PowerSeries.inv_mul_cancel A hc)
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    simpa [hA, hl] using h
  have h0 : l 0 * a 0 = 1 := by simpa using hE 0
  have hl0 : 0 < l 0 := by
    by_contra hcon
    push Not at hcon
    nlinarith [ha 0, mul_nonpos_of_nonpos_of_nonneg hcon (ha 0).le]
  have hneg : ∀ n, l (n+1) ≤ 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have e1 := hE (n+1)
      rw [sum_range_succ] at e1
      simp only [Nat.succ_ne_zero, if_false, Nat.sub_self] at e1
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp at e1
        have : 0 < l 0 * a 1 := mul_pos hl0 (ha 1)
        by_contra hcon
        push Not at hcon
        have := mul_pos hcon (ha 0)
        simp at this
        linarith
      · have e2 := hE n
        rw [if_neg hn.ne'] at e2
        have key : 0 ≤ ∑ i ∈ range (n+1), l i * (a n * a (n+1-i) - a (n+1) * a (n-i)) := by
          apply sum_nonneg
          intro i hi
          rcases i with _ | j
          · simp [mul_comm]
          · have hj : j + 1 ≤ n := by simpa [Nat.lt_succ_iff] using hi
            have hlj := ih j (by omega)
            have hr := ratio_mono a ha hlc (n-(j+1)) (j+1)
            have e3 : n-(j+1)+1 = n+1-(j+1) := by omega
            have e4 : n-(j+1)+(j+1) = n := by omega
            rw [e4, e3] at hr
            apply mul_nonneg_of_nonpos_of_nonpos hlj
            linarith
        have e5 : ∑ i ∈ range (n+1), l i * (a n * a (n+1-i) - a (n+1) * a (n-i))
            = a n * ∑ i ∈ range (n+1), l i * a (n+1-i)
              - a (n+1) * ∑ i ∈ range (n+1), l i * a (n-i) := by
          rw [mul_sum, mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun i _ => by ring
        rw [e5, e2, mul_zero, sub_zero] at key
        have h6 := nonneg_of_mul_nonneg_right key (ha n)
        by_contra hcon
        push Not at hcon
        have := mul_pos hcon (ha 0)
        linarith
  refine ⟨l, hl0, hneg, ?_, hE⟩
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hl0.le
  have e2 := hE n
  rw [if_neg hn.ne'] at e2
  have h7 : ∑ i ∈ range (n+1), l i * a (n-i) ≤ ∑ i ∈ range (n+1), l i * a n := by
    apply sum_le_sum
    intro i _
    rcases i with _ | j
    · simp
    · exact mul_le_mul_of_nonpos_left (hanti (Nat.sub_le _ _)) (hneg j)
  rw [e2, ← sum_mul] at h7
  exact nonneg_of_mul_nonneg_left h7 (ha n)

/-- Discrete Volterra convexity inequality. -/
lemma volterra_convex (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hanti : Antitone a)
    (hlc : ∀ n, a (n+1)^2 ≤ a n * a (n+2)) (φ ψ : ℝ → ℝ)
    (hφ : ∀ x y, φ x + ψ x * (y - x) ≤ φ y) (hφ0 : φ 0 = 0)
    (ξ x : ℕ → ℝ) (hx : ∀ n, x n = ∑ i ∈ range (n+1), a (n-i) * ξ i) (n : ℕ) :
    φ (x n) ≤ ∑ i ∈ range (n+1), a (n-i) * (ψ (x i) * ξ i) := by
  obtain ⟨l, hl0, hneg, hsum, hE⟩ := kaluza a ha hanti hlc
  have h2 : PowerSeries.mk l * PowerSeries.mk a = 1 := by
    ext k
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.coeff_one]
    simpa using hE k
  have hinv : ∀ (u v : ℕ → ℝ), (∀ n, v n = ∑ i ∈ range (n+1), a (n-i) * u i) →
      ∀ n, u n = ∑ i ∈ range (n+1), l i * v (n-i) := by
    intro u v huv n
    have h1 : PowerSeries.mk v = PowerSeries.mk a * PowerSeries.mk u := by
      ext k
      rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [huv k, mul_comm]
    have h3 : PowerSeries.mk u = PowerSeries.mk l * PowerSeries.mk v := by
      rw [h1, ← mul_assoc, h2, one_mul]
    have h4 := congrArg (PowerSeries.coeff n) h3
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h4
    simpa using h4
  have hrev : ∀ (u v : ℕ → ℝ), (∀ n, u n = ∑ i ∈ range (n+1), l i * v (n-i)) →
      ∀ n, v n = ∑ i ∈ range (n+1), a (n-i) * u i := by
    intro u v huv n
    have h1 : PowerSeries.mk u = PowerSeries.mk l * PowerSeries.mk v := by
      ext k
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [huv k]
    have h3 : PowerSeries.mk v = PowerSeries.mk u * PowerSeries.mk a := by
      rw [h1, mul_right_comm, h2, one_mul]
    have h4 := congrArg (PowerSeries.coeff n) h3
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h4
    simpa [mul_comm] using h4
  have hξ := hinv ξ x hx
  rw [hrev (fun n => ∑ i ∈ range (n+1), l i * φ (x (n-i))) (fun n => φ (x n)) (fun _ => rfl) n]
  apply sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left _ (ha _).le
  rw [hξ k]
  have hx0 : φ (x k) - ψ (x k) * x k ≤ 0 := by
    have := hφ (x k) 0
    rw [hφ0] at this
    linarith
  have h5 : ∑ i ∈ range (k+1), l i * φ (x (k-i))
      ≤ ∑ i ∈ range (k+1), l i * (φ (x k) + ψ (x k) * (x (k-i) - x k)) := by
    apply sum_le_sum
    intro i _
    rcases i with _ | j
    · simp
    · exact mul_le_mul_of_nonpos_left (hφ _ _) (hneg j)
  have h6 : ∑ i ∈ range (k+1), l i * (φ (x k) + ψ (x k) * (x (k-i) - x k))
      = (∑ i ∈ range (k+1), l i) * (φ (x k) - ψ (x k) * x k)
        + ψ (x k) * ∑ i ∈ range (k+1), l i * x (k-i) := by
    rw [sum_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h7 := mul_nonpos_of_nonneg_of_nonpos (hsum k) hx0
  linarith

/-! ### The Huber function -/

noncomputable def psi (h x : ℝ) : ℝ := max (-1) (min 1 (x/h))
noncomputable def phi (h x : ℝ) : ℝ := psi h x * x - h * (psi h x)^2 / 2

lemma psi_abs (h x : ℝ) : |psi h x| ≤ 1 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma psi_cont (h : ℝ) : Continuous (psi h) := by unfold psi; fun_prop

lemma phi_max {h : ℝ} (hh : 0 < h) (y p : ℝ) (hp : |p| ≤ 1) : p * y - h*p^2/2 ≤ phi h y := by
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  unfold phi psi
  rcases le_total (y/h) 1 with h1 | h1
  · rcases le_total (-1) (y/h) with h2 | h2
    · rw [min_eq_right h1, max_eq_right h2]
      have e : y = h * (y/h) := by field_simp
      set z := y/h
      rw [e]
      nlinarith [mul_nonneg hh.le (sq_nonneg (z-p))]
    · rw [min_eq_right h1, max_eq_left h2]
      rw [div_le_iff₀ hh] at h2
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + p) (by linarith : 0 ≤ -y - h),
        mul_nonneg hh.le (sq_nonneg (1+p))]
  · rw [min_eq_left h1, max_eq_right (by norm_num)]
    rw [le_div_iff₀ hh] at h1
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - p) (by linarith : 0 ≤ y - h),
      mul_nonneg hh.le (sq_nonneg (1-p))]

lemma phi_convex {h : ℝ} (hh : 0 < h) (x y : ℝ) : phi h x + psi h x * (y - x) ≤ phi h y := by
  have := phi_max hh y (psi h x) (psi_abs h x)
  unfold phi at this ⊢
  linarith

lemma phi_ge {h : ℝ} (hh : 0 < h) (x : ℝ) : |x| - h ≤ phi h x := by
  rcases abs_cases x with ⟨e, -⟩ | ⟨e, -⟩
  · have := phi_max hh x 1 (by norm_num)
    rw [e]; linarith
  · have := phi_max hh x (-1) (by norm_num)
    rw [e]; linarith

lemma phi_zero (h : ℝ) : phi h 0 = 0 := by simp [phi, psi]

lemma psi_lip {h : ℝ} (hh : 0 < h) (x y : ℝ) : |psi h x - psi h y| ≤ |x - y| / h := by
  unfold psi
  calc _ ≤ |min 1 (x/h) - min 1 (y/h)| := abs_max_sub_max_le_abs _ _ _ |> fun h => by
        simpa [max_comm] using h
    _ ≤ |x/h - y/h| := by simpa [min_comm] using abs_min_sub_min_le_max (x/h) 1 (y/h) 1
    _ = _ := by rw [← sub_div, abs_div, abs_of_pos hh]

lemma psi_far {h : ℝ} (hh : 0 < h) (x y : ℝ) (hy : h + |x-y| < |y|) : psi h x = psi h y := by
  have h1 := abs_le.1 (le_refl |x-y|)
  unfold psi
  rcases abs_cases y with ⟨e, -⟩ | ⟨e, -⟩
  · rw [e] at hy
    have a1 : 1 ≤ x/h := by rw [le_div_iff₀ hh]; linarith [h1.1]
    have a2 : 1 ≤ y/h := by rw [le_div_iff₀ hh]; linarith [abs_nonneg (x-y)]
    rw [min_eq_left a1, min_eq_left a2]
  · rw [e] at hy
    have a1 : x/h ≤ -1 := by rw [div_le_iff₀ hh]; linarith [h1.2]
    have a2 : y/h ≤ -1 := by rw [div_le_iff₀ hh]; linarith [abs_nonneg (x-y)]
    rw [max_eq_left ((min_le_right _ _).trans a1), max_eq_left ((min_le_right _ _).trans a2)]


/-! ### Conclusion -/

noncomputable def RemR (h : Core P 𝓕 B α ν D H) (τ : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ range (n+1), (((n:ℝ)-i+1)*τ)^(-α) * τ *
    (Aev h τ i).indicator (fun ω => (|xi h τ i ω|/τ)^2) ω

lemma cf_nonneg (τ : ℝ≥0) {n i : ℕ} (hi : i ∈ range (n+1)) :
    0 ≤ (((n:ℝ)-i+1)*τ)^(-α) := by
  have : (i:ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hi)
  have := τ.2
  exact Real.rpow_nonneg (mul_nonneg (by linarith) τ.2) _

lemma Rem_eq (h : Core P 𝓕 B α ν D H) (τ : ℝ≥0) (n : ℕ) (ω : Ω) :
    Rem h τ n ω = ENNReal.ofReal (RemR h τ n ω) := by
  unfold Rem RemR
  have hnn : ∀ i, 0 ≤ (Aev h τ i).indicator (fun ω => (|xi h τ i ω|/(τ:ℝ))^2) ω := fun i =>
    Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  rw [ENNReal.ofReal_sum_of_nonneg]
  · refine sum_congr rfl fun i hi => ?_
    have hc : 0 ≤ (((n:ℝ)-i+1)*τ)^(-α) * (τ:ℝ) :=
      mul_nonneg (cf_nonneg (α := α) τ hi) τ.coe_nonneg
    rw [ENNReal.ofReal_mul hc]
    congr 1
    simp only [Set.indicator]; split_ifs <;> simp
  · intro i hi
    exact mul_nonneg (mul_nonneg (cf_nonneg (α := α) τ hi) τ.2) (hnn i)

noncomputable def Ups (h : Core P 𝓕 B α ν D H) (τ : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ range (n+1), (((n:ℝ)-i+1)*τ)^(-α) *
    (psi ((τ:ℝ)^(1-α)) (ys h τ i ω) * xi h τ i ω)

/-- Pathwise convexity inequality for the discrete approximation. -/
lemma path_ineq (h : Core P 𝓕 B α ν D H) {τ : ℝ≥0} (hτ : 0 < τ) (n : ℕ) (ω : Ω) :
    |ys h τ n ω + (τ:ℝ)^(-α) * xi h τ n ω| - (τ:ℝ)^(1-α) ≤ Ups h τ n ω + RemR h τ n ω := by
  have hτ' : (0:ℝ) < τ := by exact_mod_cast hτ
  have ha0 := h.a0
  set hh := (τ:ℝ)^(1-α) with hhd
  have hh0 : 0 < hh := by positivity
  let a : ℕ → ℝ := fun j => (((j:ℝ)+1)*τ)^(-α)
  have hacast : ∀ {k i : ℕ}, i ≤ k → a (k-i) = (((k:ℝ)-i+1)*τ)^(-α) := by
    intro k i hik; simp only [a]; rw [Nat.cast_sub hik]
  let x : ℕ → ℝ := fun k => ys h τ k ω + (τ:ℝ)^(-α) * xi h τ k ω
  have hx : ∀ k, x k = ∑ i ∈ range (k+1), a (k-i) * xi h τ i ω := by
    intro k
    rw [sum_range_succ]
    simp only [x, ys]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      rw [hacast (mem_range.1 hi).le]
    · simp [a]
  have hv := volterra_convex a (fun j => by positivity)
    (fun i j hij => by
      simp only [a]
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
      gcongr)
    (fun j => by
      simp only [a]
      rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), mul_comm (-α), Real.rpow_mul (by positivity),
        Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
      push_cast
      nlinarith [mul_pos hτ' hτ'])
    (phi hh) (psi hh) (phi_convex hh0) (phi_zero hh) (fun i => xi h τ i ω) x hx n
  refine (phi_ge hh0 _).trans (hv.trans ?_)
  unfold Ups RemR
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
  rw [hacast hin]
  have hc := cf_nonneg (α := α) τ hi
  set cc := (((n:ℝ)-i+1)*τ)^(-α)
  rw [mul_assoc cc, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hc
  set ξ := xi h τ i ω with hξ
  have hxy : x i - ys h τ i ω = (τ:ℝ)^(-α) * ξ := by simp [x, hξ]
  have hsc : (τ:ℝ)^(-α) = hh / τ := by
    rw [hhd, Real.rpow_sub hτ', Real.rpow_one, Real.rpow_neg hτ'.le]; field_simp
  have habs : |x i - ys h τ i ω| = hh * (|ξ|/τ) := by
    rw [hxy, abs_mul, abs_of_pos (by positivity), hsc]; ring
  by_cases hA : ω ∈ Aev h τ i
  · rw [Set.indicator_of_mem hA]
    have h1 := psi_lip hh0 (x i) (ys h τ i ω)
    rw [habs, mul_div_cancel_left₀ _ hh0.ne'] at h1
    have h2 : (psi hh (x i) - psi hh (ys h τ i ω)) * ξ ≤ |ξ|/τ * |ξ| := by
      calc _ ≤ |(psi hh (x i) - psi hh (ys h τ i ω)) * ξ| := le_abs_self _
        _ = |psi hh (x i) - psi hh (ys h τ i ω)| * |ξ| := abs_mul _ _
        _ ≤ _ := by gcongr
    have h3 : (τ:ℝ) * (|ξ|/τ)^2 = |ξ|/τ * |ξ| := by field_simp
    rw [h3]; linarith
  · rw [Set.indicator_of_notMem hA, mul_zero, add_zero]
    have h1 : hh * (1 + |ξ|/τ) < |ys h τ i ω| := not_le.1 hA
    rw [psi_far hh0 (x i) (ys h τ i ω) (by rw [habs]; linarith)]

noncomputable def GU (h : Core P 𝓕 B α ν D H) (τ : ℝ≥0) (n : ℕ) (s : ℝ) (ω : Ω) : ℝ :=
  ∑ i ∈ range (n+1), (((n:ℝ)-i+1)*τ)^(-α) *
    (psi ((τ:ℝ)^(1-α)) (ys h τ i ω) * stepG H (i*τ) ((i+1)*τ) s ω)

lemma Ups_ito (h : Core P 𝓕 B α ν D H) (τ : ℝ≥0) (n : ℕ) :
    IsItoIntegral P 𝓕 B (GU h τ n) (Ups h τ n) :=
  ito_sum (P := P) (𝓕 := 𝓕) (B := B)
    (G := fun i s ω => (((n:ℝ)-i+1)*τ)^(-α) *
      (psi ((τ:ℝ)^(1-α)) (ys h τ i ω) * stepG H (i*τ) ((i+1)*τ) s ω))
    (I := fun i ω => (((n:ℝ)-i+1)*τ)^(-α) * (psi ((τ:ℝ)^(1-α)) (ys h τ i ω) * xi h τ i ω)) (n+1)
    (fun i _ ω => ((stepG_meas' h _ _ ω).const_mul _).const_mul _)
    (fun i _ => ito_smul _ (xi_ito h τ i (fun ω => psi ((τ:ℝ)^(1-α)) (ys h τ i ω))
      ((psi_cont _).measurable.comp (ys_ad h τ i))))

lemma GU_meas (h : Core P 𝓕 B α ν D H) (τ : ℝ≥0) (n : ℕ) (ω : Ω) :
    Measurable fun s => GU h τ n s ω := by
  unfold GU
  exact Finset.measurable_sum _ fun i _ => ((stepG_meas' h _ _ ω).const_mul _).const_mul _

lemma Ups_meas (h : Core P 𝓕 B α ν D H) (τ : ℝ≥0) (n : ℕ) : Measurable (Ups h τ n) := by
  unfold Ups
  exact Finset.measurable_sum _ fun i _ => measurable_const.mul
    (((psi_cont _).measurable.comp (ys_meas h τ i)).mul (xi_meas h τ i))

lemma GU_qv (h : Core P 𝓕 B α ν D H) {τ : ℝ≥0} (hτ : 0 < τ) (n : ℕ) {t : ℝ≥0}
    (ht : ((n:ℝ)+1)*τ = t) (ω : Ω) :
    qv (GU h τ n) ω ≤ qv (fun s ω => ((Set.Ioo (0 : ℝ) t).indicator
      (fun s => ((t:ℝ) - s) ^ (-α)) s - kap α t 0 s) * H s.toNNReal ω) ω := by
  have hτ' : (0:ℝ) < τ := by exact_mod_cast hτ
  unfold qv
  refine lintegral_mono_ae ?_
  have hne : ∀ᵐ s ∂(volume.restrict (Set.Ioi (0:ℝ))), s ≠ (t:ℝ) :=
    ae_restrict_of_ae (Measure.ae_ne volume (t:ℝ))
  filter_upwards [hne, ae_restrict_mem measurableSet_Ioi] with s hst hs0
  have hkap : kap α t 0 s = 0 := by simp [kap]
  rw [hkap, sub_zero]
  refine ENNReal.ofReal_le_ofReal ?_
  have hmemi : ∀ i : ℕ, stepG H (i*τ) ((i+1)*τ) s ω
      = (Set.Ioc ((i:ℝ)*τ) (((i:ℝ)+1)*τ)).indicator (fun s => H s.toNNReal ω) s := by
    intro i; simp only [stepG, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
  by_cases hs : s < t
  · obtain ⟨i, hi, h1, h2⟩ := step_idx hτ (n+1) (s := s)
      (by push_cast; rw [ht]; exact ⟨hs0, hs.le⟩)
    have hin : (i:ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 hi
    have e1 : GU h τ n s ω = (((n:ℝ)-i+1)*τ)^(-α) *
        (psi ((τ:ℝ)^(1-α)) (ys h τ i ω) * H s.toNNReal ω) := by
      unfold GU
      rw [sum_eq_single_of_mem i (mem_range.2 hi), hmemi, Set.indicator_of_mem h1]
      intro j _ hj
      rw [hmemi, Set.indicator_of_notMem (h2 j hj), mul_zero, mul_zero]
    rw [e1, Set.indicator_of_mem (show s ∈ Set.Ioo (0:ℝ) t from ⟨hs0, hs⟩), ← sq_abs,
      ← sq_abs (((t:ℝ)-s)^(-α) * _)]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have hts : 0 < (t:ℝ) - s := by linarith
    have hc : (((n:ℝ)-i+1)*τ)^(-α) ≤ ((t:ℝ)-s)^(-α) := by
      refine Real.rpow_le_rpow_of_nonpos hts ?_ (by linarith [h.a0])
      rw [← ht]; nlinarith [h1.1]
    have hc0 : 0 ≤ (((n:ℝ)-i+1)*τ)^(-α) := cf_nonneg τ (mem_range.2 hi)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_nonneg (Real.rpow_nonneg hts.le (-α))]
    calc _ ≤ ((t:ℝ)-s)^(-α) * (1 * |H s.toNNReal ω|) := by
          gcongr; exact psi_abs _ _
      _ = _ := by rw [one_mul]
  · have hts : (t:ℝ) < s := lt_of_le_of_ne (not_lt.1 hs) (Ne.symm hst)
    have e1 : GU h τ n s ω = 0 := by
      unfold GU
      refine sum_eq_zero fun i hi => ?_
      have hin : (i:ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hi)
      rw [hmemi, Set.indicator_of_notMem, mul_zero, mul_zero]
      intro hc
      have := hc.2
      rw [← ht] at hts
      nlinarith
    rw [e1, zero_pow two_ne_zero]; exact sq_nonneg _

/-- Exponential inequality for `|D_t|` obtained in the limit. -/
lemma limit_exp (h : Core P 𝓕 B α ν D H) {N : ℕ} {θ e b : ℝ} (p : Par α N θ e b) {C : ℝ}
    (hC : 0 < C) (hCk : ∀ w : ℝ, 1 ≤ w →
      ∫⁻ u in Set.Ioi (1:ℝ), ENNReal.ofReal ((kk α w u^2*u^(1+α))^e)
        ≤ ENNReal.ofReal (C * w^(1+(1-α)*e))) {t : ℝ≥0} (ht : 0 < t) {Λ : ℝ} (hΛ : 0 < Λ)
    {x : ℝ} (hx : 0 < x) :
    ∫⁻ ω in Sev α D N b t 0 Λ, ENNReal.ofReal
      (Real.exp (x * |D t ω| - x^2 * (wr α ν C θ e t Λ 1)^2)) ∂P ≤ 1 := by
  have hprob := h.setup.prob
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  set S := Sev α D N b t 0 Λ with hS
  have hSm : MeasurableSet S := Sev_meas h N b t 0 Λ
  set W := wr α ν C θ e t Λ 1 with hW
  let τ : ℕ → ℝ≥0 := fun n => t / (n+1)
  have hτ : ∀ n, 0 < τ n := fun n => by simp only [τ]; positivity
  have hτc : ∀ n, (τ n : ℝ) = t / ((n:ℝ)+1) := fun n => by simp [τ]
  have hk : ∀ n : ℕ, ((n:ℝ)+1) * τ n = t := fun n => by rw [hτc]; field_simp
  have hτ0 : Tendsto (fun n => (τ n : ℝ)) atTop (𝓝 0) := by
    simp_rw [hτc]
    exact (tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat (t:ℝ)) |>.congr
      fun n => by push_cast; rfl
  have hk1 : ∀ n : ℕ, (n:ℝ) * τ n < t := fun n => by
    have : (0:ℝ) < τ n := by exact_mod_cast hτ n
    rw [← hk n]; linarith
  have c1 := fun ε hε => ys_conv h hτ hτ0 ht (fun n => n) hk1 (fun n => (hk n).ge) (ε := ε) hε
  have c2 := fun ε hε => last_conv h hτ hτ0 (fun n => n) hk (ε := ε) hε
  have c3 := Rem_conv h hτ hτ0 ht hk
  have hev : ∀ j : ℕ, ∀ᶠ n in atTop,
      P {ω | (1/2:ℝ)^j ≤ |D t ω - ys h (τ n) n ω|} ≤ ENNReal.ofReal ((1/2)^j) ∧
      P {ω | (1/2:ℝ)^j ≤ |(τ n:ℝ)^(-α) * xi h (τ n) n ω|} ≤ ENNReal.ofReal ((1/2)^j) ∧
      P {ω | ENNReal.ofReal ((1/2)^j) ≤ Rem h (τ n) n ω} ≤ ENNReal.ofReal ((1/2)^j) := by
    intro j
    have hj : (0:ℝ) < (1/2)^j := by positivity
    have hj' : 0 < ENNReal.ofReal ((1/2:ℝ)^j) := ENNReal.ofReal_pos.2 hj
    have c4 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ((1/2:ℝ)^j)⁻¹) c3
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at c4
    filter_upwards [ENNReal.tendsto_nhds_zero.1 (c1 _ hj) _ hj',
      ENNReal.tendsto_nhds_zero.1 (c2 _ hj) _ hj', ENNReal.tendsto_nhds_zero.1 c4 _ hj']
      with n n1 n2 n3
    refine ⟨n1, n2, ?_⟩
    refine (markov (measurableSet_le measurable_const (Rem_meas h (τ n) n)) hj
      (f := Rem h (τ n) n) fun ω hω => hω).trans (le_trans ?_ n3)
    exact mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
  obtain ⟨ns, hns, hP⟩ := extraction_forall_of_eventually hev
  have hs : ∑' n : ℕ, ENNReal.ofReal ((1/2 : ℝ)^n) ≠ ⊤ :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).tsum_ofReal_ne_top
  have a1 := ae_eventually_notMem (ne_top_of_le_ne_top hs (ENNReal.tsum_le_tsum fun j => (hP j).1))
  have a2 := ae_eventually_notMem
    (ne_top_of_le_ne_top hs (ENNReal.tsum_le_tsum fun j => (hP j).2.1))
  have a3 := ae_eventually_notMem
    (ne_top_of_le_ne_top hs (ENNReal.tsum_le_tsum fun j => (hP j).2.2))
  let f : ℕ → Ω → ℝ≥0∞ := fun j ω =>
    ENNReal.ofReal (Real.exp (x * Ups h (τ (ns j)) (ns j) ω - x^2 * W^2))
  have hfm : ∀ j, Measurable (f j) := fun j => ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp (((Ups_meas h _ _).const_mul x).sub_const _))
  have hfi : ∀ j, ∫⁻ ω in S, f j ω ∂P ≤ 1 := by
    intro j
    refine ito_exp h.setup (fun ω => (GU_meas h (τ (ns j)) (ns j) ω).const_mul x)
      (ito_smul x (Ups_ito h (τ (ns j)) (ns j))) hSm (fun _ => x^2 * W^2)
      (fun _ _ => by positivity) ?_
    intro ω hω
    have h1 := (GU_qv h (hτ (ns j)) (ns j) (hk (ns j)) ω).trans
      (qv_diff h p hC hCk ht 0 hΛ hω t (by simp))
    have e1 : (((((0:ℕ):ℝ)+1)*(t:ℝ)-t)/t+1) = 1 := by simp
    rw [e1] at h1
    have e2 : qv (fun s ω => x * GU h (τ (ns j)) (ns j) s ω) ω
        = ENNReal.ofReal (x^2) * qv (GU h (τ (ns j)) (ns j)) ω := by
      unfold qv
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun s => ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_pow]
    rw [e2, ENNReal.ofReal_mul (sq_nonneg _)]
    gcongr
  have key : ∀ᵐ ω ∂(P.restrict S), ENNReal.ofReal (Real.exp (x * |D t ω| - x^2 * W^2))
      ≤ liminf (fun j => f j ω) atTop := by
    refine ae_restrict_of_ae ?_
    filter_upwards [a1, a2, a3] with ω w1 w2 w3
    have hpow : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hhl : Tendsto (fun j => (τ (ns j) : ℝ)^(1-α)) atTop (𝓝 0) := by
      have ha : 0 < 1 - α := by linarith [h.a1]
      have := (hτ0.comp hns.tendsto_atTop).rpow_const (p := 1-α) (Or.inr ha.le)
      rwa [Real.zero_rpow ha.ne'] at this
    have hlim : Tendsto (fun j : ℕ => ENNReal.ofReal (Real.exp (x * (|D t ω|
        - (3*(1/2)^j + (τ (ns j) : ℝ)^(1-α))) - x^2 * W^2)))
        atTop (𝓝 (ENNReal.ofReal (Real.exp (x * |D t ω| - x^2 * W^2)))) := by
      refine (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ?_)
      have h1 := (((hpow.const_mul 3).add hhl).const_sub (|D t ω|)).const_mul x
      simpa using h1.sub_const (x^2 * W^2)
    rw [← hlim.liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards [w1, w2, w3] with j j1 j2 j3
    have k1 : |D t ω - ys h (τ (ns j)) (ns j) ω| < (1/2)^j := not_le.1 j1
    have k2 : |(τ (ns j):ℝ)^(-α) * xi h (τ (ns j)) (ns j) ω| < (1/2)^j := not_le.1 j2
    have k3 : Rem h (τ (ns j)) (ns j) ω < ENNReal.ofReal ((1/2)^j) := not_le.1 j3
    rw [Rem_eq, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at k3
    have k4 := path_ineq h (hτ (ns j)) (ns j) ω
    have k5 : |D t ω| ≤ |D t ω - ys h (τ (ns j)) (ns j) ω|
        + |ys h (τ (ns j)) (ns j) ω + (τ (ns j):ℝ)^(-α) * xi h (τ (ns j)) (ns j) ω|
        + |(τ (ns j):ℝ)^(-α) * xi h (τ (ns j)) (ns j) ω| := by
      have e1 : D t ω = (D t ω - ys h (τ (ns j)) (ns j) ω)
        + (ys h (τ (ns j)) (ns j) ω + (τ (ns j):ℝ)^(-α) * xi h (τ (ns j)) (ns j) ω)
        - ((τ (ns j):ℝ)^(-α) * xi h (τ (ns j)) (ns j) ω) := by ring
      calc |D t ω| = _ := by rw [← e1]
        _ ≤ _ := (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    gcongr
    linarith
  calc _ ≤ ∫⁻ ω in S, liminf (fun j => f j ω) atTop ∂P := lintegral_mono_ae key
    _ ≤ liminf (fun j => ∫⁻ ω in S, f j ω ∂P) atTop := lintegral_liminf_le hfm
    _ ≤ liminf (fun _ : ℕ => (1:ℝ≥0∞)) atTop := liminf_le_liminf (Eventually.of_forall hfi)
    _ = 1 := by simp

lemma core_zero (h : Core P 𝓕 B α ν D H) {t : ℝ≥0} (ht : 0 < t) : ∀ᵐ ω ∂P, D t ω = 0 := by
  have hprob := h.setup.prob
  have hν := h.n0
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  obtain ⟨N, θ, e, b, p⟩ := par_exists h.a0 h.a1
  obtain ⟨C, hC, hCk⟩ := kk_int h.a0 h.a1 p.e1 p.e2
  have hb : 0 ≤ b := by
    have := p.bt; have := p.t0; have := h.a0
    by_contra hc
    push Not at hc
    nlinarith
  obtain ⟨K, hK, hKe⟩ := tail_P h p hb
  have hr := rh_bounds h.a0 h.a1
  have hxc := xc_bounds h.a0 h.a1
  let S : ℕ → Set Ω := fun i => Sev α D N b t 0 (2^i)
  have hSm : ∀ i, MeasurableSet (S i) := fun i => Sev_meas h N b t 0 _
  have hA : Aev h t 0 = Set.univ := by
    ext ω
    simp only [Aev, ys, range_zero, sum_empty, abs_zero, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    positivity
  have hPS : ∀ i, P (S i)ᶜ ≤ ENNReal.ofReal (K * ((rh α)^8)^i) := by
    intro i
    have := hKe t ht 0 i
    rwa [hA, Set.inter_univ] at this
  set c0 := (ν * (t:ℝ)^(1-α) * (C+1)^(1/2:ℝ))^2 with hc0
  have hc0p : 0 < c0 := by positivity
  have hDm := D_meas h t
  -- quantitative bound
  have hbd : ∀ i : ℕ, c0 * ((rh α)^4)^i ≤ 1 → ∫⁻ ω in S i, ENNReal.ofReal |D t ω| ∂P
      ≤ ENNReal.ofReal (2 * c0 * ((rh α)^2)^i + K * ((rh α)^4)^i) := by
    intro i hi
    have hrp := hr.1
    have h2i : (0:ℝ) < 2^i := by positivity
    set x := ((rh α)^4)^i with hx
    have hx0 : 0 < x := by positivity
    have hx1 : x ≤ 1 := pow_le_one₀ (by positivity) (pow_le_one₀ hrp.le hr.2.le)
    set r2 := ((rh α)^2)^i with hr2
    have hr20 : 0 < r2 := by positivity
    have hr21 : r2 ≤ 1 := pow_le_one₀ (by positivity) (pow_le_one₀ hrp.le hr.2.le)
    have hl := limit_exp h p hC hCk ht h2i hx0
    set W := wr α ν C θ e t (2^i) 1 with hW
    have hW2 : W^2 = c0 * ((2:ℝ)^i)^θ := by
      rw [hW]; unfold wr
      rw [Real.one_rpow, mul_one, mul_pow, half_sq h2i.le]
    have hxW : x * ((2:ℝ)^i)^θ ≤ r2 := by
      rw [hx, hr2, rh_pow, rh_pow, ← Real.rpow_add h2i]
      refine Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) ?_
      have := p.t8
      push_cast; linarith
    set y := x^2 * W^2 with hy
    have hy0 : 0 ≤ y := by positivity
    have hyx : y ≤ x * (c0 * r2) := by
      rw [hy, hW2]
      calc _ = x * (c0 * (x * ((2:ℝ)^i)^θ)) := by ring
        _ ≤ _ := by gcongr
    have hy1 : y ≤ 1 := by
      calc y ≤ x * (c0 * r2) := hyx
        _ ≤ x * (c0 * 1) := by gcongr
        _ = c0 * x := by ring
        _ ≤ 1 := hi
    have hexp : Real.exp y ≤ 1 + 2*y := by
      have := Real.abs_exp_sub_one_le (x := y) (by rw [abs_of_nonneg hy0]; exact hy1)
      rw [abs_of_nonneg hy0] at this
      linarith [le_abs_self (Real.exp y - 1)]
    set J := ∫⁻ ω in S i, ENNReal.ofReal |D t ω| ∂P with hJ
    have h1 : P (S i) + ENNReal.ofReal x * J ≤ ENNReal.ofReal (Real.exp y) := by
      calc _ = ∫⁻ ω in S i, (1 + ENNReal.ofReal x * ENNReal.ofReal |D t ω|) ∂P := by
            rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ∫⁻ ω in S i, ENNReal.ofReal (Real.exp y) *
              ENNReal.ofReal (Real.exp (x * |D t ω| - y)) ∂P := by
            refine lintegral_mono fun ω => ?_
            rw [← ENNReal.ofReal_mul hx0.le, ← ENNReal.ofReal_one,
              ← ENNReal.ofReal_add zero_le_one (by positivity),
              ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            refine ENNReal.ofReal_le_ofReal ?_
            have := Real.add_one_le_exp (x * |D t ω|)
            have e1 : y + (x * |D t ω| - y) = x * |D t ω| := by ring
            rw [e1]; linarith
        _ ≤ ENNReal.ofReal (Real.exp y) * 1 := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            gcongr
        _ = _ := mul_one _
    have h2 : 1 + ENNReal.ofReal x * J ≤ 1 + ENNReal.ofReal (2*y + K * x^2) := by
      have h3 : (1:ℝ≥0∞) = P (S i) + P (S i)ᶜ := by
        rw [measure_add_measure_compl (hSm i), measure_univ]
      have h4 : ((rh α)^8)^i = x^2 := by
        rw [hx, ← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
      calc 1 + ENNReal.ofReal x * J = (P (S i) + ENNReal.ofReal x * J) + P (S i)ᶜ := by
            rw [h3]; ring
        _ ≤ ENNReal.ofReal (Real.exp y) + ENNReal.ofReal (K * x^2) := by
            gcongr
            rw [← h4]; exact hPS i
        _ ≤ ENNReal.ofReal (1 + 2*y) + ENNReal.ofReal (K * x^2) := by gcongr
        _ = _ := by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    have h5 := (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).1 h2
    calc J = ENNReal.ofReal x⁻¹ * (ENNReal.ofReal x * J) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hx0.ne']; simp
      _ ≤ ENNReal.ofReal x⁻¹ * ENNReal.ofReal (2*y + K * x^2) := by gcongr
      _ = ENNReal.ofReal (x⁻¹ * (2*y + K * x^2)) := (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [inv_mul_le_iff₀ hx0]
          nlinarith
  have hp2 : Tendsto (fun i : ℕ => ((rh α)^2)^i) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) (pow_lt_one₀ hr.1.le hr.2 (by norm_num))
  have hp4 : Tendsto (fun i : ℕ => ((rh α)^4)^i) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by have := hr.1; positivity)
      (pow_lt_one₀ hr.1.le hr.2 (by norm_num))
  have hbl : Tendsto (fun i : ℕ => ENNReal.ofReal (2 * c0 * ((rh α)^2)^i + K * ((rh α)^4)^i))
      atTop (𝓝 0) := by
    have h1 := (hp2.const_mul (2*c0)).add (hp4.const_mul K)
    rw [mul_zero, mul_zero, add_zero] at h1
    have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
    rw [ENNReal.ofReal_zero] at h2
    exact h2
  have hsmall : ∀ᶠ i : ℕ in atTop, c0 * ((rh α)^4)^i ≤ 1 := by
    have h1 := hp4.const_mul c0
    rw [mul_zero] at h1
    exact h1.eventually_le_const one_pos
  have hz : ∀ j, ∀ᵐ ω ∂P, ω ∈ S j → D t ω = 0 := by
    intro j
    have h0 : ∫⁻ ω in S j, ENNReal.ofReal |D t ω| ∂P = 0 := by
      refine le_antisymm (ge_of_tendsto hbl ?_) zero_le
      filter_upwards [hsmall, eventually_ge_atTop j] with i h1 h2
      refine (lintegral_mono_set ?_).trans (hbd i h1)
      intro ω hω
      refine le_trans (show _ ≤ _ from hω) (ENNReal.ofReal_le_ofReal ?_)
      exact pow_le_pow_right₀ one_le_two h2
    have hmm : Measurable fun ω => ENNReal.ofReal |D t ω| :=
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hDm)
    rw [lintegral_eq_zero_iff hmm] at h0
    have h1 := (ae_restrict_iff' (hSm j)).1 h0
    filter_upwards [h1] with ω hω hωj
    have h2 := hω hωj
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at h2
    exact abs_nonpos_iff.1 h2
  filter_upwards [ae_all_iff.2 hz] with ω hω
  have hfin := Wt_fin h N (T := (((0:ℕ):ℝ)+1)*t) hb ht' ω
  obtain ⟨n, hn⟩ := (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).eventually_ge_atTop
    (Wt α D N b t ((((0:ℕ):ℝ)+1)*t) ω).toReal |>.exists
  refine hω n ?_
  change Wt α D N b t ((((0:ℕ):ℝ)+1)*t) ω ≤ ENNReal.ofReal (2^n)
  rw [← ENNReal.ofReal_toReal hfin.ne]
  exact ENNReal.ofReal_le_ofReal hn

lemma holder_diff {ξ x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h0 : 0 ≤ ξ) (h1 : ξ ≤ 1) :
    |x^ξ - y^ξ| ≤ |x - y|^ξ := by
  wlog hxy : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]; exact this hy hx (le_of_not_ge hxy)
  have h2 := Real.rpow_add_le_add_rpow (sub_nonneg.2 hxy) hy h0 h1
  rw [sub_add_cancel] at h2
  rw [abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hy hxy h0)), abs_of_nonneg (sub_nonneg.2 hxy)]
  linarith

lemma core_of_solutions {b : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hν : 0 < ν)
    (hB : IsBrownianSetup P 𝓕 B) {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsSolution P 𝓕 B α b ν X) (hY : IsSolution P 𝓕 B α b ν Y) :
    Core P 𝓕 B α ν (fun t ω => X t ω - Y t ω)
      (fun t ω => ν * (X t ω ^ (xc α) - Y t ω ^ (xc α))) := by
  have hxc := xc_bounds hα.1 hα.2
  obtain ⟨JX, hJX, hXe⟩ := hX.eq
  obtain ⟨JY, hJY, hYe⟩ := hY.eq
  have hm : ∀ {Z : ℝ≥0 → Ω → ℝ} (_ : IsSolution P 𝓕 B α b ν Z) (t : ℝ≥0) (ω : Ω),
      Measurable fun s : ℝ => (Set.Ioo (0 : ℝ) t).indicator
        (fun s => ((t : ℝ) - s) ^ (-α) * Z s.toNNReal ω ^ (1 / (2 * (1 - α)))) s := by
    intro Z hZ t ω
    refine Measurable.indicator ?_ measurableSet_Ioo
    exact ((measurable_const.sub measurable_id).pow_const _).mul
      (((hZ.cont ω).measurable.comp measurable_real_toNNReal).pow_const _)
  refine ⟨hB, hα.1, hα.2, hν, fun ω => (hX.cont ω).sub (hY.cont ω),
    fun t => (hX.adapted t).sub (hY.adapted t), fun ω => ?_, fun t => ?_, fun t ω => ?_, fun t => ?_⟩
  · exact continuous_const.mul (((hX.cont ω).rpow_const fun _ => Or.inr hxc.1.le).sub
      ((hY.cont ω).rpow_const fun _ => Or.inr hxc.1.le))
  · exact measurable_const.mul (((hX.adapted t).pow_const _).sub ((hY.adapted t).pow_const _))
  · rw [abs_mul, abs_of_pos hν]
    gcongr
    exact holder_diff (hX.nonneg t ω) (hY.nonneg t ω) hxc.1.le hxc.2.le
  · have h1 := ito_smul ν (ito_add (hm hX t) (hJX t) (ito_smul (-1) (hJY t)))
    refine ito_congr_ae (I := fun ω => ν * (JX t ω + -1 * JY t ω)) ?_ ?_
    · filter_upwards [hXe, hYe] with ω w1 w2
      rw [w1 t, w2 t]; ring
    · convert h1 using 3 with s ω
      simp only [Set.indicator, xc]
      split_ifs <;> ring

lemma zero_time (h : Core P 𝓕 B α ν D H) : ∀ᵐ ω ∂P, ∀ t, D t ω = 0 := by
  have h1 : ∀ᵐ ω ∂P, ∀ q : ℕ × ℕ, D (TopologicalSpace.denseSeq ℝ≥0 q.1 + 1/((q.2:ℝ≥0)+1)) ω = 0 :=
    ae_all_iff.2 fun q => core_zero h (by positivity)
  filter_upwards [h1] with ω hω t
  have hcl : IsClosed {t | D t ω = 0} := isClosed_eq (h.Dc ω) continuous_const
  have h2 : ∀ n, D (TopologicalSpace.denseSeq ℝ≥0 n) ω = 0 := by
    intro n
    have hl : Tendsto (fun k : ℕ => TopologicalSpace.denseSeq ℝ≥0 n + 1/((k:ℝ≥0)+1)) atTop
        (𝓝 (TopologicalSpace.denseSeq ℝ≥0 n)) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).const_add
        (TopologicalSpace.denseSeq ℝ≥0 n)
    exact hcl.mem_of_tendsto hl (Eventually.of_forall fun k => hω (n, k))
  have h3 : closure (Set.range (TopologicalSpace.denseSeq ℝ≥0)) ⊆ {t | D t ω = 0} :=
    closure_minimal (by rintro _ ⟨n, rfl⟩; exact h2 n) hcl
  rw [(TopologicalSpace.denseRange_denseSeq ℝ≥0).closure_range] at h3
  exact h3 (Set.mem_univ t)

end RC

/-- Pathwise uniqueness at the critical exponent. -/
theorem OMA.solution : type_of% @OMA.S_finance_rough_cev_critical_uniqueness.main := by
  intro α b ν hα hb hν Ω m P 𝓕 B hB X Y hX hY
  filter_upwards [RC.zero_time (RC.core_of_solutions hα hν hB hX hY)] with ω hω t
  exact sub_eq_zero.1 (hω t)
