import OMAStatements.S_mo_262189

open Set Filter Metric Topology
open scoped Manifold ContDiff Topology Pointwise

-- Center a chart at the identity and estimate multiplication uniformly in its first argument.
private lemma mo262189_coordinates (n : ℕ) {G : Type} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) G] [LieGroup (𝓡 n) ∞ G] :
    ∃ (e : OpenPartialHomeomorph G (EuclideanSpace ℝ (Fin n))) (r : ℝ),
      1 ∈ e.source ∧ e 1 = 0 ∧ 0 < r ∧ closedBall 0 r ⊆ e.target ∧
      ∀ a b, ‖a‖ < r → ‖b‖ < r →
        e.symm a * e.symm b ∈ e.source ∧
        ‖e (e.symm a * e.symm b) - a - b‖ ≤ ‖b‖ / 8 := by
  let : ContinuousMul G := ⟨(contMDiff_mul (𝓡 n) ∞).continuous⟩
  let E := EuclideanSpace ℝ (Fin n)
  let c := chartAt E (1 : G)
  let z := c 1
  let e := c.trans (Homeomorph.subRight z).toOpenPartialHomeomorph
  have he : ∀ x : G, e x = c x - z := by intro x; rfl
  have hs : ∀ x : E, e.symm x = c.symm (x + z) := by intro x; rfl
  have hone : (1 : G) ∈ e.source := by
    change (1 : G) ∈ c.source ∩ c ⁻¹' Set.univ
    exact ⟨mem_chart_source E 1, mem_univ _⟩
  have hzero : e (1 : G) = 0 := by rw [he, sub_self]
  have h0 : (0 : E) ∈ e.target := hzero ▸ e.map_source hone
  have hinv : e.symm (0 : E) = (1 : G) := by rw [← hzero, e.left_inv hone]
  let F : E × E → E := fun p => e (e.symm p.1 * e.symm p.2)
  have hc : ContDiffAt ℝ ∞ (fun p : E × E => c (c.symm p.1 * c.symm p.2)) (z, z) := by
    have hh := (contMDiffAt_iff.mp
      ((contMDiff_mul (𝓡 n) ∞).contMDiffAt (x := ((1 : G), (1 : G))))).2
    have hr : Set.range (fun p : E × E => (p.1, p.2)) = Set.univ := Set.range_id
    change ContDiffWithinAt ℝ ∞
      (fun p : E × E => (chartAt E ((1 : G) * 1)) (c.symm p.1 * c.symm p.2))
      (Set.range (fun p : E × E => (p.1, p.2))) (z, z) at hh
    simpa only [mul_one, hr, contDiffWithinAt_univ] using hh
  have hshift : ContDiffAt ℝ ∞ (fun p : E × E => (p.1 + z, p.2 + z)) (0, 0) :=
    (contDiffAt_fst.add contDiffAt_const).prodMk (contDiffAt_snd.add contDiffAt_const)
  have hF : ContDiffAt ℝ ∞ F (0, 0) := by
    have hc' : ContDiffAt ℝ ∞ (fun p : E × E => c (c.symm p.1 * c.symm p.2))
        (((0 : E), (0 : E)).1 + z, ((0 : E), (0 : E)).2 + z) := by
      simpa only [zero_add] using hc
    have hh := hc'.comp (x := ((0 : E), (0 : E))) hshift
    simpa only [F, he, hs, Function.comp_apply] using hh.sub
      (contDiffAt_const (c := z))
  let D := fderiv ℝ F (0, 0)
  have hd : HasStrictFDerivAt F D (0, 0) :=
    hF.hasStrictFDerivAt (by simp)
  have hr_id : (fun b : E => F (0, b)) =ᶠ[𝓝 0] id := by
    filter_upwards [e.open_target.mem_nhds h0] with b hb
    simp only [F, hinv, one_mul, e.right_inv hb, id_eq]
  let L : E →L[ℝ] E × E := ContinuousLinearMap.inr ℝ E E
  have dcomp : HasFDerivAt (fun b : E => F (0, b)) (D ∘SL L) 0 :=
    hd.hasFDerivAt.comp (0 : E) L.hasFDerivAt
  have did : D ∘SL L = ContinuousLinearMap.id ℝ E :=
    (dcomp.congr_of_eventuallyEq hr_id.symm).unique (hasFDerivAt_id 0)
  have dvalue (b : E) : D (0, b) = b :=
    DFunLike.congr_fun did b
  have hpair : Tendsto (fun p : E × E => (p, (p.1, (0 : E)))) (𝓝 (0, 0))
      (𝓝 (((0 : E), (0 : E)), ((0 : E), (0 : E)))) :=
    (continuous_id.prodMk (continuous_fst.prodMk continuous_const)).continuousAt
  have hest := hpair.eventually (hd.isLittleO.def (show 0 < (1 / 8 : ℝ) by norm_num))
  have hsour : ∀ᶠ p : E × E in 𝓝 (0,0), e.symm p.1 * e.symm p.2 ∈ e.source := by
    have ht := e.symm.continuousAt h0
    have hfst : Tendsto (fun p : E × E => p.1) (𝓝 (0, 0)) (𝓝 0) :=
      continuous_fst.continuousAt
    have hsnd : Tendsto (fun p : E × E => p.2) (𝓝 (0, 0)) (𝓝 0) :=
      continuous_snd.continuousAt
    apply ((ht.tendsto.comp hfst).mul (ht.tendsto.comp hsnd)).eventually
    change e.source ∈ 𝓝 (e.symm (0 : E) * e.symm 0)
    rw [hinv, mul_one]
    exact e.open_source.mem_nhds hone
  have htarget : ∀ᶠ p : E × E in 𝓝 (0,0), p.1 ∈ e.target :=
    continuous_fst.continuousAt.tendsto.eventually (e.open_target.mem_nhds h0)
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hest.and (hsour.and htarget))
  refine ⟨e, R/2, hone, hzero, by positivity, ?_, ?_⟩
  · intro a ha
    have hap : (a, (0 : E)) ∈ ball ((0 : E), (0 : E)) R := by
      change dist (a, (0 : E)) (0 : E × E) < R
      simp only [dist_zero_right, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg a)]
      rw [mem_closedBall, dist_zero_right] at ha
      linarith
    exact (hball _ hap).2.2
  · intro a b ha hb
    have hap : (a, b) ∈ ball ((0 : E), (0 : E)) R := by
      change dist (a, b) (0 : E × E) < R
      simp only [dist_zero_right, Prod.norm_def, max_lt_iff]
      constructor <;> linarith
    obtain ⟨hh, hab, hat⟩ := hball (a,b) hap
    refine ⟨hab, ?_⟩
    change ‖F (a,b) - F (a,0) - D ((a,b) - (a,0))‖ ≤ _ at hh
    have ha' : F (a, 0) = a := by
      simp only [F, hinv, mul_one, e.right_inv hat]
    have hsub : (a,b) - (a,0) = (0,b) := by simp
    rw [ha', hsub, dvalue] at hh
    simpa only [F, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg b), div_eq_mul_inv,
      one_mul, mul_comm] using hh

-- Clopen subsets of a compact metric space are separated from their complements.
private lemma mo262189_chain_limit {E : Type*} [MetricSpace E] {K : Set E}
    (hK : IsCompact K) {o y : E} (ho : o ∈ K) (hy : y ∈ K)
    (p : ℕ → ℕ → E) (m : ℕ → ℕ) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hp₀ : ∀ i, p i 0 = o)
    (hp : ∀ᶠ i in atTop, (∀ j ≤ m i, p i j ∈ K) ∧
      (∀ j < m i, dist (p i j) (p i (j + 1)) ≤ δ i))
    (hlim : Tendsto (fun i => p i (m i)) atTop (𝓝 y)) :
    y ∈ connectedComponentIn K o := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  rw [connectedComponentIn_eq_image ho]
  refine ⟨⟨y,hy⟩, ?_, rfl⟩
  rw [connectedComponent_eq_iInter_isClopen, Set.mem_iInter]
  intro s
  let A : Set E := Subtype.val '' (s : Set K)
  let B : Set E := Subtype.val '' (s : Set K)ᶜ
  have ha : IsCompact A := s.property.1.isClosed.isCompact.image continuous_subtype_val
  have hb : IsCompact B := s.property.1.isOpen.isClosed_compl.isCompact.image continuous_subtype_val
  have hdis : Disjoint A B := Set.disjoint_image_of_injective Subtype.val_injective disjoint_compl_right
  have hoa : o ∈ A := ⟨⟨o, ho⟩, s.property.2, rfl⟩
  suffices hya : y ∈ A by
    rcases hya with ⟨⟨x, hx⟩, hxs, rfl⟩
    exact hxs
  have hab : ∀ x ∈ K, x ∈ A ∨ x ∈ B := by
    intro x hx
    by_cases h : (⟨x,hx⟩ : K) ∈ (s : Set K)
    · exact Or.inl ⟨⟨x,hx⟩,h,rfl⟩
    · exact Or.inr ⟨⟨x,hx⟩,h,rfl⟩
  by_contra hya
  have hyb := (hab y hy).resolve_left hya
  obtain ⟨w, hw, hmin⟩ := (ha.prod hb).exists_isMinOn
    (show (A ×ˢ B).Nonempty from ⟨(o,y), hoa, hyb⟩)
    (continuous_fst.dist continuous_snd).continuousOn
  have hpos : 0 < dist w.1 w.2 := dist_pos.mpr (by
    intro he
    exact Set.disjoint_left.mp hdis hw.1 (he ▸ hw.2))
  have hend : ∀ᶠ i in atTop, p i (m i) ∈ A := by
    filter_upwards [hp, hδ.eventually (gt_mem_nhds hpos)] with i hi hsmall
    have step : ∀ j ≤ m i, p i j ∈ A := by
      intro j
      induction j with
      | zero => intro _; simpa only [hp₀] using hoa
      | succ j ih =>
        intro hj
        have hj' : j < m i := by omega
        rcases hab _ (hi.1 _ hj) with h | h
        · exact h
        · have hd := hmin (show (p i j, p i (j + 1)) ∈ A ×ˢ B from
              ⟨ih (by omega), h⟩)
          exact False.elim ((not_lt_of_ge (hd.trans (hi.2 j hj'))) hsmall)
    exact step _ le_rfl
  exact hya (ha.isClosed.mem_of_tendsto hlim hend)

private lemma mo262189_compact_chart_inter {G E : Type*} [TopologicalSpace G]
    [PseudoMetricSpace E] [ProperSpace E] (e : OpenPartialHomeomorph G E)
    {o : E} {r : ℝ} (hr : closedBall o r ⊆ e.target) {S : Set G} (hS : IsClosed S) :
    IsCompact (closedBall o r ∩ e.symm ⁻¹' S) := by
  let B := closedBall o r
  let : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall o r)
  have hc : Continuous (fun x : B => e.symm (x : E)) :=
    continuousOn_iff_continuous_domRestrict.mp (e.symm.continuousOn.mono hr)
  have h := (hS.preimage hc).isCompact.image (f := Subtype.val) continuous_subtype_val
  convert h using 1
  ext x
  constructor
  · intro hx
    exact ⟨⟨x,hx.1⟩, hx.2, rfl⟩
  · rintro ⟨⟨x,hx⟩, hx', rfl⟩
    exact ⟨hx, hx'⟩

-- Bound the error accumulated by consecutive powers while they stay in the chart.
private lemma mo262189_power_chain {G E : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph G E) {r : ℝ} (hr : 0 < r)
    (h1 : (1 : G) ∈ e.source) (h0 : e 1 = 0)
    (hmul : ∀ a b, ‖a‖ < r → ‖b‖ < r →
      e.symm a * e.symm b ∈ e.source ∧
        ‖e (e.symm a * e.symm b) - a - b‖ ≤ ‖b‖ / 8)
    {b : E} (hb : ‖b‖ < r) (m : ℕ) (hm : (m : ℝ) * ‖b‖ ≤ r / 2) :
    let p : ℕ → E := fun j => e ((e.symm b) ^ j)
    (∀ j ≤ m, (e.symm b) ^ j ∈ e.source ∧ ‖p j‖ < r ∧
        ‖p j - (j : ℝ) • b‖ ≤ (j : ℝ) * (‖b‖ / 8)) ∧
    (∀ j < m, dist (p j) (p (j + 1)) ≤ 2 * ‖b‖) := by
  let p : ℕ → E := fun j => e ((e.symm b) ^ j)
  change (∀ j ≤ m, (e.symm b) ^ j ∈ e.source ∧ ‖p j‖ < r ∧
        ‖p j - (j : ℝ) • b‖ ≤ (j : ℝ) * (‖b‖ / 8)) ∧
      (∀ j < m, dist (p j) (p (j + 1)) ≤ 2 * ‖b‖)
  have hstep {j : ℕ} (hj : (e.symm b) ^ j ∈ e.source) (hn : ‖p j‖ < r) :
      (e.symm b) ^ (j + 1) ∈ e.source ∧ ‖p (j + 1) - p j - b‖ ≤ ‖b‖ / 8 := by
    have hh := hmul (p j) b hn hb
    simpa only [p, e.left_inv hj, ← pow_succ] using hh
  have hall : ∀ j ≤ m, (e.symm b) ^ j ∈ e.source ∧ ‖p j‖ < r ∧
        ‖p j - (j : ℝ) • b‖ ≤ (j : ℝ) * (‖b‖ / 8) := by
    intro j
    induction j with
    | zero => intro _; simpa [p, h0] using And.intro h1 hr
    | succ j ih =>
      intro hj
      obtain ⟨hsrc, hsmall, herr⟩ := ih (by omega)
      obtain ⟨hsrc', hstep'⟩ := hstep hsrc hsmall
      have hh : ‖p (j + 1) - ((j + 1 : ℕ) : ℝ) • b‖ ≤ ((j + 1 : ℕ) : ℝ) * (‖b‖ / 8) := by
        have heq : p (j + 1) - ((j + 1 : ℕ) : ℝ) • b =
            (p (j + 1) - p j - b) + (p j - (j : ℝ) • b) := by
          rw [Nat.cast_add_one, add_smul, one_smul]
          abel
        rw [heq, Nat.cast_add_one]
        exact (norm_add_le _ _).trans (by linarith)
      have hn := norm_le_insert' (p (j + 1)) (((j + 1 : ℕ) : ℝ) • b)
      have hsmul : ‖((j + 1 : ℕ) : ℝ) • b‖ = ((j + 1 : ℕ) : ℝ) * ‖b‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      rw [hsmul] at hn
      have hf := (mul_le_mul_of_nonneg_right (show ((j + 1 : ℕ) : ℝ) ≤ (m : ℝ) by exact_mod_cast hj)
        (norm_nonneg b)).trans hm
      exact ⟨hsrc', by linarith, hh⟩
  refine ⟨hall, ?_⟩
  intro j hj
  obtain ⟨hsrc, hsmall, _⟩ := hall j (by omega)
  have hh := (hstep hsrc hsmall).2
  rw [dist_comm, dist_eq_norm]
  have hn := norm_le_insert' (p (j + 1) - p j) b
  linarith [norm_nonneg b]

-- A limiting direction of small subgroup elements is approximated within the identity component.
private lemma mo262189_ray {G E : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (e : OpenPartialHomeomorph G E) {r : ℝ} (hr : 0 < r)
    (h1 : (1 : G) ∈ e.source) (h0 : e 1 = 0)
    (htarget : closedBall 0 r ⊆ e.target)
    (hmul : ∀ a b, ‖a‖ < r → ‖b‖ < r →
      e.symm a * e.symm b ∈ e.source ∧
        ‖e (e.symm a * e.symm b) - a - b‖ ≤ ‖b‖ / 8)
    (H : Subgroup G) (hH : IsClosed (H : Set G)) (b : ℕ → E) {v : E}
    (hb : Tendsto b atTop (𝓝 0)) (hv : ‖v‖ = 1)
    (hbH : ∀ᶠ i in atTop, e.symm (b i) ∈ H ∧ b i ≠ 0)
    (hdir : Tendsto (fun i => (‖b i‖)⁻¹ • b i) atTop (𝓝 v))
    {t : ℝ} (ht : 0 < t) (htr : t < r / 2) :
    ∃ y ∈ connectedComponentIn (closedBall 0 r ∩ e.symm ⁻¹' (H : Set G)) 0,
      ‖y - t • v‖ ≤ t / 4 := by
  let K := closedBall (0 : E) r ∩ e.symm ⁻¹' (H : Set G)
  have hK : IsCompact K := mo262189_compact_chart_inter e htarget hH
  have hzero : (0 : E) ∈ K := by
    refine ⟨mem_closedBall_self hr.le, ?_⟩
    change e.symm 0 ∈ H
    rw [← h0, e.left_inv h1]
    exact H.one_mem
  let m (i : ℕ) := ⌊t / ‖b i‖⌋₊
  let p (i j : ℕ) := e ((e.symm (b i)) ^ j)
  have hp0 (i : ℕ) : p i 0 = 0 := by simp [p, h0]
  have hbn : Tendsto (fun i => ‖b i‖) atTop (𝓝 0) := by simpa using hb.norm
  have hdir' : ∀ᶠ i in atTop, ‖(‖b i‖)⁻¹ • b i - v‖ < 1 / 16 :=
    (Metric.tendsto_nhds.mp hdir (1 / 16) (by norm_num)).mono fun _ hi => by
      simpa only [dist_eq_norm] using hi
  have hp : ∀ᶠ i in atTop, ((∀ j ≤ m i, p i j ∈ K) ∧
      (∀ j < m i, dist (p i j) (p i (j + 1)) ≤ 2 * ‖b i‖)) ∧
      p i (m i) ∈ closedBall (t • v) (t / 4) := by
    have hsmall : ∀ᶠ i in atTop, ‖b i‖ < t / 16 := hbn.eventually (gt_mem_nhds (show 0 < t / 16 by positivity))
    filter_upwards [hbH, hsmall, hdir'] with i hi hsmall hclose
    have hpos : 0 < ‖b i‖ := norm_pos_iff.mpr hi.2
    have hle : (m i : ℝ) * ‖b i‖ ≤ t := (le_div_iff₀ hpos).mp (Nat.floor_le (by positivity))
    have hgt : t < ((m i : ℝ) + 1) * ‖b i‖ :=
      (div_lt_iff₀ hpos).mp (Nat.lt_floor_add_one _)
    obtain ⟨hall, hstep⟩ := mo262189_power_chain e hr h1 h0 hmul
      (b := b i) (by linarith) (m i) (hle.trans htr.le)
    refine ⟨⟨?_, hstep⟩, ?_⟩
    · intro j hj
      refine ⟨by simpa only [mem_closedBall, dist_zero_right] using (hall j hj).2.1.le, ?_⟩
      change e.symm (e ((e.symm (b i)) ^ j)) ∈ H
      rw [e.left_inv (hall j hj).1]
      exact H.pow_mem hi.1 j
    · rcases hall (m i) le_rfl with ⟨_, _, happrox⟩
      let α := (m i : ℝ) * ‖b i‖
      have ha0 : 0 ≤ α := by dsimp [α]; positivity
      have hscale : α • ((‖b i‖)⁻¹ • b i) = (m i : ℝ) • b i := by
        rw [smul_smul]
        congr 1
        exact mul_assoc _ _ _ |>.trans (by rw [mul_inv_cancel₀ hpos.ne', mul_one])
      have hdirerr : ‖(m i : ℝ) • b i - α • v‖ ≤ t / 16 := by
        rw [← hscale, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha0]
        exact (mul_le_mul_of_nonneg_left hclose.le ha0).trans (by change α * (1 / 16) ≤ _; linarith)
      have hterr : ‖α • v - t • v‖ ≤ t / 16 := by
        rw [← sub_smul, norm_smul, hv, mul_one, Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr hle)]
        change -((m i : ℝ) * ‖b i‖ - t) ≤ t / 16
        linarith
      rw [mem_closedBall, dist_eq_norm]
      change ‖p i (m i) - t • v‖ ≤ t / 4
      have htot := dist_triangle (p i (m i)) (α • v) (t • v)
      have hpart := dist_triangle (p i (m i)) ((m i : ℝ) • b i) (α • v)
      simp only [dist_eq_norm] at htot hpart
      have happrox' : ‖p i (m i) - (m i : ℝ) • b i‖ ≤ t / 8 :=
        happrox.trans (by nlinarith only [hle])
      linarith
  obtain ⟨y, hy, φ, hφ, hlim⟩ := (hK.inter_right isClosed_closedBall).isSeqCompact.subseq_of_frequently_in
    (x := fun i => p i (m i))
    (hp.mono (fun i hi => ⟨hi.1.1 _ le_rfl, hi.2⟩)).frequently
  have hφt := hφ.tendsto_atTop
  have hδ : Tendsto (fun i => 2 * ‖b (φ i)‖) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
    simpa only [mul_zero, Function.comp_apply] using hc.mul (hbn.comp hφt)
  have hyc := mo262189_chain_limit hK hzero hy.1 (fun i j => p (φ i) j)
    (m ∘ φ) hδ (fun i => hp0 (φ i)) (hφt.eventually (hp.mono fun _ hi => hi.1)) hlim
  exact ⟨y, hyc, by simpa only [mem_closedBall, dist_eq_norm] using hy.2⟩

private lemma mo262189_open_component {G E : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (e : OpenPartialHomeomorph G E) {r : ℝ} (hr : 0 < r)
    (h1 : (1 : G) ∈ e.source) (h0 : e 1 = 0)
    (htarget : closedBall 0 r ⊆ e.target)
    (hmul : ∀ a b, ‖a‖ < r → ‖b‖ < r →
      e.symm a * e.symm b ∈ e.source ∧
        ‖e (e.symm a * e.symm b) - a - b‖ ≤ ‖b‖ / 8)
    (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    IsOpen (connectedComponent (1 : H)) := by
  let J₀ := Subgroup.connectedComponentOfOne H
  let J := J₀.map H.subtype
  have hJ : IsClosed (J : Set G) :=
    hH.isClosedMap_subtype_val _ (isClosed_connectedComponent (x := (1 : H)))
  have hJH : J ≤ H := by
    rintro x ⟨y, _, rfl⟩
    exact y.property
  have h0tar : (0 : E) ∈ e.target := h0 ▸ e.map_source h1
  have hg0 : e.symm (0 : E) = (1 : G) := by rw [← h0, e.left_inv h1]
  have hsmall : ∃ ε > 0, ∀ x ∈ ball (0 : E) ε, e.symm x ∈ H → e.symm x ∈ J := by
    by_contra hn
    let B : Set E := {x | x ∈ closedBall 0 r ∧ e.symm x ∈ H ∧ e.symm x ∉ J}
    have hcl : (0 : E) ∈ closure B := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hδ : 0 < min ε r := lt_min hε hr
      have hn' := not_exists.mp hn (min ε r)
      push Not at hn'
      obtain ⟨x, hx, hxH, hxJ⟩ := hn' hδ
      rw [mem_ball, dist_zero_right, lt_min_iff] at hx
      exact ⟨x, ⟨by simpa only [mem_closedBall, dist_zero_right] using hx.2.le, hxH, hxJ⟩,
        by simpa only [dist_zero_left] using hx.1⟩
    obtain ⟨x, hxB, hx⟩ := mem_closure_iff_seq_limit.mp hcl
    let L := closedBall (0 : E) r ∩ e.symm ⁻¹' (J : Set G)
    have hL : IsCompact L := mo262189_compact_chart_inter e htarget hJ
    have h0L : (0 : E) ∈ L := by
      refine ⟨mem_closedBall_self hr.le, ?_⟩
      change e.symm 0 ∈ J
      rw [hg0]
      exact J.one_mem
    have hmin (i : ℕ) : ∃ q ∈ L, IsMinOn (fun a => dist (x i) a) L q :=
      hL.exists_isMinOn ⟨0,h0L⟩ (continuous_const.dist continuous_id).continuousOn
    choose q hqL hqmin using hmin
    have hq : Tendsto q atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      filter_upwards [Metric.tendsto_nhds.mp hx (ε / 2) (by positivity)] with i hi
      have hqdist := hqmin i h0L
      change dist (x i) (q i) ≤ dist (x i) 0 at hqdist
      linarith [dist_triangle (q i) (x i) 0, dist_comm (q i) (x i)]
    -- Translate each nearest point to the identity and extract a limiting direction.
    let c (i : ℕ) := (e.symm (q i))⁻¹ * e.symm (x i)
    let b (i : ℕ) := e (c i)
    have heinv : Tendsto (⇑e.symm) (𝓝 (0 : E)) (𝓝 (1 : G)) :=
      hg0 ▸ (e.symm.continuousAt h0tar).tendsto
    have hc : Tendsto c atTop (𝓝 1) := by
      simpa only [c, Function.comp_apply, inv_one, one_mul] using
        (heinv.comp hq).inv.mul (heinv.comp hx)
    have hb : Tendsto b atTop (𝓝 0) :=
      h0 ▸ ((e.continuousAt h1).tendsto.comp hc)
    have hcsrc : ∀ᶠ i in atTop, c i ∈ e.source := hc.eventually (e.open_source.mem_nhds h1)
    have hcoords : ∀ᶠ i in atTop, e.symm (b i) ∈ H ∧ b i ≠ 0 ∧
        e.symm (q i) * e.symm (b i) = e.symm (x i) := by
      filter_upwards [hcsrc] with i hi
      have hi' : e.symm (b i) = c i := e.left_inv hi
      have hqJ : e.symm (q i) ∈ J := (hqL i).2
      have hxH : e.symm (x i) ∈ H := (hxB i).2.1
      have hxJ : e.symm (x i) ∉ J := (hxB i).2.2
      have hxeq : e.symm (q i) * e.symm (b i) = e.symm (x i) := by
        rw [hi']
        exact mul_inv_cancel_left _ _
      refine ⟨hi' ▸ H.mul_mem (H.inv_mem (hJH hqJ)) hxH, ?_, hxeq⟩
      intro hbz
      rw [hbz, hg0, mul_one] at hxeq
      exact hxJ (hxeq ▸ hqJ)
    have hsphere : ∀ᶠ i in atTop, (‖b i‖)⁻¹ • b i ∈ sphere (0 : E) 1 := by
      filter_upwards [hcoords] with i hi
      rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hi.2.1)]
    obtain ⟨v, hv, φ, hφ, hdir⟩ := (isCompact_sphere (0 : E) 1).isSeqCompact.subseq_of_frequently_in
      hsphere.frequently
    have hvn : ‖v‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hv
    have hφt := hφ.tendsto_atTop
    have hray : ∀ t : ℝ, 0 < t → t < r / 2 →
        ∃ y : E, y ∈ closedBall 0 r ∧ e.symm y ∈ J ∧ ‖y - t • v‖ ≤ t / 4 := by
      intro t ht htr
      have hsub : ∀ᶠ i in atTop, e.symm ((b ∘ φ) i) ∈ H ∧ (b ∘ φ) i ≠ 0 := by
        filter_upwards [hφt.eventually hcoords] with i hi
        exact ⟨hi.1, hi.2.1⟩
      obtain ⟨y, hy, hclose⟩ := mo262189_ray e hr h1 h0 htarget hmul H hH
        (b ∘ φ) (hb.comp hφt) hvn hsub
        hdir ht htr
      let K := closedBall (0 : E) r ∩ e.symm ⁻¹' (H : Set G)
      have hk0 : (0 : E) ∈ K := by
        refine ⟨mem_closedBall_self hr.le, ?_⟩
        change e.symm 0 ∈ H
        rw [hg0]
        exact H.one_mem
      have hyK := connectedComponentIn_subset K 0 hy
      refine ⟨y, hyK.1, ?_, hclose⟩
      let f : K → H := fun x => ⟨e.symm x, x.property.2⟩
      have hf' : Continuous (fun x : K => e.symm x) :=
        continuousOn_iff_continuous_domRestrict.mp (e.symm.continuousOn.mono (fun _ hx => htarget hx.1))
      have hf : Continuous f := hf'.subtype_mk _
      have hf0 : f (⟨0,hk0⟩ : K) = 1 := Subtype.ext hg0
      rw [connectedComponentIn_eq_image hk0] at hy
      rcases hy with ⟨y', hy', rfl⟩
      have hi : IsConnected (f '' connectedComponent (⟨0, hk0⟩ : K)) :=
        (isConnected_connectedComponent (x := (⟨0, hk0⟩ : K))).image f hf.continuousOn
      have hmem : (1 : H) ∈ f '' connectedComponent (⟨0,hk0⟩ : K) :=
        ⟨⟨0,hk0⟩, mem_connectedComponent, hf0⟩
      exact ⟨f y', hi.subset_connectedComponent hmem ⟨y',hy',rfl⟩, rfl⟩
    have hqsmall := Metric.tendsto_nhds.mp (hq.comp hφt) (r / 4) (by positivity)
    have hbsmall := Metric.tendsto_nhds.mp (hb.comp hφt) (r / 8) (by positivity)
    have hdsmall := Metric.tendsto_nhds.mp hdir (1 / 8) (by norm_num)
    obtain ⟨i, hi, hqi, hbi, hdi⟩ :=
      ((hφt.eventually hcoords).and (hqsmall.and (hbsmall.and hdsmall))).exists
    let k := φ i
    rw [dist_zero_right] at hqi hbi
    rw [dist_eq_norm] at hdi
    change ‖q k‖ < r / 4 at hqi
    change ‖b k‖ < r / 8 at hbi
    change ‖(‖b k‖)⁻¹ • b k - v‖ < 1 / 8 at hdi
    let t := ‖b k‖
    have ht : 0 < t := norm_pos_iff.mpr hi.2.1
    have ht' : t < r / 8 := hbi
    obtain ⟨y, _, hyJ, hyclose⟩ := hray t ht (by linarith)
    have hyn : ‖y‖ ≤ 2 * t := by
      have hh := norm_le_insert' y (t • v)
      rw [norm_smul, hvn, mul_one, Real.norm_eq_abs, abs_of_nonneg ht.le] at hh
      linarith
    have hby : ‖b k - t • v‖ ≤ t / 8 := by
      have hh : t • ((‖b k‖)⁻¹ • b k) = b k := by
        rw [smul_smul, show t * (‖b k‖)⁻¹ = 1 from mul_inv_cancel₀ ht.ne', one_smul]
      rw [← hh, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.le]
      simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hdi.le ht.le
    -- Translate back a point in the identity component to beat the nearest distance.
    let w := e (e.symm (q k) * e.symm y)
    obtain ⟨hwsrc, hwerr⟩ := hmul (q k) y (by linarith) (by linarith)
    change ‖w - q k - y‖ ≤ ‖y‖ / 8 at hwerr
    have hwL : w ∈ L := by
      have hw₁ := norm_le_insert' (w - q k) y
      have hw₂ := norm_le_insert' w (q k)
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall, dist_zero_right]
        linarith
      · change e.symm w ∈ J
        exact e.left_inv hwsrc ▸ J.mul_mem (hqL k).2 hyJ
    have hxerr := (hmul (q k) (b k) (by linarith) (by linarith)).2
    rw [hi.2.2, e.right_inv (htarget (hxB k).1)] at hxerr
    have hlower : 7 * t / 8 ≤ ‖x k - q k‖ := by
      have hh := norm_le_insert' (b k) (x k - q k)
      rw [norm_sub_rev (b k)] at hh
      change ‖x k - q k - b k‖ ≤ t / 8 at hxerr
      linarith
    have hupper : ‖w - x k‖ ≤ 3 * t / 4 := by
      have hsum : w - x k =
          (w - q k - y) + (y - t • v) + (t • v - b k) - (x k - q k - b k) := by abel
      rw [hsum]
      have hby' : ‖t • v - b k‖ ≤ t / 8 := by rwa [norm_sub_rev]
      refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
      have hz := norm_add_le (w - q k - y) (y - t • v)
      change ‖x k - q k - b k‖ ≤ t / 8 at hxerr
      linarith
    have hmin' := hqmin k hwL
    change dist (x k) (q k) ≤ dist (x k) w at hmin'
    rw [dist_eq_norm, dist_comm (x k) w, dist_eq_norm] at hmin'
    linarith
  obtain ⟨ε, hε, hε'⟩ := hsmall
  have hval : Tendsto ((↑) : H → G) (𝓝 1) (𝓝 1) := continuous_subtype_val.continuousAt
  have hsrc : ∀ᶠ x : H in 𝓝 1, (x : G) ∈ e.source :=
    hval.eventually (e.open_source.mem_nhds h1)
  have heball : ∀ᶠ x : H in 𝓝 1, e (x : G) ∈ ball 0 ε := by
    have ht := (e.continuousAt h1).tendsto.comp hval
    rw [h0] at ht
    exact ht.eventually (ball_mem_nhds _ hε)
  have hnear : (J₀ : Set H) ∈ 𝓝 1 := by
    filter_upwards [hsrc, heball] with x hs hx
    have hxH : e.symm (e x) ∈ H := by
      rw [e.left_inv hs]
      exact x.property
    have h := hε' (e x) hx hxH
    rw [e.left_inv hs] at h
    obtain ⟨z, hz, heq⟩ := h
    have hz' : z = x := Subtype.ext heq
    simpa only [hz'] using hz
  exact J₀.isOpen_of_mem_nhds hnear

-- A compact symmetric identity neighborhood generates the connected ambient group.
private lemma mo262189_sigmaCompact {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [ConnectedSpace G] :
    SigmaCompactSpace G := by
  obtain ⟨K₀, hK₀, hK₀n⟩ := exists_compact_mem_nhds (1 : G)
  let K := K₀ ∪ K₀⁻¹
  have hK : IsCompact K := hK₀.union hK₀.inv
  have hKi : ∀ x ∈ K, x⁻¹ ∈ K := by
    intro x hx
    rcases hx with hx | hx
    · exact Or.inr (by simpa only [Set.mem_inv, inv_inv] using hx)
    · exact Or.inl hx
  have hp (i : ℕ) : IsCompact (K ^ i) := by
    induction i with
    | zero =>
      rw [pow_zero]
      exact isCompact_singleton
    | succ i ih => rw [pow_succ]; exact ih.mul hK
  have hpi (i : ℕ) : ∀ x ∈ K ^ i, x⁻¹ ∈ K ^ i := by
    induction i with
    | zero =>
      intro x hx
      rw [pow_zero] at hx ⊢
      change x ∈ ({1} : Set G) at hx
      change x⁻¹ ∈ ({1} : Set G)
      simpa only [mem_singleton_iff, inv_eq_one] using hx
    | succ i ih =>
      intro x hx
      rw [pow_succ] at hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hx
      rw [mul_inv_rev, pow_succ']
      exact Set.mul_mem_mul (hKi b hb) (ih a ha)
  let S : Subgroup G := {
    carrier := ⋃ k : ℕ, K ^ k
    one_mem' := mem_iUnion.mpr ⟨0, by simp⟩
    mul_mem' := by
      intro x y hx hy
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hy
      exact mem_iUnion.mpr ⟨i + j, by rw [pow_add]; exact Set.mul_mem_mul hi hj⟩
    inv_mem' := by
      intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i, hpi i x hi⟩
  }
  have ho : IsOpen (S : Set G) := S.isOpen_of_mem_nhds (mem_of_superset hK₀n (by
    intro x hx
    exact mem_iUnion.mpr ⟨1, by rw [pow_one]; exact Or.inl hx⟩))
  have hcl : IsClopen (S : Set G) := ⟨S.isClosed_of_isOpen ho, ho⟩
  refine ⟨⟨fun i => K ^ i, hp, ?_⟩⟩
  change (S : Set G) = univ
  exact (isClopen_iff.mp hcl).resolve_left (nonempty_iff_ne_empty.mp ⟨1, S.one_mem⟩)

theorem OMA.solution : type_of% @OMA.S_mo_262189.main := by
  intro n G _ _ _ _ _ H hH
  let : IsTopologicalGroup G :=
    { continuous_mul := (contMDiff_mul (𝓡 n) ∞).continuous
      continuous_inv := (contMDiff_inv (𝓡 n) ∞).continuous }
  obtain ⟨e, r, h1, h0, hr, htarget, hmul⟩ := mo262189_coordinates n (G := G)
  have hopen := mo262189_open_component e hr h1 h0 htarget hmul H hH
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) G
  let : SigmaCompactSpace G := mo262189_sigmaCompact
  let : SigmaCompactSpace H := hH.sigmaCompactSpace
  have hall (x : H) : IsOpen (connectedComponent x) := by
    let f := Homeomorph.mulLeft x
    have hf1 : f 1 = x := mul_one x
    have hset : f '' connectedComponent (1 : H) = connectedComponent x := by
      apply Subset.antisymm
      · exact (isConnected_connectedComponent.image f f.continuous.continuousOn).subset_connectedComponent
          ⟨1, mem_connectedComponent, hf1⟩
      · intro y hy
        refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
        have hfx : f.symm x = 1 := by rw [← hf1, f.symm_apply_apply]
        exact (isConnected_connectedComponent.image f.symm f.symm.continuous.continuousOn).subset_connectedComponent
          ⟨x, mem_connectedComponent, hfx⟩ ⟨y, hy, rfl⟩
    rw [← hset]
    exact f.isOpenMap _ hopen
  let : DiscreteTopology (ConnectedComponents H) :=
    discreteTopology_iff_isOpen_singleton.mpr (fun z => by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe z
      apply isOpen_mk.mpr
      change IsOpen (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x})
      have hset : ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x} = connectedComponent x := by
        ext y
        change ConnectedComponents.mk y = ConnectedComponents.mk x ↔ y ∈ connectedComponent x
        rw [ConnectedComponents.coe_eq_coe]
        exact ⟨fun h => h ▸ mem_connectedComponent, fun h => (connectedComponent_eq h).symm⟩
      rw [hset]
      exact hall x)
  let f : H → ConnectedComponents H := ConnectedComponents.mk
  have hf : Continuous f := ConnectedComponents.continuous_coe
  have hsurj : Function.Surjective f := ConnectedComponents.surjective_coe
  have hc : (Set.univ : Set (ConnectedComponents H)) ⊆ ⋃ i, f '' compactCovering H i := by
    intro y _
    obtain ⟨x, rfl⟩ := hsurj y
    have hx : x ∈ ⋃ i, compactCovering H i := by rw [iUnion_compactCovering]; exact mem_univ x
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, ⟨x, hi, rfl⟩⟩
  exact Set.countable_univ_iff.mp ((Set.countable_iUnion fun i =>
    (isCompact_iff_finite.mp ((isCompact_compactCovering H i).image hf)).countable).mono hc)
