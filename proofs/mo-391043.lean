import OMAStatements.S_mo_391043

-- Proof of mo-391043: Density of weak-* support points in frontier D
-- Credit: @bajisci

open Set Filter Topology Metric

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma wsep {D : Set (X →L[ℝ] ℝ)}
    (hDc : IsClosed ((fun f : WeakDual ℝ X => (show X →L[ℝ] ℝ from f)) ⁻¹' D))
    (hDv : Convex ℝ D) {f : X →L[ℝ] ℝ} (hf : f ∉ D) :
    ∃ (x : X) (u : ℝ), (∀ g ∈ D, g x < u) ∧ u < f x := by
  let Dw : Set (WeakDual ℝ X) := (fun g : WeakDual ℝ X => (show X →L[ℝ] ℝ from g)) ⁻¹' D
  have : LocallyConvexSpace ℝ (WeakDual ℝ X) :=
    (WeakDual.withSeminorms (𝕜 := ℝ) (E := X)).toLocallyConvexSpace
  obtain ⟨L, u, h1, h2⟩ := geometric_hahn_banach_closed_point
    (s := Dw) (fun _ a _ b => hDv a b) hDc (show StrongDual.toWeakDual f ∉ Dw from hf)
  obtain ⟨x, hx⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℝ X) L
  rw [← hx] at h1 h2
  exact ⟨x, u, fun g hg => h1 (StrongDual.toWeakDual g) hg, h2⟩

omit [NormedSpace ℝ X] in
private lemma ekeland [CompleteSpace X] {P : Set X} (hP : IsClosed P)
    {φ : X → ℝ} (hφ : Continuous φ) {B : ℝ} (hB : ∀ x ∈ P, B ≤ φ x)
    {x₀ : X} (hx₀ : x₀ ∈ P) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x ∈ P, φ x ≤ φ x₀ ∧ ∀ y ∈ P, φ x ≤ φ y + δ * ‖y - x‖ := by
  let S (u : X) := {y ∈ P | φ y + δ * ‖y - u‖ ≤ φ u}
  let m (u : X) := sInf (φ '' S u)
  have hS0 : ∀ u ∈ P, u ∈ S u := fun u hu => ⟨hu, by simp⟩
  have hSb : ∀ u, BddBelow (φ '' S u) := fun u => ⟨B, by rintro _ ⟨y, hy, rfl⟩; exact hB y hy.1⟩
  have hstep : ∀ u : {u : X // u ∈ P}, ∃ v : {v : X // v ∈ P},
      v.1 ∈ S u.1 ∧ φ v.1 ≤ (φ u.1 + m u.1) / 2 := fun ⟨u, hu⟩ => by
    have hm : m u ≤ φ u := csInf_le (hSb u) ⟨u, hS0 u hu, rfl⟩
    by_cases h : m u = φ u
    · exact ⟨⟨u, hu⟩, hS0 u hu, by linarith⟩
    · obtain ⟨_, ⟨v, hv, rfl⟩, hvm⟩ :=
        exists_lt_of_csInf_lt (Nonempty.image φ ⟨u, hS0 u hu⟩) (show m u < (φ u + m u) / 2 by linarith [lt_of_le_of_ne hm h])
      exact ⟨⟨v, hv.1⟩, hv, hvm.le⟩
  choose nxt hS hφ' using hstep
  let seq : ℕ → {u : X // u ∈ P} := Nat.rec ⟨x₀, hx₀⟩ fun _ => nxt
  have htele : ∀ n k, n ≤ k → δ * ‖(seq k).1 - (seq n).1‖ ≤ φ (seq n).1 - φ (seq k).1 := by
    intro n k hnk
    induction k, hnk using Nat.le_induction with
    | base => simp
    | succ k _ ih =>
      have htri : ‖(seq (k + 1)).1 - (seq n).1‖ ≤ ‖(seq (k + 1)).1 - (seq k).1‖ + ‖(seq k).1 - (seq n).1‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le ((seq (k + 1)).1 - (seq k).1) ((seq k).1 - (seq n).1)
      have := (hS (seq k)).2
      nlinarith
  have hanti : Antitone fun n => φ (seq n).1 := antitone_nat_of_succ_le fun n => by
    have := (hS (seq n)).2; have : 0 ≤ δ * ‖(seq (n + 1)).1 - (seq n).1‖ := by positivity
    linarith
  have hcφ := (tendsto_atTop_ciInf hanti ⟨B, by rintro _ ⟨n, rfl⟩; exact hB _ (seq n).2⟩).cauchySeq
  have hc : CauchySeq fun n => (seq n).1 := by
    rw [Metric.cauchySeq_iff] at hcφ ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcφ (δ * ε) (mul_pos hδ hε)
    refine ⟨N, fun i hi j hj => ?_⟩
    wlog hij : i ≤ j generalizing i j
    · rw [dist_comm]; exact this j hj i hi (le_of_not_ge hij)
    rw [dist_eq_norm, norm_sub_rev]
    have h1 := htele i j hij
    have h2 := abs_lt.mp (Real.dist_eq _ _ ▸ hN i hi j hj)
    nlinarith
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  have hxP : x ∈ P := hP.mem_of_tendsto hx (.of_forall fun n => (seq n).2)
  have hlim : Tendsto (fun n => φ (seq n).1) atTop (𝓝 (φ x)) := (hφ.tendsto x).comp hx
  have hxS : ∀ n, x ∈ S (seq n).1 := fun n => ⟨hxP, le_of_tendsto
    (hlim.add (tendsto_const_nhds.mul (hx.sub tendsto_const_nhds).norm))
    (by filter_upwards [eventually_ge_atTop n] with k hk; linarith [htele n k hk])⟩
  refine ⟨x, hxP, by
    have h0 := (hxS 0).2
    have hnn : 0 ≤ δ * ‖x - (seq 0).1‖ := by positivity
    dsimp [seq] at h0 hnn
    linarith, fun y hyP => ?_⟩
  by_contra hlt; push Not at hlt
  have hyS : ∀ n, y ∈ S (seq n).1 := fun n => ⟨hyP, by
    have htri : ‖y - (seq n).1‖ ≤ ‖y - x‖ + ‖x - (seq n).1‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (y - x) (x - (seq n).1)
    have := (hxS n).2; nlinarith⟩
  have hxy : 2 * φ x - φ x ≤ φ y := le_of_tendsto
    ((tendsto_const_nhds.mul (hlim.comp (tendsto_add_atTop_nat 1))).sub hlim)
    (.of_forall fun n => by dsimp; linarith [hφ' (seq n), csInf_le (hSb _) ⟨y, hyS n, rfl⟩])
  have : 0 ≤ δ * ‖y - x‖ := by positivity
  linarith

private lemma minorant {P : Set X} (hPv : Convex ℝ P) {x₀ : X} (hx₀ : x₀ ∈ P) (f₀ : X →L[ℝ] ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hek : ∀ x ∈ P, f₀ x - f₀ x₀ ≤ δ * ‖x - x₀‖) :
    ∃ h : X →L[ℝ] ℝ, ‖h‖ ≤ δ ∧ ∀ x ∈ P, (f₀ - h) x ≤ (f₀ - h) x₀ := by
  let U : Set (X × ℝ) := {p | δ * ‖p.1‖ < p.2}
  let V : Set (X × ℝ) := (fun x => (x - x₀, f₀ x - f₀ x₀)) '' P
  have hUc : Convex ℝ U := fun p hp q hq a b ha hb hab => by
    show δ * ‖a • p.1 + b • q.1‖ < a * p.2 + b * q.2
    have : ‖a • p.1 + b • q.1‖ ≤ a * ‖p.1‖ + b * ‖q.1‖ := (norm_add_le _ _).trans
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    rcases ha.eq_or_lt with rfl | _ <;> nlinarith [show δ * ‖p.1‖ < p.2 from hp, show δ * ‖q.1‖ < q.2 from hq]
  have hVc : Convex ℝ V := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, hPv hx hy ha hb hab, Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_fst, Prod.fst_add]
      calc a • x + b • y - x₀ = a • x + b • y - (a + b) • x₀ := by rw [hab, one_smul]
        _ = a • (x - x₀) + b • (y - x₀) := by rw [smul_sub, smul_sub, add_smul]; abel
    · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, map_add, map_smul]
      linear_combination (f₀ x₀) * hab
  obtain ⟨L, c, hLU, hLV⟩ := geometric_hahn_banach_open hUc
    (isOpen_lt (continuous_const.mul continuous_fst.norm) continuous_snd) hVc
    (Set.disjoint_left.mpr fun _ hpU ⟨x, hxP, hx⟩ => by subst hx; linarith [show δ * ‖x - x₀‖ < f₀ x - f₀ x₀ from hpU, hek x hxP])
  have hcle : c ≤ 0 := by simpa using hLV 0 ⟨x₀, hx₀, by simp⟩
  have h0t : ∀ t : ℝ, 0 < t → t * L (0, 1) < c := fun t ht => by
    have h := hLU ((0 : X), t) (show δ * ‖(0 : X)‖ < t by simpa using ht)
    rwa [show ((0 : X), t) = t • ((0 : X), (1 : ℝ)) by ext <;> simp, map_smul, smul_eq_mul] at h
  have hL01 : L (0, 1) < 0 := by linarith [h0t 1 zero_lt_one]
  have hc0 : c = 0 := le_antisymm hcle (by
    by_contra hlt; push Not at hlt
    have := h0t (c / (2 * L (0, 1))) (div_pos_of_neg_of_neg hlt (by linarith))
    have : c / (2 * L (0, 1)) * L (0, 1) = c / 2 := by field_simp [hL01.ne]
    linarith)
  let α := -L (0, 1)
  have hα : 0 < α := by dsimp [α]; linarith
  let h : X →L[ℝ] ℝ := α⁻¹ • L.comp (.inl ℝ X ℝ)
  have hLeq : ∀ v t, L (v, t) = α * (h v - t) := fun v t => by
    rw [show (v, t) = (v, (0 : ℝ)) + t • ((0 : X), (1 : ℝ)) by ext <;> simp, map_add, map_smul, smul_eq_mul,
      show L (0, 1) = -α by dsimp [α]; ring]
    change L (v, 0) + t * -α = α * (α⁻¹ * L (v, 0) - t)
    field_simp [hα.ne']; ring
  have hhv : ∀ v, h v ≤ δ * ‖v‖ := fun v => by
    by_contra hgt; push Not at hgt
    have h1 := hLU (v, (δ * ‖v‖ + h v) / 2) (show δ * ‖v‖ < _ by linarith)
    rw [hc0, hLeq] at h1; nlinarith
  refine ⟨h, ContinuousLinearMap.opNorm_le_bound h hδ.le fun v =>
    Real.norm_eq_abs _ ▸ abs_le.mpr ⟨by linarith [show -h v ≤ δ * ‖v‖ by simpa using hhv (-v)], hhv v⟩,
    fun x hxP => ?_⟩
  have h1 := hLV _ ⟨x, hxP, rfl⟩
  rw [hc0, hLeq] at h1
  have : 0 ≤ h (x - x₀) - (f₀ x - f₀ x₀) := by nlinarith
  rw [map_sub] at this; change f₀ x - h x ≤ f₀ x₀ - h x₀; linarith

private lemma dense_zero [CompleteSpace X] {D : Set (X →L[ℝ] ℝ)}
    (hDc : IsClosed ((fun f : WeakDual ℝ X => (show X →L[ℝ] ℝ from f)) ⁻¹' D))
    (hDv : Convex ℝ D) (h0i : (0 : X →L[ℝ] ℝ) ∈ interior D)
    {f₀ : X →L[ℝ] ℝ} (hf₀ : f₀ ∈ frontier D) {ε : ℝ} (hε : 0 < ε) :
    ∃ f ∈ D, (∃ x : X, x ≠ 0 ∧ ∀ g ∈ D, g x ≤ f x) ∧ ‖f - f₀‖ < ε := by
  have hDn : IsClosed D := hDc.preimage (NormedSpace.Dual.toWeakDual_continuous (𝕜 := ℝ) (E := X))
  have hf₀D : f₀ ∈ D := by rw [← hDn.closure_eq]; exact hf₀.1
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0i)
  have h0D : (0 : X →L[ℝ] ℝ) ∈ D := interior_subset h0i
  let r' := r / 2
  have hr' : 0 < r' := half_pos hr
  have hcb : closedBall (0 : X →L[ℝ] ℝ) r' ⊆ D := fun g hg =>
    hball (by rw [mem_ball, dist_zero_right]; rw [mem_closedBall, dist_zero_right] at hg; dsimp [r'] at hg; linarith)
  let P : Set X := {x | ∀ g ∈ D, g x ≤ 1}
  have hPc : IsClosed P := by
    rw [show P = ⋂ g ∈ D, {x | g x ≤ 1} by ext; simp [P]]
    exact isClosed_biInter fun g _ => isClosed_le g.continuous continuous_const
  have hPv : Convex ℝ P := fun x hx y hy a b ha hb hab g hg => by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; nlinarith [hx g hg, hy g hg]
  have hPb : ∀ x ∈ P, ‖x‖ ≤ 1 / r' := fun x hx => by
    by_cases hx0 : x = 0
    · simp [hx0]; positivity
    · obtain ⟨u, hu, hux⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx0)
      have h1 : (r' • u) x ≤ 1 := hx _ (hcb (by
        rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr'.le, hu, mul_one]))
      simp [hux] at h1
      exact (le_div_iff₀ hr').mpr (by linarith)
  have hsup : ∀ t : ℝ, 1 < t → ∃ x ∈ P, 1 / t < f₀ x := fun t ht => by
    have htf : t • f₀ ∉ D := fun hm => hf₀.2 <| by
      have ht0 : 0 < t := by linarith
      have h1s : 0 < 1 - t⁻¹ := by linarith [inv_lt_one_of_one_lt₀ ht]
      let hm' : Homeomorph (X →L[ℝ] ℝ) (X →L[ℝ] ℝ) :=
        (Homeomorph.smulOfNeZero (1 - t⁻¹) h1s.ne').trans (Homeomorph.addLeft (t⁻¹ • (t • f₀)))
      have hopen : IsOpen ((fun g : X →L[ℝ] ℝ => t⁻¹ • (t • f₀) + (1 - t⁻¹) • g) '' interior D) :=
        hm'.isOpenMap _ isOpen_interior
      rw [show f₀ = t⁻¹ • (t • f₀) + (1 - t⁻¹) • (0 : X →L[ℝ] ℝ) by
        rw [smul_zero, add_zero, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]]
      exact interior_maximal (by rintro _ ⟨g, hg, rfl⟩; exact hDv hm (interior_subset hg) (inv_pos.mpr ht0).le h1s.le (by ring))
        hopen ⟨0, h0i, rfl⟩
    obtain ⟨x, u, hDx, hux⟩ := wsep hDc hDv htf
    have hu : 0 < u := by simpa using hDx 0 h0D
    refine ⟨u⁻¹ • x, fun g hg => by rw [map_smul, smul_eq_mul]; exact (inv_mul_le_iff₀ hu).mpr (by linarith [hDx g hg]), ?_⟩
    rw [map_smul, smul_eq_mul, div_lt_iff₀ (by linarith : 0 < t)]
    change u < t * f₀ x at hux
    have : 1 < u⁻¹ * (t * f₀ x) := (lt_inv_mul_iff₀ hu).mpr (by linarith)
    linarith
  let C := 2 * (1 + 1 / r') * (‖f₀‖ + 1) + 1
  have hC : 0 < C := by positivity
  let δ := min (1 / 4) (min (r' / 4) (ε / (2 * C)))
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ1 : δ ≤ 1 / 4 := min_le_left _ _
  have hδ2 : δ ≤ r' / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ ε / (2 * C) := (min_le_right _ _).trans (min_le_right _ _)
  have hδr : δ / r' ≤ 1 / 4 := (div_le_iff₀ hr').mpr (by linarith)
  obtain ⟨x₀, hx₀P, hx₀v⟩ := hsup (1 / (1 - δ ^ 2)) (by rw [one_lt_div (by nlinarith)]; nlinarith)
  obtain ⟨xs, hxsP, hxsle, hek⟩ := ekeland hPc (φ := fun x => -f₀ x) (continuous_neg.comp f₀.continuous) (B := -1)
    (fun x hx => by linarith [hx f₀ hf₀D]) hx₀P hδ
  have hfx : 1 - δ ^ 2 < f₀ xs := by simp at hx₀v; linarith
  obtain ⟨h, hhn, hmax⟩ := minorant hPv hxsP f₀ hδ (fun x hx => by linarith [hek x hx])
  let f₁ := f₀ - h
  let M := f₁ xs
  have hhx : |h xs| ≤ δ / r' := by
    calc |h xs| = ‖h xs‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖h‖ * ‖xs‖ := h.le_opNorm xs
      _ ≤ δ * (1 / r') := mul_le_mul hhn (hPb xs hxsP) (norm_nonneg _) hδ.le
      _ = δ / r' := by ring
  have hMa : |M - 1| ≤ δ ^ 2 + δ / r' := abs_le.mpr
    ⟨by linarith [(abs_le.mp hhx).2, show M = f₀ xs - h xs from rfl],
     by linarith [(abs_le.mp hhx).1, hxsP f₀ hf₀D, show M = f₀ xs - h xs from rfl]⟩
  have hMg : 1 / 2 < M := by linarith [(abs_le.mp hMa).1, show δ ^ 2 ≤ 1 / 16 by nlinarith]
  have hMp : 0 < M := by linarith
  let f : X →L[ℝ] ℝ := M⁻¹ • f₁
  have hfP : ∀ x ∈ P, f x ≤ 1 := fun x hx => by
    change M⁻¹ * f₁ x ≤ 1; rw [inv_mul_le_iff₀ hMp]; linarith [show f₁ x ≤ M from hmax x hx]
  have hfD : f ∈ D := by
    by_contra hfnot
    obtain ⟨y, u, hDy, huy⟩ := wsep hDc hDv hfnot
    have hu : 0 < u := by simpa using hDy 0 h0D
    have := hfP (u⁻¹ • y) fun g hg => by rw [map_smul, smul_eq_mul]; exact (inv_mul_le_iff₀ hu).mpr (by linarith [hDy g hg])
    rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ hu] at this; linarith
  refine ⟨f, hfD, ⟨xs, fun h0 => by rw [h0, map_zero] at hfx; nlinarith, fun g hg => by
    have : f xs = 1 := inv_mul_cancel₀ hMp.ne'
    linarith [hxsP g hg]⟩, ?_⟩
  have h1 : ‖f - f₀‖ ≤ |M⁻¹ - 1| * ‖f₁‖ + ‖h‖ := by
    rw [show f - f₀ = (M⁻¹ - 1) • f₁ - h by ext v; simp [f, f₁]; ring]
    exact (norm_sub_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])
  have h2 : |M⁻¹ - 1| ≤ 2 * (δ * (1 + 1 / r')) := by
    rw [show M⁻¹ - 1 = (1 - M) / M by field_simp [hMp.ne'], abs_div, abs_of_pos hMp, abs_sub_comm, div_le_iff₀ hMp]
    have : 0 ≤ δ ^ 2 + δ / r' := by positivity
    have : δ ^ 2 ≤ δ := by nlinarith
    nlinarith [show δ * (1 + 1 / r') = δ + δ / r' by ring]
  have h3 : ‖f₁‖ ≤ ‖f₀‖ + 1 := (norm_sub_le f₀ h).trans (by linarith)
  have h4 := mul_le_mul h2 h3 (norm_nonneg _) (by positivity)
  have h5 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C)).mp hδ3
  dsimp [C] at h5; nlinarith
end

theorem OMA.solution : type_of% @OMA.S_mo_391043.main := by
  intro X _ _ _ D hDc hDv hDi
  refine Subset.antisymm (closure_minimal (fun f ⟨hfD, x, hxne, hmax⟩ => ⟨subset_closure hfD, fun hfi => ?_⟩) isClosed_frontier) fun f₀ hf₀ => ?_
  · obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hfi)
    obtain ⟨h, hh, hhx⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hxne)
    have hle := hmax (f + (r / 2) • h) (hb (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (half_pos hr).le, hh, mul_one]; linarith))
    simp [hhx] at hle
    nlinarith [norm_pos_iff.mpr hxne]
  · rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨c, hci⟩ := hDi
    let hm := Homeomorph.addRight c
    let D' : Set (X →L[ℝ] ℝ) := hm ⁻¹' D
    have hD'c : IsClosed ((fun f : WeakDual ℝ X => (show X →L[ℝ] ℝ from f)) ⁻¹' D') :=
      hDc.preimage (continuous_id.add (continuous_const (y := StrongDual.toWeakDual c)))
    have hD'v : Convex ℝ D' := fun g₁ h₁ g₂ h₂ a b ha hb hab => by
      show a • g₁ + b • g₂ + c ∈ D
      rw [show a • g₁ + b • g₂ + c = a • (g₁ + c) + b • (g₂ + c) by
        rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]]
      exact hDv h₁ h₂ ha hb hab
    obtain ⟨f', hf'D', ⟨x, hxne, hmax'⟩, hdist'⟩ := dense_zero hD'c hD'v
      (by rw [← hm.preimage_interior]; simpa [hm] using hci)
      (f₀ := f₀ - c) (by rw [← hm.preimage_frontier]; simpa [hm] using hf₀) hε
    refine ⟨f' + c, ⟨hf'D', x, hxne, fun g hg => ?_⟩, ?_⟩
    · have := hmax' (g - c) (show g - c + c ∈ D by simpa using hg)
      change g x - c x ≤ f' x at this; change g x ≤ f' x + c x; linarith
    · rwa [dist_eq_norm, norm_sub_rev, show f' + c - f₀ = f' - (f₀ - c) by abel]
