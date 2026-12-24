import OMAReductions.R_mo_366431_R1

/- Credit: @bigdegenenergy -/

open scoped ContDiff Manifold RealInnerProductSpace Topology
open Set Filter Metric
open OMA.S_mo_366431 (E Sphere TwoPointMorse)

namespace MorseHeights

private abbrev D (n : ℕ) := E n →L[ℝ] ℝ

private theorem dualDim (n : ℕ) : Module.finrank ℝ (D n) = n := by
  let e : (E n →ₗ[ℝ] ℝ) ≃ₗ[ℝ] D n := LinearMap.toContinuousLinearMap
  rw [← e.finrank_eq]
  exact (Subspace.dual_finrank_eq).trans finrank_euclideanSpace_fin

private theorem invOfInj {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ W] (L : V →L[ℝ] W) (h : Function.Injective L)
    (hd : Module.finrank ℝ V = Module.finrank ℝ W) : L.IsInvertible := by
  let e := (LinearEquiv.ofInjectiveOfFinrankEq L.toLinearMap h hd).toContinuousLinearEquiv
  exact ⟨e, rfl⟩

private noncomputable def unit {n : ℕ} (x : E (n+1)) (hx : x ≠ 0) : Sphere n :=
  ⟨‖x‖⁻¹ • x, by rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

private theorem unitNorm {n : ℕ} (x : Sphere n) : ‖(x : E (n+1))‖ = 1 :=
  mem_sphere_zero_iff_norm.mp x.property

private theorem sameTwo {A B : Type} {a b : A} {c d : B} (hab : a ≠ b) (hcd : c ≠ d)
    (ha : ∀ x : A, x = a ∨ x = b) (hb : ∀ x : B, x = c ∨ x = d) : Nonempty (A ≃ B) := by
  classical
  refine ⟨⟨fun x => if x = a then c else d, fun y => if y = c then a else b, ?_, ?_⟩⟩
  · intro x
    rcases ha x with rfl | rfl <;> simp [hab.symm, hcd.symm]
  · intro y
    rcases hb y with rfl | rfl <;> simp [hab.symm, hcd.symm]

private theorem zeroCase {M : Type} [TopologicalSpace M] [ChartedSpace (E 0) M]
    {f : M → ℝ} (h : TwoPointMorse 0 f) :
    Nonempty (Diffeomorph 𝓘(ℝ, E 0) 𝓘(ℝ, E 0) M (Sphere 0) ∞) := by
  obtain ⟨_, a, b, hab, hcrit⟩ := h
  have hy (y : M) : y = a ∨ y = b := (hcrit y).1.mp (Subsingleton.elim _ _)
  let v : E 1 := EuclideanSpace.single 0 1
  have hv : ‖v‖ = 1 := by simp [v]
  let c : Sphere 0 := ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩
  let d : Sphere 0 := ⟨-v, mem_sphere_zero_iff_norm.mpr (by simp [hv])⟩
  have hcd : c ≠ d := by
    intro hh
    have := congrArg (fun x : Sphere 0 => (x : E 1) 0) hh
    norm_num [c, d, v] at this
  have hs (x : Sphere 0) : x = c ∨ x = d := by
    have hx : |(x : E 1) 0| = 1 := by
      have he : (x : E 1) = EuclideanSpace.single 0 ((x : E 1) 0) := by
        ext i
        fin_cases i
        simp
      have hn := unitNorm x
      conv at hn => lhs; rw [he]
      simpa only [EuclideanSpace.norm_single, Real.norm_eq_abs] using hn
    rcases abs_choice ((x : E 1) 0) with h | h
    · left
      apply Subtype.ext
      ext i
      fin_cases i
      simpa [c, v] using h.symm.trans hx
    · right
      apply Subtype.ext
      ext i
      fin_cases i
      have hh : (x : E 1) 0 = -1 := by linarith
      simpa [d, v] using hh
  obtain ⟨e⟩ := sameTwo hab hcd hy hs
  let : DiscreteTopology M := ChartedSpace.discreteTopology (E 0) M
  let : DiscreteTopology (Sphere 0) := ChartedSpace.discreteTopology (E 0) (Sphere 0)
  exact ⟨⟨e, contMDiff_of_discreteTopology, contMDiff_of_discreteTopology⟩⟩

section Charts
variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

private theorem chartSmooth {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : M → V} (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, V) ∞ F) (y : M)
    {u : E n} (hu : u ∈ (chartAt (E n) y).target) :
    ContDiffAt ℝ ∞ (F ∘ (chartAt (E n) y).symm) u := by
  have hc : ContMDiffOn 𝓘(ℝ, E n) 𝓘(ℝ, V) ∞ (F ∘ (chartAt (E n) y).symm)
      (chartAt (E n) y).target := by
    apply hF.comp_contMDiffOn
    simpa using (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E n)) (n := ∞) y)
  exact ((hc u hu).contDiffWithinAt).contDiffAt ((chartAt (E n) y).open_target.mem_nhds hu)

private theorem maxCrit (f : M → ℝ) {y z : M} (hz : z ∈ (chartAt (E n) y).source)
    (h : ∀ t, f t ≤ f z) :
    fderiv ℝ (f ∘ (chartAt (E n) y).symm) (chartAt (E n) y z) = 0 := by
  apply IsLocalMax.fderiv_eq_zero
  apply Filter.Eventually.of_forall
  intro u
  simpa only [Function.comp_apply, (chartAt (E n) y).left_inv hz] using h ((chartAt (E n) y).symm u)

private theorem minCrit (f : M → ℝ) (z : M) (h : ∀ t, f z ≤ f t) :
    fderiv ℝ (f ∘ (chartAt (E n) z).symm) (chartAt (E n) z z) = 0 := by
  apply IsLocalMin.fderiv_eq_zero
  apply Filter.Eventually.of_forall
  intro u
  simpa only [Function.comp_apply, (chartAt (E n) z).left_inv (mem_chart_source _ _)]
    using h ((chartAt (E n) z).symm u)

private theorem threePoints [Nontrivial (E n)] (a b : M) : ∃ z, z ≠ a ∧ z ≠ b := by
  let e := chartAt (E n) a
  have he : e a ∈ e.target := e.map_source (mem_chart_source _ _)
  have hn : (e.target \ {e a, e b}).Nonempty := by
    by_contra hh
    have hsub : e.target ⊆ {e a, e b} := fun x hx => by
      by_contra hnot
      exact hh ⟨x, hx, hnot⟩
    have ho := isOpen_singleton_of_finite_mem_nhds (e a)
      (mem_of_superset (e.open_target.mem_nhds he) hsub) ((finite_singleton (e b)).insert (e a))
    have hn' : e a ∈ interior ({e a} : Set (E n)) := by rw [ho.interior_eq]; exact mem_singleton _
    rw [interior_singleton] at hn'
    exact hn'
  obtain ⟨u, hu, hu'⟩ := hn
  refine ⟨e.symm u, ?_, ?_⟩ <;> intro hh <;>
    exact hu' (by rw [← e.right_inv hu, hh]; simp)

private theorem extremes [CompactSpace M] (f : M → ℝ) (hf : TwoPointMorse n f)
    (hm : ∀ a b : M, ∃ z, z ≠ a ∧ z ≠ b) :
    ∃ a b : M, a ≠ b ∧ (∀ t, t ≠ a → f t < f a) ∧ (∀ t, t ≠ b → f b < f t) ∧
      ∀ z, fderiv ℝ (f ∘ (chartAt (E n) z).symm) (chartAt (E n) z z) = 0 ↔ z = a ∨ z = b := by
  obtain ⟨hs, c, d, hcd, H⟩ := hf
  have hne : (univ : Set M).Nonempty := ⟨c, trivial⟩
  obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMaxOn hne hs.continuous.continuousOn
  obtain ⟨b, -, hb⟩ := isCompact_univ.exists_isMinOn hne hs.continuous.continuousOn
  have A (t : M) : f t ≤ f a := ha (mem_univ t)
  have B (t : M) : f b ≤ f t := hb (mem_univ t)
  have hab : f b < f a := by
    by_contra! hh
    obtain ⟨z, hzc, hzd⟩ := hm c d
    have hc := maxCrit (n := n) f (y := z) (mem_chart_source _ _) (z := z) (fun t => by linarith [A t, B z])
    exact ((H z).1.mp hc).elim hzc hzd
  have ac := (H a).1.mp (maxCrit f (y := a) (mem_chart_source _ _) A)
  have bc := (H b).1.mp (minCrit f b B)
  have hn : a ≠ b := fun h => (ne_of_lt hab) (congrArg f h).symm
  have hc (z : M) : fderiv ℝ (f ∘ (chartAt (E n) z).symm) (chartAt (E n) z z) = 0 ↔ z = a ∨ z = b := by
    rw [(H z).1]
    rcases ac with rfl | rfl <;> rcases bc with hh | hh
    · exact (hn hh.symm).elim
    · rw [hh]
    · rw [hh, or_comm]
    · exact (hn hh.symm).elim
  refine ⟨a,b,hn,?_,?_,hc⟩
  · intro t ht
    apply lt_of_le_of_ne (A t)
    intro h
    have ht' := (hc t).mp (maxCrit f (y := t) (mem_chart_source _ _) (h ▸ A))
    rcases ht' with rfl | rfl
    · exact ht rfl
    · exact (ne_of_lt hab) h
  · intro t ht
    apply lt_of_le_of_ne (B t)
    intro h
    have ht' := (hc t).mp (minCrit f t (h ▸ B))
    rcases ht' with rfl | rfl
    · exact (ne_of_lt hab) h
    · exact ht rfl

end Charts

private theorem sectionDeriv {n : ℕ} {g : E n × E n → D n} {a b : E n}
    (hg : ContDiffAt ℝ ∞ g (a,b)) :
    fderiv ℝ (fun w => g (a,w)) b =
      (fderiv ℝ g (a,b)).comp (ContinuousLinearMap.inr ℝ (E n) (E n)) := by
  have hd := (hg.differentiableAt (by simp)).hasFDerivAt
  have hi : HasFDerivAt (fun w : E n => (a,w)) (ContinuousLinearMap.inr ℝ (E n) (E n)) b := by
    simpa [ContinuousLinearMap.inr] using (hasFDerivAt_const a b).prodMk (hasFDerivAt_id b)
  exact (hd.comp b hi).fderiv

private theorem implicitSmooth {n : ℕ} {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [ChartedSpace (E n) A] [ChartedSpace (E n) B]
    {f : A → B} {a : A} (hf : ContinuousAt f a) {g : E n × E n → D n}
    (hg : ContDiffAt ℝ ∞ g (chartAt (E n) a a, chartAt (E n) (f a) (f a)))
    (hi : Function.Injective (fderiv ℝ (fun w => g (chartAt (E n) a a,w)) (chartAt (E n) (f a) (f a))))
    (he : ∀ᶠ x in 𝓝 a, g (chartAt (E n) a x, chartAt (E n) (f a) (f x)) = 0) :
    ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ f a := by
  let e := chartAt (E n) a
  let d := chartAt (E n) (f a)
  have ha : a ∈ e.source := mem_chart_source _ _
  have hb : f a ∈ d.source := mem_chart_source _ _
  have ht := e.map_source ha
  have hInv : ((fderiv ℝ g (e a,d (f a))).comp (ContinuousLinearMap.inr ℝ (E n) (E n))).IsInvertible := by
    rw [← sectionDeriv hg]
    exact invOfInj _ hi (finrank_euclideanSpace_fin.trans (dualDim n).symm)
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hq := hg.contDiffAt_implicitFunction hn hInv
  have hsol := hg.eventually_apply_eq_iff_implicitFunction hn hInv
  have hz := he.self_of_nhds
  have hes : ContinuousAt e.symm (e a) := e.symm.continuousAt ht
  have hab : e.symm (e a) = a := e.left_inv ha
  have hfe : ContinuousAt (f ∘ e.symm) (e a) := hf.comp_of_eq hes hab
  have hde : ContinuousAt (d ∘ f ∘ e.symm) (e a) := (d.continuousAt hb).comp_of_eq hfe (congrArg f hab)
  have hp : Tendsto (fun u => (u, d (f (e.symm u)))) (𝓝 (e a)) (𝓝 (e a,d (f a))) := by
    simpa only [Function.comp_apply, id_eq, hab] using (continuousAt_id.prodMk hde).tendsto
  have hv : ∀ᶠ u in 𝓝 (e a), u ∈ e.target := e.open_target.mem_nhds ht
  have hh : (fun u => d (f (e.symm u))) =ᶠ[𝓝 (e a)] hg.implicitFunction hn hInv := by
    filter_upwards [hp.eventually hsol, hes.tendsto.eventually (show ∀ᶠ x in 𝓝 (e.symm (e a)),
      g (e x, d (f x)) = 0 by simpa only [hab] using he), hv] with u hu hu' hut
    exact (hu.mp (by simpa only [e.right_inv hut, hz] using hu')).symm
  rw [contMDiffAt_iff]
  refine ⟨hf, ?_⟩
  exact (hq.congr_of_eventuallyEq hh).contDiffWithinAt

private noncomputable def pairing {n : ℕ} (A : E n →L[ℝ] E (n+1)) : E (n+1) →L[ℝ] D n :=
  ((ContinuousLinearMap.compL ℝ (E n) (E (n+1)) ℝ).flip A).comp (innerSL ℝ)

private theorem fdHeight {n : ℕ} {C : E n → E (n+1)} {u : E n}
    (h : DifferentiableAt ℝ C u) (v : E (n+1)) :
    fderiv ℝ (fun w => ⟪v, C w⟫) u = pairing (fderiv ℝ C u) v :=
  ((innerSL ℝ v).hasFDerivAt.comp u h.hasFDerivAt).fderiv

section Positive
variable {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

set_option maxHeartbeats 2000000 in
private theorem positive [Nontrivial (E n)] (F : M → E (n+1))
    (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (n+1)) ∞ F)
    (hheight : ∀ x : Sphere n, TwoPointMorse n (fun y => ⟪(x : E (n+1)), F y⟫)) :
    Nonempty (Diffeomorph 𝓘(ℝ, E n) 𝓘(ℝ, E n) M (Sphere n) ∞) := by
  classical
  let H : Sphere n → M → ℝ := fun x y => ⟪(x : E (n+1)), F y⟫
  let C (y : M) : E n → E (n+1) := F ∘ (chartAt (E n) y).symm
  let c (y : M) : E n := chartAt (E n) y y
  have hs (y : M) : ContDiffAt ℝ ∞ (C y) (c y) := chartSmooth hF y
    ((chartAt (E n) y).map_source (mem_chart_source _ _))
  let L (y : M) := pairing (fderiv ℝ (C y) (c y))
  have hL (y : M) (x : Sphere n) :
      fderiv ℝ (H x ∘ (chartAt (E n) y).symm) (c y) = L y x :=
    fdHeight ((hs y).differentiableAt (by simp)) x
  have hEx (x : Sphere n) := extremes (H x) (hheight x) (threePoints (n := n))
  choose G B hab hG hB hcrit using hEx
  have hGle (x : Sphere n) (t : M) : H x t ≤ H x (G x) := by
    by_cases h : t = G x
    · rw [h]
    · exact (hG x t h).le
  have hGuniq (x : Sphere n) (y : M) (hy : ∀ t, H x t ≤ H x y) : y = G x := by
    by_contra hh
    exact (not_lt_of_ge (hy (G x))) (hG x y hh)
  have chord (y t : M) (ht : t ≠ y) (v : E (n+1)) (hv : L y v = 0)
      (hz : ⟪v, F y - F t⟫ = 0) : v = 0 := by
    by_contra hne
    let x := unit v hne
    have hx : L y x = 0 := by change L y (‖v‖⁻¹ • v) = 0; rw [map_smul, hv, smul_zero]
    have hyt := (hcrit x y).mp ((hL y x).trans hx)
    have hE : H x y = H x t := by
      change ⟪‖v‖⁻¹ • v, F y⟫ = ⟪‖v‖⁻¹ • v, F t⟫
      rw [real_inner_smul_left, real_inner_smul_left]
      rw [inner_sub_right, sub_eq_zero] at hz
      rw [hz]
    rcases hyt with hy | hy
    · exact (ne_of_lt (hG x t (by rwa [← hy]))) (hy ▸ hE.symm)
    · exact (ne_of_lt (hB x t (by rwa [← hy]))) (hy ▸ hE)
  have normal_line (y : M) (x : Sphere n) (hx : L y x = 0) (t : M) (ht : t ≠ y)
      (v : E (n+1)) (hv : L y v = 0) :
      v = (⟪v, F y - F t⟫ / ⟪(x : E (n+1)), F y - F t⟫) • (x : E (n+1)) := by
    have hne : ⟪(x : E (n+1)), F y - F t⟫ ≠ 0 := by
      intro h
      have hzero := chord y t ht x hx h
      have := unitNorm x
      simp [hzero] at this
    apply sub_eq_zero.mp
    apply chord y t ht
    · simp [map_sub, map_smul, hv, hx]
    · rw [inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ hne, sub_self]
  have hbij : Function.Bijective G := by
    constructor
    · intro x w h
      obtain ⟨t, ht, _⟩ := threePoints (n := n) (G x) (G x)
      have hx : L (G x) x = 0 := (hL _ _).symm.trans ((hcrit x (G x)).mpr (Or.inl rfl))
      have hw : L (G x) w = 0 := by rw [h]; exact (hL _ _).symm.trans ((hcrit w (G w)).mpr (Or.inl rfl))
      have hp : 0 < ⟪(x : E (n+1)), F (G x) - F t⟫ := by
        rw [inner_sub_right]; exact sub_pos.mpr (hG x t ht)
      have hp' : 0 < ⟪(w : E (n+1)), F (G x) - F t⟫ := by
        rw [h, inner_sub_right]; exact sub_pos.mpr (hG w t (h ▸ ht))
      let s := ⟪(w : E (n+1)), F (G x) - F t⟫ / ⟪(x : E (n+1)), F (G x) - F t⟫
      have he : (w : E (n+1)) = s • (x : E (n+1)) := normal_line _ x hx t ht w hw
      have hn := congrArg norm he
      rw [unitNorm w, norm_smul, unitNorm x, mul_one, Real.norm_eq_abs,
        abs_of_pos (div_pos hp' hp)] at hn
      change 1 = s at hn
      exact Subtype.ext (by rw [he, ← hn, one_smul])
    · intro y
      have hni : ¬ Function.Injective (L y) := by
        intro hi
        have hh := LinearMap.finrank_le_finrank_of_injective (f := (L y).toLinearMap) hi
        rw [finrank_euclideanSpace_fin, dualDim] at hh
        omega
      obtain ⟨v, w, he, hne⟩ := Function.not_injective_iff.mp hni
      let z := unit (v - w) (sub_ne_zero.mpr hne)
      have hz : L y z = 0 := by
        change L y (‖v - w‖⁻¹ • (v - w)) = 0
        rw [map_smul, map_sub, he, sub_self, smul_zero]
      rcases (hcrit z y).mp ((hL y z).trans hz) with hy | hy
      · exact ⟨z, hy.symm⟩
      · refine ⟨-z, (hGuniq _ _ ?_).symm⟩
        intro t
        change ⟪-(z : E (n+1)), F t⟫ ≤ ⟪-(z : E (n+1)), F y⟫
        rw [inner_neg_left, inner_neg_left, neg_le_neg_iff]
        by_cases ht : t = y
        · rw [ht]
        · change H z y ≤ H z t
          rw [hy]
          exact (hB z t (by rwa [← hy])).le
  have hgraph : IsClosed {p : Sphere n × M | p.2 = G p.1} := by
    have eq : {p : Sphere n × M | p.2 = G p.1} = ⋂ t : M, {p | H p.1 t ≤ H p.1 p.2} := by
      ext p
      simp only [mem_setOf_eq, mem_iInter]
      exact ⟨fun h t => h.symm ▸ hGle p.1 t, hGuniq p.1 p.2⟩
    rw [eq]
    apply isClosed_iInter
    intro t
    exact isClosed_le (continuous_subtype_val.comp continuous_fst |>.inner continuous_const)
      (continuous_subtype_val.comp continuous_fst |>.inner (hF.continuous.comp continuous_snd))
  have hGC : Continuous G := by
    rw [continuous_iff_isClosed]
    intro s hs'
    have he : G ⁻¹' s = Prod.fst '' ({p : Sphere n × M | p.2 = G p.1} ∩ Prod.snd ⁻¹' s) := by
      ext x
      constructor
      · intro hx
        exact ⟨(x,G x), ⟨rfl,hx⟩, rfl⟩
      · rintro ⟨⟨x',y⟩, ⟨hy,hy'⟩, rfl⟩
        change y = G x' at hy
        change y ∈ s at hy'
        change G x' ∈ s
        exact hy ▸ hy'
    rw [he]
    exact isClosedMap_fst_of_compactSpace _ (hgraph.inter (hs'.preimage continuous_snd))
  let e := (Equiv.ofBijective G hbij).toHomeomorphOfContinuousClosed hGC hGC.isClosedMap
  have hEcoe : (e : Sphere n → M) = G := rfl
  let U (x : Sphere n) : E n → E (n+1) := fun w => ↑((chartAt (E n) x).symm w)
  let a (x : Sphere n) := chartAt (E n) x x
  letI : Fact (Module.finrank ℝ (E (n + 1)) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hsph : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (n+1)) ∞ (Subtype.val : Sphere n → E (n+1)) :=
    contMDiff_coe_sphere
  have hsU (x : Sphere n) : ContDiffAt ℝ ∞ (U x) (a x) := chartSmooth hsph x
    ((chartAt (E n) x).map_source (mem_chart_source _ _))
  have hU0 (x : Sphere n) : U x (a x) = x := by
    simp only [U, a, (chartAt (E n) x).left_inv (mem_chart_source _ _)]
  have hdU (x : Sphere n) : fderiv ℝ (U x) (a x) =
      mvfderiv 𝓘(ℝ, E n) (Subtype.val : Sphere n → E (n+1)) x := by
    rw [((hsph x).mdifferentiableAt (by simp)).mvfderiv]
    simp only [ModelWithCorners.range_eq_univ, fderivWithin_univ]
    rfl
  let sys (x : Sphere n) (y : M) (p : E n × E n) : D n :=
    pairing (fderiv ℝ (C y) p.2) (U x p.1)
  have hsSys (x : Sphere n) (y : M) : ContDiffAt ℝ ∞ (sys x y) (a x,c y) := by
    have hu : ContDiffAt ℝ ∞ (fun p : E n × E n => U x p.1) (a x,c y) :=
      (hsU x).comp (f := (Prod.fst : E n × E n → E n)) (g := U x) (a x,c y) contDiffAt_fst
    have hl : ContDiffAt ℝ ∞ (fun p : E n × E n => innerSL ℝ (U x p.1)) (a x,c y) :=
      (innerSL ℝ : E (n+1) →L[ℝ] (E (n+1) →L[ℝ] ℝ)).contDiff.contDiffAt.comp
        (f := fun p : E n × E n => U x p.1) (a x,c y) hu
    have hd : ContDiffAt ℝ ∞ (fun p : E n × E n => fderiv ℝ (C y) p.2) (a x,c y) :=
      ((hs y).fderiv_right (by simp)).comp (a x,c y) contDiffAt_snd
    exact hl.clm_comp hd
  have heSys (x : Sphere n) (y : M) (z : Sphere n) (hy : G z ∈ (chartAt (E n) y).source)
      (hx : z ∈ (chartAt (E n) x).source) :
      sys x y (chartAt (E n) x z, chartAt (E n) y (G z)) = 0 := by
    have hd : DifferentiableAt ℝ (C y) (chartAt (E n) y (G z)) :=
      (chartSmooth hF y ((chartAt (E n) y).map_source hy)).differentiableAt (by simp)
    change pairing (fderiv ℝ (C y) (chartAt (E n) y (G z)))
      (↑((chartAt (E n) x).symm (chartAt (E n) x z))) = 0
    rw [(chartAt (E n) x).left_inv hx, ← fdHeight hd]
    exact maxCrit (H z) hy (hGle z)
  have hGS : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ G := by
    intro x
    let y := G x
    apply implicitSmooth (hGC.continuousAt) (hsSys x y)
    · have hf : fderiv ℝ (fun w => sys x y (a x,w)) (c y) =
          fderiv ℝ (fderiv ℝ (H x ∘ (chartAt (E n) y).symm)) (c y) := by
        apply Filter.EventuallyEq.fderiv_eq
        filter_upwards [(chartAt (E n) y).open_target.mem_nhds
          ((chartAt (E n) y).map_source (mem_chart_source _ _))] with u hu
        change pairing (fderiv ℝ (C y) u) (U x (a x)) = _
        rw [hU0]
        exact (fdHeight ((chartSmooth hF y hu).differentiableAt (by simp)) _).symm
      rw [hf]
      obtain ⟨_, _, _, _, hm⟩ := hheight x
      exact (hm y).2 (maxCrit (H x) (mem_chart_source _ _) (hGle x))
    · filter_upwards [hGC.continuousAt.preimage_mem_nhds ((chartAt (E n) y).open_source.mem_nhds
        (mem_chart_source _ _)), (chartAt (E n) x).open_source.mem_nhds (mem_chart_source _ _)] with z hy hx
      exact heSys x y z hy hx
  have hIS : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ e.symm := by
    intro y
    let x := e.symm y
    have hy : G x = y := e.apply_symm_apply y
    have hcont : ContinuousAt e.symm y := e.symm.continuous.continuousAt
    apply implicitSmooth hcont (g := fun p => sys x y (p.2,p.1))
    · exact (hsSys x y).comp (c y,a x) (contDiffAt_snd.prodMk contDiffAt_fst)
    · change Function.Injective (fderiv ℝ ((L y) ∘ U x) (a x))
      rw [((L y).hasFDerivAt.comp (a x) ((hsU x).differentiableAt (by simp)).hasFDerivAt).fderiv]
      apply (injective_iff_map_eq_zero _).mpr
      intro w hw
      let v := fderiv ℝ (U x) (a x) w
      have hv : L y v = 0 := hw
      have hx : L y x = 0 := (hL y x).symm.trans ((hcrit x y).mpr (Or.inl hy.symm))
      obtain ⟨t, ht, _⟩ := threePoints (n := n) y y
      have hl := normal_line y x hx t ht v hv
      have htan : v ∈ (ℝ ∙ (x : E (n+1)))ᗮ := by
        rw [← range_mvfderiv_subtypeVal (n := n) x]
        exact ⟨w, by rw [← hdU]; rfl⟩
      have hz := Submodule.mem_orthogonal_singleton_iff_inner_right.mp htan
      have hxx : ⟪(x : E (n+1)), (x : E (n+1))⟫ = 1 := by rw [real_inner_self_eq_norm_sq, unitNorm, one_pow]
      have hsz : ⟪v, F y - F t⟫ / ⟪(x : E (n+1)), F y - F t⟫ = 0 := by
        have hz' := (congrArg (fun z : E (n+1) => ⟪(x : E (n+1)), z⟫) hl).symm.trans hz
        simpa only [inner_smul_right, hxx, mul_one] using hz'
      have hzero : v = 0 := by rw [hl, hsz, zero_smul]
      apply injective_mvfderiv_subtypeVal_sphere (n := n) x
      rw [← hdU]
      exact hzero.trans ((fderiv ℝ (U x) (a x)).map_zero).symm
    · filter_upwards [hcont.preimage_mem_nhds ((chartAt (E n) x).open_source.mem_nhds
        (mem_chart_source _ _)), (chartAt (E n) y).open_source.mem_nhds (mem_chart_source _ _)] with z hx hz
      have hez : G (e.symm z) = z := e.apply_symm_apply z
      simpa only [hez] using heSys x y (e.symm z) (hez.symm ▸ hz) hx
  exact ⟨⟨e.toEquiv.symm, hIS, hGS⟩⟩

end Positive

end MorseHeights

theorem OMA.solution : OMA.R_mo_366431_R1.H1 := by
  intro n M _ _ _ _ _ h
  obtain ⟨F, hF, hheight⟩ := h
  cases n with
  | zero =>
    let x := MorseHeights.unit (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (by simp)
    exact MorseHeights.zeroCase (hheight x)
  | succ n => exact MorseHeights.positive F hF hheight
