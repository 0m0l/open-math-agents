import OMAStatements.S_mo_423475
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open OMA.S_mo_423475
open Function Filter Module Set Topology MeasureTheory
open scoped Manifold ContDiff

section Helpers

private noncomputable def pairsToCLM (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
  let eF : (Fin 2 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm
  let D : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearEquiv
  let p (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ => ℝ) i).comp
      eF.symm.toContinuousLinearMap
  let e : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    { toFun := fun uv =>
        eF.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun i : Fin 2 => if i = 0 then D uv.1 else D uv.2)
      map_add' := fun uv₁ uv₂ => by
        ext x i
        fin_cases i <;> simp [eF]
      map_smul' := fun c uv => by
        ext x i
        fin_cases i <;> simp [eF]
      invFun := fun L => (D.symm ((p 0).comp L), D.symm ((p 1).comp L))
      left_inv := fun ⟨u, v⟩ => by
        have h0 : (p 0).comp (eF.toContinuousLinearMap.comp
            (ContinuousLinearMap.pi fun i : Fin 2 => if i = 0 then D u else D v)) = D u := by
          ext x; simp [eF, p]
        have h1 : (p 1).comp (eF.toContinuousLinearMap.comp
            (ContinuousLinearMap.pi fun i : Fin 2 => if i = 0 then D u else D v)) = D v := by
          ext x; simp [eF, p]
        simp only [h0, h1, D.symm_apply_apply]
      right_inv := fun L => by
        ext x i
        fin_cases i <;> simp [eF, p] }
  e.toContinuousLinearEquiv

private lemma exists_small_avoiding {n : ℕ} (hn : 1 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCU : C ⊆ U)
    {G : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2))}
    (hG : DifferentiableOn ℝ G U) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      ‖L‖ < ε ∧ L ∉ G '' C := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ψ := pairsToCLM n
  let Gtilde : E × E → E × E := fun uv => Ψ.symm (G uv.1)
  let S : Set (E × E) := C ×ˢ {0}
  let P : E × E →L[ℝ] E := ContinuousLinearMap.fst ℝ E E
  have hdiff : ∀ p ∈ S, HasFDerivWithinAt Gtilde
      (Ψ.symm.toContinuousLinearMap.comp ((fderiv ℝ G p.1).comp P)) S p := by
    intro p hp
    have hpU : p.1 ∈ U := hCU hp.1
    have hGu : DifferentiableAt ℝ G p.1 := (hG p.1 hpU).differentiableAt (hU.mem_nhds hpU)
    have h1 : HasFDerivAt (fun q : E × E => G (P q)) ((fderiv ℝ G p.1).comp P) p :=
      hGu.hasFDerivAt.comp p P.hasFDerivAt
    have h2 : HasFDerivAt Gtilde (Ψ.symm.toContinuousLinearMap.comp ((fderiv ℝ G p.1).comp P)) p :=
      Ψ.symm.toContinuousLinearMap.hasFDerivAt.comp p h1
    exact h2.hasFDerivWithinAt
  have hdet : ∀ p ∈ S,
      (Ψ.symm.toContinuousLinearMap.comp ((fderiv ℝ G p.1).comp P)).det = 0 := by
    intro p _
    let w : E := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
    have hw : w ≠ 0 := by
      intro h
      have := congr_fun (congr_arg (fun z : E => (z : Fin n → ℝ)) h) ⟨0, hn⟩
      simp [w] at this
    have hv0 : ((0 : E), w) ≠ 0 := fun h => hw (congr_arg Prod.snd h)
    have hvker : (Ψ.symm.toContinuousLinearMap.comp ((fderiv ℝ G p.1).comp P)) ((0 : E), w) = 0 := by
      simp [P]
    rw [ContinuousLinearMap.det]
    apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
    intro hker
    have hmem : ((0 : E), w) ∈ LinearMap.ker
        ((Ψ.symm.toContinuousLinearMap.comp ((fderiv ℝ G p.1).comp P)).toLinearMap) :=
      LinearMap.mem_ker.mpr hvker
    rw [hker] at hmem
    simp at hmem
    exact hw hmem
  let μ : Measure (E × E) := Measure.addHaar
  have hmeas : μ (Gtilde '' S) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ hdiff hdet
  let ΨL : (E × E) →L[ℝ] (E →L[ℝ] EuclideanSpace ℝ (Fin 2)) := Ψ.toContinuousLinearMap
  let c : ℝ := ‖ΨL‖ + 1
  have hc : 0 < c := by positivity
  let δ : ℝ := ε / c
  have hδ : 0 < δ := div_pos hε hc
  have hball_pos : 0 < μ (Metric.ball (0 : E × E) δ) :=
    Metric.measure_ball_pos μ 0 hδ
  have hnot : ¬ Metric.ball (0 : E × E) δ ⊆ Gtilde '' S := by
    intro hsub
    have hle := measure_mono (μ := μ) hsub
    rw [hmeas, nonpos_iff_eq_zero] at hle
    exact hball_pos.ne' hle
  obtain ⟨p, hp_ball, hp_not⟩ := Set.not_subset.mp hnot
  refine ⟨Ψ p, ?_, ?_⟩
  · have hp_norm : ‖p‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hp_ball
    calc ‖Ψ p‖ = ‖ΨL p‖ := rfl
      _ ≤ ‖ΨL‖ * ‖p‖ := ΨL.le_opNorm p
      _ < c * δ := by
          have h1 : ‖ΨL‖ < c := by simp [c]
          rcases eq_or_lt_of_le (norm_nonneg p) with h0 | _
          · rw [← h0, mul_zero]; positivity
          · exact mul_lt_mul' (le_of_lt h1) hp_norm (norm_nonneg p) hc
      _ = ε := mul_div_cancel₀ ε hc.ne'
  · rintro ⟨x, hxC, hxL⟩
    apply hp_not
    refine ⟨(x, 0), ⟨hxC, rfl⟩, ?_⟩
    simp [Gtilde, hxL]

private lemma countable_of_smoothBumpCovering {n : ℕ} {M : Type} [TopologicalSpace M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {ι : Type} (fs : SmoothBumpCovering ι (𝓡 n) M univ) : Countable ι := by
  obtain ⟨B, hBc, -, hBb⟩ := TopologicalSpace.exists_countable_basis M
  have hpick : ∀ i : ι, ∃ b ∈ B, b.Nonempty ∧ b ⊆ support (fs i) := by
    intro i
    obtain ⟨x, hx⟩ := (fs i).nonempty_support
    obtain ⟨b, hbB, hxb, hbs⟩ := hBb.mem_nhds_iff.mp ((fs i).isOpen_support.mem_nhds hx)
    exact ⟨b, hbB, ⟨x, hxb⟩, hbs⟩
  choose b hbB hbne hbsub using hpick
  have hfin : ∀ s ∈ B, {i : ι | b i = s}.Finite := by
    intro s _
    by_cases hs : s.Nonempty
    · obtain ⟨x, hx⟩ := hs
      refine (fs.point_finite x).subset fun i hi => ?_
      exact hbsub i (hi.symm ▸ hx)
    · have hemp : {i : ι | b i = s} = ∅ := by
        ext i; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h; exact hs (h ▸ hbne i)
      rw [hemp]; exact Set.finite_empty
  have huniv : (Set.univ : Set ι) = ⋃ s ∈ B, {i : ι | b i = s} := by
    ext i; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    exact ⟨b i, hbB i, rfl⟩
  rw [countable_iff_exists_injective]
  have hcnt : (Set.univ : Set ι).Countable := by
    rw [huniv]
    exact hBc.biUnion fun s hs => (hfin s hs).countable
  exact (Set.countable_univ_iff.mp hcnt).exists_injective_nat

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_423475.main := by
  intro n hn M _ _ _ _ _
  classical
  by_cases hM : IsEmpty M
  · refine ⟨isEmptyElim, ?_, fun x => isEmptyElim x⟩
    intro x
    exact (hM.false x).elim
  rw [not_isEmpty_iff] at hM
  let E := EuclideanSpace ℝ (Fin n)
  let F := EuclideanSpace ℝ (Fin 2)
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨ι, fs, -⟩ := SmoothBumpCovering.exists_isSubordinate (𝓡 n) isClosed_univ
    (fun (x : M) _ => (chartAt E x).open_source.mem_nhds (mem_chart_source E x))
  have : Countable ι := countable_of_smoothBumpCovering fs
  obtain ⟨idx, hidx⟩ := Countable.exists_injective_nat ι
  let U : ι → Set M := fun i => {x : M | fs i =ᶠ[𝓝 x] 1}
  have hUopen : ∀ i, IsOpen (U i) := by
    intro i
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨W, hWprop, hWopen, hWmem⟩ := eventually_nhds_iff.mp hx
    exact mem_of_superset (hWopen.mem_nhds hWmem) fun y hy =>
      eventually_nhds_iff.mpr ⟨W, hWprop, hWopen, hy⟩
  have hUsub : ∀ i, U i ⊆ support (fs i) := by
    intro i x hx
    have h1 : fs i x = 1 := hx.eq_of_nhds
    simp [h1]
  have hUfin : ∀ x ∈ (Set.univ : Set M), {i | x ∈ U i}.Finite := fun x _ =>
    (fs.point_finite x).subset fun i hi => hUsub i hi
  have hUcov : (Set.univ : Set M) ⊆ ⋃ i, U i := fun x _ =>
    mem_iUnion.mpr ⟨fs.ind x trivial, fs.eventuallyEq_one x trivial⟩
  obtain ⟨K₀, hK₀cov, hK₀cl, hK₀sub⟩ :=
    exists_subset_iUnion_closed_subset isClosed_univ hUopen hUfin hUcov
  have hK₀comp : ∀ i, IsCompact (K₀ i) := fun i =>
    (fs i).hasCompactSupport.of_isClosed_subset (hK₀cl i)
      ((hK₀sub i).trans ((hUsub i).trans subset_closure))
  let toIdx : ℕ → Option ι := fun k =>
    if h : ∃ i, idx i = k then some h.choose else none
  let K : ℕ → Set M := fun k => match toIdx k with | none => ∅ | some i => K₀ i
  let ψ : ℕ → M → E := fun k x => match toIdx k with
    | none => 0
    | some i => fs i x • extChartAt (𝓡 n) (fs.c i) x
  let ch : ℕ → M := fun k => match toIdx k with
    | none => Classical.arbitrary M
    | some i => fs.c i
  let eChart : ℕ → PartialEquiv M E := fun k => extChartAt (𝓡 n) (ch k)
  let Eset : ℕ → Set E := fun k => eChart k '' K k
  have hK_cov : (Set.univ : Set M) ⊆ ⋃ k, K k := by
    intro x _
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hK₀cov trivial)
    refine mem_iUnion.mpr ⟨idx i, ?_⟩
    have hto : toIdx (idx i) = some i := by
      have hex : ∃ j, idx j = idx i := ⟨i, rfl⟩
      have h1 : toIdx (idx i) = some hex.choose := by dsimp [toIdx]; exact dif_pos hex
      rw [hidx hex.choose_spec] at h1
      exact h1
    simp only [K, hto]
    exact hi
  have hK_sub_source : ∀ k, K k ⊆ (eChart k).source := by
    intro k x hx
    cases hto : toIdx k with
    | none => simp [K, hto] at hx
    | some i =>
        simp only [K, hto] at hx
        have h1 : fs i x = 1 := (hK₀sub i hx).eq_of_nhds
        show x ∈ (extChartAt (𝓡 n) (ch k)).source
        rw [show ch k = fs.c i by simp [ch, hto]]
        exact fs.mem_extChartAt_source_of_eq_one h1
  have hK_comp : ∀ k, IsCompact (K k) := by
    intro k
    cases hto : toIdx k with
    | none => simp [K, hto]
    | some i => simp [K, hto, hK₀comp i]
  have hEset_sub : ∀ k, Eset k ⊆ (eChart k).target := fun k =>
    (image_mono (hK_sub_source k)).trans (eChart k).image_source_eq_target.subset
  have hEset_comp : ∀ k, IsCompact (Eset k) := fun k =>
    (hK_comp k).image_of_continuousOn
      ((continuousOn_extChartAt (ch k)).mono (hK_sub_source k))
  have hψ_smooth : ∀ k, ContMDiff (𝓡 n) (𝓡 n) ∞ (ψ k) := by
    intro k
    cases hto : toIdx k with
    | none =>
        have : ψ k = fun _ => 0 := by ext x; simp [ψ, hto]
        rw [this]; exact contMDiff_const
    | some i =>
        have : ψ k = fun x => fs i x • extChartAt (𝓡 n) (fs.c i) x := by
          ext x; simp [ψ, hto]
        rw [this]
        exact (fs i).contMDiff_smul contMDiffOn_extChartAt
  have hψ_ev : ∀ k, ∀ x ∈ K k, ψ k =ᶠ[𝓝 x] eChart k := by
    intro k x hx
    cases hto : toIdx k with
    | none => simp [K, hto] at hx
    | some i =>
        simp only [K, hto] at hx
        have hev : fs i =ᶠ[𝓝 x] 1 := hK₀sub i hx
        filter_upwards [hev] with y hy
        simp [ψ, eChart, ch, hto, hy]
  have hψ_locfin : LocallyFinite fun k => support (ψ k) := by
    intro x
    obtain ⟨W, hWx, hW⟩ := fs.locallyFinite x
    refine ⟨W, hWx, ?_⟩
    refine (hW.image idx).subset ?_
    rintro k ⟨y, hy⟩
    obtain ⟨hyψ, hyW⟩ := hy
    cases hto : toIdx k with
    | none =>
        change ψ k y ≠ 0 at hyψ
        simp [ψ, hto] at hyψ
    | some i =>
        have hne : fs i y ≠ 0 := by
          intro h0
          change ψ k y ≠ 0 at hyψ
          simp [ψ, hto, h0] at hyψ
        have hik : idx i = k := by
          by_cases hex : ∃ j, idx j = k
          · have hchoose : toIdx k = some hex.choose := by dsimp [toIdx]; exact dif_pos hex
            rw [hto] at hchoose
            cases hchoose
            exact hex.choose_spec
          · have hnone : toIdx k = none := by dsimp [toIdx]; exact dif_neg hex
            rw [hnone] at hto
            cases hto
        exact ⟨i, ⟨y, hne, hyW⟩, hik⟩
  have hcomp_smooth : ∀ (g : M → F), ContMDiff (𝓡 n) (𝓡 2) ∞ g → ∀ k,
      ContDiffOn ℝ ∞ (g ∘ (eChart k).symm) (eChart k).target := by
    intro g hg k
    have h1 : ContMDiffOn (𝓡 n) (𝓡 2) ∞ (g ∘ (eChart k).symm) (eChart k).target :=
      hg.comp_contMDiffOn (contMDiffOn_extChartAt_symm (ch k))
    exact contMDiffOn_iff_contDiffOn.mp h1
  have hψ_comp_smooth : ∀ k r, ContDiffOn ℝ ∞ (ψ k ∘ (eChart r).symm) (eChart r).target := by
    intro k r
    exact contMDiffOn_iff_contDiffOn.mp
      ((hψ_smooth k).comp_contMDiffOn (contMDiffOn_extChartAt_symm (ch r)))
  have hψ_fderiv_self : ∀ k, ∀ y ∈ Eset k,
      fderiv ℝ (ψ k ∘ (eChart k).symm) y = ContinuousLinearMap.id ℝ E := by
    intro k y hy
    obtain ⟨x, hxK, rfl⟩ := hy
    have hev : ψ k ∘ (eChart k).symm =ᶠ[𝓝 (eChart k x)] id := by
      have hxs : x ∈ (eChart k).source := hK_sub_source k hxK
      have hyt : eChart k x ∈ (eChart k).target := (eChart k).map_source hxs
      have hmap : Tendsto (eChart k).symm (𝓝 (eChart k x)) (𝓝 x) := by
        have ht := ((continuousOn_extChartAt_symm (ch k)).continuousAt
          ((isOpen_extChartAt_target (ch k)).mem_nhds hyt)).tendsto
        change Tendsto (eChart k).symm (𝓝 (eChart k x)) (𝓝 ((eChart k).symm (eChart k x))) at ht
        rwa [(eChart k).left_inv hxs] at ht
      have hev1 : ψ k ∘ (eChart k).symm =ᶠ[𝓝 (eChart k x)] eChart k ∘ (eChart k).symm :=
        hmap.eventually (hψ_ev k x hxK)
      have hev2 : eChart k ∘ (eChart k).symm =ᶠ[𝓝 (eChart k x)] id := by
        filter_upwards [(isOpen_extChartAt_target (ch k)).mem_nhds hyt] with z hz
        exact (eChart k).right_inv hz
      exact hev1.trans hev2
    rw [hev.fderiv_eq]
    exact fderiv_fun_id
  let fPart : ∀ {k : ℕ}, (Fin k → (E →L[ℝ] F)) → M → F := fun {k} L x =>
    ∑ j : Fin k, L j (ψ j.1 x)
  have hfPart_smooth : ∀ {k : ℕ} (L : Fin k → (E →L[ℝ] F)),
      ContMDiff (𝓡 n) (𝓡 2) ∞ (fPart L) := by
    intro k L
    change ContMDiff (𝓡 n) (𝓡 2) ∞ (fun x => ∑ j : Fin k, L j (ψ j.1 x))
    exact ContMDiff.sum fun j _ => (L j).contDiff.contMDiff.comp (hψ_smooth j.1)
  let Good : ∀ (k : ℕ), (Fin k → (E →L[ℝ] F)) → (Fin k → ℝ) → Prop := fun k L m =>
    (∀ j : Fin k, 0 < m j) ∧
    (∀ j : Fin k, ∀ y ∈ Eset j.1,
      m j ≤ ‖fderiv ℝ ((fun x => ∑ r : Fin (j.1 + 1),
        L ⟨r.1, Nat.lt_of_lt_of_le r.isLt j.isLt⟩ (ψ r.1 x)) ∘ (eChart j.1).symm) y‖) ∧
    (∀ (j r : Fin k), r.1 < j.1 → ∀ y ∈ Eset r.1,
      ‖fderiv ℝ ((L j ∘ ψ j.1) ∘ (eChart r.1).symm) y‖ ≤ m r / 2 ^ (j.1 + 1))
  have step : ∀ (k : ℕ) (L : Fin k → (E →L[ℝ] F)) (m : Fin k → ℝ), Good k L m →
      ∃ (Lk : E →L[ℝ] F) (mk : ℝ), Good (k + 1) (Fin.snoc L Lk) (Fin.snoc m mk) := by
    intro k L m ⟨hmpos, hmlb, hmub⟩
    have hC : ∀ r : Fin k, ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Eset r.1,
        ‖fderiv ℝ (ψ k ∘ (eChart r.1).symm) y‖ ≤ C := by
      intro r
      by_cases hne : (Eset r.1).Nonempty
      · have hcont : ContinuousOn (fun y => ‖fderiv ℝ (ψ k ∘ (eChart r.1).symm) y‖) (Eset r.1) := by
          have hs := ((hψ_comp_smooth k r.1).continuousOn_fderivWithin
            ((isOpen_extChartAt_target (ch r.1)).uniqueDiffOn) (by simp)).mono (hEset_sub r.1)
          have hcongr : ContinuousOn (fun y => fderiv ℝ (ψ k ∘ (eChart r.1).symm) y) (Eset r.1) := by
            refine hs.congr fun y hy => ?_
            exact (fderivWithin_of_isOpen (isOpen_extChartAt_target (ch r.1)) (hEset_sub r.1 hy)).symm
          exact hcongr.norm
        obtain ⟨y₀, _, hy₀⟩ := (hEset_comp r.1).exists_isMaxOn hne hcont
        refine ⟨max ‖fderiv ℝ (ψ k ∘ (eChart r.1).symm) y₀‖ 0, le_max_right _ _, fun y hy => ?_⟩
        exact (hy₀ hy).trans (le_max_left _ _)
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨0, le_rfl, fun y hy => by simp [hne] at hy⟩
    choose C hC0 hCb using hC
    let ε : ℝ := if hk : k = 0 then 1 else
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩)
        (fun r : Fin k => m r / (2 ^ (k + 1) * (C r + 1)))
    have hε : 0 < ε := by
      by_cases hk : k = 0
      · simp [ε, hk]
      · simp only [ε, dif_neg hk, Finset.lt_inf'_iff, Finset.mem_univ, forall_true_left]
        intro r
        have := hmpos r
        have := hC0 r
        positivity
    have hε_le : ∀ r : Fin k, ε * (C r + 1) ≤ m r / 2 ^ (k + 1) := by
      intro r
      have hk : k ≠ 0 := Nat.ne_zero_of_lt r.isLt
      have h1 : ε ≤ m r / (2 ^ (k + 1) * (C r + 1)) := by
        simp only [ε, dif_neg hk]
        exact Finset.inf'_le _ (Finset.mem_univ r)
      have hCr : 0 < C r + 1 := by linarith [hC0 r]
      calc ε * (C r + 1) ≤ (m r / (2 ^ (k + 1) * (C r + 1))) * (C r + 1) :=
            mul_le_mul_of_nonneg_right h1 hCr.le
        _ = m r / 2 ^ (k + 1) := by field_simp
    let G : E → (E →L[ℝ] F) := fun y => - fderiv ℝ (fPart L ∘ (eChart k).symm) y
    have hG_diff : DifferentiableOn ℝ G (eChart k).target := by
      have hsm : ContDiffOn ℝ ∞ (fPart L ∘ (eChart k).symm) (eChart k).target :=
        hcomp_smooth (fPart L) (hfPart_smooth L) k
      have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (fPart L ∘ (eChart k).symm)) (eChart k).target := by
        have h1 := (hsm.fderivWithin (isOpen_extChartAt_target (ch k)).uniqueDiffOn (m := ∞) (by simp))
        refine h1.congr fun y hy => ?_
        exact (fderivWithin_of_isOpen (isOpen_extChartAt_target (ch k)) hy).symm
      exact (hfd.differentiableOn (by simp)).neg
    obtain ⟨Lk, hLk_norm, hLk_not⟩ :=
      exists_small_avoiding hn (isOpen_extChartAt_target (ch k)) (hEset_sub k) hG_diff hε
    have hsum_fderiv : ∀ y ∈ Eset k,
        fderiv ℝ ((fPart (Fin.snoc L Lk)) ∘ (eChart k).symm) y =
          fderiv ℝ (fPart L ∘ (eChart k).symm) y + Lk := by
      intro y hy
      have hfun : (fPart (Fin.snoc L Lk)) ∘ (eChart k).symm =
          fun z => (fPart L ∘ (eChart k).symm) z + (Lk ∘ (ψ k ∘ (eChart k).symm)) z := by
        ext z
        simp only [Function.comp_apply, fPart, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
          Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
      rw [hfun]
      have hyT : y ∈ (eChart k).target := hEset_sub k hy
      have hd1 : DifferentiableAt ℝ (fPart L ∘ (eChart k).symm) y :=
        ((hcomp_smooth (fPart L) (hfPart_smooth L) k).differentiableOn (by simp) y hyT).differentiableAt
          ((isOpen_extChartAt_target (ch k)).mem_nhds hyT)
      have hd2 : DifferentiableAt ℝ (ψ k ∘ (eChart k).symm) y :=
        ((hψ_comp_smooth k k).differentiableOn (by simp) y hyT).differentiableAt
          ((isOpen_extChartAt_target (ch k)).mem_nhds hyT)
      have hd3 : DifferentiableAt ℝ (Lk ∘ (ψ k ∘ (eChart k).symm)) y :=
        Lk.differentiableAt.comp y hd2
      rw [fderiv_fun_add hd1 hd3, fderiv_comp y Lk.differentiableAt hd2, Lk.fderiv,
        hψ_fderiv_self k y hy, ContinuousLinearMap.comp_id]
    have hne0 : ∀ y ∈ Eset k, fderiv ℝ ((fPart (Fin.snoc L Lk)) ∘ (eChart k).symm) y ≠ 0 := by
      intro y hy h0
      rw [hsum_fderiv y hy] at h0
      apply hLk_not
      refine ⟨y, hy, ?_⟩
      simp only [G]
      exact (eq_neg_of_add_eq_zero_right h0).symm
    have hmk_ex : ∃ mk : ℝ, 0 < mk ∧
        ∀ y ∈ Eset k, mk ≤ ‖fderiv ℝ ((fPart (Fin.snoc L Lk)) ∘ (eChart k).symm) y‖ := by
      by_cases hne : (Eset k).Nonempty
      · have hcont : ContinuousOn
            (fun y => ‖fderiv ℝ ((fPart (Fin.snoc L Lk)) ∘ (eChart k).symm) y‖) (Eset k) := by
          have hsm := hcomp_smooth (fPart (Fin.snoc L Lk)) (hfPart_smooth (Fin.snoc L Lk)) k
          have hs := (hsm.continuousOn_fderivWithin
            ((isOpen_extChartAt_target (ch k)).uniqueDiffOn) (by simp)).mono (hEset_sub k)
          refine (hs.congr fun y hy => ?_).norm
          exact (fderivWithin_of_isOpen (isOpen_extChartAt_target (ch k)) (hEset_sub k hy)).symm
        obtain ⟨y₀, hy₀mem, hy₀min⟩ := (hEset_comp k).exists_isMinOn hne hcont
        refine ⟨‖fderiv ℝ ((fPart (Fin.snoc L Lk)) ∘ (eChart k).symm) y₀‖,
          norm_pos_iff.mpr (hne0 y₀ hy₀mem), fun y hy => hy₀min hy⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨1, one_pos, fun y hy => by simp [hne] at hy⟩
    obtain ⟨mk, hmk_pos, hmk_lb⟩ := hmk_ex
    refine ⟨Lk, mk, ?_, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simpa using hmk_pos
      · intro r; simpa using hmpos r
    · intro j y hy
      refine Fin.lastCases (fun y hy => ?_) (fun r y hy => ?_) j y hy
      · simp only [Fin.snoc_last, Fin.val_last]
        have hsum_eq : (fun x => ∑ s : Fin (k + 1),
            (Fin.snoc L Lk : Fin (k + 1) → (E →L[ℝ] F))
              ⟨s.1, Nat.lt_of_lt_of_le s.isLt (Fin.last k).isLt⟩ (ψ s.1 x)) =
            fPart (Fin.snoc L Lk) := by
          funext z; rfl
        rw [hsum_eq]
        exact hmk_lb y hy
      · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
        have hsum_eq : (fun x => ∑ s : Fin (r.1 + 1),
            (Fin.snoc L Lk : Fin (k + 1) → (E →L[ℝ] F))
              ⟨s.1, Nat.lt_of_lt_of_le s.isLt r.castSucc.isLt⟩ (ψ s.1 x)) =
            (fun x => ∑ s : Fin (r.1 + 1),
              L ⟨s.1, Nat.lt_of_lt_of_le s.isLt r.isLt⟩ (ψ s.1 x)) := by
          funext z
          refine Finset.sum_congr rfl fun s _ => ?_
          have hslt : s.1 < k := Nat.lt_of_lt_of_le s.isLt r.isLt
          have hsn : (⟨s.1, Nat.lt_of_lt_of_le s.isLt r.castSucc.isLt⟩ : Fin (k + 1)) =
              (⟨s.1, hslt⟩ : Fin k).castSucc := rfl
          rw [hsn, Fin.snoc_castSucc]
        rw [hsum_eq]
        exact hmlb r y hy
    · intro j r hrj y hy
      refine Fin.lastCases (fun r hrj y hy => ?_) (fun j' r hrj y hy => ?_) j r hrj y hy
      · have hrk : r.1 < k := hrj
        let r' : Fin k := ⟨r.1, hrk⟩
        have hr_eq : r = r'.castSucc := Fin.ext rfl
        rw [hr_eq]
        simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last, Fin.val_castSucc]
        have hyT : y ∈ (eChart r'.1).target := hEset_sub r'.1 hy
        have hd : DifferentiableAt ℝ (ψ k ∘ (eChart r'.1).symm) y :=
          ((hψ_comp_smooth k r'.1).differentiableOn (by simp) y hyT).differentiableAt
            ((isOpen_extChartAt_target (ch r'.1)).mem_nhds hyT)
        have hcomp_eq : (Lk ∘ ψ k) ∘ (eChart r'.1).symm = Lk ∘ (ψ k ∘ (eChart r'.1).symm) := rfl
        rw [hcomp_eq, fderiv_comp y Lk.differentiableAt hd, Lk.fderiv]
        calc ‖Lk.comp (fderiv ℝ (ψ k ∘ (eChart r'.1).symm) y)‖
            ≤ ‖Lk‖ * ‖fderiv ℝ (ψ k ∘ (eChart r'.1).symm) y‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ε * (C r' + 1) := by
              refine mul_le_mul hLk_norm.le ?_ (norm_nonneg _) hε.le
              linarith [hCb r' y hy]
          _ ≤ m r' / 2 ^ (k + 1) := hε_le r'
      · have hrlt : r.1 < j'.1 := hrj
        let r' : Fin k := ⟨r.1, lt_trans hrlt j'.isLt⟩
        have hr_eq : r = r'.castSucc := Fin.ext rfl
        rw [hr_eq]
        simpa [Fin.snoc_castSucc] using hmub j' r' hrlt y hy
  let seq : ∀ k : ℕ, Σ' (L : Fin k → (E →L[ℝ] F)) (m : Fin k → ℝ), Good k L m :=
    Nat.rec ⟨Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
      fun j => Fin.elim0 j⟩
      (fun k st =>
        let ex := step k st.1 st.2.1 st.2.2
        ⟨Fin.snoc st.1 ex.choose, Fin.snoc st.2.1 ex.choose_spec.choose,
          ex.choose_spec.choose_spec⟩)
  let L : ℕ → (E →L[ℝ] F) := fun k => (seq (k + 1)).1 (Fin.last k)
  let m : ℕ → ℝ := fun k => (seq (k + 1)).2.1 (Fin.last k)
  have hseq_L : ∀ k (j : Fin k), (seq k).1 j = L j.1 := by
    intro k
    induction k with
    | zero => intro j; exact Fin.elim0 j
    | succ k ih =>
        intro j
        refine Fin.lastCases rfl (fun r => ?_) j
        simp only [seq, Fin.snoc_castSucc, Fin.val_castSucc]
        exact ih r
  have hseq_m : ∀ k (j : Fin k), (seq k).2.1 j = m j.1 := by
    intro k
    induction k with
    | zero => intro j; exact Fin.elim0 j
    | succ k ih =>
        intro j
        refine Fin.lastCases rfl (fun r => ?_) j
        simp only [seq, Fin.snoc_castSucc, Fin.val_castSucc]
        exact ih r
  have hm_pos : ∀ k, 0 < m k := fun k => (seq (k + 1)).2.2.1 (Fin.last k)
  have hL_lb : ∀ j, ∀ y ∈ Eset j,
      m j ≤ ‖fderiv ℝ ((fun x => ∑ r ∈ Finset.range (j + 1), L r (ψ r x)) ∘ (eChart j).symm) y‖ := by
    intro j y hy
    have h := (seq (j + 1)).2.2.2.1 (Fin.last j) y hy
    have heq : (fun x => ∑ r : Fin ((Fin.last j).1 + 1),
        (seq (j + 1)).1 ⟨r.1, Nat.lt_of_lt_of_le r.isLt (Fin.last j).isLt⟩ (ψ r.1 x)) =
        fun x => ∑ r ∈ Finset.range (j + 1), L r (ψ r x) := by
      funext x
      simp only [Fin.val_last]
      have h1 : (∑ r : Fin (j + 1), (seq (j + 1)).1 ⟨r.1, r.isLt⟩ (ψ r.1 x)) =
          ∑ r : Fin (j + 1), L r.1 (ψ r.1 x) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hseq_L (j + 1)]
      rw [h1, Fin.sum_univ_eq_sum_range (fun r => L r (ψ r x)) (j + 1)]
    rw [heq] at h
    simpa [m, hseq_m (j + 1)] using h
  have hL_ub : ∀ j r, r < j → ∀ y ∈ Eset r,
      ‖fderiv ℝ ((L j ∘ ψ j) ∘ (eChart r).symm) y‖ ≤ m r / 2 ^ (j + 1) := by
    intro j r hrj y hy
    have h := (seq (j + 1)).2.2.2.2 (Fin.last j) ⟨r, Nat.lt_succ_of_lt hrj⟩ hrj y hy
    simpa [L, m, hseq_L (j + 1), hseq_m (j + 1)] using h
  let g : ℕ → M → F := fun k x => L k (ψ k x)
  let f : M → F := fun x => ∑ᶠ k : ℕ, g k x
  have hg_locfin : LocallyFinite fun k => support (g k) :=
    hψ_locfin.subset fun k x hx => fun h0 => hx (by simp [g, h0])
  have hg_smooth : ∀ k, ContMDiff (𝓡 n) (𝓡 2) ∞ (g k) := fun k =>
    (L k).contDiff.contMDiff.comp (hψ_smooth k)
  have hf_loc : ∀ x₀ : M, ∃ W ∈ 𝓝 x₀, ∃ S : Finset ℕ,
      (∀ k ∉ S, ∀ x ∈ W, g k x = 0) ∧ ∀ x ∈ W, f x = ∑ k ∈ S, g k x := by
    intro x₀
    obtain ⟨W, hWx, hWfin⟩ := hg_locfin x₀
    refine ⟨W, hWx, hWfin.toFinset, fun k hkS x hx => ?_, fun x hx => ?_⟩
    · by_contra hne
      apply hkS
      rw [Set.Finite.mem_toFinset]
      exact ⟨x, hne, hx⟩
    · refine finsum_eq_sum_of_support_subset _ fun k hk => ?_
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact ⟨x, hk, hx⟩
  have hf_smooth : ContMDiff (𝓡 n) (𝓡 2) ∞ f := by
    intro x₀
    obtain ⟨W, hWx, S, -, hW⟩ := hf_loc x₀
    have hS : ContMDiff (𝓡 n) (𝓡 2) ∞ (fun x => ∑ k ∈ S, g k x) :=
      ContMDiff.sum fun k _ => hg_smooth k
    exact (hS.contMDiffAt).congr_of_eventuallyEq (Filter.eventually_of_mem hWx hW)
  refine ⟨f, hf_smooth, fun x₀ => ?_⟩
  obtain ⟨j, hjK⟩ := mem_iUnion.mp (hK_cov trivial)
  obtain ⟨W, hWx, S, hW0, hW⟩ := hf_loc x₀
  let N : ℕ := max (j + 1) (S.sup id + 1)
  have hjN : j + 1 ≤ N := le_max_left _ _
  have hSN : ∀ k ∈ S, k < N := fun k hk =>
    Nat.lt_of_le_of_lt (Finset.le_sup (f := id) hk)
      (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
  have hf_eq_N : ∀ x ∈ W, f x = ∑ k ∈ Finset.range N, g k x := by
    intro x hx
    rw [hW x hx]
    refine Finset.sum_subset (fun k hk => Finset.mem_range.mpr (hSN k hk)) fun k _ hkS => ?_
    exact hW0 k hkS x hx
  let y₀ : E := eChart j x₀
  have hy₀E : y₀ ∈ Eset j := ⟨x₀, hjK, rfl⟩
  have hx₀s : x₀ ∈ (eChart j).source := hK_sub_source j hjK
  have hy₀t : y₀ ∈ (eChart j).target := (eChart j).map_source hx₀s
  have hmap : Tendsto (eChart j).symm (𝓝 y₀) (𝓝 x₀) := by
    have ht := ((continuousOn_extChartAt_symm (ch j)).continuousAt
      ((isOpen_extChartAt_target (ch j)).mem_nhds hy₀t)).tendsto
    change Tendsto (eChart j).symm (𝓝 y₀) (𝓝 ((eChart j).symm y₀)) at ht
    rwa [show (eChart j).symm y₀ = x₀ from (eChart j).left_inv hx₀s] at ht
  have hev_f : f ∘ (eChart j).symm =ᶠ[𝓝 y₀]
      (fun x => ∑ k ∈ Finset.range N, g k x) ∘ (eChart j).symm :=
    (hmap.eventually (Filter.eventually_of_mem hWx hf_eq_N))
  have hfd_eq : fderiv ℝ (f ∘ (eChart j).symm) y₀ =
      fderiv ℝ ((fun x => ∑ k ∈ Finset.range N, g k x) ∘ (eChart j).symm) y₀ :=
    hev_f.fderiv_eq
  let P₁ : E → F := (fun x => ∑ k ∈ Finset.range (j + 1), g k x) ∘ (eChart j).symm
  let P₂ : E → F := fun y => ∑ k ∈ Finset.Ico (j + 1) N, (g k ∘ (eChart j).symm) y
  have hsum_split : (fun x => ∑ k ∈ Finset.range N, g k x) ∘ (eChart j).symm = P₁ + P₂ := by
    ext y
    simp only [Function.comp_apply, Pi.add_apply, P₁, P₂]
    rw [← Finset.sum_range_add_sum_Ico _ hjN]
  have hd_g : ∀ k, DifferentiableAt ℝ (g k ∘ (eChart j).symm) y₀ := fun k =>
    ((hcomp_smooth (g k) (hg_smooth k) j).differentiableOn (by simp) y₀ hy₀t).differentiableAt
      ((isOpen_extChartAt_target (ch j)).mem_nhds hy₀t)
  have hd_P₁ : DifferentiableAt ℝ P₁ y₀ := by
    change DifferentiableAt ℝ (fun y => ∑ k ∈ Finset.range (j + 1), (g k ∘ (eChart j).symm) y) y₀
    exact DifferentiableAt.fun_sum fun k _ => hd_g k
  have hd_P₂ : DifferentiableAt ℝ P₂ y₀ :=
    DifferentiableAt.fun_sum fun k _ => hd_g k
  rw [hsum_split, fderiv_add hd_P₁ hd_P₂] at hfd_eq
  have hfd_P₂ : fderiv ℝ P₂ y₀ =
      ∑ k ∈ Finset.Ico (j + 1) N, fderiv ℝ (g k ∘ (eChart j).symm) y₀ :=
    fderiv_fun_sum fun k _ => hd_g k
  have hgeom : ∀ M : ℕ, ∑ k ∈ Finset.Ico (j + 1) M, (1 : ℝ) / 2 ^ (k + 1) ≤ 1 / 2 := by
    intro M
    have haux : ∀ M : ℕ, ∑ k ∈ Finset.Ico (j + 1) M, (1 : ℝ) / 2 ^ (k + 1) ≤
        1 / 2 ^ (j + 1) - (if j + 1 ≤ M then 1 / 2 ^ M else 1 / 2 ^ (j + 1)) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
          by_cases hM : j + 1 ≤ M
          · rw [Finset.sum_Ico_succ_top hM]
            have hM1 : j + 1 ≤ M + 1 := Nat.le_succ_of_le hM
            rw [if_pos hM] at ih
            rw [if_pos hM1]
            linarith [show (1 : ℝ) / 2 ^ M - 1 / 2 ^ (M + 1) = 1 / 2 ^ (M + 1) by ring]
          · have hM1 : ¬ j + 1 ≤ M + 1 ∨ j + 1 = M + 1 := by omega
            rcases hM1 with hno | heq
            · have : Finset.Ico (j + 1) (M + 1) = ∅ := Finset.Ico_eq_empty (by omega)
              simp [this, hno]
            · rw [← heq]
              simp
    refine (haux M).trans ?_
    have hpow : (1 : ℝ) / 2 ^ (j + 1) ≤ 1 / 2 := by
      rw [show (1 : ℝ) / 2 = 1 / 2 ^ 1 by norm_num]
      gcongr
      norm_num
      exact Nat.le_add_left 1 j
    split_ifs <;> linarith [show (0 : ℝ) ≤ 1 / 2 ^ M by positivity,
      show (0 : ℝ) ≤ 1 / 2 ^ (j + 1) by positivity]
  have hnorm_P₂ : ‖fderiv ℝ P₂ y₀‖ ≤ m j / 2 := by
    rw [hfd_P₂]
    calc ‖∑ k ∈ Finset.Ico (j + 1) N, fderiv ℝ (g k ∘ (eChart j).symm) y₀‖
        ≤ ∑ k ∈ Finset.Ico (j + 1) N, ‖fderiv ℝ (g k ∘ (eChart j).symm) y₀‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Ico (j + 1) N, m j / 2 ^ (k + 1) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hjk : j < k := (Finset.mem_Ico.mp hk).1
          exact hL_ub k j hjk y₀ hy₀E
      _ = m j * ∑ k ∈ Finset.Ico (j + 1) N, (1 : ℝ) / 2 ^ (k + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
      _ ≤ m j * (1 / 2) := mul_le_mul_of_nonneg_left (hgeom N) (hm_pos j).le
      _ = m j / 2 := by ring
  have hnorm_P₁ : m j ≤ ‖fderiv ℝ P₁ y₀‖ := hL_lb j y₀ hy₀E
  have hfd_ne : fderiv ℝ (f ∘ (eChart j).symm) y₀ ≠ 0 := by
    intro h0
    have hle : ‖fderiv ℝ P₁ y₀‖ ≤ ‖fderiv ℝ P₂ y₀‖ := by
      have : fderiv ℝ P₁ y₀ = - fderiv ℝ P₂ y₀ := by
        rw [h0] at hfd_eq
        exact eq_neg_of_add_eq_zero_left hfd_eq.symm
      rw [this, norm_neg]
    linarith [hm_pos j]
  intro hmf0
  apply hfd_ne
  have hmd_f : MDifferentiableAt (𝓡 n) (𝓡 2) f x₀ :=
    hf_smooth.mdifferentiableAt (by simp)
  have hmd_symm : MDifferentiableAt (𝓡 n) (𝓡 n) (eChart j).symm y₀ :=
    ((contMDiffOn_extChartAt_symm (n := ∞) (ch j)).contMDiffAt
      ((isOpen_extChartAt_target (ch j)).mem_nhds hy₀t)).mdifferentiableAt (by simp)
  have heq : (eChart j).symm y₀ = x₀ := (eChart j).left_inv hx₀s
  have hcomp_mf : mfderiv (𝓡 n) (𝓡 2) (f ∘ (eChart j).symm) y₀ =
      (mfderiv (𝓡 n) (𝓡 2) f ((eChart j).symm y₀)).comp
        (mfderiv (𝓡 n) (𝓡 n) (eChart j).symm y₀) :=
    mfderiv_comp y₀ (heq.symm ▸ hmd_f) hmd_symm
  have hmf0' : mfderiv (𝓡 n) (𝓡 2) f ((eChart j).symm y₀) = 0 := by
    rw [heq]
    exact hmf0
  have heq_mf : fderiv ℝ (f ∘ (eChart j).symm) y₀ =
      mfderiv (𝓡 n) (𝓡 2) (f ∘ (eChart j).symm) y₀ := by
    change fderiv ℝ (f ∘ (eChart j).symm) y₀ = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (f ∘ (eChart j).symm) y₀
    exact (mfderiv_eq_fderiv).symm
  rw [heq_mf, hcomp_mf, hmf0', ContinuousLinearMap.zero_comp]
  rfl
