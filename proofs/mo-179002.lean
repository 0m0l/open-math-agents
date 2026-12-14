import OMAStatements.S_mo_179002
import Mathlib

open Filter Topology TopologicalSpace Set

namespace OMA179002

universe u

lemma exists_compact_clopen {X : Type u} [TopologicalSpace X] [LocallyCompactSpace X]
    (hb : IsTopologicalBasis {s : Set X | IsClopen s}) {x : X} {O : Set X} (hO : IsOpen O)
    (hx : x ∈ O) : ∃ U : Set X, IsClopen U ∧ IsCompact U ∧ x ∈ U ∧ U ⊆ O := by
  obtain ⟨K, hK, hxK, hKO⟩ := exists_compact_subset hO hx
  obtain ⟨U, hU, hxU, hUK⟩ := hb.exists_subset_of_mem_open hxK isOpen_interior
  exact ⟨U, hU, hK.of_isClosed_subset hU.isClosed (hUK.trans interior_subset), hxU,
    hUK.trans (interior_subset.trans hKO)⟩

lemma exists_height {X : Type u} [TopologicalSpace X] [LocallyCompactSpace X] [MetrizableSpace X]
    (hb : IsTopologicalBasis {s : Set X | IsClopen s}) (A B : Set X)
    (hAi : A.Infinite) (hAc : A.Countable) (hBi : B.Infinite) (hBc : B.Countable)
    (hA : ∀ x : X, ¬ AccPt x (𝓟 A)) (hB : ∀ x : X, ¬ AccPt x (𝓟 B)) :
    ∃ h : X → ℕ, Continuous h ∧ (∀ n, 1 ≤ n → IsCompact (h ⁻¹' {n})) ∧
      (∀ N, ∃ a ∈ A, N ≤ h a) ∧ (∀ N, ∃ b ∈ B, N ≤ h b) := by
  classical
  let _ : MetricSpace X := metrizableSpaceMetric X
  have hdisj : ∀ x, Disjoint (𝓝[≠] x) (𝓟 (A ∪ B)) := by
    intro x
    rw [← sup_principal, disjoint_sup_right]
    constructor
    · have := hA x
      rw [AccPt, not_neBot] at this
      exact disjoint_iff.2 this
    · have := hB x
      rw [AccPt, not_neBot] at this
      exact disjoint_iff.2 this
  obtain ⟨hDcl, hDdisc⟩ := isClosed_and_discrete_iff.2 hdisj
  have : DiscreteTopology ↥(A ∪ B) := isDiscrete_iff_discreteTopology.1 hDdisc
  obtain ⟨g, hg⟩ := Set.countable_iff_exists_injOn.1 (hAc.union hBc)
  obtain ⟨f, hf⟩ := ContinuousMap.exists_restrict_eq hDcl
    (⟨fun d : ↥(A ∪ B) => (g d : ℝ), continuous_of_discreteTopology⟩ : C(↥(A ∪ B), ℝ))
  have hfg : ∀ d ∈ A ∪ B, f d = g d := fun d hd => by
    have := congrArg (fun φ : C(↥(A ∪ B), ℝ) => φ ⟨d, hd⟩) hf
    simpa using this
  have hU : ∀ d : X, ∃ U : Set X, IsClopen U ∧ IsCompact U ∧ d ∈ U ∧
      U ⊆ f ⁻¹' (Metric.ball (f d) (1/3)) := fun d =>
    exists_compact_clopen hb (Metric.isOpen_ball.preimage f.continuous)
      (Metric.mem_ball_self (by norm_num))
  choose U hUclopen hUcomp hdU hUsub using hU
  have hfloor : ∀ d ∈ A ∪ B, ∀ x ∈ U d, ⌊f x + 1/2⌋₊ = g d := by
    intro d hd x hx
    have h1 := hUsub d hx
    rw [mem_preimage, Metric.mem_ball, Real.dist_eq, hfg d hd, abs_lt] at h1
    have h0 : (0:ℝ) ≤ g d := Nat.cast_nonneg _
    rw [Nat.floor_eq_iff (by linarith [h1.1])]
    constructor <;> linarith [h1.1, h1.2]
  have hclose : ∀ d ∈ A ∪ B, ∀ d' ∈ A ∪ B, ∀ x ∈ U d, ∀ y ∈ U d',
      dist (f x) (f y) < 1/3 → d = d' := by
    intro d hd d' hd' x hx y hy hxy
    apply hg hd hd'
    have h1 := hUsub d hx
    have h2 := hUsub d' hy
    rw [mem_preimage, Metric.mem_ball, Real.dist_eq, hfg d hd, abs_lt] at h1
    rw [mem_preimage, Metric.mem_ball, Real.dist_eq, hfg d' hd', abs_lt] at h2
    rw [Real.dist_eq, abs_lt] at hxy
    rcases lt_trichotomy (g d) (g d') with hlt | heq | hgt
    · have : (g d : ℝ) + 1 ≤ g d' := by exact_mod_cast hlt
      linarith [h1.1, h1.2, h2.1, h2.2, hxy.1, hxy.2]
    · exact heq
    · have : (g d' : ℝ) + 1 ≤ g d := by exact_mod_cast hgt
      linarith [h1.1, h1.2, h2.1, h2.2, hxy.1, hxy.2]
  set W : Set X := ⋃ d ∈ A ∪ B, U d with hW
  have hWclosed : IsClosed W := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    rw [mem_closure_iff_nhds] at hx
    have hO : f ⁻¹' Metric.ball (f x) (1/6) ∈ 𝓝 x :=
      f.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (by norm_num))
    obtain ⟨z, hzO, hzW⟩ := hx _ hO
    obtain ⟨d₀, hd₀, hzd₀⟩ := mem_iUnion₂.1 hzW
    by_contra hxW
    have hxU : x ∉ U d₀ := fun hmem => hxW (mem_biUnion hd₀ hmem)
    have hO' : f ⁻¹' Metric.ball (f x) (1/6) ∩ (U d₀)ᶜ ∈ 𝓝 x :=
      inter_mem hO ((hUclopen d₀).isClosed.isOpen_compl.mem_nhds hxU)
    obtain ⟨y, ⟨hyO, hyU⟩, hyW⟩ := hx _ hO'
    obtain ⟨d, hd, hyd⟩ := mem_iUnion₂.1 hyW
    have : d = d₀ := hclose d hd d₀ hd₀ y hyd z hzd₀ (by
      have h1 : dist (f y) (f x) < 1/6 := hyO
      have h2 : dist (f z) (f x) < 1/6 := hzO
      calc dist (f y) (f z) ≤ dist (f y) (f x) + dist (f z) (f x) := dist_triangle_right _ _ _
        _ < 1/3 := by linarith)
    exact hyU (this ▸ hyd)
  set h : X → ℕ := fun x => if x ∈ W then ⌊f x + 1/2⌋₊ + 1 else 0 with hh_def
  have hh : ∀ d ∈ A ∪ B, ∀ x ∈ U d, h x = g d + 1 := by
    intro d hd x hx
    have : x ∈ W := mem_biUnion hd hx
    simp only [hh_def, if_pos this, hfloor d hd x hx]
  have hh0 : ∀ x, x ∉ W → h x = 0 := fun x hx => if_neg hx
  have hcont : Continuous h := by
    rw [← IsLocallyConstant.iff_continuous, IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases hx : x ∈ W
    · obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.1 hx
      filter_upwards [(hUclopen d).isOpen.mem_nhds hxd] with y hy
      rw [hh d hd y hy, hh d hd x hxd]
    · filter_upwards [hWclosed.isOpen_compl.mem_nhds hx] with y hy
      rw [hh0 y hy, hh0 x hx]
  have hpos : ∀ x, 1 ≤ h x → ∃ d ∈ A ∪ B, x ∈ U d := by
    intro x hx
    by_contra hc
    have : x ∉ W := fun hxW => hc (by simpa using mem_iUnion₂.1 hxW)
    rw [hh0 x this] at hx
    omega
  refine ⟨h, hcont, ?_, ?_, ?_⟩
  · intro n hn
    by_cases hne : (h ⁻¹' {n}).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      rw [mem_preimage, mem_singleton_iff] at hx₀
      obtain ⟨d₀, hd₀, hxd₀⟩ := hpos x₀ (by omega)
      refine (hUcomp d₀).of_isClosed_subset (isClosed_singleton.preimage hcont) ?_
      intro x hx
      rw [mem_preimage, mem_singleton_iff] at hx
      obtain ⟨d, hd, hxd⟩ := hpos x (by omega)
      have e1 := hh d hd x hxd
      have e2 := hh d₀ hd₀ x₀ hxd₀
      have : d = d₀ := hg hd hd₀ (by omega)
      exact this ▸ hxd
    · rw [not_nonempty_iff_eq_empty.1 hne]; exact isCompact_empty
  · intro N
    obtain ⟨m, ⟨a, ha, rfl⟩, hm⟩ := (hAi.image (hg.mono subset_union_left)).exists_gt N
    exact ⟨a, ha, by rw [hh a (Or.inl ha) a (hdU a)]; omega⟩
  · intro N
    obtain ⟨m, ⟨b, hb', rfl⟩, hm⟩ := (hBi.image (hg.mono subset_union_right)).exists_gt N
    exact ⟨b, hb', by rw [hh b (Or.inr hb') b (hdU b)]; omega⟩

lemma key {X : Type u} [TopologicalSpace X] [LocallyCompactSpace X] [MetrizableSpace X]
    [TotallyDisconnectedSpace X] (h : X → ℕ) (hc : Continuous h)
    (hK : ∀ n, 1 ≤ n → IsCompact (h ⁻¹' {n})) (A B : Set X)
    (hA : ∀ N, ∃ a ∈ A, N ≤ h a) (hB : ∀ N, ∃ b ∈ B, N ≤ h b) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (e : X → Y),
      IsEmbedding e ∧
      (Set.range e)ᶜ.Countable ∧
      (Set.range e)ᶜ.Nonempty ∧
      (∀ y : Y, ¬ AccPt y (𝓟 (Set.range e)ᶜ)) ∧
      LocallyCompactSpace Y ∧
      MetrizableSpace Y ∧
      IsTopologicalBasis {s : Set Y | IsClopen s} ∧
      ∀ y ∈ (Set.range e)ᶜ, AccPt y (𝓟 (e '' A)) ∧ AccPt y (𝓟 (e '' B)) := by
  classical
  let _ : MetricSpace X := metrizableSpaceMetric X
  obtain ⟨c, -, -⟩ := hA 0
  obtain ⟨c', -, hc'⟩ := hA (h c + 1)
  set p : ℕ → X := fun n => if h c = n then c' else c with hp_def
  have hp : ∀ n, h (p n) ≠ n := by
    intro n
    by_cases hn : h c = n
    · simp only [hp_def, if_pos hn]; omega
    · simp only [hp_def, if_neg hn]; exact hn
  set Φ : X → ℕ → X := fun x n => if h x = n then x else p n with hΦ_def
  have hΦ1 : ∀ x, Φ x (h x) = x := fun x => if_pos rfl
  have hΦ2 : ∀ x n, h x ≠ n → Φ x n = p n := fun x n hn => if_neg hn
  have hΦc : Continuous Φ := by
    refine continuous_pi fun n => ?_
    have hcl : IsClopen {x | h x = n} := (isClopen_discrete {n}).preimage hc
    exact Continuous.if (fun a ha => by rw [hcl.frontier_eq] at ha; exact ha.elim)
      continuous_id continuous_const
  have hΦne : ∀ x, Φ x ≠ p := by
    intro x hx
    have := congrFun hx (h x)
    rw [hΦ1] at this
    exact hp (h x) (by rw [← this])
  have hΦinj : Function.Injective Φ := by
    intro x y hxy
    have := congrFun hxy (h x)
    rw [hΦ1] at this
    by_cases hyx : h y = h x
    · rw [← hyx, hΦ1] at this; exact this
    · rw [hΦ2 y (h x) hyx] at this
      exact absurd (congrArg h this).symm (hp (h x))
  have hΦind : IsInducing Φ := by
    rw [isInducing_iff_nhds]
    intro x
    refine le_antisymm hΦc.continuousAt.tendsto.le_comap ?_
    intro S hS
    have hS' : S ∩ h ⁻¹' {h x} ∈ 𝓝 x :=
      inter_mem hS (((isOpen_discrete {h x}).preimage hc).mem_nhds rfl)
    have : (fun y : ℕ → X => y (h x)) ⁻¹' (S ∩ h ⁻¹' {h x}) ∈ 𝓝 (Φ x) := by
      apply (continuous_apply (h x)).continuousAt.preimage_mem_nhds
      rw [hΦ1]; exact hS'
    refine mem_comap.2 ⟨_, this, ?_⟩
    intro z hz
    by_cases hzx : h z = h x
    · have hz' : Φ z (h x) = z := by rw [← hzx, hΦ1]
      rw [mem_preimage, mem_preimage, hz'] at hz
      exact hz.1
    · have hz' : Φ z (h x) = p (h x) := hΦ2 z (h x) hzx
      rw [mem_preimage, mem_preimage, hz'] at hz
      exact absurd hz.2 (hp (h x))
  have hΦtend : Tendsto Φ (comap h atTop) (𝓝 p) := by
    rw [tendsto_pi_nhds]
    intro n
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_comap.eventually (eventually_gt_atTop n)] with x hx
    exact (hΦ2 x n (by omega)).symm
  let S : Set (ℕ → X) := insert p (range Φ)
  let e : X → S := fun x => ⟨Φ x, mem_insert_of_mem _ (mem_range_self x)⟩
  let pt : S := ⟨p, mem_insert _ _⟩
  have he : IsEmbedding e := (IsEmbedding.mk hΦind hΦinj).codRestrict S _
  have hrange : (range e)ᶜ = {pt} := by
    ext y
    simp only [mem_compl_iff, mem_range, mem_singleton_iff]
    constructor
    · intro hy
      rcases y.2 with hy' | ⟨x, hx⟩
      · exact Subtype.ext hy'
      · exact absurd ⟨x, Subtype.ext hx⟩ hy
    · rintro rfl ⟨x, hx⟩
      exact hΦne x (congrArg Subtype.val hx)
  have hept : Tendsto e (comap h atTop) (𝓝 pt) := tendsto_subtype_rng.2 hΦtend
  have hopen : IsOpenEmbedding e :=
    ⟨he, by rw [← isClosed_compl_iff, hrange]; exact isClosed_singleton⟩
  have hacc : ∀ C : Set X, (∀ N, ∃ a ∈ C, N ≤ h a) → AccPt pt (𝓟 (e '' C)) := by
    intro C hC
    have : NeBot (comap h atTop ⊓ 𝓟 C) := by
      rw [inf_principal_neBot_iff]
      intro T hT
      obtain ⟨T', hT', hsub⟩ := mem_comap.1 hT
      obtain ⟨N, hN⟩ := mem_atTop_sets.1 hT'
      obtain ⟨a, ha, hNa⟩ := hC N
      exact ⟨a, hsub (hN _ hNa), ha⟩
    have ht : Tendsto e (comap h atTop ⊓ 𝓟 C) (𝓝[≠] pt ⊓ 𝓟 (e '' C)) := by
      refine tendsto_inf.2 ⟨?_, ?_⟩
      · refine tendsto_nhdsWithin_iff.2
          ⟨hept.mono_left inf_le_left, Eventually.of_forall fun x => ?_⟩
        intro hx
        exact hΦne x (congrArg Subtype.val hx)
      · exact tendsto_principal.2 (mem_inf_of_right (fun x hx => mem_image_of_mem e hx))
    exact ht.neBot
  have : WeaklyLocallyCompactSpace S := by
    refine ⟨fun y => ?_⟩
    by_cases hy : y ∈ range e
    · obtain ⟨x, rfl⟩ := hy
      obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
      exact ⟨e '' K, hK.image he.continuous, hopen.isOpenMap.image_mem_nhds hxK⟩
    · have hypt : y = pt := by
        have : y ∈ (range e)ᶜ := hy
        rw [hrange] at this
        exact this
      rw [hypt]
      refine ⟨insert pt (e '' {x | 1 ≤ h x}), ?_, ?_⟩
      · rw [isCompact_iff_ultrafilter_le_nhds']
        intro F hF
        by_cases hex : ∃ n, 1 ≤ n ∧ e '' (h ⁻¹' {n}) ∈ F
        · obtain ⟨n, hn, hnF⟩ := hex
          obtain ⟨y, hy, hFy⟩ :=
            ((hK n hn).image he.continuous).ultrafilter_le_nhds F (le_principal_iff.2 hnF)
          refine ⟨y, mem_insert_of_mem _ ?_, hFy⟩
          obtain ⟨x, hx, rfl⟩ := hy
          have hx' : h x = n := hx
          exact ⟨x, (show 1 ≤ h x by rw [hx']; exact hn), rfl⟩
        · have hex' : ∀ n, 1 ≤ n → e '' (h ⁻¹' {n}) ∉ F := fun n hn hmem => hex ⟨n, hn, hmem⟩
          refine ⟨pt, mem_insert _ _, ?_⟩
          intro T hT
          obtain ⟨T', hT', hsub⟩ := mem_comap.1 (hept hT)
          obtain ⟨N, hN⟩ := mem_atTop_sets.1 hT'
          have h1 : ∀ n ∈ Finset.Icc 1 N, (e '' (h ⁻¹' {n}))ᶜ ∈ F := fun n hn =>
            Ultrafilter.compl_mem_iff_notMem.2 (hex' n (Finset.mem_Icc.1 hn).1)
          have h2 := (Filter.biInter_finset_mem (Finset.Icc 1 N)).2 h1
          refine mem_of_superset (inter_mem hF h2) ?_
          rintro z ⟨hz1, hz2⟩
          rcases hz1 with rfl | ⟨x, hx, rfl⟩
          · exact mem_of_mem_nhds hT
          · apply hsub
            apply hN
            by_contra hlt
            have := mem_iInter₂.1 hz2 (h x) (Finset.mem_Icc.2 ⟨hx, by omega⟩)
            exact this ⟨x, rfl, rfl⟩
      · have hopen0 : IsOpen {y : S | h (y.1 0) ≠ 0} := by
          have hcont : Continuous fun y : S => h (y.1 0) :=
            hc.comp ((continuous_apply 0).comp continuous_subtype_val)
          exact (isOpen_discrete ({0}ᶜ : Set ℕ)).preimage hcont
        refine mem_of_superset (hopen0.mem_nhds (hp 0)) ?_
        intro z hz
        rcases z.2 with hz' | ⟨x, hx⟩
        · exact Or.inl (Subtype.ext hz')
        · refine Or.inr ⟨x, ?_, Subtype.ext hx⟩
          by_contra hlt
          have h0 : h x = 0 := by
            have : ¬ (1 ≤ h x) := hlt
            omega
          have h1 : Φ x 0 = x := by
            have := hΦ1 x
            rwa [h0] at this
          apply hz
          rw [← hx, h1]
          exact h0
  refine ⟨S, inferInstance, e, he, ?_, ?_, ?_, inferInstance, inferInstance,
    loc_compact_Haus_tot_disc_of_zero_dim, ?_⟩
  · rw [hrange]; exact countable_singleton _
  · rw [hrange]; exact singleton_nonempty _
  · intro y hy
    rw [hrange, accPt_iff_frequently] at hy
    by_cases hypt : y = pt
    · exact hy (Eventually.of_forall fun z hz => hz.1 (hz.2.trans hypt.symm))
    · refine hy ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hypt] with z hz hz'
      exact hz hz'.2
  · intro y hy
    rw [hrange] at hy
    rw [mem_singleton_iff.1 hy]
    exact ⟨hacc A hA, hacc B hB⟩

end OMA179002

theorem OMA.solution : type_of% @OMA.S_mo_179002.main := by
  intro X _ _ _ hb A B hAi hAc hBi hBc hA hB
  have : TotallySeparatedSpace X := totallySeparatedSpace_of_t0_of_basis_clopen hb
  obtain ⟨h, hc, hK, hhA, hhB⟩ := OMA179002.exists_height hb A B hAi hAc hBi hBc hA hB
  exact OMA179002.key h hc hK A B hhA hhB
