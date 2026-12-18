import OMAStatements.S_mo_489065

open Set Filter Function Manifold
open scoped Topology Manifold ContDiff

namespace OMA.Mo489065Proof

section ConvexSelection

variable {B F N : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace N] [ChartedSpace B N] [IsManifold 𝓘(ℝ, B) ∞ N]
  [T2Space N] [SigmaCompactSpace N]

/-- Select a smooth fiber coordinate whose segment from the original coordinate stays in
the prescribed open set, on the closed set where the modification will take place. -/
private theorem fiberApprox {D K : Set N} (hD : IsOpen D) (hK : IsClosed K) (hKD : K ⊆ D)
    {u : N → F} (hu : ContinuousOn u D) {W : Set (N × F)} (hW : IsOpen W)
    (huW : ∀ x ∈ K, (x, u x) ∈ W) :
    ∃ b : N → F, ContMDiff 𝓘(ℝ, B) 𝓘(ℝ, F) ∞ b ∧
      ∀ x ∈ K, ∀ a ∈ Icc (0 : ℝ) 1, (x, u x + a • (b x - u x)) ∈ W := by
  classical
  -- Admissible balls at a point have a common center, so their union is convex.
  let S (x : N) : Set F := {z | (x, z) ∈ W}
  let T (x : N) : Set F := if x ∈ K then
      {z | ∃ r : ℝ, 0 < r ∧ Metric.ball (u x) r ⊆ S x ∧ z ∈ Metric.ball (u x) r}
    else univ
  have hT (x : N) : Convex ℝ (T x) := by
    by_cases hx : x ∈ K
    · simp only [T, if_pos hx]
      intro y ⟨r, hr, hrW, hyr⟩ z ⟨s, hs, hsW, hzs⟩ a b ha hb hab
      rcases le_total r s with hrs | hsr
      · exact ⟨s, hs, hsW, convex_ball (u x) s
          (Metric.ball_subset_ball hrs hyr) hzs ha hb hab⟩
      · exact ⟨r, hr, hrW, convex_ball (u x) r
          hyr (Metric.ball_subset_ball hsr hzs) ha hb hab⟩
    · simp [T, hx, convex_univ]
  obtain ⟨b, hb⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
      (n := (⊤ : ℕ∞)) 𝓘(ℝ, B) hT (fun x => by
    by_cases hx : x ∈ K
    · have h := hW.mem_nhds (huW x hx)
      rw [nhds_prod_eq] at h
      obtain ⟨V, hV, Q, hQ, hVQ⟩ := mem_prod_iff.mp h
      obtain ⟨r, hr, hrQ⟩ := Metric.mem_nhds_iff.mp hQ
      have hc := hu.continuousAt (hD.mem_nhds (hKD hx))
      have hnear : ∀ᶠ y in 𝓝 x, dist (u y) (u x) < r / 2 :=
        hc (Metric.ball_mem_nhds _ (by positivity))
      refine ⟨u x, ?_⟩
      filter_upwards [hV, hnear] with y hy hy'
      by_cases hyK : y ∈ K
      · simp only [T, if_pos hyK]
        refine ⟨r / 2, by positivity, ?_, ?_⟩
        · intro z hz
          apply hVQ
          refine ⟨hy, hrQ ?_⟩
          change dist z (u x) < r
          have hz' : dist z (u y) < r / 2 := hz
          linarith [dist_triangle z (u y) (u x)]
        · simpa only [Metric.mem_ball, dist_comm] using hy'
      · simp [T, hyK]
    · refine ⟨0, ?_⟩
      filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
      simp [T, show y ∉ K from hy])
  refine ⟨b, b.contMDiff, fun x hx a ha => ?_⟩
  have hb' := hb x
  simp only [T, if_pos hx] at hb'
  obtain ⟨r, hr, hrW, hbr⟩ := hb'
  apply hrW
  have hv := convex_ball (u x) r (Metric.mem_ball_self hr) hbr
    (sub_nonneg.mpr ha.2) ha.1 (sub_add_cancel 1 a)
  convert hv using 1
  module

end ConvexSelection

section ChartSmoothing

variable {E B M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace B N] [IsManifold 𝓘(ℝ, B) ∞ N]
  [T2Space N] [SigmaCompactSpace N]

/-- Smooth a section in one submersion chart where the cutoff equals one.
The modification preserves the allowed open set and all existing smooth points. -/
private theorem smoothInChart {p : M → N} {m : M}
    (h : IsSubmersionAt 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ p m)
    {W : Set (N × M)} (hW : IsOpen W) {a : N → ℝ}
    (ha : ContMDiff 𝓘(ℝ, B) 𝓘(ℝ) ∞ a) (ha01 : ∀ x, a x ∈ Icc 0 1)
    {f : N → M} (hf : Continuous f) (hpf : LeftInverse p f)
    (hfW : ∀ x, (x, f x) ∈ W) (hK : tsupport a ⊆ f ⁻¹' h.domChart.source) :
    ∃ g : N → M, Continuous g ∧ LeftInverse p g ∧ (∀ x, (x, g x) ∈ W) ∧
      EqOn g f (tsupport a)ᶜ ∧
      (∀ x, (ContMDiffAt 𝓘(ℝ, B) 𝓘(ℝ, E) ∞ f x ∨ a =ᶠ[𝓝 x] 1) →
        ContMDiffAt 𝓘(ℝ, B) 𝓘(ℝ, E) ∞ g x) := by
  classical
  let C := h.domChart.extend 𝓘(ℝ, E)
  let P := h.codChart.extend 𝓘(ℝ, B)
  let L := h.equiv
  let D := f ⁻¹' h.domChart.source
  have hD : IsOpen D := h.domChart.open_source.preimage hf
  have hC : IsOpen C.target := h.domChart.isOpen_extend_target
  have hDC : MapsTo f D C.source := by
    intro x hx
    simpa only [C, OpenPartialHomeomorph.extend_source] using (show f x ∈ h.domChart.source from hx)
  have hDP : D ⊆ P.source := by
    intro x hx
    have hs := h.source_subset_preimage_source hx
    change p (f x) ∈ h.codChart.source at hs
    simpa only [hpf x, P, OpenPartialHomeomorph.extend_source] using hs
  -- The section identity fixes the first coordinate in the submersion normal form.
  let u (x : N) : h.complement := (L (C (f x))).2
  let q (z : N × h.complement) : E := L.symm (P z.1, z.2)
  let dec (z : N × h.complement) : M := C.symm (q z)
  let A : Set (N × h.complement) := Prod.fst ⁻¹' P.source ∩ q ⁻¹' C.target
  let V : Set (N × h.complement) := A ∩ (fun z => (z.1, dec z)) ⁻¹' W
  have hq : ContinuousOn q (Prod.fst ⁻¹' P.source) :=
    L.symm.continuous.comp_continuousOn
      (((h.codChart.continuousOn_extend (I := 𝓘(ℝ, B))).comp
        continuous_fst.continuousOn (fun _ hx => hx)).prodMk continuous_snd.continuousOn)
  have hA : IsOpen A := hq.isOpen_inter_preimage
    (h.codChart.isOpen_extend_source.preimage continuous_fst) hC
  have hdec : ContinuousOn dec A :=
    h.domChart.continuousOn_extend_symm.comp (hq.mono inter_subset_left)
      (fun _ hx => hx.2)
  have hV : IsOpen V :=
    (continuous_fst.continuousOn.prodMk hdec).isOpen_inter_preimage hA hW
  have hu : ContinuousOn u D :=
    continuous_snd.comp_continuousOn (L.continuous.comp_continuousOn
      ((h.domChart.continuousOn_extend (I := 𝓘(ℝ, E))).comp hf.continuousOn hDC))
  have hform (w : E) (hw : w ∈ C.target) : P (p (C.symm w)) = (L w).1 :=
    h.writtenInCharts hw
  have hrec (x : N) (hx : x ∈ D) : q (x, u x) = C (f x) := by
    have h1 := hform _ (C.map_source (hDC hx))
    rw [C.left_inv (hDC hx), hpf x] at h1
    change L.symm (P x, (L (C (f x))).2) = C (f x)
    rw [h1, Prod.eta, L.symm_apply_apply]
  have hrec' (x : N) (hx : x ∈ D) : dec (x, u x) = f x := by
    change C.symm (q (x, u x)) = f x
    rw [hrec x hx, C.left_inv (hDC hx)]
  have huV (x : N) (hx : x ∈ D) : (x, u x) ∈ V := by
    refine ⟨⟨hDP hx, ?_⟩, ?_⟩
    · change q (x, u x) ∈ C.target
      rw [hrec x hx]
      exact C.map_source (hDC hx)
    · change (x, dec (x, u x)) ∈ W
      rw [hrec' x hx]
      exact hfW x
  have hproj (z : N × h.complement) (hz : z ∈ A) : p (dec z) = z.1 := by
    apply P.injOn
    · have := h.source_subset_preimage_source
        (by simpa only [C, OpenPartialHomeomorph.extend_source] using C.map_target hz.2)
      simpa only [P, OpenPartialHomeomorph.extend_source, mem_preimage] using this
    · exact hz.1
    · rw [hform (q z) hz.2]
      simp [q]
  obtain ⟨b, hb, hbV⟩ := fiberApprox (B := B) hD isClosed_closure hK hu hV
    (fun x hx => huV x (hK hx))
  -- Interpolate only in the second coordinate and glue across the cutoff support.
  let v (x : N) := u x + a x • (b x - u x)
  have hva (x : N) (hx : x ∉ tsupport a) : v x = u x := by
    have hz : a x = 0 := notMem_support.mp (fun hs => hx (subset_closure hs))
    simp [v, hz]
  have hvV (x : N) (hx : x ∈ D) : (x, v x) ∈ V := by
    by_cases hk : x ∈ tsupport a
    · exact hbV x hk _ (ha01 x)
    · rw [hva x hk]
      exact huV x hx
  let g (x : N) := if x ∈ tsupport a then dec (x, v x) else f x
  have hgD (x : N) (hx : x ∈ D) : g x = dec (x, v x) := by
    by_cases hk : x ∈ tsupport a
    · simp [g, hk]
    · simpa only [g, if_neg hk, hva x hk] using (hrec' x hx).symm
  have hgK : EqOn g f (tsupport a)ᶜ := fun x hx => if_neg hx
  have hgc : Continuous g := by
    have hv : ContinuousOn v D :=
      hu.add (ha.continuous.continuousOn.smul (hb.continuous.continuousOn.sub hu))
    have hlocal : ContinuousOn (fun x => dec (x, v x)) D :=
      hdec.comp (continuous_id.continuousOn.prodMk hv) (fun x hx => (hvV x hx).1)
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ tsupport a
    · have hDx := hD.mem_nhds (hK hx)
      apply (hlocal.continuousAt hDx).congr_of_eventuallyEq
      filter_upwards [hDx] with y hy
      exact hgD y hy
    · have hk : (tsupport a)ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hx
      apply hf.continuousAt.congr_of_eventuallyEq
      filter_upwards [hk] with y hy
      exact hgK hy
  refine ⟨g, hgc, ?_, ?_, hgK, ?_⟩
  · intro x
    by_cases hx : x ∈ tsupport a
    · rw [hgD x (hK hx)]
      exact hproj _ (hvV x (hK hx)).1
    · rw [hgK hx, hpf x]
  · intro x
    by_cases hx : x ∈ tsupport a
    · rw [hgD x (hK hx)]
      exact (hvV x (hK hx)).2
    · rw [hgK hx]
      exact hfW x
  · intro x hx
    by_cases hxK : x ∈ tsupport a
    · have hxD := hK hxK
      have hnD := hD.mem_nhds hxD
      have hvx : ContMDiffAt 𝓘(ℝ, B) 𝓘(ℝ, h.complement) ∞ v x := by
        rcases hx with hfx | hax
        · have hCf := ((h.domChart.contMDiffOn_extend h.domChart_mem_maximalAtlas).contMDiffAt
              (h.domChart.open_source.mem_nhds hxD)).comp x hfx
          have hL : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, h.complement) ∞
              (fun y : E => (L y).2) :=
            ((ContinuousLinearMap.snd ℝ B h.complement).contDiff.comp
              L.toContinuousLinearMap.contDiff).contMDiff
          have hux : ContMDiffAt 𝓘(ℝ, B) 𝓘(ℝ, h.complement) ∞ u x :=
            hL.contMDiffAt.comp x hCf
          exact hux.add (ha.contMDiffAt.smul (hb.contMDiffAt.sub hux))
        · apply hb.contMDiffAt.congr_of_eventuallyEq
          filter_upwards [hax] with y hy
          change a y = 1 at hy
          simp [v, hy]
      have hPx : ContMDiffAt 𝓘(ℝ, B) 𝓘(ℝ, B) ∞ P x :=
        (h.codChart.contMDiffOn_extend h.codChart_mem_maximalAtlas).contMDiffAt
          (by simpa only [P, OpenPartialHomeomorph.extend_source] using
            h.codChart.isOpen_extend_source.mem_nhds (hDP hxD))
      have hqv : ContMDiffAt 𝓘(ℝ, B) 𝓘(ℝ, E) ∞ (fun y => q (y, v y)) x :=
        L.symm.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.comp x
          (hPx.prodMk_space hvx)
      have hCx : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ C.symm (q (x, v x)) :=
        (contMDiffOn_extend_symm h.domChart_mem_maximalAtlas).contMDiffAt
          (by simpa only [C, OpenPartialHomeomorph.extend_target'] using
            hC.mem_nhds (hvV x hxD).1.2)
      apply (hCx.comp x hqv).congr_of_eventuallyEq
      filter_upwards [hnD] with y hy
      exact hgD y hy
    · have hk : (tsupport a)ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hxK
      rcases hx with hfx | hax
      · apply hfx.congr_of_eventuallyEq
        filter_upwards [hk] with y hy
        exact hgK hy
      · have ha1 : a x = 1 := hax.eq_of_nhds
        exact (hxK (subset_closure (mem_support.mpr (by simp [ha1])))).elim

end ChartSmoothing

section GlobalSmoothing

variable {E B M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace B N] [IsManifold 𝓘(ℝ, B) ∞ N]
  [T2Space N] [SigmaCompactSpace N]

private theorem smoothSection {p : M → N}
    (hp : ∀ m, IsSubmersionAt 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ p m)
    {f : N → M} (hf : Continuous f) (hpf : LeftInverse p f)
    {W : Set (N × M)} (hW : IsOpen W) (hfW : ∀ x, (x, f x) ∈ W) :
    ∃ g : N → M, ContMDiff 𝓘(ℝ, B) 𝓘(ℝ, E) ∞ g ∧ LeftInverse p g ∧
      ∀ x, (x, g x) ∈ W := by
  classical
  let U (x : N) : Set N := f ⁻¹' (hp (f x)).domChart.source
  have hU (x : N) : U x ∈ 𝓝 x :=
    ((hp (f x)).domChart.open_source.preimage hf).mem_nhds (hp (f x)).mem_domChart_source
  obtain ⟨ι, bumps, hsub⟩ := SmoothBumpCovering.exists_isSubordinate 𝓘(ℝ, B)
    (M := N) isClosed_univ (fun x _ => hU x)
  let K (i : ι) : Set N := tsupport (bumps i)
  have hK : LocallyFinite K := bumps.locallyFinite.closure
  let : Countable ι := countable_univ_iff.mp
    (bumps.locallyFinite.countable_univ (fun i => (bumps i).nonempty_support))
  -- Shrink the allowed graph neighborhood so every later section still lies
  -- in each chosen submersion chart over the corresponding cutoff support.
  let bad (i : ι) : Set (N × M) :=
    K i ×ˢ ((hp (f (bumps.c i))).domChart.source)ᶜ
  have hbad : IsClosed (⋃ i, bad i) :=
    (hK.prod_right _).isClosed_iUnion
      (fun i => isClosed_closure.prod (hp (f (bumps.c i))).domChart.open_source.isClosed_compl)
  let V : Set (N × M) := W ∩ (⋃ i, bad i)ᶜ
  have hV : IsOpen V := hW.inter hbad.isOpen_compl
  have hfV (x : N) : (x, f x) ∈ V := by
    refine ⟨hfW x, ?_⟩
    intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact hi.2 (hsub i hi.1)
  let Good (g : N → M) : Prop :=
    Continuous g ∧ LeftInverse p g ∧ ∀ x, (x, g x) ∈ V
  let State := {g : N → M // Good g}
  let SmoothAt (g : N → M) (x : N) : Prop :=
    ContMDiffAt 𝓘(ℝ, B) 𝓘(ℝ, E) ∞ g x
  have hasStep (i : ι) (s : State) : ∃ t : State,
      EqOn t.val s.val (K i)ᶜ ∧
      ∀ x, (SmoothAt s.val x ∨ (bumps i : N → ℝ) =ᶠ[𝓝 x] 1) → SmoothAt t.val x := by
    have hchart : K i ⊆ s.val ⁻¹' (hp (f (bumps.c i))).domChart.source := by
      intro x hx
      by_contra hgl
      exact (s.prop.2.2 x).2 (mem_iUnion.mpr ⟨i, hx, hgl⟩)
    obtain ⟨g, hg, hpg, hgV, hEq, hgS⟩ := smoothInChart (hp (f (bumps.c i))) hV
      (bumps i).contMDiff (fun _ => ⟨(bumps i).nonneg, (bumps i).le_one⟩)
      s.prop.1 s.prop.2.1 s.prop.2.2 hchart
    exact ⟨⟨g, hg, hpg, hgV⟩, hEq, hgS⟩
  choose next hnext using hasStep
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let step (n : ℕ) (s : State) : State := (partialInv e n).elim s (fun i => next i s)
  let L (n : ℕ) : Set N := (partialInv e n).elim ∅ K
  let seq : ℕ → State := Nat.rec ⟨f, hf, hpf, hfV⟩ step
  have hstep (n : ℕ) : seq (n + 1) = step n (seq n) := rfl
  have hL : LocallyFinite L := by
    have hcomp : L = Option.elim' ∅ K ∘ partialInv e := by
      funext n
      cases h : partialInv e n <;> simp [L, Option.elim', h]
    rw [hcomp]
    apply (hK.option_elim' ∅).comp_injOn
    intro a ha b hb hab
    cases h : partialInv e a with
    | none => simp [h, Option.elim'] at ha
    | some i =>
      have ha' := (he.isPartialInv i a).1 h
      have hb' := (he.isPartialInv i b).1 (hab.symm.trans h)
      exact ha'.symm.trans hb'
  have hsupp (n : ℕ) : EqOn (seq (n + 1)).val (seq n).val (L n)ᶜ := by
    cases h : partialInv e n with
    | none => simp [hstep, step, L, h, eqOn_refl]
    | some i => simpa only [hstep, step, L, h, Option.elim_some] using (hnext i (seq n)).1
  have hmono (n : ℕ) (x : N) (hx : SmoothAt (seq n).val x) :
      SmoothAt (seq (n + 1)).val x := by
    cases h : partialInv e n with
    | none => simpa only [hstep, step, h, Option.elim_none] using hx
    | some i => simpa only [hstep, step, h, Option.elim_some] using
        (hnext i (seq n)).2 x (Or.inl hx)
  -- Only finitely many modifications affect a neighborhood of any given point.
  have hchange : LocallyFinite (fun n => {x | (seq (n + 1)).val x ≠ (seq n).val x}) :=
    hL.subset (fun n x hx => by
      by_contra h
      exact hx (hsupp n h))
  obtain ⟨g, hg⟩ := hchange.exists_forall_eventually_atTop_eventuallyEq
    (f := fun n => (seq n).val)
  have hst (x : N) : ∃ n, ∀ k ≥ n, (seq k).val =ᶠ[𝓝 x] g := eventually_atTop.mp (hg x)
  refine ⟨g, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := bumps.eventuallyEq_one' x (mem_univ x)
    have hs : SmoothAt (seq (e i + 1)).val x := by
      simpa only [hstep, step, partialInv_left he, Option.elim_some] using
        (hnext i (seq (e i))).2 x (Or.inr hi)
    have hs' (k : ℕ) (hk : e i + 1 ≤ k) : SmoothAt (seq k).val x :=
      Nat.le_induction hs (fun n _ h => hmono n x h) k hk
    obtain ⟨n, hn⟩ := hst x
    exact (hs' _ (le_max_right n _)).congr_of_eventuallyEq (hn _ (le_max_left n (e i + 1))).symm
  · intro x
    obtain ⟨n, hn⟩ := hst x
    rw [← (hn n le_rfl).eq_of_nhds]
    exact (seq n).prop.2.1 x
  · intro x
    obtain ⟨n, hn⟩ := hst x
    rw [← (hn n le_rfl).eq_of_nhds]
    exact ((seq n).prop.2.2 x).1

end GlobalSmoothing
end OMA.Mo489065Proof

theorem OMA.solution : type_of% @OMA.S_mo_489065.main := by
  intro E _ _ _ B _ _ _ M _ _ _ _ _ N _ _ _ _ _ p hp f hf hpf W hW hfW
  let : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace B N
  exact OMA.Mo489065Proof.smoothSection hp hf hpf hW hfW
