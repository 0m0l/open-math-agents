import OMAStatements.S_mo_419306
import Mathlib
-- Credit: @pankajarm

open scoped Manifold ContDiff Topology
open Set

namespace OMA.T419306b

universe u v w z

/-- Normal form of a submersion near a point, with sets and maps made explicit. -/
lemma normal_form {EM : Type u} {EB : Type v} {M : Type w} {B : Type z}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
    [TopologicalSpace B] [ChartedSpace EB B] [IsManifold 𝓘(ℝ, EB) ∞ B]
    (f : M → B) (x : M) (h : Manifold.IsSubmersionAt 𝓘(ℝ, EM) 𝓘(ℝ, EB) ∞ f x) :
    ∃ (F : Type u) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
      (U : Set M) (V : Set B) (T : Set (EB × F)) (φ : M → EB × F) (ψ : EB × F → M) (κ : B → EB),
      IsOpen U ∧ IsOpen V ∧ IsOpen T ∧ x ∈ U ∧ (∀ y ∈ U, φ y ∈ T) ∧ (∀ q ∈ T, ψ q ∈ U) ∧
      (∀ y ∈ U, ψ (φ y) = y) ∧ (∀ q ∈ T, φ (ψ q) = q) ∧
      ContMDiffOn 𝓘(ℝ, EM) 𝓘(ℝ, EB × F) ∞ φ U ∧ ContMDiffOn 𝓘(ℝ, EB × F) 𝓘(ℝ, EM) ∞ ψ T ∧
      ContMDiffOn 𝓘(ℝ, EB) 𝓘(ℝ, EB) ∞ κ V ∧ InjOn κ V ∧ (∀ y ∈ U, f y ∈ V) ∧
      (∀ y ∈ U, κ (f y) = (φ y).1) := by
  refine ⟨h.complement, inferInstance, inferInstance, h.domChart.source, h.codChart.source,
    h.equiv.symm ⁻¹' h.domChart.target, fun y => h.equiv (h.domChart y),
    fun q => h.domChart.symm (h.equiv.symm q), h.codChart,
    h.domChart.open_source, h.codChart.open_source,
    h.domChart.open_target.preimage h.equiv.symm.continuous, h.mem_domChart_source,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.codChart.injOn, h.source_subset_preimage_source, ?_⟩
  · intro y hy
    simpa using h.domChart.map_source hy
  · intro q hq
    exact h.domChart.map_target hq
  · intro y hy
    simpa using h.domChart.left_inv hy
  · intro q hq
    have := h.domChart.right_inv hq
    simp [this]
  · exact (h.equiv.contDiff.contMDiff).comp_contMDiffOn
      (contMDiffOn_of_mem_maximalAtlas h.domChart_mem_maximalAtlas)
  · exact (contMDiffOn_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).comp
      h.equiv.symm.contDiff.contMDiff.contMDiffOn (fun q hq => hq)
  · exact contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas
  · intro y hy
    have h1 : h.domChart y ∈ (h.domChart.extend 𝓘(ℝ, EM)).target := by
      simpa using h.domChart.map_source hy
    have h2 := h.writtenInCharts h1
    simpa [h.domChart.left_inv hy] using h2

section lift

variable {EM : Type u} {EB : Type v} {M : Type w} {B : Type z}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
    [TopologicalSpace B] [ChartedSpace EB B] [IsManifold 𝓘(ℝ, EB) ∞ B]

variable (EM) in
/-- There is a smooth lift on `[a, c]`. -/
def Lifts (f : M → B) (γ : ℝ → B) (a c : ℝ) : Prop :=
  ∃ η : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EM) ∞ η (Icc a c) ∧ ∀ t ∈ Icc a c, f (η t) = γ t

omit [IsManifold 𝓘(ℝ, EM) ∞ M] [TopologicalSpace B] in
lemma Lifts.mono {f : M → B} {γ : ℝ → B} {a c d : ℝ} (h : Lifts EM f γ a c) (hd : d ≤ c) :
    Lifts EM f γ a d := by
  obtain ⟨η, h1, h2⟩ := h
  exact ⟨η, h1.mono (Icc_subset_Icc_right hd), fun t ht => h2 t (Icc_subset_Icc_right hd ht)⟩

/-- A smooth cutoff: one left of `p`, zero right of `q`. -/
lemma cutoff (p q : ℝ) (h : p < q) : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t ≤ p, χ t = 1) ∧
    (∀ t, q ≤ t → χ t = 0) ∧ ∀ t, χ t ∈ Icc (0 : ℝ) 1 := by
  refine ⟨fun t => Real.smoothTransition ((q - t) / (q - p)), ?_, ?_, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  · intro t ht
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ (by linarith)]; linarith
  · intro t ht
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  · intro t
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Local step. -/
lemma step (f : M → B) (hf : ∀ x, Manifold.IsSubmersionAt 𝓘(ℝ, EM) 𝓘(ℝ, EB) ∞ f x)
    (hsurj : Function.Surjective f)
    (hfib : ∀ x y, f x = f y → ∃ g : M → M, ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, EM) ∞ g ∧ g y = x ∧
      ∀ z, f (g z) = f z)
    (a b : ℝ) (γ : ℝ → B) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EB) ∞ γ (Icc a b))
    (c : ℝ) (hc : c ∈ Icc a b) :
    ∃ O ∈ 𝓝[Icc a b] c, ∀ s ∈ O, ∀ d ∈ O, s ≤ d → Lifts EM f γ a s → Lifts EM f γ a d := by
  obtain ⟨x₀, hx₀⟩ := hsurj (γ c)
  obtain ⟨F, _, _, U, V, T, φ, ψ, κ, hU, hV, hT, hxU, hφT, hψU, hψφ, hφψ, hφ, hψ, hκ, hκi, hUV,
    hκf⟩ := normal_form f x₀ (hf x₀)
  set v₀ : F := (φ x₀).2 with hv₀
  have hu : ContDiffOn ℝ ∞ (κ ∘ γ) (Icc a b ∩ γ ⁻¹' V) := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact hκ.comp (hγ.mono inter_subset_left) (fun t ht => ht.2)
  have hγV : γ ⁻¹' V ∈ 𝓝[Icc a b] c :=
    (hγ.continuousOn c hc).preimage_mem_nhdsWithin (hV.mem_nhds (hx₀ ▸ hUV x₀ hxU))
  have hcS : c ∈ Icc a b ∩ γ ⁻¹' V := ⟨hc, by rw [mem_preimage, ← hx₀]; exact hUV x₀ hxU⟩
  have hSn : Icc a b ∩ γ ⁻¹' V ∈ 𝓝[Icc a b] c := Filter.inter_mem self_mem_nhdsWithin hγV
  have huc : ContinuousWithinAt (κ ∘ γ) (Icc a b) c :=
    (hu.continuousOn c hcS).mono_of_mem_nhdsWithin hSn
  have hT0 : ((κ ∘ γ) c, v₀) ∈ T := by
    have : ((κ ∘ γ) c, v₀) = φ x₀ := by
      ext
      · simp [← hx₀, hκf x₀ hxU]
      · rfl
    rw [this]; exact hφT _ hxU
  have hO1 : {t | ((κ ∘ γ) t, v₀) ∈ T} ∈ 𝓝[Icc a b] c :=
    (huc.prodMk continuousWithinAt_const).preimage_mem_nhdsWithin (hT.mem_nhds hT0)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 (Filter.inter_mem hSn hO1)
  refine ⟨Metric.ball c ε ∩ Icc a b, Filter.inter_mem
    (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds c hε)) self_mem_nhdsWithin, ?_⟩
  rintro s hs d hd hsd ⟨η₀, hη₀, hfη₀⟩
  have good : ∀ t ∈ Icc s d, t ∈ Icc a b ∧ γ t ∈ V ∧ ((κ ∘ γ) t, v₀) ∈ T := by
    intro t ht
    have h1 : t ∈ Metric.ball c ε ∩ Icc a b := by
      have hs' := hs.1
      have hd' := hd.1
      rw [Real.ball_eq_Ioo] at hs' hd' ⊢
      exact ⟨⟨by linarith [hs'.1, ht.1], by linarith [hd'.2, ht.2]⟩,
        ⟨hs.2.1.trans ht.1, ht.2.trans hd.2.2⟩⟩
    have h2 := hball h1
    exact ⟨h1.2, h2.1.2, h2.2⟩
  obtain ⟨hsab, hsV, hsT⟩ := good s ⟨le_rfl, hsd⟩
  have has : a ≤ s := hsab.1
  -- lifts of points by the inverse chart
  have hlift : ∀ t, γ t ∈ V → ∀ q ∈ T, q.1 = (κ ∘ γ) t → f (ψ q) = γ t := by
    intro t ht q hq hq1
    apply hκi (hUV _ (hψU q hq)) ht
    rw [hκf _ (hψU q hq), hφψ q hq, hq1]; rfl
  -- translate the given lift
  obtain ⟨g, hg, hgs, hgf⟩ := hfib (ψ ((κ ∘ γ) s, v₀)) (η₀ s)
    (by rw [hlift s hsV _ hsT rfl, hfη₀ s ⟨has, le_rfl⟩])
  set η : ℝ → M := g ∘ η₀ with hη_def
  have hη : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EM) ∞ η (Icc a s) := hg.comp_contMDiffOn hη₀
  have hfη : ∀ t ∈ Icc a s, f (η t) = γ t := fun t ht => by
    rw [hη_def, Function.comp_apply, hgf, hfη₀ t ht]
  have hηs : η s = ψ ((κ ∘ γ) s, v₀) := hgs
  have hηsU : η s ∈ U := hηs ▸ hψU _ hsT
  have hφηs : φ (η s) = ((κ ∘ γ) s, v₀) := by rw [hηs, hφψ _ hsT]
  -- product ball
  obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.1 hT _ hsT
  have hnear : η ⁻¹' U ∩ (φ ∘ η) ⁻¹' (Metric.ball ((κ ∘ γ) s, v₀) r) ∈ 𝓝[Icc a s] s := by
    have hsm : s ∈ Icc a s := ⟨has, le_rfl⟩
    have h1 : ContinuousWithinAt η (Icc a s) s := hη.continuousOn s hsm
    have h2 : ContinuousWithinAt (φ ∘ η) (Icc a s) s :=
      ((hφ.continuousOn _ hηsU).continuousAt (hU.mem_nhds hηsU)).comp_continuousWithinAt h1
    refine Filter.inter_mem (h1.preimage_mem_nhdsWithin (hU.mem_nhds hηsU))
      (h2.preimage_mem_nhdsWithin ?_)
    rw [Function.comp_apply, hφηs]
    exact Metric.ball_mem_nhds _ hr
  obtain ⟨δ, hδ, hδb⟩ := Metric.mem_nhdsWithin_iff.1 hnear
  have near : ∀ t, s - δ < t → t ∈ Icc a s →
      η t ∈ U ∧ φ (η t) ∈ Metric.ball ((κ ∘ γ) s, v₀) r := by
    intro t ht1 ht2
    exact hδb ⟨by rw [Real.ball_eq_Ioo]; exact ⟨ht1, by linarith [ht2.2]⟩, ht2⟩
  have nearu : ∀ t, s - δ < t → t ∈ Icc a s → (φ (η t)).1 = (κ ∘ γ) t := by
    intro t ht1 ht2
    rw [← hκf _ (near t ht1 ht2).1, hfη t ht2]; rfl
  obtain ⟨χ, hχ, hχ1, hχ0, hχI⟩ := cutoff (s - 2 * δ / 3) (s - δ / 3) (by linarith)
  -- the blended fibre coordinate
  set w : ℝ → F := fun t => v₀ + χ t • ((φ (η t)).2 - v₀) with hw
  have hw0 : ∀ t, s - δ / 3 ≤ t → w t = v₀ := fun t ht => by simp [hw, hχ0 t ht]
  have hwT : ∀ t, s - δ < t → t ∈ Icc a d → γ t ∈ V ∧ ((κ ∘ γ) t, w t) ∈ T := by
    intro t ht1 ht2
    rcases le_total t s with hts | hts
    · obtain ⟨h1, h2⟩ := near t ht1 ⟨ht2.1, hts⟩
      refine ⟨hfη t ⟨ht2.1, hts⟩ ▸ hUV _ h1, hrT ?_⟩
      rw [← nearu t ht1 ⟨ht2.1, hts⟩]
      rw [← ball_prod_same, mem_prod] at h2 ⊢
      refine ⟨h2.1, ?_⟩
      exact (convex_ball v₀ r).add_smul_sub_mem (Metric.mem_ball_self hr) h2.2 (hχI t)
    · obtain ⟨_, h2, h3⟩ := good t ⟨hts, ht2.2⟩
      exact ⟨h2, by rw [hw0 t (by linarith)]; exact h3⟩
  set θ : ℝ → M := fun t => ψ ((κ ∘ γ) t, w t) with hθ
  have hdab : Icc a d ⊆ Icc a b := Icc_subset_Icc_right hd.2.2
  have hwd : ∀ t, s - δ < t → t ∈ Icc a d → ContDiffWithinAt ℝ ∞ w (Icc a d) t := by
    intro t ht1 ht2
    rcases lt_or_ge t s with hts | hts
    · have hts' : t ∈ Icc a s := ⟨ht2.1, hts.le⟩
      have h1 : ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EB × F) ∞ (φ ∘ η) (Icc a s) t :=
        ((hφ _ (near t ht1 hts').1).contMDiffAt (hU.mem_nhds (near t ht1 hts').1)).comp_contMDiffWithinAt
          t (hη t hts')
      have h2 : ContDiffWithinAt ℝ ∞ (φ ∘ η) (Icc a d) t := by
        refine h1.contDiffWithinAt.mono_of_mem_nhdsWithin ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hts)]
          with y hy1 hy2
        exact ⟨hy1.1, le_of_lt hy2⟩
      exact contDiffWithinAt_const.add
        (hχ.contDiffAt.contDiffWithinAt.smul (h2.snd.sub contDiffWithinAt_const))
    · refine (contDiffWithinAt_const (c := v₀)).congr_of_eventuallyEq ?_ (hw0 t (by linarith))
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show s - δ / 3 < t by linarith))]
        with y hy
      exact hw0 y (le_of_lt hy)
  have hθd : ∀ t, s - δ < t → t ∈ Icc a d →
      ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EM) ∞ θ (Icc a d) t := by
    intro t ht1 ht2
    obtain ⟨h1, h2⟩ := hwT t ht1 ht2
    have h3 : ContDiffWithinAt ℝ ∞ (κ ∘ γ) (Icc a d) t := by
      have h4 := (((hκ _ h1).contMDiffAt (hV.mem_nhds h1)).comp_contMDiffWithinAt
          t (hγ t (hdab ht2)))
      exact h4.contDiffWithinAt.mono hdab
    exact ((hψ _ h2).contMDiffAt (hT.mem_nhds h2)).comp_contMDiffWithinAt t
      (h3.prodMk (hwd t ht1 ht2)).contMDiffWithinAt
  have hθη : ∀ t, s - δ < t → t ∈ Icc a d → t ≤ s - 2 * δ / 3 → θ t = η t := by
    intro t ht1 ht2 ht3
    have hts' : t ∈ Icc a s := ⟨ht2.1, by linarith⟩
    have : ((κ ∘ γ) t, w t) = φ (η t) := by
      ext
      · exact (nearu t ht1 hts').symm
      · simp [hw, hχ1 t ht3]
    rw [hθ]
    simp only [this]
    exact hψφ _ (near t ht1 hts').1
  refine ⟨fun t => if t ≤ s - 2 * δ / 3 then η t else θ t, ?_, ?_⟩
  · intro t ht
    rcases lt_or_ge t (s - 2 * δ / 3) with htm | htm
    · have h1 : ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EM) ∞ η (Icc a d) t := by
        refine (hη t ⟨ht.1, by linarith⟩).mono_of_mem_nhdsWithin ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htm)]
          with y hy1 hy2
        exact ⟨hy1.1, by linarith [show y < _ from hy2]⟩
      refine h1.congr_of_eventuallyEq ?_ (if_pos htm.le)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htm)] with y hy
      exact if_pos (le_of_lt hy)
    · have ht1 : s - δ < t := by linarith
      have key : ∀ y, s - δ < y → y ∈ Icc a d →
          (if y ≤ s - 2 * δ / 3 then η y else θ y) = θ y := by
        intro y hy1 hy2
        split_ifs with h
        · exact (hθη y hy1 hy2 h).symm
        · rfl
      refine (hθd t ht1 ht).congr_of_eventuallyEq ?_ (key t ht1 ht)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht1)]
        with y hy1 hy2
      exact key y hy2 hy1
  · intro t ht
    dsimp only
    split_ifs with h
    · exact hfη t ⟨ht.1, by linarith⟩
    · obtain ⟨h1, h2⟩ := hwT t (by linarith) ht
      exact hlift t h1 _ h2 rfl

/-- Global lifting. -/
lemma lifting (f : M → B) (hf : ∀ x, Manifold.IsSubmersionAt 𝓘(ℝ, EM) 𝓘(ℝ, EB) ∞ f x)
    (hsurj : Function.Surjective f)
    (hfib : ∀ x y, f x = f y → ∃ g : M → M, ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, EM) ∞ g ∧ g y = x ∧
      ∀ z, f (g z) = f z)
    (a b : ℝ) (hab : a ≤ b) (γ : ℝ → B)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EB) ∞ γ (Icc a b)) : Lifts EM f γ a b := by
  have h0 : Lifts EM f γ a a := by
    obtain ⟨x, hx⟩ := hsurj (γ a)
    refine ⟨fun _ => x, contMDiffOn_const, fun t ht => ?_⟩
    rw [Icc_self, mem_singleton_iff] at ht
    rw [ht, hx]
  refine isPreconnected_Icc.induction₂ (fun x y => Lifts EM f γ a x ↔ Lifts EM f γ a y) ?_ ?_
    ?_ (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) |>.1 h0
  · intro c hc
    obtain ⟨O, hO, h⟩ := step f hf hsurj hfib a b γ hγ c hc
    filter_upwards [hO] with y hy
    have hcO : c ∈ O := mem_of_mem_nhdsWithin hc hO
    rcases le_total c y with h1 | h1
    · exact ⟨h c hcO y hy h1, fun h2 => h2.mono h1⟩
    · exact ⟨fun h2 => h2.mono h1, h y hy c hcO h1⟩
  · intro x y z _ _ _ h1 h2
    exact h1.trans h2
  · intro x y _ _ h1
    exact h1.symm

end lift

end OMA.T419306b

theorem OMA.solution : type_of% @OMA.S_mo_419306.main := by
  intro EG EM EB G M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfree hπ a b hab γ hγ
  refine OMA.T419306b.lifting _ hπ Quotient.mk_surjective ?_ a b hab γ hγ
  intro x y hxy
  obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 (Quotient.exact hxy)
  refine ⟨fun z => g • z, ?_, hg, fun z => Quotient.sound ⟨g, rfl⟩⟩
  exact (contMDiff_const (I' := 𝓘(ℝ, EG))).smul contMDiff_id
