import OMAReductions.R_mo_414063_R1

/-!
# Compact simply connected Riemannian universal cover for finite fundamental group

-- Credit: @longvvy

Given a compact smooth Riemannian manifold `M` of dimension `n ≥ 2` and a point `x₀ : M`
with finite fundamental group, we construct the universal cover `N` of the path component
of `x₀` as the dependent sum `Σ y : M, Path.Homotopic.Quotient x₀ y`, equip it with the
sheet topology, pull back the smooth atlas and Riemannian bundle metric along the covering
projection `p : N → M`, endow `N` with `EMetricSpace.ofRiemannianMetric`, and prove that
`N` is compact, nonempty, simply connected, and that `p` is locally an isometry.
-/

namespace OMA_H3_Aux

open Set Filter Topology Bundle Manifold MeasureTheory
open scoped ContDiff ENNReal

section GoodOpen

open scoped unitInterval

/-- An open set in `M` that is path-connected and has trivial homotopy rel endpoints
for any two paths contained in it. -/
def IsGoodOpen {M : Type} [TopologicalSpace M] (V : Set M) : Prop :=
  IsOpen V ∧ IsPathConnected V ∧
    ∀ {y z : M} (γ₁ γ₂ : Path y z), (∀ t, γ₁ t ∈ V) → (∀ t, γ₂ t ∈ V) →
      Path.Homotopic γ₁ γ₂

/-- A space has a basis of good open sets (semi-locally simply connected + locally path-connected). -/
def HasGoodBasis (M : Type) [TopologicalSpace M] : Prop :=
  ∀ {U : Set M}, IsOpen U → ∀ {y : M}, y ∈ U → ∃ V : Set M, IsGoodOpen V ∧ y ∈ V ∧ V ⊆ U

lemma isGoodOpen_of_convex_ball {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M E) (c : E) (r : ℝ) (hr : 0 < r)
    (hsub : Metric.ball c r ⊆ e.target) :
    IsGoodOpen (e.source ∩ e ⁻¹' Metric.ball c r) := by
  let B := Metric.ball c r
  let V := e.source ∩ e ⁻¹' B
  have hV_open : IsOpen V := e.isOpen_inter_preimage Metric.isOpen_ball
  have hV_eq : V = e.symm '' B := by
    ext z
    constructor
    · rintro ⟨hz, hzB⟩
      exact ⟨e z, hzB, e.left_inv hz⟩
    · rintro ⟨w, hwB, rfl⟩
      exact ⟨e.map_target (hsub hwB), by rwa [mem_preimage, e.right_inv (hsub hwB)]⟩
  have hV_pc : IsPathConnected V := by
    rw [hV_eq]
    have hB_pc : IsPathConnected B :=
      (convex_ball c r).isPathConnected ⟨c, Metric.mem_ball_self hr⟩
    exact hB_pc.image' (e.continuousOn_invFun.mono hsub)
  refine ⟨hV_open, hV_pc, ?_⟩
  intro y z γ₁ γ₂ hγ₁ hγ₂
  let Hfun : I × I → M := fun p =>
    e.symm ((1 - (p.1 : ℝ)) • e (γ₁ p.2) + (p.1 : ℝ) • e (γ₂ p.2))
  have hconv : ∀ p : I × I,
      (1 - (p.1 : ℝ)) • e (γ₁ p.2) + (p.1 : ℝ) • e (γ₂ p.2) ∈ B := by
    rintro ⟨s, t⟩
    exact (convex_ball c r) (hγ₁ t).2 (hγ₂ t).2
      (sub_nonneg.mpr s.2.2) s.2.1 (by ring)
  have hcont_lin : Continuous fun p : I × I =>
      (1 - (p.1 : ℝ)) • e (γ₁ p.2) + (p.1 : ℝ) • e (γ₂ p.2) := by
    have h1 : Continuous fun t : I => e (γ₁ t) :=
      e.continuousOn_toFun.comp_continuous γ₁.continuous fun t => (hγ₁ t).1
    have h2 : Continuous fun t : I => e (γ₂ t) :=
      e.continuousOn_toFun.comp_continuous γ₂.continuous fun t => (hγ₂ t).1
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (h1.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul (h2.comp continuous_snd))
  have hcont : Continuous Hfun :=
    e.continuousOn_invFun.comp_continuous hcont_lin fun p => hsub (hconv p)
  exact ⟨{
    toFun := Hfun
    continuous_toFun := hcont
    map_zero_left := fun t => by
      dsimp [Hfun]
      simp [e.left_inv (hγ₁ t).1]
    map_one_left := fun t => by
      dsimp [Hfun]
      simp [e.left_inv (hγ₂ t).1]
    prop' := fun s t ht => by
      rcases ht with rfl | rfl
      · dsimp [Hfun]
        rw [γ₁.source, γ₂.source, ← add_smul]
        simp [e.left_inv (by simpa [γ₁.source] using (hγ₁ 0).1)]
      · dsimp [Hfun]
        rw [γ₁.target, γ₂.target, ← add_smul]
        simp [e.left_inv (by simpa [γ₁.target] using (hγ₁ 1).1)]
  }⟩

lemma exists_goodOpen_subset {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type} [TopologicalSpace M] [ChartedSpace E M]
    {U : Set M} (hU : IsOpen U) {y : M} (hy : y ∈ U) :
    ∃ V : Set M, IsGoodOpen V ∧ y ∈ V ∧ V ⊆ U ∧ V ⊆ (chartAt E y).source := by
  let e := chartAt E y
  have hy_src : y ∈ e.source := mem_chart_source E y
  have hopen : IsOpen (e.target ∩ e.symm ⁻¹' U) :=
    e.isOpen_inter_preimage_symm hU
  have hmem : e y ∈ e.target ∩ e.symm ⁻¹' U :=
    ⟨e.map_source hy_src, by rwa [mem_preimage, e.left_inv hy_src]⟩
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hopen (e y) hmem
  have hsub_t : Metric.ball (e y) r ⊆ e.target := fun w hw => (hsub hw).1
  refine ⟨e.source ∩ e ⁻¹' Metric.ball (e y) r,
    isGoodOpen_of_convex_ball e (e y) r hr hsub_t,
    ⟨hy_src, Metric.mem_ball_self hr⟩, ?_, inter_subset_left⟩
  intro z hz
  have hz' : e.symm (e z) ∈ U := (hsub hz.2).2
  rwa [e.left_inv hz.1] at hz'

lemma hasGoodBasis_of_chartedSpace {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type} [TopologicalSpace M] [ChartedSpace E M] : HasGoodBasis M :=
  fun hU _ hy => by
    obtain ⟨V, hV, hyV, hsub, -⟩ := exists_goodOpen_subset (E := E) hU hy
    exact ⟨V, hV, hyV, hsub⟩

lemma exists_goodOpen_compact_subset {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type} [TopologicalSpace M] [ChartedSpace E M] {y : M} :
    ∃ (V U K : Set M), IsGoodOpen V ∧ IsOpen U ∧ IsCompact K ∧
      y ∈ U ∧ U ⊆ K ∧ K ⊆ V := by
  let e := chartAt E y
  have hy_src : y ∈ e.source := mem_chart_source E y
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp e.open_target (e y) (e.map_source hy_src)
  let V := e.source ∩ e ⁻¹' Metric.ball (e y) r
  let U := e.source ∩ e ⁻¹' Metric.ball (e y) (r / 2)
  let K := e.symm '' Metric.closedBall (e y) (r / 2)
  have hK_sub_V : K ⊆ V := by
    rintro _ ⟨w, hw, rfl⟩
    have hwB : w ∈ Metric.ball (e y) r :=
      lt_of_le_of_lt (Metric.mem_closedBall.mp hw) (half_lt_self hr)
    exact ⟨e.map_target (hsub hwB), by rwa [mem_preimage, e.right_inv (hsub hwB)]⟩
  have hU_sub_K : U ⊆ K := fun z ⟨hz, hzB⟩ =>
    ⟨e z, Metric.ball_subset_closedBall hzB, e.left_inv hz⟩
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (e y) (r / 2)).image_of_continuousOn
      (e.continuousOn_invFun.mono (fun w hw => hsub (lt_of_le_of_lt
        (Metric.mem_closedBall.mp hw) (half_lt_self hr))))
  exact ⟨V, U, K,
    isGoodOpen_of_convex_ball e (e y) r hr hsub,
    e.isOpen_inter_preimage Metric.isOpen_ball,
    hK_compact,
    ⟨hy_src, Metric.mem_ball_self (half_pos hr)⟩,
    hU_sub_K, hK_sub_V⟩

end GoodOpen

section PathHelpers

open scoped unitInterval

variable {X : Type*} [TopologicalSpace X]

private lemma unit_mul_mem (a b : I) : (a : ℝ) * (b : ℝ) ∈ I :=
  ⟨mul_nonneg a.2.1 b.2.1, mul_le_one₀ a.2.2 b.2.1 b.2.2⟩

private lemma unit_mix_mem (u a b : I) : (1 - (u : ℝ)) * (a : ℝ) + (u : ℝ) * (b : ℝ) ∈ I := by
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr u.2.2) a.2.1) (mul_nonneg u.2.1 b.2.1)
  · have := add_le_add
      (mul_le_mul_of_nonneg_left a.2.2 (sub_nonneg.mpr u.2.2))
      (mul_le_mul_of_nonneg_left b.2.2 u.2.1)
    linarith

private abbrev pMk {x y : X} (γ : Path x y) : Path.Homotopic.Quotient x y :=
  Path.Homotopic.Quotient.mk γ

/-- Truncation of a path `γ : Path x y` to `[0, t]`. -/
def pathSub {x y : X} (γ : Path x y) (t : I) : Path x (γ t) where
  toFun τ := γ ⟨(τ : ℝ) * (t : ℝ), unit_mul_mem τ t⟩
  continuous_toFun := γ.continuous.comp
    (Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _)
  source' := by
    have : (⟨((0 : I) : ℝ) * (t : ℝ), unit_mul_mem 0 t⟩ : I) = 0 := by ext; simp
    rw [this, γ.source]
  target' := by
    have : (⟨((1 : I) : ℝ) * (t : ℝ), unit_mul_mem 1 t⟩ : I) = t := by ext; simp
    rw [this]

lemma pathSub_zero_eq {x y : X} (γ : Path x y) :
    pMk (pathSub γ 0) = (pMk (Path.refl x)).cast rfl γ.source := by
  apply Quotient.sound
  refine ⟨{
    toFun := fun _ => x
    continuous_toFun := continuous_const
    map_zero_left := fun τ => by
      change x = γ ⟨(τ : ℝ) * 0, _⟩
      have : (⟨(τ : ℝ) * 0, unit_mul_mem τ 0⟩ : I) = 0 := by ext; simp
      rw [this, γ.source]
    map_one_left := fun _ => rfl
    prop' := fun _ τ hτ => by
      rcases hτ with rfl | rfl
      · exact (pathSub γ 0).source.symm
      · change x = γ ⟨((1 : I) : ℝ) * ((0 : I) : ℝ), _⟩
        have h0 : (⟨((1 : I) : ℝ) * ((0 : I) : ℝ), unit_mul_mem 1 0⟩ : I) = 0 := by ext; simp
        rw [h0, γ.source]
  }⟩

lemma pathSub_one_eq {x y : X} (γ : Path x y) :
    pMk (pathSub γ 1) = (pMk γ).cast rfl γ.target := by
  apply Quotient.sound
  refine ⟨{
    toFun := fun p => γ p.2
    continuous_toFun := γ.continuous.comp continuous_snd
    map_zero_left := fun τ => by
      change γ τ = γ ⟨(τ : ℝ) * 1, _⟩
      congr 1; ext; simp
    map_one_left := fun _ => rfl
    prop' := fun _ τ hτ => by
      rcases hτ with rfl | rfl
      · exact γ.source.trans (pathSub γ 1).source.symm
      · change γ 1 = γ ⟨((1 : I) : ℝ) * ((1 : I) : ℝ), _⟩
        congr 1; ext; simp
  }⟩

/-- Segment inside a path `γ` from `γ t₀` to `γ t`. -/
def pathSeg {x y : X} (γ : Path x y) (t₀ t : I) : Path (γ t₀) (γ t) where
  toFun τ := γ ⟨(1 - (τ : ℝ)) * (t₀ : ℝ) + (τ : ℝ) * (t : ℝ), unit_mix_mem τ t₀ t⟩
  continuous_toFun := γ.continuous.comp
    (Continuous.subtype_mk
      (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)) _)
  source' := by congr 1; ext; simp
  target' := by congr 1; ext; simp

/-- Concatenating `pathSub γ t₀` with `pathSeg γ t₀ t` is homotopic rel endpoints
to `pathSub γ t`. -/
lemma pathSub_trans_pathSeg_homotopic {x y : X} (γ : Path x y) (t₀ t : I) :
    Path.Homotopic ((pathSub γ t₀).trans (pathSeg γ t₀ t)) (pathSub γ t) := by
  let f₁ : I → I := fun τ =>
    if (τ : ℝ) ≤ 1 / 2 then
      ⟨min (2 * (τ : ℝ)) 1 * (t₀ : ℝ),
        ⟨mul_nonneg (le_min (by linarith [τ.2.1]) zero_le_one) t₀.2.1,
         mul_le_one₀ (min_le_right _ _) t₀.2.1 t₀.2.2⟩⟩
    else
      ⟨(1 - max (2 * (τ : ℝ) - 1) 0) * (t₀ : ℝ) + max (2 * (τ : ℝ) - 1) 0 * (t : ℝ),
        unit_mix_mem ⟨max (2 * (τ : ℝ) - 1) 0,
          ⟨le_max_right _ _, max_le (by linarith [τ.2.2]) zero_le_one⟩⟩ t₀ t⟩
  let f₂ : I → I := fun τ => ⟨(τ : ℝ) * (t : ℝ), unit_mul_mem τ t⟩
  have hf₁ : Continuous f₁ := by
    refine Continuous.if_le (f := fun τ : I => (τ : ℝ)) (g := fun _ : I => (1 / 2 : ℝ))
      ?_ ?_ continuous_subtype_val continuous_const ?_
    · exact Continuous.subtype_mk
        (((continuous_const.mul continuous_subtype_val).min continuous_const).mul continuous_const) _
    · exact Continuous.subtype_mk
        (((continuous_const.sub (((continuous_const.mul continuous_subtype_val).sub continuous_const).max
          continuous_const)).mul continuous_const).add
         ((((continuous_const.mul continuous_subtype_val).sub continuous_const).max
          continuous_const).mul continuous_const)) _
    · intro τ hτ
      change (τ : ℝ) = 1 / 2 at hτ
      ext; simp [hτ]
  have hf₂ : Continuous f₂ :=
    Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _
  have hval : ∀ τ : I, ((pathSub γ t₀).trans (pathSeg γ t₀ t)) τ = γ (f₁ τ) := by
    intro τ
    rw [Path.trans_apply]
    dsimp [f₁, pathSub, pathSeg]
    split_ifs with h
    · congr 1; ext; dsimp
      rw [min_eq_left (by linarith)]
    · congr 1; ext; dsimp
      rw [max_eq_left (by linarith)]
  refine ⟨{
    toFun := fun p => γ ⟨(1 - (p.1 : ℝ)) * (f₁ p.2 : ℝ) + (p.1 : ℝ) * (f₂ p.2 : ℝ),
      unit_mix_mem p.1 (f₁ p.2) (f₂ p.2)⟩
    continuous_toFun := γ.continuous.comp (Continuous.subtype_mk
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp (hf₁.comp continuous_snd))).add
       ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp (hf₂.comp continuous_snd)))) _)
    map_zero_left := fun τ => by
      change γ ⟨(1 - (0 : ℝ)) * (f₁ τ : ℝ) + (0 : ℝ) * (f₂ τ : ℝ), _⟩ =
        ((pathSub γ t₀).trans (pathSeg γ t₀ t)) τ
      rw [hval τ]
      congr 1; ext; simp
    map_one_left := fun τ => by
      change γ ⟨(1 - (1 : ℝ)) * (f₁ τ : ℝ) + (1 : ℝ) * (f₂ τ : ℝ), _⟩ = pathSub γ t τ
      dsimp [pathSub, f₂]
      congr 1; ext; simp
    prop' := fun u τ hτ => by
      rcases hτ with rfl | rfl
      · have h0 : (⟨(1 - (u : ℝ)) * (f₁ 0 : ℝ) + (u : ℝ) * (f₂ 0 : ℝ),
            unit_mix_mem u (f₁ 0) (f₂ 0)⟩ : I) = 0 := by
          ext; simp [f₁, f₂]
        change γ _ = ((pathSub γ t₀).trans (pathSeg γ t₀ t)) 0
        rw [h0, γ.source, Path.source]
      · have h1 : (⟨(1 - (u : ℝ)) * (f₁ 1 : ℝ) + (u : ℝ) * (f₂ 1 : ℝ),
            unit_mix_mem u (f₁ 1) (f₂ 1)⟩ : I) = t := by
          ext; simp [f₁, f₂]; norm_num; ring
        change γ _ = ((pathSub γ t₀).trans (pathSeg γ t₀ t)) 1
        rw [h1, Path.target]
  }⟩

/-- Slice `τ ↦ H (s, τ * t)` of a homotopy `H` with fixed left endpoint. -/
def homSlice {x₀ y : X} {γ₀ γ₁ : Path x₀ y} (H : γ₀.Homotopy γ₁) (s t : I) :
    Path x₀ (H (s, t)) where
  toFun τ := H (s, ⟨(τ : ℝ) * (t : ℝ), unit_mul_mem τ t⟩)
  continuous_toFun := H.continuous.comp
    (continuous_const.prodMk
      (Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _))
  source' := by
    have h0 : (⟨((0 : I) : ℝ) * (t : ℝ), unit_mul_mem 0 t⟩ : I) = 0 := by ext; simp
    rw [h0]
    exact (H.prop' s 0 (Or.inl rfl)).trans γ₀.source
  target' := by
    have h1 : (⟨((1 : I) : ℝ) * (t : ℝ), unit_mul_mem 1 t⟩ : I) = t := by ext; simp
    rw [h1]

/-- Straight-line path in a homotopy `H` from `(s₀, t₀)` to `(s, t)`. -/
def homSeg {x₀ y : X} {γ₀ γ₁ : Path x₀ y} (H : γ₀.Homotopy γ₁) (s₀ t₀ s t : I) :
    Path (H (s₀, t₀)) (H (s, t)) where
  toFun τ := H (⟨(1 - (τ : ℝ)) * (s₀ : ℝ) + (τ : ℝ) * (s : ℝ), unit_mix_mem τ s₀ s⟩,
    ⟨(1 - (τ : ℝ)) * (t₀ : ℝ) + (τ : ℝ) * (t : ℝ), unit_mix_mem τ t₀ t⟩)
  continuous_toFun := H.continuous.comp
    ((Continuous.subtype_mk
      (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)) _).prodMk
     (Continuous.subtype_mk
      (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)) _))
  source' := by congr 1; ext <;> simp
  target' := by congr 1; ext <;> simp

lemma homSlice_trans_homSeg_homotopic {x₀ y : X} {γ₀ γ₁ : Path x₀ y} (H : γ₀.Homotopy γ₁)
    (s₀ t₀ s t : I) :
    Path.Homotopic ((homSlice H s₀ t₀).trans (homSeg H s₀ t₀ s t)) (homSlice H s t) := by
  let φ₁ : I → I × I := fun τ =>
    if (τ : ℝ) ≤ 1 / 2 then
      (s₀, ⟨min (2 * (τ : ℝ)) 1 * (t₀ : ℝ),
        ⟨mul_nonneg (le_min (by linarith [τ.2.1]) zero_le_one) t₀.2.1,
         mul_le_one₀ (min_le_right _ _) t₀.2.1 t₀.2.2⟩⟩)
    else
      (⟨(1 - max (2 * (τ : ℝ) - 1) 0) * (s₀ : ℝ) + max (2 * (τ : ℝ) - 1) 0 * (s : ℝ),
        unit_mix_mem ⟨max (2 * (τ : ℝ) - 1) 0,
          ⟨le_max_right _ _, max_le (by linarith [τ.2.2]) zero_le_one⟩⟩ s₀ s⟩,
       ⟨(1 - max (2 * (τ : ℝ) - 1) 0) * (t₀ : ℝ) + max (2 * (τ : ℝ) - 1) 0 * (t : ℝ),
        unit_mix_mem ⟨max (2 * (τ : ℝ) - 1) 0,
          ⟨le_max_right _ _, max_le (by linarith [τ.2.2]) zero_le_one⟩⟩ t₀ t⟩)
  let φ₂ : I → I × I := fun τ => (s, ⟨(τ : ℝ) * (t : ℝ), unit_mul_mem τ t⟩)
  have hφ₁_cont : Continuous φ₁ := by
    refine Continuous.if_le (f := fun τ : I => (τ : ℝ)) (g := fun _ : I => (1 / 2 : ℝ))
      ?_ ?_ continuous_subtype_val continuous_const ?_
    · exact continuous_const.prodMk
        (Continuous.subtype_mk
          (((continuous_const.mul continuous_subtype_val).min continuous_const).mul continuous_const) _)
    · exact (Continuous.subtype_mk
        (((continuous_const.sub (((continuous_const.mul continuous_subtype_val).sub continuous_const).max
          continuous_const)).mul continuous_const).add
         ((((continuous_const.mul continuous_subtype_val).sub continuous_const).max
          continuous_const).mul continuous_const)) _).prodMk
        (Continuous.subtype_mk
        (((continuous_const.sub (((continuous_const.mul continuous_subtype_val).sub continuous_const).max
          continuous_const)).mul continuous_const).add
         ((((continuous_const.mul continuous_subtype_val).sub continuous_const).max
          continuous_const).mul continuous_const)) _)
    · intro τ hτ
      change (τ : ℝ) = 1 / 2 at hτ
      ext <;> simp [hτ]
  have hφ₂_cont : Continuous φ₂ :=
    continuous_const.prodMk
      (Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _)
  have hH_eq : ∀ τ : I, ((homSlice H s₀ t₀).trans (homSeg H s₀ t₀ s t)) τ = H (φ₁ τ) := by
    intro τ
    rw [Path.trans_apply]
    dsimp [φ₁, homSlice, homSeg]
    split_ifs with h
    · congr 1; ext
      · rfl
      · dsimp; rw [min_eq_left (by linarith)]
    · congr 1; ext <;> dsimp <;> rw [max_eq_left (by linarith)]
  refine ⟨{
    toFun := fun p => H
      (⟨(1 - (p.1 : ℝ)) * ((φ₁ p.2).1 : ℝ) + (p.1 : ℝ) * ((φ₂ p.2).1 : ℝ),
        unit_mix_mem p.1 (φ₁ p.2).1 (φ₂ p.2).1⟩,
       ⟨(1 - (p.1 : ℝ)) * ((φ₁ p.2).2 : ℝ) + (p.1 : ℝ) * ((φ₂ p.2).2 : ℝ),
        unit_mix_mem p.1 (φ₁ p.2).2 (φ₂ p.2).2⟩)
    continuous_toFun := H.continuous.comp
      ((Continuous.subtype_mk
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_subtype_val.comp (continuous_fst.comp (hφ₁_cont.comp continuous_snd)))).add
         ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp (continuous_fst.comp (hφ₂_cont.comp continuous_snd))))) _).prodMk
       (Continuous.subtype_mk
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_subtype_val.comp (continuous_snd.comp (hφ₁_cont.comp continuous_snd)))).add
         ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp (continuous_snd.comp (hφ₂_cont.comp continuous_snd))))) _))
    map_zero_left := fun τ => by
      change H (⟨(1 - (0 : ℝ)) * ((φ₁ τ).1 : ℝ) + (0 : ℝ) * ((φ₂ τ).1 : ℝ), _⟩,
                ⟨(1 - (0 : ℝ)) * ((φ₁ τ).2 : ℝ) + (0 : ℝ) * ((φ₂ τ).2 : ℝ), _⟩) =
        ((homSlice H s₀ t₀).trans (homSeg H s₀ t₀ s t)) τ
      rw [hH_eq τ]
      congr 1; ext <;> simp
    map_one_left := fun τ => by
      change H (⟨(1 - (1 : ℝ)) * ((φ₁ τ).1 : ℝ) + (1 : ℝ) * ((φ₂ τ).1 : ℝ), _⟩,
                ⟨(1 - (1 : ℝ)) * ((φ₁ τ).2 : ℝ) + (1 : ℝ) * ((φ₂ τ).2 : ℝ), _⟩) =
        homSlice H s t τ
      dsimp [homSlice, φ₂]
      congr 1; ext <;> simp
    prop' := fun u τ hτ => by
      rcases hτ with rfl | rfl
      · have h0 : (⟨(1 - (u : ℝ)) * ((φ₁ 0).2 : ℝ) + (u : ℝ) * ((φ₂ 0).2 : ℝ),
            unit_mix_mem u (φ₁ 0).2 (φ₂ 0).2⟩ : I) = 0 := by
          ext; simp [φ₁, φ₂]
        change H (_, _) = ((homSlice H s₀ t₀).trans (homSeg H s₀ t₀ s t)) 0
        rw [h0, Path.source]
        exact (H.prop' _ 0 (Or.inl rfl)).trans γ₀.source
      · have h1 : (⟨(1 - (u : ℝ)) * ((φ₁ 1).1 : ℝ) + (u : ℝ) * ((φ₂ 1).1 : ℝ),
            unit_mix_mem u (φ₁ 1).1 (φ₂ 1).1⟩ : I) = s := by
          ext; simp [φ₁, φ₂]; norm_num; ring
        have h2 : (⟨(1 - (u : ℝ)) * ((φ₁ 1).2 : ℝ) + (u : ℝ) * ((φ₂ 1).2 : ℝ),
            unit_mix_mem u (φ₁ 1).2 (φ₂ 1).2⟩ : I) = t := by
          ext; simp [φ₁, φ₂]; norm_num; ring
        change H (_, _) = ((homSlice H s₀ t₀).trans (homSeg H s₀ t₀ s t)) 1
        rw [h1, h2, Path.target]
  }⟩

end PathHelpers

abbrev ESpace (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The universal cover of the path component of `x₀` in `M`. -/
abbrev UnivCov (M : Type) [TopologicalSpace M] (x₀ : M) : Type :=
  Σ y : M, Path.Homotopic.Quotient x₀ y

section SheetBasics

open scoped unitInterval

variable {M : Type} [TopologicalSpace M] {x₀ : M}

def proj : UnivCov M x₀ → M := Sigma.fst

def basePt : UnivCov M x₀ := ⟨x₀, Path.Homotopic.Quotient.refl x₀⟩

def Sheet (q : UnivCov M x₀) (V : Set M) : Set (UnivCov M x₀) :=
  {q' | ∃ γ : Path q.1 q'.1, (∀ t, γ t ∈ V) ∧ q'.2 = q.2.trans (Path.Homotopic.Quotient.mk γ)}

lemma mem_sheet_self {q : UnivCov M x₀} {V : Set M} (hq : q.1 ∈ V) : q ∈ Sheet q V :=
  ⟨Path.refl q.1, fun _ => hq, by simp⟩

lemma sheet_subset_preimage {q : UnivCov M x₀} {V : Set M} :
    Sheet q V ⊆ proj ⁻¹' V := by
  rintro q' ⟨γ, hγ, -⟩
  change q'.1 ∈ V
  rw [← γ.target]
  exact hγ 1

lemma sheet_mono {q : UnivCov M x₀} {W V : Set M} (h : W ⊆ V) :
    Sheet q W ⊆ Sheet q V := by
  rintro q' ⟨γ, hγ, heq⟩
  exact ⟨γ, fun t => h (hγ t), heq⟩

lemma sheet_injOn {q : UnivCov M x₀} {V : Set M} (hV : IsGoodOpen V) :
    Set.InjOn proj (Sheet q V) := by
  rintro ⟨y₁, α₁⟩ ⟨γ₁, hγ₁, hα₁⟩ ⟨y₂, α₂⟩ ⟨γ₂, hγ₂, hα₂⟩ heq
  change y₁ = y₂ at heq
  subst heq
  have hhom : Path.Homotopic γ₁ γ₂ := hV.2.2 γ₁ γ₂ hγ₁ hγ₂
  have : α₁ = α₂ := hα₁.trans ((congrArg q.2.trans (Quotient.sound hhom)).trans hα₂.symm)
  subst this
  rfl

lemma image_sheet_eq {q : UnivCov M x₀} {V : Set M} (hV : IsGoodOpen V) (hq : q.1 ∈ V) :
    proj '' Sheet q V = V := by
  ext z
  constructor
  · rintro ⟨q', hq', rfl⟩
    exact sheet_subset_preimage hq'
  · intro hz
    obtain ⟨γ, hγ⟩ := hV.2.1.joinedIn q.1 hq z hz
    exact ⟨⟨z, q.2.trans (Path.Homotopic.Quotient.mk γ)⟩, ⟨γ, hγ, rfl⟩, rfl⟩

lemma sheet_eq_of_mem {q q' : UnivCov M x₀} {V : Set M} (h : q' ∈ Sheet q V) :
    Sheet q' V = Sheet q V := by
  obtain ⟨γ, hγ, hq'⟩ := h
  ext r
  constructor
  · rintro ⟨δ, hδ, hr⟩
    refine ⟨γ.trans δ, fun t => ?_, ?_⟩
    · rw [Path.trans_apply]
      split_ifs <;> [exact hγ _; exact hδ _]
    · rw [hr, hq', Path.Homotopic.Quotient.trans_assoc]
      rfl
  · rintro ⟨δ, hδ, hr⟩
    refine ⟨γ.symm.trans δ, fun t => ?_, ?_⟩
    · rw [Path.trans_apply]
      split_ifs
      · simpa using hγ _
      · exact hδ _
    · rw [hr, hq']
      change q.2.trans (Path.Homotopic.Quotient.mk δ) =
        (q.2.trans (Path.Homotopic.Quotient.mk γ)).trans
          ((Path.Homotopic.Quotient.mk γ.symm).trans (Path.Homotopic.Quotient.mk δ))
      rw [Path.Homotopic.Quotient.trans_assoc,
          ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk γ),
          Path.Homotopic.Quotient.mk_symm,
          Path.Homotopic.Quotient.trans_symm,
          Path.Homotopic.Quotient.refl_trans]

lemma sheet_disjoint_of_ne {q₁ q₂ : UnivCov M x₀} {V : Set M}
    (hV : IsGoodOpen V) (heq : q₁.1 = q₂.1) (hq₁ : q₁.1 ∈ V) (hne : q₁ ≠ q₂) :
    Disjoint (Sheet q₁ V) (Sheet q₂ V) := by
  refine Set.disjoint_left.mpr fun r hr₁ hr₂ => hne ?_
  have h1 : Sheet r V = Sheet q₁ V := sheet_eq_of_mem hr₁
  have h2 : Sheet r V = Sheet q₂ V := sheet_eq_of_mem hr₂
  have hq₂_in : q₂ ∈ Sheet q₁ V := by
    rw [← h1, h2]
    exact mem_sheet_self (heq ▸ hq₁)
  exact sheet_injOn hV (mem_sheet_self hq₁) hq₂_in heq

lemma preimage_eq_iUnion_sheets {y : M} {V : Set M} (hV : IsGoodOpen V) (hy : y ∈ V) :
    proj (x₀ := x₀) ⁻¹' V = ⋃ q ∈ proj (x₀ := x₀) ⁻¹' {y}, Sheet q V := by
  ext r
  constructor
  · intro hr
    obtain ⟨δ, hδ⟩ := hV.2.1.joinedIn y hy r.1 hr
    let q : UnivCov M x₀ := ⟨y, r.2.trans (Path.Homotopic.Quotient.mk δ.symm)⟩
    refine mem_iUnion₂.mpr ⟨q, rfl, δ, hδ, ?_⟩
    change r.2 = (r.2.trans (Path.Homotopic.Quotient.mk δ.symm)).trans
      (Path.Homotopic.Quotient.mk δ)
    rw [Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]
  · intro hr
    obtain ⟨q, -, hqr⟩ := mem_iUnion₂.mp hr
    exact sheet_subset_preimage hqr

/-- Basis of sheets over good open sets. -/
def sheetBasis (M : Type) [TopologicalSpace M] (x₀ : M) : Set (Set (UnivCov M x₀)) :=
  {S | ∃ (q : UnivCov M x₀) (V : Set M), IsGoodOpen V ∧ q.1 ∈ V ∧ S = Sheet q V}

abbrev univCovTopology (M : Type) [TopologicalSpace M] (x₀ : M) : TopologicalSpace (UnivCov M x₀) :=
  TopologicalSpace.generateFrom (sheetBasis M x₀)

end SheetBasics

section UniversalCoverTopology

open scoped unitInterval

variable {M : Type} [TopologicalSpace M] {x₀ : M}

local instance instUnivCovTopology : TopologicalSpace (UnivCov M x₀) :=
  univCovTopology M x₀

lemma univCov_ext {q₁ q₂ : UnivCov M x₀} (h1 : q₁.1 = q₂.1)
    (h2 : q₁.2.cast rfl h1.symm = q₂.2) : q₁ = q₂ := by
  cases q₁; cases q₂
  dsimp at h1 h2
  subst h1
  congr
  simpa using h2

lemma isOpen_sheet {q : UnivCov M x₀} {V : Set M} (hV : IsGoodOpen V) (hq : q.1 ∈ V) :
    IsOpen (Sheet q V) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨q, V, hV, hq, rfl⟩

lemma isOpen_iff_sheet (hb : HasGoodBasis M) (U : Set (UnivCov M x₀)) :
    IsOpen U ↔ ∀ q ∈ U, ∃ V : Set M, IsGoodOpen V ∧ q.1 ∈ V ∧ Sheet q V ⊆ U := by
  constructor
  · intro hU
    induction hU with
    | basic S hS =>
      obtain ⟨q₀, V, hV, -, rfl⟩ := hS
      intro q hq
      exact ⟨V, hV, sheet_subset_preimage hq, (sheet_eq_of_mem hq).le⟩
    | univ =>
      intro q _
      obtain ⟨V, hV, hqV, -⟩ := hb isOpen_univ (mem_univ q.1)
      exact ⟨V, hV, hqV, subset_univ _⟩
    | inter U₁ U₂ _ _ ih₁ ih₂ =>
      rintro q ⟨hq₁, hq₂⟩
      obtain ⟨V₁, hV₁, hqV₁, hsub₁⟩ := ih₁ q hq₁
      obtain ⟨V₂, hV₂, hqV₂, hsub₂⟩ := ih₂ q hq₂
      obtain ⟨W, hW, hqW, hWsub⟩ := hb (hV₁.1.inter hV₂.1) ⟨hqV₁, hqV₂⟩
      exact ⟨W, hW, hqW, fun r hr =>
        ⟨hsub₁ (sheet_mono (hWsub.trans inter_subset_left) hr),
         hsub₂ (sheet_mono (hWsub.trans inter_subset_right) hr)⟩⟩
    | sUnion S _ ih =>
      rintro q ⟨U, hUS, hqU⟩
      obtain ⟨V, hV, hqV, hsub⟩ := ih U hUS q hqU
      exact ⟨V, hV, hqV, hsub.trans (subset_sUnion_of_mem hUS)⟩
  · intro h
    choose V hV hqV hsub using h
    have hUeq : U = ⋃ (q : UnivCov M x₀) (hq : q ∈ U), Sheet q (V q hq) := by
      ext r
      constructor
      · intro hr
        exact mem_iUnion₂.mpr ⟨r, hr, mem_sheet_self (hqV r hr)⟩
      · intro hr
        obtain ⟨q, hq, hr'⟩ := mem_iUnion₂.mp hr
        exact hsub q hq hr'
    rw [hUeq]
    exact isOpen_iUnion fun q => isOpen_iUnion fun hq => isOpen_sheet (q := q) (hV q hq) (hqV q hq)

lemma continuous_proj (hb : HasGoodBasis M) : Continuous (proj (M := M) (x₀ := x₀)) := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_sheet hb]
  intro q hq
  obtain ⟨V, hV, hqV, hsub⟩ := hb hU hq
  exact ⟨V, hV, hqV, sheet_subset_preimage.trans (preimage_mono hsub)⟩

lemma isOpenMap_proj (hb : HasGoodBasis M) : IsOpenMap (proj (M := M) (x₀ := x₀)) := by
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨q, hqU, rfl⟩
  obtain ⟨V, hV, hqV, hsub⟩ := (isOpen_iff_sheet hb U).mp hU q hqU
  refine ⟨V, ?_, hV.1, hqV⟩
  rw [← image_sheet_eq hV hqV]
  exact image_mono hsub

/-- Local homeomorphism given by restricting `proj` to `Sheet q V`. -/
noncomputable def sheetOPH (hb : HasGoodBasis M) (q : UnivCov M x₀) (V : Set M)
    (hV : IsGoodOpen V) (hq : q.1 ∈ V) :
    OpenPartialHomeomorph (UnivCov M x₀) M where
  toFun := proj
  invFun := fun z =>
    open scoped Classical in
    if hz : z ∈ V then
      ⟨z, q.2.trans (Path.Homotopic.Quotient.mk (Classical.choose (hV.2.1.joinedIn q.1 hq z hz)))⟩
    else q
  source := Sheet q V
  target := V
  map_source' := fun _ hr => sheet_subset_preimage hr
  map_target' := fun z hz => by
    classical
    simp only [dif_pos hz]
    exact ⟨Classical.choose (hV.2.1.joinedIn q.1 hq z hz),
      Classical.choose_spec (hV.2.1.joinedIn q.1 hq z hz), rfl⟩
  left_inv' := fun r hr => by
    classical
    have hrV : r.1 ∈ V := sheet_subset_preimage hr
    change (if hz : r.1 ∈ V then
        (⟨r.1, q.2.trans (Path.Homotopic.Quotient.mk
          (Classical.choose (hV.2.1.joinedIn q.1 hq r.1 hz)))⟩ : UnivCov M x₀)
      else q) = r
    rw [dif_pos hrV]
    apply sheet_injOn hV
    · exact ⟨Classical.choose (hV.2.1.joinedIn q.1 hq r.1 hrV),
        Classical.choose_spec (hV.2.1.joinedIn q.1 hq r.1 hrV), rfl⟩
    · exact hr
    · rfl
  right_inv' := fun z hz => by
    classical
    change proj (if h : z ∈ V then _ else q) = z
    rw [dif_pos hz]
    rfl
  open_source := isOpen_sheet hV hq
  open_target := hV.1
  continuousOn_toFun := (continuous_proj hb).continuousOn
  continuousOn_invFun := by
    classical
    rw [continuousOn_iff_continuous_domRestrict, continuous_def]
    intro U hU
    have hpre : (V.domRestrict fun z => if hz : z ∈ V then
          (⟨z, q.2.trans (Path.Homotopic.Quotient.mk
            (Classical.choose (hV.2.1.joinedIn q.1 hq z hz)))⟩ : UnivCov M x₀)
        else q) ⁻¹' U = Subtype.val ⁻¹' (proj '' (U ∩ Sheet q V)) := by
      ext ⟨z, hz⟩
      simp only [mem_preimage, Set.domRestrict_apply, dif_pos hz, mem_image, mem_inter_iff]
      constructor
      · intro hmem
        exact ⟨_, ⟨hmem, Classical.choose (hV.2.1.joinedIn q.1 hq z hz),
          Classical.choose_spec (hV.2.1.joinedIn q.1 hq z hz), rfl⟩, rfl⟩
      · rintro ⟨r, ⟨hrU, hrS⟩, rfl⟩
        have heq : (⟨r.1, q.2.trans (Path.Homotopic.Quotient.mk
            (Classical.choose (hV.2.1.joinedIn q.1 hq r.1 hz)))⟩ : UnivCov M x₀) = r := by
          apply sheet_injOn hV
          · exact ⟨Classical.choose (hV.2.1.joinedIn q.1 hq r.1 hz),
              Classical.choose_spec (hV.2.1.joinedIn q.1 hq r.1 hz), rfl⟩
          · exact hrS
          · rfl
        change (⟨r.1, q.2.trans (Path.Homotopic.Quotient.mk
          (Classical.choose (hV.2.1.joinedIn q.1 hq r.1 hz)))⟩ : UnivCov M x₀) ∈ U
        rwa [heq]
    rw [hpre]
    exact (isOpenMap_proj hb _ (hU.inter (isOpen_sheet hV hq))).preimage continuous_subtype_val

lemma t2Space_univCov [T2Space M] (hb : HasGoodBasis M) : T2Space (UnivCov M x₀) := by
  refine ⟨fun q₁ q₂ hne => ?_⟩
  by_cases hp : proj q₁ = proj q₂
  · change q₁.1 = q₂.1 at hp
    obtain ⟨V, hV, hq₁V, -⟩ := hb isOpen_univ (mem_univ q₁.1)
    exact ⟨Sheet q₁ V, Sheet q₂ V,
      isOpen_sheet hV hq₁V, isOpen_sheet hV (hp ▸ hq₁V),
      mem_sheet_self hq₁V, mem_sheet_self (hp ▸ hq₁V),
      sheet_disjoint_of_ne hV hp hq₁V hne⟩
  · obtain ⟨U₁, U₂, hU₁, hU₂, h1, h2, hdisj⟩ := t2_separation hp
    exact ⟨proj ⁻¹' U₁, proj ⁻¹' U₂,
      hU₁.preimage (continuous_proj hb), hU₂.preimage (continuous_proj hb),
      h1, h2, hdisj.preimage proj⟩

lemma compactSpace_univCov [CompactSpace M] [hfin : Finite (FundamentalGroup M x₀)]
    (hb : HasGoodBasis M)
    (hcov : ∀ y : M, ∃ V U K : Set M,
      IsGoodOpen V ∧ IsOpen U ∧ IsCompact K ∧ y ∈ U ∧ U ⊆ K ∧ K ⊆ V) :
    CompactSpace (UnivCov M x₀) := by
  let M₀ : Set M := {y | Joined x₀ y}
  have hM₀_closed : IsClosed M₀ := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨V, hV, hyV, -⟩ := hb isOpen_univ (mem_univ y)
    refine ⟨V, fun z hz hzx₀ => hy ?_, hV.1, hyV⟩
    obtain ⟨γ, -⟩ := hV.2.1.joinedIn z hz y hyV
    exact hzx₀.trans ⟨γ⟩
  have hM₀_compact : IsCompact M₀ := hM₀_closed.isCompact
  choose V U K hV hU hK hyU hUK hKV using hcov
  obtain ⟨F, hFM₀, hFfin, hFcov⟩ := hM₀_compact.elim_finite_subcover_image
    (fun y _ => hU y) (fun y _ => mem_iUnion₂.mpr ⟨y, ‹_›, hyU y⟩)
  rw [← isCompact_univ_iff]
  have huniv_sub : (univ : Set (UnivCov M x₀)) ⊆ ⋃ y ∈ F, proj ⁻¹' K y := by
    intro q _
    have hqM₀ : q.1 ∈ M₀ := ⟨q.2.out⟩
    obtain ⟨y, hyF, hqU⟩ := mem_iUnion₂.mp (hFcov hqM₀)
    exact mem_iUnion₂.mpr ⟨y, hyF, hUK y hqU⟩
  refine (hFfin.isCompact_biUnion fun y hyF => ?_).of_isClosed_subset isClosed_univ huniv_sub
  obtain ⟨α⟩ := hFM₀ hyF
  have hfib_fin : (proj (M := M) (x₀ := x₀) ⁻¹' {y}).Finite := by
    have hinj : Function.Injective (fun q : proj (M := M) (x₀ := x₀) ⁻¹' {y} =>
        FundamentalGroup.fromPath ((q.1.2.cast rfl (show y = q.1.1 from q.2.symm)).trans
          (Path.Homotopic.Quotient.mk α.symm))) := by
      rintro ⟨⟨y₁, β₁⟩, h₁⟩ ⟨⟨y₂, β₂⟩, h₂⟩ heq
      change y₁ = y at h₁
      change y₂ = y at h₂
      subst h₁
      subst h₂
      apply Subtype.ext
      congr 1
      have hq : β₁.trans (Path.Homotopic.Quotient.mk α.symm) =
          β₂.trans (Path.Homotopic.Quotient.mk α.symm) := by
        simpa [FundamentalGroup.fromPath] using heq
      have hq' := congrArg (fun p => p.trans (Path.Homotopic.Quotient.mk α)) hq
      change (β₁.trans (Path.Homotopic.Quotient.mk α.symm)).trans (Path.Homotopic.Quotient.mk α) =
        (β₂.trans (Path.Homotopic.Quotient.mk α.symm)).trans (Path.Homotopic.Quotient.mk α) at hq'
      rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc,
          Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_refl] at hq'
      exact Subtype.ext (Sigma.ext rfl (heq_of_eq hq'))
    exact Set.finite_coe_iff.mp (Finite.of_injective _ hinj)
  have hyV : y ∈ V y := hKV y (hUK y (hyU y))
  have hpiece : ∀ q ∈ proj (M := M) (x₀ := x₀) ⁻¹' {y},
      IsCompact (Sheet q (V y) ∩ proj ⁻¹' K y) := by
    intro q hqy
    have hqV : q.1 ∈ V y := by have : q.1 = y := hqy; rw [this]; exact hyV
    let s := sheetOPH hb q (V y) (hV y) hqV
    have heq : Sheet q (V y) ∩ proj ⁻¹' K y = s.symm '' K y := by
      ext r
      constructor
      · rintro ⟨hrS, hrK⟩
        exact ⟨r.1, hrK, s.left_inv hrS⟩
      · rintro ⟨z, hzK, rfl⟩
        have hzV : z ∈ V y := hKV y hzK
        exact ⟨s.map_target hzV, by change proj (s.symm z) ∈ K y; rwa [show proj (s.symm z) = z from s.right_inv hzV]⟩
    rw [heq]
    exact (hK y).image_of_continuousOn (s.continuousOn_invFun.mono (hKV y))
  have hpre_sub : proj (M := M) (x₀ := x₀) ⁻¹' K y ⊆
      ⋃ q ∈ proj (M := M) (x₀ := x₀) ⁻¹' {y}, (Sheet q (V y) ∩ proj ⁻¹' K y) := by
    intro r hrK
    have hrV : r ∈ proj ⁻¹' V y := hKV y hrK
    rw [preimage_eq_iUnion_sheets (hV y) hyV] at hrV
    obtain ⟨q, hqy, hrS⟩ := mem_iUnion₂.mp hrV
    exact mem_iUnion₂.mpr ⟨q, hqy, hrS, hrK⟩
  have hpre_eq : proj (M := M) (x₀ := x₀) ⁻¹' K y =
      ⋃ q ∈ proj (M := M) (x₀ := x₀) ⁻¹' {y}, (Sheet q (V y) ∩ proj ⁻¹' K y) :=
    hpre_sub.antisymm (iUnion₂_subset fun _ _ => inter_subset_right)
  rw [hpre_eq]
  exact hfib_fin.isCompact_biUnion hpiece

/-- Canonical path lift `t ↦ ⟨γ t, mk (pathSub γ t)⟩`. -/
def liftPath (hb : HasGoodBasis M) {y : M} (γ : Path x₀ y) : C(I, UnivCov M x₀) where
  toFun t := ⟨γ t, Path.Homotopic.Quotient.mk (pathSub γ t)⟩
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro t₀
    obtain ⟨V, hV, ht₀V, -⟩ := hb isOpen_univ (mem_univ (γ t₀))
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hV.1.preimage γ.continuous) t₀ ht₀V
    let q₀ : UnivCov M x₀ := ⟨γ t₀, Path.Homotopic.Quotient.mk (pathSub γ t₀)⟩
    have hmem_sheet : ∀ t ∈ Metric.ball t₀ δ,
        (⟨γ t, Path.Homotopic.Quotient.mk (pathSub γ t)⟩ : UnivCov M x₀) ∈ Sheet q₀ V := by
      intro t ht
      refine ⟨pathSeg γ t₀ t, fun τ => ?_, ?_⟩
      · apply hball
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at ht ⊢
        dsimp
        have h1 : |((1 - (τ : ℝ)) * (t₀ : ℝ) + (τ : ℝ) * (t : ℝ)) - (t₀ : ℝ)| =
            |(τ : ℝ)| * |(t : ℝ) - (t₀ : ℝ)| := by
          rw [show (1 - (τ : ℝ)) * (t₀ : ℝ) + (τ : ℝ) * (t : ℝ) - (t₀ : ℝ) =
            (τ : ℝ) * ((t : ℝ) - (t₀ : ℝ)) by ring, abs_mul]
        rw [h1, abs_of_nonneg τ.2.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) τ.2.2).trans_lt ht
      · exact (Quotient.sound (pathSub_trans_pathSeg_homotopic γ t₀ t)).symm
    have heq_on : ∀ t ∈ Metric.ball t₀ δ,
        (⟨γ t, Path.Homotopic.Quotient.mk (pathSub γ t)⟩ : UnivCov M x₀) =
          (sheetOPH hb q₀ V hV ht₀V).symm (γ t) := by
      intro t ht
      exact ((sheetOPH hb q₀ V hV ht₀V).left_inv (hmem_sheet t ht)).symm
    have hcont_at : ContinuousAt (fun t : I => (sheetOPH hb q₀ V hV ht₀V).symm (γ t)) t₀ :=
      ((sheetOPH hb q₀ V hV ht₀V).continuousOn_invFun.continuousAt (hV.1.mem_nhds ht₀V)).comp
        γ.continuous.continuousAt
    exact hcont_at.congr (Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ hδ) fun t ht =>
      (heq_on t ht).symm)

lemma liftPath_unique [T2Space M] (hb : HasGoodBasis M) {q : UnivCov M x₀} (η : Path basePt q) :
    ∀ t : I, η t = liftPath hb (η.map (continuous_proj hb)) t := by
  let S : Set I := {t | η t = liftPath hb (η.map (continuous_proj hb)) t}
  have hS_closed : IsClosed S := by
    have := t2Space_univCov (x₀ := x₀) hb
    exact isClosed_eq η.continuous (liftPath hb (η.map (continuous_proj hb))).continuous
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro t ht
    obtain ⟨V, hV, hVmem, -⟩ := hb isOpen_univ (mem_univ (proj (η t)))
    let W := η ⁻¹' Sheet (η t) V ∩ (liftPath hb (η.map (continuous_proj hb))) ⁻¹' Sheet (η t) V
    refine ⟨W, fun s ⟨hs₁, hs₂⟩ => ?_,
      ((isOpen_sheet hV hVmem).preimage η.continuous).inter
        ((isOpen_sheet hV hVmem).preimage (liftPath hb (η.map (continuous_proj hb))).continuous),
      ⟨mem_sheet_self hVmem, by
        change liftPath hb (η.map (continuous_proj hb)) t ∈ Sheet (η t) V
        rw [← (show η t = liftPath hb (η.map (continuous_proj hb)) t from ht)]
        exact mem_sheet_self hVmem⟩⟩
    exact sheet_injOn hV hs₁ hs₂ rfl
  have h0 : (0 : I) ∈ S := by
    change η 0 = ⟨proj (η 0), Path.Homotopic.Quotient.mk (pathSub (η.map (continuous_proj hb)) 0)⟩
    have hsrc : (η 0).1 = x₀ := congrArg proj η.source
    apply univCov_ext (q₁ := η 0)
      (q₂ := ⟨proj (η 0), Path.Homotopic.Quotient.mk (pathSub (η.map (continuous_proj hb)) 0)⟩) rfl
    have h : Path.Homotopic.Quotient.mk (pathSub (η.map (continuous_proj hb)) 0) =
        (Path.Homotopic.Quotient.mk (Path.refl (proj basePt))).cast rfl
          (η.map (continuous_proj hb)).source := pathSub_zero_eq (η.map (continuous_proj hb))
    have h2 : ∀ {q₁ q₂ : UnivCov M x₀} (h : q₁ = q₂),
        q₁.2 = q₂.2.cast rfl (congrArg Sigma.fst h) := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; cases h; simp
    have h3 : (η 0).2 = (Path.Homotopic.Quotient.mk (Path.refl (proj basePt))).cast rfl
        (η.map (continuous_proj hb)).source := h2 η.source
    have h4 : (η 0).2.cast rfl (Eq.refl (η 0).1) = (η 0).2 := by simp
    exact h4.trans (h3.trans h.symm)
  have hclopen : IsClopen S := ⟨hS_closed, hS_open⟩
  have huniv : S = univ := hclopen.eq_univ ⟨0, h0⟩
  intro t
  have : t ∈ S := by rw [huniv]; exact mem_univ t
  exact this

lemma pathConnectedSpace_univCov (hb : HasGoodBasis M) : PathConnectedSpace (UnivCov M x₀) := by
  refine ⟨⟨basePt⟩, ?_⟩
  have hjoin : ∀ q : UnivCov M x₀, Joined basePt q := fun q => by
    let γ : Path x₀ q.1 := q.2.out
    refine ⟨{
      toFun := liftPath hb γ
      continuous_toFun := (liftPath hb γ).continuous
      source' := by
        change ⟨γ 0, Path.Homotopic.Quotient.mk (pathSub γ 0)⟩ = basePt
        apply univCov_ext γ.source
        change (pMk (pathSub γ 0)).cast rfl γ.source.symm = basePt.snd
        rw [pathSub_zero_eq γ]
        simp [basePt]
      target' := by
        change ⟨γ 1, Path.Homotopic.Quotient.mk (pathSub γ 1)⟩ = q
        apply univCov_ext γ.target
        change (pMk (pathSub γ 1)).cast rfl γ.target.symm = q.snd
        rw [pathSub_one_eq γ]
        have hq : Path.Homotopic.Quotient.mk γ = q.snd := Quotient.out_eq q.snd
        change ((Path.Homotopic.Quotient.mk γ).cast rfl γ.target).cast rfl γ.target.symm = q.snd
        simpa using hq
    }⟩
  intro q₁ q₂
  exact (hjoin q₁).symm.trans (hjoin q₂)

lemma simplyConnectedSpace_univCov [T2Space M] (hb : HasGoodBasis M) :
    SimplyConnectedSpace (UnivCov M x₀) := by
  have hpc : PathConnectedSpace (UnivCov M x₀) := pathConnectedSpace_univCov hb
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨hpc, ?_⟩
  have hbase : ∀ η : Path (basePt : UnivCov M x₀) basePt, Path.Homotopic η (Path.refl basePt) := by
    intro η
    let γ : Path x₀ x₀ := η.map (continuous_proj hb)
    have hγ_end : (basePt : UnivCov M x₀) = ⟨γ 1, Path.Homotopic.Quotient.mk (pathSub γ 1)⟩ := by
      have h1 := liftPath_unique hb η 1
      rw [η.target] at h1
      exact h1
    have hγ_null : Path.Homotopic γ (Path.refl x₀) := by
      have hq : Path.Homotopic.Quotient.mk γ = Path.Homotopic.Quotient.mk (Path.refl x₀) := by
        have h1 : Path.Homotopic.Quotient.mk (pathSub γ 1) =
            (Path.Homotopic.Quotient.mk γ).cast rfl γ.target := pathSub_one_eq γ
        have hsnd : ∀ {q₁ q₂ : UnivCov M x₀} (h : q₁ = q₂),
            q₁.2.cast rfl (congrArg Sigma.fst h).symm = q₂.2 := by
          rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
          cases h; simp
        have h2 := hsnd hγ_end
        have h2' : (Path.Homotopic.Quotient.refl x₀).cast rfl γ.target =
            Path.Homotopic.Quotient.mk (pathSub γ 1) := by simpa [basePt] using h2
        rw [h1] at h2'
        have h3 := congrArg (fun p => p.cast rfl γ.target.symm) h2'
        simpa using h3.symm
      exact Quotient.exact (s := Path.Homotopic.setoid x₀ x₀) hq
    obtain ⟨H⟩ := hγ_null
    let HtildeFun : I × I → UnivCov M x₀ :=
      fun p => ⟨H p, Path.Homotopic.Quotient.mk (homSlice H p.1 p.2)⟩
    have hcont : Continuous HtildeFun := by
      rw [continuous_iff_continuousAt]
      rintro ⟨s₀, t₀⟩
      obtain ⟨V, hV, hVmem, -⟩ := hb isOpen_univ (mem_univ (H (s₀, t₀)))
      have hopen : IsOpen (H ⁻¹' V) := hV.1.preimage H.continuous
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen (s₀, t₀) hVmem
      let q₀ : UnivCov M x₀ := HtildeFun (s₀, t₀)
      have hmem : ∀ p ∈ Metric.ball (s₀, t₀) δ, HtildeFun p ∈ Sheet q₀ V := by
        rintro ⟨s, t⟩ hp
        refine ⟨homSeg H s₀ t₀ s t, fun τ => ?_, ?_⟩
        · apply hball
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp ⊢
          constructor
          · rw [Subtype.dist_eq, Real.dist_eq] at hp ⊢
            dsimp
            rw [show (1 - (τ : ℝ)) * (s₀ : ℝ) + (τ : ℝ) * (s : ℝ) - (s₀ : ℝ) =
              (τ : ℝ) * ((s : ℝ) - (s₀ : ℝ)) by ring, abs_mul, abs_of_nonneg τ.2.1]
            exact (mul_le_of_le_one_left (abs_nonneg _) τ.2.2).trans_lt hp.1
          · rw [Subtype.dist_eq, Real.dist_eq] at hp ⊢
            dsimp
            rw [show (1 - (τ : ℝ)) * (t₀ : ℝ) + (τ : ℝ) * (t : ℝ) - (t₀ : ℝ) =
              (τ : ℝ) * ((t : ℝ) - (t₀ : ℝ)) by ring, abs_mul, abs_of_nonneg τ.2.1]
            exact (mul_le_of_le_one_left (abs_nonneg _) τ.2.2).trans_lt hp.2
        · exact (Quotient.sound (homSlice_trans_homSeg_homotopic H s₀ t₀ s t)).symm
      have heq_on : ∀ p ∈ Metric.ball (s₀, t₀) δ,
          HtildeFun p = (sheetOPH hb q₀ V hV hVmem).symm (H p) := by
        intro p hp
        exact ((sheetOPH hb q₀ V hV hVmem).left_inv (hmem p hp)).symm
      have hcont_at : ContinuousAt (fun p : I × I => (sheetOPH hb q₀ V hV hVmem).symm (H p)) (s₀, t₀) :=
        ((sheetOPH hb q₀ V hV hVmem).continuousOn_invFun.continuousAt (hV.1.mem_nhds hVmem)).comp
          H.continuous.continuousAt
      exact hcont_at.congr (Filter.eventually_of_mem (Metric.ball_mem_nhds (s₀, t₀) hδ) fun p hp =>
        (heq_on p hp).symm)
    refine ⟨{
      toFun := HtildeFun
      continuous_toFun := hcont
      map_zero_left := fun t => by
        change HtildeFun (0, t) = η t
        rw [liftPath_unique hb η t]
        dsimp [HtildeFun, liftPath]
        have heq_p : H (0, t) = γ t := H.map_zero_left t
        apply univCov_ext heq_p
        apply Quotient.sound
        refine ⟨{
          toFun := fun p => H (0, ⟨(p.2 : ℝ) * (t : ℝ), unit_mul_mem p.2 t⟩)
          continuous_toFun := H.continuous.comp
            (continuous_const.prodMk
              (Continuous.subtype_mk ((continuous_subtype_val.comp continuous_snd).mul continuous_const) _))
          map_zero_left := fun _ => rfl
          map_one_left := fun τ => H.map_zero_left _
          prop' := fun _ τ hτ => by
            rcases hτ with rfl | rfl
            · change H (0, ⟨((0 : I) : ℝ) * (t : ℝ), _⟩) =
                H (0, ⟨((0 : I) : ℝ) * (t : ℝ), _⟩)
              rfl
            · change H (0, ⟨((1 : I) : ℝ) * (t : ℝ), _⟩) =
                H (0, ⟨((1 : I) : ℝ) * (t : ℝ), _⟩)
              rfl
        }⟩
      map_one_left := fun t => by
        change HtildeFun (1, t) = basePt
        have h1 : H (1, t) = x₀ := H.map_one_left t
        apply univCov_ext h1
        apply Quotient.sound
        refine ⟨{
          toFun := fun _ => x₀
          continuous_toFun := continuous_const
          map_zero_left := fun τ => (H.map_one_left ⟨(τ : ℝ) * (t : ℝ), unit_mul_mem τ t⟩).symm
          map_one_left := fun _ => rfl
          prop' := fun _ τ hτ => by
            rcases hτ with rfl | rfl
            · exact (H.map_one_left ⟨((0 : I) : ℝ) * (t : ℝ), unit_mul_mem 0 t⟩).symm
            · exact (H.map_one_left ⟨((1 : I) : ℝ) * (t : ℝ), unit_mul_mem 1 t⟩).symm
        }⟩
      prop' := fun s t ht => by
        rcases ht with rfl | rfl
        · change HtildeFun (s, 0) = η 0
          rw [η.source]
          have hs0 : H (s, 0) = x₀ := (H.prop' s 0 (Or.inl rfl)).trans γ.source
          apply univCov_ext hs0
          apply Quotient.sound
          refine ⟨{
            toFun := fun _ => x₀
            continuous_toFun := continuous_const
            map_zero_left := fun τ => by
              change x₀ = H (s, ⟨(τ : ℝ) * 0, _⟩)
              have h0 : (⟨(τ : ℝ) * 0, unit_mul_mem τ 0⟩ : I) = 0 := by ext; simp
              rw [h0, hs0]
            map_one_left := fun _ => rfl
            prop' := fun _ τ hτ => by
              rcases hτ with rfl | rfl
              · change x₀ = H (s, ⟨((0 : I) : ℝ) * 0, _⟩)
                have h0 : (⟨((0 : I) : ℝ) * 0, unit_mul_mem 0 0⟩ : I) = 0 := by ext; simp
                rw [h0, hs0]
              · change x₀ = H (s, ⟨((1 : I) : ℝ) * 0, _⟩)
                have h0 : (⟨((1 : I) : ℝ) * 0, unit_mul_mem 1 0⟩ : I) = 0 := by ext; simp
                rw [h0, hs0]
          }⟩
        · change HtildeFun (s, 1) = η 1
          rw [η.target]
          have hs1 : H (s, 1) = x₀ := (H.prop' s 1 (Or.inr rfl)).trans γ.target
          apply univCov_ext hs1
          apply Quotient.sound
          refine ⟨{
            toFun := fun p => H (⟨(1 - (p.1 : ℝ)) * (s : ℝ) + (p.1 : ℝ) * 1,
                unit_mix_mem p.1 s 1⟩, p.2)
            continuous_toFun := H.continuous.comp
              ((Continuous.subtype_mk
                (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
                  ((continuous_subtype_val.comp continuous_fst).mul continuous_const)) _).prodMk
                continuous_snd)
            map_zero_left := fun τ => by
              dsimp [homSlice]
              congr 1; ext <;> simp
            map_one_left := fun τ => by
              have h1 : (⟨(1 - ((1 : I) : ℝ)) * (s : ℝ) + ((1 : I) : ℝ) * 1,
                  unit_mix_mem 1 s 1⟩ : I) = 1 := by ext; simp
              change H (_, τ) = x₀
              rw [h1]
              exact H.map_one_left τ
            prop' := fun u τ hτ => by
              rcases hτ with rfl | rfl
              · have h0 : (⟨((0 : I) : ℝ) * ((1 : I) : ℝ), unit_mul_mem 0 1⟩ : I) = 0 := by ext; simp
                change H (_, 0) = H (s, ⟨((0 : I) : ℝ) * ((1 : I) : ℝ), _⟩)
                rw [h0]
                exact (H.prop' _ 0 (Or.inl rfl)).trans (H.prop' s 0 (Or.inl rfl)).symm
              · have h1 : (⟨((1 : I) : ℝ) * ((1 : I) : ℝ), unit_mul_mem 1 1⟩ : I) = 1 := by ext; simp
                change H (_, 1) = H (s, ⟨((1 : I) : ℝ) * ((1 : I) : ℝ), _⟩)
                rw [h1]
                exact (H.prop' _ 1 (Or.inr rfl)).trans (H.prop' s 1 (Or.inr rfl)).symm
          }⟩
    }⟩
  intro x η
  obtain ⟨α⟩ := hpc.joined basePt x
  have hloop : Path.Homotopic ((α.trans η).trans α.symm) (Path.refl basePt) := hbase _
  have hq : ((Path.Homotopic.Quotient.mk α).trans (Path.Homotopic.Quotient.mk η)).trans
      (Path.Homotopic.Quotient.mk α.symm) = Path.Homotopic.Quotient.refl basePt :=
    Quotient.sound hloop
  exact Quotient.exact (s := Path.Homotopic.setoid x x) <| by
    calc Path.Homotopic.Quotient.mk η
        = ((Path.Homotopic.Quotient.mk α.symm).trans
            (((Path.Homotopic.Quotient.mk α).trans (Path.Homotopic.Quotient.mk η)).trans
              (Path.Homotopic.Quotient.mk α.symm))).trans (Path.Homotopic.Quotient.mk α) := by
            rw [Path.Homotopic.Quotient.trans_assoc,
                Path.Homotopic.Quotient.trans_assoc,
                Path.Homotopic.Quotient.mk_symm,
                Path.Homotopic.Quotient.symm_trans,
                Path.Homotopic.Quotient.trans_refl,
                ← Path.Homotopic.Quotient.trans_assoc,
                Path.Homotopic.Quotient.symm_trans,
                Path.Homotopic.Quotient.refl_trans]
      _ = ((Path.Homotopic.Quotient.mk α.symm).trans
            (Path.Homotopic.Quotient.refl basePt)).trans (Path.Homotopic.Quotient.mk α) := by
            rw [hq]
      _ = Path.Homotopic.Quotient.refl x := by
            simp [Path.Homotopic.Quotient.mk_symm]

end UniversalCoverTopology

section SmoothAndMetric

variable {n : ℕ} {M : Type} [EMetricSpace M]
variable [csM : ChartedSpace (ESpace n) M]
variable [smM : IsManifold 𝓘(ℝ, ESpace n) ∞ M]
variable {x₀ : M}

local instance instUnivCovTopology' : TopologicalSpace (UnivCov M x₀) :=
  univCovTopology M x₀

/-- Chosen good open neighborhood of `proj q` contained in `(chartAt (ESpace n) (proj q)).source`. -/
noncomputable def chosenGood (n : ℕ) [ChartedSpace (ESpace n) M] (q : UnivCov M x₀) : Set M :=
  Classical.choose (exists_goodOpen_subset (E := ESpace n)
    (chartAt (ESpace n) (proj q)).open_source (mem_chart_source (ESpace n) (proj q)))

lemma chosenGood_spec (n : ℕ) [ChartedSpace (ESpace n) M] (q : UnivCov M x₀) :
    IsGoodOpen (chosenGood n q) ∧
      proj q ∈ chosenGood n q ∧
      chosenGood n q ⊆ (chartAt (ESpace n) (proj q)).source := by
  have h := Classical.choose_spec (exists_goodOpen_subset (E := ESpace n)
    (chartAt (ESpace n) (proj q)).open_source (mem_chart_source (ESpace n) (proj q)))
  exact ⟨h.1, h.2.1, h.2.2.2⟩

noncomputable def chosenSheet (n : ℕ) [ChartedSpace (ESpace n) M] (q : UnivCov M x₀) :
    OpenPartialHomeomorph (UnivCov M x₀) M :=
  sheetOPH (hasGoodBasis_of_chartedSpace (E := ESpace n))
    q (chosenGood n q) (chosenGood_spec n q).1 (chosenGood_spec n q).2.1

noncomputable abbrev univCovChartedSpace (n : ℕ) (M : Type) [EMetricSpace M]
    [ChartedSpace (ESpace n) M] [IsManifold 𝓘(ℝ, ESpace n) ∞ M] (x₀ : M) :
    ChartedSpace (ESpace n) (UnivCov M x₀) where
  atlas := {e | ∃ (q : UnivCov M x₀) (V : Set M) (hV : IsGoodOpen V)
      (hq : q.1 ∈ V) (c : OpenPartialHomeomorph M (ESpace n)),
      c ∈ atlas (ESpace n) M ∧
      e = (sheetOPH (hasGoodBasis_of_chartedSpace (E := ESpace n)) q V hV hq).trans c}
  chartAt q := (chosenSheet n q).trans (chartAt (ESpace n) (proj q))
  mem_chart_source q :=
    ⟨mem_sheet_self (chosenGood_spec n q).2.1, mem_chart_source (ESpace n) (proj q)⟩
  chart_mem_atlas q :=
    ⟨q, chosenGood n q, (chosenGood_spec n q).1, (chosenGood_spec n q).2.1,
      chartAt (ESpace n) (proj q), chart_mem_atlas (ESpace n) (proj q), rfl⟩

noncomputable local instance instUnivCovChartedSpace : ChartedSpace (ESpace n) (UnivCov M x₀) :=
  univCovChartedSpace n M x₀

lemma isManifold_univCov : IsManifold 𝓘(ℝ, ESpace n) ∞ (UnivCov M x₀) := by
  have hb : HasGoodBasis M := hasGoodBasis_of_chartedSpace (E := ESpace n)
  have hg : HasGroupoid (UnivCov M x₀) (contDiffGroupoid ∞ 𝓘(ℝ, ESpace n)) := by
    refine ⟨?_⟩
    rintro _ _ ⟨q₁, V₁, hV₁, hq₁, c₁, hc₁, rfl⟩ ⟨q₂, V₂, hV₂, hq₂, c₂, hc₂, rfl⟩
    let s₁ := sheetOPH hb q₁ V₁ hV₁ hq₁
    let s₂ := sheetOPH hb q₂ V₂ hV₂ hq₂
    have hcomp := (contDiffGroupoid ∞ 𝓘(ℝ, ESpace n)).compatible hc₁ hc₂
    have hcomp' : ContDiffOn ℝ ∞ (c₁.symm.trans c₂) (c₁.symm.trans c₂).source ∧
        ContDiffOn ℝ ∞ ((c₁.symm.trans c₂).symm) (c₁.symm.trans c₂).target := by
      simpa [contDiffGroupoid, contDiffPregroupoid, mem_groupoid_of_pregroupoid, range_id] using hcomp
    suffices ContDiffOn ℝ ∞ ((s₁.trans c₁).symm.trans (s₂.trans c₂))
        ((s₁.trans c₁).symm.trans (s₂.trans c₂)).source ∧
      ContDiffOn ℝ ∞ (((s₁.trans c₁).symm.trans (s₂.trans c₂)).symm)
        ((s₁.trans c₁).symm.trans (s₂.trans c₂)).target by
      simpa [contDiffGroupoid, contDiffPregroupoid, mem_groupoid_of_pregroupoid, range_id] using this
    constructor
    · have hsrc_sub : ((s₁.trans c₁).symm.trans (s₂.trans c₂)).source ⊆
          (c₁.symm.trans c₂).source := by
        intro z hz
        simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
          mem_inter_iff, mem_preimage] at hz ⊢
        refine ⟨hz.1.1, ?_⟩
        have h1 : s₁ (s₁.symm (c₁.symm z)) = c₁.symm z := s₁.right_inv hz.1.2
        have h2 : s₂ (s₁.symm (c₁.symm z)) ∈ c₂.source := hz.2.2
        change proj (s₁.symm (c₁.symm z)) ∈ c₂.source at h2
        change proj (s₁.symm (c₁.symm z)) = c₁.symm z at h1
        rwa [h1] at h2
      have heq : EqOn ((s₁.trans c₁).symm.trans (s₂.trans c₂)) (c₁.symm.trans c₂)
          ((s₁.trans c₁).symm.trans (s₂.trans c₂)).source := by
        intro z hz
        simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
          mem_inter_iff, mem_preimage] at hz
        simp only [OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
          s₁, s₂]
        have h1 : proj ((sheetOPH hb q₁ V₁ hV₁ hq₁).symm (c₁.symm z)) = c₁.symm z :=
          (sheetOPH hb q₁ V₁ hV₁ hq₁).right_inv hz.1.2
        exact congrArg c₂ h1
      exact (hcomp'.1.mono hsrc_sub).congr heq
    · have htgt_sub : ((s₁.trans c₁).symm.trans (s₂.trans c₂)).target ⊆
          (c₁.symm.trans c₂).target := by
        intro z hz
        simp only [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
          mem_inter_iff, mem_preimage] at hz ⊢
        refine ⟨hz.1.1, ?_⟩
        have h2 : s₂ (s₂.symm (c₂.symm z)) = c₂.symm z := s₂.right_inv hz.1.2
        have h1 : s₁ (s₂.symm (c₂.symm z)) ∈ c₁.source := hz.2.2
        change proj (s₂.symm (c₂.symm z)) ∈ c₁.source at h1
        change proj (s₂.symm (c₂.symm z)) = c₂.symm z at h2
        rwa [h2] at h1
      have heq : EqOn (((s₁.trans c₁).symm.trans (s₂.trans c₂)).symm) ((c₁.symm.trans c₂).symm)
          ((s₁.trans c₁).symm.trans (s₂.trans c₂)).target := by
        intro z hz
        simp only [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
          mem_inter_iff, mem_preimage] at hz
        simp only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
          OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.trans_apply,
          s₁, s₂]
        have h2 : proj ((sheetOPH hb q₂ V₂ hV₂ hq₂).symm (c₂.symm z)) = c₂.symm z :=
          (sheetOPH hb q₂ V₂ hV₂ hq₂).right_inv hz.1.2
        exact congrArg c₁ h2
      exact (hcomp'.2.mono htgt_sub).congr heq
  exact IsManifold.mk' _ _ _

lemma contMDiff_proj :
    ContMDiff 𝓘(ℝ, ESpace n) 𝓘(ℝ, ESpace n) ∞ (proj (M := M) (x₀ := x₀)) := by
  have hb : HasGoodBasis M := hasGoodBasis_of_chartedSpace (E := ESpace n)
  intro q
  refine contMDiffAt_iff.mpr ⟨(continuous_proj hb).continuousAt, ?_⟩
  have hmem : extChartAt 𝓘(ℝ, ESpace n) q q ∈
      (chartAt (ESpace n) (proj q)).target ∩
        (chartAt (ESpace n) (proj q)).symm ⁻¹' chosenGood n q := by
    refine ⟨(chartAt (ESpace n) (proj q)).map_source (mem_chart_source _ _), ?_⟩
    rw [mem_preimage]
    change (chartAt (ESpace n) (proj q)).symm (chartAt (ESpace n) (proj q) (proj q)) ∈ chosenGood n q
    rw [(chartAt (ESpace n) (proj q)).left_inv (mem_chart_source _ _)]
    exact (chosenGood_spec n q).2.1
  have hopen : IsOpen ((chartAt (ESpace n) (proj q)).target ∩
      (chartAt (ESpace n) (proj q)).symm ⁻¹' chosenGood n q) :=
    (chartAt (ESpace n) (proj q)).isOpen_inter_preimage_symm (chosenGood_spec n q).1.1
  have heq : (extChartAt 𝓘(ℝ, ESpace n) (proj q) ∘ proj ∘
      (extChartAt 𝓘(ℝ, ESpace n) q).symm) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, ESpace n) q q)] id := by
    filter_upwards [hopen.mem_nhds hmem] with z hz
    change chartAt (ESpace n) (proj q) (proj ((chosenSheet n q).symm
      ((chartAt (ESpace n) (proj q)).symm z))) = z
    rw [show proj ((chosenSheet n q).symm ((chartAt (ESpace n) (proj q)).symm z)) =
      (chartAt (ESpace n) (proj q)).symm z from (chosenSheet n q).right_inv hz.2]
    exact (chartAt (ESpace n) (proj q)).right_inv hz.1
  exact contDiffWithinAt_id.congr_of_eventuallyEq (nhdsWithin_le_nhds heq) heq.self_of_nhds

lemma contMDiffOn_sheetOPH_symm (q : UnivCov M x₀) (V : Set M)
    (hV : IsGoodOpen V) (hq : q.1 ∈ V) :
    ContMDiffOn 𝓘(ℝ, ESpace n) 𝓘(ℝ, ESpace n) ∞
      (sheetOPH (hasGoodBasis_of_chartedSpace (E := ESpace n)) q V hV hq).symm V := by
  let hb : HasGoodBasis M := hasGoodBasis_of_chartedSpace (E := ESpace n)
  intro y hy
  let r := (sheetOPH hb q V hV hq).symm y
  have hpr : proj r = y := (sheetOPH hb q V hV hq).right_inv hy
  apply ContMDiffAt.contMDiffWithinAt
  refine contMDiffAt_iff.mpr
    ⟨(sheetOPH hb q V hV hq).continuousOn_invFun.continuousAt (hV.1.mem_nhds hy), ?_⟩
  let W := V ∩ chosenGood n r
  have hW_open : IsOpen W := hV.1.inter (chosenGood_spec n r).1.1
  have hyW : y ∈ W := ⟨hy, hpr ▸ (chosenGood_spec n r).2.1⟩
  have hopen_t : IsOpen ((chartAt (ESpace n) y).target ∩ (chartAt (ESpace n) y).symm ⁻¹' W) :=
    (chartAt (ESpace n) y).isOpen_inter_preimage_symm hW_open
  have hmem_t : extChartAt 𝓘(ℝ, ESpace n) y y ∈
      (chartAt (ESpace n) y).target ∩ (chartAt (ESpace n) y).symm ⁻¹' W := by
    refine ⟨(chartAt (ESpace n) y).map_source (mem_chart_source _ _), ?_⟩
    rw [mem_preimage]
    change (chartAt (ESpace n) y).symm (chartAt (ESpace n) y y) ∈ W
    rwa [(chartAt (ESpace n) y).left_inv (mem_chart_source _ _)]
  have hfn : (extChartAt 𝓘(ℝ, ESpace n) r ∘ (sheetOPH hb q V hV hq).symm ∘
      (extChartAt 𝓘(ℝ, ESpace n) y).symm) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, ESpace n) y y)] id := by
    filter_upwards [hopen_t.mem_nhds hmem_t] with z hz
    change chartAt (ESpace n) (proj r) (proj ((sheetOPH hb q V hV hq).symm
      ((chartAt (ESpace n) y).symm z))) = z
    rw [show proj ((sheetOPH hb q V hV hq).symm ((chartAt (ESpace n) y).symm z)) =
      (chartAt (ESpace n) y).symm z from (sheetOPH hb q V hV hq).right_inv hz.2.1, hpr]
    exact (chartAt (ESpace n) y).right_inv hz.1
  exact contDiffWithinAt_id.congr_of_eventuallyEq (nhdsWithin_le_nhds hfn) hfn.self_of_nhds

local instance instIsManifoldUnivCov : IsManifold 𝓘(ℝ, ESpace n) ∞ (UnivCov M x₀) :=
  isManifold_univCov

lemma univCov_coordChange_eq {q r : UnivCov M x₀} (hr : r ∈ (chartAt (ESpace n) q).source) :
    (trivializationAt (ESpace n) (TangentSpace 𝓘(ℝ, ESpace n)) q).symmL ℝ r =
      (trivializationAt (ESpace n) (TangentSpace 𝓘(ℝ, ESpace n)) (proj q)).symmL ℝ (proj r) := by
  have hr' : proj r ∈ (chartAt (ESpace n) (proj q)).source := hr.2
  rw [TangentBundle.symmL_trivializationAt_eq_core hr,
      TangentBundle.symmL_trivializationAt_eq_core hr',
      tangentBundleCore_coordChange, tangentBundleCore_coordChange]
  have hmem : extChartAt 𝓘(ℝ, ESpace n) q r ∈
      (chartAt (ESpace n) (proj q)).target ∩
        (chartAt (ESpace n) (proj q)).symm ⁻¹' chosenGood n q := by
    refine ⟨(chartAt (ESpace n) (proj q)).map_source hr', ?_⟩
    rw [mem_preimage]
    change (chartAt (ESpace n) (proj q)).symm (chartAt (ESpace n) (proj q) (proj r)) ∈ chosenGood n q
    rw [(chartAt (ESpace n) (proj q)).left_inv hr']
    exact sheet_subset_preimage hr.1
  have hopen : IsOpen ((chartAt (ESpace n) (proj q)).target ∩
      (chartAt (ESpace n) (proj q)).symm ⁻¹' chosenGood n q) :=
    (chartAt (ESpace n) (proj q)).isOpen_inter_preimage_symm (chosenGood_spec n q).1.1
  have heq : (extChartAt 𝓘(ℝ, ESpace n) r ∘ (extChartAt 𝓘(ℝ, ESpace n) q).symm) =ᶠ[
      𝓝 (extChartAt 𝓘(ℝ, ESpace n) q r)]
      (extChartAt 𝓘(ℝ, ESpace n) (proj r) ∘ (extChartAt 𝓘(ℝ, ESpace n) (proj q)).symm) := by
    filter_upwards [hopen.mem_nhds hmem] with z hz
    change chartAt (ESpace n) (proj r) (proj ((chosenSheet n q).symm
      ((chartAt (ESpace n) (proj q)).symm z))) =
      chartAt (ESpace n) (proj r) ((chartAt (ESpace n) (proj q)).symm z)
    rw [show proj ((chosenSheet n q).symm ((chartAt (ESpace n) (proj q)).symm z)) =
      (chartAt (ESpace n) (proj q)).symm z from (chosenSheet n q).right_inv hz.2]
  dsimp only [achart]
  simp only [Function.comp_def, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    range_id, fderivWithin_univ, id_eq] at heq ⊢
  exact Filter.EventuallyEq.fderiv_eq heq

lemma univCov_mfderiv_proj (q : UnivCov M x₀) (v : TangentSpace 𝓘(ℝ, ESpace n) q) :
    mfderiv 𝓘(ℝ, ESpace n) 𝓘(ℝ, ESpace n) (proj (M := M) (x₀ := x₀)) q v = v := by
  have := isManifold_univCov (n := n) (M := M) (x₀ := x₀)
  rw [((contMDiff_proj (n := n)).mdifferentiable (by simp) q).mfderiv]
  have hmem : extChartAt 𝓘(ℝ, ESpace n) q q ∈
      (chartAt (ESpace n) (proj q)).target ∩
        (chartAt (ESpace n) (proj q)).symm ⁻¹' chosenGood n q := by
    refine ⟨(chartAt (ESpace n) (proj q)).map_source (mem_chart_source _ _), ?_⟩
    rw [mem_preimage]
    change (chartAt (ESpace n) (proj q)).symm (chartAt (ESpace n) (proj q) (proj q)) ∈ chosenGood n q
    rw [(chartAt (ESpace n) (proj q)).left_inv (mem_chart_source _ _)]
    exact (chosenGood_spec n q).2.1
  have hopen : IsOpen ((chartAt (ESpace n) (proj q)).target ∩
      (chartAt (ESpace n) (proj q)).symm ⁻¹' chosenGood n q) :=
    (chartAt (ESpace n) (proj q)).isOpen_inter_preimage_symm (chosenGood_spec n q).1.1
  have heq : writtenInExtChartAt 𝓘(ℝ, ESpace n) 𝓘(ℝ, ESpace n) q proj =ᶠ[
      𝓝 (extChartAt 𝓘(ℝ, ESpace n) q q)] id := by
    filter_upwards [hopen.mem_nhds hmem] with z hz
    change chartAt (ESpace n) (proj q) (proj ((chosenSheet n q).symm
      ((chartAt (ESpace n) (proj q)).symm z))) = z
    rw [show proj ((chosenSheet n q).symm ((chartAt (ESpace n) (proj q)).symm z)) =
      (chartAt (ESpace n) (proj q)).symm z from (chosenSheet n q).right_inv hz.2]
    exact (chartAt (ESpace n) (proj q)).right_inv hz.1
  change fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, ESpace n) 𝓘(ℝ, ESpace n) q proj)
      (range (𝓘(ℝ, ESpace n) : ESpace n → ESpace n)) (extChartAt 𝓘(ℝ, ESpace n) q q) v = v
  rw [show range (𝓘(ℝ, ESpace n) : ESpace n → ESpace n) = univ from range_id,
      fderivWithin_univ, Filter.EventuallyEq.fderiv_eq heq, fderiv_id]
  rfl

set_option maxHeartbeats 1300000 in
lemma univCov_riemannianBundle
    [g : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, ESpace n) x)]
    [hg : IsContMDiffRiemannianBundle 𝓘(ℝ, ESpace n) ∞ (ESpace n)
      (fun x : M => TangentSpace 𝓘(ℝ, ESpace n) x)] :
    ∃ _ : RiemannianBundle (fun q : UnivCov M x₀ => TangentSpace 𝓘(ℝ, ESpace n) q),
      IsContMDiffRiemannianBundle 𝓘(ℝ, ESpace n) ∞ (ESpace n)
        (fun q : UnivCov M x₀ => TangentSpace 𝓘(ℝ, ESpace n) q) ∧
      ∀ (q : UnivCov M x₀) (v : TangentSpace 𝓘(ℝ, ESpace n) q),
        ‖mfderiv 𝓘(ℝ, ESpace n) 𝓘(ℝ, ESpace n) proj q v‖ₑ = ‖v‖ₑ := by
  let gN : RiemannianBundle (fun q : UnivCov M x₀ => TangentSpace 𝓘(ℝ, ESpace n) q) :=
    ⟨⟨fun q => g.g.inner (proj q), fun q => g.g.symm (proj q), fun q => g.g.pos (proj q),
      fun q => g.g.continuousAt (proj q), fun q => g.g.isVonNBounded (proj q)⟩⟩
  refine ⟨gN, ?_, ?_⟩
  · obtain ⟨b, hb, hb'⟩ := hg.exists_contMDiff
    let bN : ∀ q : UnivCov M x₀,
        TangentSpace 𝓘(ℝ, ESpace n) q →L[ℝ] TangentSpace 𝓘(ℝ, ESpace n) q →L[ℝ] ℝ :=
      fun q => b (proj q)
    refine ⟨bN, fun q => ?_, fun q => hb' (proj q)⟩
    have H := hb (proj q)
    rw [contMDiffAt_section] at H ⊢
    apply (H.comp q ((contMDiff_proj (n := n)) q)).congr_of_eventuallyEq
    filter_upwards [(chartAt (ESpace n) q).open_source.mem_nhds (mem_chart_source (ESpace n) q)] with r hr
    have hr' : proj r ∈ (chartAt (ESpace n) (proj q)).source := hr.2
    ext v w
    simp only [Function.comp_apply, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply]
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      univCov_coordChange_eq (n := n) hr, hr, hr']
    rfl
  · intro q v
    rw [univCov_mfderiv_proj (n := n) q v]
    rfl

lemma local_isometry_univCov
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, ESpace n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, ESpace n) ∞ (ESpace n)
      (fun x : M => TangentSpace 𝓘(ℝ, ESpace n) x)]
    [IsRiemannianManifold 𝓘(ℝ, ESpace n) M]
    [T2Space (UnivCov M x₀)]
    [rbN : RiemannianBundle (fun q : UnivCov M x₀ => TangentSpace 𝓘(ℝ, ESpace n) q)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, ESpace n) ∞ (ESpace n)
      (fun q : UnivCov M x₀ => TangentSpace 𝓘(ℝ, ESpace n) q)]
    [IsContinuousRiemannianBundle (ESpace n)
      (fun q : UnivCov M x₀ => TangentSpace 𝓘(ℝ, ESpace n) q)]
    [CompactSpace (UnivCov M x₀)]
    (hnorm : ∀ (q : UnivCov M x₀) (v : TangentSpace 𝓘(ℝ, ESpace n) q),
      ‖mfderiv 𝓘(ℝ, ESpace n) 𝓘(ℝ, ESpace n) proj q v‖ₑ = ‖v‖ₑ) :
    letI : EMetricSpace (UnivCov M x₀) :=
      EMetricSpace.ofRiemannianMetric 𝓘(ℝ, ESpace n) (UnivCov M x₀)
    ∀ x : UnivCov M x₀, ∃ U : Set (UnivCov M x₀), IsOpen U ∧ x ∈ U ∧
      ∀ a ∈ U, ∀ b ∈ U, edist (proj a) (proj b) = edist a b := by
  let hb : HasGoodBasis M := hasGoodBasis_of_chartedSpace (E := ESpace n) (M := M)
  let _ : EMetricSpace (UnivCov M x₀) :=
    EMetricSpace.ofRiemannianMetric 𝓘(ℝ, ESpace n) (UnivCov M x₀)
  have hproj1 : ContMDiff 𝓘(ℝ, ESpace n) 𝓘(ℝ, ESpace n) 1 (proj (M := M) (x₀ := x₀)) :=
    (contMDiff_proj (n := n)).of_le (by simp)
  intro x
  let V := chosenGood n x
  let s := chosenSheet n x
  have hV_open : IsOpen V := (chosenGood_spec n x).1.1
  have hxV : proj x ∈ V := (chosenGood_spec n x).2.1
  obtain ⟨r, hr, hball⟩ := EMetric.isOpen_iff.mp hV_open (proj x) hxV
  obtain ⟨r₀, hr₀_pos, hr₀_le⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ ENNReal.ofReal r₀ ≤ r := by
    by_cases htop : r = ⊤
    · exact ⟨1, one_pos, by simp [htop]⟩
    · exact ⟨r.toReal, ENNReal.toReal_pos hr.ne' htop, (ENNReal.ofReal_toReal htop).le⟩
  have hball₀ : Metric.eball (proj x) (ENNReal.ofReal r₀) ⊆ V :=
    (Metric.eball_subset_eball hr₀_le).trans hball
  let U := s.source ∩ proj ⁻¹' Metric.eball (proj x) (ENNReal.ofReal (r₀ / 3))
  have hU_open : IsOpen U := s.open_source.inter (Metric.isOpen_eball.preimage (continuous_proj hb))
  have hxU : x ∈ U :=
    ⟨mem_sheet_self hxV, by
      change edist (proj x) (proj x) < ENNReal.ofReal (r₀ / 3)
      simpa using hr₀_pos⟩
  have hs_inv_smooth : ContMDiffOn 𝓘(ℝ, ESpace n) 𝓘(ℝ, ESpace n) 1 s.symm V :=
    (contMDiffOn_sheetOPH_symm (n := n) x V (chosenGood_spec n x).1 hxV).of_le (by simp)
  have hnorm_inv : ∀ y ∈ V, ∀ v : TangentSpace 𝓘(ℝ, ESpace n) y,
      ‖mfderiv 𝓘(ℝ, ESpace n) 𝓘(ℝ, ESpace n) s.symm y v‖ₑ = ‖v‖ₑ := by
    intro y hy v
    have hcomp_id : (proj ∘ s.symm) =ᶠ[𝓝 y] id := by
      filter_upwards [hV_open.mem_nhds hy] with z hz
      exact s.right_inv hz
    have hmf : mfderiv 𝓘(ℝ, ESpace n) 𝓘(ℝ, ESpace n) proj (s.symm y)
        (mfderiv 𝓘(ℝ, ESpace n) 𝓘(ℝ, ESpace n) s.symm y v) = v := by
      have h1 := mfderiv_comp y
        (hproj1.mdifferentiable one_ne_zero (s.symm y))
        ((hs_inv_smooth.contMDiffAt (hV_open.mem_nhds hy)).mdifferentiableAt one_ne_zero)
      have h2 := congrArg (fun L => L v) h1
      change (mfderiv 𝓘(ℝ, ESpace n) 𝓘(ℝ, ESpace n) (proj ∘ s.symm) y) v = _ at h2
      have h3 : mfderiv 𝓘(ℝ, ESpace n) 𝓘(ℝ, ESpace n) (proj ∘ s.symm) y =
          mfderiv 𝓘(ℝ, ESpace n) 𝓘(ℝ, ESpace n) id y := hcomp_id.mfderiv_eq
      rw [h3, mfderiv_id] at h2
      exact h2.symm
    have h0 := hnorm (s.symm y) (mfderiv 𝓘(ℝ, ESpace n) 𝓘(ℝ, ESpace n) s.symm y v)
    rw [hmf] at h0
    rw [← h0]
    have hpy : proj (s.symm y) = y := s.right_inv hy
    generalize hs_eq : proj (s.symm y) = y' at hpy ⊢
    cases hpy
    rfl
  refine ⟨U, hU_open, hxU, fun a ha b hb => le_antisymm ?_ ?_⟩
  · change edist (proj a) (proj b) ≤ riemannianEDist 𝓘(ℝ, ESpace n) a b
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, ESpace n))]
    refine le_of_forall_gt fun L hL => ?_
    obtain ⟨γ, h0, h1, hγ, hlen, -⟩ :=
      exists_lt_locally_constant_of_riemannianEDist_lt hL zero_lt_one
    have hlen_eq : pathELength 𝓘(ℝ, ESpace n) (proj ∘ γ) 0 1 =
        pathELength 𝓘(ℝ, ESpace n) γ 0 1 := by
      rw [pathELength_eq_lintegral_mfderiv_Icc, pathELength_eq_lintegral_mfderiv_Icc]
      refine lintegral_congr fun t => ?_
      rw [mfderiv_comp t (hproj1.mdifferentiable one_ne_zero (γ t)) (hγ.mdifferentiable one_ne_zero t)]
      exact hnorm (γ t) _
    calc riemannianEDist 𝓘(ℝ, ESpace n) (proj a) (proj b)
        ≤ pathELength 𝓘(ℝ, ESpace n) (proj ∘ γ) 0 1 :=
          riemannianEDist_le_pathELength (hproj1.comp hγ).contMDiffOn
            (congrArg proj h0) (congrArg proj h1) zero_le_one
      _ = pathELength 𝓘(ℝ, ESpace n) γ 0 1 := hlen_eq
      _ < L := hlen
  · change riemannianEDist 𝓘(ℝ, ESpace n) a b ≤ edist (proj a) (proj b)
    have hda : edist (proj x) (proj a) < ENNReal.ofReal (r₀ / 3) := by
      have : proj a ∈ Metric.eball (proj x) (ENNReal.ofReal (r₀ / 3)) := ha.2
      rwa [Metric.mem_eball, edist_comm] at this
    have hdb : edist (proj x) (proj b) < ENNReal.ofReal (r₀ / 3) := by
      have : proj b ∈ Metric.eball (proj x) (ENNReal.ofReal (r₀ / 3)) := hb.2
      rwa [Metric.mem_eball, edist_comm] at this
    have hdab : edist (proj a) (proj b) < ENNReal.ofReal (2 * r₀ / 3) := by
      calc edist (proj a) (proj b)
          ≤ edist (proj a) (proj x) + edist (proj x) (proj b) := edist_triangle _ _ _
        _ = edist (proj x) (proj a) + edist (proj x) (proj b) := by rw [edist_comm (proj a) (proj x)]
        _ < ENNReal.ofReal (r₀ / 3) + ENNReal.ofReal (r₀ / 3) := ENNReal.add_lt_add hda hdb
        _ = ENNReal.ofReal (2 * r₀ / 3) := by
            rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
            congr 1; ring
    refine le_of_forall_gt fun L hL => ?_
    let L' := min L (ENNReal.ofReal (2 * r₀ / 3))
    have hL'_gt : riemannianEDist 𝓘(ℝ, ESpace n) (proj a) (proj b) < L' := by
      rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, ESpace n))]
      exact lt_min hL hdab
    obtain ⟨σ, hσ0, hσ1, hσ, hσlen, -⟩ :=
      exists_lt_locally_constant_of_riemannianEDist_lt hL'_gt zero_lt_one
    have hσ_in_V : ∀ t ∈ Set.Icc (0 : ℝ) 1, σ t ∈ V := by
      intro t ht
      apply hball₀
      rw [Metric.mem_eball, edist_comm]
      calc edist (proj x) (σ t)
          ≤ edist (proj x) (proj a) + edist (proj a) (σ t) := edist_triangle _ _ _
        _ ≤ edist (proj x) (proj a) + pathELength 𝓘(ℝ, ESpace n) σ 0 t := by
            gcongr
            rw [IsRiemannianManifold.out (I := 𝓘(ℝ, ESpace n))]
            exact riemannianEDist_le_pathELength hσ.contMDiffOn hσ0 rfl ht.1
        _ ≤ edist (proj x) (proj a) + pathELength 𝓘(ℝ, ESpace n) σ 0 1 := by
            gcongr
            exact ht.2
        _ < ENNReal.ofReal (r₀ / 3) + ENNReal.ofReal (2 * r₀ / 3) :=
            ENNReal.add_lt_add hda (hσlen.trans_le (min_le_right _ _))
        _ = ENNReal.ofReal r₀ := by
            rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
            congr 1; ring
    let σtilde : ℝ → UnivCov M x₀ := s.symm ∘ σ
    have hσtilde_smooth : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ESpace n) 1 σtilde (Set.Icc 0 1) :=
      hs_inv_smooth.comp hσ.contMDiffOn hσ_in_V
    have hσtilde_len : pathELength 𝓘(ℝ, ESpace n) σtilde 0 1 =
        pathELength 𝓘(ℝ, ESpace n) σ 0 1 := by
      rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      have htV : σ t ∈ V := hσ_in_V t ⟨ht.1.le, ht.2.le⟩
      rw [mfderiv_comp t
        ((hs_inv_smooth.contMDiffAt (hV_open.mem_nhds htV)).mdifferentiableAt one_ne_zero)
        (hσ.mdifferentiable one_ne_zero t)]
      exact hnorm_inv (σ t) htV _
    have h0 : σtilde 0 = a := by
      change s.symm (σ 0) = a
      rw [hσ0]
      exact s.left_inv ha.1
    have h1 : σtilde 1 = b := by
      change s.symm (σ 1) = b
      rw [hσ1]
      exact s.left_inv hb.1
    calc riemannianEDist 𝓘(ℝ, ESpace n) a b
        ≤ pathELength 𝓘(ℝ, ESpace n) σtilde 0 1 :=
          riemannianEDist_le_pathELength hσtilde_smooth h0 h1 zero_le_one
      _ = pathELength 𝓘(ℝ, ESpace n) σ 0 1 := hσtilde_len
      _ < L' := hσlen
      _ ≤ L := min_le_left _ _

end SmoothAndMetric

end OMA_H3_Aux

open scoped Bundle ContDiff Manifold in
theorem OMA.solution : OMA.R_mo_414063_R1.H3 := by
  intro n M em cs sm rb sb rm cp ne hn ⟨x₀, hfin⟩
  have hb : OMA_H3_Aux.HasGoodBasis M :=
    OMA_H3_Aux.hasGoodBasis_of_chartedSpace (E := OMA_H3_Aux.ESpace n) (M := M)
  let _ := hfin
  let _ := OMA_H3_Aux.univCovTopology M x₀
  let _ := OMA_H3_Aux.univCovChartedSpace n M x₀
  have := OMA_H3_Aux.isManifold_univCov (n := n) (M := M) (x₀ := x₀)
  have : T2Space (OMA_H3_Aux.UnivCov M x₀) := OMA_H3_Aux.t2Space_univCov hb
  have : CompactSpace (OMA_H3_Aux.UnivCov M x₀) :=
    OMA_H3_Aux.compactSpace_univCov hb (fun _ => OMA_H3_Aux.exists_goodOpen_compact_subset (E := OMA_H3_Aux.ESpace n))
  obtain ⟨rbN, sbN, hnorm⟩ := OMA_H3_Aux.univCov_riemannianBundle (n := n) (M := M) (x₀ := x₀)
  let _ := rbN
  have := sbN
  have : IsContinuousRiemannianBundle (OMA_H3_Aux.ESpace n)
      (fun q : OMA_H3_Aux.UnivCov M x₀ => TangentSpace 𝓘(ℝ, OMA_H3_Aux.ESpace n) q) :=
    let ⟨g, hg, hi⟩ := sbN.exists_contMDiff; ⟨g, hg.continuous, hi⟩
  let _ : EMetricSpace (OMA_H3_Aux.UnivCov M x₀) :=
    EMetricSpace.ofRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (OMA_H3_Aux.UnivCov M x₀)
  refine ⟨OMA_H3_Aux.UnivCov M x₀, inferInstance, inferInstance, inferInstance,
    rbN, sbN, inferInstance, inferInstance, ⟨OMA_H3_Aux.basePt⟩,
    OMA_H3_Aux.simplyConnectedSpace_univCov hb,
    OMA_H3_Aux.proj,
    OMA_H3_Aux.local_isometry_univCov hnorm⟩
