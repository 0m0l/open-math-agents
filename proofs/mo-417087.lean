import OMAStatements.S_mo_417087

open OMA.S_mo_417087
open Set Metric
open scoped Pointwise

namespace OMA.P_mo_417087

lemma cf_of {X : Type*} [MetricSpace X] {f : X → ℝ} {K : Set X}
    (hc : Continuous f) (hk : IsCompact K) (hf : (f '' Kᶜ).Finite) : f ∈ Cf X := by
  refine ⟨hc, ?_, K, hk, hf⟩
  rw [← image_univ, ← union_compl_self K, image_union]
  exact (hk.image hc).isBounded.union hf.isBounded

lemma lc_of_finite {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hc : Continuous f) (hf : (range f).Finite) : IsLocallyConstant f := by
  letI : Finite (range f) := hf.to_subtype
  let g : X → range f := fun x => ⟨f x, ⟨x, rfl⟩⟩
  have hg : Continuous g := hc.subtype_mk _
  exact ((IsLocallyConstant.iff_continuous g).2 hg).comp Subtype.val

lemma restrict_lc {X : Type*} [TopologicalSpace X] {f : X → ℝ} {S T : Set X}
    (h : IsLocallyConstant (fun x : S => f x)) (hst : T ⊆ S) :
    IsLocallyConstant (fun x : T => f x) := by
  exact h.comp_continuous (continuous_subtype_val.subtype_mk (fun x : T => hst x.2))

lemma cf_bf {X : Type*} [MetricSpace X] {f : X → ℝ} (hf : f ∈ Cf X) : f ∈ Bf X := by
  obtain ⟨hc, _, K, hk, hf⟩ := hf
  refine ⟨K, hk, lc_of_finite (hc.comp continuous_subtype_val) ?_⟩
  rwa [← image_eq_range]

lemma cc_cf {X : Type*} [MetricSpace X] {f : X → ℝ} (hf : f ∈ Cc X) : f ∈ Cf X := by
  obtain ⟨hc, K, hk, hz⟩ := hf
  refine cf_of hc hk ((finite_singleton (0 : ℝ)).subset ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact hz x hx

lemma finite_outer {X : Type*} [MetricSpace X] [ProperSpace X]
    (geo : ∀ x y : X, ∃ γ : Icc (0 : ℝ) (dist x y) → X,
      Isometry γ ∧ γ ⟨0, le_rfl, dist_nonneg⟩ = x ∧
        γ ⟨dist x y, dist_nonneg, le_rfl⟩ = y)
    (c : X) (r : ℝ) (hr : 0 ≤ r) (f : X → ℝ)
    (hl : IsLocallyConstant (fun x : ↥((ball c r)ᶜ) => f x)) :
    (f '' (ball c r)ᶜ).Finite := by
  have hs : sphere c r ⊆ (ball c r)ᶜ := by
    intro x hx
    change ¬ dist x c < r
    rw [mem_sphere.mp hx]
    exact lt_irrefl r
  letI : CompactSpace (sphere c r) := isCompact_iff_compactSpace.mp (isCompact_sphere c r)
  have hfin := (restrict_lc hl hs).range_finite
  rw [← image_eq_range] at hfin
  refine hfin.subset ?_
  rintro _ ⟨y, hy, rfl⟩
  have hy' : r ≤ dist c y := by
    rw [dist_comm]
    exact le_of_not_gt hy
  obtain ⟨γ, hγ, h0, h1⟩ := geo c y
  have hd (t : Icc (0 : ℝ) (dist c y)) : dist (γ t) c = t.val := by
    calc
      dist (γ t) c = dist (γ t) (γ ⟨0, le_rfl, dist_nonneg⟩) :=
        congrArg (dist (γ t)) h0.symm
      _ = dist t (⟨0, le_rfl, dist_nonneg⟩ : Icc (0 : ℝ) (dist c y)) := hγ.dist_eq _ _
      _ = t.val := by
        change dist t.val (0 : ℝ) = t.val
        rw [Real.dist_eq, sub_zero, abs_of_nonneg t.2.1]
  let a : Icc r (dist c y) → Icc (0 : ℝ) (dist c y) :=
    fun t => ⟨t, hr.trans t.2.1, t.2.2⟩
  let b : Icc r (dist c y) → ↥((ball c r)ᶜ) :=
    fun t => ⟨γ (a t), by
      change ¬ dist (γ (a t)) c < r
      rw [hd]
      exact not_lt_of_ge t.2.1⟩
  have ha : Continuous a := continuous_subtype_val.subtype_mk _
  have hb : Continuous b := (hγ.continuous.comp ha).subtype_mk _
  letI : PreconnectedSpace (Icc r (dist c y)) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have he := (hl.comp_continuous hb).apply_eq_of_preconnectedSpace
    (⟨r, le_rfl, hy'⟩ : Icc r (dist c y)) ⟨dist c y, hy', le_rfl⟩
  change f (γ ⟨r, hr, hy'⟩) = f (γ ⟨dist c y, dist_nonneg, le_rfl⟩) at he
  rw [h1] at he
  exact ⟨γ ⟨r, hr, hy'⟩, mem_sphere.mpr (hd _), he⟩

end OMA.P_mo_417087

open OMA.P_mo_417087

theorem OMA.solution : type_of% @OMA.S_mo_417087.main := by
  classical
  intro X _ _ geo
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext f
    constructor
    · rintro ⟨K, hk, hl⟩
      rcases isEmpty_or_nonempty X with he | hn
      · letI := he
        have hcf : f ∈ Cf X := cf_of continuous_of_discreteTopology hk (by
          have : f '' Kᶜ = ∅ := by ext x; simp
          rw [this]; exact finite_empty)
        exact ⟨f, hcf, 0, ⟨∅, isCompact_empty, by simp⟩, by simp⟩
      · let c : X := Classical.choice hn
        obtain ⟨r, hkr⟩ := hk.isBounded.subset_closedBall c
        let R := max r 0 + 1
        have hr : 0 ≤ R := by dsimp [R]; linarith [le_max_right r 0]
        have hs : (ball c R)ᶜ ⊆ Kᶜ := by
          intro x hx hxK
          have h := mem_closedBall.mp (hkr hxK)
          exact hx (mem_ball.mpr (by dsimp [R]; linarith [le_max_left r 0]))
        have hL := restrict_lc hl hs
        have hfin := finite_outer geo c R hr f hL
        let F : C(↥((ball c R)ᶜ), ℝ) := ⟨_, hL.continuous⟩
        obtain ⟨g, hg⟩ := F.exists_restrict_eq isOpen_ball.isClosed_compl
        have hEq : ∀ x ∈ (ball c R)ᶜ, g x = f x := by
          intro x hx
          exact congrArg (fun q : C(↥((ball c R)ᶜ), ℝ) => q ⟨x, hx⟩) hg
        have hsub : (closedBall c R)ᶜ ⊆ (ball c R)ᶜ := fun _ hx hy =>
          hx (ball_subset_closedBall hy)
        have hgf : (⇑g '' (closedBall c R)ᶜ).Finite := by
          refine hfin.subset ?_
          rintro _ ⟨x, hx, rfl⟩
          exact ⟨x, hsub hx, (hEq x (hsub hx)).symm⟩
        have hcf := cf_of g.continuous (isCompact_closedBall c R) hgf
        refine ⟨g, hcf, f - g, ⟨closedBall c R, isCompact_closedBall c R, ?_⟩, ?_⟩
        · intro x hx
          change f x - g x = 0
          rw [hEq x (hsub hx), sub_self]
        · ext x
          change g x + (f x - g x) = f x
          ring
    · rintro ⟨g, hg, h, ⟨K, hk, hz⟩, rfl⟩
      obtain ⟨L, hl, hloc⟩ := cf_bf hg
      refine ⟨K ∪ L, hk.union hl, ?_⟩
      have hsub : (K ∪ L)ᶜ ⊆ Lᶜ := fun _ hx hy => hx (Or.inr hy)
      have heq : (fun x : ↥((K ∪ L)ᶜ) => (g + h) x) =
          (fun x : ↥((K ∪ L)ᶜ) => g x) := by
        funext x
        change g x + h x = g x
        rw [hz x (fun hx => x.2 (Or.inl hx)), add_zero]
      rw [heq]
      exact restrict_lc hloc hsub
  · ext f
    constructor
    · intro hf
      exact ⟨hf.2, hf.1, cf_bf (cc_cf hf)⟩
    · rintro ⟨hb, hc, _⟩
      exact ⟨hc, hb⟩
  · ext f
    constructor
    · intro hf
      exact ⟨hf.2, cc_cf hf⟩
    · rintro ⟨hb, hc, _⟩
      exact ⟨hc, hb⟩
  · ext f
    exact and_comm
