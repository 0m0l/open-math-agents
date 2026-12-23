import OMAStatements.S_mo_368175


noncomputable section
open Set Metric Topology Filter
open scoped ContDiff
namespace OMA368

section P1
variable {V W F G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Smooth on a set: there is a global smooth extension. -/
def Sm (f : V → F) (S : Set V) : Prop := ∃ φ : V → F, ContDiff ℝ ∞ φ ∧ EqOn f φ S

/-- Lower Lipschitz bound on a set. -/
def LL (f : V → F) (S : Set V) : Prop := ∃ c > 0, ∀ x ∈ S, ∀ y ∈ S, c * ‖x - y‖ ≤ ‖f x - f y‖

theorem Sm.mono {f : V → F} {S T : Set V} (h : Sm f T) (hST : S ⊆ T) : Sm f S := by
  obtain ⟨φ, h1, h2⟩ := h; exact ⟨φ, h1, h2.mono hST⟩

theorem Sm.congr {f g : V → F} {S : Set V} (h : Sm f S) (hfg : EqOn g f S) : Sm g S := by
  obtain ⟨φ, h1, h2⟩ := h; exact ⟨φ, h1, hfg.trans h2⟩

theorem ContDiff.sm {f : V → F} (h : ContDiff ℝ ∞ f) (S : Set V) : Sm f S := ⟨f, h, fun _ _ => rfl⟩

theorem Sm.comp {g : W → F} {f : V → W} {S : Set V} {T : Set W} (hg : Sm g T) (hf : Sm f S)
    (h : MapsTo f S T) : Sm (fun x => g (f x)) S := by
  obtain ⟨φ, h1, h2⟩ := hg
  obtain ⟨ψ, h3, h4⟩ := hf
  exact ⟨fun x => φ (ψ x), h1.comp h3, fun x hx => by
    show g (f x) = φ (ψ x)
    rw [h2 (h hx), h4 hx]⟩

theorem Sm.prodMk {f : V → F} {g : V → G} {S : Set V} (hf : Sm f S) (hg : Sm g S) :
    Sm (fun x => (f x, g x)) S := by
  obtain ⟨φ, h1, h2⟩ := hf
  obtain ⟨ψ, h3, h4⟩ := hg
  exact ⟨fun x => (φ x, ψ x), h1.prodMk h3, fun x hx => by
    show (f x, g x) = (φ x, ψ x)
    rw [h2 hx, h4 hx]⟩

theorem Sm.add {f g : V → F} {S : Set V} (hf : Sm f S) (hg : Sm g S) :
    Sm (fun x => f x + g x) S := by
  obtain ⟨φ, h1, h2⟩ := hf
  obtain ⟨ψ, h3, h4⟩ := hg
  exact ⟨fun x => φ x + ψ x, h1.add h3, fun x hx => by
    show f x + g x = φ x + ψ x
    rw [h2 hx, h4 hx]⟩

theorem Sm.sub {f g : V → F} {S : Set V} (hf : Sm f S) (hg : Sm g S) :
    Sm (fun x => f x - g x) S := by
  obtain ⟨φ, h1, h2⟩ := hf
  obtain ⟨ψ, h3, h4⟩ := hg
  exact ⟨fun x => φ x - ψ x, h1.sub h3, fun x hx => by
    show f x - g x = φ x - ψ x
    rw [h2 hx, h4 hx]⟩

theorem Sm.smul {f : V → ℝ} {g : V → F} {S : Set V} (hf : Sm f S) (hg : Sm g S) :
    Sm (fun x => f x • g x) S := by
  obtain ⟨φ, h1, h2⟩ := hf
  obtain ⟨ψ, h3, h4⟩ := hg
  exact ⟨fun x => φ x • ψ x, h1.smul h3, fun x hx => by
    show f x • g x = φ x • ψ x
    rw [h2 hx, h4 hx]⟩

theorem Sm.continuousOn {f : V → F} {S : Set V} (hf : Sm f S) : ContinuousOn f S := by
  obtain ⟨φ, h1, h2⟩ := hf
  exact h1.continuous.continuousOn.congr h2

theorem Sm.fst {f : V → F × G} {S : Set V} (hf : Sm f S) : Sm (fun x => (f x).1) S := by
  obtain ⟨φ, h1, h2⟩ := hf
  exact ⟨fun x => (φ x).1, h1.fst, fun x hx => by
    show (f x).1 = (φ x).1
    rw [h2 hx]⟩

theorem Sm.snd {f : V → F × G} {S : Set V} (hf : Sm f S) : Sm (fun x => (f x).2) S := by
  obtain ⟨φ, h1, h2⟩ := hf
  exact ⟨fun x => (φ x).2, h1.snd, fun x hx => by
    show (f x).2 = (φ x).2
    rw [h2 hx]⟩

theorem sm_of_local [FiniteDimensional ℝ V] {f : V → F} {S : Set V} (hS : IsClosed S)
    (h : ∀ x ∈ S, ∃ O ∈ 𝓝 x, ∃ φ : V → F, ContDiffOn ℝ ∞ φ O ∧ EqOn f φ (S ∩ O)) : Sm f S := by
  classical
  have := exists_contMDiffMap_forall_mem_convex_of_local (I := modelWithCornersSelf ℝ V) (M := V)
    (F := F) (n := (⊤ : ℕ∞)) (t := fun x => if x ∈ S then {f x} else univ)
    (fun x => by
      by_cases hx : x ∈ S
      · simp [hx]
      · simp [hx, convex_univ]) (fun x => by
      by_cases hx : x ∈ S
      · obtain ⟨O, hO, φ, h1, h2⟩ := h x hx
        refine ⟨O, hO, φ, h1.contMDiffOn, fun y hy => ?_⟩
        by_cases hyS : y ∈ S
        · simp [hyS, h2 ⟨hyS, hy⟩]
        · simp [hyS]
      · refine ⟨Sᶜ, hS.isOpen_compl.mem_nhds hx, fun _ => 0, contMDiffOn_const, fun y hy => ?_⟩
        have : y ∉ S := hy
        simp [this])
  obtain ⟨g, hg⟩ := this
  refine ⟨g, g.contMDiff.contDiff, fun x hx => ?_⟩
  have := hg x
  simp only [hx, if_true, mem_singleton_iff] at this
  exact this.symm

theorem ud_of_contDiff {φ : V → F} (hφ : ContDiff ℝ ∞ φ) {S : Set V} (hS : IsCompact S)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ x ∈ S, ∀ y ∈ ball x δ, ∀ z ∈ ball x δ,
      ‖φ y - φ z - fderiv ℝ φ x (y - z)‖ ≤ ε * ‖y - z‖ := by
  have hc : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have h1 := hS.uniformContinuousAt_of_continuousAt (fderiv ℝ φ)
    (fun a _ => hc.continuousAt) (dist_mem_uniformity hε)
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_uniformity_dist.1 h1
  refine ⟨δ, hδ, fun x hx y hy z hz => ?_⟩
  refine (convex_ball x δ).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
    (fun w _ => (hφ.differentiable (by simp)).differentiableAt) (fun w hw => ?_) hz hy
  have := h2 (a := x) (b := w) (by rw [dist_comm]; exact hw) hx
  rw [← dist_eq_norm, dist_comm]
  exact le_of_lt this

theorem lip_of_contDiff [FiniteDimensional ℝ V] {φ : V → F} (hφ : ContDiff ℝ ∞ φ) {S : Set V}
    (hS : IsCompact S) : ∃ C > 0, ∀ x ∈ S, ∀ y ∈ S, ‖φ x - φ y‖ ≤ C * ‖x - y‖ := by
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall 0
  have hc : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0:V) R).image hc).isBounded.subset_closedBall 0
  refine ⟨max C 1, by positivity, fun x hx y hy => ?_⟩
  refine (convex_closedBall (0:V) R).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun w _ => (hφ.differentiable (by simp)).differentiableAt) (fun w hw => ?_) (hR hy) (hR hx)
  have := hC (mem_image_of_mem _ hw)
  rw [mem_closedBall_zero_iff] at this
  exact this.trans (le_max_left _ _)

theorem Sm.lip [FiniteDimensional ℝ V] {f : V → F} {S : Set V} (hf : Sm f S)
    (hS : IsCompact S) : ∃ C > 0, ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ C * ‖x - y‖ := by
  obtain ⟨φ, h1, h2⟩ := hf
  obtain ⟨C, hC, h⟩ := lip_of_contDiff h1 hS
  exact ⟨C, hC, fun x hx y hy => by rw [h2 hx, h2 hy]; exact h x hx y hy⟩

/-- Lipschitz bound on an interval from a finite closed cover. -/
theorem interval_lip {ι : Type*} [Finite ι] {φ : ℝ → F} {a b C : ℝ} (hab : a ≤ b)
    (hφ : ContinuousOn φ (Icc a b)) (T : ι → Set ℝ) (hT : ∀ i, IsClosed (T i))
    (hcov : Icc a b ⊆ ⋃ i, T i)
    (hL : ∀ i, ∀ x ∈ T i ∩ Icc a b, ∀ y ∈ T i ∩ Icc a b, ‖φ x - φ y‖ ≤ C * |x - y|) :
    ‖φ b - φ a‖ ≤ C * (b - a) := by
  set S : Set ℝ := {x | ‖φ x - φ a‖ ≤ C * (x - a)} with hSdef
  have hcl : IsClosed (S ∩ Icc a b) := by
    have : S ∩ Icc a b = Icc a b ∩ (fun x => C * (x - a) - ‖φ x - φ a‖) ⁻¹' (Ici 0) := by
      ext x; simp [hSdef, and_comm]
    rw [this]
    refine ContinuousOn.preimage_isClosed_of_isClosed ?_ isClosed_Icc isClosed_Ici
    exact (by fun_prop : ContinuousOn (fun x => C * (x - a)) (Icc a b)).sub
      ((hφ.sub continuousOn_const).norm)
  have hsub : Icc a b ⊆ S := by
    refine hcl.Icc_subset_of_forall_exists_gt (by simp [hSdef]) ?_
    rintro x ⟨hxS, hx⟩ y hy
    have hfreq : ∃ i, ∃ᶠ z in 𝓝[>] x, z ∈ T i := by
      by_contra hcon
      push Not at hcon
      have h1 : ∀ᶠ z in 𝓝[>] x, ∀ i, z ∉ T i := by
        rw [Filter.eventually_all]
        intro i
        exact hcon i
      have h2 : ∀ᶠ z in 𝓝[>] x, z ∈ Icc a b := by
        filter_upwards [Ioc_mem_nhdsGT hx.2] with z hz
        exact ⟨hx.1.trans hz.1.le, hz.2⟩
      obtain ⟨z, hz1, hz2⟩ := (h1.and h2).exists
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hz2)
      exact hz1 i hi
    obtain ⟨i, hi⟩ := hfreq
    have hxi : x ∈ T i := by
      have : x ∈ closure (T i) := by
        rw [mem_closure_iff_frequently]
        exact hi.filter_mono nhdsWithin_le_nhds
      rwa [(hT i).closure_eq] at this
    have h2 : ∀ᶠ z in 𝓝[>] x, z ∈ Ioc x (min y b) :=
      Ioc_mem_nhdsGT (lt_min hy hx.2)
    obtain ⟨z, hz1, hz2⟩ := (hi.and_eventually h2).exists
    refine ⟨z, ?_, hz2.1, hz2.2.trans (min_le_left _ _)⟩
    have hzI : z ∈ Icc a b := ⟨hx.1.trans hz2.1.le, hz2.2.trans (min_le_right _ _)⟩
    have h3 := hL i z ⟨hz1, hzI⟩ x ⟨hxi, hx.1, hx.2.le⟩
    rw [abs_of_pos (sub_pos.2 hz2.1)] at h3
    show ‖φ z - φ a‖ ≤ C * (z - a)
    have h4 : ‖φ x - φ a‖ ≤ C * (x - a) := hxS
    calc ‖φ z - φ a‖ = ‖(φ z - φ x) + (φ x - φ a)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ C * (z - x) + C * (x - a) := add_le_add h3 h4
      _ = _ := by ring
  exact hsub ⟨hab, le_rfl⟩

/-- Lipschitz bound along a segment from a finite closed cover. -/
theorem segment_lip {ι : Type*} [Finite ι] {φ : V → F} {x y : V} {C : ℝ}
    (hφ : ContinuousOn φ (segment ℝ x y)) (T : ι → Set V) (hT : ∀ i, IsClosed (T i ∩ segment ℝ x y))
    (hcov : segment ℝ x y ⊆ ⋃ i, T i)
    (hL : ∀ i, ∀ u ∈ T i ∩ segment ℝ x y, ∀ v ∈ T i ∩ segment ℝ x y,
      ‖φ u - φ v‖ ≤ C * ‖u - v‖) :
    ‖φ y - φ x‖ ≤ C * ‖y - x‖ := by
  set γ : ℝ → V := fun t => x + t • (y - x) with hγ
  have hγc : Continuous γ := by fun_prop
  have hseg : ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ segment ℝ x y := by
    intro t ht
    rw [segment_eq_image']
    exact ⟨t, ht, rfl⟩
  have := interval_lip (φ := fun t => φ (γ t)) (C := C * ‖y - x‖) zero_le_one
    (hφ.comp hγc.continuousOn hseg) (fun i => γ ⁻¹' (T i ∩ segment ℝ x y))
    (fun i => (hT i).preimage hγc) (fun t ht => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (hseg t ht))
      exact mem_iUnion.2 ⟨i, hi, hseg t ht⟩) (fun i s hs t ht => by
      refine (hL i _ hs.1 _ ht.1).trans (le_of_eq ?_)
      have : γ s - γ t = (s - t) • (y - x) := by simp only [hγ]; module
      rw [this, norm_smul, Real.norm_eq_abs]; ring)
  simpa [hγ] using this

theorem LL.mono {f : V → F} {S T : Set V} (h : LL f T) (hST : S ⊆ T) : LL f S := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, hc, fun x hx y hy => h x (hST hx) y (hST hy)⟩

theorem LL.congr {f g : V → F} {S : Set V} (h : LL f S) (hfg : EqOn g f S) : LL g S := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, hc, fun x hx y hy => by rw [hfg hx, hfg hy]; exact h x hx y hy⟩

theorem LL.comp {g : W → F} {f : V → W} {S : Set V} {T : Set W} (hg : LL g T) (hf : LL f S)
    (h : MapsTo f S T) : LL (fun x => g (f x)) S := by
  obtain ⟨c, hc, h1⟩ := hg
  obtain ⟨d, hd, h2⟩ := hf
  refine ⟨c * d, by positivity, fun x hx y hy => ?_⟩
  calc c * d * ‖x - y‖ = c * (d * ‖x - y‖) := by ring
    _ ≤ c * ‖f x - f y‖ := by gcongr; exact h2 x hx y hy
    _ ≤ _ := h1 _ (h hx) _ (h hy)

theorem LL.injOn {f : V → F} {S : Set V} (h : LL f S) : InjOn f S := by
  obtain ⟨c, hc, h⟩ := h
  intro x hx y hy hxy
  have := h x hx y hy
  rw [hxy, sub_self, norm_zero] at this
  have h2 : ‖x - y‖ ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have := mul_pos hc hcon
    linarith
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)

/-- A left inverse with a Lipschitz bound gives a lower Lipschitz bound. -/
theorem LL.of_leftInv {f : V → F} {S : Set V} {C : ℝ}
    (h : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ C * ‖f x - f y‖) : LL f S := by
  refine ⟨(max C 1)⁻¹, by positivity, fun x hx y hy => ?_⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  exact (h x hx y hy).trans (by gcongr; exact le_max_left _ _)

theorem LL.of_local {f : V → F} {S : Set V} (hS : IsCompact S) (hf : ContinuousOn f S)
    (hi : InjOn f S) (h : ∀ x ∈ S, ∃ O ∈ 𝓝 x, LL f (S ∩ O)) : LL f S := by
  have key : ∃ c > 0, ∀ p ∈ S ×ˢ S, c * ‖p.1 - p.2‖ ≤ ‖f p.1 - f p.2‖ := by
    refine (hS.prod hS).induction_on (p := fun T : Set (V × V) => ∃ c > 0, ∀ p ∈ T,
      c * ‖p.1 - p.2‖ ≤ ‖f p.1 - f p.2‖) ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨c, hc, h⟩
      exact ⟨c, hc, fun p hp => h p (hst hp)⟩
    · rintro s t ⟨c, hc, h1⟩ ⟨d, hd, h2⟩
      refine ⟨min c d, lt_min hc hd, ?_⟩
      rintro p (hp | hp)
      · exact le_trans (by gcongr; exact min_le_left _ _) (h1 p hp)
      · exact le_trans (by gcongr; exact min_le_right _ _) (h2 p hp)
    · rintro ⟨x, y⟩ ⟨hx, hy⟩
      simp only at hx hy
      by_cases hxy : x = y
      · subst hxy
        obtain ⟨O, hO, c, hc, h1⟩ := h x hx
        refine ⟨(S ∩ O) ×ˢ (S ∩ O), ?_, c, hc, fun p hp => h1 _ hp.1 _ hp.2⟩
        rw [nhdsWithin_prod_eq]
        exact Filter.prod_mem_prod (inter_mem_nhdsWithin _ hO) (inter_mem_nhdsWithin _ hO)
      · have hne : f x ≠ f y := fun hh => hxy (hi hx hy hh)
        have hd : 0 < ‖f x - f y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
        have c1 : ContinuousWithinAt (fun p : V × V => ‖f p.1 - f p.2‖) (S ×ˢ S) (x, y) := by
          have h1 : ContinuousWithinAt (fun p : V × V => f p.1) (S ×ˢ S) (x, y) :=
            ContinuousWithinAt.comp (t := S) (hf x hx) continuousWithinAt_fst (fun p hp => hp.1)
          have h2 : ContinuousWithinAt (fun p : V × V => f p.2) (S ×ˢ S) (x, y) :=
            ContinuousWithinAt.comp (t := S) (hf y hy) continuousWithinAt_snd (fun p hp => hp.2)
          exact (h1.sub h2).norm
        have c2 : ContinuousWithinAt (fun p : V × V => ‖p.1 - p.2‖) (S ×ˢ S) (x, y) := by
          fun_prop
        have e1 := c1.eventually (lt_mem_nhds (half_lt_self hd))
        have e2 := c2.eventually (gt_mem_nhds (lt_add_one ‖x - y‖))
        refine ⟨_, e1.and e2, ‖f x - f y‖ / 2 / (‖x - y‖ + 1), by positivity, ?_⟩
        rintro p ⟨hp1, hp2⟩
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        calc _ ≤ ‖f x - f y‖ / 2 * (‖x - y‖ + 1) := by gcongr
          _ ≤ _ := by gcongr
  obtain ⟨c, hc, h⟩ := key
  exact ⟨c, hc, fun x hx y hy => h (x, y) ⟨hx, hy⟩⟩

/-- Injectivity of the derivative from lower bounds on a convex set with interior. -/
theorem fderiv_inj_of_LL {f : V → F} {f' : V →L[ℝ] F} {S : Set V} (hS : Convex ℝ S)
    {x x0 : V} (hx : x ∈ S) (hx0 : x0 ∈ interior S) (hf : HasFDerivAt f f' x)
    (b : V →ₗ[ℝ] W) {c : ℝ} (hc : 0 < c)
    (h1 : ∀ y ∈ S, ∀ z ∈ S, b y = b z → c * ‖y - z‖ ≤ ‖f y - f z‖)
    (h2 : ∀ y ∈ S, ∀ z ∈ S, c * ‖b y - b z‖ ≤ ‖f y - f z‖) (h : V) (hh : f' h = 0) : h = 0 := by
  obtain ⟨ρ, hρ, hball⟩ : ∃ ρ : ℝ, 0 < ρ ∧ x0 + ρ • h ∈ S := by
    have hcont : ContinuousAt (fun ρ : ℝ => x0 + ρ • h) 0 := by fun_prop
    have : ∀ᶠ ρ : ℝ in 𝓝 0, x0 + ρ • h ∈ S := by
      refine hcont.eventually_mem ?_
      simpa using mem_interior_iff_mem_nhds.1 hx0
    obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 this
    exact ⟨ε / 2, by positivity, h3 (by simp [abs_of_pos hε]; linarith)⟩
  have hx0S := interior_subset hx0
  -- difference quotient along two rays
  have key : Tendsto (fun s : ℝ => s⁻¹ • (f (x + s • (x0 + ρ • h - x)) - f (x + s • (x0 - x))))
      (𝓝[>] 0) (𝓝 0) := by
    have d1 := (hf.hasLineDerivAt (x0 + ρ • h - x)).tendsto_slope_zero_right
    have d2 := (hf.hasLineDerivAt (x0 - x)).tendsto_slope_zero_right
    have := d1.sub d2
    have e : f' (x0 + ρ • h - x) - f' (x0 - x) = 0 := by
      rw [← map_sub]
      have : x0 + ρ • h - x - (x0 - x) = ρ • h := by abel
      rw [this, map_smul, hh, smul_zero]
    rw [e] at this
    refine this.congr (fun s => ?_)
    rw [← smul_sub]; congr 1; abel
  have mem1 : ∀ s ∈ Ioc (0:ℝ) 1, x + s • (x0 + ρ • h - x) ∈ S := fun s hs =>
    hS.add_smul_sub_mem hx hball ⟨hs.1.le, hs.2⟩
  have mem2 : ∀ s ∈ Ioc (0:ℝ) 1, x + s • (x0 - x) ∈ S := fun s hs =>
    hS.add_smul_sub_mem hx hx0S ⟨hs.1.le, hs.2⟩
  have hdiff : ∀ s : ℝ, x + s • (x0 + ρ • h - x) - (x + s • (x0 - x)) = (s * ρ) • h := by
    intro s; module
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT one_pos
  have hbh : b h = 0 := by
    have : c * (ρ * ‖b h‖) ≤ 0 := by
      refine ge_of_tendsto key.norm ?_ |>.trans (by simp)
      filter_upwards [hev] with s hs
      have := h2 _ (mem1 s hs) _ (mem2 s hs)
      rw [← map_sub, hdiff, map_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (mul_pos hs.1 hρ)] at this
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs.1), le_inv_mul_iff₀ hs.1]
      calc _ = c * (s * ρ * ‖b h‖) := by ring
        _ ≤ _ := this
    have h3 : ‖b h‖ ≤ 0 := by
      by_contra hcon
      push Not at hcon
      have : 0 < c * (ρ * ‖b h‖) := by positivity
      linarith
    exact norm_le_zero_iff.1 h3
  have : c * (ρ * ‖h‖) ≤ 0 := by
    refine ge_of_tendsto key.norm ?_ |>.trans (by simp)
    filter_upwards [hev] with s hs
    have := h1 _ (mem1 s hs) _ (mem2 s hs) (by
      rw [← sub_eq_zero, ← map_sub, hdiff, map_smul, hbh, smul_zero])
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hs.1 hρ)] at this
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs.1), le_inv_mul_iff₀ hs.1]
    calc _ = c * (s * ρ * ‖h‖) := by ring
      _ ≤ _ := this
  have h3 : ‖h‖ ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have : 0 < c * (ρ * ‖h‖) := by positivity
    linarith
  exact norm_le_zero_iff.1 h3

/-- Smooth maps with injective derivative are lower Lipschitz locally. -/
theorem LL_nhds [FiniteDimensional ℝ V] {φ : V → F} {φ' : V →L[ℝ] F} {x : V}
    (h : HasStrictFDerivAt φ φ' x) (hinj : ∀ v, φ' v = 0 → v = 0) : ∃ O ∈ 𝓝 x, LL φ O := by
  obtain ⟨K, hK, hA⟩ := (φ' : V →ₗ[ℝ] F).exists_antilipschitzWith
    (LinearMap.ker_eq_bot'.2 (fun v hv => hinj v hv))
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have h1 : ∀ v, ‖v‖ ≤ K * ‖φ' v‖ := fun v => by
    have := hA.le_mul_dist v 0
    simpa using this
  have := h.isLittleO.def (c := (2 * (K:ℝ))⁻¹) (by positivity)
  rw [nhds_prod_eq] at this
  obtain ⟨O, hO, h2⟩ := (Filter.eventually_prod_self_iff
    (r := fun a b => ‖φ a - φ b - φ' (a - b)‖ ≤ (2 * (K:ℝ))⁻¹ * ‖a - b‖)).1 this
  refine ⟨O, hO, (2 * (K:ℝ))⁻¹, by positivity, fun y hy z hz => ?_⟩
  have h3 := h2 y hy z hz
  have h4 := h1 (y - z)
  have h5 : ‖φ' (y - z)‖ ≤ ‖φ y - φ z‖ + ‖φ y - φ z - φ' (y - z)‖ := by
    have : φ' (y - z) = (φ y - φ z) - (φ y - φ z - φ' (y - z)) := by abel
    conv_lhs => rw [this]
    exact norm_sub_le _ _
  have h6 : (K:ℝ)⁻¹ * ‖y - z‖ ≤ ‖φ' (y - z)‖ := by
    rw [inv_mul_le_iff₀ hK']; exact h4
  have h7 : (2 * (K:ℝ))⁻¹ * ‖y - z‖ + (2 * (K:ℝ))⁻¹ * ‖y - z‖ = (K:ℝ)⁻¹ * ‖y - z‖ := by
    field_simp; ring
  linarith

theorem embed_nhds [FiniteDimensional ℝ V] {φ : V → F} (hφ : ContDiff ℝ ∞ φ) {P : Set V}
    (hP : IsCompact P) (hi : InjOn φ P) (hd : ∀ x ∈ P, ∀ v, fderiv ℝ φ x v = 0 → v = 0)
    {U0 : Set V} (hU0 : IsOpen U0) (hPU : P ⊆ U0) :
    ∃ U, IsOpen U ∧ P ⊆ U ∧ U ⊆ U0 ∧ IsEmbedding (fun t : U => φ t) ∧ InjOn φ U ∧
      ∀ x ∈ U, ∀ v, fderiv ℝ φ x v = 0 → v = 0 := by
  have key : ∃ O : Set (V × V), IsOpen O ∧ P ×ˢ P ⊆ O ∧ ∀ p ∈ O, φ p.1 = φ p.2 → p.1 = p.2 := by
    refine (hP.prod hP).induction_on (p := fun T : Set (V × V) => ∃ O : Set (V × V), IsOpen O ∧
      T ⊆ O ∧ ∀ p ∈ O, φ p.1 = φ p.2 → p.1 = p.2) ⟨∅, isOpen_empty, le_rfl, by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨O, h1, h2, h3⟩
      exact ⟨O, h1, hst.trans h2, h3⟩
    · rintro s t ⟨O, h1, h2, h3⟩ ⟨O', h1', h2', h3'⟩
      refine ⟨O ∪ O', h1.union h1', union_subset_union h2 h2', ?_⟩
      rintro p (hp | hp)
      · exact h3 p hp
      · exact h3' p hp
    · rintro ⟨x, y⟩ ⟨hx, hy⟩
      simp only at hx hy
      by_cases hxy : x = y
      · subst hxy
        obtain ⟨O, hO, hLL⟩ := LL_nhds (hφ.contDiffAt.hasStrictFDerivAt (x := x) (by simp)) (hd x hx)
        obtain ⟨O', hO', hop, hxO⟩ := _root_.mem_nhds_iff.1 hO
        refine ⟨O' ×ˢ O', mem_nhdsWithin_of_mem_nhds ((hop.prod hop).mem_nhds ⟨hxO, hxO⟩), O' ×ˢ O',
          hop.prod hop, le_rfl, fun p hp hpp => hLL.injOn (hO' hp.1) (hO' hp.2) hpp⟩
      · have hne : φ x ≠ φ y := fun hh => hxy (hi hx hy hh)
        have hop : IsOpen {p : V × V | φ p.1 ≠ φ p.2} :=
          isOpen_ne_fun (hφ.continuous.comp continuous_fst) (hφ.continuous.comp continuous_snd)
        exact ⟨_, mem_nhdsWithin_of_mem_nhds (hop.mem_nhds hne), _, hop, le_rfl,
          fun p hp hpp => absurd hpp hp⟩
  obtain ⟨O, hO, hPO, hO3⟩ := key
  obtain ⟨u, v, hu, hv, hPu, hPv, huv⟩ := generalized_tube_lemma hP hP hO hPO
  -- openness of the immersion set
  have hop2 : ∃ U1, IsOpen U1 ∧ P ⊆ U1 ∧ ∀ x ∈ U1, ∀ w, fderiv ℝ φ x w = 0 → w = 0 := by
    have hset : IsOpen {A : V →L[ℝ] F | Function.Injective A} := by
      exact ContinuousLinearMap.isOpen_injective
    refine ⟨(fderiv ℝ φ) ⁻¹' {A : V →L[ℝ] F | Function.Injective A},
      hset.preimage (hφ.continuous_fderiv (by simp)), fun x hx => ?_, fun x hx w hw => ?_⟩
    · exact (injective_iff_map_eq_zero (fderiv ℝ φ x)).2 (hd x hx)
    · exact (injective_iff_map_eq_zero (fderiv ℝ φ x)).1 hx w hw
  obtain ⟨U1, hU1, hPU1, hU1d⟩ := hop2
  obtain ⟨K, hK, hPK, hKU⟩ := exists_compact_between hP (((hu.inter hv).inter hU0).inter hU1)
    (fun x hx => ⟨⟨⟨hPu hx, hPv hx⟩, hPU hx⟩, hPU1 hx⟩)
  have hinj : InjOn φ K := fun x hx y hy hxy =>
    hO3 (x, y) (huv ⟨(hKU hx).1.1.1, (hKU hy).1.1.2⟩) hxy
  refine ⟨interior K, isOpen_interior, hPK, fun x hx => (hKU (interior_subset hx)).1.2, ?_,
    hinj.mono interior_subset, fun x hx => hU1d x (hKU (interior_subset hx)).2⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have h1 : IsEmbedding (fun t : K => φ t) := by
    refine (Continuous.isClosedEmbedding (hφ.continuous.comp continuous_subtype_val) ?_).isEmbedding
    intro a b hab
    exact Subtype.ext (hinj a.2 b.2 hab)
  exact h1.comp (IsEmbedding.inclusion interior_subset)

end P1
end OMA368
end

noncomputable section
open Set Metric Topology Filter
open scoped ContDiff
namespace OMA368

section P2

/-- Closed face of the standard simplex. -/
def Dl {ι : Type*} [Fintype ι] (σ : Finset ι) : Set (ι → ℝ) :=
  {t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1 ∧ ∀ i ∉ σ, t i = 0}

/-- Finite abstract simplicial complex, given by faces. -/
structure Cx (ι : Type*) where
  faces : Set (Finset ι)
  nonempty : ∀ σ ∈ faces, σ.Nonempty
  down : ∀ σ ∈ faces, ∀ τ ⊆ σ, τ.Nonempty → τ ∈ faces

def Cx.real {ι : Type*} [Fintype ι] (L : Cx ι) : Set (ι → ℝ) := {t | ∃ σ ∈ L.faces, t ∈ Dl σ}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def lin {ι : Type*} [Fintype ι] (c : ι → V) : (ι → ℝ) →ₗ[ℝ] V := Fintype.linearCombination ℝ c

theorem lin_apply {ι : Type*} [Fintype ι] (c : ι → V) (t : ι → ℝ) : lin c t = ∑ i, t i • c i := rfl

theorem lin_single {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → V) (i : ι) :
    lin c (Pi.single i 1) = c i := by
  rw [lin_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

theorem convex_Dl {ι : Type*} [Fintype ι] (σ : Finset ι) : Convex ℝ (Dl σ) := by
  rintro x ⟨h1, h2, h3⟩ y ⟨g1, g2, g3⟩ a b ha hb hab
  refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
  · have := h1 i; have := g1 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, h2, g2, mul_one, hab]
  · simp [h3 i hi, g3 i hi]

theorem Dl_mono {ι : Type*} [Fintype ι] {σ τ : Finset ι} (h : σ ⊆ τ) : Dl σ ⊆ Dl τ :=
  fun _ ht => ⟨ht.1, ht.2.1, fun i hi => ht.2.2 i (fun h' => hi (h h'))⟩

theorem single_mem_Dl {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : Finset ι} {i : ι} (h : i ∈ σ) :
    Pi.single i (1:ℝ) ∈ Dl σ := by
  refine ⟨fun j => ?_, by simp, fun j hj => ?_⟩
  · by_cases hj : j = i
    · subst hj; simp
    · simp [Pi.single_eq_of_ne hj]
  · have : j ≠ i := fun h' => hj (h' ▸ h)
    simp [Pi.single_eq_of_ne this]

theorem Dl_le_one {ι : Type*} [Fintype ι] {σ : Finset ι} {t : ι → ℝ} (ht : t ∈ Dl σ) (i : ι) :
    t i ≤ 1 := by
  rw [← ht.2.1]; exact Finset.single_le_sum (fun j _ => ht.1 j) (Finset.mem_univ i)

theorem isCompact_Dl {ι : Type*} [Fintype ι] (σ : Finset ι) : IsCompact (Dl σ) := by
  have h1 : Dl σ ⊆ Set.pi univ (fun _ : ι => Icc (0:ℝ) 1) :=
    fun t ht i _ => ⟨ht.1 i, Dl_le_one ht i⟩
  refine (isCompact_univ_pi (fun _ => isCompact_Icc)).of_isClosed_subset ?_ h1
  have : Dl σ = (⋂ i, {t : ι → ℝ | 0 ≤ t i}) ∩ ({t : ι → ℝ | ∑ i, t i = 1} ∩
      ⋂ i, ⋂ (_ : i ∉ σ), {t : ι → ℝ | t i = 0}) := by
    ext t; simp [Dl]
  rw [this]
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i))
    (IsClosed.inter (isClosed_eq (by fun_prop) continuous_const) ?_)
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply i) continuous_const

theorem Cx.isCompact_real {ι : Type*} [Fintype ι] (L : Cx ι) : IsCompact L.real := by
  classical
  have : L.real = ⋃ σ ∈ (Set.toFinite L.faces).toFinset, Dl σ := by
    ext t; simp [Cx.real]
  rw [this]
  exact Finset.isCompact_biUnion _ (fun σ _ => isCompact_Dl σ)

theorem affine_lin {ι : Type*} [Fintype ι] (f : V →ᵃ[ℝ] ℝ) (c : ι → V) {t : ι → ℝ}
    (h : ∑ i, t i = 1) : f (lin c t) = ∑ i, t i * f (c i) := by
  have h1 : ∀ z, f z = f.linear z + f 0 := fun z => by
    have := f.map_vadd 0 z
    simpa using this
  rw [h1, lin_apply, map_sum]
  simp_rw [map_smul, smul_eq_mul]
  have : ∀ i, t i * f (c i) = t i * f.linear (c i) + t i * f 0 := fun i => by rw [h1 (c i)]; ring
  simp_rw [this, Finset.sum_add_distrib, ← Finset.sum_mul, h, one_mul]

/-- sign vector -/
def sv {A : Type*} (f : A → V →ᵃ[ℝ] ℝ) (z : V) : A → SignType := fun a => SignType.sign (f a z)

def sle {A : Type*} (e e' : A → SignType) : Prop := ∀ a, e a = 0 ∨ e a = e' a

theorem sle_refl {A : Type*} (e : A → SignType) : sle e e := fun _ => Or.inr rfl

theorem sle_trans {A : Type*} {e e' e'' : A → SignType} (h : sle e e') (h' : sle e' e'') :
    sle e e'' := by
  intro a
  rcases h a with h1 | h1
  · exact Or.inl h1
  · rcases h' a with h2 | h2
    · exact Or.inl (h1.trans h2)
    · exact Or.inr (h1.trans h2)

theorem sle_antisymm {A : Type*} {e e' : A → SignType} (h : sle e e') (h' : sle e' e) : e = e' := by
  funext a
  rcases h a with h1 | h1
  · rcases h' a with h2 | h2
    · rw [h1, h2]
    · exact h2.symm
  · exact h1

def ccell {A : Type*} (f : A → V →ᵃ[ℝ] ℝ) (e : A → SignType) : Set V := {z | sle (sv f z) e}

def nz {A : Type*} [Fintype A] (e : A → SignType) : ℕ := by
  classical exact (Finset.univ.filter (fun a => e a ≠ 0)).card

theorem nz_lt {A : Type*} [Fintype A] {e e' : A → SignType} (h : sle e e') (hne : e ≠ e') :
    nz e < nz e' := by
  classical
  unfold nz
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · by_contra hcon
    push Not at hcon
    apply hne
    funext a
    rcases h a with h1 | h1
    · by_cases h2 : e' a = 0
      · rw [h1, h2]
      · have := hcon a (by simp [h2])
        simp [h1] at this
    · exact h1
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rcases h a with h1 | h1
    · exact absurd h1 ha
    · rwa [← h1]

theorem sum_sign {ι : Type*} [Fintype ι] {t g : ι → ℝ} (ht : ∀ i, 0 ≤ t i) {j : ι} (hj : 0 < t j)
    {s : SignType} (hs : SignType.sign (g j) = s)
    (h : ∀ i, t i ≠ 0 → SignType.sign (g i) = 0 ∨ SignType.sign (g i) = s) :
    SignType.sign (∑ i, t i * g i) = s := by
  classical
  rcases lt_trichotomy (g j) 0 with h1 | h1 | h1
  · have hs' : s = -1 := by rw [← hs, sign_neg h1]
    subst hs'
    rw [sign_eq_neg_one_iff]
    refine Finset.sum_neg' (fun i _ => ?_) ⟨j, Finset.mem_univ j, mul_neg_of_pos_of_neg hj h1⟩
    by_cases hi : t i = 0
    · simp [hi]
    · rcases h i hi with h2 | h2
      · rw [sign_eq_zero_iff] at h2; simp [h2]
      · rw [sign_eq_neg_one_iff] at h2
        exact mul_nonpos_of_nonneg_of_nonpos (ht i) h2.le
  · have hs' : s = 0 := by rw [← hs, h1, sign_zero]
    subst hs'
    rw [sign_eq_zero_iff]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    by_cases hi : t i = 0
    · simp [hi]
    · have : SignType.sign (g i) = 0 := by rcases h i hi with h2 | h2 <;> exact h2
      rw [sign_eq_zero_iff] at this; simp [this]
  · have hs' : s = 1 := by rw [← hs, sign_pos h1]
    subst hs'
    rw [sign_eq_one_iff]
    refine Finset.sum_pos' (fun i _ => ?_) ⟨j, Finset.mem_univ j, mul_pos hj h1⟩
    by_cases hi : t i = 0
    · simp [hi]
    · rcases h i hi with h2 | h2
      · rw [sign_eq_zero_iff] at h2; simp [h2]
      · rw [sign_eq_one_iff] at h2
        exact mul_nonneg (ht i) h2.le

theorem sum_sign_le {ι : Type*} [Fintype ι] {t g : ι → ℝ} (ht : ∀ i, 0 ≤ t i)
    {s : SignType} (h : ∀ i, t i ≠ 0 → SignType.sign (g i) = 0 ∨ SignType.sign (g i) = s) :
    SignType.sign (∑ i, t i * g i) = 0 ∨ SignType.sign (∑ i, t i * g i) = s := by
  classical
  by_cases hex : ∃ j, t j ≠ 0 ∧ SignType.sign (g j) = s
  · obtain ⟨j, hj, hs⟩ := hex
    exact Or.inr (sum_sign ht (lt_of_le_of_ne (ht j) (Ne.symm hj)) hs h)
  · push Not at hex
    left
    rw [sign_eq_zero_iff]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    by_cases hi : t i = 0
    · simp [hi]
    · rcases h i hi with h2 | h2
      · rw [sign_eq_zero_iff] at h2; simp [h2]
      · exact absurd h2 (hex i hi)

/-- exit point of a ray -/
theorem ray_exit {A : Type*} [Finite A] (f : A → V →ᵃ[ℝ] ℝ) {c z : V} (hz : z ∈ ccell f (sv f c))
    (hne : z ≠ c) (hcomp : IsCompact (ccell f (sv f c))) :
    ∃ z' ∈ ccell f (sv f c), ∃ r ∈ Ico (0:ℝ) 1, z = r • c + (1 - r) • z' ∧ sv f z' ≠ sv f c := by
  set γ : ℝ → V := fun s => c + s • (z - c) with hγ
  have hγc : Continuous γ := by fun_prop
  have hf : ∀ a s, f a (γ s) = f a c + s * (f a z - f a c) := by
    intro a s
    have h1 : ∀ z, f a z = (f a).linear z + f a 0 := fun z => by
      have := (f a).map_vadd 0 z
      simpa using this
    rw [h1 (γ s), h1 c, h1 z]
    simp only [hγ, map_add, map_smul, map_sub, smul_eq_mul]; ring
  set T : Set ℝ := Ici 1 ∩ γ ⁻¹' (ccell f (sv f c)) with hT
  have h1T : (1:ℝ) ∈ T := ⟨mem_Ici.2 le_rfl, by simpa [hγ] using hz⟩
  have hTcl : IsClosed T := isClosed_Ici.inter (hcomp.isClosed.preimage hγc)
  have hzc : 0 < ‖z - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hTb : BddAbove T := by
    obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall c
    refine ⟨R / ‖z - c‖, fun s hs => ?_⟩
    have h1 := hR hs.2
    rw [mem_closedBall, dist_eq_norm] at h1
    have h2 : γ s - c = s • (z - c) := by simp [hγ]
    rw [h2, norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hs.1)] at h1
    rwa [le_div_iff₀ hzc]
  set s := sSup T with hs
  have hsT : s ∈ T := hTcl.csSup_mem ⟨1, h1T⟩ hTb
  have hs1 : 1 ≤ s := hsT.1
  have hs0 : 0 < s := zero_lt_one.trans_le hs1
  refine ⟨γ s, hsT.2, 1 - s⁻¹, ⟨by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hs1,
    by linarith [inv_pos.2 hs0]⟩, ?_, ?_⟩
  · simp only [hγ, sub_sub_cancel, smul_add, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]
    module
  · intro hsv
    have h1 : ∀ a, ∀ᶠ s' in 𝓝[>] s, SignType.sign (f a (γ s')) = sv f c a := by
      intro a
      have hsa : SignType.sign (f a (γ s)) = sv f c a := congrFun hsv a
      by_cases h0 : f a c = 0
      · have hz0 : f a z = 0 := by
          rcases hz a with h2 | h2
          · exact sign_eq_zero_iff.1 h2
          · have : sv f c a = 0 := by simp [sv, h0]
            rw [this] at h2; exact sign_eq_zero_iff.1 h2
        refine Eventually.of_forall (fun s' => ?_)
        rw [hf, h0, hz0]; simp [sv, h0]
      · have hcont : Continuous (fun s' => f a (γ s')) := by
          simp_rw [hf]; fun_prop
        have hne0 : f a (γ s) ≠ 0 := by
          intro h2
          rw [h2, sign_zero] at hsa
          exact h0 (sign_eq_zero_iff.1 hsa.symm)
        rcases lt_or_gt_of_ne hne0 with h2 | h2
        · have := hcont.continuousAt.eventually (gt_mem_nhds h2)
          filter_upwards [nhdsWithin_le_nhds this] with s' hs'
          rw [← hsa, sign_neg h2]; exact sign_neg hs'
        · have := hcont.continuousAt.eventually (lt_mem_nhds h2)
          filter_upwards [nhdsWithin_le_nhds this] with s' hs'
          rw [← hsa, sign_pos h2]; exact sign_pos hs'
    have h2 := (Filter.eventually_all.2 h1).and self_mem_nhdsWithin
    obtain ⟨s', h3, h4⟩ := h2.exists
    have : s' ∈ T := ⟨hs1.trans (le_of_lt h4), fun a => Or.inr (h3 a)⟩
    exact absurd (le_csSup hTb this) (not_le.2 h4)

/-- chains condition -/
def Rch {w : ℕ} {A : Type*} (S : Fin w → A → SignType) (t : Fin w → ℝ) : Prop :=
  (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1 ∧ ∀ i j, t i ≠ 0 → t j ≠ 0 → sle (S i) (S j) ∨ sle (S j) (S i)

theorem Rch.exists_top {w : ℕ} {A : Type*} {S : Fin w → A → SignType} {t : Fin w → ℝ}
    (h : Rch S t) : ∃ i, 0 < t i ∧ ∀ j, t j ≠ 0 → sle (S j) (S i) := by
  classical
  have key : ∀ s : Finset (Fin w), s.Nonempty → (∀ i ∈ s, t i ≠ 0) →
      ∃ i ∈ s, ∀ j ∈ s, sle (S j) (S i) := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a => intro _; exact ⟨a, by simp, by simp [sle_refl]⟩
    | cons a s ha hs ih =>
      intro hh
      obtain ⟨i, hi, h1⟩ := ih (fun i hi => hh i (by simp [hi]))
      rcases h.2.2 a i (hh a (by simp)) (hh i (by simp [hi])) with h2 | h2
      · refine ⟨i, by simp [hi], fun j hj => ?_⟩
        rcases Finset.mem_cons.1 hj with rfl | hj
        · exact h2
        · exact h1 j hj
      · refine ⟨a, by simp, fun j hj => ?_⟩
        rcases Finset.mem_cons.1 hj with rfl | hj
        · exact sle_refl _
        · exact sle_trans (h1 j hj) h2
  have hne : (Finset.univ.filter (fun i => t i ≠ 0)).Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hcon
    have : ∑ i, t i = 0 := Finset.sum_eq_zero (fun i hi => by simpa using hcon hi)
    rw [h.2.1] at this; exact one_ne_zero this
  obtain ⟨i, hi, h1⟩ := key _ hne (by simp)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi h1
  exact ⟨i, lt_of_le_of_ne (h.1 i) (Ne.symm hi), h1⟩

theorem sv_lin {w : ℕ} {A : Type*} (f : A → V →ᵃ[ℝ] ℝ) (c : Fin w → V) {t : Fin w → ℝ}
    (h0 : ∀ i, 0 ≤ t i) (h1 : ∑ i, t i = 1) {i : Fin w} (hi : 0 < t i)
    (h : ∀ j, t j ≠ 0 → sle (sv f (c j)) (sv f (c i))) : sv f (lin c t) = sv f (c i) := by
  funext a
  show SignType.sign (f a (lin c t)) = _
  rw [affine_lin (f a) c h1]
  exact sum_sign h0 hi rfl (fun j hj => h j hj a)

/-- remove the top vertex -/
theorem Rch.drop {w : ℕ} {A : Type*} {S : Fin w → A → SignType} {t : Fin w → ℝ}
    (h : Rch S t) (i : Fin w) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ t i) (hr1 : r < 1) :
    Rch S ((1 - r)⁻¹ • (t - r • Pi.single i 1)) := by
  classical
  have h1r : 0 < 1 - r := by linarith
  have hval : ∀ j, ((1 - r)⁻¹ • (t - r • Pi.single i 1) : Fin w → ℝ) j =
      (1 - r)⁻¹ * (t j - r * (Pi.single i (1:ℝ) : Fin w → ℝ) j) := fun j => rfl
  have hsupp : ∀ j, ((1 - r)⁻¹ • (t - r • Pi.single i 1) : Fin w → ℝ) j ≠ 0 → t j ≠ 0 := by
    intro j hj htj
    apply hj
    rw [hval, htj]
    by_cases hji : j = i
    · subst hji
      have : r = 0 := le_antisymm (hr.trans htj.le) hr0
      simp [this]
    · simp [Pi.single_eq_of_ne hji]
  refine ⟨fun j => ?_, ?_, fun j k hj hk => h.2.2 j k (hsupp j hj) (hsupp k hk)⟩
  · rw [hval]
    refine mul_nonneg (inv_nonneg.2 h1r.le) ?_
    by_cases hji : j = i
    · subst hji; simp; exact hr
    · simp [Pi.single_eq_of_ne hji, h.1 j]
  · simp_rw [hval]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, h.2.1]
    simp only [Finset.sum_pi_single', Finset.mem_univ, if_true, mul_one]
    exact inv_mul_cancel₀ h1r.ne'

theorem lin_drop {w : ℕ} (c : Fin w → V) (t : Fin w → ℝ) (i : Fin w) (r : ℝ) :
    lin c ((1 - r)⁻¹ • (t - r • Pi.single i 1)) = (1 - r)⁻¹ • (lin c t - r • c i) := by
  rw [map_smul, map_sub, map_smul, lin_single]

theorem tri_inj {w : ℕ} {A : Type*} [Fintype A] (f : A → V →ᵃ[ℝ] ℝ) (c : Fin w → V)
    (hinj : Function.Injective (fun i => sv f (c i))) :
    ∀ n : ℕ, ∀ t t' : Fin w → ℝ, Rch (fun i => sv f (c i)) t → Rch (fun i => sv f (c i)) t' →
      nz (sv f (lin c t)) ≤ n → lin c t = lin c t' → t = t' := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  -- auxiliary: no strict inequality of top weights
  have aux : ∀ t t' : Fin w → ℝ, Rch (fun i => sv f (c i)) t → Rch (fun i => sv f (c i)) t' →
      lin c t = lin c t' → ∀ i, 0 < t i → (∀ j, t j ≠ 0 → sle (sv f (c j)) (sv f (c i))) →
      (∀ j, t' j ≠ 0 → sle (sv f (c j)) (sv f (c i))) → ¬ t i < t' i := by
    intro t t' ht ht' heq i hi h1 h2 hlt
    have hr1 : t i < 1 := hlt.trans_le (by
      rw [← ht'.2.1]; exact Finset.single_le_sum (fun j _ => ht'.1 j) (Finset.mem_univ i))
    have d1 := ht.drop i hi.le le_rfl hr1
    have d2 := ht'.drop i hi.le hlt.le hr1
    have e : lin c ((1 - t i)⁻¹ • (t - t i • Pi.single i 1)) =
        lin c ((1 - t i)⁻¹ • (t' - t i • Pi.single i 1)) := by
      rw [lin_drop, lin_drop, heq]
    obtain ⟨j, hj, hj2⟩ := d1.exists_top
    have s1 := sv_lin f c d1.1 d1.2.1 hj hj2
    have h1r : 0 < 1 - t i := by linarith
    have s2 := sv_lin f c d2.1 d2.2.1 (i := i) (by
      show 0 < (1 - t i)⁻¹ * (t' i - t i * (Pi.single i (1:ℝ) : Fin w → ℝ) i)
      have : 0 < t' i - t i := by linarith
      simp only [Pi.single_eq_same, mul_one]; positivity) (fun k hk => h2 k (by
        intro h0
        apply hk
        show (1 - t i)⁻¹ * (t' k - t i * (Pi.single i (1:ℝ) : Fin w → ℝ) k) = 0
        by_cases hki : k = i
        · subst hki; exfalso; linarith
        · simp [Pi.single_eq_of_ne hki, h0]))
    rw [e, s2] at s1
    have : i = j := hinj s1
    subst this
    have : ((1 - t i)⁻¹ • (t - t i • Pi.single i 1) : Fin w → ℝ) i = 0 := by simp
    rw [this] at hj; exact lt_irrefl _ hj
  intro t t' ht ht' hn heq
  obtain ⟨i, hi, h1⟩ := ht.exists_top
  obtain ⟨i', hi', h1'⟩ := ht'.exists_top
  have s1 := sv_lin f c ht.1 ht.2.1 hi h1
  have s2 := sv_lin f c ht'.1 ht'.2.1 hi' h1'
  have hii : i = i' := hinj (by show sv f (c i) = sv f (c i'); rw [← s1, ← s2, heq])
  subst hii
  have hr : t i = t' i := by
    rcases lt_trichotomy (t i) (t' i) with h2 | h2 | h2
    · exact absurd h2 (aux t t' ht ht' heq i hi h1 h1')
    · exact h2
    · exact absurd h2 (aux t' t ht' ht heq.symm i hi' h1' h1)
  have hle1 : t i ≤ 1 := by
    rw [← ht.2.1]; exact Finset.single_le_sum (fun j _ => ht.1 j) (Finset.mem_univ i)
  rcases hle1.lt_or_eq with hlt | h1eq
  · have d1 := ht.drop i hi.le le_rfl hlt
    have d2 := ht'.drop i hi.le hr.le hlt
    have e : lin c ((1 - t i)⁻¹ • (t - t i • Pi.single i 1)) =
        lin c ((1 - t i)⁻¹ • (t' - t i • Pi.single i 1)) := by
      rw [lin_drop, lin_drop, heq]
    obtain ⟨j, hj, hj2⟩ := d1.exists_top
    have s3 := sv_lin f c d1.1 d1.2.1 hj hj2
    have hji : j ≠ i := by
      rintro rfl
      have : ((1 - t j)⁻¹ • (t - t j • Pi.single j 1) : Fin w → ℝ) j = 0 := by simp
      rw [this] at hj; exact lt_irrefl _ hj
    have htj : t j ≠ 0 := by
      intro h0
      have : ((1 - t i)⁻¹ • (t - t i • Pi.single i 1) : Fin w → ℝ) j = 0 := by
        simp [Pi.single_eq_of_ne hji, h0]
      rw [this] at hj; exact lt_irrefl _ hj
    have hlt2 : nz (sv f (lin c ((1 - t i)⁻¹ • (t - t i • Pi.single i 1)))) <
        nz (sv f (lin c t)) := by
      rw [s3, s1]
      exact nz_lt (h1 j htj) (fun h => hji (hinj h))
    have := ih _ (hlt2.trans_le hn) _ _ d1 d2 le_rfl e
    have h1r : (1 - t i)⁻¹ ≠ 0 := inv_ne_zero (by linarith)
    have := smul_right_injective _ h1r this
    simpa using this
  · have hz : ∀ s : Fin w → ℝ, (∀ j, 0 ≤ s j) → ∑ j, s j = 1 → s i = 1 → s = Pi.single i 1 := by
      intro s hs0 hs1 hsi
      funext j
      by_cases hji : j = i
      · subst hji; simp [hsi]
      · rw [Pi.single_eq_of_ne hji]
        have h3 := Finset.add_sum_erase Finset.univ s (Finset.mem_univ i)
        rw [hs1, hsi] at h3
        have h4 : ∑ k ∈ Finset.univ.erase i, s k = 0 := by linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hs0 k)).1 h4 j (by simp [hji])
    rw [hz t ht.1 ht.2.1 h1eq, hz t' ht'.1 ht'.2.1 (hr ▸ h1eq)]

theorem tri_surj {w : ℕ} {A : Type*} [Fintype A] (f : A → V →ᵃ[ℝ] ℝ) (c : Fin w → V) {Pi0 : Set V}
    (hcell : ∀ z ∈ Pi0, ccell f (sv f z) ⊆ Pi0 ∧ IsCompact (ccell f (sv f z)))
    (hex : ∀ z ∈ Pi0, ∃ i, sv f (c i) = sv f z) :
    ∀ n : ℕ, ∀ z ∈ Pi0, nz (sv f z) ≤ n → ∃ t, Rch (fun i => sv f (c i)) t ∧ lin c t = z ∧
      ∀ j, t j ≠ 0 → sle (sv f (c j)) (sv f z) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro z hz hn
  obtain ⟨i, hi⟩ := hex z hz
  have hsing : ∀ j, (Pi.single i (1:ℝ) : Fin w → ℝ) j ≠ 0 → j = i := by
    intro j hj; by_contra h; exact hj (Pi.single_eq_of_ne h _)
  by_cases hzc : z = c i
  · refine ⟨Pi.single i 1, ⟨fun j => ?_, by simp, fun j k hj hk => ?_⟩, by rw [lin_single, hzc],
      fun j hj => ?_⟩
    · by_cases hj : j = i
      · subst hj; simp
      · simp [Pi.single_eq_of_ne hj]
    · rw [hsing j hj, hsing k hk]; exact Or.inl (sle_refl _)
    · rw [hsing j hj, hi]; exact sle_refl _
  · obtain ⟨hsub, hcomp⟩ := hcell z hz
    obtain ⟨z', hz', r, hr, hzr, hne⟩ := ray_exit f (c := c i) (z := z)
      (by rw [hi]; exact sle_refl _) hzc (by rw [hi]; exact hcomp)
    rw [hi] at hz' hne
    have hlt := nz_lt hz' hne
    obtain ⟨t, ht, hlin, htop⟩ := ih _ (hlt.trans_le hn) z' (hsub hz') le_rfl
    have h1r : 0 < 1 - r := by linarith [hr.2]
    have hsup : ∀ j, (r • Pi.single i 1 + (1 - r) • t : Fin w → ℝ) j ≠ 0 → j = i ∨ t j ≠ 0 := by
      intro j hj
      by_contra hcon
      push Not at hcon
      apply hj
      simp [Pi.single_eq_of_ne hcon.1, hcon.2]
    have hle : ∀ j, (r • Pi.single i 1 + (1 - r) • t : Fin w → ℝ) j ≠ 0 →
        sle (sv f (c j)) (sv f z) := by
      intro j hj
      rcases hsup j hj with rfl | h
      · rw [hi]; exact sle_refl _
      · exact sle_trans (htop j h) hz'
    refine ⟨r • Pi.single i 1 + (1 - r) • t, ⟨fun j => ?_, ?_, fun j k hj hk => ?_⟩, ?_, hle⟩
    · have h1 := ht.1 j
      have h2 : 0 ≤ (Pi.single i (1:ℝ) : Fin w → ℝ) j := by
        by_cases hj : j = i
        · subst hj; simp
        · simp [Pi.single_eq_of_ne hj]
      have := hr.1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, ht.2.1]
      simp
    · rcases hsup j hj with rfl | h
      · right; simp only [hi]; exact hle k hk
      · rcases hsup k hk with rfl | h'
        · left; simp only [hi]; exact hle j hj
        · exact ht.2.2 j k h h'
    · rw [map_add, map_smul, map_smul, lin_single, hlin, ← hzr]

theorem tri_core {A : Type*} [Fintype A] (f : A → V →ᵃ[ℝ] ℝ) (Pi0 : Set V)
    (hcell : ∀ z ∈ Pi0, ccell f (sv f z) ⊆ Pi0 ∧ IsCompact (ccell f (sv f z))) :
    ∃ (w : ℕ) (L : Cx (Fin w)) (c : Fin w → V), (∀ i, {i} ∈ L.faces) ∧ InjOn (lin c) L.real ∧
      lin c '' L.real = Pi0 ∧ ∀ σ ∈ L.faces, ∃ z ∈ Pi0, MapsTo (lin c) (Dl σ) (ccell f (sv f z)) := by
  classical
  set Cell := {e : A → SignType // ∃ z ∈ Pi0, sv f z = e} with hCell
  have : Finite Cell := inferInstance
  obtain ⟨w, ⟨e⟩⟩ := Finite.exists_equiv_fin Cell
  choose c0 hc0 hc1 using fun x : Cell => x.2
  set c : Fin w → V := fun i => c0 (e.symm i) with hc
  have hsc : ∀ i, sv f (c i) = (e.symm i).1 := fun i => hc1 _
  have hinj : Function.Injective (fun i => sv f (c i)) := by
    intro i j hij
    simp only [hsc] at hij
    exact e.symm.injective (Subtype.ext hij)
  have hex : ∀ z ∈ Pi0, ∃ i, sv f (c i) = sv f z := fun z hz =>
    ⟨e ⟨sv f z, z, hz, rfl⟩, by rw [hsc]; simp⟩
  let L : Cx (Fin w) :=
    { faces := {σ | σ.Nonempty ∧ ∀ i ∈ σ, ∀ j ∈ σ, sle (sv f (c i)) (sv f (c j)) ∨
        sle (sv f (c j)) (sv f (c i))}
      nonempty := fun σ h => h.1
      down := fun σ h τ hτ hne => ⟨hne, fun i hi j hj => h.2 i (hτ hi) j (hτ hj)⟩ }
  have hreal : ∀ t, t ∈ L.real ↔ Rch (fun i => sv f (c i)) t := by
    intro t
    constructor
    · rintro ⟨σ, hσ, ht⟩
      refine ⟨ht.1, ht.2.1, fun i j hi hj => hσ.2 i ?_ j ?_⟩
      · by_contra h; exact hi (ht.2.2 i h)
      · by_contra h; exact hj (ht.2.2 j h)
    · intro h
      obtain ⟨i, hi, -⟩ := h.exists_top
      refine ⟨Finset.univ.filter (fun i => t i ≠ 0), ⟨⟨i, by simp [hi.ne']⟩, ?_⟩, h.1, h.2.1, ?_⟩
      · intro j hj k hk
        exact h.2.2 j k (by simpa using hj) (by simpa using hk)
      · intro j hj; simpa using hj
  have hface : ∀ σ ∈ L.faces, ∃ i ∈ σ, ∀ j ∈ σ, sle (sv f (c j)) (sv f (c i)) := by
    intro σ hσ
    -- use the uniform weight on σ
    have hcard : (0:ℝ) < σ.card := by exact_mod_cast hσ.1.card_pos
    set t : Fin w → ℝ := fun i => if i ∈ σ then (σ.card:ℝ)⁻¹ else 0 with ht
    have hR : Rch (fun i => sv f (c i)) t := by
      refine ⟨fun i => ?_, ?_, fun i j hi hj => hσ.2 i ?_ j ?_⟩
      · simp only [ht]; split_ifs <;> positivity
      · simp only [ht, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        exact mul_inv_cancel₀ hcard.ne'
      · by_contra h; simp [ht, h] at hi
      · by_contra h; simp [ht, h] at hj
    obtain ⟨i, hi, hi2⟩ := hR.exists_top
    refine ⟨i, ?_, fun j hj => hi2 j ?_⟩
    · by_contra h; simp [ht, h] at hi
    · simp [ht, hj, hσ.1.ne_empty]
  refine ⟨w, L, c, fun i => ⟨by simp, by simp [sle_refl]⟩, ?_, ?_, ?_⟩
  · intro t ht t' ht' h
    exact tri_inj f c hinj _ t t' ((hreal t).1 ht) ((hreal t').1 ht') le_rfl h
  · ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hR := (hreal t).1 ht
      obtain ⟨i, hi, hi2⟩ := hR.exists_top
      have := sv_lin f c hR.1 hR.2.1 hi hi2
      have hci : c i ∈ Pi0 := hc0 _
      refine (hcell _ hci).1 ?_
      show sle _ _
      rw [this]; exact sle_refl _
    · intro hz
      obtain ⟨t, ht, hl, -⟩ := tri_surj f c hcell hex _ z hz le_rfl
      exact ⟨t, (hreal t).2 ht, hl⟩
  · intro σ hσ
    obtain ⟨i, hi, hi2⟩ := hface σ hσ
    refine ⟨c i, hc0 _, fun t ht a => ?_⟩
    show SignType.sign (f a (lin c t)) = 0 ∨ SignType.sign (f a (lin c t)) = _
    rw [affine_lin (f a) c ht.2.1]
    refine sum_sign_le ht.1 (fun j hj => hi2 j ?_ a)
    by_contra h; exact hj (ht.2.2 j h)

def HPoly (Q : Set V) : Prop := ∃ (n : ℕ) (l : Fin n → V →ᵃ[ℝ] ℝ), Q = {z | ∀ i, 0 ≤ l i z}

theorem tri [FiniteDimensional ℝ V] {q : ℕ} (Q : Fin q → Set V) (hQ : ∀ i, HPoly (Q i))
    (hcomp : ∀ i, IsCompact (Q i)) {A : Type*} [Fintype A] (l : A → V →ᵃ[ℝ] ℝ) :
    ∃ (w : ℕ) (L : Cx (Fin w)) (c : Fin w → V), (∀ i, {i} ∈ L.faces) ∧ InjOn (lin c) L.real ∧
      lin c '' L.real = ⋃ i, Q i ∧ ∀ σ ∈ L.faces, (∃ i, MapsTo (lin c) (Dl σ) (Q i)) ∧
        ∀ b, (∀ t ∈ Dl σ, 0 ≤ l b (lin c t)) ∨ (∀ t ∈ Dl σ, l b (lin c t) ≤ 0) := by
  choose n m hm using hQ
  set f : ((Σ i, Fin (n i)) ⊕ A) → V →ᵃ[ℝ] ℝ := Sum.elim (fun x => m x.1 x.2) l with hf
  have hsub : ∀ i, ∀ z ∈ Q i, ccell f (sv f z) ⊆ Q i := by
    intro i z hz z' hz'
    rw [hm i] at hz ⊢
    intro j
    have h1 := hz j
    have h2 := hz' (Sum.inl ⟨i, j⟩)
    simp only [sv, hf, Sum.elim_inl] at h2
    rcases h2 with h2 | h2
    · exact (sign_eq_zero_iff.1 h2).ge
    · by_contra hcon
      push Not at hcon
      rw [sign_neg hcon] at h2
      have := sign_eq_neg_one_iff.1 h2.symm
      linarith
  have hclosed : ∀ e, IsClosed (ccell f e) := by
    intro e
    have : ccell f e = ⋂ a, {z | f a z ∈ {x : ℝ | SignType.sign x = 0 ∨ SignType.sign x = e a}} := by
      ext z; simp [ccell, sle, sv]
    rw [this]
    refine isClosed_iInter (fun a => IsClosed.preimage (AffineMap.continuous_of_finiteDimensional _) ?_)
    have key : {x : ℝ | SignType.sign x = 0 ∨ SignType.sign x = e a} = {0} ∨
      {x : ℝ | SignType.sign x = 0 ∨ SignType.sign x = e a} = Ici 0 ∨
      {x : ℝ | SignType.sign x = 0 ∨ SignType.sign x = e a} = Iic 0 := by
      cases h : e a with
      | zero => left; ext x; simp [sign_eq_zero_iff]
      | pos =>
        right; left; ext x
        simp only [mem_setOf_eq, mem_Ici, SignType.pos_eq_one, sign_eq_zero_iff, sign_eq_one_iff]
        constructor
        · rintro (h | h) <;> linarith
        · intro h; rcases h.eq_or_lt with h | h
          · exact Or.inl h.symm
          · exact Or.inr h
      | neg =>
        right; right; ext x
        simp only [mem_setOf_eq, mem_Iic, SignType.neg_eq_neg_one, sign_eq_zero_iff,
          sign_eq_neg_one_iff]
        constructor
        · rintro (h | h) <;> linarith
        · intro h; rcases h.eq_or_lt with h | h
          · exact Or.inl h
          · exact Or.inr h
    rcases key with h | h | h <;> rw [h]
    · exact isClosed_singleton
    · exact isClosed_Ici
    · exact isClosed_Iic
  obtain ⟨w, L, c, h1, h2, h3, h4⟩ := tri_core f (⋃ i, Q i) (fun z hz => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    exact ⟨(hsub i z hi).trans (subset_iUnion Q i),
      (hcomp i).of_isClosed_subset (hclosed _) (hsub i z hi)⟩)
  refine ⟨w, L, c, h1, h2, h3, fun σ hσ => ?_⟩
  obtain ⟨z, hz, h5⟩ := h4 σ hσ
  obtain ⟨i, hi⟩ := mem_iUnion.1 hz
  refine ⟨⟨i, fun t ht => hsub i z hi (h5 ht)⟩, fun b => ?_⟩
  rcases le_total 0 (l b z) with h | h
  · left
    intro t ht
    rcases h5 ht (Sum.inr b) with h6 | h6
    · exact (sign_eq_zero_iff.1 h6).ge
    · by_contra hcon
      push Not at hcon
      simp only [sv, hf, Sum.elim_inr] at h6
      rw [sign_neg hcon] at h6
      have := sign_eq_neg_one_iff.1 h6.symm
      linarith
  · right
    intro t ht
    rcases h5 ht (Sum.inr b) with h6 | h6
    · exact (sign_eq_zero_iff.1 h6).le
    · by_contra hcon
      push Not at hcon
      simp only [sv, hf, Sum.elim_inr] at h6
      rw [sign_pos hcon] at h6
      have := sign_eq_one_iff.1 h6.symm
      linarith

end P2
end OMA368
end

noncomputable section
open Set Metric Topology Filter MeasureTheory
open scoped ContDiff
namespace OMA368

section P3

theorem HPoly.of_fintype {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {A : Type*}
    [Finite A] (l : A → V →ᵃ[ℝ] ℝ) : HPoly {z : V | ∀ a, 0 ≤ l a z} := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  refine ⟨n, fun i => l (e.symm i), ?_⟩
  ext z
  simp only [mem_setOf_eq]
  exact ⟨fun h i => h _, fun h a => by simpa using h (e a)⟩

theorem integral_fract : ∫ θ in Ico (0:ℝ) 1, Int.fract θ = 1 / 2 := by
  have : ∫ θ in Ico (0:ℝ) 1, Int.fract θ = ∫ θ in Ico (0:ℝ) 1, θ := by
    refine setIntegral_congr_fun measurableSet_Ico (fun θ hθ => ?_)
    exact Int.fract_eq_self.2 hθ
  rw [this, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

theorem integrable_fract (a : ℝ) : IntegrableOn (fun θ : ℝ => Int.fract (a + θ)) (Ico 0 1) := by
  refine Measure.integrableOn_of_bounded (M := 1) (by simp) ?_ ?_
  · exact (measurable_fract.comp (measurable_const.add measurable_id)).aestronglyMeasurable
  · refine Eventually.of_forall (fun θ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le

theorem integral_floor (a : ℝ) : ∫ θ in Ico (0:ℝ) 1, ((⌊a + θ⌋ : ℤ) : ℝ) = a := by
  have h1 : ∀ θ : ℝ, ((⌊a + θ⌋ : ℤ) : ℝ) = (a + θ) - Int.fract (a + θ) := fun θ => by
    rw [Int.fract]; ring
  simp_rw [h1]
  have hi : IntegrableOn (fun θ : ℝ => a + θ) (Ico 0 1) :=
    (by fun_prop : Continuous (fun θ : ℝ => a + θ)).integrableOn_Icc.mono_set Ico_subset_Icc_self
  rw [integral_sub hi (integrable_fract a)]
  have h2 : ∫ θ in Ico (0:ℝ) 1, Int.fract (a + θ) = 1 / 2 := by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_add_left (fun x => Int.fract x) a, add_zero]
    have hp : Function.Periodic (Int.fract : ℝ → ℝ) 1 := fun x => Int.fract_add_one x
    rw [hp.intervalIntegral_add_eq a 0, zero_add,
      intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc, integral_fract]
  rw [h2, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_add (by simp) (by simp)]
  simp

theorem integrable_disc {J F : Type*} [Finite J] [NormedAddCommGroup F] (u : J → ℝ)
    (g : (J → ℤ) → F) : IntegrableOn (fun θ : ℝ => g (fun j => ⌊u j + θ⌋)) (Ico 0 1) := by
  classical
  have hfin : (Set.pi univ (fun j => Set.Icc ⌊u j⌋ (⌊u j⌋ + 1))).Finite :=
    Set.Finite.pi (fun j => Set.finite_Icc _ _)
  obtain ⟨M, hM⟩ := (hfin.image (fun z => ‖g z‖)).bddAbove
  refine Measure.integrableOn_of_bounded (M := M) (by simp) ?_ ?_
  · have hm : Measurable (fun θ : ℝ => (fun j => ⌊u j + θ⌋ : J → ℤ)) :=
      measurable_pi_lambda _ (fun j => Int.measurable_floor.comp (measurable_const.add measurable_id))
    have hg : StronglyMeasurable g := StronglyMeasurable.of_discrete
    exact (hg.comp_measurable hm).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ico]
    refine Eventually.of_forall (fun θ hθ => hM (mem_image_of_mem _ ?_))
    intro j _
    refine ⟨Int.floor_le_floor (by linarith [hθ.1]), ?_⟩
    have : ⌊u j + θ⌋ ≤ ⌊u j + 1⌋ := Int.floor_le_floor (by linarith [hθ.2])
    simpa using this

theorem integral_floor_abs (a a' : ℝ) :
    ∫ θ in Ico (0:ℝ) 1, |((⌊a' + θ⌋ : ℤ) : ℝ) - ((⌊a + θ⌋ : ℤ) : ℝ)| = |a' - a| := by
  have hi : ∀ b : ℝ, IntegrableOn (fun θ : ℝ => ((⌊b + θ⌋ : ℤ) : ℝ)) (Ico 0 1) := fun b =>
    integrable_disc (J := Unit) (fun _ => b) (fun z => ((z ()) : ℝ))
  have key : ∀ b b' : ℝ, b ≤ b' →
      ∫ θ in Ico (0:ℝ) 1, |((⌊b' + θ⌋ : ℤ) : ℝ) - ((⌊b + θ⌋ : ℤ) : ℝ)| = |b' - b| := by
    intro b b' hb
    have : ∀ θ : ℝ, |((⌊b' + θ⌋ : ℤ) : ℝ) - ((⌊b + θ⌋ : ℤ) : ℝ)| =
        ((⌊b' + θ⌋ : ℤ) : ℝ) - ((⌊b + θ⌋ : ℤ) : ℝ) := fun θ => by
      refine abs_of_nonneg (sub_nonneg.2 ?_)
      exact_mod_cast Int.floor_le_floor (by linarith)
    simp_rw [this]
    rw [integral_sub (hi b') (hi b), integral_floor, integral_floor, abs_of_nonneg (by linarith)]
  rcases le_total a a' with h | h
  · exact key a a' h
  · rw [abs_sub_comm, ← key a' a h]
    refine integral_congr_ae (Eventually.of_forall (fun θ => ?_))
    exact abs_sub_comm _ _

/-- sums of initial coordinates -/
def Zs {w : ℕ} (n : ℕ) : (Fin w → ℝ) →ₗ[ℝ] ℝ :=
  ∑ l : Fin w, if l.val < n then LinearMap.proj l else 0

theorem Zs_apply {w : ℕ} (n : ℕ) (x : Fin w → ℝ) :
    Zs n x = ∑ l : Fin w, if l.val < n then x l else 0 := by
  simp only [Zs, LinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  split_ifs <;> simp

theorem Zs_zero {w : ℕ} (x : Fin w → ℝ) : Zs 0 x = 0 := by simp [Zs_apply]

theorem Zs_top {w : ℕ} (x : Fin w → ℝ) : Zs w x = ∑ l, x l := by simp [Zs_apply]

theorem Zs_succ {w : ℕ} (i : Fin w) (x : Fin w → ℝ) : Zs (i.val + 1) x = Zs i.val x + x i := by
  rw [Zs_apply, Zs_apply, ← Finset.sum_add_sum_compl (s := {i}), Finset.sum_singleton,
    ← Finset.sum_add_sum_compl (s := {i}) (f := fun l : Fin w => if l.val < i.val then x l else 0),
    Finset.sum_singleton]
  simp only [lt_add_iff_pos_right, zero_lt_one, if_true, lt_irrefl, if_false, zero_add]
  rw [add_comm]; congr 1
  refine Finset.sum_congr rfl (fun l hl => ?_)
  have hne : l ≠ i := by simpa using hl
  have hne' : l.val ≠ i.val := fun h => hne (Fin.ext h)
  have : (l.val < i.val + 1) ↔ (l.val < i.val) := by omega
  simp [this]

theorem Zs_nonneg {w : ℕ} {x : Fin w → ℝ} (hx : ∀ i, 0 ≤ x i) (n : ℕ) : 0 ≤ Zs n x := by
  rw [Zs_apply]; exact Finset.sum_nonneg (fun l _ => by split_ifs <;> simp [hx l])

theorem Zs_le {w : ℕ} {x : Fin w → ℝ} (hx : ∀ i, 0 ≤ x i) (n : ℕ) : Zs n x ≤ ∑ l, x l := by
  rw [Zs_apply]; exact Finset.sum_le_sum (fun l _ => by split_ifs <;> simp [hx l])

theorem Zs_abs {w : ℕ} (x : Fin w → ℝ) (n : ℕ) : |Zs n x| ≤ w * ‖x‖ := by
  rw [Zs_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ l ∈ (Finset.univ : Finset (Fin w)), |if l.val < n then x l else 0| ≤ ‖x‖ := by
    intro l _
    split_ifs
    · exact norm_le_pi_norm x l
    · simp
  refine (Finset.sum_le_card_nsmul _ _ _ this).trans ?_
  simp

/-- integer data of the node -/
def nz0 {w : ℕ} (m : ℕ) (x : Fin w → ℝ) (θ : ℝ) : Fin (w + 1) → ℤ :=
  fun j => ⌊(m:ℝ) * Zs j.val x + θ⌋

def ndv {w : ℕ} (m : ℕ) (z : Fin (w + 1) → ℤ) : Fin w → ℝ :=
  fun i => (((z i.succ : ℤ) : ℝ) - ((z i.castSucc : ℤ) : ℝ)) / m

/-- Kuhn node -/
def node {w : ℕ} (m : ℕ) (x : Fin w → ℝ) (θ : ℝ) : Fin w → ℝ := ndv m (nz0 m x θ)

theorem node_apply {w : ℕ} (m : ℕ) (x : Fin w → ℝ) (θ : ℝ) (i : Fin w) :
    node m x θ i = (((⌊(m:ℝ) * Zs (i.val + 1) x + θ⌋ : ℤ) : ℝ) -
      ((⌊(m:ℝ) * Zs i.val x + θ⌋ : ℤ) : ℝ)) / m := rfl

theorem node_mem {w : ℕ} {m : ℕ} (hm : 0 < m) {σ : Finset (Fin w)} {x : Fin w → ℝ}
    (hx : x ∈ Dl σ) {θ : ℝ} (hθ : θ ∈ Ico (0:ℝ) 1) : node m x θ ∈ Dl σ := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
  · rw [node_apply]
    refine div_nonneg (sub_nonneg.2 ?_) hm'.le
    have : Zs i.val x ≤ Zs (i.val + 1) x := by rw [Zs_succ]; linarith [hx.1 i]
    exact_mod_cast Int.floor_le_floor (by gcongr)
  · simp_rw [node_apply, ← Finset.sum_div]
    rw [Finset.sum_fin_eq_sum_range]
    have : ∑ i ∈ Finset.range w, (if h : i < w then
        ((⌊(m:ℝ) * Zs ((⟨i, h⟩ : Fin w).val + 1) x + θ⌋ : ℤ) : ℝ) -
          ((⌊(m:ℝ) * Zs (⟨i, h⟩ : Fin w).val x + θ⌋ : ℤ) : ℝ) else 0) =
        ∑ i ∈ Finset.range w, (((⌊(m:ℝ) * Zs (i + 1) x + θ⌋ : ℤ) : ℝ) -
          ((⌊(m:ℝ) * Zs i x + θ⌋ : ℤ) : ℝ)) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [dif_pos (Finset.mem_range.1 hi)]
    rw [this, Finset.sum_range_sub (fun i => ((⌊(m:ℝ) * Zs i x + θ⌋ : ℤ) : ℝ)), Zs_zero, Zs_top,
      hx.2.1, mul_zero, zero_add, mul_one]
    have h0 : ⌊θ⌋ = 0 := Int.floor_eq_zero_iff.2 hθ
    rw [show ((m:ℝ) + θ) = ((m:ℤ):ℝ) + θ by simp, Int.floor_intCast_add, h0]
    simp [hm'.ne']
  · rw [node_apply, Zs_succ, hx.2.2 i hi, add_zero, sub_self, zero_div]

theorem node_dist {w : ℕ} {m : ℕ} (hm : 0 < m) (x : Fin w → ℝ) (θ : ℝ) :
    ‖node m x θ - x‖ ≤ 1 / m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun i => ?_)
  have h1 := Int.fract_nonneg ((m:ℝ) * Zs (i.val + 1) x + θ)
  have h2 := Int.fract_lt_one ((m:ℝ) * Zs (i.val + 1) x + θ)
  have h3 := Int.fract_nonneg ((m:ℝ) * Zs i.val x + θ)
  have h4 := Int.fract_lt_one ((m:ℝ) * Zs i.val x + θ)
  have : (node m x θ - x) i = (Int.fract ((m:ℝ) * Zs i.val x + θ) -
      Int.fract ((m:ℝ) * Zs (i.val + 1) x + θ)) / m := by
    rw [Pi.sub_apply, node_apply, Int.fract, Int.fract]
    field_simp
    rw [Zs_succ]; ring
  rw [this, Real.norm_eq_abs, abs_div, abs_of_pos hm']
  gcongr
  rw [abs_le]; constructor <;> linarith

theorem nz0_eq {w : ℕ} (m : ℕ) (x : Fin w → ℝ) (θ : ℝ) :
    nz0 m x θ = fun j : Fin (w + 1) => ⌊(fun j : Fin (w + 1) => (m:ℝ) * Zs j.val x) j + θ⌋ := rfl

theorem integrable_node {w : ℕ} {F : Type*} [NormedAddCommGroup F] (m : ℕ) (x : Fin w → ℝ)
    (f : (Fin w → ℝ) → F) : IntegrableOn (fun θ => f (node m x θ)) (Ico 0 1) :=
  integrable_disc (fun j : Fin (w + 1) => (m:ℝ) * Zs j.val x) (fun z => f (ndv m z))

theorem integrable_node2 {w : ℕ} {F : Type*} [NormedAddCommGroup F] (m : ℕ) (x x' : Fin w → ℝ)
    (f : (Fin w → ℝ) → (Fin w → ℝ) → F) :
    IntegrableOn (fun θ => f (node m x θ) (node m x' θ)) (Ico 0 1) :=
  integrable_disc (J := Fin (w + 1) ⊕ Fin (w + 1))
    (Sum.elim (fun j => (m:ℝ) * Zs j.val x) (fun j => (m:ℝ) * Zs j.val x'))
    (fun z => f (ndv m (fun j => z (Sum.inl j))) (ndv m (fun j => z (Sum.inr j))))

/-- Kuhn average -/
def KI {w : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (m : ℕ)
    (f : (Fin w → ℝ) → F) (x : Fin w → ℝ) : F := ∫ θ in Ico (0:ℝ) 1, f (node m x θ)

theorem KI_id {w : ℕ} {m : ℕ} (hm : 0 < m) (x : Fin w → ℝ) : KI m (fun y => y) x = x := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  funext i
  have h1 : (KI m (fun y => y) x) i = ∫ θ in Ico (0:ℝ) 1, node m x θ i := by
    have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin w => ℝ) i).integral_comp_comm
      (integrable_node m x (fun y => y))
    exact this.symm
  rw [h1]
  simp_rw [node_apply]
  rw [integral_div, integral_sub, integral_floor, integral_floor, Zs_succ]
  · field_simp; ring
  · exact integrable_disc (J := Unit) (fun _ => _) (fun z => ((z ()) : ℝ))
  · exact integrable_disc (J := Unit) (fun _ => _) (fun z => ((z ()) : ℝ))

theorem KI_clm {w : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {m : ℕ} (hm : 0 < m)
    (A : (Fin w → ℝ) →L[ℝ] F) (x : Fin w → ℝ) : KI m (fun y => A y) x = A x := by
  have := A.integral_comp_comm (integrable_node m x (fun y => y))
  rw [KI, this]; congr 1; exact KI_id hm x

theorem integral_node_dist {w : ℕ} {m : ℕ} (hm : 0 < m) (x x' : Fin w → ℝ) :
    ∫ θ in Ico (0:ℝ) 1, ‖node m x θ - node m x' θ‖ ≤ 2 * w * w * ‖x - x'‖ := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hint : ∀ n : ℕ, IntegrableOn (fun θ : ℝ => |((⌊(m:ℝ) * Zs n x + θ⌋ : ℤ) : ℝ) -
      ((⌊(m:ℝ) * Zs n x' + θ⌋ : ℤ) : ℝ)|) (Ico 0 1) := fun n =>
    integrable_disc (J := Bool) (fun b => if b then (m:ℝ) * Zs n x else (m:ℝ) * Zs n x')
      (fun z => |((z true : ℤ) : ℝ) - ((z false : ℤ) : ℝ)|)
  have h1 : ∀ θ : ℝ, ‖node m x θ - node m x' θ‖ ≤ ∑ i : Fin w,
      ((|((⌊(m:ℝ) * Zs (i.val + 1) x + θ⌋ : ℤ) : ℝ) - ((⌊(m:ℝ) * Zs (i.val + 1) x' + θ⌋ : ℤ) : ℝ)| +
      |((⌊(m:ℝ) * Zs i.val x + θ⌋ : ℤ) : ℝ) - ((⌊(m:ℝ) * Zs i.val x' + θ⌋ : ℤ) : ℝ)|) / m) := by
    intro θ
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun i _ => by positivity))).2 (fun i => ?_)
    refine le_trans ?_ (Finset.single_le_sum (f := fun i : Fin w =>
      ((|((⌊(m:ℝ) * Zs (i.val + 1) x + θ⌋ : ℤ) : ℝ) - ((⌊(m:ℝ) * Zs (i.val + 1) x' + θ⌋ : ℤ) : ℝ)| +
      |((⌊(m:ℝ) * Zs i.val x + θ⌋ : ℤ) : ℝ) - ((⌊(m:ℝ) * Zs i.val x' + θ⌋ : ℤ) : ℝ)|) / m))
      (fun i _ => by positivity) (Finset.mem_univ i))
    rw [Pi.sub_apply, node_apply, node_apply, ← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos hm']
    gcongr
    refine le_trans (le_of_eq ?_) (abs_sub _ _)
    congr 1; ring
  calc _ ≤ ∫ θ in Ico (0:ℝ) 1, ∑ i : Fin w,
      ((|((⌊(m:ℝ) * Zs (i.val + 1) x + θ⌋ : ℤ) : ℝ) - ((⌊(m:ℝ) * Zs (i.val + 1) x' + θ⌋ : ℤ) : ℝ)| +
      |((⌊(m:ℝ) * Zs i.val x + θ⌋ : ℤ) : ℝ) - ((⌊(m:ℝ) * Zs i.val x' + θ⌋ : ℤ) : ℝ)|) / m) := by
        refine integral_mono (integrable_node2 m x x' (fun a b => ‖a - b‖)) ?_ h1
        exact integrable_finset_sum _ (fun i _ => ((hint _).add (hint _)).div_const _)
    _ = ∑ i : Fin w, ((|(m:ℝ) * Zs (i.val + 1) x - (m:ℝ) * Zs (i.val + 1) x'| +
          |(m:ℝ) * Zs i.val x - (m:ℝ) * Zs i.val x'|) / m) := by
        rw [integral_finset_sum]
        swap
        · exact fun i _ => ((hint _).add (hint _)).div_const _
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [integral_div, integral_add (hint _) (hint _), integral_floor_abs, integral_floor_abs]
    _ ≤ ∑ i : Fin w, (2 * w * ‖x - x'‖) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        have h2 : ∀ n : ℕ, |(m:ℝ) * Zs n x - (m:ℝ) * Zs n x'| ≤ m * (w * ‖x - x'‖) := fun n => by
          rw [← mul_sub, ← map_sub, abs_mul, abs_of_pos hm']
          gcongr; exact Zs_abs _ _
        rw [div_le_iff₀ hm']
        have := h2 (i.val + 1); have := h2 i.val
        linarith
    _ = _ := by simp; ring

/-- C^1 closeness of the Kuhn average -/
theorem KI_close {w : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {m : ℕ} (hm : 0 < m)
    (f : (Fin w → ℝ) → F) {σ : Finset (Fin w)} {x x' : Fin w → ℝ} (hx : x ∈ Dl σ) (hx' : x' ∈ Dl σ)
    (hxx : ‖x - x'‖ ≤ 1 / m) (A : (Fin w → ℝ) →L[ℝ] F) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ y ∈ Dl σ, ∀ y' ∈ Dl σ, ‖y - x‖ ≤ 2 / m → ‖y' - x‖ ≤ 2 / m →
      ‖f y - f y' - A (y - y')‖ ≤ ε * ‖y - y'‖) :
    ‖(KI m f x - f x) - (KI m f x' - f x')‖ ≤ ε * (2 * w * w + 1) * ‖x - x'‖ := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have e1 : KI m f x - KI m f x' - A (x - x') =
      ∫ θ in Ico (0:ℝ) 1, (f (node m x θ) - f (node m x' θ) - A (node m x θ - node m x' θ)) := by
    have := KI_clm hm A x
    have h2 := KI_clm hm A x'
    rw [KI] at this h2
    simp_rw [map_sub]
    rw [integral_sub, integral_sub, integral_sub, this, h2]
    · rfl
    · exact integrable_node m x (fun y => A y)
    · exact integrable_node m x' (fun y => A y)
    · exact integrable_node m x f
    · exact integrable_node m x' f
    · exact integrable_node2 m x x' (fun a b => f a - f b)
    · exact integrable_node2 m x x' (fun a b => A a - A b)
  have h2m : (1:ℝ) / m ≤ 2 / m := by gcongr; norm_num
  have e2 : ‖KI m f x - KI m f x' - A (x - x')‖ ≤ ε * (2 * w * w * ‖x - x'‖) := by
    rw [e1]
    calc _ ≤ ∫ θ in Ico (0:ℝ) 1, ε * ‖node m x θ - node m x' θ‖ := by
          refine norm_integral_le_of_norm_le
            ((integrable_node2 m x x' (fun a b => ‖a - b‖)).const_mul ε) ?_
          rw [ae_restrict_iff' measurableSet_Ico]
          refine Eventually.of_forall (fun θ hθ => ?_)
          refine h _ (node_mem hm hx hθ) _ (node_mem hm hx' hθ) ((node_dist hm x θ).trans h2m) ?_
          calc ‖node m x' θ - x‖ = ‖(node m x' θ - x') + (x' - x)‖ := by congr 1; abel
            _ ≤ 1 / m + 1 / m := (norm_add_le _ _).trans (add_le_add (node_dist hm x' θ)
                (by rw [norm_sub_rev]; exact hxx))
            _ = 2 / m := by ring
      _ = ε * ∫ θ in Ico (0:ℝ) 1, ‖node m x θ - node m x' θ‖ := integral_const_mul _ _
      _ ≤ _ := by gcongr; exact integral_node_dist hm x x'
  have e3 := h x hx x' hx' (by simp; positivity) (by rw [norm_sub_rev]; exact hxx.trans h2m)
  calc _ = ‖(KI m f x - KI m f x' - A (x - x')) - (f x - f x' - A (x - x'))‖ := by congr 1; abel
    _ ≤ ε * (2 * w * w * ‖x - x'‖) + ε * ‖x - x'‖ := (norm_sub_le _ _).trans (add_le_add e2 e3)
    _ = _ := by ring

theorem KI_sup {w : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {m : ℕ} (hm : 0 < m)
    (f : (Fin w → ℝ) → F) {σ : Finset (Fin w)} {x : Fin w → ℝ} (hx : x ∈ Dl σ) (y0 : F) {ε : ℝ}
    (h : ∀ y ∈ Dl σ, ‖y - x‖ ≤ 1 / m → ‖f y - y0‖ ≤ ε) : ‖KI m f x - y0‖ ≤ ε := by
  have e1 : KI m f x - y0 = ∫ θ in Ico (0:ℝ) 1, (f (node m x θ) - y0) := by
    rw [integral_sub (integrable_node m x f) (integrable_node m x (fun _ => y0))]
    simp [KI]
  rw [e1]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ico (0:ℝ) 1) (C := ε)
    (f := fun θ => f (node m x θ) - y0) (by simp)
    (fun θ hθ => h _ (node_mem hm hx hθ) (node_dist hm x θ))
  simpa using this

/-- cells of the Kuhn arrangement -/
def Kcell {w w' : ℕ} (m : ℕ) (c : Fin w' → Fin w → ℝ) (σ' : Finset (Fin w')) : Prop :=
  ∀ (j k : ℕ) (n : ℤ), (∀ t ∈ Dl σ', (n:ℝ) ≤ m * (Zs j (lin c t) - Zs k (lin c t))) ∨
    (∀ t ∈ Dl σ', m * (Zs j (lin c t) - Zs k (lin c t)) ≤ (n:ℝ))

theorem Kcell.diam {w w' : ℕ} {m : ℕ} (hm : 0 < m) {c : Fin w' → Fin w → ℝ} {σ' : Finset (Fin w')}
    (h : Kcell m c σ') {t t' : Fin w' → ℝ} (ht : t ∈ Dl σ') (ht' : t' ∈ Dl σ') :
    ‖lin c t - lin c t'‖ ≤ 1 / m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have key : ∀ i : Fin w, ∀ t ∈ Dl σ', ∀ t' ∈ Dl σ', (m:ℝ) * lin c t i ≤ m * lin c t' i + 1 := by
    intro i t ht t' ht'
    by_contra hcon
    push Not at hcon
    have e : ∀ t, (m:ℝ) * lin c t i = m * (Zs (i.val + 1) (lin c t) - Zs i.val (lin c t)) := by
      intro t; rw [Zs_succ]; ring
    rcases h (i.val + 1) i.val (⌊(m:ℝ) * lin c t' i⌋ + 1) with h1 | h1
    · have := h1 t' ht'
      rw [← e] at this
      push_cast at this
      linarith [Int.lt_floor_add_one ((m:ℝ) * lin c t' i)]
    · have := h1 t ht
      rw [← e] at this
      push_cast at this
      linarith [Int.floor_le ((m:ℝ) * lin c t' i)]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun i => ?_)
  have h1 := key i t ht t' ht'
  have h2 := key i t' ht' t ht
  rw [Pi.sub_apply, Real.norm_eq_abs, le_div_iff₀ hm']
  have h3 : |lin c t i - lin c t' i| * m = |(lin c t i - lin c t' i) * m| := by
    rw [abs_mul, abs_of_pos hm']
  rw [h3, abs_le]
  constructor <;> nlinarith

theorem exists_max_affine {J T : Type*} [Finite J] [Nonempty J] (D : Set T) (u : J → T → ℝ)
    (h : ∀ j k, (∀ t ∈ D, u j t ≤ u k t) ∨ (∀ t ∈ D, u k t ≤ u j t)) :
    ∃ k, ∀ j, ∀ t ∈ D, u j t ≤ u k t := by
  let r : J → J → Prop := fun j k => ∀ t ∈ D, u j t ≤ u k t
  have : IsTrans J r := ⟨fun a b c h1 h2 t ht => (h1 t ht).trans (h2 t ht)⟩
  have hd : Directed r (id : J → J) := by
    intro a b
    rcases h a b with h1 | h1
    · exact ⟨b, h1, fun t _ => le_rfl⟩
    · exact ⟨a, fun t _ => le_rfl, h1⟩
  obtain ⟨z, hz⟩ := hd.finite_le (id : J → J)
  exact ⟨z, hz⟩

theorem vol_floor {w : ℕ} (u : Fin (w + 1) → ℝ) (hu : u 0 = 0) (z : Fin (w + 1) → ℤ) (hz : z 0 = 0)
    (a b : Fin (w + 1)) (ha : ∀ j, (z j : ℝ) - u j ≤ z a - u a) (hb : ∀ j, (z b : ℝ) - u b ≤ z j - u j) :
    volume.real (Ico (0:ℝ) 1 ∩ {θ | (fun j => ⌊u j + θ⌋) = z}) =
      max 0 (1 + (z b - u b) - (z a - u a)) := by
  have : Ico (0:ℝ) 1 ∩ {θ | (fun j => ⌊u j + θ⌋) = z} = Ico (z a - u a : ℝ) (1 + (z b - u b)) := by
    ext θ
    simp only [mem_inter_iff, mem_Ico, mem_setOf_eq, funext_iff, Int.floor_eq_iff]
    constructor
    · rintro ⟨-, h⟩
      constructor
      · linarith [(h a).1]
      · linarith [(h b).2]
    · rintro ⟨h1, h2⟩
      have h3 : ∀ j, (z j : ℝ) ≤ u j + θ ∧ u j + θ < z j + 1 := fun j =>
        ⟨by linarith [ha j], by linarith [hb j]⟩
      have := h3 0
      rw [hu, hz] at this
      exact ⟨⟨by simpa using this.1, by simpa using this.2⟩, h3⟩
  rw [this, Real.volume_real_Ico, max_comm]

theorem KI_affine {w w' : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {m : ℕ} (f : (Fin w → ℝ) → F) (c : Fin w' → Fin w → ℝ) {σ' : Finset (Fin w')}
    {σ : Finset (Fin w)} (hmaps : MapsTo (lin c) (Dl σ') (Dl σ)) (h : Kcell m c σ')
    {t : Fin w' → ℝ} (ht : t ∈ Dl σ') :
    lin (fun i => KI m f (c i)) t = KI m f (lin c t) := by
  classical
  set U : (Fin w → ℝ) → Fin (w + 1) → ℝ := fun x j => (m:ℝ) * Zs j.val x with hU
  set E : (Fin w → ℝ) → (Fin (w + 1) → ℤ) → Set ℝ := fun x z =>
    Ico (0:ℝ) 1 ∩ {θ | (fun j => ⌊U x j + θ⌋) = z} with hE
  set S : Finset (Fin (w + 1) → ℤ) := Fintype.piFinset (fun _ => Finset.Icc 0 (m:ℤ)) with hS
  have hmem : ∀ x ∈ Dl σ, ∀ θ ∈ Ico (0:ℝ) 1, nz0 m x θ ∈ S := by
    intro x hx θ hθ
    rw [hS, Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Icc]
    have h0 := Zs_nonneg hx.1 j.val
    have h1 := Zs_le hx.1 j.val
    rw [hx.2.1] at h1
    have hm0 : (0:ℝ) ≤ m := by positivity
    constructor
    · exact Int.floor_nonneg.2 (by have := hθ.1; positivity)
    · have : ⌊(m:ℝ) * Zs j.val x + θ⌋ < (m:ℤ) + 1 := by
        rw [Int.floor_lt]; push_cast
        nlinarith [hθ.2]
      show ⌊(m:ℝ) * Zs j.val x + θ⌋ ≤ (m:ℤ)
      omega
  have hmeas : ∀ x z, MeasurableSet (E x z) := by
    intro x z
    refine measurableSet_Ico.inter ?_
    have hm : Measurable (fun θ : ℝ => (fun j => ⌊U x j + θ⌋ : Fin (w + 1) → ℤ)) :=
      measurable_pi_lambda _ (fun j => Int.measurable_floor.comp (measurable_const.add measurable_id))
    exact hm (measurableSet_singleton z)
  have hsum : ∀ x ∈ Dl σ, KI m f x = ∑ z ∈ S, volume.real (E x z) • f (ndv m z) := by
    intro x hx
    have h1 : KI m f x = ∫ θ in Ico (0:ℝ) 1, ∑ z ∈ S, (E x z).indicator (fun _ => f (ndv m z)) θ := by
      refine setIntegral_congr_fun measurableSet_Ico (fun θ hθ => ?_)
      rw [Finset.sum_eq_single (nz0 m x θ)]
      · rw [indicator_of_mem]
        · rfl
        · exact ⟨hθ, rfl⟩
      · intro z _ hz
        exact indicator_of_notMem (fun h => hz h.2.symm) _
      · intro h; exact absurd (hmem x hx θ hθ) h
    rw [h1, integral_finset_sum]
    · refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [integral_indicator_const _ (hmeas x z), measureReal_restrict_apply (hmeas x z)]
      congr 2
      exact inter_eq_left.2 (fun θ hθ => hθ.1)
    · intro z _
      exact (integrable_const (f (ndv m z))).indicator (hmeas x z)
  have hvol : ∀ z, volume.real (E (lin c t) z) = ∑ i, t i * volume.real (E (c i) z) := by
    intro z
    by_cases hz0 : z 0 = 0
    · -- affine functions
      set u : Fin (w + 1) → (Fin w' → ℝ) → ℝ := fun j s => (z j : ℝ) - U (lin c s) j with hu
      have hrel : ∀ j k, (∀ s ∈ Dl σ', u j s ≤ u k s) ∨ (∀ s ∈ Dl σ', u k s ≤ u j s) := by
        intro j k
        rcases h j.val k.val (z j - z k) with h1 | h1
        · left; intro s hs; have := h1 s hs; push_cast at this
          simp only [hu, hU]; linarith
        · right; intro s hs; have := h1 s hs; push_cast at this
          simp only [hu, hU]; linarith
      obtain ⟨a, ha⟩ := exists_max_affine (Dl σ') u hrel
      obtain ⟨b, hb⟩ := exists_max_affine (Dl σ') (fun j s => - u j s) (fun j k => by
        rcases hrel j k with h1 | h1
        · right; intro s hs; linarith [h1 s hs]
        · left; intro s hs; linarith [h1 s hs])
      have hU0 : ∀ x, U x 0 = 0 := fun x => by simp [hU, Zs_zero]
      have hv : ∀ s ∈ Dl σ', volume.real (E (lin c s) z) = max 0 (1 + u b s - u a s) := by
        intro s hs
        exact vol_floor (U (lin c s)) (hU0 _) z hz0 a b (fun j => ha j s hs)
          (fun j => by have := hb j s hs; simp only [hu] at this; linarith)
      have hsing : ∀ i ∈ σ', volume.real (E (c i) z) =
          max 0 (1 + u b (Pi.single i 1) - u a (Pi.single i 1)) := by
        intro i hi
        rw [← hv _ (single_mem_Dl hi), lin_single]
      have hval : ∀ s, 1 + u b s - u a s =
          1 + (z b - z a) + m * (Zs a.val (lin c s) - Zs b.val (lin c s)) := by
        intro s; simp only [hu, hU]; ring
      have hsupp : ∀ g : Fin w' → ℝ, ∑ i, t i * g i = ∑ i ∈ σ', t i * g i := by
        intro g
        symm
        refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
        rw [ht.2.2 i hi, zero_mul]
      rw [hv t ht, hsupp]
      rcases h a.val b.val (-(1 + (z b - z a))) with h1 | h1
      · have h2 : ∀ s ∈ Dl σ', 0 ≤ 1 + u b s - u a s := by
          intro s hs; rw [hval]; have := h1 s hs; push_cast at this; linarith
        rw [max_eq_right (h2 t ht)]
        rw [Finset.sum_congr rfl (fun i hi => by
          rw [hsing i hi, max_eq_right (h2 _ (single_mem_Dl hi)), hval, lin_single])]
        rw [← hsupp, hval]
        have e1 : ∀ n, Zs n (lin c t) = ∑ i, t i * Zs n (c i) := by
          intro n; rw [lin_apply, map_sum]; simp
        rw [e1, e1]
        have e2 := ht.2.1
        have : ∀ i, t i * (1 + ((z b:ℝ) - z a) + m * (Zs a.val (c i) - Zs b.val (c i))) =
            (1 + ((z b:ℝ) - z a)) * t i + (m * (t i * Zs a.val (c i)) - m * (t i * Zs b.val (c i))) :=
          fun i => by ring
        simp_rw [this]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum, e2]
        ring
      · have h2 : ∀ s ∈ Dl σ', 1 + u b s - u a s ≤ 0 := by
          intro s hs; rw [hval]; have := h1 s hs; push_cast at this; linarith
        rw [max_eq_left (h2 t ht)]
        symm
        refine Finset.sum_eq_zero (fun i hi => ?_)
        rw [hsing i hi, max_eq_left (h2 _ (single_mem_Dl hi)), mul_zero]
    · have : ∀ x, E x z = ∅ := by
        intro x
        rw [eq_empty_iff_forall_notMem]
        rintro θ ⟨h1, h2⟩
        apply hz0
        rw [← congrFun h2 0]
        simp only [hU, Fin.val_zero, Zs_zero, mul_zero, zero_add]
        exact Int.floor_eq_zero_iff.2 h1
      simp [this]
  rw [hsum _ (hmaps ht), lin_apply]
  simp_rw [hvol, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hi : i ∈ σ'
  · have : c i ∈ Dl σ := by rw [← lin_single c i]; exact hmaps (single_mem_Dl hi)
    rw [hsum _ this, Finset.smul_sum]
    simp_rw [smul_smul]
  · simp [ht.2.2 i hi]

theorem hpoly_Dl {w : ℕ} (σ : Finset (Fin w)) : HPoly (Dl σ) := by
  classical
  have := HPoly.of_fintype (V := Fin w → ℝ) (A := Fin w ⊕ ({i // i ∉ σ} ⊕ Bool)) (Sum.elim
    (fun i => (LinearMap.proj i : (Fin w → ℝ) →ₗ[ℝ] ℝ).toAffineMap)
    (Sum.elim (fun i => (-(LinearMap.proj i.1 : (Fin w → ℝ) →ₗ[ℝ] ℝ)).toAffineMap)
      (fun b => if b then (Zs w).toAffineMap - AffineMap.const ℝ _ 1
        else AffineMap.const ℝ _ 1 - (Zs w).toAffineMap)))
  convert this using 1
  ext t
  simp only [Dl, mem_setOf_eq, Sum.forall, Sum.elim_inl, Sum.elim_inr, Bool.forall_bool,
    Subtype.forall]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun i hi => by simp [h3 i hi], ?_, ?_⟩ <;> simp [Zs_top, h2]
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, ?_, fun i hi => ?_⟩
    · simp [Zs_top] at h3 h4; linarith
    · have := h2 i hi; have h5 := h1 i; simp at this h5; linarith

/-- Fine Kuhn refinement of a complex. -/
theorem fa {w : ℕ} (L : Cx (Fin w)) {m : ℕ} (hm : 0 < m) :
    ∃ (w' : ℕ) (L' : Cx (Fin w')) (c : Fin w' → Fin w → ℝ), (∀ i, {i} ∈ L'.faces) ∧
      InjOn (lin c) L'.real ∧ lin c '' L'.real = L.real ∧
      ∀ σ' ∈ L'.faces, (∃ σ ∈ L.faces, MapsTo (lin c) (Dl σ') (Dl σ)) ∧ Kcell m c σ' := by
  classical
  obtain ⟨q, ⟨e⟩⟩ := Finite.exists_equiv_fin L.faces
  set l : (Fin (w + 1) × Fin (w + 1) × Fin (2 * m + 1)) → (Fin w → ℝ) →ᵃ[ℝ] ℝ := fun x =>
    ((m:ℝ) • (Zs x.1.val - Zs x.2.1.val) : (Fin w → ℝ) →ₗ[ℝ] ℝ).toAffineMap -
      AffineMap.const ℝ _ ((x.2.2.val : ℝ) - m) with hl
  obtain ⟨w', L', c, h1, h2, h3, h4⟩ := tri (fun i => Dl (e.symm i).1) (fun i => hpoly_Dl _)
    (fun i => isCompact_Dl _) l
  refine ⟨w', L', c, h1, h2, ?_, fun σ' hσ' => ?_⟩
  · rw [h3]
    ext x
    simp only [mem_iUnion, Cx.real, mem_setOf_eq]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨_, (e.symm i).2, hi⟩
    · rintro ⟨σ, hσ, hx⟩; exact ⟨e ⟨σ, hσ⟩, by simpa using hx⟩
  · obtain ⟨⟨i, hi⟩, h5⟩ := h4 σ' hσ'
    refine ⟨⟨_, (e.symm i).2, hi⟩, ?_⟩
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    -- reduce to indices ≤ w
    have hred : ∀ j : ℕ, ∀ x : Fin w → ℝ, Zs j x = Zs (min j w) x := by
      intro j x
      rw [Zs_apply, Zs_apply]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      have h1 := l.2
      have h2 : (l.val < j) = (l.val < min j w) := propext (by omega)
      simp only [h2]
    intro j k n
    have hj : min j w < w + 1 := by omega
    have hk : min k w < w + 1 := by omega
    have hrange : ∀ t ∈ Dl σ', |(m:ℝ) * (Zs j (lin c t) - Zs k (lin c t))| ≤ m := by
      intro t ht
      have hx := hi ht
      have a1 := Zs_nonneg hx.1 j; have a2 := Zs_le hx.1 j
      have a3 := Zs_nonneg hx.1 k; have a4 := Zs_le hx.1 k
      rw [hx.2.1] at a2 a4
      rw [abs_mul, abs_of_pos hm']
      have : |Zs j (lin c t) - Zs k (lin c t)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      calc _ ≤ (m:ℝ) * 1 := by gcongr
        _ = m := mul_one _
    by_cases hn1 : n < -(m:ℤ)
    · left; intro t ht
      have := (abs_le.1 (hrange t ht)).1
      have h6 : (n:ℝ) < -(m:ℝ) := by exact_mod_cast hn1
      linarith
    · by_cases hn2 : (m:ℤ) < n
      · right; intro t ht
        have := (abs_le.1 (hrange t ht)).2
        have h6 : (m:ℝ) < n := by exact_mod_cast hn2
        linarith
      · have hnn : (n + m).toNat < 2 * m + 1 := by omega
        have hcast : (((n + m).toNat : ℕ) : ℝ) = n + m := by
          have : (((n + m).toNat : ℕ) : ℤ) = n + m := Int.toNat_of_nonneg (by omega)
          exact_mod_cast this
        have hval : ∀ x, l (⟨min j w, hj⟩, ⟨min k w, hk⟩, ⟨(n + m).toNat, hnn⟩) x =
            m * (Zs j x - Zs k x) - n := by
          intro x
          simp only [hl, AffineMap.coe_sub, Pi.sub_apply, LinearMap.coe_toAffineMap,
            LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul, AffineMap.const_apply]
          rw [hcast, hred j, hred k]; ring
        rcases h5 (⟨min j w, hj⟩, ⟨min k w, hk⟩, ⟨(n + m).toNat, hnn⟩) with h6 | h6
        · left; intro t ht; have := h6 t ht; rw [hval] at this; linarith
        · right; intro t ht; have := h6 t ht; rw [hval] at this; linarith

end P3
end OMA368
end

noncomputable section
open Set Metric Topology Filter
open scoped ContDiff
namespace OMA368

section P4a

abbrev Rn (n : ℕ) := Fin n → ℝ

theorem fin_ub {ι : Type*} [Finite ι] {p : ι → ℝ → Prop} (hm : ∀ i a b, a ≤ b → p i a → p i b)
    (h : ∀ i, ∃ a > 0, p i a) : ∃ a > 0, ∀ i, p i a := by
  classical
  cases nonempty_fintype ι
  choose a ha hp using h
  refine ⟨1 + ∑ i, a i, by have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => (ha i).le); linarith,
    fun i => hm i _ _ ?_ (hp i)⟩
  have := Finset.single_le_sum (f := a) (fun i _ => (ha i).le) (Finset.mem_univ i)
  linarith

theorem fin_lb {ι : Type*} [Finite ι] {p : ι → ℝ → Prop} (hm : ∀ i a b, 0 < a → a ≤ b → p i b → p i a)
    (h : ∀ i, ∃ a > 0, p i a) : ∃ a > 0, ∀ i, p i a := by
  obtain ⟨b, hb, h2⟩ := fin_ub (p := fun i b => 0 < b ∧ ∀ a, 0 < a → a ≤ b⁻¹ → p i a)
    (fun i a b hab h => ⟨h.1.trans_le hab, fun c hc hcb =>
      h.2 c hc (hcb.trans (inv_anti₀ h.1 hab))⟩) (fun i => by
      obtain ⟨a, ha, hp⟩ := h i
      exact ⟨a⁻¹, inv_pos.2 ha, inv_pos.2 ha, fun c hc hca => hm i _ _ hc (by simpa using hca) hp⟩)
  exact ⟨b⁻¹, inv_pos.2 hb, fun i => (h2 i).2 _ (inv_pos.2 hb) le_rfl⟩

theorem cont_cover {ι X Z : Type*} [Finite ι] [TopologicalSpace X] [TopologicalSpace Z] {f : X → Z}
    {S : ι → Set X} (hS : ∀ i, IsClosed (S i)) (h : ∀ i, ContinuousOn f (S i)) {T : Set X}
    (hT : T ⊆ ⋃ i, S i) : ContinuousOn f T :=
  ((locallyFinite_of_finite S).continuousOn_iUnion hS h).mono hT

theorem cont_of_lip {V G : Type*} [NormedAddCommGroup V] [NormedAddCommGroup G] {f : V → G} {S : Set V}
    {C : ℝ} (h : ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ C * ‖x - y‖) : ContinuousOn f S := by
  have : LipschitzOnWith (Real.toNNReal C) f S := by
    refine LipschitzOnWith.of_dist_le_mul (fun x hx y hy => ?_)
    rw [dist_eq_norm, dist_eq_norm]
    exact (h x hx y hy).trans (by gcongr; exact Real.le_coe_toNNReal C)
  exact this.continuousOn

variable {v q : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

structure Chart (P : Fin q → Set (Rn v)) (Y Bd : Set (Rn v × F)) where
  j : ℕ
  w0 : Rn v × Rn j
  r : ℝ
  hr : 0 < r
  Φ : Rn v × Rn j → F
  Θ : Rn v × F → Rn j
  maps : ∀ k, ∀ z, z.1 ∈ P k → ‖z - w0‖ ≤ 3 * r → (z.1, Φ z) ∈ Y ∧ (z.1, Φ z) ∉ Bd
  left : ∀ k, ∀ z, z.1 ∈ P k → ‖z - w0‖ ≤ 3 * r → Θ (z.1, Φ z) = z.2
  smΦ : ∀ k, Sm Φ {z | z.1 ∈ P k ∧ ‖z - w0‖ ≤ 3 * r}
  smΘ : ∀ k, Sm Θ ((fun z => (z.1, Φ z)) '' {z | z.1 ∈ P k ∧ ‖z - w0‖ ≤ 3 * r})
  op : ∃ O, IsOpen O ∧ ∀ y ∈ Y, (y ∈ O ↔ ∃ k z, z.1 ∈ P k ∧ ‖z - w0‖ < 3 * r ∧ y = (z.1, Φ z))

namespace Chart
variable {P : Fin q → Set (Rn v)} {Y Bd : Set (Rn v × F)} (C : Chart P Y Bd)

def Ψ (z : Rn v × Rn C.j) : Rn v × F := (z.1, C.Φ z)
def pt (y : Rn v × F) : Rn v × Rn C.j := (y.1, C.Θ y)
def dk (k : Fin q) (ρ : ℝ) : Set (Rn v × Rn C.j) := {z | z.1 ∈ P k ∧ ‖z - C.w0‖ ≤ ρ}
def dom (ρ : ℝ) : Set (Rn v × Rn C.j) := {z | (∃ k, z.1 ∈ P k) ∧ ‖z - C.w0‖ ≤ ρ}
def img (ρ : ℝ) : Set (Rn v × F) := C.Ψ '' C.dom ρ

theorem dk_sub (k) (ρ) : C.dk k ρ ⊆ C.dom ρ := fun z hz => ⟨⟨k, hz.1⟩, hz.2⟩
theorem dom_eq (ρ) : C.dom ρ = ⋃ k, C.dk k ρ := by
  ext z; simp [dom, dk]
theorem dom_mono {ρ ρ' : ℝ} (h : ρ ≤ ρ') : C.dom ρ ⊆ C.dom ρ' := fun z hz => ⟨hz.1, hz.2.trans h⟩
theorem img_mono {ρ ρ' : ℝ} (h : ρ ≤ ρ') : C.img ρ ⊆ C.img ρ' := image_mono (C.dom_mono h)

theorem Ψ_mem {z} (hz : z ∈ C.dom (3 * C.r)) : C.Ψ z ∈ Y := by
  obtain ⟨⟨k, hk⟩, h⟩ := hz; exact (C.maps k z hk h).1
theorem Ψ_notMem {z} (hz : z ∈ C.dom (3 * C.r)) : C.Ψ z ∉ Bd := by
  obtain ⟨⟨k, hk⟩, h⟩ := hz; exact (C.maps k z hk h).2
theorem pt_Ψ {z} (hz : z ∈ C.dom (3 * C.r)) : C.pt (C.Ψ z) = z := by
  obtain ⟨⟨k, hk⟩, h⟩ := hz
  exact Prod.ext rfl (C.left k z hk h)
theorem pt_mem {y} {ρ : ℝ} (hρ : ρ ≤ 3 * C.r) (hy : y ∈ C.img ρ) : C.pt y ∈ C.dom ρ := by
  obtain ⟨z, hz, rfl⟩ := hy
  rwa [C.pt_Ψ (C.dom_mono hρ hz)]
theorem Ψ_pt {y} (hy : y ∈ C.img (3 * C.r)) : C.Ψ (C.pt y) = y := by
  obtain ⟨z, hz, rfl⟩ := hy
  rw [C.pt_Ψ hz]
theorem img_sub : C.img (3 * C.r) ⊆ Y := by
  rintro _ ⟨z, hz, rfl⟩; exact C.Ψ_mem hz
theorem img_bd {y} (hy : y ∈ C.img (3 * C.r)) : y ∉ Bd := by
  obtain ⟨z, hz, rfl⟩ := hy; exact C.Ψ_notMem hz
theorem mem_img {y} {ρ : ℝ} (hy : y ∈ C.img (3 * C.r)) (h : ‖C.pt y - C.w0‖ ≤ ρ) : y ∈ C.img ρ :=
  ⟨C.pt y, ⟨(C.pt_mem le_rfl hy).1, h⟩, C.Ψ_pt hy⟩

theorem smΨk (k) : Sm C.Ψ (C.dk k (3 * C.r)) :=
  Sm.prodMk (ContDiff.sm contDiff_fst _) (C.smΦ k)

theorem compact_dk (hP : ∀ k, IsCompact (P k)) (k ρ) : IsCompact (C.dk k ρ) := by
  have : C.dk k ρ = closedBall C.w0 ρ ∩ Prod.fst ⁻¹' (P k) := by
    ext z; simp [dk, dist_eq_norm, and_comm]
  rw [this]
  exact (isCompact_closedBall _ _).inter_right ((hP k).isClosed.preimage continuous_fst)

theorem compact_dom (hP : ∀ k, IsCompact (P k)) (ρ) : IsCompact (C.dom ρ) := by
  rw [dom_eq]; exact isCompact_iUnion (fun k => C.compact_dk hP k ρ)

theorem cont_Ψ (hP : ∀ k, IsCompact (P k)) : ContinuousOn C.Ψ (C.dom (3 * C.r)) :=
  cont_cover (S := fun k => C.dk k (3 * C.r)) (fun k => (C.compact_dk hP k _).isClosed)
    (fun k => (C.smΨk k).continuousOn) (C.dom_eq _).subset

theorem compact_img (hP : ∀ k, IsCompact (P k)) {ρ} (hρ : ρ ≤ 3 * C.r) : IsCompact (C.img ρ) :=
  (C.compact_dom hP ρ).image_of_continuousOn ((C.cont_Ψ hP).mono (C.dom_mono hρ))

/-- open version -/
theorem op_lt (hP : ∀ k, IsCompact (P k)) {ρ} (hρ : ρ ≤ 3 * C.r) :
    ∃ O, IsOpen O ∧ ∀ y ∈ Y, (y ∈ O ↔ y ∈ C.img (3 * C.r) ∧ ‖C.pt y - C.w0‖ < ρ) := by
  obtain ⟨O, hO, h⟩ := C.op
  have hc : IsCompact (C.Ψ '' (C.dom (3 * C.r) ∩ {z | ρ ≤ ‖z - C.w0‖})) := by
    refine IsCompact.image_of_continuousOn ?_ ((C.cont_Ψ hP).mono inter_subset_left)
    exact (C.compact_dom hP _).inter_right (isClosed_le continuous_const (by fun_prop))
  refine ⟨O \ (C.Ψ '' (C.dom (3 * C.r) ∩ {z | ρ ≤ ‖z - C.w0‖})), hO.sdiff hc.isClosed, fun y hy => ?_⟩
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨k, z, hz, hz2, rfl⟩ := (h y hy).1 h1
    have hzd : z ∈ C.dom (3 * C.r) := ⟨⟨k, hz⟩, hz2.le⟩
    refine ⟨⟨z, hzd, rfl⟩, ?_⟩
    change ‖C.pt (C.Ψ z) - C.w0‖ < ρ
    rw [C.pt_Ψ hzd]
    by_contra hcon
    exact h2 ⟨z, ⟨hzd, not_lt.1 hcon⟩, rfl⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨z, hz, rfl⟩ := h1
    rw [C.pt_Ψ hz] at h2
    obtain ⟨⟨k, hk⟩, hz3⟩ := hz
    refine ⟨(h _ hy).2 ⟨k, z, hk, h2.trans_le hρ, rfl⟩, ?_⟩
    rintro ⟨z', ⟨hz', hz''⟩, he⟩
    have := congrArg C.pt he
    rw [C.pt_Ψ hz', C.pt_Ψ ⟨⟨k, hk⟩, hz3⟩] at this
    rw [this] at hz''
    exact absurd h2 (not_lt.2 hz'')

theorem near (hP : ∀ k, IsCompact (P k)) {ρ ρ'} (h : ρ < ρ') (hρ' : ρ' ≤ 3 * C.r) :
    ∃ δ > 0, ∀ y ∈ C.img ρ, ∀ y' ∈ Y, ‖y - y'‖ < δ → y' ∈ C.img ρ' := by
  obtain ⟨O, hO, hO2⟩ := C.op_lt hP hρ'
  have hsub : C.img ρ ⊆ O := by
    intro y hy
    have hy3 := C.img_mono (h.le.trans hρ') hy
    exact (hO2 y (C.img_sub hy3)).2 ⟨hy3, (C.pt_mem (h.le.trans hρ') hy).2.trans_lt h⟩
  obtain ⟨δ, hδ, h3⟩ := (C.compact_img hP (h.le.trans hρ')).exists_thickening_subset_open hO hsub
  refine ⟨δ, hδ, fun y hy y' hy' hd => ?_⟩
  have := (hO2 y' hy').1 (h3 (mem_thickening_iff.2 ⟨y, hy, by rwa [dist_comm, dist_eq_norm]⟩))
  exact C.mem_img this.1 this.2.le

open Classical in
def push {G : Type*} [Zero G] (ψ : Rn v × Rn C.j → G) (y : Rn v × F) : G :=
  if y ∈ C.img (3 * C.r) then ψ (C.pt y) else 0

theorem push_sm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (hP : ∀ k, IsCompact (P k))
    (hY : IsCompact Y) {ψ : Rn v × Rn C.j → G} (hψ : ContDiff ℝ ∞ ψ) {ρ : ℝ} (hρ : ρ < 3 * C.r)
    (h0 : ∀ z, ρ ≤ ‖z - C.w0‖ → ψ z = 0) (k : Fin q) : Sm (C.push ψ) {y | y ∈ Y ∧ y.1 ∈ P k} := by
  refine sm_of_local (hY.isClosed.inter ((hP k).isClosed.preimage continuous_fst)) ?_
  rintro y ⟨hy, hyk⟩
  obtain ⟨O, hO, h⟩ := C.op_lt hP le_rfl
  by_cases hU : y ∈ O
  · obtain ⟨θ, hθ, he⟩ := C.smΘ k
    refine ⟨O, hO.mem_nhds hU, fun y => ψ (y.1, θ y),
      (hψ.comp (contDiff_fst.prodMk hθ)).contDiffOn, ?_⟩
    rintro y' ⟨⟨hy', hyk'⟩, hyO⟩
    have h1 := ((h y' hy').1 hyO).1
    simp only [push, if_pos h1]
    have : C.Θ y' = θ y' := he ⟨C.pt y', ⟨hyk', (C.pt_mem le_rfl h1).2⟩, C.Ψ_pt h1⟩
    rw [pt, this]
  · have hn : y ∉ C.img ρ := by
      intro hc
      have hc3 := C.img_mono hρ.le hc
      exact hU ((h y hy).2 ⟨hc3, (C.pt_mem hρ.le hc).2.trans_lt hρ⟩)
    refine ⟨(C.img ρ)ᶜ, (C.compact_img hP hρ.le).isClosed.isOpen_compl.mem_nhds hn, fun _ => 0,
      contDiffOn_const, ?_⟩
    rintro y' ⟨⟨hy', hyk'⟩, hyO⟩
    simp only [push]
    split_ifs with h1
    · refine h0 _ ?_
      by_contra hcon
      exact hyO (C.mem_img h1 (not_le.1 hcon).le)
    · rfl

/-- uniform Lipschitz constant of Ψ along each stratum -/
theorem lipΨ (hP : ∀ k, IsCompact (P k)) : ∃ A > 0, ∀ k, ∀ z ∈ C.dk k (3 * C.r),
    ∀ z' ∈ C.dk k (3 * C.r), ‖C.Ψ z - C.Ψ z'‖ ≤ A * ‖z - z'‖ :=
  fin_ub (fun i a b hab h z hz z' hz' => (h z hz z' hz').trans (by gcongr))
    (fun k => (C.smΨk k).lip (C.compact_dk hP k _))

open Classical in
def mv (e : Rn v × F → Rn C.j) (y : Rn v × F) : Rn v × F :=
  if e y = 0 then y else C.Ψ (y.1, C.Θ y + e y)

theorem mv_eq {e : Rn v × F → Rn C.j} {y} (hy : y ∈ C.img (3 * C.r)) :
    C.mv e y = C.Ψ (y.1, C.Θ y + e y) := by
  rw [mv]; split_ifs with h
  · rw [h, add_zero]; exact (C.Ψ_pt hy).symm
  · rfl

theorem mv_fst (e : Rn v × F → Rn C.j) (y) : (C.mv e y).1 = y.1 := by
  rw [mv]; split_ifs <;> rfl

theorem pt_add (y : Rn v × F) (e : Rn C.j) : (y.1, C.Θ y + e) = C.pt y + (0, e) := by
  ext <;> simp [pt]

theorem add_mem_dom {z : Rn v × Rn C.j} {e : Rn C.j} {ρ ε : ℝ} (hz : z ∈ C.dom ρ) (he : ‖e‖ ≤ ε) :
    z + (0, e) ∈ C.dom (ρ + ε) := by
  refine ⟨by simpa using hz.1, ?_⟩
  rw [add_sub_right_comm]
  refine (norm_add_le _ _).trans (add_le_add hz.2 ?_)
  simpa [Prod.norm_def] using he

theorem slice {b : Rn v} {θ θ' : Rn C.j} (hb : ∃ k, b ∈ P k) {ρ : ℝ} (h : ‖(b, θ) - C.w0‖ ≤ ρ)
    (h' : ‖(b, θ') - C.w0‖ ≤ ρ) : ∃ k, segment ℝ (b, θ) (b, θ') ⊆ C.dk k ρ ∩ {z | z.1 = b} := by
  obtain ⟨k, hk⟩ := hb
  refine ⟨k, fun z hz => ?_⟩
  have h1 : z.1 = b := by
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
    simp [← add_smul, hst]
  refine ⟨⟨by rwa [h1], ?_⟩, h1⟩
  have := (convex_closedBall C.w0 ρ).segment_subset (x := (b, θ)) (y := (b, θ'))
    (by simpa [dist_eq_norm] using h) (by simpa [dist_eq_norm] using h') hz
  simpa [dist_eq_norm] using this

end Chart
end P4a
end OMA368
end

noncomputable section
open Set Metric Topology Filter
open scoped ContDiff
namespace OMA368

section P4b
variable {v q : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {P : Fin q → Set (Rn v)} {Y Bd : Set (Rn v × F)}

/-- contraction on a closed ball -/
theorem contr_ball {T : Type*} [NormedAddCommGroup T] [CompleteSpace T] {f : T → T} {c : T} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hm : MapsTo f (closedBall c ρ) (closedBall c ρ))
    (hl : ∀ x ∈ closedBall c ρ, ∀ y ∈ closedBall c ρ, ‖f x - f y‖ ≤ 1 / 2 * ‖x - y‖) :
    ∃ x ∈ closedBall c ρ, f x = x := by
  have hK : ContractingWith (1 / 2 : NNReal) (hm.restrict f _ _) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩
    have := hl x.1 x.2 y.1 y.2
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    simpa using this
  obtain ⟨y, hy, hf, -⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete hm hK
    (mem_closedBall_self hρ) (edist_ne_top _ _)
  exact ⟨y, hy, hf⟩

structure Small (C : Chart P Y Bd) (X : Set (Rn v × F)) (κ : ℝ) (e : Rn v × F → Rn C.j) : Prop where
  sup : ∀ y ∈ X, ‖e y‖ ≤ κ
  van : ∀ y ∈ X, y ∉ C.img (5 / 2 * C.r) → e y = 0
  lip : ∃ (n : ℕ) (S : Fin n → Set (Rn v × F)), (∀ i, IsClosed (S i)) ∧ X ⊆ ⋃ i, S i ∧
    ∀ i, ∀ y ∈ S i, ∀ y' ∈ S i, ‖e y - e y'‖ ≤ κ * ‖y - y'‖

theorem disp (C : Chart P Y Bd) (hP : ∀ k, IsCompact (P k)) {A X O : Set (Rn v × F)}
    (hA : IsCompact A) (hO : IsOpen O) (hAO : A ⊆ O) (hX : Y ∩ O ⊆ X) (hXY : X ⊆ Y) :
    ∃ κ > 0, ∃ ρ > 0, ∃ N1 N2 : Set (Rn v × F), IsOpen N2 ∧ A ⊆ N2 ∧
      (∀ y ∈ N2, ∀ y', ‖y - y'‖ < ρ → y' ∈ N1) ∧
      ∀ e, Small C X κ e → InjOn (C.mv e) (X ∩ N1) ∧
        ∃ O', IsOpen O' ∧ A ⊆ O' ∧ Y ∩ O' ⊆ C.mv e '' (X ∩ N2) := by
  obtain ⟨Λ, hΛ, hlip⟩ := C.lipΨ hP
  obtain ⟨ρ0, hρ0, hth⟩ := hA.exists_thickening_subset_open hO hAO
  have hr := C.hr
  obtain ⟨κ, hκ, hκ1, hκ2, hκ3⟩ : ∃ κ > 0, κ ≤ C.r / 10 ∧ Λ * κ ≤ 1 / 2 ∧ Λ * (2 * κ) < ρ0 / 8 := by
    refine ⟨min (C.r / 10) (min (1 / (2 * Λ)) (ρ0 / (32 * Λ))), by positivity, min_le_left _ _, ?_, ?_⟩
    · calc Λ * _ ≤ Λ * (1 / (2 * Λ)) := by gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
        _ = 1 / 2 := by field_simp
    · calc Λ * (2 * _) ≤ Λ * (2 * (ρ0 / (32 * Λ))) := by
            gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
        _ = ρ0 / 16 := by field_simp; norm_num
        _ < ρ0 / 8 := by linarith
  -- key estimate along slices
  have key : ∀ e, Small C X κ e → ∀ (b : Rn v) (θ θ' : Rn C.j), (∃ k, b ∈ P k) →
      ‖(b, θ) - C.w0‖ ≤ 3 * C.r → ‖(b, θ') - C.w0‖ ≤ 3 * C.r →
      (∀ z ∈ segment ℝ (b, θ) (b, θ'), C.Ψ z ∈ X) →
      ‖e (C.Ψ (b, θ')) - e (C.Ψ (b, θ))‖ ≤ 1 / 2 * ‖θ' - θ‖ := by
    intro e he b θ θ' hb h1 h2 hs
    obtain ⟨n, S, hS, hc, hL⟩ := he.lip
    obtain ⟨k, hk⟩ := C.slice hb h1 h2
    have hcΨ : ContinuousOn C.Ψ (segment ℝ (b, θ) (b, θ')) :=
      (C.smΨk k).continuousOn.mono (fun z hz => (hk hz).1)
    have hL2 : ∀ i, ∀ u ∈ C.Ψ ⁻¹' (S i) ∩ segment ℝ (b, θ) (b, θ'),
        ∀ w ∈ C.Ψ ⁻¹' (S i) ∩ segment ℝ (b, θ) (b, θ'),
        ‖e (C.Ψ u) - e (C.Ψ w)‖ ≤ 1 / 2 * ‖u - w‖ := by
      intro i u hu w hw
      calc _ ≤ κ * ‖C.Ψ u - C.Ψ w‖ := hL i _ hu.1 _ hw.1
        _ ≤ κ * (Λ * ‖u - w‖) := by gcongr; exact hlip k _ (hk hu.2).1 _ (hk hw.2).1
        _ = (Λ * κ) * ‖u - w‖ := by ring
        _ ≤ _ := by gcongr
    have hcl : ∀ i, IsClosed (C.Ψ ⁻¹' (S i) ∩ segment ℝ (b, θ) (b, θ')) := by
      intro i
      rw [inter_comm]
      have : IsClosed (segment ℝ (b, θ) (b, θ')) := by
        rw [← convexHull_pair]
        exact ((Set.toFinite _).isCompact_convexHull ℝ).isClosed
      exact hcΨ.preimage_isClosed_of_isClosed this (hS i)
    have hcov : segment ℝ (b, θ) (b, θ') ⊆ ⋃ i, C.Ψ ⁻¹' (S i) := by
      intro z hz
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hc (hs z hz))
      exact mem_iUnion.2 ⟨i, hi⟩
    have := segment_lip (φ := fun z => e (C.Ψ z)) (x := (b, θ)) (y := (b, θ')) (C := 1 / 2)
      (cont_cover (S := fun i => C.Ψ ⁻¹' (S i) ∩ segment ℝ (b, θ) (b, θ')) hcl
        (fun i => cont_of_lip (hL2 i)) (fun z hz => by
          obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hz)
          exact mem_iUnion.2 ⟨i, hi, hz⟩)) (fun i => C.Ψ ⁻¹' (S i)) hcl hcov hL2
    simpa [Prod.norm_def] using this
  refine ⟨κ, hκ, ρ0 / 4, by positivity, thickening (ρ0 / 2) A, thickening (ρ0 / 4) A,
    isOpen_thickening, self_subset_thickening (by positivity) _, ?_, ?_⟩
  · intro y hy y' hyy
    obtain ⟨a, ha, hd⟩ := mem_thickening_iff.1 hy
    refine mem_thickening_iff.2 ⟨a, ha, ?_⟩
    rw [← dist_eq_norm, dist_comm] at hyy
    linarith [dist_triangle y' y a]
  intro e he
  constructor
  · rintro y ⟨hy, hyN⟩ y' ⟨hy', hyN'⟩ hee
    -- wlog structure
    have hE : ∀ y ∈ X, ∀ y' ∈ X, C.mv e y = C.mv e y' → e y ≠ 0 → y ∈ C.img (27 / 10 * C.r) ∧
        y' ∈ C.img (27 / 10 * C.r) := by
      intro y hy y' hy' hee h0
      have h1 : y ∈ C.img (5 / 2 * C.r) := by by_contra hcon; exact h0 (he.van y hy hcon)
      refine ⟨C.img_mono (by linarith) h1, ?_⟩
      by_cases h2 : e y' = 0
      · have h3 : C.mv e y' = y' := by rw [Chart.mv, if_pos h2]
        rw [← h3, ← hee, C.mv_eq (C.img_mono (by linarith) h1), C.pt_add]
        exact ⟨_, C.dom_mono (by linarith) (C.add_mem_dom (C.pt_mem (by linarith) h1) (he.sup y hy)), rfl⟩
      · have h1 : y' ∈ C.img (5 / 2 * C.r) := by by_contra hcon; exact h2 (he.van y' hy' hcon)
        exact C.img_mono (by linarith) h1
    by_cases h00 : e y = 0 ∧ e y' = 0
    · simpa [Chart.mv, h00.1, h00.2] using hee
    have hU : y ∈ C.img (27 / 10 * C.r) ∧ y' ∈ C.img (27 / 10 * C.r) := by
      by_cases h0 : e y = 0
      · exact (hE y' hy' y hy hee.symm (fun h => h00 ⟨h0, h⟩)).symm
      · exact hE y hy y' hy' hee h0
    have h3 := C.img_mono (show 27 / 10 * C.r ≤ 3 * C.r by linarith) hU.1
    have h3' := C.img_mono (show 27 / 10 * C.r ≤ 3 * C.r by linarith) hU.2
    rw [C.mv_eq h3, C.mv_eq h3', C.pt_add, C.pt_add] at hee
    have hd := C.add_mem_dom (C.pt_mem (by linarith) hU.1) (he.sup y hy)
    have hd' := C.add_mem_dom (C.pt_mem (by linarith) hU.2) (he.sup y' hy')
    have h4 := congrArg C.pt hee
    rw [C.pt_Ψ (C.dom_mono (by linarith) hd), C.pt_Ψ (C.dom_mono (by linarith) hd')] at h4
    have hb : y.1 = y'.1 := by simpa [Chart.pt] using congrArg Prod.fst h4
    have ht : C.Θ y + e y = C.Θ y' + e y' := by simpa [Chart.pt] using congrArg Prod.snd h4
    have hdif : C.Θ y' - C.Θ y = e y - e y' := by
      rw [sub_eq_sub_iff_add_eq_add, ← ht, add_comm]
    have hp : C.pt y = (y.1, C.Θ y) := rfl
    have hp' : C.pt y' = (y.1, C.Θ y') := by rw [Chart.pt, hb]
    have hm := C.pt_mem le_rfl h3
    have hm' := C.pt_mem le_rfl h3'
    have hseg : ∀ z ∈ segment ℝ (y.1, C.Θ y) (y.1, C.Θ y'), C.Ψ z ∈ X := by
      intro z hz
      obtain ⟨k, hk⟩ := C.slice hm.1 hm.2 (hp' ▸ hm'.2)
      have hzk := (hk hz).1
      refine hX ⟨C.Ψ_mem (C.dk_sub k _ hzk), hth ?_⟩
      obtain ⟨a, ha, hda⟩ := mem_thickening_iff.1 hyN
      refine mem_thickening_iff.2 ⟨a, ha, ?_⟩
      have h5 : ‖C.Ψ z - C.Ψ (C.pt y)‖ ≤ Λ * ‖z - C.pt y‖ :=
        hlip k _ hzk _ (hk (left_mem_segment ℝ _ _)).1
      have h6 : ‖z - C.pt y‖ ≤ 2 * κ := by
        have h7 : ‖z - (y.1, C.Θ y)‖ ≤ ‖(y.1, C.Θ y') - (y.1, C.Θ y)‖ := by
          obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
          have : s • (y.1, C.Θ y) + t • (y.1, C.Θ y') - (y.1, C.Θ y) =
              t • ((y.1, C.Θ y') - (y.1, C.Θ y)) := by
            have : s = 1 - t := by linarith
            rw [this]; module
          rw [this, norm_smul, Real.norm_of_nonneg ht]
          exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
        refine h7.trans ?_
        have : ‖((y.1, C.Θ y') : Rn v × Rn C.j) - (y.1, C.Θ y)‖ = ‖C.Θ y' - C.Θ y‖ := by
          simp [Prod.norm_def]
        rw [this, hdif]
        linarith [norm_sub_le (e y) (e y'), he.sup y hy, he.sup y' hy']
      rw [C.Ψ_pt h3, ← dist_eq_norm] at h5
      have : Λ * ‖z - C.pt y‖ ≤ Λ * (2 * κ) := by gcongr
      linarith [dist_triangle (C.Ψ z) y a]
    have h8 := key e he y.1 (C.Θ y) (C.Θ y') hm.1 hm.2 (hp' ▸ hm'.2) hseg
    rw [← hp, ← hp', C.Ψ_pt h3, C.Ψ_pt h3', norm_sub_rev, ← hdif] at h8
    have h9 : C.Θ y' - C.Θ y = 0 := norm_eq_zero.1 (le_antisymm (by linarith [norm_nonneg (C.Θ y' - C.Θ y)]) (norm_nonneg _))
    rw [← C.Ψ_pt h3, ← C.Ψ_pt h3', hp', hp, sub_eq_zero.1 h9]
  · refine ⟨thickening (ρ0 / 8) A, isOpen_thickening, self_subset_thickening (by positivity) _, ?_⟩
    rintro y ⟨hy, hyN⟩
    obtain ⟨a, ha, hda⟩ := mem_thickening_iff.1 hyN
    by_cases hU : y ∈ C.img (28 / 10 * C.r)
    · have h3 := C.img_mono (show 28 / 10 * C.r ≤ 3 * C.r by linarith) hU
      have hm := C.pt_mem (by linarith) hU
      have hB : ∀ θ ∈ closedBall (C.Θ y) κ, (y.1, θ) ∈ C.dom (3 * C.r) ∧
          C.Ψ (y.1, θ) ∈ X ∩ thickening (ρ0 / 4) A := by
        intro θ hθ
        rw [mem_closedBall, dist_eq_norm] at hθ
        have h1 : (y.1, θ) = C.pt y + (0, θ - C.Θ y) := by rw [← C.pt_add]; simp
        have h2 : (y.1, θ) ∈ C.dom (3 * C.r) := by
          rw [h1]; exact C.dom_mono (by linarith) (C.add_mem_dom hm hθ)
        have h4 : C.Ψ (y.1, θ) ∈ thickening (ρ0 / 4) A := by
          refine mem_thickening_iff.2 ⟨a, ha, ?_⟩
          obtain ⟨k, hk⟩ := hm.1
          have h5 : ‖C.Ψ (y.1, θ) - C.Ψ (C.pt y)‖ ≤ Λ * ‖(y.1, θ) - C.pt y‖ :=
            hlip k (y.1, θ) ⟨hk, h2.2⟩ (C.pt y) ⟨hk, hm.2.trans (by linarith)⟩
          have h6 : ‖(y.1, θ) - C.pt y‖ ≤ κ := by rw [h1]; simpa [Prod.norm_def] using hθ
          rw [C.Ψ_pt h3, ← dist_eq_norm] at h5
          have : Λ * ‖(y.1, θ) - C.pt y‖ ≤ Λ * κ := by gcongr
          have : Λ * (2 * κ) = 2 * (Λ * κ) := by ring
          have : 0 < Λ * κ := by positivity
          linarith [dist_triangle (C.Ψ (y.1, θ)) y a]
        exact ⟨h2, hX ⟨C.Ψ_mem h2, hth (thickening_mono (by linarith) _ h4)⟩, h4⟩
      obtain ⟨θ, hθ, hf⟩ := contr_ball (f := fun θ => C.Θ y - e (C.Ψ (y.1, θ))) (c := C.Θ y) hκ.le
        (by
          intro θ hθ
          rw [mem_closedBall, dist_eq_norm]
          simpa using he.sup _ (hB θ hθ).2.1) (by
          intro θ hθ θ' hθ'
          have := key e he y.1 θ θ' hm.1 (hB θ hθ).1.2 (hB θ' hθ').1.2 (by
            intro z hz
            obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
            have : s • (y.1, θ) + t • (y.1, θ') = (y.1, s • θ + t • θ') := by
              ext i
              · simp [← add_mul, hst]
              · simp
            rw [this]
            exact (hB _ ((convex_closedBall _ _) hθ hθ' hs ht hst)).2.1)
          rw [norm_sub_rev θ θ', sub_sub_sub_cancel_left]
          exact this)
      have h5 := hB θ hθ
      refine ⟨C.Ψ (y.1, θ), h5.2, ?_⟩
      rw [C.mv_eq ⟨_, h5.1, rfl⟩]
      have h6 : C.Θ (C.Ψ (y.1, θ)) = θ := congrArg Prod.snd (C.pt_Ψ h5.1)
      have h7 : θ + e (C.Ψ (y.1, θ)) = C.Θ y := (sub_eq_iff_eq_add.1 hf).symm
      rw [h6, h7]
      exact C.Ψ_pt h3
    · have h1 : y ∈ X := hX ⟨hy, hth (thickening_mono (by linarith) _ hyN)⟩
      refine ⟨y, ⟨h1, thickening_mono (by linarith) _ hyN⟩, ?_⟩
      rw [Chart.mv, if_pos (he.van y h1 (fun h => hU (C.img_mono (by linarith) h)))]

end P4b
end OMA368
end

noncomputable section
open Set Metric Topology Filter
open scoped ContDiff
namespace OMA368

section P4c

theorem lin_LL {w : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {c : Fin w → V}
    {σ : Finset (Fin w)} (h : InjOn (lin c) (Dl σ)) : LL (lin c) (Dl σ) := by
  classical
  let W : Submodule ℝ (Rn w) :=
    { carrier := {v | ∑ i, v i = 0 ∧ ∀ i ∉ σ, v i = 0}
      add_mem' := fun {a b} ha hb => ⟨by simp [Finset.sum_add_distrib, ha.1, hb.1],
        fun i hi => by simp [ha.2 i hi, hb.2 i hi]⟩
      zero_mem' := ⟨by simp, fun _ _ => rfl⟩
      smul_mem' := fun s a ha => ⟨by simp [← Finset.mul_sum, ha.1], fun i hi => by simp [ha.2 i hi]⟩ }
  have hker : LinearMap.ker ((lin c).domRestrict W) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨u, hu1, hu2⟩ h0
    have h0' : lin c u = 0 := h0
    rcases σ.eq_empty_or_nonempty with rfl | hne
    · ext i; exact hu2 i (by simp)
    have hn : (0:ℝ) < σ.card := by exact_mod_cast hne.card_pos
    set s : ℝ := 1 / (σ.card * (1 + ‖u‖)) with hs
    have hs0 : 0 < s := by positivity
    set β : Rn w := fun i => if i ∈ σ then 1 / (σ.card : ℝ) else 0 with hβ
    have hβm : β ∈ Dl σ := by
      refine ⟨fun i => by simp only [hβ]; split_ifs <;> positivity, ?_, fun i hi => by simp [hβ, hi]⟩
      simp [hβ, Finset.sum_ite_mem]; field_simp
    have h1 : β + s • u ∈ Dl σ := by
      refine ⟨fun i => ?_, ?_, fun i hi => by simp [hβ, hi, hu2 i hi]⟩
      · by_cases hi : i ∈ σ
        · have h2 : |u i| ≤ ‖u‖ := norm_le_pi_norm u i
          have h3 : s * |u i| ≤ 1 / σ.card := by
            rw [hs, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hn]
            nlinarith [abs_nonneg (u i)]
          have h4 := neg_abs_le (u i)
          simp only [hβ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, if_pos hi]
          nlinarith
        · simp [hβ, hi, hu2 i hi]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hβm.2.1, hu1]; simp
    have h2 := h h1 hβm (by rw [map_add, map_smul, h0', smul_zero, add_zero])
    have h3 : s • u = 0 := by simpa using h2
    have h4 : u = 0 := (smul_eq_zero.1 h3).resolve_left hs0.ne'
    exact Subtype.ext h4
  obtain ⟨K, hK, hA⟩ := LinearMap.exists_antilipschitzWith _ hker
  refine LL.of_leftInv (C := K) (fun x hx y hy => ?_)
  have hxy : x - y ∈ W := ⟨by simp [hx.2.1, hy.2.1], fun i hi => by simp [hx.2.2 i hi, hy.2.2 i hi]⟩
  have := hA.le_mul_dist ⟨x - y, hxy⟩ 0
  rw [dist_zero_right, map_zero, dist_zero_right] at this
  calc ‖x - y‖ ≤ K * ‖lin c (x - y)‖ := this
    _ = _ := by rw [map_sub]

theorem lin_comp {w : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (b : V →ₗ[ℝ] W) (c : Fin w → V) (t : Rn w) :
    b (lin c t) = lin (fun i => b (c i)) t := by
  simp [lin_apply, map_sum]

theorem lin_congr {w : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {c c' : Fin w → V}
    {σ : Finset (Fin w)} (h : ∀ i ∈ σ, c i = c' i) {t : Rn w} (ht : t ∈ Dl σ) :
    lin c t = lin c' t := by
  rw [lin_apply, lin_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hi : i ∈ σ
  · rw [h i hi]
  · simp [ht.2.2 i hi]

theorem contDiff_lin {w : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (c : Fin w → V) :
    ContDiff ℝ ∞ (lin c) := by
  have : (fun t => lin c t) = fun t : Rn w => ∑ i, t i • c i := funext (fun t => lin_apply c t)
  change ContDiff ℝ ∞ (fun t => lin c t)
  rw [this]; fun_prop

theorem KU {Bs G : Type*} [NormedAddCommGroup Bs] [NormedSpace ℝ Bs] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] [FiniteDimensional ℝ Bs] {w : ℕ} (σ : Finset (Fin w))
    {S : Set Bs} (hS : IsCompact S)
    {f : Bs → Rn w → G} (hf : Sm (fun p : Bs × Rn w => f p.1 p.2) (S ×ˢ Dl σ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, 0 < m ∧ ∀ b ∈ S, ∀ x ∈ Dl σ, ‖KI m (f b) x - f b x‖ ≤ ε ∧
      ∀ x' ∈ Dl σ, ‖x - x'‖ ≤ 1 / m →
        ‖(KI m (f b) x - f b x) - (KI m (f b) x' - f b x')‖ ≤ ε * ‖x - x'‖ := by
  have hK := hS.prod (isCompact_Dl σ)
  obtain ⟨A, hA, hl⟩ := hf.lip hK
  obtain ⟨φ, hφ, he⟩ := hf
  have hw : (0:ℝ) < 2 * w * w + 1 := by positivity
  obtain ⟨δ, hδ, hu⟩ := ud_of_contDiff hφ hK (div_pos hε hw)
  have h1 : ∀ᶠ m : ℕ in atTop, (2:ℝ) / m < δ :=
    (tendsto_const_div_atTop_nhds_zero_nat 2).eventually (gt_mem_nhds hδ)
  have h2 : ∀ᶠ m : ℕ in atTop, A / m < ε :=
    (tendsto_const_div_atTop_nhds_zero_nat A).eventually (gt_mem_nhds hε)
  filter_upwards [h1, h2, eventually_gt_atTop 0] with m h1 h2 hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  refine ⟨hm, fun b hb x hx => ⟨?_, fun x' hx' hxx => ?_⟩⟩
  · refine KI_sup hm _ hx _ (fun y hy hyx => ?_)
    refine (hl (b, y) ⟨hb, hy⟩ (b, x) ⟨hb, hx⟩).trans ?_
    have : ‖((b, y) : Bs × Rn w) - (b, x)‖ = ‖y - x‖ := by simp [Prod.norm_def]
    rw [this]
    calc A * ‖y - x‖ ≤ A * (1 / m) := by gcongr
      _ = A / m := by ring
      _ ≤ ε := h2.le
  · have := KI_close hm (f b) hx hx' hxx
      ((fderiv ℝ φ (b, x)).comp (ContinuousLinearMap.inr ℝ Bs (Rn w))) (div_pos hε hw).le (by
        intro y hy y' hy' h3 h4
        have e1 : φ (b, y) = f b y := (he (show (b, y) ∈ S ×ˢ Dl σ from ⟨hb, hy⟩)).symm
        have e2 : φ (b, y') = f b y' := (he (show (b, y') ∈ S ×ˢ Dl σ from ⟨hb, hy'⟩)).symm
        have h5 : ∀ y : Rn w, ‖y - x‖ ≤ 2 / m → (b, y) ∈ ball (b, x) δ := by
          intro y h
          rw [mem_ball, dist_eq_norm]
          have : ‖((b, y) : Bs × Rn w) - (b, x)‖ = ‖y - x‖ := by simp [Prod.norm_def]
          rw [this]; exact h.trans_lt h1
        have := hu (b, x) ⟨hb, hx⟩ (b, y) (h5 y h3) (b, y') (h5 y' h4)
        rw [e1, e2] at this
        simpa [Prod.norm_def] using this)
    refine this.trans (le_of_eq ?_)
    field_simp

theorem pert {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {φ : V → G} (hφ : ContDiff ℝ ∞ φ) {S : Set V} (hS : IsCompact S) :
    ∃ A > 0, ∀ ε > 0, ∃ δ > 0, ∀ z ∈ S, ∀ z' ∈ S, ‖z - z'‖ < δ → ∀ e e', ‖e‖ < δ → ‖e'‖ < δ →
      ‖(φ (z + e) - φ z) - (φ (z' + e') - φ z')‖ ≤ ε * ‖z - z'‖ + A * ‖e - e'‖ := by
  have hc : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|B| + 1, by positivity, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hu⟩ := ud_of_contDiff hφ hS (lt_min (half_pos hε) one_pos)
  refine ⟨δ / 2, half_pos hδ, fun z hz z' hz' hzz e e' he he' => ?_⟩
  set D := fderiv ℝ φ z
  have hb : ∀ u : V, ‖u‖ < δ → z + u ∈ ball z δ := fun u hu => by simpa [dist_eq_norm] using hu
  have h1 := hu z hz (z + e) (hb e (by linarith)) (z' + e') (by
    have := hb (z' - z + e') (by
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_sub_rev]; linarith)
    convert this using 1; abel)
  have h2 := hu z hz z (by simpa using hδ) z' (by
    have := hb (z' - z) (by rw [norm_sub_rev]; linarith)
    simpa using this)
  have hD : ‖D (e - e')‖ ≤ |B| * ‖e - e'‖ :=
    (D.le_opNorm _).trans (by gcongr; exact (hB z hz).trans (le_abs_self B))
  have e1 : (φ (z + e) - φ z) - (φ (z' + e') - φ z') =
      (φ (z + e) - φ (z' + e') - D (z + e - (z' + e'))) - (φ z - φ z' - D (z - z')) + D (e - e') := by
    have : D (z + e - (z' + e')) = D (z - z') + D (e - e') := by rw [← map_add]; congr 1; abel
    rw [this]; abel
  have h3 : ‖z + e - (z' + e')‖ ≤ ‖z - z'‖ + ‖e - e'‖ := by
    refine le_trans (le_of_eq ?_) (norm_add_le _ _); congr 1; abel
  have hm0 : 0 < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
  have hm1 : min (ε / 2) 1 ≤ ε / 2 := min_le_left _ _
  have hm2 : min (ε / 2) 1 ≤ 1 := min_le_right _ _
  rw [e1]
  calc _ ≤ min (ε / 2) 1 * (‖z - z'‖ + ‖e - e'‖) + min (ε / 2) 1 * ‖z - z'‖ + |B| * ‖e - e'‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ h2)) hD)
        exact h1.trans (by gcongr)
    _ ≤ _ := by nlinarith [norm_nonneg (z - z'), norm_nonneg (e - e')]

theorem bump {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (c : V)
    {ρ ρ' : ℝ} (h0 : 0 < ρ) (h : ρ < ρ') : ∃ χ : V → ℝ, ContDiff ℝ ∞ χ ∧ (∀ z, ‖z - c‖ ≤ ρ → χ z = 1) ∧
      (∀ z, ρ' ≤ ‖z - c‖ → χ z = 0) ∧ ∀ z, 0 ≤ χ z ∧ χ z ≤ 1 := by
  let f : ContDiffBump c := ⟨ρ, ρ', h0, h⟩
  refine ⟨f, f.contDiff, fun z hz => f.one_of_mem_closedBall (by simpa [dist_eq_norm] using hz),
    fun z hz => f.zero_of_le_dist (by simpa [dist_eq_norm] using hz), fun z => ⟨f.nonneg, f.le_one⟩⟩

variable {v q : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {P : Fin q → Set (Rn v)} {Y Bd : Set (Rn v × F)}

open Classical in
def Chart.mvv (C : Chart P Y Bd) (y : Rn v × F) (e : Rn C.j) : Rn v × F :=
  if e = 0 then y else C.Ψ (y.1, C.Θ y + e)

theorem Chart.mv_mvv (C : Chart P Y Bd) (e y) : C.mv e y = C.mvv y (e y) := rfl

/-- cut-off of Θ -/
structure Cut (C : Chart P Y Bd) where
  χ : Rn v × Rn C.j → ℝ
  χ2 : Rn v × Rn C.j → ℝ
  c1 : ContDiff ℝ ∞ χ
  c2 : ContDiff ℝ ∞ χ2
  one1 : ∀ z, ‖z - C.w0‖ ≤ 2 * C.r → χ z = 1
  zero1 : ∀ z, 5 / 2 * C.r ≤ ‖z - C.w0‖ → χ z = 0
  bd1 : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1
  one2 : ∀ z, ‖z - C.w0‖ ≤ 5 / 2 * C.r → χ2 z = 1
  zero2 : ∀ z, 29 / 10 * C.r ≤ ‖z - C.w0‖ → χ2 z = 0

theorem Cut.exists (C : Chart P Y Bd) : Nonempty (Cut C) := by
  have hr := C.hr
  obtain ⟨a, a1, a2, a3, a4⟩ := bump C.w0 (show 0 < 2 * C.r by positivity)
    (show 2 * C.r < 5 / 2 * C.r by linarith)
  obtain ⟨b, b1, b2, b3, b4⟩ := bump C.w0 (show 0 < 5 / 2 * C.r by positivity)
    (show 5 / 2 * C.r < 29 / 10 * C.r by linarith)
  exact ⟨⟨a, b, a1, b1, a2, a3, a4, b2, b3⟩⟩

namespace Cut
variable {C : Chart P Y Bd} (D : Cut C)

def X (y : Rn v × F) : ℝ := C.push D.χ y
def T (y : Rn v × F) : Rn C.j := C.push (fun z => D.χ2 z • z.2) y

theorem X_sm (hP : ∀ k, IsCompact (P k)) (hY : IsCompact Y) (k) : Sm D.X {y | y ∈ Y ∧ y.1 ∈ P k} :=
  C.push_sm hP hY D.c1 (ρ := 5 / 2 * C.r) (by linarith [C.hr]) D.zero1 k

theorem T_sm (hP : ∀ k, IsCompact (P k)) (hY : IsCompact Y) (k) : Sm D.T {y | y ∈ Y ∧ y.1 ∈ P k} :=
  C.push_sm hP hY (D.c2.smul contDiff_snd) (ρ := 29 / 10 * C.r) (by linarith [C.hr])
    (fun z hz => by simp [D.zero2 z hz]) k

theorem X_zero {y} (h : y ∉ C.img (5 / 2 * C.r)) : D.X y = 0 := by
  rw [X, Chart.push]; split_ifs with h1
  · refine D.zero1 _ ?_
    by_contra hcon
    exact h (C.mem_img h1 (not_le.1 hcon).le)
  · rfl

theorem X_one {y} (h : y ∈ C.img (2 * C.r)) : D.X y = 1 := by
  have hr := C.hr
  rw [X, Chart.push, if_pos (C.img_mono (by linarith) h)]
  exact D.one1 _ (C.pt_mem (by linarith) h).2

theorem X_bd (y) : |D.X y| ≤ 1 := by
  rw [X, Chart.push]; split_ifs with h1
  · rw [abs_of_nonneg (D.bd1 _).1]; exact (D.bd1 _).2
  · simp

theorem T_eq {y} (h : y ∈ C.img (5 / 2 * C.r)) : D.T y = C.Θ y := by
  have hr := C.hr
  rw [T, Chart.push, if_pos (C.img_mono (by linarith) h), D.one2 _ (C.pt_mem (by linarith) h).2,
    one_smul]; rfl

theorem mvv_formula {k} {φ : Rn v × Rn C.j → F} (hφ : EqOn C.Φ φ (C.dk k (3 * C.r))) {y}
    (hyk : y.1 ∈ P k) {e : Rn C.j} (he : e ≠ 0 → y ∈ C.img (5 / 2 * C.r)) (hs : ‖e‖ ≤ C.r / 10) :
    C.mvv y e = (y.1, y.2 + (φ ((y.1, D.T y) + (0, e)) - φ (y.1, D.T y))) := by
  have hr := C.hr
  by_cases h0 : e = 0
  · simp [Chart.mvv, h0]
  · have h := he h0
    have h3 := C.img_mono (show 5 / 2 * C.r ≤ 3 * C.r by linarith) h
    have h1 := C.pt_mem (by linarith) h
    have h2 : ((y.1, D.T y) : Rn v × Rn C.j) = C.pt y := by rw [D.T_eq h]; rfl
    rw [Chart.mvv, if_neg h0, C.pt_add, h2, ← hφ (show C.pt y ∈ C.dk k (3 * C.r) from
      ⟨hyk, h1.2.trans (by linarith)⟩), ← hφ (show C.pt y + (0, e) ∈ C.dk k (3 * C.r) from
      ⟨by simpa [Chart.pt] using hyk, (C.add_mem_dom h1 hs).2.trans (by linarith)⟩)]
    have h4 : C.Φ (C.pt y) = y.2 := congrArg Prod.snd (C.Ψ_pt h3)
    rw [h4, Chart.Ψ]
    ext <;> simp [Chart.pt]

theorem mvv_sm (hP : ∀ k, IsCompact (P k)) (hY : IsCompact Y) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {S : Set V} {G : V → Rn v × F} {η : V → Rn C.j} (hG : Sm G S) (hη : Sm η S)
    (hGY : MapsTo G S Y) {k} (hk : ∀ t ∈ S, (G t).1 ∈ P k)
    (h0 : ∀ t ∈ S, η t ≠ 0 → G t ∈ C.img (5 / 2 * C.r)) (hs : ∀ t ∈ S, ‖η t‖ ≤ C.r / 10) :
    Sm (fun t => C.mvv (G t) (η t)) S := by
  obtain ⟨D⟩ := Cut.exists C
  obtain ⟨φ, hφ, he⟩ := C.smΦ k
  have hT : Sm (fun t => D.T (G t)) S := (D.T_sm hP hY k).comp hG (fun t ht => ⟨hGY ht, hk t ht⟩)
  have h1 : Sm (fun t => (((G t).1, D.T (G t)) : Rn v × Rn C.j)) S := hG.fst.prodMk hT
  have h2 : Sm (fun t => ((0, η t) : Rn v × Rn C.j)) S := (ContDiff.sm contDiff_const S).prodMk hη
  have h3 : Sm (fun t => φ (((G t).1, D.T (G t)) + (0, η t))) S :=
    (ContDiff.sm hφ univ).comp (h1.add h2) (mapsTo_univ _ _)
  have h4 : Sm (fun t => φ ((G t).1, D.T (G t))) S :=
    (ContDiff.sm hφ univ).comp h1 (mapsTo_univ _ _)
  exact (hG.fst.prodMk (hG.snd.add (h3.sub h4))).congr
    (fun t ht => D.mvv_formula he (hk t ht) (h0 t ht) (hs t ht))

theorem mvv_LL (hP : ∀ k, IsCompact (P k)) (hY : IsCompact Y) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {S : Set V} (hS : IsCompact S) {G : V → Rn v × F}
    (hG : Sm G S) (hL : LL G S) (hGY : MapsTo G S Y) {k} (hk : ∀ t ∈ S, (G t).1 ∈ P k) :
    ∃ c > 0, ∃ κ > 0, ∀ η : V → Rn C.j, (∀ t ∈ S, η t ≠ 0 → G t ∈ C.img (5 / 2 * C.r)) →
      (∀ t ∈ S, ‖η t‖ ≤ κ) → ∀ x ∈ S, ∀ x' ∈ S, ‖x - x'‖ ≤ κ → ‖η x - η x'‖ ≤ κ * ‖x - x'‖ →
      c * ‖x - x'‖ ≤ ‖C.mvv (G x) (η x) - C.mvv (G x') (η x')‖ := by
  have hr := C.hr
  obtain ⟨D⟩ := Cut.exists C
  obtain ⟨φ, hφ, he⟩ := C.smΦ k
  have hT : Sm (fun t => D.T (G t)) S := (D.T_sm hP hY k).comp hG (fun t ht => ⟨hGY ht, hk t ht⟩)
  have h1 : Sm (fun t => (((G t).1, D.T (G t)) : Rn v × Rn C.j)) S := hG.fst.prodMk hT
  obtain ⟨A, hA, hAl⟩ := h1.lip hS
  obtain ⟨c, hc, hcl⟩ := hL
  obtain ⟨B, hB, hp⟩ := pert hφ (hS.image_of_continuousOn h1.continuousOn)
  obtain ⟨δ, hδ, hd⟩ := hp (c / (4 * A)) (by positivity)
  refine ⟨c / 2, by positivity, min (C.r / 10) (min (δ / 2) (min (δ / (2 * A)) (c / (4 * B)))),
    by positivity, fun η h0 hs x hx x' hx' hxx hηη => ?_⟩
  have k1 : ∀ t ∈ S, ‖η t‖ ≤ C.r / 10 := fun t ht => (hs t ht).trans (min_le_left _ _)
  have k2 : ∀ t ∈ S, ‖η t‖ < δ := fun t ht =>
    ((hs t ht).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (by linarith)
  have k3 : ‖x - x'‖ ≤ δ / (2 * A) :=
    hxx.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have k4 : ‖η x - η x'‖ ≤ c / (4 * B) * ‖x - x'‖ := hηη.trans (by
    gcongr
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  rw [D.mvv_formula he (hk x hx) (h0 x hx) (k1 x hx), D.mvv_formula he (hk x' hx') (h0 x' hx') (k1 x' hx')]
  set z := (((G x).1, D.T (G x)) : Rn v × Rn C.j)
  set z' := (((G x').1, D.T (G x')) : Rn v × Rn C.j)
  have h5 : ‖z - z'‖ ≤ A * ‖x - x'‖ := hAl x hx x' hx'
  have hn : ∀ e : Rn C.j, ‖((0, e) : Rn v × Rn C.j)‖ = ‖e‖ := fun e => by simp [Prod.norm_def]
  have h6 := hd z ⟨x, hx, rfl⟩ z' ⟨x', hx', rfl⟩ (by
    refine h5.trans_lt ?_
    calc A * ‖x - x'‖ ≤ A * (δ / (2 * A)) := by gcongr
      _ = δ / 2 := by field_simp
      _ < δ := by linarith) (0, η x) (0, η x') (by rw [hn]; exact k2 x hx) (by rw [hn]; exact k2 x' hx')
  have h7 : ((0, η x) : Rn v × Rn C.j) - (0, η x') = (0, η x - η x') := by simp
  rw [h7, hn] at h6
  set d := φ (z + (0, η x)) - φ z
  set d' := φ (z' + (0, η x')) - φ z'
  have h8 : ‖d - d'‖ ≤ c / 2 * ‖x - x'‖ := by
    refine h6.trans ?_
    calc _ ≤ c / (4 * A) * (A * ‖x - x'‖) + B * (c / (4 * B) * ‖x - x'‖) := by gcongr
      _ = _ := by field_simp; ring
  have h9 : ((G x).1, (G x).2 + d) - ((G x').1, (G x').2 + d') = (G x - G x') + (0, d - d') := by
    ext <;> simp; abel
  rw [h9]
  have h10 : ‖((0, d - d') : Rn v × F)‖ = ‖d - d'‖ := by simp [Prod.norm_def]
  have h11 := norm_sub_le ((G x - G x') + (0, d - d')) ((0, d - d') : Rn v × F)
  rw [add_sub_cancel_right, h10] at h11
  have := hcl x hx x' hx'
  linarith

end Cut
end P4c
end OMA368
end

noncomputable section
open Set Metric Topology Filter
open scoped ContDiff
namespace OMA368

section P4d
variable {v q : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

structure DecOK (Bd : Set (Rn v × F)) (Dec : ∀ w : ℕ, Finset (Fin w) → (Rn w → Rn v × F) → Prop) :
    Prop where
  sub : ∀ {w w' : ℕ} {σ : Finset (Fin w)} {σ' : Finset (Fin w')} {g : Rn w → Rn v × F}
    {g' : Rn w' → Rn v × F} {c : Fin w' → Rn w}, Dec w σ g → MapsTo (lin c) (Dl σ') (Dl σ) →
    (∀ t ∈ Dl σ', g' t = g (lin c t)) → Dec w' σ' g'
  triv : ∀ {w : ℕ} {σ : Finset (Fin w)} {g : Rn w → Rn v × F}, (∀ t ∈ Dl σ, g t ∉ Bd) → Dec w σ g

structure Adm (P : Fin q → Set (Rn v)) (Dec : ∀ w : ℕ, Finset (Fin w) → (Rn w → Rn v × F) → Prop)
    {w : ℕ} (σ : Finset (Fin w)) (g : Rn w → Rn v × F) : Prop where
  base : ∃ (b : Fin w → Rn v) (k : Fin q), ∀ t ∈ Dl σ, (g t).1 = lin b t ∧ lin b t ∈ P k
  sm : Sm g (Dl σ)
  ll : LL g (Dl σ)
  dec : Dec w σ g

variable {P : Fin q → Set (Rn v)} {Y Bd : Set (Rn v × F)}
variable {Dec : ∀ w : ℕ, Finset (Fin w) → (Rn w → Rn v × F) → Prop}

theorem Adm.sub (hD : DecOK Bd Dec) {w w' : ℕ} {σ : Finset (Fin w)} {σ' : Finset (Fin w')}
    {g : Rn w → Rn v × F} {g' : Rn w' → Rn v × F} {c : Fin w' → Rn w} (h : Adm P Dec σ g)
    (hm : MapsTo (lin c) (Dl σ') (Dl σ)) (hi : InjOn (lin c) (Dl σ'))
    (he : ∀ t ∈ Dl σ', g' t = g (lin c t)) : Adm P Dec σ' g' := by
  obtain ⟨b, k, hb⟩ := h.base
  refine ⟨⟨fun i => lin b (c i), k, fun t ht => ?_⟩, ?_, ?_, hD.sub h.dec hm he⟩
  · rw [he t ht, ← lin_comp]; exact hb _ (hm ht)
  · exact (h.sm.comp (ContDiff.sm (contDiff_lin c) _) hm).congr he
  · exact (h.ll.comp (lin_LL hi) hm).congr he

structure St0 (P : Fin q → Set (Rn v)) (Y : Set (Rn v × F))
    (Dec : ∀ w : ℕ, Finset (Fin w) → (Rn w → Rn v × F) → Prop)
    {w : ℕ} (L : Cx (Fin w)) (g : Rn w → Rn v × F) (A : Set (Rn v × F)) : Prop where
  inj : InjOn g L.real
  maps : MapsTo g L.real Y
  adm : ∀ σ ∈ L.faces, Adm P Dec σ g
  cov : ∃ O, IsOpen O ∧ A ⊆ O ∧ Y ∩ O ⊆ g '' L.real

theorem cont_real {w : ℕ} {L : Cx (Fin w)} {Z : Type*} [TopologicalSpace Z] {g : Rn w → Z}
    (h : ∀ σ ∈ L.faces, ContinuousOn g (Dl σ)) : ContinuousOn g L.real :=
  cont_cover (ι := L.faces) (S := fun σ => Dl σ.1) (fun σ => (isCompact_Dl _).isClosed)
    (fun σ => h σ.1 σ.2) (fun t ht => by
      obtain ⟨σ, hσ, h⟩ := ht; exact mem_iUnion.2 ⟨⟨σ, hσ⟩, h⟩)

theorem mem_real {w : ℕ} {L : Cx (Fin w)} {σ : Finset (Fin w)} (h : σ ∈ L.faces) {t : Rn w}
    (ht : t ∈ Dl σ) : t ∈ L.real := ⟨σ, h, ht⟩

theorem lin_prod {w : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (a : Fin w → V) (b : Fin w → W) (t : Rn w) :
    lin (fun i => (a i, b i)) t = (lin a t, lin b t) := by
  simp only [lin_apply]
  ext
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum]

variable [FiniteDimensional ℝ F]

theorem mvv_near (C : Chart P Y Bd) (hP : ∀ k, IsCompact (P k)) : ∃ Λ > 0, ∀ y (e : Rn C.j),
    (e ≠ 0 → y ∈ C.img (5 / 2 * C.r)) → ‖e‖ ≤ C.r / 10 → ‖C.mvv y e - y‖ ≤ Λ * ‖e‖ := by
  have hr := C.hr
  obtain ⟨Λ, hΛ, hl⟩ := C.lipΨ hP
  refine ⟨Λ, hΛ, fun y e he hs => ?_⟩
  by_cases h0 : e = 0
  · simp [Chart.mvv, h0]
  · have h := he h0
    have h1 := C.pt_mem (by linarith) h
    obtain ⟨k, hk⟩ := h1.1
    rw [Chart.mvv, if_neg h0, C.pt_add]
    conv_lhs => rw [← C.Ψ_pt (C.img_mono (show 5 / 2 * C.r ≤ 3 * C.r by linarith) h)]
    rw [C.pt_Ψ (C.dom_mono (by linarith) h1)]
    refine (hl k _ ⟨by simpa using hk, (C.add_mem_dom h1 hs).2.trans (by linarith)⟩ _
      ⟨hk, h1.2.trans (by linarith)⟩).trans (le_of_eq ?_)
    simp [Prod.norm_def]

/-- the displacement -/
def eta (C : Chart P Y Bd) (D : Cut C) {w : ℕ} (g : Rn w → Rn v × F) (m : ℕ) (x : Rn w) : Rn C.j :=
  D.X (g x) • (KI m (fun x => D.T (g x)) x - D.T (g x))

theorem eta_small (C : Chart P Y Bd) (D : Cut C) (hP : ∀ k, IsCompact (P k)) (hY : IsCompact Y)
    {w : ℕ} {g : Rn w → Rn v × F} {σ : Finset (Fin w)} (hg : Sm g (Dl σ)) (hm : MapsTo g (Dl σ) Y) {k}
    (hk : ∀ t ∈ Dl σ, (g t).1 ∈ P k) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ x ∈ Dl σ,
      ‖eta C D g m x‖ ≤ ε ∧ ∀ x' ∈ Dl σ, ‖x - x'‖ ≤ 1 / m →
        ‖eta C D g m x - eta C D g m x'‖ ≤ ε * ‖x - x'‖ := by
  have hX : Sm (fun t => D.X (g t)) (Dl σ) := (D.X_sm hP hY k).comp hg (fun t ht => ⟨hm ht, hk t ht⟩)
  have hT : Sm (fun t => D.T (g t)) (Dl σ) := (D.T_sm hP hY k).comp hg (fun t ht => ⟨hm ht, hk t ht⟩)
  obtain ⟨A, hA, hl⟩ := hX.lip (isCompact_Dl σ)
  have hT2 : Sm (fun p : ℝ × Rn w => D.T (g p.2)) (({0} : Set ℝ) ×ˢ Dl σ) :=
    hT.comp (ContDiff.sm contDiff_snd _) (fun p hp => hp.2)
  have hε' : 0 < ε / (A + 1) := by positivity
  filter_upwards [KU σ (f := fun _ x => D.T (g x)) isCompact_singleton hT2 hε'] with m hm x hx
  obtain ⟨hm0, hm⟩ := hm
  have h1 := hm 0 rfl x hx
  have h2 : ε / (A + 1) ≤ ε := div_le_self hε.le (by linarith)
  have h3 : ε / (A + 1) * (A + 1) = ε := by field_simp
  constructor
  · rw [eta, norm_smul, Real.norm_eq_abs]
    calc _ ≤ 1 * (ε / (A + 1)) := by gcongr; exacts [D.X_bd _, h1.1]
      _ ≤ ε := by linarith
  · intro x' hx' hxx
    have h4 := h1.2 x' hx' hxx
    have h5 := (hm 0 rfl x' hx').1
    have h6 := hl x hx x' hx'
    rw [Real.norm_eq_abs] at h6
    simp only [eta]
    set u := KI m (fun x => D.T (g x)) x - D.T (g x)
    set u' := KI m (fun x => D.T (g x)) x' - D.T (g x')
    have : D.X (g x) • u - D.X (g x') • u' = (D.X (g x) - D.X (g x')) • u' + D.X (g x) • (u - u') := by
      module
    rw [this]
    calc _ ≤ |D.X (g x) - D.X (g x')| * ‖u'‖ + |D.X (g x)| * ‖u - u'‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_); rw [norm_smul, norm_smul]; rfl
      _ ≤ (A * ‖x - x'‖) * (ε / (A + 1)) + 1 * (ε / (A + 1) * ‖x - x'‖) := by
          gcongr; exact D.X_bd _
      _ = (ε / (A + 1) * (A + 1)) * ‖x - x'‖ := by ring
      _ = _ := by rw [h3]

theorem S1 (C : Chart P Y Bd) (hD : DecOK Bd Dec) (hP : ∀ k, IsCompact (P k)) (hY : IsCompact Y)
    {A : Set (Rn v × F)} (hA : IsCompact A) {w : ℕ} {L : Cx (Fin w)} {g : Rn w → Rn v × F}
    (h : St0 P Y Dec L g A) :
    ∃ (w' : ℕ) (L1 : Cx (Fin w')) (h : Rn w' → Rn v × F) (ba : Fin w' → Rn v × Rn C.j),
      St0 P Y Dec L1 h A ∧
      (∀ σ ∈ L1.faces, (∃ t ∈ Dl σ, h t ∈ C.img (17 / 10 * C.r)) →
        ∀ t ∈ Dl σ, lin ba t ∈ C.dom (3 * C.r) ∧ h t = C.Ψ (lin ba t)) ∧
      (∀ σ ∈ L1.faces, (∃ t ∈ Dl σ, h t ∈ C.img (3 / 2 * C.r)) →
        ∀ t ∈ Dl σ, h t ∈ C.img (17 / 10 * C.r)) := by
  classical
  have hr := C.hr
  obtain ⟨D⟩ := Cut.exists C
  have hgc : ContinuousOn g L.real := cont_real (fun σ hσ => (h.adm σ hσ).sm.continuousOn)
  obtain ⟨O, hO, hAO, hOX⟩ := h.cov
  obtain ⟨κ, hκ, ρ, hρ, N1, N2, hN2, hAN2, hN12, hdisp⟩ :=
    disp C hP (X := g '' L.real) hA hO hAO hOX h.maps.image_subset
  have hYf : ∀ σ ∈ L.faces, MapsTo g (Dl σ) Y := fun σ hσ t ht => h.maps ⟨σ, hσ, ht⟩
  -- constants
  obtain ⟨c0, hc0, hgl⟩ := fin_lb (ι := L.faces) (p := fun σ c => ∀ x ∈ Dl σ.1, ∀ x' ∈ Dl σ.1,
    c * ‖x - x'‖ ≤ ‖g x - g x'‖) (fun σ a b ha hab h x hx x' hx' =>
      (mul_le_mul_of_nonneg_right hab (norm_nonneg _)).trans (h x hx x' hx'))
      (fun σ => (h.adm σ.1 σ.2).ll)
  obtain ⟨Λ, hΛ, hgu⟩ := fin_ub (ι := L.faces) (p := fun σ c => ∀ x ∈ Dl σ.1, ∀ x' ∈ Dl σ.1,
    ‖g x - g x'‖ ≤ c * ‖x - x'‖) (fun σ a b hab h x hx x' hx' =>
      (h x hx x' hx').trans (mul_le_mul_of_nonneg_right hab (norm_nonneg _)))
      (fun σ => (h.adm σ.1 σ.2).sm.lip (isCompact_Dl _))
  obtain ⟨κ1, hκ1, hll⟩ := fin_lb (ι := L.faces) (p := fun σ κ => ∃ c > 0, ∀ η : Rn w → Rn C.j,
      (∀ t ∈ Dl σ.1, η t ≠ 0 → g t ∈ C.img (5 / 2 * C.r)) →
      (∀ t ∈ Dl σ.1, ‖η t‖ ≤ κ) → ∀ x ∈ Dl σ.1, ∀ x' ∈ Dl σ.1, ‖x - x'‖ ≤ κ →
      ‖η x - η x'‖ ≤ κ * ‖x - x'‖ → c * ‖x - x'‖ ≤ ‖C.mvv (g x) (η x) - C.mvv (g x') (η x')‖)
    (fun σ a b ha hab ⟨c, hc, h⟩ => ⟨c, hc, fun η h0 h1 x hx x' hx' h2 h3 => h η h0
      (fun t ht => (h1 t ht).trans hab) x hx x' hx' (h2.trans hab)
      (h3.trans (mul_le_mul_of_nonneg_right hab (norm_nonneg _)))⟩)
    (fun σ => by
      obtain ⟨b, k, hb⟩ := (h.adm σ.1 σ.2).base
      obtain ⟨c, hc, κ, hκ, h2⟩ := Cut.mvv_LL (C := C) hP hY (isCompact_Dl σ.1) (h.adm σ.1 σ.2).sm
        (h.adm σ.1 σ.2).ll (hYf σ.1 σ.2) (k := k) (fun t ht => by rw [(hb t ht).1]; exact (hb t ht).2)
      exact ⟨κ, hκ, c, hc, h2⟩)
  obtain ⟨ΛΨ, hΛΨ, hmn⟩ := mvv_near C hP
  obtain ⟨δ1, hδ1, hn1⟩ := C.near hP (show 3 / 2 * C.r < 17 / 10 * C.r by linarith) (by linarith)
  obtain ⟨δ2, hδ2, hn2⟩ := C.near hP (show 17 / 10 * C.r < 19 / 10 * C.r by linarith) (by linarith)
  obtain ⟨δ3, hδ3, hn3⟩ := C.near hP (show 5 / 2 * C.r < 29 / 10 * C.r by linarith) (by linarith)
  obtain ⟨δ, hδ, hd1, hd2, hd3⟩ : ∃ δ > 0, δ ≤ δ1 ∧ δ ≤ δ2 ∧ δ ≤ δ3 :=
    ⟨min δ1 (min δ2 δ3), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨ε, hε, he1, he2, he3, he4, he5⟩ : ∃ ε > 0, ε ≤ κ ∧ ε ≤ κ * c0 ∧ ε ≤ κ1 ∧ ε ≤ C.r / 10 ∧
      ΛΨ * ε ≤ δ / 8 := by
    refine ⟨min κ (min (κ * c0) (min κ1 (min (C.r / 10) (δ / (8 * ΛΨ))))), by positivity,
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))), ?_⟩
    calc _ ≤ ΛΨ * (δ / (8 * ΛΨ)) := by
          gcongr
          exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      _ = δ / 8 := by field_simp
  have hev : ∀ᶠ m : ℕ in atTop, ∀ σ : L.faces, ∀ x ∈ Dl σ.1,
      ‖eta C D g m x‖ ≤ ε ∧ ∀ x' ∈ Dl σ.1, ‖x - x'‖ ≤ 1 / m →
        ‖eta C D g m x - eta C D g m x'‖ ≤ ε * ‖x - x'‖ := by
    rw [eventually_all]
    intro σ
    obtain ⟨b, k, hb⟩ := (h.adm σ.1 σ.2).base
    exact eta_small C D hP hY (h.adm σ.1 σ.2).sm (hYf σ.1 σ.2) (k := k)
      (fun t ht => by rw [(hb t ht).1]; exact (hb t ht).2) hε
  have hev1 : ∀ᶠ m : ℕ in atTop, (1:ℝ) / m < κ1 :=
    (tendsto_const_div_atTop_nhds_zero_nat 1).eventually (gt_mem_nhds hκ1)
  have hev2 : ∀ᶠ m : ℕ in atTop, Λ / m < min ρ (δ / 8) :=
    (tendsto_const_div_atTop_nhds_zero_nat Λ).eventually (gt_mem_nhds (by positivity))
  obtain ⟨m, hm, hη, hm1, hm2⟩ := ((eventually_gt_atTop 0).and (hev.and (hev1.and hev2))).exists
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨w', L', c, hs, hci, hcr, hcf⟩ := fa L hm
  set η : Rn w → Rn C.j := eta C D g m with hηdef
  have hηv : ∀ x, η x ≠ 0 → g x ∈ C.img (5 / 2 * C.r) := by
    intro x hx
    by_contra hcon
    exact hx (by simp only [hηdef, eta, D.X_zero hcon, zero_smul])
  set e : Rn v × F → Rn C.j := fun y => η (Function.invFunOn g L.real y) with hedef
  have heg : ∀ x ∈ L.real, e (g x) = η x := by
    intro x hx
    have h1 : g x ∈ g '' L.real := ⟨x, hx, rfl⟩
    have := h.inj (Function.invFunOn_mem h1) hx (Function.invFunOn_eq h1)
    simp only [hedef, this]
  -- facts on small simplices
  have hsm : ∀ σ' ∈ L'.faces, ∃ σ ∈ L.faces, MapsTo (lin c) (Dl σ') (Dl σ) ∧
      ∀ t ∈ Dl σ', ∀ t' ∈ Dl σ', ‖lin c t - lin c t'‖ ≤ 1 / m ∧ ‖g (lin c t) - g (lin c t')‖ ≤ Λ / m := by
    intro σ' hσ'
    obtain ⟨⟨σ, hσ, hmaps⟩, hK⟩ := hcf σ' hσ'
    refine ⟨σ, hσ, hmaps, fun t ht t' ht' => ?_⟩
    have h1 := hK.diam hm ht ht'
    refine ⟨h1, (hgu ⟨σ, hσ⟩ _ (hmaps ht) _ (hmaps ht')).trans ?_⟩
    calc _ ≤ Λ * (1 / m) := by gcongr
      _ = _ := by ring
  have hreal : ∀ σ' ∈ L'.faces, ∀ t ∈ Dl σ', lin c t ∈ L.real := by
    intro σ' hσ' t ht
    obtain ⟨σ, hσ, hmaps, -⟩ := hsm σ' hσ'
    exact ⟨σ, hσ, hmaps ht⟩
  have hηb : ∀ x ∈ L.real, ‖η x‖ ≤ ε := by
    rintro x ⟨σ, hσ, hx⟩; exact (hη ⟨σ, hσ⟩ x hx).1
  have hsmall : Small C (g '' L.real) κ e := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; rw [heg x hx]; exact (hηb x hx).trans he1
    · rintro _ ⟨x, hx, rfl⟩ hn
      rw [heg x hx]; by_contra hcon; exact hn (hηv x hcon)
    · obtain ⟨n, ⟨E⟩⟩ := Finite.exists_equiv_fin L'.faces
      refine ⟨n, fun i => (fun t => g (lin c t)) '' Dl (E.symm i).1, fun i => ?_, ?_, ?_⟩
      · refine ((isCompact_Dl _).image_of_continuousOn ?_).isClosed
        exact hgc.comp (contDiff_lin c).continuous.continuousOn (hreal _ (E.symm i).2)
      · rintro _ ⟨x, hx, rfl⟩
        rw [← hcr] at hx
        obtain ⟨t, ⟨σ', hσ', ht⟩, rfl⟩ := hx
        refine mem_iUnion.2 ⟨E ⟨σ', hσ'⟩, t, by simpa using ht, rfl⟩
      · rintro i _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩
        have hσ' := (E.symm i).2
        obtain ⟨σ, hσ, hmaps, hdiam⟩ := hsm _ hσ'
        rw [heg _ (hreal _ hσ' t ht), heg _ (hreal _ hσ' t' ht')]
        refine ((hη ⟨σ, hσ⟩ _ (hmaps ht)).2 _ (hmaps ht') (hdiam t ht t' ht').1).trans ?_
        calc _ ≤ (κ * c0) * ‖lin c t - lin c t'‖ := by gcongr
          _ = κ * (c0 * ‖lin c t - lin c t'‖) := by ring
          _ ≤ _ := by gcongr; exact hgl ⟨σ, hσ⟩ _ (hmaps ht) _ (hmaps ht')
  obtain ⟨hinj, O', hO', hAO', hcov⟩ := hdisp e hsmall
  let L1 : Cx (Fin w') :=
    { faces := {σ' | σ' ∈ L'.faces ∧ ∃ τ ∈ L'.faces, σ' ⊆ τ ∧ ∃ t ∈ Dl τ, g (lin c t) ∈ N2}
      nonempty := fun σ hσ => L'.nonempty σ hσ.1
      down := fun σ hσ τ hτ hne => ⟨L'.down σ hσ.1 τ hτ hne, by
        obtain ⟨-, τ', h1, h2, h3⟩ := hσ
        exact ⟨τ', h1, hτ.trans h2, h3⟩⟩ }
  have hval : ∀ σ' ∈ L'.faces, ∀ t ∈ Dl σ', C.mv e (g (lin c t)) = C.mvv (g (lin c t)) (η (lin c t)) := by
    intro σ' hσ' t ht
    rw [C.mv_mvv, heg _ (hreal σ' hσ' t ht)]
  have hclose : ∀ σ' ∈ L'.faces, ∀ t ∈ Dl σ', ∀ t' ∈ Dl σ',
      ‖C.mv e (g (lin c t)) - g (lin c t')‖ < δ ∧
      ‖C.mv e (g (lin c t)) - C.mv e (g (lin c t'))‖ < δ ∧ ‖g (lin c t) - g (lin c t')‖ < δ := by
    intro σ' hσ'
    obtain ⟨σ, hσ, hmaps, hdiam⟩ := hsm σ' hσ'
    have a1 : ∀ t ∈ Dl σ', ‖C.mv e (g (lin c t)) - g (lin c t)‖ ≤ δ / 8 := by
      intro t ht
      rw [hval σ' hσ' t ht]
      have h1 := hηb _ (hreal σ' hσ' t ht)
      refine (hmn _ _ (hηv _) (h1.trans he4)).trans (le_trans ?_ he5)
      gcongr
    intro t ht t' ht'
    have h1 := a1 t ht
    have h2 := a1 t' ht'
    have h3 := (hdiam t ht t' ht').2.trans_lt (hm2.trans_le (min_le_right _ _))
    refine ⟨?_, ?_, by linarith⟩
    · have := norm_sub_le_norm_sub_add_norm_sub (C.mv e (g (lin c t))) (g (lin c t)) (g (lin c t'))
      linarith
    · have := norm_sub_le_norm_sub_add_norm_sub (C.mv e (g (lin c t))) (g (lin c t)) (C.mv e (g (lin c t')))
      have := norm_sub_le_norm_sub_add_norm_sub (g (lin c t)) (g (lin c t')) (C.mv e (g (lin c t')))
      rw [norm_sub_rev (g (lin c t')) (C.mv e (g (lin c t')))] at this
      linarith
  refine ⟨w', L1, fun t => C.mv e (g (lin c t)), fun i => ((g (c i)).1, KI m (fun x => D.T (g x)) (c i)),
    ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- injective
    rintro t ⟨σ', ⟨hσ', τ, hτ, hst, s, hs, hsN⟩, ht⟩ t' ⟨σ'', ⟨hσ'', τ', hτ', hst', s', hs', hsN'⟩, ht'⟩ hee
    have a1 : ∀ τ ∈ L'.faces, ∀ s ∈ Dl τ, g (lin c s) ∈ N2 → ∀ t ∈ Dl τ, g (lin c t) ∈ N1 := by
      intro τ hτ s hs hsN t ht
      obtain ⟨σ, hσ, hmaps, hdiam⟩ := hsm τ hτ
      exact hN12 _ hsN _ ((hdiam s hs t ht).2.trans_lt (hm2.trans_le (min_le_left _ _)))
    have b1 := hreal _ hσ' t ht
    have b2 := hreal _ hσ'' t' ht'
    have := hinj ⟨⟨_, b1, rfl⟩, a1 τ hτ s hs hsN t (Dl_mono hst ht)⟩
      ⟨⟨_, b2, rfl⟩, a1 τ' hτ' s' hs' hsN' t' (Dl_mono hst' ht')⟩ hee
    exact hci ⟨σ', hσ', ht⟩ ⟨σ'', hσ'', ht'⟩ (h.inj b1 b2 this)
  · -- maps to Y
    rintro t ⟨σ', ⟨hσ', -⟩, ht⟩
    have b1 := hreal _ hσ' t ht
    change C.mv e (g (lin c t)) ∈ Y
    rw [hval σ' hσ' t ht]
    by_cases h0 : η (lin c t) = 0
    · rw [Chart.mvv, if_pos h0]; exact h.maps b1
    · rw [Chart.mvv, if_neg h0, C.pt_add]
      have h1 := C.pt_mem (by linarith) (hηv _ h0)
      exact C.Ψ_mem (C.dom_mono (by linarith) (C.add_mem_dom h1 ((hηb _ b1).trans he4)))
  · -- admissible
    rintro σ' ⟨hσ', -⟩
    obtain ⟨σ, hσ, hmaps, hdiam⟩ := hsm σ' hσ'
    obtain ⟨b, k, hb⟩ := (h.adm σ hσ).base
    have hk : ∀ t ∈ Dl σ, (g t).1 ∈ P k := fun t ht => by rw [(hb t ht).1]; exact (hb t ht).2
    have hcin : InjOn (lin c) (Dl σ') := hci.mono (show Dl σ' ⊆ L'.real from fun t ht => mem_real hσ' ht)
    have hcs : Sm (lin c) (Dl σ') := ContDiff.sm (contDiff_lin c) _
    refine ⟨⟨fun i => lin b (c i), k, fun t ht => ?_⟩, ?_, ?_, ?_⟩
    · rw [C.mv_fst, ← lin_comp]; exact hb _ (hmaps ht)
    · have hG : Sm (fun t => g (lin c t)) (Dl σ') := (h.adm σ hσ).sm.comp hcs hmaps
      have hXs : Sm (fun t => D.X (g (lin c t))) (Dl σ') :=
        (D.X_sm hP hY k).comp hG (fun t ht => ⟨hYf σ hσ (hmaps ht), hk _ (hmaps ht)⟩)
      have hTs : Sm (fun t => D.T (g (lin c t))) (Dl σ') :=
        (D.T_sm hP hY k).comp hG (fun t ht => ⟨hYf σ hσ (hmaps ht), hk _ (hmaps ht)⟩)
      have hKs : Sm (fun t => KI m (fun x => D.T (g x)) (lin c t)) (Dl σ') :=
        (ContDiff.sm (contDiff_lin (fun i => KI m (fun x => D.T (g x)) (c i))) _).congr
          (fun t ht => (KI_affine _ c hmaps (hcf σ' hσ').2 ht).symm)
      have hηs : Sm (fun t => η (lin c t)) (Dl σ') := hXs.smul (hKs.sub hTs)
      refine (Cut.mvv_sm (C := C) hP hY hG hηs (fun t ht => hYf σ hσ (hmaps ht)) (k := k)
        (fun t ht => hk _ (hmaps ht)) (fun t ht => hηv _)
        (fun t ht => (hηb _ (hreal σ' hσ' t ht)).trans he4)).congr (fun t ht => hval σ' hσ' t ht)
    · obtain ⟨c1, hc1, h1⟩ := hll ⟨σ, hσ⟩
      have h2 : LL (fun x => C.mvv (g x) (η x)) (lin c '' Dl σ') := by
        refine ⟨c1, hc1, ?_⟩
        rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩
        have h3 := (hdiam t ht t' ht').1
        refine h1 η (fun t _ => hηv t) (fun t ht => ((hη ⟨σ, hσ⟩ t ht).1).trans he3) _ (hmaps ht) _
          (hmaps ht') (h3.trans hm1.le) (((hη ⟨σ, hσ⟩ _ (hmaps ht)).2 _ (hmaps ht') h3).trans ?_)
        gcongr
      exact (h2.comp (lin_LL hcin) (mapsTo_image _ _)).congr (fun t ht => hval σ' hσ' t ht)
    · by_cases h0 : ∀ t ∈ Dl σ', η (lin c t) = 0
      · refine hD.sub (h.adm σ hσ).dec hmaps (fun t ht => ?_)
        change C.mv e (g (lin c t)) = _
        rw [hval σ' hσ' t ht, Chart.mvv, if_pos (h0 t ht)]
      · push Not at h0
        obtain ⟨t0, ht0, h0⟩ := h0
        refine hD.triv (fun t ht => ?_)
        have h1 := hn3 _ (hηv _ h0) _ (hYf σ hσ (hmaps ht)) (((hclose σ' hσ' t0 ht0 t ht).2.2).trans_le hd3)
        change C.mv e (g (lin c t)) ∉ Bd
        rw [C.mv_eq (C.img_mono (by linarith) h1), C.pt_add, heg _ (hreal σ' hσ' t ht)]
        exact C.Ψ_notMem (C.dom_mono (by linarith) (C.add_mem_dom (C.pt_mem (by linarith) h1)
          ((hηb _ (hreal σ' hσ' t ht)).trans he4)))
  · refine ⟨O', hO', hAO', fun y hy => ?_⟩
    obtain ⟨_, ⟨⟨x, hx, rfl⟩, hxN⟩, rfl⟩ := hcov hy
    rw [← hcr] at hx
    obtain ⟨t, ⟨σ', hσ', ht⟩, rfl⟩ := hx
    exact ⟨t, ⟨σ', ⟨hσ', σ', hσ', subset_rfl, t, ht, hxN⟩, ht⟩, rfl⟩
  · rintro σ' ⟨hσ', -⟩ ⟨t0, ht0, h0⟩ t ht
    obtain ⟨σ, hσ, hmaps, hdiam⟩ := hsm σ' hσ'
    obtain ⟨b, k, hb⟩ := (h.adm σ hσ).base
    have h1 := hn2 _ h0 _ (hYf σ hσ (hmaps ht)) ((hclose σ' hσ' t0 ht0 t ht).1.trans_le hd2)
    have h2 := C.pt_mem (by linarith) h1
    have h3 := (hηb _ (hreal σ' hσ' t ht)).trans he4
    have h4 : lin (fun i => ((g (c i)).1, KI m (fun x => D.T (g x)) (c i))) t =
        C.pt (g (lin c t)) + (0, η (lin c t)) := by
      rw [lin_prod, KI_affine _ c hmaps (hcf σ' hσ').2 ht, ← C.pt_add]
      have e1 : lin (fun i => (g (c i)).1) t = (g (lin c t)).1 := by
        rw [(hb _ (hmaps ht)).1, lin_comp]
        refine lin_congr (σ := σ') (fun i hi => ?_) ht
        have : c i ∈ Dl σ := by rw [← lin_single c i]; exact hmaps (single_mem_Dl hi)
        exact (hb _ this).1
      have e2 : KI m (fun x => D.T (g x)) (lin c t) = C.Θ (g (lin c t)) + η (lin c t) := by
        simp only [hηdef, eta]
        rw [D.X_one (C.img_mono (by linarith) h1), D.T_eq (C.img_mono (by linarith) h1), one_smul]
        abel
      rw [e1, e2]
    change _ ∧ C.mv e (g (lin c t)) = _
    rw [h4]
    refine ⟨C.dom_mono (by linarith) (C.add_mem_dom h2 h3), ?_⟩
    rw [C.mv_eq (C.img_mono (by linarith) h1), C.pt_add, heg _ (hreal σ' hσ' t ht)]
  · rintro σ' ⟨hσ', -⟩ ⟨t0, ht0, h0⟩ t ht
    obtain ⟨σ, hσ, hmaps, hdiam⟩ := hsm σ' hσ'
    have hYm : C.mv e (g (lin c t)) ∈ Y := by
      have b1 := hreal _ hσ' t ht
      rw [hval σ' hσ' t ht]
      by_cases h0 : η (lin c t) = 0
      · rw [Chart.mvv, if_pos h0]; exact h.maps b1
      · rw [Chart.mvv, if_neg h0, C.pt_add]
        have h1 := C.pt_mem (by linarith) (hηv _ h0)
        exact C.Ψ_mem (C.dom_mono (by linarith) (C.add_mem_dom h1 ((hηb _ b1).trans he4)))
    exact hn1 _ h0 _ hYm ((hclose σ' hσ' t0 ht0 t ht).2.1.trans_le hd1)

end P4d
end OMA368
end

noncomputable section
open Set Metric Topology Filter
open scoped ContDiff
namespace OMA368

section P4e

theorem lin_ker {w : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {c : Fin w → V}
    {σ : Finset (Fin w)} (h : InjOn (lin c) (Dl σ)) {u : Rn w} (h1 : ∑ i, u i = 0)
    (h2 : ∀ i ∉ σ, u i = 0) (h0 : lin c u = 0) : u = 0 := by
  classical
  rcases σ.eq_empty_or_nonempty with rfl | hne
  · ext i; exact h2 i (by simp)
  have hn : (0:ℝ) < σ.card := by exact_mod_cast hne.card_pos
  set s : ℝ := 1 / (σ.card * (1 + ‖u‖)) with hs
  have hs0 : 0 < s := by positivity
  set β : Rn w := fun i => if i ∈ σ then 1 / (σ.card : ℝ) else 0 with hβ
  have hβm : β ∈ Dl σ := by
    refine ⟨fun i => by simp only [hβ]; split_ifs <;> positivity, ?_, fun i hi => by simp [hβ, hi]⟩
    simp [hβ, Finset.sum_ite_mem]; field_simp
  have h1 : β + s • u ∈ Dl σ := by
    refine ⟨fun i => ?_, ?_, fun i hi => by simp [hβ, hi, h2 i hi]⟩
    · by_cases hi : i ∈ σ
      · have h2 : |u i| ≤ ‖u‖ := norm_le_pi_norm u i
        have h3 : s * |u i| ≤ 1 / σ.card := by
          rw [hs, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hn]
          nlinarith [abs_nonneg (u i)]
        have h4 := neg_abs_le (u i)
        simp only [hβ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, if_pos hi]
        nlinarith
      · simp [hβ, hi, h2 i hi]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hβm.2.1, h1]; simp
  have h2 := h h1 hβm (by rw [map_add, map_smul, h0, smul_zero, add_zero])
  have h3 : s • u = 0 := by simpa using h2
  exact (smul_eq_zero.1 h3).resolve_left hs0.ne'

theorem lin_mem {w : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {c : Fin w → V}
    {σ : Finset (Fin w)} {S : Set V} (hS : Convex ℝ S) (h : ∀ i ∈ σ, c i ∈ S) {t : Rn w}
    (ht : t ∈ Dl σ) : lin c t ∈ S := by
  have e1 : ∑ i, t i • c i = ∑ i ∈ σ, t i • c i :=
    (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simp [ht.2.2 i hi])).symm
  have e2 : ∑ i, t i = ∑ i ∈ σ, t i :=
    (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ht.2.2 i hi)).symm
  rw [lin_apply, e1]
  exact hS.sum_mem (fun i _ => ht.1 i) (by rw [← e2]; exact ht.2.1) h

section HP
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

theorem HPoly.inter {Q R : Set V} (hQ : HPoly Q) (hR : HPoly R) : HPoly (Q ∩ R) := by
  obtain ⟨n, l, rfl⟩ := hQ
  obtain ⟨n', l', rfl⟩ := hR
  convert HPoly.of_fintype (Sum.elim l l') using 1
  ext z; simp

theorem HPoly.comap {Q : Set W} (hQ : HPoly Q) (A : V →ᵃ[ℝ] W) : HPoly (A ⁻¹' Q) := by
  obtain ⟨n, l, rfl⟩ := hQ
  exact ⟨n, fun i => (l i).comp A, by ext z; simp⟩

theorem HPoly.zero [FiniteDimensional ℝ W] (A : V →ᵃ[ℝ] W) : HPoly {z | A z = 0} := by
  let b := Module.finBasis ℝ W
  convert HPoly.of_fintype (A := Fin (Module.finrank ℝ W) × Bool) (fun x =>
    ((if x.2 then b.coord x.1 else - b.coord x.1 : W →ₗ[ℝ] ℝ).toAffineMap.comp A)) using 1
  ext z
  simp only [mem_setOf_eq, Prod.forall, Bool.forall_bool, AffineMap.comp_apply,
    LinearMap.coe_toAffineMap]
  constructor
  · intro h i; simp [h]
  · intro h
    refine b.ext_elem (fun i => ?_)
    have h1 := (h i).1; have h2 := (h i).2
    simp at h1 h2
    simp; linarith

theorem hpoly_image [FiniteDimensional ℝ V] {w : ℕ} {c : Fin w → V} {σ : Finset (Fin w)}
    (h : InjOn (lin c) (Dl σ)) : HPoly (lin c '' Dl σ) := by
  classical
  let R : Rn w →ₗ[ℝ] Rn w := LinearMap.pi (fun i => if i ∈ σ then 0 else LinearMap.proj i)
  have hR : ∀ t i, R t i = if i ∈ σ then 0 else t i := by
    intro t i; simp only [R, LinearMap.pi_apply]; split_ifs <;> rfl
  let S : Rn w →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i
  have hS : ∀ t, S t = ∑ i, t i := by intro t; simp [S]
  let T : Rn w →ₗ[ℝ] (V × ℝ) × Rn w := ((lin c).prod S).prod R
  have hT : ∀ t, T t = ((lin c t, ∑ i, t i), R t) := by intro t; simp [T, hS]
  have hker : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro t ht
    rw [hT] at ht
    have h1 : lin c t = 0 := congrArg (fun x => x.1.1) ht
    have h2 : ∑ i, t i = 0 := congrArg (fun x => x.1.2) ht
    have h3 : R t = 0 := congrArg (fun x => x.2) ht
    exact lin_ker h h2 (fun i hi => by have := congrFun h3 i; rw [hR, if_neg hi] at this; exact this) h1
  obtain ⟨U, hU⟩ := T.exists_leftInverse_of_injective hker
  have hU' : ∀ t, U (T t) = t := fun t => LinearMap.congr_fun hU t
  let J : V →ᵃ[ℝ] (V × ℝ) × Rn w :=
    (LinearMap.inl ℝ (V × ℝ) (Rn w) ∘ₗ LinearMap.inl ℝ V ℝ).toAffineMap +
      AffineMap.const ℝ V (((0, 1), 0) : (V × ℝ) × Rn w)
  have hJ : ∀ z, J z = ((z, 1), 0) := by intro z; simp [J]
  have h1 : HPoly {z : V | ∀ i, 0 ≤ (LinearMap.proj i ∘ₗ U : _ →ₗ[ℝ] ℝ).toAffineMap.comp J z} :=
    HPoly.of_fintype (fun i => (LinearMap.proj i ∘ₗ U : _ →ₗ[ℝ] ℝ).toAffineMap.comp J)
  have h2 := HPoly.zero ((T ∘ₗ U).toAffineMap.comp J - J)
  convert h1.inter h2 using 1
  ext z
  simp only [mem_inter_iff, mem_setOf_eq, AffineMap.comp_apply, LinearMap.coe_toAffineMap,
    LinearMap.comp_apply, LinearMap.proj_apply, AffineMap.coe_sub, Pi.sub_apply, hJ, sub_eq_zero]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have e1 : T t = ((lin c t, 1), 0) := by
      rw [hT, ht.2.1]
      congr 1
      ext i; rw [hR]; split_ifs with hi
      · rfl
      · exact ht.2.2 i hi
    rw [← e1, hU']
    exact ⟨ht.1, rfl⟩
  · rintro ⟨h3, h4⟩
    rw [hT] at h4
    set t := U ((z, 1), 0)
    refine ⟨t, ⟨h3, congrArg (fun x => x.1.2) h4, fun i hi => ?_⟩, congrArg (fun x => x.1.1) h4⟩
    have h5 : R t = 0 := congrArg (fun x => x.2) h4
    have := congrFun h5 i; rw [hR, if_neg hi] at this; exact this

theorem hpoly_ball {v j : ℕ} (w0 : Rn v × Rn j) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    HPoly {z : Rn v × Rn j | ‖z - w0‖ ≤ ρ} := by
  let l : (Fin v ⊕ Fin j) → (Rn v × Rn j) →ᵃ[ℝ] ℝ := fun i =>
    (Sum.elim (fun i => LinearMap.proj i ∘ₗ LinearMap.fst ℝ _ _)
      (fun i => LinearMap.proj i ∘ₗ LinearMap.snd ℝ _ _) i : (Rn v × Rn j) →ₗ[ℝ] ℝ).toAffineMap
  convert HPoly.of_fintype (A := (Fin v ⊕ Fin j) × Bool) (fun x =>
    if x.2 then l x.1 - AffineMap.const ℝ _ (l x.1 w0 - ρ)
      else AffineMap.const ℝ _ (l x.1 w0 + ρ) - l x.1) using 1
  ext z
  simp only [mem_setOf_eq, Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg hρ, Prod.forall,
    Bool.forall_bool, Sum.forall, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Real.norm_eq_abs, abs_le]
  simp [l]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i => ⟨by linarith [(h1 i).2], by linarith [(h1 i).1]⟩,
      fun i => ⟨by linarith [(h2 i).2], by linarith [(h2 i).1]⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i => ⟨by linarith [(h1 i).2], by linarith [(h1 i).1]⟩,
      fun i => ⟨by linarith [(h2 i).2], by linarith [(h2 i).1]⟩⟩

end HP
end P4e
end OMA368
end

noncomputable section
open Set Metric Topology Filter
open scoped ContDiff
namespace OMA368

section P4f
variable {v q : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {P : Fin q → Set (Rn v)} {Y Bd : Set (Rn v × F)}
variable {Dec : ∀ w : ℕ, Finset (Fin w) → (Rn w → Rn v × F) → Prop}

theorem Dl_ne {w : ℕ} {σ : Finset (Fin w)} {t : Rn w} (ht : t ∈ Dl σ) : σ.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  subst h
  have : ∑ i, t i = 0 := Finset.sum_eq_zero (fun i _ => ht.2.2 i (by simp))
  rw [ht.2.1] at this; exact one_ne_zero this

theorem Chart.LLk (C : Chart P Y Bd) (hP : ∀ k, IsCompact (P k)) (k) : LL C.Ψ (C.dk k (3 * C.r)) := by
  have h1 : Sm C.pt (C.Ψ '' C.dk k (3 * C.r)) := (ContDiff.sm contDiff_fst _).prodMk (C.smΘ k)
  obtain ⟨A, hA, h⟩ := h1.lip ((C.compact_dk hP k _).image_of_continuousOn (C.smΨk k).continuousOn)
  refine LL.of_leftInv (C := A) (fun x hx y hy => ?_)
  have := h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rwa [C.pt_Ψ (C.dk_sub k _ hx), C.pt_Ψ (C.dk_sub k _ hy)] at this

theorem S2 (C : Chart P Y Bd) (hD : DecOK Bd Dec) (hP : ∀ k, IsCompact (P k)) (hPp : ∀ k, HPoly (P k))
    (hPc : ∀ k, Convex ℝ (P k))
    {A : Set (Rn v × F)} {w : ℕ} {L1 : Cx (Fin w)} {h : Rn w → Rn v × F}
    {ba : Fin w → Rn v × Rn C.j} (hS : St0 P Y Dec L1 h A)
    (hZ : ∀ σ ∈ L1.faces, (∃ t ∈ Dl σ, h t ∈ C.img (17 / 10 * C.r)) →
        ∀ t ∈ Dl σ, lin ba t ∈ C.dom (3 * C.r) ∧ h t = C.Ψ (lin ba t))
    (hZ2 : ∀ σ ∈ L1.faces, (∃ t ∈ Dl σ, h t ∈ C.img (3 / 2 * C.r)) →
        ∀ t ∈ Dl σ, h t ∈ C.img (17 / 10 * C.r)) :
    ∃ (w' : ℕ) (L : Cx (Fin w')) (g : Rn w' → Rn v × F), (∀ i, {i} ∈ L.faces) ∧
      St0 P Y Dec L g (A ∪ C.img C.r) := by
  classical
  have hr := C.hr
  let Nz : Finset (Fin w) := Finset.univ.filter
    (fun i => ∃ σ ∈ L1.faces, i ∈ σ ∧ ∃ t ∈ Dl σ, h t ∈ C.img (3 / 2 * C.r))
  have hNz : ∀ i, i ∈ Nz ↔ ∃ σ ∈ L1.faces, i ∈ σ ∧ ∃ t ∈ Dl σ, h t ∈ C.img (3 / 2 * C.r) := by
    intro i; simp [Nz]
  have hface : ∀ τ ∈ L1.faces, τ ⊆ Nz → ∀ t ∈ Dl τ, lin ba t ∈ C.dom (3 * C.r) ∧ h t = C.Ψ (lin ba t) := by
    intro τ hτ hsub
    obtain ⟨i, hi⟩ := L1.nonempty τ hτ
    obtain ⟨σ, hσ, hiσ, hh⟩ := (hNz i).1 (hsub hi)
    exact hZ τ hτ ⟨_, single_mem_Dl hi, hZ2 σ hσ hh _ (single_mem_Dl hiσ)⟩
  let ζ : Rn w →ₗ[ℝ] Rn w × (Rn v × Rn C.j) :=
    lin (fun i => if i ∈ Nz then ((0 : Rn w), ba i) else (Pi.single i 1, 0))
  let nr : Rn w → Rn w := fun t i => if i ∈ Nz then t i else 0
  have hζ1 : ∀ t i, (ζ t).1 i = if i ∈ Nz then 0 else t i := by
    intro t i
    simp only [ζ, lin_apply, Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply]
    rw [Finset.sum_eq_single i]
    · split_ifs <;> simp
    · intro l _ hl
      split_ifs
      · simp
      · simp [Pi.single_eq_of_ne hl.symm]
    · simp
  have hζ2 : ∀ t, (ζ t).2 = lin ba (nr t) := by
    intro t
    simp only [ζ, lin_apply, Prod.snd_sum, Prod.smul_snd, nr]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs <;> simp
  have hnr : ∀ t, (∀ i ∉ Nz, t i = 0) → nr t = t := by
    intro t ht; ext i; simp only [nr]; split_ifs with hi
    · rfl
    · exact (ht i hi).symm
  have hcut : ∀ σ ∈ L1.faces, ∀ t ∈ Dl σ, (∀ i ∉ Nz, t i = 0) → σ ∩ Nz ∈ L1.faces ∧ t ∈ Dl (σ ∩ Nz) := by
    intro σ hσ t ht h0
    have : t ∈ Dl (σ ∩ Nz) := by
      refine ⟨ht.1, ht.2.1, fun i hi => ?_⟩
      by_cases h1 : i ∈ Nz
      · exact ht.2.2 i (fun h2 => hi (Finset.mem_inter.2 ⟨h2, h1⟩))
      · exact h0 i h1
    exact ⟨L1.down σ hσ _ Finset.inter_subset_left (Dl_ne this), this⟩
  have hnear : ∀ t ∈ L1.real, (∀ i ∉ Nz, t i = 0) → lin ba t ∈ C.dom (3 * C.r) ∧ h t = C.Ψ (lin ba t) := by
    rintro t ⟨σ, hσ, ht⟩ h0
    obtain ⟨h1, h2⟩ := hcut σ hσ t ht h0
    exact hface _ h1 Finset.inter_subset_right t h2
  have hζinj : InjOn ζ L1.real := by
    rintro t ⟨σ, hσ, ht⟩ t' ⟨σ', hσ', ht'⟩ he
    have e1 : ∀ i ∉ Nz, t i = t' i := by
      intro i hi
      have := congrFun (congrArg Prod.fst he) i
      rwa [hζ1, hζ1, if_neg hi, if_neg hi] at this
    have hsplit : ∀ t : Rn w, ∑ i, t i = ∑ i ∈ Nz, t i + ∑ i ∈ Nzᶜ, t i := fun t =>
      (Finset.sum_add_sum_compl Nz t).symm
    have e2 : ∑ i ∈ Nz, t i = ∑ i ∈ Nz, t' i := by
      have h1 := hsplit t; have h2 := hsplit t'
      rw [ht.2.1] at h1; rw [ht'.2.1] at h2
      have h3 : ∑ i ∈ Nzᶜ, t i = ∑ i ∈ Nzᶜ, t' i :=
        Finset.sum_congr rfl (fun i hi => e1 i (Finset.mem_compl.1 hi))
      linarith
    set s := ∑ i ∈ Nz, t i with hs
    have hs0 : 0 ≤ s := Finset.sum_nonneg (fun i _ => ht.1 i)
    rcases hs0.eq_or_lt with h0 | hpos
    · have z1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => ht.1 i)).1 (hs ▸ h0.symm)
      have z2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => ht'.1 i)).1 (e2 ▸ h0.symm)
      ext i
      by_cases hi : i ∈ Nz
      · rw [z1 i hi, z2 i hi]
      · exact e1 i hi
    · have hmem : ∀ (σ : Finset (Fin w)) (t : Rn w), σ ∈ L1.faces → t ∈ Dl σ → ∑ i ∈ Nz, t i = s →
          s⁻¹ • nr t ∈ L1.real ∧ ∀ i ∉ Nz, (s⁻¹ • nr t) i = 0 := by
        intro σ t hσ ht hst
        have h0 : ∀ i ∉ Nz, (s⁻¹ • nr t) i = 0 := fun i hi => by simp [nr, hi]
        have h1 : s⁻¹ • nr t ∈ Dl σ := by
          refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
          · simp only [Pi.smul_apply, nr, smul_eq_mul]
            have := ht.1 i
            split_ifs <;> positivity
          · simp only [Pi.smul_apply, nr, smul_eq_mul, ← Finset.mul_sum]
            rw [Finset.sum_ite_mem, Finset.univ_inter, hst, inv_mul_cancel₀ hpos.ne']
          · simp only [Pi.smul_apply, nr, smul_eq_mul, ht.2.2 i hi]; simp
        exact ⟨⟨σ, hσ, h1⟩, h0⟩
      obtain ⟨m1, m2⟩ := hmem σ t hσ ht rfl
      obtain ⟨m1', m2'⟩ := hmem σ' t' hσ' ht' e2.symm
      have e3 : lin ba (nr t) = lin ba (nr t') := by rw [← hζ2, ← hζ2, he]
      have e4 := hS.inj m1 m1' (by
        rw [(hnear _ m1 m2).2, (hnear _ m1' m2').2, map_smul, map_smul, e3])
      ext i
      by_cases hi : i ∈ Nz
      · have := congrFun e4 i
        simpa [nr, hi, hpos.ne'] using this
      · exact e1 i hi
  let Qc : Fin q → Set (Rn w × (Rn v × Rn C.j)) := fun k => {z | z.1 = 0 ∧ z.2 ∈ C.dk k (3 / 2 * C.r)}
  let G : Rn w × (Rn v × Rn C.j) → Rn v × F := fun z =>
    if z ∈ ζ '' L1.real then h (Function.invFunOn ζ L1.real z) else C.Ψ z.2
  have hGζ : ∀ t ∈ L1.real, G (ζ t) = h t := by
    intro t ht
    have h1 : ζ t ∈ ζ '' L1.real := ⟨t, ht, rfl⟩
    simp only [G, if_pos h1]
    rw [hζinj (Function.invFunOn_mem h1) ht (Function.invFunOn_eq h1)]
  have hfst : ∀ t, (ζ t).1 = 0 → ∀ i ∉ Nz, t i = 0 := by
    intro t h1 i hi
    have := congrFun h1 i; rwa [hζ1, if_neg hi] at this
  have hGQ : ∀ z, z.1 = 0 → z.2 ∈ C.dom (3 / 2 * C.r) → G z = C.Ψ z.2 := by
    intro z h1 h2
    by_cases h3 : z ∈ ζ '' L1.real
    · obtain ⟨t, ht, rfl⟩ := h3
      have h4 := hfst t h1
      rw [hGζ t ht, (hnear t ht h4).2, hζ2, hnr t h4]
    · simp only [G, if_neg h3]
  have hdom : C.dom (3 / 2 * C.r) ⊆ C.dom (3 * C.r) := C.dom_mono (by linarith)
  obtain ⟨n, ⟨E⟩⟩ := Finite.exists_equiv_fin (L1.faces ⊕ Fin q)
  let Q0 : L1.faces ⊕ Fin q → Set (Rn w × (Rn v × Rn C.j)) :=
    Sum.elim (fun σ => ζ '' Dl σ.1) Qc
  have hsubr : ∀ σ ∈ L1.faces, Dl σ ⊆ L1.real := fun σ hσ t ht => ⟨σ, hσ, ht⟩
  have hQp : ∀ i, HPoly (Q0 i) := by
    rintro (σ | k)
    · exact hpoly_image (hζinj.mono (hsubr σ.1 σ.2))
    · have a1 := HPoly.zero (LinearMap.fst ℝ (Rn w) (Rn v × Rn C.j)).toAffineMap
      have a2 := (hPp k).comap (LinearMap.fst ℝ (Rn v) (Rn C.j) ∘ₗ
        LinearMap.snd ℝ (Rn w) (Rn v × Rn C.j)).toAffineMap
      have a3 := (hpoly_ball C.w0 (show 0 ≤ 3 / 2 * C.r by positivity)).comap
        (LinearMap.snd ℝ (Rn w) (Rn v × Rn C.j)).toAffineMap
      exact a1.inter (a2.inter a3)
  have hQk : ∀ i, IsCompact (Q0 i) := by
    rintro (σ | k)
    · exact (isCompact_Dl _).image (contDiff_lin _).continuous
    · have : Q0 (Sum.inr k) = ({0} : Set (Rn w)) ×ˢ C.dk k (3 / 2 * C.r) := by
        ext z; simp [Q0, Qc]
      rw [this]; exact isCompact_singleton.prod (C.compact_dk hP k _)
  obtain ⟨w', L, c, hs, hci, hcr, hcf⟩ := tri (fun i => Q0 (E.symm i)) (fun i => hQp _) (fun i => hQk _)
    (A := Empty) (fun a => a.elim)
  have hreal : ∀ z, z ∈ lin c '' L.real ↔ z ∈ ζ '' L1.real ∨ ∃ k, z ∈ Qc k := by
    intro z
    rw [hcr, mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      rcases h1 : E.symm i with σ | k
      · rw [h1] at hi
        obtain ⟨t, ht, rfl⟩ := hi
        exact Or.inl ⟨t, hsubr _ σ.2 ht, rfl⟩
      · rw [h1] at hi; exact Or.inr ⟨k, hi⟩
    · rintro (⟨t, ⟨σ, hσ, ht⟩, rfl⟩ | ⟨k, hk⟩)
      · exact ⟨E (Sum.inl ⟨σ, hσ⟩), by simpa [Q0] using ⟨t, ht, rfl⟩⟩
      · exact ⟨E (Sum.inr k), by simpa [Q0] using hk⟩
  -- mixed injectivity
  have hmix : ∀ t ∈ L1.real, ∀ k, ∀ z ∈ Qc k, h t = C.Ψ z.2 → ζ t = z := by
    rintro t ⟨σ, hσ, ht⟩ k z ⟨hz1, hz2⟩ he
    have h1 : C.Ψ z.2 ∈ C.img (3 / 2 * C.r) := ⟨_, C.dk_sub k _ hz2, rfl⟩
    have h0 : ∀ i ∉ Nz, t i = 0 := by
      intro i hi
      refine ht.2.2 i (fun hiσ => hi ((hNz i).2 ⟨σ, hσ, hiσ, t, ht, by rw [he]; exact h1⟩))
    obtain ⟨h2, h3⟩ := hnear t ⟨σ, hσ, ht⟩ h0
    have h4 := congrArg C.pt (h3.symm.trans he)
    rw [C.pt_Ψ h2, C.pt_Ψ (hdom (C.dk_sub k _ hz2))] at h4
    refine Prod.ext ?_ ?_
    · rw [hz1]; ext i; rw [hζ1]; split_ifs with hi
      · rfl
      · exact h0 i hi
    · rw [hζ2, hnr t h0, h4]
  have hGinj : InjOn G (lin c '' L.real) := by
    intro z hz z' hz' he
    rcases (hreal z).1 hz with ⟨t, ht, rfl⟩ | ⟨k, hk⟩
    · rw [hGζ t ht] at he
      rcases (hreal z').1 hz' with ⟨t', ht', rfl⟩ | ⟨k', hk'⟩
      · rw [hGζ t' ht'] at he; rw [hS.inj ht ht' he]
      · rw [hGQ z' hk'.1 (C.dk_sub k' _ hk'.2)] at he
        exact hmix t ht k' z' hk' he
    · rw [hGQ z hk.1 (C.dk_sub k _ hk.2)] at he
      rcases (hreal z').1 hz' with ⟨t', ht', rfl⟩ | ⟨k', hk'⟩
      · rw [hGζ t' ht'] at he
        exact (hmix t' ht' k z hk he.symm).symm
      · rw [hGQ z' hk'.1 (C.dk_sub k' _ hk'.2)] at he
        have h4 := congrArg C.pt he
        rw [C.pt_Ψ (hdom (C.dk_sub k _ hk.2)), C.pt_Ψ (hdom (C.dk_sub k' _ hk'.2))] at h4
        exact Prod.ext (hk.1.trans hk'.1.symm) h4
  refine ⟨w', L, fun t => G (lin c t), hs, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro t ht t' ht' he
    exact hci ht ht' (hGinj ⟨t, ht, rfl⟩ ⟨t', ht', rfl⟩ he)
  · intro t ht
    rcases (hreal _).1 ⟨t, ht, rfl⟩ with ⟨s, hs, he⟩ | ⟨k, hk⟩
    · change G (lin c t) ∈ Y
      rw [← he, hGζ s hs]; exact hS.maps hs
    · change G (lin c t) ∈ Y
      rw [hGQ _ hk.1 (C.dk_sub k _ hk.2)]; exact C.Ψ_mem (hdom (C.dk_sub k _ hk.2))
  · intro σ' hσ'
    have hin : InjOn (lin c) (Dl σ') := hci.mono (show Dl σ' ⊆ L.real from fun t ht => mem_real hσ' ht)
    obtain ⟨⟨i, hi⟩, -⟩ := hcf σ' hσ'
    rcases h1 : E.symm i with σ | k
    · rw [h1] at hi
      have hd : ∀ i, ∃ d ∈ Dl σ.1, i ∈ σ' → ζ d = c i := by
        intro i
        by_cases hiσ : i ∈ σ'
        · obtain ⟨d, hd, he⟩ := hi (single_mem_Dl hiσ)
          exact ⟨d, hd, fun _ => by rw [he, lin_single]⟩
        · obtain ⟨l, hl⟩ := L1.nonempty σ.1 σ.2
          exact ⟨_, single_mem_Dl hl, fun h => absurd h hiσ⟩
      choose d hd1 hd2 using hd
      have e1 : ∀ t ∈ Dl σ', lin c t = ζ (lin d t) := by
        intro t ht
        rw [lin_comp]
        exact lin_congr (fun i hi => (hd2 i hi).symm) ht
      have hm : MapsTo (lin d) (Dl σ') (Dl σ.1) := fun t ht =>
        lin_mem (convex_Dl _) (fun i _ => hd1 i) ht
      refine Adm.sub hD (hS.adm σ.1 σ.2) hm (fun t ht t' ht' he => hin ht ht' ?_) (fun t ht => ?_)
      · rw [e1 t ht, e1 t' ht', he]
      · change G (lin c t) = _
        rw [e1 t ht, hGζ _ (hsubr _ σ.2 (hm ht))]
    · rw [h1] at hi
      have hi' : ∀ t ∈ Dl σ', lin c t ∈ Qc k := hi
      have e0 : ∀ t, (lin c t).2 = lin (fun i => (c i).2) t := fun t =>
        lin_comp (LinearMap.snd ℝ (Rn w) (Rn v × Rn C.j)) c t
      have e1 : ∀ t ∈ Dl σ', G (lin c t) = C.Ψ (lin (fun i => (c i).2) t) := by
        intro t ht
        have := hi' t ht
        rw [hGQ _ this.1 (C.dk_sub k _ this.2), e0]
      have hm : MapsTo (lin (fun i => (c i).2)) (Dl σ') (C.dk k (3 * C.r)) := by
        intro t ht
        have := (hi' t ht).2
        rw [e0] at this
        exact ⟨this.1, this.2.trans (by linarith)⟩
      have hin2 : InjOn (lin (fun i => (c i).2)) (Dl σ') := by
        intro t ht t' ht' he
        refine hin ht ht' (Prod.ext ?_ ?_)
        · rw [(hi' t ht).1, (hi' t' ht').1]
        · rw [e0, e0, he]
      refine ⟨⟨fun i => (c i).2.1, k, fun t ht => ?_⟩, ?_, ?_, ?_⟩
      · rw [e1 t ht]
        have e2 : lin (fun i => (c i).2.1) t = (lin (fun i => (c i).2) t).1 :=
          (lin_comp (LinearMap.fst ℝ (Rn v) (Rn C.j)) (fun i => (c i).2) t).symm
        rw [e2]
        exact ⟨rfl, (hm ht).1⟩
      · exact ((C.smΨk k).comp (ContDiff.sm (contDiff_lin _) _) hm).congr e1
      · exact ((C.LLk hP k).comp (lin_LL hin2) hm).congr e1
      · refine hD.triv (fun t ht => ?_)
        change G (lin c t) ∉ Bd
        rw [e1 t ht]; exact C.Ψ_notMem (C.dk_sub k _ (hm ht))
  · obtain ⟨O, hO, hAO, hOX⟩ := hS.cov
    obtain ⟨O2, hO2, h2⟩ := C.op_lt hP (show 3 / 2 * C.r ≤ 3 * C.r by linarith)
    refine ⟨O ∪ O2, hO.union hO2, ?_, ?_⟩
    · rintro y (hy | hy)
      · exact Or.inl (hAO hy)
      · have h3 := C.img_mono (show C.r ≤ 3 * C.r by linarith) hy
        exact Or.inr ((h2 y (C.img_sub h3)).2 ⟨h3, (C.pt_mem (by linarith) hy).2.trans_lt (by linarith)⟩)
    · have hgo : ∀ z, z ∈ lin c '' L.real → G z ∈ (fun t => G (lin c t)) '' L.real := by
        rintro _ ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩
      rintro y ⟨hy, hy1 | hy2⟩
      · obtain ⟨t, ht, rfl⟩ := hOX ⟨hy, hy1⟩
        rw [← hGζ t ht]
        exact hgo _ ((hreal _).2 (Or.inl ⟨t, ht, rfl⟩))
      · obtain ⟨h3, h4⟩ := (h2 y hy).1 hy2
        obtain ⟨⟨k, hk⟩, -⟩ := C.pt_mem le_rfl h3
        have h5 : ((0, C.pt y) : Rn w × (Rn v × Rn C.j)) ∈ Qc k := ⟨rfl, hk, h4.le⟩
        have h6 := hGQ (0, C.pt y) rfl (C.dk_sub k _ h5.2)
        rw [← C.Ψ_pt h3, ← h6]
        exact hgo _ ((hreal _).2 (Or.inr ⟨k, h5⟩))

theorem W (hD : DecOK Bd Dec) (hP : ∀ k, IsCompact (P k)) (hPp : ∀ k, HPoly (P k))
    (hPc : ∀ k, Convex ℝ (P k)) (hY : IsCompact Y) {A0 : Set (Rn v × F)} (hA0 : IsCompact A0)
    (hA0Y : A0 ⊆ Y)
    (h0 : ∃ (w : ℕ) (L : Cx (Fin w)) (g : Rn w → Rn v × F), (∀ i, {i} ∈ L.faces) ∧ St0 P Y Dec L g A0)
    (hch : ∀ y ∈ Y, (∃ O ∈ 𝓝 y, Y ∩ O ⊆ A0) ∨
      ∃ C : Chart P Y Bd, C.pt y = C.w0 ∧ y ∈ C.img (3 * C.r)) :
    ∃ (w : ℕ) (L : Cx (Fin w)) (g : Rn w → Rn v × F), (∀ i, {i} ∈ L.faces) ∧ St0 P Y Dec L g Y := by
  classical
  let St : Set (Rn v × F) → Prop := fun A =>
    ∃ (w : ℕ) (L : Cx (Fin w)) (g : Rn w → Rn v × F), (∀ i, {i} ∈ L.faces) ∧ St0 P Y Dec L g A
  have hmono : ∀ A A', A' ⊆ A → St A → St A' := by
    rintro A A' hs ⟨w, L, g, h1, h2⟩
    obtain ⟨O, hO, hAO, h3⟩ := h2.cov
    exact ⟨w, L, g, h1, h2.inj, h2.maps, h2.adm, O, hO, hs.trans hAO, h3⟩
  have hstep : ∀ y ∈ Y, ∃ U ∈ 𝓝 y, ∃ Z, IsCompact Z ∧ Y ∩ U ⊆ Z ∧ ∀ A, IsCompact A → A0 ⊆ A → St A →
      St (A ∪ Z) := by
    intro y hy
    rcases hch y hy with ⟨O, hO, h1⟩ | ⟨C, h1, h2⟩
    · exact ⟨O, hO, A0, hA0, h1, fun A _ h3 h4 => by rwa [union_eq_self_of_subset_right h3]⟩
    · have hr := C.hr
      obtain ⟨O, hO, h3⟩ := C.op_lt hP (show C.r ≤ 3 * C.r by linarith)
      refine ⟨O, hO.mem_nhds ((h3 y hy).2 ⟨h2, by rw [h1]; simpa using hr⟩), C.img C.r,
        C.compact_img hP (by linarith), ?_, ?_⟩
      · rintro z ⟨hz, hzO⟩
        obtain ⟨h4, h5⟩ := (h3 z hz).1 hzO
        exact C.mem_img h4 h5.le
      · rintro A hA - ⟨w, L, g, -, h4⟩
        obtain ⟨w', L1, h, ba, h5, h6, h7⟩ := S1 C hD hP hY hA h4
        exact S2 C hD hP hPp hPc h5 h6 h7
  choose! U hU Z hZc hZU hZ using hstep
  obtain ⟨t, htY, ht⟩ := hY.elim_nhds_subcover U hU
  have key : ∀ s : Finset (Rn v × F), (∀ y ∈ s, y ∈ Y) → St (A0 ∪ ⋃ y ∈ s, Z y) ∧
      IsCompact (A0 ∪ ⋃ y ∈ s, Z y) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simpa using ⟨h0, hA0⟩
    | insert a s ha ih =>
      intro hs
      obtain ⟨h1, h2⟩ := ih (fun y hy => hs y (Finset.mem_insert_of_mem hy))
      have haY := hs a (Finset.mem_insert_self _ _)
      have h3 : A0 ∪ ⋃ y ∈ insert a s, Z y = (A0 ∪ ⋃ y ∈ s, Z y) ∪ Z a := by
        rw [Finset.set_biUnion_insert, union_comm (Z a), union_assoc]
      rw [h3]
      exact ⟨hZ a haY _ h2 subset_union_left h1, h2.union (hZc a haY)⟩
  refine hmono _ _ (fun y hy => ?_) (key t htY).1
  obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 (ht hy)
  exact Or.inr (mem_iUnion₂.2 ⟨a, ha, hZU a (htY a ha) ⟨hy, hya⟩⟩)

theorem St0.image_eq {w : ℕ} {L : Cx (Fin w)} {g : Rn w → Rn v × F} (h : St0 P Y Dec L g Y) :
    g '' L.real = Y := by
  obtain ⟨O, -, h1, h2⟩ := h.cov
  exact Subset.antisymm h.maps.image_subset (fun y hy => h2 ⟨hy, h1 hy⟩)

end P4f
end OMA368
end

noncomputable section
open Set Metric Topology Filter
open scoped ContDiff
namespace OMA368

section P5a
variable {V F E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem local_inv {f : V → V} (hf : ContDiff ℝ ∞ f) {a : V}
    (h : ∀ v, fderiv ℝ f a v = 0 → v = 0) :
    ∃ (W : Set V) (G : V → V), IsOpen W ∧ f a ∈ W ∧ ContDiffOn ℝ ∞ G W ∧
      ∀ᶠ x in 𝓝 a, G (f x) = x := by
  have hinj : Function.Injective (fderiv ℝ f a : V →ₗ[ℝ] V) :=
    (injective_iff_map_eq_zero _).2 h
  set e0 : V ≃L[ℝ] V := (LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv with he0
  have he : (e0 : V →L[ℝ] V) = fderiv ℝ f a := by ext v; rfl
  have hc : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hS : {x | fderiv ℝ f x ∈ range ((↑) : (V ≃L[ℝ] V) → V →L[ℝ] V)} ∈ 𝓝 a := by
    apply hc.continuousAt.preimage_mem_nhds
    rw [← he]; exact ContinuousLinearEquiv.nhds e0
  have hs : HasStrictFDerivAt f (e0 : V →L[ℝ] V) a := by
    rw [he]; exact hf.contDiffAt.hasStrictFDerivAt (by simp)
  set e := hs.toOpenPartialHomeomorph f with hedef
  have hee : ∀ x, e x = f x := fun x => rfl
  set S := interior {x | fderiv ℝ f x ∈ range ((↑) : (V ≃L[ℝ] V) → V →L[ℝ] V)}
  have haS : a ∈ S := mem_interior_iff_mem_nhds.2 hS
  have has : a ∈ e.source := hs.mem_toOpenPartialHomeomorph_source
  refine ⟨e.target ∩ e.symm ⁻¹' S, e.symm, e.isOpen_inter_preimage_symm isOpen_interior, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [← hee]; exact e.map_source has
    · show e.symm (f a) ∈ S
      rw [← hee, e.left_inv has]; exact haS
  · intro y hy
    have hy2 : e.symm y ∈ {x | fderiv ℝ f x ∈ range ((↑) : (V ≃L[ℝ] V) → V →L[ℝ] V)} :=
      interior_subset (s := {x | fderiv ℝ f x ∈ range ((↑) : (V ≃L[ℝ] V) → V →L[ℝ] V)}) hy.2
    obtain ⟨g, hg⟩ := hy2
    refine (e.contDiffAt_symm hy.1 (f₀' := g) ?_ ?_).contDiffWithinAt
    · rw [hg]
      exact (hf.differentiable (by simp) _).hasFDerivAt
    · exact hf.contDiffAt
  · filter_upwards [e.open_source.mem_nhds has] with x hx
    rw [← hee, e.left_inv hx]

theorem sm_inv {φ : V → F} (hφ : ContDiff ℝ ∞ φ) {P : Set V} (hP : IsCompact P)
    (hd : ∀ x ∈ P, ∀ v, fderiv ℝ φ x v = 0 → v = 0) {θ : F → V}
    (hθ : ∀ z ∈ P, θ (φ z) = z) : Sm θ (φ '' P) := by
  have himg : IsCompact (φ '' P) := hP.image hφ.continuous
  have hθc : ContinuousOn θ (φ '' P) := by
    rw [continuousOn_iff_isClosed]
    intro t ht
    refine ⟨φ '' (P ∩ t), ((hP.inter_right ht).image hφ.continuous).isClosed, ?_⟩
    ext y; constructor
    · rintro ⟨h1, z, hz, rfl⟩
      have h1' : θ (φ z) ∈ t := h1
      rw [hθ z hz] at h1'
      exact ⟨⟨z, ⟨hz, h1'⟩, rfl⟩, ⟨z, hz, rfl⟩⟩
    · rintro ⟨⟨z, ⟨hz, hzt⟩, rfl⟩, h2⟩
      refine ⟨?_, h2⟩
      show θ (φ z) ∈ t
      rw [hθ z hz]; exact hzt
  apply sm_of_local himg.isClosed
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨L0, hL0⟩ := LinearMap.exists_leftInverse_of_injective (fderiv ℝ φ a : V →ₗ[ℝ] F)
    (LinearMap.ker_eq_bot'.2 (fun v hv => hd a ha v hv))
  set L : F →L[ℝ] V := LinearMap.toContinuousLinearMap L0
  have hL : ∀ v, L (fderiv ℝ φ a v) = v := fun v => by
    have := LinearMap.congr_fun hL0 v
    exact this
  have hLφ : ContDiff ℝ ∞ (fun x => L (φ x)) := L.contDiff.comp hφ
  have hder : fderiv ℝ (fun x => L (φ x)) a = L.comp (fderiv ℝ φ a) :=
    (L.hasFDerivAt.comp a (hφ.differentiable (by simp) a).hasFDerivAt).fderiv
  obtain ⟨W, G, hWo, haW, hG, hleft⟩ := local_inv hLφ (a := a) (by
    intro v hv
    rw [hder] at hv
    have : L (fderiv ℝ φ a v) = 0 := hv
    rw [hL] at this; exact this)
  have h1 : ∀ᶠ y in 𝓝[φ '' P] (φ a), G (L (φ (θ y))) = θ y := by
    have h2 := hθc (φ a) ⟨a, ha, rfl⟩
    have h3 : Tendsto θ (𝓝[φ '' P] (φ a)) (𝓝 a) := by
      have h4 : Tendsto θ (𝓝[φ '' P] (φ a)) (𝓝 (θ (φ a))) := h2
      rwa [hθ a ha] at h4
    exact h3.eventually hleft
  rw [eventually_nhdsWithin_iff] at h1
  refine ⟨_, Filter.inter_mem h1 ((hWo.preimage L.continuous).mem_nhds haW), fun y => G (L y), ?_, ?_⟩
  · exact (hG.comp L.contDiff.contDiffOn (fun y hy => hy.2))
  · rintro y ⟨⟨z, hz, rfl⟩, h2, h3⟩
    have := h2 ⟨z, hz, rfl⟩
    rw [hθ z hz] at this
    show θ (φ z) = G (L (φ z))
    rw [this, hθ z hz]

theorem ll_imm {φ : V → F} (hφ : ContDiff ℝ ∞ φ) {P : Set V} (hP : IsCompact P)
    (hi : InjOn φ P) (hd : ∀ x ∈ P, ∀ v, fderiv ℝ φ x v = 0 → v = 0) : LL φ P := by
  apply LL.of_local hP hφ.continuous.continuousOn hi
  intro x hx
  obtain ⟨O, hO, h⟩ := LL_nhds (hφ.contDiffAt.hasStrictFDerivAt (by simp)) (hd x hx)
  exact ⟨O, hO, h.mono inter_subset_right⟩

theorem open_img {Z : Type*} [TopologicalSpace Z] {φ : Z → F} {T T1 : Set Z} {X O1 : Set F}
    (hφ : ContinuousOn φ T) (hT1 : T1 ⊆ T) (hc : IsCompact (T \ T1)) (hi : InjOn φ T)
    (hO1 : IsOpen O1) (h1 : ∀ y ∈ X, y ∈ O1 → ∃ z ∈ T, y = φ z) (h2 : ∀ z ∈ T1, φ z ∈ O1) :
    ∃ O, IsOpen O ∧ ∀ y ∈ X, (y ∈ O ↔ ∃ z ∈ T1, y = φ z) := by
  refine ⟨O1 \ φ '' (T \ T1), hO1.sdiff (hc.image_of_continuousOn (hφ.mono diff_subset)).isClosed, ?_⟩
  intro y hy; constructor
  · rintro ⟨h3, h4⟩
    obtain ⟨z, hz, rfl⟩ := h1 y hy h3
    refine ⟨z, ?_, rfl⟩
    by_contra hcon
    exact h4 ⟨z, ⟨hz, hcon⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨h2 z hz, ?_⟩
    rintro ⟨z', ⟨hz', hz''⟩, h5⟩
    have := hi hz' (hT1 hz) h5
    rw [this] at hz''; exact hz'' hz

/-- A smooth neighbourhood retraction. -/
structure Retr (X : Set E) (ρ : E → E) : Prop where
  sm : ContDiff ℝ ∞ ρ
  ex : ∃ Ω, IsOpen Ω ∧ X ⊆ Ω ∧ MapsTo ρ Ω X
  fix : ∀ x ∈ X, ρ x = x

namespace Retr
variable {X : Set E} {ρ : E → E}

theorem hd (h : Retr X ρ) (p : E) : HasFDerivAt ρ (fderiv ℝ ρ p) p :=
  (h.sm.differentiable (by simp) p).hasFDerivAt

theorem hsd (h : Retr X ρ) (p : E) : HasStrictFDerivAt ρ (fderiv ℝ ρ p) p :=
  h.sm.contDiffAt.hasStrictFDerivAt (by simp)

theorem ev (h : Retr X ρ) {p : E} (hp : p ∈ X) : ∀ᶠ x in 𝓝 p, ρ x ∈ X := by
  obtain ⟨Ω, h1, h2, h3⟩ := h.ex
  filter_upwards [h1.mem_nhds (h2 hp)] with x hx using h3 hx

theorem idem (h : Retr X ρ) {p : E} (hp : p ∈ X) (v : E) :
    fderiv ℝ ρ p (fderiv ℝ ρ p v) = fderiv ℝ ρ p v := by
  have h1 : HasFDerivAt (fun x => ρ (ρ x)) ((fderiv ℝ ρ (ρ p)).comp (fderiv ℝ ρ p)) p :=
    (h.hd (ρ p)).comp p (h.hd p)
  have h2 : HasFDerivAt (fun x => ρ (ρ x)) (fderiv ℝ ρ p) p := by
    refine (h.hd p).congr_of_eventuallyEq ?_
    filter_upwards [h.ev hp] with x hx using h.fix _ hx
  have h3 := h1.unique h2
  rw [h.fix p hp] at h3
  exact congrArg (fun L : E →L[ℝ] E => L v) h3

theorem rigid (h : Retr X ρ) {p : E} (hp : p ∈ X) : ∃ O ∈ 𝓝 p, ∀ y ∈ X, y ∈ O → ∀ a ∈ X, a ∈ O →
    fderiv ℝ ρ p (y - a) = 0 → y = a := by
  have h1 := (h.hsd p).isLittleO.def (c := 1/2) (by norm_num)
  rw [nhds_prod_eq] at h1
  obtain ⟨t, ht, h2⟩ := (Filter.mem_prod_same_iff).1 h1
  refine ⟨t, ht, fun y hy hyt a ha hat h0 => ?_⟩
  have h3 : ‖ρ y - ρ a - (fderiv ℝ ρ p) (y - a)‖ ≤ 1 / 2 * ‖y - a‖ := h2 (show (y, a) ∈ t ×ˢ t from ⟨hyt, hat⟩)
  rw [h.fix y hy, h.fix a ha, h0, sub_zero] at h3
  have h4 : ‖y - a‖ ≤ 0 := by linarith [norm_nonneg (y - a)]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h4)

theorem surj (h : Retr X ρ) {p : E} (hp : p ∈ X) {f : E → E} (hf : HasStrictFDerivAt f (fderiv ℝ ρ p) p)
    (hfp : f p = p) (hfX : ∀ᶠ x in 𝓝 p, f x ∈ X) {V : Set E} (hV : V ∈ 𝓝 p) :
    ∃ O, IsOpen O ∧ p ∈ O ∧ ∀ y ∈ X, y ∈ O → ∃ x ∈ V, y = f x := by
  obtain ⟨O1, hO1, hr⟩ := h.rigid hp
  set A := fderiv ℝ ρ p with hA
  set Ξ : E → E := fun x => f x + ((x - p) - A (x - p)) with hΞ
  have h0 : HasStrictFDerivAt (fun x : E => x - p) (ContinuousLinearMap.id ℝ E) p :=
    (hasStrictFDerivAt_id p).sub_const p
  have h1 : HasStrictFDerivAt Ξ (A + (ContinuousLinearMap.id ℝ E - A.comp (ContinuousLinearMap.id ℝ E))) p :=
    hf.add (h0.sub (A.hasStrictFDerivAt.comp p h0))
  have h1' : HasStrictFDerivAt Ξ (ContinuousLinearMap.id ℝ E) p := by
    convert h1 using 1
    ext v; simp
  have hΞp : Ξ p = p := by simp [hΞ, hfp]
  have h2 := h1'.map_nhds_eq_of_surj (by
    rw [LinearMap.range_eq_top]; exact fun x => ⟨x, rfl⟩)
  rw [hΞp] at h2
  have hfc : ContinuousAt f p := hf.continuousAt
  have h3 : {x | x ∈ V ∧ f x ∈ X ∧ f x ∈ O1} ∈ 𝓝 p := by
    have : f ⁻¹' O1 ∈ 𝓝 p := hfc.preimage_mem_nhds (by rw [hfp]; exact hO1)
    filter_upwards [hV, hfX, this] with x a b c using ⟨a, b, c⟩
  have h4 : Ξ '' {x | x ∈ V ∧ f x ∈ X ∧ f x ∈ O1} ∈ 𝓝 p := by
    rw [← h2]; exact image_mem_map h3
  obtain ⟨O, hOs, hOo, hpO⟩ := _root_.mem_nhds_iff.1 (inter_mem h4 hO1)
  refine ⟨O, hOo, hpO, fun y hy hyO => ?_⟩
  obtain ⟨⟨x, ⟨hxV, hxX, hxO⟩, hxy⟩, hyO1⟩ := hOs hyO
  refine ⟨x, hxV, hr y hy hyO1 (f x) hxX hxO ?_⟩
  have h5 : y - f x = (x - p) - A (x - p) := by rw [← hxy]; simp [hΞ]
  rw [h5, map_sub, hA, h.idem hp, sub_self]

theorem chart (h : Retr X ρ) {p : E} (hp : p ∈ X) {O : Set E} (hO : O ∈ 𝓝 p) :
    ∃ (j : ℕ) (φ : Rn j → E) (θ : E → Rn j) (R : ℝ), 0 < R ∧ ContDiff ℝ ∞ φ ∧ φ 0 = p ∧
      (∀ z, ‖z‖ ≤ R → φ z ∈ X ∧ φ z ∈ O ∧ θ (φ z) = z) ∧ Sm θ (φ '' closedBall 0 R) ∧
      ∃ O', IsOpen O' ∧ ∀ y ∈ X, (y ∈ O' ↔ ∃ z, ‖z‖ < R ∧ y = φ z) := by
  set A := fderiv ℝ ρ p with hA
  set T : Submodule ℝ E := LinearMap.range (A : E →ₗ[ℝ] E) with hT
  set ι : Rn (Module.finrank ℝ T) ≃L[ℝ] T := (Module.finBasis ℝ T).equivFunL.symm
  have hAι : ∀ z, A (ι z : E) = ι z := by
    intro z
    obtain ⟨w, hw⟩ := (ι z).2
    have hw' : A w = (ι z : E) := hw
    rw [← hw']; exact h.idem hp w
  set φ : Rn (Module.finrank ℝ T) → E := fun z => ρ (p + (ι z : E)) with hφ
  set I : Rn (Module.finrank ℝ T) →L[ℝ] E := T.subtypeL.comp (ι : Rn (Module.finrank ℝ T) →L[ℝ] T)
  have hI : ∀ z, I z = (ι z : E) := fun z => rfl
  have hφs : ContDiff ℝ ∞ φ := h.sm.comp (contDiff_const.add I.contDiff)
  have hφ0 : φ 0 = p := by simp [hφ, h.fix p hp]
  have hder : HasFDerivAt φ (A.comp I) 0 := by
    have h1 : HasFDerivAt (fun z => p + I z) I 0 := (I.hasFDerivAt).const_add p
    have h2 : HasFDerivAt ρ A (p + I 0) := by simpa using h.hd p
    exact h2.comp 0 h1
  have hdi : ∀ v, fderiv ℝ φ 0 v = 0 → v = 0 := by
    intro v hv
    rw [hder.fderiv] at hv
    have h1 : A (ι v : E) = 0 := hv
    rw [hAι] at h1
    have h2 : ι v = 0 := Subtype.ext h1
    simpa using h2
  obtain ⟨Ω, hΩ, hXΩ, hΩX⟩ := h.ex
  obtain ⟨O2, hO2, hO2o, hpO2⟩ := _root_.mem_nhds_iff.1 hO
  obtain ⟨U, hUo, hU0, hUs, -, hUi, hUd⟩ := embed_nhds hφs (P := {0}) isCompact_singleton
    (by simp) (by simpa using hdi)
    (U0 := {z | p + I z ∈ Ω} ∩ φ ⁻¹' O2)
    ((hΩ.preimage (by fun_prop)).inter (hO2o.preimage hφs.continuous))
    (by
      rintro _ rfl
      refine ⟨?_, ?_⟩
      · show p + I 0 ∈ Ω
        simpa using hXΩ hp
      · show φ 0 ∈ O2
        rw [hφ0]; exact hpO2)
  obtain ⟨R0, hR0, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hUo.mem_nhds (hU0 rfl))
  have hθ : ∀ z ∈ closedBall 0 R0, Function.invFunOn φ (closedBall 0 R0) (φ z) = z :=
    fun z hz => (hUi.mono hball).leftInvOn_invFunOn hz
  set θ := Function.invFunOn φ (closedBall 0 R0)
  have hθs : Sm θ (φ '' closedBall 0 R0) :=
    sm_inv hφs (isCompact_closedBall _ _) (fun x hx => hUd x (hball hx)) hθ
  -- local surjectivity
  have hAs : ∀ x, A (x - p) ∈ T := fun x => ⟨x - p, rfl⟩
  set κ : E → Rn (Module.finrank ℝ T) := fun x => ι.symm ⟨A (x - p), hAs x⟩ with hκ
  have hκc : Continuous κ := by
    apply ι.symm.continuous.comp
    exact Continuous.subtype_mk (A.continuous.comp (continuous_id.sub continuous_const)) _
  have hκ0 : κ p = 0 := by
    have : (⟨A (p - p), hAs p⟩ : T) = 0 := by ext; simp
    simp [hκ, this]
  have hφκ : ∀ x, φ (κ x) = ρ (p + A (x - p)) := by intro x; simp [hφ, hκ]
  have hstr : HasStrictFDerivAt (fun x => ρ (p + A (x - p))) A p := by
    have h0 : HasStrictFDerivAt (fun x : E => x - p) (ContinuousLinearMap.id ℝ E) p :=
      (hasStrictFDerivAt_id p).sub_const p
    have h1 : HasStrictFDerivAt (fun x => p + A (x - p)) (A.comp (ContinuousLinearMap.id ℝ E)) p :=
      (A.hasStrictFDerivAt.comp p h0).const_add p
    have h2 : HasStrictFDerivAt ρ A (p + A (p - p)) := by simpa using h.hsd p
    have h3 := h2.comp p h1
    convert h3 using 1
    ext v; simp [hA, h.idem hp]
  obtain ⟨O1, hO1o, hpO1, hO1⟩ := h.surj hp hstr (by simp [h.fix p hp]) (by
      have hc : Continuous (fun x => p + A (x - p)) := by fun_prop
      have : (fun x => p + A (x - p)) ⁻¹' Ω ∈ 𝓝 p := (hΩ.preimage hc).mem_nhds (by
        show p + A (p - p) ∈ Ω
        simpa using hXΩ hp)
      filter_upwards [this] with x hx using hΩX hx)
    (V := κ ⁻¹' closedBall 0 R0) (hκc.continuousAt.preimage_mem_nhds (by
      rw [hκ0]; exact closedBall_mem_nhds _ hR0))
  obtain ⟨R1, hR1, hball1⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((hO1o.preimage hφs.continuous).mem_nhds (show φ 0 ∈ O1 by rw [hφ0]; exact hpO1))
  set R := min R0 R1
  have hRR : R ≤ R0 := min_le_left _ _
  refine ⟨Module.finrank ℝ T, φ, θ, R, lt_min hR0 hR1, hφs, hφ0, ?_, ?_, ?_⟩
  · intro z hz
    have hz' : z ∈ closedBall 0 R0 := by simpa using hz.trans hRR
    have h1 := hUs (hball hz')
    exact ⟨hΩX h1.1, hO2 h1.2, hθ z hz'⟩
  · exact hθs.mono (image_mono (closedBall_subset_closedBall hRR))
  · have := open_img (φ := φ) (T := closedBall 0 R0) (T1 := ball 0 R) (X := X) (O1 := O1)
      hφs.continuous.continuousOn
      (ball_subset_closedBall.trans (closedBall_subset_closedBall hRR))
      ((isCompact_closedBall _ _).diff isOpen_ball) (hUi.mono hball) hO1o
      (fun y hy hyO => by
        obtain ⟨x, hx, rfl⟩ := hO1 y hy hyO
        exact ⟨κ x, hx, (hφκ x).symm⟩)
      (fun z hz => hball1 (by
        have : ‖z‖ < R := by simpa using hz
        simpa using (this.le.trans (min_le_right _ _))))
    obtain ⟨O', ho, h3⟩ := this
    refine ⟨O', ho, fun y hy => ?_⟩
    rw [h3 y hy]
    simp

end Retr
end P5a
end OMA368
end

noncomputable section
open Set Metric Topology Filter
open scoped ContDiff
namespace OMA368

section P5b
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

structure Pair (M0 S0 : Set E) (ρM ρS : E → E) : Prop where
  hM : Retr M0 ρM
  hS : Retr S0 ρS
  sub : S0 ⊆ M0
  cM : IsCompact M0
  cS : IsCompact S0
  comp : ∀ p ∈ S0, ∀ v, fderiv ℝ ρS p (fderiv ℝ ρM p v) = fderiv ℝ ρS p v

def Nu (ρM ρS : E → E) (p : E) : E →L[ℝ] E := fderiv ℝ ρM p - fderiv ℝ ρS p

def Tb (S0 : Set E) (ρM ρS : E → E) (R : ℝ) : Set (E × E) :=
  {x | x.1 ∈ S0 ∧ Nu ρM ρS x.1 x.2 = x.2 ∧ ‖x.2‖ ≤ R}

def Ex (ρM : E → E) (x : E × E) : E := ρM (x.1 + x.2)

namespace Pair
variable {M0 S0 : Set E} {ρM ρS : E → E}

theorem AB (h : Pair M0 S0 ρM ρS) {p : E} (hp : p ∈ S0) (v : E) :
    fderiv ℝ ρM p (fderiv ℝ ρS p v) = fderiv ℝ ρS p v := by
  have h1 : HasFDerivAt (fun x => ρM (ρS x)) ((fderiv ℝ ρM (ρS p)).comp (fderiv ℝ ρS p)) p :=
    (h.hM.hd (ρS p)).comp p (h.hS.hd p)
  have h2 : HasFDerivAt (fun x => ρM (ρS x)) (fderiv ℝ ρS p) p := by
    refine (h.hS.hd p).congr_of_eventuallyEq ?_
    filter_upwards [h.hS.ev hp] with x hx using h.hM.fix _ (h.sub hx)
  have h3 := h1.unique h2
  rw [h.hS.fix p hp] at h3
  exact congrArg (fun L : E →L[ℝ] E => L v) h3

theorem ANu (h : Pair M0 S0 ρM ρS) {p : E} (hp : p ∈ S0) (v : E) :
    fderiv ℝ ρM p (Nu ρM ρS p v) = Nu ρM ρS p v := by
  simp only [Nu, ContinuousLinearMap.sub_apply, map_sub]
  rw [h.hM.idem (h.sub hp), h.AB hp]

theorem BNu (h : Pair M0 S0 ρM ρS) {p : E} (hp : p ∈ S0) (v : E) :
    fderiv ℝ ρS p (Nu ρM ρS p v) = 0 := by
  simp only [Nu, ContinuousLinearMap.sub_apply, map_sub]
  rw [h.hS.idem hp, h.comp p hp, sub_self]

theorem NuB (h : Pair M0 S0 ρM ρS) {p : E} (hp : p ∈ S0) (v : E) :
    Nu ρM ρS p (fderiv ℝ ρS p v) = 0 := by
  simp only [Nu, ContinuousLinearMap.sub_apply]
  rw [h.hS.idem hp, h.AB hp, sub_self]

theorem Nu_idem (h : Pair M0 S0 ρM ρS) {p : E} (hp : p ∈ S0) (v : E) :
    Nu ρM ρS p (Nu ρM ρS p v) = Nu ρM ρS p v := by
  have h1 : Nu ρM ρS p (Nu ρM ρS p v) = fderiv ℝ ρM p (Nu ρM ρS p v) - fderiv ℝ ρS p (Nu ρM ρS p v) := rfl
  rw [h1, h.ANu hp, h.BNu hp, sub_zero]

theorem Nu_sm (h : Pair M0 S0 ρM ρS) : ContDiff ℝ ∞ (Nu ρM ρS) :=
  (h.hM.sm.fderiv_right (m := ∞) (by simp)).sub (h.hS.sm.fderiv_right (m := ∞) (by simp))

theorem Ex_sm (h : Pair M0 S0 ρM ρS) : ContDiff ℝ ∞ (Ex ρM) :=
  h.hM.sm.comp (contDiff_fst.add contDiff_snd)

theorem cTb (h : Pair M0 S0 ρM ρS) (R : ℝ) : IsCompact (Tb S0 ρM ρS R) := by
  have hcl : IsClosed {x : E × E | Nu ρM ρS x.1 x.2 = x.2} := by
    apply isClosed_eq
    · exact (h.Nu_sm.continuous.comp continuous_fst).clm_apply continuous_snd
    · exact continuous_snd
  have : Tb S0 ρM ρS R = (S0 ×ˢ closedBall 0 R) ∩ {x : E × E | Nu ρM ρS x.1 x.2 = x.2} := by
    ext x; simp [Tb, and_assoc, and_comm]
  rw [this]
  exact (h.cS.prod (isCompact_closedBall _ _)).inter_right hcl

theorem tube_nhds (h : Pair M0 S0 ρM ρS) {U : Set (E × E)} (hU : IsOpen U)
    (h0 : ∀ p ∈ S0, (p, (0:E)) ∈ U) : ∃ R > 0, Tb S0 ρM ρS R ⊆ U := by
  obtain ⟨u, v, hu, hv, hSu, h0v, huv⟩ := generalized_tube_lemma h.cS (isCompact_singleton (x := (0:E))) hU
    (by rintro ⟨p, q⟩ ⟨hp, hq⟩
        have : q = 0 := hq
        subst this; exact h0 p hp)
  obtain ⟨R, hR, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hv.mem_nhds (h0v rfl))
  refine ⟨R, hR, fun x hx => huv ⟨hSu hx.1, hb ?_⟩⟩
  simpa using hx.2.2

theorem tube (h : Pair M0 S0 ρM ρS) : ∃ R > 0, LL (Ex ρM) (Tb S0 ρM ρS R) ∧
    MapsTo (Ex ρM) (Tb S0 ρM ρS R) M0 ∧
    ∀ r, r ≤ R → ∃ O, IsOpen O ∧ ∀ y ∈ M0,
      (y ∈ O ↔ ∃ x ∈ {x | x ∈ Tb S0 ρM ρS R ∧ ‖x.2‖ < r}, y = Ex ρM x) := by
  set φ : E × E → E × E × E := fun x => (Ex ρM x, x.1 - ρS x.1, x.2 - Nu ρM ρS x.1 x.2) with hφ
  have hφs : ContDiff ℝ ∞ φ := h.Ex_sm.prodMk ((contDiff_fst.sub (h.hS.sm.comp contDiff_fst)).prodMk
    (contDiff_snd.sub ((h.Nu_sm.comp contDiff_fst).clm_apply contDiff_snd)))
  have hφT : ∀ x : E × E, x.1 ∈ S0 → Nu ρM ρS x.1 x.2 = x.2 → φ x = (Ex ρM x, 0, 0) := by
    intro x h1 h2
    simp only [hφ, h.hS.fix _ h1, h2, sub_self]
  have hP : IsCompact (S0 ×ˢ ({0} : Set E)) := h.cS.prod isCompact_singleton
  have hd : ∀ x ∈ S0 ×ˢ ({0} : Set E), ∀ v, fderiv ℝ φ x v = 0 → v = 0 := by
    rintro ⟨p, q⟩ ⟨hp, hq⟩ ⟨a, k⟩ hv
    have hq0 : q = 0 := hq
    subst hq0
    have hp : p ∈ S0 := hp
    have e1 : HasFDerivAt (Ex ρM) ((fderiv ℝ ρM p).comp
        (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E)) (p, (0:E)) := by
      have h1 : HasFDerivAt (fun x : E × E => x.1 + x.2)
        (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E) (p, (0:E)) :=
        hasFDerivAt_fst.add hasFDerivAt_snd
      have h2 : HasFDerivAt ρM (fderiv ℝ ρM p) ((p, (0:E)).1 + (p, (0:E)).2) := by
        simpa using h.hM.hd p
      exact h2.comp (p, (0:E)) h1
    have e2 : HasFDerivAt (fun x : E × E => x.1 - ρS x.1) (ContinuousLinearMap.fst ℝ E E -
        (fderiv ℝ ρS p).comp (ContinuousLinearMap.fst ℝ E E)) (p, (0:E)) :=
      hasFDerivAt_fst.sub ((h.hS.hd p).comp (p, (0:E)) hasFDerivAt_fst)
    have e3 : HasFDerivAt (fun x : E × E => Nu ρM ρS x.1) ((fderiv ℝ (Nu ρM ρS) p).comp
        (ContinuousLinearMap.fst ℝ E E)) (p, (0:E)) :=
      HasFDerivAt.comp (g := Nu ρM ρS) (f := Prod.fst) (p, (0:E))
        ((h.Nu_sm.differentiable (by simp) p).hasFDerivAt) hasFDerivAt_fst
    have e4 := (hasFDerivAt_snd (𝕜 := ℝ) (p := (p, (0:E)))).sub (e3.clm_apply hasFDerivAt_snd)
    have e5 := e1.prodMk (e2.prodMk e4)
    have e6 : fderiv ℝ φ (p, 0) = _ := e5.fderiv
    rw [e6] at hv
    have h1 := congrArg Prod.fst hv
    have h2 := congrArg (fun z => z.2.1) hv
    have h3 := congrArg (fun z => z.2.2) hv
    simp at h1 h2 h3
    have h2' : fderiv ℝ ρS p a = a := (sub_eq_zero.1 h2).symm
    have h3' : Nu ρM ρS p k = k := (sub_eq_zero.1 h3).symm
    have h4 : a + k = 0 := by
      have e7 : fderiv ℝ ρM p a = a := by rw [← h2', h.AB hp]
      have e8 : fderiv ℝ ρM p k = k := by rw [← h3', h.ANu hp]
      rw [← e7, ← e8]; exact h1
    have h5 : a = 0 := by
      have h6 := congrArg (fderiv ℝ ρS p) h4
      rw [map_add, map_zero, h2', ← h3', h.BNu hp, add_zero] at h6
      exact h6
    rw [h5, zero_add] at h4
    rw [h5, h4]; rfl
  have hi : InjOn φ (S0 ×ˢ ({0} : Set E)) := by
    rintro ⟨p, q⟩ ⟨hp, hq⟩ ⟨p', q'⟩ ⟨hp', hq'⟩ he
    have hq0 : q = 0 := hq
    have hq0' : q' = 0 := hq'
    subst hq0 hq0'
    have := congrArg Prod.fst he
    simp only [hφ, Ex, add_zero] at this
    rw [h.hM.fix p (h.sub hp), h.hM.fix p' (h.sub hp')] at this
    rw [this]
  obtain ⟨Ω, hΩ, hMΩ, hΩM⟩ := h.hM.ex
  obtain ⟨U, hUo, hPU, hUs, -, hUi, hUd⟩ := embed_nhds hφs hP hi hd
    (U0 := {x : E × E | x.1 + x.2 ∈ Ω}) (hΩ.preimage (by fun_prop)) (by
      rintro ⟨p, q⟩ ⟨hp, hq⟩
      have hq0 : q = 0 := hq
      subst hq0
      show p + 0 ∈ Ω
      rw [add_zero]; exact hMΩ (h.sub hp))
  obtain ⟨R0, hR0, hR0U⟩ := h.tube_nhds hUo (fun p hp => hPU ⟨hp, rfl⟩)
  have hLLφ : LL φ (Tb S0 ρM ρS R0) := ll_imm hφs (h.cTb R0) (hUi.mono hR0U) (fun x hx => hUd x (hR0U hx))
  have hLL : LL (Ex ρM) (Tb S0 ρM ρS R0) := by
    obtain ⟨c, hc, h1⟩ := hLLφ
    refine ⟨c, hc, fun x hx y hy => (h1 x hx y hy).trans ?_⟩
    rw [hφT x hx.1 hx.2.1, hφT y hy.1 hy.2.1]
    simp [Prod.norm_def]
  have hmaps : MapsTo (Ex ρM) (Tb S0 ρM ρS R0) M0 := fun x hx => hΩM (hUs (hR0U hx))
  -- local surjectivity
  have hsurj : ∀ p ∈ S0, ∃ O, IsOpen O ∧ p ∈ O ∧ ∀ y ∈ M0, y ∈ O → ∃ x ∈ Tb S0 ρM ρS R0, y = Ex ρM x := by
    intro p hp
    set g : E → E := fun x => Nu ρM ρS (ρS x) (x - ρS x) with hg
    have hgs : ContDiff ℝ ∞ g := (h.Nu_sm.comp h.hS.sm).clm_apply (contDiff_id.sub h.hS.sm)
    have hgp : g p = 0 := by simp [hg, h.hS.fix p hp]
    have hg' : HasFDerivAt g (Nu ρM ρS p - (Nu ρM ρS p).comp (fderiv ℝ ρS p)) p := by
      have e1 : HasFDerivAt (fun x => Nu ρM ρS (ρS x)) ((fderiv ℝ (Nu ρM ρS) (ρS p)).comp (fderiv ℝ ρS p)) p :=
        ((h.Nu_sm.differentiable (by simp) (ρS p)).hasFDerivAt).comp p (h.hS.hd p)
      have e2 : HasFDerivAt (fun x => x - ρS x) (ContinuousLinearMap.id ℝ E - fderiv ℝ ρS p) p :=
        (hasFDerivAt_id p).sub (h.hS.hd p)
      have e3 := e1.clm_apply e2
      convert e3 using 1
      ext v; simp [h.hS.fix p hp]
    set f : E → E := fun x => ρM (ρS x + g x) with hf
    have hfs : ContDiff ℝ ∞ f := h.hM.sm.comp (h.hS.sm.add hgs)
    have hf' : HasFDerivAt f (fderiv ℝ ρM p) p := by
      have e1 := (h.hS.hd p).add hg'
      have e2 : HasFDerivAt ρM (fderiv ℝ ρM p) (ρS p + g p) := by
        rw [hgp, h.hS.fix p hp, add_zero]; exact h.hM.hd p
      have e3 : HasFDerivAt f _ p := e2.comp p e1
      refine e3.congr_fderiv ?_
      ext v
      show fderiv ℝ ρM p (fderiv ℝ ρS p v + (Nu ρM ρS p v - Nu ρM ρS p (fderiv ℝ ρS p v))) = fderiv ℝ ρM p v
      rw [h.NuB hp, sub_zero, map_add, h.AB hp, h.ANu hp]
      simp [Nu]
    have hf'' : HasStrictFDerivAt f (fderiv ℝ ρM p) p := by
      have := hfs.contDiffAt.hasStrictFDerivAt (x := p) (by simp)
      rwa [hf'.fderiv] at this
    have hcont : Continuous (fun x => ρS x + g x) := (h.hS.sm.add hgs).continuous
    have hpt : ρS p + g p = p := by rw [hgp, h.hS.fix p hp, add_zero]
    obtain ⟨O, h1, h2, h3⟩ := h.hM.surj (h.sub hp) hf'' (by simp only [hf]; rw [hpt, h.hM.fix p (h.sub hp)])
      (by
        have : (fun x => ρS x + g x) ⁻¹' Ω ∈ 𝓝 p := (hΩ.preimage hcont).mem_nhds (by
          show ρS p + g p ∈ Ω
          rw [hpt]; exact hMΩ (h.sub hp))
        filter_upwards [this] with x hx using hΩM hx)
      (V := {x | ρS x ∈ S0 ∧ ‖g x‖ ≤ R0}) (by
        have : g ⁻¹' closedBall 0 R0 ∈ 𝓝 p := hgs.continuous.continuousAt.preimage_mem_nhds (by
          rw [hgp]; exact closedBall_mem_nhds _ hR0)
        filter_upwards [h.hS.ev hp, this] with x hx hx2
        exact ⟨hx, by simpa using hx2⟩)
    refine ⟨O, h1, h2, fun y hy hyO => ?_⟩
    obtain ⟨x, ⟨hx1, hx2⟩, rfl⟩ := h3 y hy hyO
    exact ⟨(ρS x, g x), ⟨hx1, h.Nu_idem hx1 _, hx2⟩, rfl⟩
  choose! Op hOp1 hOp2 hOp3 using hsurj
  set N : Set E := ⋃ p ∈ S0, Op p with hN
  have hNo : IsOpen N := isOpen_biUnion hOp1
  obtain ⟨R1, hR1, hR1N⟩ := h.tube_nhds (hNo.preimage h.Ex_sm.continuous) (fun p hp => by
    show Ex ρM (p, 0) ∈ N
    have : Ex ρM (p, 0) = p := by simp [Ex, h.hM.fix p (h.sub hp)]
    rw [this]
    exact mem_biUnion hp (hOp2 p hp))
  have hss : Tb S0 ρM ρS (min R0 R1) ⊆ Tb S0 ρM ρS R0 := fun x hx =>
    ⟨hx.1, hx.2.1, hx.2.2.trans (min_le_left _ _)⟩
  refine ⟨min R0 R1, lt_min hR0 hR1, hLL.mono hss, hmaps.mono_left hss, fun r hr => ?_⟩
  obtain ⟨O, hO, h1⟩ := open_img (φ := Ex ρM) (T := Tb S0 ρM ρS R0)
    (T1 := {x | x ∈ Tb S0 ρM ρS (min R0 R1) ∧ ‖x.2‖ < r}) (X := M0) (O1 := N)
    h.Ex_sm.continuous.continuousOn (fun x hx => hss hx.1) (by
      have : Tb S0 ρM ρS R0 \ {x | x ∈ Tb S0 ρM ρS (min R0 R1) ∧ ‖x.2‖ < r} =
          Tb S0 ρM ρS R0 ∩ {x | r ≤ ‖x.2‖} := by
        ext x; constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          by_contra hcon
          have hcon' : ‖x.2‖ < r := not_le.1 hcon
          exact h2 ⟨⟨h1.1, h1.2.1, hcon'.le.trans hr⟩, hcon'⟩
        · rintro ⟨h1, h2⟩
          have h2' : r ≤ ‖x.2‖ := h2
          exact ⟨h1, fun h3 => absurd h3.2 (not_lt.2 h2')⟩
      rw [this]
      exact (h.cTb R0).inter_right (isClosed_le continuous_const (by fun_prop)))
    hLL.injOn hNo
    (fun y hy hyN => by
      obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 hyN
      exact hOp3 p hp y hy hyp)
    (fun z hz => hR1N ⟨hz.1.1, hz.1.2.1, hz.1.2.2.trans (min_le_right _ _)⟩)
  exact ⟨O, hO, h1⟩

end Pair
end P5b
end OMA368
end

noncomputable section
open Set Metric Topology Filter
open scoped ContDiff
namespace OMA368

section P5c
variable {V F E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem Sm.clmComp {f g : V → E →L[ℝ] E} {S : Set V} (hf : Sm f S) (hg : Sm g S) :
    Sm (fun x => (f x).comp (g x)) S := by
  obtain ⟨φ, h1, h2⟩ := hf
  obtain ⟨ψ, h3, h4⟩ := hg
  exact ⟨fun x => (φ x).comp (ψ x), h1.clm_comp h3, fun x hx => by
    show (f x).comp (g x) = (φ x).comp (ψ x)
    rw [h2 hx, h4 hx]⟩

theorem Sm.clmApp {f : V → E →L[ℝ] E} {g : V → E} {S : Set V} (hf : Sm f S) (hg : Sm g S) :
    Sm (fun x => f x (g x)) S := by
  obtain ⟨φ, h1, h2⟩ := hf
  obtain ⟨ψ, h3, h4⟩ := hg
  exact ⟨fun x => φ x (ψ x), h1.clm_apply h3, fun x hx => by
    show f x (g x) = φ x (ψ x)
    rw [h2 hx, h4 hx]⟩

/-- normalization -/
def nrmz (x : E) : E := ‖x‖⁻¹ • x

theorem nrmz_norm {x : E} (hx : x ≠ 0) : ‖nrmz x‖ = 1 := by
  have : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  simp [nrmz, norm_smul, this]

theorem nrmz_one {x : E} (hx : ‖x‖ = 1) : nrmz x = x := by simp [nrmz, hx]

theorem nrmz_smul {x : E} {c : ℝ} (hc : 0 < c) : nrmz (c • x) = nrmz x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  simp only [nrmz, norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul]
  congr 1; field_simp

theorem nrmz_sm {S : Set E} (hS : IsClosed S) (h0 : (0:E) ∉ S) : Sm (nrmz : E → E) S := by
  apply sm_of_local hS
  intro x hx
  have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
  refine ⟨{x | x ≠ 0}, isOpen_ne.mem_nhds hx0, nrmz, ?_, fun _ _ => rfl⟩
  intro y hy
  have hy0 : y ≠ 0 := hy
  have h1 : ContDiffAt ℝ ∞ (fun x : E => ‖x‖) y := contDiffAt_norm ℝ hy0
  exact ((h1.inv (norm_ne_zero_iff.2 hy0)).smul contDiffAt_id).contDiffWithinAt

theorem Sm.nrmz {f : V → E} {S : Set V} (hf : Sm f S) (hS : IsCompact S) (h0 : ∀ x ∈ S, f x ≠ 0) :
    Sm (fun x => nrmz (f x)) S := by
  have hc : IsCompact (f '' S) := hS.image_of_continuousOn hf.continuousOn
  refine Sm.comp (T := f '' S) (nrmz_sm hc.isClosed ?_) hf (mapsTo_image f S)
  rintro ⟨x, hx, h⟩
  exact h0 x hx h

theorem Sm.clmInv {f : V → E →L[ℝ] E} {S : Set V} (hf : Sm f S) (hS : IsCompact S)
    (h0 : ∀ x ∈ S, ∀ v, f x v = 0 → v = 0) :
    Sm (fun x => ContinuousLinearMap.inverse (f x)) S := by
  have hc : IsCompact (f '' S) := hS.image_of_continuousOn hf.continuousOn
  refine Sm.comp (T := f '' S) (g := ContinuousLinearMap.inverse) ?_ hf (mapsTo_image f S)
  apply sm_of_local hc.isClosed
  rintro _ ⟨x, hx, rfl⟩
  have hinj : Function.Injective (f x : E →ₗ[ℝ] E) := (injective_iff_map_eq_zero _).2 (h0 x hx)
  set e0 : E ≃L[ℝ] E := (LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv
  have he : (e0 : E →L[ℝ] E) = f x := by ext v; rfl
  refine ⟨range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E), ?_, ContinuousLinearMap.inverse, ?_, fun _ _ => rfl⟩
  · rw [← he]; exact ContinuousLinearEquiv.nhds e0
  · rintro _ ⟨g, rfl⟩
    exact (contDiffAt_map_inverse g).contDiffWithinAt

theorem inverse_app {f : E →L[ℝ] E} (h0 : ∀ v, f v = 0 → v = 0) (v : E) :
    f (ContinuousLinearMap.inverse f v) = v ∧ ContinuousLinearMap.inverse f (f v) = v := by
  have hinj : Function.Injective (f : E →ₗ[ℝ] E) := (injective_iff_map_eq_zero _).2 h0
  set e0 : E ≃L[ℝ] E := (LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv
  have he : (e0 : E →L[ℝ] E) = f := by ext v; rfl
  rw [← he, ContinuousLinearMap.inverse_equiv]
  exact ⟨e0.apply_symm_apply v, e0.symm_apply_apply v⟩

/-- Kato transport between two projectors. -/
def Zk (P Q : E →L[ℝ] E) : E →L[ℝ] E := P.comp Q + (1 - P).comp (1 - Q)

theorem Zk_self {P : E →L[ℝ] E} (hP : ∀ v, P (P v) = P v) (v : E) : Zk P P v = v := by
  simp [Zk, hP]

theorem Zk_comm {P Q : E →L[ℝ] E} (hP : ∀ v, P (P v) = P v) (hQ : ∀ v, Q (Q v) = Q v) (v : E) :
    P (Zk P Q v) = Zk P Q (Q v) := by
  simp [Zk, hP, hQ]

theorem Zk_inj {P Q : E →L[ℝ] E} (hQ : ∀ v, Q (Q v) = Q v)
    (h : ‖P - Q‖ * (2 * ‖Q‖ + 1) < 1) (v : E) (hv : Zk P Q v = 0) : v = 0 := by
  have h1 : Zk P Q v = v + (P - Q) (2 • Q v - v) := by
    simp only [Zk, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, map_sub, two_smul, map_add, hQ]
    abel
  rw [h1] at hv
  have h2 : v = -((P - Q) (2 • Q v - v)) := eq_neg_of_add_eq_zero_left hv
  have h3 : ‖v‖ ≤ ‖P - Q‖ * (2 * ‖Q‖ + 1) * ‖v‖ := by
    calc ‖v‖ = ‖(P - Q) (2 • Q v - v)‖ := by conv_lhs => rw [h2, norm_neg]
      _ ≤ ‖P - Q‖ * ‖2 • Q v - v‖ := (P - Q).le_opNorm _
      _ ≤ ‖P - Q‖ * (2 * (‖Q‖ * ‖v‖) + ‖v‖) := by
          gcongr
          refine (norm_sub_le _ _).trans ?_
          gcongr
          rw [two_smul, two_mul]
          exact (norm_add_le _ _).trans (add_le_add (Q.le_opNorm _) (Q.le_opNorm _))
      _ = _ := by ring
  by_contra hne
  have : 0 < ‖v‖ := norm_pos_iff.2 hne
  nlinarith

variable {v : ℕ}

def zz (N i : ℕ) (q b : Rn v) : Rn v := q + ((i:ℝ) / N) • (b - q)

def Tr (Pi : Rn v → E →L[ℝ] E) (N : ℕ) : ℕ → Rn v → Rn v → E →L[ℝ] E
  | 0, _, _ => 1
  | i+1, q, b => (Zk (Pi (zz N (i+1) q b)) (Pi (zz N i q b))).comp (Tr Pi N i q b)

theorem zz_mem {N i : ℕ} (hi : i ≤ N) {ρ : Finset (Fin v)} {q b : Rn v} (hq : q ∈ Dl ρ) (hb : b ∈ Dl ρ) :
    zz N i q b ∈ Dl ρ := by
  have h0 : (0:ℝ) ≤ (i:ℝ) / N := by positivity
  have h1 : (i:ℝ) / N ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hi) (by positivity)
  have := (convex_Dl ρ) hq hb (a := 1 - (i:ℝ)/N) (b := (i:ℝ)/N) (by linarith) h0 (by ring)
  convert this using 1
  simp only [zz, smul_sub, sub_smul, one_smul]; abel

theorem dl_dist {ρ : Finset (Fin v)} {q b : Rn v} (hq : q ∈ Dl ρ) (hb : b ∈ Dl ρ) : ‖b - q‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  have h1 := Dl_le_one hq i
  have h2 := Dl_le_one hb i
  have h3 := hq.1 i
  have h4 := hb.1 i
  constructor <;> linarith

theorem transport (K : Cx (Fin v)) (Pi : Rn v → E →L[ℝ] E) (hs : ∀ σ ∈ K.faces, Sm Pi (Dl σ))
    (hP : ∀ b ∈ K.real, ∀ u, Pi b (Pi b u) = Pi b u) :
    ∃ R Ri : Rn v → E → Rn v → E, (∀ q ∈ K.real, ∀ u, ‖u‖ = 1 → R q u q = u) ∧ ∀ ρ ∈ K.faces,
      (∀ q ∈ Dl ρ, ∀ b ∈ Dl ρ, ∀ u, Pi q u = u → ‖u‖ = 1 →
        Pi b (R q u b) = R q u b ∧ ‖R q u b‖ = 1 ∧ Ri q (R q u b) b = u) ∧
      (∀ q ∈ Dl ρ, ∀ b ∈ Dl ρ, ∀ w, Pi b w = w → ‖w‖ = 1 →
        Pi q (Ri q w b) = Ri q w b ∧ ‖Ri q w b‖ = 1 ∧ R q (Ri q w b) b = w) ∧
      Sm (fun x : (Rn v × E) × Rn v => R x.1.1 x.1.2 x.2)
        {x | x.1.1 ∈ Dl ρ ∧ x.2 ∈ Dl ρ ∧ Pi x.1.1 x.1.2 = x.1.2 ∧ ‖x.1.2‖ = 1} ∧
      Sm (fun x : (Rn v × E) × Rn v => Ri x.1.1 x.1.2 x.2)
        {x | x.1.1 ∈ Dl ρ ∧ x.2 ∈ Dl ρ ∧ Pi x.2 x.1.2 = x.1.2 ∧ ‖x.1.2‖ = 1} := by
  -- choice of N
  obtain ⟨a, ha, hN⟩ := fin_ub (ι := {σ // σ ∈ K.faces}) (p := fun σ a => ∀ N : ℕ, a ≤ N → 0 < N →
      ∀ z ∈ Dl σ.1, ∀ z' ∈ Dl σ.1, ‖z' - z‖ ≤ 1 / N → ‖Pi z' - Pi z‖ * (2 * ‖Pi z‖ + 1) < 1)
    (fun i a b hab h N hbN => h N (hab.trans hbN)) (by
      rintro ⟨σ, hσ⟩
      obtain ⟨C, hC, h1⟩ := (hs σ hσ).lip (isCompact_Dl σ)
      obtain ⟨B, hB⟩ := ((isCompact_Dl σ).image_of_continuousOn (hs σ hσ).continuousOn).isBounded.subset_closedBall 0
      refine ⟨C * (2 * |B| + 1) + 1, by positivity, fun N hN hN0 z hz z' hz' hzz => ?_⟩
      have h2 : ‖Pi z‖ ≤ |B| := by
        have := hB ⟨z, hz, rfl⟩
        have h3 : ‖Pi z‖ ≤ B := by simpa using this
        exact h3.trans (le_abs_self _)
      have hN0' : (0:ℝ) < N := by exact_mod_cast hN0
      calc ‖Pi z' - Pi z‖ * (2 * ‖Pi z‖ + 1) ≤ (C * (1 / N)) * (2 * |B| + 1) := by
            gcongr
            exact (h1 z' hz' z hz).trans (by gcongr)
        _ = C * (2 * |B| + 1) / N := by ring
        _ < 1 := by rw [div_lt_one hN0']; linarith)
  obtain ⟨N, hN1⟩ := exists_nat_ge (max a 1)
  have haN : a ≤ N := (le_max_left _ _).trans hN1
  have hN0 : 0 < N := by
    have : (1:ℝ) ≤ N := (le_max_right _ _).trans hN1
    exact_mod_cast this
  have hN0' : (0:ℝ) < N := by exact_mod_cast hN0
  have hPD : ∀ ρ ∈ K.faces, ∀ z ∈ Dl ρ, ∀ u, Pi z (Pi z u) = Pi z u := fun ρ hρ z hz =>
    hP z (mem_real hρ hz)
  have hstep : ∀ ρ ∈ K.faces, ∀ q ∈ Dl ρ, ∀ b ∈ Dl ρ, ∀ i, i + 1 ≤ N → ∀ u,
      Zk (Pi (zz N (i+1) q b)) (Pi (zz N i q b)) u = 0 → u = 0 := by
    intro ρ hρ q hq b hb i hi u hu
    have m1 := zz_mem (N := N) (i := i) (by omega) hq hb
    have m2 := zz_mem (N := N) (i := i+1) hi hq hb
    refine Zk_inj (hPD ρ hρ _ m1) (hN ⟨ρ, hρ⟩ N haN hN0 _ m1 _ m2 ?_) u hu
    have : zz N (i+1) q b - zz N i q b = ((1:ℝ)/N) • (b - q) := by
      simp only [zz]
      rw [add_sub_add_left_eq_sub, ← sub_smul]
      congr 1; push_cast; ring
    rw [this, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (dl_dist hq hb)
  have hinj : ∀ ρ ∈ K.faces, ∀ q ∈ Dl ρ, ∀ b ∈ Dl ρ, ∀ i, i ≤ N → ∀ u, Tr Pi N i q b u = 0 → u = 0 := by
    intro ρ hρ q hq b hb i
    induction i with
    | zero => intro _ u hu; simpa [Tr] using hu
    | succ i ih =>
      intro hi u hu
      have h1 : Zk (Pi (zz N (i+1) q b)) (Pi (zz N i q b)) (Tr Pi N i q b u) = 0 := hu
      exact ih (by omega) u (hstep ρ hρ q hq b hb i hi _ h1)
  have z0 : ∀ q b : Rn v, zz N 0 q b = q := by intro q b; simp [zz]
  have zN : ∀ q b : Rn v, zz N N q b = b := by
    intro q b; simp [zz, hN0'.ne']
  have hcomm : ∀ ρ ∈ K.faces, ∀ q ∈ Dl ρ, ∀ b ∈ Dl ρ, ∀ i, i ≤ N → ∀ u,
      Pi (zz N i q b) (Tr Pi N i q b u) = Tr Pi N i q b (Pi q u) := by
    intro ρ hρ q hq b hb i
    induction i with
    | zero => intro _ u; simp [Tr, z0]
    | succ i ih =>
      intro hi u
      have m1 := zz_mem (N := N) (i := i) (by omega) hq hb
      have m2 := zz_mem (N := N) (i := i+1) hi hq hb
      show Pi (zz N (i+1) q b) (Zk (Pi (zz N (i+1) q b)) (Pi (zz N i q b)) (Tr Pi N i q b u)) =
        Zk (Pi (zz N (i+1) q b)) (Pi (zz N i q b)) (Tr Pi N i q b (Pi q u))
      rw [Zk_comm (hPD ρ hρ _ m2) (hPD ρ hρ _ m1), ih (by omega)]
  have hself : ∀ q ∈ K.real, ∀ i u, Tr Pi N i q q u = u := by
    intro q hq i
    induction i with
    | zero => intro u; simp [Tr]
    | succ i ih =>
      intro u
      have h1 : ∀ i, zz N i q q = q := by intro i; simp [zz]
      show Zk (Pi (zz N (i+1) q q)) (Pi (zz N i q q)) (Tr Pi N i q q u) = u
      rw [h1, h1, Zk_self (hP q hq), ih]
  have hsm : ∀ ρ ∈ K.faces, ∀ i, i ≤ N → Sm (fun x : Rn v × Rn v => Tr Pi N i x.1 x.2) (Dl ρ ×ˢ Dl ρ) := by
    intro ρ hρ i
    have hz : ∀ i, i ≤ N → Sm (fun x : Rn v × Rn v => Pi (zz N i x.1 x.2)) (Dl ρ ×ˢ Dl ρ) := by
      intro i hi
      refine Sm.comp (hs ρ hρ) (ContDiff.sm ?_ _) (fun x hx => zz_mem hi hx.1 hx.2)
      unfold zz; fun_prop
    induction i with
    | zero => intro _; exact ContDiff.sm contDiff_const _
    | succ i ih =>
      intro hi
      have h1 := hz (i+1) hi
      have h2 := hz i (by omega)
      have hone : Sm (fun x : Rn v × Rn v => (1 : E →L[ℝ] E)) (Dl ρ ×ˢ Dl ρ) := ContDiff.sm contDiff_const _
      exact (((h1.clmComp h2).add ((hone.sub h1).clmComp (hone.sub h2)))).clmComp (ih (by omega))
  have hne : ∀ u : E, ‖u‖ = 1 → u ≠ 0 := by
    rintro u hu rfl; simp at hu
  have hinv0 : ∀ ρ ∈ K.faces, ∀ q ∈ Dl ρ, ∀ b ∈ Dl ρ, ∀ u,
      (Tr Pi N N q b).inverse u = 0 → u = 0 := by
    intro ρ hρ q hq b hb u hu
    have := (inverse_app (hinj ρ hρ q hq b hb N le_rfl) u).1
    rw [hu, map_zero] at this; exact this.symm
  refine ⟨fun q u b => nrmz (Tr Pi N N q b u), fun q w b => nrmz ((Tr Pi N N q b).inverse w), ?_, ?_⟩
  · intro q hq u hu
    show nrmz (Tr Pi N N q q u) = u
    rw [hself q hq, nrmz_one hu]
  intro ρ hρ
  have cS : IsCompact {x : (Rn v × E) × Rn v | x.1.1 ∈ Dl ρ ∧ x.2 ∈ Dl ρ ∧ ‖x.1.2‖ = 1} := by
    have : {x : (Rn v × E) × Rn v | x.1.1 ∈ Dl ρ ∧ x.2 ∈ Dl ρ ∧ ‖x.1.2‖ = 1} =
        (Dl ρ ×ˢ sphere (0:E) 1) ×ˢ Dl ρ := by
      ext x; simp only [mem_setOf_eq, mem_prod, mem_sphere_zero_iff_norm]; tauto
    rw [this]
    exact ((isCompact_Dl ρ).prod (isCompact_sphere _ _)).prod (isCompact_Dl ρ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq b hb u hu hu1
    have h1 : Tr Pi N N q b u ≠ 0 := fun h => hne u hu1 (hinj ρ hρ q hq b hb N le_rfl u h)
    have h1' : 0 < ‖Tr Pi N N q b u‖⁻¹ := inv_pos.2 (norm_pos_iff.2 h1)
    refine ⟨?_, nrmz_norm h1, ?_⟩
    · show Pi b (‖Tr Pi N N q b u‖⁻¹ • Tr Pi N N q b u) = ‖Tr Pi N N q b u‖⁻¹ • Tr Pi N N q b u
      have := hcomm ρ hρ q hq b hb N le_rfl u
      rw [zN, hu] at this
      rw [map_smul, this]
    · show nrmz ((Tr Pi N N q b).inverse (‖Tr Pi N N q b u‖⁻¹ • Tr Pi N N q b u)) = u
      rw [map_smul, (inverse_app (hinj ρ hρ q hq b hb N le_rfl) u).2, nrmz_smul h1', nrmz_one hu1]
  · intro q hq b hb w hw hw1
    set u := (Tr Pi N N q b).inverse w with hu
    have hTu : Tr Pi N N q b u = w := (inverse_app (hinj ρ hρ q hq b hb N le_rfl) w).1
    have h1 : u ≠ 0 := fun h => hne w hw1 (hinv0 ρ hρ q hq b hb w h)
    have h1' : 0 < ‖u‖⁻¹ := inv_pos.2 (norm_pos_iff.2 h1)
    have hPu : Pi q u = u := by
      have := hcomm ρ hρ q hq b hb N le_rfl u
      rw [zN, hTu, hw] at this
      have h2 : Tr Pi N N q b (Pi q u - u) = 0 := by rw [map_sub, ← this, hTu, sub_self]
      exact sub_eq_zero.1 (hinj ρ hρ q hq b hb N le_rfl _ h2)
    refine ⟨?_, nrmz_norm h1, ?_⟩
    · show Pi q (‖u‖⁻¹ • u) = ‖u‖⁻¹ • u
      rw [map_smul, hPu]
    · show nrmz (Tr Pi N N q b (‖u‖⁻¹ • u)) = w
      rw [map_smul, hTu, nrmz_smul h1', nrmz_one hw1]
  · have hT : Sm (fun x : (Rn v × E) × Rn v => Tr Pi N N x.1.1 x.2)
        {x | x.1.1 ∈ Dl ρ ∧ x.2 ∈ Dl ρ ∧ ‖x.1.2‖ = 1} :=
      Sm.comp (g := fun y : Rn v × Rn v => Tr Pi N N y.1 y.2) (f := fun x : (Rn v × E) × Rn v => (x.1.1, x.2))
        (hsm ρ hρ N le_rfl) (ContDiff.sm (by fun_prop) _) (fun x hx => ⟨hx.1, hx.2.1⟩)
    have h1 := (hT.clmApp (ContDiff.sm (f := fun x : (Rn v × E) × Rn v => x.1.2) (by fun_prop) _)).nrmz cS
      (fun x hx h => hne _ hx.2.2 (hinj ρ hρ _ hx.1 _ hx.2.1 N le_rfl _ h))
    exact h1.mono (fun x hx => ⟨hx.1, hx.2.1, hx.2.2.2⟩)
  · have hT : Sm (fun x : (Rn v × E) × Rn v => (Tr Pi N N x.1.1 x.2).inverse)
        {x | x.1.1 ∈ Dl ρ ∧ x.2 ∈ Dl ρ ∧ ‖x.1.2‖ = 1} :=
      Sm.comp (g := fun y : Rn v × Rn v => (Tr Pi N N y.1 y.2).inverse) (f := fun x : (Rn v × E) × Rn v => (x.1.1, x.2))
        ((hsm ρ hρ N le_rfl).clmInv ((isCompact_Dl ρ).prod (isCompact_Dl ρ))
          (fun x hx => hinj ρ hρ _ hx.1 _ hx.2 N le_rfl)) (ContDiff.sm (by fun_prop) _) (fun x hx => ⟨hx.1, hx.2.1⟩)
    have h1 := (hT.clmApp (ContDiff.sm (f := fun x : (Rn v × E) × Rn v => x.1.2) (by fun_prop) _)).nrmz cS
      (fun x hx h => hne _ hx.2.2 (hinv0 ρ hρ _ hx.1 _ hx.2.1 _ h))
    exact h1.mono (fun x hx => ⟨hx.1, hx.2.1, hx.2.2.2⟩)

end P5c
end OMA368
end

noncomputable section
open Set Metric Topology Filter
open scoped ContDiff InnerProductSpace
namespace OMA368

section P6a
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem Sm.inv {f : V → ℝ} {S : Set V} (hf : Sm f S) (hS : IsCompact S) (h0 : ∀ x ∈ S, f x ≠ 0) :
    Sm (fun x => (f x)⁻¹) S := by
  have hc : IsCompact (f '' S) := hS.image_of_continuousOn hf.continuousOn
  refine Sm.comp (T := f '' S) (g := fun x : ℝ => x⁻¹) ?_ hf (mapsTo_image f S)
  apply sm_of_local hc.isClosed
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨{y | y ≠ 0}, isOpen_ne.mem_nhds (h0 x hx), fun y => y⁻¹, ?_, fun _ _ => rfl⟩
  exact fun y hy => (contDiffAt_inv ℝ hy).contDiffWithinAt

theorem relopen {X : Type*} [TopologicalSpace X] {S Y : Set X} (h : ∀ y ∈ S, S ∈ 𝓝[Y] y) :
    ∃ O, IsOpen O ∧ ∀ y ∈ Y, (y ∈ O ↔ y ∈ S) := by
  have : ∀ y ∈ S, ∃ u, IsOpen u ∧ y ∈ u ∧ u ∩ Y ⊆ S := fun y hy => mem_nhdsWithin.1 (h y hy)
  choose! u h1 h2 h3 using this
  refine ⟨⋃ y ∈ S, u y, isOpen_biUnion h1, fun y hy => ⟨fun h => ?_, fun h => mem_biUnion h (h2 y h)⟩⟩
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 h
  exact h3 z hz ⟨hyz, hy⟩

variable {n q : ℕ}

def Sph (P : Fin q → Set (Rn n)) (Pi : Rn n → E →L[ℝ] E) : Set (Rn n × E) :=
  {y | (∃ k, y.1 ∈ P k) ∧ Pi y.1 y.2 = y.2 ∧ ‖y.2‖ = 1}

theorem Sph_compact {P : Fin q → Set (Rn n)} {Pi : Rn n → E →L[ℝ] E} (hP : ∀ k, IsCompact (P k))
    (hs : ∀ k, Sm Pi (P k)) : IsCompact (Sph P Pi) := by
  have : Sph P Pi = ⋃ k, {y | y.1 ∈ P k ∧ Pi y.1 y.2 = y.2 ∧ ‖y.2‖ = 1} := by
    ext y; simp [Sph]
  rw [this]
  refine isCompact_iUnion (fun k => ?_)
  obtain ⟨φ, h1, h2⟩ := hs k
  have : {y : Rn n × E | y.1 ∈ P k ∧ Pi y.1 y.2 = y.2 ∧ ‖y.2‖ = 1} =
      (P k ×ˢ sphere (0:E) 1) ∩ {y | φ y.1 y.2 = y.2} := by
    ext y; simp only [mem_setOf_eq, mem_inter_iff, mem_prod, mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨⟨a, c⟩, by rw [← h2 a]; exact b⟩
    · rintro ⟨⟨a, c⟩, b⟩; exact ⟨a, by rw [h2 a]; exact b, c⟩
  rw [this]
  exact ((hP k).prod (isCompact_sphere _ _)).inter_right
    (isClosed_eq ((h1.continuous.comp continuous_fst).clm_apply continuous_snd) continuous_snd)

theorem Sph_chart {P : Fin q → Set (Rn n)} {Pi : Rn n → E →L[ℝ] E} (hP : ∀ k, IsCompact (P k))
    (hs : ∀ k, Sm Pi (P k)) (hid : ∀ k, ∀ x ∈ P k, ∀ u, Pi x (Pi x u) = Pi x u)
    {y0 : Rn n × E} (hy0 : y0 ∈ Sph P Pi) :
    ∃ C : Chart P (Sph P Pi) ∅, C.pt y0 = C.w0 ∧ y0 ∈ C.img (3 * C.r) := by
  obtain ⟨x0, u0⟩ := y0
  obtain ⟨⟨k0, hk0⟩, hu0, hu1⟩ := hy0
  simp only at hk0 hu0 hu1
  set P0 := Pi x0 with hP0
  have hP0i : ∀ u, P0 (P0 u) = P0 u := hid k0 x0 hk0
  set UU : Set (Rn n) := ⋃ k, P k with hUU
  have hcPi : ContinuousOn Pi UU := cont_cover (S := P) (fun k => (hP k).isClosed)
    (fun k => (hs k).continuousOn) subset_rfl
  have hx0U : x0 ∈ UU := mem_iUnion.2 ⟨k0, hk0⟩
  -- radius
  have hev : ∀ᶠ x in 𝓝[UU] x0, ‖Pi x - P0‖ * (2 * ‖P0‖ + 1) < 1 := by
    have h1 : Tendsto (fun x => ‖Pi x - P0‖ * (2 * ‖P0‖ + 1)) (𝓝[UU] x0) (𝓝 (‖P0 - P0‖ * (2 * ‖P0‖ + 1))) :=
      (((hcPi x0 hx0U).tendsto.sub tendsto_const_nhds).norm).mul tendsto_const_nhds
    refine h1.eventually (gt_mem_nhds ?_)
    simp
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨r', hr', hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hev
  set r := r' / 3 with hr
  have hr0 : 0 < r := by positivity
  have h3r : 3 * r = r' := by rw [hr]; ring
  set Z : Rn n → E →L[ℝ] E := fun x => Zk (Pi x) P0 with hZ
  have hZi : ∀ k, ∀ x ∈ P k, ‖x - x0‖ ≤ 3 * r → ∀ v, Z x v = 0 → v = 0 := by
    intro k x hx hxr
    exact Zk_inj hP0i (hball (by rw [mem_closedBall, dist_eq_norm, ← h3r]; exact hxr)
      (mem_iUnion.2 ⟨k, hx⟩))
  have hZc : ∀ k, ∀ x ∈ P k, ∀ v, Pi x (Z x v) = Z x (P0 v) := fun k x hx v =>
    Zk_comm (hid k x hx) hP0i v
  -- tangent space
  set T : Submodule ℝ E := LinearMap.ker ((P0 : E →ₗ[ℝ] E) - LinearMap.id) ⊓
    LinearMap.ker ((innerSL ℝ u0 : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ) with hT
  have hTm : ∀ θ, θ ∈ T ↔ P0 θ = θ ∧ ⟪u0, θ⟫_ℝ = 0 := by
    intro θ
    simp [hT, Submodule.mem_inf, LinearMap.mem_ker, sub_eq_zero]
  set ι : Rn (Module.finrank ℝ T) ≃L[ℝ] T := (Module.finBasis ℝ T).equivFunL.symm
  set I : Rn (Module.finrank ℝ T) →L[ℝ] E := T.subtypeL.comp (ι : Rn (Module.finrank ℝ T) →L[ℝ] T)
  have hIT : ∀ z, I z ∈ T := fun z => (ι z).2
  have hIs : ∀ θ ∈ T, ∃ z, I z = θ := fun θ hθ => ⟨ι.symm ⟨θ, hθ⟩, by simp [I]⟩
  have hIi : Function.Injective I := Subtype.val_injective.comp ι.injective
  obtain ⟨L0, hL0⟩ := LinearMap.exists_leftInverse_of_injective (I : _ →ₗ[ℝ] E)
    (LinearMap.ker_eq_bot'.2 (fun m hm => hIi (by rw [map_zero]; exact hm)))
  set J : E →L[ℝ] Rn (Module.finrank ℝ T) := LinearMap.toContinuousLinearMap L0
  have hJI : ∀ z, J (I z) = z := fun z => LinearMap.congr_fun hL0 z
  have huu : ⟪u0, u0⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu1]; norm_num
  have hin : ∀ z, ⟪u0, u0 + I z⟫_ℝ = 1 := by
    intro z; rw [inner_add_right, huu, ((hTm _).1 (hIT z)).2, add_zero]
  have hne : ∀ z, u0 + I z ≠ 0 := by
    intro z h; have := hin z; rw [h, inner_zero_right] at this; exact zero_ne_one this
  set Φ : Rn n × Rn (Module.finrank ℝ T) → E := fun z => nrmz (Z z.1 (u0 + I z.2)) with hΦ
  set w : Rn n × E → E := fun y => (Z y.1).inverse y.2 with hw
  set Θ : Rn n × E → Rn (Module.finrank ℝ T) := fun y => J ((⟪u0, w y⟫_ℝ)⁻¹ • w y - u0) with hΘ
  have hwΦ : ∀ k, ∀ z : Rn n × Rn (Module.finrank ℝ T), z.1 ∈ P k → ‖z.1 - x0‖ ≤ 3 * r →
      ∃ c : ℝ, 0 < c ∧ w (z.1, Φ z) = c • (u0 + I z.2) := by
    intro k z hz hzr
    have h1 : Z z.1 (u0 + I z.2) ≠ 0 := fun h => hne _ (hZi k z.1 hz hzr _ h)
    refine ⟨‖Z z.1 (u0 + I z.2)‖⁻¹, inv_pos.2 (norm_pos_iff.2 h1), ?_⟩
    show (Z z.1).inverse (‖Z z.1 (u0 + I z.2)‖⁻¹ • Z z.1 (u0 + I z.2)) = _
    rw [map_smul, (inverse_app (hZi k z.1 hz hzr) _).2]
  have hleft : ∀ k, ∀ z : Rn n × Rn (Module.finrank ℝ T), z.1 ∈ P k → ‖z.1 - x0‖ ≤ 3 * r →
      Θ (z.1, Φ z) = z.2 := by
    intro k z hz hzr
    obtain ⟨c, hc, h1⟩ := hwΦ k z hz hzr
    simp only [hΘ]
    rw [h1, inner_smul_right, hin, mul_one, smul_smul, inv_mul_cancel₀ hc.ne', one_smul,
      add_sub_cancel_left, hJI]
  have hmem : ∀ k, ∀ z : Rn n × Rn (Module.finrank ℝ T), z.1 ∈ P k → ‖z.1 - x0‖ ≤ 3 * r →
      (z.1, Φ z) ∈ Sph P Pi := by
    intro k z hz hzr
    have h1 : Z z.1 (u0 + I z.2) ≠ 0 := fun h => hne _ (hZi k z.1 hz hzr _ h)
    refine ⟨⟨k, hz⟩, ?_, nrmz_norm h1⟩
    show Pi z.1 (‖Z z.1 (u0 + I z.2)‖⁻¹ • Z z.1 (u0 + I z.2)) = _
    rw [map_smul, hZc k z.1 hz, map_add P0, hu0, ((hTm _).1 (hIT z.2)).1]
    rfl
  have hfst : ∀ z : Rn n × Rn (Module.finrank ℝ T), ‖z.1 - x0‖ ≤ ‖z - (x0, 0)‖ := fun z =>
    norm_fst_le (z - (x0, 0))
  have hD : ∀ k, IsCompact {z : Rn n × Rn (Module.finrank ℝ T) | z.1 ∈ P k ∧ ‖z - (x0, 0)‖ ≤ 3 * r} := by
    intro k
    have : {z : Rn n × Rn (Module.finrank ℝ T) | z.1 ∈ P k ∧ ‖z - (x0, 0)‖ ≤ 3 * r} =
        closedBall (x0, 0) (3 * r) ∩ Prod.fst ⁻¹' (P k) := by
      ext z; simp [dist_eq_norm, and_comm]
    rw [this]
    exact (isCompact_closedBall _ _).inter_right ((hP k).isClosed.preimage continuous_fst)
  have hZs : ∀ k, Sm Z (P k) := by
    intro k
    have hone : Sm (fun x : Rn n => (1 : E →L[ℝ] E)) (P k) := ContDiff.sm contDiff_const _
    have hPc : Sm (fun x : Rn n => P0) (P k) := ContDiff.sm contDiff_const _
    exact ((hs k).clmComp hPc).add ((hone.sub (hs k)).clmComp (hone.sub hPc))
  have hsΦ : ∀ k, Sm Φ {z | z.1 ∈ P k ∧ ‖z - (x0, 0)‖ ≤ 3 * r} := by
    intro k
    have h1 : Sm (fun z : Rn n × Rn (Module.finrank ℝ T) => Z z.1) {z | z.1 ∈ P k ∧ ‖z - (x0, 0)‖ ≤ 3 * r} :=
      Sm.comp (hZs k) (ContDiff.sm contDiff_fst _) (fun z hz => hz.1)
    have h2 := h1.clmApp (ContDiff.sm (f := fun z : Rn n × Rn (Module.finrank ℝ T) => u0 + I z.2)
      (contDiff_const.add (I.contDiff.comp contDiff_snd)) _)
    exact h2.nrmz (hD k) (fun z hz h => hne _ (hZi k z.1 hz.1 ((hfst z).trans hz.2) _ h))
  have hsΘ : ∀ k, Sm Θ ((fun z : Rn n × Rn (Module.finrank ℝ T) => (z.1, Φ z)) ''
      {z | z.1 ∈ P k ∧ ‖z - (x0, 0)‖ ≤ 3 * r}) := by
    intro k
    set Im := (fun z : Rn n × Rn (Module.finrank ℝ T) => (z.1, Φ z)) ''
      {z | z.1 ∈ P k ∧ ‖z - (x0, 0)‖ ≤ 3 * r} with hIm
    have hIc : IsCompact Im := (hD k).image_of_continuousOn
      (continuousOn_fst.prodMk (hsΦ k).continuousOn)
    have h1 : Sm (fun y : Rn n × E => Z y.1) Im :=
      Sm.comp (hZs k) (ContDiff.sm contDiff_fst _) (by rintro _ ⟨z, hz, rfl⟩; exact hz.1)
    have h2 : Sm w Im := (h1.clmInv hIc (by
      rintro _ ⟨z, hz, rfl⟩; exact hZi k z.1 hz.1 ((hfst z).trans hz.2))).clmApp
        (ContDiff.sm contDiff_snd _)
    have h3 : Sm (fun y => ⟪u0, w y⟫_ℝ) Im := Sm.comp (T := univ) (g := fun e : E => ⟪u0, e⟫_ℝ)
      (ContDiff.sm (innerSL ℝ u0).contDiff _) h2 (fun _ _ => mem_univ _)
    have h4 := h3.inv hIc (by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨c, hc, h1⟩ := hwΦ k z hz.1 ((hfst z).trans hz.2)
      show ⟪u0, w (z.1, Φ z)⟫_ℝ ≠ 0
      rw [h1, inner_smul_right, hin, mul_one]; exact hc.ne')
    exact Sm.comp (T := univ) (g := J) (ContDiff.sm J.contDiff _)
      ((h4.smul h2).sub (ContDiff.sm contDiff_const _)) (fun _ _ => mem_univ _)
  -- openness
  set S : Set (Rn n × E) := {y | y ∈ Sph P Pi ∧ ‖y.1 - x0‖ < 3 * r ∧ 0 < ⟪u0, w y⟫_ℝ ∧ ‖Θ y‖ < 3 * r} with hSd
  obtain ⟨O, hO, hOS⟩ := relopen (S := S) (Y := Sph P Pi) (by
    rintro y ⟨hy, h1, h2, h3⟩
    obtain ⟨⟨k, hk⟩, hy2, hy3⟩ := hy
    have hZcont : ContinuousWithinAt (fun y : Rn n × E => Z y.1) (Sph P Pi) y := by
      have hc : ContinuousWithinAt (fun y : Rn n × E => Pi y.1) (Sph P Pi) y :=
        (hcPi y.1 (mem_iUnion.2 ⟨k, hk⟩)).comp continuous_fst.continuousWithinAt
          (fun z hz => mem_iUnion.2 hz.1)
      exact (hc.clm_comp continuousWithinAt_const).add
        ((continuousWithinAt_const.sub hc).clm_comp continuousWithinAt_const)
    have hinj : Function.Injective (Z y.1 : E →ₗ[ℝ] E) :=
      (injective_iff_map_eq_zero _).2 (hZi k y.1 hk h1.le)
    set e0 : E ≃L[ℝ] E := (LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv
    have he : (e0 : E →L[ℝ] E) = Z y.1 := by ext v; rfl
    have hwc : ContinuousWithinAt w (Sph P Pi) y := by
      have h5 : ContinuousAt (ContinuousLinearMap.inverse : (E →L[ℝ] E) → (E →L[ℝ] E)) (Z y.1) := by
        rw [← he]; exact (contDiffAt_map_inverse (n := 0) e0).continuousAt
      exact (ContinuousAt.comp_continuousWithinAt (f := fun y : Rn n × E => Z y.1) h5 hZcont).clm_apply
        continuous_snd.continuousWithinAt
    have hic : ContinuousWithinAt (fun y => ⟪u0, w y⟫_ℝ) (Sph P Pi) y :=
      ((innerSL ℝ u0).continuous.continuousAt).comp_continuousWithinAt hwc
    have hΘc : ContinuousWithinAt Θ (Sph P Pi) y :=
      J.continuous.continuousAt.comp_continuousWithinAt
        (((hic.inv₀ h2.ne').smul hwc).sub continuousWithinAt_const)
    have e1 : ∀ᶠ y' in 𝓝[Sph P Pi] y, ‖y'.1 - x0‖ < 3 * r :=
      (continuous_fst.sub continuous_const).norm.continuousWithinAt.eventually_lt_const h1
    have e2 : ∀ᶠ y' in 𝓝[Sph P Pi] y, 0 < ⟪u0, w y'⟫_ℝ := hic.eventually_const_lt h2
    have e3 : ∀ᶠ y' in 𝓝[Sph P Pi] y, ‖Θ y'‖ < 3 * r := hΘc.norm.eventually_lt_const h3
    filter_upwards [e1, e2, e3, self_mem_nhdsWithin] with y' a b c d using ⟨d, a, b, c⟩)
  let C : Chart P (Sph P Pi) (∅ : Set (Rn n × E)) :=
    { j := Module.finrank ℝ T
      w0 := (x0, 0)
      r := r
      hr := hr0
      Φ := Φ
      Θ := Θ
      maps := fun k z hz hzr => ⟨hmem k z hz ((hfst z).trans hzr), fun h => h⟩
      left := fun k z hz hzr => hleft k z hz ((hfst z).trans hzr)
      smΦ := hsΦ
      smΘ := hsΘ
      op := by
        refine ⟨O, hO, fun y hy => ?_⟩
        rw [hOS y hy]
        constructor
        · rintro ⟨⟨⟨k, hk⟩, hy2, hy3⟩, h1, h2, h3⟩
          refine ⟨k, (y.1, Θ y), hk, ?_, ?_⟩
          · rw [Prod.norm_def]
            exact max_lt h1 (by simpa using h3)
          · refine Prod.ext rfl ?_
            show y.2 = nrmz (Z y.1 (u0 + I (Θ y)))
            have hZw : Z y.1 (w y) = y.2 := (inverse_app (hZi k y.1 hk h1.le) y.2).1
            have hP0w : P0 (w y) = w y := by
              have h4 : Z y.1 (P0 (w y) - w y) = 0 := by
                rw [map_sub, ← hZc k y.1 hk, hZw, hy2, sub_self]
              exact sub_eq_zero.1 (hZi k y.1 hk h1.le _ h4)
            have hθT : (⟪u0, w y⟫_ℝ)⁻¹ • w y - u0 ∈ T := by
              rw [hTm]
              refine ⟨by rw [map_sub, map_smul, hP0w, hu0], ?_⟩
              rw [inner_sub_right, inner_smul_right, huu, inv_mul_cancel₀ h2.ne', sub_self]
            obtain ⟨z, hz⟩ := hIs _ hθT
            have h5 : I (Θ y) = (⟪u0, w y⟫_ℝ)⁻¹ • w y - u0 := by
              simp only [hΘ]; rw [← hz, hJI]
            rw [h5, add_sub_cancel, map_smul, hZw, nrmz_smul (inv_pos.2 h2), nrmz_one hy3]
        · rintro ⟨k, z, hz, hzr, rfl⟩
          have h1 := (hfst z).trans_lt hzr
          refine ⟨hy, h1, ?_, ?_⟩
          · obtain ⟨c, hc, h2⟩ := hwΦ k z hz h1.le
            rw [h2, inner_smul_right, hin, mul_one]; exact hc
          · rw [hleft k z hz h1.le]
            have := (norm_snd_le (z - (x0, 0))).trans_lt hzr
            simpa using this }
  have hΦ0 : Φ (x0, 0) = u0 := by
    show nrmz (Zk (Pi x0) P0 (u0 + I 0)) = u0
    rw [map_zero, add_zero, Zk_self hP0i, nrmz_one hu1]
  have h0r : ‖x0 - x0‖ ≤ 3 * r := by rw [sub_self, norm_zero]; positivity
  refine ⟨C, ?_, ?_⟩
  · have := hleft k0 (x0, 0) hk0 h0r
    rw [hΦ0] at this
    exact Prod.ext rfl this
  · refine ⟨(x0, 0), ⟨⟨k0, hk0⟩, ?_⟩, Prod.ext rfl hΦ0⟩
    show ‖(x0, (0 : Rn (Module.finrank ℝ T))) - (x0, 0)‖ ≤ 3 * r
    rw [sub_self, norm_zero]; positivity

theorem run1 {P : Fin q → Set (Rn n)} {Pi : Rn n → E →L[ℝ] E} (hP : ∀ k, IsCompact (P k))
    (hPp : ∀ k, HPoly (P k)) (hPc : ∀ k, Convex ℝ (P k))
    (hs : ∀ k, Sm Pi (P k)) (hid : ∀ k, ∀ x ∈ P k, ∀ u, Pi x (Pi x u) = Pi x u) :
    ∃ (w : ℕ) (L : Cx (Fin w)) (g : Rn w → Rn n × E), (∀ i, {i} ∈ L.faces) ∧
      St0 P (Sph P Pi) (fun _ _ _ => True) L g (Sph P Pi) := by
  refine W (Bd := ∅) (A0 := ∅) ⟨fun _ _ _ => trivial, fun _ => trivial⟩ hP hPp hPc (Sph_compact hP hs)
    isCompact_empty (empty_subset _) ?_ (fun y hy => Or.inr (Sph_chart hP hs hid hy))
  refine ⟨0, ⟨∅, by simp, by simp⟩, fun _ => 0, fun i => i.elim0, ?_, ?_, ?_, ∅, isOpen_empty, subset_rfl, by simp⟩
  · rintro x ⟨σ, hσ, _⟩; exact hσ.elim
  · rintro x ⟨σ, hσ, _⟩; exact hσ.elim
  · intro σ hσ; exact hσ.elim

end P6a
end OMA368
end

noncomputable section
open Set Metric Topology Filter
open scoped ContDiff InnerProductSpace
namespace OMA368

section P6b
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {v : ℕ}

def EE (S : Set (Rn v)) (Pi : Rn v → E →L[ℝ] E) (r : ℝ) : Set (Rn v × E) :=
  {x | x.1 ∈ S ∧ Pi x.1 x.2 = x.2 ∧ ‖x.2‖ ≤ r}

theorem EE_compact {S : Set (Rn v)} {Pi : Rn v → E →L[ℝ] E} (hS : IsCompact S) (hs : Sm Pi S) (r : ℝ) :
    IsCompact (EE S Pi r) := by
  obtain ⟨φ, h1, h2⟩ := hs
  have : EE S Pi r = (S ×ˢ closedBall (0:E) r) ∩ {y | φ y.1 y.2 = y.2} := by
    ext y; simp only [EE, mem_setOf_eq, mem_inter_iff, mem_prod, mem_closedBall_zero_iff]
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨⟨a, c⟩, by rw [← h2 a]; exact b⟩
    · rintro ⟨⟨a, c⟩, b⟩; exact ⟨a, by rw [h2 a]; exact b, c⟩
  rw [this]
  exact (hS.prod (isCompact_closedBall _ _)).inter_right
    (isClosed_eq ((h1.continuous.comp continuous_fst).clm_apply continuous_snd) continuous_snd)

theorem EE_mono {S S' : Set (Rn v)} {Pi : Rn v → E →L[ℝ] E} {r r' : ℝ} (h : S ⊆ S') (hr : r ≤ r') :
    EE S Pi r ⊆ EE S' Pi r' := fun x hx => ⟨h hx.1, hx.2.1, hx.2.2.trans hr⟩

theorem Dl_real {K : Cx (Fin v)} {ρ : Finset (Fin v)} (h : ρ ∈ K.faces) : Dl ρ ⊆ K.real :=
  fun _ ht => mem_real h ht

structure SD (K : Cx (Fin v)) (M0 S0 : Set E) (ρM ρS : E → E) (p : Rn v → E) : Prop where
  pair : Pair M0 S0 ρM ρS
  sm : ∀ σ ∈ K.faces, Sm p (Dl σ)
  ll : ∀ σ ∈ K.faces, LL p (Dl σ)
  inj : InjOn p K.real
  img : p '' K.real = S0

structure DB (K : Cx (Fin v)) (M0 : Set E) (Pi : Rn v → E →L[ℝ] E) (D : Rn v × E → E) : Prop where
  idem : ∀ b ∈ K.real, ∀ u, Pi b (Pi b u) = Pi b u
  smPi : ∀ ρ ∈ K.faces, Sm Pi (Dl ρ)
  inj : InjOn D (EE K.real Pi 2)
  sm : ∀ ρ ∈ K.faces, Sm D (EE (Dl ρ) Pi 2)
  ll : ∀ ρ ∈ K.faces, LL D (EE (Dl ρ) Pi 2)
  mem : ∀ x ∈ EE K.real Pi 2, D x ∈ M0
  op : ∀ r ≤ 2, ∃ O, IsOpen O ∧ ∀ y ∈ M0, (y ∈ O ↔ ∃ x ∈ EE K.real Pi 2, ‖x.2‖ < r ∧ y = D x)

theorem SD.db {K : Cx (Fin v)} {M0 S0 : Set E} {ρM ρS : E → E} {p : Rn v → E}
    (h : SD K M0 S0 ρM ρS p) : ∃ (Pi : Rn v → E →L[ℝ] E) (D : Rn v × E → E), DB K M0 Pi D ∧
      ∀ b ∈ K.real, D (b, 0) = p b := by
  obtain ⟨R, hR, hLL, hmaps, hop⟩ := h.pair.tube
  have hpS : ∀ b ∈ K.real, p b ∈ S0 := fun b hb => h.img ▸ mem_image_of_mem p hb
  set Pi : Rn v → E →L[ℝ] E := fun b => Nu ρM ρS (p b) with hPi
  set m : Rn v × E → E × E := fun x => (p x.1, (R/2) • x.2) with hm
  have hR2 : 0 < R / 2 := by positivity
  have hmT : MapsTo m (EE K.real Pi 2) (Tb S0 ρM ρS R) := by
    rintro x ⟨h1, h2, h3⟩
    refine ⟨hpS _ h1, ?_, ?_⟩
    · show Nu ρM ρS (p x.1) ((R/2) • x.2) = (R/2) • x.2
      rw [map_smul]; congr 1
    · show ‖(R/2) • x.2‖ ≤ R
      rw [norm_smul, Real.norm_of_nonneg hR2.le]; nlinarith
  have hms : ∀ ρ ∈ K.faces, Sm m (EE (Dl ρ) Pi 2) := fun ρ hρ =>
    (Sm.comp (h.sm ρ hρ) (ContDiff.sm contDiff_fst _) (fun x hx => hx.1)).prodMk
      (ContDiff.sm (contDiff_const.smul contDiff_snd) _)
  have hmi : InjOn m (EE K.real Pi 2) := by
    rintro ⟨b, u⟩ hx ⟨b', u'⟩ hx' he
    have h1 : p b = p b' := congrArg Prod.fst he
    have h2 : (R/2) • u = (R/2) • u' := congrArg Prod.snd he
    exact Prod.ext (h.inj hx.1 hx'.1 h1) (smul_right_injective E hR2.ne' h2)
  refine ⟨Pi, fun x => Ex ρM (m x), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun b hb u => h.pair.Nu_idem (hpS b hb) u
  · intro ρ hρ
    exact Sm.comp (T := univ) (g := Nu ρM ρS) (ContDiff.sm h.pair.Nu_sm _) (h.sm ρ hρ) (fun _ _ => mem_univ _)
  · exact hLL.injOn.comp hmi hmT
  · intro ρ hρ
    exact Sm.comp (T := univ) (g := Ex ρM) (ContDiff.sm h.pair.Ex_sm _) (hms ρ hρ) (fun _ _ => mem_univ _)
  · intro ρ hρ
    refine LL.comp hLL ?_ (hmT.mono_left (EE_mono (Dl_real hρ) le_rfl))
    obtain ⟨c, hc, h1⟩ := h.ll ρ hρ
    refine ⟨min c (R/2), lt_min hc hR2, fun x hx y hy => ?_⟩
    have e1 : c * ‖x.1 - y.1‖ ≤ ‖p x.1 - p y.1‖ := h1 _ hx.1 _ hy.1
    have e2 : (R/2) * ‖x.2 - y.2‖ = ‖(R/2) • x.2 - (R/2) • y.2‖ := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hR2.le]
    rw [Prod.norm_def, Prod.norm_def, mul_max_of_nonneg _ _ (lt_min hc hR2).le]
    refine max_le_max ?_ ?_
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans e1
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans e2.le
  · exact fun x hx => hmaps (hmT hx)
  · intro r hr
    obtain ⟨O, hO, h1⟩ := hop (R/2 * r) (by nlinarith)
    refine ⟨O, hO, fun y hy => ?_⟩
    rw [h1 y hy]
    constructor
    · rintro ⟨⟨a, w⟩, ⟨⟨h2, h3, h4⟩, h5⟩, rfl⟩
      simp only at h2 h3 h4 h5
      rw [← h.img] at h2
      obtain ⟨b, hb, rfl⟩ := h2
      have e1 : (R/2) • ((R/2)⁻¹ • w) = w := by rw [smul_smul, mul_inv_cancel₀ hR2.ne', one_smul]
      have e2 : ‖(R/2)⁻¹ • w‖ = (R/2)⁻¹ * ‖w‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hR2).le]
      refine ⟨(b, (R/2)⁻¹ • w), ⟨hb, ?_, ?_⟩, ?_, ?_⟩
      · show Nu ρM ρS (p b) ((R/2)⁻¹ • w) = _
        rw [map_smul, h3]
      · show ‖(R/2)⁻¹ • w‖ ≤ 2
        rw [e2, inv_mul_le_iff₀ hR2]; linarith
      · show ‖(R/2)⁻¹ • w‖ < r
        rw [e2, inv_mul_lt_iff₀ hR2]; exact h5
      · show Ex ρM (p b, w) = Ex ρM (p b, (R/2) • ((R/2)⁻¹ • w))
        rw [e1]
    · rintro ⟨x, hx, h2, rfl⟩
      refine ⟨m x, ⟨hmT hx, ?_⟩, rfl⟩
      show ‖(R/2) • x.2‖ < R/2 * r
      rw [norm_smul, Real.norm_of_nonneg hR2.le]
      exact mul_lt_mul_of_pos_left h2 hR2
  · intro b hb
    show ρM (p b + (R/2) • (0:E)) = p b
    rw [smul_zero, add_zero, h.pair.hM.fix _ (h.pair.sub (hpS b hb))]

variable {K : Cx (Fin v)} {M0 : Set E} {Pi : Rn v → E →L[ℝ] E} {D : Rn v × E → E}

theorem EE_real (r : ℝ) : EE K.real Pi r = ⋃ ρ : K.faces, EE (Dl ρ.1) Pi r := by
  ext x; simp only [EE, Cx.real, mem_setOf_eq, mem_iUnion]
  constructor
  · rintro ⟨⟨ρ, hρ, h1⟩, h2⟩; exact ⟨⟨ρ, hρ⟩, h1, h2⟩
  · rintro ⟨⟨ρ, hρ⟩, h1, h2⟩; exact ⟨⟨ρ, hρ, h1⟩, h2⟩

theorem DB.cE (h : DB K M0 Pi D) (r : ℝ) : IsCompact (EE K.real Pi r) := by
  rw [EE_real]
  exact isCompact_iUnion (fun ρ => EE_compact (isCompact_Dl _) (h.smPi ρ.1 ρ.2) r)

theorem DB.contD (h : DB K M0 Pi D) : ContinuousOn D (EE K.real Pi 2) :=
  cont_cover (ι := K.faces) (S := fun ρ => EE (Dl ρ.1) Pi 2)
    (fun ρ => (EE_compact (isCompact_Dl _) (h.smPi ρ.1 ρ.2) 2).isClosed)
    (fun ρ => (h.sm ρ.1 ρ.2).continuousOn) (EE_real 2).subset

def Ch (ρ : Finset (Fin v)) (i0 : Fin v) : Set (Rn v) := {b | b ∈ Dl ρ ∧ ∀ i, b i ≤ b i0}

/-- the boundary of the disc bundle -/
def Bdd (K : Cx (Fin v)) (Pi : Rn v → E →L[ℝ] E) (D : Rn v × E → E) : Set E :=
  {y | ∃ x ∈ EE K.real Pi 2, ‖x.2‖ = 1 ∧ y = D x}

def Wo (K : Cx (Fin v)) (M0 : Set E) (Pi : Rn v → E →L[ℝ] E) (D : Rn v × E → E) : Set E :=
  {y | y ∈ M0 ∧ ¬ ∃ x ∈ EE K.real Pi 2, ‖x.2‖ < 1 ∧ y = D x}

/-- Decoration of a simplex near the boundary. -/
def Dc (K : Cx (Fin v)) (Pi : Rn v → E →L[ℝ] E) (D : Rn v × E → E) (w : ℕ) (σ : Finset (Fin w))
    (g : Rn w → E) : Prop :=
  ∃ ℓ : Fin w → ℝ, (∀ i ∈ σ, 0 ≤ ℓ i) ∧ (∀ t ∈ Dl σ, g t ∈ Bdd K Pi D ↔ lin ℓ t = 0) ∧
    ((∃ t ∈ Dl σ, lin ℓ t = 0) → ∃ ρ ∈ K.faces, ∃ (i0 : Fin v) (Q : Fin w → Rn v) (φ : Rn w → E),
      Sm φ {t | t ∈ Dl σ ∧ lin ℓ t = 0} ∧ ∀ t ∈ Dl σ, lin ℓ t = 0 → lin Q t ∈ Ch ρ i0 ∧
        Pi (lin Q t) (φ t) = φ t ∧ ‖φ t‖ = 1 ∧ g t = D (lin Q t, φ t))

theorem Dc.sub {w w' : ℕ} {σ : Finset (Fin w)} {σ' : Finset (Fin w')} {g : Rn w → E}
    {g' : Rn w' → E} {c : Fin w' → Rn w} (h : Dc K Pi D w σ g) (hm : MapsTo (lin c) (Dl σ') (Dl σ))
    (he : ∀ t ∈ Dl σ', g' t = g (lin c t)) : Dc K Pi D w' σ' g' := by
  classical
  obtain ⟨ℓ, h1, h2, h3⟩ := h
  have hl : ∀ t, lin (fun i => lin ℓ (c i)) t = lin ℓ (lin c t) := fun t => (lin_comp (lin ℓ) c t).symm
  refine ⟨fun i => lin ℓ (c i), ?_, ?_, ?_⟩
  · intro i hi
    have h4 := hm (single_mem_Dl hi)
    rw [lin_single] at h4
    show 0 ≤ lin ℓ (c i)
    rw [lin_apply]
    refine Finset.sum_nonneg (fun j _ => ?_)
    by_cases hj : j ∈ σ
    · exact smul_nonneg (h4.1 j) (h1 j hj)
    · rw [h4.2.2 j hj, zero_smul]
  · intro t ht
    rw [he t ht, hl]; exact h2 _ (hm ht)
  · rintro ⟨t, ht, ht0⟩
    rw [hl] at ht0
    obtain ⟨ρ, hρ, i0, Q, φ, h5, h6⟩ := h3 ⟨_, hm ht, ht0⟩
    refine ⟨ρ, hρ, i0, fun i => lin Q (c i), fun t => φ (lin c t), ?_, ?_⟩
    · refine Sm.comp h5 (ContDiff.sm (contDiff_lin c) _) ?_
      rintro t ⟨ht, ht0⟩
      rw [hl] at ht0
      exact ⟨hm ht, ht0⟩
    · intro t ht ht0
      rw [hl] at ht0
      have := h6 _ (hm ht) ht0
      rw [he t ht, ← lin_comp (lin Q) c t]; exact this

theorem Dc.triv {w : ℕ} {σ : Finset (Fin w)} {g : Rn w → E} (h : ∀ t ∈ Dl σ, g t ∉ Bdd K Pi D) :
    Dc K Pi D w σ g := by
  have h1 : ∀ t ∈ Dl σ, lin (fun _ : Fin w => (1:ℝ)) t = 1 := by
    intro t ht; simp [lin_apply, ht.2.1]
  refine ⟨fun _ => 1, fun _ _ => zero_le_one, fun t ht => ?_, ?_⟩
  · rw [h1 t ht]; simp [h t ht]
  · rintro ⟨t, ht, h0⟩
    rw [h1 t ht] at h0; exact absurd h0 one_ne_zero

end P6b
end OMA368
end

noncomputable section
open Set Metric Topology Filter
open scoped ContDiff InnerProductSpace
namespace OMA368

section P6c
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {v : ℕ}

theorem HPoly.convex {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : Set V} (h : HPoly Q) :
    Convex ℝ Q := by
  obtain ⟨n, l, rfl⟩ := h
  rw [setOf_forall]
  exact convex_iInter (fun i => (convex_Ici (0:ℝ)).affine_preimage (l i))

theorem HPoly.closed {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {Q : Set V} (h : HPoly Q) : IsClosed Q := by
  obtain ⟨n, l, rfl⟩ := h
  rw [setOf_forall]
  exact isClosed_iInter (fun i => isClosed_le continuous_const (l i).continuous_of_finiteDimensional)

theorem hpoly_Ch (ρ : Finset (Fin v)) (i0 : Fin v) : HPoly (Ch ρ i0) := by
  have h1 := HPoly.of_fintype (V := Rn v) (A := Fin v) (fun i =>
    ((LinearMap.proj i0 : (Fin v → ℝ) →ₗ[ℝ] ℝ) - (LinearMap.proj i : (Fin v → ℝ) →ₗ[ℝ] ℝ)).toAffineMap)
  convert (hpoly_Dl ρ).inter h1 using 1
  ext b; simp [Ch]

theorem exists_Ch {K : Cx (Fin v)} {b : Rn v} (hb : b ∈ K.real) : ∃ ρ ∈ K.faces, ∃ i0, b ∈ Ch ρ i0 := by
  obtain ⟨ρ, hρ, h⟩ := hb
  obtain ⟨i, hi⟩ := Dl_ne h
  haveI : Nonempty (Fin v) := ⟨i⟩
  obtain ⟨i0, h0⟩ := Finite.exists_max b
  exact ⟨ρ, hρ, i0, h, h0⟩

def tl (v : ℕ) : Rn (v+1) →L[ℝ] Rn v :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj i.succ)

theorem tl_apply (x : Rn (v+1)) (i : Fin v) : tl v x i = x i.succ := rfl

def Pc (ρ : Finset (Fin v)) (i0 : Fin v) : Set (Rn (v+1)) := {x | tl v x ∈ Ch ρ i0 ∧ 1 ≤ x 0 ∧ x 0 ≤ 2}

theorem hpoly_Pc (ρ : Finset (Fin v)) (i0 : Fin v) : HPoly (Pc ρ i0) := by
  have h1 := HPoly.of_fintype (V := Rn (v+1)) (A := Bool) (fun b =>
    if b then (LinearMap.proj 0 : (Fin (v+1) → ℝ) →ₗ[ℝ] ℝ).toAffineMap - AffineMap.const ℝ _ 1
    else AffineMap.const ℝ _ 2 - (LinearMap.proj 0 : (Fin (v+1) → ℝ) →ₗ[ℝ] ℝ).toAffineMap)
  convert ((hpoly_Ch ρ i0).comap ((tl v : Rn (v+1) →ₗ[ℝ] Rn v).toAffineMap)).inter h1 using 1
  ext x
  simp only [Pc, mem_setOf_eq, mem_inter_iff, mem_preimage, Bool.forall_bool]
  simp
  tauto

theorem compact_Pc (ρ : Finset (Fin v)) (i0 : Fin v) : IsCompact (Pc ρ i0) := by
  refine Metric.isCompact_of_isClosed_isBounded (hpoly_Pc ρ i0).closed ?_
  refine isBounded_iff_forall_norm_le.2 ⟨2, fun x hx => ?_⟩
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ⟨by linarith [hx.2.1], hx.2.2⟩
  · have h1 := hx.1.1.1 j
    have h2 := Dl_le_one hx.1.1 j
    rw [tl_apply] at h1 h2
    exact ⟨by linarith, by linarith⟩

variable {K : Cx (Fin v)} {M0 : Set E} {Pi : Rn v → E →L[ℝ] E} {D : Rn v × E → E}

def mS (x : Rn (v+1) × E) : Rn v × E := (tl v x.1, x.1 0 • x.2)

theorem mS_sm : ContDiff ℝ ∞ (mS : Rn (v+1) × E → Rn v × E) := by
  have h1 : ContDiff ℝ ∞ (fun x : Rn (v+1) × E => x.1 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (v+1) => ℝ) 0).contDiff.comp contDiff_fst
  exact ((tl v).contDiff.comp contDiff_fst).prodMk (h1.smul contDiff_snd)

theorem fst_norm_le (x y : Rn (v+1)) : ‖x - y‖ ≤ max |x 0 - y 0| ‖tl v x - tl v y‖ := by
  rw [pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact le_max_left _ _
  · exact le_max_of_le_right (norm_le_pi_norm (tl v x - tl v y) j)

theorem mS_norm {x : Rn (v+1) × E} (h1 : 1 ≤ x.1 0) (hx : ‖x.2‖ = 1) : ‖(mS x).2‖ = x.1 0 := by
  show ‖x.1 0 • x.2‖ = x.1 0
  rw [norm_smul, hx, mul_one, Real.norm_of_nonneg (by linarith)]

theorem mS_lb {x y : Rn (v+1) × E} (hx0 : 1 ≤ x.1 0) (hx : ‖x.2‖ = 1) (hy0 : 1 ≤ y.1 0) (hy : ‖y.2‖ = 1) :
    ‖x - y‖ ≤ 2 * ‖mS x - mS y‖ := by
  have e1 : ‖(mS x).2 - (mS y).2‖ ≤ ‖mS x - mS y‖ := norm_snd_le (mS x - mS y)
  have e2 : ‖tl v x.1 - tl v y.1‖ ≤ ‖mS x - mS y‖ := norm_fst_le (mS x - mS y)
  have e3 : |x.1 0 - y.1 0| ≤ ‖mS x - mS y‖ := by
    rw [← mS_norm hx0 hx, ← mS_norm hy0 hy]
    exact (abs_norm_sub_norm_le _ _).trans e1
  have e0 := norm_nonneg (mS x - mS y)
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · refine (fst_norm_le x.1 y.1).trans (max_le ?_ ?_) <;> linarith
  · have e4 : x.1 0 • (x.2 - y.2) = ((mS x).2 - (mS y).2) + (y.1 0 - x.1 0) • y.2 := by
      show _ = (x.1 0 • x.2 - y.1 0 • y.2) + (y.1 0 - x.1 0) • y.2
      rw [smul_sub, sub_smul]; abel
    have e5 : ‖x.1 0 • (x.2 - y.2)‖ ≤ 2 * ‖mS x - mS y‖ := by
      rw [e4]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, hy, mul_one, Real.norm_eq_abs, abs_sub_comm]
      linarith
    rw [norm_smul, Real.norm_of_nonneg (by linarith)] at e5
    have : ‖x.2 - y.2‖ ≤ x.1 0 * ‖x.2 - y.2‖ := le_mul_of_one_le_left (norm_nonneg _) hx0
    exact this.trans e5

theorem DB.D_eq (h : DB K M0 Pi D) {x y : Rn v × E} (hx : x ∈ EE K.real Pi 2) (hy : y ∈ EE K.real Pi 2)
    (he : D x = D y) : x = y := h.inj hx hy he

theorem DB.run2 (h : DB K M0 Pi D) {ρM : E → E} (hM : Retr M0 ρM) (hc : IsCompact M0) :
    ∃ (w : ℕ) (L : Cx (Fin w)) (g : Rn w → E), (∀ i, {i} ∈ L.faces) ∧ InjOn g L.real ∧
      g '' L.real = Wo K M0 Pi D ∧
      ∀ σ ∈ L.faces, Sm g (Dl σ) ∧ LL g (Dl σ) ∧ Dc K Pi D w σ g := by
  classical
  obtain ⟨q, ⟨e⟩⟩ := Finite.exists_equiv_fin (K.faces × Fin v)
  set P1 : Fin q → Set (Rn (v+1)) := fun k => Pc (e.symm k).1.1 (e.symm k).2 with hP1
  set Pi1 : Rn (v+1) → E →L[ℝ] E := fun x => Pi (tl v x) with hPi1
  have hP1r : ∀ k, ∀ x ∈ P1 k, tl v x ∈ K.real := fun k x hx => mem_real (e.symm k).1.2 hx.1.1
  obtain ⟨w, L, g1, hLs, hL⟩ := run1 (P := P1) (Pi := Pi1) (fun k => compact_Pc _ _) (fun k => hpoly_Pc _ _)
    (fun k => (hpoly_Pc _ _).convex)
    (fun k => Sm.comp (h.smPi _ (e.symm k).1.2) (ContDiff.sm (tl v).contDiff _) (fun x hx => hx.1.1))
    (fun k x hx u => h.idem _ (hP1r k x hx) u)
  have hmE : ∀ x ∈ Sph P1 Pi1, mS x ∈ EE K.real Pi 2 ∧ 1 ≤ x.1 0 ∧ x.1 0 ≤ 2 ∧ ‖x.2‖ = 1 := by
    rintro x ⟨⟨k, hk⟩, h2, h3⟩
    refine ⟨⟨hP1r k _ hk, ?_, ?_⟩, hk.2.1, hk.2.2, h3⟩
    · show Pi (tl v x.1) (x.1 0 • x.2) = x.1 0 • x.2
      rw [map_smul]; congr 1
    · rw [mS_norm hk.2.1 h3]; exact hk.2.2
  have hmi : InjOn (mS : Rn (v+1) × E → Rn v × E) (Sph P1 Pi1) := by
    intro x hx y hy he
    obtain ⟨-, a1, -, a2⟩ := hmE x hx
    obtain ⟨-, b1, -, b2⟩ := hmE y hy
    have := mS_lb a1 a2 b1 b2
    rw [he, sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have hsurj : ∀ x ∈ EE K.real Pi 2, 1 ≤ ‖x.2‖ → ∃ t ∈ L.real, mS (g1 t) = x := by
    rintro ⟨b, u⟩ ⟨h1, h2, h3⟩ h4
    simp only at h1 h2 h3 h4
    have hu0 : ‖u‖ ≠ 0 := by linarith
    obtain ⟨ρ, hρ, i0, hb⟩ := exists_Ch h1
    have hx : ((Fin.cons ‖u‖ b : Rn (v+1)), ‖u‖⁻¹ • u) ∈ Sph P1 Pi1 := by
      refine ⟨⟨e (⟨ρ, hρ⟩, i0), ?_⟩, ?_, ?_⟩
      · show (Fin.cons ‖u‖ b : Rn (v+1)) ∈ Pc _ _
        rw [Equiv.symm_apply_apply]
        exact ⟨hb, h4, h3⟩
      · show Pi b (‖u‖⁻¹ • u) = ‖u‖⁻¹ • u
        rw [map_smul, h2]
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu0]
    rw [← hL.image_eq] at hx
    obtain ⟨t, ht, hgt⟩ := hx
    refine ⟨t, ht, ?_⟩
    rw [hgt]
    refine Prod.ext rfl ?_
    show ‖u‖ • (‖u‖⁻¹ • u) = u
    rw [smul_smul, mul_inv_cancel₀ hu0, one_smul]
  set Y2 : Set (Rn 0 × E) := {y | y.2 ∈ Wo K M0 Pi D} with hY2
  set Bd2 : Set (Rn 0 × E) := {y | y.2 ∈ Bdd K Pi D} with hBd2
  set Dec2 : ∀ w : ℕ, Finset (Fin w) → (Rn w → Rn 0 × E) → Prop :=
    fun w σ g => Dc K Pi D w σ (fun t => (g t).2) with hDec2
  set P2 : Fin 1 → Set (Rn 0) := fun _ => univ with hP2
  haveI : CompactSpace (Rn 0) := Finite.compactSpace
  have hprod : ∀ S : Set E, IsCompact S → IsCompact {y : Rn 0 × E | y.2 ∈ S} := by
    intro S hS
    have : {y : Rn 0 × E | y.2 ∈ S} = univ ×ˢ S := by ext y; simp
    rw [this]; exact isCompact_univ.prod hS
  have hD : DecOK Bd2 Dec2 := ⟨fun h1 h2 h3 => Dc.sub h1 h2 (fun t ht => by rw [h3 t ht]),
    fun h1 => Dc.triv h1⟩
  have hWc : IsCompact (Wo K M0 Pi D) := by
    obtain ⟨O, hO, h1⟩ := h.op 1 (by norm_num)
    have : Wo K M0 Pi D = M0 ∩ Oᶜ := by
      ext y; constructor
      · rintro ⟨a, b⟩; exact ⟨a, fun hy => b ((h1 y a).1 hy)⟩
      · rintro ⟨a, b⟩; exact ⟨a, fun hy => b ((h1 y a).2 hy)⟩
    rw [this]; exact hc.inter_right hO.isClosed_compl
  have hDc : ∀ a b : ℝ, IsCompact (D '' {x | x ∈ EE K.real Pi 2 ∧ a ≤ ‖x.2‖ ∧ ‖x.2‖ ≤ b}) := by
    intro a b
    refine IsCompact.image_of_continuousOn ?_ (h.contD.mono (fun x hx => hx.1))
    have : {x | x ∈ EE K.real Pi 2 ∧ a ≤ ‖x.2‖ ∧ ‖x.2‖ ≤ b} = EE K.real Pi 2 ∩ {x | a ≤ ‖x.2‖ ∧ ‖x.2‖ ≤ b} := rfl
    rw [this]
    have hcl : IsClosed {x : Rn v × E | a ≤ ‖x.2‖ ∧ ‖x.2‖ ≤ b} :=
      (isClosed_le continuous_const continuous_snd.norm).inter
        (isClosed_le continuous_snd.norm continuous_const)
    exact (h.cE 2).inter_right hcl
  have hWo1 : ∀ x ∈ EE K.real Pi 2, D x ∈ Wo K M0 Pi D → 1 ≤ ‖x.2‖ := by
    intro x hx h1
    by_contra hcon
    exact h1.2 ⟨x, hx, not_le.1 hcon, rfl⟩
  have hWo2 : ∀ x ∈ EE K.real Pi 2, 1 ≤ ‖x.2‖ → D x ∈ Wo K M0 Pi D := by
    intro x hx h1
    refine ⟨h.mem x hx, ?_⟩
    rintro ⟨y, hy, h2, h3⟩
    rw [h.D_eq hx hy h3] at h1
    exact absurd h2 (not_lt.2 h1)
  set A0 : Set (Rn 0 × E) := {y | y.2 ∈ D '' {x | x ∈ EE K.real Pi 2 ∧ 1 ≤ ‖x.2‖ ∧ ‖x.2‖ ≤ 3/2}} with hA0
  set g2 : Rn w → Rn 0 × E := fun t => (0, D (mS (g1 t))) with hg2
  have hstart : St0 P2 Y2 Dec2 L g2 A0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht t' ht' he
      have h1 : D (mS (g1 t)) = D (mS (g1 t')) := congrArg Prod.snd he
      have m1 := hL.maps ht
      have m2 := hL.maps ht'
      exact hL.inj ht ht' (hmi m1 m2 (h.D_eq (hmE _ m1).1 (hmE _ m2).1 h1))
    · intro t ht
      have m1 := hmE _ (hL.maps ht)
      refine hWo2 _ m1.1 ?_
      rw [mS_norm m1.2.1 m1.2.2.2]; exact m1.2.1
    · intro σ hσ
      have hA := hL.adm σ hσ
      obtain ⟨b1, k, hb1⟩ := hA.base
      set ρ := (e.symm k).1.1 with hρd
      have hρ : ρ ∈ K.faces := (e.symm k).1.2
      have hσr : ∀ t ∈ Dl σ, t ∈ L.real := fun t ht => mem_real hσ ht
      have hmE' : MapsTo (fun t => mS (g1 t)) (Dl σ) (EE (Dl ρ) Pi 2) := by
        intro t ht
        have m1 := (hmE _ (hL.maps (hσr t ht))).1
        refine ⟨?_, m1.2⟩
        show tl v (g1 t).1 ∈ Dl ρ
        rw [(hb1 t ht).1]; exact (hb1 t ht).2.1.1
      have hs1 : Sm (fun t => mS (g1 t)) (Dl σ) :=
        Sm.comp (T := univ) (ContDiff.sm mS_sm _) hA.sm (fun _ _ => mem_univ _)
      have hll1 : LL (fun t => mS (g1 t)) (Dl σ) := by
        refine LL.comp (T := Sph P1 Pi1) ?_ hA.ll (fun t ht => hL.maps (hσr t ht))
        refine LL.of_leftInv (C := 2) (fun x hx y hy => ?_)
        obtain ⟨-, a1, -, a2⟩ := hmE x hx
        obtain ⟨-, b1, -, b2⟩ := hmE y hy
        exact mS_lb a1 a2 b1 b2
      have hll2 : LL (fun t => D (mS (g1 t))) (Dl σ) := LL.comp (h.ll ρ hρ) hll1 hmE'
      refine ⟨⟨fun _ => 0, 0, fun t ht => ⟨Subsingleton.elim _ _, mem_univ _⟩⟩, ?_, ?_, ?_⟩
      · exact (ContDiff.sm contDiff_const _).prodMk (Sm.comp (h.sm ρ hρ) hs1 hmE')
      · obtain ⟨c, hc, h1⟩ := hll2
        refine ⟨c, hc, fun x hx y hy => (h1 x hx y hy).trans ?_⟩
        exact norm_snd_le (g2 x - g2 y)
      · have hℓ : ∀ t ∈ Dl σ, lin (fun i => b1 i 0 - 1) t = (g1 t).1 0 - 1 := by
          intro t ht
          rw [(hb1 t ht).1]
          simp only [lin_apply, smul_eq_mul, mul_sub, mul_one, Finset.sum_sub_distrib, ht.2.1]
          simp
        have hbd : ∀ t ∈ Dl σ, (D (mS (g1 t)) ∈ Bdd K Pi D ↔ (g1 t).1 0 = 1) := by
          intro t ht
          have m1 := hmE _ (hL.maps (hσr t ht))
          constructor
          · rintro ⟨x, hx, hx1, hx2⟩
            rw [← h.D_eq m1.1 hx hx2, mS_norm m1.2.1 m1.2.2.2] at hx1; exact hx1
          · intro h1
            exact ⟨_, m1.1, by rw [mS_norm m1.2.1 m1.2.2.2, h1], rfl⟩
        refine ⟨fun i => b1 i 0 - 1, ?_, ?_, ?_⟩
        · intro i hi
          have h1 := (hb1 _ (single_mem_Dl hi)).2
          rw [lin_single] at h1
          have := h1.2.1
          show 0 ≤ b1 i 0 - 1
          linarith
        · intro t ht
          show D (mS (g1 t)) ∈ Bdd K Pi D ↔ _
          rw [hbd t ht, hℓ t ht, sub_eq_zero]
        · intro _
          refine ⟨ρ, hρ, (e.symm k).2, fun i => tl v (b1 i), fun t => (g1 t).2, hA.sm.snd.mono (fun t ht => ht.1), ?_⟩
          intro t ht h0
          rw [hℓ t ht, sub_eq_zero] at h0
          have m0 := hL.maps (hσr t ht)
          have m1 := hmE _ m0
          have h2 : lin (fun i => tl v (b1 i)) t = tl v (g1 t).1 := by
            rw [(hb1 t ht).1]; exact (lin_comp (tl v : Rn (v+1) →ₗ[ℝ] Rn v) b1 t).symm
          rw [h2]
          refine ⟨?_, m0.2.1, m1.2.2.2, ?_⟩
          · rw [(hb1 t ht).1]; exact (hb1 t ht).2.1
          · show D (mS (g1 t)) = _
            rw [mS, h0, one_smul]
    · obtain ⟨O, hO, h1⟩ := h.op 2 le_rfl
      refine ⟨Prod.snd ⁻¹' O, hO.preimage continuous_snd, ?_, ?_⟩
      · rintro y ⟨x, ⟨hx, hx1, hx2⟩, hxy⟩
        show y.2 ∈ O
        rw [← hxy]
        exact (h1 _ (h.mem x hx)).2 ⟨x, hx, by linarith, rfl⟩
      · rintro y ⟨hy, hyO⟩
        obtain ⟨x, hx, hx2, hxy⟩ := (h1 _ hy.1).1 hyO
        have hy' : y.2 ∈ Wo K M0 Pi D := hy
        rw [hxy] at hy'
        obtain ⟨t, ht, hgt⟩ := hsurj x hx (hWo1 x hx hy')
        refine ⟨t, ht, Prod.ext (Subsingleton.elim _ _) ?_⟩
        show D (mS (g1 t)) = y.2
        rw [hgt, hxy]
  have hY2c : IsCompact Y2 := hprod _ hWc
  have hP2h : HPoly (univ : Set (Rn 0)) := by
    refine ⟨0, fun i => i.elim0, ?_⟩
    ext z; simp
  obtain ⟨w', L', g', hLs', hL'⟩ := W hD (P := P2) (Y := Y2) (fun _ => isCompact_univ) (fun _ => hP2h)
    (fun _ => convex_univ) hY2c (A0 := A0) (hprod _ (hDc 1 (3/2))) (by
      rintro y ⟨x, ⟨hx, hx1, hx2⟩, hxy⟩
      show y.2 ∈ Wo K M0 Pi D
      rw [← hxy]; exact hWo2 x hx hx1) ⟨w, L, g2, hLs, hstart⟩ (by
      intro y hy
      have hy' : y.2 ∈ Wo K M0 Pi D := hy
      by_cases hcase : ∃ x ∈ EE K.real Pi 2, ‖x.2‖ < 3/2 ∧ y.2 = D x
      · left
        obtain ⟨O, hO, h1⟩ := h.op (3/2) (by norm_num)
        refine ⟨Prod.snd ⁻¹' O, (hO.preimage continuous_snd).mem_nhds ((h1 _ hy'.1).2 hcase), ?_⟩
        rintro z ⟨hz, hzO⟩
        have hz' : z.2 ∈ Wo K M0 Pi D := hz
        obtain ⟨x, hx, hx2, hxz⟩ := (h1 _ hz'.1).1 hzO
        rw [hxz] at hz'
        exact ⟨x, ⟨hx, hWo1 x hx hz', hx2.le⟩, hxz.symm⟩
      · right
        have hC1 : y.2 ∉ D '' {x | x ∈ EE K.real Pi 2 ∧ 0 ≤ ‖x.2‖ ∧ ‖x.2‖ ≤ 1} := by
          rintro ⟨x, ⟨hx, -, hx1⟩, hxy⟩
          exact hcase ⟨x, hx, by linarith, hxy.symm⟩
        obtain ⟨j, φ, θ, R, hR, hφs, hφ0, hφ, hθ, O', hO', hO''⟩ := hM.chart hy'.1
          ((hDc 0 1).isClosed.isOpen_compl.mem_nhds hC1)
        have hn : ∀ z : Rn 0 × Rn j, ‖z - (y.1, 0)‖ = ‖z.2‖ := by
          intro z
          rw [Prod.norm_def]
          have h1 : (z - (y.1, 0)).1 = 0 := Subsingleton.elim _ _
          have h2 : (z - (y.1, 0)).2 = z.2 := sub_zero _
          rw [h1, h2, norm_zero]; exact max_eq_right (norm_nonneg _)
        have h3R : 3 * (R / 3) = R := by ring
        let C : Chart P2 Y2 Bd2 :=
          { j := j
            w0 := (y.1, 0)
            r := R / 3
            hr := by positivity
            Φ := fun z => φ z.2
            Θ := fun y => θ y.2
            maps := by
              intro k z _ hz
              rw [hn, h3R] at hz
              obtain ⟨h1, h2, h3⟩ := hφ z.2 hz
              refine ⟨⟨h1, ?_⟩, ?_⟩
              · rintro ⟨x, hx, hx1, hxy⟩
                exact h2 ⟨x, ⟨hx, norm_nonneg _, hx1.le⟩, hxy.symm⟩
              · rintro ⟨x, hx, hx1, hxy⟩
                exact h2 ⟨x, ⟨hx, norm_nonneg _, hx1.le⟩, hxy.symm⟩
            left := by
              intro k z _ hz
              rw [hn, h3R] at hz
              exact (hφ z.2 hz).2.2
            smΦ := fun k => ContDiff.sm (hφs.comp contDiff_snd) _
            smΘ := by
              intro k
              refine Sm.comp hθ (ContDiff.sm contDiff_snd _) ?_
              rintro _ ⟨z, ⟨_, hz⟩, rfl⟩
              rw [hn, h3R] at hz
              exact ⟨z.2, by simpa using hz, rfl⟩
            op := by
              refine ⟨Prod.snd ⁻¹' O', hO'.preimage continuous_snd, fun z hz => ?_⟩
              have hz' : z.2 ∈ Wo K M0 Pi D := hz
              refine (hO'' z.2 hz'.1).trans ?_
              constructor
              · rintro ⟨a, ha, h1⟩
                refine ⟨0, (z.1, a), mem_univ _, ?_, Prod.ext rfl h1⟩
                rw [hn, h3R]; exact ha
              · rintro ⟨k, a, _, ha, rfl⟩
                rw [hn, h3R] at ha
                exact ⟨a.2, ha, rfl⟩ }
        have hθ0 : θ y.2 = 0 := by
          have := (hφ 0 (by rw [norm_zero]; exact hR.le)).2.2
          rwa [hφ0] at this
        refine ⟨C, Prod.ext rfl hθ0, (y.1, 0), ⟨⟨0, mem_univ _⟩, ?_⟩, Prod.ext rfl hφ0⟩
        show ‖((y.1, 0) : Rn 0 × Rn j) - (y.1, 0)‖ ≤ 3 * (R / 3)
        rw [sub_self, norm_zero]; positivity)
  have himg := hL'.image_eq
  refine ⟨w', L', fun t => (g' t).2, hLs', ?_, ?_, ?_⟩
  · intro t ht t' ht' he
    exact hL'.inj ht ht' (Prod.ext (Subsingleton.elim _ _) he)
  · ext y; constructor
    · rintro ⟨t, ht, rfl⟩; exact hL'.maps ht
    · intro hy
      have : ((0 : Rn 0), y) ∈ g' '' L'.real := by rw [himg]; exact hy
      obtain ⟨t, ht, hgt⟩ := this
      exact ⟨t, ht, congrArg Prod.snd hgt⟩
  · intro σ hσ
    have hA := hL'.adm σ hσ
    refine ⟨hA.sm.snd, ?_, hA.dec⟩
    obtain ⟨c, hc, h1⟩ := hA.ll
    refine ⟨c, hc, fun x hx y hy => (h1 x hx y hy).trans ?_⟩
    rw [Prod.norm_def]
    refine max_le ?_ le_rfl
    have : (g' x - g' y).1 = 0 := Subsingleton.elim _ _
    rw [this, norm_zero]; exact norm_nonneg _

end P6c
end OMA368
end

noncomputable section
open Set Metric Topology Filter MeasureTheory
open scoped ContDiff InnerProductSpace
namespace OMA368

section P7a

theorem KI_sum {w : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (m : ℕ) (x : Rn w) : ∃ (S : Finset (Fin (w + 1) → ℤ)) (a : (Fin (w + 1) → ℤ) → ℝ),
      ∀ f : Rn w → F, KI m f x = ∑ z ∈ S, a z • f (ndv m z) := by
  classical
  set u : Fin (w + 1) → ℝ := fun j => (m:ℝ) * Zs j.val x with hu
  set Ez : (Fin (w + 1) → ℤ) → Set ℝ := fun z => Ico (0:ℝ) 1 ∩ {θ | (fun j => ⌊u j + θ⌋) = z} with hE
  set S : Finset (Fin (w + 1) → ℤ) := Fintype.piFinset (fun j => Finset.Icc ⌊u j⌋ (⌊u j⌋ + 1)) with hS
  have hmem : ∀ θ ∈ Ico (0:ℝ) 1, nz0 m x θ ∈ S := by
    intro θ hθ
    rw [hS, Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Icc]
    refine ⟨Int.floor_le_floor (by linarith [hθ.1]), ?_⟩
    have : ⌊u j + θ⌋ ≤ ⌊u j + 1⌋ := Int.floor_le_floor (by linarith [hθ.2])
    rw [Int.floor_add_one] at this; exact this
  have hmeas : ∀ z, MeasurableSet (Ez z) := by
    intro z
    refine measurableSet_Ico.inter ?_
    have hm : Measurable (fun θ : ℝ => (fun j => ⌊u j + θ⌋ : Fin (w + 1) → ℤ)) :=
      measurable_pi_lambda _ (fun j => Int.measurable_floor.comp (measurable_const.add measurable_id))
    exact hm (measurableSet_singleton z)
  refine ⟨S, fun z => volume.real (Ez z), fun f => ?_⟩
  have h1 : KI m f x = ∫ θ in Ico (0:ℝ) 1, ∑ z ∈ S, (Ez z).indicator (fun _ => f (ndv m z)) θ := by
    refine setIntegral_congr_fun measurableSet_Ico (fun θ hθ => ?_)
    rw [Finset.sum_eq_single (nz0 m x θ)]
    · rw [indicator_of_mem]
      · rfl
      · exact ⟨hθ, rfl⟩
    · intro z _ hz
      exact indicator_of_notMem (fun h => hz h.2.symm) _
    · intro h; exact absurd (hmem θ hθ) h
  rw [h1, integral_finset_sum]
  · refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [integral_indicator_const _ (hmeas z), measureReal_restrict_apply (hmeas z)]
    congr 2
    exact inter_eq_left.2 (fun θ hθ => hθ.1)
  · intro z _
    exact (integrable_const (f (ndv m z))).indicator (hmeas z)

theorem KI_sm {w : ℕ} {B F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (m : ℕ) (x : Rn w) {Φ : B × Rn w → F}
    (hΦ : ContDiff ℝ ∞ Φ) : ContDiff ℝ ∞ (fun b => KI m (fun z => Φ (b, z)) x) := by
  obtain ⟨S, a, h⟩ := KI_sum (F := F) m x
  simp_rw [h]
  refine ContDiff.sum (fun z _ => ?_)
  exact contDiff_const.smul (hΦ.comp (contDiff_id.prodMk contDiff_const))

theorem KI_congr {w : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} (hm : 0 < m)
    {σ : Finset (Fin w)} {x : Rn w} (hx : x ∈ Dl σ) {f g : Rn w → F} (h : ∀ z ∈ Dl σ, f z = g z) :
    KI m f x = KI m g x :=
  setIntegral_congr_fun measurableSet_Ico (fun θ hθ => h _ (node_mem hm hx hθ))

theorem KI_fix {w : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {m : ℕ} (hm : 0 < m) {σ : Finset (Fin w)} {x : Rn w} (hx : x ∈ Dl σ) {f : Rn w → F} (P : F →L[ℝ] F)
    (h : ∀ z ∈ Dl σ, P (f z) = f z) : P (KI m f x) = KI m f x := by
  have h1 : KI m (fun z => P (f z)) x = P (KI m f x) := P.integral_comp_comm (integrable_node m x f)
  rw [← h1]; exact KI_congr hm hx h

variable {v : ℕ}

/-- water filling relation -/
structure Gd (b q : Rn v) (s : ℝ) : Prop where
  s0 : 0 ≤ s
  s1 : s ≤ 1
  le : ∀ i, s * q i ≤ b i
  mx : ∀ i, s * q i < b i → ∀ i', q i' ≤ q i

theorem wf_dist {b q q' : Rn v} {s s' : ℝ} (h : Gd b q s) (h' : Gd b q' s') (hq : ∑ i, q i = 1)
    (hq' : ∑ i, q' i = 1) : ‖s • q - s' • q'‖ ≤ |s - s'| := by
  have key : ∀ {q q' : Rn v} {s s' : ℝ}, ∑ i, q i = 1 → ∑ i, q' i = 1 → (∀ i, s * q i ≤ s' * q' i) →
      ‖s • q - s' • q'‖ ≤ |s - s'| := by
    intro q q' s s' hq hq' hle
    have hs : ∑ i, (s' * q' i - s * q i) = s' - s := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hq, hq', mul_one, mul_one]
    rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
    intro i
    have h1 := Finset.single_le_sum (f := fun i => s' * q' i - s * q i)
      (fun i _ => sub_nonneg.2 (hle i)) (Finset.mem_univ i)
    rw [hs] at h1
    have h2 := sub_nonneg.2 (hle i)
    show |s * q i - s' * q' i| ≤ |s - s'|
    rw [abs_sub_comm, abs_of_nonneg h2, abs_sub_comm]
    exact h1.trans (le_abs_self _)
  by_cases h1 : ∀ i, s * q i ≤ s' * q' i
  · exact key hq hq' h1
  · have h2 : ∀ i, s' * q' i ≤ s * q i := by
      push Not at h1
      obtain ⟨i, hi⟩ := h1
      intro j
      by_contra hj
      push Not at hj
      have e1 := h'.mx i (hi.trans_le (h.le i)) j
      have e2 := h.mx j (hj.trans_le (h'.le j)) i
      have e3 := mul_le_mul_of_nonneg_left e1 h'.s0
      have e4 := mul_le_mul_of_nonneg_left e2 h.s0
      linarith
    rw [norm_sub_rev, abs_sub_comm]
    exact key hq' hq h2

theorem wf_exists {ρ : Finset (Fin v)} {b : Rn v} (hb : b ∈ Dl ρ) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ∃ q ∈ Dl ρ, Gd b q s := by
  have hc : ContinuousOn (fun l : ℝ => ∑ i, min (b i) l) (Icc 0 1) :=
    (continuous_finset_sum _ (fun i _ => continuous_const.min continuous_id)).continuousOn
  have h0 : ∑ i, min (b i) (0:ℝ) = 0 := Finset.sum_eq_zero (fun i _ => min_eq_right (hb.1 i))
  have h1 : ∑ i, min (b i) (1:ℝ) = 1 := by
    rw [← hb.2.1]
    exact Finset.sum_congr rfl (fun i _ => min_eq_left (by rw [hb.2.1]; exact Dl_le_one hb i))
  have h2 := intermediate_value_Icc (zero_le_one' ℝ) hc
  simp only [h0, h1] at h2
  obtain ⟨l, hl, hls⟩ := h2 ⟨hs.le, hs1⟩
  simp only at hls
  have e : ∀ i, s * (s⁻¹ * min (b i) l) = min (b i) l := fun i => by
    rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  refine ⟨fun i => s⁻¹ * min (b i) l, ⟨fun i => ?_, ?_, fun i hi => ?_⟩, hs.le, hs1, fun i => ?_, fun i hi i' => ?_⟩
  · exact mul_nonneg (inv_pos.2 hs).le (le_min (hb.1 i) hl.1)
  · rw [← Finset.mul_sum, hls, inv_mul_cancel₀ hs.ne']
  · show s⁻¹ * min (b i) l = 0
    rw [hb.2.2 i hi, min_eq_left hl.1, mul_zero]
  · show s * (s⁻¹ * min (b i) l) ≤ b i
    rw [e]; exact min_le_left _ _
  · have hi' : s * (s⁻¹ * min (b i) l) < b i := hi
    rw [e] at hi'
    have h3 : min (b i) l = l := by
      rcases min_choice (b i) l with h | h
      · rw [h] at hi'; exact absurd hi' (lt_irrefl _)
      · exact h
    show s⁻¹ * min (b i') l ≤ s⁻¹ * min (b i) l
    rw [h3]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (inv_pos.2 hs).le

theorem s_abs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n n' : E} {s s' : ℝ}
    (hs : 0 ≤ s) (hs' : 0 ≤ s') (hn : ‖n‖ = 1) (hn' : ‖n'‖ = 1) : |s - s'| ≤ ‖s • n - s' • n'‖ := by
  have h1 : ‖s • n‖ = s := by rw [norm_smul, hn, mul_one, Real.norm_of_nonneg hs]
  have h2 : ‖s' • n'‖ = s' := by rw [norm_smul, hn', mul_one, Real.norm_of_nonneg hs']
  have := abs_norm_sub_norm_le (s • n) (s' • n')
  rwa [h1, h2] at this

theorem s_dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n n' : E} {s s' : ℝ}
    (hs : 0 ≤ s) (hn' : ‖n'‖ ≤ 1) : s * ‖n - n'‖ ≤ ‖s • n - s' • n'‖ + |s - s'| := by
  have h1 : s • (n - n') = (s • n - s' • n') + (s' - s) • n' := by rw [smul_sub, sub_smul]; abel
  have h2 : s * ‖n - n'‖ = ‖s • (n - n')‖ := by rw [norm_smul, Real.norm_of_nonneg hs]
  rw [h2, h1]
  refine (norm_add_le _ _).trans ?_
  gcongr
  rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
  exact mul_le_of_le_one_right (abs_nonneg _) hn'

theorem disc_surj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (N : Submodule ℝ E) {η : E → E} (hN : ∀ x ∈ N, η x ∈ N)
    (hL : ∀ x ∈ N, ∀ y ∈ N, ‖η x - η y‖ ≤ 1/4 * ‖x - y‖) (h0 : ∀ x, 3/4 ≤ ‖x‖ → η x = 0)
    (hz : η 0 = 0) {w : E} (hw : w ∈ N) (hw1 : ‖w‖ ≤ 1) : ∃ x ∈ N, ‖x‖ ≤ 1 ∧ x + η x = w := by
  let f : N → N := fun x => ⟨w - η x, N.sub_mem hw (hN x x.2)⟩
  obtain ⟨x, hx, hfx⟩ := contr_ball (f := f) (c := 0) (ρ := 2) (by norm_num) (by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx ⊢
    have h1 := hL x x.2 0 N.zero_mem
    rw [hz, sub_zero, sub_zero] at h1
    have h2 : ‖(x:E)‖ ≤ 2 := hx
    show ‖w - η x‖ ≤ 2
    refine (norm_sub_le _ _).trans ?_
    linarith) (by
    intro x _ y _
    have h1 := hL x x.2 y y.2
    show ‖(w - η x) - (w - η y)‖ ≤ 1/2 * ‖(x:E) - y‖
    rw [sub_sub_sub_cancel_left, norm_sub_rev]
    have := norm_nonneg ((x:E) - y)
    linarith)
  have h2 : w - η x = x := congrArg Subtype.val hfx
  refine ⟨x, x.2, ?_, by nth_rewrite 1 [← h2]; abel⟩
  by_contra hcon
  push Not at hcon
  rw [h0 x (by linarith), sub_zero] at h2
  rw [← h2] at hcon; linarith

end P7a
end OMA368
end

noncomputable section
open Set Metric Topology Filter
open scoped ContDiff InnerProductSpace
namespace OMA368

section P7b
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {v : ℕ} {K : Cx (Fin v)} {M0 : Set E} {Pi : Rn v → E →L[ℝ] E} {D : Rn v × E → E}

structure S2D (K : Cx (Fin v)) (M0 : Set E) (Pi : Rn v → E →L[ℝ] E) (D : Rn v × E → E) {w : ℕ}
    (L : Cx (Fin w)) (g : Rn w → E) (q : Rn w → Rn v) (u : Rn w → E) : Prop where
  inj : InjOn g L.real
  img : g '' L.real = Wo K M0 Pi D
  fc : ∀ σ ∈ L.faces, Sm g (Dl σ) ∧ LL g (Dl σ) ∧ Dc K Pi D w σ g
  qu : ∀ z ∈ L.real, g z ∈ Bdd K Pi D → (q z, u z) ∈ EE K.real Pi 2 ∧ ‖u z‖ = 1 ∧ g z = D (q z, u z)

/-- transport facts -/
structure TD (K : Cx (Fin v)) (Pi : Rn v → E →L[ℝ] E) (R Ri : Rn v → E → Rn v → E) : Prop where
  self : ∀ q ∈ K.real, ∀ u, ‖u‖ = 1 → R q u q = u
  fwd : ∀ ρ ∈ K.faces, ∀ q ∈ Dl ρ, ∀ b ∈ Dl ρ, ∀ u, Pi q u = u → ‖u‖ = 1 →
        Pi b (R q u b) = R q u b ∧ ‖R q u b‖ = 1 ∧ Ri q (R q u b) b = u
  bwd : ∀ ρ ∈ K.faces, ∀ q ∈ Dl ρ, ∀ b ∈ Dl ρ, ∀ w, Pi b w = w → ‖w‖ = 1 →
        Pi q (Ri q w b) = Ri q w b ∧ ‖Ri q w b‖ = 1 ∧ R q (Ri q w b) b = w
  smR : ∀ ρ ∈ K.faces, Sm (fun x : (Rn v × E) × Rn v => R x.1.1 x.1.2 x.2)
        {x | x.1.1 ∈ Dl ρ ∧ x.2 ∈ Dl ρ ∧ Pi x.1.1 x.1.2 = x.1.2 ∧ ‖x.1.2‖ = 1}
  smRi : ∀ ρ ∈ K.faces, Sm (fun x : (Rn v × E) × Rn v => Ri x.1.1 x.1.2 x.2)
        {x | x.1.1 ∈ Dl ρ ∧ x.2 ∈ Dl ρ ∧ Pi x.2 x.1.2 = x.1.2 ∧ ‖x.1.2‖ = 1}

theorem DB.td (h : DB K M0 Pi D) : ∃ R Ri, TD K Pi R Ri := by
  obtain ⟨R, Ri, h1, h2⟩ := transport K Pi h.smPi h.idem
  exact ⟨R, Ri, h1, fun ρ hρ => (h2 ρ hρ).1, fun ρ hρ => (h2 ρ hρ).2.1, fun ρ hρ => (h2 ρ hρ).2.2.1,
    fun ρ hρ => (h2 ρ hρ).2.2.2⟩

theorem TRi_compact {ρ : Finset (Fin v)} (hs : Sm Pi (Dl ρ)) :
    IsCompact {x : (Rn v × E) × Rn v | x.1.1 ∈ Dl ρ ∧ x.2 ∈ Dl ρ ∧ Pi x.2 x.1.2 = x.1.2 ∧ ‖x.1.2‖ = 1} := by
  obtain ⟨φ, h1, h2⟩ := hs
  have : {x : (Rn v × E) × Rn v | x.1.1 ∈ Dl ρ ∧ x.2 ∈ Dl ρ ∧ Pi x.2 x.1.2 = x.1.2 ∧ ‖x.1.2‖ = 1} =
      ((Dl ρ ×ˢ sphere (0:E) 1) ×ˢ Dl ρ) ∩ {x | φ x.2 x.1.2 = x.1.2} := by
    ext x; simp only [mem_setOf_eq, mem_inter_iff, mem_prod, mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨a, b, c, d⟩; exact ⟨⟨⟨a, d⟩, b⟩, by rw [← h2 b]; exact c⟩
    · rintro ⟨⟨⟨a, d⟩, b⟩, c⟩; exact ⟨a, b, by rw [h2 b]; exact c, d⟩
  rw [this]
  refine (((isCompact_Dl ρ).prod (isCompact_sphere _ _)).prod (isCompact_Dl ρ)).inter_right ?_
  exact isClosed_eq ((h1.continuous.comp continuous_snd).clm_apply (continuous_snd.comp continuous_fst))
    (continuous_snd.comp continuous_fst)

theorem Gd.mem {b q : Rn v} {s : ℝ} (h : Gd b q s) {ρ ρ' : Finset (Fin v)} (hb : b ∈ Dl ρ')
    (hq : q ∈ Dl ρ) : b ∈ Dl ρ := by
  refine ⟨hb.1, hb.2.1, fun i hi => ?_⟩
  by_contra hne
  have h1 : 0 < b i := lt_of_le_of_ne (hb.1 i) (Ne.symm hne)
  have h2 := h.mx i (by rw [hq.2.2 i hi, mul_zero]; exact h1)
  have h3 : ∑ i', q i' ≤ 0 := Finset.sum_nonpos (fun i' _ => (h2 i').trans (hq.2.2 i hi).le)
  rw [hq.2.1] at h3; linarith

theorem dl_norm {ι : Type*} [Fintype ι] {ρ : Finset ι} {b : ι → ℝ} (hb : b ∈ Dl ρ) : ‖b‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (hb.1 i)]
  have := Finset.single_le_sum (f := b) (fun i _ => hb.1 i) (Finset.mem_univ i)
  rw [hb.2.1] at this; exact this

variable {w : ℕ} {L : Cx (Fin w)} {g : Rn w → E} {q : Rn w → Rn v} {u : Rn w → E}

def JF (K : Cx (Fin v)) (Pi : Rn v → E →L[ℝ] E) (D : Rn v × E → E) (L : Cx (Fin w)) (g : Rn w → E)
    (σ : Finset (Fin w)) : Prop := σ ∈ L.faces ∧ ∀ z ∈ Dl σ, g z ∈ Bdd K Pi D

theorem S2D.J1 (hD : DB K M0 Pi D) (h : S2D K M0 Pi D L g q u) {σ : Finset (Fin w)} (hσ : JF K Pi D L g σ) :
    ∃ ρ ∈ K.faces, ∃ (i0 : Fin v) (Q : Fin w → Rn v), (∀ z ∈ Dl σ, q z = lin Q z ∧ q z ∈ Ch ρ i0) ∧ Sm u (Dl σ) := by
  classical
  obtain ⟨-, -, ℓ, h1, h2, h3⟩ := h.fc σ hσ.1
  have h0 : ∀ z ∈ Dl σ, lin ℓ z = 0 := fun z hz => (h2 z hz).1 (hσ.2 z hz)
  obtain ⟨i, hi⟩ := L.nonempty σ hσ.1
  obtain ⟨ρ, hρ, i0, Q, φ, h4, h5⟩ := h3 ⟨_, single_mem_Dl hi, h0 _ (single_mem_Dl hi)⟩
  have h6 : ∀ z ∈ Dl σ, q z = lin Q z ∧ u z = φ z := by
    intro z hz
    obtain ⟨a, b, c, d⟩ := h5 z hz (h0 z hz)
    obtain ⟨a', b', c'⟩ := h.qu z (mem_real hσ.1 hz) (hσ.2 z hz)
    rw [c'] at d
    have := hD.D_eq a' ⟨mem_real hρ a.1, b, by rw [c]; norm_num⟩ d
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  refine ⟨ρ, hρ, i0, Q, fun z hz => ⟨(h6 z hz).1, ?_⟩, ?_⟩
  · rw [(h6 z hz).1]; exact (h5 z hz (h0 z hz)).1
  · exact (h4.mono (fun z hz => ⟨hz, h0 z hz⟩)).congr (fun z hz => (h6 z hz).2)

theorem S2D.J0 (h : S2D K M0 Pi D L g q u) {σ : Finset (Fin w)} (hσ : σ ∈ L.faces) {z : Rn w}
    (hz : z ∈ Dl σ) (hzb : g z ∈ Bdd K Pi D) :
    ∃ σ0, JF K Pi D L g σ0 ∧ ∀ z' ∈ Dl σ, g z' ∈ Bdd K Pi D → z' ∈ Dl σ0 := by
  classical
  obtain ⟨-, -, ℓ, h1, h2, h3⟩ := h.fc σ hσ
  set σ0 := σ.filter (fun i => ℓ i = 0) with hσ0
  have hsub : σ0 ⊆ σ := Finset.filter_subset _ _
  have key : ∀ z' ∈ Dl σ, g z' ∈ Bdd K Pi D → z' ∈ Dl σ0 := by
    intro z' hz' hb
    have h4 := (h2 z' hz').1 hb
    rw [lin_apply] at h4
    have h5 : ∀ i ∈ Finset.univ, 0 ≤ z' i • ℓ i := by
      intro i _
      by_cases hi : i ∈ σ
      · exact smul_nonneg (hz'.1 i) (h1 i hi)
      · rw [hz'.2.2 i hi, zero_smul]
    have h6 := (Finset.sum_eq_zero_iff_of_nonneg h5).1 h4
    refine ⟨hz'.1, hz'.2.1, fun i hi => ?_⟩
    by_cases hiσ : i ∈ σ
    · have h7 : ℓ i ≠ 0 := fun h => hi (Finset.mem_filter.2 ⟨hiσ, h⟩)
      have h8 := h6 i (Finset.mem_univ i)
      rcases smul_eq_zero.1 h8 with h9 | h9
      · exact h9
      · exact absurd h9 h7
    · exact hz'.2.2 i hiσ
  refine ⟨σ0, ⟨L.down σ hσ σ0 hsub (Dl_ne (key z hz hzb)), fun z' hz' => ?_⟩, key⟩
  refine (h2 z' (Dl_mono hsub hz')).2 ?_
  rw [lin_apply]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  by_cases hi : i ∈ σ0
  · rw [(Finset.mem_filter.1 hi).2, smul_zero]
  · rw [hz'.2.2 i hi, zero_smul]

variable {R Ri : Rn v → E → Rn v → E}

/-- facts on n = R (q z) (u z) b -/
theorem S2D.nf (hT : TD K Pi R Ri) (h : S2D K M0 Pi D L g q u) {z : Rn w} (hz : z ∈ L.real)
    (hzb : g z ∈ Bdd K Pi D) {ρ : Finset (Fin v)} (hρ : ρ ∈ K.faces) (hq : q z ∈ Dl ρ) {b : Rn v} (hb : b ∈ Dl ρ) :
    Pi b (R (q z) (u z) b) = R (q z) (u z) b ∧ ‖R (q z) (u z) b‖ = 1 ∧ Ri (q z) (R (q z) (u z) b) b = u z := by
  obtain ⟨a, b', c⟩ := h.qu z hz hzb
  exact hT.fwd ρ hρ _ hq b hb _ a.2.1 b'

theorem S2D.KE (hD : DB K M0 Pi D) (hT : TD K Pi R Ri) (h : S2D K M0 Pi D L g q u)
    {σ : Finset (Fin w)} (hσ : JF K Pi D L g σ) :
    ∃ C > 0, ∀ b ∈ K.real, ∀ z ∈ Dl σ, ∀ z' ∈ Dl σ, ∀ s s', Gd b (q z) s → Gd b (q z') s' →
      s * ‖z - z'‖ ≤ C * ‖s • R (q z) (u z) b - s' • R (q z') (u z') b‖ := by
  obtain ⟨ρ, hρ, i0, Q, h1, h2⟩ := h.J1 hD hσ
  obtain ⟨c, hc, hg⟩ := (h.fc σ hσ.1).2.1
  obtain ⟨C1, hC1, hRi⟩ := (hT.smRi ρ hρ).lip (TRi_compact (hD.smPi ρ hρ))
  obtain ⟨C2, hC2, hDl⟩ := (hD.sm ρ hρ).lip (EE_compact (isCompact_Dl ρ) (hD.smPi ρ hρ) 2)
  refine ⟨c⁻¹ * (C2 * (2 + C1 * 2)), by positivity, fun b hbK z hz z' hz' s s' hG hG' => ?_⟩
  obtain ⟨ρ', hρ', hb'⟩ := hbK
  have hqz := (h1 z hz).2.1
  have hqz' := (h1 z' hz').2.1
  have hb : b ∈ Dl ρ := hG.mem hb' hqz
  have hzr := mem_real hσ.1 hz
  have hzr' := mem_real hσ.1 hz'
  obtain ⟨n1, n2, n3⟩ := h.nf hT hzr (hσ.2 z hz) hρ hqz hb
  obtain ⟨n1', n2', n3'⟩ := h.nf hT hzr' (hσ.2 z' hz') hρ hqz' hb
  set n := R (q z) (u z) b
  set n' := R (q z') (u z') b
  set Δ := ‖s • n - s' • n'‖ with hΔ
  have e1 : |s - s'| ≤ Δ := s_abs hG.s0 hG'.s0 n2 n2'
  have e2 : s * ‖q z - q z'‖ ≤ 2 * Δ := by
    have := s_dir (n := q z) (n' := q z') (s := s) (s' := s') hG.s0 (dl_norm hqz')
    have h3 := wf_dist hG hG' hqz.2.1 hqz'.2.1
    linarith
  have e3 : s * ‖n - n'‖ ≤ 2 * Δ := by
    have := s_dir (n := n) (n' := n') (s := s) (s' := s') hG.s0 n2'.le
    linarith
  have e4 : ‖u z - u z'‖ ≤ C1 * max ‖q z - q z'‖ ‖n - n'‖ := by
    have := hRi ((q z, n), b) ⟨hqz, hb, n1, n2⟩ ((q z', n'), b) ⟨hqz', hb, n1', n2'⟩
    simp only [n3, n3'] at this
    refine this.trans (le_of_eq ?_)
    simp [Prod.norm_def]
  have e5 : s * ‖u z - u z'‖ ≤ C1 * (2 * Δ) := by
    calc s * ‖u z - u z'‖ ≤ s * (C1 * max ‖q z - q z'‖ ‖n - n'‖) := mul_le_mul_of_nonneg_left e4 hG.s0
      _ = C1 * max (s * ‖q z - q z'‖) (s * ‖n - n'‖) := by rw [← mul_max_of_nonneg _ _ hG.s0]; ring
      _ ≤ _ := by gcongr; exact max_le e2 e3
  obtain ⟨a1, a2, a3⟩ := h.qu z hzr (hσ.2 z hz)
  obtain ⟨b1, b2, b3⟩ := h.qu z' hzr' (hσ.2 z' hz')
  have e6 : c * ‖z - z'‖ ≤ C2 * max ‖q z - q z'‖ ‖u z - u z'‖ := by
    refine (hg z hz z' hz').trans ?_
    rw [a3, b3]
    exact hDl _ ⟨hqz, a1.2⟩ _ ⟨hqz', b1.2⟩
  have e7 : c * (s * ‖z - z'‖) ≤ C2 * (2 + C1 * 2) * Δ := by
    calc c * (s * ‖z - z'‖) = s * (c * ‖z - z'‖) := by ring
      _ ≤ s * (C2 * max ‖q z - q z'‖ ‖u z - u z'‖) := mul_le_mul_of_nonneg_left e6 hG.s0
      _ = C2 * max (s * ‖q z - q z'‖) (s * ‖u z - u z'‖) := by rw [← mul_max_of_nonneg _ _ hG.s0]; ring
      _ ≤ C2 * ((2 + C1 * 2) * Δ) := by
          have hΔ0 : 0 ≤ Δ := norm_nonneg _
          gcongr
          exact max_le (by nlinarith) (by nlinarith)
      _ = _ := by ring
  rw [mul_assoc c⁻¹, inv_mul_eq_div, le_div_iff₀ hc]
  linarith

/-- the Kuhn error -/
def dlt (R : Rn v → E → Rn v → E) (q : Rn w → Rn v) (u : Rn w → E) (m : ℕ) (b : Rn v) (z : Rn w) : E :=
  KI m (fun z => R (q z) (u z) b) z - R (q z) (u z) b

theorem S2D.smf (hD : DB K M0 Pi D) (hT : TD K Pi R Ri) (h : S2D K M0 Pi D L g q u)
    {σ : Finset (Fin w)} (hσ : JF K Pi D L g σ) {ρ : Finset (Fin v)} (hρ : ρ ∈ K.faces) {Q : Fin w → Rn v}
    (h1 : ∀ z ∈ Dl σ, q z = lin Q z ∧ q z ∈ Dl ρ) (h2 : Sm u (Dl σ)) :
    Sm (fun p : Rn v × Rn w => R (q p.2) (u p.2) p.1) (Dl ρ ×ˢ Dl σ) := by
  have hq : Sm (fun p : Rn v × Rn w => q p.2) (Dl ρ ×ˢ Dl σ) :=
    (ContDiff.sm ((contDiff_lin Q).comp contDiff_snd) _).congr (fun p hp => (h1 p.2 hp.2).1)
  have hu : Sm (fun p : Rn v × Rn w => u p.2) (Dl ρ ×ˢ Dl σ) :=
    Sm.comp h2 (ContDiff.sm contDiff_snd _) (fun p hp => hp.2)
  refine Sm.comp (hT.smR ρ hρ) (f := fun p : Rn v × Rn w => ((q p.2, u p.2), p.1))
    ((hq.prodMk hu).prodMk (ContDiff.sm contDiff_fst _)) ?_
  rintro ⟨b, z⟩ ⟨hb, hz⟩
  obtain ⟨a1, a2, a3⟩ := h.qu z (mem_real hσ.1 hz) (hσ.2 z hz)
  exact ⟨(h1 z hz).2, hb, a1.2.1, a2⟩

theorem S2D.exm (hD : DB K M0 Pi D) (hT : TD K Pi R Ri) (h : S2D K M0 Pi D L g q u)
    {κ : ℝ → ℝ} {A : ℝ} (hA : 0 < A) (hκ0 : ∀ s, 0 ≤ s → s ≤ 1 → 0 ≤ κ s ∧ κ s ≤ s)
    (hκ : ∀ s s', 0 ≤ s → s ≤ 1 → 0 ≤ s' → s' ≤ 1 → |κ s - κ s'| ≤ A * |s - s'|) :
    ∃ m : ℕ, 0 < m ∧ ∀ σ, JF K Pi D L g σ → ∀ b ∈ K.real, ∀ z ∈ Dl σ, ∀ z' ∈ Dl σ, ∀ s s',
      ‖z - z'‖ ≤ 1 / m → Gd b (q z) s → Gd b (q z') s' →
      ‖κ s • dlt R q u m b z - κ s' • dlt R q u m b z'‖ ≤
        1/4 * ‖s • R (q z) (u z) b - s' • R (q z') (u z') b‖ := by
  have key : ∀ σ : {σ // JF K Pi D L g σ}, ∀ᶠ m : ℕ in atTop, 0 < m ∧ ∀ b ∈ K.real, ∀ z ∈ Dl σ.1, ∀ z' ∈ Dl σ.1, ∀ s s',
      ‖z - z'‖ ≤ 1 / m → Gd b (q z) s → Gd b (q z') s' →
      ‖κ s • dlt R q u m b z - κ s' • dlt R q u m b z'‖ ≤
        1/4 * ‖s • R (q z) (u z) b - s' • R (q z') (u z') b‖ := by
    rintro ⟨σ, hσ⟩
    obtain ⟨C, hC, hKE⟩ := h.KE hD hT hσ
    obtain ⟨ρ, hρ, i0, Q, h1, h2⟩ := h.J1 hD hσ
    have hsm := h.smf hD hT hσ hρ (fun z hz => ⟨(h1 z hz).1, (h1 z hz).2.1⟩) h2
    have hε : 0 < 1 / (4 * (C + A)) := by positivity
    filter_upwards [KU σ (isCompact_Dl ρ) (f := fun b z => R (q z) (u z) b) hsm hε] with m hm
    refine ⟨hm.1, fun b hbK z hz z' hz' s s' hzz hG hG' => ?_⟩
    have hKE' := hKE b hbK z hz z' hz' s s' hG hG'
    obtain ⟨ρ', hρ', hb'⟩ := hbK
    have hqz := (h1 z hz).2.1
    have hqz' := (h1 z' hz').2.1
    have hb : b ∈ Dl ρ := hG.mem hb' hqz
    have hzr := mem_real hσ.1 hz
    have hzr' := mem_real hσ.1 hz'
    obtain ⟨n1, n2, n3⟩ := h.nf hT hzr (hσ.2 z hz) hρ hqz hb
    obtain ⟨n1', n2', n3'⟩ := h.nf hT hzr' (hσ.2 z' hz') hρ hqz' hb
    have e1 := s_abs hG.s0 hG'.s0 n2 n2'
    have e2 := (hm.2 b hb z hz).2 z' hz' hzz
    have e3 := (hm.2 b hb z' hz').1
    set Δ := ‖s • R (q z) (u z) b - s' • R (q z') (u z') b‖
    have hΔ0 : 0 ≤ Δ := norm_nonneg _
    set ε := 1 / (4 * (C + A)) with hεd
    have e4 : κ s • dlt R q u m b z - κ s' • dlt R q u m b z' =
        κ s • (dlt R q u m b z - dlt R q u m b z') + (κ s - κ s') • dlt R q u m b z' := by
      rw [smul_sub, sub_smul]; abel
    rw [e4]
    have hk := hκ0 s hG.s0 hG.s1
    calc _ ≤ κ s * (ε * ‖z - z'‖) + (A * |s - s'|) * ε := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_of_nonneg hk.1]
            exact mul_le_mul_of_nonneg_left e2 hk.1
          · rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul (hκ s s' hG.s0 hG.s1 hG'.s0 hG'.s1) e3 (norm_nonneg _) (by positivity)
      _ ≤ s * (ε * ‖z - z'‖) + (A * Δ) * ε := by gcongr; exact hk.2
      _ = ε * (s * ‖z - z'‖ + A * Δ) := by ring
      _ ≤ ε * (C * Δ + A * Δ) := by gcongr
      _ = 1/4 * Δ := by rw [hεd]; field_simp
  have := (eventually_all.2 key).and (eventually_gt_atTop 0)
  obtain ⟨m, hm, hm0⟩ := this.exists
  exact ⟨m, hm0, fun σ hσ => (hm ⟨σ, hσ⟩).2⟩

end P7b
end OMA368
end

noncomputable section
open Set Metric Topology Filter
open scoped ContDiff InnerProductSpace
namespace OMA368

section P7c
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {v : ℕ} {K : Cx (Fin v)} {M0 : Set E} {Pi : Rn v → E →L[ℝ] E} {D : Rn v × E → E}
variable {w : ℕ} {L : Cx (Fin w)} {g : Rn w → E} {q : Rn w → Rn v} {u : Rn w → E}
variable {R Ri : Rn v → E → Rn v → E}
variable {w' : ℕ} {L' : Cx (Fin w')} {c : Fin w' → Rn w} {m : ℕ} {κ : ℝ → ℝ}

structure FA (L : Cx (Fin w)) (m : ℕ) (L' : Cx (Fin w')) (c : Fin w' → Rn w) : Prop where
  pos : 0 < m
  inj : InjOn (lin c) L'.real
  img : lin c '' L'.real = L.real
  fc : ∀ σ' ∈ L'.faces, (∃ σ ∈ L.faces, MapsTo (lin c) (Dl σ') (Dl σ)) ∧ Kcell m c σ'

def JJ (K : Cx (Fin v)) (Pi : Rn v → E →L[ℝ] E) (D : Rn v × E → E) (g : Rn w → E) (L' : Cx (Fin w'))
    (c : Fin w' → Rn w) : Set (Finset (Fin w')) := {τ | τ ∈ L'.faces ∧ ∀ i ∈ τ, g (c i) ∈ Bdd K Pi D}

theorem FA.vert (hF : FA L m L' c) {τ : Finset (Fin w')} {A : Set (Rn w)} (h : MapsTo (lin c) (Dl τ) A)
    {i : Fin w'} (hi : i ∈ τ) : c i ∈ A := by
  classical
  have := h (single_mem_Dl hi)
  rwa [lin_single] at this

theorem FA.Ja (hF : FA L m L' c) (h : S2D K M0 Pi D L g q u) {τ : Finset (Fin w')}
    (hτ : τ ∈ JJ K Pi D g L' c) : ∃ σ0, JF K Pi D L g σ0 ∧ MapsTo (lin c) (Dl τ) (Dl σ0) := by
  obtain ⟨⟨σ, hσ, hm⟩, -⟩ := hF.fc τ hτ.1
  obtain ⟨i, hi⟩ := L'.nonempty τ hτ.1
  obtain ⟨σ0, h1, h2⟩ := h.J0 hσ (hF.vert hm hi) (hτ.2 i hi)
  exact ⟨σ0, h1, fun t ht => lin_mem (convex_Dl σ0) (fun j hj => h2 _ (hF.vert hm hj) (hτ.2 j hj)) ht⟩

theorem FA.Jb (hF : FA L m L' c) (h : S2D K M0 Pi D L g q u) {z' : Rn w'} (hz : z' ∈ L'.real)
    (hb : g (lin c z') ∈ Bdd K Pi D) : ∃ τ ∈ JJ K Pi D g L' c, z' ∈ Dl τ ∧ ∀ i ∈ τ, z' i ≠ 0 := by
  classical
  obtain ⟨σ', hσ', hz'⟩ := hz
  obtain ⟨⟨σ, hσ, hm⟩, -⟩ := hF.fc σ' hσ'
  obtain ⟨σ0, h1, h2⟩ := h.J0 hσ (hm hz') hb
  have h3 := h2 _ (hm hz') hb
  set τ := Finset.univ.filter (fun i => z' i ≠ 0) with hτ
  have hsub : τ ⊆ σ' := by
    intro i hi
    by_contra hne
    exact (Finset.mem_filter.1 hi).2 (hz'.2.2 i hne)
  have hzτ : z' ∈ Dl τ := by
    refine ⟨hz'.1, hz'.2.1, fun i hi => ?_⟩
    by_contra hne
    exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, hne⟩)
  refine ⟨τ, ⟨L'.down σ' hσ' τ hsub (Dl_ne hzτ), fun i hi => ?_⟩, hzτ, fun i hi => (Finset.mem_filter.1 hi).2⟩
  refine h1.2 _ ?_
  have hci := hF.vert hm (hsub hi)
  refine ⟨hci.1, hci.2.1, fun k hk => ?_⟩
  have h4 := h3.2.2 k hk
  rw [lin_apply, Finset.sum_apply] at h4
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => ?_)).1 h4 i (Finset.mem_univ i)
  · rcases mul_eq_zero.1 h5 with h6 | h6
    · exact absurd h6 (Finset.mem_filter.1 hi).2
    · exact h6
  · by_cases hj : j ∈ σ'
    · exact mul_nonneg (hz'.1 j) ((hF.vert hm hj).1 k)
    · show 0 ≤ z' j * c j k
      rw [hz'.2.2 j hj, zero_mul]

theorem Bdd_Wo (hD : DB K M0 Pi D) : Bdd K Pi D ⊆ Wo K M0 Pi D := by
  rintro y ⟨x, hx, hx1, rfl⟩
  refine ⟨hD.mem x hx, ?_⟩
  rintro ⟨x', hx', hx1', he⟩
  rw [← hD.D_eq hx hx' he, hx1] at hx1'
  exact lt_irrefl _ hx1'

theorem S2D.Zex (hD : DB K M0 Pi D) (hT : TD K Pi R Ri) (h : S2D K M0 Pi D L g q u) {b : Rn v}
    (hb : b ∈ K.real) {x : E} (hx : Pi b x = x) (h0 : 0 < ‖x‖) (h1 : ‖x‖ ≤ 1) :
    ∃ z ∈ L.real, g z ∈ Bdd K Pi D ∧ Gd b (q z) ‖x‖ ∧ ‖x‖ • R (q z) (u z) b = x := by
  obtain ⟨ρ, hρ, hbρ⟩ := hb
  obtain ⟨q0, hq0, hG⟩ := wf_exists hbρ h0 h1
  have e1 : Pi b (‖x‖⁻¹ • x) = ‖x‖⁻¹ • x := by rw [map_smul, hx]
  have e2 : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
  obtain ⟨a1, a2, a3⟩ := hT.bwd ρ hρ q0 hq0 b hbρ _ e1 e2
  set u0 := Ri q0 (‖x‖⁻¹ • x) b
  have hE : (q0, u0) ∈ EE K.real Pi 2 := ⟨⟨ρ, hρ, hq0⟩, a1, by rw [a2]; norm_num⟩
  have hB : D (q0, u0) ∈ Bdd K Pi D := ⟨_, hE, a2, rfl⟩
  have hW := Bdd_Wo hD hB
  rw [← h.img] at hW
  obtain ⟨z, hz, hgz⟩ := hW
  have hzB : g z ∈ Bdd K Pi D := by rw [hgz]; exact hB
  obtain ⟨b1, b2, b3⟩ := h.qu z hz hzB
  have hqu := hD.D_eq b1 hE (b3.symm.trans hgz)
  have hq : q z = q0 := congrArg Prod.fst hqu
  have hu : u z = u0 := congrArg Prod.snd hqu
  refine ⟨z, hz, hzB, by rw [hq]; exact hG, ?_⟩
  rw [hq, hu, a3, smul_smul, mul_inv_cancel₀ h0.ne', one_smul]

theorem S2D.nf' (hT : TD K Pi R Ri) (h : S2D K M0 Pi D L g q u) {z : Rn w} (hz : z ∈ L.real)
    (hzb : g z ∈ Bdd K Pi D) {b : Rn v} (hb : b ∈ K.real) {s : ℝ} (hG : Gd b (q z) s) :
    Pi b (R (q z) (u z) b) = R (q z) (u z) b ∧ ‖R (q z) (u z) b‖ = 1 ∧ Ri (q z) (R (q z) (u z) b) b = u z := by
  obtain ⟨ρ, hρ, hq⟩ := (h.qu z hz hzb).1.1
  obtain ⟨ρ', hρ', hb'⟩ := hb
  exact h.nf hT hz hzb hρ hq (hG.mem hb' hq)

theorem S2D.Zun (hT : TD K Pi R Ri) (h : S2D K M0 Pi D L g q u) {b : Rn v} (hb : b ∈ K.real)
    {z z' : Rn w} (hz : z ∈ L.real) (hz' : z' ∈ L.real) (hzb : g z ∈ Bdd K Pi D) (hzb' : g z' ∈ Bdd K Pi D)
    {s : ℝ} (hs : 0 < s) (hG : Gd b (q z) s) (hG' : Gd b (q z') s) (he : R (q z) (u z) b = R (q z') (u z') b) :
    z = z' := by
  obtain ⟨a1, a2, a3⟩ := h.qu z hz hzb
  obtain ⟨b1, b2, b3⟩ := h.qu z' hz' hzb'
  have sum1 : ∀ {q : Rn v}, q ∈ K.real → ∑ i, q i = 1 := fun ⟨_, _, h⟩ => h.2.1
  have e1 := wf_dist hG hG' (sum1 a1.1) (sum1 b1.1)
  rw [sub_self, abs_zero] at e1
  have e2 : s • q z = s • q z' := sub_eq_zero.1 (norm_le_zero_iff.1 e1)
  have hq : q z = q z' := smul_right_injective _ hs.ne' e2
  have hu : u z = u z' := by
    rw [← (h.nf' hT hz hzb hb hG).2.2, ← (h.nf' hT hz' hzb' hb hG').2.2, he, hq]
  refine h.inj hz hz' ?_
  rw [a3, b3, hq, hu]

def etb (K : Cx (Fin v)) (Pi : Rn v → E →L[ℝ] E) (D : Rn v × E → E) (L : Cx (Fin w)) (g : Rn w → E)
    (q : Rn w → Rn v) (u : Rn w → E) (R : Rn v → E → Rn v → E) (m : ℕ) (κ : ℝ → ℝ) (b : Rn v) (x : E) : E :=
  κ ‖x‖ • dlt R q u m b (Classical.epsilon (fun z => z ∈ L.real ∧ g z ∈ Bdd K Pi D ∧ Gd b (q z) ‖x‖ ∧
    ‖x‖ • R (q z) (u z) b = x))

theorem S2D.eta_eq (hT : TD K Pi R Ri) (h : S2D K M0 Pi D L g q u) (hκ0 : κ 0 = 0) {b : Rn v}
    (hb : b ∈ K.real) {z : Rn w} (hz : z ∈ L.real) (hzb : g z ∈ Bdd K Pi D) {s : ℝ} (hG : Gd b (q z) s) :
    etb K Pi D L g q u R m κ b (s • R (q z) (u z) b) = κ s • dlt R q u m b z := by
  have hn := (h.nf' hT hz hzb hb hG).2.1
  have hs : ‖s • R (q z) (u z) b‖ = s := by rw [norm_smul, hn, mul_one, Real.norm_of_nonneg hG.s0]
  unfold etb
  rw [hs]
  rcases hG.s0.eq_or_lt with h0 | h0
  · rw [← h0, hκ0, zero_smul, zero_smul]
  · have hex : ∃ z', z' ∈ L.real ∧ g z' ∈ Bdd K Pi D ∧ Gd b (q z') s ∧
        s • R (q z') (u z') b = s • R (q z) (u z) b := ⟨z, hz, hzb, hG, rfl⟩
    have h1 := Classical.epsilon_spec hex
    set z' := Classical.epsilon (fun z' => z' ∈ L.real ∧ g z' ∈ Bdd K Pi D ∧ Gd b (q z') s ∧
        s • R (q z') (u z') b = s • R (q z) (u z) b)
    rw [h.Zun hT hb h1.1 hz h1.2.1 hzb h0 h1.2.2.1 hG (smul_right_injective _ h0.ne' h1.2.2.2)]

theorem Gd_closed (b : Rn v) (Q : Fin w → Rn v) : IsClosed {p : ℝ × Rn w | Gd b (lin Q p.2) p.1} := by
  have hl : Continuous (fun p : ℝ × Rn w => lin Q p.2) := (contDiff_lin Q).continuous.comp continuous_snd
  have hli : ∀ i, Continuous (fun p : ℝ × Rn w => lin Q p.2 i) := fun i => (continuous_apply i).comp hl
  have : {p : ℝ × Rn w | Gd b (lin Q p.2) p.1} = {p | 0 ≤ p.1} ∩ {p | p.1 ≤ 1} ∩ (⋂ i, {p | p.1 * lin Q p.2 i ≤ b i}) ∩
      (⋂ i, ({p | b i ≤ p.1 * lin Q p.2 i} ∪ ⋂ i', {p | lin Q p.2 i' ≤ lin Q p.2 i})) := by
    ext p
    simp only [mem_setOf_eq, mem_inter_iff, mem_iInter, mem_union]
    constructor
    · intro h
      refine ⟨⟨⟨h.s0, h.s1⟩, h.le⟩, fun i => ?_⟩
      rcases le_or_gt (b i) (p.1 * lin Q p.2 i) with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (h.mx i h1)
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨h1, h2, h3, fun i hi => (h4 i).resolve_left (not_le.2 hi)⟩
  rw [this]
  refine (((isClosed_le continuous_const continuous_fst).inter (isClosed_le continuous_fst continuous_const)).inter
    (isClosed_iInter fun i => isClosed_le (continuous_fst.mul (hli i)) continuous_const)).inter
    (isClosed_iInter fun i => (isClosed_le continuous_const (continuous_fst.mul (hli i))).union
      (isClosed_iInter fun i' => isClosed_le (hli i') (hli i)))

def Tt (q : Rn w → Rn v) (u : Rn w → E) (R : Rn v → E → Rn v → E) (c : Fin w' → Rn w) (b : Rn v)
    (τ : Finset (Fin w')) : Set E :=
  {x | ∃ s, ∃ t ∈ Dl τ, Gd b (q (lin c t)) s ∧ x = s • R (q (lin c t)) (u (lin c t)) b}

theorem FA.Tt_closed (hF : FA L m L' c) (hD : DB K M0 Pi D) (hT : TD K Pi R Ri) (h : S2D K M0 Pi D L g q u)
    {b : Rn v} (hb : b ∈ K.real) {τ : Finset (Fin w')} (hτ : τ ∈ JJ K Pi D g L' c) :
    IsClosed (Tt q u R c b τ) := by
  rcases (Tt q u R c b τ).eq_empty_or_nonempty with h0 | ⟨x0, s0, t0, ht0, hG0, -⟩
  · rw [h0]; exact isClosed_empty
  obtain ⟨σ0, hσ0, hm⟩ := hF.Ja h hτ
  obtain ⟨ρ, hρ, i0, Q, h1, h2⟩ := h.J1 hD hσ0
  obtain ⟨ρ', hρ', hb'⟩ := hb
  have hbρ : b ∈ Dl ρ := hG0.mem hb' (h1 _ (hm ht0)).2.1
  have hsm := (h.smf hD hT hσ0 hρ (fun z hz => ⟨(h1 z hz).1, (h1 z hz).2.1⟩) h2).continuousOn
  have hc : IsCompact ((Icc (0:ℝ) 1 ×ˢ (lin c '' Dl τ)) ∩ {p : ℝ × Rn w | Gd b (lin Q p.2) p.1}) :=
    (isCompact_Icc.prod ((isCompact_Dl τ).image (contDiff_lin c).continuous)).inter_right (Gd_closed b Q)
  have hcont : ContinuousOn (fun p : ℝ × Rn w => p.1 • R (q p.2) (u p.2) b)
      ((Icc (0:ℝ) 1 ×ˢ (lin c '' Dl τ)) ∩ {p : ℝ × Rn w | Gd b (lin Q p.2) p.1}) := by
    refine continuousOn_fst.smul ?_
    refine hsm.comp (f := fun p : ℝ × Rn w => (b, p.2)) (continuous_const.prodMk continuous_snd).continuousOn ?_
    rintro ⟨s, z⟩ ⟨⟨-, t, ht, rfl⟩, -⟩
    exact ⟨hbρ, hm ht⟩
  have := (hc.image_of_continuousOn hcont).isClosed
  convert this using 1
  ext x
  constructor
  · rintro ⟨s, t, ht, hG, rfl⟩
    refine ⟨(s, lin c t), ⟨⟨⟨hG.s0, hG.s1⟩, t, ht, rfl⟩, ?_⟩, rfl⟩
    show Gd b (lin Q (lin c t)) s
    rw [← (h1 _ (hm ht)).1]; exact hG
  · rintro ⟨⟨s, z⟩, ⟨⟨-, t, ht, rfl⟩, hG⟩, rfl⟩
    refine ⟨s, t, ht, ?_, rfl⟩
    rw [(h1 _ (hm ht)).1]; exact hG

def Exm (K : Cx (Fin v)) (Pi : Rn v → E →L[ℝ] E) (D : Rn v × E → E) (L : Cx (Fin w)) (g : Rn w → E)
    (q : Rn w → Rn v) (u : Rn w → E) (R : Rn v → E → Rn v → E) (m : ℕ) (κ : ℝ → ℝ) : Prop :=
  ∀ σ, JF K Pi D L g σ → ∀ b ∈ K.real, ∀ z ∈ Dl σ, ∀ z' ∈ Dl σ, ∀ s s',
      ‖z - z'‖ ≤ 1 / m → Gd b (q z) s → Gd b (q z') s' →
      ‖κ s • dlt R q u m b z - κ s' • dlt R q u m b z'‖ ≤
        1/4 * ‖s • R (q z) (u z) b - s' • R (q z') (u z') b‖

theorem FA.eta_lip (hF : FA L m L' c) (hD : DB K M0 Pi D) (hT : TD K Pi R Ri) (h : S2D K M0 Pi D L g q u)
    (hE : Exm K Pi D L g q u R m κ) (hκ0 : κ 0 = 0) (hκ1 : ∀ s, 3/4 ≤ s → κ s = 0)
    {b : Rn v} (hb : b ∈ K.real) {x y : E} (hx : Pi b x = x) (hy : Pi b y = y) :
    ‖etb K Pi D L g q u R m κ b y - etb K Pi D L g q u R m κ b x‖ ≤ 1/4 * ‖y - x‖ := by
  classical
  set η := etb K Pi D L g q u R m κ b with hη
  have hη0 : η 0 = 0 := by rw [hη]; unfold etb; rw [norm_zero, hκ0, zero_smul]
  have hη1 : ∀ x, 3/4 ≤ ‖x‖ → η x = 0 := fun x hx => by rw [hη]; unfold etb; rw [hκ1 _ hx, zero_smul]
  let T : ({τ // τ ∈ JJ K Pi D g L' c} ⊕ Bool) → Set E := fun i => match i with
    | Sum.inl τ => Tt q u R c b τ.1
    | Sum.inr true => {0}
    | Sum.inr false => {x | 3/4 ≤ ‖x‖}
  have hcl : ∀ i, IsClosed (T i) := by
    rintro (τ | _ | _)
    · exact hF.Tt_closed hD hT h hb τ.2
    · exact isClosed_le continuous_const continuous_norm
    · exact isClosed_singleton
  have hL : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, ‖η x - η y‖ ≤ 1/4 * ‖x - y‖ := by
    rintro (⟨τ, hτ⟩ | _ | _)
    · rintro _ ⟨s, t, ht, hG, rfl⟩ _ ⟨s', t', ht', hG', rfl⟩
      obtain ⟨σ0, hσ0, hm⟩ := hF.Ja h hτ
      rw [hη, h.eta_eq hT hκ0 hb (mem_real hσ0.1 (hm ht)) (hσ0.2 _ (hm ht)) hG,
        h.eta_eq hT hκ0 hb (mem_real hσ0.1 (hm ht')) (hσ0.2 _ (hm ht')) hG']
      exact hE σ0 hσ0 b hb _ (hm ht) _ (hm ht') s s' (Kcell.diam hF.pos (hF.fc τ hτ.1).2 ht ht') hG hG'
    · intro x hx y hy
      rw [hη1 x hx, hη1 y hy, sub_self, norm_zero]; positivity
    · intro x hx y hy
      have hx' : x = 0 := hx
      have hy' : y = 0 := hy
      rw [hx', hy', sub_self, sub_self, norm_zero]; norm_num
  have hcov : segment ℝ x y ⊆ ⋃ i, T i := by
    rintro z ⟨a, a', ha, ha', haa, rfl⟩
    have hz : Pi b (a • x + a' • y) = a • x + a' • y := by rw [map_add, map_smul, map_smul, hx, hy]
    set z := a • x + a' • y
    rw [mem_iUnion]
    by_cases h1 : 3/4 ≤ ‖z‖
    · exact ⟨Sum.inr false, h1⟩
    by_cases h2 : z = 0
    · exact ⟨Sum.inr true, h2⟩
    push Not at h1
    obtain ⟨y0, hy0, hyb, hG, he⟩ := h.Zex hD hT hb hz (norm_pos_iff.2 h2) (by linarith)
    rw [← hF.img] at hy0
    obtain ⟨t, ht, rfl⟩ := hy0
    obtain ⟨τ, hτ, htτ, -⟩ := hF.Jb h ht hyb
    exact ⟨Sum.inl ⟨τ, hτ⟩, _, t, htτ, hG, he.symm⟩
  have hcont : ContinuousOn η (segment ℝ x y) := cont_cover hcl (fun i => cont_of_lip (hL i)) hcov
  exact segment_lip hcont T (fun i => (hcl i).inter (show IsCompact (segment ℝ x y) by rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)).isClosed) hcov
    (fun i a ha a' ha' => hL i a ha.1 a' ha'.1)

/-- the map v ↦ H v on normalised data -/
def Hn (R : Rn v → E → Rn v → E) (q : Rn w → Rn v) (u : Rn w → E) (m : ℕ) (κ : ℝ → ℝ) (b : Rn v) (z : Rn w)
    (s : ℝ) : E := s • R (q z) (u z) b + κ s • dlt R q u m b z

theorem FA.H_lb (hF : FA L m L' c) (hD : DB K M0 Pi D) (hT : TD K Pi R Ri) (h : S2D K M0 Pi D L g q u)
    (hE : Exm K Pi D L g q u R m κ) (hκ0 : κ 0 = 0) (hκ1 : ∀ s, 3/4 ≤ s → κ s = 0)
    {b : Rn v} (hb : b ∈ K.real) {z z' : Rn w} (hz : z ∈ L.real) (hz' : z' ∈ L.real)
    (hzb : g z ∈ Bdd K Pi D) (hzb' : g z' ∈ Bdd K Pi D) {s s' : ℝ} (hG : Gd b (q z) s) (hG' : Gd b (q z') s') :
    3/4 * ‖s • R (q z) (u z) b - s' • R (q z') (u z') b‖ ≤ ‖Hn R q u m κ b z s - Hn R q u m κ b z' s'‖ := by
  have n1 := (h.nf' hT hz hzb hb hG).1
  have n2 := (h.nf' hT hz' hzb' hb hG').1
  have h1 := hF.eta_lip hD hT h hE hκ0 hκ1 hb (x := s' • R (q z') (u z') b) (y := s • R (q z) (u z) b)
    (by rw [map_smul, n2]) (by rw [map_smul, n1])
  rw [h.eta_eq hT hκ0 hb hz hzb hG, h.eta_eq hT hκ0 hb hz' hzb' hG'] at h1
  unfold Hn
  set A := s • R (q z) (u z) b
  set A' := s' • R (q z') (u z') b
  set B := κ s • dlt R q u m b z
  set B' := κ s' • dlt R q u m b z'
  have h2 : A - A' = (A + B - (A' + B')) - (B - B') := by abel
  have h3 : ‖A - A'‖ ≤ ‖A + B - (A' + B')‖ + ‖B - B'‖ := by nth_rewrite 1 [h2]; exact norm_sub_le _ _
  linarith

theorem FA.H_mem (hF : FA L m L' c) (hD : DB K M0 Pi D) (hT : TD K Pi R Ri) (h : S2D K M0 Pi D L g q u)
    {b : Rn v} (hb : b ∈ K.real) {z : Rn w} (hz : z ∈ L.real)
    (hzb : g z ∈ Bdd K Pi D) {s : ℝ} (hG : Gd b (q z) s) : Pi b (Hn R q u m κ b z s) = Hn R q u m κ b z s ∧
    Pi b (dlt R q u m b z) = dlt R q u m b z := by
  have n1 := (h.nf' hT hz hzb hb hG).1
  obtain ⟨σ, hσ, hzσ⟩ := hz
  obtain ⟨σ0, hσ0, h0⟩ := h.J0 hσ hzσ hzb
  have hz0 := h0 z hzσ hzb
  have e : Pi b (dlt R q u m b z) = dlt R q u m b z := by
    unfold dlt
    rw [map_sub, n1]
    congr 1
    refine KI_fix hF.pos hz0 (Pi b) (fun y hy => ?_)
    -- all q y lie in a common face with b
    obtain ⟨ρ, hρ, i0, Q, h1, -⟩ := h.J1 hD hσ0
    obtain ⟨ρ', hρ', hb'⟩ := hb
    exact (h.nf hT (mem_real hσ0.1 hy) (hσ0.2 y hy) hρ (h1 y hy).2.1 (hG.mem hb' (h1 z hz0).2.1)).1
  refine ⟨?_, e⟩
  unfold Hn
  rw [map_add, map_smul, map_smul, n1, e]

theorem FA.H_norm (hF : FA L m L' c) (hD : DB K M0 Pi D) (hT : TD K Pi R Ri) (h : S2D K M0 Pi D L g q u)
    (hE : Exm K Pi D L g q u R m κ) (hκ0 : κ 0 = 0) (hκ1 : ∀ s, 3/4 ≤ s → κ s = 0)
    {b : Rn v} (hb : b ∈ K.real) {z : Rn w} (hz : z ∈ L.real)
    (hzb : g z ∈ Bdd K Pi D) {s : ℝ} (hG : Gd b (q z) s) :
    ‖Hn R q u m κ b z s‖ ≤ 1 ∧ (s < 1 → ‖Hn R q u m κ b z s‖ < 1) ∧ (s = 1 → Hn R q u m κ b z s = R (q z) (u z) b) := by
  obtain ⟨n1, n2, -⟩ := h.nf' hT hz hzb hb hG
  have hs : ‖s • R (q z) (u z) b‖ = s := by rw [norm_smul, n2, mul_one, Real.norm_of_nonneg hG.s0]
  by_cases h1 : 3/4 ≤ s
  · have e : Hn R q u m κ b z s = s • R (q z) (u z) b := by
      unfold Hn; rw [hκ1 s h1, zero_smul, add_zero]
    rw [e, hs]
    exact ⟨hG.s1, id, fun h => by rw [h, one_smul]⟩
  · push Not at h1
    have h2 := hF.eta_lip hD hT h hE hκ0 hκ1 hb (x := 0) (y := s • R (q z) (u z) b)
      (map_zero _) (by rw [map_smul, n1])
    have h3 : etb K Pi D L g q u R m κ b 0 = 0 := by unfold etb; rw [norm_zero, hκ0, zero_smul]
    rw [h.eta_eq hT hκ0 hb hz hzb hG, h3, sub_zero, sub_zero, hs] at h2
    have h4 : ‖Hn R q u m κ b z s‖ ≤ s + 1/4 * s := by
      unfold Hn
      exact (norm_add_le _ _).trans (add_le_add hs.le h2)
    exact ⟨by linarith, fun _ => by linarith, fun h => by linarith⟩

theorem FA.H_surj (hF : FA L m L' c) (hD : DB K M0 Pi D) (hT : TD K Pi R Ri) (h : S2D K M0 Pi D L g q u)
    (hE : Exm K Pi D L g q u R m κ) (hκ0 : κ 0 = 0) (hκ1 : ∀ s, 3/4 ≤ s → κ s = 0)
    {b : Rn v} (hb : b ∈ K.real) {y : E} (hy : Pi b y = y) (hy1 : ‖y‖ ≤ 1) (hy0 : y ≠ 0) :
    ∃ z ∈ L.real, g z ∈ Bdd K Pi D ∧ ∃ s, 0 < s ∧ Gd b (q z) s ∧ Hn R q u m κ b z s = y := by
  have hη0 : etb K Pi D L g q u R m κ b 0 = 0 := by unfold etb; rw [norm_zero, hκ0, zero_smul]
  have hη1 : ∀ x, 3/4 ≤ ‖x‖ → etb K Pi D L g q u R m κ b x = 0 := fun x hx => by
    unfold etb; rw [hκ1 _ hx, zero_smul]
  let N : Submodule ℝ E := LinearMap.ker ((Pi b).toLinearMap - (LinearMap.id : E →ₗ[ℝ] E))
  have hN : ∀ x, x ∈ N ↔ Pi b x = x := fun x => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; rfl
  obtain ⟨x, hx, hx1, he⟩ := disc_surj N (η := etb K Pi D L g q u R m κ b) (fun x hx => by
      rw [hN] at hx ⊢
      by_cases h0 : x = 0
      · rw [h0, hη0, map_zero]
      by_cases h1 : 3/4 ≤ ‖x‖
      · rw [hη1 x h1, map_zero]
      push Not at h1
      obtain ⟨z, hz, hzb, hG, hzx⟩ := h.Zex hD hT hb hx (norm_pos_iff.2 h0) (by linarith)
      rw [← hzx, h.eta_eq hT hκ0 hb hz hzb hG, map_smul, (hF.H_mem hD hT h (κ := κ) hb hz hzb hG).2])
    (fun x hx y hy => hF.eta_lip hD hT h hE hκ0 hκ1 hb ((hN y).1 hy) ((hN x).1 hx)) hη1 hη0 ((hN y).2 hy) hy1
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [hη0, add_zero] at he; exact hy0 he.symm
  obtain ⟨z, hz, hzb, hG, hzx⟩ := h.Zex hD hT hb ((hN x).1 hx) (norm_pos_iff.2 hx0) hx1
  refine ⟨z, hz, hzb, ‖x‖, norm_pos_iff.2 hx0, hG, ?_⟩
  have h5 := h.eta_eq hT hκ0 hb hz hzb hG (m := m) (κ := κ)
  rw [hzx] at h5
  unfold Hn
  rw [hzx, ← h5, he]

end P7c
end OMA368
end

noncomputable section
open Set Metric Topology Filter
open scoped ContDiff InnerProductSpace
namespace OMA368

section P7d

theorem FA.H_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {v : ℕ} {K : Cx (Fin v)} {M0 : Set E} {Pi : Rn v → E →L[ℝ] E} {D : Rn v × E → E}
    {w : ℕ} {L : Cx (Fin w)} {g : Rn w → E} {q : Rn w → Rn v} {u : Rn w → E}
    {R Ri : Rn v → E → Rn v → E}
    {w' : ℕ} {L' : Cx (Fin w')} {c : Fin w' → Rn w} {m : ℕ} {κ : ℝ → ℝ}
    (hF : FA L m L' c) (hD : DB K M0 Pi D) (hT : TD K Pi R Ri) (h : S2D K M0 Pi D L g q u)
    (hE : Exm K Pi D L g q u R m κ) (hκ0 : κ 0 = 0) (hκ1 : ∀ s, 3/4 ≤ s → κ s = 0)
    {b : Rn v} (hb : b ∈ K.real) {z : Rn w} (hz : z ∈ L.real)
    (hzb : g z ∈ Bdd K Pi D) {s : ℝ} (hG : Gd b (q z) s) : 3/4 * s ≤ ‖Hn R q u m κ b z s‖ := by
  obtain ⟨n1, n2, -⟩ := h.nf' hT hz hzb hb hG
  have hs : ‖s • R (q z) (u z) b‖ = s := by rw [norm_smul, n2, mul_one, Real.norm_of_nonneg hG.s0]
  have h2 := hF.eta_lip hD hT h hE hκ0 hκ1 hb (x := 0) (y := s • R (q z) (u z) b)
    (map_zero _) (by rw [map_smul, n1])
  have h3 : etb K Pi D L g q u R m κ b 0 = 0 := by unfold etb; rw [norm_zero, hκ0, zero_smul]
  rw [h.eta_eq hT hκ0 hb hz hzb hG, h3, sub_zero, sub_zero, hs] at h2
  unfold Hn
  have h4 := norm_sub_norm_le (s • R (q z) (u z) b) (-(κ s • dlt R q u m b z))
  rw [norm_neg, sub_neg_eq_add, hs] at h4
  linarith

structure GD (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (v : ℕ) where
  K : Cx (Fin v)
  M0 : Set E
  Pi : Rn v → E →L[ℝ] E
  D : Rn v × E → E
  w : ℕ
  L : Cx (Fin w)
  g : Rn w → E
  q : Rn w → Rn v
  u : Rn w → E
  R : Rn v → E → Rn v → E
  Ri : Rn v → E → Rn v → E
  w' : ℕ
  L' : Cx (Fin w')
  c : Fin w' → Rn w
  m : ℕ
  κ : ℝ → ℝ
  χ : ℝ → ℝ
  hD : DB K M0 Pi D
  hT : TD K Pi R Ri
  h : S2D K M0 Pi D L g q u
  hF : FA L m L' c
  hE : Exm K Pi D L g q u R m κ
  chS : ContDiff ℝ ∞ χ
  ch0 : ∀ s, s ≤ 1/4 → χ s = 0
  ch1 : ∀ s, 3/4 ≤ s → χ s = 1
  hκ : ∀ s, κ s = (1 - χ s) * s

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {v : ℕ} (X : GD E v)

theorem GD.hκ0 : X.κ 0 = 0 := by rw [X.hκ, mul_zero]
theorem GD.hκ1 : ∀ s, 3/4 ≤ s → X.κ s = 0 := fun s hs => by rw [X.hκ, X.ch1 s hs, sub_self, zero_mul]

abbrev GD.T := (Fin v ⊕ Fin X.w') → ℝ

def GD.a : X.T →ₗ[ℝ] Rn v := LinearMap.funLeft ℝ ℝ Sum.inl
def GD.y : X.T →ₗ[ℝ] Rn X.w' := LinearMap.funLeft ℝ ℝ Sum.inr
theorem GD.a_apply (t : X.T) (i : Fin v) : X.a t i = t (Sum.inl i) := rfl
theorem GD.y_apply (t : X.T) (i : Fin X.w') : X.y t i = t (Sum.inr i) := rfl
def GD.S (t : X.T) : ℝ := ∑ j, X.y t j
def GD.B : X.T →ₗ[ℝ] Rn v := X.a + (lin (fun j => X.q (X.c j))).comp X.y
theorem GD.B_apply (t : X.T) : X.B t = X.a t + lin (fun j => X.q (X.c j)) (X.y t) := rfl
def GD.V (t : X.T) : E := Hn X.R X.q X.u X.m X.κ (X.B t) (lin X.c ((X.S t)⁻¹ • X.y t)) (X.S t)

def GD.G (t : X.T) : E := by
  classical
  exact if X.a t = 0 then X.g (lin X.c (X.y t)) else X.D (X.B t, X.V t)

def GD.J : Set (Finset (Fin X.w')) := JJ X.K X.Pi X.D X.g X.L' X.c

def GD.FB (φ : Finset (Fin v ⊕ Fin X.w')) : Prop :=
  φ.toLeft ∈ X.K.faces ∧ (φ.toRight = ∅ ∨ φ.toRight ∈ X.J) ∧
    ∀ j ∈ φ.toRight, ∀ i ∈ φ.toLeft, ∀ i', X.q (X.c j) i' ≤ X.q (X.c j) i

def GD.C : Cx (Fin v ⊕ Fin X.w') where
  faces := {φ | (φ.toLeft = ∅ ∧ φ.toRight ∈ X.L'.faces) ∨ X.FB φ}
  nonempty := by
    rintro φ (⟨-, h⟩ | ⟨h, -⟩)
    · obtain ⟨j, hj⟩ := X.L'.nonempty _ h
      exact ⟨_, Finset.mem_toRight.1 hj⟩
    · obtain ⟨j, hj⟩ := X.K.nonempty _ h
      exact ⟨_, Finset.mem_toLeft.1 hj⟩
  down := by
    intro φ hφ ψ hψ hne
    have hl : ψ.toLeft ⊆ φ.toLeft := fun i hi => Finset.mem_toLeft.2 (hψ (Finset.mem_toLeft.1 hi))
    have hr : ψ.toRight ⊆ φ.toRight := fun i hi => Finset.mem_toRight.2 (hψ (Finset.mem_toRight.1 hi))
    have hR : ψ.toLeft = ∅ → ψ.toRight.Nonempty := by
      intro h0
      obtain ⟨x, hx⟩ := hne
      rcases x with i | j
      · have := Finset.mem_toLeft.2 hx
        rw [h0] at this; exact absurd this (Finset.notMem_empty i)
      · exact ⟨j, Finset.mem_toRight.2 hx⟩
    rcases hφ with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · have h0 : ψ.toLeft = ∅ := Finset.subset_empty.1 (h1 ▸ hl)
      exact Or.inl ⟨h0, X.L'.down _ h2 _ hr (hR h0)⟩
    · by_cases h0 : ψ.toLeft = ∅
      · left
        refine ⟨h0, ?_⟩
        rcases h2 with h2 | h2
        · obtain ⟨j, hj⟩ := hR h0
          have := hr hj
          rw [h2] at this; exact absurd this (Finset.notMem_empty j)
        · exact X.L'.down _ h2.1 _ hr (hR h0)
      · right
        refine ⟨X.K.down _ h1 _ hl (Finset.nonempty_iff_ne_empty.2 h0), ?_, fun j hj i hi => h3 j (hr hj) i (hl hi)⟩
        by_cases h4 : ψ.toRight = ∅
        · exact Or.inl h4
        · right
          rcases h2 with h2 | h2
          · exact absurd (Finset.subset_empty.1 (h2 ▸ hr)) h4
          · exact ⟨X.L'.down _ h2.1 _ hr (Finset.nonempty_iff_ne_empty.2 h4), fun j hj => h2.2 j (hr hj)⟩

/-! basic facts on points -/
variable {X}

theorem GD.sum_eq {φ : Finset (Fin v ⊕ Fin X.w')} {t : X.T} (ht : t ∈ Dl φ) : ∑ i, X.a t i + X.S t = 1 := by
  rw [← ht.2.1, Fintype.sum_sum_type]; rfl

theorem GD.a_nonneg {φ : Finset (Fin v ⊕ Fin X.w')} {t : X.T} (ht : t ∈ Dl φ) (i) : 0 ≤ X.a t i := ht.1 _
theorem GD.y_nonneg {φ : Finset (Fin v ⊕ Fin X.w')} {t : X.T} (ht : t ∈ Dl φ) (i) : 0 ≤ X.y t i := ht.1 _
theorem GD.S_nonneg {φ : Finset (Fin v ⊕ Fin X.w')} {t : X.T} (ht : t ∈ Dl φ) : 0 ≤ X.S t :=
  Finset.sum_nonneg (fun i _ => GD.y_nonneg ht i)
theorem GD.a_out {φ : Finset (Fin v ⊕ Fin X.w')} {t : X.T} (ht : t ∈ Dl φ) (i) (hi : i ∉ φ.toLeft) : X.a t i = 0 :=
  ht.2.2 _ (fun h => hi (Finset.mem_toLeft.2 h))
theorem GD.y_out {φ : Finset (Fin v ⊕ Fin X.w')} {t : X.T} (ht : t ∈ Dl φ) (i) (hi : i ∉ φ.toRight) : X.y t i = 0 :=
  ht.2.2 _ (fun h => hi (Finset.mem_toRight.2 h))
theorem GD.S_le {φ : Finset (Fin v ⊕ Fin X.w')} {t : X.T} (ht : t ∈ Dl φ) : X.S t ≤ 1 := by
  have h1 := GD.sum_eq ht
  have h2 : 0 ≤ ∑ i, X.a t i := Finset.sum_nonneg (fun i _ => GD.a_nonneg ht i)
  linarith
theorem GD.S_lt {φ : Finset (Fin v ⊕ Fin X.w')} {t : X.T} (ht : t ∈ Dl φ) (h0 : X.a t ≠ 0) : X.S t < 1 := by
  have h1 := GD.sum_eq ht
  have h2 : 0 < ∑ i, X.a t i := by
    refine lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => GD.a_nonneg ht i)) (fun h => h0 ?_)
    funext i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => GD.a_nonneg ht i)).1 h.symm i (Finset.mem_univ i)
  linarith
theorem GD.y_zero {φ : Finset (Fin v ⊕ Fin X.w')} {t : X.T} (ht : t ∈ Dl φ) (h0 : X.S t = 0) : X.y t = 0 := by
  funext i
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => GD.y_nonneg ht i)).1 h0 i (Finset.mem_univ i)
theorem GD.S_one {φ : Finset (Fin v ⊕ Fin X.w')} {t : X.T} (ht : t ∈ Dl φ) (h0 : X.a t = 0) : X.S t = 1 := by
  have h1 := GD.sum_eq ht
  rw [h0] at h1
  simpa using h1
theorem GD.y_mem {φ : Finset (Fin v ⊕ Fin X.w')} {t : X.T} (ht : t ∈ Dl φ) (h0 : X.a t = 0) :
    X.y t ∈ Dl φ.toRight := ⟨GD.y_nonneg ht, GD.S_one ht h0, GD.y_out ht⟩
theorem GD.V_zero {t : X.T} (h : X.S t = 0) : X.V t = 0 := by
  unfold GD.V Hn; rw [h, X.hκ0, zero_smul, zero_smul, add_zero]

theorem GD.G_a {t : X.T} (h : X.a t = 0) : X.G t = X.g (lin X.c (X.y t)) := by
  unfold GD.G; rw [if_pos h]
theorem GD.G_b {t : X.T} (h : X.a t ≠ 0) : X.G t = X.D (X.B t, X.V t) := by
  unfold GD.G; rw [if_neg h]

/-- data attached to a face of J -/
structure GD.FD (X : GD E v) (τ : Finset (Fin X.w')) (ρ : Finset (Fin v)) (i0 : Fin v)
    (σ0 : Finset (Fin X.w)) (Q : Fin X.w → Rn v) : Prop where
  hτ : τ ∈ X.J
  hρ : ρ ∈ X.K.faces
  hσ : JF X.K X.Pi X.D X.L X.g σ0
  hm : MapsTo (lin X.c) (Dl τ) (Dl σ0)
  hq : ∀ z ∈ Dl σ0, X.q z = lin Q z ∧ X.q z ∈ Ch ρ i0
  hu : Sm X.u (Dl σ0)

theorem GD.fd {τ : Finset (Fin X.w')} (hτ : τ ∈ X.J) : ∃ ρ i0 σ0 Q, X.FD τ ρ i0 σ0 Q := by
  obtain ⟨σ0, h1, h2⟩ := X.hF.Ja X.h hτ
  obtain ⟨ρ, hρ, i0, Q, h3, h4⟩ := X.h.J1 X.hD h1
  exact ⟨ρ, i0, σ0, Q, hτ, hρ, h1, h2, h3, h4⟩

variable {τ : Finset (Fin X.w')} {ρ : Finset (Fin v)} {i0 : Fin v} {σ0 : Finset (Fin X.w)} {Q : Fin X.w → Rn v}

theorem GD.FD.vert (h : X.FD τ ρ i0 σ0 Q) {j} (hj : j ∈ τ) : X.c j ∈ Dl σ0 := X.hF.vert h.hm hj

theorem GD.FD.qlin (h : X.FD τ ρ i0 σ0 Q) {z : Rn X.w'} (hz : z ∈ Dl τ) :
    X.q (lin X.c z) = lin (fun j => X.q (X.c j)) z := by
  rw [(h.hq _ (h.hm hz)).1, lin_comp (lin Q) X.c z]
  exact lin_congr (fun j hj => (h.hq _ (h.vert hj)).1.symm) hz

theorem GD.FD.real (h : X.FD τ ρ i0 σ0 Q) {z : Rn X.w'} (hz : z ∈ Dl τ) :
    lin X.c z ∈ X.L.real ∧ X.g (lin X.c z) ∈ Bdd X.K X.Pi X.D :=
  ⟨mem_real h.hσ.1 (h.hm hz), h.hσ.2 _ (h.hm hz)⟩

/-- normal form of points on mixed faces -/
theorem GD.FD.nf (h : X.FD τ ρ i0 σ0 Q) {φ : Finset (Fin v ⊕ Fin X.w')} (hφ : X.FB φ) (hτ : φ.toRight = τ)
    {t : X.T} (ht : t ∈ Dl φ) : X.B t ∈ Dl ρ ∧ ∃ z ∈ Dl τ, X.y t = X.S t • z ∧
      X.B t = X.a t + X.S t • X.q (lin X.c z) ∧ Gd (X.B t) (X.q (lin X.c z)) (X.S t) ∧
      X.V t = Hn X.R X.q X.u X.m X.κ (X.B t) (lin X.c z) (X.S t) := by
  classical
  obtain ⟨h1, h2, h3⟩ := hφ
  subst hτ
  have hz : ∃ z ∈ Dl φ.toRight, X.y t = X.S t • z ∧ (0 < X.S t → z = (X.S t)⁻¹ • X.y t) := by
    rcases (GD.S_nonneg ht).eq_or_lt with h0 | h0
    · obtain ⟨j, hj⟩ := X.L'.nonempty _ h.hτ.1
      refine ⟨_, single_mem_Dl hj, ?_, fun hh => absurd h0 hh.ne⟩
      rw [GD.y_zero ht h0.symm, ← h0, zero_smul]
    · refine ⟨(X.S t)⁻¹ • X.y t, ⟨fun i => ?_, ?_, fun i hi => ?_⟩, ?_, fun _ => rfl⟩
      · exact mul_nonneg (inv_pos.2 h0).le (GD.y_nonneg ht i)
      · show ∑ i, (X.S t)⁻¹ * X.y t i = 1
        rw [← Finset.mul_sum]; exact inv_mul_cancel₀ h0.ne'
      · show (X.S t)⁻¹ * X.y t i = 0
        rw [GD.y_out ht i hi, mul_zero]
      · rw [smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
  obtain ⟨z, hz, hyz, hzS⟩ := hz
  have hB : X.B t = X.a t + X.S t • X.q (lin X.c z) := by
    rw [GD.B_apply, hyz, map_smul, h.qlin hz]
  have hG : Gd (X.B t) (X.q (lin X.c z)) (X.S t) := by
    refine ⟨GD.S_nonneg ht, GD.S_le ht, fun i => ?_, fun i hi i' => ?_⟩
    · rw [hB]
      show X.S t * _ ≤ X.a t i + X.S t * _
      linarith [GD.a_nonneg ht i]
    · rw [hB] at hi
      have hi' : X.S t * X.q (lin X.c z) i < X.a t i + X.S t * X.q (lin X.c z) i := hi
      have hiL : i ∈ φ.toLeft := by
        by_contra hne
        rw [GD.a_out ht i hne] at hi'; linarith
      rw [h.qlin hz, lin_apply, Finset.sum_apply, Finset.sum_apply]
      refine Finset.sum_le_sum (fun j _ => ?_)
      by_cases hj : j ∈ φ.toRight
      · exact mul_le_mul_of_nonneg_left (h3 j hj i hiL i') (hz.1 j)
      · show z j * _ ≤ z j * _
        rw [hz.2.2 j hj, zero_mul, zero_mul]
  have hBr : X.B t ∈ Dl ρ := by
    have hqz := (h.hq _ (h.hm hz)).2.1
    refine ⟨fun i => (mul_nonneg hG.s0 (hqz.1 i)).trans (hG.le i), ?_, fun i hi => ?_⟩
    · rw [hB]
      show ∑ i, (X.a t i + X.S t * X.q (lin X.c z) i) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hqz.2.1, mul_one, GD.sum_eq ht]
    · rw [hB]
      show X.a t i + X.S t * X.q (lin X.c z) i = 0
      rw [hqz.2.2 i hi, mul_zero, add_zero]
      refine GD.a_out ht i (fun hiL => ?_)
      obtain ⟨j, hj⟩ := X.L'.nonempty _ h.hτ.1
      have h4 := (h.hq _ (h.vert hj)).2.1
      have h5 : ∑ i', X.q (X.c j) i' ≤ 0 :=
        Finset.sum_nonpos (fun i' _ => (h3 j hj i hiL i').trans (h4.2.2 i hi).le)
      rw [h4.2.1] at h5; linarith
  refine ⟨hBr, z, hz, hyz, hB, hG, ?_⟩
  unfold GD.V
  rcases (GD.S_nonneg ht).eq_or_lt with h0 | h0
  · unfold Hn; rw [← h0, X.hκ0]; simp only [zero_smul]
  · rw [← hzS h0]

/-- on mixed faces, G is always given by D -/
theorem GD.FD.G_eq (h : X.FD τ ρ i0 σ0 Q) {φ : Finset (Fin v ⊕ Fin X.w')} (hφ : X.FB φ) (hτ : φ.toRight = τ)
    {t : X.T} (ht : t ∈ Dl φ) : X.G t = X.D (X.B t, X.V t) ∧ (X.B t, X.V t) ∈ EE (Dl ρ) X.Pi 2 := by
  obtain ⟨hB, z, hz, h1, h2, h3, h4⟩ := h.nf hφ hτ ht
  obtain ⟨r1, r2⟩ := h.real hz
  have hBK := mem_real h.hρ hB
  have hn := X.hF.H_norm X.hD X.hT X.h X.hE X.hκ0 X.hκ1 hBK r1 r2 h3
  refine ⟨?_, hB, ?_, ?_⟩
  · by_cases h0 : X.a t = 0
    · have hS := GD.S_one ht h0
      rw [GD.G_a h0, h4, hn.2.2 hS]
      rw [h0, hS, zero_add, one_smul] at h2
      rw [hS, one_smul] at h1
      obtain ⟨a1, a2, a3⟩ := X.h.qu _ r1 r2
      rw [h2, X.hT.self _ a1.1 _ a2, h1, ← a3]
    · exact GD.G_b h0
  · show X.Pi (X.B t) (X.V t) = X.V t
    rw [h4]; exact (X.hF.H_mem X.hD X.hT X.h hBK r1 r2 h3).1
  · show ‖X.V t‖ ≤ 2
    rw [h4]; linarith [hn.1]

theorem GD.K_pt {φ : Finset (Fin v ⊕ Fin X.w')} (hφ : φ.toRight = ∅) {t : X.T} (ht : t ∈ Dl φ) :
    X.y t = 0 ∧ X.S t = 0 ∧ X.B t = X.a t ∧ X.V t = 0 ∧ X.a t ∈ Dl φ.toLeft ∧ X.G t = X.D (X.a t, 0) := by
  have h1 : X.y t = 0 := by
    funext i; exact GD.y_out ht i (by rw [hφ]; exact Finset.notMem_empty i)
  have h2 : X.S t = 0 := by unfold GD.S; rw [h1]; simp
  have h3 : X.B t = X.a t := by rw [GD.B_apply, h1, map_zero, add_zero]
  have h4 := GD.V_zero h2
  have h5 := GD.sum_eq ht
  rw [h2, add_zero] at h5
  have h6 : X.a t ≠ 0 := by intro h; rw [h] at h5; simp at h5
  exact ⟨h1, h2, h3, h4, ⟨GD.a_nonneg ht, h5, GD.a_out ht⟩, by rw [GD.G_b h6, h3, h4]⟩

/-- points off the A part -/
theorem GD.pt {t : X.T} (ht : t ∈ X.C.real) (h0 : X.a t ≠ 0) : X.G t = X.D (X.B t, X.V t) ∧
    (X.B t, X.V t) ∈ EE X.K.real X.Pi 2 ∧ ‖X.V t‖ < 1 ∧
    ((X.S t = 0 ∧ X.y t = 0 ∧ X.B t = X.a t ∧ X.V t = 0) ∨
     (0 < X.S t ∧ ∃ z ∈ X.L'.real, X.y t = X.S t • z ∧ X.g (lin X.c z) ∈ Bdd X.K X.Pi X.D ∧
      X.B t = X.a t + X.S t • X.q (lin X.c z) ∧ Gd (X.B t) (X.q (lin X.c z)) (X.S t) ∧
      X.V t = Hn X.R X.q X.u X.m X.κ (X.B t) (lin X.c z) (X.S t))) := by
  obtain ⟨φ, hφ, ht⟩ := ht
  rcases hφ with ⟨h1, h2⟩ | hφ
  · exact absurd (funext fun i => GD.a_out ht i (by rw [h1]; exact Finset.notMem_empty i)) h0
  rcases hφ.2.1 with h2 | h2
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := GD.K_pt h2 ht
    refine ⟨GD.G_b h0, ⟨?_, ?_, ?_⟩, ?_, Or.inl ⟨a2, a1, a3, a4⟩⟩
    · show X.B t ∈ X.K.real
      rw [a3]; exact mem_real hφ.1 a5
    · show X.Pi (X.B t) (X.V t) = X.V t
      rw [a4, map_zero]
    · show ‖X.V t‖ ≤ 2
      rw [a4, norm_zero]; norm_num
    · rw [a4, norm_zero]; norm_num
  · obtain ⟨ρ, i0, σ0, Q, h⟩ := GD.fd h2
    obtain ⟨hB, z, hz, b1, b2, b3, b4⟩ := h.nf hφ rfl ht
    obtain ⟨r1, r2⟩ := h.real hz
    have hBK := mem_real h.hρ hB
    have hn := X.hF.H_norm X.hD X.hT X.h X.hE X.hκ0 X.hκ1 hBK r1 r2 b3
    refine ⟨GD.G_b h0, EE_mono (Dl_real h.hρ) le_rfl (h.G_eq hφ rfl ht).2, ?_, ?_⟩
    · rw [b4]; exact hn.2.1 (GD.S_lt ht h0)
    · rcases (GD.S_nonneg ht).eq_or_lt with hs | hs
      · left
        have hy := GD.y_zero ht hs.symm
        exact ⟨hs.symm, hy, by rw [GD.B_apply, hy, map_zero, add_zero], GD.V_zero hs.symm⟩
      · exact Or.inr ⟨hs, z, mem_real h.hτ.1 hz, b1, r2, b2, b3, b4⟩

theorem GD.ptA {t : X.T} (ht : t ∈ X.C.real) (h0 : X.a t = 0) : X.y t ∈ X.L'.real ∧
    lin X.c (X.y t) ∈ X.L.real ∧ X.G t ∈ Wo X.K X.M0 X.Pi X.D := by
  obtain ⟨φ, hφ, ht⟩ := ht
  have h1 := GD.y_mem ht h0
  have h2 : φ.toRight ∈ X.L'.faces := by
    rcases hφ with ⟨-, h2⟩ | ⟨-, h2 | h2, -⟩
    · exact h2
    · obtain ⟨j, hj⟩ := Dl_ne h1
      rw [h2] at hj; exact absurd hj (Finset.notMem_empty j)
    · exact h2.1
  have h3 : lin X.c (X.y t) ∈ X.L.real := by rw [← X.hF.img]; exact ⟨_, mem_real h2 h1, rfl⟩
  refine ⟨mem_real h2 h1, h3, ?_⟩
  rw [GD.G_a h0, ← X.h.img]; exact ⟨_, h3, rfl⟩

theorem GD.t_ext {t t' : X.T} (h1 : X.a t = X.a t') (h2 : X.y t = X.y t') : t = t' := by
  funext i
  rcases i with i | i
  · exact congrFun h1 i
  · exact congrFun h2 i

theorem GD.G_inj : InjOn X.G X.C.real := by
  intro t ht t' ht' he
  by_cases h0 : X.a t = 0 <;> by_cases h0' : X.a t' = 0
  · obtain ⟨a1, a2, a3⟩ := GD.ptA ht h0
    obtain ⟨b1, b2, b3⟩ := GD.ptA ht' h0'
    rw [GD.G_a h0, GD.G_a h0'] at he
    exact GD.t_ext (h0.trans h0'.symm) (X.hF.inj a1 b1 (X.h.inj a2 b2 he))
  · exfalso
    obtain ⟨b1, b2, b3, -⟩ := GD.pt ht' h0'
    exact (GD.ptA ht h0).2.2.2 ⟨_, b2, b3, he.trans b1⟩
  · exfalso
    obtain ⟨b1, b2, b3, -⟩ := GD.pt ht h0
    exact (GD.ptA ht' h0').2.2.2 ⟨_, b2, b3, he.symm.trans b1⟩
  · obtain ⟨a1, a2, a3, a4⟩ := GD.pt ht h0
    obtain ⟨b1, b2, b3, b4⟩ := GD.pt ht' h0'
    rw [a1, b1] at he
    have h1 := X.hD.D_eq a2 b2 he
    have hB : X.B t = X.B t' := congrArg Prod.fst h1
    have hV : X.V t = X.V t' := congrArg Prod.snd h1
    have hK : X.B t ∈ X.K.real := a2.1
    rcases a4 with ⟨c1, c2, c3, c4⟩ | ⟨c1, z, c2, c3, c4, c5, c6, c7⟩ <;>
      rcases b4 with ⟨d1, d2, d3, d4⟩ | ⟨d1, z', d2, d3, d4, d5, d6, d7⟩
    · exact GD.t_ext (by rw [← c3, ← d3, hB]) (c2.trans d2.symm)
    · exfalso
      have hr : lin X.c z' ∈ X.L.real := by rw [← X.hF.img]; exact ⟨_, d2, rfl⟩
      have := X.hF.H_pos X.hD X.hT X.h X.hE X.hκ0 X.hκ1 b2.1 hr d4 d6
      rw [← d7, ← hV, c4, norm_zero] at this; linarith
    · exfalso
      have hr : lin X.c z ∈ X.L.real := by rw [← X.hF.img]; exact ⟨_, c2, rfl⟩
      have := X.hF.H_pos X.hD X.hT X.h X.hE X.hκ0 X.hκ1 a2.1 hr c4 c6
      rw [← c7, hV, d4, norm_zero] at this; linarith
    · have hr : lin X.c z ∈ X.L.real := by rw [← X.hF.img]; exact ⟨_, c2, rfl⟩
      have hr' : lin X.c z' ∈ X.L.real := by rw [← X.hF.img]; exact ⟨_, d2, rfl⟩
      rw [← hB] at d6 d7
      have h2 := X.hF.H_lb X.hD X.hT X.h X.hE X.hκ0 X.hκ1 hK hr hr' c4 d4 c6 d6
      rw [← c7, ← d7, hV, sub_self, norm_zero] at h2
      have h3 : X.S t • X.R (X.q (lin X.c z)) (X.u (lin X.c z)) (X.B t) =
          X.S t' • X.R (X.q (lin X.c z')) (X.u (lin X.c z')) (X.B t) := by
        rw [← sub_eq_zero, ← norm_le_zero_iff]; linarith
      have n1 := (X.h.nf' X.hT hr c4 hK c6).2.1
      have n2 := (X.h.nf' X.hT hr' d4 hK d6).2.1
      have h4 : X.S t = X.S t' := by
        have := congrArg norm h3
        rwa [norm_smul, norm_smul, n1, n2, mul_one, mul_one, Real.norm_of_nonneg c1.le, Real.norm_of_nonneg d1.le] at this
      rw [← h4] at h3 d6
      have h5 := X.h.Zun X.hT hK hr hr' c4 d4 c1 c6 d6 (smul_right_injective _ c1.ne' h3)
      have h6 : z = z' := X.hF.inj c2 d2 h5
      refine GD.t_ext ?_ (by rw [c3, d3, h4, h6])
      have h7 := c5.symm.trans (hB.trans d5)
      rw [h4, h6] at h7
      exact add_right_cancel h7

end P7d
end OMA368
end

noncomputable section
open Set Metric Topology Filter
open scoped ContDiff InnerProductSpace
namespace OMA368

section P7e

def LLb {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] (G : (ι → ℝ) → E) (P : Set (ι → ℝ)) : Prop :=
  ∃ (n : ℕ) (B : (ι → ℝ) →ₗ[ℝ] Rn n) (c : ℝ), 0 < c ∧
    (∀ y ∈ P, ∀ z ∈ P, B y = B z → c * ‖y - z‖ ≤ ‖G y - G z‖) ∧
    (∀ y ∈ P, ∀ z ∈ P, c * ‖B y - B z‖ ≤ ‖G y - G z‖)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {v : ℕ} {X : GD E v}
variable {τ : Finset (Fin X.w')} {ρ : Finset (Fin v)} {i0 : Fin v} {σ0 : Finset (Fin X.w)} {Q : Fin X.w → Rn v}

theorem GD.cd_a : ContDiff ℝ ∞ X.a := (LinearMap.toContinuousLinearMap X.a).contDiff
theorem GD.cd_y : ContDiff ℝ ∞ X.y := (LinearMap.toContinuousLinearMap X.y).contDiff
theorem GD.cd_B : ContDiff ℝ ∞ X.B := (LinearMap.toContinuousLinearMap X.B).contDiff
theorem GD.cd_S : ContDiff ℝ ∞ X.S := by
  unfold GD.S
  exact ContDiff.sum (fun j _ => (contDiff_apply ℝ ℝ j).comp GD.cd_y)

theorem GD.FD.V_sm (h : X.FD τ ρ i0 σ0 Q) {φ : Finset (Fin v ⊕ Fin X.w')} (hφ : X.FB φ) (hτ : φ.toRight = τ) :
    Sm X.V (Dl φ) := by
  classical
  obtain ⟨Φ, hΦ, hΦe⟩ := X.h.smf X.hD X.hT h.hσ h.hρ (fun z hz => ⟨(h.hq z hz).1, (h.hq z hz).2.1⟩) h.hu
  obtain ⟨μ, hμ, hμe⟩ := Sm.inv (f := fun s : ℝ => s) (S := Icc (1/4) 1) (ContDiff.sm contDiff_id _) isCompact_Icc
    (fun x hx => by have := hx.1; intro h; rw [h] at this; norm_num at this)
  refine ⟨fun t => (1 - X.χ (X.S t)) • ∑ j, X.y t j • KI X.m (fun z => Φ (X.B t, z)) (X.c j) +
    (X.χ (X.S t) * X.S t) • Φ (X.B t, lin X.c (μ (X.S t) • X.y t)), ?_, ?_⟩
  · refine ContDiff.add ?_ ?_
    · refine (contDiff_const.sub (X.chS.comp GD.cd_S)).smul (ContDiff.sum (fun j _ => ?_))
      exact ((contDiff_apply ℝ ℝ j).comp GD.cd_y).smul ((KI_sm X.m (X.c j) hΦ).comp GD.cd_B)
    · refine ((X.chS.comp GD.cd_S).mul GD.cd_S).smul (hΦ.comp (GD.cd_B.prodMk ?_))
      exact (contDiff_lin X.c).comp ((hμ.comp GD.cd_S).smul GD.cd_y)
  · intro t ht
    obtain ⟨hB, z, hz, h1, h2, h3, h4⟩ := h.nf hφ hτ ht
    have e1 : ∑ j, X.y t j • KI X.m (fun z => Φ (X.B t, z)) (X.c j) =
        X.S t • KI X.m (fun z => X.R (X.q z) (X.u z) (X.B t)) (lin X.c z) := by
      rw [← KI_affine (m := X.m) (fun z => X.R (X.q z) (X.u z) (X.B t)) X.c h.hm (X.hF.fc τ h.hτ.1).2 hz, lin_apply,
        Finset.smul_sum, h1]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hj : j ∈ τ
      · rw [KI_congr X.hF.pos (h.vert hj) (fun y hy => (hΦe (show (X.B t, y) ∈ Dl ρ ×ˢ Dl σ0 from ⟨hB, hy⟩)).symm),
          smul_smul]; rfl
      · show (X.S t * z j) • _ = _
        rw [hz.2.2 j hj, mul_zero, zero_smul, zero_smul, smul_zero]
    have e2 : (X.χ (X.S t) * X.S t) • Φ (X.B t, lin X.c (μ (X.S t) • X.y t)) =
        (X.χ (X.S t) * X.S t) • X.R (X.q (lin X.c z)) (X.u (lin X.c z)) (X.B t) := by
      by_cases hs : X.S t ≤ 1/4
      · rw [X.ch0 _ hs, zero_mul, zero_smul, zero_smul]
      · push Not at hs
        have h5 : μ (X.S t) = (X.S t)⁻¹ := (hμe ⟨hs.le, GD.S_le ht⟩).symm
        rw [h5, h1, smul_smul, inv_mul_cancel₀ (by linarith), one_smul,
          ← hΦe (show (X.B t, lin X.c z) ∈ Dl ρ ×ˢ Dl σ0 from ⟨hB, h.hm hz⟩)]
    show X.V t = _
    simp only
    rw [h4, e1, e2]
    unfold Hn dlt
    rw [X.hκ]
    module

theorem GD.FD.G_sm (h : X.FD τ ρ i0 σ0 Q) {φ : Finset (Fin v ⊕ Fin X.w')} (hφ : X.FB φ) (hτ : φ.toRight = τ) :
    Sm X.G (Dl φ) := by
  refine Sm.congr (Sm.comp (X.hD.sm ρ h.hρ) (f := fun t => (X.B t, X.V t))
    ((ContDiff.sm GD.cd_B _).prodMk (h.V_sm hφ hτ)) (fun t ht => (h.G_eq hφ hτ ht).2)) ?_
  exact fun t ht => (h.G_eq hφ hτ ht).1

theorem sum_norm_le {t t' : X.T} {C : ℝ} (hC : 0 ≤ C) (h1 : ‖X.a t - X.a t'‖ ≤ C) (h2 : ‖X.y t - X.y t'‖ ≤ C) :
    ‖t - t'‖ ≤ C := by
  rw [pi_norm_le_iff_of_nonneg hC]
  rintro (i | i)
  · exact (norm_le_pi_norm (X.a t - X.a t') i).trans h1
  · exact (norm_le_pi_norm (X.y t - X.y t') i).trans h2

theorem GD.FD.G_ll (h : X.FD τ ρ i0 σ0 Q) {φ : Finset (Fin v ⊕ Fin X.w')} (hφ : X.FB φ) (hτ : φ.toRight = τ) :
    LLb X.G (Dl φ) := by
  obtain ⟨c1, hc1, hD⟩ := X.hD.ll ρ h.hρ
  obtain ⟨C, hC, hKE⟩ := X.h.KE X.hD X.hT h.hσ
  obtain ⟨c0, hc0, hlc⟩ := lin_LL (X.hF.inj.mono (fun z hz => mem_real h.hτ.1 hz) : InjOn (lin X.c) (Dl τ))
  obtain ⟨C3, hC3, hq3⟩ : ∃ C3 > 0, ∀ y y' : Rn X.w', ‖lin (fun j => X.q (X.c j)) y - lin (fun j => X.q (X.c j)) y'‖ ≤
      C3 * ‖y - y'‖ := by
    set A := LinearMap.toContinuousLinearMap (lin (fun j => X.q (X.c j)))
    refine ⟨‖A‖ + 1, by positivity, fun y y' => ?_⟩
    rw [← map_sub]
    refine (A.le_opNorm _).trans ?_
    gcongr; linarith
  have hG : ∀ t ∈ Dl φ, ∀ t' ∈ Dl φ, c1 * ‖(X.B t, X.V t) - (X.B t', X.V t')‖ ≤ ‖X.G t - X.G t'‖ := by
    intro t ht t' ht'
    obtain ⟨a1, a2⟩ := h.G_eq hφ hτ ht
    obtain ⟨b1, b2⟩ := h.G_eq hφ hτ ht'
    rw [a1, b1]; exact hD _ a2 _ b2
  set C4 := c0⁻¹ * C + 1 with hC4
  have hC4p : 0 < C4 := by positivity
  set c := min c1 (c1 * (3/4 / (C4 * (1 + C3)))) with hc
  have hcp : 0 < c := lt_min hc1 (by positivity)
  refine ⟨v, X.B, c, hcp, ?_, ?_⟩
  · intro t ht t' ht' hB
    obtain ⟨hBρ, z, hz, h1, h2, h3, h4⟩ := h.nf hφ hτ ht
    obtain ⟨-, z', hz', h1', h2', h3', h4'⟩ := h.nf hφ hτ ht'
    obtain ⟨r1, r2⟩ := h.real hz
    obtain ⟨r1', r2'⟩ := h.real hz'
    have hBK := mem_real h.hρ hBρ
    rw [← hB] at h3' h4'
    have e1 := X.hF.H_lb X.hD X.hT X.h X.hE X.hκ0 X.hκ1 hBK r1 r1' r2 r2' h3 h3'
    rw [← h4, ← h4'] at e1
    have e2 := hKE _ hBK _ (h.hm hz) _ (h.hm hz') _ _ h3 h3'
    have e3 := s_abs h3.s0 h3'.s0 (X.h.nf' X.hT r1 r2 hBK h3).2.1 (X.h.nf' X.hT r1' r2' hBK h3').2.1
    set Δ := ‖X.S t • X.R (X.q (lin X.c z)) (X.u (lin X.c z)) (X.B t) -
      X.S t' • X.R (X.q (lin X.c z')) (X.u (lin X.c z')) (X.B t)‖
    have hΔ0 : 0 ≤ Δ := norm_nonneg _
    have e4 : X.S t * ‖z - z'‖ ≤ c0⁻¹ * C * Δ := by
      have := hlc z hz z' hz'
      have h5 : c0 * (X.S t * ‖z - z'‖) ≤ C * Δ := by
        calc _ = X.S t * (c0 * ‖z - z'‖) := by ring
          _ ≤ X.S t * ‖lin X.c z - lin X.c z'‖ := mul_le_mul_of_nonneg_left this h3.s0
          _ ≤ _ := e2
      rw [mul_assoc, inv_mul_eq_div, le_div_iff₀ hc0]; linarith
    have e5 : ‖X.y t - X.y t'‖ ≤ C4 * Δ := by
      have h6 : X.y t - X.y t' = X.S t • (z - z') + (X.S t - X.S t') • z' := by
        rw [h1, h1', smul_sub, sub_smul]; abel
      rw [h6]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg h3.s0, Real.norm_eq_abs]
      have h7 : |X.S t - X.S t'| * ‖z'‖ ≤ Δ :=
        (mul_le_of_le_one_right (abs_nonneg _) (dl_norm hz')).trans e3
      rw [hC4, add_mul, one_mul]; linarith
    have e6 : ‖X.a t - X.a t'‖ ≤ C3 * (C4 * Δ) := by
      have h6 : X.a t - X.a t' = -(lin (fun j => X.q (X.c j)) (X.y t) - lin (fun j => X.q (X.c j)) (X.y t')) := by
        have := hB
        rw [GD.B_apply, GD.B_apply] at this
        rw [neg_sub, sub_eq_sub_iff_add_eq_add, this, add_comm]
      rw [h6, norm_neg]
      exact (hq3 _ _).trans (mul_le_mul_of_nonneg_left e5 hC3.le)
    have e7 : ‖t - t'‖ ≤ C4 * (1 + C3) * Δ := by
      refine sum_norm_le (by positivity) (e6.trans ?_) (e5.trans ?_)
      · nlinarith [mul_nonneg hC4p.le hΔ0]
      · nlinarith [mul_nonneg hC3.le (mul_nonneg hC4p.le hΔ0)]
    have e8 := hG t ht t' ht'
    have e9 : ‖X.V t - X.V t'‖ ≤ ‖(X.B t, X.V t) - (X.B t', X.V t')‖ := le_max_right _ _
    calc c * ‖t - t'‖ ≤ (c1 * (3/4 / (C4 * (1 + C3)))) * (C4 * (1 + C3) * Δ) := by
          gcongr; exact min_le_right _ _
      _ = c1 * (3/4 * Δ) := by field_simp
      _ ≤ c1 * ‖X.V t - X.V t'‖ := by gcongr
      _ ≤ c1 * ‖(X.B t, X.V t) - (X.B t', X.V t')‖ := by gcongr
      _ ≤ _ := e8
  · intro t ht t' ht'
    refine le_trans ?_ (hG t ht t' ht')
    have e9 : ‖X.B t - X.B t'‖ ≤ ‖(X.B t, X.V t) - (X.B t', X.V t')‖ := le_max_left _ _
    calc _ ≤ c1 * ‖X.B t - X.B t'‖ := by gcongr; exact min_le_left _ _
      _ ≤ _ := by gcongr

theorem GD.face {φ : Finset (Fin v ⊕ Fin X.w')} (hφ : φ ∈ X.C.faces) : Sm X.G (Dl φ) ∧ LLb X.G (Dl φ) := by
  rcases hφ with ⟨h1, h2⟩ | hφ
  · obtain ⟨⟨σ, hσ, hm⟩, -⟩ := X.hF.fc _ h2
    obtain ⟨g1, g2, -⟩ := X.h.fc σ hσ
    have ha : ∀ t ∈ Dl φ, X.a t = 0 := fun t ht =>
      funext fun i => GD.a_out ht i (by rw [h1]; exact Finset.notMem_empty i)
    have hy : ∀ t ∈ Dl φ, X.y t ∈ Dl φ.toRight := fun t ht => GD.y_mem ht (ha t ht)
    constructor
    · exact (Sm.comp g1 (ContDiff.sm ((contDiff_lin X.c).comp GD.cd_y) _) (fun t ht => hm (hy t ht))).congr
        (fun t ht => GD.G_a (ha t ht))
    · obtain ⟨c0, hc0, hlc⟩ := LL.comp g2
        (lin_LL (X.hF.inj.mono (fun z hz => mem_real h2 hz) : InjOn (lin X.c) (Dl φ.toRight))) hm
      refine ⟨0, 0, c0, hc0, fun t ht t' ht' _ => ?_, fun t ht t' ht' => ?_⟩
      · rw [GD.G_a (ha t ht), GD.G_a (ha t' ht')]
        refine le_trans ?_ (hlc _ (hy t ht) _ (hy t' ht'))
        gcongr
        refine sum_norm_le (norm_nonneg _) ?_ le_rfl
        rw [ha t ht, ha t' ht', sub_self, norm_zero]; exact norm_nonneg _
      · rw [LinearMap.zero_apply, LinearMap.zero_apply, sub_self, norm_zero, mul_zero]; exact norm_nonneg _
  · rcases hφ.2.1 with h2 | h2
    · have hE : ∀ t ∈ Dl φ, (X.a t, (0:E)) ∈ EE (Dl φ.toLeft) X.Pi 2 := fun t ht =>
        ⟨(GD.K_pt h2 ht).2.2.2.2.1, map_zero _, by rw [norm_zero]; norm_num⟩
      constructor
      · exact (Sm.comp (X.hD.sm _ hφ.1) (f := fun t => (X.a t, (0:E)))
          ((ContDiff.sm GD.cd_a _).prodMk (ContDiff.sm contDiff_const _)) hE).congr
          (fun t ht => (GD.K_pt h2 ht).2.2.2.2.2)
      · obtain ⟨c1, hc1, hD⟩ := X.hD.ll _ hφ.1
        refine ⟨v, X.a, c1, hc1, fun t ht t' ht' he => ?_, fun t ht t' ht' => ?_⟩
        · rw [GD.t_ext he ((GD.K_pt h2 ht).1.trans (GD.K_pt h2 ht').1.symm), sub_self, norm_zero, mul_zero]
          exact norm_nonneg _
        · rw [(GD.K_pt h2 ht).2.2.2.2.2, (GD.K_pt h2 ht').2.2.2.2.2]
          refine le_trans ?_ (hD _ (hE t ht) _ (hE t' ht'))
          gcongr
          exact le_max_left (‖X.a t - X.a t'‖) (‖(0:E) - 0‖)
    · obtain ⟨ρ, i0, σ0, Q, h⟩ := GD.fd h2
      exact ⟨h.G_sm hφ rfl, h.G_ll hφ rfl⟩

def GD.mk' (X : GD E v) (a : Rn v) (y : Rn X.w') : X.T := Sum.elim a y
theorem GD.a_mk (a : Rn v) (y : Rn X.w') : X.a (X.mk' a y) = a := rfl
theorem GD.y_mk (a : Rn v) (y : Rn X.w') : X.y (X.mk' a y) = y := rfl

theorem GD.mk_mem {φ : Finset (Fin v ⊕ Fin X.w')} {a : Rn v} {y : Rn X.w'} (h1 : ∀ i, 0 ≤ a i) (h2 : ∀ i, 0 ≤ y i)
    (h3 : ∑ i, a i + ∑ i, y i = 1) (h4 : ∀ i ∉ φ.toLeft, a i = 0) (h5 : ∀ i ∉ φ.toRight, y i = 0) :
    X.mk' a y ∈ Dl φ := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | i)
    · exact h1 i
    · exact h2 i
  · rw [Fintype.sum_sum_type]; exact h3
  · rintro (i | i) hi
    · exact h4 i (fun h => hi (Finset.mem_toLeft.1 h))
    · exact h5 i (fun h => hi (Finset.mem_toRight.1 h))

def jl (X : GD E v) (σ : Finset (Fin v)) (τ : Finset (Fin X.w')) : Finset (Fin v ⊕ Fin X.w') := σ.disjSum τ
theorem jl_l (σ : Finset (Fin v)) (τ : Finset (Fin X.w')) : (jl X σ τ).toLeft = σ := Finset.toLeft_disjSum
theorem jl_r (σ : Finset (Fin v)) (τ : Finset (Fin X.w')) : (jl X σ τ).toRight = τ := Finset.toRight_disjSum

theorem GD.K_face {σ : Finset (Fin v)} (hσ : σ ∈ X.K.faces) : X.FB (jl X σ ∅) := by
  refine ⟨by rw [jl_l]; exact hσ, Or.inl (jl_r _ _), fun j hj => ?_⟩
  rw [jl_r] at hj; exact absurd hj (Finset.notMem_empty j)

theorem GD.K_ext {b : Rn v} (hb : b ∈ X.K.real) : X.mk' b 0 ∈ X.C.real ∧ X.G (X.mk' b 0) = X.D (b, 0) := by
  obtain ⟨ρ, hρ, hbρ⟩ := hb
  have h1 : X.mk' b 0 ∈ Dl (jl X ρ ∅) := by
    refine GD.mk_mem hbρ.1 (fun i => le_rfl) (by simp [hbρ.2.1]) (fun i hi => ?_) (fun i _ => rfl)
    rw [jl_l] at hi; exact hbρ.2.2 i hi
  refine ⟨⟨_, Or.inr (GD.K_face hρ), h1⟩, ?_⟩
  rw [(GD.K_pt (jl_r _ _) h1).2.2.2.2.2, GD.a_mk]

theorem GD.G_img : X.G '' X.C.real = X.M0 := by
  classical
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    by_cases h0 : X.a t = 0
    · exact (GD.ptA ht h0).2.2.1
    · obtain ⟨a1, a2, -⟩ := GD.pt ht h0
      rw [a1]; exact X.hD.mem _ a2
  intro y0 hy0
  by_cases hW : y0 ∈ Wo X.K X.M0 X.Pi X.D
  · rw [← X.h.img] at hW
    obtain ⟨z, hz, rfl⟩ := hW
    rw [← X.hF.img] at hz
    obtain ⟨y, ⟨τ, hτ, hy⟩, rfl⟩ := hz
    have h1 : X.mk' 0 y ∈ Dl (jl X ∅ τ) := by
      refine GD.mk_mem (fun i => le_rfl) hy.1 (by simp [hy.2.1]) (fun i _ => rfl) (fun i hi => ?_)
      rw [jl_r] at hi; exact hy.2.2 i hi
    refine ⟨X.mk' 0 y, ⟨_, Or.inl ⟨jl_l _ _, by rw [jl_r]; exact hτ⟩, h1⟩, ?_⟩
    rw [GD.G_a (GD.a_mk _ _), GD.y_mk]
  have hW' : ∃ x ∈ EE X.K.real X.Pi 2, ‖x.2‖ < 1 ∧ y0 = X.D x := by
    by_contra h; exact hW ⟨hy0, h⟩
  obtain ⟨⟨b, e⟩, hx, hx1, rfl⟩ := hW'
  have hb : b ∈ X.K.real := hx.1
  have he1 : ‖e‖ < 1 := hx1
  by_cases he : e = 0
  · rw [he]; exact ⟨_, (GD.K_ext hb).1, (GD.K_ext hb).2⟩
  obtain ⟨z, hz, hzb, s, hs, hG, hH⟩ := X.hF.H_surj X.hD X.hT X.h X.hE X.hκ0 X.hκ1 hb (show X.Pi b e = e from hx.2.1) he1.le he
  have hs1 : s < 1 := by
    refine lt_of_le_of_ne hG.s1 (fun h1 => ?_)
    have h2 := (X.hF.H_norm X.hD X.hT X.h X.hE X.hκ0 X.hκ1 hb hz hzb hG).2.2 h1
    rw [hH] at h2
    rw [h2, (X.h.nf' X.hT hz hzb hb hG).2.1] at he1
    exact lt_irrefl _ he1
  rw [← X.hF.img] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨τ, hτ, hyτ, hpos⟩ := X.hF.Jb X.h hy hzb
  obtain ⟨ρ, i0, σ0, Q, h⟩ := GD.fd (X := X) hτ
  obtain ⟨hqz, hch⟩ := (h.hq _ (h.hm hyτ)).2
  set qz := X.q (lin X.c y) with hqzd
  set a : Rn v := b - s • qz with ha
  have hai : ∀ i, a i = b i - s * qz i := fun i => rfl
  have ha0 : ∀ i, 0 ≤ a i := fun i => by rw [hai]; linarith [hG.le i]
  have hsa : ∑ i, a i = 1 - s := by
    simp only [hai]
    obtain ⟨_, _, hbb⟩ := hb
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hbb.2.1, hqz.2.1, mul_one]
  have hane : a ≠ 0 := by
    intro h0; rw [h0] at hsa; simp at hsa; linarith
  set σ : Finset (Fin v) := Finset.univ.filter (fun i => a i ≠ 0) with hσ
  have hσm : ∀ i ∈ σ, s * qz i < b i := fun i hi => by
    have := lt_of_le_of_ne (ha0 i) (Finset.mem_filter.1 hi).2.symm
    rw [hai] at this; linarith
  have hσK : σ ∈ X.K.faces := by
    obtain ⟨ρ', hρ', hbb⟩ := hb
    refine X.K.down ρ' hρ' σ (fun i hi => ?_) ?_
    · by_contra hne
      have h1 := hσm i hi
      rw [hbb.2.2 i hne] at h1
      have := mul_nonneg hs.le (hqz.1 i); linarith
    · by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine hane (funext fun i => ?_)
      by_contra h0
      have : i ∈ σ := Finset.mem_filter.2 ⟨Finset.mem_univ i, h0⟩
      rw [hne] at this; exact absurd this (Finset.notMem_empty i)
  have hcompat : ∀ j ∈ τ, ∀ i ∈ σ, ∀ i', X.q (X.c j) i' ≤ X.q (X.c j) i := by
    intro j hj i hi i'
    have h1 := hG.mx i (hσm i hi) i0
    rw [hqzd, h.qlin hyτ, lin_apply, Finset.sum_apply, Finset.sum_apply] at h1
    have hcj := fun k (hk : k ∈ τ) => (h.hq _ (h.vert hk)).2.2
    have h2 : ∀ k ∈ Finset.univ, (y k • X.q (X.c k)) i ≤ (y k • X.q (X.c k)) i0 := by
      intro k _
      by_cases hk : k ∈ τ
      · exact mul_le_mul_of_nonneg_left (hcj k hk i) (hyτ.1 k)
      · show y k * _ ≤ y k * _
        rw [hyτ.2.2 k hk, zero_mul, zero_mul]
    have h3 := (Finset.sum_eq_sum_iff_of_le h2).1 (le_antisymm (Finset.sum_le_sum h2) h1) j (Finset.mem_univ j)
    have h4 : X.q (X.c j) i = X.q (X.c j) i0 := mul_left_cancel₀ (hpos j hj) h3
    rw [h4]; exact hcj j hj i'
  have hFB : X.FB (jl X σ τ) := by
    refine ⟨by rw [jl_l]; exact hσK, Or.inr (by rw [jl_r]; exact hτ), ?_⟩
    rw [jl_l, jl_r]; exact hcompat
  have hmem : X.mk' a (s • y) ∈ Dl (jl X σ τ) := by
    refine GD.mk_mem ha0 (fun i => mul_nonneg hs.le (hyτ.1 i)) ?_ (fun i hi => ?_) (fun i hi => ?_)
    · show ∑ i, a i + ∑ i, s * y i = 1
      rw [hsa, ← Finset.mul_sum, hyτ.2.1]; ring
    · rw [jl_l] at hi
      by_contra h0
      exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h0⟩)
    · rw [jl_r] at hi
      show s * y i = 0
      rw [hyτ.2.2 i hi, mul_zero]
  refine ⟨X.mk' a (s • y), ⟨_, Or.inr hFB, hmem⟩, ?_⟩
  rw [GD.G_b (by rw [GD.a_mk]; exact hane)]
  have hS : X.S (X.mk' a (s • y)) = s := by
    show ∑ i, s * y i = s
    rw [← Finset.mul_sum, hyτ.2.1, mul_one]
  have hB : X.B (X.mk' a (s • y)) = b := by
    rw [GD.B_apply, GD.a_mk, GD.y_mk, map_smul, ← h.qlin hyτ, ha]; exact sub_add_cancel _ _
  have hV : X.V (X.mk' a (s • y)) = e := by
    unfold GD.V
    rw [hS, hB, GD.y_mk, smul_smul, inv_mul_cancel₀ hs.ne', one_smul, hH]
  rw [hB, hV]

end P7e
end OMA368
end

noncomputable section
open Set Metric Topology Filter
open scoped ContDiff InnerProductSpace
namespace OMA368

section P7f

theorem exists_chi : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ s, s ≤ 1/4 → χ s = 0) ∧ (∀ s, 3/4 ≤ s → χ s = 1) ∧
    ∀ s, 0 ≤ χ s ∧ χ s ≤ 1 := by
  refine ⟨fun s => Real.smoothTransition (2 * s - 1/2), Real.smoothTransition.contDiff.comp (by fun_prop),
    fun s hs => Real.smoothTransition.zero_of_nonpos (by linarith),
    fun s hs => Real.smoothTransition.one_of_one_le (by linarith),
    fun s => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {v : ℕ}

theorem exists_GD {K : Cx (Fin v)} {M0 S0 : Set E} {ρM ρS : E → E} {p : Rn v → E}
    (h : SD K M0 S0 ρM ρS p) : ∃ X : GD E v, X.K = K ∧ X.M0 = M0 ∧ (∀ b ∈ K.real, X.D (b, 0) = p b) ∧
      ∀ i, {i} ∈ X.L'.faces := by
  classical
  obtain ⟨Pi, D, hD, hDp⟩ := h.db
  obtain ⟨R, Ri, hT⟩ := hD.td
  obtain ⟨w, L, g, hL1, hinj, himg, hfc⟩ := hD.run2 h.pair.hM h.pair.cM
  have hch : ∀ z, ∃ x : Rn v × E, g z ∈ Bdd K Pi D → x ∈ EE K.real Pi 2 ∧ ‖x.2‖ = 1 ∧ g z = D x := by
    intro z
    by_cases hz : g z ∈ Bdd K Pi D
    · obtain ⟨x, h1, h2, h3⟩ := hz
      exact ⟨x, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose xx hxx using hch
  have hS : S2D K M0 Pi D L g (fun z => (xx z).1) (fun z => (xx z).2) :=
    ⟨hinj, himg, hfc, fun z hz hzb => hxx z hzb⟩
  obtain ⟨χ, c1, c2, c3, c4⟩ := exists_chi
  have hκs : ContDiff ℝ ∞ (fun s => (1 - χ s) * s) := (contDiff_const.sub c1).mul contDiff_id
  obtain ⟨A, hA, hAl⟩ := (ContDiff.sm hκs (Icc (0:ℝ) 1)).lip isCompact_Icc
  obtain ⟨m, hm, hE⟩ := hS.exm hD hT (κ := fun s => (1 - χ s) * s) hA
    (fun s h0 h1 => ⟨mul_nonneg (by linarith [(c4 s).2]) h0, mul_le_of_le_one_left h0 (by linarith [(c4 s).1])⟩)
    (fun s s' h0 h1 h0' h1' => hAl s ⟨h0, h1⟩ s' ⟨h0', h1'⟩)
  obtain ⟨w', L', c, f1, f2, f3, f4⟩ := fa L hm
  exact ⟨{ K := K, M0 := M0, Pi := Pi, D := D, w := w, L := L, g := g, q := _, u := _, R := R, Ri := Ri, w' := w', L' := L', c := c, m := m, κ := _, χ := χ, hD := hD, hT := hT, h := hS, hF := ⟨hm, f2, f3, f4⟩, hE := hE, chS := c1, ch0 := c2, ch1 := c3, hκ := fun s => rfl }, rfl, rfl, hDp, f1⟩

theorem glue {K : Cx (Fin v)} (hK1 : ∀ i, {i} ∈ K.faces) {M0 S0 : Set E} {ρM ρS : E → E} {p : Rn v → E}
    (h : SD K M0 S0 ρM ρS p) : ∃ (W : ℕ) (L : Cx (Fin W)) (G : Rn W → E) (j : Fin v ↪ Fin W),
      InjOn G L.real ∧ G '' L.real = M0 ∧ (∀ i, {i} ∈ L.faces) ∧ (∀ σ ∈ K.faces, σ.map j ∈ L.faces) ∧
      (∀ x ∈ K.real, G (fun i => ∑ k, if j k = i then x k else 0) = p x) ∧
      ∀ σ ∈ L.faces, Sm G (Dl σ) ∧ LLb G (Dl σ) := by
  classical
  obtain ⟨X, rfl, rfl, hDp, hL1⟩ := exists_GD h
  set e : (Fin v ⊕ Fin X.w') ≃ Fin (v + X.w') := finSumFinEquiv with he
  let P : Rn (v + X.w') →ₗ[ℝ] X.T := LinearMap.funLeft ℝ ℝ e
  have hP : ∀ t i, P t i = t (e i) := fun t i => rfl
  have hPc : ContDiff ℝ ∞ P := (LinearMap.toContinuousLinearMap P).contDiff
  have hPi : Function.Injective P := fun t t' h => by
    funext i
    have := congrFun h (e.symm i)
    rw [hP, hP, e.apply_symm_apply] at this; exact this
  let em := e.symm.toEmbedding
  have hDl : ∀ σ : Finset (Fin (v + X.w')), ∀ t, t ∈ Dl σ ↔ P t ∈ Dl (σ.map em) := by
    intro σ t
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun i => h1 _, ?_, fun i hi => h3 _ (fun hh => hi ?_)⟩
      · rw [← h2]; exact Equiv.sum_comp e t
      · rw [Finset.mem_map]; exact ⟨e i, hh, e.symm_apply_apply i⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
      · have := h1 (e.symm i); rwa [hP, e.apply_symm_apply] at this
      · rw [← h2]; exact (Equiv.sum_comp e t).symm
      · have := h3 (e.symm i) (fun hh => hi ?_)
        · rwa [hP, e.apply_symm_apply] at this
        · rw [Finset.mem_map] at hh
          obtain ⟨k, hk, hk'⟩ := hh
          rwa [← e.symm.injective hk']
  let L : Cx (Fin (v + X.w')) :=
    { faces := {σ | σ.map em ∈ X.C.faces}
      nonempty := fun σ hσ => Finset.map_nonempty.1 (X.C.nonempty _ hσ)
      down := fun σ hσ τ hτ hne => X.C.down _ hσ _ (Finset.map_subset_map.2 hτ) (hne.map) }
  have hLr : ∀ t, t ∈ L.real ↔ P t ∈ X.C.real := by
    intro t
    constructor
    · rintro ⟨σ, hσ, ht⟩; exact ⟨_, hσ, (hDl σ t).1 ht⟩
    · rintro ⟨φ, hφ, ht⟩
      have e1 : (φ.map e.toEmbedding).map em = φ := by
        rw [Finset.map_map]
        convert Finset.map_refl
        ext i; exact e.symm_apply_apply i
      refine ⟨φ.map e.toEmbedding, ?_, (hDl _ t).2 ?_⟩
      · show (φ.map e.toEmbedding).map em ∈ X.C.faces
        rw [e1]; exact hφ
      · rw [e1]; exact ht
  have hPs : ∀ s : X.T, P (fun i => s (e.symm i)) = s := fun s => by
    funext i; rw [hP, e.symm_apply_apply]
  refine ⟨v + X.w', L, fun t => X.G (P t), ⟨fun i => e (Sum.inl i), fun i j h => Sum.inl_injective (e.injective h)⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht t' ht' hh
    exact hPi (GD.G_inj ((hLr t).1 ht) ((hLr t').1 ht') hh)
  · rw [← GD.G_img (X := X)]
    ext y; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨_, (hLr t).1 ht, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      refine ⟨fun i => s (e.symm i), (hLr _).2 (by rw [hPs]; exact hs), ?_⟩
      show X.G (P _) = _
      rw [hPs]
  · intro i
    show ({i} : Finset _).map em ∈ X.C.faces
    rw [Finset.map_singleton]
    show {e.symm i} ∈ X.C.faces
    rcases e.symm i with k | k
    · right
      have h1 : ({Sum.inl k} : Finset (Fin v ⊕ Fin X.w')) = jl X {k} ∅ := by
        unfold jl; ext x; rcases x with x | x <;> simp
      rw [h1]; exact GD.K_face (hK1 k)
    · left
      have h1 : ({Sum.inr k} : Finset (Fin v ⊕ Fin X.w')) = jl X ∅ {k} := by
        unfold jl; ext x; rcases x with x | x <;> simp
      rw [h1]; exact ⟨jl_l _ _, by rw [jl_r]; exact hL1 k⟩
  · intro σ hσ
    show (σ.map _).map em ∈ X.C.faces
    right
    have h1 : (σ.map ⟨fun i => e (Sum.inl i), fun i j h => Sum.inl_injective (e.injective h)⟩).map em = jl X σ ∅ := by
      unfold jl
      ext x
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
        have : em (e (Sum.inl k)) = Sum.inl k := e.symm_apply_apply _
        show em (e (Sum.inl k)) ∈ _
        rw [this]; simpa using hk
      · intro hx
        rcases x with x | x
        · exact ⟨_, ⟨x, by simpa using hx, rfl⟩, e.symm_apply_apply _⟩
        · simp at hx
    rw [h1]; exact GD.K_face hσ
  · intro x hx
    rw [← hDp x hx, ← (GD.K_ext hx).2]
    show X.G (P _) = _
    congr 1
    funext i
    rw [hP]
    rcases i with i | i
    · show ∑ k, (if e (Sum.inl k) = e (Sum.inl i) then x k else 0) = x i
      rw [Finset.sum_eq_single i]
      · rw [if_pos rfl]
      · intro k _ hk; rw [if_neg (fun h => hk (Sum.inl_injective (e.injective h)))]
      · intro h; exact absurd (Finset.mem_univ i) h
    · show ∑ k, (if e (Sum.inl k) = e (Sum.inr i) then x k else 0) = 0
      refine Finset.sum_eq_zero (fun k _ => ?_)
      rw [if_neg (fun h => by have := e.injective h; simp at this)]
  · intro σ hσ
    obtain ⟨h1, n, B, c, hc, h2, h3⟩ := GD.face (X := X) (φ := σ.map em) hσ
    have hm : ∀ t ∈ Dl σ, P t ∈ Dl (σ.map em) := fun t ht => (hDl σ t).1 ht
    refine ⟨Sm.comp h1 (ContDiff.sm hPc _) hm, n, B.comp P, c, hc, fun y hy z hz hyz => ?_, fun y hy z hz =>
      h3 _ (hm y hy) _ (hm z hz)⟩
    refine le_trans ?_ (h2 _ (hm y hy) _ (hm z hz) hyz)
    gcongr
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    have := norm_le_pi_norm (P y - P z) (e.symm i)
    rwa [Pi.sub_apply, hP, hP, e.apply_symm_apply] at this

end P7f
end OMA368
end

noncomputable section
open Set Metric Topology Filter
open scoped ContDiff InnerProductSpace Manifold
namespace OMA368

section P8a

abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- extend a locally smooth function to a globally smooth one, near a compact set -/
theorem ext_near {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : V → F} {U P : Set V} (hU : IsOpen U) (hP : IsCompact P)
    (hPU : P ⊆ U) (hf : ContDiffOn ℝ ∞ f U) :
    ∃ (φ : V → F) (O : Set V), ContDiff ℝ ∞ φ ∧ IsOpen O ∧ P ⊆ O ∧ O ⊆ U ∧ EqOn f φ O := by
  obtain ⟨C, hC, h1, h2⟩ := exists_compact_between hP hU hPU
  obtain ⟨φ, hφ, he⟩ := sm_of_local (f := f) hC.isClosed (fun x hx => ⟨U, hU.mem_nhds (h2 hx), f, hf, fun _ _ => rfl⟩)
  exact ⟨φ, interior C, hφ, isOpen_interior, h1, interior_subset.trans h2, he.mono interior_subset⟩

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def Hh {n : ℕ} (φ : Eu n → F) (x : Eu n × F) : Rn n × F :=
  (fun i => ⟪x.2 - φ x.1, fderiv ℝ φ x.1 (EuclideanSpace.single i 1)⟫_ℝ, x.2)

theorem Hh_sm {n : ℕ} {φ : Eu n → F} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (Hh φ) := by
  refine ContDiff.prodMk (contDiff_pi.2 (fun i => ?_)) contDiff_snd
  have h1 : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by exact le_rfl)
  exact (contDiff_snd.sub (hφ.comp contDiff_fst)).inner ℝ ((h1.comp contDiff_fst).clm_apply contDiff_const)

theorem eu_ext {n : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {A : Eu n →L[ℝ] G}
    (h : ∀ i, A (EuclideanSpace.single i 1) = 0) (v : Eu n) : A v = 0 := by
  have h1 : v = ∑ i, v i • EuclideanSpace.single i (1:ℝ) := by
    ext j; simp [EuclideanSpace.single_apply, Pi.single_apply]
  rw [h1, map_sum]
  exact Finset.sum_eq_zero (fun i _ => by rw [map_smul, h, smul_zero])

theorem Hh_inj {n : ℕ} {φ : Eu n → F} (hφ : ContDiff ℝ ∞ φ) {z0 : Eu n}
    (hd : ∀ v, fderiv ℝ φ z0 v = 0 → v = 0) (v : Eu n × F) (hv : fderiv ℝ (Hh φ) (z0, φ z0) v = 0) : v = 0 := by
  have h0 : HasFDerivAt (Hh φ) (fderiv ℝ (Hh φ) (z0, φ z0)) (z0, φ z0) :=
    ((Hh_sm hφ).differentiable (by simp) _).hasFDerivAt
  have h2 : HasFDerivAt (fun x : Eu n × F => (Hh φ x).2)
      ((ContinuousLinearMap.snd ℝ _ _).comp (fderiv ℝ (Hh φ) (z0, φ z0))) (z0, φ z0) :=
    (ContinuousLinearMap.snd ℝ (Rn n) F).hasFDerivAt.comp _ h0
  have h2' : HasFDerivAt (fun x : Eu n × F => (Hh φ x).2) (ContinuousLinearMap.snd ℝ _ _) (z0, φ z0) :=
    (ContinuousLinearMap.snd ℝ (Eu n) F).hasFDerivAt
  have e2 : v.2 = 0 := by
    have := congrArg (fun A : (Eu n × F) →L[ℝ] F => A v) (h2'.unique h2)
    simp only [ContinuousLinearMap.comp_apply, hv, map_zero] at this
    exact this
  have hφd : HasFDerivAt φ (fderiv ℝ φ z0) z0 := (hφ.differentiable (by simp) _).hasFDerivAt
  have hφ2 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) z0) z0 :=
    (((hφ.fderiv_right (m := ∞) (by exact le_rfl)).differentiable (by simp)) _).hasFDerivAt
  have e1 : ∀ i, ⟪fderiv ℝ φ z0 v.1, fderiv ℝ φ z0 (EuclideanSpace.single i 1)⟫_ℝ = 0 := by
    intro i
    have h1 : HasFDerivAt (fun x : Eu n × F => (Hh φ x).1 i)
        ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ (Rn n) F).comp (fderiv ℝ (Hh φ) (z0, φ z0)))) (z0, φ z0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt.comp _ ((ContinuousLinearMap.fst ℝ (Rn n) F).hasFDerivAt.comp _ h0)
    have a1 : HasFDerivAt (fun x : Eu n × F => x.2 - φ x.1)
        (ContinuousLinearMap.snd ℝ (Eu n) F - (fderiv ℝ φ z0).comp (ContinuousLinearMap.fst ℝ (Eu n) F)) (z0, φ z0) := by
      refine (ContinuousLinearMap.snd ℝ (Eu n) F).hasFDerivAt.sub ?_
      exact HasFDerivAt.comp (z0, φ z0) (f := fun x : Eu n × F => x.1) (g := φ) hφd (ContinuousLinearMap.fst ℝ (Eu n) F).hasFDerivAt
    have a2 : HasFDerivAt (fun x : Eu n × F => fderiv ℝ φ x.1 (EuclideanSpace.single i 1))
        (((ContinuousLinearMap.apply ℝ F (EuclideanSpace.single i (1:ℝ))).comp (fderiv ℝ (fderiv ℝ φ) z0)).comp
          (ContinuousLinearMap.fst ℝ (Eu n) F)) (z0, φ z0) := by
      refine HasFDerivAt.comp (z0, φ z0) (f := fun x : Eu n × F => x.1)
        (g := fun z => fderiv ℝ φ z (EuclideanSpace.single i 1)) ?_ (ContinuousLinearMap.fst ℝ (Eu n) F).hasFDerivAt
      exact (ContinuousLinearMap.apply ℝ F (EuclideanSpace.single i (1:ℝ))).hasFDerivAt.comp _ hφ2
    have a3 := a1.inner ℝ a2
    have := congrArg (fun A : (Eu n × F) →L[ℝ] ℝ => A v) (h1.unique a3)
    simp only [ContinuousLinearMap.comp_apply, hv, map_zero] at this
    simp [fderivInnerCLM_apply, e2] at this
    exact this
  have e3 : fderiv ℝ φ z0 v.1 = 0 := by
    have := eu_ext (A := (innerSL ℝ (fderiv ℝ φ z0 v.1)).comp (fderiv ℝ φ z0)) (fun i => e1 i) v.1
    exact inner_self_eq_zero.1 this
  exact Prod.ext (hd _ e3) e2

theorem Hh_crit {n : ℕ} {φ : Eu n → F} (hφ : ContDiff ℝ ∞ φ) {z : Eu n} {y : F}
    (h : ∀ᶠ z' in 𝓝 z, ‖y - φ z‖ ≤ ‖y - φ z'‖) : Hh φ (z, y) = (0, y) := by
  have hφd : HasFDerivAt φ (fderiv ℝ φ z) z := (hφ.differentiable (by simp) _).hasFDerivAt
  have h1 : HasFDerivAt (fun z' => y - φ z') (-(fderiv ℝ φ z)) z := hφd.const_sub y
  have h2 := h1.inner ℝ h1
  have h3 : IsLocalMin (fun z' => ⟪y - φ z', y - φ z'⟫_ℝ) z := by
    filter_upwards [h] with z' hz'
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    gcongr
  have h4 := h3.hasFDerivAt_eq_zero h2
  refine Prod.ext (funext fun i => ?_) rfl
  have h5 := congrArg (fun A : Eu n →L[ℝ] ℝ => A (EuclideanSpace.single i 1)) h4
  simp [fderivInnerCLM_apply, real_inner_comm] at h5
  show ⟪y - φ z, fderiv ℝ φ z (EuclideanSpace.single i 1)⟫_ℝ = 0
  first
  | exact h5
  | (rw [real_inner_comm]; exact h5)
  | linarith

theorem ret {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [Nonempty X]
    [ChartedSpace (Eu n) X] [IsManifold 𝓘(ℝ, Eu n) ∞ X] {e : X → F}
    (he : ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, F) ∞ e) (hi : Function.Injective e)
    (hd : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, Eu n) 𝓘(ℝ, F) e x)) :
    ∃ (r : F → X) (Ω : Set F), IsOpen Ω ∧ range e ⊆ Ω ∧ ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, Eu n) ∞ r Ω ∧ ∀ x, r (e x) = x := by
  have hmin : ∀ y : F, ∃ x : X, ∀ x', ‖y - e x‖ ≤ ‖y - e x'‖ := by
    intro y
    have hc : Continuous (fun x => ‖y - e x‖) := (continuous_const.sub he.continuous).norm
    obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := X)) hc.continuousOn
    exact ⟨x, fun x' => hx (mem_univ x')⟩
  choose r hr using hmin
  have hre : ∀ x, r (e x) = x := fun x => by
    have := hr (e x) x
    rw [sub_self, norm_zero] at this
    exact (hi (sub_eq_zero.1 (norm_le_zero_iff.1 this))).symm
  have hemb : IsClosedEmbedding e := he.continuous.isClosedEmbedding hi
  have key : ∀ x0, ∃ O, IsOpen O ∧ e x0 ∈ O ∧ ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, Eu n) ∞ r O := by
    intro x0
    set ψ := extChartAt 𝓘(ℝ, Eu n) x0 with hψ
    have ht : IsOpen ψ.target := isOpen_extChartAt_target x0
    have hz0 : ψ x0 ∈ ψ.target := mem_extChartAt_target x0
    have hf : ContDiffOn ℝ ∞ (e ∘ ψ.symm) ψ.target := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact he.comp_contMDiffOn (contMDiffOn_extChartAt_symm x0)
    obtain ⟨φ, O1, hφ, hO1, hz1, hOt, heq⟩ := ext_near ht isCompact_singleton (singleton_subset_iff.2 hz0) hf
    have hz1' : ψ x0 ∈ O1 := hz1 rfl
    have hφ0 : φ (ψ x0) = e x0 := by
      rw [← heq hz1']; show e (ψ.symm (ψ x0)) = _
      rw [extChartAt_to_inv]
    have hinj : ∀ v, fderiv ℝ φ (ψ x0) v = 0 → v = 0 := by
      have h1 : fderiv ℝ φ (ψ x0) = fderiv ℝ (e ∘ ψ.symm) (ψ x0) :=
        (Filter.eventuallyEq_of_mem (hO1.mem_nhds hz1') heq).fderiv_eq.symm
      have h2 : mfderiv 𝓘(ℝ, Eu n) 𝓘(ℝ, F) e x0 = fderiv ℝ (e ∘ ψ.symm) (ψ x0) := by
        rw [(he.mdifferentiable (by simp) x0).mfderiv]
        simp [writtenInExtChartAt, hψ]
        try rfl
      intro v hv
      apply hd x0
      rw [h2, ← h1]
      exact hv.trans (map_zero _).symm
    obtain ⟨U, hU, hUa, -, -, hUi, hUd⟩ := embed_nhds (Hh_sm hφ) (isCompact_singleton (x := (ψ x0, φ (ψ x0))))
      (injOn_singleton _ _) (by rintro x rfl; exact Hh_inj hφ hinj) isOpen_univ (subset_univ _)
    obtain ⟨P, hPc, hPi, hPU⟩ := exists_compact_between isCompact_singleton hU hUa
    obtain ⟨θ, hθ, hθe⟩ := sm_inv (Hh_sm hφ) hPc (fun x hx => hUd x (hPU hx)) (θ := Function.invFunOn (Hh φ) P)
      (fun z hz => (hUi.mono hPU).leftInvOn_invFunOn hz)
    have hθ' : ∀ x ∈ P, θ (Hh φ x) = x := fun x hx => by
      rw [← hθe ⟨x, hx, rfl⟩]; exact (hUi.mono hPU).leftInvOn_invFunOn hx
    have hrt : Tendsto r (𝓝 (e x0)) (𝓝 x0) := by
      rw [hemb.isInducing.tendsto_nhds_iff, tendsto_iff_norm_sub_tendsto_zero]
      have h1 : Tendsto (fun y => 2 * ‖y - e x0‖) (𝓝 (e x0)) (𝓝 0) := by
        have : Tendsto (fun y => 2 * ‖y - e x0‖) (𝓝 (e x0)) (𝓝 (2 * ‖e x0 - e x0‖)) :=
          ((continuous_const.mul (continuous_id.sub continuous_const).norm).tendsto _)
        simpa using this
      refine squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) h1
      have h2 := hr y x0
      have h3 : e (r y) - e x0 = (y - e x0) - (y - e (r y)) := by abel
      show ‖e (r y) - e x0‖ ≤ _
      rw [h3]
      refine (norm_sub_le _ _).trans ?_
      linarith
    have hψt : Tendsto (fun y => ψ (r y)) (𝓝 (e x0)) (𝓝 (ψ x0)) := (continuousAt_extChartAt x0).tendsto.comp hrt
    have hpt : Tendsto (fun y => (ψ (r y), y)) (𝓝 (e x0)) (𝓝 (ψ x0, φ (ψ x0))) := by
      rw [hφ0]; exact hψt.prodMk_nhds tendsto_id
    have ev : ∀ᶠ y in 𝓝 (e x0), r y = ψ.symm (θ (0, y)).1 ∧ (θ (0, y)).1 ∈ ψ.target := by
      filter_upwards [hpt (isOpen_interior.mem_nhds (hPi rfl)), hψt (hO1.mem_nhds hz1'),
        hrt (extChartAt_source_mem_nhds (I := 𝓘(ℝ, Eu n)) x0)] with y h1 h2 h3
      have h4 : ψ.symm (ψ (r y)) = r y := ψ.left_inv h3
      have h5 : Hh φ (ψ (r y), y) = (0, y) := by
        refine Hh_crit hφ ?_
        filter_upwards [hO1.mem_nhds h2] with z' hz'
        rw [← heq h2, ← heq hz']
        show ‖y - e (ψ.symm (ψ (r y)))‖ ≤ _
        rw [h4]; exact hr y _
      have h6 := hθ' _ (interior_subset h1)
      rw [h5] at h6
      rw [h6]
      exact ⟨h4.symm, hOt h2⟩
    obtain ⟨O, hO, hOo, hOx⟩ := _root_.mem_nhds_iff.1 ev
    refine ⟨O, hOo, hOx, ?_⟩
    have h7 : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, Eu n) ∞ (fun y => ψ.symm (θ (0, y)).1) O := by
      have h8 : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, Eu n) ∞ (fun y : F => (θ (0, y)).1) :=
        (contDiff_fst.comp (hθ.comp (contDiff_const.prodMk contDiff_id))).contMDiff
      exact (contMDiffOn_extChartAt_symm x0).comp h8.contMDiffOn (fun y hy => (hO hy).2)
    exact h7.congr (fun y hy => (hO hy).1)
  choose O hO hOx hOs using key
  refine ⟨r, ⋃ x, O x, isOpen_iUnion hO, ?_, ?_, hre⟩
  · rintro _ ⟨x, rfl⟩; exact mem_iUnion.2 ⟨x, hOx x⟩
  · intro y hy
    obtain ⟨x, hx⟩ := mem_iUnion.1 hy
    exact ((hOs x).contMDiffAt ((hO x).mem_nhds hx)).contMDiffWithinAt

end P8a
end OMA368
end

noncomputable section
open Set Metric Topology Filter
open scoped ContDiff InnerProductSpace Manifold
open OMA.S_mo_368175 (realization simplex facePoint SmoothTriangulation ExtendsFrom ComplexOn)
namespace OMA368

section P8b

def toCx {v : ℕ} (K : ComplexOn v) : Cx (Fin v) where
  faces := K.faces
  nonempty := fun σ hσ => (K.isRelLowerSet_faces hσ).1
  down := fun σ hσ τ hτ hne => (K.isRelLowerSet_faces hσ).2 hτ hne

theorem real_eq {v : ℕ} (K : ComplexOn v) : realization K = (toCx K).real := by
  ext x
  constructor
  · rintro ⟨⟨h1, h2⟩, σ, hσ, h3⟩; exact ⟨σ, hσ, h1, h2, h3⟩
  · rintro ⟨σ, hσ, h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, σ, hσ, h3⟩

def ofCx {v : ℕ} (L : Cx (Fin v)) (h : ∀ i, {i} ∈ L.faces) : ComplexOn v where
  faces := L.faces
  isRelLowerSet_faces := fun σ hσ => ⟨L.nonempty σ hσ, fun τ hτ hne => L.down σ hσ τ hτ hne⟩
  singleton_mem := h

variable {v d : ℕ}

def fpL (j : Fin (d+1) ↪ Fin v) : Eu d →ₗ[ℝ] Rn v where
  toFun t i := (if j 0 = i then - ∑ k, t k else 0) + ∑ k : Fin d, if j k.succ = i then t k else 0
  map_add' s t := by
    funext i
    simp only [PiLp.add_apply, Finset.sum_add_distrib, Pi.add_apply]
    have : ∑ k : Fin d, (if j k.succ = i then s k + t k else 0) =
        (∑ k : Fin d, if j k.succ = i then s k else 0) + ∑ k : Fin d, if j k.succ = i then t k else 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun k _ => by split_ifs <;> simp)
    rw [this]; split_ifs <;> ring
  map_smul' c t := by
    funext i
    simp only [PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
    have : ∑ k : Fin d, (if j k.succ = i then c * t k else 0) = c * ∑ k : Fin d, if j k.succ = i then t k else 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by split_ifs <;> simp)
    rw [this]; split_ifs <;> ring

theorem fp_eq (j : Fin (d+1) ↪ Fin v) (t : Eu d) : facePoint j t = facePoint j 0 + fpL j t := by
  funext i
  show _ = facePoint j 0 i + ((if j 0 = i then - ∑ k, t k else 0) + ∑ k : Fin d, if j k.succ = i then t k else 0)
  unfold facePoint
  simp only [PiLp.zero_apply, Finset.sum_const_zero, sub_zero, ite_self, add_zero]
  split_ifs <;> ring

theorem fp_sub (j : Fin (d+1) ↪ Fin v) (t t' : Eu d) : facePoint j t - facePoint j t' = fpL j (t - t') := by
  rw [fp_eq j t, fp_eq j t', map_sub]; abel

theorem fp_cd (j : Fin (d+1) ↪ Fin v) : ContDiff ℝ ∞ (facePoint j) := by
  have : facePoint j = fun t => facePoint j 0 + fpL j t := funext (fp_eq j)
  rw [this]
  exact contDiff_const.add (LinearMap.toContinuousLinearMap (fpL j)).contDiff

theorem fp_zero (j : Fin (d+1) ↪ Fin v) (t : Eu d) : facePoint j t (j 0) = 1 - ∑ k, t k := by
  unfold facePoint
  rw [if_pos rfl]
  refine add_eq_left.2 (Finset.sum_eq_zero (fun k _ => ?_))
  rw [if_neg (fun h => Fin.succ_ne_zero k (j.injective h))]

theorem fp_succ (j : Fin (d+1) ↪ Fin v) (t : Eu d) (k : Fin d) : facePoint j t (j k.succ) = t k := by
  unfold facePoint
  rw [if_neg (fun h => Fin.succ_ne_zero k (j.injective h).symm), zero_add, Finset.sum_eq_single k]
  · rw [if_pos rfl]
  · intro l _ hl; rw [if_neg (fun h => hl (Fin.succ_injective _ (j.injective h)))]
  · intro h; exact absurd (Finset.mem_univ k) h

theorem fp_out (j : Fin (d+1) ↪ Fin v) (t : Eu d) {i : Fin v} (hi : i ∉ Finset.univ.map j) : facePoint j t i = 0 := by
  have h : ∀ l, j l ≠ i := fun l h => hi (Finset.mem_map.2 ⟨l, Finset.mem_univ l, h⟩)
  unfold facePoint
  rw [if_neg (h 0), zero_add]
  exact Finset.sum_eq_zero (fun k _ => by rw [if_neg (h _)])

theorem sum_face (j : Fin (d+1) ↪ Fin v) {x : Rn v} (hx : ∀ i ∉ Finset.univ.map j, x i = 0) :
    ∑ i, x i = x (j 0) + ∑ k : Fin d, x (j k.succ) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map j)) (fun i _ hi => hx i hi), Finset.sum_map,
    Fin.sum_univ_succ]

theorem fp_mem (j : Fin (d+1) ↪ Fin v) {t : Eu d} (ht : t ∈ simplex d) : facePoint j t ∈ Dl (Finset.univ.map j) := by
  refine ⟨fun i => ?_, ?_, fun i hi => fp_out j t hi⟩
  · by_cases hi : i ∈ Finset.univ.map j
    · obtain ⟨l, -, rfl⟩ := Finset.mem_map.1 hi
      refine Fin.cases ?_ (fun k => ?_) l
      · rw [fp_zero]; linarith [ht.2]
      · rw [fp_succ]; exact ht.1 k
    · rw [fp_out j t hi]
  · rw [sum_face j (fun i hi => fp_out j t hi), fp_zero]
    simp only [fp_succ]; ring

def pr (j : Fin (d+1) ↪ Fin v) : Rn v →ₗ[ℝ] Eu d where
  toFun x := WithLp.toLp 2 (fun k => x (j k.succ))
  map_add' x y := rfl
  map_smul' c x := rfl

theorem pr_apply (j : Fin (d+1) ↪ Fin v) (x : Rn v) (k : Fin d) : pr j x k = x (j k.succ) := rfl

theorem pr_fp (j : Fin (d+1) ↪ Fin v) (t : Eu d) : pr j (facePoint j t) = t := by
  ext k; rw [pr_apply, fp_succ]

theorem pr_mem (j : Fin (d+1) ↪ Fin v) {x : Rn v} (hx : x ∈ Dl (Finset.univ.map j)) :
    pr j x ∈ simplex d ∧ facePoint j (pr j x) = x := by
  have h1 := sum_face j hx.2.2
  rw [hx.2.1] at h1
  refine ⟨⟨fun k => hx.1 _, ?_⟩, ?_⟩
  · simp only [pr_apply]; linarith [hx.1 (j 0)]
  · funext i
    by_cases hi : i ∈ Finset.univ.map j
    · obtain ⟨l, -, rfl⟩ := Finset.mem_map.1 hi
      refine Fin.cases ?_ (fun k => ?_) l
      · rw [fp_zero]; simp only [pr_apply]; linarith
      · rw [fp_succ, pr_apply]
    · rw [fp_out j _ hi, hx.2.2 i hi]

theorem lin_bd {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (A : V →ₗ[ℝ] W) : ∃ C ≥ 1, ∀ x, ‖A x‖ ≤ C * ‖x‖ := by
  refine ⟨‖LinearMap.toContinuousLinearMap A‖ + 1, by linarith [norm_nonneg (LinearMap.toContinuousLinearMap A)], fun x => ?_⟩
  refine ((LinearMap.toContinuousLinearMap A).le_opNorm x).trans ?_
  gcongr; linarith

theorem simplex_compact (d : ℕ) : IsCompact (simplex d) := by
  let j : Fin (d+1) ↪ Fin (d+1) := Function.Embedding.refl _
  have : simplex d = pr j '' Dl (Finset.univ.map j) := by
    ext t; constructor
    · intro ht; exact ⟨_, fp_mem j ht, pr_fp j t⟩
    · rintro ⟨x, hx, rfl⟩; exact (pr_mem j hx).1
  rw [this]
  exact (isCompact_Dl _).image (LinearMap.continuous_of_finiteDimensional _)

theorem simplex_convex (d : ℕ) : Convex ℝ (simplex d) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · show 0 ≤ a * x i + b * y i
    have := mul_nonneg ha (hx.1 i); have := mul_nonneg hb (hy.1 i); linarith
  · show ∑ i, (a * x i + b * y i) ≤ 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    nlinarith [hx.2, hy.2]

theorem simplex_int (d : ℕ) : ∃ x0, x0 ∈ interior (simplex d) := by
  refine ⟨WithLp.toLp 2 (fun _ => 1 / ((d:ℝ) + 1)), ?_⟩
  rw [mem_interior]
  refine ⟨(⋂ i, {t : Eu d | 0 < t i}) ∩ {t : Eu d | ∑ i, t i < 1}, fun t ht => ?_, ?_, ?_⟩
  · exact ⟨fun i => (mem_iInter.1 ht.1 i).le, ht.2.le⟩
  · refine (isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (by fun_prop))).inter
      (isOpen_lt (by fun_prop) continuous_const)
  · refine ⟨mem_iInter.2 (fun i => ?_), ?_⟩
    · show (0:ℝ) < 1 / ((d:ℝ) + 1)
      positivity
    · show ∑ i : Fin d, 1 / ((d:ℝ) + 1) < 1
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div, div_lt_one (by positivity)]
      linarith

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem fwd {s : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (Eu s) S] {K : ComplexOn v}
    {h : ↥(realization K) ≃ₜ S} (hT : SmoothTriangulation s K h) {f : S → F}
    (hf : ContMDiff 𝓘(ℝ, Eu s) 𝓘(ℝ, F) ∞ f) (hi : Function.Injective f)
    (hd : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, Eu s) 𝓘(ℝ, F) f x)) {p : Rn v → F}
    (hp : ∀ x : ↥(realization K), p x.val = f (h x)) {σ : Finset (Fin v)} (hσ : σ ∈ K.faces) :
    Sm p (Dl σ) ∧ LL p (Dl σ) := by
  obtain ⟨d, hdσ⟩ : ∃ d, σ.card = d + 1 := ⟨σ.card - 1, by
    have := Finset.card_pos.2 (K.isRelLowerSet_faces hσ).1; omega⟩
  set j : Fin (d+1) ↪ Fin v := (σ.orderEmbOfFin hdσ).toEmbedding with hj
  have hjσ : Finset.univ.map j = σ := Finset.map_orderEmbOfFin_univ σ hdσ
  obtain ⟨U, G, hU, hsU, -, hGs, hGd, hGx⟩ := hT d j (by rw [hjσ]; exact hσ)
  have h1 : ContDiffOn ℝ ∞ (f ∘ G) U := by
    rw [← contMDiffOn_iff_contDiffOn]; exact hf.comp_contMDiffOn hGs
  obtain ⟨φ, O, hφ, hO, hsO, hOU, heq⟩ := ext_near hU (simplex_compact d) hsU h1
  have hφi : InjOn φ (simplex d) := by
    intro t ht t' ht' he
    rw [← heq (hsO ht), ← heq (hsO ht')] at he
    obtain ⟨x, hx, hx'⟩ := hGx t ht
    obtain ⟨y, hy, hy'⟩ := hGx t' ht'
    have h2 := hi he
    rw [hx', hy'] at h2
    have h3 : x = y := h.injective h2
    rw [← pr_fp j t, ← pr_fp j t', ← hx, ← hy, h3]
  have hφd : ∀ t ∈ simplex d, ∀ v, fderiv ℝ φ t v = 0 → v = 0 := by
    intro t ht v hv
    have a1 : fderiv ℝ φ t = fderiv ℝ (f ∘ G) t :=
      (Filter.eventuallyEq_of_mem (hO.mem_nhds (hsO ht)) heq).fderiv_eq.symm
    have a2 : MDifferentiableAt 𝓘(ℝ, Eu d) 𝓘(ℝ, Eu s) G t :=
      ((hGs t (hsU ht)).contMDiffAt (hU.mem_nhds (hsU ht))).mdifferentiableAt (by simp)
    have a3 := mfderiv_comp t (hf.mdifferentiable (by simp) (G t)) a2
    rw [mfderiv_eq_fderiv, ← a1] at a3
    apply hGd t (hsU ht)
    apply hd (G t)
    have a4 := congrArg (fun A => A v) a3
    refine (a4.symm.trans hv).trans ?_
    exact ((congrArg (mfderiv 𝓘(ℝ, Eu s) 𝓘(ℝ, F) f (G t)) (ContinuousLinearMap.map_zero (mfderiv 𝓘(ℝ, Eu d) 𝓘(ℝ, Eu s) G t))).trans
      (ContinuousLinearMap.map_zero (mfderiv 𝓘(ℝ, Eu s) 𝓘(ℝ, F) f (G t)))).symm
  have hpe : ∀ x ∈ Dl σ, p x = φ (pr j x) := by
    intro x hx
    rw [← hjσ] at hx
    obtain ⟨b1, b2⟩ := pr_mem j hx
    obtain ⟨y, hy, hy'⟩ := hGx _ b1
    rw [b2] at hy
    rw [← hy, hp y, ← hy', hy]
    exact heq (hsO b1)
  have hm : MapsTo (pr j) (Dl σ) (simplex d) := fun x hx => by rw [← hjσ] at hx; exact (pr_mem j hx).1
  constructor
  · refine (ContDiff.sm (hφ.comp (LinearMap.toContinuousLinearMap (pr j)).contDiff) _).congr hpe
  · refine (LL.comp (ll_imm hφ (simplex_compact d) hφi hφd) ?_ hm).congr hpe
    obtain ⟨C, -, hC⟩ := lin_bd (fpL j)
    refine LL.of_leftInv (C := C) (fun x hx y hy => ?_)
    rw [← hjσ] at hx hy
    have := hC (pr j x - pr j y)
    rwa [← fp_sub, (pr_mem j hx).2, (pr_mem j hy).2] at this

theorem ret_ext {n : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M] [ChartedSpace (Eu n) M] {ι : M → F}
    (hι : ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, F) ∞ ι) {r : F → M} {Ω : Set F} (hΩ : IsOpen Ω) (hr : range ι ⊆ Ω)
    (hrs : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, Eu n) ∞ r Ω) (hre : ∀ x, r (ι x) = x) :
    ∃ (ρ : F → F) (O : Set F), Retr (range ι) ρ ∧ IsOpen O ∧ range ι ⊆ O ∧ O ⊆ Ω ∧ EqOn (ι ∘ r) ρ O := by
  have h1 : ContDiffOn ℝ ∞ (ι ∘ r) Ω := by
    rw [← contMDiffOn_iff_contDiffOn]; exact hι.comp_contMDiffOn hrs
  obtain ⟨ρ, O, hρ, hO, h2, h3, h4⟩ := ext_near hΩ (isCompact_range hι.continuous) hr h1
  refine ⟨ρ, O, ⟨hρ, ⟨O, hO, h2, fun y hy => ?_⟩, ?_⟩, hO, h2, h3, h4⟩
  · rw [← h4 hy]; exact ⟨_, rfl⟩
  · rintro _ ⟨x, rfl⟩
    rw [← h4 (h2 ⟨x, rfl⟩)]; exact congrArg ι (hre x)

theorem bwd {n W : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (Eu n) M] {ι : M → F}
    (hι : ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, F) ∞ ι) (hιe : IsClosedEmbedding ι) {r : F → M} {ρ : F → F} {O : Set F}
    (hO : IsOpen O) (hOr : range ι ⊆ O) (hrs : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, Eu n) ∞ r O) (hre : ∀ x, r (ι x) = x)
    (hρ : ContDiff ℝ ∞ ρ) (hρr : EqOn (ι ∘ r) ρ O) {L : Cx (Fin W)} (hL : ∀ i, {i} ∈ L.faces) {G : Rn W → F}
    (hGi : InjOn G L.real) (hGr : G '' L.real = range ι) (hGf : ∀ σ ∈ L.faces, Sm G (Dl σ) ∧ LLb G (Dl σ)) :
    ∃ g : ↥(realization (ofCx L hL)) ≃ₜ M, SmoothTriangulation n (ofCx L hL) g ∧ ∀ x, g x = r (G x.val) := by
  have hreal : realization (ofCx L hL) = L.real := real_eq _
  have hιr : ∀ x ∈ L.real, ι (r (G x)) = G x := by
    intro x hx
    obtain ⟨m, hm⟩ : G x ∈ range ι := by rw [← hGr]; exact ⟨x, hx, rfl⟩
    rw [← hm, hre]
  let g0 : ↥(realization (ofCx L hL)) → M := fun x => r (G x.val)
  have hmem : ∀ x : ↥(realization (ofCx L hL)), x.val ∈ L.real := fun x => hreal ▸ x.2
  have hc : Continuous g0 := by
    rw [hιe.isInducing.continuous_iff]
    have h1 : ι ∘ g0 = fun x : ↥(realization (ofCx L hL)) => G x.val := funext fun x => hιr _ (hmem x)
    rw [h1]
    exact (cont_real (fun σ hσ => (hGf σ hσ).1.continuousOn)).comp_continuous continuous_subtype_val hmem
  have hb : Function.Bijective g0 := by
    constructor
    · intro x y hxy
      have := congrArg ι hxy
      rw [hιr _ (hmem x), hιr _ (hmem y)] at this
      exact Subtype.ext (hGi (hmem x) (hmem y) this)
    · intro m
      obtain ⟨x, hx, hxm⟩ : ι m ∈ G '' L.real := by rw [hGr]; exact ⟨m, rfl⟩
      exact ⟨⟨x, hreal ▸ hx⟩, by show r (G x) = m; rw [hxm, hre]⟩
  have : CompactSpace ↥(realization (ofCx L hL)) := by
    rw [hreal]; exact isCompact_iff_compactSpace.1 L.isCompact_real
  let g : ↥(realization (ofCx L hL)) ≃ₜ M := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g0 hb) hc
  refine ⟨g, ?_, fun x => rfl⟩
  intro d j hjf
  obtain ⟨⟨φ, hφ, hφe⟩, m, B, c, hc0, hB1, hB2⟩ := hGf _ hjf
  have hjr : ∀ t ∈ simplex d, facePoint j t ∈ L.real := fun t ht => mem_real hjf (fp_mem j ht)
  set f0 : Eu d → F := fun t => φ (facePoint j t) with hf0
  have hf0s : ContDiff ℝ ∞ f0 := hφ.comp (fp_cd j)
  have hf0G : ∀ t ∈ simplex d, f0 t = G (facePoint j t) := fun t ht => (hφe (fp_mem j ht)).symm
  have hf0O : ∀ t ∈ simplex d, f0 t ∈ O := fun t ht => hOr (by rw [← hGr, hf0G t ht]; exact ⟨_, hjr t ht, rfl⟩)
  set f1 : Eu d → F := fun t => ρ (f0 t) with hf1
  have hf1s : ContDiff ℝ ∞ f1 := hρ.comp hf0s
  have hf1G : ∀ t ∈ simplex d, f1 t = G (facePoint j t) := fun t ht => by
    show ρ (f0 t) = _
    rw [← hρr (hf0O t ht), hf0G t ht]; exact hιr _ (hjr t ht)
  have hf1i : InjOn f1 (simplex d) := by
    intro t ht t' ht' he
    rw [hf1G t ht, hf1G t' ht'] at he
    rw [← pr_fp j t, ← pr_fp j t', hGi (hjr t ht) (hjr t' ht') he]
  obtain ⟨C, hC1, hC⟩ := lin_bd (pr j)
  obtain ⟨x0, hx0⟩ := simplex_int d
  have hCp : 0 < C := by linarith
  have hsubB : ∀ y z, (B.comp (fpL j)) y - (B.comp (fpL j)) z = B (facePoint j y) - B (facePoint j z) := by
    intro y z
    rw [← map_sub, ← map_sub, fp_sub]; rfl
  have hf1d : ∀ t ∈ simplex d, ∀ v, fderiv ℝ f1 t v = 0 → v = 0 := by
    intro t ht v hv
    refine fderiv_inj_of_LL (f := f1) (simplex_convex d) ht hx0 ((hf1s.differentiable (by simp)) t).hasFDerivAt
      (B.comp (fpL j)) (c := c / C) (by positivity) ?_ ?_ v hv
    · intro y hy z hz hyz
      rw [hf1G y hy, hf1G z hz]
      refine le_trans ?_ (hB1 _ (fp_mem j hy) _ (fp_mem j hz) ?_)
      · have := hC (facePoint j y - facePoint j z)
        rw [map_sub, pr_fp, pr_fp] at this
        rw [div_mul_eq_mul_div, div_le_iff₀ hCp]
        nlinarith
      · have := hsubB y z
        rw [hyz, sub_self] at this; exact (sub_eq_zero.1 this.symm)
    · intro y hy z hz
      rw [hf1G y hy, hf1G z hz, hsubB]
      refine le_trans ?_ (hB2 _ (fp_mem j hy) _ (fp_mem j hz))
      gcongr
      exact div_le_self hc0.le hC1
  obtain ⟨U, hU, hsU, hUO, hUe, -, hUd⟩ := embed_nhds hf1s (simplex_compact d) hf1i hf1d
    (hO.preimage hf0s.continuous) hf0O
  have hrf : ContMDiffOn 𝓘(ℝ, Eu d) 𝓘(ℝ, Eu n) ∞ (fun t => r (f0 t)) U :=
    hrs.comp hf0s.contMDiff.contMDiffOn (fun t ht => hUO ht)
  have hιf : ∀ t ∈ U, ι (r (f0 t)) = f1 t := fun t ht => hρr (hUO ht)
  refine ⟨U, fun t => r (f0 t), hU, hsU, ?_, hrf, ?_, ?_⟩
  · refine IsEmbedding.of_comp (g := ι) (continuousOn_iff_continuous_restrict.1 hrf.continuousOn) hιe.continuous ?_
    have : (ι ∘ fun t : U => r (f0 t)) = fun t : U => f1 t := funext fun t => hιf t t.2
    rw [this]; exact hUe
  · intro t ht
    have a2 : MDifferentiableAt 𝓘(ℝ, Eu d) 𝓘(ℝ, Eu n) (fun t => r (f0 t)) t :=
      ((hrf t ht).contMDiffAt (hU.mem_nhds ht)).mdifferentiableAt (by simp)
    have a3 := mfderiv_comp t (hι.mdifferentiable (by simp) (r (f0 t))) a2
    have a1 : fderiv ℝ f1 t = fderiv ℝ (ι ∘ fun t => r (f0 t)) t :=
      (Filter.eventuallyEq_of_mem (hU.mem_nhds ht) (fun x hx => hιf x hx)).fderiv_eq.symm
    rw [mfderiv_eq_fderiv, ← a1] at a3
    intro (v : Eu d) (v' : Eu d) hvv
    have a4 : fderiv ℝ f1 t v = fderiv ℝ f1 t v' := by
      rw [a3]
      exact congrArg (mfderiv 𝓘(ℝ, Eu n) 𝓘(ℝ, F) ι (r (f0 t))) hvv
    exact sub_eq_zero.1 (hUd t ht (v - v') (((fderiv ℝ f1 t).map_sub v v').trans (sub_eq_zero.2 a4)))
  · intro t ht
    refine ⟨⟨facePoint j t, hreal ▸ hjr t ht⟩, rfl, ?_⟩
    show r (f0 t) = r (G (facePoint j t))
    rw [hf0G t ht]

end P8b
end OMA368
end

noncomputable section
open Set Metric Topology Filter
open scoped ContDiff InnerProductSpace Manifold
open OMA.S_mo_368175 (realization simplex facePoint SmoothTriangulation ExtendsFrom ComplexOn)
namespace OMA368

section P8c

theorem retr_pair {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {M0 S0 : Set F} {ρM ρS : F → F} (hM : Retr M0 ρM) (hS : Retr S0 ρS) (hsub : S0 ⊆ M0) (cM : IsCompact M0)
    (cS : IsCompact S0) : Pair M0 S0 ρM (fun x => ρS (ρM x)) := by
  refine ⟨hM, ⟨hS.sm.comp hM.sm, ?_, fun x hx => ?_⟩, hsub, cM, cS, fun p hp v => ?_⟩
  · obtain ⟨Ω, h1, h2, h3⟩ := hS.ex
    refine ⟨ρM ⁻¹' Ω, h1.preimage hM.sm.continuous, fun x hx => ?_, fun x hx => h3 hx⟩
    show ρM x ∈ Ω
    rw [hM.fix x (hsub hx)]; exact h2 hx
  · show ρS (ρM x) = x
    rw [hM.fix x (hsub hx), hS.fix x hx]
  · have h1 : HasFDerivAt (fun x => ρS (ρM x)) ((fderiv ℝ ρS (ρM p)).comp (fderiv ℝ ρM p)) p :=
      ((hS.sm.differentiable (by simp)) (ρM p)).hasFDerivAt.comp p ((hM.sm.differentiable (by simp)) p).hasFDerivAt
    rw [h1.fderiv]
    show fderiv ℝ ρS (ρM p) (fderiv ℝ ρM p (fderiv ℝ ρM p v)) = fderiv ℝ ρS (ρM p) (fderiv ℝ ρM p v)
    rw [hM.idem (hsub hp)]

theorem retr_of {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (Eu n) X] [IsManifold 𝓘(ℝ, Eu n) ∞ X] {e : X → F}
    (he : ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, F) ∞ e) (hi : Function.Injective e)
    (hd : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, Eu n) 𝓘(ℝ, F) e x)) : ∃ ρ : F → F, Retr (range e) ρ := by
  rcases isEmpty_or_nonempty X with h | h
  · refine ⟨id, contDiff_id, ⟨∅, isOpen_empty, ?_, fun x hx => absurd hx (notMem_empty x)⟩, fun x _ => rfl⟩
    rw [range_eq_empty]
  · obtain ⟨r, Ω, h1, h2, h3, h4⟩ := ret he hi hd
    obtain ⟨ρ, O, h5, -⟩ := ret_ext he h1 h2 h3 h4
    exact ⟨ρ, h5⟩

theorem face_pt {v d : ℕ} {K : ComplexOn v} {j : Fin (d+1) ↪ Fin v} (h : Finset.univ.map j ∈ K.faces) :
    Nonempty ↥(realization K) := by
  refine ⟨⟨facePoint j 0, ?_⟩⟩
  rw [real_eq]
  exact mem_real (L := toCx K) h (fp_mem j ⟨fun i => le_rfl, by simp⟩)

theorem extends_all (s : ℕ) (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (Eu s) S] [IsManifold 𝓘(ℝ, Eu s) ∞ S] : ExtendsFrom s S := by
  classical
  intro n M _ _ _ _ _ e heE heS heD v K h hT
  rcases isEmpty_or_nonempty M with hM | hM
  · have hS : IsEmpty S := ⟨fun x => hM.false (e x)⟩
    have hK : IsEmpty ↥(realization K) := ⟨fun x => hS.false (h x)⟩
    refine ⟨v, K, Homeomorph.empty, Function.Embedding.refl _, fun d j hj => ?_, fun σ hσ => ?_, fun x => (hK.false x).elim⟩
    · exact (hK.false (face_pt hj).some).elim
    · rw [Finset.map_refl]; exact hσ
  obtain ⟨N, ι, hι, hιe, hιd⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, Eu n)) (M := M)
  obtain ⟨r, Ω, h1, h2, h3, h4⟩ := ret hι hιe.injective hιd
  obtain ⟨ρM, O, hρM, hO, hrO, hOΩ, hρr⟩ := ret_ext hι h1 h2 h3 h4
  have hf : ContMDiff 𝓘(ℝ, Eu s) 𝓘(ℝ, Eu N) ∞ (ι ∘ e) := hι.comp heS
  have hfi : Function.Injective (ι ∘ e) := hιe.injective.comp heE.injective
  have hfd : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, Eu s) 𝓘(ℝ, Eu N) (ι ∘ e) x) := by
    intro x
    rw [mfderiv_comp x (hι.mdifferentiable (by simp) (e x)) (heS.mdifferentiable (by simp) x)]
    exact (hιd (e x)).comp (heD x)
  obtain ⟨ρS, hρS⟩ := retr_of hf hfi hfd
  have hsub : range (ι ∘ e) ⊆ range ι := range_comp_subset_range _ _
  have hpair := retr_pair hρM hρS hsub (isCompact_range hι.continuous) (isCompact_range hf.continuous)
  set p : Rn v → Eu N := fun x => if hx : x ∈ realization K then ι (e (h ⟨x, hx⟩)) else 0 with hp
  have hpx : ∀ x : ↥(realization K), p x.val = (ι ∘ e) (h x) := fun x => by
    rw [hp]; simp only [x.2, dif_pos]; rfl
  have hSD : SD (toCx K) (range ι) (range (ι ∘ e)) ρM (fun x => ρS (ρM x)) p := by
    refine ⟨hpair, fun σ hσ => (fwd hT hf hfi hfd hpx hσ).1, fun σ hσ => (fwd hT hf hfi hfd hpx hσ).2, ?_, ?_⟩
    · intro x hx y hy hxy
      rw [← real_eq] at hx hy
      have h5 := (hpx ⟨x, hx⟩).symm.trans (hxy.trans (hpx ⟨y, hy⟩))
      exact congrArg Subtype.val (h.injective (hfi h5))
    · rw [← real_eq]
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨h ⟨x, hx⟩, (hpx ⟨x, hx⟩).symm⟩
      · rintro ⟨z, rfl⟩
        refine ⟨(h.symm z).val, (h.symm z).2, ?_⟩
        rw [hpx, h.apply_symm_apply]
  obtain ⟨W, L, G, j, g1, g2, g3, g4, g5, g6⟩ := glue (K := toCx K) (fun i => K.singleton_mem i) hSD
  obtain ⟨g, hg, hgx⟩ := bwd hι hιe hO hrO (h3.mono hOΩ) h4 hρM.sm hρr g3 g1 g2 g6
  refine ⟨W, ofCx L g3, g, j, hg, g4, fun x => ?_⟩
  have hx : x.val ∈ (toCx K).real := by rw [← real_eq]; exact x.2
  have hy : (fun i => ∑ k, if j k = i then x.val k else 0) ∈ realization (ofCx L g3) := by
    rw [real_eq]
    obtain ⟨σ, hσ, hxσ⟩ := hx
    refine mem_real (L := toCx (ofCx L g3)) (σ := σ.map j) (g4 σ hσ) ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · exact Finset.sum_nonneg (fun k _ => by split_ifs; exacts [hxσ.1 k, le_rfl])
    · rw [Finset.sum_comm, ← hxσ.2.1]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.sum_ite_eq]; simp
    · refine Finset.sum_eq_zero (fun k _ => ?_)
      split_ifs with hk
      · refine hxσ.2.2 k (fun hkσ => hi ?_)
        rw [← hk]; exact Finset.mem_map_of_mem j hkσ
      · rfl
  refine ⟨⟨_, hy⟩, fun i => rfl, ?_⟩
  rw [hgx]
  show r (G _) = _
  rw [g5 _ hx, hpx]
  exact h4 _

end P8c
end OMA368
end

theorem OMA.solution : type_of% @OMA.S_mo_368175.main := by
  refine ⟨fun s S _ _ _ _ _ => OMA368.extends_all s S, fun s => ?_⟩
  exact OMA368.extends_all s _
