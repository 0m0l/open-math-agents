import OMAStatements.S_mo_125298
import Mathlib
-- ID: mo-125298
-- UTC: 2026-12-23T21:20:29Z
-- SHA: bdce4650e0ee80cfb4b2a39157aa313888ff54bf
-- Local statement commit: 1bce58969ef230bf6f0a0570be1f9c9b35fd74cc
-- Model: GPT-6

open OMA.S_mo_125298 Metric Filter Set
open scoped Topology

set_option maxHeartbeats 1600000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_125298.main) := by
  classical
  intro H
  let S := ball (0 : Plane) 1
  have ho : IsOpen S := isOpen_ball
  have hz : (0 : Plane) ∈ S := mem_ball_self one_pos
  let w : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hw : Tendsto w atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let C := insert (0 : ℝ) (range w)
  have hc : IsClosed C := hw.isCompact_insert_range.isClosed
  have hn : C.Nonempty := ⟨0, Or.inl rfl⟩
  let g : Plane × Plane → ℝ := fun p => min ‖p.1‖ (infDist p.2.1 C)
  let F : System2 := ⟨fun p => (0, -1 - √‖p.2‖), fun _ => (1,0), fun p => (√(g p),0)⟩
  have hs : ∀ a b d : ℝ, 0 ≤ a → 0 ≤ b → |a-b| ≤ d → |√a - √b| ≤ d ^ (1 / 2 : ℝ) := by
    intro a b d ha hb h
    rw [← Real.sqrt_eq_rpow]
    have hd := (abs_nonneg _).trans h
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    have sa := Real.sq_sqrt ha
    have sb := Real.sq_sqrt hb
    have sd := Real.sq_sqrt hd
    have na := Real.sqrt_nonneg a
    have nb := Real.sqrt_nonneg b
    have nd := Real.sqrt_nonneg d
    rw [abs_le]
    constructor <;> nlinarith
  have gn : ∀ p, 0 ≤ g p := fun p => le_min (norm_nonneg _) infDist_nonneg
  have he : F.elliptic S := by
    intro p _
    simp only [F]
    nlinarith [Real.sqrt_nonneg ‖p.2‖]
  have hq : F.quasilinear S := by
    refine ⟨0,hz,0,(1,0),Or.inl ?_⟩
    norm_num [F, Prod.norm_def]
  have h1 : coeffRegular S (1/2) F.col₁ := by
    intro R _
    refine ⟨1,one_pos,?_⟩
    intro p q _ _ _ _
    change dist ((0:ℝ), -1 - √‖p.2‖) (0, -1 - √‖q.2‖) ≤ _
    rw [Prod.dist_eq, dist_self, Real.dist_eq, one_mul, Prod.dist_eq]
    refine max_le (by positivity) ?_
    rw [show -1 - √‖p.2‖ - (-1 - √‖q.2‖) = √‖q.2‖ - √‖p.2‖ by ring]
    apply hs _ _ _ (norm_nonneg _) (norm_nonneg _)
    rw [abs_sub_comm]
    exact (abs_norm_sub_norm_le _ _).trans (by rw [← dist_eq_norm]; exact le_max_right _ _)
  have h2 : coeffRegular S (1/2) F.col₂ := by
    intro R _
    refine ⟨1,one_pos,?_⟩
    intro p q _ _ _ _
    simp only [F,dist_self]
    positivity
  have h3 : coeffRegular S (1/2) F.b := by
    intro R _
    refine ⟨1,one_pos,?_⟩
    intro p q _ _ _ _
    rw [one_mul]
    change dist (√(g p), (0:ℝ)) (√(g q), 0) ≤ _
    rw [Prod.dist_eq, dist_self, Real.dist_eq]
    refine max_le (hs _ _ _ (gn p) (gn q) ?_) (by positivity)
    apply (abs_min_sub_min_le_max _ _ _ _).trans
    rw [Prod.dist_eq]
    refine max_le ((abs_norm_sub_norm_le _ _).trans ?_) ?_
    · rw [← dist_eq_norm]; exact le_max_left _ _
    · apply le_trans _ (le_max_right _ _)
      rw [Prod.dist_eq]
      apply le_trans _ (le_max_left _ _)
      exact abs_sub_le_iff.mpr ⟨by linarith [infDist_le_infDist_add_dist (x := p.2.1) (y := q.2.1) (s := C)],
        by linarith [infDist_le_infDist_add_dist (x := q.2.1) (y := p.2.1) (s := C), dist_comm p.2.1 q.2.1]⟩
  let u : ℝ → Plane → Plane := fun c => S.indicator (fun _ => (c,0))
  have uv : ∀ c x, x ∈ S → u c x = (c,0) := fun c x hx => indicator_of_mem hx _
  have ud : ∀ c x, x ∈ S → HasFDerivAt (u c) (0 : Plane →L[ℝ] Plane) x := by
    intro c x hx
    apply (hasFDerivAt_const (𝕜 := ℝ) (c, (0:ℝ)) x).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hx] with y hy using uv c y hy
  have uj : ∀ c k : ℝ, |c| ≤ k → jetBound S (1/2) (u c) 0 k := by
    intro c k hk
    have kn := (abs_nonneg c).trans hk
    constructor
    · intro x hx
      simp [uv c x hx, Prod.norm_def, hk]
    intro D hD
    have dd : ∀ x ∈ S, D (u c) x = 0 ∧ D 0 x = 0 := by
      intro x hx
      rcases hD with h|h
      · rw [h]; simp [dx, (ud c x hx).fderiv]
      · have : D = dy := h
        rw [this]; simp [dy, (ud c x hx).fderiv]
    constructor
    · intro x hx; simp [(dd x hx).1, (dd x hx).2, kn]
    · intro x hx y hy
      simp only [(dd x hx).1, (dd x hx).2, (dd y hy).1, (dd y hy).2, dist_self]
      positivity
  have us : ∀ c ∈ C, u c ∈ Sol S (1/2) F := by
    intro c h
    refine ⟨fun x hx => indicator_of_notMem hx _, fun x hx =>
      (ud c x hx).differentiableAt.differentiableWithinAt, ⟨|c|+1, by positivity, uj _ _ (by linarith)⟩, ?_⟩
    intro x hx
    simp [dx, dy, (ud c x hx).fderiv, F, g, uv c x hx, infDist_zero_of_mem h]
    rfl
  have uz : u 0 = 0 := by funext x; by_cases h : x ∈ S <;> simp [u, h]
  have sol0 := us 0 (Or.inl rfl)
  rw [uz] at sol0
  obtain ⟨E, A, B, D, V, f, vo, ⟨a,ha,fa⟩, fm, _, fc, fi⟩ :=
    H S ho (convex_ball (0:Plane) 1 |>.isConnected ⟨0,hz⟩) isBounded_ball
      (1/2) (by norm_num) (by norm_num) F he hq h1 h2 h3 0 sol0
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp vo a ha
  obtain ⟨s,hsp,hss⟩ := fc a ha (1/4) (by norm_num)
  rw [fa] at hss
  let W := ball a (min r s)
  have wp : 0 < min r s := lt_min hr hsp
  have wa : a ∈ W := mem_ball_self wp
  have wv : W ⊆ V := (ball_subset_ball (min_le_left r s)).trans hr'
  let e : E → ℝ := fun b => (f b 0).1
  have ec : ContinuousOn e W := by
    rw [Metric.continuousOn_iff]
    intro b hb ε hε
    obtain ⟨δ,hδ,hd⟩ := fc b (wv hb) (ε/2) (by positivity)
    refine ⟨δ,hδ,?_⟩
    intro c hcw hcb
    have hh := (hd c (wv hcw) hcb).1 0 hz
    rw [Prod.dist_eq] at hh
    exact lt_of_le_of_lt (max_le_iff.mp hh).1 (by linarith)
  have sub : e '' W ⊆ C := by
    rintro _ ⟨b,hb,rfl⟩
    have sol := fm (wv hb)
    have jet := hss b (wv hb) (lt_min_iff.mp (mem_ball.mp hb)).2
    by_contra hn'
    have hp : 0 < infDist (f b 0).1 C := (hc.notMem_iff_infDist_pos hn).mp hn'
    have ct : ContinuousAt (fun x => infDist (f b x).1 C) 0 :=
      (lipschitz_infDist_pt (s := C)).continuous.continuousAt.comp
        ((sol.2.1.continuousOn.continuousAt (ho.mem_nhds hz)).fst)
    have ev : ∀ᶠ x in 𝓝 (0:Plane), ‖x‖ < infDist (f b x).1 C :=
      (continuousAt_id.norm.eventually_lt ct (by simpa using hp))
    have ev' : ∀ᶠ x in 𝓝 (0:Plane), x ∈ S := ho.mem_nhds hz
    have ne : ∀ᶠ x in 𝓝[≠] (0:Plane), x ≠ 0 := self_mem_nhdsWithin
    obtain ⟨x,⟨hx,hlt⟩,hne⟩ := (((ev'.and ev).filter_mono nhdsWithin_le_nhds).and ne).exists
    have eq : ∀ y ∈ S, (dx (f b) y).1 = (dy (f b) y).2 + √(g (y,f b y)) := by
      intro y hy
      simpa [F] using congrArg Prod.fst (sol.2.2.2 y hy)
    have ex := eq x hx
    have ez := eq 0 hz
    rw [show g (x,f b x) = ‖x‖ from min_eq_left hlt.le] at ex
    rw [show g (0,f b 0) = 0 by simp [g, min_eq_left infDist_nonneg], Real.sqrt_zero] at ez
    have jx := (jet.2 dx (by simp)).2 x hx 0 hz
    have jy := (jet.2 dy (by simp)).2 x hx 0 hz
    simp only [dx, dy, fderiv_zero, Pi.zero_apply, zero_apply, sub_zero, dist_zero_right,
      ← Real.sqrt_eq_rpow, Prod.dist_eq, Real.dist_eq] at jx jy
    have lx := (abs_le.mp (max_le_iff.mp jx).1).2
    have ly := (abs_le.mp (max_le_iff.mp jy).2).1
    unfold dx dy at ex ez
    linarith [Real.sqrt_pos.2 (norm_pos_iff.mpr hne)]
  have td : C.Countable := (countable_range w).insert 0
  have same := td.isTotallyDisconnected _ sub ((convex_ball a (min r s)).isPreconnected.image e ec)
  obtain ⟨δ,hd,hi⟩ := fi a ha (min r s) wp
  rw [fa] at hi
  obtain ⟨n,hnd⟩ := (hw.eventually (gt_mem_nhds hd)).exists
  have pn : 0 < w n := by unfold w; positivity
  obtain ⟨b,_,hb,hu⟩ := hi _ (us (w n) (Or.inr ⟨n,rfl⟩)) (uj _ _ (by rw [abs_of_pos pn]; exact hnd.le))
  have ee : e b = e a := same ⟨b,hb,rfl⟩ ⟨a,wa,rfl⟩
  simp [e, hu, fa, uv _ _ hz] at ee
  exact pn.ne' ee
