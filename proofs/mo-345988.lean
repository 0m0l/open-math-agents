import OMAStatements.S_mo_345988
import Mathlib

open Set Filter Topology
open scoped unitInterval

namespace OMA.P_mo_345988

private theorem uniform_lifting_radius {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] {p : X → Y} (hp : Continuous p) (ho : IsOpenMap p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y, dist y (p x) < δ → ∃ z, p z = y ∧ dist z x < ε := by
  let U (x : X) : Set (X × Y) := Metric.ball x (ε / 2) ×ˢ (p '' Metric.ball x (ε / 2))
  have hU : ∀ x, IsOpen (U x) := fun _ => Metric.isOpen_ball.prod (ho _ Metric.isOpen_ball)
  have hcov : range (fun x => (x, p x)) ⊆ ⋃ x, U x := by
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ Metric.ball x (ε / 2) := Metric.mem_ball_self (half_pos hε)
    exact mem_iUnion.mpr ⟨x, hx, mem_image_of_mem p hx⟩
  obtain ⟨δ, hδ, h⟩ :=
    lebesgue_number_lemma_of_metric (isCompact_range (continuous_id.prodMk hp)) hU hcov
  refine ⟨δ, hδ, fun x y hxy => ?_⟩
  obtain ⟨a, ha⟩ := h (x, p x) (mem_range_self x)
  have hx : (x, p x) ∈ U a := ha (Metric.mem_ball_self hδ)
  have hy : (x, y) ∈ U a := ha (by simpa [Metric.mem_ball, Prod.dist_eq, hδ] using hxy)
  obtain ⟨z, hz, rfl⟩ := hy.2
  refine ⟨z, rfl, ?_⟩
  have := dist_triangle z a x
  have hz' := Metric.mem_ball.mp hz
  have hx' := Metric.mem_ball.mp hx.1
  rw [dist_comm a x] at this
  linarith

private theorem exists_grid (ε : ℝ) (hε : 0 < ε) :
    ∃ (g : ℕ → I) (idx : I → ℕ), g 0 = 0 ∧ idx 0 = 0 ∧ Monotone g ∧
      (∀ j, dist (g (j + 1)) (g j) ≤ ε) ∧ (∀ t, dist (g (idx t)) t ≤ ε) := by
  classical
  let g : ℕ → I := Set.Icc.addNSMul zero_le_one ε
  have hg0 : g 0 = 0 := Subtype.ext (Set.Icc.addNSMul_zero _)
  have hgm : Monotone g := Set.Icc.monotone_addNSMul zero_le_one hε.le
  obtain ⟨m, hm⟩ := Set.Icc.addNSMul_eq_right zero_le_one hε
  have hcover (t : I) : ∃ j : ℕ, t ≤ g (j + 1) := by
    refine ⟨m, ?_⟩
    change (t : ℝ) ≤ (g (m + 1) : ℝ)
    rw [hm _ (Nat.le_succ _)]
    exact t.2.2
  let idx (t : I) : ℕ := Nat.find (hcover t)
  have hleft (t : I) : g (idx t) ≤ t := by
    cases h : idx t with
    | zero => rw [hg0]; exact t.2.1
    | succ k =>
      apply le_of_lt
      have hk : k < Nat.find (hcover t) := by
        change k < idx t
        omega
      exact lt_of_not_ge (Nat.find_min (hcover t) hk)
  have hdist (t : I) (j : ℕ) (ht : t ∈ Icc (g j) (g (j + 1))) :
      dist t (g j) ≤ ε := by
    change |(t : ℝ) - (g j : ℝ)| ≤ ε
    exact Set.Icc.abs_sub_addNSMul_le zero_le_one hε.le j ht
  refine ⟨g, idx, hg0, ?_, hgm, fun j => hdist _ _ ⟨hgm (Nat.le_succ _), le_rfl⟩, ?_⟩
  · exact Nat.le_zero.mp (Nat.find_min' (hcover 0) (show (0 : I) ≤ g (0 + 1) from (g _).2.1))
  · intro t
    rw [dist_comm]
    exact hdist _ _ ⟨hleft t, Nat.find_spec (hcover t)⟩

private theorem sequence_between {X : Type*} [MetricSpace X] (f : ℕ → X) (z : X)
    {r : ℝ} {l u : ℕ} (hlu : l ≤ u)
    (hs : ∀ j, dist (f (j + 1)) (f j) < r / 2)
    (ha : ∀ j, l ≤ j → j ≤ u → ¬ (r / 2 ≤ dist (f j) z ∧ dist (f j) z ≤ r)) :
    dist (f l) z < r / 2 ↔ dist (f u) z < r / 2 := by
  have hstep (j : ℕ) (hlj : l ≤ j) (hju : j + 1 ≤ u) :
      dist (f j) z < r / 2 ↔ dist (f (j + 1)) z < r / 2 := by
    have h₁ := dist_triangle (f (j + 1)) (f j) z
    have h₂ := dist_triangle (f j) (f (j + 1)) z
    rw [dist_comm (f j) (f (j + 1))] at h₂
    have hsmall := hs j
    constructor
    · intro h
      by_contra hn
      exact ha (j + 1) (by omega) hju ⟨not_lt.mp hn, by linarith⟩
    · intro h
      by_contra hn
      exact ha j hlj (by omega) ⟨not_lt.mp hn, by linarith⟩
  have hind (j : ℕ) (hjl : l ≤ j) :
      j ≤ u → (dist (f l) z < r / 2 ↔ dist (f j) z < r / 2) := by
    induction j, hjl using Nat.le_induction with
    | base => exact fun _ => Iff.rfl
    | succ j hj ih =>
      intro hju
      exact (ih (by omega)).trans (hstep j hj hju)
  exact hind u hlu le_rfl

/-- A path into the base of a continuous open map with finite fibers lifts
from a prescribed starting point when the domain is compact. -/
private theorem lift_path {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] {p : X → Y} (hp : Continuous p) (ho : IsOpenMap p)
    (hf : ∀ y, (p ⁻¹' {y}).Finite) (x₀ : X) {y : Y} (c : Path (p x₀) y) :
    ∃ γ : C(I, X), γ 0 = x₀ ∧ ∀ t, p (γ t) = c t := by
  classical
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let u := Filter.hyperfilter ℕ
  have hu : (u : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hsmall (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in (u : Filter ℕ), ε n < δ :=
    (hεlim.mono_left hu).eventually (gt_mem_nhds hδ)
  choose δ hδ hlift using fun n => uniform_lifting_radius hp ho (hε n)
  choose η hη hclose using fun n =>
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous c.continuous)
      (δ n) (hδ n)
  let width (n : ℕ) := min (ε n) (η n / 2)
  have hwidth (n : ℕ) : 0 < width n := lt_min (hε n) (half_pos (hη n))
  choose g idx hg0 hi0 hg hgstep hgidx using fun n => exists_grid (width n) (hwidth n)
  have hnext (n j : ℕ) {x : X} (hx : p x = c (g n j)) :
      ∃ z, p z = c (g n (j + 1)) ∧ dist z x < ε n := by
    apply hlift n
    rw [hx]
    exact hclose n ((hgstep n j).trans_lt
      ((min_le_right _ _).trans_lt (half_lt_self (hη n))))
  -- Follow the prescribed path on a fine grid using the uniform lifting radius.
  let walk (n : ℕ) : (j : ℕ) → {x : X // p x = c (g n j)} :=
    Nat.rec ⟨x₀, by rw [hg0]; exact c.source.symm⟩
      (fun j prev => ⟨(hnext n j prev.2).choose, (hnext n j prev.2).choose_spec.1⟩)
  let a (n j : ℕ) : X := (walk n j).1
  have hstep (n j : ℕ) : dist (a n (j + 1)) (a n j) < ε n :=
    (hnext n j (walk n j).2).choose_spec.2
  have hproj (n j : ℕ) : p (a n j) = c (g n j) := (walk n j).2
  let b (n : ℕ) (t : I) := a n (idx n t)
  let v : I → X := (u.map b).lim
  have hv : Tendsto b (u : Filter ℕ) (𝓝 v) := (u.map b).le_nhds_lim
  have hv' (t : I) : Tendsto (fun n => b n t) (u : Filter ℕ) (𝓝 (v t)) :=
    ((continuous_apply t).tendsto v).comp hv
  have hpv (t : I) : p (v t) = c t := by
    apply tendsto_nhds_unique ((hp.tendsto (v t)).comp (hv' t))
    have ht : Tendsto (fun n => g n (idx n t)) (u : Filter ℕ) (𝓝 t) := by
      refine Metric.tendsto_nhds.mpr fun tol htol => (hsmall tol htol).mono fun n hn => ?_
      exact (hgidx n t).trans_lt ((min_le_left _ _).trans_lt hn)
    simpa only [Function.comp_def, b, hproj] using (c.continuous.tendsto t).comp ht
  have hv0 : v 0 = x₀ := by
    apply tendsto_nhds_unique (hv' 0)
    have hb0 : ∀ n, b n 0 = x₀ := by
      intro n
      change (walk n (idx n 0)).1 = x₀
      rw [hi0]
      rfl
    simpa only [hb0] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => x₀) u (𝓝 x₀))
  have hvcont : Continuous v := by
    rw [continuous_iff_continuousAt]
    intro t
    refine Metric.continuousAt_iff.mpr fun tol htol => ?_
    -- A small annulus around the limiting point misses its finite fiber.
    let F := p ⁻¹' {c t} \ {v t}
    have hFc : IsClosed F := ((hf (c t)).sdiff).isClosed
    have hx : v t ∈ Fᶜ := by simp [F]
    obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hFc.isOpen_compl (v t) hx
    let R := min (r / 2) tol
    have hR : 0 < R := lt_min (half_pos hr) htol
    let A : Set X := Metric.closedBall (v t) R \ Metric.ball (v t) (R / 2)
    have hA : IsCompact A := (Metric.isClosed_closedBall.sdiff Metric.isOpen_ball).isCompact
    have htA : c t ∉ p '' A := by
      rintro ⟨z, hz, hzproj⟩
      have hzdist := Metric.mem_closedBall.mp hz.1
      have hzball : z ∈ Metric.ball (v t) r :=
        Metric.mem_ball.mpr (hzdist.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr)))
      have hznot := hrsub hzball
      have hzne : z ≠ v t := by
        intro h
        exact hz.2 (h ▸ Metric.mem_ball_self (half_pos hR))
      apply hznot
      exact ⟨by simpa only [mem_preimage, mem_singleton_iff] using hzproj, hzne⟩
    obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.mp (hA.image hp).isClosed.isOpen_compl (c t) htA
    obtain ⟨d, hd, hdc⟩ := Metric.continuousAt_iff.mp (c.continuous.continuousAt (x := t)) ρ hρ
    refine ⟨d / 2, half_pos hd, fun s hs => ?_⟩
    have hinit : ∀ᶠ n in (u : Filter ℕ), dist (b n t) (v t) < R / 2 :=
      Metric.tendsto_nhds.mp (hv' t) _ (half_pos hR)
    have hbound : ∀ᶠ n in (u : Filter ℕ), b n s ∈ Metric.closedBall (v t) (R / 2) := by
      filter_upwards [hinit, hsmall (R / 2) (half_pos hR), hsmall (d / 2) (half_pos hd)]
        with n hn hns hnd
      let l := min (idx n t) (idx n s)
      let k := max (idx n t) (idx n s)
      have htime₁ : dist (g n (idx n t)) t < d :=
        (hgidx n t).trans_lt ((min_le_left _ _).trans_lt (hnd.trans (half_lt_self hd)))
      have htime₂ : dist (g n (idx n s)) t < d := by
        have := dist_triangle (g n (idx n s)) s t
        have := (hgidx n s).trans (min_le_left (ε n) (η n / 2))
        linarith
      have hav (j : ℕ) (hj₁ : l ≤ j) (hj₂ : j ≤ k) :
          ¬ (R / 2 ≤ dist (a n j) (v t) ∧ dist (a n j) (v t) ≤ R) := by
        intro hj
        have htj : dist (g n j) t < d := by
          change |(g n j : ℝ) - (t : ℝ)| < d
          change |(g n (idx n t) : ℝ) - (t : ℝ)| < d at htime₁
          change |(g n (idx n s) : ℝ) - (t : ℝ)| < d at htime₂
          have hlow : (g n l : ℝ) ≤ (g n j : ℝ) := hg n hj₁
          have hhigh : (g n j : ℝ) ≤ (g n k : ℝ) := hg n hj₂
          rcases le_total (idx n t) (idx n s) with h | h
          · simp only [l, k, min_eq_left h, max_eq_right h] at hlow hhigh
            exact abs_lt.mpr ⟨lt_of_lt_of_le (abs_lt.mp htime₁).1 (sub_le_sub_right hlow _),
              lt_of_le_of_lt (sub_le_sub_right hhigh _) (abs_lt.mp htime₂).2⟩
          · simp only [l, k, min_eq_right h, max_eq_left h] at hlow hhigh
            exact abs_lt.mpr ⟨lt_of_lt_of_le (abs_lt.mp htime₂).1 (sub_le_sub_right hlow _),
              lt_of_le_of_lt (sub_le_sub_right hhigh _) (abs_lt.mp htime₁).2⟩
        have hm : p (a n j) ∈ Metric.ball (c t) ρ := by
          rw [hproj]
          exact Metric.mem_ball.mpr (hdc htj)
        exact hρsub hm ⟨a n j, ⟨hj.2, not_lt.mpr hj.1⟩, rfl⟩
      -- The steps cannot cross the annulus without meeting it.
      have hequiv := sequence_between (a n) (v t) (r := R) (l := l) (u := k)
        (le_trans (min_le_left _ _) (le_max_left _ _)) (fun j => (hstep n j).trans hns) hav
      apply Metric.mem_closedBall.mpr
      change dist (a n (idx n s)) (v t) ≤ R / 2
      rcases le_total (idx n t) (idx n s) with h | h
      · simp only [l, k, min_eq_left h, max_eq_right h] at hequiv
        exact (hequiv.mp hn).le
      · simp only [l, k, min_eq_right h, max_eq_left h] at hequiv
        exact (hequiv.mpr hn).le
    have hvs := Metric.mem_closedBall.mp (Metric.isClosed_closedBall.mem_of_tendsto (hv' s) hbound)
    exact hvs.trans_lt ((half_lt_self hR).trans_le (min_le_right _ _))
  exact ⟨⟨v, hvcont⟩, hv0, hpv⟩

private def timePath {s : I} {η : ℝ} (x y : Metric.closedBall s η) : Path x y where
  toFun t := ⟨Set.Icc.convexComb x.1 y.1 t, by
    have hx : ((x.1 : I) : ℝ) ∈ Metric.closedBall (s : ℝ) η := x.2
    have hy : ((y.1 : I) : ℝ) ∈ Metric.closedBall (s : ℝ) η := y.2
    have h := (convex_closedBall (s : ℝ) η) hx hy
      (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel (1 : ℝ) (t : ℝ))
    change ((Set.Icc.convexComb x.1 y.1 t : I) : ℝ) ∈ Metric.closedBall (s : ℝ) η
    simpa only [Set.Icc.coe_convexComb, smul_eq_mul] using h⟩
  continuous_toFun := (Set.Icc.continuous_convexComb _ _).subtype_mk _
  source' := Subtype.ext (Set.Icc.convexComb_zero _ _)
  target' := Subtype.ext (Set.Icc.convexComb_one _ _)

private theorem zero_set_locallyPathConnected {W E : Type*}
    [MetricSpace W] [LocallyCompactSpace W] [TopologicalSpace E] [T1Space E] [Zero E]
    (P : C(I × W, E))
    (hf : ∀ t, ({z : W | P (t, z) = 0} : Set W).Finite)
    (hpers : ∀ (s : I) (z : W), P (s, z) = 0 →
      ∀ ε > 0, ∃ δ > 0, ∀ t : I, dist t s < δ →
        ∃ w : W, P (t, w) = 0 ∧ dist w z < ε) :
    LocallyPathConnectedSpace {p : I × W // P p = 0} := by
  classical
  let Z : Set (I × W) := {p | P p = 0}
  let π (x : Z) : I := x.1.1
  let sp (x : Z) : W := x.1.2
  have hπ : Continuous π := continuous_fst.comp continuous_subtype_val
  have hsp : Continuous sp := continuous_snd.comp continuous_subtype_val
  have hZ : IsClosed Z := isClosed_singleton.preimage P.continuous
  have hπo : IsOpenMap π := by
    intro V hV
    apply Metric.isOpen_iff.mpr
    rintro _ ⟨a, haV, rfl⟩
    obtain ⟨ε, hε, hVsub⟩ := Metric.isOpen_iff.mp hV a haV
    obtain ⟨δ, hδ, hδlift⟩ := hpers (π a) (sp a) a.2 ε hε
    refine ⟨min δ ε, lt_min hδ hε, fun t ht => ?_⟩
    have ht' := lt_min_iff.mp (Metric.mem_ball.mp ht)
    obtain ⟨w, hw, hwa⟩ := hδlift t ht'.1
    refine ⟨⟨(t, w), hw⟩, hVsub ?_, rfl⟩
    exact Metric.mem_ball.mpr (max_lt ht'.2 hwa)
  constructor
  intro a
  rw [Filter.hasBasis_self]
  intro U hU
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨R₀, hR₀, hcompact⟩ := Metric.exists_isCompact_closedBall (sp a)
  let other : Set W := {z | P (π a, z) = 0} \ {sp a}
  have hother : IsClosed other := ((hf (π a)).sdiff).isClosed
  have haother : sp a ∈ otherᶜ := by simp [other]
  obtain ⟨d, hd, hdsub⟩ := Metric.isOpen_iff.mp hother.isOpen_compl _ haother
  let R : ℝ := min (ε / 2) (min R₀ (d / 2))
  have hR : 0 < R := lt_min (half_pos hε) (lt_min hR₀ (half_pos hd))
  have hRε : R < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hRd : R < d := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hd)
  let B := Metric.closedBall (sp a) R
  have hB : IsCompact B := hcompact.of_isClosed_subset Metric.isClosed_closedBall
    (Metric.closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_left _ _)))
  let K₀ := sp ⁻¹' B
  have hK₀ : IsCompact K₀ := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    have heq : Subtype.val '' K₀ = (univ ×ˢ B) ∩ Z := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨mem_univ _, hy⟩, y.2⟩
      · rintro ⟨⟨-, hx⟩, hz⟩
        exact ⟨⟨x, hz⟩, hx, rfl⟩
    rw [heq]
    exact (isCompact_univ.prod hB).inter_right hZ
  have huniq (x : Z) (hxb : x ∈ K₀) (hxt : π x = π a) : x = a := by
    have hxball : sp x ∈ Metric.ball (sp a) d :=
      Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hxb).trans_lt hRd)
    have hxnot := hdsub hxball
    have hxs : sp x = sp a := by
      by_contra hne
      apply hxnot
      exact ⟨show P (π a, sp x) = 0 from hxt ▸ x.2, hne⟩
    exact Subtype.ext (Prod.ext hxt hxs)
  -- Shrink the time interval so that no zero meets the spatial boundary.
  let boundary := K₀ ∩ {x : Z | dist (sp x) (sp a) = R}
  have hbd : IsCompact boundary := hK₀.inter_right
    (isClosed_eq (hsp.dist continuous_const) continuous_const)
  have haπ : π a ∉ π '' boundary := by
    rintro ⟨x, hx, ht⟩
    have hdist := hx.2
    rw [huniq x hx.1 ht] at hdist
    exact (ne_of_lt hR) (by simpa using hdist)
  obtain ⟨aTime, haTime, haTimeSub⟩ :=
    Metric.isOpen_iff.mp (hbd.image hπ).isClosed.isOpen_compl _ haπ
  let η := min (ε / 2) (aTime / 2)
  have hη : 0 < η := lt_min (half_pos hε) (half_pos haTime)
  have hηε : η < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hηTime : η < aTime := (min_le_right _ _).trans_lt (half_lt_self haTime)
  let J := Metric.closedBall (π a) η
  let K := K₀ ∩ π ⁻¹' J
  have : CompactSpace K := isCompact_iff_compactSpace.mp
    (hK₀.inter_right (Metric.isClosed_closedBall.preimage hπ))
  have haK : a ∈ K :=
    ⟨Metric.mem_closedBall_self hR.le, Metric.mem_closedBall_self hη.le⟩
  have hKstrict (x : K) : sp x.1 ∈ Metric.ball (sp a) R := by
    have hle := Metric.mem_closedBall.mp x.2.1
    apply Metric.mem_ball.mpr
    refine lt_of_le_of_ne hle fun heq => ?_
    have hxJ : π x.1 ∈ Metric.ball (π a) aTime :=
      Metric.mem_ball.mpr ((Metric.mem_closedBall.mp x.2.2).trans_lt hηTime)
    exact haTimeSub hxJ ⟨x.1, ⟨x.2.1, heq⟩, rfl⟩
  let q (x : K) : J := ⟨π x.1, x.2.2⟩
  have hq : Continuous q := (hπ.comp continuous_subtype_val).subtype_mk _
  have hqo : IsOpenMap q := by
    intro V hV
    obtain ⟨V₀, hV₀, rfl⟩ := (isOpen_induced_iff (f := (Subtype.val : K → Z))).mp hV
    have heq : q '' (Subtype.val ⁻¹' V₀) =
        Subtype.val ⁻¹' (π '' (V₀ ∩ sp ⁻¹' Metric.ball (sp a) R)) := by
      ext t
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.1, ⟨hx, hKstrict x⟩, rfl⟩
      · rintro ⟨x, ⟨hxV, hxB⟩, hxt⟩
        have hxJ : π x ∈ J := hxt ▸ t.2
        let xK : K := ⟨x, Metric.ball_subset_closedBall hxB, hxJ⟩
        exact ⟨xK, hxV, Subtype.ext hxt⟩
    rw [heq]
    exact (hπo _ (hV₀.inter (Metric.isOpen_ball.preimage hsp))).preimage continuous_subtype_val
  have hqf (t : J) : (q ⁻¹' {t}).Finite := by
    refine Set.Finite.of_injOn (f := fun x : K => sp x.1)
      (t := {z : W | P (t.1, z) = 0}) ?_ ?_ (hf t.1)
    · intro x hx
      have hxt : π x.1 = t.1 := congrArg Subtype.val (mem_singleton_iff.mp hx)
      exact hxt ▸ x.1.2
    · intro x hx y hy hxy
      have hxyq : q x = q y := (mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm
      exact Subtype.ext (Subtype.ext (Prod.ext (congrArg Subtype.val hxyq) hxy))
  have hpath : IsPathConnected K := by
    refine ⟨a, haK, fun b hb => JoinedIn.symm ?_⟩
    let bK : K := ⟨b, hb⟩
    let aK : K := ⟨a, haK⟩
    let c : Path (q bK) (q aK) := timePath (q bK) (q aK)
    obtain ⟨γ, hγ₀, hγ⟩ := lift_path hq hqo hqf bK c
    have hγ₁ : (γ 1).1 = a :=
      huniq _ (γ 1).2.1 (congrArg Subtype.val ((hγ 1).trans c.target))
    refine ⟨⟨⟨fun t => (γ t).1, continuous_subtype_val.comp γ.continuous⟩, ?_, hγ₁⟩,
      fun t => (γ t).2⟩
    exact congrArg Subtype.val hγ₀
  refine ⟨K, ?_, hpath, ?_⟩
  · apply mem_of_superset (Metric.ball_mem_nhds a (lt_min hη hR))
    intro x hx
    have hdist : max (dist (π x) (π a)) (dist (sp x) (sp a)) < min η R :=
      Metric.mem_ball.mp hx
    exact ⟨(le_max_right _ _).trans ((lt_min_iff.mp hdist).2.le),
      (le_max_left _ _).trans ((lt_min_iff.mp hdist).1.le)⟩
  · intro x hx
    apply hεsub
    exact Metric.mem_ball.mpr (max_lt
      ((Metric.mem_closedBall.mp hx.2).trans_lt hηε)
      ((Metric.mem_closedBall.mp hx.1).trans_lt hRε))

end OMA.P_mo_345988

theorem OMA.solution : type_of% @OMA.S_mo_345988.main := by
  intro n r _ P _ hf hpers
  have : LocallyCompactSpace (OMA.S_mo_345988.Ball n r) :=
    Metric.isOpen_ball.locallyCompactSpace
  exact OMA.P_mo_345988.zero_set_locallyPathConnected P (fun t => (hf t).1) hpers
