import OMAStatements.S_mo_290399

open OMA.S_mo_290399
open scoped Topology

section Ext

variable {p : ℕ} [Fact p.Prime] {V : Type v} [AddCommGroup V] [Module ℚ_[p] V]

private lemma ext_step (q : Seminorm ℚ_[p] V)
    (hq : ∀ x y, q (x + y) ≤ max (q x) (q y))
    (f : V →ₗ.[ℚ_[p]] ℚ_[p]) (hf : ∀ x : f.domain, ‖f x‖ ≤ q x)
    (y : V) :
    ∃ c : ℚ_[p], ∀ x : f.domain, ‖f x + c‖ ≤ q ((x : V) + y) := by
  classical
  let t : f.domain → Set ℚ_[p] := fun x => Metric.closedBall (-(f x)) (q ((x : V) + y))
  have hne : (Metric.closedBall (-(f 0)) (q (((0 : f.domain) : V) + y)) ∩ ⋂ x, t x).Nonempty := by
    apply IsCompact.inter_iInter_nonempty (isCompact_closedBall _ _) t
    · intro x
      exact Metric.isClosed_closedBall
    · intro u
      obtain ⟨x0, hx0, hmin⟩ := Finset.exists_min_image (insert (0 : f.domain) u)
        (fun x => q ((x : V) + y)) ⟨0, Finset.mem_insert_self _ _⟩
      have key : ∀ x : f.domain, q ((x0 : V) + y) ≤ q ((x : V) + y) →
          -(f x0) ∈ t x := by
        intro x hle
        simp only [t, Metric.mem_closedBall, dist_eq_norm]
        have h1 : -(f x0) - -(f x) = -(f (x0 - x)) := by
          rw [LinearPMap.map_sub]; ring
        rw [h1, norm_neg]
        refine (hf _).trans ?_
        have h2 : (((x0 - x : f.domain)) : V) = ((x0 : V) + y) + -((x : V) + y) := by
          rw [AddSubgroupClass.coe_sub]; abel
        rw [h2]
        refine (hq _ _).trans ?_
        rw [map_neg_eq_map]
        exact max_le hle le_rfl
      refine ⟨-(f x0), ?_, ?_⟩
      · exact key 0 (hmin 0 (Finset.mem_insert_self _ _))
      · simp only [Set.mem_iInter]
        intro x hx
        exact key x (hmin x (Finset.mem_insert_of_mem hx))
  obtain ⟨c, -, hc⟩ := hne
  refine ⟨c, fun x => ?_⟩
  have := Set.mem_iInter.1 hc x
  simp only [t, Metric.mem_closedBall, dist_eq_norm] at this
  rwa [sub_neg_eq_add, add_comm] at this


private lemma ext_exists (q : Seminorm ℚ_[p] V)
    (hq : ∀ x y, q (x + y) ≤ max (q x) (q y))
    (f0 : V →ₗ.[ℚ_[p]] ℚ_[p]) (hf0 : ∀ x : f0.domain, ‖f0 x‖ ≤ q x) :
    ∃ g : V →ₗ[ℚ_[p]] ℚ_[p], (∀ x : f0.domain, g x = f0 x) ∧ ∀ y, ‖g y‖ ≤ q y := by
  set S : Set (V →ₗ.[ℚ_[p]] ℚ_[p]) := {g | ∀ x : g.domain, ‖g x‖ ≤ q x} with hS
  have hSc : ∀ c, c ⊆ S → IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hcs c_chain y hy
    have cne : c.Nonempty := ⟨y, hy⟩
    have hcd : DirectedOn (· ≤ ·) c := c_chain.directedOn
    refine ⟨LinearPMap.sSup c hcd, ?_, fun _ ↦ LinearPMap.le_sSup hcd⟩
    rintro ⟨x, hx⟩
    have hdir : DirectedOn (· ≤ ·) (LinearPMap.domain '' c) :=
      directedOn_image.2 (hcd.mono LinearPMap.domain_mono.monotone)
    rcases (Submodule.mem_sSup_of_directed (cne.image _) hdir).1 hx with ⟨_, ⟨f, hfc, rfl⟩, hfx⟩
    have : f ≤ LinearPMap.sSup c hcd := LinearPMap.le_sSup hcd hfc
    have h5 := hcs hfc ⟨x, hfx⟩
    have h6 : LinearPMap.sSup c hcd ⟨x, hx⟩ = f ⟨x, hfx⟩ := (this.2 rfl).symm
    rw [h6]
    exact h5
  obtain ⟨m, hm0, hmS, hmax⟩ := zorn_le_nonempty₀ S hSc f0 hf0
  have htop : m.domain = ⊤ := by
    by_contra hne
    obtain ⟨y, -, hy⟩ : ∃ y ∈ (⊤ : Submodule ℚ_[p] V), y ∉ m.domain :=
      SetLike.exists_of_lt (lt_top_iff_ne_top.2 hne)
    obtain ⟨c, hc⟩ := ext_step q hq m hmS y
    have hrS : m.supSpanSingleton y c hy ∈ S := by
      rintro ⟨z, hz⟩
      rw [LinearPMap.domain_supSpanSingleton] at hz
      obtain ⟨x, hx, y', hy', rfl⟩ := Submodule.mem_sup.1 hz
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy'
      rw [LinearPMap.supSpanSingleton_apply_mk _ _ _ _ _ hx]
      simp only [RingHom.id_apply, smul_eq_mul]
      by_cases ha : a = 0
      · subst ha
        simpa using hmS ⟨x, hx⟩
      · have h7 := hc (a⁻¹ • ⟨x, hx⟩)
        have h8 : m (a⁻¹ • ⟨x, hx⟩) = a⁻¹ * m ⟨x, hx⟩ := by
          rw [LinearPMap.map_smul, smul_eq_mul]
        have h9 : (((a⁻¹ • ⟨x, hx⟩ : m.domain)) : V) = a⁻¹ • x := rfl
        rw [h8, h9] at h7
        have h10 : m ⟨x, hx⟩ + a * c = a * (a⁻¹ * m ⟨x, hx⟩ + c) := by
          field_simp
        have h11 : x + a • y = a • (a⁻¹ • x + y) := by
          rw [smul_add, smul_smul, mul_inv_cancel₀ ha, one_smul]
        rw [h10, norm_mul, h11]
        have : q (a • (a⁻¹ • x + y)) = ‖a‖ * q (a⁻¹ • x + y) := map_smul_eq_mul q a _
        rw [this]
        exact mul_le_mul_of_nonneg_left h7 (norm_nonneg _)
    have hle : m ≤ m.supSpanSingleton y c hy := m.left_le_sup _ _
    have h12 := hmax hrS hle
    have h13 : y ∈ m.domain := h12.1 (by
      rw [LinearPMap.domain_supSpanSingleton]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self y))
    exact hy h13
  have hmem : ∀ v : V, v ∈ m.domain := fun v => htop ▸ Submodule.mem_top
  refine ⟨m.toFun.comp (LinearMap.id.codRestrict m.domain hmem), ?_, ?_⟩
  · intro x
    have := hm0.2 (x := x) (y := ⟨x.1, hm0.1 x.2⟩) rfl
    exact this.symm
  · intro y
    exact hmS ⟨y, hmem y⟩

private lemma dominated_extension
    (q : Seminorm ℚ_[p] V)
    (hq : ∀ x y, q (x + y) ≤ max (q x) (q y))
    (W : Submodule ℚ_[p] V) (x : V) (r : ℝ) (hr : 0 < r)
    (h : ∀ w ∈ W, r ≤ q (x - w)) :
    ∃ f : V →ₗ[ℚ_[p]] ℚ_[p], (∀ w ∈ W, f w = 0) ∧ f x ≠ 0 ∧
      ∀ y, ‖f y‖ ≤ q y := by
  have hxW : x ∉ W := by
    intro hx
    have := h x hx
    simp at this
    linarith
  obtain ⟨l, hl0, hlr⟩ := NormedField.exists_norm_lt ℚ_[p] hr
  let f1 : V →ₗ.[ℚ_[p]] ℚ_[p] := ((0 : V →ₗ[ℚ_[p]] ℚ_[p]).toPMap W).supSpanSingleton x l hxW
  have hb : ∀ z : f1.domain, ‖f1 z‖ ≤ q z := by
    rintro ⟨z, hz⟩
    have hz2 : z ∈ ((0 : V →ₗ[ℚ_[p]] ℚ_[p]).toPMap W).domain ⊔ ℚ_[p] ∙ x := hz
    obtain ⟨w, hw, y', hy', rfl⟩ := Submodule.mem_sup.1 hz2
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy'
    have hw' : w ∈ ((0 : V →ₗ[ℚ_[p]] ℚ_[p]).toPMap W).domain := hw
    have e1 := LinearPMap.supSpanSingleton_apply_mk ((0 : V →ₗ[ℚ_[p]] ℚ_[p]).toPMap W) x l hxW w hw' a
    change ‖f1 ⟨w + a • x, _⟩‖ ≤ q (w + a • x)
    rw [e1]
    by_cases ha : a = 0
    · subst ha
      simp
    · have h14 := h (-(a⁻¹ • w)) (W.neg_mem (W.smul_mem _ hw))
      have h15 : x - -(a⁻¹ • w) = a⁻¹ • (w + a • x) := by
        rw [smul_add, smul_smul, inv_mul_cancel₀ ha, one_smul]
        abel
      rw [h15, map_smul_eq_mul, norm_inv] at h14
      have h16 : ‖((0 : V →ₗ[ℚ_[p]] ℚ_[p]).toPMap W) ⟨w, hw'⟩ + (RingHom.id ℚ_[p]) a • l‖ = ‖a‖ * ‖l‖ := by
        simp
      rw [h16]
      have h17 : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
      have h18 : ‖a‖ * r ≤ q (w + a • x) := by
        have := mul_le_mul_of_nonneg_left h14 (norm_nonneg a)
        rwa [← mul_assoc, mul_inv_cancel₀ h17, one_mul] at this
      nlinarith [norm_nonneg a]
  obtain ⟨g, hg1, hg2⟩ := ext_exists q hq f1 hb
  refine ⟨g, fun w hw => ?_, ?_, hg2⟩
  · have := hg1 ⟨w, Submodule.mem_sup_left hw⟩
    rw [this]
    have e2 := LinearPMap.supSpanSingleton_apply_mk ((0 : V →ₗ[ℚ_[p]] ℚ_[p]).toPMap W) x l hxW w hw 0
    simpa using e2
  · have e3 : g x = l := (hg1 ⟨x, Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)⟩).trans
      (LinearPMap.supSpanSingleton_apply_self _ l hxW)
    rw [e3]
    exact norm_pos_iff.1 hl0

end Ext

private lemma finsup_ultra {p : ℕ} [Fact p.Prime] {V : Type v} [AddCommGroup V] [Module ℚ_[p] V]
    {ι : Type v} (q : SeminormFamily ℚ_[p] V ι)
    (hqna : ∀ i x y, q i (x + y) ≤ max (q i x) (q i y)) (s : Finset ι) (x y : V) :
    (s.sup q) (x + y) ≤ max ((s.sup q) x) ((s.sup q) y) := by
  refine Seminorm.finset_sup_apply_le (le_max_of_le_left (apply_nonneg _ _)) fun i hi => ?_
  exact (hqna i x y).trans (max_le_max (Seminorm.le_finset_sup_apply hi) (Seminorm.le_finset_sup_apply hi))

private lemma continuous_of_dominating
    {p : ℕ} [Fact p.Prime] {V : Type v} [AddCommGroup V] [Module ℚ_[p] V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] {ι : Type v}
    {q : SeminormFamily ℚ_[p] V ι} (hq : WithSeminorms q) (s : Finset ι)
    (f : V →ₗ[ℚ_[p]] ℚ_[p]) (hf : ∀ y, ‖f y‖ ≤ (s.sup q) y) :
    Continuous f := by
  apply continuous_of_continuousAt_zero f
  rw [continuousAt_def, map_zero]
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hnhds : {y | (s.sup q) y < ε} ∈ 𝓝 (0 : V) := by
    exact (hq.mem_nhds_iff 0 _).2 ⟨s, ε, hε, fun y hy => by simpa [Seminorm.mem_ball_zero] using hy⟩
  filter_upwards [hnhds] with y hy
  simpa [dist_eq_norm] using lt_of_le_of_lt (hf y) hy

private lemma separating_functional
    {p : ℕ} [Fact p.Prime] {V : Type v} [AddCommGroup V] [Module ℚ_[p] V]
    [TopologicalSpace V] [IsTopologicalAddGroup V]
    (hloc : IsLocallyConvex p V)
    (W : Submodule ℚ_[p] V) (hW : IsClosed (W : Set V))
    {x : V} (hx : x ∉ W) :
    ∃ f : V →L[ℚ_[p]] ℚ_[p], (∀ w ∈ W, f w = 0) ∧ f x ≠ 0 := by
  classical
  obtain ⟨ι, q, hq, hqna⟩ := hloc
  have hmem : (W : Set V)ᶜ ∈ 𝓝 x := hW.isOpen_compl.mem_nhds hx
  obtain ⟨sr, hsr, hball⟩ := hq.hasBasis_ball.mem_iff.1 hmem
  have hsep : ∀ w ∈ W, sr.2 ≤ (sr.1.sup q) (x - w) := by
    intro w hw
    by_contra hlt
    have hw' : w ∈ (sr.1.sup q).ball x sr.2 := by
      rw [Seminorm.mem_ball, ← neg_sub, map_neg_eq_map]
      exact lt_of_not_ge hlt
    exact hball hw' hw
  obtain ⟨f, hfW, hfx, hfq⟩ :=
    dominated_extension (sr.1.sup q)
      (finsup_ultra q hqna sr.1)
      W x sr.2 hsr hsep
  exact ⟨⟨f, continuous_of_dominating hq sr.1 f hfq⟩, hfW, hfx⟩

theorem OMA.solution : type_of% @OMA.S_mo_290399.main := by
  classical
  intro p _ 𝔤 _ _ V _ _ _ _ _ _ _ _ hloc _ hcont hdual W hWclosed hWinvariant
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · right
    by_contra hWtop
    obtain ⟨x, hx⟩ : ∃ x : V, x ∉ W := by
      by_contra h
      push Not at h
      exact hWtop (Submodule.eq_top_iff'.2 h)
    obtain ⟨w, hwW, hw⟩ : ∃ w : V, w ∈ W ∧ w ≠ 0 := by
      by_contra h
      push Not at h
      apply hW
      exact (Submodule.eq_bot_iff W).2 fun y hy => by
        by_contra hy0
        exact hy0 (h y hy)
    let A : Submodule ℚ_[p] (StrongDual ℚ_[p] V) :=
      { carrier := {l | ∀ y ∈ W, l y = 0}
        zero_mem' := by intro y hy; rfl
        add_mem' := by
          intro f g hf hg y hy
          simp [hf y hy, hg y hy]
        smul_mem' := by
          intro c f hf y hy
          simp [hf y hy] }
    have hAclosed : IsClosed (A : Set (StrongDual ℚ_[p] V)) := by
      have hEq : (A : Set (StrongDual ℚ_[p] V)) =
          ⋂ y : W, {l : StrongDual ℚ_[p] V | l y = 0} := by
        ext l
        simp [A]
      rw [hEq]
      exact isClosed_iInter fun y =>
        isClosed_eq (continuous_eval_const (y : V)) continuous_const
    have hAinvariant : ∀ X : 𝔤, ∀ l ∈ A, dualAct p hcont X l ∈ A := by
      intro X l hl
      change ∀ y ∈ W, l y = 0 at hl
      intro y hy
      change -(l ⁅X, y⁆) = 0
      rw [hl _ (hWinvariant X y hy), neg_zero]
    rcases hdual A hAclosed hAinvariant with hA | hA
    · obtain ⟨f, hfW, hfx⟩ := separating_functional hloc W hWclosed hx
      have hfmem : f ∈ A := hfW
      rw [hA] at hfmem
      have hf0 : f = 0 := (Submodule.mem_bot ℚ_[p]).1 hfmem
      exact hfx (by rw [hf0]; rfl)
    · have hAll : ∀ l : StrongDual ℚ_[p] V, l w = 0 := by
        intro l
        have hl : l ∈ A := by rw [hA]; exact Submodule.mem_top
        exact hl w hwW
      have hwbot : w ∉ (⊥ : Submodule ℚ_[p] V) := by simp [hw]
      have hzero : IsClosed ((⊥ : Submodule ℚ_[p] V) : Set V) := by
        simpa using isClosed_singleton (x := (0 : V))
      obtain ⟨l, -, hl⟩ := separating_functional hloc ⊥ hzero hwbot
      exact hl (hAll l)
