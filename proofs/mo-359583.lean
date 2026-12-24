import OMAStatements.S_mo_359583

open OMA.S_mo_359583
open Set Filter MeasureTheory
open scoped Topology

namespace OMA.P_mo_359583

lemma cx : Continuous lineX := by
  unfold lineX
  fun_prop

lemma cy (z : ℝ) : Continuous (lineY z) := by
  unfold lineY
  fun_prop

lemma closedX : IsClosed (range lineX) := by
  have h : range lineX = {p : Space | p.2.1 = 0} ∩ {p : Space | p.2.2 = 0} := by
    ext ⟨x,y,z⟩
    simp only [mem_range, mem_inter_iff, mem_setOf_eq, lineX, Prod.mk.injEq]
    constructor
    · rintro ⟨t, rfl, rfl, rfl⟩
      exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨x,rfl,rfl,rfl⟩
  rw [h]
  exact (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const)

lemma closedY (z : ℝ) : IsClosed (range (lineY z)) := by
  have h : range (lineY z) = {p : Space | p.1 = 0} ∩ {p : Space | p.2.2 = z} := by
    ext ⟨x,y,w⟩
    simp only [mem_range, mem_inter_iff, mem_setOf_eq, lineY, Prod.mk.injEq]
    constructor
    · rintro ⟨t, rfl, rfl, rfl⟩
      exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨y,rfl,rfl,rfl⟩
  rw [h]
  exact (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const)

lemma bump (f : ℝ → Space) (hf : Continuous f) (t ε : ℝ) (he : 0 < ε) :
    0 < ∫ u in (-(|t|+1))..(|t|+1), max 0 (ε - dist (f u) (f t)) := by
  have ht := abs_nonneg t
  apply intervalIntegral.integral_pos (by linarith)
  · exact (continuous_const.max (continuous_const.sub (hf.dist continuous_const))).continuousOn
  · intro u hu
    exact le_max_left _ _
  · refine ⟨t, ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩, ?_⟩
    simpa [max_eq_right he.le] using he

lemma vis (z : ℝ) (p : Space) : visible z p ↔ p ∈ trace z := by
  constructor
  · intro hv
    by_contra hn
    have hc : IsClosed (trace z) := closedX.union (closedY z)
    have hp : p ∉ closure (trace z) := by rwa [hc.closure_eq]
    rw [Metric.mem_closure_iff] at hp
    push_neg at hp
    obtain ⟨ε, he, hdist⟩ := hp
    obtain ⟨R,a,b,ha,hb,hzero,hcur⟩ := hv ε he
    have hx : (fun t => a (lineX t)) = fun _ => 0 := by
      funext t
      exact (hzero _ (by rw [dist_comm]; exact hdist _ (Or.inl ⟨t,rfl⟩))).1
    have hy : (fun t => b (lineY z t)) = fun _ => 0 := by
      funext t
      exact (hzero _ (by rw [dist_comm]; exact hdist _ (Or.inr ⟨t,rfl⟩))).2
    apply hcur
    unfold current
    rw [hx,hy]
    simp
  · rintro (⟨t,rfl⟩ | ⟨t,rfl⟩) ε he
    · refine ⟨|t|+1, fun q => max 0 (ε - dist q (lineX t)), fun _ => 0,
        continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const)),
        continuous_const, ?_, ?_⟩
      · intro q hq
        exact ⟨max_eq_left (by linarith), rfl⟩
      · unfold current
        simpa using (ne_of_gt (bump lineX cx t ε he))
    · refine ⟨|t|+1, fun _ => 0, fun q => max 0 (ε - dist q (lineY z t)),
        continuous_const, continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const)),
        ?_, ?_⟩
      · intro q hq
        exact ⟨rfl, max_eq_left (by linarith)⟩
      · unfold current
        simpa using (ne_of_gt (bump (lineY z) (cy z) t ε he))

lemma cint (R : ℝ) (b : Space → ℝ) (hb : Continuous b) :
    Continuous (fun z => ∫ t in (-R)..R, b (lineY z t)) := by
  have h : Continuous (Function.uncurry (fun z t => b (lineY z t))) := by
    unfold Function.uncurry lineY
    fun_prop
  by_cases hr : -R ≤ R
  · simp_rw [intervalIntegral.integral_of_le hr, ← integral_Icc_eq_integral_Ioc]
    exact continuous_parametric_integral_of_continuous h isCompact_Icc
  · simp_rw [intervalIntegral.integral_of_ge (le_of_not_ge hr), ← integral_Icc_eq_integral_Ioc]
    exact (continuous_parametric_integral_of_continuous h isCompact_Icc).neg

end OMA.P_mo_359583

open OMA.P_mo_359583

theorem OMA.solution : type_of% @OMA.S_mo_359583.main := by
  refine ⟨?_, vis, ?_, ?_⟩
  · intro n
    refine ⟨closedX.union (closedY _), disjoint_left.mpr ?_⟩
    rintro p ⟨t,rfl⟩ ⟨u,hu⟩
    have h := congrArg (fun p : Space => p.2.2) hu
    change height n = 0 at h
    exact (ne_of_gt (by unfold height; positivity)) h
  · intro R a b ha hb
    have hh : Tendsto height atTop (𝓝 0) := by
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have hc : Continuous (fun z => current z R a b) := by
      unfold current
      exact continuous_const.add (cint R b hb)
    exact hc.continuousAt.tendsto.comp hh
  · rintro ⟨tan,ht,hx,hy⟩
    have hcx : Continuous onX := cx.subtype_mk _
    have hcy : Continuous onY := (cy 0).subtype_mk _
    have ex : EqOn (tan ∘ onX) (fun _ => (1 : ℝ)) ({0}ᶜ : Set ℝ) :=
      fun t h => hx t (by simpa using h)
    have ey : EqOn (tan ∘ onY) (fun _ => (0 : ℝ)) ({0}ᶜ : Set ℝ) :=
      fun t h => hy t (by simpa using h)
    have hm : (0 : ℝ) ∈ closure ({0}ᶜ : Set ℝ) := by
      rw [closure_compl_singleton]
      trivial
    have e1 := ex.closure (ht.comp hcx) continuous_const hm
    have e0 := ey.closure (ht.comp hcy) continuous_const hm
    have he : onX 0 = onY 0 := Subtype.ext rfl
    change tan (onX 0) = 1 at e1
    change tan (onY 0) = 0 at e0
    rw [he,e0] at e1
    norm_num at e1
