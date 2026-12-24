import OMAStatements.S_mo_306070

-- Problem: Does there exist a Banach space $E$ with $L(E)$ separable?
-- Upstream: formal-conjectures statements/mo-306070.lean:0 (declaration OMA.S_mo_306070.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

open TopologicalSpace Filter Topology

namespace OMA.Mo306070

/-- The scalar-plus-finite-rank operators: the span of the identity and the rank-one maps. -/
def scalarPlusFiniteRank (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Submodule ℝ (E →L[ℝ] E) :=
  Submodule.span ℝ (insert (ContinuousLinearMap.id ℝ E)
    (Set.range (fun p : StrongDual ℝ E × E => p.1.smulRight p.2)))

/-- Reduction: if `E` and `E*` are separable and every operator is a norm limit of
scalar-plus-finite-rank operators, then `L(E)` is separable. -/
theorem separableSpace_of_dense
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SeparableSpace E] [SeparableSpace (StrongDual ℝ E)]
    (h : ∀ T : E →L[ℝ] E, T ∈ closure (scalarPlusFiniteRank E : Set (E →L[ℝ] E))) :
    SeparableSpace (E →L[ℝ] E) := by
  rw [← isSeparable_univ_iff]
  have hc : Continuous (fun p : StrongDual ℝ E × E => p.1.smulRight p.2) :=
    (ContinuousLinearMap.smulRightL ℝ E E).continuous₂
  have h1 : IsSeparable (Set.range (fun p : StrongDual ℝ E × E => p.1.smulRight p.2)) := by
    rw [← Set.image_univ]
    exact (IsSeparable.of_separableSpace _).image hc
  have h2 : IsSeparable (insert (ContinuousLinearMap.id ℝ E)
      (Set.range (fun p : StrongDual ℝ E × E => p.1.smulRight p.2))) := by
    rw [Set.insert_eq]
    exact (Set.countable_singleton _).isSeparable.union h1
  have h3 : IsSeparable (scalarPlusFiniteRank E : Set (E →L[ℝ] E)) := h2.span
  exact (isSeparable_closure.2 h3).mono (fun T _ => h T)

/-- Uniformly bounded operators converging strongly to the identity converge to it
uniformly on the image of the unit ball under a compact operator. -/
theorem tendsto_comp_of_compact {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : ℕ → E →L[ℝ] E) (C : ℝ) (hC : ∀ n, ‖P n‖ ≤ C)
    (hP : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 x))
    (T : E →L[ℝ] E) (hT : IsCompactOperator T) :
    Tendsto (fun n => (P n).comp T) atTop (𝓝 T) := by
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := ε / (4 * (C + 1)) with hδ
  have hδpos : 0 < δ := by positivity
  have hCδ : (C + 1) * δ = ε / 4 := by rw [hδ]; field_simp
  obtain ⟨K, hK, hTK⟩ := hT.image_closedBall_subset_compact (1 : ℝ)
  obtain ⟨t, htK, htfin, hcov⟩ := finite_cover_balls_of_compact hK hδpos
  have hev : ∀ᶠ n in atTop, ∀ y ∈ t, ‖P n y - y‖ < ε / 4 := by
    rw [Filter.eventually_all_finite htfin]
    intro y _
    have hy := hP y
    rw [Metric.tendsto_atTop] at hy
    obtain ⟨N, hN⟩ := hy (ε / 4) (by positivity)
    exact Filter.eventually_atTop.2 ⟨N, fun n hn => by simpa [dist_eq_norm] using hN n hn⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have key : ‖(P n).comp T - T‖ ≤ ε / 2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro x hx
    have hyK : T x ∈ K := hTK ⟨x, by simp [hx], rfl⟩
    obtain ⟨y, hyt, hy⟩ := Set.mem_iUnion₂.1 (hcov hyK)
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have h1 : ‖P n (T x - y)‖ ≤ C * δ :=
      ((P n).le_opNorm _).trans (mul_le_mul (hC n) hy.le (norm_nonneg _) hC0)
    have h2 : ‖P n y - y‖ < ε / 4 := hN n hn y hyt
    have h3 : ‖y - T x‖ < δ := by rw [norm_sub_rev]; exact hy
    have heq : ((P n).comp T - T) x = P n (T x - y) + (P n y - y) + (y - T x) := by
      simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub]
      abel
    rw [heq]
    calc ‖P n (T x - y) + (P n y - y) + (y - T x)‖
        ≤ ‖P n (T x - y)‖ + ‖P n y - y‖ + ‖y - T x‖ := norm_add₃_le
      _ ≤ C * δ + ε / 4 + δ := by linarith
      _ = ε / 2 := by linarith
  linarith

/-- A finite-rank operator is a finite sum of rank-one operators. -/
theorem mem_span_of_finiteDimensional_range {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : E →L[ℝ] E) (hS : FiniteDimensional ℝ (LinearMap.range (S : E →ₗ[ℝ] E))) :
    S ∈ scalarPlusFiniteRank E := by
  set F := LinearMap.range (S : E →ₗ[ℝ] E)
  let b := Module.finBasis ℝ F
  let S' : E →L[ℝ] F := S.codRestrict F (fun x => LinearMap.mem_range_self (S : E →ₗ[ℝ] E) x)
  let φ : Fin (Module.finrank ℝ F) → StrongDual ℝ E := fun i =>
    (LinearMap.toContinuousLinearMap (b.coord i)).comp S'
  have hsum : S = ∑ i, (φ i).smulRight ((b i : F) : E) := by
    ext x
    have hx := b.sum_repr (S' x)
    have hx' := congrArg (fun v : F => (v : E)) hx
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hx'
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply, φ,
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
    rw [hx']
    rfl
  rw [hsum]
  exact Submodule.sum_mem _ (fun i _ =>
    Submodule.subset_span (Set.mem_insert_of_mem _ ⟨(φ i, (b i : E)), rfl⟩))

/-- Scalar-plus-compact plus a bounded approximating sequence of finite-rank operators
forces every operator into the closure of the scalar-plus-finite-rank operators. -/
theorem mem_closure_of_scalar_plus_compact {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : ℕ → E →L[ℝ] E) (C : ℝ) (hC : ∀ n, ‖P n‖ ≤ C)
    (hfin : ∀ n, FiniteDimensional ℝ (LinearMap.range (P n : E →ₗ[ℝ] E)))
    (hP : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 x))
    (T : E →L[ℝ] E) (c : ℝ) (hT : IsCompactOperator (T - c • ContinuousLinearMap.id ℝ E)) :
    T ∈ closure (scalarPlusFiniteRank E : Set (E →L[ℝ] E)) := by
  set K := T - c • ContinuousLinearMap.id ℝ E
  have hlim : Tendsto (fun n => c • ContinuousLinearMap.id ℝ E + (P n).comp K) atTop
      (𝓝 (c • ContinuousLinearMap.id ℝ E + K)) :=
    tendsto_const_nhds.add (tendsto_comp_of_compact P C hC hP K hT)
  have hTK : c • ContinuousLinearMap.id ℝ E + K = T := by simp [K]
  rw [hTK] at hlim
  refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun n => ?_)
  refine Submodule.add_mem _ (Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_insert _ _))) ?_
  apply mem_span_of_finiteDimensional_range
  have := hfin n
  have hle : LinearMap.range (((P n).comp K : E →L[ℝ] E) : E →ₗ[ℝ] E) ≤ LinearMap.range (P n : E →ₗ[ℝ] E) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨K x, rfl⟩
  exact Submodule.finiteDimensional_of_le hle

/-- A bounded finite-rank approximation of the identity forces `E` to be separable. -/
theorem separableSpace_of_approx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : ℕ → E →L[ℝ] E)
    (hfin : ∀ n, FiniteDimensional ℝ (LinearMap.range (P n : E →ₗ[ℝ] E)))
    (hP : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 x)) :
    SeparableSpace E := by
  rw [← isSeparable_univ_iff]
  have hU : IsSeparable (⋃ n, (LinearMap.range (P n : E →ₗ[ℝ] E) : Set E)) := by
    refine IsSeparable.iUnion fun n => ?_
    have := hfin n
    have : ProperSpace (LinearMap.range (P n : E →ₗ[ℝ] E)) :=
      FiniteDimensional.proper_real _
    exact IsSeparable.of_subtype _
  refine (isSeparable_closure.2 hU).mono fun x _ => ?_
  exact mem_closure_of_tendsto (hP x) (Filter.Eventually.of_forall fun n =>
    Set.mem_iUnion.2 ⟨n, LinearMap.mem_range_self (P n : E →ₗ[ℝ] E) x⟩)

noncomputable section
namespace BD

/-- Each nonzero index reads two older coordinates above a common cut,
and adds the weighted difference to the value at its predecessor. -/
structure Diagram where
  w : ℕ → ℝ
  pos : ∀ j, 0 < w j
  small : ∀ j, w j ≤ 1 / 16
  anti : Antitone w
  t : ℕ → ℕ
  p : ℕ → ℕ
  a : ℕ → ℕ
  b : ℕ → ℕ
  earlier : ∀ k, 0 < k → p k < k ∧ a k < k ∧ b k < k
  label : ∀ k, t k ≤ k
  inheritTag : ∀ k, p k ≠ 0 → t (p k) = t k

namespace Diagram
variable (g : Diagram)

def grow (n : ℕ) (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  if h : k ≤ n then x k
  else
    have hl := g.earlier k (by omega)
    if n ≤ g.p k then grow n x (g.p k)
    else x (g.p k) + g.w (g.t k) *
      ((grow n x (g.a k) - grow (g.p k) x (g.a k)) -
       (grow n x (g.b k) - grow (g.p k) x (g.b k)))
termination_by k
decreasing_by all_goals omega

theorem keep {n k : ℕ} (x : ℕ → ℝ) (h : k ≤ n) : g.grow n x k = x k := by
  rw [grow, dif_pos h]

theorem beyond {n k : ℕ} (x : ℕ → ℝ) (h : n < k) :
    g.grow n x k = if n ≤ g.p k then g.grow n x (g.p k)
    else x (g.p k) + g.w (g.t k) *
      ((g.grow n x (g.a k) - g.grow (g.p k) x (g.a k)) -
       (g.grow n x (g.b k) - g.grow (g.p k) x (g.b k))) := by
  rw [grow, dif_neg (not_le.mpr h)]

theorem grow_bound (x : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (k n : ℕ)
    (hx : ∀ i ≤ n, |x i| ≤ C) : |g.grow n x k| ≤ 2 * C := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    by_cases h : k ≤ n
    · rw [g.keep x h]
      linarith [hx k h]
    obtain ⟨hp,ha,hb⟩ := g.earlier k (by omega)
    rw [g.beyond x (by omega)]
    split
    · exact ih _ hp n hx
    next hpn =>
      have hx' : ∀ i ≤ g.p k, |x i| ≤ C := fun i hi => hx i (by omega)
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_of_pos (g.pos _)]
      have hd : ∀ i, i < k → |g.grow n x i - g.grow (g.p k) x i| ≤ 4*C := by
        intro i hi
        exact (abs_sub _ _).trans (by linarith [ih i hi n hx, ih i hi _ hx'])
      have H := mul_le_mul (g.small (g.t k)) ((abs_sub _ _).trans
        (add_le_add (hd _ ha) (hd _ hb))) (abs_nonneg _) (by norm_num)
      linarith [hx (g.p k) (by omega)]

theorem grow_add (x y : ℕ → ℝ) (k n : ℕ) :
    g.grow n (fun i => x i + y i) k = g.grow n x k + g.grow n y k := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    by_cases h : k ≤ n
    · rw [g.keep _ h, g.keep _ h, g.keep _ h]
    obtain ⟨hp,ha,hb⟩ := g.earlier k (by omega)
    have hk : n < k := by omega
    rw [g.beyond _ hk, g.beyond _ hk, g.beyond _ hk]
    split
    · exact ih _ hp _
    · rw [ih _ ha, ih _ ha, ih _ hb, ih _ hb]
      ring

theorem grow_mul (r : ℝ) (x : ℕ → ℝ) (k n : ℕ) :
    g.grow n (fun i => r * x i) k = r * g.grow n x k := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    by_cases h : k ≤ n
    · rw [g.keep _ h, g.keep _ h]
    obtain ⟨hp,ha,hb⟩ := g.earlier k (by omega)
    have hk : n < k := by omega
    rw [g.beyond _ hk, g.beyond _ hk]
    split
    · exact ih _ hp _
    · rw [ih _ ha, ih _ ha, ih _ hb, ih _ hb]
      ring

theorem grow_grow (x : ℕ → ℝ) (k n m : ℕ) :
    g.grow n (g.grow m x) k = g.grow (min n m) x k := by
  induction k using Nat.strong_induction_on generalizing n m with
  | h k ih =>
    by_cases h : k ≤ n
    · rw [g.keep _ h]
      rcases le_total n m with hnm|hmn
      · rw [min_eq_left hnm, g.keep _ h, g.keep _ (h.trans hnm)]
      · rw [min_eq_right hmn]
    obtain ⟨hp,ha,hb⟩ := g.earlier k (by omega)
    rw [g.beyond _ (show n < k by omega), g.beyond _ (show min n m < k by omega)]
    by_cases hpn : n ≤ g.p k
    · rw [if_pos hpn, if_pos (by omega : min n m ≤ g.p k), ih _ hp]
    rw [if_neg hpn, ih _ ha, ih _ ha, ih _ hb, ih _ hb]
    by_cases hpm : m ≤ g.p k
    · rw [if_pos (by omega : min n m ≤ g.p k), min_eq_right (by omega : m ≤ n),
        min_eq_right hpm]
      simp
    · rw [if_neg (by omega : ¬ min n m ≤ g.p k), min_eq_left (by omega : g.p k ≤ m),
        g.keep _ (show g.p k ≤ m by omega)]

abbrev A := BoundedContinuousFunction ℕ ℝ

theorem coord (x : A) (i : ℕ) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using x.norm_coe_le_norm i

theorem bound {x : A} {C : ℝ} (h : ∀ i, |x i| ≤ C) : ‖x‖ ≤ C :=
  BoundedContinuousFunction.norm_le_of_nonempty.mpr (by simpa only [Real.norm_eq_abs] using h)

def pack (x : ℕ → ℝ) (C : ℝ) (h : ∀ i, |x i| ≤ C) : A :=
  BoundedContinuousFunction.ofNormedAddCommGroup x (continuous_of_discreteTopology) C
    (by simpa only [Real.norm_eq_abs] using h)

def Q (n : ℕ) : A →L[ℝ] A :=
  let L : A →ₗ[ℝ] A :=
    { toFun := fun x => pack (g.grow n x) (2 * ‖x‖)
        (fun i => g.grow_bound x ‖x‖ (norm_nonneg _) i n (fun k _ => coord x k))
      map_add' := fun x y => BoundedContinuousFunction.ext (fun k => g.grow_add x y k n)
      map_smul' := fun r x => BoundedContinuousFunction.ext (fun k => g.grow_mul r x k n) }
  L.mkContinuous 2 fun x =>
    bound (fun k => g.grow_bound x ‖x‖ (norm_nonneg _) k n (fun i _ => coord x i))

theorem q_apply (n : ℕ) (x : A) (k : ℕ) : g.Q n x k = g.grow n x k := rfl

theorem q_pre {n k : ℕ} (x : A) (h : k ≤ n) : g.Q n x k = x k := g.keep _ h

theorem q_est (n : ℕ) (x : A) : ‖g.Q n x‖ ≤ 2 * ‖x‖ :=
  bound (fun k => g.grow_bound x ‖x‖ (norm_nonneg _) k n (fun i _ => coord x i))

theorem q_q (n m : ℕ) (x : A) : g.Q n (g.Q m x) = g.Q (min n m) x :=
  BoundedContinuousFunction.ext (fun k => g.grow_grow x k n m)

def subspace : Submodule ℝ A where
  carrier := {x | Tendsto (fun n => g.Q n x) atTop (𝓝 x)}
  zero_mem' := by change Tendsto (fun n => g.Q n 0) atTop (𝓝 0); simp
  add_mem' := by
    intro x y hx hy
    change Tendsto (fun n => g.Q n x) atTop (𝓝 x) at hx
    change Tendsto (fun n => g.Q n y) atTop (𝓝 y) at hy
    change Tendsto (fun n => g.Q n (x + y)) atTop (𝓝 (x + y))
    simp only [map_add]; exact hx.add hy
  smul_mem' := by
    intro r x hx
    change Tendsto (fun n => g.Q n x) atTop (𝓝 x) at hx
    change Tendsto (fun n => g.Q n (r • x)) atTop (𝓝 (r • x))
    simp only [map_smul]; exact tendsto_const_nhds.smul hx

theorem closed : IsClosed (g.subspace : Set A) := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  change Tendsto (fun n => g.Q n x) atTop (𝓝 x)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx (ε / 4) (by positivity)
  change Tendsto (fun n => g.Q n y) atTop (𝓝 y) at hy
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hy (ε / 4) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hd : dist (g.Q n x) (g.Q n y) ≤ 2 * dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact g.q_est _ _
  linarith [dist_triangle (g.Q n x) (g.Q n y) x, dist_triangle (g.Q n y) y x,
    dist_comm x y, hN n hn]

def X := ↥g.subspace
instance : NormedAddCommGroup g.X := inferInstanceAs (NormedAddCommGroup ↥g.subspace)
instance : NormedSpace ℝ g.X := inferInstanceAs (NormedSpace ℝ ↥g.subspace)
def val (x : g.X) : A := (show ↥g.subspace from x).val
instance completeX : CompleteSpace g.X := g.closed.completeSpace_coe

def cut (n : ℕ) (x : A) : g.X :=
  show ↥g.subspace from ⟨g.Q n x, show Tendsto (fun m => g.Q m (g.Q n x)) atTop (𝓝 (g.Q n x)) from
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop n] with m hm
      rw [g.q_q, min_eq_right hm])⟩

def P (n : ℕ) : g.X →L[ℝ] g.X :=
  ((g.Q n).comp g.subspace.subtypeL).codRestrict g.subspace (fun x => (show ↥g.subspace from g.cut n x).2)

def e (x : g.X) (k : ℕ) : ℝ := g.val x k

theorem eval_est (x : g.X) (k : ℕ) : |g.e x k| ≤ ‖x‖ := coord (g.val x) k

theorem est {x : g.X} {C : ℝ} (h : ∀ k, |g.e x k| ≤ C) : ‖x‖ ≤ C := bound (x := g.val x) h

theorem e_add (x y : g.X) (k : ℕ) : g.e (x + y) k = g.e x k + g.e y k := rfl
theorem e_sub (x y : g.X) (k : ℕ) : g.e (x - y) k = g.e x k - g.e y k := rfl
theorem e_smul (r : ℝ) (x : g.X) (k : ℕ) : g.e (r • x) k = r * g.e x k := rfl
theorem e_zero (k : ℕ) : g.e 0 k = 0 := rfl
theorem pre {n k : ℕ} (x : g.X) (h : k ≤ n) : g.e (g.P n x) k = g.e x k := g.q_pre (g.val x) h
theorem comp (n m : ℕ) (x : g.X) : g.P n (g.P m x) = g.P (min n m) x :=
  @Subtype.ext A (fun a => a ∈ g.subspace) _ _ (g.q_q n m (g.val x))
theorem estP (n : ℕ) (x : g.X) : ‖g.P n x‖ ≤ 2 * ‖x‖ := g.q_est n (g.val x)
theorem conv (x : g.X) : Tendsto (fun n => g.P n x) atTop (𝓝 x) :=
  by
    change Tendsto (fun n => (g.P n x : ↥g.subspace)) atTop (𝓝 (show ↥g.subspace from x))
    exact tendsto_subtype_rng.mpr (show ↥g.subspace from x).property

theorem determined {x : g.X} {n : ℕ} (h : ∀ k ≤ n, g.e x k = 0) : g.P n x = 0 := by
  apply norm_le_zero_iff.mp
  apply g.est
  intro k
  have hc := g.grow_bound (g.val x) 0 le_rfl k n (fun i hi => by
    change |g.e x i| ≤ 0; rw [h i hi, abs_zero])
  rw [mul_zero] at hc
  exact hc

theorem finite (n : ℕ) : FiniteDimensional ℝ (LinearMap.range (g.P n : g.X →ₗ[ℝ] g.X)) := by
  let F := LinearMap.range (g.P n : g.X →ₗ[ℝ] g.X)
  let v : F →ₗ[ℝ] (Fin (n+1) → ℝ) := {
    toFun := fun x i => g.e x.val i
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective v
  apply (injective_iff_map_eq_zero v).mpr
  rintro ⟨x, y, hy⟩ hx
  change g.P n y = x at hy
  apply Subtype.ext
  change x = 0
  rw [← hy]
  exact g.determined (fun k hk => by
    have hh : g.e x k = 0 := congrFun hx ⟨k,by omega⟩
    rw [← hy, g.pre _ hk] at hh
    exact hh)

def R (n : ℕ) : g.X →L[ℝ] g.X := ContinuousLinearMap.id ℝ g.X - g.P n
theorem r_def (n : ℕ) (x : g.X) : g.R n x = x - g.P n x := rfl

theorem r_est (n : ℕ) (x : g.X) : ‖g.R n x‖ ≤ 3 * ‖x‖ :=
  (norm_sub_le x (g.P n x)).trans (by linarith [g.estP n x])

theorem early {k n : ℕ} (x : g.X) (h : k ≤ n) : g.e (g.R n x) k = 0 := by
  rw [g.r_def, g.e_sub, g.pre x h, sub_self]

theorem pr {p q : ℕ} (x : g.X) (h : p ≤ q) : g.P p (g.R q x) = 0 := by
  rw [g.r_def, map_sub, g.comp, min_eq_left h, sub_self]

theorem rp {p q : ℕ} (x : g.X) (h : p ≤ q) : g.R q (g.P p x) = 0 := by
  rw [g.r_def, g.comp, min_eq_right h, sub_self]

theorem rr (p q : ℕ) (x : g.X) : g.R p (g.R q x) = g.R (max p q) x := by
  rw [g.r_def, g.r_def, g.r_def, map_sub, g.comp]
  rcases le_total p q with h | h
  · rw [min_eq_left h, max_eq_right h]; abel
  · rw [min_eq_right h, max_eq_left h]; abel

theorem commute (p q : ℕ) (x : g.X) : g.P q (g.R p x) = g.R p (g.P q x) := by
  rw [g.r_def, map_sub, g.comp, g.r_def, g.comp, min_comm]

theorem off {p q : ℕ} {x : g.X} (h : g.P q x = x) (l : q ≤ p) : g.R p x = 0 := by
  rw [← h]; exact g.rp _ l

theorem base_eval {k q : ℕ} {x : g.X} (hq : g.P q x = x) (hk : q < k) :
    g.e x k = g.e x (g.p k) + g.w (g.t k) *
      (g.e (g.R (g.p k) x) (g.a k) - g.e (g.R (g.p k) x) (g.b k)) := by
  have hv := g.beyond (g.val x) hk
  change g.e (g.P q x) k = if q ≤ g.p k then g.e (g.P q x) (g.p k)
    else g.e x (g.p k) + g.w (g.t k) *
      ((g.e (g.P q x) (g.a k) - g.e (g.P (g.p k) x) (g.a k)) -
       (g.e (g.P q x) (g.b k) - g.e (g.P (g.p k) x) (g.b k))) at hv
  rw [hq] at hv
  split at hv
  next h => rw [g.off hq h, g.e_zero, g.e_zero, sub_self, mul_zero, add_zero]; exact hv
  · exact hv

theorem recur {k u : ℕ} (x : g.X) (h : u < k) :
    g.e (g.R u x) k = g.e (g.R (k-1) x) k + g.e (g.R u x) (g.p k) +
      g.w (g.t k) * (g.e (g.R (max (g.p k) u) x) (g.a k) -
        g.e (g.R (max (g.p k) u) x) (g.b k)) := by
  obtain ⟨hp,ha,hb⟩ := g.earlier k (by omega)
  have hv := g.base_eval (x := g.P (k-1) (g.R u x)) (q := k-1)
    (by rw [g.comp, min_self]) (show k-1 < k by omega)
  rw [g.pre _ (by omega : g.p k ≤ k-1), ← g.commute, g.rr,
    g.pre _ (by omega : g.a k ≤ k-1), g.pre _ (by omega : g.b k ≤ k-1)] at hv
  have he := g.rr (k-1) u x
  rw [max_eq_left (by omega : u ≤ k-1)] at he
  rw [← he, g.r_def (k-1), g.e_sub, hv]
  ring

theorem vanish {n k : ℕ} {x : g.X} (h : g.P n x = 0) (hk : k ≤ n) : g.e x k = 0 := by
  rw [← g.pre x hk, h, g.e_zero]

theorem head {p q : ℕ} {x : g.X} (hx : g.P q x = 0) (h : p ≤ q) : g.P p x = 0 := by
  rw [← min_eq_left h, ← g.comp, hx, map_zero]

theorem stable {p q : ℕ} {x : g.X} (hx : g.P p x = x) (h : p ≤ q) : g.P q x = x := by
  rw [← hx, g.comp, min_eq_right h]

theorem local_est {q : ℕ} {x : g.X} (hx : g.P q x = x) (hz : g.e x 0 = 0)
    (k : ℕ) (h : ∀ i ≤ q, g.t i = g.t k → g.e x i = 0) :
    |g.e x k| ≤ g.w (g.t k) * (6 * ‖x‖) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hw := g.pos (g.t k)
    by_cases hk : k ≤ q
    · rw [h k hk rfl, abs_zero]; positivity
    have hp := (g.earlier k (by omega)).1
    rw [g.base_eval hx (by omega : q < k)]
    by_cases hq : q ≤ g.p k
    · rw [g.off hx hq, g.e_zero, g.e_zero, sub_self, mul_zero, add_zero]
      by_cases z : g.p k = 0
      · rw [z, hz, abs_zero]; positivity
      have ht := g.inheritTag k z
      rw [← ht]
      exact ih _ hp (by rw [ht]; exact h)
    · have he : g.e x (g.p k) = 0 := by
        by_cases z : g.p k = 0
        · rw [z, hz]
        exact h _ (by omega) (g.inheritTag k z)
      rw [he, zero_add, abs_mul, abs_of_pos hw]
      apply mul_le_mul_of_nonneg_left _ hw.le
      apply (abs_sub _ _).trans
      exact (add_le_add (g.eval_est _ _) (g.eval_est _ _)).trans (by
        linarith [g.r_est (g.p k) x])

def Good (p : ℕ) (x : g.X) : Prop :=
  g.P p x = 0 ∧ ‖x‖ ≤ 1/100 ∧ ∀ k, g.t k ≤ p → |g.e x k| ≤ g.w (g.t k)

/-- A count carried along with a finite sequence of successive blocks. -/
structure SumBound (q n : ℕ) (x : g.X) (m : ℕ → ℝ) : Prop where
  supported : g.P q x = x
  mono : Monotone m
  nonneg : ∀ i, 0 ≤ m i
  total : ∀ i, m i ≤ n
  finalCount : ∀ i, q ≤ i → m i = n
  tail : ∀ u, ‖g.R u x‖ ≤ ((n : ℝ) + 1 - m u) / 20
  jump : ∀ k, |g.e (g.R (k-1) x) k| ≤ 1
  light : ∀ u k, u ≤ k →
    |g.e (g.R u x) k| ≤ 1 + g.w (g.t k) * (m k - m u)

def SumOK (q n : ℕ) (x : g.X) : Prop := ∃ m, g.SumBound q n x m

theorem empty (q : ℕ) : g.SumOK q 0 0 := by
  refine ⟨fun _ => 0, ?_⟩
  constructor <;> simp [Monotone, g.e_zero]

theorem append {q r n : ℕ} {x y : g.X} (h : g.SumOK q n x)
    (hqr : q < r) (hy : g.Good q y) (hr : g.P r y = y) :
    g.SumOK r (n+1) (x+y) := by
  obtain ⟨m,h⟩ := h
  obtain ⟨h0,h1,h2⟩ := hy
  let M := fun i => if i ≤ q then m i else (n : ℝ)+1
  have h3 : ∀ u, ‖g.R u y‖ ≤ 1 / 20 := fun u => by linarith [g.r_est u y]
  have h4 : ∀ u k, |g.e (g.R u y) k| ≤ 1 / 20 :=
    fun u k => (g.eval_est _ _).trans (h3 u)
  refine ⟨M, ?_⟩
  constructor
  · rw [map_add, g.stable h.supported hqr.le, hr]
  · intro i j hij
    dsimp [M]; split <;> split
    · exact h.mono hij
    · linarith [h.total i]
    · omega
    · exact le_rfl
  · intro i; dsimp [M]; split
    · exact h.nonneg _
    · positivity
  · intro i; dsimp [M]; push_cast; split
    · linarith [h.total i]
    · exact le_rfl
  · intro i hi
    dsimp [M]; push_cast
    rw [if_neg (by omega : ¬ i ≤ q)]
  · intro u
    rw [map_add]
    dsimp [M]; push_cast
    split
    · apply (norm_add_le _ _).trans
      linarith [h.tail u, h3 u]
    next hq =>
      rw [g.off h.supported (by omega : q ≤ u), zero_add]
      linarith [h3 u]
  · intro k
    rw [map_add, g.e_add]
    by_cases hk : k ≤ q
    · rw [g.r_def _ y, g.e_sub, g.head h0 (by omega : k-1 ≤ q), g.e_zero,
        g.vanish h0 hk, sub_zero, add_zero]
      exact h.jump _
    · rw [g.off h.supported (by omega : q ≤ k-1), g.e_zero, zero_add]; linarith [h4 (k-1) k]
  · intro u k huk
    rw [map_add, g.e_add]
    have hw := g.pos (g.t k)
    dsimp [M]
    by_cases hk : k ≤ q
    · rw [if_pos hk, if_pos (huk.trans hk), g.r_def _ y, g.e_sub,
        g.head h0 (huk.trans hk), g.e_zero, g.vanish h0 hk, sub_zero, add_zero]
      exact h.light _ _ huk
    rw [if_neg hk]
    by_cases hu : u ≤ q
    · rw [if_pos hu]
      apply (abs_add_le _ _).trans
      by_cases ht : g.t k ≤ q
      · rw [g.r_def _ y, g.e_sub, g.head h0 hu, g.e_zero, sub_zero]
        have hh := h.light u k huk
        rw [h.finalCount k (by omega)] at hh
        linarith [h2 k ht]
      · have he := g.local_est (x := g.R u x) (q := q)
          (by rw [g.commute, h.supported]) (g.early x (Nat.zero_le u)) k
          (fun i hi heq => False.elim (by have := g.label i; omega))
        have H := mul_le_mul_of_nonneg_left (h.tail u) hw.le
        have HH := mul_le_mul_of_nonneg_left (h.total u) hw.le
        linarith [h4 u k]
    · rw [if_neg hu, g.off h.supported (by omega : q ≤ u), g.e_zero, zero_add,
        sub_self, mul_zero, add_zero]
      linarith [h4 u k]

end Diagram

def budget (b : ℕ) : ℕ → ℝ
  | 0 => 10
  | n+1 => 10 + (b : ℝ) * (1 + 2 * budget b n)

theorem budget_ge (b n : ℕ) : 10 ≤ budget b n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [budget]
    have : 0 ≤ budget b n := by linarith
    exact le_add_of_nonneg_right (by positivity)

structure Sizes (w : ℕ → ℝ) where
  N : ℕ → ℕ
  B : ℕ → ℕ
  D : ℕ → ℕ
  npos : ∀ j, 0 < N j
  prev : ∀ i j, i < j → N i ≤ B j
  deep : ∀ j, (1/2 : ℝ) ^ D j ≤ (w j)^2
  large : ∀ j, budget (B j) (D j+1) ≤ (w j)^2 * N j
  fast : ∀ j, w (j+1) * ((N j : ℝ) + 1)^2 ≤ (w j)^2
  tend : Tendsto w atTop (𝓝 0)

def code (j p : ℕ) := 2 * (j + p + 1)

/-- Even labels permit any two samples. Odd labels require a single sample
whose even label identifies the preceding node. -/
structure Rules (g : Diagram) extends Sizes g.w where
  age : ℕ → ℕ
  agepos : ∀ k, k ≠ 0 → 1 ≤ age k
  agele : ∀ k, age k ≤ N (g.t k)
  ageprev : ∀ k, g.p k ≠ 0 → age (g.p k) < age k
  odd : ∀ k, g.t k % 2 = 1 → g.t (g.a k) = code (g.t k) (g.p k) ∧ g.b k = 0
  extend : ∀ j p a b L, (p = 0 ∨ g.t p = j) → age p < N j →
    (j % 2 = 0 ∨ (g.t a = code j p ∧ b = 0)) →
    ∃ k > L, g.t k = j ∧ g.p k = p ∧ g.a k = a ∧ g.b k = b ∧ age k = age p + 1
  root : age 0 = 0

namespace Diagram
variable (g : Diagram)

def Rate (x : g.X) (m : ℕ → ℝ) (B s : ℝ) : Prop :=
  ∀ u k, u ≤ k → |g.e (g.R u x) k| ≤ B + s * (m k - m u)

theorem child {x : g.X} {m : ℕ → ℝ} {B s : ℝ} (hm : Monotone m)
    (hb : 0 ≤ B) (hs : 0 ≤ s) (h : g.Rate x m B s) {k u i : ℕ} (hu : u ≤ k) (hi : i ≤ k) :
    |g.e (g.R u x) i| ≤ B + s * (m k - m u) := by
  rcases le_total u i with l|l
  · exact (h u i l).trans (by gcongr; exact hm hi)
  · rw [g.early x l, abs_zero]
    exact add_nonneg hb (mul_nonneg hs (sub_nonneg.mpr (hm hu)))

/-- Low labels shrink the slope of an affine bound, at the price
of an additive cost per ancestor. -/
theorem improve (d : Rules g) {x : g.X} {m : ℕ → ℝ} {B s : ℝ} {q n : ℕ}
    (h : g.SumBound q n x m) (hb : 0 ≤ B) (hs : 0 ≤ s)
    (hr : g.Rate x m B s) (u k : ℕ) (hu : u ≤ k) :
    |g.e (g.R u x) k| ≤ d.age k * (1 + 2 * B) + (2 * g.w (g.t k) * s) * (m k - m u) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hw := g.pos (g.t k)
    have hd := sub_nonneg.mpr (h.mono hu)
    rcases hu.eq_or_lt with hh | hh
    · rw [g.early x hh.ge, abs_zero]; positivity
    obtain ⟨hp,ha,hc⟩ := g.earlier k (by omega)
    let v := max (g.p k) u
    have hv : v ≤ k := max_le hp.le hh.le
    have hz : 0 ≤ m v - m u := sub_nonneg.mpr (h.mono (le_max_right _ _))
    have h1 := g.child h.mono hb hs hr hv ha.le
    have h2 := g.child h.mono hb hs hr hv hc.le
    have h4 := mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h1 h2)) hw.le
    have h5 : |g.e (g.R u x) (g.p k)| ≤
        ((d.age k : ℝ) - 1) * (1 + 2 * B) + 2 * g.w (g.t k) * s * (m v - m u) := by
      rcases le_or_gt (g.p k) u with l|l
      · rw [g.early _ l, abs_zero]
        have hvv : (1 : ℝ) ≤ d.age k := by exact_mod_cast d.agepos k (by omega)
        exact add_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
      · have hn : g.p k ≠ 0 := by omega
        have hi := ih _ hp l.le
        rw [g.inheritTag k hn] at hi
        have hag : (d.age (g.p k) : ℝ) + 1 ≤ d.age k := by exact_mod_cast Nat.succ_le_of_lt (d.ageprev k hn)
        dsimp [v]; rw [max_eq_left l.le]
        exact hi.trans (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) le_rfl)
    rw [g.recur x hh]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_pos hw]
    apply (add_le_add ((abs_add_le _ _).trans (add_le_add (h.jump k) h5)) h4).trans
    have h6 := mul_le_mul_of_nonneg_right (g.small (g.t k)) hb
    linarith

theorem iterate (d : Rules g) {x : g.X} {m : ℕ → ℝ} {q n j : ℕ} {s : ℝ}
    (h : g.SumBound q n x m) (hs : 0 ≤ s)
    (hi : ∀ u k, u ≤ k → j ≤ g.t k →
      |g.e (g.R u x) k| ≤ 10 + s * (m k - m u)) (i : ℕ) :
    g.Rate x m (budget (d.B j) i) (s + (1/2)^i) := by
  induction i with
  | zero =>
    intro u k hk
    have hd := sub_nonneg.mpr (h.mono hk)
    rw [budget, pow_zero]
    exact (h.light u k hk).trans (by
      have hh := mul_le_mul_of_nonneg_right (g.small (g.t k)) hd
      linarith [mul_nonneg hs hd])
  | succ i ih =>
    intro u k hk
    have hd := sub_nonneg.mpr (h.mono hk)
    rcases le_or_gt j (g.t k) with l | l
    · exact (hi u k hk l).trans (add_le_add (budget_ge _ _)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hd))
    have hb := budget_ge (d.B j) i
    have hg := g.improve d h (by linarith) (by positivity) ih u k hk
    have ha : (d.age k : ℝ) ≤ d.B j := by exact_mod_cast (d.agele k).trans (d.prev _ _ l)
    apply hg.trans
    rw [budget, pow_succ]
    apply add_le_add
    · exact (mul_le_mul_of_nonneg_right ha (by linarith)).trans (le_add_of_nonneg_left (by norm_num))
    · apply mul_le_mul_of_nonneg_right _ hd
      nlinarith [g.small (g.t k), show 0 ≤ (1/2 : ℝ)^i by positivity]

variable {g : Diagram}

theorem weight_sq (g : Diagram) (j : ℕ) : (g.w j)^2 ≤ g.w j := by
  nlinarith [g.pos j, g.small j]

theorem gap (d : Rules g) {i j : ℕ} (h : i < j) :
    g.w j * ((d.N i : ℝ) + 1)^2 ≤ (g.w i)^2 := by
  apply le_trans _ (d.fast i)
  exact mul_le_mul_of_nonneg_right (g.anti (show i+1 ≤ j from h)) (sq_nonneg _)

theorem gap' (d : Rules g) {i j : ℕ} (h : i < j) : g.w j ≤ (g.w i)^2 := by
  have hl : 1 ≤ ((d.N i : ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) (d.N i)]
  exact (le_mul_of_one_le_right (g.pos _).le hl).trans (gap d h)

theorem enough (d : Rules g) (j : ℕ) : 10 ≤ (g.w j)^2 * (d.N j : ℝ) :=
  (budget_ge _ _).trans (d.large j)

theorem many (d : Rules g) (j : ℕ) : 10 ≤ g.w j * (d.N j : ℝ) :=
  (enough d j).trans (mul_le_mul_of_nonneg_right (g.weight_sq _) (by positivity))

theorem avg (d : Rules g) {q j : ℕ} {x : g.X} {m : ℕ → ℝ}
    (h : g.SumBound q (d.N j) x m) :
    g.Rate x m (budget (d.B j) (d.D j)) (g.w j + (1/2)^d.D j) := by
  refine g.iterate d h (g.pos j).le (fun u k hu hk => ?_) _
  exact (h.light u k hu).trans (add_le_add (by norm_num)
    (mul_le_mul_of_nonneg_right (g.anti hk) (sub_nonneg.mpr (h.mono hu))))

theorem budget_mono {b i : ℕ} : budget b i ≤ budget b (i+1) := by
  induction i with
  | zero =>
    exact budget_ge b 1
  | succ i ih =>
    change 10 + (b : ℝ) * (1 + 2 * budget b i) ≤ 10 + (b : ℝ) * (1 + 2 * budget b (i+1))
    gcongr

theorem avg_bound (d : Rules g) {q j : ℕ} {x : g.X}
    (h : g.SumOK q (d.N j) x) (hz : g.P 0 x = 0) :
    ‖x‖ ≤ 3 * g.w j * d.N j := by
  obtain ⟨m,hm⟩ := h
  apply g.est
  intro k
  have hv := avg d hm 0 k (Nat.zero_le k)
  rw [g.r_def, hz, sub_zero] at hv
  have hb := (budget_mono.trans (d.large j)).trans
    (mul_le_mul_of_nonneg_right (g.weight_sq j) (Nat.cast_nonneg _))
  have hd := (d.deep j).trans (g.weight_sq j)
  have H := mul_le_mul (add_le_add le_rfl hd) (show m k - m 0 ≤ d.N j by
    linarith [hm.total k, hm.nonneg 0]) (sub_nonneg.mpr (hm.mono (Nat.zero_le k)))
    (show 0 ≤ g.w j + g.w j by linarith [g.pos j])
  linarith

theorem low_average (d : Rules g) {q j : ℕ} {x : g.X} (h : g.SumOK q (d.N j) x)
    (u k : ℕ) (hk : g.t k < j) :
    |g.e (g.R u x) k| ≤ 5 * g.w (g.t k) * (g.w j * d.N j) := by
  have hw := g.pos j
  have hv := g.pos (g.t k)
  rcases le_total u k with hu | hu
  · obtain ⟨m,hm⟩ := h
    have hb := budget_ge (d.B j) (d.D j)
    have hi := g.improve d hm (by linarith) (by positivity) (avg d hm) u k hu
    have ha : (d.age k : ℝ) ≤ d.B j := by exact_mod_cast (d.agele k).trans (d.prev _ _ hk)
    have hh := mul_le_mul_of_nonneg_right ha (show 0 ≤ 1 + 2*budget (d.B j) (d.D j) by linarith)
    have hl := d.large j
    rw [budget] at hl
    have hl' := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (g.anti hk.le) hw.le) (Nat.cast_nonneg (α := ℝ) (d.N j))
    have hs := (d.deep j).trans (g.weight_sq j)
    have hs' := mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl hs)
      (show 0 ≤ 2*g.w (g.t k) by positivity))
      (show m k - m u ≤ d.N j by linarith [hm.total k, hm.nonneg u])
      (sub_nonneg.mpr (hm.mono hu)) (show 0 ≤ 2*g.w (g.t k)*(g.w j + g.w j) by positivity)
    linarith
  · rw [g.early _ hu, abs_zero]; positivity

theorem high_average (d : Rules g) {q j : ℕ} {x : g.X} (h : g.SumOK q (d.N j) x)
    (u k : ℕ) (hk : j < g.t k) :
    |g.e (g.R u x) k| ≤ 2 * g.w j * (g.w j * d.N j) := by
  rcases le_total u k with hu | hu
  · obtain ⟨m,hm⟩ := h
    have hh := mul_le_mul (gap' d hk)
      (show m k - m u ≤ d.N j by linarith [hm.total k, hm.nonneg u])
      (sub_nonneg.mpr (hm.mono hu)) (sq_nonneg _)
    linarith [hm.light u k hu, enough d j]
  · rw [g.early _ hu, abs_zero]; have := g.pos j; positivity

theorem special_average (d : Rules g) {q j : ℕ} {x : g.X}
    (h : g.SumOK q (d.N j) x) (hz : g.P 0 x = 0)
    (hj : ∀ u k, g.t k = j → |g.e (g.R u x) k| ≤ 10) :
    ‖x‖ ≤ 3 * (g.w j)^2 * d.N j := by
  obtain ⟨m,hm⟩ := h
  have hi : ∀ u k, u ≤ k → j ≤ g.t k →
      |g.e (g.R u x) k| ≤ 10 + (g.w j)^2 * (m k - m u) := by
    intro u k hu hk
    have hd := sub_nonneg.mpr (hm.mono hu)
    rcases hk.eq_or_lt with he | he
    · exact (hj u k he.symm).trans (le_add_of_nonneg_right (by positivity))
    · exact (hm.light u k hu).trans (add_le_add (by norm_num)
        (mul_le_mul_of_nonneg_right (gap' d he) hd))
  apply g.est
  intro k
  have hv := g.iterate d hm (sq_nonneg _) hi (d.D j) 0 k (Nat.zero_le k)
  rw [g.r_def, hz, sub_zero] at hv
  have hb := budget_mono.trans (d.large j)
  have H := mul_le_mul (add_le_add le_rfl (d.deep j)) (show m k - m 0 ≤ d.N j by
    linarith [hm.total k, hm.nonneg 0]) (sub_nonneg.mpr (hm.mono (Nat.zero_le k)))
    (show 0 ≤ (g.w j)^2 + (g.w j)^2 by positivity)
  linarith

theorem shift (g : Diagram) {p q n : ℕ} {x : g.X}
    (h : g.SumOK p n x) (hpq : p ≤ q) : g.SumOK q n x := by
  obtain ⟨m,hm⟩ := h
  exact ⟨m, { hm with
    supported := g.stable hm.supported hpq
    finalCount := fun i hi => hm.finalCount i (hpq.trans hi) }⟩

theorem clean {p : ℕ} {x : g.X} (h : g.Good p x) {u : ℕ} (hu : u ≤ p) :
    g.Good u x :=
  ⟨g.head h.1 hu,h.2.1,fun k hk => h.2.2 k (hk.trans hu)⟩

def Short (g : Diagram) (x : g.X) : Prop := ∃ q, g.P q x = x

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def Quiet (L : g.X →L[ℝ] Y) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ p, ∀ x, g.Good p x → g.Short x → ‖L x‖ ≤ ε

theorem small_label (d : Rules g) (ε : ℝ) (hε : 0 < ε) (r : ℕ) :
    ∃ j, j % 2 = r % 2 ∧ g.w j < ε := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 (d.tend.eventually (gt_mem_nhds hε))
  exact ⟨2*n + r, by omega, hn _ (by omega)⟩

theorem sum_large {f : StrongDual ℝ g.X} {δ : ℝ}
    (h : ∀ p, ∃ x, g.Good p x ∧ g.Short x ∧ δ < ‖f x‖)
    (n : ℕ) : ∃ q x, g.SumOK q n x ∧ g.P 0 x = 0 ∧ n * δ ≤ f x := by
  induction n with
  | zero => exact ⟨0,0,g.empty 0,map_zero _,by simp⟩
  | succ n ih =>
    obtain ⟨p, x, hx, hz, hf⟩ := ih
    obtain ⟨y, ⟨hy,hn,hl⟩, ⟨q,hq⟩, hd⟩ := h p
    let r := max q (p+1)
    have hp : p < r := by unfold r; omega
    have hq' := g.stable hq (le_max_left q (p+1))
    rw [Real.norm_eq_abs, lt_abs] at hd
    rcases hd with hd|hd
    · refine ⟨r, x+y, g.append hx hp ⟨hy,hn,hl⟩ hq', ?_, ?_⟩
      · rw [map_add, hz, g.head hy (Nat.zero_le _), add_zero]
      · rw [map_add]; push_cast; linarith
    · have hny : g.Good p (-y) := by
        refine ⟨by rw [map_neg,hy,neg_zero],by rwa [norm_neg], fun k hk => ?_⟩
        have he : g.e (-y) k = -g.e y k := rfl
        rw [he,abs_neg]; exact hl k hk
      refine ⟨r, x + -y, g.append hx hp hny (by rw [map_neg,hq']), ?_, ?_⟩
      · rw [map_add, hz, g.head hny.1 (Nat.zero_le _), add_zero]
      · rw [map_add, map_neg]; push_cast; linarith

theorem quiet_dual (d : Rules g) (f : StrongDual ℝ g.X) : Quiet f := by
  intro δ hδ
  by_contra hh
  push Not at hh
  obtain ⟨j,_,hj⟩ := small_label d (δ / (3 * ‖f‖ + 1)) (by positivity) 0
  obtain ⟨q,x,h,hz,hf⟩ := sum_large (g := g) (f := f) hh (d.N j)
  have hv := (f.le_opNorm x).trans (mul_le_mul_of_nonneg_left (avg_bound d h hz) (norm_nonneg _))
  rw [Real.norm_eq_abs] at hv
  have hN : 0 < (d.N j : ℝ) := by exact_mod_cast d.npos j
  have hk := mul_lt_mul_of_pos_right ((lt_div_iff₀ (by positivity)).mp hj) hN
  linarith [le_abs_self (f x), mul_pos (g.pos j) hN]

theorem cut_stable (g : Diagram) (q : ℕ) (u : A) : g.P q (g.cut q u) = g.cut q u := by
  apply @Subtype.ext A (fun a => a ∈ g.subspace)
  change g.Q q (g.Q q u) = g.Q q u
  rw [g.q_q,min_self]

theorem cut_pre (g : Diagram) {q k : ℕ} (u : A) (hk : k ≤ q) :
    g.e (g.cut q u) k = u k := g.q_pre u hk

theorem cut_norm (g : Diagram) (q : ℕ) (u : A) : ‖g.cut q u‖ ≤ 2 * ‖u‖ := g.q_est q u

theorem split_block (g : Diagram) (a b : ℕ) {x : g.X} (hx : g.Short x)
    (hz : g.P (max a b) x = 0) (hn : ‖x‖ ≤ 6) :
    ∃ y z, x = y + z ∧ g.Good a ((1/10000 : ℝ) • y) ∧ g.Short ((1/10000 : ℝ) • y) ∧
      g.Good b ((g.w a / 10000) • z) ∧ g.Short ((g.w a / 10000) • z) := by
  obtain ⟨q,hq⟩ := hx
  let u : A := pack (fun i => if a < g.t i then g.e x i else 0) 6
    (by intro i; split; exact (g.eval_est x i).trans hn; norm_num)
  have hu : ‖u‖ ≤ 6 := by
    apply bound
    intro i
    change |if a < g.t i then g.e x i else 0| ≤ 6
    split
    · exact (g.eval_est _ _).trans hn
    · norm_num
  let y := g.cut q u
  let z := x - y
  have hys : g.P q y = y := g.cut_stable _ _
  have hzs : g.P q z = z := by unfold z; rw [map_sub,hq,hys]
  have hyn : ‖y‖ ≤ 12 := (g.cut_norm q u).trans (by linarith)
  have hzn : ‖z‖ ≤ 18 := (norm_sub_le x y).trans (by linarith)
  have hey : ∀ i ≤ q, g.e y i = if a < g.t i then g.e x i else 0 := fun i hi => g.cut_pre u hi
  have hy0 : g.P (max a b) y = 0 := by
    rcases le_total (max a b) q with l|l
    · apply g.determined
      intro i hi
      rw [hey _ (hi.trans l), g.vanish hz hi]; simp
    · have h0 : g.P q y = 0 := by
        apply g.determined
        intro i hi
        rw [hey _ hi, g.vanish hz (hi.trans l)]; simp
      rw [← hys, h0, map_zero]
  have hz0 : g.P (max a b) z = 0 := by unfold z; rw [map_sub,hz,hy0,sub_zero]
  have hw := g.pos a
  have hw' := g.small a
  refine ⟨y,z,by unfold z; abel, ⟨?_,?_,?_⟩,⟨q,by rw [map_smul,hys]⟩,
    ⟨?_,?_,?_⟩,⟨q,by rw [map_smul,hzs]⟩⟩
  · rw [map_smul, g.head hy0 (le_max_left _ _), smul_zero]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/10000)]
    linarith
  · intro k hk
    have h := g.local_est hys (g.vanish hy0 (Nat.zero_le _)) k (by
      intro i hi ht; rw [hey i hi, if_neg (by omega : ¬ a < g.t i)])
    rw [g.e_smul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/10000)]
    nlinarith [g.pos (g.t k)]
  · rw [map_smul, g.head hz0 (le_max_right _ _), smul_zero]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < g.w a / 10000)]
    nlinarith [norm_nonneg z]
  · intro k _
    rw [g.e_smul, abs_mul, abs_of_pos (by positivity : 0 < g.w a / 10000)]
    rcases le_or_gt (g.t k) a with hk|hk
    · nlinarith [g.anti hk, g.eval_est z k]
    · have h := g.local_est hzs (g.vanish hz0 (Nat.zero_le _)) k (by
        intro i hi ht
        rw [show z = x - y from rfl, g.e_sub, hey i hi, if_pos (by omega : a < g.t i),sub_self])
      have hv := g.pos (g.t k)
      have hh : |g.e z k| ≤ g.w (g.t k) * 108 := h.trans (by nlinarith)
      nlinarith [abs_nonneg (g.e z k)]

theorem tail_small {L : g.X →L[ℝ] Y} (h : Quiet L) (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ∀ x, g.P N x = 0 → ‖x‖ ≤ 3 → ‖L x‖ ≤ ε := by
  obtain ⟨a,ha⟩ := h (ε/20000) (by positivity)
  have hw := g.pos a
  obtain ⟨b,hb⟩ := h (g.w a * ε/20000) (by positivity)
  refine ⟨max a b, fun x hx hn => ?_⟩
  refine le_of_tendsto (L.continuous.continuousAt.tendsto.comp (g.conv x)).norm ?_
  filter_upwards [eventually_ge_atTop (max a b)] with n hN
  have hz : g.P (max a b) (g.P n x) = 0 := by rw [g.comp, min_eq_left hN, hx]
  have hf : g.Short (g.P n x) := ⟨n,by rw [g.comp, min_self]⟩
  obtain ⟨y,z,he,hy,hfy,hz,hfz⟩ := g.split_block a b hf hz (by linarith [g.estP n x])
  have h1 := ha _ hy hfy
  have h2 := hb _ hz hfz
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/10000)] at h1
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < g.w a/10000)] at h2
  change ‖L (g.P n x)‖ ≤ ε
  rw [he,map_add]
  have h3 : ‖L z‖ ≤ ε/2 := by apply le_of_mul_le_mul_left _ hw; linarith
  exact (norm_add_le _ _).trans (by linarith)

theorem norm_approx {L : g.X →L[ℝ] Y} (h : Quiet L) :
    Tendsto (fun n => L.comp (g.P n)) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N,hN⟩ := tail_small h (ε/2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_comm, dist_eq_norm]
  apply lt_of_le_of_lt _ (by linarith : ε/2 < ε)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro x hx
  rw [sub_apply, ContinuousLinearMap.comp_apply, ← map_sub]
  exact hN (g.R n x) (g.pr _ hn) (by linarith [g.r_est n x])

theorem dual_sep (d : Rules g) : SeparableSpace (StrongDual ℝ g.X) := by
  let U (n : ℕ) : StrongDual ℝ g.X →L[ℝ] StrongDual ℝ g.X :=
    (ContinuousLinearMap.compL ℝ g.X g.X ℝ).flip (g.P n)
  apply separableSpace_of_approx U _ (fun x => norm_approx (quiet_dual d x))
  intro n
  let V := LinearMap.range (g.P n : g.X →ₗ[ℝ] g.X)
  let W := LinearMap.range (U n : StrongDual ℝ g.X →ₗ[ℝ] StrongDual ℝ g.X)
  have : FiniteDimensional ℝ V := g.finite n
  let z : W →ₗ[ℝ] Module.Dual ℝ V := {
    toFun := fun f => (f.val.comp V.subtypeL).toLinearMap
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  refine FiniteDimensional.of_injective z ?_
  rintro ⟨f,y,hy⟩ ⟨l,v,hv⟩ hz
  change y.comp (g.P n) = f at hy
  change v.comp (g.P n) = l at hv
  apply Subtype.ext
  change f = l
  ext x
  have hh : f (g.P n x) = l (g.P n x) := DFunLike.congr_fun hz (⟨g.P n x, x, rfl⟩ : V)
  rw [← hy, ← hv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, g.comp, min_self] at hh
  rw [← hy, ← hv]
  exact hh

theorem compact_of_quiet {T : g.X →L[ℝ] g.X} (h : Quiet T) : IsCompactOperator T := by
  refine isCompactOperator_of_tendsto (norm_approx h) (Eventually.of_forall fun n => ?_)
  let V := LinearMap.range (g.P n : g.X →ₗ[ℝ] g.X)
  have : FiniteDimensional ℝ V := g.finite n
  have : ProperSpace V := FiniteDimensional.proper_real V
  let U : g.X →L[ℝ] V := (g.P n).codRestrict V (fun x => ⟨x,rfl⟩)
  have hU : IsCompactOperator U := isCompactOperator_of_locallyCompactSpace_dom U
  exact hU.clm_comp (T.comp V.subtypeL)

def spike (g : Diagram) (b : ℕ) : g.X :=
  g.cut b (pack (fun i => if i = b then 1 else 0) 1
    (fun i => by split <;> norm_num))

theorem spike_eq (g : Diagram) {i b : ℕ} (h : i ≤ b) :
    g.e (g.spike b) i = if i = b then 1 else 0 := g.cut_pre _ h

theorem spike_earlier (g : Diagram) {u b : ℕ} (h : u < b) :
    g.P u (g.spike b) = 0 := by
  apply g.determined
  intro i hi
  rw [g.spike_eq (by omega : i ≤ b), if_neg (by omega : i ≠ b)]

theorem spike_last (g : Diagram) (b : ℕ) : g.P b (g.spike b) = g.spike b :=
  g.cut_stable _ _

theorem spike_bound (g : Diagram) (b : ℕ) : ‖g.spike b‖ ≤ 2 := by
  unfold spike
  refine (g.cut_norm _ _).trans ?_
  apply mul_le_of_le_one_right (by norm_num)
  apply bound
  intro i
  change |if i = b then (1 : ℝ) else 0| ≤ 1
  split <;> norm_num

theorem bounded (g : Diagram) (n : ℕ) : ‖g.P n‖ ≤ 2 :=
  (g.P n).opNorm_le_bound (by norm_num) (g.estP n)

theorem infinite (g : Diagram) : ¬ FiniteDimensional ℝ g.X := by
  intro hf
  have : ProperSpace g.X := FiniteDimensional.proper_real g.X
  let I := ContinuousLinearMap.id ℝ g.X
  have hI : IsCompactOperator I := isCompactOperator_of_locallyCompactSpace_rng I
  have h := tendsto_comp_of_compact g.P 2 g.bounded g.conv I hI
  obtain ⟨n,hn⟩ := Metric.tendsto_atTop.mp h (1/4) (by norm_num)
  specialize hn n le_rfl
  rw [dist_eq_norm] at hn
  have H := (((g.P n).comp I - I).le_opNorm (g.spike (n+1))).trans
    (mul_le_mul_of_nonneg_left (g.spike_bound _) (norm_nonneg _))
  change ‖g.P n (g.spike (n+1)) - g.spike (n+1)‖ ≤ _ at H
  rw [g.spike_earlier (by omega : n < n+1), zero_sub, norm_neg] at H
  have hk := g.eval_est (g.spike (n+1)) (n+1)
  rw [g.spike_eq le_rfl, if_pos rfl, abs_one] at hk
  linarith

/-- Composition of an arbitrary operator with any fixed finite projection
is uniformly small on a sufficiently far tail. -/
theorem head_small (d : Rules g) (T : g.X →L[ℝ] g.X) (q : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ M, ∀ x, g.P M x = 0 → ‖x‖ ≤ 3 → ‖g.P q (T x)‖ ≤ ε := by
  have hv : ∀ᶠ m : ℕ in atTop, ∀ i ∈ Set.Iic q, ∀ x, g.P m x = 0 → ‖x‖ ≤ 3 →
      |g.e (T x) i| ≤ ε/2 := by
    rw [Filter.eventually_all_finite (Set.finite_Iic q)]
    intro i _
    let f : StrongDual ℝ g.X :=
      ((BoundedContinuousFunction.evalCLM ℝ i : A →L[ℝ] ℝ).comp g.subspace.subtypeL).comp T
    obtain ⟨N,hN⟩ := tail_small (quiet_dual d f) (ε/2) (by positivity)
    filter_upwards [eventually_ge_atTop N] with m hm
    intro x hx hn
    have he := hN x (g.head hx hm) hn
    rwa [Real.norm_eq_abs] at he
  obtain ⟨M,hM⟩ := hv.exists
  refine ⟨M, fun x hx hn => g.est (fun i => ?_)⟩
  have ha := g.grow_bound (g.val (T x)) (ε/2) (by positivity) i q
    (fun k hk => hM k hk x hx hn)
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at ha
  exact ha

def Free (g : Diagram) (b : ℕ) : Prop :=
  0 < b ∧ g.t b = 0 ∧ g.p b = 0 ∧ g.a b = 0 ∧ g.b b = 0

theorem free_value {q b : ℕ} (x : g.X) (hb : g.Free b) (h : q < b) :
    g.e (g.P q x) b = g.e x 0 := by
  have hv := g.base_eval (x := g.P q x) (q := q) (by rw [g.comp,min_self]) h
  rw [hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2, sub_self, mul_zero, add_zero,
    g.pre _ (Nat.zero_le q)] at hv
  exact hv

def Calibrated (T : g.X →L[ℝ] g.X) : Prop :=
  ∀ p (ε : ℝ), 0 < ε → ∃ b > p, g.Free b ∧ |g.e (T (g.spike b)) b| < ε

theorem calibrate (d : Rules g) (T : g.X →L[ℝ] g.X) :
    ∃ c : ℝ, Calibrated (T - c • ContinuousLinearMap.id ℝ g.X) := by
  have hf : ∀ n : ℕ, ∃ b > n, g.Free b := by
    intro n
    obtain ⟨b,hb,ht,hp,ha,hb',_⟩ := d.extend 0 0 0 0 n (Or.inl rfl)
      (by rw [d.root]; exact d.npos 0) (Or.inl rfl)
    exact ⟨b,hb,by omega,ht,hp,ha,hb'⟩
  choose B hB hfree using hf
  let a := fun i => g.e (T (g.spike (B i))) (B i)
  have ha : ∀ n, a n ∈ Metric.closedBall (0:ℝ) (‖T‖*2) := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact (g.eval_est _ _).trans ((T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (g.spike_bound _) (norm_nonneg _)))
  obtain ⟨c,_,φ,hφ,hc⟩ := (isCompact_closedBall (0:ℝ) (‖T‖*2)).tendsto_subseq ha
  refine ⟨c, fun p ε hε => ?_⟩
  obtain ⟨n,hn⟩ := Metric.tendsto_atTop.mp hc ε hε
  let k := max n p
  have hp : p ≤ φ k := (le_max_right _ _).trans (hφ.id_le k)
  refine ⟨B (φ k), lt_of_le_of_lt hp (hB _), hfree _, ?_⟩
  change |g.e (T (g.spike (B (φ k))) - c • g.spike (B (φ k))) (B (φ k))| < ε
  rw [g.e_sub, g.e_smul, g.spike_eq le_rfl, if_pos rfl, mul_one]
  specialize hn k (le_max_left _ _)
  rw [Real.dist_eq] at hn
  exact hn

theorem close_tail (g : Diagram) (x : g.X) (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, ‖g.R n x‖ ≤ ε := by
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (g.conv x) ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [g.r_def, norm_sub_rev, ← dist_eq_norm]
  exact (hN n hn).le

theorem perturb_good {p b : ℕ} {x : g.X} (hx : g.Good p x) (hb : g.Free b) (hp : p < b)
    {r s : ℝ} (hr : |r| ≤ 1) (hs : |s| = g.w 0 / 1000) :
    g.Good p (s • (x + r • g.spike b)) := by
  have w0 := g.small 0
  have wpos := g.pos 0
  have hn : ‖x + r • g.spike b‖ ≤ 3 := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs]
    linarith [hx.2.1,mul_le_mul hr (g.spike_bound b) (norm_nonneg _) zero_le_one]
  refine ⟨by rw [map_smul, map_add, hx.1, map_smul, g.spike_earlier hp, smul_zero, add_zero, smul_zero],
    ?_, fun k hk => ?_⟩
  · rw [norm_smul,Real.norm_eq_abs,hs]
    nlinarith [norm_nonneg (x + r • g.spike b)]
  rw [g.e_smul, abs_mul, hs]
  by_cases ht : g.t k = 0
  · rw [ht]
    nlinarith [g.eval_est (x + r • g.spike b) k]
  have hv := g.local_est (g.spike_last b) (g.vanish (g.spike_earlier hp) (Nat.zero_le _)) k (by
    intro i hi he
    rw [g.spike_eq hi, if_neg (by intro e; subst i; exact ht (he.symm.trans hb.2.1))])
  have hw := g.pos (g.t k)
  have hf : |g.e (g.spike b) k| ≤ 12 * g.w (g.t k) := by nlinarith [g.spike_bound b]
  have hl : |g.e (x + r • g.spike b) k| ≤ 13 * g.w (g.t k) := by
    rw [g.e_add, g.e_smul]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    linarith [hx.2.2 k hk, mul_le_mul hr hf (abs_nonneg _) zero_le_one]
  nlinarith [abs_nonneg (g.e (x + r • g.spike b) k)]

def Detect (T : g.X →L[ℝ] g.X) (δ : ℝ) : Prop :=
  ∀ p, ∃ (y : g.X) (a b : ℕ), g.Good p y ∧ g.Short y ∧
    g.e y a = g.e y b ∧ δ ≤ g.e (T y) a - g.e (T y) b

theorem detect (d : Rules g) {T : g.X →L[ℝ] g.X} (hc : Calibrated T)
    (hq : ¬ Quiet T) : ∃ δ : ℝ, 0 < δ ∧ Detect T δ := by
  unfold Quiet at hq
  push Not at hq
  obtain ⟨ε,hε,hh⟩ := hq
  have hw := g.pos 0
  refine ⟨g.w 0 / 1000 * (ε / 2), by positivity, fun p => ?_⟩
  obtain ⟨m,hm⟩ := head_small d T 0 (ε/16) (by positivity)
  obtain ⟨x,hx,hf,hd⟩ := hh (max p m)
  have hn : ‖x‖ ≤ 3 := by linarith [hx.2.1]
  have he : |g.e (T x) 0| ≤ ε/16 := by
    rw [← g.pre (T x) (le_refl 0)]
    exact (g.eval_est _ _).trans (hm _ (g.head hx.1 (le_max_right _ _)) hn)
  have ha : ∃ a, ε < |g.e (T x) a| := by
    by_contra! hb
    exact hd.not_ge (g.est hb)
  obtain ⟨a,ha⟩ := ha
  obtain ⟨N,hN⟩ := head_small d T a (ε/16) (by positivity)
  obtain ⟨M,hM⟩ := g.close_tail (T x) (ε/16) (by positivity)
  obtain ⟨q,hq⟩ := hf
  obtain ⟨b,hb,hfree,hc'⟩ := hc (max (max p q) (max a (max N M))) (ε/16) (by positivity)
  have hba : |g.e (T (g.spike b)) a| ≤ ε/16 := by
    rw [← g.pre (T (g.spike b)) (le_refl a)]
    exact (g.eval_est _ _).trans (hN _ (g.spike_earlier (by omega)) (by linarith [g.spike_bound b]))
  have hbx : |g.e (T x) b| ≤ ε/8 := by
    have h := (g.eval_est (g.R M (T x)) b).trans (hM M le_rfl)
    rw [g.r_def, g.e_sub, free_value _ hfree (by omega : M < b)] at h
    exact (abs_le.mpr (by constructor <;> linarith [abs_le.mp h, abs_le.mp he]))
  let r := g.e x a
  have hr : |r| ≤ 1 := (g.eval_est x a).trans (by linarith [hx.2.1])
  let z := x + r • g.spike b
  have hze : g.e z a = g.e z b := by
    unfold z
    have hh' : g.e x b = 0 := by
      conv_lhs => rw [← hq]
      rw [free_value x hfree (by omega),g.vanish hx.1 (Nat.zero_le _)]
    rw [g.e_add, g.e_smul, g.spike_eq (by omega : a ≤ b), if_neg (by omega : a ≠ b),
      g.e_add,g.e_smul,g.spike_eq le_rfl,if_pos rfl,hh']
    dsimp [r]; ring
  have hzt : ε/2 ≤ |g.e (T z) a - g.e (T z) b| := by
    have h1 := mul_le_mul hr hba (abs_nonneg _) zero_le_one
    have h2 := mul_le_mul hr hc'.le (abs_nonneg _) zero_le_one
    rw [← abs_mul] at h1 h2
    unfold z
    rw [map_add,map_smul,g.e_add,g.e_smul,g.e_add,g.e_smul]
    rcases lt_abs.mp ha with l|l
    · exact le_trans (by linarith [abs_le.mp h1,abs_le.mp h2,abs_le.mp hbx]) (le_abs_self _)
    · exact le_trans (by linarith [abs_le.mp h1,abs_le.mp h2,abs_le.mp hbx]) (neg_le_abs _)
  have hs : g.P b z = z := by
    unfold z; rw [map_add,g.stable hq (by omega : q ≤ b),map_smul,g.spike_last]
  let s := g.w 0 / 1000
  have hs' : 0 < s := by unfold s; positivity
  let y := s • z
  have hy : g.Good p y := perturb_good (clean hx (le_max_left _ _)) hfree
    (by omega) hr (abs_of_pos hs')
  have hy' : g.Short y := ⟨b,by unfold y; rw [map_smul,hs]⟩
  have hye : g.e y a = g.e y b := by unfold y; rw [g.e_smul,g.e_smul,hze]
  have hyt : s * (ε / 2) ≤ |g.e (T y) a - g.e (T y) b| := by
    unfold y
    rw [map_smul,g.e_smul,g.e_smul,← mul_sub, abs_mul, abs_of_pos hs']
    exact mul_le_mul_of_nonneg_left hzt hs'.le
  rcases le_abs.mp hyt with h|h
  · exact ⟨y,a,b,hy,hy',hye,h⟩
  · exact ⟨y,b,a,hy,hy',hye.symm,by change s * (ε/2) ≤ _; linarith⟩

theorem abs_e {x : g.X} {ε : ℝ} (h : ‖x‖ ≤ ε) (i : ℕ) :
    -ε ≤ g.e x i ∧ g.e x i ≤ ε := abs_le.mp ((g.eval_est _ _).trans h)

theorem tail_compare {x : g.X} {ε : ℝ} {p k : ℕ} (hp : g.p k = p)
    (hk : p < k) (h : ‖g.R p x‖ ≤ ε) : g.e x p - ε ≤ g.e x k := by
  have he := g.base_eval (x := g.P p x) (q := p) (by rw [g.comp,min_self]) hk
  rw [hp,g.rp _ le_rfl,g.e_zero,g.e_zero,sub_zero,mul_zero,add_zero,g.pre _ le_rfl] at he
  have H := (abs_e h k).1
  rw [g.r_def,g.e_sub,he] at H
  linarith

theorem step_eval {y : g.X} {ε δ : ℝ} {p k : ℕ} (hp : g.p k = p)
    (hk : 0 < k) (h : ‖g.P p y‖ ≤ ε) (hs : ‖g.R (k-1) y‖ ≤ ε)
    (ht : δ ≤ g.e y (g.a k) - g.e y (g.b k)) :
    g.w (g.t k) * δ - 3*ε ≤ g.e y k := by
  have hv := g.base_eval (x := g.P (k-1) y) (q := k-1)
    (by rw [g.comp,min_self]) (show k-1 < k by omega)
  obtain ⟨hl,ha,hb⟩ := g.earlier k hk
  rw [hp] at hl hv
  rw [g.pre _ (by omega : p ≤ k-1), ← g.commute,
    g.pre _ (by omega : g.a k ≤ k-1), g.pre _ (by omega : g.b k ≤ k-1),
    g.r_def, g.e_sub, g.e_sub] at hv
  have hj := (abs_e hs k).1
  rw [g.r_def,g.e_sub,hv] at hj
  have h0 := (abs_e h p).1
  rw [g.pre _ le_rfl] at h0
  have h1 := (abs_e h (g.a k)).2
  have h2 := (abs_e h (g.b k)).1
  have h3 := g.pos (g.t k)
  have h4 := g.small (g.t k)
  have h5 := mul_le_mul_of_nonneg_left ht h3.le
  have h6 := mul_le_mul_of_nonneg_left h1 h3.le
  have h7 := mul_le_mul_of_nonneg_left h2 h3.le
  have hε := (norm_nonneg _).trans h
  have h8 := mul_le_mul_of_nonneg_right h4 hε
  linarith

theorem advance (d : Rules g) (T : g.X →L[ℝ] g.X) {x y : g.X} {j p a b : ℕ}
    {δ ε : ℝ} (hε : 0 < ε) (ht : p = 0 ∨ g.t p = j)
    (ha : d.age p < d.N j) (hab : j % 2 = 0 ∨ (g.t a = code j p ∧ b = 0))
    (hx : g.P p x = x) (hy : g.P p y = 0) (hf : g.Short y)
    (he : g.e y a = g.e y b)
    (h1 : ‖g.R p (T x)‖ ≤ ε) (h2 : ‖g.P p (T y)‖ ≤ ε)
    (h3 : δ ≤ g.e (T y) a - g.e (T y) b) :
    ∃ k > p, g.t k = j ∧ g.p k = p ∧ d.age k = d.age p + 1 ∧ g.P k (x+y) = x+y ∧
      g.e (x+y) k = g.e x p ∧
      g.e (T x) p + g.w j * δ - 4 * ε ≤ g.e (T (x+y)) k ∧
      ‖g.R k (T (x+y))‖ ≤ ε := by
  obtain ⟨q,hq⟩ := hf
  obtain ⟨M,hM⟩ := g.close_tail (T y) ε hε
  obtain ⟨N,hN⟩ := g.close_tail (T (x+y)) ε hε
  obtain ⟨k,hk,hj,hp,hka,hkb,hage⟩ := d.extend j p a b (max (max p q) (max M N)) ht ha hab
  have hxy : g.P (max p q) (x+y) = x+y := by
    rw [map_add,g.stable hx (le_max_left _ _),g.stable hq (le_max_right _ _)]
  have hkp : p < k := by omega
  refine ⟨k,hkp,hj,hp,hage,g.stable hxy (by omega),?_,?_,hN _ (by omega)⟩
  · rw [g.base_eval hxy (by omega : max p q < k),hp,hka,hkb,map_add,
      g.off hx le_rfl,zero_add,g.r_def,hy,sub_zero,he,sub_self,mul_zero,add_zero,
      g.e_add,g.vanish hy le_rfl,add_zero]
  · have H := step_eval hp (by omega) h2 (hM (k-1) (by omega)) (δ := δ) (by rw [hka,hkb]; exact h3)
    rw [hj] at H
    rw [map_add,g.e_add]
    linarith [tail_compare hp hkp h1]

theorem regular (d : Rules g) {T : g.X →L[ℝ] g.X} {δ ε : ℝ} (det : Detect T δ)
    (r : ℕ) {j : ℕ} (hj : j % 2 = 0) (hε : 0 < ε)
    (n : ℕ) (hn : n ≤ d.N j) :
    ∃ p x, (p = 0 ∨ g.t p = j) ∧ d.age p = n ∧ g.P r x = 0 ∧
      g.SumOK p n x ∧ g.e x p = 0 ∧
      ‖g.P r (T x)‖ ≤ n * ε ∧
      n * (g.w j * δ - 4 * ε) ≤ g.e (T x) p ∧ ‖g.R p (T x)‖ ≤ ε := by
  induction n with
  | zero =>
    refine ⟨0,0,Or.inl rfl,d.root,map_zero _,g.empty _,rfl,?_⟩
    simp [g.e_zero,hε.le]
  | succ n ih =>
    obtain ⟨p,x,ht,ha,hz,hx,he,hr,hx',hs⟩ := ih (by omega)
    obtain ⟨M,hM⟩ := head_small d T p ε hε
    obtain ⟨N,hN⟩ := head_small d T r ε hε
    obtain ⟨y,a,b,hy,hf,hab,hd⟩ := det (max (max p r) (max M N))
    have hp := clean hy (show p ≤ max (max p r) (max M N) by omega)
    have hr' := g.head hy.1 (show r ≤ max (max p r) (max M N) by omega)
    have hn' : ‖y‖ ≤ 3 := by linarith [hy.2.1]
    have hm := hM _ (g.head hy.1 (by omega)) hn'
    have hnr := hN _ (g.head hy.1 (by omega)) hn'
    have hxp : g.P p x = x := by obtain ⟨_,h⟩ := hx; exact h.supported
    obtain ⟨k,hk,hj',_,hag,hxy,he',htx,hty⟩ := advance d T hε ht (by omega)
      (Or.inl hj) hxp hp.1 hf hab hs hm hd
    have hky : g.P k y = y := by
      rw [map_add, g.stable hxp hk.le] at hxy; exact add_left_cancel hxy
    refine ⟨k,x+y,Or.inr hj',by omega,by rw [map_add,hz,hr',zero_add],
      g.append hx hk hp hky,he'.trans he,?_,?_,hty⟩
    · rw [map_add,map_add]
      apply (norm_add_le _ _).trans
      push_cast
      linarith
    · push_cast
      linarith

def gain (d : Rules g) (j : ℕ) : ℝ := (1000 * (g.w j * d.N j))⁻¹

theorem gain_pos (d : Rules g) (j : ℕ) : 0 < gain d j := by
  unfold gain
  have := g.pos j
  have := d.npos j
  positivity

theorem gain_mul (d : Rules g) (j : ℕ) :
    gain d j * (g.w j * d.N j) = 1/1000 := by
  have h : 0 < g.w j * d.N j := by linarith [many d j]
  unfold gain
  field_simp
  exact div_self h.ne'

structure Pair (d : Rules g) (T : g.X →L[ℝ] g.X) (r j a : ℕ) (δ ε : ℝ) (y : g.X) : Prop where
  label : g.t a = j
  good : g.Good r y
  short : g.Short y
  zero : g.e y a = 0
  head : ‖g.P r (T y)‖ ≤ ε
  value : δ/2000 ≤ g.e (T y) a
  low : ∀ u k, g.t k < j → |g.e (g.R u y) k| ≤ g.w (g.t k)
  high : ∀ u k, j < g.t k → |g.e (g.R u y) k| ≤ g.w j
  jump : ∀ k, |g.e (g.R (k-1) y) k| ≤ g.w j

theorem make_pair (d : Rules g) {T : g.X →L[ℝ] g.X} {δ ε : ℝ} (det : Detect T δ)
    (hδ : 0 < δ) (hε : 0 < ε) (r : ℕ) {j : ℕ} (hj : j % 2 = 0) (hjr : r < j) :
    ∃ a y, Pair d T r j a δ ε y := by
  have hw := g.pos j
  have hN : 0 < (d.N j : ℝ) := by exact_mod_cast d.npos j
  let t := min (g.w j * δ/8) (ε * g.w j)
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t ≤ g.w j * δ/8 := min_le_left _ _
  have ht2 : t ≤ ε * g.w j := min_le_right _ _
  obtain ⟨a,x,ha,hage,h0,hx,he,hh,hv,_⟩ := regular d det r hj ht (d.N j) le_rfl
  have hat : g.t a = j := ha.resolve_left (by intro h; rw [h,d.root] at hage; have := d.npos j; omega)
  have hg := gain_pos d j
  have hgm := gain_mul d j
  have hz := g.head h0 (Nat.zero_le r)
  have hn : ‖gain d j • x‖ ≤ 1/100 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hg]
    linarith [mul_le_mul_of_nonneg_left (avg_bound d hx hz) hg.le]
  have hlo : ∀ u k, g.t k < j → |g.e (g.R u (gain d j • x)) k| ≤ g.w (g.t k) := by
    intro u k hk
    rw [map_smul,g.e_smul,abs_mul,abs_of_pos hg]
    have hw' := g.pos (g.t k)
    linarith [mul_le_mul_of_nonneg_left (low_average d hx u k hk) hg.le,
      congrArg (fun z => z * g.w (g.t k)) hgm]
  refine ⟨a,gain d j • x,hat,⟨by rw [map_smul,h0,smul_zero],hn,?_⟩,
    ?_,by rw [g.e_smul,he,mul_zero],?_,?_,hlo,?_,?_⟩
  · intro k hk
    have h := hlo 0 k (by omega)
    rw [g.r_def,map_smul,hz,smul_zero,sub_zero] at h
    exact h
  · obtain ⟨m,hm⟩ := hx
    exact ⟨a, by rw [map_smul,hm.supported]⟩
  · rw [map_smul,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hg]
    have h := mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left ht2 hN.le)) hg.le
    linarith [congrArg (fun z => z * ε) hgm]
  · rw [map_smul,g.e_smul]
    have h := mul_le_mul_of_nonneg_left (show (d.N j : ℝ) * (g.w j * δ/2) ≤ g.e (T x) a from
      (mul_le_mul_of_nonneg_left (by linarith) hN.le).trans hv) hg.le
    linarith [congrArg (fun z => z * δ) hgm]
  · intro u k hk
    rw [map_smul,g.e_smul,abs_mul,abs_of_pos hg]
    linarith [mul_le_mul_of_nonneg_left (high_average d hx u k hk) hg.le,
      congrArg (fun z => z * g.w j) hgm]
  · intro k
    obtain ⟨m,hm⟩ := hx
    rw [map_smul,g.e_smul,abs_mul,abs_of_pos hg]
    linarith [mul_le_mul_of_nonneg_left (hm.jump k) hg.le,
      mul_le_mul_of_nonneg_left (enough d j) hg.le, congrArg (fun z => z * g.w j) hgm]

/-- At an index on the selected branch the tail is small. At any other
index the corresponding coded label is absent from all selected pairs. -/
structure Branch (d : Rules g) (j p n : ℕ) (x : g.X) : Prop where
  tag : p = 0 ∨ g.t p = j
  age : d.age p = n
  first : g.P 0 x = 0
  last : g.e x p = 0
  sum : g.SumOK p n x
  tip : ∀ u, |g.e (g.R u x) p| ≤ 1
  jump : ∀ k, |g.e (g.R (k-1) x) k| ≤ n * g.w (j+1)
  fork : ∀ r, (r ≤ p ∧ ∀ u, |g.e (g.R u x) r| ≤ 1) ∨
    ∀ u k, g.t k = code j r → |g.e (g.R u x) k| ≤ n * g.w (j+1)

theorem branch_zero (d : Rules g) (j : ℕ) : Branch d j 0 0 0 := by
  refine ⟨Or.inl rfl,d.root,map_zero _,rfl,g.empty 0,?_,?_,?_⟩
  · simp [g.e_zero]
  · simp [g.e_zero]
  · exact fun r => Or.inr (by simp [g.e_zero])

theorem branch_add {d : Rules g} {T : g.X →L[ℝ] g.X} {p n j a k : ℕ} {δ ε : ℝ}
    {x y : g.X} (h : Branch d j p n x) (hy : Pair d T p (code j p) a δ ε y)
    (hk : p < k) (ht : g.t k = j) (hp : g.p k = p) (ha : d.age k = d.age p + 1)
    (hs : g.P k (x+y) = x+y) (he : g.e (x+y) k = g.e x p) :
    Branch d j k (n+1) (x+y) := by
  have hx : g.P p x = x := by obtain ⟨_,hh⟩ := h.sum; exact hh.supported
  have hys : g.P k y = y := by rw [map_add, g.stable hx hk.le] at hs; exact add_left_cancel hs
  have hpow : g.w (code j p) ≤ g.w (j+1) := g.anti (by unfold code; omega)
  have hz : ∀ r ≤ p, ∀ u, g.e (g.R u y) r = 0 := by
    intro r hr u
    rw [g.r_def,g.e_sub,g.vanish hy.good.1 hr]
    rcases le_total r u with l|l
    · rw [g.pre y l,g.vanish hy.good.1 hr,sub_zero]
    · rw [g.head hy.good.1 (l.trans hr),g.e_zero,sub_zero]
  have htip : ∀ u, |g.e (g.R u (x+y)) p| ≤ 1 := by
    intro u
    rw [map_add,g.e_add,hz p le_rfl u,add_zero]
    exact h.tip u
  refine ⟨Or.inr ht, by rw [ha,h.age], by rw [map_add,h.first,g.head hy.good.1
    (Nat.zero_le p), add_zero],he.trans h.last,g.append h.sum hk hy.good hys,?_,?_,?_⟩
  · intro u
    rcases le_total u p with l|l
    · have hP : g.P p (g.P u (x+y)) = g.P u (x+y) := by rw [g.comp,min_eq_right l]
      have hh := g.base_eval hP hk
      rw [hp,g.off hP le_rfl,g.e_zero,g.e_zero,sub_zero,mul_zero,add_zero] at hh
      have hq := htip u
      rw [g.r_def,g.e_sub,g.e_add x y p,g.vanish hy.good.1 le_rfl,add_zero] at hq
      rw [g.r_def,g.e_sub,he,hh]
      exact hq
    · rw [map_add,g.off hx l,zero_add]
      exact (g.eval_est _ _).trans (by linarith [g.r_est u y,hy.good.2.1])
  · intro i
    rw [map_add,g.e_add]
    apply (abs_add_le _ _).trans
    push_cast
    linarith [h.jump i,hy.jump i]
  · intro r
    by_cases hr : r = p
    · subst r; exact Or.inl ⟨hk.le, htip⟩
    rcases h.fork r with hr'|hr'
    · exact Or.inl ⟨hr'.1.trans hk.le, fun u => by
        rw [map_add,g.e_add,hz _ hr'.1 u,add_zero]; exact hr'.2 u⟩
    · right
      intro u i hi
      have hi' : |g.e (g.R u y) i| ≤ g.w (j+1) := by
        rcases lt_or_gt_of_ne (show g.t i ≠ code j p by unfold code at hi ⊢; omega) with l|l
        · exact (hy.low _ _ l).trans (g.anti (by rw [hi]; unfold code; omega))
        · exact (hy.high _ _ l).trans hpow
      rw [map_add,g.e_add]
      apply (abs_add_le _ _).trans
      push_cast
      linarith [hr' u i hi]

theorem fast_small (d : Rules g) (j : ℕ) :
    (d.N j : ℝ) * g.w (j+1) ≤ 1 ∧ (d.N j : ℝ) * ((d.N j : ℝ) * g.w (j+1)) ≤ 1 := by
  have hv := g.weight_sq j
  have hw := g.small j
  have hf := d.fast j
  have hp := g.pos (j+1)
  have hn : 1 ≤ (d.N j : ℝ) := by exact_mod_cast d.npos j
  have hh := mul_nonneg (Nat.cast_nonneg (α := ℝ) (d.N j)) hp.le
  have hq := mul_nonneg (sq_nonneg (d.N j : ℝ)) hp.le
  constructor <;> linarith

theorem branch_bound {d : Rules g} {j p : ℕ} {x : g.X}
    (h : Branch d j p (d.N j) x) (hj : j % 2 = 1) :
    ‖x‖ ≤ 3 * (g.w j)^2 * d.N j := by
  apply special_average d h.sum h.first
  intro u k hk
  let E := (d.N j : ℝ) * g.w (j+1)
  have hE : 0 ≤ E := by unfold E; have := g.pos (j+1); positivity
  have hE1 : E ≤ 1 := (fast_small d j).1
  have hE2 : (d.N j : ℝ) * E ≤ 1 := (fast_small d j).2
  have light : ∀ i v, g.t i > j → |g.e (g.R v x) i| ≤ 2 := by
    intro i v hi
    obtain ⟨m,hm⟩ := h.sum
    rcases le_total v i with hv | hv
    · have hd : m i - m v ≤ (d.N j : ℝ) := by linarith [hm.total i, hm.nonneg v]
      have hu := mul_le_mul (g.anti (show j+1 ≤ g.t i from hi)) hd (sub_nonneg.mpr (hm.mono hv))
        (g.pos (j+1)).le
      unfold E at hE1
      linarith [hm.light v i hv]
    · rw [g.early _ hv, abs_zero]; norm_num
  have small : ∀ i, g.t i = j →
      |g.e (g.R u x) i| ≤ 4 + 2 * (d.age i : ℝ) * E := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro ht
      rcases le_or_gt i u with hi|hi
      · rw [g.early _ hi,abs_zero]; positivity
      have hh := d.odd i (by rw [ht]; exact hj)
      have ha : g.t (g.a i) = code j (g.p i) := hh.1.trans (by rw [ht])
      have hb := g.earlier i (by omega)
      have hp0 := g.pos j
      have hps := g.small j
      have hc : |g.e (g.R (i-1) x) i| ≤ E := h.jump _
      rw [g.recur x hi, ht, hh.2, g.early x (Nat.zero_le _), sub_zero]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_pos hp0]
      apply (add_le_add ((abs_add_le _ _).trans (add_le_add hc le_rfl)) le_rfl).trans
      rcases h.fork (g.p i) with hl|hl
      · have hv := light (g.a i) (max (g.p i) u) (by rw [ha]; unfold code; omega)
        have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) (d.age i)) hE
        linarith [hl.2 u,mul_le_mul_of_nonneg_left hv hp0.le]
      · have hv := hl (max (g.p i) u) (g.a i) ha
        have hw := (mul_le_mul_of_nonneg_left hv hp0.le).trans
          (mul_le_of_le_one_left hE (by linarith))
        by_cases l : g.p i = 0
        · have he := g.early x (show g.p i ≤ u by omega)
          rw [he,abs_zero]
          linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (d.age i)) hE]
        · have he := ih _ hb.1 ((g.inheritTag i l).trans ht)
          have hn : (d.age (g.p i) : ℝ) + 1 ≤ d.age i := by
            exact_mod_cast Nat.succ_le_of_lt (d.ageprev i l)
          linarith [mul_le_mul_of_nonneg_right hn hE]
  have hn : (d.age k : ℝ) ≤ d.N j := by exact_mod_cast (show d.age k ≤ d.N j by
    rw [← hk]; exact d.agele k)
  linarith [small k hk,mul_le_mul_of_nonneg_right hn hE]

theorem build_branch (d : Rules g) {T : g.X →L[ℝ] g.X} {δ : ℝ} (det : Detect T δ)
    (hδ : 0 < δ) {j : ℕ} (hj : j % 2 = 1) (n : ℕ) (hn : n ≤ d.N j) :
    ∃ p x, Branch d j p n x ∧
      n * (g.w j * δ / 5000) ≤ g.e (T x) p ∧
      ‖g.R p (T x)‖ ≤ g.w j * δ / 100000 := by
  have hw := g.pos j
  have he : 0 < g.w j * δ / 100000 := by positivity
  induction n with
  | zero =>
    refine ⟨0,0,branch_zero d j,?_⟩
    simp [g.e_zero,he.le]
  | succ n ih =>
    obtain ⟨p,x,h,hx,hs⟩ := ih (by omega)
    obtain ⟨a,y,hy⟩ := make_pair d det hδ he p (j := code j p) (by unfold code; omega)
      (by unfold code; omega)
    have h1 : g.e y a = g.e y 0 := hy.zero.trans (g.vanish hy.good.1 (Nat.zero_le _)).symm
    have h2 : δ/4000 ≤ g.e (T y) a - g.e (T y) 0 := by
      have h' := (abs_e hy.head 0).2
      rw [g.pre _ (Nat.zero_le _)] at h'
      linarith [hy.value,mul_le_mul_of_nonneg_right (g.small j) hδ.le]
    have hf : g.P p x = x := by obtain ⟨_,hh⟩ := h.sum; exact hh.supported
    obtain ⟨k,hk,ht,hp,ha,hxy,h3,h4,h5⟩ := advance d T he h.tag
      (by rw [h.age]; exact hn) (Or.inr ⟨hy.label,rfl⟩) hf hy.good.1 hy.short h1 hs hy.head h2
    refine ⟨k,x+y,branch_add h hy hk ht hp ha hxy h3,?_,h5⟩
    push_cast
    linarith [mul_pos hw hδ]

theorem scalar_compact (d : Rules g) (T : g.X →L[ℝ] g.X) :
    ∃ c : ℝ, IsCompactOperator (T - c • ContinuousLinearMap.id ℝ g.X) := by
  obtain ⟨c,hc⟩ := calibrate d T
  refine ⟨c,compact_of_quiet ?_⟩
  by_contra h
  let S := T - c • ContinuousLinearMap.id ℝ g.X
  obtain ⟨δ,hδ,det⟩ := detect d (T := S) hc h
  obtain ⟨j,hj,hw⟩ := small_label d (δ / (15000 * ‖S‖ + 1)) (by positivity) 1
  obtain ⟨p,x,hx,he,_⟩ := build_branch d det hδ hj (d.N j) le_rfl
  have hn := (S.le_opNorm x).trans (mul_le_mul_of_nonneg_left (branch_bound hx hj) (norm_nonneg _))
  have hN : 0 < (d.N j : ℝ) := by exact_mod_cast d.npos j
  have hw' := (lt_div_iff₀ (by positivity)).mp hw
  have h1 := mul_lt_mul_of_pos_right hw' (mul_pos (g.pos j) hN)
  have h2 := mul_pos (sq_pos_of_pos (g.pos j)) hN
  linarith [g.eval_est (S x) p,le_abs_self (g.e (S x) p)]

end Diagram

/-- Choose the length only after fixing the weight and all preceding lengths.
This absorbs the additive errors in the affine estimates. -/
structure Stage where
  w : ℝ
  b : ℕ
  pos : 0 < w
  small : w ≤ 1/16

namespace Stage

def depth (s : Stage) : ℕ :=
  Classical.choose (exists_pow_lt_of_lt_one (sq_pos_of_pos s.pos)
    (show (1/2 : ℝ) < 1 by norm_num))

theorem depth_spec (s : Stage) : (1/2 : ℝ) ^ s.depth ≤ s.w ^ 2 :=
  (Classical.choose_spec (exists_pow_lt_of_lt_one (sq_pos_of_pos s.pos)
    (show (1/2 : ℝ) < 1 by norm_num))).le

theorem possible (s : Stage) :
    ∃ n : ℕ, s.b < n ∧ budget s.b (s.depth+1) ≤ s.w^2 * n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (budget s.b (s.depth+1) / s.w^2)
  refine ⟨s.b+n+1,by omega,?_⟩
  have ht := (div_lt_iff₀ (sq_pos_of_pos s.pos)).mp hn
  rw [mul_comm]
  exact ht.le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n ≤ s.b+n+1))
    (sq_nonneg _))

def length (s : Stage) := Classical.choose s.possible

theorem spec (s : Stage) : s.b < s.length ∧ budget s.b (s.depth+1) ≤ s.w^2 * s.length :=
  Classical.choose_spec s.possible

theorem halves (s : Stage) : s.w^2 / ((s.length : ℝ)+1)^2 ≤ (1/2) * s.w := by
  have hh : 1 ≤ ((s.length : ℝ)+1)^2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) s.length]
  exact (div_le_self (sq_nonneg _) hh).trans (by nlinarith [s.small,s.pos])

def nextStage (s : Stage) : Stage where
  w := s.w^2 / ((s.length : ℝ)+1)^2
  b := s.length
  pos := by have := s.pos; positivity
  small := s.halves.trans (by linarith [s.small])

def stages : ℕ → Stage
  | 0 => ⟨1/16,0,by norm_num,le_rfl⟩
  | n+1 => (stages n).nextStage

def wt (n : ℕ) := (stages n).w

theorem decreasing (n : ℕ) : wt (n+1) ≤ (1/2) * wt n := (stages n).halves

theorem anti : Antitone wt := by
  apply antitone_nat_of_succ_le
  intro n
  apply (decreasing n).trans
  have h : 0 < wt n := (stages n).pos
  linarith

theorem increasing : Monotone (fun n => (stages n).b) := by
  apply monotone_nat_of_le_succ
  intro n
  exact (stages n).spec.1.le

def sizes : Sizes wt where
  N := fun n => (stages n).length
  B := fun n => (stages n).b
  D := fun n => (stages n).depth
  npos := fun n => lt_of_le_of_lt (Nat.zero_le _) (stages n).spec.1
  prev := fun i j h => increasing (show i+1 ≤ j from h)
  deep := fun n => (stages n).depth_spec
  large := fun n => (stages n).spec.2
  fast := by
    intro n
    change (wt n)^2 / (((stages n).length : ℝ)+1)^2 *
      (((stages n).length : ℝ)+1)^2 ≤ (wt n)^2
    rw [div_mul_cancel₀ _ (by positivity)]
  tend := by
    have hu : ∀ n, wt n ≤ (1/2 : ℝ)^n := by
      intro n
      induction n with
      | zero =>
        rw [pow_zero]
        exact (stages 0).small.trans (by norm_num)
      | succ n ih =>
        rw [pow_succ']
        exact (decreasing n).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
    exact squeeze_zero (fun n => (stages n).pos.le) hu
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

end Stage

/-- Infinitely many indices are reserved for every requested instruction.
An instruction only uses data already fixed at strictly smaller indices. -/
structure Node where
  t : ℕ
  p : ℕ
  a : ℕ
  b : ℕ
  age : ℕ

namespace Node

open Stage

def readAt (k : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let v := (Nat.unpair k).2
  let u := (Nat.unpair v).2
  ((Nat.unpair v).1,(Nat.unpair u).1,Nat.unpair (Nat.unpair u).2)

theorem available (j p a b L : ℕ) : ∃ k > L, readAt k = (j,p,a,b) := by
  refine ⟨Nat.pair (L+1) (Nat.pair j (Nat.pair p (Nat.pair a b))),
    lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.left_le_pair _ _), ?_⟩
  simp only [readAt,Nat.unpair_pair]

def test (k : ℕ) (f : ℕ → Node) (j p a b : ℕ) : Prop :=
  j ≤ k ∧ p < k ∧ a < k ∧ b < k ∧ (p = 0 ∨ (f p).t = j) ∧
  (f p).age < sizes.N j ∧ (j % 2 = 0 ∨ ((f a).t = code j p ∧ b = 0))

def install (k : ℕ) (f : ℕ → Node) (v : ℕ × ℕ × ℕ × ℕ) : Node := by
  classical
  let (j,p,a,b) := v
  exact if test k f j p a b then ⟨j,p,a,b,(f p).age + 1⟩ else ⟨0,0,0,0,1⟩

def nodes (k : ℕ) : Node :=
  if k = 0 then ⟨0,0,0,0,0⟩
  else install k (fun i => if _h : i < k then nodes i else ⟨0,0,0,0,0⟩) (readAt k)
termination_by k

def history (k i : ℕ) : Node := if _h : i < k then nodes i else ⟨0,0,0,0,0⟩

theorem old {k i : ℕ} (h : i < k) : history k i = nodes i := by
  simp [history,h]

theorem zero : nodes 0 = ⟨0,0,0,0,0⟩ := by rw [nodes, if_pos rfl]

theorem nonzero {k : ℕ} (h : 0 < k) :
    nodes k = install k (history k) (readAt k) := by
  rw [nodes, if_neg (by omega : k ≠ 0)]
  rfl

def Valid (k : ℕ) (v : Node) : Prop :=
  v.t ≤ k ∧ (v.p < k ∧ v.a < k ∧ v.b < k) ∧
  (v.p = 0 ∨ (nodes v.p).t = v.t) ∧ v.age = (nodes v.p).age + 1 ∧
  v.age ≤ sizes.N v.t ∧ (v.t % 2 = 0 ∨ ((nodes v.a).t = code v.t v.p ∧ v.b = 0))

theorem valid (k : ℕ) (h : 0 < k) : Valid k (nodes k) := by
  rw [nonzero h]
  obtain ⟨j,p,a,b⟩ := readAt k
  simp only [install]
  split
  next hp =>
    obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := hp
    rw [old h2] at h5 h6 ⊢
    rw [old h3] at h7
    exact ⟨h1,⟨h2,h3,h4⟩,h5,rfl,h6,h7⟩
  · exact ⟨Nat.zero_le _,⟨h,h,h⟩,Or.inl rfl, by change 1 = (nodes 0).age + 1; rw [zero],
      sizes.npos 0, Or.inl rfl⟩

theorem realize (j p a b L : ℕ) (hp : p = 0 ∨ (nodes p).t = j)
    (ha : (nodes p).age < sizes.N j)
    (hab : j % 2 = 0 ∨ ((nodes a).t = code j p ∧ b = 0)) :
    ∃ k > L, nodes k = ⟨j,p,a,b,(nodes p).age + 1⟩ := by
  obtain ⟨k,hk,hv⟩ := available j p a b (max L (max j (max p (max a b))))
  have hp' : p < k := by omega
  have ht : test k (history k) j p a b := by
    unfold test
    rw [old hp',old (by omega : a < k)]
    exact ⟨by omega,hp',by omega,by omega,hp,ha,hab⟩
  refine ⟨k,by omega,?_⟩
  rw [nonzero (by omega : 0 < k), hv]
  simp only [install, if_pos ht, old hp']

def diagram : Diagram where
  w := wt
  pos := fun j => (stages j).pos
  small := fun j => (stages j).small
  anti := Stage.anti
  t := fun k => (nodes k).t
  p := fun k => (nodes k).p
  a := fun k => (nodes k).a
  b := fun k => (nodes k).b
  earlier := fun k h => (valid k h).2.1
  label := by
    intro k
    rcases Nat.eq_zero_or_pos k with h|h
    · rw [h,zero]
    · exact (valid k h).1
  inheritTag := by
    intro k h
    have hk : 0 < k := Nat.pos_of_ne_zero (by intro he; rw [he,zero] at h; exact h rfl)
    exact (valid k hk).2.2.1.resolve_left h

def rules : Rules diagram where
  toSizes := sizes
  age := fun k => (nodes k).age
  agepos := by
    intro k h
    rw [(valid k (Nat.pos_of_ne_zero h)).2.2.2.1]
    omega
  agele := by
    intro k
    rcases Nat.eq_zero_or_pos k with h|h
    · rw [h,zero]; exact Nat.zero_le _
    · exact (valid k h).2.2.2.2.1
  ageprev := by
    intro k h
    change (nodes k).p ≠ 0 at h
    have hk : 0 < k := Nat.pos_of_ne_zero (by intro he; rw [he,zero] at h; exact h rfl)
    change (nodes (nodes k).p).age < (nodes k).age
    rw [(valid k hk).2.2.2.1]; exact Nat.lt_succ_self _
  odd := by
    intro k h
    change (nodes k).t % 2 = 1 at h
    have hk : 0 < k := Nat.pos_of_ne_zero (by intro he; rw [he,zero] at h; contradiction)
    exact (valid k hk).2.2.2.2.2.resolve_left (by omega)
  extend := by
    intro j p a b L hp ha hab
    obtain ⟨k,hk,he⟩ := realize j p a b L hp ha hab
    refine ⟨k,hk,?_⟩
    change (nodes k).t = j ∧ (nodes k).p = p ∧ (nodes k).a = a ∧
      (nodes k).b = b ∧ (nodes k).age = (nodes p).age + 1
    rw [he]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  root := by rw [zero]

end Node
end BD
end

/-- A real scalar-plus-compact space with a shrinking sequence of finite
projections. The construction above adapts the method of Argyros and Haydon,
Acta Math. 206 (2011), §§3–7, using single-coordinate stages and two samples
in place of finite nets of functionals. -/
theorem argyros_haydon :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E),
      ¬ FiniteDimensional ℝ E ∧ SeparableSpace (StrongDual ℝ E) ∧
      (∃ (P : ℕ → E →L[ℝ] E) (C : ℝ), (∀ n, ‖P n‖ ≤ C) ∧
        (∀ n, FiniteDimensional ℝ (LinearMap.range (P n : E →ₗ[ℝ] E))) ∧
        ∀ x, Tendsto (fun n => P n x) atTop (𝓝 x)) ∧
      ∀ T : E →L[ℝ] E, ∃ c : ℝ, IsCompactOperator (T - c • ContinuousLinearMap.id ℝ E) := by
  let g := BD.Node.diagram
  have d : BD.Rules g := BD.Node.rules
  exact ⟨g.X, inferInstance, inferInstance, inferInstance,
    g.infinite, BD.Diagram.dual_sep d, ⟨g.P, 2, g.bounded, g.finite, g.conv⟩,
    BD.Diagram.scalar_compact d⟩

end OMA.Mo306070

theorem OMA.solution : type_of% @OMA.S_mo_306070.main := by
  obtain ⟨E, i1, i2, i3, hfin, hdual, ⟨P, C, hC, hPfin, hP⟩, hT⟩ :=
    OMA.Mo306070.argyros_haydon
  have hE : TopologicalSpace.SeparableSpace E :=
    OMA.Mo306070.separableSpace_of_approx P hPfin hP
  refine ⟨E, i1, i2, i3, hE, hfin, OMA.Mo306070.separableSpace_of_dense E fun T => ?_⟩
  obtain ⟨c, hc⟩ := hT T
  exact OMA.Mo306070.mem_closure_of_scalar_plus_compact P C hC hPfin hP T c hc
