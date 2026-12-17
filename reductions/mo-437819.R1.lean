import OMAStatements.S_mo_437819

/-!
Local analytic division is proved in one real dimension, under finite power
lower bounds in any dimension, and for a linear hyperplane factor times a unit.
Every failure has a separable witness: the closed span of a sequence of bad points
and two witness sequences per point. Only separable domains and limits of the
quotient at nearby singular zeros remain.
-/


open Filter Set
open scoped Topology
noncomputable section

namespace OMA.R_mo_437819_R1
universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

private def DividesNear (f g : X → ℝ) : Prop :=
  ∃ h : X → ℝ, Continuous h ∧ ∀ᶠ x in 𝓝 0, f x = h x * g x

private def LowerBound (g : X → ℝ) (k : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in 𝓝 0, c * ‖x‖^k ≤ |g x|

private def Approximates (f g : X → ℝ) : Prop :=
  ∀ n : ℕ, ∃ (C : ℝ) (h : X → ℝ), 0 < C ∧ AnalyticOnNhd ℝ h univ ∧
    ∀ x, |f x - h x * g x| ≤ C * ‖x‖^(n+1)

omit [NormedSpace ℝ X] in
private theorem extendGerm (q : X → ℝ) (hq : ∀ᶠ x in 𝓝 0, ContinuousAt q x) :
    ∃ Q : X → ℝ, Continuous Q ∧ Q =ᶠ[𝓝 0] q := by
  obtain ⟨s,hs,hclosed,hsq⟩ := exists_mem_nhds_isClosed_subset hq
  let e : C(s,ℝ) := ⟨fun x => q x,continuousOn_iff_continuous_domRestrict.mp
    (show ContinuousOn q s from fun x hx => (hsq hx).continuousWithinAt)⟩
  obtain ⟨Q,hQ⟩ := e.exists_restrict_eq hclosed
  exact ⟨Q,Q.continuous,Filter.mem_of_superset hs (fun x hx => (show Q x = q x from congrArg (fun F : C(s,ℝ) => F ⟨x,hx⟩) hQ))⟩

/-- A denominator bounded below by a power of the norm requires only one
approximation, of one order higher. The error quotient then tends to zero. -/
private theorem divides_of_lowerBound {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    {k : ℕ} (lower : LowerBound g k) (approx : Approximates f g) : DividesNear f g := by
  obtain ⟨c,hc,hlo⟩ := lower
  obtain ⟨C,h,hC,ha,he⟩ := approx k
  have hh : Continuous h := continuousOn_univ.mp ha.continuousOn
  let R (x : X) := (f x - h x * g x) / g x
  have e0 : f 0 - h 0 * g 0 = 0 := abs_nonpos_iff.mp (by simpa using he 0)
  have R0 : R 0 = 0 := by simp [R,e0]
  have bound : ∀ᶠ x in 𝓝 (0:X), ‖R x‖ ≤ (C/c) * ‖x‖ := by
    filter_upwards [hlo] with x hx
    by_cases hz : x = 0
    · simp [hz,R0]
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hz
    have hd : 0 < c * ‖x‖^k := by positivity
    calc
      ‖R x‖ = |f x-h x*g x| / |g x| := by simp [R,Real.norm_eq_abs]
      _ ≤ (C * ‖x‖^(k+1))/(c * ‖x‖^k) := div_le_div₀ (by positivity) (he x) hd hx
      _ = (C/c) * ‖x‖ := by rw [pow_succ]; field_simp
  have Rc : ContinuousAt R 0 := by
    rw [ContinuousAt,R0,tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun x => norm_nonneg (R x))) bound
    simpa using ((continuous_norm.const_mul (C/c)).tendsto (0:X))
  have nz (x : X) (hx : c * ‖x‖^k ≤ |g x|) (h0 : x ≠ 0) : g x ≠ 0 := by
    have hn := norm_pos_iff.mpr h0
    exact abs_pos.mp (lt_of_lt_of_le (by positivity) hx)
  have ct : ∀ᶠ x in 𝓝 (0:X), ContinuousAt (fun y => h y + R y) x := by
    filter_upwards [hlo] with x hx
    apply hh.continuousAt.add
    by_cases h0 : x = 0
    · simpa [h0] using Rc
    · exact (hf.sub (hh.mul hg)).continuousAt.div hg.continuousAt (nz x hx h0)
  obtain ⟨Q,cQ,eqQ⟩ := extendGerm _ ct
  refine ⟨Q,cQ,?_⟩
  filter_upwards [eqQ,hlo] with x hx hl
  rw [hx]
  by_cases h0 : x=0
  · subst x; rw [R0,add_zero]; linarith
  · dsimp [R]; field_simp [nz x hl h0]; ring


private theorem lowerBound_real {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0)
    (hn : ¬ ∀ᶠ t in 𝓝 0, g t = 0) : ∃ k, LowerBound g k := by
  have ord := mt analyticOrderAt_eq_top.mp hn
  let k := analyticOrderNatAt g 0
  have ek : analyticOrderAt g 0 = k := (Nat.cast_analyticOrderNatAt ord).symm
  obtain ⟨u,hu,h0,eqn⟩ := hg.analyticOrderAt_eq_natCast.mp ek
  have hp : 0 < |u 0| := abs_pos.mpr h0
  have lo : ∀ᶠ t in 𝓝 0, |u 0|/2 < |u t| :=
    hu.continuousAt.abs.tendsto.eventually (lt_mem_nhds (by linarith))
  refine ⟨k,|u 0|/2,by positivity,?_⟩
  filter_upwards [lo,eqn] with t ht et
  rw [et]
  simp only [sub_zero,smul_eq_mul,abs_mul,abs_pow,Real.norm_eq_abs]
  calc
    |u 0| / 2 * |t| ^ k ≤ |u t| * |t| ^ k := by gcongr
    _ = _ := mul_comm _ _

/-- A flat real analytic germ in one real variable vanishes near zero. -/
private theorem flat_real {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (flat : ∀ n : ℕ, ∃ C : ℝ, ∀ᶠ t in 𝓝 0, |f t| ≤ C*‖t‖^(n+1)) :
    ∀ᶠ t in 𝓝 0, f t = 0 := by
  by_contra hn
  obtain ⟨k,c,hc,hl⟩ := lowerBound_real hf hn
  obtain ⟨C,hC⟩ := flat k
  have small : ∀ᶠ t : ℝ in 𝓝 0, C*‖t‖ < c :=
    ((continuous_norm.const_mul C).tendsto (0:ℝ)).eventually (gt_mem_nhds (by simpa using hc))
  have impossible : ∀ᶠ t in 𝓝[>] (0:ℝ), False := by
    filter_upwards [hl.filter_mono nhdsWithin_le_nhds,hC.filter_mono nhdsWithin_le_nhds,
      small.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t h1 h2 h3 ht
    have ht' : 0 < t := ht
    have powpos : 0 < ‖t‖^k := pow_pos (norm_pos_iff.mpr ht'.ne') _
    have contra := mul_lt_mul_of_pos_right h3 powpos
    rw [pow_succ] at h2
    nlinarith only [h1,h2,contra]
  exact impossible.exists.elim (fun _ => id)

private theorem real_division {f g : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    (hg : AnalyticOnNhd ℝ g univ) (ha : Approximates f g) : DividesNear f g := by
  by_cases hz : ∀ᶠ t in 𝓝 0, g t = 0
  · have van := flat_real (hf 0 trivial) (fun n => by
      obtain ⟨C,h,_,_,he⟩ := ha n
      exact ⟨C,hz.mono (fun t ht => by simpa [ht] using he t)⟩)
    exact ⟨fun _ => 0,continuous_const,van.mono (fun _ h => by simpa using h)⟩
  · obtain ⟨k,hl⟩ := lowerBound_real (hg 0 trivial) hz
    exact divides_of_lowerBound (continuousOn_univ.mp hf.continuousOn)
      (continuousOn_univ.mp hg.continuousOn) hl ha


/-- Approximation to all orders pulls back along any bounded linear map. -/
private theorem pullApprox {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f g : X → ℝ} (ha : Approximates f g) (T : Y →L[ℝ] X) :
    Approximates (f ∘ T) (g ∘ T) := by
  intro n
  obtain ⟨C,h,hC,hA,he⟩ := ha n
  refine ⟨C * (‖T‖+1)^(n+1),h ∘ T,by positivity,fun x _ => (hA _ trivial).comp (T.analyticAt x),?_⟩
  intro x
  have ht : ‖T x‖ ≤ (‖T‖+1)*‖x‖ :=
    (T.le_opNorm x).trans (by nlinarith [norm_nonneg x])
  calc
    _ ≤ C*‖T x‖^(n+1) := he (T x)
    _ ≤ C*((‖T‖+1)*‖x‖)^(n+1) := by gcongr
    _ = _ := by rw [mul_pow]; ring

private theorem real_equiv {f g : X → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    (hg : AnalyticOnNhd ℝ g univ) (ha : Approximates f g) (e : X ≃L[ℝ] ℝ) :
    DividesNear f g := by
  let T := e.symm.toContinuousLinearMap
  obtain ⟨q,cq,eqn⟩ := real_division
    (f := f ∘ T) (g := g ∘ T) (fun x _ => (hf _ trivial).comp (T.analyticAt x))
    (fun x _ => (hg _ trivial).comp (T.analyticAt x)) (pullApprox ha T)
  refine ⟨q ∘ e,cq.comp e.continuous,?_⟩
  have tend : Tendsto e (𝓝 0) (𝓝 0) := by simpa using e.continuous.tendsto 0
  simpa [T,Function.comp_def] using tend.eventually eqn

private theorem ray_zero {f g : X → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    (ha : Approximates f g) (x : X) (hz : ∀ᶠ t : ℝ in 𝓝 0, g (t • x) = 0) : f x = 0 := by
  let T : ℝ →L[ℝ] X := (ContinuousLinearMap.id ℝ ℝ).smulRight x
  have Af : AnalyticOnNhd ℝ (f ∘ T) univ := fun t _ => (hf _ trivial).comp (T.analyticAt t)
  have A := pullApprox ha T
  have van := flat_real (Af 0 trivial) (fun n => by
    obtain ⟨C,h,_,_,he⟩ := A n
    refine ⟨C,hz.mono (fun t ht => ?_)⟩
    have hg : g (T t) = 0 := ht
    simpa [hg] using he t)
  have all := Af.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ (0:ℝ)) van (Set.mem_univ (1:ℝ))
  simpa [T,Function.comp_def] using all

private theorem zero_germ {f g : X → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    (ha : Approximates f g) (hz : ∀ᶠ x in 𝓝 0, g x = 0) : DividesNear f g := by
  refine ⟨fun _ => 0,continuous_const,Eventually.of_forall (fun x => ?_)⟩
  have t : Tendsto (fun t : ℝ => t • x) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => t • x) from continuous_id.smul continuous_const).tendsto (0:ℝ)
  simpa using ray_zero hf ha x (t.eventually hz)


/-- A regular linear factor can have a whole hyperplane of zeros.
The quotient by that factor is the integral of a directional derivative. -/
private theorem divideLinear {f : X → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    (L : X →L[ℝ] ℝ) (v : X) (hv : L v = 1) (zeros : ∀ x, L x = 0 → f x = 0) :
    ∃ q : X → ℝ, Continuous q ∧ ∀ x, f x = q x * L x := by
  let P (x : X) := x - (L x) • v
  let path (x : X) (t : ℝ) := P x + t • ((L x) • v)
  let D (x : X) (t : ℝ) := fderiv ℝ f (path x t) v
  have hP : Continuous P := continuous_id.sub (L.continuous.smul continuous_const)
  have hp : Continuous path.uncurry := by
    change Continuous (fun p : X × ℝ => P p.1 + p.2 • (L p.1 • v))
    fun_prop
  have df := (hf.contDiff (n := 1)).continuous_fderiv_apply (by norm_num)
  have hd : Continuous D.uncurry := df.comp (hp.prodMk (continuous_const (y := v)))
  refine ⟨fun x => ∫ t in (0:ℝ)..1, D x t,
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hd 0 1,?_⟩
  intro x
  have kernel : L (P x) = 0 := by simp [P,hv]
  have der (t : ℝ) : HasDerivAt (fun t => f (path x t)) (L x * D x t) t := by
    have hpath : HasDerivAt (path x) ((L x) • v) t := by
      simpa [path] using (((hasDerivAt_id t).smul_const ((L x) • v)).const_add (P x))
    convert! ((hf _ trivial).differentiableAt.hasFDerivAt.comp_hasDerivAt t hpath) using 1
    simp [D,smul_eq_mul]
  have dt : Continuous (D x) := hd.comp (continuous_const.prodMk continuous_id)
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (fun t _ => der t) ((dt.const_mul (L x)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at ft
  simpa [path,P,zeros _ kernel,mul_comm] using ft.symm

private def LinearGerm (g : X → ℝ) : Prop :=
  ∃ (L : X →L[ℝ] ℝ) (v : X) (u : X → ℝ), L v = 1 ∧ Continuous u ∧ u 0 ≠ 0 ∧
    ∀ᶠ x in 𝓝 0, g x = u x * L x

private theorem linear_germ {f g : X → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    (ha : Approximates f g) (hl : LinearGerm g) : DividesNear f g := by
  obtain ⟨L,v,u,hv,hu,hu0,he⟩ := hl
  have zeros (x : X) (hx : L x = 0) : f x = 0 := by
    apply ray_zero hf ha
    have ht : Tendsto (fun t : ℝ => t • x) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun t : ℝ => t • x) from continuous_id.smul continuous_const).tendsto (0:ℝ)
    filter_upwards [ht.eventually he] with t h
    simpa [hx] using h
  obtain ⟨q,hq,eqn⟩ := divideLinear hf L v hv zeros
  have nz := hu.continuousAt.eventually_ne hu0
  obtain ⟨Q,cQ,eqQ⟩ := extendGerm (fun x => q x / u x)
    (nz.mono (fun _ hn => hq.continuousAt.div hu.continuousAt hn))
  refine ⟨Q,cQ,?_⟩
  filter_upwards [eqQ,he,nz] with x h1 h2 h3
  rw [h1,h2,eqn x]
  field_simp


private def QuotientLimits (f g : X → ℝ) : Prop :=
  ∀ᶠ y in 𝓝 (0:X), g y = 0 →
    ∃ a : ℝ, Tendsto (fun x => f x / g x) (𝓝[{x | g x ≠ 0}] y) (𝓝 a)

private theorem divides_of_limits {f g : X → ℝ} (hf : Continuous f)
    (hg : AnalyticOnNhd ℝ g univ) (hn : ¬ ∀ᶠ x in 𝓝 0, g x = 0)
    (limits : QuotientLimits f g) : DividesNear f g := by
  let D := {x | g x ≠ 0}
  have dense : Dense D := by
    apply dense_iff_inter_open.mpr
    intro U hU hne
    by_contra missing
    obtain ⟨u,hu⟩ := hne
    have germ : g =ᶠ[𝓝 u] 0 := (show ∀ᶠ x in 𝓝 u, x ∈ U from hU.mem_nhds hu).mono (fun x hx => by
      by_contra hx'
      exact missing ⟨x,hx,hx'⟩)
    have van := hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ u) germ
    exact hn (Eventually.of_forall (fun x => van (mem_univ x)))
  let incl := dense.isDenseEmbedding_val.isDenseInducing
  let r (z : D) := f z / g z
  let q := incl.extend r
  have cg : Continuous g := continuousOn_univ.mp hg.continuousOn
  have cr : Continuous r := (hf.comp continuous_subtype_val).div (cg.comp continuous_subtype_val) (fun z => z.property)
  have localLim : ∀ᶠ y in 𝓝 (0:X), ∃ a, Tendsto r (comap ((↑) : D → X) (𝓝 y)) (𝓝 a) := by
    filter_upwards [limits] with y hy
    by_cases hz : g y = 0
    · obtain ⟨a,ha⟩ := hy hz
      refine ⟨a,ha.comp ?_⟩
      change map ((↑) : D → X) (comap ((↑) : D → X) (𝓝 y)) ≤ 𝓝[D] y
      simp [Filter.map_comap,nhdsWithin]
    · refine ⟨r ⟨y,hz⟩,?_⟩
      exact incl.nhds_eq_comap ⟨y,hz⟩ ▸ cr.tendsto ⟨y,hz⟩
  have ct : ∀ᶠ y in 𝓝 (0:X), ContinuousAt q y :=
    localLim.eventually_nhds.mono (fun _ h => incl.continuousAt_extend h)
  obtain ⟨Q,cQ,eQ⟩ := extendGerm q ct
  refine ⟨Q,cQ,?_⟩
  filter_upwards [eQ.eventually_nhds] with y hy
  have : (𝓝[D] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (dense y)
  apply tendsto_nhds_unique_of_eventuallyEq (hf.continuousAt.continuousWithinAt (s := D))
    ((cQ.mul cg).continuousAt.continuousWithinAt (s := D))
  filter_upwards [hy.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x he hx
  have hext : q x = r ⟨x,hx⟩ := incl.extend_eq cr ⟨x,hx⟩
  change f x = Q x * g x
  rw [he,hext]
  exact (div_mul_cancel₀ (f x) hx).symm


/-- In a first-countable domain, failure of a limit can be witnessed by
two sequences for which no single limiting value works. -/
private theorem twoSequences {Y : Type*} (F : Filter Y) [F.IsCountablyGenerated]
    (r : Y → ℝ) (hn : ¬ ∃ a, Tendsto r F (𝓝 a)) :
    ∃ s t : ℕ → Y, Tendsto s atTop F ∧ Tendsto t atTop F ∧
      ¬ ∃ a, Tendsto (r ∘ s) atTop (𝓝 a) ∧ Tendsto (r ∘ t) atTop (𝓝 a) := by
  have : F.NeBot := ⟨fun h => hn ⟨0,by simp [h]⟩⟩
  obtain ⟨s,hs⟩ := F.exists_seq_tendsto
  by_cases lim : ∃ a, Tendsto (r ∘ s) atTop (𝓝 a)
  · obtain ⟨a,ha⟩ := lim
    have bad : ¬ Tendsto r F (𝓝 a) := fun h => hn ⟨a,h⟩
    rw [Filter.tendsto_iff_seq_tendsto] at bad
    push Not at bad
    obtain ⟨t,ht,nt⟩ := bad
    exact ⟨s,t,hs,ht,fun ⟨b,hb,htb⟩ => nt ((tendsto_nhds_unique ha hb).symm ▸ htb)⟩
  · exact ⟨s,s,hs,hs,fun ⟨a,ha,_⟩ => lim ⟨a,ha⟩⟩

private theorem small_metric (Y : Type*) [MetricSpace Y] [TopologicalSpace.SeparableSpace Y]
    [Nonempty Y] : Small.{0} Y := by
  let f (x : Y) (n : ℕ) := dist x (TopologicalSpace.denseSeq Y n)
  apply small_of_injective (f := f)
  intro x y h
  have eqn : (fun z : Y => dist x z) = fun z => dist y z :=
    (TopologicalSpace.denseRange_denseSeq Y).equalizer (by fun_prop) (by fun_prop) h
  exact (show y = x by simpa using (congrFun eqn x).symm).symm

private def SmallDivision : Prop :=
  ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace Y] (f g : Y → ℝ), AnalyticOnNhd ℝ f univ →
    AnalyticOnNhd ℝ g univ → Approximates f g → DividesNear f g

private theorem separable_division [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (solve : SmallDivision) {f g : X → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    (hg : AnalyticOnNhd ℝ g univ) (ha : Approximates f g) : DividesNear f g := by
  let := small_metric X
  let e : Shrink.{0} X ≃L[ℝ] X := Shrink.continuousLinearEquiv ℝ X
  let : CompleteSpace (Shrink.{0} X) := (completeSpace_congr (e := e.toEquiv) e.isUniformEmbedding).mpr inferInstance
  let : TopologicalSpace.SeparableSpace (Shrink.{0} X) := e.symm.surjective.denseRange.separableSpace e.symm.continuous
  let T := e.toContinuousLinearMap
  obtain ⟨q,cq,eqn⟩ := solve (Shrink.{0} X) (f ∘ T) (g ∘ T)
    (fun z _ => (hf _ trivial).comp (T.analyticAt z)) (fun z _ => (hg _ trivial).comp (T.analyticAt z))
    (pullApprox ha T)
  refine ⟨q ∘ e.symm,cq.comp e.symm.continuous,?_⟩
  have t : Tendsto e.symm (𝓝 0) (𝓝 0) := by simpa using e.symm.continuous.tendsto 0
  simpa [T,Function.comp_def] using t.eventually eqn


/-- Every failure of the local quotient has a separable witness. Take a
sequence of bad points approaching the origin and two sequences exposing the
failure at each point. Their closed real span contains all the witnesses. -/
private theorem all_of_small [CompleteSpace X] (solve : SmallDivision) {f g : X → ℝ}
    (hf : AnalyticOnNhd ℝ f univ) (hg : AnalyticOnNhd ℝ g univ) (ha : Approximates f g) :
    DividesNear f g := by
  classical
  by_cases hz : ∀ᶠ x in 𝓝 0, g x = 0
  · exact zero_germ hf ha hz
  apply divides_of_limits (continuousOn_univ.mp hf.continuousOn) hg hz
  by_contra hn
  let D := {x | g x ≠ 0}
  let r (x : X) := f x / g x
  have bad : ∃ᶠ y in 𝓝 (0:X), ¬ (g y = 0 → ∃ a, Tendsto r (𝓝[D] y) (𝓝 a)) := by
    simpa only [Filter.Frequently,not_not,D,r,QuotientLimits] using hn
  obtain ⟨y,hy,hbad⟩ := exists_seq_forall_of_frequently bad
  have fail (n : ℕ) : ¬ ∃ a, Tendsto r (𝓝[D] (y n)) (𝓝 a) := fun h => hbad n (fun _ => h)
  choose s t hs ht no_common using fun n : ℕ => twoSequences _ r (fail n)
  let points : Set X := range y ∪ ⋃ n, range (s n) ∪ range (t n)
  have count : points.Countable := (countable_range y).union
    (countable_iUnion fun n => (countable_range (s n)).union (countable_range (t n)))
  let W := (Submodule.span ℝ points).topologicalClosure
  have toW {x : X} (hx : x ∈ points) : x ∈ W :=
    (Submodule.span ℝ points).le_topologicalClosure (Submodule.subset_span hx)
  let Y (n : ℕ) : W := ⟨y n,toW (Or.inl ⟨n,rfl⟩)⟩
  have inS (n j : ℕ) : s n j ∈ W := toW (Or.inr (mem_iUnion.mpr ⟨n,Or.inl ⟨j,rfl⟩⟩))
  have inT (n j : ℕ) : t n j ∈ W := toW (Or.inr (mem_iUnion.mpr ⟨n,Or.inr ⟨j,rfl⟩⟩))
  let : CompleteSpace W := (Submodule.span ℝ points).isClosed_topologicalClosure.isComplete.completeSpace_coe
  let : TopologicalSpace.SeparableSpace W :=
    (count.isSeparable.span (R := ℝ)).closure.separableSpace
  let K := W.subtypeL
  obtain ⟨q,cq,eqn⟩ := separable_division (f := f ∘ K) (g := g ∘ K) solve
    (fun w _ => (hf _ trivial).comp (K.analyticAt w)) (fun w _ => (hg _ trivial).comp (K.analyticAt w))
    (pullApprox ha K)
  have ty : Tendsto Y atTop (𝓝 0) := tendsto_subtype_rng.mpr hy
  obtain ⟨n,hn⟩ := (ty.eventually eqn.eventually_nhds).exists
  have conv (a : ℕ → X) (sub : ∀ j, a j ∈ W) (ta : Tendsto a atTop (𝓝[D] (y n))) :
      Tendsto (r ∘ a) atTop (𝓝 (q (Y n))) := by
    let A (j : ℕ) : W := ⟨a j,sub j⟩
    have tA : Tendsto A atTop (𝓝 (Y n)) := tendsto_subtype_rng.mpr (ta.mono_right nhdsWithin_le_nhds)
    apply (cq.continuousAt.tendsto.comp tA).congr'
    filter_upwards [tA.eventually hn,ta.eventually self_mem_nhdsWithin] with j eqj hj
    change f (a j) = q (A j) * g (a j) at eqj
    exact ((div_eq_iff (show g (a j) ≠ 0 from hj)).mpr eqj).symm
  exact no_common n ⟨q (Y n),conv _ (inS n) (hs n),conv _ (inT n) (ht n)⟩



private def RegularCase (g : X → ℝ) : Prop :=
  Nonempty (X ≃L[ℝ] ℝ) ∨ (∀ᶠ x in 𝓝 0, g x = 0) ∨ (∃ k, LowerBound g k) ∨ LinearGerm g

/-- These cases admit a continuous quotient. This includes an isolated zero of
finite power type, and a hyperplane of zeros with a nonvanishing unit factor. -/
def H1 : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (f g : X → ℝ), AnalyticOnNhd ℝ f univ → AnalyticOnNhd ℝ g univ →
    (∀ n : ℕ, ∃ (C : ℝ) (h : X → ℝ), 0 < C ∧ AnalyticOnNhd ℝ h univ ∧
      ∀ x, |f x - h x * g x| ≤ C * ‖x‖^(n+1)) → (Nonempty (X ≃L[ℝ] ℝ) ∨ (∀ᶠ x in 𝓝 0, g x = 0) ∨
      (∃ (k : ℕ) (c : ℝ), 0 < c ∧ ∀ᶠ x in 𝓝 0, c * ‖x‖^k ≤ |g x|) ∨
      (∃ (L : X →L[ℝ] ℝ) (v : X) (u : X → ℝ), L v = 1 ∧ Continuous u ∧ u 0 ≠ 0 ∧
        ∀ᶠ x in 𝓝 0, g x = u x * L x)) → (∃ h : X → ℝ, Continuous h ∧ ∀ᶠ x in 𝓝 0, f x = h x * g x)

/-- At the remaining singular denominators, establish the scalar limits of f/g
at nearby zeros, approaching through the complement of the zero set. Along every
line the local division and vanishing conclusions are already available. -/
def H2 : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (f g : X → ℝ), AnalyticOnNhd ℝ f univ → AnalyticOnNhd ℝ g univ →
    (∀ n : ℕ, ∃ (C : ℝ) (h : X → ℝ), 0 < C ∧ AnalyticOnNhd ℝ h univ ∧
      ∀ x, |f x - h x * g x| ≤ C * ‖x‖^(n+1)) → ¬ (Nonempty (X ≃L[ℝ] ℝ) ∨ (∀ᶠ x in 𝓝 0, g x = 0) ∨
      (∃ (k : ℕ) (c : ℝ), 0 < c ∧ ∀ᶠ x in 𝓝 0, c * ‖x‖^k ≤ |g x|) ∨
      (∃ (L : X →L[ℝ] ℝ) (v : X) (u : X → ℝ), L v = 1 ∧ Continuous u ∧ u 0 ≠ 0 ∧
        ∀ᶠ x in 𝓝 0, g x = u x * L x)) →
    (∀ x : X, ∃ h : ℝ → ℝ, Continuous h ∧ ∀ᶠ t in 𝓝 0, f (t • x) = h t * g (t • x)) →
    (∀ x : X, (∀ᶠ t : ℝ in 𝓝 0, g (t • x) = 0) → f x = 0) → ∀ᶠ y in 𝓝 (0:X), g y = 0 →
      ∃ a : ℝ, Tendsto (fun x => f x / g x) (𝓝[{x | g x ≠ 0}] y) (𝓝 a)

theorem regular_cases : H1 := by
  intro X _ _ _ _ f g hf hg ha cases
  rcases cases with e | hz | ⟨k,hl⟩ | hL
  · exact real_equiv hf hg ha e.some
  · exact zero_germ hf ha hz
  · exact divides_of_lowerBound (continuousOn_univ.mp hf.continuousOn)
      (continuousOn_univ.mp hg.continuousOn) hl ha
  · exact linear_germ hf ha hL

private theorem assemble : H1 → H2 → SmallDivision := by
  intro solved remaining X _ _ _ _ f g hf hg ha
  by_cases reg : RegularCase g
  · exact solved X f g hf hg ha reg
  · have line (x : X) :
        DividesNear (fun t : ℝ => f (t • x)) (fun t : ℝ => g (t • x)) := by
      let T : ℝ →L[ℝ] X := (ContinuousLinearMap.id ℝ ℝ).smulRight x
      exact real_division (f := f ∘ T) (g := g ∘ T)
        (fun t _ => (hf _ trivial).comp (T.analyticAt t))
        (fun t _ => (hg _ trivial).comp (T.analyticAt t)) (pullApprox ha T)
    exact divides_of_limits (continuousOn_univ.mp hf.continuousOn) hg
      (fun hz => reg (Or.inr (Or.inl hz)))
      (remaining X f g hf hg ha reg line (ray_zero hf ha))

theorem main : H1 → H2 → type_of% @OMA.S_mo_437819.main := by
  intro solved remaining X _ _ _ f g hf hg ha
  exact all_of_small (assemble solved remaining) hf hg ha

end OMA.R_mo_437819_R1
