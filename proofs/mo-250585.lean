import OMAStatements.S_mo_250585
import Mathlib

/-!
For the local positive estimate, the mean value inequality first controls
the uniform error on a compact slice. Induction gives higher derivatives,
and a smooth cutoff localizes the construction. Iterated primitives of
the absolute value produce the examples of every finite regularity order.
The forward uniqueness argument adapts the local proof for MO 429053.
-/
noncomputable section
namespace SharpSaddle
open OMA.S_mo_250585
section ProfilePart
open Set Filter MeasureTheory
open scoped Topology


theorem primitive_has (f : ℝ → ℝ) (hf : Continuous f) (x : ℝ) :
    HasDerivAt (fun x => ∫ t in (0:ℝ)..x, f t) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem smooth_profile (k : ℕ) : ContDiff ℝ k (profile k) := by
  induction k with
  | zero => exact contDiff_zero.mpr continuous_abs
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    have hd (x) : HasDerivAt (profile (k+1)) (profile k x) x := primitive_has _ ih.continuous x
    exact ⟨fun x => (hd x).differentiableAt,by simp,by simpa only [funext fun x => (hd x).deriv] using ih⟩

theorem has_profile (k : ℕ) (x : ℝ) : HasDerivAt (profile (k+1)) (profile k x) x :=
  primitive_has _ (smooth_profile k).continuous x

theorem scale_profile (k : ℕ) (c x : ℝ) (hc : 0 ≤ c) :
    profile k (c*x) = c^(k+1)*profile k x := by
  induction k generalizing x with
  | zero => simp [profile,abs_mul,abs_of_nonneg hc]
  | succ k ih =>
    have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := x) (profile k) c
    simp only [smul_eq_mul, mul_zero] at h
    change (∫ t in (0:ℝ)..c*x, profile k t) = c^(k+1+1)*(∫ t in (0:ℝ)..x, profile k t)
    rw [← h]
    simp_rw [ih]
    rw [intervalIntegral.integral_const_mul]
    ring

theorem zero_profile (k : ℕ) : profile k 0 = 0 := by
  cases k <;> simp [profile]

theorem iter_profile (l m : ℕ) : iteratedDeriv l (profile (l+m)) = profile m := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [iteratedDeriv_succ',show l+1+m=(l+m)+1 by omega,funext fun x => (has_profile (l+m) x).deriv,ih]

theorem fails (k : ℕ) : ¬ ContDiffAt ℝ (k+1 : ℕ) (profile k) 0 := by
  induction k with
  | zero =>
    intro h
    exact not_differentiableAt_abs_zero (h.differentiableAt (by simp))
  | succ k ih =>
    intro h
    apply ih
    rw [← funext fun x => (has_profile k x).deriv]
    exact h.derivWithin (by simp)

theorem jet (l m : ℕ) (z : ℝ) :
    (fun ν : ℝ => iteratedDeriv l (fun x => profile (l+m) (x-ν*z)) 0) =
      fun ν => profile m (-(ν*z)) := by
  funext ν
  simp only [iteratedDeriv_comp_sub_const,iter_profile,zero_sub]

theorem fails_jet (l m : ℕ) (z : ℝ) (hz : z ≠ 0) :
    ¬ ContDiffAt ℝ (m+1 : ℕ) (fun ν : ℝ =>
      iteratedDeriv l (fun x => profile (l+m) (x-ν*z)) 0) 0 := by
  rw [jet]
  intro bad
  have inv : ContDiffAt ℝ (m+1 : ℕ) (fun t : ℝ => -t/z) 0 := by fun_prop
  have hz0 : -(0:ℝ)/z = 0 := by simp
  have bad' : ContDiffAt ℝ (m+1 : ℕ) (fun ν : ℝ => profile m (-(ν*z))) (-(0:ℝ)/z) := by simpa only [hz0] using bad
  have comp := bad'.comp 0 inv
  apply fails m
  convert comp using 1
  funext t
  simp [Function.comp_def,hz]

end ProfilePart

section FlowPart
open Set Filter Metric
open scoped Topology








theorem graph_smooth (k : ℕ) : ContDiff ℝ k (fun p : ℝ × (ℝ × ℝ) => graph k p.1 p.2) :=
  (smooth_profile k).comp (by fun_prop)

theorem field_smooth (k : ℕ) : ContDiff ℝ k (fun p : ℝ × State => field k p.1 p.2) := by
  have hh : ContDiff ℝ k (fun p : ℝ × State => graph k p.1 p.2.1) :=
    (graph_smooth k).comp (by fun_prop : ContDiff ℝ k (fun p : ℝ × State => (p.1,p.2.1)))
  unfold field
  fun_prop

theorem field_slice (k : ℕ) (ν : ℝ) : ContDiff ℝ k (field k ν) :=
  (field_smooth k).comp (by fun_prop : ContDiff ℝ k (fun p : State => (ν,p)))

theorem orbit_zero (k : ℕ) (ν : ℝ) (p : State) : orbit k ν p 0 = p := by
  simp [orbit]

theorem orbit_has (k : ℕ) (ν : ℝ) (p : State) (t : ℝ) :
    HasDerivAt (orbit k ν p) (field k ν (orbit k ν p t)) t := by
  let a := graph k ν p.1
  let c := Real.exp (-t)
  have hc : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-c) t := by
    simpa [c, Function.comp_def] using ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg' t))
  have hs : graph k ν (c*p.1.1,c*p.1.2) = c^(k+1)*a := by
    simpa only [a,graph,← mul_sub, mul_left_comm ν c] using scale_profile k c (p.1.1-ν*p.1.2) (Real.exp_pos _).le
  have h := ((hc.mul_const p.1.1).prodMk (hc.mul_const p.1.2)).prodMk
    (((Real.hasDerivAt_exp t).mul_const (p.2-a)).add ((hc.pow (k+1)).mul_const a))
  apply h.congr_deriv
  change ((_,_),_) = ((-(c*p.1.1),-(c*p.1.2)),Real.exp t*(p.2-a)+c^(k+1)*a-(k+2:ℝ)*graph k ν (c*p.1.1,c*p.1.2))
  rw [hs]
  simp only [Nat.add_sub_cancel, Nat.cast_add,Nat.cast_one,pow_succ]
  apply Prod.ext
  · apply Prod.ext <;> dsimp <;> ring
  · dsimp [c]; ring

theorem stable_orbit (k : ℕ) (ν : ℝ) (p : State) :
    Tendsto (orbit k ν p) atTop (𝓝 0) ↔ p.2 = graph k ν p.1 := by
  let a := graph k ν p.1
  have c := Real.tendsto_exp_neg_atTop_nhds_zero
  have c1 : Tendsto (fun t : ℝ => Real.exp (-t)*p.1.1) atTop (𝓝 0) := by simpa using c.mul_const p.1.1
  have c2 : Tendsto (fun t : ℝ => Real.exp (-t)*p.1.2) atTop (𝓝 0) := by simpa using c.mul_const p.1.2
  have c3 : Tendsto (fun t : ℝ => (Real.exp (-t))^(k+1)*a) atTop (𝓝 0) := by simpa using (c.pow (k+1)).mul_const a
  constructor
  · intro ht
    have h := (continuous_snd.tendsto (0 : State)).comp ht
    change Tendsto (fun t : ℝ => Real.exp t*(p.2-a)+(Real.exp (-t))^(k+1)*a) atTop (𝓝 0) at h
    have hu : Tendsto (fun t : ℝ => Real.exp t*(p.2-a)) atTop (𝓝 0) := by simpa using h.sub c3
    have hp : Tendsto (fun _ : ℝ => p.2-a) atTop (𝓝 0) := by
      convert c.mul hu using 1
      · funext t
        rw [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
      · simp
    exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hp)
  · intro hp
    change p.2 = a at hp
    have eq : orbit k ν p = fun t => ((Real.exp (-t)*p.1.1,Real.exp (-t)*p.1.2),Real.exp (-t)^(k+1)*a) := by
      funext t
      simp only [orbit,show graph k ν p.1 = a from rfl,hp,sub_self,mul_zero,zero_add]
    rw [eq]
    exact ((c1.prodMk_nhds c2).prodMk_nhds c3)

end FlowPart

section SaddlePart
open Set Filter Metric
open scoped Topology




theorem at_origin (k : ℕ) (ν : ℝ) :
    field (k+1) ν 0 = 0 ∧ HasFDerivAt (field (k+1) ν) linearPart 0 := by
  have hh : HasDerivAt (profile (k+1)) 0 0 := by simpa only [zero_profile] using has_profile k 0
  let L : State →L[ℝ] ℝ := ((ContinuousLinearMap.fst ℝ ℝ ℝ)-
    ν • (ContinuousLinearMap.snd ℝ ℝ ℝ)).comp (ContinuousLinearMap.fst ℝ (ℝ×ℝ) ℝ)
  have he : L 0 = 0 := map_zero _
  have g : HasFDerivAt (fun p : State => graph (k+1) ν p.1) (0 : State →L[ℝ] ℝ) 0 := by
    have hh' : HasDerivAt (profile (k+1)) 0 (L 0) := by simpa only [he] using hh
    simpa [L,graph,Function.comp_def,smul_eq_mul] using hh'.hasFDerivAt.comp 0 L.hasFDerivAt
  have mp := ((ContinuousLinearMap.snd ℝ (ℝ×ℝ) ℝ).hasFDerivAt (x := (0:State))).sub (g.const_smul ((k+1:ℕ)+2:ℝ))
  have mh := ((ContinuousLinearMap.fst ℝ (ℝ×ℝ) ℝ).hasFDerivAt (x := (0:State))).neg.prodMk mp
  constructor
  · simp [field,graph,zero_profile]
  · change HasFDerivAt (fun x : State => (-x.1,x.2-((k+1:ℕ)+2:ℝ)*graph (k+1) ν x.1)) linearPart 0
    simpa [linearPart,smul_eq_mul] using mh

theorem uniqueForward {k : ℕ} (hk : 0 < k) {ν : ℝ} {u v : ℝ → State}
    (hu : ∀ t, HasDerivAt u (field k ν (u t)) t)
    (hv : ∀ t, HasDerivAt v (field k ν (v t)) t) (hz : u 0=v 0) (t : ℝ) (ht : 0 ≤ t) : u t=v t := by
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have cv : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  obtain ⟨A,hA⟩ := (isCompact_Icc (α:=ℝ) (a:=0) (b:=t)).bddAbove_image cu.norm.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_Icc (α:=ℝ) (a:=0) (b:=t)).bddAbove_image cv.norm.continuousOn
  let S := closedBall (0:State) (max A B)
  obtain ⟨K,hK⟩ := (field_slice k ν).contDiffOn.exists_lipschitzOnWith
    (by exact_mod_cast (Nat.ne_of_gt hk)) (convex_closedBall (0:State) (max A B)) (isCompact_closedBall _ _)
  have heq := ODE_solution_unique_of_mem_Icc_right (a:=0) (b:=t) (v:=fun _ => field k ν) (s:=fun _ => S)
    (fun _ _ => hK) cu.continuousOn (fun s _ => (hu s).hasDerivWithinAt)
    (fun s hs => by
      change dist (u s) 0 ≤ max A B
      rw [dist_zero_right]; exact (hA (Set.mem_image_of_mem _ (Ico_subset_Icc_self hs))).trans (le_max_left _ _))
    cv.continuousOn (fun s _ => (hv s).hasDerivWithinAt)
    (fun s hs => by
      change dist (v s) 0 ≤ max A B
      rw [dist_zero_right]; exact (hB (Set.mem_image_of_mem _ (Ico_subset_Icc_self hs))).trans (le_max_right _ _)) hz
  exact heq (Set.right_mem_Icc.mpr ht)

theorem full_stable {k : ℕ} (hk : 0 < k) (ν : ℝ) :
    stableSet k ν = {p : State | p.2 = graph k ν p.1} := by
  ext p
  constructor
  · rintro ⟨u,h0,hd,ht⟩
    apply (stable_orbit k ν p).mp
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t h
    exact uniqueForward hk hd (orbit_has k ν p) (h0.trans (orbit_zero k ν p).symm) t h
  · intro hp
    exact ⟨_,orbit_zero k ν p,orbit_has k ν p,(stable_orbit k ν p).mpr hp⟩
end SaddlePart

section CompactPart
open Set Filter Metric
open scoped Topology
universe uCompact
variable {E F W : Type uCompact} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

def evalBilinear : C(K,E →L[ℝ] F) →ₗ[ℝ] E →ₗ[ℝ] C(K,F) :=
  LinearMap.mk₂ ℝ (fun (A : C(K,E →L[ℝ] F)) (h : E) =>
    (⟨fun x => A x h,A.continuous.clm_apply continuous_const⟩ : C(K,F)))
    (by intro A B h; ext; rfl) (by intro c A h; ext; rfl)
    (by intro A g h; ext x; exact (A x).map_add _ _) (by intro c A h; ext x; exact (A x).map_smul c h)

theorem evalBound (A : C(K,E →L[ℝ] F)) (h : E) :
    ‖evalBilinear A h‖ ≤ 1 * ‖A‖ * ‖h‖ := by
  rw [one_mul]
  apply (ContinuousMap.norm_le (evalBilinear A h) (mul_nonneg (norm_nonneg A) (norm_nonneg h))).mpr
  intro x
  exact ((A x).le_opNorm h).trans (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm A x) (norm_nonneg _))

def evalFamily : C(K,E →L[ℝ] F) →L[ℝ] E →L[ℝ] C(K,F) :=
  LinearMap.mkContinuous₂ (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ) (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ)
    (E := C(K,E →L[ℝ] F)) (F := E) (G := C(K,F)) evalBilinear 1 evalBound

theorem familyDeriv (f : E → C(K,F)) (D : E → C(K,E →L[ℝ] F))
    (hD : Continuous D) (df : ∀ a x, HasFDerivAt (fun z => f z x) (D a x) a) (a : E) :
    HasFDerivAt f (evalFamily (D a)) a := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε he
  obtain ⟨δ,hd,hδ⟩ := (Metric.continuousAt_iff (α := E) (β := C(K,E →L[ℝ] F)) (f := D) (a := a)).mp (hD.continuousAt (x := a)) ε he
  filter_upwards [Metric.ball_mem_nhds (0:E) hd] with h hh
  have ha : a ∈ ball a δ := mem_ball_self hd
  have hb : a+h ∈ ball a δ := by simpa [mem_ball,dist_eq_norm] using hh
  apply (ContinuousMap.norm_le _ (mul_nonneg he.le (norm_nonneg h))).mpr
  intro x
  let g (z : E) := f z x - (D a x) z
  have d (z : E) : HasFDerivAt g (D z x - D a x) z :=
    (df z x).sub (D a x).hasFDerivAt
  have bd (z : E) (hz : z ∈ ball a δ) : ‖D z x-D a x‖ ≤ ε := by
    have hu := ContinuousMap.norm_coe_le_norm (D z-D a) x
    exact hu.trans ((dist_eq_norm (D z) (D a)) ▸ (hδ hz).le)
  have est := (convex_ball a δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (d z).hasFDerivWithinAt) bd ha hb
  change ‖f (a+h) x-f a x-D a x h‖ ≤ ε*‖h‖
  simpa only [g,map_add,add_sub_cancel_left,show f (a+h) x - (D a x a+D a x h) -
    (f a x-D a x a) = f (a+h) x-f a x-D a x h by abel] using est

/-- Restrict an arbitrary jointly Cᵐ function along compactly many fixed parameter slices. -/
theorem smooth_family (m : ℕ) {g : E × W → F} (hg : ContDiff ℝ m g)
    (i : C(K,W)) (f : E → C(K,F)) (hf : ∀ a x, f a x = g (a,i x)) : ContDiff ℝ m f := by
  induction m generalizing F with
  | zero =>
    apply contDiff_zero.mpr
    apply ContinuousMap.continuous_of_continuous_uncurry
    simpa only [Function.uncurry_def,Function.comp_def,hf] using
      hg.continuous.comp (continuous_fst.prodMk (i.continuous.comp continuous_snd))
  | succ m ih =>
    have hn : (m:WithTop ℕ∞)+1 ≤ (m+1:ℕ) := by simp
    let A : E × W → (E →L[ℝ] F) := fun z => (fderiv ℝ g z).comp (ContinuousLinearMap.inl ℝ E W)
    have hA : ContDiff ℝ m A := by
      exact (ContinuousLinearMap.compL ℝ E (E×W) F).flip (ContinuousLinearMap.inl ℝ E W)
        |>.contDiff.comp (hg.fderiv_right hn)
    let D (a : E) : C(K,E→L[ℝ] F) := ⟨fun x => A (a,i x),
      hA.continuous.comp (continuous_const.prodMk i.continuous)⟩
    have sD : ContDiff ℝ m D := ih (g := A) hA D (fun _ _ => rfl)
    have d (a : E) (x : K) : HasFDerivAt (fun z => f z x) (D a x) a := by
      have hh := (hg.differentiable (by simp)).differentiableAt (x := (a,i x))
      have di := (hasFDerivAt_id (𝕜 := ℝ) a).prodMk (hasFDerivAt_const (𝕜 := ℝ) (i x) a)
      change HasFDerivAt (fun z => f z x) ((fderiv ℝ g (a,i x)).comp (ContinuousLinearMap.inl ℝ E W)) a
      simpa only [hf,Function.comp_def,id_eq,ContinuousLinearMap.inl] using hh.hasFDerivAt.comp a di
    have hu (a : E) := familyDeriv f D sD.continuous d a
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun a => (hu a).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ f = fun a => evalFamily (D a) from funext fun a => (hu a).fderiv]
    exact (evalFamily (K := K) (E := E) (F := F)).contDiff.comp sD

end CompactPart

section JetsPart
open Set Filter
open scoped Topology ContDiff
universe uJets
variable {P X Y : Type uJets} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Every spatial Fréchet derivative is the restriction of the full derivative to spatial slots. -/
theorem spatial_id (l r : ℕ) {g : P × X → Y} (hg : ContDiff ℝ r g) (hl : l ≤ r) (a : P) (x : X) :
    iteratedFDeriv ℝ l (fun y => g (a,y)) x =
      (iteratedFDeriv ℝ l g (a,x)).compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ P X) := by
  let L := ContinuousLinearMap.inr ℝ P X
  let f (z : P × X) := g ((a,0)+z)
  have he : (fun y => g (a,y)) = f ∘ L := by ext y; simp [f,L,Function.comp_def,Prod.mk_add_mk]
  have hs : ContDiff ℝ r f := hg.comp (contDiff_const.add contDiff_id)
  rw [he,L.iteratedFDeriv_comp_right hs x (by exact_mod_cast hl)]
  simp [f,L,iteratedFDeriv_comp_add_left]

theorem spatial_smooth (l m r : ℕ) (hl : l+m ≤ r) {g : P×X → Y} (hg : ContDiff ℝ r g) :
    ContDiff ℝ m (fun z : P×X => iteratedFDeriv ℝ l (fun x => g (z.1,x)) z.2) := by
  let L := ContinuousLinearMap.inr ℝ P X
  let R := ContinuousMultilinearMap.compContinuousLinearMapL (F := Y) (fun _ : Fin l => L)
  have hj : ContDiff ℝ m (iteratedFDeriv ℝ l g) := hg.iteratedFDeriv_right (by exact_mod_cast show m+l ≤ r by omega)
  have hh : ContDiff ℝ m (fun z => R (iteratedFDeriv ℝ l g z)) := R.contDiff.comp hj
  convert hh using 1
  funext z
  exact spatial_id l r hg (by omega) z.1 z.2

theorem compact_spatial (l m r : ℕ) (hl : l+m ≤ r) {g : P×X → Y} (hg : ContDiff ℝ r g)
    {K : Type*} [TopologicalSpace K] [CompactSpace K] (i : C(K,X))
    (J : P → C(K, X [×l]→L[ℝ] Y))
    (hJ : ∀ a z, J a z = iteratedFDeriv ℝ l (fun x => g (a,x)) (i z)) :
    ContDiff ℝ m J :=
  smooth_family m (spatial_smooth l m r hl hg) i J hJ

theorem missing_spatial (l m : ℕ) (hk : 0 < l+m) (z : ℝ) (hz : z ≠ 0) :
    ¬ ContDiffAt ℝ (m+1 : ℕ) (fun ν : ℝ =>
      iteratedFDeriv ℝ l (graph (l+m) ν) (0,z)) 0 := by
  intro good
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin l => ℝ×ℝ) ℝ (fun _ => ((1,0):ℝ×ℝ))
  have ge := ev.contDiff.contDiffAt.comp 0 good
  apply fails_jet l m z hz
  convert ge using 1
  funext ν
  let L := ContinuousLinearMap.inl ℝ ℝ ℝ
  let f (p : ℝ×ℝ) := graph (l+m) ν ((0,z)+p)
  have g : ContDiff ℝ (l+m : ℕ) (graph (l+m) ν) :=
    (graph_smooth (l+m)).comp (contDiff_const.prodMk contDiff_id)
  have hs : ContDiff ℝ (l+m : ℕ) f := g.comp (contDiff_const.add contDiff_id)
  have he : (fun x => profile (l+m) (x-ν*z)) = f ∘ L := by ext x; simp [f,L,graph,Function.comp_def]
  rw [he,iteratedDeriv_eq_iteratedFDeriv,L.iteratedFDeriv_comp_right hs 0 (by exact_mod_cast Nat.le_add_right l m)]
  simp [f,L,ev,iteratedFDeriv_comp_add_left,Function.comp_def]

end JetsPart

section LocalPart
open Set Filter Metric Function
open scoped Topology ContDiff Manifold
universe uLocal
variable {P X Y : Type uLocal} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Every compact piece of a local graph admits a smooth Banach-valued jet representative
near the parameter of interest. -/
theorem local_compact_spatial (l m r : ℕ) (hl : l+m ≤ r)
    {g : P×X → Y} {Ω : Set (P×X)} (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ r g Ω)
    (a : P) (K : Set X) [CompactSpace ↥K] (hsub : ({a} : Set P) ×ˢ K ⊆ Ω) :
    ∃ (J : P → C(↥K,X [×l]→L[ℝ] Y)), ContDiff ℝ m J ∧
      ∀ᶠ b in 𝓝 a, ∀ x : K, J b x = iteratedFDeriv ℝ l (fun y => g (b,y)) x.val := by
  classical
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  let Z := ({a} : Set P) ×ˢ K
  have hc : IsCompact Z := isCompact_singleton.prod hK
  obtain ⟨δ,hd,hδ⟩ := hc.exists_cthickening_subset_open hΩ hsub
  obtain ⟨φ,hφ,_,hs,hone⟩ := exists_contMDiff_support_eq_eq_one_iff
    (n := (r:ℕ∞)) 𝓘(ℝ,P×X) (isOpen_thickening (δ := δ) (E := Z))
    (isClosed_cthickening (δ := δ/2) (E := Z)) (cthickening_subset_thickening' hd (half_lt_self hd) Z)
  let G (p : P×X) := φ p • g p
  have hG : ContDiff ℝ r G := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases h : p ∈ Ω
    · exact hφ.contDiff.contDiffAt.smul ((hg p h).contDiffAt (hΩ.mem_nhds h))
    · have hnot : p ∉ tsupport φ := by
        intro hp
        apply h
        apply hδ
        apply closure_thickening_subset_cthickening δ Z
        simpa [tsupport,hs] using hp
      apply (contDiffAt_const (c := (0:Y))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with y hy
      simp only [G,hy,Pi.zero_apply,zero_smul]
  let i : C(↥K,X) := ⟨Subtype.val,continuous_subtype_val⟩
  let J (b : P) : C(↥K,X [×l]→L[ℝ] Y) :=
    ⟨fun x => iteratedFDeriv ℝ l (fun y => G (b,y)) x.val,
      (spatial_smooth l m r hl hG).continuous.comp (continuous_const.prodMk continuous_subtype_val)⟩
  have jt : ContDiff ℝ m J := compact_spatial l m r hl hG i J (fun _ _ => rfl)
  obtain ⟨U,V,hU,hV,ha,hKV,hUV⟩ := generalized_tube_lemma (isCompact_singleton (x:=a)) hK
    (isOpen_thickening (δ := δ/2) (E := Z)) (self_subset_thickening (half_pos hd) Z)
  refine ⟨J,jt,?_⟩
  filter_upwards [hU.mem_nhds (ha (mem_singleton a))] with b hb
  intro x
  have he : (fun y => G (b,y)) =ᶠ[𝓝 x.val] (fun y => g (b,y)) := by
    filter_upwards [hV.mem_nhds (hKV x.property)] with y hy
    have hu := hone (b,y) |>.mp ((thickening_subset_cthickening (δ/2) Z) (hUV ⟨hb,hy⟩))
    simp [G,hu]
  have hwithin : (fun y => G (b,y)) =ᶠ[𝓝[Set.univ] x.val] (fun y => g (b,y)) := by simpa using he
  change iteratedFDeriv ℝ l (fun y => G (b,y)) x.val = _
  simpa only [iteratedFDerivWithin_univ] using hwithin.iteratedFDerivWithin_eq (𝕜 := ℝ) he.eq_of_nhds l

end LocalPart
end SharpSaddle
end

open OMA.S_mo_250585 SharpSaddle in
theorem OMA.solution : type_of% @OMA.S_mo_250585.main := by
  constructor
  · intro P X Y _ _ _ _ _ _ _ _ l m r h g Ω hΩ hg a K _ hsub
    exact local_compact_spatial l m r h hΩ hg a K hsub
  · intro l m h
    refine ⟨field_smooth _,graph_smooth _,?_,fun ν p => ⟨orbit_zero _ ν p,orbit_has _ ν p⟩,
      full_stable h,missing_spatial l m h⟩
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
    rw [hk]
    exact at_origin k
