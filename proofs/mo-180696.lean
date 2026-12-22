import OMAStatements.S_mo_180696
import Mathlib

/-!
Let J be integration from zero on the unit interval. The fundamental
theorem for absolutely continuous representatives identifies the graph
with the inverse of J composed with itself. Integration by parts shows
that the orthogonal complement of the range of J vanishes, and gives
the triangular integral kernel. Twice-integrated inputs from the unit
ball have uniformly bounded, uniformly Lipschitz representatives.
Arzelà–Ascoli gives compactness of the inverse. Powers of the coordinate
function show failure of symmetry and rule out any operator norm bound
for differentiation on the domain.
-/

noncomputable section
namespace OMA.S_mo_180696.Proof
open Set MeasureTheory Filter
open scoped Topology

instance prob : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩

def prim (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in 0..x, f t

theorem inside_ae : ∀ᵐ x ∂μ, x∈Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc

theorem ac_cont {u : ℝ → ℝ} (h : AC u) : ContinuousOn u (Icc 0 1) := by
  simpa [uIcc_of_le zero_le_one] using h.continuousOn

theorem integ (f : H) : IntervalIntegrable (f:ℝ→ℝ) volume 0 1 := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
  have h : IntegrableOn (f:ℝ→ℝ) (Icc 0 1) volume := (Lp.memLp f).integrable (by norm_num)
  exact h.mono_set Ioc_subset_Icc_self

theorem prim_ac {f : ℝ → ℝ} (h : IntervalIntegrable f volume 0 1) : AC (prim f) :=
  h.absolutelyContinuousOnInterval_intervalIntegral (by simp)

theorem prim_deriv {f : ℝ → ℝ} (h : IntervalIntegrable f volume 0 1) :
    ∀ᵐ x ∂μ, HasDerivAt (prim f) (f x) x := by
  apply (ae_restrict_iff' measurableSet_Icc).2
  filter_upwards [h.ae_hasDerivAt_integral] with x hx h1
  exact hx (by simpa [uIcc_of_le zero_le_one] using h1) 0 (by simp)

theorem prim_zero (f : ℝ → ℝ) : prim f 0=0 := by simp [prim]

theorem ac_unique {U V f : ℝ → ℝ} (u : AC U) (v : AC V) (h0 : U 0=V 0)
    (hu : ∀ᵐ x ∂μ, HasDerivAt U (f x) x) (hv : ∀ᵐ x ∂μ, HasDerivAt V (f x) x) :
    EqOn U V (Icc 0 1) := by
  have ha := (ae_restrict_iff' measurableSet_Icc).1 hu
  have hb := (ae_restrict_iff' measurableSet_Icc).1 hv
  obtain ⟨c,hc⟩ := (u.sub v).const_of_ae_hasDerivAt_zero (by
    filter_upwards [ha,hb] with x ha hb hx
    rw [uIcc_of_le zero_le_one] at hx
    simpa using (ha hx).sub (hb hx))
  have hz := hc 0 (by simp)
  intro x hx
  have hp := hc x (by simpa [uIcc_of_le zero_le_one] using hx)
  simp only [Pi.sub_apply] at hz hp
  linarith

theorem prim_congr {f g : ℝ → ℝ} (h : f =ᵐ[μ] g) : EqOn (prim f) (prim g) (Icc 0 1) := by
  intro x hx
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le hx.1]
  have hs : Ioc 0 x ⊆ Icc (0:ℝ) 1 := fun _ z => ⟨z.1.le,z.2.trans hx.2⟩
  exact ae_mono (Measure.restrict_mono hs le_rfl) h

theorem ac_eq_ae {f g : ℝ → ℝ} (h : EqOn f g (Icc 0 1)) : f =ᵐ[μ] g :=
  inside_ae.mono fun _ hx => h hx

theorem local_eq {f g : ℝ → ℝ} (h : EqOn f g (Icc 0 1)) :
    ∀ᵐ x ∂μ, f =ᶠ[𝓝 x] g := by
  have hn : ∀ᵐ x ∂μ, x≠0 ∧ x≠1 := by
    apply (ae_restrict_iff' measurableSet_Icc).2
    filter_upwards [show ∀ᵐ x : ℝ, x≠0 by simp [ae_iff],show ∀ᵐ x : ℝ, x≠1 by simp [ae_iff]] with x h k _; exact ⟨h,k⟩
  filter_upwards [inside_ae,hn] with x hx hn
  exact Filter.mem_of_superset (Icc_mem_nhds (lt_of_le_of_ne hx.1 hn.1.symm) (lt_of_le_of_ne hx.2 hn.2)) (fun _ ht => h ht)
end OMA.S_mo_180696.Proof
end

noncomputable section
namespace OMA.S_mo_180696.Proof
open Set MeasureTheory Filter
open scoped Topology

theorem prim_bound (f : H) {x : ℝ} (hx : x∈Icc 0 1) : ‖prim f x‖≤‖f‖ := by
  calc
    ‖prim f x‖ ≤ ∫ t in 0..x, ‖f t‖ := intervalIntegral.norm_integral_le_integral_norm hx.1
    _ ≤ ∫ t in 0..1, ‖f t‖ := intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (.of_forall fun _ => norm_nonneg _) (integ f).norm
    _ = ∫ t, ‖f t‖ ∂μ := by rw [intervalIntegral.integral_of_le zero_le_one]; simp [μ,Measure.restrict_congr_set Ioc_ae_eq_Icc]
    _ = (eLpNorm f 1 μ).toReal := by rw [toReal_eLpNorm (Lp.memLp f).aestronglyMeasurable,lpNorm_one_eq_integral_norm (Lp.memLp f).aestronglyMeasurable]
    _ ≤ ‖f‖ := ENNReal.toReal_mono (Lp.memLp f).2.ne (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (Lp.memLp f).aestronglyMeasurable)

theorem prim_mem (f : H) : MemLp (prim f) 2 μ :=
  MemLp.of_bound ((ac_cont (prim_ac (integ f))).aestronglyMeasurable measurableSet_Icc) ‖f‖
    (inside_ae.mono fun _ hx => prim_bound f hx)

def j (f : H) : H := (prim_mem f).toLp (prim f)

theorem j_coe (f : H) : ⇑(j f) =ᵐ[μ] prim f := (prim_mem f).coeFn_toLp

theorem j_bound (f : H) : ‖j f‖ ≤ ‖f‖ := by
  have H := Lp.norm_le_of_ae_bound (f:=j f) (norm_nonneg f) (by
    filter_upwards [j_coe f,inside_ae] with x hx hs; rw [hx]; exact prim_bound f hs)
  simpa [measureUnivNNReal] using H

theorem int_to (f : H) {x : ℝ} (hx : x∈Icc 0 1) : IntervalIntegrable (f:ℝ→ℝ) volume 0 x := by
  apply (integ f).mono_set
  rw [uIcc_of_le hx.1,uIcc_of_le zero_le_one]
  exact Icc_subset_Icc le_rfl hx.2

theorem j_add (f g : H) : j (f+g)=j f+j g := by
  apply Lp.ext
  filter_upwards [j_coe (f+g),j_coe f,j_coe g,Lp.coeFn_add (j f) (j g),inside_ae] with x ha hb hc hd hx
  rw [ha,hd,Pi.add_apply,hb,hc,prim_congr (Lp.coeFn_add f g) hx]
  exact intervalIntegral.integral_add (int_to f hx) (int_to g hx)

theorem j_smul (c : ℝ) (f : H) : j (c • f)=c • j f := by
  apply Lp.ext
  filter_upwards [j_coe (c • f),j_coe f,Lp.coeFn_smul c (j f),inside_ae] with x ha hb hd hx
  rw [ha,hd,Pi.smul_apply,hb,prim_congr (Lp.coeFn_smul c f) hx]
  exact intervalIntegral.integral_smul c _

def J : H →L[ℝ] H := ({ toFun := j, map_add' := j_add, map_smul' := j_smul } : H →ₗ[ℝ] H).mkContinuous 1
  (fun f => by simpa using j_bound f)

theorem J_apply (f : H) : J f=j f := rfl
end OMA.S_mo_180696.Proof
end

noncomputable section
namespace OMA.S_mo_180696.Proof
open Set MeasureTheory Filter
open scoped Topology

theorem j_inj : Function.Injective J := by
  intro f g h
  change j f=j g at h
  have ae : prim f =ᵐ[μ] prim g := (j_coe f).symm.trans (h.symm ▸ (show ⇑(j g) =ᵐ[μ] prim g from j_coe g))
  have he := Measure.eqOn_Icc_of_ae_eq volume (by norm_num : (0:ℝ)≠1) ae
    (ac_cont (prim_ac (integ f))) (ac_cont (prim_ac (integ g)))
  apply Lp.ext
  filter_upwards [local_eq he,prim_deriv (integ f),prim_deriv (integ g)] with x he hf hg
  exact (hf.congr_of_eventuallyEq he.symm).unique hg

theorem graph_iff (u f : H) : graph u f ↔ u=J (J f) := by
  constructor
  · rintro ⟨U,V,hU,uac,vac,u0,v0,uv,vf⟩
    have eqv := ac_unique vac (prim_ac (integ f)) (v0.trans (prim_zero f).symm) vf (prim_deriv (integ f))
    have ev := (ac_eq_ae eqv).trans (j_coe f).symm
    have eud : ∀ᵐ x ∂μ, HasDerivAt U (J f x) x := by
      filter_upwards [uv,ev] with x h k; exact k ▸ h
    have equ := ac_unique uac (prim_ac (integ (J f))) (u0.trans (prim_zero _).symm) eud (prim_deriv (integ (J f)))
    exact Lp.ext (hU.symm.trans ((ac_eq_ae equ).trans (j_coe (J f)).symm))
  · rintro rfl
    refine ⟨prim (J f),prim f,(j_coe _).symm,prim_ac (integ _),prim_ac (integ _),prim_zero _,prim_zero _,?_,prim_deriv (integ f)⟩
    filter_upwards [prim_deriv (integ (J f)),j_coe f] with x h k; exact k ▸ h

theorem closed_graph : IsClosed {z : H×H | graph z.1 z.2} := by
  simp only [graph_iff]
  exact isClosed_eq continuous_fst (J.continuous.comp (J.continuous.comp continuous_snd))

theorem unique_out {u f g : H} (hf : graph u f) (hg : graph u g) : f=g :=
  j_inj (j_inj (((graph_iff _ _).1 hf).symm.trans ((graph_iff _ _).1 hg)))
end OMA.S_mo_180696.Proof
end

noncomputable section
namespace OMA.S_mo_180696.Proof
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace

theorem interval_eq (f : ℝ → ℝ) : (∫ x in (0:ℝ)..1, f x)= ∫ x, f x ∂μ := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  simp [μ,Measure.restrict_congr_set Ioc_ae_eq_Icc]

theorem parts (f g : H) :
    inner ℝ (J f) g + inner ℝ f (J g) = prim f 1 * prim g 1 := by
  have eq := (prim_ac (integ f)).integral_mul_deriv_eq_deriv_mul (prim_ac (integ g))
  rw [interval_eq,interval_eq,prim_zero,prim_zero,zero_mul,sub_zero] at eq
  have l : inner ℝ (J f) g = ∫ x, prim f x * deriv (prim g) x ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [j_coe f,prim_deriv (integ g)] with x he hd
    change inner ℝ (j f x) (g x)=_
    rw [he,hd.deriv]; simp [mul_comm]
  have r : inner ℝ f (J g) = ∫ x, deriv (prim f) x * prim g x ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [j_coe g,prim_deriv (integ f)] with x he hd
    change inner ℝ (f x) (j g x)=_
    rw [he,hd.deriv]; simp [mul_comm]
  linarith

theorem j_dense : DenseRange J := by
  change Dense (LinearMap.range J.toLinearMap : Set H)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff,Submodule.eq_bot_iff]
  intro f hf
  have h (g : H) : inner ℝ (J g) f=0 := hf _ ⟨g,rfl⟩
  have eq := parts f f
  have hr : inner ℝ f (J f)=0 := (show inner ℝ f (J f)=inner ℝ (J f) f from real_inner_comm _ _).trans (h f)
  rw [h,hr] at eq
  have hz : prim f 1=0 := by nlinarith
  have eq2 := parts (J f) f
  rw [h,hz,mul_zero,zero_add] at eq2
  have hzj : J f=0 := inner_self_eq_zero.mp eq2
  exact j_inj (hzj.trans (map_zero J).symm)

theorem domain_dense : Dense {u : H | ∃ f : H, graph u f} := by
  have eq : {u : H | ∃ f : H, graph u f} = range (fun f => J (J f)) := by
    ext u; simp only [mem_setOf_eq,graph_iff,mem_range]; simp [eq_comm]
  rw [eq]; exact j_dense.comp j_dense J.continuous
end OMA.S_mo_180696.Proof
end

noncomputable section
namespace OMA.S_mo_180696.Proof
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ContDiff

theorem mon_mem (n : ℕ) : MemLp (fun x : ℝ => x^n) 2 μ := by
  apply MemLp.of_bound (by fun_prop) 1
  filter_upwards [inside_ae] with x h
  simpa [Real.norm_eq_abs,abs_of_nonneg h.1] using pow_le_one₀ h.1 h.2 (n:=n)

def mon (n : ℕ) : H := (mon_mem n).toLp (fun x => x^n)

theorem mon_coe (n : ℕ) : ⇑(mon n) =ᵐ[μ] fun x => x^n := (mon_mem n).coeFn_toLp

theorem mon_inner (m n : ℕ) : inner ℝ (mon m) (mon n)=1/((m:ℝ)+n+1) := by
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ x, x^(m+n) ∂μ := by
      apply integral_congr_ae
      filter_upwards [mon_coe m,mon_coe n] with x hm hn
      simp [hm,hn,pow_add,mul_comm]
    _ = _ := by rw [← interval_eq]; simp

theorem mon_graph (n : ℕ) : graph (mon (n+2)) ((((n:ℝ)+2)*(n+1)) • mon n) := by
  let c := (n:ℝ)+2
  refine ⟨fun x => x^(n+2), fun x => c*x^(n+1),(mon_coe _).symm,?_,?_,by simp,by simp,?_,?_⟩
  · apply ContDiffOn.absolutelyContinuousOnInterval; fun_prop
  · apply ContDiffOn.absolutelyContinuousOnInterval; fun_prop
  · exact .of_forall fun x => by simpa [c] using hasDerivAt_pow (n+2) x
  · filter_upwards [Lp.coeFn_smul (((n:ℝ)+2)*(n+1)) (mon n),mon_coe n] with x he hf
    rw [he,Pi.smul_apply,hf,smul_eq_mul]
    simpa [c,mul_assoc] using (hasDerivAt_pow (n+1) x).const_mul c

theorem nonsym : ∃ u v f g : H, graph u f ∧ graph v g ∧ inner ℝ f v ≠ inner ℝ u g := by
  refine ⟨_,_,_,_,mon_graph 0,mon_graph 1,?_⟩
  rw [real_inner_smul_left,real_inner_smul_right,mon_inner,mon_inner]
  norm_num

theorem unbounded_graph (C : ℝ) : ∃ u f : H, graph u f ∧ C*‖u‖<‖f‖ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max C 1)
  have hn' : 1<(n:ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
  have hc : C < (n:ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
  have sqnorm (k : ℕ) : ‖mon k‖^2 = 1/((k:ℝ)+k+1) := by
    rw [← real_inner_self_eq_norm_sq,mon_inner]
  have hp (k : ℕ) : 0<‖mon k‖ := by
    have := sqnorm k; have : 0<1/((k:ℝ)+k+1) := by positivity
    nlinarith [norm_nonneg (mon k)]
  have hs : ‖mon (n+2)‖ ≤ ‖mon n‖ := by
    have h : ‖mon (n+2)‖^2 ≤ ‖mon n‖^2 := by
      rw [sqnorm,sqnorm]; push_cast; apply one_div_le_one_div_of_le <;> linarith
    nlinarith [hp n,hp (n+2)]
  refine ⟨_,_,mon_graph n,?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  calc
    C*‖mon (n+2)‖ < (n:ℝ)*‖mon (n+2)‖ := mul_lt_mul_of_pos_right hc (hp _)
    _ ≤ (n:ℝ)*‖mon n‖ := mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ _ := by apply mul_le_mul_of_nonneg_right _ (norm_nonneg _); nlinarith [sq_nonneg (n:ℝ)]

theorem right_trace : ∃ u f : H, graph u f ∧ (f =ᵐ[μ] fun _ => (2:ℝ)) ∧
    ∀ U : ℝ → ℝ, AC U → U =ᵐ[μ] u → U 1=1 := by
  refine ⟨_,_,mon_graph 0,?_,?_⟩
  · filter_upwards [Lp.coeFn_smul (((0:ℝ)+2)*(0+1)) (mon 0),mon_coe 0] with x he hf
    simp only [Nat.cast_zero]
    rw [he,Pi.smul_apply,hf]; norm_num
  · intro U hu he
    have eq := Measure.eqOn_Icc_of_ae_eq volume (by norm_num : (0:ℝ)≠1) (he.trans (mon_coe 2))
      (ac_cont hu) (by fun_prop)
    simpa using eq (show (1:ℝ) ∈ Icc 0 1 by simp)
end OMA.S_mo_180696.Proof
end

noncomputable section
namespace OMA.S_mo_180696.Proof
open Set MeasureTheory Filter
open scoped Topology ContDiff

theorem kernel_formula (f : H) {x : ℝ} (hx : x∈Icc 0 1) :
    prim (prim f) x = ∫ t in 0..x, (x-t)*f t := by
  have int := int_to f hx
  have hc : AbsolutelyContinuousOnInterval (fun t : ℝ => x-t) 0 x :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have hd : AbsolutelyContinuousOnInterval (prim f) 0 x :=
    int.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have eq := hc.integral_mul_deriv_eq_deriv_mul hd
  have eq1 : (∫ t in 0..x, (x-t)*deriv (prim f) t) = ∫ t in 0..x, (x-t)*f t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [int.ae_hasDerivAt_integral] with t ht hs
    exact congrArg (fun r : ℝ => (x-t)*r) (ht (uIoc_subset_uIcc hs) 0 (by simp)).deriv
  have eq2 : (∫ t in 0..x, deriv (fun s : ℝ => x-s) t * prim f t) = - prim (prim f) x := by
    simp [prim,funext (fun t => (show deriv (fun s : ℝ => x-s) t = -1 from by simp))]
  rw [eq1,eq2,prim_zero] at eq
  linarith
end OMA.S_mo_180696.Proof
end

noncomputable section
namespace OMA.S_mo_180696.Proof
open Set MeasureTheory Filter
open scoped Topology BoundedContinuousFunction

abbrev UnitI := Icc (0:ℝ) 1

theorem two_rep (f : H) : ⇑(J (J f)) =ᵐ[μ] prim (prim f) :=
  (j_coe (J f)).trans (ac_eq_ae (prim_congr (j_coe f)))

theorem two_integ (f : H) : IntervalIntegrable (prim f) volume 0 1 :=
  (prim_ac (integ f)).continuousOn.intervalIntegrable

def liftTwo (f : H) : UnitI →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
  ⟨fun x => prim (prim f) x,(ac_cont (prim_ac (two_integ f))).domRestrict⟩

theorem lift_bound (f : H) (x : UnitI) : ‖liftTwo f x‖≤‖f‖ := by
  change ‖prim (prim f) x‖≤‖f‖
  rw [← prim_congr (j_coe f) x.property]
  exact (prim_bound (J f) x.property).trans (j_bound f)

theorem lift_dist (f : H) (x y : UnitI) :
    dist (liftTwo f x) (liftTwo f y) ≤ ‖f‖*dist x y := by
  have int (v : UnitI) : IntervalIntegrable (prim f) volume 0 v := by
    apply (two_integ f).mono_set
    rw [uIcc_of_le v.property.1,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl v.property.2
  change |prim (prim f) x-prim (prim f) y| ≤ ‖f‖*|(x:ℝ)-y|
  change |(∫ t in 0..(x:ℝ), prim f t) - ∫ t in 0..(y:ℝ), prim f t| ≤ _
  rw [intervalIntegral.integral_interval_sub_left (int x) (int y)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const (f:=prim f) (a:=(y:ℝ)) (b:=(x:ℝ)) (C:=‖f‖) ?_
  intro t ht
  exact prim_bound f ⟨(le_min y.property.1 x.property.1).trans ht.1.le,ht.2.trans (max_le y.property.2 x.property.2)⟩

def proj : C(ℝ,UnitI) := ⟨projIcc 0 1 zero_le_one,continuous_projIcc⟩

def returnLp (g : UnitI →ᵇ ℝ) : H := BoundedContinuousFunction.toLp 2 μ ℝ (g.compContinuous proj)

theorem return_cont : Continuous returnLp :=
  (BoundedContinuousFunction.toLp (E:=ℝ) 2 μ ℝ).continuous.comp
    (BoundedContinuousFunction.continuous_compContinuous proj)

theorem return_lift (f : H) : returnLp (liftTwo f)=J (J f) := by
  apply Lp.ext
  filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 μ ℝ ((liftTwo f).compContinuous proj),
    two_rep f, inside_ae] with x hg hf hx
  change _ = _ at hg
  rw [show (returnLp (liftTwo f)) x = _ from hg,hf]
  change prim (prim f) (projIcc 0 1 zero_le_one x : ℝ)=prim (prim f) x
  rw [projIcc_of_mem _ hx]

theorem compact_two : IsCompactOperator (J.comp J) := by
  let S := liftTwo '' Metric.closedBall (0:H) 1
  have hc : IsCompact (closure S) := by
    apply BoundedContinuousFunction.arzela_ascoli (Icc (-1:ℝ) 1) isCompact_Icc
    · rintro _ x ⟨f,hf,rfl⟩
      have b : ‖f‖≤1 := by simpa using hf
      exact abs_le.mp ((lift_bound f x).trans b)
    · apply Metric.equicontinuous_of_continuity_modulus id tendsto_id
      rintro x y ⟨_,f,hf,rfl⟩
      have b : ‖f‖≤1 := by simpa using hf
      exact (lift_dist f x y).trans (by simpa using mul_le_mul_of_nonneg_right b (dist_nonneg (x:=x) (y:=y)))
  apply (isCompactOperator_iff_image_closedBall_subset_compact (J.comp J).toLinearMap zero_lt_one).2
  refine ⟨returnLp '' closure S,hc.image return_cont,?_⟩
  rintro _ ⟨f,hf,rfl⟩
  exact ⟨liftTwo f,subset_closure ⟨f,hf,rfl⟩,return_lift f⟩
end OMA.S_mo_180696.Proof
end

open Set MeasureTheory Filter OMA.S_mo_180696 OMA.S_mo_180696.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_180696.main := by
  refine ⟨⟨J.comp J,compact_two,?_,j_inj.comp j_inj,?_,graph_iff⟩,?_,
    fun _ _ _ => unique_out,closed_graph,domain_dense,unbounded_graph,nonsym,right_trace⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    simp only [ContinuousLinearMap.comp_apply,J_apply,one_mul]
    exact (j_bound (j f)).trans (j_bound f)
  · intro f
    exact (two_rep f).trans (ac_eq_ae fun _ hx => kernel_formula f hx)
  · intro f
    exact ⟨J (J f),(graph_iff _ _).2 rfl,fun _ h => (graph_iff _ _).1 h⟩
