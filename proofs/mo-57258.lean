import OMAStatements.S_mo_57258
import Mathlib

/-!
Height-one bumps at separated centers have inverse length scales two to
the power n. Under dilation their gradient energy scales as length and
the integral of the p-th power of the Laplacian as length to the power
three minus two p. Finite sums approximate the solution in both the
homogeneous energy norm and the sixth-power norm.
-/

noncomputable section
namespace OMA.S_mo_57258.Proof
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

def center (n : ℕ) : E := EuclideanSpace.single (0:Fin 3) (4*(n:ℝ)+4)

def scale (n : ℕ) : ℝ := 2^n

def bump : ContDiffBump (0:E) := ⟨1/2,1,by norm_num,by norm_num⟩

def piece (n : ℕ) (x : E) := bump ((scale n) • (x-center n))

def full (x : E) : ℝ := ∑' n, piece n x

def cut (N : ℕ) (x : E) : ℝ := ∑ n∈Finset.range N, piece n x

theorem scale_one (n : ℕ) : 1 ≤ scale n := one_le_pow₀ (by norm_num)

theorem scale_pos (n : ℕ) : 0 < scale n := lt_of_lt_of_le zero_lt_one (scale_one n)

theorem separation {i j : ℕ} (h : i ≠ j) : 4 ≤ dist (center i) (center j) := by
  rw [dist_eq_norm]
  unfold center
  rw [← PiLp.single_sub,EuclideanSpace.norm_single,Real.norm_eq_abs]
  rcases lt_or_gt_of_ne h with h | h
  · have t : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    exact le_abs.mpr (Or.inr (by linarith))
  · have t : (j:ℝ)+1 ≤ i := by exact_mod_cast h
    exact le_abs.mpr (Or.inl (by linarith))

theorem piece_zero {x : E} {i : ℕ} (h : 1 ≤ dist x (center i)) : piece i x = 0 := by
  apply bump.zero_of_le_dist
  change 1 ≤ dist _ 0
  rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (scale_pos i).le,← dist_eq_norm]
  exact one_le_mul_of_one_le_of_one_le (scale_one i) h

theorem piece_self (i : ℕ) : piece i (center i)=1 := by
  simp only [piece,sub_self,smul_zero]
  exact bump.one_of_mem_closedBall (by simp [bump])

theorem piece_smooth (i : ℕ) : ContDiff ℝ ∞ (piece i) := by
  unfold piece
  apply bump.contDiff.comp
  fun_prop

theorem piece_compact (i : ℕ) : HasCompactSupport (piece i) := by
  apply HasCompactSupport.intro (isCompact_closedBall (center i) 1)
  exact fun x hx => piece_zero (le_of_not_ge hx)

theorem local_model (x : E) :
    (∃ i : ℕ, (∀ j, j ≠ i → ∀ᶠ y in 𝓝 x, piece j y = 0) ∧
      (∀ᶠ y in 𝓝 x, ∀ j, j ≠ i → piece j y = 0)) ∨
    (∀ᶠ y in 𝓝 x, ∀ j, piece j y=0) := by
  by_cases H : ∃ i, dist x (center i) ≤ 2
  · obtain ⟨i,hi⟩ := H
    have common : ∀ᶠ y in 𝓝 x, ∀ j, j≠i → piece j y=0 := by
      filter_upwards [ball_mem_nhds x (by norm_num : (0:ℝ)<1)] with y hy j hj
      apply piece_zero
      have := dist_triangle (center i) x (center j)
      have := dist_triangle x y (center j)
      have := separation (Ne.symm hj)
      rw [dist_comm (center i) x] at *
      rw [mem_ball,dist_comm] at hy
      linarith
    exact Or.inl ⟨i, fun j hj => common.mono fun y hy => hy j hj, common⟩
  · push_neg at H
    right
    filter_upwards [ball_mem_nhds x (by norm_num : (0:ℝ)<1)] with y hy j
    apply piece_zero
    have := dist_triangle x y (center j)
    rw [mem_ball,dist_comm] at hy
    linarith [H j]

theorem full_smooth : ContDiff ℝ ∞ full := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases local_model x with ⟨i,_,h⟩|h
  · apply (piece_smooth i).contDiffAt.congr_of_eventuallyEq
    exact h.mono fun y hy => tsum_eq_single i (fun j hj => hy j hj)
  · apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    exact h.mono fun y hy => by simp [full,hy]

theorem full_self (i : ℕ) : full (center i) = 1 := by
  rw [full,tsum_eq_single i, piece_self]
  intro j hj
  exact piece_zero (by linarith [separation (Ne.symm hj)])

theorem cut_smooth (N : ℕ) : ContDiff ℝ ∞ (cut N) := ContDiff.sum fun i _ => piece_smooth i

theorem cut_compact (N : ℕ) : HasCompactSupport (cut N) := by
  have h : HasCompactSupport (∑ i∈Finset.range N, piece i) :=
    HasCompactSupport.finset_sum (fun i _ => piece_compact i)
  have eq : cut N = ∑ i∈Finset.range N, piece i := by funext x; simp [cut]
  rw [eq]; exact h
end OMA.S_mo_57258.Proof
end

noncomputable section
namespace OMA.S_mo_57258.Proof
open Laplacian
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

theorem scaled_grad (i : ℕ) (x : E) :
    fderiv ℝ (piece i) x = scale i • fderiv ℝ (bump : E → ℝ) (scale i • (x-center i)) := by
  change fderiv ℝ (fun y => (fun z : E => bump (scale i • z)) (y-center i)) x = _
  rw [fderiv_comp_sub (f := fun z : E => bump (scale i • z)) (center i), fderiv_comp_smul (f:=(bump : E → ℝ))]

theorem scaled_lap (i : ℕ) (x : E) :
    Δ (piece i) x = (scale i)^2 * Δ (bump : E → ℝ) (scale i • (x-center i)) := by
  let L : E →L[ℝ] E := scale i • ContinuousLinearMap.id ℝ E
  let g : E → ℝ := bump
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e,
    laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  change ∑ j, iteratedFDeriv ℝ 2 (fun z => (g ∘ L) (z-center i)) x ![e j,e j] =
    (scale i)^2 * ∑ j, iteratedFDeriv ℝ 2 g (L (x-center i)) ![e j,e j]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [iteratedFDeriv_comp_sub (f:=g ∘ L) 2 (center i) x, L.iteratedFDeriv_comp_right (n:=2) bump.contDiff _ (by norm_num)]
  change (iteratedFDeriv ℝ 2 g (L (x-center i))) (fun k => scale i • ![e j,e j] k) = _
  rw [ContinuousMultilinearMap.map_smul_univ]; simp

theorem scale_integral (g : E → ℝ) (i : ℕ) :
    (∫ x, g (scale i • (x-center i))) = (scale i)^(-3:ℤ)*(∫ x, g x) := by
  change (∫ x, (fun z : E => g (scale i • z)) (x-center i)) = _
  rw [integral_sub_right_eq_self (fun z : E => g (scale i • z)) (center i),Measure.integral_comp_smul_of_nonneg volume g (scale i) (hR:= (scale_pos i).le)]
  simp

theorem smooth_lap {f : E → ℝ} (hf : ContDiff ℝ ∞ f) : Continuous (Δ f) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  apply continuous_finsetSum
  intro i _
  exact (hf.continuous_iteratedFDeriv (m:=2) (by exact WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))).eval_const _

theorem compact_lap {f : E → ℝ} (hf : HasCompactSupport f) : HasCompactSupport (Δ f) := by
  refine HasCompactSupport.intro hf.isCompact ?_
  intro x hx
  have h : f =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  simpa using (laplacian_congr_nhds h).eq_of_nhds
end OMA.S_mo_57258.Proof
end

noncomputable section
namespace OMA.S_mo_57258.Proof
open Laplacian
open Set Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

def GermOp (J : (E → ℝ) → E → ℝ) : Prop :=
  (∀ x, J (fun _ => 0) x = 0) ∧ ∀ x {u v : E → ℝ}, u =ᶠ[𝓝 x] v → J u x = J v x

theorem remainder_sum {J : (E → ℝ) → E → ℝ} (hJ : GermOp J)
    (N : ℕ) (x : E) :
    J (fun y => full y-cut N y) x = ∑' n, J (piece (n+N)) x := by
  rcases local_model x with ⟨i,ev,h⟩|h
  · have Hfull : full =ᶠ[𝓝 x] piece i := h.mono fun y hy => tsum_eq_single i (fun j hj => hy j hj)
    have hzero (j : ℕ) (hj : j≠i) : J (piece j) x = 0 :=
      (hJ.2 x (ev j hj)).trans (hJ.1 x)
    by_cases hlt : i < N
    · have hcut : cut N =ᶠ[𝓝 x] piece i := h.mono fun y hy => by
        simpa [cut, Finset.mem_range.mpr hlt] using
          (Finset.sum_eq_single i (f:=fun j => piece j y) (s:=Finset.range N)
            (fun j _ hj => hy j hj) (by simp [hlt]))
      have left : (fun y => full y - cut N y) =ᶠ[𝓝 x] (fun _ => 0) := by
        filter_upwards [Hfull,hcut] with y hf hc; simp [hf,hc]
      rw [hJ.2 x left,hJ.1]
      simp [fun n => hzero (n+N) (by omega)]
    · have hcut : cut N =ᶠ[𝓝 x] fun _ => 0 := h.mono fun y hy =>
        Finset.sum_eq_zero fun j hj => hy j (by have := Finset.mem_range.mp hj; omega)
      have left : (fun y => full y-cut N y) =ᶠ[𝓝 x] piece i := by
        filter_upwards [Hfull,hcut] with y hf hc; simpa [hc] using hf
      rw [hJ.2 x left,tsum_eq_single (i-N)]
      · congr 2; omega
      · intro j hj; exact hzero _ (by omega)
  · have left : (fun y => full y-cut N y) =ᶠ[𝓝 x] fun _ => 0 := h.mono fun y hy => by
      simp [full,cut,hy]
    rw [hJ.2 x left,hJ.1]
    have hz (n : ℕ) : J (piece (n+N)) x = 0 := (hJ.2 x (h.mono fun y hy => hy (n+N))).trans (hJ.1 x)
    simp [hz]

theorem full_sum {J : (E → ℝ) → E → ℝ} (hJ : GermOp J) (x : E) :
    J full x=∑' n, J (piece n) x := by simpa [cut] using remainder_sum hJ 0 x

def energyDensity (f : E → ℝ) (x : E) : ℝ := ‖fderiv ℝ f x‖^2

def massDensity (f : E → ℝ) (x : E) : ℝ := |f x|^6

def forcingDensity (p : ℝ) (f : E → ℝ) (x : E) : ℝ := |Δ f x|^p

theorem energy_germ : GermOp energyDensity := by
  constructor
  · simp [energyDensity]
  · intro x u v h; simp [energyDensity,h.fderiv_eq]

theorem mass_germ : GermOp massDensity := by
  constructor
  · simp [massDensity]
  · intro x u v h; simp [massDensity,h.eq_of_nhds]

theorem forcing_germ {p : ℝ} (hp : p ≠ 0) : GermOp (forcingDensity p) := by
  constructor
  · simp [forcingDensity,Real.zero_rpow hp]
  · intro x u v h; simp [forcingDensity,(InnerProductSpace.laplacian_congr_nhds h).eq_of_nhds]
end OMA.S_mo_57258.Proof
end

noncomputable section
namespace OMA.S_mo_57258.Proof
open Set Filter MeasureTheory
open scoped ENNReal Topology

theorem integrate_series {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (F : ℕ → X → ℝ) (hi : ∀ i, Integrable (F i) μ) (hn : ∀ i x, 0 ≤ F i x)
    (hx : ∀ x, Summable (fun i => F i x))
    (hs : Summable (fun i => ∫ x, F i x ∂μ)) :
    Integrable (fun x => ∑' i, F i x) μ ∧
    (∫ x, ∑' i, F i x ∂μ) = ∑' i, ∫ x, F i x ∂μ := by
  have he (i : ℕ) : (∫⁻ x, ENNReal.ofReal (F i x) ∂μ) = ENNReal.ofReal (∫ x, F i x ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (hi i) (ae_of_all _ (hn i))).symm
  have H (x : X) : ‖∑' i, F i x‖ₑ = ∑' i, ENNReal.ofReal (F i x) := by
    rw [Real.enorm_of_nonneg (tsum_nonneg fun i => hn i x),
      ENNReal.ofReal_tsum_of_nonneg (fun i => hn i x) (hx x)]
  constructor
  · refine ⟨AEStronglyMeasurable.tsum (fun i => (hi i).1),?_⟩
    change (∫⁻ x, ‖∑' i, F i x‖ₑ ∂μ) < ⊤
    simp_rw [H]
    rw [lintegral_tsum (fun i => (hi i).aemeasurable.ennreal_ofReal)]
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg (hn i)) hs]
    exact ENNReal.ofReal_lt_top
  · apply (integral_tsum_of_summable_integral_norm hi _).symm
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hn _ _)] using hs
end OMA.S_mo_57258.Proof
end

noncomputable section
namespace OMA.S_mo_57258.Proof
open Set Filter MeasureTheory
open scoped Topology

theorem summable_pieces {J : (E → ℝ) → E → ℝ} (hJ : GermOp J) (x : E) :
    Summable (fun i => J (piece i) x) := by
  rcases local_model x with ⟨i,ev,_⟩|h
  · apply summable_of_ne_finset_zero (s:={i})
    intro j hj
    exact (hJ.2 x (ev j (by simpa using hj))).trans (hJ.1 x)
  · have eq (n : ℕ) : J (piece n) x = 0 := (hJ.2 x (h.mono fun y hy => hy n)).trans (hJ.1 x)
    simp [eq]

theorem assemble {J : (E → ℝ) → E → ℝ} (hJ : GermOp J)
    (hi : ∀ i, Integrable (J (piece i))) (hn : ∀ i x, 0 ≤ J (piece i) x)
    (hs : Summable (fun i => ∫ x, J (piece i) x)) :
    Integrable (J full) ∧ Tendsto (fun N => ∫ x, J (fun y => full y-cut N y) x) atTop (𝓝 0) := by
  constructor
  · simpa only [← full_sum hJ] using
      (integrate_series (fun i => J (piece i)) hi hn (summable_pieces hJ) hs).1
  · have he (N : ℕ) : (∫ x, J (fun y => full y-cut N y) x) = ∑' i, ∫ x, J (piece (i+N)) x := by
      simp_rw [remainder_sum hJ]
      exact (integrate_series (fun i => J (piece (i+N))) (fun i => hi (i+N)) (fun i => hn (i+N))
        (fun x => (summable_nat_add_iff N).2 (summable_pieces hJ x))
        ((summable_nat_add_iff N).2 hs)).2
    simpa only [he] using tendsto_sum_nat_add (fun i => ∫ x, J (piece i) x)
end OMA.S_mo_57258.Proof
end

noncomputable section
namespace OMA.S_mo_57258.Proof
open Set MeasureTheory Filter Laplacian
open scoped Topology ContDiff InnerProductSpace ENNReal

theorem energy_integrable {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (energyDensity f) := by
  have cont : Continuous (energyDensity f) := (hf.continuous_fderiv (by simp)).norm.pow 2
  have supp : HasCompactSupport ((fun v : E →L[ℝ] ℝ => ‖v‖^2) ∘ fderiv ℝ f) :=
    (hc.fderiv ℝ).comp_left (by simp)
  exact cont.integrable_of_hasCompactSupport (f:=energyDensity f) supp

theorem mass_integrable {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (massDensity f) := by
  have cont : Continuous (massDensity f) := hf.continuous.abs.pow 6
  have supp : HasCompactSupport ((fun v : ℝ => |v|^6) ∘ f) := hc.comp_left (by simp)
  exact cont.integrable_of_hasCompactSupport supp

theorem forcing_integrable {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {p : ℝ} (hp : 0<p) : Integrable (forcingDensity p f) := by
  apply ((smooth_lap hf).abs.rpow_const (fun _ => Or.inr hp.le)).integrable_of_hasCompactSupport
  exact (compact_lap hc).comp_left (g:=fun v => |v|^p) (by simp [Real.zero_rpow hp.ne'])

theorem energy_scale (i : ℕ) :
    (∫ x, energyDensity (piece i) x) = (scale i)⁻¹*(∫ x, energyDensity bump x) := by
  have eq (x : E) : energyDensity (piece i) x =
      (scale i)^2*energyDensity bump (scale i • (x-center i)) := by
    simp [energyDensity,scaled_grad,norm_smul,Real.norm_of_nonneg (scale_pos i).le,mul_pow]
  simp_rw [eq]
  rw [integral_const_mul,scale_integral]
  have := (scale_pos i).ne'
  simp [zpow_neg,field] <;> ring

theorem mass_scale (i : ℕ) : (∫ x, massDensity (piece i) x) =
    (scale i)^(-3:ℤ)*(∫ x, massDensity bump x) := scale_integral (massDensity bump) i

theorem forcing_scale {p : ℝ} (i : ℕ) : (∫ x, forcingDensity p (piece i) x) =
    (scale i)^(2*p-3)*(∫ x, forcingDensity p bump x) := by
  have eq (x : E) : forcingDensity p (piece i) x =
      ((scale i)^(2*p))*forcingDensity p bump (scale i • (x-center i)) := by
    rw [forcingDensity,scaled_lap,abs_mul,abs_of_nonneg (sq_nonneg _),
      Real.mul_rpow (sq_nonneg _) (abs_nonneg _),Real.rpow_mul (scale_pos i).le]
    simp [forcingDensity]
  simp_rw [eq]; rw [integral_const_mul,scale_integral]
  rw [← mul_assoc,Real.rpow_sub (scale_pos i)]
  simp [zpow_neg,div_eq_mul_inv]

theorem summable_scale {q : ℝ} (hq : q<0) : Summable (fun i => (scale i)^q) := by
  have h : (2:ℝ)^q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hq
  have t := summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) q) h
  convert t using 1
  funext i
  simp [scale,← Real.rpow_natCast,← Real.rpow_mul,mul_comm]
end OMA.S_mo_57258.Proof
end

noncomputable section
namespace OMA.S_mo_57258.Proof
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff

theorem tail {u : E → ℝ} (hu : MemLp u 6 volume) :
    Tendsto (fun N : ℕ => ∫ x in {x : E | (N:ℝ) ≤ ‖x‖}, |u x|^6) atTop (𝓝 0) := by
  let F := fun x => |u x|^6
  have hi : Integrable F := by
    have := (integrable_norm_rpow_iff hu.1 (by norm_num : (6:ℝ≥0∞)≠0) (by norm_num)).2 hu
    simpa [F,Real.norm_eq_abs] using this
  let S := fun N : ℕ => {x : E | (N:ℝ) ≤ ‖x‖}
  have hm (N : ℕ) : MeasurableSet (S N) := measurableSet_le measurable_const continuous_norm.measurable
  have H := tendsto_integral_of_dominated_convergence (μ:=volume) (F:=fun N => (S N).indicator F)
    (f:=fun _ => 0) F (fun N => hi.1.indicator (hm N)) hi
    (fun N => ae_of_all _ fun x => by
      by_cases hx : x∈S N <;> simp [hx,F,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ |u x|^6)])
    (ae_of_all _ fun x => by
      apply tendsto_const_nhds.congr'
      obtain ⟨K,hK⟩ := exists_nat_gt ‖x‖
      filter_upwards [eventually_ge_atTop K] with N hN
      have hh : x ∉ S N := not_le.mpr (hK.trans_le (by exact_mod_cast hN))
      simp [hh])
  simpa only [integral_indicator (hm _),integral_zero] using H
end OMA.S_mo_57258.Proof
end

noncomputable section
namespace OMA.S_mo_57258.Proof
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal

theorem uniform_vanish {u : E → ℝ} (hu : MemLp u 6 volume) (hc : UniformContinuous u) :
    ∀ ε : ℝ, 0<ε → ∃ R : ℝ, ∀ x, R ≤ ‖x‖ → |u x| < ε := by
  intro ε he
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuous_iff.mp hc (ε/2) (by linarith)
  let c := (ε/2)^6 * volume.real (ball (0:E) δ)
  have hc' : 0<c := mul_pos (by positivity)
    (ENNReal.toReal_pos (measure_ball_pos volume _ hd).ne' measure_ball_ne_top)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((tail hu).eventually (gt_mem_nhds hc'))
  refine ⟨(N:ℝ)+δ,fun x hx => ?_⟩
  by_contra! h
  let S := {y : E | (N:ℝ) ≤ ‖y‖}
  have sub : ball x δ ⊆ S := by
    intro y hy
    have := norm_sub_norm_le x y
    rw [← dist_eq_norm,dist_comm] at this
    change (N:ℝ) ≤ ‖y‖
    rw [mem_ball] at hy; linarith
  have point (y : E) (hy : y ∈ ball x δ) : (ε/2)^6 ≤ |u y|^6 := by
    apply pow_le_pow_left₀ (by linarith)
    have H := hδ hy
    have := abs_sub_abs_le_abs_sub (u x) (u y)
    rw [Real.dist_eq,abs_sub_comm] at H; linarith
  have hi : Integrable (fun y => |u y|^6) := by
    have := (integrable_norm_rpow_iff hu.1 (by norm_num : (6:ℝ≥0∞)≠0) (by norm_num)).2 hu
    simpa [Real.norm_eq_abs] using this
  have hA := setIntegral_mono_on (μ:=volume) (s:=ball x δ) (f:=fun _ => (ε/2)^6)
    (g:=fun y => |u y|^6) (integrableOn_const measure_ball_ne_top) hi.integrableOn
    measurableSet_ball point
  have hB := setIntegral_mono_set (μ:=volume) hi.integrableOn
    (f:=fun y => |u y|^6) (ae_of_all _ fun _ => by positivity) (ae_of_all _ sub)
  have := hN N le_rfl
  rw [setIntegral_const] at hA
  have m : volume.real (ball x δ)=volume.real (ball (0:E) δ) := by
    exact congrArg ENNReal.toReal (Measure.addHaar_ball_center volume x δ)
  dsimp [c] at this
  rw [m,smul_eq_mul] at hA
  change _ ≤ ∫ y in {y : E | (N:ℝ) ≤ ‖y‖}, |u y|^6 at hB
  change (∫ y in ball x δ, |u y|^6) ≤ _ at hB
  rw [mul_comm] at hA
  exact (hA.trans hB).not_gt this
end OMA.S_mo_57258.Proof
end

noncomputable section
namespace OMA.S_mo_57258.Proof
open Set Filter MeasureTheory Laplacian
open scoped Topology ContDiff InnerProductSpace ENNReal

theorem finite_energy : EnergyClass full := by
  have he : Summable (fun i => ∫ x, energyDensity (piece i) x) := by
    simp_rw [energy_scale]
    simpa only [Real.rpow_neg_one] using (summable_scale (q:= -1) (by norm_num)).mul_right (∫ x, energyDensity bump x)
  have hm : Summable (fun i => ∫ x, massDensity (piece i) x) := by
    simp_rw [mass_scale]
    have e (i : ℕ) : (scale i)^(-3:ℝ) = (scale i)^(-3:ℤ) := by
      exact_mod_cast Real.rpow_intCast (scale i) (-3)
    simpa only [e] using (summable_scale (q:= -3) (by norm_num)).mul_right (∫ x, massDensity bump x)
  have en := assemble energy_germ (fun i => energy_integrable (piece_smooth i) (piece_compact i))
    (fun i x => sq_nonneg _) he
  have ma := assemble mass_germ (fun i => mass_integrable (piece_smooth i) (piece_compact i))
    (fun i x => by dsimp [massDensity]; positivity) hm
  have smoothGrad := full_smooth.continuous_fderiv (by simp)
  have g : MemLp (fderiv ℝ full) 2 volume := by
    rw [← integrable_norm_rpow_iff smoothGrad.aestronglyMeasurable (by norm_num) (by norm_num)]
    norm_num
    exact en.1
  have u : MemLp full 6 volume := by
    rw [← integrable_norm_rpow_iff full_smooth.continuous.aestronglyMeasurable (by norm_num) (by norm_num)]
    norm_num [Real.norm_eq_abs]
    exact ma.1
  refine ⟨u,fderiv ℝ full,cut,g,fun n => ⟨cut_smooth n,cut_compact n⟩,ma.2,?_⟩
  have eq (n : ℕ) (x : E) : energyDensity (fun y => full y-cut n y) x =
      ‖fderiv ℝ full x-fderiv ℝ (cut n) x‖^2 := by
    rw [energyDensity, fderiv_fun_sub (full_smooth.differentiable (by simp) x)
      ((cut_smooth n).differentiable (by simp) x)]
  simpa only [eq] using en.2

theorem forcing_lp (p : ℝ) (hp : 0 < p) (hcrit : p < 3/2) :
    MemLp (fun x => -Δ full x) (ENNReal.ofReal p) volume := by
  have h : Summable (fun i => ∫ x, forcingDensity p (piece i) x) := by
    simp_rw [forcing_scale]
    exact (summable_scale (by linarith : 2*p-3<0)).mul_right _
  have aux := (assemble (forcing_germ hp.ne') (fun i => forcing_integrable (piece_smooth i)
    (piece_compact i) hp) (fun i x => Real.rpow_nonneg (abs_nonneg _) _) h).1
  have hmeas : AEStronglyMeasurable (fun x => -Δ full x) volume := (smooth_lap full_smooth).neg.aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hmeas
    (by simpa using hp) (by simp)]
  simp only [Real.norm_eq_abs,abs_neg, ENNReal.toReal_ofReal hp.le]
  exact aux

theorem witness (R : ℝ) : ∃ x : E, R ≤ ‖x‖ ∧ full x = 1 := by
  obtain ⟨i,hi⟩ := exists_nat_gt R
  refine ⟨center i,?_,full_self i⟩
  simp only [center,EuclideanSpace.norm_single,Real.norm_eq_abs]
  exact le_abs.mpr (Or.inl (by have := Nat.cast_nonneg (α:=ℝ) i; linarith))
end OMA.S_mo_57258.Proof
end

noncomputable section
namespace OMA.S_mo_57258.Proof
open Set Filter MeasureTheory Metric Laplacian
open scoped ENNReal Topology ContDiff InnerProductSpace


theorem positive_peaks (R : ℝ) :
    0 < volume {x : E | R < ‖x‖ ∧ 1/2 < full x} := by
  obtain ⟨x,hx,h⟩ := witness (R+1)
  have ho : IsOpen {x : E | R < ‖x‖ ∧ 1/2 < full x} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_const full_smooth.continuous)
  apply ho.measure_pos volume
  exact ⟨x,by linarith,by rw [h]; norm_num⟩
end OMA.S_mo_57258.Proof
end

noncomputable section
namespace OMA.S_mo_57258.Proof
open Set Filter MeasureTheory Laplacian
open scoped ENNReal Topology ContDiff InnerProductSpace

theorem amplitude (x : E) : |full x|≤1 := by
  rcases local_model x with ⟨i,_,h⟩|h
  · have eq : full x = piece i x := tsum_eq_single i (fun j hj => h.self_of_nhds j hj)
    rw [eq, piece,abs_of_nonneg bump.nonneg]; exact bump.le_one
  · simp [full,h.self_of_nhds]

theorem potential_forcing (a : E → ℝ) {p : ℝ} (hp : 1≤p) (hc : p<3/2)
    (ha : MemLp a (ENNReal.ofReal p) volume) :
    MemLp (fun x => -Δ full x + a x*full x) (ENNReal.ofReal p) volume := by
  have int : MemLp (fun x => a x*full x) (ENNReal.ofReal p) volume := by
    apply ha.norm.mono' (ha.1.mul full_smooth.continuous.aestronglyMeasurable)
    exact ae_of_all _ fun x => by
      change |a x * full x| ≤ |a x|
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (amplitude x)
  exact (forcing_lp p (by linarith) hc).add int

def positivePotential (x : E) : ℝ := (1+‖x‖)^(-4:ℝ)

theorem positivePotential_pos (x : E) : 0<positivePotential x := Real.rpow_pos_of_pos (by positivity) _

theorem positivePotential_lp (p : ℝ) (hp : 1≤p) : MemLp positivePotential (ENNReal.ofReal p) volume := by
  have h : Integrable positivePotential := integrable_one_add_norm (by norm_num : (Module.finrank ℝ E : ℝ)<4)
  have a : AEStronglyMeasurable positivePotential volume := h.1
  rw [← integrable_norm_rpow_iff a (by simp; linarith) (by simp), ENNReal.toReal_ofReal (by linarith)]
  have hc : Continuous positivePotential := (continuous_const.add continuous_norm).rpow_const (fun x => Or.inl (ne_of_gt (by positivity : 0 < 1+‖x‖)))
  apply h.mono' (hc.norm.rpow_const (fun _ => Or.inr (by linarith))).aestronglyMeasurable
  apply ae_of_all
  intro x
  have h1 : positivePotential x ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by norm_num)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_of_nonneg (positivePotential_pos x).le]
  exact Real.rpow_le_self_of_le_one (positivePotential_pos x).le h1 hp
end OMA.S_mo_57258.Proof
end

open OMA.S_mo_57258 OMA.S_mo_57258.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_57258.main := by
  refine ⟨fun u hu => ⟨tail hu.1,uniform_vanish hu.1⟩,
    full,positivePotential,full_smooth,finite_energy,witness,positive_peaks,
    positivePotential_pos,positivePotential_lp,?_⟩
  intro p hp hcrit a ha
  exact ⟨_,potential_forcing a hp hcrit ha,fun _ => rfl⟩
