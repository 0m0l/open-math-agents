import OMAStatements.S_mo_304936

namespace OMA.ParabolicHolder

open OMA.S_mo_304936 Set MeasureTheory Real
open scoped Topology
private def box := Ioo (-1/4:ℝ) (1/4:ℝ)
private def one : Field := fun _ _ => 1
private def zero : Field := fun _ _ => 0
private def affine (k h : ℝ) : Field := fun _ x => k*(x-h)

private theorem const_bound (c : ℝ) {Ω : Set ℝ} {T σ : ℝ} :
    Bound σ Ω T (fun _ _ => c) |c| := by
  refine ⟨abs_nonneg _,fun _ _ _ _ => le_rfl,?_⟩
  intro t ht s hs x hx y hy
  simp only [sub_self,abs_zero]
  exact mul_nonneg (abs_nonneg _) (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))

private theorem slope_bound {k h : ℝ} (hk : 0≤k) (hh : |h|≤1/4) :
    Bound (1/2) box 2 (affine k h) k := by
  refine ⟨hk,?_,?_⟩
  · intro t ht x hx
    change |k*(x-h)| ≤ k
    rw [abs_mul,abs_of_nonneg hk]
    apply mul_le_of_le_one_right hk
    have a : |x|≤1/4 := abs_le.mpr ⟨by linarith [hx.1],hx.2.le⟩
    linarith [abs_sub x h]
  · intro t ht s hs x hx y hy
    change |k*(x-h)-k*(y-h)|≤_
    rw [show k*(x-h)-k*(y-h)=k*(x-y) by ring,abs_mul,abs_of_nonneg hk]
    apply mul_le_mul_of_nonneg_left _ hk
    have d : |x-y|≤1 := abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
    have z := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (x-y)) d (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1)
    rw [Real.rpow_one] at z
    exact z.trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))

private theorem at_one (k h x : ℝ) : op 2 ∅ one one one zero zero zero (fun _ => 0) (affine k h) 1 x =
    1-exp (-|k*(x-h)|) := by
  let z := |k*(x-h)|
  let F := fun s : ℝ => exp ((s-1)*z)
  have hd (s : ℝ) : HasDerivAt F (z*exp ((s-1)*z)) s := by
    apply ((((hasDerivAt_id s).sub_const 1).mul_const z).exp).congr_deriv
    simp; ring
  have ci : Continuous (fun s : ℝ => z*exp ((s-1)*z)) := by fun_prop
  have calcI := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hd s) (ci.intervalIntegrable (μ:=volume) 0 1)
  unfold op
  simp only [zero_mul,zero_add]
  calc _ = ∫ s in (0:ℝ)..1, z*exp ((s-1)*z) := by
             apply intervalIntegral.integral_congr
             intro s hs
             rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hs
             have hi : (1:ℝ)∈Icc s 2 := ⟨hs.2,by norm_num⟩
             simp only [one,zero,kernel,affine,indicator_of_mem hi,one_mul,div_one,zero_add,
               zero_mul,intervalIntegral.integral_zero,neg_zero,exp_zero,mul_one,intervalIntegral.integral_const,
               smul_eq_mul]
             change z*exp (-((1-s)*z))=z*exp ((s-1)*z)
             congr 2; ring
       _ = _ := by rw [calcI]; simp [F,z]

private theorem exp_gap {z : ℝ} (hz : 0<z) (hz' : z≤1) : z≤2*(1-exp (-z)) := by
  have a := Real.add_one_le_exp z
  have ex := exp_pos z
  rw [Real.exp_neg]
  have h : (exp z)⁻¹≤(1+z)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have gap : z≤2*(1-(1+z)⁻¹) := by
    have pos : 0<1+z := by linarith
    field_simp
    nlinarith [mul_nonneg hz.le (sub_nonneg.mpr hz')]
  linarith

private theorem unstable (R : ℝ) (hR : 0<R) (L : ℝ) (hL : 0≤L) :
    ∃ u v : Field, Bound (1/2) box 2 u R ∧ Bound (1/2) box 2 v R ∧
      ∃ M, Bound (1/2) box 2 (fun t x => u t x-v t x) M ∧
        ¬Bound (1/2) box 2 (fun t x =>
          op 2 ∅ one one one zero zero zero (fun _ => 0) u t x-
          op 2 ∅ one one one zero zero zero (fun _ => 0) v t x) (L*M) := by
  let d := 1/(4*(1+L+R))
  let h := d^2
  have dp : 0<d := by dsimp [d]; positivity
  have small : d≤1/4 := by dsimp [d]; apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hdL : L*d<1 := by dsimp [d]; rw [mul_one_div,div_lt_one (by positivity)]; linarith
  have hdR : R*d<1 := by dsimp [d]; rw [mul_one_div,div_lt_one (by positivity)]; linarith
  have hpos : 0<h := sq_pos_of_pos dp
  have hs : h<1/4 := by dsimp [h]; nlinarith [mul_nonneg dp.le (sub_nonneg.mpr small)]
  have rh : 0<R*h := mul_pos hR hpos
  have rh' : R*h≤1 := by change R*d^2≤1; nlinarith [mul_le_mul_of_nonneg_right hdR.le dp.le]
  refine ⟨affine R 0,affine R h,slope_bound hR.le (by norm_num),slope_bound hR.le (by rw [abs_of_pos hpos]; exact hs.le),R*h,?_,?_⟩
  · have eq : (fun t x => affine R 0 t x-affine R h t x)=(fun _ _ => R*h) := by funext t x; unfold affine; ring
    rw [eq]
    simpa only [abs_of_pos rh] using (const_bound (R*h) (σ:=1/2) (T:=2) (Ω:=box))
  · intro bad
    have bx : (0:ℝ)∈box := by constructor <;> norm_num
    have bh : h∈box := ⟨by linarith,hs⟩
    have ti : (1:ℝ)∈Ioo 0 2 := by constructor <;> norm_num
    have z := bad.2.2 1 ti 1 ti h bh 0 bx
    simp only [at_one,sub_self,mul_zero,abs_zero,neg_zero,exp_zero,sub_zero,zero_sub,
      mul_neg,abs_neg,abs_of_pos rh,abs_of_pos hpos,Real.zero_rpow (by norm_num : (1/2:ℝ)/2≠0),add_zero] at z
    have root : h^(1/2:ℝ) = d := by rw [←Real.sqrt_eq_rpow]; exact Real.sqrt_sq dp.le
    rw [root] at z
    have gap := exp_gap rh rh'
    have g : |1-exp (-(R*h)) - -(1-exp (-(R*h)))|≥2*(1-exp (-(R*h))) := by
      calc _ ≤ 1-exp (-(R*h)) - -(1-exp (-(R*h))) := by ring_nf; rfl
           _ ≤ _ := le_abs_self _
    nlinarith [mul_lt_mul_of_pos_right hdL rh]

/-- With matching positive initial value and coefficient c, the two terms cancel
for every continuous time slice, giving a constant operator. -/
theorem matching_initial (u : Field) (x t T : ℝ) (ht : 0≤t) (hT : t≤T)
    (cu : Continuous (fun s => u s x)) :
    op T ∅ one one one zero zero zero (fun _ => 1) u t x=1 := by
  let g := fun s => |u s x|
  let H := fun s => exp (-(∫ z in s..t, g z))
  have cg : Continuous g := cu.abs
  have dh (s : ℝ) : HasDerivAt H (g s*H s) s := by
    have base := intervalIntegral.integral_hasDerivAt_left (cg.intervalIntegrable s t)
      (cg.stronglyMeasurableAtFilter volume (𝓝 s)) cg.continuousAt
    apply (base.neg.exp).congr_deriv
    simp [H]; ring
  have ci : Continuous (fun s => g s*H s) := cg.mul (continuous_iff_continuousAt.mpr fun s => (dh s).continuousAt)
  have ih := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => dh s) (ci.intervalIntegrable (μ:=volume) 0 t)
  have ker (s : ℝ) (hs : s≤t) : kernel T ∅ one one one zero zero zero u t x s = H s := by
    have hi : t∈Icc s T := ⟨hs,hT⟩
    simp [kernel,hi,one,zero,H,g]
  unfold op
  rw [ker 0 ht,one_mul]
  have eq : (∫ s in 0..t, one s x*one s x*|u s x| * kernel T ∅ one one one zero zero zero u t x s) =
      ∫ s in 0..t, g s*H s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    simp [one,ker s hs.2,g]
  rw [eq,ih]
  have endval : H t=1 := by simp [H]
  linarith

end OMA.ParabolicHolder

open OMA.S_mo_304936 OMA.ParabolicHolder Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304936.main) := by
  intro claim
  have reg : ∀ v ∈ [one,one,one,zero,zero,zero], ∃ M, Bound (1/2) (closure box) 2 v M := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with e|e|e|e|e|e <;> subst v <;> exact ⟨_,const_bound _⟩
  have res := claim (1/2) 2 box ∅ one one one zero zero zero (fun _ => 0)
    (by constructor <;> norm_num) (by norm_num) isOpen_Ioo (Metric.isBounded_Ioo _ _) (empty_subset _) reg
    ⟨1,by norm_num,by intros; exact le_rfl⟩ ⟨_,const_bound _⟩
  obtain ⟨L,hL,lip⟩ := res.2
  obtain ⟨u,v,hu,hv,M,delta,bad⟩ := unstable 1 (by norm_num) L hL
  exact bad (lip u v ⟨_,hu⟩ ⟨_,hv⟩ M delta)
