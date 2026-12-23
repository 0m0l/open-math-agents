import OMAStatements.S_mo_335217
import Mathlib

/-!
# The Hessian relative to a moving foot on the axis
Source: https://mathoverflow.net/questions/335217
Credit: @Cameron-Lyons

In parallel spectral frames the Fermi coframe is
  cosh(k) (s e) + sn(k,1) b,  b perpendicular to e.
Solve for b first. Its normality then determines s by one scalar
division, even if e has components in many distinct eigenspaces.
Differentiating the resulting Jacobi field gives the rank-one
correction to the fixed-foot Hessian. A second proof minimizes the
index form. Its sum-of-squares expression identifies the kernel.

For context on the fixed-point squared distance in locally symmetric
spaces see Ferreira and Xavier, CONTROLO 2006. Here the first endpoint
ranges over a geodesic, and the normal bundle may be twisted.
-/

namespace OMA.S_mo_335217

open Filter Set Function Real MeasureTheory
open scoped Topology BigOperators Real ContDiff

noncomputable section

/-! ## Zero modes and hyperbolic identities -/

lemma sn_zero (k : ℝ) : sn k 0 = 0 := by
  by_cases hk : k = 0 <;> simp [sn,hk]

lemma sn_pos {k : ℝ} (hk : 0 ≤ k) : 0 < sn k 1 := by
  rcases eq_or_lt_of_le hk with e | h
  · simp [sn,←e]
  rw [sn,if_neg h.ne',one_mul]
  exact div_pos (sinh_pos_iff.mpr h) h

lemma posA {k : ℝ} (hk : 0 ≤ k) : 0 < A k := div_pos (cosh_pos _) (sn_pos hk)

lemma Aflat : A 0 = 1 := by simp [A,sn]
lemma Bflat : B 0 = 1 := by simp [B,sn]

lemma scA {k : ℝ} (hk : 0 ≤ k) : sn k 1 * A k = cosh k :=
  mul_div_cancel₀ _ (sn_pos hk).ne'

lemma scB {k : ℝ} (hk : 0 ≤ k) : sn k 1 * B k = 1 :=
  mul_div_cancel₀ _ (sn_pos hk).ne'

lemma relation {k : ℝ} (hk : 0 ≤ k) : A k * cosh k - B k = k * sinh k := by
  rcases eq_or_lt_of_le hk with e | h
  · simp [←e,Aflat,Bflat]
  apply mul_left_cancel₀ (sn_pos hk).ne'
  rw [mul_sub,←mul_assoc,scA hk,scB hk,sn,if_neg h.ne',one_mul,←mul_assoc (sinh k / k),div_mul_cancel₀ _ h.ne']
  nlinarith [cosh_sq_sub_sinh_sq k]

lemma pythag {k : ℝ} (hk : 0 ≤ k) : A k ^ 2 - B k ^ 2 = k ^ 2 := by
  unfold A B
  rw [div_pow,div_pow,←sub_div,div_eq_iff (pow_ne_zero _ (sn_pos hk).ne')]
  rcases eq_or_lt_of_le hk with e | h
  · simp [←e]
  rw [sn,if_neg h.ne',one_mul,div_pow,mul_div_cancel₀ _ (pow_ne_zero _ h.ne')]
  nlinarith [cosh_sq_sub_sinh_sq k]

/-! ## Parallel Jacobi fields -/

section

lemma d_sn (k t : ℝ) : HasDerivAt (sn k) (cosh (t*k)) t := by
  by_cases e : k = 0
  · subst k
    change HasDerivAt (fun s => sn 0 s) _ _
    simpa [sn] using hasDerivAt_id' t
  change HasDerivAt (fun s => if k = 0 then s else sinh (s*k)/k) _ _
  simp only [if_neg e]
  convert! (((hasDerivAt_id' t).mul_const k).sinh.div_const k) using 1
  field_simp

lemma sn_smooth (k : ℝ) : ContDiff ℝ ∞ (sn k) := by
  unfold sn
  by_cases e : k = 0 <;> simp only [e, ↓reduceIte] <;> fun_prop

lemma sn_scale (k t : ℝ) : k^2*sn k t = k*sinh (t*k) := by
  by_cases e : k = 0
  · simp [e]
  rw [sn,if_neg e]
  field_simp

variable {n : ℕ} (k e : V n) (s : ℝ) (b : V n) (i : Fin n)

lemma jac_smooth : ContDiff ℝ ∞ (field k e s b i) := by
  unfold field
  exact (show ContDiff ℝ ∞ (fun t => cosh (t*k i)*(s*e i)) by fun_prop).add
    ((sn_smooth _).mul contDiff_const)

lemma d_jac (t : ℝ) : deriv (field k e s b i) t =
    k i * sinh (t*k i) * (s*e i) + cosh (t*k i) * b i := by
  convert! (((hasDerivAt_id' t).mul_const (k i)).cosh.mul_const (s*e i) |>.add
    ((d_sn (k i) t).mul_const (b i))).deriv using 1
  ring

lemma dd_jac (t : ℝ) : deriv (deriv (field k e s b i)) t = k i^2 * field k e s b i t := by
  have h := (hasDerivAt_id' t).mul_const (k i)
  rw [funext (d_jac k e s b i)]
  unfold field
  refine ((((h.sinh.const_mul (k i)).mul_const (s * e i)).add
    (h.cosh.mul_const (b i))).deriv.trans ?_)
  linear_combination -(b i) * sn_scale (k i) t

end

/-! ## Recovering the speed of the foot and the normal velocity -/

section

variable {n : ℕ} {k e : V n} (hk : ∀ i, 0 ≤ k i) (he : pair e e = 1)

include hk he in
lemma den_pos : 0 < den k e := by
  have hn : ∃ i, e i ≠ 0 := by
    by_contra! h
    simp [pair,h] at he
  obtain ⟨i,hi⟩ := hn
  exact Finset.sum_pos' (fun j _ => mul_nonneg (posA (hk j)).le (sq_nonneg _))
    ⟨i,Finset.mem_univ _,mul_pos (posA (hk i)) (sq_pos_of_ne_zero hi)⟩

def transverse (k e z : V n) (s : ℝ) : V n :=
  fun i => B (k i)*z i - A (k i)*e i*s

include hk in
lemma trans_coframe (s : ℝ) (b : V n) : transverse k e (coframe k e s b) s = b := by
  ext i
  simp only [transverse,coframe,field,one_mul,A,B]
  have h := (sn_pos (hk i)).ne'
  field_simp
  ring

include hk in
lemma coframe_trans (z : V n) (s : ℝ) : coframe k e s (transverse k e z s) = z := by
  ext i
  simp only [transverse,coframe,field,one_mul,A,B]
  have h := (sn_pos (hk i)).ne'
  field_simp
  ring

include hk he in
lemma normal_iff (z : V n) (s : ℝ) : pair e (transverse k e z s) = 0 ↔ speed k e z = s := by
  have h : pair e (transverse k e z s) =
      (∑ i, B (k i)*e i*z i) - s*den k e := by
    rw [pair,den,Finset.mul_sum,←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by simp only [transverse]; ring)
  rw [h,speed,div_eq_iff (den_pos hk he).ne',sub_eq_zero]

include hk he in
lemma speed_eq (s : ℝ) {b : V n} (h : pair e b = 0) : speed k e (coframe k e s b) = s := by
  rw [←normal_iff hk he,trans_coframe hk,h]

include hk he in
lemma unique_speed (z : V n) :
    ∃! p : ℝ × V n, pair e p.2 = 0 ∧ coframe k e p.1 p.2 = z := by
  refine ⟨(speed k e z, transverse k e z (speed k e z)),
    ⟨(normal_iff hk he _ _).mpr rfl,coframe_trans hk _ _⟩,?_⟩
  rintro ⟨s,b⟩ ⟨hn,hz⟩
  change coframe k e s b = z at hz
  subst z
  rw [speed_eq hk he s hn,trans_coframe hk]

end

/-! ## The moving-foot Hessian and its symmetry -/

section

variable {n : ℕ} {k e : V n}

lemma start_value (k e : V n) (s : ℝ) (b : V n) (i : Fin n) :
    field k e s b i 0 = s * e i := by simp [field,sn_zero]

lemma start_deriv (k e : V n) (s : ℝ) (b : V n) (i : Fin n) :
    deriv (field k e s b i) 0 = b i := by simp [d_jac]

lemma end_deriv (hk : ∀ i, 0 ≤ k i) (he : pair e e = 1)
    (s : ℝ) {b : V n} (hb : pair e b = 0) (i : Fin n) :
    deriv (field k e s b i) 1 = H k e (coframe k e s b) i := by
  rw [d_jac,H,speed_eq hk he s hb]
  simp only [coframe,field,one_mul]
  linear_combination -s*e i*relation (hk i) - b i*scA (hk i)

lemma speed_sum (hk : ∀ i, 0 ≤ k i) (he : pair e e = 1) (z : V n) :
    ∑ i, B (k i)*e i*z i = den k e * speed k e z := by
  rw [speed,mul_div_cancel₀ _ (den_pos hk he).ne']

lemma bilinear (hk : ∀ i, 0 ≤ k i) (he : pair e e = 1) (z w : V n) :
    pair w (H k e z) = (∑ i, A (k i) * w i * z i) - den k e * speed k e w * speed k e z := by
  rw [pair,←speed_sum hk he w,Finset.sum_mul,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by simp only [H];ring)

lemma symmetry (hk : ∀ i, 0 ≤ k i) (he : pair e e = 1) (z w : V n) :
    pair w (H k e z) = pair z (H k e w) := by
  rw [bilinear hk he,bilinear hk he w z,mul_right_comm (den k e)]
  exact congrArg (fun y => y - den k e * speed k e z * speed k e w)
    (Finset.sum_congr rfl (fun i _ => by ring))

end

/-! ## Pairing a Jacobi field with an arbitrary variation -/

section

variable {n : ℕ}

def integrand (k : ℝ) (U W : ℝ → ℝ) (t : ℝ) :=
  deriv U t * deriv W t + (k * U t) * (k * W t)

def mixed (k : V n) (J W : Fin n → ℝ → ℝ) :=
  ∑ i, ∫ t in (0 : ℝ)..1, integrand (k i) (J i) (W i) t

lemma mixed_self (k : V n) (J : Fin n → ℝ → ℝ) :
    mixed k J J = indexForm k J := by simp only [mixed,indexForm,integrand,sq]

lemma regular {k : ℝ} {U W : ℝ → ℝ} (cu : ContDiff ℝ 1 U) (cw : ContDiff ℝ 1 W) :
    IntervalIntegrable (integrand k U W) volume 0 1 :=
  (((cu.continuous_deriv le_rfl).mul (cw.continuous_deriv le_rfl)).add
    ((continuous_const.mul cu.continuous).mul
      (continuous_const.mul cw.continuous))).intervalIntegrable _ _

lemma first_variation (k e : V n) (s : ℝ) (b : V n) (i : Fin n)
    (W : ℝ → ℝ) (cw : ContDiff ℝ 1 W) :
    (∫ t in (0 : ℝ)..1, integrand (k i) (field k e s b i) W t) =
      deriv (field k e s b i) 1 * W 1 - b i * W 0 := by
  rw [←start_deriv k e s b i]
  have c : ContDiff ℝ 1 (field k e s b i) := (jac_smooth k e s b i).of_le (by simp)
  have c' : ContDiff ℝ 1 (deriv (field k e s b i)) :=
    ContDiff.deriv' ((jac_smooth k e s b i).of_le (by exact WithTop.coe_le_coe.mpr (show (1:ℕ∞) + 1 ≤ ⊤ from le_top)))
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun t => deriv (field k e s b i) t * W t) _ (regular c cw)
  intro x _
  convert! (c'.differentiable one_ne_zero x).hasDerivAt.mul
    (cw.differentiable one_ne_zero x).hasDerivAt using 1
  rw [integrand,dd_jac]
  ring

end

/-! ## The full minimum principle -/

section

variable {n : ℕ} {k e : V n}

lemma index_bound {J W : Fin n → ℝ → ℝ} (hj : ∀ i, ContDiff ℝ 1 (J i))
    (hw : ∀ i, ContDiff ℝ 1 (W i)) :
    2 * mixed k J W ≤ indexForm k J + indexForm k W := by
  rw [←mixed_self,←mixed_self,mixed,mixed,mixed,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have ij := regular (k:=k i) (hj i) (hj i)
  have iw := regular (k:=k i) (hw i) (hw i)
  have ib := regular (k:=k i) (hj i) (hw i)
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add ij iw]
  apply intervalIntegral.integral_mono_on zero_le_one (ib.const_mul 2) (ij.add iw)
  intro t _
  simp only [integrand]
  nlinarith [sq_nonneg (deriv (J i) t - deriv (W i) t),
    sq_nonneg (k i * J i t - k i * W i t)]

lemma mixed_eval (hk : ∀ i, 0 ≤ k i) (he : pair e e = 1)
    (s : ℝ) {b : V n} (hb : pair e b = 0)
    {W : Fin n → ℝ → ℝ} (hw : admitted e (coframe k e s b) W) :
    mixed k (field k e s b) W = pair (coframe k e s b) (H k e (coframe k e s b)) := by
  obtain ⟨hw,⟨a,ha⟩,hz⟩ := hw
  have hg : mixed k (field k e s b) W =
      pair (coframe k e s b) (H k e (coframe k e s b)) - a * pair e b := by
    rw [mixed,pair,pair,Finset.mul_sum,←Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [first_variation k e s b i (W i) (hw i),end_deriv hk he s hb,ha,hz]
    ring
  rwa [hb,mul_zero,sub_zero] at hg

lemma least_index (hk : ∀ i, 0 ≤ k i) (he : pair e e = 1) (z : V n) :
    IsLeast (indexForm k '' {W | admitted e z W}) (pair z (H k e z)) := by
  obtain ⟨⟨s,b⟩,⟨hb,hz⟩,_⟩ := unique_speed hk he z
  change coframe k e s b = z at hz
  subst z
  have j : admitted e (coframe k e s b) (field k e s b) :=
    ⟨fun i => (jac_smooth k e s b i).of_le (by simp),⟨s,start_value k e s b⟩,fun i => rfl⟩
  have eq := mixed_eval hk he s hb j
  rw [mixed_self] at eq
  refine ⟨⟨_,j,eq⟩,?_⟩
  rintro _ ⟨W,hW,rfl⟩
  have m := index_bound (k:=k) j.1 (show admitted e (coframe k e s b) W from hW).1
  rw [mixed_eval hk he s hb hW,eq] at m
  linarith

end

/-! ## An exact nonnegative decomposition and its equality case -/

section

variable {n : ℕ} {k e : V n}

def part (k e z : V n) (i : Fin n) :=
  ((k i*z i)^2 + (transverse k e z (speed k e z) i)^2) / A (k i)

lemma positive_part (hk : ∀ i, 0 ≤ k i) (z : V n) (i : Fin n) :
    0 ≤ part k e z i := div_nonneg (by positivity) (posA (hk i)).le

lemma sum_part (hk : ∀ i, 0 ≤ k i) (he : pair e e = 1) (z : V n) :
    pair z (H k e z) = ∑ i, part k e z i := by
  have u := (normal_iff hk he z (speed k e z)).mpr rfl
  calc
    _ = pair z (H k e z) - speed k e z * pair e (transverse k e z (speed k e z)) := by rw [u];ring
    _ = _ := by
      rw [pair,pair,Finset.mul_sum,←Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [part,eq_div_iff (posA (hk i)).ne',H,transverse]
      linear_combination z i ^ 2 * pythag (hk i)

lemma nonneg_H (hk : ∀ i, 0 ≤ k i) (he : pair e e = 1) (z : V n) :
    0 ≤ pair z (H k e z) := by
  rw [sum_part hk he]
  exact Finset.sum_nonneg (fun i _ => positive_part hk z i)

lemma kernel_H (hk : ∀ i, 0 ≤ k i) (he : pair e e = 1) (z : V n) :
    pair z (H k e z) = 0 ↔ (∃ s, ∀ i, z i = s*e i) ∧ ∀ i, k i*z i = 0 := by
  constructor
  · intro h
    rw [sum_part hk he,Finset.sum_eq_zero_iff_of_nonneg (fun i _ => positive_part hk z i)] at h
    have a (i : Fin n) : k i*z i = 0 ∧ transverse k e z (speed k e z) i = 0 := by
      have q := h i (Finset.mem_univ i)
      rw [part,div_eq_zero_iff] at q
      have r := q.resolve_right (posA (hk i)).ne'
      constructor <;> nlinarith [sq_nonneg (k i*z i),sq_nonneg (transverse k e z (speed k e z) i)]
    refine ⟨⟨speed k e z,fun i => ?_⟩,fun i => (a i).1⟩
    obtain ⟨v,t⟩ := a i
    rw [transverse] at t
    rcases mul_eq_zero.mp v with l | l
    · rw [l,Aflat,Bflat] at t
      linarith
    · rw [l,mul_zero,zero_sub,neg_eq_zero,mul_assoc] at t
      exact l.trans (mul_left_cancel₀ (posA (hk i)).ne' (by rw [mul_zero,mul_comm (speed k e z),t])).symm
  · rintro ⟨⟨s,hs⟩,hz⟩
    have t : transverse k e z s = 0 := by
      ext i
      rw [transverse,Pi.zero_apply]
      rcases mul_eq_zero.mp (hz i) with l | l
      · rw [l,Aflat,Bflat,hs];ring
      · rw [l,mul_zero,mul_assoc,mul_comm (e i),←hs,l];ring
    have b := (normal_iff hk he z s).mp (by simp [t,pair])
    rw [sum_part hk he]
    exact Finset.sum_eq_zero fun i _ => by simp [part,b,t,hz]

end

/-! ## Frame independence, including quotient holonomy -/

section

variable {n : ℕ} {k l : V n} {T : Fin n → V n}

lemma rotate_scalar (h : compatible k l T) (g : ℝ → ℝ) (x : V n) (i : Fin n) :
    rotate T (fun j => g (k j)*x j) i = g (l i) * rotate T x i := by
  rw [rotate,rotate,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases e : T i j = 0
  · simp [e]
  rw [h.2 i j e]
  ring

lemma twisted_den (h : compatible k l T) (e : V n) : den l (rotate T e) = den k e := by
  have eq := h.1 (fun j => A (k j)*e j) e
  simp only [pair,rotate_scalar h A e] at eq
  simpa only [den,sq,←mul_assoc] using eq

lemma twisted_speed (h : compatible k l T) (e z : V n) :
    speed l (rotate T e) (rotate T z) = speed k e z := by
  have eq := h.1 (fun j => B (k j)*e j) z
  simp only [pair,rotate_scalar h B e] at eq
  rw [speed,speed,twisted_den h,eq]

lemma twisted_frame (h : compatible k l T) (e : V n) (s : ℝ) (b : V n) :
    coframe l (rotate T e) s (rotate T b) = rotate T (coframe k e s b) := by
  ext i
  simp only [coframe,field,one_mul,rotate,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases u : T i j = 0
  · simp [u]
  rw [h.2 i j u]
  ring

lemma twisted_H (h : compatible k l T) (e z : V n) :
    H l (rotate T e) (rotate T z) = rotate T (H k e z) := by
  ext i
  unfold H
  rw [twisted_speed h]
  simp only [rotate,Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases u : T i j = 0
  · simp [u]
  rw [h.2 i j u]
  ring

end

end

end OMA.S_mo_335217

open OMA.S_mo_335217

theorem OMA.solution : type_of% @OMA.S_mo_335217.main := by
  intro n k e hk he
  refine ⟨den_pos hk he,?_,unique_speed hk he,?_,?_,symmetry hk he,?_⟩
  · exact fun s b i => ⟨start_value _ _ _ _ _,start_deriv _ _ _ _ _,dd_jac _ _ _ _ _⟩
  · exact fun s _ hb => ⟨speed_eq hk he s hb,end_deriv hk he s hb⟩
  · exact fun z => ⟨least_index hk he z,nonneg_H hk he z,kernel_H hk he z⟩
  · exact fun _ _ h => ⟨twisted_frame h e,twisted_H h e⟩
