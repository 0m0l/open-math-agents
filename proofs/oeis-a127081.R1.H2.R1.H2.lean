import OMAReductions.R_oeis_a127081_R1_H2_R1
import Mathlib

-- Credit: @para1lel

/-!
# A Delsarte bound on a central hyperplane

In dimension 23 the degree-ten auxiliary polynomial has a positive expansion
in zonal kernels. It gives an upper bound of 130340 for every unit code
with off-diagonal inner products at most 1/2. This uses no hemisphere assumption.

The Gram raising argument and the conversion to unit vectors below are
adapted from @Ethant35, OMA PR 262073. Here we use primitive integral
kernels in fixed dimension and carry the construction up to degree ten.
Desk note 2532172 by @ordinarybob also proposed a degree-ten argument
for this target, with different roots and a tensor construction.
-/
namespace CentralCode
open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1591b7faf16f3d32aa72069590745e8a76dadd2b/reductions/wp-kissing-number-problem-for-dimensions-other-than-1-2-3-4-8-and-24.R3.lean (via LTS Wiki)
/-- Extend differentiation at zero linearly off its natural domain.
Only identities on differentiable polynomials will be used. -/
lemma derivative_extension :
    ∃ D : (ℝ → ℝ) →ₗ[ℝ] ℝ, ∀ (f : ℝ → ℝ) (r : ℝ), HasDerivAt f r 0 → D f = r := by
  let W : Submodule ℝ (ℝ → ℝ) :=
    { carrier := {f | DifferentiableAt ℝ f 0}
      add_mem' := fun h g => DifferentiableAt.add h g
      zero_mem' := differentiableAt_const _
      smul_mem' := fun c _ h => DifferentiableAt.const_smul h c }
  let L : W →ₗ[ℝ] ℝ :=
    { toFun := fun f => deriv f.1 0
      map_add' := by
        intro f g
        exact ((DifferentiableAt.hasDerivAt f.2).add
          (DifferentiableAt.hasDerivAt g.2)).deriv
      map_smul' := by
        intro c f
        exact ((DifferentiableAt.hasDerivAt f.2).const_smul c).deriv }
  obtain ⟨D,hD⟩ := L.exists_extend
  refine ⟨D, fun f r h => ?_⟩
  exact (LinearMap.congr_fun hD (⟨f,h.differentiableAt⟩ : W)).trans h.deriv

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1591b7faf16f3d32aa72069590745e8a76dadd2b/reductions/wp-kissing-number-problem-for-dimensions-other-than-1-2-3-4-8-and-24.R3.lean (via LTS Wiki)
/-- Apply a single linear functional to a vector of functions before
taking a dot product against a fixed vector. -/
lemma map_dot {n : ℕ} (D : (ℝ → ℝ) →ₗ[ℝ] ℝ)
    (f : ℝ → Fin n → ℝ) (v : Fin n → ℝ) (a b : ℝ) :
    (fun k => a*f 0 k - b*D (fun t => f t k)) ⬝ᵥ v =
      a*(f 0 ⬝ᵥ v) - b*D (fun t => f t ⬝ᵥ v) := by
  have e : (fun t => f t ⬝ᵥ v) = ∑ k, v k • (fun t => f t k) := by
    funext t
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,dotProduct]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [e,map_sum]
  simp only [map_smul,smul_eq_mul,dotProduct,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1591b7faf16f3d32aa72069590745e8a76dadd2b/reductions/wp-kissing-number-problem-for-dimensions-other-than-1-2-3-4-8-and-24.R3.lean (via LTS Wiki)
lemma shift_dot {d : ℕ} (x y : Fin d → ℝ) (i : Fin d) (t : ℝ) :
    ((x + t • Pi.single i 1) ⬝ᵥ (x + t • Pi.single i 1) =
      x ⬝ᵥ x + 2*x i*t + t^2) ∧
    ((x + t • Pi.single i 1) ⬝ᵥ y = x ⬝ᵥ y + y i*t) := by
  simp only [add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,
    dotProduct_single,single_dotProduct, Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul]
  constructor <;> ring

set_option maxHeartbeats 1200000 in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1591b7faf16f3d32aa72069590745e8a76dadd2b/reductions/wp-kissing-number-problem-for-dimensions-other-than-1-2-3-4-8-and-24.R3.lean (via LTS Wiki)
/-- Gram matrices stay positive under the harmonic raising operation in
each variable. The two one-variable derivative identities are scalar
polynomial calculations. -/
lemma gram_raise {d : ℕ} (a b : ℝ) (hb : 0 < b)
    (p A B C D E F q : ℝ → ℝ → ℝ)
    (hp : ∃ (n : ℕ) (f : (Fin d → ℝ) → Fin n → ℝ) (c : ℝ), 0 < c ∧
      ∀ x y, f x ⬝ᵥ f y = c * p ((x ⬝ᵥ x)*(y ⬝ᵥ y)) (x ⬝ᵥ y))
    (left : ∀ X Y z s t : ℝ, ∃ h : ℝ,
      HasDerivAt (fun r : ℝ => p ((X+2*s*r+r^2)*Y) (z+t*r)) h 0 ∧
      a*s*p (X*Y) z - X*h = s*A (X*Y) z + X*t*B (X*Y) z)
    (right : ∀ X Y z s t : ℝ, ∃ h : ℝ,
      HasDerivAt (fun r : ℝ => s*A (X*(Y+2*t*r+r^2)) (z+s*r) +
        X*(t+r)*B (X*(Y+2*t*r+r^2)) (z+s*r)) h 0 ∧
      a*t*(s*A (X*Y) z + X*t*B (X*Y) z) - Y*h =
        s*t*C (X*Y) z + X*t^2*D (X*Y) z + Y*s^2*E (X*Y) z + F (X*Y) z)
    (sum : ∀ u z : ℝ, z*C u z + u*(D u z + E u z) + d*F u z = b*q u z) :
    ∃ (n : ℕ) (f : (Fin d → ℝ) → Fin n → ℝ) (c : ℝ), 0 < c ∧
      ∀ x y, f x ⬝ᵥ f y = c * q ((x ⬝ᵥ x)*(y ⬝ᵥ y)) (x ⬝ᵥ y) := by
  obtain ⟨n,f,c,hc,hp⟩ := hp
  obtain ⟨L,hL⟩ := derivative_extension
  let g (x : Fin d → ℝ) (i : Fin d) (k : Fin n) :=
    a*x i*f x k - (x ⬝ᵥ x)*L (fun t => f (x + t • Pi.single i 1) k)
  have gdot (x : Fin d → ℝ) (i : Fin d) (v : Fin n → ℝ) :
      g x i ⬝ᵥ v = a*x i*(f x ⬝ᵥ v) -
        (x ⬝ᵥ x)*L (fun t => f (x + t • Pi.single i 1) ⬝ᵥ v) := by
    let l (t : ℝ) := f (x + t • Pi.single i 1)
    have h0 : l 0 = f x := by simp [l]
    have h := map_dot L l v (a*x i) (x ⬝ᵥ x)
    rw [h0] at h
    exact h
  have gf (x y : Fin d → ℝ) (i : Fin d) :
      g x i ⬝ᵥ f y = c * (x i*A ((x ⬝ᵥ x)*(y ⬝ᵥ y)) (x ⬝ᵥ y) +
        (x ⬝ᵥ x)*y i*B ((x ⬝ᵥ x)*(y ⬝ᵥ y)) (x ⬝ᵥ y)) := by
    obtain ⟨h,hder,he⟩ := left (x ⬝ᵥ x) (y ⬝ᵥ y) (x ⬝ᵥ y) (x i) (y i)
    rw [gdot x]
    simp only [hp,(shift_dot x y i _).1,(shift_dot x y i _).2]
    rw [hL _ _ (hder.const_mul c)]
    linear_combination c * he
  have gg (x y : Fin d → ℝ) (i : Fin d) :
      g x i ⬝ᵥ g y i = c * (x i*y i*C ((x ⬝ᵥ x)*(y ⬝ᵥ y)) (x ⬝ᵥ y) +
        (x ⬝ᵥ x)*(y i)^2*D ((x ⬝ᵥ x)*(y ⬝ᵥ y)) (x ⬝ᵥ y) +
        (y ⬝ᵥ y)*(x i)^2*E ((x ⬝ᵥ x)*(y ⬝ᵥ y)) (x ⬝ᵥ y) +
        F ((x ⬝ᵥ x)*(y ⬝ᵥ y)) (x ⬝ᵥ y)) := by
    obtain ⟨h,hder,he⟩ := right (x ⬝ᵥ x) (y ⬝ᵥ y) (x ⬝ᵥ y) (x i) (y i)
    rw [dotProduct_comm,gdot y]
    simp only [dotProduct_comm _ (g x i),gf,(shift_dot y x i _).1,dotProduct_add,
      dotProduct_smul,dotProduct_single,Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,
      smul_eq_mul,mul_one]
    simp_rw [mul_comm _ (x i)]
    rw [hL _ _ (hder.const_mul c)]
    linear_combination c * he
  let G (x : Fin d → ℝ) (j : Fin (d*n)) :=
    g x (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  refine ⟨d*n,G,c*b,mul_pos hc hb,?_⟩
  intro x y
  have hg : G x ⬝ᵥ G y = ∑ i, g x i ⬝ᵥ g y i := by
    unfold dotProduct
    rw [← Equiv.sum_comp (finProdFinEquiv (m:=d) (n:=n)), Fintype.sum_prod_type]
    simp only [G,Equiv.symm_apply_apply]
  rw [hg]
  simp only [gg,← Finset.mul_sum,Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul, sq]
  have e := sum ((x ⬝ᵥ x)*(y ⬝ᵥ y)) (x ⬝ᵥ y)
  unfold dotProduct at *
  linear_combination c * e

/- Write u = (x · x)(y · y), z = x · y. Start with H₁ = z. The
successive Hₗ on the unit sphere are positive multiples of the usual
Gegenbauer kernels. No general positivity theorem is needed here.

For degree l put a = d+2l−2. On each component of the feature map the
raising operator is a xᵢ − ‖x‖² ∂ᵢ. In the first variable this sends the
kernel p to xᵢ A + ‖x‖² yᵢ B, with A = a p − 2u ∂ᵤ p and B = −∂z p.
Repeating in y gives the C,D,E,F terms of gram_raise. Every use below
has only scalar derivative identities and a polynomial identity left. -/

abbrev Realizes (p : ℝ → ℝ → ℝ) : Prop :=
  ∃ (k : ℕ) (f : (Fin 23 → ℝ) → Fin k → ℝ) (c : ℝ), 0 < c ∧
    ∀ x y, f x ⬝ᵥ f y = c * p ((x ⬝ᵥ x)*(y ⬝ᵥ y)) (x ⬝ᵥ y)

lemma kernel1 : Realizes (fun _ z => z) := by
  exact ⟨23,id,1,by norm_num,fun x y => by simp⟩

set_option maxHeartbeats 2400000 in
lemma kernel2 : Realizes (fun u z => 23*z^2 - u) := by
  refine gram_raise (d := 23) 23 23 (by norm_num)
    (fun _ z => z)
    (fun _ z => 23*z)
    (fun _ _ => -1)
    (fun _ z => 529*z)
    (fun _ _ => -23)
    (fun _ _ => -23)
    (fun u _ => u)
    (fun u z => 23*z^2 - u)
    kernel1 ?_ ?_ ?_
  · intro X Y z s t
    have hr := hasDerivAt_id' (0:ℝ)
    have hz := (hr.const_mul t).const_add z
    have hp := hz
    refine ⟨_, hp, ?_⟩
    norm_num
    ring
  · intro X Y z s t
    have hr := hasDerivAt_id' (0:ℝ)
    have hz := (hr.const_mul s).const_add z
    have ht := hr.const_add t
    have hA := (hz.const_mul (23:ℝ))
    have hB := (hasDerivAt_const (0:ℝ) (-1:ℝ))
    refine ⟨_, (hA.const_mul s).fun_add ((ht.const_mul X).fun_mul hB), ?_⟩
    norm_num
    ring
  · intro u z
    norm_num
    ring

set_option maxHeartbeats 2400000 in
lemma kernel3 : Realizes (fun u z => 25*z^3 - 3*(u*z)) := by
  refine gram_raise (d := 23) 25 575 (by norm_num)
    (fun u z => 23*z^2 - u)
    (fun u z => 575*z^2 - 23*u)
    (fun _ z => -46*z)
    (fun u z => 14375*z^2 - 483*u)
    (fun _ z => -1150*z)
    (fun _ z => -1150*z)
    (fun u z => 46*(u*z))
    (fun u z => 25*z^3 - 3*(u*z))
    kernel2 ?_ ?_ ?_
  · intro X Y z s t
    have hr := hasDerivAt_id' (0:ℝ)
    have hu := (((hr.const_mul (2*s)).const_add X).fun_add (hr.fun_pow 2)).mul_const Y
    have hz := (hr.const_mul t).const_add z
    have hp := (((hz.fun_pow 2).const_mul (23:ℝ)).fun_sub
      hu)
    refine ⟨_, hp, ?_⟩
    norm_num
    ring
  · intro X Y z s t
    have hr := hasDerivAt_id' (0:ℝ)
    have hu := (((hr.const_mul (2*t)).const_add Y).fun_add (hr.fun_pow 2)).const_mul X
    have hz := (hr.const_mul s).const_add z
    have ht := hr.const_add t
    have hA := (((hz.fun_pow 2).const_mul (575:ℝ)).fun_sub
      (hu.const_mul (23:ℝ)))
    have hB := (hz.const_mul (-46:ℝ))
    refine ⟨_, (hA.const_mul s).fun_add ((ht.const_mul X).fun_mul hB), ?_⟩
    norm_num
    ring
  · intro u z
    norm_num
    ring

set_option maxHeartbeats 2400000 in
lemma kernel4 : Realizes (fun u z => 225*z^4 - 50*(u*z^2) + u^2) := by
  refine gram_raise (d := 23) 27 81 (by norm_num)
    (fun u z => 25*z^3 - 3*(u*z))
    (fun u z => 675*z^3 - 75*(u*z))
    (fun u z => -75*z^2 + 3*u)
    (fun u z => 18225*z^3 - 1725*(u*z))
    (fun u z => -2025*z^2 + 75*u)
    (fun u z => -2025*z^2 + 75*u)
    (fun u z => 75*(u*z^2) - 3*u^2)
    (fun u z => 225*z^4 - 50*(u*z^2) + u^2)
    kernel3 ?_ ?_ ?_
  · intro X Y z s t
    have hr := hasDerivAt_id' (0:ℝ)
    have hu := (((hr.const_mul (2*s)).const_add X).fun_add (hr.fun_pow 2)).mul_const Y
    have hz := (hr.const_mul t).const_add z
    have hp := (((hz.fun_pow 3).const_mul (25:ℝ)).fun_sub
      ((hu.fun_mul hz).const_mul (3:ℝ)))
    refine ⟨_, hp, ?_⟩
    norm_num
    ring
  · intro X Y z s t
    have hr := hasDerivAt_id' (0:ℝ)
    have hu := (((hr.const_mul (2*t)).const_add Y).fun_add (hr.fun_pow 2)).const_mul X
    have hz := (hr.const_mul s).const_add z
    have ht := hr.const_add t
    have hA := (((hz.fun_pow 3).const_mul (675:ℝ)).fun_sub
      ((hu.fun_mul hz).const_mul (75:ℝ)))
    have hB := (((hz.fun_pow 2).const_mul (-75:ℝ)).fun_add
      (hu.const_mul (3:ℝ)))
    refine ⟨_, (hA.const_mul s).fun_add ((ht.const_mul X).fun_mul hB), ?_⟩
    norm_num
    ring
  · intro u z
    norm_num
    ring

set_option maxHeartbeats 2400000 in
lemma kernel5 : Realizes (fun u z => 261*z^5 - 90*(u*z^3) + 5*(u^2*z)) := by
  refine gram_raise (d := 23) 29 725 (by norm_num)
    (fun u z => 225*z^4 - 50*(u*z^2) + u^2)
    (fun u z => 6525*z^4 - 1350*(u*z^2) + 25*u^2)
    (fun u z => -900*z^3 + 100*(u*z))
    (fun u z => 189225*z^4 - 33750*(u*z^2) + 525*u^2)
    (fun u z => -26100*z^3 + 2700*(u*z))
    (fun u z => -26100*z^3 + 2700*(u*z))
    (fun u z => 900*(u*z^3) - 100*(u^2*z))
    (fun u z => 261*z^5 - 90*(u*z^3) + 5*(u^2*z))
    kernel4 ?_ ?_ ?_
  · intro X Y z s t
    have hr := hasDerivAt_id' (0:ℝ)
    have hu := (((hr.const_mul (2*s)).const_add X).fun_add (hr.fun_pow 2)).mul_const Y
    have hz := (hr.const_mul t).const_add z
    have hp := ((((hz.fun_pow 4).const_mul (225:ℝ)).fun_sub
      ((hu.fun_mul (hz.fun_pow 2)).const_mul (50:ℝ))).fun_add
      (hu.fun_pow 2))
    refine ⟨_, hp, ?_⟩
    norm_num
    ring
  · intro X Y z s t
    have hr := hasDerivAt_id' (0:ℝ)
    have hu := (((hr.const_mul (2*t)).const_add Y).fun_add (hr.fun_pow 2)).const_mul X
    have hz := (hr.const_mul s).const_add z
    have ht := hr.const_add t
    have hA := ((((hz.fun_pow 4).const_mul (6525:ℝ)).fun_sub
      ((hu.fun_mul (hz.fun_pow 2)).const_mul (1350:ℝ))).fun_add
      ((hu.fun_pow 2).const_mul (25:ℝ)))
    have hB := (((hz.fun_pow 3).const_mul (-900:ℝ)).fun_add
      ((hu.fun_mul hz).const_mul (100:ℝ)))
    refine ⟨_, (hA.const_mul s).fun_add ((ht.const_mul X).fun_mul hB), ?_⟩
    norm_num
    ring
  · intro u z
    norm_num
    ring

set_option maxHeartbeats 2400000 in
lemma kernel6 : Realizes (fun u z => 8091*z^6 - 3915*(u*z^4) + 405*(u^2*z^2) - 5*u^3) := by
  refine gram_raise (d := 23) 31 31 (by norm_num)
    (fun u z => 261*z^5 - 90*(u*z^3) + 5*(u^2*z))
    (fun u z => 8091*z^5 - 2610*(u*z^3) + 135*(u^2*z))
    (fun u z => -1305*z^4 + 270*(u*z^2) - 5*u^2)
    (fun u z => 250821*z^5 - 70470*(u*z^3) + 3105*(u^2*z))
    (fun u z => -40455*z^4 + 7830*(u*z^2) - 135*u^2)
    (fun u z => -40455*z^4 + 7830*(u*z^2) - 135*u^2)
    (fun u z => 1305*(u*z^4) - 270*(u^2*z^2) + 5*u^3)
    (fun u z => 8091*z^6 - 3915*(u*z^4) + 405*(u^2*z^2) - 5*u^3)
    kernel5 ?_ ?_ ?_
  · intro X Y z s t
    have hr := hasDerivAt_id' (0:ℝ)
    have hu := (((hr.const_mul (2*s)).const_add X).fun_add (hr.fun_pow 2)).mul_const Y
    have hz := (hr.const_mul t).const_add z
    have hp := ((((hz.fun_pow 5).const_mul (261:ℝ)).fun_sub
      ((hu.fun_mul (hz.fun_pow 3)).const_mul (90:ℝ))).fun_add
      (((hu.fun_pow 2).fun_mul hz).const_mul (5:ℝ)))
    refine ⟨_, hp, ?_⟩
    norm_num
    ring
  · intro X Y z s t
    have hr := hasDerivAt_id' (0:ℝ)
    have hu := (((hr.const_mul (2*t)).const_add Y).fun_add (hr.fun_pow 2)).const_mul X
    have hz := (hr.const_mul s).const_add z
    have ht := hr.const_add t
    have hA := ((((hz.fun_pow 5).const_mul (8091:ℝ)).fun_sub
      ((hu.fun_mul (hz.fun_pow 3)).const_mul (2610:ℝ))).fun_add
      (((hu.fun_pow 2).fun_mul hz).const_mul (135:ℝ)))
    have hB := ((((hz.fun_pow 4).const_mul (-1305:ℝ)).fun_add
      ((hu.fun_mul (hz.fun_pow 2)).const_mul (270:ℝ))).fun_sub
      ((hu.fun_pow 2).const_mul (5:ℝ)))
    refine ⟨_, (hA.const_mul s).fun_add ((ht.const_mul X).fun_mul hB), ?_⟩
    norm_num
    ring
  · intro u z
    norm_num
    ring

set_option maxHeartbeats 2400000 in
lemma kernel7 : Realizes (fun u z => 9889*z^7 - 6293*(u*z^5) + 1015*(u^2*z^3) - 35*(u^3*z)) := by
  refine gram_raise (d := 23) 33 891 (by norm_num)
    (fun u z => 8091*z^6 - 3915*(u*z^4) + 405*(u^2*z^2) - 5*u^3)
    (fun u z => 267003*z^6 - 121365*(u*z^4) + 11745*(u^2*z^2) - 135*u^3)
    (fun u z => -48546*z^5 + 15660*(u*z^3) - 810*(u^2*z))
    (fun u z => 8811099*z^6 - 3519585*(u*z^4) + 293625*(u^2*z^2) - 2835*u^3)
    (fun u z => -1602018*z^5 + 485460*(u*z^3) - 23490*(u^2*z))
    (fun u z => -1602018*z^5 + 485460*(u*z^3) - 23490*(u^2*z))
    (fun u z => 48546*(u*z^5) - 15660*(u^2*z^3) + 810*(u^3*z))
    (fun u z => 9889*z^7 - 6293*(u*z^5) + 1015*(u^2*z^3) - 35*(u^3*z))
    kernel6 ?_ ?_ ?_
  · intro X Y z s t
    have hr := hasDerivAt_id' (0:ℝ)
    have hu := (((hr.const_mul (2*s)).const_add X).fun_add (hr.fun_pow 2)).mul_const Y
    have hz := (hr.const_mul t).const_add z
    have hp := (((((hz.fun_pow 6).const_mul (8091:ℝ)).fun_sub
      ((hu.fun_mul (hz.fun_pow 4)).const_mul (3915:ℝ))).fun_add
      (((hu.fun_pow 2).fun_mul (hz.fun_pow 2)).const_mul (405:ℝ))).fun_sub
      ((hu.fun_pow 3).const_mul (5:ℝ)))
    refine ⟨_, hp, ?_⟩
    norm_num
    ring
  · intro X Y z s t
    have hr := hasDerivAt_id' (0:ℝ)
    have hu := (((hr.const_mul (2*t)).const_add Y).fun_add (hr.fun_pow 2)).const_mul X
    have hz := (hr.const_mul s).const_add z
    have ht := hr.const_add t
    have hA := (((((hz.fun_pow 6).const_mul (267003:ℝ)).fun_sub
      ((hu.fun_mul (hz.fun_pow 4)).const_mul (121365:ℝ))).fun_add
      (((hu.fun_pow 2).fun_mul (hz.fun_pow 2)).const_mul (11745:ℝ))).fun_sub
      ((hu.fun_pow 3).const_mul (135:ℝ)))
    have hB := ((((hz.fun_pow 5).const_mul (-48546:ℝ)).fun_add
      ((hu.fun_mul (hz.fun_pow 3)).const_mul (15660:ℝ))).fun_sub
      (((hu.fun_pow 2).fun_mul hz).const_mul (810:ℝ)))
    refine ⟨_, (hA.const_mul s).fun_add ((ht.const_mul X).fun_mul hB), ?_⟩
    norm_num
    ring
  · intro u z
    norm_num
    ring

set_option maxHeartbeats 2400000 in
lemma kernel8 : Realizes (fun u z => 49445*z^8 - 39556*(u*z^6) + 8990*(u^2*z^4) - 580*(u^3*z^2) + 5*u^4) := by
  refine gram_raise (d := 23) 35 245 (by norm_num)
    (fun u z => 9889*z^7 - 6293*(u*z^5) + 1015*(u^2*z^3) - 35*(u^3*z))
    (fun u z => 346115*z^7 - 207669*(u*z^5) + 31465*(u^2*z^3) - 1015*(u^3*z))
    (fun u z => -69223*z^6 + 31465*(u*z^4) - 3045*(u^2*z^2) + 35*u^3)
    (fun u z => 12114025*z^7 - 6437739*(u*z^5) + 849555*(u^2*z^3) - 23345*(u^3*z))
    (fun u z => -2422805*z^6 + 1038345*(u*z^4) - 94395*(u^2*z^2) + 1015*u^3)
    (fun u z => -2422805*z^6 + 1038345*(u*z^4) - 94395*(u^2*z^2) + 1015*u^3)
    (fun u z => 69223*(u*z^6) - 31465*(u^2*z^4) + 3045*(u^3*z^2) - 35*u^4)
    (fun u z => 49445*z^8 - 39556*(u*z^6) + 8990*(u^2*z^4) - 580*(u^3*z^2) + 5*u^4)
    kernel7 ?_ ?_ ?_
  · intro X Y z s t
    have hr := hasDerivAt_id' (0:ℝ)
    have hu := (((hr.const_mul (2*s)).const_add X).fun_add (hr.fun_pow 2)).mul_const Y
    have hz := (hr.const_mul t).const_add z
    have hp := (((((hz.fun_pow 7).const_mul (9889:ℝ)).fun_sub
      ((hu.fun_mul (hz.fun_pow 5)).const_mul (6293:ℝ))).fun_add
      (((hu.fun_pow 2).fun_mul (hz.fun_pow 3)).const_mul (1015:ℝ))).fun_sub
      (((hu.fun_pow 3).fun_mul hz).const_mul (35:ℝ)))
    refine ⟨_, hp, ?_⟩
    norm_num
    ring
  · intro X Y z s t
    have hr := hasDerivAt_id' (0:ℝ)
    have hu := (((hr.const_mul (2*t)).const_add Y).fun_add (hr.fun_pow 2)).const_mul X
    have hz := (hr.const_mul s).const_add z
    have ht := hr.const_add t
    have hA := (((((hz.fun_pow 7).const_mul (346115:ℝ)).fun_sub
      ((hu.fun_mul (hz.fun_pow 5)).const_mul (207669:ℝ))).fun_add
      (((hu.fun_pow 2).fun_mul (hz.fun_pow 3)).const_mul (31465:ℝ))).fun_sub
      (((hu.fun_pow 3).fun_mul hz).const_mul (1015:ℝ)))
    have hB := (((((hz.fun_pow 6).const_mul (-69223:ℝ)).fun_add
      ((hu.fun_mul (hz.fun_pow 4)).const_mul (31465:ℝ))).fun_sub
      (((hu.fun_pow 2).fun_mul (hz.fun_pow 2)).const_mul (3045:ℝ))).fun_add
      ((hu.fun_pow 3).const_mul (35:ℝ)))
    refine ⟨_, (hA.const_mul s).fun_add ((ht.const_mul X).fun_mul hB), ?_⟩
    norm_num
    ring
  · intro u z
    norm_num
    ring

set_option maxHeartbeats 2400000 in
lemma kernel9 : Realizes (fun u z => 63085*z^9 - 61380*(u*z^7) + 18414*(u^2*z^5) - 1860*(u^3*z^3) + 45*(u^4*z)) := by
  refine gram_raise (d := 23) 37 1073 (by norm_num)
    (fun u z => 49445*z^8 - 39556*(u*z^6) + 8990*(u^2*z^4) - 580*(u^3*z^2) + 5*u^4)
    (fun u z => 1829465*z^8 - 1384460*(u*z^6) + 296670*(u^2*z^4) - 17980*(u^3*z^2) + 145*u^4)
    (fun u z => -395560*z^7 + 237336*(u*z^5) - 35960*(u^2*z^3) + 1160*(u^3*z))
    (fun u z => 67690205*z^8 - 45687180*(u*z^6) + 8603430*(u^2*z^4) - 449500*(u^3*z^2) + 3045*u^4)
    (fun u z => -14635720*z^7 + 8306760*(u*z^5) - 1186680*(u^2*z^3) + 35960*(u^3*z))
    (fun u z => -14635720*z^7 + 8306760*(u*z^5) - 1186680*(u^2*z^3) + 35960*(u^3*z))
    (fun u z => 395560*(u*z^7) - 237336*(u^2*z^5) + 35960*(u^3*z^3) - 1160*(u^4*z))
    (fun u z => 63085*z^9 - 61380*(u*z^7) + 18414*(u^2*z^5) - 1860*(u^3*z^3) + 45*(u^4*z))
    kernel8 ?_ ?_ ?_
  · intro X Y z s t
    have hr := hasDerivAt_id' (0:ℝ)
    have hu := (((hr.const_mul (2*s)).const_add X).fun_add (hr.fun_pow 2)).mul_const Y
    have hz := (hr.const_mul t).const_add z
    have hp := ((((((hz.fun_pow 8).const_mul (49445:ℝ)).fun_sub
      ((hu.fun_mul (hz.fun_pow 6)).const_mul (39556:ℝ))).fun_add
      (((hu.fun_pow 2).fun_mul (hz.fun_pow 4)).const_mul (8990:ℝ))).fun_sub
      (((hu.fun_pow 3).fun_mul (hz.fun_pow 2)).const_mul (580:ℝ))).fun_add
      ((hu.fun_pow 4).const_mul (5:ℝ)))
    refine ⟨_, hp, ?_⟩
    norm_num
    ring
  · intro X Y z s t
    have hr := hasDerivAt_id' (0:ℝ)
    have hu := (((hr.const_mul (2*t)).const_add Y).fun_add (hr.fun_pow 2)).const_mul X
    have hz := (hr.const_mul s).const_add z
    have ht := hr.const_add t
    have hA := ((((((hz.fun_pow 8).const_mul (1829465:ℝ)).fun_sub
      ((hu.fun_mul (hz.fun_pow 6)).const_mul (1384460:ℝ))).fun_add
      (((hu.fun_pow 2).fun_mul (hz.fun_pow 4)).const_mul (296670:ℝ))).fun_sub
      (((hu.fun_pow 3).fun_mul (hz.fun_pow 2)).const_mul (17980:ℝ))).fun_add
      ((hu.fun_pow 4).const_mul (145:ℝ)))
    have hB := (((((hz.fun_pow 7).const_mul (-395560:ℝ)).fun_add
      ((hu.fun_mul (hz.fun_pow 5)).const_mul (237336:ℝ))).fun_sub
      (((hu.fun_pow 2).fun_mul (hz.fun_pow 3)).const_mul (35960:ℝ))).fun_add
      (((hu.fun_pow 3).fun_mul hz).const_mul (1160:ℝ)))
    refine ⟨_, (hA.const_mul s).fun_add ((ht.const_mul X).fun_mul hB), ?_⟩
    norm_num
    ring
  · intro u z
    norm_num
    ring

set_option maxHeartbeats 2400000 in
lemma kernel10 : Realizes (fun u z => 164021*z^10 - 189255*(u*z^8) + 71610*(u^2*z^6) - 10230*(u^3*z^4) + 465*(u^4*z^2) - 3*u^5) := by
  refine gram_raise (d := 23) 39 585 (by norm_num)
    (fun u z => 63085*z^9 - 61380*(u*z^7) + 18414*(u^2*z^5) - 1860*(u^3*z^3) + 45*(u^4*z))
    (fun u z => 2460315*z^9 - 2271060*(u*z^7) + 644490*(u^2*z^5) - 61380*(u^3*z^3) + 1395*(u^4*z))
    (fun u z => -567765*z^8 + 429660*(u*z^6) - 92070*(u^2*z^4) + 5580*(u^3*z^2) - 45*u^4)
    (fun u z => 95952285*z^9 - 79487100*(u*z^7) + 19979190*(u^2*z^5) - 1657260*(u^3*z^3) + 32085*(u^4*z))
    (fun u z => -22142835*z^8 + 15897420*(u*z^6) - 3222450*(u^2*z^4) + 184140*(u^3*z^2) - 1395*u^4)
    (fun u z => -22142835*z^8 + 15897420*(u*z^6) - 3222450*(u^2*z^4) + 184140*(u^3*z^2) - 1395*u^4)
    (fun u z => 567765*(u*z^8) - 429660*(u^2*z^6) + 92070*(u^3*z^4) - 5580*(u^4*z^2) + 45*u^5)
    (fun u z => 164021*z^10 - 189255*(u*z^8) + 71610*(u^2*z^6) - 10230*(u^3*z^4) + 465*(u^4*z^2) - 3*u^5)
    kernel9 ?_ ?_ ?_
  · intro X Y z s t
    have hr := hasDerivAt_id' (0:ℝ)
    have hu := (((hr.const_mul (2*s)).const_add X).fun_add (hr.fun_pow 2)).mul_const Y
    have hz := (hr.const_mul t).const_add z
    have hp := ((((((hz.fun_pow 9).const_mul (63085:ℝ)).fun_sub
      ((hu.fun_mul (hz.fun_pow 7)).const_mul (61380:ℝ))).fun_add
      (((hu.fun_pow 2).fun_mul (hz.fun_pow 5)).const_mul (18414:ℝ))).fun_sub
      (((hu.fun_pow 3).fun_mul (hz.fun_pow 3)).const_mul (1860:ℝ))).fun_add
      (((hu.fun_pow 4).fun_mul hz).const_mul (45:ℝ)))
    refine ⟨_, hp, ?_⟩
    norm_num
    ring
  · intro X Y z s t
    have hr := hasDerivAt_id' (0:ℝ)
    have hu := (((hr.const_mul (2*t)).const_add Y).fun_add (hr.fun_pow 2)).const_mul X
    have hz := (hr.const_mul s).const_add z
    have ht := hr.const_add t
    have hA := ((((((hz.fun_pow 9).const_mul (2460315:ℝ)).fun_sub
      ((hu.fun_mul (hz.fun_pow 7)).const_mul (2271060:ℝ))).fun_add
      (((hu.fun_pow 2).fun_mul (hz.fun_pow 5)).const_mul (644490:ℝ))).fun_sub
      (((hu.fun_pow 3).fun_mul (hz.fun_pow 3)).const_mul (61380:ℝ))).fun_add
      (((hu.fun_pow 4).fun_mul hz).const_mul (1395:ℝ)))
    have hB := ((((((hz.fun_pow 8).const_mul (-567765:ℝ)).fun_add
      ((hu.fun_mul (hz.fun_pow 6)).const_mul (429660:ℝ))).fun_sub
      (((hu.fun_pow 2).fun_mul (hz.fun_pow 4)).const_mul (92070:ℝ))).fun_add
      (((hu.fun_pow 3).fun_mul (hz.fun_pow 2)).const_mul (5580:ℝ))).fun_sub
      ((hu.fun_pow 4).const_mul (45:ℝ)))
    refine ⟨_, (hA.const_mul s).fun_add ((ht.const_mul X).fun_mul hB), ?_⟩
    norm_num
    ring
  · intro u z
    norm_num
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1591b7faf16f3d32aa72069590745e8a76dadd2b/reductions/wp-kissing-number-problem-for-dimensions-other-than-1-2-3-4-8-and-24.R3.lean (via LTS Wiki)
/-- Each kernel has nonnegative total mass on every finite unit code. -/
lemma gram_sum {d m : ℕ} (p : ℝ → ℝ → ℝ)
    (hp : ∃ (n : ℕ) (f : (Fin d → ℝ) → Fin n → ℝ) (c : ℝ), 0 < c ∧
      ∀ x y, f x ⬝ᵥ f y = c * p ((x ⬝ᵥ x)*(y ⬝ᵥ y)) (x ⬝ᵥ y))
    (u : Fin m → Fin d → ℝ) (hu : ∀ i, u i ⬝ᵥ u i = 1) :
    0 ≤ ∑ i, ∑ j, p 1 (u i ⬝ᵥ u j) := by
  obtain ⟨n,f,c,hc,hf⟩ := hp
  let v := ∑ i, f (u i)
  have h : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun k _ => mul_self_nonneg _
  unfold v at h
  simp only [sum_dotProduct,dotProduct_sum,hf,hu,one_mul,← Finset.mul_sum] at h
  rw [Finset.sum_comm]
  exact nonneg_of_mul_nonneg_right h hc

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1591b7faf16f3d32aa72069590745e8a76dadd2b/reductions/wp-kissing-number-problem-for-dimensions-other-than-1-2-3-4-8-and-24.R3.lean (via LTS Wiki)
/-- Off the diagonal the auxiliary polynomial is nonpositive. -/
lemma code_sum_upper {d m : ℕ} (u : Fin m → Fin d → ℝ) (hu : ∀ i, u i ⬝ᵥ u i = 1)
    (f : ℝ → ℝ) (hf : ∀ i j, i ≠ j → f (u i ⬝ᵥ u j) ≤ 0) :
    (∑ i, ∑ j, f (u i ⬝ᵥ u j)) ≤ m * f 1 := by
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, if i = j then f 1 else 0 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases hij : i = j
      · subst j
        simp [hu]
      · simpa [hij] using hf i j hij
    _ = _ := by simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1591b7faf16f3d32aa72069590745e8a76dadd2b/reductions/wp-kissing-number-problem-for-dimensions-other-than-1-2-3-4-8-and-24.R3.lean (via LTS Wiki)
/-- Move from a radius-two kissing configuration to its unit Gram matrix. -/
lemma unit_gram {d m : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (y : Fin m → EuclideanSpace ℝ (Fin d)) (hy : ∀ i, ‖y i‖ = 2)
    (hs : ∀ i j, i ≠ j → r ≤ dist (y i) (y j)) :
    ∃ u : Fin m → Fin d → ℝ, (∀ i, u i ⬝ᵥ u i = 1) ∧
      (∀ i j, i ≠ j → -1 ≤ u i ⬝ᵥ u j ∧ u i ⬝ᵥ u j ≤ 1 - r^2/8) := by
  let u (i : Fin m) : Fin d → ℝ := (1/2 : ℝ) • (y i).ofLp
  have pair (i j : Fin m) : u i ⬝ᵥ u j = 1 - dist (y i) (y j)^2/8 := by
    rw [dist_eq_norm,norm_sub_sq_real,hy,hy,EuclideanSpace.inner_eq_star_dotProduct]
    simp only [u,smul_dotProduct,dotProduct_smul,smul_eq_mul,star_trivial]
    rw [dotProduct_comm (y j).ofLp]
    ring
  refine ⟨u,fun i => by simp [pair],?_⟩
  intro i j hij
  rw [pair]
  have ht := dist_le_norm_add_norm (y i) (y j)
  rw [hy,hy] at ht
  constructor
  · linarith [pow_le_pow_left₀ dist_nonneg ht 2]
  · linarith [pow_le_pow_left₀ hr (hs i j hij) 2]

/-- Degree-ten auxiliary polynomial with exact quotient 104141700/799. -/
noncomputable def aux (z : ℝ) :=
  848808675 * (2*z - 1) * (z + 1) * (54839*z^4 + 30160*z^3 - 2610*z^2 - 1872*z - 21)^2

/- A positive linear combination of kernels has total at least the
constant term times the square of the size of the code. -/
set_option maxHeartbeats 1200000 in
lemma mass {m : ℕ} (u : Fin m → Fin 23 → ℝ) (hu : ∀ i, u i ⬝ᵥ u i = 1)
    (p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : ℝ → ℝ → ℝ)
    (h1 : Realizes p1)
    (h2 : Realizes p2)
    (h3 : Realizes p3)
    (h4 : Realizes p4)
    (h5 : Realizes p5)
    (h6 : Realizes p6)
    (h7 : Realizes p7)
    (h8 : Realizes p8)
    (h9 : Realizes p9)
    (h10 : Realizes p10)
    (cert : ∀ z : ℝ, aux z = 84393795987072 +
      1764147290835072 * p1 1 z +
      633689024800000 * p2 1 z +
      3370226961613824 * p3 1 z +
      1466934371778928 * p4 1 z +
      4067487795942480 * p5 1 z +
      310625788575960 * p6 1 z +
      510965998756200 * p7 1 z +
      145698526927035 * p8 1 z +
      129478714713855 * p9 1 z +
      31125719782350 * p10 1 z) :
    84393795987072 * (m:ℝ)^2 ≤ ∑ i, ∑ j, aux (u i ⬝ᵥ u j) := by
  simp only [cert, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linear_combination
    1764147290835072 * gram_sum p1 h1 u hu +
    633689024800000 * gram_sum p2 h2 u hu +
    3370226961613824 * gram_sum p3 h3 u hu +
    1466934371778928 * gram_sum p4 h4 u hu +
    4067487795942480 * gram_sum p5 h5 u hu +
    310625788575960 * gram_sum p6 h6 u hu +
    510965998756200 * gram_sum p7 h7 u hu +
    145698526927035 * gram_sum p8 h8 u hu +
    129478714713855 * gram_sum p9 h9 u hu +
    31125719782350 * gram_sum p10 h10 u hu

set_option maxHeartbeats 1200000 in
lemma code_bound {m : ℕ} (u : Fin m → Fin 23 → ℝ) (hu : ∀ i, u i ⬝ᵥ u i = 1)
    (hs : ∀ i j, i ≠ j → -1 ≤ u i ⬝ᵥ u j ∧ u i ⬝ᵥ u j ≤ 1 - (2:ℝ)^2/8) :
    m ≤ 130340 := by
  have lo := mass u hu
    (fun _ z => z)
    (fun u z => 23*z^2 - u)
    (fun u z => 25*z^3 - 3*(u*z))
    (fun u z => 225*z^4 - 50*(u*z^2) + u^2)
    (fun u z => 261*z^5 - 90*(u*z^3) + 5*(u^2*z))
    (fun u z => 8091*z^6 - 3915*(u*z^4) + 405*(u^2*z^2) - 5*u^3)
    (fun u z => 9889*z^7 - 6293*(u*z^5) + 1015*(u^2*z^3) - 35*(u^3*z))
    (fun u z => 49445*z^8 - 39556*(u*z^6) + 8990*(u^2*z^4) - 580*(u^3*z^2) + 5*u^4)
    (fun u z => 63085*z^9 - 61380*(u*z^7) + 18414*(u^2*z^5) - 1860*(u^3*z^3) + 45*(u^4*z))
    (fun u z => 164021*z^10 - 189255*(u*z^8) + 71610*(u^2*z^6) - 10230*(u^3*z^4) + 465*(u^4*z^2) - 3*u^5)
    kernel1 kernel2 kernel3 kernel4 kernel5 kernel6 kernel7 kernel8 kernel9 kernel10
    (by intro z; unfold aux; ring)
  have hi := code_sum_upper u hu aux (by
    intro i j hij
    obtain ⟨h₁,h₂⟩ := hs i j hij
    unfold aux
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith)) (by linarith)) (sq_nonneg _))
  have h := lo.trans hi
  by_contra! hm
  have hm' : (130341:ℝ) ≤ m := by exact_mod_cast show 130341 ≤ m by omega
  norm_num [aux] at h
  nlinarith [mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg (α := ℝ) m)]

open OMA.S_oeis_a127081

/-- Translate the tangent sphere to the origin and coordinatize the kernel
of a nonzero supporting functional in an orthonormal basis. -/
lemma flatten {m : ℕ} (y : Fin m → EuclideanSpace ℝ (Fin 24))
    (n : Module.Dual ℝ (EuclideanSpace ℝ (Fin 24)))
    (hy : IsConfig 23 m y) (hn : n ≠ 0) (h : ∀ i, n (y i - c 23) = 0) :
    ∃ z : Fin m → EuclideanSpace ℝ (Fin 23), (∀ i, ‖z i‖ = 2) ∧
      ∀ i j, i ≠ j → 2 ≤ dist (z i) (z j) := by
  have hdim : Module.finrank ℝ (LinearMap.ker n) = 23 := by
    have hr := n.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (LinearMap.surjective_of_ne_zero hn)] at hr
    simp at hr
    omega
  obtain ⟨b⟩ : Nonempty (OrthonormalBasis (Fin 23) ℝ (LinearMap.ker n)) := by
    rw [← hdim]
    exact ⟨stdOrthonormalBasis ℝ (LinearMap.ker n)⟩
  let v (i : Fin m) : LinearMap.ker n := ⟨y i - c 23, h i⟩
  refine ⟨fun i => b.repr (v i), ?_, ?_⟩
  · intro i
    rw [b.repr.norm_map]
    change ‖y i - c 23‖ = 2
    rw [← dist_eq_norm]
    exact (hy.1 i).2
  · intro i j hij
    rw [b.repr.isometry.dist_eq]
    change 2 ≤ dist (y i - c 23) (y j - c 23)
    rw [dist_sub_right]
    exact hy.2 i j hij

end CentralCode

theorem OMA.solution : OMA.R_oeis_a127081_R1_H2_R1.H2 := by
  rintro ⟨y,n,hy,hn,h⟩
  obtain ⟨z,hz,hd⟩ := CentralCode.flatten y n hy hn h
  obtain ⟨u,hu,hs⟩ := CentralCode.unit_gram (by norm_num : (0:ℝ) ≤ 2) z hz hd
  exact (by decide : ¬ (144856 ≤ 130340)) (CentralCode.code_bound u hu hs)

