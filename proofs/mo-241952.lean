import OMAStatements.S_mo_241952
open OMA.S_mo_241952
namespace OMA_Helpers
open CoxeterSystem
noncomputable section
variable {M : CoxeterMatrix (Fin 2)}
open Filter Topology Metric Asymptotics

-- Every group element is a power of the rotation or such a power times a reflection.
lemma finGroup (h : M 0 1 = 5) : Finite M.Group := by
  let S := M.toCoxeterSystem
  let a := S.simple 0
  let b := S.simple 1
  let r := a*b
  have ha : a*a = 1 := simple_mul_simple_self S 0
  have hb : b*b = 1 := simple_mul_simple_self S 1
  have hr : r^5 = 1 := h ▸ simple_mul_simple_pow S 0 1
  have br : b = r^4*a := by
    calc
      b = r^5*b := by rw [hr, one_mul]
      _ = r^4*a := by rw [pow_succ, mul_assoc]; simp [r, mul_assoc, hb]
  have rep (w : M.Group) : ∃ k : ℕ, w = r^k ∨ w = r^k*a := by
    apply simple_induction_right S w
    · exact ⟨0, Or.inl (pow_zero _).symm⟩
    intro x i hx
    obtain ⟨k, rfl|rfl⟩ := hx
    · fin_cases i
      · exact ⟨k, Or.inr rfl⟩
      · exact ⟨k+4, Or.inr (by change r^k*b = _; rw [br, pow_add, mul_assoc])⟩
    · fin_cases i
      · exact ⟨k, Or.inl (by change r^k*a*a = _; rw [mul_assoc, ha, mul_one])⟩
      · exact ⟨k+1, Or.inl (by rw [pow_succ, mul_assoc]; rfl)⟩
  let f : Fin 5 × Bool → M.Group := fun p => if p.2 then r^p.1.val*a else r^p.1.val
  apply Finite.of_surjective f
  intro w
  obtain ⟨k,hk⟩ := rep w
  have e : r^(k%5) = r^k := by
    conv => rhs; rw [← Nat.mod_add_div k 5, pow_add, pow_mul, hr, one_pow, mul_one]
  rcases hk with h'|h'
  · exact ⟨(⟨k%5, by omega⟩,false), e.trans h'.symm⟩
  · exact ⟨(⟨k%5, by omega⟩,true), (congrArg (· * a) e).trans h'.symm⟩

def c : ℂ := 2 * (Real.cos (Real.pi / 5) : ℂ)
lemma golden : c^2 - c - 1 = 0 := by
  have H := congrArg Complex.ofReal Real.quadratic_root_cos_pi_div_five
  push_cast at H
  unfold c
  push_cast
  linear_combination H

lemma r0 (h : M 0 1 = 5) (z : V 2) :
    reflect M 0 z = ![c*z 1-z 0, z 1] := by
  funext i
  fin_cases i <;> simp only [reflect, Fin.sum_univ_two, M.diagonal, h, c] <;> norm_num
  ring

lemma r1 (h : M 0 1 = 5) (z : V 2) :
    reflect M 1 z = ![z 0, c*z 0-z 1] := by
  have h' := (M.symmetric 1 0).trans h
  funext i
  fin_cases i <;> simp only [reflect, Fin.sum_univ_two, M.diagonal, h', c] <;> norm_num
  ring

def P (z : V 2) := z 0 ^ 2 + z 1 ^ 2 - c*z 0*z 1

lemma invP (h : M 0 1 = 5) {q : V 2 → V 2} (hq : quotientChart M q) :
    ∃ g : V 2 → ℂ, Differentiable ℂ g ∧ ∀ z, g (q z) = P z := by
  let p : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 -
    MvPolynomial.C c * MvPolynomial.X 0 * MvPolynomial.X 1
  have ep (z : V 2) : MvPolynomial.eval z p = P z := by simp [p, P]
  simp_rw [← ep]
  apply hq.2.2.2 p
  intro i z
  rw [ep, ep]
  fin_cases i <;> simp [r0 h, r1 h, P] <;> ring

def family (t : V 2) (x y : ℂ) := x^3 + y^2 + (t 0 + t 1*x)
lemma disc (t : V 2) : discriminant family t ↔
    ∃ x : ℂ, t 0 = 2*x^3 ∧ t 1 = -3*x^2 := by
  have dx (x y : ℂ) : deriv (fun u => family t u y) x = 3*x^2 + t 1 := by
    change deriv (fun u => u^3 + y^2 + (t 0 + t 1*u)) x = _
    have d := (((hasDerivAt_id' x).pow 3).add_const (y^2)).add
      (((hasDerivAt_id' x).const_mul (t 1)).const_add (t 0))
    simpa [Pi.add_def] using d.deriv
  have dy (x y : ℂ) : deriv (family t x) y = 2*y := by
    change deriv (fun u => x^3 + u^2 + (t 0 + t 1*x)) y = _
    simp
  unfold discriminant
  simp_rw [dx, dy]
  constructor
  · rintro ⟨x,y,hf,hx,hy⟩
    have hy' : y = 0 := by linear_combination hy / 2
    subst y
    unfold family at hf
    exact ⟨x, by linear_combination hf - x*hx, by linear_combination hx⟩
  · rintro ⟨x,hx,hy⟩
    exact ⟨x,0,by unfold family; rw [hx, hy]; ring, by rw [hy]; ring, by ring⟩

lemma divD {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) : Differentiable ℂ (dslope f z) :=
  differentiableOn_univ.mp ((Complex.differentiableOn_dslope (Filter.univ_mem : Set.univ ∈ 𝓝 z)).mpr hf.differentiableOn)

lemma factor {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h : f 0 = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 0 = deriv f 0 ∧ ∀ t, f t = t * g t := by
  refine ⟨dslope f 0, divD hf _, by simp, fun t => ?_⟩
  simpa [h] using (sub_smul_dslope f 0 t).symm

lemma extend {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (e : ∀ t, t ≠ 0 → f t = g t) : ∀ t, f t = g t := by
  intro t
  by_cases ht : t = 0
  · subst t
    exact tendsto_nhds_unique_of_eventuallyEq
      (hf.continuousAt.continuousWithinAt (s := {0}ᶜ))
      (hg.continuousAt.continuousWithinAt (s := {0}ᶜ))
      (eventually_mem_nhdsWithin.mono fun t ht => e t ht)
  exact e t ht

-- Removing a zero in the half disk costs at most a factor of two on the unit disk.
lemma shrink {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z : ℂ} (hz : ‖z‖ ≤ 1/2)
    (ez : f z = 0) {B : ℝ} (bd : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖f w‖ ≤ B) :
    ∀ w : ℂ, ‖w‖ ≤ 1 → ‖dslope f z w‖ ≤ 2*B := by
  intro w hw
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0:ℂ) 1) isBounded_ball
    (divD hf z).differentiableOn.diffContOnCl
  · intro u hu
    have hu' : ‖u‖ = 1 := by simpa [frontier_ball _ (by norm_num : (1:ℝ) ≠ 0), mem_sphere] using hu
    have e := sub_smul_dslope f z u
    rw [ez, sub_zero] at e
    have b := bd u hu'.le
    rw [← e, norm_smul] at b
    have L : 1/2 ≤ ‖u-z‖ := by linarith [norm_sub_norm_le u z]
    linarith [mul_le_mul_of_nonneg_right L (norm_nonneg (dslope f z u))]
  · simpa [closure_ball _ (by norm_num : (1:ℝ) ≠ 0), mem_closedBall] using hw

lemma nextZero {f : ℂ → ℂ} {z w : ℂ} (hz : f z = 0) (hw : f w = 0) (hne : w ≠ z) :
    dslope f z w = 0 := by
  have E := sub_smul_dslope f z w
  rw [hz, hw, sub_zero, smul_eq_mul] at E
  exact (mul_eq_zero.mp E).resolve_left (sub_ne_zero.mpr hne)

lemma four {f : ℂ → ℂ} (hf : Differentiable ℂ f) {B : ℝ}
    (bd : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖f w‖ ≤ B)
    {a b d : ℂ} (ha : ‖a‖ ≤ 1/2) (hb : ‖b‖ ≤ 1/2) (hd : ‖d‖ ≤ 1/2)
    (an : a ≠ 0) (bn : b ≠ 0) (dn : d ≠ 0) (ba : b ≠ a) (da : d ≠ a) (db : d ≠ b)
    (z : f 0 = 0) (za : f a = 0) (zb : f b = 0) (zd : f d = 0)
    (w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖f w‖ ≤ ‖w * (w-a) * (w-b) * (w-d)‖ * (2*(2*(2*(2*B)))) := by
  have b1 := shrink hf (by norm_num : ‖(0:ℂ)‖ ≤ 1/2) z bd
  have h1 := divD hf 0
  have z1 := nextZero z za an
  have b2 := shrink h1 ha z1 b1
  have h2 := divD h1 a
  have z2 := nextZero z1 (nextZero z zb bn) ba
  have b3 := shrink h2 hb z2 b2
  have h3 := divD h2 b
  have z3 := nextZero z2 (nextZero z1 (nextZero z zd dn) da) db
  have b4 := shrink h3 hd z3 b3 w hw
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left b4 (norm_nonneg _))
  rw [← norm_mul, mul_assoc, mul_assoc, mul_assoc]
  have E {g : ℂ → ℂ} {x : ℂ} (hx : g x = 0) : (w-x)*dslope g x w = g w := by
    simpa [hx] using sub_smul_dslope g x w
  rw [E z3, E z2, E z1]
  simpa using congrArg norm (E z).symm

lemma small (a : ℂ) : ∀ᶠ t : ℂ in 𝓝[≠] 0, ‖a*t‖ ≤ 1/2 := by
  have H : Continuous (fun t : ℂ => ‖a*t‖) := by fun_prop
  exact (H.continuousWithinAt (x := 0) (s := {0}ᶜ)).eventually
    (ge_mem_nhds (by norm_num : ‖a*(0:ℂ)‖ < 1/2))

lemma oddBound {F : ℂ → ℂ → ℂ} (hc : Continuous (fun p : ℂ × ℂ => F p.1 p.2))
    (hf : ∀ t, Differentiable ℂ (F t))
    (hz : ∀ t, F t 0 = 0 ∧ F t t = 0 ∧ F t (c*t) = 0 ∧ F t ((c-1)*t) = 0)
    (k : ℂ) : ∃ C : ℝ, ∀ᶠ t : ℂ in 𝓝[≠] 0, ‖F t (k*t)‖ ≤ ‖t^4‖ * C := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : ℂ × ℂ) 1).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨‖k*(k-1)*(k-c)*(k-(c-1))‖ * (2*(2*(2*(2*B)))), ?_⟩
  have c0 : c ≠ 0 := by intro h; have := golden; rw [h] at this; norm_num at this
  have c1 : c ≠ 1 := by intro h; have := golden; rw [h] at this; norm_num at this
  have c2 : c ≠ 2 := by intro h; have := golden; rw [h] at this; norm_num at this
  filter_upwards [small 1, small c, small (c-1), small k, self_mem_nhdsWithin] with t ht hc' hd hk hn
  change t ≠ 0 at hn
  rw [one_mul] at ht
  have bd (w : ℂ) (hw : ‖w‖ ≤ 1) : ‖F t w‖ ≤ B := by
    apply hB (t,w)
    simp [mem_closedBall, Prod.norm_def, hw, show ‖t‖ ≤ 1 by linarith]
  obtain ⟨z,za,zb,zd⟩ := hz t
  have N : (c-1) ≠ 1 := by intro e; apply c2; linear_combination e
  have D : (c-1) ≠ c := by
    intro e
    have : (1:ℂ) = 0 := by linear_combination -e
    exact one_ne_zero this
  have H := four (hf t) bd ht hc' hd hn (mul_ne_zero c0 hn)
    (mul_ne_zero (sub_ne_zero.mpr c1) hn)
    (by intro e; apply c1; exact mul_right_cancel₀ hn (by simpa using e))
    (by intro e; apply N; exact mul_right_cancel₀ hn (by simpa using e))
    (fun e => D (mul_right_cancel₀ hn e)) z za zb zd (k*t) (by linarith)
  rw [show k*t*(k*t-t)*(k*t-c*t)*(k*t-(c-1)*t) = t^4*(k*(k-1)*(k-c)*(k-(c-1))) by ring,
    norm_mul, mul_assoc] at H
  exact H

-- The odd part vanishes when the first coordinate is 0, t, c*t or (c-1)*t.
lemma symBound (h : M 0 1 = 5) {q : V 2 → V 2} (hq : quotientChart M q) (k : ℂ) :
    ∃ C : ℝ, ∀ᶠ t : ℂ in 𝓝[≠] 0,
    ‖q ![k*t,t] 0 - q ![k*(-t),-t] 0‖ ≤ ‖t^4‖ * C := by
  have inv (i : Fin 2) (z : V 2) : q (reflect M i z) = q z :=
    ((hq.2.2.1 _ _).mpr (Relation.EqvGen.rel _ _ ⟨i,rfl⟩)).symm
  have u (x y : ℂ) : q ![c*y-x,y] = q ![x,y] := by
    simpa [r0 h] using inv 0 ![x,y]
  have v (x y : ℂ) : q ![x,c*x-y] = q ![x,y] := by
    simpa [r1 h] using inv 1 ![x,y]
  have ux (x : ℂ) : q ![-x,0] = q ![x,0] := by simpa using u x 0
  have vy (y : ℂ) : q ![0,-y] = q ![0,y] := by simpa using v 0 y
  have w (t : ℂ) : q ![(c-1)*t,t] = q ![(c-1)*t,0] := by
    have H := v ((c-1)*t) t
    rw [show c*((c-1)*t)-t = 0 by linear_combination t*golden] at H
    exact H.symm
  have d (t : ℂ) : q ![t,t] = q ![(c-1)*t,0] := by
    rw [← w, ← u t t, sub_mul, one_mul]
  let F : ℂ → ℂ → ℂ := fun t x => q ![x,t] 0 - q ![-x,-t] 0
  have hc : Continuous (fun p : ℂ × ℂ => F p.1 p.2) := by
    have H := hq.1.continuous
    have H1 : Continuous (fun p : ℂ × ℂ => (![p.2,p.1] : V 2)) :=
      continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop
    have H2 : Continuous (fun p : ℂ × ℂ => (![-p.2,-p.1] : V 2)) :=
      continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop
    exact ((continuous_apply 0).comp (H.comp H1)).sub ((continuous_apply 0).comp (H.comp H2))
  have hf (t : ℂ) : Differentiable ℂ (F t) := by
    have H1 : Differentiable ℂ (fun x : ℂ => (![x,t] : V 2)) :=
      differentiable_pi.mpr fun i => by fin_cases i <;> simp
    have H2 : Differentiable ℂ (fun x : ℂ => (![-x,-t] : V 2)) :=
      differentiable_pi.mpr fun i => by fin_cases i <;> simp; fun_prop
    exact (differentiable_pi.mp (hq.1.comp H1) 0).sub
      (differentiable_pi.mp (hq.1.comp H2) 0)
  have hz (t : ℂ) : F t 0 = 0 ∧ F t t = 0 ∧ F t (c*t) = 0 ∧ F t ((c-1)*t) = 0 := by
    have U (s : ℂ) : q ![c*s,s] = q ![0,s] := by simpa using u 0 s
    unfold F
    refine ⟨by rw [neg_zero, vy, sub_self], ?_, ?_, ?_⟩
    · rw [d, d (-t), mul_neg, ux, sub_self]
    · rw [← mul_neg, U, U, vy, sub_self]
    · rw [← mul_neg, w, w, mul_neg, ux, sub_self]
  simpa only [F, mul_neg] using oddBound hc hf hz k

def cusp (a b : ℂ → ℂ) : Prop := a*a = (b*b)*(b * fun _ => (-(4/27) : ℂ))

set_option maxHeartbeats 2000000 in
lemma jets {a b : ℂ → ℂ} (ha : Differentiable ℂ a) (hb : Differentiable ℂ b)
    (e : cusp a b) {x : ℂ} (a0 : a x = 0) (b0 : b x = 0) :
    deriv a x = 0 ∧ deriv b x = 0 := by
  unfold cusp at e
  have E (n : ℕ) := congrArg (fun f => iteratedDeriv n f x) e
  have A (n : ℕ) := iteratedDeriv_mul (n := n) (x := x) ha.contDiff.contDiffAt ha.contDiff.contDiffAt
  have B (n : ℕ) := iteratedDeriv_mul (n := n) (x := x) hb.contDiff.contDiffAt hb.contDiff.contDiffAt
  have D (n : ℕ) := iteratedDeriv_mul (n := n) (x := x) (hb.mul hb).contDiff.contDiffAt
    (hb.mul (differentiable_const (-(4/27) : ℂ))).contDiff.contDiffAt
  have h2 := E 2
  have h3 := E 3
  have K (n : ℕ) : iteratedDeriv n (b * fun _ => (-(4/27) : ℂ)) x =
      iteratedDeriv n b x * (-(4/27) : ℂ) := by
    exact iteratedDeriv_mul_const_field (x := x) (n := n) b _
  norm_num [A, D, B, K, Finset.sum_range_succ, Nat.choose, a0, b0] at h2 h3
  rw [h2] at h3
  refine ⟨h2, (pow_eq_zero_iff (by decide : (3:ℕ) ≠ 0)).mp ?_⟩
  linear_combination 9/8 * h3

lemma factor2 {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h : f 0 = 0) (hd : deriv f 0 = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ t, f t = t^2 * g t := by
  obtain ⟨p,hp,p0,ep⟩ := factor hf h
  obtain ⟨g,hg,_,eg⟩ := factor hp (p0.trans hd)
  exact ⟨g,hg,fun t => by rw [ep, eg, sq, mul_assoc]⟩

-- Write a = t^3 D and b = t^2 B. The odd part estimate forces D 0 = 0.
lemma vanish {a b : ℂ → ℂ} (ha : Differentiable ℂ a) (hb : Differentiable ℂ b)
    (e : cusp a b) (a0 : a 0 = 0) (b0 : b 0 = 0)
    (bd : ∃ C : ℝ, ∀ᶠ t : ℂ in 𝓝[≠] 0, ‖a t - a (-t)‖ ≤ ‖t^4‖ * C) :
    ∃ A B : ℂ → ℂ, Continuous A ∧ Continuous B ∧ A 0 = 0 ∧ B 0 = 0 ∧
      (∀ t, a t = t^2 * A t) ∧ (∀ t, b t = t^2 * B t) := by
  obtain ⟨da, db⟩ := jets ha hb e a0 b0
  obtain ⟨A,hA,eA⟩ := factor2 ha a0 da
  obtain ⟨B,hB,eB⟩ := factor2 hb b0 db
  have ca := hA.continuous
  have cb := hB.continuous
  have E : ∀ t, A t ^ 2 = t^2 * B t ^ 3 * (-(4/27)) := by
    apply extend (f := fun t => A t ^ 2) (g := fun t => t^2 * B t ^ 3 * (-(4/27)))
      (by fun_prop) (by fun_prop)
    intro t ht
    have H := congrFun e t
    simp only [Pi.mul_apply, eA, eB] at H
    apply mul_left_cancel₀ (pow_ne_zero 4 ht)
    linear_combination H
  have A0 : A 0 = 0 := by simpa using E 0
  obtain ⟨D,hD,_,eD⟩ := factor hA A0
  have cd := hD.continuous
  have ED : ∀ t, D t ^ 2 = B t ^ 3 * (-(4/27)) := by
    apply extend (f := fun t => D t ^ 2) (g := fun t => B t ^ 3 * (-(4/27)))
      (by fun_prop) (by fun_prop)
    intro t ht
    have H := E t
    rw [eD] at H
    apply mul_left_cancel₀ (pow_ne_zero 2 ht)
    linear_combination H
  obtain ⟨C,hC⟩ := bd
  have hlim : ∀ᶠ t : ℂ in 𝓝[≠] 0, ‖D t + D (-t)‖ ≤ ‖t‖ * C := by
    filter_upwards [hC, self_mem_nhdsWithin] with t ht hn
    rw [eA, eA, eD, eD, show t^2*(t*D t)-(-t)^2*(-t*D (-t)) = t^3*(D t + D (-t)) by ring,
      show t^4 = t^3*t by ring, norm_mul, norm_mul, mul_assoc] at ht
    exact le_of_mul_le_mul_left ht (norm_pos_iff.mpr (pow_ne_zero 3 hn))
  have L : Continuous (fun t => ‖D t + D (-t)‖) := by fun_prop
  have R : Continuous (fun t : ℂ => ‖t‖ * C) := by fun_prop
  have d0 := le_of_tendsto_of_tendsto
    (L.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto
    (R.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto hlim
  have D0 : D 0 = 0 := by
    have H : D 0 + D 0 = 0 := by simpa using d0
    linear_combination H/2
  have B0 : B 0 = 0 := by
    have H := ED 0
    rw [D0] at H
    apply (pow_eq_zero_iff (by decide : (3:ℕ) ≠ 0)).mp
    linear_combination 27/4 * H
  exact ⟨A,B,hA.continuous,hB.continuous,A0,B0,eA,eB⟩

lemma contraG {g : V 2 → ℂ} (hg : Differentiable ℂ g) {v : ℂ → V 2}
    (hv : Continuous v) (hv0 : v 0 = 0) {k : ℂ}
    (e : ∀ t : ℂ, g (t^2 • v t) = t^2 * k) : k = 0 := by
  have g0 : g 0 = 0 := by simpa using e 0
  have ht : Tendsto (fun t : ℂ => t^2 • v t) (𝓝[≠] 0) (𝓝 0) := by
    have H : Continuous (fun t : ℂ => t^2 • v t) := by fun_prop
    simpa using H.continuousWithinAt (x := 0) (s := {0}ᶜ) |>.tendsto
  obtain ⟨C,hC⟩ := (((hg 0).hasFDerivAt.isBigO_sub.comp_tendsto ht)).bound
  have bd : ∀ᶠ t : ℂ in 𝓝[≠] 0, ‖k‖ ≤ C * ‖v t‖ := by
    filter_upwards [hC, self_mem_nhdsWithin] with t h hn
    simp only [Function.comp_apply, g0, sub_zero, e, norm_mul, norm_smul] at h
    rw [mul_left_comm] at h
    exact le_of_mul_le_mul_left h (norm_pos_iff.mpr (pow_ne_zero 2 hn))
  have L : Tendsto (fun t => C * ‖v t‖) (𝓝[≠] 0) (𝓝 (C * ‖v 0‖)) :=
    (continuous_const.mul hv.norm).continuousWithinAt
  simpa [hv0] using le_of_tendsto_of_tendsto tendsto_const_nhds L bd

lemma fixedScale (h : M 0 1 = 5) {i : Fin 2} {z : V 2} (hz : reflect M i z = z)
    (t : ℂ) : reflect M i (t • z) = t • z := by
  have E (w : V 2) : reflect M i (t • w) = t • reflect M i w := by
    funext j
    fin_cases i <;> fin_cases j <;> simp [r0 h, r1 h] <;> ring
  rw [E, hz]

lemma pscale (z : V 2) (t : ℂ) : P (t • z) = t^2 * P z := by
  simp [P]
  ring

lemma pzero (h : M 0 1 = 5) {i : Fin 2} {z : V 2} (hz : reflect M i z = z)
    (hp : P z = 0) : z = 0 := by
  have N : 4-c^2 ≠ 0 := by
    intro e
    have H : c = 3 := by linear_combination -golden - e
    have G := golden
    rw [H] at G
    norm_num at G
  unfold P at hp
  fin_cases i
  · have H := congrFun hz 0
    simp [r0 h] at H
    have E : (4-c^2)*z 1^2 = 0 := by
      linear_combination 4*hp + (2*z 0-c*z 1)*H
    have Z : z 1 = 0 := by simpa using (mul_eq_zero.mp E).resolve_left N
    funext j
    fin_cases j
    · change z 0 = 0
      rw [Z] at H
      linear_combination -H/2
    · exact Z
  · have H := congrFun hz 1
    simp [r1 h] at H
    have E : (4-c^2)*z 0^2 = 0 := by
      linear_combination 4*hp + (2*z 1-c*z 0)*H
    have Z : z 0 = 0 := by simpa using (mul_eq_zero.mp E).resolve_left N
    funext j
    fin_cases j
    · exact Z
    · change z 1 = 0
      rw [Z] at H
      linear_combination -H/2

lemma pathCusp (h : M 0 1 = 5) {q : V 2 → V 2}
    (hd : ∀ x, irregular M x ↔ discriminant family (q x))
    {i : Fin 2} {z : V 2} (hz : reflect M i z = z) :
    cusp (fun t : ℂ => q (t • z) 0) (fun t : ℂ => q (t • z) 1) := by
  unfold cusp
  funext t
  obtain ⟨x,hx,hy⟩ := (disc _).mp ((hd _).mp
    ⟨t • z, Relation.EqvGen.refl _, i, fixedScale h hz t⟩)
  simp only [Pi.mul_apply, hx, hy]
  ring

lemma diffPath {q : V 2 → V 2} (hq : quotientChart M q) (z : V 2) (i : Fin 2) :
    Differentiable ℂ (fun t : ℂ => q (t • z) i) :=
  differentiable_pi.mp (hq.1.comp
    (show Differentiable ℂ (fun t : ℂ => t • z) by fun_prop)) i

-- Over the cusp tip the derivative along the fixed line vanishes.
-- Differentiating the descended quadratic invariant then locates the tip.
lemma origin (h : M 0 1 = 5) {q : V 2 → V 2} (hq : quotientChart M q)
    (hd : ∀ x, irregular M x ↔ discriminant family (q x)) :
    q 0 = 0 := by
  obtain ⟨x,hx⟩ := hq.2.1 0
  have H : discriminant family (q x) := by
    rw [hx, disc]
    exact ⟨0, by simp, by simp⟩
  obtain ⟨z,hxz,i,hi⟩ := (hd x).mpr H
  have hz : q z = 0 := ((hq.2.2.1 _ _).mpr hxz).symm.trans hx
  obtain ⟨g,hg,eg⟩ := invP h hq
  have E := jets (diffPath hq z 0) (diffPath hq z 1) (pathCusp h hd hi)
    (x := 1) (by simp [hz]) (by simp [hz])
  have D : HasDerivAt (fun t : ℂ => q (t • z)) 0 1 := by
    apply hasDerivAt_pi.mpr
    intro j
    have d := (diffPath hq z j 1).hasDerivAt
    have e : deriv (fun t : ℂ => q (t • z) j) 1 = 0 := by
      fin_cases j
      · exact E.1
      · exact E.2
    rw [e] at d
    exact d
  have dg : HasDerivAt (fun t : ℂ => g (q (t • z))) 0 1 := by
    simpa [Function.comp_def] using
      (hg (q ((1:ℂ) • z))).hasFDerivAt.comp_hasDerivAt 1 D
  simp_rw [eg, pscale] at dg
  have dp := (((hasDerivAt_id' (1:ℂ)).pow 2).mul_const (P z)).unique dg
  have hp : P z = 0 := by simpa using dp
  rwa [pzero h hi hp] at hz

lemma impossible (h : M 0 1 = 5) {q : V 2 → V 2} (hq : quotientChart M q)
    (hd : ∀ x, irregular M x ↔ discriminant family (q x)) : False := by
  let z : V 2 := ![c/2,1]
  have hi : reflect M 0 z = z := by
    funext j
    fin_cases j <;> simp [r0 h,z]
    ring
  have ez (t : ℂ) : t • z = ![c/2*t,t] := by
    funext j
    fin_cases j <;> simp [z]
    ring
  have ho := origin h hq hd
  obtain ⟨A,B,hA,hB,a0,b0,eA,eB⟩ :=
    vanish (diffPath hq z 0) (diffPath hq z 1) (pathCusp h hd hi)
      (by simp [ho]) (by simp [ho]) (by simp_rw [ez]; exact symBound h hq (c/2))
  let v : ℂ → V 2 := fun t => ![A t,B t]
  have hv : Continuous v := continuous_pi fun i => by fin_cases i <;> simp [v] <;> assumption
  have hv0 : v 0 = 0 := by funext j; fin_cases j <;> simp [v,a0,b0]
  have eq (t : ℂ) : q (t • z) = t^2 • v t := by
    funext j
    fin_cases j
    · exact eA t
    · exact eB t
  obtain ⟨g,hg,eg⟩ := invP h hq
  have hp : P z = 0 := contraG hg hv hv0 (fun t => by rw [← eq, eg, pscale])
  have Z := congrFun (pzero h hi hp) 1
  simp [z] at Z

end
end OMA_Helpers
open OMA_Helpers
theorem OMA.solution : type_of% @OMA.S_mo_241952.main := by
  intro M h
  refine ⟨finGroup h, ?_, ⟨0,1,by simp [h]⟩, ?_⟩
  · intro i j
    have H := (M.symmetric 1 0).trans h
    apply Relation.ReflTransGen.single
    fin_cases i <;> fin_cases j <;> norm_num [M.diagonal,h,H]
  · rintro ⟨F,q,hF,hq,hd⟩
    have E : F = family := by
      rcases hF with ⟨_,e⟩ | ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩
      · funext t x y
        rw [e]
        norm_num [family, Finset.sum_range_succ, coeff]
      all_goals omega
    subst F
    exact impossible h hq hd
