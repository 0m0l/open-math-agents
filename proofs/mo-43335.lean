import OMAStatements.S_mo_43335

/-!
# A radial test for a balanced partition

The 2n paired kernels contribute a one-variable factor H in each
coordinate. The remaining kernel cancels the quadratic term in every
direction orthogonal to the weight vector. On a balanced sign ray the
fourth-order term is positive. We certify the sign of the derivative
on an actual interval using inequalities for hyperbolic functions.

Conversely, at any nonzero point with nonnegative radial slope, a
single positive paired term first bounds the radius. Summing refined
bounds inside this ball forces the variance of the squared coordinates
to be small. Rounding the signs then gives an exact integer partition.
-/

open OMA.S_mo_43335
open scoped BigOperators
namespace GaussianProof

noncomputable section

variable {n : ℕ}

structure Good (n : ℕ) (p : Coeff) (e : ℝ) : Prop where
  hn : 1 ≤ (n : ℝ)
  ep : 0 < e
  es : e ≤ 1/256
  cp : 0 < p.c
  cs : p.c ≤ e/1000
  ce : 1000 * (n : ℝ) * p.c = e
  dp : 0 < p.d
  de : 2 * (n : ℝ) * p.d = p.c
  Dp : 0 < p.D
  De : 3 * (n : ℝ) * p.c * p.D = 4 * (1+e)
  bp : 0 < p.b
  be : (p.D+p.d) * p.b = p.c/2

lemma make_good (hn : 0 < n) (a : Fin n → ℕ) :
    ∃ e : ℝ, Good n (parameters a) e ∧ 256 * n * (1 + ∑ i, (a i : ℝ))^2 * e = 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let A : ℝ := 1 + ∑ i, (a i : ℝ)
  have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  have hpos : 0 < A := by linarith
  let e : ℝ := 1 / (256 * (n : ℝ) * A^2)
  have he : 0 < e := by unfold e; positivity
  have he' : 256 * n * A^2 * e = 1 := by unfold e; field_simp
  have he1 : e ≤ 1/256 := by
    have hA2 : 1 ≤ A^2 := by nlinarith
    have ht : 1 ≤ (n : ℝ) * A^2 := one_le_mul_of_one_le_of_one_le hn' hA2
    nlinarith [mul_le_mul_of_nonneg_right ht he.le]
  let c := e / (1000 * (n : ℝ))
  let d := c / (2 * (n : ℝ))
  let D := 4 * (1 + e) / (3 * (n : ℝ) * c)
  let b := c / (2 * (D + d))
  have hc : 0 < c := by unfold c; positivity
  have hd : 0 < d := by unfold d; positivity
  have hD : 0 < D := by unfold D; positivity
  have hb : 0 < b := by unfold b; positivity
  refine ⟨e, ?_, he'⟩
  change Good n ⟨c,d,D,b⟩ e
  refine ⟨hn', he, he1, hc, ?_, ?_, hd, ?_, hD, ?_, hb, ?_⟩
  · change c ≤ e / 1000
    exact div_le_div_of_nonneg_left he.le (by norm_num) (by linarith)
  · change 1000 * (n : ℝ) * c = e
    unfold c
    field_simp
  · change 2 * (n : ℝ) * d = c
    unfold d
    field_simp
  · change 3 * (n : ℝ) * c * D = 4 * (1+e)
    unfold D
    field_simp
  · change (D + d) * b = c / 2
    unfold b
    field_simp

def S (x : Fin n → ℝ) := ∑ i, x i ^ 2
def U (a : Fin n → ℕ) (x : Fin n → ℝ) := (∑ i, (a i : ℝ) * x i) ^ 2

lemma Spos {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < S x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  exact Finset.sum_pos' (fun j _ => sq_nonneg (x j))
    ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩

lemma sq_le_S (x : Fin n → ℝ) (i : Fin n) : x i ^ 2 ≤ S x :=
  Finset.single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

def H (c x : ℝ) := Real.exp (-(1-c)*x^2/2) * Real.cosh x
def r (x : ℝ) := 1 - Real.tanh x / x

def R (p : Coeff) (a : Fin n → ℕ) (x : Fin n → ℝ) : ℝ :=
  (∑ i, H p.c (x i) * ((p.c - r (x i)) * x i ^ 2 - p.d * S x - U a x)) -
    p.b * Real.exp (-p.D * S x / 2) * ((p.D+p.d) * S x + U a x)

lemma Hp (c x : ℝ) : 0 < H c x :=
  mul_pos (Real.exp_pos _) (Real.cosh_pos _)

end
end GaussianProof

namespace GaussianProof
noncomputable section
private lemma nonneg_of_slope {f : ℝ → ℝ} (h₀ : f 0 = 0)
    (h : ∀ t : ℝ, 0 ≤ t → ∃ d, HasDerivAt f d t ∧ 0 ≤ d)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) ?_ ?_ ?_
    · exact fun t ht => (h t ht).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun t ht => (h t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨d, hd, hd₀⟩ := h t (interior_subset ht)
      exact hd.deriv.symm ▸ hd₀
  simpa only [h₀] using hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx

private lemma slope_aux {t : ℝ} (ht : 0 ≤ t) : 0 ≤ t * Real.cosh t - Real.sinh t := by
  refine nonneg_of_slope (f := fun x => x * Real.cosh x - Real.sinh x) (by simp) ?_ ht
  intro x hx
  refine ⟨_, ((hasDerivAt_id' x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x), ?_⟩
  simpa using mul_nonneg hx (Real.sinh_nonneg_iff.mpr hx)

private lemma r_pos_bounds {x : ℝ} (hx : 0 < x) :
    x^2 / (3 + 2*x^2) ≤ r x ∧ r x ≤ x^2 / 3 := by
  have hcos := Real.cosh_pos x
  unfold r
  rw [Real.tanh_eq_sinh_div_cosh]
  constructor
  · have hh : 0 ≤ (3 + x^2)*x*Real.cosh x - (3 + 2*x^2)*Real.sinh x := by
      refine nonneg_of_slope
        (f := fun t => (3 + t^2)*t*Real.cosh t - (3 + 2*t^2)*Real.sinh t)
        (by simp) ?_ hx.le
      intro t ht
      have hd := (hasDerivAt_id' t).pow 2
      refine ⟨_, (((hd.const_add 3).mul (hasDerivAt_id' t)).mul (Real.hasDerivAt_cosh t)).sub
        (((hd.const_mul 2).const_add 3).mul (Real.hasDerivAt_sinh t)), ?_⟩
      have hbound := add_nonneg (mul_nonneg ht (slope_aux ht))
        (mul_nonneg (pow_nonneg ht 3) (Real.sinh_nonneg_iff.mpr ht))
      norm_num [Pi.pow_apply, Pi.mul_apply]
      linarith only [hbound]
    field_simp
    linarith
  · have hh : 0 ≤ 3*Real.sinh x - (3 - x^2)*x*Real.cosh x := by
      refine nonneg_of_slope
        (f := fun t => 3*Real.sinh t - (3 - t^2)*t*Real.cosh t)
        (by simp) ?_ hx.le
      intro t ht
      have hd := (hasDerivAt_id' t).pow 2
      refine ⟨_, ((Real.hasDerivAt_sinh t).const_mul 3).sub
        (((hd.const_sub 3).mul (hasDerivAt_id' t)).mul (Real.hasDerivAt_cosh t)), ?_⟩
      have hbound := add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) ht) (slope_aux ht))
        (mul_nonneg (pow_nonneg ht 3) (Real.sinh_nonneg_iff.mpr ht))
      norm_num [Pi.pow_apply, Pi.mul_apply]
      linarith only [hbound]
    field_simp
    linarith

private lemma r_abs (x : ℝ) : r |x| = r x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx]
    simp [r, Real.tanh_neg]

lemma r_lower (x : ℝ) : x^2 / (3 + 2*x^2) ≤ r x := by
  by_cases hx : x = 0
  · simp [hx, r]
  simpa only [sq_abs, r_abs] using (r_pos_bounds (abs_pos.mpr hx)).1

lemma r_upper {x : ℝ} (hx : x ≠ 0) : r x ≤ x^2 / 3 := by
  simpa only [sq_abs, r_abs] using (r_pos_bounds (abs_pos.mpr hx)).2

lemma h_bounds {x c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (hx : x^2 ≤ 1/2) :
    1 - x^2 ≤ H c x ∧ H c x ≤ 1 + 2*x^2 := by
  unfold H
  constructor
  · calc
      1 - x^2 ≤ -(1-c)*x^2/2 + 1 := by nlinarith [mul_nonneg hc (sq_nonneg x)]
      _ ≤ _ := Real.add_one_le_exp _
      _ ≤ _ := le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_cosh x)
  · calc
      _ ≤ Real.cosh x := mul_le_of_le_one_left (Real.cosh_pos _).le
        (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hc1) (sq_nonneg x)]))
      _ ≤ Real.exp (x^2/2) := Real.cosh_le_exp_half_sq x
      _ ≤ 1 / (1-x^2/2) := Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)
      _ ≤ 1 + 2*x^2 := by
        rw [div_le_iff₀ (by linarith : (0:ℝ) < 1-x^2/2)]
        nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx)]

end

end GaussianProof

open OMA.S_mo_43335

namespace GaussianProof
noncomputable section

variable {n : ℕ} {p : Coeff} {e : ℝ}

/-- At nonnegative radial slope, at least one of the paired terms
has positive slope. This first traps the whole point in a small ball. -/
lemma trap (g : Good n p e) (a : Fin n → ℕ) {x : Fin n → ℝ}
    (hx : x ≠ 0) (hr : 0 ≤ R p a x) :
    S x ≤ e/50 ∧ U a x ≤ e * S x := by
  have hs := Spos hx
  have hu : 0 ≤ U a x := sq_nonneg _
  have hc := g.cp
  have hd := g.dp
  have hD := g.Dp
  have hb := g.bp
  obtain ⟨i, hi⟩ : ∃ i, 0 < (p.c - r (x i)) * x i ^ 2 - p.d * S x - U a x := by
    by_contra! h
    apply (not_lt_of_ge hr)
    unfold R
    exact sub_neg.mpr (lt_of_le_of_lt (Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (Hp _ _).le (h i)) (by positivity))
  have ht : 0 ≤ x i ^ 2 := sq_nonneg _
  have hri : r (x i) < p.c := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) ht, mul_pos hd hs]
  have hrr := (div_lt_iff₀ (by positivity : (0:ℝ) < 3+2*x i^2)).mp
    (lt_of_le_of_lt (r_lower _) hri)
  have hc4 : p.c ≤ 1/4 := by linarith [g.cs,g.es]
  have ht6 : x i^2 ≤ 6*p.c := by nlinarith
  have hr0 : 0 ≤ r (x i) := le_trans (by positivity) (r_lower _)
  have hv : p.d * S x + U a x < p.c * x i^2 := by
    linarith [mul_nonneg hr0 ht]
  constructor
  · have hv' : p.d * S x ≤ p.c * (6*p.c) := by nlinarith
    have hn := g.hn
    have hmul := mul_le_mul_of_nonneg_left hv' (by positivity : 0 ≤ 2 * (n : ℝ))
    have hsmall : p.c * S x ≤ 12 * n * p.c * p.c := by
      linarith only [hmul,congrArg (fun u => u * S x) g.de]
    apply le_of_mul_le_mul_right _ hc
    linarith only [hsmall,congrArg (fun u => u * p.c) g.ce, mul_pos g.ep hc]
  · have htS := sq_le_S x i
    linarith [mul_pos hd hs,mul_le_mul_of_nonneg_left htS hc.le,
      mul_le_mul_of_nonneg_right (show p.c ≤ e by linarith [g.cs]) hs.le]

private lemma one_term (g : Good n p e) (z u w : ℝ)
    (hz : z^2 ≤ e/50) (hu : 0 ≤ u) (hw : 0 ≤ w) :
    H p.c z * ((p.c - r z)*z^2 - u - w) ≤
    p.c*z^2 - (1-2*e)/3 * z^4 - u + u*z^2 := by
  have he := g.ep
  have he1 := g.es
  have hc := g.cp
  obtain ⟨h1,h2⟩ := h_bounds hc.le (by linarith [g.cs]) (show z^2 ≤ 1/2 by linarith)
  have h3 : (1 - e) / 3 ≤ H p.c z / (3+2*z^2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg he.le (sq_nonneg z)]
  have h4 : (1-e)/3 * z^2 ≤ H p.c z * r z := by
    calc
      _ ≤ H p.c z / (3+2*z^2) * z^2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg z)
      _ = H p.c z * (z^2 / (3+2*z^2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (r_lower z) (Hp _ _).le
  linarith only [mul_le_mul_of_nonneg_right h4 (sq_nonneg z),
    mul_le_mul_of_nonneg_right h2 (show 0 ≤ p.c * z^2 by positivity),
    mul_le_mul_of_nonneg_right h1 hu, mul_nonneg (Hp p.c z).le hw,
    mul_le_mul_of_nonneg_right (show 2*p.c ≤ e/3 by linarith [g.cs]) (show 0 ≤ z^4 by positivity)]

/-- The slope estimate forces nearly equal magnitudes, with a gap
small enough for integer rounding. -/
lemma almost_equal (g : Good n p e) (a : Fin n → ℕ) {x : Fin n → ℝ}
    (hx : x ≠ 0) (hr : 0 ≤ R p a x) :
    (n : ℝ) * (∑ i, x i ^ 4) ≤ (1 + 8*e) * S x ^ 2 := by
  have hs := Spos hx
  have hu : 0 ≤ U a x := sq_nonneg _
  have hc := g.cp
  have hd := g.dp
  have hD := g.Dp
  have hb := g.bp
  have hn := g.hn
  have he := g.ep
  have ht := (trap g a hx hr).1
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    one_term g (x i) (p.d * S x) (U a x) ((sq_le_S x i).trans ht)
      (mul_pos hd hs).le hu)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  change _ ≤ p.c * S x - (1-2*e)/3 * (∑ i, x i ^ 4) -
      p.d * ((n:ℝ) * S x) + p.d * S x * S x at hh
  have hcent :
      (p.c/2) * S x * (1 - p.D * S x / 2) ≤
      p.b * Real.exp (-p.D*S x/2) * ((p.D+p.d)*S x + U a x) := by
    have hexp := Real.add_one_le_exp (-p.D*S x/2)
    have h1 := mul_le_mul_of_nonneg_left hexp (show 0 ≤ p.c/2 * S x by positivity)
    have h2 := congrArg (fun z => z * Real.exp (-p.D*S x/2) * S x) g.be
    linarith only [h1,h2,mul_nonneg (mul_pos hb (Real.exp_pos (-p.D*S x/2))).le hu]
  unfold R at hr
  have h0 : (1 - 2*e)/3 * (∑ i, x i ^ 4) ≤ (p.c * p.D / 4 + p.d) * S x ^ 2 := by
    linarith only [hr,hcent,hh,congrArg (fun z => z * S x) g.de]
  have h1 : 3 * (n:ℝ) * (p.c * p.D / 4 + p.d) ≤ 1 + 2 * e := by
    linarith only [g.De, g.de, g.cs, he]
  have h2 : (1-2*e)*((n:ℝ)*(∑ i, x i ^ 4)) ≤ (1+2*e)* S x ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ 3*(n:ℝ)),
      mul_le_mul_of_nonneg_right h1 (sq_nonneg (S x))]
  apply le_of_mul_le_mul_left _ (show 0 < 1 - 2*e by linarith [g.es])
  refine le_trans h2 ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [g.es]) (sq_nonneg _)

end
end GaussianProof

open OMA.S_mo_43335
namespace GaussianProof
noncomputable section
private lemma radial_exp (q : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-q*t^2/2)) (Real.exp (-q/2) * -q) 1 := by
  have hd := (((((hasDerivAt_id' (1:ℝ)).pow 2).const_mul (-q)).div_const 2).exp)
  convert! hd using 1
  change Real.exp (-q/2) * -q = Real.exp (-q*1^2/2) * (-q*((2:ℝ)*1^(2-1:ℕ)*1)/2)
  norm_num
  ring

private lemma radial_H (c x : ℝ) :
    HasDerivAt (fun t : ℝ => H c (t*x)) (H c x * ((c - r x)*x^2)) 1 := by
  have hd := (radial_exp ((1-c)*x^2)).mul ((hasDerivAt_id' (1:ℝ)).mul_const x).cosh
  convert! hd using 1
  · funext t
    simp only [H, Pi.mul_apply]
    congr 2
    ring
  · simp only [H, r, Real.tanh_eq_sinh_div_cosh, one_mul, one_pow, mul_one, neg_mul]
    by_cases hx : x = 0
    · simp [hx]
    have hc := Real.cosh_pos x
    field_simp
    ring

private lemma radial_S {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    S (t • x) = t^2 * S x := by
  simp [S, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

private lemma radial_U {n : ℕ} (a : Fin n → ℕ) (x : Fin n → ℝ) (t : ℝ) :
    U a (t • x) = t^2 * U a x := by
  simp only [U, Pi.smul_apply, smul_eq_mul, ← mul_pow, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma radial {n : ℕ} (p : Coeff) (a : Fin n → ℕ) (x : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => mixture p a (t • x))
      (Real.exp (-(p.d*S x + U a x)/2) * R p a x) 1 := by
  have hs : HasDerivAt (fun t : ℝ => ∑ i, H p.c (t*x i))
      (∑ i, H p.c (x i) * ((p.c - r (x i))*x i^2)) 1 :=
    HasDerivAt.fun_sum (A := fun i (t : ℝ) => H p.c (t*x i))
      (fun i _ => radial_H _ _)
  have hd := (radial_exp (p.d*S x + U a x)).mul
    (hs.add ((radial_exp (p.D*S x)).const_mul p.b))
  convert! hd using 1
  · funext t
    change Real.exp (-(p.d*S (t • x) + U a (t • x))/2) *
        ((∑ i, H p.c ((t • x) i)) + p.b * Real.exp (-p.D*S (t • x)/2)) = _
    simp only [radial_S, radial_U, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [show -(p.d * (t ^ 2 * S x) + t ^ 2 * U a x) / 2 =
        -(p.d * S x + U a x) * t ^ 2 / 2 by ring,
      show -p.D * (t ^ 2 * S x) / 2 = -(p.D*S x)*t^2/2 by ring]
  · simp only [R, one_pow, mul_one, one_mul, Pi.add_apply, neg_mul,
      mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring

lemma continuous_mix {n : ℕ} (p : Coeff) (a : Fin n → ℕ) :
    Continuous (mixture p a) := by
  unfold mixture
  fun_prop

end
end GaussianProof

noncomputable section

namespace GaussianProof

open Filter Topology Metric

lemma max_deriv_zero {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    {d : ℝ} (hm : IsLocalMax f x)
    (hd : HasDerivAt (fun t : ℝ => f (t • x)) d 1) : d = 0 := by
  have hm' : IsLocalMax f ((fun t : ℝ => t • x) 1) := by simpa using hm
  have hc : ContinuousAt (fun t : ℝ => t • x) 1 := continuousAt_id.smul continuousAt_const
  exact (IsLocalMax.comp_continuous (g := fun t : ℝ => t • x) (b := (1:ℝ)) hm' hc).hasDerivAt_eq_zero hd

lemma two_modes {n : ℕ} (f : (Fin n → ℝ) → ℝ) (hf : Continuous f)
    (he : ∀ x, f (-x) = f x)
    (hout : ∀ x, 1 ≤ ‖x‖ → ∃ d : ℝ, d < 0 ∧ HasDerivAt (fun t : ℝ => f (t • x)) d 1)
    (hy : ¬ IsLocalMax f 0) : ∃ x y, x ≠ y ∧ IsLocalMax f x ∧ IsLocalMax f y := by
  obtain ⟨x,hx,hm⟩ := (isCompact_closedBall (0 : Fin n → ℝ) 1).exists_isMaxOn
    ⟨0, mem_closedBall_self zero_le_one⟩ hf.continuousOn
  have inner : ‖x‖ < 1 := by
    by_contra! h
    obtain ⟨d,hd,hder⟩ := hout x h
    apply hd.not_ge
    apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hder).1
    have ht : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < t :=
      (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,ht] with t ht1 ht0
    have ht' : t < 1 := ht1
    have hb : t • x ∈ closedBall (0 : Fin n → ℝ) 1 := by
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos ht0]
      exact mul_le_one₀ ht'.le (norm_nonneg x) (mem_closedBall_zero_iff.mp hx)
    rw [slope_def_field,one_smul]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr ((isMaxOn_iff.mp hm) _ hb))
      (sub_nonpos.mpr ht'.le)
  have hm' := hm.isLocalMax (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr inner))
  refine ⟨x,-x,?_,hm',?_⟩
  · intro h
    have hzero : x = 0 := by
      funext i
      have hi : x i = -x i := congrFun h i
      change x i = (0 : ℝ)
      linarith
    exact hy (hzero ▸ hm')
  · have hn : IsMaxOn f (closedBall (0 : Fin n → ℝ) 1) (-x) := by
      apply isMaxOn_iff.mpr
      intro z hz
      rw [he]
      exact (isMaxOn_iff.mp hm) z hz
    apply hn.isLocalMax
    apply closedBall_mem_nhds_of_mem
    rw [mem_ball_zero_iff,norm_neg]
    exact inner

end GaussianProof

end

noncomputable section

namespace GaussianProof

private lemma round_abs {x b : ℝ} (hb : 0 ≤ b) (h : x^2 ≤ b^2) : |x| ≤ b := by
  by_contra! hx
  nlinarith [sq_abs x]

private lemma round_coord (x m K : ℝ) (hm : 0 < m)
    (h : |K * (x^2 - m^2)| ≤ m^2) :
    |K * (x - ((if 0 ≤ x then 1 else -1 : ℤ) : ℝ) * m)| ≤ m := by
  by_cases hx : 0 ≤ x
  · rw [if_pos hx, Int.cast_one, one_mul]
    apply le_of_mul_le_mul_right _ (show 0 < x + m by linarith)
    calc
      _ = |K * (x^2 - m^2)| := by
        rw [← abs_of_nonneg (show 0 ≤ x + m by linarith), ← abs_mul]
        congr 1
        ring
      _ ≤ m^2 := h
      _ ≤ _ := by nlinarith
  · rw [if_neg hx, Int.cast_neg, Int.cast_one, neg_mul, one_mul, sub_neg_eq_add]
    apply le_of_mul_le_mul_right _ (show 0 < m - x by linarith)
    calc
      _ = |-(K * (x^2 - m^2))| := by
        rw [← abs_of_nonneg (show 0 ≤ m - x by linarith), ← abs_mul]
        congr 1
        ring
      _ ≤ m^2 := by rwa [abs_neg]
      _ ≤ _ := by nlinarith

lemma rounding {n : ℕ} (hn : 0 < n) (a : Fin n → ℕ) (x : Fin n → ℝ)
    (e S : ℝ) (_he : 0 < e) (heq : 256 * n * (1 + ∑ i, (a i : ℝ))^2 * e = 1)
    (hS : 0 < S) (hsq : ∑ i, (x i)^2 = S)
    (hsmall : (∑ i, (a i : ℝ) * x i)^2 ≤ e * S)
    (hbal : (n : ℝ) * (∑ i, (x i)^4) ≤ (1 + 8*e)*S^2) :
    Balanced a := by
  let m := Real.sqrt (S / n)
  let K := 4 * (1 + ∑ i, (a i : ℝ))
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm : 0 < m := by unfold m; positivity
  have hK : 0 < K := by unfold K; positivity
  have hke : 16 * K^2 * (n : ℝ) * e = 1 := by
    unfold K
    convert heq using 1
    ring
  have hms : (n : ℝ) * m^2 = S := by
    unfold m
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hn'.ne']
  have var : (n : ℝ) * (∑ i, ((x i)^2 - m^2)^2) ≤ 8 * e * S^2 := by
    have id : (∑ i, ((x i)^2 - m^2)^2) =
        (∑ i, (x i)^4) - 2*m^2*S + (n : ℝ) * m^4 := by
      rw [← hsq, Finset.mul_sum, ← Finset.sum_sub_distrib]
      have ht : (n : ℝ) * m^4 = ∑ _i : Fin n, m^4 := by simp
      rw [ht, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [id]
    calc
      _ = (n : ℝ) * (∑ i, (x i)^4) - S^2 := by rw [← hms]; ring
      _ ≤ _ := by linarith
  have dev (i : Fin n) : |K * ((x i)^2 - m^2)| ≤ m^2 := by
    apply round_abs (sq_nonneg _)
    apply le_of_mul_le_mul_right _ hn'
    have hi : ((x i)^2 - m^2)^2 ≤ ∑ j, ((x j)^2 - m^2)^2 :=
      Finset.single_le_sum (f := fun j => ((x j)^2 - m^2)^2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    calc
      _ = K^2 * ((n : ℝ) * ((x i)^2 - m^2)^2) := by ring
      _ ≤ K^2 * (8 * e * S^2) := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hi hn'.le).trans var) (sq_nonneg _)
      _ = (16 * K^2 * (n : ℝ) * e) * ((m^2)^2 * n) / 2 := by rw [← hms]; ring
      _ ≤ _ := by rw [hke]; nlinarith [show 0 ≤ (m^2)^2 * (n : ℝ) by positivity]
  have sm : |K * (∑ i, (a i : ℝ) * x i)| ≤ m := by
    apply round_abs hm.le
    rw [mul_pow]
    calc
      _ ≤ K^2 * (e * S) := mul_le_mul_of_nonneg_left hsmall (sq_nonneg _)
      _ = (16 * K^2 * (n : ℝ) * e) * m^2 / 16 := by rw [← hms]; ring
      _ ≤ m^2 := by rw [hke]; nlinarith
  let s : Fin n → ℤ := fun i => if 0 ≤ x i then 1 else -1
  let z : ℤ := ∑ i, (a i : ℤ) * s i
  have err : |∑ i, (a i : ℝ) * (K * (x i - (s i : ℝ) * m))| ≤
      (∑ i, (a i : ℝ)) * m := by
    rw [Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (round_coord (x i) m K hm (dev i)) (Nat.cast_nonneg _)
  have eq : K * m * (z : ℝ) =
      K * (∑ i, (a i : ℝ) * x i) -
      (∑ i, (a i : ℝ) * (K * (x i - (s i : ℝ) * m))) := by
    unfold z
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hz : |(z : ℝ)| < 1 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ K * m by positivity)
    rw [mul_one, ← abs_of_pos (mul_pos hK hm), ← abs_mul, eq]
    calc
      _ ≤ _ := abs_sub _ _
      _ ≤ m + (∑ i, (a i : ℝ)) * m := add_le_add sm err
      _ < |K * m| := by
        rw [abs_of_pos (mul_pos hK hm)]
        unfold K
        nlinarith [show 0 ≤ (∑ i, (a i : ℝ)) * m by positivity]
  have hz' : |z| < 1 := by exact_mod_cast hz
  refine ⟨s, fun i => ?_, show z = 0 by rw [abs_lt] at hz'; omega⟩
  unfold s
  split <;> simp

end GaussianProof

end

open OMA.S_mo_43335
namespace GaussianProof
noncomputable section

variable {n : ℕ} {p : Coeff} {e : ℝ}

/-- Along a balanced sign ray the positive fourth-order surplus wins
over the error terms, uniformly on a punctured interval. -/
private lemma up_term (g : Good n p e) (z t : ℝ)
    (ht : 0 < t) (hz : z^2 = t) (hc : t ≤ p.c)
    (hv : p.D * ((n : ℝ)*t) / 2 ≤ e/4) :
    (p.c/2) * Real.exp (-p.D * ((n : ℝ)*t) / 2) < H p.c z * (p.c/2 - r z) := by
  have he := g.ep
  have hn := g.hn
  have hD := g.Dp
  have hp := g.cp
  have hs := g.es
  let v := p.D * ((n : ℝ)*t) / 2
  have hvp : 0 < v := by unfold v; positivity
  change v ≤ e/4 at hv
  have hvx : Real.exp (-v) ≤ 1 - v + v^2 := by
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos v)]
    have h1 : 0 < 1 - v + v^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp v) h1.le,
      show 0 < v ^ 3 by positivity]
  have hv1 : p.c/2 * v = (1+e)/3*t := by
    unfold v
    linarith only [congrArg (fun u => u * t) g.De]
  have hz0 : z ≠ 0 := by intro h; subst z; norm_num at hz; linarith
  have hb := (h_bounds hp.le (by linarith [g.cs]) (show z^2 ≤ 1/2 by linarith [g.cs])).1
  rw [hz] at hb
  have hr := r_upper hz0
  rw [hz] at hr
  rw [neg_mul, neg_div]
  change p.c / 2 * Real.exp (-v) < _
  calc
    _ ≤ p.c / 2 * (1 - v + v^2) := mul_le_mul_of_nonneg_left hvx (by positivity)
    _ < (1 - t) * (p.c/2 - t/3) := by
      have hm : (1+e)*v ≤ e/2 := by nlinarith
      linarith only [hv1,congrArg (fun u => u * v) hv1,
        mul_le_mul_of_nonneg_right hm ht.le,
        mul_le_mul_of_nonneg_right g.cs ht.le, mul_pos he ht, sq_nonneg t]
    _ ≤ H p.c z * (p.c/2 - r z) :=
      mul_le_mul hb (by linarith) (by linarith) (Hp _ _).le

lemma up_ray (g : Good n p e) (a : Fin n → ℕ) (x : Fin n → ℝ)
    (hu : U a x = 0) (t : ℝ) (ht : 0 < t) (hx : ∀ i, x i ^ 2 = t)
    (hc : t ≤ p.c) (hv : p.D * ((n : ℝ)*t)/2 ≤ e/4) :
    0 < R p a x := by
  have hs : S x = (n:ℝ)*t := by simp [S,hx]
  have hd : p.d * ((n:ℝ)*t) = p.c/2*t := by
    linarith only [congrArg (fun u => u * t) g.de]
  have hn : 0 < n := by exact_mod_cast (show (1:ℝ) ≤ n from g.hn)
  have hsum := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr
    (show Nonempty (Fin n) from ⟨⟨0,hn⟩⟩)) (fun i _ =>
      mul_lt_mul_of_pos_right (up_term g (x i) t ht (hx i) hc hv) ht)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  unfold R
  rw [hu,hs,hd,add_zero]
  apply sub_pos.mpr
  convert! hsum using 1
  · linarith only [congrArg (fun u => u * Real.exp (-p.D*((n:ℝ)*t)/2) * ((n:ℝ)*t)) g.be]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [hx i]
    ring

end
end GaussianProof

open OMA.S_mo_43335
open Filter Topology

namespace GaussianProof

noncomputable section
variable {n : ℕ} {p : Coeff} {e : ℝ}

private lemma strict_rise (g : Good n p e) (a : Fin n → ℕ) (v : Fin n → ℝ)
    (hu : U a v = 0) (hv : ∀ i, v i ^ 2 = 1)
    (t : ℝ) (ht : 0 < t) (hc : t ^ 2 ≤ p.c)
    (hD : p.D * ((n : ℝ) * t^2)/2 ≤ e/4) :
    0 < deriv (fun s : ℝ => mixture p a (s • v)) t := by
  let x := t • v
  have hx : U a x = 0 := by
    simp only [x,U,Pi.smul_apply,smul_eq_mul]
    unfold U at hu
    rw [show (∑ i, (a i : ℝ) * (t * v i)) = t * ∑ i, (a i : ℝ) * v i by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring]
    rw [mul_pow,hu,mul_zero]
  have hr := up_ray g a x hx (t^2) (sq_pos_of_pos ht)
    (fun i => by simp [x, Pi.smul_apply, smul_eq_mul, mul_pow, hv]) hc hD
  have hdt := (hasDerivAt_id' t).div_const t
  have hd := radial p a x
  rw [← div_self ht.ne'] at hd
  have hcomp := hd.comp (h := fun u => u / t) t hdt
  have hfun : (fun s : ℝ => mixture p a (s • x)) ∘ (fun u => u / t) =
      (fun s : ℝ => mixture p a (s • v)) := by
    funext u
    simp only [Function.comp_apply, x, smul_smul, div_mul_cancel₀ _ ht.ne']
  rw [hfun] at hcomp
  rw [hcomp.deriv]
  exact mul_pos (mul_pos (Real.exp_pos _) hr) (one_div_pos.mpr ht)

lemma origin_not_max (g : Good n p e) {a : Fin n → ℕ} (ha : Balanced a) :
    ¬ IsLocalMax (mixture p a) 0 := by
  obtain ⟨s, hs, hsum⟩ := ha
  let v : Fin n → ℝ := fun i => (s i : ℝ)
  have hv : ∀ i, v i ^ 2 = 1 := by
    intro i
    rcases hs i with h|h <;> simp [v,h]
  have hu : U a v = 0 := by
    have hz : ∑ i, (a i : ℝ) * v i = 0 := by
      unfold v
      exact_mod_cast hsum
    simp [U,hz]
  let f := fun t : ℝ => mixture p a (t • v)
  have hc : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
  have hfc : Continuous f := (continuous_mix p a).comp hc
  intro hm
  have hma : IsLocalMax (mixture p a) ((fun t : ℝ => t • v) 0) := by simpa using hm
  have hmf : IsLocalMax f 0 := hma.comp_continuous (g := fun t : ℝ => t • v) (b := (0:ℝ)) hc.continuousAt
  have hs0 : ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ), u^2 < p.c := by
    have h := (show Continuous (fun t : ℝ => t^2) by fun_prop).continuousWithinAt
      (x := 0) (s := Set.Ioi 0)
    exact h.eventually (gt_mem_nhds (by simpa using g.cp : (0:ℝ)^2 < p.c))
  have hd0 : ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ), p.D * ((n:ℝ)*u^2)/2 < e/4 := by
    have h := (show Continuous (fun t : ℝ => p.D * ((n:ℝ)*t^2)/2) by fun_prop).continuousWithinAt
      (x := 0) (s := Set.Ioi 0)
    exact h.eventually (gt_mem_nhds (by simp [g.ep] : p.D * ((n:ℝ)*0^2)/2 < e/4))
  have hmax : ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ), f u ≤ f 0 :=
    (show ∀ᶠ u in 𝓝 (0:ℝ), f u ≤ f 0 from hmf).filter_mono nhdsWithin_le_nhds
  obtain ⟨u,hup,hu1,hu2,hu3⟩ :=
    ((show ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ), 0 < u from self_mem_nhdsWithin).and (hs0.and (hd0.and hmax))).exists
  change 0 < u at hup
  have hmon : StrictMonoOn f (Set.Icc 0 u) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hfc.continuousOn
    rw [interior_Icc]
    intro t ht
    have htu : t^2 ≤ u^2 := pow_le_pow_left₀ ht.1.le ht.2.le 2
    have hD := g.Dp
    refine strict_rise g a v hu hv t ht.1 (htu.trans hu1.le) (le_trans ?_ hu2.le)
    gcongr
  exact (hmon (Set.left_mem_Icc.mpr hup.le) (Set.right_mem_Icc.mpr hup.le) hup).not_ge hu3

end
end GaussianProof

open OMA.S_mo_43335
namespace GaussianProof
variable {n : ℕ}

lemma even_mix (p : Coeff) (a : Fin n → ℕ) (x : Fin n → ℝ) :
    mixture p a (-x) = mixture p a x := by
  simp only [mixture,Pi.neg_apply,neg_sq,mul_neg,Finset.sum_neg_distrib,Real.cosh_neg]

lemma outside {p : Coeff} {e : ℝ} (g : Good n p e) (a : Fin n → ℕ)
    (x : Fin n → ℝ) (hx : 1 ≤ ‖x‖) : ∃ d : ℝ, d < 0 ∧
    HasDerivAt (fun t : ℝ => mixture p a (t • x)) d 1 := by
  refine ⟨_,mul_neg_of_pos_of_neg (Real.exp_pos _) ?_, radial p a x⟩
  by_contra! hr
  have hx0 : x ≠ 0 := by intro h; subst x; norm_num at hx
  have ht := (trap g a hx0 hr).1
  have hh : ‖x‖ ≤ 1/2 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)).mpr ?_
    intro i
    rw [Real.norm_eq_abs]
    nlinarith [sq_le_S x i, g.es, sq_abs (x i)]
  linarith

end GaussianProof

open GaussianProof in
theorem OMA.solution : type_of% @OMA.S_mo_43335.main := by
  intro n hn a
  obtain ⟨e,g,heq⟩ := make_good hn a
  refine ⟨⟨g.cp, by linarith [g.cs,g.es], g.dp, g.Dp, g.bp⟩, ?_⟩
  constructor
  · intro ha
    exact two_modes _ (continuous_mix _ a) (even_mix _ a) (outside g a) (origin_not_max g ha)
  · rintro ⟨x,y,hxy,hx,hy⟩
    obtain ⟨z,hz,hm⟩ : ∃ z, z ≠ 0 ∧ IsLocalMax (mixture (parameters a) a) z := by
      by_cases h : x = 0
      · exact ⟨y,fun h' => hxy (h.trans h'.symm),hy⟩
      · exact ⟨x,h,hx⟩
    have h0 := max_deriv_zero hm (radial (parameters a) a z)
    have hr := ((mul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne').ge
    exact rounding hn a z e (S z) g.ep heq (Spos hz) rfl
      (trap g a hz hr).2 (almost_equal g a hz hr)
