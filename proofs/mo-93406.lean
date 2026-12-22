import OMAStatements.S_mo_93406
import Mathlib

/-!
# A differential transcendence theorem for the first Hurwitz zeta derivative

Source: https://mathoverflow.net/questions/93406
Credit: @Cameron-Lyons

Write H(z) = ∂q ζ(q,z), with Re q > 1. We prove that H and all of its z
derivatives are algebraically independent over a differential ring containing
the zeta functions of every fixed order, including positive rescalings and
translations. This prevents H from lying even in a finitely generated
differential algebra as in the question.

At each −n, analytic continuation w ↦ w + 2πi k in the local coordinate
z+n = exp w has pure exponential dependence on k for the coefficients.
For H it has an extra linear factor, caused by log(z+n). The independence
of generalized shift eigenspaces lets us extract the linear term of any
putative polynomial identity. Varying n shows that every partial derivative
of the polynomial is also a relation. This is impossible in characteristic
zero. The proof works with actual convergent series, their local continuations
and germs, without any axiom about special functions.
-/

namespace OMA.S_mo_93406

open Filter Set Function
open scoped Topology BigOperators

noncomputable section

/-! ## Exponential polynomials on the nonnegative integers -/

section

open Polynomial

/-- Finite sums of pure exponentials in the winding number, with coefficients
that are polynomials in a separate indeterminate. -/
inductive Wave : (ℕ → ℂ[X]) → Prop
  | term (c : ℂ) (hc : c ≠ 0) (P : ℂ[X]) : Wave (fun k => c ^ k • P)
  | add {F G} : Wave F → Wave G → Wave (fun k => F k + G k)

lemma Wave.const (P : ℂ[X]) : Wave (fun _ => P) := by
  simpa using Wave.term 1 one_ne_zero P

lemma Wave.mul {F G} (hf : Wave F) (hg : Wave G) : Wave (fun k => F k * G k) := by
  induction hf with
  | add _ _ hi hj => simpa only [add_mul] using hi.add hj
  | term c hc P =>
    induction hg with
    | add _ _ hi hj => simpa only [mul_add] using hi.add hj
    | term d hd Q =>
      simpa only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_pow] using
        Wave.term (d*c) (mul_ne_zero hd hc) (P*Q)

lemma Wave.group {F} (hf : Wave F) :
    ∃ u : ℂˣ →₀ ℂ[X], ∀ k, F k = u.sum (fun c P => (c : ℂ) ^ k • P) := by
  classical
  induction hf with
  | term c hc P =>
    refine ⟨Finsupp.single (Units.mk0 c hc) P, fun k => ?_⟩
    rw [Finsupp.sum_single_index (by simp)]
    rfl
  | add _ _ hi hj =>
    obtain ⟨u, hu⟩ := hi
    obtain ⟨v, hv⟩ := hj
    refine ⟨u+v, fun k => ?_⟩
    dsimp only
    rw [hu, hv, Finsupp.sum_add_index (by simp) (by simp [smul_add])]

def nextTerm : Module.End ℂ (ℕ → ℂ) where
  toFun u k := u (k+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def expPoly (c : ℂ) (P : ℂ[X]) (k : ℕ) := c ^ k * P.eval (k : ℂ)

lemma expPoly_gen (c : ℂ) (P : ℂ[X]) : expPoly c P ∈ nextTerm.maxGenEigenspace c := by
  induction P using WellFounded.induction (InvImage.wf (fun p : ℂ[X] => p.degree) wellFounded_lt) with
  | h P ih =>
    by_cases hp : P = 0
    · simp [hp, show expPoly c 0 = 0 by ext; simp [expPoly]]
    have hlt : (P - taylor 1 P).degree < P.degree :=
      degree_sub_lt_left (degree_taylor ..).symm hp (leadingCoeff_taylor ..).symm
    have hg := ih _ hlt
    rw [Module.End.mem_maxGenEigenspace] at hg ⊢
    obtain ⟨k,hk⟩ := hg
    have e : (nextTerm - c • 1) (expPoly c P) = (-c) • expPoly c (P - taylor 1 P) := by
      ext n
      change expPoly c P (n+1) - c * expPoly c P n = -c * expPoly c (P - taylor 1 P) n
      simp only [expPoly, pow_succ, Nat.cast_add, Nat.cast_one, eval_sub, taylor_eval]
      ring
    exact ⟨k+1,by rw [pow_succ, Module.End.mul_apply, e, map_smul, hk, smul_zero]⟩

end

section

open Polynomial

lemma Wave.diagonal {F} (hf : Wave F) (hz : ∀ k : ℕ, (F k).eval (k : ℂ) = 0) :
    F 0 = 0 := by
  classical
  obtain ⟨u,hu⟩ := hf.group
  have hs : ∑ c ∈ u.support, expPoly (c : ℂ) (u c) = 0 := by
    ext k
    have h := hz k
    rw [hu, Finsupp.sum, eval_finsetSum] at h
    simpa only [Finset.sum_apply, expPoly, eval_smul, smul_eq_mul, Pi.zero_apply] using h
  have hi := nextTerm.independent_maxGenEigenspace.comp
    (show Injective (fun c : ℂˣ => (c : ℂ)) from Units.val_injective)
  have he := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hi u.support
    (fun c => expPoly (c : ℂ) (u c)) (fun c _ => expPoly_gen (c : ℂ) (u c)) hs
  rw [hu, Finsupp.sum]
  refine Finset.sum_eq_zero fun c hc => ?_
  have hz' : u c = 0 := by
    apply eq_zero_of_infinite_isRoot
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono ?_
    rintro _ ⟨k,rfl⟩
    exact (mul_eq_zero.mp (congrFun (he c hc) k)).resolve_left (pow_ne_zero _ c.ne_zero)
  rw [hz', smul_zero]

lemma prod_one (P Q : ℂ[X]) :
    (P*Q).coeff 1 = P.coeff 1 * Q.coeff 0 + P.coeff 0 * Q.coeff 1 := by
  rw [coeff_mul]
  simp [Finset.Nat.antidiagonal_succ, add_comm]

end

/-! ## The convergent series and differentiation in the order -/

lemma open_dom (a : ℝ) : IsOpen (domain a) :=
  (isOpen_lt continuous_const Complex.continuous_re).union
    (isOpen_lt continuous_const Complex.continuous_im)

lemma connected_dom (a : ℝ) : IsPreconnected (domain a) :=
  IsPreconnected.union ((a:ℂ) + 1 + Complex.I)
    (by change a < ((a:ℂ) + 1 + Complex.I).re; simp)
    (by change 0 < ((a:ℂ) + 1 + Complex.I).im; simp) (convex_halfSpace_re_gt a).isPreconnected
    (convex_halfSpace_im_gt 0).isPreconnected

lemma dom_zero {z : ℂ} {a : ℝ} (ha : 0 ≤ a) (hz : z ∈ domain a) : z ∈ domain 0 :=
  Or.imp_left (lt_of_le_of_lt ha) hz

lemma dom_slit {z : ℂ} (hz : z ∈ domain 0) : z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.imp_right ne_of_gt hz)

lemma dom_add {z : ℂ} (hz : z ∈ domain 0) (n : ℕ) : z + n ∈ domain 0 := by
  simp only [domain, mem_ofPred_eq, Complex.add_re, Complex.natCast_re,
    Complex.add_im, Complex.natCast_im, add_zero] at *
  exact hz.imp_left (fun h => add_pos_of_pos_of_nonneg h (Nat.cast_nonneg n))

lemma normal_series {S : Set ℂ} (hS : IsOpen S) {f : ℕ → ℂ → ℂ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) S) {M : ℕ → ℝ} (hb : Summable M)
    (hle : ∀ᶠ n in atTop, ∀ z ∈ S, ‖f n z‖ ≤ M n) :
    AnalyticOnNhd ℂ (fun z => ∑' n, f n z) S ∧
    ∀ z ∈ S, HasSum (fun n => deriv (f n) z) (deriv (fun x => ∑' n, f n x) z) := by
  rw [← Nat.cofinite_eq_atTop] at hle
  have h := (tendstoUniformlyOn_tsum_of_cofinite_eventually hb hle).tendstoLocallyUniformlyOn
  have hs : ∀ᶠ s : Finset ℕ in atTop, DifferentiableOn ℂ (fun z => ∑ n ∈ s, f n z) S :=
    Eventually.of_forall fun _ => DifferentiableOn.fun_sum fun i _ => hf i
  refine ⟨(h.differentiableOn hs hS).analyticOnNhd hS, fun z hz => ?_⟩
  rw [HasSum]
  convert! (h.deriv hs hS).tendsto_at hz using 1
  ext1 s
  exact (deriv_fun_sum fun i _ => (hf i).differentiableAt (hS.mem_nhds hz)).symm

def limitTerm (q z : ℂ) := -Complex.log z * z ^ (-q)

open Real in
def envelope (δ B : ℝ) (n : ℕ) :=
  (1 + δ⁻¹ + π) * exp (π * B) * ((n : ℝ) / 2) ^ (-1 - δ)

lemma summable_envelope (δ B : ℝ) (hδ : 0 < δ) : Summable (envelope δ B) := by
  unfold envelope
  simp_rw [Real.div_rpow (Nat.cast_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]
  exact ((Real.summable_nat_rpow.mpr (show -1 - δ < -1 by linarith)).div_const _).mul_left _

open Real in
lemma log_est {w : ℂ} {δ : ℝ} (hδ : 0 < δ) (hw : 1 ≤ ‖w‖) :
    1 + ‖Complex.log w‖ ≤ (1 + δ⁻¹ + π) * ‖w‖ ^ δ := by
  have ht := Complex.norm_le_abs_re_add_abs_im (Complex.log w)
  rw [Complex.log_re, Complex.log_im, abs_of_nonneg (log_nonneg hw)] at ht
  have hl := log_le_rpow_div (norm_nonneg w) hδ
  rw [div_eq_mul_inv] at hl
  have h := one_le_rpow hw hδ.le
  nlinarith [Complex.abs_arg_le_pi w, mul_le_mul_of_nonneg_left h Real.pi_pos.le]

open Real in
lemma term_bound {q w : ℂ} {δ B : ℝ} {n : ℕ} (hδ : 0 < δ) (hq : 1+2*δ ≤ q.re)
    (hi : |q.im| ≤ B) (hn : 1 ≤ (n : ℝ)/2) (hw : (n : ℝ)/2 ≤ ‖w‖) :
    ‖w ^ (-q)‖ + ‖limitTerm q w‖ ≤ envelope δ B n := by
  have hw' := hn.trans hw
  have hw0 : 0 < ‖w‖ := by linarith
  have hpow : ‖w‖ ^ δ * ‖w‖ ^ (-q.re) ≤ ((n:ℝ)/2) ^ (-1-δ) := by
    rw [← rpow_add hw0]
    exact (rpow_le_rpow_of_exponent_le hw' (show δ + -q.re ≤ -1-δ by linarith)).trans
      (rpow_le_rpow_of_nonpos (by linarith) hw (by linarith))
  have ha : ‖w ^ (-q)‖ ≤ ‖w‖ ^ (-q.re) * exp (π*B) := by
    apply (Complex.norm_cpow_le w (-q)).trans
    rw [Complex.neg_re, Complex.neg_im, mul_neg, exp_neg, div_inv_eq_mul]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      ((le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul (Complex.abs_arg_le_pi w) hi (abs_nonneg _) pi_pos.le))) (by positivity)
  rw [limitTerm, norm_mul, norm_neg, ← one_add_mul]
  refine (mul_le_mul (log_est hδ hw') ha (norm_nonneg _) (by positivity)).trans ?_
  unfold envelope
  calc
    _ = (1 + δ⁻¹ + π) * exp (π * B) * (‖w‖ ^ δ * ‖w‖ ^ (-q.re)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

lemma term_tail {δ : ℝ} (hδ : 0 < δ) (B R : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ z q : ℂ, R ≤ z.re → 1 + 2*δ ≤ q.re → |q.im| ≤ B →
      ‖(z+n) ^ (-q)‖ + ‖limitTerm q (z+n)‖ ≤ envelope δ B n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2-2*R)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2:ℝ))] with n hn hn'
  intro z q hz hq hi
  refine term_bound hδ hq hi (by linarith) (le_trans ?_ (Complex.re_le_norm _))
  rw [Complex.add_re, Complex.natCast_re]
  linarith

lemma sum_holo {q : ℂ} (hq : 1 < q.re) {f : ℂ → ℂ}
    (hf : ∀ z ∈ domain 0, DifferentiableAt ℂ f z)
    (hle : ∀ w, ‖f w‖ ≤ ‖w ^ (-q)‖ + ‖limitTerm q w‖) :
    AnalyticOnNhd ℂ (fun z => ∑' n : ℕ, f (z+n)) (domain 0) ∧
    ∀ z ∈ domain 0, (∑' n : ℕ, f (z+n)) = f z + ∑' n : ℕ, f (z+1+n) := by
  let δ := (q.re-1)/3
  have hd : 0 < δ := by unfold δ; linarith
  have hdq : 1 + 2*δ ≤ q.re := by unfold δ; linarith
  have hl (R : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, R ≤ z.re →
      ‖f (z+n)‖ ≤ envelope δ |q.im| n := by
    filter_upwards [term_tail hd |q.im| R] with n hn
    exact fun z hz => (hle _).trans (hn z q hz hdq le_rfl)
  have hs := summable_envelope _ |q.im| hd
  constructor
  · intro z hz
    let S := domain 0 ∩ {x : ℂ | z.re - 1 < x.re}
    have ho : IsOpen S := (open_dom 0).inter (isOpen_lt continuous_const Complex.continuous_re)
    refine (normal_series (f := fun n x => f (x+n)) ho ?_ hs ?_).1 z ⟨hz,sub_one_lt z.re⟩
    · intro n x hx
      exact ((hf _ (dom_add hx.1 n)).comp x (differentiableAt_id.add_const _)).differentiableWithinAt
    · filter_upwards [hl (z.re-1)] with n hn using fun x hx => hn x (le_of_lt hx.2)
  · intro z _
    have h : Summable (fun n : ℕ => f (z+n)) := by
      apply Summable.of_norm_bounded_eventually hs
      rw [Nat.cofinite_eq_atTop]
      exact (hl z.re).mono fun n hn => hn z le_rfl
    rw [h.tsum_eq_zero_add, Nat.cast_zero, add_zero]
    congr 1
    exact tsum_congr fun n => by rw [Nat.cast_add, Nat.cast_one]; ring_nf

def H (q z : ℂ) : ℂ := ∑' n : ℕ, limitTerm q (z+n)

lemma Z_shift {q : ℂ} (hq : 1 < q.re) : ShiftLaw q (Z q) := by
  have h := sum_holo (f := fun w => w ^ (-q)) hq
    (fun _ hz => differentiableAt_id.cpow_const (dom_slit hz))
    (fun _ => le_add_of_nonneg_right (norm_nonneg _))
  exact ⟨h.1,fun z hz => (h.2 z hz).trans (add_comm ..)⟩

lemma H_shift {q : ℂ} (hq : 1 < q.re) :
    AnalyticOnNhd ℂ (H q) (domain 0) ∧
    ∀ z ∈ domain 0, H q z = H q (z+1) + limitTerm q z := by
  have h := sum_holo (f := limitTerm q) hq (fun z hz =>
    (differentiableAt_id.clog (dom_slit hz)).neg.mul
      (differentiableAt_id.cpow_const (dom_slit hz)))
    (fun _ => le_add_of_nonneg_left (norm_nonneg _))
  exact ⟨h.1,fun z hz => (h.2 z hz).trans (add_comm ..)⟩

lemma Z_deriv {q z : ℂ} (hq : 1 < q.re) (hz : z ∈ domain 0) :
    HasDerivAt (fun t => Z t z) (H q z) q := by
  let f : ℕ → ℂ → ℂ := fun n t => (z+n) ^ (-t)
  have hd (n : ℕ) (t : ℂ) : HasDerivAt (f n) (limitTerm t (z+n)) t := by
    have hw := Complex.slitPlane_ne_zero (dom_slit (dom_add hz n))
    convert! (hasDerivAt_id' t).neg.const_cpow (Or.inl hw) using 1
    simp only [limitTerm, Pi.neg_apply]
    ring
  let δ := (q.re - 1) / 3
  have hδ : 0 < δ := by unfold δ; linarith
  have hle : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Metric.ball q δ,
      ‖f n t‖ ≤ envelope δ (|q.im|+δ) n := by
    filter_upwards [term_tail hδ (|q.im|+δ) z.re] with n hn
    intro t ht
    rw [Metric.mem_ball,dist_eq_norm] at ht
    refine le_trans (le_add_of_nonneg_right (norm_nonneg _)) (hn z t le_rfl ?_ ?_)
    · have hr := (abs_lt.mp ((Complex.abs_re_le_norm (t-q)).trans_lt ht)).1
      rw [Complex.sub_re] at hr
      unfold δ at *
      linarith
    · have hi := (Complex.abs_im_le_norm (t-q)).trans_lt ht
      rw [Complex.sub_im] at hi
      linarith [abs_sub_abs_le_abs_sub t.im q.im]
  have h := normal_series (f := f) Metric.isOpen_ball
    (fun n t _ => (hd n t).differentiableAt.differentiableWithinAt)
    (summable_envelope _ _ hδ) hle
  have hz' := (h.1 q (Metric.mem_ball_self hδ)).differentiableAt.hasDerivAt
  have he := (h.2 q (Metric.mem_ball_self hδ)).tsum_eq
  simp_rw [fun n => (hd n q).deriv] at he
  rw [← he] at hz'
  exact hz'

/-! ## Continuation from above at each nonpositive integer -/

def upper (z : ℂ) := 0 < z.im

lemma upper_open : IsOpen {z | upper z} := isOpen_lt continuous_const Complex.continuous_im

lemma upper.ne {u : ℂ} (hu : upper u) : u ≠ 0 := by
  rintro rfl
  exact lt_irrefl _ hu

lemma upper.slit {u : ℂ} (hu : upper u) : u ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (.inr (ne_of_gt hu))

lemma upper.affine {u : ℂ} (hu : upper u) {r : ℝ} (hr : 0 < r) (b : ℝ) :
    upper ((r:ℂ)*u + b) := by
  simpa [upper] using mul_pos hr hu

lemma upper.minus {u : ℂ} (hu : upper u) (n : ℕ) (a : ℝ) : u - n ∈ domain a :=
  Or.inr (by simpa using (show 0 < u.im from hu))

/-- Continuation of the principal logarithm from above the cut, at
every nonzero real argument. -/
lemma regular_log {r b : ℝ} (hr : 0 < r) (hb : b ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ u : ℂ, upper u →
      Complex.log (r * u + b) = g u := by
  have ha : AnalyticAt ℂ (fun u : ℂ => (r:ℂ)*u+b) 0 :=
    (analyticAt_const.mul analyticAt_id).add analyticAt_const
  rcases hb.lt_or_gt with h | h
  · use fun u : ℂ => Complex.log (-(r * u + b)) + Real.pi * Complex.I
    refine ⟨(ha.neg.clog ?_).add analyticAt_const, fun u hu => ?_⟩
    · exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [h]))
    · have hp := Complex.arg_neg_eq_arg_sub_pi_of_im_pos (hu.affine hr b)
      apply Complex.ext
      · rw [Complex.add_re, Complex.log_re, Complex.log_re, norm_neg]; simp
      · rw [Complex.add_im, Complex.log_im, Complex.log_im, hp]; simp
  · exact ⟨_,ha.clog (Complex.mem_slitPlane_iff.mpr (.inl (by simp [h]))),fun _ _ => rfl⟩

def branch (A B t u : ℂ) : ℂ := (A * Complex.log u + B) * u ^ t

lemma regular_branch (A B t : ℂ) {r b : ℝ} (hr : 0 < r) (hb : b ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ u : ℂ, upper u →
      branch A B t (r * u + b) = g u := by
  obtain ⟨l,hl,h⟩ := regular_log hr hb
  refine ⟨fun u => (A*l u+B)*Complex.exp (l u*t),
    ((analyticAt_const.mul hl).add analyticAt_const).mul (hl.mul analyticAt_const).cexp, ?_⟩
  intro u hu
  rw [branch, Complex.cpow_def_of_ne_zero (hu.affine hr b).ne, h u hu]

lemma shifted_expansion {A B t : ℂ} {F : ℂ → ℂ}
    (han : AnalyticOnNhd ℂ F (domain 0))
    (hsh : ∀ z ∈ domain 0, F z = F (z+1) + branch A B t z)
    {r : ℝ} (hr : 0 < r) (b : ℝ) :
    ∃ (g : ℂ → ℂ) (c : ℂ), AnalyticAt ℂ g 0 ∧
      (∀ n : ℕ, b + n = 0 → c = 1) ∧
      ∀ u : ℂ, upper u → F (r * u + b) = g u + c * branch A B t (r * u) := by
  have hf (x : ℝ) (hx : 0 < x) :
      AnalyticAt ℂ (fun u : ℂ => F (r*u+x)) 0 := by
    refine AnalyticAt.comp (f := fun u : ℂ => (r:ℂ)*u+x) (g := F) ?_
      ((analyticAt_const.mul analyticAt_id).add analyticAt_const)
    exact han _ (Or.inl (by simp [hx]))
  obtain ⟨N,hN⟩ := exists_nat_gt (-b)
  induction N generalizing b with
  | zero =>
    have hb : 0 < b := by simpa using hN
    exact ⟨_,0,hf b hb, fun n hn => by linarith [Nat.cast_nonneg (α := ℝ) n],
      fun _ _ => by simp⟩
  | succ N ih =>
    by_cases hb : b = 0
    · subst b
      refine ⟨_,1,hf 1 one_pos, fun _ _ => rfl, fun u hu => ?_⟩
      rw [hsh _ (Or.inr (hu.affine hr 0))]
      simp
    obtain ⟨g,c,hg,hc,he⟩ := ih (b+1) (by push_cast at hN; linarith)
    obtain ⟨l,hl,he'⟩ := regular_branch A B t hr hb
    refine ⟨fun u => g u + l u, c, hg.add hl, ?_, ?_⟩
    · rintro (_ | n) hn
      · exact (hb (by simpa using hn)).elim
      · exact hc n (by push_cast at hn; linarith)
    · intro u hu
      push_cast at he
      rw [hsh _ (Or.inr (hu.affine hr b)), he' u hu,
        add_assoc, he u hu]
      ring

def Expansion (n : ℕ) (f : ℂ → ℂ) (A B t : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
    ∀ᶠ u in 𝓝 (0 : ℂ), upper u → f (u - n) = g u + branch A B t u

lemma H_expand {q : ℂ} (hq : 1 < q.re) (n : ℕ) :
    Expansion n (H q) (-1) 0 (-q) := by
  obtain ⟨g,c,hg,hc,he⟩ := shifted_expansion (A := -1) (B := 0) (t := -q)
    (H_shift hq).1 (fun z hz => by
      simpa [branch,limitTerm] using (H_shift hq).2 z hz) (r := 1) one_pos (-(n:ℝ))
  rw [hc n (by simp)] at he
  exact ⟨g,hg,Eventually.of_forall fun u hu => by simpa [sub_eq_add_neg] using he u hu⟩

/-! ## Singular parts of all derivatives in the second argument -/

lemma branch_deriv (A B t : ℂ) {u : ℂ} (hu : upper u) :
    HasDerivAt (branch A B t) (branch (A*t) (A+B*t) (t-1) u) u := by
  have h := (((Complex.hasDerivAt_log hu.slit).const_mul A).add_const B).mul
    ((hasDerivAt_id' u).cpow_const (c := t) hu.slit)
  convert! h using 1
  simp only [branch, Complex.cpow_sub _ _ hu.ne, Complex.cpow_one, div_eq_mul_inv]
  ring

lemma Expansion.diff {f : ℂ → ℂ} {n : ℕ} {A B t : ℂ}
    (he : Expansion n f A B t) :
    Expansion n (deriv f) (A*t) (A+B*t) (t-1) := by
  obtain ⟨g,hg,h⟩ := he
  refine ⟨deriv g,hg.deriv,?_⟩
  filter_upwards [hg.eventually_analyticAt,h.eventually_nhds] with u hu he
  intro hpos
  have hder := (hu.differentiableAt.hasDerivAt.add (branch_deriv A B t hpos))
  have hf : (fun w : ℂ => f (w-n)) =ᶠ[𝓝 u] (g + branch A B t) := by
    filter_upwards [he, upper_open.mem_nhds hpos] with w hw hw' using hw hw'
  rw [← hder.deriv, ← hf.deriv_eq, deriv_comp_sub_const]

def lead (q : ℂ) : ℕ → ℂ
  | 0 => -1
  | j+1 => lead q j * (-q-j)

lemma lead_ne {q : ℂ} (hq : 1 < q.re) (j : ℕ) : lead q j ≠ 0 := by
  induction j with
  | zero => simp [lead]
  | succ j ih =>
    refine mul_ne_zero ih ?_
    intro h
    have e := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.neg_re, Complex.natCast_re, Complex.zero_re] at e
    linarith [Nat.cast_nonneg (α := ℝ) j]

lemma jet_expand {q : ℂ} (hq : 1 < q.re) (j n : ℕ) :
    ∃ b, Expansion n (iteratedDeriv j (H q)) (lead q j) b (-q-j) := by
  induction j with
  | zero => exact ⟨0,by simpa [lead] using H_expand hq n⟩
  | succ j ih =>
    obtain ⟨b,hb⟩ := ih
    rw [iteratedDeriv_succ, lead, Nat.cast_succ, ← sub_sub]
    exact ⟨_,hb.diff⟩

lemma jet_analytic {q : ℂ} (hq : 1 < q.re) (j : ℕ) :
    AnalyticOnNhd ℂ (iteratedDeriv j (H q)) (domain 0) := by
  induction j with
  | zero => simpa using (H_shift hq).1
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv

/-! ## The ordinary zeta functions contribute only powers -/

/-- A generator for the coefficient ring. Near each puncture it has
an analytic part and just a power, with no logarithmic factor. -/
def Atomic (a : ℝ) (f : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ f (domain a) ∧ ∀ n : ℕ, ∃ B t : ℂ, Expansion n f 0 B t

lemma Atomic.diff {f : ℂ → ℂ} {a : ℝ} (hf : Atomic a f) : Atomic a (deriv f) := by
  refine ⟨hf.1.deriv,fun n => ?_⟩
  obtain ⟨B,t,h⟩ := hf.2 n
  exact ⟨B*t,t-1,by simpa using h.diff⟩

lemma atomic_entire {f : ℂ → ℂ} {a : ℝ} (hf : ∀ z, AnalyticAt ℂ f z) : Atomic a f := by
  refine ⟨fun z _ => hf z,fun n => ⟨0,0,fun u => f (u-n),?_,?_⟩⟩
  · exact (hf _).comp (analyticAt_id.sub analyticAt_const)
  · exact Eventually.of_forall fun _ _ => by simp [branch]

lemma atomic_zeta {F : ℂ → ℂ} {a r b : ℝ} {t : ℂ} (hr : 0 < r)
    (hb : 0 ≤ r*a+b) (hF : ShiftLaw t F) :
    Atomic a (fun z => F (r*z+b)) := by
  constructor
  · intro z hz
    have hm : (r:ℂ)*z+b ∈ domain 0 := by
      rcases hz with h | h
      · left
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        exact lt_of_le_of_lt hb (add_lt_add_left (mul_lt_mul_of_pos_left h hr) _)
      · exact Or.inr (upper.affine h hr b)
    exact (hF.1 _ hm).comp (f := fun z : ℂ => (r:ℂ)*z+b)
      ((analyticAt_const.mul analyticAt_id).add analyticAt_const)
  · intro n
    obtain ⟨g,c,hg,_,he⟩ := shifted_expansion (A := 0) (B := 1) (t := -t)
      hF.1 (fun z hz => by simpa [branch] using hF.2 z hz) hr (b-r*n)
    refine ⟨c * Complex.exp (Real.log r * (-t)), -t, g,hg,Eventually.of_forall fun u hu => ?_⟩
    have he' := he u hu
    simp only [branch, zero_mul, zero_add, one_mul, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_natCast] at he' ⊢
    rw [show (r:ℂ)*(u-n)+b = r*u+(b-r*(n:ℂ)) by ring, he',
        Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hu.ne),
        Complex.log_ofReal_mul hr hu.ne, add_mul, Complex.exp_add,
        Complex.cpow_def_of_ne_zero hu.ne, mul_assoc]

/-! ## Local logarithmic coordinate and the linear winding coefficient -/

section

open Polynomial

def turn : ℂ := 2 * Real.pi * Complex.I

lemma turn_ne : turn ≠ 0 := by
  unfold turn
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

lemma turn_exp (w : ℂ) (k : ℕ) : Complex.exp (w+k*turn) = Complex.exp w := by
  rw [Complex.exp_add,Complex.exp_nat_mul,turn,Complex.exp_two_pi_mul_I,one_pow,mul_one]

lemma turn_re (w : ℂ) (k : ℕ) : (w+k*turn).re = w.re := by simp [turn]

def StripPt (R : ℝ) (w : ℂ) := w.re < R ∧ 0 < w.im ∧ w.im < Real.pi

lemma StripPt.log_exp {R : ℝ} {w : ℂ} (h : StripPt R w) :
    Complex.log (Complex.exp w) = w :=
  Complex.log_exp (lt_trans (neg_lt_zero.mpr Real.pi_pos) h.2.1) h.2.2.le

lemma StripPt.upper_exp {R : ℝ} {w : ℂ} (h : StripPt R w) : upper (Complex.exp w) := by
  unfold upper
  rw [Complex.exp_im]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h.2.1 h.2.2)

/-- The polynomial records logarithmic dependence on the winding number.
Powers alone contribute exponentials to the coefficients. -/
def Winding (n : ℕ) (f d : ℂ → ℂ) : Prop :=
  ∃ (R : ℝ) (L : ℂ → ℂ), AnalyticOnNhd ℂ L {w | w.re < R} ∧
    ∀ w, StripPt R w → ∃ F : ℕ → ℂ[X], Wave F ∧
      (∀ k : ℕ, L (w+k*turn) = (F k).eval (k : ℂ)) ∧
      (F 0).coeff 0 = f (Complex.exp w - n) ∧ (F 0).coeff 1 = d (Complex.exp w - n)

lemma Expansion.winding {A B t : ℂ} {f : ℂ → ℂ} {n : ℕ} (he : Expansion n f A B t) :
    Winding n f (fun z => A * turn * (z+n)^t) := by
  obtain ⟨g,hg,h⟩ := he
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp (hg.eventually_analyticAt.and h)
  have hs (w : ℂ) (hw : w.re < Real.log ε) := hball (y := Complex.exp w)
    (by rw [dist_zero_right,Complex.norm_exp];exact (Real.lt_log_iff_exp_lt hε).mp hw)
  refine ⟨Real.log ε,fun w => g (Complex.exp w) + (A*w+B) * Complex.exp (w*t), ?_, ?_⟩
  · intro w hw
    exact ((hs w hw).1.comp analyticAt_id.cexp).add
      (((analyticAt_const.mul analyticAt_id).add analyticAt_const).mul
        (analyticAt_id.mul analyticAt_const).cexp)
  · intro w hw
    let P := (C (A*w+B) + C (A*turn) * X) * C (Complex.exp (w*t))
    refine ⟨_,(Wave.const (C (g (Complex.exp w)))).add
      (Wave.term (Complex.exp (turn*t)) (Complex.exp_ne_zero _) P), ?_, ?_, ?_⟩
    · intro k
      simp only [P, turn_exp, eval_add, eval_C, eval_smul, eval_mul, eval_X, smul_eq_mul]
      rw [show (w + k*turn)*t = w*t + k*(turn*t) by ring, Complex.exp_add,
          Complex.exp_nat_mul]
      ring
    · simp only [P,pow_zero,one_smul,coeff_add,coeff_C_zero,coeff_mul_C,coeff_C_mul_X]
      rw [(hs w hw.1).2 hw.upper_exp,branch,hw.log_exp,
        Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), hw.log_exp]
      simp
    · simp only [P,pow_zero,one_smul,coeff_add,coeff_mul_C,coeff_C_mul_X,sub_add_cancel]
      rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), hw.log_exp]
      simp

end

section

open Polynomial

variable {n : ℕ} {f d g e : ℂ → ℂ}

lemma Winding.add (hf : Winding n f d) (hg : Winding n g e) :
    Winding n (f+g) (d+e) := by
  obtain ⟨R,L,hL,h⟩ := hf
  obtain ⟨S,M,hM,k⟩ := hg
  refine ⟨min R S,L+M,fun w hw => (hL w (lt_of_lt_of_le (show w.re < min R S from hw) (min_le_left R S))).add
    (hM w (lt_of_lt_of_le (show w.re < min R S from hw) (min_le_right R S))),fun w hw => ?_⟩
  obtain ⟨P,hP,hp,p0,p1⟩ := h w ⟨(lt_min_iff.mp hw.1).1,hw.2⟩
  obtain ⟨Q,hQ,hq,q0,q1⟩ := k w ⟨(lt_min_iff.mp hw.1).2,hw.2⟩
  exact ⟨_,hP.add hQ,fun j => by simp [hp,hq],by simp [p0,q0],by simp [p1,q1]⟩

lemma Winding.mul (hf : Winding n f d) (hg : Winding n g e) :
    Winding n (f*g) (d*g+f*e) := by
  obtain ⟨R,L,hL,h⟩ := hf
  obtain ⟨S,M,hM,k⟩ := hg
  refine ⟨min R S,L*M,fun w hw => (hL w (lt_of_lt_of_le (show w.re < min R S from hw) (min_le_left R S))).mul
    (hM w (lt_of_lt_of_le (show w.re < min R S from hw) (min_le_right R S))),fun w hw => ?_⟩
  obtain ⟨P,hP,hp,p0,p1⟩ := h w ⟨(lt_min_iff.mp hw.1).1,hw.2⟩
  obtain ⟨Q,hQ,hq,q0,q1⟩ := k w ⟨(lt_min_iff.mp hw.1).2,hw.2⟩
  refine ⟨_,hP.mul hQ,fun j => by simp [hp,hq],?_,?_⟩
  · simp only [coeff_zero_eq_eval_zero] at *
    rw [eval_mul,p0,q0]; rfl
  · rw [prod_one,p1,p0,q0,q1]; rfl

lemma Atomic.winding {a : ℝ} (hf : Atomic a f) (n : ℕ) : Winding n f 0 := by
  obtain ⟨B,t,he⟩ := hf.2 n
  simpa only [zero_mul,Pi.zero_def] using he.winding

lemma Winding.congr (hf : Winding n f d) (h : d = e) : Winding n f e := h ▸ hf

end

/-! ## Extract the linear coefficient from an identity -/

lemma strip_open (R : ℝ) : IsOpen {w | StripPt R w} :=
  (isOpen_lt Complex.continuous_re continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const))

lemma Winding.vanish {f d : ℂ → ℂ} {a : ℝ} {n : ℕ} (hf : Winding n f d)
    (h0 : EqOn f 0 (domain a)) (hd : AnalyticOnNhd ℂ d (domain a)) :
    EqOn d 0 (domain a) := by
  obtain ⟨R,L,hL,h⟩ := hf
  let v : ℂ := (R-1:ℝ) + Complex.I
  have hv : StripPt R v := by
    simp only [StripPt,v,Complex.add_re,Complex.ofReal_re,Complex.I_re,add_zero,
      Complex.add_im,Complex.ofReal_im,Complex.I_im,zero_add]
    exact ⟨sub_one_lt _,one_pos,by linarith [Real.pi_gt_three]⟩
  have hL0 : EqOn L 0 {w | w.re < R} := by
    refine hL.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_halfSpace_re_lt R).isPreconnected (z₀ := v) hv.1 ?_
    filter_upwards [(strip_open R).mem_nhds hv] with w hw
    obtain ⟨F,_,hF,hf,_⟩ := h w hw
    rw [Polynomial.coeff_zero_eq_eval_zero] at hf
    simpa [hf,h0 (StripPt.upper_exp hw |>.minus n a)] using hF 0
  have hder (w : ℂ) (hw : StripPt R w) : d (Complex.exp w - n) = 0 := by
    obtain ⟨F,hf,hF,_,he⟩ := h w hw
    have hh := hf.diagonal (fun k => (hF k).symm.trans
      (hL0 (show (w+k*turn).re < R by rw [turn_re]; exact hw.1)))
    rw [← he,hh,Polynomial.coeff_zero]
  let z := Complex.exp v - n
  have hz : z ∈ domain a := hv.upper_exp.minus n a
  refine hd.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (connected_dom a) hz ?_
  have hp : ContinuousAt (fun x : ℂ => Complex.log (x+n)) z :=
    (continuousAt_id.add_const _).clog (by simpa [z] using hv.upper_exp.slit)
  have hlog : Complex.log (z+n) = v := by rw [show z+n = Complex.exp v by simp [z],hv.log_exp]
  have hne : z+n ≠ 0 := by simp [z]
  have hh := hp.eventually ((strip_open R).eventually_mem
    (show StripPt R (Complex.log (z+n)) by rw [hlog]; exact hv))
  filter_upwards [hh,(continuousAt_id.add_const (n:ℂ)).eventually_ne hne] with w hw hw'
  change w+n ≠ 0 at hw'
  simpa [Complex.exp_log hw'] using hder _ hw

/-! ## The differential ring of coefficient germs -/

abbrev E (p : ℂ) := Germ (𝓝 p) ℂ

def localize (p : ℂ) : (ℂ → ℂ) →+* E p := Germ.coeRingHom _

lemma local_eq {p : ℂ} {f g : ℂ → ℂ} : localize p f = localize p g ↔ f =ᶠ[𝓝 p] g :=
  Germ.coe_eq

lemma local_zero {p : ℂ} {f : ℂ → ℂ} : localize p f = 0 ↔ ∀ᶠ z in 𝓝 p, f z = 0 :=
  Germ.coe_eq

lemma D_add {p : ℂ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) :
    localize p (deriv (f + g)) = localize p (deriv f) + localize p (deriv g) := by
  rw [← map_add,local_eq]
  filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt] with z h k
  exact deriv_add h.differentiableAt k.differentiableAt

lemma D_mul {p : ℂ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) :
    localize p (deriv (f * g)) =
      localize p (deriv f) * localize p g + localize p f * localize p (deriv g) := by
  rw [← map_mul,← map_mul,← map_add,local_eq]
  filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt] with z h k
  exact deriv_mul h.differentiableAt k.differentiableAt

def ground (a : ℝ) (p : ℂ) : Subring (E p) :=
  Subring.closure {u | ∃ f, Atomic a f ∧ localize p f = u}

lemma Atomic.mem {a : ℝ} {f : ℂ → ℂ} (hf : Atomic a f) (p : ℂ) :
    localize p f ∈ ground a p :=
  Subring.subset_closure ⟨f,hf,rfl⟩

def Represents (a : ℝ) (p : ℂ) (u : E p) : Prop :=
  ∃ f, localize p f = u ∧ AnalyticOnNhd ℂ f (domain a) ∧
    localize p (deriv f) ∈ ground a p ∧ ∀ n, Winding n f 0

lemma Atomic.rep {a : ℝ} {f : ℂ → ℂ} (hf : Atomic a f) (p : ℂ) :
    Represents a p (localize p f) :=
  ⟨f,rfl,hf.1,hf.diff.mem p, hf.winding⟩

lemma rep_const (a : ℝ) (p c : ℂ) : Represents a p (localize p fun _ => c) :=
  (atomic_entire (fun _ => analyticAt_const)).rep p

lemma Represents.mul {a : ℝ} {p : ℂ} (hp : p ∈ domain a)
    {x y : E p} (hx : x ∈ ground a p) (hy : y ∈ ground a p)
    (h : Represents a p x) (k : Represents a p y) : Represents a p (x*y) := by
  obtain ⟨f,rfl,hf,df,wf⟩ := h
  obtain ⟨g,rfl,hg,dg,wg⟩ := k
  refine ⟨f*g,map_mul ..,hf.mul hg,?_,fun n => ?_⟩
  · rw [D_mul (hf p hp) (hg p hp)]
    exact (ground a p).add_mem ((ground a p).mul_mem df hy) ((ground a p).mul_mem hx dg)
  · simpa using (wf n).mul (wg n)

lemma represent {a : ℝ} {p : ℂ} (hp : p ∈ domain a)
    {x : E p} (hx : x ∈ ground a p) : Represents a p x := by
  induction hx using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨f,hf,rfl⟩ := hx
    exact hf.rep p
  | zero => exact rep_const a p 0
  | one => exact rep_const a p 1
  | add _ _ _ _ h k =>
    obtain ⟨f,rfl,hf,df,wf⟩ := h
    obtain ⟨g,rfl,hg,dg,wg⟩ := k
    refine ⟨f+g,map_add ..,hf.add hg,?_,fun n => ?_⟩
    · rw [D_add (hf p hp) (hg p hp)]
      exact (ground a p).add_mem df dg
    · simpa using (wf n).add (wg n)
  | neg x hx h =>
    have h1 : Represents a p (-1) := rep_const a p (-1)
    simpa using h1.mul hp ((ground a p).neg_mem (ground a p).one_mem) hx h
  | mul x y hx hy h k => exact h.mul hp hx hy k

lemma ground_domain {a : ℝ} {p : ℂ} (hp : p ∈ domain a) : IsDomain (ground a p) := by
  refine (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr ⟨⟨?_⟩,inferInstance⟩
  intro x y hxy
  obtain ⟨f,hf,af,_⟩ := represent hp x.property
  obtain ⟨g,hg,ag,_⟩ := represent hp y.property
  have h : localize p (f*g) = 0 := by
    rw [map_mul,hf,hg]
    exact congrArg Subtype.val hxy
  rcases (af p hp).eventually_eq_zero_or_eventually_ne_zero with h0|hne
  · exact .inl (Subtype.ext (hf.symm.trans (local_zero.mpr h0)))
  rcases (ag p hp).eventually_eq_zero_or_eventually_ne_zero with h0|hne'
  · exact .inr (Subtype.ext (hg.symm.trans (local_zero.mpr h0)))
  obtain ⟨z,⟨hz,hz'⟩,he⟩ := ((hne.and hne').and
    ((local_zero.mp h).filter_mono nhdsWithin_le_nhds)).exists
  exact (mul_ne_zero hz hz' he).elim

/-! ## Simultaneous evaluation of a polynomial and its gradient -/

section

open MvPolynomial

variable {ι : Type} [Fintype ι] {a : ℝ} {p q : ℂ}

def jet (p q : ℂ) (j : ℕ) := localize p (iteratedDeriv j (H q))

def velocity (q : ℂ) (j : ι → ℕ) (n : ℕ) (g : ι → ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ i, g i z * (lead q (j i) * turn * (z+n)^(-q-(j i : ℂ)))

lemma velocity_analytic (ha : 0 ≤ a) (j : ι → ℕ) (n : ℕ)
    {g : ι → ℂ → ℂ} (hg : ∀ i, AnalyticOnNhd ℂ (g i) (domain a)) :
    AnalyticOnNhd ℂ (velocity q j n g) (domain a) := by
  apply Finset.analyticOnNhd_fun_sum
  intro i _ z hz
  exact (hg i z hz).mul (analyticAt_const.mul
    ((analyticAt_id.add analyticAt_const).cpow analyticAt_const
      (dom_slit (dom_add (dom_zero ha hz) n))))

def Evaluation (q : ℂ) (j : ι → ℕ) (P : MvPolynomial ι (ground a p)) : Prop :=
  ∃ (f : ℂ → ℂ) (g : ι → ℂ → ℂ),
    AnalyticOnNhd ℂ f (domain a) ∧
    (∀ i, AnalyticOnNhd ℂ (g i) (domain a)) ∧
    localize p f = aeval (jet p q ∘ j) P ∧
    (∀ i, localize p (g i) = aeval (jet p q ∘ j) (pderiv i P)) ∧
    ∀ n, Winding n f (velocity q j n g)

lemma track_C (hp : p ∈ domain a) (j : ι → ℕ) (c : ground a p) :
    Evaluation q j (C c) := by
  obtain ⟨f,hf,af,_,wf⟩ := represent hp c.property
  refine ⟨f,fun _ => 0,af,fun _ => analyticOnNhd_const,?_,?_,?_⟩
  · rw [aeval_C]; exact hf
  · intro i; simp
  · intro n; apply (wf n).congr; ext; simp [velocity]

lemma track_X (ha : 0 ≤ a) (hq : 1 < q.re) (j : ι → ℕ) (i : ι) :
    Evaluation q j (X i : MvPolynomial ι (ground a p)) := by
  classical
  refine ⟨iteratedDeriv (j i) (H q),fun k _ => if i = k then 1 else 0,
    (jet_analytic hq _).mono (fun _ => dom_zero ha),fun _ => analyticOnNhd_const,
    by rw [aeval_X]; rfl,?_,?_⟩
  · intro k
    by_cases h : i = k
    · subst i; simp; rfl
    · simp [pderiv_X_of_ne h, h]; rfl
  · intro n
    obtain ⟨b,hb⟩ := jet_expand hq (j i) n
    apply hb.winding.congr
    ext z
    simp [velocity]

end

section

open MvPolynomial

variable {ι : Type} [Fintype ι] {a : ℝ} {p q : ℂ} {j : ι → ℕ}
  {P Q : MvPolynomial ι (ground a p)}

lemma Evaluation.add (h : Evaluation q j P) (k : Evaluation q j Q) :
    Evaluation q j (P+Q) := by
  obtain ⟨f,g,af,ag,ef,eg,wf⟩ := h
  obtain ⟨r,s,ar,as',er,es,wr⟩ := k
  refine ⟨f+r,fun i => g i+s i,af.add ar,fun i => (ag i).add (as' i),
    by rw [map_add,ef,er,map_add],fun i => ?_,fun n => ?_⟩
  · simp only [map_add,eg,es]
  · apply ((wf n).add (wr n)).congr
    ext1 z
    simp only [velocity,Pi.add_apply,add_mul,Finset.sum_add_distrib]

lemma Evaluation.mul (h : Evaluation q j P) (k : Evaluation q j Q) :
    Evaluation q j (P*Q) := by
  obtain ⟨f,g,af,ag,ef,eg,wf⟩ := h
  obtain ⟨r,s,ar,as',er,es,wr⟩ := k
  refine ⟨f*r,fun i => g i*r+f*s i,af.mul ar,fun i => ((ag i).mul ar).add (af.mul (as' i)),
    by rw [map_mul,ef,er,map_mul],fun i => ?_,fun n => ?_⟩
  · simp only [map_add,map_mul,eg,es,ef,er,pderiv_mul]
  · apply ((wf n).mul (wr n)).congr
    ext1 z
    simp only [velocity,Pi.add_apply,Pi.mul_apply,Finset.sum_mul,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring

lemma track (ha : 0 ≤ a) (hp : p ∈ domain a) (hq : 1 < q.re)
    (P : MvPolynomial ι (ground a p)) : Evaluation q j P := by
  induction P using MvPolynomial.induction_on with
  | C c => exact track_C hp j c
  | add _ _ h k => exact h.add k
  | mul_X _ i h => exact h.mul (track_X ha hq j i)

end

/-! ## Separate the partials by varying the puncture -/

section

open Polynomial

variable {ι : Type} [Fintype ι] {a : ℝ} {p q : ℂ} {j : ι → ℕ}

/-- The infinitely many punctures separate the partial derivatives.
At a fixed regular point this reduces to a univariate polynomial. -/
lemma velocity_zero (hq : 1 < q.re) (hj : Injective j) {g : ι → ℂ → ℂ}
    {z : ℂ} (hz : z ∈ domain 0) (hv : ∀ n : ℕ, velocity q j n g z = 0) (i : ι) :
    g i z = 0 := by
  classical
  let P : ℂ[X] := ∑ k, C (g k z * (lead q (j k) * turn)) * X ^ j k
  have hi : Injective (fun n : ℕ => (z+n)⁻¹) := by
    intro n m h
    exact Nat.cast_injective (R := ℂ) (add_left_cancel (inv_injective h))
  have hP : P = 0 := by
    apply eq_zero_of_infinite_isRoot
    refine (Set.infinite_range_of_injective hi).mono ?_
    rintro _ ⟨n,rfl⟩
    have hn := Complex.slitPlane_ne_zero (dom_slit (dom_add hz n))
    have hne : (z+n)^(-q) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hn)
    change P.eval (z+n)⁻¹ = 0
    apply (mul_eq_zero.mp (show P.eval (z+n)⁻¹ * (z+n)^(-q) = 0 from ?_)).resolve_right hne
    rw [← hv n]
    unfold velocity P
    rw [eval_finsetSum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval_mul,eval_C,eval_pow,eval_X,Complex.cpow_sub _ _ hn,Complex.cpow_natCast,
      inv_pow,div_eq_mul_inv]
    ring
  have he : P.coeff (j i) = g i z * (lead q (j i)*turn) := by
    unfold P
    rw [finsetSum_coeff,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [coeff_C_mul_X_pow, if_pos rfl]
    · intro k _ hk
      rw [coeff_C_mul_X_pow, if_neg (fun h => hk (hj h.symm))]
  rw [hP,coeff_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_right (mul_ne_zero (lead_ne hq _) turn_ne)

end

section

open MvPolynomial

lemma gradient_zero {ι : Type} [Fintype ι] {a : ℝ} {p q : ℂ} {j : ι → ℕ}
    (ha : 0 ≤ a) (hp : p ∈ domain a) (hq : 1 < q.re) (hj : Injective j)
    {P : MvPolynomial ι (ground a p)} (hP : aeval (jet p q ∘ j) P = 0) (i : ι) :
    aeval (jet p q ∘ j) (pderiv i P) = 0 := by
  obtain ⟨f,g,hf,hg,ef,eg,w⟩ := track (j := j) ha hp hq P
  have h0 : EqOn f 0 (domain a) :=
    hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (connected_dom a) hp
      (local_zero.mp (ef.trans hP))
  have hv (n : ℕ) := (w n).vanish h0 (velocity_analytic ha j n hg)
  rw [← eg,local_zero]
  filter_upwards [(open_dom a).mem_nhds hp] with z hz
  exact velocity_zero hq hj (dom_zero ha hz) (fun n => hv n hz) i

end

/-! ## Algebraic independence of the whole sequence of derivatives -/

section

open MvPolynomial

/-- A relation ideal stable under all partials over a characteristic-zero
domain cannot be nonzero if it contains no nonzero constants. -/
lemma no_relation {ι R A : Type} [CommRing R] [IsDomain R] [CharZero R]
    [CommRing A] [Algebra R A] {x : ι → A} (hin : Injective (algebraMap R A))
    (h : ∀ P : MvPolynomial ι R, aeval x P = 0 → ∀ i, aeval x (pderiv i P) = 0)
    (N : ℕ) (P : MvPolynomial ι R) (hz : aeval x P = 0)
    (hb : ∀ d, N ≤ Finsupp.degree d → coeff d P = 0) : P = 0 := by
  classical
  induction N generalizing P with
  | zero =>
    ext d
    rw [hb d (Nat.zero_le _),coeff_zero]
  | succ N ih =>
    have hc (i : ι) : pderiv i P = 0 := by
      refine ih _ (h P hz i) fun d hd => ?_
      rw [coeff_pderiv,hb _ (by rw [map_add,Finsupp.degree_single]; omega),zero_mul]
    have he : P = C (coeff 0 P) := by
      ext d
      by_cases hd : d = 0
      · subst d; simp
      rw [coeff_C,if_neg (Ne.symm hd)]
      obtain ⟨i,hi⟩ := Finsupp.ne_iff.mp hd
      have hle : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
      have hh := coeff_pderiv (i := i) P (d - Finsupp.single i 1)
      rw [hc,coeff_zero,tsub_add_cancel_of_le hle] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_right (by rw [← Nat.cast_succ]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
    rw [he,aeval_C] at hz
    have h0 := hin (hz.trans (map_zero (algebraMap R A)).symm)
    rw [he,h0,map_zero]

end

lemma jet_independent {q p : ℂ} {a : ℝ} (hq : 1 < q.re) (ha : 0 ≤ a) (hp : p ∈ domain a) :
    AlgebraicIndependent (ground a p) (jet p q) := by
  have := ground_domain hp
  have hC : CharZero (E p) :=
    charZero_of_injective_ringHom (f := (localize p).comp (Pi.constRingHom ℂ ℂ))
      (fun _ _ he => (local_eq.mp he).eq_of_nhds)
  have := (ground a p).subtype.charZero
  apply algebraicIndependent_of_finite_type
  intro t ht
  let := ht.fintype
  change AlgebraicIndependent (ground a p) (jet p q ∘ ((↑) : t → ℕ))
  rw [algebraicIndependent_iff]
  intro P hP
  refine no_relation (R := ground a p) (A := E p) Subtype.val_injective
    (fun _ h i => gradient_zero ha hp hq Subtype.val_injective h i)
    (P.totalDegree + 1) P hP ?_
  intro d hd
  apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
  rw [Finsupp.degree_apply] at hd
  exact hd

/-! ## A finite system cannot contain all those derivatives -/

section

variable {a : ℝ} {p : ℂ} {d : ℕ} {y : Fin d → ℂ → ℂ}

def systemAlg (a : ℝ) (p : ℂ) {d : ℕ} (y : Fin d → ℂ → ℂ) :=
  Algebra.adjoin (ground a p) (Set.range (fun i => localize p (y i)))

lemma base_mem {x : E p} (hx : x ∈ ground a p) : x ∈ systemAlg a p y :=
  (systemAlg a p y).algebraMap_mem (⟨x,hx⟩ : ground a p)

lemma Expr.mem {g : ℂ → ℂ} (h : Expr a y g) (p : ℂ) :
    localize p g ∈ systemAlg a p y := by
  induction h with
  | const c =>
    exact base_mem ((atomic_entire (fun _ => analyticAt_const)).mem p)
  | arg =>
    exact base_mem ((atomic_entire (fun _ => analyticAt_id)).mem p)
  | aux i => exact Algebra.subset_adjoin (Set.mem_range_self i)
  | zeta t F r b hr hb hF => exact base_mem ((atomic_zeta hr hb hF).mem p)
  | add _ _ h k => exact (systemAlg a p y).add_mem h k
  | mul _ _ h k => exact (systemAlg a p y).mul_mem h k

lemma system_diff (hp : p ∈ domain a)
    (hy : ∀ i, AnalyticAt ℂ (y i) p)
    (hdy : ∀ i, ∃ g, Expr a y g ∧ deriv (y i) =ᶠ[𝓝 p] g)
    {x : E p} (hx : x ∈ systemAlg a p y) :
    ∃ f, localize p f = x ∧ AnalyticAt ℂ f p ∧ localize p (deriv f) ∈ systemAlg a p y := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨g,hg,h⟩ := hdy i
    exact ⟨_,rfl,hy i,by rw [local_eq.mpr h]; exact hg.mem p⟩
  | algebraMap c =>
    obtain ⟨f,hf,af,df,_⟩ := represent hp c.property
    exact ⟨f,hf,af p hp,base_mem df⟩
  | add x z _ _ h k =>
    obtain ⟨f,rfl,hf,df⟩ := h
    obtain ⟨g,rfl,hg,dg⟩ := k
    exact ⟨f+g,map_add ..,hf.add hg,by rw [D_add hf hg];exact (systemAlg a p y).add_mem df dg⟩
  | mul x z hx hz h k =>
    obtain ⟨f,rfl,hf,df⟩ := h
    obtain ⟨g,rfl,hg,dg⟩ := k
    refine ⟨f*g,map_mul ..,hf.mul hg,?_⟩
    rw [D_mul hf hg]
    exact (systemAlg a p y).add_mem ((systemAlg a p y).mul_mem df hz)
      ((systemAlg a p y).mul_mem hx dg)

end

lemma impossible {q p : ℂ} {a : ℝ} (hq : 1 < q.re) (ha : 0 ≤ a) (hp : p ∈ domain a) :
    ¬ Expressible a p (fun z => deriv (fun t => Z t z) q) := by
  rintro ⟨d,y,hy,hdy,g,hg,he⟩
  have h0 : localize p (H q) ∈ systemAlg a p y := by
    have hh : H q =ᶠ[𝓝 p] g := by
      filter_upwards [he,(open_dom a).mem_nhds hp] with z hz hz'
      exact (Z_deriv hq (dom_zero ha hz')).deriv.symm.trans hz
    rw [local_eq.mpr hh]
    exact hg.mem p
  have hall (n : ℕ) : jet p q n ∈ systemAlg a p y := by
    unfold jet
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      obtain ⟨f,hf,_,df⟩ := system_diff hp hy hdy ih
      have h := (local_eq.mp hf).deriv
      rw [iteratedDeriv_succ,← local_eq.mpr h]
      exact df
  let x : ℕ → systemAlg a p y := fun n => ⟨jet p q n,hall n⟩
  have hi : AlgebraicIndependent (ground a p) x :=
    AlgebraicIndependent.of_comp (systemAlg a p y).val (jet_independent hq ha hp)
  have := ground_domain hp
  have hfin : Algebra.FiniteType (ground a p) (systemAlg a p y) :=
    Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  have h := hi.cardinalMk_le_trdeg.trans_lt trdeg_lt_aleph0_of_finiteType
  simp at h

end

end OMA.S_mo_93406

open OMA.S_mo_93406

theorem OMA.solution : type_of% @OMA.S_mo_93406.main := by
  intro q hq
  exact ⟨Z_shift hq,fun _ hz => (Z_deriv hq hz).differentiableAt,
    fun _ ha _ hp => impossible hq ha hp⟩
