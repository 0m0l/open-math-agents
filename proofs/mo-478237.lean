import OMAStatements.S_mo_478237
import Mathlib
-- Credit: @mjkang-estrella (Codex)

/-!
## Stability by shooting from the pole

In x = 1 − cos θ the radial equation is
x(2 − x) y'' + D(1 − x) y' + (D+h) y = 0 for D = n − 1.
We solve it with y(0) = 1 by a convergent power series. Writing
y = 1 − x − h f factors out the unperturbed solution. A telescoping
bound gives f(0,1) > 0, so near the hemisphere we can continuously
adjust h until the first zero hits the prescribed boundary. Uniform
difference estimates give a Lipschitz inverse and also control the
positive part, which implements the zero extension on the sphere.
Finally, the positive L² normalization preserves this bound.
-/

noncomputable section
open MeasureTheory Filter Set Metric OMA.S_mo_478237
open scoped Topology ContDiff Real NNReal
namespace CapMode

/- We use D = n - 1 and x = 1 - cos θ. The solution with value 1 at the
   pole and spectral parameter D+h is 1-x-h f(h,x). The following series
   is for f, so its value at h=0 contains the first variation. -/
def rho (D : ℝ) := (D+1)/(D+2)
def step (D h k : ℝ) := ((k-1)*(k+D)-h)/((k+1)*(2*k+D))

def a (D h : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1/D
  | 2 => -(1+h/D)/(2*(D+2))
  | k+3 => step D h (k+2) * a D h (k+2)

variable {D h g R x y : ℝ}

lemma rr (hD : 1 ≤ D) : 1/2 ≤ rho D ∧ rho D < 1 := by
  have h : 0 < D+2 := by linarith
  exact ⟨(le_div_iff₀ h).2 (by linarith),(div_lt_iff₀ h).2 (by linarith)⟩

lemma stepBd (hD : 1 ≤ D) (hh : |h| ≤ 1) {k : ℝ} (hk : 2 ≤ k) :
    |step D h k| + 1/((k+1)*(2*k+D)) ≤ rho D := by
  have hD0 : 0 < D := by linarith
  have hk0 : 0 < k := by linarith
  have hd : 0 < (k+1)*(2*k+D) := by positivity
  have hpos : 0 ≤ (k-1)*(k+D)-h := by
    nlinarith [(abs_le.mp hh).2,mul_nonneg (show 0 ≤ k-2 by linarith) hD0.le]
  rw [step,abs_of_nonneg (div_nonneg hpos hd.le),← add_div,rho,div_le_div_iff₀ hd (by positivity)]
  have he : 0 ≤ D*k^2 + (2*D+4)*k + 2*D^2+D-4 := by
    nlinarith [mul_nonneg hD0.le hk0.le,mul_nonneg hD0.le (sq_nonneg k)]
  nlinarith [mul_nonneg (show 0 ≤ h+1 by linarith [(abs_le.mp hh).1])
    (show 0 ≤ D+2 by linarith)]

lemma ax (D h : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    a D h (k+1) = step D h k * a D h k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [a];push_cast;rfl

lemma aBound (hD : 1 ≤ D) (hh : |h| ≤ 1) (k : ℕ) :
    |a D h k| ≤ 4 * rho D ^ k := by
  have hD0 : 0 < D := by linarith
  have hr := (rr hD).1
  have hr0 : 0 < rho D := by linarith
  have hi : 1 / D ≤ 1 := by rw [div_le_iff₀ hD0];linarith
  match k with
  | 0 => norm_num [a]
  | 1 => rw [a,abs_of_pos (by positivity),pow_one];linarith
  | 2 =>
    rw [a,abs_div,abs_neg,abs_of_pos (by positivity : 0 < 2*(D+2))]
    have ht : |h/D| ≤ 1 := by rw [abs_div,abs_of_pos hD0,div_le_iff₀ hD0];linarith
    have hb : |1+h/D| ≤ 2 := by linarith [abs_add_le 1 (h/D), abs_one (α:=ℝ)]
    refine le_trans (b:=1) ((div_le_iff₀ (by positivity)).2 (by linarith)) ?_
    nlinarith
  | k+3 =>
    rw [a,abs_mul,pow_succ]
    have hk := stepBd hD hh (show (2:ℝ) ≤ k+2 by linarith [(Nat.cast_nonneg (α:=ℝ) k)])
    have hle : |step D h (k+2)| ≤ rho D :=
      le_trans (le_add_of_nonneg_right (by positivity)) hk
    refine le_trans (mul_le_mul hle (aBound hD hh (k+2)) (abs_nonneg _) hr0.le) (le_of_eq ?_)
    ring

lemma aLip (hD : 1 ≤ D) (hh : |h| ≤ 1) (hg : |g| ≤ 1) (k : ℕ) :
    |a D h k - a D g k| ≤ 4 * rho D ^ k * |h-g| := by
  have hD0 : 0 < D := by linarith
  have hr := (rr hD).1
  have hr0 : 0 < rho D := by linarith
  match k with
  | 0 => simp [a]
  | 1 => simp [a];positivity
  | 2 =>
    rw [a,a,show -(1+h/D)/(2*(D+2)) - -(1+g/D)/(2*(D+2)) =
        -(h-g)/(D*(2*(D+2))) by field_simp;ring,abs_div,abs_neg,abs_of_pos (by positivity : 0 < D*(2*(D+2)))]
    refine le_trans (b:=1*|h-g|) ?_ (mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _))
    rw [one_mul]
    exact div_le_self (abs_nonneg _) (by nlinarith)
  | k+3 =>
    let l := (k:ℝ)+2
    have hl : 2 ≤ l := by unfold l; linarith [(Nat.cast_nonneg (α:=ℝ) k)]
    have hp : 0 < l := by linarith
    have he : |step D h l-step D g l| = 1/((l+1)*(2*l+D))*|h-g| := by
      rw [step,step,← sub_div,show (l-1)*(l+D)-h-((l-1)*(l+D)-g) = -(h-g) by ring,
        abs_div,abs_neg,abs_of_pos (by positivity : 0 < (l+1)*(2*l+D))]
      ring
    rw [a,a,pow_succ]
    calc
      _ = |step D h l * (a D h (k+2) - a D g (k+2)) +
          (step D h l-step D g l) * a D g (k+2)| := by unfold l;congr 1;ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ |step D h l| * (4 * rho D ^ (k+2) * |h-g|) +
          |step D h l-step D g l| * (4 * rho D ^ (k+2)) := by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (aLip hD hh hg (k+2)) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (aBound hD hg (k+2)) (abs_nonneg _))
      _ = (|step D h l| + 1/((l+1)*(2*l+D))) * (4 * rho D ^ (k+2) * |h-g|) := by
        rw [he];ring
      _ ≤ rho D * (4 * rho D ^ (k+2) * |h-g|) :=
        mul_le_mul_of_nonneg_right (stepBd hD hh hl) (by positivity)
      _ = _ := by ring

/- Termwise calculus and index shifts used to verify the ODE. -/
def size (c : ℕ → ℝ) (R : ℝ) := Summable fun k => |c k| * R^k
def ser (c : ℕ → ℝ) (x : ℝ) := ∑' k, c k * x^k
def ds (c : ℕ → ℝ) (k : ℕ) := (k+1 : ℝ) * c (k+1)

variable {c : ℕ → ℝ}

lemma size.hs (hc : size c R) (hx : |x| ≤ R) :
    HasSum (fun k => c k * x^k) (ser c x) := by
  refine (Summable.of_norm_bounded hc (f:=fun k => c k * x^k) ?_).hasSum
  intro k
  rw [Real.norm_eq_abs,abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx _) (abs_nonneg _)

lemma size.smooth (hc : size c R) (hx : |x| < R) : ContDiffAt ℝ ∞ (ser c) x := by
  let r : ℝ≥0 := ⟨R,(abs_nonneg _).trans hx.le⟩
  let p := FormalMultilinearSeries.ofScalars ℝ c
  have hl : (r : ENNReal) ≤ p.radius := by
    apply p.le_radius_of_summable
    simp only [p, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
    exact hc
  have hx' : x ∈ eball (0:ℝ) p.radius := by
    apply (mem_eball.mpr _)
    refine lt_of_lt_of_le ?_ hl
    rw [edist_zero_right,Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff ((abs_nonneg _).trans_lt hx)).mpr hx
  have he : ser c = p.sum := by
    funext y
    change ser c y = FormalMultilinearSeries.ofScalarsSum c y
    simp only [ser,FormalMultilinearSeries.ofScalars_sum_eq,smul_eq_mul]
  rw [he]
  exact (FormalMultilinearSeries.analyticOnNhd x hx').contDiffAt

lemma size.der (hc : size c R) (hd : size (ds c) R) (hx : |x| < R) :
    HasDerivAt (ser c) (ser (ds c) x) x := by
  let G := fun k y => c k * (y:ℝ)^k
  let H := fun k y => c k * ((k:ℝ) * (y:ℝ)^(k-1))
  let M := fun k => |c k| * ((k:ℝ) * R^(k-1))
  have hm : Summable M := by
    apply (summable_nat_add_iff 1).mp
    refine (show Summable (fun k => |ds c k| * R^k) from hd).congr ?_
    intro k
    simp only [M,ds,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,abs_mul,
      abs_of_pos (by positivity : 0 < (k:ℝ)+1)]
    ring
  have he : HasSum (fun k => H k x) (ser (ds c) x) := by
    apply (hasSum_nat_add_iff' 1).mp
    simp only [Finset.sum_range_one,H,Nat.cast_zero,zero_mul,mul_zero,sub_zero]
    refine (hd.hs hx.le).congr_fun ?_
    intro k
    simp only [ds,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    ring
  have hi := abs_lt.mp hx
  have h' := hasDerivAt_tsum_of_isPreconnected (g:=G) (g':=H) hm
    (isOpen_Ioo (a:=-R) (b:=R)) isPreconnected_Ioo
    (fun k y _ => (hasDerivAt_pow k y).const_mul (c k))
    (by
      intro k y hy
      simp only [M,H,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k),abs_pow]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (abs_lt.mpr hy).le _) (by positivity)) (abs_nonneg _))
    hi (hc.hs hx.le).summable hi
  rw [he.tsum_eq] at h'
  exact h'

lemma size.euler (hd : size (ds c) R) (hx : |x| ≤ R) :
    HasSum (fun k : ℕ => (k:ℝ) * c k * x^k) (x * ser (ds c) x) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one,Nat.cast_zero,zero_mul,sub_zero]
  refine ((hd.hs hx).mul_left x).congr_fun ?_
  intro k
  simp only [ds,Nat.cast_add,Nat.cast_one,pow_succ]
  ring

lemma size.euler₂ (hd : size (ds (ds c)) R) (hx : |x| ≤ R) :
    HasSum (fun k : ℕ => (k:ℝ) * (k-1 : ℝ) * c k * x^k) (x^2 * ser (ds (ds c)) x) := by
  apply (hasSum_nat_add_iff' 2).mp
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.cast_zero,Nat.cast_one,
    zero_mul,one_mul,sub_self,add_zero,sub_zero]
  refine ((hd.hs hx).mul_left (x^2)).congr_fun ?_
  intro k
  simp only [ds,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,pow_add]
  ring

structure Window (D R : ℝ) : Prop where
  dim : 1 ≤ D
  big : 1 < R
  rad : rho D*R < 1

lemma window (hD : 1 ≤ D) : ∃ R, Window D R := by
  have hp : 0 < rho D := by linarith [(rr hD).1]
  obtain ⟨R,hR,hR'⟩ := exists_between (show (1:ℝ) < 1/rho D from
    (lt_div_iff₀ hp).mpr (by linarith [(rr hD).2]))
  exact ⟨R,hD,hR,by linarith [(lt_div_iff₀ hp).mp hR']⟩

variable (w : Window D R)

include w
lemma geomW : Summable fun k : ℕ => 4*((k:ℝ)+2)^2*(rho D*R)^k := by
  have h : ‖rho D*R‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by linarith [(rr w.dim).1]) (by linarith [w.big]))]
    exact w.rad
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 h
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 h
  have h0 := summable_geometric_of_norm_lt_one h
  refine (((h2.mul_left 4).add (h1.mul_left 16)).add (h0.mul_left 16)).congr ?_
  intro k
  ring

lemma sizes (hh : |h| ≤ 1) :
    size (a D h) R ∧ size (ds (a D h)) R ∧ size (ds (ds (a D h))) R := by
  have hr : 0 < rho D := by linarith [(rr w.dim).1]
  have hp : 0 < R := by linarith [w.big]
  have h1 (k : ℕ) (j : ℕ) : |a D h (k+j)| ≤ 4 * rho D ^ k :=
    (aBound w.dim hh _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hr.le (rr w.dim).2.le (by omega)) (by norm_num))
  refine ⟨Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (geomW w),
    Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (geomW w),
    Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (geomW w)⟩
  · intro k
    rw [mul_pow,← mul_assoc]
    calc
      _ ≤ 4 * rho D ^ k * R^k := mul_le_mul_of_nonneg_right (aBound w.dim hh k) (by positivity)
      _ = (4 * 1) * rho D ^ k * R^k := by ring
      _ ≤ _ := by gcongr;nlinarith [(Nat.cast_nonneg (α:=ℝ) k)]
  · intro k
    simp only [ds,abs_mul,abs_of_pos (by positivity : 0 < (k:ℝ)+1)]
    calc
      _ ≤ ((k:ℝ)+1)*(4 * rho D ^ k) * R^k := by gcongr;exact h1 k 1
      _ = 4*((k:ℝ)+1)*(rho D*R)^k := by rw [mul_pow];ring
      _ ≤ _ := by gcongr;nlinarith [(Nat.cast_nonneg (α:=ℝ) k)]
  · intro k
    simp only [ds,abs_mul,Nat.cast_add,Nat.cast_one,abs_of_pos (by positivity : 0 < (k:ℝ)+1),
      abs_of_pos (by positivity : 0 < (k:ℝ)+1+1)]
    calc
      _ ≤ ((k:ℝ)+1)*(((k:ℝ)+1+1)*(4 * rho D ^ k)) * R^k := by gcongr;exact h1 k 2
      _ = 4*(((k:ℝ)+1)*((k:ℝ)+2))*(rho D*R)^k := by rw [mul_pow];ring
      _ ≤ _ := by gcongr;nlinarith [(Nat.cast_nonneg (α:=ℝ) k)]

omit w in
lemma recursion (hD : 1 ≤ D) (h : ℝ) (k : ℕ) :
    (2*(k:ℝ)+D) * ds (a D h) k + (D+h - k*((k:ℝ)-1+D)) * a D h k =
      (if k=0 then 1 else 0) - (if k=1 then 1 else 0) := by
  have hp : 0 < D := by linarith
  match k with
  | 0 =>
    simp [ds,a]
    field_simp
  | 1 =>
    norm_num [ds,a]
    field_simp
    ring
  | k+2 =>
    rw [ds,ax D h (by omega),step,if_neg (by omega),if_neg (by omega)]
    have hk := (Nat.cast_nonneg (α:=ℝ) (k+2))
    field_simp
    ring

def f (D h : ℝ) := ser (a D h)
def p (D h : ℝ) (x : ℝ) := 1-x-h*f D h x

lemma inhom (hh : |h| ≤ 1) (hx : |x| ≤ R) :
    x*(2-x)*ser (ds (ds (a D h))) x + D*(1-x)*ser (ds (a D h)) x +
      (D+h)*f D h x = 1-x := by
  obtain ⟨h0,h1,h2⟩ := sizes w hh
  have hs := (((((size.euler h2 hx).mul_left 2).add ((h1.hs hx).mul_left D)).sub
    (size.euler₂ h2 hx)).sub ((size.euler h1 hx).mul_left D)).add ((h0.hs hx).mul_left (D+h))
  have hr := (hasSum_ite_eq (0:ℕ) (1:ℝ)).sub (hasSum_ite_eq (1:ℕ) x)
  convert HasSum.unique (hs.congr_fun (g:=fun k : ℕ =>
      (if k=0 then 1 else 0) - (if k=1 then x else 0)) ?_) hr using 1
  · unfold f;ring
  · intro k
    calc
      _ = ((if k=0 then 1 else 0) - (if k=1 then 1 else 0)) * x^k := by
        by_cases h0 : k=0
        · subst k;simp
        by_cases h1 : k=1
        · subst k;simp
        simp [h0,h1]
      _ = _ := by rw [← recursion w.dim h k];ring

lemma pfirst (hh : |h| ≤ 1) (hx : |x| < R) :
    HasDerivAt (p D h) (-1-h*ser (ds (a D h)) x) x := by
  obtain ⟨h0,h1,_⟩ := sizes w hh
  have hf := (((hasDerivAt_const x (1:ℝ)).sub
    (hasDerivAt_id' x)).sub ((h0.der h1 hx).const_mul h))
  rw [zero_sub] at hf
  exact hf

lemma psecond (hh : |h| ≤ 1) (hx : |x| < R) :
    HasDerivAt (deriv (p D h)) (-(h*ser (ds (ds (a D h))) x)) x := by
  obtain ⟨_,h1,h2⟩ := sizes w hh
  have he : deriv (p D h) =ᶠ[𝓝 x] (fun y => -1-h*ser (ds (a D h)) y) := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    exact (pfirst w hh hy).deriv
  have hf := (hasDerivAt_const x (-1:ℝ)).sub ((h1.der h2 hx).const_mul h)
  rw [zero_sub] at hf
  exact hf.congr_of_eventuallyEq he

lemma pODE (hh : |h| ≤ 1) (hx : |x| < R) :
    x*(2-x)*deriv (deriv (p D h)) x + D*(1-x)*deriv (p D h) x +
      (D+h)*p D h x = 0 := by
  rw [(pfirst w hh hx).deriv,(psecond w hh hx).deriv,p]
  linear_combination -h * inhom w hh hx.le

lemma pSmooth (hh : |h| ≤ 1) (hx : |x| < R) : ContDiffAt ℝ ∞ (p D h) x :=
  (contDiffAt_const.sub contDiffAt_id).sub (contDiffAt_const.mul ((sizes w hh).1.smooth hx))

/- At the equator the first variation is strictly positive. For k ≥ 2 the
   tail is dominated by a telescoping series of total mass 1/(D+2). -/
omit w in
lemma aZero (hD : 1 ≤ D) {k : ℕ} (hk : 2 ≤ k) :
    |a D 0 k| ≤ 1/((k:ℝ)*(k-1)*(D+2)) := by
  have hp : 0 < D := by linarith
  induction k, hk using Nat.le_induction with
  | base =>
    norm_num [a,abs_div,abs_of_pos (by positivity : 0 < 2*(D+2))]
  | succ k hk ih =>
    have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : (0:ℝ) < k := by linarith
    have hk1 : (0:ℝ) < k-1 := by linarith
    rw [ax D _ hk,abs_mul]
    refine le_trans (mul_le_mul_of_nonneg_left ih (abs_nonneg _)) ?_
    rw [step,sub_zero,abs_of_pos (by positivity)]
    push_cast
    rw [add_sub_cancel_right]
    field_simp
    linarith

lemma fpos : 0 < f D 0 1 := by
  have hD := w.dim
  have hp : 0 < D := by linarith
  have hs := (sizes w (h:=0) (by norm_num)).1.hs
    (show |(1:ℝ)| ≤ R by rw [abs_one];exact w.big.le)
  simp only [one_pow,mul_one] at hs
  have hpart (j : ℕ) :
      1/D - 1/(D+2) + 1/(((j:ℝ)+1)*(D+2)) ≤ ∑ k ∈ Finset.range (j+2), a D 0 k := by
    induction j with
    | zero => norm_num [Finset.sum_range_succ,a]
    | succ j ih =>
      rw [Finset.sum_range_succ]
      refine le_trans ?_ (add_le_add ih ((abs_le.mp (aZero hD (show 2 ≤ j+2 by omega))).1))
      push_cast
      rw [show (j:ℝ)+2-1 = j+1 by ring,show (j:ℝ)+1+1 = j+2 by ring]
      apply le_of_eq
      field_simp
      ring
  have he : 1/D-1/(D+2) ≤ f D 0 1 := by
    apply ge_of_tendsto (hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2))
    filter_upwards with k
    exact le_trans (le_add_of_nonneg_right (by positivity)) (hpart k)
  exact lt_of_lt_of_le (sub_pos.mpr (one_div_lt_one_div_of_lt hp (by linarith))) he

/- A single summable majorant for values and both difference quotients. -/
structure Envelope (D R M : ℝ) : Prop where
  one : 1 ≤ M
  bound : ∀ {h x}, |h| ≤ 1 → |x| ≤ R → |f D h x| ≤ M
  param : ∀ {h g x}, |h| ≤ 1 → |g| ≤ 1 → |x| ≤ R →
    |f D h x - f D g x| ≤ M*|h-g|
  loc : ∀ {h x y}, |h| ≤ 1 → |x| ≤ R → |y| ≤ R →
    |f D h x - f D h y| ≤ M*|x-y|

lemma envelope : ∃ M, Envelope D R M := by
  have hr : 0 < rho D := by linarith [(rr w.dim).1]
  have hp : 0 < R := by linarith [w.big]
  let B (k : ℕ) := 4*((k:ℝ)+2)^2*(rho D*R)^k
  have hs : HasSum B (∑' k, B k) := (geomW w).hasSum
  let M := max 1 (∑' k, B k)
  have hM : (∑' k, B k) ≤ M := le_max_right _ _
  have h0 (k : ℕ) : 4*rho D^k * R^k ≤ B k := by
    unfold B
    rw [mul_assoc,← mul_pow,← one_mul (4:ℝ)]
    exact mul_le_mul_of_nonneg_right (by nlinarith [(Nat.cast_nonneg (α:=ℝ) k)]) (by positivity)
  have h1 (k : ℕ) : 4*rho D^k * k * R^(k-1) ≤ B k := by
    calc
      _ ≤ 4*rho D^k * k * R^k := by gcongr;exact w.big.le;omega
      _ = 4*(k:ℝ)*(rho D*R)^k := by rw [mul_pow];ring
      _ ≤ B k := by unfold B;gcongr;nlinarith [(Nat.cast_nonneg (α:=ℝ) k)]
  refine ⟨M,le_max_left _ _,?_,?_,?_⟩
  · intro h x hh hx
    rw [← Real.norm_eq_abs]
    refine le_trans (((sizes w hh).1.hs hx).norm_le_of_bounded hs ?_) hM
    intro k
    rw [Real.norm_eq_abs,abs_mul,abs_pow]
    exact le_trans (mul_le_mul (aBound w.dim hh k) (pow_le_pow_left₀ (abs_nonneg _) hx _)
      (by positivity) (by positivity)) (h0 k)
  · intro h g x hh hg hx
    rw [← Real.norm_eq_abs]
    refine le_trans ((((sizes w hh).1.hs hx).sub ((sizes w hg).1.hs hx)).norm_le_of_bounded
      (hs.mul_right |h-g|) ?_) (mul_le_mul_of_nonneg_right hM (abs_nonneg _))
    intro k
    rw [Real.norm_eq_abs,← sub_mul,abs_mul,abs_pow]
    calc
      _ ≤ 4 * rho D^k * |h-g| * R^k := mul_le_mul (aLip w.dim hh hg k)
        (pow_le_pow_left₀ (abs_nonneg _) hx _) (by positivity) (by positivity)
      _ = 4 * rho D^k * R^k * |h-g| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (h0 k) (abs_nonneg _)
  · intro h x y hh hx hy
    rw [← Real.norm_eq_abs]
    refine le_trans ((((sizes w hh).1.hs hx).sub ((sizes w hh).1.hs hy)).norm_le_of_bounded
      (hs.mul_right |x-y|) ?_) (mul_le_mul_of_nonneg_right hM (abs_nonneg _))
    intro k
    rw [Real.norm_eq_abs,← mul_sub,abs_mul]
    calc
      _ ≤ 4 * rho D^k * (|x-y| * (k:ℝ) * max |x| |y| ^ (k-1)) :=
        mul_le_mul (aBound w.dim hh k) (abs_pow_sub_pow_le x y k) (abs_nonneg _) (by positivity)
      _ ≤ 4 * rho D^k * (|x-y| * (k:ℝ) * R^(k-1)) := by gcongr;exact max_le hx hy
      _ = 4 * rho D^k * k * R^(k-1) * |x-y| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (h1 k) (abs_nonneg _)

omit w

variable {M : ℝ} (E : Envelope D R M)
include E

lemma pLip (hh : |h| ≤ 1) (hg : |g| ≤ 1) (hx : |x| ≤ R) :
    |p D h x - p D g x| ≤ 2*M*|h-g| := by
  have hm : 0 < M := by linarith [E.one]
  unfold p
  rw [show 1-x-h*f D h x-(1-x-g*f D g x) =
      -(h-g)*f D h x + g*(f D g x-f D h x) by ring]
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul,abs_neg,abs_mul,abs_sub_comm (f D g x)]
  have h1 := mul_le_mul_of_nonneg_left (E.bound hh hx) (abs_nonneg (h-g))
  have h2 := mul_le_mul hg (E.param hh hg hx) (abs_nonneg _) zero_le_one
  linarith

lemma pAnti (hh : |h| ≤ 1) (he : |h| *M < 1) (hx : |x| ≤ R) (hy : |y| ≤ R) (hxy : x < y) :
    p D h y < p D h x := by
  have h1 := mul_le_mul_of_nonneg_left (E.loc hh hx hy) (abs_nonneg h)
  rw [← abs_mul,abs_sub_comm x y,abs_of_pos (sub_pos.mpr hxy)] at h1
  unfold p
  nlinarith [(le_abs_self _).trans h1,mul_lt_mul_of_pos_right he (sub_pos.mpr hxy)]

lemma pCont (hx : |x| ≤ R) : ContinuousOn (fun h => p D h x) (Icc (-1:ℝ) 1) := by
  have hm : 0 ≤ 2*M := by linarith [E.one]
  apply (LipschitzOnWith.of_dist_le_mul (K:=⟨_,hm⟩) _).continuousOn
  intro h hh g hg
  rw [Real.dist_eq,Real.dist_eq]
  exact pLip E (abs_le.mpr hh) (abs_le.mpr hg) hx

lemma pLoc (hh : |h| ≤ 1) (he : |h| * M < 1) (hx : |x| ≤ R) (hy : |y| ≤ R) :
    |p D h x - p D h y| ≤ 2 * |x-y| := by
  rw [p,p,show 1-x-h*f D h x-(1-y-h*f D h y) = (y-x)-h*(f D h x-f D h y) by ring]
  refine le_trans (abs_sub _ _) ?_
  rw [abs_sub_comm y x,abs_mul]
  have h1 := mul_le_mul_of_nonneg_left (E.loc hh hx hy) (abs_nonneg h)
  nlinarith [mul_le_mul_of_nonneg_right he.le (abs_nonneg (x-y))]

lemma pInv {c : ℝ} (hh : |h| ≤ 1) (hg : |g| ≤ 1) (he : |g| * M ≤ c)
    (hx : |x| ≤ R) (hp : 2*c ≤ f D h x) :
    c * |h-g| ≤ |p D h x - p D g x| := by
  have h1 := mul_le_mul_of_nonneg_left (E.param hh hg hx) (abs_nonneg g)
  rw [← abs_mul,← mul_assoc] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_right he (abs_nonneg _))
  have h3 : 2*c * |h-g| ≤ |-(h-g)*f D h x| := by
    rw [abs_mul,abs_neg,mul_comm |h-g|]
    exact mul_le_mul_of_nonneg_right (hp.trans (le_abs_self _)) (abs_nonneg _)
  rw [show -(h-g)*f D h x = (p D h x-p D g x) + g*(f D h x-f D g x) by unfold p;ring] at h3
  linarith [h3.trans (abs_add_le _ _)]

omit E
def coord (θ : ℝ) := 1 - Real.cos θ
def edge (L : ℝ) := coord (aperture L)

lemma ap (L : ℝ) : aperture L ∈ Ioo (0:ℝ) π := by
  unfold aperture
  exact ⟨by linarith [Real.arctan_lt_pi_div_two L],by linarith [Real.neg_pi_div_two_lt_arctan L]⟩

lemma coInc : StrictMonoOn coord (Icc (0:ℝ) π) := by
  intro x hx y hy hxy
  exact sub_lt_sub_left (Real.strictAntiOn_cos hx hy hxy) _

lemma coNN (θ : ℝ) : 0 ≤ coord θ := sub_nonneg.mpr (Real.cos_le_one _)

lemma edgeLip (L J : ℝ) : |edge L - edge J| ≤ |L-J| := by
  have h : ‖Real.arctan L - Real.arctan J‖ ≤ 1 * ‖L-J‖ := by
    refine (convex_univ).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => (Real.hasDerivAt_arctan x).differentiableAt) (fun x _ => ?_) (mem_univ J) (mem_univ L)
    rw [(Real.hasDerivAt_arctan _).deriv,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact div_le_self zero_le_one (by nlinarith [sq_nonneg x])
  simp only [Real.norm_eq_abs,one_mul] at h
  unfold edge coord
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  apply le_trans (Real.abs_cos_sub_cos_le _ _)
  rwa [aperture,aperture,sub_sub_sub_cancel_left,abs_sub_comm]

structure Param (D R M δ K : ℝ) (H : ℝ → ℝ) : Prop where
  δpos : 0 < δ
  Kpos : 0 < K
  tiny : ∀ {L}, |L| < δ → |H L| < 1 ∧ |H L| * M < 1
  inside : ∀ {L}, |L| < δ → edge L < (R+1)/2
  root : ∀ {L}, |L| < δ → p D (H L) (edge L) = 0
  lip : ∀ {L J}, |L| < δ → |J| < δ → |H L-H J| ≤ K * |L-J|

/- The slope in the spectral parameter stays away from zero, by the
   positive first variation. An elementary shooting argument suffices. -/
include w E in
lemma parameters : ∃ δ K H, Param D R M δ K H := by
  have hR := w.big
  have hM : 0 < M := by linarith [E.one]
  let c := f D 0 1 / 4
  have hc : 0 < c := by unfold c;linarith [fpos w]
  obtain ⟨e,he,he'⟩ := exists_between (show (0:ℝ) < min 1 (min (1/M) (c/M)) by positivity)
  rw [lt_min_iff,lt_min_iff,lt_div_iff₀ hM,lt_div_iff₀ hM] at he'
  have he1 := he'.1
  have heM := he'.2.1
  have hec := he'.2.2
  let δ := min e (min ((R-1)/2) (e*c))
  have hd : 0 < δ := by unfold δ;exact lt_min he (lt_min (by linarith) (by positivity))
  have h0 (L : ℝ) : |edge L - 1| ≤ |L| := by
    simpa [edge,coord,aperture] using edgeLip L 0
  have hE {L : ℝ} (hL : |L| < δ) : edge L < (R+1)/2 := by
    have hl := hL.trans_le ((min_le_right ..).trans (min_le_left ..))
    linarith [(le_abs_self _).trans (h0 L)]
  have hX {L : ℝ} (hL : |L| < δ) : |edge L| ≤ R := by
    rw [abs_of_nonneg (show 0 ≤ edge L from coNN _)]
    linarith [hE hL]
  have hf {L t : ℝ} (hL : |L| < δ) (ht : |t| ≤ e) : 2*c ≤ f D t (edge L) := by
    have ha := E.param (ht.trans he1.le) (by norm_num : |(0:ℝ)| ≤ 1) (hX hL)
    rw [sub_zero] at ha
    have hb := E.loc (by norm_num : |(0:ℝ)| ≤ 1) (hX hL) (show |(1:ℝ)| ≤ R by simpa using hR.le)
    have ha' := ha.trans (mul_le_mul_of_nonneg_left ht hM.le)
    have hb' := hb.trans (mul_le_mul_of_nonneg_left ((h0 L).trans (hL.le.trans (min_le_left ..))) hM.le)
    linarith [(abs_le.mp ha').1,(abs_le.mp hb').1,show 4*c=f D 0 1 by unfold c;ring]
  have hx (L : ℝ) : ∃ h, |L| < δ → |h| ≤ e ∧ p D h (edge L) = 0 := by
    by_cases hL : |L| < δ
    · have ha := (h0 L).trans (hL.le.trans ((min_le_right ..).trans (min_le_right ..)))
      have hb := hf hL (show |e| ≤ e by rw [abs_of_pos he])
      have hc' := hf hL (show |-e| ≤ e by rw [abs_neg,abs_of_pos he])
      have hlim : (0:ℝ) ∈ Icc (p D e (edge L)) (p D (-e) (edge L)) := by
        constructor <;> unfold p <;>
          nlinarith [(abs_le.mp ha).1,(abs_le.mp ha).2]
      obtain ⟨h,hh,hp⟩ := intermediate_value_Icc' (show -e ≤ e by linarith)
        ((pCont E (hX hL)).mono (Icc_subset_Icc (by linarith) he1.le)) hlim
      exact ⟨h,fun _ => ⟨abs_le.mpr hh,hp⟩⟩
    exact ⟨0,fun h => (hL h).elim⟩
  choose H hH using hx
  have ht {L : ℝ} (hL : |L| < δ) : |H L| < 1 ∧ |H L| * M < 1 := by
    have hh := (hH L hL).1
    exact ⟨hh.trans_lt he1,(mul_le_mul_of_nonneg_right hh hM.le).trans_lt heM⟩
  refine ⟨δ,2/c,H,hd,by positivity,fun hL => ht hL,fun hL => hE hL,fun hL => (hH _ hL).2,?_⟩
  intro L J hL hJ
  have ha := pInv E (ht hL).1.le (ht hJ).1.le
    ((mul_le_mul_of_nonneg_right (hH _ hJ).1 hM.le).trans hec.le)
    (hX hL) (hf hL (hH _ hL).1)
  have hb := pLoc E (ht hJ).1.le (ht hJ).2 (hX hL) (hX hJ)
  rw [(hH _ hL).2,zero_sub,abs_neg] at ha
  rw [(hH _ hJ).2,sub_zero] at hb
  rw [div_mul_eq_mul_div,le_div_iff₀ hc,mul_comm _ c]
  exact ha.trans (hb.trans (mul_le_mul_of_nonneg_left (edgeLip L J) (by norm_num)))

/- Convert back to angular coordinates and extend smoothly past the cap.
   The eventual equality in the interior permits both derivatives. -/
lemma coDer (θ : ℝ) : HasDerivAt coord (Real.sin θ) θ := by
  have h := (hasDerivAt_const θ (1:ℝ)).sub (Real.hasDerivAt_cos θ)
  rw [zero_sub,neg_neg] at h
  exact h

def cutoff (w : Window D R) : ContDiffBump (0:ℝ) :=
  ⟨(R+1)/2,(3*R+1)/4,by linarith [w.big],by linarith [w.big]⟩

def raw (w : Window D R) (h z : ℝ) := (cutoff w) (1-z) * p D h (1-z)

include w
lemma rawSmooth (hh : |h| ≤ 1) : ContDiff ℝ ∞ (raw w h) := by
  let B := cutoff w
  have hs : ContDiff ℝ ∞ (fun x => B x * p D h x) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : |x| < R
    · exact (B.contDiffAt.mul (pSmooth w hh hx))
    have he : B.rOut < dist x 0 := by
      rw [Real.dist_eq,sub_zero]
      change (3*R+1)/4 < |x|
      linarith [w.big]
    refine (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds he)] with y hy
    change B.rOut < dist y 0 at hy
    rw [B.zero_of_le_dist hy.le,zero_mul]
  exact hs.comp (contDiff_const.sub contDiff_id)

lemma rawAt {θ : ℝ} (ht : coord θ ≤ (R+1)/2) : raw w h (Real.cos θ) = p D h (coord θ) := by
  have hb : 1-Real.cos θ ∈ closedBall (0:ℝ) (cutoff w).rIn := by
    rw [mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ 1-Real.cos θ from coNN _)]
    exact ht
  rw [raw,(cutoff w).one_of_mem_closedBall hb,one_mul];rfl

lemma rawODE {n : ℕ} (hn : 2 ≤ n) (hD : D = (n:ℝ) - 1)
    (hh : |h| ≤ 1) (b : ℝ) {θ : ℝ} (ht : coord θ < (R+1)/2) :
    let u := fun t => b * raw w h (Real.cos t);
    -deriv (fun t => radialWeight n t * deriv u t) θ = (D+h)*radialWeight n θ*u θ := by
  let u := fun t => b * raw w h (Real.cos t)
  have hv : ∀ᶠ t in 𝓝 θ, coord t < (R+1)/2 :=
    (coDer θ).continuousAt.eventually (gt_mem_nhds ht)
  have hb {t} (he : coord t < (R+1)/2) : |coord t| < R := by
    rw [abs_of_nonneg (coNN _)]
    linarith [w.big]
  have hu : u =ᶠ[𝓝 θ] (fun t => b * p D h (coord t)) := hv.mono fun t he => by
    unfold u;rw [rawAt w he.le]
  have hf : (fun t => radialWeight n t * deriv u t) =ᶠ[𝓝 θ]
      (fun t => Real.sin t ^ (n-1) * (b * deriv (p D h) (coord t))) := by
    filter_upwards [hu.deriv,hv] with t he ht'
    have hd := ((pfirst w hh (hb ht')).comp t (coDer t)).const_mul b
    change HasDerivAt (fun z => b * p D h (coord z)) _ t at hd
    rw [he,hd.deriv,(pfirst w hh (hb ht')).deriv,radialWeight,
      show n-1 = (n-2)+1 by omega,pow_succ]
    ring
  have h2 := psecond w hh (hb ht)
  have hd : HasDerivAt (deriv (p D h)) (deriv (deriv (p D h)) (coord θ)) (coord θ) :=
    h2.differentiableAt.hasDerivAt
  have hflux := ((Real.hasDerivAt_sin θ).fun_pow (n-1)).fun_mul
    ((hd.comp θ (coDer θ)).const_mul b)
  change -deriv (fun t => radialWeight n t * deriv u t) θ = (D+h)*radialWeight n θ*u θ
  simp only [Function.comp_apply] at hflux
  rw [hf.deriv_eq,hflux.deriv,hu.eq_of_nhds,radialWeight,
    show n-1-1=n-2 by omega,show ((n-1:ℕ):ℝ)=D by rw [Nat.cast_sub (by omega),Nat.cast_one,hD],
    show n-1 = (n-2)+1 by omega,pow_succ]
  have hs : coord θ*(2-coord θ) = Real.sin θ ^ 2 := by
    unfold coord;nlinarith [Real.sin_sq_add_cos_sq θ]
  have hode := pODE w hh (hb ht)
  rw [hs,show 1-coord θ = Real.cos θ by unfold coord;ring] at hode
  linear_combination -b * Real.sin θ ^ (n-2) * hode

omit w
variable {δ K L J : ℝ} {H : ℝ → ℝ} (A : Param D R M δ K H)

lemma apC (L : ℝ) : aperture L ∈ Icc (0:ℝ) π := Ioo_subset_Icc_self (ap L)

include w E A
lemma rawPos (hL : |L| < δ) {θ : ℝ} (ht : θ ∈ Ico 0 (aperture L)) :
    0 < raw w (H L) (Real.cos θ) := by
  have h1 : coord θ < edge L :=
    coInc ⟨ht.1,ht.2.le.trans (apC L).2⟩ (apC L) ht.2
  have h2 := A.inside hL
  have h3 : |edge L| ≤ R := by
    rw [abs_of_nonneg (show 0 ≤ edge L from coNN _)]
    linarith [w.big]
  have h4 : |coord θ| ≤ R := by rw [abs_of_nonneg (coNN _)];linarith [w.big]
  rw [rawAt w ((h1.trans h2).le),← A.root hL]
  exact pAnti E (A.tiny hL).1.le (A.tiny hL).2 h4 h3 h1

def extP (w : Window D R) (H : ℝ → ℝ) (L : ℝ) :=
  zeroExtend (aperture L) (raw w (H L))

lemma extEq (hL : |L| < δ) {θ : ℝ} (ht : θ ∈ Icc (0:ℝ) π) :
    extP w H L θ = if coord θ < (R+1)/2 then max (p D (H L) (coord θ)) 0 else 0 := by
  unfold extP zeroExtend
  split_ifs with h h'
  · have hp := rawPos w E A hL ⟨ht.1,h⟩
    rw [rawAt w h'.le] at hp ⊢
    exact (max_eq_left hp.le).symm
  · exact (h' ((coInc ht (apC L) h).trans (A.inside hL))).elim
  · refine (max_eq_right ?_).symm
    rcases (not_lt.mp h).eq_or_lt with h1|h1
    · rw [← h1];exact (A.root hL).le
    have ha : edge L < coord θ := coInc (apC L) ht h1
    have hb : |coord θ| ≤ R := by rw [abs_of_nonneg (coNN _)];linarith [w.big]
    have hc : |edge L| ≤ R := by rw [abs_of_nonneg (show 0 ≤ edge L from coNN _)];linarith [w.big]
    exact (pAnti E (A.tiny hL).1.le (A.tiny hL).2 hc hb ha).le.trans (A.root hL).le
  · rfl

lemma extLip (hL : |L| < δ) (hJ : |J| < δ) {θ : ℝ} (ht : θ ∈ Icc (0:ℝ) π) :
    |extP w H L θ-extP w H J θ| ≤ 2*M*K * |L-J| := by
  have hm : 0 < M := by linarith [E.one]
  have hk := A.Kpos
  rw [extEq w E A hL ht,extEq w E A hJ ht]
  split
  · rename_i he
    have hx : |coord θ| ≤ R := by rw [abs_of_nonneg (coNN _)];linarith [w.big]
    rw [mul_assoc (2*M)]
    exact (abs_max_sub_max_le_abs ..).trans ((pLip E
      (A.tiny hL).1.le (A.tiny hJ).1.le hx).trans
      (mul_le_mul_of_nonneg_left (A.lip hL hJ) (by positivity)))
  · rw [sub_self,abs_zero];positivity

lemma extBd (hL : |L| < δ) {θ : ℝ} (ht : θ ∈ Icc (0:ℝ) π) :
    |extP w H L θ| ≤ 1+R+M := by
  have hm : 0 < M := by linarith [E.one]
  have hr := w.big
  rw [extEq w E A hL ht]
  split
  · rename_i he
    have hx : |coord θ| ≤ R := by rw [abs_of_nonneg (coNN _)];linarith
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by linarith)
    have hh := (A.tiny hL).1.le
    have hb := mul_le_mul hh (E.bound hh hx) (abs_nonneg _) zero_le_one
    rw [← abs_mul] at hb
    unfold p
    linarith [(abs_le.mp hb).1,(abs_le.mp hx).1]
  · rw [abs_zero];linarith

/- Normalization on a fixed interval, using the zero extension. -/
omit w E A
variable {n : ℕ}

lemma areaPos (hn : 2 ≤ n) : 0 < equatorArea n := by
  have hp : (2:ℝ) ≤ n := by exact_mod_cast hn
  unfold equatorArea
  dsimp only
  exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos Real.pi_pos _)) (Real.Gamma_pos_of_pos (by linarith))

lemma weightBd (n : ℕ) {θ : ℝ} : |radialWeight n θ| ≤ 1 := by
  rw [radialWeight,abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)

def density (n : ℕ) (w : Window D R) (H : ℝ → ℝ) (L θ : ℝ) :=
  extP w H L θ ^ 2 * radialWeight n θ

def mass (n : ℕ) (w : Window D R) (H : ℝ → ℝ) (L : ℝ) :=
  equatorArea n * ∫ θ in Ioc (0:ℝ) π, density n w H L θ

lemma densityEq (n : ℕ) (w : Window D R) (H : ℝ → ℝ) (L : ℝ) :
    density n w H L = (Iio (aperture L)).indicator
      (fun θ => raw w (H L) (Real.cos θ)^2 * radialWeight n θ) := by
  funext θ
  simp only [density,extP,zeroExtend,Set.indicator,mem_Iio]
  split <;> simp

lemma massEq (n : ℕ) (w : Window D R) (H : ℝ → ℝ) (L : ℝ) :
    mass n w H L = squaredSurfaceNorm n (aperture L) (fun θ => raw w (H L) (Real.cos θ)) := by
  have he : Ioc (0:ℝ) π ∩ Iio (aperture L) = Ioo (0:ℝ) (aperture L) := by
    ext θ
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.le.trans (apC L).2⟩,h.2⟩⟩
  rw [mass,densityEq,setIntegral_indicator measurableSet_Iio,he,
    setIntegral_congr_set Ioo_ae_eq_Ioc];rfl

include w A
lemma denInt (n : ℕ) (hL : |L| < δ) :
    IntegrableOn (density n w H L) (Ioc (0:ℝ) π) := by
  rw [densityEq]
  have hr := (rawSmooth w (A.tiny hL).1.le).continuous.comp Real.continuous_cos
  have hv : Continuous (radialWeight n) := Real.continuous_sin.pow _
  exact (((hr.pow 2).mul hv).integrableOn_Icc.mono_set Ioc_subset_Icc_self).indicator measurableSet_Iio

include E
lemma massPos (hn : 2 ≤ n) (hL : |L| < δ) : 0 < mass n w H L := by
  apply mul_pos (areaPos hn)
  have hp : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) π)] density n w H L := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact mul_nonneg (sq_nonneg _) (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2) _)
  apply (setIntegral_pos_iff_support_of_nonneg_ae hp (denInt w A n hL)).2
  have hpos : 0 < volume (Ioo (0:ℝ) (aperture L)) := by
    rw [Real.volume_Ioo,sub_zero];exact ENNReal.ofReal_pos.mpr (ap L).1
  refine hpos.trans_le (measure_mono ?_)
  intro θ hθ
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans (ap L).2)
  refine ⟨?_,hθ.1,hθ.2.le.trans (apC L).2⟩
  rw [Function.mem_support,density,extP,zeroExtend,if_pos hθ.2,radialWeight]
  exact (mul_pos (pow_pos (rawPos w E A hL ⟨hθ.1.le,hθ.2⟩) _) (pow_pos hs _)).ne'

lemma massLip (hn : 2 ≤ n) (hL : |L| < δ) (hJ : |J| < δ) :
    |mass n w H L-mass n w H J| ≤
      (equatorArea n * (2*M*K * (2*(1+R+M))) * π) * |L-J| := by
  have hm : 0 < M := by linarith [E.one]
  have hr : 0 < R := by linarith [w.big]
  have hk := A.Kpos
  have ha := areaPos hn
  let C := 2*M*K* |L-J| * (2*(1+R+M))
  have hb (θ) (ht : θ ∈ Ioc (0:ℝ) π) : ‖density n w H L θ - density n w H J θ‖ ≤ C := by
    have ht' : θ ∈ Icc (0:ℝ) π := Ioc_subset_Icc_self ht
    rw [Real.norm_eq_abs,density,density,← sub_mul,abs_mul,sq_sub_sq,abs_mul]
    have hs := (abs_add_le _ _).trans (add_le_add (extBd w E A hL ht') (extBd w E A hJ ht'))
    rw [← two_mul] at hs
    exact le_trans (mul_le_mul_of_nonneg_right
      (show |extP w H L θ + extP w H J θ| * |extP w H L θ - extP w H J θ| ≤ C from by
        unfold C;rw [mul_comm (2*M*K* |L-J|)]
        exact mul_le_mul hs (extLip w E A hL hJ ht') (abs_nonneg _) (by positivity))
      (abs_nonneg _)) (mul_le_of_le_one_right (by unfold C;positivity) (weightBd n))
  rw [mass,mass,← mul_sub,← integral_sub (denInt w A n hL) (denInt w A n hJ),abs_mul,abs_of_pos ha,
    ← Real.norm_eq_abs]
  have hi := norm_setIntegral_le_of_norm_le_const (μ:=volume)
    (f:=fun θ => density n w H L θ-density n w H J θ) measure_Ioc_lt_top hb
  rw [Real.volume_real_Ioc,sub_zero,max_eq_left Real.pi_pos.le] at hi
  refine (mul_le_mul_of_nonneg_left hi ha.le).trans (le_of_eq ?_)
  unfold C;ring

omit w E A

def factor (x : ℝ) := (Real.sqrt x)⁻¹

lemma factorLip {F : ℝ → ℝ} {C : ℝ} (hd : 0 < δ) (hp : 0 < F 0) (hc : 0 < C)
    (hl : ∀ {L J}, |L| < δ → |J| < δ → |F L - F J| ≤ C * |L-J|) :
    ∃ d B : ℝ, 0 < d ∧ d ≤ δ ∧ 0 < B ∧
      (∀ {L}, |L| < d → |factor (F L)| ≤ B) ∧
      (∀ {L J}, |L| < d → |J| < d → |factor (F L)-factor (F J)| ≤ B * |L-J|) := by
  have hcd : ContDiffAt ℝ 1 factor (F 0) :=
    (contDiffAt_id.sqrt hp.ne').inv (Real.sqrt_pos_of_pos hp).ne'
  obtain ⟨K,s,hs,hK⟩ := hcd.exists_lipschitzOnWith
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hs
  let d := min δ (min 1 (ε/C))
  have hdt : 0 < d := lt_min hd (lt_min zero_lt_one (by positivity))
  have hdd : d ≤ δ := min_le_left _ _
  have h0 : |(0:ℝ)| < d := by simpa using hdt
  have hint {L : ℝ} (hL : |L| < d) : F L ∈ s := by
    apply hsub
    rw [mem_ball,Real.dist_eq]
    refine (hl (hL.trans_le hdd) (h0.trans_le hdd)).trans_lt ?_
    rw [sub_zero,mul_comm]
    exact (lt_div_iff₀ hc).mp (hL.trans_le ((min_le_right ..).trans (min_le_right ..)))
  have hli {L J : ℝ} (hL : |L| < d) (hJ : |J| < d) :
      |factor (F L)-factor (F J)| ≤ K*C * |L-J| := by
    have ha := hK.dist_le_mul _ (hint hL) _ (hint hJ)
    rw [Real.dist_eq,Real.dist_eq] at ha
    rw [mul_assoc]
    exact ha.trans (mul_le_mul_of_nonneg_left (hl (hL.trans_le hdd) (hJ.trans_le hdd)) K.coe_nonneg)
  refine ⟨d,K*C+|factor (F 0)|+1,hdt,hdd,by positivity,?_,?_⟩
  · intro L hL
    have h1 := hli hL h0
    rw [sub_zero] at h1
    have ht : |L| ≤ 1 := hL.le.trans ((min_le_right ..).trans (min_le_left ..))
    have h2 := h1.trans (mul_le_of_le_one_right (by positivity) ht)
    linarith [abs_sub_abs_le_abs_sub (factor (F L)) (factor (F 0))]
  · intro L J hL hJ
    exact (hli hL hJ).trans (mul_le_mul_of_nonneg_right
      (by linarith [abs_nonneg (factor (F 0))]) (abs_nonneg _))

def normalized (n : ℕ) (w : Window D R) (H : ℝ → ℝ) (L z : ℝ) :=
  factor (mass n w H L) * raw w (H L) z

include w E A
lemma first (hn : 2 ≤ n) (hD : D = (n:ℝ)-1) (hL : |L| < δ) :
    IsFirstProfile n (aperture L) (normalized n w H L) := by
  have hm := massPos w E A hn hL
  have hb : 0 < factor (mass n w H L) := inv_pos.mpr (Real.sqrt_pos_of_pos hm)
  have ht := (A.tiny hL).1
  refine ⟨contDiff_const.mul (rawSmooth w ht.le),?_,?_,?_,D+H L,?_,?_⟩
  · change normalized n w H L (Real.cos (aperture L)) = 0
    rw [normalized,rawAt w (A.inside hL).le]
    change factor _ * p D _ (edge L) = 0
    rw [A.root hL,mul_zero]
  · intro θ hθ
    exact mul_pos hb (rawPos w E A hL hθ)
  · let b := factor (mass n w H L)
    have he : (fun θ => (normalized n w H L (Real.cos θ))^2 * radialWeight n θ) =
        fun θ => b^2 * (raw w (H L) (Real.cos θ)^2 * radialWeight n θ) := by
      funext θ
      rw [normalized,mul_pow,mul_assoc]
    rw [squaredSurfaceNorm,he,integral_const_mul,mul_left_comm]
    change b^2 * squaredSurfaceNorm n (aperture L) (fun θ => raw w (H L) (Real.cos θ)) = 1
    rw [← massEq]
    unfold b factor
    rw [inv_pow,Real.sq_sqrt hm.le,inv_mul_cancel₀ hm.ne']
  · linarith [w.dim,(abs_lt.mp ht).1]
  · intro θ hθ
    have hc : coord θ < edge L := coInc ⟨hθ.1.le,hθ.2.le.trans (apC L).2⟩ (apC L) hθ.2
    exact rawODE w hn hD ht.le _ (hc.trans (A.inside hL))

omit w E A
lemma extNorm (n : ℕ) (w : Window D R) (H : ℝ → ℝ) (L θ : ℝ) :
    zeroExtend (aperture L) (normalized n w H L) θ = factor (mass n w H L) * extP w H L θ := by
  unfold extP zeroExtend normalized
  split <;> simp

lemma surfaceBd {G : ℝ → ℝ} {C : ℝ} (hn : 2 ≤ n) (hc : 0 ≤ C)
    (hg : ∀ θ ∈ Icc (0:ℝ) π, |G θ| ≤ C) :
    Real.sqrt (squaredSurfaceNorm n π G) ≤ Real.sqrt (equatorArea n*π) * C := by
  have ha := areaPos hn
  have hb (θ) (ht : θ ∈ Ioc (0:ℝ) π) : ‖G θ ^ 2 * radialWeight n θ‖ ≤ C^2 := by
    rw [Real.norm_eq_abs,abs_mul,abs_pow]
    exact (mul_le_of_le_one_right (by positivity) (weightBd n)).trans
      (pow_le_pow_left₀ (abs_nonneg _) (hg θ (Ioc_subset_Icc_self ht)) _)
  have hi := norm_setIntegral_le_of_norm_le_const (μ:=volume)
    (f:=fun θ => G θ^2 * radialWeight n θ) measure_Ioc_lt_top hb
  rw [Real.norm_eq_abs,Real.volume_real_Ioc,sub_zero,max_eq_left Real.pi_pos.le] at hi
  have h : squaredSurfaceNorm n π G ≤ equatorArea n * π * C^2 := by
    rw [squaredSurfaceNorm,mul_assoc,mul_comm π]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hi) ha.le
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq hc]

end CapMode

open CapMode in
theorem OMA.solution : type_of% @OMA.S_mo_478237.main := by
  intro n hn
  let D := (n:ℝ)-1
  have hD : 1 ≤ D := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    unfold D;linarith
  obtain ⟨R,w⟩ := window hD
  obtain ⟨M,E⟩ := envelope w
  obtain ⟨δ,K,H,A⟩ := parameters w E
  have hm : 0 < M := by linarith [E.one]
  have hr : 0 < R := by linarith [w.big]
  have hk := A.Kpos
  have ha := areaPos hn
  have h0 := massPos w E A hn (L:=0) (by simpa using A.δpos)
  let C := equatorArea n * (2*M*K * (2*(1+R+M))) * π
  have hc : 0 < C := by unfold C;positivity
  obtain ⟨d,B,hd,hdd,hb,hB,hli⟩ :=
    factorLip A.δpos h0 hc (fun hL hJ => massLip w E A hn hL hJ)
  let P := B * (2*M*K) + B*(1+R+M)
  have hp : 0 < P := by unfold P;positivity
  refine ⟨d,Real.sqrt (equatorArea n * π) * P,hd,by positivity,normalized n w H,
    fun _ hL => CapMode.first w E A hn rfl (hL.trans_le hdd),?_⟩
  intro L J hL hJ
  rw [mul_assoc]
  apply surfaceBd hn (by positivity)
  intro θ ht
  rw [extNorm,extNorm]
  let b := fun L => factor (mass n w H L)
  let v := fun L => extP w H L θ
  have hl : |v L - v J| ≤ 2*M*K * |L-J| := extLip w E A (hL.trans_le hdd) (hJ.trans_le hdd) ht
  have hv : |v J| ≤ 1+R+M := extBd w E A (hJ.trans_le hdd) ht
  change |b L*v L-b J*v J| ≤ P* |L-J|
  rw [show b L*v L-b J*v J = b L*(v L-v J)+(b L-b J)*v J by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine le_trans (add_le_add (mul_le_mul (hB hL) hl (abs_nonneg _) hb.le)
    (mul_le_mul (hli hL hJ) hv (abs_nonneg _) (by positivity))) ?_
  unfold P
  exact le_of_eq (by ring)

end

