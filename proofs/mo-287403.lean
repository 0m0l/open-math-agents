import OMAStatements.S_mo_287403
open OMA.S_mo_287403 Real Set Filter Topology
open scoped ContDiff
noncomputable section
namespace OMA_Helpers

abbrev B := BoundedContinuousFunction ℝ ℝ
def E (f : B) (x : ℝ) := exp (min 1 (max 0 (f x)))
def A (f : B) (x : ℝ) := ∫ t in (0:ℝ)..x, 2*t*E f t
def D (f : B) (x : ℝ) := exp (-A f x) / 100
def P (f : B) (x : ℝ) := ∫ t in (0:ℝ)..x, D f t

lemma dA (f : B) (x : ℝ) : HasDerivAt (A f) (2*x*E f x) x := by
  have hc : Continuous (fun t => 2*t*E f t) := by unfold E; fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

lemma dP (f : B) (x : ℝ) : HasDerivAt (P f) (D f x) x := by
  have hc : Continuous (A f) := continuous_iff_continuousAt.mpr fun t => (dA f t).continuousAt
  have hd : Continuous (D f) := by unfold D; fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hd.intervalIntegrable _ _)
    hd.stronglyMeasurable.stronglyMeasurableAtFilter hd.continuousAt

lemma quad {g e : ℝ → ℝ} (hd : ∀ x, HasDerivAt g (2*x*e x) x)
    (h : ∀ x, 0 ≤ e x) (x : ℝ) : g 0 ≤ g x := by
  have aux : ∀ a b : ℝ, a < b → ∃ t ∈ Ioo a b, 2*t*e t = (g b-g a)/(b-a) :=
    fun a b hab => exists_hasDerivAt_eq_slope g (fun t => 2*t*e t) hab
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  rcases lt_trichotomy x 0 with hx|hx|hx
  · obtain ⟨t,ht,he⟩ := aux x 0 hx
    have := (eq_div_iff (sub_pos.mpr hx).ne').mp he
    nlinarith [mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg ht.2.le (h t)) (sub_pos.mpr hx).le]
  · rw [hx]
  · obtain ⟨t,ht,he⟩ := aux 0 x hx
    have := (eq_div_iff (sub_pos.mpr hx).ne').mp he
    nlinarith [mul_nonneg (mul_nonneg ht.1.le (h t)) hx.le]

lemma cmp {g e : ℝ → ℝ} (hd : ∀ x, HasDerivAt g (2*x*e x) x)
    {c : ℝ} (h : ∀ x, e x ≤ c) (x : ℝ) : g x - g 0 ≤ c*x^2 := by
  have hh : ∀ t, HasDerivAt (fun z => c*z^2-g z) (2*t*(c-e t)) t := by
    intro t
    convert (((hasDerivAt_id' t).pow 2).const_mul c).sub (hd t) using 1 <;> first | rfl | ring
  have := quad hh (fun t => sub_nonneg.mpr (h t)) x
  linarith

lemma eb (f : B) (x : ℝ) : 1 ≤ E f x ∧ E f x ≤ 3 := by
  unfold E
  exact ⟨one_le_exp (by simp), (exp_le_exp.mpr (min_le_left _ _)).trans (by linarith [exp_one_lt_d9])⟩

lemma ab (f : B) (x : ℝ) : x^2 ≤ A f x ∧ A f x ≤ 3*x^2 := by
  have hh : ∀ t, HasDerivAt (fun z => A f z-z^2) (2*t*(E f t-1)) t := by
    intro t
    convert (dA f t).sub ((hasDerivAt_id' t).pow 2) using 1 <;> first | rfl | ring
  have hz : A f 0 = 0 := by simp [A]
  constructor
  · linarith [quad hh (fun t => sub_nonneg.mpr (eb f t).1) x]
  · linarith [cmp (dA f) (fun t => (eb f t).2) x]

lemma exdiff (x y : ℝ) : exp x - exp y ≤ exp x * (x-y) := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (y-x)) (exp_pos x).le
  rw [← exp_add, add_sub_cancel] at h
  linarith

lemma adiff (f g : B) (x : ℝ) : A f x - A g x ≤ 3*dist f g*x^2 := by
  have hh : ∀ t, HasDerivAt (fun z => A f z-A g z) (2*t*(E f t-E g t)) t := by
    intro t
    convert (dA f t).sub (dA g t) using 1 <;> first | rfl | ring
  have he : ∀ t, E f t-E g t ≤ 3*dist f g := by
    intro t
    have H := BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := g) t
    rw [Real.dist_eq] at H
    have H' := le_trans (le_abs_self _) H
    have hn : 0 ≤ dist f g := dist_nonneg
    apply (exdiff _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (eb f t).2 hn)
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    grind
  simpa [show A f 0 = 0 by simp [A], show A g 0 = 0 by simp [A]] using cmp hh he x

lemma db (f : B) (x : ℝ) : D f x ≤ 1/100 * (1/(1+x^2)) := by
  unfold D
  rw [exp_neg]
  have h : 1+x^2 ≤ exp (A f x) := by linarith [(ab f x).1, add_one_le_exp (A f x)]
  field_simp
  linarith

lemma ddiff (f g : B) (x : ℝ) :
    D f x-D g x ≤ (6/100*dist f g) * (1/(1+x^2)) := by
  have h := (exdiff (-A f x) (-A g x)).trans
    (mul_le_mul_of_nonneg_left (show -A f x - -A g x ≤ 3*dist f g*x^2 by
      have hh := adiff g f x
      rw [dist_comm] at hh
      linarith)
      (exp_pos _).le)
  have he : x^2*(1+x^2) ≤ 2*exp (A f x) := by
    nlinarith [quadratic_le_exp_of_nonneg (sq_nonneg x), exp_le_exp.mpr (ab f x).1]
  unfold D
  rw [show ∀ a b : ℝ, a/100-b/100=(a-b)/100 by intros; ring]
  apply (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 100)).trans
  rw [exp_neg]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left he (dist_nonneg (x := f) (y := g))]

lemma inc {g d : ℝ → ℝ} (hd : ∀ x, HasDerivAt g (d x) x)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, d x ≤ c*(1/(1+x^2))) {x y : ℝ} (hxy : x ≤ y) :
    g y - g x ≤ 4*c := by
  have hh := fun t => ((hasDerivAt_arctan t).const_mul c).sub (hd t)
  have hm := monotone_of_deriv_nonneg (fun t => (hh t).differentiableAt)
    (fun t => by rw [(hh t).deriv]; exact sub_nonneg.mpr (h t))
  have h1 := hm hxy
  simp only [Pi.sub_apply] at h1
  have h2 : arctan y - arctan x ≤ 4 := by
    linarith [arctan_lt_pi_div_two y, neg_pi_div_two_lt_arctan x, pi_lt_four]
  linarith [mul_le_mul_of_nonneg_left h2 hc]

lemma pm (f : B) : Monotone (P f) :=
  monotone_of_deriv_nonneg (fun t => (dP f t).differentiableAt)
    (fun t => by rw [(dP f t).deriv]; unfold D; positivity)

def L (f : B) := ⨆ x, P f x
lemma pb (f : B) (x y : ℝ) : P f y ≤ P f x + 4*(1/100) := by
  rcases le_total x y with h|h
  · linarith [inc (dP f) (by norm_num) (db f) h]
  · linarith [pm f h]

lemma bdd (f : B) : BddAbove (range (P f)) :=
  ⟨_, forall_mem_range.mpr (pb f 0)⟩
lemma lb (f : B) (x : ℝ) : L f - P f x ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (le_ciSup (bdd f) x), by
    have hh : L f ≤ P f x + 4*(1/100) := ciSup_le (pb f x)
    linarith⟩

def T (f : B) : B :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => L f-P f x, continuous_const.sub
      (continuous_iff_continuousAt.mpr fun t => (dP f t).continuousAt)⟩ 1
    (by intro x y; rw [Real.dist_eq, abs_le]; change -1 ≤ L f-P f x-(L f-P f y) ∧ L f-P f x-(L f-P f y) ≤ 1
        constructor <;>
          linarith [(lb f x).1,(lb f x).2,(lb f y).1,(lb f y).2])

lemma td (f g : B) (x : ℝ) : T f x - T g x ≤ 1/2*dist f g := by
  change L f-P f x-(L g-P g x) ≤ _
  rw [sub_le_iff_le_add, sub_le_iff_le_add]
  apply ciSup_le
  intro y
  have hn : 0 ≤ dist f g := dist_nonneg
  rcases le_total x y with h|h
  · have hh := inc (fun t => (dP f t).sub (dP g t)) (by positivity) (ddiff f g) h
    simp only [Pi.sub_apply] at hh
    have hg : P g y ≤ L g := le_ciSup (bdd g) y
    linarith
  · linarith [pm f h, (lb g x).1]

lemma fix : ∃ f : B, T f = f := by
  have h : ContractingWith (1/2) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f g =>
      (BoundedContinuousFunction.dist_le (by positivity)).mpr fun x => ?_⟩
    rw [Real.dist_eq, abs_le]
    push_cast
    have hh := td g f x
    rw [dist_comm] at hh
    constructor <;> linarith [td f g x]
  exact ⟨_, h.fixedPoint_isFixedPt⟩

variable {f : B}
lemma fb (hf : T f = f) (x : ℝ) : f x ∈ Icc (0:ℝ) 1 := by
  rw [← hf]
  exact lb f x

lemma df (hf : T f = f) (x : ℝ) : HasDerivAt f (-D f x) x := by
  have hh : (⇑f) = fun t => L f-P f t := congrArg (fun g : B => ⇑g) hf.symm
  rw [hh]
  exact (dP f x).const_sub _

lemma ef (hf : T f = f) (x : ℝ) : E f x = exp (f x) := by
  simp [E, max_eq_right (fb hf x).1, min_eq_right (fb hf x).2]

lemma dD (hf : T f = f) (x : ℝ) :
    HasDerivAt (D f) (-2*x*exp (f x)*D f x) x := by
  convert (dA f x).neg.exp.div_const 100 using 1 <;> try rfl
  rw [ef hf, Pi.neg_apply]
  unfold D
  ring

lemma cf (hf : T f = f) : ContDiff ℝ ∞ f := by
  suffices ∀ n : ℕ, ContDiff ℝ n f ∧ ContDiff ℝ n (D f) from
    contDiff_infty.mpr fun n => (this n).1
  intro n
  induction n with
  | zero =>
    simp only [Nat.cast_zero, contDiff_zero]
    exact ⟨f.continuous, continuous_iff_continuousAt.mpr fun x => (dD hf x).continuousAt⟩
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, contDiff_succ_iff_deriv]
    refine ⟨⟨fun x => (df hf x).differentiableAt, by simp, ?_⟩,
      ⟨fun x => (dD hf x).differentiableAt, by simp, ?_⟩⟩
    · rw [show deriv f = fun x => -D f x from funext fun x => (df hf x).deriv]
      exact ih.2.neg
    · rw [show deriv (D f) = fun x => -2*x*exp (f x)*D f x from funext fun x => (dD hf x).deriv]
      exact ((contDiff_const.mul contDiff_id).mul ih.1.exp).mul ih.2

lemma tailb (hf : T f = f) {x : ℝ} (hx : 1 ≤ x) : f x ≤ D f x := by
  have hd := fun t => (dD hf t).add (dP f t)
  have h : AntitoneOn (fun t => D f t + P f t) (Ici x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hd t).deriv]
    have ht' : x ≤ t := interior_subset ht
    have he := (eb f t).1
    rw [ef hf] at he
    have hp : 0 < D f t := by unfold D; positivity
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ t*exp (f t) by nlinarith) hp.le]
  have hh : L f ≤ D f x + P f x := by
    apply ciSup_le
    intro y
    have hp : ∀ t, 0 < D f t := by intro t; unfold D; positivity
    rcases le_total x y with hxy|hxy
    · linarith [h (show x ∈ Ici x by simp) (show y ∈ Ici x from hxy) hxy, hp y]
    · linarith [pm f hxy, hp x]
  have hh' : f x = L f-P f x := congrArg (fun g : B => g x) hf.symm
  linarith

abbrev X := ℝ × ℝ
def U := {p : X | p.1 < 1}
def J := {p : X | 0 < p.1}
def r (l : ℝ) := √(1-log l)
def i (p : X) := p.1⁻¹
def b (p : X) := (r p.1)⁻¹
def z (p : X) := (r p.1+p.2)*i p
open Classical in
def H (f : B) (p : X) := if p ∈ J then f (z p) else 0
open Classical in
def W (f : B) (q : X → ℝ) (p : X) := if p ∈ J then D f (z p)*q p else 0

lemma rb {l : ℝ} (hl : 0 < l) (hl' : l < 1) : 1 ≤ r l := by
  exact one_le_sqrt.mpr (by linarith [log_neg hl hl'])

lemma far {p : X} (hp : p.1 = 0) :
    Tendsto z (𝓝[J] p) atTop ∧ ∀ᶠ y in 𝓝[J] p, i y ≤ z y ∧ |b y| ≤ 1 ∧ |i y| = i y := by
  have ht : Tendsto (fun y : X => y.1) (𝓝[J] p) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa [hp] using (continuous_fst.tendsto p).mono_left (nhdsWithin_le_nhds (s := J))
    · exact self_mem_nhdsWithin
  have hi : Tendsto i (𝓝[J] p) atTop := tendsto_inv_nhdsGT_zero.comp ht
  have hr : Tendsto (fun y : X => r y.1) (𝓝[J] p) atTop :=
    tendsto_sqrt_atTop.comp (tendsto_atTop_mono (fun y => show -log y.1 ≤ 1-log y.1 by linarith) (tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp ht)))
  have hs := (continuous_snd.tendsto p).mono_left (nhdsWithin_le_nhds (s := J))
  have hh : ∀ᶠ y in 𝓝[J] p, i y ≤ z y ∧ |b y| ≤ 1 ∧ |i y| = i y := by
    filter_upwards [hr.eventually (eventually_ge_atTop 1),
      (hr.atTop_add hs).eventually (eventually_ge_atTop 1),
      hi.eventually (eventually_ge_atTop 0)] with y hy hy' hi'
    exact ⟨le_mul_of_one_le_left hi' hy', by
      unfold b
      rw [abs_of_pos (inv_pos.mpr (by linarith : 0 < r y.1))]
      exact inv_le_one_of_one_le₀ hy, abs_of_nonneg hi'⟩
  exact ⟨tendsto_atTop_mono' _ (hh.mono fun _ h => h.1) hi, hh⟩

inductive Poly : (X → ℝ) → Prop
| I : Poly i
| B : Poly b
| Z : Poly z
| C (c : ℝ) : Poly (fun _ => c)
| add {q s} : Poly q → Poly s → Poly (fun y => q y + s y)
| mul {q s} : Poly q → Poly s → Poly (fun y => q y * s y)

lemma growth {p : X} (hp : p.1 = 0) {q} (hq : Poly q) :
    ∃ n : ℕ, ∀ᶠ y in 𝓝[J] p, |q y| ≤ z y ^ n := by
  obtain ⟨hz,he⟩ := far hp
  induction hq with
  | I => exact ⟨1, he.mono fun y h => by rw [pow_one, h.2.2]; exact h.1⟩
  | B => exact ⟨0, he.mono fun y h => by rw [pow_zero]; exact h.2.1⟩
  | Z =>
    refine ⟨1, ?_⟩
    filter_upwards [hz.eventually (eventually_ge_atTop 0)] with y hy
    simp [abs_of_nonneg hy]
  | C c => exact ⟨1, by simpa using hz.eventually (eventually_ge_atTop |c|)⟩
  | mul h k ih ik =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨n,hn⟩ := ik
    refine ⟨m+n, ?_⟩
    filter_upwards [hm, hn] with y hy hy'
    rw [abs_mul,pow_add]
    exact mul_le_mul hy hy' (abs_nonneg _) ((abs_nonneg _).trans hy)
  | add h k ih ik =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨n,hn⟩ := ik
    refine ⟨m+n+1, ?_⟩
    filter_upwards [hm, hn, hz.eventually (eventually_ge_atTop 2)] with y hy hy' hy2
    have h1 : 1 ≤ z y := by linarith
    have h2 := pow_le_pow_right₀ h1 (show m ≤ m+n by omega)
    have h3 := pow_le_pow_right₀ h1 (show n ≤ m+n by omega)
    rw [pow_succ]
    apply (abs_add_le _ _).trans
    nlinarith [one_le_pow₀ (n := m+n) h1]

lemma flat {p : X} (hp : p.1 ≤ 0) {g q : X → ℝ} (hq : Poly q)
    (hg : ∀ y, y ∉ J → g y = 0)
    (hb : ∀ y ∈ J, 1 ≤ z y → |g y| ≤ D f (z y)*|q y|) :
    HasFDerivAt g (0 : X →L[ℝ] ℝ) p := by
  have hn : p ∉ J := not_lt.mpr hp
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  simp only [hg p hn, sub_zero, zero_apply, Real.norm_eq_abs]
  rcases hp.eq_or_lt with he|he
  · obtain ⟨n,hq'⟩ := growth he (hq.mul Poly.I)
    have hz := (far he).1
    have ht := (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp hz
    have hh : ∀ᶠ y in 𝓝[J] p, |g y| ≤ c*‖y-p‖ := by
      filter_upwards [hq', hz.eventually (eventually_ge_atTop 1),
        ht.eventually (gt_mem_nhds hc), self_mem_nhdsWithin] with y hy hy1 hy2 hy3
      change z y ^ n * exp (-z y) < c at hy2
      have hy4 : 0 < y.1 := hy3
      have hd : D f (z y) ≤ exp (-z y) := by
        unfold D
        have hh := exp_le_exp.mpr (show -A f (z y) ≤ -z y by nlinarith [(ab f (z y)).1])
        linarith [exp_pos (-z y)]
      have hm := mul_le_mul hd hy (abs_nonneg _) (exp_pos _).le
      rw [abs_mul, i, abs_of_pos (inv_pos.mpr hy4)] at hm
      have hu : |g y| / y.1 ≤ c := by
        rw [div_eq_mul_inv]
        apply (mul_le_mul_of_nonneg_right (hb y hy3 hy1) (inv_pos.mpr hy4).le).trans
        rw [mul_assoc]
        linarith
      apply ((div_le_iff₀ hy4).mp hu).trans
      apply mul_le_mul_of_nonneg_left _ hc.le
      simpa [he, Real.norm_eq_abs, abs_of_pos hy4] using norm_fst_le (y-p)
    filter_upwards [eventually_nhdsWithin_iff.mp hh] with y hy
    by_cases h : y ∈ J
    · exact hy h
    · rw [hg y h,abs_zero]; positivity
  · filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds he)] with y hy
    rw [hg y (not_lt.mpr (le_of_lt hy)),abs_zero]
    positivity

def M (a c : ℝ) : X →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + c • ContinuousLinearMap.snd ℝ ℝ ℝ
lemma ma (a c : ℝ) (v : X) : M a c v = a*v.1+c*v.2 := rfl

lemma di {p : X} (hp : p ∈ J) : HasFDerivAt i (M (-1*i p*i p) 0) p := by
  have h : 0 < p.1 := hp
  convert ((hasDerivAt_id' p.1).inv h.ne').comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p)) using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro v
  simp [M,i]
  ring

lemma dr {p : X} (hp : p ∈ J) (hu : p ∈ U) :
    HasFDerivAt (fun y : X => r y.1) (M (-1/2*i p*b p) 0) p := by
  have h : 0 < p.1 := hp
  have h' : p.1 < 1 := hu
  have hh := (((hasDerivAt_log h.ne').const_sub 1).sqrt
    (by linarith [log_neg h h'] : 1-log p.1 ≠ 0)).comp_hasFDerivAt p
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  convert hh using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro v
  simp [M,i,b,r]
  left
  ring

lemma dz {p : X} (hp : p ∈ J) (hu : p ∈ U) :
    HasFDerivAt z (M (-1/2*i p*b p*i p + -1*i p*z p) (i p)) p := by
  convert ((dr hp hu).add (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).mul (di hp) using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro v
  simp [M,z]
  ring

def za (p : X) := -1/2*i p*b p*i p + -1*i p*z p
lemma pza : Poly za :=
  ((((Poly.C (-1/2)).mul .I).mul .B).mul .I).add (((Poly.C (-1)).mul .I).mul .Z)

lemma pd {q} (hq : Poly q) : ∃ a c, Poly a ∧ Poly c ∧
    ∀ p ∈ J, p ∈ U → HasFDerivAt q (M (a p) (c p)) p := by
  induction hq with
  | I => exact ⟨_,_,((Poly.C (-1)).mul .I).mul .I,.C 0,fun _ hp _ => di hp⟩
  | B =>
    refine ⟨_,_,((((Poly.C (1/2)).mul .I).mul .B).mul .B).mul .B,.C 0,?_⟩
    intro p hp hu
    have hr : r p.1 ≠ 0 := by linarith [rb (l := p.1) hp hu]
    convert ((hasDerivAt_id' (r p.1)).inv hr).comp_hasFDerivAt p (dr hp hu) using 1 <;> try rfl
    apply ContinuousLinearMap.ext
    intro v
    simp [M,b]
    ring
  | Z => exact ⟨_,_,pza,.I,fun _ hp hu => dz hp hu⟩
  | C c =>
    refine ⟨_,_,.C 0,.C 0,fun p _ _ => ?_⟩
    simpa [M] using (hasFDerivAt_const (𝕜 := ℝ) c p)
  | add h k ih ik =>
    obtain ⟨a,c,ha,hc,hd⟩ := ih
    obtain ⟨d,e,hd',he,hg⟩ := ik
    refine ⟨_,_,ha.add hd',hc.add he,fun p hp hu => ?_⟩
    convert (hd p hp hu).add (hg p hp hu) using 1 <;> try rfl
    apply ContinuousLinearMap.ext
    intro v
    simp [M]
    ring
  | mul h k ih ik =>
    obtain ⟨a,c,ha,hc,hd⟩ := ih
    obtain ⟨d,e,hd',he,hg⟩ := ik
    refine ⟨_,_,(h.mul hd').add (k.mul ha),(h.mul he).add (k.mul hc),fun p hp hu => ?_⟩
    convert (hd p hp hu).mul (hg p hp hu) using 1 <;> try rfl
    apply ContinuousLinearMap.ext
    intro v
    simp [M]
    ring

lemma jopen : IsOpen J := isOpen_lt continuous_const continuous_fst
lemma uopen : IsOpen U := isOpen_lt continuous_fst continuous_const

lemma dh (hf : T f = f) (p : X) (hu : p ∈ U) :
    HasFDerivAt (H f) (M (-W f za p) (-W f i p)) p := by
  by_cases hp : p ∈ J
  · have hh := (df hf (z p)).comp_hasFDerivAt p (dz hp hu)
    have he : H f =ᶠ[𝓝 p] (⇑f) ∘ z := by
      filter_upwards [jopen.mem_nhds hp] with y hy
      simp [H,hy]
    convert hh.congr_of_eventuallyEq he using 1 <;> try rfl
    apply ContinuousLinearMap.ext
    intro v
    simp [M,W,hp,za]
    ring
  · simp only [W, if_neg hp, neg_zero, M, zero_smul, add_zero]
    apply flat (f := f) (not_lt.mp hp) (Poly.C 1) (fun y hy => by simp [H,hy])
    intro y hy hz
    simpa [H,hy,abs_of_nonneg (fb hf (z y)).1] using tailb hf hz

def wc (f : B) (q a s : X → ℝ) (p : X) :=
  W f a p + -2*exp (H f p)*W f (fun y => z y*q y*s y) p

lemma dw (hf : T f = f) {q a c} (hq : Poly q)
    (hd : ∀ p ∈ J, p ∈ U → HasFDerivAt q (M (a p) (c p)) p)
    (p : X) (hu : p ∈ U) :
    HasFDerivAt (W f q) (M (wc f q a za p) (wc f q c i p)) p := by
  by_cases hp : p ∈ J
  · have hh := ((dD hf (z p)).comp_hasFDerivAt p (dz hp hu)).mul (hd p hp hu)
    have he : W f q =ᶠ[𝓝 p] (D f ∘ z)*q := by
      filter_upwards [jopen.mem_nhds hp] with y hy
      simp [W,hy]
    convert hh.congr_of_eventuallyEq he using 1 <;> try rfl
    apply ContinuousLinearMap.ext
    intro v
    simp [M,wc,W,H,hp,za]
    ring
  · simp only [wc,W, if_neg hp, mul_zero, M, zero_smul, add_zero]
    apply flat (f := f) (not_lt.mp hp) hq (fun y hy => by simp [W,hy])
    intro y hy _
    have ht : 0 < D f (z y) := by unfold D; positivity
    simp [W,hy,abs_mul,abs_of_pos ht]

lemma step {g a c : X → ℝ} (hd : ∀ p ∈ U, HasFDerivAt g (M (a p) (c p)) p)
    {n : ℕ} (ha : ContDiffOn ℝ n a U) (hc : ContDiffOn ℝ n c U) :
    ContDiffOn ℝ (↑n+1) g U := by
  rw [contDiffOn_succ_iff_fderiv_of_isOpen uopen]
  refine ⟨fun p hp => (hd p hp).differentiableAt.differentiableWithinAt,by simp,?_⟩
  apply ContDiffOn.congr (f := fun p => M (a p) (c p)) _ (fun p hp => (hd p hp).fderiv)
  exact (ha.smul contDiffOn_const).add (hc.smul contDiffOn_const)

lemma smooth (hf : T f = f) : ContDiffOn ℝ ∞ (H f) U := by
  suffices ∀ n : ℕ, ContDiffOn ℝ n (H f) U ∧ ∀ q, Poly q → ContDiffOn ℝ n (W f q) U from
    contDiffOn_infty.mpr fun n => (this n).1
  intro n
  induction n with
  | zero =>
    simp only [Nat.cast_zero,contDiffOn_zero]
    refine ⟨fun p hp => (dh hf p hp).continuousAt.continuousWithinAt,?_⟩
    intro q hq p hp
    obtain ⟨a,c,_,_,hd⟩ := pd hq
    exact (dw hf hq hd p hp).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ]
    refine ⟨step (dh hf) (ih.2 _ pza).neg (ih.2 _ .I).neg,?_⟩
    intro q hq
    obtain ⟨a,c,ha,hc,hd⟩ := pd hq
    have hh : ∀ u v, Poly u → Poly v → ContDiffOn ℝ n (wc f q u v) U :=
      fun u v hu hv => (ih.2 u hu).add ((contDiffOn_const.mul ih.1.exp).mul
        (ih.2 _ (((Poly.Z).mul hq).mul hv)))
    exact step (dw hf hq hd) (hh _ _ ha pza) (hh _ _ hc .I)

def V (f : B) (c a x : ℝ) := f ((c+x)/a)
def R (l t : ℝ) := √(l^2+4*t)
def flow (f : B) (l t x : ℝ) := V f (r l) (R l t) x
def sol (f : B) (l t x : ℝ) := if 0 < l then flow f l t x - V f (r l) l x else 0

lemma vxx (hf : T f = f) (c a x : ℝ) :
    deriv (deriv (V f c a)) x =
      2*((c+x)/a)*exp (V f c a x)*D f ((c+x)/a)/a/a := by
  have hd := fun y : ℝ => ((hasDerivAt_id' y).const_add c).div_const a
  have he : deriv (V f c a) = fun y => -D f ((c+y)/a)*(1/a) :=
    funext fun y => ((df hf _).comp y (hd y)).deriv
  rw [he]
  refine ((((dD hf _).comp x (hd x)).neg.mul_const (1/a)).deriv).trans ?_
  unfold V
  ring

lemma rp {l t : ℝ} (hl : 0 < l) (ht : 0 ≤ t) : 0 < R l t := by
  unfold R
  positivity

lemma vt (hf : T f = f) {l t : ℝ} (hl : 0 < l) (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (fun s => flow f l s x)
      (exp (-flow f l t x)*deriv (deriv (flow f l t)) x) t := by
  have hr := rp hl ht
  have hd : HasDerivAt (R l) (2/R l t) t := by
    convert (((hasDerivAt_id' t).const_mul 4).const_add (l^2)).sqrt
      (by positivity : l^2+4*t ≠ 0) using 1 <;> try rfl
    unfold R
    ring
  unfold flow
  rw [vxx hf]
  convert (df hf _).comp t ((hasDerivAt_const t (r l+x)).div hd hr.ne') using 1 <;> try rfl
  rw [exp_neg]
  simp only [V,Pi.div_apply]
  field_simp
  ring

lemma curv (hf : T f = f) {l : ℝ} (hl : 0 < l) (x : ℝ) :
    |scalar (V f (r l) l) x| ≤ 1/l/l := by
  unfold scalar lap
  rw [vxx hf, abs_neg, exp_neg]
  let y := (r l+x)/l
  have he : ∀ a d : ℝ, (exp a)⁻¹*(2*y*exp a*d/l/l) = 2*y*d/l/l := by
    intro a d
    field_simp
  rw [he,abs_div,abs_div,abs_of_pos hl]
  apply div_le_div_of_nonneg_right _ hl.le
  apply div_le_div_of_nonneg_right _ hl.le
  have hp : 0 < D f y := by unfold D; positivity
  change |2*y*D f y| ≤ _
  rw [abs_mul,abs_mul,abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (mul_le_mul_of_nonneg_left (db f y) (by positivity : 0 ≤ 2*|y|)).trans
  field_simp
  nlinarith [sq_abs y, sq_nonneg (|y|-1)]

lemma pde (hf : T f = f) {l t : ℝ} (hl : 0 < l) (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (fun s => sol f l s x)
      (exp (-sol f l t x)*lap (V f (r l) l) (sol f l t) x -
       exp (-sol f l t x)*scalar (V f (r l) l) x) t := by
  let g := V f (r l) l
  have hd (a : ℝ) : Differentiable ℝ (V f (r l) a) :=
    (cf hf).differentiable (by simp) |>.comp (show Differentiable ℝ (fun y : ℝ => (r l+y)/a) by fun_prop)
  have he (a : ℝ) : Differentiable ℝ (deriv (V f (r l) a)) := by
    have hh : ContDiff ℝ 2 (V f (r l) a) :=
      (contDiff_infty.mp (cf hf) 2).comp (show ContDiff ℝ 2 (fun y : ℝ => (r l+y)/a) by fun_prop)
    exact hh.differentiable_deriv_two
  have hs : sol f l t = flow f l t - g := by ext y; simp [sol,hl,g]
  have h2 : deriv (deriv (sol f l t)) x = deriv (deriv (flow f l t)) x - deriv (deriv g) x := by
    rw [hs, show deriv (flow f l t - g) = deriv (flow f l t) - deriv g from funext (fun y => deriv_sub (hd (R l t) y) (hd l y))]
    exact deriv_sub (he (R l t) x) (he l x)
  unfold scalar lap
  rw [h2]
  simp only [sol,if_pos hl]
  convert (vt hf hl ht x).sub_const (g x) using 1 <;> try rfl
  have e : exp (-(flow f l t x-g x))*exp (-g x) = exp (-flow f l t x) := by
    rw [← exp_add]; congr 1; ring
  change exp (-(flow f l t x-g x)) * (exp (-g x) * (_ - _)) -
    exp (-(flow f l t x-g x)) * -(exp (-g x) * _) = _
  rw [← e]
  ring

lemma gap (hf : T f = f) {l : ℝ} (hl : 0 < l) (hu : l < 1) :
    exp (-1)*l/400 ≤ sol f l 4 0 := by
  have hr := rb hl hu
  have hs : 4 ≤ R l 4 := by
    unfold R
    rw [le_sqrt (by norm_num) (by positivity)]
    nlinarith [sq_nonneg l]
  let a := r l/R l 4
  let d := r l/2
  have ha : 0 ≤ a := div_nonneg (by linarith) (by linarith)
  have h1 : a ≤ r l/4 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) hs
  have h2 : 1/4 ≤ d-a := by unfold d; linarith
  have h3 : d ≤ r l/l :=
    div_le_div_of_nonneg_left (by linarith) hl (by linarith)
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (P f) (D f)
    (show a < d by linarith) (fun x _ => (dP f x).continuousAt.continuousWithinAt)
      (fun x _ => dP f x)
  have h4 : 3*t^2 ≤ 1-log l := by
    have hh : r l ^ 2 = 1-log l := Real.sq_sqrt (by linarith [log_neg hl hu])
    have ht' : t < r l/2 := ht.2
    nlinarith [ht.1, sq_nonneg t]
  have h5 : exp (-1)*l/100 ≤ D f t := by
    have hh := exp_le_exp.mpr (show -1+log l ≤ -A f t by linarith [(ab f t).2])
    rw [exp_add,exp_log hl] at hh
    unfold D
    linarith
  have hh := mul_le_mul h5 h2 (by norm_num) (by unfold D; positivity)
  rw [(eq_div_iff (by linarith : d-a ≠ 0)).mp he] at hh
  simp only [sol,if_pos hl,flow,V,add_zero]
  have h6 (x : ℝ) : f x = L f-P f x := congrArg (fun g : B => g x) hf.symm
  rw [h6,h6]
  change _ ≤ L f-P f a-(L f-P f (r l/l))
  linarith [pm f h3]

lemma bad (hf : T f = f) : ¬ DifferentiableAt ℝ (fun l => sol f l 4 0) 0 := by
  intro hd
  have hm : IsLocalMin (fun l => sol f l 4 0) 0 := by
    filter_upwards [gt_mem_nhds (by norm_num : (0:ℝ)<1)] with l hl
    by_cases h : 0 < l
    · have h0 : sol f 0 4 0 = 0 := by simp [sol]
      rw [h0]
      exact le_trans (by positivity) (gap hf h hl)
    · simp [sol,h]
  have ht := hd.hasDerivAt.tendsto_slope
  rw [hm.deriv_eq_zero] at ht
  have hh := ht.eventually (gt_mem_nhds (by positivity : 0 < exp (-1)/400))
  obtain ⟨l,hl,hl',hl1⟩ := (show ∀ᶠ l in 𝓝[>] (0:ℝ),
      slope (fun s => sol f s 4 0) 0 l < exp (-1)/400 ∧ 0 < l ∧ l < 1 from
    (hh.filter_mono (nhdsWithin_mono _ (show Ioi (0:ℝ) ⊆ {(0:ℝ)}ᶜ from fun _ h => ne_of_gt h))).and
      ((show ∀ᶠ l in 𝓝[>] (0:ℝ), 0 < l from self_mem_nhdsWithin).and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num))))).exists
  rw [slope_def_field,show sol f 0 4 0 = 0 by simp [sol],sub_zero,sub_zero,div_lt_iff₀ hl'] at hl
  linarith [gap hf hl' hl1]

end OMA_Helpers
open OMA_Helpers
theorem OMA.solution : type_of% @OMA.S_mo_287403.main := by
  obtain ⟨f,hf⟩ := OMA_Helpers.fix
  refine ⟨fun l x => H f (l,x), sol f, smooth hf, ?_, bad hf⟩
  intro l hl
  by_cases hp : 0 < l
  · have hh : (fun l x => H f (l,x)) l = V f (r l) l := by
      ext x
      simp [H,J,hp,V,z,i,div_eq_mul_inv]
    rw [hh]
    refine ⟨fun x => ?_, ⟨1/l/l,curv hf hp⟩, ?_, ?_, fun t ht x => ⟨?_,pde hf hp ht x⟩⟩
    · unfold V
      rw [abs_of_nonneg (fb hf _).1]
      exact (fb hf _).2
    · simp only [sol,if_pos hp,flow,V]
      apply ContDiffOn.sub
      · apply (cf hf).comp_contDiffOn
        apply ContDiffOn.div (by fun_prop)
        · unfold R
          apply ContDiffOn.sqrt (by fun_prop)
          intro p h
          have : 0 ≤ p.1 := h
          positivity
        · exact fun p h => (rp hp h).ne'
      · apply (cf hf).comp_contDiffOn
        fun_prop
    · intro x
      simp [sol,hp,flow,R,sqrt_sq hp.le]
    · simp only [sol,if_pos hp,flow,V]
      rw [abs_le]
      generalize (r l+x)/R l t = a
      generalize (r l+x)/l = b
      constructor <;> linarith [(fb hf a).1,(fb hf a).2,(fb hf b).1,(fb hf b).2]
  · have hh : (fun l x => H f (l,x)) l = fun _ => 0 := by
      ext x
      simp [H,J,hp]
    rw [hh]
    refine ⟨by simp, ⟨0,by simp [scalar,lap]⟩,?_,by simp [sol,hp],?_⟩
    · simp only [sol,if_neg hp]
      exact contDiffOn_const
    · intro t ht x
      have he : sol f l t = fun _ => 0 := by ext y; simp [sol,hp]
      rw [he]
      simp [sol,hp,lap,scalar,hasDerivAt_const]
