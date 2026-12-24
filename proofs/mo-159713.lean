import OMAStatements.S_mo_159713

open scoped ContDiff Manifold Topology
open Complex
noncomputable section
namespace OMA.S_mo_159713.AH

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] {B : Base E M} {L : Plane E M}
  {x : M} {f g : M → ℂ}

lemma reg.mul (hf : reg E f x) (hg : reg E g x) : reg E (fun y => f y * g y) x :=
  ContDiffAt.mul hf hg

lemma back (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    (f : M → ℂ) (x : M) : (f ∘ (chartAt E x).symm) (chartAt E x x) = f x :=
  congrArg f ((chartAt E x).left_inv (mem_chart_source E x))

lemma reg.quot (hf : reg E f x) (hg : reg E g x) (ng : g x ≠ 0) :
    reg E (fun y => f y / g y) x := by
  simp only [div_eq_mul_inv]
  apply hf.mul
  unfold reg at *
  exact hg.inv (by rw [back]; exact ng)

lemma log_mul (hf : reg E f x) (hg : reg E g x) (nf : f x ≠ 0) (ng : g x ≠ 0) (v : E) :
    logD E (fun y => f y * g y) x v = logD E f x v + logD E g x v := by
  unfold reg at hf hg
  have h := congrArg (fun u : E →L[ℝ] ℂ => u v)
    (fderiv_fun_mul (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp)))
  simp only [back, add_apply, smul_apply, smul_eq_mul] at h
  have d : diff E (fun y => f y * g y) x v =
      f x * diff E g x v + g x * diff E f x v := h
  unfold logD
  rw [d]
  field_simp
  ring

lemma log_quot (hf : reg E f x) (hg : reg E g x) (nf : f x ≠ 0) (ng : g x ≠ 0) (v : E) :
    logD E (fun y => f y / g y) x v = logD E f x v - logD E g x v := by
  rw [eq_sub_iff_add_eq, ← log_mul (hf.quot hg ng) hg (div_ne_zero nf ng) ng]
  unfold reg at hg
  have he : ((fun y => f y / g y * g y) ∘ (chartAt E x).symm) =ᶠ[𝓝 (chartAt E x x)]
      (f ∘ (chartAt E x).symm) := by
    filter_upwards [hg.continuousAt.eventually_ne (by rw [back]; exact ng)] with y hy
    exact div_mul_cancel₀ _ hy
  unfold logD diff
  simp only [he.fderiv_eq, div_mul_cancel₀ _ ng]

def q (J : Almost B) (f : M → ℂ) (x : M) (v : E) :=
  logD E f x v + I * logD E f x (J.J x v)

lemma q_change (J : Almost B) {a : M → ℂ} (ha : reg E a x) (na : a x ≠ 0)
    (hf : reg E f x) (nf : f x ≠ 0) (hg : reg E g x) (ng : g x ≠ 0) (v : E) :
    q J (fun y => a y * g y / f y) x v = q J a x v + q J g x v - q J f x v := by
  unfold q
  simp only [log_quot (ha.mul hg) hf (mul_ne_zero na ng) nf, log_mul ha hg na ng]
  ring

lemma q_zero (J : Almost B) (nf : f x ≠ 0) (v : E) :
    q J f x v = 0 ↔ diff E f x v + I * diff E f x (J.J x v) = 0 := by
  unfold q logD
  rw [← mul_div_assoc, ← add_div, div_eq_zero_iff]
  simp [nf]

def potential (J : Almost B) (f : M → ℂ) (x : M) : E →ₗ[ℝ] ℝ where
  toFun v := -(q J f x v).im
  map_add' v w := by
    simp only [q, logD, map_add, add_div, mul_add, add_im]
    ring
  map_smul' r v := by
    simp only [q, logD, map_smul, Complex.real_smul, RingHom.id_apply, smul_eq_mul]
    simp only [mul_div_assoc, mul_left_comm I (r : ℂ), ← mul_add, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    ring

lemma potential_smooth (J : Almost B) (hf : reg E f x) (nf : f x ≠ 0)
    {X : M → E} (hX : FieldAt X x) :
    reg E (fun y => potential J f y (X y)) x := by
  have h := (hX f hf).quot hf nf
  have k := ((J.smooth x X hX) f hf).quot hf nf
  have hi : reg E (fun _ : M => I) x := contDiffAt_const
  have hq : reg E (fun y => q J f y (X y)) x := ContDiffAt.add h (hi.mul k)
  exact (imCLM.contDiff.contDiffAt.comp _ hq).neg

lemma cov_zero (J : Almost B) {R : Reduction L} (C : Connection R) (i : M)
    (nf : f x ≠ 0) (v : E) :
    (cov C i f x v + I * cov C i f x (J.J x v)) / 2 = 0 ↔
      q J f x v = (C.A i x (J.J x v) : ℂ) - I * C.A i x v := by
  have h : cov C i f x v + I * cov C i f x (J.J x v) =
      (q J f x v - ((C.A i x (J.J x v) : ℂ) - I * C.A i x v)) * f x := by
    unfold cov q logD
    field_simp
    ring_nf
    simp [I_sq]
    ring
  rw [h, div_eq_zero_iff, mul_eq_zero, sub_eq_zero]
  simp [nf]

lemma q_potential (J : Almost B) (f : M → ℂ) (x : M) (v : E) :
    q J f x v = (potential J f x (J.J x v) : ℂ) - I * potential J f x v := by
  change _ = ((-(q J f x (J.J x v)).im : ℝ) : ℂ) - I * ((-(q J f x v).im : ℝ) : ℂ)
  apply Complex.ext <;> simp [q, logD, J.sq, neg_div]

lemma nz (R : Reduction L) {i j : M} (hi : x ∈ R.V i) (hj : x ∈ R.V j) :
    R.g i j x ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [R.unitary i j x hi hj]; exact one_ne_zero)

-- Differentiate g * conjugate(g) = 1 in a chart on the overlap.
lemma Reduction.tangent (R : Reduction L) (i j x : M) (hi : x ∈ R.V i) (hj : x ∈ R.V j)
    (v : E) : (logD E (R.g i j) x v).re = 0 := by
  let e := chartAt E x
  let u := R.g i j ∘ e.symm
  have h : ContDiffAt ℝ ∞ u (e x) := R.regular i j x hi hj
  have d := (h.differentiableAt (by simp)).hasFDerivAt
  have dc := conjCLE.toContinuousLinearMap.hasFDerivAt.comp (e x) d
  have ht : Filter.Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    exact le_of_eq (e.symm_map_nhds_eq (mem_chart_source E x))
  have he : (fun _ : E => (1 : ℂ)) =ᶠ[𝓝 (e x)] (fun y => u y * conjCLE (u y)) := by
    filter_upwards [ht.eventually ((R.op i).mem_nhds hi), ht.eventually ((R.op j).mem_nhds hj)]
      with y hy hz
    rw [conjCLE_apply, mul_conj']
    simp [u, R.unitary i j _ hy hz]
  have hd := (d.mul dc).congr_of_eventuallyEq he
  have z := congrArg (fun F : E →L[ℝ] ℂ => (F v).re) hd.fderiv
  change ((fderiv ℝ (fun _ : E => (1 : ℂ)) (e x)) v).re =
    (u (e x) * conjCLE (diff E (R.g i j) x v) +
      conjCLE (u (e x)) * diff E (R.g i j) x v).re at z
  have ux : u (e x) = R.g i j x := back E _ _
  simp only [ux, fderiv_fun_const, Pi.zero_apply, zero_apply, zero_re, conjCLE_apply,
    add_re, mul_re, conj_re, conj_im] at z
  rw [logD, div_re, ← add_div]
  apply div_eq_zero_iff.mpr
  left
  linarith only [z]

theorem criterion (B : Base E M) (L : Plane E M) : ExistsAH B L ↔ InImage B L := by
  constructor
  · rintro ⟨J, R, C, s, hs, hol⟩
    refine ⟨J, R, s, hs, ?_⟩
    intro i j x hi hj
    obtain ⟨fi, ni⟩ := hs i x hi
    obtain ⟨fj, nj⟩ := hs j x hj
    have fg := R.regular i j x hi hj
    have ng := nz R hi hj
    have nh := div_ne_zero (mul_ne_zero ng nj) ni
    refine ⟨(fg.mul fj).quot fi ni, nh, ?_⟩
    intro v
    apply (q_zero J (f := fun y => R.g i j y * s j y / s i y) nh v).mp
    rw [q_change J fg ng fi ni fj nj,
      (cov_zero J C i ni v).mp (hol i x hi v),
      (cov_zero J C j nj v).mp (hol j x hj v),
      C.glue i j x hi hj v, C.glue i j x hi hj (J.J x v)]
    apply Complex.ext <;> simp [q, R.tangent i j x hi hj]
  · rintro ⟨J, R, b, hb, trans⟩
    let C : Connection R := {
      A := fun i => potential J (b i)
      smooth := by
        intro i x hi X hX
        exact potential_smooth J (hb i x hi).1 (hb i x hi).2 hX
      glue := by
        intro i j x hi hj v
        obtain ⟨fi, ni⟩ := hb i x hi
        obtain ⟨fj, nj⟩ := hb j x hj
        obtain ⟨_, nh, hh⟩ := trans i j x hi hj
        have h := (q_zero J (f := fun y => R.g i j y * b j y / b i y) nh v).mpr (hh v)
        rw [q_change J (R.regular i j x hi hj) (nz R hi hj) fi ni fj nj] at h
        have e := congrArg Complex.im h
        have t : (q J (R.g i j) x v).im = (logD E (R.g i j) x v).im := by
          simp [q, R.tangent i j x hi hj]
        simp only [sub_im, add_im, t, zero_im] at e
        change -(q J (b j) x v).im = -(q J (b i) x v).im + _
        linarith
    }
    refine ⟨J, R, C, b, hb, ?_⟩
    intro i x hi v
    exact (cov_zero J C i (hb i x hi).2 v).mpr (q_potential J (b i) x v)

end OMA.S_mo_159713.AH

namespace OMA.S_mo_159713.Torus
open MeasureTheory in
lemma period (a b : ℝ → ℝ → ℝ) (ha : ContDiff ℝ ∞ (Function.uncurry a))
    (hb : ContDiff ℝ ∞ (Function.uncurry b)) (pa : ∀ x, a x 1 = a x 0)
    (pb : ∀ y, b 1 y = b 0 y + 2 * Real.pi)
    (d : ∀ x y, deriv (fun t => b t y) x = deriv (a x) y) : False := by
  have da := ha.differentiable (by simp)
  have db := hb.differentiable (by simp)
  have hz : ∀ p : ℝ × ℝ, fderiv ℝ (Function.uncurry b) p (1, 0) +
      (-fderiv ℝ (Function.uncurry a) p) (0, 1) = 0 := by
    rintro ⟨x, y⟩
    have hx : HasDerivAt (fun t => b t y) (fderiv ℝ (Function.uncurry b) (x, y) (1, 0)) x :=
      (db (x, y)).hasFDerivAt.comp_hasDerivAt_of_eq x
        ((hasDerivAt_id x).prodMk (hasDerivAt_const x y)) rfl
    have hy : HasDerivAt (a x) (fderiv ℝ (Function.uncurry a) (x, y) (0, 1)) y :=
      (da (x, y)).hasFDerivAt.comp_hasDerivAt_of_eq y
        ((hasDerivAt_const y x).prodMk (hasDerivAt_id y)) rfl
    change fderiv ℝ (Function.uncurry b) (x, y) (1, 0) +
      -(fderiv ℝ (Function.uncurry a) (x, y) (0, 1)) = 0
    rw [← hx.deriv, ← hy.deriv, d, add_neg_cancel]
  have h := integral2_divergence_prod_of_hasFDerivAt (Function.uncurry b)
    (fun p => -Function.uncurry a p) (fderiv ℝ (Function.uncurry b))
    (fun p => -fderiv ℝ (Function.uncurry a) p) 0 0 1 1
    hb.continuous.continuousOn ha.continuous.neg.continuousOn
    (fun p _ => (db p).hasFDerivAt) (fun p _ => (da p).hasFDerivAt.neg)
    (by simp only [hz]; exact integrableOn_zero)
  have hc : Continuous (b 0) := hb.continuous.comp
    (show Continuous (fun y : ℝ => ((0 : ℝ), y)) from continuous_const.prodMk continuous_id)
  simp only [hz, Function.uncurry_apply_pair, pa, pb, sub_self, zero_add,
    intervalIntegral.integral_zero] at h
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const] at h
  simp only [sub_zero, one_smul] at h
  linarith [Real.pi_pos]

-- Completing squares gives the metric in the sheared Darboux frame.
set_option maxHeartbeats 800000 in
lemma jj_pos (p a : D) (ha : a ≠ 0) : 0 < omega a (jj p a) := by
  rw [show omega a (jj p a) =
    (a 0 - p 6 * a 4)^2 + (a 1)^2 + (a 2)^2 + (a 3)^2 +
    (a 4)^2 + (a 5 + p 6 * a 1)^2 + (a 6)^2 + (a 7)^2 by
      simp [omega, jj]
      ring]
  apply lt_of_le_of_ne (by positivity)
  intro h
  symm at h
  simp (disch := positivity) only [add_eq_zero_iff_of_nonneg, sq_eq_zero_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  simp only [h4, mul_zero, sub_zero] at h0
  simp only [h1, mul_zero, add_zero] at h5
  apply ha
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

set_option maxHeartbeats 1600000 in
lemma compatible : Compatible omega jj := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, jj_pos⟩
  · intro a
    constructor <;> intros <;> simp [omega, smul_eq_mul] <;> ring
  · intro a b
    unfold omega
    ring
  · intro a ha
    by_contra hn
    exact (jj_pos 0 a hn).ne' (ha _)
  · intro p
    constructor <;> intros <;> funext i <;> fin_cases i <;>
      simp [jj, smul_eq_mul] <;> ring
  · apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [Function.uncurry, jj] <;> fun_prop
  · intro p a
    funext i
    fin_cases i <;> simp [jj] <;> ring
  · intro p a b
    simp [omega, jj]
    ring
-- The (0,3) part of dF vanishes. Expand it in real coordinates at p.
-- Along the e6 direction J e5 varies, producing the undifferentiated
-- component F(e0,e2). All the terms containing derivatives of F cancel.
set_option maxHeartbeats 1000000 in
lemma obstruction (F : D → D →ₗ[ℝ] D →ₗ[ℝ] ℝ) (_alt : ∀ p a b, F p a b = -F p b a)
    (sm : ∀ a b, ContDiff ℝ ∞ (fun p => F p a b))
    (cl : ∀ p a b c, dr (fun q => F q b c) p a + dr (fun q => F q c a) p b +
      dr (fun q => F q a b) p c = 0)
    (inv : ∀ p a b, F p (jj p a) (jj p b) = F p a b)
    (p : D) (hp : p 6 = 0) : F p (e 0) (e 2) = 0 := by
  let a := e 6
  let b := e 5
  let c := e 3
  let A := e 7
  let B := -e 4
  let C := -e 2
  let T := fun u v w : D => dr (fun q => F q v w) p u
  have hd (u v w : D) :
      HasDerivAt (fun t : ℝ => F (p + t • u) v w) (T u v w) 0 :=
    ((sm v w).differentiable (by simp) p).hasFDerivAt.hasLineDerivAt u
  have ja (q : D) (_h : q 6 = 0) : jj q a = A := by
    funext i; fin_cases i <;> simp +decide [jj, a, A, e]
  have jb' (q : D) : jj q b = B - q 6 • e 0 := by
    funext i; fin_cases i <;> simp +decide [jj, b, B, e]
  have jb (q : D) (h : q 6 = 0) : jj q b = B := by simp [jb', h]
  have jc' (q : D) : jj q c = C := by
    funext i; fin_cases i <;> simp +decide [jj, c, C, e]
  have jc (q : D) (_h : q 6 = 0) : jj q c = C := jc' q
  have jA (q : D) (_h : q 6 = 0) : jj q A = -a := by
    funext i; fin_cases i <;> simp +decide [jj, a, A, e]
  have jB (q : D) (h : q 6 = 0) : jj q B = -b := by
    funext i; fin_cases i <;> simp +decide [jj, b, B, e, h]
  have jC (q : D) (_h : q 6 = 0) : jj q C = -c := by
    funext i; fin_cases i <;> simp +decide [jj, c, C, e]
  have same (d u v U V : D) (h : d 6 = 0)
      (hu : ∀ q : D, q 6 = 0 → jj q u = U) (hv : ∀ q : D, q 6 = 0 → jj q v = V) :
      T d U V = T d u v := by
    apply (hd d U V).unique
    apply (hd d u v).congr_of_eventuallyEq
    filter_upwards with t
    have ht : (p + t • d) 6 = 0 := by simp [hp, h]
    rw [← hu _ ht, ← hv _ ht, inv]
  have cross (d u v U V : D) (h : d 6 = 0)
      (hu : ∀ q : D, q 6 = 0 → jj q u = U) (hV : ∀ q : D, q 6 = 0 → jj q V = -v) :
      T d u V = -T d U v := by
    apply (hd d u V).unique
    apply (hd d U v).neg.congr_of_eventuallyEq
    filter_upwards with t
    have ht : (p + t • d) 6 = 0 := by simp [hp, h]
    rw [← inv _ u V, hu _ ht, hV _ ht, map_neg]; rfl
  have special : T a b c = T a B C + F p (e 0) (e 2) := by
    have hh := (hd a B C).add ((hasDerivAt_id' (0 : ℝ)).mul (hd a (e 0) (e 2)))
    simp only [zero_smul, add_zero, one_mul, zero_mul] at hh
    apply (hd a b c).unique
    apply hh.congr_of_eventuallyEq
    filter_upwards with t
    change F (p + t • a) b c = F (p + t • a) B C + t * F (p + t • a) (e 0) (e 2)
    rw [← inv _ b c, jb', jc', map_sub, map_smul]
    have ht : (p + t • a) 6 = t := by simp [hp, a, e]
    rw [ht]
    simp [C, sub_eq_add_neg]
  have cyc (u v w : D) : T u v w + T v w u + T w u v = 0 := cl p u v w
  have h₁ := same b c a C A (by simp +decide [b, e]) jc ja
  have h₂ := same c a b A B (by simp +decide [c, e]) ja jb
  have h₃ := cross A b c B C (by simp +decide [A, e]) jb jC
  have h₄ := cross B c a C A (by simp +decide [B, e]) jc jA
  have h₅ := cross C a b A B (by simp +decide [C, e]) ja jB
  linarith only [cyc a b c, cyc a B C, cyc A b C, cyc A B c, special, h₁, h₂, h₃, h₄, h₅]

lemma periodicJ (m n : ℤ) (p : D) : jj (shift m n p) = jj p := by
  funext a
  simp +decide [jj, shift, e]

lemma lineBundle : Bundle theta := by
  constructor
  · intro m n
    unfold theta
    fun_prop
  intro m n r s p
  refine ⟨r*n, ?_⟩
  simp +decide [theta, shift, e]
  ring

lemma angleD (m n : ℤ) (p a : D) : dr (theta m n) p a = 2 * Real.pi * m * a 2 := by
  have h := (hasFDerivAt_apply (𝕜 := ℝ) 2 p).const_mul (2 * Real.pi * m)
  unfold dr theta
  rw [h.fderiv]
  rfl

def u (p : D) := (-2 * Real.pi) * (p 0 * p 3)
def conn (p a : D) := (2 * Real.pi) * (p 0 * a 2 + p 3 * jj p a 0)

lemma du (p a : D) : dr u p a = (-2 * Real.pi) * (p 0 * a 3 + p 3 * a 0) := by
  have h := ((hasFDerivAt_apply (𝕜 := ℝ) 0 p).mul
    (hasFDerivAt_apply (𝕜 := ℝ) 3 p)).const_mul (-2 * Real.pi)
  exact congrArg (fun l : D →L[ℝ] ℝ => l a) h.fderiv

lemma frames : LocalFrames jj theta := by
  refine ⟨conn, u, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p
    constructor <;> intros <;> simp [conn, jj, smul_eq_mul] <;> ring
  · intro a
    simp [conn, jj]
    fun_prop
  · intro m n p a
    rw [angleD]
    simp +decide [conn, jj, shift, e]
    ring
  · unfold u
    fun_prop
  · intro p a
    rw [du, du]
    simp [conn, jj]
    ring

def plane (x y : ℝ) : D := x • e 0 + y • e 2

lemma noRep : ¬ Has11 jj theta := by
  rintro ⟨A₀, β, F, ⟨_, sa, ga⟩, _, sb, gb, alt, sf, _, cl, inv, curv⟩
  let A : Potential := fun p v => A₀ p v + β p v
  have sm (v : D) : ContDiff ℝ ∞ (fun p => A p v) := (sa v).add (sb v)
  have glue (m n : ℤ) (p v : D) : A (shift m n p) v = A p v + dr (theta m n) p v := by
    simp only [A, ga, gb]
    ring
  have smooth (v : D) : ContDiff ℝ ∞
      (Function.uncurry (fun x y => A (plane x y) v)) := by
    exact (sm v).comp (show ContDiff ℝ ∞ (fun p : ℝ × ℝ => plane p.1 p.2) by
      unfold plane
      fun_prop)
  apply period (fun x y => A (plane x y) (e 0)) (fun x y => A (plane x y) (e 2))
    (smooth _) (smooth _)
  · intro x
    rw [show plane x 1 = shift 0 1 (plane x 0) by simp [shift, plane], glue, angleD]
    simp
  · intro y
    rw [show plane 1 y = shift 1 0 (plane 0 y) by simp [shift, plane, add_comm], glue, angleD]
    simp [e]
  · intro x y
    have dx : HasDerivAt (fun t => plane t y) (e 0) x := by
      have h := ((hasDerivAt_id' x).smul_const (e 0)).add_const (y • e 2)
      rw [one_smul] at h
      exact h
    have dy : HasDerivAt (plane x) (e 2) y := by
      have h := ((hasDerivAt_id' y).smul_const (e 2)).const_add (x • e 0)
      rw [one_smul] at h
      exact h
    have h := curv (plane x y) (e 0) (e 2)
    rw [obstruction F alt sf cl inv _ (by simp +decide [plane, e]), mul_zero] at h
    have hx := ((sm (e 2)).differentiable (by simp) (plane x y)).hasFDerivAt.comp_hasDerivAt x dx
    have hy := ((sm (e 0)).differentiable (by simp) (plane x y)).hasFDerivAt.comp_hasDerivAt y dy
    exact hx.deriv.trans ((sub_eq_zero.mp h.symm).trans hy.deriv.symm)

end OMA.S_mo_159713.Torus

open OMA.S_mo_159713 OMA.S_mo_159713.Torus

theorem OMA.solution : type_of% @OMA.S_mo_159713.main := by
  refine ⟨?_, compatible, periodicJ, lineBundle, frames, noRep⟩
  intro E M _ _ _ _ _ _ _ _ B L
  exact AH.criterion B L
