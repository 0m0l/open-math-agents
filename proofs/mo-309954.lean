import OMAStatements.S_mo_309954
open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ContDiff Topology
open OMA.S_mo_309954
namespace OMA_Helpers
noncomputable section
variable {n : ℕ} {ψ : Euclidean n → ℝ≥0} {p Cp : ℝ}
variable {f : Euclidean n → ℝ}
def D (f : Euclidean n → ℝ) (z : Euclidean n) :=
  ∫ x, (f (x + z) - f x)^2

lemma diffInt (hf : Continuous f) (hs : HasCompactSupport f) (z : Euclidean n) :
    Integrable (fun x => (f (x + z) - f x)^2) := by
  have ht : HasCompactSupport (fun x => f (x + z)) :=
    hs.comp_homeomorph (Homeomorph.addRight z)
  exact (show Continuous (fun x => (f (x + z) - f x)^2) by fun_prop).integrable_of_hasCompactSupport
    ((ht.sub hs).comp_left (g := fun a : ℝ => a^2) (by simp))

lemma second (hf : Continuous f) (hs : HasCompactSupport f) (z : Euclidean n) :
    (∫ x, (2*f x - f (x+z) - f (x + -z))^2) = 4*D f z - D f (z+z) := by
  have aux (w : Euclidean n) : Integrable (fun x => (f (x + -z + w) - f (x + -z))^2) :=
    (diffInt hf hs w).comp_add_right _
  have aux' (w : Euclidean n) : (∫ x, (f (x + -z + w) - f (x + -z))^2) = D f w :=
    integral_add_right_eq_self (fun x => (f (x+w)-f x)^2) _
  calc
    _ = ∫ x, 2*(f (x+z)-f x)^2 + 2*(f (x + -z + z)-f (x + -z))^2 -
          (f (x + -z + (z+z))-f (x + -z))^2 := by
      congr 1
      ext x
      rw [← add_assoc (x + -z) z z, show x + -z + z = x by abel]; ring
    _ = _ := by
      rw [integral_sub, integral_add, integral_const_mul, integral_const_mul, aux', aux']
      · unfold D
        ring
      · exact (diffInt hf hs z).const_mul _
      · exact (aux z).const_mul _
      · exact ((diffInt hf hs z).const_mul 2).add ((aux z).const_mul 2)
      · exact aux _

def W (a d r m : ℝ) := m^a + (r^2)^d * m^(a*(1+d))
lemma form {a d r m : ℝ} (hm : 0 ≤ m) (ha : 0 < a) (hd : 0 < d) :
    W a d r m = m^a * (1+(r^2*m^a)^d) := by
  unfold W
  rw [Real.mul_rpow (sq_nonneg _) (Real.rpow_nonneg hm _), ← Real.rpow_mul hm,
    mul_add a, mul_one]
  by_cases h : m = 0
  · subst m
    rw [Real.zero_rpow ha.ne', Real.zero_rpow (by positivity : a + a*d ≠ 0)]
    ring
  rw [Real.rpow_add (lt_of_le_of_ne hm (Ne.symm h))]
  ring

lemma scalar {a d r m : ℝ} (hm : 0 ≤ m) (ha : 0 < a) (hd : 0 < d) (hd' : d ≤ 1)
    (hr : 0 < r) (cap : r^2*m^a ≤ 1) (x y z : ℝ) :
    W a d r m*x^2 ≤ W a d (2*r) m*((y^2+z^2)/2) +
      (1+4^d)/(4^d-1)/r^2*(2*x-y-z)^2 := by
  rw [form hm ha hd, form hm ha hd, show (2*r)^2*m^a = 4*(r^2*m^a) by ring,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by positivity)]
  let t := r^2*m^a
  let u := t^d
  let k := (4:ℝ)^d
  have ht : 0 ≤ t := by unfold t; positivity
  have hu : t ≤ u := by
    rcases ht.eq_or_lt with h|h
    · exact h.symm.trans_le (Real.rpow_nonneg ht _)
    simpa [u] using Real.rpow_le_rpow_of_exponent_ge h cap hd'
  have hu' : u ≤ 1 := Real.rpow_le_one ht cap hd.le
  have hk : 1 < k := Real.one_lt_rpow (by norm_num) hd
  have hk' : 0 < k-1 := by linarith
  change m^a*(1+u)*x^2 ≤ m^a*(1+k*u)*_ + (1+k)/(k-1)/r^2*_
  apply le_of_mul_le_mul_left _ (show 0 < r^2*(k-1) by positivity)
  field_simp
  rw [show r^2*(k-1)*m^a = t*(k-1) by unfold t; ring]
  have hu0 := ht.trans hu
  have hb : (1+u)^2 + t*(k-1)*(1+u) ≤ 4*(1+k) := by
    have h : t*(k-1)*(1+u) ≤ 1*(k-1)*2 := by gcongr; linarith
    nlinarith
  have h1 := mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg (2*x-y-z))
  have h2 := mul_nonneg (show 0 ≤ t*(k-1)*(1+k*u) by positivity) (sq_nonneg (y-z))
  have h3 := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hu)) (sq_nonneg ((k-1)*(y+z)))
  have h4 := sq_nonneg (t*(k-1)*(y+z)-(1+u)*(2*x-y-z))
  linarith only [h1,h2,h3,h4]

structure B (n : ℕ) where
  v : Euclidean n → ℝ
  meas : Measurable v
  pos : ∀ x, 0 ≤ v x
  C : ℝ
  le : ∀ x, v x ≤ C

variable {μ : Measure (Euclidean n)} [IsProbabilityMeasure μ]
lemma B.int (u : B n) {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {g : α → Euclidean n} (hg : Measurable g) :
    Integrable (fun x => u.v (g x)) ν :=
  Integrable.of_bound (u.meas.comp hg).aestronglyMeasurable u.C
    (Eventually.of_forall fun x => by simpa [Real.norm_of_nonneg (u.pos _)] using u.le (g x))

def B.pow (u : B n) (a : ℝ) (ha : 0 ≤ a) : B n where
  v x := u.v x ^ a
  meas := by have := u.meas; fun_prop
  pos _ := Real.rpow_nonneg (u.pos _) _
  C := u.C ^ a
  le _ := Real.rpow_le_rpow (u.pos _) (u.le _) ha

def B.av (u : B n) (μ : Measure (Euclidean n)) [IsProbabilityMeasure μ] (r : ℝ) : B n where
  v x := ∫ z, u.v (x + r • z) ∂μ
  meas := by
    exact (show Measurable (fun x : Euclidean n × Euclidean n => u.v (x.1 + r • x.2)) from
      u.meas.comp (by fun_prop)).stronglyMeasurable.integral_prod_right'.measurable
  pos _ := integral_nonneg fun _ => u.pos _
  C := u.C
  le x := by
    simpa using integral_mono (u.int (ν := μ) (g := fun z => x + r • z) (by fun_prop))
      (integrable_const u.C) (fun z => u.le _)

def B.wt (u : B n) {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (r : ℝ) : B n where
  v x := W a d r (u.v x)
  meas := by unfold W; have := u.meas; fun_prop
  pos x := by have := u.pos x; unfold W; positivity
  C := W a d r u.C
  le x := by
    have := u.pos x
    unfold W
    gcongr <;> exact u.le x

lemma jensen (u : B n) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (r : ℝ) (x : Euclidean n) :
    (∫ z, u.v (x+r • z)^a ∂μ) ≤ (u.av μ r).v x ^ a := by
  exact (Real.concaveOn_rpow ha ha').le_map_integral (continuousOn_id.rpow_const (fun _ _ => Or.inr ha)) isClosed_Ici
    (f := fun z => u.v (x+r • z)) (μ := μ) (Eventually.of_forall fun _ => u.pos _)
    (u.int (g := fun z => x+r • z) (by fun_prop)) ((u.pow a ha).int (g := fun z => x+r • z) (by fun_prop))

def Good (u : B n) (μ : Measure (Euclidean n)) [IsProbabilityMeasure μ] (a : ℝ) :=
  ∀ s : ℝ, s ≠ 0 → ∀ x, s^2 * (u.av μ s).v x ^ a ≤ 1/4

lemma goodAv {u : B n} {a : ℝ} (ha : 0 < a) (h : Good u μ a) (r : ℝ) :
    Good (u.av μ r) μ a := by
  intro s hs x
  have eq : ((u.av μ r).av μ s).v x = ∫ z, (u.av μ s).v (x+r • z) ∂μ := by
    change (∫ y, ∫ z, u.v (x+s • y+r • z) ∂μ ∂μ) = ∫ z, ∫ y, u.v (x+r • z+s • y) ∂μ ∂μ
    rw [integral_integral_swap]
    · congr 1; ext z; congr 1; ext y; rw [add_right_comm]
    · exact u.int (g := fun p : Euclidean n × Euclidean n => x+s • p.1+r • p.2) (by fun_prop)
  rw [eq]
  have sp := sq_pos_of_ne_zero hs
  have b (z) := (le_div_iff₀' sp).mpr (h s hs (x+r • z))
  have b' (z) := (Real.rpow_le_rpow_iff (by exact (u.av μ s).pos (x+r • z))
    (show 0 ≤ (1/4/s^2:ℝ)^(a⁻¹) by positivity) ha).mp (by
      rw [Real.rpow_inv_rpow (by positivity) ha.ne']; exact b z)
  have l := integral_mono ((u.av μ s).int (ν := μ) (g := fun z => x+r • z) (by fun_prop))
    (integrable_const _) b'
  simp only [integral_const, probReal_univ, one_smul] at l
  apply (le_div_iff₀' sp).mp
  have L := Real.rpow_le_rpow (integral_nonneg (fun z => (u.av μ s).pos (x+r • z))) l ha.le
  rwa [Real.rpow_inv_rpow (by positivity) ha.ne'] at L

lemma wtAv (u : B n) {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (had : a*(1+d) ≤ 1)
    (r s : ℝ) (x : Euclidean n) :
    ((u.wt ha hd r).av μ s).v x ≤ ((u.av μ s).wt ha hd r).v x := by
  change (∫ z, u.v (x+s • z)^a + (r^2)^d*u.v (x+s • z)^(a*(1+d)) ∂μ) ≤ _
  rw [integral_add, integral_const_mul]
  · exact add_le_add (jensen u ha.le (by nlinarith) s x)
      (mul_le_mul_of_nonneg_left (jensen u (by positivity) had s x) (by positivity))
  · exact (u.pow a ha.le).int (g := fun z => x+s • z) (by fun_prop)
  · exact ((u.pow (a*(1+d)) (by positivity)).int (g := fun z => x+s • z) (by fun_prop)).const_mul _

def J (u : B n) (f : Euclidean n → ℝ) := ∫ x, u.v x * f x^2

lemma B.prodInt (u : B n) {g : Euclidean n → ℝ} (hg : Integrable g) :
    Integrable (fun x => u.v x * g x) := by
  refine (hg.norm.const_mul u.C).mono' (u.meas.aestronglyMeasurable.mul hg.1) ?_
  exact Eventually.of_forall fun x => by
    rw [norm_mul, Real.norm_of_nonneg (u.pos x)]
    exact mul_le_mul_of_nonneg_right (u.le x) (norm_nonneg _)

lemma fsq (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun x => f x ^ 2) :=
  (show Continuous (fun x => f x ^ 2) by fun_prop).integrable_of_hasCompactSupport (hs.comp_left (g := fun a : ℝ => a^2) (by simp))

def T (u : B n) (f : Euclidean n → ℝ) (z : Euclidean n) :=
  ∫ x, u.v x * f (x+z)^2

lemma shift (u : B n) (hf : Continuous f) (hs : HasCompactSupport f) (s : ℝ) :
    Integrable (fun z => T u f (s • z)) μ ∧
    (∫ z, T u f (s • z) ∂μ) = J (u.av μ (-s)) f := by
  have eq (z : Euclidean n) : T u f (s • z) =
      ∫ x, u.v (x+(-s) • z) * f x^2 := by
    rw [← integral_add_right_eq_self (fun x => u.v (x+(-s) • z)*f x^2) (s • z)]
    simp [T, neg_smul]
  let g (x : Euclidean n × Euclidean n) := u.v (x.2+(-s) • x.1) * f x.2^2
  have hi : Integrable g (μ.prod volume) := by
    have H := (fsq hf hs).norm.comp_snd (μ := μ)
    refine (H.const_mul u.C).mono' ?_ (Eventually.of_forall fun x => ?_)
    · apply Measurable.aestronglyMeasurable; unfold g; have := u.meas; fun_prop
    · unfold g
      rw [norm_mul, Real.norm_of_nonneg (u.pos _)]
      exact mul_le_mul_of_nonneg_right (u.le _) (norm_nonneg _)
  simp_rw [eq]
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [integral_integral_swap]; rotate_left; · exact hi
  simp_rw [integral_mul_const]
  rfl

def K (d : ℝ) : ℝ := (1+4^d)/(4^d-1)
lemma kp {d : ℝ} (hd : 0 < d) : 0 < K d :=
  div_pos (by positivity) (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hd))

lemma step (hf : Continuous f) (hs : HasCompactSupport f)
    {a d r : ℝ} (ha : 0 < a) (hd : 0 < d) (hd' : d ≤ 1) (hr : 0 < r)
    (u : B n) (cap : ∀ x, r^2*u.v x^a ≤ 1) (z : Euclidean n) :
    J (u.wt ha hd r) f ≤
      (T (u.wt ha hd (2*r)) f z + T (u.wt ha hd (2*r)) f (-z))/2 +
      K d/r^2*(4*D f z - D f (z+z)) := by
  let w := u.wt ha hd (2*r)
  have ht (y : Euclidean n) : Integrable (fun x => w.v x * f (x+y)^2) :=
    w.prodInt ((fsq hf hs).comp_add_right y)
  have hi : Integrable (fun x => (2*f x - f (x+z) - f (x + -z))^2) := by
    have H (y : Euclidean n) : HasCompactSupport (fun x => f (x+y)) :=
      hs.comp_homeomorph (Homeomorph.addRight y)
    apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
    exact (((hs.comp_left (g := fun a : ℝ => 2*a) (by simp)).sub (H z)).sub (H (-z))).comp_left (g := fun a : ℝ => a^2) (by simp)
  rw [← second hf hs]
  unfold T
  erw [← integral_add (ht z) (ht (-z)), ← integral_div, ← integral_const_mul,
    ← integral_add (((ht z).add (ht (-z))).div_const 2) (hi.const_mul (K d/r^2))]
  refine integral_mono ((u.wt ha hd r).prodInt (fsq hf hs))
    ((((ht z).add (ht (-z))).div_const 2).add (hi.const_mul (K d/r^2))) fun x => ?_
  simpa only [Pi.add_apply, ← mul_add, mul_div_assoc, w, B.wt, K] using
    scalar (u.pos x) ha hd hd' hr (cap x) (f x) (f (x+z)) (f (x + -z))

def E (μ : Measure (Euclidean n)) (f : Euclidean n → ℝ) (r : ℝ) :=
  ∫ z, D f (r • z) ∂μ

lemma iterate (hf : Continuous f) (hs : HasCompactSupport f)
    (hi : ∀ r : ℝ, Integrable (fun z => D f (r • z)) μ)
    {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (hd' : d ≤ 1) (had : a*(1+d) ≤ 1)
    (k : ℕ) (u : B n) (hu : Good u μ a) (r : ℝ) (hr : 0 < r)
    (cap : ∀ x, r^2*u.v x^a ≤ 1) :
    J (u.wt ha hd r) f ≤ 4*K d/r^2*E μ f r + 2/(2^k*r)^2*(∫ x, f x^2) := by
  induction k generalizing u r with
  | zero =>
    simp only [pow_zero, one_mul]
    have he : 0 ≤ E μ f r := integral_nonneg fun z => integral_nonneg fun x => sq_nonneg _
    have := kp hd
    apply le_add_of_nonneg_of_le (by positivity)
    rw [← integral_const_mul]
    refine integral_mono ((u.wt ha hd r).prodInt (fsq hf hs)) ((fsq hf hs).const_mul _) fun x =>
      mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    change W a d r (u.v x) ≤ _
    rw [form (u.pos x) ha hd, le_div_iff₀' (by positivity), ← mul_assoc]
    have := u.pos x
    exact (mul_le_mul (cap x) (add_le_add_right (Real.rpow_le_one (by positivity) (cap x) hd.le) 1)
      (by positivity) zero_le_one).trans (by norm_num)
  | succ k ih =>
    let w := u.wt ha hd (2*r)
    have h (s : ℝ) (h2 : s^2 = r^2) :
        J (w.av μ s) f ≤ 4*K d/(2*r)^2*E μ f (2*r) + 2/(2^k.succ*r)^2*(∫ x, f x^2) := by
      rw [pow_succ (2:ℝ) k, mul_assoc (2^k : ℝ)]
      refine le_trans ?_ (ih (u.av μ s) (goodAv ha hu s) (2*r) (by positivity) ?_)
      · exact integral_mono ((w.av μ s).prodInt (fsq hf hs))
          (((u.av μ s).wt ha hd (2*r)).prodInt (fsq hf hs)) fun x =>
            mul_le_mul_of_nonneg_right (wtAv u ha hd had _ _ _) (sq_nonneg _)
      · intro x
        have l := hu s (by intro e; rw [e] at h2; nlinarith) x
        rw [h2] at l
        linarith
    obtain ⟨i₁,e₁⟩ := shift (μ := μ) w hf hs r
    obtain ⟨i₂,e₂⟩ := shift (μ := μ) w hf hs (-r)
    have L := integral_mono (integrable_const (μ := μ) (J (u.wt ha hd r) f))
      (((i₁.add i₂).div_const 2).add ((((hi r).const_mul 4).sub (hi (2*r))).const_mul (K d/r^2)))
      (fun z => by
        simpa only [Pi.add_apply, Pi.sub_apply, neg_smul, mul_smul, two_smul, w] using
          step hf hs ha hd hd' hr u cap (r • z))
    erw [integral_const, probReal_univ, one_smul,
      integral_add ((i₁.add i₂).div_const 2) ((((hi r).const_mul 4).sub (hi (2*r))).const_mul (K d/r^2)),
      integral_div, integral_add i₁ i₂, integral_const_mul, integral_sub ((hi r).const_mul 4) (hi (2*r)),
      integral_const_mul, e₁,e₂] at L
    have eq : 4*K d/(2*r)^2 = K d/r^2 := by field_simp; ring
    have l := h (-r) (by ring)
    have m := h (- -r) (by ring)
    rw [eq] at l m
    unfold E at *
    apply L.trans
    rw [show 4*K d/r^2 = 4*(K d/r^2) by ring, ← Nat.succ_eq_add_one]
    linarith only [l,m]

def G (f : Euclidean n → ℝ) (x : Euclidean n) := ‖fderiv ℝ f x‖^2

lemma gi (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) : Integrable (G f) :=
  fsq (hf.continuous_fderiv (by simp)).norm (hs.fderiv ℝ).norm

set_option maxHeartbeats 800000 in
lemma energy (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (z : Euclidean n) :
    D f z ≤ ‖z‖^2 * ∫ x, G f x := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  have : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  have hc := hf.continuous_fderiv (by simp)
  have h (x : Euclidean n) :
      (f (x+z)-f x)^2 ≤ ‖z‖^2 * ∫ t, G f (x+t • z) ∂ν := by
    let g (t : ℝ) := fderiv ℝ f (x+t • z) z
    have cg : Continuous g := by unfold g; fun_prop
    have der (t : ℝ) : HasDerivAt (fun s : ℝ => f (x+s • z)) (g t) t := by
      have hh : HasDerivAt (fun s : ℝ => x+s • z) z t := by
        simpa using (((hasDerivAt_id' t).smul_const z).const_add x)
      exact ((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t hh
    have eq : (∫ t, g t ∂ν) = f (x+z)-f x := by
      simpa [intervalIntegral.integral_of_le zero_le_one, ν] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
          (fun t _ => der t) (cg.intervalIntegrable _ _)
    let b := f (x+z)-f x
    have ig : Integrable g ν := cg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have iG : Integrable (fun t : ℝ => G f (x+t • z)) ν :=
      (show Continuous (fun t : ℝ => G f (x+t • z)) by unfold G; fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have l := integral_mono ((ig.const_mul (2*b)).sub (integrable_const (b^2)))
      (iG.const_mul (‖z‖^2)) (fun t => by
        have hh : |g t| ≤ ‖fderiv ℝ f (x+t • z)‖ * ‖z‖ :=
          (fderiv ℝ f (x+t • z)).le_opNorm z
        have hh' := pow_le_pow_left₀ (abs_nonneg _) hh 2
        rw [sq_abs,mul_pow] at hh'
        simp only [Pi.sub_apply,G]
        nlinarith [sq_nonneg (b-g t)])
    erw [integral_sub (ig.const_mul _) (integrable_const _), integral_const_mul, eq,
      integral_const, probReal_univ, one_smul, integral_const_mul] at l
    unfold b at l
    linarith
  have ii : Integrable (fun p : Euclidean n × ℝ => G f (p.1+p.2 • z)) (volume.prod ν) := by
    rw [integrable_prod_iff' (by apply Continuous.aestronglyMeasurable; unfold G; fun_prop)]
    refine ⟨Eventually.of_forall fun t => (gi hf hs).comp_add_right (t • z), ?_⟩
    simp_rw [integral_add_right_eq_self (fun x => ‖G f x‖)]
    exact integrable_const _
  refine (integral_mono (diffInt hf.continuous hs z) (ii.integral_prod_left.const_mul _) h).trans_eq ?_
  rw [integral_const_mul, integral_integral_swap ii]
  simp_rw [integral_add_right_eq_self (G f)]
  simp

lemma bounded (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (hm : ∀ᵐ z ∂μ, ‖z‖ ≤ 1) {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (hd' : d ≤ 1)
    (had : a*(1+d) ≤ 1) (u : B n) (hu : Good u μ a) :
    J (u.pow a ha.le) f ≤ 4*K d*(∫ x, G f x) := by
  have gn : 0 ≤ ∫ x, G f x := integral_nonneg fun x => sq_nonneg _
  have bound (r : ℝ) : ∀ᵐ z ∂μ, D f (r • z) ≤ r^2*(∫ x, G f x) := by
    filter_upwards [hm] with z hz
    refine (energy hf hs _).trans (mul_le_mul_of_nonneg_right ?_ gn)
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
  have hi (r : ℝ) : Integrable (fun z => D f (r • z)) μ := by
    refine Integrable.of_bound ?_ (r^2*(∫ x, G f x)) ((bound r).mono fun z h => ?_)
    · exact (show Continuous (fun p : Euclidean n × Euclidean n => (f (p.2+r • p.1)-f p.2)^2)
        by have := hf.continuous; fun_prop).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · rwa [Real.norm_of_nonneg (show 0 ≤ D f (r • z) from integral_nonneg fun _ => sq_nonneg _)]
  have cp : 0 ≤ u.C := (u.pos 0).trans (u.le 0)
  let r := (1+u.C^a)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have cap (x) : r^2*u.v x^a ≤ 1 := by
    have := Real.rpow_le_rpow (u.pos x) (u.le x) ha.le
    unfold r
    rw [inv_pow, inv_mul_le_iff₀ (by positivity)]
    nlinarith [Real.rpow_nonneg cp a]
  have H (k : ℕ) := iterate hf.continuous hs hi ha hd hd' had k u hu r hr cap
  have lim := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).atTop_mul_const hr)
  have L := le_of_tendsto_of_tendsto tendsto_const_nhds
    ((tendsto_const_nhds (x := 4*K d/r^2*E μ f r)).add (((tendsto_const_nhds (x := (2:ℝ))).div_atTop lim).mul_const (∫ x, f x^2))) (Eventually.of_forall H)
  rw [zero_mul, add_zero] at L
  have he : E μ f r ≤ r^2*(∫ x, G f x) := by
    simpa [E] using integral_mono_ae (hi r) (integrable_const _) (bound r)
  have := kp hd
  refine le_trans ?_ (L.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by field_simp)))
  refine integral_mono ((u.pow a ha.le).prodInt (fsq hf.continuous hs))
    ((u.wt ha hd r).prodInt (fsq hf.continuous hs)) fun x =>
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ?_) (sq_nonneg _)
  have := u.pos x
  positivity

def V (n : ℕ) := volume (ball (0 : Euclidean n) 1)
lemma vp (n : ℕ) : V n ≠ 0 := (measure_ball_pos _ _ zero_lt_one).ne'
lemma vf (n : ℕ) : V n ≠ ⊤ := measure_ball_ne_top
def P (n : ℕ) : Measure (Euclidean n) := (V n)⁻¹ • volume.restrict (ball 0 1)
lemma prob (n : ℕ) : IsProbabilityMeasure (P n) := by
  constructor
  simp [P, Measure.smul_apply]
  exact ENNReal.inv_mul_cancel (vp n) (vf n)
lemma supportP (n : ℕ) : ∀ᵐ z ∂P n, ‖z‖ ≤ 1 := by
  apply Measure.ae_smul_measure
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  exact le_of_lt (by simpa using hz)

lemma push (x : Euclidean n) {s : ℝ} (hs : s ≠ 0) :
    (P n).map (fun z => x+s • z) = (volume (ball x |s|))⁻¹ • volume.restrict (ball x |s|) := by
  have eq : ball (0 : Euclidean n) 1 = (fun z => x+s • z) ⁻¹' ball x |s| := by
    ext z
    simp [mem_ball, dist_eq_norm, norm_smul, mul_lt_iff_lt_one_right (abs_pos.mpr hs)]
  have mp : ∃ c : ℝ≥0∞, (P n).map (fun z => x+s • z) = c • volume.restrict (ball x |s|) := by
    unfold P
    rw [Measure.map_smul, eq, ← Measure.restrict_map (by fun_prop) measurableSet_ball]
    rw [show (fun z : Euclidean n => x+s • z) = (fun y => x+y) ∘ (fun z => s • z) by rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), Measure.map_addHaar_smul volume hs,
      Measure.map_smul, (measurePreserving_add_left volume x).map_eq, Measure.restrict_smul, smul_smul]
    exact ⟨_,rfl⟩
  obtain ⟨c,hc⟩ := mp
  have := prob n
  have ht := congrArg (fun m : Measure (Euclidean n) => m univ) hc
  simp [Measure.map_apply (by fun_prop : Measurable (fun z => x+s • z)), Measure.smul_apply] at ht
  have H := congrArg (fun y : ℝ≥0∞ => y * (volume (ball x |s|))⁻¹) ht
  simp only [one_mul, mul_assoc, ENNReal.mul_inv_cancel
    (measure_ball_pos volume x (abs_pos.mpr hs)).ne' measure_ball_ne_top, mul_one] at H
  rw [hc,H]

def A (n : ℕ) (Cp : ℝ) := 4 * (Cp * (V n).toReal ^ (-(2:ℝ)/n))
lemma ap (n : ℕ) (hp : 0 < Cp) : 0 < A n Cp := by
  have := ENNReal.toReal_pos (vp n) (vf n)
  unfold A
  positivity

lemma vol (hn : 0 < n) (x : Euclidean n) {s : ℝ} (hs : s ≠ 0) :
    s^2 * (volume (ball x |s|)).toReal ^ (-(2:ℝ)/n) = (V n).toReal ^ (-(2:ℝ)/n) := by
  rw [Measure.addHaar_ball_of_pos volume x (abs_pos.mpr hs), finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    Real.mul_rpow (by positivity) ENNReal.toReal_nonneg, ← Real.rpow_natCast_mul (abs_nonneg s),
    show (n:ℝ)*(-2/n) = -2 by field_simp, Real.rpow_neg (abs_nonneg _), Real.rpow_two, sq_abs,
    ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs), one_mul]
  rfl

lemma good (hn : 0 < n) (hp : 1 < p) (hc : 0 < Cp) (hb : HasBallBound ψ p Cp)
    (u : B n) (h : ∀ x, A n Cp ^ p * u.v x ≤ (ψ x : ℝ)^p) [IsProbabilityMeasure (P n)] :
    Good u (P n) (1/p) := by
  intro s hs x
  have pp : 0 < p := by linarith
  have aa := ap n hc
  have le : ENNReal.ofReal (A n Cp ^ p * (u.av (P n) s).v x) ≤
      (∫⁻ y in ball x |s|, (ψ y : ℝ≥0∞)^p) / volume (ball x |s|) := by
    change ENNReal.ofReal (A n Cp ^ p * ∫ z, u.v (x+s • z) ∂P n) ≤ _
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
      ((u.int (g := fun z => x+s • z) (by fun_prop)).const_mul _)
      (Eventually.of_forall fun z => mul_nonneg (by positivity) (u.pos _))]
    rw [← lintegral_map (f := fun y => ENNReal.ofReal (A n Cp ^ p * u.v y))
      (by have := u.meas; fun_prop) (by fun_prop : Measurable (fun z => x+s • z)),
      push x hs, lintegral_smul_measure, div_eq_mul_inv, mul_comm _ (volume (ball x |s|))⁻¹]
    apply mul_le_mul_right
    apply lintegral_mono
    intro y
    simpa [← ENNReal.ofReal_rpow_of_nonneg (ψ y).coe_nonneg pp.le] using ENNReal.ofReal_le_ofReal (h y)
  have L := (ENNReal.rpow_le_rpow le (by positivity : 0 ≤ 1/p)).trans (hb x |s| (abs_pos.mpr hs))
  have top : ENNReal.ofReal Cp * volume (ball x |s|) ^ (-(2:ℝ)/n) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_ne_zero
      (measure_ball_pos volume x (abs_pos.mpr hs)).ne' measure_ball_ne_top)
  have H := ENNReal.toReal_mono top L
  have nn := (u.av (P n) s).pos x
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hc.le, ← ENNReal.toReal_rpow, Real.mul_rpow (by positivity) nn,
    ← Real.rpow_mul aa.le, mul_one_div_cancel pp.ne', Real.rpow_one] at H
  apply le_of_mul_le_mul_left _ aa
  calc
    _ = s^2*(A n Cp * (u.av (P n) s).v x ^ (1/p)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left H (sq_nonneg s)
    _ = _ := by rw [mul_left_comm, vol hn x hs]; unfold A; ring

lemma truncBound (hn : 0 < n) (hp : 1 < p) (hc : 0 < Cp) (hb : HasBallBound ψ p Cp)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (had : 1/p*(1+d) ≤ 1)
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (w : B n) (hw : ∀ x, w.v x ≤ ψ x) :
    (∫⁻ x, ENNReal.ofReal (‖f x‖^2) * ENNReal.ofReal (w.v x)) ≤
      ENNReal.ofReal (A n Cp * (4*K d)) * ∫⁻ x, ENNReal.ofReal (G f x) := by
  have pp : 0 < p := by linarith
  have aa := ap n hc
  have := prob n
  let v : B n := ⟨fun x => w.v x / A n Cp, w.meas.div_const _,
    fun x => div_nonneg (w.pos x) aa.le, w.C / A n Cp, fun x => div_le_div_of_nonneg_right (w.le x) aa.le⟩
  let u := v.pow p pp.le
  have hu : Good u (P n) (1/p) := by
    apply good hn hp hc hb
    intro x
    change A n Cp ^ p * (w.v x / A n Cp)^p ≤ _
    rw [← Real.mul_rpow aa.le (div_nonneg (w.pos x) aa.le), mul_div_cancel₀ _ aa.ne']
    exact Real.rpow_le_rpow (w.pos x) (hw x) pp.le
  have H := bounded hf hs (supportP n) (by positivity : 0 < 1/p) hd hd' had u hu
  have L : J w f ≤ A n Cp * (4*K d) * ∫ x, G f x := by
    rw [mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left H aa.le)
    unfold J
    rw [← integral_const_mul]
    apply le_of_eq
    congr 1
    ext x
    change w.v x * f x^2 = A n Cp * ((v.v x ^ p) ^ (1/p) * f x^2)
    rw [← Real.rpow_mul (v.pos x), mul_one_div_cancel pp.ne', Real.rpow_one, ← mul_assoc]
    simp [v, mul_div_cancel₀ _ aa.ne']
  have := kp hd
  rw [← ofReal_integral_eq_lintegral_ofReal (gi hf hs) (Eventually.of_forall fun x => sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal L)
  unfold J
  rw [ofReal_integral_eq_lintegral_ofReal (w.prodInt (fsq hf.continuous hs))
    (Eventually.of_forall fun x => mul_nonneg (w.pos x) (sq_nonneg _))]
  exact lintegral_mono fun x => by
    simp [Real.norm_eq_abs, sq_abs, ENNReal.ofReal_mul (sq_nonneg _), mul_comm]

end
end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_309954.main := by
  intro n hn ψ hm p Cp hp hc hb
  let d := min 1 (p-1)
  have hd : 0 < d := lt_min one_pos (by linarith)
  have had : 1/p*(1+d) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < p)]
    linarith [show d ≤ p-1 from min_le_right _ _]
  have := kp hd
  have := ap n hc
  refine ⟨A n Cp * (4*K d), by positivity, ?_⟩
  intro f hf hs
  let w (k : ℕ) : B n := ⟨fun x => min (ψ x : ℝ) k, by fun_prop,
    fun x => by positivity, k, fun x => min_le_right _ _⟩
  let F (k : ℕ) (x : Euclidean n) := ENNReal.ofReal (‖f x‖^2) * ENNReal.ofReal ((w k).v x)
  have eq (x) : ENNReal.ofReal (‖f x‖^2) * (ψ x : ℝ≥0∞) = ⨆ k, F k x := by
    obtain ⟨k,hk⟩ := exists_nat_ge (ψ x : ℝ)
    apply le_antisymm
    · exact le_iSup_of_le k (by dsimp only [F,w]; rw [min_eq_left hk]; simp)
    · refine iSup_le fun i => mul_le_mul_right ?_ _
      simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal (min_le_left (ψ x : ℝ) (i:ℝ))
  simp_rw [eq]
  rw [lintegral_iSup]
  · exact iSup_le fun k => truncBound hn hp hc hb hd (min_le_left _ _) had hf hs (w k)
      (fun x => min_le_left _ _)
  · intro k
    unfold F
    have := hf.continuous
    have := (w k).meas
    fun_prop
  · intro i j hij x
    unfold F w
    dsimp
    gcongr
