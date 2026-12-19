import OMAStatements.S_mo_458947

/-!
This proof uses a discrete forward and backward product estimate.
For context on time reversal in crossing bounds, see the Lyons–Zheng
decomposition and its use by E. P. Hsu and G. Qin in *Volume growth
and escape rate of Brownian motion on a complete Riemannian manifold*
(https://sites.math.northwestern.edu/~ehsu/Volume%20and%20Escape%20Rate.pdf).
Here the two products are built directly from Gaussian transitions.

On a mesh, clip differences of the intrinsic distance function to the
Euclidean step length. This preserves antisymmetry. The forward and
backward exponential normalizing factors at the same point have a small
product by the cosh estimate. After multiplying along the mesh only two
unpaired factors remain. A Gaussian weight on the final point makes the
backward expectation finite and gives control independent of the starting
position. The argument works on intervals whose starting time is at least
their duration. Dyadic chaining then handles all times down to zero.

On continuous path segments inside the domain, sufficiently fine
meshes see the true differences, so the clipped sum telescopes.
This avoids analytic assumptions on either the boundary or the cut locus.
-/

open MeasureTheory Set Filter Real
open scoped ENNReal Topology

namespace OMA.S_mo_458947

-- Gaussian integrals and a quadratic exponential envelope.
section

variable {d : ℕ} {h a b : ℝ}

lemma peak_pos (d : ℕ) (hh : 0 < h) : 0 < peak d h := by
  unfold peak
  positivity

lemma heat_pos (hh : 0 < h) (x y : E d) : 0 < heat h x y :=
  mul_pos (peak_pos d hh) (exp_pos _)

lemma heat_meas (d : ℕ) (h : ℝ) :
    Measurable (Function.uncurry (heat (d := d) h)) := by
  unfold Function.uncurry heat
  fun_prop

lemma int_gauss (x : E d) (hh : 0 < h) :
    (∫ y, exp (-(dist x y)^2 / (2*h))) = (2 * π * h) ^ ((d : ℝ) / 2) := by
  have h' := GaussianFourier.integral_rexp_neg_mul_sq_norm
    (V := E d) (b := (2*h)⁻¹) (by positivity)
  rw [← integral_sub_left_eq_self _ volume x] at h'
  simpa [E, dist_eq_norm, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h'

lemma finite_gauss (x : E d) (hh : 0 < h) :
    Integrable (fun y => exp (-(dist x y)^2 / (2*h))) volume := by
  by_contra hn
  have hz := int_gauss x hh
  rw [integral_undef hn] at hz
  exact (ne_of_lt (by positivity : 0 < (2 * π * h) ^ ((d : ℝ) / 2))) hz

lemma mass_ratio (x : E d) (ha : 0 < a) (hb : 0 < b) :
    peak d a * (∫ y, exp (-(dist x y)^2 / (2*b))) = (b / a) ^ ((d : ℝ) / 2) := by
  rw [int_gauss x hb, peak, neg_div, rpow_neg (by positivity), inv_mul_eq_div,
    ← Real.div_rpow (by positivity) (by positivity)]
  congr 1
  field_simp

lemma mass_bound (x : E d) (ha : 0 < a) (hb : 0 < b) (hle : b ≤ 4 * a) :
    peak d a * (∫ y, exp (-(dist x y)^2 / (2*b))) ≤ 2^d := by
  rw [mass_ratio x ha hb]
  calc
    _ ≤ (4 : ℝ)^((d : ℝ)/2) :=
      Real.rpow_le_rpow (by positivity) ((div_le_iff₀ ha).mpr hle) (by positivity)
    _ = (2:ℝ)^d := by
      rw [show (4:ℝ) = (2:ℝ)^(2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
        mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0), Real.rpow_natCast]

lemma exp_envelope (x : E d) (hh : 0 < h) {θ : ℝ} (hs : θ^2*h ≤ 1/2) :
    Integrable (fun y => heat h x y * exp (θ^2 * dist x y ^ 2 / 2)) volume ∧
    (∫ y, heat h x y * exp (θ^2 * dist x y ^ 2 / 2)) ≤ exp (d * θ^2 * h) := by
  let t := θ^2*h
  have ht : 0 ≤ t := by unfold t; positivity
  have hp : 0 < 1-t := by change t ≤ 1/2 at hs; linarith
  have hpos : 0 < h/(1-t) := by positivity
  have he : (fun y => heat h x y * exp (θ^2 * dist x y ^ 2 / 2)) =
      fun y => peak d h * exp (-(dist x y)^2 / (2*(h/(1-t)))) := by
    ext y
    rw [heat, mul_assoc, ← exp_add]
    congr 2
    field_simp
    unfold t
    ring
  rw [he]
  refine ⟨(finite_gauss x hpos).const_mul _, ?_⟩
  rw [integral_const_mul, mass_ratio x hh hpos,
    show h / (1-t) / h = (1-t)⁻¹ by field_simp,
    rpow_def_of_pos (by positivity), exp_le_exp]
  have hl : log (1-t)⁻¹ ≤ 2*t := by
    apply (Real.log_le_sub_one_of_pos (by positivity)).trans
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hp]
    change t ≤ 1/2 at hs
    nlinarith
  apply (mul_le_mul_of_nonneg_right hl (show 0 ≤ (d:ℝ)/2 by positivity)).trans
  unfold t
  exact le_of_eq (by ring)

end

-- Antisymmetric clipped increments and the paired normalization bound.
section

variable {d : ℕ} {f : E d → ℝ} {h θ : ℝ}

noncomputable def clip (f : E d → ℝ) (x y : E d) :=
  max (-dist x y) (min (dist x y) (f y - f x))

lemma clip_flip (f : E d → ℝ) (x y : E d) : clip f y x = -clip f x y := by
  unfold clip
  rw [dist_comm y x]
  have : 0 ≤ dist x y := dist_nonneg
  rcases le_total (f y - f x) (-dist x y) with hl|hl
  · rw [min_eq_left (by linarith), max_eq_right (by linarith),
      min_eq_right (by linarith), max_eq_left hl]
    ring
  rcases le_total (dist x y) (f y - f x) with hr|hr
  · rw [min_eq_right (by linarith), max_eq_left (by linarith), min_eq_left hr,
      max_eq_right (by linarith)]
  rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_right hr,
    max_eq_right hl]
  ring

lemma clip_bound (f : E d → ℝ) (x y : E d) : |clip f x y| ≤ dist x y := by
  have : 0 ≤ dist x y := dist_nonneg
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma clip_meas (hf : Measurable f) : Measurable (Function.uncurry (clip f)) := by
  unfold Function.uncurry clip
  fun_prop

noncomputable def tilted (f : E d → ℝ) (h θ : ℝ) (x y : E d) :=
  heat h x y * exp (θ * clip f x y)

noncomputable def normal (f : E d → ℝ) (h θ : ℝ) (x : E d) :=
  ∫ y, tilted f h θ x y

lemma tilted_pos (f : E d → ℝ) (hh : 0 < h) (θ : ℝ) (x y : E d) :
    0 < tilted f h θ x y := mul_pos (heat_pos hh x y) (exp_pos _)

lemma tilted_meas (hf : Measurable f) (h θ : ℝ) :
    Measurable (Function.uncurry (tilted f h θ)) :=
  (heat_meas d h).mul (measurable_const.mul (clip_meas hf)).exp

lemma normal_meas (hf : Measurable f) (h θ : ℝ) : Measurable (normal f h θ) :=
  (tilted_meas hf h θ).stronglyMeasurable.integral_prod_right.measurable

lemma tilted_sum (f : E d → ℝ) (hh : 0 < h) (θ : ℝ) (x y : E d) :
    tilted f h θ x y + tilted f h (-θ) x y ≤
      2 * (heat h x y * exp (θ^2 * dist x y ^ 2 / 2)) := by
  have hq : clip f x y ^ 2 ≤ dist x y ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (clip_bound f x y) 2
  have hc := Real.cosh_le_exp_half_sq (θ * clip f x y)
  rw [Real.cosh_eq, mul_pow] at hc
  unfold tilted
  rw [neg_mul, ← mul_add, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (heat_pos hh x y).le
  have hm : exp (θ^2 * clip f x y ^ 2 / 2) ≤ exp (θ^2 * dist x y ^ 2 / 2) := by
    gcongr
  linarith

lemma tilted_finite (hf : Measurable f) (hh : 0 < h) (hs : θ^2 * h ≤ 1/2) (x : E d) :
    Integrable (tilted f h θ x) volume := by
  apply ((exp_envelope x hh hs).1.const_mul (2 : ℝ)).mono'
  · exact ((tilted_meas hf h θ).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_of_nonneg (tilted_pos f hh θ x y).le]
  exact (le_add_of_nonneg_right (tilted_pos f hh (-θ) x y).le).trans (tilted_sum f hh θ x y)

lemma normal_pos (hf : Measurable f) (hh : 0 < h) (hs : θ^2 * h ≤ 1/2) (x : E d) :
    0 < normal f h θ x := by
  apply (integral_pos_iff_support_of_nonneg (fun y => (tilted_pos f hh θ x y).le)
    (tilted_finite hf hh hs x)).mpr
  have hu : Function.support (tilted f h θ x) = univ :=
    eq_univ_of_forall fun y => (tilted_pos f hh θ x y).ne'
  rw [hu]
  exact isOpen_univ.measure_pos _ univ_nonempty

lemma normal_sum (hf : Measurable f) (hh : 0 < h) (hs : θ^2 * h ≤ 1/2) (x : E d) :
    normal f h θ x + normal f h (-θ) x ≤ 2 * exp (d * θ^2 * h) := by
  have hs' : (-θ)^2 * h ≤ 1/2 := by simpa using hs
  have h1 := tilted_finite hf hh hs x
  have h2 := tilted_finite hf hh hs' x
  obtain ⟨he,hb⟩ := exp_envelope x hh hs
  unfold normal
  rw [← integral_add h1 h2]
  apply (integral_mono (h1.add h2) (he.const_mul 2) (tilted_sum f hh θ x)).trans
  rw [integral_const_mul]
  gcongr

lemma normal_prod (hf : Measurable f) (hh : 0 < h) (hs : θ^2 * h ≤ 1/2) (x : E d) :
    normal f h θ x * normal f h (-θ) x ≤ exp (d * θ^2 * h) ^ 2 := by
  have h1 := normal_pos hf hh hs x
  have h2 := normal_pos hf hh (θ := -θ) (by simpa using hs) x
  have hq := pow_le_pow_left₀ (add_pos h1 h2).le (normal_sum hf hh hs x) 2
  nlinarith [sq_nonneg (normal f h θ x - normal f h (-θ) x)]

end

-- A row kernel and a column kernel. Their products control the whole mesh sum.
section

variable {d : ℕ} {f : E d → ℝ} {h θ : ℝ}

noncomputable def forward (f : E d → ℝ) (h θ : ℝ) (x y : E d) :=
  exp (θ * clip f x y) / normal f h θ x

noncomputable def backward (f : E d → ℝ) (h θ : ℝ) (x y : E d) :=
  forward f h (-θ) y x

lemma forward_pos (hf : Measurable f) (hh : 0 < h) (hs : θ^2 * h ≤ 1/2) (x y : E d) :
    0 < forward f h θ x y :=
  div_pos (exp_pos _) (normal_pos hf hh hs x)

lemma backward_pos (hf : Measurable f) (hh : 0 < h) (hs : θ^2 * h ≤ 1/2) (x y : E d) :
    0 < backward f h θ x y :=
  forward_pos hf hh (θ := -θ) (by simpa using hs) y x

lemma forward_meas (hf : Measurable f) (h θ : ℝ) :
    Measurable (Function.uncurry (forward f h θ)) :=
  (measurable_const.mul (clip_meas hf)).exp.div ((normal_meas hf h θ).comp measurable_fst)

lemma backward_meas (hf : Measurable f) (h θ : ℝ) :
    Measurable (Function.uncurry (backward f h θ)) :=
  by
  change Measurable (Function.uncurry (forward f h (-θ)) ∘ Prod.swap)
  exact (forward_meas hf h (-θ)).comp measurable_swap

lemma row_law (hf : Measurable f) (hh : 0 < h) (hs : θ^2 * h ≤ 1/2) (x : E d) :
    (∫⁻ y, ENNReal.ofReal (heat h x y) * ENNReal.ofReal (forward f h θ x y)) = 1 := by
  have he : (fun y => ENNReal.ofReal (heat h x y) * ENNReal.ofReal (forward f h θ x y)) =
      fun y => ENNReal.ofReal (tilted f h θ x y / normal f h θ x) := by
    ext y
    rw [← ENNReal.ofReal_mul (heat_pos hh x y).le, forward, tilted, mul_div_assoc]
  rw [he, ← ofReal_integral_eq_lintegral_ofReal ((tilted_finite hf hh hs x).div_const _)
    (Eventually.of_forall fun y => div_nonneg (tilted_pos f hh θ x y).le
      (normal_pos hf hh hs x).le), integral_div]
  exact (congrArg ENNReal.ofReal (div_self (normal_pos hf hh hs x).ne')).trans
    ENNReal.ofReal_one

lemma column_law (hf : Measurable f) (hh : 0 < h) (hs : θ^2 * h ≤ 1/2) (y : E d) :
    (∫⁻ x, ENNReal.ofReal (heat h x y) * ENNReal.ofReal (backward f h θ x y)) = 1 := by
  convert row_law hf hh (θ := -θ) (by simpa using hs) y using 1
  apply lintegral_congr
  intro x
  rw [backward, heat, heat, dist_comm]

noncomputable def chain (k : E d → E d → ℝ) (x : ℕ → E d) (n : ℕ) :=
  ∏ i ∈ Finset.range n, k (x i) (x (i+1))

noncomputable def displacement (f : E d → ℝ) (x : ℕ → E d) (n : ℕ) :=
  ∑ i ∈ Finset.range n, clip f (x i) (x (i+1))

lemma chain_pos {k : E d → E d → ℝ} (hk : ∀ x y, 0 < k x y) (x : ℕ → E d) (n : ℕ) :
    0 < chain k x n := Finset.prod_pos fun _ _ => hk _ _

lemma pair_estimate (A C : ℕ → ℝ) (a : ℝ) (hA : ∀ i, 0 < A i)
    (hC : ∀ i, 0 < C i) (ha : 0 < a) (hm : ∀ i, A i + C i ≤ 2 * a)
    (hp : ∀ i, A i * C i ≤ a ^ 2) (n : ℕ) :
    (∏ i ∈ Finset.range n, A i * C (i+1)) ≤ 4 * (a ^ 2) ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.prod_mul_distrib, Finset.prod_range_succ', Finset.prod_range_succ]
    have hp' := Finset.prod_le_prod (s := Finset.range n)
      (fun i _ => (mul_pos (hA (i+1)) (hC (i+1))).le) (fun i _ => hp (i+1))
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at hp'
    rw [mul_mul_mul_comm]
    have hi := hC 0
    have hj := hA (n+1)
    have hh1 : A 0 ≤ 2*a := by linarith [hm 0]
    have hh2 : C (n+1) ≤ 2*a := by linarith [hm (n+1)]
    refine (mul_le_mul hp' (mul_le_mul hh1 hh2 (hC _).le (by positivity))
      (mul_pos (hA _) (hC _)).le (by positivity)).trans ?_
    exact le_of_eq (by rw [pow_succ]; ring)

lemma chain_bound (hf : Measurable f) (hh : 0 < h) (hs : θ^2 * h ≤ 1/2)
    (x : ℕ → E d) (n : ℕ) :
    exp (2 * θ * displacement f x n) ≤
      4 * exp (2 * (d * θ^2 * h) * n) *
        (chain (forward f h θ) x n * chain (backward f h θ) x n) := by
  have hs' : (-θ)^2 * h ≤ 1/2 := by simpa using hs
  have ht := pair_estimate (fun i => normal f h θ (x i))
    (fun i => normal f h (-θ) (x i)) (exp (d * θ^2 * h))
    (fun i => normal_pos hf hh hs (x i)) (fun i => normal_pos hf hh hs' (x i))
    (exp_pos _) (fun i => normal_sum hf hh hs (x i))
    (fun i => normal_prod hf hh hs (x i)) n
  have hp := chain_pos (forward_pos hf hh hs) x n
  have hq := chain_pos (backward_pos hf hh hs) x n
  rw [mul_comm (2 * _ : ℝ) (n : ℝ), Real.exp_nat_mul,
    two_mul ((d:ℝ) * θ^2 * h), exp_add, ← sq]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right ht (mul_pos hp hq).le)
  rw [displacement, Finset.mul_sum, exp_sum, chain, chain, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [backward, forward, forward, clip_flip f (x i) (x (i+1)), neg_mul_neg,
    mul_assoc 2 θ, two_mul, exp_add]
  have ha := normal_pos hf hh hs (x i)
  have hb := normal_pos hf hh hs' (x (i+1))
  field_simp

end

-- Insert a terminal Gaussian weight and take fourth roots.
section

variable {d : ℕ} {f : E d → ℝ} {h θ : ℝ}

noncomputable def energy (o : E d) (b : ℝ) (y : E d) := dist o y ^ 2 / (4*b)

noncomputable def budget (f : E d → ℝ) (o : E d) (b h θ : ℝ) (x : ℕ → E d) (n : ℕ) :=
  1 + chain (forward f h θ) x n +
    chain (backward f h θ) x n * exp (-energy o b (x n)) + exp (energy o b (x n))

lemma budget_pos (hf : Measurable f) (hh : 0 < h) (hs : θ^2 * h ≤ 1/2)
    (o : E d) (b : ℝ) (x : ℕ → E d) (n : ℕ) :
    0 < budget f o b h θ x n := by
  have hp := chain_pos (forward_pos hf hh hs) x n
  have hq := chain_pos (backward_pos hf hh hs) x n
  unfold budget
  positivity

lemma budget_prod (hf : Measurable f) (hh : 0 < h) (hs : θ^2 * h ≤ 1/2)
    (o : E d) (b : ℝ) (x : ℕ → E d) (n : ℕ) :
    chain (forward f h θ) x n * chain (backward f h θ) x n ≤
      budget f o b h θ x n ^ 4 := by
  let p := chain (forward f h θ) x n
  let q := chain (backward f h θ) x n
  let u := energy o b (x n)
  let m := 1 + p + q * exp (-u) + exp u
  have hp : 0 < p := chain_pos (forward_pos hf hh hs) x n
  have hq : 0 < q := chain_pos (backward_pos hf hh hs) x n
  have hs' : 0 < q * exp (-u) := by positivity
  have hr := exp_pos u
  change p * q ≤ m ^ 4
  calc
    _ = 1 * p * (q * exp (-u)) * exp u := by
      rw [mul_assoc, mul_assoc q, ← exp_add, neg_add_cancel, Real.exp_zero]
      ring
    _ ≤ m * m * m * m := by
      have h₀ : 0 ≤ m := by unfold m; positivity
      have h₁ : 1 ≤ m := by unfold m; linarith
      have h₂ : p ≤ m := by unfold m; linarith
      have h₃ : q * exp (-u) ≤ m := by unfold m; linarith
      have h₄ : exp u ≤ m := by unfold m; linarith
      exact mul_le_mul (mul_le_mul (mul_le_mul h₁ h₂ hp.le h₀) h₃ hs'.le
        (by positivity)) h₄ hr.le (by positivity)
    _ = _ := by ring

lemma budget_bound (hf : Measurable f) (hh : 0 < h) (hs : θ^2 * h ≤ 1/2)
    (o : E d) (b : ℝ) (x : ℕ → E d) (n : ℕ) :
    exp (θ * displacement f x n / 2) ≤
      2 * exp (d * θ^2 * h * n / 2) * budget f o b h θ x n := by
  have hm := budget_pos hf hh hs o b x n
  apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity)
  rw [← Real.exp_nat_mul, mul_pow, mul_pow, ← Real.exp_nat_mul]
  push_cast
  rw [show 4 * (θ * displacement f x n / 2) = 2 * θ * displacement f x n by ring,
    show 4 * (d * θ^2 * h * n / 2) = 2 * (d * θ^2 * h) * n by ring]
  apply (chain_bound hf hh hs x n).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (exp_pos _).le)
    (budget_prod hf hh hs o b x n)
    (mul_pos (chain_pos (forward_pos hf hh hs) x n) (chain_pos (backward_pos hf hh hs) x n)).le
    (by positivity)

end

-- Past measurability and the single-step Markov identity.
section

variable {d : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {B : ℝ → X → E d} {o : E d} {a h : ℝ}

noncomputable def sample (B : ℝ → X → E d) (a h : ℝ) (ω : X) (i : ℕ) :=
  B (a + h*i) ω

lemma chain_meas {k : E d → E d → ℝ} (hk : Measurable (Function.uncurry k))
    {x : X → ℕ → E d} (n : ℕ) (hx : ∀ i ≤ n, Measurable fun ω => x ω i) :
    Measurable fun ω => chain k (x ω) n := by
  exact (Finset.range n).measurable_prod
    (f := fun i ω => k (x ω i) (x ω (i+1))) fun i hi =>
      hk.comp ((hx i (Nat.le_of_lt (Finset.mem_range.mp hi))).prodMk
        (hx (i+1) (Finset.mem_range.mp hi)))

lemma sample_meas (hB : Brownian μ o B) (ha : 0 ≤ a) (hh : 0 < h) (n : ℕ) :
    Measurable fun ω => sample B a h ω n := hB.2.1 _ (by positivity)

lemma past_chain {Y : Type*} (B : ℝ → Y → E d) (ha : 0 ≤ a) (hh : 0 < h)
    {k : E d → E d → ℝ} (hk : Measurable (Function.uncurry k)) (n : ℕ) :
    Measurable[past B (a+h*n)] fun ω => chain k (sample B a h ω) n := by
  let _ : MeasurableSpace Y := past B (a+h*n)
  apply chain_meas hk
  intro i hi
  rw [measurable_iff_comap_le]
  exact le_iSup₂_of_le (a + h*i) (show a + h*i ∈ Icc 0 (a+h*n) from
    ⟨by positivity, by gcongr⟩) le_rfl

noncomputable def pushKernel (h : ℝ) (k : E d → E d → ℝ) (v : E d → ℝ≥0∞) (x : E d) :=
  ∫⁻ y, ENNReal.ofReal (heat h x y) * (ENNReal.ofReal (k x y) * v y)

lemma push_meas (h : ℝ) {k : E d → E d → ℝ} (hk : Measurable (Function.uncurry k))
    {v : E d → ℝ≥0∞} (hv : Measurable v) : Measurable (pushKernel h k v) := by
  exact ((heat_meas d h).ennreal_ofReal.mul
    (hk.ennreal_ofReal.mul (hv.comp measurable_snd))).lintegral_prod_right'

lemma one_step (hB : Brownian μ o B) (ha : 0 ≤ a) (hh : 0 < h)
    {k : E d → E d → ℝ} (hk : Measurable (Function.uncurry k))
    (hp : ∀ x y, 0 < k x y) {v : E d → ℝ≥0∞} (hv : Measurable v) (n : ℕ) :
    (∫⁻ ω, ENNReal.ofReal (chain k (sample B a h ω) (n+1)) *
      v (sample B a h ω (n+1)) ∂μ) =
    ∫⁻ ω, ENNReal.ofReal (chain k (sample B a h ω) n) *
      pushKernel h k v (sample B a h ω n) ∂μ := by
  have he := hB.2.2 (a+h*n) h (by positivity) hh _
    (past_chain B ha hh hk n).ennreal_ofReal
    (fun x y => ENNReal.ofReal (k x y) * v y)
    (hk.ennreal_ofReal.mul (hv.comp measurable_snd))
  refine Eq.trans ?_ he
  apply lintegral_congr
  intro ω
  rw [show chain k (sample B a h ω) (n+1) =
      chain k (sample B a h ω) n * k (sample B a h ω n) (sample B a h ω (n+1))
        from Finset.prod_range_succ _ _,
    ENNReal.ofReal_mul (chain_pos hp _ _).le, mul_assoc]
  simp only [sample, Nat.cast_add, Nat.cast_one, mul_add, mul_one, ← add_assoc]

lemma initial_density [IsProbabilityMeasure μ] (hB : Brownian μ o B) (ha : 0 < a)
    {v : E d → ℝ≥0∞} (hv : Measurable v) :
    (∫⁻ ω, v (B a ω) ∂μ) = ∫⁻ y, ENNReal.ofReal (heat a o y) * v y := by
  have he := hB.2.2 0 a le_rfl ha (fun _ => 1) measurable_const (fun _ => v)
    (hv.comp measurable_snd)
  simp only [one_mul, zero_add] at he
  rw [he]
  calc
    _ = ∫⁻ _ : X, (∫⁻ y, ENNReal.ofReal (heat a o y) * v y) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hB.1] with ω hω
      rw [hω.1]
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

end

-- The forward mean is one. The backward operator preserves volume.
section

variable {d : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {B : ℝ → X → E d} {o : E d} {a h θ : ℝ} {f : E d → ℝ}

lemma forward_mean (hB : Brownian μ o B) (ha : 0 ≤ a) (hh : 0 < h)
    (hf : Measurable f) (hs : θ^2 * h ≤ 1/2) (n : ℕ) :
    (∫⁻ ω, ENNReal.ofReal (chain (forward f h θ) (sample B a h ω) n) ∂μ) = 1 := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    have he := one_step hB ha hh (forward_meas hf h θ) (forward_pos hf hh hs)
      (v := fun _ => 1) measurable_const n
    simpa only [pushKernel, mul_one, row_law hf hh hs, ih] using he

lemma tonelli_column {w : E d × E d → ℝ≥0∞} (hw : Measurable w)
    (hp : ∀ y, (∫⁻ x, w (x,y)) = 1) {v : E d → ℝ≥0∞} (hv : Measurable v) :
    (∫⁻ x, ∫⁻ y, w (x,y) * v y) = ∫⁻ y, v y := by
  rw [lintegral_lintegral_swap]
  · apply lintegral_congr
    intro y
    rw [lintegral_mul_const _ (show Measurable (fun x => w (x,y)) from
      hw.comp (measurable_id.prodMk measurable_const)), hp, one_mul]
  · exact (hw.mul (hv.comp measurable_snd)).aemeasurable

lemma push_volume {k : E d → E d → ℝ} (hk : Measurable (Function.uncurry k))
    (hp : ∀ y, (∫⁻ x, ENNReal.ofReal (heat h x y) * ENNReal.ofReal (k x y)) = 1)
    {v : E d → ℝ≥0∞} (hv : Measurable v) :
    (∫⁻ x, pushKernel h k v x) = ∫⁻ y, v y := by
  unfold pushKernel
  simp only [← mul_assoc]
  exact tonelli_column ((heat_meas d h).ennreal_ofReal.mul hk.ennreal_ofReal) hp hv

lemma backward_mean (hB : Brownian μ o B) (ha : 0 < a) (hh : 0 < h)
    (hf : Measurable f) (hs : θ^2 * h ≤ 1/2) (n : ℕ)
    {v : E d → ℝ≥0∞} (hv : Measurable v) :
    (∫⁻ ω, ENNReal.ofReal (chain (backward f h θ) (sample B a h ω) n) *
      v (sample B a h ω n) ∂μ) ≤ ENNReal.ofReal (peak d a) * ∫⁻ y, v y := by
  induction n generalizing v with
  | zero =>
    simp only [chain, Finset.range_zero, Finset.prod_empty, ENNReal.ofReal_one, one_mul,
      sample, Nat.cast_zero, mul_zero, add_zero]
    rw [initial_density hB ha hv, ← lintegral_const_mul _ hv]
    apply lintegral_mono
    intro y
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [heat]
    exact mul_le_of_le_one_right (peak_pos d ha).le
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  | succ n ih =>
    rw [one_step hB ha.le hh (backward_meas hf h θ) (backward_pos hf hh hs) hv]
    apply (ih (push_meas h (backward_meas hf h θ) hv)).trans
    rw [push_volume (backward_meas hf h θ) (column_law hf hh hs) hv]

end

-- Use the starting and ending Gaussian densities to control both terminal weights.
section

variable {d : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {B : ℝ → X → E d} {o : E d} {a b h θ : ℝ} {f : E d → ℝ}

lemma energy_meas (o : E d) (b : ℝ) : Measurable (energy o b) := by
  unfold energy
  fun_prop

lemma peak_energy (o : E d) (ha : 0 < a) (hb : 0 < b) (hab : b ≤ 2 * a) :
    ENNReal.ofReal (peak d a) * (∫⁻ y, ENNReal.ofReal (exp (-energy o b y))) ≤
      ENNReal.ofReal ((2:ℝ)^d) := by
  have he : (fun y => exp (-energy o b y)) =
      fun y => exp (-(dist o y)^2 / (2*(2*b))) := by
    ext y
    rw [energy, ← neg_div, show 4*b = 2*(2*b) by ring]
  have hi : Integrable (fun y => exp (-energy o b y)) volume :=
    he.symm ▸ finite_gauss o (show 0 < 2*b by positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun _ => (exp_pos _).le),
    ← ENNReal.ofReal_mul (peak_pos d ha).le, he]
  exact ENNReal.ofReal_le_ofReal (mass_bound o ha (by positivity) (by linarith))

lemma mean_energy (hB : Brownian μ o B) (hb : 0 < b) :
    (∫⁻ ω, ENNReal.ofReal (exp (energy o b (B b ω))) ∂μ) ≤
      ENNReal.ofReal ((2:ℝ)^d) := by
  rw [initial_density hB hb (energy_meas o b).exp.ennreal_ofReal]
  refine le_trans (le_of_eq ?_) (peak_energy o hb hb (by linarith))
  rw [← lintegral_const_mul (f := fun y => ENNReal.ofReal (exp (-energy o b y))) _
    (energy_meas o b).neg.exp.ennreal_ofReal]
  apply lintegral_congr
  intro y
  rw [← ENNReal.ofReal_mul (heat_pos hb o y).le,
    ← ENNReal.ofReal_mul (peak_pos d hb).le, heat, mul_assoc, ← exp_add]
  congr 3
  unfold energy
  field_simp
  ring

lemma sum_budget {P Q U : X → ℝ} (hP : Measurable P) (hQ : Measurable Q)
    (hU : Measurable U) (hp : ∀ ω, 0 < P ω) (hq : ∀ ω, 0 < Q ω)
    {c : ℝ} (hc : 0 ≤ c)
    (hm : (∫⁻ ω, ENNReal.ofReal (P ω) ∂μ) = 1)
    (hr : (∫⁻ ω, ENNReal.ofReal (Q ω) * ENNReal.ofReal (exp (-U ω)) ∂μ) ≤
      ENNReal.ofReal c)
    (hu : (∫⁻ ω, ENNReal.ofReal (exp (U ω)) ∂μ) ≤ ENNReal.ofReal c) :
    (∫⁻ ω, ENNReal.ofReal (1 + P ω + Q ω * exp (-U ω) + exp (U ω)) ∂μ) ≤
      ENNReal.ofReal (2 + 2*c) := by
  have he : ∀ ω, ENNReal.ofReal (1 + P ω + Q ω * exp (-U ω) + exp (U ω)) =
      1 + ENNReal.ofReal (P ω) + ENNReal.ofReal (Q ω) * ENNReal.ofReal (exp (-U ω)) +
      ENNReal.ofReal (exp (U ω)) := by
    intro ω
    have h1 := hp ω
    have h2 := hq ω
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_mul h2.le]
  simp only [he]
  rw [lintegral_add_right _ hU.exp.ennreal_ofReal,
    lintegral_add_right (g := fun ω => ENNReal.ofReal (Q ω) * ENNReal.ofReal (exp (-U ω)))
      _ (hQ.ennreal_ofReal.mul hU.neg.exp.ennreal_ofReal),
    lintegral_add_right _ hP.ennreal_ofReal, lintegral_const, measure_univ, one_mul, hm,
    show (2:ℝ) + 2*c = 1 + 1 + c + c by ring, ENNReal.ofReal_add (by positivity) hc,
    ENNReal.ofReal_add (by positivity) hc, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_one]
  exact add_le_add (add_le_add le_rfl hr) hu

lemma mean_budget (hB : Brownian μ o B) (ha : 0 < a) (hh : 0 < h)
    (hf : Measurable f) (hs : θ^2 * h ≤ 1/2) (n : ℕ) (hb : a + h*n ≤ 2*a) :
    (∫⁻ ω, ENNReal.ofReal (budget f o (a+h*n) h θ (sample B a h ω) n) ∂μ) ≤
      ENNReal.ofReal (2 + 2 * (2:ℝ)^d) := by
  have hx := fun i (_ : i ≤ n) => sample_meas hB ha.le hh i
  have hm := (energy_meas o (a+h*n)).comp (sample_meas hB ha.le hh n)
  have ht : 0 < a+h*n := by positivity
  exact sum_budget (chain_meas (forward_meas hf h θ) n hx)
    (chain_meas (backward_meas hf h θ) n hx) hm
    (fun ω => chain_pos (forward_pos hf hh hs) _ _)
    (fun ω => chain_pos (backward_pos hf hh hs) _ _) (by positivity)
    (forward_mean hB ha.le hh hf hs n)
    ((backward_mean hB ha hh hf hs n (energy_meas o (a+h*n)).neg.exp.ennreal_ofReal).trans
      (peak_energy o ha ht hb)) (mean_energy hB ht)

end

-- Optimize the exponential estimate at a fixed positive mesh length.
section

variable {d : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {B : ℝ → X → E d} {o : E d} {a h θ τ s : ℝ} {f : E d → ℝ}

lemma charge_bound {A : Set X} {M : X → ℝ} {c K : ℝ} (hc : 0 < c)
    (hm : Measurable M) (hi : (∫⁻ ω, ENNReal.ofReal (M ω) ∂μ) ≤ ENNReal.ofReal K)
    (he : ∀ ω ∈ A, 1 ≤ c * M ω) : μ A ≤ ENNReal.ofReal (c * K) := by
  have hm' : Measurable (fun ω => ENNReal.ofReal c * ENNReal.ofReal (M ω)) :=
    measurable_const.mul hm.ennreal_ofReal
  have hb := mul_meas_ge_le_lintegral (μ := μ) hm' 1
  rw [one_mul, lintegral_const_mul _ hm.ennreal_ofReal] at hb
  rw [ENNReal.ofReal_mul hc.le]
  refine le_trans (measure_mono ?_) (hb.trans (mul_le_mul_right hi _))
  intro ω hω
  change 1 ≤ ENNReal.ofReal c * ENNReal.ofReal (M ω)
  rw [← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (he ω hω)

lemma budget_meas (hB : Brownian μ o B) (ha : 0 < a) (hh : 0 < h)
    (hf : Measurable f) (n : ℕ) (θ b : ℝ) :
    Measurable fun ω => budget f o b h θ (sample B a h ω) n := by
  have hx := fun i (_ : i ≤ n) => sample_meas hB ha.le hh i
  have hp := chain_meas (forward_meas hf h θ) n hx
  have hq := chain_meas (backward_meas hf h θ) n hx
  have hu := (energy_meas o b).comp (sample_meas hB ha.le hh n)
  exact ((measurable_const.add hp).add (hq.mul hu.neg.exp)).add hu.exp

lemma mesh_charge (hd : 0 < d) (hf : Measurable f) (hh : 0 < h) (hs : 0 < s)
    (ht : 0 < τ) (n : ℕ) (hτ : h*n = τ) (hθ : θ = s / (2*d*τ))
    (hsmall : θ^2 * h ≤ 1/2) (o : E d) (b : ℝ) (x : ℕ → E d)
    (he : s ≤ displacement f x n) :
    1 ≤ 2 * exp (-s^2 / (8*d*τ)) * budget f o b h θ x n := by
  have hθp : 0 < θ := by rw [hθ]; positivity
  have he' := (Real.exp_le_exp.mpr <| show θ*s/2 ≤ θ * displacement f x n / 2 by
    gcongr).trans (budget_bound hf hh hsmall o b x n)
  have hd' : 0 < (d:ℝ) := by positivity
  have ha : d * θ^2 * h * n / 2 = θ*s/2 + -s^2 / (8*d*τ) := by
    rw [mul_assoc _ h, hτ, hθ]
    field_simp
    ring
  rw [ha, exp_add] at he'
  apply (mul_le_mul_iff_right₀ (exp_pos (θ*s/2))).mp
  rw [mul_one]
  exact he'.trans (le_of_eq (by ring))

noncomputable def pref (d : ℕ) := 2 * (2 + 2 * (2:ℝ)^d)

lemma mesh_bound [IsProbabilityMeasure μ] (hB : Brownian μ o B) (hd : 0 < d)
    (hf : Measurable f) (ha : 0 < a) (hh : 0 < h) (hs : 0 < s)
    (ht : 0 < τ) (hta : τ ≤ a) (n : ℕ) (hτ : h*n = τ)
    (hsmall : (s / (2*d*τ))^2 * h ≤ 1/2) :
    μ {ω | s ≤ displacement f (sample B a h ω) n} ≤
      ENNReal.ofReal (pref d * exp (-s^2 / (8*d*τ))) := by
  let θ := s / (2*d*τ)
  have hh' : a+h*n ≤ 2*a := by linarith
  rw [show pref d * exp (-s^2 / (8*d*τ)) =
    2 * exp (-s^2 / (8*d*τ)) * (2 + 2 * (2:ℝ)^d) by unfold pref; ring]
  apply charge_bound (by positivity) (budget_meas hB ha hh hf n θ (a+h*n))
    (mean_budget hB ha hh hf hsmall n hh')
  intro ω hω
  exact mesh_charge hd hf hh hs ht n hτ rfl hsmall o _ _ hω

end

-- Pass to the event of a large sum on all sufficiently fine meshes.
section

variable {d : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {B : ℝ → X → E d} {o : E d} {a τ s : ℝ} {f : E d → ℝ}

def jump (B : ℝ → X → E d) (f : E d → ℝ) (a τ s : ℝ) : Set X :=
  {ω | ∀ᶠ n : ℕ in atTop, s ≤ displacement f (sample B a (τ/n) ω) n}

lemma eventually_bound {A : ℕ → Set X} {K : ℝ≥0∞}
    (hA : ∀ᶠ n in atTop, μ (A n) ≤ K) :
    μ {ω | ∀ᶠ n in atTop, ω ∈ A n} ≤ K := by
  let U := fun i : ℕ => {ω | ∀ n ≥ i, ω ∈ A n}
  have hmono : Monotone U := fun _ _ hij _ hω n hn => hω n (hij.trans hn)
  obtain ⟨j,hj⟩ := eventually_atTop.1 hA
  have hsub : {ω | ∀ᶠ n in atTop, ω ∈ A n} ⊆ ⋃ i, U i := by
    intro ω hω
    obtain ⟨i,hi⟩ := eventually_atTop.1 hω
    exact mem_iUnion.2 ⟨i,hi⟩
  apply (measure_mono hsub).trans
  rw [hmono.measure_iUnion]
  refine iSup_le fun i => le_trans (measure_mono ?_) (hj (max i j) (le_max_right _ _))
  exact fun _ hω => hω _ (le_max_left _ _)

lemma jump_bound [IsProbabilityMeasure μ] (hB : Brownian μ o B) (hd : 0 < d)
    (hf : Measurable f) (ha : 0 < a) (hs : 0 < s) (ht : 0 < τ) (hta : τ ≤ a) :
    μ (jump B f a τ s) ≤ ENNReal.ofReal (pref d * exp (-s^2 / (8*d*τ))) := by
  apply eventually_bound (A := fun n => {ω | s ≤ displacement f (sample B a (τ/n) ω) n})
  have he := (tendsto_const_div_atTop_nhds_zero_nat τ).const_mul ((s / (2*d*τ))^2)
  rw [mul_zero] at he
  filter_upwards [eventually_gt_atTop 0, he.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))]
    with n hn hne
  exact mesh_bound hB hd hf ha (by positivity) hs ht hta n
    (div_mul_cancel₀ _ (by positivity)) hne.le

end

-- The capped route length is locally Lipschitz and globally measurable.
section

variable {d : ℕ} {D : Set (E d)} {o x y : E d} {R r l : ℝ}

lemma route_info (h : Route D o x l) : 0 ≤ l ∧ x ∈ D := by
  induction h with
  | start ho => exact ⟨le_rfl, ho⟩
  | step _ hs ih => exact ⟨add_nonneg ih.1 dist_nonneg, hs (right_mem_segment ℝ _ _)⟩

noncomputable def intrinsic (D : Set (E d)) (o : E d) (R : ℝ) (x : E d) :=
  sInf {l : ℝ | l = R ∨ Route D o x l}

lemma intrinsic_lower (hr : r ≤ R) (h : ∀ l, Route D o x l → r ≤ l) :
    r ≤ intrinsic D o R x := by
  refine le_csInf ⟨R, Or.inl rfl⟩ ?_
  rintro l (rfl|hl)
  · exact hr
  · exact h _ hl

lemma intrinsic_upper (h : l = R ∨ Route D o x l) :
    intrinsic D o R x ≤ l := by
  refine csInf_le ⟨min R 0, ?_⟩ h
  rintro m (rfl|hm)
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (route_info hm).1

lemma intrinsic_start (ho : o ∈ D) (hR : 0 < R) : intrinsic D o R o = 0 :=
  le_antisymm (intrinsic_upper (Or.inr (.start ho)))
    (intrinsic_lower hR.le fun _ h => (route_info h).1)

lemma intrinsic_diff (o : E d) (R : ℝ) (hs : segment ℝ x y ⊆ D) :
    intrinsic D o R y - intrinsic D o R x ≤ dist x y := by
  apply sub_le_comm.mp
  apply intrinsic_lower
  · exact (sub_le_self _ dist_nonneg).trans (intrinsic_upper (Or.inl rfl))
  intro l hl
  exact sub_le_iff_le_add.mpr (intrinsic_upper (Or.inr (hl.step hs)))

lemma intrinsic_clip (o : E d) (R : ℝ) (hs : segment ℝ x y ⊆ D) :
    clip (intrinsic D o R) x y = intrinsic D o R y - intrinsic D o R x := by
  have hf := intrinsic_diff o R hs
  have hb := intrinsic_diff o R (D := D) (x := y) (y := x) (by rwa [segment_symm])
  rw [dist_comm] at hb
  rw [clip, min_eq_right hf, max_eq_right (by linarith)]

lemma intrinsic_cont (o : E d) (R : ℝ) (hD : IsOpen D) :
    ContinuousOn (intrinsic D o R) D := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp hD x hx
  refine ⟨min δ ε, lt_min hδ hε, ?_⟩
  intro y _ hy
  have hs : segment ℝ x y ⊆ D :=
    ((convex_ball x δ).segment_subset (Metric.mem_ball_self hδ)
      (lt_min_iff.mp hy).1).trans hsub
  rw [Real.dist_eq, ← intrinsic_clip o R hs]
  apply (clip_bound _ _ _).trans_lt
  rw [dist_comm]
  exact (lt_min_iff.mp hy).2

lemma intrinsic_meas (o : E d) (R : ℝ) (hD : IsOpen D) :
    Measurable (intrinsic D o R) := by
  classical
  have he : D.piecewise (intrinsic D o R) (fun _ => R) = intrinsic D o R := by
    ext x
    by_cases hx : x ∈ D
    · simp only [Set.piecewise, if_pos hx]
    simp only [Set.piecewise, if_neg hx]
    exact le_antisymm (intrinsic_lower le_rfl fun _ h => (hx (route_info h).2).elim)
      (intrinsic_upper (Or.inl rfl))
  exact he ▸ (intrinsic_cont o R hD).measurable_piecewise continuousOn_const hD.measurableSet

end

-- Clipped differences telescope on the compact path before exit.
section

variable {d : ℕ} {X : Type*} {D : Set (E d)} {s a τ r : ℝ}

lemma short_steps (hD : IsOpen D) {p : ℝ → E d} (hp : ContinuousOn p (Icc 0 s))
    (hs : ∀ t ∈ Icc 0 s, p t ∈ D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc 0 s, ∀ u ∈ Icc 0 s, dist t u < δ →
      segment ℝ (p t) (p u) ⊆ D := by
  have hsub : p '' Icc 0 s ⊆ D := image_subset_iff.mpr hs
  obtain ⟨ε,hε,he⟩ := (isCompact_Icc.image_of_continuousOn hp).exists_thickening_subset_open hD hsub
  obtain ⟨δ,hδ,hm⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hp) ε hε
  refine ⟨δ,hδ,fun t ht u hu htu => ?_⟩
  have hb := Metric.ball_subset_thickening (mem_image_of_mem p ht) ε
  have hu' : p u ∈ Metric.ball (p t) ε := by
    rw [Metric.mem_ball, dist_comm]
    exact hm _ ht _ hu htu
  exact ((convex_ball _ _).segment_subset (Metric.mem_ball_self hε) hu').trans (hb.trans he)

lemma telescope (o : E d) (R : ℝ) {n : ℕ} {x : ℕ → E d}
    (hs : ∀ i < n, segment ℝ (x i) (x (i+1)) ⊆ D) :
    displacement (intrinsic D o R) x n = intrinsic D o R (x n) - intrinsic D o R (x 0) := by
  rw [displacement, ← Finset.sum_range_sub (fun i => intrinsic D o R (x i))]
  exact Finset.sum_congr rfl fun i hi => intrinsic_clip o R (hs i (Finset.mem_range.mp hi))

lemma intrinsic_jump (o : E d) (R : ℝ) (hD : IsOpen D) {B : ℝ → X → E d} {ω : X}
    (hp : ContinuousOn (fun t => B t ω) (Icc 0 s)) (hs : ∀ t ∈ Icc 0 s, B t ω ∈ D)
    (ha : 0 ≤ a) (ht : 0 < τ) (he : a+τ ≤ s)
    (hr : r ≤ intrinsic D o R (B (a+τ) ω) - intrinsic D o R (B a ω)) :
    ω ∈ jump B (intrinsic D o R) a τ r := by
  obtain ⟨δ,hδ,hm⟩ := short_steps hD hp hs
  have htend := tendsto_const_div_atTop_nhds_zero_nat τ
  change ∀ᶠ n : ℕ in atTop, r ≤ _
  filter_upwards [eventually_gt_atTop 0, htend.eventually (gt_mem_nhds hδ)] with n hn hd
  have hcancel : τ / n * n = τ := div_mul_cancel₀ _ (by positivity)
  have hsub : ∀ i : ℕ, i ≤ n → a + τ / n * i ∈ Icc 0 s := by
    intro i hi
    refine ⟨by positivity, le_trans ?_ he⟩
    exact add_le_add le_rfl (le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi)
      (by positivity)) hcancel.le)
  have hsteps : ∀ i < n,
      segment ℝ (sample B a (τ/n) ω i) (sample B a (τ/n) ω (i+1)) ⊆ D := by
    intro i hi
    apply hm _ (hsub i hi.le) _ (hsub _ hi)
    rw [Real.dist_eq, show a + τ / n * i - (a + τ / n * ((i+1:ℕ):ℝ)) = -(τ/n) by
      push_cast; ring, abs_neg, abs_of_pos (by positivity : 0 < τ/(n:ℝ))]
    exact hd
  rw [telescope o R hsteps]
  simpa only [sample, hcancel, Nat.cast_zero, mul_zero, add_zero] using hr

end

-- Control positive dyadic times by induction, paying at most two increments per level.
section

variable {T R s : ℝ}

noncomputable def dt (T : ℝ) (j : ℕ) := T / 2^j

noncomputable def loc (T : ℝ) (j k : ℕ) := dt T j * k

noncomputable def cap (R : ℝ) (j : ℕ) := R/8 * (3/4)^j

lemma dt_pos (hT : 0 < T) (j : ℕ) : 0 < dt T j := by unfold dt; positivity

lemma cap_pos (hR : 0 < R) (j : ℕ) : 0 < cap R j := by unfold cap; positivity

lemma cap_le (hR : 0 < R) (j : ℕ) : cap R j ≤ R/8 :=
  mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

lemma cap_balance (R : ℝ) (j : ℕ) : 8 * cap R (j+1) = 6 * cap R j := by
  unfold cap
  rw [pow_succ]
  ring

lemma loc_one (T : ℝ) (j : ℕ) : loc T j 1 = dt T j := by simp [loc]

lemma loc_next (T : ℝ) (j k : ℕ) : loc T j (k+1) = loc T j k + dt T j := by
  simp [loc, mul_add]

lemma loc_mono (hT : 0 < T) (j : ℕ) {i k : ℕ} (hi : i ≤ k) :
    loc T j i ≤ loc T j k :=
  mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) (dt_pos hT _).le

lemma loc_index (hT : 0 < T) {j k : ℕ} (h : loc T j k ≤ T) : k ≤ 2^j := by
  have he : dt T j * ((2^j:ℕ):ℝ) = T := by
    rw [dt]
    push_cast
    exact div_mul_cancel₀ _ (by positivity)
  exact Nat.cast_le (α := ℝ) |>.mp ((mul_le_mul_iff_right₀ (dt_pos hT j)).mp (h.trans he.ge))

lemma loc_double (T : ℝ) (j k : ℕ) : loc T (j+1) (2*k) = loc T j k := by
  unfold loc dt
  push_cast
  rw [pow_succ]
  field_simp

lemma dyadic_control (hT : 0 < T) (hR : 0 < R) (hst : s ≤ T)
    {F : ℝ → ℝ}
    (hs : ∀ j k : ℕ, 1 ≤ k → loc T j (k+1) ≤ s →
      F (loc T j (k+1)) ≤ F (loc T j k) + cap R j)
    (j k : ℕ) (hk : 1 ≤ k) (hle : loc T j k ≤ s) :
    F (loc T j k) + 6 * cap R j ≤ F (dt T j) + 3*R/4 := by
  induction j generalizing k with
  | zero =>
    have hu := loc_index hT (hle.trans hst)
    rw [pow_zero] at hu
    rw [le_antisymm hu hk, loc_one]
    linarith [cap_le hR 0]
  | succ j ih =>
    by_cases hk1 : k = 1
    · rw [hk1, loc_one]
      linarith [cap_le hR (j+1)]
    let m := k/2
    have hm : 1 ≤ m := by unfold m; omega
    have hd : 2*m ≤ k := by unfold m; omega
    have hsub : loc T j m ≤ s := by
      rw [← loc_double]
      exact (loc_mono hT _ hd).trans hle
    have hfirst := hs (j+1) 1 le_rfl ((loc_mono hT _ (show 1+1 ≤ k by omega)).trans hle)
    rw [show 1 + 1 = 2 * 1 by rfl, loc_double, loc_one, loc_one] at hfirst
    have hlast : F (loc T (j+1) k) ≤ F (loc T j m) + cap R (j+1) := by
      rcases (show k = 2*m ∨ k = 2*m+1 by unfold m; omega) with he|he
      · rw [he, loc_double]
        exact le_add_of_nonneg_right (cap_pos hR _).le
      rw [he] at hle ⊢
      rw [← loc_double T j m]
      exact hs (j+1) (2*m) (by omega) hle
    linarith [ih m hm hsub, cap_balance R j]

end

-- Take limits at the two endpoints using left dyadic approximations.
section

variable {T R s : ℝ}

lemma dyadic_limit (hT : 0 < T) (hR : 0 < R) (hs0 : 0 ≤ s) (hst : s ≤ T)
    {F : ℝ → ℝ} (hc : ContinuousOn F (Icc 0 s))
    (hs : ∀ j k : ℕ, 1 ≤ k → loc T j (k+1) ≤ s →
      F (loc T j (k+1)) ≤ F (loc T j k) + cap R j) :
    F s ≤ F 0 + 3*R/4 := by
  rcases hs0.eq_or_lt with he|hs0
  · rw [← he]
    linarith
  let k := fun j => ⌊s / dt T j⌋₊
  let u := fun j => loc T j (k j)
  have hu : ∀ j, u j ≤ s := by
    intro j
    have hp := dt_pos hT j
    exact (le_div_iff₀' hp).mp (Nat.floor_le (by positivity))
  have hl : ∀ j, s - dt T j ≤ u j := by
    intro j
    have hp := dt_pos hT j
    have hf := (div_lt_iff₀' hp).mp (Nat.lt_floor_add_one (s / dt T j))
    rw [mul_add, mul_one] at hf
    exact sub_le_iff_le_add.mpr hf.le
  have hdt : Tendsto (dt T) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).const_div_atTop T
  have he := hdt.eventually (gt_mem_nhds hs0)
  have hu' : Tendsto u atTop (𝓝[Icc 0 s] s) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have ht := tendsto_const_nhds (x := s) |>.sub hdt
      rw [sub_zero] at ht
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
        (Eventually.of_forall hl) (Eventually.of_forall hu)
    filter_upwards [he] with j hj
    exact ⟨(sub_nonneg.mpr hj.le).trans (hl j), hu j⟩
  have hd' : Tendsto (dt T) atTop (𝓝[Icc 0 s] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hdt, he.mono fun j hj => ⟨(dt_pos hT j).le, hj.le⟩⟩
  have h₁ := (hc s (right_mem_Icc.mpr hs0.le)).tendsto.comp hu'
  have h₂ := (hc 0 (left_mem_Icc.mpr hs0.le)).tendsto.comp hd'
  apply le_of_tendsto_of_tendsto h₁ (h₂.add_const _)
  filter_upwards [he] with j hj
  have hk : 1 ≤ k j := (Nat.one_le_floor_iff _).mpr
    ((one_le_div (dt_pos hT j)).mpr hj.le)
  change F (loc T j (k j)) ≤ F (dt T j) + 3*R/4
  exact (le_add_of_nonneg_right (by have := cap_pos hR j; positivity : 0 ≤ 6 * cap R j)).trans
    (dyadic_control hT hR hst hs j (k j) hk (hu j))

end

-- Cover the crossing event by a countable family of large increments.
section

variable {d : ℕ} {X : Type*} {T R : ℝ} {o : E d} {D : Set (E d)}

def large_steps (B : ℝ → X → E d) (f : E d → ℝ) (T R : ℝ) (j : ℕ) : Set X :=
  ⋃ k : Fin (2^j), jump B f (loc T j (k.val+1)) (dt T j) (cap R j)

lemma cover_crossing (hT : 0 < T) (hR : 0 < R) (hD : IsOpen D) (ho : o ∈ D)
    {B : ℝ → X → E d} {ω : X} (hω : B 0 ω = o ∧ ContinuousOn (fun t => B t ω) (Ici 0))
    (he : ω ∈ crossing D o B T R) :
    ω ∈ ⋃ j, large_steps B (intrinsic D o R) T R j := by
  obtain ⟨s,hs,hstay,hfar⟩ := he (7*R/8) (by linarith) (by linarith)
  let F := fun t => intrinsic D o R (B t ω)
  have hstart : F 0 = 0 := by
    unfold F
    rw [hω.1, intrinsic_start ho hR]
  have hend : 7*R/8 ≤ F s := intrinsic_lower (by linarith) hfar
  have hp := hω.2.mono (show Icc 0 s ⊆ Ici 0 from fun _ ht => ht.1)
  have hc : ContinuousOn F (Icc 0 s) := (intrinsic_cont o R hD).comp hp hstay
  by_contra hn
  have hsmall : ∀ j k : ℕ, 1 ≤ k → loc T j (k+1) ≤ s →
      F (loc T j (k+1)) ≤ F (loc T j k) + cap R j := by
    intro j k hk htime
    by_contra! hl
    have hk' := loc_index hT (htime.trans hs.2)
    let i : Fin (2^j) := ⟨k-1, by omega⟩
    apply hn
    refine mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨i,?_⟩⟩
    have hi : i.val + 1 = k := Nat.sub_add_cancel hk
    rw [hi]
    rw [loc_next] at htime hl
    have ha : 0 ≤ loc T j k := by
      unfold loc
      exact mul_nonneg (dt_pos hT _).le (by positivity)
    apply intrinsic_jump o R hD hp hstay ha (dt_pos hT j) htime
    exact le_sub_iff_add_le'.mpr hl.le
  have hbound := dyadic_limit hT hR hs.1 hs.2 hc hsmall
  linarith

end

-- Sum the probabilities of the dyadic increments in the large-deviation regime.
section

variable {d : ℕ} {T R u : ℝ} {X : Type*} [MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {B : ℝ → X → E d}
  {o : E d} {f : E d → ℝ}

lemma pref_pos (d : ℕ) : 0 < pref d := by unfold pref; positivity

lemma cap_ratio (d : ℕ) (T R : ℝ) (j : ℕ) :
    -(cap R j)^2 / (8*d*dt T j) = -(R^2 / (512*d*T)) * (9/8)^j := by
  rw [cap, dt, mul_pow, ← pow_mul, mul_comm j 2, pow_mul,
    show (9/8:ℝ) = (3/4)^2 * 2 by norm_num, mul_pow]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

lemma decay_exp (hu : 16 ≤ u) (j : ℕ) :
    exp (-u * (9/8)^j) ≤ exp (-u) * (1/4)^j := by
  have hb : 1 + (j:ℝ)*(1/8) ≤ (9/8 : ℝ)^j := by
    rw [show (9/8:ℝ) = 1+1/8 by norm_num]
    exact one_add_mul_le_pow (by norm_num) _
  have he : -u * (9/8)^j ≤ -u + j * (-2) := by
    have hj : 0 ≤ (j:ℝ) := by positivity
    have hm := mul_le_mul_of_nonneg_left hb (show 0 ≤ u by linarith)
    nlinarith
  have hs : exp (-2) ≤ 1/4 := by
    rw [Real.exp_neg, inv_eq_one_div]
    have he2 : 4 ≤ exp 2 := by
      rw [show (2:ℝ) = 1+1 by norm_num, exp_add]
      nlinarith [Real.add_one_le_exp 1]
    gcongr
  apply (Real.exp_le_exp.mpr he).trans
  rw [exp_add, Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le hs j) (exp_pos _).le

lemma step_sum_bound (hB : Brownian μ o B) (hd : 0 < d) (hf : Measurable f)
    (hT : 0 < T) (hR : 0 < R) (hu : 16 ≤ R^2 / (512*d*T)) (j : ℕ) :
    μ (large_steps B f T R j) ≤ ENNReal.ofReal
      (pref d * exp (-(R^2 / (512*d*T))) * (1/2)^j) := by
  let u := R^2 / (512*d*T)
  let c := pref d * exp (-u) * (1/4)^j
  have hp := pref_pos d
  have hstep : ∀ i : Fin (2^j),
      μ (jump B f (loc T j (i.val+1)) (dt T j) (cap R j)) ≤ ENNReal.ofReal c := by
    intro i
    have ht := dt_pos hT j
    have hl : dt T j ≤ loc T j (i.val+1) := by
      rw [← loc_one T j]
      exact loc_mono hT _ (by omega)
    apply (jump_bound hB hd hf (ht.trans_le hl) (cap_pos hR j) ht hl).trans
    apply ENNReal.ofReal_le_ofReal
    unfold c u
    rw [cap_ratio, mul_assoc (pref d)]
    exact mul_le_mul_of_nonneg_left (decay_exp hu j) hp.le
  apply (measure_iUnion_le _).trans
  apply (ENNReal.tsum_le_tsum hstep).trans
  rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => show 0 ≤ c by
    unfold c; positivity), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply le_of_eq
  congr 1
  unfold c u
  push_cast
  rw [show (1/2:ℝ) = 2*(1/4) by norm_num, mul_pow]
  ring

lemma crossing_bound (hB : Brownian μ o B) (hd : 0 < d) {D : Set (E d)}
    (hD : IsOpen D) (ho : o ∈ D)
    (hT : 0 < T) (hR : 0 < R) (hu : 16 ≤ R^2 / (512*d*T)) :
    μ.real (crossing D o B T R) ≤ 2 * pref d * exp (-(R^2 / (512*d*T))) := by
  let c := pref d * exp (-(R^2 / (512*d*T)))
  have hp := pref_pos d
  have hc : 0 < c := by unfold c; positivity
  have hs : Summable (fun j : ℕ => c * (1/2:ℝ)^j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left c
  have hle : μ (crossing D o B T R) ≤
      μ (⋃ j, large_steps B (intrinsic D o R) T R j) := by
    apply measure_mono_ae
    filter_upwards [hB.1] with ω hω
    exact cover_crossing hT hR hD ho hω
  have hb := hle.trans ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum
    (step_sum_bound hB hd (intrinsic_meas o R hD) hT hR hu)))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs, tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hb
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (by norm_num; positivity)] at ht
  apply ht.trans
  unfold c
  exact le_of_eq (by ring)

end

end OMA.S_mo_458947

open OMA.S_mo_458947

theorem OMA.solution : type_of% @OMA.S_mo_458947.main := by
  intro d hd D hD o ho X _ μ _ B hB T R hT hR
  rw [neg_div]
  let u := R^2 / (512*d*T)
  by_cases hu : 16 ≤ u
  · apply (crossing_bound hB hd hD ho hT hR hu).trans
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    unfold pref
    linarith [exp_pos 16]
  apply measureReal_le_one.trans
  apply le_trans (b := exp 16 * exp (-u))
  · rw [← exp_add, Real.one_le_exp_iff]
    linarith
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (exp_pos _).le
