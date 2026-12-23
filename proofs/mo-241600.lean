import OMAStatements.S_mo_241600
import Mathlib

/-!
# Computing all eigenspaces of the Jacobi matrix kernel

Source: https://mathoverflow.net/questions/241600
Credit: @Cameron-Lyons

The off-diagonal entries matter. Put z = exp(iθ), w = exp(is) on the
original segment in the angular coordinates given in the statement.
Dividing the kernel by √k gives H(z⁻¹,w), H(z⁻¹,w⁻¹) in the first row
and −H(z,w), −H(z,w⁻¹) in the second, where H(x,y)=(x−y)/(1−kxy).
Expanding only the denominator yields one bounded moment sequence.
For λ ≠ 0, the two components are the values F(z⁻¹)/λ, −F(z)/λ of a
single power series. Its coefficients read off from the moments. At zero
one may extract the coefficients by integrating against a pair of opposite
Fourier modes. Boundedness then eliminates every nonzero moment sequence.

To solve the resulting moment equation at nonzero λ, keep coordinates
0 through N and invert the remaining part by a convergent geometric series.
A column is the full response to one prescribed coordinate. The only
consistency conditions left form a finite matrix. All estimates, series
interchanges, the determinant test, and reconstruction in both directions
are proved below. No compact-operator spectral theorem is needed.

For computation (additional notes, outside the formal result), let d=r−j.
The entries J vanish for even d by reflection and are antisymmetric.
For d positive odd they are
  2i ∫_{−1}^1 U_{d−1}(x) / √((1+k)²−4kx²) dx,
where U is a Chebyshev polynomial of the second kind. Thus each entry
uses only elementary integrals. One can also use the answer as a local
analytic equation in λ by keeping N fixed wherever rate < 1.

Here is an additional existence check, independent of the formal test.
Truncate the geometric kernel after n terms to obtain T_n. On continuous
pairs, the truncations converge in operator norm to T. Their rank-one
summands have products of vector and functional norms at most A k^j,
two per j, with A depending only on k. In det(I−tT_n), a principal minor
of order r in the rank-one factorization is bounded by r! times the
product of its r norm bounds. Put α=√k. Those bounds in order are at most
B α^l for l starting at zero. Summing over indices l₁<...<lᵣ gives at most
  r! (B/(1−α))^r α^(r(r−1)/2)
by dropping ordering after subtracting 0,...,r−1. The determinants thus
converge locally uniformly to an entire function of order zero (each
coefficient stabilizes in the limit by absolute convergence). Its value
at zero is 1 and its derivative there is minus the limiting trace,
  8 i k arctan(√k) / (1−k),
by integrating the two diagonal entries. Hadamard factorization gives a
zero t ≠ 0. By Hurwitz's theorem some zeros t_n of the finite determinants
approach t. If I−tT were invertible, so would I−t_n T_n be eventually.
Compactness of T therefore gives a nonzero eigenvalue 1/t.
-/

namespace OMA.S_mo_241600

open Filter Set Function MeasureTheory Metric
open scoped Topology BigOperators Real ComplexConjugate

noncomputable section

/-! ## Bounds and integration on the contour -/

section

structure Modulus (k : ℝ) : Prop where
  pos : 0 < k
  lt : k < 1

variable {k : ℝ}

lemma Modulus.norm (h : Modulus k) : ‖(k:ℂ)‖ = k := Complex.norm_of_nonneg h.pos.le
lemma Modulus.gap (h : Modulus k) : 0 < 1-k := sub_pos.mpr h.lt
lemma Modulus.ne (h : Modulus k) : (k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.pos.ne'
lemma Modulus.sqrt_ne (h : Modulus k) : (Real.sqrt k : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h.pos).ne'
lemma Modulus.sqrt_sq (h : Modulus k) : (Real.sqrt k : ℂ)^2 = k := by
  exact_mod_cast Real.sq_sqrt h.pos.le
lemma Modulus.C_ne (h : Modulus k) : C k ≠ 0 := mul_ne_zero h.ne h.sqrt_ne

@[simp] lemma Z0 : Z 0 = 1 := by simp [Z]
@[simp] lemma Z_neg (s : ℝ) : Z (-s) = (Z s)⁻¹ := by simp [Z, Complex.exp_neg]
@[simp] lemma Z_norm (s : ℝ) : ‖Z s‖ = 1 := by simp [Z, Complex.norm_exp]
lemma Z_ne (s : ℝ) : Z s ≠ 0 := Complex.exp_ne_zero _
lemma Z_cont : Continuous Z := by unfold Z; fun_prop

lemma gap_bound (h : Modulus k) {z : ℂ} (hz : ‖z‖ = 1) :
    1-k ≤ ‖1 - (k:ℂ)*z‖ := by
  simpa only [norm_one,norm_mul,h.norm,hz,mul_one] using norm_sub_norm_le (1:ℂ) ((k:ℂ)*z)

lemma weight_pos (h : Modulus k) (s : ℝ) : 0 < weight k s :=
  inv_pos.mpr (h.gap.trans_le (gap_bound h (by simp [norm_pow])))

lemma weight_ne (h : Modulus k) (s : ℝ) : (weight k s : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (weight_pos h s).ne'

lemma weight_bound (h : Modulus k) (s : ℝ) : ‖(weight k s : ℂ)‖ ≤ (1-k)⁻¹ := by
  rw [Complex.norm_of_nonneg (weight_pos h s).le]
  exact inv_anti₀ h.gap (gap_bound h (by simp [norm_pow]))

lemma weight_cont (h : Modulus k) : Continuous (fun s => (weight k s : ℂ)) := by
  apply Complex.continuous_ofReal.comp (f := weight k)
  have hne (s : ℝ) : ‖1 - (k:ℂ)*Z s^2‖ ≠ 0 :=
    (h.gap.trans_le (gap_bound h (by simp [norm_pow]))).ne'
  unfold weight; have := Z_cont; fun_prop (disch := exact hne _)

lemma exch (h : Modulus k) {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ} (D : ℝ)
    (hc : ∀ j, ContinuousOn (F j) arc)
    (hb : ∀ j, ∀ s ∈ arc, ‖F j s‖ ≤ k^j * D)
    (hs : ∀ s ∈ arc, HasSum (fun j => F j s) (f s)) :
    HasSum (fun j => ∫ s in arc, F j s) (∫ s in arc, f s) := by
  apply hasSum_integral_of_dominated_convergence (fun j _ => k^j * D)
  · exact fun j => (hc j).aestronglyMeasurable measurableSet_Icc
  · intro j
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s h' using hb j s h'
  · exact Eventually.of_forall fun _ => (summable_geometric_of_lt_one h.pos.le h.lt).mul_right D
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s h' using hs s h'

end

/-! ## Factorization of both rows -/

section

def H (k : ℝ) (x y : ℂ) := (x-y)/(1-(k:ℂ)*x*y)

variable {k : ℝ}

lemma hnz (h : Modulus k) {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    1-(k:ℂ)*x*y ≠ 0 := by
  rw [mul_assoc]
  exact norm_pos_iff.mp (h.gap.trans_le (gap_bound h (by rw [norm_mul,hx,hy,mul_one])))

lemma row_first (h : Modulus k) (θ s : ℝ) (u v : ℂ) :
    row1 k (snArc k θ) (snArc k s) u v =
      (Real.sqrt k : ℂ) * (H k (Z (-θ)) (Z s) * u + H k (Z (-θ)) (Z (-s)) * v) := by
  have hz := Z_ne θ
  have hw := Z_ne s
  have hr := h.sqrt_ne
  have h1 := hnz h (Z_norm (-θ)) (Z_norm s)
  have h2 := hnz h (Z_norm (-θ)) (Z_norm (-s))
  simp only [Z_neg] at h1 h2
  have h3 : Z θ / (Real.sqrt k : ℂ) - k * (Z s / (Real.sqrt k : ℂ)) ≠ 0 := by
    intro he; apply h1
    field_simp at he ⊢
    linear_combination he
  have h4 : 1 - (Z θ / (Real.sqrt k : ℂ)) * (Z s / (Real.sqrt k : ℂ)) ≠ 0 := by
    intro he; apply h2
    field_simp at he ⊢
    rw [h.sqrt_sq] at he
    linear_combination -he
  rw [row1, mul_add]
  simp only [H,snArc,Z_neg]
  congr 1
  · rw [← mul_assoc]
    congr 1
    conv_rhs => rw [← mul_div_assoc]
    rw [div_eq_div_iff h3 h1]
    field_simp
    rw [h.sqrt_sq]; ring
  · rw [← mul_assoc]
    congr 1
    conv_rhs => rw [← mul_div_assoc]
    rw [div_eq_div_iff h4 h2]
    field_simp
    rw [h.sqrt_sq]
    ring

lemma row_second (h : Modulus k) (θ s : ℝ) (u v : ℂ) :
    row2 k (snArc k θ) (snArc k s) u v =
      -(Real.sqrt k : ℂ) * (H k (Z θ) (Z s) * u + H k (Z θ) (Z (-s)) * v) := by
  have hz := Z_ne θ
  have hw := Z_ne s
  have hr := h.sqrt_ne
  have h1 := hnz h (Z_norm θ) (Z_norm s)
  have h2 := hnz h (Z_norm θ) (Z_norm (-s))
  simp only [Z_neg] at h2
  have h3 : 1 - (k:ℂ)^2 * (Z θ / (Real.sqrt k : ℂ)) * (Z s / (Real.sqrt k : ℂ)) ≠ 0 := by
    intro he; apply h1
    field_simp at he
    rw [h.sqrt_sq] at he
    exact mul_left_cancel₀ h.ne (by linear_combination he)
  have h4 : (k:ℂ) * (Z θ / (Real.sqrt k : ℂ)) - Z s / (Real.sqrt k : ℂ) ≠ 0 := by
    intro he; apply h2
    field_simp at he ⊢
    linear_combination -he
  rw [row2, mul_add,sub_eq_add_neg]
  simp only [H,snArc,Z_neg]
  congr 1
  · rw [← mul_assoc]
    congr 1
    conv_rhs => rw [← mul_div_assoc]
    rw [div_eq_div_iff h3 h1]
    field_simp
    rw [h.sqrt_sq]; ring
  · rw [← mul_assoc,← neg_mul]
    congr 1
    rw [← neg_div]
    conv_rhs => rw [← mul_div_assoc]
    rw [div_eq_div_iff h4 h2]
    field_simp
    rw [h.sqrt_sq]; ring

end

/-! ## A generating function from a bounded sequence -/

section

def BSeq (D : ℝ) (m : SeqC) := ∀ j, ‖m j‖ ≤ D
def limSeq (m : SeqC) := ∃ D, BSeq D m

def poly (k : ℝ) (m : SeqC) (z : ℂ) (j : ℕ) :=
  (k:ℂ)^j * (z^(j+1)*m j - z^j*m (j+1))

variable {D k : ℝ} {m : SeqC} {z : ℂ}

lemma BSeq.pos (hm : BSeq D m) : 0 ≤ D := (norm_nonneg _).trans (hm 0)

lemma BSeq.bdd (hm : BSeq D m) : limSeq m := ⟨_,hm⟩

lemma poly_le (h : Modulus k) (hm : BSeq D m) (hz : ‖z‖ = 1) (j : ℕ) :
    ‖poly k m z j‖ ≤ k^j * (2 * D) := by
  rw [poly, norm_mul, norm_pow, h.norm]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg h.pos.le _)
  apply (norm_sub_le _ _).trans
  simp only [norm_mul, norm_pow, hz, one_pow,one_mul]
  linarith [hm j,hm (j+1)]

lemma series_sum (h : Modulus k) (hm : limSeq m) (hz : ‖z‖ = 1) :
    HasSum (fun j => C k * poly k m z j) (series k m z) := by
  obtain ⟨D,hD⟩ := hm
  have hs : Summable (poly k m z) := Summable.of_norm_bounded
    ((summable_geometric_of_lt_one h.pos.le h.lt).mul_right (2*D)) (poly_le h hD hz)
  exact hs.hasSum.mul_left _

lemma series_cont (h : Modulus k) (hm : limSeq m) :
    Continuous (fun s => series k m (Z s)) := by
  obtain ⟨D,hD⟩ := hm
  have hu : ∀ j, Continuous (fun s => poly k m (Z s) j) := by
    intro j; unfold poly Z; fun_prop
  exact continuous_const.mul (continuous_tsum hu
    ((summable_geometric_of_lt_one h.pos.le h.lt).mul_right (2*D))
    (fun j s => poly_le h hD (Z_norm s) j))

lemma build_cont (h : Modulus k) (hm : limSeq m) (L : ℂ) :
    Continuous (build k L m) :=
  ((series_cont h hm).comp continuous_neg).div_const _ |>.prodMk
    ((series_cont h hm).neg.div_const _)

lemma h_expand (h : Modulus k) (hz : ‖z‖ = 1) {w : ℂ} (hw : ‖w‖ = 1) :
    HasSum (poly k (fun j => w^j) z) (H k z w) := by
  have hi : ‖(k:ℂ)*z*w‖ < 1 := by simpa only [norm_mul,h.norm,hz,hw,mul_one] using h.lt
  rw [H,div_eq_mul_inv]
  refine ((hasSum_geometric_of_norm_lt_one hi).mul_left _).congr_fun ?_
  intro j
  simp only [poly, pow_succ, mul_pow]; ring

end

/-! ## The moments and the kernel expansion -/

section

def density (k : ℝ) (X : Wave) (s : ℝ) : SeqC := fun j =>
  (weight k s : ℂ) * (Z s^j * (X s).1 + Z (-s)^j * (X s).2)

def raw (k : ℝ) (X : Wave) (z : ℂ) (s : ℝ) :=
  (weight k s : ℂ) * (H k z (Z s) * (X s).1 + H k z (Z (-s)) * (X s).2)

variable {k : ℝ} {X : Wave} {z : ℂ}

lemma density_cont (h : Modulus k) (hx : ContinuousOn X arc) (j : ℕ) :
    ContinuousOn (fun s => density k X s j) arc := by
  exact (weight_cont h).continuousOn.mul (((Z_cont.pow j).continuousOn.mul hx.fst).add
    ((((Z_cont.comp continuous_neg).pow j).continuousOn.mul hx.snd)))

lemma gd (h : Modulus k) (hx : ContinuousOn X arc) :
    ∃ D, ∀ s ∈ arc, BSeq D (density k X s) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hx.fst
  obtain ⟨N,hN⟩ := isCompact_Icc.exists_bound_of_continuousOn hx.snd
  refine ⟨(1-k)⁻¹ * (M+N),?_⟩
  intro s hs j
  rw [density,norm_mul]
  apply mul_le_mul (weight_bound h s) _ (norm_nonneg _) (inv_nonneg.mpr h.gap.le)
  apply (norm_add_le _ _).trans
  simp only [norm_mul,norm_pow,Z_norm,one_pow,one_mul]
  exact add_le_add (hM s hs) (hN s hs)

lemma arc_bound {f : ℝ → ℂ} {D : ℝ} (hb : ∀ s ∈ arc, ‖f s‖ ≤ D) :
    ‖∫ s in arc, f s‖ ≤ D * π := by
  simpa only [arc, Real.volume_real_Icc,sub_zero,max_eq_left Real.pi_pos.le] using
    norm_setIntegral_le_of_norm_le_const (μ := volume) isCompact_Icc.measure_lt_top hb

lemma mom_lim (h : Modulus k) (hx : ContinuousOn X arc) : limSeq (moment k X) := by
  obtain ⟨D,hD⟩ := gd h hx
  exact ⟨D*π,fun j => arc_bound (fun s hs => hD s hs j)⟩

lemma raw_hasSum (h : Modulus k) (hz : ‖z‖ = 1) (s : ℝ) (X : Wave) :
    HasSum (poly k (density k X s) z) (raw k X z s) := by
  refine ((((h_expand h hz (Z_norm s)).mul_right (X s).1).add
    ((h_expand h hz (Z_norm (-s))).mul_right (X s).2)).mul_left (weight k s : ℂ)).congr_fun ?_
  intro j; unfold poly density; ring

lemma poly_int (h : Modulus k) (hx : ContinuousOn X arc) (z : ℂ) (j : ℕ) :
    (∫ s in arc, poly k (density k X s) z j) = poly k (moment k X) z j := by
  unfold poly
  have hi (i : ℕ) : IntegrableOn (fun s => density k X s i) arc :=
    (density_cont h hx i).integrableOn_Icc
  rw [integral_const_mul, integral_sub ((hi j).const_mul _) ((hi (j+1)).const_mul _),
    integral_const_mul,integral_const_mul]
  rfl

lemma series_raw (h : Modulus k) (hx : ContinuousOn X arc) (hz : ‖z‖ = 1) :
    C k * (∫ s in arc, raw k X z s) = series k (moment k X) z := by
  obtain ⟨D,hD⟩ := gd h hx
  have hc (j : ℕ) : ContinuousOn (fun s => poly k (density k X s) z j) arc :=
    continuousOn_const.mul ((continuousOn_const.mul (density_cont h hx j)).sub
      (continuousOn_const.mul (density_cont h hx (j+1))))
  have hi := exch h (F := fun j s => poly k (density k X s) z j) (2*D) hc
    (fun j s hs => poly_le h (hD s hs) hz j) (fun s _ => raw_hasSum h hz s X)
  simp_rw [fun j => poly_int h hx z j] at hi
  exact (hi.mul_left _).unique (series_sum h (mom_lim h hx) hz)

end

/-! ## Reconstruction of the two components -/

section

variable {k : ℝ} {X : Wave} {L : ℂ}

lemma expand_action (h : Modulus k) (hx : ContinuousOn X arc) (θ : ℝ) :
    action k X θ =
      (series k (moment k X) (Z (-θ)), -series k (moment k X) (Z θ)) := by
  rw [← series_raw h hx (Z_norm (-θ)), ← series_raw h hx (Z_norm θ)]
  simp only [action, row_first h, row_second h]
  have h₁ (s : ℝ) :
      (weight k s : ℂ) * ((Real.sqrt k : ℂ) * (H k (Z (-θ)) (Z s) * (X s).1 +
        H k (Z (-θ)) (Z (-s)) * (X s).2)) =
        (Real.sqrt k : ℂ) * raw k X (Z (-θ)) s := by unfold raw; ring
  have h₂ (s : ℝ) :
      (weight k s : ℂ) * (-(Real.sqrt k : ℂ) * (H k (Z θ) (Z s) * (X s).1 +
        H k (Z θ) (Z (-s)) * (X s).2)) =
        -(Real.sqrt k : ℂ) * raw k X (Z θ) s := by unfold raw; ring
  simp_rw [h₁,h₂]
  rw [integral_const_mul,integral_const_mul,C]
  congr 1 <;> ring

lemma eq_build (h : Modulus k) (hL : L ≠ 0) (hx : ContinuousOn X arc) :
    (∀ s ∈ arc, action k X s = L • X s) ↔ EqOn X (build k L (moment k X)) arc := by
  unfold EqOn
  simp only [expand_action h hx, build, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  constructor
  · intro ha s hs
    obtain ⟨h1,h2⟩ := ha s hs
    rw [h1,h2,mul_div_cancel_left₀ _ hL,mul_div_cancel_left₀ _ hL]
    exact ⟨rfl,rfl⟩
  · intro ha s hs
    obtain ⟨h1,h2⟩ := ha hs
    rw [h1,h2,mul_div_cancel₀ _ hL,mul_div_cancel₀ _ hL]
    exact ⟨rfl,rfl⟩

end

/-! ## Extraction of Fourier coefficients -/

def trig (r j : ℕ) (s : ℝ) := Z s ^ r * Z (-s) ^ j

lemma trig_cont (r j : ℕ) : Continuous (trig r j) :=
  (Z_cont.pow r).mul ((Z_cont.comp continuous_neg).pow j)

lemma trig_exp (r j : ℕ) (s : ℝ) :
    trig r j s = Complex.exp ((s:ℂ) * (((r:ℂ)-j)*Complex.I)) := by
  unfold trig Z
  rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_add]
  push_cast; congr 1; ring

lemma trig_deriv (r j : ℕ) (s : ℝ) :
    HasDerivAt (trig r j) (trig r j s * (((r:ℂ)-j)*Complex.I)) s := by
  have h := ((hasDerivAt_id' (s:ℂ)).comp_ofReal.mul_const (((r:ℂ)-j)*Complex.I)).cexp
  simp only [one_mul] at h
  simp_rw [funext (trig_exp r j)]
  exact h

lemma trig_zero (r j : ℕ) (hne : r ≠ j) :
    (∫ s in arc, trig r j s + trig j r s) = 0 := by
  let c := ((r:ℂ)-j)*Complex.I
  have hn : c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hne)) Complex.I_ne_zero
  have hd (s : ℝ) : HasDerivAt (fun t => (trig r j t - trig j r t)/c)
      (trig r j s + trig j r s) s := by
    have hi := ((trig_deriv r j s).sub (trig_deriv j r s)).div_const c
    rw [show (trig r j s * (((r:ℂ)-j)*Complex.I) -
       trig j r s * (((j:ℂ)-r)*Complex.I)) / c = trig r j s + trig j r s from
        (div_eq_iff hn).mpr (by unfold c; ring)] at hi
    exact hi
  rw [arc, integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (((trig_cont r j).add (trig_cont j r)).intervalIntegrable _ _)]
  have hv : Z π = -1 := Complex.exp_pi_mul_I
  simp [trig,hv, mul_comm]

lemma orthogonal (r j : ℕ) :
    (∫ s in arc, trig r j s + trig j r s) =
      if r = j then 2 * (π:ℂ) else 0 := by
  by_cases h : r = j
  · subst j
    simp only [trig_exp, sub_self, zero_mul, mul_zero, Complex.exp_zero, if_true]
    rw [setIntegral_const, Complex.real_smul, arc,Real.volume_real_Icc,sub_zero,
      max_eq_left Real.pi_pos.le]
    ring
  · rw [if_neg h]
    exact trig_zero r j h

/-! ## Testing with an arbitrary continuous weight -/

section

def fourier (W : ℝ → ℂ) (σ : ℂ) (r j : ℕ) (s : ℝ) :=
  W s * (trig r j s + σ * trig j r s)

def test (W : ℝ → ℂ) (σ : ℂ) (r j : ℕ) :=
  ∫ s in arc, fourier W σ r j s

def probe (W : ℝ → ℂ) (σ : ℂ) (r : ℕ) (F : ℂ → ℂ) (s : ℝ) :=
  W s * (Z s ^ r * F (Z (-s)) + σ * (Z (-s) ^ r * F (Z s)))

variable {W : ℝ → ℂ} {k D : ℝ} {m : SeqC}

lemma probe_cont (hw : Continuous W) (σ : ℂ) (r : ℕ) (k : ℝ)
    (m : SeqC) (j : ℕ) :
    Continuous (probe W σ r (fun z => poly k m z j)) := by
  unfold probe poly; have := Z_cont; fun_prop

lemma probe_poly (h : Modulus k) (hm : BSeq D m) (σ : ℂ)
    (r j : ℕ) (s : ℝ) {M : ℝ} (hw : ‖W s‖ ≤ M) :
    ‖probe W σ r (fun z => poly k m z j) s‖ ≤ k^j * (M * ((1+‖σ‖) * (2*D))) := by
  rw [probe, norm_mul]
  have hp := (norm_nonneg _).trans hw
  apply le_trans (mul_le_mul hw (norm_add_le _ _) (norm_nonneg _) hp)
  simp only [norm_mul,norm_pow,Z_norm,one_pow,one_mul]
  have hl := mul_le_mul_of_nonneg_left (poly_le h hm (Z_norm s) j) (norm_nonneg σ)
  apply (mul_le_mul_of_nonneg_left (add_le_add (poly_le h hm (Z_norm (-s)) j) hl) hp).trans
  exact le_of_eq (by ring)

lemma poly_integral (hw : Continuous W) (σ : ℂ) (r : ℕ) (k : ℝ) (m : SeqC) (j : ℕ) :
    (∫ s in arc, probe W σ r (fun z => poly k m z j) s) =
      (k:ℂ)^j * (test W σ r (j+1)*m j - test W σ r j*m (j+1)) := by
  have he (s : ℝ) : probe W σ r (fun z => poly k m z j) s =
      (k:ℂ)^j * (fourier W σ r (j+1) s * m j - fourier W σ r j s * m (j+1)) := by
    unfold probe poly fourier trig; ring
  have hi (j : ℕ) : IntegrableOn (fourier W σ r j) arc :=
    (hw.mul ((trig_cont r j).add (continuous_const.mul (trig_cont j r)))).continuousOn.integrableOn_Icc
  simp_rw [he]
  rw [integral_const_mul, integral_sub ((hi (j+1)).mul_const _) ((hi j).mul_const _),
    integral_mul_const, integral_mul_const]; rfl

end

/-! ## The matrix on the moment sequence -/

section

variable {W : ℝ → ℂ} {k : ℝ} {m : SeqC}

lemma probe_sum (h : Modulus k) (hm : limSeq m) (hw : Continuous W) (σ : ℂ) (r : ℕ) :
    HasSum (fun j : ℕ => C k * ((k:ℂ)^j *
      (test W σ r (j+1)*m j - test W σ r j*m (j+1))))
      (∫ s in arc, probe W σ r (series k m) s) := by
  obtain ⟨D,hD⟩ := hm
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := π)).exists_bound_of_continuousOn hw.continuousOn
  let f := fun j s => C k * probe W σ r (fun z => poly k m z j) s
  have hi (j : ℕ) : (∫ s in arc, f j s) =
      C k * ((k:ℂ)^j * (test W σ r (j+1)*m j - test W σ r j*m (j+1))) := by
    unfold f
    rw [integral_const_mul, poly_integral hw]
  simp_rw [← hi]
  refine exch h (F := f) (‖C k‖ * (M * ((1+‖σ‖) * (2*D)))) ?_ ?_ ?_
  · exact fun j => (continuous_const.mul (probe_cont hw σ r k m j)).continuousOn
  · intro j s hs
    unfold f; rw [norm_mul]
    apply (mul_le_mul_of_nonneg_left (probe_poly h hD σ r j s (hM s hs))
      (norm_nonneg (C k))).trans
    exact le_of_eq (by ring)
  · intro s _
    refine ((((series_sum h hD.bdd (Z_norm (-s))).mul_left (Z s ^ r)).add
      (((series_sum h hD.bdd (Z_norm s)).mul_left (Z (-s) ^ r)).mul_left σ)).mul_left
      (W s)).congr_fun ?_
    intro j; unfold f probe; ring

lemma J_test (k : ℝ) (r j : ℕ) :
    test (fun t => (weight k t : ℂ)) (-1) r j = J k r j := by
  unfold test J
  apply setIntegral_congr_fun measurableSet_Icc
  intro s _
  simp only [fourier,trig]
  ring

lemma step_build (h : Modulus k) (hm : limSeq m) (L : ℂ) :
    moment k (build k L m) = step k L m := by
  funext r
  have hs := probe_sum h hm (weight_cont h) (-1) r
  simp_rw [J_test] at hs
  have he (s : ℝ) : density k (build k L m) s r =
      L⁻¹ * probe (fun t => (weight k t : ℂ)) (-1) r (series k m) s := by
    simp only [density,build,probe]
    ring
  change (∫ s in arc, density k (build k L m) s r) = _
  simp_rw [he]
  rw [integral_const_mul, ← hs.tsum_eq, tsum_mul_left, step]
  ring

end

/-! ## The nullspace of the original integral operator -/

section

variable {k : ℝ} {m : SeqC}

lemma detect (h : Modulus k) (hm : limSeq m)
    (hz : ∀ s ∈ arc, series k m (Z (-s)) = 0 ∧ series k m (Z s) = 0)
    (n : ℕ) : m n = (k:ℂ) * m (n+2) := by
  let c := 2 * (π:ℂ)
  have hc : c ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hs := probe_sum h hm (continuous_const (y := (1:ℂ))) 1 (n+1)
  have hi : (∫ s in arc, probe (fun _ => 1) 1 (n+1) (series k m) s) = 0 := by
    trans ∫ _ in arc, (0:ℂ)
    · apply setIntegral_congr_fun measurableSet_Icc
      intro s ht
      simp only [probe,(hz s ht).1,(hz s ht).2,mul_zero,add_zero]
    · simp
  rw [hi] at hs
  simp only [test, fourier,one_mul,orthogonal] at hs
  let a := (k:ℂ)^n * (c * m n)
  let b := (k:ℂ)^(n+1) * (c * m (n+2))
  have he : C k * (a-b) = 0 := by
    refine HasSum.unique ?_ hs
    refine (((hasSum_ite_eq' n a).sub (hasSum_ite_eq' (n+1) b)).mul_left (C k)).congr_fun ?_
    intro j
    by_cases hj : n = j
    · subst j
      simp only [ite_true, Nat.succ_ne_self, if_false, zero_mul,sub_zero,a,c]
    · by_cases hl : n+1 = j
      · subst j
        simp only [ite_true, Nat.succ_inj, Nat.ne_of_lt (Nat.lt_succ_self n),
          if_false, zero_mul,zero_sub,b,c]
        ring
      · simp [hl,hj]
  have he' := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left h.C_ne)
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero n h.ne) hc)
  calc
    _ = a := mul_assoc _ _ _
    _ = b := he'
    _ = _ := by unfold b; ring

lemma geo_zero {q M : ℝ} (ha : 0 ≤ q) (hb : q < 1)
    (hu : ∀ b : ℕ, BSeq (q^b * M) m) : m = 0 := by
  funext n
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one ha hb).mul_const M
  rw [zero_mul] at hl
  exact ge_of_tendsto hl (Eventually.of_forall fun b => hu b n)

lemma zero_test (h : Modulus k) (X : Wave) (hx : ContinuousOn X arc) :
    (∀ s ∈ arc, action k X s = 0) ↔ ∀ r, moment k X r = 0 := by
  simp only [expand_action h hx,Prod.mk_eq_zero,neg_eq_zero]
  constructor
  · intro hz
    obtain ⟨M,hM⟩ := mom_lim h hx
    have he := detect h hM.bdd hz
    have hz' : moment k X = 0 := by
      apply geo_zero (M := M) h.pos.le h.lt
      intro b
      induction b with
      | zero => simpa using hM
      | succ b ih =>
        intro r
        rw [he r,norm_mul,h.norm,pow_succ',mul_assoc]
        exact mul_le_mul_of_nonneg_left (ih _) h.pos.le
    rw [hz']
    exact fun _ => rfl
  · intro hz s _
    simp [series,hz]

end

/-! ## Explicit zero modes and the nonzero spectral problem -/

section

variable {k : ℝ} {L : ℂ} {X Y : Wave} {m : SeqC}

lemma zero_family (h : Modulus k) (j : ℕ) : eigen k 0 (zeroWave k j) := by
  have hc : ContinuousOn (zeroWave k j) arc :=
    (((Z_cont.pow _).div (weight_cont h) (weight_ne h)).prodMk
      (((Z_cont.comp continuous_neg).pow _).div (weight_cont h) (weight_ne h))).continuousOn
  refine ⟨hc, ⟨0,⟨le_rfl,Real.pi_pos.le⟩, ?_⟩,?_⟩
  · exact fun hz => div_ne_zero (pow_ne_zero (j+1) (Z_ne 0)) (weight_ne h 0)
      (congrArg Prod.fst hz)
  · simp only [zero_smul]
    apply (zero_test h _ hc).mpr
    intro r
    rw [moment,← trig_zero (r+(j+1)) 0 (by omega)]
    apply setIntegral_congr_fun measurableSet_Icc
    intro s _
    simp only [zeroWave,trig,pow_zero,pow_add]
    field_simp [weight_ne h s]

lemma moment_congr (k : ℝ) (he : EqOn X Y arc) : moment k X = moment k Y := by
  funext r
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hs
  simp only [he hs]

def fixed (k : ℝ) (L : ℂ) (m : SeqC) := limSeq m ∧ m ≠ 0 ∧ step k L m = m

lemma seq_eigen (h : Modulus k) (hL : L ≠ 0) (X : Wave) :
    eigen k L X ↔ ∃ m, fixed k L m ∧ EqOn X (build k L m) arc := by
  constructor
  · rintro ⟨hx,⟨s,hs,hne⟩,ha⟩
    have hb := (eq_build h hL hx).mp ha
    have hm := mom_lim h hx
    refine ⟨moment k X, ⟨hm,?_,?_⟩, hb⟩
    · intro hz
      apply hne
      rw [hb hs,hz]
      simp [build,series,Prod.mk_eq_zero]
    · rw [← step_build h hm,← moment_congr k hb]
  · rintro ⟨m,⟨hm,hne,hs⟩,hb⟩
    have hx := (build_cont h hm L).continuousOn.congr hb
    have he : moment k X = m := (moment_congr k hb).trans ((step_build h hm L).trans hs)
    refine ⟨hx,?_,(eq_build h hL hx).mpr (by rw [he]; exact hb)⟩
    by_contra! hz
    apply hne
    rw [← he, moment_congr k (Y := 0) (fun s hs => hz s hs)]
    funext r
    simp [moment]

end

/-! ## Estimates on the infinite matrix -/

section

variable {k M : ℝ} {L : ℂ} {m : SeqC} {N : ℕ}

lemma bound_nn (k : ℝ) (L : ℂ) : 0 ≤ bound k L := by unfold bound; positivity

lemma rate_nn (h : Modulus k) (L : ℂ) (N : ℕ) : 0 ≤ rate k L N :=
  mul_nonneg (bound_nn k L) (pow_nonneg h.pos.le N)

lemma rate_exists (h : Modulus k) (L : ℂ) : ∃ N, rate k L N < 1 := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one h.pos.le h.lt).const_mul (bound k L)
  rw [mul_zero] at ht
  exact (ht.eventually (gt_mem_nhds zero_lt_one)).exists

lemma J_le (h : Modulus k) (r j : ℕ) : ‖J k r j‖ ≤ (1-k)⁻¹ * 2 * π := by
  apply arc_bound
  intro s _
  rw [norm_mul]
  apply mul_le_mul (weight_bound h s) _ (norm_nonneg _) (inv_nonneg.mpr h.gap.le)
  apply (norm_sub_le _ _).trans
  simp only [norm_mul,norm_pow,Z_norm,one_pow]
  norm_num

def entry (k : ℝ) (L : ℂ) (r : ℕ) (m : SeqC) (j : ℕ) :=
  C k / L * ((k:ℂ)^j * (J k r (j+1) * m j - J k r j * m (j+1)))

lemma step_eq (k : ℝ) (L : ℂ) (m : SeqC) (r : ℕ) :
    step k L m r = ∑' j, entry k L r m j := by
  rw [step,← tsum_mul_left]
  rfl

def pref (k : ℝ) (L : ℂ) := 4 * π * ‖C k / L‖ * (1-k)⁻¹

lemma entry_le (h : Modulus k) (hm : BSeq M m) (L : ℂ) (r j : ℕ) :
    ‖entry k L r m j‖ ≤ k^j * (pref k L * M) := by
  simp only [entry,norm_mul,norm_pow,h.norm]
  have ha (l p : ℕ) : ‖J k r l * m p‖ ≤ (1-k)⁻¹ * 2 * π * M := by
    rw [norm_mul]
    exact mul_le_mul (J_le h _ _) (hm p) (norm_nonneg _)
      ((norm_nonneg _).trans (J_le h r l))
  have hu := (norm_sub_le _ _).trans (add_le_add (ha (j+1) j) (ha j (j+1)))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu
    (pow_nonneg h.pos.le _)) (norm_nonneg (C k / L))).trans ?_
  exact le_of_eq (by unfold pref; ring)

lemma entry_summable (h : Modulus k) (hm : limSeq m) (L : ℂ) (r : ℕ) :
    Summable (entry k L r m) := by
  obtain ⟨M,hM⟩ := hm
  exact Summable.of_norm_bounded
    ((summable_geometric_of_lt_one h.pos.le h.lt).mul_right (pref k L*M))
    (entry_le h hM L r)

lemma geo_le {q D : ℝ} {f : SeqC} (ha : 0 ≤ q) (hb : q < 1)
    (hf : ∀ i, ‖f i‖ ≤ q^i * D) :
    ‖∑' i, f i‖ ≤ (1-q)⁻¹ * D := by
  have hu := (summable_geometric_of_lt_one ha hb).mul_right D
  have hs := (Summable.of_norm_bounded hu hf).norm
  apply (norm_tsum_le_tsum_norm hs).trans
  apply (hs.tsum_le_tsum hf hu).trans
  rw [tsum_mul_right, tsum_geometric_of_lt_one ha hb]

end

/-! ## Removing finitely many coordinates makes the tail a contraction -/

section

variable {k M : ℝ} {L : ℂ} {m : SeqC} {N : ℕ}

lemma step_shift (h : Modulus k) (hm : BSeq M m) (L : ℂ)
    (hvan : ∀ j, j < N → m j = 0 ∧ m (j+1) = 0) :
    BSeq (rate k L N * M) (step k L m) := by
  intro r
  have he : ∑ j ∈ Finset.range N, entry k L r m j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    obtain ⟨h1,h2⟩ := hvan j (Finset.mem_range.mp hj)
    simp only [entry,h1,h2,mul_zero, sub_zero]
  rw [step_eq,← (entry_summable h hm.bdd L r).sum_add_tsum_nat_add N,he,zero_add]
  have hk (i : ℕ) : ‖entry k L r m (i+N)‖ ≤ k^i * (k^N * (pref k L * M)) := by
    apply (entry_le h hm L r (i+N)).trans
    rw [pow_add,mul_assoc]
  apply (geo_le h.pos.le h.lt hk).trans
  exact le_of_eq (by unfold rate bound pref; rw [div_eq_mul_inv _ ((1-k)^2),← inv_pow]; ring)

lemma step_le (h : Modulus k) (hm : BSeq M m) (L : ℂ) :
    BSeq (bound k L * M) (step k L m) := by
  simpa only [rate,pow_zero,mul_one] using
    step_shift (N := 0) h hm L (by intro j hj; omega)

lemma step_lim (h : Modulus k) (hm : limSeq m) (L : ℂ) : limSeq (step k L m) := by
  obtain ⟨M,hM⟩ := hm
  exact (step_le h hM L).bdd

def cut (N : ℕ) (m : SeqC) : SeqC := fun j => if N < j then m j else 0

lemma BSeq.cut_bound (hm : BSeq M m) (N : ℕ) : BSeq M (cut N m) := by
  intro j
  unfold cut
  split
  · exact hm j
  · simpa only [norm_zero] using hm.pos

lemma tail_le (h : Modulus k) (hm : BSeq M m) (L : ℂ) (N : ℕ) :
    BSeq (rate k L N * M) (tailStep k L N m) := by
  apply step_shift h (hm.cut_bound N)
  intro j hj
  simp only [cut, if_neg (by omega : ¬N < j),if_neg (by omega : ¬N < j+1), and_self]

lemma tail_unique (h : Modulus k) (hq : rate k L N < 1)
    (hm : limSeq m) (he : tailStep k L N m = m) : m = 0 := by
  obtain ⟨M,hM⟩ := hm
  apply geo_zero (M := M) (rate_nn h L N) hq
  intro b
  induction b with
  | zero => simpa using hM
  | succ b ih =>
    rw [pow_succ',mul_assoc,← he]
    exact tail_le h ih L N

end

/-! ## Linearity on bounded sequences -/

section

variable {k : ℝ} {L : ℂ} {m p : SeqC} {N : ℕ}

lemma limSeq.zero : limSeq 0 := ⟨0,fun j => by simp⟩

lemma limSeq.add (hm : limSeq m) (hp : limSeq p) : limSeq (m+p) := by
  obtain ⟨a,ha⟩ := hm
  obtain ⟨b,hb⟩ := hp
  exact ⟨a+b,fun j => (norm_add_le _ _).trans (add_le_add (ha j) (hb j))⟩

lemma limSeq.smul (hm : limSeq m) (c : ℂ) : limSeq (c • m) := by
  obtain ⟨a,ha⟩ := hm
  refine ⟨‖c‖*a, fun j => ?_⟩
  rw [Pi.smul_apply,norm_smul]
  exact mul_le_mul_of_nonneg_left (ha j) (norm_nonneg _)

lemma limSeq.sub (hm : limSeq m) (hp : limSeq p) : limSeq (m-p) := by
  simpa only [sub_eq_add_neg,neg_one_smul] using hm.add (hp.smul (-1))

lemma limSeq.trunc (hm : limSeq m) (N : ℕ) : limSeq (cut N m) := by
  obtain ⟨a,ha⟩ := hm
  exact (ha.cut_bound N).bdd

lemma step_add (h : Modulus k) (hm : limSeq m) (hp : limSeq p) (L : ℂ) :
    step k L (m+p) = step k L m + step k L p := by
  funext r
  simp only [step_eq,Pi.add_apply]
  rw [← (entry_summable h hm L r).tsum_add (entry_summable h hp L r)]
  apply tsum_congr
  intro j
  simp only [entry,Pi.add_apply]
  ring

lemma step_smul (k : ℝ) (L c : ℂ) (m : SeqC) : step k L (c • m) = c • step k L m := by
  funext r
  simp only [step_eq,Pi.smul_apply,smul_eq_mul]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro j
  simp only [entry,Pi.smul_apply,smul_eq_mul]
  ring

lemma cut_add (N : ℕ) (m p : SeqC) : cut N (m+p) = cut N m + cut N p := by
  funext j
  unfold cut
  simp only [Pi.add_apply]
  split <;> simp

lemma cut_smul (N : ℕ) (c : ℂ) (m : SeqC) : cut N (c • m) = c • cut N m := by
  funext j
  unfold cut
  simp only [Pi.smul_apply]
  split <;> simp

lemma tail_add (h : Modulus k) (hm : limSeq m) (hp : limSeq p) (L : ℂ) (N : ℕ) :
    tailStep k L N (m+p) = tailStep k L N m + tailStep k L N p := by
  change step k L (cut N (m+p)) = _
  rw [cut_add,step_add h (hm.trunc N) (hp.trunc N)]
  rfl

lemma tail_smul (k : ℝ) (L : ℂ) (N : ℕ) (c : ℂ) (m : SeqC) :
    tailStep k L N (c • m) = c • tailStep k L N m := by
  change step k L (cut N (c • m)) = _
  rw [cut_smul,step_smul]
  rfl

lemma tail_sub (h : Modulus k) (hm : limSeq m) (hp : limSeq p) (L : ℂ) (N : ℕ) :
    tailStep k L N (m-p) = tailStep k L N m - tailStep k L N p := by
  have ha := tail_add h hm (hp.smul (-1)) L N
  rw [tail_smul] at ha
  simpa only [sub_eq_add_neg,neg_one_smul] using ha

end

/-! ## Convergent columns and the double sum -/

section

variable {k : ℝ} {L : ℂ} {N : ℕ}

lemma inc_one (i : Fin (N+1)) : BSeq 1 (inc i) := by
  intro j
  unfold inc
  split <;> simp

lemma term_succ (k : ℝ) (L : ℂ) (i : Fin (N+1)) (b : ℕ) :
    term k L i (b+1) = tailStep k L N (term k L i b) :=
  iterate_succ_apply' (tailStep k L N) b _

lemma term_le (h : Modulus k) (L : ℂ) (i : Fin (N+1)) (b : ℕ) :
    BSeq (rate k L N ^ b * bound k L) (term k L i b) := by
  induction b with
  | zero =>
    simpa only [pow_zero,one_mul,term,iterate_zero_apply,mul_one] using step_le h (inc_one i) L
  | succ b ih =>
    rw [term_succ,pow_succ',mul_assoc]
    exact tail_le h ih L N

lemma term_sum (h : Modulus k) (hq : rate k L N < 1) (i : Fin (N+1)) (r : ℕ) :
    Summable (fun b => term k L i b r) :=
  Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (rate_nn h L N) hq).mul_right (bound k L))
    (fun b => term_le h L i b r)

lemma column_lim (h : Modulus k) (hq : rate k L N < 1) (i : Fin (N+1)) :
    limSeq (column k L i) :=
  ⟨(1-rate k L N)⁻¹ * bound k L,fun r =>
    geo_le (rate_nn h L N) hq (fun b => term_le h L i b r)⟩

lemma term_cut_sum (h : Modulus k) (hq : rate k L N < 1) (i : Fin (N+1)) (j : ℕ) :
    HasSum (fun b => cut N (term k L i b) j) (cut N (column k L i) j) := by
  by_cases hj : N < j
  · simp only [cut,if_pos hj]
    exact (term_sum h hq i j).hasSum
  · simp only [cut,if_neg hj]
    exact hasSum_zero

lemma entry_cut_sum (h : Modulus k) (hq : rate k L N < 1) (i : Fin (N+1)) (r j : ℕ) :
    HasSum (fun b => entry k L r (cut N (term k L i b)) j)
      (entry k L r (cut N (column k L i)) j) :=
  ((((term_cut_sum h hq i j).mul_left _).sub
    ((term_cut_sum h hq i (j+1)).mul_left _)).mul_left _).mul_left _

lemma entry_double (h : Modulus k) (hq : rate k L N < 1) (i : Fin (N+1)) (r : ℕ) :
    Summable (uncurry (fun b j => entry k L r (cut N (term k L i b)) j)) := by
  have hk := summable_geometric_of_lt_one h.pos.le h.lt
  have hr := summable_geometric_of_lt_one (rate_nn h L N) hq
  have hg := hr.mul_of_nonneg hk (fun j => pow_nonneg (rate_nn h L N) j)
    (fun j => pow_nonneg h.pos.le j)
  apply Summable.of_norm_bounded (hg.mul_right (pref k L * bound k L))
  rintro ⟨b,j⟩
  apply (entry_le h ((term_le h L i b).cut_bound N) L r j).trans
  exact le_of_eq (by dsimp only; ring)

lemma column_solves (h : Modulus k) (hq : rate k L N < 1) (i : Fin (N+1)) :
    column k L i = step k L (inc i) + tailStep k L N (column k L i) := by
  funext r
  rw [Pi.add_apply]
  change ∑' b, term k L i b r =
    term k L i 0 r + step k L (cut N (column k L i)) r
  rw [(term_sum h hq i r).tsum_eq_zero_add,step_eq]
  congr 1
  simp_rw [← fun j => (entry_cut_sum h hq i r j).tsum_eq]
  rw [(entry_double h hq i r).tsum_comm]
  apply tsum_congr
  intro b
  rw [term_succ]
  exact step_eq k L (cut N (term k L i b)) r

end

/-! ## Solving for prescribed initial coordinates -/

section

variable {k : ℝ} {L : ℂ} {N : ℕ} {m : SeqC}

def headSeq {N : ℕ} (y : Fin (N+1) → ℂ) : SeqC := ∑ i, y i • inc i

def frontPart (N : ℕ) (m : SeqC) (i : Fin (N+1)) := m i

lemma split_seq (N : ℕ) (m : SeqC) : headSeq (frontPart N m) + cut N m = m := by
  funext j
  rw [Pi.add_apply,headSeq,Finset.sum_apply]
  by_cases hj : N < j
  · have hi (i : Fin (N+1)) : j ≠ i.val := by omega
    simp only [cut,if_pos hj,Pi.smul_apply,inc,hi,if_false,smul_zero,Finset.sum_const_zero,zero_add]
  · let i : Fin (N+1) := ⟨j,by omega⟩
    rw [Finset.sum_eq_single i]
    · simp [i,inc,frontPart,cut,hj]
    · intro l _ hl
      have hi : j ≠ l.val := fun he => hl (Fin.ext he.symm)
      simp only [Pi.smul_apply,inc,if_neg hi,smul_zero]
    · simp

lemma finite_solve {ι : Type} (h : Modulus k) (L : ℂ) (N : ℕ)
    (x y : ι → SeqC) (hx : ∀ i, limSeq (x i)) (hy : ∀ i, limSeq (y i))
    (he : ∀ i, y i = step k L (x i) + tailStep k L N (y i)) (s : Finset ι) :
    limSeq (∑ i ∈ s, x i) ∧ limSeq (∑ i ∈ s, y i) ∧
    (∑ i ∈ s, y i) = step k L (∑ i ∈ s, x i) + tailStep k L N (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨limSeq.zero,limSeq.zero,?_⟩
    funext r
    simp [tailStep,step]
  | @insert i s hi ih =>
    obtain ⟨hu,hv,hw⟩ := ih
    simp only [Finset.sum_insert hi]
    refine ⟨(hx i).add hu,(hy i).add hv, ?_⟩
    rw [step_add h (hx i) hu,tail_add h (hy i) hv]
    exact ((congrArg₂ (·+·) (he i) hw).trans (add_add_add_comm _ _ _ _))

lemma lift_solves (h : Modulus k) (hq : rate k L N < 1) (y : Fin (N+1) → ℂ) :
    limSeq (headSeq y) ∧ limSeq (lift k L y) ∧
    lift k L y = step k L (headSeq y) + tailStep k L N (lift k L y) := by
  have he : lift k L y = ∑ i, y i • column k L i := by
    funext r
    simp only [lift, Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [he]
  refine finite_solve h L N _ _ (fun i => (inc_one i).bdd.smul (y i))
    (fun i => (column_lim h hq i).smul (y i)) ?_ Finset.univ
  intro i
  rw [step_smul,tail_smul,← smul_add,← column_solves h hq]

end

/-! ## The finite determinant and all eigenfunctions -/

section

variable {k : ℝ} {L : ℂ} {N : ℕ} {m : SeqC}

lemma secular_null (k : ℝ) (L : ℂ) (y : Fin (N+1) → ℂ) :
    (secular k L N).mulVec y = 0 ↔ frontPart N (lift k L y) = y := by
  rw [secular,Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero,eq_comm]
  have he : (Matrix.of (fun r i : Fin (N+1) => column k L i r.val)).mulVec y =
      frontPart N (lift k L y) := by
    funext r
    simp only [Matrix.mulVec,dotProduct, Matrix.of_apply,frontPart,lift]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [he]

lemma fixed_lift (h : Modulus k) (hq : rate k L N < 1) (y : Fin (N+1) → ℂ)
    (hy : y ≠ 0) (he : (secular k L N).mulVec y = 0) : fixed k L (lift k L y) := by
  have hs := (secular_null k L y).mp he
  obtain ⟨ha,hb,hc⟩ := lift_solves h hq y
  refine ⟨hb,?_,?_⟩
  · intro hz
    apply hy
    rw [← hs,hz]
    rfl
  · have hu := split_seq N (lift k L y)
    rw [hs] at hu
    exact (congrArg (step k L) hu.symm).trans ((step_add h ha (hb.trunc N) L).trans hc.symm)

lemma lift_fixed (h : Modulus k) (hq : rate k L N < 1) (hm : fixed k L m) :
    ∃ y : Fin (N+1) → ℂ, y ≠ 0 ∧ (secular k L N).mulVec y = 0 ∧ m = lift k L y := by
  let y := frontPart N m
  obtain ⟨ha,hb,hc⟩ := lift_solves h hq y
  obtain ⟨hd,hne,he⟩ := hm
  have h1 : m = step k L (headSeq y) + tailStep k L N m :=
    he.symm.trans ((congrArg (step k L) (split_seq N m).symm).trans (step_add h ha (hd.trunc N) L))
  have h2 : m = lift k L y := by
    apply sub_eq_zero.mp
    apply tail_unique h hq (hd.sub hb)
    rw [tail_sub h hd hb]
    exact ((congrArg₂ (·-·) h1 hc).trans (add_sub_add_left_eq_sub _ _ _)).symm
  refine ⟨y,?_,(secular_null k L y).mpr ?_,h2⟩
  · intro hz
    apply hne
    rw [h2,hz]
    funext r
    simp [lift]
  · rw [← h2]

lemma full_test (h : Modulus k) (hL : L ≠ 0) (hq : rate k L N < 1) (X : Wave) :
    eigen k L X ↔ ∃ y : Fin (N+1) → ℂ, y ≠ 0 ∧ (secular k L N).mulVec y = 0 ∧
      EqOn X (build k L (lift k L y)) arc := by
  rw [seq_eigen h hL]
  constructor
  · rintro ⟨m,hm,hx⟩
    obtain ⟨y,hy,he,rfl⟩ := lift_fixed h hq hm
    exact ⟨y,hy,he,hx⟩
  · rintro ⟨y,hy,he,hx⟩
    exact ⟨_,fixed_lift h hq y hy he,hx⟩

end

end

end OMA.S_mo_241600

open OMA.S_mo_241600

theorem OMA.solution : type_of% @OMA.S_mo_241600.main := by
  intro k hk h₁
  have h : Modulus k := ⟨hk,h₁⟩
  refine ⟨zero_test h,zero_family h,?_⟩
  intro L hL
  refine ⟨rate_exists h L,?_⟩
  intro N hq
  refine ⟨fun i r => ⟨(term_sum h hq i r).hasSum,?_⟩,?_,full_test h hL hq⟩
  · intro b
    rw [mul_comm]
    exact term_le h L i b r
  · rw [← Matrix.exists_mulVec_eq_zero_iff]
    constructor
    · rintro ⟨X,hx⟩
      obtain ⟨y,hy,he,_⟩ := (full_test h hL hq X).mp hx
      exact ⟨y,hy,he⟩
    · rintro ⟨y,hy,he⟩
      exact ⟨build k L (lift k L y),(full_test h hL hq _).mpr ⟨y,hy,he,fun _ _ => rfl⟩⟩
