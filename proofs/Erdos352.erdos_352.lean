import FormalConjectures.ErdosProblems.«352»
import Mathlib

-- Credit: @yxchen-leo

/-!
Unit-area triangles in sets of area at least 74 (Erdős problem 352).

This develops the normalized chord argument of PR #304214 for mo-218508.
Slightly tighter rational estimates give the strict threshold 220/3.
The final step transfers this to the Euclidean plane, with threshold 74
and the requested orientation. The proof is independent of the other PR.

The four inputs are a polar identity, an expansion of an incidence discrepancy,
a weighted transform estimate, and one-dimensional bounds for a cosine kernel.
Neither an avoidance hypothesis nor a restriction on the size of K occurs in
any input. The signed chord coordinate d runs over the entire real line.

Paper arguments for the analytic inputs are on the Left to Solve board for
mo-218508, notes 2752965 and 2752966, with a different argument in 2752727
and 2752728. The use of X-ray transforms was motivated in part by the earlier
board note by @alinamuliak. All four inputs are proved below.

The weighted estimate uses the support function of a quadratic perspective,
a difference formula for a rational Fourier weight, and an exponential
average to handle tests which are square integrable but need not be integrable.
The normalization is the ordinary Fourier transform with a 2π factor.
-/

namespace ChordRoot

open Set Real MeasureTheory

/-- Twice signed area, as in the mo-218508 statement by @jarrettbranch. -/
def cross (p q r : ℝ × ℝ) := (q.1-p.1)*(r.2-p.2) - (r.1-p.1)*(q.2-p.2)

private theorem exists_nonzero_of_int_ne_zero (f : ℝ → ℝ)
    (h : (∫ u : ℝ, f u) ≠ 0) : ∃ u, f u ≠ 0 := by
  by_contra! hz
  apply h
  simp_rw [hz]
  exact integral_zero ℝ ℝ

private theorem empty_section (K : Set (ℝ × ℝ))
    (free : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, |cross x y z| / 2 ≠ 1) :
  let p := fun (θ s u : ℝ) => (s * cos θ - u * sin θ, s * sin θ + u * cos θ)
  let f := fun (θ s u : ℝ) => K.indicator (fun _ => (1 : ℝ)) (p θ s u)
  let w := fun (θ s : ℝ) => ∫ u : ℝ, f θ s u
  let g := fun (θ s d : ℝ) => ∫ u : ℝ, f θ s u * f θ s (u + d)
  ∀ θ s d t : ℝ, g θ s d ≠ 0 → |d * (s - t)| = 2 → w θ t = 0 := by
  intro p f w g θ s d t hg hdist
  by_contra hw
  obtain ⟨u, hu⟩ := exists_nonzero_of_int_ne_zero
    (fun r => f θ s r * f θ s (r + d)) hg
  obtain ⟨v, hv⟩ := exists_nonzero_of_int_ne_zero (f θ t) hw
  have hx : p θ s u ∈ K := by
    by_contra hx
    simp only [f, indicator_of_notMem hx, zero_mul, ne_eq, not_true_eq_false] at hu
  have hy : p θ s (u+d) ∈ K := by
    by_contra hy
    simp only [f, indicator_of_notMem hy, mul_zero, ne_eq, not_true_eq_false] at hu
  have hz : p θ t v ∈ K := by
    by_contra hz
    simp only [f, indicator_of_notMem hz, ne_eq, not_true_eq_false] at hv
  have hc : cross (p θ s u) (p θ s (u+d)) (p θ t v) = d * (s-t) := by
    calc
      _ = d * (s-t) * (cos θ ^ 2 + sin θ ^ 2) := by
        dsimp [cross, p]
        ring
      _ = _ := by rw [cos_sq_add_sin_sq, mul_one]
  apply free _ hx _ hy _ hz
  rw [hc, hdist]
  norm_num

private theorem physical_difference (K : Set (ℝ × ℝ))
    (free : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, |cross x y z| / 2 ≠ 1) :
  let p := fun (θ s u : ℝ) => (s * cos θ - u * sin θ, s * sin θ + u * cos θ)
  let f := fun (θ s u : ℝ) => K.indicator (fun _ => (1 : ℝ)) (p θ s u)
  let w := fun (θ s : ℝ) => ∫ u : ℝ, f θ s u
  let g := fun (θ s d : ℝ) => ∫ u : ℝ, f θ s u * f θ s (u + d)
  (∫ θ in Ioc (0 : ℝ) π, ∫ s : ℝ, ∫ d : ℝ,
      |d| * g θ s d * (1 - (w θ (s + 2 / d) + w θ (s - 2 / d)) / (2 * w θ s))) =
    (∫ θ in Ioc (0 : ℝ) π, ∫ s : ℝ, ∫ d : ℝ, |d| * g θ s d) := by
  intro p f w g
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun d => ?_)
  by_cases hd : d = 0
  · simp only [hd, abs_zero, zero_mul]
  by_cases hg : g θ s d = 0
  · simp only [hg, mul_zero, zero_mul]
  have hzero : ∀ t : ℝ, |d * (s - t)| = 2 → w θ t = 0 :=
    fun t => empty_section K free θ s d t hg
  have hp : w θ (s + 2 / d) = 0 := by
    apply hzero
    rw [show d * (s - (s + 2 / d)) = -2 by field_simp; ring]
    norm_num
  have hm : w θ (s - 2 / d) = 0 := by
    apply hzero
    rw [show d * (s - (s - 2 / d)) = 2 by field_simp; ring]
    norm_num
  simp only [hp, hm, add_zero, zero_div, sub_zero, mul_one]

private theorem first_band {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : (u * v) ^ 2 ≤ 2 * π ^ 2 / 3) : u * v ≤ (16016 / 10000 : ℝ) ^ 2 := by
  apply (sq_le_sq₀ (by positivity : 0 ≤ u * v) (by positivity)).mp
  have hp : π ^ 2 ≤ (3.141593 : ℝ) ^ 2 := by gcongr; exact pi_lt_d6.le
  linarith only [h, hp]

private theorem remaining_band {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (i : ℕ)
    (h : (u * v) ^ 2 ≤ 5 / (2 * π) ^ 2 * (1 / 36) ^ i) :
    u * v ≤ ((59656 / 100000 : ℝ) * (40825 / 100000) ^ i) ^ 2 := by
  apply (sq_le_sq₀ (by positivity : 0 ≤ u * v) (by positivity)).mp
  refine h.trans ?_
  rw [← pow_mul, mul_pow (59656 / 100000 : ℝ), ← pow_mul, mul_comm i, pow_mul (40825 / 100000 : ℝ)]
  have hp : (3.141592 : ℝ) ^ 2 ≤ π ^ 2 := by gcongr; exact pi_gt_d6.le
  exact mul_le_mul ((div_le_iff₀ (by positivity : 0 < (2 * π) ^ 2)).2
    (by norm_num; linarith)) (pow_le_pow_left₀ (by norm_num) (by norm_num) i)
      (by positivity) (by positivity)

private theorem test_bound {m j u v c : ℝ} (hm : 0 ≤ m) (hu : 0 < u) (hv : 0 < v)
    (hc : 0 ≤ c) (huv : u * v ≤ c ^ 2)
    (h : ∀ t : ℝ, 0 < t → 2 * t * j ^ 2 ≤
      5 * (4 * π) ^ 2 * m ^ 2 * (u ^ 2 + t ^ 2 * v ^ 2)) :
    j ≤ (280993 / 10000 : ℝ) * m * c := by
  have h₁ : j ^ 2 ≤ 5 * (4 * π) ^ 2 * m ^ 2 * (u * v) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * (u / v))
    refine (h (u / v) (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  have hp : π ^ 2 ≤ (3.141593 : ℝ) ^ 2 := by gcongr; exact pi_lt_d6.le
  have hk : 5 * (4 * π) ^ 2 ≤ (280993 / 10000 : ℝ) ^ 2 := by linarith
  by_cases hj : 0 ≤ j
  · apply (sq_le_sq₀ hj (by positivity)).mp
    rw [mul_pow, mul_pow]
    exact h₁.trans (mul_le_mul (mul_le_mul_of_nonneg_right hk (sq_nonneg m))
      huv (by positivity) (by positivity))
  · exact le_trans (le_of_not_ge hj) (by positivity)

private theorem sum_bound {m : ℝ} (hm : 0 ≤ m) (a : ℕ → ℝ)
    (hs : HasSum a (m ^ 2)) (h0 : a 0 ≤ (280993 / 10000 : ℝ) * m * (16016 / 10000))
    (hi : ∀ i : ℕ, a (i+1) ≤ (280993 / 10000 : ℝ) * m * ((59656 / 100000) * (40825 / 100000) ^ i)) :
    m ^ 2 ≤ 220 / 3 * m := by
  have ht := (hasSum_nat_add_iff' 1).mpr hs
  simp only [Finset.sum_range_one] at ht
  have he := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 40825 / 100000)
    (by norm_num : (40825 : ℝ) / 100000 < 1)
  have hh := hasSum_le hi ht ((he.mul_left (59656 / 100000)).mul_left ((280993 / 10000) * m))
  norm_num at hh
  linarith only [hm, h0, hh]

/-- Polar coordinates in the difference vector of an ordered pair of points. -/
def H1 : Prop :=
  ∀ K : Set (ℝ × ℝ), IsCompact K →
  let p := fun (θ s u : ℝ) => (s * cos θ - u * sin θ, s * sin θ + u * cos θ)
  let f := fun (θ s u : ℝ) => K.indicator (fun _ => (1 : ℝ)) (p θ s u)
  let g := fun (θ s d : ℝ) => ∫ u : ℝ, f θ s u * f θ s (u + d)
  (∫ θ in Ioc (0 : ℝ) π, ∫ s : ℝ, ∫ d : ℝ, |d| * g θ s d) = (volume.real K) ^ 2

/-- Expand a difference of line correlations in test functions. Transforming in
s gives the multiplier |d|(1-cos(4πξ/d)). The expression in t is the real part
of the modulated section transform. All integrals use ordinary Lebesgue measure.
The division convention at empty sections is harmless since g then vanishes. -/
def H2 : Prop :=
  ∀ K : Set (ℝ × ℝ), IsCompact K →
  let p := fun (θ s u : ℝ) => (s * cos θ - u * sin θ, s * sin θ + u * cos θ)
  let f := fun (θ s u : ℝ) => K.indicator (fun _ => (1 : ℝ)) (p θ s u)
  let w := fun (θ s : ℝ) => ∫ u : ℝ, f θ s u
  let g := fun (θ s d : ℝ) => ∫ u : ℝ, f θ s u * f θ s (u + d)
  let J := fun (φ : ℝ → ℝ) =>
    ∫ θ in Ioc (0 : ℝ) π, ∫ ξ : ℝ, ∫ d : ℝ,
      (4 * π * |ξ| * φ (d / (4 * π * |ξ|))) *
      (∫ s : ℝ, g θ s d / w θ s *
        (∫ t : ℝ, w θ t * cos (2 * π * ξ * (t - s))))
  ∀ Φ : ℕ → ℝ → ℝ, (∀ i, ContDiff ℝ 1 (Φ i) ∧ Φ i 0 = 0 ∧ (∀ x, 0 ≤ Φ i x) ∧
        (∀ x, Φ i (-x) = Φ i x) ∧ Integrable (fun x => Φ i x ^ 2) ∧
        Integrable (fun x => deriv (Φ i) x ^ 2)) →
    (∀ x : ℝ, HasSum (fun i => Φ i x) (|x| * (1 - cos (1 / x)))) →
    HasSum (fun i => J (Φ i))
      (∫ θ in Ioc (0 : ℝ) π, ∫ s : ℝ, ∫ d : ℝ,
      |d| * g θ s d * (1 - (w θ (s + 2 / d) + w θ (s - 2 / d)) / (2 * w θ s)))

/-- Test-function inequality for the normalized chord transform. In the
weighted Plancherel argument set b = 2π (4π) t, before optimizing in t.
This is independent of both the specific cosine kernel and triangle avoidance. -/
def H3 : Prop :=
  ∀ K : Set (ℝ × ℝ), IsCompact K →
  let p := fun (θ s u : ℝ) => (s * cos θ - u * sin θ, s * sin θ + u * cos θ)
  let f := fun (θ s u : ℝ) => K.indicator (fun _ => (1 : ℝ)) (p θ s u)
  let w := fun (θ s : ℝ) => ∫ u : ℝ, f θ s u
  let g := fun (θ s d : ℝ) => ∫ u : ℝ, f θ s u * f θ s (u + d)
  let J := fun (φ : ℝ → ℝ) =>
    ∫ θ in Ioc (0 : ℝ) π, ∫ ξ : ℝ, ∫ d : ℝ,
      (4 * π * |ξ| * φ (d / (4 * π * |ξ|))) *
      (∫ s : ℝ, g θ s d / w θ s *
        (∫ t : ℝ, w θ t * cos (2 * π * ξ * (t - s))))
  ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → φ 0 = 0 → (∀ x, φ (-x) = φ x) →
    Integrable (fun x => φ x ^ 2) → Integrable (fun x => deriv φ x ^ 2) →
    ∀ t : ℝ, 0 < t →
      2 * t * J φ ^ 2 ≤ 5 * (4 * π) ^ 2 * (volume.real K) ^ 2 *
        ((∫ x : ℝ, φ x ^ 2) + t ^ 2 * (∫ x : ℝ, deriv φ x ^ 2))

/-- One-dimensional kernel decomposition. Use y=1/|x| and cut at y=2π·6^i,
where both the function and derivative vanish. The two sequences are the
positive L² norms of each piece and its derivative. -/
def H4 : Prop :=
  ∃ (Φ : ℕ → ℝ → ℝ) (U V : ℕ → ℝ),
    (∀ i, ContDiff ℝ 1 (Φ i) ∧ Φ i 0 = 0 ∧ (∀ x, 0 ≤ Φ i x) ∧
        (∀ x, Φ i (-x) = Φ i x) ∧ Integrable (fun x => Φ i x ^ 2) ∧
        Integrable (fun x => deriv (Φ i) x ^ 2)) ∧
    (∀ x : ℝ, HasSum (fun i => Φ i x) (|x| * (1 - cos (1 / x)))) ∧
    (∀ i, 0 < U i ∧ 0 < V i ∧ (∫ x : ℝ, Φ i x ^ 2) = U i ^ 2 ∧
        (∫ x : ℝ, deriv (Φ i) x ^ 2) = V i ^ 2) ∧
    (U 0 * V 0) ^ 2 ≤ 2 * π ^ 2 / 3 ∧
    (∀ i : ℕ, (U (i+1) * V (i+1)) ^ 2 ≤ 5 / (2 * π) ^ 2 * (1 / 36) ^ i)

theorem main : H1 → H2 → H3 → H4 → ∀ A : Set (ℝ × ℝ), MeasurableSet A →
    ENNReal.ofReal (220/3) < volume A → ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, |cross p q r| / 2 = 1 := by
  intro hpolar hexpand htest hseries A hA hvol
  obtain ⟨K, hKA, hK, hlarge⟩ := hA.exists_lt_isCompact hvol
  have hbig : 220 / 3 < volume.real K := by
    have h := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top
      (hK.measure_lt_top (μ := volume)).ne).mpr hlarge
    rwa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 220 / 3)] at h
  by_contra! hn
  have free : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, |cross x y z| / 2 ≠ 1 :=
    fun x hx y hy z hz => hn x (hKA hx) y (hKA hy) z (hKA hz)
  obtain ⟨Φ,U,V,hreg,hker,hnorm,hfirst,hrest⟩ := hseries
  let p := fun (θ s u : ℝ) => (s * cos θ - u * sin θ, s * sin θ + u * cos θ)
  let f := fun (θ s u : ℝ) => K.indicator (fun _ => (1 : ℝ)) (p θ s u)
  let w := fun (θ s : ℝ) => ∫ u : ℝ, f θ s u
  let g := fun (θ s d : ℝ) => ∫ u : ℝ, f θ s u * f θ s (u + d)
  let J := fun (φ : ℝ → ℝ) =>
    ∫ θ in Ioc (0 : ℝ) π, ∫ ξ : ℝ, ∫ d : ℝ,
      (4 * π * |ξ| * φ (d / (4 * π * |ξ|))) *
      (∫ s : ℝ, g θ s d / w θ s *
        (∫ t : ℝ, w θ t * cos (2 * π * ξ * (t - s))))
  have hsum : HasSum (fun i => J (Φ i)) (volume.real K ^ 2) := by
    have he : HasSum (fun i => J (Φ i))
      (∫ θ in Ioc (0 : ℝ) π, ∫ s : ℝ, ∫ d : ℝ,
      |d| * g θ s d * (1 - (w θ (s + 2 / d) + w θ (s - 2 / d)) / (2 * w θ s))) :=
      hexpand K hK Φ hreg hker
    exact (show ((∫ θ in Ioc (0 : ℝ) π, ∫ s : ℝ, ∫ d : ℝ,
      |d| * g θ s d * (1 - (w θ (s + 2 / d) + w θ (s - 2 / d)) / (2 * w θ s)))) =
      (volume.real K) ^ 2 from (physical_difference K free).trans (hpolar K hK)) ▸ he
  have hM : 0 ≤ volume.real K := by linarith only [hbig]
  have each (i : ℕ) (c : ℝ) (hc : 0 ≤ c) (hb : U i * V i ≤ c ^ 2) :
      J (Φ i) ≤ (280993 / 10000 : ℝ) * volume.real K * c := by
    obtain ⟨hu,hv,eu,ev⟩ := hnorm i
    obtain ⟨hd,hz,_,heven,hi,hi'⟩ := hreg i
    apply test_bound hM hu hv hc hb
    intro t ht
    rw [← eu, ← ev]
    exact htest K hK (Φ i) hd hz heven hi hi' t ht
  have hsmall : volume.real K ^ 2 ≤ 220 / 3 * volume.real K := by
    apply sum_bound hM (fun i => J (Φ i)) hsum
    · exact each 0 _ (by norm_num)
        (first_band (hnorm 0).1 (hnorm 0).2.1 hfirst)
    · intro i
      exact each (i+1) _ (by positivity)
        (remaining_band (hnorm (i+1)).1 (hnorm (i+1)).2.1 i (hrest i))
  nlinarith only [hbig,hsmall]

end ChordRoot

/- ## Polar integration and the two-point correlation identity -/

section
open Real MeasureTheory Set Filter
open scoped ENNReal NNReal
namespace ChordProof

private theorem rotate_preserving (θ : ℝ) :
    MeasurePreserving (fun v : ℝ × ℝ =>
      (v.1 * cos θ - v.2 * sin θ, v.1 * sin θ + v.2 * cos θ)) := by
  let : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
  have hf := Complex.volume_preserving_equiv_real_prod.comp
    ((Complex.orientation.rotation (θ : Real.Angle)).measurePreserving.comp
      Complex.volume_preserving_equiv_real_prod.symm)
  convert hf using 1
  funext p
  simp only [Function.comp_apply, Complex.rotation, Real.Angle.toCircle_coe,
    Circle.coe_exp, Complex.exp_ofReal_mul_I, Complex.measurableEquivRealProd_apply,
    Complex.measurableEquivRealProd_symm_apply]
  apply Prod.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring

private theorem neg_half (F : ℝ → ℝ≥0∞) :
    (∫⁻ r in Ioi (0:ℝ), F (-r)) = ∫⁻ r in Iic (0:ℝ), F r := by
  have he : (fun x : ℝ => -x) '' Ioi 0 = Iio 0 := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      simp only [mem_Ioi] at ht
      simpa only [mem_Iio, neg_lt_zero] using ht
    · intro hx
      exact ⟨-x, show -x ∈ Ioi (0:ℝ) by simpa using hx, neg_neg x⟩
  rw [← setLIntegral_congr Iio_ae_eq_Iic, ← he]
  exact (Measure.measurePreserving_neg volume).setLIntegral_comp_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding F _

private theorem shift_half (F : ℝ → ℝ≥0∞) :
    (∫⁻ θ in Ioc (0:ℝ) π, F (θ + -π)) = ∫⁻ θ in Ioc (-π) 0, F θ := by
  have he : (fun x : ℝ => x + -π) '' Ioc 0 π = Ioc (-π) 0 := by
    ext x
    constructor
    · rintro ⟨t, ⟨hl,hr⟩, rfl⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hl, hr⟩
      exact ⟨x + π, ⟨by linarith, by linarith⟩, by ring⟩
  rw [← he]
  exact (measurePreserving_add_right volume (-π)).setLIntegral_comp_emb
    (MeasurableEquiv.addRight (-π)).measurableEmbedding F _

private theorem polar_signed (F : ℝ × ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ θ in Ioc (0:ℝ) π, ∫⁻ d : ℝ,
      ENNReal.ofReal |d| * F (-d * sin θ, d * cos θ)) = ∫⁻ v, F v := by
  let G := fun v : ℝ × ℝ => F (-v.2, v.1)
  have hG : Measurable G := hF.comp (by fun_prop)
  have ht : (∫⁻ v, G v) = ∫⁻ v, F v := by
    simpa [G, cos_pi_div_two, sin_pi_div_two] using
      (rotate_preserving (π/2)).lintegral_comp hF
  let P := fun θ d : ℝ => ENNReal.ofReal d * G (d * cos θ, d * sin θ)
  let V := fun θ : ℝ => ∫⁻ d in Ioi (0:ℝ), P θ d
  have hV : Measurable V := by
    refine Measurable.lintegral_prod_right (f := P) ?_
    unfold Function.uncurry P
    exact Measurable.mul (by fun_prop) (hG.comp (by fun_prop))
  have hh : (∫⁻ v, G v) = ∫⁻ θ in Ioc (-π) π, V θ := by
    rw [← lintegral_comp_polarCoord_symm G, polarCoord_target,
      ← setLIntegral_congr Ioo_ae_eq_Ioc]
    change (∫⁻ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 *
      G (polarCoord.symm p) ∂(volume.prod volume)) = _
    rw [setLIntegral_prod_symm _ (by
      apply Measurable.aemeasurable
      exact Measurable.mul (by fun_prop) (hG.comp continuous_polarCoord_symm.measurable))]
    simp only [V, P, polarCoord_symm_apply]
  rw [← ht, hh, ← Ioc_union_Ioc_eq_Ioc (neg_nonpos.mpr pi_pos.le) pi_pos.le,
    lintegral_union measurableSet_Ioc (by
      exact disjoint_left.mpr fun x hx hy => not_lt_of_ge hx.2 hy.1),
    ← shift_half V, ← lintegral_add_left (show Measurable (fun θ : ℝ => V (θ + -π)) from hV.comp (by fun_prop : Measurable (fun θ : ℝ => θ + -π)))]
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro θ _
  let Z := fun d : ℝ => ENNReal.ofReal |d| * F (-d * sin θ, d * cos θ)
  change (∫⁻ d, Z d) = V (θ + -π) + V θ
  rw [← setLIntegral_univ, ← (show Iic (0:ℝ) ∪ Ioi 0 = univ from Iic_union_Ioi),
    lintegral_union measurableSet_Ioi (disjoint_left.mpr fun _ hx hy => not_lt_of_ge (mem_Iic.mp hx) (mem_Ioi.mp hy)), ← neg_half Z]
  congr 1
  · refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    simp [Z, P, G, abs_of_pos (mem_Ioi.mp hr), ← sub_eq_add_neg, sin_sub_pi, cos_sub_pi]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    simp [Z, P, G, abs_of_pos (mem_Ioi.mp hr)]

private theorem measure_pair (h : ℝ × ℝ → ℝ≥0∞) (hh : Measurable h)
    (fin : (∫⁻ x, h x) ≠ ∞) :
    (∫⁻ θ in Ioc (0:ℝ) π, ∫⁻ s : ℝ, ∫⁻ d : ℝ, ENNReal.ofReal |d| *
      ∫⁻ u : ℝ, h (s*cos θ - u*sin θ, s*sin θ + u*cos θ) *
        h (s*cos θ - (u+d)*sin θ, s*sin θ + (u+d)*cos θ)) = (∫⁻ x, h x) ^ 2 := by
  let C := fun v : ℝ × ℝ => ∫⁻ x, h x * h (x + v)
  have hc : Measurable C := by
    unfold C
    apply Measurable.lintegral_prod_right
    unfold Function.uncurry
    exact (hh.comp measurable_snd).mul (hh.comp (measurable_snd.add measurable_fst))
  have total : (∫⁻ v, C v) = (∫⁻ x, h x) ^ 2 := by
    unfold C
    rw [lintegral_lintegral_swap]
    · rw [sq, ← lintegral_mul_const' _ _ fin]
      apply lintegral_congr
      intro x
      have hx : Measurable (fun v => h (x+v)) := hh.comp (measurable_const.add measurable_id)
      rw [lintegral_const_mul _ hx, lintegral_add_left_eq_self]
    · exact ((hh.comp measurable_snd).mul (hh.comp (measurable_snd.add measurable_fst))).aemeasurable
  rw [← total, ← polar_signed C hc]
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro θ _
  let R := fun v : ℝ × ℝ =>
    (v.1 * cos θ - v.2 * sin θ, v.1 * sin θ + v.2 * cos θ)
  have hr : MeasurePreserving R := rotate_preserving θ
  let G := fun s d : ℝ => ∫⁻ u : ℝ, h (R (s,u)) * h (R (s,u+d))
  change (∫⁻ s : ℝ, ∫⁻ d : ℝ, ENNReal.ofReal |d| * G s d) = _
  rw [lintegral_lintegral_swap]
  · apply lintegral_congr
    intro d
    let v := (-d * sin θ, d * cos θ)
    have hd : Measurable (fun x => h x * h (x + v)) :=
      hh.mul (hh.comp (measurable_id.add measurable_const))
    change (∫⁻ s : ℝ, ENNReal.ofReal |d| * G s d) = ENNReal.ofReal |d| * C v
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    unfold C
    rw [← hr.lintegral_comp hd]
    change (∫⁻ s : ℝ, G s d) =
      ∫⁻ x, h (R x) * h (R x + v) ∂(volume.prod volume)
    rw [lintegral_prod (fun x => h (R x) * h (R x + v)) (hd.comp hr.measurable).aemeasurable]
    apply lintegral_congr
    intro s
    apply lintegral_congr
    intro u
    rw [show R (s,u+d) = R (s,u) + v by
      apply Prod.ext <;> simp [R, v] <;> ring]
  · apply Measurable.aemeasurable
    unfold Function.uncurry
    refine Measurable.mul (by fun_prop) ?_
    apply Measurable.lintegral_prod_right
    unfold Function.uncurry
    exact Measurable.mul ((hh.comp hr.measurable).comp (by fun_prop))
      ((hh.comp hr.measurable).comp (by fun_prop))

private theorem lower_three {μ : Measure ℝ} (G : ℝ → ℝ → ℝ → ℝ≥0∞)
    (hG : Measurable (fun p : (ℝ × ℝ) × ℝ => G p.1.1 p.1.2 p.2))
    (hfin : (∫⁻ θ, ∫⁻ s, ∫⁻ d, G θ s d ∂volume ∂volume ∂μ) ≠ ∞) :
    (∫ θ, ∫ s, ∫ d, (G θ s d).toReal ∂volume ∂volume ∂μ) =
      (∫⁻ θ, ∫⁻ s, ∫⁻ d, G θ s d ∂volume ∂volume ∂μ).toReal := by
  have h1 : Measurable (fun p : ℝ × ℝ => ∫⁻ d, G p.1 p.2 d) :=
    Measurable.lintegral_prod_right' hG
  have h2 : Measurable (fun θ => ∫⁻ s, ∫⁻ d, G θ s d) :=
    Measurable.lintegral_prod_right' h1
  rw [← integral_toReal h2.aemeasurable (ae_lt_top h2 hfin)]
  apply integral_congr_ae
  filter_upwards [ae_lt_top h2 hfin] with θ hθ
  have h3 : Measurable (fun s => ∫⁻ d, G θ s d) :=
    h1.comp (measurable_const.prodMk measurable_id)
  change (∫ s, ∫ d, (G θ s d).toReal) = (∫⁻ s, ∫⁻ d, G θ s d).toReal
  rw [← integral_toReal h3.aemeasurable (ae_lt_top h3 hθ.ne)]
  apply integral_congr_ae
  filter_upwards [ae_lt_top h3 hθ.ne] with s hs
  have h4 : Measurable (G θ s) := hG.comp (measurable_const.prodMk measurable_id :
    Measurable (fun d : ℝ => ((θ,s),d)))
  exact integral_toReal h4.aemeasurable (ae_lt_top h4 hs.ne)

/-- The geometric polar identity without any harmonic-analysis hypotheses. -/
theorem polar_identity : ChordRoot.H1 := by
  intro K hK p f g
  let h : ℝ × ℝ → ℝ≥0∞ := K.indicator 1
  have hh : Measurable h := measurable_const.indicator hK.measurableSet
  have hm : (∫⁻ x, h x) = volume K := lintegral_indicator_one hK.measurableSet
  have hfin : (∫⁻ x, h x) ≠ ∞ := by rw [hm]; exact hK.measure_lt_top.ne
  let B := fun (θ s d : ℝ) => ∫⁻ u : ℝ, h (p θ s u) * h (p θ s (u+d))
  let J := fun (θ s d : ℝ) => ENNReal.ofReal |d| * B θ s d
  have hj : Measurable (fun q : (ℝ × ℝ) × ℝ => J q.1.1 q.1.2 q.2) := by
    refine Measurable.mul (by fun_prop) ?_
    unfold B
    apply Measurable.lintegral_prod_right
    unfold Function.uncurry p
    exact Measurable.mul (hh.comp (by fun_prop)) (hh.comp (by fun_prop))
  have htotal : (∫⁻ θ in Ioc (0:ℝ) π, ∫⁻ s, ∫⁻ d, J θ s d) = (volume K) ^ 2 :=
    (measure_pair h hh hfin).trans (congrArg (· ^ 2) hm)
  have hreal := lower_three (μ := volume.restrict (Ioc (0:ℝ) π)) J hj (by
    rw [htotal]
    exact ENNReal.pow_ne_top hK.measure_lt_top.ne)
  rw [htotal, ENNReal.toReal_pow, ← measureReal_def] at hreal
  refine Eq.trans ?_ hreal
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  refine integral_congr_ae (Eventually.of_forall fun d => ?_)
  have hdef (t : ℝ) : f θ s t = (h (p θ s t)).toReal := by
    by_cases hx : p θ s t ∈ K <;> simp [f, h, hx]
  have hp (x : ℝ × ℝ) : h x ≠ ∞ := by
    by_cases hx : x ∈ K <;> simp [h,hx]
  have hb : g θ s d = (B θ s d).toReal := by
    have hi : Measurable (fun u => h (p θ s u) * h (p θ s (u+d))) := by
      unfold p
      exact Measurable.mul (hh.comp (by fun_prop)) (hh.comp (by fun_prop))
    have hin : ∀ᵐ u : ℝ, h (p θ s u) * h (p θ s (u+d)) < ∞ :=
      Eventually.of_forall fun u => lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (hp _) (hp _))
    unfold B
    rw [← integral_toReal hi.aemeasurable hin]
    apply integral_congr_ae
    exact Eventually.of_forall fun u => by simp only [hdef, ENNReal.toReal_mul]
  change |d| * g θ s d = (ENNReal.ofReal |d| * B θ s d).toReal
  rw [hb, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg d)]

end ChordProof

end

/- ## Plancherel and the cosine expansion -/

noncomputable section
open MeasureTheory Set Filter Topology FourierTransform SchwartzMap
open scoped ENNReal NNReal Real ComplexConjugate ContDiff
namespace ChordProof

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {u v : E → ℂ}

theorem continuity_ft (h : Integrable u) : Continuous (𝓕 u) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ h

lemma swap_ft (hu : Integrable u) (hv : Integrable v) :
    (∫ x, (𝓕 u) x * v x) = ∫ x, u x * (𝓕 v) x := by
  simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ E)
    Real.continuous_fourierChar continuous_inner hu hv

/-- On the intersection of L¹ and L² the ordinary integral transform
represents the L² transform, almost everywhere. -/
theorem fourier_l2 (hu : Integrable u) (h2 : MemLp u 2) :
    (𝓕 (h2.toLp u) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume] 𝓕 u := by
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp _).locallyIntegrable (by norm_num)
  · exact (continuity_ft hu).locallyIntegrable
  intro g hg hc
  have hc' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hc.comp_left rfl
  have hg' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let G := hc'.toSchwartzMap hg'
  calc
    _ = Lp.toTemperedDistribution (𝓕 (h2.toLp u) : Lp ℂ 2 volume) G := by
      simp [G]
    _ = ∫ x, (𝓕 G) x • h2.toLp u x := by
      rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
        Lp.toTemperedDistribution_apply]
    _ = ∫ x, (𝓕 (G : E → ℂ)) x * u x := by
      rw [SchwartzMap.fourier_coe]
      refine integral_congr_ae ?_
      filter_upwards [h2.coeFn_toLp] with x hx
      rw [hx]
      rfl
    _ = _ := by
      rw [swap_ft G.integrable hu]
      simp [G,Complex.real_smul]

theorem ft_memLp (hu : Integrable u) (h2 : MemLp u 2) : MemLp (𝓕 u) 2 :=
  (Lp.memLp (𝓕 (h2.toLp u))).ae_eq (fourier_l2 hu h2)

theorem ft_sq_integrable (hu : Integrable u) (h2 : MemLp u 2) :
    Integrable (fun ξ => ‖(𝓕 u) ξ‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm (continuity_ft hu).aestronglyMeasurable).mp (ft_memLp hu h2)

theorem plancherel_pair (hu : Integrable u) (h2u : MemLp u 2)
    (hv : Integrable v) (h2v : MemLp v 2) :
    (∫ ξ, (𝓕 u) ξ * conj ((𝓕 v) ξ)) = ∫ x, u x * conj (v x) := by
  have h := Lp.inner_fourier_eq (h2v.toLp v) (h2u.toLp u)
  rw [L2.inner_def,L2.inner_def] at h
  simp only [RCLike.inner_apply] at h
  refine Eq.trans ?_ (h.trans ?_)
  · apply integral_congr_ae
    filter_upwards [fourier_l2 hv h2v, fourier_l2 hu h2u] with x hx hy
    rw [hx,hy]
  · apply integral_congr_ae
    filter_upwards [h2u.coeFn_toLp,h2v.coeFn_toLp] with x hx hy
    rw [hx,hy]

theorem plancherel_sq (hu : Integrable u) (h2 : MemLp u 2) :
    (∫ ξ, ‖(𝓕 u) ξ‖ ^ 2) = ∫ x, ‖u x‖ ^ 2 := by
  have h := plancherel_pair hu h2 hu h2
  simp_rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

end Hilbert

def liftR (u : ℝ → ℝ) : ℝ → ℂ := fun x => (u x : ℂ)
def ftR (u : ℝ → ℝ) : ℝ → ℂ := 𝓕 (liftR u)
def phase (x : ℝ) : ℂ := Complex.exp (↑x * Complex.I)

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_add (a b : ℝ) : phase (a+b) = phase a * phase b := by
  simp [phase, add_mul, Complex.exp_add]

@[simp] theorem phase_conj (x : ℝ) : conj (phase x) = phase (-x) := by
  unfold phase
  rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
  simp only [map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, neg_mul, mul_neg]

@[simp] theorem phase_real (x : ℝ) : (phase x).re = Real.cos x := by
  simp only [phase,Complex.exp_ofReal_mul_I, Complex.add_re, Complex.ofReal_re,Complex.mul_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

@[simp] theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := by
  simp [phase,Complex.norm_exp]

lemma phase_pair (x : ℝ) : phase x + phase (-x) = 2 * (Real.cos x : ℂ) := by
  rw [← phase_conj,Complex.add_conj,phase_real]
  simp

lemma phase_cont : Continuous phase := by unfold phase; fun_prop

theorem fourier_repr (f : ℝ → ℂ) (ξ : ℝ) :
    (𝓕 f) ξ = ∫ x, phase (-2 * π * x * ξ) * f x := Real.fourier_real_eq_integral_exp_smul f ξ

theorem fourier_shift (f : ℝ → ℂ) (τ ξ : ℝ) :
    (𝓕 (fun s => f (s + τ))) ξ = phase (2 * π * τ * ξ) * (𝓕 f) ξ := by
  rw [fourier_repr,fourier_repr,← integral_const_mul]
  conv => rhs; rw [← integral_add_right_eq_self _ τ]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [← mul_assoc, ← phase_add]
  rw [show 2 * π * τ * ξ + -2 * π * (s + τ) * ξ = -2 * π * s * ξ by ring]

theorem fourier_abs_bound {f : ℝ → ℂ} (ξ : ℝ) :
    ‖(𝓕 f) ξ‖ ≤ ∫ s, ‖f s‖ := by
  rw [fourier_repr]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul, norm_phase, one_mul, le_refl]

theorem lift_int {f : ℝ → ℝ} (h : Integrable f) : Integrable (liftR f) := h.ofReal

theorem lift_L2 {f : ℝ → ℝ} (h : MemLp f 2) : MemLp (liftR f) 2 := by
  refine (memLp_two_iff_integrable_sq_norm ?_).mpr ?_
  · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable h.aestronglyMeasurable)
  · simpa [liftR] using h.integrable_sq

lemma fourier_pair_int {u v : ℝ → ℂ} (hu : Integrable u) (h2u : MemLp u 2)
    (hv : Integrable v) (h2v : MemLp v 2) :
    Integrable (fun ξ => (𝓕 u) ξ * conj ((𝓕 v) ξ)) :=
  (ft_memLp hu h2u).integrable_mul (ft_memLp hv h2v).star

theorem take_re {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (h : Integrable f μ) : (∫ x, (f x).re ∂μ) = (∫ x, f x ∂μ).re :=
  integral_re h

theorem int_param {α : Type*} [MeasurableSpace α] {β : Type*}
    [NormedAddCommGroup β] [NormedSpace ℝ β] [MeasurableSpace β] [BorelSpace β]
    [SecondCountableTopology β] (G : α → ℝ → β)
    (hG : Measurable (Function.uncurry G)) :
    Measurable (fun a => ∫ x, G a x) :=
  hG.stronglyMeasurable.integral_prod_right.measurable

theorem ft_param {α : Type*} [MeasurableSpace α] (G : α → ℝ → ℂ)
    (hG : Measurable (Function.uncurry G)) (t : α → ℝ) (ht : Measurable t) :
    Measurable (fun a => (𝓕 (G a)) (t a)) := by
  simp_rw [fourier_repr]
  apply int_param
  unfold Function.uncurry at *
  exact Measurable.mul (phase_cont.measurable.comp (by fun_prop)) hG

lemma bounded_phase {f : ℝ → ℂ} (hf : Integrable f)
    {p : ℝ → ℝ} (hp : Measurable p) :
    Integrable (fun x => phase (p x) * f x) :=
  hf.norm.mono' ((phase_cont.measurable.comp hp).aestronglyMeasurable.mul
    hf.aestronglyMeasurable) (Eventually.of_forall fun x => by simp)

theorem for_shift {u : ℝ → ℂ} (hu : Integrable u) (τ : ℝ) :
    Integrable (fun s => u (s + τ)) :=
  memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hu).comp_measurePreserving
    (measurePreserving_add_right volume τ))

theorem mem_shift {u : ℝ → ℂ} (hu : MemLp u 2) (τ : ℝ) :
    MemLp (fun s => u (s + τ)) 2 :=
  hu.comp_measurePreserving (measurePreserving_add_right volume τ)

def prodFT (a w : ℝ → ℝ) (ξ : ℝ) : ℂ := ftR a ξ * conj (ftR w ξ)

lemma prodFT_real {a w : ℝ → ℝ} (ha : Integrable a) (hw : Integrable w) (ξ : ℝ) :
    (prodFT a w ξ).re =
      ∫ s : ℝ, a s * (∫ t : ℝ, w t * Real.cos (2*π*ξ*(t-s))) := by
  let P := fun s : ℝ => phase (-2 * π * s * ξ) * liftR a s
  let Q := fun t : ℝ => phase (-2 * π * t * ξ) * liftR w t
  have hp : Integrable P := bounded_phase (lift_int ha) (by fun_prop)
  have hq : Integrable Q := bounded_phase (lift_int hw) (by fun_prop)
  unfold prodFT ftR
  rw [fourier_repr, fourier_repr, ← integral_conj, ← integral_mul_const]
  change (∫ s : ℝ, P s * (∫ t : ℝ, conj (Q t))).re = _
  rw [← take_re (hp.mul_const _)]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  change (P s * ∫ t : ℝ, conj (Q t)).re = a s * ∫ t : ℝ, w t * Real.cos (2*π*ξ*(t-s))
  have hqc : Integrable (fun t => conj (Q t)) :=
    memLp_one_iff_integrable.mp (memLp_one_iff_integrable.mpr hq).star
  rw [← integral_const_mul, ← take_re (hqc.const_mul _), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have he : P s * conj (Q t) = phase (2 * π * ξ * (t-s)) *
      ((a s : ℂ)*(w t : ℂ)) := by
    simp only [P,Q,liftR,map_mul, phase_conj, Complex.conj_ofReal]
    rw [show 2 * π * ξ * (t-s) = -2 * π * s * ξ + -(-2 * π * t * ξ) by ring,
      phase_add]
    ring
  simp only [he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,phase_real,Complex.mul_im]
  ring

lemma prodFT_int {a w : ℝ → ℝ} (ha : Integrable a) (ha2 : MemLp a 2)
    (hw : Integrable w) (hw2 : MemLp w 2) : Integrable (prodFT a w) :=
  fourier_pair_int (lift_int ha) (lift_L2 ha2) (lift_int hw) (lift_L2 hw2)

lemma shifted_product {a w : ℝ → ℝ} (ha : Integrable a) (ha2 : MemLp a 2)
    (hw : Integrable w) (hw2 : MemLp w 2) (τ : ℝ) :
    Integrable (fun s => a s * w (s + τ)) ∧
    Integrable (fun ξ => (prodFT a w ξ * phase (-(2*π*τ*ξ))).re) ∧
    (∫ s, a s * w (s + τ)) =
      ∫ ξ, (prodFT a w ξ * phase (-(2*π*τ*ξ))).re := by
  have h := plancherel_pair (lift_int ha) (lift_L2 ha2)
    (for_shift (lift_int hw) τ) (mem_shift (lift_L2 hw2) τ)
  have hi := fourier_pair_int (lift_int ha) (lift_L2 ha2)
    (for_shift (lift_int hw) τ) (mem_shift (lift_L2 hw2) τ)
  have he (ξ : ℝ) : (𝓕 (liftR a)) ξ * conj (𝓕 (fun s => liftR w (s+τ)) ξ) =
      prodFT a w ξ * phase (-(2*π*τ*ξ)) := by
    rw [fourier_shift,map_mul,phase_conj]
    unfold prodFT ftR
    ring
  simp_rw [he] at hi h
  refine ⟨ha2.integrable_mul (hw2.comp_measurePreserving
    (measurePreserving_add_right volume τ)), hi.re, ?_⟩
  rw [take_re hi,h]
  simp only [liftR,Complex.conj_ofReal,← Complex.ofReal_mul,integral_complex_ofReal,Complex.ofReal_re]

lemma symmetric_shift {a w : ℝ → ℝ} (ha : Integrable a) (ha2 : MemLp a 2)
    (hw : Integrable w) (hw2 : MemLp w 2) (τ : ℝ) :
    (∫ s, a s * (w s - (w (s+τ)+w (s-τ))/2)) =
      ∫ ξ, (1 - Real.cos (2*π*τ*ξ)) * (prodFT a w ξ).re := by
  obtain ⟨p1,q1,h1⟩ := shifted_product ha ha2 hw hw2 τ
  obtain ⟨p2,q2,h2⟩ := shifted_product ha ha2 hw hw2 (-τ)
  obtain ⟨p0,q0,h0⟩ := shifted_product ha ha2 hw hw2 0
  simp only [add_zero, mul_zero, zero_mul, neg_zero,phase_zero,mul_one] at p0 q0 h0
  simp only [← sub_eq_add_neg, mul_neg, neg_mul, neg_neg] at p2 q2 h2
  have core (ξ : ℝ) : (1 - Real.cos (2*π*τ*ξ)) * (prodFT a w ξ).re =
      (prodFT a w ξ).re - ((prodFT a w ξ * phase (-(2*π*τ*ξ))).re +
        (prodFT a w ξ * phase (2*π*τ*ξ)).re)/2 := by
    rw [← Complex.add_re,← mul_add, add_comm (phase _), phase_pair,
      Complex.mul_re]
    simp only [Complex.mul_re,Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat,
      Complex.ofReal_re,Complex.ofReal_im]
    ring
  have hp (s : ℝ) : a s * (w s - (w (s+τ)+w (s-τ))/2) =
      a s * w s - (a s * w (s+τ) + a s * w (s-τ))/2 := by ring
  simp_rw [core,hp]
  have p12 := (p1.add p2).div_const 2
  have q12 := (q1.add q2).div_const 2
  simp only [Pi.add_apply] at p12 q12
  rw [integral_sub p0 p12, integral_div, integral_add p1 p2,
    integral_sub q0 q12, integral_div, integral_add q1 q2,
    h0,h1,h2]

section BoundedFunctions

variable {𝕜 : Type} [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜]
  [MeasurableSpace 𝕜] [BorelSpace 𝕜] [SecondCountableTopology 𝕜]

/-- A measurable function uniformly bounded by C on [-R,R], zero outside. -/
structure Box (R C : ℝ) (g : ℝ → 𝕜) : Prop where
  meas : Measurable g
  bound : ∀ x, ‖g x‖ ≤ C
  outside : ∀ x, R < |x| → g x = 0

variable {R C : ℝ} {g : ℝ → 𝕜}

omit [NormedSpace ℝ 𝕜] [BorelSpace 𝕜] [SecondCountableTopology 𝕜] in
lemma Box.under (h : Box R C g) (x : ℝ) :
    ‖g x‖ ≤ (Icc (-R) R).indicator (fun _ => C) x := by
  by_cases hx : |x| ≤ R
  · rw [indicator_of_mem (show x ∈ Icc (-R) R from abs_le.mp hx)]
    exact h.bound x
  · rw [indicator_of_notMem (show x ∉ Icc (-R) R from fun ht => hx (abs_le.mpr ht)),
        h.outside x (lt_of_not_ge hx),norm_zero]

omit [NormedSpace ℝ 𝕜] in
lemma Box.int (h : Box R C g) : Integrable g := by
  have hc : Integrable ((Icc (-R) R).indicator (fun _ => C)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (C := C) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  exact hc.mono' h.meas.aestronglyMeasurable (Eventually.of_forall h.under)

omit [NormedSpace ℝ 𝕜] in
lemma Box.length_bound (h : Box R C g) (hr : 0 ≤ R) :
    (∫ x, ‖g x‖) ≤ 2*R*C := by
  have hc : Integrable ((Icc (-R) R).indicator (fun _ => C)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (C := C) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  refine (integral_mono h.int.norm hc h.under).trans ?_
  rw [integral_indicator measurableSet_Icc,setIntegral_const, Real.volume_real_Icc_of_le (by linarith)]
  simp only [smul_eq_mul]
  exact le_of_eq (by ring)

omit [NormedSpace ℝ 𝕜] [SecondCountableTopology 𝕜] in
lemma Box.squares (h : Box R C g) : Box R (C^2) (fun x => ‖g x‖ ^ 2) := by
  refine ⟨(h.meas.norm.pow_const 2),?_,?_⟩
  · intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (h.bound x) 2
  · intro x hx
    simp [h.outside x hx]

omit [NormedSpace ℝ 𝕜] in
lemma Box.l2 (h : Box R C g) : MemLp g 2 :=
  (memLp_two_iff_integrable_sq_norm h.meas.aestronglyMeasurable).mpr h.squares.int

omit [NormedSpace ℝ 𝕜] [SecondCountableTopology 𝕜] in
lemma Box.sq_bound (h : Box R C g) (hr : 0 ≤ R) :
    (∫ x, ‖g x‖ ^ 2) ≤ 2*R*C^2 := by
  simpa only [Real.norm_eq_abs,abs_pow,abs_norm] using (h.squares.length_bound hr)

lemma Box.intoComplex {g : ℝ → ℝ} (h : Box R C g) : Box R C (liftR g) := by
  refine ⟨Complex.continuous_ofReal.measurable.comp h.meas,?_,?_⟩
  · intro x
    simpa [liftR] using h.bound x
  · intro x hx
    simp [liftR,h.outside x hx]

lemma Box.ft_bound {g : ℝ → ℂ} (h : Box R C g) (hr : 0 ≤ R) (ξ : ℝ) :
    ‖(𝓕 g) ξ‖ ≤ 2 * R * C :=
  fourier_abs_bound ξ |>.trans (h.length_bound hr)

lemma Box.ft_sq {g : ℝ → ℂ} (h : Box R C g) (hr : 0 ≤ R) :
    (∫ ξ, ‖(𝓕 g) ξ‖^2) ≤ 2 * R * C^2 := by
  rw [plancherel_sq h.int h.l2]
  exact h.sq_bound hr

end BoundedFunctions

section Geometry
variable {K : Set (ℝ × ℝ)} {R : ℝ}

def pt (θ s u : ℝ) := (s * Real.cos θ - u * Real.sin θ, s * Real.sin θ + u * Real.cos θ)
def lineF (K : Set (ℝ × ℝ)) (θ s u : ℝ) : ℝ :=
  K.indicator (fun _ => (1 : ℝ)) (pt θ s u)
def len (K : Set (ℝ × ℝ)) (θ s : ℝ) := ∫ u, lineF K θ s u
def pairs (K : Set (ℝ × ℝ)) (θ s d : ℝ) :=
  ∫ u, lineF K θ s u * lineF K θ s (u + d)
def ac (K : Set (ℝ × ℝ)) (θ d s : ℝ) := pairs K θ s d / len K θ s

variable {X : Type*} [MeasurableSpace X]

lemma meas_lineF (h : MeasurableSet K) {θ s u : X → ℝ}
    (ht : Measurable θ) (hs : Measurable s) (hu : Measurable u) :
    Measurable (fun x => lineF K (θ x) (s x) (u x)) := by
  unfold lineF pt
  exact (measurable_const.indicator h).comp (by fun_prop)

lemma meas_len (h : MeasurableSet K) {θ s : X → ℝ}
    (ht : Measurable θ) (hs : Measurable s) :
    Measurable (fun x => len K (θ x) (s x)) := by
  unfold len
  apply int_param
  exact meas_lineF h (ht.comp measurable_fst) (hs.comp measurable_fst) measurable_snd

lemma meas_pairs (h : MeasurableSet K) {θ s d : X → ℝ}
    (ht : Measurable θ) (hs : Measurable s) (hd : Measurable d) :
    Measurable (fun x => pairs K (θ x) (s x) (d x)) := by
  unfold pairs
  apply int_param
  exact (meas_lineF h (ht.comp measurable_fst) (hs.comp measurable_fst) measurable_snd).mul
    (meas_lineF h (ht.comp measurable_fst) (hs.comp measurable_fst)
      (measurable_snd.add (hd.comp measurable_fst)))

lemma meas_ac (h : MeasurableSet K) {θ d s : X → ℝ}
    (ht : Measurable θ) (hd : Measurable d) (hs : Measurable s) :
    Measurable (fun x => ac K (θ x) (d x) (s x)) :=
  (meas_pairs h ht hs hd).div (meas_len h ht hs)

lemma F_pos (K : Set (ℝ × ℝ)) (θ s u : ℝ) : 0 ≤ lineF K θ s u := by
  by_cases hx : pt θ s u ∈ K <;> simp [lineF,hx]
lemma F_le (K : Set (ℝ × ℝ)) (θ s u : ℝ) : lineF K θ s u ≤ 1 := by
  by_cases hx : pt θ s u ∈ K <;> simp [lineF,hx]
lemma len_pos (K : Set (ℝ × ℝ)) (θ s : ℝ) : 0 ≤ len K θ s :=
  integral_nonneg (F_pos K θ s)
lemma pairs_pos (K : Set (ℝ × ℝ)) (θ s d : ℝ) : 0 ≤ pairs K θ s d :=
  integral_nonneg fun u => mul_nonneg (F_pos K θ s u) (F_pos K θ s (u+d))
lemma ac_pos (K : Set (ℝ × ℝ)) (θ d s : ℝ) : 0 ≤ ac K θ d s :=
  div_nonneg (pairs_pos K θ s d) (len_pos K θ s)

structure Enclosed (K : Set (ℝ × ℝ)) (R : ℝ) : Prop where
  meas : MeasurableSet K
  pos : 0 < R
  radii : ∀ (θ s u : ℝ), pt θ s u ∈ K → |s| ≤ R ∧ |u| ≤ R

theorem enclosed_of_compact (hk : IsCompact K) : ∃ R, Enclosed K R := by
  obtain ⟨r,hr,hsub⟩ := hk.isBounded.subset_ball_lt 0 (0 : ℝ × ℝ)
  refine ⟨2*r, hk.measurableSet, by positivity, ?_⟩
  intro θ s u h
  have hn : ‖pt θ s u‖ < r := by simpa [Metric.mem_ball] using hsub h
  have hx : |(pt θ s u).1| < r := (norm_fst_le (pt θ s u)).trans_lt hn
  have hy : |(pt θ s u).2| < r := (norm_snd_le (pt θ s u)).trans_lt hn
  have he : (pt θ s u).1 ^ 2 + (pt θ s u).2 ^ 2 = s ^ 2 + u ^ 2 := by
    calc
      _ = (s^2+u^2)*(Real.cos θ^2+Real.sin θ^2) := by unfold pt; dsimp; ring
      _ = _ := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hx' := (sq_lt_sq₀ (abs_nonneg _) hr.le).mpr hx
  have hy' := (sq_lt_sq₀ (abs_nonneg _) hr.le).mpr hy
  rw [sq_abs] at hx' hy'
  constructor <;> apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 2*r)).mp <;>
    rw [sq_abs] <;> nlinarith [sq_nonneg u,sq_nonneg s]

lemma Enclosed.Fbox (h : Enclosed K R) (θ s : ℝ) : Box R 1 (lineF K θ s) := by
  refine ⟨meas_lineF h.meas measurable_const measurable_const measurable_id,?_,?_⟩
  · intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (F_pos _ _ _ _)]
    exact F_le _ _ _ _
  · intro x hx
    exact indicator_of_notMem (fun ht => (not_le.mpr hx) (h.radii θ s x ht).2) _

lemma Enclosed.w_out (h : Enclosed K R) (θ s : ℝ) (hs : R < |s|) :
    len K θ s = 0 := by
  have hz (u : ℝ) : lineF K θ s u = 0 :=
    indicator_of_notMem (fun ht => (not_le.mpr hs) (h.radii θ s u ht).1) _
  simp [len,hz]

lemma Enclosed.wbox (h : Enclosed K R) (θ : ℝ) : Box R (2*R) (len K θ) := by
  refine ⟨meas_len h.meas measurable_const measurable_id,?_,h.w_out θ⟩
  intro s
  simpa only [len,mul_one] using
    (norm_integral_le_integral_norm _).trans ((h.Fbox θ s).length_bound h.pos.le)

lemma Enclosed.pairs_le (h : Enclosed K R) (θ s d : ℝ) :
    pairs K θ s d ≤ len K θ s := by
  have hb := (h.Fbox θ s).l2
  have hi : Integrable (fun u => lineF K θ s u * lineF K θ s (u+d)) :=
    hb.integrable_mul (hb.comp_measurePreserving (measurePreserving_add_right volume d))
  exact integral_mono hi (h.Fbox θ s).int (fun u =>
    mul_le_of_le_one_right (F_pos _ _ _ _) (F_le _ _ _ _))

lemma Enclosed.w_zero (h : Enclosed K R) (θ s d : ℝ) (hz : len K θ s = 0) :
    pairs K θ s d = 0 := le_antisymm ((h.pairs_le θ s d).trans_eq hz) (pairs_pos _ _ _ _)

lemma Enclosed.recover (h : Enclosed K R) (θ s d : ℝ) :
    ac K θ d s * len K θ s = pairs K θ s d := by
  by_cases hz : len K θ s = 0
  · rw [hz,mul_zero,h.w_zero θ s d hz]
  · exact div_mul_cancel₀ _ hz

lemma Enclosed.ale (h : Enclosed K R) (θ d s : ℝ) : ‖ac K θ d s‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (ac_pos _ _ _ _)]
  exact div_le_one_of_le₀ (h.pairs_le θ s d) (len_pos _ _ _)

lemma Enclosed.abox (h : Enclosed K R) (θ d : ℝ) : Box R 1 (ac K θ d) := by
  refine ⟨meas_ac h.meas measurable_const measurable_const measurable_id, h.ale θ d, ?_⟩
  intro s hs
  simp [ac,h.w_out θ s hs]

lemma Enclosed.d_out (h : Enclosed K R) (θ d : ℝ) (hd : 2*R < |d|) :
    ac K θ d = fun _ => 0 := by
  funext s
  have hz (u : ℝ) : lineF K θ s u * lineF K θ s (u+d) = 0 := by
    by_cases hu : R < |u|
    · rw [(h.Fbox θ s).outside u hu,zero_mul]
    have hu' : R < |u+d| := by
      have ht := abs_sub (u+d) u
      rw [add_sub_cancel_left] at ht
      linarith
    rw [(h.Fbox θ s).outside _ hu',mul_zero]
  simp [ac,pairs,hz]

end Geometry

section Bounds
variable {K : Set (ℝ × ℝ)} {R : ℝ}

/-- Real part of the symmetric section pairing. -/
def coeff (K : Set (ℝ × ℝ)) (θ d ξ : ℝ) := (prodFT (ac K θ d) (len K θ) ξ).re
def cover (K : Set (ℝ × ℝ)) (θ d ξ : ℝ) := 2*|d| * |coeff K θ d ξ|
def wc (R : ℝ) := 2*R*1^2 + 2*R*(2*R)^2

lemma meas_coeff (h : MeasurableSet K) {X : Type*} [MeasurableSpace X]
    {θ d ξ : X → ℝ} (ht : Measurable θ) (hd : Measurable d) (hf : Measurable ξ) :
    Measurable (fun x => coeff K (θ x) (d x) (ξ x)) := by
  have hp : Measurable (fun x => ftR (ac K (θ x) (d x)) (ξ x)) := by
    apply ft_param (fun x => liftR (ac K (θ x) (d x))) _ ξ hf
    exact Complex.continuous_ofReal.measurable.comp (meas_ac h (ht.comp measurable_fst)
      (hd.comp measurable_fst) measurable_snd)
  have hw : Measurable (fun x => ftR (len K (θ x)) (ξ x)) := by
    apply ft_param (fun x => liftR (len K (θ x))) _ ξ hf
    exact Complex.continuous_ofReal.measurable.comp
      (meas_len h (ht.comp measurable_fst) measurable_snd)
  exact Complex.continuous_re.measurable.comp
    (hp.mul (Complex.continuous_conj.measurable.comp hw))

lemma meas_cover (h : MeasurableSet K) {X : Type*} [MeasurableSpace X]
    {θ d ξ : X → ℝ} (ht : Measurable θ) (hd : Measurable d) (hf : Measurable ξ) :
    Measurable (fun x => cover K (θ x) (d x) (ξ x)) :=
  (measurable_const.mul hd.abs).mul (meas_coeff h ht hd hf).abs

lemma cover_pos (K : Set (ℝ × ℝ)) (θ d ξ : ℝ) : 0 ≤ cover K θ d ξ :=
  mul_nonneg (by positivity) (abs_nonneg _)

lemma Enclosed.cover_out (h : Enclosed K R) (θ d : ℝ) (hd : 2*R < |d|) (ξ : ℝ) :
    cover K θ d ξ = 0 := by
  simp [cover,coeff,prodFT,h.d_out θ d hd,ftR, liftR, fourier_repr]

lemma Enclosed.coeff_int (h : Enclosed K R) (θ d : ℝ) :
    Integrable (coeff K θ d) := by
  have ha := h.abox θ d
  have hw := h.wbox θ
  exact (prodFT_int ha.int ha.l2 hw.int hw.l2).re

lemma Enclosed.coeff_bound (h : Enclosed K R) (θ d : ℝ) :
    (∫ ξ, |coeff K θ d ξ|) ≤ wc R := by
  have ha := (h.abox θ d).intoComplex
  have hw := (h.wbox θ).intoComplex
  have hi := ft_sq_integrable ha.int ha.l2
  have hj := ft_sq_integrable hw.int hw.l2
  have hb (ξ : ℝ) :
      |coeff K θ d ξ| ≤ ‖ftR (ac K θ d) ξ‖^2 + ‖ftR (len K θ) ξ‖^2 := by
    apply (Complex.abs_re_le_norm (prodFT _ _ _)).trans
    rw [prodFT,norm_mul,RCLike.norm_conj]
    nlinarith only [sq_nonneg (‖ftR (ac K θ d) ξ‖-‖ftR (len K θ) ξ‖),
      sq_nonneg ‖ftR (ac K θ d) ξ‖,sq_nonneg ‖ftR (len K θ) ξ‖]
  have hs := integral_mono (h.coeff_int θ d).abs (hi.add hj) hb
  simp only [Pi.add_apply] at hs
  rw [integral_add hi hj] at hs
  exact hs.trans (add_le_add (ha.ft_sq h.pos.le) (hw.ft_sq h.pos.le))

lemma Enclosed.cover_int (h : Enclosed K R) (θ d : ℝ) :
    Integrable (cover K θ d) :=
  (h.coeff_int θ d).abs.const_mul (2 * |d|)

lemma Enclosed.cover_box (h : Enclosed K R) (θ : ℝ) :
    Box (2*R) (2*(2*R)*wc R) (fun d => ∫ ξ, ‖cover K θ d ξ‖) := by
  have ho (d : ℝ) (hd : 2*R < |d|) : (∫ ξ, ‖cover K θ d ξ‖) = 0 := by
    simp [h.cover_out θ d hd]
  refine ⟨?_,?_,ho⟩
  · apply int_param
    exact (meas_cover h.meas measurable_const measurable_fst measurable_snd).norm
  · intro d
    have hr := h.pos
    have hc : 0 ≤ wc R := by unfold wc; positivity
    by_cases hd : 2*R < |d|
    · rw [ho d hd,norm_zero]
      positivity
    · have hz (ξ : ℝ) : ‖cover K θ d ξ‖ = 2*|d| * |coeff K θ d ξ| :=
        (Real.norm_eq_abs _).trans (abs_of_nonneg (cover_pos _ _ _ _))
      rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      simp_rw [hz]
      rw [integral_const_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (le_of_not_gt hd) (by norm_num))
        (h.coeff_bound θ d) (integral_nonneg fun _ => abs_nonneg _) (by positivity)

lemma Enclosed.cover_pair (h : Enclosed K R) (θ : ℝ) :
    Integrable (Function.uncurry (cover K θ)) (volume.prod volume) := by
  have hm : Measurable (Function.uncurry (cover K θ)) :=
    meas_cover h.meas measurable_const measurable_fst measurable_snd
  exact (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall (h.cover_int θ), (h.cover_box θ).int⟩

abbrev angles := (volume : Measure ℝ).restrict (Ioc (0:ℝ) π)
abbrev spMeasure := angles.prod ((volume : Measure ℝ).prod (volume : Measure ℝ))
def packed (f : ℝ → ℝ → ℝ → ℝ) (x : ℝ × ℝ × ℝ) := f x.1 x.2.1 x.2.2

lemma Enclosed.cover_triple (h : Enclosed K R) :
    Integrable (packed (cover K)) spMeasure := by
  have hm : Measurable (packed (cover K)) :=
    meas_cover h.meas measurable_fst (measurable_snd.fst) (measurable_snd.snd)
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall (h.cover_pair),?_⟩
  have ht : Integrable (fun _ : ℝ => 2*(2*R) * (2*(2*R)*wc R)) angles :=
    integrableOn_const (by exact (measure_Ioc_lt_top).ne)
  refine ht.mono' hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro θ
  have hr := h.pos
  change ‖∫ y, ‖Function.uncurry (cover K θ) y‖ ∂(volume.prod volume)‖ ≤ _
  rw [integral_prod _ (h.cover_pair θ).norm]
  exact (norm_integral_le_integral_norm _).trans ((h.cover_box θ).length_bound (by positivity))

end Bounds

section PairDiscrepancy
variable {K : Set (ℝ × ℝ)} {R : ℝ}

def physical (K : Set (ℝ × ℝ)) (θ s d : ℝ) :=
  |d| * (ac K θ d s * (len K θ s - (len K θ (s + 2/d) + len K θ (s - 2/d))/2))

def symbolD (ξ d : ℝ) := |d| * (1 - Real.cos (2*π*(2/d)*ξ))
def spectral (K : Set (ℝ × ℝ)) (θ d ξ : ℝ) :=
  symbolD ξ d * coeff K θ d ξ

lemma Enclosed.physical_eq (h : Enclosed K R) (θ s d : ℝ) :
    |d| * pairs K θ s d *
      (1 - (len K θ (s+2/d)+len K θ (s-2/d))/(2*len K θ s)) = physical K θ s d := by
  unfold physical
  by_cases hw : len K θ s = 0
  · simp [ac,h.w_zero θ s d hw]
  · unfold ac
    field_simp

lemma Enclosed.physical_int (h : Enclosed K R) (θ : ℝ) :
    Integrable (Function.uncurry (physical K θ)) (volume.prod volume) := by
  have hf : Measurable (Function.uncurry (physical K θ)) := by
    unfold Function.uncurry physical
    exact measurable_snd.abs.mul ((meas_ac h.meas measurable_const measurable_snd measurable_fst).mul
      ((meas_len h.meas measurable_const measurable_fst).sub
        (((meas_len h.meas measurable_const
          (measurable_fst.add (measurable_const.div measurable_snd))).add
          (meas_len h.meas measurable_const
          (measurable_fst.sub (measurable_const.div measurable_snd)))).div_const 2)))
  let U := Icc (-R) R ×ˢ Icc (-(2*R)) (2*R)
  have hm : MeasurableSet U := measurableSet_Icc.prod measurableSet_Icc
  have hvol : (volume.prod volume) U ≠ ⊤ := by
    unfold U
    rw [Measure.prod_prod,Real.volume_Icc,Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hc : Integrable (U.indicator (fun _ => (2*R)*(4*R))) (volume.prod volume) :=
    (integrable_indicator_iff hm).mpr (integrableOn_const hvol)
  apply hc.mono' hf.aestronglyMeasurable
  apply Eventually.of_forall
  rintro ⟨s,d⟩
  change ‖physical K θ s d‖ ≤ _
  by_cases hs : R < |s|
  · have hx : (s,d) ∉ U := fun he => (not_le.mpr hs) (abs_le.mpr he.1)
    rw [indicator_of_notMem hx]
    simp [physical,(h.abox θ d).outside s hs]
  by_cases hd : 2*R < |d|
  · have hx : (s,d) ∉ U := fun he => (not_le.mpr hd) (abs_le.mpr he.2)
    rw [indicator_of_notMem hx]
    simp [physical,h.d_out θ d hd]
  have hx : (s,d) ∈ U := ⟨abs_le.mp (le_of_not_gt hs),abs_le.mp (le_of_not_gt hd)⟩
  rw [indicator_of_mem hx]
  have wB (r : ℝ) : |len K θ r| ≤ 2*R := (h.wbox θ).bound r
  have ha : |ac K θ d s| ≤ 1 := h.ale θ d s
  have he : |len K θ s - (len K θ (s+2/d)+len K θ (s-2/d))/2| ≤ 4*R := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (wB s),abs_le.mp (wB (s+2/d)),abs_le.mp (wB (s-2/d))]
  unfold physical
  rw [Real.norm_eq_abs,abs_mul,abs_abs,abs_mul]
  exact mul_le_mul (le_of_not_gt hd)
    ((mul_le_of_le_one_left (abs_nonneg _) ha).trans he) (by positivity) (by have := h.pos; positivity)

lemma Enclosed.physical_FT (h : Enclosed K R) (θ d : ℝ) :
    (∫ s, physical K θ s d) = ∫ ξ, spectral K θ d ξ := by
  have ha := h.abox θ d
  have hw := h.wbox θ
  unfold physical spectral coeff symbolD
  simp_rw [mul_assoc |d| (1 - Real.cos _)]
  rw [integral_const_mul, integral_const_mul,
    symmetric_shift ha.int ha.l2 hw.int hw.l2]

lemma spectral_meas (h : MeasurableSet K) : Measurable (packed (spectral K)) := by
  refine Measurable.mul ?_
    (meas_coeff h measurable_fst measurable_snd.fst measurable_snd.snd)
  unfold symbolD
  fun_prop

lemma symbol_bounds (ξ d : ℝ) : 0 ≤ symbolD ξ d ∧ symbolD ξ d ≤ 2 * |d| := by
  unfold symbolD
  refine ⟨mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (Real.cos_le_one _)), ?_⟩
  rw [mul_comm (2:ℝ) |d|]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.neg_one_le_cos (2*π*(2/d)*ξ)]) (abs_nonneg d)

lemma spectral_bound (K : Set (ℝ × ℝ)) (θ d ξ : ℝ) :
    ‖spectral K θ d ξ‖ ≤ cover K θ d ξ := by
  rw [spectral,cover,Real.norm_eq_abs,abs_mul,abs_of_nonneg (symbol_bounds ξ d).1]
  exact mul_le_mul_of_nonneg_right (symbol_bounds ξ d).2 (abs_nonneg _)

lemma Enclosed.spectral_int (h : Enclosed K R) :
    Integrable (packed (spectral K)) spMeasure :=
  h.cover_triple.mono' (spectral_meas h.meas).aestronglyMeasurable
    (Eventually.of_forall fun x => spectral_bound K x.1 x.2.1 x.2.2)

lemma Enclosed.int_phys (h : Enclosed K R) :
    (∫ θ in Ioc (0:ℝ) π, ∫ s, ∫ d, physical K θ s d) =
      ∫ p, packed (spectral K) p ∂spMeasure := by
  rw [integral_prod _ h.spectral_int]
  apply integral_congr_ae
  filter_upwards [h.spectral_int.prod_right_ae] with θ hθ
  rw [integral_prod _ hθ]
  have hsw := integral_integral_swap (h.physical_int θ)
  exact hsw.trans (integral_congr_ae (Eventually.of_forall (h.physical_FT θ)))

end PairDiscrepancy

section Expansion
variable {K : Set (ℝ × ℝ)} {R : ℝ}

def rho (ξ : ℝ) : ℝ := 4*π*|ξ|
def wave (φ : ℝ → ℝ) (ξ d : ℝ) := rho ξ * φ (d / rho ξ)
def summand (K : Set (ℝ × ℝ)) (φ : ℝ → ℝ) (θ d ξ : ℝ) :=
  wave φ ξ d * coeff K θ d ξ

lemma wave_meas (h : MeasurableSet K) {φ : ℝ → ℝ} (hp : Continuous φ) :
    Measurable (packed (summand K φ)) := by
  refine Measurable.mul ?_
    (meas_coeff h measurable_fst measurable_snd.fst measurable_snd.snd)
  unfold wave rho
  fun_prop

lemma rescale_symbol (ξ d : ℝ) :
    rho ξ * (|d / rho ξ| * (1 - Real.cos (1 / (d / rho ξ)))) = symbolD ξ d := by
  by_cases hz : ξ = 0
  · simp [rho,hz,symbolD]
  by_cases hd : d = 0
  · simp [hd,symbolD]
  have hρ : 0 < rho ξ := by unfold rho; positivity
  have hcos : Real.cos (1 / (d / rho ξ)) = Real.cos (2*π*(2/d)*ξ) := by
    unfold rho
    rcases le_total 0 ξ with hx|hx
    · rw [abs_of_nonneg hx]
      congr 1
      field_simp
      ring
    · rw [abs_of_nonpos hx, ← Real.cos_neg (2*π*(2/d)*ξ)]
      congr 1
      field_simp
      ring
  rw [abs_div,abs_of_pos hρ,hcos,← mul_assoc,mul_div_cancel₀ _ hρ.ne']
  rfl

variable {Φ : ℕ → ℝ → ℝ}
lemma sum_symbol (hk : ∀ x : ℝ, HasSum (fun i => Φ i x) (|x| * (1 - Real.cos (1/x))))
    (ξ d : ℝ) : HasSum (fun i => wave (Φ i) ξ d) (symbolD ξ d) := by
  rw [← rescale_symbol]
  exact (hk _).mul_left (rho ξ)

lemma Enclosed.expansion (h : Enclosed K R) (hc : ∀ i, Continuous (Φ i))
    (hp : ∀ i x, 0 ≤ Φ i x)
    (hk : ∀ x : ℝ, HasSum (fun i => Φ i x) (|x| * (1 - Real.cos (1/x)))) :
    HasSum (fun i => ∫ x, packed (summand K (Φ i)) x ∂spMeasure)
      (∫ x, packed (spectral K) x ∂spMeasure) ∧
    ∀ i, Integrable (packed (summand K (Φ i))) spMeasure := by
  let F := fun i => packed (summand K (Φ i))
  let G := packed (spectral K)
  have hf (i : ℕ) : Measurable (F i) := wave_meas h.meas (hc i)
  have hw (i : ℕ) (ξ d : ℝ) : 0 ≤ wave (Φ i) ξ d :=
    mul_nonneg (by unfold rho; positivity) (hp _ _)
  have hs (x : ℝ × ℝ × ℝ) : HasSum (fun i => F i x) (G x) :=
    (sum_symbol hk x.2.2 x.2.1).mul_right (coeff K x.1 x.2.1 x.2.2)
  have hs' (x : ℝ × ℝ × ℝ) : HasSum (fun i => ‖F i x‖) ‖G x‖ := by
    rcases x with ⟨θ,d,ξ⟩
    simp only [F,G,packed,summand,spectral,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw _ _ _),
      abs_of_nonneg (symbol_bounds ξ d).1]
    exact (sum_symbol hk ξ d).mul_right _
  constructor
  · apply hasSum_integral_of_dominated_convergence (fun i x => ‖F i x‖)
    · exact fun i => (hf i).aestronglyMeasurable
    · exact fun i => Eventually.of_forall fun _ => le_rfl
    · exact Eventually.of_forall fun x => (hs' x).summable
    · have eq (x : ℝ × ℝ × ℝ) : (∑' i, ‖F i x‖) = ‖G x‖ := (hs' x).tsum_eq
      simp_rw [eq]
      exact h.spectral_int.norm
    · exact Eventually.of_forall hs
  · intro i
    apply h.spectral_int.norm.mono' (hf i).aestronglyMeasurable
    exact Eventually.of_forall fun x => ((hs' x).summable.le_tsum i
      (fun _ _ => norm_nonneg _)).trans_eq (hs' x).tsum_eq

def realJ (K : Set (ℝ × ℝ)) (φ : ℝ → ℝ) :=
  ∫ θ in Ioc (0:ℝ) π, ∫ ξ : ℝ, ∫ d : ℝ, wave φ ξ d *
    (∫ s : ℝ, ac K θ d s *
      (∫ t : ℝ, len K θ t * Real.cos (2 * π * ξ * (t - s))))

lemma Enclosed.J_formula (h : Enclosed K R) (φ : ℝ → ℝ) :
    realJ K φ = ∫ θ in Ioc (0:ℝ) π, ∫ ξ : ℝ, ∫ d : ℝ, summand K φ θ d ξ := by
  apply integral_congr_ae
  refine Eventually.of_forall fun θ => ?_
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  refine integral_congr_ae (Eventually.of_forall fun d => ?_)
  exact congrArg (wave φ ξ d * ·) (prodFT_real (h.abox θ d).int (h.wbox θ).int ξ).symm

lemma Enclosed.J_expansion (h : Enclosed K R) (φ : ℝ → ℝ)
    (hf : Integrable (packed (summand K φ)) spMeasure) :
    realJ K φ = ∫ p, packed (summand K φ) p ∂spMeasure := by
  rw [h.J_formula,integral_prod _ hf]
  apply integral_congr_ae
  filter_upwards [hf.prod_right_ae] with θ ht
  exact (integral_prod_symm _ ht).symm

/-- The exact Plancherel expansion H2 of mo-218508.R3. -/
theorem cosine_expansion : ChordRoot.H2 := by
  intro K hK p f w g J Φ hreg hk
  obtain ⟨R,h⟩ := enclosed_of_compact hK
  obtain ⟨hs,hi⟩ := h.expansion (fun i => (hreg i).1.continuous)
    (fun i => (hreg i).2.2.1) hk
  have ej : (fun i => J (Φ i)) =
      (fun i => ∫ p, packed (summand K (Φ i)) p ∂spMeasure) :=
    funext fun i => h.J_expansion _ (hi i)
  rw [ej]
  rw [← h.int_phys] at hs
  convert hs using 1
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  exact integral_congr_ae (Eventually.of_forall (h.physical_eq θ s))

end Expansion

end ChordProof

end

/- ## A Lipschitz bound for the normalized section and two scalar integrals -/

noncomputable section
open MeasureTheory Set Filter Topology FourierTransform SchwartzMap
open scoped ENNReal NNReal Real ComplexConjugate ContDiff
namespace ChordProof

section Perspective

def perspective (z : ℂ) (w : ℝ) := w + ‖z‖ ^ 2 / w
def supportEval (p z : ℂ) (w : ℝ) := 2 * (z * conj p).re + (1 - ‖p‖^2)*w

lemma norm_sub_expand (z q : ℂ) :
    ‖z-q‖^2 = ‖z‖^2 - 2*(z * conj q).re + ‖q‖^2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

lemma supportEval_le {z : ℂ} {w : ℝ} (h : ‖z‖ ≤ w) (p : ℂ) :
    supportEval p z w ≤ perspective z w := by
  rcases (norm_nonneg z).trans h |>.eq_or_lt with he|hp
  · subst w
    have hz := norm_le_zero_iff.mp h
    simp [hz,supportEval,perspective]
  have hx := sq_nonneg ‖z - (w : ℂ) * p‖
  rw [norm_sub_expand, norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
    map_mul,Complex.conj_ofReal,← mul_assoc,mul_comm z,mul_assoc] at hx
  rw [Complex.re_ofReal_mul] at hx
  unfold supportEval perspective
  rw [← sub_le_iff_le_add', le_div_iff₀ hp]
  linarith only [hx]

lemma supportEval_eq {z : ℂ} {w : ℝ} (h : ‖z‖ ≤ w) :
    ∃ p : ℂ, ‖p‖ ≤ 1 ∧ supportEval p z w = perspective z w := by
  rcases ((norm_nonneg z).trans h).eq_or_lt with he|hp
  · subst w
    have hz := norm_le_zero_iff.mp h
    exact ⟨0,by simp,by simp [hz,supportEval,perspective]⟩
  refine ⟨z / w,?_,?_⟩
  · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    exact div_le_one_of_le₀ h hp.le
  · unfold supportEval perspective
    rw [map_div₀,Complex.conj_ofReal,← mul_div_assoc,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,← Complex.ofReal_div,Complex.ofReal_re,
      norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    field_simp
    ring

lemma supportEval_diff {p : ℂ} (hp : ‖p‖ ≤ 1) (z z' : ℂ) (w w' : ℝ) :
    (supportEval p z w - supportEval p z' w') ^ 2 ≤
        4 * ‖z-z'‖^2 + (w-w')^2 := by
  let r := ‖p‖
  let a := 2 * ‖z-z'‖
  let b := |w-w'|
  have hr : 0 ≤ r := norm_nonneg _
  have hr' : r ^ 2 ≤ 1 := by nlinarith only [hr,show r ≤ 1 from hp]
  have hb : 0 ≤ b := abs_nonneg _
  have ha : 0 ≤ a := by unfold a; positivity
  have eu : supportEval p z w - supportEval p z' w' =
      2 * ((z-z') * conj p).re + (1-r^2)*(w-w') := by
    rw [sub_mul,Complex.sub_re]
    unfold supportEval r
    ring
  have u : |supportEval p z w - supportEval p z' w'| ≤ r*a + (1-r^2)*b := by
    rw [eu]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul (1-r^2),abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_of_nonneg (sub_nonneg.mpr hr')]
    refine add_le_add ?_ le_rfl
    have hq := Complex.abs_re_le_norm ((z-z') * conj p)
    rw [norm_mul,RCLike.norm_conj] at hq
    unfold r a
    linarith
  have hunit : r^2+(1-r^2)^2 ≤ 1 := by
    nlinarith only [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hr')]
  apply (sq_le_sq.mpr (u.trans (le_abs_self _))).trans
  calc
    _ ≤ (r^2+(1-r^2)^2)*(a^2+b^2) := by
      nlinarith only [sq_nonneg (r*b-(1-r^2)*a)]
    _ ≤ a^2+b^2 := mul_le_of_le_one_left (by positivity) hunit
    _ = _ := by unfold a b; rw [sq_abs]; ring

theorem perspective_diff {z z' : ℂ} {w w' : ℝ} (h : ‖z‖ ≤ w) (h' : ‖z'‖ ≤ w') :
    (perspective z w - perspective z' w')^2 ≤ 4 * ‖z-z'‖^2 + (w-w')^2 := by
  have order {u v : ℂ} {s t : ℝ} (hu : ‖u‖ ≤ s) (hv : ‖v‖ ≤ t)
      (hle : perspective v t ≤ perspective u s) :
      (perspective u s - perspective v t)^2 ≤ 4 * ‖u-v‖^2 + (s-t)^2 := by
    obtain ⟨p,hp,he⟩ := supportEval_eq hu
    have h₁ := supportEval_le hv p
    exact (pow_le_pow_left₀ (sub_nonneg.mpr hle)
      (sub_le_sub he.ge h₁) 2).trans (supportEval_diff hp u v s t)
  rcases le_total (perspective z' w') (perspective z w) with hle|hle
  · exact order h h' hle
  · rw [sub_sq_comm,norm_sub_rev,sub_sq_comm w]
    exact order h' h hle

end Perspective

section Angular
open Real
def qWeight (b x z : ℝ) := x^2 / (1 + (b*x*z)^2)

lemma qpos (b x z : ℝ) : 0 ≤ qWeight b x z := by unfold qWeight; positivity

lemma qbound {b z : ℝ} (hb : 0 < b) (hz : z ≠ 0) (x : ℝ) :
    qWeight b x z ≤ 1/(b*z)^2 := by
  unfold qWeight
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only

lemma qcont (b : ℝ) : Continuous (fun x : ℝ × ℝ => qWeight b x.1 x.2) := by
  unfold qWeight
  exact (continuous_fst.pow 2).div (by fun_prop) (by intro x; positivity)

lemma qint {b : ℝ} (hb : 0 < b) (x : ℝ) : Integrable (qWeight b x) := by
  by_cases hx : x = 0
  · simp [hx,show qWeight b 0 = fun _ => 0 by ext; simp [qWeight]]
  have hi := (integrable_comp_mul_left_iff _ (mul_ne_zero hb.ne' hx)).mpr
    integrable_inv_one_add_sq
  unfold qWeight
  simpa only [div_eq_mul_inv] using (hi.const_mul (x^2))

lemma qval {b : ℝ} (hb : 0 < b) (x : ℝ) :
    (∫ z, qWeight b x z) = π/b*|x| := by
  simp only [qWeight,div_eq_mul_inv, integral_const_mul]
  rw [Measure.integral_comp_mul_left (fun y : ℝ => (1+y^2)⁻¹) (b*x),
    smul_eq_mul, integral_univ_inv_one_add_sq,abs_inv,abs_mul, abs_of_pos hb,← sq_abs]
  by_cases hx : x = 0
  · simp [hx]
  field_simp

def projX (v : ℝ × ℝ) (θ : ℝ) := v.1 * cos θ + v.2 * sin θ
def projZ (v : ℝ × ℝ) (θ : ℝ) := v.2 * cos θ - v.1 * sin θ

lemma proj_sq (v : ℝ × ℝ) (θ : ℝ) :
    projX v θ ^ 2 + projZ v θ ^ 2 = v.1 ^ 2 + v.2 ^ 2 := by
  unfold projX projZ
  linear_combination (v.1^2 + v.2^2) * (Real.sin_sq_add_cos_sq θ)

lemma proj_der (v : ℝ × ℝ) (θ : ℝ) :
    HasDerivAt (projX v) (projZ v θ) θ ∧ HasDerivAt (projZ v) (-(projX v θ)) θ := by
  constructor
  · convert ((hasDerivAt_cos θ).const_mul v.1).add ((hasDerivAt_sin θ).const_mul v.2) using 1
    all_goals try rfl
    unfold projZ
    ring
  · convert ((hasDerivAt_cos θ).const_mul v.2).sub ((hasDerivAt_sin θ).const_mul v.1) using 1
    all_goals try rfl
    unfold projX
    ring

lemma elliptic_pos {v : ℝ × ℝ} (hv : 0 < v.1^2 + v.2^2)
    {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    0 < projX v θ ^ 2 + a * projZ v θ ^ 2 := by
  rcases eq_or_ne (projX v θ) 0 with hx|hx
  · rw [← proj_sq v θ,hx,zero_pow (by decide : 2 ≠ 0),zero_add] at hv
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos ha hv)
  positivity

def angularPrim (v : ℝ × ℝ) (a θ : ℝ) :=
  θ + arctan ((1-a) * (projX v θ * projZ v θ) / (projX v θ ^2 + a * projZ v θ ^2))

def angularDer (v : ℝ × ℝ) (a θ : ℝ) :=
  a * (v.1^2 + v.2^2) / (projX v θ ^ 2 + a^2 * projZ v θ ^ 2)

set_option maxHeartbeats 800000 in
lemma angular_algebra (a x z : ℝ) (hd : 0 < x ^ 2 + a * z ^ 2)
    (he : 0 < x ^ 2 + a ^ 2 * z ^ 2) :
    a*(x^2+z^2) / (x^2+a^2*z^2) = 1 + 1 / (1+((1-a)*(x*z)/(x^2+a*z^2))^2) *
    (((1-a)*(z*z+x*(-x))*(x^2+a*z^2)-(1-a)*(x*z)*(2*x*z+a*(2*z*(-x)))) /
     (x^2+a*z^2)^2) := by
  field_simp
  ring

lemma angular_deriv {v : ℝ × ℝ} (hv : 0 < v.1^2 + v.2^2)
    {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    HasDerivAt (angularPrim v a) (angularDer v a θ) θ := by
  have hd := elliptic_pos hv ha θ
  have he := elliptic_pos hv (pow_pos ha 2) θ
  obtain ⟨hx,hz⟩ := proj_der v θ
  have hc := (hasDerivAt_id' θ).add ((((hx.mul hz).const_mul (1-a)).div
    ((hx.fun_pow 2).add ((hz.fun_pow 2).const_mul a)) hd.ne').arctan)
  convert hc using 1
  all_goals try rfl
  unfold angularDer
  rw [← proj_sq v θ]
  simp only [Pi.div_apply, Pi.add_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  exact angular_algebra _ _ _ hd he

lemma angular_terminal (v : ℝ × ℝ) (a : ℝ) : angularPrim v a π - angularPrim v a 0 = π := by
  simp [angularPrim, projX, projZ]

lemma angular_lower {b : ℝ} (hb : 0 < b) {v : ℝ × ℝ} (hv : 0 < v.1^2 + v.2^2)
    (θ : ℝ) :
    b*qWeight b (projX v θ) (projZ v θ) ≤ angularDer v (b * (v.1^2 + v.2^2)) θ := by
  have he := elliptic_pos hv (pow_pos (mul_pos hb hv) 2) θ
  have u : projX v θ ^ 2 ≤ v.1^2 + v.2^2 :=
    (le_add_of_nonneg_right (sq_nonneg (projZ v θ))).trans_eq (proj_sq v θ)
  unfold angularDer qWeight
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) he]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) u 2) hb.le]

lemma angular_cont (b : ℝ) (v : ℝ × ℝ) :
    Continuous (fun θ => qWeight b (projX v θ) (projZ v θ)) := by
  exact (qcont b).comp (show Continuous (fun θ => (projX v θ,projZ v θ)) by
    unfold projX projZ; fun_prop)

lemma angular_bound {b : ℝ} (hb : 0 < b) (v : ℝ × ℝ) :
    (∫ θ in Ioc (0:ℝ) π, qWeight b (projX v θ) (projZ v θ)) ≤ π/b := by
  by_cases hv : 0 < v.1^2 + v.2^2
  · let a := b * (v.1^2 + v.2^2)
    have ha := mul_pos hb hv
    have hc : Continuous (angularDer v a) := by
      unfold angularDer
      exact continuous_const.div (by unfold projX projZ; fun_prop)
        (fun θ => (elliptic_pos hv (pow_pos ha 2) θ).ne')
    have hp := hc.intervalIntegrable (μ := volume) 0 π
    rw [le_div_iff₀ hb, mul_comm,← integral_const_mul,← intervalIntegral.integral_of_le pi_pos.le]
    refine (intervalIntegral.integral_mono_on pi_pos.le
      ((continuous_const.mul (angular_cont b v)).intervalIntegrable _ _) hp
      (fun θ _ => angular_lower hb hv θ)).trans ?_
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := angularPrim v a) (fun θ _ => angular_deriv hv ha θ) hp, angular_terminal]
  · have hx : v.1 = 0 := by nlinarith [sq_nonneg v.2]
    have hz : v.2 = 0 := by nlinarith [sq_nonneg v.1]
    simp only [projX,hx,hz,zero_mul,zero_add,qWeight,zero_pow (by decide : 2 ≠ 0),
      zero_div,integral_zero]
    positivity

end Angular

end ChordProof

end

/- ## Fourier transform of the normalized section -/

noncomputable section
open MeasureTheory Set Filter Topology FourierTransform SchwartzMap
open scoped ENNReal NNReal Real ComplexConjugate ContDiff
namespace ChordProof

section Sections

variable {K : Set (ℝ × ℝ)} {R : ℝ} {X : Type*} [MeasurableSpace X]

def lineT (K : Set (ℝ × ℝ)) (θ z s : ℝ) := ftR (lineF K θ s) z
def pairT (K : Set (ℝ × ℝ)) (θ ξ d : ℝ) := ftR (ac K θ d) ξ
def aug (K : Set (ℝ × ℝ)) (θ z s : ℝ) :=
  perspective (lineT K θ z s) (len K θ s)

lemma meas_lineT (h : MeasurableSet K) {θ z s : X → ℝ}
    (ht : Measurable θ) (hz : Measurable z) (hs : Measurable s) :
    Measurable (fun x => lineT K (θ x) (z x) (s x)) := by
  apply ft_param (fun x => liftR (lineF K (θ x) (s x))) _ z hz
  exact Complex.continuous_ofReal.measurable.comp (meas_lineF h (ht.comp measurable_fst)
    (hs.comp measurable_fst) measurable_snd)

lemma meas_pairT (h : MeasurableSet K) {θ ξ d : X → ℝ}
    (ht : Measurable θ) (hx : Measurable ξ) (hd : Measurable d) :
    Measurable (fun x => pairT K (θ x) (ξ x) (d x)) := by
  apply ft_param (fun x => liftR (ac K (θ x) (d x))) _ ξ hx
  exact Complex.continuous_ofReal.measurable.comp (meas_ac h (ht.comp measurable_fst)
    (hd.comp measurable_fst) measurable_snd)

lemma meas_aug (h : MeasurableSet K) {θ z s : X → ℝ}
    (ht : Measurable θ) (hz : Measurable z) (hs : Measurable s) :
    Measurable (fun x => aug K (θ x) (z x) (s x)) :=
  (meas_len h ht hs).add (((meas_lineT h ht hz hs).norm.pow_const 2).div (meas_len h ht hs))

lemma lineT_zero (K : Set (ℝ × ℝ)) (θ : ℝ) :
    lineT K θ 0 = liftR (len K θ) := by
  ext s
  simp [lineT,ftR,fourier_repr,liftR,len,integral_complex_ofReal]

lemma lineT_bound (K : Set (ℝ × ℝ)) (θ z s : ℝ) :
    ‖lineT K θ z s‖ ≤ len K θ s := by
  refine (fourier_abs_bound (f := liftR (lineF K θ s)) z).trans ?_
  simp only [liftR, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (F_pos _ _ _ _)]
  exact le_rfl

lemma Enclosed.lineTbox (h : Enclosed K R) (θ z : ℝ) : Box R (2*R) (lineT K θ z) := by
  refine ⟨meas_lineT h.meas measurable_const measurable_const measurable_id,fun s =>
    (lineT_bound K θ z s).trans ((le_abs_self _).trans ((h.wbox θ).bound s)),?_⟩
  intro s hs
  exact norm_le_zero_iff.mp ((lineT_bound K θ z s).trans_eq (h.w_out θ s hs))

lemma Enclosed.pairTbox (h : Enclosed K R) (θ ξ : ℝ) : Box (2*R) (2*R) (pairT K θ ξ) := by
  refine ⟨meas_pairT h.meas measurable_const measurable_const measurable_id,?_,?_⟩
  · intro d
    simpa only [pairT,ftR,mul_one] using (h.abox θ d).intoComplex.ft_bound h.pos.le ξ
  · intro d hd
    simp [pairT,h.d_out θ d hd,ftR,fourier_repr,liftR]

lemma Enclosed.augbox (h : Enclosed K R) (θ z : ℝ) : Box R (4*R) (aug K θ z) := by
  refine ⟨meas_aug h.meas measurable_const measurable_const measurable_id,?_,?_⟩
  · intro s
    have hp := len_pos K θ s
    have hu : len K θ s ≤ 2 * R := (le_abs_self _).trans ((h.wbox θ).bound s)
    unfold aug perspective
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rcases hp.eq_or_lt with hw|hw
    · rw [← hw,div_zero,add_zero]
      have := h.pos
      positivity
    have ha := pow_le_pow_left₀ (norm_nonneg _) (lineT_bound K θ z s) 2
    have hz : ‖lineT K θ z s‖ ^2 / len K θ s ≤ len K θ s :=
      (div_le_iff₀ hw).mpr (by simpa only [sq] using ha)
    linarith
  · intro s hs
    simp [aug,perspective,h.w_out θ s hs]

lemma rectangle_int {f : ℝ → ℝ → ℂ} {r r' c : ℝ}
    (hm : Measurable (Function.uncurry f)) (hr : 0 ≤ r')
    (ha : ∀ s, Box r' c (f s)) (hs : ∀ s, r < |s| → ∀ d, f s d = 0) :
    Integrable (Function.uncurry f) (volume.prod volume) := by
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall (fun s => (ha s).int),?_⟩
  refine Box.int (R := r) (C := 2*r'*c) ?_
  refine ⟨hm.norm.stronglyMeasurable.integral_prod_right.measurable,?_,?_⟩
  · intro s
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (ha s).length_bound hr
  · intro s ht
    simp [Function.uncurry,hs s ht]

lemma times_phase_prod {f : ℝ → ℝ → ℂ}
    (hi : Integrable (Function.uncurry f) (volume.prod volume))
    {p : ℝ → ℝ → ℝ} (hp : Measurable (Function.uncurry p)) :
    Integrable (Function.uncurry (fun x y => phase (p x y) * f x y))
      (volume.prod volume) := by
  exact hi.norm.mono' ((phase_cont.measurable.comp hp).aestronglyMeasurable.mul
    hi.aestronglyMeasurable) (Eventually.of_forall fun x => by simp [Function.uncurry])

lemma fourier_inside {f : ℝ → ℝ → ℂ}
    (hi : Integrable (Function.uncurry f) (volume.prod volume)) (z : ℝ) :
    (𝓕 (fun s => ∫ u, f u s)) z = ∫ u, (𝓕 (f u)) z := by
  simp_rw [fourier_repr,← integral_const_mul]
  exact (integral_integral_swap (times_phase_prod hi (p := fun _ s => -2*π*s*z)
    (by unfold Function.uncurry; fun_prop))).symm

lemma shifted_prod_int {f g : ℝ → ℂ}
    (hf : Integrable f) (hg : Integrable g) (mf : Measurable f) (mg : Measurable g)
    {p : ℝ → ℝ} (mp : Measurable p) :
    Integrable (Function.uncurry (fun u s => f u * g (s + p u))) (volume.prod volume) := by
  have hm := ((mf.comp (measurable_fst (β := ℝ))).mul
    (mg.comp (measurable_snd.add (mp.comp measurable_fst))))
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨Eventually.of_forall (fun u =>
    (for_shift hg (p u)).const_mul (f u)),?_⟩
  change Integrable (fun u => ∫ s, ‖f u * g (s + p u)‖)
  simp_rw [norm_mul,integral_const_mul]
  have hh (u : ℝ) : (∫ s, ‖g (s + p u)‖) = ∫ s, ‖g s‖ :=
    integral_add_right_eq_self (fun s => ‖g s‖) _
  simp_rw [hh]
  exact hf.norm.mul_const _

lemma fourier_shifted_prod {f g : ℝ → ℂ}
    (hf : Integrable f) (hg : Integrable g) (mf : Measurable f) (mg : Measurable g)
    {p : ℝ → ℝ} (mp : Measurable p) (z : ℝ) :
    (𝓕 (fun s => ∫ u, f u * g (s + p u))) z =
    (∫ u, phase (2 * π * p u * z) * f u) * (𝓕 g) z := by
  rw [fourier_inside (shifted_prod_int hf hg mf mg mp),← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [mul_comm (phase _) (f u), mul_assoc,← fourier_shift g (p u) z,
        fourier_repr,fourier_repr,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  ring

lemma fourier_corr {f : ℝ → ℝ} (hf : Integrable f) (mf : Measurable f) (z : ℝ) :
    ftR (fun d => ∫ u, f u * f (u+d)) z = (‖ftR f z‖^2 : ℝ) := by
  have hL : Measurable (liftR f) := Complex.continuous_ofReal.measurable.comp mf
  have he : liftR (fun d => ∫ u, f u * f (u+d)) =
      (fun d => ∫ u, liftR f u * liftR f (d+id u)) := by
    funext d
    simp only [liftR, ← integral_complex_ofReal, Complex.ofReal_mul, id_eq]
    simp_rw [add_comm d]
  have hq : (∫ u, phase (2 * π * id u * z) * liftR f u) = conj (ftR f z) := by
    rw [ftR, fourier_repr,← integral_conj]
    simp [liftR,neg_mul]
  rw [ftR,he,fourier_shifted_prod (lift_int hf) (lift_int hf) hL hL measurable_id,
    hq, mul_comm,← Complex.normSq_eq_norm_sq]
  exact Complex.mul_conj (ftR f z)

lemma Enclosed.ac_transform (h : Enclosed K R) (θ z s : ℝ) :
    ftR (fun d => ac K θ d s) z = ↑(‖lineT K θ z s‖ ^ 2 / len K θ s) := by
  have ha : ftR (pairs K θ s) z = ↑(‖lineT K θ z s‖^2) :=
    fourier_corr (h.Fbox θ s).int (h.Fbox θ s).meas z
  rw [Complex.ofReal_div,← ha,ftR,ftR,fourier_repr,fourier_repr]
  simp only [ac,liftR,Complex.ofReal_div,← mul_div_assoc,integral_div]

lemma double_transform {f : ℝ → ℝ → ℂ}
    (hi : Integrable (Function.uncurry f) (volume.prod volume)) (ξ z : ℝ) :
    (𝓕 (fun d => (𝓕 (f d)) ξ)) z = (𝓕 (fun s => (𝓕 (fun d => f d s)) z)) ξ := by
  have hi' := times_phase_prod (times_phase_prod hi (p := fun _ s => -2*π*s*ξ)
    (by unfold Function.uncurry; fun_prop)) (p := fun d _ => -2*π*d*z)
    (by unfold Function.uncurry; fun_prop)
  simp_rw [fourier_repr,← integral_const_mul]
  rw [integral_integral_swap hi']
  apply integral_congr_ae
  exact Eventually.of_forall fun s => integral_congr_ae
    (Eventually.of_forall fun d => by ring)

lemma fourier_sub {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (ξ : ℝ) :
    (𝓕 (fun u => f u - g u)) ξ = (𝓕 f) ξ - (𝓕 g) ξ := by
  simp_rw [fourier_repr,mul_sub]
  exact integral_sub (bounded_phase hf (by fun_prop)) (bounded_phase hg (by fun_prop))

lemma Enclosed.aug_transform (h : Enclosed K R) (θ ξ z : ℝ) :
    ftR (aug K θ z) ξ = (𝓕 (pairT K θ ξ)) z + ftR (len K θ) ξ := by
  have hi : Integrable (Function.uncurry (fun d => liftR (ac K θ d))) (volume.prod volume) := by
    refine rectangle_int (r := 2*R) (c := 1) ?_ h.pos.le (fun d => (h.abox θ d).intoComplex) ?_
    · exact Complex.continuous_ofReal.measurable.comp
        (meas_ac h.meas measurable_const measurable_fst measurable_snd)
    · intro d hd s
      simp [liftR,h.d_out θ d hd]
  have he : (fun s => (𝓕 (fun d => liftR (ac K θ d) s)) z) =
      (fun s => liftR (aug K θ z) s - liftR (len K θ) s) := by
    funext s
    change ftR (fun d => ac K θ d s) z = _
    rw [h.ac_transform]
    simp [liftR,aug,perspective]
  rw [← sub_eq_iff_eq_add]
  change _ = (𝓕 (fun d => (𝓕 (liftR (ac K θ d))) ξ)) z
  rw [double_transform hi,he,fourier_sub (h.augbox θ z).intoComplex.int (h.wbox θ).intoComplex.int]
  rfl

end Sections

end ChordProof

end

/- ## The slice identity and weighted estimates for the linear terms -/

noncomputable section
open MeasureTheory Set Filter Topology FourierTransform SchwartzMap
open scoped ENNReal NNReal Real ComplexConjugate ContDiff
namespace ChordProof

open Real

section Plane

variable {K : Set (ℝ × ℝ)} {R : ℝ}

def chart := Complex.measurableEquivRealProd
def liftK (K : Set (ℝ × ℝ)) (z : ℂ) := K.indicator (fun _ => (1:ℂ)) (chart z)
def energy (K : Set (ℝ × ℝ)) (v : ℝ × ℝ) := ‖(𝓕 (liftK K)) (chart.symm v)‖ ^ 2

lemma liftK_sq (K : Set (ℝ × ℝ)) (z : ℂ) : ‖liftK K z‖^2 = K.indicator (1 : ℝ × ℝ → ℝ) (chart z) := by
  by_cases hz : chart z ∈ K <;> simp [liftK,hz]

lemma liftK_int (hk : IsCompact K) : Integrable (liftK K) := by
  have hi : Integrable (K.indicator (fun _ => (1:ℂ))) :=
    (integrable_indicator_iff hk.measurableSet).mpr (integrableOn_const hk.measure_lt_top.ne)
  exact Complex.volume_preserving_equiv_real_prod.integrable_comp_of_integrable hi

lemma liftK_l2 (hk : IsCompact K) : MemLp (liftK K) 2 := by
  refine (memLp_two_iff_integrable_sq_norm (liftK_int hk).aestronglyMeasurable).mpr ?_
  simp_rw [liftK_sq]
  exact Complex.volume_preserving_equiv_real_prod.integrable_comp_of_integrable
    ((integrable_indicator_iff hk.measurableSet).mpr
      (integrableOn_const (C := (1:ℝ)) hk.measure_lt_top.ne))

lemma energy_cont (hk : IsCompact K) : Continuous (energy K) := by
  apply Continuous.pow
  apply Continuous.norm
  apply (continuity_ft (liftK_int hk)).comp
  exact Complex.equivRealProdCLM.symm.continuous

lemma energy_pos (K : Set (ℝ × ℝ)) (v : ℝ × ℝ) : 0 ≤ energy K v := sq_nonneg _

lemma energy_int (hk : IsCompact K) : Integrable (energy K) :=
  Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_of_integrable
    (ft_sq_integrable (liftK_int hk) (liftK_l2 hk))

lemma energy_total (hk : IsCompact K) : (∫ v, energy K v) = volume.real K := by
  have hc := Complex.volume_preserving_equiv_real_prod
  unfold energy
  refine (hc.symm.integral_comp chart.symm.measurableEmbedding
      (fun z => ‖(𝓕 (liftK K)) z‖ ^ 2)).trans ?_
  refine (plancherel_sq (liftK_int hk) (liftK_l2 hk)).trans ?_
  simp_rw [liftK_sq]
  exact (hc.integral_comp chart.measurableEmbedding (K.indicator (1 : ℝ × ℝ → ℝ))).trans
    (integral_indicator_one hk.measurableSet)

lemma pt_inner (θ s u ξ z : ℝ) :
    inner ℝ (chart.symm (pt θ s u)) (chart.symm (pt θ ξ z)) = s*ξ + u*z := by
  simp only [chart,Complex.measurableEquivRealProd_symm_apply,pt,Complex.inner,
    Complex.mul_re,Complex.conj_re,Complex.conj_im]
  linear_combination (s*ξ+u*z) * Real.sin_sq_add_cos_sq θ

lemma pt_lift (K : Set (ℝ × ℝ)) (θ s u : ℝ) :
    liftK K (chart.symm (pt θ s u)) = liftR (lineF K θ s) u := by
  by_cases he : pt θ s u ∈ K <;> simp [liftK,liftR,lineF,he]

lemma angle_rotate {f : ℝ × ℝ → ℂ} (hm : Measurable f) (θ : ℝ) :
    (∫ v, f v) = ∫ v : ℝ × ℝ, f (pt θ v.1 v.2) := by
  have ha := rotate_preserving θ
  exact (congrArg (fun μ => ∫ v, f v ∂μ) ha.map_eq.symm).trans
    (integral_map ha.measurable.aemeasurable hm.aestronglyMeasurable)

lemma Enclosed.slice (h : Enclosed K R) (θ ξ z : ℝ) :
    (𝓕 (liftK K)) (chart.symm (pt θ ξ z)) = (𝓕 (lineT K θ z)) ξ := by
  let H := fun v : ℂ => phase (-2*π*inner ℝ v (chart.symm (pt θ ξ z))) * liftK K v
  have hm : Measurable H := by
    apply Measurable.mul
    · exact phase_cont.measurable.comp (by fun_prop)
    · exact (measurable_const.indicator h.meas).comp chart.measurable
  have ha : Integrable (Function.uncurry (fun s => liftR (lineF K θ s))) (volume.prod volume) := by
    refine rectangle_int (r := R) (c := 1) ?_ h.pos.le (fun s => (h.Fbox θ s).intoComplex) ?_
    · exact Complex.continuous_ofReal.measurable.comp
        (meas_lineF h.meas measurable_const measurable_fst measurable_snd)
    · intro s hs u
      have hh : lineF K θ s u = 0 :=
        indicator_of_notMem (fun ht => (not_le.mpr hs) (h.radii θ s u ht).1) _
      simp [liftR,hh]
  have hi := times_phase_prod ha (p := fun s u => -2*π*(s*ξ+u*z))
    (by unfold Function.uncurry; fun_prop)
  rw [Real.fourier_eq']
  change (∫ v, H v) = _
  refine (Complex.volume_preserving_equiv_real_prod.symm.integral_comp
    chart.symm.measurableEmbedding H).symm.trans ?_
  refine (angle_rotate (f := H ∘ chart.symm) (hm.comp chart.symm.measurable) θ).trans ?_
  simp only [Function.comp_apply,H,pt_inner,pt_lift]
  refine (integral_prod _ hi).trans ?_
  rw [fourier_repr]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  dsimp only [Function.uncurry,lineT,ftR]
  rw [fourier_repr,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [← mul_assoc,← phase_add]
  ring_nf

def traceEnergy (K : Set (ℝ × ℝ)) (θ ξ : ℝ) := |ξ| * ‖ftR (len K θ) ξ‖^2

lemma trace_pos (K : Set (ℝ × ℝ)) (θ ξ : ℝ) : 0 ≤ traceEnergy K θ ξ := by
  unfold traceEnergy
  positivity

lemma Enclosed.trace_eq (h : Enclosed K R) (θ ξ : ℝ) :
    traceEnergy K θ ξ = |ξ| * energy K (ξ*cos θ,ξ*sin θ) := by
  have he : (ξ*cos θ,ξ*sin θ) = pt θ ξ 0 := by simp [pt]
  rw [he,energy,h.slice,lineT_zero]
  rfl

abbrev phaseSpace := angles.prod (volume : Measure ℝ)

lemma Enclosed.trace_meas (h : Enclosed K R) :
    Measurable (Function.uncurry (traceEnergy K)) := by
  have ht : Measurable (fun x : ℝ × ℝ => ftR (len K x.1) x.2) := by
    apply ft_param (fun x => liftR (len K x.1)) _ _ measurable_snd
    exact Complex.continuous_ofReal.measurable.comp
      (meas_len h.meas measurable_fst.fst measurable_snd)
  exact measurable_snd.abs.mul (ht.norm.pow_const 2)

lemma polar_normal (F : ℝ × ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ θ in Ioc (0:ℝ) π, ∫⁻ ξ : ℝ,
       ENNReal.ofReal |ξ| * F (ξ*cos θ, ξ*sin θ)) = ∫⁻ v, F v := by
  let G := fun v : ℝ × ℝ => F (v.2,-v.1)
  have hG : Measurable G := hF.comp (by fun_prop)
  have ht : (∫⁻ v, G v) = ∫⁻ v, F v := by
    simpa [G,cos_pi_div_two,sin_pi_div_two] using
      (rotate_preserving (-(π/2))).lintegral_comp hF
  simpa [G] using (polar_signed G hG).trans ht

lemma Enclosed.trace_total (h : Enclosed K R) (hk : IsCompact K) :
    Integrable (Function.uncurry (traceEnergy K)) phaseSpace ∧
    (∫ p, Function.uncurry (traceEnergy K) p ∂phaseSpace) = volume.real K := by
  have hh : 0 ≤ᵐ[phaseSpace] Function.uncurry (traceEnergy K) :=
    Eventually.of_forall fun p => trace_pos K p.1 p.2
  have he : 0 ≤ᵐ[volume] energy K := Eventually.of_forall (energy_pos K)
  have heq : (∫⁻ p, ENNReal.ofReal (Function.uncurry (traceEnergy K) p) ∂phaseSpace) =
      ∫⁻ v, ENNReal.ofReal (energy K v) := by
    rw [lintegral_prod _ h.trace_meas.ennreal_ofReal.aemeasurable]
    simp only [Function.uncurry,h.trace_eq,ENNReal.ofReal_mul (abs_nonneg _)]
    exact polar_normal (fun v => ENNReal.ofReal (energy K v))
      (energy_cont hk).measurable.ennreal_ofReal
  constructor
  · refine ⟨h.trace_meas.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hh).mpr ?_⟩
    rw [heq]
    exact (hasFiniteIntegral_iff_ofReal he).mp (energy_int hk).hasFiniteIntegral
  · rw [integral_eq_lintegral_of_nonneg_ae hh h.trace_meas.aestronglyMeasurable,heq,
      ← integral_eq_lintegral_of_nonneg_ae he (energy_int hk).aestronglyMeasurable,
      energy_total hk]

end Plane

section Families

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {C D : ℝ}

def MassLE (μ : Measure X) (f : X → ℝ) (c : ℝ) : Prop :=
  Integrable f μ ∧ (∫ x, f x ∂μ) ≤ c

lemma mass_transfer {φ : X → Y} (hp : MeasurePreserving φ μ ν)
    {f : Y → ℝ} (hm : Measurable f) : MassLE μ (f ∘ φ) C ↔ MassLE ν f C := by
  have he : (∫ x, f (φ x) ∂μ) = ∫ y, f y ∂ν :=
    (integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable).symm.trans
      (congrArg (fun η => ∫ y, f y ∂η) hp.map_eq)
  unfold MassLE
  rw [hp.integrable_comp hm.aestronglyMeasurable]
  simp only [Function.comp_apply,he]

lemma MassLE.add {f g : X → ℝ} (hf : MassLE μ f C) (hg : MassLE μ g D) :
    MassLE μ (fun x => f x + g x) (C+D) := by
  refine ⟨hf.1.add hg.1,?_⟩
  rw [integral_add hf.1 hg.1]
  exact add_le_add hf.2 hg.2

lemma MassLE.scale {f : X → ℝ} (hf : MassLE μ f C) {a : ℝ} (ha : 0 ≤ a) :
    MassLE μ (fun x => a * f x) (a*C) := by
  refine ⟨hf.1.const_mul a,?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hf.2 ha

lemma MassLE.integrate [SFinite μ] [SFinite ν] {f : X × Y → ℝ} (hf : MassLE (μ.prod ν) f C) :
    MassLE μ (fun x => ∫ y, f (x,y) ∂ν) C := by
  refine ⟨hf.1.integral_prod_left,?_⟩
  exact (integral_prod f hf.1).symm.le.trans hf.2

lemma mass_prod [SFinite μ] [SFinite ν] {f : X × Y → ℝ}
    (hm : Measurable f) (hp : ∀ p, 0 ≤ f p)
    {g : X → ℝ} (hg : MassLE μ g C)
    (h : ∀ᵐ x ∂μ, Integrable (fun y => f (x,y)) ν ∧ (∫ y, f (x,y) ∂ν) ≤ g x) :
    MassLE (μ.prod ν) f C := by
  have hu : (fun x => ∫ y, f (x,y) ∂ν) ≤ᵐ[μ] g := h.mono fun _ hx => hx.2
  have ha : Integrable (fun x => ∫ y, f (x,y) ∂ν) μ := by
    refine hg.1.mono' hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [hu] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun y => hp (x,y)))]
    exact hx
  have hi : Integrable f (μ.prod ν) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨h.mono fun _ hx => hx.1,?_⟩
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hp _)] using ha
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  exact (integral_mono_ae ha hg.1 hu).trans hg.2

end Families

section Budget
open Real

variable {K : Set (ℝ × ℝ)} {R b : ℝ}

abbrev splitSpace := phaseSpace.prod (volume : Measure ℝ)
abbrev assign (f : ℝ → ℝ → ℝ → ℝ) (p : (ℝ × ℝ) × ℝ) := f p.1.1 p.1.2 p.2
abbrev switch (f : ℝ → ℝ → ℝ → ℝ) (p : (ℝ × ℝ) × ℝ) := f p.1.1 p.2 p.1.2

lemma assign_iff {f : ℝ → ℝ → ℝ → ℝ} {c : ℝ} (hm : Measurable (packed f)) :
    MassLE splitSpace (assign f) c ↔ MassLE spMeasure (packed f) c :=
  mass_transfer (measurePreserving_prodAssoc angles volume volume) hm

lemma switch_iff {f : ℝ → ℝ → ℝ → ℝ} {c : ℝ} (hm : Measurable (packed f)) :
    MassLE splitSpace (switch f) c ↔ MassLE spMeasure (packed f) c :=
  mass_transfer (((MeasurePreserving.id angles).prod Measure.measurePreserving_swap).comp
    (measurePreserving_prodAssoc angles volume volume)) hm

def qLine (K : Set (ℝ × ℝ)) (b θ ξ z : ℝ) :=
  qWeight b ξ z * energy K (pt θ ξ z)
def qBase (K : Set (ℝ × ℝ)) (b θ ξ z : ℝ) :=
  qWeight b ξ z * ‖ftR (len K θ) ξ‖ ^ 2
def qAug (K : Set (ℝ × ℝ)) (b θ ξ z : ℝ) :=
  qWeight b ξ z * ‖ftR (aug K θ z) ξ‖ ^ 2

lemma qLine_meas (hk : IsCompact K) (b : ℝ) : Measurable (packed (qLine K b)) := by
  unfold packed qLine pt
  exact ((qcont b).measurable.comp measurable_snd).mul
    ((energy_cont hk).measurable.comp (by fun_prop))

lemma Enclosed.qBase_meas (h : Enclosed K R) (b : ℝ) :
    Measurable (packed (qBase K b)) := by
  have ht : Measurable (fun x : ℝ × ℝ × ℝ => ftR (len K x.1) x.2.1) := by
    apply ft_param (fun x => liftR (len K x.1)) _ _ measurable_snd.fst
    exact Complex.continuous_ofReal.measurable.comp
      (meas_len h.meas measurable_fst.fst measurable_snd)
  exact ((qcont b).measurable.comp measurable_snd).mul (ht.norm.pow_const 2)

lemma Enclosed.qAug_meas (h : Enclosed K R) (b : ℝ) :
    Measurable (packed (qAug K b)) := by
  have ht : Measurable (fun x : ℝ × ℝ × ℝ => ftR (aug K x.1 x.2.2) x.2.1) := by
    apply ft_param (fun x => liftR (aug K x.1 x.2.2)) _ _ measurable_snd.fst
    exact Complex.continuous_ofReal.measurable.comp
      (meas_aug h.meas measurable_fst.fst measurable_fst.snd.snd measurable_snd)
  exact ((qcont b).measurable.comp measurable_snd).mul (ht.norm.pow_const 2)

lemma Enclosed.base_total (h : Enclosed K R) (hk : IsCompact K) (hb : 0 < b) :
    MassLE spMeasure (packed (qBase K b)) (π/b * volume.real K) := by
  have ht := h.trace_total hk
  have hm : MassLE phaseSpace (Function.uncurry (traceEnergy K)) (volume.real K) :=
    ⟨ht.1,ht.2.le⟩
  apply (assign_iff (h.qBase_meas b)).mp
  refine mass_prod ((h.qBase_meas b).comp MeasurableEquiv.prodAssoc.measurable)
    (fun p => mul_nonneg (qpos _ _ _) (sq_nonneg _))
    (hm.scale (show 0 ≤ π/b by positivity)) ?_
  apply Eventually.of_forall
  rintro ⟨θ,ξ⟩
  change Integrable (fun z => qWeight b ξ z * ‖ftR (len K θ) ξ‖ ^ 2) ∧
    (∫ z, qWeight b ξ z * ‖ftR (len K θ) ξ‖ ^ 2) ≤ π/b*traceEnergy K θ ξ
  refine ⟨(qint hb ξ).mul_const _,?_⟩
  rw [integral_mul_const,qval hb,mul_assoc]
  exact le_rfl

def unrotate (p : (ℝ × ℝ) × ℝ) := (p.2, projX p.1 p.2, projZ p.1 p.2)

lemma rotate_back (v : ℝ × ℝ) (θ : ℝ) :
    pt θ (projX v θ) (projZ v θ) = v := by
  apply Prod.ext
  · simp only [pt,projX,projZ]
    linear_combination v.1 * Real.sin_sq_add_cos_sq θ
  · simp only [pt,projX,projZ]
    linear_combination v.2 * Real.sin_sq_add_cos_sq θ

lemma unrotate_preserving : MeasurePreserving unrotate
    ((volume : Measure (ℝ × ℝ)).prod angles) spMeasure := by
  let g := fun θ (v : ℝ × ℝ) => (projX v θ,projZ v θ)
  have hg : Measurable (Function.uncurry g) := by unfold Function.uncurry g projX projZ; fun_prop
  have he (θ : ℝ) : g θ = fun v : ℝ × ℝ =>
      (v.1 * cos (-θ) - v.2 * sin (-θ), v.1 * sin (-θ) + v.2 * cos (-θ)) := by
    funext v
    simp [g,projX,projZ,sub_eq_add_neg,add_comm]
  have hm : ∀ᵐ θ ∂angles, Measure.map (g θ) volume = (volume : Measure (ℝ × ℝ)) :=
    Eventually.of_forall fun θ => by rw [he θ]; exact (rotate_preserving (-θ)).map_eq
  exact ((MeasurePreserving.id angles).skew_product hg hm).comp Measure.measurePreserving_swap

lemma line_total (hk : IsCompact K) (hb : 0 < b) :
    MassLE spMeasure (packed (qLine K b)) (π/b * volume.real K) := by
  have ht : MassLE volume (energy K) (volume.real K) :=
    ⟨energy_int hk,(energy_total hk).le⟩
  apply (mass_transfer unrotate_preserving (qLine_meas hk b)).mp
  refine mass_prod ((qLine_meas hk b).comp unrotate_preserving.measurable)
    (fun p => mul_nonneg (qpos _ _ _) (energy_pos _ _))
    (ht.scale (show 0 ≤ π / b by positivity)) ?_
  apply Eventually.of_forall
  intro v
  simp only [Function.comp_apply,packed,qLine,unrotate,rotate_back]
  refine ⟨(show Integrable (fun θ => qWeight b (projX v θ) (projZ v θ)) angles from
    (angular_cont b v).integrableOn_Ioc).mul_const _,?_⟩
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (angular_bound hb v) (energy_pos K v)

end Budget

end ChordProof

end

/- ## Weighted differences and the one-sided reproducing kernel -/

noncomputable section
open MeasureTheory Set Filter Topology FourierTransform SchwartzMap
open scoped ENNReal NNReal Real ComplexConjugate ContDiff
namespace ChordProof

section Laplace

abbrev positiveRay := (volume : Measure ℝ).restrict (Ioi (0:ℝ))

lemma laplace_factor (a u x : ℝ) :
    Complex.exp ((-(a:ℂ) + (u:ℂ)*Complex.I)*x) =
      (Real.exp (-a*x) : ℂ) * phase (u*x) := by
  rw [add_mul,Complex.exp_add,phase,Complex.ofReal_exp]
  push_cast
  ring_nf

lemma laplace_value {a : ℝ} (ha : 0 < a) (u : ℝ) :
    (∫ x : ℝ, (Real.exp (-a*x) : ℂ) * phase (u*x) ∂positiveRay) =
    1 / ((a:ℂ) - (u:ℂ)*Complex.I) := by
  have hl : (-(a:ℂ) + (u:ℂ)*Complex.I).re < 0 := by simpa using ha
  simp_rw [← laplace_factor]
  rw [integral_exp_mul_complex_Ioi hl]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [show -(a:ℂ) + (u:ℂ)*Complex.I = -((a:ℂ) - (u:ℂ)*Complex.I) by ring,neg_div_neg_eq]

def decay (x : ℝ) := Real.exp (-x)
lemma decay_int : Integrable decay positiveRay := by
  unfold decay
  simpa only [IntegrableOn,neg_one_mul] using
    (integrableOn_exp_mul_Ioi (show (-1:ℝ) < 0 by norm_num) 0)
lemma decay_one : (∫ x, decay x ∂positiveRay) = 1 := by
  simpa [decay] using integral_exp_mul_Ioi (show (-1:ℝ) < 0 by norm_num) 0

lemma decay_cos_int (u : ℝ) : Integrable (fun x => decay x * Real.cos (u*x)) positiveRay := by
  refine decay_int.mono' (by unfold decay; fun_prop) ?_
  apply Eventually.of_forall
  intro x
  simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < decay x from Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

lemma decay_cos (u : ℝ) :
    (∫ x, decay x * Real.cos (u*x) ∂positiveRay) = 1 / (1 + u^2) := by
  have hl : (-(↑(1:ℝ):ℂ) + (u:ℂ)*Complex.I).re < 0 := by simp
  have hi := integrableOn_exp_mul_complex_Ioi hl 0
  simp_rw [laplace_factor] at hi
  have he := (take_re hi).trans (congrArg Complex.re (laplace_value zero_lt_one u))
  simp only [Complex.re_ofReal_mul,phase_real] at he
  simpa [decay,Complex.re_ofReal_mul,Complex.div_re,Complex.normSq_apply,sq] using he

lemma phase_dist (u : ℝ) :
    ‖phase u-1‖^2 = 2 - 2*Real.cos u := by
  rw [norm_sub_expand]
  simp
  ring

lemma phase_dist_bound (u : ℝ) : ‖phase u-1‖^2 ≤ 4 := by
  rw [phase_dist]
  linarith [Real.neg_one_le_cos u]

lemma phase_mass (u : ℝ) :
    (∫ x, decay x * ‖phase (u*x)-1‖^2 ∂positiveRay) = 2*u^2/(1+u^2) := by
  have hh (x : ℝ) :
      decay x * ‖phase (u*x)-1‖^2 = 2 * decay x - 2*(decay x*Real.cos (u*x)) := by
    rw [phase_dist]; ring
  simp_rw [hh]
  rw [integral_sub (decay_int.const_mul _) ((decay_cos_int u).const_mul _),
    integral_const_mul, integral_const_mul,decay_one,decay_cos]
  field_simp
  ring

end Laplace

section Jumps

def jump (f : ℝ → ℂ) (τ : ℝ) := ∫ s, ‖f (s+τ) - f s‖^2
def spectrum (f : ℝ → ℂ) (h x ξ : ℝ) :=
  decay x * ‖phase ((h*ξ)*x)-1‖^2 * ‖(𝓕 f) ξ‖^2

variable {f : ℝ → ℂ} {b z : ℝ}

lemma jump_int (h₂ : MemLp f 2) (τ : ℝ) :
    Integrable (fun s => ‖f (s+τ) - f s‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm ((mem_shift h₂ τ).sub h₂).aestronglyMeasurable).mp
    ((mem_shift h₂ τ).sub h₂)

lemma jump_eq (h₁ : Integrable f) (h₂ : MemLp f 2) (h x : ℝ) :
    decay x * jump f (h*x/(2*π)) = ∫ ξ, spectrum f h x ξ := by
  let τ := h*x/(2*π)
  have he : (∫ s, ‖f (s+τ)-f s‖^2) = ∫ ξ, ‖(𝓕 (fun s => f (s+τ)-f s)) ξ‖^2 :=
    (plancherel_sq (u := fun s => f (s+τ)-f s)
      ((for_shift h₁ τ).sub h₁) ((mem_shift h₂ τ).sub h₂)).symm
  unfold jump
  change decay x * (∫ s, ‖f (s+τ)-f s‖^2) = _
  rw [he,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only [spectrum]
  rw [fourier_sub (for_shift h₁ τ) h₁,fourier_shift,
    show 2 * π * τ * ξ = h*ξ*x by unfold τ; field_simp,
    ← sub_one_mul, norm_mul,mul_pow,mul_assoc (decay x)]

lemma spectrum_int (h₁ : Integrable f) (h₂ : MemLp f 2) (h : ℝ) :
    Integrable (Function.uncurry (spectrum f h)) (positiveRay.prod volume) := by
  have hm : Measurable (Function.uncurry (spectrum f h)) := by
    unfold Function.uncurry spectrum decay
    have hf := (continuity_ft h₁).measurable
    have hp := phase_cont.measurable
    fun_prop
  refine ((decay_int.mul_const 4).mul_prod (ft_sq_integrable h₁ h₂)).mono'
    hm.aestronglyMeasurable ?_
  refine Eventually.of_forall fun ⟨x,ξ⟩ => ?_
  change ‖decay x * ‖phase (h*ξ*x)-1‖^2 * ‖(𝓕 f) ξ‖^2‖ ≤
       decay x * 4 * ‖(𝓕 f) ξ‖^2
  have hx : 0 < decay x := Real.exp_pos _
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (phase_dist_bound _) hx.le) (sq_nonneg _)

lemma qft_int (h₁ : Integrable f) (h₂ : MemLp f 2) (hb : 0 < b) (hz : z ≠ 0) :
    Integrable (fun ξ => qWeight b ξ z * ‖(𝓕 f) ξ‖^2) := by
  have hm := (qcont b).measurable.comp (measurable_id.prodMk (measurable_const (a := z)))
  refine ((ft_sq_integrable h₁ h₂).const_mul (1/(b*z)^2)).mono'
    (hm.mul ((continuity_ft h₁).measurable.norm.pow_const 2)).aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro ξ
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (qpos _ _ _) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (qbound hb hz ξ) (sq_nonneg _)

lemma jump_weighted (h₁ : Integrable f) (h₂ : MemLp f 2) (b z : ℝ) :
    (∫ x, decay x * jump f (b*z*x/(2*π)) ∂positiveRay) =
      2*(b*z)^2 * ∫ ξ, qWeight b ξ z * ‖(𝓕 f) ξ‖^2 := by
  simp_rw [jump_eq h₁ h₂]
  rw [integral_integral_swap (spectrum_int h₁ h₂ _),← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only [spectrum,qWeight]
  rw [integral_mul_const,phase_mass]
  ring_nf

lemma jump_decay_int (h₁ : Integrable f) (h₂ : MemLp f 2) (h : ℝ) :
    Integrable (fun x => decay x * jump f (h*x/(2*π))) positiveRay := by
  simp_rw [jump_eq h₁ h₂]
  exact (spectrum_int h₁ h₂ h).integral_prod_left

end Jumps

section AppliedJumps

variable {K : Set (ℝ × ℝ)} {R b z : ℝ}

lemma Enclosed.jump_le (h : Enclosed K R) (θ z τ : ℝ) :
    jump (liftR (aug K θ z)) τ ≤
      4 * jump (lineT K θ z) τ + jump (liftR (len K θ)) τ := by
  unfold jump
  rw [← integral_const_mul,← integral_add
    ((jump_int (h.lineTbox θ z).l2 τ).const_mul _) (jump_int (h.wbox θ).intoComplex.l2 τ)]
  apply integral_mono (jump_int (h.augbox θ z).intoComplex.l2 τ)
    (((jump_int (h.lineTbox θ z).l2 τ).const_mul _).add (jump_int (h.wbox θ).intoComplex.l2 τ))
  intro s
  simp only [liftR,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact perspective_diff (lineT_bound K θ z (s+τ)) (lineT_bound K θ z s)

lemma Enclosed.jump_apply (h : Enclosed K R) (θ : ℝ) (hb : 0 < b) (hz : z ≠ 0) :
    (∫ ξ, qAug K b θ ξ z) ≤
      4 * (∫ ξ, qLine K b θ ξ z) + ∫ ξ, qBase K b θ ξ z := by
  have hi := (h.augbox θ z).intoComplex
  have hx := h.lineTbox θ z
  have hw := (h.wbox θ).intoComplex
  have hj := jump_decay_int hi.int hi.l2 (b*z)
  have hl := jump_decay_int hx.int hx.l2 (b*z)
  have hm := jump_decay_int hw.int hw.l2 (b*z)
  have hh := integral_mono hj ((hl.const_mul 4).add hm)
    (show (fun x => decay x * jump (liftR (aug K θ z)) (b*z*x/(2*π))) ≤
            (fun x => 4 * (decay x * jump (lineT K θ z) (b*z*x/(2*π))) +
              decay x * jump (liftR (len K θ)) (b*z*x/(2*π))) by
      intro x
      dsimp only
      have hx' : 0 < decay x := Real.exp_pos _
      linarith only [mul_le_mul_of_nonneg_left (h.jump_le θ z (b*z*x/(2*π))) hx'.le])
  simp only [Pi.add_apply] at hh
  rw [integral_add (hl.const_mul _) hm,integral_const_mul,
    jump_weighted hi.int hi.l2, jump_weighted hx.int hx.l2, jump_weighted hw.int hw.l2] at hh
  unfold qAug qBase qLine energy ftR
  simp_rw [h.slice]
  apply le_of_mul_le_mul_left _ (show 0 < 2*(b*z)^2 by positivity)
  linarith only [hh]

lemma ae_frequency_ne : ∀ᵐ p ∂phaseSpace, p.2 ≠ 0 :=
  Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume (0:ℝ))

lemma Enclosed.aug_integral (h : Enclosed K R) (hb : 0 < b) :
    ∀ᵐ p ∂phaseSpace, Integrable (fun ξ => switch (qAug K b) (p,ξ)) ∧
      (∫ ξ, switch (qAug K b) (p,ξ)) ≤
        4 * (∫ ξ, switch (qLine K b) (p,ξ)) + ∫ ξ, switch (qBase K b) (p,ξ) := by
  simp only [switch]
  apply ae_frequency_ne.mono
  intro p hp
  constructor
  · unfold qAug ftR
    exact qft_int (f := liftR (aug K p.1 p.2)) (z := p.2)
      (h.augbox p.1 p.2).intoComplex.int (h.augbox p.1 p.2).intoComplex.l2 hb hp
  · exact h.jump_apply p.1 hb hp

lemma switch_meas {f : ℝ → ℝ → ℝ → ℝ} (h : Measurable (packed f)) :
    Measurable (switch f) :=
  h.comp (show Measurable (fun x : (ℝ × ℝ) × ℝ => (x.1.1,x.2,x.1.2)) by fun_prop)

lemma Enclosed.aug_total (h : Enclosed K R) (hk : IsCompact K) (hb : 0 < b) :
    MassLE spMeasure (packed (qAug K b)) (5 * (π/b * volume.real K)) := by
  have hl := (switch_iff (qLine_meas hk b)).mpr (line_total hk hb)
  have hw := (switch_iff (h.qBase_meas b)).mpr (h.base_total hk hb)
  have hu := (MassLE.integrate (μ := phaseSpace) (ν := volume) hl).scale
    (show (0:ℝ) ≤ 4 by norm_num)
  have ht := hu.add (MassLE.integrate (μ := phaseSpace) (ν := volume) hw)
  rw [show 5 * (π/b * volume.real K) =
    4 * (π/b * volume.real K) + π/b * volume.real K by ring]
  apply (switch_iff (h.qAug_meas b)).mp
  refine mass_prod (μ := phaseSpace) (ν := volume) (f := switch (qAug K b))
    (switch_meas (h.qAug_meas b)) ?_ ht (h.aug_integral hb)
  intro p
  exact mul_nonneg (qpos b p.2 p.1.2) (sq_nonneg _)

end AppliedJumps

section TestFunction

structure Test (φ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 φ
  origin : φ 0 = 0
  symm : ∀ x, φ (-x) = φ x
  int : Integrable (fun x => φ x ^ 2)
  int' : Integrable (fun x => deriv φ x ^ 2)

variable {φ : ℝ → ℝ} {r t : ℝ}

def energy2 (φ : ℝ → ℝ) (t : ℝ) :=
  (∫ x, φ x ^ 2) + t^2 * ∫ x, deriv φ x ^ 2
def tilted (φ : ℝ → ℝ) (t x : ℝ) := φ x - t * deriv φ x
def dilate (φ : ℝ → ℝ) (r x : ℝ) := r * φ (x/r)
def against (φ : ℝ → ℝ) (r t : ℝ) := dilate (tilted φ t) r

lemma energy2_pos (φ : ℝ → ℝ) (t : ℝ) : 0 ≤ energy2 φ t :=
  add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))

lemma Test.odd (h : Test φ) (x : ℝ) : deriv φ (-x) = -deriv φ x := by
  have he : (fun u => φ (-u)) = φ := funext h.symm
  have hd := deriv_comp_neg φ x
  rw [he] at hd
  exact neg_eq_iff_eq_neg.mp hd.symm

lemma Test.l2 (h : Test φ) : MemLp φ 2 :=
  (memLp_two_iff_integrable_sq h.smooth.continuous.aestronglyMeasurable).mpr h.int

lemma Test.l2' (h : Test φ) : MemLp (deriv φ) 2 :=
  (memLp_two_iff_integrable_sq (h.smooth.continuous_deriv le_rfl).aestronglyMeasurable).mpr h.int'

lemma Test.tilt_l2 (h : Test φ) (t : ℝ) : MemLp (tilted φ t) 2 :=
  h.l2.sub (h.l2'.const_mul t)

lemma Test.tilt_cont (h : Test φ) (t : ℝ) : Continuous (tilted φ t) :=
  h.smooth.continuous.sub (continuous_const.mul (h.smooth.continuous_deriv le_rfl))

lemma Test.tilt_energy (h : Test φ) (t : ℝ) :
    (∫ x, tilted φ t x ^ 2) = energy2 φ t := by
  have isq := (h.tilt_l2 t).integrable_sq
  have ineg : Integrable (fun x => tilted φ t (-x) ^2) :=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable isq
  have he (x : ℝ) : tilted φ t x ^ 2 + tilted φ t (-x) ^ 2 =
      2*(φ x ^ 2 + t^2 * deriv φ x ^ 2) := by
    simp only [tilted,h.symm,h.odd]
    ring
  have hv := integral_add isq ineg
  have hn : (∫ x, tilted φ t (-x) ^ 2) = ∫ x, tilted φ t x ^ 2 :=
    integral_neg_eq_self (fun x => tilted φ t x ^ 2) volume
  simp_rw [he] at hv
  rw [integral_const_mul,integral_add h.int (h.int'.const_mul _),integral_const_mul,hn] at hv
  unfold energy2
  linarith only [hv]

lemma dilate_l2 (h : MemLp φ 2) (hc : Continuous φ) (hr : 0 < r) :
    MemLp (dilate φ r) 2 := by
  refine (memLp_two_iff_integrable_sq
    (show Continuous (dilate φ r) by unfold dilate; fun_prop).aestronglyMeasurable).mpr ?_
  simp only [dilate,mul_pow]
  exact ((integrable_comp_div_iff _ hr.ne').mpr h.integrable_sq).const_mul (r^2)

lemma Test.against_l2 (h : Test φ) (hr : 0 < r) (t : ℝ) :
    MemLp (against φ r t) 2 :=
  dilate_l2 (h.tilt_l2 t) (h.tilt_cont t) hr

lemma Test.against_energy (h : Test φ) (hr : 0 < r) (t : ℝ) :
    (∫ x, against φ r t x ^2) = r^3 * energy2 φ t := by
  simp only [against,dilate,mul_pow,integral_const_mul]
  rw [Measure.integral_comp_div (fun x => tilted φ t x ^2),smul_eq_mul,
    abs_of_pos hr,h.tilt_energy]
  ring

lemma Test.dilate_deriv (h : Test φ) (hr : 0 < r) (x : ℝ) :
    HasDerivAt (dilate φ r) (deriv φ (x/r)) x := by
  have hc := (h.smooth.differentiable (by norm_num) (x/r)).hasDerivAt
  have hd := (hc.comp x ((hasDerivAt_id' x).div_const r)).const_mul r
  convert hd using 1
  all_goals try rfl
  field_simp

end TestFunction

section HalfKernel

variable {a : ℝ}

/-- One-sided exponential probability density of rate a. -/
def kernel (a : ℝ) := (Ioi (0:ℝ)).indicator (fun x => a * Real.exp (-a*x))

lemma kernel_meas (a : ℝ) : Measurable (kernel a) :=
  (show Continuous (fun x => a * Real.exp (-a*x)) by fun_prop).measurable.indicator measurableSet_Ioi

lemma kernel_int (ha : 0 < a) : Integrable (kernel a) :=
  (integrable_indicator_iff measurableSet_Ioi).mpr
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).const_mul a)

lemma kernel_bound (ha : 0 < a) (x : ℝ) : ‖kernel a x‖ ≤ a := by
  unfold kernel
  by_cases h : 0 < x
  · rw [indicator_of_mem (mem_Ioi.mpr h),Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right ha.le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) h.le))
  · rw [indicator_of_notMem (by exact h : x ∉ Ioi 0),norm_zero]
    exact ha.le

lemma kernel_l2 (ha : 0 < a) : MemLp (kernel a) 2 := by
  refine (memLp_two_iff_integrable_sq_norm (kernel_meas a).aestronglyMeasurable).mpr ?_
  refine ((kernel_int ha).norm.const_mul a).mono'
    ((kernel_meas a).norm.pow_const 2).aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq]
  exact mul_le_mul_of_nonneg_right (kernel_bound ha x) (norm_nonneg _)

lemma kernel_ft (ha : 0 < a) (z : ℝ) :
    ftR (kernel a) z = (a:ℂ) * (1/((a:ℂ) - (↑(-2*π*z):ℂ)*Complex.I)) := by
  rw [ftR,fourier_repr,← laplace_value ha,← integral_const_mul,← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ Ioi (0:ℝ)
  · rw [indicator_of_mem hx]
    simp only [liftR,kernel,indicator_of_mem hx,Complex.ofReal_mul]
    ring_nf
  · simp [liftR,kernel,indicator_of_notMem hx]

lemma kernel_ft_sq (ha : 0 < a) (z : ℝ) :
    ‖ftR (kernel a) z‖ ^ 2 = 1/(1+(2*π*z/a)^2) := by
  rw [kernel_ft ha,mul_one_div,norm_div,div_pow,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,← Complex.normSq_eq_norm_sq]
  have hd : Complex.normSq ((a:ℂ) - (↑(-2*π*z):ℂ)*Complex.I) = a^2+(2*π*z)^2 := by
    simp only [Complex.normSq_apply, Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im,Complex.I_re,Complex.I_im]
    ring
  rw [hd]
  field_simp

end HalfKernel

section Reproduce

variable {a r t : ℝ} {φ : ℝ → ℝ}

lemma tail_l2 (ha : 0 < a) (d : ℝ) :
    MemLp (fun x => Real.exp (-a*(x-d))) 2 (volume.restrict (Ioi d)) := by
  refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
  have he (x : ℝ) : Real.exp (-a*(x-d)) ^2 = Real.exp (2*a*d) * Real.exp (-(2*a)*x) := by
    rw [sq,← Real.exp_add,← Real.exp_add]
    ring_nf
  simp_rw [he]
  exact (integrableOn_exp_mul_Ioi (a := -(2*a)) (by linarith) d).const_mul _

lemma Test.by_parts (h : Test φ) (hr : 0 < r) (ha : 0 < a) (hu : a*(r*t)=1) (d : ℝ) :
    (∫ x in Ioi d, (a*Real.exp (-a*(x-d))) * against φ r t x) = dilate φ r d := by
  let F := fun x => Real.exp (-a*(x-d)) * dilate φ r x
  let G := fun x => (a * Real.exp (-a*(x-d))) * against φ r t x
  have hd (x : ℝ) : HasDerivAt F (-G x) x := by
    have he := (((hasDerivAt_id' x).sub_const d).const_mul (-a)).exp
    convert he.mul (h.dilate_deriv hr x) using 1
    all_goals try rfl
    simp only [G,against,dilate,tilted]
    linear_combination Real.exp (-a*(x-d))*deriv φ (x/r) * hu
  have hi : IntegrableOn F (Ioi d) :=
    (tail_l2 ha d).integrable_mul ((dilate_l2 h.l2 h.smooth.continuous hr).restrict _)
  have hg : IntegrableOn G (Ioi d) :=
    ((tail_l2 ha d).const_mul a).integrable_mul ((h.against_l2 hr t).restrict _)
  have hv : Tendsto F atTop (𝓝 0) := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (f' := fun x => -G x) (fun x _ => hd x) hg.neg hi
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto' (f' := fun x => -G x)
    (fun x _ => hd x) hg.neg hv
  rw [integral_neg,zero_sub,neg_inj] at hh
  change (∫ x in Ioi d, G x) = _
  rw [hh]
  simp [F]

lemma Test.reproduce (h : Test φ) (hr : 0 < r) (ha : 0 < a) (hu : a*(r*t)=1) (d : ℝ) :
    (∫ x, kernel a (x + -d) * against φ r t x) = dilate φ r d := by
  refine Eq.trans ?_ (h.by_parts hr ha hu d)
  rw [← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hd : d < x
  · simp only [kernel,← sub_eq_add_neg,indicator_of_mem (mem_Ioi.mpr (sub_pos.mpr hd)),
      indicator_of_mem (mem_Ioi.mpr hd)]
  · have hn : x-d ∉ Ioi 0 := by simpa using hd
    simp only [kernel,← sub_eq_add_neg,indicator_of_notMem hn,
      indicator_of_notMem (by exact hd : x ∉ Ioi d),zero_mul]

end Reproduce

end ChordProof

end

/- ## Dual estimates and integration over the normal frequencies -/

noncomputable section
open MeasureTheory Set Filter Topology FourierTransform SchwartzMap
open scoped ENNReal NNReal Real ComplexConjugate ContDiff
namespace ChordProof

section ExponentialAverages

variable {a : ℝ} {A : ℝ → ℂ}

def pulse (a : ℝ) := liftR (kernel a)
def meanOf (A : ℝ → ℂ) (a x : ℝ) := ∫ d, A d * pulse a (x + -d)
def meanPlus (A : ℝ → ℂ) (c : ℂ) (a x : ℝ) := meanOf A a x + c * pulse a x

lemma pulse_int (ha : 0 < a) : Integrable (pulse a) := lift_int (kernel_int ha)
lemma pulse_l2 (ha : 0 < a) : MemLp (pulse a) 2 := lift_L2 (kernel_l2 ha)
lemma pulse_meas (a : ℝ) : Measurable (pulse a) :=
  Complex.continuous_ofReal.measurable.comp (kernel_meas a)

lemma mean_int (hA : Integrable A) (mA : Measurable A) (ha : 0 < a) :
    Integrable (meanOf A a) :=
  (shifted_prod_int hA (pulse_int ha) mA (pulse_meas a) measurable_neg).integral_prod_right

lemma mean_bound (hA : Integrable A) (ha : 0 < a) (x : ℝ) :
    ‖meanOf A a x‖ ≤ (∫ d, ‖A d‖) * a := by
  unfold meanOf
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_mul_const]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (hA.norm.mul_const a) ?_
  apply Eventually.of_forall
  intro d
  dsimp only
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    (show ‖pulse a (x + -d)‖ ≤ a by simpa [pulse,liftR] using kernel_bound ha (x + -d))
    (norm_nonneg _)

lemma mean_l2 (hA : Integrable A) (mA : Measurable A) (ha : 0 < a) :
    MemLp (meanOf A a) 2 := by
  have hi := mean_int hA mA ha
  refine (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr ?_
  refine (hi.norm.const_mul ((∫ d, ‖A d‖) * a)).mono'
    (hi.norm.aestronglyMeasurable.pow 2) ?_
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq]
  exact mul_le_mul_of_nonneg_right (mean_bound hA ha x) (norm_nonneg _)

lemma plus_int (hA : Integrable A) (mA : Measurable A) (ha : 0 < a) (c : ℂ) :
    Integrable (meanPlus A c a) :=
  (mean_int hA mA ha).add ((pulse_int ha).const_mul c)

lemma plus_l2 (hA : Integrable A) (mA : Measurable A) (ha : 0 < a) (c : ℂ) :
    MemLp (meanPlus A c a) 2 :=
  (mean_l2 hA mA ha).add ((pulse_l2 ha).const_mul c)

lemma plus_ft (hA : Integrable A) (mA : Measurable A) (ha : 0 < a) (c : ℂ) (z : ℝ) :
    (𝓕 (meanPlus A c a)) z = ((𝓕 A) z + c) * ftR (kernel a) z := by
  have he : (𝓕 (meanOf A a)) z = (𝓕 A) z * ftR (kernel a) z := by
    unfold meanOf
    rw [fourier_shifted_prod hA (pulse_int ha) mA (pulse_meas a) measurable_neg, fourier_repr A]
    simp only [mul_neg,neg_mul]
    rfl
  rw [add_mul,← he, fourier_repr (meanPlus A c a)]
  simp only [meanPlus,mul_add]
  rw [integral_add (bounded_phase (mean_int hA mA ha) (by fun_prop))
    (bounded_phase ((pulse_int ha).const_mul c) (by fun_prop)),← fourier_repr]
  congr 1
  change _ = c * (𝓕 (pulse a)) z
  rw [fourier_repr,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  ring

end ExponentialAverages

section Pairing

variable {a r t : ℝ} {A G : ℝ → ℂ} {φ : ℝ → ℝ}

lemma int_square {f : ℝ → ℂ} (hf : MemLp f 2) : Integrable (fun x => ‖f x‖^2) :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

lemma mixed_int (hA : Integrable A) (mA : Measurable A)
    (ha : 0 < a) (hG : MemLp G 2) (mG : Measurable G) :
    Integrable (Function.uncurry (fun d x => A d * pulse a (x + -d) * G x))
      (volume.prod volume) := by
  have hm : Measurable (Function.uncurry (fun d x => A d * pulse a (x + -d) * G x)) :=
    ((mA.comp measurable_fst).mul ((pulse_meas a).comp
      (measurable_snd.add measurable_fst.neg))).mul (mG.comp measurable_snd)
  have hi (d : ℝ) := ((mem_shift (pulse_l2 ha) (-d)).const_mul (A d)).integrable_mul hG
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨Eventually.of_forall hi,?_⟩
  let C := (∫ x, ‖pulse a x‖^2) + (∫ x, ‖G x‖^2)
  refine (hA.norm.mul_const C).mono' hm.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro d
  change ‖∫ x, ‖A d * pulse a (x + -d) * G x‖‖ ≤ ‖A d‖ * C
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have he : C = (∫ x, ‖pulse a (x + -d)‖^2 + ‖G x‖^2) := by
    unfold C
    rw [integral_add (int_square (mem_shift (pulse_l2 ha) _)) (int_square hG),
      integral_add_right_eq_self (fun x => ‖pulse a x‖^2)]
  rw [he,← integral_const_mul]
  apply integral_mono (hi d).norm
    (((int_square (mem_shift (pulse_l2 ha) _)).add (int_square hG)).const_mul _)
  intro x
  simp only [Pi.mul_apply,norm_mul,mul_assoc,Pi.add_apply]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖pulse a (x + -d)‖ - ‖G x‖)])
    (norm_nonneg (A d))

lemma Test.exponential_pair (h : Test φ) (hr : 0 < r) (ha : 0 < a) (hu : a*(r*t)=1)
    (hA : Integrable A) (mA : Measurable A) (c : ℂ) :
    (∫ x, meanPlus A c a x * liftR (against φ r t) x) =
      ∫ d, A d * (dilate φ r d : ℂ) := by
  let G := liftR (against φ r t)
  have hG : MemLp G 2 := lift_L2 (h.against_l2 hr t)
  have mG : Measurable G := by
    apply Complex.continuous_ofReal.measurable.comp
    unfold against dilate
    have hc := h.tilt_cont t
    fun_prop
  have he (d : ℝ) : (∫ x, pulse a (x + -d) * G x) = (dilate φ r d : ℂ) := by
    simp only [pulse,G,liftR,← Complex.ofReal_mul,integral_complex_ofReal,h.reproduce hr ha hu]
  have hz : (∫ x, pulse a x * G x) = 0 := by
    simpa [dilate,h.origin] using he 0
  change (∫ x, meanPlus A c a x * G x) = _
  simp only [meanPlus,add_mul]
  rw [integral_add (f := fun x => meanOf A a x * G x)
    (g := fun x => c * pulse a x * G x) ((mean_l2 hA mA ha).integrable_mul hG)
    (((pulse_l2 ha).const_mul c).integrable_mul hG)]
  have h0 : (∫ x, c * pulse a x * G x) = 0 := by
    simp_rw [mul_assoc,integral_const_mul,hz,mul_zero]
  rw [h0,add_zero]
  simp only [meanOf,← integral_mul_const]
  rw [← integral_integral_swap (mixed_int hA mA ha hG mG)]
  simp_rw [mul_assoc,integral_const_mul,he]

end Pairing

section DualBounds

variable {a r t ξ : ℝ} {A B : ℝ → ℂ} {φ g : ℝ → ℝ}

lemma young_scalar {ξ : ℝ} (hx : ξ ≠ 0) (ε C u v : ℝ) :
    2*ε*(u*v*C) ≤ ξ^2*u^2 + ε^2*C^2/ξ^2 * v^2 := by
  rw [div_mul_eq_mul_div,← sub_le_iff_le_add', le_div_iff₀ (sq_pos_of_ne_zero hx)]
  nlinarith only [sq_nonneg (ξ^2*u - ε*C*v)]

lemma young_integral (hB : MemLp B 2) (hg : MemLp g 2) (hx : ξ ≠ 0)
    (c : ℂ) {ε : ℝ} (hε : 0 ≤ ε) :
    2*ε * |((∫ x, B x * liftR g x) * conj c).re| ≤
    ξ^2 * (∫ x, ‖B x‖^2) + (ε^2*‖c‖^2/ξ^2) * ∫ x, g x ^ 2 := by
  have hj := Complex.abs_re_le_norm ((∫ x, B x * liftR g x) * conj c)
  rw [norm_mul,RCLike.norm_conj] at hj
  have hm := mul_le_mul_of_nonneg_right
    (norm_integral_le_integral_norm (μ := volume) (fun x => B x * liftR g x)) (norm_nonneg c)
  refine (mul_le_mul_of_nonneg_left (hj.trans hm) (by positivity : 0 ≤ 2*ε)).trans ?_
  rw [← integral_mul_const,← integral_const_mul,← integral_const_mul,
    ← integral_const_mul,← integral_add ((int_square hB).const_mul _) (hg.integrable_sq.const_mul _)]
  have hi := hB.integrable_mul (lift_L2 hg)
  apply integral_mono ((hi.norm.mul_const _).const_mul _)
    (((int_square hB).const_mul _).add (hg.integrable_sq.const_mul _))
  intro x
  simp only [Pi.mul_apply,norm_mul,liftR,Complex.norm_real,Real.norm_eq_abs,Pi.add_apply]
  simpa only [sq_abs] using young_scalar hx ε ‖c‖ ‖B x‖ |g x|

lemma Test.mean_bound (h : Test φ) (hr : 0 < r) (ha : 0 < a) (hu : a*(r*t)=1)
    (hA : Integrable A) (mA : Measurable A) (c : ℂ) (hx : ξ ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    2*ε * |((∫ d, A d * (dilate φ r d : ℂ)) * conj c).re| ≤
    ξ^2 * (∫ z, ‖(𝓕 (meanPlus A c a)) z‖^2) +
      (ε^2*‖c‖^2/ξ^2) * (r^3 * energy2 φ t) := by
  rw [← h.exponential_pair hr ha hu hA mA c,
    plancherel_sq (plus_int hA mA ha c) (plus_l2 hA mA ha c),← h.against_energy hr t]
  exact young_integral (plus_l2 hA mA ha c) (h.against_l2 hr t) hx c hε

end DualBounds

section PhasePoint

variable {K : Set (ℝ × ℝ)} {R ξ t : ℝ} {φ : ℝ → ℝ}

def rate (ξ t : ℝ) := (rho ξ*t)⁻¹
def width (t : ℝ) := 2*π*(4*π)*t
def jAt (K : Set (ℝ × ℝ)) (φ : ℝ → ℝ) (θ ξ : ℝ) := ∫ d, summand K φ θ d ξ
def cost (K : Set (ℝ × ℝ)) (b θ ξ : ℝ) := ∫ z, qAug K b θ ξ z

lemma rate_pos (hx : ξ ≠ 0) (ht : 0 < t) : 0 < rate ξ t := by
  unfold rate rho
  positivity

lemma width_pos (ht : 0 < t) : 0 < width t := by
  unfold width
  positivity

lemma match_weight (hx : ξ ≠ 0) (ht : 0 < t) (z : ℝ) :
    ξ^2 * ‖ftR (kernel (rate ξ t)) z‖^2 = qWeight (width t) ξ z := by
  rw [kernel_ft_sq (rate_pos hx ht),mul_one_div]
  unfold qWeight width rate rho
  rw [div_inv_eq_mul]
  simp only [mul_pow,sq_abs]
  ring_nf

lemma scale_weight (hx : ξ ≠ 0) (ε C U : ℝ) :
    (ε^2*C^2/ξ^2) * (rho ξ^3 * U) = ε^2 * ((4*π)^3 * U * (|ξ| * C^2)) := by
  unfold rho
  rw [mul_pow (4*π),show |ξ|^3 = ξ^2*|ξ| by rw [← sq_abs ξ];ring]
  field_simp

lemma Enclosed.cost_formula (h : Enclosed K R) (θ : ℝ) (hx : ξ ≠ 0) (ht : 0 < t) :
    ξ^2 * (∫ z, ‖(𝓕 (meanPlus (pairT K θ ξ) (ftR (len K θ) ξ) (rate ξ t))) z‖^2) =
      cost K (width t) θ ξ := by
  have hp := h.pairTbox θ ξ
  unfold cost
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only [qAug]
  rw [plus_ft hp.int hp.meas (rate_pos hx ht),← h.aug_transform,norm_mul,mul_pow,
    ← match_weight hx ht]
  ring

lemma Enclosed.jAt_formula (h : Enclosed K R) (θ : ℝ) (hx : ξ ≠ 0) (hf : Test φ) :
    jAt K φ θ ξ =
      ((∫ d, pairT K θ ξ d * (dilate φ (rho ξ) d : ℂ)) * conj (ftR (len K θ) ξ)).re := by
  have hr : 0 < rho ξ := by unfold rho; positivity
  have hi := (h.pairTbox θ ξ).l2.integrable_mul
    (lift_L2 (dilate_l2 hf.l2 hf.smooth.continuous hr))
  have hc : Integrable (fun d => pairT K θ ξ d * (dilate φ (rho ξ) d : ℂ) *
      conj (ftR (len K θ) ξ)) := hi.mul_const _
  rw [← integral_mul_const,← take_re hc]
  refine integral_congr_ae (Eventually.of_forall fun d => ?_)
  dsimp only [summand,wave,coeff,prodFT,dilate,pairT]
  conv_rhs => rw [mul_comm (ftR (ac K θ d) ξ),mul_assoc,Complex.re_ofReal_mul]

lemma Enclosed.point (h : Enclosed K R) (hf : Test φ) (ht : 0 < t)
    {ε : ℝ} (hε : 0 ≤ ε) (θ : ℝ) (hx : ξ ≠ 0) :
    2*ε*|jAt K φ θ ξ| ≤ cost K (width t) θ ξ +
      ε^2 * ((4*π)^3 * energy2 φ t * traceEnergy K θ ξ) := by
  have hr : 0 < rho ξ := by unfold rho; positivity
  have hu : rate ξ t * (rho ξ*t) = 1 := inv_mul_cancel₀ (by positivity)
  have ha := h.pairTbox θ ξ
  have hj := hf.mean_bound hr (rate_pos hx ht) hu ha.int ha.meas (ftR (len K θ) ξ) hx hε
  rw [h.cost_formula θ hx ht,scale_weight hx,← h.jAt_formula θ hx hf] at hj
  exact hj

end PhasePoint

section Quadratic

lemma optimize {u Y X : ℝ} (hY : 0 ≤ Y) (hX : 0 ≤ X)
    (h : ∀ ε : ℝ, 0 ≤ ε → 2*ε*|u| ≤ Y + ε^2*X) :
    u^2 ≤ Y*X := by
  rcases hX.eq_or_lt with hx|hx
  · subst X
    by_cases hu : u = 0
    · simp [hu]
    have he := h ((Y+1)/(2*|u|)) (by positivity)
    rw [mul_zero,add_zero,show 2*((Y+1)/(2*|u|))*|u| = Y+1 by field_simp] at he
    linarith
  have he := h (|u|/X) (by positivity)
  have he' := mul_le_mul_of_nonneg_right he hx.le
  rw [← sq_abs u]
  rw [show 2*(|u|/X)*|u| *X = 2*|u|^2 by field_simp,
      show (Y + (|u|/X)^2*X)*X = Y*X+|u|^2 by field_simp] at he'
  linarith

lemma combine_bounds {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g h : X → ℝ} {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hf : Measurable f) (hg : MassLE μ g A) (hh : MassLE μ h B)
    (hu : ∀ ε : ℝ, 0 ≤ ε → ∀ᵐ p ∂μ, 2*ε*|f p| ≤ g p + ε^2*h p) :
    Integrable f μ ∧ (∫ p, f p ∂μ)^2 ≤ A*B := by
  have hi : Integrable f μ := by
    refine (hg.1.add hh.1).mono' hf.aestronglyMeasurable ?_
    filter_upwards [hu 1 zero_le_one] with x hx
    simp only [Real.norm_eq_abs,Pi.add_apply]
    linarith [abs_nonneg (f x)]
  refine ⟨hi,optimize ha hb ?_⟩
  intro ε hε
  have hi' : Integrable (fun p => 2*ε*|f p|) μ := hi.abs.const_mul _
  have hz := hg.add (hh.scale (sq_nonneg ε))
  have he := (integral_mono_ae hi' hz.1 (hu ε hε)).trans hz.2
  rw [integral_const_mul] at he
  exact (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) (by positivity)).trans he

end Quadratic

section FinalEstimate

variable {K : Set (ℝ × ℝ)} {R t : ℝ} {φ : ℝ → ℝ}

lemma Enclosed.jAt_meas (h : Enclosed K R) (hf : Test φ) :
    Measurable (Function.uncurry (jAt K φ)) := by
  unfold jAt
  apply int_param (fun p : ℝ × ℝ => fun d => summand K φ p.1 d p.2)
  exact (wave_meas h.meas hf.smooth.continuous).comp
    (show Measurable (fun p : (ℝ × ℝ) × ℝ => (p.1.1,p.2,p.1.2)) by fun_prop)

lemma Enclosed.cost_total (h : Enclosed K R) (hk : IsCompact K) (ht : 0 < t) :
    MassLE phaseSpace (Function.uncurry (cost K (width t))) (5*(π/width t * volume.real K)) :=
  MassLE.integrate (μ := phaseSpace) (ν := volume)
    ((assign_iff (h.qAug_meas _)).mpr (h.aug_total hk (width_pos ht)))

lemma Enclosed.weighted (h : Enclosed K R) (hk : IsCompact K) (hf : Test φ) (ht : 0 < t) :
    2*t * realJ K φ ^ 2 ≤ 5*(4*π)^2 * (volume.real K)^2 * energy2 φ t := by
  have hM : 0 ≤ volume.real K := measureReal_nonneg
  have hE := energy2_pos φ t
  have hb := width_pos ht
  have hx := h.trace_total hk
  have hy : MassLE phaseSpace (Function.uncurry (traceEnergy K)) (volume.real K) :=
    ⟨hx.1,hx.2.le⟩
  have hc := hy.scale (show 0 ≤ (4*π)^3 * energy2 φ t by positivity)
  have hh := h.cost_total hk ht
  have hp (ε : ℝ) (hε : 0 ≤ ε) : ∀ᵐ p ∂phaseSpace,
      2*ε*|jAt K φ p.1 p.2| ≤ cost K (width t) p.1 p.2 +
      ε^2 * ((4*π)^3 * energy2 φ t * traceEnergy K p.1 p.2) :=
    ae_frequency_ne.mono fun p he => h.point hf ht hε p.1 he
  obtain ⟨hi,hu⟩ := combine_bounds (by positivity) (by positivity) (h.jAt_meas hf) hh hc hp
  have he : realJ K φ = ∫ p, Function.uncurry (jAt K φ) p ∂phaseSpace := by
    rw [h.J_formula,integral_prod _ hi]
    rfl
  rw [he]
  refine (mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*t by positivity)).trans_eq ?_
  unfold width
  field_simp

/-- Weighted estimate for every even C¹ test function vanishing at zero
whose value and derivative are square integrable. -/
theorem weighted_estimate : ChordRoot.H3 := by
  intro K hk p f w g J φ hc hz hev hi hi' t ht
  obtain ⟨R,h⟩ := enclosed_of_compact hk
  exact h.weighted hk (φ := φ) ⟨hc,hz,hev,hi,hi'⟩ ht

end FinalEstimate

end ChordProof

end

/- ## Frequency bands for the one-dimensional kernel -/

noncomputable section
open Set Real MeasureTheory Filter Topology
open scoped ENNReal
namespace ChordProof

def base (x : ℝ) : ℝ := x * (1 - cos x⁻¹)
def slopeB (x : ℝ) : ℝ := 1 - cos x⁻¹ - x⁻¹ * sin x⁻¹
def cut (n : ℕ) : ℝ := ((6:ℝ) ^ n * (2 * π))⁻¹
def ray (a x : ℝ) : ℝ := base (max a x)
def wing (a x : ℝ) : ℝ := ray a x + ray a (-x)
def piece : ℕ → ℝ → ℝ
  | 0 => wing (cut 0)
  | n+1 => fun x => wing (cut (n+1)) x - wing (cut n) x

lemma cut_pos (n : ℕ) : 0 < cut n := by unfold cut; positivity

lemma cut_succ (n : ℕ) : cut (n+1) = cut n / 6 := by
  unfold cut
  rw [pow_succ]
  field_simp

lemma cut_decr (n : ℕ) : cut (n+1) < cut n := by
  rw [cut_succ]
  linarith [cut_pos n]

lemma cut_inv (n : ℕ) : (cut n)⁻¹ = (6:ℝ)^n * (2*π) := inv_inv _

lemma cut_cos (n : ℕ) : cos (cut n)⁻¹ = 1 := by
  rw [cut_inv]
  simpa using Real.cos_nat_mul_two_pi (6^n)

lemma cut_sin (n : ℕ) : sin (cut n)⁻¹ = 0 := by
  have h := Real.sin_sq (cut n)⁻¹
  rw [cut_cos] at h
  nlinarith

lemma base_cut (n : ℕ) : base (cut n) = 0 := by simp [base,cut_cos]
lemma slope_cut (n : ℕ) : slopeB (cut n) = 0 := by simp [slopeB,cut_cos,cut_sin]

lemma base_hasDeriv {x : ℝ} (hx : 0 < x) : HasDerivAt base (slopeB x) x := by
  have ht := (hasDerivAt_inv hx.ne').cos
  unfold base slopeB
  have h := (hasDerivAt_id' x).mul (ht.const_sub 1)
  convert h using 1
  all_goals first | rfl | (field_simp; ring)

lemma slope_cont {x : ℝ} (hx : 0 < x) : ContinuousAt slopeB x := by
  unfold slopeB
  have hx' := hx.ne'
  fun_prop

lemma ray_indicator (n : ℕ) : ray (cut n) = (Ioi (cut n)).indicator base := by
  ext x
  by_cases hx : cut n < x
  · rw [indicator_of_mem (mem_Ioi.mpr hx)]
    exact congrArg base (max_eq_right hx.le)
  · rw [indicator_of_notMem (show x ∉ Ioi (cut n) from hx)]
    simp only [ray, max_eq_left (le_of_not_gt hx), base_cut]

lemma ray_diff (n : ℕ) (x : ℝ) :
    HasDerivAt (ray (cut n)) (slopeB (max (cut n) x)) x := by
  rcases lt_trichotomy x (cut n) with hx|hx|hx
  · rw [max_eq_left hx.le, slope_cut]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with y hy
    simp [ray,max_eq_left (mem_Iio.mp hy).le,base_cut]
  · subst x
    rw [max_self]
    have hl : HasDerivWithinAt (ray (cut n)) (slopeB (cut n)) (Iic (cut n)) (cut n) := by
      rw [slope_cut]
      exact (hasDerivAt_const (cut n) (0:ℝ)).hasDerivWithinAt.congr
        (fun y hy => by simp [ray,max_eq_left (mem_Iic.mp hy),base_cut])
        (by simp [ray,base_cut])
    have hr : HasDerivWithinAt (ray (cut n)) (slopeB (cut n)) (Ioi (cut n)) (cut n) :=
      (base_hasDeriv (cut_pos n)).hasDerivWithinAt.congr
        (fun y hy => by simp [ray,max_eq_right (mem_Ioi.mp hy).le]) (by simp [ray])
    exact (hl.union hr).hasDerivAt (by rw [Iic_union_Ioi]; exact univ_mem)
  · rw [max_eq_right hx.le]
    apply (base_hasDeriv ((cut_pos n).trans hx)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    simp [ray,max_eq_right (mem_Ioi.mp hy).le]

lemma ray_c1 (n : ℕ) : ContDiff ℝ 1 (ray (cut n)) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (ray_diff n x).differentiableAt, ?_⟩
  have h : deriv (ray (cut n)) = fun x => slopeB (max (cut n) x) :=
    funext fun x => (ray_diff n x).deriv
  rw [h, continuous_iff_continuousAt]
  intro x
  exact (slope_cont ((cut_pos n).trans_le (le_max_left _ x))).comp
    (continuousAt_const.max continuousAt_id)

lemma slope_indicator (n : ℕ) (x : ℝ) :
    slopeB (max (cut n) x) = (Ioi (cut n)).indicator slopeB x := by
  by_cases hx : cut n < x
  · rw [max_eq_right hx.le, indicator_of_mem (mem_Ioi.mpr hx)]
  · rw [max_eq_left (le_of_not_gt hx),slope_cut,indicator_of_notMem (show x ∉ Ioi (cut n) from hx)]

lemma wing_c1 (n : ℕ) : ContDiff ℝ 1 (wing (cut n)) :=
  (ray_c1 n).add ((ray_c1 n).comp contDiff_id.neg)

lemma wing_der (n : ℕ) (x : ℝ) :
    deriv (wing (cut n)) x = (Ioi (cut n)).indicator slopeB x -
      (Ioi (cut n)).indicator slopeB (-x) := by
  have h := (ray_diff n x).add ((ray_diff n (-x)).comp x (hasDerivAt_id' x).neg)
  have e := h.deriv
  rw [slope_indicator,slope_indicator] at e
  change deriv (ray (cut n) + fun t => ray (cut n) (-t)) x = _
  simpa [Function.comp_def,sub_eq_add_neg] using e

def supportBand : ℕ → Set ℝ
  | 0 => Ioi (cut 0)
  | n+1 => Ioc (cut (n+1)) (cut n)

lemma band_positive (n : ℕ) {x : ℝ} (hx : x ∈ supportBand n) : 0 < x := by
  cases n with
  | zero => exact (cut_pos 0).trans (mem_Ioi.mp hx)
  | succ n => exact (cut_pos (n+1)).trans (mem_Ioc.mp hx).1

lemma band_meas (n : ℕ) : MeasurableSet (supportBand n) := by
  cases n <;> simp [supportBand,measurableSet_Ioi,measurableSet_Ioc]

lemma band_sub (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    (Ioi (cut (n+1))).indicator f x - (Ioi (cut n)).indicator f x =
      (supportBand (n+1)).indicator f x := by
  rcases lt_or_ge (cut n) x with h|h
  · have hh := (cut_decr n).trans h
    simp [supportBand,indicator,hh,h,not_le.mpr h]
  · by_cases h' : cut (n+1) < x <;> simp [supportBand,indicator,not_lt.mpr h,h,h']

lemma piece_formula (n : ℕ) (x : ℝ) : piece n x =
    (supportBand n).indicator base x + (supportBand n).indicator base (-x) := by
  cases n with
  | zero => simp only [piece,wing,ray_indicator,supportBand]
  | succ n =>
    simp only [piece,wing,ray_indicator,← band_sub]
    ring

lemma piece_c1 (n : ℕ) : ContDiff ℝ 1 (piece n) := by
  cases n with
  | zero => exact wing_c1 0
  | succ n => exact (wing_c1 (n+1)).sub (wing_c1 n)

lemma piece_der (n : ℕ) (x : ℝ) : deriv (piece n) x =
    (supportBand n).indicator slopeB x - (supportBand n).indicator slopeB (-x) := by
  cases n with
  | zero => exact wing_der 0 x
  | succ n =>
    have hh (k : ℕ) : DifferentiableAt ℝ (wing (cut k)) x :=
      (wing_c1 k).differentiable (by norm_num) x
    rw [piece,deriv_fun_sub (hh (n+1)) (hh n),wing_der,wing_der,← band_sub,← band_sub]
    ring

lemma piece_pos (n : ℕ) (x : ℝ) : 0 ≤ piece n x := by
  rw [piece_formula]
  have hp (t : ℝ) : 0 ≤ (supportBand n).indicator base t := by
    by_cases ht : t ∈ supportBand n
    · rw [indicator_of_mem ht]
      exact mul_nonneg (band_positive n ht).le (sub_nonneg.mpr (cos_le_one _))
    · simp [indicator_of_notMem ht]
  exact add_nonneg (hp x) (hp (-x))

lemma piece_even (n : ℕ) (x : ℝ) : piece n (-x) = piece n x := by
  rw [piece_formula,piece_formula,neg_neg,add_comm]

lemma piece_zero (n : ℕ) : piece n 0 = 0 := by
  have h : 0 ∉ supportBand n := fun ht => (lt_irrefl _) (band_positive n ht)
  simp [piece_formula,indicator_of_notMem h]

lemma cut_limit : Tendsto cut atTop (𝓝 0) := by
  unfold cut
  exact tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 6)).atTop_mul_const
      (by positivity : (0:ℝ) < 2*π))

lemma wing_formula (n : ℕ) (x : ℝ) (hx : cut n < |x|) : wing (cut n) x = base |x| := by
  unfold wing
  rw [ray_indicator]
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h] at hx ⊢
    have ht : -x ∉ Ioi (cut n) := not_lt.mpr ((neg_nonpos.mpr h).trans (cut_pos n).le)
    rw [indicator_of_mem (mem_Ioi.mpr hx),indicator_of_notMem ht,add_zero]
  · rw [abs_of_nonpos h] at hx ⊢
    have ht : x ∉ Ioi (cut n) := not_lt.mpr (h.trans (cut_pos n).le)
    rw [indicator_of_notMem ht,indicator_of_mem (mem_Ioi.mpr hx),zero_add]

lemma piece_sum (x : ℝ) : HasSum (fun i => piece i x) (|x| * (1 - cos (1/x))) := by
  by_cases hx : x = 0
  · subst x
    simp only [piece_zero,abs_zero,zero_mul]
    exact hasSum_zero
  have hs (n : ℕ) : ∑ i ∈ Finset.range (n+1), piece i x = wing (cut n) x := by
    induction n with
    | zero => simp [piece]
    | succ n ih => rw [Finset.sum_range_succ,ih,piece]; ring
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => piece_pos i x), ← tendsto_add_atTop_iff_nat 1]
  apply tendsto_const_nhds.congr'
  filter_upwards [cut_limit.eventually (gt_mem_nhds (abs_pos.mpr hx))] with n hn
  rw [hs,wing_formula n x hn]
  simp [base,one_div,← abs_inv,cos_abs]

private lemma grow_pos {f g : ℝ → ℝ} (hf : ∀ x : ℝ, HasDerivAt f (g x) x)
    (h0 : f 0 = 0) (h : ∀ x : ℝ, 0 ≤ x → 0 ≤ g x) :
    ∀ x : ℝ, 0 ≤ x → 0 ≤ f x := by
  have hm : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x _ => (hf x).continuousAt.continuousWithinAt)
      (fun x _ => (hf x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hf x).deriv]
    exact h x (interior_subset hx)
  intro x hx
  exact h0 ▸ hm self_mem_Ici (mem_Ici.mpr hx) hx

private lemma rem0 (x : ℝ) (_ : 0 ≤ x) : 0 ≤ 1 - cos x := sub_nonneg.mpr (cos_le_one x)

private lemma rem1 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x - sin x := by
  refine grow_pos (f := fun x => x - sin x) (g := fun x => 1 - cos x) ?_ (by norm_num) rem0
  intro x
  convert (hasDerivAt_id' x).sub (Real.hasDerivAt_sin x) using 1 <;> rfl

lemma rem2 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x ^ 2 / 2 - (1 - cos x) := by
  refine grow_pos (f := fun x => x ^ 2 / 2 - (1 - cos x)) (g := fun x => x - sin x) ?_ (by norm_num) rem1
  intro x
  convert (((hasDerivAt_id' x).fun_pow 2).div_const 2).sub ((Real.hasDerivAt_cos x).const_sub 1) using 1 <;> first | rfl | norm_num

private lemma rem3 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x ^ 3 / 6 - (x - sin x) := by
  refine grow_pos (f := fun x => x ^ 3 / 6 - (x - sin x)) (g := fun x => x ^ 2 / 2 - (1 - cos x)) ?_ (by norm_num) rem2
  intro x
  convert (((hasDerivAt_id' x).fun_pow 3).div_const 6).sub ((hasDerivAt_id' x).sub (Real.hasDerivAt_sin x)) using 1 <;> first | rfl | (norm_num; ring)

private lemma rem4 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x ^ 4 / 24 - (x ^ 2 / 2 - (1 - cos x)) := by
  refine grow_pos (f := fun x => x ^ 4 / 24 - (x ^ 2 / 2 - (1 - cos x))) (g := fun x => x ^ 3 / 6 - (x - sin x)) ?_ (by norm_num) rem3
  intro x
  convert (((hasDerivAt_id' x).fun_pow 4).div_const 24).sub ((((hasDerivAt_id' x).fun_pow 2).div_const 2).sub ((Real.hasDerivAt_cos x).const_sub 1)) using 1 <;> first | rfl | (norm_num; ring)

private lemma rem5 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x ^ 5 / 120 - (x ^ 3 / 6 - (x - sin x)) := by
  refine grow_pos (f := fun x => x ^ 5 / 120 - (x ^ 3 / 6 - (x - sin x))) (g := fun x => x ^ 4 / 24 - (x ^ 2 / 2 - (1 - cos x))) ?_ (by norm_num) rem4
  intro x
  convert (((hasDerivAt_id' x).fun_pow 5).div_const 120).sub ((((hasDerivAt_id' x).fun_pow 3).div_const 6).sub ((hasDerivAt_id' x).sub (Real.hasDerivAt_sin x))) using 1 <;> first | rfl | (norm_num; ring)

private lemma rem6 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x ^ 6 / 720 - (x ^ 4 / 24 - (x ^ 2 / 2 - (1 - cos x))) := by
  refine grow_pos (f := fun x => x ^ 6 / 720 - (x ^ 4 / 24 - (x ^ 2 / 2 - (1 - cos x)))) (g := fun x => x ^ 5 / 120 - (x ^ 3 / 6 - (x - sin x))) ?_ (by norm_num) rem5
  intro x
  convert (((hasDerivAt_id' x).fun_pow 6).div_const 720).sub ((((hasDerivAt_id' x).fun_pow 4).div_const 24).sub ((((hasDerivAt_id' x).fun_pow 2).div_const 2).sub ((Real.hasDerivAt_cos x).const_sub 1))) using 1 <;> first | rfl | (norm_num; ring)

private lemma rem7 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x ^ 7 / 5040 - (x ^ 5 / 120 - (x ^ 3 / 6 - (x - sin x))) := by
  refine grow_pos (f := fun x => x ^ 7 / 5040 - (x ^ 5 / 120 - (x ^ 3 / 6 - (x - sin x)))) (g := fun x => x ^ 6 / 720 - (x ^ 4 / 24 - (x ^ 2 / 2 - (1 - cos x)))) ?_ (by norm_num) rem6
  intro x
  convert (((hasDerivAt_id' x).fun_pow 7).div_const 5040).sub ((((hasDerivAt_id' x).fun_pow 5).div_const 120).sub ((((hasDerivAt_id' x).fun_pow 3).div_const 6).sub ((hasDerivAt_id' x).sub (Real.hasDerivAt_sin x)))) using 1 <;> first | rfl | (norm_num; ring)

private lemma rem8 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x ^ 8 / 40320 - (x ^ 6 / 720 - (x ^ 4 / 24 - (x ^ 2 / 2 - (1 - cos x)))) := by
  refine grow_pos (f := fun x => x ^ 8 / 40320 - (x ^ 6 / 720 - (x ^ 4 / 24 - (x ^ 2 / 2 - (1 - cos x))))) (g := fun x => x ^ 7 / 5040 - (x ^ 5 / 120 - (x ^ 3 / 6 - (x - sin x)))) ?_ (by norm_num) rem7
  intro x
  convert (((hasDerivAt_id' x).fun_pow 8).div_const 40320).sub ((((hasDerivAt_id' x).fun_pow 6).div_const 720).sub ((((hasDerivAt_id' x).fun_pow 4).div_const 24).sub ((((hasDerivAt_id' x).fun_pow 2).div_const 2).sub ((Real.hasDerivAt_cos x).const_sub 1)))) using 1 <;> first | rfl | (norm_num; ring)

private lemma rem9 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x ^ 9 / 362880 - (x ^ 7 / 5040 - (x ^ 5 / 120 - (x ^ 3 / 6 - (x - sin x)))) := by
  refine grow_pos (f := fun x => x ^ 9 / 362880 - (x ^ 7 / 5040 - (x ^ 5 / 120 - (x ^ 3 / 6 - (x - sin x))))) (g := fun x => x ^ 8 / 40320 - (x ^ 6 / 720 - (x ^ 4 / 24 - (x ^ 2 / 2 - (1 - cos x))))) ?_ (by norm_num) rem8
  intro x
  convert (((hasDerivAt_id' x).fun_pow 9).div_const 362880).sub ((((hasDerivAt_id' x).fun_pow 7).div_const 5040).sub ((((hasDerivAt_id' x).fun_pow 5).div_const 120).sub ((((hasDerivAt_id' x).fun_pow 3).div_const 6).sub ((hasDerivAt_id' x).sub (Real.hasDerivAt_sin x))))) using 1 <;> first | rfl | (norm_num; ring)

private lemma rem10 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x ^ 10 / 3628800 - (x ^ 8 / 40320 - (x ^ 6 / 720 - (x ^ 4 / 24 - (x ^ 2 / 2 - (1 - cos x))))) := by
  refine grow_pos (f := fun x => x ^ 10 / 3628800 - (x ^ 8 / 40320 - (x ^ 6 / 720 - (x ^ 4 / 24 - (x ^ 2 / 2 - (1 - cos x)))))) (g := fun x => x ^ 9 / 362880 - (x ^ 7 / 5040 - (x ^ 5 / 120 - (x ^ 3 / 6 - (x - sin x))))) ?_ (by norm_num) rem9
  intro x
  convert (((hasDerivAt_id' x).fun_pow 10).div_const 3628800).sub ((((hasDerivAt_id' x).fun_pow 8).div_const 40320).sub ((((hasDerivAt_id' x).fun_pow 6).div_const 720).sub ((((hasDerivAt_id' x).fun_pow 4).div_const 24).sub ((((hasDerivAt_id' x).fun_pow 2).div_const 2).sub ((Real.hasDerivAt_cos x).const_sub 1))))) using 1 <;> first | rfl | (norm_num; ring)

private lemma rem11 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x ^ 11 / 39916800 - (x ^ 9 / 362880 - (x ^ 7 / 5040 - (x ^ 5 / 120 - (x ^ 3 / 6 - (x - sin x))))) := by
  refine grow_pos (f := fun x => x ^ 11 / 39916800 - (x ^ 9 / 362880 - (x ^ 7 / 5040 - (x ^ 5 / 120 - (x ^ 3 / 6 - (x - sin x)))))) (g := fun x => x ^ 10 / 3628800 - (x ^ 8 / 40320 - (x ^ 6 / 720 - (x ^ 4 / 24 - (x ^ 2 / 2 - (1 - cos x)))))) ?_ (by norm_num) rem10
  intro x
  convert (((hasDerivAt_id' x).fun_pow 11).div_const 39916800).sub ((((hasDerivAt_id' x).fun_pow 9).div_const 362880).sub ((((hasDerivAt_id' x).fun_pow 7).div_const 5040).sub ((((hasDerivAt_id' x).fun_pow 5).div_const 120).sub ((((hasDerivAt_id' x).fun_pow 3).div_const 6).sub ((hasDerivAt_id' x).sub (Real.hasDerivAt_sin x)))))) using 1 <;> first | rfl | (norm_num; ring)

private lemma rem12 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x ^ 12 / 479001600 - (x ^ 10 / 3628800 - (x ^ 8 / 40320 - (x ^ 6 / 720 - (x ^ 4 / 24 - (x ^ 2 / 2 - (1 - cos x)))))) := by
  refine grow_pos (f := fun x => x ^ 12 / 479001600 - (x ^ 10 / 3628800 - (x ^ 8 / 40320 - (x ^ 6 / 720 - (x ^ 4 / 24 - (x ^ 2 / 2 - (1 - cos x))))))) (g := fun x => x ^ 11 / 39916800 - (x ^ 9 / 362880 - (x ^ 7 / 5040 - (x ^ 5 / 120 - (x ^ 3 / 6 - (x - sin x)))))) ?_ (by norm_num) rem11
  intro x
  convert (((hasDerivAt_id' x).fun_pow 12).div_const 479001600).sub ((((hasDerivAt_id' x).fun_pow 10).div_const 3628800).sub ((((hasDerivAt_id' x).fun_pow 8).div_const 40320).sub ((((hasDerivAt_id' x).fun_pow 6).div_const 720).sub ((((hasDerivAt_id' x).fun_pow 4).div_const 24).sub ((((hasDerivAt_id' x).fun_pow 2).div_const 2).sub ((Real.hasDerivAt_cos x).const_sub 1)))))) using 1 <;> first | rfl | (norm_num; ring)

private lemma rem13 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x ^ 13 / 6227020800 - (x ^ 11 / 39916800 - (x ^ 9 / 362880 - (x ^ 7 / 5040 - (x ^ 5 / 120 - (x ^ 3 / 6 - (x - sin x)))))) := by
  refine grow_pos (f := fun x => x ^ 13 / 6227020800 - (x ^ 11 / 39916800 - (x ^ 9 / 362880 - (x ^ 7 / 5040 - (x ^ 5 / 120 - (x ^ 3 / 6 - (x - sin x))))))) (g := fun x => x ^ 12 / 479001600 - (x ^ 10 / 3628800 - (x ^ 8 / 40320 - (x ^ 6 / 720 - (x ^ 4 / 24 - (x ^ 2 / 2 - (1 - cos x))))))) ?_ (by norm_num) rem12
  intro x
  convert (((hasDerivAt_id' x).fun_pow 13).div_const 6227020800).sub ((((hasDerivAt_id' x).fun_pow 11).div_const 39916800).sub ((((hasDerivAt_id' x).fun_pow 9).div_const 362880).sub ((((hasDerivAt_id' x).fun_pow 7).div_const 5040).sub ((((hasDerivAt_id' x).fun_pow 5).div_const 120).sub ((((hasDerivAt_id' x).fun_pow 3).div_const 6).sub ((hasDerivAt_id' x).sub (Real.hasDerivAt_sin x))))))) using 1 <;> first | rfl | (norm_num; ring)

lemma rem14 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x ^ 14 / 87178291200 - (x ^ 12 / 479001600 - (x ^ 10 / 3628800 - (x ^ 8 / 40320 - (x ^ 6 / 720 - (x ^ 4 / 24 - (x ^ 2 / 2 - (1 - cos x))))))) := by
  refine grow_pos (f := fun x => x ^ 14 / 87178291200 - (x ^ 12 / 479001600 - (x ^ 10 / 3628800 - (x ^ 8 / 40320 - (x ^ 6 / 720 - (x ^ 4 / 24 - (x ^ 2 / 2 - (1 - cos x)))))))) (g := fun x => x ^ 13 / 6227020800 - (x ^ 11 / 39916800 - (x ^ 9 / 362880 - (x ^ 7 / 5040 - (x ^ 5 / 120 - (x ^ 3 / 6 - (x - sin x))))))) ?_ (by norm_num) rem13
  intro x
  convert (((hasDerivAt_id' x).fun_pow 14).div_const 87178291200).sub ((((hasDerivAt_id' x).fun_pow 12).div_const 479001600).sub ((((hasDerivAt_id' x).fun_pow 10).div_const 3628800).sub ((((hasDerivAt_id' x).fun_pow 8).div_const 40320).sub ((((hasDerivAt_id' x).fun_pow 6).div_const 720).sub ((((hasDerivAt_id' x).fun_pow 4).div_const 24).sub ((((hasDerivAt_id' x).fun_pow 2).div_const 2).sub ((Real.hasDerivAt_cos x).const_sub 1))))))) using 1 <;> first | rfl | (norm_num; ring)

/-- A primitive of the squared derivative on the positive half-line. -/
def primV (x : ℝ) := x * (1 - cos x⁻¹)^2 - x⁻¹/2 + sin x⁻¹ * cos x⁻¹ / 2

lemma primV_der {x : ℝ} (hx : 0 < x) :
    HasDerivAt primV (slopeB x ^ 2) x := by
  have hy := hasDerivAt_inv hx.ne'
  have hc := hy.cos
  have hs := hy.sin
  have h := (((hasDerivAt_id' x).mul ((hc.const_sub 1).fun_pow 2)).sub
    (hy.div_const 2)).add ((hs.mul hc).div_const 2)
  convert h using 1
  all_goals try rfl
  · simp only [slopeB, Nat.cast_ofNat,
      Nat.reduceSub, pow_one]
    field_simp
    ring_nf
    rw [Real.sin_sq]
    ring

lemma primV_cut (n : ℕ) : primV (cut n) = -((cut n)⁻¹)/2 := by
  simp [primV,cut_sin,cut_cos,neg_div]

lemma primV_limit : Tendsto primV atTop (𝓝 0) := by
  have hey : Tendsto (fun x : ℝ => x * (1 - cos x⁻¹)^2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds (x := (0:ℝ))) (tendsto_inv_atTop_zero (𝕜 := ℝ)) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx using mul_nonneg hx.le (sq_nonneg _)
    · filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
      have hp : 0 < x := lt_trans zero_lt_one hx
      have hy : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx.le
      have hb : 1 - cos x⁻¹ ≤ x⁻¹ := by
        nlinarith [rem2 x⁻¹ (by positivity), inv_pos.mpr hp]
      calc
        _ ≤ x * (x⁻¹)^2 := by
          gcongr
          exact sub_nonneg.mpr (cos_le_one _)
        _ = _ := by field_simp
  have hz : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  unfold primV
  simpa [Function.comp_def] using (hey.sub (hz.div_const 2)).add ((((Real.continuous_sin.tendsto 0).comp hz).mul ((Real.continuous_cos.tendsto 0).comp hz)).div_const 2)

lemma slope_integrable (n : ℕ) :
    IntegrableOn (fun x => slopeB x ^ 2) (Ioi (cut n)) := by
  exact integrableOn_Ioi_deriv_of_nonneg'
    (fun x hx => primV_der ((cut_pos n).trans_le (mem_Ici.mp hx)))
    (fun _ _ => sq_nonneg _) primV_limit

lemma slope_integral (n : ℕ) :
    (∫ x in Ioi (cut n), slopeB x ^ 2) = (cut n)⁻¹ / 2 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun x hx => primV_der ((cut_pos n).trans_le (mem_Ici.mp hx)))
    (fun _ _ => sq_nonneg _) primV_limit, primV_cut]
  ring

/-- A majorant primitive. Its derivative exceeds base² by
5 x^4 (1-cos(1/x))(7-cos(1/x)), which is nonnegative. -/
def primU (x : ℝ) :=
  x^3 / 2 + x^4 * ((2 - cos x⁻¹ / 2) * sin x⁻¹) +
    x^5 * ((1 - cos x⁻¹) * (7 - cos x⁻¹))
def majorU (x : ℝ) :=
  base x ^ 2 + 5 * x^4 * ((1 - cos x⁻¹) * (7 - cos x⁻¹))

set_option maxHeartbeats 800000 in
lemma primU_der {x : ℝ} (hx : 0 < x) : HasDerivAt primU (majorU x) x := by
  have hy := hasDerivAt_inv hx.ne'
  have hc := hy.cos
  have hs := hy.sin
  have h := ((((hasDerivAt_id' x).fun_pow 3).div_const 2).add
    (((hasDerivAt_id' x).fun_pow 4).mul (((hc.div_const 2).const_sub 2).mul hs))).add
    (((hasDerivAt_id' x).fun_pow 5).mul ((hc.const_sub 1).mul (hc.const_sub 7)))
  convert h using 1
  all_goals try rfl
  · simp only [majorU, base, Pi.mul_apply, Nat.cast_ofNat, Nat.reduceSub]
    field_simp
    ring_nf
    rw [Real.sin_sq]
    ring

lemma primU_cut (n : ℕ) : primU (cut n) = cut n ^ 3 / 2 := by
  simp [primU,cut_sin,cut_cos]

lemma tail_integral (n : ℕ) :
    (∫ x in Ioc (cut (n+1)) (cut n), base x ^ 2) ≤ cut n ^ 3 / 2 := by
  have hl := (cut_decr n).le
  have hz (x : ℝ) (hx : x ∈ Icc (cut (n+1)) (cut n)) : 0 < x :=
    (cut_pos (n+1)).trans_le hx.1
  have hi : IntervalIntegrable (fun x => base x ^ 2) volume (cut (n+1)) (cut n) :=
    ContinuousOn.intervalIntegrable_of_Icc hl
      (fun x hx => (base_hasDeriv (hz x hx)).continuousAt.continuousWithinAt.pow 2)
  have hp : IntervalIntegrable majorU volume (cut (n+1)) (cut n) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hl
    intro x hx
    have hne := (hz x hx).ne'
    apply ContinuousAt.continuousWithinAt
    unfold majorU base
    fun_prop
  rw [← intervalIntegral.integral_of_le hl]
  refine (intervalIntegral.integral_mono_on hl hi hp ?_).trans ?_
  · intro x _
    unfold majorU
    have h₁ := sub_nonneg.mpr (cos_le_one x⁻¹)
    have h₂ : 0 ≤ 7 - cos x⁻¹ := by linarith
    exact le_add_of_nonneg_right (by positivity)
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := primU) (fun x hx => primU_der (hz x (by rwa [uIcc_of_le hl] at hx))) hp,
      primU_cut,primU_cut]
    exact sub_le_self _ (div_nonneg (pow_nonneg (cut_pos _).le _) (by norm_num))

/-- A rational majorant from the degree-fourteen Taylor inequality. -/
def polyBound (x : ℝ) : ℝ := 1 / 2 - x ^ 2 / 24 + x ^ 4 / 720 - x ^ 6 / 40320 + x ^ 8 / 3628800 - x ^ 10 / 479001600 + x ^ 12 / 87178291200

lemma cos_majorized {x : ℝ} (h : 0 ≤ x) :
    1 - cos x ≤ x ^ 2 * polyBound x := by
  unfold polyBound
  linarith only [rem14 x h]

/-- Primitive of the square of the polynomial, normalized to zero at zero. -/
def primPoly (x : ℝ) : ℝ :=
  x ^ 1 / 4
    - x ^ 3 / 72
    + x ^ 5 / 1600
    - x ^ 7 * 17 / 846720
    + x ^ 9 * 31 / 65318400
    - x ^ 11 / 117089280
    + x ^ 13 * 5461 / 45332711424000
    - x ^ 15 * 641 / 470762772480000
    + x ^ 17 * 199 / 16005934264320000
    - x ^ 19 * 17 / 187834346219520000
    + x ^ 21 * 223 / 438464680185692160000
    - x ^ 23 / 480223221155758080000
    + x ^ 25 / 190001361413799936000000

set_option maxHeartbeats 1600000 in
lemma primPoly_der (x : ℝ) : HasDerivAt primPoly (polyBound x ^ 2) x := by
  have h := (((((((((((((((hasDerivAt_id' x).fun_pow 1)).div_const 4).sub
    ((((hasDerivAt_id' x).fun_pow 3)).div_const 72)).add
    ((((hasDerivAt_id' x).fun_pow 5)).div_const 1600)).sub
    ((((hasDerivAt_id' x).fun_pow 7).mul_const 17).div_const 846720)).add
    ((((hasDerivAt_id' x).fun_pow 9).mul_const 31).div_const 65318400)).sub
    ((((hasDerivAt_id' x).fun_pow 11)).div_const 117089280)).add
    ((((hasDerivAt_id' x).fun_pow 13).mul_const 5461).div_const 45332711424000)).sub
    ((((hasDerivAt_id' x).fun_pow 15).mul_const 641).div_const 470762772480000)).add
    ((((hasDerivAt_id' x).fun_pow 17).mul_const 199).div_const 16005934264320000)).sub
    ((((hasDerivAt_id' x).fun_pow 19).mul_const 17).div_const 187834346219520000)).add
    ((((hasDerivAt_id' x).fun_pow 21).mul_const 223).div_const 438464680185692160000)).sub
    ((((hasDerivAt_id' x).fun_pow 23)).div_const 480223221155758080000)).add
    ((((hasDerivAt_id' x).fun_pow 25)).div_const 190001361413799936000000)
  convert h using 1
  all_goals try rfl
  norm_num [polyBound, Pi.mul_apply,Pi.add_apply,Pi.sub_apply]
  ring

lemma primPoly_upper : 2 * primPoly (2*π) ≤ π / 3 := by
  have hmono : Monotone primPoly :=
    monotone_of_deriv_nonneg (fun x => (primPoly_der x).differentiableAt)
      (fun x => by rw [(primPoly_der x).deriv]; exact sq_nonneg _)
  have hk : 2 * primPoly 6.284 ≤ (1.045 : ℝ) := by norm_num [primPoly]
  have he := hmono (show 2*π ≤ 6.284 by linarith [Real.pi_lt_d4])
  linarith only [he,hk,Real.pi_gt_d2]

def majorFirst (x : ℝ) := (x⁻¹ * polyBound x⁻¹)^2

lemma majorFirst_der {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => -primPoly t⁻¹) (majorFirst x) x := by
  convert ((primPoly_der x⁻¹).comp x (hasDerivAt_inv hx.ne')).neg using 1
  all_goals try rfl
  unfold majorFirst
  field_simp

lemma majorFirst_lim :
    Tendsto (fun t : ℝ => -primPoly t⁻¹) atTop (𝓝 0) := by
  have ht := ((primPoly_der 0).continuousAt.tendsto.comp
    (tendsto_inv_atTop_zero (𝕜 := ℝ))).neg
  have hz : primPoly 0 = 0 := by norm_num [primPoly]
  simpa [hz,Function.comp_def] using ht

lemma majorFirst_le {x : ℝ} (hx : 0 < x) : base x ^ 2 ≤ majorFirst x := by
  have h := cos_majorized (inv_pos.mpr hx).le
  have hb : 0 ≤ base x := mul_nonneg hx.le (sub_nonneg.mpr (cos_le_one _))
  have he : base x ≤ x⁻¹ * polyBound x⁻¹ := by
    calc
      _ ≤ x * (x⁻¹ ^ 2 * polyBound x⁻¹) := mul_le_mul_of_nonneg_left h hx.le
      _ = _ := by field_simp
  exact pow_le_pow_left₀ hb he 2

lemma base_major_integrable :
    IntegrableOn majorFirst (Ioi (cut 0)) :=
  integrableOn_Ioi_deriv_of_nonneg'
    (fun _ hx => majorFirst_der ((cut_pos 0).trans_le (mem_Ici.mp hx)))
    (fun _ _ => sq_nonneg _) majorFirst_lim

lemma base_integrable : IntegrableOn (fun x => base x ^ 2) (Ioi (cut 0)) := by
  apply base_major_integrable.mono'
  · apply Measurable.aestronglyMeasurable
    unfold base
    fun_prop
  · filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := cut 0))] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact majorFirst_le ((cut_pos 0).trans (mem_Ioi.mp hx))

lemma first_integral :
    2 * (∫ x in Ioi (cut 0), base x ^ 2) ≤ π / 3 := by
  have he : (∫ x in Ioi (cut 0), base x ^ 2) ≤ ∫ x in Ioi (cut 0), majorFirst x :=
    setIntegral_mono_on base_integrable base_major_integrable measurableSet_Ioi
      (fun _ hx => majorFirst_le ((cut_pos 0).trans (mem_Ioi.mp hx)))
  have hi : (∫ x in Ioi (cut 0), majorFirst x) = primPoly (2*π) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg'
      (fun _ hx => majorFirst_der ((cut_pos 0).trans_le (mem_Ici.mp hx)))
      (fun _ _ => sq_nonneg _) majorFirst_lim, cut_inv]
    simp
  rw [hi] at he
  linarith only [he,primPoly_upper]

lemma base_integrable_band (i : ℕ) :
    IntegrableOn (fun x => base x ^ 2) (supportBand i) := by
  cases i with
  | zero => exact base_integrable
  | succ n =>
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (cut_decr n).le).mp
    exact ContinuousOn.intervalIntegrable_of_Icc (cut_decr n).le
      (fun x hx => (base_hasDeriv ((cut_pos (n+1)).trans_le hx.1)).continuousAt.continuousWithinAt.pow 2)

lemma slope_integrable_band (i : ℕ) :
    IntegrableOn (fun x => slopeB x ^ 2) (supportBand i) := by
  cases i with
  | zero => exact slope_integrable 0
  | succ n => exact (slope_integrable (n+1)).mono_set Ioc_subset_Ioi_self

lemma square_mirror (i : ℕ) (f g : ℝ → ℝ)
    (hi : IntegrableOn (fun x => f x ^ 2) (supportBand i))
    (hg : ∀ x, g x ^ 2 = ((supportBand i).indicator f x) ^ 2 +
      ((supportBand i).indicator f (-x)) ^ 2) :
    Integrable (fun x => g x ^ 2) ∧
      (∫ x, g x ^ 2) = 2 * ∫ x in supportBand i, f x ^ 2 := by
  let T := (supportBand i).indicator (fun x => f x ^ 2)
  have ht : Integrable T := (integrable_indicator_iff (band_meas i)).mpr hi
  have he (x : ℝ) : ((supportBand i).indicator f x) ^ 2 = T x := by
    by_cases hx : x ∈ supportBand i <;> simp [T,hx]
  have eq : (fun x => g x ^ 2) = fun x => T x + T (-x) :=
    funext fun x => by simp only [hg,he]
  rw [eq]
  refine ⟨ht.add ht.comp_neg,?_⟩
  rw [integral_add ht ht.comp_neg, integral_neg_eq_self T, ← two_mul]
  unfold T
  rw [integral_indicator (band_meas i)]

lemma support_separate (i : ℕ) (x : ℝ) :
    x ∉ supportBand i ∨ -x ∉ supportBand i := by
  by_cases hx : x ∈ supportBand i
  · exact Or.inr fun h => (not_lt.mpr (neg_nonpos.mpr (band_positive i hx).le)) (band_positive i h)
  · exact Or.inl hx

lemma base_both (n : ℕ) :
    Integrable (fun x => piece n x ^ 2) ∧
    (∫ x, piece n x ^ 2) = 2 * ∫ x in supportBand n, base x ^ 2 := by
  refine square_mirror n base (piece n) (base_integrable_band n) ?_
  intro x
  rw [piece_formula]
  rcases support_separate n x with h|h <;> simp [indicator_of_notMem h]

lemma slope_both (n : ℕ) :
    Integrable (fun x => deriv (piece n) x ^ 2) ∧
    (∫ x, deriv (piece n) x ^ 2) = 2 * ∫ x in supportBand n, slopeB x ^ 2 := by
  refine square_mirror n slopeB (deriv (piece n)) (slope_integrable_band n) ?_
  intro x
  rw [piece_der]
  rcases support_separate n x with h|h <;> simp [indicator_of_notMem h]

lemma slope_first :
    (∫ x, deriv (piece 0) x ^ 2) = 2 * π := by
  rw [(slope_both 0).2, supportBand, slope_integral, cut_inv]
  ring

lemma slope_tail (n : ℕ) :
    (∫ x, deriv (piece (n+1)) x ^ 2) = 5 * (cut n)⁻¹ := by
  rw [(slope_both (n+1)).2, supportBand, ← intervalIntegral.integral_of_le (cut_decr n).le,
    ← intervalIntegral.integral_Ioi_sub_Ioi
    (slope_integrable (n+1)) (cut_decr n).le, slope_integral, slope_integral, cut_inv,cut_inv,
    pow_succ]
  ring

lemma slope_sq_pos (n : ℕ) : 0 < ∫ x, deriv (piece n) x ^ 2 := by
  cases n with
  | zero => rw [slope_first]; positivity
  | succ n => rw [slope_tail]; exact mul_pos (by norm_num) (inv_pos.mpr (cut_pos n))

lemma piece_sq_pos (n : ℕ) : 0 < ∫ x, piece n x ^ 2 := by
  have hp : ∃ x, piece n x ≠ 0 := by
    by_contra! hn
    have he : piece n = fun _ => 0 := funext hn
    have h := slope_sq_pos n
    simp [he] at h
  obtain ⟨x,hx⟩ := hp
  exact integral_pos_of_integrable_nonneg_nonzero
    ((piece_c1 n).continuous.pow 2) (base_both n).1 (fun _ => sq_nonneg _) (pow_ne_zero 2 hx)

lemma first_cost :
    (∫ x, piece 0 x ^ 2) * (∫ x, deriv (piece 0) x ^ 2) ≤ 2 * π ^ 2 / 3 := by
  rw [(base_both 0).2, supportBand, slope_first]
  exact (mul_le_mul_of_nonneg_right first_integral (by positivity : 0 ≤ 2 * π)).trans
    (le_of_eq (by ring))

lemma tail_cost (n : ℕ) :
    (∫ x, piece (n+1) x ^ 2) * (∫ x, deriv (piece (n+1)) x ^ 2)
      ≤ 5 / (2 * π) ^ 2 * (1 / 36) ^ n := by
  rw [(base_both (n+1)).2, supportBand, slope_tail]
  have hm : 0 ≤ 5 * (cut n)⁻¹ := mul_nonneg (by norm_num) (inv_nonneg.mpr (cut_pos n).le)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (tail_integral n) (by norm_num : (0:ℝ) ≤ 2)) hm).trans ?_
  apply le_of_eq
  rw [show (1 / 36 : ℝ)^n = ((6:ℝ)^n)⁻¹ ^ 2 by
    rw [one_div,inv_pow,inv_pow,← pow_mul, mul_comm n, pow_mul]
    norm_num]
  unfold cut
  field_simp

/-- The exact H4 of the harmonic-analytic reduction. -/
theorem kernel_series : ChordRoot.H4 := by
  let U := fun n => Real.sqrt (∫ x, piece n x ^ 2)
  let V := fun n => Real.sqrt (∫ x, deriv (piece n) x ^ 2)
  have hu (n : ℕ) : U n ^ 2 = ∫ x, piece n x ^ 2 := Real.sq_sqrt (piece_sq_pos n).le
  have hv (n : ℕ) : V n ^ 2 = ∫ x, deriv (piece n) x ^ 2 := Real.sq_sqrt (slope_sq_pos n).le
  refine ⟨piece,U,V,?_,piece_sum,?_,?_,?_⟩
  · exact fun n => ⟨piece_c1 n,piece_zero n,piece_pos n,piece_even n,
      (base_both n).1,(slope_both n).1⟩
  · exact fun n => ⟨Real.sqrt_pos.mpr (piece_sq_pos n),Real.sqrt_pos.mpr (slope_sq_pos n),
      (hu n).symm,(hv n).symm⟩
  · rw [mul_pow,hu,hv]
    exact first_cost
  · intro n
    rw [mul_pow,hu,hv]
    exact tail_cost n

end ChordProof

end

/- ## Transfer to the Euclidean plane and positively oriented triangles -/

open MeasureTheory Affine EuclideanGeometry Set
open scoped ENNReal EuclideanGeometry ProbabilityTheory
namespace ChordRoot

-- Credit for point_witness and the measure-preserving coordinates: @Katsurado.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eb1c4abdfbac3372d7e23de18616233890cc6205/reductions/Erdos352.erdos_352.R2.lean
-- That file in turn credits the Grid352 proof in Erdos352.erdos_352.R1.H1.R1.H3.
lemma point_witness {A : Set ℝ²} (p q r : ℝ × ℝ) :
    let φ := fun (p : (ℝ × ℝ)) => WithLp.toLp 2 ![p.1,p.2]
    let D := fun (p q r : (ℝ × ℝ)) => (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
    φ p ∈ A → φ q ∈ A → φ r ∈ A → D p q r = 2 →
    ∃ t : Affine.Triangle ℝ ℝ², (∀ i : Fin 3, t.points i ∈ A) ∧
      triangle_area (t.points 0) (t.points 1) (t.points 2) = 1 := by
  dsimp only
  let φ := fun (p : (ℝ × ℝ)) => WithLp.toLp 2 ![p.1,p.2]
  let D := fun (p q r : (ℝ × ℝ)) => (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  intro hp hq hr hd
  have coord (a b c : ℝ × ℝ) : triangle_area (φ a) (φ b) (φ c) = D a b c/2 := by
    rw [triangle_area_eq_det,Matrix.det_fin_three]
    change (a.1*b.2*1-a.1*c.2*1-b.1*a.2*1+b.1*c.2*1+c.1*a.2*1-c.1*b.2*1)/2 = _
    dsimp [D]; ring
  have ai : AffineIndependent ℝ ![φ p,φ q,φ r] := by
    apply affineIndependent_iff_not_collinear_set.mpr
    intro col
    obtain ⟨w,hw⟩ := (collinear_iff_of_mem (p₀ := φ p)
      (by simp : φ p ∈ ({φ p,φ q,φ r}:Set ℝ²))).mp col
    obtain ⟨k,hk⟩ := hw (φ q) (by simp)
    obtain ⟨l,hl⟩ := hw (φ r) (by simp)
    have hz : triangle_area (φ q) (φ r) (φ p) = 0 := by unfold triangle_area; rw [hk,hl]; simp
    rw [coord] at hz
    change D p q r = 2 at hd
    have cyc : D q r p = D p q r := by dsimp [D]; ring
    rw [cyc,hd] at hz
    norm_num at hz
  refine ⟨⟨![φ p,φ q,φ r],ai⟩,?_,?_⟩
  · intro i
    fin_cases i
    · exact hp
    · exact hq
    · exact hr
  · change triangle_area (φ p) (φ q) (φ r) = 1
    change D p q r = 2 at hd
    rw [coord,hd]; norm_num

end ChordRoot

theorem OMA.solution : type_of% @Erdos352.erdos_352 := by
  refine ⟨74,by norm_num,?_⟩
  intro A meas large
  let φ := fun (p : ℝ × ℝ) => WithLp.toLp 2 ![p.1,p.2]
  have mp : MeasurePreserving φ volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  have big : ENNReal.ofReal (220/3:ℝ) < volume (φ ⁻¹' A) := by
    rw [mp.measure_preimage meas.nullMeasurableSet]
    apply EReal.coe_ennreal_lt_coe_ennreal_iff.mp
    rw [EReal.coe_ennreal_ofReal,max_eq_left (by norm_num : (0:ℝ) ≤ 220/3)]
    exact (EReal.coe_lt_coe_iff.mpr (by norm_num : (220/3:ℝ) < 74)).trans_le large
  obtain ⟨p,hp,q,hq,r,hr,he⟩ := ChordRoot.main ChordProof.polar_identity
    ChordProof.cosine_expansion ChordProof.weighted_estimate ChordProof.kernel_series
    (φ ⁻¹' A) (mp.measurable meas) big
  have hd : |ChordRoot.cross p q r| = 2 := by linarith
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 2)).mp hd with h|h
  · apply ChordRoot.point_witness p q r hp hq hr
    unfold ChordRoot.cross at h
    linarith
  · apply ChordRoot.point_witness p r q hp hr hq
    unfold ChordRoot.cross at h
    linarith
