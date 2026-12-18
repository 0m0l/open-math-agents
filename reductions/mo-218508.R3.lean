import OMAStatements.S_mo_218508

-- Credit: @yxchen-leo

/-!
A harmonic-analytic reduction of Erdős problem 352.

The four inputs are a polar identity, an expansion of an incidence discrepancy,
a weighted transform estimate, and one-dimensional bounds for a cosine kernel.
Neither an avoidance hypothesis nor a restriction on the size of K occurs in
any input. The signed chord coordinate d runs over the entire real line.

Paper arguments for the analytic inputs are on the Left to Solve board for
mo-218508, notes 2752965 and 2752966, with a different argument in 2752727
and 2752728. The use of X-ray transforms was motivated in part by the earlier
board note by @alinamuliak. This file is a reduction, leaving these inputs open.
-/

namespace OMA.R_mo_218508_R3

open Set Real MeasureTheory
open OMA.S_mo_218508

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
    (h : (u * v) ^ 2 ≤ 2 * π ^ 2 / 3) : u * v ≤ (161 / 100 : ℝ) ^ 2 := by
  apply (sq_le_sq₀ (by positivity : 0 ≤ u * v) (by positivity)).mp
  have hp : π ^ 2 ≤ (3.1416 : ℝ) ^ 2 := by gcongr; exact pi_lt_d4.le
  linarith only [h, hp]

private theorem remaining_band {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (i : ℕ)
    (h : (u * v) ^ 2 ≤ 5 / (2 * π) ^ 2 * (1 / 36) ^ i) :
    u * v ≤ ((3 / 5 : ℝ) * (41 / 100) ^ i) ^ 2 := by
  apply (sq_le_sq₀ (by positivity : 0 ≤ u * v) (by positivity)).mp
  refine h.trans ?_
  rw [← pow_mul, mul_pow (3/5 : ℝ), ← pow_mul, mul_comm i, pow_mul (41/100 : ℝ)]
  have hp : (3.14 : ℝ) ^ 2 ≤ π ^ 2 := by gcongr; exact pi_gt_d2.le
  exact mul_le_mul ((div_le_iff₀ (by positivity : 0 < (2 * π) ^ 2)).2
    (by norm_num; linarith)) (pow_le_pow_left₀ (by norm_num) (by norm_num) i)
      (by positivity) (by positivity)

private theorem test_bound {m j u v c : ℝ} (hm : 0 ≤ m) (hu : 0 < u) (hv : 0 < v)
    (hc : 0 ≤ c) (huv : u * v ≤ c ^ 2)
    (h : ∀ t : ℝ, 0 < t → 2 * t * j ^ 2 ≤
      5 * (4 * π) ^ 2 * m ^ 2 * (u ^ 2 + t ^ 2 * v ^ 2)) :
    j ≤ (2813 / 100 : ℝ) * m * c := by
  have h₁ : j ^ 2 ≤ 5 * (4 * π) ^ 2 * m ^ 2 * (u * v) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * (u / v))
    refine (h (u / v) (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  have hp : π ^ 2 ≤ (3.1416 : ℝ) ^ 2 := by gcongr; exact pi_lt_d4.le
  have hk : 5 * (4 * π) ^ 2 ≤ (2813 / 100 : ℝ) ^ 2 := by linarith
  by_cases hj : 0 ≤ j
  · apply (sq_le_sq₀ hj (by positivity)).mp
    rw [mul_pow, mul_pow]
    exact h₁.trans (mul_le_mul (mul_le_mul_of_nonneg_right hk (sq_nonneg m))
      huv (by positivity) (by positivity))
  · exact le_trans (le_of_not_ge hj) (by positivity)

private theorem sum_bound {m : ℝ} (hm : 0 ≤ m) (a : ℕ → ℝ)
    (hs : HasSum a (m ^ 2)) (h0 : a 0 ≤ (2813 / 100 : ℝ) * m * (161 / 100))
    (hi : ∀ i : ℕ, a (i+1) ≤ (2813 / 100 : ℝ) * m * ((3 / 5) * (41 / 100) ^ i)) :
    m ^ 2 ≤ 74 * m := by
  have ht := (hasSum_nat_add_iff' 1).mpr hs
  simp only [Finset.sum_range_one] at ht
  have he := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 41 / 100)
    (by norm_num : (41 : ℝ) / 100 < 1)
  have hh := hasSum_le hi ht ((he.mul_left (3/5)).mul_left ((2813/100) * m))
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

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_218508.main := by
  intro hpolar hexpand htest hseries
  refine ⟨74, by norm_num, ?_⟩
  intro A hA hvol
  obtain ⟨K, hKA, hK, hlarge⟩ := hA.exists_lt_isCompact hvol
  have hbig : 74 < volume.real K := by
    have h := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top
      (hK.measure_lt_top (μ := volume)).ne).mpr hlarge
    rwa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 74)] at h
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
      J (Φ i) ≤ (2813 / 100 : ℝ) * volume.real K * c := by
    obtain ⟨hu,hv,eu,ev⟩ := hnorm i
    obtain ⟨hd,hz,_,heven,hi,hi'⟩ := hreg i
    apply test_bound hM hu hv hc hb
    intro t ht
    rw [← eu, ← ev]
    exact htest K hK (Φ i) hd hz heven hi hi' t ht
  have hsmall : volume.real K ^ 2 ≤ 74 * volume.real K := by
    apply sum_bound hM (fun i => J (Φ i)) hsum
    · exact each 0 _ (by norm_num)
        (first_band (hnorm 0).1 (hnorm 0).2.1 hfirst)
    · intro i
      exact each (i+1) _ (by positivity)
        (remaining_band (hnorm (i+1)).1 (hnorm (i+1)).2.1 i (hrest i))
  nlinarith only [hbig,hsmall]

end OMA.R_mo_218508_R3
