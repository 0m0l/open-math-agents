import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1_H2_R1
import Mathlib

/-! Equilibrium comparison for one negative charge at the origin and a finite family of positive sites. -/

namespace OMA.MaxwellApollonius

noncomputable def separatorScalar (r l p : ℝ) : ℝ :=
  r ^ 3 * l ^ 3 - 1 + (3 * r ^ 3 / (r ^ 3 - 1)) * (l ^ 3 - 1) * p

theorem separatorScalar_ratio_one (r p : ℝ) (hr : 1 < r) :
    0 < separatorScalar r 1 p := by
  simp [separatorScalar]
  nlinarith [mul_pos (sub_pos.mpr hr) (show 0 < r ^ 2 + r + 1 by
    nlinarith)]

theorem separatorScalar_ratio_inv (r p : ℝ) (hr : 1 < r) (hp : p < 0) :
    0 < separatorScalar r r⁻¹ p := by
  have hr0 : r ≠ 0 := by linarith
  have hden : r ^ 3 - 1 ≠ 0 := by
    have hpos : 0 < (r - 1) * (r ^ 2 + r + 1) :=
      mul_pos (sub_pos.mpr hr) (by nlinarith)
    nlinarith
  have heq : separatorScalar r r⁻¹ p = -3 * p := by
    unfold separatorScalar
    field_simp
    ring
  rw [heq]
  linarith

theorem separatorScalar_factor (r l : ℝ) (hr : 1 < r) :
    r ^ 3 * l ^ 3 - 1 -
        (3 * r ^ 3 / (r ^ 2 + r + 1)) * (l ^ 2 + l + 1) * (l - r⁻¹) =
      (r ^ 3 * (r - 1) / (r ^ 2 + r + 1)) *
        (l - r⁻¹) ^ 2 * ((r + 2) * l + (2 * r + 1) / r) := by
  have hr0 : r ≠ 0 := by linarith
  have hden : r ^ 2 + r + 1 ≠ 0 := by nlinarith
  field_simp
  ring

theorem separatorScalar_pos_of_lower (r l u p : ℝ)
    (hr : 1 < r) (hl : 0 ≤ l) (hne : l ≠ r⁻¹) (hu : u ≤ 1)
    (hbound : r ^ 3 * l ^ 3 - 1 -
        (3 * r ^ 3 / (r ^ 3 - 1)) * (l ^ 2 + l + 1) / (l + 1) *
          (-(l - r) * (l - r⁻¹) + u * r * (l - r⁻¹) ^ 2) ≤
        separatorScalar r l p) :
    0 < separatorScalar r l p := by
  have hrpos : 0 < r := by linarith
  have hr0 : r ≠ 0 := ne_of_gt hrpos
  have hsmall : 0 < r ^ 2 + r + 1 := by nlinarith
  have hlarge : 0 < r ^ 3 - 1 := by
    have hpos := mul_pos (sub_pos.mpr hr) hsmall
    nlinarith
  have hleg : 0 < l + 1 := by linarith
  have hcoef : 0 ≤ (3 * r ^ 3 / (r ^ 3 - 1)) * (l ^ 2 + l + 1) / (l + 1) := by
    positivity
  have hbr : -(l - r) * (l - r⁻¹) + u * r * (l - r⁻¹) ^ 2 ≤
      -(l - r) * (l - r⁻¹) + r * (l - r⁻¹) ^ 2 := by
    apply add_le_add_right
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right hu
      (show 0 ≤ r * (l - r⁻¹) ^ 2 by positivity)
  have hbr_eq : -(l - r) * (l - r⁻¹) + r * (l - r⁻¹) ^ 2 =
      (r - 1) * (l - r⁻¹) * (l + 1) := by
    field_simp
    ring
  have hco_eq : (3 * r ^ 3 / (r ^ 3 - 1)) * (l ^ 2 + l + 1) / (l + 1) *
      ((r - 1) * (l - r⁻¹) * (l + 1)) =
      (3 * r ^ 3 / (r ^ 2 + r + 1)) * (l ^ 2 + l + 1) * (l - r⁻¹) := by
    have hlarge_eq : r ^ 3 - 1 = (r - 1) * (r ^ 2 + r + 1) := by ring
    rw [hlarge_eq]
    field_simp [ne_of_gt (sub_pos.mpr hr)]
  have hbound' := hbound.trans' (sub_le_sub_left (mul_le_mul_of_nonneg_left hbr hcoef) _)
  rw [hbr_eq, hco_eq, separatorScalar_factor r l hr] at hbound'
  apply lt_of_lt_of_le _ hbound'
  exact mul_pos (mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
    (add_pos_of_nonneg_of_pos (by positivity) (by positivity))

end OMA.MaxwellApollonius

namespace OMA.MaxwellApolloniusGeometry

open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Clearing the radius of an Apollonius sphere before applying Cauchy--Schwarz. -/
theorem ratio_norm (A B : E) (l : ℝ) (hl : 0 ≤ l) (hr : ‖A‖ = l * ‖B‖) :
    ‖A - (l ^ 2) • B‖ = l * ‖A - B‖ := by
  have hi : ‖A - (l ^ 2) • B‖^2 - l^2 * ‖A - B‖^2 =
      (1-l^2)*(‖A‖^2-l^2*‖B‖^2) := by
    simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg l),
      real_inner_smul_right]
    ring
  rw [hr] at hi
  nlinarith [norm_nonneg (A - (l^2) • B), mul_nonneg hl (norm_nonneg (A-B)),
    sq_nonneg (‖A - (l^2) • B‖ - l * ‖A-B‖)]

theorem ratio_support (a x y d : E) (l : ℝ) (hl : 0 ≤ l)
    (hr : ‖a-x‖ = l * ‖a-y‖) :
    (1-l^2) * ⟪d,a⟫ ≤ ⟪d,x⟫ - l^2 * ⟪d,y⟫ + l * ‖d‖ * ‖x-y‖ := by
  have he := ratio_norm (a-x) (a-y) l hl hr
  have hv : a-x-(a-y) = -(x-y) := by abel
  rw [hv, norm_neg] at he
  have hh := real_inner_le_norm d ((a-x) - (l^2) • (a-y))
  rw [he] at hh
  simp only [inner_sub_right, real_inner_smul_right] at hh
  linarith


theorem ratio_support_normalized (a x y : E) (r l : ℝ) (hr : 1 < r) (hl : 0 ≤ l)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = r) (hratio : ‖a-x‖ = l * ‖a-y‖) :
    let d := (r^2)⁻¹ • y - x
    (1-l^2)*⟪d,a⟫ ≤ -(l-r)*(l-r⁻¹) +
      (⟪x,y⟫ / r)*r*(l-r⁻¹)^2 := by
  dsimp only
  let d := (r^2)⁻¹ • y - x
  have hrpos : 0 < r := by linarith
  have hr0 := ne_of_gt hrpos
  have hd : r * ‖d‖ = ‖x-y‖ := by
    have he : r^2 * ‖d‖^2 = ‖x-y‖^2 := by
      simp only [d, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (sq_nonneg r)), real_inner_smul_left,
        real_inner_comm y x, hx, hy]
      field_simp
    nlinarith [mul_nonneg hrpos.le (norm_nonneg d), norm_nonneg (x-y),
      sq_nonneg (r*‖d‖ - ‖x-y‖)]
  have hh := ratio_support a x y d l hl hratio
  have he : ⟪d,x⟫ - l^2*⟪d,y⟫ + l*‖d‖*‖x-y‖ =
      -(l-r)*(l-r⁻¹)+(⟪x,y⟫ / r)*r*(l-r⁻¹)^2 := by
    rw [show ‖d‖ = ‖x-y‖/r by apply (eq_div_iff hr0).2; linarith [hd]]
    rw [show l*(‖x-y‖/r)*‖x-y‖ = (l/r)*‖x-y‖^2 by ring]
    simp only [d, norm_sub_sq_real, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm y x, hx, hy]
    field_simp
    ring
  exact he ▸ hh

theorem inverse_ratio_negative (a x y : E) (r : ℝ) (hr : 1 < r)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = r) (ha : a ≠ 0)
    (hratio : ‖a-x‖ = r⁻¹ * ‖a-y‖) : ⟪(r^2)⁻¹ • y-x,a⟫ < 0 := by
  have hrpos : 0 < r := by linarith
  have hr0 := ne_of_gt hrpos
  have hsq := congrArg (fun z : ℝ => z^2) hratio
  simp only [mul_pow, inv_pow, norm_sub_sq_real, hx, hy, one_pow] at hsq
  rw [inner_sub_left, real_inner_smul_left, real_inner_comm a y, real_inner_comm a x]
  have he : 2 * ((r^2)⁻¹ * ⟪a,y⟫ - ⟪a,x⟫) = ((r^2)⁻¹-1)*‖a‖^2 := by
    field_simp at hsq ⊢
    linarith
  have hpow : 1 < r^2 := by nlinarith [sq_nonneg (r-1)]
  have hlt : (r^2)⁻¹ < 1 := (inv_lt_one₀ (by positivity)).2 hpow
  linarith [mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (sq_pos_of_pos (norm_pos_iff.mpr ha))]


open OMA.MaxwellApollonius

/-- Strict separating functional for a positive site and two target points of distinct radii. -/
theorem separator_pos (a x y : E) (r : ℝ) (hr : 1 < r)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = r) (ha : a ≠ 0) (hay : a ≠ y) :
    0 < separatorScalar r (‖a-x‖ / ‖a-y‖) ⟪(r^2)⁻¹ • y - x,a⟫ := by
  let l := ‖a-x‖ / ‖a-y‖
  let p := ⟪(r^2)⁻¹ • y - x,a⟫
  change 0 < separatorScalar r l p
  have hl : 0 ≤ l := by dsimp [l]; positivity
  have hd := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hay)
  have hratio : ‖a-x‖ = l * ‖a-y‖ := by dsimp [l]; field_simp
  by_cases hi : l = r⁻¹
  · rw [hi] at hratio ⊢
    exact separatorScalar_ratio_inv r p hr (inverse_ratio_negative a x y r hr hx hy ha hratio)
  let u := ⟪x,y⟫ / r
  have hrpos : 0 < r := by linarith
  have hu : u ≤ 1 := by
    apply (div_le_iff₀ hrpos).2
    simpa only [hx, hy, one_mul] using real_inner_le_norm x y
  apply separatorScalar_pos_of_lower r l u p hr hl hi hu
  have hs := ratio_support_normalized a x y r l hr hl hx hy hratio
  change (1-l^2)*p ≤ -(l-r)*(l-r⁻¹)+u*r*(l-r⁻¹)^2 at hs
  have hm : 0 ≤ (3*r^3/(r^3-1))*(l^2+l+1)/(l+1) := by
    have hr3 : 0 < r^3-1 := by nlinarith [mul_pos (sub_pos.mpr hr) (show 0 < r^2+r+1 by positivity)]
    positivity
  have he : ((3*r^3/(r^3-1))*(l^2+l+1)/(l+1))*((1-l^2)*p) =
      -(3*r^3/(r^3-1))*(l^3-1)*p := by
    generalize 3*r^3/(r^3-1) = c
    field_simp [show l+1 ≠ 0 by linarith] <;> ring
  have hh := mul_le_mul_of_nonneg_left hs hm
  rw [he] at hh
  unfold separatorScalar
  linarith


end OMA.MaxwellApolloniusGeometry

namespace OMA.MaxwellMinorityComparison

open scoped BigOperators

/-- Sum the pointwise site comparison against normalized equilibrium weights. -/
theorem sum_site_comparison {ι : Type*} [Fintype ι]
    (w T p : ι → ℝ) (K c Lx Ly px py : ℝ)
    (hmassX : ∑ i, w i = Lx + c)
    (hmassY : ∑ i, T i * w i = Ly + c)
    (hmomentX : ∑ i, w i * p i = Lx * px)
    (hmomentY : ∑ i, (T i * w i) * p i = Ly * py) :
    ∑ i, w i * (T i - 1 + (T i - K) * p i) =
      (1 + py) * Ly - (1 + K * px) * Lx := by
  calc
    _ = ∑ i, (T i * w i - w i + ((T i * w i) * p i - K * (w i * p i))) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = (∑ i, T i * w i) - (∑ i, w i) +
          ((∑ i, (T i * w i) * p i) - K * (∑ i, w i * p i)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = _ := by
      rw [hmassX, hmassY, hmomentX, hmomentY]
      ring

/-- A strict site comparison and the mass and moment identities exclude two
equilibria with nonpositive normalized multiplier. -/
theorem not_both_nonpos {ι : Type*} [Fintype ι] [Nonempty ι]
    (w T p : ι → ℝ) (K c Lx Ly px py : ℝ)
    (hmassX : ∑ i, w i = Lx + c)
    (hmassY : ∑ i, T i * w i = Ly + c)
    (hmomentX : ∑ i, w i * p i = Lx * px)
    (hmomentY : ∑ i, (T i * w i) * p i = Ly * py)
    (hw : ∀ i, 0 < w i)
    (hsite : ∀ i, 0 < T i - 1 + (T i - K) * p i)
    (hA : 0 < 1 + py) (hB : 1 + K * px < 0) :
    ¬ (Lx ≤ 0 ∧ Ly ≤ 0) := by
  rintro ⟨hx, hy⟩
  have hsum : 0 < ∑ i, w i * (T i - 1 + (T i - K) * p i) :=
    Finset.sum_pos (fun i _ => mul_pos (hw i) (hsite i)) Finset.univ_nonempty
  rw [sum_site_comparison w T p K c Lx Ly px py hmassX hmassY hmomentX hmomentY]
    at hsum
  exact (not_lt_of_ge
    (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos hA.le hy).trans
      (mul_nonneg_of_nonpos_of_nonpos hB.le hx)))) hsum

/-- The scalar step of the equal-radius comparison. -/
theorem eq_zero_of_nonpos_of_equal_radius_comparison (Lx Ly δ : ℝ)
    (hx : Lx ≤ 0) (hy : Ly ≤ 0) (hδ : 0 < δ)
    (hconvex : 0 ≤ (Lx + Ly) * δ) : Lx = 0 ∧ Ly = 0 := by
  have hsum_nonneg : 0 ≤ Lx + Ly := by
    by_contra! h
    exact (not_lt_of_ge hconvex) (mul_neg_of_neg_of_pos h hδ)
  exact ⟨le_antisymm hx (by
    calc
      0 ≤ Lx + Ly := hsum_nonneg
      _ ≤ Lx := by simpa using add_le_add_left hy Lx),
    le_antisymm hy (by
      calc
        0 ≤ Lx + Ly := hsum_nonneg
        _ ≤ Ly := by simpa using add_le_add_right hx Ly)⟩


end OMA.MaxwellMinorityComparison

open scoped BigOperators RealInnerProductSpace

namespace OMA.MaxwellMinorityPhysical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

/-- The scalar sum of the signed inverse-cube strengths. -/
noncomputable def signedSum (q : ι → ℝ) (a : ι → E) (c : ℝ) (z : E) : ℝ :=
  (∑ i, q i / ‖z - a i‖ ^ 3) - c / ‖z‖ ^ 3

/-- The force with the single negative charge at the origin. -/
noncomputable def force (q : ι → ℝ) (a : ι → E) (c : ℝ) (z : E) : E :=
  (∑ i, (q i / ‖z - a i‖ ^ 3) • (z - a i)) - (c / ‖z‖ ^ 3) • z

private theorem normalized_moment (q : ι → ℝ) (a : ι → E) (c : ℝ) (z : E)
    (hz : z ≠ 0) (hF : force q a c z = 0) :
    (∑ i, (‖z‖ ^ 3 * (q i / ‖z - a i‖ ^ 3))) = ‖z‖ ^ 3 * signedSum q a c z + c ∧
    (∑ i, (‖z‖ ^ 3 * (q i / ‖z - a i‖ ^ 3)) • a i) =
      (‖z‖ ^ 3 * signedSum q a c z) • z := by
  have hzero : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  constructor
  · rw [← Finset.mul_sum]
    unfold signedSum
    field_simp
    ring
  · unfold force at hF
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      sub_eq_zero] at hF
    have hMoment :
        (∑ i, (q i / ‖z - a i‖ ^ 3) • a i) = signedSum q a c z • z := by
      unfold signedSum
      rw [sub_smul, ← hF]
      abel
    rw [← smul_smul, ← hMoment, Finset.smul_sum]
    simp only [smul_smul]

private theorem projected_moment (w : ι → ℝ) (a : ι → E) (z d : E) (L k s : ℝ)
    (h : (∑ i, w i • a i) = L • z) :
    (∑ i, w i * (k * ⟪d, s • a i⟫)) = L * (k * ⟪d, s • z⟫) := by
  have hp := congrArg (fun v : E => k * ⟪d, s • v⟫) h
  simp only [Finset.smul_sum, inner_sum, real_inner_smul_right, smul_smul,
    Finset.mul_sum] at hp
  simp only [real_inner_smul_right]
  calc
    _ = ∑ i, k * (s * w i * ⟪d, a i⟫) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = k * (s * L * ⟪d, z⟫) := hp
    _ = _ := by ring

private theorem coefficient_signs (X Y : E) (r : ℝ)
    (hr : 1 < r) (hX : ‖X‖ = 1) (hY : ‖Y‖ = r) :
    let d := (r ^ 2)⁻¹ • Y - X
    let k := 3 / (r ^ 3 - 1)
    0 < 1 + k * ⟪d,Y⟫ ∧ 1 + r ^ 3 * (k * ⟪d,X⟫) < 0 := by
  dsimp
  have hr0 : 0 < r := by linarith
  have hden : 0 < r ^ 3 - 1 := by nlinarith [mul_pos (sub_pos.mpr hr) (show 0 < r ^ 2 + r + 1 by nlinarith)]
  have hu : ⟪X,Y⟫ ≤ r := by simpa [hX, hY] using real_inner_le_norm X Y
  have hdy : ⟪(r ^ 2)⁻¹ • Y - X,Y⟫ = 1 - ⟪X,Y⟫ := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hY]
    rw [inv_mul_cancel₀ (pow_ne_zero _ hr0.ne')]
  have hdx : ⟪(r ^ 2)⁻¹ • Y - X,X⟫ = (r ^ 2)⁻¹ * ⟪X,Y⟫ - 1 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hX,
      real_inner_comm Y X]
    ring
  rw [hdy, hdx]
  constructor
  · have hA : 0 < (r ^ 3 + 2 - 3 * ⟪X,Y⟫) / (r ^ 3 - 1) := by
      apply div_pos _ hden
      have hfactor : 0 < (r - 1) ^ 2 * (r + 2) :=
        mul_pos (pow_pos (sub_pos.mpr hr) _) (by linarith)
      nlinarith
    convert hA using 1
    field_simp
    ring
  · have hB : (3 * r * ⟪X,Y⟫ - 2 * r ^ 3 - 1) / (r ^ 3 - 1) < 0 := by
      apply div_neg_of_neg_of_pos _ hden
      have hfactor : 0 < (r - 1) ^ 2 * (2 * r + 1) :=
        mul_pos (pow_pos (sub_pos.mpr hr) _) (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hu hr0.le]
    convert hB using 1
    field_simp
    ring

variable [Nonempty ι]

private theorem ordered_comparison (q : ι → ℝ) (a : ι → E) (c : ℝ) (x y : E)
    (hq : ∀ i, 0 < q i) (ha : ∀ i, a i ≠ 0)
    (hx : x ≠ 0) (hxy : ‖x‖ < ‖y‖)
    (hxa : ∀ i, x ≠ a i) (hya : ∀ i, y ≠ a i)
    (hFx : force q a c x = 0) (hFy : force q a c y = 0)
    (hSx : signedSum q a c x ≤ 0) (hSy : signedSum q a c y ≤ 0)
    (separator : ∀ (X Y a : E) (r : ℝ), 1 < r → ‖X‖ = 1 → ‖Y‖ = r →
      a ≠ 0 → a ≠ X → a ≠ Y →
      let t := r ^ 3 * (‖a - X‖ / ‖a - Y‖) ^ 3
      0 < t - 1 + (t - r ^ 3) *
        (3 / (r ^ 3 - 1) * ⟪(r ^ 2)⁻¹ • Y - X,a⟫)) : False := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hypos : 0 < ‖y‖ := hxpos.trans hxy
  let s : ℝ := ‖x‖⁻¹
  let X : E := s • x
  let Y : E := s • y
  let r : ℝ := ‖y‖ / ‖x‖
  let d : E := (r ^ 2)⁻¹ • Y - X
  let k : ℝ := 3 / (r ^ 3 - 1)
  let W (i : ι) : ℝ := ‖x‖ ^ 3 * (q i / ‖x - a i‖ ^ 3)
  let V (i : ι) : ℝ := ‖y‖ ^ 3 * (q i / ‖y - a i‖ ^ 3)
  let T (i : ι) : ℝ := r ^ 3 * (‖x - a i‖ / ‖y - a i‖) ^ 3
  let p (i : ι) : ℝ := k * ⟪d, s • a i⟫
  let Lx := ‖x‖ ^ 3 * signedSum q a c x
  let Ly := ‖y‖ ^ 3 * signedSum q a c y
  have hs : 0 < s := inv_pos.mpr hxpos
  have hr : 1 < r := (lt_div_iff₀ hxpos).2 (by simpa using hxy)
  have hX : ‖X‖ = 1 := by
    dsimp [X, s]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, inv_mul_cancel₀ hxpos.ne']
  have hY : ‖Y‖ = r := by
    dsimp [Y, r]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, div_eq_mul_inv, mul_comm]
  have hrel (i : ι) : T i * W i = V i := by
    have hnx : ‖x - a i‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hxa i))
    have hny : ‖y - a i‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hya i))
    dsimp [T, W, V, r]
    field_simp
  have hsite (i : ι) : 0 < T i - 1 + (T i - r ^ 3) * p i := by
    have hn0 : s • a i ≠ 0 := smul_ne_zero hs.ne' (ha i)
    have hnx : s • a i ≠ X := by
      intro he
      apply hxa i
      exact (smul_right_injective E hs.ne' he).symm
    have hny : s • a i ≠ Y := by
      intro he
      apply hya i
      exact (smul_right_injective E hs.ne' he).symm
    have hratio : ‖s • a i - X‖ / ‖s • a i - Y‖ = ‖x - a i‖ / ‖y - a i‖ := by
      change ‖s • a i - s • x‖ / ‖s • a i - s • y‖ = _
      rw [← smul_sub, ← smul_sub, norm_smul, norm_smul, norm_sub_rev (a i) x,
        norm_sub_rev (a i) y, mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hs.ne')]
    have hh := separator X Y (s • a i) r hr hX hY hn0 hnx hny
    dsimp at hh
    rw [hratio] at hh
    exact hh
  obtain ⟨hmx, hMx⟩ := normalized_moment q a c x hx hFx
  obtain ⟨hmy, hMy⟩ := normalized_moment q a c y (norm_pos_iff.mp hypos) hFy
  have hmassY : ∑ i, T i * W i = Ly + c := by simpa only [hrel] using hmy
  have hmomentY : ∑ i, (T i * W i) * p i = Ly * (k * ⟪d,Y⟫) := by
    simpa only [hrel] using projected_moment V a y d Ly k s hMy
  obtain ⟨hA, hB⟩ := coefficient_signs X Y r hr hX hY
  apply (OMA.MaxwellMinorityComparison.not_both_nonpos W T p (r ^ 3) c Lx Ly
    (k * ⟪d,X⟫) (k * ⟪d,Y⟫) hmx hmassY
    (projected_moment W a x d Lx k s hMx) hmomentY
    (fun i => mul_pos (pow_pos hxpos _) (div_pos (hq i)
      (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hxa i))) _))) hsite hA hB)
  exact ⟨mul_nonpos_of_nonneg_of_nonpos (by positivity) hSx,
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hSy⟩

/-- Two distinct-radius equilibria cannot both be dominated by the minority
charge, including equality in the signed inverse-cube sum. -/
theorem not_both_nonpos_of_distinct_norms (q : ι → ℝ) (a : ι → E) (c : ℝ) (x y : E)
    (hq : ∀ i, 0 < q i) (ha : ∀ i, a i ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : ‖x‖ ≠ ‖y‖)
    (hxa : ∀ i, x ≠ a i) (hya : ∀ i, y ≠ a i)
    (hFx : force q a c x = 0) (hFy : force q a c y = 0)
    (hSx : signedSum q a c x ≤ 0) (hSy : signedSum q a c y ≤ 0) : False := by
  have separator : ∀ (X Y a : E) (r : ℝ), 1 < r → ‖X‖ = 1 → ‖Y‖ = r →
      a ≠ 0 → a ≠ X → a ≠ Y →
      let t := r ^ 3 * (‖a - X‖ / ‖a - Y‖) ^ 3
      0 < t - 1 + (t - r ^ 3) *
        (3 / (r ^ 3 - 1) * ⟪(r ^ 2)⁻¹ • Y - X,a⟫) := by
    intro X Y site r hr hX hY h0 _ hsiteY
    have hp := OMA.MaxwellApolloniusGeometry.separator_pos site X Y r hr hX hY h0 hsiteY
    unfold OMA.MaxwellApollonius.separatorScalar at hp
    dsimp
    convert hp using 1
    ring
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact ordered_comparison q a c x y hq ha hx hlt hxa hya hFx hFy hSx hSy separator
  · exact ordered_comparison q a c y x hq ha hy hgt hya hxa hFy hFx hSy hSx separator



end OMA.MaxwellMinorityPhysical

namespace OMA.MaxwellMinorityPhysical

open scoped BigOperators InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

theorem equal_radius (q : ι → ℝ) (a : ι → E) (c : ℝ) (x y : E)
    (hq : ∀ i, 0 < q i) (hxy : x ≠ y) (hr : ‖x‖ = ‖y‖)
    (hxa : ∀ i, x ≠ a i) (hya : ∀ i, y ≠ a i)
    (hFx : force q a c x = 0) (hFy : force q a c y = 0)
    (hSx : signedSum q a c x ≤ 0) (hSy : signedSum q a c y ≤ 0) :
    signedSum q a c x = 0 ∧ signedSum q a c y = 0 ∧
      ∀ i, ⟪a i, x - y⟫_ℝ = 0 := by
  let w (z : E) (i : ι) : ℝ := q i / ‖z - a i‖ ^ 3
  let S (z : E) : ℝ := signedSum q a c z
  let d := x - y
  let b (i : ι) : ℝ := ⟪a i, d⟫_ℝ
  have hm (z : E) (hF : force q a c z = 0) :
      (∑ i, w z i • a i) = S z • z := by
    unfold force at hF
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sub_eq_zero] at hF
    dsimp [S, signedSum, w]
    rw [sub_smul, ← hF]
    abel
  have hpStrict (i : ι) (hne : b i ≠ 0) : 0 < (w x i - w y i) * b i := by
    have hxpos : 0 < ‖x - a i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hxa i))
    have hypos : 0 < ‖y - a i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hya i))
    have hnorm : ‖y - a i‖ ^ 2 - ‖x - a i‖ ^ 2 = 2 * b i := by
      unfold b d
      rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right, hr,
        real_inner_comm (a i) x, real_inner_comm (a i) y]
      ring
    rcases lt_or_gt_of_ne hne with hi | hi
    · have hlt : ‖y - a i‖ < ‖x - a i‖ :=
        (sq_lt_sq₀ hypos.le hxpos.le).mp (by linarith)
      have hweights : w x i < w y i :=
        div_lt_div_of_pos_left (hq i) (pow_pos hypos _) (pow_lt_pow_left₀ hlt hypos.le (by decide))
      exact mul_pos_of_neg_of_neg (sub_neg.mpr hweights) hi
    · have hlt : ‖x - a i‖ < ‖y - a i‖ :=
        (sq_lt_sq₀ hxpos.le hypos.le).mp (by linarith)
      have hweights : w y i < w x i :=
        div_lt_div_of_pos_left (hq i) (pow_pos hxpos _) (pow_lt_pow_left₀ hlt hxpos.le (by decide))
      exact mul_pos (sub_pos.mpr hweights) hi
  have hp (i : ι) : 0 ≤ (w x i - w y i) * b i := by
    by_cases hi : b i = 0
    · simp [hi]
    · exact (hpStrict i hi).le
  have hd2 : 0 < ‖d‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) _
  have hxinner : ⟪x, d⟫_ℝ = ‖d‖ ^ 2 / 2 := by
    unfold d
    rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real, hr]
    ring
  have hyinner : ⟪y, d⟫_ℝ = -(‖d‖ ^ 2 / 2) := by
    unfold d
    rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real, hr, real_inner_comm y x]
    ring
  have hproj (z : E) (hF : force q a c z = 0) :
      (∑ i, w z i * b i) = S z * ⟪z, d⟫_ℝ := by
    have h := congrArg (fun v : E => ⟪v, d⟫_ℝ) (hm z hF)
    simpa only [sum_inner, real_inner_smul_left, b] using h
  have hsum : (∑ i, (w x i - w y i) * b i) = (S x + S y) * (‖d‖ ^ 2 / 2) := by
    simp only [sub_mul, Finset.sum_sub_distrib, hproj x hFx, hproj y hFy, hxinner, hyinner]
    ring
  have hnonneg := Finset.sum_nonneg (fun i (_ : i ∈ (Finset.univ : Finset ι)) => hp i)
  have hS : 0 ≤ S x + S y :=
    nonneg_of_mul_nonneg_left (hsum ▸ hnonneg) (by positivity)
  have hSx0 : S x = 0 := by dsimp [S] at hS ⊢; linarith
  have hSy0 : S y = 0 := by dsimp [S] at hS ⊢; linarith
  refine ⟨hSx0, hSy0, fun i => ?_⟩
  change b i = 0
  have hprod : (w x i - w y i) * b i = 0 := by
    have hle := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset ι)) => hp j)
      (Finset.mem_univ i)
    rw [hsum, hSx0, hSy0, add_zero, zero_mul] at hle
    exact le_antisymm hle (hp i)
  by_contra hne
  have hh := hpStrict i hne
  rw [hprod] at hh
  exact (lt_irrefl 0) hh

end OMA.MaxwellMinorityPhysical

namespace OMA.MaxwellMinorityPhysical

open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- In full spatial span, at most one equilibrium has nonpositive signed inverse-cube sum. -/
theorem unique_nonpositive_of_span_eq_top (q : ι → ℝ) (a : ι → E) (c : ℝ) (x y : E)
    (hq : ∀ i, 0 < q i) (ha : ∀ i, a i ≠ 0) (hspan : Submodule.span ℝ (Set.range a) = ⊤)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxa : ∀ i, x ≠ a i) (hya : ∀ i, y ≠ a i)
    (hFx : force q a c x = 0) (hFy : force q a c y = 0)
    (hSx : signedSum q a c x ≤ 0) (hSy : signedSum q a c y ≤ 0) : x = y := by
  by_contra hxy
  by_cases hr : ‖x‖ = ‖y‖
  · obtain ⟨_, _, horth⟩ := equal_radius q a c x y hq hxy hr hxa hya hFx hFy hSx hSy
    let V : Submodule ℝ E :=
      { carrier := {z | ⟪z,x-y⟫ = 0}
        zero_mem' := by simp
        add_mem' := by intro u v hu hv; exact (inner_add_left ..).trans (by rw [hu, hv, zero_add])
        smul_mem' := by intro k u hu; exact (real_inner_smul_left ..).trans (by rw [hu, mul_zero]) }
    have hle : Submodule.span ℝ (Set.range a) ≤ V := Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact horth i)
    have hm : x-y ∈ Submodule.span ℝ (Set.range a) := by rw [hspan]; trivial
    have hh : ⟪x-y,x-y⟫ = 0 := hle hm
    exact hxy (sub_eq_zero.mp (inner_self_eq_zero.mp hh))
  · exact not_both_nonpos_of_distinct_norms q a c x y hq ha hx hy hr hxa hya hFx hFy hSx hSy

end OMA.MaxwellMinorityPhysical

open scoped RealInnerProductSpace

namespace OMA.MaxwellMinorityPlanarGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A common sphere meets a set whose differences lie in a one-dimensional
submodule in at most two points. -/
theorem encard_le_two_of_norm_eq_of_sub_mem (K : Submodule ℝ E) (U : Set E)
    (hK : Module.finrank ℝ K ≤ 1)
    (hr : ∀ x ∈ U, ∀ y ∈ U, ‖x‖ = ‖y‖)
    (hd : ∀ x ∈ U, ∀ y ∈ U, x - y ∈ K) :
    U.encard ≤ 2 := by
  classical
  by_cases hU : U.Nonempty
  · obtain ⟨x, hx⟩ := hU
    obtain ⟨v, hv⟩ := (finrank_le_one_iff (K := ℝ) (V := K)).mp hK
    let S : EuclideanGeometry.Sphere E := ⟨0, ‖x‖⟩
    have hxS : x ∈ S := by simp [S, EuclideanGeometry.mem_sphere, dist_zero_right]
    have hsub : U ⊆ {x, S.secondInter x (v : E)} := by
      intro y hy
      obtain ⟨t, ht⟩ := hv ⟨y - x, hd y hy x hx⟩
      have hyt : t • (v : E) = y - x := congrArg Subtype.val ht
      have hline : y ∈ AffineSubspace.mk' x (ℝ ∙ (v : E)) := by
        rw [AffineSubspace.mem_mk', Submodule.mem_span_singleton]
        exact ⟨t, hyt⟩
      have hyS : y ∈ S := by
        simpa [S, EuclideanGeometry.mem_sphere, dist_zero_right] using hr y hy x hx
      exact Set.mem_insert_iff.mpr
        ((S.eq_or_eq_secondInter_of_mem_mk'_span_singleton_iff_mem hxS hline).mpr hyS)
    refine (Set.encard_le_encard hsub).trans ?_
    by_cases he : x = S.secondInter x (v : E)
    · simp [← he]
    · rw [Set.encard_pair he]
  · rw [Set.not_nonempty_iff_eq_empty.mp hU, Set.encard_empty]
    simp

end OMA.MaxwellMinorityPlanarGeometry

open scoped RealInnerProductSpace

namespace OMA.MaxwellMinorityPhysical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- If the positive sites span a subspace of codimension at most one, there
are at most two equilibria with nonpositive signed inverse-cube sum. -/
theorem encard_nonpos_roots_le_two (q : ι → ℝ) (a : ι → E) (c : ℝ)
    (hq : ∀ i, 0 < q i) (ha : ∀ i, a i ≠ 0)
    (hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range a))ᗮ ≤ 1) :
    {x : E | x ≠ 0 ∧ (∀ i, x ≠ a i) ∧ force q a c x = 0 ∧
      signedSum q a c x ≤ 0}.encard ≤ 2 := by
  apply OMA.MaxwellMinorityPlanarGeometry.encard_le_two_of_norm_eq_of_sub_mem
    (Submodule.span ℝ (Set.range a))ᗮ _ hspan
  · intro x hx y hy
    by_contra hne
    exact not_both_nonpos_of_distinct_norms q a c x y hq ha hx.1 hy.1 hne
      hx.2.1 hy.2.1 hx.2.2.1 hy.2.2.1 hx.2.2.2 hy.2.2.2
  · intro x hx y hy
    by_cases hxy : x = y
    · simp [hxy]
    · have hr : ‖x‖ = ‖y‖ := by
        by_contra hne
        exact not_both_nonpos_of_distinct_norms q a c x y hq ha hx.1 hy.1 hne
          hx.2.1 hy.2.1 hx.2.2.1 hy.2.2.1 hx.2.2.2 hy.2.2.2
      have ho := (equal_radius q a c x y hq hxy hr hx.2.1 hy.2.1
        hx.2.2.1 hy.2.2.1 hx.2.2.2 hy.2.2.2).2.2
      have hle : Submodule.span ℝ (Set.range a) ≤ (ℝ ∙ (x - y))ᗮ := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (ho i)
      exact (Submodule.mem_orthogonal _ _).mpr (fun v hv =>
        Submodule.inner_left_of_mem_orthogonal (Submodule.mem_span_singleton_self _) (hle hv))

end OMA.MaxwellMinorityPhysical

open scoped BigOperators

namespace OMA.MaxwellMinorityPhysical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem sum_away_add {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (j : ι) (f : ι → M) :
    (∑ i : {i // i ≠ j}, f i) + f j = ∑ i, f i := by
  have hs : (Finset.univ : Finset {i : ι // i ≠ j}) =
      (Finset.univ : Finset ι).subtype (fun i => i ≠ j) := by
    ext i
    simp
  have hf : ((Finset.univ : Finset ι).filter fun i => i ≠ j) =
      Finset.univ.erase j := by
    ext i
    simp [Finset.mem_erase]
  rw [hs, Finset.sum_subtype_eq_sum_filter, hf]
  exact Finset.sum_erase_add _ _ (Finset.mem_univ j)

theorem translated_balanced {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    (j : Fin n) (s : ℝ) (x : E)
    (hS : (∑ i, q i / ‖x - a i‖ ^ 3) = 0)
    (hM : (∑ i, (q i / ‖x - a i‖ ^ 3) • a i) = 0) :
    let qt (i : {i : Fin n // i ≠ j}) := s * q i
    let at' (i : {i : Fin n // i ≠ j}) := a i - a j
    let c := -(s * q j)
    signedSum qt at' c (x - a j) = 0 ∧ force qt at' c (x - a j) = 0 := by
  dsimp
  let w (i : Fin n) : ℝ := q i / ‖x - a i‖ ^ 3
  have hF : (∑ i, w i • (x - a i)) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    change (∑ i, w i) • x - (∑ i, w i • a i) = 0
    rw [show (∑ i, w i) = 0 from hS, show (∑ i, w i • a i) = 0 from hM]
    simp
  have hsub (i : Fin n) : x - a j - (a i - a j) = x - a i := by abel
  constructor
  · unfold signedSum
    simp only [hsub, neg_div, sub_neg_eq_add, mul_div_assoc]
    change (∑ i : {i : Fin n // i ≠ j}, s * w i) + s * w j = 0
    rw [sum_away_add j (fun i => s * w i), ← Finset.mul_sum]
    change s * (∑ i, q i / ‖x - a i‖ ^ 3) = 0
    rw [hS, mul_zero]
  · unfold force
    simp only [hsub, neg_div, neg_smul, sub_neg_eq_add, mul_div_assoc]
    change (∑ i : {i : Fin n // i ≠ j}, (s * w i) • (x - a i)) +
      (s * w j) • (x - a j) = 0
    rw [sum_away_add j (fun i => (s * w i) • (x - a i))]
    simp only [← smul_smul, ← Finset.smul_sum, hF, smul_zero]

omit [InnerProductSpace ℝ E] in
theorem no_balance_of_one_sign {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ) (a : Fin n → E)
    (x : E) (hxa : ∀ i, x ≠ a i)
    (hq : (∀ i, 0 < q i) ∨ (∀ i, q i < 0)) :
    (∑ i, q i / ‖x - a i‖ ^ 3) ≠ 0 := by
  have hp (i : Fin n) : 0 < ‖x - a i‖ ^ 3 :=
    pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hxa i))) _
  have hu : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rcases hq with hq | hq
  · exact (Finset.sum_pos (fun i _ => div_pos (hq i) (hp i)) hu).ne'
  · exact (Finset.sum_neg (fun i _ => div_neg_of_neg_of_pos (hq i) (hp i)) hu).ne

end OMA.MaxwellMinorityPhysical

namespace OMA.MaxwellMinorityPhysical



theorem translated_rank {n : ℕ} (a : Fin n → (EuclideanSpace ℝ (Fin 3))) (j : Fin n)
    (hnc : ¬ Collinear ℝ (Set.range a)) :
    let V := Submodule.span ℝ (Set.range fun i : {i : Fin n // i ≠ j} => a i - a j)
    Module.finrank ℝ Vᗮ ≤ 1 ∧ Nonempty {i : Fin n // i ≠ j} := by
  let V := Submodule.span ℝ (Set.range fun i : {i : Fin n // i ≠ j} => a i - a j)
  have hV : vectorSpan ℝ (Set.range a) = V :=
    vectorSpan_range_eq_span_range_vsub_right_ne ℝ a j
  have hd : ¬ Module.finrank ℝ V ≤ 1 := by
    rwa [collinear_iff_finrank_le_one, hV] at hnc
  have hrank := Submodule.finrank_add_finrank_orthogonal V
  rw [finrank_euclideanSpace_fin] at hrank
  change Module.finrank ℝ Vᗮ ≤ 1 ∧ Nonempty {i : Fin n // i ≠ j}
  refine ⟨by omega, ?_⟩
  by_contra hn
  have hE : Set.range (fun i : {i : Fin n // i ≠ j} => a i - a j) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨i, _⟩
    exact hn ⟨i⟩
  have hbot : V = ⊥ := by
    dsimp [V]
    rw [hE, Submodule.span_empty]
  rw [hbot] at hd
  simp at hd

end OMA.MaxwellMinorityPhysical

open scoped BigOperators Classical
open Arxiv.«2607.27197»

open OMA

theorem OMA.solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1_H2_R1.H1 := by
  classical
  intro n hn q a hi hq _ hcol _ hsmall
  let S := {x ∈ equilibria q a | x ∉ affineSpan ℝ (Set.range a) ∧
      (∑ j, q j / ‖x - a j‖^3) = 0 ∧
      (∑ j, (q j / ‖x - a j‖^3) • a j) = 0}
  change S.encard ≤ 2
  have hoff {x} (hx : x ∈ S) (i : Fin n) : x ≠ a i :=
    fun he => hx.1.1 ⟨i, he.symm⟩
  have hOneSign (hs : (∀ i, 0 < q i) ∨ (∀ i, q i < 0)) : S.encard ≤ 2 := by
    have hEmpty : S = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact MaxwellMinorityPhysical.no_balance_of_one_sign hn q a x (hoff hx) hs hx.2.2.1
    simp [hEmpty]
  have hMinor (j : Fin n) (s : ℝ) (hs : ∀ i : Fin n, i ≠ j → 0 < s * q i) :
      S.encard ≤ 2 := by
    obtain ⟨hrank, hNonempty⟩ := MaxwellMinorityPhysical.translated_rank a j hcol
    letI : Nonempty {i : Fin n // i ≠ j} := hNonempty
    let qt (i : {i : Fin n // i ≠ j}) := s * q i
    let at' (i : {i : Fin n // i ≠ j}) := a i - a j
    let c := -(s * q j)
    let U := {z | z ≠ 0 ∧ (∀ i, z ≠ at' i) ∧ MaxwellMinorityPhysical.force qt at' c z = 0 ∧
      MaxwellMinorityPhysical.signedSum qt at' c z ≤ 0}
    have hU : U.encard ≤ 2 :=
      MaxwellMinorityPhysical.encard_nonpos_roots_le_two qt at' c
        (fun i => hs i i.property) (fun i => sub_ne_zero.mpr (hi.ne i.property)) hrank
    have hMap : Set.MapsTo (fun x => x - a j) S U := by
      intro x hx
      obtain ⟨hSum, hForce⟩ := MaxwellMinorityPhysical.translated_balanced q a j s x hx.2.2.1 hx.2.2.2
      refine ⟨sub_ne_zero.mpr (hoff hx j), ?_, hForce, hSum.le⟩
      intro i he
      exact hoff hx i (sub_left_inj.mp he)
    have hInj : Set.InjOn (fun x => x - a j) S := by
      intro x _ y _ he
      exact sub_left_inj.mp he
    exact (Set.encard_le_encard_of_injOn hMap hInj).trans hU
  rcases hsmall with hp | hm
  · by_cases hpos : ∃ j, 0 < q j
    · obtain ⟨j, hj⟩ := hpos
      apply hMinor j (-1)
      intro i hij
      have hnpos : ¬ 0 < q i := by
        intro hiPos
        exact hij (Finset.card_le_one.mp hp i (by simp [hiPos]) j (by simp [hj]))
      have hneg := lt_of_le_of_ne (le_of_not_gt hnpos) (hq i)
      simpa using neg_pos.mpr hneg
    · apply hOneSign (Or.inr ?_)
      intro i
      exact lt_of_le_of_ne (le_of_not_gt (fun hiPos => hpos ⟨i, hiPos⟩)) (hq i)
  · by_cases hneg : ∃ j, q j < 0
    · obtain ⟨j, hj⟩ := hneg
      apply hMinor j 1
      intro i hij
      have hnneg : ¬ q i < 0 := by
        intro hiNeg
        exact hij (Finset.card_le_one.mp hm i (by simp [hiNeg]) j (by simp [hj]))
      have hpos := lt_of_le_of_ne (le_of_not_gt hnneg) (Ne.symm (hq i))
      simpa using hpos
    · apply hOneSign (Or.inl ?_)
      intro i
      exact lt_of_le_of_ne (le_of_not_gt (fun hiNeg => hneg ⟨i, hiNeg⟩)) (Ne.symm (hq i))
