import OMAStatements.S_mo_405094
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_mo_405094 Real Filter
open scoped Topology

namespace Slice405094

variable {V H : Type} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma smul_sq (t : ℝ) (x : H) : ‖t • x‖ ^ 2 = t ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

-- Absorb the coupling to the orthogonal complement into the gap using
-- the nonnegativity of a single squared norm.
private lemma coupling (p q : H) (l γ s m D : ℝ)
    (hg : 0 < γ) (hm : m ^ 2 ≤ 1)
    (hp : ‖p‖ ^ 2 ≤ l) (hq : ‖q‖ ^ 2 ≤ D) :
    -(2 * l / γ) * s ^ 2 ≤ γ / 2 * D + 2 * s * m * inner ℝ q p := by
  have h := sq_nonneg ‖γ • q + (2 * s * m) • p‖
  rw [norm_add_sq_real, smul_sq, smul_sq, real_inner_smul_left, real_inner_smul_right] at h
  have hm' : m ^ 2 * ‖p‖ ^ 2 ≤ l :=
    (mul_le_of_le_one_left (sq_nonneg _) hm).trans hp
  apply le_of_mul_le_mul_left _ hg
  have he : γ * (-(2 * l / γ) * s ^ 2) = -2 * l * s ^ 2 := by field_simp
  rw [he]
  linarith only [h, mul_le_mul_of_nonneg_left hm' (sq_nonneg s),
    mul_le_mul_of_nonneg_left hq (sq_nonneg γ)]

private lemma remainder (q m p D l γ s : ℝ)
    (hg : 0 < γ) (hs : |s| ≤ γ / 4)
    (hq : 0 ≤ q) (hm : 0 ≤ m) (hp : 0 ≤ p) (hD : 0 ≤ D)
    (hq' : q ≤ D) (hp' : p ≤ l) (hgap : l * m ≤ (1 - γ) * D) :
    γ / 2 * D ≤ D - l * m + s * (q - m * p) := by
  have hmp : m * p ≤ D := by
    calc
      _ ≤ m * l := mul_le_mul_of_nonneg_left hp' hm
      _ ≤ D := by nlinarith only [hgap, mul_nonneg hg.le hD]
  have hdiff : |q - m * p| ≤ D :=
    abs_le.mpr ⟨by linarith, by linarith [mul_nonneg hm hp]⟩
  have ht : |s * (q - m * p)| ≤ γ / 4 * D := by
    rw [abs_mul]
    exact mul_le_mul hs hdiff (abs_nonneg _) (by positivity)
  linarith only [hgap, (abs_le.mp ht).1, mul_nonneg hg.le hD]

private lemma trial_lower (M X Y : V →ₗ[ℝ] H) (u : V) {l γ s : ℝ}
    (hg : 0 < γ) (hs : |s| ≤ γ / 4) (hu : ‖M u‖ ^ 2 = 1)
    (heig : ∀ v, inner ℝ (X u) (X v) + inner ℝ (Y u) (Y v) = l * inner ℝ (M u) (M v))
    (hgap : ∀ v, inner ℝ (M u) (M v) = 0 →
      l * ‖M v‖ ^ 2 ≤ (1 - γ) * (‖X v‖ ^ 2 + ‖Y v‖ ^ 2))
    (v : V) (hv : ‖M v‖ ^ 2 = 1) :
    l + s * ‖Y u‖ ^ 2 - (2 * l / γ) * s ^ 2 ≤ ‖X v‖ ^ 2 + (1 + s) * ‖Y v‖ ^ 2 := by
  let m := inner ℝ (M u) (M v)
  let w := v - m • u
  let D := ‖X w‖ ^ 2 + ‖Y w‖ ^ 2
  have ho : inner ℝ (M u) (M w) = 0 := by
    dsimp [w]
    rw [map_sub, map_smul, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu, mul_one]
    exact sub_self _
  have hvw : v = w + m • u := (sub_add_cancel v (m • u)).symm
  have hm : ‖M w‖ ^ 2 + m ^ 2 = 1 := by
    rw [hvw, map_add, map_smul, norm_add_sq_real, real_inner_smul_right,
      real_inner_comm (M u) (M w), ho, smul_sq, hu] at hv
    linarith only [hv]
  have he : ‖X u‖ ^ 2 + ‖Y u‖ ^ 2 = l := by
    simpa [real_inner_self_eq_norm_sq, hu] using heig u
  have horth := heig w
  rw [ho, mul_zero, real_inner_comm (X w), real_inner_comm (Y w)] at horth
  have hq : ‖Y w‖ ^ 2 ≤ D := le_add_of_nonneg_left (sq_nonneg _)
  have hp : ‖Y u‖ ^ 2 ≤ l := by linarith [sq_nonneg ‖X u‖]
  have h₁ := coupling (Y u) (Y w) l γ s m D hg (by linarith [sq_nonneg ‖M w‖]) hp hq
  have h₂ := remainder _ _ _ D l γ s hg hs (sq_nonneg ‖Y w‖) (sq_nonneg ‖M w‖)
    (sq_nonneg ‖Y u‖) ((sq_nonneg _).trans hq) hq hp (hgap w ho)
  rw [hvw, map_add, map_add, map_smul, map_smul, norm_add_sq_real, norm_add_sq_real,
    real_inner_smul_right, real_inner_smul_right, smul_sq, smul_sq]
  dsimp only [D] at h₁ h₂
  linear_combination h₁ + h₂ - (m ^ 2) * he - (2 * m) * horth -
    (l + s * ‖Y u‖ ^ 2) * hm

private lemma estimate (M X Y : V →ₗ[ℝ] H) (u : V) {l γ s : ℝ}
    (hg : 0 < γ) (hs : |s| ≤ γ / 4) (hu : ‖M u‖ ^ 2 = 1)
    (heig : ∀ v, inner ℝ (X u) (X v) + inner ℝ (Y u) (Y v) = l * inner ℝ (M u) (M v))
    (hgap : ∀ v, inner ℝ (M u) (M v) = 0 →
      l * ‖M v‖ ^ 2 ≤ (1 - γ) * (‖X v‖ ^ 2 + ‖Y v‖ ^ 2)) :
    0 ≤ l + s * ‖Y u‖ ^ 2 - level M X Y s ∧
    l + s * ‖Y u‖ ^ 2 - level M X Y s ≤ (2 * l / γ) * s ^ 2 := by
  have he : ‖X u‖ ^ 2 + ‖Y u‖ ^ 2 = l := by
    simpa [real_inner_self_eq_norm_sq, hu] using heig u
  let S := {r | ∃ v : V, ‖M v‖ ^ 2 = 1 ∧ r = ‖X v‖ ^ 2 + (1 + s) * ‖Y v‖ ^ 2}
  have hm : l + s * ‖Y u‖ ^ 2 ∈ S := ⟨u, hu, by linarith⟩
  have hb : ∀ x ∈ S, l + s * ‖Y u‖ ^ 2 - (2 * l / γ) * s ^ 2 ≤ x := by
    rintro _ ⟨v, hv, rfl⟩
    exact trial_lower M X Y u hg hs hu heig hgap v hv
  have h₁ := csInf_le (s := S) ⟨_, hb⟩ hm
  have h₂ := le_csInf (s := S) ⟨_, hm⟩ hb
  change 0 ≤ _ - sInf S ∧ _ - sInf S ≤ _
  constructor <;> linarith only [h₁, h₂]

private lemma differentiate {f : ℝ → ℝ} {l d C γ : ℝ} (hg : 0 < γ)
    (h : ∀ s : ℝ, |s| ≤ γ / 4 → 0 ≤ l + s * d - f s ∧ l + s * d - f s ≤ C * s ^ 2) :
    f 0 = l ∧ HasDerivAt f d 0 := by
  have h0 : f 0 = l := by
    have hz := h 0 (by rw [abs_zero]; positivity)
    linarith
  refine ⟨h0, ?_⟩
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  have hid : Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) := continuousAt_id
    simpa using (ht.abs.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ)))
  have hlim : Tendsto (fun t : ℝ => C * |t|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using hid.const_mul C
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hlim
  filter_upwards [self_mem_nhdsWithin, hid.eventually (ge_mem_nhds (show 0 < γ / 4 by positivity))]
    with t ht hsmall
  have hn : t ≠ 0 := ht
  have hb := h t hsmall
  rw [Real.norm_eq_abs, zero_add, h0, smul_eq_mul]
  have he : t⁻¹ * (f t - l) - d = -(l + t * d - f t) / t := by field_simp; ring
  rw [he, abs_div, abs_neg, abs_of_nonneg hb.1, div_le_iff₀ (abs_pos.mpr hn), mul_assoc,
    ← sq, sq_abs]
  exact hb.2

private lemma check_relations (l d : ℝ) :
    Relations l d (((l - d) * cos θ ^ 2 + d * sin θ ^ 2) / 5)
      (((l - d) * sin θ ^ 2 + d * cos θ ^ 2) / 5)
      ((l - 2 * d) * sin θ * cos θ / 5) := by
  unfold Relations
  rw [Real.sin_two_mul, Real.cos_two_mul']
  have h := Real.sin_sq_add_cos_sq θ
  constructor
  · linear_combination (l / 5) * h
  constructor
  · ring
  · linear_combination (d / 5 * (sin θ ^ 2 + cos θ ^ 2 + 1)) * h

-- Invert the trace and the two remaining equations by rotation through
-- twice the angle. No division by a potentially zero sine is needed.
private lemma homogeneous {x y z : ℝ} (h : Relations 0 0 x y z) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  have h₄ : (y - x) * cos (2 * θ) - 2 * z * sin (2 * θ) = 0 := by
    rw [Real.cos_two_mul']
    linear_combination 2 * h₃ - (sin θ ^ 2 + cos θ ^ 2) * h₁
  have he : y - x = 0 := by
    linear_combination sin (2 * θ) * h₂ + cos (2 * θ) * h₄ -
      (y - x) * (Real.sin_sq_add_cos_sq (2 * θ))
  have hz : 2 * z = 0 := by
    linear_combination cos (2 * θ) * h₂ - sin (2 * θ) * h₄ -
      (2 * z) * (Real.sin_sq_add_cos_sq (2 * θ))
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma unique {l d a b c x y z : ℝ} (h : Relations l d a b c)
    (k : Relations l d x y z) : x = a ∧ y = b ∧ z = c := by
  have ht : Relations 0 0 (x - a) (y - b) (z - c) := by
    obtain ⟨h₁, h₂, h₃⟩ := h
    obtain ⟨k₁, k₂, k₃⟩ := k
    unfold Relations
    refine ⟨?_, ?_, ?_⟩
    · linear_combination k₁ - h₁
    · linear_combination k₂ - h₂
    · linear_combination k₃ - h₃
  obtain ⟨hx, hy, hz⟩ := homogeneous ht
  exact ⟨sub_eq_zero.mp hx, sub_eq_zero.mp hy, sub_eq_zero.mp hz⟩

end Slice405094

open Slice405094

theorem OMA.solution : type_of% @OMA.S_mo_405094.main := by
  intro V H _ _ _ _ M X Y u l γ _ hg hu heig hgap hort
  have bound := fun s => fun hs : |s| ≤ γ / 4 => estimate M X Y u hg hs hu heig hgap
  obtain ⟨hk, hd⟩ := differentiate hg bound
  have he : ‖X u‖ ^ 2 + ‖Y u‖ ^ 2 = l := by
    simpa [real_inner_self_eq_norm_sq, hu] using heig u
  have hx : ‖X u‖ ^ 2 = l - ‖Y u‖ ^ 2 := by linarith
  have hrev : inner ℝ (Y u) (X u) = 0 := (real_inner_comm _ _).trans hort
  have ha : ‖cos θ • X u - sin θ • Y u‖ ^ 2 / 5 =
      ((l - ‖Y u‖ ^ 2) * cos θ ^ 2 + ‖Y u‖ ^ 2 * sin θ ^ 2) / 5 := by
    rw [norm_sub_sq_real, smul_sq, smul_sq, real_inner_smul_left,
      real_inner_smul_right, hort, hx]
    ring
  have hb : ‖sin θ • X u + cos θ • Y u‖ ^ 2 / 5 =
      ((l - ‖Y u‖ ^ 2) * sin θ ^ 2 + ‖Y u‖ ^ 2 * cos θ ^ 2) / 5 := by
    rw [norm_add_sq_real, smul_sq, smul_sq, real_inner_smul_left,
      real_inner_smul_right, hort, hx]
    ring
  have hc : inner ℝ (cos θ • X u - sin θ • Y u) (sin θ • X u + cos θ • Y u) / 5 =
      (l - 2 * ‖Y u‖ ^ 2) * sin θ * cos θ / 5 := by
    simp only [inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hort, hrev, hx]
    ring
  dsimp only
  rw [hd.deriv, ha, hb, hc]
  have h := check_relations l (‖Y u‖ ^ 2)
  exact ⟨hk, hd, bound, h, fun _ _ _ h' => unique h h', rfl, rfl, rfl⟩
