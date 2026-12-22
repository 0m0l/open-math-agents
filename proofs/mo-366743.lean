import OMAStatements.S_mo_366743
import Mathlib
open MeasureTheory
open scoped ENNReal
open OMA.S_mo_366743
namespace Work
lemma pair_bound {G : Type} [Fintype G] [AddCommGroup G]
    (h : Image G) (μ : Measure (Image G)) (S : Set (Image G))
    (T : Image G → Image G) (hT : Measurable T)
    (f g : Image G) (hf : f ∈ S) (hg : g ∈ S)
    (ρ : Measure (Image G)) (p q : Image G → ℝ≥0∞)
    (hp : Measurable p) (hq : Measurable q)
    (ep : obs h μ f = ρ.withDensity p) (eq : obs h μ g = ρ.withDensity q) :
    edist f g * (∫⁻ y, min (p y) (q y) ∂ρ) ≤ 2 * risk h μ S T := by
  have mf : Measurable (fun y => edist (T y) f) := hT.edist measurable_const
  have mg : Measurable (fun y => edist (T y) g) := hT.edist measurable_const
  calc
    _ = ∫⁻ y, edist f g * min (p y) (q y) ∂ρ := by rw [lintegral_const_mul _ (hp.min hq)]
    _ ≤ ∫⁻ y, p y * edist (T y) f + q y * edist (T y) g ∂ρ := by
      apply lintegral_mono
      intro y
      calc
        _ ≤ (edist (T y) f + edist (T y) g) * min (p y) (q y) := by
          apply mul_le_mul' _ le_rfl; simpa [edist_comm] using edist_triangle f (T y) g
        _ ≤ _ := by
          rw [add_mul]
          exact add_le_add (by simpa [mul_comm] using mul_le_mul' (min_le_left (p y) (q y)) (le_refl (edist (T y) f))) (by simpa [mul_comm] using mul_le_mul' (min_le_right (p y) (q y)) (le_refl (edist (T y) g)))
    _ = (∫⁻ y, edist (T y) f ∂obs h μ f) + (∫⁻ y, edist (T y) g ∂obs h μ g) := by
      rw [lintegral_add_left (show Measurable (fun y => p y * edist (T y) f) from hp.mul mf), ep, eq, lintegral_withDensity_eq_lintegral_mul ρ hp mf, lintegral_withDensity_eq_lintegral_mul ρ hq mg]
      rfl
    _ ≤ risk h μ S T + risk h μ S T := add_le_add (le_iSup_of_le ⟨f,hf⟩ le_rfl) (le_iSup_of_le ⟨g,hg⟩ le_rfl)
    _ = _ := by rw [two_mul]
end Work

theorem OMA.solution : type_of% @OMA.S_mo_366743.main := by
  intro G _ _ h μ _ S T hT
  constructor
  · intro f hf g hg ρ p q hp hq ep eq
    exact Work.pair_bound h μ S T hT f g hf hg ρ p q hp hq ep eq
  · rintro ⟨v, hv, hb, hs⟩
    have blur_line (a : ℝ) : blur h (a • v) = 0 := by
      have he : blur h (a • v) = a • blur h v := by
        ext x
        simp [blur, Finset.mul_sum, mul_assoc]
      rw [he, hb, smul_zero]
    have law (a : ℝ) : obs h μ (a • v) = μ := by
      simp [obs, blur_line]
    have bound (a : ℝ) : edist (a • v) 0 ≤ 2 * risk h μ S T := by
      have hh := Work.pair_bound h μ S T hT (a • v) (0 • v) (hs a) (hs 0) μ (fun _ => 1) (fun _ => 1) measurable_const measurable_const (by rw [law]; simp) (by rw [law]; simp)
      simpa using hh
    by_contra hn
    have hr : 2 * risk h μ S T ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hn
    have nv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let a : ℝ := (2 * risk h μ S T).toReal / ‖v‖ + 1
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hh := bound a
    rw [edist_dist, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha] at hh
    have hh' := (ENNReal.toReal_mono hr hh)
    rw [ENNReal.toReal_ofReal (mul_nonneg ha (norm_nonneg v))] at hh'
    dsimp [a] at hh'
    have he : (2 * risk h μ S T).toReal / ‖v‖ * ‖v‖ = (2 * risk h μ S T).toReal := div_mul_cancel₀ _ (ne_of_gt nv)
    nlinarith
