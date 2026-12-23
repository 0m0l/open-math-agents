import OMAStatements.S_mo_382443
import Mathlib

open OMA.S_mo_382443 MeasureTheory
open scoped ENNReal

private lemma ball_measure (k : ℕ) (scale : ℝ≥0∞) (c : coordinateDomain k)
    (r : ℝ) (hr : 0 < r) :
    thurstonMeasure k scale (ball k c r) =
      scale * ENNReal.ofReal (2 * r) ^ k *
        ∏ i : Fin k, ENNReal.ofReal (r + min r (c.val (Sum.inl i))) := by
  let lo : Coordinates k := Sum.elim (fun i => max 0 (c.val (.inl i) - r))
    (fun i => c.val (.inr i) - r)
  let hi : Coordinates k := fun j => c.val j + r
  have bounds (x : Coordinates k) : ‖x - c.val‖ ≤ r ↔
      ∀ j, c.val j - r ≤ x j ∧ x j ≤ hi j := by
    rw [pi_norm_le_iff_of_nonneg hr.le]
    apply forall_congr'
    intro j
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    dsimp [hi]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  -- Strict lower endpoints avoid all faces on which a twist is constrained.
  have inner : (Set.univ.pi fun j => Set.Ioc (lo j) (hi j)) ⊆ ball k c r := by
    intro x hx
    have h (j) : lo j < x j ∧ x j ≤ hi j := hx j (Set.mem_univ j)
    constructor
    · intro i
      have hp : 0 < x (.inl i) := lt_of_le_of_lt (le_max_left _ _) (h (.inl i)).1
      exact ⟨hp.le, fun he => (hp.ne' he).elim⟩
    · apply (bounds x).mpr
      intro j
      refine ⟨?_, (h j).2⟩
      apply le_trans _ (h j).1.le
      cases j with
      | inl i => exact le_max_right _ _
      | inr i => exact le_rfl
  have outer : ball k c r ⊆ Set.Icc lo hi := by
    rintro x ⟨hx, hd⟩
    have h := (bounds x).mp hd
    refine ⟨?_, fun j => (h j).2⟩
    rintro (i | i)
    · exact max_le (hx i).1 (h (.inl i)).1
    · exact (h (.inr i)).1
  have vol : volume (ball k c r) = ∏ j, ENNReal.ofReal (hi j - lo j) := by
    apply le_antisymm
    · exact (measure_mono outer).trans_eq Real.volume_Icc_pi
    · exact Real.volume_pi_Ioc.symm.trans_le (measure_mono inner)
  have width (a : ℝ) : a + r - max 0 (a - r) = r + min r a := by
    rcases le_total a r with h | h
    · rw [max_eq_left (sub_nonpos.mpr h), min_eq_right h]
      ring
    · rw [max_eq_right (sub_nonneg.mpr h), min_eq_left h]
      ring
  have twist (a : ℝ) : a + r - (a - r) = 2 * r := by ring
  have sub : ball k c r ⊆ coordinateDomain k := fun _ hx => hx.1
  rw [thurstonMeasure, Measure.smul_apply, Measure.restrict_eq_self volume sub,
    smul_eq_mul, vol, Fintype.prod_sum_type]
  simp only [hi, lo, Sum.elim_inl, Sum.elim_inr, width, twist, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  ac_rfl

theorem OMA.solution : type_of% @OMA.S_mo_382443.main := by
  intro k scale c r _ _ hr
  refine ⟨ball_measure k scale c r hr, ?_⟩
  have hzero : thurstonMeasure k scale (ball k (zeroCenter k) 1) =
      scale * ENNReal.ofReal 2 ^ k := by
    rw [ball_measure k scale _ 1 zero_lt_one]
    simp only [zeroCenter, Pi.zero_apply, min_eq_right zero_le_one, add_zero,
      ENNReal.ofReal_one, Finset.prod_const_one, mul_one]
  rw [ball_measure k scale c r hr, hzero, ENNReal.ofReal_mul' hr.le, mul_pow,
    ← mul_assoc]
