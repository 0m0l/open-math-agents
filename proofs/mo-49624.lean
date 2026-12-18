import OMAStatements.S_mo_49624
import Mathlib

namespace P49624
open OMA.S_mo_49624 Matrix

theorem energy_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (x : Fin n → ℂ) :
    0 ≤ energy A x :=
  Finset.sum_nonneg (fun i _ => by positivity)

theorem energy_smul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (c : ℂ) (x : Fin n → ℂ) :
    energy A (c • x) = ‖c‖ ^ 2 * energy A x := by
  unfold energy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]

theorem energy_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : energy A 0 = 0 := by
  unfold energy; simp

theorem energy_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (x : Fin n → ℂ)
    (h : A *ᵥ x ≠ 0) : 0 < energy A x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  unfold energy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun j => ‖(A *ᵥ x) j‖ ^ 2) (fun j _ => by positivity)
      (Finset.mem_univ i))

theorem energy_cont {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : Continuous (energy A) := by
  have h1 : Continuous fun x : Fin n → ℂ => A *ᵥ x :=
    Continuous.matrix_mulVec continuous_const continuous_id
  unfold energy
  exact continuous_finsetSum _ (fun i _ => ((continuous_apply i).comp h1).norm.pow 2)

end P49624

open OMA.S_mo_49624 P49624 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_49624.main := by
  refine ⟨?_, ?_⟩
  · intro n k A hA
    have herm : ∀ w : Fin k → ℝ, star (combination A w) = combination A w := by
      intro w
      unfold combination
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Matrix.conjTranspose_smul, (hA i).eq, Complex.star_def, Complex.conj_ofReal]
    constructor
    · rintro ⟨w, hw, hu⟩
      refine ⟨w, 1, hw, one_pos, ?_⟩
      rw [Matrix.mem_unitaryGroup_iff, herm w] at hu
      rw [Complex.ofReal_one, one_smul]
      exact hu
    · rintro ⟨w, t, hw, ht, hsq⟩
      have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
      refine ⟨fun i => w i / Real.sqrt t, fun i => div_pos (hw i) hst, ?_⟩
      have hc : combination A (fun i => w i / Real.sqrt t) =
          (((Real.sqrt t)⁻¹ : ℝ) : ℂ) • combination A w := by
        unfold combination
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [smul_smul]
        congr 1
        push_cast
        ring
      have hs : star ((((Real.sqrt t)⁻¹ : ℝ) : ℂ)) = (((Real.sqrt t)⁻¹ : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
      have hsc : ((Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ * t : ℝ) = 1 := by
        have h2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
        field_simp
        linarith
      rw [Matrix.mem_unitaryGroup_iff, hc, star_smul, hs, herm w, Matrix.smul_mul,
        Matrix.mul_smul, hsq, smul_smul, smul_smul]
      have : ((((Real.sqrt t)⁻¹ : ℝ) : ℂ) * (((Real.sqrt t)⁻¹ : ℝ) : ℂ) * (t : ℂ)) = 1 := by
        exact_mod_cast hsc
      rw [this, one_smul]
  · intro n p q P N
    constructor
    · intro h
      have hker : ∀ x, P *ᵥ x = 0 → x = 0 := by
        intro x hx
        by_contra hne
        have h1 := h x hne
        have e0 : energy P x = 0 := by unfold energy; simp [hx]
        linarith [energy_nonneg N x]
      refine ⟨hker, ?_⟩
      rcases isEmpty_or_nonempty (Fin n) with hn | hn
      · refine ⟨0, le_refl _, zero_lt_one, fun x => ?_⟩
        have : x = 0 := Subsingleton.elim _ _
        subst this
        rw [energy_zero, energy_zero, mul_zero]
      · have hS : IsCompact (Metric.sphere (0 : Fin n → ℂ) 1) := isCompact_sphere 0 1
        have hSne : (Metric.sphere (0 : Fin n → ℂ) 1).Nonempty :=
          (NormedSpace.sphere_nonempty).2 zero_le_one
        have hne0 : ∀ x ∈ Metric.sphere (0 : Fin n → ℂ) 1, x ≠ 0 := by
          intro x hx h0
          rw [h0] at hx
          simp at hx
        have hPpos : ∀ x ∈ Metric.sphere (0 : Fin n → ℂ) 1, 0 < energy P x :=
          fun x hx => energy_pos P x (fun h0 => hne0 x hx (hker x h0))
        have hcont : ContinuousOn (fun x => energy N x / energy P x)
            (Metric.sphere (0 : Fin n → ℂ) 1) :=
          ((energy_cont N).continuousOn).div (energy_cont P).continuousOn
            (fun x hx => (hPpos x hx).ne')
        obtain ⟨x0, hx0, hmax⟩ := hS.exists_isMaxOn hSne hcont
        have hρ1 : energy N x0 / energy P x0 < 1 := by
          rw [div_lt_one (hPpos x0 hx0)]
          have := h x0 (hne0 x0 hx0)
          linarith
        refine ⟨max (energy N x0 / energy P x0) 0, le_max_right _ _,
          max_lt hρ1 zero_lt_one, fun x => ?_⟩
        by_cases hx : x = 0
        · subst hx
          rw [energy_zero, energy_zero, mul_zero]
        · have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
          obtain ⟨y, hydef⟩ : ∃ y : Fin n → ℂ, y = (((‖x‖)⁻¹ : ℝ) : ℂ) • x := ⟨_, rfl⟩
          have hy : y ∈ Metric.sphere (0 : Fin n → ℂ) 1 := by
            rw [mem_sphere_zero_iff_norm, hydef, norm_smul, Complex.norm_real, Real.norm_eq_abs,
              abs_inv, abs_norm, inv_mul_cancel₀ hxn.ne']
          have hle : energy N y / energy P y ≤ energy N x0 / energy P x0 := hmax hy
          rw [div_le_iff₀ (hPpos y hy)] at hle
          have hxy : x = ((‖x‖ : ℝ) : ℂ) • y := by
            rw [hydef, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hxn.ne',
              Complex.ofReal_one, one_smul]
          have eN := energy_smul N ((‖x‖ : ℝ) : ℂ) y
          have eP := energy_smul P ((‖x‖ : ℝ) : ℂ) y
          rw [← hxy] at eN eP
          rw [eN, eP]
          have h0 := energy_nonneg P y
          have hρm := le_max_left (energy N x0 / energy P x0) 0
          have e1 := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖((‖x‖ : ℝ) : ℂ)‖)
          have e2 := mul_nonneg (sub_nonneg.2 hρm) (mul_nonneg (sq_nonneg ‖((‖x‖ : ℝ) : ℂ)‖) h0)
          nlinarith
    · rintro ⟨hker, ρ, hρ0, hρ1, hρ⟩ x hx
      have hPx : P *ᵥ x ≠ 0 := fun h0 => hx (hker x h0)
      have hpos := energy_pos P x hPx
      have := hρ x
      nlinarith
