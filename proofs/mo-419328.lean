import OMAStatements.S_mo_419328
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete

-- Problem: mo-419328 (statement written in this run, statements/mo-419328.lean)
-- Credit: @julianibarz

open MeasureTheory
open scoped BigOperators RealInnerProductSpace ENNReal

namespace OMA.ShiftDifference

open S_mo_419328

noncomputable abbrev H := Lp ℝ 2 (volume : Measure ℝ)
abbrev Coeff := lp (fun _ : ℤ => ℝ) 2

def cell (k : ℤ) : Set ℝ := Set.Ico (k : ℝ) ((k : ℝ) + 1)

noncomputable def pulse (k : ℤ) : H :=
  indicatorConstLp 2 (measurableSet_Ico : MeasurableSet (cell k))
    (by simp [Real.volume_Ico]) 1

theorem pulse_orthonormal : Orthonormal ℝ pulse := by
  rw [orthonormal_iff_ite]
  intro i j
  unfold pulse
  rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one _ _
    (by simp [Real.volume_Ico]) (by simp [Real.volume_Ico])]
  change volume.real (cell i ∩ cell j) = _
  by_cases h : i = j
  · subst j
    simp [cell, measureReal_def, Real.volume_Ico]
  · have hd : Disjoint (cell i) (cell j) := by
      rw [Set.disjoint_left]
      intro x hx hy
      change (i : ℝ) ≤ x ∧ x < (i : ℝ) + 1 at hx
      change (j : ℝ) ≤ x ∧ x < (j : ℝ) + 1 at hy
      rcases lt_or_gt_of_ne h with hij | hij
      · have hle : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show i + 1 ≤ j by omega)
        linarith [hx.2, hy.1]
      · have hle : (j : ℝ) + 1 ≤ i := by exact_mod_cast (show j + 1 ≤ i by omega)
        linarith [hy.2, hx.1]
    simp [h, hd.inter_eq]

theorem shift_pulse (k j : ℤ) : shift k (pulse j) = pulse (j + k) := by
  have hcell : (fun x : ℝ => x - (k : ℝ)) ⁻¹' cell j = cell (j + k) := by
    ext x
    simp only [cell, Set.mem_preimage, Set.mem_Ico, Int.cast_add]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  unfold shift pulse
  rw [Lp.indicatorConstLp_compMeasurePreserving]
  apply Lp.ext
  refine indicatorConstLp_coeFn.trans ?_
  change (cell j).preimage (fun x : ℝ => x - (k : ℝ)) |>.indicator (fun _ => (1 : ℝ)) =ᵐ[volume] _
  rw [hcell]
  exact indicatorConstLp_coeFn.symm

noncomputable def generator : H := pulse 0 - pulse 1

theorem shift_generator (k : ℤ) : shift k generator = pulse k - pulse (k + 1) := by
  change Lp.compMeasurePreserving (fun x : ℝ => x - (k : ℝ))
    (measurePreserving_sub_right volume (k : ℝ)) (pulse 0 - pulse 1) = _
  rw [map_sub]
  change shift k (pulse 0) - shift k (pulse 1) = _
  simp [shift_pulse, add_comm]

theorem mem_coeff (c : ℤ → ℝ) : Memℓp c 2 ↔ Summable (fun k => (c k) ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  norm_num [Real.norm_eq_abs, sq_abs]

noncomputable def synthesis : Coeff →ₗᵢ[ℝ] H :=
  pulse_orthonormal.orthogonalFamily.linearIsometry

theorem synthesis_hasSum (c : Coeff) : HasSum (fun k => c k • pulse k) (synthesis c) :=
  pulse_orthonormal.orthogonalFamily.hasSum_linearIsometry c


/-- Reindex a coefficient sequence by one step to the right. -/
def previous : ℤ ≃ ℤ where
  toFun k := k - 1
  invFun k := k + 1
  left_inv k := by simp
  right_inv k := by simp

noncomputable def translate (c : Coeff) : Coeff :=
  ⟨fun k => c (previous k),
    (mem_coeff _).2 (previous.summable_iff.2 ((mem_coeff _).1 (lp.memℓp c)))⟩

noncomputable def difference : Coeff →ₗ[ℝ] Coeff where
  toFun c := c - translate c
  map_add' c d := by
    ext k
    change (c k + d k) - (c (k - 1) + d (k - 1)) =
      c k - c (k - 1) + (d k - d (k - 1))
    ring
  map_smul' a c := by
    ext k
    change a * c k - a * c (k - 1) = a * (c k - c (k - 1))
    ring

theorem difference_apply (c : Coeff) (k : ℤ) : difference c k = c k - c (k - 1) := rfl

theorem series_hasSum (c : Coeff) :
    HasSum (fun k => c k • shift k generator) (synthesis (difference c)) := by
  have h := previous.symm.hasSum_iff.2 (synthesis_hasSum (translate c))
  have h' : HasSum (fun k : ℤ => c k • pulse (k + 1)) (synthesis (translate c)) := by
    simpa only [Function.comp_def, show ∀ k : ℤ, previous.symm k = k + 1 from fun _ => rfl,
      show ∀ k : ℤ, translate c (k + 1) = c k from fun k => congrArg c (by change k + 1 - 1 = k; omega)] using h
  simpa only [shift_generator, smul_sub, difference, LinearMap.coe_mk, AddHom.coe_mk, map_sub]
    using (synthesis_hasSum c).sub h'

theorem series_eq_range :
    shiftSeriesSpace generator = Set.range (synthesis.toLinearMap.comp difference) := by
  ext f
  constructor
  · rintro ⟨c, hc, hs⟩
    let a : Coeff := ⟨c, (mem_coeff c).2 hc⟩
    exact ⟨a, (series_hasSum a).unique hs⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, (mem_coeff _).1 (lp.memℓp c), series_hasSum c⟩

-- A preimage of the zeroth pulse would have two constant half-lines and a unit jump.
theorem pulse_zero_not_mem : pulse 0 ∉ shiftSeriesSpace generator := by
  rw [series_eq_range]
  rintro ⟨c, hc⟩
  have hs : synthesis (lp.single 2 0 (1 : ℝ)) = pulse 0 := by
    simp [synthesis, OrthogonalFamily.linearIsometry_apply_single]
  have he : difference c = lp.single 2 0 (1 : ℝ) :=
    synthesis.injective (hc.trans hs.symm)
  have hstep (k : ℤ) : c k - c (k - 1) = if k = 0 then 1 else 0 := by
    simpa [difference_apply, lp.single_apply, Pi.single_apply] using congrArg (fun a : Coeff => a k) he
  have hpos (n : ℕ) : c (n : ℤ) = c 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have h := hstep ((n : ℤ) + 1)
      simp only [if_neg (show (n : ℤ) + 1 ≠ 0 by omega), add_sub_cancel_right] at h
      rw [Nat.cast_succ, sub_eq_zero.mp h, ih]
  have hneg (n : ℕ) : c (-(n : ℤ) - 1) = c (-1) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have h := hstep (-(n : ℤ) - 1)
      rw [if_neg (by omega), sub_eq_zero] at h
      rw [show -(↑(n + 1) : ℤ) - 1 = -(n : ℤ) - 1 - 1 by omega, ← h, ih]
  have hsum := (mem_coeff _).1 (lp.memℓp c)
  have hp := hsum.comp_injective (i := fun n : ℕ => (n : ℤ)) (by intro a b h; change (a : ℤ) = (b : ℤ) at h; exact_mod_cast h)
  have hn := hsum.comp_injective (i := fun n : ℕ => -(n : ℤ) - 1) (by intro a b h; change -(a : ℤ) - 1 = -(b : ℤ) - 1 at h; omega)
  have hp0 : c 0 = 0 := by
    simp only [Function.comp_def, hpos, summable_const_iff] at hp
    exact eq_zero_of_pow_eq_zero hp
  have hn0 : c (-1) = 0 := by
    simp only [Function.comp_def, hneg, summable_const_iff] at hn
    exact eq_zero_of_pow_eq_zero hn
  have h := hstep 0
  simp [hp0, hn0] at h

theorem shift_mem (k : ℤ) : shift k generator ∈ shiftSeriesSpace generator := by
  let c : Coeff := lp.single 2 k 1
  refine ⟨c, (mem_coeff _).1 (lp.memℓp c), ?_⟩
  convert (hasSum_ite_eq k (shift k generator)) using 1
  funext i
  by_cases hi : i = k <;> simp [c, lp.single_apply, hi]

theorem pulse_sum_norm_sq (n : ℕ) :
    ‖∑ j ∈ Finset.range n, pulse ((j : ℤ) + 1)‖ ^ 2 = (n : ℝ) := by
  have h : Orthonormal ℝ (fun j : ℕ => pulse ((j : ℤ) + 1)) :=
    pulse_orthonormal.comp _ (by intro i j hij; change (i : ℤ) + 1 = (j : ℤ) + 1 at hij; omega)
  rw [← real_inner_self_eq_norm_sq]
  simpa using h.inner_sum (fun _ => 1) (fun _ => 1) (Finset.range n)

-- Telescoping puts each pulse difference in the range. Averaging makes the error small.
theorem pulse_zero_mem_closure : pulse 0 ∈ closure (shiftSeriesSpace generator) := by
  let R := (synthesis.toLinearMap.comp difference).range
  have hR : shiftSeriesSpace generator = (R : Set H) := series_eq_range
  have hdiff (n : ℕ) : pulse 0 - pulse (n : ℤ) ∈ R := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := shift_mem (n : ℤ)
      rw [hR, shift_generator] at h
      rw [Nat.cast_succ, ← sub_add_sub_cancel (pulse 0) (pulse (n : ℤ))]
      exact R.add_mem ih h
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε ^ 2)
  have hεsq : 0 < ε ^ 2 := by positivity
  have hn' : (0 : ℝ) < n := (by positivity : 0 < 1 / ε ^ 2).trans hn
  have hinv : (n : ℝ)⁻¹ < ε ^ 2 := by
    rw [← one_div, div_lt_iff₀ hn']
    have hh := (div_lt_iff₀ hεsq).mp hn
    simpa [mul_comm] using hh
  let u : H := ∑ j ∈ Finset.range n, pulse ((j : ℤ) + 1)
  let v : H := (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, (pulse 0 - pulse ((j : ℤ) + 1))
  have hv : v ∈ R := by
    apply R.smul_mem
    apply Submodule.sum_mem
    intro j hj
    simpa [Nat.cast_succ] using hdiff (j + 1)
  have hsplit : v = pulse 0 - (n : ℝ)⁻¹ • u := by
    simp only [v, u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn'.ne', one_smul]
  refine ⟨v, hR.symm ▸ hv, ?_⟩
  rw [dist_eq_norm, hsplit, sub_sub_cancel]
  have hs : ‖(n : ℝ)⁻¹ • u‖ ^ 2 = (n : ℝ)⁻¹ := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, pulse_sum_norm_sq]
    field_simp
  apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
  rw [hs]
  exact hinv

end OMA.ShiftDifference

open OMA.ShiftDifference OMA.S_mo_419328

theorem OMA.solution : type_of% @OMA.S_mo_419328.main := by
  refine ⟨generator, ?_, ?_, ?_⟩
  · intro c hc
    exact (series_hasSum (⟨c, (mem_coeff c).2 hc⟩ : Coeff)).summable
  · intro h
    exact pulse_zero_not_mem (h.closure_eq ▸ pulse_zero_mem_closure)
  · intro h
    have hspan : IsClosed (shiftClosedSpan generator : Set H) :=
      Submodule.isClosed_topologicalClosure _
    have hc : IsClosed (shiftSeriesSpace generator) := h.symm ▸ hspan
    exact pulse_zero_not_mem (hc.closure_eq ▸ pulse_zero_mem_closure)
