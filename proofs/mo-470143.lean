import OMAStatements.S_mo_470143
import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace P470143

noncomputable def ν : Measure ℝ :=
  Measure.dirac 1 + Measure.dirac (-1) + Measure.dirac 0 + Measure.dirac 0

noncomputable def μ0 : Measure ℝ := (4 : ℝ≥0∞)⁻¹ • ν

lemma ν_univ : ν univ = 4 := by
  simp [ν]
  norm_num

instance : IsProbabilityMeasure μ0 := ⟨by
  rw [μ0, Measure.smul_apply, ν_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

lemma map_neg' : Measure.map (fun x : ℝ => -x) μ0 = μ0 := by
  have hm : Measurable (fun x : ℝ => -x) := measurable_neg
  simp only [μ0, ν, Measure.map_smul, Measure.map_add _ _ hm, Measure.map_dirac' hm]
  simp only [neg_neg, neg_zero]
  congr 1
  abel

lemma ae_mem : ∀ᵐ x ∂μ0, x = 1 ∨ x = -1 ∨ x = 0 := by
  have hS : MeasurableSet {x : ℝ | x = 1 ∨ x = -1 ∨ x = 0} := by
    have : {x : ℝ | x = 1 ∨ x = -1 ∨ x = 0} = {1, -1, 0} := by ext x; simp
    rw [this]; exact (Set.toFinite _).measurableSet
  refine Measure.ae_smul_measure ?_ _
  simp only [ν, ae_add_measure_iff, ae_dirac_iff hS]
  norm_num

lemma ae_bound : ∀ᵐ x ∂μ0, |x| ≤ 1 := by
  filter_upwards [ae_mem] with x hx
  rcases hx with h | h | h <;> rw [h] <;> norm_num

lemma int_ν (f : ℝ → ℝ) : ∫ x, f x ∂ν = f 1 + f (-1) + f 0 + f 0 := by
  have hi : ∀ a : ℝ, Integrable f (Measure.dirac a) := fun a => integrable_dirac (by simp)
  rw [ν, integral_add_measure (((hi 1).add_measure (hi _)).add_measure (hi 0)) (hi 0),
    integral_add_measure ((hi 1).add_measure (hi _)) (hi 0),
    integral_add_measure (hi 1) (hi _)]
  simp [integral_dirac]

lemma int_id : ∫ x, x ∂μ0 = 0 := by
  rw [μ0, integral_smul_measure, int_ν (fun x => x)]
  norm_num

lemma int_sq : ∫ x, x ^ 2 ∂μ0 = 1 / 2 := by
  rw [μ0, integral_smul_measure, int_ν (fun x => x ^ 2)]
  norm_num

lemma ae_pi (n : ℕ) :
    ∀ᵐ w ∂(Measure.pi (fun _ : Fin n => μ0)), ∀ i, w i = 1 ∨ w i = -1 ∨ w i = 0 := by
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (μ := fun _ : Fin n => μ0) i).quasiMeasurePreserving.tendsto_ae.eventually
    ae_mem

lemma pos_int {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, w i = 1 ∨ w i = -1 ∨ w i = 0) (k : ℕ) :
    ∃ z : ℤ, OMA.S_mo_470143.position w k = z := by
  induction k with
  | zero => exact ⟨0, by simp [OMA.S_mo_470143.position]⟩
  | succ k ih =>
    obtain ⟨z, hz⟩ := ih
    have hs : OMA.S_mo_470143.position w (k+1) =
        OMA.S_mo_470143.position w k + (if h : k < n then w ⟨k, h⟩ else 0) := by
      simp only [OMA.S_mo_470143.position, Finset.sum_range_succ]
    rw [hs, hz]
    by_cases h : k < n
    · rw [dif_pos h]
      rcases hw ⟨k, h⟩ with h1 | h1 | h1 <;> rw [h1]
      · exact ⟨z + 1, by push_cast; ring⟩
      · exact ⟨z - 1, by push_cast; ring⟩
      · exact ⟨z, by ring⟩
    · rw [dif_neg h]; exact ⟨z, by ring⟩

lemma key (m a : ℕ) (hma : m + 1 = a ^ 2) (w : Fin (m+1) → ℝ)
    (hw : ∀ i, w i = 1 ∨ w i = -1 ∨ w i = 0)
    (hs : w ∈ OMA.S_mo_470143.survives (n := m+1) m) :
    w ∈ OMA.S_mo_470143.survives (n := m+1) (m+1) := by
  intro j hj0 hjle
  rcases Nat.lt_or_ge j (m+1) with hlt | hge
  · exact hs j hj0 (by omega)
  · have hj : j = m + 1 := le_antisymm hjle hge
    subst hj
    obtain ⟨z, hz⟩ := pos_int w hw m
    have hsplit : OMA.S_mo_470143.position w (m+1) =
        OMA.S_mo_470143.position w m + w ⟨m, by omega⟩ := by
      simp only [OMA.S_mo_470143.position, Finset.sum_range_succ, dif_pos (show m < m + 1 by omega)]
    have hzm : (z : ℝ) ^ 2 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0
        have : OMA.S_mo_470143.position w 0 = 0 := by simp [OMA.S_mo_470143.position]
        rw [this] at hz
        have : (z : ℝ) = 0 := hz.symm
        rw [this]; norm_num
      · have hb := hs m h0 le_rfl
        rw [hz] at hb
        have h2 : |(z : ℝ)| ^ 2 ≤ (m : ℝ) := by
          have := (Real.le_sqrt (abs_nonneg _) (Nat.cast_nonneg _)).1 hb
          exact this
        simpa [sq_abs] using h2
    have hzi : z ^ 2 < (a : ℤ) ^ 2 := by
      have h3 : ((z ^ 2 : ℤ) : ℝ) < ((a : ℤ) ^ 2 : ℤ) := by
        push_cast
        have : ((m : ℝ) + 1) = (a : ℝ) ^ 2 := by exact_mod_cast hma
        linarith
      exact_mod_cast h3
    have hza : |z| ≤ (a : ℤ) - 1 := by
      have : |z| < a := by
        by_contra hc
        push Not at hc
        have : (a : ℤ) ^ 2 ≤ |z| ^ 2 := by
          have ha0 : (0 : ℤ) ≤ a := by positivity
          nlinarith
        rw [sq_abs] at this
        omega
      omega
    have hzaR : |(z : ℝ)| ≤ (a : ℝ) - 1 := by
      have : ((|z| : ℤ) : ℝ) ≤ (((a : ℤ) - 1 : ℤ) : ℝ) := by exact_mod_cast hza
      push_cast at this
      exact this
    have he : |w ⟨m, by omega⟩| ≤ 1 := by
      rcases hw ⟨m, by omega⟩ with h1 | h1 | h1 <;> rw [h1] <;> norm_num
    rw [hsplit, hz]
    have hsq : Real.sqrt (((m + 1 : ℕ) : ℝ)) = a := by
      rw [show (((m + 1 : ℕ) : ℝ)) = (a : ℝ) ^ 2 by exact_mod_cast hma]
      exact Real.sqrt_sq (Nat.cast_nonneg _)
    rw [hsq]
    calc |(z : ℝ) + w ⟨m, by omega⟩| ≤ |(z : ℝ)| + |w ⟨m, by omega⟩| := abs_add_le _ _
      _ ≤ ((a : ℝ) - 1) + 1 := add_le_add hzaR he
      _ = a := by ring

lemma loss_zero (a : ℕ) (ha : 1 ≤ a) : OMA.S_mo_470143.loss μ0 (a ^ 2) = 0 := by
  obtain ⟨m, hm⟩ : ∃ m, a ^ 2 = m + 1 := ⟨a ^ 2 - 1, by have := Nat.one_le_pow 2 a ha; omega⟩
  rw [hm]
  unfold OMA.S_mo_470143.loss
  simp only [Nat.add_sub_cancel]
  have h : (Measure.pi (fun _ : Fin (m+1) => μ0)) (OMA.S_mo_470143.survives m) =
      (Measure.pi (fun _ : Fin (m+1) => μ0)) (OMA.S_mo_470143.survives (m+1)) := by
    apply measure_congr
    rw [Filter.eventuallyEq_set]
    filter_upwards [ae_pi (m+1)] with w hw
    constructor
    · intro hs; exact key m a hm.symm w hw hs
    · intro hs j hj0 hjle; exact hs j hj0 (by omega)
  rw [measureReal_def, measureReal_def, h, sub_self]

end P470143

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_470143.main) := by
  intro h
  obtain ⟨g, n₀, -, hg⟩ := h P470143.μ0 inferInstance P470143.map_neg' P470143.ae_bound
    P470143.int_id P470143.int_sq
  have h1 := hg ((n₀ + 1) ^ 2) (by nlinarith)
  rw [P470143.loss_zero (n₀ + 1) (by omega)] at h1
  linarith [h1.1, h1.2]
