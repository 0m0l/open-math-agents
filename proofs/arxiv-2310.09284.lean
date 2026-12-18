import OMAStatements.S_arxiv_2310_09284
import Mathlib
open MeasureTheory OMA.S_arxiv_2310_09284

private noncomputable def mass (u : ℝ) (b : Bool) := if b then u else 1-u

private lemma atom (u : ℝ) (b : Bool) : ber u {b} = ENNReal.ofReal (mass u b) := by cases b <;> simp [ber, mass, Measure.add_apply, Measure.smul_apply]

private instance (u : ℝ) : IsFiniteMeasure (ber u) := by
  constructor
  simp [ber, Measure.add_apply, Measure.smul_apply, ENNReal.add_lt_top] 

private lemma change (m : ℕ) (u w : ℝ) (hu : 0<u) (hu' : u<1) (hw : 0<w) (hw' : w<1) : P m w = (P m u).withDensity (fun x => ENNReal.ofReal (dens m u w x)) := by
  classical
  apply Measure.ext_of_singleton
  intro x
  rw [withDensity_apply _ (measurableSet_singleton x), lintegral_singleton]
  simp only [P, Measure.pi_singleton, atom]
  unfold dens
  rw [Finset.mul_sum, Real.exp_sum]
  have hp : ((1-w)/(1-u))^m = ∏ _i : Fin m, ((1-w)/(1-u)) := by simp [div_pow]
  rw [hp, ← Finset.prod_mul_distrib, ENNReal.ofReal_prod_of_nonneg, ← Finset.prod_mul_distrib]
  · apply Finset.prod_congr rfl
    intro i _
    rw [← ENNReal.ofReal_mul]
    · congr 1
      cases h : x i <;> simp [mass, h, Real.exp_sub, Real.exp_log (div_pos hw (sub_pos.mpr hw')), Real.exp_log (div_pos hu (sub_pos.mpr hu'))] <;> field_simp [ne_of_gt hu, ne_of_gt (sub_pos.mpr hu'), ne_of_gt (sub_pos.mpr hw')] <;> ring
    · positivity
  · intro i _; positivity

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_09284.main := by
  intro m u w hu hu' hw hw'
  have h := change m u w hu hu' hw hw'
  exact ⟨h, h ▸ withDensity_absolutelyContinuous _ _, change m w u hw hw' hu hu' ▸ withDensity_absolutelyContinuous _ _⟩
