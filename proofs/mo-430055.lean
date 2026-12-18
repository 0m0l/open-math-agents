import OMAStatements.S_mo_430055
import Mathlib

namespace OMA.W242

open MeasureTheory ProbabilityTheory

noncomputable def pi2 : Measure Bool := (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)

instance pi2prob : IsProbabilityMeasure pi2 := by
  constructor
  simp only [pi2, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem int_pi2 (f : Bool → ℝ) : ∫ x, f x ∂pi2 = (f true + f false) / 2 := by
  unfold pi2
  rw [integral_smul_measure, integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
    integral_dirac, integral_dirac]
  simp
  ring

noncomputable def Pk : Kernel Bool Bool := Kernel.deterministic (fun b => !b) (Measurable.of_discrete)

noncomputable def Pk2 : Kernel (Bool × Bool) (Bool × Bool) :=
  Kernel.deterministic (fun p => (!p.1, !p.2)) (Measurable.of_discrete)

def g (b : Bool) : ℝ := if b then 1 else -1

end OMA.W242

open MeasureTheory ProbabilityTheory OMA.W242 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430055.main) := by
  intro h
  have hinv : Pk.Invariant pi2 := by
    unfold Kernel.Invariant Pk
    rw [Measure.deterministic_comp_eq_map]
    unfold pi2
    rw [Measure.map_smul, Measure.map_add _ _ Measurable.of_discrete,
      Measure.map_dirac' Measurable.of_discrete, Measure.map_dirac' Measurable.of_discrete]
    simp [add_comm]
  have hP' : ∀ x y, Pk2 (x, y) = (Pk x).prod (Pk y) := by
    intro x y
    simp [Pk2, Pk, Kernel.deterministic_apply, Measure.dirac_prod_dirac]
  have hgap : OMA.S_mo_430055.PosRightGap pi2 Pk := by
    refine ⟨0, by norm_num, ?_⟩
    intro f _ hf
    rw [int_pi2] at hf
    rw [int_pi2, int_pi2]
    simp only [Pk, Kernel.deterministic_apply, integral_dirac]
    simp
    have : f true = - f false := by linarith
    rw [this]
    nlinarith [sq_nonneg (f false)]
  have : IsMarkovKernel Pk := by unfold Pk; infer_instance
  obtain ⟨c, hc, hf⟩ := h Bool pi2 Pk Pk2 hinv hP' hgap
  have key := hf (fun p => g p.1 * g p.2)
    (MemLp.of_bound (Measurable.of_discrete).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (by rintro ⟨a, b⟩; cases a <;> cases b <;> simp [g])))
    (by rw [integral_prod_mul, int_pi2]; simp [g])
  have e1 : ∀ x : Bool × Bool, (g x.1 * g x.2) * (∫ y, g y.1 * g y.2 ∂(Pk2 x)) = 1 := by
    rintro ⟨a, b⟩
    simp only [Pk2, Kernel.deterministic_apply, integral_dirac]
    cases a <;> cases b <;> simp [g]
  have e2 : ∀ x : Bool × Bool, (g x.1 * g x.2) ^ 2 = 1 := by
    rintro ⟨a, b⟩
    cases a <;> cases b <;> simp [g]
  simp only [e1, e2] at key
  simp at key
  linarith
