import OMAStatements.S_mo_88799
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_88799.main := by
  intro P hP b f g
  have hrep : ∀ (h : (ℝ × ℝ) →ᵃ[ℝ] ℝ) (x : ℝ × ℝ), h x = ∑ i, b.coord i x * h (b i) := by
    intro h x
    conv_lhs => rw [← b.affineCombination_coord_eq_self x]
    rw [Finset.map_affineCombination _ _ _ (b.sum_coord_apply_eq_one x),
      Finset.affineCombination_eq_linear_combination _ _ _ (b.sum_coord_apply_eq_one x)]
    simp [smul_eq_mul]
  have hc : ∀ i, Continuous (b.coord i) := fun i => (b.coord i).continuous_of_finiteDimensional
  have hfg : ∀ x, f x * g x = ∑ i, ∑ j, (f (b i) * g (b j)) * (b.coord i x * b.coord j x) := by
    intro x
    rw [hrep f x, hrep g x, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hfg]
  have hint : ∀ i j, IntegrableOn (fun x => b.coord i x * b.coord j x) P volume :=
    fun i j => ((hc i).mul (hc j)).continuousOn.integrableOn_compact hP
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => (hint i j).const_mul _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => (hint i j).const_mul _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
