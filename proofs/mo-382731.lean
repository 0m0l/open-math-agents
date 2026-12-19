import OMAStatements.S_mo_382731
import Mathlib.Geometry.Euclidean.Congruence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open EuclideanGeometry
open scoped Congruent

private abbrev Space := EuclideanSpace ℝ (Fin 3)

-- When opposite edges have equal lengths, the three angles at A are the three
-- angles of triangle ABC, by side–side–side congruence.
private lemma angle_sum_of_opposite_edges (A B C D : Space) (hBC : B ≠ C)
    (hABCD : dist A B = dist C D) (hACBD : dist A C = dist B D)
    (hADBC : dist A D = dist B C) :
    ∠ B A C + ∠ C A D + ∠ D A B = Real.pi := by
  have h₁ : ![C, A, D] ≅ ![A, C, B] :=
    side_side_side (dist_comm C A) (hADBC.trans (dist_comm B C))
      ((dist_comm D C).trans (hABCD.symm.trans (dist_comm A B)))
  have h₂ : ![D, A, B] ≅ ![C, B, A] :=
    side_side_side ((dist_comm D A).trans (hADBC.trans (dist_comm B C)))
      (dist_comm A B) hACBD.symm
  have hCAD : ∠ C A D = ∠ A C B := angle_eq_of_congruent h₁ 0 1 2
  have hDAB : ∠ D A B = ∠ C B A := angle_eq_of_congruent h₂ 0 1 2
  rw [hCAD, hDAB]
  simpa only [add_comm, add_left_comm, add_assoc] using
    (angle_add_angle_add_angle_eq_pi A hBC)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_382731.main) := by
  intro h
  let A : Space := WithLp.toLp 2 ![0, 0, 0]
  let B : Space := WithLp.toLp 2 ![1, 1, 0]
  let C : Space := WithLp.toLp 2 ![1, 0, 2]
  let D : Space := WithLp.toLp 2 ![0, 1, 2]
  have hIndependent : AffineIndependent ℝ ![A, B, C, D] := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw hsum i
    rw [Finset.weightedVSub_eq_linear_combination _ hw] at hsum
    have coordinate (j : Fin 3) :=
      congrArg (fun x : Space => x j) hsum
    have h₀ : w 1 + w 2 = 0 := by
      simpa [Fin.sum_univ_succ, A, B, C, D] using coordinate 0
    have h₁ : w 1 + w 3 = 0 := by
      simpa [Fin.sum_univ_succ, A, B, C, D] using coordinate 1
    have h₂ : w 2 * 2 + w 3 * 2 = 0 := by
      simpa [Fin.sum_univ_succ, A, B, C, D, mul_comm] using coordinate 2
    rw [Fin.sum_univ_four] at hw
    fin_cases i
    · change w 0 = 0
      linarith
    · change w 1 = 0
      linarith
    · change w 2 = 0
      linarith
    · change w 3 = 0
      linarith
  have hAB : A ≠ B := hIndependent.injective.ne (by decide : (0 : Fin 4) ≠ 1)
  have hAC : A ≠ C := hIndependent.injective.ne (by decide : (0 : Fin 4) ≠ 2)
  have hBC : B ≠ C := hIndependent.injective.ne (by decide : (1 : Fin 4) ≠ 2)
  have hABCD : dist A B = dist C D := by
    norm_num [EuclideanSpace.dist_eq, Fin.sum_univ_succ, Real.dist_eq, A, B, C, D]
  have hACBD : dist A C = dist B D := by
    norm_num [EuclideanSpace.dist_eq, Fin.sum_univ_succ, Real.dist_eq, A, B, C, D]
  have hADBC : dist A D = dist B C := by
    norm_num [EuclideanSpace.dist_eq, Fin.sum_univ_succ, Real.dist_eq, A, B, C, D]
  have hA := angle_sum_of_opposite_edges A B C D hBC hABCD hACBD hADBC
  have hB := angle_sum_of_opposite_edges B A C D hAC
    ((dist_comm B A).trans hABCD) hADBC.symm hACBD.symm
  have hC := angle_sum_of_opposite_edges C A B D hAB
    ((dist_comm C A).trans hACBD) ((dist_comm C B).trans hADBC.symm) hABCD.symm
  have hD := angle_sum_of_opposite_edges D A B C hAB
    ((dist_comm D A).trans hADBC) ((dist_comm D B).trans hACBD.symm)
    ((dist_comm D C).trans hABCD.symm)
  have heq := (h A B C D hIndependent hA hB hC hD).1
  have hsquared := congrArg (fun x : ℝ => x ^ 2) heq
  norm_num [EuclideanSpace.dist_sq_eq, Fin.sum_univ_succ, Real.dist_eq, A, B, C]
    at hsquared
