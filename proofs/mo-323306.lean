import OMAStatements.S_mo_323306
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

open OMA.S_mo_323306

theorem OMA.solution : type_of% @OMA.S_mo_323306.main := by
  intro X _ w
  have h1 : ∀ y : X, horofunction w y w = 0 ∧ LipschitzWith 1 (horofunction w y) := by
    intro y
    refine ⟨sub_self _, ?_⟩
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ => ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, horofunction, sub_sub_sub_cancel_right]
    exact abs_dist_sub_le x₁ x₂ y
  have h2 : ∀ y z : X,
      dist y z ≤ sSup (Set.range fun x : X => |horofunction w y x - horofunction w z x|) ∧
      sSup (Set.range fun x : X => |horofunction w y x - horofunction w z x|) ≤ 2 * dist y z := by
    intro y z
    have hpt : ∀ x : X, |horofunction w y x - horofunction w z x| ≤ 2 * dist y z := by
      intro x
      have heq : horofunction w y x - horofunction w z x =
          (dist x y - dist x z) + (dist w z - dist w y) := by
        unfold horofunction
        ring
      rw [heq]
      have ha : |dist x y - dist x z| ≤ dist y z := by
        rw [dist_comm x y, dist_comm x z]
        exact abs_dist_sub_le y z x
      have hb : |dist w z - dist w y| ≤ dist y z := by
        rw [dist_comm w z, dist_comm w y, dist_comm y z]
        exact abs_dist_sub_le z y w
      linarith [abs_add_le (dist x y - dist x z) (dist w z - dist w y)]
    have hbdd : BddAbove (Set.range fun x : X => |horofunction w y x - horofunction w z x|) :=
      ⟨2 * dist y z, by rintro _ ⟨x, rfl⟩; exact hpt x⟩
    have hne : (Set.range fun x : X => |horofunction w y x - horofunction w z x|).Nonempty :=
      ⟨_, ⟨w, rfl⟩⟩
    constructor
    · have hy : |horofunction w y y - horofunction w z y| ≤
          sSup (Set.range fun x : X => |horofunction w y x - horofunction w z x|) :=
        le_csSup hbdd ⟨y, rfl⟩
      have hz : |horofunction w y z - horofunction w z z| ≤
          sSup (Set.range fun x : X => |horofunction w y x - horofunction w z x|) :=
        le_csSup hbdd ⟨z, rfl⟩
      have hdiff : (horofunction w y z - horofunction w z z) -
          (horofunction w y y - horofunction w z y) = 2 * dist y z := by
        unfold horofunction
        rw [dist_self, dist_self, dist_comm z y]
        ring
      have hsum : 2 * dist y z ≤
          |horofunction w y z - horofunction w z z| + |horofunction w y y - horofunction w z y| := by
        calc 2 * dist y z = |(horofunction w y z - horofunction w z z) -
              (horofunction w y y - horofunction w z y)| := by
              rw [hdiff, abs_of_nonneg (by linarith [dist_nonneg (x := y) (y := z)])]
          _ ≤ |horofunction w y z - horofunction w z z| +
              |horofunction w y y - horofunction w z y| := abs_sub _ _
      linarith
    · exact csSup_le hne (by rintro _ ⟨x, rfl⟩; exact hpt x)
  refine ⟨h1, h2, ?_⟩
  intro y z hyz
  have hle := (h2 y z).1
  have hzero : sSup (Set.range fun x : X => |horofunction w y x - horofunction w z x|) = 0 := by
    have hconst : (Set.range fun x : X => |horofunction w y x - horofunction w z x|) = {0} := by
      ext r
      simp [hyz]
      exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨⟨w⟩, h.symm⟩⟩
    rw [hconst, csSup_singleton]
  rw [hzero] at hle
  exact dist_le_zero.mp hle
