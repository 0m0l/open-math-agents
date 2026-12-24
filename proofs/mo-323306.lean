import OMAStatements.S_mo_323306
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_323306

theorem OMA.solution : type_of% @OMA.S_mo_323306.main := by
  intro X _ w
  have bounds (y z : X) :
      dist y z ≤ sSup (Set.range fun x : X => |horofunction w y x - horofunction w z x|) ∧
      sSup (Set.range fun x : X => |horofunction w y x - horofunction w z x|) ≤ 2 * dist y z := by
    let f : X → ℝ := fun x => |horofunction w y x - horofunction w z x|
    change dist y z ≤ sSup (Set.range f) ∧ sSup (Set.range f) ≤ 2 * dist y z
    have upper (x : X) : f x ≤ 2 * dist y z := by
      have hx : |dist x y - dist x z| ≤ dist y z := by
        simpa only [dist_comm x y, dist_comm x z] using abs_dist_sub_le y z x
      have hw : |dist w y - dist w z| ≤ dist y z := by
        simpa only [dist_comm w y, dist_comm w z] using abs_dist_sub_le y z w
      change |(dist x y - dist w y) - (dist x z - dist w z)| ≤ 2 * dist y z
      obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
      obtain ⟨hw₁, hw₂⟩ := abs_le.mp hw
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have ub : ∀ a ∈ Set.range f, a ≤ 2 * dist y z := by
      rintro _ ⟨x, rfl⟩
      exact upper x
    have bdd : BddAbove (Set.range f) := ⟨2 * dist y z, ub⟩
    refine ⟨?_, csSup_le ⟨f y, ⟨y, rfl⟩⟩ ub⟩
    have hy := (abs_le.mp (le_csSup bdd (show f y ∈ Set.range f from ⟨y, rfl⟩))).1
    have hz := (abs_le.mp (le_csSup bdd (show f z ∈ Set.range f from ⟨z, rfl⟩))).2
    change -(sSup (Set.range f)) ≤ (dist y y - dist w y) - (dist y z - dist w z) at hy
    change (dist z y - dist w y) - (dist z z - dist w z) ≤ sSup (Set.range f) at hz
    rw [dist_self] at hy
    rw [dist_comm z y, dist_self] at hz
    linarith
  refine ⟨?_, bounds, ?_⟩
  · intro y
    refine ⟨by simp [horofunction], lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro a b
    simp only [Real.dist_eq, horofunction, NNReal.coe_one, one_mul]
    rw [show (dist a y - dist w y) - (dist b y - dist w y) = dist a y - dist b y by ring]
    exact abs_dist_sub_le a b y
  · intro y z h
    apply dist_le_zero.mp
    refine (bounds y z).1.trans (csSup_le ⟨_, ⟨w, rfl⟩⟩ ?_)
    rintro _ ⟨x, rfl⟩
    change |horofunction w y x - horofunction w z x| ≤ 0
    rw [congrFun h x, sub_self, abs_zero]
