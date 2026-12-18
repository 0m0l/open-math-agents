import OMAStatements.S_mo_236445
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_236445.main := by
  intro m G A _ _ Gi _ Ki g a gi hg ha h1 h2
  -- Key fact: a w = 1 iff eventually gi i w lies in Ki i.
  have K : ∀ w, a w = 1 ↔ ∀ᶠ i in Filter.atTop, gi i w ∈ Ki i := by
    intro w
    constructor
    · intro haw
      exact (h2 w).mono (fun i hi => hi.mpr haw)
    · intro hev
      obtain ⟨i, hi1, hi2⟩ := ((h2 w).and hev).exists
      exact hi1.mp hi2
  -- The kernel of g is contained in the kernel of a.
  have hker : g.ker ≤ a.ker := by
    intro w hw
    rw [MonoidHom.mem_ker] at hw ⊢
    refine (K w).mpr ((h1 w).mono fun i hi => ?_)
    rw [hi.mpr hw]
    exact (Ki i).one_mem
  -- Lift a through the surjection g.
  have hcomp : ∀ w, g.liftOfSurjective hg ⟨a, hker⟩ (g w) = a w := fun w =>
    g.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hg) ⟨a, hker⟩ w
  refine ⟨g.liftOfSurjective hg ⟨a, hker⟩, ?_, MonoidHom.ext hcomp, ?_⟩
  · intro y
    obtain ⟨w, rfl⟩ := ha y
    exact ⟨g w, hcomp w⟩
  · intro w
    rw [MonoidHom.mem_ker, hcomp w]
    exact K w
