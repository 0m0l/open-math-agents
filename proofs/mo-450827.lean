import OMAStatements.S_mo_450827
import Mathlib
-- Credit: @pankajarm

theorem x216_unit_of_not_mem {k A : Type} [Field k] [CommRing A] [Algebra k A]
    (I : Ideal A) (p : A →ₐ[k] k) (hker : RingHom.ker p.toRingHom = I)
    (hnil : ∀ x ∈ I, IsNilpotent x) (x : A) (hx : x ∉ I) : IsUnit x := by
  have hpx : p x ≠ 0 := by
    intro h; apply hx; rw [← hker]; exact h
  have hmem : x - algebraMap k A (p x) ∈ I := by
    rw [← hker, RingHom.mem_ker]
    change p (x - algebraMap k A (p x)) = 0
    simp
  have hu : IsUnit (algebraMap k A (p x)) := (Ne.isUnit hpx).map _
  have := (hnil _ hmem).isUnit_add_left_of_commute hu (Commute.all _ _)
  simpa using this

theorem OMA.solution : type_of% @OMA.S_mo_450827.main := by
  intro k A _ _ _ I p hker hnil
  have hnt : Nontrivial A := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have := congrArg p h
    simp at this
  have hI : ∀ x, x ∈ I ↔ ¬ IsUnit x := by
    intro x
    constructor
    · intro hx; exact (hnil x hx).not_isUnit
    · intro hx; by_contra h; exact hx (x216_unit_of_not_mem I p hker hnil x h)
  have hloc : IsLocalRing A := by
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
    by_cases ha : a ∈ I
    · right
      simpa [sub_eq_add_neg] using (hnil a ha).neg.isUnit_one_add
    · left; exact x216_unit_of_not_mem I p hker hnil a ha
  refine ⟨hloc, ?_⟩
  ext x
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hI]
