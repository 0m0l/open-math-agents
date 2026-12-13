import OMAStatements.S_arxiv_1812_03714
import Mathlib

-- Counterexample: a two-element antichain. No pair of distinct elements has a lower bound,
-- so the meet {false, true} does not exist, while every pair has a join or no common upper bound.

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1812_03714.main) := by
  intro h
  let inst : PartialOrder Bool :=
    { le := fun a b => a = b
      lt := fun a b => a = b ∧ ¬ b = a
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      le_refl := fun _ => rfl
      le_trans := fun _ _ _ h1 h2 => h1.trans h2
      le_antisymm := fun _ _ h1 _ => h1 }
  have hR : ∀ f g : Bool, (∃ j, @IsLUB Bool inst.toPreorder.toLE ({f, g} : Set Bool) j) ∨
      @upperBounds Bool inst.toPreorder.toLE ({f, g} : Set Bool) = ∅ := by
    intro f g
    by_cases hfg : f = g
    · left
      subst hfg
      refine ⟨f, fun a ha => ?_, fun u hu => hu (Set.mem_insert _ _)⟩
      rcases ha with ha | ha
      · exact ha
      · exact ha
    · right
      ext u
      constructor
      · intro hu
        exact hfg (((hu (Set.mem_insert _ _)) : f = u).trans
          ((hu (Set.mem_insert_of_mem _ rfl)) : g = u).symm)
      · intro hu
        exact hu.elim
  obtain ⟨m, hm⟩ := (@h Bool _ inst).mpr hR false true
  have h1 : m = false := hm.1 (Set.mem_insert _ _)
  have h2 : m = true := hm.1 (Set.mem_insert_of_mem _ rfl)
  exact absurd (h1.symm.trans h2) (by decide)
