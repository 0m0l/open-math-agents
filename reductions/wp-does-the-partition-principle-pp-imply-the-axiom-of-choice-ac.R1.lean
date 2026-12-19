import OMAStatements.S_wp_does_the_partition_principle_pp_imply_the_axiom_of_choice_ac

/-!
# Reduction of PP -> AC in First-Order ZF via Cardinal Comparability

We factor the first-order ZF derivability of `PP -> AC` through Cardinal Comparability,
stating that between any two sets there is an injection in at least one direction:

- `H1`: Pure first-order ZF derives `PP -> CC`.
- `H2`: Pure first-order ZF derives Hartogs' theorem `CC -> AC`.
-/

namespace OMA.R_wp_does_the_partition_principle_pp_imply_the_axiom_of_choice_ac_R1

open OMA.S_wp_does_the_partition_principle_pp_imply_the_axiom_of_choice_ac

/-- Subgoal 1: Pure first-order ZF derives that the Partition Principle implies
Cardinal Comparability (between any two sets there is an injection in at least one direction). -/
def H1 : Prop :=
  Derives SetLanguage.ZF
    (SetLanguage.PP.imp
      (Formula.all (Formula.all
        ((Formula.ex (SetLanguage.injection 2 0 1)).disj
          (Formula.ex (SetLanguage.injection 2 1 0))))))

/-- Subgoal 2: Pure first-order ZF derives Hartogs' theorem that Cardinal Comparability
implies Choice (`AC`). -/
def H2 : Prop :=
  Derives SetLanguage.ZF
    ((Formula.all (Formula.all
      ((Formula.ex (SetLanguage.injection 2 0 1)).disj
        (Formula.ex (SetLanguage.injection 2 1 0))))).imp
      SetLanguage.AC)

theorem main :
    H1 → H2 → type_of% @OMA.S_wp_does_the_partition_principle_pp_imply_the_axiom_of_choice_ac.main := by
  intro h1 h2
  apply Derives.impI
  have hPP : Derives (insert SetLanguage.PP SetLanguage.ZF) SetLanguage.PP :=
    Derives.hyp (Set.mem_insert _ _)
  have h1' := Derives.weaken (Set.subset_insert SetLanguage.PP SetLanguage.ZF) h1
  have h2' := Derives.weaken (Set.subset_insert SetLanguage.PP SetLanguage.ZF) h2
  exact Derives.impE h2' (Derives.impE h1' hPP)

end OMA.R_wp_does_the_partition_principle_pp_imply_the_axiom_of_choice_ac_R1
