import OMAStatements.S_mo_199057
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_199057.main := by
  intro A _ _ _ hB hff
  set B := AdicCompletion (IsLocalRing.maximalIdeal A) A
  haveI : WellFoundedGT (Ideal B) := isNoetherian_iff'.mp hB
  have hmono : StrictMono (fun I : Ideal A => I.map (algebraMap A B)) :=
    Monotone.strictMono_of_injective (fun I J h => Ideal.map_mono h)
      Ideal.map_injective_of_faithfullyFlat
  haveI : WellFoundedGT (Ideal A) := hmono.wellFoundedGT
  exact isNoetherian_iff'.mpr this
