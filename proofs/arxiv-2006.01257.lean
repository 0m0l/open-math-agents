import OMAStatements.S_arxiv_2006_01257

open OMA.S_arxiv_2006_01257
open NumberField Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_01257.main := by
  intro E _ _ _ hE η N _ a
  classical
  have hr : Module.finrank ℤ (𝓞 E) = 2 := (RingOfIntegers.rank E).trans hE
  let b := Module.finBasisOfFinrankEq ℤ (𝓞 E) hr
  have hp :
      (Algebra.lmul ℤ (𝓞 E) (η : 𝓞 E)).charpoly =
        X ^ 2 - C (Algebra.trace ℤ (𝓞 E) (η : 𝓞 E)) * X +
          C (Algebra.norm ℤ (η : 𝓞 E)) := by
    have hm := (LinearMap.charpoly_toMatrix (Algebra.lmul ℤ (𝓞 E) (η : 𝓞 E)) b).symm
    change _ = (Algebra.leftMulMatrix b (η : 𝓞 E)).charpoly at hm
    rw [hm, Matrix.charpoly_fin_two, ← Algebra.trace_eq_matrix_trace b,
      ← Algebra.norm_eq_matrix_det b]
  rw [hp]
  simp [Polynomial.IsRoot]
  have ha : (a : ZMod N) * (↑a⁻¹ : ZMod N) = 1 := by simp
  constructor
  · intro h
    linear_combination (↑a⁻¹ : ZMod N) * h -
      ((a : ZMod N) - (Algebra.trace ℤ (𝓞 E) (η : 𝓞 E) : ZMod N)) * ha
  · intro h
    linear_combination (a : ZMod N) * h - (Algebra.norm ℤ (η : 𝓞 E) : ZMod N) * ha
