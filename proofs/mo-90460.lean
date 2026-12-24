-- Credit: @zhibuzhibu
import OMAStatements.S_mo_90460

namespace OMA.Work

open MeasureTheory OMA.S_mo_90460

private theorem failures (X : Type) [MeasurableSpace X] (x : X) :
    ¬ SurjE X ∧ ¬ Separates X := by
  classical
  let δ : SignedMeasure X := (Measure.dirac x).toSignedMeasure
  let p : O X := SymmetricAlgebra.ι ℝ (SignedMeasure X) δ
  let φ : O X →+* ℝ :=
    (SymmetricAlgebra.lift ((2 : ℝ) • evalLin X Set.univ)).toRingHom
  have hp (U : {U : Set X // MeasurableSet U}) :
      e X U p = 0 ∨ e X U p = 1 := by
    by_cases hx : x ∈ U.1 <;>
      simp [p, δ, e, evalLin, Measure.real, U.property,
        Measure.dirac_apply', hx]
  have hφ : φ p = 2 := by
    simp [φ, p, δ, evalLin]
  constructor
  · intro hsurj
    obtain ⟨U, hU⟩ := hsurj φ
    have hvalue := hp U
    rw [hU, hφ] at hvalue
    norm_num at hvalue
  · intro hsep
    have heq : p ^ 2 = p := hsep (p ^ 2) p (by
      intro U
      rw [map_pow]
      rcases hp U with hU | hU <;> simp [hU])
    have hbad := congrArg φ heq
    rw [map_pow, hφ] at hbad
    norm_num at hbad

end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_90460.main) := by
  rintro ⟨X, mX, hX, h⟩
  obtain ⟨x⟩ := hX
  obtain ⟨hSurj, hSep⟩ := @OMA.Work.failures X mX x
  exact h.elim hSurj hSep
