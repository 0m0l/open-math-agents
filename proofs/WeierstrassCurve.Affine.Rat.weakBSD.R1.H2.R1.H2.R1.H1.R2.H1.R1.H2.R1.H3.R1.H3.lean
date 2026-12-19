import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1_H3_R1

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R2.H1.R1.H2.R1.H3.R1.H3
-- Credit: @Cameron-Lyons

open NumberField IsDedekindDomain
open scoped Classical

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1_H3_R1.H3 := by
  intro K _ _ q hq
  dsimp only
  have : Fact q.Prime := ⟨hq⟩
  let I : Ideal ℤ := Ideal.span {(q : ℤ)}
  have hI0 : I ≠ ⊥ := by simp [I, hq.ne_zero]
  have : I.IsMaximal := Int.ideal_span_isMaximal_of_prime q
  have h := Ideal.sum_ramification_inertia (𝓞 K) ℚ K hI0
  simpa [I, Ideal.ramificationIdx', Ideal.inertiaDeg'] using h
