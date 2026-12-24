import OMAStatements.S_mo_429566
import Mathlib

open OMA.S_mo_429566 in
theorem OMA.solution : type_of% @OMA.S_mo_429566.main := by
  intro m h g q₁ q₂ v₁ v₂ hm hh
  simp only [freePredictor, contactStep, angleChart, bob, approachVelocity, kineticDistance,
    Set.mem_Ioo]
  intro hp1 hp2
  set p₁ := q₁ + h * (v₁ - h * g * Real.sin q₁) with hp₁
  set p₂ := q₂ + h * (v₂ - h * g * Real.sin q₂) with hp₂
  have hδ0 : 0 ≤ max 0 ((p₂ - p₁) / 2) := le_max_left _ _
  have hδ1 : (p₂ - p₁) / 2 ≤ max 0 ((p₂ - p₁) / 2) := le_max_right _ _
  have hδc : max 0 ((p₂ - p₁) / 2) = 0 ∨ max 0 ((p₂ - p₁) / 2) = (p₂ - p₁) / 2 := by
    rcases le_total 0 ((p₂ - p₁) / 2) with h1 | h1
    · right; exact max_eq_right h1
    · left; exact max_eq_left h1
  set δ := max 0 ((p₂ - p₁) / 2) with hδ
  have hJ : h * (m * δ / h) = m * δ := by field_simp
  have hba : p₂ - δ ≤ p₁ + δ := by linarith
  have hgap : δ * ((p₁ + δ) - (p₂ - δ)) = 0 := by
    rcases hδc with e | e <;> rw [e] <;> ring
  have ha : -(Real.pi / 2) < p₁ + δ ∧ p₁ + δ < Real.pi / 2 := by
    rcases hδc with e | e <;> rw [e] <;> constructor <;> linarith [hp1.1, hp1.2, hp2.1, hp2.2]
  have hb : -(Real.pi / 2) < p₂ - δ ∧ p₂ - δ < Real.pi / 2 := by
    rcases hδc with e | e <;> rw [e] <;> constructor <;> linarith [hp1.1, hp1.2, hp2.1, hp2.2]
  have hsin : Real.sin (p₂ - δ) ≤ Real.sin (p₁ + δ) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hba
  refine ⟨⟨by rw [hJ]; ring, by rw [hJ]; ring, hba, by positivity, ?_⟩, ?_, ha, hb, hsin, ?_, ?_, ?_,
    ?_, Real.sin_sq_add_cos_sq _, Real.sin_sq_add_cos_sq _, ?_⟩
  · rw [show m * δ / h * (p₁ + δ - (p₂ - δ)) = m / h * (δ * (p₁ + δ - (p₂ - δ))) by ring, hgap,
      mul_zero]
  · rintro ⟨a', b', J'⟩ ⟨h1, h2, h3, h4, h5⟩
    have hd0 : 0 ≤ h * J' := mul_nonneg hh.le h4
    have ea : a' = p₁ + h * J' / m := by field_simp; linarith
    have eb : b' = p₂ - h * J' / m := by field_simp; linarith
    have hd : 0 ≤ h * J' / m := div_nonneg hd0 hm.le
    have key : h * J' / m = δ := by
      rcases eq_or_ne J' 0 with hz | hz
      · subst hz
        have : p₂ - p₁ ≤ 0 := by rw [ea, eb] at h3; simpa using h3
        rw [hδ, max_eq_left (by linarith)]; simp
      · have : a' - b' = 0 := by
          rcases mul_eq_zero.mp h5 with h6 | h6
          · exact absurd h6 hz
          · exact h6
        rw [ea, eb] at this
        rw [hδ, max_eq_right (by linarith)]; linarith
    have eJ : J' = m * δ / h := by
      rw [← key]; field_simp
    rw [ea, eb, key, eJ]
  · rcases eq_or_ne (m * δ / h) 0 with hz | hz
    · rw [hz, zero_mul]
    · have : δ ≠ 0 := by rintro e; apply hz; rw [e]; simp
      have e : δ = (p₂ - p₁) / 2 := by rcases hδc with e | e; exact absurd e this; exact e
      have : p₁ + δ = p₂ - δ := by rw [e]; ring
      rw [this, sub_self, mul_zero]
  · rw [hp₁]; field_simp; ring
  · rw [hp₂]; field_simp; ring
  · intro q
    have h1 : HasDerivAt (fun θ => -(m * g * Real.cos θ)) (-(m * g * -Real.sin q)) q :=
      ((Real.hasDerivAt_cos q).const_mul (m * g)).neg
    rwa [show -(m * g * -Real.sin q) = m * g * Real.sin q by ring] at h1
  · intro u w huw
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases hδc with e | e <;> rw [e]
    · nlinarith [sq_nonneg (u - p₁), sq_nonneg (w - p₂)]
    · nlinarith [sq_nonneg (u - p₁ - (p₂ - w)), sq_nonneg (u - p₁ + (p₂ - w) - (p₂ - p₁))]
