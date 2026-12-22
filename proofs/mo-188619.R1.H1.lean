import OMAReductions.R_mo_188619_R1

/-! Agent: codex
Model: gpt-6.2-astra
-/

open OMA.S_mo_188619

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_mo_188619_R1.H1 := by
  let inv : ℚ × ℚ → Option ℚ := fun p =>
    if p.1 = -1 then none else some (p.2 / (1 + p.1))
  have hl : ∀ t, inv (rationalStereographic t) = t := by
    intro t
    cases t with
    | none => simp [inv, rationalStereographic]
    | some t =>
      have hd : 1 + t^2 ≠ 0 := by positivity
      have hx : (1 - t^2) / (1 + t^2) ≠ -1 := by
        intro h
        have := (div_eq_iff hd).mp h
        linarith
      have he : (2 * t / (1 + t^2)) / (1 + (1 - t^2) / (1 + t^2)) = t := by
        field_simp
        ring
      simp only [inv, rationalStereographic, hx, ↓reduceIte, Option.some.injEq]
      exact he
  have hr : ∀ p : ℚ × ℚ, p.1^2 + p.2^2 = 1 → rationalStereographic (inv p) = p := by
    rintro ⟨x, y⟩ h
    change x^2 + y^2 = 1 at h
    by_cases hx : x = -1
    · have hy : y = 0 := by rw [hx] at h; nlinarith [sq_nonneg y]
      simp [inv, hx, hy, rationalStereographic]
    · have hx' : 1 + x ≠ 0 := by intro he; apply hx; linarith
      have hd : 1 + (y / (1 + x))^2 ≠ 0 := by positivity
      have h1 : (1 - (y / (1 + x))^2) / (1 + (y / (1 + x))^2) = x := by
        field_simp
        nlinarith [sq_nonneg (x + 1)]
      have h2 : 2 * (y / (1 + x)) / (1 + (y / (1 + x))^2) = y := by
        field_simp
        nlinarith [sq_nonneg (x + 1), congrArg (fun z : ℚ => y * z) h]
      simp only [inv, hx, ↓reduceIte, rationalStereographic, Prod.mk.injEq]
      exact ⟨h1, h2⟩
  intro p
  constructor
  · intro hp
    refine ⟨inv p, hr p hp, ?_⟩
    intro t ht
    simpa [hl] using congrArg inv ht
  · rintro ⟨t, ht, _⟩
    rw [← ht]
    cases t with
    | none => norm_num [rationalStereographic]
    | some t =>
      have hd : 1 + t^2 ≠ 0 := by positivity
      simp only [rationalStereographic]
      field_simp
      ring

