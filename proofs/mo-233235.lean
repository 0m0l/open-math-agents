import OMAStatements.S_mo_233235

open Complex OMA.S_mo_233235

theorem OMA.solution : type_of% @OMA.S_mo_233235.main := by
  have test (u v : ℂ) (ε : ℝ) (x : ℂ × ℂ) (he : 0 ≤ ε)
      (hx : ∀ y, form u v ε x y = 0) :
      x.1 = 0 ∧ u * x.2 = 0 ∧ (0 < ε → x.2 = 0) := by
    have h := hx (I * x.1, I * x.2)
    have areaI (a : ℂ) : area a (I * a) = normSq a := by
      simp [area, normSq_apply]
      <;> ring
    simp only [form, show v * (I * x.1) + u * (I * x.2) =
      I * (v * x.1 + u * x.2) by ring, areaI] at h
    have hn := normSq_nonneg (v * x.1 + u * x.2)
    have hv := normSq_nonneg v
    have hb := normSq_nonneg x.2
    have ha := normSq_nonneg x.1
    have ht : 0 ≤ ε / (1 + normSq v)^2 * normSq x.2 := by positivity
    have a : x.1 = 0 := normSq_eq_zero.mp (by linarith)
    have b : v * x.1 + u * x.2 = 0 := normSq_eq_zero.mp (by linarith)
    refine ⟨a, by simpa [a] using b, ?_⟩
    intro hpos
    have hp : 0 < ε / (1 + normSq v)^2 := by positivity
    exact normSq_eq_zero.mp ((mul_eq_zero.mp
      (show ε / (1 + normSq v)^2 * normSq x.2 = 0 by linarith)).resolve_left hp.ne')
  have rad (v : ℂ) (x : ℂ × ℂ) : (∀ y, form 0 v 0 x y = 0) ↔ x.1 = 0 := by
    exact ⟨fun h => (test 0 v 0 x le_rfl h).1, fun h y => by simp [form, h, area]⟩
  refine ⟨rad, ?_⟩
  intro u v ε he
  constructor
  · intro h
    by_cases hu : u = 0
    · right
      by_contra! hle
      subst u
      rw [le_antisymm hle he] at h
      have hz := h (0, 1) ((rad v _).mpr rfl)
      simp at hz
    · exact .inl hu
  · intro h x hx
    obtain ⟨a, b, c⟩ := test u v ε x he hx
    exact Prod.ext a (h.elim (fun hu => (mul_eq_zero.mp b).resolve_left hu) c)
