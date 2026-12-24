import OMAStatements.S_mo_63397

open OMA.S_mo_63397

theorem OMA.solution : type_of% @OMA.S_mo_63397.main := by
  intro m p hm hp
  have desc (x y : ℤ) : enlarged m p x y ↔ p ∣ y ∧ orderL m x y := by
    constructor
    · rintro ⟨a, b, k, ⟨r, hr⟩, rfl, rfl⟩
      exact ⟨⟨b, rfl⟩, p * r + k, by linear_combination p * hr⟩
    · rintro ⟨⟨b, rfl⟩, ⟨k, hk⟩⟩
      exact ⟨b, b, k, ⟨0, by ring⟩, by linear_combination hk, rfl⟩
  have mult (a b : ℤ) : multiplier (enlarged m p) a b ↔ m ∣ p * (a - b) := by
    constructor
    · intro h
      have H := (desc _ _).mp (h p p ((desc p p).mpr ⟨dvd_refl _, ⟨0, by ring⟩⟩))
      rw [show p * (a - b) = a * p - b * p by ring]
      exact H.2
    · rintro ⟨k, hk⟩ x y h
      obtain ⟨⟨r, rfl⟩, ⟨s, hs⟩⟩ := (desc x y).mp h
      apply (desc _ _).mpr
      exact ⟨⟨b * r, by ring⟩, a * s + r * k, by linear_combination a * hs + r * hk⟩
  refine ⟨?_, desc, ?_, mult, ?_, ?_⟩
  · intro k
    constructor
    · rintro ⟨x, y, ⟨r, hr⟩, hx, hy⟩
      refine ⟨r, mul_right_cancel₀ hm ?_⟩
      linear_combination hx + p * hr - hy
    · rintro ⟨r, rfl⟩
      exact ⟨r * m, 0, ⟨r, by ring⟩, by ring, by ring⟩
  · intro a b
    constructor
    · intro h
      simpa using h 1 1 ⟨0, by ring⟩
    · rintro ⟨r, hr⟩ x y ⟨s, hs⟩
      exact ⟨a * s + y * r, by linear_combination a * hs + y * hr⟩
  · intro hc a b
    rw [mult]
    exact ⟨hc.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩
  · intro d hd a b
    rw [mult, hd, mul_dvd_mul_iff_left hp]
    rfl
