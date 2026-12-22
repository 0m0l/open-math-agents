import OMAStatements.S_mo_259094
open OMA.S_mo_259094

-- L e - R e = i (x, y); applying L + R kills it, so i (X (x,y) + X (x,y)) = 0, hence x = 0 and L e = R (e + i (y, 0)).
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_259094.main) := by
  rintro ⟨E, _, _, _, L, R, i, p, hL, hR, hLR, hi, hp, hk, hLi, hRi, hpL, hpR, hn⟩
  obtain ⟨e, he⟩ := hp (1, 0)
  obtain ⟨⟨x, y⟩, ha⟩ : L e - R e ∈ LinearMap.range i := hk ▸ by simp [hpL, hpR]
  have h : L (i (x, y)) + R (i (x, y)) = 0 := by simp [ha, hL, hR, hLR]
  rw [hLi, hRi, ← map_add, map_eq_zero_iff i hi] at h
  simp [X] at h
  subst h
  exact hn ⟨e, by simp [he], e + i (y, 0), by simp [hRi, X, ha]⟩
