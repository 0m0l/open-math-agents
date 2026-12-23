import OMAStatements.S_mo_136175

open OMA.S_mo_136175

theorem OMA.solution : type_of% @OMA.S_mo_136175.main := by
  constructor
  · intro k _ x y
    constructor
    · rintro ⟨u, z, h, rfl, rfl⟩
      exact mul_eq_zero.mp (by simpa using h)
    · intro h
      exact ⟨0, 0, by simpa using mul_eq_zero.mpr h, rfl, rfl⟩
  · intro K V W _ _ _ _ _ q F G r δ hr hd hδ hs hF hG
    have ir := (LinearMap.exact_zero_iff_injective K r).mp hr
    have iδ := (LinearMap.exact_zero_iff_injective K δ).mp hδ
    have sδ := (LinearMap.exact_zero_iff_surjective K δ).mp hs
    obtain ⟨v, hv⟩ := (hd (1, 1)).mp (sub_self (1 : K))
    obtain ⟨u, hu⟩ := sδ 1
    have hv₀ : v ≠ 0 := by
      intro h
      have hfirst := congrArg Prod.fst hv
      simpa [h] using hfirst
    have hu₀ : u ≠ 0 := by
      intro h
      simpa [h] using hu
    have hvF : F v = v := ir (hF v)
    have huG : G u = u := iδ (hG u)
    constructor
    · intro w h
      have hvBound := h.1 0 v hv₀ (by simpa using hvF)
      have huBound := h.2 0 u hu₀ (by simpa using huG)
      omega
    · intro w h
      have huBound := h.1 2 u hu₀ (by rw [LinearMap.smul_apply, huG])
      have hvBound := h.2 (-2) v hv₀ (by rw [LinearMap.smul_apply, hvF])
      omega
