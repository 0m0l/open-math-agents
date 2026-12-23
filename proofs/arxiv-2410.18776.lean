import OMAStatements.S_arxiv_2410_18776
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_18776.main := by
  intro Y Z _ _ _ _ _ _ K L hK hL hKc hLc y hy z hz
  have h1 : OMA.S_arxiv_2410_18776.radial (K ×ˢ L) (y, z) =
      OMA.S_arxiv_2410_18776.radial K y ×ˢ OMA.S_arxiv_2410_18776.radial L z := by
    ext ⟨v, w⟩
    simp only [OMA.S_arxiv_2410_18776.radial, Set.mem_setOf_eq, Set.mem_prod]
    constructor
    · rintro ⟨⟨k, l⟩, ⟨hk, hl⟩, r, hr, h⟩
      simp only [Prod.mk_sub_mk, Prod.smul_mk, Prod.mk.injEq] at h
      exact ⟨⟨k, hk, r, hr, h.1⟩, ⟨l, hl, r, hr, h.2⟩⟩
    · rintro ⟨⟨k, hk, r, hr, hv⟩, ⟨l, hl, s, hs, hw⟩⟩
      set t := max r s with ht
      have hrt : r ≤ t := le_max_left r s
      have hst : s ≤ t := le_max_right r s
      have ht0 : 0 ≤ t := le_trans hr hrt
      have cancel : ∀ a : ℝ, 0 ≤ a → a ≤ t → t * (a / t) = a := by
        intro a ha hat
        rcases eq_or_ne t 0 with h | h
        · have : a = 0 := le_antisymm (h ▸ hat) ha
          simp [h, this]
        · field_simp
      have hk' : y + (r / t) • (k - y) ∈ K :=
        hKc.add_smul_sub_mem hy hk ⟨div_nonneg hr ht0, div_le_one_of_le₀ hrt ht0⟩
      have hl' : z + (s / t) • (l - z) ∈ L :=
        hLc.add_smul_sub_mem hz hl ⟨div_nonneg hs ht0, div_le_one_of_le₀ hst ht0⟩
      refine ⟨(y + (r / t) • (k - y), z + (s / t) • (l - z)), ⟨hk', hl'⟩, t, ht0, ?_⟩
      simp only [Prod.mk_sub_mk, Prod.smul_mk, add_sub_cancel_left, smul_smul,
        cancel r hr hrt, cancel s hs hst, hv, hw]
  refine ⟨h1, ?_, ?_⟩
  · rw [h1, closure_prod_eq]
  · intro μ
    simp only [OMA.S_arxiv_2410_18776.normal, Set.mem_setOf_eq, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun k hk => ?_, fun l hl => ?_⟩
      · have := h (k, z) ⟨hk, hz⟩
        simpa [Prod.mk_sub_mk] using this
      · have := h (y, l) ⟨hy, hl⟩
        simpa [Prod.mk_sub_mk] using this
    · rintro ⟨h1, h2⟩ ⟨k, l⟩ ⟨hk, hl⟩
      have e : (k, l) - (y, z) = ContinuousLinearMap.inl ℝ Y Z (k - y) +
          ContinuousLinearMap.inr ℝ Y Z (l - z) := by
        ext <;> simp
      rw [e, map_add]
      exact add_nonpos (h1 k hk) (h2 l hl)
