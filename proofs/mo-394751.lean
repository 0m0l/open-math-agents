import OMAStatements.S_mo_394751

/-!
Source: https://mathoverflow.net/questions/394751
Credit: @Kay0k1

Non-density criterion for a shifted continuous linear operator with closed range on a finite-dimensional complex normed space. No resonance or zeta claim.
-/

theorem OMA.solution : type_of% @OMA.S_mo_394751.main := by
  intro E _ _ _ T z S hc
  have hd : DenseRange S ↔ Function.Surjective S := by
    constructor
    · intro h y
      change y ∈ Set.range S
      rw [← hc.closure_eq]
      exact h y
    · exact fun h => h.denseRange
  have eq : Function.Injective S ↔ Function.Surjective S := LinearMap.injective_iff_surjective (f := S.toLinearMap)
  rw [hd, ← eq]
  constructor
  · intro h
    by_contra! hn
    apply h
    intro x y he
    by_contra hxy
    apply hn (x-y) (sub_ne_zero.mpr hxy)
    have hh : S (x-y) = 0 := by rw [map_sub, he, sub_self]
    exact sub_eq_zero.mp hh
  · rintro ⟨x,hx,he⟩ hi
    apply hx
    apply hi
    change S x = S 0
    rw [map_zero]
    exact sub_eq_zero.mpr he
