import OMAStatements.S_mo_169068

/-!
Source: https://mathoverflow.net/questions/169068
Credit: @Kay0k1

Discrete potential theory for unital positive Reynolds operators satisfying
the averaging identity on real functions. We derive idempotence and the
unique discounted Green potential for every source. For nonnegative sources,
uniform boundedness above of this potential as the discount approaches one
is equivalent to vanishing of the averaged source. This concerns averaging
operators, not a historical survey or arbitrary nonunital Reynolds operators.
-/

open OMA.S_mo_169068

theorem OMA.solution : type_of% @OMA.S_mo_169068.main := by
  intro X P h f hf
  obtain ⟨hu, hm, hav⟩ := h
  have idem (g : X → ℝ) : P (P g) = P g := by
    simpa [hu] using hav 1 g
  constructor
  · intro t _ ht g
    have hd : 0 < 1 - t := by linarith
    constructor
    · intro hg
      have hp := congrArg P hg
      rw [map_add, map_smul, idem] at hp
      rw [hg]
      funext x
      have hx := congrFun hp x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
      field_simp
      <;> nlinarith [congrArg (fun u : ℝ => t * u) hx]
    · intro hg
      subst g
      rw [map_add, map_smul, idem]
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      <;> ring
  constructor
  · rintro ⟨B, hB⟩
    have hn := hm hf
    rw [map_zero] at hn
    funext x
    apply le_antisymm _ (hn x)
    by_contra! hpos
    change 0 < P f x at hpos
    let c := (|B x| + 1) / P f x
    have hc : 0 < c := by unfold c; positivity
    have hd : 0 < 1 + c := by positivity
    have hlt : c / (1 + c) < 1 := (div_lt_iff₀ hd).mpr (by linarith)
    have he : c / (1 + c) / (1 - c / (1 + c)) = c := by
      apply (div_eq_iff (sub_pos.mpr hlt).ne').mpr
      field_simp
      <;> ring
    have hx := hB _ (div_nonneg hc.le hd.le) hlt x
    simp only [he, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx
    have heq : c * P f x = |B x| + 1 := div_mul_cancel₀ _ hpos.ne'
    have hf' : 0 ≤ f x := hf x
    linarith [le_abs_self (B x)]
  · intro hzero
    exact ⟨f, fun t _ _ => by simp [hzero]⟩
