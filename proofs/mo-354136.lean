import OMAStatements.S_mo_354136
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_354136.main := by
  open OMA.S_mo_354136 in
  refine ⟨⟨fun x y h => ?_, fun x => ⟨(x, 0), by simp [trace]⟩, ?_, fun x => rfl, fun v => ?_⟩, ?_,
    ⟨fun x y h => ?_, fun x => ⟨(x, 0), by simp [difference]⟩, ?_, fun x => rfl, fun v => ?_⟩⟩
  · simpa [diagonal] using congrArg Prod.fst h
  · ext v
    simp only [LinearMap.mem_range, LinearMap.mem_ker, trace, diagonal, LinearMap.add_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.prod_apply, LinearMap.id_apply]
    constructor
    · rintro ⟨x, rfl⟩
      generalize x = y
      fin_cases y <;> decide
    · intro h
      refine ⟨v.1, ?_⟩
      ext
      · rfl
      · have : v.2 = -v.1 := by linear_combination h
        rw [this]
        generalize v.1 = y
        fin_cases y <;> decide
  · simp [swap, trace, add_comm]
  · rintro ⟨i, p, hi, hp, hker, hsym, hps⟩
    have hdiag : ∀ x, (i x).1 = (i x).2 := by
      intro x; have := congrArg Prod.fst (hsym x); simpa [swap] using this.symm
    have hp1 : p (1, 0) = p (0, 1) := by
      have := hps (1, 0); simpa [swap] using this.symm
    have hmem : ((1 : ℚ), (-1 : ℚ)) ∈ LinearMap.ker p := by
      rw [LinearMap.mem_ker]
      have : ((1 : ℚ), (-1 : ℚ)) = (1, 0) - (0, 1) := by ext <;> simp
      rw [this, map_sub, hp1, sub_self]
    rw [← hker] at hmem
    obtain ⟨x, hx⟩ := hmem
    have := hdiag x
    rw [hx] at this
    norm_num at this
  · simpa [diagonal] using congrArg Prod.fst h
  · ext v
    simp only [LinearMap.mem_range, LinearMap.mem_ker, difference, diagonal, LinearMap.sub_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.prod_apply, LinearMap.id_apply]
    constructor
    · rintro ⟨x, rfl⟩
      simp
    · intro h
      refine ⟨v.1, ?_⟩
      ext
      · rfl
      · show v.1 = v.2; linarith
  · simp [swap, difference]
