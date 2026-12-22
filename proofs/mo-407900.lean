import OMAStatements.S_mo_407900

open Set OMA.S_mo_407900

private lemma addCircle_coe_eq_iff {P a b : ℝ} :
    ((a : AddCircle P) = (b : AddCircle P)) ↔ ∃ k : ℤ, (k : ℝ) * P = b - a := by
  change (QuotientAddGroup.mk a : AddCircle P) = QuotientAddGroup.mk b ↔ _
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul, sub_eq_neg_add]

private lemma circleDomain_Ioo {P a : ℝ} (ha0 : a < 0) (haP : -P < a) :
    CircleDomain P (Ioo a (a + P)) := by
  refine ⟨isOpen_Ioo, ⟨ha0, by linarith⟩, Ioo a (a + P), isOpen_Ioo, ⟨ha0, by linarith⟩, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨k, hk⟩ := addCircle_coe_eq_iff.mp hxy
    have hP : 0 < P := by linarith
    have hlt1 : (k : ℝ) * P < P := by linarith [hx.1, hy.2]
    have hlt2 : -P < (k : ℝ) * P := by linarith [hx.2, hy.1]
    have hk1 : (k : ℝ) < 1 := by nlinarith
    have hk2 : (-1 : ℝ) < (k : ℝ) := by nlinarith
    have hk_int1 : k < 1 := by exact_mod_cast hk1
    have hk_int2 : -1 < k := by exact_mod_cast hk2
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [Int.cast_zero, zero_mul] at hk
    linarith
  · exact ⟨id, fun _ => rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_407900.main := by
  constructor
  · intro E F M e e' f V _
    constructor
    · refine ⟨fun u => ⟨u.2.choose, u.2.choose_spec.1⟩, fun u => u.2.choose_spec.2⟩
    · intro U ⟨L, hL⟩ u hu
      exact ⟨(L ⟨u, hu⟩).1, (L ⟨u, hu⟩).2, hL ⟨u, hu⟩⟩
  · intro P hP ⟨U, ⟨_, _, V, hV_open, h0V, hV_inj, ⟨L, hL⟩⟩, hU_max⟩
    have cover {a : ℝ} (ha : a < 0) (haP : -P < a) : Ioo a (a + P) ⊆ U :=
      hU_max (circleDomain_Ioo ha haP)
    have hsurj : ∀ x : ℝ, ∃ v ∈ V, (v : AddCircle P) = (x : AddCircle P) := by
      intro x
      let k : ℤ := ⌊(x + P / 2) / P⌋
      let y : ℝ := x - (k : ℝ) * P
      have hy_lo : -P / 2 ≤ y := by
        have hfl : (k : ℝ) ≤ (x + P / 2) / P := Int.floor_le _
        have hmul : (k : ℝ) * P ≤ x + P / 2 := (le_div_iff₀ hP).mp hfl
        dsimp only [y]
        linarith
      have hy_hi : y < P / 2 := by
        have hfl : (x + P / 2) / P < (k : ℝ) + 1 := Int.lt_floor_add_one _
        have hmul : x + P / 2 < ((k : ℝ) + 1) * P := (div_lt_iff₀ hP).mp hfl
        dsimp only [y]
        linarith
      have hyU : y ∈ U := by
        by_cases hy0 : y < 0
        · exact cover (a := -3 * P / 4) (by linarith) (by linarith) ⟨by linarith, by linarith⟩
        · exact cover (a := -P / 4) (by linarith) (by linarith) ⟨by linarith, by linarith⟩
      refine ⟨(L ⟨y, hyU⟩).1, (L ⟨y, hyU⟩).2, ?_⟩
      have hLy : (((L ⟨y, hyU⟩).1 : ℝ) : AddCircle P) = (y : AddCircle P) := hL ⟨y, hyU⟩
      rw [hLy]
      exact addCircle_coe_eq_iff.mpr ⟨k, by dsimp only [y]; ring⟩
    let B : Set ℝ := ⋃ (k : ℤ) (_ : k ≠ 0), (fun t : ℝ => t + (k : ℝ) * P) ⁻¹' V
    have hB_open : IsOpen B :=
      isOpen_biUnion fun k _ => hV_open.preimage (continuous_id.add continuous_const)
    have hcov : (Set.univ : Set ℝ) ⊆ V ∪ B := by
      intro x _
      obtain ⟨v, hvV, hvx⟩ := hsurj x
      obtain ⟨k, hk⟩ := addCircle_coe_eq_iff.mp hvx.symm
      by_cases hk0 : k = 0
      · subst hk0
        simp only [Int.cast_zero, zero_mul] at hk
        have hxv : x = v := by linarith
        exact Or.inl (hxv ▸ hvV)
      · refine Or.inr (mem_iUnion₂.mpr ⟨k, hk0, ?_⟩)
        change x + (k : ℝ) * P ∈ V
        have : x + (k : ℝ) * P = v := by linarith
        rwa [this]
    have hP_mem_B : P ∈ B := by
      refine mem_iUnion₂.mpr ⟨-1, by norm_num, ?_⟩
      change P + ((-1 : ℤ) : ℝ) * P ∈ V
      simpa using h0V
    obtain ⟨x, _, hxV, hxB⟩ :=
      isPreconnected_univ V B hV_open hB_open hcov ⟨0, trivial, h0V⟩ ⟨P, trivial, hP_mem_B⟩
    obtain ⟨k, hk0, hxkV⟩ := mem_iUnion₂.mp hxB
    have heq : (((x + (k : ℝ) * P) : ℝ) : AddCircle P) = (x : AddCircle P) :=
      addCircle_coe_eq_iff.mpr ⟨-k, by push_cast; ring⟩
    have hxeq : x + (k : ℝ) * P = x := hV_inj hxkV hxV heq
    have hkP : (k : ℝ) * P = 0 := by linarith
    have hk_zero : (k : ℝ) = 0 := (mul_eq_zero.mp hkP).resolve_right hP.ne'
    exact hk0 (Int.cast_eq_zero.mp hk_zero)
