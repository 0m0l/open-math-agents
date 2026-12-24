import OMAStatements.S_kagey_026_rainbow_corners

open OMA.S_kagey_026_rainbow_corners

private lemma mod_eq_iff_of_lt_two_mul {m x y : ℕ} (hx : x < 2 * m) (hy : y < 2 * m) :
    x % m = y % m ↔ x = y ∨ x + m = y ∨ y + m = x := by
  have hx' : x % m = if x < m then x else x - m := by
    by_cases h : x < m
    · simp [h, Nat.mod_eq_of_lt h]
    · simp only [h, ite_false]
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have hy' : y % m = if y < m then y else y - m := by
    by_cases h : y < m
    · simp [h, Nat.mod_eq_of_lt h]
    · simp only [h, ite_false]
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hx', hy']
  split_ifs <;> omega

private lemma mod_eq_iff_of_lt_three_mul {m x y : ℕ} (hx : x < 3 * m) (hy : y < 3 * m) :
    x % m = y % m ↔
      x = y ∨ x + m = y ∨ y + m = x ∨ x + 2 * m = y ∨ y + 2 * m = x := by
  have red : ∀ z, z < 3 * m →
      z % m = if z < m then z else if z < 2 * m then z - m else z - 2 * m := by
    intro z hz
    by_cases h1 : z < m
    · simp [h1, Nat.mod_eq_of_lt h1]
    · simp only [h1, ite_false]
      by_cases h2 : z < 2 * m
      · simp only [h2, ite_true]
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      · simp only [h2, ite_false]
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega),
          Nat.mod_eq_of_lt (by omega)]
        omega
  rw [red x hx, red y hy]
  split_ifs <;> omega

private def baseVal (k a b : ℕ) : ℕ :=
  a + 2 * b + if k ≤ b then 1 else 0

private lemma baseVal_lt {k a b : ℕ} (h : a + b < 2 * k) : baseVal k a b < 4 * k := by
  unfold baseVal
  split_ifs <;> omega

private lemma baseVal_mod_eq_iff {k a₁ b₁ a₂ b₂ : ℕ}
    (h₁ : a₁ + b₁ < 2 * k) (h₂ : a₂ + b₂ < 2 * k) :
    baseVal k a₁ b₁ % (2 * k) = baseVal k a₂ b₂ % (2 * k) ↔
      baseVal k a₁ b₁ = baseVal k a₂ b₂ ∨
      baseVal k a₁ b₁ + 2 * k = baseVal k a₂ b₂ ∨
      baseVal k a₂ b₂ + 2 * k = baseVal k a₁ b₁ :=
  mod_eq_iff_of_lt_two_mul (by have := baseVal_lt h₁; omega) (by have := baseVal_lt h₂; omega)

private lemma baseVal_row_ne {k a₁ a₂ b : ℕ} (hlt : a₁ < a₂) (h : a₂ + b < 2 * k) :
    baseVal k a₁ b % (2 * k) ≠ baseVal k a₂ b % (2 * k) := by
  intro he
  rw [baseVal_mod_eq_iff (by omega) h] at he
  unfold baseVal at he
  split_ifs at he <;> omega

private lemma baseVal_col_ne {k a b₁ b₂ : ℕ} (hlt : b₁ < b₂) (h : a + b₂ < 2 * k) :
    baseVal k a b₁ % (2 * k) ≠ baseVal k a b₂ % (2 * k) := by
  intro he
  rw [baseVal_mod_eq_iff (by omega) h] at he
  unfold baseVal at he
  split_ifs at he <;> omega

private lemma baseVal_diag_ne {k a₁ b₁ a₂ b₂ : ℕ}
    (hs : a₁ + b₁ = a₂ + b₂) (h : a₁ + b₁ < 2 * k) (hlt : b₂ < b₁)
    (hne : ¬(a₁ = 0 ∧ b₁ = 2 * k - 1 ∧ a₂ = 2 * k - 1 ∧ b₂ = 0)) :
    baseVal k a₁ b₁ % (2 * k) ≠ baseVal k a₂ b₂ % (2 * k) := by
  intro he
  rw [baseVal_mod_eq_iff h (by omega)] at he
  unfold baseVal at he
  split_ifs at he <;> omega

private lemma baseVal_ne_const {k a b c : ℕ} (h : a + b < 2 * k) (hc : c < 2 * k)
    (h0 : baseVal k a b ≠ c) (h1 : baseVal k a b ≠ c + 2 * k) :
    baseVal k a b % (2 * k) ≠ c := by
  intro he
  have hlt := baseVal_lt h
  have hmod : baseVal k a b % (2 * k) = c % (2 * k) := by rw [he, Nat.mod_eq_of_lt hc]
  rw [mod_eq_iff_of_lt_two_mul (by omega) (by omega)] at hmod
  omega

private def c2 (k a b : ℕ) : ℕ :=
  if b = 0 ∧ a = k - 1 then 2 * k - 1
  else if b = 0 ∧ a = 2 * k - 1 then k - 1
  else baseVal k a b % (2 * k)

private def c0 (k a b : ℕ) : ℕ :=
  if b = 0 ∧ a = k - 2 then 2 * k - 1
  else if b = 0 ∧ a = k - 1 then k - 2
  else if b = 0 ∧ a = 2 * k - 1 then k - 1
  else baseVal k a b % (2 * k)

private def colorNat (n a b : ℕ) : ℕ :=
  if n % 2 = 1 then
    (a + 2 * b) % n
  else if n % 4 = 2 then
    c2 (n / 2) a b
  else
    c0 (n / 2) a b

private lemma colorNat_lt {n a b : ℕ} (hn : 3 ≤ n) : colorNat n a b < n := by
  unfold colorNat c2 c0
  split_ifs
  all_goals try exact Nat.mod_lt _ (by omega)
  all_goals try (exact lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega))
  all_goals omega

private lemma c2_row_ne {k a₁ a₂ b : ℕ} (hk : 3 ≤ k) (hkodd : k % 2 = 1)
    (hlt : a₁ < a₂) (h : a₂ + b < 2 * k) :
    c2 k a₁ b ≠ c2 k a₂ b := by
  unfold c2
  split_ifs
  all_goals try omega
  all_goals try exact baseVal_ne_const (by omega) (by omega) (by unfold baseVal; split_ifs <;> omega) (by unfold baseVal; split_ifs <;> omega)
  all_goals try exact Ne.symm (baseVal_ne_const (by omega) (by omega) (by unfold baseVal; split_ifs <;> omega) (by unfold baseVal; split_ifs <;> omega))
  · exact baseVal_row_ne hlt h

private lemma c2_col_ne {k a b₁ b₂ : ℕ} (hk : 3 ≤ k) (hkodd : k % 2 = 1)
    (hlt : b₁ < b₂) (h : a + b₂ < 2 * k) :
    c2 k a b₁ ≠ c2 k a b₂ := by
  unfold c2
  split_ifs
  all_goals try omega
  all_goals try exact Ne.symm (baseVal_ne_const (by omega) (by omega) (by unfold baseVal; split_ifs <;> omega) (by unfold baseVal; split_ifs <;> omega))
  · exact baseVal_col_ne hlt h

private lemma c2_diag_ne {k a₁ b₁ a₂ b₂ : ℕ} (hk : 3 ≤ k) (hkodd : k % 2 = 1)
    (hs : a₁ + b₁ = a₂ + b₂) (h : a₁ + b₁ < 2 * k) (hlt : b₂ < b₁) :
    c2 k a₁ b₁ ≠ c2 k a₂ b₂ := by
  unfold c2
  split_ifs
  all_goals try omega
  all_goals try exact baseVal_ne_const (by omega) (by omega) (by unfold baseVal; split_ifs <;> omega) (by unfold baseVal; split_ifs <;> omega)
  · exact baseVal_diag_ne hs h hlt (by omega)

private lemma c0_row_ne {k a₁ a₂ b : ℕ} (hk : 4 ≤ k) (hkeven : k % 2 = 0)
    (hlt : a₁ < a₂) (h : a₂ + b < 2 * k) :
    c0 k a₁ b ≠ c0 k a₂ b := by
  unfold c0
  split_ifs
  all_goals try omega
  all_goals try exact baseVal_ne_const (by omega) (by omega) (by unfold baseVal; split_ifs <;> omega) (by unfold baseVal; split_ifs <;> omega)
  all_goals try exact Ne.symm (baseVal_ne_const (by omega) (by omega) (by unfold baseVal; split_ifs <;> omega) (by unfold baseVal; split_ifs <;> omega))
  · exact baseVal_row_ne hlt h

private lemma c0_col_ne {k a b₁ b₂ : ℕ} (hk : 4 ≤ k) (hkeven : k % 2 = 0)
    (hlt : b₁ < b₂) (h : a + b₂ < 2 * k) :
    c0 k a b₁ ≠ c0 k a b₂ := by
  unfold c0
  split_ifs
  all_goals try omega
  all_goals try exact Ne.symm (baseVal_ne_const (by omega) (by omega) (by unfold baseVal; split_ifs <;> omega) (by unfold baseVal; split_ifs <;> omega))
  · exact baseVal_col_ne hlt h

private lemma c0_diag_ne {k a₁ b₁ a₂ b₂ : ℕ} (hk : 4 ≤ k) (hkeven : k % 2 = 0)
    (hs : a₁ + b₁ = a₂ + b₂) (h : a₁ + b₁ < 2 * k) (hlt : b₂ < b₁) :
    c0 k a₁ b₁ ≠ c0 k a₂ b₂ := by
  unfold c0
  split_ifs
  all_goals try omega
  all_goals try exact baseVal_ne_const (by omega) (by omega) (by unfold baseVal; split_ifs <;> omega) (by unfold baseVal; split_ifs <;> omega)
  · exact baseVal_diag_ne hs h hlt (by omega)

private lemma colorNat_row_ne {n a₁ a₂ b : ℕ} (hn : 3 ≤ n) (h4 : n ≠ 4)
    (hlt : a₁ < a₂) (h : a₂ + b < n) :
    colorNat n a₁ b ≠ colorNat n a₂ b := by
  unfold colorNat
  split_ifs with hodd h2
  · intro he
    rw [mod_eq_iff_of_lt_three_mul (by omega) (by omega)] at he
    omega
  · exact c2_row_ne (by omega) (by omega) hlt (by omega)
  · exact c0_row_ne (by omega) (by omega) hlt (by omega)

private lemma colorNat_col_ne {n a b₁ b₂ : ℕ} (hn : 3 ≤ n) (h4 : n ≠ 4)
    (hlt : b₁ < b₂) (h : a + b₂ < n) :
    colorNat n a b₁ ≠ colorNat n a b₂ := by
  unfold colorNat
  split_ifs with hodd h2
  · intro he
    rw [mod_eq_iff_of_lt_three_mul (by omega) (by omega)] at he
    omega
  · exact c2_col_ne (by omega) (by omega) hlt (by omega)
  · exact c0_col_ne (by omega) (by omega) hlt (by omega)

private lemma colorNat_diag_ne {n a₁ b₁ a₂ b₂ : ℕ} (hn : 3 ≤ n) (h4 : n ≠ 4)
    (hs : a₁ + b₁ = a₂ + b₂) (h : a₁ + b₁ < n) (hlt : b₂ < b₁) :
    colorNat n a₁ b₁ ≠ colorNat n a₂ b₂ := by
  unfold colorNat
  split_ifs with hodd h2
  · intro he
    rw [mod_eq_iff_of_lt_three_mul (by omega) (by omega)] at he
    omega
  · exact c2_diag_ne (by omega) (by omega) hs (by omega) hlt
  · exact c0_diag_ne (by omega) (by omega) hs (by omega) hlt

theorem OMA.solution : type_of% @OMA.S_kagey_026_rainbow_corners.main := by
  intro n hn h4
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · refine ⟨fun p => ⟨colorNat n p.1.1.toNat p.1.2.toNat, colorNat_lt hn⟩, ?_⟩
    intro i j k hk h₀ h₁ h₂
    have hi : 0 ≤ i := h₀.1
    have hj : 0 ≤ j := h₀.2.1
    have hij : i + j + k ≤ (n : ℤ) - 1 := by
      have := h₁.2.2
      omega
    refine ⟨?_, ?_, ?_⟩
    · intro he
      have hval : colorNat n i.toNat j.toNat = colorNat n (i + k).toNat j.toNat :=
        congrArg Fin.val he
      exact colorNat_row_ne hn h4 (by omega) (by omega) hval
    · intro he
      have hval : colorNat n i.toNat j.toNat = colorNat n i.toNat (j + k).toNat :=
        congrArg Fin.val he
      exact colorNat_col_ne hn h4 (by omega) (by omega) hval
    · intro he
      have hval : colorNat n i.toNat (j + k).toNat = colorNat n (i + k).toNat j.toNat :=
        (congrArg Fin.val he).symm
      exact colorNat_diag_ne hn h4 (by omega) (by omega) (by omega) hval
  · rintro L ⟨hL, c, hc⟩
    let f : Fin L → Fin n := fun i =>
      c ⟨((i.val : ℤ), 0), by
        refine ⟨by omega, by omega, by omega⟩⟩
    have hf : Function.Injective f := by
      intro i j hij
      by_contra hne
      have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · have h₀ : ((i.val : ℤ), (0 : ℤ)) ∈ T L := ⟨by omega, by omega, by omega⟩
        have h₁ : ((i.val : ℤ) + ((j.val : ℤ) - (i.val : ℤ)), (0 : ℤ)) ∈ T L :=
          ⟨by omega, by omega, by omega⟩
        have h₂ : ((i.val : ℤ), (0 : ℤ) + ((j.val : ℤ) - (i.val : ℤ))) ∈ T L :=
          ⟨by omega, by omega, by omega⟩
        have hdist := (hc (i.val : ℤ) 0 ((j.val : ℤ) - (i.val : ℤ)) (by omega) h₀ h₁ h₂).1
        apply hdist
        convert hij using 2
        ext <;> simp
      · have h₀ : ((j.val : ℤ), (0 : ℤ)) ∈ T L := ⟨by omega, by omega, by omega⟩
        have h₁ : ((j.val : ℤ) + ((i.val : ℤ) - (j.val : ℤ)), (0 : ℤ)) ∈ T L :=
          ⟨by omega, by omega, by omega⟩
        have h₂ : ((j.val : ℤ), (0 : ℤ) + ((i.val : ℤ) - (j.val : ℤ))) ∈ T L :=
          ⟨by omega, by omega, by omega⟩
        have hdist := (hc (j.val : ℤ) 0 ((i.val : ℤ) - (j.val : ℤ)) (by omega) h₀ h₁ h₂).1
        apply hdist
        convert hij.symm using 2
        ext <;> simp
    simpa using Fintype.card_le_of_injective f hf
