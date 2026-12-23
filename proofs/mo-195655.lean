import OMAStatements.S_mo_195655

namespace OMA.S_mo_195655

private theorem belowRefl (a : Column) : Below a a := ⟨le_rfl, le_rfl⟩

private theorem belowTrans {a b c : Column} (hab : Below a b) (hbc : Below b c) :
    Below a c := ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩

private theorem rankEq :
    ∀ a b : Column, Below b a → rank a = rank b → a = b := by decide

set_option maxRecDepth 2048 in
private theorem nextReflection :
    ∀ a b : Column, Above a b → ∃ c : Column, ∃ i j : Fin 5,
      RootMove a c i j ∧ Below b c ∧ rank a = rank c + 1 := by
  decide

set_option maxRecDepth 2048 in
private theorem pairingDown :
    ∀ a b : Column, ∀ i j : Fin 5, RootMove a b i j → pairing a i j = -5 := by
  decide

private theorem intervalColumns : ∀ c : Column, InInterval c ↔ c ∈ columns := by decide

private theorem chainInteger {t : ℚ} {a b : Column} {n : ℕ}
    (h : RootChain t a b (n + 1)) : ∃ m : ℤ, t * 5 = m := by
  cases h with
  | cons i j hm hi rest =>
    obtain ⟨m, hm'⟩ := hi
    rw [pairingDown _ _ _ _ hm] at hm'
    push_cast at hm'
    refine ⟨-m, ?_⟩
    push_cast
    linarith

private theorem chainOfInteger {t : ℚ} (hi : ∃ m : ℤ, t * 5 = m) (n : ℕ) :
    ∀ a b : Column, Below b a → rank a - rank b = n → RootChain t a b n := by
  obtain ⟨m, hm⟩ := hi
  induction n with
  | zero =>
    intro a b hab hr
    have hr' : rank b ≤ rank a := Nat.add_le_add hab.1 hab.2
    have he : a = b := rankEq a b hab (by omega)
    subst b
    exact .nil a
  | succ n ih =>
    intro a b hab hr
    have hlt : rank b < rank a := by omega
    obtain ⟨c, i, j, hmove, hbc, hc⟩ := nextReflection a b ⟨hab, hlt⟩
    refine .cons i j hmove ⟨-m, ?_⟩ (ih c b hbc (by omega))
    rw [pairingDown _ _ _ _ hmove]
    push_cast
    linarith

private theorem gridBounds {t : ℚ} (h : t ∈ times) : 0 < t ∧ t < 1 := by
  simp only [times, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h <;> rw [h] <;> norm_num

private theorem integerOfGrid {t : ℚ} (h : t ∈ times) : ∃ m : ℤ, t * 5 = m := by
  simp only [times, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · exact ⟨1, by rw [h]; norm_num⟩
  · exact ⟨2, by rw [h]; norm_num⟩
  · exact ⟨3, by rw [h]; norm_num⟩
  · exact ⟨4, by rw [h]; norm_num⟩

private theorem gridOfInteger {t : ℚ} (h0 : 0 < t) (h1 : t < 1)
    (h : ∃ m : ℤ, t * 5 = m) : t ∈ times := by
  obtain ⟨m, hm⟩ := h
  have hm0 : (0 : ℚ) < (m : ℚ) := by linarith
  have hm5 : (m : ℚ) < 5 := by linarith
  have hm0' : 0 < m := by exact_mod_cast hm0
  have hm5' : m < 5 := by exact_mod_cast hm5
  have casesM : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  simp only [times, List.mem_cons, List.not_mem_nil, or_false]
  rcases casesM with h | h | h | h
  · left
    subst m
    norm_num at hm
    linarith
  · right; left
    subst m
    norm_num at hm
    linarith
  · right; right; left
    subst m
    norm_num at hm
    linarith
  · right; right; right
    subst m
    norm_num at hm
    linarith

private theorem tailIff (rest : Changes) (a : Column) (p : ℚ)
    (hp0 : 0 ≤ p) (hp1 : p < 1) :
    LSTail a p rest ↔ ListedTail a p rest := by
  induction rest generalizing a p with
  | nil => simp [LSTail, ListedTail, hp1]
  | cons change rest ih =>
    obtain ⟨q, b⟩ := change
    constructor
    · rintro ⟨hpq, hq1, hb, hab, hchain, hrest⟩
      have hq0 : 0 < q := lt_of_le_of_lt hp0 hpq
      have hint : ∃ m : ℤ, q * 5 = m := by
        cases hn : rank a - rank b with
        | zero =>
          have hlt := hab.2
          omega
        | succ n =>
          rw [hn] at hchain
          exact chainInteger hchain
      exact ⟨hpq, gridOfInteger hq0 hq1 hint, (intervalColumns b).mp hb, hab,
        (ih b q hq0.le hq1).mp hrest⟩
    · rintro ⟨hpq, hq, hb, hab, hrest⟩
      obtain ⟨hq0, hq1⟩ := gridBounds hq
      exact ⟨hpq, hq1, (intervalColumns b).mpr hb, hab,
        chainOfInteger (integerOfGrid hq) _ _ _ hab.1 rfl, (ih b q hq0.le hq1).mpr hrest⟩

private theorem pathIff (a : Column) (rest : Changes) :
    IsLS a rest ↔ a ∈ columns ∧ ListedTail a 0 rest :=
  and_congr (intervalColumns a) (tailIff rest a 0 le_rfl (by norm_num))

private theorem directionBelow (rest : Changes) {a : Column} {p : ℚ}
    (h : ListedTail a p rest) (t : ℚ) : Below (directionAt a t rest) a := by
  induction rest generalizing a p with
  | nil => exact belowRefl a
  | cons change rest ih =>
    obtain ⟨q, b⟩ := change
    obtain ⟨_, _, _, hab, hrest⟩ := h
    rw [directionAt]
    split
    · exact belowRefl a
    · exact belowTrans (ih hrest) hab.1

private theorem directionInInterval (rest : Changes) {a : Column} {p : ℚ}
    (ha : a ∈ columns) (h : ListedTail a p rest) (t : ℚ) :
    InInterval (directionAt a t rest) := by
  induction rest generalizing a p with
  | nil => exact (intervalColumns a).mpr ha
  | cons change rest ih =>
    obtain ⟨q, b⟩ := change
    obtain ⟨_, _, hb, _, hrest⟩ := h
    rw [directionAt]
    split
    · exact (intervalColumns a).mpr ha
    · exact ih hb hrest

private theorem directionOrder (rest : Changes) {a : Column} {p s t : ℚ}
    (h : ListedTail a p rest) (hst : s ≤ t) :
    Below (directionAt a t rest) (directionAt a s rest) := by
  induction rest generalizing a p with
  | nil => exact belowRefl a
  | cons change rest ih =>
    obtain ⟨q, b⟩ := change
    obtain ⟨_, _, _, hab, hrest⟩ := h
    simp only [directionAt]
    by_cases ht : t < q
    · rw [if_pos ht, if_pos (lt_of_le_of_lt hst ht)]
      exact belowRefl a
    · rw [if_neg ht]
      split
      · exact belowTrans (directionBelow rest hrest t) hab.1
      · exact ih hrest

private def sample : MatrixPoint := fun r c =>
  if r = 0 then (if c ≤ 2 then 1 else 0) else (if 2 ≤ c then 1 else 0)

private theorem sampleOn : OnRichardson sample := by decide +kernel

private theorem sampleMinor : ∀ c : Column, InInterval c → plucker sample c = 1 := by
  decide +kernel

private theorem construct (a : Column) (rest : Changes) (h : IsLS a rest) :
    (∀ i : Fin 5, InInterval (slotColumn a rest i)) ∧
    (∀ i j : Fin 5, i ≤ j → Below (slotColumn a rest j) (slotColumn a rest i)) ∧
    ∃ M : MatrixPoint, OnRichardson M ∧ monomial a rest M ≠ 0 := by
  obtain ⟨ha, hrest⟩ := (pathIff a rest).mp h
  have hin : ∀ i : Fin 5, InInterval (slotColumn a rest i) :=
    fun i => directionInInterval rest ha hrest _
  refine ⟨hin, ?_, sample, sampleOn, ?_⟩
  · intro i j hij
    apply directionOrder rest hrest
    exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (by norm_num)
  · simp [monomial, fun i => sampleMinor (slotColumn a rest i) (hin i)]

end OMA.S_mo_195655

open OMA.S_mo_195655

theorem OMA.solution : type_of% @OMA.S_mo_195655.main := by
  exact ⟨by unfold endpoint; decide, by unfold endpoint; decide, pathIff, construct⟩
