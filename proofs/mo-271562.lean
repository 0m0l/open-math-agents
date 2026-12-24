import OMAStatements.S_mo_271562

/-
Source: https://mathoverflow.net/questions/271562
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)
-/

open OMA.S_mo_271562

private theorem lem : ∀ ms : List ℕ, (∀ m ∈ ms, 2 ≤ m) →
    (ms.length : ℚ) / 2 ≤ (ms.map (fun m : ℕ => 1 - 1 / (m : ℚ))).sum ∧
    (ms.map (fun m : ℕ => 1 - 1 / (m : ℚ))).sum < ms.length ∨ ms = [] := by
  intro ms
  induction ms with
  | nil => intro _; exact Or.inr rfl
  | cons a t ih =>
    intro h
    left
    have ha : (2 : ℚ) ≤ a := by exact_mod_cast h a (by simp)
    have h1 : 1 / (a : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) ha
    have h2 : 0 < 1 / (a : ℚ) := by positivity
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    rcases ih (fun m hm => h m (by simp [hm])) with ⟨i1, i2⟩ | rfl
    · constructor <;> linarith
    · simp only [List.map_nil, List.sum_nil, List.length_nil]
      push_cast
      constructor <;> linarith

private theorem lo (ms : List ℕ) (h : ∀ m ∈ ms, 2 ≤ m) :
    (ms.length : ℚ) / 2 ≤ (ms.map (fun m : ℕ => 1 - 1 / (m : ℚ))).sum := by
  rcases lem ms h with ⟨a, _⟩ | rfl
  · exact a
  · simp

private theorem hi (ms : List ℕ) (h : ∀ m ∈ ms, 2 ≤ m) :
    (ms.map (fun m : ℕ => 1 - 1 / (m : ℚ))).sum ≤ ms.length := by
  rcases lem ms h with ⟨_, a⟩ | rfl
  · exact a.le
  · simp

private theorem half (m : ℕ) (h : 2 ≤ m) :
    1 / (m : ℚ) ≤ 1 / 2 ∧ (1 / (m : ℚ) = 1 / 2 → m = 2) := by
  have ha : (2 : ℚ) ≤ m := by exact_mod_cast h
  refine ⟨one_div_le_one_div_of_le (by norm_num) ha, fun e => ?_⟩
  rw [div_eq_div_iff (ne_of_gt (by linarith)) (by norm_num)] at e
  have : (m : ℚ) = 2 := by linarith
  exact_mod_cast this

theorem OMA.solution : type_of% @OMA.S_mo_271562.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g d ms h hg hd
    have l := lo ms h
    have : (0 : ℚ) ≤ ms.length := Nat.cast_nonneg _
    have hg' : (1 : ℚ) ≤ g := by exact_mod_cast hg
    have hd' : (1 : ℚ) ≤ d := by exact_mod_cast hd
    unfold delta
    linarith
  · intro d ms h hd
    have l := lo ms h
    have : (0 : ℚ) ≤ ms.length := Nat.cast_nonneg _
    have hd' : (3 : ℚ) ≤ d := by exact_mod_cast hd
    unfold delta
    push_cast
    linarith
  · intro ms h
    have l := lo ms h
    have : (0 : ℚ) ≤ ms.length := Nat.cast_nonneg _
    unfold delta
    push_cast
    refine ⟨by linarith, fun e => ?_, fun e => ?_⟩
    · by_contra hne
      have hp : (1 : ℚ) ≤ ms.length := by
        exact_mod_cast List.length_pos_of_ne_nil hne
      linarith
    · subst e
      simp
  · intro m₁ m₂ h₁ h₂
    obtain ⟨a1, b1⟩ := half m₁ h₁
    obtain ⟨a2, b2⟩ := half m₂ h₂
    unfold delta
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast
    refine ⟨by linarith, fun e => ⟨b1 (by linarith), b2 (by linarith)⟩, ?_⟩
    rintro ⟨rfl, rfl⟩
    norm_num
  · intro ms h hl
    have l := lo ms h
    have hl' : (3 : ℚ) ≤ ms.length := by exact_mod_cast hl
    unfold delta
    push_cast
    linarith
  · intro ms h hl
    have u := hi ms h
    have hl' : (ms.length : ℚ) ≤ 1 := by exact_mod_cast hl
    rcases lem ms h with ⟨_, a⟩ | rfl
    · unfold delta
      push_cast
      linarith
    · unfold delta
      norm_num
