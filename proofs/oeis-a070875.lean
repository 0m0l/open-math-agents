import OMAStatements.S_oeis_a070875

-- Problem: A070875: binary expansion is 1x100...0 where x = 0 or 1.
-- Upstream: formal-conjectures statements/oeis-a070875.lean:0 (declaration OMA.S_oeis_a070875.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Write e(m) = A(m) - s(m). The recurrences give e(2n) = e(n) and
e(2n+1) = e(n) + e(n+1) + A(n-1) for n >= 1, and A(m) >= 1 for m >= 1. By strong induction,
e(m) >= 0, and e(m) = 0 exactly for m = 0, 2^j, 3*2^j. For odd m = 2n+1 with n >= 2,
e(m) = 1 forces e(n) = e(n+1) = 0, i.e. n and n+1 are both of that form, so n = 2 or 3 and
m = 5 or 7; doubling (e(2n) = e(n)) then gives exactly the numbers 5*2^k and 7*2^k. -/

namespace A070875Aux

/-- The numbers 0, 2^j and 3*2^j. -/
def Z (m : ℕ) : Prop := m = 0 ∨ ∃ j : ℕ, m = 2 ^ j ∨ m = 3 * 2 ^ j

/-- The terms of A070875. -/
def W (m : ℕ) : Prop := ∃ x k : ℕ, x ≤ 1 ∧ m = (5 + 2 * x) * 2 ^ k

theorem Zdouble (n : ℕ) (hn : 1 ≤ n) : Z (2 * n) ↔ Z n := by
  unfold Z
  constructor
  · rintro (h | ⟨j, h | h⟩)
    · omega
    · right
      cases j with
      | zero =>
        simp only [pow_zero] at h
        omega
      | succ j =>
        refine ⟨j, Or.inl ?_⟩
        rw [pow_succ] at h
        omega
    · right
      cases j with
      | zero =>
        simp only [pow_zero, mul_one] at h
        omega
      | succ j =>
        refine ⟨j, Or.inr ?_⟩
        rw [pow_succ] at h
        omega
  · rintro (h | ⟨j, h | h⟩)
    · omega
    · right
      refine ⟨j + 1, Or.inl ?_⟩
      rw [pow_succ]
      omega
    · right
      refine ⟨j + 1, Or.inr ?_⟩
      rw [pow_succ]
      omega

theorem Zodd (n : ℕ) (h : Z (2 * n + 1)) : n ≤ 1 := by
  unfold Z at h
  rcases h with h | ⟨j, h | h⟩
  · omega
  · cases j with
    | zero =>
      simp only [pow_zero] at h
      omega
    | succ j =>
      rw [pow_succ] at h
      omega
  · cases j with
    | zero =>
      simp only [pow_zero, mul_one] at h
      omega
    | succ j =>
      rw [pow_succ] at h
      omega

theorem Zconsec (n : ℕ) (hz : Z n) (hz' : Z (n + 1)) (hn : 2 ≤ n) : n = 2 ∨ n = 3 := by
  rcases Nat.even_or_odd' n with ⟨t, rfl | rfl⟩
  · have := Zodd t hz'
    omega
  · have := Zodd t hz
    omega

theorem Wdouble (n : ℕ) : W (2 * n) ↔ W n := by
  unfold W
  constructor
  · rintro ⟨x, k, hx, h⟩
    cases k with
    | zero =>
      rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> simp only [pow_zero] at h <;> omega
    | succ k =>
      refine ⟨x, k, hx, ?_⟩
      have h2 : 2 * n = 2 * ((5 + 2 * x) * 2 ^ k) := by
        rw [h, pow_succ]
        ring
      exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) h2
  · rintro ⟨x, k, hx, h⟩
    refine ⟨x, k + 1, hx, ?_⟩
    rw [h, pow_succ]
    ring

theorem Wodd (n : ℕ) (h : W (2 * n + 1)) : n = 2 ∨ n = 3 := by
  obtain ⟨x, k, hx, h⟩ := h
  cases k with
  | zero =>
    rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> simp only [pow_zero] at h <;> omega
  | succ k =>
    rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rw [pow_succ] at h <;> omega

theorem W0 : ¬ W 0 := by
  rintro ⟨x, k, hx, h⟩
  have : 0 < (5 + 2 * x) * 2 ^ k := by positivity
  omega

/-- The difference A(m) - s(m). -/
def E (A s : ℕ → ℕ) (m : ℕ) : ℤ := (A m : ℤ) - (s m : ℤ)

section

variable (A s : ℕ → ℕ)
    (hA0 : A 0 = 0) (hA1 : A 1 = 1)
    (hAe : ∀ n : ℕ, A (2 * n) = A n)
    (hAo : ∀ n : ℕ, 1 ≤ n → A (2 * n + 1) = A (n - 1) + A n + A (n + 1))
    (hs0 : s 0 = 0) (hs1 : s 1 = 1)
    (hse : ∀ n : ℕ, s (2 * n) = s n)
    (hso : ∀ n : ℕ, s (2 * n + 1) = s n + s (n + 1))

include hA1 hAe hAo in
theorem Apos (m : ℕ) : 1 ≤ m → 1 ≤ A m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
    · rw [hAe]
      exact ih n (by omega) (by omega)
    · rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0
        simp [hA1]
      · rw [hAo n hpos]
        have := ih n (by omega) hpos
        omega

include hAe hse in
theorem Ee (n : ℕ) : E A s (2 * n) = E A s n := by
  unfold E
  rw [hAe, hse]

include hAo hso in
theorem Eo (n : ℕ) (hn : 1 ≤ n) :
    E A s (2 * n + 1) = E A s n + E A s (n + 1) + (A (n - 1) : ℤ) := by
  unfold E
  rw [hAo n hn, hso]
  push_cast
  ring

include hA0 hA1 hAe hAo hs0 hs1 hse hso in
theorem Evalues (m : ℕ) :
    0 ≤ E A s m ∧ (E A s m = 0 ↔ Z m) ∧ (E A s m = 1 ↔ W m) := by
  have even := Ee A s hAe hse
  have odd := Eo A s hAo hso
  have e1 : E A s 1 = 0 := by simp [E, hA1, hs1]
  have e2 : E A s 2 = 0 := (even 1).trans e1
  have e3 : E A s 3 = 0 := by
    calc
      _ = E A s 1 + E A s 2 + (A 0 : ℤ) := odd 1 le_rfl
      _ = 0 := by simp [e1, e2, hA0]
  have e4 : E A s 4 = 0 := (even 2).trans e2
  have a2 : A 2 = 1 := (hAe 1).trans hA1
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [E, hA0, hs0, Z, W0]
      · rw [even, Zdouble n hn, Wdouble n]
        exact ih n (by omega)
    · rcases Nat.lt_or_ge n 2 with hn | hn
      · interval_cases n
        · have hz : Z 1 := Or.inr ⟨0, Or.inl rfl⟩
          have hw : ¬ W 1 := by
            intro h
            have := Wodd 0 h
            omega
          change 0 ≤ E A s 1 ∧ (E A s 1 = 0 ↔ Z 1) ∧ (E A s 1 = 1 ↔ W 1)
          simp [e1, hz, hw]
        · have hz : Z 3 := Or.inr ⟨0, Or.inr rfl⟩
          have hw : ¬ W 3 := by
            intro h
            have := Wodd 1 h
            omega
          change 0 ≤ E A s 3 ∧ (E A s 3 = 0 ↔ Z 3) ∧ (E A s 3 = 1 ↔ W 3)
          simp [e3, hz, hw]
      · rw [odd n (by omega)]
        have h1 := ih n (by omega)
        have h2 := ih (n + 1) (by omega)
        have a := Apos A hA1 hAe hAo (n - 1) (by omega)
        have h1pos := h1.1
        have h2pos := h2.1
        refine ⟨by omega, ?_, ?_⟩
        · constructor
          · intro h
            omega
          · intro h
            have := Zodd n h
            omega
        · constructor
          · intro h
            have z1 := h1.2.1.mp (by omega)
            have z2 := h2.2.1.mp (by omega)
            rcases Zconsec n z1 z2 hn with rfl | rfl
            · exact ⟨0, 0, by norm_num, by norm_num⟩
            · exact ⟨1, 0, by norm_num, by norm_num⟩
          · intro h
            rcases Wodd n h with rfl | rfl
            · norm_num [e2, e3, hA1]
            · norm_num [e3, e4, a2]

end

end A070875Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a070875.main := by
  intro A s hA0 hA1 hAe hAo hs0 hs1 hse hso m
  exact (A070875Aux.Evalues A s hA0 hA1 hAe hAo hs0 hs1 hse hso m).2.2
