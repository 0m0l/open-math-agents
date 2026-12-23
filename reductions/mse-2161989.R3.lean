import OMAStatements.S_mse_2161989

-- Credit: @bigdegenenergy

namespace OMA.R_mse_2161989_R3

open OMA.S_mse_2161989 (f)

private lemma not_square_between (n a : ℕ) (hlo : a * a < n)
    (hhi : n < (a + 1) * (a + 1)) : ¬ IsSquare n := by
  rintro ⟨x, hx⟩
  have he := (Nat.exists_mul_self n).mp ⟨x, hx.symm⟩
  have hs : a = Nat.sqrt n := Nat.eq_sqrt.mpr ⟨hlo.le, hhi⟩
  rw [← hs] at he
  exact hlo.ne he

private lemma six_lt_f_thirteen : 6 < f 13 := by
  have hsmall (b : ℕ) (hpos : 0 < b) (hle : b ≤ 6) :
      ¬ IsSquare (13 * b ^ 2 + 1) := by
    interval_cases b
    · exact not_square_between _ 3 (by decide) (by decide)
    · exact not_square_between _ 7 (by decide) (by decide)
    · exact not_square_between _ 10 (by decide) (by decide)
    · exact not_square_between _ 14 (by decide) (by decide)
    · exact not_square_between _ 18 (by decide) (by decide)
    · exact not_square_between _ 21 (by decide) (by decide)
  have hw : (180 : ℕ) ∈ {b : ℕ | 0 < b ∧ IsSquare (13 * b ^ 2 + 1)} := by
    exact ⟨by decide, ⟨649, by decide⟩⟩
  have hm := Nat.sInf_mem ⟨180, hw⟩
  change 0 < f 13 ∧ IsSquare (13 * (f 13) ^ 2 + 1) at hm
  by_contra! hb
  exact hsmall (f 13) hm.1 hb hm.2

/-- In the short-solution case the fixed prime 13 suffices. -/
def H1 : Prop :=
  ∀ s : ℕ, 46 < s →
    (∃ b : ℕ, 0 < b ∧ b ≤ 6 ∧ IsSquare (s * b ^ 2 + 1)) → f s < f 13

/-- The remaining composite nonsquares have no positive Pell denominator at most 6. -/
def H2 : Prop :=
  ∀ s : ℕ, 46 < s → ¬ s.Prime → ¬ IsSquare s →
    (¬ ∃ b : ℕ, 0 < b ∧ b ≤ 6 ∧ IsSquare (s * b ^ 2 + 1)) →
    ∃ p : ℕ, p.Prime ∧ p < s ∧ f s < f p

/-- A short solution bounds the infimum by 6, whereas the infimum for 13 exceeds 6. -/
theorem short_solution_case : H1 := by
  intro s _ hs
  obtain ⟨b, hb, hle, hsq⟩ := hs
  have hm : b ∈ {c : ℕ | 0 < c ∧ IsSquare (s * c ^ 2 + 1)} := ⟨hb, hsq⟩
  have hfb : f s ≤ b := csInf_le ⟨0, fun x _ => Nat.zero_le x⟩ hm
  exact lt_of_le_of_lt (hfb.trans hle) six_lt_f_thirteen

/-- In particular, all pronic numbers above 46 fall in the short-solution case. -/
theorem pronic_case (k : ℕ) (hk : 46 < k * (k + 1)) : f (k * (k + 1)) < f 13 := by
  apply short_solution_case (k * (k + 1)) hk
  refine ⟨2, by decide, by decide, ⟨2 * k + 1, ?_⟩⟩
  ring

theorem main : H1 → H2 → type_of% @OMA.S_mse_2161989.main := by
  intro h1 h2 s hs hp hn
  by_cases h : ∃ b : ℕ, 0 < b ∧ b ≤ 6 ∧ IsSquare (s * b ^ 2 + 1)
  · exact ⟨13, by decide, by omega, h1 s hs h⟩
  · exact h2 s hs hp hn h

end OMA.R_mse_2161989_R3
