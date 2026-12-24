import OMAStatements.S_mse_1148543

-- Credit: @bigdegenenergy
namespace OMA.R_mse_1148543_R1

/-- The finite range with smaller twin prime below 10000. -/
def H1 : Prop :=
  ∀ p : ℕ, p < 10000 → p.Prime → (p + 2).Prime → 12 < p + (p + 2) →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ q + r = p + (p + 2) ∧ q ≠ p

/-- The complementary range, starting at 10000. -/
def H2 : Prop :=
  ∀ p : ℕ, 10000 ≤ p → p.Prime → (p + 2).Prime → 12 < p + (p + 2) →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ q + r = p + (p + 2) ∧ q ≠ p

/-- Each eligible twin pair lies in one of the two ranges. -/
theorem main : H1 → H2 → type_of% @OMA.S_mse_1148543.main := by
  intro h1 h2 p hp hp2 hsum
  rcases lt_or_ge p 10000 with h | h
  · exact h1 p h hp hp2 hsum
  · exact h2 p h hp hp2 hsum

private theorem twin_mod_six {p : ℕ} (hp : p.Prime) (hp2 : (p + 2).Prime)
    (hsum : 12 < p + (p + 2)) : p = 6 * (p / 6) + 5 := by
  have h2 : ¬ 2 ∣ p := fun h => by
    have := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ (2 : ℕ))).mp h
    omega
  have h3 : ¬ 3 ∣ p := fun h => by
    have := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ (3 : ℕ))).mp h
    omega
  have h3' : ¬ 3 ∣ p + 2 := fun h => by
    have := (Nat.dvd_prime_two_le hp2 (by decide : 2 ≤ (3 : ℕ))).mp h
    omega
  simp only [Nat.dvd_iff_mod_eq_zero] at h2 h3 h3'
  rw [← Nat.mod_mod_of_dvd p (by decide : 2 ∣ (6 : ℕ))] at h2
  rw [← Nat.mod_mod_of_dvd p (by decide : 3 ∣ (6 : ℕ))] at h3
  rw [Nat.add_mod p 2 3, ← Nat.mod_mod_of_dvd p (by decide : 3 ∣ (6 : ℕ))] at h3'
  have hlt := Nat.mod_lt p (by decide : 0 < 6)
  have hmod : p % 6 = 5 := by
    interval_cases p % 6 <;> omega
  omega

-- Split the quotient (p / 6) into two digits to keep the case splits small.
-- In each surviving case the larger summand is determined by the smaller one.
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 2048 in
private theorem finite_search (a b : ℕ) (ha : a < 17) (hb : b < 100) :
    let p := 6 * (100 * a + b) + 5
    p < 10000 → p.Prime → (p + 2).Prime → 12 < p + (p + 2) →
      ∃ q : ℕ, q.Prime ∧ (p + (p + 2) - q).Prime ∧
        q < p + (p + 2) - q ∧ q ≠ p := by
  dsimp only
  intro hbound hp hp2 hsum
  interval_cases a <;> interval_cases b
  all_goals (try norm_num at hbound)
  all_goals (try norm_num at hp)
  all_goals (try norm_num at hp2)
  all_goals (try norm_num at hsum)
  all_goals
    first
    | (refine ⟨5, ?_⟩; norm_num; done)
    | (refine ⟨7, ?_⟩; norm_num; done)
    | (refine ⟨11, ?_⟩; norm_num; done)
    | (refine ⟨13, ?_⟩; norm_num; done)
    | (refine ⟨17, ?_⟩; norm_num; done)
    | (refine ⟨19, ?_⟩; norm_num; done)
    | (refine ⟨23, ?_⟩; norm_num; done)
    | (refine ⟨29, ?_⟩; norm_num; done)
    | (refine ⟨37, ?_⟩; norm_num; done)
    | (refine ⟨43, ?_⟩; norm_num; done)

theorem finite_case : H1 := by
  intro p hbound hp hp2 hsum
  have hmod := twin_mod_six hp hp2 hsum
  let a := p / 6 / 100
  let b := p / 6 % 100
  have ha : a < 17 := by dsimp [a]; omega
  have hb : b < 100 := Nat.mod_lt _ (by decide)
  have heq : 6 * (100 * a + b) + 5 = p := by
    dsimp [a, b]
    omega
  have h := finite_search a b ha hb
  dsimp only at h
  rw [heq] at h
  obtain ⟨q, hq, hr, hlt, hne⟩ := h hbound hp hp2 hsum
  exact ⟨q, p + (p + 2) - q, hq, hr, hlt, by omega, hne⟩

end OMA.R_mse_1148543_R1
