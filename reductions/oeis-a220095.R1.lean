import OMAStatements.S_oeis_a220095

-- Reduction oeis-a220095.R1 of A220095: k with no prime between k - sqrt k and k.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a220095_R1

/-- Every k outside the seven listed ones has a prime in that window (the open core; it is a
Legendre-type statement about prime gaps near k). -/
def H1 : Prop :=
  ∀ k : ℕ, (0 < k ∧ ¬ ∃ p : ℕ, p.Prime ∧ (k : ℝ) - Real.sqrt k < p ∧ (p : ℝ) < k) → (k = 1 ∨ k = 2 ∨ k = 11 ∨ k = 29 ∨ k = 125 ∨ k = 126 ∨ k = 127)

/-- None of the seven listed k has one (a finite check: writing the prime as k - d, the real
condition k - sqrt k < p becomes d ^ 2 < k, so d stays below the square root of k). -/
def H2 : Prop :=
  ∀ k : ℕ, (k = 1 ∨ k = 2 ∨ k = 11 ∨ k = 29 ∨ k = 125 ∨ k = 126 ∨ k = 127) → (0 < k ∧ ¬ ∃ p : ℕ, p.Prime ∧ (k : ℝ) - Real.sqrt k < p ∧ (p : ℝ) < k)

/-- The real inequality k - sqrt k < p is exactly d ^ 2 < k for the gap d = k - p, which turns
the statement into a check over finitely many d. -/
lemma bridge {k : ℕ}
    (hsearch : ∀ d : ℕ, 1 ≤ d → d ^ 2 < k → ¬ (k - d).Prime) :
    ¬ ∃ p : ℕ, p.Prime ∧ (k : ℝ) - Real.sqrt k < p ∧ (p : ℝ) < k := by
  rintro ⟨p, hp, hlo, hhi⟩
  have hpk : p < k := by exact_mod_cast hhi
  have hd1 : 1 ≤ k - p := by omega
  have hcast : ((k - p : ℕ) : ℝ) = (k : ℝ) - (p : ℝ) := by
    rw [Nat.cast_sub hpk.le]
  have hlt : ((k - p : ℕ) : ℝ) < Real.sqrt k := by
    rw [hcast]
    linarith
  have hsq : ((k - p : ℕ) : ℝ) ^ 2 < (k : ℝ) := (Real.lt_sqrt (by positivity)).1 hlt
  have hsqn : (k - p) ^ 2 < k := by exact_mod_cast hsq
  exact hsearch (k - p) hd1 hsqn (by rw [show k - (k - p) = p from by omega]; exact hp)

lemma h2_true : H2 := by
  intro k hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by norm_num, bridge ?_⟩
    intro d hd1 hd2
    have hdb : d ≤ 0 := by nlinarith
    interval_cases d <;> norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro d hd1 hd2
    have hdb : d ≤ 1 := by nlinarith
    interval_cases d <;> norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro d hd1 hd2
    have hdb : d ≤ 3 := by nlinarith
    interval_cases d <;> norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro d hd1 hd2
    have hdb : d ≤ 5 := by nlinarith
    interval_cases d <;> norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro d hd1 hd2
    have hdb : d ≤ 11 := by nlinarith
    interval_cases d <;> norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro d hd1 hd2
    have hdb : d ≤ 11 := by nlinarith
    interval_cases d <;> norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro d hd1 hd2
    have hdb : d ≤ 11 := by nlinarith
    interval_cases d <;> norm_num

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a220095.main := by
  intro h1 h2
  ext k
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h1 k h, fun h => h2 k h⟩

end OMA.R_oeis_a220095_R1
