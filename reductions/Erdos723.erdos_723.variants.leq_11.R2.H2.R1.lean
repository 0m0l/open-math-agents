import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R2

/-!
# Reduction of the "no plane of order 6" step to Bruck–Ryser
Credit: @

Step `H2` of the merged reduction `Erdos723.erdos_723.variants.leq_11.R2` asks that there is
no finite projective plane of order `6`.  The solved theorem
`Erdos723.erdos_723.variants.bruck_ryser` states that for every projective plane of order
`n` with `n ≡ 1` or `n ≡ 2 (mod 4)`, the integer `n` is a sum of two squares.  Since
`6 ≡ 2 (mod 4)` and `6` is not a sum of two squares, the plane of order `6` cannot exist.

`H1` is the full Bruck–Ryser theorem, `H2` the deduction of the step by the arithmetic fact
that `6` is not a sum of two squares.  Both the arithmetic lemma and `H2` are proved, so the
implication is checked by the kernel.
-/

open Configuration

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R2_H2_R1

/-- The full Bruck–Ryser theorem, as in `erdos_723.variants.bruck_ryser`. -/
def H1 : Prop :=
  ∀ {P L : Type} [Membership P L] [Fintype P] [Fintype L]
    (n : ℕ) (pp : ProjectivePlane P L), pp.order = n →
    (n ≡ 1 [MOD 4] ∨ n ≡ 2 [MOD 4]) → ∃ a b : ℕ, n = a ^ 2 + b ^ 2

/-- No projective plane of order `6`. -/
def H2 : Prop :=
  (∀ {P L : Type} [Membership P L] [Fintype P] [Fintype L]
    (n : ℕ) (pp : ProjectivePlane P L), pp.order = n →
    (n ≡ 1 [MOD 4] ∨ n ≡ 2 [MOD 4]) → ∃ a b : ℕ, n = a ^ 2 + b ^ 2) →
  ∀ {P L : Type} [Membership P L] [Fintype P] [Fintype L]
    (pp : ProjectivePlane P L), pp.order = 6 → False

/-- `H1` is exactly the solved theorem `erdos_723.variants.bruck_ryser`. -/
lemma H1_holds : H1 :=
  fun n pp hp hmod => Erdos723.erdos_723.variants.bruck_ryser n pp hp hmod

/-- `6` is not a sum of two natural squares. -/
lemma six_not_sum_two_squares : ¬ ∃ a b : ℕ, 6 = a ^ 2 + b ^ 2 := by
  rintro ⟨a, b, h⟩
  have ha6 : a ^ 2 ≤ 6 := by nlinarith [Nat.zero_le (b ^ 2)]
  have hb6 : b ^ 2 ≤ 6 := by nlinarith [Nat.zero_le (a ^ 2)]
  have ha : a < 3 := by nlinarith
  have hb : b < 3 := by nlinarith
  interval_cases a <;> interval_cases b <;> norm_num at h

/-- The written implication, proved from Bruck–Ryser. -/
lemma H2_holds : H2 := by
  intro h1 P L _ _ _ pp hp
  have h6 : (6 : ℕ) ≡ 2 [MOD 4] := by decide
  exact six_not_sum_two_squares (h1 6 pp hp (Or.inr h6))

theorem main : H1 → H2 →
    OMA.R_Erdos723_erdos_723_variants_leq_11_R2.H2 := by
  intro h1 h2
  exact h2 h1

end OMA.R_Erdos723_erdos_723_variants_leq_11_R2_H2_R1
