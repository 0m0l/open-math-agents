import OMAReductions.R_Irrational_irrational_e_plus_pi_R1

/-!
# Complementary factorial digits

The digit in radix n + 1 of a real x is the floor of (n + 1) times
the fractional part of n! x. An exact rational relation with denominator
q would force the fractional parts for e and π to sum to one once n ≥ q.
The strict tail bounds for e then force the digit of π to equal n - 1.
A cofinal set of exceptions rules out all exact relations, so the small
linear forms obtained by approximation are nonzero.
-/

namespace OMA.R_Irrational_irrational_e_plus_pi_R1_H2_R1

/-- The factorial tail for e lies strictly inside the digit-one interval. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
    let t := ((n : ℝ) + 1) * Int.fract ((n.factorial : ℝ) * Real.exp 1)
    1 < t ∧ t < 2

/-- The factorial digits of π deviate arbitrarily late from the penultimate digit. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧
    ⌊((n : ℝ) + 1) * Int.fract ((n.factorial : ℝ) * Real.pi)⌋ ≠ (n : ℤ) - 1

lemma complement {x y : ℝ} {m : ℤ} (h : x + y = m)
    (hx : 0 < Int.fract x) : Int.fract x + Int.fract y = 1 := by
  have hsum : Int.fract x + Int.fract y = ((m - ⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) := by
    push_cast
    linarith [Int.floor_add_fract x, Int.floor_add_fract y]
  have hpos : (0 : ℝ) < ((m - ⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) := by
    rw [← hsum]
    exact add_pos_of_pos_of_nonneg hx (Int.fract_nonneg y)
  have hlt : ((m - ⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) < 2 := by
    rw [← hsum]
    linarith [Int.fract_lt_one x, Int.fract_lt_one y]
  have ha : 0 < m - ⌊x⌋ - ⌊y⌋ := by exact_mod_cast hpos
  have hb : m - ⌊x⌋ - ⌊y⌋ < 2 := by exact_mod_cast hlt
  rw [hsum, show m - ⌊x⌋ - ⌊y⌋ = 1 by omega, Int.cast_one]

lemma no_exact_relation (he : H1) (hπ : H2) {q : ℕ} (hq : 0 < q) (p : ℤ) :
    (q : ℝ) * (Real.exp 1 + Real.pi) ≠ p := by
  intro h
  obtain ⟨B, hB⟩ := he
  obtain ⟨n, hn, hdigit⟩ := hπ (max B q)
  obtain ⟨r, hr⟩ := Nat.dvd_factorial hq (show q ≤ n by omega)
  let x := (n.factorial : ℝ) * Real.exp 1
  let y := (n.factorial : ℝ) * Real.pi
  have hxy : x + y = (((r : ℤ) * p : ℤ) : ℝ) := by
    unfold x y
    rw [hr]
    push_cast
    linear_combination (r : ℝ) * h
  have hb : 1 < ((n : ℝ) + 1) * Int.fract x ∧
      ((n : ℝ) + 1) * Int.fract x < 2 := hB n (by omega)
  have hx : 0 < Int.fract x := by
    by_contra! hle
    have hz := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (n : ℝ) + 1 by positivity) hle
    linarith [hb.1]
  have hsum := congrArg (fun z : ℝ => ((n : ℝ) + 1) * z) (complement hxy hx)
  change ((n : ℝ) + 1) * (Int.fract x + Int.fract y) = ((n : ℝ) + 1) * 1 at hsum
  apply hdigit
  change ⌊((n : ℝ) + 1) * Int.fract y⌋ = (n : ℤ) - 1
  apply Int.floor_eq_iff.mpr
  push_cast
  constructor <;> linarith [hb.1, hb.2]

theorem main : H1 → H2 → OMA.R_Irrational_irrational_e_plus_pi_R1.H2 := by
  intro he hπ n
  obtain ⟨q, hq, _, herr⟩ := Real.exists_nat_abs_mul_sub_round_le
    (Real.exp 1 + Real.pi) (Nat.succ_pos n)
  refine ⟨round ((q : ℝ) * (Real.exp 1 + Real.pi)), q,
    abs_pos.mpr (sub_ne_zero.mpr (no_exact_relation he hπ hq _)), ?_⟩
  apply lt_of_le_of_lt herr
  rw [Nat.cast_succ, ← one_div]
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

end OMA.R_Irrational_irrational_e_plus_pi_R1_H2_R1
