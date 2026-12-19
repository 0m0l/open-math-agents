import OMAStatements.S_oeis_a309952

/-! Ivan Ianakiev's first-occurrence question, OEIS A309952. Following the
first proof and shortenings in #15811, #28724, #64971 and #202744, use
Florian Lang's four residue classes to locate the first two preimages. -/

open OMA.S_oeis_a309952

private theorem contract (n : ℕ) :
    a n = 2 * a (n / 4) + min (n % 4) (3 - n % 4) := by
  by_cases h : n < 2
  · interval_cases n <;> decide
  · unfold a
    rw [Nat.digits_def' (by decide) (by omega), Nat.digits_def' (by decide) (by omega),
      Nat.div_div_eq_div_mul, pairXor, Nat.ofDigits_cons]
    have digit : ∀ r : Fin 4, r.val % 2 ^^^ r.val / 2 = min r.val (3 - r.val) := by decide
    rw [← digit ⟨n % 4, by omega⟩, add_comm]
    dsimp only
    congr 2 <;> omega

private theorem expand (k : ℕ) : mdb k = 4 * mdb (k / 2) + k % 2 := by
  obtain rfl | h := Nat.eq_zero_or_pos k
  · rfl
  · rw [mdb, Nat.digits_def' (by decide) h, Nat.ofDigits_cons, add_comm, mdb]

/-- The first two preimages share all but their lowest base-four digit.
Below the upper endpoint, division by four puts us at or below the first
preimage of k / 2. The induction hypothesis identifies that quotient,
and reflection of the lowest digit gives the two possible remainders. -/
private theorem firstTwo (k m : ℕ) :
    let x := mdb k
    let y := x + 3 - 2 * (k % 2)
    m ≤ y → (a m = k ↔ m = x ∨ m = y) := by
  dsimp only
  induction k using Nat.strong_induction_on generalizing m with
  | h k ih =>
    obtain rfl | hk := Nat.eq_zero_or_pos k
    · intro hm
      change m ≤ 3 at hm
      interval_cases m <;> decide
    have h := ih (k / 2) (by omega) (m / 4)
    rw [expand k, contract m]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a309952.main := by
  intro k
  refine ⟨(firstTwo k _ (by omega)).2 (Or.inl rfl), ?_⟩
  intro m hm
  have := firstTwo k m
  omega
