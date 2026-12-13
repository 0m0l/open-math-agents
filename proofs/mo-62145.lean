import OMAStatements.S_mo_62145

namespace OMA.S_mo_62145

private noncomputable def evaluate : R →+* ℂ :=
  LaurentPolynomial.eval₂ (RingHom.id ℂ) 1

@[simp] private theorem evaluate_tPower (n : ℤ) : evaluate (tPower n) = 1 := by
  simp [evaluate, tPower, LaurentPolynomial.eval₂_T]

private noncomputable def moment (weight : Exponent → ℂ) : Operator →+ ℂ :=
  Finsupp.liftAddHom fun i => (AddMonoidHom.mulLeft (weight i)).comp evaluate.toAddMonoidHom

@[simp] private theorem moment_single (weight : Exponent → ℂ) (i : Exponent) (c : R) :
    moment weight (Finsupp.single i c) = weight i * evaluate c := by
  simp [moment]

private noncomputable abbrev constantMoment := moment (fun _ => 1)
private noncomputable abbrev mMoment := moment (fun i => (i.2 : ℂ))

/-- Reflection reverses the first moment in the `M` exponent. -/
private theorem reflection_moment (p : Operator) :
    mMoment (reflection p) = -mMoment p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq, add_comm]
  | single i c =>
    simp [reflection, Finsupp.smul_single, smul_eq_mul]

private theorem leftMonomial_moment (c : R) (i : Exponent) (p : Operator) :
    mMoment (leftMonomial c i p) =
      evaluate c * (mMoment p + (i.2 : ℂ) * constantMoment p) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq]; ring
  | single j d =>
    simp [leftMonomial, Finsupp.smul_single, smul_eq_mul, Int.cast_add]
    ring

private theorem constantMoment_annihilator (f : Sequence)
    (hf : ∀ n, evaluate (f n) = (n : ℂ)) (p : Operator) (hp : Annihilates f p) :
    constantMoment p = 0 := by
  have calculate (q : Operator) :
      evaluate (applyAt f 1 q) - evaluate (applyAt f 0 q) = constantMoment q := by
    induction q using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq =>
      simp only [map_add]
      linear_combination hp + hq
    -- After specialization the values at two consecutive indices differ by one.
    | single i c => simp [applyAt, smul_eq_mul, hf, Int.cast_add]; ring
  rw [← calculate, hp 1, hp 0, map_zero, sub_self]

private theorem symmetricGenerated_moment (f : Sequence)
    (hf : ∀ n, evaluate (f n) = (n : ℂ)) (p : Operator) (hp : p ∈ symmetricGenerated f) :
    mMoment p = 0 := by
  have contained : symmetricGenerated f ≤ mMoment.ker := by
    apply (AddSubgroup.closure_le _).2
    rintro _ ⟨c, i, q, hs, ha, rfl⟩
    change mMoment (leftMonomial c i q) = 0
    have h := reflection_moment q
    rw [hs] at h
    have hz : mMoment q = 0 := by linear_combination h / 2
    rw [leftMonomial_moment, hz, constantMoment_annihilator f hf q ha]
    simp
  exact contained hp

/-- The nonnegative half of an odd solution of the recurrence. -/
private noncomputable def pos : ℕ → R
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3 + (tPower 1 - tPower (-1))
  | k + 4 =>
      pos k + 2 * pos (k + 3) - 2 * pos (k + 1) +
        (tPower ((k : ℤ) + 2) - tPower (-((k : ℤ) + 2))) * pos (k + 2)

private noncomputable def seq : Sequence
  | .ofNat n => pos n
  | .negSucc n => -pos (n + 1)

private theorem seq_odd (n : ℤ) : seq (-n) = -seq n := by
  cases n with
  | ofNat k =>
    cases k with
    | zero => simp [seq, pos]
    | succ k =>
      rw [show -(Int.ofNat (k + 1)) = Int.negSucc k by
        simp [Int.negSucc_eq, Nat.cast_add]]
      rfl
  | negSucc k =>
    rw [show -(Int.negSucc k) = Int.ofNat (k + 1) by
      simp [Int.negSucc_eq, Nat.cast_add]]
    simp [seq]

private theorem evaluate_pos : ∀ k : ℕ, evaluate (pos k) = (k : ℂ)
  | 0 => by simp [pos]
  | 1 => by simp [pos]
  | 2 => by norm_num [pos, map_ofNat]
  | 3 => by norm_num [pos, map_ofNat]
  | k + 4 => by
      rw [pos]
      simp [evaluate_pos k, evaluate_pos (k + 3), evaluate_pos (k + 1), Nat.cast_add, map_ofNat]
      ring

private theorem evaluate_seq (n : ℤ) : evaluate (seq n) = (n : ℂ) := by
  cases n <;> simp [seq, evaluate_pos, Int.cast_negSucc]

private noncomputable def recurrence (n : ℤ) : R :=
  seq (n + 2) - seq (n - 2) - 2 * seq (n + 1) + 2 * seq (n - 1) -
    (tPower n - tPower (-n)) * seq n

private theorem recurrence_neg (n : ℤ) : recurrence (-n) = recurrence n := by
  unfold recurrence
  rw [show -n + 2 = -(n - 2) by omega, show -n - 2 = -(n + 2) by omega,
    show -n + 1 = -(n - 1) by omega, show -n - 1 = -(n + 1) by omega]
  simp only [seq_odd, neg_neg]
  ring

private theorem recurrence_nat (n : ℕ) : recurrence (n : ℤ) = 0 := by
  match n with
  | 0 =>
    change seq 2 - seq (-2) - 2 * seq 1 + 2 * seq (-1) -
      (tPower 0 - tPower 0) * seq 0 = 0
    rw [seq_odd 2, seq_odd 1]
    norm_num [seq, pos]
  | 1 =>
    change seq 3 - seq (-1) - 2 * seq 2 + 2 * seq 0 -
      (tPower 1 - tPower (-1)) * seq 1 = 0
    rw [seq_odd 1]
    norm_num [seq, pos]
    ring
  | k + 2 =>
    have h0 : ((k + 2 : ℕ) : ℤ) - 2 = (k : ℤ) := by omega
    have h1 : ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) := by omega
    have h3 : ((k + 2 : ℕ) : ℤ) + 1 = ((k + 3 : ℕ) : ℤ) := by omega
    have h4 : ((k + 2 : ℕ) : ℤ) + 2 = ((k + 4 : ℕ) : ℤ) := by omega
    unfold recurrence
    rw [h0, h1, h3, h4]
    change pos (k + 4) - pos k - 2 * pos (k + 3) + 2 * pos (k + 1) -
      (tPower ((k : ℤ) + 2) - tPower (-((k : ℤ) + 2))) * pos (k + 2) = 0
    rw [pos]
    ring

private theorem recurrence_zero (n : ℤ) : recurrence n = 0 := by
  cases n with
  | ofNat k => exact recurrence_nat k
  | negSucc k =>
    rw [Int.negSucc_eq, recurrence_neg]
    exact recurrence_nat (k + 1)

/-- The annihilator with a nonzero first moment in the `M` variable. -/
private noncomputable def operator : Operator :=
  Finsupp.single (2, 0) 1 - Finsupp.single (-2, 0) 1 - Finsupp.single (1, 0) 2 +
    Finsupp.single (-1, 0) 2 - Finsupp.single (0, 1) 1 + Finsupp.single (0, -1) 1

private theorem operator_annihilates : Annihilates seq operator := by
  intro n
  have one : tPower 0 = 1 := LaurentPolynomial.T_zero
  simp [operator, applyAt, smul_eq_mul, one, ← sub_eq_add_neg]
  convert recurrence_zero n using 1
  unfold recurrence
  ring

private theorem operator_moment : mMoment operator = -2 := by
  norm_num [operator]

theorem counterexample : ¬ (∀ f : Sequence, (∀ n, f (-n) = -f n) →
    ∀ p : Operator, Annihilates f p → p ∈ symmetricGenerated f) := by
  intro h
  have hm := symmetricGenerated_moment seq evaluate_seq operator
    (h seq seq_odd operator operator_annihilates)
  rw [operator_moment] at hm
  norm_num at hm

end OMA.S_mo_62145

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_62145.main) :=
  OMA.S_mo_62145.counterexample
