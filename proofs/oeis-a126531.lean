import OMAStatements.S_oeis_a126531

namespace OMA.DigitWalks
open OMA.S_oeis_a126531 Finset PowerSeries

private abbrev Digit := Fin 10
private abbrev Word (n : ℕ) := Fin n → Digit

private def advance : (Digit → ℤ) →ₗ[ℤ] (Digit → ℤ) where
  toFun f d := ∑ e : Digit, (if adjOk d e then 1 else 0) * f e
  map_add' f g := by
    ext d
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' z f := by
    ext d
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun i _ => by ring

private def counts : ℕ → Digit → ℤ
  | 0 => fun _ => 1
  | n+1 => advance (counts n)

private theorem counts_succ (n : ℕ) : counts (n+1) = advance (counts n) := rfl

private theorem sumHead {n : ℕ} (f : Word (n+1) → ℤ) :
    ∑ x, f x = ∑ d : Digit, ∑ y : Word n, f (Fin.cons d y) := by
  rw [← (Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Digit)) f)]
  exact Fintype.sum_prod_type _

private def admissible (x : Word n) : Prop := (List.ofFn x).IsChain adjOk

private instance (x : Word n) : Decidable (admissible x) := by
  unfold admissible
  infer_instance

private theorem admissible_cons (d e : Digit) (x : Word n) :
    admissible (Fin.cons d (Fin.cons e x)) ↔ adjOk d e ∧ admissible (Fin.cons e x) := by
  simp only [admissible, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.isChain_cons_cons]

private theorem valid_iff (x : Word n) : isValid n x ↔ admissible x := by
  simp only [isValid, admissible, List.isChain_iff_getElem, List.length_ofFn, List.getElem_ofFn]
  constructor
  · intro h i hi
    exact h ⟨i, by omega⟩
  · intro h i
    exact h i.val (by have hi := i.isLt; omega)

private def countFrom (d : Digit) (n : ℕ) : ℤ :=
  ∑ x : Word n, if admissible (Fin.cons d x) then 1 else 0

private theorem countFrom_eq (n : ℕ) (d : Digit) : countFrom d n = counts n d := by
  induction n generalizing d with
  | zero => simp [countFrom, counts, admissible]
  | succ n ih =>
    unfold countFrom
    rw [sumHead]
    change _ = ∑ e : Digit, (if adjOk d e then 1 else 0) * counts n e
    apply sum_congr rfl
    intro e _
    simp only [admissible_cons]
    by_cases h : adjOk d e
    · simp [h, ← ih e, countFrom]
    · simp [h]

private theorem a_succ (n : ℕ) : (a (n+1) : ℤ) = ∑ d, counts n d := by
  simp only [a, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sumHead]
  apply sum_congr rfl
  intro d _
  rw [← countFrom_eq]
  apply sum_congr rfl
  intro x _
  exact if_congr (valid_iff _) rfl rfl

private theorem a_zero : a 0 = 1 := by decide +kernel

-- A linear transition preserves any recurrence satisfied by the initial vectors.
private def relationAt (n : ℕ) : Digit → ℤ :=
  counts (n+5) + (-8 : ℤ) • counts (n+4) + (-3 : ℤ) • counts (n+3) + (9 : ℤ) • counts (n+2) + counts (n+1) + (-2 : ℤ) • counts (n)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem vectorRec (n : ℕ) : relationAt n = 0 := by
  induction n with
  | zero =>
    ext d
    fin_cases d <;> decide +kernel
  | succ n ih =>
    have h := congrArg (fun v => advance v) ih
    simpa only [relationAt, map_add, map_smul, map_zero, ← counts_succ] using h

private theorem shifted (m : ℕ) :
    (1) * (a (m+6) : ℤ) + (-8) * (a (m+5) : ℤ) + (-3) * (a (m+4) : ℤ) + (9) * (a (m+3) : ℤ) + (1) * (a (m+2) : ℤ) + (-2) * (a (m+1) : ℤ) = 0 := by
  have h := congrArg (fun v : Digit → ℤ => ∑ d, v d) (vectorRec m)
  simp only [relationAt, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← a_succ, Finset.sum_const_zero] at h
  linear_combination h

private theorem a_rat (n : ℕ) :
    (a (n+1) : ℚ) = ((∑ d, counts n d : ℤ) : ℚ) := by
  exact_mod_cast a_succ n

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem generating : mk (fun n => (a n : ℚ)) * ((1 + X) * (1 - 9 * X + 6 * X ^ 2 + 3 * X ^ 3 - 2 * X ^ 4)) = (1 - X) * (1 + 3 * X - X ^ 3) := by
  have e : ∀ (c : ℕ) [c.AtLeastTwo] k (p : ℚ⟦X⟧), coeff k (OfNat.ofNat c * p) = OfNat.ofNat c * coeff k p :=
    fun c _ k p => by rw [← map_ofNat C, coeff_C_mul]
  ext n
  rw [show ∀ g : ℚ⟦X⟧, g * ((1 + X) * (1 - 9 * X + 6 * X ^ 2 + 3 * X ^ 3 - 2 * X ^ 4)) = g - 8 * (g * X) - 3 * (g * X ^ 2) + 9 * (g * X ^ 3) + g * X ^ 4 - 2 * (g * X ^ 5) by intro; ring, show ((1 - X) * (1 + 3 * X - X ^ 3) : ℚ⟦X⟧) = 1 + 2 * X - 3 * X ^ 2 - X ^ 3 + X ^ 4 by ring]
  by_cases hn : n ≤ 5
  · interval_cases n <;> simp [e, coeff_mul_X_pow', coeff_X_pow, coeff_X, a_rat] <;> decide +kernel
  · obtain ⟨m,rfl⟩ : ∃ m, n = m+6 := ⟨n-6, by omega⟩
    have h : (1) * (a (m+6) : ℚ) + (-8) * (a (m+5) : ℚ) + (-3) * (a (m+4) : ℚ) + (9) * (a (m+3) : ℚ) + (1) * (a (m+2) : ℚ) + (-2) * (a (m+1) : ℚ) = 0 := by exact_mod_cast shifted m
    simp [e, coeff_mul_X_pow', coeff_X_pow, coeff_X]
    linear_combination h

end OMA.DigitWalks

open OMA.S_oeis_a126531 OMA.DigitWalks in
theorem OMA.solution : type_of% @OMA.S_oeis_a126531.main := by
  refine ⟨generating, ?_⟩
  intro n hn
  by_cases hs : n = 5
  · subst n
    simp only [a_zero, a_succ] <;> decide +kernel
  obtain ⟨m, rfl⟩ : ∃ m, n = m+6 := ⟨n-6, by omega⟩
  have h := shifted m
  simp
  linear_combination h
