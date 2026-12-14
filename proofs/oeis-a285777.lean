import OMAStatements.S_oeis_a285777

namespace OMA.S_oeis_a285777

open PowerSeries



/-- The pattern: stages 0 to 3 explicitly, and from stage 4 on the plane is uniform, OFF at even
stages and ON at odd ones. -/
def P : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | 1, x, y => decide (2 ≤ x.natAbs + y.natAbs)
  | 2, x, y => decide (x.natAbs + y.natAbs ≤ 1)
  | 3, x, y => !decide ((x = 0 ∧ (y = 0 ∨ y.natAbs = 2)) ∨ (y = 0 ∧ x.natAbs = 2))
  | m + 4, _, _ => decide (m % 2 = 1)

theorem P_four (m : ℕ) (x y : ℤ) : P (m + 4) x y = decide (m % 2 = 1) := rfl

/-- Away from the origin every stage has the background value, ON exactly at odd stages. -/
theorem P_far (t : ℕ) (u v : ℤ) (h : 3 ≤ u.natAbs + v.natAbs) :
    P t u v = decide (t % 2 = 1) := by
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ 4 ≤ t) with rfl | rfl | rfl | rfl | h4
  · exact decide_eq_false (by omega)
  · exact decide_eq_true (by omega)
  · exact decide_eq_false (by omega)
  · show (!decide ((u = 0 ∧ (v = 0 ∨ v.natAbs = 2)) ∨ (v = 0 ∧ u.natAbs = 2))) = _
    rw [decide_eq_false (by omega)]; rfl
  · obtain ⟨m, rfl⟩ : ∃ m, t = m + 4 := ⟨t - 4, by omega⟩
    rw [P_four, show (m + 4) % 2 = m % 2 by omega]

/-- One step of Rule 89 maps the pattern at stage t to the pattern at stage t + 1. -/
theorem step (t : ℕ) (x y : ℤ) :
    Nat.testBit 89 ((P t x y).toNat + 2 * ((P t (x - 1) y).toNat + (P t (x + 1) y).toNat +
      (P t x (y - 1)).toNat + (P t x (y + 1)).toNat)) = P (t + 1) x y := by
  rcases (by omega : t < 4 ∨ 4 ≤ t) with ht | ht
  · rcases (by omega : x.natAbs + y.natAbs ≤ 3 ∨ 4 ≤ x.natAbs + y.natAbs) with h | h
    · have hx1 : -3 ≤ x := by omega
      have hx2 : x ≤ 3 := by omega
      have hy1 : -3 ≤ y := by omega
      have hy2 : y ≤ 3 := by omega
      interval_cases t <;> interval_cases x <;> interval_cases y <;> rfl
    · rw [P_far t x y (by omega), P_far t (x - 1) y (by omega), P_far t (x + 1) y (by omega),
        P_far t x (y - 1) (by omega), P_far t x (y + 1) (by omega),
        P_far (t + 1) x y (by omega), show (t + 1) % 2 = (t % 2 + 1) % 2 by omega]
      have hr : t % 2 < 2 := Nat.mod_lt _ (by norm_num)
      generalize t % 2 = r at *
      interval_cases r <;> rfl
  · obtain ⟨m, rfl⟩ : ∃ m, t = m + 4 := ⟨t - 4, by omega⟩
    rw [show m + 4 + 1 = m + 1 + 4 by ring]
    simp only [P_four]
    rw [show (m + 1) % 2 = (m % 2 + 1) % 2 by omega]
    have hr : m % 2 < 2 := Nat.mod_lt _ (by norm_num)
    generalize m % 2 = r at *
    interval_cases r <;> rfl

/-- Stage t is the pattern `P t`. -/
theorem state_eq (t : ℕ) : ∀ x y, state t x y = P t x y := by
  induction t with
  | zero => intro x y; rfl
  | succ t ih =>
    intro x y
    show Nat.testBit 89 _ = _
    rw [ih, ih, ih, ih, ih]
    exact step t x y

/-- From stage 4 on, every diagonal cell is ON exactly at odd stages. -/
theorem diag (n k : ℕ) (hn : 4 ≤ n) : state n (k : ℤ) (k : ℤ) = decide (n % 2 = 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [state_eq, P_four, show (m + 4) % 2 = m % 2 by omega]

theorem a_eq (n : ℕ) : a n = ∑ k ∈ Finset.range (n + 1), if P n (k : ℤ) (k : ℤ) then 2 ^ k else 0 := by
  simp only [a, state_eq]

theorem geom (n : ℕ) : ∑ k ∈ Finset.range n, (2 : ℤ) ^ k = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

theorem a_even (n : ℕ) (hn : 4 ≤ n) (he : n % 2 = 0) : a n = 0 := by
  unfold a
  refine Finset.sum_eq_zero (fun k _ => ?_)
  rw [diag n k hn, he]
  rfl

theorem a_odd (n : ℕ) (hn : 4 ≤ n) (ho : n % 2 = 1) : (a n : ℤ) = 2 ^ (n + 1) - 1 := by
  have e : a n = ∑ k ∈ Finset.range (n + 1), 2 ^ k := by
    unfold a
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [diag n k hn, ho]
    rfl
  rw [e, ← geom]
  push_cast
  rfl

theorem recurrence (n : ℕ) (hn : 7 < n) :
    (a n : ℤ) = 5 * a (n - 2) - 4 * a (n - 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
  simp only [Nat.reduceSubDiff]
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;>
    simp (disch := omega) only [a_even, a_odd] <;> push_cast <;> ring

theorem gf : mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X)) =
    1 + 2 * X - 4 * X ^ 2 + 4 * X ^ 3 - X ^ 4 + X ^ 5 + 4 * X ^ 6 - 4 * X ^ 7 := by
  have hr : ∀ m, (a (m + 8) : ℤ) = 5 * a (m + 6) - 4 * a (m + 4) := fun m => by
    simpa using recurrence (m + 8) (by omega)
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ : a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 1 ∧ a 3 = 14 ∧ a 4 = 0 ∧
      a 5 = 63 ∧ a 6 = 0 ∧ a 7 = 255 := by
    simp only [a_eq]
    decide
  have e : ∀ (c : ℕ) [c.AtLeastTwo] k (p : ℤ⟦X⟧), coeff k (OfNat.ofNat c * p) = OfNat.ofNat c * coeff k p :=
    fun c _ k p => by rw [← map_ofNat C, coeff_C_mul]
  ext k
  rw [show ∀ g : ℤ⟦X⟧, g * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X)) =
    g - 5 * (g * X ^ 2) + 4 * (g * X ^ 4) by intro; ring]
  rcases Nat.lt_or_ge k 8 with h | h
  · interval_cases k <;> simp [e, coeff_mul_X_pow', coeff_X_pow, coeff_X, v0, v1, v2, v3, v4, v5, v6, v7,
      -coeff_zero_eq_constantCoeff] <;> norm_num
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 8 := ⟨k - 8, by omega⟩
    simp [e, coeff_mul_X_pow', coeff_X_pow, coeff_X, hr, -coeff_zero_eq_constantCoeff] <;> ring

/-- All four of Barker's conjectures. -/
theorem conjecture :
    mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X)) =
      1 + 2 * X - 4 * X ^ 2 + 4 * X ^ 3 - X ^ 4 + X ^ 5 + 4 * X ^ 6 - 4 * X ^ 7 ∧
    (∀ n : ℕ, 3 < n → Even n → a n = 0) ∧
    (∀ n : ℕ, 3 < n → Odd n → (a n : ℤ) = 2 ^ (n + 1) - 1) ∧
    (∀ n : ℕ, 7 < n → (a n : ℤ) = 5 * a (n - 2) - 4 * a (n - 4)) :=
  ⟨gf, fun n hn he => a_even n hn (Nat.even_iff.mp he),
    fun n hn ho => a_odd n hn (Nat.odd_iff.mp ho), recurrence⟩

end OMA.S_oeis_a285777

theorem OMA.solution : type_of% @OMA.S_oeis_a285777.main :=
  OMA.S_oeis_a285777.conjecture
