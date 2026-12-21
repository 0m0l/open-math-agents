import OMAStatements.S_oeis_a284672

/-!
# Reduction of OEIS A284672 (exponents k with 7^k containing all ten digits)

`OMA.S_oeis_a284672.main` states `a n = n + 34` for `n > 27`, where `a n = Nat.nth Pan (n - 1)` and
`Pan k` says that 7^k contains all ten decimal digits, together with the generating function of the
sequence (an identity of formal power series with the denominator cleared). Both parts follow from:
the exponents below 62 with `Pan` are exactly the 27 listed ones, and every k ≥ 62 has `Pan`. We
split the second part by the size of k:

* `H1`: the list of exponents below 62, and `Pan k` for 62 ≤ k ≤ 10000. This is a finite
  computation; the step proof checks it in the Lean kernel (a structural digit list for k < 62, and a
  structural walk over the last 200 decimal digits of 7^k on the range).
* `H2`: `Pan k` for every k > 10000. This is the open part of the conjecture; nothing beyond numerical
  evidence is known.

`main` derives the values of `a` from `Nat.nth_count` and checks the power series identity
coefficient by coefficient.
-/

namespace OMA.R_oeis_a284672_R1

open PowerSeries

/-- The verified part: the exponents below 62, and the range 62 ≤ k ≤ 10000. -/
def H1 : Prop :=
  (∀ k : ℕ, k < 62 → (OMA.S_oeis_a284672.Pan k ↔
      k ∈ [18, 27, 34, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56,
        57, 58, 59, 60])) ∧
    ∀ k : ℕ, 62 ≤ k → k ≤ 10000 → OMA.S_oeis_a284672.Pan k

/-- The open tail. -/
def H2 : Prop :=
  ∀ k : ℕ, 10000 < k → OMA.S_oeis_a284672.Pan k

lemma sq_eq : (X - 1 : PowerSeries ℤ) ^ 2 = X * X - X - X + 1 := by ring

lemma coeff_zero_sq (f : ℕ → ℤ) : coeff 0 (mk f * (X - 1) ^ 2) = f 0 := by
  rw [sq_eq]
  simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub, coeff_zero_mul_X, coeff_mk]
  ring

lemma coeff_one_sq (f : ℕ → ℤ) : coeff 1 (mk f * (X - 1) ^ 2) = f 1 - 2 * f 0 := by
  rw [sq_eq]
  simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub, coeff_succ_mul_X, coeff_mk,
    coeff_zero_mul_X]
  ring

lemma coeff_add_two_sq (f : ℕ → ℤ) (n : ℕ) :
    coeff (n + 2) (mk f * (X - 1) ^ 2) = f n - 2 * f (n + 1) + f (n + 2) := by
  rw [sq_eq]
  simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub, coeff_succ_mul_X, coeff_mk]
  ring

lemma rhs_coeff (n : ℕ) :
    coeff (n + 1) (X * (-X ^ 28 + X ^ 27 - X ^ 7 + X ^ 6 - X ^ 4 - 5 * X ^ 3 - 2 * X ^ 2 - 9 * X + 18) :
      PowerSeries ℤ) =
      (if n = 28 then -1 else 0) + (if n = 27 then 1 else 0) - (if n = 7 then 1 else 0) +
        (if n = 6 then 1 else 0) - (if n = 4 then 1 else 0) - 5 * (if n = 3 then 1 else 0) -
        2 * (if n = 2 then 1 else 0) - 9 * (if n = 1 then 1 else 0) + 18 * (if n = 0 then 1 else 0) := by
  rw [coeff_succ_X_mul]
  simp only [← map_ofNat (C (R := ℤ)), map_add, map_sub, map_neg, coeff_C_mul, coeff_X_pow, coeff_C,
    coeff_X]
  split_ifs <;> simp_all

lemma nth_small : ∀ i : ℕ, i < 27 →
    Nat.count (fun k : ℕ => k ∈ [18, 27, 34, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51,
      52, 53, 54, 55, 56, 57, 58, 59, 60] ∨ 62 ≤ k)
      ([18, 27, 34, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58,
        59, 60].getD i 0) = i := by
  decide

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a284672.main := by
  intro h1 h2
  have hQ : OMA.S_oeis_a284672.Pan = fun k : ℕ => k ∈ [18, 27, 34, 36, 37, 38, 40, 41, 42, 43, 44, 45,
      46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] ∨ 62 ≤ k := by
    funext k
    apply propext
    by_cases hk : k < 62
    · rw [h1.1 k hk]
      constructor
      · exact Or.inl
      · rintro (h | h)
        · exact h
        · omega
    · constructor
      · intro _
        exact Or.inr (by omega)
      · intro _
        by_cases h : k ≤ 10000
        · exact h1.2 k (by omega) h
        · exact h2 k (by omega)
  have ha : ∀ n, OMA.S_oeis_a284672.a n = Nat.nth (fun k : ℕ => k ∈ [18, 27, 34, 36, 37, 38, 40, 41,
      42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] ∨ 62 ≤ k) (n - 1) := by
    intro n
    unfold OMA.S_oeis_a284672.a
    rw [hQ]
  have hbig : ∀ n : ℕ, 27 < n → OMA.S_oeis_a284672.a n = n + 34 := by
    intro n hn
    rw [ha]
    have h62 : Nat.count (fun k : ℕ => k ∈ [18, 27, 34, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48,
        49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] ∨ 62 ≤ k) 62 = 27 := by
      decide
    have hc : Nat.count (fun k : ℕ => k ∈ [18, 27, 34, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48,
        49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] ∨ 62 ≤ k) (n + 34) = n - 1 := by
      rw [show n + 34 = 62 + (n - 28) by omega, Nat.count_add, h62, Nat.count_eq_card_filter_range,
        Finset.filter_true_of_mem (fun k _ => Or.inr (by omega)), Finset.card_range]
      omega
    rw [← hc]
    exact Nat.nth_count (Or.inr (by omega))
  have hsmall : ∀ n : ℕ, 1 ≤ n → n ≤ 27 → OMA.S_oeis_a284672.a n = [18, 27, 34, 36, 37, 38, 40, 41, 42,
      43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60].getD (n - 1) 0 := by
    intro n hn1 hn2
    rw [ha]
    have hm : ([18, 27, 34, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55,
        56, 57, 58, 59, 60].getD (n - 1) 0) ∈ [18, 27, 34, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48,
        49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] := by
      have : n - 1 < 27 := by omega
      interval_cases (n - 1) <;> decide
    calc Nat.nth _ (n - 1) = Nat.nth _ (Nat.count _ _) := by rw [nth_small (n - 1) (by omega)]
      _ = _ := Nat.nth_count (Or.inl hm)
  refine ⟨hbig, ?_⟩
  have he : ∀ n : ℕ, (if n = 0 then (0 : ℤ) else (OMA.S_oeis_a284672.a n : ℤ)) =
      if n = 0 then 0 else if n ≤ 27 then (([18, 27, 34, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48,
        49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60].getD (n - 1) 0 : ℕ) : ℤ) else (n : ℤ) + 34 := by
    intro n
    by_cases h0 : n = 0
    · simp [h0]
    · by_cases h27 : n ≤ 27
      · rw [if_neg h0, if_neg h0, if_pos h27, hsmall n (by omega) h27]
      · rw [if_neg h0, if_neg h0, if_neg h27, hbig n (by omega)]
        push_cast
        ring
  ext m
  rcases m with _ | _ | n
  · rw [coeff_zero_sq, he]
    simp
  · have h := rhs_coeff 0
    simp only [zero_add] at h
    rw [coeff_one_sq, he, he, h]
    simp
  · rw [coeff_add_two_sq, he, he, he, show n + 1 + 1 = (n + 1) + 1 from rfl, rhs_coeff]
    by_cases hn : n < 28
    · interval_cases n <;> simp
    · have h1 : ¬ n ≤ 27 := by omega
      have h2 : ¬ n + 1 ≤ 27 := by omega
      have h3 : ¬ n + 2 ≤ 27 := by omega
      simp only [h1, h2, h3, if_false, show n ≠ 0 by omega, show n + 1 ≠ 0 by omega,
        show n + 2 ≠ 0 by omega, show n + 1 ≠ 28 by omega, show n + 1 ≠ 27 by omega,
        show n + 1 ≠ 7 by omega, show n + 1 ≠ 6 by omega, show n + 1 ≠ 4 by omega,
        show n + 1 ≠ 3 by omega, show n + 1 ≠ 2 by omega, show n + 1 ≠ 1 by omega]
      push_cast
      ring

end OMA.R_oeis_a284672_R1
