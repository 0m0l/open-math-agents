import OMAStatements.S_oeis_a133212

-- Binomial transform T f n = Σ C(n, j) f j of the indicator c of multiples of 4:
-- Pascal gives T f (n + 1) = T f n + T (f ∘ succ) n, and c has period 4.

open Finset OMA.S_oeis_a133212

def T (f : ℕ → ℤ) (n : ℕ) : ℤ := ∑ j ∈ range (n + 1), (n.choose j : ℤ) * f j

def c (j : ℕ) : ℤ := if 4 ∣ j then 1 else 0

lemma TS (f : ℕ → ℤ) (n : ℕ) : T f (n + 1) = T f n + T (fun j => f (j + 1)) n := by
  simpa [T, Nat.add_assoc] using Finset.sum_choose_succ_mul (fun i _ => f i) n

lemma K : ∀ n : ℕ, a (n + 1) = 2 * T c (n + 4) ∧ a (n + 2) = 2 * T c (n + 5)
    ∧ a (n + 3) = 2 * T c (n + 6) := by
  intro n
  induction n with
  | zero => refine ⟨?_, ?_, ?_⟩ <;> simp [a, T, c, sum_range_succ, Nat.choose]
  | succ n ih =>
    refine ⟨ih.2.1, ih.2.2, ?_⟩
    have h0 := TS c
    have h1 := TS (fun j => c (j + 1))
    have h2 := TS (fun j => c (j + 1 + 1))
    have e := TS (fun j => c (j + 1 + 1 + 1)) (n + 3)
    rw [show (fun j => c (j + 1 + 1 + 1 + 1)) = c from
      funext fun j => by unfold c; simp [show 4 ∣ j + 1 + 1 + 1 + 1 ↔ 4 ∣ j by omega]] at e
    show a (n + 4) = 2 * T c (n + 7)
    rw [show a (n + 4) = 4 * a (n + 3) - 6 * a (n + 2) + 4 * a (n + 1) by rw [a], ih.1, ih.2.1, ih.2.2]
    linear_combination -2 * (h0 (n + 6) - 3 * h0 (n + 5) + 3 * h0 (n + 4) - h0 (n + 3)
      + h1 (n + 5) - 2 * h1 (n + 4) + h1 (n + 3) + h2 (n + 4) - h2 (n + 3) + e)

theorem OMA.solution : type_of% @OMA.S_oeis_a133212.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : ∀ n, (b n : ℤ) = T c n := fun n => by
    unfold b T c
    simp only [Nat.cast_sum, mul_ite, mul_one, mul_zero, ← sum_filter]
    refine sum_nbij (4 * ·) ?_ (by intro u _ v _ h; change 4 * u = 4 * v at h; omega) ?_ (fun _ _ => rfl)
    · intro j hj
      simp only [mem_range, mem_filter] at hj ⊢
      exact ⟨by omega, dvd_mul_right _ _⟩
    · rintro j hj
      obtain ⟨hj, k, rfl⟩ := mem_filter.mp hj
      exact ⟨k, mem_range.mpr (by have := mem_range.mp hj; omega), rfl⟩
  rw [this]
  exact (K m).1
