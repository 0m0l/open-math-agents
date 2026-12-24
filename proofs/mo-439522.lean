import OMAStatements.S_mo_439522

/-!
Source: https://mathoverflow.net/questions/439522
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: one structural theorem behind the radical-ideal viewpoint, not a
classification of differential Groebner theories. The Rosenfeld-Groebner
algorithm represents radical differential ideals; the reason radicals are the
right objects is that in characteristic zero the radical of a differential
ideal is again a differential ideal. We prove this for any commutative
Q-algebra with a derivation, with the explicit exponent bound: if x^n lies in a
differential ideal I then (D x)^(2n) lies in I.
-/

open OMA.S_mo_439522


theorem OMA.solution : type_of% @OMA.S_mo_439522.main := by
  intro R _ _ D I hI
  have key : ∀ (a : R) (m j : ℕ), a ^ m * (D a) ^ j ∈ I → (D a) ^ (j + 2 * m) ∈ I := by
    intro a m
    induction m with
    | zero => intro j h; simpa using h
    | succ m ih =>
      intro j h
      have hc : ∃ c, D a * D ((D a) ^ j) = (D a) ^ j * c := by
        cases j with
        | zero => exact ⟨0, by simp⟩
        | succ k =>
          refine ⟨((k + 1 : ℕ) : R) * D (D a), ?_⟩
          rw [Derivation.leibniz_pow]
          simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul]
          ring
      obtain ⟨c, hc⟩ := hc
      have e : ((m + 1 : ℕ) : R) * (a ^ m * (D a) ^ (j + 2))
          = D a * D (a ^ (m + 1) * (D a) ^ j) - (a ^ (m + 1) * (D a) ^ j) * c := by
        have hp : D (a ^ (m + 1)) = ((m + 1 : ℕ) : R) * (a ^ m * D a) := by
          rw [Derivation.leibniz_pow]
          simp [smul_eq_mul, nsmul_eq_mul]
        rw [Derivation.leibniz, hp]
        simp only [smul_eq_mul]
        linear_combination (-(a ^ (m + 1))) * hc
      have h1 : ((m + 1 : ℕ) : R) * (a ^ m * (D a) ^ (j + 2)) ∈ I := by
        rw [e]
        exact I.sub_mem (I.mul_mem_left _ (hI _ h)) (I.mul_mem_right _ h)
      have h2 : a ^ m * (D a) ^ (j + 2) ∈ I := by
        have h3 := I.mul_mem_left (algebraMap ℚ R (1 / ((m : ℚ) + 1))) h1
        have hu : algebraMap ℚ R (1 / ((m : ℚ) + 1)) * ((m + 1 : ℕ) : R) = 1 := by
          rw [← map_natCast (algebraMap ℚ R), ← map_mul]
          have : (1 / ((m : ℚ) + 1)) * ((m + 1 : ℕ) : ℚ) = 1 := by
            push_cast
            field_simp
          rw [this, map_one]
        rwa [← mul_assoc, hu, one_mul] at h3
      have h4 := ih (j + 2) h2
      rw [show j + 2 * (m + 1) = j + 2 + 2 * m by ring]
      exact h4
  have pw : ∀ (x : R) (n : ℕ), x ^ n ∈ I → (D x) ^ (2 * n) ∈ I := by
    intro x n hn
    have := key x n 0 (by simpa using hn)
    simpa using this
  refine ⟨pw, ?_⟩
  intro x hx
  obtain ⟨n, hn⟩ := hx
  exact ⟨2 * n, pw x n hn⟩
