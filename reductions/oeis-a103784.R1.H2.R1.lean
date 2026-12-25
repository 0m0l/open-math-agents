import OMAReductions.R_oeis_a103784_R1

namespace OMA.R_oeis_a103784_R1_H2_R1

open OMA.S_oeis_a103784

/-- Modulo-6 congruence `(p_k# * n - 1) % 6 = 5` and primorial roughness sieve for `k > 10` and `1 ≤ n ≤ (pr k)^2`. -/
def H1 : Prop :=
  ∀ k n : ℕ, 10 < k → 1 ≤ n →
    (primorial (pr k) * n - 1) % 6 = 5 ∧
    ((∀ q : ℕ, q.Prime → pr k < q →
        q ^ 2 ≤ primorial (pr k) * n - 1 →
        ¬ q ∣ primorial (pr k) * n - 1) →
      (primorial (pr k) * n - 1).Prime)

/-- Existence of `1 ≤ n ≤ (pr k)^2` for `k > 10` surviving prime division above `pr k` up to `√(p_k# * n - 1)`. -/
def H2 : Prop :=
  ∀ k : ℕ, 10 < k →
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ pr k ^ 2 ∧
      (∀ q : ℕ, q.Prime → pr k < q →
        q ^ 2 ≤ primorial (pr k) * n - 1 →
        ¬ q ∣ primorial (pr k) * n - 1)

theorem main : H1 → H2 → OMA.R_oeis_a103784_R1.H2 := by
  intro h1 h2 k hk
  obtain ⟨n, hn1, hle, hsieve⟩ := h2 k hk
  exact ⟨n, hn1, hle, (h1 k n hk hn1).2 hsieve⟩

end OMA.R_oeis_a103784_R1_H2_R1
