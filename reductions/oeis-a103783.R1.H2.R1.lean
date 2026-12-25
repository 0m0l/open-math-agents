import OMAReductions.R_oeis_a103783_R1

namespace OMA.R_oeis_a103783_R1_H2_R1

open OMA.S_oeis_a103783

/-- Odd-gap primorial roughness sieve: for `k > 10` (`pr k` odd prime) and `1 ≤ n < (pr k)^2`, any prime factor of `p_k# * n - 1` exceeds `pr k + 1`, so trial division starts at `pr k + 2 ≤ q` up to `√(p_k# * n - 1)`. -/
def H1 : Prop :=
  ∀ k n : ℕ, 10 < k → 1 ≤ n →
    (∀ q : ℕ, q.Prime → pr k + 2 ≤ q →
      q ^ 2 ≤ primorial (pr k) * n - 1 →
      ¬ q ∣ primorial (pr k) * n - 1) →
    (primorial (pr k) * n - 1).Prime

/-- Existence of `1 ≤ n < (pr k)^2` for `k > 10` surviving prime trial division for `pr k + 2 ≤ q` with `q^2 ≤ p_k# * n - 1`. -/
def H2 : Prop :=
  ∀ k : ℕ, 10 < k →
    ∃ n : ℕ, 1 ≤ n ∧ n < pr k ^ 2 ∧
      (∀ q : ℕ, q.Prime → pr k + 2 ≤ q →
        q ^ 2 ≤ primorial (pr k) * n - 1 →
        ¬ q ∣ primorial (pr k) * n - 1)

theorem main : H1 → H2 → OMA.R_oeis_a103783_R1.H2 := by
  intro h1 h2 k hk
  obtain ⟨n, hn1, hlt, hsieve⟩ := h2 k hk
  exact ⟨n, hn1, hlt, h1 k n hk hn1 hsieve⟩

end OMA.R_oeis_a103783_R1_H2_R1
