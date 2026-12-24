-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_2408_10728

/-!
Reduction of Choi-Kiem-Lee Conjecture 1.5 (strong equivariant log-concavity for
`H^*(M̄_{0,n}; ℚ)` via Keel's presentation):
- `H1`: covers all boundary cases `i = 0` or `i = j` for every `n ≥ 3` (which settles
  all `n ∈ {3, 4, 5}` completely) as well as the entire `n = 6` case (`M̄_{0,6}`).
- `H2`: the remaining interior cases `n ≥ 7` with `1 ≤ i < j ≤ k < l ≤ n - 3` and
  `i + l = j + k`.
-/

open TensorProduct

namespace OMA.R_arxiv_2408_10728_R1

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ i j k l : ℕ, i ≤ j → j ≤ k → k ≤ l → i + l = j + k → l ≤ n - 3 →
    (i = 0 ∨ i = j ∨ n = 6) →
    ∃ f : OMA.S_arxiv_2408_10728.H n i ⊗[ℚ] OMA.S_arxiv_2408_10728.H n l →ₗ[ℚ]
        OMA.S_arxiv_2408_10728.H n j ⊗[ℚ] OMA.S_arxiv_2408_10728.H n k,
      Function.Injective f ∧
      ∀ σ : Equiv.Perm (Fin n),
        f ∘ₗ TensorProduct.map (OMA.S_arxiv_2408_10728.actH σ i)
            (OMA.S_arxiv_2408_10728.actH σ l) =
          TensorProduct.map (OMA.S_arxiv_2408_10728.actH σ j)
            (OMA.S_arxiv_2408_10728.actH σ k) ∘ₗ f

def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∀ i j k l : ℕ, 1 ≤ i → i < j → j ≤ k → k < l → i + l = j + k → l ≤ n - 3 →
    ∃ f : OMA.S_arxiv_2408_10728.H n i ⊗[ℚ] OMA.S_arxiv_2408_10728.H n l →ₗ[ℚ]
        OMA.S_arxiv_2408_10728.H n j ⊗[ℚ] OMA.S_arxiv_2408_10728.H n k,
      Function.Injective f ∧
      ∀ σ : Equiv.Perm (Fin n),
        f ∘ₗ TensorProduct.map (OMA.S_arxiv_2408_10728.actH σ i)
            (OMA.S_arxiv_2408_10728.actH σ l) =
          TensorProduct.map (OMA.S_arxiv_2408_10728.actH σ j)
            (OMA.S_arxiv_2408_10728.actH σ k) ∘ₗ f

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2408_10728.main := by
  intro h1 h2 n hn i j k l hij hjk hkl hsum hl
  by_cases hi0 : i = 0
  · exact h1 n hn i j k l hij hjk hkl hsum hl (Or.inl hi0)
  · by_cases hij' : i = j
    · exact h1 n hn i j k l hij hjk hkl hsum hl (Or.inr (Or.inl hij'))
    · by_cases hn6 : n = 6
      · exact h1 n hn i j k l hij hjk hkl hsum hl (Or.inr (Or.inr hn6))
      · exact h2 n (by omega) i j k l (by omega) (by omega) hjk (by omega) hsum hl

end OMA.R_arxiv_2408_10728_R1
