import OMAStatements.S_arxiv_2001_00389

-- Reduction arxiv-2001.00389.R1 of Classification of Networks with Asymmetric Inputs
-- Credit: @fsoad
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-
The conjecture has two independent halves. H1 is the lower bound: the number of
ODE classes of minimal networks with n cells and k asymmetric inputs is at least
the number of ways to choose k inputs from the n (n - 1) off-diagonal pairs.
H2 is the symmetry: the count at k equals the count at the complementary
number n (n - 1) - k of inputs. Neither hypothesis mentions the other, main,
or the target. Proving both and taking their conjunction proves the target.
-/

namespace OMA.R_arxiv_2001_00389_R1

/-- The lower bound: at least choose (n (n - 1)) k distinct ODE classes occur. -/
def H1 : Prop :=
  ∀ (n k : ℕ), 0 < n → k ≤ n * (n - 1) →
    (n * (n - 1)).choose k ≤
      Nat.card (OMA.S_arxiv_2001_00389.ODEClass n k)

/-- The complement symmetry: the number of ODE classes at k equals the number at
n (n - 1) - k. -/
def H2 : Prop :=
  ∀ (n k : ℕ), 0 < n → k ≤ n * (n - 1) →
    Nat.card (OMA.S_arxiv_2001_00389.ODEClass n k) =
      Nat.card (OMA.S_arxiv_2001_00389.ODEClass n (n * (n - 1) - k))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2001_00389.main := by
  intro h1 h2 n k hn hk
  exact ⟨h1 n k hn hk, h2 n k hn hk⟩

end OMA.R_arxiv_2001_00389_R1
