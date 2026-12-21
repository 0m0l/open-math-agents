import OMAStatements.S_oeis_a210476

-- Reduction oeis-a210476.R2 of A210476: Let p(4,3)(m) be the m-th prime == 3 (mod 4). Then a(n) is the smallest p(4,3)(m) such that the interval(p(4,3)(m)*n, p(4,3)(m+1)*n) contains exactly one prime == 3 (mod 4).
-- Credit: @OreKouNeko
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a210476_R2

open OMA.S_oeis_a210476

/-- Existence of a(n): for every n ≥ 2 some prime q ≡ 3 (mod 4) has exactly one prime
≡ 3 (mod 4) in the open interval (q*n, nextP3 q * n), so the `sInf` defining `a n` is attained. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ q : ℕ, P3 q ∧
    ((Finset.Ioo (q * n) (nextP3 q * n)).filter P3).card = 1

/-- Cousin property of the least witness: for n ≥ 2, n ≠ 7, if q is the least prime
≡ 3 (mod 4) whose interval (q*n, nextP3 q * n) contains exactly one prime ≡ 3 (mod 4),
then q + 4 is prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≠ 7 → ∀ q : ℕ, P3 q →
    ((Finset.Ioo (q * n) (nextP3 q * n)).filter P3).card = 1 →
    (∀ r : ℕ, r < q → P3 r →
      ((Finset.Ioo (r * n) (nextP3 r * n)).filter P3).card ≠ 1) →
    (q + 4).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a210476.main := by
  intro h1 h2 n hn h7
  obtain ⟨q, hq⟩ := h1 n hn
  have hne : ({q : ℕ | P3 q ∧
      ((Finset.Ioo (q * n) (nextP3 q * n)).filter P3).card = 1} : Set ℕ).Nonempty :=
    ⟨q, hq⟩
  have hmem := Nat.sInf_mem hne
  have hmin : ∀ r : ℕ, r < a n → P3 r →
      ((Finset.Ioo (r * n) (nextP3 r * n)).filter P3).card ≠ 1 := by
    intro r hr hP hc
    have hle : a n ≤ r := Nat.sInf_le ⟨hP, hc⟩
    omega
  exact ⟨hmem.1.1, h2 n hn h7 (a n) hmem.1 hmem.2 hmin⟩

end OMA.R_oeis_a210476_R2
-- ci retrigger
