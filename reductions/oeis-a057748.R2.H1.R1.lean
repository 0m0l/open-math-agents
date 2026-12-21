import OMAReductions.R_oeis_a057748_R2

namespace OMA.R_oeis_a057748_R2_H1_R1

open OMA.S_oeis_a057748

private theorem finite_decomps (n : ℕ) :
    ({pq : ℕ × ℕ |
      pq.1 + pq.2 = 2 * n - 1 ∧ IsTwinLucky pq.1 ∧ IsTwinEvenLucky pq.2}).Finite := by
  refine Set.Finite.subset
    (Set.Finite.prod (Set.finite_Iic (2 * n - 1)) (Set.finite_Iic (2 * n - 1))) ?_
  intro pq hpq
  rcases pq with ⟨p, q⟩
  rcases hpq with ⟨hsum, -, -⟩
  simp only [Set.mem_prod, Set.mem_Iic]
  omega

private theorem a_pos_of_witness {n : ℕ}
    (h : ∃ p q : ℕ, p + q = 2 * n - 1 ∧ IsTwinLucky p ∧ IsTwinEvenLucky q) :
    0 < a n := by
  rw [a, Set.ncard_pos (finite_decomps n)]
  rcases h with ⟨p, q, hsum, hp, hq⟩
  exact ⟨(p, q), hsum, hp, hq⟩

/-- Residue class `n ≡ 0 (mod 6)`, i.e. `2 * n - 1 = 12 * k - 1` (`k ≥ 501`, `n ≥ 3006`). -/
def H1 : Prop :=
  ∀ k : ℕ, 501 ≤ k → ∃ p q : ℕ, p + q = 12 * k - 1 ∧ IsTwinLucky p ∧ IsTwinEvenLucky q

/-- Residue class `n ≡ 2 (mod 6)`, i.e. `2 * n - 1 = 12 * k + 3` (`k ≥ 500`, `n ≥ 3002`). -/
def H2 : Prop :=
  ∀ k : ℕ, 500 ≤ k → ∃ p q : ℕ, p + q = 12 * k + 3 ∧ IsTwinLucky p ∧ IsTwinEvenLucky q

/-- Residue class `n ≡ 4 (mod 6)`, i.e. `2 * n - 1 = 12 * k + 7` (`k ≥ 500`, `n ≥ 3004`). -/
def H3 : Prop :=
  ∀ k : ℕ, 500 ≤ k → ∃ p q : ℕ, p + q = 12 * k + 7 ∧ IsTwinLucky p ∧ IsTwinEvenLucky q

theorem main : H1 → H2 → H3 → OMA.R_oeis_a057748_R2.H1 := by
  intro h1 h2 h3 n hn heven
  have hmod2 : n % 2 = 0 := Nat.even_iff.mp heven
  have hcases : n % 6 = 0 ∨ n % 6 = 2 ∨ n % 6 = 4 := by omega
  rcases hcases with h0m | h2m | h4m
  · rcases h1 (n / 6) (by omega) with ⟨p, q, hsum, hp, hq⟩
    exact a_pos_of_witness ⟨p, q, by omega, hp, hq⟩
  · rcases h2 (n / 6) (by omega) with ⟨p, q, hsum, hp, hq⟩
    exact a_pos_of_witness ⟨p, q, by omega, hp, hq⟩
  · rcases h3 (n / 6) (by omega) with ⟨p, q, hsum, hp, hq⟩
    exact a_pos_of_witness ⟨p, q, by omega, hp, hq⟩

end OMA.R_oeis_a057748_R2_H1_R1
