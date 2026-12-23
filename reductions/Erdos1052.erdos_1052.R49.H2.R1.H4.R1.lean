import OMAReductions.R_Erdos1052_erdos_1052_R49_H2_R1

-- Reduction Erdos1052.erdos_1052.R49.H2.R1.H4.R1 of step Erdos1052.erdos_1052.R49.H2.R1.H4
-- Credit: @steven-khimba

/-!
# One repeated prime `z < 1269`, split by the exponent of `z`

`H4` is `{n | UPN n and some z < 1269 is the only repeated odd prime}` is
finite.  Since `z^2 | n` for that `z`, its exponent is at least two; split
on `n.factorization z = 2` (`H1`) or `3 <= n.factorization z` (`H2`).

* `H1` is the exponent-two branch.  At `z = 3` this is DeBoer's theorem (90
  is the only unitary perfect number `2^m * 3^2 * s` with `s` squarefree and
  coprime to 6), so that branch can be attacked with square-specific
  machinery.
* `H2` is the exponent-at-least-three branch.

The union of two finite sets is finite, and each `n` of `H4` lies in one of
the two branches.
-/

namespace OMA.R_Erdos1052_erdos_1052_R49_H2_R1_H4_R1

/-- One repeated odd prime `z < 1269`, with the exponent of `z` equal to two. -/
def H1 : Prop :=
  {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧
    ∃ z : ℕ, z < 1269 ∧ (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) ∧
      n.factorization z = 2}.Finite

/-- One repeated odd prime `z < 1269`, with the exponent of `z` at least three. -/
def H2 : Prop :=
  {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧
    ∃ z : ℕ, z < 1269 ∧ (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) ∧
      3 ≤ n.factorization z}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R49_H2_R1.H4 := by
  intro h1 h2
  refine (h1.union h2).subset ?_
  rintro n ⟨hn, z, hz, honly⟩
  obtain ⟨hzp, -, hz2dvd⟩ := (honly z).mpr rfl
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2le : 2 ≤ n.factorization z := (hzp.pow_dvd_iff_le_factorization hn0).mp hz2dvd
  rcases eq_or_lt_of_le h2le with heq | hlt
  · exact Or.inl ⟨hn, z, hz, honly, heq.symm⟩
  · exact Or.inr ⟨hn, z, hz, honly, hlt⟩

end OMA.R_Erdos1052_erdos_1052_R49_H2_R1_H4_R1
