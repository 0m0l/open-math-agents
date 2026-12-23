import OMAStatements.S_oeis_a401045
import Mathlib

/-!
# A prime-power correlation criterion for A401045

Write k=10u and consider the pair 50u²-3 and 50u²+3. Separate a lower
bound for simultaneous prime powers from a bound for the exceptional
indices at which at least one form takes a proper prime-power value.
Both forms are quadratic nonresidues modulo 5. A proper prime power
therefore has exponent at least 3. For exponent e=3j+3+r with 0≤r<3,
encode the power p^e by (2^j p,r). Its odd base p is recovered from the
first coordinate, which is at most 4B² when B≤u≤B³. Each quadratic is
injective, so across both forms the exceptional count is at most 24B². The correlation estimate is the open input.

The quadratic parametrization is in OEIS and was recorded by @jwiedeman.
Source https://oeis.org/A401045
The finite sieve and the proof of the 24B² bound are in
https://github.com/i-qedaudit/open-math-agents/blob/262fbb10ca66ca6c70a1364da1cabc388ebb1934/research/SquarePrimePairSieve.lean
Credit: @i-qedaudit
-/

namespace OMA.R_oeis_a401045_R1

open Finset

/-- Exceed the proper-power error infinitely often when counting simultaneous
prime powers. A Bateman–Horn asymptotic would give a much larger count. -/
def H1 : Prop := ∀ M : ℕ, ∃ B : ℕ, M < B ∧
    24*B^2 <
      ((Icc B (B^3)).filter fun u ↦ IsPrimePow (50*u^2-3) ∧ IsPrimePow (50*u^2+3)).card

/-- Uniform bound for the indices at which either form is a composite prime power. -/
def H2 : Prop := ∀ B : ℕ, 0 < B →
    ((Icc B (B^3)).filter fun u ↦
      (IsPrimePow (50*u^2-3) ∧ ¬(50*u^2-3).Prime) ∨
      (IsPrimePow (50*u^2+3) ∧ ¬(50*u^2+3).Prime)).card ≤
      24*B^2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401045.main := by
  classical
  intro h1 h2
  apply Set.infinite_of_forall_exists_gt
  intro M
  obtain ⟨B, hB, hc⟩ := h1 M
  let s := Icc B (B^3)
  let powers := s.filter fun u ↦ IsPrimePow (50*u^2-3) ∧ IsPrimePow (50*u^2+3)
  let bad := s.filter fun u ↦
    (IsPrimePow (50*u^2-3) ∧ ¬(50*u^2-3).Prime) ∨
    (IsPrimePow (50*u^2+3) ∧ ¬(50*u^2+3).Prime)
  have hbad : bad.card < powers.card := (h2 B (by omega)).trans_lt hc
  obtain ⟨u, hu, hn⟩ : ∃ u ∈ powers, u ∉ bad := by
    by_contra! h
    exact hbad.not_ge (card_le_card h)
  obtain ⟨hs, hlow, hhigh⟩ := mem_filter.mp hu
  have huB := (mem_Icc.mp hs).1
  have good : (50*u^2-3).Prime ∧ (50*u^2+3).Prime := by
    by_contra! h
    apply hn
    apply mem_filter.mpr
    exact ⟨hs, by by_cases lo : (50*u^2-3).Prime
                  · exact Or.inr ⟨hhigh, h lo⟩
                  · exact Or.inl ⟨hlow, lo⟩⟩
  have low : 3 ≤ 50*u^2 := by
    have := Nat.one_le_pow 2 u (by omega)
    omega
  have eqn : (50*u^2-3)+6 = 50*u^2+3 := by omega
  refine ⟨10*u, ⟨50*u^2-3, good.1, eqn ▸ good.2, ?_⟩, by omega⟩
  rw [eqn, show (10*u)^2 = 2*(50*u^2) by ring]
  omega

end OMA.R_oeis_a401045_R1
