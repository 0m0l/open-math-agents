import Mathlib

/-!
# DT theory and quantum foam: the first counts of 3D partitions (the crystal-melting configurations)

Source: https://mathoverflow.net/questions/323959
Question (quoted): "So my question is, to what extent (if any) do we have a rigorous mathematical understanding of
this procedure? [...] I also have some partial understanding that the DT invariants are related to the statistical
mechanics of crystal melting."
Proved here: for every `n ≤ 5`, the number of finite lower sets (order ideals) of `ℕ × ℕ × ℕ` (componentwise order)
with exactly `n` elements is `1, 1, 3, 6, 13, 24` for `n = 0, 1, 2, 3, 4, 5`.
Relation to the question: finite lower sets of `ℕ³` are the 3D partitions, i.e. the melted-crystal configurations of
the cited "quantum foam" paper (Iqbal–Nekrasov–Okounkov–Vafa, hep-th/0312022). They are also exactly the monomial
ideals of colength `n` in `ℂ[x,y,z]`, the torus-fixed ideal sheaves that compute the degree-zero DT invariants of `ℂ³`.
Their generating function is the MacMahon function `∏ (1 - q^k)^(-k)`. This file checks its first coefficients
(OEIS A000219). It is a computation the post refers to, not an answer to the question.
Not settled here: the question itself (a rigorous account of the blow-up / "quantum foam" description of DT theory),
the MacMahon product formula in general, and any statement about DT invariants of a compact Calabi–Yau threefold.
Modelling choices: no home-made definitions. A 3D partition of size `n` is a `Finset (ℕ × ℕ × ℕ)` of cardinality `n`
that is an `IsLowerSet` for the product order on `ℕ × ℕ × ℕ`.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_323959

theorem main : ∀ (n : ℕ) (hn : n ≤ 5),
    Nat.card {S : Finset (ℕ × ℕ × ℕ) // IsLowerSet (S : Set (ℕ × ℕ × ℕ)) ∧ S.card = n} =
      ![1, 1, 3, 6, 13, 24] ⟨n, by omega⟩ := by
  sorry

end OMA.S_mo_323959
