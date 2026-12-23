import Mathlib

/-!
# Are there sampNP-intermediate problems?

Source: https://mathoverflow.net/questions/117406
Credit: @TeranUpchurch

The source recalls Ladner's theorem that if `P != NP` then there
are NP-intermediate languages, and asks whether the analogous
dichotomy holds for average-case complexity: is every distributional
problem in `sampNP` either in `sampP` or `sampNP`-complete? It
explains why generalizations of Ladner's theorem do not directly
apply: Schoening's generalization needs recursive presentability of
the smaller class, which `sampNP ∩ sampP` lacks, and Impagliazzo's
proof uses padding that becomes trivial in the average-case setting
for near-uniform distributions.

The statement below encodes the dichotomy under discussion as the
precise assertion the question asks for evidence about: every
distributional problem in `sampNP` lies in `sampP` or is
`sampNP`-complete, equivalently there is no intermediate problem.
No evidence for or against is claimed by encoding it.

Reading choices and limits: Mathlib has computability theory,
including Turing machines and decidable languages, but no
average-case complexity classes `sampP`/`sampNP`, no distributional
problems, and no completeness notions for them. Those intended
readings are recorded as predicate fields of `SampData`; the
dichotomy quantifier structure is genuine. Goldreich's terminology
for `sampP`/`sampNP`, as used on the source page, is the intended
reading.
-/

namespace OMA.S_mo_117406

/-- Intended average-case complexity data: distributional problems
with intended membership predicates for `sampNP`, `sampP`, and
`sampNP`-completeness. -/
structure SampData where
  Problem : Type
  inSampNP : Problem → Prop
  inSampP : Problem → Prop
  sampNPComplete : Problem → Prop

/-- The dichotomy under discussion: every distributional problem in
`sampNP` is either in `sampP` or `sampNP`-complete; there are no
`sampNP`-intermediate problems. -/
theorem main :
    ∀ (D : SampData),
      (∃ p, D.inSampNP p) →
      ∀ p, D.inSampNP p → D.inSampP p ∨ D.sampNPComplete p := by
  sorry

end OMA.S_mo_117406
