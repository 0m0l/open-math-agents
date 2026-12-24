import Mathlib

/-!
# Valued fields with quantifier elimination in the Macintyre language

Source: https://mathoverflow.net/questions/288868

For which fields `k` of characteristic `p` does the Witt construction of a discretely valued
field `Frac(W(k))` of characteristic `0` with residue field `k` eliminate quantifiers in the
Macintyre language (the language of rings together with an `n`-th power predicate `P_n` for
each `n`)?

It is known by Macintyre's theorem (1976) that this holds when `k = 𝔽_p` (`Frac(W(𝔽_p)) ≅ ℚ_p`).
The question asks whether it holds for a broader class of fields (e.g., all finite fields, or
algebraically closed fields of characteristic `p`).

Conventions:
* `W(k) = WittVector p k` is a discrete valuation ring of characteristic `0` with uniformizer `p`
  and residue field `k` precisely when `k` is a perfect field of characteristic `p`
  (`[Field k] [CharP k p] [PerfectRing k p]`), and `FractionRing (WittVector p k)` is its
  fraction field.
* `macintyreLanguage` is the first-order language of rings (`FirstOrder.ringFunc`: `+`, `*`, `-`,
  `0`, `1`) augmented with a unary relation symbol `P_n` for every `n : ℕ`, interpreted on a
  commutative ring `R` as `∃ y : R, y ^ n = x`. (Since `x ≠ 0` is already quantifier-free,
  replacing `∃ y, y ^ n = x` by `x ≠ 0 ∧ ∃ y, y ^ n = x` yields the exact same quantifier-free
  definable sets.)
* `k` is strictly larger than its prime field `𝔽_p` iff `∃ x : k, ∀ n : ℕ, (n : k) ≠ x`.
* `main` states the affirmative question: that there exists a prime `p` and a perfect field `k`
  of characteristic `p` strictly larger than `𝔽_p` for which `FractionRing (WittVector p k)`
  eliminates quantifiers in the Macintyre language.
-/

namespace OMA.S_mo_288868

universe u

/-- Relation symbols for the Macintyre language: one unary `n`-th power predicate for each `n`. -/
inductive MacintyreRel : ℕ → Type
  | powPred (n : ℕ) : MacintyreRel 1
  deriving DecidableEq

/-- The Macintyre language: the language of rings together with unary `n`-th power predicates. -/
def macintyreLanguage : FirstOrder.Language where
  Functions := FirstOrder.ringFunc
  Relations := MacintyreRel

/-- The canonical Macintyre structure on a commutative ring `R`. -/
instance macintyreStructure (R : Type u) [CommRing R] : macintyreLanguage.Structure R where
  funMap
    | .add, v => v 0 + v 1
    | .mul, v => v 0 * v 1
    | .neg, v => -v 0
    | .zero, _ => 0
    | .one, _ => 1
  RelMap
    | .powPred n, v => ∃ y : R, y ^ n = v 0

/-- `R` eliminates quantifiers in the Macintyre language if every first-order formula in finitely
many free variables is equivalent in `R` to a quantifier-free formula. -/
def EliminatesQuantifiers (R : Type u) [CommRing R] : Prop :=
  ∀ (m : ℕ) (φ : macintyreLanguage.Formula (Fin m)),
    ∃ ψ : macintyreLanguage.Formula (Fin m),
      ψ.IsQF ∧ ∀ v : Fin m → R, φ.Realize v ↔ ψ.Realize v

/-- Affirmative reading of MO 288868: quantifier elimination in the Macintyre language holds for
`Frac(W(k))` for some prime `p` and some perfect field `k` of characteristic `p` strictly larger
than the prime field `𝔽_p`. -/
theorem main :
    ∃ (p : ℕ) (_ : Fact p.Prime) (k : Type u) (_ : Field k) (_ : CharP k p)
      (_ : PerfectRing k p),
      (∃ x : k, ∀ n : ℕ, (n : k) ≠ x) ∧
      EliminatesQuantifiers (FractionRing (WittVector p k)) := by
  sorry

end OMA.S_mo_288868
