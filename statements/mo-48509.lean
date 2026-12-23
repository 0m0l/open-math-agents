import Mathlib

/-!
# Surjective trace iff every closed point has a tamely ramified point above it
Source: https://mathoverflow.net/questions/48509

The asker considers a generically separable finite extension `R ⊆ S` of one-dimensional
normal domains (Dedekind domains) and the condition: for every point `x` of `Spec R` there is a
point `y` of `Spec S` over it such that `R_x ⊆ S_y` is tamely ramified, i.e. the residue field
extension is separable and the ramification index is prime to the residue characteristic.
The asker writes that this condition should be the same as requiring that the trace map
`Tr : S → R` is surjective.

We prove this claim for any finite torsion-free extension `S/R` of Dedekind domains with `R`
not a field (one-dimensional), whose fraction field extension `L/K` is separable (generically
separable); no hypothesis on the characteristic is needed. At the generic point the condition is
the separability of `L/K`, which is assumed, so the condition concerns the maximal ideals `p` of
`R` (the closed points).
Here `Algebra.intTrace R S : S → R` is the restriction of the field trace `Frac S → Frac R`,
`Ideal.ramificationIdx P R` is the ramification index of `P` over `R`, and the residue field
extension is `R ⧸ p → S ⧸ P`.
The key fact is the classical formula
`Tr(x) mod p = sum over P above p of e(P|p) * Tr_{(S/P)/(R/p)}(x mod P)`.
-/

universe u v w x

namespace OMA.S_mo_48509

theorem main : ∀ (R : Type u) (S : Type v) (K : Type w) (L : Type x) [CommRing R] [CommRing S]
    [IsDedekindDomain R] [IsDedekindDomain S] [Algebra R S] [Module.IsTorsionFree R S]
    [Module.Finite R S] [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra S L]
    [IsFractionRing S L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R S L]
    [Algebra.IsSeparable K L],
    ¬ IsField R →
    (Function.Surjective (Algebra.intTrace R S) ↔
      ∀ p : Ideal R, p.IsMaximal →
        ∃ P : Ideal S, ∃ (_ : P.IsPrime) (_ : P.LiesOver p),
          ¬ ringChar (R ⧸ p) ∣ P.ramificationIdx R ∧ Algebra.IsSeparable (R ⧸ p) (S ⧸ P)) := by
  sorry

end OMA.S_mo_48509
