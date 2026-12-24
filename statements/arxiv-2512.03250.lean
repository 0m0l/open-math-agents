import Mathlib

/-!
# Relative Thom Conjectures: Relative Adjunction, Self-Linking, and Genus Obstruction Inequalities

Source: https://arxiv.org/abs/2512.03250
(Matthew Hedden and Katherine Raoux, "Relative Thom conjectures, symplectic and beyond":
Proposition `prop:adjformula`, Proposition `prop:GenusFormula` and its Seifert-surface independence
remark, Proposition `prop:OrientRev` and the `τ`-Bennequin Inequality, Theorem
`prop:linkadjunction`, Theorem `thm:genRelativeSymThom`, and Theorem `thm:TauObstruct`.)

Conventions mapped to Mathlib:
- Characteristic class evaluations, intersection numbers, Euler characteristics, self-linking
  numbers, Thurston-Bennequin numbers, rotation numbers, and Ozsvath-Szabo `τ` invariants are
  modeled as integer-valued quantities (`ℤ`), with the components of a compact oriented surface `Σ`
  indexed by `Fin k` with genera `g : Fin k → ℕ` and boundary-component counts `b : Fin k → ℕ`.
- Orientation reversal invariance of the self-linking number reflects the simultaneous sign flip
  of transverse sign and Seifert surface orientation (`-(-c) = c`).
- The relative Chern class evaluation identity, `tb`/`rot` orientation reversal identities,
  Ozsvath-Szabo `τ` conjugation symmetry, Legendrian `τ`-Bennequin bound, and relative adjunction
  inequality are stated as explicit hypotheses mirroring the exact deductions in the proofs.

Not stated:
- Almost complex/symplectic 4-manifolds, Heegaard Floer homology, Ozsvath-Szabo contact
  invariants, knotification, Kervaire's relative Whitney duality formula, Legendrian
  approximation/push-off, and the overtwisted open-book argument.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2512_03250

def negChiComponent (g b : ℕ) : ℤ :=
  2 * (g : ℤ) - 2 + (b : ℤ)

def MainClaim : Prop :=
  (∀ (c1W c1TSig c1Nu chiSig selfInt c1PS selflink : ℤ),
    c1W = c1TSig + c1Nu →
    c1TSig = chiSig →
    c1Nu = selfInt →
    selflink = -c1PS →
    c1W - c1PS = chiSig + selfInt + selflink ∧
    -(c1W - c1PS) + selfInt + selflink = -chiSig) ∧
  (∀ (c1SigmaS selfInt selflink c1PSdiff : ℤ),
    -(c1SigmaS + c1PSdiff) + selfInt + (selflink + c1PSdiff) =
      -c1SigmaS + selfInt + selflink) ∧
  (∀ (tb rot tbR rotR tauXi tauXiBar numComp selflink : ℤ),
    selflink = tb - rot →
    tbR = tb →
    rotR = -rot →
    tauXi = tauXiBar →
    tbR + rotR ≤ 2 * tauXi - numComp →
    selflink = tbR + rotR ∧ selflink ≤ 2 * tauXiBar - numComp) ∧
  (∀ (negChiSig negChiSig' c1SigmaS selfInt selflinkPJ selflinkXi tauXiBar numComp : ℤ),
    negChiSig = -c1SigmaS + selfInt + selflinkPJ →
    selflinkPJ = selflinkXi →
    selflinkXi ≤ 2 * tauXiBar - numComp →
    -c1SigmaS + selfInt + 2 * tauXiBar - numComp ≤ negChiSig' →
    negChiSig ≤ negChiSig') ∧
  (∀ (k : ℕ) (g b : Fin k → ℕ),
    (∀ i : Fin k, b i = 0 → 1 ≤ g i) →
    -(∑ i : Fin k, (b i : ℤ)) ≤ ∑ i : Fin k, negChiComponent (g i) (b i)) ∧
  (∀ (k : ℕ) (g b : Fin k → ℕ) (c1Sigma sigmaSq selflink tauXiBar : ℤ),
    (∀ i : Fin k, b i = 0 → 1 ≤ g i) →
    (∑ i : Fin k, negChiComponent (g i) (b i)) = -c1Sigma + sigmaSq + selflink →
    selflink ≤ 2 * tauXiBar - ∑ i : Fin k, (b i : ℤ) →
    c1Sigma - sigmaSq ≤ 2 * tauXiBar) ∧
  (∃ (g b : ℕ), negChiComponent g b < -(b : ℤ)) ∧
  (negChiComponent 0 1 = -(1 : ℤ) ∧ negChiComponent 1 0 = 0 ∧
    (∀ (k : ℕ) (g b : Fin k → ℕ) (tauXiBar : ℤ),
      (∑ i : Fin k, negChiComponent (g i) (b i)) = 2 * tauXiBar - ∑ i : Fin k, (b i : ℤ) →
      (∀ negChi', 2 * tauXiBar - ∑ i : Fin k, (b i : ℤ) ≤ negChi' →
        (∑ i : Fin k, negChiComponent (g i) (b i)) ≤ negChi')))

theorem main : MainClaim := by sorry

end OMA.S_arxiv_2512_03250
