import Mathlib.LinearAlgebra.RootSystem.Base

namespace OMA.S_arxiv_2006_04842

section Definitions

variable {ι R M N : Type} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}

/-- A simple root `p` of a base `b` of a root pairing `P` is cominuscule if every positive root
has `p`-coordinate equal to `0` or `1` in the integral simple-root basis attached to `b`. -/
def IsCominuscule (b : P.Base) (p : b.support) : Prop :=
  ∀ i : ι, b.IsPos i →
    b.toWeightBasisInt.repr (P.rootSpanMem ℤ i) p = 0 ∨
    b.toWeightBasisInt.repr (P.rootSpanMem ℤ i) p = 1

/-- The positive inversion set `{a in Phi^+ | w(a) notin Phi^+}` of a Weyl group element `w`. -/
noncomputable def inversionSet [Fintype ι] (b : P.Base) (w : P.weylGroup) : Finset ι :=
  let _ : DecidablePred b.IsPos := Classical.decPred b.IsPos
  Finset.univ.filter fun i : ι => b.IsPos i ∧ ¬ b.IsPos (w.1.indexEquiv i)

/-- The Coxeter length `l(w) = |{a in Phi^+ | w(a) notin Phi^+}|` of a Weyl group element `w`. -/
noncomputable def weylLength [Fintype ι] (b : P.Base) (w : P.weylGroup) : ℕ :=
  (inversionSet b w).card

/-- Membership in the minimal parabolic coset set `W^P` attached to the maximal parabolic subgroup
omitting a single simple root `p` of `b`: `w(a_j) in Phi^+` for all `j in b.support` with
`j != p`. -/
def IsMinCosetRep (b : P.Base) (p : b.support) (w : P.weylGroup) : Prop :=
  ∀ j : b.support, j ≠ p → b.IsPos (w.1.indexEquiv j.1)

/-- The Chevalley first-Chern-class cap product `c_1(L_{-a}) cap -` on the Schubert homology
free `Z`-module `P.weylGroup ->_0 Z` of `G/B`, mapping `[X_u^B]` to the sum of
`<a, beta^v> [X_{u s_beta}^B]` over all positive roots `beta` with `l(u s_beta) + 1 = l(u)`. -/
noncomputable def chevalleyCap [Fintype ι] [P.IsCrystallographic] (b : P.Base) (a : ι) :
    (P.weylGroup →₀ ℤ) →ₗ[ℤ] (P.weylGroup →₀ ℤ) :=
  let _ : DecidableEq P.weylGroup := Classical.decEq P.weylGroup
  let _ : DecidablePred b.IsPos := Classical.decPred b.IsPos
  Finsupp.linearCombination ℤ fun u : P.weylGroup =>
    (Finset.univ.filter fun β : ι =>
      b.IsPos β ∧ weylLength b (u * RootPairing.weylGroup.ofIdx P β) + 1 = weylLength b u).sum
      fun β : ι =>
        P.pairingIn ℤ a β • Finsupp.single (u * RootPairing.weylGroup.ofIdx P β) (1 : ℤ)

/-- Sequential application of `prod_{a in L} (1 + c_1(L_{-a}))` to a Schubert cycle in `G/B`. -/
noncomputable def chernListCap [Fintype ι] [P.IsCrystallographic] (b : P.Base) (L : List ι)
    (z : P.weylGroup →₀ ℤ) : P.weylGroup →₀ ℤ :=
  L.foldr (fun a acc => acc + chevalleyCap b a acc) z

/-- The proper pushforward `pi_* : A_*(G/B) -> A_*(G/P)` along `G/B -> G/P`, preserving `[X_u^B]`
for minimal coset representatives `u in W^P` and annihilating all other Schubert classes. -/
noncomputable def parabolicPush (b : P.Base) (p : b.support) :
    (P.weylGroup →₀ ℤ) →ₗ[ℤ] (P.weylGroup →₀ ℤ) :=
  let _ : DecidableEq P.weylGroup := Classical.decEq P.weylGroup
  let _ : DecidablePred (IsMinCosetRep b p) := Classical.decPred (IsMinCosetRep b p)
  Finsupp.linearCombination ℤ fun u : P.weylGroup =>
    if IsMinCosetRep b p u then Finsupp.single u (1 : ℤ) else 0

/-- The Mather class `c_Ma(X_w^P) = pi_*(prod_{a in I(w)} (1 + c_1(L_{-a})) cap [X_w^B])` of a
cominuscule Schubert variety `X_w^P` (`w in W^P`), expressed in the Schubert basis of `A_*(G/P)`
by the cominuscule conormal-bundle formula of Mihalcea and Singh. -/
noncomputable def matherClass [Fintype ι] [P.IsCrystallographic] (b : P.Base) (p : b.support)
    (w : P.weylGroup) : P.weylGroup →₀ ℤ :=
  let _ : DecidableEq P.weylGroup := Classical.decEq P.weylGroup
  parabolicPush b p (chernListCap b (inversionSet b w).toList (Finsupp.single w (1 : ℤ)))

/-- The degree-generating polynomial `sum_v c_v x^{l(v)} in Z[x]` of a Schubert cycle `c`. -/
noncomputable def schubertPolynomial [Fintype ι] (b : P.Base)
    (c : P.weylGroup →₀ ℤ) : Polynomial ℤ :=
  c.sum fun v a => Polynomial.C a * Polynomial.X ^ weylLength b v

/-- The Mather polynomial `M_w(x) = sum_{v in W^P} a_{w,v} x^{l(v)} in Z[x]` of `X_w^P`. -/
noncomputable def matherPolynomial [Fintype ι] [P.IsCrystallographic] (b : P.Base)
    (p : b.support) (w : P.weylGroup) : Polynomial ℤ :=
  schubertPolynomial b (matherClass b p w)

/-- Strict coefficient positivity of `f in Z[x]` on degrees `0, 1, ..., d`. -/
def HasPositiveCoeffs (d : ℕ) (f : Polynomial ℤ) : Prop :=
  ∀ k : ℕ, k ≤ d → 0 < f.coeff k

/-- Unimodality of `f in Z[x]` on degrees `0, 1, ..., d`: `a_0 <= ... <= a_m >= ... >= a_d` for
some `m <= d`. -/
def IsUnimodal (d : ℕ) (f : Polynomial ℤ) : Prop :=
  ∃ m : ℕ, m ≤ d ∧
    (∀ i j : ℕ, i ≤ j → j ≤ m → f.coeff i ≤ f.coeff j) ∧
    (∀ i j : ℕ, m ≤ i → i ≤ j → j ≤ d → f.coeff j ≤ f.coeff i)

/-- Conjecture 9.9(a) (published Conjecture 8.9(a)) of Leonardo C. Mihalcea and Rahul Singh: for
every cominuscule space `G/P` and every `w in W^P`, the Mather polynomial `M_w` has strictly
positive coefficients and is unimodal. -/
def MihalceaSinghUnimodalityConjecture : Prop :=
  ∀ (ι M N : Type) [Fintype ι] [Nonempty ι]
    [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    (P : RootPairing ι ℚ M N) [P.IsRootSystem] [P.IsCrystallographic]
    [P.IsReduced] [P.IsIrreducible]
    (b : P.Base) (p : b.support),
    IsCominuscule b p →
    ∀ w : P.weylGroup, IsMinCosetRep b p w →
      HasPositiveCoeffs (weylLength b w) (matherPolynomial b p w) ∧
      IsUnimodal (weylLength b w) (matherPolynomial b p w)

end Definitions

/-- Every Schubert variety in every cominuscule space has a strictly positive and unimodal Mather
polynomial (Leonardo C. Mihalcea and Rahul Singh, `arXiv:2006.04842`, Conjecture 9.9(a),
published as Conjecture 8.9(a)). -/
theorem main : MihalceaSinghUnimodalityConjecture := by
  sorry

end OMA.S_arxiv_2006_04842
