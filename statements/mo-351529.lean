import Mathlib

/-!
# A term-order criterion for fast Gröbner normal forms

Source: https://mathoverflow.net/questions/351529 (giulio bullsaver)
Credit: @samuelkahessay

The source asks for ways to choose a monomial order for simple coefficients
and/or fast normal forms. This answers the fast-normal-form alternative.
It works for arbitrary ideals over fields, including positive-dimensional
ideals. The use case is repeated reductions with known input support budget T.

For each candidate order, reduce once the monomials indexed by T. Store the
nonzero entries of these rows. Score an order by the number of entries
(one scalar multiply-accumulate per entry in the fixed sparse table pass),
or by the number of distinct output positions. The latter measures output
storage. Over an infinite field a *single* input with support exactly T
attains every output position for *every* order on a finite shortlist.

The one-term test certifies a global minimum of the entry count, without
comparisons to other orders. The cost model separates precomputation from
the repeated online step. It makes no claim of fastest basis construction
or optimality among unrestricted arithmetic circuits.
-/

namespace OMA.S_mo_351529

open Finset MvPolynomial
noncomputable section

variable {σ K : Type} [Field K]

abbrev ExpVec (σ : Type) := σ →₀ ℕ
abbrev NFMap (σ K : Type) [Field K] := Module.End K (MvPolynomial σ K)
abbrev TermOrder (σ : Type) := MonomialOrder.{0,0} σ

/-- Leading-monomial characterization of a Gröbner basis. -/
def groebner (I : Ideal (MvPolynomial σ K)) (m : TermOrder σ)
    (G : Set (MvPolynomial σ K)) : Prop :=
  (∀ g ∈ G, g ∈ I ∧ g ≠ 0) ∧
  ∀ f ∈ I, f ≠ 0 → ∃ g ∈ G, m.degree g ≤ m.degree f

def standard (I : Ideal (MvPolynomial σ K)) (m : TermOrder σ) (t : ExpVec σ) : Prop :=
  ∀ g ∈ I, g ≠ 0 → ¬ m.degree g ≤ t

def remainder (I : Ideal (MvPolynomial σ K)) (m : TermOrder σ)
    (p r : MvPolynomial σ K) : Prop :=
  p - r ∈ I ∧ ∀ t ∈ r.support, standard I m t

def normal (I : Ideal (MvPolynomial σ K)) (m : TermOrder σ) (F : NFMap σ K) : Prop :=
  ∀ p, remainder I m p (F p)

def row (F : NFMap σ K) (t : ExpVec σ) := F (monomial t 1)

def work (F : NFMap σ K) (T : Finset (ExpVec σ)) : ℕ :=
  ∑ t ∈ T, (row F t).support.card

def positions [DecidableEq σ] (F : NFMap σ K) (T : Finset (ExpVec σ)) :
    Finset (ExpVec σ) := T.biUnion fun t => (row F t).support

theorem main :
    ∀ (σ K : Type) [Field K] [DecidableEq σ] (I : Ideal (MvPolynomial σ K)),
    (∀ m : TermOrder σ, ∃! F : NFMap σ K, normal I m F) ∧
    (∀ (m : TermOrder σ) (G : Set (MvPolynomial σ K)), groebner I m G →
      ∀ (F : NFMap σ K), normal I m F → ∀ p r,
      F p = r ↔ p - r ∈ I ∧ ∀ t ∈ r.support, ∀ g ∈ G, ¬ m.degree g ≤ t) ∧
    (∀ (T : Finset (ExpVec σ)) (m : TermOrder σ) (F : NFMap σ K), normal I m F →
      (∀ p : MvPolynomial σ K, p.support ⊆ T →
        F p = ∑ t ∈ T, coeff t p • row F t ∧
        (F p).support ⊆ positions F T) ∧
      (positions F T).card ≤ work F T ∧
      ((∀ t ∈ T, (row F t).support.card ≤ 1) →
        work F T ≤ T.card ∧ ∀ (m' : TermOrder σ) (F' : NFMap σ K), normal I m' F' →
          work F T ≤ work F' T)) ∧
    (∀ (T : Finset (ExpVec σ)) (W : Finset (TermOrder σ)), W.Nonempty →
      ∀ F : TermOrder σ → NFMap σ K, (∀ m, normal I m (F m)) →
      (∃ m ∈ W, ∀ j ∈ W, work (F m) T ≤ work (F j) T) ∧
      (∃ m ∈ W, ∀ j ∈ W, (positions (F m) T).card ≤ (positions (F j) T).card) ∧
      (Infinite K → ∃ p : MvPolynomial σ K, p.support = T ∧
        ∀ m ∈ W, (F m p).support = positions (F m) T)) := by
  sorry

end
end OMA.S_mo_351529
