import Mathlib

namespace OMA.S_mo_40284

/-- A subset of `k` is Zariski-closed if it is the common zero locus of a set of polynomials. -/
def IsZariskiClosed1 {k : Type} [Field k] (S : Set k) : Prop :=
  ∃ I : Set (Polynomial k), S = {x | ∀ p ∈ I, p.eval x = 0}

/-- A subset of `k × k` is Zariski-closed in `𝔸²_k` if it is the common zero locus of a set of
bivariate polynomials. -/
def IsZariskiClosed2 {k : Type} [Field k] (S : Set (k × k)) : Prop :=
  ∃ I : Set (MvPolynomial (Fin 2) k),
    S = {q | ∀ p ∈ I, MvPolynomial.eval (fun i : Fin 2 => if i = 0 then q.1 else q.2) p = 0}

/-- A subset of `k × k` is closed in the product of the Zariski topologies on `k` if its
complement is a union of rectangles `U × V` whose complements are Zariski-closed in `k`. -/
def IsProductZariskiClosed {k : Type} [Field k] (S : Set (k × k)) : Prop :=
  ∀ q, q ∉ S →
    ∃ U V : Set k, IsZariskiClosed1 Uᶜ ∧ IsZariskiClosed1 Vᶜ ∧ q ∈ U ×ˢ V ∧ Disjoint (U ×ˢ V) S

/-- For any infinite field `k`, the diagonal `Δ = {(x, x) | x ∈ k}` is Zariski-closed in `𝔸²_k`
(so the scheme-theoretic product `𝔸¹_k ×_k 𝔸¹_k` has a closed diagonal), but is NOT closed in the
product of the Zariski topologies on `𝔸¹_k × 𝔸¹_k`. This illustrates why the multiplication
`G × G → G` of a group scheme / locally ringed group cannot use the product topology on `G × G`. -/
theorem main :
    ∀ {k : Type} [Field k] [Infinite k],
      IsZariskiClosed2 {q : k × k | q.1 = q.2} ∧
      ¬ IsProductZariskiClosed {q : k × k | q.1 = q.2} := by
  sorry

end OMA.S_mo_40284
