import Mathlib

/-!
# Finiteness lemma for Gauss diagram formulae (arxiv-2609.29946)

Source: https://arxiv.org/abs/2609.29946, Lemma (`\label{lem:GDF_finiteness}`) in
`sections/Gauss_diagrams.tex`: for any singular long knot diagram `K` with `n + 1` singular
crossings and any based signed Gauss diagram `G` with `n` arrows (`n : ℕ`), the pairing
`⟨G, K⟩ = 0`.

Conventions:
- All Gauss diagrams are based (representing long knot diagrams). Cutting the oriented circle at
  the base point identifies the punctured circle with an oriented line, so the `2 * m` distinct
  endpoints of `m` arrows carry a strict linear order modeled by pairwise distinct values in `ℕ`.
- Each arrow `i : Fin m` has a foot (undercrossing), a head (overcrossing), and a sign in `Bool`
  (`true` for `+1`, `false` for `-1`).
- Two based signed Gauss diagrams of size `n` agree up to orientation-preserving homeomorphism of
  the based circle iff there is a bijection between their arrows preserving signs and the strict
  linear order of all `2 * n` endpoints.
- `pairing G D` counts the `n`-arrow subdiagrams `S` of `D` isomorphic to `G`.
- A singular diagram `K` with `n + 1` singular arrows specifies `K.base` (the all-positive
  resolution) together with an injection `K.sing : Fin (n + 1) ↪ Fin m`. For a sign choice
  `ε : Fin (n + 1) → Bool`, `resolve K ε` swaps the foot and head and flips the sign of each
  singular arrow `K.sing j` with `ε j = false`, leaving all other arrows unchanged.
- `singularPairing G K` is the alternating sum over `ε : Fin (n + 1) → Bool` weighted by
  `∏ j, signInt (ε j)` of `pairing G (resolve K ε)`.

Credit: @yhay81

Note on what is not stated: planarity / realizability of the Gauss diagram as a classical (rather
than virtual) long knot diagram is not assumed; the result holds for all based signed Gauss
diagrams and hence for all singular long knot diagrams. The corollary `thm:GDF_finiteness`
(Vassiliev finite-type property for knot invariants) is not formalized here.
-/

namespace OMA.S_arxiv_2609_29946

/-- Integer value of a crossing or resolution sign (`true ↦ 1`, `false ↦ -1`). -/
def signInt (b : Bool) : ℤ :=
  if b then 1 else -1

/-- A based signed Gauss diagram with `m` arrows. Endpoints lie in `ℕ` representing the linear
order obtained by cutting the counterclockwise circle at the base point. -/
structure SignedGaussDiagram (m : ℕ) where
  foot : Fin m → ℕ
  head : Fin m → ℕ
  sign : Fin m → Bool
  endpoints_injective : Function.Injective (Sum.elim foot head)

/-- Position of an arrow endpoint (`Sum.inl i` for foot, `Sum.inr i` for head). -/
def SignedGaussDiagram.endpoint {m : ℕ} (D : SignedGaussDiagram m) : Fin m ⊕ Fin m → ℕ :=
  Sum.elim D.foot D.head

/-- `MatchesAt G D S` holds iff the `n`-arrow subdiagram of `D` supported on `S` is isomorphic to
`G` up to orientation-preserving homeomorphism of the based circle. -/
def MatchesAt {n m : ℕ} (G : SignedGaussDiagram n) (D : SignedGaussDiagram m)
    (S : Finset (Fin m)) : Prop :=
  ∃ f : Fin n ↪ Fin m,
    Finset.univ.map f = S ∧
      (∀ i : Fin n, G.sign i = D.sign (f i)) ∧
      ∀ x y : Fin n ⊕ Fin n,
        G.endpoint x < G.endpoint y ↔
          D.endpoint (Sum.map f f x) < D.endpoint (Sum.map f f y)

open scoped Classical in
/-- Pairing `⟨G, D⟩` counting occurrences of `G` as an `n`-arrow subdiagram of `D`. -/
noncomputable def pairing {n m : ℕ} (G : SignedGaussDiagram n) (D : SignedGaussDiagram m) : ℤ :=
  ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard n,
    if MatchesAt G D S then 1 else 0

/-- A singular based signed Gauss diagram with `m` total arrows and `k` distinguished singular
crossings; `base` records the all-positive resolution (`ε ≡ true`). -/
structure SingularGaussDiagram (m k : ℕ) where
  base : SignedGaussDiagram m
  sing : Fin k ↪ Fin m

/-- Resolution of a singular diagram `K` at sign vector `ε : Fin k → Bool`. Each singular arrow
`K.sing j` with `ε j = false` has its foot and head swapped and its sign negated. -/
noncomputable def resolve {m k : ℕ} (K : SingularGaussDiagram m k) (ε : Fin k → Bool) :
    SignedGaussDiagram m :=
  let flipped : Fin m → Bool := fun i =>
    open Classical in
    if h : ∃ j : Fin k, K.sing j = i then !ε h.choose else false
  { foot := fun i => if flipped i then K.base.head i else K.base.foot i
    head := fun i => if flipped i then K.base.foot i else K.base.head i
    sign := fun i => if flipped i then !K.base.sign i else K.base.sign i
    endpoints_injective := by
      let swapFn : Fin m ⊕ Fin m → Fin m ⊕ Fin m := fun x =>
        match x with
        | Sum.inl i => if flipped i then Sum.inr i else Sum.inl i
        | Sum.inr i => if flipped i then Sum.inl i else Sum.inr i
      have hswap_invol : Function.Involutive swapFn := by
        intro x
        cases x with
        | inl i =>
          by_cases hf : flipped i <;> simp [swapFn, hf]
        | inr i =>
          by_cases hf : flipped i <;> simp [swapFn, hf]
      have hcomp :
          Sum.elim
            (fun i => if flipped i then K.base.head i else K.base.foot i)
            (fun i => if flipped i then K.base.foot i else K.base.head i) =
          Sum.elim K.base.foot K.base.head ∘ swapFn := by
        funext x
        cases x with
        | inl i =>
          by_cases hf : flipped i <;> simp [swapFn, hf]
        | inr i =>
          by_cases hf : flipped i <;> simp [swapFn, hf]
      rw [hcomp]
      exact K.base.endpoints_injective.comp hswap_invol.injective }

/-- Alternating pairing `⟨G, K⟩` over all `2 ^ k` resolutions of `K`. -/
noncomputable def singularPairing {n m k : ℕ} (G : SignedGaussDiagram n)
    (K : SingularGaussDiagram m k) : ℤ :=
  ∑ ε : Fin k → Bool,
    (∏ j : Fin k, signInt (ε j)) * pairing G (resolve K ε)

/-- For any based signed Gauss diagram `G` with `n` arrows and any singular based signed Gauss
diagram `K` with `n + 1` singular crossings, the alternating pairing `⟨G, K⟩` vanishes. -/
theorem main :
    ∀ (n m : ℕ) (G : SignedGaussDiagram n) (K : SingularGaussDiagram m (n + 1)),
      singularPairing G K = 0 := by
  sorry

end OMA.S_arxiv_2609_29946
