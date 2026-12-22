import Mathlib

/-!
# Affine Schubert cells and Bruhat order

Source: https://mathoverflow.net/questions/131171/affine-schubert-cells-and-bruhat-order

For a simply connected group over an algebraically closed field, take a Borel containing
the maximal torus, the corresponding Iwahori I, and the integral loop group K.
For each dominant cocharacter λ, describe the affine Weyl elements below the translation
by λ and the preimage of the open Cartan orbit KλK/K in the affine Schubert variety.

Choose any reduced word for the translation. The lower interval consists of the products
of all its subwords, including the empty one. Write each product as t^μ v with v in the
finite Weyl group W. The preimage is the union of the cells whose subword products
have μ in the W-orbit of λ.

The statement uses the Weyl and loop-group data of this setting. G denotes the loop
group of field-valued Laurent series points. L denotes the cocharacter lattice,
written multiplicatively, and ρ is the finite Weyl action. The semidirect product
uses translation-first coordinates: its group law is (μ,u)(ν,v) = (μ ρ(u)(ν),uv).
The Coxeter system is the affine one. The normalizer map π is the quotient by the
integral torus, which lies in I. Its section r chooses representatives, and the
representatives of the finite Weyl subgroup lie in K.

The set D is the dominant chamber. Every finite Weyl orbit meets D, including
weights on the walls. The distinct K-double cosets of dominant translations are
the separation part of the Cartan decomposition. The closure hypothesis is the
Schubert decomposition supplied by the question. These are the only structural
inputs from the loop-group geometry. For the decompositions, see Görtz,
*Affine Springer Fibers and Affine Deligne-Lusztig Varieties*, Theorems 2.17 and 2.18.
The fiber is stated as a subset of G/I by intersecting the domain of the restricted
projection with the ambient preimage. All flag and Grassmannian cells here are sets
of points over the given algebraically closed field.
-/

namespace OMA.S_mo_131171

variable {S Q : Type} [Group Q] {M : CoxeterMatrix S}

/-- Strong Bruhat order in its reduced subword formulation. -/
def BruhatLE (cs : CoxeterSystem M Q) (u v : Q) : Prop :=
  ∃ a b : List S, cs.IsReduced a ∧ cs.IsReduced b ∧
    cs.wordProd a = u ∧ cs.wordProd b = v ∧ a.Sublist b

/-- Evaluate the subwords of a chosen reduced expression in order. -/
def labels (cs : CoxeterSystem M Q) (word : List S) : List Q :=
  word.sublists.map cs.wordProd

variable {G : Type} [Group G]

/-- The set H g H / H of left cosets represented by the double coset H g H. -/
def cell (H : Subgroup G) (g : G) : Set (G ⧸ H) :=
  (fun x : G => (x : G ⧸ H)) '' DoubleCoset.doubleCoset g H H

/-- The natural projection gI ↦ gK. -/
def projection {I K : Subgroup G} (hIK : I ≤ K) : (G ⧸ I) → (G ⧸ K) :=
  Quotient.lift (fun x : G => (x : G ⧸ K)) fun _ _ h =>
    QuotientGroup.eq.mpr (hIK (QuotientGroup.leftRel_apply.mp h))

variable {L W : Type} [CommGroup L] [Group W]

/-- Explicit subword lists for the interval and a Weyl-orbit test for the fiber. -/
theorem main :
    ∀ [Finite W] {S : Type} {M : CoxeterMatrix S}
    (ρ : W →* MulAut L) (cs : CoxeterSystem M (SemidirectProduct L W ρ))
    (I K N : Subgroup G) (hIK : I ≤ K)
    (π : N →* SemidirectProduct L W ρ)
    (r : SemidirectProduct L W ρ → N) (hr : ∀ x, π (r x) = x)
    (hker : π.ker ≤ I.comap N.subtype)
    (hK : ∀ v : W, (r (SemidirectProduct.inr v) : G) ∈ K)
    (D : Set L) (hD : ∀ μ : L, ∃ ν ∈ D, ∃ v : W, μ = ρ v ν)
    (hCartan : Set.InjOn
      (fun μ : L => DoubleCoset.doubleCoset (r (SemidirectProduct.inl μ) : G) K K) D)
    (flagTopology : TopologicalSpace (G ⧸ I))
    (lam : L) (hLam : lam ∈ D)
    (hClosure : @closure (G ⧸ I) flagTopology (cell I (r (SemidirectProduct.inl lam) : G)) =
      {q | ∃ w, BruhatLE cs w (SemidirectProduct.inl lam) ∧ q ∈ cell I (r w : G)})
    (word : List S) (hred : cs.IsReduced word)
    (hword : cs.wordProd word = SemidirectProduct.inl lam),
    {w | BruhatLE cs w (SemidirectProduct.inl lam)} = {w | w ∈ labels cs word} ∧
    @closure (G ⧸ I) flagTopology (cell I (r (SemidirectProduct.inl lam) : G)) ∩
        projection hIK ⁻¹' cell K (r (SemidirectProduct.inl lam) : G) =
      {q | ∃ w ∈ labels cs word, (∃ v : W, w.left = ρ v lam) ∧ q ∈ cell I (r w : G)} := by
  sorry

end OMA.S_mo_131171
