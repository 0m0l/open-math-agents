import Mathlib

/-!
# Criterion for constancy in Mazur's Eisenstein ideal paper

Source: https://mathoverflow.net/questions/285462

Let `N` be a positive integer not divisible by an odd prime number `p`. Let `G` be an etale
admissible `p`-group over `Spec(Z[1/N])`, that is, a finite flat commutative group scheme over
`Spec(Z[1/N])` admitting a finite filtration by finite flat closed subgroup schemes whose
successive quotients are `Spec(Z[1/N])`-isomorphic to either the constant group scheme `Z/pZ` or
the multiplicative group scheme `mu_p` (B. Mazur, Modular curves and the Eisenstein ideal, Publ.
Math. IHES 47 (1977), Ch. I, Sec. 1 and Lemma 3.4, p. 57, as stated on the source page). Suppose
that the Frobenius morphism `phi_l` acts trivially on `G` for all prime numbers `l` such that
`l` is not congruent to `1` modulo `p` and `l` does not divide `N * p`. Is `G` then constant?
-/

namespace OMA.S_mo_285462

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

/-- The ring `Z[1/N]` for a natural number `N`. -/
abbrev BaseRing (N : ℕ) : Type := Localization.Away (N : ℤ)

/-- The affine base scheme `Spec(Z[1/N])`. -/
noncomputable def baseScheme (N : ℕ) : Scheme.{0} :=
  Spec (CommRingCat.of (BaseRing N))

/-- A commutative group scheme over `S` is finite flat if its structure morphism to `S` is both
finite and flat. -/
def IsFiniteFlatGroupScheme {S : Scheme.{0}}
    (G : let _ := Over.cartesianMonoidalCategory S
         let _ := Over.braidedCategory S
         CommGrp (Over S)) : Prop :=
  let _ := Over.cartesianMonoidalCategory S
  let _ := Over.braidedCategory S
  IsFinite G.X.hom ∧ Flat G.X.hom

/-- A commutative group scheme `G` over `S` is `S`-isomorphic to the constant group scheme
attached to a finite discrete commutative group `A`, characterized by its functor of points
`T ↦ LocallyConstant T A` of commutative groups on `Over S`. -/
def IsConstOfGroup (S : Scheme.{0}) (A : Type) [CommGroup A] [Finite A]
    (G : let _ := Over.cartesianMonoidalCategory S
         let _ := Over.braidedCategory S
         CommGrp (Over S)) : Prop :=
  let _ := Over.cartesianMonoidalCategory S
  let _ := Over.braidedCategory S
  let _ : TopologicalSpace A := ⊥
  ∃ e : ∀ T : Over S, (T ⟶ G.X) ≃* LocallyConstant T.left A,
    ∀ ⦃T' T : Over S⦄ (α : T' ⟶ T) (g : T ⟶ G.X) (x : T'.left),
      e T' (α ≫ g) x = e T g (α.left.base x)

/-- A commutative group scheme `G` over `S` is constant if it is `S`-isomorphic to the constant
group scheme attached to some finite commutative group `A`. -/
def IsConstantGroupScheme (S : Scheme.{0})
    (G : let _ := Over.cartesianMonoidalCategory S
         let _ := Over.braidedCategory S
         CommGrp (Over S)) : Prop :=
  ∃ (A : Type) (_ : CommGroup A) (_ : Finite A), IsConstOfGroup S A G

/-- A commutative group scheme `G` over `S` is `S`-isomorphic to the multiplicative group scheme
`mu_p` over `S`, characterized by its functor of points `T ↦ rootsOfUnity p Γ(T, ⊤)` of
commutative groups on `Over S`. -/
def IsMuPGroupScheme (S : Scheme.{0}) (p : ℕ)
    (G : let _ := Over.cartesianMonoidalCategory S
         let _ := Over.braidedCategory S
         CommGrp (Over S)) : Prop :=
  let _ := Over.cartesianMonoidalCategory S
  let _ := Over.braidedCategory S
  ∃ e : ∀ T : Over S, (T ⟶ G.X) ≃* rootsOfUnity p Γ(T.left, ⊤),
    ∀ ⦃T' T : Over S⦄ (α : T' ⟶ T) (g : T ⟶ G.X),
      ((e T' (α ≫ g) : Γ(T'.left, ⊤)ˣ) : Γ(T'.left, ⊤)) =
        α.left.appTop.hom ((e T g : Γ(T.left, ⊤)ˣ) : Γ(T.left, ⊤))

/-- `Q` is the fppf quotient `G / H` of finite flat commutative group schemes over `S`: there are
`S`-group scheme homomorphisms `i : H ⟶ G` (a closed immersion) and `q : G ⟶ Q` (faithfully flat,
i.e., flat and surjective) such that `i` identifies `H(T)` with `ker(q(T))` for every `S`-scheme
`T`. -/
def IsFppfShortExact {S : Scheme.{0}}
    (H G Q : let _ := Over.cartesianMonoidalCategory S
             let _ := Over.braidedCategory S
             CommGrp (Over S)) : Prop :=
  let _ := Over.cartesianMonoidalCategory S
  let _ := Over.braidedCategory S
  ∃ (i : H ⟶ G) (q : G ⟶ Q),
    IsClosedImmersion i.hom.hom.hom.left ∧
    Flat q.hom.hom.hom.left ∧
    Surjective q.hom.hom.hom.left ∧
    ∀ T : Over S,
      Function.Injective (fun f : T ⟶ H.X ↦ f ≫ i.hom.hom.hom) ∧
      ∀ g : T ⟶ G.X, (∃ f : T ⟶ H.X, f ≫ i.hom.hom.hom = g) ↔ g ≫ q.hom.hom.hom = 1

/-- A finite flat commutative group scheme `Q` over `S` is `S`-isomorphic to one of the two
admissible building blocks `Z/pZ` or `mu_p`. -/
def IsAdmissibleFactor (S : Scheme.{0}) (p : ℕ) [NeZero p]
    (Q : let _ := Over.cartesianMonoidalCategory S
         let _ := Over.braidedCategory S
         CommGrp (Over S)) : Prop :=
  let _ := Over.cartesianMonoidalCategory S
  let _ := Over.braidedCategory S
  IsFiniteFlatGroupScheme Q ∧
    (IsConstOfGroup S (Multiplicative (ZMod p)) Q ∨ IsMuPGroupScheme S p Q)

/-- A commutative group scheme `G` over `S` is an admissible `p`-group if it is finite flat over
`S` and admits a finite filtration `0 = F_0 ⊂ F_1 ⊂ ⋯ ⊂ F_r = G` by finite flat closed subgroup
schemes over `S` whose successive fppf quotients are `S`-isomorphic to `Z/pZ` or `mu_p`. -/
def IsAdmissiblePGroup (S : Scheme.{0}) (p : ℕ) [NeZero p]
    (G : let _ := Over.cartesianMonoidalCategory S
         let _ := Over.braidedCategory S
         CommGrp (Over S)) : Prop :=
  let _ := Over.cartesianMonoidalCategory S
  let _ := Over.braidedCategory S
  IsFiniteFlatGroupScheme G ∧
    ∃ (r : ℕ) (F : Fin (r + 1) → CommGrp (Over S)),
      (∀ j : Fin (r + 1), IsFiniteFlatGroupScheme (F j)) ∧
      Nonempty (F 0 ≅ CommGrp.trivial (Over S)) ∧
      Nonempty (F (Fin.last r) ≅ G) ∧
      ∀ j : Fin r, ∃ Q : CommGrp (Over S),
        IsAdmissibleFactor S p Q ∧
        IsFppfShortExact (F j.castSucc) (F j.succ) Q

/-- The `ℓ`-Frobenius morphism `φ_ℓ` acts trivially on `G`: for every algebraically closed field
`k` of characteristic `ℓ` and every geometric point `x : Spec(k) ⟶ G`, precomposition with the
`ℓ`-power Frobenius endomorphism of `Spec(k)` fixes `x`. -/
def FrobeniusActsTrivially (N : ℕ)
    (G : let _ := Over.cartesianMonoidalCategory (baseScheme N)
         let _ := Over.braidedCategory (baseScheme N)
         CommGrp (Over (baseScheme N)))
    (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  let _ := Over.cartesianMonoidalCategory (baseScheme N)
  let _ := Over.braidedCategory (baseScheme N)
  ∀ (k : Type) [Field k] [CharP k ℓ] [IsAlgClosed k]
    (x : Spec (CommRingCat.of k) ⟶ G.X.left),
    Spec.map (CommRingCat.ofHom (frobenius k ℓ)) ≫ x = x

theorem main :
    ∀ (N p : ℕ),
      0 < N →
      ∀ hp : p.Prime,
        Odd p →
        ¬ p ∣ N →
        let _ : NeZero p := ⟨hp.ne_zero⟩
        let _ := Over.cartesianMonoidalCategory (baseScheme N)
        let _ := Over.braidedCategory (baseScheme N)
        ∀ G : CommGrp (Over (baseScheme N)),
          Etale G.X.hom →
          IsAdmissiblePGroup (baseScheme N) p G →
          (∀ (ℓ : ℕ) (hℓ : ℓ.Prime), ¬ ℓ ≡ 1 [MOD p] → ¬ ℓ ∣ N * p →
            let _ : Fact ℓ.Prime := ⟨hℓ⟩
            FrobeniusActsTrivially N G ℓ) →
          IsConstantGroupScheme (baseScheme N) G := by
  sorry

end OMA.S_mo_285462
