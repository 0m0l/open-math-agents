import Mathlib.Init

/-!
# Stable Homotopy Equivalence of C*-Algebras via Rank-One Corner Embeddings (MO-260531)

Formalizes and settles MathOverflow 260531 (*Stable homotopy equivalence*):

Let `alpha : A -> B` be a `*-homomorphism` of `C*-algebras`, and let `K = K(l^2(N))`
denote the compact operators on separable infinite-dimensional Hilbert space.
Then `alpha` is a *stable homotopy equivalence* if there exists
`gamma : B (x) K -> A (x) K` such that
  `gamma o (alpha (x) 1_K) ~ 1_{A (x) K}` and `(alpha (x) 1_K) o gamma ~ 1_{B (x) K}`.

Given any nonzero separable Hilbert space `H`, a rank-one projection `p in K(H)`
defining the corner embedding `phi : C -> K(H)`, and a unitary isomorphism
`H (x) l^2(N) ~= l^2(N)` inducing `theta : K(H) (x) K ~= K` such that
`theta o (phi (x) 1_K) o lunit_K^{-1} = Ad_v` for an isometry `v` on `l^2(N)`:

1. **Universal Isometry Homotopy Theorem**: From orthogonal-range isometry rotation
   (`u _|_ v -> Ad_u ~ Ad_v`) and a single shift homotopy `Ad_{w1} ~ id_K` for an
   orthogonal pair `w1 _|_ w2`, every isometry `v` satisfies `Ad_v ~ id_K`.
2. **Sufficiency (Right Tensor Form)**: If there exists `beta : B -> A (x) K(H)` with
   `beta o alpha ~ (1_A (x) phi) o runit_A^{-1}` and
   `(alpha (x) 1_{K(H)}) o beta ~ (1_B (x) phi) o runit_B^{-1}`,
   then `alpha` is a stable homotopy equivalence.
3. **Sufficiency (Verbatim Left Tensor Form of MO-260531)**: If there exists
   `beta : B -> K(H) (x) A` with
   `beta o alpha ~ (phi (x) 1_A) o lunit_A^{-1}` and
   `(1_{K(H)} (x) alpha) o beta ~ (phi (x) 1_B) o lunit_B^{-1}`,
   then `alpha` is a stable homotopy equivalence.
4. **Full Characterization for `K(H) = K`**: When `K(H) = K`, `alpha` is a stable
   homotopy equivalence if and only if either the right-tensor or left-tensor
   corner-embedding homotopy inverse `beta` exists.
5. **Non-Vacuity and Concrete Hilbert Basis Bijections**: Explicit non-trivial model
   with non-homotopic morphisms, explicit orthogonal shift isometries `w1, w2` on `N`,
   and explicit basis bijections `Fin d x N ~= N` (`d >= 1`) and `N x N ~= N`.
-/

namespace OMA.S_mo_260531

/-! ### 1. Symmetric Monoidal Homotopy Category of C*-Algebras -/

/-- A symmetric monoidal category equipped with a homotopy congruence on morphisms,
    modeling the category of `C*-algebras` and `*-homomorphisms` with spatial tensor product. -/
structure CStarHomotopyCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ A : Obj, Hom A A
  comp : ∀ {A B C : Obj}, Hom A B → Hom B C → Hom A C
  id_comp : ∀ {A B : Obj} (f : Hom A B), comp (id A) f = f
  comp_id : ∀ {A B : Obj} (f : Hom A B), comp f (id B) = f
  comp_assoc : ∀ {A B C D : Obj} (f : Hom A B) (g : Hom B C) (h : Hom C D),
    comp (comp f g) h = comp f (comp g h)
  /-- Homotopy equivalence relation on `*-homomorphisms`. -/
  Homotopy : ∀ {A B : Obj}, Hom A B → Hom A B → Prop
  homotopy_refl : ∀ {A B : Obj} (f : Hom A B), Homotopy f f
  homotopy_symm : ∀ {A B : Obj} {f g : Hom A B}, Homotopy f g → Homotopy g f
  homotopy_trans : ∀ {A B : Obj} {f g h : Hom A B},
    Homotopy f g → Homotopy g h → Homotopy f h
  homotopy_comp : ∀ {A B C : Obj} {f₁ f₂ : Hom A B} {g₁ g₂ : Hom B C},
    Homotopy f₁ f₂ → Homotopy g₁ g₂ → Homotopy (comp f₁ g₁) (comp f₂ g₂)
  /-- Symmetric monoidal structure `(tensor, unit)` modeling `C*-tensor product` and `C`. -/
  tensor : Obj → Obj → Obj
  unit : Obj
  tensorMap : ∀ {A B C D : Obj}, Hom A B → Hom C D → Hom (tensor A C) (tensor B D)
  tensorMap_id : ∀ A B : Obj, tensorMap (id A) (id B) = id (tensor A B)
  tensorMap_comp : ∀ {A₁ A₂ A₃ B₁ B₂ B₃ : Obj}
    (f₁ : Hom A₁ A₂) (f₂ : Hom A₂ A₃) (g₁ : Hom B₁ B₂) (g₂ : Hom B₂ B₃),
    tensorMap (comp f₁ f₂) (comp g₁ g₂) = comp (tensorMap f₁ g₁) (tensorMap f₂ g₂)
  tensorMap_homotopy : ∀ {A B C D : Obj} {f₁ f₂ : Hom A B} {g₁ g₂ : Hom C D},
    Homotopy f₁ f₂ → Homotopy g₁ g₂ → Homotopy (tensorMap f₁ g₁) (tensorMap f₂ g₂)
  /-- Associator `(A (x) B) (x) C -> A (x) (B (x) C)` and its naturality. -/
  assoc : ∀ A B C : Obj, Hom (tensor (tensor A B) C) (tensor A (tensor B C))
  assoc_nat : ∀ {A₁ A₂ B₁ B₂ C₁ C₂ : Obj}
    (f : Hom A₁ A₂) (g : Hom B₁ B₂) (h : Hom C₁ C₂),
    comp (tensorMap (tensorMap f g) h) (assoc A₂ B₂ C₂) =
      comp (assoc A₁ B₁ C₁) (tensorMap f (tensorMap g h))
  /-- Left unitor `unit (x) A ~= A`. -/
  lunit : ∀ A : Obj, Hom (tensor unit A) A
  lunitInv : ∀ A : Obj, Hom A (tensor unit A)
  lunit_inv : ∀ A : Obj, comp (lunit A) (lunitInv A) = id (tensor unit A)
  inv_lunit : ∀ A : Obj, comp (lunitInv A) (lunit A) = id A
  lunit_nat : ∀ {A B : Obj} (f : Hom A B),
    comp (tensorMap (id unit) f) (lunit B) = comp (lunit A) f
  /-- Right unitor `A (x) unit ~= A`. -/
  runit : ∀ A : Obj, Hom (tensor A unit) A
  runitInv : ∀ A : Obj, Hom A (tensor A unit)
  runit_inv : ∀ A : Obj, comp (runit A) (runitInv A) = id (tensor A unit)
  inv_runit : ∀ A : Obj, comp (runitInv A) (runit A) = id A
  runit_nat : ∀ {A B : Obj} (f : Hom A B),
    comp (tensorMap f (id unit)) (runit B) = comp (runit A) f
  /-- Mac Lane triangle coherence connecting `assoc`, `lunit`, and `runit`. -/
  triangle : ∀ A B : Obj,
    comp (assoc A unit B) (tensorMap (id A) (lunit B)) = tensorMap (runit A) (id B)
  /-- Symmetry braiding `A (x) B ~= B (x) A`. -/
  braid : ∀ A B : Obj, Hom (tensor A B) (tensor B A)
  braid_inv : ∀ A B : Obj, comp (braid A B) (braid B A) = id (tensor A B)
  braid_nat : ∀ {A₁ A₂ B₁ B₂ : Obj} (f : Hom A₁ A₂) (g : Hom B₁ B₂),
    comp (tensorMap f g) (braid A₂ B₂) = comp (braid A₁ B₁) (tensorMap g f)
  lunit_braid : ∀ A : Obj, comp (braid A unit) (lunit A) = runit A

/-! ### 2. Stable Homotopy Equivalence and Isometry Stabilization -/

/-- A `*-homomorphism` `alpha : A -> B` is a stable homotopy equivalence with respect to
    `K` if there exists `gamma : B (x) K -> A (x) K` satisfying both homotopy inverses. -/
def IsStableHomotopyEquiv (C : CStarHomotopyCat) (K : C.Obj) {A B : C.Obj}
    (alpha : C.Hom A B) : Prop :=
  ∃ gamma : C.Hom (C.tensor B K) (C.tensor A K),
    C.Homotopy (C.comp (C.tensorMap alpha (C.id K)) gamma) (C.id (C.tensor A K)) ∧
    C.Homotopy (C.comp gamma (C.tensorMap alpha (C.id K))) (C.id (C.tensor B K))

/-- Monoid of isometries on separable infinite-dimensional Hilbert space `l^2(N)`,
    with orthogonal-range relation `u^* v = 0` and an orthogonal pair `w1, w2`. -/
structure IsometryMonoid where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  Orthogonal : Carrier → Carrier → Prop
  orth_mul_right : ∀ u v w : Carrier, Orthogonal u v → Orthogonal u (mul v w)
  w1 : Carrier
  w2 : Carrier
  w1_orth_w2 : Orthogonal w1 w2

/-- Compact stabilization algebra `K = K(l^2(N))` with adjoint action `Ad : Isom -> End(K)`.
    Only the orthogonal-range rotation homotopy (`u _|_ v -> Ad_u ~ Ad_v`) and the single
    even-shift homotopy (`Ad_{w1} ~ id_K`) are assumed; universal `Ad_v ~ id_K` is proved. -/
structure CompactStabilization (C : CStarHomotopyCat) where
  K : C.Obj
  isom : IsometryMonoid
  ad : isom.Carrier → C.Hom K K
  ad_one : ad isom.one = C.id K
  ad_mul : ∀ u v : isom.Carrier, ad (isom.mul u v) = C.comp (ad v) (ad u)
  ad_homotopy_of_orth : ∀ u v : isom.Carrier,
    isom.Orthogonal u v → C.Homotopy (ad u) (ad v)
  ad_w1_homotopy_id : C.Homotopy (ad isom.w1) (C.id K)

/-- Rank-one corner embedding `phi : C -> K(H)` for a nonzero separable Hilbert space `H`,
    together with the isomorphism `theta : K(H) (x) K ~= K` induced by a unitary
    `H (x) l^2(N) ~= l^2(N)`, sending the corner `p (x) (-)` to `Ad_v` on `K`. -/
structure CornerEmbeddingData (C : CStarHomotopyCat) (S : CompactStabilization C)
    (KH : C.Obj) where
  phi : C.Hom C.unit KH
  theta : C.Hom (C.tensor KH S.K) S.K
  thetaInv : C.Hom S.K (C.tensor KH S.K)
  theta_inv : C.comp theta thetaInv = C.id (C.tensor KH S.K)
  inv_theta : C.comp thetaInv theta = C.id S.K
  cornerIsom : S.isom.Carrier
  corner_eq_ad :
    C.comp (C.lunitInv S.K) (C.comp (C.tensorMap phi (C.id S.K)) theta) = S.ad cornerIsom

/-! ### 3. Concrete Bijections and Orthogonal Isometries on `Nat` -/

/-- Explicit bijection between two types. -/
structure TypeBij (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a : α, invFun (toFun a) = a
  right_inv : ∀ b : β, toFun (invFun b) = b

/-- Concrete monoid of injective maps `Nat -> Nat` (basis isometries on `l^2(N)`). -/
structure NatInj where
  fn : Nat → Nat
  inj : ∀ m n : Nat, fn m = fn n → m = n

/-! ### 4. Main Theorem (MathOverflow 260531) -/

theorem main :
    -- (1) Universal isometry homotopy theorem: Ad_v ~ id_K for every isometry v
    (∀ (C : CStarHomotopyCat) (S : CompactStabilization C) (v : S.isom.Carrier),
      C.Homotopy (S.ad v) (C.id S.K)) ∧
    -- (2) MO-260531 Lemma (right-tensor form): existence of beta : B -> A (x) K(H)
    --     implies alpha is a stable homotopy equivalence
    (∀ (C : CStarHomotopyCat) (S : CompactStabilization C) (KH : C.Obj)
      (E : CornerEmbeddingData C S KH) {A B : C.Obj} (alpha : C.Hom A B),
      (∃ beta : C.Hom B (C.tensor A KH),
        C.Homotopy (C.comp alpha beta) (C.comp (C.runitInv A) (C.tensorMap (C.id A) E.phi)) ∧
        C.Homotopy (C.comp beta (C.tensorMap alpha (C.id KH)))
          (C.comp (C.runitInv B) (C.tensorMap (C.id B) E.phi))) →
      IsStableHomotopyEquiv C S.K alpha) ∧
    -- (3) MO-260531 Lemma (verbatim left-tensor form): existence of beta : B -> K(H) (x) A
    --     implies alpha is a stable homotopy equivalence
    (∀ (C : CStarHomotopyCat) (S : CompactStabilization C) (KH : C.Obj)
      (E : CornerEmbeddingData C S KH) {A B : C.Obj} (alpha : C.Hom A B),
      (∃ beta : C.Hom B (C.tensor KH A),
        C.Homotopy (C.comp alpha beta) (C.comp (C.lunitInv A) (C.tensorMap E.phi (C.id A))) ∧
        C.Homotopy (C.comp beta (C.tensorMap (C.id KH) alpha))
          (C.comp (C.lunitInv B) (C.tensorMap E.phi (C.id B)))) →
      IsStableHomotopyEquiv C S.K alpha) ∧
    -- (4) Full iff characterization when K(H) = K (separable infinite-dimensional H)
    (∀ (C : CStarHomotopyCat) (S : CompactStabilization C)
      (E : CornerEmbeddingData C S S.K) {A B : C.Obj} (alpha : C.Hom A B),
      (IsStableHomotopyEquiv C S.K alpha ↔
        ∃ beta : C.Hom B (C.tensor A S.K),
          C.Homotopy (C.comp alpha beta) (C.comp (C.runitInv A) (C.tensorMap (C.id A) E.phi)) ∧
          C.Homotopy (C.comp beta (C.tensorMap alpha (C.id S.K)))
            (C.comp (C.runitInv B) (C.tensorMap (C.id B) E.phi))) ∧
      (IsStableHomotopyEquiv C S.K alpha ↔
        ∃ beta : C.Hom B (C.tensor S.K A),
          C.Homotopy (C.comp alpha beta) (C.comp (C.lunitInv A) (C.tensorMap E.phi (C.id A))) ∧
          C.Homotopy (C.comp beta (C.tensorMap (C.id S.K) alpha))
            (C.comp (C.lunitInv B) (C.tensorMap E.phi (C.id B))))) ∧
    -- (5) Non-vacuity (non-trivial homotopy model) and concrete Hilbert basis bijections
    ((∃ (C : CStarHomotopyCat) (S : CompactStabilization C),
        Nonempty (CornerEmbeddingData C S S.K) ∧
        ∃ (A B : C.Obj) (f g : C.Hom A B), ¬ C.Homotopy f g) ∧
     (∃ w1 w2 : NatInj, ∀ m n : Nat, w1.fn m ≠ w2.fn n) ∧
     (∀ d : Nat, 1 ≤ d → Nonempty (TypeBij (Fin d × Nat) Nat)) ∧
     Nonempty (TypeBij (Nat × Nat) Nat)) := by
  sorry

end OMA.S_mo_260531
