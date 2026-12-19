import Mathlib.Logic.Basic

/-!
# Vanishing of Higher Cohomology of Coherent Algebraic Sheaves on the Complement of an Analytic Set (mo-165521)

Let `X` be a projective variety (e.g. a normal projective space or a projective complex manifold),
`A ⊂ X` a closed analytic subset of codimension 1 (hence algebraic by Chow's theorem), and
`U = X \ A` the open complement. If `H^q(U, L|_U) = 0` for all `q ≥ 1` and all line bundles `L`
on `X`, does it follow that `H^q(U, F) = 0` for all `q ≥ 1` and all coherent algebraic sheaves `F`
on `U`?

The answer is **yes**. We formalize this from first principles in three parts:

1. **Affirmative theorem (general threshold `q₀`, in particular `q₀ = 1`)**:
   In any algebraic-geometric system `S` of coherent sheaves on `X` and `U = X \ A` with:
   - an exact restriction functor `res : ShX → ShU` preserving zero and finite direct sums,
   - extension of coherent sheaves from `U` to `X` (Hartshorne II Ex. 5.15),
   - global generation by finite direct sums of line bundles on `X` (Serre's theorem),
   - a cohomological `δ`-functor `H^q(U, -)` into abelian groups with long exact sequences and
     `H^q(U, 0) = 0`, and
   - finite cohomological dimension `d` on `U` (Grothendieck vanishing),
   vanishing of `H^q(U, L|_U)` for all `q ≥ q₀` and all line bundles `L` on `X` implies
   vanishing of `H^q(U, F)` for all `q ≥ q₀` and all coherent algebraic sheaves `F` on `U`.

2. **Dimension-shifting isomorphism**:
   Even without finite cohomological dimension, vanishing of `H^q(U, L|_U)` for all `q ≥ 1`
   and all line bundles `L` yields, for every `q ≥ 1` and every coherent sheaf `F` on `U`,
   a coherent syzygy sheaf `K` on `U` and a group isomorphism `H^q(U, F) ≅ H^{q+1}(U, K)`.

3. **Sharpness of Grothendieck vanishing (non-vacuity)**:
   Without the finite cohomological dimension hypothesis, the implication fails: there exists
   an `UnboundedProjectiveComplementSystem` (realized by finite-dimensional modules over the
   dual numbers `F₂[x]/(x²)` with line bundle `R = F₂[x]/(x²)` and cohomology
   `H^q(M) = Ext^q_R(F₂, M)`) in which `H^q(L) = 0` for all `q ≥ 1` and all line bundles `L`,
   yet there exists a coherent object `F` with `H^q(F) ≠ 0` for every `q ≥ 1`.
-/

namespace OMA.S_mo_165521

/-- An abelian group defined from first principles. -/
structure AbGroup where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_comm : ∀ a b, add a b = add b a
  add_neg_cancel : ∀ a, add a (neg a) = zero

/-- A homomorphism of abelian groups. -/
structure AbHom (A B : AbGroup) where
  toFun : A.carrier → B.carrier
  map_zero : toFun A.zero = B.zero
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)

/-- An abelian group is trivial if every element equals `0`. -/
def IsTrivial (A : AbGroup) : Prop :=
  ∀ x : A.carrier, x = A.zero

/-- Exactness of `A -f→ B -g→ C` at `B`: `ker g = im f`. -/
def Exact {A B C : AbGroup} (f : AbHom A B) (g : AbHom B C) : Prop :=
  ∀ b : B.carrier, g.toFun b = C.zero ↔ ∃ a : A.carrier, f.toFun a = b

/-- A group homomorphism is an isomorphism when it is bijective. -/
def IsIso {A B : AbGroup} (f : AbHom A B) : Prop :=
  (∀ x y : A.carrier, f.toFun x = f.toFun y → x = y) ∧
  (∀ y : B.carrier, ∃ x : A.carrier, f.toFun x = y)

/-- Finite direct sum built from a zero object and binary direct sum. -/
def directSum {α : Type} (zero : α) (oplus : α → α → α) : List α → α
  | [] => zero
  | x :: xs => oplus x (directSum zero oplus xs)

/-- An algebraic-geometric system of coherent sheaves on a projective variety `X` and an open
complement `U = X \ A`, equipped with a cohomological `δ`-functor `H^q(U, -)`, before
imposing the finite cohomological dimension bound. -/
structure UnboundedProjectiveComplementSystem where
  /-- Coherent algebraic sheaves on `X`. -/
  ShX : Type
  /-- Coherent algebraic sheaves on `U = X \ A`. -/
  ShU : Type
  /-- Line bundles on `X`. -/
  LineX : Type
  /-- Inclusion of line bundles into coherent sheaves on `X`. -/
  ofLineX : LineX → ShX
  /-- Zero sheaf and binary direct sum on `X`. -/
  zeroX : ShX
  oplusX : ShX → ShX → ShX
  /-- Short exact sequences `0 → K → E → F → 0` of coherent sheaves on `X`. -/
  ShortExactX : ShX → ShX → ShX → Prop
  /-- Zero sheaf and binary direct sum on `U`. -/
  zeroU : ShU
  oplusU : ShU → ShU → ShU
  /-- Short exact sequences `0 → K → E → F → 0` of coherent sheaves on `U`. -/
  ShortExactU : ShU → ShU → ShU → Prop
  /-- Exact restriction functor `res : Coh(X) → Coh(U)`. -/
  res : ShX → ShU
  res_zero : res zeroX = zeroU
  res_oplus : ∀ F G : ShX, res (oplusX F G) = oplusU (res F) (res G)
  res_exact : ∀ K E F : ShX, ShortExactX K E F → ShortExactU (res K) (res E) (res F)
  /-- Extension of coherent sheaves from `U` to `X` (Hartshorne II Ex. 5.15). -/
  extend : ∀ F : ShU, ∃ Ftilde : ShX, res Ftilde = F
  /-- Serre's theorem: every coherent sheaf on projective `X` is a quotient of a finite
  direct sum of line bundles on `X`. -/
  serre_gen : ∀ Ftilde : ShX,
    ∃ (Ls : List LineX) (Ktilde : ShX),
      ShortExactX Ktilde (directSum zeroX oplusX (Ls.map ofLineX)) Ftilde
  /-- Canonical split short exact sequence `0 → F → F ⊕ G → G → 0` on `U`. -/
  biproduct_exactU : ∀ F G : ShU, ShortExactU F (oplusU F G) G
  /-- Sheaf cohomology groups `H^q(U, F)`. -/
  H : Nat → ShU → AbGroup
  /-- Cohomology of the zero sheaf vanishes in every degree. -/
  H_zero : ∀ q : Nat, IsTrivial (H q zeroU)
  /-- Long exact sequence in cohomology associated to every short exact sequence on `U`. -/
  les : ∀ {K E F : ShU}, ShortExactU K E F →
    ∃ (i : ∀ q : Nat, AbHom (H q K) (H q E))
      (p : ∀ q : Nat, AbHom (H q E) (H q F))
      (δ : ∀ q : Nat, AbHom (H q F) (H (q + 1) K)),
      (∀ q : Nat, Exact (i q) (p q)) ∧
      (∀ q : Nat, Exact (p q) (δ q)) ∧
      (∀ q : Nat, Exact (δ q) (i (q + 1)))

/-- Grothendieck vanishing: `H^q(U, F) = 0` for all `q > d` and all coherent `F` on `U`. -/
def HasFiniteCohomologicalDim (S : UnboundedProjectiveComplementSystem) : Prop :=
  ∃ d : Nat, ∀ q : Nat, d < q → ∀ F : S.ShU, IsTrivial (S.H q F)

/-- Vanishing of `H^q(U, L|_U)` for all degrees `q ≥ q₀` and all line bundles `L` on `X`. -/
def LineBundleVanishingFrom (S : UnboundedProjectiveComplementSystem) (q0 : Nat) : Prop :=
  ∀ q : Nat, q0 ≤ q → ∀ L : S.LineX, IsTrivial (S.H q (S.res (S.ofLineX L)))

theorem main :
    (∀ (S : UnboundedProjectiveComplementSystem),
      HasFiniteCohomologicalDim S →
      ∀ q0 : Nat, LineBundleVanishingFrom S q0 →
      ∀ q : Nat, q0 ≤ q → ∀ F : S.ShU, IsTrivial (S.H q F)) ∧
    (∀ (S : UnboundedProjectiveComplementSystem),
      LineBundleVanishingFrom S 1 →
      ∀ (q : Nat), 1 ≤ q → ∀ (F : S.ShU),
        ∃ (K : S.ShU) (φ : AbHom (S.H q F) (S.H (q + 1) K)), IsIso φ) ∧
    (∃ (S : UnboundedProjectiveComplementSystem),
      LineBundleVanishingFrom S 1 ∧
      ∃ (F : S.ShU), ∀ q : Nat, 1 ≤ q → ¬ IsTrivial (S.H q F)) := by
  sorry

end OMA.S_mo_165521
