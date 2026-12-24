import Mathlib

/-!
# Vanishing of Higher Čech Cohomology for the Unit Groupoid

Source: https://mathoverflow.net/q/470608 (question body and comment [0] on the question)
Credit: @yhay81

The question discusses Behrend's Čech complex of a Lie groupoid `X_• = (X_1 ⇉ X_0)`,
obtained by applying a contravariant functor `F` (such as differential `k`-forms `Ω^k`)
to the nerve `N(X_•)` and forming the alternating-sum cochain complex. In comment [0],
the poster observes that for the unit groupoid `u(M)` associated to a space/manifold `M`,
every face map of the nerve is the identity map, so the differential of the Čech complex
is `0` in even degrees and the identity in odd degrees; hence all higher Čech cohomologies
vanish without needing partitions of unity.

Conventions in Mathlib:
- For a topological space `X`, the unit groupoid `u(X)` has object space `X` and morphism
  space the diagonal `Δ_X ⊆ X × X`. Its `n`-th nerve level `Nerve X n` is the subtype of
  `Fin (n + 1) → X` consisting of constant tuples (`∀ i : Fin n, p i.castSucc = p i.succ`),
  equipped with the subspace topology.
- Its face maps `nerveFace X n i : Nerve X (n + 1) → Nerve X n` (`i : Fin (n + 2)`) delete
  the `i`-th entry via `i.succAbove`. They are continuous and give morphisms `faceHom X n i`
  in `TopCat`.
- Applying any contravariant functor `F : TopCatᵒᵖ ⥤ AddCommGrpCat` produces the Čech
  cochain complex `cechComplex F X : CochainComplex AddCommGrpCat ℕ` with degree-`n` term
  `F.obj (op (TopCat.of (Nerve X n)))` and differential
  `∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • F.map (faceHom X n i).op`.
- `theorem main` proves that:
  1. For every `n`, the projection `p ↦ p.1 0` is a homeomorphism `nerveHomeo X n : Nerve X n ≃ₜ X`,
     under which every face map `nerveFace X n i` becomes `id_X`.
  2. For every contravariant functor `F : TopCatᵒᵖ ⥤ AddCommGrpCat`, there exists a cochain
     complex `K : CochainComplex AddCommGrpCat ℕ` with `K.X n = F.obj (op (TopCat.of (Nerve X n)))`
     and `K.d n (n + 1) = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • F.map (faceHom X n i).op`
     such that:
     - For even `n`, `K.d n (n + 1) = 0`.
     - For odd `n`, `K.d n (n + 1)` equals the canonical isomorphism induced by `nerveHomeo`
       (hence is an isomorphism, and corresponds to `id` on `F.obj (op (TopCat.of X))`).
     - `K.homology 0 ≅ F.obj (op (TopCat.of X))`.
     - For every `n ≥ 1`, `K.ExactAt n` and `IsZero (K.homology n)`.

We formalize this for arbitrary topological spaces `X` and contravariant functors
`F : TopCatᵒᵖ ⥤ AddCommGrpCat` (the exact same argument applies in the category of smooth
manifolds with `F = Ω^k`). We do not formalize Morita invariance or partitions of unity.
-/

open CategoryTheory CategoryTheory.Limits Opposite

namespace OMA.S_mo_470608

/-- The `n`-th level of the nerve of the unit groupoid `u(X)`, whose morphisms are pairs
`(x, y)` with `x = y`, so composable `n`-chains are constant `(n + 1)`-tuples in `X`. -/
def Nerve (X : Type*) (n : ℕ) : Type _ :=
  { p : Fin (n + 1) → X // ∀ i : Fin n, p i.castSucc = p i.succ }

instance (X : Type*) [TopologicalSpace X] (n : ℕ) : TopologicalSpace (Nerve X n) :=
  instTopologicalSpaceSubtype

/-- The `i`-th face map of the nerve of `u(X)`, deleting the `i`-th coordinate. -/
def nerveFace (X : Type*) (n : ℕ) (i : Fin (n + 2)) (p : Nerve X (n + 1)) : Nerve X n :=
  ⟨p.1 ∘ i.succAbove, fun j => by
    have hconst : ∀ a b : Fin (n + 2), p.1 a = p.1 b := by
      intro a b
      have h0 : ∀ k : ℕ, (hk : k < n + 2) → p.1 ⟨k, hk⟩ = p.1 ⟨0, by omega⟩ := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk
          exact (p.2 ⟨k, by omega⟩).symm.trans (ih (by omega))
      exact (h0 a.1 a.2).trans (h0 b.1 b.2).symm
    exact hconst _ _⟩

/-- The `i`-th face map as a morphism in `TopCat`. -/
def faceHom (X : Type*) [TopologicalSpace X] (n : ℕ) (i : Fin (n + 2)) :
    TopCat.of (Nerve X (n + 1)) ⟶ TopCat.of (Nerve X n) :=
  TopCat.ofHom ⟨nerveFace X n i, by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun j => ?_
    exact (continuous_apply (i.succAbove j)).comp continuous_subtype_val⟩

/-- The canonical homeomorphism `Nerve X n ≃ₜ X` given by evaluating at `0`. -/
def nerveHomeo (X : Type*) [TopologicalSpace X] (n : ℕ) : Nerve X n ≃ₜ X where
  toFun p := p.1 ⟨0, by omega⟩
  invFun x := ⟨fun _ => x, fun _ => rfl⟩
  left_inv p := by
    apply Subtype.ext
    funext a
    have h0 : ∀ k : ℕ, (hk : k < n + 1) → p.1 ⟨k, hk⟩ = p.1 ⟨0, by omega⟩ := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        exact (p.2 ⟨k, by omega⟩).symm.trans (ih (by omega))
    exact (h0 a.1 a.2).symm
  right_inv _ := rfl
  continuous_toFun := (continuous_apply (⟨0, by omega⟩ : Fin (n + 1))).comp continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun _ => continuous_id) _

/-- The canonical isomorphism `TopCat.of (Nerve X n) ≅ TopCat.of X`. -/
def nerveIso (X : Type*) [TopologicalSpace X] (n : ℕ) :
    TopCat.of (Nerve X n) ≅ TopCat.of X :=
  TopCat.isoOfHomeo (nerveHomeo X n)

/-- The Čech differential `d^n = ∑_{i=0}^{n+1} (-1)^i F(d_i)` of `F` on the nerve of `u(X)`. -/
def cechDiff (X : Type*) [TopologicalSpace X] (F : TopCatᵒᵖ ⥤ AddCommGrpCat) (n : ℕ) :
    F.obj (op (TopCat.of (Nerve X n))) ⟶ F.obj (op (TopCat.of (Nerve X (n + 1)))) :=
  ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • F.map (faceHom X n i).op

theorem main : ∀ {X : Type*} [TopologicalSpace X] (F : TopCatᵒᵖ ⥤ AddCommGrpCat), (∀ (n : ℕ) (i : Fin (n + 2)) (p : Nerve X (n + 1)), nerveHomeo X n (nerveFace X n i p) = nerveHomeo X (n + 1) p) ∧ (∀ n : ℕ, Even n → cechDiff X F n = 0) ∧ (∀ n : ℕ, Odd n → cechDiff X F n = F.map (nerveIso X n).inv.op ≫ F.map (nerveIso X (n + 1)).hom.op ∧ IsIso (cechDiff X F n)) ∧ (∃ hd : ∀ n : ℕ, cechDiff X F n ≫ cechDiff X F (n + 1) = 0, Nonempty ((CochainComplex.of (fun n => F.obj (op (TopCat.of (Nerve X n)))) (cechDiff X F) hd).homology 0 ≅ F.obj (op (TopCat.of X))) ∧ (∀ n : ℕ, 1 ≤ n → (CochainComplex.of (fun n => F.obj (op (TopCat.of (Nerve X n)))) (cechDiff X F) hd).ExactAt n ∧ IsZero ((CochainComplex.of (fun n => F.obj (op (TopCat.of (Nerve X n)))) (cechDiff X F) hd).homology n))) := by sorry

end OMA.S_mo_470608
