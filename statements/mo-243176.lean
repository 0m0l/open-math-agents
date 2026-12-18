import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.Directed
import Mathlib.RingTheory.DedekindDomain.Basic

/-!
# Homology of inverse limits over directed inverse systems

Source: https://mathoverflow.net/questions/243176

The question asks whether, for a directed inverse system `{C_α}` of bounded-below cohomologically
indexed chain complexes of projective modules over a Dedekind domain whose transition maps
`C_β → C_α` (`α ≤ β`) are all surjective chain homotopy equivalences, the canonical projections
`H^n(lim C_α) → H^n(C_α)` are isomorphisms for every `α` and every `n`.

We formalize this claim in `main` (which is in fact false for general uncountable directed posets,
and will be disproved via `OMA.disproof`).
-/

namespace OMA.S_mo_243176

/-- A bounded-below (ℕ-indexed) cochain complex of `R`-modules. -/
structure CochainComplex (R : Type) [CommRing R] where
  obj : ℕ → Type
  [addCommGroup : ∀ n, AddCommGroup (obj n)]
  [module : ∀ n, Module R (obj n)]
  d : ∀ n, obj n →ₗ[R] obj (n + 1)
  d_comp_d : ∀ n x, d (n + 1) (d n x) = 0

instance {R : Type} [CommRing R] (C : CochainComplex R) (n : ℕ) : AddCommGroup (C.obj n) :=
  C.addCommGroup n

instance {R : Type} [CommRing R] (C : CochainComplex R) (n : ℕ) : Module R (C.obj n) :=
  C.module n

/-- A morphism of bounded-below cochain complexes over `R`. -/
structure CochainMap {R : Type} [CommRing R] (C D : CochainComplex R) where
  f : ∀ n, C.obj n →ₗ[R] D.obj n
  comm : ∀ n x, D.d n (f n x) = f (n + 1) (C.d n x)

/-- A cochain map `f : C → D` is a chain homotopy equivalence if there exist a cochain map
`g : D → C` and degree `-1` homotopies witnessing `g ∘ f ~ id_C` and `f ∘ g ~ id_D`. -/
def IsChainHomotopyEquiv {R : Type} [CommRing R] {C D : CochainComplex R}
    (f : CochainMap C D) : Prop :=
  ∃ (g : CochainMap D C)
    (sC : ∀ n, C.obj (n + 1) →ₗ[R] C.obj n)
    (sD : ∀ n, D.obj (n + 1) →ₗ[R] D.obj n),
    (∀ x, g.f 0 (f.f 0 x) - x = sC 0 (C.d 0 x)) ∧
    (∀ n x, g.f (n + 1) (f.f (n + 1) x) - x = C.d n (sC n x) + sC (n + 1) (C.d (n + 1) x)) ∧
    (∀ y, f.f 0 (g.f 0 y) - y = sD 0 (D.d 0 y)) ∧
    (∀ n y, f.f (n + 1) (g.f (n + 1) y) - y = D.d n (sD n y) + sD (n + 1) (D.d (n + 1) y))

/-- An inverse system of bounded-below cochain complexes indexed by a poset `I`. -/
structure InverseSystem (R : Type) [CommRing R] (I : Type) [PartialOrder I] where
  obj : I → CochainComplex R
  map : ∀ {α β : I}, α ≤ β → CochainMap (obj β) (obj α)
  map_refl : ∀ (α : I) (n : ℕ) (x : (obj α).obj n), (map (le_refl α)).f n x = x
  map_trans : ∀ {α β γ : I} (h₁ : α ≤ β) (h₂ : β ≤ γ) (n : ℕ) (x : (obj γ).obj n),
    (map (h₁.trans h₂)).f n x = (map h₁).f n ((map h₂).f n x)

/-- The `n`-th module of the inverse limit of an inverse system `S`. -/
def invLimitSubmodule {R I : Type} [CommRing R] [PartialOrder I]
    (S : InverseSystem R I) (n : ℕ) : Submodule R (∀ α : I, (S.obj α).obj n) where
  carrier := {x | ∀ {α β : I} (h : α ≤ β), (S.map h).f n (x β) = x α}
  add_mem' hx hy := fun {α β} h => by
    change (S.map h).f n ( _ + _ ) = _ + _
    rw [map_add, hx h, hy h]
  zero_mem' := fun {α β} h => by
    change (S.map h).f n 0 = 0
    exact map_zero _
  smul_mem' c x hx := fun {α β} h => by
    change (S.map h).f n (c • x β) = c • x α
    rw [map_smul, hx h]

/-- The inverse limit cochain complex `lim S`. -/
def invLimit {R I : Type} [CommRing R] [PartialOrder I]
    (S : InverseSystem R I) : CochainComplex R where
  obj n := invLimitSubmodule S n
  d n :=
    { toFun := fun x =>
        ⟨fun α => (S.obj α).d n (x.1 α), fun h => by
          dsimp only
          rw [← (S.map h).comm, x.2 h]⟩
      map_add' := fun x y => by
        apply Subtype.ext
        funext α
        exact map_add ((S.obj α).d n) (x.1 α) (y.1 α)
      map_smul' := fun c x => by
        apply Subtype.ext
        funext α
        exact map_smul ((S.obj α).d n) c (x.1 α) }
  d_comp_d n x := by
    apply Subtype.ext
    funext α
    exact (S.obj α).d_comp_d n (x.1 α)

/-- The canonical projection `lim S → S.obj α`. -/
def limProj {R I : Type} [CommRing R] [PartialOrder I]
    (S : InverseSystem R I) (α : I) : CochainMap (invLimit S) (S.obj α) where
  f _ :=
    { toFun := fun x => x.1 α
      map_add' := fun _ _ => Eq.refl _
      map_smul' := fun _ _ => Eq.refl _ }
  comm _ _ := Eq.refl _

/-- The submodule of `n`-cocycles `ker(d^n)` of a cochain complex `C`. -/
def cocycles {R : Type} [CommRing R] (C : CochainComplex R) (n : ℕ) : Submodule R (C.obj n) :=
  LinearMap.ker (C.d n)

/-- The submodule of `n`-coboundaries of a cochain complex `C` (`0` in degree `0`,
`im(d^{n-1})` in degree `n ≥ 1`). -/
def coboundaries {R : Type} [CommRing R] (C : CochainComplex R) : ∀ n, Submodule R (C.obj n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (C.d n)

/-- The `n`-th cohomology module `H^n(C) = Z^n(C) / B^n(C)`. -/
def Cohomology {R : Type} [CommRing R] (C : CochainComplex R) (n : ℕ) : Type :=
  (cocycles C n) ⧸ ((coboundaries C n).comap (cocycles C n).subtype)

instance {R : Type} [CommRing R] (C : CochainComplex R) (n : ℕ) :
    AddCommGroup (Cohomology C n) :=
  Submodule.Quotient.addCommGroup _

instance {R : Type} [CommRing R] (C : CochainComplex R) (n : ℕ) :
    Module R (Cohomology C n) :=
  Submodule.Quotient.module _

/-- The linear map on `n`-th cohomology induced by a cochain map `f : C → D`. -/
def inducedCohomology {R : Type} [CommRing R] {C D : CochainComplex R}
    (f : CochainMap C D) (n : ℕ) : Cohomology C n →ₗ[R] Cohomology D n :=
  Submodule.mapQ
    ((coboundaries C n).comap (cocycles C n).subtype)
    ((coboundaries D n).comap (cocycles D n).subtype)
    ((f.f n).restrict (p := cocycles C n) (q := cocycles D n) (fun x hx => by
      change D.d n (f.f n x) = 0
      rw [f.comm, hx, map_zero]))
    (by
      intro x hx
      cases n with
      | zero =>
        change f.f 0 x.1 ∈ (⊥ : Submodule R (D.obj 0))
        have hx0 : x.1 = 0 := hx
        rw [hx0, map_zero]
        exact Submodule.zero_mem _
      | succ k =>
        obtain ⟨y, hy⟩ := hx
        refine ⟨f.f k y, ?_⟩
        change D.d k (f.f k y) = f.f (k + 1) x.1
        rw [f.comm, hy]
        exact Eq.refl _)

/-- Claim from MathOverflow #243176: for every Dedekind domain `R`, every nonempty directed poset
`I`, and every inverse system `S` of bounded-below cochain complexes of projective `R`-modules
whose transition maps are surjective chain homotopy equivalences, the canonical projection
`H^n(lim S) → H^n(S.obj α)` is bijective for every `α : I` and every `n : ℕ`. -/
theorem main :
    ∀ (R : Type) [CommRing R] [IsDedekindDomain R]
      (I : Type) [PartialOrder I] [Nonempty I] [IsDirected I (· ≤ ·)]
      (S : InverseSystem R I),
      (∀ α n, Module.Projective R ((S.obj α).obj n)) →
      (∀ {α β : I} (h : α ≤ β) (n : ℕ), Function.Surjective ((S.map h).f n)) →
      (∀ {α β : I} (h : α ≤ β), IsChainHomotopyEquiv (S.map h)) →
      ∀ (α : I) (n : ℕ), Function.Bijective (inducedCohomology (limProj S α) n) := by
  sorry

end OMA.S_mo_243176
