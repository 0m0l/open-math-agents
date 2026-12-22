import Mathlib

/-!
# Infinitesimally small elements in extensions of models of model-complete theories

Source: https://mathoverflow.net/questions/224756

Let `K ⊆ L` be models of a model-complete theory of fields in a language
extending the ring language. A formula `φ(x, ȳ)` defines a neighborhood basis
at zero in every model. Let `selected` be a subfamily of the basis in `L`
satisfying Guzy and Point's condition C(K) (Definition 2.3 of *Topological
differential fields*). The final parenthetical sentence of the question requires
the selected sets to be canonical extensions. Thus each selected set is an
instance of the same formula with parameters from `K`, interpreted in `L`.
Condition C(K) requires every basis set in `K` to be the trace of a selected set.
Together these give the canonical extension of every basis set, even if distinct
parameter tuples define the same set in `K`.

The claim is that any `t : L` in every selected neighborhood belongs to
`φ(L, c̄)` for every parameter tuple `c̄` from `K`. The tuple has the fixed
finite length of the parameter list of `φ`, which can be zero.
-/

namespace OMA.S_mo_224756

open FirstOrder FirstOrder.Language
open scoped FirstOrder Topology

universe u v w

/-- The one distinguished variable is the sole bounded variable. -/
def neighborhood {S : FirstOrder.Language.{v, w}} {A : Type u} [S.Structure A] {n : ℕ}
    (φ : S.BoundedFormula (Fin n) 1) (c : Fin n → A) : Set A :=
  {x | φ.Realize c (fun _ => x)}

/-- The ring symbols of the larger language are interpreted by the given field operations. -/
def RingExpansion {S : FirstOrder.Language.{v, w}} (i : FirstOrder.Language.ring →ᴸ S)
    (A : Type u) [Field A] [S.Structure A] : Prop :=
  (∀ x, (Structure.funMap (i.onFunction FirstOrder.Ring.addFunc) x : A) = x 0 + x 1) ∧
  (∀ x, (Structure.funMap (i.onFunction FirstOrder.Ring.mulFunc) x : A) = x 0 * x 1) ∧
  (∀ x, (Structure.funMap (i.onFunction FirstOrder.Ring.negFunc) x : A) = -x 0) ∧
  (∀ x, (Structure.funMap (i.onFunction FirstOrder.Ring.zeroFunc) x : A) = 0) ∧
  (∀ x, (Structure.funMap (i.onFunction FirstOrder.Ring.oneFunc) x : A) = 1)

/-- The field topology on a model is Hausdorff, with the indicated basis at zero. -/
def FieldBasis {S : FirstOrder.Language.{v, w}} (A : Type u) [Field A] [TopologicalSpace A]
    [S.Structure A] {n : ℕ} (φ : S.BoundedFormula (Fin n) 1) : Prop :=
  IsTopologicalDivisionRing A ∧ T2Space A ∧
    (𝓝 (0 : A)).HasBasis (fun _ : Fin n → A => True) (neighborhood φ)

def translate {A : Type u} [Add A] (a : A) (V : Set A) : Set A :=
  (fun x => a + x) '' V

/-- The inverse of a set, on the domain of field inversion. -/
def inverseSet {A : Type u} [Field A] (V : Set A) : Set A :=
  (fun x : A => x⁻¹) '' (V \ {0})

/-- Guzy and Point, Definition 2.3, with traces expressed as preimages under the inclusion. -/
def CompatibleFamily {S : FirstOrder.Language.{v, w}} {K L : Type u}
    [Field K] [Field L] [S.Structure K] [S.Structure L]
    (e : K ↪[S] L) (basis : Set (Set K)) (selected : Set (Set L)) : Prop :=
  (∀ V ∈ basis, ∃ W ∈ selected, e ⁻¹' W = V) ∧
  (∀ W ∈ selected, e ⁻¹' W ∈ basis) ∧
  (∀ (a b : K) (W₀ W₁ : Set L), W₀ ∈ selected → W₁ ∈ selected →
    Disjoint (translate a (e ⁻¹' W₀)) (translate b (e ⁻¹' W₁)) →
      Disjoint (translate (e a) W₀) (translate (e b) W₁)) ∧
  (∀ (m : ℕ) (f : S.Functions m) (a : Fin m → K)
      (W₀ : Set L) (W : Fin m → Set L), W₀ ∈ selected → (∀ j, W j ∈ selected) →
    (∀ x : Fin m → K, (∀ j, x j ∈ translate (a j) (e ⁻¹' W j)) →
      Structure.funMap f x ∈ translate (Structure.funMap f a) (e ⁻¹' W₀)) →
    (∀ x : Fin m → L, (∀ j, x j ∈ translate (e (a j)) (W j)) →
      Structure.funMap f x ∈ translate (Structure.funMap f (e ∘ a)) W₀)) ∧
  (∀ (a : K), a ≠ 0 → ∀ (W₀ W₁ : Set L), W₀ ∈ selected → W₁ ∈ selected →
    0 ∉ translate a (e ⁻¹' W₁) →
    inverseSet (translate a (e ⁻¹' W₁)) ⊆ translate a⁻¹ (e ⁻¹' W₀) →
    inverseSet (translate (e a) W₁) ⊆ translate (e a)⁻¹ W₀)

theorem main :
    ∀ {S : FirstOrder.Language.{v, w}} (i : FirstOrder.Language.ring →ᴸ S) (_hi : i.Injective)
    (T : S.Theory) {n : ℕ} (φ : S.BoundedFormula (Fin n) 1)
    (_hTopologicalTheory : ∀ (A : Type u) [S.Structure A] [A ⊨ T],
      ∃ (_ : Field A) (_ : TopologicalSpace A), RingExpansion i A ∧ FieldBasis A φ)
    (hModelComplete : ∀ (A B : Type u) [S.Structure A] [S.Structure B] [A ⊨ T] [B ⊨ T]
      (f : A ↪[S] B), ∃ g : A ↪ₑ[S] B, ∀ a, g a = f a)
    {K L : Type u} [S.Structure K] [S.Structure L] [K ⊨ T] [L ⊨ T]
    [Field K] [Field L] [TopologicalSpace K] [TopologicalSpace L]
    (_hKRing : RingExpansion i K) (_hLRing : RingExpansion i L)
    (_hKBasis : FieldBasis K φ) (_hLBasis : FieldBasis L φ)
    (e : K ↪[S] L) (selected : Set (Set L))
    (_hSubfamily : selected ⊆ Set.range (fun c : Fin n → L => neighborhood φ c))
    (hCompatible : CompatibleFamily e
      (Set.range (fun c : Fin n → K => neighborhood φ c)) selected)
    (hCanonical : ∀ W ∈ selected, ∃ c : Fin n → K, W = neighborhood φ (e ∘ c))
    (t : L) (ht : ∀ W ∈ selected, t ∈ W),
    ∀ c : Fin n → K, t ∈ neighborhood φ (e ∘ c) := by
  sorry

end OMA.S_mo_224756
