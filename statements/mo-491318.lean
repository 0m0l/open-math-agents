import Mathlib

/-!
# The derived image from the intersection table of a good cover
Source: https://mathoverflow.net/questions/491318
Credit: @asieke

Use the usual singular cochain model on nice spaces. A complex of
presheaves represents its degreewise sheafification in the derived
category. A local quasi-isomorphism means an isomorphism on the stalks
of all its cohomology presheaves. This retains the differentials and
the restriction maps simultaneously.

On W take cochains on the intersection of the listed total spaces Vᵢ
for exactly those indices with W ⊆ Uᵢ. The construction table uses no
projection. The comparison with ordinary direct image cochains uses p.
Chains in the opposite of complex vector spaces, read oppositely, are
cochains. In particular the coproduct over simplices is the product
of one copy of ℂ for each simplex.
-/

namespace OMA.S_mo_491318

open CategoryTheory Opposite AlgebraicTopology TopologicalSpace
noncomputable section
variable {B E : Type} [TopologicalSpace B] [TopologicalSpace E] {ι : Type}

abbrev Vec := ModuleCat.{0} ℂ
abbrev Complexes := (ChainComplex Vecᵒᵖ ℕ)ᵒᵖ

def sing : TopCat.{0}ᵒᵖ ⥤ Complexes :=
  ((singularChainComplexFunctor Vecᵒᵖ).obj (op (ModuleCat.of ℂ ℂ))).op

def cohom (n : ℕ) : Complexes ⥤ Vec :=
  (HomologicalComplex.homologyFunctor Vecᵒᵖ (ComplexShape.down ℕ) n).leftOp

def meet {X : Type} (V : ι → Set X) (s : Set ι) := {x | ∀ i ∈ s, x ∈ V i}
def indices (U : ι → Opens B) (W : Opens B) := {i | W ≤ U i}

def inclusion {X : Type} [TopologicalSpace X] {S T : Set X} (h : S ⊆ T) :
    TopCat.of S ⟶ TopCat.of T :=
  TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩

def lookup (U : ι → Opens B) (V : ι → Set E) : Opens B ⥤ TopCat where
  obj W := TopCat.of (meet V (indices U W))
  map {W W'} f := inclusion (S := meet V (indices U W)) (T := meet V (indices U W'))
    (fun _ hx i hi => hx i (f.le.trans hi))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The answer only needs the two indexed lists of subsets. -/
def table (U : ι → Opens B) (V : ι → Set E) : (Opens B)ᵒᵖ ⥤ Complexes :=
  (lookup U V).op ⋙ sing

def preimages (p : C(E, B)) : Opens B ⥤ TopCat where
  obj W := TopCat.of (p ⁻¹' (W : Set B))
  map {W W'} f := inclusion (S := p ⁻¹' (W : Set B)) (T := p ⁻¹' (W' : Set B))
    (Set.preimage_mono f.le)
  map_id _ := rfl
  map_comp _ _ := rfl

def direct (p : C(E, B)) : (Opens B)ᵒᵖ ⥤ Complexes :=
  (preimages p).op ⋙ sing

def restrictTo (p : C(E, B)) (U : ι → Opens B) (V : ι → Set E)
    (hV : ∀ i y, y ∈ V i ↔ p y ∈ U i) : preimages p ⟶ lookup U V where
  app W := inclusion (S := p ⁻¹' (W : Set B)) (T := meet V (indices U W))
    (fun y h i hi => (hV i y).2 (hi h))
  naturality _ _ _ := rfl

def compare (p : C(E, B)) (U : ι → Opens B) (V : ι → Set E)
    (hV : ∀ i y, y ∈ V i ↔ p y ∈ U i) : table U V ⟶ direct p :=
  Functor.whiskerRight (NatTrans.op (restrictTo p U V hV)) sing

def Contracts (S : Set B) : Prop :=
  ∀ b : S, Nonempty (ContinuousMap.Homotopy (ContinuousMap.id S) (ContinuousMap.const S b))

def Good (U : ι → Opens B) : Prop :=
  (∀ b : B, ∃ i, b ∈ U i) ∧
  (∀ s : Set ι, s.Nonempty → Contracts (meet (fun i => (U i : Set B)) s)) ∧
  Opens.IsBasis {W : Opens B | (W : Set B).Nonempty ∧ (∃ i, W ≤ U i) ∧ Contracts (W : Set B)}

/-- A local trivialization allows the base coordinate to be replaced
while leaving the fibre coordinate alone. Only these two laws are needed. -/
def Transport (p : C(E, B)) (U : Opens B) : Prop :=
  ∃ L : ContinuousMap (↥(U : Set B) × ↥(p ⁻¹' (U : Set B))) E,
    (∀ (x : (U : Set B)) (y : (p ⁻¹' (U : Set B))), p (L (x,y)) = x.val) ∧
    (∀ y : (p ⁻¹' (U : Set B)), L ((⟨p y.val, y.property⟩ : (U : Set B)), y) = y.val)

theorem main :
    ∀ (B E : Type) [TopologicalSpace B] [TopologicalSpace E]
      (ι : Type) [Finite ι] (p : C(E, B)) (U : ι → Opens B) (V : ι → Set E)
      (hV : ∀ i y, y ∈ V i ↔ p y ∈ U i),
      Good U → (∀ i, Transport p (U i)) →
      ∀ (b : B) (n : ℕ),
        IsIso ((TopCat.Presheaf.stalkFunctor Vec (X := TopCat.of B) b).map
          (Functor.whiskerRight (compare p U V hV) (cohom n))) := by
  sorry

end
end OMA.S_mo_491318
