import Mathlib.Algebra.Category.CoalgCat.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorAlgebra.Basic
import Mathlib.RingTheory.Coalgebra.GroupLike

/-!
# Integral simplicial coalgebras and homotopy equivalence

Source: Manuel Rivera, Felix Wierstra, and Mahmoud Zeinalian,
*The simplicial coalgebra of chains determines homotopy types rationally
and one prime at a time*, the first conjecture in Section 1,
https://doi.org/10.1090/tran/8579 (https://arxiv.org/abs/2006.05362).

The weak equivalences are exactly the maps of Section 2.3, Definition 2(b).
The constructions below use the Alexander–Whitney diagonal of Section 2.1
and the desuspended cobar differential of Section 2.2.
-/

namespace OMA.S_arxiv_2006_05362

open CategoryTheory Opposite
open scoped Simplicial BigOperators TensorProduct

universe u

noncomputable section

abbrev SimplicialCoalgebra := SimplicialObject (CoalgCat.{u} ℤ)

structure ConnectedCoalgebra where
  obj : SimplicialCoalgebra.{u}
  cocomm : ∀ n : ℕ, Coalgebra.IsCocomm ℤ (obj _⦋n⦌)
  connected : Function.Bijective (Coalgebra.counit (R := ℤ) (A := obj _⦋0⦌))

abbrev Chains (C : ConnectedCoalgebra.{u}) (n : ℕ) := C.obj _⦋n⦌

def face (C : ConnectedCoalgebra.{u}) {n : ℕ} (i : Fin (n + 2)) :
    Chains C (n + 1) →ₗ[ℤ] Chains C n :=
  (C.obj.δ i).toCoalgHom.toLinearMap

def degeneracy (C : ConnectedCoalgebra.{u}) {n : ℕ} (i : Fin (n + 1)) :
    Chains C n →ₗ[ℤ] Chains C (n + 1) :=
  (C.obj.σ i).toCoalgHom.toLinearMap

/-- Each degree has the simplices as a basis of group-like elements, and the
face and degeneracy maps extend the corresponding maps of simplices linearly. -/
def IsIntegralChains (X : SSet.{u}) (C : ConnectedCoalgebra.{u}) : Prop :=
  ∃ basis : ∀ n : ℕ, Module.Basis (X _⦋n⦌) ℤ (Chains C n),
    (∀ (n : ℕ) (x : X _⦋n⦌), IsGroupLikeElem ℤ (basis n x)) ∧
    (∀ (n : ℕ) (i : Fin (n + 2)) (x : X _⦋n+1⦌),
      face C i (basis (n + 1) x) = basis n (X.δ i x)) ∧
    (∀ (n : ℕ) (i : Fin (n + 1)) (x : X _⦋n⦌),
      degeneracy C i (basis n x) = basis (n + 1) (X.σ i x))

/-- We quotient out degenerate chains and remove degree zero for the reduced
normalized chains used as cobar generators. -/
def discardedChains (C : ConnectedCoalgebra.{u}) (n : ℕ) : Submodule ℤ (Chains C n) :=
  match n with
  | 0 => ⊤
  | k + 1 => ⨆ i : Fin (k + 1), LinearMap.range (degeneracy C i)

abbrev ReducedChains (C : ConnectedCoalgebra.{u}) (n : ℕ) :=
  Chains C n ⧸ discardedChains C n

abbrev Cobar (C : ConnectedCoalgebra.{u}) :=
  TensorAlgebra ℤ (Π₀ n : ℕ, ReducedChains C n)

/-- Include a degree-`n` chain as a desuspended tensor-algebra generator
of degree `n - 1`, after projecting to reduced normalized chains. -/
def generator (C : ConnectedCoalgebra.{u}) (n : ℕ) : Chains C n →ₗ[ℤ] Cobar C :=
  let project := (discardedChains C n).mkQ.toAddMonoidHom
  let insert := (DFinsupp.lsingle (R := ℤ) (M := ReducedChains C) n).toAddMonoidHom
  let includeInAlgebra := (TensorAlgebra.ι ℤ : (Π₀ k : ℕ, ReducedChains C k) →ₗ[ℤ]
    Cobar C).toAddMonoidHom
  let f := includeInAlgebra.comp (insert.comp project)
  { toFun := f
    map_add' := f.map_add
    map_smul' := fun a x => by
      simpa only [Int.cast_id, RingHom.id_apply] using map_intCast_smul f ℤ ℤ a x }

def frontSimplex (p n : ℕ) (hp : p ≤ n) : ⦋p⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun i => ⟨i.val, by
        change i.val < n + 1
        have hi : i.val < p + 1 := i.isLt
        omega⟩
      monotone' := fun _ _ h => h }

def backSimplex (p n : ℕ) (hp : p ≤ n) : ⦋n - p⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun i => ⟨p + i.val, by
        change p + i.val < n + 1
        have hi : i.val < n - p + 1 := i.isLt
        omega⟩
      monotone' := fun _ _ h => Nat.add_le_add_left h p }

/-- One Alexander–Whitney term after the two factors are desuspended and
multiplied. Degree-zero factors are absent from the reduced coproduct. -/
def splitTerm (C : ConnectedCoalgebra.{u}) (n p : ℕ) (hp : p ≤ n)
    (x : Chains C n) : Cobar C :=
  let front := (C.obj.map (frontSimplex p n hp).op).toCoalgHom.toLinearMap
  let back := (C.obj.map (backSimplex p n hp).op).toCoalgHom.toLinearMap
  LinearMap.mul' ℤ (Cobar C)
    (TensorProduct.map (generator C p ∘ₗ front) (generator C (n - p) ∘ₗ back)
      (Coalgebra.comul (R := ℤ) x))

def generatorDifferential (C : ConnectedCoalgebra.{u}) (n : ℕ)
    (x : Chains C (n + 1)) : Cobar C :=
  -generator C n (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • face C i x) +
    ∑ p ∈ (Finset.Ioo 0 (n + 1)).attach,
      (-1 : ℤ) ^ p.val • splitTerm C (n + 1) p.val
        (Finset.mem_Ioo.mp p.property).2.le x

def wordDegree {C : ConnectedCoalgebra.{u}}
    (word : List (Σ n : ℕ, Chains C n)) : ℕ :=
  (word.map (fun x => x.1 - 1)).sum

def wordValue {C : ConnectedCoalgebra.{u}}
    (word : List (Σ n : ℕ, Chains C n)) : Cobar C :=
  (word.map (fun x => generator C x.1 x.2)).prod

/-- The homogeneous piece of the tensor algebra in the total desuspended
degree, with the empty word of degree zero. -/
def cobarDegree (C : ConnectedCoalgebra.{u}) (n : ℕ) : Submodule ℤ (Cobar C) :=
  Submodule.span ℤ {x | ∃ word : List (Σ k : ℕ, Chains C k),
    wordDegree word = n ∧ wordValue word = x}

/-- The differential on the cobar algebra determined by its values on
generators and the graded Leibniz rule. -/
def IsCobarDifferential (C : ConnectedCoalgebra.{u}) (d : Cobar C →ₗ[ℤ] Cobar C) : Prop :=
  d 1 = 0 ∧
  (∀ x ∈ cobarDegree C 0, d x = 0) ∧
  (∀ (n : ℕ) (x : Cobar C), x ∈ cobarDegree C (n + 1) → d x ∈ cobarDegree C n) ∧
  (∀ x, d (d x) = 0) ∧
  (∀ (n : ℕ) (x : Chains C (n + 1)), d (generator C (n + 1) x) =
    generatorDifferential C n x) ∧
  (∀ (i j : ℕ) (x y : Cobar C), x ∈ cobarDegree C i → y ∈ cobarDegree C j →
    d (x * y) = d x * y + (-1 : ℤ) ^ i • (x * d y))

def cycles (C : ConnectedCoalgebra.{u}) (d : Cobar C →ₗ[ℤ] Cobar C) (n : ℕ) :
    Submodule ℤ (Cobar C) :=
  cobarDegree C n ⊓ LinearMap.ker d

def boundaries (C : ConnectedCoalgebra.{u}) (d : Cobar C →ₗ[ℤ] Cobar C) (n : ℕ) :
    Submodule ℤ (Cobar C) :=
  (cobarDegree C (n + 1)).map d

/-- A map is an omega quasi-isomorphism when its induced cobar algebra map
is bijective on cycles modulo boundaries in every degree. -/
def IsOmegaQuasiIso {C D : ConnectedCoalgebra.{u}} (f : C.obj ⟶ D.obj) : Prop :=
  ∃ (dC : Cobar C →ₗ[ℤ] Cobar C) (dD : Cobar D →ₗ[ℤ] Cobar D)
    (F : Cobar C →ₐ[ℤ] Cobar D),
    IsCobarDifferential C dC ∧ IsCobarDifferential D dD ∧
    (∀ (n : ℕ) (x : Chains C (n + 1)),
      F (generator C (n + 1) x) = generator D (n + 1) ((f.app (op ⦋n+1⦌)) x)) ∧
    (∀ (x : Cobar C), F (dC x) = dD (F x)) ∧
    (∀ (n : ℕ) (x : Cobar C), x ∈ cobarDegree C n → F x ∈ cobarDegree D n) ∧
    ∀ n : ℕ,
      (∀ x ∈ cycles C dC n, F x ∈ boundaries D dD n → x ∈ boundaries C dC n) ∧
      (∀ y ∈ cycles D dD n, ∃ x ∈ cycles C dC n, y - F x ∈ boundaries D dD n)

def omegaStep (C D : ConnectedCoalgebra.{u}) : Prop :=
  ∃ f : C.obj ⟶ D.obj, IsOmegaQuasiIso f

def HomotopyEquivalent (X Y : SSet.{u}) : Prop :=
  ∃ (f : X ⟶ Y) (g : Y ⟶ X),
    Nonempty (SSet.Homotopy (f ≫ g) (𝟙 X)) ∧ Nonempty (SSet.Homotopy (g ≫ f) (𝟙 Y))

theorem main :
    ∀ (X Y : SSet.{u}), [Unique (X _⦋0⦌)] → [Unique (Y _⦋0⦌)] →
      X.KanComplex → Y.KanComplex →
        (HomotopyEquivalent X Y ↔
          ∃ C D : ConnectedCoalgebra.{u},
            IsIntegralChains X C ∧ IsIntegralChains Y D ∧ Relation.EqvGen omegaStep C D) := by
  sorry

end

end OMA.S_arxiv_2006_05362
