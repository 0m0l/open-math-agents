import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Hom.Basic

/-!
# Contiguity for Simplicial Maps Between Simplicial Sets

Formalization of MathOverflow 323719:
Given abstract simplicial complexes K and L, two simplicial maps φ, ψ : K → L are
contiguous if φ(σ) ∪ ψ(σ) is a simplex of L for every simplex σ of K.

This file formalizes the exact extension of contiguity to simplicial sets via
elementary simplicial homotopy H : X × Δ¹ → Y, and proves:
1. Exact Bridge Theorem (unordered realization): for every pair of abstract simplicial
   complexes K, L and simplicial maps φ, ψ : K → L, φ and ψ are contiguous if and only
   if their induced maps on the symmetric simplicial sets symSSet(K) → symSSet(L) are
   linked by an elementary simplicial homotopy H : symSSet(K) × Δ¹ → symSSet(L).
2. Ordered Bridge Theorem and strictness: for abstract simplicial complexes on linearly
   ordered vertex sets and monotone simplicial maps φ, ψ with φ(v) ≤ ψ(v) for all v,
   contiguity implies elementary simplicial homotopy between ordSSetMap(φ) and
   ordSSetMap(ψ), whereas the converse fails in general (explicit prism triangulation
   counterexample on Δ¹ × Δ¹).
3. Structural properties on general simplicial sets: elementary simplicial homotopy is
   always reflexive, but is neither symmetric (counterexample: Δ⁰ → Δ¹) nor transitive
   (counterexample: Δ⁰ → Λ²₁).
4. Symmetry vs. transitivity on complexes and Kan complexes:
   - On symSSet(L), elementary simplicial homotopy is symmetric (matching contiguity)
     but not transitive in general (explicit 2-edge path complex counterexample).
   - On any Kan complex (satisfying 2-horn filling for Λ²₀ and Λ²₁), elementary
     simplicial homotopy on 0-simplices (Δ⁰ → Y) is an equivalence relation.
-/

namespace OMA.S_mo_323719

/-- An abstract simplicial complex on a vertex type V: a downward-closed family of
    nonempty finite subsets of V. -/
structure SimplicialComplex (V : Type*) where
  simplices : Finset V → Prop
  nonempty_of_mem : ∀ {σ}, simplices σ → σ.Nonempty
  down_closed : ∀ {σ τ}, simplices σ → τ ⊆ σ → τ.Nonempty → simplices τ

/-- A simplicial map between abstract simplicial complexes K and L. -/
structure SimplicialMap {V W : Type*} [DecidableEq W]
    (K : SimplicialComplex V) (L : SimplicialComplex W) where
  toFun : V → W
  map_simplex : ∀ {σ}, K.simplices σ → L.simplices (σ.image toFun)

/-- Two simplicial maps φ, ψ : K → L are contiguous if φ(σ) ∪ ψ(σ) is a simplex of L
    for every simplex σ of K. -/
def AreContiguous {V W : Type*} [DecidableEq W]
    {K : SimplicialComplex V} {L : SimplicialComplex W}
    (φ ψ : SimplicialMap K L) : Prop :=
  ∀ σ, K.simplices σ → L.simplices (σ.image φ.toFun ∪ σ.image ψ.toFun)

/-- A simplicial set X : Δᵒᵖ → Type, given by sets of n-simplices and contravariant
    reindexing along all order-preserving maps Fin (m + 1) →o Fin (n + 1). -/
structure SSet where
  obj : ℕ → Type
  map : ∀ {m n : ℕ}, (Fin (m + 1) →o Fin (n + 1)) → obj n → obj m
  map_id : ∀ {n : ℕ} (x : obj n), map OrderHom.id x = x
  map_comp : ∀ {k m n : ℕ} (f : Fin (k + 1) →o Fin (m + 1))
    (g : Fin (m + 1) →o Fin (n + 1)) (x : obj n),
    map (g.comp f) x = map f (map g x)

/-- A morphism (natural transformation) between simplicial sets X and Y. -/
structure SSetHom (X Y : SSet) where
  app : ∀ n : ℕ, X.obj n → Y.obj n
  naturality : ∀ {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) (x : X.obj n),
    app m (X.map θ x) = Y.map θ (app n x)

/-- The standard k-simplex Δ^k as a simplicial set: its n-simplices are order-preserving
    maps Fin (n + 1) →o Fin (k + 1). -/
def deltaSimplex (k : ℕ) : SSet where
  obj n := Fin (n + 1) →o Fin (k + 1)
  map θ α := α.comp θ
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The Cartesian product X × Y of two simplicial sets. -/
def ssetProd (X Y : SSet) : SSet where
  obj n := X.obj n × Y.obj n
  map θ p := (X.map θ p.1, Y.map θ p.2)
  map_id p := Prod.ext (X.map_id p.1) (Y.map_id p.2)
  map_comp f g p := Prod.ext (X.map_comp f g p.1) (Y.map_comp f g p.2)

/-- Constant map into Fin 2 with value 0 (representing vertex 0 of Δ¹). -/
def constZero (n : ℕ) : Fin (n + 1) →o Fin 2 :=
  ⟨fun _ => ⟨0, by decide⟩, fun _ _ _ => le_rfl⟩

/-- Constant map into Fin 2 with value 1 (representing vertex 1 of Δ¹). -/
def constOne (n : ℕ) : Fin (n + 1) →o Fin 2 :=
  ⟨fun _ => ⟨1, by decide⟩, fun _ _ _ => le_rfl⟩

/-- Elementary simplicial homotopy from f to g (the simplicial-set generalization of
    contiguity): a simplicial map H : X × Δ¹ → Y restricting to f at 0 and g at 1. -/
def ElemSimplicialHomotopy {X Y : SSet} (f g : SSetHom X Y) : Prop :=
  ∃ H : SSetHom (ssetProd X (deltaSimplex 1)) Y,
    (∀ n (x : X.obj n), H.app n (x, constZero n) = f.app n x) ∧
    (∀ n (x : X.obj n), H.app n (x, constOne n) = g.app n x)

/-- Symmetric (unordered) simplicial set associated to an abstract simplicial complex K:
    an n-simplex is a tuple v : Fin (n + 1) → V whose image is a simplex of K. -/
def symSSet {V : Type} [DecidableEq V] (K : SimplicialComplex V) : SSet where
  obj n := { v : Fin (n + 1) → V // K.simplices (Finset.univ.image v) }
  map θ v :=
    ⟨fun i => v.1 (θ i),
      K.down_closed v.2
        (by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          exact Finset.mem_image.mpr ⟨θ i, Finset.mem_univ _, rfl⟩)
        ⟨v.1 (θ ⟨0, Nat.zero_lt_succ _⟩),
          Finset.mem_image.mpr ⟨⟨0, Nat.zero_lt_succ _⟩, Finset.mem_univ _, rfl⟩⟩⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ _ := Subtype.ext rfl

/-- Simplicial set morphism induced by a simplicial map φ : K → L on symSSet. -/
def symSSetMap {V W : Type} [DecidableEq V] [DecidableEq W]
    {K : SimplicialComplex V} {L : SimplicialComplex W}
    (φ : SimplicialMap K L) : SSetHom (symSSet K) (symSSet L) where
  app _ v :=
    ⟨fun i => φ.toFun (v.1 i),
      by
        have h := φ.map_simplex v.2
        rwa [Finset.image_image] at h⟩
  naturality _ _ := Subtype.ext rfl

/-- Ordered simplicial set (nerve) associated to a simplicial complex K on a linearly
    ordered vertex type V: an n-simplex is a monotone tuple v : Fin (n + 1) →o V whose
    image is a simplex of K. -/
def ordSSet {V : Type} [LinearOrder V] (K : SimplicialComplex V) : SSet where
  obj n := { v : Fin (n + 1) →o V // K.simplices (Finset.univ.image v) }
  map θ v :=
    ⟨v.1.comp θ,
      K.down_closed v.2
        (by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          exact Finset.mem_image.mpr ⟨θ i, Finset.mem_univ _, rfl⟩)
        ⟨v.1 (θ ⟨0, Nat.zero_lt_succ _⟩),
          Finset.mem_image.mpr ⟨⟨0, Nat.zero_lt_succ _⟩, Finset.mem_univ _, rfl⟩⟩⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ _ := Subtype.ext rfl

/-- Simplicial set morphism induced by a monotone simplicial map φ : K → L on ordSSet. -/
def ordSSetMap {V W : Type} [LinearOrder V] [LinearOrder W]
    {K : SimplicialComplex V} {L : SimplicialComplex W}
    (φ : SimplicialMap K L) (hmono : Monotone φ.toFun) :
    SSetHom (ordSSet K) (ordSSet L) where
  app _ v :=
    ⟨⟨fun i => φ.toFun (v.1 i), fun _ _ h => hmono (v.1.monotone h)⟩,
      by
        have h := φ.map_simplex v.2
        rwa [Finset.image_image] at h⟩
  naturality _ _ := Subtype.ext rfl

/-- The 2-horn Λ²₁ as a sub-simplicial set of Δ²: all monotone maps Fin (n + 1) →o Fin 3
    whose image does not contain both 0 and 2. -/
def horn21 : SSet where
  obj n :=
    { α : Fin (n + 1) →o Fin 3 //
      ¬ ((∃ i, α i = ⟨0, by decide⟩) ∧ (∃ j, α j = ⟨2, by decide⟩)) }
  map θ α :=
    ⟨α.1.comp θ, fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ => α.2 ⟨⟨θ i, hi⟩, ⟨θ j, hj⟩⟩⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ _ := Subtype.ext rfl

/-- The face maps d₀, d₁, d₂ : Fin 2 →o Fin 3 of Δ². -/
def face2_0 : Fin 2 →o Fin 3 :=
  ⟨fun i => if i.val = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩, by
    intro a b hab
    change a.val ≤ b.val at hab
    dsimp only
    split_ifs <;> simp only [Fin.le_def] <;> omega⟩

def face2_1 : Fin 2 →o Fin 3 :=
  ⟨fun i => if i.val = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩, by
    intro a b hab
    change a.val ≤ b.val at hab
    dsimp only
    split_ifs <;> simp only [Fin.le_def] <;> omega⟩

def face2_2 : Fin 2 →o Fin 3 :=
  ⟨fun i => if i.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩, by
    intro a b hab
    change a.val ≤ b.val at hab
    dsimp only
    split_ifs <;> simp only [Fin.le_def] <;> omega⟩

/-- The 2-horn filling condition (Kan condition in dimension 2) for Λ²₀ and Λ²₁:
    any pair of compatible 1-simplices forming a Λ²₀-horn or Λ²₁-horn in Y fills
    to a 2-simplex σ ∈ Y₂. -/
def SatisfiesKan2 (Y : SSet) : Prop :=
  (∀ e₁ e₂ : Y.obj 1,
    Y.map (constZero 0) e₁ = Y.map (constZero 0) e₂ →
    ∃ σ : Y.obj 2, Y.map face2_1 σ = e₁ ∧ Y.map face2_2 σ = e₂) ∧
  (∀ e₀ e₂ : Y.obj 1,
    Y.map (constZero 0) e₀ = Y.map (constOne 0) e₂ →
    ∃ σ : Y.obj 2, Y.map face2_0 σ = e₀ ∧ Y.map face2_2 σ = e₂)

/-- Main theorem for MO-323719:
    (1) Exact bridge theorem: contiguity of simplicial maps K → L is equivalent to
        elementary simplicial homotopy between symSSetMap φ and symSSetMap ψ.
    (2) Ordered bridge theorem: for monotone simplicial maps φ ≤ ψ on linearly ordered
        simplicial complexes, contiguity implies elementary simplicial homotopy between
        ordSSetMap φ and ordSSetMap ψ, while the converse fails in general (prism
        triangulation counterexample).
    (3) General simplicial sets: elementary simplicial homotopy is reflexive, but fails
        symmetry (on Δ⁰ → Δ¹) and transitivity (on Δ⁰ → Λ²₁).
    (4) On symSSet(L), elementary simplicial homotopy is symmetric (mirroring contiguity)
        but fails transitivity (there exist K, L and three simplicial maps with consecutive
        elementary homotopies whose outer pair has none).
    (5) On any simplicial set Y satisfying the 2-horn Kan condition, elementary simplicial
        homotopy on maps Δ⁰ → Y is an equivalence relation (reflexive, symmetric, transitive). -/
theorem main :
    (∀ (V W : Type) [DecidableEq V] [DecidableEq W]
      (K : SimplicialComplex V) (L : SimplicialComplex W)
      (φ ψ : SimplicialMap K L),
      AreContiguous φ ψ ↔
        ElemSimplicialHomotopy (symSSetMap φ) (symSSetMap ψ)) ∧
    ((∀ (V W : Type) [LinearOrder V] [LinearOrder W]
        (K : SimplicialComplex V) (L : SimplicialComplex W)
        (φ ψ : SimplicialMap K L) (hφ : Monotone φ.toFun) (hψ : Monotone ψ.toFun),
        (∀ v : V, φ.toFun v ≤ ψ.toFun v) →
        AreContiguous φ ψ →
          ElemSimplicialHomotopy (ordSSetMap φ hφ) (ordSSetMap ψ hψ)) ∧
     (∃ (K : SimplicialComplex (Fin 2)) (L : SimplicialComplex (Fin 4))
        (φ ψ : SimplicialMap K L) (hφ : Monotone φ.toFun) (hψ : Monotone ψ.toFun),
        (∀ v : Fin 2, φ.toFun v ≤ ψ.toFun v) ∧
        ElemSimplicialHomotopy (ordSSetMap φ hφ) (ordSSetMap ψ hψ) ∧
        ¬ AreContiguous φ ψ)) ∧
    ((∀ (X Y : SSet) (f : SSetHom X Y), ElemSimplicialHomotopy f f) ∧
     (∃ f g : SSetHom (deltaSimplex 0) (deltaSimplex 1),
        ElemSimplicialHomotopy f g ∧ ¬ ElemSimplicialHomotopy g f) ∧
     (∃ f g h : SSetHom (deltaSimplex 0) horn21,
        ElemSimplicialHomotopy f g ∧ ElemSimplicialHomotopy g h ∧
        ¬ ElemSimplicialHomotopy f h)) ∧
    ((∀ (V W : Type) [DecidableEq V] [DecidableEq W]
        (K : SimplicialComplex V) (L : SimplicialComplex W)
        (φ ψ : SimplicialMap K L),
        ElemSimplicialHomotopy (symSSetMap φ) (symSSetMap ψ) →
          ElemSimplicialHomotopy (symSSetMap ψ) (symSSetMap φ)) ∧
     (∃ (K : SimplicialComplex (Fin 1)) (L : SimplicialComplex (Fin 3))
        (φ ψ χ : SimplicialMap K L),
        ElemSimplicialHomotopy (symSSetMap φ) (symSSetMap ψ) ∧
        ElemSimplicialHomotopy (symSSetMap ψ) (symSSetMap χ) ∧
        ¬ ElemSimplicialHomotopy (symSSetMap φ) (symSSetMap χ))) ∧
    (∀ (Y : SSet), SatisfiesKan2 Y →
      (∀ f : SSetHom (deltaSimplex 0) Y, ElemSimplicialHomotopy f f) ∧
      (∀ f g : SSetHom (deltaSimplex 0) Y,
        ElemSimplicialHomotopy f g → ElemSimplicialHomotopy g f) ∧
      (∀ f g h : SSetHom (deltaSimplex 0) Y,
        ElemSimplicialHomotopy f g → ElemSimplicialHomotopy g h →
          ElemSimplicialHomotopy f h)) := by
  sorry

end OMA.S_mo_323719
