import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.CompactOpen
import Mathlib.Data.NNReal.Basic

open scoped unitInterval NNReal

namespace OMA.S_mo_484045

/-!
# Cell structure on the function space `Hom(X, Y)` (`mo-484045`)

This file formalizes five core structural theorems describing the homotopy type and explicit
cell models of the compact-open function space `C(X, Y)` (for compact `X`, and especially for
spheres `X = S^1` / `S^n`):

1. **Compact-open exponential law and homotopy invariance**: For locally compact `X` (in
   particular compact Hausdorff `X`), `C(X × Z, Y) ≃ₜ C(Z, C(X, Y))`, and the homotopy type of
   `C(X, Y)` is invariant under homotopy equivalences in both `X` and `Y`.
2. **James reduced product `J(K)`**: Constructed as the topological quotient of `Σ n, Fin n → K`
   identifying tuples with the same reduced word (dropping basepoints), `J(K)` is a topological
   monoid satisfying the universal property for continuous pointed maps `K → M` into any
   topological monoid `M`.
3. **James filtration and exact CW cell-count formula**: The canonical filtration
   `J₀(K) ⊆ J₁(K) ⊆ ⋯ ⊆ J(K)` exhausts `J(K)` with `J₀(K) = {1}` and `J₁(K) = range(K ↪ J(K))`.
   For a finite set of positive-dimensional cells `Cells` with dimensions `dim : Cells → ℕ`, the
   word-cells of `J(K)` of dimension `k` are finite in number, satisfy the formal power series
   recurrence of `(1 - ∑ t^(dim c))⁻¹`, and for `K = S^r` (`r ≥ 1`) yield exactly one cell in
   each dimension `m * r` and zero cells elsewhere (modeling `Ω S^(r+1) ≃ J(S^r)`).
4. **Moore loop space `Ω_M Z` as a strict topological monoid**: `MooreLoop Z` is a strict
   topological monoid that is homotopy equivalent to the based loop space `Ω Z = Path Z.pt Z.pt`.
5. **Simplicial mapping complex `SimpMap K L` (Milnor's CW model for general `X`)**: For
   simplicial sets `K, L`, the mapping complex `SimpMap K L` satisfies the exponential
   adjunction `SimpHom (SimpProd A K) L ≃ SimpHom A (SimpMap K L)`, its `0`-cells biject with
   simplicial maps `K → L`, and every `1`-cell is a simplicial homotopy between its two faces.
-/

/-! ### Part 1: Homotopy equivalences and compact-open function spaces -/

/-- A homotopy equivalence between topological spaces `X` and `Y`. -/
structure HomotopyEquiv (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] where
  toFun : C(X, Y)
  invFun : C(Y, X)
  left_inv : ContinuousMap.Homotopic (invFun.comp toFun) (ContinuousMap.id X)
  right_inv : ContinuousMap.Homotopic (toFun.comp invFun) (ContinuousMap.id Y)

/-- A pointed topological space `(X, x₀)`. -/
structure PointedSpace where
  carrier : Type
  instTop : TopologicalSpace carrier
  pt : carrier

instance (X : PointedSpace) : TopologicalSpace X.carrier := X.instTop

/-- A continuous basepoint-preserving map between pointed spaces. -/
structure PointedMap (X Y : PointedSpace) where
  toFun : C(X.carrier, Y.carrier)
  map_pt : toFun X.pt = Y.pt

/-! ### Part 2: The James reduced product `J(K)` -/

/-- The disjoint union `Σ n : ℕ, (Fin n → K)` of all finite Cartesian powers of `K`. -/
abbrev JamesRaw (K : PointedSpace) : Type :=
  Σ n : ℕ, Fin n → K.carrier

/-- Dropping all basepoint coordinates from a finite tuple in `K`. -/
noncomputable def jamesReduce (K : PointedSpace) (p : JamesRaw K) : List K.carrier := by
  classical
  exact (List.ofFn p.2).filter (fun x => decide (x ≠ K.pt))

/-- Setoid on `Σ n, Fin n → K` identifying tuples with the same reduced word. -/
noncomputable def jamesSetoid (K : PointedSpace) : Setoid (JamesRaw K) where
  r a b := jamesReduce K a = jamesReduce K b
  iseqv :=
    { refl := fun _ => rfl
      symm := fun h => h.symm
      trans := fun h₁ h₂ => h₁.trans h₂ }

/-- Concatenation of two raw tuples `Fin n → K` and `Fin m → K` into `Fin (n + m) → K`. -/
def jamesRawAppend {K : PointedSpace} (a b : JamesRaw K) : JamesRaw K :=
  ⟨a.1 + b.1, Fin.append a.2 b.2⟩

/-- The James reduced product `J(K)` as a pointed topological space. -/
noncomputable def JamesSpace (K : PointedSpace) : PointedSpace where
  carrier := Quotient (jamesSetoid K)
  instTop := inferInstance
  pt := Quotient.mk (jamesSetoid K) ⟨0, Fin.elim0⟩

/-- The identity element `1 ∈ J(K)` (the empty word). -/
noncomputable def jamesOne (K : PointedSpace) : (JamesSpace K).carrier :=
  (JamesSpace K).pt

/-- Canonical pointed inclusion `K → J(K)` sending `x` to the length-1 word `[x]`. -/
noncomputable def jamesIncl (K : PointedSpace) : PointedMap K (JamesSpace K) where
  toFun :=
    ⟨fun x => Quotient.mk (jamesSetoid K) ⟨1, fun _ => x⟩,
     continuous_quotient_mk'.comp
       (continuous_sigmaMk (i := 1) |>.comp (continuous_pi fun _ => continuous_id))⟩
  map_pt := Quotient.sound <| by
    change jamesReduce K ⟨1, fun _ => K.pt⟩ = jamesReduce K ⟨0, Fin.elim0⟩
    unfold jamesReduce
    classical
    simp

/-- Word multiplication on the James reduced product `J(K)`. -/
noncomputable def jamesMul (K : PointedSpace) :
    (JamesSpace K).carrier → (JamesSpace K).carrier → (JamesSpace K).carrier :=
  Quotient.lift₂ (fun a b => Quotient.mk (jamesSetoid K) (jamesRawAppend a b))
    fun a₁ b₁ a₂ b₂ ha hb => Quotient.sound <| by
      change jamesReduce K (jamesRawAppend a₁ b₁) = jamesReduce K (jamesRawAppend a₂ b₂)
      unfold jamesReduce jamesRawAppend
      classical
      rw [List.ofFn_fin_append, List.ofFn_fin_append, List.filter_append, List.filter_append]
      exact congrArg₂ (· ++ ·) ha hb

/-! ### Part 3: James filtration and CW cell-counting combinatorics -/

/-- The `m`-th stage `J_m(K) ⊆ J(K)` of the James filtration (words of length `≤ m`). -/
noncomputable def jamesFiltration (K : PointedSpace) (m : ℕ) : Set (JamesSpace K).carrier :=
  {q | ∃ (n : ℕ) (v : Fin n → K.carrier), n ≤ m ∧ q = Quotient.mk (jamesSetoid K) ⟨n, v⟩}

/-- The dimension of a word of positive-dimensional cells `w : List Cells`. -/
def wordDim {Cells : Type} (dim : Cells → ℕ) (w : List Cells) : ℕ :=
  (w.map dim).sum

/-- The set of James word-cells of total dimension `k`. -/
def jamesCellsOfDim {Cells : Type} (dim : Cells → ℕ) (k : ℕ) : Set (List Cells) :=
  {w : List Cells | wordDim dim w = k}

/-! ### Part 4: Moore loop space `Ω_M Z` -/

/-- A Moore loop in `Z`: a length `ℓ : ℝ≥0` together with a continuous map `γ : ℝ≥0 → Z`
starting at `Z.pt` and constant equal to `Z.pt` for all `t ≥ ℓ`. -/
structure MooreLoop (Z : PointedSpace) where
  len : ℝ≥0
  path : C(ℝ≥0, Z.carrier)
  source : path 0 = Z.pt
  stop : ∀ t : ℝ≥0, len ≤ t → path t = Z.pt

/-- Underlying pair `(len, path)` embedding `MooreLoop Z` into `ℝ≥0 × C(ℝ≥0, Z)`. -/
def mooreToPair {Z : PointedSpace} (m : MooreLoop Z) : ℝ≥0 × C(ℝ≥0, Z.carrier) :=
  (m.len, m.path)

instance (Z : PointedSpace) : TopologicalSpace (MooreLoop Z) :=
  TopologicalSpace.induced mooreToPair inferInstance

/-- The strict identity Moore loop `(0, const z₀)`. -/
def mooreOne (Z : PointedSpace) : MooreLoop Z where
  len := 0
  path := ContinuousMap.const ℝ≥0 Z.pt
  source := rfl
  stop := fun _ _ => rfl

/-- Strict concatenation of two Moore loops. -/
noncomputable def mooreMul {Z : PointedSpace} (m₁ m₂ : MooreLoop Z) : MooreLoop Z where
  len := m₁.len + m₂.len
  path :=
    ⟨fun t => if t ≤ m₁.len then m₁.path t else m₂.path (t - m₁.len),
     Continuous.if_le m₁.path.continuous
       (m₂.path.continuous.comp (continuous_id.sub continuous_const))
       continuous_id continuous_const fun t ht => by
         rw [ht, m₁.stop m₁.len le_rfl, tsub_self, m₂.source]⟩
  source := by
    change (if (0 : ℝ≥0) ≤ m₁.len then m₁.path 0 else m₂.path (0 - m₁.len)) = Z.pt
    rw [if_pos zero_le, m₁.source]
  stop := fun t ht => by
    change (if t ≤ m₁.len then m₁.path t else m₂.path (t - m₁.len)) = Z.pt
    split_ifs with h
    · exact m₁.stop t (le_antisymm h (le_trans le_self_add ht) ▸ le_rfl)
    · exact m₂.stop (t - m₁.len) (le_tsub_of_add_le_left ht)

/-! ### Part 5: Simplicial mapping complex `SimpMap K L` (Milnor's CW model) -/

/-- A simplicial set: a contravariant functor from the simplex category `Δ` (objects `Fin (n+1)`,
morphisms order-preserving maps) to `Type`. -/
structure SimpSet where
  obj : ℕ → Type
  map : ∀ {m n : ℕ}, (Fin (m + 1) →o Fin (n + 1)) → obj n → obj m
  map_id : ∀ {n : ℕ} (x : obj n), map OrderHom.id x = x
  map_comp : ∀ {k m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (g : Fin (k + 1) →o Fin (m + 1))
    (x : obj n), map (f.comp g) x = map g (map f x)

/-- A morphism of simplicial sets. -/
structure SimpHom (K L : SimpSet) where
  app : ∀ (n : ℕ), K.obj n → L.obj n
  natural : ∀ {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (x : K.obj n),
    app m (K.map f x) = L.map f (app n x)

/-- The standard `k`-simplex `Δ^k` as a simplicial set. -/
def stdSimplex (k : ℕ) : SimpSet where
  obj n := Fin (n + 1) →o Fin (k + 1)
  map := fun f u => u.comp f
  map_id := fun _ => rfl
  map_comp := fun _ _ _ => rfl

/-- The Cartesian product `K × L` of two simplicial sets. -/
def simpProd (K L : SimpSet) : SimpSet where
  obj n := K.obj n × L.obj n
  map := fun f p => (K.map f p.1, L.map f p.2)
  map_id := fun _ => Prod.ext (K.map_id _) (L.map_id _)
  map_comp := fun f g _ => Prod.ext (K.map_comp f g _) (L.map_comp f g _)

/-- The simplicial mapping complex `Map(K, L)` whose `n`-simplices are simplicial maps
`Δ^n × K → L`. -/
def simpMap (K L : SimpSet) : SimpSet where
  obj n := SimpHom (simpProd (stdSimplex n) K) L
  map := fun f Φ =>
    { app := fun r p => Φ.app r (f.comp p.1, p.2)
      natural := fun g p => Φ.natural g (f.comp p.1, p.2) }
  map_id := fun Φ => by
    cases Φ
    rfl
  map_comp := fun _ _ Φ => by
    cases Φ
    rfl

/-- Evaluation of a `k`-simplex of `Map(K, L)` at an `n`-simplex of `Δ^k × K`. -/
def simpMapEval {K L : SimpSet} {k : ℕ} (h : (simpMap K L).obj k) (n : ℕ)
    (u : Fin (n + 1) →o Fin (k + 1)) (x : K.obj n) : L.obj n :=
  h.app n (u, x)

/-- Face map `d₀ : Fin 1 →o Fin 2` sending `0 ↦ 1` (target vertex of a 1-simplex). -/
def faceZero : Fin 1 →o Fin 2 where
  toFun _ := 1
  monotone' _ _ _ := le_rfl

/-- Face map `d₁ : Fin 1 →o Fin 2` sending `0 ↦ 0` (source vertex of a 1-simplex). -/
def faceOne : Fin 1 →o Fin 2 where
  toFun _ := 0
  monotone' _ _ _ := le_rfl

/-- Main theorem: Five structural results on the homotopy type and cell models of `Hom(X, Y)`. -/
theorem main :
    -- (1) Compact-open exponential homeomorphism and homotopy invariance in both variables
    (∀ (X Y Z : Type) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
        [LocallyCompactSpace X] [LocallyCompactSpace Z],
      Nonempty (C(X × Z, Y) ≃ₜ C(Z, C(X, Y)))) ∧
    (∀ (X Y₁ Y₂ : Type) [TopologicalSpace X] [TopologicalSpace Y₁] [TopologicalSpace Y₂],
      Nonempty (HomotopyEquiv Y₁ Y₂) → Nonempty (HomotopyEquiv C(X, Y₁) C(X, Y₂))) ∧
    (∀ (X₁ X₂ Y : Type) [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Y],
      Nonempty (HomotopyEquiv X₁ X₂) → Nonempty (HomotopyEquiv C(X₁, Y) C(X₂, Y))) ∧
    -- (2) James reduced product J(K): strict monoid laws and universal property
    (∀ K : PointedSpace,
      (∀ a b c : (JamesSpace K).carrier,
        jamesMul K (jamesMul K a b) c = jamesMul K a (jamesMul K b c)) ∧
      (∀ a : (JamesSpace K).carrier, jamesMul K (jamesOne K) a = a) ∧
      (∀ a : (JamesSpace K).carrier, jamesMul K a (jamesOne K) = a) ∧
      (∀ (M : Type) [TopologicalSpace M] [Monoid M] [ContinuousMul M]
          (f : C(K.carrier, M)), f K.pt = 1 →
        ∃! F : C((JamesSpace K).carrier, M),
          (∀ x : K.carrier, F ((jamesIncl K).toFun x) = f x) ∧
          F (jamesOne K) = 1 ∧
          (∀ a b : (JamesSpace K).carrier, F (jamesMul K a b) = F a * F b))) ∧
    -- (3) James filtration and exact CW cell-counting recurrence + sphere corollary
    (∀ K : PointedSpace,
      (∀ m n : ℕ, m ≤ n → jamesFiltration K m ⊆ jamesFiltration K n) ∧
      (⋃ m : ℕ, jamesFiltration K m) = Set.univ ∧
      jamesFiltration K 0 = {jamesOne K} ∧
      jamesFiltration K 1 = Set.range (jamesIncl K).toFun) ∧
    (∀ (Cells : Type) [Fintype Cells] (dim : Cells → ℕ),
      (∀ c : Cells, 1 ≤ dim c) →
      ∃ count : ℕ → ℕ,
        (∀ k : ℕ, Nonempty ((jamesCellsOfDim dim k) ≃ Fin (count k))) ∧
        count 0 = 1 ∧
        (∀ k : ℕ, 1 ≤ k →
          count k = ∑ c : Cells, if dim c ≤ k then count (k - dim c) else 0)) ∧
    (∀ r : ℕ, 1 ≤ r →
      ∀ k : ℕ, Nonempty ((jamesCellsOfDim (fun _ : Unit => r) k) ≃ Fin (if r ∣ k then 1 else 0))) ∧
    -- (4) Moore loop space Ω_M Z: strict topological monoid and homotopy equivalence to Ω Z
    (∀ Z : PointedSpace,
      (∀ a b c : MooreLoop Z, mooreMul (mooreMul a b) c = mooreMul a (mooreMul b c)) ∧
      (∀ a : MooreLoop Z, mooreMul (mooreOne Z) a = a) ∧
      (∀ a : MooreLoop Z, mooreMul a (mooreOne Z) = a) ∧
      Continuous (fun p : MooreLoop Z × MooreLoop Z => mooreMul p.1 p.2) ∧
      Nonempty (HomotopyEquiv (MooreLoop Z) (Path Z.pt Z.pt))) ∧
    -- (5) Simplicial mapping complex Map(K, L): exponential adjunction, 0-cells, and 1-cells
    (∀ (A K L : SimpSet),
      Nonempty (SimpHom (simpProd A K) L ≃ SimpHom A (simpMap K L))) ∧
    (∀ (K L : SimpSet),
      Nonempty ((simpMap K L).obj 0 ≃ SimpHom K L) ∧
      ∀ (h : (simpMap K L).obj 1),
        (∀ n (x : K.obj n), simpMapEval h n (faceOne.comp (OrderHom.const _ 0)) x =
          simpMapEval ((simpMap K L).map faceOne h) n (OrderHom.const _ 0) x) ∧
        (∀ n (x : K.obj n), simpMapEval h n (faceZero.comp (OrderHom.const _ 0)) x =
          simpMapEval ((simpMap K L).map faceZero h) n (OrderHom.const _ 0) x)) := by
  sorry

end OMA.S_mo_484045
