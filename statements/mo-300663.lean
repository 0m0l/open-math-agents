import Mathlib

/-!
# Unary compatibility for the little cubes operad

Source: https://mathoverflow.net/questions/300663

We formalize the expectation in item 2 for the space defined by strict equalities
in the question. For every dimension `k` and every topological little `k`-cubes algebra
`A`, the space of continuous assignments `g` from rectilinearly embedded closed cubes
in Euclidean space to `A` is homotopy equivalent to `A` if the compatibility equations
are imposed for all unary inclusions and only those. In the equation in the post,
the target of the operation is read as `g(c)` for the containing cube `c`.

A rectilinear embedding is given by an offset and a positive length in each
coordinate. Operations are finite families of embeddings into the unit cube
with pairwise disjoint images, including the empty family. We use finite indexing
types so that substitution is indexed by a dependent sum. The space of assignments
has the subspace topology from the compact-open topology on continuous maps.
-/

namespace OMA.S_mo_300663

noncomputable section

open Set

abbrev UnitCube (k : ℕ) := Fin k → Set.Icc (0 : ℝ) 1

def Cube (k : ℕ) :=
  {p : (Fin k → ℝ) × (Fin k → ℝ) // ∀ i, 0 < p.2 i}

instance (k : ℕ) : TopologicalSpace (Cube k) :=
  inferInstanceAs (TopologicalSpace {p : (Fin k → ℝ) × (Fin k → ℝ) // ∀ i, 0 < p.2 i})

def Cube.offset {k : ℕ} (c : Cube k) := c.1.1

def Cube.length {k : ℕ} (c : Cube k) := c.1.2

def Cube.comp {k : ℕ} (c d : Cube k) : Cube k :=
  ⟨(fun i => c.offset i + c.length i * d.offset i,
    fun i => c.length i * d.length i), fun i => mul_pos (c.2 i) (d.2 i)⟩

def LittleCube (k : ℕ) :=
  {c : Cube k // ∀ i, 0 ≤ c.offset i ∧ c.offset i + c.length i ≤ 1}

instance (k : ℕ) : TopologicalSpace (LittleCube k) :=
  inferInstanceAs (TopologicalSpace {c : Cube k // ∀ i, 0 ≤ c.offset i ∧ c.offset i + c.length i ≤ 1})

def LittleCube.point {k : ℕ} (c : LittleCube k) (x : UnitCube k) : UnitCube k :=
  fun i => ⟨c.1.offset i + c.1.length i * (x i : ℝ), by
    refine ⟨add_nonneg (c.2 i).1 (mul_nonneg (c.1.2 i).le (x i).2.1), ?_⟩
    calc
      _ ≤ c.1.offset i + c.1.length i * 1 :=
        add_le_add_right (mul_le_mul_of_nonneg_left (x i).2.2 (c.1.2 i).le) _
      _ ≤ 1 := by simpa using (c.2 i).2⟩

def LittleCube.ident (k : ℕ) : LittleCube k :=
  ⟨⟨(fun _ => 0, fun _ => 1), fun _ => zero_lt_one⟩, fun _ => by
    simp [Cube.offset, Cube.length]⟩

def LittleCube.comp {k : ℕ} (c d : LittleCube k) : LittleCube k :=
  ⟨c.1.comp d.1, fun i => by
    change 0 ≤ c.1.offset i + c.1.length i * d.1.offset i ∧
      c.1.offset i + c.1.length i * d.1.offset i + c.1.length i * d.1.length i ≤ 1
    refine ⟨add_nonneg (c.2 i).1 (mul_nonneg (c.1.2 i).le (d.2 i).1), ?_⟩
    calc
      _ = c.1.offset i + c.1.length i * (d.1.offset i + d.1.length i) := by ring
      _ ≤ c.1.offset i + c.1.length i * 1 :=
        add_le_add_right (mul_le_mul_of_nonneg_left (d.2 i).2 (c.1.2 i).le) _
      _ ≤ 1 := by simpa using (c.2 i).2⟩

def Operation (k : ℕ) (ι : Type) :=
  {f : ι → LittleCube k // Pairwise fun i j => Disjoint (range (f i).point) (range (f j).point)}

instance (k : ℕ) (ι : Type) : TopologicalSpace (Operation k ι) :=
  inferInstanceAs (TopologicalSpace
    {f : ι → LittleCube k // Pairwise fun i j => Disjoint (range (f i).point) (range (f j).point)})

def Operation.unary {k : ℕ} (c : LittleCube k) : Operation k Unit :=
  ⟨fun _ => c, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩

def Operation.reindex {k : ℕ} {ι κ : Type} (f : Operation k ι) (e : κ ≃ ι) :
    Operation k κ :=
  ⟨fun j => f.1 (e j), fun _ _ h => f.2 (e.injective.ne h)⟩

/-- A continuous algebra over the little cubes operad, with its unit,
reindexing and substitution laws. The substitution law is written using the
composite family `h`, characterized by its pointwise affine formulas. -/
structure Algebra (k : ℕ) (X : Type) [TopologicalSpace X] where
  act {ι : Type} [Finite ι] : Operation k ι → (ι → X) → X
  continuous_act {ι : Type} [Finite ι] :
    Continuous (fun p : Operation k ι × (ι → X) => act p.1 p.2)
  unit (x : X) : act (Operation.unary (LittleCube.ident k)) (fun _ => x) = x
  reindex {ι κ : Type} [Finite ι] [Finite κ] (f : Operation k ι) (e : κ ≃ ι) (x : ι → X) :
    act (f.reindex e) (x ∘ e) = act f x
  comp {ι : Type} {κ : ι → Type} [Finite ι] [∀ i, Finite (κ i)]
      (f : Operation k ι) (g : ∀ i, Operation k (κ i))
      (h : Operation k (Sigma κ)) (x : (Sigma κ) → X)
      (hh : ∀ p, h.1 p = (f.1 p.1).comp ((g p.1).1 p.2)) :
    act h x = act f (fun i => act (g i) (fun j => x ⟨i, j⟩))

/-- Every unary inclusion into `c` is specified by its rectilinear factor in the unit cube. -/
def Compatible {k : ℕ} {X : Type} [TopologicalSpace X] (A : Algebra k X) :=
  {g : C(Cube k, X) // ∀ (c : Cube k) (d : LittleCube k),
    A.act (Operation.unary d) (fun _ => g (c.comp d.1)) = g c}

instance {k : ℕ} {X : Type} [TopologicalSpace X] (A : Algebra k X) :
    TopologicalSpace (Compatible A) :=
  inferInstanceAs (TopologicalSpace {g : C(Cube k, X) // ∀ (c : Cube k) (d : LittleCube k),
    A.act (Operation.unary d) (fun _ => g (c.comp d.1)) = g c})

theorem main : ∀ (k : ℕ) (X : Type) [TopologicalSpace X] (A : Algebra k X),
    Nonempty (ContinuousMap.HomotopyEquiv (Compatible A) X) := by
  sorry

end
end OMA.S_mo_300663
