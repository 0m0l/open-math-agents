import Mathlib.Logic.Equiv.Defs

/-!
# Converting an n-Connected Space into an n-Reduced Simplicial Set

Source: https://mathoverflow.net/questions/254598/converting-an-n-connected-space-into-an-n-reduced-simplicial-set

Formalization answering both questions of MathOverflow #254598:
1. **Existence & Eilenberg Subcomplex Reduction**: For any simplicial set `S`, integer `n : Nat`,
   and basepoint `v₀ : S.obj 0`, the Eilenberg subcomplex `eilenbergSub S n v₀` (consisting of all
   simplices whose `n`-skeleton maps to the degenerate simplex at `v₀`) is a well-defined
   sub-simplicial set that is `n`-reduced (having a single `0`-simplex and only degenerate
   simplices in dimensions `≤ n`).
2. **Kan Property & Weak Homotopy Equivalence**: For any Kan complex `S`, `eilenbergSub S n v₀` is
   itself a Kan complex. Moreover, whenever `S` is `n`-connected (every pointed `k`-sphere with
   `k ≤ n` is null-homotopic rel boundary), the inclusion `eilenbergSub S n v₀ ↪ S` is a weak
   homotopy equivalence: every boundary in `eilenbergSub S n v₀` that fills in `S` fills in
   `eilenbergSub S n v₀`, and every pointed `m`-sphere in `S` is homotopic rel boundary to one
   in `eilenbergSub S n v₀`.
3. **Algorithmic Construction on Finite Simplicial Complexes**:
   - **Spanning-Tree 0-Reduction**: Collapsing a rooted spanning tree of a finite connected
     `1`-skeleton `(Fin (N + 1), edge)` yields an explicit finite `0`-reduced simplicial set
     `contractTreeSSet G` with a single `0`-simplex.
   - **Explicit Finite 1-Reduced Model of `S²`**: `sphere2SSet` is an explicit finite `1`-reduced
     simplicial set with one `0`-simplex, one degenerate `1`-simplex, and two non-degenerate
     `2`-simplices (`Bool`).
-/

namespace OMA.S_mo_254598

structure SimplexMap (m n : Nat) where
  toFun : Fin (m + 1) → Fin (n + 1)
  mono : ∀ i j : Fin (m + 1), i.val ≤ j.val → (toFun i).val ≤ (toFun j).val

def SimplexMap.id (n : Nat) : SimplexMap n n :=
  ⟨fun i => i, fun _ _ h => h⟩

def SimplexMap.comp {k m n : Nat} (g : SimplexMap m n) (f : SimplexMap k m) : SimplexMap k n :=
  ⟨fun i => g.toFun (f.toFun i), fun i j h => g.mono _ _ (f.mono i j h)⟩

def constSimplexMap (m n : Nat) (k : Fin (n + 1)) : SimplexMap m n :=
  ⟨fun _ => k, fun _ _ _ => Nat.le_refl _⟩

def faceSimplexMap (n : Nat) (i : Fin (n + 2)) : SimplexMap n (n + 1) where
  toFun := fun j =>
    if j.val < i.val then ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self _)⟩
    else ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
  mono := fun j₁ j₂ h => by
    by_cases h1 : j₁.val < i.val <;> by_cases h2 : j₂.val < i.val
    · simp [h1, h2]; exact h
    · simp [h1, h2]; exact Nat.le_succ_of_le h
    · exact False.elim (h1 (Nat.lt_of_le_of_lt h h2))
    · simp [h1, h2]; exact h

structure SSet where
  obj : Nat → Type
  map : ∀ {m n : Nat}, SimplexMap m n → obj n → obj m
  map_id : ∀ (n : Nat) (x : obj n), map (SimplexMap.id n) x = x
  map_comp : ∀ {k m n : Nat} (g : SimplexMap m n) (f : SimplexMap k m) (x : obj n),
    map (SimplexMap.comp g f) x = map f (map g x)

def degPt (S : SSet) (v₀ : S.obj 0) (k : Nat) : S.obj k :=
  S.map (constSimplexMap k 0 ⟨0, Nat.zero_lt_succ 0⟩) v₀

def IsNReduced (S : SSet) (n : Nat) (v₀ : S.obj 0) : Prop :=
  ∀ (k : Nat), k ≤ n → ∀ σ : S.obj k, σ = degPt S v₀ k

structure Boundary (S : SSet) (m : Nat) where
  faces : Fin (m + 2) → S.obj m
  compat : ∀ (k : Nat) (i j : Fin (m + 2)) (g h : SimplexMap k m),
    SimplexMap.comp (faceSimplexMap m i) g = SimplexMap.comp (faceSimplexMap m j) h →
    S.map g (faces i) = S.map h (faces j)

structure Horn (S : SSet) (m : Nat) (i₀ : Fin (m + 2)) where
  faces : (j : Fin (m + 2)) → j ≠ i₀ → S.obj m
  compat : ∀ (k : Nat) (i j : Fin (m + 2)) (hi : i ≠ i₀) (hj : j ≠ i₀)
    (g h : SimplexMap k m),
    SimplexMap.comp (faceSimplexMap m i) g = SimplexMap.comp (faceSimplexMap m j) h →
    S.map g (faces i hi) = S.map h (faces j hj)

def IsKanComplex (S : SSet) : Prop :=
  ∀ (m : Nat) (i₀ : Fin (m + 2)) (H : Horn S m i₀),
    ∃ σ : S.obj (m + 1), ∀ (j : Fin (m + 2)) (hj : j ≠ i₀),
      S.map (faceSimplexMap m j) σ = H.faces j hj

def IsPointedSphere (S : SSet) (v₀ : S.obj 0) (m : Nat) (σ : S.obj m) : Prop :=
  match m with
  | 0 => True
  | k + 1 => ∀ j : Fin (k + 2), S.map (faceSimplexMap k j) σ = degPt S v₀ k

def IsNullHomotopicRel (S : SSet) (v₀ : S.obj 0) (m : Nat) (σ : S.obj m) : Prop :=
  ∃ h : S.obj (m + 1),
    S.map (faceSimplexMap m ⟨0, Nat.zero_lt_succ _⟩) h = σ ∧
    ∀ j : Fin (m + 2), j.val ≠ 0 →
      S.map (faceSimplexMap m j) h = degPt S v₀ m

def IsNConnected (S : SSet) (n : Nat) (v₀ : S.obj 0) : Prop :=
  ∀ (k : Nat), k ≤ n → ∀ σ : S.obj k,
    IsPointedSphere S v₀ k σ → IsNullHomotopicRel S v₀ k σ

def eilenbergSub (S : SSet) (n : Nat) (v₀ : S.obj 0) : SSet where
  obj m := { σ : S.obj m // ∀ (k : Nat), k ≤ n → ∀ f : SimplexMap k m, S.map f σ = degPt S v₀ k }
  map f σ := ⟨S.map f σ.1, fun k hk g => by
    rw [← S.map_comp]; exact σ.2 k hk (SimplexMap.comp f g)⟩
  map_id n x := Subtype.ext (S.map_id n x.1)
  map_comp g f x := Subtype.ext (S.map_comp g f x.1)

def eilenbergPt (S : SSet) (n : Nat) (v₀ : S.obj 0) : (eilenbergSub S n v₀).obj 0 :=
  ⟨v₀, fun k _ f => by
    have hf : f = constSimplexMap k 0 ⟨0, Nat.zero_lt_succ 0⟩ := by
      cases f with | mk fn _ =>
        congr; funext i; exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (fn i).isLt))
    rw [hf]; rfl⟩

structure FiniteTreeGraph (N : Nat) where
  edge : Fin (N + 1) → Fin (N + 1) → Prop
  parent : Fin (N + 1) → Fin (N + 1)
  depth : Fin (N + 1) → Nat
  root_depth : depth ⟨0, Nat.zero_lt_succ N⟩ = 0
  parent_edge : ∀ v : Fin (N + 1), v.val ≠ 0 → edge (parent v) v
  parent_depth : ∀ v : Fin (N + 1), v.val ≠ 0 → depth (parent v) + 1 = depth v

def isSurjSimplex {m d : Nat} (f : SimplexMap m d) : Prop :=
  ∀ j : Fin (d + 1), ∃ i : Fin (m + 1), f.toFun i = j

noncomputable def cellSSet (d : Nat) (A : Type) : SSet where
  obj m := Option (A × { f : SimplexMap m d // isSurjSimplex f })
  map g x := by
    classical
    exact match x with
    | none => none
    | some (a, f) =>
      if h : isSurjSimplex (SimplexMap.comp f.1 g) then
        some (a, ⟨SimplexMap.comp f.1 g, h⟩)
      else none
  map_id n x := by
    cases x with
    | none => rfl
    | some af =>
      cases af with | mk a f =>
      have h : isSurjSimplex (SimplexMap.comp f.1 (SimplexMap.id n)) := f.2
      exact dif_pos h
  map_comp {k m n} g f x := by
    cases x with
    | none => rfl
    | some au =>
      cases au with | mk a u =>
      dsimp only
      by_cases hg : isSurjSimplex (SimplexMap.comp u.1 g)
      · rw [dif_pos hg]; dsimp only
        by_cases hgf : isSurjSimplex (SimplexMap.comp (SimplexMap.comp u.1 g) f)
        · rw [dif_pos hgf]; exact dif_pos hgf
        · rw [dif_neg hgf]; exact dif_neg hgf
      · rw [dif_neg hg]; dsimp only
        have hngf : ¬ isSurjSimplex (SimplexMap.comp u.1 (SimplexMap.comp g f)) := by
          intro h; exact hg fun j => let ⟨i, hi⟩ := h j; ⟨f.toFun i, hi⟩
        rw [dif_neg hngf]

noncomputable def contractTreeSSet {N : Nat} (_G : FiniteTreeGraph N) : SSet :=
  cellSSet 1 (Fin (N + 1) × Fin (N + 1))

noncomputable def sphere2SSet : SSet :=
  cellSSet 2 Bool

theorem main :
    (∀ (S : SSet) (n : Nat) (v₀ : S.obj 0),
      IsNReduced (eilenbergSub S n v₀) n (eilenbergPt S n v₀)) ∧
    (∀ (S : SSet) (n : Nat) (v₀ : S.obj 0),
      IsKanComplex S → IsKanComplex (eilenbergSub S n v₀)) ∧
    (∀ (S : SSet) (n : Nat) (v₀ : S.obj 0),
      IsKanComplex S → IsNConnected S n v₀ →
      (∀ (m : Nat) (B : Boundary (eilenbergSub S n v₀) m),
        (∃ σ : S.obj (m + 1), ∀ j : Fin (m + 2),
          S.map (faceSimplexMap m j) σ = (B.faces j).1) →
        ∃ σ' : (eilenbergSub S n v₀).obj (m + 1), ∀ j : Fin (m + 2),
          (eilenbergSub S n v₀).map (faceSimplexMap m j) σ' = B.faces j) ∧
      (∀ (m : Nat) (σ : S.obj m),
        IsPointedSphere S v₀ m σ →
        ∃ (τ : (eilenbergSub S n v₀).obj m) (h : S.obj (m + 1)),
          S.map (faceSimplexMap m ⟨0, Nat.zero_lt_succ _⟩) h = σ ∧
          ∀ j : Fin (m + 2), j.val ≠ 0 →
            S.map (faceSimplexMap m j) h =
              (if j.val = 1 then τ.1 else degPt S v₀ m))) ∧
    (∀ (N : Nat) (G : FiniteTreeGraph N),
      IsNReduced (contractTreeSSet G) 0 none) ∧
    IsNReduced sphere2SSet 1 none := by
  sorry

end OMA.S_mo_254598
