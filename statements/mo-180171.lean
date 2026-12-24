import Mathlib.Logic.Basic

/-!
# MathOverflow 180171: Recognizing Simplicial (Quasi)Fibrations

Given two finite simplicial complexes `E` and `B`, we study the decision problem asking
whether there exist a simplicial map `p : E → B` and a finite simplicial complex `F` such that:
- (a) for every simplex `σ ∈ B`, the inverse image `p⁻¹(σ)` has the same `𝔽₂`-homology as `F`;
- (b) for every face inclusion `σ ⊆ τ` in `B`, the inclusion `p⁻¹(σ) ↪ p⁻¹(τ)` induces an
  isomorphism on `𝔽₂`-homology in every degree.

We formalize finite abstract simplicial complexes, simplicial maps, inverse image subcomplexes,
`𝔽₂`-simplicial chain complexes, homology groups, induced maps on homology, and relative
chain complexes from first principles, and state:
1. Complete decidability of the homology quasifibration problem via a computable decision procedure;
2. The long exact sequence characterization of homological equivalences via relative acyclicity;
3. Redundancy of condition (a) over nonempty connected bases and its strict independence over
   disconnected bases;
4. The exact cone reduction `Cone(K) → Δ¹` relating the quasifibration condition to `𝔽₂`-acyclicity
   of `K` (mirroring the contractibility reduction in the homotopy version);
5. Concrete positive and negative witnesses.
-/

namespace OMA.S_mo_180171

/-! ### Part 1: Finite Abstract Simplicial Complexes and Simplicial Maps -/

/-- Strict increasing order on a list of vertices in `Fin n`. -/
def IsStrictlySorted {n : Nat} : List (Fin n) → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => a.val < b.val ∧ IsStrictlySorted (b :: t)

/-- Computable sublist test on lists of vertices. -/
def isSublist {n : Nat} : List (Fin n) → List (Fin n) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a == b then isSublist as bs else isSublist (a :: as) bs

/-- Insert a vertex into a strictly sorted list, deduplicating equal vertices. -/
def insertSorted {n : Nat} (x : Fin n) : List (Fin n) → List (Fin n)
  | [] => [x]
  | y :: ys =>
    if x.val < y.val then x :: y :: ys
    else if x.val == y.val then y :: ys
    else y :: insertSorted x ys

/-- Sort and deduplicate a list of vertices in `Fin n`. -/
def sortDedup {n : Nat} : List (Fin n) → List (Fin n)
  | [] => []
  | x :: xs => insertSorted x (sortDedup xs)

/-- Image of a simplex under a vertex map `f : Fin m → Fin n`. -/
def imageSimplex {m n : Nat} (f : Fin m → Fin n) (s : List (Fin m)) : List (Fin n) :=
  sortDedup (s.map f)

/-- A finite abstract simplicial complex on vertex set `Fin n`, represented by its
downward-closed duplicate-free list of nonempty strictly sorted simplices. -/
structure FinSimpComplex where
  n : Nat
  simplices : List (List (Fin n))
  nodup : simplices.Nodup
  nonempty_sorted : ∀ s ∈ simplices, s ≠ [] ∧ IsStrictlySorted s
  downward_closed : ∀ s ∈ simplices, ∀ t : List (Fin n), t ≠ [] → isSublist t s = true → t ∈ simplices

/-- The list of `d`-simplices (length `d + 1`) of a finite simplicial complex `K`. -/
def simplicesOfDim (K : FinSimpComplex) (d : Nat) : List (List (Fin K.n)) :=
  K.simplices.filter (fun s => s.length == d + 1)

/-- Number of `d`-simplices in `K`. -/
def dimC (K : FinSimpComplex) (d : Nat) : Nat :=
  (simplicesOfDim K d).length

/-- A simplicial map `p : E → B` between finite simplicial complexes. -/
structure SimpMap (E B : FinSimpComplex) where
  toFun : Fin E.n → Fin B.n
  map_simplex : ∀ s ∈ E.simplices, imageSimplex toFun s ∈ B.simplices

/-- The inverse image subcomplex `p⁻¹(σ) ⊆ E` of a simplex `σ ∈ B`. -/
def preimageSubcomplex (E B : FinSimpComplex) (p : SimpMap E B)
    (σ : List (Fin B.n)) : FinSimpComplex where
  n := E.n
  simplices := E.simplices.filter (fun τ => τ.all (fun v => σ.contains (p.toFun v)))
  nodup := E.nodup.filter _
  nonempty_sorted := fun s hs => E.nonempty_sorted s (List.mem_filter.mp hs).1
  downward_closed := fun s hs t ht hsub => by
    have isSublist_all : ∀ {s t : List (Fin E.n)}, isSublist t s = true →
        ∀ (P : Fin E.n → Bool), s.all P = true → t.all P = true := by
      intro s
      induction s with
      | nil =>
        intro t hsub _ _
        cases t with
        | nil => rfl
        | cons _ _ => simp [isSublist] at hsub
      | cons b bs ih =>
        intro t hsub P hall
        simp only [List.all_cons, Bool.and_eq_true] at hall
        cases t with
        | nil => rfl
        | cons a as =>
          simp only [isSublist] at hsub
          cases hab : (a == b)
          · rw [hab] at hsub
            simp only [Bool.false_eq_true, ↓reduceIte] at hsub
            exact ih hsub P hall.2
          · rw [hab] at hsub
            simp only [↓reduceIte] at hsub
            have heq : a = b := eq_of_beq hab
            subst heq
            simp only [List.all_cons, Bool.and_eq_true]
            exact ⟨hall.1, ih hsub P hall.2⟩
    rw [List.mem_filter] at hs ⊢
    exact ⟨E.downward_closed s hs.1 t ht hsub, isSublist_all hsub _ hs.2⟩

/-- A subcomplex inclusion `K₁ ↪ K₂` between complexes on matching vertex sets. -/
structure SubcomplexInclusion (K₁ K₂ : FinSimpComplex) : Type where
  hn : K₁.n = K₂.n
  subset : ∀ s ∈ K₁.simplices, s.map (Fin.cast hn) ∈ K₂.simplices

/-- Canonical inclusion `p⁻¹(σ) ↪ p⁻¹(τ)` whenever `σ` is a face of `τ`. -/
def preimageInclusion (E B : FinSimpComplex) (p : SimpMap E B)
    {σ τ : List (Fin B.n)} (hface : isSublist σ τ = true) :
    SubcomplexInclusion (preimageSubcomplex E B p σ) (preimageSubcomplex E B p τ) where
  hn := rfl
  subset := fun (s : List (Fin E.n)) hs => by
    have hs' : s ∈ E.simplices.filter (fun r => r.all (fun v => σ.contains (p.toFun v))) := hs
    rw [List.mem_filter] at hs'
    have hmap : s.map (Fin.cast rfl) = s := by
      induction s with
      | nil => rfl
      | cons x xs _ => simp
    have hgoal : s.map (Fin.cast rfl) ∈ E.simplices.filter (fun r => r.all (fun v => τ.contains (p.toFun v))) := by
      rw [hmap, List.mem_filter]
      refine ⟨hs'.1, ?_⟩
      have hsub_mem : ∀ {τ σ : List (Fin B.n)}, isSublist σ τ = true →
          ∀ x : Fin B.n, σ.contains x = true → τ.contains x = true := by
        intro τ
        induction τ with
        | nil =>
          intro σ hsub x hx
          cases σ with
          | nil => cases hx
          | cons _ _ => simp [isSublist] at hsub
        | cons b bs ih =>
          intro σ hsub x hx
          cases σ with
          | nil => cases hx
          | cons a as =>
            simp only [isSublist] at hsub
            cases hab : (a == b)
            · rw [hab] at hsub
              simp only [Bool.false_eq_true, ↓reduceIte] at hsub
              simp only [List.contains, List.elem_cons]
              cases (x == b)
              · exact ih hsub x hx
              · simp
            · rw [hab] at hsub
              simp only [↓reduceIte] at hsub
              have heq : a = b := eq_of_beq hab
              subst heq
              simp only [List.contains, List.elem_cons] at hx ⊢
              cases hxa : (x == a)
              · simp only [hxa] at hx ⊢
                exact ih hsub x hx
              · simp
      rw [List.all_eq_true] at hs' ⊢
      intro v hv
      exact hsub_mem hface (p.toFun v) (hs'.2 v hv)
    exact hgoal

/-! ### Part 2: `𝔽₂`-Linear Algebra, Simplicial Chain Complexes, and Homology -/

/-- Vectors in `𝔽₂ᵐ`. -/
abbrev F2Vec (m : Nat) : Type := Fin m → Bool

/-- Zero vector in `𝔽₂ᵐ`. -/
def vecZero (m : Nat) : F2Vec m := fun _ => false

/-- Componentwise addition in `𝔽₂ᵐ`. -/
def vecAdd {m : Nat} (u v : F2Vec m) : F2Vec m := fun i => xor (u i) (v i)

/-- Sum of a finite family of `𝔽₂` scalars via `xor`. -/
def foldXor : ∀ {m : Nat}, (Fin m → Bool) → Bool
  | 0, _ => false
  | _ + 1, f => xor (f ⟨0, Nat.zero_lt_succ _⟩) (foldXor (fun i => f i.succ))

/-- `r × c` matrix over `𝔽₂`. -/
abbrev F2Mat (r c : Nat) : Type := Fin r → Fin c → Bool

/-- Matrix-vector multiplication over `𝔽₂`. -/
def matMulVec {r c : Nat} (M : F2Mat r c) (v : F2Vec c) : F2Vec r :=
  fun i => foldXor (fun j => M i j && v j)

/-- Simplicial boundary matrix `∂_{d+1} : C_{d+1}(K; 𝔽₂) → C_d(K; 𝔽₂)`. -/
def bdryMat (K : FinSimpComplex) (d : Nat) : F2Mat (dimC K d) (dimC K (d + 1)) :=
  fun i j => isSublist ((simplicesOfDim K d).get i) ((simplicesOfDim K (d + 1)).get j)

/-- A `d`-chain `v ∈ C_d(K; 𝔽₂)` is a cycle (`∂_d v = 0`). -/
def IsCycle (K : FinSimpComplex) : (d : Nat) → F2Vec (dimC K d) → Prop
  | 0, _ => True
  | k + 1, v => matMulVec (bdryMat K k) v = vecZero (dimC K k)

/-- A `d`-chain `v ∈ C_d(K; 𝔽₂)` is a boundary (`v ∈ im ∂_{d+1}`). -/
def IsBoundary (K : FinSimpComplex) (d : Nat) (v : F2Vec (dimC K d)) : Prop :=
  ∃ w : F2Vec (dimC K (d + 1)), matMulVec (bdryMat K d) w = v

/-- Subtype of `d`-cycles of `K`. -/
abbrev Cycle (K : FinSimpComplex) (d : Nat) : Type :=
  { v : F2Vec (dimC K d) // IsCycle K d v }

/-- Zero `d`-cycle. -/
def cycleZero (K : FinSimpComplex) (d : Nat) : Cycle K d :=
  ⟨vecZero (dimC K d), by
    cases d with
    | zero => trivial
    | succ k =>
      have foldXor_false : ∀ (m : Nat), foldXor (m := m) (fun _ => false) = false := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => simp [foldXor, ih]
      funext i
      simp only [matMulVec, vecZero, Bool.and_false]
      exact foldXor_false (dimC K (k + 1))⟩

/-- Sum of two `d`-cycles. -/
def cycleAdd (K : FinSimpComplex) (d : Nat) (u v : Cycle K d) : Cycle K d :=
  ⟨vecAdd u.1 v.1, by
    cases d with
    | zero => trivial
    | succ k =>
      have foldXor_xor : ∀ {m : Nat} (f g : Fin m → Bool),
          foldXor (fun i => xor (f i) (g i)) = xor (foldXor f) (foldXor g) := by
        intro m
        induction m with
        | zero => intro _ _; rfl
        | succ m ih =>
          intro f g
          simp only [foldXor, ih]
          cases f ⟨0, Nat.zero_lt_succ _⟩ <;> cases g ⟨0, Nat.zero_lt_succ _⟩ <;>
            cases foldXor (fun i => f i.succ) <;> cases foldXor (fun i => g i.succ) <;> rfl
      change matMulVec (bdryMat K k) (vecAdd u.1 v.1) = vecZero (dimC K k)
      have hlin : matMulVec (bdryMat K k) (vecAdd u.1 v.1) =
          vecAdd (matMulVec (bdryMat K k) u.1) (matMulVec (bdryMat K k) v.1) := by
        funext i
        simp only [matMulVec, vecAdd]
        have h : (fun j => bdryMat K k i j && xor (u.1 j) (v.1 j)) =
            (fun j => xor (bdryMat K k i j && u.1 j) (bdryMat K k i j && v.1 j)) := by
          funext j
          cases bdryMat K k i j <;> cases u.1 j <;> cases v.1 j <;> rfl
        rw [h, foldXor_xor]
      rw [hlin, u.2, v.2]
      funext i; rfl⟩

/-- Homologous relation on `d`-cycles: `u ~ v` iff `u + v` is a `d`-boundary. -/
def Homologous (K : FinSimpComplex) (d : Nat) (u v : Cycle K d) : Prop :=
  IsBoundary K d (vecAdd u.1 v.1)

/-- The `d`-th `𝔽₂`-homology group `H_d(K; 𝔽₂) = Z_d(K) / B_d(K)`. -/
def Homology (K : FinSimpComplex) (d : Nat) : Type :=
  Quot (Homologous K d)

/-- Zero homology class in `H_d(K; 𝔽₂)`. -/
def homZero (K : FinSimpComplex) (d : Nat) : Homology K d :=
  Quot.mk (Homologous K d) (cycleZero K d)

/-- Addition in `H_d(K; 𝔽₂)`. -/
def homAdd (K : FinSimpComplex) (d : Nat) : Homology K d → Homology K d → Homology K d :=
  Quot.lift
    (fun u =>
      Quot.lift
        (fun v => Quot.mk (Homologous K d) (cycleAdd K d u v))
        (by
          intro v₁ v₂ ⟨w, hw⟩
          apply Quot.sound
          refine ⟨w, ?_⟩
          have h : vecAdd (vecAdd u.1 v₁.1) (vecAdd u.1 v₂.1) = vecAdd v₁.1 v₂.1 := by
            funext i
            simp only [vecAdd]
            cases u.1 i <;> cases v₁.1 i <;> cases v₂.1 i <;> rfl
          change matMulVec (bdryMat K d) w = vecAdd (vecAdd u.1 v₁.1) (vecAdd u.1 v₂.1)
          rw [h, hw]))
    (by
      intro u₁ u₂ ⟨w, hw⟩
      funext y
      refine @Quot.ind _ _ (fun q =>
        Quot.lift (fun v => Quot.mk (Homologous K d) (cycleAdd K d u₁ v)) _ q =
        Quot.lift (fun v => Quot.mk (Homologous K d) (cycleAdd K d u₂ v)) _ q) (fun v => ?_) y
      apply Quot.sound
      refine ⟨w, ?_⟩
      have h : vecAdd (vecAdd u₁.1 v.1) (vecAdd u₂.1 v.1) = vecAdd u₁.1 u₂.1 := by
        funext i
        simp only [vecAdd]
        cases u₁.1 i <;> cases u₂.1 i <;> cases v.1 i <;> rfl
      change matMulVec (bdryMat K d) w = vecAdd (vecAdd u₁.1 v.1) (vecAdd u₂.1 v.1)
      rw [h, hw])

/-- An `𝔽₂`-linear isomorphism `H_d(K₁; 𝔽₂) ≃ H_d(K₂; 𝔽₂)`. -/
structure F2HomologyEquiv (K₁ K₂ : FinSimpComplex) (d : Nat) where
  toFun : Homology K₁ d → Homology K₂ d
  invFun : Homology K₂ d → Homology K₁ d
  map_zero : toFun (homZero K₁ d) = homZero K₂ d
  map_add : ∀ x y, toFun (homAdd K₁ d x y) = homAdd K₂ d (toFun x) (toFun y)
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

/-- Chain map `ι_# : C_d(K₁; 𝔽₂) → C_d(K₂; 𝔽₂)` induced by a subcomplex inclusion `ι : K₁ ↪ K₂`. -/
def inclChainMap {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) (d : Nat)
    (v : F2Vec (dimC K₁ d)) : F2Vec (dimC K₂ d) :=
  fun j => foldXor (fun i =>
    if ((simplicesOfDim K₁ d).get i).map (Fin.cast ι.hn) == (simplicesOfDim K₂ d).get j
    then v i else false)

/-- Condition that `ι : K₁ ↪ K₂` induces a bijection on `H_d(-; 𝔽₂)`, expressed directly
on cycles and boundaries (injectivity and surjectivity of `ι_* : H_d(K₁) → H_d(K₂)`). -/
def InclInducesHomologyIso {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) (d : Nat) : Prop :=
  (∀ z : Cycle K₁ d, IsCycle K₂ d (inclChainMap ι d z.1)) ∧
  (∀ z : Cycle K₁ d, IsBoundary K₂ d (inclChainMap ι d z.1) → IsBoundary K₁ d z.1) ∧
  (∀ z₂ : Cycle K₂ d, ∃ z₁ : Cycle K₁ d, IsBoundary K₂ d (vecAdd z₂.1 (inclChainMap ι d z₁.1)))

/-- Relative `d`-simplices of the pair `(K₂, K₁)`. -/
def relSimplicesOfDim {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) (d : Nat) :
    List (List (Fin K₂.n)) :=
  (simplicesOfDim K₂ d).filter (fun s => !(K₁.simplices.any (fun t => t.map (Fin.cast ι.hn) == s)))

/-- Number of relative `d`-simplices in `(K₂, K₁)`. -/
def relDimC {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) (d : Nat) : Nat :=
  (relSimplicesOfDim ι d).length

/-- Relative boundary matrix `∂̄_{d+1} : C_{d+1}(K₂, K₁; 𝔽₂) → C_d(K₂, K₁; 𝔽₂)`. -/
def relBdryMat {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) (d : Nat) :
    F2Mat (relDimC ι d) (relDimC ι (d + 1)) :=
  fun i j => isSublist ((relSimplicesOfDim ι d).get i) ((relSimplicesOfDim ι (d + 1)).get j)

/-- Relative `d`-cycle condition `∂̄_d v = 0`. -/
def IsRelCycle {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) :
    (d : Nat) → F2Vec (relDimC ι d) → Prop
  | 0, _ => True
  | k + 1, v => matMulVec (relBdryMat ι k) v = vecZero (relDimC ι k)

/-- Relative `d`-boundary condition `v ∈ im ∂̄_{d+1}`. -/
def IsRelBoundary {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) (d : Nat)
    (v : F2Vec (relDimC ι d)) : Prop :=
  ∃ w : F2Vec (relDimC ι (d + 1)), matMulVec (relBdryMat ι d) w = v

/-- Relative acyclicity in degree `d`: `H_d(K₂, K₁; 𝔽₂) = 0`. -/
def RelAcyclic {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) (d : Nat) : Prop :=
  ∀ z : F2Vec (relDimC ι d), IsRelCycle ι d z → IsRelBoundary ι d z

/-! ### Part 3: Homological Quasifibrations, Connectivity, and Cone Construction -/

/-- A simplicial map `p : E → B` is an `𝔽₂`-homological quasifibration with fiber `F` if:
(a) every simplex preimage `p⁻¹(σ)` has `𝔽₂`-homology isomorphic to `H_*(F; 𝔽₂)`, and
(b) every face inclusion `σ ⊆ τ` in `B` induces an isomorphism `H_*(p⁻¹(σ); 𝔽₂) ≃ H_*(p⁻¹(τ); 𝔽₂)`. -/
def IsHomologyQuasifib (E B : FinSimpComplex) (p : SimpMap E B) (F : FinSimpComplex) : Prop :=
  (∀ σ ∈ B.simplices, ∀ d : Nat, Nonempty (F2HomologyEquiv (preimageSubcomplex E B p σ) F d)) ∧
  (∀ σ ∈ B.simplices, ∀ τ ∈ B.simplices, ∀ (hface : isSublist σ τ = true), ∀ d : Nat,
    InclInducesHomologyIso (preimageInclusion E B p hface) d)

/-- The decision predicate of MathOverflow 180171 (homology version):
existence of a simplicial map `p : E → B` and a finite simplicial complex `F` making `p`
an `𝔽₂`-homological quasifibration. -/
def HasHomologyQuasifib (E B : FinSimpComplex) : Prop :=
  ∃ (p : SimpMap E B) (F : FinSimpComplex), IsHomologyQuasifib E B p F

/-- Symmetric face-incidence relation generating connectivity of a simplicial complex. -/
inductive FaceConn (B : FinSimpComplex) : List (Fin B.n) → List (Fin B.n) → Prop
  | refl (σ : List (Fin B.n)) : σ ∈ B.simplices → FaceConn B σ σ
  | up {σ τ ρ : List (Fin B.n)} :
      σ ∈ B.simplices → τ ∈ B.simplices → isSublist σ τ = true →
      FaceConn B τ ρ → FaceConn B σ ρ
  | down {σ τ ρ : List (Fin B.n)} :
      σ ∈ B.simplices → τ ∈ B.simplices → isSublist τ σ = true →
      FaceConn B τ ρ → FaceConn B σ ρ

/-- A finite simplicial complex `B` is connected if every two simplices are joined by a zigzag
of face inclusions. -/
def IsConnected (B : FinSimpComplex) : Prop :=
  ∀ σ ∈ B.simplices, ∀ τ ∈ B.simplices, FaceConn B σ τ

/-- Standard `0`-simplex `Δ⁰` (single vertex). -/
def delta0 : FinSimpComplex where
  n := 1
  simplices := [[⟨0, Nat.zero_lt_one⟩]]
  nodup := by simp
  nonempty_sorted := by
    intro s hs
    simp only [List.mem_singleton] at hs
    subst hs
    exact ⟨by simp, trivial⟩
  downward_closed := by
    intro s hs t ht hsub
    simp only [List.mem_singleton] at hs
    subst hs
    cases t with
    | nil => exact False.elim (ht rfl)
    | cons a as =>
      cases as with
      | nil =>
        simp only [isSublist] at hsub
        cases h : (a == ⟨0, Nat.zero_lt_one⟩)
        · rw [h] at hsub; simp at hsub
        · have heq : a = ⟨0, Nat.zero_lt_one⟩ := eq_of_beq h
          subst heq; simp
      | cons b bs =>
        simp only [isSublist] at hsub
        cases h : (a == ⟨0, Nat.zero_lt_one⟩)
        · rw [h] at hsub; simp at hsub
        · rw [h] at hsub; simp at hsub

/-- Standard `1`-simplex `Δ¹` (two vertices and one edge). -/
def delta1 : FinSimpComplex where
  n := 2
  simplices := [[⟨0, by decide⟩], [⟨1, by decide⟩], [⟨0, by decide⟩, ⟨1, by decide⟩]]
  nodup := by decide
  nonempty_sorted := by
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact ⟨by simp, trivial⟩
    · exact ⟨by simp, trivial⟩
    · exact ⟨by simp, ⟨by decide, trivial⟩⟩
  downward_closed := by
    intro s hs t ht hsub
    have h01 : ∀ x : Fin 2, x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ := fun x => by
      match x with
      | ⟨0, _⟩ => exact Or.inl rfl
      | ⟨1, _⟩ => exact Or.inr rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    cases t with
    | nil => exact False.elim (ht rfl)
    | cons a as =>
      rcases h01 a with rfl | rfl
      · cases as with
        | nil => simp
        | cons b bs =>
          rcases h01 b with rfl | rfl
          · rcases hs with rfl | rfl | rfl <;> simp [isSublist] at hsub
          · cases bs with
            | nil => simp
            | cons c cs => rcases hs with rfl | rfl | rfl <;> simp [isSublist] at hsub
      · cases as with
        | nil => simp
        | cons b bs =>
          rcases hs with rfl | rfl | rfl <;> simp [isSublist] at hsub

/-- Discrete two-point complex `S⁰` (two isolated vertices, no edges). -/
def twoPts : FinSimpComplex where
  n := 2
  simplices := [[⟨0, by decide⟩], [⟨1, by decide⟩]]
  nodup := by decide
  nonempty_sorted := by
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> exact ⟨by simp, trivial⟩
  downward_closed := by
    intro s hs t ht hsub
    have h01 : ∀ x : Fin 2, x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ := fun x => by
      match x with
      | ⟨0, _⟩ => exact Or.inl rfl
      | ⟨1, _⟩ => exact Or.inr rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    cases t with
    | nil => exact False.elim (ht rfl)
    | cons a as =>
      cases as with
      | nil =>
        rcases h01 a with rfl | rfl <;> simp
      | cons b bs =>
        rcases h01 a with rfl | rfl <;> (rcases hs with rfl | rfl <;> simp [isSublist] at hsub)

/-- The cone `Cone(K)` over a finite simplicial complex `K`, adjoining apex `⟨K.n, _⟩`. -/
def coneComplex (K : FinSimpComplex) : FinSimpComplex where
  n := K.n + 1
  simplices :=
    K.simplices.map (fun s => s.map Fin.castSucc) ++
    [[⟨K.n, Nat.lt_succ_self K.n⟩]] ++
    K.simplices.map (fun s => s.map Fin.castSucc ++ [⟨K.n, Nat.lt_succ_self K.n⟩])
  nodup := by
    have map_castSucc_inj : ∀ {s₁ s₂ : List (Fin K.n)},
        s₁.map Fin.castSucc = s₂.map Fin.castSucc → s₁ = s₂ := by
      intro s₁
      induction s₁ with
      | nil => intro s₂ h; cases s₂ with | nil => rfl | cons _ _ => simp at h
      | cons a as ih =>
        intro s₂ h
        cases s₂ with
        | nil => simp at h
        | cons b bs =>
          have ⟨h1, h2⟩ := List.cons.inj h
          exact congrArg₂ List.cons (Fin.ext (congrArg (Fin.val : Fin (K.n + 1) → Nat) h1)) (ih h2)
    have apex_not_mem : ∀ (s : List (Fin K.n)),
        ⟨K.n, Nat.lt_succ_self K.n⟩ ∉ s.map Fin.castSucc := by
      intro s h
      induction s with
      | nil => cases h
      | cons a as ih =>
        rw [List.map_cons, List.mem_cons] at h
        rcases h with hhead | ht
        · exact Nat.ne_of_lt a.isLt (congrArg Fin.val hhead).symm
        · exact ih ht
    have nodup_map_inj : ∀ (f : List (Fin K.n) → List (Fin (K.n + 1))),
        (∀ x y, f x = f y → x = y) →
        ∀ l : List (List (Fin K.n)), l.Nodup → (l.map f).Nodup := by
      intro f hf l hl
      induction l with
      | nil => simp
      | cons x xs ih =>
        rw [List.nodup_cons] at hl
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hl.2⟩
        intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨y, hy, hyx⟩
        have hxy : x = y := hf x y hyx.symm
        subst hxy
        exact hl.1 hy
    have h1 : (K.simplices.map (fun s => s.map Fin.castSucc)).Nodup :=
      nodup_map_inj (fun s => s.map Fin.castSucc) (fun _ _ h => map_castSucc_inj h) K.simplices K.nodup
    have h2 : (K.simplices.map (fun s => s.map Fin.castSucc ++ [⟨K.n, Nat.lt_succ_self K.n⟩])).Nodup :=
      nodup_map_inj (fun s => s.map Fin.castSucc ++ [⟨K.n, Nat.lt_succ_self K.n⟩])
        (fun _ _ h => map_castSucc_inj (List.append_inj_left' h rfl)) K.simplices K.nodup
    have hdisj12 : ∀ s ∈ K.simplices.map (fun s => s.map Fin.castSucc),
        s ∉ [[⟨K.n, Nat.lt_succ_self K.n⟩]] := by
      intro s hs hmem
      simp only [List.mem_singleton] at hmem
      subst hmem
      rw [List.mem_map] at hs
      rcases hs with ⟨t, _, ht⟩
      have hin : ⟨K.n, Nat.lt_succ_self K.n⟩ ∈ t.map Fin.castSucc := by rw [ht]; simp
      exact apex_not_mem t hin
    have hdisj13 : ∀ s ∈ K.simplices.map (fun s => s.map Fin.castSucc) ++ [[⟨K.n, Nat.lt_succ_self K.n⟩]],
        s ∉ K.simplices.map (fun s => s.map Fin.castSucc ++ [⟨K.n, Nat.lt_succ_self K.n⟩]) := by
      intro s hs hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨u, hu, rfl⟩
      rw [List.mem_append] at hs
      rcases hs with hs1 | hs2
      · rw [List.mem_map] at hs1
        rcases hs1 with ⟨t, _, ht⟩
        have hin : ⟨K.n, Nat.lt_succ_self K.n⟩ ∈ t.map Fin.castSucc := by rw [ht]; simp
        exact apex_not_mem t hin
      · simp only [List.mem_singleton] at hs2
        have hlen := congrArg List.length hs2
        simp only [List.length_append, List.length_map, List.length_singleton] at hlen
        have hu0 : u.length = 0 := Nat.add_right_cancel hlen
        have hunil : u = [] := List.eq_nil_of_length_eq_zero hu0
        exact (K.nonempty_sorted u hu).1 hunil
    rw [List.nodup_append, List.nodup_append]
    exact ⟨⟨h1, by simp, fun a ha b hb hab => hdisj12 a ha (hab ▸ hb)⟩, h2,
      fun a ha b hb hab => hdisj13 a ha (hab ▸ hb)⟩
  nonempty_sorted := by
    have isStrictlySorted_castSucc : ∀ {s : List (Fin K.n)}, IsStrictlySorted s →
        IsStrictlySorted (s.map Fin.castSucc) := by
      intro s hs
      induction s with
      | nil => trivial
      | cons a t ih =>
        cases t with
        | nil => trivial
        | cons b bs => exact ⟨hs.1, ih hs.2⟩
    have isStrictlySorted_append_apex : ∀ {s : List (Fin K.n)}, IsStrictlySorted s →
        IsStrictlySorted (s.map Fin.castSucc ++ [⟨K.n, Nat.lt_succ_self K.n⟩]) := by
      intro s hs
      induction s with
      | nil => trivial
      | cons a t ih =>
        cases t with
        | nil => exact ⟨a.isLt, trivial⟩
        | cons b bs => exact ⟨hs.1, ih hs.2⟩
    intro s hs
    rw [List.mem_append, List.mem_append] at hs
    rcases hs with (hs1 | hs2) | hs3
    · rw [List.mem_map] at hs1
      rcases hs1 with ⟨t, ht, rfl⟩
      exact ⟨by intro h; exact (K.nonempty_sorted t ht).1 (List.map_eq_nil_iff.mp h),
        isStrictlySorted_castSucc (K.nonempty_sorted t ht).2⟩
    · simp only [List.mem_singleton] at hs2
      subst hs2
      exact ⟨by simp, trivial⟩
    · rw [List.mem_map] at hs3
      rcases hs3 with ⟨t, ht, rfl⟩
      exact ⟨by simp, isStrictlySorted_append_apex (K.nonempty_sorted t ht).2⟩
  downward_closed := by
    have isSublist_map_castSucc : ∀ {s : List (Fin K.n)} {t : List (Fin (K.n + 1))},
        isSublist t (s.map Fin.castSucc) = true →
        ∃ t' : List (Fin K.n), t = t'.map Fin.castSucc ∧ isSublist t' s = true := by
      intro s
      induction s with
      | nil =>
        intro t hsub
        cases t with
        | nil => exact ⟨[], rfl, rfl⟩
        | cons _ _ => simp [isSublist] at hsub
      | cons b bs ih =>
        intro t hsub
        cases t with
        | nil => exact ⟨[], rfl, rfl⟩
        | cons a as =>
          simp only [List.map_cons, isSublist] at hsub
          cases hab : (a == b.castSucc)
          · rw [hab] at hsub; simp only [Bool.false_eq_true, ↓reduceIte] at hsub
            rcases ih hsub with ⟨t', ht, ht'⟩
            refine ⟨t', ht, ?_⟩
            cases t' with
            | nil => rfl
            | cons c cs =>
              simp only [List.map_cons] at ht
              have hac : a = c.castSucc := (List.cons.inj ht).1
              have hcb : (c == b) = false := by
                cases h : (c == b)
                · rfl
                · have hc : c = b := eq_of_beq h
                  subst hc; rw [hac] at hab; simp at hab
              simp [isSublist, hcb, ht']
          · rw [hab] at hsub; simp only [↓reduceIte] at hsub
            have heq : a = b.castSucc := eq_of_beq hab
            subst heq
            rcases ih hsub with ⟨as', rfl, has'⟩
            exact ⟨b :: as', rfl, by simp [isSublist, has']⟩
    have isSublist_append_apex : ∀ {s : List (Fin K.n)} {t : List (Fin (K.n + 1))},
        isSublist t (s.map Fin.castSucc ++ [⟨K.n, Nat.lt_succ_self K.n⟩]) = true →
        (∃ t' : List (Fin K.n), t = t'.map Fin.castSucc ∧ isSublist t' s = true) ∨
        t = [⟨K.n, Nat.lt_succ_self K.n⟩] ∨
        (∃ t' : List (Fin K.n), t' ≠ [] ∧ t = t'.map Fin.castSucc ++ [⟨K.n, Nat.lt_succ_self K.n⟩] ∧
          isSublist t' s = true) := by
      intro s
      induction s with
      | nil =>
        intro t hsub
        cases t with
        | nil => exact Or.inl ⟨[], rfl, rfl⟩
        | cons a as =>
          simp only [List.map_nil, List.nil_append, isSublist] at hsub
          cases ha : (a == ⟨K.n, Nat.lt_succ_self K.n⟩)
          · rw [ha] at hsub; simp at hsub
          · rw [ha] at hsub; simp only [↓reduceIte] at hsub
            have heq : a = ⟨K.n, Nat.lt_succ_self K.n⟩ := eq_of_beq ha
            subst heq
            cases as with
            | nil => exact Or.inr (Or.inl rfl)
            | cons _ _ => simp [isSublist] at hsub
      | cons b bs ih =>
        intro t hsub
        cases t with
        | nil => exact Or.inl ⟨[], rfl, rfl⟩
        | cons a as =>
          simp only [List.map_cons, List.cons_append, isSublist] at hsub
          cases hab : (a == b.castSucc)
          · rw [hab] at hsub; simp only [Bool.false_eq_true, ↓reduceIte] at hsub
            rcases ih hsub with ⟨t', ht, ht'⟩ | ht | ⟨t', htne, ht, ht'⟩
            · refine Or.inl ⟨t', ht, ?_⟩
              cases t' with
              | nil => rfl
              | cons c cs =>
                simp only [List.map_cons] at ht
                have hac : a = c.castSucc := (List.cons.inj ht).1
                have hcb : (c == b) = false := by
                  cases h : (c == b)
                  · rfl
                  · have hc : c = b := eq_of_beq h
                    subst hc; rw [hac] at hab; simp at hab
                simp [isSublist, hcb, ht']
            · exact Or.inr (Or.inl ht)
            · refine Or.inr (Or.inr ⟨t', htne, ht, ?_⟩)
              cases t' with
              | nil => exact False.elim (htne rfl)
              | cons c cs =>
                simp only [List.map_cons, List.cons_append] at ht
                have hac : a = c.castSucc := (List.cons.inj ht).1
                have hcb : (c == b) = false := by
                  cases h : (c == b)
                  · rfl
                  · have hc : c = b := eq_of_beq h
                    subst hc; rw [hac] at hab; simp at hab
                simp [isSublist, hcb, ht']
          · rw [hab] at hsub; simp only [↓reduceIte] at hsub
            have heq : a = b.castSucc := eq_of_beq hab
            subst heq
            rcases ih hsub with ⟨as', rfl, has'⟩ | rfl | ⟨as', _, rfl, has'⟩
            · exact Or.inl ⟨b :: as', rfl, by simp [isSublist, has']⟩
            · exact Or.inr (Or.inr ⟨[b], by simp, rfl, by simp [isSublist]⟩)
            · exact Or.inr (Or.inr ⟨b :: as', by simp, rfl, by simp [isSublist, has']⟩)
    intro s hs t ht hsub
    rw [List.mem_append, List.mem_append] at hs ⊢
    rcases hs with (hs1 | hs2) | hs3
    · rw [List.mem_map] at hs1
      rcases hs1 with ⟨u, hu, rfl⟩
      rcases isSublist_map_castSucc hsub with ⟨t', rfl, ht'⟩
      have ht'ne : t' ≠ [] := fun h => ht (by simp [h])
      exact Or.inl (Or.inl (List.mem_map.mpr ⟨t', K.downward_closed u hu t' ht'ne ht', rfl⟩))
    · simp only [List.mem_singleton] at hs2
      subst hs2
      cases t with
      | nil => exact False.elim (ht rfl)
      | cons a as =>
        simp only [isSublist] at hsub
        cases ha : (a == ⟨K.n, Nat.lt_succ_self K.n⟩)
        · rw [ha] at hsub; simp at hsub
        · rw [ha] at hsub; simp only [↓reduceIte] at hsub
          have heq : a = ⟨K.n, Nat.lt_succ_self K.n⟩ := eq_of_beq ha
          subst heq
          cases as with
          | nil => exact Or.inl (Or.inr (by simp))
          | cons _ _ => simp [isSublist] at hsub
    · rw [List.mem_map] at hs3
      rcases hs3 with ⟨u, hu, rfl⟩
      rcases isSublist_append_apex hsub with ⟨t', rfl, ht'⟩ | rfl | ⟨t', ht'ne, rfl, ht'⟩
      · have ht'ne : t' ≠ [] := fun h => ht (by simp [h])
        exact Or.inl (Or.inl (List.mem_map.mpr ⟨t', K.downward_closed u hu t' ht'ne ht', rfl⟩))
      · exact Or.inl (Or.inr (by simp))
      · exact Or.inr (List.mem_map.mpr ⟨t', K.downward_closed u hu t' ht'ne ht', rfl⟩)

/-- Canonical simplicial projection `Cone(K) → Δ¹` sending `K` to vertex `0` and the apex to `1`. -/
def coneProj (K : FinSimpComplex) : SimpMap (coneComplex K) delta1 where
  toFun v := if v.val < K.n then ⟨0, by decide⟩ else ⟨1, by decide⟩
  map_simplex := by
    intro (s : List (Fin (K.n + 1))) hs
    let f : Fin (K.n + 1) → Fin 2 := fun v => if v.val < K.n then ⟨0, by decide⟩ else ⟨1, by decide⟩
    have hsort0 : ∀ (l : List (Fin (K.n + 1))), l ≠ [] →
        (∀ v ∈ l, v.val < K.n) → imageSimplex f l = [⟨0, by decide⟩] := by
      intro l hl hall
      induction l with
      | nil => exact False.elim (hl rfl)
      | cons x xs ih =>
        have hx : x.val < K.n := hall x (List.Mem.head _)
        cases xs with
        | nil => simp [f, imageSimplex, sortDedup, insertSorted, hx]
        | cons y ys =>
          have hrec := ih (by simp) (fun v hv => hall v (List.Mem.tail _ hv))
          simp only [imageSimplex, List.map_cons, sortDedup] at hrec ⊢
          have hfx : f x = ⟨0, by decide⟩ := by simp [f, hx]
          rw [hfx, hrec]
          rfl
    have hsort01 : ∀ (l : List (Fin (K.n + 1))), l ≠ [] →
        (∀ v ∈ l, v.val < K.n) →
        imageSimplex f (l ++ [⟨K.n, Nat.lt_succ_self K.n⟩]) = [⟨0, by decide⟩, ⟨1, by decide⟩] := by
      intro l hl hall
      induction l with
      | nil => exact False.elim (hl rfl)
      | cons x xs ih =>
        have hx : x.val < K.n := hall x (List.Mem.head _)
        cases xs with
        | nil =>
          simp [f, imageSimplex, sortDedup, insertSorted, hx]
        | cons y ys =>
          have hrec := ih (by simp) (fun v hv => hall v (List.Mem.tail _ hv))
          simp only [imageSimplex, List.cons_append, List.map_cons, sortDedup] at hrec ⊢
          have hfx : f x = ⟨0, by decide⟩ := by simp [f, hx]
          rw [hfx, hrec]
          rfl
    have hs' : s ∈ K.simplices.map (fun s => s.map Fin.castSucc) ++
      [[⟨K.n, Nat.lt_succ_self K.n⟩]] ++
      K.simplices.map (fun s => s.map Fin.castSucc ++ [⟨K.n, Nat.lt_succ_self K.n⟩]) := hs
    change imageSimplex f s ∈ ([[⟨0, by decide⟩], [⟨1, by decide⟩], [⟨0, by decide⟩, ⟨1, by decide⟩]] : List (List (Fin 2)))
    rw [List.mem_append, List.mem_append] at hs'
    rcases hs' with (hs1 | hs2) | hs3
    · rw [List.mem_map] at hs1
      rcases hs1 with ⟨t, ht, rfl⟩
      rw [hsort0 (t.map Fin.castSucc)
        (fun h => (K.nonempty_sorted t ht).1 (List.map_eq_nil_iff.mp h))
        (fun v hv => by
          rw [List.mem_map] at hv
          rcases hv with ⟨w, _, rfl⟩
          exact w.isLt)]
      simp
    · simp only [List.mem_singleton] at hs2
      subst hs2
      have h1 : imageSimplex f [⟨K.n, Nat.lt_succ_self K.n⟩] = [⟨1, by decide⟩] := by
        simp [f, imageSimplex, sortDedup, insertSorted]
      rw [h1]
      simp
    · rw [List.mem_map] at hs3
      rcases hs3 with ⟨t, ht, rfl⟩
      rw [hsort01 (t.map Fin.castSucc)
        (fun h => (K.nonempty_sorted t ht).1 (List.map_eq_nil_iff.mp h))
        (fun v hv => by
          rw [List.mem_map] at hv
          rcases hv with ⟨w, _, rfl⟩
          exact w.isLt)]
      simp

/-- A finite simplicial complex `K` is `𝔽₂`-acyclic if its `𝔽₂`-homology matches that of a point `Δ⁰`. -/
def IsF2Acyclic (K : FinSimpComplex) : Prop :=
  ∀ d : Nat, Nonempty (F2HomologyEquiv K delta0 d)

/-! ### Main Theorem of MathOverflow 180171 -/

/-- Main theorem of MathOverflow 180171:
1. Complete decidability of the homology quasifibration problem for arbitrary finite simplicial complexes;
2. Long exact sequence characterization of homological equivalences via relative acyclicity;
3. Redundancy of fiber-matching condition (a) over nonempty connected bases and its strict
   independence over disconnected bases;
4. Exact cone reduction `Cone(K) → Δ¹` to `𝔽₂`-acyclicity (mirroring contractibility in the
   homotopy version);
5. Concrete positive and negative witnesses. -/
theorem main :
    -- (1) Computable decision procedure for the homology quasifibration problem
    (∃ decideHQF : FinSimpComplex → FinSimpComplex → Bool,
      ∀ E B : FinSimpComplex, decideHQF E B = true ↔ HasHomologyQuasifib E B) ∧
    -- (2) Long exact sequence characterization: ι_* is an iso in all degrees ↔ H_*(K₂, K₁) = 0
    (∀ (K₁ K₂ : FinSimpComplex) (ι : SubcomplexInclusion K₁ K₂),
      (∀ d : Nat, InclInducesHomologyIso ι d) ↔ (∀ d : Nat, RelAcyclic ι d)) ∧
    -- (3) Connected base redundancy & disconnected base independence of (a) from (b)
    (∀ (E B : FinSimpComplex) (p : SimpMap E B),
      B.simplices ≠ [] → IsConnected B →
      (∀ σ ∈ B.simplices, ∀ τ ∈ B.simplices, ∀ (hface : isSublist σ τ = true), ∀ d : Nat,
        InclInducesHomologyIso (preimageInclusion E B p hface) d) →
      ∃ F : FinSimpComplex, IsHomologyQuasifib E B p F) ∧
    (∃ (E B : FinSimpComplex) (p : SimpMap E B),
      (∀ σ ∈ B.simplices, ∀ τ ∈ B.simplices, ∀ (hface : isSublist σ τ = true), ∀ d : Nat,
        InclInducesHomologyIso (preimageInclusion E B p hface) d) ∧
      ∀ F : FinSimpComplex, ¬ IsHomologyQuasifib E B p F) ∧
    -- (4) Exact cone reduction: Cone(K) → Δ¹ is a homological quasifibration with fiber Δ⁰ ↔ K is 𝔽₂-acyclic
    (∀ K : FinSimpComplex,
      IsF2Acyclic (coneComplex K) ∧
      (IsHomologyQuasifib (coneComplex K) delta1 (coneProj K) delta0 ↔ IsF2Acyclic K)) ∧
    -- (5) Concrete positive and negative witnesses
    (HasHomologyQuasifib (coneComplex delta0) delta1 ∧
     HasHomologyQuasifib (coneComplex delta1) delta1 ∧
     ¬ HasHomologyQuasifib delta0 delta1 ∧
     ¬ HasHomologyQuasifib twoPts delta1) := by
  sorry

end OMA.S_mo_180171
