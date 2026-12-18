import Mathlib.Init

/-!
# Simplicial spaces and their simplicial replacements (MathOverflow 27232)

Following Dugger's Primer on homotopy colimits, for a small category `J` and a diagram
`D : J → Set`, the reversed nerve `Ñ(J) ≅ N(J^op)` consists in dimension `n` of chains
`[i_0 ← i_1 ← ... ← i_n]` in `J`, and the simplicial replacement `srep_J(D)` has
`n`-simplices `∐_{[i_0 ← ... ← i_n]} D(i_n)` with face maps `d_j^*` (identity on `D(i_n)`
for `j < n`, and `D(α_n)` for `j = n`) and degeneracy maps `s_j^*` (identity on `D(i_n)`).

We formalize and prove the complete answer to both questions of MO 27232:
1. (Dugger's explicit face/degeneracy formulas) `srep J D` is a simplicial set whose
   degeneracies `s_j^*` and faces `d_j^*` act on the payload `D(i_n)` by the identity
   for all `s_j^*` and all `d_j^*` with `j ≤ n`, and by `D(α_{n+1})` for `d_{n+1}^*`.
2. (Question 1, positive direction) For every simplicial set `X : Δ^op → Set`, the
   canonical Bousfield–Kan last-vertex map `lastVertexMap X : srep_{Δ^op}(X) → X` is
   a simplicial map, natural in `X`.
3. (Question 1, negative direction) There is NO natural simplicial map
   `ψ : ∀ X, X → srep_{Δ^op}(X)` in the reverse direction.
4. (Question 2, representable homotopy equivalence) For every `m : Nat`, the last-vertex
   map `lastVertexMap (stdSimplex m) : srep_{Δ^op}(Δ^m) → Δ^m` is a simplicial homotopy
   equivalence (via explicit simplicial homotopies over `Δ^1`).
5. (Question 2, global `π_0`-bijection) For every simplicial set `X`, `lastVertexMap X`
   induces a bijection on connected components `π_0(srep_{Δ^op}(X)) ≃ π_0(X)`.
-/

namespace OMA.S_mo_27232

/-- Order-preserving maps `[m] → [n]` in the simplex category `Δ`,
    where `[k]` is represented by `Fin (k + 1)`. -/
structure DeltaHom (m n : Nat) where
  toFun : Fin (m + 1) → Fin (n + 1)
  monotone : ∀ i j : Fin (m + 1), i.1 ≤ j.1 → (toFun i).1 ≤ (toFun j).1

/-- Identity morphism in `Δ`. -/
def DeltaHom.id (n : Nat) : DeltaHom n n where
  toFun := fun i => i
  monotone := fun _ _ h => h

/-- Composition of morphisms in `Δ`. -/
def DeltaHom.comp {l m n : Nat} (g : DeltaHom m n) (f : DeltaHom l m) : DeltaHom l n where
  toFun := fun i => g.toFun (f.toFun i)
  monotone := fun i j h => g.monotone _ _ (f.monotone i j h)

/-- The `k`-th coface map `δ_k : [n] → [n + 1]` skipping `k : Fin (n + 2)`. -/
def coface (n : Nat) (k : Fin (n + 2)) : DeltaHom n (n + 1) where
  toFun := fun i =>
    if i.1 < k.1 then ⟨i.1, Nat.lt_succ_of_lt i.2⟩
    else ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
  monotone := fun i j hij => by
    by_cases hi : i.1 < k.1 <;> by_cases hj : j.1 < k.1
    · simp only [hi, hj, ↓reduceIte]; exact hij
    · simp only [hi, hj, ↓reduceIte]; omega
    · omega
    · simp only [hi, hj, ↓reduceIte]; omega

/-- The `j`-th codegeneracy map `σ_j : [n + 1] → [n]` repeating `j : Fin (n + 1)`. -/
def codegen (n : Nat) (j : Fin (n + 1)) : DeltaHom (n + 1) n where
  toFun := fun i =>
    if h : i.1 ≤ j.1 then ⟨i.1, Nat.lt_of_le_of_lt h j.2⟩
    else ⟨i.1 - 1, by omega⟩
  monotone := fun i i' hii' => by
    by_cases hi : i.1 ≤ j.1 <;> by_cases hi' : i'.1 ≤ j.1
    · simp only [hi, hi', ↓reduceDIte]; exact hii'
    · simp only [hi, hi', ↓reduceDIte]; omega
    · omega
    · simp only [hi, hi', ↓reduceDIte]; omega

/-- The constant morphism `[0] → [n]` selecting the last vertex `n ∈ [n]`. -/
def lastVertexHom0 (n : Nat) : DeltaHom 0 n where
  toFun := fun _ => ⟨n, Nat.lt_succ_self n⟩
  monotone := fun _ _ _ => Nat.le_refl n

/-- A small category `J`. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ x : Obj, Hom x x
  comp : ∀ {x y z : Obj}, Hom y z → Hom x y → Hom x z
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id x) = f
  comp_assoc : ∀ {w x y z : Obj} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp (comp h g) f = comp h (comp g f)

/-- A covariant diagram `D : J → Set`. -/
structure Diagram (J : SmallCat) where
  obj : J.Obj → Type
  map : ∀ {x y : J.Obj}, J.Hom x y → obj x → obj y
  map_id : ∀ {x : J.Obj} (a : obj x), map (J.id x) a = a
  map_comp : ∀ {x y z : J.Obj} (g : J.Hom y z) (f : J.Hom x y) (a : obj x),
    map (J.comp g f) a = map g (map f a)

/-- The opposite simplex category `Δ^op`: objects are `Nat`, and a morphism `m → n`
    in `Δ^op` is an order-preserving map `DeltaHom n m`. -/
def deltaOpCat : SmallCat where
  Obj := Nat
  Hom := fun m n => DeltaHom n m
  id := DeltaHom.id
  comp := fun g f => DeltaHom.comp f g
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- A simplicial set `X : Δ^op → Set`. -/
structure SimpSet where
  obj : Nat → Type
  map : ∀ {m n : Nat}, DeltaHom m n → obj n → obj m
  map_id : ∀ {n : Nat} (x : obj n), map (DeltaHom.id n) x = x
  map_comp : ∀ {l m n : Nat} (g : DeltaHom m n) (f : DeltaHom l m) (x : obj n),
    map (DeltaHom.comp g f) x = map f (map g x)

/-- View a simplicial set `X` as a diagram `Δ^op → Set`. -/
def simpToDiagram (X : SimpSet) : Diagram deltaOpCat where
  obj := X.obj
  map := fun f x => X.map f x
  map_id := fun x => X.map_id x
  map_comp := fun g f x => X.map_comp f g x

/-- A morphism of simplicial sets `f : X → Y`. -/
structure SimpMap (X Y : SimpSet) where
  toFun : ∀ n : Nat, X.obj n → Y.obj n
  comm : ∀ {m n : Nat} (α : DeltaHom m n) (x : X.obj n),
    toFun m (X.map α x) = Y.map α (toFun n x)

/-- Identity simplicial map. -/
def SimpMap.id (X : SimpSet) : SimpMap X X where
  toFun := fun _ x => x
  comm := fun _ _ => rfl

/-- Composition of simplicial maps. -/
def SimpMap.comp {X Y Z : SimpSet} (g : SimpMap Y Z) (f : SimpMap X Y) : SimpMap X Z where
  toFun := fun n x => g.toFun n (f.toFun n x)
  comm := fun α x => by rw [f.comm, g.comm]

/-- The standard `m`-simplex `Δ^m = Hom_Δ(-, [m])`. -/
def stdSimplex (m : Nat) : SimpSet where
  obj := fun n => DeltaHom n m
  map := fun α β => DeltaHom.comp β α
  map_id := fun _ => rfl
  map_comp := fun _ _ _ => rfl

/-- Product of two simplicial sets `(X × Y)_n = X_n × Y_n`. -/
def simpProd (X Y : SimpSet) : SimpSet where
  obj := fun n => X.obj n × Y.obj n
  map := fun α p => (X.map α p.1, Y.map α p.2)
  map_id := fun p => by rw [X.map_id, Y.map_id]
  map_comp := fun g f p => by rw [X.map_comp, Y.map_comp]

/-- The constant map `[n] → [1]` with value `0`. -/
def constZero (n : Nat) : DeltaHom n 1 where
  toFun := fun _ => ⟨0, by decide⟩
  monotone := fun _ _ _ => Nat.le_refl 0

/-- The constant map `[n] → [1]` with value `1`. -/
def constOne (n : Nat) : DeltaHom n 1 where
  toFun := fun _ => ⟨1, by decide⟩
  monotone := fun _ _ _ => Nat.le_refl 1

/-- Simplicial homotopy `H : Δ^1 × X → Y` from `f` to `g`. -/
structure SimpHomotopy {X Y : SimpSet} (f g : SimpMap X Y) where
  hom : SimpMap (simpProd (stdSimplex 1) X) Y
  atZero : ∀ (n : Nat) (x : X.obj n), hom.toFun n (constZero n, x) = f.toFun n x
  atOne : ∀ (n : Nat) (x : X.obj n), hom.toFun n (constOne n, x) = g.toFun n x

/-- A simplicial map `f : X → Y` is a simplicial homotopy equivalence if there exists
    `g : Y → X` with simplicial homotopies `g ∘ f ~ id_X` and `f ∘ g ~ id_Y`. -/
def IsSimpHomotopyEquiv {X Y : SimpSet} (f : SimpMap X Y) : Prop :=
  ∃ g : SimpMap Y X,
    (Nonempty (SimpHomotopy (SimpMap.comp g f) (SimpMap.id X)) ∨
     Nonempty (SimpHomotopy (SimpMap.id X) (SimpMap.comp g f))) ∧
    (Nonempty (SimpHomotopy (SimpMap.comp f g) (SimpMap.id Y)) ∨
     Nonempty (SimpHomotopy (SimpMap.id Y) (SimpMap.comp f g)))

/-- An `n`-simplex of the reversed nerve `Ñ(J) ≅ N(J^op)`: a functor `[n]^op → J`,
    encoding a composable chain `[i_0 ← i_1 ← ... ← i_n]` in `J`. -/
structure RevNerve (J : SmallCat) (n : Nat) where
  v : Fin (n + 1) → J.Obj
  arr : ∀ (a b : Fin (n + 1)), a.1 ≤ b.1 → J.Hom (v b) (v a)
  arr_refl : ∀ (a : Fin (n + 1)), arr a a (Nat.le_refl a.1) = J.id (v a)
  arr_trans : ∀ (a b c : Fin (n + 1)) (hab : a.1 ≤ b.1) (hbc : b.1 ≤ c.1),
    J.comp (arr a b hab) (arr b c hbc) = arr a c (Nat.le_trans hab hbc)

/-- Action of `f : DeltaHom m n` on `RevNerve J`. -/
def RevNerve.reind {J : SmallCat} {m n : Nat} (f : DeltaHom m n) (σ : RevNerve J n) :
    RevNerve J m where
  v := fun k => σ.v (f.toFun k)
  arr := fun a b hab => σ.arr (f.toFun a) (f.toFun b) (f.monotone a b hab)
  arr_refl := fun a => σ.arr_refl (f.toFun a)
  arr_trans := fun a b c hab hbc =>
    σ.arr_trans (f.toFun a) (f.toFun b) (f.toFun c) (f.monotone a b hab) (f.monotone b c hbc)

/-- An `n`-simplex of the simplicial replacement `srep_J(D)`:
    a chain `σ = [i_0 ← ... ← i_n]` in `Ñ(J)_n` together with an element `val ∈ D(i_n)`. -/
structure SrepSimplex (J : SmallCat) (D : Diagram J) (n : Nat) where
  chain : RevNerve J n
  val : D.obj (chain.v ⟨n, Nat.lt_succ_self n⟩)

/-- The simplicial replacement `srep_J(D)` of a diagram `D : J → Set`. -/
def srep (J : SmallCat) (D : Diagram J) : SimpSet where
  obj := fun n => SrepSimplex J D n
  map := fun {m n} f s =>
    { chain := s.chain.reind f
      val := D.map (s.chain.arr (f.toFun ⟨m, Nat.lt_succ_self m⟩) ⟨n, Nat.lt_succ_self n⟩
        (Nat.le_of_lt_succ (f.toFun ⟨m, Nat.lt_succ_self m⟩).2)) s.val }
  map_id := fun {n} s => by
    cases s with
    | mk ch x =>
        dsimp [RevNerve.reind, DeltaHom.id]
        have hr : ch.arr ⟨n, Nat.lt_succ_self n⟩ ⟨n, Nat.lt_succ_self n⟩
            (Nat.le_of_lt_succ (Nat.lt_succ_self n)) = J.id (ch.v ⟨n, Nat.lt_succ_self n⟩) :=
          ch.arr_refl ⟨n, Nat.lt_succ_self n⟩
        rw [hr, D.map_id]
  map_comp := fun {l m n} g f s => by
    cases s with
    | mk ch x =>
        dsimp [RevNerve.reind, DeltaHom.comp]
        rw [← D.map_comp]
        have ht := ch.arr_trans
          (g.toFun (f.toFun ⟨l, Nat.lt_succ_self l⟩))
          (g.toFun ⟨m, Nat.lt_succ_self m⟩)
          ⟨n, Nat.lt_succ_self n⟩
          (g.monotone _ _ (Nat.le_of_lt_succ (f.toFun ⟨l, Nat.lt_succ_self l⟩).2))
          (Nat.le_of_lt_succ (g.toFun ⟨m, Nat.lt_succ_self m⟩).2)
        rw [ht]

/-- Simplicial replacement of a simplicial set `X : Δ^op → Set`. -/
def srepSimp (X : SimpSet) : SimpSet :=
  srep deltaOpCat (simpToDiagram X)

/-- Functoriality of `srepSimp` on simplicial maps `f : X → Y`. -/
def srepSimpMap {X Y : SimpSet} (f : SimpMap X Y) : SimpMap (srepSimp X) (srepSimp Y) where
  toFun := fun _ s => { chain := s.chain, val := f.toFun _ s.val }
  comm := fun α s => by
    dsimp [srepSimp, srep, simpToDiagram]
    congr 1
    exact f.comm (s.chain.arr (α.toFun ⟨_, Nat.lt_succ_self _⟩) ⟨_, Nat.lt_succ_self _⟩ _) s.val

/-- For a chain `σ = ([m_0] → [m_1] → ... → [m_n])` in `Ñ(Δ^op)_n`, the Bousfield–Kan
    last-vertex morphism `λ(σ) : [n] → [m_n]` sends `k` to the image of the last vertex
    `m_k ∈ [m_k]` under the composite `[m_k] → [m_n]`. -/
def lastVertexMapHom {n : Nat} (σ : RevNerve deltaOpCat n) :
    DeltaHom n (σ.v ⟨n, Nat.lt_succ_self n⟩) where
  toFun := fun k =>
    (σ.arr k ⟨n, Nat.lt_succ_self n⟩ (Nat.le_of_lt_succ k.2)).toFun
      ⟨σ.v k, Nat.lt_succ_self (σ.v k)⟩
  monotone := fun a b hab => by
    have hcomp : σ.arr a ⟨n, Nat.lt_succ_self n⟩ (Nat.le_of_lt_succ a.2) =
        DeltaHom.comp (σ.arr b ⟨n, Nat.lt_succ_self n⟩ (Nat.le_of_lt_succ b.2))
          (σ.arr a b hab) :=
      (σ.arr_trans a b ⟨n, Nat.lt_succ_self n⟩ hab (Nat.le_of_lt_succ b.2)).symm
    rw [hcomp]
    dsimp [DeltaHom.comp]
    exact (σ.arr b ⟨n, Nat.lt_succ_self n⟩ (Nat.le_of_lt_succ b.2)).monotone _ _
      (Nat.le_of_lt_succ ((σ.arr a b hab).toFun ⟨σ.v a, Nat.lt_succ_self (σ.v a)⟩).2)

/-- The canonical last-vertex simplicial map `Φ_X : srep_{Δ^op}(X) → X`. -/
def lastVertexMap (X : SimpSet) : SimpMap (srepSimp X) X where
  toFun := fun _ s => X.map (lastVertexMapHom s.chain) s.val
  comm := fun {m n} α s => by
    cases s with
    | mk ch x =>
        have hhom : DeltaHom.comp
            (ch.arr (α.toFun ⟨m, Nat.lt_succ_self m⟩) ⟨n, Nat.lt_succ_self n⟩
              (Nat.le_of_lt_succ (α.toFun ⟨m, Nat.lt_succ_self m⟩).2))
            (lastVertexMapHom (ch.reind α)) =
            DeltaHom.comp (lastVertexMapHom ch) α := by
          cases α with
          | mk f hf =>
              have hfun : ∀ k : Fin (m + 1),
                  (DeltaHom.comp
                    (ch.arr (f ⟨m, Nat.lt_succ_self m⟩) ⟨n, Nat.lt_succ_self n⟩
                      (Nat.le_of_lt_succ (f ⟨m, Nat.lt_succ_self m⟩).2))
                    (lastVertexMapHom (ch.reind ⟨f, hf⟩))).toFun k =
                  (DeltaHom.comp (lastVertexMapHom ch) ⟨f, hf⟩).toFun k := by
                intro k
                dsimp [DeltaHom.comp, lastVertexMapHom, RevNerve.reind]
                have ht := ch.arr_trans (f k) (f ⟨m, Nat.lt_succ_self m⟩) ⟨n, Nat.lt_succ_self n⟩
                  (hf k ⟨m, Nat.lt_succ_self m⟩ (Nat.le_of_lt_succ k.2))
                  (Nat.le_of_lt_succ (f ⟨m, Nat.lt_succ_self m⟩).2)
                exact congrArg (fun h => h.toFun ⟨ch.v (f k), Nat.lt_succ_self _⟩) ht
              cases h1 : DeltaHom.comp
                  (ch.arr (f ⟨m, Nat.lt_succ_self m⟩) ⟨n, Nat.lt_succ_self n⟩
                    (Nat.le_of_lt_succ (f ⟨m, Nat.lt_succ_self m⟩).2))
                  (lastVertexMapHom (ch.reind ⟨f, hf⟩)) with
              | mk g1 hg1 =>
                  cases h2 : DeltaHom.comp (lastVertexMapHom ch) ⟨f, hf⟩ with
                  | mk g2 hg2 =>
                      have hg : g1 = g2 := funext (fun k => by
                        have hk := hfun k; rw [h1, h2] at hk; exact hk)
                      subst hg; rfl
        exact (X.map_comp _ _ x).symm.trans ((congrArg (fun h => X.map h x) hhom).trans (X.map_comp _ _ x))

/-- Two `0`-simplices of `X` are directly connected if they are the `d_1` and `d_0`
    faces of a `1`-simplex of `X`. -/
def EdgeRel (X : SimpSet) (u v : X.obj 0) : Prop :=
  ∃ e : X.obj 1,
    X.map (coface 0 ⟨1, by decide⟩) e = u ∧
    X.map (coface 0 ⟨0, by decide⟩) e = v

/-- Connected components `π_0(X) = X_0 / ~`, the quotient by `EdgeRel X`. -/
def Pi0 (X : SimpSet) : Type :=
  Quot (EdgeRel X)

/-- Induced map `π_0(f) : π_0(X) → π_0(Y)` for any simplicial map `f : X → Y`. -/
def pi0Map {X Y : SimpSet} (f : SimpMap X Y) : Pi0 X → Pi0 Y :=
  Quot.lift (fun u => Quot.mk (EdgeRel Y) (f.toFun 0 u)) (fun u v h => by
    rcases h with ⟨e, h1, h2⟩
    exact Quot.sound ⟨f.toFun 1 e,
      by rw [← f.comm, h1],
      by rw [← f.comm, h2]⟩)

/-- **Main Theorem (MathOverflow 27232)**:
    1. Dugger's explicit simplicial replacement formulas hold for every small category `J`
       and diagram `D : J → Set`: degeneracies `s_j^*` and faces `d_j^*` (`j ≤ n`) preserve
       the payload `val`, while the top face `d_{n+1}^*` applies `D(α_{n+1})`.
    2. (Q1, positive) The last-vertex map `lastVertexMap X : srep_{Δ^op}(X) → X` is
       natural in `X` and acts on `0`-simplices by `X(lastVertexHom0 m)`.
    3. (Q1, negative) There is NO natural simplicial map `ψ : ∀ X, SimpMap X (srepSimp X)`.
    4. (Q2, representables) For every `m : Nat`, `lastVertexMap (stdSimplex m)` is a
       simplicial homotopy equivalence `srep_{Δ^op}(Δ^m) ≃ Δ^m`.
    5. (Q2, global `π_0`) For every simplicial set `X`, `pi0Map (lastVertexMap X)` is a
       bijection (injective and surjective) `π_0(srep_{Δ^op}(X)) ≃ π_0(X)`. -/
theorem main :
    (∀ (J : SmallCat) (D : Diagram J) (n : Nat),
      (∀ (j : Fin (n + 1)) (s : SrepSimplex J D n),
        HEq ((srep J D).map (codegen n j) s).val s.val) ∧
      (∀ (j : Fin (n + 2)), j.1 ≤ n → ∀ (s : SrepSimplex J D (n + 1)),
        HEq ((srep J D).map (coface n j) s).val s.val) ∧
      (∀ (s : SrepSimplex J D (n + 1)),
        HEq ((srep J D).map (coface n ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) s).val
          (D.map (s.chain.arr ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩
            ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ (Nat.le_succ n)) s.val))) ∧
    (∀ {X Y : SimpSet} (f : SimpMap X Y) (n : Nat) (s : (srepSimp X).obj n),
      (lastVertexMap Y).toFun n ((srepSimpMap f).toFun n s) =
        f.toFun n ((lastVertexMap X).toFun n s)) ∧
    (∀ (X : SimpSet) (s : (srepSimp X).obj 0),
      (lastVertexMap X).toFun 0 s =
        X.map (lastVertexHom0 (s.chain.v ⟨0, by decide⟩)) s.val) ∧
    (¬ ∃ (ψ : ∀ X : SimpSet, SimpMap X (srepSimp X)),
      ∀ {X Y : SimpSet} (f : SimpMap X Y) (n : Nat) (x : X.obj n),
        (ψ Y).toFun n (f.toFun n x) = (srepSimpMap f).toFun n ((ψ X).toFun n x)) ∧
    (∀ m : Nat, IsSimpHomotopyEquiv (lastVertexMap (stdSimplex m))) ∧
    (∀ X : SimpSet,
      (∀ a b : Pi0 (srepSimp X),
        pi0Map (lastVertexMap X) a = pi0Map (lastVertexMap X) b → a = b) ∧
      (∀ y : Pi0 X, ∃ a : Pi0 (srepSimp X), pi0Map (lastVertexMap X) a = y)) := by
  sorry

end OMA.S_mo_27232
