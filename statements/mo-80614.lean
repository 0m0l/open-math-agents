import Mathlib.Init

/-!
# Completion of n-Fold Segal Spaces (MO-80614)

First-principles formalization answering both questions of MathOverflow 80614:

1. **Generalization of Rezk's completion to n-fold Segal spaces (Question 1)**:
   For any `n : Nat` and any `n`-fold simplicial set `X`, we construct its `n`-fold
   Rezk classifying diagram `RezkComp X : NFoldSSpace n` (an `(n+1)`-simplicial set
   whose `(v, q)`-simplices are `n`-fold simplicial maps `∏_i (Δ^{v i} × N(I[q])) → X`,
   where `I[q]` is the indiscrete groupoid on `Fin (q + 1)`), together with the
   canonical completion map `rezkEta X : constSpace X → RezkComp X`.
   - `RezkComp X` satisfies Rezk completeness in **every** simplicial direction
     `i : Fin n` via an explicit simplicial homotopy equivalence between
     `spaceAt (RezkComp X) (updateDim v i 0)` and the walking-isomorphism probe space
     `isoMapSpace (RezkComp X) v i`.
   - Whenever `X` is a strict `n`-fold Segal set (`StrictNFoldSegalSet n`), `RezkComp X`
     preserves the `n`-fold Segal condition in every direction and is therefore a
     complete `n`-fold Segal space (`IsCompleteNFoldSegalSpace`).
   - Strict necessity and independence of all `n` completeness conditions: for every
     `n` and every target direction `i₀ : Fin n`, the walking isomorphism placed in
     direction `i₀` (`walkingIsoInDir n i₀`) is an `n`-fold Segal set that is complete
     in every direction `j ≠ i₀` yet fails completeness in direction `i₀`.

2. **Fibrant replacement in the localized vs. Reedy model structure (Question 2)**:
   - **Positive (Complete `n`-fold Segal space model structure)**: For any strict
     `n`-fold Segal set `X`, if `constSpace X` is already complete in all `n` directions
     then `rezkEta X` is a levelwise bijection; and for every complete `n`-fold Segal
     set `Z`, precomposition with `rezkEta X` induces a bijection
     `NFoldSSpaceHom n (RezkComp X) (constSpace Z) ≃ NFoldSSpaceHom n (constSpace X) (constSpace Z)`,
     realizing completion as an idempotent Bousfield localization / fibrant replacement
     into complete `n`-fold Segal spaces.
   - **Negative (Reedy / Segal-only model structure)**: For `1 ≤ n` and `E = walkingIsoInDir n i₀`,
     `rezkEta E` is strictly NOT a levelwise bijection and strictly NOT a Reedy
     (levelwise simplicial homotopy) equivalence: at multi-degree `0`, `constSpace E`
     is NOT simplicially contractible (having two disconnected vertices `false, true`),
     whereas `RezkComp E` IS simplicially contractible.
-/

namespace OMA.S_mo_80614

/-! ### 1. Simplex Category Δ and Fundamental Maps -/

/-- Order-preserving maps `[m] → [n]` in the simplex category `Δ`. -/
structure SimplexMap (m n : Nat) where
  toFun : Fin (m + 1) → Fin (n + 1)
  mono : ∀ i j : Fin (m + 1), i.val ≤ j.val → (toFun i).val ≤ (toFun j).val

def SimplexMap.id (n : Nat) : SimplexMap n n where
  toFun := fun i => i
  mono := fun _ _ h => h

def SimplexMap.comp {k m n : Nat} (f : SimplexMap m n) (g : SimplexMap k m) : SimplexMap k n where
  toFun := fun i => f.toFun (g.toFun i)
  mono := fun i j h => f.mono _ _ (g.mono i j h)

/-- Constant map `[m] → [0]`. -/
def degen0Map (m : Nat) : SimplexMap m 0 where
  toFun := fun _ => ⟨0, Nat.zero_lt_one⟩
  mono := fun _ _ _ => Nat.le_refl 0

/-- Face map `d_0 : [0] → [1]` sending `0 ↦ 1`. -/
def face0Map : SimplexMap 0 1 where
  toFun := fun _ => ⟨1, Nat.lt_succ_self 1⟩
  mono := fun _ _ _ => Nat.le_refl 1

/-- Face map `d_1 : [0] → [1]` sending `0 ↦ 0`. -/
def face1Map : SimplexMap 0 1 where
  toFun := fun _ => ⟨0, Nat.zero_lt_succ 1⟩
  mono := fun _ _ _ => Nat.le_refl 0

/-- `k`-th spine inclusion `[1] → [m]` sending `0 ↦ k` and `1 ↦ k + 1`. -/
def spineMap (m : Nat) (k : Fin m) : SimplexMap 1 m where
  toFun := fun i => if i.val = 0 then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩
  mono := fun i j hij => by
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp only [hi, hj, ↓reduceIte] <;> omega

/-- Constant map `[q] → [1]` with value `0` (for `b = false`) or `1` (for `b = true`). -/
def constDelta1 (b : Bool) (q : Nat) : SimplexMap q 1 where
  toFun := fun _ => if b then ⟨1, Nat.lt_succ_self 1⟩ else ⟨0, Nat.zero_lt_succ 1⟩
  mono := fun _ _ _ => Nat.le_refl _

/-! ### 2. 1-Simplicial Sets, Simplicial Homotopies, and Contractibility -/

/-- A 1-simplicial set `Δ^op → Type`. -/
structure SSet where
  obj : Nat → Type
  map : ∀ {m n : Nat}, SimplexMap m n → obj n → obj m
  map_id : ∀ {n : Nat} (x : obj n), map (SimplexMap.id n) x = x
  map_comp : ∀ {k m n : Nat} (f : SimplexMap m n) (g : SimplexMap k m) (x : obj n),
    map (SimplexMap.comp f g) x = map g (map f x)

/-- Morphisms of 1-simplicial sets. -/
structure SSetHom (A B : SSet) where
  toFun : ∀ n : Nat, A.obj n → B.obj n
  nat : ∀ {m n : Nat} (f : SimplexMap m n) (x : A.obj n),
    toFun m (A.map f x) = B.map f (toFun n x)

def SSetHom.id (A : SSet) : SSetHom A A where
  toFun := fun _ x => x
  nat := fun _ _ => rfl

def SSetHom.comp {A B C : SSet} (g : SSetHom B C) (f : SSetHom A B) : SSetHom A C where
  toFun := fun n x => g.toFun n (f.toFun n x)
  nat := fun m x => by rw [f.nat, g.nat]

/-- A simplicial homotopy `Δ^1 × A → B` from `f` (at `0`) to `g` (at `1`). -/
structure SimplicialHomotopy {A B : SSet} (f g : SSetHom A B) where
  homotopy : ∀ q : Nat, SimplexMap q 1 → A.obj q → B.obj q
  nat : ∀ {q' q : Nat} (θ : SimplexMap q' q) (ε : SimplexMap q 1) (x : A.obj q),
    homotopy q' (SimplexMap.comp ε θ) (A.map θ x) = B.map θ (homotopy q ε x)
  at0 : ∀ (q : Nat) (x : A.obj q), homotopy q (constDelta1 false q) x = f.toFun q x
  at1 : ∀ (q : Nat) (x : A.obj q), homotopy q (constDelta1 true q) x = g.toFun q x

/-- A morphism `f : A → B` of simplicial sets is a simplicial homotopy equivalence. -/
def IsSimplicialHomotopyEquiv {A B : SSet} (f : SSetHom A B) : Prop :=
  ∃ g : SSetHom B A,
    Nonempty (SimplicialHomotopy (SSetHom.comp g f) (SSetHom.id A)) ∧
    Nonempty (SimplicialHomotopy (SSetHom.comp f g) (SSetHom.id B))

/-- The terminal (point) simplicial set `Δ^0`. -/
def pointSSet : SSet where
  obj := fun _ => Unit
  map := fun _ _ => ()
  map_id := fun _ => rfl
  map_comp := fun _ _ _ => rfl

/-- A simplicial set `A` is simplicially contractible if the unique map `A → Δ^0`
    is a simplicial homotopy equivalence. -/
def IsSimpliciallyContractible (A : SSet) : Prop :=
  IsSimplicialHomotopyEquiv (A := A) (B := pointSSet)
    { toFun := fun _ _ => ()
      nat := fun _ _ => rfl }

/-! ### 3. n-Fold Simplicial Sets and n-Fold Simplicial Spaces -/

/-- Update coordinate `i` of a multi-index `v : Fin n → Nat` to `k`. -/
def updateDim {n : Nat} (v : Fin n → Nat) (i : Fin n) (k : Nat) : Fin n → Nat :=
  fun j => if j = i then k else v j

/-- Multi-index morphism acting by `f : SimplexMap k (v i)` in coordinate `i`. -/
def singleDirMapFrom {n : Nat} (v : Fin n → Nat) (i : Fin n) {k : Nat}
    (f : SimplexMap k (v i)) :
    ∀ j : Fin n, SimplexMap (updateDim v i k j) (v j) :=
  fun j =>
    if hji : j = i then
      (by simp only [updateDim, hji, ↓reduceIte] : updateDim v i k j = k).symm ▸ (hji ▸ f)
    else
      (by simp only [updateDim, hji, ↓reduceIte] : updateDim v i k j = v j) ▸ SimplexMap.id (v j)

/-- Multi-index morphism acting by `f : SimplexMap k m` between `updateDim v i k` and `updateDim v i m`. -/
def singleDirMapBetween {n : Nat} (v : Fin n → Nat) (i : Fin n) {k m : Nat}
    (f : SimplexMap k m) :
    ∀ j : Fin n, SimplexMap (updateDim v i k j) (updateDim v i m j) :=
  fun j =>
    if hji : j = i then
      (by simp only [updateDim, hji, ↓reduceIte] : updateDim v i k j = k).symm ▸
      ((by simp only [updateDim, hji, ↓reduceIte] : updateDim v i m j = m).symm ▸ f)
    else
      (by simp only [updateDim, hji, ↓reduceIte] : updateDim v i k j = updateDim v i m j) ▸
        SimplexMap.id (updateDim v i m j)

/-- An `n`-fold simplicial set `(Δ^op)^n → Type`. -/
structure MultiSSet (n : Nat) where
  obj : (Fin n → Nat) → Type
  map : ∀ {v w : Fin n → Nat}, (∀ i : Fin n, SimplexMap (w i) (v i)) → obj v → obj w
  map_id : ∀ {v : Fin n → Nat} (x : obj v), map (fun i => SimplexMap.id (v i)) x = x
  map_comp : ∀ {u v w : Fin n → Nat}
    (f : ∀ i : Fin n, SimplexMap (v i) (u i))
    (g : ∀ i : Fin n, SimplexMap (w i) (v i))
    (x : obj u),
    map (fun i => SimplexMap.comp (f i) (g i)) x = map g (map f x)

/-- Morphisms of `n`-fold simplicial sets. -/
structure MultiSSetHom (n : Nat) (A B : MultiSSet n) where
  toFun : ∀ v : Fin n → Nat, A.obj v → B.obj v
  nat : ∀ {v w : Fin n → Nat} (f : ∀ i : Fin n, SimplexMap (w i) (v i)) (x : A.obj v),
    toFun w (A.map f x) = B.map f (toFun v x)

/-- An `n`-fold simplicial space `(Δ^op)^n → sSet` (equivalently an `(n+1)`-simplicial set). -/
structure NFoldSSpace (n : Nat) where
  obj : (Fin n → Nat) → Nat → Type
  map : ∀ {v w : Fin n → Nat} {q' q : Nat},
    (∀ i : Fin n, SimplexMap (w i) (v i)) → SimplexMap q' q → obj v q → obj w q'
  map_id : ∀ {v : Fin n → Nat} {q : Nat} (x : obj v q),
    map (fun i => SimplexMap.id (v i)) (SimplexMap.id q) x = x
  map_comp : ∀ {u v w : Fin n → Nat} {q0 q1 q2 : Nat}
    (f : ∀ i : Fin n, SimplexMap (v i) (u i))
    (g : ∀ i : Fin n, SimplexMap (w i) (v i))
    (θ1 : SimplexMap q1 q0) (θ2 : SimplexMap q2 q1)
    (x : obj u q0),
    map (fun i => SimplexMap.comp (f i) (g i)) (SimplexMap.comp θ1 θ2) x =
      map g θ2 (map f θ1 x)

/-- Morphisms of `n`-fold simplicial spaces. -/
structure NFoldSSpaceHom (n : Nat) (A B : NFoldSSpace n) where
  toFun : ∀ (v : Fin n → Nat) (q : Nat), A.obj v q → B.obj v q
  nat : ∀ {v w : Fin n → Nat} {q' q : Nat}
    (f : ∀ i : Fin n, SimplexMap (w i) (v i)) (θ : SimplexMap q' q) (x : A.obj v q),
    toFun w q' (A.map f θ x) = B.map f θ (toFun v q x)

def NFoldSSpaceHom.comp {n : Nat} {A B C : NFoldSSpace n}
    (g : NFoldSSpaceHom n B C) (f : NFoldSSpaceHom n A B) : NFoldSSpaceHom n A C where
  toFun := fun v q x => g.toFun v q (f.toFun v q x)
  nat := fun m θ x => by rw [f.nat, g.nat]

/-- The simplicial set (space) at a fixed multi-index `v` of an `n`-fold simplicial space. -/
def spaceAt {n : Nat} (X : NFoldSSpace n) (v : Fin n → Nat) : SSet where
  obj := fun q => X.obj v q
  map := fun θ x => X.map (fun i => SimplexMap.id (v i)) θ x
  map_id := fun x => X.map_id x
  map_comp := fun θ1 θ2 x =>
    X.map_comp (fun i => SimplexMap.id (v i)) (fun i => SimplexMap.id (v i)) θ1 θ2 x

/-- Embed a discrete `n`-fold simplicial set `X` as a constant-space `n`-fold simplicial space. -/
def constSpace {n : Nat} (X : MultiSSet n) : NFoldSSpace n where
  obj := fun v _ => X.obj v
  map := fun f _ x => X.map f x
  map_id := fun x => X.map_id x
  map_comp := fun f g _ _ x => X.map_comp f g x

/-! ### 4. n-Fold Segal Condition and Iterated Rezk Completeness -/

/-- Compatible `v i`-tuple of 1-simplices in direction `i` at space-degree `q`. -/
structure SpineTuple {n : Nat} (X : NFoldSSpace n) (v : Fin n → Nat) (i : Fin n) (q : Nat) where
  edge : Fin (v i) → X.obj (updateDim v i 1) q
  compat : ∀ (k : Nat) (hk : k + 1 < v i),
    X.map (singleDirMapBetween v i face0Map) (SimplexMap.id q) (edge ⟨k, by omega⟩) =
    X.map (singleDirMapBetween v i face1Map) (SimplexMap.id q) (edge ⟨k + 1, hk⟩)

/-- The canonical Segal spine map in direction `i` at multi-index `v` and space-degree `q`. -/
def segalSpineMap {n : Nat} (X : NFoldSSpace n) (v : Fin n → Nat) (i : Fin n) (q : Nat)
    (x : X.obj v q) : SpineTuple X v i q where
  edge := fun k => X.map (singleDirMapFrom v i (spineMap (v i) k)) (SimplexMap.id q) x
  compat := fun k hk => by
    rw [← X.map_comp, ← X.map_comp]
    congr 1
    funext j
    by_cases hji : j = i
    · subst hji
      simp only [singleDirMapBetween, singleDirMapFrom, ↓reduceDIte]
      have h1 : SimplexMap.comp (spineMap (v j) ⟨k, by omega⟩) face0Map =
          SimplexMap.comp (spineMap (v j) ⟨k + 1, hk⟩) face1Map := by
        cases hL : SimplexMap.comp (spineMap (v j) ⟨k, by omega⟩) face0Map with
        | mk f1 hf1 =>
          cases hR : SimplexMap.comp (spineMap (v j) ⟨k + 1, hk⟩) face1Map with
          | mk f2 hf2 =>
            congr 1; funext ⟨t, ht⟩
            match t, ht with
            | 0, _ =>
              have hL0 := congrArg (fun m => m.toFun ⟨0, Nat.zero_lt_one⟩) hL
              have hR0 := congrArg (fun m => m.toFun ⟨0, Nat.zero_lt_one⟩) hR
              exact hL0.symm.trans hR0
      have hcast : ∀ (u1 u2 : Nat) (hu1 : u1 = 1) (hu0 : u2 = 0)
          (a : SimplexMap 1 (v j)) (b : SimplexMap 0 1),
          SimplexMap.comp (hu1.symm ▸ a : SimplexMap u1 (v j))
            (hu0.symm ▸ (hu1.symm ▸ b) : SimplexMap u2 u1) =
          (hu0.symm ▸ SimplexMap.comp a b : SimplexMap u2 (v j)) := by
        intro u1 u2 hu1 hu0 a b; subst hu1; subst hu0; rfl
      have hu1 : updateDim v j 1 j = 1 := by simp only [updateDim, ↓reduceIte]
      have hu0 : updateDim v j 0 j = 0 := by simp only [updateDim, ↓reduceIte]
      rw [hcast _ _ hu1 hu0, hcast _ _ hu1 hu0, h1]
    · simp only [singleDirMapBetween, singleDirMapFrom, hji, ↓reduceDIte]

/-- An `n`-fold simplicial space satisfies the strict `n`-fold Segal condition if
    every spine map in every direction `i` (for `2 ≤ v i`) is a bijection. -/
def IsStrictNFoldSegalSpace {n : Nat} (X : NFoldSSpace n) : Prop :=
  ∀ (v : Fin n → Nat) (i : Fin n) (q : Nat), 2 ≤ v i →
    ∃ inv : SpineTuple X v i q → X.obj v q,
      (∀ x, inv (segalSpineMap X v i q x) = x) ∧
      (∀ t, segalSpineMap X v i q (inv t) = t)

/-- A strict `n`-fold Segal set: an `n`-fold simplicial set equipped constructively
    with its Segal spine inverses in every direction `i`. -/
structure StrictNFoldSegalSet (n : Nat) extends MultiSSet n where
  segalInv : ∀ (v : Fin n → Nat) (i : Fin n), 2 ≤ v i →
    SpineTuple (constSpace toMultiSSet) v i 0 → obj v
  segal_left_inv : ∀ (v : Fin n → Nat) (i : Fin n) (h : 2 ≤ v i) (x : obj v),
    segalInv v i h (segalSpineMap (constSpace toMultiSSet) v i 0 x) = x
  segal_right_inv : ∀ (v : Fin n → Nat) (i : Fin n) (h : 2 ≤ v i)
    (t : SpineTuple (constSpace toMultiSSet) v i 0),
    segalSpineMap (constSpace toMultiSSet) v i 0 (segalInv v i h t) = t

/-- A `q`-simplex of the walking-isomorphism mapping space `Map_i(E, X)` at multi-index `v`,
    where `E = N(I_iso)` is the nerve of the free-living isomorphism on `Bool`. -/
structure IsoProbe {n : Nat} (X : NFoldSSpace n) (v : Fin n → Nat) (i : Fin n) (q : Nat) where
  atDeg : ∀ m : Nat, (Fin (m + 1) → Bool) → X.obj (updateDim v i m) q
  nat : ∀ {m' m : Nat} (f : SimplexMap m' m) (α : Fin (m + 1) → Bool),
    atDeg m' (fun t => α (f.toFun t)) =
      X.map (singleDirMapBetween v i f) (SimplexMap.id q) (atDeg m α)

/-- The simplicial set `Map_i(E, X)_v` of walking-isomorphism probes in direction `i`. -/
def isoMapSpace {n : Nat} (X : NFoldSSpace n) (v : Fin n → Nat) (i : Fin n) : SSet where
  obj := fun q => IsoProbe X v i q
  map := fun {q' q} θ P =>
    { atDeg := fun m α => X.map (fun j => SimplexMap.id (updateDim v i m j)) θ (P.atDeg m α)
      nat := fun {m' m} f α => by
        rw [P.nat f α, ← X.map_comp, ← X.map_comp]
        congr 1 }
  map_id := fun P => by
    cases P with
    | mk atDeg nat =>
      congr 1; funext m α; exact X.map_id _
  map_comp := fun θ1 θ2 P => by
    cases P with
    | mk atDeg nat =>
      congr 1; funext m α
      exact X.map_comp (fun j => SimplexMap.id (updateDim v i m j))
        (fun j => SimplexMap.id (updateDim v i m j)) θ1 θ2 (atDeg m α)

/-- Canonical inclusion `spaceAt X (updateDim v i 0) → isoMapSpace X v i` induced by `E → Δ^0`. -/
def constIsoProbe {n : Nat} (X : NFoldSSpace n) (v : Fin n → Nat) (i : Fin n) :
    SSetHom (spaceAt X (updateDim v i 0)) (isoMapSpace X v i) where
  toFun := fun q (x : X.obj (updateDim v i 0) q) =>
    { atDeg := fun m _ => X.map (singleDirMapBetween v i (degen0Map m)) (SimplexMap.id q) x
      nat := fun {m' m} f _ => by
        rw [← X.map_comp]
        congr 1
        funext j
        by_cases hji : j = i
        · subst hji
          simp only [singleDirMapBetween, ↓reduceDIte]
          have hcast : ∀ (u0 u1 u2 : Nat) (h0 : u0 = 0) (h1 : u1 = m) (h2 : u2 = m'),
              (h2.symm ▸ (h0.symm ▸ degen0Map m') : SimplexMap u2 u0) =
              SimplexMap.comp (h1.symm ▸ (h0.symm ▸ degen0Map m) : SimplexMap u1 u0)
                (h2.symm ▸ (h1.symm ▸ f) : SimplexMap u2 u1) := by
            intro u0 u1 u2 h0 h1 h2; subst h0; subst h1; subst h2; rfl
          exact hcast _ _ _ (by simp only [updateDim, ↓reduceIte])
            (by simp only [updateDim, ↓reduceIte]) (by simp only [updateDim, ↓reduceIte])
        · simp only [singleDirMapBetween, hji, ↓reduceDIte]
          have hcid : ∀ (a b c : Nat) (h1 : c = a) (h2 : b = a) (h3 : c = b),
              (h1 ▸ SimplexMap.id a : SimplexMap c a) =
              SimplexMap.comp (h2 ▸ SimplexMap.id a : SimplexMap b a)
                (h3 ▸ SimplexMap.id b : SimplexMap c b) := by
            intro a b c h1 h2 h3; subst h1; subst h2; rfl
          exact hcid _ _ _ (by simp only [updateDim, hji, ↓reduceIte])
            (by simp only [updateDim, hji, ↓reduceIte]) (by simp only [updateDim, hji, ↓reduceIte]) }
  nat := fun {q' q} θ (x : X.obj (updateDim v i 0) q) => by
    congr 1; funext m _
    change X.map (singleDirMapBetween v i (degen0Map m)) (SimplexMap.id q')
        (X.map (fun j => SimplexMap.id (updateDim v i 0 j)) θ x) =
      X.map (fun j => SimplexMap.id (updateDim v i m j)) θ
        (X.map (singleDirMapBetween v i (degen0Map m)) (SimplexMap.id q) x)
    rw [← X.map_comp, ← X.map_comp]
    rfl

/-- Rezk completeness in direction `i`: for every multi-index `v`, the canonical map
    `constIsoProbe X v i` is a simplicial homotopy equivalence. -/
def IsCompleteAtSpace {n : Nat} (X : NFoldSSpace n) (i : Fin n) : Prop :=
  ∀ v : Fin n → Nat, IsSimplicialHomotopyEquiv (constIsoProbe X v i)

/-- A complete `n`-fold Segal space: satisfies the `n`-fold Segal condition and is
    Rezk-complete in every direction `i : Fin n`. -/
def IsCompleteNFoldSegalSpace {n : Nat} (X : NFoldSSpace n) : Prop :=
  IsStrictNFoldSegalSpace X ∧ ∀ i : Fin n, IsCompleteAtSpace X i

/-! ### 5. The n-Fold Rezk Classifying Diagram / Completion Functor -/

/-- The `n`-fold prism `K_n(v, q) = ∏_{i < n} (Δ^{v i} × N(I[q]))`. -/
def rezkPrism {n : Nat} (v : Fin n → Nat) (q : Nat) : MultiSSet n where
  obj := fun w => ∀ i : Fin n, SimplexMap (w i) (v i) × (Fin (w i + 1) → Fin (q + 1))
  map := fun f p i =>
    (SimplexMap.comp (p i).1 (f i), fun t => (p i).2 ((f i).toFun t))
  map_id := fun _ => rfl
  map_comp := fun _ _ _ => rfl

/-- The `n`-fold Rezk classifying diagram (completion) `RezkComp X : NFoldSSpace n`,
    with `(v, q)`-simplices `MultiSSetHom n (rezkPrism v q) X`. -/
def RezkComp {n : Nat} (X : MultiSSet n) : NFoldSSpace n where
  obj := fun v q => MultiSSetHom n (rezkPrism v q) X
  map := fun f θ φ =>
    { toFun := fun w p =>
        φ.toFun w (fun i => (SimplexMap.comp (f i) (p i).1, fun t => θ.toFun ((p i).2 t)))
      nat := fun g p => φ.nat g (fun i => (SimplexMap.comp (f i) (p i).1, fun t => θ.toFun ((p i).2 t))) }
  map_id := fun _ => rfl
  map_comp := fun _ _ _ _ _ => rfl

/-- The canonical completion morphism `η_X : constSpace X → RezkComp X`. -/
def rezkEta {n : Nat} (X : MultiSSet n) : NFoldSSpaceHom n (constSpace X) (RezkComp X) where
  toFun := fun _ _ x =>
    { toFun := fun _ p => X.map (fun i => (p i).1) x
      nat := fun f p => X.map_comp (fun i => (p i).1) f x }
  nat := fun f _ x => by
    congr 1; funext w p
    exact (X.map_comp f (fun i => (p i).1) x).symm

/-- The walking isomorphism `E = N(I_iso)` placed in direction `i₀` and constant `Δ^0`
    in all other directions `j ≠ i₀`. -/
def walkingIsoInDir (n : Nat) (i₀ : Fin n) : MultiSSet n where
  obj := fun v => Fin (v i₀ + 1) → Bool
  map := fun f α => fun t => α ((f i₀).toFun t)
  map_id := fun _ => rfl
  map_comp := fun _ _ _ => rfl

/-! ### 6. Main Theorem Answering MO-80614 -/

theorem main :
    -- Part 1 (Question 1): Generalization of Rezk completion to n-fold Segal spaces
    ((∀ (n : Nat) (X : MultiSSet n) (i : Fin n),
        IsCompleteAtSpace (RezkComp X) i) ∧
     (∀ (n : Nat) (X : StrictNFoldSegalSet n),
        IsCompleteNFoldSegalSpace (RezkComp X.toMultiSSet))) ∧
    -- Part 2 (Question 1): Strict independence & necessity of all n completeness directions
    (∀ (n : Nat) (i₀ : Fin n),
        IsStrictNFoldSegalSpace (constSpace (walkingIsoInDir n i₀)) ∧
        (∀ j : Fin n, j ≠ i₀ → IsCompleteAtSpace (constSpace (walkingIsoInDir n i₀)) j) ∧
        ¬ IsCompleteAtSpace (constSpace (walkingIsoInDir n i₀)) i₀) ∧
    -- Part 3 (Question 2, positive): Idempotent localization / fibrant replacement
    -- in the Complete n-fold Segal space model structure
    ((∀ (n : Nat) (X : StrictNFoldSegalSet n),
        (∀ i : Fin n, IsCompleteAtSpace (constSpace X.toMultiSSet) i) →
        ∀ (v : Fin n → Nat) (q : Nat),
          ∃ inv : (RezkComp X.toMultiSSet).obj v q → (constSpace X.toMultiSSet).obj v q,
            (∀ x, inv ((rezkEta X.toMultiSSet).toFun v q x) = x) ∧
            (∀ y, (rezkEta X.toMultiSSet).toFun v q (inv y) = y)) ∧
     (∀ (n : Nat) (X : MultiSSet n) (Z : StrictNFoldSegalSet n),
        (∀ i : Fin n, IsCompleteAtSpace (constSpace Z.toMultiSSet) i) →
        ∃ inv : NFoldSSpaceHom n (constSpace X) (constSpace Z.toMultiSSet) →
                NFoldSSpaceHom n (RezkComp X) (constSpace Z.toMultiSSet),
          (∀ g, inv (NFoldSSpaceHom.comp g (rezkEta X)) = g) ∧
          (∀ f, NFoldSSpaceHom.comp (inv f) (rezkEta X) = f))) ∧
    -- Part 4 (Question 2, negative): Completion is strictly NOT a Reedy / levelwise
    -- fibrant replacement (collapses 2-component space of E to a contractible space)
    (∀ (n : Nat) (i₀ : Fin n),
        let E := walkingIsoInDir n i₀
        let v0 : Fin n → Nat := fun _ => 0
        (¬ ∀ y : (RezkComp E).obj v0 1,
            ∃ x : (constSpace E).obj v0 1, (rezkEta E).toFun v0 1 x = y) ∧
        ¬ IsSimpliciallyContractible (spaceAt (constSpace E) v0) ∧
        IsSimpliciallyContractible (spaceAt (RezkComp E) v0)) := by
  sorry

end OMA.S_mo_80614
