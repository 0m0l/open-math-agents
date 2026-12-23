import Mathlib.Init

/-!
# MathOverflow 168584: Free Loop Space of BG as Adjoint Quotient in Simplicial Sets

This file formalizes the simplicial-set identification of the free loop space
`L(BG) = Map(S^1, BG)` with the homotopy adjoint quotient `G //^{ad} G` (the nerve of
the conjugation action groupoid of `G`), answering how to remove the fixed basepoint
in the simplicial models of `S^1` (Loday) and `BG` (Weibel, Example 8.1.7).

We formulate a four-part theorem `OMA.S_mo_168584.main`:
1. Simplicial models of `S^1` and `BG`, their exact face/degeneracy formulas, and the
   canonical bijection `Hom_{sSet}(S^1, BG) ≃ G` (recovering `pi_1(BG) ≃ G`).
2. For every group `G`, an exact isomorphism of simplicial sets
   `Map(S^1, BG) ≅ G //^{ad} G` together with the explicit conjugation-action face and
   degeneracy formulas on `G //^{ad} G`.
3. Forgetting the basepoint: two 0-simplices of `Map(S^1, BG)` are connected by a
   simplicial 1-homotopy `Delta^1 x S^1 -> BG` if and only if their loop elements are
   conjugate in `G`, inducing `pi_0(Map(S^1, BG)) ≃ G / Conj(G)`, while the simplicial
   self-homotopies at a loop `x` are in canonical bijection with the centralizer `C_G(x)`.
4. A concrete non-abelian witness `G = S_3` (order 6) showing that `Map(S^1, BS_3)` has
   6 distinct 0-simplices, admits distinct freely homotopic 0-simplices, and has
   `pi_0(Map(S^1, BS_3)) ≃ Fin 3`.
-/

namespace OMA.S_mo_168584

/-- A group from first principles. -/
structure Grp where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c : Carrier, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : Carrier, mul one a = a
  mul_one : ∀ a : Carrier, mul a one = a
  inv_mul : ∀ a : Carrier, mul (inv a) a = one
  mul_inv : ∀ a : Carrier, mul a (inv a) = one

/-- Morphisms in the simplex category `Delta`: order-preserving maps `[m] -> [n]`. -/
structure SimplexHom (m n : Nat) where
  toFun : Fin (m + 1) → Fin (n + 1)
  mono : ∀ i j : Fin (m + 1), i.val ≤ j.val → (toFun i).val ≤ (toFun j).val

/-- Identity morphism in `Delta`. -/
def SimplexHom.id (n : Nat) : SimplexHom n n where
  toFun := fun i => i
  mono := fun _ _ h => h

/-- Composition in `Delta`: `(g.comp f)(i) = g(f(i))`. -/
def SimplexHom.comp {k m n : Nat} (g : SimplexHom m n) (f : SimplexHom k m) :
    SimplexHom k n where
  toFun := fun i => g.toFun (f.toFun i)
  mono := fun i j h => g.mono (f.toFun i) (f.toFun j) (f.mono i j h)

/-- The `i`-th coface map `delta_i : [n] -> [n+1]` skipping index `i`. -/
def coface {n : Nat} (i : Fin (n + 2)) : SimplexHom n (n + 1) where
  toFun := fun j =>
    if h : j.val < i.val then
      ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self (n + 1))⟩
    else
      ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
  mono := fun j1 j2 h12 => by
    split <;> split <;> dsimp only <;> omega

/-- The `i`-th codegeneracy map `sigma_i : [n+1] -> [n]` repeating index `i`. -/
def codeg {n : Nat} (i : Fin (n + 1)) : SimplexHom (n + 1) n where
  toFun := fun j =>
    if h : j.val ≤ i.val then
      ⟨j.val, Nat.lt_of_le_of_lt h i.isLt⟩
    else
      ⟨j.val - 1, by omega⟩
  mono := fun j1 j2 h12 => by
    split <;> split <;> dsimp only <;> omega

/-- A simplicial set as a contravariant functor `Delta^op -> Set`. -/
structure SSet where
  obj : Nat → Type
  map : ∀ {m n : Nat}, SimplexHom m n → obj n → obj m
  map_id : ∀ {n : Nat} (x : obj n), map (SimplexHom.id n) x = x
  map_comp : ∀ {k m n : Nat} (f : SimplexHom k m) (g : SimplexHom m n) (x : obj n),
    map (SimplexHom.comp g f) x = map f (map g x)

/-- A simplicial set structure on a prescribed graded type `Obj : Nat -> Type`. -/
structure SSetOn (Obj : Nat → Type) where
  map : ∀ {m n : Nat}, SimplexHom m n → Obj n → Obj m
  map_id : ∀ {n : Nat} (x : Obj n), map (SimplexHom.id n) x = x
  map_comp : ∀ {k m n : Nat} (f : SimplexHom k m) (g : SimplexHom m n) (x : Obj n),
    map (SimplexHom.comp g f) x = map f (map g x)

/-- Convert an `SSetOn Obj` into an `SSet` with `obj = Obj` definitionally. -/
def SSetOn.toSSet {Obj : Nat → Type} (X : SSetOn Obj) : SSet where
  obj := Obj
  map := X.map
  map_id := X.map_id
  map_comp := X.map_comp

/-- The `i`-th face map `d_i : X_{n+1} -> X_n`. -/
def SSet.face (X : SSet) {n : Nat} (i : Fin (n + 2)) (x : X.obj (n + 1)) : X.obj n :=
  X.map (coface i) x

/-- The `i`-th degeneracy map `s_i : X_n -> X_{n+1}`. -/
def SSet.deg (X : SSet) {n : Nat} (i : Fin (n + 1)) (x : X.obj n) : X.obj (n + 1) :=
  X.map (codeg i) x

/-- A morphism of simplicial sets (natural transformation). -/
structure SSetHom (X Y : SSet) where
  toFun : ∀ n : Nat, X.obj n → Y.obj n
  naturality : ∀ {m n : Nat} (f : SimplexHom m n) (x : X.obj n),
    toFun m (X.map f x) = Y.map f (toFun n x)

/-- An isomorphism of simplicial sets. -/
structure SSetIso (X Y : SSet) where
  toHom : SSetHom X Y
  invHom : SSetHom Y X
  left_inv : ∀ (n : Nat) (x : X.obj n), invHom.toFun n (toHom.toFun n x) = x
  right_inv : ∀ (n : Nat) (y : Y.obj n), toHom.toFun n (invHom.toFun n y) = y

/-- Explicit bijection between two types. -/
structure Bij (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a : α, invFun (toFun a) = a
  right_inv : ∀ b : β, toFun (invFun b) = b

/-- Standard `n`-simplex `Delta^n`. -/
def deltaSimplex (n : Nat) : SSet where
  obj := fun m => SimplexHom m n
  map := fun f g => SimplexHom.comp g f
  map_id := fun _ => rfl
  map_comp := fun _ _ _ => rfl

/-- Product of two simplicial sets. -/
def prodSSet (X Y : SSet) : SSet where
  obj := fun n => X.obj n × Y.obj n
  map := fun f p => (X.map f p.1, Y.map f p.2)
  map_id := fun p => by rw [X.map_id, Y.map_id]
  map_comp := fun f g p => by rw [X.map_comp, Y.map_comp]

/-- Simplicial mapping space (internal hom) `Map(X, Y)_n = Hom_{sSet}(Delta^n x X, Y)`. -/
def mapSSet (X Y : SSet) : SSet where
  obj := fun n => SSetHom (prodSSet (deltaSimplex n) X) Y
  map := fun f F =>
    { toFun := fun k p => F.toFun k (SimplexHom.comp f p.1, p.2)
      naturality := fun g p => F.naturality g (SimplexHom.comp f p.1, p.2) }
  map_id := fun _ => rfl
  map_comp := fun _ _ _ => rfl

/-- Count how many `j : Fin (m+1)` satisfy `(f j).val < k`. -/
def countBelow {m n : Nat} (f : SimplexHom m n) (k : Nat) : Nat :=
  let rec go : Nat → Nat
    | 0 => 0
    | r + 1 =>
        if h : r < m + 1 then
          go r + (if (f.toFun ⟨r, h⟩).val < k then 1 else 0)
        else
          go r
  go (m + 1)

/-- Action of a simplicial operator on Loday's minimal circle `S^1_n = Fin (n+1)`,
where `0` is the basepoint `s_0^n(*)` and `1 <= k <= n` represents
`s_{n-1}...hat(s_{k-1})...s_0(tau)`. -/
def circleMap {m n : Nat} (f : SimplexHom m n) (k : Fin (n + 1)) : Fin (m + 1) :=
  if k.val = 0 then
    ⟨0, Nat.zero_lt_succ m⟩
  else
    let c := countBelow f k.val
    if h : c < m + 1 then ⟨c, h⟩ else ⟨0, Nat.zero_lt_succ m⟩

/-- Ordered product `g_{a+1} * ... * g_b` in a group `G` for `g : Fin n -> G`. -/
def segProd (G : Grp) {n : Nat} (g : Fin n → G.Carrier) (a b : Nat) : G.Carrier :=
  if _ : a < b then
    match b with
    | 0 => G.one
    | b' + 1 =>
        if hb : b' < n then
          G.mul (segProd G g a b') (g ⟨b', hb⟩)
        else
          segProd G g a b'
  else
    G.one

/-- Conjugation relation `x ~ y` in `G`: `∃ h, h^{-1} x h = y`. -/
def ConjRel (G : Grp) (x y : G.Carrier) : Prop :=
  ∃ h : G.Carrier, G.mul (G.mul (G.inv h) x) h = y

/-- Two 0-simplices of a simplicial set `X` are connected by a 1-simplex (simplicial 1-homotopy). -/
def SimplicialHomotopic (X : SSet) (u v : X.obj 0) : Prop :=
  ∃ e : X.obj 1, X.face ⟨1, Nat.lt_succ_self 1⟩ e = u ∧ X.face ⟨0, Nat.zero_lt_succ 1⟩ e = v

/-- Main theorem for MathOverflow 168584:
Simplicial-set construction of the free loop space `L(BG) = Map(S^1, BG)` and its exact
simplicial isomorphism with the homotopy adjoint quotient `G //^{ad} G`. -/
theorem main :
    ∃ (circleS : SSetOn (fun n => Fin (n + 1)))
      (classifyingS : ∀ G : Grp, SSetOn (fun n => Fin n → G.Carrier))
      (adjQuotS : ∀ G : Grp, SSetOn (fun n => G.Carrier × (Fin n → G.Carrier))),
      -- Part 1: Loday's S^1, Weibel's BG (Example 8.1.7), and Hom_{sSet}(S^1, BG) ≃ G.
      ((∀ {m n : Nat} (f : SimplexHom m n) (k : Fin (n + 1)),
          circleS.map f k = circleMap f k) ∧
        circleS.toSSet.face ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩ = ⟨0, Nat.zero_lt_one⟩ ∧
        circleS.toSSet.face ⟨1, Nat.lt_succ_self 1⟩ ⟨1, Nat.lt_succ_self 1⟩ = ⟨0, Nat.zero_lt_one⟩ ∧
        (∀ (G : Grp) {m n : Nat} (f : SimplexHom m n) (g : Fin n → G.Carrier) (j : Fin m),
          (classifyingS G).map f g j =
            segProd G g (f.toFun ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val
                        (f.toFun ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).val) ∧
        (∀ (G : Grp) (n : Nat) (g : Fin (n + 1) → G.Carrier),
          (∀ j : Fin n,
            (classifyingS G).toSSet.face ⟨0, Nat.zero_lt_succ (n + 1)⟩ g j =
              g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) ∧
          (∀ j : Fin n,
            (classifyingS G).toSSet.face ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ g j =
              g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ∧
          (∀ (i : Fin (n + 2)) (_ : 0 < i.val) (_ : i.val < n + 1) (j : Fin n),
            (classifyingS G).toSSet.face i g j =
              if j.val + 1 = i.val then
                G.mul (g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
                      (g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
              else if j.val < i.val then
                g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
              else
                g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) ∧
        (∀ (G : Grp) (n : Nat) (i : Fin (n + 1)) (g : Fin n → G.Carrier) (j : Fin (n + 1)),
          (classifyingS G).toSSet.deg i g j =
            if hlt : j.val < i.val then
              g ⟨j.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ i.isLt)⟩
            else if heq : j.val = i.val then
              G.one
            else
              g ⟨j.val - 1, by omega⟩) ∧
        (∀ G : Grp,
          ∃ e : Bij (SSetHom circleS.toSSet (classifyingS G).toSSet) G.Carrier,
            ∀ F : SSetHom circleS.toSSet (classifyingS G).toSSet,
              e.toFun F = F.toFun 1 ⟨1, Nat.lt_succ_self 1⟩ ⟨0, Nat.zero_lt_one⟩)) ∧
      -- Part 2: Exact simplicial set isomorphism L(BG) = Map(S^1, BG) ≅ G //^{ad} G
      -- and explicit conjugation action-groupoid face/degeneracy formulas.
      (∀ G : Grp,
        (∀ (n : Nat) (x : G.Carrier) (h : Fin (n + 1) → G.Carrier),
          (adjQuotS G).toSSet.face ⟨0, Nat.zero_lt_succ (n + 1)⟩ (x, h) =
            (G.mul (G.mul (G.inv (h ⟨0, Nat.zero_lt_succ n⟩)) x) (h ⟨0, Nat.zero_lt_succ n⟩),
             (classifyingS G).toSSet.face ⟨0, Nat.zero_lt_succ (n + 1)⟩ h)) ∧
        (∀ (n : Nat) (i : Fin (n + 2)) (_ : 0 < i.val) (x : G.Carrier) (h : Fin (n + 1) → G.Carrier),
          (adjQuotS G).toSSet.face i (x, h) =
            (x, (classifyingS G).toSSet.face i h)) ∧
        (∀ (n : Nat) (i : Fin (n + 1)) (x : G.Carrier) (h : Fin n → G.Carrier),
          (adjQuotS G).toSSet.deg i (x, h) =
            (x, (classifyingS G).toSSet.deg i h)) ∧
        Nonempty (SSetIso (mapSSet circleS.toSSet (classifyingS G).toSSet) (adjQuotS G).toSSet)) ∧
      -- Part 3: Forgetting the basepoint: pi_0(Map(S^1, BG)) ≃ G / Conj(G)
      -- and self-homotopy stabilizer at x is in canonical bijection with C_G(x).
      (∀ G : Grp,
        let LBG := mapSSet circleS.toSSet (classifyingS G).toSSet
        let ev0 : LBG.obj 0 → G.Carrier := fun F =>
          F.toFun 1 (SimplexHom.id 0 |> fun _ =>
            { toFun := fun _ => ⟨0, Nat.zero_lt_one⟩
              mono := fun _ _ _ => Nat.le_refl 0 },
            ⟨1, Nat.lt_succ_self 1⟩) ⟨0, Nat.zero_lt_one⟩
        (∀ F1 F2 : LBG.obj 0,
          SimplicialHomotopic LBG F1 F2 ↔ ConjRel G (ev0 F1) (ev0 F2)) ∧
        Nonempty (Bij (Quot (SimplicialHomotopic LBG)) (Quot (ConjRel G))) ∧
        (∀ F : LBG.obj 0,
          Nonempty (Bij
            { H : LBG.obj 1 //
              LBG.face ⟨1, Nat.lt_succ_self 1⟩ H = F ∧
              LBG.face ⟨0, Nat.zero_lt_succ 1⟩ H = F }
            { h : G.Carrier // G.mul (G.mul (G.inv h) (ev0 F)) h = ev0 F }))) ∧
      -- Part 4: Concrete non-abelian witness G = S_3 (order 6 -> 3 conjugacy classes).
      (∃ S3 : Grp,
        let LBS3 := mapSSet circleS.toSSet (classifyingS S3).toSSet
        Nonempty (Bij S3.Carrier (Fin 6)) ∧
        Nonempty (Bij (LBS3.obj 0) (Fin 6)) ∧
        (∃ F1 F2 : LBS3.obj 0, F1 ≠ F2 ∧ SimplicialHomotopic LBS3 F1 F2) ∧
        Nonempty (Bij (Quot (SimplicialHomotopic LBS3)) (Fin 3))) := by
  sorry

end OMA.S_mo_168584
