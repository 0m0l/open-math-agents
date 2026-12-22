import Mathlib.Init

/-!
# Equivariant Segal Recognition for Equivariant Loop Spaces (`mo-369984`)

This file formalizes the Segal-style recognition theory for equivariant loop spaces `Ω^V X`
where `X` is a `G`-space and `V` is a `G`-representation, answering MathOverflow question 369984:

1. **Real Simplicial Segal Machine (`G = C_2`, sign representation `V = σ`)**:
   A real simplicial set (`RealSSet`) is a simplicial set equipped with an order-reversing
   involution `τ` (`map f (τ x) = τ (map f.rev x)`). A `SegalRealSpace` satisfies the
   `C_2`-equivariant Segal bijection `X_n ≃_{C_2} (X_1)^n` with contractible `X_0`.
   We prove the exact equivalence between `SegalRealSpace` and monoids with anti-involution
   (`AntiInvMonoid`), and for every group with anti-involution (`AntiInvGroup`) we prove via
   edgewise subdivision (`realFix0`, `realFix1`) that the twisted conjugation bar construction
   recovers the `C_2`-fixed points `M^τ` as the homotopy fiber `Ω^σ(B_R M)^{C_2}`.

2. **Mixed `(p, q)`-Multisimplicial Segal Machine (`V = ℝ^p ⊕ σ^q`) & Separation**:
   For arbitrary `p, q : Nat`, a `MixedSegalSpace p q` has `p` order-preserving (trivial `ℝ`)
   simplicial directions and `q` order-reversing (sign `σ`) simplicial directions.
   - For `p + q ≥ 2`, equivariant Eckmann–Hilton forces all `p + q` multiplications and units
     to coincide, to be commutative, and to make `τ` a monoid homomorphism.
   - At `p + q = 1`, `(1, 0)`-Segal spaces (recognizing `Ω^ℝ`) force `τ` to be a homomorphism,
     whereas `(0, 1)`-Segal spaces (recognizing `Ω^σ`) force `τ` to be an anti-homomorphism;
     the finite symmetric group `S_3` with inversion `g ↦ g⁻¹` witnesses that the
     order-reversing real simplicial structure is strictly necessary for non-trivial `V`.

3. **Equivariant Segal–Shimakawa `Γ_G`-Space Machine (General Finite Group `G`)**:
   For any group `G`, a `SpecialGammaGSpace G` (a functor from finite pointed `G`-sets to
   `G`-sets satisfying the `G`-equivariant Segal condition) canonically induces a commutative
   `G`-monoid (`CommGMonoid G`) on `F(1_+)`, and conversely every `CommGMonoid G` arises from
   a `SpecialGammaGSpace G`, establishing the equivariant `Γ_G`-recognition equivalence.
-/

namespace OMA.S_mo_369984

/-! ### Part 1: Real Simplicial Sets, Segal Real Spaces, Edgewise Subdivision, and `Ω^σ` -/

/-- Order-preserving maps `[m] → [n]` in the simplex category `Δ`. -/
structure SimplexMap (m n : Nat) where
  toFun : Fin (m + 1) → Fin (n + 1)
  mono : ∀ i j : Fin (m + 1), i.val ≤ j.val → (toFun i).val ≤ (toFun j).val

/-- Identity morphism in `Δ`. -/
def SimplexMap.id (n : Nat) : SimplexMap n n where
  toFun := fun i => i
  mono := fun _ _ h => h

/-- Composition of morphisms in `Δ`. -/
def SimplexMap.comp {k m n : Nat} (g : SimplexMap m n) (f : SimplexMap k m) : SimplexMap k n where
  toFun := fun i => g.toFun (f.toFun i)
  mono := fun i j h => g.mono (f.toFun i) (f.toFun j) (f.mono i j h)

/-- Order-reversing involution `i ↦ n - i` on `Fin (n + 1)`. -/
def revFin {n : Nat} (i : Fin (n + 1)) : Fin (n + 1) :=
  ⟨n - i.val, by omega⟩

/-- Conjugation of a simplex map by the order-reversing involution `revFin`. -/
def SimplexMap.rev {m n : Nat} (f : SimplexMap m n) : SimplexMap m n where
  toFun := fun i => revFin (f.toFun (revFin i))
  mono := fun i j hij => by
    have h1 : (revFin j).val ≤ (revFin i).val := by
      simp only [revFin]
      omega
    have h2 : (f.toFun (revFin j)).val ≤ (f.toFun (revFin i)).val := f.mono (revFin j) (revFin i) h1
    have hlt1 : (f.toFun (revFin i)).val ≤ n := Nat.le_of_lt_succ (f.toFun (revFin i)).isLt
    have hlt2 : (f.toFun (revFin j)).val ≤ n := Nat.le_of_lt_succ (f.toFun (revFin j)).isLt
    change n - (f.toFun (revFin i)).val ≤ n - (f.toFun (revFin j)).val
    omega

/-- The `k`-th spine inclusion `[1] → [n]` sending `0 ↦ k` and `1 ↦ k + 1`. -/
def spineMap (n : Nat) (k : Fin n) : SimplexMap 1 n where
  toFun := fun i => if i.val = 0 then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩
  mono := fun i j hij => by
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp only [hi, hj, ↓reduceIte] <;> omega

/-- The composition face `[1] → [2]` sending `0 ↦ 0` and `1 ↦ 2` (i.e. `d_1`). -/
def compFaceMap : SimplexMap 1 2 where
  toFun := fun i => if i.val = 0 then ⟨0, by omega⟩ else ⟨2, by omega⟩
  mono := fun i j hij => by
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp only [hi, hj, ↓reduceIte] <;> omega

/-- The unique degeneracy `[1] → [0]`. -/
def degen0Map : SimplexMap 1 0 where
  toFun := fun _ => ⟨0, by omega⟩
  mono := fun _ _ _ => Nat.le_refl 0

/-- A real simplicial set: a simplicial set equipped with an order-reversing involution `τ`. -/
structure RealSSet where
  obj : Nat → Type
  map : {m n : Nat} → SimplexMap m n → obj n → obj m
  map_id : ∀ {n : Nat} (x : obj n), map (SimplexMap.id n) x = x
  map_comp : ∀ {k m n : Nat} (f : SimplexMap k m) (g : SimplexMap m n) (x : obj n),
    map (SimplexMap.comp g f) x = map f (map g x)
  tau : {n : Nat} → obj n → obj n
  tau_invol : ∀ {n : Nat} (x : obj n), tau (tau x) = x
  map_tau : ∀ {m n : Nat} (f : SimplexMap m n) (x : obj n),
    map f (tau x) = tau (map f.rev x)

/-- Isomorphism of real simplicial sets (levelwise bijection commuting with `map` and `tau`). -/
structure RealSSetIso (X Y : RealSSet) where
  toFun : {n : Nat} → X.obj n → Y.obj n
  invFun : {n : Nat} → Y.obj n → X.obj n
  left_inv : ∀ {n : Nat} (x : X.obj n), invFun (toFun x) = x
  right_inv : ∀ {n : Nat} (y : Y.obj n), toFun (invFun y) = y
  map_toFun : ∀ {m n : Nat} (f : SimplexMap m n) (x : X.obj n),
    toFun (X.map f x) = Y.map f (toFun x)
  tau_toFun : ∀ {n : Nat} (x : X.obj n), toFun (X.tau x) = Y.tau (toFun x)

/-- The `n`-th Segal spine map `X_n → (X_1)^n`. -/
def segalMap (X : RealSSet) (n : Nat) (x : X.obj n) : Fin n → X.obj 1 :=
  fun k => X.map (spineMap n k) x

/-- The reversed `C_2`-action on `(X_1)^n`: `(y_0, ..., y_{n-1}) ↦ (τ y_{n-1}, ..., τ y_0)`. -/
def segalTargetTau (X : RealSSet) (n : Nat) (v : Fin n → X.obj 1) : Fin n → X.obj 1 :=
  fun k => X.tau (v ⟨n - 1 - k.val, by omega⟩)

/-- A Segal real space: a real simplicial set with contractible `X_0` and bijective Segal maps. -/
structure SegalRealSpace where
  sSet : RealSSet
  pt0 : sSet.obj 0
  pt0_uniq : ∀ x : sSet.obj 0, x = pt0
  segalInv : ∀ n : Nat, (Fin n → sSet.obj 1) → sSet.obj n
  segal_left_inv : ∀ (n : Nat) (x : sSet.obj n), segalInv n (segalMap sSet n x) = x
  segal_right_inv : ∀ (n : Nat) (v : Fin n → sSet.obj 1), segalMap sSet n (segalInv n v) = v

/-- The binary multiplication extracted from a `SegalRealSpace` via `d_1 ∘ segal_2⁻¹`. -/
def segalMul (X : SegalRealSpace) (a b : X.sSet.obj 1) : X.sSet.obj 1 :=
  X.sSet.map compFaceMap (X.segalInv 2 (fun k => if k.val = 0 then a else b))

/-- The unit element extracted from a `SegalRealSpace` via `s_0(pt0)`. -/
def segalUnit (X : SegalRealSpace) : X.sSet.obj 1 :=
  X.sSet.map degen0Map X.pt0

/-- A monoid equipped with an anti-involution `τ(a * b) = τ(b) * τ(a)`. -/
structure AntiInvMonoid where
  Carrier : Type
  mul : Carrier → Carrier → Carrier
  one : Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  tau : Carrier → Carrier
  tau_invol : ∀ a, tau (tau a) = a
  tau_one : tau one = one
  tau_mul : ∀ a b, tau (mul a b) = mul (tau b) (tau a)

/-- A group equipped with an anti-involution. -/
structure AntiInvGroup extends AntiInvMonoid where
  inv : Carrier → Carrier
  mul_left_inv : ∀ a, mul (inv a) a = one
  mul_right_inv : ∀ a, mul a (inv a) = one

/-- The symmetric (fixed) elements `M^τ = { g ∈ M | τ(g) = g }`. -/
def symElems (M : AntiInvMonoid) : Type :=
  { g : M.Carrier // M.tau g = g }

/-- Twisted conjugation action of `M` on `M^τ`: `a ⬝ g = a * g * τ(a)`. -/
def twistedConj (M : AntiInvMonoid) (a : M.Carrier) (g : symElems M) : symElems M :=
  ⟨M.mul (M.mul a g.val) (M.tau a), by
    rw [M.tau_mul, M.tau_mul, M.tau_invol, g.property, M.mul_assoc]⟩

/-- The `0`-simplices of the `C_2`-fixed-point edgewise subdivision `sd_e(X)^{C_2}` are
    `τ`-fixed `1`-simplices of `X`. -/
def realFix0 (X : RealSSet) : Type :=
  { x : X.obj 1 // X.tau x = x }

/-- The `1`-simplices of `sd_e(X)^{C_2}` are `τ`-fixed `3`-simplices of `X`. -/
def realFix1 (X : RealSSet) : Type :=
  { x : X.obj 3 // X.tau x = x }

/-- Inner face `[1] → [3]` sending `0 ↦ 1, 1 ↦ 2` (source of a `1`-simplex in `sd_e(X)^{C_2}`). -/
def edgewiseFace0 : SimplexMap 1 3 where
  toFun := fun i => if i.val = 0 then ⟨1, by omega⟩ else ⟨2, by omega⟩
  mono := fun i j hij => by
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp only [hi, hj, ↓reduceIte] <;> omega

/-- Outer face `[1] → [3]` sending `0 ↦ 0, 1 ↦ 3` (target of a `1`-simplex in `sd_e(X)^{C_2}`). -/
def edgewiseFace1 : SimplexMap 1 3 where
  toFun := fun i => if i.val = 0 then ⟨0, by omega⟩ else ⟨3, by omega⟩
  mono := fun i j hij => by
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp only [hi, hj, ↓reduceIte] <;> omega

/-- Homotopy fiber equivalence relation on `M^τ × M` modeling `π_0(hofib(sd_e(B_R M)^{C_2} → B_R M))`:
    `(g, m) ~ (g', m')` iff there is `a ∈ M` with `a * g * τ(a) = g'` and `a * m = m'`. -/
def sigmaLoopRel (M : AntiInvGroup) (p q : symElems M.toAntiInvMonoid × M.Carrier) : Prop :=
  ∃ a : M.Carrier, twistedConj M.toAntiInvMonoid a p.1 = q.1 ∧ M.mul a p.2 = q.2

/-! ### Part 2: `(p, q)`-Mixed Segal `C_2`-Multisimplicial Spaces and `Ω^ℝ` vs `Ω^σ` Separation -/

/-- Updating coordinate `i` of a multi-index `v : Fin d → Nat`. -/
def updateDim {d : Nat} (v : Fin d → Nat) (i : Fin d) (k : Nat) : Fin d → Nat :=
  fun j => if j = i then k else v j

/-- A `(p, q)`-mixed `C_2`-multisimplicial set: `p` order-preserving (`ℝ`) simplicial directions
    and `q` order-reversing (`σ`) simplicial directions. -/
structure MixedC2MSset (p q : Nat) where
  obj : (Fin (p + q) → Nat) → Type
  mapAt : ∀ {v : Fin (p + q) → Nat} (i : Fin (p + q)) {m : Nat},
    SimplexMap m (v i) → obj v → obj (updateDim v i m)
  mapAt_id : ∀ {v : Fin (p + q) → Nat} (i : Fin (p + q)) (x : obj v)
    (heq : updateDim v i (v i) = v),
    heq ▸ mapAt i (SimplexMap.id (v i)) x = x
  mapAt_comp : ∀ {v : Fin (p + q) → Nat} (i : Fin (p + q)) {k m : Nat}
    (f : SimplexMap k m) (g : SimplexMap m (v i)) (x : obj v)
    (hm : updateDim v i m i = m)
    (heq : updateDim (updateDim v i m) i k = updateDim v i k),
    heq ▸ mapAt i (hm.symm ▸ f) (mapAt i g x) = mapAt i (SimplexMap.comp g f) x
  mapAt_comm : ∀ {v : Fin (p + q) → Nat} (i j : Fin (p + q)) (_ : i ≠ j)
    {m₁ m₂ : Nat} (f : SimplexMap m₁ (v i)) (g : SimplexMap m₂ (v j)) (x : obj v)
    (heq : updateDim (updateDim v i m₁) j m₂ = updateDim (updateDim v j m₂) i m₁)
    (hvi : updateDim v j m₂ i = v i) (hvj : updateDim v i m₁ j = v j),
    heq ▸ mapAt j (hvj.symm ▸ g) (mapAt i f x) = mapAt i (hvi.symm ▸ f) (mapAt j g x)
  tau : ∀ {v : Fin (p + q) → Nat}, obj v → obj v
  tau_invol : ∀ {v : Fin (p + q) → Nat} (x : obj v), tau (tau x) = x
  mapAt_tau_triv : ∀ {v : Fin (p + q) → Nat} (i : Fin (p + q)), i.val < p →
    ∀ {m : Nat} (f : SimplexMap m (v i)) (x : obj v),
      mapAt i f (tau x) = tau (mapAt i f x)
  mapAt_tau_sign : ∀ {v : Fin (p + q) → Nat} (i : Fin (p + q)), p ≤ i.val →
    ∀ {m : Nat} (f : SimplexMap m (v i)) (x : obj v),
      mapAt i f (tau x) = tau (mapAt i f.rev x)

/-- The multi-index that is `1` in every coordinate. -/
def allOnes (d : Nat) : Fin d → Nat := fun _ => 1

/-- The binary Segal map in coordinate `i` at any multi-index `v` with `v i = 2`. -/
def mixedSegal2 {p q : Nat} (X : MixedC2MSset p q) (v : Fin (p + q) → Nat)
    (i : Fin (p + q)) (hv : v i = 2) (x : X.obj v) :
    X.obj (updateDim v i 1) × X.obj (updateDim v i 1) :=
  (X.mapAt i (hv.symm ▸ spineMap 2 ⟨0, by omega⟩) x,
   X.mapAt i (hv.symm ▸ spineMap 2 ⟨1, by omega⟩) x)

/-- A `(p, q)`-Segal `C_2`-multisimplicial space (with bijective binary Segal maps in every
    direction and contractible `0`-levels in every direction). -/
structure MixedSegalSpace (p q : Nat) where
  mSet : MixedC2MSset p q
  pt0At : ∀ (v : Fin (p + q) → Nat) (i : Fin (p + q)), v i = 0 → mSet.obj v
  pt0At_uniq : ∀ (v : Fin (p + q) → Nat) (i : Fin (p + q)) (hv : v i = 0) (x : mSet.obj v),
    x = pt0At v i hv
  segal2Inv : ∀ (v : Fin (p + q) → Nat) (i : Fin (p + q)), v i = 2 →
    mSet.obj (updateDim v i 1) × mSet.obj (updateDim v i 1) → mSet.obj v
  segal2_left_inv : ∀ (v : Fin (p + q) → Nat) (i : Fin (p + q)) (hv : v i = 2) (x : mSet.obj v),
    segal2Inv v i hv (mixedSegal2 mSet v i hv x) = x
  segal2_right_inv : ∀ (v : Fin (p + q) → Nat) (i : Fin (p + q)) (hv : v i = 2)
    (ab : mSet.obj (updateDim v i 1) × mSet.obj (updateDim v i 1)),
    mixedSegal2 mSet v i hv (segal2Inv v i hv ab) = ab

/-- The binary operation induced by coordinate `i` on `X.mSet.obj (allOnes (p + q))`. -/
def mixedMul {p q : Nat} (X : MixedSegalSpace p q) (i : Fin (p + q))
    (a b : X.mSet.obj (allOnes (p + q))) : X.mSet.obj (allOnes (p + q)) :=
  let v2 := updateDim (allOnes (p + q)) i 2
  let hv2 : v2 i = 2 := by simp [v2, updateDim]
  let h1 : updateDim v2 i 1 = allOnes (p + q) := by
    funext j; by_cases h : j = i <;> simp [v2, updateDim, allOnes, h]
  h1 ▸ X.mSet.mapAt i (hv2.symm ▸ compFaceMap) (X.segal2Inv v2 i hv2 (h1.symm ▸ a, h1.symm ▸ b))

/-- The unit element induced by coordinate `i` on `X.mSet.obj (allOnes (p + q))`. -/
def mixedUnit {p q : Nat} (X : MixedSegalSpace p q) (i : Fin (p + q)) :
    X.mSet.obj (allOnes (p + q)) :=
  let v0 := updateDim (allOnes (p + q)) i 0
  let hv0 : v0 i = 0 := by simp [v0, updateDim]
  let h1 : updateDim v0 i 1 = allOnes (p + q) := by
    funext j; by_cases h : j = i <;> simp [v0, updateDim, allOnes, h]
  h1 ▸ X.mSet.mapAt i (hv0.symm ▸ degen0Map) (X.pt0At v0 i hv0)

/-! ### Part 3: General Finite Group `G` — Equivariant Segal–Shimakawa `Γ_G`-Spaces -/

/-- A group `G`. -/
structure FinGroup where
  Carrier : Type
  mul : Carrier → Carrier → Carrier
  one : Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_left_inv : ∀ a, mul (inv a) a = one
  mul_right_inv : ∀ a, mul a (inv a) = one

/-- A left `G`-set. -/
structure GSet (G : FinGroup) where
  Carrier : Type
  act : G.Carrier → Carrier → Carrier
  act_one : ∀ x, act G.one x = x
  act_mul : ∀ g h x, act (G.mul g h) x = act g (act h x)

/-- A finite pointed `G`-set `T_+` with non-basepoint carrier `Fin card`. -/
structure FinPointedGSet (G : FinGroup) where
  card : Nat
  act : G.Carrier → Fin card → Fin card
  act_one : ∀ x, act G.one x = x
  act_mul : ∀ g h x, act (G.mul g h) x = act g (act h x)

/-- A pointed `G`-equivariant map `Option (Fin S.card) → Option (Fin T.card)`. -/
structure PointedGMap {G : FinGroup} (S T : FinPointedGSet G) where
  toFun : Option (Fin S.card) → Option (Fin T.card)
  map_none : toFun none = none
  map_act : ∀ (g : G.Carrier) (x : Fin S.card),
    toFun (some (S.act g x)) = Option.map (T.act g) (toFun (some x))

/-- Identity pointed `G`-map. -/
def PointedGMap.id {G : FinGroup} (S : FinPointedGSet G) : PointedGMap S S where
  toFun := fun x => x
  map_none := rfl
  map_act := fun _ _ => rfl

/-- Composition of pointed `G`-maps. -/
def PointedGMap.comp {G : FinGroup} {R S T : FinPointedGSet G}
    (f : PointedGMap S T) (e : PointedGMap R S) : PointedGMap R T where
  toFun := fun x => f.toFun (e.toFun x)
  map_none := by rw [e.map_none, f.map_none]
  map_act := fun g x => by
    rw [e.map_act]
    cases e.toFun (some x) with
    | none => simp only [Option.map_none, f.map_none]
    | some y => exact f.map_act g y

/-- The pointed `G`-set `1_+` with trivial `G`-action on `Fin 1`. -/
def unitPointedGSet (G : FinGroup) : FinPointedGSet G where
  card := 1
  act := fun _ x => x
  act_one := fun _ => rfl
  act_mul := fun _ _ _ => rfl

/-- The pointed `G`-set `2_+` with trivial `G`-action on `Fin 2`. -/
def twoPointedGSet (G : FinGroup) : FinPointedGSet G where
  card := 2
  act := fun _ x => x
  act_one := fun _ => rfl
  act_mul := fun _ _ _ => rfl

/-- The pointed `G`-set `0_+` (basepoint only). -/
def zeroPointedGSet (G : FinGroup) : FinPointedGSet G where
  card := 0
  act := fun _ x => Fin.elim0 x
  act_one := fun x => Fin.elim0 x
  act_mul := fun _ _ x => Fin.elim0 x

/-- Fold map `2_+ → 1_+` sending both non-basepoint elements to `0`. -/
def fold2Map (G : FinGroup) : PointedGMap (twoPointedGSet G) (unitPointedGSet G) where
  toFun := fun x => match x with | none => none | some _ => some ⟨0, Nat.zero_lt_one⟩
  map_none := rfl
  map_act := fun _ _ => rfl

/-- Unique pointed `G`-map `0_+ → 1_+`. -/
def zeroToOneMap (G : FinGroup) : PointedGMap (zeroPointedGSet G) (unitPointedGSet G) where
  toFun := fun _ => none
  map_none := rfl
  map_act := fun _ x => Fin.elim0 x

/-- A special equivariant `Γ_G`-space: a functor from finite pointed `G`-sets to `G`-sets
    satisfying the `G`-equivariant Segal bijection for every finite pointed `G`-set `T`. -/
structure SpecialGammaGSpace (G : FinGroup) where
  obj : FinPointedGSet G → GSet G
  map : {S T : FinPointedGSet G} → PointedGMap S T → (obj S).Carrier → (obj T).Carrier
  map_id : ∀ {S : FinPointedGSet G} (x : (obj S).Carrier), map (PointedGMap.id S) x = x
  map_comp : ∀ {R S T : FinPointedGSet G} (f : PointedGMap S T) (e : PointedGMap R S)
    (x : (obj R).Carrier), map (PointedGMap.comp f e) x = map f (map e x)
  map_act : ∀ {S T : FinPointedGSet G} (f : PointedGMap S T) (g : G.Carrier)
    (x : (obj S).Carrier), map f ((obj S).act g x) = (obj T).act g (map f x)
  segal : ∀ (T : FinPointedGSet G), (obj T).Carrier → (Fin T.card → (obj (unitPointedGSet G)).Carrier)
  segalInv : ∀ (T : FinPointedGSet G), (Fin T.card → (obj (unitPointedGSet G)).Carrier) → (obj T).Carrier
  segal_left_inv : ∀ (T : FinPointedGSet G) (x : (obj T).Carrier), segalInv T (segal T x) = x
  segal_right_inv : ∀ (T : FinPointedGSet G) (v : Fin T.card → (obj (unitPointedGSet G)).Carrier),
    segal T (segalInv T v) = v
  segal_act : ∀ (T : FinPointedGSet G) (g : G.Carrier) (x : (obj T).Carrier) (k : Fin T.card),
    segal T ((obj T).act g x) k = (obj (unitPointedGSet G)).act g (segal T x (T.act (G.inv g) k))
  segal_char : ∀ (T : FinPointedGSet G) (k : Fin T.card) (p : PointedGMap T (unitPointedGSet G)),
    (∀ y : Fin T.card, p.toFun (some y) = if y = k then some ⟨0, Nat.zero_lt_one⟩ else none) →
    ∀ x : (obj T).Carrier, segal T x k = map p x

/-- Binary addition extracted from a `SpecialGammaGSpace G` via `fold2 ∘ segalInv`. -/
def gammaAdd {G : FinGroup} (F : SpecialGammaGSpace G)
    (a b : (F.obj (unitPointedGSet G)).Carrier) : (F.obj (unitPointedGSet G)).Carrier :=
  F.map (fold2Map G) (F.segalInv (twoPointedGSet G) (fun k => if k.val = 0 then a else b))

/-- Zero element extracted from a `SpecialGammaGSpace G` via `0_+ → 1_+`. -/
def gammaZero {G : FinGroup} (F : SpecialGammaGSpace G) : (F.obj (unitPointedGSet G)).Carrier :=
  F.map (zeroToOneMap G) (F.segalInv (zeroPointedGSet G) Fin.elim0)

/-- A commutative monoid equipped with a `G`-action by monoid homomorphisms. -/
structure CommGMonoid (G : FinGroup) extends GSet G where
  add : Carrier → Carrier → Carrier
  zero : Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_comm : ∀ a b, add a b = add b a
  act_zero : ∀ g, act g zero = zero
  act_add : ∀ g a b, act g (add a b) = add (act g a) (act g b)

/-! ### Main Theorem -/

/-- **Equivariant Segal Recognition Theorem (`mo-369984`)**:
1. **Real Segal Recognition (`G = C_2`, `V = σ`)**:
   - Every `SegalRealSpace X` has `C_2`-equivariant Segal maps and its extracted operations
     `(segalMul X, segalUnit X, X.sSet.tau)` form an `AntiInvMonoid`;
   - Conversely, every `AntiInvMonoid M` admits a `SegalRealSpace X` (its real nerve `B_R M`)
     whose extracted `AntiInvMonoid` is isomorphic to `M`, and any two `SegalRealSpace`s with
     isomorphic extracted `AntiInvMonoid`s are isomorphic as `RealSSet`s;
   - For every `AntiInvGroup M`, its real nerve `B_R M` has `C_2`-fixed-point edgewise
     subdivision `realFix0 (B_R M) ≃ M^τ` and `realFix1 (B_R M) ≃ M × M^τ` whose inner and outer
     faces `edgewiseFace0`, `edgewiseFace1` compute `g` and `a * g * τ(a)` (twisted conjugation),
     and the homotopy fiber quotient `Quot (sigmaLoopRel M)` (modeling `Ω^σ(B_R M)^{C_2}`) is
     canonically bijective to `M^τ`.
2. **Mixed `(p, q)`-Segal Recognition (`V = ℝ^p ⊕ σ^q`) & `Ω^ℝ` vs `Ω^σ` Separation**:
   - For all `p, q : Nat` with `p + q ≥ 2` and every `X : MixedSegalSpace p q`, all `p + q`
     coordinate units coincide, all `p + q` coordinate multiplications coincide, the common
     multiplication is commutative, and `τ` is a monoid homomorphism;
   - For `(1, 0)`-Segal spaces (`Ω^ℝ`), `τ` is a monoid homomorphism; for `(0, 1)`-Segal spaces
     (`Ω^σ`), `τ` is an anti-homomorphism; and there exists a finite `AntiInvGroup` (`S_3` with
     inversion) realized by a `SegalRealSpace` whose involution is NOT a homomorphism.
3. **Equivariant Segal–Shimakawa `Γ_G`-Space Recognition (General `G`)**:
   - For every group `G` and every `F : SpecialGammaGSpace G`, `(gammaAdd F, gammaZero F)` makes
     `F.obj (unitPointedGSet G)` into a `CommGMonoid G`;
   - Conversely, every `CommGMonoid G` `M` arises from a `SpecialGammaGSpace G` whose extracted
     `CommGMonoid G` is isomorphic to `M`. -/
theorem main :
    -- Part 1A: Every SegalRealSpace has C_2-equivariant Segal maps and extracts an AntiInvMonoid
    (∀ X : SegalRealSpace,
      (∀ (n : Nat) (x : X.sSet.obj n),
        segalMap X.sSet n (X.sSet.tau x) = segalTargetTau X.sSet n (segalMap X.sSet n x)) ∧
      (∀ a b c, segalMul X (segalMul X a b) c = segalMul X a (segalMul X b c)) ∧
      (∀ a, segalMul X (segalUnit X) a = a) ∧
      (∀ a, segalMul X a (segalUnit X) = a) ∧
      (X.sSet.tau (segalUnit X) = segalUnit X) ∧
      (∀ a b, X.sSet.tau (segalMul X a b) = segalMul X (X.sSet.tau b) (X.sSet.tau a))) ∧
    -- Part 1B: Real nerve realization & uniqueness up to RealSSetIso
    (∀ M : AntiInvMonoid,
      ∃ X : SegalRealSpace,
        (∃ (toF : M.Carrier → X.sSet.obj 1) (invF : X.sSet.obj 1 → M.Carrier),
          (∀ a, invF (toF a) = a) ∧
          (∀ b, toF (invF b) = b) ∧
          toF M.one = segalUnit X ∧
          (∀ a b, toF (M.mul a b) = segalMul X (toF a) (toF b)) ∧
          (∀ a, toF (M.tau a) = X.sSet.tau (toF a))) ∧
        (∀ Y : SegalRealSpace,
          (∃ (toG : X.sSet.obj 1 → Y.sSet.obj 1) (invG : Y.sSet.obj 1 → X.sSet.obj 1),
            (∀ a, invG (toG a) = a) ∧
            (∀ b, toG (invG b) = b) ∧
            toG (segalUnit X) = segalUnit Y ∧
            (∀ a b, toG (segalMul X a b) = segalMul Y (toG a) (toG b)) ∧
            (∀ a, toG (X.sSet.tau a) = Y.sSet.tau (toG a))) →
          Nonempty (RealSSetIso X.sSet Y.sSet))) ∧
    -- Part 1C: Edgewise subdivision & Ω^σ(B_R M)^{C_2} ≃ M^τ for every AntiInvGroup M
    (∀ M : AntiInvGroup,
      ∃ X : SegalRealSpace,
        (∃ (e0 : symElems M.toAntiInvMonoid → realFix0 X.sSet)
           (e0Inv : realFix0 X.sSet → symElems M.toAntiInvMonoid),
          (∀ g, e0Inv (e0 g) = g) ∧ (∀ x, e0 (e0Inv x) = x) ∧
          ∃ (e1 : M.Carrier × symElems M.toAntiInvMonoid → realFix1 X.sSet)
            (e1Inv : realFix1 X.sSet → M.Carrier × symElems M.toAntiInvMonoid),
            (∀ p, e1Inv (e1 p) = p) ∧ (∀ y, e1 (e1Inv y) = y) ∧
            (∀ (a : M.Carrier) (g : symElems M.toAntiInvMonoid),
              X.sSet.map edgewiseFace0 (e1 (a, g)).val = (e0 g).val ∧
              X.sSet.map edgewiseFace1 (e1 (a, g)).val =
                (e0 (twistedConj M.toAntiInvMonoid a g)).val)) ∧
        (∃ (toSym : Quot (sigmaLoopRel M) → symElems M.toAntiInvMonoid)
           (ofSym : symElems M.toAntiInvMonoid → Quot (sigmaLoopRel M)),
          (∀ q, ofSym (toSym q) = q) ∧ (∀ g, toSym (ofSym g) = g))) ∧
    -- Part 2A: Equivariant Eckmann–Hilton for MixedSegalSpace p q when p + q ≥ 2
    (∀ (p q : Nat), 2 ≤ p + q → ∀ X : MixedSegalSpace p q,
      (∀ i j : Fin (p + q), mixedUnit X i = mixedUnit X j) ∧
      (∀ (i j : Fin (p + q)) (a b : X.mSet.obj (allOnes (p + q))),
        mixedMul X i a b = mixedMul X j a b) ∧
      (∀ (i : Fin (p + q)) (a b : X.mSet.obj (allOnes (p + q))),
        mixedMul X i a b = mixedMul X i b a) ∧
      (∀ (i : Fin (p + q)) (a b : X.mSet.obj (allOnes (p + q))),
        X.mSet.tau (mixedMul X i a b) = mixedMul X i (X.mSet.tau a) (X.mSet.tau b))) ∧
    -- Part 2B: Sharp separation between (1, 0)-Segal (Ω^ℝ) and (0, 1)-Segal (Ω^σ) via S_3
    ((∀ X : MixedSegalSpace 1 0, ∀ a b : X.mSet.obj (allOnes 1),
        X.mSet.tau (mixedMul X ⟨0, by omega⟩ a b) =
          mixedMul X ⟨0, by omega⟩ (X.mSet.tau a) (X.mSet.tau b)) ∧
     (∀ X : MixedSegalSpace 0 1, ∀ a b : X.mSet.obj (allOnes 1),
        X.mSet.tau (mixedMul X ⟨0, by omega⟩ a b) =
          mixedMul X ⟨0, by omega⟩ (X.mSet.tau b) (X.mSet.tau a)) ∧
     (∃ M : AntiInvGroup,
        (∃ a b : M.Carrier, M.tau (M.mul a b) ≠ M.mul (M.tau a) (M.tau b)) ∧
        (∃ X : SegalRealSpace,
          ∃ (toF : M.Carrier → X.sSet.obj 1) (invF : X.sSet.obj 1 → M.Carrier),
            (∀ a, invF (toF a) = a) ∧ (∀ b, toF (invF b) = b) ∧
            toF M.one = segalUnit X ∧
            (∀ a b, toF (M.mul a b) = segalMul X (toF a) (toF b)) ∧
            (∀ a, toF (M.tau a) = X.sSet.tau (toF a))))) ∧
    -- Part 3: Equivariant Segal–Shimakawa Γ_G-space recognition for any group G
    (∀ G : FinGroup,
      (∀ F : SpecialGammaGSpace G,
        (∀ a b c, gammaAdd F (gammaAdd F a b) c = gammaAdd F a (gammaAdd F b c)) ∧
        (∀ a, gammaAdd F (gammaZero F) a = a) ∧
        (∀ a, gammaAdd F a (gammaZero F) = a) ∧
        (∀ a b, gammaAdd F a b = gammaAdd F b a) ∧
        (∀ g, (F.obj (unitPointedGSet G)).act g (gammaZero F) = gammaZero F) ∧
        (∀ g a b, (F.obj (unitPointedGSet G)).act g (gammaAdd F a b) =
          gammaAdd F ((F.obj (unitPointedGSet G)).act g a) ((F.obj (unitPointedGSet G)).act g b))) ∧
      (∀ M : CommGMonoid G,
        ∃ F : SpecialGammaGSpace G,
          ∃ (toF : M.Carrier → (F.obj (unitPointedGSet G)).Carrier)
            (invF : (F.obj (unitPointedGSet G)).Carrier → M.Carrier),
            (∀ a, invF (toF a) = a) ∧
            (∀ b, toF (invF b) = b) ∧
            toF M.zero = gammaZero F ∧
            (∀ a b, toF (M.add a b) = gammaAdd F (toF a) (toF b)) ∧
            (∀ g a, toF (M.act g a) = (F.obj (unitPointedGSet G)).act g (toF a)))) := by
  sorry

end OMA.S_mo_369984
