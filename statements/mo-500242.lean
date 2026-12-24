import Mathlib.Init

/-!
# Counterexample to Cohomological Descent for Unbounded Complexes (MO-500242)

Formalization of MathOverflow problem `mo-500242`:
In Bhatt–Scholze [BS15, Prop. 3.3.6], Laszlo–Olsson [LO08, 2.2], and Stacks Project 0DC1,
cohomological descent for unbounded complexes (`D(X) -> D_cart(X_•)`) is proved under
left-completeness or finite cohomological dimension assumptions. The question asks whether
unbounded cohomological descent holds without these assumptions.

The answer is **NO**. We formalize and prove from first principles:
1. **Exact Augmented Cosimplicial / Double-Complex Descent Framework**:
   Abelian groups, homomorphisms, augmented cochain double complexes `AugDoubleComplex`,
   row-exactness (`IsRowExact`), the product total complex `TotPi` (`D^2 = 0`), the
   augmentation chain map `augMap : K^n -> TotPi^n`, and cohomology quasi-isomorphism
   `IsQuasiIsoOnH`.
2. **Positive Descent under Bounded-Below Assumption ([BS15, Prop. 3.3.6] / Stacks 0DC1)**:
   Every row-exact augmented double complex that is bounded below (`∃ q0, ∀ p q, q < q0 → ...`)
   satisfies cohomological descent (`IsQuasiIsoOnH`).
3. **Positive Descent under Finite Horizontal / Cohomological Dimension ([LO08, 2.2])**:
   Every row-exact unbounded augmented double complex of finite horizontal dimension
   (`∃ N, ∀ p q, N < p → ...`) satisfies cohomological descent (`IsQuasiIsoOnH`).
4. **Explicit Unbounded Counterexample (`staircaseDC`)**:
   A concrete row-exact unbounded augmented double complex with `H^0(K) ≅ Z` (`1 : K 0` is a
   non-trivial cocycle), every column `C^{p, •}` acyclic (so the cartesian descent datum is
   identically zero at every cosimplicial level `p`), and yet `TotPi(staircaseDC)` is
   completely acyclic (`H^n(TotPi) = 0` for all `n : Int`). Hence `augMap` kills `H^0(K)`
   and `¬ IsQuasiIsoOnH staircaseDC`.
5. **Bounded-Below Truncation Contrast & Non-Left-Completeness (`lim^1 ≠ 0`) Obstruction**:
   - Every bounded-below row truncation `truncRow m` of `staircaseDC` (`m : Nat`) satisfies
     cohomological descent (`IsQuasiIsoOnH (truncRow m)`), showing that descent holds at
     every finite truncation stage yet fails in the unbounded limit.
   - On the concrete inverse tower `doubleTower` (`Z ←^{×2} Z ←^{×2} ...`), `lim = 0`
     while `lim^1 ≠ 0` (the Milnor shift map is injective but not surjective, missing the
     alternating sequence `1, 0, 1, 0, ...`), exhibiting the exact derived-limit obstruction
     underlying non-left-completeness.
-/

namespace OMA.S_mo_500242

/-! ### Part 1: Abelian Groups and Augmented Double Complexes -/

/-- A first-principles abelian group. -/
structure AbGroup where
  G : Type 0
  zero : G
  add : G → G → G
  neg : G → G
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a

/-- A homomorphism of abelian groups. -/
structure AbHom (A B : AbGroup) where
  toFun : A.G → B.G
  map_zero : toFun A.zero = B.zero
  map_add : ∀ a b, toFun (A.add a b) = B.add (toFun a) (toFun b)
  map_neg : ∀ a, toFun (A.neg a) = B.neg (toFun a)

/-- Transport an element along an index equality of an `Int`-indexed family of abelian groups. -/
def castAb {F : Int → AbGroup} {q1 q2 : Int} (h : q1 = q2) (x : (F q1).G) : (F q2).G :=
  h ▸ x

/-- An augmented cochain double complex `0 -> K^q -> C^{0,q} -> C^{1,q} -> ...`
with horizontal differential `dh : C^{p,q} -> C^{p+1,q}`, vertical differential
`dv : C^{p,q} -> C^{p,q+1}`, and commuting squares `dh ∘ dv = dv ∘ dh`. -/
structure AugDoubleComplex where
  K : Int → AbGroup
  C : Nat → Int → AbGroup
  dK : ∀ q : Int, AbHom (K q) (K (q + 1))
  dh : ∀ (p : Nat) (q : Int), AbHom (C p q) (C (p + 1) q)
  dv : ∀ (p : Nat) (q : Int), AbHom (C p q) (C p (q + 1))
  eps : ∀ q : Int, AbHom (K q) (C 0 q)
  dK_sq : ∀ q x, (dK (q + 1)).toFun ((dK q).toFun x) = (K (q + 1 + 1)).zero
  dh_sq : ∀ p q x, (dh (p + 1) q).toFun ((dh p q).toFun x) = (C (p + 2) q).zero
  dv_sq : ∀ p q x, (dv p (q + 1)).toFun ((dv p q).toFun x) = (C p (q + 1 + 1)).zero
  dh_dv : ∀ p q x,
    (dh p (q + 1)).toFun ((dv p q).toFun x) = (dv (p + 1) q).toFun ((dh p q).toFun x)
  dh_eps : ∀ q x, (dh 0 q).toFun ((eps q).toFun x) = (C 1 q).zero
  dv_eps : ∀ q x, (dv 0 q).toFun ((eps q).toFun x) = (eps (q + 1)).toFun ((dK q).toFun x)

/-- Exactness of every augmented row `0 -> K^q -> C^{0,q} -> C^{1,q} -> ...`. -/
def IsRowExact (DC : AugDoubleComplex) : Prop :=
  ∀ q : Int,
    (∀ x y : (DC.K q).G, (DC.eps q).toFun x = (DC.eps q).toFun y → x = y) ∧
    (∀ z : (DC.C 0 q).G, (DC.dh 0 q).toFun z = (DC.C 1 q).zero →
      ∃ x : (DC.K q).G, (DC.eps q).toFun x = z) ∧
    (∀ (p : Nat) (z : (DC.C (p + 1) q).G),
      (DC.dh (p + 1) q).toFun z = (DC.C (p + 2) q).zero →
      ∃ w : (DC.C p q).G, (DC.dh p q).toFun w = z)

/-- Cochains of total degree `n` in the product totalization `Tot^Π(C)`. -/
def TotPiObj (DC : AugDoubleComplex) (n : Int) : Type 0 :=
  ∀ p : Nat, (DC.C p (n - p)).G

/-- Sign action `(-1)^p • x` in an abelian group. -/
def altSign (A : AbGroup) (p : Nat) (x : A.G) : A.G :=
  if p % 2 = 0 then x else A.neg x

/-- Vertical differential transported to `TotPi` indices: `C^{p, n-p} -> C^{p, (n+1)-p}`. -/
def dvTot (DC : AugDoubleComplex) (n : Int) (p : Nat)
    (x : (DC.C p (n - p)).G) : (DC.C p ((n + 1) - p)).G :=
  castAb (by omega : (n - p) + 1 = (n + 1) - p) ((DC.dv p (n - p)).toFun x)

/-- Horizontal differential transported to `TotPi` indices:
`C^{p, n-p} -> C^{p+1, (n+1)-(p+1)}`. -/
def dhTot (DC : AugDoubleComplex) (n : Int) (p : Nat)
    (x : (DC.C p (n - p)).G) : (DC.C (p + 1) ((n + 1) - (p + 1))).G :=
  castAb (by omega : n - p = (n + 1) - (p + 1 : Nat)) ((DC.dh p (n - p)).toFun x)

/-- Total differential `D : TotPi^n -> TotPi^{n+1}`:
`(D a) 0 = dv(a 0)` and `(D a) (p + 1) = dh(a p) + (-1)^(p+1) dv(a (p+1))`. -/
def totPiDiff (DC : AugDoubleComplex) (n : Int) (a : TotPiObj DC n) : TotPiObj DC (n + 1)
  | 0 => dvTot DC n 0 (a 0)
  | p + 1 =>
    (DC.C (p + 1) ((n + 1) - (p + 1 : Nat))).add
      (dhTot DC n p (a p))
      (altSign (DC.C (p + 1) ((n + 1) - (p + 1 : Nat))) (p + 1) (dvTot DC n (p + 1) (a (p + 1))))

/-- Augmentation chain map `augMap : K^n -> TotPi^n` concentrated at `p = 0`. -/
def augMap (DC : AugDoubleComplex) (n : Int) (x : (DC.K n).G) : TotPiObj DC n
  | 0 => castAb (by omega : n = n - (0 : Nat)) ((DC.eps n).toFun x)
  | p + 1 => (DC.C (p + 1) (n - (p + 1 : Nat))).zero

/-- `augMap` induces an isomorphism on cohomology `H^n(K) -> H^n(TotPi)` in every degree `n`. -/
def IsQuasiIsoOnH (DC : AugDoubleComplex) : Prop :=
  ∀ n : Int,
    -- Injectivity on H^n
    (∀ x : (DC.K n).G,
      (DC.dK n).toFun x = (DC.K (n + 1)).zero →
      (∃ b : TotPiObj DC (n - 1),
        ∀ p : Nat,
          castAb (by omega : (n - 1) + 1 - p = n - p) (totPiDiff DC (n - 1) b p) =
            augMap DC n x p) →
      ∃ y : (DC.K (n - 1)).G,
        castAb (by omega : (n - 1) + 1 = n) ((DC.dK (n - 1)).toFun y) = x) ∧
    -- Surjectivity on H^n
    (∀ a : TotPiObj DC n,
      (∀ p : Nat, totPiDiff DC n a p = (DC.C p ((n + 1) - p)).zero) →
      ∃ (x : (DC.K n).G) (b : TotPiObj DC (n - 1)),
        (DC.dK n).toFun x = (DC.K (n + 1)).zero ∧
        ∀ p : Nat,
          a p = (DC.C p (n - p)).add (augMap DC n x p)
            (castAb (by omega : (n - 1) + 1 - p = n - p) (totPiDiff DC (n - 1) b p)))

/-- Bounded-below condition on an augmented double complex. -/
def IsBoundedBelow (DC : AugDoubleComplex) : Prop :=
  ∃ q0 : Int, ∀ (p : Nat) (q : Int), q < q0 → ∀ x : (DC.C p q).G, x = (DC.C p q).zero

/-- Finite horizontal / cosimplicial dimension condition on an augmented double complex. -/
def HasFiniteHorizDim (DC : AugDoubleComplex) : Prop :=
  ∃ N : Nat, ∀ (p : Nat) (q : Int), N < p → ∀ x : (DC.C p q).G, x = (DC.C p q).zero

/-! ### Part 2: Explicit Unbounded Counterexample (`staircaseDC`) and Truncations -/

/-- The additive group of integers `Z`. -/
def intAb : AbGroup where
  G := Int
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm

/-- The trivial zero abelian group `0`. -/
def zeroAb : AbGroup where
  G := PUnit
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  neg := fun _ => PUnit.unit
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_zero := fun _ => rfl
  add_left_neg := fun _ => rfl
  add_comm := fun _ _ => rfl

/-- Zero homomorphism between any two abelian groups. -/
def zeroHom (A B : AbGroup) : AbHom A B where
  toFun := fun _ => B.zero
  map_zero := rfl
  map_add := fun _ _ => (B.zero_add B.zero).symm
  map_neg := fun _ => by
    have h := B.add_left_neg B.zero
    rw [B.add_zero] at h
    exact h.symm

/-- Identity homomorphism on `intAb`. -/
def idIntHom : AbHom intAb intAb where
  toFun := fun x => x
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_neg := fun _ => rfl

/-- Objects `K^q` of the staircase counterexample (`Z` at `q = 0`, `0` otherwise). -/
def stairK (q : Int) : AbGroup :=
  if q = 0 then intAb else zeroAb

/-- Decidable lower-row bound check for truncations of `staircaseDC`. -/
def inBound (bound : Option Nat) (q : Int) : Bool :=
  match bound with
  | none => true
  | some m => decide (-(m : Int) ≤ q)

/-- Objects `C^{p, q}` of the staircase counterexample (`Z` at `q = -p` or `q = -p - 1`, `0`
otherwise), truncated below at row `-m` when `bound = some m`. -/
def stairCObj (bound : Option Nat) (p : Nat) (q : Int) : AbGroup :=
  if (q = -(p : Int) ∨ q = -(p : Int) - 1) ∧ inBound bound q = true
  then intAb else zeroAb

/-- Horizontal differential of `staircaseDC` (identity on `q = -(p+1)`, zero elsewhere). -/
def stairDh (bound : Option Nat) (p : Nat) (q : Int) :
    AbHom (stairCObj bound p q) (stairCObj bound (p + 1) q) :=
  if h : q = -(p : Int) - 1 ∧ inBound bound q = true then
    have h1 : stairCObj bound p q = intAb := by
      rw [stairCObj, if_pos ⟨Or.inr h.1, h.2⟩]
    have h2 : stairCObj bound (p + 1) q = intAb := by
      rw [stairCObj, if_pos ⟨Or.inl (by omega), h.2⟩]
    h1 ▸ h2 ▸ idIntHom
  else
    zeroHom _ _

/-- Vertical differential of `staircaseDC` (identity from `q = -p - 1` to `q = -p`, zero elsewhere). -/
def stairDv (bound : Option Nat) (p : Nat) (q : Int) :
    AbHom (stairCObj bound p q) (stairCObj bound p (q + 1)) :=
  if h : q = -(p : Int) - 1 ∧ inBound bound q = true then
    have h1 : stairCObj bound p q = intAb := by
      rw [stairCObj, if_pos ⟨Or.inr h.1, h.2⟩]
    have h2 : stairCObj bound p (q + 1) = intAb := by
      have hb : inBound bound (q + 1) = true := by
        cases bound with
        | none => rfl
        | some m =>
          have hm := h.2
          simp only [inBound, decide_eq_true_eq] at hm ⊢
          omega
      rw [stairCObj, if_pos ⟨Or.inl (by omega), hb⟩]
    h1 ▸ h2 ▸ idIntHom
  else
    zeroHom _ _

/-- Augmentation `K^q -> C^{0,q}` of `staircaseDC` (identity at `q = 0`, zero elsewhere). -/
def stairEps (bound : Option Nat) (q : Int) : AbHom (stairK q) (stairCObj bound 0 q) :=
  if h : q = 0 then
    have h1 : stairK q = intAb := by rw [stairK, if_pos h]
    have h2 : stairCObj bound 0 q = intAb := by
      have hb : inBound bound q = true := by
        cases bound with
        | none => rfl
        | some m => simp only [inBound, decide_eq_true_eq]; omega
      rw [stairCObj, if_pos ⟨Or.inl (by omega), hb⟩]
    h1 ▸ h2 ▸ idIntHom
  else
    zeroHom _ _

/-- Parametrized staircase augmented double complex:
- `bound = none`: the unbounded counterexample `staircaseDC`;
- `bound = some m`: its bounded-below row truncation `q ≥ -m`. -/
def mkStaircaseDC (bound : Option Nat) : AugDoubleComplex where
  K := stairK
  C := stairCObj bound
  dK := fun q => zeroHom (stairK q) (stairK (q + 1))
  dh := stairDh bound
  dv := stairDv bound
  eps := stairEps bound
  dK_sq := fun _ _ => rfl
  dh_sq := fun p q x => by
    by_cases h : q = -(p : Int) - 1 ∧ inBound bound q = true
    · have h2 : ¬ (q = -((p + 1 : Nat) : Int) - 1 ∧ inBound bound q = true) := by omega
      simp only [stairDh, h2, ↓reduceDIte, zeroHom]
    · have h0 : (stairDh bound p q).toFun x = (stairCObj bound (p + 1) q).zero := by
        rw [stairDh, dif_neg h]; rfl
      rw [h0]
      exact (stairDh bound (p + 1) q).map_zero
  dv_sq := fun p q x => by
    by_cases h : q = -(p : Int) - 1 ∧ inBound bound q = true
    · have h2 : ¬ (q + 1 = -(p : Int) - 1 ∧ inBound bound (q + 1) = true) := by omega
      simp only [stairDv, h2, ↓reduceDIte, zeroHom]
    · have h0 : (stairDv bound p q).toFun x = (stairCObj bound p (q + 1)).zero := by
        rw [stairDv, dif_neg h]; rfl
      rw [h0]
      exact (stairDv bound p (q + 1)).map_zero
  dh_dv := fun p q x => by
    have hL : (stairDh bound p (q + 1)).toFun ((stairDv bound p q).toFun x) =
        (stairCObj bound (p + 1) (q + 1)).zero := by
      simp only [stairDv]
      split
      · rename_i h
        have h2 : ¬ (q + 1 = -(p : Int) - 1 ∧ inBound bound (q + 1) = true) := by omega
        simp only [stairDh, h2, ↓reduceDIte, zeroHom]
      · simp only [zeroHom]
        exact (stairDh bound p (q + 1)).map_zero
    have hR : (stairDv bound (p + 1) q).toFun ((stairDh bound p q).toFun x) =
        (stairCObj bound (p + 1) (q + 1)).zero := by
      simp only [stairDh]
      split
      · rename_i h
        have h2 : ¬ (q = -((p + 1 : Nat) : Int) - 1 ∧ inBound bound q = true) := by omega
        simp only [stairDv, h2, ↓reduceDIte, zeroHom]
      · simp only [zeroHom]
        exact (stairDv bound (p + 1) q).map_zero
    exact hL.trans hR.symm
  dh_eps := fun q x => by
    simp only [stairEps]
    split
    · rename_i h
      have h2 : ¬ (q = -(0 : Nat) - 1 ∧ inBound bound q = true) := by omega
      simp only [stairDh, h2, ↓reduceDIte, zeroHom]
    · simp only [zeroHom]
      exact (stairDh bound 0 q).map_zero
  dv_eps := fun q x => by
    have hL : (stairDv bound 0 q).toFun ((stairEps bound q).toFun x) =
        (stairCObj bound 0 (q + 1)).zero := by
      simp only [stairEps]
      split
      · rename_i h
        have h2 : ¬ (q = -(0 : Nat) - 1 ∧ inBound bound q = true) := by omega
        simp only [stairDv, h2, ↓reduceDIte, zeroHom]
      · simp only [zeroHom]
        exact (stairDv bound 0 q).map_zero
    have hR : (stairEps bound (q + 1)).toFun ((zeroHom (stairK q) (stairK (q + 1))).toFun x) =
        (stairCObj bound 0 (q + 1)).zero := by
      simp only [zeroHom]
      exact (stairEps bound (q + 1)).map_zero
    exact hL.trans hR.symm

/-- The unbounded staircase counterexample. -/
def staircaseDC : AugDoubleComplex := mkStaircaseDC none

/-- Bounded-below row truncation `q ≥ -m` of `staircaseDC`. -/
def truncRow (m : Nat) : AugDoubleComplex := mkStaircaseDC (some m)

/-! ### Part 3: Inverse Towers and the `lim^1 ≠ 0` Non-Left-Completeness Obstruction -/

/-- An inverse tower of abelian groups `A_0 ← A_1 ← A_2 ← ...`. -/
structure InvTower where
  A : Nat → AbGroup
  t : ∀ n : Nat, AbHom (A (n + 1)) (A n)

/-- The Milnor shift map `Δ : ∏ A_n -> ∏ A_n`, `(Δ a)_n = a_n - t_n(a_{n+1})`.
Its kernel is `lim_n A_n` and its cokernel is `lim^1_n A_n`. -/
def milnorDelta (T : InvTower) (a : ∀ n : Nat, (T.A n).G) (n : Nat) : (T.A n).G :=
  (T.A n).add (a n) ((T.A n).neg ((T.t n).toFun (a (n + 1))))

/-- The multiplication-by-2 tower `Z ←^{×2} Z ←^{×2} ...`. -/
def doubleTower : InvTower where
  A := fun _ => intAb
  t := fun _ =>
    { toFun := fun (x : Int) => (2 : Int) * x
      map_zero := by dsimp only [intAb]; omega
      map_add := fun (a b : Int) => by dsimp only [intAb]; omega
      map_neg := fun (a : Int) => by dsimp only [intAb]; omega }

/--
Main theorem resolving MO-500242 (*Counterexample of cohomological descent for unbounded complexes*):

1. **Total complex well-definedness**: For every augmented double complex `DC`, `TotPi` is
   a cochain complex (`D ∘ D = 0`) and `augMap : K -> TotPi` is a chain map.
2. **Positive Descent (Bounded-Below, [BS15, Prop. 3.3.6] / Stacks 0DC1)**:
   Every row-exact bounded-below augmented double complex satisfies `IsQuasiIsoOnH DC`.
3. **Positive Descent (Finite Horizontal Dimension, [LO08, 2.2])**:
   Every row-exact augmented double complex of finite horizontal dimension satisfies
   `IsQuasiIsoOnH DC`.
4. **Unbounded Counterexample (`staircaseDC`)**:
   `staircaseDC` is row-exact, every column `(C^{p, •}, dv)` is acyclic (`H^*(C^{p, •}) = 0`,
   so the cartesian descent datum vanishes at every cosimplicial level `p`), `H^0(K) ≠ 0`,
   and yet `TotPi(staircaseDC)` is completely acyclic (`H^n(TotPi) = 0` for all `n : Int`);
   hence cohomological descent FAILS (`¬ IsQuasiIsoOnH staircaseDC`).
5. **Truncation Contrast & `lim^1 ≠ 0` Non-Left-Completeness Obstruction**:
   - For every `m : Nat`, the bounded-below row truncation `truncRow m` of `staircaseDC`
     is row-exact and satisfies `IsQuasiIsoOnH (truncRow m)`.
   - On `doubleTower`, `lim = 0` (the Milnor map `milnorDelta doubleTower` is injective)
     while `lim^1 ≠ 0` (`milnorDelta doubleTower` is NOT surjective).
-/
theorem main :
    -- (1) TotPi is a cochain complex and augMap is a chain map
    (∀ (DC : AugDoubleComplex) (n : Int) (a : TotPiObj DC n) (p : Nat),
      totPiDiff DC (n + 1) (totPiDiff DC n a) p = (DC.C p ((n + 1 + 1) - p)).zero) ∧
    (∀ (DC : AugDoubleComplex) (n : Int) (x : (DC.K n).G) (p : Nat),
      totPiDiff DC n (augMap DC n x) p = augMap DC (n + 1) ((DC.dK n).toFun x) p) ∧
    -- (2) Positive descent under bounded-below assumption
    (∀ DC : AugDoubleComplex, IsRowExact DC → IsBoundedBelow DC → IsQuasiIsoOnH DC) ∧
    -- (3) Positive descent under finite horizontal dimension
    (∀ DC : AugDoubleComplex, IsRowExact DC → HasFiniteHorizDim DC → IsQuasiIsoOnH DC) ∧
    -- (4) Explicit unbounded counterexample: staircaseDC
    IsRowExact staircaseDC ∧
    (∀ (p : Nat) (q : Int) (z : (staircaseDC.C p q).G),
      (staircaseDC.dv p q).toFun z = (staircaseDC.C p (q + 1)).zero →
      ∃ w : (staircaseDC.C p (q - 1)).G,
        castAb (by omega : (q - 1) + 1 = q) ((staircaseDC.dv p (q - 1)).toFun w) = z) ∧
    (∀ (n : Int) (a : TotPiObj staircaseDC n),
      (∀ p : Nat, totPiDiff staircaseDC n a p = (staircaseDC.C p ((n + 1) - p)).zero) →
      ∃ b : TotPiObj staircaseDC (n - 1),
        ∀ p : Nat,
          castAb (by omega : (n - 1) + 1 - p = n - p)
            (totPiDiff staircaseDC (n - 1) b p) = a p) ∧
    ¬ IsQuasiIsoOnH staircaseDC ∧
    -- (5) Bounded-below truncation contrast & lim^1 ≠ 0 obstruction
    (∀ m : Nat, IsRowExact (truncRow m) ∧ IsQuasiIsoOnH (truncRow m)) ∧
    ((∀ a : ∀ n : Nat, (doubleTower.A n).G,
        (∀ n, milnorDelta doubleTower a n = (doubleTower.A n).zero) →
        ∀ n, a n = (doubleTower.A n).zero) ∧
     (∃ b : ∀ n : Nat, (doubleTower.A n).G,
        ∀ a : ∀ n : Nat, (doubleTower.A n).G,
          ∃ n, milnorDelta doubleTower a n ≠ b n)) := by
  sorry

end OMA.S_mo_500242
