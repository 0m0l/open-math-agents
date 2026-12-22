import Mathlib.Init

/-!
# Galois Action on Néron–Severi Groups and Descent of the Kawamata–Morrison Cone Conjecture (MathOverflow 395976)

Question (MathOverflow 395976):
Let `K/k` be a Galois extension with Galois group `Γ` and let `X` be a variety over `k` with
`Pic(X) ≅ Pic(X_K)^Γ` (e.g., `X(k) ≠ ∅` or `Br(k) = 0`).
1. Does the Galois action of `Γ` preserve the numerical class of a line bundle on `X_K`, so that
   `N¹(X) = N¹(X_K)^Γ`? How precisely does `Γ` act on `N¹(X_K)`?
2. Does the Kawamata–Morrison cone conjecture for `X_K` imply that for `X`? Specifically, if
   `Π` is a fundamental domain for `Aut(X_K)` acting on `A^e(X_K)`, is `Π^Γ` a fundamental domain
   for `Aut(X)` acting on `A^e(X) = A^e(X_K)^Γ`?

Mathematical Answer (First-Principles Galois Intersection Theory, Galois Norm Descent, and
Cone-Conjecture Obstructions):
1. **Question 1 — Yes for `N¹` (rationally/over `ℝ`), No integrally**:
   - Because each `σ ∈ Γ` induces a `k`-scheme automorphism of `X_K` preserving intersection
     numbers `(σ^* L · σ^* C) = (L · C)`, the numerically trivial subgroup `Pic^τ(X_K)` is
     `Γ`-stable and `Γ` acts linearly on `Num(X_K) = Pic(X_K)/Pic^τ(X_K)` and `N¹(X_K)`.
   - Base-change compatibility makes `N¹(X) → N¹(X_K)^Γ` injective. For any numerically
     `Γ`-invariant `L ∈ Pic(X_K)` (over a finite Galois group `Γ`), the **Galois norm**
     `N(L) = ∑_{σ ∈ Γ} σ^* L` lies in `Pic(X_K)^Γ ≅ Pic(X)` and satisfies `[N(L)] = |Γ| · [L]`
     in `Num(X_K)`. Dividing by `|Γ|` yields `N¹_ℚ(X) ≅ N¹_ℚ(X_K)^Γ` (hence `N¹(X) = N¹(X_K)^Γ`).
   - **Integral subtlety**: On the integral level `Num(X) → Num(X_K)^Γ` can fail to be surjective
     even when `Pic(X) = Pic(X_K)^Γ`: we construct an explicit `ℤ/2ℤ`-action on `Pic(X_K) = ℤ²`
     with `Pic^τ = {0} × ℤ` where `Num(X_K)^Γ = ℤ` has index-2 image `2ℤ` from `Pic(X_K)^Γ`.
2. **Question 2 — Positive under `Γ`-invariance & faithful action; fails naively in two ways**:
   - **Positive Descent Theorem**: If `Π` is a fundamental domain for `G` on `A^e` whose interior
     `Int(Π)` is `Γ`-invariant (`σ(Int Π) ⊆ Int Π`), then for every `z ∈ (G · Int Π)^Γ`, there
     exist `g ∈ G^Γ` and `w ∈ (Int Π)^Γ` with `z = g · w`, and `(Int Π)^Γ` has disjoint
     `G^Γ`-translates.
   - **Obstruction 1 (Non-`Γ`-invariant fundamental domain)**: For an arbitrary fundamental domain
     `Π`, `Π^Γ` need not cover `A^e(X)` — in fact `Π^Γ` can be **empty** while `(A^e)^Γ` is
     nonempty. We construct an explicit `ℤ/2ℤ`-equivariant `ℤ`-action on `ℤ²` with a valid
     fundamental domain `Π₁` satisfying `Π₁^Γ = ∅` while `(A^e)^Γ ≠ ∅`.
   - **Obstruction 2 (`H¹(Γ, ker)` index obstruction & finite-index recovery)**: Even when `Π`
     descends for the faithful image `G = Im(Aut(X_K) → GL(N¹(X_K)))`, the map
     `Aut(X) = Aut(X_K)^Γ → G^Γ` need not be surjective due to `H¹(Γ, ker)`. We construct an
     explicit `ℤ/2ℤ`-equivariant extension `1 → ℤ/2ℤ → G̃ → ℤ → 1` where `G^Γ = ℤ` but
     `Im(G̃^Γ → G^Γ) = 2ℤ` (index 2), so a single `Π^Γ` does not suffice, whereas a finite union
     of 2 coset translates recovers a fundamental domain.
-/

namespace OMA.S_mo_395976

/-! ### Part 1: Finite Galois Group, Abelian Groups, and Galois-Invariant Intersection Pairing -/

/-- A first-principles abelian group. -/
structure AbGroupData where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero

/-- Natural-number scalar multiplication `n • x` in an abelian group. -/
def nsmul (A : AbGroupData) : Nat → A.Carrier → A.Carrier
  | 0, _ => A.zero
  | n + 1, x => A.add (nsmul A n x) x

/-- Sum of a list of elements in an abelian group. -/
def listSum (A : AbGroupData) : List A.Carrier → A.Carrier
  | [] => A.zero
  | x :: xs => A.add x (listSum A xs)

/-- A finite group `Γ` with explicit enumeration and decidable equality. -/
structure FinGroup where
  G : Type
  one : G
  mul : G → G → G
  inv : G → G
  decEq : DecidableEq G
  elems : List G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_left_inv : ∀ a, mul (inv a) a = one
  mul_right_inv : ∀ a, mul a (inv a) = one
  elems_nonempty : 0 < elems.length
  elems_complete : ∀ g : G, g ∈ elems
  elems_nodup : elems.Nodup

/-- Galois-equivariant intersection pairing `Pic(X_K) × Z_1(X_K) → ℤ`. -/
structure GaloisIntersectionData where
  Γ : FinGroup
  PicK : AbGroupData
  CurveK : Type
  actPic : Γ.G → PicK.Carrier → PicK.Carrier
  actCurve : Γ.G → CurveK → CurveK
  pair : PicK.Carrier → CurveK → Int
  actPic_one : ∀ L, actPic Γ.one L = L
  actPic_mul : ∀ σ τ L, actPic (Γ.mul σ τ) L = actPic σ (actPic τ L)
  actPic_add : ∀ σ L₁ L₂, actPic σ (PicK.add L₁ L₂) = PicK.add (actPic σ L₁) (actPic σ L₂)
  actPic_neg : ∀ σ L, actPic σ (PicK.neg L) = PicK.neg (actPic σ L)
  actCurve_one : ∀ C, actCurve Γ.one C = C
  actCurve_mul : ∀ σ τ C, actCurve (Γ.mul σ τ) C = actCurve σ (actCurve τ C)
  pair_zero_left : ∀ C, pair PicK.zero C = 0
  pair_add_left : ∀ L₁ L₂ C, pair (PicK.add L₁ L₂) C = pair L₁ C + pair L₂ C
  pair_neg_left : ∀ L C, pair (PicK.neg L) C = -(pair L C)
  pair_galois : ∀ σ L C, pair (actPic σ L) (actCurve σ C) = pair L C

/-- Numerically trivial line bundles `Pic^τ(X_K)`: `(L · C) = 0` for all curves `C`. -/
def NumZero (D : GaloisIntersectionData) (L : D.PicK.Carrier) : Prop :=
  ∀ C : D.CurveK, D.pair L C = 0

/-- Numerical equivalence `L₁ ≡ L₂` on `X_K`: `L₁ - L₂ ∈ Pic^τ(X_K)`. -/
def NumEq (D : GaloisIntersectionData) (L₁ L₂ : D.PicK.Carrier) : Prop :=
  NumZero D (D.PicK.add L₁ (D.PicK.neg L₂))

/-- The Galois norm (trace) `N_Γ(L) = ∑_{σ ∈ Γ} σ^* L ∈ Pic(X_K)`. -/
def galoisNorm (D : GaloisIntersectionData) (L : D.PicK.Carrier) : D.PicK.Carrier :=
  listSum D.PicK (D.Γ.elems.map (fun σ => D.actPic σ L))

/-- Cyclic group `ℤ/2ℤ` realized on `Bool` with `xor`. -/
def z2Group : FinGroup where
  G := Bool
  one := false
  mul := xor
  inv := id
  decEq := inferInstance
  elems := [false, true]
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  mul_left_inv := fun a => by cases a <;> rfl
  mul_right_inv := fun a => by cases a <;> rfl
  elems_nonempty := by decide
  elems_complete := fun g => by cases g <;> simp
  elems_nodup := by decide

/-- Concrete `ℤ/2ℤ`-equivariant Picard/numerical model demonstrating failure of integral
surjectivity `Num(X) → Num(X_K)^Γ`: `Pic(X_K) = ℤ²`, `σ(a, b) = (a, a - b)`, `(a, b) · c = a * c`,
so `Num(X_K)^Γ ≅ ℤ` while `Pic(X_K)^Γ = {(2b, b) : b ∈ ℤ}` maps onto `2ℤ ⊊ ℤ`. -/
def integralCounterexample : GaloisIntersectionData where
  Γ := z2Group
  PicK :=
    { Carrier := Int × Int
      zero := (0, 0)
      add := fun x y => (x.1 + y.1, x.2 + y.2)
      neg := fun x => (-x.1, -x.2)
      add_assoc := fun a b c => by
        rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
        exact Prod.ext (Int.add_assoc a1 b1 c1) (Int.add_assoc a2 b2 c2)
      add_comm := fun a b => by
        rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
        exact Prod.ext (Int.add_comm a1 b1) (Int.add_comm a2 b2)
      zero_add := fun a => by
        rcases a with ⟨a1, a2⟩
        exact Prod.ext (Int.zero_add a1) (Int.zero_add a2)
      add_left_neg := fun a => by
        rcases a with ⟨a1, a2⟩
        exact Prod.ext (Int.add_left_neg a1) (Int.add_left_neg a2) }
  CurveK := Int
  actPic := fun σ x => match σ with | false => x | true => (x.1, x.1 - x.2)
  actCurve := fun _ c => c
  pair := fun x c => x.1 * c
  actPic_one := fun _ => rfl
  actPic_mul := fun σ τ x => by
    rcases x with ⟨a, b⟩
    cases σ <;> cases τ
    · rfl
    · rfl
    · rfl
    · exact Prod.ext rfl (by change b = a - (a - b); omega)
  actPic_add := fun σ x y => by
    rcases x with ⟨a1, b1⟩; rcases y with ⟨a2, b2⟩
    cases σ
    · rfl
    · exact Prod.ext rfl (by dsimp only [z2Group]; omega)
  actPic_neg := fun σ x => by
    rcases x with ⟨a, b⟩
    cases σ
    · rfl
    · exact Prod.ext rfl (by dsimp only [z2Group]; omega)
  actCurve_one := fun _ => rfl
  actCurve_mul := fun _ _ _ => rfl
  pair_zero_left := fun c => Int.zero_mul c
  pair_add_left := fun x y c => Int.add_mul x.1 y.1 c
  pair_neg_left := fun x c => Int.neg_mul x.1 c
  pair_galois := fun σ x c => by cases σ <;> rfl

/-! ### Part 2: Kawamata–Morrison Cone Conjecture Descent & Concrete Obstructions -/

/-- A `Γ`-equivariant group action of `G` (modeling `Aut(X_K)` or its image in `GL(N¹(X_K))`)
on a cone `Cone` (modeling `A^e(X_K)`). -/
structure ConeActionData where
  Γ : Type
  G : Type
  Cone : Type
  gOne : G
  gMul : G → G → G
  gInv : G → G
  gMul_assoc : ∀ a b c, gMul (gMul a b) c = gMul a (gMul b c)
  gOne_mul : ∀ a, gMul gOne a = a
  gMul_left_inv : ∀ a, gMul (gInv a) a = gOne
  actGammaCone : Γ → Cone → Cone
  actGammaG : Γ → G → G
  actGCone : G → Cone → Cone
  actGCone_one : ∀ x, actGCone gOne x = x
  actGCone_mul : ∀ g h x, actGCone (gMul g h) x = actGCone g (actGCone h x)
  compat : ∀ σ g x, actGammaCone σ (actGCone g x) = actGCone (actGammaG σ g) (actGammaCone σ x)

/-- Fundamental domain `(Π, Int Π)` for `G` acting on `Cone`:
1. `Int Π ⊆ Π`;
2. `Cone = G · Π`;
3. Disjoint interiors: `Int Π ∩ g(Int Π) ≠ ∅ → g = 1`. -/
def IsFundamentalDomain (A : ConeActionData) (Pi IntPi : A.Cone → Prop) : Prop :=
  (∀ x, IntPi x → Pi x) ∧
  (∀ x, ∃ g w, Pi w ∧ A.actGCone g w = x) ∧
  (∀ g x, IntPi x → IntPi (A.actGCone g x) → g = A.gOne)

/-- Concrete `ℤ/2ℤ`-equivariant cone action `G = ℤ` on `Cone = ℤ²`:
`g^n(u, v) = (u + 2n, v - 2n)`, `σ(u, v) = (v, u)`, `σ · g^n = g^{-n}`. -/
def nonInvCone : ConeActionData where
  Γ := Bool
  G := Int
  Cone := Int × Int
  gOne := 0
  gMul := fun a b => a + b
  gInv := fun a => -a
  gMul_assoc := Int.add_assoc
  gOne_mul := Int.zero_add
  gMul_left_inv := Int.add_left_neg
  actGammaCone := fun σ p => match σ with | false => p | true => (p.2, p.1)
  actGammaG := fun σ n => match σ with | false => n | true => -n
  actGCone := fun n p => (p.1 + 2 * n, p.2 - 2 * n)
  actGCone_one := fun p => by rcases p with ⟨u, v⟩; apply Prod.ext <;> omega
  actGCone_mul := fun g h p => by rcases p with ⟨u, v⟩; apply Prod.ext <;> omega
  compat := fun σ g p => by
    rcases p with ⟨u, v⟩
    cases σ
    · rfl
    · apply Prod.ext <;> dsimp only <;> omega

/-- Non-`Γ`-invariant fundamental domain `Π₁ = {(u, v) : 1 ≤ u - v ≤ 4}` for `nonInvCone`. -/
def nonInvPi (p : Int × Int) : Prop :=
  1 ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ 4

/-- Group multiplication on `G̃ = ℤ × ℤ/2ℤ` (modeling `Aut(X_K)` with finite kernel `ℤ/2ℤ`). -/
def tildeMul (p q : Int × Bool) : Int × Bool :=
  (p.1 + q.1, xor p.2 q.2)

/-- `ℤ/2ℤ`-Galois action on `G̃ = ℤ × ℤ/2ℤ`: `σ(n, b) = (n, b ⊕ (n mod 2))`.
Induces the trivial action on the quotient `G = ℤ` (`Prod.fst`), yet has `Im(G̃^Γ → G^Γ) = 2ℤ`. -/
def tildeAct (σ : Bool) (p : Int × Bool) : Int × Bool :=
  if σ then (p.1, xor p.2 (p.1 % 2 != 0)) else p

/--
**Main Theorem (MathOverflow 395976 — Galois Action on `N¹(X_K)` & Kawamata–Morrison Descent)**:
1. **Galois Action on Numerical Classes & `N¹_ℚ(X) ≅ N¹_ℚ(X_K)^Γ`**:
   - For any `GaloisIntersectionData`, `Γ` preserves `Pic^τ(X_K)` (`NumZero`) and numerical
     equivalence `NumEq`;
   - For any `L ∈ Pic(X_K)`, the Galois norm `galoisNorm D L` is `Γ`-invariant in `Pic(X_K)`, and
     whenever `L` is numerically `Γ`-invariant, `galoisNorm D L ≡ |Γ| • L` (`|Γ| > 0`);
   - Given `Pic(X) → Pic(X_K)` with image `Pic(X_K)^Γ` and compatible curve pullback:
     (a) `Num(X) → Num(X_K)^Γ` is injective (`NumZero (pullback M) → pairX M C = 0`), and
     (b) every numerically `Γ`-invariant `L` has a positive integer multiple `|Γ| • L` lifted from
     `Pic(X)` (yielding `N¹_ℚ(X) ≅ N¹_ℚ(X_K)^Γ`);
   - **Integral obstruction**: In `integralCounterexample`, `L = (1, 0)` is numerically
     `Γ`-invariant yet no `Γ`-invariant element of `Pic(X_K)` is numerically equivalent to `L`.
2. **Kawamata–Morrison Cone Conjecture Descent & Obstructions**:
   - **Positive Descent**: If `(Pi, IntPi)` is a fundamental domain for `G` on `Cone` with
     `Γ`-invariant interior `IntPi`, then every `z ∈ (G · IntPi)^Γ` lies in `G^Γ · (IntPi)^Γ`,
     and `(IntPi)^Γ` has disjoint `G^Γ`-translates;
   - **Obstruction 1 (Non-`Γ`-invariant `Π`)**: `nonInvPi` is a fundamental domain for `nonInvCone`
     with `(nonInvCone.Cone)^Γ` nonempty and `G^Γ = {0}`, yet `(nonInvPi)^Γ = ∅`;
   - **Obstruction 2 (`H¹(Γ, ker)` index obstruction & finite-index recovery)**: `tildeAct` is an
     involutive group automorphism of `G̃ = ℤ × ℤ/2ℤ` projecting to the trivial action on `G = ℤ`,
     `1 ∈ G^Γ` admits no `Γ`-invariant lift in `G̃^Γ`, and `Im(G̃^Γ → G^Γ)` has index 2 in `G^Γ`
     (every `n ∈ G^Γ` equals `m` or `m + 1` for some `(m, b) ∈ G̃^Γ`).
-/
theorem main :
    -- Part 1a: Galois invariance of Pic^τ and NumEq, and Galois norm descent
    (∀ (D : GaloisIntersectionData),
      (∀ σ L, NumZero D L → NumZero D (D.actPic σ L)) ∧
      (∀ σ L₁ L₂, NumEq D L₁ L₂ → NumEq D (D.actPic σ L₁) (D.actPic σ L₂)) ∧
      (∀ L σ, D.actPic σ (galoisNorm D L) = galoisNorm D L) ∧
      (∀ L, (∀ σ, NumEq D (D.actPic σ L) L) →
        NumEq D (galoisNorm D L) (nsmul D.PicK D.Γ.elems.length L)) ∧
      (∀ (PicX : Type) (CurveX : Type)
         (pullback : PicX → D.PicK.Carrier)
         (curvePB : CurveX → D.CurveK)
         (pairX : PicX → CurveX → Int),
         (∀ M C, pairX M C = D.pair (pullback M) (curvePB C)) →
         (∀ L, (∀ σ, D.actPic σ L = L) → ∃ M, pullback M = L) →
         (∀ M, NumZero D (pullback M) → ∀ C, pairX M C = 0) ∧
         (∀ L, (∀ σ, NumEq D (D.actPic σ L) L) →
           ∃ M, NumEq D (pullback M) (nsmul D.PicK D.Γ.elems.length L)))) ∧
    -- Part 1b: Concrete integral failure counterexample
    ((∀ σ, NumEq integralCounterexample (integralCounterexample.actPic σ ((1 : Int), (0 : Int))) ((1 : Int), (0 : Int))) ∧
     (¬ ∃ M, (∀ σ, integralCounterexample.actPic σ M = M) ∧
             NumEq integralCounterexample M ((1 : Int), (0 : Int)))) ∧
    -- Part 2a: Positive descent under Γ-invariant interior
    (∀ (A : ConeActionData) (Pi IntPi : A.Cone → Prop),
      IsFundamentalDomain A Pi IntPi →
      (∀ σ x, IntPi x → IntPi (A.actGammaCone σ x)) →
      (∀ z, (∀ σ, A.actGammaCone σ z = z) →
        (∃ g w, IntPi w ∧ A.actGCone g w = z) →
        ∃ g w, (∀ σ, A.actGammaG σ g = g) ∧ IntPi w ∧
               (∀ σ, A.actGammaCone σ w = w) ∧ A.actGCone g w = z) ∧
      (∀ g x, IntPi x → (∀ σ, A.actGammaCone σ x = x) →
        IntPi (A.actGCone g x) → g = A.gOne)) ∧
    -- Part 2b: Obstruction 1 (non-Γ-invariant fundamental domain has Π^Γ = ∅)
    (IsFundamentalDomain nonInvCone nonInvPi nonInvPi ∧
     (∃ z, ∀ σ, nonInvCone.actGammaCone σ z = z) ∧
     (∀ g, (∀ σ, nonInvCone.actGammaG σ g = g) → g = nonInvCone.gOne) ∧
     (¬ ∃ w, nonInvPi w ∧ ∀ σ, nonInvCone.actGammaCone σ w = w)) ∧
    -- Part 2c: Obstruction 2 (H¹(Γ, ker) index-2 obstruction & finite-index recovery)
    ((∀ p, tildeAct true (tildeAct true p) = p) ∧
     (∀ p q, tildeAct true (tildeMul p q) = tildeMul (tildeAct true p) (tildeAct true q)) ∧
     (∀ σ p, (tildeAct σ p).1 = p.1) ∧
     (¬ ∃ b : Bool, tildeAct true (1, b) = (1, b)) ∧
     (∀ n : Int, ∃ m : Int, ∃ b : Bool,
       tildeAct true (m, b) = (m, b) ∧ (n = m ∨ n = m + 1))) := by
  sorry

end OMA.S_mo_395976
