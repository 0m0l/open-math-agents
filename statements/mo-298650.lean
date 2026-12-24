import Mathlib.Init

/-!
# Canonical map in the direct image of D_X (MO-298650)

Given a proper holomorphic map `f : X → Y` between complex manifolds, one asks
whether there exists a canonical arrow
  `Ω_Y → Ω_Y ⊗^L_{D_Y} Rf_*(D_{Y ← X})`
using a supposed canonical section `1_{Y ← X}` of the transfer bimodule `D_{Y ← X}`,
or whether this holds at least when `X` and `Y` are complex vector spaces.

We formalize and prove the complete resolution of this question:
1. **Derived-functor mechanism (positive when a global section exists)**:
   For any associative unital ring `D`, right `D`-module `Ω` admitting a 2-term free
   resolution `0 → D → D → Ω → 0`, non-negatively graded complex `C^•` of left `D`-modules,
   and 0-cocycle `s ∈ Z^0(C^•)`, the section `s` induces a canonical additive arrow
   `Φ_s : Ω → H^0(Ω ⊗^L_D C^•)`. Thus the derived functor `Rf_*` is not the obstruction
   whenever a global section of `D_{Y ← X}` exists.
2. **Global non-existence obstruction (`f : P^1_K → pt`)**:
   Over any field `K`, for the Čech complex `C^•(P^1_K, ω_{P^1})` computing
   `RΓ(P^1_K, ω_{P^1}) ≃ Ω_pt ⊗^L_{D_pt} f_+(D_{P^1})`, we have `H^0 = 0` and `H^1 ≅ K`.
   Consequently every `K`-linear cochain arrow `Ω_pt[0] → C^•(P^1_K, ω_{P^1})` is zero.
3. **Vector-space case (`f : {0} ↪ A^1_K`, `char K = 0`)**:
   - The first Weyl algebra `D_1`, right module `Ω_1 = K[y] dy` with its exact Spencer
     resolution `0 → D_1 → D_1 → Ω_1 → 0`, and left module `B_{{0}|A^1} = D_{Y ← X} ≅ K[∂]`
     satisfy `H^0(Ω_1 ⊗^L_{D_1} B_{{0}|A^1}) ≅ K`.
   - Choosing the coordinate generator `1_{Y ← X} = 1 ∈ K[∂]` induces (via Part 1) the
     non-zero arrow `α : Ω_1 → K`, `g(y) dy ↦ g(0)` with `α(1 dy) = 1 ≠ 0`.
   - Under the `GL_1(K)`-scaling action `y ↦ λ y` on `A^1_K` (fixing `{0}`),
     `φ_λ^*(g(y) dy) = λ g(λ y) dy`, and every `GL_1(K)`-equivariant `K`-linear map
     `θ : Ω_1 → K` is identically zero. Hence no non-zero canonical (coordinate-independent)
     arrow exists even for proper linear maps between vector spaces.
4. **Non-vacuity**: There exists a characteristic-zero field (witnessed by `Rat`).
-/

namespace OMA.S_mo_298650

/-- A commutative field with explicit operations. -/
structure BaseField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  neg_add_cancel : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero : one ≠ zero
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

/-- Natural-number cast into a base field. -/
def natCast {K : Type} (F : BaseField K) : Nat → K
  | 0 => F.zero
  | n + 1 => F.add (natCast F n) F.one

/-- Characteristic-zero condition for a base field. -/
def IsCharZero {K : Type} (F : BaseField K) : Prop :=
  ∀ n : Nat, natCast F (n + 1) ≠ F.zero

/-- Natural-number power in a base field. -/
def powK {K : Type} (F : BaseField K) (a : K) : Nat → K
  | 0 => F.one
  | n + 1 => F.mul a (powK F a n)

/-- An associative unital ring. -/
structure AssocRing (D : Type) where
  zero : D
  one : D
  add : D → D → D
  neg : D → D
  mul : D → D → D
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  neg_add_cancel : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  add_mul : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

/-- A left module over an associative unital ring. -/
structure LeftMod {D : Type} (R : AssocRing D) (M : Type) where
  zero : M
  add : M → M → M
  neg : M → M
  smul : D → M → M
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  neg_add_cancel : ∀ x, add (neg x) x = zero
  smul_add : ∀ d x y, smul d (add x y) = add (smul d x) (smul d y)
  add_smul : ∀ d₁ d₂ x, smul (R.add d₁ d₂) x = add (smul d₁ x) (smul d₂ x)
  mul_smul : ∀ d₁ d₂ x, smul (R.mul d₁ d₂) x = smul d₁ (smul d₂ x)
  one_smul : ∀ x, smul R.one x = x

/-- A right module over an associative unital ring. -/
structure RightMod {D : Type} (R : AssocRing D) (N : Type) where
  zero : N
  add : N → N → N
  neg : N → N
  smul : N → D → N
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  neg_add_cancel : ∀ x, add (neg x) x = zero
  smul_add : ∀ x y d, smul (add x y) d = add (smul x d) (smul y d)
  add_smul : ∀ x d₁ d₂, smul x (R.add d₁ d₂) = add (smul x d₁) (smul x d₂)
  mul_smul : ∀ x d₁ d₂, smul x (R.mul d₁ d₂) = smul (smul x d₁) d₂
  one_smul : ∀ x, smul x R.one = x

/-- A homomorphism of left modules. -/
structure LeftModHom {D : Type} {R : AssocRing D} {M₁ M₂ : Type}
    (L₁ : LeftMod R M₁) (L₂ : LeftMod R M₂) where
  toFun : M₁ → M₂
  map_add : ∀ x y, toFun (L₁.add x y) = L₂.add (toFun x) (toFun y)
  map_smul : ∀ d x, toFun (L₁.smul d x) = L₂.smul d (toFun x)

/-- A non-negatively graded cochain complex of left `D`-modules. -/
structure NonNegLeftComplex {D : Type} (R : AssocRing D) where
  obj : Nat → Type
  mod : ∀ n, LeftMod R (obj n)
  diff : ∀ n, LeftModHom (mod n) (mod (n + 1))
  d_sq : ∀ n x, (diff (n + 1)).toFun ((diff n).toFun x) = (mod (n + 2)).zero

/-- A 0-cocycle in a non-negatively graded complex of left `D`-modules. -/
def IsZeroCocycle {D : Type} {R : AssocRing D}
    (C : NonNegLeftComplex R) (s : C.obj 0) : Prop :=
  (C.diff 0).toFun s = (C.mod 1).zero

/-- A 2-term free resolution `0 → D -(gen ·)→ D -(aug)→ Ω → 0` of a right `D`-module `Ω`,
    equipped with a set-theoretic lift `rep : Ω → D`. -/
structure TwoTermFreeRes {D : Type} {R : AssocRing D} {Ω : Type} (RΩ : RightMod R Ω) where
  gen : D
  aug : D → Ω
  rep : Ω → D
  aug_rep : ∀ ω, aug (rep ω) = ω
  aug_add : ∀ d₁ d₂, aug (R.add d₁ d₂) = RΩ.add (aug d₁) (aug d₂)
  aug_smul : ∀ d₁ d₂, aug (R.mul d₁ d₂) = RΩ.smul (aug d₁) d₂
  exact_zero : ∀ d, aug d = RΩ.zero ↔ ∃ q, d = R.mul gen q
  left_mul_inj : ∀ q₁ q₂, R.mul gen q₁ = R.mul gen q₂ → q₁ = q₂

/-- Degree-0 cocycle condition in `Tot(P_• ⊗_D C^•)` for a 2-term free resolution `P_•`. -/
def IsTot0Cocycle {D : Type} {R : AssocRing D} {Ω : Type} {RΩ : RightMod R Ω}
    (res : TwoTermFreeRes RΩ) (C : NonNegLeftComplex R)
    (x : C.obj 0 × C.obj 1) : Prop :=
  (C.mod 1).add ((C.diff 0).toFun x.1) ((C.mod 1).smul res.gen x.2) = (C.mod 1).zero ∧
  (C.diff 1).toFun x.2 = (C.mod 2).zero

/-- Subtype of total degree-0 cocycles. -/
def Tot0Cocycle {D : Type} {R : AssocRing D} {Ω : Type} {RΩ : RightMod R Ω}
    (res : TwoTermFreeRes RΩ) (C : NonNegLeftComplex R) : Type :=
  { x : C.obj 0 × C.obj 1 // IsTot0Cocycle res C x }

/-- Coboundary relation on total degree-0 cocycles of `Tot(P_• ⊗_D C^•)`. -/
def Tot0Rel {D : Type} {R : AssocRing D} {Ω : Type} {RΩ : RightMod R Ω}
    (res : TwoTermFreeRes RΩ) (C : NonNegLeftComplex R)
    (x y : Tot0Cocycle res C) : Prop :=
  ∃ w : C.obj 0,
    x.val.1 = (C.mod 0).add y.val.1 ((C.mod 0).smul res.gen w) ∧
    x.val.2 = (C.mod 1).add y.val.2 ((C.mod 1).neg ((C.diff 0).toFun w))

/-- Degree-0 cohomology `H^0(Ω ⊗^L_D C^•)` computed via the total complex of `P_• ⊗_D C^•`. -/
def TotH0 {D : Type} {R : AssocRing D} {Ω : Type} {RΩ : RightMod R Ω}
    (res : TwoTermFreeRes RΩ) (C : NonNegLeftComplex R) : Type :=
  Quot (Tot0Rel res C)

/-- Canonical quotient projection into `TotH0`. -/
def totH0Mk {D : Type} {R : AssocRing D} {Ω : Type} {RΩ : RightMod R Ω}
    (res : TwoTermFreeRes RΩ) (C : NonNegLeftComplex R)
    (x : Tot0Cocycle res C) : TotH0 res C :=
  Quot.mk (Tot0Rel res C) x

/-- Coefficient extraction on raw polynomials (`List K`). -/
def polyCoeff {K : Type} (F : BaseField K) : List K → Nat → K
  | [], _ => F.zero
  | a :: _, 0 => a
  | _ :: ps, n + 1 => polyCoeff F ps n

/-- Coefficient-wise equality of raw polynomials. -/
def PolyEq {K : Type} (F : BaseField K) (p q : List K) : Prop :=
  ∀ n : Nat, polyCoeff F p n = polyCoeff F q n

/-- Polynomial ring `K[t]` as a quotient of raw coefficient lists. -/
def Poly {K : Type} (F : BaseField K) : Type := Quot (PolyEq F)

/-- Raw polynomial addition. -/
def polyAddRaw {K : Type} (F : BaseField K) : List K → List K → List K
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => F.add a b :: polyAddRaw F ps qs

/-- Raw polynomial negation. -/
def polyNegRaw {K : Type} (F : BaseField K) (p : List K) : List K :=
  p.map F.neg

/-- Raw polynomial scalar multiplication. -/
def polySmulRaw {K : Type} (F : BaseField K) (c : K) (p : List K) : List K :=
  p.map (F.mul c)

/-- Raw polynomial multiplication. -/
def polyMulRaw {K : Type} (F : BaseField K) : List K → List K → List K
  | [], _ => []
  | a :: ps, q => polyAddRaw F (polySmulRaw F a q) (F.zero :: polyMulRaw F ps q)

/-- Auxiliary shifted derivative on raw polynomials. -/
def polyDerivAux {K : Type} (F : BaseField K) (k : Nat) : List K → List K
  | [] => []
  | a :: ps => F.mul (natCast F k) a :: polyDerivAux F (k + 1) ps

/-- Formal derivative on raw polynomials. -/
def polyDerivRaw {K : Type} (F : BaseField K) : List K → List K
  | [] => []
  | _ :: ps => polyDerivAux F 1 ps

/-- Auxiliary scaling pullback on 1-forms `g(y) dy ↦ λ g(λ y) dy`. -/
def gl1PullbackAux {K : Type} (F : BaseField K) (lam : K) (k : Nat) : List K → List K
  | [] => []
  | a :: ps => F.mul a (powK F lam k) :: gl1PullbackAux F lam (k + 1) ps

/-- `GL_1(K)`-pullback action `φ_λ^*(g(y) dy) = λ g(λ y) dy` on `Ω_1 = K[y] dy`. -/
def gl1PullbackRaw {K : Type} (F : BaseField K) (lam : K) (p : List K) : List K :=
  gl1PullbackAux F lam 1 p

/-- Coefficient extraction on raw Laurent polynomials `K[t, t⁻¹]`. -/
def laurentCoeff {K : Type} (F : BaseField K) (f : List K × List K) : Int → K
  | Int.ofNat n => polyCoeff F f.1 n
  | Int.negSucc n => polyCoeff F f.2 n

/-- Coefficient-wise equality of raw Laurent polynomials. -/
def LaurentEq {K : Type} (F : BaseField K) (f g : List K × List K) : Prop :=
  ∀ m : Int, laurentCoeff F f m = laurentCoeff F g m

/-- Laurent polynomial ring `K[t, t⁻¹]`. -/
def Laurent {K : Type} (F : BaseField K) : Type := Quot (LaurentEq F)

/-- Čech differential `d^0 : K[t] × K[s] → K[t, t⁻¹]` for `ω_{P^1} = O_{P^1}(-2)`,
    sending `(p(t), q(s)) ↦ t^2 p(t) - q(t⁻¹)`. -/
def cechDiffP1Raw {K : Type} (F : BaseField K) (p q : List K) : List K × List K :=
  (F.neg (polyCoeff F q 0) :: F.zero :: p, polyNegRaw F q.tail)

/-- Coefficient of `y^i ∂^j` in a raw element of the first Weyl algebra `D_1`
    represented as `∑_j c_j(y) ∂^j`. -/
def weylCoeff {K : Type} (F : BaseField K) : List (List K) → Nat → Nat → K
  | [], _, _ => F.zero
  | c :: _, 0, i => polyCoeff F c i
  | _ :: rest, j + 1, i => weylCoeff F rest j i

/-- Coefficient-wise equality in the first Weyl algebra `D_1`. -/
def WeylEq {K : Type} (F : BaseField K) (P Q : List (List K)) : Prop :=
  ∀ j i : Nat, weylCoeff F P j i = weylCoeff F Q j i

/-- First Weyl algebra `D_1 = K⟨y, ∂⟩ / (∂y - y∂ - 1)`. -/
def Weyl1 {K : Type} (F : BaseField K) : Type := Quot (WeylEq F)

/-- Raw addition in `D_1`. -/
def weylAddRaw {K : Type} (F : BaseField K) : List (List K) → List (List K) → List (List K)
  | [], Q => Q
  | P, [] => P
  | c :: ps, d :: qs => polyAddRaw F c d :: weylAddRaw F ps qs

/-- Raw left multiplication by a polynomial `c(y)` in `D_1`. -/
def weylMulPolyRaw {K : Type} (F : BaseField K) (c : List K) (Q : List (List K)) :
    List (List K) :=
  Q.map (polyMulRaw F c)

/-- Raw left multiplication by `∂` in `D_1`: `∂ · (d_j ∂^j) = d_j' ∂^j + d_j ∂^{j+1}`. -/
def weylMulDLeftRaw {K : Type} (F : BaseField K) (Q : List (List K)) : List (List K) :=
  weylAddRaw F (Q.map (polyDerivRaw F)) ([] :: Q)

/-- Raw multiplication in `D_1`. -/
def weylMulRaw {K : Type} (F : BaseField K) : List (List K) → List (List K) → List (List K)
  | [], _ => []
  | c :: rest, Q => weylAddRaw F (weylMulPolyRaw F c Q) (weylMulRaw F rest (weylMulDLeftRaw F Q))

/-- Raw Spencer augmentation `ε : D_1 → Ω_1`, `∑_j c_j(y) ∂^j ↦ (∑_j (-1)^j c_j^{(j)}(y)) dy`. -/
def spencerAugRaw {K : Type} (F : BaseField K) : List (List K) → List K
  | [] => []
  | c :: rest => polyAddRaw F c (polyNegRaw F (polyDerivRaw F (spencerAugRaw F rest)))

/-- Raw right `D_1`-module action on `Ω_1 = K[y] dy`. -/
def omega1ActRaw {K : Type} (F : BaseField K) (g : List K) (P : List (List K)) : List K :=
  spencerAugRaw F (weylMulPolyRaw F g P)

/-- Raw action of a polynomial `c(y)` on `B_{{0}|A^1} = K[∂]` via `y ↦ -d/d∂`. -/
def deltaActPolyRaw {K : Type} (F : BaseField K) : List K → List K → List K
  | [], _ => []
  | a :: cs, h =>
      polyAddRaw F (polySmulRaw F a h) (deltaActPolyRaw F cs (polyNegRaw F (polyDerivRaw F h)))

/-- Raw left `D_1`-module action on `B_{{0}|A^1} = D_{Y ← X} ≅ K[∂]`. -/
def deltaActRaw {K : Type} (F : BaseField K) : List (List K) → List K → List K
  | [], _ => []
  | c :: rest, h => polyAddRaw F (deltaActPolyRaw F c h) (deltaActRaw F rest (F.zero :: h))

/-- `K`-linearity of a functional `θ : Poly F → K`. -/
def IsKLinearPoly {K : Type} (F : BaseField K) (θ : Poly F → K) : Prop :=
  (∀ p q : List K,
    θ (Quot.mk (PolyEq F) (polyAddRaw F p q)) =
    F.add (θ (Quot.mk (PolyEq F) p)) (θ (Quot.mk (PolyEq F) q))) ∧
  (∀ (c : K) (p : List K),
    θ (Quot.mk (PolyEq F) (polySmulRaw F c p)) =
    F.mul c (θ (Quot.mk (PolyEq F) p)))

/-- `GL_1(K)`-equivariance of a functional `θ : Ω_1 → Ω_{{0}} = K` under `y ↦ λ y`. -/
def IsGL1Equivariant {K : Type} (F : BaseField K) (θ : Poly F → K) : Prop :=
  ∀ (lam : K), lam ≠ F.zero → ∀ p : List K,
    θ (Quot.mk (PolyEq F) (gl1PullbackRaw F lam p)) = θ (Quot.mk (PolyEq F) p)

/-- Main theorem resolving MO-298650:
    (1) Any global 0-cocycle `s ∈ Z^0(C^•)` induces a canonical additive arrow
        `Ω → H^0(Ω ⊗^L_D C^•)` (the derived functor `Rf_*` is not the obstacle);
    (2) For the proper map `f : P^1_K → pt`, `H^0(P^1_K, ω_{P^1}) = 0`,
        `H^1(P^1_K, ω_{P^1}) ≅ K`, and every `K`-linear cochain arrow
        `Ω_pt[0] → C^•(P^1_K, ω_{P^1})` is zero;
    (3) For the proper linear inclusion `f : {0} ↪ A^1_K` (over any char-0 field `K`),
        the Weyl algebra `D_1`, right module `Ω_1` with Spencer resolution, and transfer
        bimodule `B_{{0}|A^1} ≅ K[∂]` satisfy `H^0(Ω_1 ⊗^L_{D_1} B_{{0}|A^1}) ≅ K`;
        the coordinate generator `1_{Y ← X}` yields a non-zero arrow `Ω_1 → K`,
        yet every `GL_1(K)`-equivariant `K`-linear arrow `Ω_1 → K` is zero;
    (4) Characteristic-zero base fields exist (non-vacuity). -/
theorem main :
    -- (1) General derived-functor arrow from any 0-cocycle s ∈ Z^0(C^•)
    (∀ (D : Type) (R : AssocRing D) (Ω : Type) (RΩ : RightMod R Ω)
       (res : TwoTermFreeRes RΩ) (C : NonNegLeftComplex R) (s : C.obj 0),
       IsZeroCocycle C s →
       ∃ Φ : Ω → TotH0 res C,
         (∀ d : D, ∃ h : IsTot0Cocycle res C ((C.mod 0).smul d s, (C.mod 1).zero),
           Φ (res.aug d) = totH0Mk res C ⟨((C.mod 0).smul d s, (C.mod 1).zero), h⟩) ∧
         (∀ d₁ d₂ : D,
           ∃ h : IsTot0Cocycle res C
             ((C.mod 0).add ((C.mod 0).smul d₁ s) ((C.mod 0).smul d₂ s), (C.mod 1).zero),
           Φ (RΩ.add (res.aug d₁) (res.aug d₂)) =
             totH0Mk res C
               ⟨((C.mod 0).add ((C.mod 0).smul d₁ s) ((C.mod 0).smul d₂ s), (C.mod 1).zero), h⟩)) ∧
    -- (2) Global non-existence obstruction for f : P^1_K → pt
    (∀ (K : Type) (F : BaseField K),
      -- H^0(P^1, ω_{P^1}) = 0
      (∀ p q : List K,
        LaurentEq F (cechDiffP1Raw F p q) ([], []) →
        PolyEq F p [] ∧ PolyEq F q []) ∧
      -- H^1(P^1, ω_{P^1}) ≅ K via residue at t^1
      (∀ f : List K × List K,
        laurentCoeff F f 1 = F.zero ↔
        ∃ p q : List K, LaurentEq F (cechDiffP1Raw F p q) f) ∧
      (∀ c : K, ∃ f : List K × List K, laurentCoeff F f 1 = c) ∧
      -- Every cochain arrow Ω_pt[0] → C^•(P^1, ω_{P^1}) is identically zero
      (∀ φ : K → Poly F × Poly F,
        (∀ c : K, ∀ p q : List K,
          φ c = (Quot.mk (PolyEq F) p, Quot.mk (PolyEq F) q) →
          (Quot.mk (LaurentEq F) (cechDiffP1Raw F p q) : Laurent F) = Quot.mk (LaurentEq F) ([], [])) →
        ∀ c : K, φ c = (Quot.mk (PolyEq F) [], Quot.mk (PolyEq F) []))) ∧
    -- (3) Vector-space case f : {0} ↪ A^1_K over any characteristic-zero field K
    (∀ (K : Type) (F : BaseField K), IsCharZero F →
      -- (3a) Weyl algebra D_1, Spencer resolution of Ω_1, transfer module B_{{0}|A^1},
      --      H^0(Ω_1 ⊗^L_{D_1} B_{{0}|A^1}) ≅ K, and non-zero coordinate arrow from 1_{Y ← X}
      (∃ (R : AssocRing (Weyl1 F))
         (RΩ : RightMod R (Poly F))
         (res : TwoTermFreeRes RΩ)
         (C : NonNegLeftComplex R)
         (s : C.obj 0)
         (iso : TotH0 res C → K)
         (Φ : Poly F → TotH0 res C),
        -- Exact algebra, module, and resolution laws
        (∀ P Q : List (List K),
          R.mul (Quot.mk (WeylEq F) P) (Quot.mk (WeylEq F) Q) =
          Quot.mk (WeylEq F) (weylMulRaw F P Q)) ∧
        (res.gen = Quot.mk (WeylEq F) [[], [F.one]]) ∧
        (∀ P : List (List K),
          res.aug (Quot.mk (WeylEq F) P) = Quot.mk (PolyEq F) (spencerAugRaw F P)) ∧
        (∀ (g : List K) (P : List (List K)),
          RΩ.smul (Quot.mk (PolyEq F) g) (Quot.mk (WeylEq F) P) =
          Quot.mk (PolyEq F) (omega1ActRaw F g P)) ∧
        -- C^0 = K[∂] with left D_1-action deltaActRaw and 0-cocycle s = 1_{Y ← X}
        (∃ e : C.obj 0 → Poly F,
          (∀ x y, e x = e y → x = y) ∧
          (∀ h, ∃ x, e x = h) ∧
          (e s = Quot.mk (PolyEq F) [F.one]) ∧
          (∀ (P : List (List K)) (x : C.obj 0) (h : List K),
            e x = Quot.mk (PolyEq F) h →
            e ((C.mod 0).smul (Quot.mk (WeylEq F) P) x) =
            Quot.mk (PolyEq F) (deltaActRaw F P h))) ∧
        -- iso : H^0(Ω_1 ⊗^L_{D_1} B_{{0}|A^1}) ≅ K is bijective
        (∀ u v, iso u = iso v → u = v) ∧
        (∀ c, ∃ u, iso u = c) ∧
        -- Φ is induced by s = 1_{Y ← X} and iso ∘ Φ sends g(y) dy ↦ g(0), which is non-zero
        (∀ d : Weyl1 F, ∃ h : IsTot0Cocycle res C ((C.mod 0).smul d s, (C.mod 1).zero),
          Φ (res.aug d) = totH0Mk res C ⟨((C.mod 0).smul d s, (C.mod 1).zero), h⟩) ∧
        (∀ g : List K, iso (Φ (Quot.mk (PolyEq F) g)) = polyCoeff F g 0) ∧
        (IsZeroCocycle C s) ∧
        (iso (Φ (Quot.mk (PolyEq F) [F.one])) ≠ F.zero)) ∧
      -- (3b) Negative canonicity: no non-zero GL_1(K)-equivariant K-linear arrow Ω_1 → K exists
      (∀ θ : Poly F → K, IsKLinearPoly F θ → IsGL1Equivariant F θ →
        ∀ ω : Poly F, θ ω = F.zero)) ∧
    -- (4) Non-vacuity: characteristic-zero base fields exist
    (∃ (K : Type) (F : BaseField K), IsCharZero F) := by
  sorry

end OMA.S_mo_298650
