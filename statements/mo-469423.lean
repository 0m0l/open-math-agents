import Mathlib.Logic.Basic

/-!
# Finiteness of the Brauer group for a one-dimensional scheme proper over Spec(Z)

Source: https://mathoverflow.net/questions/469423 (CC BY-SA 4.0).

Following Grothendieck (Le groupe de Brauer III, Remark 2.5 c), the finiteness of
Br(X) for a one-dimensional scheme X proper over Spec(Z) follows from the
Albert-Brauer-Hasse-Noether (ABHN) theorem in three steps:
1. Reduction to X_red via nilpotent invariance for dim(X) = 1.
2. Normalization pi : X_tilde -> X_red splits into finitely many normal integral
   components (smooth proper curves over finite fields and spectra of rings of
   integers O_K of number fields). By ABHN and local vanishing at finite and
   complex places, Br(O_K) embeds into the even-parity subgroup of (Z/2Z)^{r_1},
   which has exact cardinality 2^{max(r_1 - 1, 0)}.
3. The exact sequence H^1(X_red, Q) -> Br(X_red) -> Br(X_tilde), where the
   cokernel skyscraper sheaf Q = (pi_* G_m) / G_m is supported on finitely many
   closed points with finite local cohomology, yields an explicit finite bound on
   Br(X).
-/

namespace OMA.S_mo_469423

/-- Additive abelian group structure (first-principles, minimal imports). -/
structure AbGroup where
  G : Type
  zero : G
  add : G → G → G
  neg : G → G
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero

/-- Homomorphism of abelian groups. -/
structure AbHom (A B : AbGroup) where
  toFun : A.G → B.G
  map_add : ∀ a b, toFun (A.add a b) = B.add (toFun a) (toFun b)

/-- Injectivity of a function. -/
def IsInjective {α β : Type} (f : α → β) : Prop :=
  ∀ x y, f x = f y → x = y

/-- Exactness of `A -> B -> C` at the middle abelian group `B`. -/
def IsExact {A B C : AbGroup} (f : AbHom A B) (g : AbHom B C) : Prop :=
  (∀ a, g.toFun (f.toFun a) = C.zero) ∧
  (∀ b, g.toFun b = C.zero → ∃ a, f.toFun a = b)

/-- Explicit finite cardinality bound via an injection into `Fin N`. -/
def IsFiniteBound (α : Type) (N : Nat) : Prop :=
  ∃ enc : α → Fin N, IsInjective enc

/-- Pigeonhole cardinality bound `|α| <= N`: every family of `N + 1` elements
    of `α` has a collision. -/
def CardLe (α : Type) (N : Nat) : Prop :=
  ∀ φ : Fin (N + 1) → α, ∃ i j : Fin (N + 1), i ≠ j ∧ φ i = φ j

/-- Auxiliary prefix XOR of a bit vector `v : Fin n -> Bool`. -/
def xorBitsAux : ∀ (k n : Nat), k ≤ n → (Fin n → Bool) → Bool
  | 0, _, _, _ => false
  | k + 1, n, h, v => xor (xorBitsAux k n (Nat.le_of_succ_le h) v) (v ⟨k, h⟩)

/-- Sum of local real invariants in `Z/2Z` across `n` real places. -/
def xorBits {n : Nat} (v : Fin n → Bool) : Bool :=
  xorBitsAux n n (Nat.le_refl n) v

/-- Kernel of the ABHN invariant sum on `(Z/2Z)^r`: even-parity bit vectors. -/
def EvenBits (r : Nat) : Type :=
  {v : Fin r → Bool // xorBits v = false}

/-- Exact size `2^{max(r - 1, 0)}` of the ABHN real-place kernel for `r` real places. -/
def realPlaceBound (r : Nat) : Nat :=
  2 ^ (r - 1)

/-- Auxiliary prefix product of `f : Fin n -> Nat`. -/
def prodFinAux : ∀ (k n : Nat), k ≤ n → (Fin n → Nat) → Nat
  | 0, _, _, _ => 1
  | k + 1, n, h, f => prodFinAux k n (Nat.le_of_succ_le h) f * f ⟨k, h⟩

/-- Product `f(0) * ... * f(n - 1)` of natural numbers over `Fin n`. -/
def prodFin {n : Nat} (f : Fin n → Nat) : Nat :=
  prodFinAux n n (Nat.le_refl n) f

/-- ABHN data for the Brauer group of a normal integral 1-dimensional proper
    Z-scheme component (either `Spec(O_K)` with `r1` real places, or a smooth
    proper curve over a finite field with `r1 = 0`). -/
structure ABHNIntegralData where
  BrO : AbGroup
  BrK : AbGroup
  incl : AbHom BrO BrK
  incl_inj : IsInjective incl.toFun
  r1 : Nat
  realInv : BrK.G → (Fin r1 → Bool)
  abhn_unramified_inj : ∀ x y : BrO.G,
    realInv (incl.toFun x) = realInv (incl.toFun y) → incl.toFun x = incl.toFun y
  abhn_sum_zero : ∀ x : BrO.G, xorBits (realInv (incl.toFun x)) = false

/-- Brauer group data for a general 1-dimensional scheme `X` proper over `Spec(Z)`
    in Grothendieck's Remark 2.5(c): reduction to `X_red`, normalization into
    finitely many normal components `X_tilde_j`, and the skyscraper exact sequence
    `H^1(X_red, Q) -> Br(X_red) -> Br(X_tilde)`. -/
structure ProperOneDimZSchemeBrauerData where
  BrX : AbGroup
  BrXred : AbGroup
  redMap : AbHom BrX BrXred
  red_inj : IsInjective redMap.toFun
  numComp : Nat
  comp : Fin numComp → ABHNIntegralData
  BrNorm : AbGroup
  normDecomp : BrNorm.G → (∀ j : Fin numComp, (comp j).BrO.G)
  normDecomp_inj : IsInjective normDecomp
  numSing : Nat
  stalkH1 : Fin numSing → Type
  stalkBound : Fin numSing → Nat
  stalkFin : ∀ z : Fin numSing, IsFiniteBound (stalkH1 z) (stalkBound z)
  H1Q : AbGroup
  h1Decomp : H1Q.G → (∀ z : Fin numSing, stalkH1 z)
  h1Decomp_inj : IsInjective h1Decomp
  delta : AbHom H1Q BrXred
  pullback : AbHom BrXred BrNorm
  norm_exact : IsExact delta pullback

/-- Main theorem for MathOverflow 469423:
    1. Exact bijection `EvenBits r ≃ Fin (2^{max(r - 1, 0)})` for all `r : Nat`.
    2. For any normal integral component `D` satisfying ABHN, `Br(O_K)` injects
       into `Fin (2^{max(r_1 - 1, 0)})`.
    3. Special cases: for `r_1 = 1` (such as `Spec(Z)`), `Br(O_K) = 0`; for
       `r_1 = 2` (real quadratic rings of integers), `|Br(O_K)| <= 2`.
    4. Grothendieck's Remark 2.5(c): for any 1-dimensional scheme `X` proper
       over `Spec(Z)`, `Br(X)` is finite with explicit quantitative bound
       `(∏_z |H^1(k(z), Q_z)|) * (∏_j 2^{max(r_1(K_j) - 1, 0)})`. -/
theorem main :
    (∀ r : Nat, ∃ (f : EvenBits r → Fin (realPlaceBound r))
      (g : Fin (realPlaceBound r) → EvenBits r),
      (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y)) ∧
    (∀ D : ABHNIntegralData, IsFiniteBound D.BrO.G (realPlaceBound D.r1)) ∧
    (∀ D : ABHNIntegralData, D.r1 = 1 → ∀ x : D.BrO.G, x = D.BrO.zero) ∧
    (∀ D : ABHNIntegralData, D.r1 = 2 → IsFiniteBound D.BrO.G 2) ∧
    (∀ S : ProperOneDimZSchemeBrauerData,
      CardLe S.BrX.G
        (prodFin S.stalkBound * prodFin (fun j => realPlaceBound (S.comp j).r1))) := by
  sorry

end OMA.S_mo_469423
