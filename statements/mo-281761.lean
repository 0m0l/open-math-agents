import Mathlib.Init

/-!
# Cup products obstruct Lagrangian representatives
Source: https://mathoverflow.net/questions/281761

This answers the two questions about the power test. Pullback of the symplectic
class to a Lagrangian vanishes. Consequently every positive power times a
complementary class pulls back to zero, including the odd middle dimension case.

For the sufficiency question we use the standard exterior algebra presentation of
the integral cohomology of a torus. A coordinate subtorus pairs with a monomial
by extracting the coefficient of its oriented index set. Write e_i for the
coordinate generators. On the standard symplectic eight-torus take the four-cycle
A with coordinates 0,1,2,4. Its pairing with the square of the symplectic form
is zero. We show that even the degree-two pullback and integration data necessary
for a Lagrangian representative of A are impossible.

In a proposed oriented representative f : L → T⁸ take the additive group H²(L;ℤ)
modulo torsion. Write x_a for the pullback of e_{2a} ∧ e_{2a+1}. Pairing with the
pullback of e_u ∧ e_v and integrating over L gives additive tests, well-defined
modulo torsion. The basis values follow by naturality and f_*[L] = A. If f were
Lagrangian, the sum of the x_a would vanish modulo torsion since it vanishes over
the reals. The formal contradiction uses only these necessary properties and so
also rules out immersions. This does not classify all realizable classes.
-/

namespace OMA.S_mo_281761

/-! ### Part 1: Standard Symplectic Space `(ℤ^{2n}, ω₀)` and Lagrangian Frames -/

/-- Sum of an integer-valued function over `Fin n`. -/
def finSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      f ⟨n, Nat.lt_succ_self n⟩

/-- Standard symplectic form `ω₀(u, v) = ∑_{i=0}^{n-1} (u_{2i} v_{2i+1} - u_{2i+1} v_{2i})`
    on `ℤ^{2n}`. -/
def sympForm (n : Nat) (u v : Fin (2 * n) → Int) : Int :=
  finSum (fun i : Fin n =>
    u ⟨2 * i.val, by omega⟩ * v ⟨2 * i.val + 1, by omega⟩ -
    u ⟨2 * i.val + 1, by omega⟩ * v ⟨2 * i.val, by omega⟩)

/-- Isotropy condition on the vectors of a candidate Lagrangian frame. -/
def IsLagFrame (n : Nat) (frame : Fin n → Fin (2 * n) → Int) : Prop :=
  ∀ a b : Fin n, sympForm n (frame a) (frame b) = 0

/-- Standard coordinate Lagrangian `n`-frame spanning the `x`-axes `e_{2a}` (`a : Fin n`). -/
def stdLagFrame (n : Nat) (a : Fin n) (j : Fin (2 * n)) : Int :=
  if j.val = 2 * a.val then 1 else 0

/-! ### Part 2: Abstract Graded Cohomology Pullback & Unified Cup-Product Obstruction -/

/-- A ring with multiplication and zero (modeling a cohomology ring `H*(X)`). -/
structure CohomRing (R : Type) where
  zero : R
  mul : R → R → R
  zero_mul : ∀ x, mul zero x = zero
  mul_zero : ∀ x, mul x zero = zero

/-- Natural-number positive power `x^{p+1}` in a cohomology ring. -/
def ringPowSucc {R : Type} (CR : CohomRing R) (x : R) : Nat → R
  | 0 => x
  | p + 1 => CR.mul x (ringPowSucc CR x p)

/-- A pullback ring homomorphism `ι* : H*(X) → H*(L)` preserving `0` and cup products. -/
structure PullbackHom {R S : Type} (CR : CohomRing R) (CS : CohomRing S) where
  pull : R → S
  map_zero : pull CR.zero = CS.zero
  map_mul : ∀ x y, pull (CR.mul x y) = CS.mul (pull x) (pull y)

/-! ### Part 3: Concrete Exterior Pairings on `T⁶` (Dim `6`) and `T⁸` (Dim `8`) -/

/-- Oriented 3-torus basis class `T³_{i, j, k}` in `H₃(T⁶, ℤ)` with `i < j < k < 6`. -/
structure Torus3 where
  i : Fin 6
  j : Fin 6
  k : Fin 6
  hij : i.val < j.val
  hjk : j.val < k.val

/-- Signed exterior pairing `⟨(e_{2a} ∧ e_{2a+1}) ∧ e_c, T³_{i,j,k}⟩` in `Λ³(ℤ⁶)`
    for symplectic pair `a ∈ {0, 1, 2}` and 1-form basis vector `e_c` (`c : Fin 6`). -/
def pairSymp1On3 (a : Fin 3) (c : Fin 6) (T : Torus3) : Int :=
  let p := 2 * a.val
  let q := 2 * a.val + 1
  if c.val = p ∨ c.val = q then 0
  else if c.val < p then
    if T.i.val = c.val ∧ T.j.val = p ∧ T.k.val = q then 1 else 0
  else
    if T.i.val = p ∧ T.j.val = q ∧ T.k.val = c.val then 1 else 0

/-- Exact pairing `⟨ω₆ ∧ β, [T]⟩` on `T⁶`, where `ω₆ = ∑_{a=0}^2 e_{2a} ∧ e_{2a+1}` and
    `β = ∑_{c=0}^5 β(c) e_c ∈ H¹(T⁶, ℤ)`. -/
def pairingT6 (β : Fin 6 → Int) (T : Torus3) : Int :=
  finSum (fun a : Fin 3 => finSum (fun c : Fin 6 => β c * pairSymp1On3 a c T))

/-- Standard Lagrangian 3-torus `L₀ = T³_{0, 2, 4} ⊂ T⁶`. -/
def lagTorusT6 : Torus3 :=
  ⟨⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, by decide, by decide⟩

/-- Non-Lagrangian 3-torus `B = T³_{0, 1, 2} ⊂ T⁶` (contains the symplectic 2-torus `e₀∧e₁`). -/
def nonLagTorusT6 : Torus3 :=
  ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, by decide, by decide⟩

/-- Oriented 4-torus basis class `T⁴_{i, j, k, l}` in `H₄(T⁸, ℤ)` with `i < j < k < l < 8`. -/
structure Torus4 where
  i : Fin 8
  j : Fin 8
  k : Fin 8
  l : Fin 8
  hij : i.val < j.val
  hjk : j.val < k.val
  hkl : k.val < l.val

/-- Exact pairing `⟨(e_{2a} ∧ e_{2a+1}) ∧ (e_{2b} ∧ e_{2b+1}), [T]⟩` (`a < b`) in `Λ⁴(ℤ⁸)`. -/
def pairSymp2On4 (a b : Fin 4) (T : Torus4) : Int :=
  if a.val < b.val ∧
     T.i.val = 2 * a.val ∧ T.j.val = 2 * a.val + 1 ∧
     T.k.val = 2 * b.val ∧ T.l.val = 2 * b.val + 1
  then 1 else 0

/-- Exact integral `∫_T ω₈² = ⟨ω₈ ∧ ω₈, [T]⟩` on `T⁸`, where
    `ω₈ ∧ ω₈ = 2 ∑_{0 ≤ a < b < 4} e_{2a} ∧ e_{2a+1} ∧ e_{2b} ∧ e_{2b+1}`. -/
def integralOmegaSqT8 (T : Torus4) : Int :=
  2 * finSum (fun a : Fin 4 => finSum (fun b : Fin 4 => pairSymp2On4 a b T))

/-- Coefficient of the oriented coordinate class for u < v.
The indices p and q are consecutive, so moving the pair past one or both
other indices gives positive sign. Repeated indices give zero. -/
def pairIncreasing (a : Fin 4) (u v : Fin 8) (T : Torus4) : Int :=
  let p := 2 * a.val
  let q := p + 1
  if u.val < v.val ∧
     ((T.i.val = p ∧ T.j.val = q ∧ T.k = u ∧ T.l = v) ∨
      (T.i = u ∧ T.j.val = p ∧ T.k.val = q ∧ T.l = v) ∨
      (T.i = u ∧ T.j = v ∧ T.k.val = p ∧ T.l.val = q))
  then 1 else 0

def pairSympAnd2FormOn4 (a : Fin 4) (u v : Fin 8) (T : Torus4) : Int :=
  pairIncreasing a u v T - pairIncreasing a v u T

def pairingOmega2FormT8 (u v : Fin 8) (T : Torus4) : Int :=
  finSum (fun a : Fin 4 => pairSympAnd2FormOn4 a u v T)

def counterexampleTorusT8 : Torus4 :=
  ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩,
   by decide, by decide, by decide⟩

/-- The cup product tests of a representative on the individual summands
of the symplectic class. We only need additivity and preservation of zero. -/
structure TorusPullback (T : Torus4) where
  H : Type
  zero : H
  add : H → H → H
  x : Fin 4 → H
  test : Fin 8 → Fin 8 → H → Int
  test_zero : ∀ u v, test u v zero = 0
  test_add : ∀ u v s t, test u v (add s t) = test u v s + test u v t
  on_basis : ∀ u v a, test u v (x a) = pairSympAnd2FormOn4 a u v T

def pullOmega {T : Torus4} (P : TorusPullback T) : P.H :=
  P.add (P.add (P.add (P.x 0) (P.x 1)) (P.x 2)) (P.x 3)

theorem main :
    (∀ (n : Nat) (u v : Fin (2 * n) → Int), sympForm n u v = -sympForm n v u) ∧
    (∀ (n : Nat) (u : Fin (2 * n) → Int),
      (∀ v : Fin (2 * n) → Int, sympForm n u v = 0) → ∀ j : Fin (2 * n), u j = 0) ∧
    (∀ n : Nat, IsLagFrame n (stdLagFrame n)) ∧
    (∀ {R S : Type} (CR : CohomRing R) (CS : CohomRing S) (ι : PullbackHom CR CS)
      (ω β : R) (p : Nat),
      ι.pull ω = CS.zero → ι.pull (CR.mul (ringPowSucc CR ω p) β) = CS.zero) ∧
    (∀ β : Fin 6 → Int, pairingT6 β lagTorusT6 = 0) ∧
    (pairingT6 (fun c => if c.val = 2 then 1 else 0) nonLagTorusT6 = 1) ∧
    (integralOmegaSqT8 counterexampleTorusT8 = 0 ∧
     pairingOmega2FormT8 ⟨2, by decide⟩ ⟨4, by decide⟩ counterexampleTorusT8 = 1) ∧
    (∀ (T : Torus4) (P : TorusPullback T) (u v : Fin 8),
      P.test u v (pullOmega P) = pairingOmega2FormT8 u v T) ∧
    (∀ P : TorusPullback counterexampleTorusT8, pullOmega P ≠ P.zero) := by
  sorry

end OMA.S_mo_281761
