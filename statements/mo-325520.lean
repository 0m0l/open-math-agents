import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_325520

/-!
# MathOverflow #325520: Invariants of linear endomorphisms of tensor products

Let $V$ and $W$ be finite-dimensional vector spaces over an algebraically closed field $K$
of characteristic zero. The group $G = \mathrm{PGL}(V) \times \mathrm{PGL}(W)$ acts on
$\mathrm{End}(V \otimes W)$ by conjugation, and hence on the coordinate ring
$K[\mathrm{End}(V \otimes W)]$.

We formalize the negative answer to Ehud Meir's question:
"Do we get a polynomial algebra also if $\dim(W)$ and $\dim(V)$ are different from $1$?"
Specifically, for every algebraically closed field $K$ of characteristic zero and
$\dim V = \dim W = 2$, the invariant subalgebra
$K[\mathrm{End}(K^2 \otimes K^2)]^{\mathrm{PGL}_2(K) \times \mathrm{PGL}_2(K)}$
is not isomorphic as a $K$-algebra to any polynomial algebra $K[X_i : i \in I]$
(over any index set $I$, finite or infinite).
-/

/-- Evaluate a univariate polynomial given by coefficient list `[c₀, c₁, ..., c_d]` at `x`. -/
def evalList {α : Type} (zero : α) (add mul : α → α → α) : List α → α → α
  | [], _ => zero
  | c :: cs, x => add c (mul x (evalList zero add mul cs x))

/-- Natural-number scalar embedding `n ↦ n · 1` into a ring. -/
def natCastRing {α : Type} (zero one : α) (add : α → α → α) : Nat → α
  | 0 => zero
  | n + 1 => add (natCastRing zero one add n) one

/-- An algebraically closed field of characteristic zero. -/
structure AlgClosedCharZeroField where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  inv : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one
  inv_zero : inv zero = zero
  charZero : ∀ n : Nat, n ≠ 0 → natCastRing zero one add n ≠ zero
  algClosed : ∀ (cs : List Carrier), cs ≠ [] →
    ∃ r : Carrier, evalList zero add mul (cs ++ [one]) r = zero

/-- Sum of `f 0, ..., f (m - 1)` in an additive monoid. -/
def finSum {α : Type} (z : α) (add : α → α → α) : (m : Nat) → (Fin m → α) → α
  | 0, _ => z
  | m + 1, f => add (finSum z add m (fun i => f i.castSucc)) (f (Fin.last m))

/-- Product of `f 0, ..., f (m - 1)` in a multiplicative monoid. -/
def finProd {α : Type} (u : α) (mul : α → α → α) : (m : Nat) → (Fin m → α) → α
  | 0, _ => u
  | m + 1, f => mul (finProd u mul m (fun i => f i.castSucc)) (f (Fin.last m))

/-- Power `a ^ k` in a multiplicative monoid. -/
def powRing {α : Type} (u : α) (mul : α → α → α) (a : α) : Nat → α
  | 0 => u
  | k + 1 => mul (powRing u mul a k) a

/-- Prepend an element to a function on `Fin n`. -/
def finCons {α : Type} {n : Nat} (a : α) (f : Fin n → α) : Fin (n + 1) → α :=
  fun i => Fin.cases a f i

/-- Total degree of a multi-index `e : Fin n → Nat`. -/
def totalDeg {n : Nat} (e : Fin n → Nat) : Nat :=
  finSum 0 (· + ·) n e

/-- Sum over all multi-indices `e : Fin n → Nat` satisfying `∀ i, e i ≤ D`. -/
def boxSum {α : Type} (z : α) (add : α → α → α) : (n D : Nat) → ((Fin n → Nat) → α) → α
  | 0, _, f => f (fun i => nomatch i)
  | n + 1, D, f =>
    finSum z add (D + 1) fun k =>
      boxSum z add n D fun e => f (finCons k.val e)

/-- Sum over all sub-multi-indices `e₁ : Fin n → Nat` with `∀ i, e₁ i ≤ e i`. -/
def subBoxSum {α : Type} (z : α) (add : α → α → α) :
    {n : Nat} → (e : Fin n → Nat) → ((Fin n → Nat) → α) → α
  | 0, _, f => f (fun i => nomatch i)
  | _ + 1, e, f =>
    finSum z add (e 0 + 1) fun k =>
      subBoxSum z add (fun i => e i.succ) fun e' => f (finCons k.val e')

/-- Multivariate polynomials `K[x₁, ..., x_n]` represented by finitely supported coefficient maps. -/
structure MvPoly (K : AlgClosedCharZeroField) (n : Nat) where
  coeff : (Fin n → Nat) → K.Carrier
  hasDegBound : ∃ D : Nat, ∀ e : Fin n → Nat, D < totalDeg e → coeff e = K.zero

namespace MvPoly

/-- Zero polynomial. -/
def zero (K : AlgClosedCharZeroField) (n : Nat) : MvPoly K n :=
  ⟨fun _ => K.zero, ⟨0, fun _ _ => rfl⟩⟩

/-- Constant polynomial. -/
def const (K : AlgClosedCharZeroField) (n : Nat) (c : K.Carrier) : MvPoly K n :=
  ⟨fun e => if totalDeg e = 0 then c else K.zero,
   ⟨0, fun _ h => if_neg (Nat.ne_of_gt h)⟩⟩

/-- Pointwise addition of polynomials. -/
def add {K : AlgClosedCharZeroField} {n : Nat} (p q : MvPoly K n) : MvPoly K n :=
  ⟨fun e => K.add (p.coeff e) (q.coeff e),
   by
     let ⟨Dp, hDp⟩ := p.hasDegBound
     let ⟨Dq, hDq⟩ := q.hasDegBound
     refine ⟨max Dp Dq, fun e he => ?_⟩
     rw [hDp e (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) he),
         hDq e (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) he), K.zero_add]⟩

/-- Scalar multiplication of a polynomial by `c ∈ K`. -/
def smul {K : AlgClosedCharZeroField} {n : Nat} (c : K.Carrier) (p : MvPoly K n) : MvPoly K n :=
  ⟨fun e => K.mul c (p.coeff e),
   by
     let ⟨Dp, hDp⟩ := p.hasDegBound
     refine ⟨Dp, fun e he => ?_⟩
     rw [hDp e he]
     have h0 : K.mul c K.zero = K.zero := by
       have h1 : K.add (K.mul c K.zero) (K.mul c K.zero) = K.mul c K.zero := by
         rw [← K.left_distrib, K.zero_add]
       have h2 := congrArg (fun t => K.add t (K.neg (K.mul c K.zero))) h1
       rw [K.add_assoc, K.add_neg, K.add_comm (K.mul c K.zero) K.zero, K.zero_add] at h2
       exact h2
     exact h0⟩

/-- Cauchy product of two multivariate polynomials. -/
def mul {K : AlgClosedCharZeroField} {n : Nat} (p q : MvPoly K n) : MvPoly K n :=
  ⟨fun e => subBoxSum K.zero K.add e fun e1 =>
      K.mul (p.coeff e1) (q.coeff (fun i => e i - e1 i)),
   by
     let ⟨Dp, hDp⟩ := p.hasDegBound
     let ⟨Dq, hDq⟩ := q.hasDegBound
     refine ⟨Dp + Dq, fun e he => ?_⟩
     have hmul0L : ∀ b, K.mul K.zero b = K.zero := fun b => by
       rw [K.mul_comm]
       have h1 : K.add (K.mul b K.zero) (K.mul b K.zero) = K.mul b K.zero := by
         rw [← K.left_distrib, K.zero_add]
       have h2 := congrArg (fun t => K.add t (K.neg (K.mul b K.zero))) h1
       rw [K.add_assoc, K.add_neg, K.add_comm (K.mul b K.zero) K.zero, K.zero_add] at h2
       exact h2
     have hmul0R : ∀ a, K.mul a K.zero = K.zero := fun a => by
       rw [K.mul_comm]; exact hmul0L a
     have hfinSum0 : ∀ m (f : Fin m → K.Carrier), (∀ i, f i = K.zero) →
         finSum K.zero K.add m f = K.zero := by
       intro m
       induction m with
       | zero => intro _ _; rfl
       | succ m ih =>
         intro f hf
         simp only [finSum]
         rw [ih (fun i => f i.castSucc) (fun i => hf i.castSucc), hf (Fin.last m), K.zero_add]
     have hsub0 : ∀ {m : Nat} (ev : Fin m → Nat) (f : (Fin m → Nat) → K.Carrier),
         (∀ e1, (∀ i, e1 i ≤ ev i) → f e1 = K.zero) → subBoxSum K.zero K.add ev f = K.zero := by
       intro m
       induction m with
       | zero =>
         intro ev f hf
         exact hf (fun i => nomatch i) (fun i => nomatch i)
       | succ m ih =>
         intro ev f hf
         simp only [subBoxSum]
         apply hfinSum0
         intro k
         apply ih
         intro e1' he1'
         apply hf
         intro i
         cases i using Fin.cases with
         | zero => exact Nat.le_of_lt_succ k.isLt
         | succ j => exact he1' j
     have htotalSplit : ∀ {m : Nat} (ev e1 : Fin m → Nat), (∀ i, e1 i ≤ ev i) →
         totalDeg e1 + totalDeg (fun i => ev i - e1 i) = totalDeg ev := by
       intro m
       induction m with
       | zero => intro _ _ _; rfl
       | succ m ih =>
         intro ev e1 hle
         simp only [totalDeg, finSum]
         have hprev := ih (fun i => ev i.castSucc) (fun i => e1 i.castSucc) (fun i => hle i.castSucc)
         have hlast := hle (Fin.last m)
         simp only [totalDeg] at hprev
         omega
     apply hsub0
     intro e1 hle
     have hsp := htotalSplit e e1 hle
     by_cases h1 : Dp < totalDeg e1
     · rw [hDp e1 h1, hmul0L]
     · have h2 : Dq < totalDeg (fun i => e i - e1 i) := by omega
       rw [hDq _ h2, hmul0R]⟩

/-- Evaluate a monomial `∏ x_i^{e_i}` at `x : Fin n → K`. -/
def evalMonomial (K : AlgClosedCharZeroField) {n : Nat} (x : Fin n → K.Carrier)
    (e : Fin n → Nat) : K.Carrier :=
  finProd K.one K.mul n fun i => powRing K.one K.mul (x i) (e i)

/-- Evaluate `p ∈ MvPoly K n` at `x : Fin n → K`. -/
noncomputable def eval {K : AlgClosedCharZeroField} {n : Nat}
    (p : MvPoly K n) (x : Fin n → K.Carrier) : K.Carrier :=
  let D := Classical.choose p.hasDegBound
  boxSum K.zero K.add n D fun e => K.mul (p.coeff e) (evalMonomial K x e)

/-- Evaluate `P ∈ MvPoly K m` at `m` elements `g : Fin m → MvPoly K n` inside `MvPoly K n`. -/
noncomputable def evalSubst {K : AlgClosedCharZeroField} {m n : Nat}
    (P : MvPoly K m) (g : Fin m → MvPoly K n) : MvPoly K n :=
  let D := Classical.choose P.hasDegBound
  boxSum (zero K n) add m D fun e =>
    smul (P.coeff e) (finProd (const K n K.one) mul m fun j =>
      powRing (const K n K.one) mul (g j) (e j))

end MvPoly

/-- `2 × 2` matrices over `K`. -/
abbrev Mat2 (K : AlgClosedCharZeroField) := Fin 2 → Fin 2 → K.Carrier

/-- Determinant of a `2 × 2` matrix. -/
def det2 (K : AlgClosedCharZeroField) (g : Mat2 K) : K.Carrier :=
  K.add (K.mul (g 0 0) (g 1 1)) (K.neg (K.mul (g 0 1) (g 1 0)))

/-- Invertible `2 × 2` matrices `GL₂(K)`. -/
structure GL2 (K : AlgClosedCharZeroField) where
  mat : Mat2 K
  det_ne_zero : det2 K mat ≠ K.zero

/-- Inverse of `g ∈ GL₂(K)`. -/
def GL2.inv {K : AlgClosedCharZeroField} (g : GL2 K) : Mat2 K :=
  let dInv := K.inv (det2 K g.mat)
  fun i j =>
    match i.val, j.val with
    | 0, 0 => K.mul dInv (g.mat 1 1)
    | 0, 1 => K.mul dInv (K.neg (g.mat 0 1))
    | 1, 0 => K.mul dInv (K.neg (g.mat 1 0))
    | _, _ => K.mul dInv (g.mat 0 0)

/-- Bijection between `End(K² ⊗ K²)` indices `(i, j, k, l) ∈ (Fin 2)⁴` and `Fin 16`. -/
def idx16 (i j k l : Fin 2) : Fin 16 :=
  ⟨8 * i.val + 4 * j.val + 2 * k.val + l.val, by omega⟩

/-- Conjugation action of `(g, h) ∈ GL₂(K) × GL₂(K)` (equivalently `PGL₂(K) × PGL₂(K)`,
    since scalar matrices cancel) on `A ∈ End(K² ⊗ K²) ≅ K¹⁶`:
    `((g ⊗ h) · A · (g⁻¹ ⊗ h⁻¹))_{(i,j),(k,l)}`. -/
def conjAction (K : AlgClosedCharZeroField) (g h : GL2 K) (A : Fin 16 → K.Carrier) :
    Fin 16 → K.Carrier :=
  let gi := g.inv
  let hi := h.inv
  fun idx =>
    let i : Fin 2 := ⟨idx.val / 8, by omega⟩
    let j : Fin 2 := ⟨(idx.val / 4) % 2, by omega⟩
    let k : Fin 2 := ⟨(idx.val / 2) % 2, by omega⟩
    let l : Fin 2 := ⟨idx.val % 2, by omega⟩
    finSum K.zero K.add 2 fun a =>
      finSum K.zero K.add 2 fun b =>
        finSum K.zero K.add 2 fun c =>
          finSum K.zero K.add 2 fun d =>
            K.mul (K.mul (g.mat i a) (h.mat j b))
              (K.mul (A (idx16 a b c d)) (K.mul (gi c k) (hi d l)))

/-- A polynomial `f ∈ K[End(K² ⊗ K²)]` is `PGL₂(K) × PGL₂(K)`-invariant if it is invariant
    under conjugation by all `(g, h) ∈ GL₂(K) × GL₂(K)`. -/
def IsInvariant (K : AlgClosedCharZeroField) (f : MvPoly K 16) : Prop :=
  ∀ (g h : GL2 K) (A : Fin 16 → K.Carrier),
    MvPoly.eval f (conjAction K g h A) = MvPoly.eval f A

/-- The invariant subalgebra `K[End(K² ⊗ K²)]^{PGL₂(K) × PGL₂(K)}`. -/
def InvariantRing (K : AlgClosedCharZeroField) : Type :=
  { f : MvPoly K 16 // IsInvariant K f }

/-- A subalgebra `S ⊆ MvPoly K 16` is isomorphic as a `K`-algebra to a polynomial algebra
    `K[X_i : i ∈ I]` (over some index type `I : Type`, finite or infinite) iff there exists
    a family `gen : I → S` that generates `S` as a `K`-algebra and is algebraically
    independent over `K`. -/
def IsPolynomialAlgebra (K : AlgClosedCharZeroField) : Prop :=
  ∃ (I : Type) (gen : I → InvariantRing K),
    (∀ f : InvariantRing K,
      ∃ (m : Nat) (idx : Fin m → I) (P : MvPoly K m),
        f.val = MvPoly.evalSubst P (fun j => (gen (idx j)).val)) ∧
    (∀ (m : Nat) (idx : Fin m → I),
      Function.Injective idx →
      ∀ P : MvPoly K m,
        MvPoly.evalSubst P (fun j => (gen (idx j)).val) = MvPoly.zero K 16 →
        P = MvPoly.zero K m)

/-- **Main Theorem (MathOverflow #325520)**:
    For every algebraically closed field `K` of characteristic zero, the invariant subalgebra
    `K[End(K² ⊗ K²)]^{PGL₂(K) × PGL₂(K)}` is NOT isomorphic as a `K`-algebra to any
    polynomial algebra. -/
theorem main :
    ∀ K : AlgClosedCharZeroField, ¬ IsPolynomialAlgebra K := by
  sorry

end OMA.S_mo_325520
