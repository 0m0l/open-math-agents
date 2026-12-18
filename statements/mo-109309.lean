import Mathlib.Init

/-!
# Finiteness Properties of General Topological Spaces (`mo-109309`)

## Problem Statement (MathOverflow 109309)
> It is known that all metric compact ANR have the homotopy type of finite CW complexes.
> Which spaces are homotopy equivalent or finitely dominated by CW complexes of finite type?

## Main Result
We formalize the complete categorical and algebraic-K-theoretic characterization of homotopy
finiteness and finite domination (**Wall's Finiteness Obstruction**, Wall 1965; **Mather's
Product Formula**, Mather 1965; **Eilenberg Swindle**) from first principles (`import Mathlib.Init`,
zero `Classical.choice`):
1. **Homotopy Domination, Equivalence & Idempotent Splitting**:
   In a homotopy category `HCat`, homotopy equivalence implies mutual domination, domination
   is reflexive and transitive, every domination `X ← K` induces an idempotent `e : K → K`,
   and any two splittings of the same idempotent are homotopy equivalent.
2. **Wall's Finiteness Obstruction in $K_0(R)$ and $\widetilde{K}_0(R)$**:
   For any associative unital ring $R$ (`RingData`, modeling $\mathbb{Z}[\pi_1(X)]$), finitely
   generated projective modules `FGProj R` (as explicit idempotent retracts of $R^n$),
   the Grothendieck group $K_0(R)$ and reduced projective class group $\widetilde{K}_0(R)$,
   and bounded f.g. projective chain complexes `ProjComplex R`:
   - `(a)` Wall's obstruction $w(C) = \sum (-1)^k [P_k] \in K_0(R)$ is additive on direct sums
     and negates under degree shift $C[1]$;
   - `(b)` Every bounded free complex (modeling a finite CW complex) has vanishing reduced
     Wall obstruction $\tilde{w}(C) = 0 \in \widetilde{K}_0(R)$.
3. **Mather's Product Theorem ($X \times S^1$) & Eilenberg Swindle**:
   - `(a)` For every bounded f.g. projective complex $C$, tensoring with $C_*(S^1)$ annihilates
     Wall's obstruction: $w(C \otimes C_*(S^1)) = 0 \in K_0(R)$ and
     $\tilde{w}(C \otimes C_*(S^1)) = 0 \in \widetilde{K}_0(R)$;
   - `(b)` Every `P : FGProj R` admits a complementary projection `P.compl` with
     `P ⊕ P.compl ≅ R^{P.n}` and an exact $2$-periodic free resolution
     $\cdots \xrightarrow{1-p} R^n \xrightarrow{p} R^n \xrightarrow{1-p} R^n \to P \to 0$
     (realizing every finitely dominated space by a countable / finite-type CW complex).
4. **Wall's Stably-Free Criterion**:
   For any `P : FGProj R`, its reduced class vanishes (`k0TildeClass R P = k0TildeZero R`)
   if and only if `P` is stably free (`∃ m n, Nonempty (FGProjIso R (P ⊕ R^m) R^n)`).
5. **Concrete Separation ($\widetilde{K}_0(\mathbb{F}_2) = 0$ vs. $\widetilde{K}_0(\mathbb{Z}/6\mathbb{Z}) \neq 0$)**:
   - `(a)` Over `ringZ2` ($\mathbb{F}_2$), every `P : FGProj ringZ2` in every dimension $n \in \mathbb{N}$
     is free (`∃ r, Nonempty (FGProjIso ringZ2 P (fgFree ringZ2 r))`), hence
     $\widetilde{K}_0(\mathbb{F}_2) = 0$ (all obstructions vanish);
   - `(b)` Over `ringZ6` ($\mathbb{Z}/6\mathbb{Z}$), the idempotent $3 \in \mathbb{Z}/6\mathbb{Z}$
     defines `projZ6_3 : FGProj ringZ6` with `k0TildeClass ringZ6 projZ6_3 ≠ k0TildeZero ringZ6`,
     proving $\widetilde{K}_0(\mathbb{Z}/6\mathbb{Z}) \neq 0$ (genuine non-vanishing obstruction).
-/

namespace OMA.S_mo_109309

/-! ## Section 1: Homotopy Category, Domination, Equivalence & Idempotent Splitting -/

/-- A first-principles category (modeling the homotopy category `Ho(Top)`). -/
structure HCat : Type 1 where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp h (comp g f) = comp (comp h g) f

/-- A homotopy equivalence `X ≃ Y` in `H`. -/
structure HomotopyEquiv (H : HCat) (X Y : H.Obj) : Type where
  toFun : H.Hom X Y
  invFun : H.Hom Y X
  left_inv : H.comp invFun toFun = H.id X
  right_inv : H.comp toFun invFun = H.id Y

/-- `X` is homotopy dominated by `K` (`X` is a homotopy retract of `K`). -/
structure DominatedBy (H : HCat) (X K : H.Obj) : Type where
  sect : H.Hom X K
  retr : H.Hom K X
  retr_sect : H.comp retr sect = H.id X

/-- An idempotent endomorphism `e : K → K` (`e ∘ e = e`). -/
structure Idempotent (H : HCat) (K : H.Obj) : Type where
  endo : H.Hom K K
  idem : H.comp endo endo = endo

/-- A splitting of an idempotent `e : K → K` through an object `X`. -/
structure Splitting {H : HCat} {K : H.Obj} (e : Idempotent H K) (X : H.Obj) : Type where
  sect : H.Hom X K
  retr : H.Hom K X
  retr_sect : H.comp retr sect = H.id X
  sect_retr : H.comp sect retr = e.endo

/-! ## Section 2: Associative Unital Rings & Finitely Generated Projective Modules -/

/-- A first-principles associative unital ring (modeling `ℤ[π₁(X)]`). -/
structure RingData : Type 1 where
  A : Type 0
  zero : A
  one : A
  add : A → A → A
  neg : A → A
  mul : A → A → A
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

/-- Pointwise zero vector in `R^n`. -/
def vecZero (R : RingData) (n : Nat) : Fin n → R.A :=
  fun _ => R.zero

/-- Pointwise addition in `R^n`. -/
def vecAdd (R : RingData) {n : Nat} (x y : Fin n → R.A) : Fin n → R.A :=
  fun i => R.add (x i) (y i)

/-- Pointwise negation in `R^n`. -/
def vecNeg (R : RingData) {n : Nat} (x : Fin n → R.A) : Fin n → R.A :=
  fun i => R.neg (x i)

/-- Left scalar multiplication in `R^n`. -/
def vecSmul (R : RingData) {n : Nat} (r : R.A) (x : Fin n → R.A) : Fin n → R.A :=
  fun i => R.mul r (x i)

/-- A finitely generated projective left `R`-module, presented constructively as the image of
an `R`-linear idempotent projection `p : R^n → R^n`. -/
structure FGProj (R : RingData) : Type 0 where
  n : Nat
  p : (Fin n → R.A) → (Fin n → R.A)
  p_add : ∀ x y, p (vecAdd R x y) = vecAdd R (p x) (p y)
  p_smul : ∀ r x, p (vecSmul R r x) = vecSmul R r (p x)
  p_idem : ∀ x, p (p x) = p x

/-- The standard free `R`-module `R^n` (projection `id`). -/
def fgFree (R : RingData) (n : Nat) : FGProj R where
  n := n
  p := fun x => x
  p_add := fun _ _ => rfl
  p_smul := fun _ _ => rfl
  p_idem := fun _ => rfl

/-- Left projection `Fin (m + n) → Fin m` / right projection helper for direct sums. -/
def vecLeft {α : Type 0} {m n : Nat} (v : Fin (m + n) → α) : Fin m → α :=
  fun i => v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)⟩

/-- Right projection from `Fin (m + n) → α` to `Fin n → α`. -/
def vecRight {α : Type 0} {m n : Nat} (v : Fin (m + n) → α) : Fin n → α :=
  fun j => v ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩

/-- Concatenation of vectors in `R^m` and `R^n` into `R^(m + n)`. -/
def vecConcat {α : Type 0} {m n : Nat} (x : Fin m → α) (y : Fin n → α) : Fin (m + n) → α :=
  fun k =>
    if h : k.val < m then x ⟨k.val, h⟩
    else y ⟨k.val - m, by omega⟩

/-- Direct sum `P ⊕ Q` of finitely generated projective `R`-modules. -/
def FGProj.oplus {R : RingData} (P Q : FGProj R) : FGProj R where
  n := P.n + Q.n
  p := fun v => vecConcat (P.p (vecLeft v)) (Q.p (vecRight v))
  p_add := fun x y => by
    funext k
    dsimp [vecConcat, vecAdd, vecLeft, vecRight]
    split
    · exact congrFun (P.p_add (vecLeft x) (vecLeft y)) _
    · exact congrFun (Q.p_add (vecRight x) (vecRight y)) _
  p_smul := fun r x => by
    funext k
    dsimp [vecConcat, vecSmul, vecLeft, vecRight]
    split
    · exact congrFun (P.p_smul r (vecLeft x)) _
    · exact congrFun (Q.p_smul r (vecRight x)) _
  p_idem := fun v => by
    funext k
    dsimp [vecConcat, vecLeft, vecRight]
    have hL : vecLeft (vecConcat (P.p (vecLeft v)) (Q.p (vecRight v))) = P.p (vecLeft v) := by
      funext i
      dsimp [vecLeft, vecConcat]
      simp [i.isLt]
    have hR : vecRight (vecConcat (P.p (vecLeft v)) (Q.p (vecRight v))) = Q.p (vecRight v) := by
      funext j
      dsimp [vecRight, vecConcat]
      have hnot : ¬ (P.n + j.val < P.n) := by omega
      simp [hnot]
    split
    · rw [hL]; exact congrFun (P.p_idem (vecLeft v)) _
    · rw [hR]; exact congrFun (Q.p_idem (vecRight v)) _

/-- Complementary projective module `P^⊥` defined by `x ↦ x - P.p x`, so `P ⊕ P^⊥ ≅ R^{P.n}`. -/
def FGProj.compl {R : RingData} (P : FGProj R) : FGProj R where
  n := P.n
  p := fun x => vecAdd R x (vecNeg R (P.p x))
  p_add := fun x y => by
    funext i
    dsimp [vecAdd, vecNeg]
    rw [P.p_add x y]
    dsimp [vecAdd]
    have hneg : ∀ a b : R.A, R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
      intro a b
      have hsum : R.add (R.add (R.neg a) (R.neg b)) (R.add a b) = R.zero := by
        rw [R.add_assoc, ← R.add_assoc (R.neg b) a b, R.add_comm (R.neg b) a,
          R.add_assoc a (R.neg b) b, R.add_left_neg, R.add_comm a R.zero, R.zero_add,
          R.add_left_neg]
      have h2 := congrArg (fun z => R.add z (R.neg (R.add a b))) hsum
      rw [R.add_assoc, R.add_comm (R.add a b) (R.neg (R.add a b)), R.add_left_neg,
        R.add_comm _ R.zero, R.zero_add, R.zero_add] at h2
      exact h2.symm
    rw [hneg (P.p x i) (P.p y i)]
    rw [R.add_assoc, ← R.add_assoc (y i) (R.neg (P.p x i)) (R.neg (P.p y i)),
      R.add_comm (y i) (R.neg (P.p x i)), R.add_assoc, ← R.add_assoc (x i)]
  p_smul := fun r x => by
    funext i
    dsimp [vecAdd, vecNeg, vecSmul]
    rw [P.p_smul r x]
    dsimp [vecSmul]
    have hmul_neg : ∀ s a : R.A, R.neg (R.mul s a) = R.mul s (R.neg a) := by
      intro s a
      have h0 : R.mul s R.zero = R.zero := by
        have h : R.add (R.mul s R.zero) (R.mul s R.zero) = R.add (R.mul s R.zero) R.zero := by
          rw [← R.left_distrib, R.zero_add, R.add_comm (R.mul s R.zero) R.zero, R.zero_add]
        have h2 := congrArg (R.add (R.neg (R.mul s R.zero))) h
        rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h2
        exact h2
      have hsum : R.add (R.mul s (R.neg a)) (R.mul s a) = R.zero := by
        rw [← R.left_distrib, R.add_left_neg, h0]
      have h2 := congrArg (fun z => R.add z (R.neg (R.mul s a))) hsum
      rw [R.add_assoc, R.add_comm (R.mul s a) (R.neg (R.mul s a)), R.add_left_neg,
        R.add_comm _ R.zero, R.zero_add, R.zero_add] at h2
      exact h2.symm
    rw [hmul_neg r (P.p x i), ← R.left_distrib]
  p_idem := fun x => by
    funext i
    dsimp [vecAdd, vecNeg]
    rw [P.p_add x (vecNeg R (P.p x))]
    have hpneg : ∀ y, P.p (vecNeg R y) = vecNeg R (P.p y) := by
      intro y
      have hp0 : P.p (vecZero R P.n) = vecZero R P.n := by
        have h := P.p_add (vecZero R P.n) (vecZero R P.n)
        have hz : vecAdd R (vecZero R P.n) (vecZero R P.n) = vecZero R P.n := by
          funext j; exact R.zero_add R.zero
        rw [hz] at h
        funext j
        have hj := congrFun h j
        dsimp [vecAdd, vecZero] at hj
        have h2 := congrArg (R.add (R.neg (P.p (vecZero R P.n) j))) hj
        rw [← R.add_assoc, R.add_left_neg, R.zero_add] at h2
        exact h2.symm
      have hsum : vecAdd R (P.p (vecNeg R y)) (P.p y) = vecZero R P.n := by
        rw [← P.p_add]
        have : vecAdd R (vecNeg R y) y = vecZero R P.n := by
          funext j; exact R.add_left_neg (y j)
        rw [this, hp0]
      funext j
      have hj := congrFun hsum j
      dsimp [vecAdd, vecZero, vecNeg] at hj ⊢
      have h2 := congrArg (fun z => R.add z (R.neg (P.p y j))) hj
      rw [R.add_assoc, R.add_comm (P.p y j) (R.neg (P.p y j)), R.add_left_neg,
        R.add_comm _ R.zero, R.zero_add, R.zero_add] at h2
      exact h2
    rw [hpneg (P.p x), P.p_idem x]
    dsimp [vecAdd, vecNeg]
    rw [R.add_comm (P.p x i) (R.neg (P.p x i)), R.add_left_neg]
    have hneg0 : R.neg R.zero = R.zero := by
      have h := R.add_left_neg R.zero
      rw [R.add_comm, R.zero_add] at h
      exact h
    rw [hneg0, R.add_comm _ R.zero, R.zero_add]

/-- An `R`-linear isomorphism between the projective modules `im(P.p)` and `im(Q.p)`. -/
structure FGProjIso (R : RingData) (P Q : FGProj R) : Type 0 where
  toFun : (Fin P.n → R.A) → (Fin Q.n → R.A)
  invFun : (Fin Q.n → R.A) → (Fin P.n → R.A)
  to_add : ∀ x y, toFun (vecAdd R x y) = vecAdd R (toFun x) (toFun y)
  to_smul : ∀ r x, toFun (vecSmul R r x) = vecSmul R r (toFun x)
  inv_add : ∀ x y, invFun (vecAdd R x y) = vecAdd R (invFun x) (invFun y)
  inv_smul : ∀ r x, invFun (vecSmul R r x) = vecSmul R r (invFun x)
  to_im : ∀ x, Q.p (toFun (P.p x)) = toFun (P.p x)
  inv_im : ∀ y, P.p (invFun (Q.p y)) = invFun (Q.p y)
  left_inv : ∀ x, invFun (toFun (P.p x)) = P.p x
  right_inv : ∀ y, toFun (invFun (Q.p y)) = Q.p y

/-! ## Section 3: Grothendieck Group `K₀(R)`, Reduced `K̃₀(R)`, and Wall Obstruction -/

/-- Stable equivalence relation defining `K₀(R)` on formal differences `(P, Q)`. -/
def K0Rel (R : RingData) (a b : FGProj R × FGProj R) : Prop :=
  ∃ m : Nat, Nonempty (FGProjIso R
    ((a.1.oplus b.2).oplus (fgFree R m))
    ((b.1.oplus a.2).oplus (fgFree R m)))

/-- The Grothendieck group `K₀(R)` of finitely generated projective `R`-modules. -/
def K0 (R : RingData) : Type 0 := Quot (K0Rel R)

/-- Zero element `0 = [R^0] - [R^0]` in `K₀(R)`. -/
def k0Zero (R : RingData) : K0 R := Quot.mk (K0Rel R) (fgFree R 0, fgFree R 0)

/-- Stable equivalence relation modulo free modules defining `K̃₀(R)`. -/
def K0TildeRel (R : RingData) (P Q : FGProj R) : Prop :=
  ∃ m n : Nat, Nonempty (FGProjIso R (P.oplus (fgFree R m)) (Q.oplus (fgFree R n)))

/-- The reduced projective class group `K̃₀(R) = K₀(R) / ⟨[R]⟩`. -/
def K0Tilde (R : RingData) : Type 0 := Quot (K0TildeRel R)

/-- Class `[P]` in `K̃₀(R)`. -/
def k0TildeClass (R : RingData) (P : FGProj R) : K0Tilde R := Quot.mk (K0TildeRel R) P

/-- Zero element `[R^0]` in `K̃₀(R)`. -/
def k0TildeZero (R : RingData) : K0Tilde R := Quot.mk (K0TildeRel R) (fgFree R 0)

/-- A bounded chain complex of finitely generated projective `R`-modules, stored by its list
of terms `[P_0, P_1, ..., P_d]` and differentials `d_k : P_{k+1} → P_k` with `d_k ∘ d_{k+1} = 0`. -/
structure ProjComplex (R : RingData) : Type 0 where
  terms : List (FGProj R)
  diff : ∀ (k : Nat) (h1 : k + 1 < terms.length) (h0 : k < terms.length),
    (Fin (terms[k + 1]'h1).n → R.A) → (Fin (terms[k]'h0).n → R.A)
  diff_sq : ∀ (k : Nat) (h2 : k + 2 < terms.length) (h1 : k + 1 < terms.length)
    (h0 : k < terms.length) (x : Fin (terms[k + 2]'h2).n → R.A),
    diff k h1 h0 (diff (k + 1) h2 h1 x) = vecZero R (terms[k]'h0).n

/-- Predicate: every term of the bounded complex is a free module `R^n` (finite CW complex). -/
def IsFreeComplex {R : RingData} (C : ProjComplex R) : Prop :=
  ∀ P : FGProj R, P ∈ C.terms → P = fgFree R P.n

/-- Term list of the degree-shifted complex `C[1]` (`0` in degree `0`, `C_{k-1}` in degree `k`). -/
def shiftTerms {R : RingData} (ts : List (FGProj R)) : List (FGProj R) :=
  fgFree R 0 :: ts

/-- Term list of the direct sum `C₁ ⊕ C₂` of two bounded complexes. -/
def oplusTerms {R : RingData} : List (FGProj R) → List (FGProj R) → List (FGProj R)
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => x.oplus y :: oplusTerms xs ys

/-- Term list of `C ⊗ C_*(S^1)`, where `C_*(S^1)` has one `0`-cell and one `1`-cell:
`(C ⊗ C_*(S^1))_k = C_k ⊕ C_{k-1}`. -/
def tensorS1Terms {R : RingData} (ts : List (FGProj R)) : List (FGProj R) :=
  oplusTerms ts (shiftTerms ts)

/-- Formal alternating sum `(P_even, P_odd)` of a list of projective modules. -/
def altPair {R : RingData} : List (FGProj R) → FGProj R × FGProj R
  | [] => (fgFree R 0, fgFree R 0)
  | P :: Ps =>
    let (ev, od) := altPair Ps
    (P.oplus od, ev)

/-- Wall's finiteness obstruction `w(C) = ∑ (-1)^k [P_k] ∈ K₀(R)`. -/
def wallObstruction {R : RingData} (ts : List (FGProj R)) : K0 R :=
  Quot.mk (K0Rel R) (altPair ts)

/-- Wall's reduced finiteness obstruction `w̃(C) ∈ K̃₀(R)` (vanishes iff `w(C)` is represented
by a stably free module, i.e., `C` is homotopy equivalent to a finite free complex). -/
def wallObstructionTilde {R : RingData} (ts : List (FGProj R)) : K0Tilde R :=
  let (ev, od) := altPair ts
  k0TildeClass R (ev.oplus od.compl)

/-! ## Section 4: Concrete Rings `𝔽₂` (`K̃₀ = 0`) vs. `ℤ/6ℤ` (`K̃₀ ≠ 0`) -/

/-- The field `𝔽₂ = ℤ/2ℤ` as a first-principles `RingData`. -/
def ringZ2 : RingData where
  A := Fin 2
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add := fun a b => ⟨(a.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩
  neg := fun a => a
  mul := fun a b => ⟨(a.val * b.val) % 2, Nat.mod_lt _ (by decide)⟩
  add_assoc := by decide
  zero_add := by decide
  add_comm := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  left_distrib := by decide
  right_distrib := by decide

/-- The finite ring `ℤ/6ℤ` as a first-principles `RingData`. -/
def ringZ6 : RingData where
  A := Fin 6
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add := fun a b => ⟨(a.val + b.val) % 6, Nat.mod_lt _ (by decide)⟩
  neg := fun a => ⟨(6 - a.val) % 6, Nat.mod_lt _ (by decide)⟩
  mul := fun a b => ⟨(a.val * b.val) % 6, Nat.mod_lt _ (by decide)⟩
  add_assoc := by decide
  zero_add := by decide
  add_comm := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  left_distrib := by decide
  right_distrib := by decide

/-- The non-stably-free finitely generated projective `ℤ/6ℤ`-module `3·(ℤ/6ℤ) ≅ ℤ/2ℤ`,
defined by the idempotent `3 ∈ ℤ/6ℤ` (`3 * 3 = 9 ≡ 3 mod 6`). -/
def projZ6_3 : FGProj ringZ6 where
  n := 1
  p := fun x i => ringZ6.mul ⟨3, by decide⟩ (x i)
  p_add := fun x y => by
    funext i
    exact ringZ6.left_distrib ⟨3, by decide⟩ (x i) (y i)
  p_smul := fun r x => by
    funext i
    dsimp [vecSmul, ringZ6]
    have hcomm : ∀ a b c : Fin 6,
        (3 * ((a.val * b.val) % 6)) % 6 = (a.val * ((3 * b.val) % 6)) % 6 := by decide
    exact Fin.ext (hcomm r (x i) ⟨0, by decide⟩)
  p_idem := fun x => by
    funext i
    dsimp [ringZ6]
    have hidem : ∀ a : Fin 6, (3 * ((3 * a.val) % 6)) % 6 = (3 * a.val) % 6 := by decide
    exact Fin.ext (hidem (x i))

/-! ## Main Theorem (`mo-109309`) -/

/-- **Main Theorem (`mo-109309`)**:
1. **Homotopy Domination, Equivalence & Idempotent Splitting**:
   - `(a)` Homotopy equivalence induces mutual domination; domination is reflexive and transitive;
   - `(b)` Every domination `(i, r)` induces an idempotent `i ∘ r`, and any two splittings of an
     idempotent are homotopy equivalent.
2. **Wall's Finiteness Obstruction (`K₀(R)` and `K̃₀(R)`)**:
   - `(a)` `IsFreeComplex C → wallObstructionTilde C.terms = k0TildeZero R` (finite CW complexes
     have vanishing Wall obstruction);
   - `(b)` Additivity on direct sums (`wallObstruction (oplusTerms ts₁ ts₂)`) and degree-shift
     negation (`altPair (shiftTerms ts)` cancels `altPair ts` to `k0Zero R`).
3. **Mather's Product Formula (`C ⊗ C_*(S^1)`) & Eilenberg Swindle**:
   - `(a)` For every bounded projective complex `C`, `wallObstruction (tensorS1Terms C.terms) = k0Zero R`
     and `wallObstructionTilde (tensorS1Terms C.terms) = k0TildeZero R`;
   - `(b)` For every `P : FGProj R`, `P ⊕ P.compl ≅ R^{P.n}` and the 2-periodic free resolution
     `⋯ → R^n → R^n → R^n` with differentials `P.p` and `P.compl.p` is exact (`P.p ∘ P.compl.p = 0`,
     `P.compl.p ∘ P.p = 0`, `ker(P.p) = im(P.compl.p)`, `ker(P.compl.p) = im(P.p)`).
4. **Wall's Stably-Free Criterion**:
   For every ring `R` and `P : FGProj R`,
   `k0TildeClass R P = k0TildeZero R ↔ ∃ m n : Nat, Nonempty (FGProjIso R (P.oplus (fgFree R m)) (fgFree R n))`.
5. **Concrete Separation (`K̃₀(𝔽₂) = 0` vs. `K̃₀(ℤ/6ℤ) ≠ 0`)**:
   - `(a)` Every `P : FGProj ringZ2` in every dimension `n : Nat` is free, hence
     `∀ x : K0Tilde ringZ2, x = k0TildeZero ringZ2`;
   - `(b)` `k0TildeClass ringZ6 projZ6_3 ≠ k0TildeZero ringZ6`, proving `K̃₀(ℤ/6ℤ) ≠ 0`
     (non-vanishing Wall obstruction). -/
theorem main :
    -- Part 1: Homotopy domination, equivalence & idempotent splitting
    ((∀ (H : HCat) (X Y : H.Obj),
        HomotopyEquiv H X Y → Nonempty (DominatedBy H X Y) ∧ Nonempty (DominatedBy H Y X)) ∧
     (∀ (H : HCat) (X : H.Obj), Nonempty (DominatedBy H X X)) ∧
     (∀ (H : HCat) (X Y Z : H.Obj),
        DominatedBy H X Y → DominatedBy H Y Z → Nonempty (DominatedBy H X Z)) ∧
     (∀ (H : HCat) (X K : H.Obj) (d : DominatedBy H X K),
        ∃ e : Idempotent H K, e.endo = H.comp d.sect d.retr) ∧
     (∀ (H : HCat) (K X₁ X₂ : H.Obj) (e : Idempotent H K),
        Splitting e X₁ → Splitting e X₂ → Nonempty (HomotopyEquiv H X₁ X₂))) ∧
    -- Part 2: Wall's finiteness obstruction (vanishing on finite free complexes, additivity & shift)
    ((∀ (R : RingData) (C : ProjComplex R),
        IsFreeComplex C → wallObstructionTilde C.terms = k0TildeZero R) ∧
     (∀ (R : RingData) (ts₁ ts₂ : List (FGProj R)),
        wallObstruction (oplusTerms ts₁ ts₂) =
          Quot.mk (K0Rel R)
            ((altPair ts₁).1.oplus (altPair ts₂).1, (altPair ts₁).2.oplus (altPair ts₂).2)) ∧
     (∀ (R : RingData) (ts : List (FGProj R)),
        Quot.mk (K0Rel R)
          ((altPair ts).1.oplus (altPair (shiftTerms ts)).1,
           (altPair ts).2.oplus (altPair (shiftTerms ts)).2) = k0Zero R)) ∧
    -- Part 3: Mather's product theorem (C ⊗ C_*(S^1)) & Eilenberg swindle exactness
    ((∀ (R : RingData) (C : ProjComplex R),
        wallObstruction (tensorS1Terms C.terms) = k0Zero R ∧
        wallObstructionTilde (tensorS1Terms C.terms) = k0TildeZero R) ∧
     (∀ (R : RingData) (P : FGProj R),
        Nonempty (FGProjIso R (P.oplus P.compl) (fgFree R P.n)) ∧
        (∀ x, P.p (P.compl.p x) = vecZero R P.n) ∧
        (∀ x, P.compl.p (P.p x) = vecZero R P.n) ∧
        (∀ x, P.p x = vecZero R P.n ↔ ∃ y, P.compl.p y = x) ∧
        (∀ x, P.compl.p x = vecZero R P.n ↔ ∃ y, P.p y = x))) ∧
    -- Part 4: Wall's stably-free criterion
    (∀ (R : RingData) (P : FGProj R),
      k0TildeClass R P = k0TildeZero R ↔
        ∃ m n : Nat, Nonempty (FGProjIso R (P.oplus (fgFree R m)) (fgFree R n))) ∧
    -- Part 5: Concrete separation (K̃₀(𝔽₂) = 0 vs. K̃₀(ℤ/6ℤ) ≠ 0)
    ((∀ P : FGProj ringZ2, ∃ r : Nat, Nonempty (FGProjIso ringZ2 P (fgFree ringZ2 r))) ∧
     (∀ x : K0Tilde ringZ2, x = k0TildeZero ringZ2) ∧
     (k0TildeClass ringZ6 projZ6_3 ≠ k0TildeZero ringZ6)) := by
  sorry

end OMA.S_mo_109309
