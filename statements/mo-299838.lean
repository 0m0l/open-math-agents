import Mathlib.Init

/-!
# MathOverflow 299838: Definition of Local L-Function and Epsilon-Factor for a Torus

We formalize the affirmative answer to MathOverflow 299838 (Langlands's Local
Langlands Correspondence for tori combined with Artin–Deligne–Tate local factors
for Weil group representations):
1. **1-Cocycle & Split-Torus LLC Bijection**: For any torus `T` over a local field
   with dual torus `T_hat` carrying a Weil-group action `A`, `L`-homomorphisms
   `φ : W → {}^L T = T_hat ⋊ W` are in canonical bijection with 1-cocycles
   `Cocycle1 A`; when `T` is split (trivial `W`-action), `T_hat`-conjugacy classes
   `LParamClass A` are in canonical bijection with group homomorphisms `W → T_hat`
   (identifying characters of `T(k)` with Langlands parameters via local class
   field theory).
2. **Conjugacy Invariance of Pullback**: Pulling back any finite-dimensional
   representation `r : {}^L T → GL_n(R)` along two `T_hat`-conjugate parameters
   `φ1, φ2` yields isomorphic Weil-group representations `r ∘ φ1 ≃ r ∘ φ2`.
3. **Well-Defined Local `L`-Functions and `ε`-Factors for Arbitrary Tori**:
   Any isomorphism-invariant, direct-sum-multiplicative Weil-group local factor
   system `(L, ε)` (Artin–Deligne–Tate) descends canonically along `r ∘ φ` to
   well-defined functions `torusL` and `torusEps` on `LParamClass A`, both
   multiplicative on direct sums of `L`-group representations.
4. **Explicit Tate & Unramified Euler Factors in `R[[X]]`**: The explicit
   formal-power-series Tate factor `tateL1` satisfies `(1 - a X) · tateL1 true a = 1`
   in the unramified case, `tateL1 false a = 1` in the ramified case,
   multiplicativity on concatenation of weight lists, and exact inversion
   `eulerPoly l · splitTorusL (l.map (true, ·)) = 1` in the unramified case.
-/

namespace OMA.S_mo_299838

/-- Bijectivity predicate. -/
def IsBijective {α β : Type} (f : α → β) : Prop :=
  (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)

/-- First-principles group. -/
structure Grp where
  carrier : Type
  one : carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- First-principles commutative group (modeling the dual torus `T_hat`). -/
structure CommGrp extends Grp where
  mul_comm : ∀ a b, mul a b = mul b a

/-- Group homomorphism. -/
structure GrpHom (G H : Grp) where
  toFun : G.carrier → H.carrier
  map_one : toFun G.one = H.one
  map_mul : ∀ a b, toFun (G.mul a b) = H.mul (toFun a) (toFun b)

/-- First-principles commutative ring with unity (modeling `ℂ`). -/
structure CommRing where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

/-- Finite sum over `Fin n` in a commutative ring `R`. -/
def finSum (R : CommRing) : {n : Nat} → (Fin n → R.carrier) → R.carrier
  | 0, _ => R.zero
  | _ + 1, f => R.add (finSum R (fun i => f i.castSucc)) (f (Fin.last _))

/-- Rectangular matrix multiplication `(m × k) · (k × n) → (m × n)` over `R`. -/
def rectMatMul (R : CommRing) {m k n : Nat}
    (A : Fin m → Fin k → R.carrier) (B : Fin k → Fin n → R.carrier) :
    Fin m → Fin n → R.carrier :=
  fun i j => finSum R (fun t => R.mul (A i t) (B t j))

/-- Identity matrix `I_n` over `R`. -/
def matId (R : CommRing) (n : Nat) : Fin n → Fin n → R.carrier :=
  fun i j => if i.val == j.val then R.one else R.zero

/-- Formal power series `R[[X]]` represented by coefficient sequences `Nat → R`. -/
def FPS (R : CommRing) : Type := Nat → R.carrier

/-- Sum `∑_{i=0}^{k} f i * g (n - i)` for the Cauchy product in `R[[X]]`. -/
def cauchySum (R : CommRing) (f g : FPS R) (n : Nat) : Nat → R.carrier
  | 0 => R.mul (f 0) (g n)
  | k + 1 => R.add (cauchySum R f g n k) (R.mul (f (k + 1)) (g (n - (k + 1))))

/-- Multiplication (Cauchy product) in `R[[X]]`. -/
def fpsMul (R : CommRing) (f g : FPS R) : FPS R :=
  fun n => cauchySum R f g n n

/-- Multiplicative identity `1` in `R[[X]]`. -/
def fpsOne (R : CommRing) : FPS R
  | 0 => R.one
  | _ + 1 => R.zero

/-- Linear Euler polynomial `1 - a X` in `R[[X]]`. -/
def fpsLinear (R : CommRing) (a : R.carrier) : FPS R
  | 0 => R.one
  | 1 => R.neg a
  | _ + 2 => R.zero

/-- `n`-th power of an element in a commutative ring `R`. -/
def ringPow (R : CommRing) (a : R.carrier) : Nat → R.carrier
  | 0 => R.one
  | n + 1 => R.mul (ringPow R a n) a

/-- Geometric series `(1 - a X)^{-1} = ∑_{n=0}^∞ a^n X^n` in `R[[X]]`. -/
def fpsGeom (R : CommRing) (a : R.carrier) : FPS R :=
  fun n => ringPow R a n

/-- Tate 1-dimensional local `L`-factor: `(1 - a X)^{-1}` if unramified, `1` if ramified. -/
def tateL1 (R : CommRing) (unram : Bool) (a : R.carrier) : FPS R :=
  if unram then fpsGeom R a else fpsOne R

/-- Product of Tate 1-dimensional local `L`-factors over a list of `(unramified?, a_i)` pairs. -/
def splitTorusL (R : CommRing) : List (Bool × R.carrier) → FPS R
  | [] => fpsOne R
  | (b, a) :: rest => fpsMul R (tateL1 R b a) (splitTorusL R rest)

/-- Unramified Euler denominator polynomial `∏_i (1 - a_i X)` in `R[[X]]`. -/
def eulerPoly (R : CommRing) : List R.carrier → FPS R
  | [] => fpsOne R
  | a :: rest => fpsMul R (fpsLinear R a) (eulerPoly R rest)

/-- Weil group data `(W_k, I_k, Frob)` of a local field `k`. -/
structure WeilData where
  W : Grp
  inertia : W.carrier → Prop
  inertia_one : inertia W.one
  inertia_mul : ∀ a b, inertia a → inertia b → inertia (W.mul a b)
  inertia_inv : ∀ a, inertia a → inertia (W.inv a)
  inertia_conj : ∀ w a, inertia a → inertia (W.mul (W.mul w a) (W.inv w))
  frob : W.carrier

/-- Dual torus `T_hat` equipped with an algebraic action of a group `W` (modeling `W_k`). -/
structure TorusDualAction (W : Grp) where
  T_hat : CommGrp
  act : W.carrier → T_hat.carrier → T_hat.carrier
  act_one_grp : ∀ t, act W.one t = t
  act_mul_grp : ∀ w1 w2 t, act (W.mul w1 w2) t = act w1 (act w2 t)
  act_one_elem : ∀ w, act w T_hat.one = T_hat.one
  act_mul_elem : ∀ w t1 t2, act w (T_hat.mul t1 t2) = T_hat.mul (act w t1) (act w t2)

/-- Split torus dual action: `W` acts trivially on `T_hat`. -/
def splitTorusAction (W : Grp) (T_hat : CommGrp) : TorusDualAction W where
  T_hat := T_hat
  act := fun _ t => t
  act_one_grp := fun _ => rfl
  act_mul_grp := fun _ _ _ => rfl
  act_one_elem := fun _ => rfl
  act_mul_elem := fun _ _ _ => rfl

/-- The `L`-group `{}^L T = T_hat ⋊ W` as a semidirect product group. -/
def lGroup {W : Grp} (A : TorusDualAction W) : Grp where
  carrier := A.T_hat.carrier × W.carrier
  one := (A.T_hat.one, W.one)
  mul := fun p q => (A.T_hat.mul p.1 (A.act p.2 q.1), W.mul p.2 q.2)
  inv := fun p => (A.act (W.inv p.2) (A.T_hat.inv p.1), W.inv p.2)
  mul_assoc := fun p q r => Prod.ext
    (by
      rw [A.act_mul_elem, A.act_mul_grp, A.T_hat.mul_assoc])
    (W.mul_assoc p.2 q.2 r.2)
  one_mul := fun p => Prod.ext
    (by rw [A.act_one_grp, A.T_hat.one_mul])
    (W.one_mul p.2)
  mul_one := fun p => Prod.ext
    (by rw [A.act_one_elem, A.T_hat.mul_one])
    (W.mul_one p.2)
  inv_mul := fun p => Prod.ext
    (by
      rw [← A.act_mul_elem, A.T_hat.inv_mul, A.act_one_elem])
    (W.inv_mul p.2)
  mul_inv := fun p => Prod.ext
    (by
      rw [← A.act_mul_grp, W.mul_inv, A.act_one_grp, A.T_hat.mul_inv])
    (W.mul_inv p.2)

/-- A 1-cocycle `c : W → T_hat` for the `W`-action `A`. -/
structure Cocycle1 {W : Grp} (A : TorusDualAction W) where
  toFun : W.carrier → A.T_hat.carrier
  cocycle_law : ∀ w1 w2, toFun (W.mul w1 w2) = A.T_hat.mul (toFun w1) (A.act w1 (toFun w2))

/-- A Langlands parameter (`L`-homomorphism) `φ : W → {}^L T` splitting the projection to `W`. -/
structure LParam {W : Grp} (A : TorusDualAction W) where
  hom : GrpHom W (lGroup A)
  proj_eq_id : ∀ w, (hom.toFun w).2 = w

/-- `T_hat`-conjugacy equivalence relation on Langlands parameters. -/
def LParamConj {W : Grp} (A : TorusDualAction W) (φ1 φ2 : LParam A) : Prop :=
  ∃ t : A.T_hat.carrier, ∀ w : W.carrier,
    φ2.hom.toFun w =
      (lGroup A).mul ((lGroup A).mul (t, W.one) (φ1.hom.toFun w))
        ((lGroup A).inv (t, W.one))

/-- `T_hat`-conjugacy classes of Langlands parameters (modeling `H^1(W_k, T_hat)`). -/
def LParamClass {W : Grp} (A : TorusDualAction W) : Type :=
  Quot (LParamConj A)

/-- Finite-dimensional matrix representation of a group `G` over `R`. -/
structure Rep (G : Grp) (R : CommRing) where
  dim : Nat
  mat : G.carrier → Fin dim → Fin dim → R.carrier
  mat_one : mat G.one = matId R dim
  mat_mul : ∀ g h, mat (G.mul g h) = rectMatMul R (mat g) (mat h)

/-- Isomorphism of finite-dimensional representations via mutually inverse intertwining matrices. -/
def RepIso {G : Grp} {R : CommRing} (ρ1 ρ2 : Rep G R) : Prop :=
  ∃ (P : Fin ρ2.dim → Fin ρ1.dim → R.carrier) (Pinv : Fin ρ1.dim → Fin ρ2.dim → R.carrier),
    rectMatMul R P Pinv = matId R ρ2.dim ∧
    rectMatMul R Pinv P = matId R ρ1.dim ∧
    ∀ g, rectMatMul R P (ρ1.mat g) = rectMatMul R (ρ2.mat g) P

/-- Block-diagonal matrix of two square matrices of dimensions `d1` and `d2`. -/
def blockDiag (R : CommRing) {d1 d2 : Nat}
    (A : Fin d1 → Fin d1 → R.carrier) (B : Fin d2 → Fin d2 → R.carrier) :
    Fin (d1 + d2) → Fin (d1 + d2) → R.carrier :=
  fun i j =>
    if hi : i.val < d1 then
      if hj : j.val < d1 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else R.zero
    else
      if hj : j.val < d1 then R.zero
      else B ⟨i.val - d1, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.isLt⟩
             ⟨j.val - d1, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.isLt⟩

/-- Direct sum of two representations of `G` over `R`. -/
def repDirectSum {G : Grp} {R : CommRing} (ρ1 ρ2 : Rep G R) : Rep G R where
  dim := ρ1.dim + ρ2.dim
  mat := fun g => blockDiag R (ρ1.mat g) (ρ2.mat g)
  mat_one := by
    funext i j
    simp only [blockDiag, matId, ρ1.mat_one, ρ2.mat_one]
    split
    · rename_i hi
      split
      · rfl
      · rename_i hj
        have hne : (i.val == j.val) = false := by
          cases h : (i.val == j.val) with
          | false => rfl
          | true =>
            have heq : i.val = j.val := beq_iff_eq.mp h
            exact False.elim (hj (heq ▸ hi))
        rw [hne]
        rfl
    · rename_i hi
      split
      · rename_i hj
        have hne : (i.val == j.val) = false := by
          cases h : (i.val == j.val) with
          | false => rfl
          | true =>
            have heq : i.val = j.val := beq_iff_eq.mp h
            exact False.elim (hi (heq.symm ▸ hj))
        rw [hne]
        rfl
      · rename_i hj
        have hgei : ρ1.dim ≤ i.val := Nat.le_of_not_lt hi
        have hgej : ρ1.dim ≤ j.val := Nat.le_of_not_lt hj
        have hbeq : (i.val - ρ1.dim == j.val - ρ1.dim) = (i.val == j.val) := by
          cases h1 : (i.val == j.val) with
          | true =>
            have heq : i.val = j.val := beq_iff_eq.mp h1
            rw [heq]
            exact beq_self_eq_true _
          | false =>
            cases h2 : (i.val - ρ1.dim == j.val - ρ1.dim) with
            | false => rfl
            | true =>
              have hsub : i.val - ρ1.dim = j.val - ρ1.dim := beq_iff_eq.mp h2
              have heq : i.val = j.val := by
                have h3 := congrArg (· + ρ1.dim) hsub
                rw [Nat.sub_add_cancel hgei, Nat.sub_add_cancel hgej] at h3
                exact h3
              rw [heq, beq_self_eq_true] at h1
              cases h1
        rw [hbeq]
  mat_mul := fun g h => by
    have hmul_zero_l : ∀ a : R.carrier, R.mul R.zero a = R.zero := by
      intro a
      have h1 : R.mul (R.add R.zero R.zero) a = R.add (R.mul R.zero a) (R.mul R.zero a) :=
        R.right_distrib R.zero R.zero a
      rw [R.zero_add] at h1
      have h2 := congrArg (R.add (R.neg (R.mul R.zero a))) h1
      rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h2
      exact h2.symm
    have hmul_zero_r : ∀ a : R.carrier, R.mul a R.zero = R.zero := by
      intro a
      rw [R.mul_comm]
      exact hmul_zero_l a
    have hsum_split : ∀ (m k : Nat) (f : Fin (m + k) → R.carrier),
        finSum R f = R.add
          (finSum R (fun t : Fin m => f ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right m k)⟩))
          (finSum R (fun t : Fin k => f ⟨m + t.val, Nat.add_lt_add_left t.isLt m⟩)) := by
      intro m k
      induction k with
      | zero =>
        intro f
        change finSum R f = R.add (finSum R f) R.zero
        rw [R.add_zero]
      | succ k ih =>
        intro f
        change R.add (finSum R (fun t : Fin (m + k) => f t.castSucc)) (f (Fin.last (m + k))) =
          R.add (finSum R (fun t : Fin m => f ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right m (k + 1))⟩))
            (R.add (finSum R (fun t : Fin k => f ⟨m + t.val, Nat.add_lt_add_left (Nat.lt_succ_of_lt t.isLt) m⟩))
              (f ⟨m + k, Nat.lt_succ_self (m + k)⟩))
        rw [ih (fun t => f t.castSucc), R.add_assoc]
        rfl
    have hsum_zero : ∀ (m : Nat) (f : Fin m → R.carrier),
        (∀ t, f t = R.zero) → finSum R f = R.zero := by
      intro m
      induction m with
      | zero => intro _ _; rfl
      | succ m ih =>
        intro f hf
        change R.add (finSum R (fun t => f t.castSucc)) (f (Fin.last m)) = R.zero
        rw [ih _ (fun t => hf t.castSucc), hf (Fin.last m), R.zero_add]
    funext i j
    simp only [blockDiag, rectMatMul, ρ1.mat_mul, ρ2.mat_mul]
    rw [hsum_split ρ1.dim ρ2.dim]
    cases Nat.decLt i.val ρ1.dim with
    | isTrue hi =>
      cases Nat.decLt j.val ρ1.dim with
      | isTrue hj =>
        simp only [hi, hj, ↓reduceDIte]
        have hright : finSum R (fun t : Fin ρ2.dim =>
            R.mul (if h1 : ρ1.dim + t.val < ρ1.dim then ρ1.mat g ⟨i.val, hi⟩ ⟨ρ1.dim + t.val, h1⟩ else R.zero)
              (if h2 : ρ1.dim + t.val < ρ1.dim then ρ1.mat h ⟨ρ1.dim + t.val, h2⟩ ⟨j.val, hj⟩ else R.zero)) = R.zero := by
          apply hsum_zero
          intro t
          have hnot : ¬ (ρ1.dim + t.val < ρ1.dim) := Nat.not_lt.mpr (Nat.le_add_right ρ1.dim t.val)
          simp only [hnot, ↓reduceDIte]
          exact hmul_zero_l R.zero
        have hleft : finSum R (fun t : Fin ρ1.dim =>
            R.mul (if h1 : t.val < ρ1.dim then ρ1.mat g ⟨i.val, hi⟩ ⟨t.val, h1⟩ else R.zero)
              (if h2 : t.val < ρ1.dim then ρ1.mat h ⟨t.val, h2⟩ ⟨j.val, hj⟩ else R.zero)) =
            finSum R (fun t : Fin ρ1.dim => R.mul (ρ1.mat g ⟨i.val, hi⟩ t) (ρ1.mat h t ⟨j.val, hj⟩)) := by
          congr 1
          funext t
          simp only [t.isLt, ↓reduceDIte]
        rw [hleft, hright, R.add_zero]
      | isFalse hj =>
        simp only [hi, hj, ↓reduceDIte]
        have hleft : finSum R (fun t : Fin ρ1.dim =>
            R.mul (if h1 : t.val < ρ1.dim then ρ1.mat g ⟨i.val, hi⟩ ⟨t.val, h1⟩ else R.zero)
              (if _ : t.val < ρ1.dim then R.zero else
                ρ2.mat h ⟨t.val - ρ1.dim, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt ‹_›) (Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right _ _))⟩
                  ⟨j.val - ρ1.dim, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.isLt⟩)) = R.zero := by
          apply hsum_zero
          intro t
          simp only [t.isLt, ↓reduceDIte]
          exact hmul_zero_r _
        have hright : finSum R (fun t : Fin ρ2.dim =>
            R.mul (if h1 : ρ1.dim + t.val < ρ1.dim then ρ1.mat g ⟨i.val, hi⟩ ⟨ρ1.dim + t.val, h1⟩ else R.zero)
              (if h2 : ρ1.dim + t.val < ρ1.dim then R.zero else
                ρ2.mat h ⟨ρ1.dim + t.val - ρ1.dim, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h2) (Nat.add_lt_add_left t.isLt ρ1.dim)⟩
                  ⟨j.val - ρ1.dim, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.isLt⟩)) = R.zero := by
          apply hsum_zero
          intro t
          have hnot : ¬ (ρ1.dim + t.val < ρ1.dim) := Nat.not_lt.mpr (Nat.le_add_right ρ1.dim t.val)
          simp only [hnot, ↓reduceDIte]
          exact hmul_zero_l _
        rw [hleft, hright, R.zero_add]
    | isFalse hi =>
      cases Nat.decLt j.val ρ1.dim with
      | isTrue hj =>
        simp only [hi, hj, ↓reduceDIte]
        have hleft : finSum R (fun t : Fin ρ1.dim =>
            R.mul (if h1 : t.val < ρ1.dim then R.zero else
              ρ2.mat g ⟨i.val - ρ1.dim, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.isLt⟩
                ⟨t.val - ρ1.dim, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) (Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right _ _))⟩)
              (if h2 : t.val < ρ1.dim then ρ1.mat h ⟨t.val, h2⟩ ⟨j.val, hj⟩ else R.zero)) = R.zero := by
          apply hsum_zero
          intro t
          simp only [t.isLt, ↓reduceDIte]
          exact hmul_zero_l _
        have hright : finSum R (fun t : Fin ρ2.dim =>
            R.mul (if h1 : ρ1.dim + t.val < ρ1.dim then R.zero else
              ρ2.mat g ⟨i.val - ρ1.dim, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.isLt⟩
                ⟨ρ1.dim + t.val - ρ1.dim, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) (Nat.add_lt_add_left t.isLt ρ1.dim)⟩)
              (if h2 : ρ1.dim + t.val < ρ1.dim then ρ1.mat h ⟨ρ1.dim + t.val, h2⟩ ⟨j.val, hj⟩ else R.zero)) = R.zero := by
          apply hsum_zero
          intro t
          have hnot : ¬ (ρ1.dim + t.val < ρ1.dim) := Nat.not_lt.mpr (Nat.le_add_right ρ1.dim t.val)
          simp only [hnot, ↓reduceDIte]
          exact hmul_zero_r _
        rw [hleft, hright, R.zero_add]
      | isFalse hj =>
        simp only [hi, hj, ↓reduceDIte]
        have hleft : finSum R (fun t : Fin ρ1.dim =>
            R.mul (if h1 : t.val < ρ1.dim then R.zero else
              ρ2.mat g ⟨i.val - ρ1.dim, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.isLt⟩
                ⟨t.val - ρ1.dim, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) (Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right _ _))⟩)
              (if h2 : t.val < ρ1.dim then R.zero else
                ρ2.mat h ⟨t.val - ρ1.dim, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h2) (Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right _ _))⟩
                  ⟨j.val - ρ1.dim, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.isLt⟩)) = R.zero := by
          apply hsum_zero
          intro t
          simp only [t.isLt, ↓reduceDIte]
          exact hmul_zero_l R.zero
        have hright : finSum R (fun t : Fin ρ2.dim =>
            R.mul (if h1 : ρ1.dim + t.val < ρ1.dim then R.zero else
              ρ2.mat g ⟨i.val - ρ1.dim, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.isLt⟩
                ⟨ρ1.dim + t.val - ρ1.dim, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) (Nat.add_lt_add_left t.isLt ρ1.dim)⟩)
              (if h2 : ρ1.dim + t.val < ρ1.dim then R.zero else
                ρ2.mat h ⟨ρ1.dim + t.val - ρ1.dim, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h2) (Nat.add_lt_add_left t.isLt ρ1.dim)⟩
                  ⟨j.val - ρ1.dim, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.isLt⟩)) =
            finSum R (fun t : Fin ρ2.dim =>
              R.mul (ρ2.mat g ⟨i.val - ρ1.dim, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.isLt⟩ t)
                    (ρ2.mat h t ⟨j.val - ρ1.dim, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.isLt⟩)) := by
          congr 1
          funext t
          have hnot : ¬ (ρ1.dim + t.val < ρ1.dim) := Nat.not_lt.mpr (Nat.le_add_right ρ1.dim t.val)
          simp only [hnot, ↓reduceDIte]
          have hsub : (⟨ρ1.dim + t.val - ρ1.dim, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hnot) (Nat.add_lt_add_left t.isLt ρ1.dim)⟩ : Fin ρ2.dim) = t := by
            apply Fin.ext
            exact Nat.add_sub_cancel_left ρ1.dim t.val
          rw [hsub]
        rw [hleft, hright, R.zero_add]

/-- Pullback `r ∘ φ : W → GL_n(R)` of an `L`-group representation along a Langlands parameter `φ`. -/
def pullbackRep {W : Grp} {A : TorusDualAction W} {R : CommRing}
    (r : Rep (lGroup A) R) (φ : LParam A) : Rep W R where
  dim := r.dim
  mat := fun w => r.mat (φ.hom.toFun w)
  mat_one := by rw [φ.hom.map_one, r.mat_one]
  mat_mul := fun w1 w2 => by rw [φ.hom.map_mul, r.mat_mul]

/-- An Artin–Deligne–Tate local `(L, ε)`-factor system on finite-dimensional Weil-group representations. -/
structure LocalFactorSystem (W : WeilData) (R : CommRing) where
  L_factor : Rep W.W R → FPS R
  eps_factor : Rep W.W R → FPS R
  L_iso_inv : ∀ ρ1 ρ2, RepIso ρ1 ρ2 → L_factor ρ1 = L_factor ρ2
  eps_iso_inv : ∀ ρ1 ρ2, RepIso ρ1 ρ2 → eps_factor ρ1 = eps_factor ρ2
  L_direct_sum : ∀ ρ1 ρ2, L_factor (repDirectSum ρ1 ρ2) = fpsMul R (L_factor ρ1) (L_factor ρ2)
  eps_direct_sum : ∀ ρ1 ρ2, eps_factor (repDirectSum ρ1 ρ2) = fpsMul R (eps_factor ρ1) (eps_factor ρ2)

theorem main :
    -- 1. 1-cocycle identification and split-torus Local Langlands bijection
    (∀ (W : Grp) (A : TorusDualAction W),
      ∃ e : LParam A → Cocycle1 A, IsBijective e) ∧
    (∀ (W : Grp) (T_hat : CommGrp),
      ∃ e : LParamClass (splitTorusAction W T_hat) → GrpHom W T_hat.toGrp, IsBijective e) ∧
    -- 2. T_hat-conjugate Langlands parameters yield isomorphic Weil-group pullbacks
    (∀ (W : Grp) (A : TorusDualAction W) (R : CommRing) (r : Rep (lGroup A) R)
       (φ1 φ2 : LParam A),
      LParamConj A φ1 φ2 → RepIso (pullbackRep r φ1) (pullbackRep r φ2)) ∧
    -- 3. Well-defined, direct-sum-multiplicative local L-functions and ε-factors for arbitrary tori
    (∀ (W : WeilData) (R : CommRing) (A : TorusDualAction W.W) (F : LocalFactorSystem W R),
      ∃ (torusL : LParamClass A → Rep (lGroup A) R → FPS R)
        (torusEps : LParamClass A → Rep (lGroup A) R → FPS R),
        (∀ (φ : LParam A) (r : Rep (lGroup A) R),
          torusL (Quot.mk (LParamConj A) φ) r = F.L_factor (pullbackRep r φ) ∧
          torusEps (Quot.mk (LParamConj A) φ) r = F.eps_factor (pullbackRep r φ)) ∧
        (∀ (c : LParamClass A) (r1 r2 : Rep (lGroup A) R),
          torusL c (repDirectSum r1 r2) = fpsMul R (torusL c r1) (torusL c r2) ∧
          torusEps c (repDirectSum r1 r2) = fpsMul R (torusEps c r1) (torusEps c r2))) ∧
    -- 4. Explicit Tate and unramified Euler factor identities in R[[X]]
    (∀ (R : CommRing),
      (∀ a : R.carrier,
        fpsMul R (fpsLinear R a) (tateL1 R true a) = fpsOne R ∧
        tateL1 R false a = fpsOne R) ∧
      (∀ l1 l2 : List (Bool × R.carrier),
        splitTorusL R (l1 ++ l2) = fpsMul R (splitTorusL R l1) (splitTorusL R l2)) ∧
      (∀ l : List R.carrier,
        fpsMul R (eulerPoly R l) (splitTorusL R (l.map (fun a => (true, a)))) = fpsOne R)) := by
  sorry

end OMA.S_mo_299838
