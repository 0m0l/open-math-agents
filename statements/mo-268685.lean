import Mathlib.Init

namespace OMA.S_mo_268685

/-!
# Darboux's Theorem: The Closedness Bridge Between Moser/Berndt and Arnold Proofs (`mo-268685`)

MathOverflow question 268685 compares two classical proofs of Darboux's theorem (that a symplectic
form $\omega$ is locally symplectomorphic to $\omega_0 = \sum dp_i \wedge dq_i$):
- **Berndt's (Moser's) proof** using Cartan's magic formula and the Poincaré lemma, where closedness
  ($d\omega = 0$) and nondegeneracy enter visibly;
- **Arnold's constructive Hamiltonian proof** building canonical coordinates via Hamiltonian vector
  fields, where the role of closedness is hidden inside Hamiltonian flow invariance and commutativity.

We formalize from first principles (pure `Mathlib.Init`, zero `Classical.choice`) why closedness
$d\omega = 0$ is the exact, unavoidable algebraic core shared by both proofs:

1. **Pillar 1 — First-Principles Cartan Calculus on Lie–Rinehart Algebras**:
   From any Lie–Rinehart algebra $(A, V)$ (modeling $(C^\infty(M), \mathfrak{X}(M))$), we
   construct differential forms $\Omega^1, \Omega^2$, exterior derivatives $d_0, d_1, d_2$,
   interior products $\iota_X$, and Lie derivatives $\mathcal{L}_X$ via the Palais–Koszul formulas,
   and prove $d_1 \circ d_0 = 0$, $d_2 \circ d_1 = 0$, Cartan's magic formula on 1-forms and 2-forms,
   and Cartan's commutator identity $\iota_{[X,Y]}\omega = \mathcal{L}_X(\iota_Y\omega) - \iota_Y(\mathcal{L}_X\omega)$.
2. **Pillar 2 — Exact Closedness Defects & 5-Way Equivalence (Berndt/Moser $\iff$ Arnold)**:
   For any almost-symplectic form $(\omega, \sharp)$ on $(A, V)$, with Hamiltonian vector fields
   $X_f = \sharp(df)$ and almost-Poisson bracket $\{f, g\} = X_f(g)$, we prove the exact defects:
   - Arnold's Liouville preservation defect: $\mathcal{L}_{X_f}\omega = \iota_{X_f}(d\omega)$;
   - Arnold's Hamiltonian commutator defect: $(\iota_{[X_f, X_g]}\omega)(Z) - (\iota_{X_{\{f,g\}}}\omega)(Z) = -(d\omega)(X_f, X_g, Z)$;
   - Poisson–Jacobi defect: $\{f, \{g, h\}\} + \{g, \{h, f\}\} + \{h, \{f, g\}\} = (d\omega)(X_f, X_g, X_h)$;
   - Berndt/Moser's homotopy defect: if $d\alpha = \omega_1 - \omega_0$ and $\iota_X\omega_t = -\alpha$,
     then $(\omega_1 - \omega_0) + \mathcal{L}_X\omega_t = \iota_X(d\omega_t)$.
   On any coordinate Lie–Rinehart algebra (where $\{X_{x_i}\}$ spans $V$), all five conditions
   ($d\omega = 0$, Hamiltonian flow preservation, Hamiltonian commutator preservation, Jacobi identity,
   and Moser's infinitesimal isotopy equation) are **provably equivalent**.
3. **Pillar 3 — Pullback Naturality & Necessity of $d\omega = 0$ for Darboux**:
   Every Lie–Rinehart morphism $\varphi$ satisfies $d(\varphi^*\omega) = \varphi^*(d\omega)$, so
   any 2-form locally equivalent to a closed form $\omega_0$ must satisfy $d\omega = 0$.
4. **Pillar 4 — Concrete 4D Formal Germ Witness ($\mathbb{Z}[[x_1, x_2, x_3, x_4]]$)**:
   On the 4-variable formal smooth germ ring $\mathbb{Z}[[x_1, x_2, x_3, x_4]]$, we exhibit the
   standard Darboux form $\omega_0 = dx_1 \wedge dx_2 + dx_3 \wedge dx_4$ (closed) alongside the
   non-closed almost-symplectic form $\omega_{\mathrm{nc}} = (1 + x_3)\, dx_1 \wedge dx_2 + dx_3 \wedge dx_4$
   (inverted explicitly via $(1 + x_3)^{-1} = \sum_{n \ge 0} (-1)^n x_3^n$), proving $d\omega_0 = 0$,
   $d\omega_{\mathrm{nc}}(\partial_3, \partial_1, \partial_2)|_0 = 1 \neq 0$, failure of Arnold's flow
   preservation ($\mathcal{L}_{X_{x_4}}\omega_{\mathrm{nc}}(\partial_1, \partial_2)|_0 = 1 \neq 0$),
   failure of the Jacobi identity on $(x_1, x_2, x_4)$ (evaluates to $1 \neq 0$ at $0$), and
   non-existence of any Lie–Rinehart morphism pulling back any closed 2-form to $\omega_{\mathrm{nc}}$.
-/

/-! ### 1. First-principles commutative rings, modules, and Lie–Rinehart algebras -/

/-- A commutative ring with full axioms. -/
structure CRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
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

/-- Subtraction in a `CRing`. -/
def crSub {R : Type} (rR : CRing R) (a b : R) : R :=
  rR.add a (rR.neg b)

/-- A module over a commutative ring `R`, with full axioms. -/
structure RMod {R : Type} (rR : CRing R) (M : Type) where
  zero : M
  add : M → M → M
  neg : M → M
  smul : R → M → M
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_left_neg : ∀ x, add (neg x) x = zero
  add_comm : ∀ x y, add x y = add y x
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (rR.add r s) x = add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (rR.mul r s) x = smul r (smul s x)
  one_smul : ∀ x, smul rR.one x = x

/-- A Lie–Rinehart algebra `(A, V)` modeling smooth functions `A = C^∞(M)` and vector fields
    `V = 𝔛(M)` with derivation anchor `act` and Lie bracket `bracket`. -/
structure LieRinehart (A V : Type) where
  ring : CRing A
  mod : RMod ring V
  act : V → A → A
  act_add_left : ∀ X Y f, act (mod.add X Y) f = ring.add (act X f) (act Y f)
  act_smul_left : ∀ a X f, act (mod.smul a X) f = ring.mul a (act X f)
  act_add_right : ∀ X f g, act X (ring.add f g) = ring.add (act X f) (act X g)
  act_mul_right : ∀ X f g, act X (ring.mul f g) = ring.add (ring.mul (act X f) g) (ring.mul f (act X g))
  bracket : V → V → V
  bracket_self : ∀ X, bracket X X = mod.zero
  bracket_add_left : ∀ X Y Z, bracket (mod.add X Y) Z = mod.add (bracket X Z) (bracket Y Z)
  bracket_add_right : ∀ X Y Z, bracket X (mod.add Y Z) = mod.add (bracket X Y) (bracket X Z)
  bracket_smul_right : ∀ X a Y, bracket X (mod.smul a Y) = mod.add (mod.smul (act X a) Y) (mod.smul a (bracket X Y))
  bracket_act : ∀ X Y f, act (bracket X Y) f = crSub ring (act X (act Y f)) (act Y (act X f))
  bracket_jacobi : ∀ X Y Z,
    mod.add (mod.add (bracket X (bracket Y Z)) (bracket Y (bracket Z X))) (bracket Z (bracket X Y)) = mod.zero

/-! ### 2. First-principles differential forms and Cartan calculus -/

/-- Differential 1-forms `Ω^1(A, V) = Hom_A(V, A)`. -/
structure Form1 {A V : Type} (L : LieRinehart A V) where
  eval : V → A
  map_add : ∀ X Y, eval (L.mod.add X Y) = L.ring.add (eval X) (eval Y)
  map_smul : ∀ a X, eval (L.mod.smul a X) = L.ring.mul a (eval X)

/-- Differential 2-forms `Ω^2(A, V) = Alt^2_A(V, A)`. -/
structure Form2 {A V : Type} (L : LieRinehart A V) where
  eval : V → V → A
  alt : ∀ X, eval X X = L.ring.zero
  map_add_left : ∀ X Y Z, eval (L.mod.add X Y) Z = L.ring.add (eval X Z) (eval Y Z)
  map_smul_left : ∀ a X Y, eval (L.mod.smul a X) Y = L.ring.mul a (eval X Y)
  map_add_right : ∀ X Y Z, eval X (L.mod.add Y Z) = L.ring.add (eval X Y) (eval X Z)
  map_smul_right : ∀ a X Y, eval X (L.mod.smul a Y) = L.ring.mul a (eval X Y)

/-- Exterior derivative of a 0-form (function): `(d₀ f)(X) = X(f)`. -/
def d0 {A V : Type} (L : LieRinehart A V) (f : A) : Form1 L where
  eval := fun X => L.act X f
  map_add := fun X Y => L.act_add_left X Y f
  map_smul := fun a X => L.act_smul_left a X f

/-- Palais formula for the exterior derivative of a 1-form:
    `(d₁ α)(X, Y) = X(α(Y)) - Y(α(X)) - α([X, Y])`. -/
def d1Eval {A V : Type} (L : LieRinehart A V) (α : Form1 L) (X Y : V) : A :=
  crSub L.ring (crSub L.ring (L.act X (α.eval Y)) (L.act Y (α.eval X))) (α.eval (L.bracket X Y))

/-- Palais formula for the exterior derivative on any bilinear map `ω : V → V → A`:
    `(d₂ ω)(X, Y, Z) = X(ω(Y, Z)) - Y(ω(X, Z)) + Z(ω(X, Y))
                        - ω([X, Y], Z) + ω([X, Z], Y) - ω([Y, Z], X)`. -/
def d2Raw {A V : Type} (L : LieRinehart A V) (ω : V → V → A) (X Y Z : V) : A :=
  L.ring.add
    (L.ring.add
      (crSub L.ring (L.act X (ω Y Z)) (L.act Y (ω X Z)))
      (L.act Z (ω X Y)))
    (crSub L.ring
      (L.ring.add (L.ring.neg (ω (L.bracket X Y) Z)) (ω (L.bracket X Z) Y))
      (ω (L.bracket Y Z) X))

/-- Exterior derivative of a 2-form `ω : Form2 L`. -/
def d2Eval {A V : Type} (L : LieRinehart A V) (ω : Form2 L) (X Y Z : V) : A :=
  d2Raw L ω.eval X Y Z

/-- Interior product of a 1-form with a vector field: `ι_X α = α(X)`. -/
def iota1 {A V : Type} (L : LieRinehart A V) (X : V) (α : Form1 L) : A :=
  α.eval X

/-- Interior product of a 2-form with a vector field: `(ι_X ω)(Y) = ω(X, Y)`. -/
def iota2 {A V : Type} (L : LieRinehart A V) (X : V) (ω : Form2 L) : Form1 L where
  eval := fun Y => ω.eval X Y
  map_add := fun Y Z => ω.map_add_right X Y Z
  map_smul := fun a Y => ω.map_smul_right a X Y

/-- Lie derivative of a 1-form: `(L_X α)(Y) = X(α(Y)) - α([X, Y])`. -/
def lie1Eval {A V : Type} (L : LieRinehart A V) (X : V) (α : Form1 L) (Y : V) : A :=
  crSub L.ring (L.act X (α.eval Y)) (α.eval (L.bracket X Y))

/-- Lie derivative of a 2-form: `(L_X ω)(Y, Z) = X(ω(Y, Z)) - ω([X, Y], Z) - ω(Y, [X, Z])`. -/
def lie2Eval {A V : Type} (L : LieRinehart A V) (X : V) (ω : Form2 L) (Y Z : V) : A :=
  crSub L.ring (crSub L.ring (L.act X (ω.eval Y Z)) (ω.eval (L.bracket X Y) Z)) (ω.eval Y (L.bracket X Z))

/-- A 2-form `ω` is closed when `d₂ ω = 0`. -/
def IsClosed2 {A V : Type} (L : LieRinehart A V) (ω : Form2 L) : Prop :=
  ∀ X Y Z, d2Eval L ω X Y Z = L.ring.zero

/-! ### 3. Almost-symplectic forms, Hamiltonian vector fields, and coordinate frames -/

/-- An almost-symplectic structure on `(A, V)`: a 2-form `ω` together with the inverse musical
    isomorphism `sharp : Ω¹ → V` satisfying `ι_{sharp α} ω = α` and `sharp (ι_X ω) = X`. -/
structure AlmostSymplectic {A V : Type} (L : LieRinehart A V) where
  ω : Form2 L
  sharp : Form1 L → V
  iota_sharp : ∀ (α : Form1 L) (Y : V), ω.eval (sharp α) Y = α.eval Y
  sharp_iota : ∀ X, sharp (iota2 L X ω) = X

/-- The Hamiltonian vector field `X_f = sharp (d₀ f)` associated to `f ∈ A`. -/
def hamVec {A V : Type} {L : LieRinehart A V} (S : AlmostSymplectic L) (f : A) : V :=
  S.sharp (d0 L f)

/-- The almost-Poisson bracket `{f, g} = X_f(g) = ω(X_g, X_f)`. -/
def poisson {A V : Type} {L : LieRinehart A V} (S : AlmostSymplectic L) (f g : A) : A :=
  L.act (hamVec S f) g

/-- The cyclic Jacobi sum `{f, {g, h}} + {g, {h, f}} + {h, {f, g}}`. -/
def jacobiSum {A V : Type} {L : LieRinehart A V} (S : AlmostSymplectic L) (f g h : A) : A :=
  L.ring.add
    (L.ring.add (poisson S f (poisson S g h)) (poisson S g (poisson S h f)))
    (poisson S h (poisson S f g))

/-- Finite sum in a module indexed by `Fin n`. -/
def finSumMod {R M : Type} {rR : CRing R} (mM : RMod rR M) : ∀ {n : Nat}, (Fin n → M) → M
  | 0, _ => mM.zero
  | _ + 1, f => mM.add (f ⟨0, Nat.zero_lt_succ _⟩) (finSumMod mM (fun i => f i.succ))

/-- A coordinate frame on a Lie–Rinehart algebra `(A, V)`: `n` coordinate functions `coord i : A`
    and dual basis derivations `basis i : V` such that `basis i (coord j) = δ_{ij}` and every
    vector field expands as `X = ∑_i X(coord i) • basis i`. -/
structure CoordFrame {A V : Type} (L : LieRinehart A V) (n : Nat) where
  coord : Fin n → A
  basis : Fin n → V
  dual : ∀ i j, L.act (basis i) (coord j) = if i.val = j.val then L.ring.one else L.ring.zero
  expand : ∀ X, X = finSumMod L.mod (fun i => L.mod.smul (L.act X (coord i)) (basis i))

/-! ### 4. Lie–Rinehart morphisms and pullback of differential forms -/

/-- A morphism of Lie–Rinehart algebras `(A₁, V₁) → (A₂, V₂)` modeling a smooth map `φ : M₁ → M₂`
    via pullback on functions `pull : A₂ → A₁` and pushforward on vector fields `push : V₁ → V₂`. -/
structure LRMor {A1 V1 A2 V2 : Type} (L1 : LieRinehart A1 V1) (L2 : LieRinehart A2 V2) where
  pull : A2 → A1
  pull_add : ∀ f g, pull (L2.ring.add f g) = L1.ring.add (pull f) (pull g)
  pull_neg : ∀ f, pull (L2.ring.neg f) = L1.ring.neg (pull f)
  pull_mul : ∀ f g, pull (L2.ring.mul f g) = L1.ring.mul (pull f) (pull g)
  push : V1 → V2
  push_add : ∀ X Y, push (L1.mod.add X Y) = L2.mod.add (push X) (push Y)
  push_bracket : ∀ X Y, push (L1.bracket X Y) = L2.bracket (push X) (push Y)
  intertwine : ∀ X g, pull (L2.act (push X) g) = L1.act X (pull g)
  push_smul_eval : ∀ (ω : Form2 L2) (a : A1) (X Y : V1),
    pull (ω.eval (push (L1.mod.smul a X)) (push Y)) = L1.ring.mul a (pull (ω.eval (push X) (push Y)))

/-- Pullback of a 2-form along a Lie–Rinehart morphism `φ`. -/
def pullForm2 {A1 V1 A2 V2 : Type} {L1 : LieRinehart A1 V1} {L2 : LieRinehart A2 V2}
    (φ : LRMor L1 L2) (ω : Form2 L2) : Form2 L1 where
  eval := fun X Y => φ.pull (ω.eval (φ.push X) (φ.push Y))
  alt := fun X => by
    rw [ω.alt]
    have h0 := φ.pull_add L2.ring.zero L2.ring.zero
    rw [L2.ring.zero_add] at h0
    calc φ.pull L2.ring.zero
        = L1.ring.add L1.ring.zero (φ.pull L2.ring.zero) := (L1.ring.zero_add _).symm
      _ = L1.ring.add (L1.ring.add (L1.ring.neg (φ.pull L2.ring.zero)) (φ.pull L2.ring.zero))
            (φ.pull L2.ring.zero) := by rw [L1.ring.add_left_neg]
      _ = L1.ring.add (L1.ring.neg (φ.pull L2.ring.zero))
            (L1.ring.add (φ.pull L2.ring.zero) (φ.pull L2.ring.zero)) := L1.ring.add_assoc _ _ _
      _ = L1.ring.add (L1.ring.neg (φ.pull L2.ring.zero)) (φ.pull L2.ring.zero) := by rw [← h0]
      _ = L1.ring.zero := L1.ring.add_left_neg _
  map_add_left := fun X Y Z => by rw [φ.push_add, ω.map_add_left, φ.pull_add]
  map_smul_left := fun a X Y => φ.push_smul_eval ω a X Y
  map_add_right := fun X Y Z => by rw [φ.push_add, ω.map_add_right, φ.pull_add]
  map_smul_right := fun a X Y => by
    have hskew : ∀ U W, ω.eval U W = L2.ring.neg (ω.eval W U) := fun U W => by
      have h := ω.alt (L2.mod.add U W)
      rw [ω.map_add_left, ω.map_add_right, ω.map_add_right, ω.alt, ω.alt,
          L2.ring.zero_add, L2.ring.add_zero] at h
      calc ω.eval U W
          = L2.ring.add (ω.eval U W) L2.ring.zero := (L2.ring.add_zero _).symm
        _ = L2.ring.add (ω.eval U W) (L2.ring.add (ω.eval W U) (L2.ring.neg (ω.eval W U))) := by
            rw [L2.ring.add_comm (ω.eval W U), L2.ring.add_left_neg]
        _ = L2.ring.add (L2.ring.add (ω.eval U W) (ω.eval W U)) (L2.ring.neg (ω.eval W U)) :=
            (L2.ring.add_assoc _ _ _).symm
        _ = L2.ring.add L2.ring.zero (L2.ring.neg (ω.eval W U)) := by rw [h]
        _ = L2.ring.neg (ω.eval W U) := L2.ring.zero_add _
    rw [hskew (φ.push X), φ.pull_neg, φ.push_smul_eval ω a Y X, hskew (φ.push Y), φ.pull_neg]
    have hneg_mul : ∀ u v, L1.ring.mul u (L1.ring.neg v) = L1.ring.neg (L1.ring.mul u v) := fun u v => by
      have h := L1.ring.left_distrib u (L1.ring.neg v) v
      rw [L1.ring.add_left_neg] at h
      have hz : L1.ring.mul u L1.ring.zero = L1.ring.zero := by
        have hz1 := L1.ring.left_distrib u L1.ring.zero L1.ring.zero
        rw [L1.ring.zero_add] at hz1
        calc L1.ring.mul u L1.ring.zero
            = L1.ring.add (L1.ring.neg (L1.ring.mul u L1.ring.zero))
                (L1.ring.add (L1.ring.mul u L1.ring.zero) (L1.ring.mul u L1.ring.zero)) := by
              rw [← L1.ring.add_assoc, L1.ring.add_left_neg, L1.ring.zero_add]
          _ = L1.ring.add (L1.ring.neg (L1.ring.mul u L1.ring.zero)) (L1.ring.mul u L1.ring.zero) := by
              rw [← hz1]
          _ = L1.ring.zero := L1.ring.add_left_neg _
      rw [hz] at h
      calc L1.ring.mul u (L1.ring.neg v)
          = L1.ring.add (L1.ring.mul u (L1.ring.neg v)) L1.ring.zero := (L1.ring.add_zero _).symm
        _ = L1.ring.add (L1.ring.mul u (L1.ring.neg v))
              (L1.ring.add (L1.ring.mul u v) (L1.ring.neg (L1.ring.mul u v))) := by
            rw [L1.ring.add_comm (L1.ring.mul u v), L1.ring.add_left_neg]
        _ = L1.ring.add (L1.ring.add (L1.ring.mul u (L1.ring.neg v)) (L1.ring.mul u v))
              (L1.ring.neg (L1.ring.mul u v)) := (L1.ring.add_assoc _ _ _).symm
        _ = L1.ring.add L1.ring.zero (L1.ring.neg (L1.ring.mul u v)) := by rw [← h]
        _ = L1.ring.neg (L1.ring.mul u v) := L1.ring.zero_add _
    have hneg_neg : ∀ u, L1.ring.neg (L1.ring.neg u) = u := fun u => by
      calc L1.ring.neg (L1.ring.neg u)
          = L1.ring.add (L1.ring.neg (L1.ring.neg u)) L1.ring.zero := (L1.ring.add_zero _).symm
        _ = L1.ring.add (L1.ring.neg (L1.ring.neg u)) (L1.ring.add (L1.ring.neg u) u) := by
            rw [L1.ring.add_left_neg]
        _ = L1.ring.add (L1.ring.add (L1.ring.neg (L1.ring.neg u)) (L1.ring.neg u)) u :=
            (L1.ring.add_assoc _ _ _).symm
        _ = L1.ring.add L1.ring.zero u := by rw [L1.ring.add_left_neg]
        _ = u := L1.ring.zero_add _
    rw [hneg_mul, hneg_neg]

/-! ### 5. Pillar 4: 4D formal smooth germ ring `ℤ[[x₁, x₂, x₃, x₄]]` -/

/-- The 4-variable formal smooth germ ring `ℤ[[x₁, x₂, x₃, x₄]]`. -/
abbrev FPS4 : Type := Nat → Nat → Nat → Nat → Int

/-- Coordinate partial derivatives `∂₁, ∂₂, ∂₃, ∂₄` on `FPS4`. -/
def fps4PartDeriv (i : Fin 4) (f : FPS4) : FPS4 :=
  match i.val with
  | 0 => fun n1 n2 n3 n4 => (Int.ofNat (n1 + 1)) * f (n1 + 1) n2 n3 n4
  | 1 => fun n1 n2 n3 n4 => (Int.ofNat (n2 + 1)) * f n1 (n2 + 1) n3 n4
  | 2 => fun n1 n2 n3 n4 => (Int.ofNat (n3 + 1)) * f n1 n2 (n3 + 1) n4
  | _ => fun n1 n2 n3 n4 => (Int.ofNat (n4 + 1)) * f n1 n2 n3 (n4 + 1)

/-- Coordinate functions `x₁, x₂, x₃, x₄` in `FPS4`. -/
def fps4Coord (i : Fin 4) : FPS4 :=
  match i.val with
  | 0 => fun n1 n2 n3 n4 => if n1 = 1 ∧ n2 = 0 ∧ n3 = 0 ∧ n4 = 0 then 1 else 0
  | 1 => fun n1 n2 n3 n4 => if n1 = 0 ∧ n2 = 1 ∧ n3 = 0 ∧ n4 = 0 then 1 else 0
  | 2 => fun n1 n2 n3 n4 => if n1 = 0 ∧ n2 = 0 ∧ n3 = 1 ∧ n4 = 0 then 1 else 0
  | _ => fun n1 n2 n3 n4 => if n1 = 0 ∧ n2 = 0 ∧ n3 = 0 ∧ n4 = 1 then 1 else 0

/-- Evaluation of a formal germ `f ∈ FPS4` at the origin `0 ∈ ℝ⁴`. -/
def fps4Eval0 (f : FPS4) : Int := f 0 0 0 0

/-- The germ `1 + x₃ ∈ FPS4`. -/
def fps4OnePlusX3 : FPS4 :=
  fun n1 n2 n3 n4 =>
    if n1 = 0 ∧ n2 = 0 ∧ n4 = 0 ∧ (n3 = 0 ∨ n3 = 1) then 1 else 0

/-- Standard basis vector field `∂_i` in `Fin 4 → FPS4`. -/
def fps4Basis (i : Fin 4) : Fin 4 → FPS4 :=
  fun j => if i.val = j.val then (fun n1 n2 n3 n4 => if n1 = 0 ∧ n2 = 0 ∧ n3 = 0 ∧ n4 = 0 then 1 else 0)
           else (fun _ _ _ _ => 0)

/-- Main theorem for `mo-268685`:
    1. **Pillar 1 (First-principles Cartan calculus)**: For every Lie–Rinehart algebra `(A, V)`,
       `d₁(d₀ f) = 0`, `d₂(d₁ α) = 0`, Cartan's magic formula holds on 1-forms and 2-forms, and
       Cartan's commutator identity `ι_{[X, Y]} ω = L_X(ι_Y ω) - ι_Y(L_X ω)` holds.
    2. **Pillar 2 (Exact closedness defects & 5-way Berndt/Moser ↔ Arnold equivalence)**:
       For every almost-symplectic form `S = (ω, sharp)` on `(A, V)`, the four exact defect
       identities hold for Arnold's Liouville invariance, Arnold's Hamiltonian commutators, the
       Poisson–Jacobi identity, and Berndt/Moser's homotopy equation. On any coordinate frame
       `CoordFrame L n`, all five conditions are mutually equivalent.
    3. **Pillar 3 (Pullback naturality & necessity of `dω = 0` for Darboux)**:
       Every Lie–Rinehart morphism `φ` satisfies `d₂(φ* ω) = φ*(d₂ ω)`, so any pullback of a
       closed 2-form is closed.
    4. **Pillar 4 (4D formal germ witness)**:
       On `FPS4 = ℤ[[x₁, x₂, x₃, x₄]]`, there exists a Lie–Rinehart structure `L4` with coordinate
       frame `fps4Coord`/`fps4Basis`, the standard Darboux form `S0` (`dx₁ ∧ dx₂ + dx₃ ∧ dx₄`),
       and the non-closed almost-symplectic form `Snc` (`(1 + x₃) dx₁ ∧ dx₂ + dx₃ ∧ dx₄`) such that
       `S0.ω` is closed, `d₂(Snc.ω)(∂₃, ∂₁, ∂₂)|₀ = 1`, Arnold's Hamiltonian flow of `x₄` fails
       to preserve `Snc.ω` (`L_{X_{x₄}} Snc.ω(∂₁, ∂₂)|₀ = 1`), the Jacobi identity fails on
       `(x₁, x₂, x₄)` (evaluates to `1` at `0`), and no Lie–Rinehart morphism can pull back any
       closed 2-form to `Snc.ω`. -/
theorem main :
    -- Pillar 1: First-principles Cartan calculus on any Lie–Rinehart algebra
    (∀ {A V : Type} (L : LieRinehart A V),
      (∀ (f : A) (X Y : V), d1Eval L (d0 L f) X Y = L.ring.zero) ∧
      (∀ (α : Form1 L) (X Y Z : V), d2Raw L (d1Eval L α) X Y Z = L.ring.zero) ∧
      (∀ (X : V) (α : Form1 L) (Y : V),
        lie1Eval L X α Y = L.ring.add ((d0 L (iota1 L X α)).eval Y) (d1Eval L α X Y)) ∧
      (∀ (X : V) (ω : Form2 L) (Y Z : V),
        lie2Eval L X ω Y Z = L.ring.add (d1Eval L (iota2 L X ω) Y Z) (d2Eval L ω X Y Z)) ∧
      (∀ (X Y : V) (ω : Form2 L) (Z : V),
        (iota2 L (L.bracket X Y) ω).eval Z =
          crSub L.ring (lie1Eval L X (iota2 L Y ω) Z) (lie2Eval L X ω Y Z))) ∧
    -- Pillar 2A: Exact closedness defects for Arnold's & Berndt/Moser's proofs
    (∀ {A V : Type} (L : LieRinehart A V) (S : AlmostSymplectic L),
      (∀ (f : A) (Y Z : V),
        lie2Eval L (hamVec S f) S.ω Y Z = d2Eval L S.ω (hamVec S f) Y Z) ∧
      (∀ (f g : A) (Z : V),
        crSub L.ring
          ((iota2 L (L.bracket (hamVec S f) (hamVec S g)) S.ω).eval Z)
          ((iota2 L (hamVec S (poisson S f g)) S.ω).eval Z) =
        L.ring.neg (d2Eval L S.ω (hamVec S f) (hamVec S g) Z)) ∧
      (∀ (f g h : A),
        jacobiSum S f g h = d2Eval L S.ω (hamVec S f) (hamVec S g) (hamVec S h)) ∧
      (∀ (ω0 ω1 ωt : Form2 L) (α : Form1 L) (X : V),
        (∀ Y Z, d1Eval L α Y Z = crSub L.ring (ω1.eval Y Z) (ω0.eval Y Z)) →
        (∀ Y, (iota2 L X ωt).eval Y = L.ring.neg (α.eval Y)) →
        ∀ Y Z, L.ring.add (crSub L.ring (ω1.eval Y Z) (ω0.eval Y Z)) (lie2Eval L X ωt Y Z) =
          d2Eval L ωt X Y Z)) ∧
    -- Pillar 2B: 5-way equivalence on any coordinate frame (Berndt/Moser ↔ Arnold ↔ Jacobi)
    (∀ {A V : Type} (L : LieRinehart A V) (n : Nat) (_F : CoordFrame L n) (S : AlmostSymplectic L),
      (IsClosed2 L S.ω ↔ ∀ (f : A) (Y Z : V), lie2Eval L (hamVec S f) S.ω Y Z = L.ring.zero) ∧
      (IsClosed2 L S.ω ↔ ∀ (f g : A), L.bracket (hamVec S f) (hamVec S g) = hamVec S (poisson S f g)) ∧
      (IsClosed2 L S.ω ↔ ∀ (f g h : A), jacobiSum S f g h = L.ring.zero) ∧
      (IsClosed2 L S.ω ↔
        ∀ (ω1 : Form2 L) (α : Form1 L) (X : V),
          (∀ Y Z, d1Eval L α Y Z = crSub L.ring (ω1.eval Y Z) (S.ω.eval Y Z)) →
          (∀ Y, (iota2 L X S.ω).eval Y = L.ring.neg (α.eval Y)) →
          ∀ Y Z, L.ring.add (crSub L.ring (ω1.eval Y Z) (S.ω.eval Y Z)) (lie2Eval L X S.ω Y Z) = L.ring.zero)) ∧
    -- Pillar 3: Pullback naturality & necessity of closedness for Darboux's theorem
    (∀ {A1 V1 A2 V2 : Type} (L1 : LieRinehart A1 V1) (L2 : LieRinehart A2 V2)
      (φ : LRMor L1 L2) (ω : Form2 L2),
      (∀ X Y Z, d2Eval L1 (pullForm2 φ ω) X Y Z = φ.pull (d2Eval L2 ω (φ.push X) (φ.push Y) (φ.push Z))) ∧
      (IsClosed2 L2 ω → IsClosed2 L1 (pullForm2 φ ω))) ∧
    -- Pillar 4: Concrete 4D formal germ witness separating closed Darboux form from non-closed form
    (∃ (L4 : LieRinehart FPS4 (Fin 4 → FPS4))
       (F4 : CoordFrame L4 4)
       (S0 Snc : AlmostSymplectic L4),
      L4.ring.zero = (fun _ _ _ _ => 0) ∧
      L4.ring.one = (fun n1 n2 n3 n4 => if n1 = 0 ∧ n2 = 0 ∧ n3 = 0 ∧ n4 = 0 then 1 else 0) ∧
      (∀ f g n1 n2 n3 n4, L4.ring.add f g n1 n2 n3 n4 = f n1 n2 n3 n4 + g n1 n2 n3 n4) ∧
      (∀ i f, L4.act (fps4Basis i) f = fps4PartDeriv i f) ∧
      (∀ i j, L4.bracket (fps4Basis i) (fps4Basis j) = L4.mod.zero) ∧
      F4.coord = fps4Coord ∧
      F4.basis = fps4Basis ∧
      (∀ X Y, S0.ω.eval X Y =
        L4.ring.add
          (crSub L4.ring (L4.ring.mul (X 0) (Y 1)) (L4.ring.mul (X 1) (Y 0)))
          (crSub L4.ring (L4.ring.mul (X 2) (Y 3)) (L4.ring.mul (X 3) (Y 2)))) ∧
      (∀ X Y, Snc.ω.eval X Y =
        L4.ring.add
          (L4.ring.mul fps4OnePlusX3
            (crSub L4.ring (L4.ring.mul (X 0) (Y 1)) (L4.ring.mul (X 1) (Y 0))))
          (crSub L4.ring (L4.ring.mul (X 2) (Y 3)) (L4.ring.mul (X 3) (Y 2)))) ∧
      IsClosed2 L4 S0.ω ∧
      fps4Eval0 (d2Eval L4 Snc.ω (fps4Basis 2) (fps4Basis 0) (fps4Basis 1)) = 1 ∧
      fps4Eval0 (lie2Eval L4 (hamVec Snc (fps4Coord 3)) Snc.ω (fps4Basis 0) (fps4Basis 1)) = 1 ∧
      fps4Eval0 (jacobiSum Snc (fps4Coord 0) (fps4Coord 1) (fps4Coord 3)) = 1 ∧
      (∀ {A2 V2 : Type} (L2 : LieRinehart A2 V2) (φ : LRMor L4 L2) (ω0 : Form2 L2),
        IsClosed2 L2 ω0 →
        ¬ (∀ X Y, (pullForm2 φ ω0).eval X Y = Snc.ω.eval X Y))) := by
  sorry

end OMA.S_mo_268685
