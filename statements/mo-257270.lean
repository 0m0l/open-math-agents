import Mathlib.Logic.Basic

namespace OMA.S_mo_257270

/-!
# Modules over Differential Operators $D = K[\partial_1, \dots, \partial_n]$ (`mo-257270`)

First-principles formalization of the ring of linear differential operators
$D_n = K[\partial_1, \dots, \partial_n]$ with commutation relations
$[\partial_i, f] = \partial_i(f)$ and $[\partial_i, \partial_j] = 0$ over a
characteristic-zero differential field $(K, \partial_1, \dots, \partial_n, T_1, \dots, T_n)$
modeling $K = \mathrm{Frac}(k[[T_1, \dots, T_n]])$ with $\partial_i(T_j) = \delta_{ij}$.

We formalize the exact algebra $D_n = K[\partial_1, \dots, \partial_n]$ via its defining
commutation relations and PBW basis $\{\partial^\alpha\}_{\alpha \in \mathbb{N}^n}$ over $K$,
prove its constructive existence for all $n \in \mathbb{N}$, and establish the structural
dichotomy between $n = 1$ and $n \ge 2$ for finitely generated $D_n$-modules:

1. **Existence & Simplicity**:
   For every `n : Nat` and `K : DiffField n`, a differential operator algebra
   `D : DiffOpAlgebra K` exists (constructed via iterated Ore extensions), and every
   such `D` is a simple ring (every nonzero two-sided ideal contains `1`).
2. **Exact Equivalence with Integrable Connections**:
   For any `K`-vector space `V` equipped with `n` commuting connections
   `∇_i : V → V` (`∇_i(f v) = ∂_i(f) v + f ∇_i(v)`, `∇_i ∘ ∇_j = ∇_j ∘ ∇_i`),
   there is a unique compatible left `D`-module action on `V`.
3. **The `n = 1` Classification Regime (`D_1 = K[∂_0]`)**:
   `D_1` admits left Euclidean division, every finitely generated left ideal of `D_1` is
   principal, and every nonzero cyclic torsion module `D_1 / D_1 L` (with `deg L = d`)
   is `K`-spanned by `1, ∂_0, ..., ∂_0^{d-1}` (hence finite-dimensional over `K`).
4. **Structural Breakdown for `n ≥ 2`**:
   The 2-generated left ideal `D_n ∂_0 + D_n ∂_1` is proper and not principal
   (`D_n` fails to be a left PID), and the nonzero cyclic torsion module `D_n / D_n ∂_0`
   contains the infinite `K`-linearly independent family `{∂_1^m}_{m ∈ ℕ}`
   (hence finitely generated torsion `D_n`-modules do not reduce to finite-`K`-dimensional
   integrable connections).
-/

/-- First-principles associative unital ring (not necessarily commutative). -/
structure Ring where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

/-- Subtraction in a ring. -/
def Ring.sub (R : Ring) (a b : R.Carrier) : R.Carrier :=
  R.add a (R.neg b)

/-- Natural-number multiple of `1` in a ring. -/
def Ring.ofNat (R : Ring) : Nat → R.Carrier
  | 0 => R.zero
  | n + 1 => R.add (R.ofNat n) R.one

/-- Natural-number power in a ring. -/
def Ring.pow (R : Ring) (a : R.Carrier) : Nat → R.Carrier
  | 0 => R.one
  | n + 1 => R.mul a (R.pow a n)

/-- Finite sum indexed by `Fin k` in a ring. -/
def finSum (R : Ring) : {k : Nat} → (Fin k → R.Carrier) → R.Carrier
  | 0, _ => R.zero
  | _ + 1, f => R.add (finSum R (fun i => f i.castSucc)) (f (Fin.last _))

/-- Finite product indexed by `Fin k` in a ring. -/
def finProd (R : Ring) : {k : Nat} → (Fin k → R.Carrier) → R.Carrier
  | 0, _ => R.one
  | _ + 1, f => R.mul (finProd R (fun i => f i.castSucc)) (f (Fin.last _))

/-- A derivation on a ring: additive and satisfying the Leibniz rule. -/
structure RingDeriv (R : Ring) where
  toFun : R.Carrier → R.Carrier
  map_add : ∀ a b, toFun (R.add a b) = R.add (toFun a) (toFun b)
  map_mul : ∀ a b, toFun (R.mul a b) = R.add (R.mul (toFun a) b) (R.mul a (toFun b))

/-- A field of characteristic zero. -/
structure Field0 where
  toRing : Ring
  mul_comm : ∀ a b, toRing.mul a b = toRing.mul b a
  inv : toRing.Carrier → toRing.Carrier
  zero_ne_one : toRing.zero ≠ toRing.one
  mul_inv_cancel : ∀ a, a ≠ toRing.zero → toRing.mul a (inv a) = toRing.one
  char_zero : ∀ m : Nat, m ≠ 0 → toRing.ofNat m ≠ toRing.zero

/-- A differential field of characteristic 0 with `n` commuting derivations `∂_0, ..., ∂_{n-1}`
and dual coordinate elements `T_0, ..., T_{n-1}` satisfying `∂_i(T_j) = δ_{ij}`. -/
structure DiffField (n : Nat) where
  field : Field0
  deriv : Fin n → RingDeriv field.toRing
  deriv_comm : ∀ (i j : Fin n) (a : field.toRing.Carrier),
    (deriv i).toFun ((deriv j).toFun a) = (deriv j).toFun ((deriv i).toFun a)
  coord : Fin n → field.toRing.Carrier
  deriv_coord : ∀ (i j : Fin n),
    (deriv i).toFun (coord j) = if i = j then field.toRing.one else field.toRing.zero

/-- The differential monomial `∂^α = ∂_0^{α 0} * ... * ∂_{n-1}^{α (n-1)}` in a ring `R`. -/
def diffMonomial (R : Ring) {n : Nat} (gen : Fin n → R.Carrier) (α : Fin n → Nat) : R.Carrier :=
  finProd R (fun i => R.pow (gen i) (α i))

/-- The algebra of linear differential operators `D_n = K[∂_0, ..., ∂_{n-1}]` over a
differential field `K`: an associative unital ring containing `K` and commuting generators
`∂_0, ..., ∂_{n-1}` satisfying `[∂_i, f] = ∂_i(f)` with the PBW normal-form basis
`{∂^α}_{α : Fin n → Nat}` over `K`. -/
structure DiffOpAlgebra {n : Nat} (K : DiffField n) where
  alg : Ring
  embed : K.field.toRing.Carrier → alg.Carrier
  embed_zero : embed K.field.toRing.zero = alg.zero
  embed_one : embed K.field.toRing.one = alg.one
  embed_add : ∀ a b, embed (K.field.toRing.add a b) = alg.add (embed a) (embed b)
  embed_mul : ∀ a b, embed (K.field.toRing.mul a b) = alg.mul (embed a) (embed b)
  gen : Fin n → alg.Carrier
  comm_deriv_field : ∀ (i : Fin n) (f : K.field.toRing.Carrier),
    alg.sub (alg.mul (gen i) (embed f)) (alg.mul (embed f) (gen i)) =
      embed ((K.deriv i).toFun f)
  comm_deriv_deriv : ∀ (i j : Fin n),
    alg.mul (gen i) (gen j) = alg.mul (gen j) (gen i)
  coeff : alg.Carrier → (Fin n → Nat) → K.field.toRing.Carrier
  coeff_add : ∀ P Q α, coeff (alg.add P Q) α = K.field.toRing.add (coeff P α) (coeff Q α)
  coeff_smul : ∀ f P α, coeff (alg.mul (embed f) P) α = K.field.toRing.mul f (coeff P α)
  coeff_monomial_self : ∀ α, coeff (diffMonomial alg gen α) α = K.field.toRing.one
  coeff_monomial_ne : ∀ α β, α ≠ β → coeff (diffMonomial alg gen α) β = K.field.toRing.zero
  coeff_fin_supp : ∀ P, ∃ N : Nat, ∀ α : Fin n → Nat,
    (∃ i : Fin n, N ≤ α i) → coeff P α = K.field.toRing.zero
  coeff_eq_zero : ∀ P, (∀ α, coeff P α = K.field.toRing.zero) → P = alg.zero

/-- A two-sided ideal of a ring `R`. -/
structure TwoSidedIdeal (R : Ring) where
  mem : R.Carrier → Prop
  zero_mem : mem R.zero
  add_mem : ∀ {a b}, mem a → mem b → mem (R.add a b)
  neg_mem : ∀ {a}, mem a → mem (R.neg a)
  mul_left_mem : ∀ (r : R.Carrier) {a}, mem a → mem (R.mul r a)
  mul_right_mem : ∀ {a} (r : R.Carrier), mem a → mem (R.mul a r)

/-- A left ideal of a ring `R`. -/
structure LeftIdeal (R : Ring) where
  mem : R.Carrier → Prop
  zero_mem : mem R.zero
  add_mem : ∀ {a b}, mem a → mem b → mem (R.add a b)
  neg_mem : ∀ {a}, mem a → mem (R.neg a)
  mul_left_mem : ∀ (r : R.Carrier) {a}, mem a → mem (R.mul r a)

/-- A left ideal `I` is principal if `I = R * L` for some `L ∈ R`. -/
def LeftIdeal.IsPrincipal {R : Ring} (I : LeftIdeal R) : Prop :=
  ∃ L : R.Carrier, ∀ P, I.mem P ↔ ∃ A, P = R.mul A L

/-- A left ideal `I` is finitely generated if `I = R g_0 + ... + R g_{k-1}`. -/
def LeftIdeal.IsFG {R : Ring} (I : LeftIdeal R) : Prop :=
  ∃ (k : Nat) (gens : Fin k → R.Carrier),
    ∀ P, I.mem P ↔ ∃ coeffs : Fin k → R.Carrier,
      P = finSum R (fun i => R.mul (coeffs i) (gens i))

/-- Membership predicate for the 2-generated left ideal `D ∂_0 + D ∂_1` when `n ≥ 2`. -/
def inTwoGenDerivIdeal {n : Nat} (hn : 2 ≤ n) {K : DiffField n} (D : DiffOpAlgebra K)
    (P : D.alg.Carrier) : Prop :=
  ∃ A B : D.alg.Carrier,
    P = D.alg.add (D.alg.mul A (D.gen ⟨0, by omega⟩)) (D.alg.mul B (D.gen ⟨1, by omega⟩))

/-- A vector space over a characteristic-0 field `F`. -/
structure KVecSpace (F : Field0) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : F.toRing.Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  add_comm : ∀ x y, add x y = add y x
  one_smul : ∀ x, smul F.toRing.one x = x
  mul_smul : ∀ a b x, smul (F.toRing.mul a b) x = smul a (smul b x)
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (F.toRing.add a b) x = add (smul a x) (smul b x)

/-- An integrable connection on a `K`-vector space: `n` commuting additive operators
`∇_i : V → V` satisfying the Leibniz rule `∇_i(f v) = ∂_i(f) v + f ∇_i(v)` and
zero curvature `∇_i ∘ ∇_j = ∇_j ∘ ∇_i`. -/
structure IntegrableConn {n : Nat} (K : DiffField n) where
  vs : KVecSpace K.field
  nabla : Fin n → vs.Carrier → vs.Carrier
  nabla_add : ∀ i x y, nabla i (vs.add x y) = vs.add (nabla i x) (nabla i y)
  nabla_smul : ∀ i f x,
    nabla i (vs.smul f x) = vs.add (vs.smul ((K.deriv i).toFun f) x) (vs.smul f (nabla i x))
  nabla_comm : ∀ i j x, nabla i (nabla j x) = nabla j (nabla i x)

/-- Predicate that a scalar action `act : D_n → V → V` makes `C.vs` a left `D_n`-module
compatible with the `K`-vector space action and the connection operators `∇_i`. -/
def IsCompatibleDMod {n : Nat} {K : DiffField n} (D : DiffOpAlgebra K) (C : IntegrableConn K)
    (act : D.alg.Carrier → C.vs.Carrier → C.vs.Carrier) : Prop :=
  (∀ x, act D.alg.one x = x) ∧
  (∀ P Q x, act (D.alg.mul P Q) x = act P (act Q x)) ∧
  (∀ P x y, act P (C.vs.add x y) = C.vs.add (act P x) (act P y)) ∧
  (∀ P Q x, act (D.alg.add P Q) x = C.vs.add (act P x) (act Q x)) ∧
  (∀ f x, act (D.embed f) x = C.vs.smul f x) ∧
  (∀ i x, act (D.gen i) x = C.nabla i x)

/-- Main theorem for `mo-257270`: constructive existence and simplicity of
`D_n = K[∂_1, ..., ∂_n]`, exact equivalence with integrable connections, and the sharp
structural dichotomy between `n = 1` and `n ≥ 2` for finitely generated `D_n`-modules. -/
theorem main :
    -- Part 1: Constructive existence and simplicity of `D_n = K[∂_0, ..., ∂_{n-1}]`
    (∀ (n : Nat) (K : DiffField n),
      Nonempty (DiffOpAlgebra K) ∧
      ∀ (D : DiffOpAlgebra K) (I : TwoSidedIdeal D.alg),
        (∃ P, I.mem P ∧ P ≠ D.alg.zero) → I.mem D.alg.one) ∧
    -- Part 2: Exact equivalence between integrable connections and compatible left `D_n`-modules
    (∀ (n : Nat) (K : DiffField n) (D : DiffOpAlgebra K) (C : IntegrableConn K),
      ∃ act, IsCompatibleDMod D C act ∧
        ∀ act', IsCompatibleDMod D C act' → ∀ P x, act' P x = act P x) ∧
    -- Part 3: For `n = 1`, `D_1` is left Euclidean, every f.g. left ideal is principal,
    -- and every nonzero cyclic torsion module `D_1 / D_1 L` is finite-dimensional over `K`
    (∀ (K : DiffField 1) (D : DiffOpAlgebra K),
      (∀ P Q : D.alg.Carrier, Q ≠ D.alg.zero →
        ∃ A R : D.alg.Carrier,
          P = D.alg.add (D.alg.mul A Q) R ∧
          (R = D.alg.zero ∨
            ∃ d : Nat, D.coeff Q (fun _ => d) ≠ K.field.toRing.zero ∧
              ∀ m : Nat, d ≤ m → D.coeff R (fun _ => m) = K.field.toRing.zero)) ∧
      (∀ I : LeftIdeal D.alg, I.IsFG → I.IsPrincipal) ∧
      (∀ (L : D.alg.Carrier) (d : Nat),
        D.coeff L (fun _ => d) ≠ K.field.toRing.zero →
        (∀ m : Nat, d < m → D.coeff L (fun _ => m) = K.field.toRing.zero) →
        ∀ P : D.alg.Carrier,
          ∃ (A : D.alg.Carrier) (c : Fin d → K.field.toRing.Carrier),
            P = D.alg.add (D.alg.mul A L)
              (finSum D.alg (fun j =>
                D.alg.mul (D.embed (c j))
                  (D.alg.pow (D.gen ⟨0, by omega⟩) j.val))))) ∧
    -- Part 4: For `n ≥ 2`, `D_n ∂_0 + D_n ∂_1` is proper and non-principal, and the nonzero
    -- cyclic torsion module `D_n / D_n ∂_0` is infinite-dimensional over `K`
    (∀ (n : Nat) (hn : 2 ≤ n) (K : DiffField n) (D : DiffOpAlgebra K),
      let d0 := D.gen ⟨0, by omega⟩
      let d1 := D.gen ⟨1, by omega⟩
      (¬ inTwoGenDerivIdeal hn D D.alg.one) ∧
      (¬ ∃ L : D.alg.Carrier, ∀ P, inTwoGenDerivIdeal hn D P ↔ ∃ A, P = D.alg.mul A L) ∧
      (¬ ∃ Q : D.alg.Carrier, D.alg.one = D.alg.mul Q d0) ∧
      (∀ (N : Nat) (c : Fin N → K.field.toRing.Carrier),
        (∃ Q : D.alg.Carrier,
          finSum D.alg (fun m =>
            D.alg.mul (D.embed (c m)) (D.alg.pow d1 m.val)) =
            D.alg.mul Q d0) →
        ∀ m : Fin N, c m = K.field.toRing.zero)) := by
  sorry

end OMA.S_mo_257270
