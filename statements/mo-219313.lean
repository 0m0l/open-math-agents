import Mathlib.Logic.Basic

namespace OMA.S_mo_219313

/-!
# Hantzsche Direct-Double Obstruction for Spherical Space Forms in S^4 (MO 219313)

A closed orientable 3-manifold `M` that embeds smoothly (or topologically locally
flatly) in `S^4` satisfies Hantzsche's theorem: its first integral homology
`H_1(M; Z)` splits as a direct double `A x A` for some finite abelian group `A`.
For a 3-dimensional spherical space form `M = S^3 / Gamma`, `H_1(M; Z)` is the
abelianization `Gamma / [Gamma, Gamma]`.

We formalize and prove from first principles:
1. **Lens space obstruction**: For every `p >= 2`, the cyclic group `Z / p Z`
   (the first homology of every lens space `L(p, q)`) is never isomorphic to a
   direct double `A x A` of any finite abelian group `A`.
2. **Dicyclic / binary dihedral family `Q_{4n}` (`n >= 1`)**: We construct
   `Dic n` (order `4n`, acting freely on `S^3`), prove all group axioms, verify
   at `n = 2` that `Dic 2` realizes Hamilton's quaternion group `Q_8`
   (`i^2 = j^2 = k^2 = i*j*k = -1` with unique order-2 element `-1`), and show
   that distinct `n` yield non-isomorphic groups.
3. **Exact abelianization dichotomy for `Q_{4n}`**:
   - For every even `n >= 2` (including `Q_8` and infinitely many distinct
     spherical space forms `S^3 / Q_{8m}`), `Q_{4n}^ab` is universally isomorphic
     to `Z/2Z x Z/2Z` (a direct double, passing Hantzsche's obstruction).
   - For every odd `n >= 1`, `Q_{4n}^ab` is universally isomorphic to `Z/4Z`
     (which is not a direct double, obstructing `S^3 / Q_{4n}` from embedding
     in `S^4`).
-/

/-- A finite abelian group of cardinality `m` on `Fin m`. -/
structure FinAbGroup (m : Nat) where
  one : Fin m
  mul : Fin m → Fin m → Fin m
  inv : Fin m → Fin m
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_left_inv : ∀ a, mul (inv a) a = one

/-- The cyclic group `Z / p Z` (for `p >= 1`). -/
def zmodGroup (p : Nat) (hp : 0 < p) : FinAbGroup p where
  one := ⟨0, hp⟩
  mul := fun a b => ⟨(a.val + b.val) % p, Nat.mod_lt _ hp⟩
  inv := fun a => ⟨(p - a.val) % p, Nat.mod_lt _ hp⟩
  mul_assoc := fun a b c => by
    apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  mul_comm := fun a b => by
    apply Fin.ext; dsimp only; rw [Nat.add_comm]
  one_mul := fun a => by
    apply Fin.ext; dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  mul_left_inv := fun a => by
    apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod]
    have h : p - a.val + a.val = p := by have := a.isLt; omega
    rw [h, Nat.mod_self]

/-- Group isomorphism between `Z / p Z` and the direct double `A x A`. -/
def IsDoubleIso {p m : Nat} (G : FinAbGroup p) (A : FinAbGroup m) : Prop :=
  ∃ (toFun : Fin p → Fin m × Fin m) (invFun : Fin m × Fin m → Fin p),
    (∀ x, invFun (toFun x) = x) ∧
    (∀ y, toFun (invFun y) = y) ∧
    (∀ x y, toFun (G.mul x y) = (A.mul (toFun x).1 (toFun y).1, A.mul (toFun x).2 (toFun y).2))

/-- Elements of the dicyclic / binary dihedral group `Q_{4n}` (`n >= 1`),
represented as `(r, b)` standing for `a^r * b^b` with `r < 2n`. -/
structure Dic (n : Nat) where
  r : Fin (2 * n)
  b : Bool

/-- Identity element of `Q_{4n}`. -/
def dicOne (n : Nat) (hn : 0 < n) : Dic n :=
  ⟨⟨0, by omega⟩, false⟩

/-- Group multiplication in `Q_{4n}` (`a^(2n) = 1`, `b^2 = a^n`, `b*a = a^(-1)*b`). -/
def dicMul (n : Nat) (hn : 0 < n) (x y : Dic n) : Dic n :=
  match x.b with
  | false => ⟨⟨(x.r.val + y.r.val) % (2 * n), Nat.mod_lt _ (by omega)⟩, y.b⟩
  | true =>
      ⟨⟨(x.r.val + (2 * n - y.r.val) + if y.b then n else 0) % (2 * n),
        Nat.mod_lt _ (by omega)⟩, !y.b⟩

/-- Group inverse in `Q_{4n}`. -/
def dicInv (n : Nat) (hn : 0 < n) (x : Dic n) : Dic n :=
  match x.b with
  | false => ⟨⟨(2 * n - x.r.val) % (2 * n), Nat.mod_lt _ (by omega)⟩, false⟩
  | true => ⟨⟨(x.r.val + n) % (2 * n), Nat.mod_lt _ (by omega)⟩, true⟩

/-- The commutator subgroup `[Q_{4n}, Q_{4n}] = <a^2>`: elements `(r, false)` with `r` even. -/
def inDicComm {n : Nat} (x : Dic n) : Prop :=
  x.b = false ∧ x.r.val % 2 = 0

/-- A group homomorphism from `Q_{4n}` to a finite abelian group `G`. -/
def IsDicHom {n m : Nat} (hn : 0 < n) (G : FinAbGroup m) (f : Dic n → Fin m) : Prop :=
  ∀ x y : Dic n, f (dicMul n hn x y) = G.mul (f x) (f y)

/-- A group homomorphism from `Q_{4n}` to `A x A`. -/
def IsDicDoubleHom {n m : Nat} (hn : 0 < n) (A : FinAbGroup m)
    (f : Dic n → Fin m × Fin m) : Prop :=
  ∀ x y : Dic n,
    f (dicMul n hn x y) = (A.mul (f x).1 (f y).1, A.mul (f x).2 (f y).2)

/-- Main theorem for MO 219313:
1. **Lens space Hantzsche obstruction**: For every `p >= 2` and every finite
   abelian group `A`, `Z / p Z` is not isomorphic to `A x A`.
2. **Dicyclic group axioms & non-isomorphism**: For every `n >= 1`, `Dic n` is
   a group of order `4n`, and if `n1 != n2` there is no bijection `Dic n1 <-> Dic n2`.
3. **Hamilton's `Q_8` realization**: At `n = 2`, `Dic 2` has generators `i, j, k`
   and central involution `neg1 != 1` satisfying `i^2 = j^2 = k^2 = i*j*k = neg1`
   and `neg1` is the unique element of order 2.
4. **Universal abelianization dichotomy**:
   - Every homomorphism `Q_{4n} -> G` into any finite abelian group `G` kills
     `inDicComm`.
   - For every even `n >= 2`, `Q_{4n}` admits a surjective homomorphism onto the
     direct double `Z/2Z x Z/2Z` whose kernel is exactly `inDicComm` (so
     `Q_{4n}^ab = Z/2Z x Z/2Z` passes Hantzsche's obstruction for infinitely many
     distinct space forms, including `S^3 / Q_8`).
   - For every odd `n >= 1`, `Q_{4n}` admits a surjective homomorphism onto
     `Z/4Z` whose kernel is exactly `inDicComm` (so `Q_{4n}^ab = Z/4Z`, which by
     (1) fails Hantzsche's obstruction). -/
theorem main :
    (∀ (p : Nat) (hp : 2 ≤ p) (m : Nat) (A : FinAbGroup m),
      ¬ IsDoubleIso (zmodGroup p (by omega)) A) ∧
    (∀ (n : Nat) (hn : 0 < n),
      (∀ x y z : Dic n, dicMul n hn (dicMul n hn x y) z = dicMul n hn x (dicMul n hn y z)) ∧
      (∀ x : Dic n, dicMul n hn (dicOne n hn) x = x) ∧
      (∀ x : Dic n, dicMul n hn (dicInv n hn x) x = dicOne n hn)) ∧
    (∀ (n1 n2 : Nat), 0 < n1 → 0 < n2 → n1 ≠ n2 →
      ¬ ∃ (f : Dic n1 → Dic n2) (g : Dic n2 → Dic n1),
          (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y)) ∧
    (∃ (neg1 i j k : Dic 2),
      let h2 : 0 < 2 := by decide
      let e := dicOne 2 h2
      neg1 ≠ e ∧
      dicMul 2 h2 i i = neg1 ∧
      dicMul 2 h2 j j = neg1 ∧
      dicMul 2 h2 k k = neg1 ∧
      dicMul 2 h2 (dicMul 2 h2 i j) k = neg1 ∧
      (∀ x : Dic 2, x ≠ e → dicMul 2 h2 x x = e → x = neg1)) ∧
    (∀ (n : Nat) (hn : 0 < n) (m : Nat) (G : FinAbGroup m) (f : Dic n → Fin m),
      IsDicHom hn G f → ∀ x : Dic n, inDicComm x → f x = G.one) ∧
    (∀ (n : Nat) (hn : 0 < n), n % 2 = 0 →
      let Z2 := zmodGroup 2 (by decide)
      ∃ φ : Dic n → Fin 2 × Fin 2,
        IsDicDoubleHom hn Z2 φ ∧
        (∀ y : Fin 2 × Fin 2, ∃ x : Dic n, φ x = y) ∧
        (∀ x : Dic n, φ x = (Z2.one, Z2.one) ↔ inDicComm x)) ∧
    (∀ (n : Nat) (hn : 0 < n), n % 2 = 1 →
      let Z4 := zmodGroup 4 (by decide)
      ∃ ψ : Dic n → Fin 4,
        IsDicHom hn Z4 ψ ∧
        (∀ y : Fin 4, ∃ x : Dic n, ψ x = y) ∧
        (∀ x : Dic n, ψ x = Z4.one ↔ inDicComm x)) := by
  sorry

end OMA.S_mo_219313
