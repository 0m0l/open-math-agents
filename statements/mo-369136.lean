import Mathlib.Algebra.Ring.Int.Defs

namespace OMA.S_mo_369136

/-- Factorial `k!`. -/
def natFact : ℕ → ℕ
  | 0 => 1
  | k + 1 => (k + 1) * natFact k

/-- Base-`p` digit sum of `k` (for `p >= 2`). -/
def digitSum (p k : ℕ) : ℕ :=
  if 2 ≤ p ∧ 0 < k then
    k % p + digitSum p (k / p)
  else
    0
termination_by k
decreasing_by
  exact Nat.div_lt_self (by omega) (by omega)

/-- Legendre's formula for the `p`-adic valuation of `k!`:
`sum_{j >= 1} floor(k / p^j)`. -/
def legVal (p k : ℕ) : ℕ :=
  if 2 ≤ p ∧ 0 < k then
    k / p + legVal p (k / p)
  else
    0
termination_by k
decreasing_by
  exact Nat.div_lt_self (by omega) (by omega)

/-- Matrix product of integer matrices `(A : Fin m -> Fin k -> Z)` and
`(B : Fin k -> Fin n -> Z)`. -/
def matMul {m k n : ℕ} (A : Fin m → Fin k → ℤ) (B : Fin k → Fin n → ℤ) :
    Fin m → Fin n → ℤ :=
  fun i j =>
    let rec go : ℕ → ℤ
      | 0 => 0
      | t + 1 =>
          if h : t < k then go t + A i ⟨t, h⟩ * B ⟨t, h⟩ j else go t
    go k

/-- Matrix-vector product `(A : Fin m -> Fin k -> Z)` applied to `v : Fin k -> Z`. -/
def matVec {m k : ℕ} (A : Fin m → Fin k → ℤ) (v : Fin k → ℤ) : Fin m → ℤ :=
  fun i => matMul A (fun t (_ : Fin 1) => v t) i ⟨0, by decide⟩

/-- Entrywise divisibility of an integer matrix by `d0` (entries in the
thickening ideal `I = d0 Z / M Z`). -/
def matInIdeal {m n : ℕ} (d0 : ℤ) (A : Fin m → Fin n → ℤ) : Prop :=
  ∀ i j, d0 ∣ A i j

/-- Entrywise congruence of integer matrices modulo `M`. -/
def matModEq {m n : ℕ} (M : ℤ) (A B : Fin m → Fin n → ℤ) : Prop :=
  ∀ i j, M ∣ (A i j - B i j)

/-- Block endomorphism `[[I_d + X, Y], [A, Z]]` on `Z^d (+) Z^c` lifting the
standard rank-`d` Hodge filtration projector `[[I_d, 0], [0, 0]]` modulo `d0`. -/
structure BlockLift (d c : ℕ) where
  X : Fin d → Fin d → ℤ
  Y : Fin d → Fin c → ℤ
  A : Fin c → Fin d → ℤ
  Z : Fin c → Fin c → ℤ

/-- Predicate that a `BlockLift` lies in the kernel of reduction mod `d0`
(i.e. `X, Y, A, Z` all have entries in the ideal `I = d0 Z`). -/
def BlockLift.inIdeal {d c : ℕ} (d0 : ℤ) (E : BlockLift d c) : Prop :=
  matInIdeal d0 E.X ∧ matInIdeal d0 E.Y ∧ matInIdeal d0 E.A ∧ matInIdeal d0 E.Z

/-- Predicate that a `BlockLift` `E = [[I_d + X, Y], [A, Z]]` is idempotent
modulo `M` (`E^2 ≡ E (mod M)`), defining a lifted direct summand of `R^d (+) R^c`. -/
def BlockLift.isIdempotentMod {d c : ℕ} (M : ℤ) (E : BlockLift d c) : Prop :=
  (∀ i j, M ∣ (2 * E.X i j + matMul E.X E.X i j + matMul E.Y E.A i j - E.X i j)) ∧
  (∀ i j, M ∣ (E.Y i j + matMul E.X E.Y i j + matMul E.Y E.Z i j - E.Y i j)) ∧
  (∀ i j, M ∣ (E.A i j + matMul E.A E.X i j + matMul E.Z E.A i j - E.A i j)) ∧
  (∀ i j, M ∣ (matMul E.A E.Y i j + matMul E.Z E.Z i j - E.Z i j))

/-- Grothendieck-Messing deformation theory for `p`-divisible groups along
nilpotent thickenings:
1. Legendre identity `(p - 1) * legVal p k + digitSum p k = k` and exact
   divisibility `p ^ legVal p k ∣ k!` for all `p >= 2` and `k`.
2. PD-nilpotence dichotomy for `Z/p^n <- Z/p^m`:
   - When `p >= 3, n >= 1` or `p = 2, n >= 2`, the canonical divided powers on
     `I = (p^n)` are `p`-adically integral (`legVal p k <= n * k`) and
     PD-nilpotent (`forall m, exists K, forall k >= K, m + legVal p k <= n * k`).
   - When `p = 2, n = 1`, `legVal 2 (2^r) = 2^r - 1` for every `r`, so for every
     `m >= 2` the ideal `(2) subset Z/2^m Z` is never PD-nilpotent.
3. Linear-algebraic classification of Hodge filtration liftings over a
   square-zero thickening `R = Z/M Z -> Z/d0 Z` (`M ∣ d0^2`):
   - A block lift `E = [[I_d + X, Y], [A, Z]]` with entries in `I` is idempotent
     mod `M` iff `X ≡ 0 (mod M)` and `Z ≡ 0 (mod M)`.
   - The image of `[[I_d, Y], [A, 0]]` on any `(u, v)` is congruent mod `M` to
     the graph `(u + Y v, A (u + Y v))`, independent of the splitting `Y`, and
     two graph matrices `A, B` in `I` yield the same lifted filtration mod `M`
     iff `A ≡ B (mod M)`.
   - Rigidity in the etale (`d = 0`) and multiplicative (`c = 0`) cases: any two
     lifting matrices `A, B : Fin c -> Fin d -> Z` are equal. -/
theorem main :
    (∀ p k : ℕ, 2 ≤ p →
      (p - 1) * legVal p k + digitSum p k = k ∧
      p ^ legVal p k ∣ natFact k ∧
      (0 < k → 1 ≤ digitSum p k)) ∧
    (∀ p n : ℕ, ((3 ≤ p ∧ 1 ≤ n) ∨ (p = 2 ∧ 2 ≤ n)) →
      (∀ k : ℕ, legVal p k ≤ n * k) ∧
      (∀ m : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → m + legVal p k ≤ n * k)) ∧
    ((∀ r : ℕ, legVal 2 (2 ^ r) = 2 ^ r - 1) ∧
      ∀ m : ℕ, 2 ≤ m → ¬ ∃ K : ℕ, ∀ k : ℕ, K ≤ k → m + legVal 2 k ≤ 1 * k) ∧
    (∀ (d c : ℕ) (M d0 : ℤ) (E : BlockLift d c),
      M ∣ d0 * d0 → E.inIdeal d0 →
        (E.isIdempotentMod M ↔
          matModEq M E.X (fun _ _ => 0) ∧ matModEq M E.Z (fun _ _ => 0))) ∧
    (∀ (d c : ℕ) (M d0 : ℤ) (A B : Fin c → Fin d → ℤ) (Y : Fin d → Fin c → ℤ),
      M ∣ d0 * d0 → matInIdeal d0 A → matInIdeal d0 Y →
        (∀ (u : Fin d → ℤ) (v : Fin c → ℤ) (i : Fin c),
          M ∣ (matVec A u i - matVec A (fun j => u j + matVec Y v j) i)) ∧
        ((∀ (u : Fin d → ℤ) (i : Fin c), M ∣ (matVec A u i - matVec B u i)) ↔
          matModEq M A B)) ∧
    (∀ (c : ℕ) (A B : Fin c → Fin 0 → ℤ), A = B) ∧
    (∀ (d : ℕ) (A B : Fin 0 → Fin d → ℤ), A = B) := by
  sorry

end OMA.S_mo_369136
