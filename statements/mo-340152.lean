import Mathlib.Init

/-!
# Failure of Local Fontaine–Mazur (mo-340152)

Question (MathOverflow 340152):
Let `K` be a finite extension of `ℚ_p`. It is well known that the local version
of the Fontaine–Mazur conjecture is false: a de Rham representation
`ρ : Gal(K̄ / K) → GL_d(ℚ_p)` need not come from the étale cohomology of an
algebraic variety over `K`. Give a concrete example of such a representation.

Concrete resolution (already in dimension `d = 1` over `K = ℚ_p`, and more
generally any finite extension `K / ℚ_p` with residue field `𝔽_q`, `q = p^f`):
Every `p`-adic unit `α ∈ ℤ_p^×` determines a continuous unramified character
`χ_α : Gal(K̄ / K) ↠ Gal(K^{ur} / K) ≅ ℤ̂ → ℤ_p^× ⊂ GL_1(ℚ_p)` sending
`Frob_q ↦ α`. Every unramified `p`-adic representation is crystalline (its
1-dimensional filtered `φ`-module has Newton slope `t_N = v_p(α) = 0` matching
its Hodge slope `t_H = 0`, hence is weakly admissible) and therefore de Rham.

However, by Deligne's Weil conjectures (and de Jong's alterations / weight–
monodromy), any Frobenius eigenvalue arising from the étale cohomology of an
algebraic variety over `K` must be a Weil `q`-number (in particular, algebraic
over `ℚ`, and if rational then satisfying `α^2 = q^w = p^{f w}` for some
`w ∈ ℤ`).

We formalize from first principles (pure `Mathlib.Init`, zero opaque types):
1. **Concrete `p`-adic integers `ℤ_p = lim← ℤ / p^n ℤ`** (`PadicInt p`) with
   exact ring operations, unit group `ℤ_p^×`, and `ℤ[X]`-evaluation.
2. **Continuous Unramified Galois Characters & Weak Admissibility**: For every
   prime `p` and unit `α ∈ ℤ_p^×`, `α` has a multiplicative inverse in `ℤ_p^×`,
   satisfies the slope-zero weak admissibility condition `t_N(α) = 0 = t_H`, and
   `k ↦ α^k` is a monoid homomorphism that is continuous for the profinite
   topology on `ℤ̂` (periodic modulo `φ(p^n)` at precision `p^n`).
3. **Explicit Rational Counterexample**: For any distinct primes `p ≠ ℓ`
   (e.g. `p = 2, ℓ = 3`), `χ_ℓ` is a continuous, unramified, weakly admissible
   (crystalline, hence de Rham) character, yet `ℓ` is not a rational Weil
   `p^f`-number (`ℓ^2 ≠ p^m` and `ℓ^2 · p^m ≠ 1` for all `m : ℕ`).
4. **Explicit Transcendental Counterexample (`p`-adic Liouville Unit)**: For
   every prime `p`, the explicit `p`-adic Liouville series
   `α_p = 1 + ∑_{k=1}^∞ p^{k!} ∈ ℤ_p^×` defines a continuous, unramified,
   weakly admissible (crystalline, hence de Rham) character `χ_{α_p}`, and
   `α_p` is provably **transcendental over `ℚ`** (`P(α_p) ≠ 0` in `ℤ_p` for
   every non-zero polynomial `P ∈ ℤ[X]`), so `χ_{α_p}` cannot arise from the
   étale cohomology of any algebraic variety over `K`.
-/

namespace OMA.S_mo_340152

/-- Primality of a natural number from first principles. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Euler's totient `φ(p^n)` for a prime power `p^n` (with `φ(1) = 1`). -/
def totientPow (p n : Nat) : Nat :=
  if n = 0 then 1 else (p - 1) * p ^ (n - 1)

/-- Concrete `p`-adic integer as a coherent element of `lim← ℤ / p^n ℤ`. -/
structure PadicInt (p : Nat) where
  digit : Nat → Nat
  lt_pow : ∀ n : Nat, digit n < p ^ n
  compat : ∀ n : Nat, digit (n + 1) % p ^ n = digit n

/-- The additive identity `0 ∈ ℤ_p`. -/
def zZero (p : Nat) (hp : 2 ≤ p) : PadicInt p where
  digit := fun _ => 0
  lt_pow := fun n => Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp) (n := n)
  compat := fun _ => Nat.zero_mod _

/-- Embed a natural number into `ℤ_p`. -/
def zOfNat (p : Nat) (hp : 2 ≤ p) (m : Nat) : PadicInt p where
  digit := fun n => m % p ^ n
  lt_pow := fun n => Nat.mod_lt m (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp))
  compat := fun n => by
    rw [Nat.pow_succ]
    exact Nat.mod_mul_right_mod m (p ^ n) p

/-- The multiplicative identity `1 ∈ ℤ_p`. -/
def zOne (p : Nat) (hp : 2 ≤ p) : PadicInt p :=
  zOfNat p hp 1

/-- Embed an integer into `ℤ_p` via its canonical nonnegative residue mod `p^n`. -/
def zOfInt (p : Nat) (hp : 2 ≤ p) (z : Int) : PadicInt p where
  digit := fun n => (z % ((p ^ n : Nat) : Int)).toNat
  lt_pow := fun n => by
    have hposN : 0 < p ^ n := Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp)
    have hpos : (0 : Int) < ((p ^ n : Nat) : Int) := by omega
    have hlt : z % ((p ^ n : Nat) : Int) < ((p ^ n : Nat) : Int) := Int.emod_lt_of_pos z hpos
    have hnn : 0 ≤ z % ((p ^ n : Nat) : Int) := Int.emod_nonneg z (Int.ne_of_gt hpos)
    omega
  compat := fun n => by
    have hposN : 0 < p ^ n := Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp)
    have hposN1 : 0 < p ^ (n + 1) := Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp)
    have hpos : (0 : Int) < ((p ^ n : Nat) : Int) := by omega
    have hpos1 : (0 : Int) < ((p ^ (n + 1) : Nat) : Int) := by omega
    have hnn : 0 ≤ z % ((p ^ n : Nat) : Int) := Int.emod_nonneg z (Int.ne_of_gt hpos)
    have hnn1 : 0 ≤ z % ((p ^ (n + 1) : Nat) : Int) := Int.emod_nonneg z (Int.ne_of_gt hpos1)
    have hdiv : ((p ^ n : Nat) : Int) ∣ ((p ^ (n + 1) : Nat) : Int) := by
      refine ⟨(p : Int), ?_⟩
      rw [Nat.pow_succ, Int.natCast_mul]
    have hmod : (z % ((p ^ (n + 1) : Nat) : Int)) % ((p ^ n : Nat) : Int) =
        z % ((p ^ n : Nat) : Int) :=
      Int.emod_emod_of_dvd z hdiv
    have hcast : ((((z % ((p ^ (n + 1) : Nat) : Int)).toNat % p ^ n : Nat) : Int)) =
        (z % ((p ^ (n + 1) : Nat) : Int)) % ((p ^ n : Nat) : Int) := by
      rw [Int.natCast_emod, Int.toNat_of_nonneg hnn1]
    omega

/-- Addition in `ℤ_p`. -/
def zAdd {p : Nat} (hp : 2 ≤ p) (x y : PadicInt p) : PadicInt p where
  digit := fun n => (x.digit n + y.digit n) % p ^ n
  lt_pow := fun n => Nat.mod_lt _ (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp))
  compat := fun n => by
    rw [Nat.pow_succ, Nat.mod_mul_right_mod, Nat.add_mod, x.compat n, y.compat n]

/-- Multiplication in `ℤ_p`. -/
def zMul {p : Nat} (hp : 2 ≤ p) (x y : PadicInt p) : PadicInt p where
  digit := fun n => (x.digit n * y.digit n) % p ^ n
  lt_pow := fun n => Nat.mod_lt _ (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp))
  compat := fun n => by
    rw [Nat.pow_succ, Nat.mod_mul_right_mod, Nat.mul_mod, x.compat n, y.compat n]

/-- Natural-number powers in `ℤ_p`, defining the unramified character `k ↦ α^k`. -/
def zPow {p : Nat} (hp : 2 ≤ p) (x : PadicInt p) : Nat → PadicInt p
  | 0 => zOne p hp
  | k + 1 => zMul hp (zPow hp x k) x

/-- `x ∈ ℤ_p` is a `p`-adic unit (`v_p(x) = 0`) iff its mod-`p` residue is coprime to `p`. -/
def IsPadicUnit (p : Nat) (x : PadicInt p) : Prop :=
  Nat.gcd (x.digit 1) p = 1

/-- Continuity of the unramified character `χ_α(k) = α^k` for the profinite
topology on `ℤ̂` and the `p`-adic topology on `ℤ_p^×`: for every precision `n ≥ 1`,
`χ_α(a) ≡ χ_α(b) (mod p^n)` whenever `a ≡ b (mod φ(p^n))`. -/
def IsContinuousUnramChar {p : Nat} (hp : 2 ≤ p) (x : PadicInt p) : Prop :=
  (∀ a b : Nat, zPow hp x (a + b) = zMul hp (zPow hp x a) (zPow hp x b)) ∧
  (∃ y : PadicInt p, zMul hp x y = zOne p hp ∧ zMul hp y x = zOne p hp) ∧
  (∀ n : Nat, 1 ≤ n → ∀ a b : Nat, a % totientPow p n = b % totientPow p n →
    (zPow hp x a).digit n = (zPow hp x b).digit n)

/-- A 1-dimensional filtered `φ`-module over `ℚ_p` with Frobenius eigenvalue `α ∈ ℤ_p`
and Hodge jump at `h = 0` is weakly admissible (`t_N = t_H = 0`) precisely when `α ∈ ℤ_p^×`. -/
def IsWeaklyAdmissibleUnit (p : Nat) (x : PadicInt p) : Prop :=
  IsPadicUnit p x

/-- A rational integer `a` is a rational Weil `p`-power number if `a^2 = p^m` or
`a^2 · p^m = 1` for some `m : ℕ` (corresponding to `a^2 = p^{f w}` for `w ∈ ℤ`). -/
def IsRationalWeilNumber (p a : Nat) : Prop :=
  ∃ m : Nat, a * a = p ^ m ∨ a * a * p ^ m = 1

/-- Evaluate a polynomial `P(X) = ∑ c_j X^j ∈ ℤ[X]` (little-endian list `cs`) at `x ∈ ℤ_p`. -/
def evalPolyPadic {p : Nat} (hp : 2 ≤ p) : List Int → PadicInt p → PadicInt p
  | [], _ => zZero p hp
  | c :: rest, x => zAdd hp (zOfInt p hp c) (zMul hp x (evalPolyPadic hp rest x))

/-- A polynomial `P ∈ ℤ[X]` is non-zero if it has at least one non-zero coefficient. -/
def IsNonZeroPoly (cs : List Int) : Prop :=
  ∃ c : Int, c ∈ cs ∧ c ≠ 0

/-- `x ∈ ℤ_p` is algebraic over `ℚ` iff it is a root of a non-zero polynomial in `ℤ[X]`. -/
def IsAlgebraicOverQ {p : Nat} (hp : 2 ≤ p) (x : PadicInt p) : Prop :=
  ∃ cs : List Int, IsNonZeroPoly cs ∧ evalPolyPadic hp cs x = zZero p hp

/-- Standard factorial `n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Partial sum `1 + ∑_{j=1}^k p^{j!}` of the `p`-adic Liouville unit. -/
def liouvillePartial (p : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => liouvillePartial p k + p ^ fact (k + 1)

/-- Explicit `p`-adic Liouville unit `α_p = 1 + ∑_{k=1}^∞ p^{k!} ∈ ℤ_p^×`. -/
def padicLiouville (p : Nat) (hp : 2 ≤ p) : PadicInt p where
  digit := fun n => liouvillePartial p n % p ^ n
  lt_pow := fun n => Nat.mod_lt _ (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp))
  compat := fun n => by
    have hle : n ≤ fact (n + 1) := by
      induction n with
      | zero => decide
      | succ k ih =>
        have hpos : 1 ≤ fact (k + 1) := by
          cases k with
          | zero => decide
          | succ m => exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le m)) ih
        have h1 : (k + 2) * 1 ≤ (k + 2) * fact (k + 1) := Nat.mul_le_mul_left (k + 2) hpos
        rw [Nat.mul_one] at h1
        exact Nat.le_trans (Nat.le_succ (k + 1)) h1
    have hdvd : p ^ n ∣ p ^ fact (n + 1) := Nat.pow_dvd_pow p hle
    rcases hdvd with ⟨q, hq⟩
    rw [Nat.pow_succ, Nat.mod_mul_right_mod, liouvillePartial, hq, Nat.add_mul_mod_self_left]

/-- **Main Theorem (Failure of Local Fontaine–Mazur, mo-340152)**:
For every prime `p`:
1. **Unramified Crystalline Characters**: Every `p`-adic unit `α ∈ ℤ_p^×`
   defines a weakly admissible (crystalline, hence de Rham) 1-dimensional
   continuous unramified Galois character `χ_α : ℤ̂ → ℤ_p^×`.
2. **Concrete Rational Counterexample**: For every prime `ℓ ≠ p`, `α = ℓ ∈ ℤ_p^×`
   gives a continuous, unramified, weakly admissible (de Rham) character `χ_ℓ`
   whose Frobenius eigenvalue `ℓ` fails the Weil `p^f`-number condition
   (`¬ IsRationalWeilNumber p ℓ`).
3. **Concrete Transcendental Counterexample**: The explicit `p`-adic Liouville
   unit `α_p = 1 + ∑_{k=1}^∞ p^{k!} ∈ ℤ_p^×` gives a continuous, unramified,
   weakly admissible (de Rham) character `χ_{α_p}` whose Frobenius eigenvalue
   `α_p` is transcendental over `ℚ` (`¬ IsAlgebraicOverQ hp α_p`), so `χ_{α_p}`
   cannot arise from the étale cohomology of any algebraic variety over any
   finite extension `K / ℚ_p`. -/
theorem main :
    (∀ p : Nat, (hp : IsPrimeNat p) → ∀ x : PadicInt p, IsPadicUnit p x →
      IsWeaklyAdmissibleUnit p x ∧ IsContinuousUnramChar hp.1 x) ∧
    (∀ p l : Nat, (hp : IsPrimeNat p) → IsPrimeNat l → p ≠ l →
      IsWeaklyAdmissibleUnit p (zOfNat p hp.1 l) ∧
      IsContinuousUnramChar hp.1 (zOfNat p hp.1 l) ∧
      ¬ IsRationalWeilNumber p l) ∧
    (∀ p : Nat, (hp : IsPrimeNat p) →
      IsWeaklyAdmissibleUnit p (padicLiouville p hp.1) ∧
      IsContinuousUnramChar hp.1 (padicLiouville p hp.1) ∧
      ¬ IsAlgebraicOverQ hp.1 (padicLiouville p hp.1)) := by
  sorry

end OMA.S_mo_340152
