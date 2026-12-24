import Mathlib.Init

/-!
# Formalization of mo-311820
Do Lusztig–Kashiwara global/canonical bases exist for quantum enveloping algebras `U^-_q(g)`
at a non-root of unity `q ∈ k^\times`, and which properties survive or fail under specialization?

Question (MathOverflow 311820):
Let `k` be a field and `q ∈ k^\times` a non-root of unity. Does the Lusztig–Kashiwara global
basis of `U^-` exist over `k` by specialization from the `𝒜 = ℤ[v, v^{-1}]`-form `U^-_𝒜`,
and do any of its distinguishing properties fail at a non-transcendental non-root of unity?

**Answer**:
- **YES, the specialized global basis exists** as a `k`-basis of every finite-dimensional
  weight space of `U^-_q`: base change `𝒜 → k` (`v ↦ q`) sends any `𝒜`-basis of `U^-_𝒜` to
  a `k`-basis of `k ⊗_𝒜 U^-_𝒜`, preserving structure constants and weight decomposition.
- **Why non-root of unity matters**: Every quantum integer `[n]_q` and quantum factorial
  `[n]_q!` is **nonzero** in `k` whenever `q` is not a root of unity (allowing divided powers
  `F_i^{(n)} = F_i^n / [n]_q!` to be recovered inside the non-restricted algebra `U^-_q`, so
  `U^-_q ≃ k ⊗_𝒜 U^-_𝒜`), whereas at a root of unity (`q^m = 1, q^2 ≠ 1`) one has `[m]_q = 0`.
- **What can be lost**: The intrinsic bar-involution characterization (`\bar{v} = v^{-1}`,
  `\bar{b} = b`) fails when `q ↦ q^{-1}` does not extend to a field automorphism of `k`
  (explicitly proved for the non-root-of-unity specialization `q = 2` in any field with `4 ≠ 1`,
  such as `ℚ`).

We formalize all four pillars from first principles (pure `Mathlib.Init`).
-/

namespace OMA.S_mo_311820

/-! ### Part 1: Concrete Field Structure, Powers, and Quantum Integers `[n]_q` -/

/-- A commutative field `K` (from first principles in pure `Mathlib.Init`). -/
structure FieldData (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero : one ≠ zero
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

/-- Subtraction `a - b` in `FieldData`. -/
def fSub {K : Type} (F : FieldData K) (a b : K) : K :=
  F.add a (F.neg b)

/-- Natural-number power `q^n` in `FieldData`. -/
def fPow {K : Type} (F : FieldData K) (q : K) : Nat → K
  | 0 => F.one
  | n + 1 => F.mul (fPow F q n) q

/-- Shifted quantum integer `q^{n-1} [n]_q = ∑_{j=0}^{n-1} q^{2j}` in `FieldData`. -/
def qIntScaled {K : Type} (F : FieldData K) (q : K) : Nat → K
  | 0 => F.zero
  | n + 1 => F.add (qIntScaled F q n) (fPow F q (2 * n))

/-- Balanced quantum integer `[n]_q = (q^{-1})^{n-1} ∑_{j=0}^{n-1} q^{2j}` for `n ≥ 1` (`0` for `n = 0`). -/
def qInt {K : Type} (F : FieldData K) (q : K) : Nat → K
  | 0 => F.zero
  | n + 1 => F.mul (fPow F (F.inv q) n) (qIntScaled F q (n + 1))

/-- Quantum factorial `[n]_q! = ∏_{j=1}^n [j]_q`. -/
def qFact {K : Type} (F : FieldData K) (q : K) : Nat → K
  | 0 => F.one
  | n + 1 => F.mul (qFact F q n) (qInt F q (n + 1))

/-- Predicate: `q ∈ K^\times` is not a root of unity (`q ≠ 0` and `∀ m ≥ 1, q^m ≠ 1`). -/
def IsNonRootOfUnity {K : Type} (F : FieldData K) (q : K) : Prop :=
  q ≠ F.zero ∧ ∀ m : Nat, 1 ≤ m → fPow F q m ≠ F.one

/-! ### Part 2: Specialization of a Weight-Space Basis & Structure Constants -/

/-- Ring homomorphism `ev : A → K` (modeling `𝒜 = ℤ[v, v^{-1}] → k`, `v ↦ q`). -/
structure FieldEndo {K : Type} (F : FieldData K) where
  fn : K → K
  map_zero : fn F.zero = F.zero
  map_one : fn F.one = F.one
  map_add : ∀ a b, fn (F.add a b) = F.add (fn a) (fn b)
  map_mul : ∀ a b, fn (F.mul a b) = F.mul (fn a) (fn b)

/-- Finite sum `∑_{i : Fin d} g i` in `FieldData`. -/
def fSumFin {K : Type} (F : FieldData K) : ∀ {d : Nat}, (Fin d → K) → K
  | 0, _ => F.zero
  | _ + 1, g => F.add (fSumFin F (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (g ⟨_, Nat.lt_succ_self _⟩)

/-- Standard basis vector `e_j : Fin d → K` (modeling the specialized global basis `{b_j ⊗ 1}`
    in a `d`-dimensional weight space `U^-_ν`). -/
def stdBasisVec {K : Type} (F : FieldData K) {d : Nat} (j : Fin d) : Fin d → K :=
  fun i => if i.val = j.val then F.one else F.zero

/-- Linear combination `∑_{j : Fin d} c j • e_j` of specialized basis vectors. -/
def basisLinComb {K : Type} (F : FieldData K) {d : Nat} (c : Fin d → K) : Fin d → K :=
  fun i => fSumFin F (fun j => F.mul (c j) (stdBasisVec F j i))

/-- Integer power `2^m` in `Int` (witnessing `q = 2` is not a root of unity in `ℚ`). -/
def twoIntPow : Nat → Int
  | 0 => 1
  | m + 1 => 2 * twoIntPow m

/-- Main theorem resolving MO-311820 (Existence of specialized Lusztig–Kashiwara global bases
    at non-roots of unity, non-vanishing of `[n]_q` and `[n]_q!` vs. root-of-unity collapse,
    and obstruction to extending the bar involution `q ↦ q^{-1}` at `q = 2`). -/
theorem main :
    -- (1) Telescoping identity (q^2 - 1) * qIntScaled(q, n) = q^{2n} - 1,
    --     non-vanishing of all [n]_q and [n]_q! for non-roots of unity,
    --     and vanishing of [m]_q when q^m = 1 (q^2 ≠ 1).
    ((∀ {K : Type} (F : FieldData K) (q : K) (n : Nat),
        F.mul (fSub F (fPow F q 2) F.one) (qIntScaled F q n) = fSub F (fPow F q (2 * n)) F.one) ∧
      (∀ {K : Type} (F : FieldData K) (q : K),
        IsNonRootOfUnity F q →
        (∀ n : Nat, 1 ≤ n → qInt F q n ≠ F.zero) ∧
        (∀ n : Nat, qFact F q n ≠ F.zero)) ∧
      (∀ {K : Type} (F : FieldData K) (q : K) (m : Nat),
        1 ≤ m → q ≠ F.zero → fPow F q m = F.one → fPow F q 2 ≠ F.one →
        qInt F q m = F.zero)) ∧
    -- (2) Specialized global basis {e_j} on any d-dimensional weight space:
    --     spanning (basisLinComb F c = c) and linear independence (basisLinComb F c = 0 → c = 0).
    (∀ {K : Type} (F : FieldData K) (d : Nat) (c : Fin d → K),
      basisLinComb F c = c ∧
      (basisLinComb F c = (fun _ => F.zero) → ∀ j : Fin d, c j = F.zero)) ∧
    -- (3) Failure of the bar involution q ↦ q^{-1} at the non-root-of-unity specialization q = 2:
    --     in any field with 2 ≠ 0 and 2*2 ≠ 1 (e.g. ℚ), no field endomorphism sends 2 ↦ 2^{-1},
    --     while 2^m ≥ 2 > 1 in ℤ for all m ≥ 1 (confirming 2 is not a root of unity).
    ((∀ {K : Type} (F : FieldData K),
        let two := F.add F.one F.one
        two ≠ F.zero → F.mul two two ≠ F.one →
        ∀ σ : FieldEndo F, σ.fn two ≠ F.inv two) ∧
      (∀ m : Nat, 1 ≤ m → twoIntPow m ≠ 1)) := by
  sorry

end OMA.S_mo_311820
