import Mathlib.Data.Int.Basic

/-!
# Polarizations on M̄_{0,n} from Kapranov's Quotient Constructions (MO-60700)

By Kapranov's theorem, the moduli space `M̄_{0,n}` of stable `n`-pointed rational curves is
isomorphic to both the Chow quotient and the Hilbert quotient `(ℙ^1)^n // SL_2`. In the
`S_n`-invariant Picard group `Pic(M̄_{0,n})^{S_n}` with boundary basis `B_k = ∑_{|S|=k} δ_S`
(`2 ≤ k ≤ ⌊n/2⌋`), a symmetric divisor `D = ∑ b_k B_k` (`b_0 = b_1 = 0`, `b_{n-k} = b_k`)
intersects an `F`-curve `F(a_1, a_2, a_3, a_4)` (`a_r ≥ 1`, `a_1 + a_2 + a_3 + a_4 = n`) with
multiplicity
  `D · F(a_1, a_2, a_3, a_4) = b_{a_1+a_2} + b_{a_1+a_3} + b_{a_1+a_4} - ∑ b_{a_r}`.

We formalize from first principles:
1. Uniqueness of symmetric boundary divisors from their `F`-curve intersection numbers (via the
   second-order difference equation on `F(1, 1, k-1, n-k-1)`).
2. The symmetric equal-weight `SL_2`-GIT polarization `kapranovGIT n` (scaled by `n - 1`): exact
   `F`-curve intersection formula, `F`-nefness for all `n ≥ 4`, and `F`-ampleness iff `n ∈ {4, 5}`.
3. The symmetric Kapranov blow-up / total `ψ`-class polarization `kapranovPsi n` (scaled by
   `n - 1`): exact `F`-curve intersection `(n - 1) · #{r | a_r = 1}`, `F`-nefness for all
   `n ≥ 4`, and `F`-ampleness iff `4 ≤ n ≤ 7`.
4. The symmetric Kapranov Chow / cross-ratio polarization `kapranovChow n` (scaled by `12`,
   corresponding to `∑_{|I|=4} π_I^* O_{M̄_{0,4}}(1)`): exact `F`-curve intersection
   `12 a_1 a_2 a_3 a_4`, strict positivity of all interior boundary coefficients, and `F`-ampleness
   for all `n ≥ 4`.
5. Ampleness of the entire positive polarization cone spanned by `kapranovChow n` together with
   non-negative multiples of `kapranovPsi n` and `kapranovGIT n`.
-/

namespace OMA.S_mo_60700

/-- An `S_n`-invariant boundary divisor `D = ∑_{k=2}^{⌊n/2⌋} b_k B_k` on `M̄_{0,n}`, represented
by its coefficient function `coeff : Nat → Int` with `coeff 0 = coeff 1 = 0` and symmetry
`coeff (n - k) = coeff k` for `0 ≤ k ≤ n`. -/
structure SymDivisor (n : Nat) where
  /-- Boundary coefficient `b_k` of `B_k`. -/
  coeff : Nat → Int
  /-- Boundary convention `b_0 = 0`. -/
  coeff_zero : coeff 0 = 0
  /-- Boundary convention `b_1 = 0`. -/
  coeff_one : coeff 1 = 0
  /-- Symmetry `b_{n - k} = b_k` reflecting `δ_S = δ_{S^c}`. -/
  coeff_symm : ∀ k, k ≤ n → coeff (n - k) = coeff k

/-- Intersection number of a symmetric divisor `D` with the `F`-curve `F(a_1, a_2, a_3, a_4)`. -/
def fCurveInt (n : Nat) (D : SymDivisor n) (a1 a2 a3 a4 : Nat) : Int :=
  D.coeff (a1 + a2) + D.coeff (a1 + a3) + D.coeff (a1 + a4) -
    D.coeff a1 - D.coeff a2 - D.coeff a3 - D.coeff a4

/-- `F`-nefness: non-negative intersection with every `F`-curve on `M̄_{0,n}`. -/
def isFNef (n : Nat) (D : SymDivisor n) : Prop :=
  ∀ a1 a2 a3 a4 : Nat,
    1 ≤ a1 → 1 ≤ a2 → 1 ≤ a3 → 1 ≤ a4 → a1 + a2 + a3 + a4 = n →
    0 ≤ fCurveInt n D a1 a2 a3 a4

/-- `F`-ampleness: strictly positive intersection with every `F`-curve on `M̄_{0,n}`. -/
def isFAmple (n : Nat) (D : SymDivisor n) : Prop :=
  ∀ a1 a2 a3 a4 : Nat,
    1 ≤ a1 → 1 ≤ a2 → 1 ≤ a3 → 1 ≤ a4 → a1 + a2 + a3 + a4 = n →
    0 < fCurveInt n D a1 a2 a3 a4

/-- Number of singleton legs (`a_r = 1`) in a 4-partition `(a_1, a_2, a_3, a_4)`. -/
def countOnes (a1 a2 a3 a4 : Nat) : Int :=
  (if a1 = 1 then 1 else 0) + (if a2 = 1 then 1 else 0) +
  (if a3 = 1 then 1 else 0) + (if a4 = 1 then 1 else 0)

/-- Minimum of four natural numbers. -/
def min4 (a1 a2 a3 a4 : Nat) : Nat :=
  min (min a1 a2) (min a3 a4)

/-- Maximum of four natural numbers. -/
def max4 (a1 a2 a3 a4 : Nat) : Nat :=
  max (max a1 a2) (max a3 a4)

/-- Linear combination of three symmetric divisors on `M̄_{0,n}`. -/
def linCombDiv (n : Nat) (c1 c2 c3 : Int)
    (D1 D2 D3 : SymDivisor n) : SymDivisor n where
  coeff := fun k => c1 * D1.coeff k + c2 * D2.coeff k + c3 * D3.coeff k
  coeff_zero := by simp [D1.coeff_zero, D2.coeff_zero, D3.coeff_zero]
  coeff_one := by simp [D1.coeff_one, D2.coeff_one, D3.coeff_one]
  coeff_symm := fun k hk => by
    rw [D1.coeff_symm k hk, D2.coeff_symm k hk, D3.coeff_symm k hk]

/-- Symmetric equal-weight `SL_2`-GIT polarization `(n - 1) L_GIT` on `M̄_{0,n}`, with boundary
coefficients `b_k = min(k, n - k) · (min(k, n - k) - 1)`. -/
def kapranovGIT (n : Nat) : SymDivisor n where
  coeff := fun k =>
    if k ≤ n then
      let m : Int := ((min k (n - k) : Nat) : Int)
      m * (m - 1)
    else 0
  coeff_zero := by simp
  coeff_one := by
    split
    · next h =>
      have hmin : min 1 (n - 1) = 1 ∨ min 1 (n - 1) = 0 := by omega
      rcases hmin with h1 | h0
      · simp [h1]
      · simp [h0]
    · rfl
  coeff_symm := fun k hk => by
    have h1 : n - k ≤ n := by omega
    have h2 : n - (n - k) = k := by omega
    simp only [hk, h1, ↓reduceIte]
    have hmin : min (n - k) (n - (n - k)) = min k (n - k) := by rw [h2, Nat.min_comm]
    rw [hmin]

/-- Symmetric total `ψ`-class `(n - 1) ψ = (n - 1) ∑_{i=1}^n ψ_i` (Kapranov iterated blow-up
polarization sum), with boundary coefficients `b_k = k (n - k)` for `2 ≤ k ≤ n - 2`. -/
def kapranovPsi (n : Nat) : SymDivisor n where
  coeff := fun k =>
    if 2 ≤ k ∧ k + 2 ≤ n then (k : Int) * ((n - k : Nat) : Int) else 0
  coeff_zero := by simp
  coeff_one := by simp
  coeff_symm := fun k hk => by
    have hcond : (2 ≤ n - k ∧ n - k + 2 ≤ n) ↔ (2 ≤ k ∧ k + 2 ≤ n) := by omega
    split
    · next h =>
      have h' : 2 ≤ k ∧ k + 2 ≤ n := hcond.mp h
      have hsub : n - (n - k) = k := by omega
      rw [if_pos h', hsub, Int.mul_comm]
    · next h =>
      have h' : ¬(2 ≤ k ∧ k + 2 ≤ n) := fun hc => h (hcond.mpr hc)
      rw [if_neg h']

/-- Symmetric Kapranov Chow / cross-ratio polarization `12 ∑_{|I|=4} π_I^* O_{M̄_{0,4}}(1)`,
with quartic boundary coefficients `b_k = k(n - k)(k(n - k) - (n - 1))` for `1 ≤ k ≤ n - 1`. -/
def kapranovChow (n : Nat) : SymDivisor n where
  coeff := fun k =>
    if 1 ≤ k ∧ k + 1 ≤ n then
      let q : Int := (k : Int) * ((n - k : Nat) : Int)
      q * (q - ((n : Int) - 1))
    else 0
  coeff_zero := by simp
  coeff_one := by
    split
    · next h =>
      have hsub : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
      simp only [Int.natCast_one, Int.one_mul, hsub, Int.sub_self, Int.mul_zero]
    · rfl
  coeff_symm := fun k hk => by
    have hcond : (1 ≤ n - k ∧ n - k + 1 ≤ n) ↔ (1 ≤ k ∧ k + 1 ≤ n) := by omega
    split
    · next h =>
      have h' : 1 ≤ k ∧ k + 1 ≤ n := hcond.mp h
      have hsub : n - (n - k) = k := by omega
      rw [if_pos h', hsub]
      have hq : ((n - k : Nat) : Int) * (k : Int) = (k : Int) * ((n - k : Nat) : Int) := Int.mul_comm _ _
      dsimp only
      rw [hq]
    · next h =>
      have h' : ¬(1 ≤ k ∧ k + 1 ≤ n) := fun hc => h (hcond.mpr hc)
      rw [if_neg h']

/-- Main theorem characterizing the polarizations on `M̄_{0,n}` arising from Kapranov's
quotient constructions: uniqueness from `F`-curve intersections, exact intersection formulas and
`F`-ampleness thresholds for the symmetric GIT, total `ψ`, and Chow/cross-ratio polarizations,
and ampleness of the resulting positive polarization cone. -/
theorem main :
    -- (1) F-curve intersection numbers uniquely determine any symmetric boundary divisor
    (∀ (n : Nat), 4 ≤ n → ∀ D : SymDivisor n,
      (∀ a1 a2 a3 a4 : Nat,
        1 ≤ a1 → 1 ≤ a2 → 1 ≤ a3 → 1 ≤ a4 → a1 + a2 + a3 + a4 = n →
        fCurveInt n D a1 a2 a3 a4 = 0) →
      ∀ k, k ≤ n → D.coeff k = 0) ∧
    -- (2) Equal-weight SL_2-GIT polarization: exact formula, F-nefness, and F-ample iff n ∈ {4, 5}
    (∀ n : Nat, 4 ≤ n →
      (∀ a1 a2 a3 a4 : Nat,
        1 ≤ a1 → 1 ≤ a2 → 1 ≤ a3 → 1 ≤ a4 → a1 + a2 + a3 + a4 = n →
        (n ≤ 2 * max4 a1 a2 a3 a4 → fCurveInt n (kapranovGIT n) a1 a2 a3 a4 = 0) ∧
        (2 * max4 a1 a2 a3 a4 < n →
          fCurveInt n (kapranovGIT n) a1 a2 a3 a4 =
            ((n : Int) - 1) *
              ((min (2 * min4 a1 a2 a3 a4) (n - 2 * max4 a1 a2 a3 a4) : Nat) : Int))) ∧
      isFNef n (kapranovGIT n) ∧
      (isFAmple n (kapranovGIT n) ↔ n = 4 ∨ n = 5)) ∧
    -- (3) Symmetric total ψ-class: exact formula, F-nefness, and F-ample iff 4 ≤ n ≤ 7
    (∀ n : Nat, 4 ≤ n →
      (∀ a1 a2 a3 a4 : Nat,
        1 ≤ a1 → 1 ≤ a2 → 1 ≤ a3 → 1 ≤ a4 → a1 + a2 + a3 + a4 = n →
        fCurveInt n (kapranovPsi n) a1 a2 a3 a4 =
          ((n : Int) - 1) * countOnes a1 a2 a3 a4) ∧
      isFNef n (kapranovPsi n) ∧
      (isFAmple n (kapranovPsi n) ↔ n ≤ 7)) ∧
    -- (4) Symmetric Kapranov Chow / cross-ratio polarization: exact formula & F-ample for all n ≥ 4
    (∀ n : Nat, 4 ≤ n →
      (∀ a1 a2 a3 a4 : Nat,
        1 ≤ a1 → 1 ≤ a2 → 1 ≤ a3 → 1 ≤ a4 → a1 + a2 + a3 + a4 = n →
        fCurveInt n (kapranovChow n) a1 a2 a3 a4 =
          12 * (a1 : Int) * (a2 : Int) * (a3 : Int) * (a4 : Int)) ∧
      (∀ k, 2 ≤ k → k + 2 ≤ n → 0 < (kapranovChow n).coeff k) ∧
      isFAmple n (kapranovChow n)) ∧
    -- (5) Positive cone spanned by Chow, ψ, and GIT polarizations is F-ample for all n ≥ 4
    (∀ (n : Nat), 4 ≤ n → ∀ (c1 c2 c3 : Int), 0 < c1 → 0 ≤ c2 → 0 ≤ c3 →
      isFAmple n (linCombDiv n c1 c2 c3 (kapranovChow n) (kapranovPsi n) (kapranovGIT n))) := by
  sorry

end OMA.S_mo_60700
