import Mathlib.Init

/-!
# MathOverflow 354762: Mod-`p` Homology of the Thom Spectrum `MSU`

Via the Thom isomorphism and the dual of the fibration `BSU → BU → ℂP^∞` (classifying `c₁`),
`H_*(MU; 𝔽_p) ≅ H_*(BU; 𝔽_p) ≅ 𝔽_p[a₁, a₂, ...]` (with `|a_n| = 2n`), and multiplication by `c₁`
in cohomology is dual to the degree `-2` derivation `D` on `𝔽_p[a₁, a₂, ...]` determined by
`D(a₁) = 1` and `D(a_{n+1}) = a_n` (`n ≥ 1`). The homology subalgebra `H_*(MSU; 𝔽_p) ≅ H_*(BSU; 𝔽_p)`
is canonically identified with `ker(D) ⊆ H_*(MU; 𝔽_p)`.

This formalization establishes from first principles (`import Mathlib.Init` only):
1. **Derivation & Subalgebra Foundations**: `D` is a linear derivation on `ℤ[a₁, a₂, ...]` (and
   hence on `H_*(MU; 𝔽_p)` for every `p ≥ 2`), so `H_*(MSU; 𝔽_p) = ker(D)` is a graded subalgebra
   containing all `p`-th powers `f^p` (in particular `a₁^p ∈ H_{2p}(MSU; 𝔽_p)` while
   `a₁^k ∉ H_{2k}(MSU; 𝔽_p)` for `1 ≤ k < p`).
2. **Integral Shift-Invariant Generators `U_n`**: For every `n ≥ 1`,
   `U_n = ∑_{k=0}^n (-1)^k (n!/k!) a₁^k a_{n-k}` satisfies `D(U_n) = 0` identically over `ℤ`
   (with `a₀ = 1`) and has leading coefficient `n!` on `a_n`. Hence for every prime `p` and
   `2 ≤ n < p`, `U_n` is a nonzero element of `H_{2n}(MSU; 𝔽_p)` lifting `n! · a_n`.
3. **Obstruction to Free `A_2'`-Comodule Splitting at `p = 2`**:
   - For every `p ≥ 2`, `H_2(MSU; 𝔽_p) = ker(D)_2 = 0` while `H_0(MSU; 𝔽_p) ≠ 0`.
   - At `p = 2`, the polynomial dual Steenrod subalgebra `A_2' = 𝔽_2[ξ₁, ξ₂, ...]` has generator
     `ξ₁` in degree `2` (`|ξ_t| = 2(2^t - 1)`), so for ANY graded `𝔽_2`-vector space `S` with
     `S_0 ≠ 0`, `(A_2' ⊗ S)_2 ≠ 0`; thus `H_*(MSU; 𝔽_2)` cannot be isomorphic (even as a graded
     `𝔽_2`-vector space) to `A_2' ⊗ S`.
   - In low degrees at `p = 2`: `H_4(MSU; 𝔽_2)` is spanned by `a₁^2` (so `a₂` does not lift to
     `H_4(MSU; 𝔽_2)`), while `u₃ = a₃ + a₂ a₁ + a₁^3 ∈ H_6(MSU; 𝔽_2)` is a nonzero lift of `a₃`.
4. **Comparison with Odd Primes `p ≥ 3` and the UPD Map `f : H_*(MU; 𝔽_p) → S`**:
   - For every odd prime `p`, every generator `ξ_t` of `A_p'` has degree `2(p^t - 1) ≥ 4 > 2`,
     and the UPD projection `f(a_n) = a_n` (`n + 1 ≠ p^t`) or `0` (`n + 1 = p^t`) keeps `a₁` in
     the `S`-factor (`f(a₁) = a₁`, `1 + 1 ≠ p^t`), whereas at `p = 2` it kills `a₁` (`f(a₁) = 0`,
     `1 + 1 = 2^1`).
-/

namespace OMA.S_mo_354762

/-- Canonicalize an exponent vector by stripping trailing zeros. -/
def normExp : List Nat → List Nat
  | [] => []
  | a :: xs =>
    let r := normExp xs
    if a = 0 ∧ r = [] then [] else a :: r

/-- Pointwise addition of raw exponent lists. -/
def expAddRaw : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: expAddRaw xs ys

/-- Monomial multiplication in `ℤ[a₁, a₂, ...]`. -/
def expAdd (m₁ m₂ : List Nat) : List Nat :=
  normExp (expAddRaw m₁ m₂)

/-- Exponent vector of `a_n` (`varExp 0 = []` represents `a₀ = 1`, `varExp (k+1)` is `a_{k+1}`). -/
def varExp : Nat → List Nat
  | 0 => []
  | k + 1 => List.replicate k 0 ++ [1]

/-- Increment the `k`-th exponent (`a_{k+1}`) by `1`. -/
def incExpRaw : List Nat → Nat → List Nat
  | [], 0 => [1]
  | [], k + 1 => 0 :: incExpRaw [] k
  | a :: xs, 0 => (a + 1) :: xs
  | a :: xs, k + 1 => a :: incExpRaw xs k

/-- Decrement the `k`-th exponent (`a_{k+1}`) by `1`. -/
def decExpRaw : List Nat → Nat → List Nat
  | [], _ => []
  | a :: xs, 0 => (a - 1) :: xs
  | a :: xs, k + 1 => a :: decExpRaw xs k

/-- Half-homological degree (weight) of a monomial: `weight(a_k) = k`, so `|a_k| = 2k`. -/
def expWeightAux : Nat → List Nat → Nat
  | _, [] => 0
  | k, e :: xs => k * e + expWeightAux (k + 1) xs

def expWeight (m : List Nat) : Nat :=
  expWeightAux 1 m

/-- Formal polynomial in `ℤ[a₁, a₂, ...]`: list of `(coefficient, exponent vector)` terms. -/
abbrev Poly : Type :=
  List (Int × List Nat)

/-- Constant polynomial `c`. -/
def polyConst (c : Int) : Poly := [(c, [])]

/-- Generator `a_n` (`polyVar 0 = 1`, `polyVar n = a_n`). -/
def polyVar (n : Nat) : Poly := [(1, varExp n)]

/-- Polynomial addition. -/
def polyAdd (f g : Poly) : Poly := f ++ g

/-- Polynomial scalar multiplication. -/
def polyScale (c : Int) (f : Poly) : Poly :=
  f.map fun t => (c * t.1, t.2)

/-- Polynomial multiplication. -/
def polyMul (f g : Poly) : Poly :=
  f.flatMap fun t₁ => g.map fun t₂ => (t₁.1 * t₂.1, expAdd t₁.2 t₂.2)

/-- Polynomial power `f^k`. -/
def polyPow (f : Poly) : Nat → Poly
  | 0 => polyConst 1
  | k + 1 => polyMul f (polyPow f k)

/-- Exact integer coefficient of monomial `m` in `f` (after canonicalizing exponents). -/
def coeffInt (f : Poly) (m : List Nat) : Int :=
  let cm := normExp m
  f.foldl (fun acc t => if normExp t.2 = cm then acc + t.1 else acc) 0

/-- Equality of polynomials modulo `p` (i.e. in `H_*(MU; 𝔽_p) = 𝔽_p[a₁, a₂, ...]`). -/
def PolyModEq (p : Nat) (f g : Poly) : Prop :=
  ∀ m : List Nat, (p : Int) ∣ (coeffInt f m - coeffInt g m)

/-- Homogeneous polynomial of weight `d` (homological degree `2d`). -/
def IsHomog (d : Nat) (f : Poly) : Prop :=
  ∀ t, t ∈ f → expWeight (normExp t.2) = d

/-- Derivative of a single monomial `m` under the `c₁`-dual derivation `D(a₁) = 1`,
`D(a_{k+2}) = a_{k+1}`. -/
def derivMonomAux (m : List Nat) : Nat → List Nat → Poly
  | _, [] => []
  | 0, e :: xs =>
    (if e = 0 then [] else [(Int.ofNat e, normExp (decExpRaw m 0))]) ++ derivMonomAux m 1 xs
  | k + 1, e :: xs =>
    (if e = 0 then [] else [(Int.ofNat e, normExp (incExpRaw (decExpRaw m (k + 1)) k))]) ++
      derivMonomAux m (k + 2) xs

def derivMonom (m : List Nat) : Poly :=
  let cm := normExp m
  derivMonomAux cm 0 cm

/-- The `c₁`-dual derivation `D : H_*(MU) → H_{*-2}(MU)`. -/
def derivD (f : Poly) : Poly :=
  f.flatMap fun t => polyScale t.1 (derivMonom t.2)

/-- Membership in `H_*(MSU; 𝔽_p) = ker(D) ⊆ H_*(MU; 𝔽_p)`. -/
def InMSU (p : Nat) (f : Poly) : Prop :=
  PolyModEq p (derivD f) []

/-- Falling factorial product `n! / k! = ∏_{j=k+1}^n j`. -/
def fallFact (n k : Nat) : Nat :=
  match n with
  | 0 => 1
  | m + 1 => if m + 1 ≤ k then 1 else (m + 1) * fallFact m k

/-- Integral shift-invariant generator `U_n = ∑_{k=0}^n (-1)^k (n!/k!) a₁^k a_{n-k}`. -/
def shiftInvAux (n : Nat) : Nat → Poly
  | 0 => polyScale (Int.ofNat (fallFact n 0)) (polyVar n)
  | k + 1 =>
    let sign : Int := if (k + 1) % 2 = 0 then 1 else -1
    let term := polyScale (sign * Int.ofNat (fallFact n (k + 1)))
      (polyMul (polyPow (polyVar 1) (k + 1)) (polyVar (n - (k + 1))))
    polyAdd (shiftInvAux n k) term

def shiftInvGen (n : Nat) : Poly :=
  shiftInvAux n n

/-- Decidable check whether `m` is a power of `p` (`∃ t, m = p^t`), for `p ≥ 2`. -/
def isPowOfAux (p : Nat) : Nat → Nat → Bool
  | 0, m => decide (m = 1)
  | fuel + 1, m =>
    if m = 1 then true
    else if p ≤ 1 ∨ m = 0 then false
    else if m % p = 0 then isPowOfAux p fuel (m / p)
    else false

def isPowOf (p m : Nat) : Bool :=
  isPowOfAux p m m

/-- Predicate checking if any variable `a_n` appearing in monomial `m` satisfies `n + 1 = p^t`. -/
def hasSteenrodVarAux (p : Nat) : Nat → List Nat → Bool
  | _, [] => false
  | idx, e :: xs =>
    (if e > 0 ∧ isPowOf p (idx + 2) then true else false) || hasSteenrodVarAux p (idx + 1) xs

/-- The UPD algebra homomorphism `f : H_*(MU; 𝔽_p) → S = 𝔽_p[x_n | n + 1 ≠ p^t]`
sending `a_n ↦ 0` if `n + 1 = p^t` and `a_n ↦ a_n` otherwise. -/
def updMap (p : Nat) (f : Poly) : Poly :=
  f.flatMap fun t =>
    if hasSteenrodVarAux p 0 (normExp t.2) then [] else [t]

/-- Degree of the `t`-th Milnor generator `ξ_t` in `A_p' = 𝔽_p[ξ₁, ξ₂, ...]`: `|ξ_t| = 2(p^t - 1)`. -/
def milnorDeg (p t : Nat) : Nat :=
  2 * (p ^ t - 1)

/-- Elementary primality predicate on `Nat`. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Graded vector space dimensions: `A_p' ⊗ S` has degree-2 dimension at least `dim S_0`
whenever `A_p'` has a generator of degree `2`. -/
structure GradedMod where
  dim : Nat → Nat

/-- Tensor product of graded modules `(M ⊗ N)_n = ∑_{i+j=n} M_i · N_j`. -/
def tensorDimAux (M N : GradedMod) (n : Nat) : Nat → Nat
  | 0 => M.dim 0 * N.dim n
  | k + 1 => M.dim (k + 1) * N.dim (n - (k + 1)) + tensorDimAux M N n k

def tensorMod (M N : GradedMod) : GradedMod where
  dim := fun n => tensorDimAux M N n n

/--
Main theorem for MathOverflow 354762:
1. **Derivation & Subalgebra Foundations**: For every `p ≥ 2`, `D` is a derivation on
   `H_*(MU; 𝔽_p)` with `D(a₁) = 1` and `D(a_{n+2}) = a_{n+1}`; `H_*(MSU; 𝔽_p) = ker(D)` is a
   subalgebra containing `f^p` for all `f` (in particular `a₁^p ∈ H_{2p}(MSU; 𝔽_p)` while
   `a₁^k ∉ H_{2k}(MSU; 𝔽_p)` for `1 ≤ k < p`).
2. **Integral Shift-Invariant Generators `U_n`**: For every `n ≥ 1`, `D(U_n) = 0` identically
   over `ℤ` (hence `U_n ∈ H_{2n}(MSU; 𝔽_p)` for every `p ≥ 2`), and for every prime `p` and
   `2 ≤ n < p`, `U_n` is nonzero mod `p` (its `a_n`-coefficient `n!` is not divisible by `p`).
3. **Obstruction at `p = 2` vs. Low-Degree `H_*(MSU; 𝔽_2)`**:
   - For every `p ≥ 2`, `H_2(MSU; 𝔽_p) = 0` (every weight-1 polynomial in `ker(D)` is `0 mod p`),
     while `1 ∈ H_0(MSU; 𝔽_p)` is nonzero.
   - For any graded module `A` with `A.dim 2 ≥ 1` (such as `A_2'`, where `milnorDeg 2 1 = 2`)
     and any `S` with `S.dim 0 ≥ 1`, `(A ⊗ S).dim 2 ≥ 1 ≠ 0`, so `H_*(MSU; 𝔽_2)` cannot be
     isomorphic as a graded `𝔽_2`-vector space to `A_2' ⊗ S`.
   - At `p = 2`, every weight-2 element `f ∈ H_4(MSU; 𝔽_2)` satisfies
     `PolyModEq 2 f (polyScale (coeffInt f [2]) (polyPow (polyVar 1) 2))` (so `a₂` has no lift to
     `H_4(MSU; 𝔽_2)`), whereas `u₃ = a₃ + a₂ a₁ + a₁^3 ∈ H_6(MSU; 𝔽_2)` is nonzero with
     `a₃`-coefficient `1`.
4. **Odd Primes `p ≥ 3` & the UPD Map `f`**:
   - For every odd prime `p`, `∀ t ≥ 1, milnorDeg p t ≥ 4` (so `(A_p')_2 = 0`), `U_2 ∈ H_4(MSU; 𝔽_p)`
     is nonzero with `a₂`-coefficient `2 ≢ 0 (mod p)`, and `updMap p (polyVar 1) = polyVar 1`
     while `updMap p (polyVar (p - 1)) = []`; whereas at `p = 2`, `milnorDeg 2 1 = 2` and
     `updMap 2 (polyVar 1) = []`.
-/
theorem main :
    (∀ (p : Nat), 2 ≤ p →
      (∀ f g : Poly, PolyModEq p (derivD (polyAdd f g)) (polyAdd (derivD f) (derivD g))) ∧
      (∀ f g : Poly, PolyModEq p (derivD (polyMul f g))
        (polyAdd (polyMul (derivD f) g) (polyMul f (derivD g)))) ∧
      PolyModEq p (derivD (polyVar 1)) (polyConst 1) ∧
      (∀ n : Nat, PolyModEq p (derivD (polyVar (n + 2))) (polyVar (n + 1))) ∧
      InMSU p (polyConst 1) ∧
      (∀ f g : Poly, InMSU p f → InMSU p g → InMSU p (polyAdd f g)) ∧
      (∀ f g : Poly, InMSU p f → InMSU p g → InMSU p (polyMul f g)) ∧
      (∀ f : Poly, InMSU p (polyPow f p)) ∧
      (∀ k : Nat, 1 ≤ k → k < p → ¬ InMSU p (polyPow (polyVar 1) k))) ∧
    ((∀ n : Nat, 1 ≤ n → ∀ m : List Nat, coeffInt (derivD (shiftInvGen n)) m = 0) ∧
     (∀ p n : Nat, IsPrimeNat p → 2 ≤ n → n < p →
       InMSU p (shiftInvGen n) ∧ ¬ PolyModEq p (shiftInvGen n) [])) ∧
    ((∀ p : Nat, 2 ≤ p →
        ¬ PolyModEq p (polyConst 1) [] ∧
        ∀ f : Poly, IsHomog 1 f → InMSU p f → PolyModEq p f []) ∧
     (milnorDeg 2 1 = 2 ∧
      ∀ A S : GradedMod, 1 ≤ A.dim 2 → 1 ≤ S.dim 0 → 1 ≤ (tensorMod A S).dim 2) ∧
     (∀ f : Poly, IsHomog 2 f → InMSU 2 f →
        PolyModEq 2 f (polyScale (coeffInt f [2]) (polyPow (polyVar 1) 2))) ∧
     (let u3 := polyAdd (polyVar 3) (polyAdd (polyMul (polyVar 2) (polyVar 1)) (polyPow (polyVar 1) 3))
      IsHomog 3 u3 ∧ InMSU 2 u3 ∧ coeffInt u3 (varExp 3) = 1 ∧ ¬ PolyModEq 2 u3 [])) ∧
    ((∀ p : Nat, IsPrimeNat p → p % 2 = 1 →
        (∀ t : Nat, 1 ≤ t → 4 ≤ milnorDeg p t) ∧
        InMSU p (shiftInvGen 2) ∧ ¬ PolyModEq p (shiftInvGen 2) [] ∧
        PolyModEq p (updMap p (polyVar 1)) (polyVar 1) ∧
        PolyModEq p (updMap p (polyVar (p - 1))) []) ∧
     PolyModEq 2 (updMap 2 (polyVar 1)) []) := by
  sorry

end OMA.S_mo_354762
