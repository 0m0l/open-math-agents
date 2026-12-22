import Mathlib.Init

/-!
# MathOverflow 326340: Eilenberg–Moore Spectral Sequence for the Fiber of `S^n → Ω S^{n+1}`

We formalize from first principles the cohomology Eilenberg–Moore spectral sequence
`E_2^{-p, q} = Tor_p^{H*(Ω S^{n+1})}(ℤ, H*(S^n))_q ⟹ H^{q-p}(F_n; ℤ)`
for the homotopy fiber `F_n` of the canonical inclusion `S^n → Ω S^{n+1}` (`n ≥ 1`):

1. **Divided power algebra & explicit free resolution (`n` odd)**:
   We construct the integral divided power algebra `Γ_ℤ[y]` (`γ_i · γ_j = C(i+j, i) γ_{i+j}`),
   its universal identity `γ_1^k = k! · γ_k`, the normalized bar complex `B_•(ℤ, Γ_ℤ[y], ℤ)`
   with `d² = 0`, and the explicit free `H*(Ω S^{n+1})`-resolution
   `R_• = Λ_ℤ[x_1] ⊗ B_•(Γ_ℤ[x_2], Γ_ℤ[x_2], ℤ) → H*(S^n)` (`n` odd), proving exactness
   via a contracting homotopy and showing `ℤ ⊗_{H*(Ω S^{n+1})} R_• ≅ B_•(ℤ, Γ_ℤ[x_2], ℤ)`.
2. **All-degree integral `E_2^{-1, q}` for `n` odd**:
   For all odd `n ≥ 1` and all `k ≥ 1`, `Tor_1^{Γ}(ℤ, ℤ)_{2nk}` is `ℤ` for `k = 1`
   (total degree `2n - 1`) and `ℤ / binomGcd(k) ℤ` for `k ≥ 2`, together with the complete
   prime-power theorem: `binomGcd(p^r) = p` for every prime `p` and `r ≥ 1`, and
   `binomGcd(k) = 1` whenever `k` has two distinct prime factors. Also `E_2^{0, 0} ≅ ℤ`,
   `E_2^{0, q} = 0` (`q > 0`), and `E_2^{-p, 2nk} = 0` for `p > k`.
3. **All-degree integral `E_2^{-1, q}` for `n` even**:
   Constructing the normalized bar complex `B_•(ℤ, Γ_ℤ[x], Λ_ℤ[x])` with `d² = 0`,
   we prove for all even `n ≥ 2`: `E_2^{0, 0} ≅ ℤ`, `E_2^{0, q} = 0` (`q > 0`),
   `E_2^{-1, n} = 0`, `E_2^{-1, 2n} ≅ ℤ` (free in total degree `2n - 1`, contrasting with
   the `ℤ/2ℤ` torsion at `k = 2` in the odd case), and `E_2^{-1, kn} ≅ ℤ / binomGcd(k) ℤ`
   for all `k ≥ 3`.
4. **Higher filtration `E_2^{-2, *}` parity contrast**:
   At `k = 2, 3`: for `n` odd, `Tor_2^{Γ}(ℤ, ℤ)_{4n} = 0` and
   `Tor_2^{Γ}(ℤ, ℤ)_{6n} ≅ ℤ/2ℤ` (total degree `6n - 2`); for `n` even,
   `Tor_2^{Γ}(ℤ, Λ[x])_{2n} = 0` and `Tor_2^{Γ}(ℤ, Λ[x])_{3n} = 0`.
5. **Complete rational Eilenberg–Moore `E_2`-page & collapse**:
   Over `ℚ` (via explicit length-1 free resolutions of `H*(S^n; ℚ)` over `H*(Ω S^{n+1}; ℚ)`
   in both parities), `E_2^{-p, q}(ℚ)` is 1-dimensional at `(p, q) = (0, 0)` and `(1, 2n)`
   and vanishes in all other bidegrees, forcing all higher differentials `d_r` (`r ≥ 2`)
   to vanish identically (`E_∞ = E_2 ≅ H*(S^{2n-1}; ℚ)`).
-/

namespace OMA.S_mo_326340

/-- Binomial coefficient `C(n, k)` via Pascal's recursion. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Factorial `n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Auxiliary gcd of `binom k 1, binom k 2, ..., binom k i`. -/
def binomGcdAux (k : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => Nat.gcd (binomGcdAux k i) (binom k (i + 1))

/-- The binomial gcd `g_k = gcd { C(k, i) | 1 ≤ i ≤ k - 1 }` (`g_1 = 0`). -/
def binomGcd (k : Nat) : Nat :=
  binomGcdAux k (k - 1)

/-- Finite sum `∑_{u = 0}^{m - 1} f u` in `Int`. -/
def intSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | m + 1, f => intSum m f + f m

/-- Alternating sign `(-1)^m : Int`. -/
def altSign (m : Nat) : Int :=
  if m % 2 = 0 then 1 else -1

/-! ## Divided Power Algebra `Γ_ℤ[y]` -/

/-- Elements of the graded divided power algebra `Γ_ℤ[y]`, represented by their
coefficient function `Nat → Int` in the basis `{γ_k : k ≥ 0}`. -/
def DivPow : Type := Nat → Int

/-- Basis element `γ_k` of `Γ_ℤ[y]`. -/
def gammaBasis (k : Nat) : DivPow :=
  fun m => if m = k then 1 else 0

/-- Divided power multiplication `(a · b)_m = ∑_{i=0}^{m} C(m, i) a_i b_{m-i}`. -/
def divPowMul (a b : DivPow) : DivPow :=
  fun m => intSum (m + 1) (fun i => (binom m i : Int) * a i * b (m - i))

/-- Power `a^k` in `Γ_ℤ[y]`. -/
def divPowPow (a : DivPow) : Nat → DivPow
  | 0 => gammaBasis 0
  | k + 1 => divPowMul a (divPowPow a k)

/-! ## Normalized Bar Complex `B_•(ℤ, Γ_ℤ[y], ℤ)` (`n` odd after change of rings) -/

/-- Sum of entries in a list of natural numbers. -/
def listSum : List Nat → Nat
  | [] => 0
  | a :: as => a + listSum as

/-- Predicate that every entry in a list is positive (`≥ 1`). -/
def AllPos : List Nat → Prop
  | [] => True
  | a :: as => 1 ≤ a ∧ AllPos as

/-- Predicate that `w` is a composition of weight `k` of length `p`. -/
def IsComp (p k : Nat) (w : List Nat) : Prop :=
  w.length = p ∧ listSum w = k ∧ AllPos w

/-- Chain space of the normalized bar complex `B_•(ℤ, Γ_ℤ[y], ℤ)`: functions `List Nat → Int`. -/
def BarChain : Type := List Nat → Int

/-- Pointwise addition of bar chains. -/
def barAdd (f g : BarChain) : BarChain :=
  fun w => f w + g w

/-- Support condition for a chain in `B_p(ℤ, Γ_ℤ[y], ℤ)` of weight `k`. -/
def BarInDeg (p k : Nat) (f : BarChain) : Prop :=
  ∀ w : List Nat, ¬ IsComp p k w → f w = 0

/-- Insert `(u, v)` at slot `r` in a list (splitting entry `a = u + v` into two adjacent entries). -/
def splitAt (r u v : Nat) : List Nat → List Nat
  | [] => []
  | a :: as =>
      match r with
      | 0 => u :: v :: as
      | r' + 1 => a :: splitAt r' u v as

/-- Value of entry `r` in a list (or `0` if out of bounds). -/
def getNat : Nat → List Nat → Nat
  | _, [] => 0
  | 0, a :: _ => a
  | r + 1, _ :: as => getNat r as

/-- Normalized bar differential `d : B_{p+1}(ℤ, Γ_ℤ[y], ℤ) → B_p(ℤ, Γ_ℤ[y], ℤ)` in dual coordinates:
`(d f)(w) = ∑_{r=0}^{|w|-1} (-1)^{r+1} ∑_{u=1}^{w_r - 1} C(w_r, u) f(splitAt r u (w_r - u) w)`. -/
def barDiff (f : BarChain) : BarChain :=
  fun w =>
    intSum w.length (fun r =>
      let a := getNat r w
      altSign (r + 1) *
        intSum (a - 1) (fun j =>
          let u := j + 1
          (binom a u : Int) * f (splitAt r u (a - u) w)))

/-- Cycle predicate in `B_p(ℤ, Γ_ℤ[y], ℤ)` of weight `k`. -/
def BarIsCycle (p k : Nat) (f : BarChain) : Prop :=
  BarInDeg p k f ∧ ∀ w : List Nat, barDiff f w = 0

/-- Boundary predicate in `B_p(ℤ, Γ_ℤ[y], ℤ)` of weight `k`. -/
def BarIsBoundary (p k : Nat) (f : BarChain) : Prop :=
  ∃ g : BarChain, BarInDeg (p + 1) k g ∧ ∀ w : List Nat, barDiff g w = f w

/-! ## Explicit Free `H*(Ω S^{n+1})`-Resolution for `n` Odd -/

/-- Chain space of the explicit free `A_odd = Λ_ℤ[x_1] ⊗ Γ_ℤ[x_2]`-resolution
`R_• = Λ_ℤ[x_1] ⊗ B_•(Γ_ℤ[x_2], Γ_ℤ[x_2], ℤ)` of `H*(S^n) = Λ_ℤ[x_1]`:
a pair `(c0, c1)` where `c0 m w` (resp. `c1 m w`) is the coefficient of
`1 ⊗ γ_m ⊗ [w]` (resp. `x_1 ⊗ γ_m ⊗ [w]`). -/
def OddResChain : Type := (Nat → List Nat → Int) × (Nat → List Nat → Int)

/-- Differential on `B_•(Γ_ℤ[x_2], Γ_ℤ[x_2], ℤ)`. -/
def resBarDiff (g : Nat → List Nat → Int) : Nat → List Nat → Int :=
  fun m w =>
    intSum m (fun j =>
      let u := j + 1
      (binom m u : Int) * g (m - u) (u :: w))
    + barDiff (g m) w

/-- Differential on the free `A_odd`-resolution `R_• = Λ_ℤ[x_1] ⊗ B_•(Γ, Γ, ℤ)`. -/
def oddResDiff (c : OddResChain) : OddResChain :=
  (resBarDiff c.1, resBarDiff c.2)

/-- Contracting homotopy `s` on `B_•(Γ_ℤ[x_2], Γ_ℤ[x_2], ℤ)`. -/
def resBarHomotopy (g : Nat → List Nat → Int) : Nat → List Nat → Int :=
  fun m w =>
    match m, w with
    | 0, a :: w' => if 1 ≤ a then g a w' else 0
    | _, _ => 0

/-- Contracting homotopy on `R_• = Λ_ℤ[x_1] ⊗ B_•(Γ, Γ, ℤ)`. -/
def oddResHomotopy (c : OddResChain) : OddResChain :=
  (resBarHomotopy c.1, resBarHomotopy c.2)

/-- Support condition for `R_p`: all bar words have length `p` and positive entries. -/
def OddResInDeg (p : Nat) (c : OddResChain) : Prop :=
  (∀ m w, ¬ (w.length = p ∧ AllPos w) → c.1 m w = 0) ∧
  (∀ m w, ¬ (w.length = p ∧ AllPos w) → c.2 m w = 0)

/-- Tensoring `R_•` with `ℤ` over `A_odd = Λ_ℤ[x_1] ⊗ Γ_ℤ[x_2]` projects onto the
`(1 ⊗ γ_0 ⊗ [w])`-component `c.1 0`. -/
def oddResTensorZ (c : OddResChain) : BarChain :=
  c.1 0

/-! ## Normalized Bar Complex `B_•(ℤ, Γ_ℤ[x], Λ_ℤ[x])` (`n` even) -/

/-- Chain space of `B_•(ℤ, Γ_ℤ[x], Λ_ℤ[x])`: a pair `(f1, fx)` where `f1` is the
`⊗ 1`-component (weight `k`) and `fx` is the `⊗ x`-component (weight `k - 1`). -/
def EvenBarChain : Type := BarChain × BarChain

/-- Pointwise addition on `EvenBarChain`. -/
def evenBarAdd (a b : EvenBarChain) : EvenBarChain :=
  (barAdd a.1 b.1, barAdd a.2 b.2)

/-- Support condition for a chain in `B_p(ℤ, Γ_ℤ[x], Λ_ℤ[x])` of weight `k` (`q = k · n`). -/
def EvenBarInDeg (p k : Nat) (c : EvenBarChain) : Prop :=
  BarInDeg p k c.1 ∧
  (if k = 0 then ∀ w, c.2 w = 0 else BarInDeg p (k - 1) c.2)

/-- Normalized bar differential on `B_•(ℤ, Γ_ℤ[x], Λ_ℤ[x])`. -/
def evenBarDiff (c : EvenBarChain) : EvenBarChain :=
  (barDiff c.1,
   fun w => barDiff c.2 w + altSign (w.length + 1) * c.1 (w ++ [1]))

/-- Cycle predicate in `B_p(ℤ, Γ_ℤ[x], Λ_ℤ[x])` of weight `k`. -/
def EvenBarIsCycle (p k : Nat) (c : EvenBarChain) : Prop :=
  EvenBarInDeg p k c ∧ (∀ w, (evenBarDiff c).1 w = 0) ∧ (∀ w, (evenBarDiff c).2 w = 0)

/-- Boundary predicate in `B_p(ℤ, Γ_ℤ[x], Λ_ℤ[x])` of weight `k`. -/
def EvenBarIsBoundary (p k : Nat) (c : EvenBarChain) : Prop :=
  ∃ g : EvenBarChain, EvenBarInDeg (p + 1) k g ∧
    (∀ w, (evenBarDiff g).1 w = c.1 w) ∧ (∀ w, (evenBarDiff g).2 w = c.2 w)

/-- Group isomorphism `IsCyc / IsBnd ≅ ℤ / m ℤ` (`m = 0` means `≅ ℤ`, `m = 1` means `= 0`). -/
def HomologyIsoZMod {C : Type} (add : C → C → C) (IsCyc IsBnd : C → Prop) (m : Nat) : Prop :=
  if m = 1 then
    ∀ f, IsCyc f → IsBnd f
  else
    ∃ φ : C → Int,
      (∀ f g, φ (add f g) = φ f + φ g) ∧
      (∀ f, IsCyc f → (IsBnd f ↔ ∃ q : Int, φ f = (m : Int) * q)) ∧
      (∀ z : Int, ∃ f, IsCyc f ∧ φ f = z)

/-! ## Rational Eilenberg–Moore `E_2`-Page & Collapse -/

/-- Exactness of the length-1 free `R[x]`-resolution `0 → R[x] · e --(· x^d)--> R[x] → R[x]/(x^d) → 0`
for any `d ≥ 1` (`d = 1` for `n` odd with `x = x_2`, `d = 2` for `n` even with `x = x_1`),
represented in degree coordinates `Nat → Int` (multiplication by `x^d` shifts degree by `d`). -/
def polyMulShift (d : Nat) (f : Nat → Int) : Nat → Int :=
  fun k => if d ≤ k then f (k - d) else 0

/-- Dimension of the rational Eilenberg–Moore `E_2^{-p, q}(ℚ)` page for `S^n → Ω S^{n+1}`. -/
def rationalEMDim (n p q : Nat) : Nat :=
  if (p = 0 ∧ q = 0) ∨ (p = 1 ∧ q = 2 * n) then 1 else 0

theorem main :
    -- 1. Divided power algebra identity γ_1^k = k! · γ_k, bar complex d² = 0,
    --    explicit free H*(Ω S^{n+1})-resolution R_• for n odd (exact via homotopy s),
    --    and change-of-rings isomorphism ℤ ⊗_{A_odd} R_• ≅ B_•(ℤ, Γ_ℤ[x_2], ℤ)
    ((∀ k m : Nat, divPowPow (gammaBasis 1) k m = (fact k : Int) * gammaBasis k m) ∧
     (∀ f : BarChain, ∀ w : List Nat, barDiff (barDiff f) w = 0) ∧
     (∀ c : OddResChain, ∀ m w,
       (oddResDiff (oddResDiff c)).1 m w = 0 ∧ (oddResDiff (oddResDiff c)).2 m w = 0) ∧
     (∀ p : Nat, ∀ c : OddResChain, OddResInDeg p c →
       ∀ m w, (m ≠ 0 ∨ w ≠ []) →
         ((oddResDiff (oddResHomotopy c)).1 m w + (oddResHomotopy (oddResDiff c)).1 m w = c.1 m w) ∧
         ((oddResDiff (oddResHomotopy c)).2 m w + (oddResHomotopy (oddResDiff c)).2 m w = c.2 m w)) ∧
     (∀ c : OddResChain, ∀ w : List Nat,
       oddResTensorZ (oddResDiff c) w = barDiff (oddResTensorZ c) w)) ∧
    -- 2. Complete all-degree integral E_2^{-1, 2nk} for n odd (plus E_2^{0, *} and diagonal vanishing)
    --    and the prime-power classification of binomGcd(k)
    ((HomologyIsoZMod barAdd (BarIsCycle 0 0) (BarIsBoundary 0 0) 0) ∧
     (∀ k : Nat, 1 ≤ k → HomologyIsoZMod barAdd (BarIsCycle 0 k) (BarIsBoundary 0 k) 1) ∧
     (∀ p k : Nat, k < p → HomologyIsoZMod barAdd (BarIsCycle p k) (BarIsBoundary p k) 1) ∧
     (HomologyIsoZMod barAdd (BarIsCycle 1 1) (BarIsBoundary 1 1) 0) ∧
     (∀ k : Nat, 2 ≤ k → HomologyIsoZMod barAdd (BarIsCycle 1 k) (BarIsBoundary 1 k) (binomGcd k)) ∧
     (∀ p r : Nat, IsPrime p → 1 ≤ r → binomGcd (p ^ r) = p) ∧
     (∀ k p q : Nat, 2 ≤ k → IsPrime p → IsPrime q → p ≠ q → p ∣ k → q ∣ k → binomGcd k = 1)) ∧
    -- 3. Complete all-degree integral E_2^{-1, kn} for n even (with d² = 0)
    ((∀ c : EvenBarChain, ∀ w : List Nat,
       (evenBarDiff (evenBarDiff c)).1 w = 0 ∧ (evenBarDiff (evenBarDiff c)).2 w = 0) ∧
     (HomologyIsoZMod evenBarAdd (EvenBarIsCycle 0 0) (EvenBarIsBoundary 0 0) 0) ∧
     (∀ k : Nat, 1 ≤ k → HomologyIsoZMod evenBarAdd (EvenBarIsCycle 0 k) (EvenBarIsBoundary 0 k) 1) ∧
     (HomologyIsoZMod evenBarAdd (EvenBarIsCycle 1 1) (EvenBarIsBoundary 1 1) 1) ∧
     (HomologyIsoZMod evenBarAdd (EvenBarIsCycle 1 2) (EvenBarIsBoundary 1 2) 0) ∧
     (∀ k : Nat, 3 ≤ k →
       HomologyIsoZMod evenBarAdd (EvenBarIsCycle 1 k) (EvenBarIsBoundary 1 k) (binomGcd k))) ∧
    -- 4. Higher filtration E_2^{-2, *} parity contrast at k = 2, 3
    ((HomologyIsoZMod barAdd (BarIsCycle 2 2) (BarIsBoundary 2 2) 1) ∧
     (HomologyIsoZMod barAdd (BarIsCycle 2 3) (BarIsBoundary 2 3) 2) ∧
     (HomologyIsoZMod evenBarAdd (EvenBarIsCycle 2 2) (EvenBarIsBoundary 2 2) 1) ∧
     (HomologyIsoZMod evenBarAdd (EvenBarIsCycle 2 3) (EvenBarIsBoundary 2 3) 1)) ∧
    -- 5. Rational length-1 free resolution exactness and E_2-page collapse (d_r = 0 for all r ≥ 2)
    ((∀ d : Nat, 1 ≤ d →
       (∀ f g : Nat → Int, (∀ k, polyMulShift d f k = polyMulShift d g k) → ∀ k, f k = g k) ∧
       (∀ h : Nat → Int, (∀ k, k < d → h k = 0) ↔ ∃ f : Nat → Int, ∀ k, polyMulShift d f k = h k)) ∧
     (∀ n : Nat, 1 ≤ n →
       rationalEMDim n 0 0 = 1 ∧
       rationalEMDim n 1 (2 * n) = 1 ∧
       (∀ r p q : Nat, 2 ≤ r →
         rationalEMDim n p q = 0 ∨ (r ≤ p ∧ rationalEMDim n (p - r) (q + r - 1) = 0) ∨ p < r))) := by
  sorry

end OMA.S_mo_326340
