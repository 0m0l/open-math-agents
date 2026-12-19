import Mathlib.Init

/-!
MO 331117, Question 2. Blow up the plane at a point X cut out by two
independent linear forms. Its reduced inverse image is the exceptional
divisor E. In the standard presentations of the two Chow rings the
regular embedding formula gives distinct pushforwards,
2[point] for E and [point] for X. This avoids identifying a class
on the open complement with an ambient class as in Question 1.
-/

namespace OMA.S_mo_331117

/-- Finite integer sum over `Fin k`. -/
def finSum : {k : Nat} → (Fin k → Int) → Int
  | 0, _ => 0
  | k + 1, f => finSum (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨k, Nat.lt_succ_self k⟩

/-- Element of the truncated graded Chow ring `A*(ℙⁿ) = ℤ[H]/(Hⁿ⁺¹)`, where component `i`
    is the coefficient of `Hⁱ` (`0 ≤ i ≤ n`). -/
abbrev ChowPn (n : Nat) := Fin (n + 1) → Int

/-- Zero in `A*(ℙⁿ)`. -/
def chowZero (n : Nat) : ChowPn n := fun _ => 0

/-- Unit `1 = [ℙⁿ]` in `A*(ℙⁿ)`. -/
def chowOne (n : Nat) : ChowPn n := fun i => if i.val = 0 then 1 else 0

/-- Hyperplane class `H` in `A*(ℙⁿ)` (valid for `n ≥ 1`). -/
def chowH (n : Nat) : ChowPn n := fun i => if i.val = 1 then 1 else 0

/-- Addition in `A*(ℙⁿ)`. -/
def chowAdd {n : Nat} (a b : ChowPn n) : ChowPn n := fun i => a i + b i

/-- Negation in `A*(ℙⁿ)`. -/
def chowNeg {n : Nat} (a : ChowPn n) : ChowPn n := fun i => -a i

/-- Subtraction in `A*(ℙⁿ)`. -/
def chowSub {n : Nat} (a b : ChowPn n) : ChowPn n := fun i => a i - b i

/-- Scalar multiplication by `c : ℤ` in `A*(ℙⁿ)`. -/
def chowSmul {n : Nat} (c : Int) (a : ChowPn n) : ChowPn n := fun i => c * a i

/-- Truncated Cauchy product in `A*(ℙⁿ) = ℤ[H]/(Hⁿ⁺¹)`:
    `(a * b)_k = ∑_{j=0}^{k} a_j * b_{k - j}`. -/
def chowMul {n : Nat} (a b : ChowPn n) : ChowPn n :=
  fun k => finSum (fun j : Fin (k.val + 1) =>
    a ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt k.isLt)⟩ *
    b ⟨k.val - j.val, by omega⟩)

/-- Natural-number power in `A*(ℙⁿ)`. -/
def chowPow {n : Nat} (a : ChowPn n) : Nat → ChowPn n
  | 0 => chowOne n
  | m + 1 => chowMul (chowPow a m) a

/-- Truncated geometric-series inverse `(1 + a)⁻¹ = ∑_{m=0}^{n} (-a)ᵐ` in `A*(ℙⁿ)`
    (exact inverse whenever `a ⟨0, _⟩ = 0`). -/
def chowInvOnePlus {n : Nat} (a : ChowPn n) : ChowPn n :=
  fun k => finSum (fun m : Fin (n + 1) => chowPow (chowNeg a) m.val k)

/-- Total Chern class `c(Tℙⁿ) = (1 + H)ⁿ⁺¹` of projective space `ℙⁿ` via the Euler sequence. -/
def chernTPn (n : Nat) : ChowPn n :=
  chowPow (chowAdd (chowOne n) (chowH n)) (n + 1)

/-- Pushed-forward Chern–Fulton class `j_* c_F(X_d) = c(Tℙⁿ) · (1 + dH)⁻¹ · dH` of a degree-`d`
    hypersurface (Cartier divisor) `X_d ⊂ ℙⁿ`. -/
def chernFultonHypersurface (n : Nat) (d : Int) : ChowPn n :=
  let D := chowSmul d (chowH n)
  chowMul (chowMul (chernTPn n) (chowInvOnePlus D)) D

/-- Class of a point `c · [pt] = c · H²` in `A*(ℙ²)`. -/
def ptClassP2 (c : Int) : ChowPn 2 :=
  fun i => if i.val = 2 then c else 0

/-- Element of the Chow ring `A*(Bl_p(ℙ²))` of the blow-up of `ℙ²` at a point `p`:
    `c0 · [Bl_p(ℙ²)] + cH · H + cE · E + cpt · [pt]`,
    with intersection relations `H² = [pt]`, `H · E = 0`, `E² = -[pt]`. -/
structure ChowBlP2 where
  c0 : Int
  cH : Int
  cE : Int
  cpt : Int

/-- Zero in `A*(Bl_p(ℙ²))`. -/
def blZero : ChowBlP2 := ⟨0, 0, 0, 0⟩

/-- Unit `1 = [Bl_p(ℙ²)]` in `A*(Bl_p(ℙ²))`. -/
def blOne : ChowBlP2 := ⟨1, 0, 0, 0⟩

/-- Exceptional divisor class `E` in `A*(Bl_p(ℙ²))`. -/
def blE : ChowBlP2 := ⟨0, 0, 1, 0⟩

/-- Addition in `A*(Bl_p(ℙ²))`. -/
def blAdd (x y : ChowBlP2) : ChowBlP2 :=
  ⟨x.c0 + y.c0, x.cH + y.cH, x.cE + y.cE, x.cpt + y.cpt⟩

/-- Negation in `A*(Bl_p(ℙ²))`. -/
def blNeg (x : ChowBlP2) : ChowBlP2 :=
  ⟨-x.c0, -x.cH, -x.cE, -x.cpt⟩

/-- Subtraction in `A*(Bl_p(ℙ²))`. -/
def blSub (x y : ChowBlP2) : ChowBlP2 :=
  ⟨x.c0 - y.c0, x.cH - y.cH, x.cE - y.cE, x.cpt - y.cpt⟩

/-- Intersection product in `A*(Bl_p(ℙ²))` using `H² = [pt]`, `H·E = 0`, `E² = -[pt]`. -/
def blMul (x y : ChowBlP2) : ChowBlP2 :=
  ⟨x.c0 * y.c0,
   x.c0 * y.cH + x.cH * y.c0,
   x.c0 * y.cE + x.cE * y.c0,
   x.c0 * y.cpt + x.cpt * y.c0 + x.cH * y.cH - x.cE * y.cE⟩

/-- Exact inverse `(1 + a)⁻¹ = 1 - a + a²` in `A*(Bl_p(ℙ²))` for any nilpotent class `a`
    with `a.c0 = 0`. -/
def blInvOnePlus (a : ChowBlP2) : ChowBlP2 :=
  blAdd (blSub blOne a) (blMul a a)

/-- Total Chern class `c(T Bl_p(ℙ²)) = 1 + 3H - E + 4[pt]` of `Bl_p(ℙ²)`. -/
def chernTBlP2 : ChowBlP2 := ⟨1, 3, -1, 4⟩

/-- Pushed-forward Chern–Fulton class `j_* c_F(D) = c(T Bl_p(ℙ²)) · (1 + D)⁻¹ · D` of any
    divisor `D` (`D.c0 = 0`) on `Bl_p(ℙ²)`. -/
def chernFultonDivBlP2 (D : ChowBlP2) : ChowBlP2 :=
  blMul (blMul chernTBlP2 (blInvOnePlus D)) D

/-- Reduced total transform divisor `X' = (π⁻¹(X))_red = X̃ + E` of class `d H - (r - 1) E`
    for a plane curve `X ⊂ ℙ²` of degree `d` with multiplicity `r` at `p`. -/
def reducedTotalTransform (d r : Int) : ChowBlP2 := ⟨0, d, -(r - 1), 0⟩

/-- Proper push-forward `π_* : A*(Bl_p(ℙ²)) → A*(ℙ²)` (`[Bl] ↦ [ℙ²]`, `H ↦ H`, `E ↦ 0`,
    `[pt] ↦ [pt]`). -/
def blPushforward (x : ChowBlP2) : ChowPn 2 :=
  fun i =>
    match i.val with
    | 0 => x.c0
    | 1 => x.cH
    | _ => x.cpt

/-- Pullback `π* : A*(ℙ²) → A*(Bl_p(ℙ²))` (`c0 + c1 H + c2 H² ↦ c0 + c1 H + 0·E + c2 [pt]`). -/
def blPullback (a : ChowPn 2) : ChowBlP2 :=
  ⟨a ⟨0, by decide⟩, a ⟨1, by decide⟩, 0, a ⟨2, by decide⟩⟩

/-- A transverse pair of hyperplanes in P² has normal bundle
O(1) ⊕ O(1) restricted to its intersection. -/
def chernFultonPoint : ChowPn 2 :=
  let H := chowH 2
  let inverse := chowInvOnePlus H
  chowMul (chowMul (chernTPn 2) (chowMul inverse inverse)) (chowMul H H)

theorem main :
    -- Pillar 1: Commutative ring A*(P^n), nilpotent inversion, and exact Chern-Fulton formulas
    (∀ (n : Nat) (a b c : ChowPn n),
      chowAdd (chowAdd a b) c = chowAdd a (chowAdd b c) ∧
      chowAdd a b = chowAdd b a ∧
      chowAdd (chowZero n) a = a ∧
      chowAdd (chowNeg a) a = chowZero n ∧
      chowMul (chowMul a b) c = chowMul a (chowMul b c) ∧
      chowMul a b = chowMul b a ∧
      chowMul (chowOne n) a = a ∧
      chowMul a (chowAdd b c) = chowAdd (chowMul a b) (chowMul a c) ∧
      (a ⟨0, Nat.succ_pos n⟩ = 0 →
        chowMul (chowAdd (chowOne n) a) (chowInvOnePlus a) = chowOne n)) ∧
    (∀ d : Int,
      chernFultonHypersurface 2 d ⟨0, by decide⟩ = 0 ∧
      chernFultonHypersurface 2 d ⟨1, by decide⟩ = d ∧
      chernFultonHypersurface 2 d ⟨2, by decide⟩ = d * (3 - d) ∧
      chernFultonHypersurface 3 d ⟨0, by decide⟩ = 0 ∧
      chernFultonHypersurface 3 d ⟨1, by decide⟩ = d ∧
      chernFultonHypersurface 3 d ⟨2, by decide⟩ = d * (4 - d) ∧
      chernFultonHypersurface 3 d ⟨3, by decide⟩ = d * (d * d - 4 * d + 6)) ∧
    (chernFultonPoint = ptClassP2 1 ∧
      blPushforward (chernFultonDivBlP2 blE) ≠ chernFultonPoint) ∧
    -- Pillar 3: Chow ring A*(Bl_p(P^2)), pullback, push-forward & projection formula
    (∀ (x y z : ChowBlP2) (a b : ChowPn 2),
      blAdd (blAdd x y) z = blAdd x (blAdd y z) ∧
      blAdd x y = blAdd y x ∧
      blAdd blZero x = x ∧
      blAdd (blNeg x) x = blZero ∧
      blMul (blMul x y) z = blMul x (blMul y z) ∧
      blMul x y = blMul y x ∧
      blMul blOne x = x ∧
      blMul x (blAdd y z) = blAdd (blMul x y) (blMul x z) ∧
      (x.c0 = 0 → blMul (blAdd blOne x) (blInvOnePlus x) = blOne) ∧
      blPullback (chowAdd a b) = blAdd (blPullback a) (blPullback b) ∧
      blPullback (chowMul a b) = blMul (blPullback a) (blPullback b) ∧
      blPushforward (blAdd x y) = chowAdd (blPushforward x) (blPushforward y) ∧
      blPushforward (blMul (blPullback a) x) = chowMul a (blPushforward x)) ∧
    -- Pillar 4: Question 2 (NO — smooth point blow-up, general (d,r) curve blow-up & open complement)
    (chernFultonDivBlP2 blE = ⟨0, 0, 1, 2⟩ ∧
      blPushforward (chernFultonDivBlP2 blE) = ptClassP2 2 ∧
      blPushforward (chernFultonDivBlP2 blE) ≠ ptClassP2 1) ∧
    (∀ (d r : Int),
      chowSub (blPushforward (chernFultonDivBlP2 (reducedTotalTransform d r)))
        (chernFultonHypersurface 2 d) = ptClassP2 ((r - 1) * (r - 2)) ∧
      (blPushforward (chernFultonDivBlP2 (reducedTotalTransform d r)) =
        chernFultonHypersurface 2 d ↔ r = 1 ∨ r = 2) ∧
      (3 ≤ r →
        blPushforward (chernFultonDivBlP2 (reducedTotalTransform d r)) ≠
          chernFultonHypersurface 2 d) ∧
      chowSub
        (blPushforward (blSub chernTBlP2 (chernFultonDivBlP2 (reducedTotalTransform d r))))
        (chowSub (chernTPn 2) (chernFultonHypersurface 2 d)) =
        ptClassP2 (1 - (r - 1) * (r - 2)) ∧
      blPushforward (blSub chernTBlP2 (chernFultonDivBlP2 (reducedTotalTransform d r))) ≠
        chowSub (chernTPn 2) (chernFultonHypersurface 2 d)) := by
  sorry

end OMA.S_mo_331117
