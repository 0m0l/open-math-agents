import Mathlib.Init

/-!
# Basepoint-Freeness of $|2K + 2D + 2D'|$ and Fiber Membership on Minimal Surfaces ($p_g = 0, K^2 = 0$)
(MathOverflow 287146)

Question (MathOverflow 287146):
In Mumford's paper on surfaces in characteristic `p` (and Bădescu's *Algebraic Surfaces*, p. 96),
given a smooth projective surface `F` with `p_g(F) = 0`, `K_F^2 = 0`, `K_F` nef, and two disjoint
indecomposable curves of canonical type `D, D'`, one considers `Δ = 2K + 2D + 2D'` and shows that
`dim φ_{|Δ|}(F) = 1`. Why is `φ_{|Δ|}` actually a **morphism** (defined everywhere, no base
points), and why does `D · Δ = 0` imply that `D` is a fiber of the resulting pencil?

Mathematical Answer (First-Principles Surface Intersection Theory & Constructive Zariski's Lemma):
1. **Nefness & Vanishing Self-Intersection of `Δ = 2K + 2D + 2D'`**:
   - Since `K` is nef with `K^2 = 0`, and `D, D'` are disjoint (`D · D' = 0`) curves of canonical
     type (`D^2 = K · D = 0`, `D'^2 = K · D' = 0`, and `D, D'` nef), `Δ = 2K + 2D + 2D'` is nef
     with `Δ^2 = 0` and `Δ · D = 0`, `Δ · D' = 0`.
2. **Basepoint-Freeness of the Moving Part `|M|`**:
   - Decomposing `|Δ| = |M| + Φ` into its moving part `M` (nef, no fixed components) and fixed part
     `Φ ≥ 0`, blowing up any base points of `|M|` with multiplicities `m₁, ..., m_r ≥ 1` gives
     `M^2 = M̃^2 + ∑ m_i^2`, where `M̃^2 = 0` because `dim φ_{|M|}(F) = 1`.
   - From `Δ = M + Φ` nef (`Δ · Φ ≥ 0`) and `M` nef (`M · Φ ≥ 0`), we obtain
     `0 = Δ^2 = M^2 + M · Φ + Δ · Φ ≥ M^2 ≥ ∑ m_i^2 ≥ 0`.
   - Hence `m_i = 0` for all `i` (`|M|` has **no base points**, so `φ_{|Δ|} = φ_{|M|}` is a
     morphism!), `M^2 = 0`, `Δ · Φ = M · Φ = 0`, and `Φ^2 = 0`.
   - Moreover, since `D · Δ = 0` with `M` nef (`D · M ≥ 0`) and `D · Φ ≥ 0` (when `D ⊄ Supp(Φ)`),
     we get `D · M = 0`, so `φ_{|M|}(D)` is a point (`D` lies in a fiber of the pencil).
3. **Constructive Zariski's Lemma & Verticality**:
   - For any connected fiber `F₀ = ∑_{i=1}^n a_i C_i` (`a_i > 0`, `F₀ · C_i = 0`) with symmetric
     non-negative off-diagonal intersections `w_{ij} = C_i · C_j ≥ 0` (`i ≠ j`), clearing
     denominators via `P = ∏_k a_k` and `u_i = (∏_{k ≠ i} a_k) z_i` yields the exact identity
     `2 P^2 Z^2 = - ∑_{i,j} w_{ij} a_i a_j (u_i - u_j)^2 ≤ 0`.
   - Thus `Z^2 ≤ 0` for every divisor `Z` supported on `F₀`, and if `Z^2 = 0` on a connected
     component (`w_{ij} > 0` along edges), then `a_j z_i = a_i z_j` for all `i, j` (`Z` is a
     rational multiple of `F₀`). In particular, `Φ^2 = 0` forces any fixed component to be a
     vertical fiber multiple, and `φ_{|Δ|} = φ_{|M|}` is a morphism onto a smooth curve with `D`
     as a fiber.
-/

namespace OMA.S_mo_287146

/-! ### Part 1: Surface Divisor Intersection Ring & Nefness of `Δ = 2K + 2D + 2D'` -/

/-- Abstract intersection pairing on divisors of a smooth projective surface. -/
structure SurfaceDivisorRing where
  Div : Type
  Curve : Type
  zero : Div
  add : Div → Div → Div
  neg : Div → Div
  smul : Int → Div → Div
  curveToDiv : Curve → Div
  intPair : Div → Div → Int
  int_symm : ∀ a b, intPair a b = intPair b a
  int_zero_left : ∀ b, intPair zero b = 0
  int_add_left : ∀ a₁ a₂ b, intPair (add a₁ a₂) b = intPair a₁ b + intPair a₂ b
  int_neg_left : ∀ a b, intPair (neg a) b = -(intPair a b)
  int_smul_left : ∀ k a b, intPair (smul k a) b = k * intPair a b

/-- A divisor `d` is nef if `d · C ≥ 0` for every irreducible curve `C`. -/
def IsNef (S : SurfaceDivisorRing) (d : S.Div) : Prop :=
  ∀ c : S.Curve, 0 ≤ S.intPair d (S.curveToDiv c)

/-- Hypotheses for Mumford–Bădescu's Step (II): `K` nef with `K^2 = 0`, and `D, D'` disjoint
nef divisors of canonical type (`D^2 = K · D = 0`, `D'^2 = K · D' = 0`, `D · D' = 0`). -/
structure CanonicalTypeSetup (S : SurfaceDivisorRing) where
  K : S.Div
  D : S.Div
  D' : S.Div
  K_nef : IsNef S K
  D_nef : IsNef S D
  D'_nef : IsNef S D'
  K_sq : S.intPair K K = 0
  D_sq : S.intPair D D = 0
  D'_sq : S.intPair D' D' = 0
  K_D : S.intPair K D = 0
  K_D' : S.intPair K D' = 0
  D_D' : S.intPair D D' = 0

/-- The divisor `Δ = 2K + 2D + 2D'`. -/
def deltaDiv (S : SurfaceDivisorRing) (C : CanonicalTypeSetup S) : S.Div :=
  S.smul 2 (S.add C.K (S.add C.D C.D'))

/-! ### Part 2: Moving/Fixed Decomposition `Δ = M + Φ` & Basepoint-Freeness -/

/-- Sum of squares of basepoint multiplicities `∑ m_i^2`. -/
def sumSq : List Nat → Int
  | [] => 0
  | m :: ms => (m : Int) * (m : Int) + sumSq ms

/-- Data of the moving/fixed decomposition `|Δ| = |M| + Φ` and basepoint resolution `M^2 = M̃^2 + ∑ m_i^2`. -/
structure MovingFixedDecomp (S : SurfaceDivisorRing) where
  Delta : S.Div
  M : S.Div
  Phi : S.Div
  MtildeSq : Int
  mults : List Nat
  delta_eq : ∀ x, S.intPair Delta x = S.intPair M x + S.intPair Phi x
  delta_nef_Phi : 0 ≤ S.intPair Delta Phi
  M_nef_Phi : 0 ≤ S.intPair M Phi
  delta_sq_zero : S.intPair Delta Delta = 0
  mtilde_sq_zero : MtildeSq = 0
  blowup_formula : S.intPair M M = MtildeSq + sumSq mults

/-! ### Part 3: Constructive Zariski's Lemma for Connected Fibers -/

/-- Sum over `Fin n`. -/
def finSum {n : Nat} (f : Fin n → Int) : Int :=
  match n with
  | 0 => 0
  | m + 1 => finSum (fun i : Fin m => f i.castSucc) + f (Fin.last m)

/-- Product over `Fin n` of positive multiplicities `a : Fin n → Nat`. -/
def finProd {n : Nat} (a : Fin n → Nat) : Int :=
  match n with
  | 0 => 1
  | m + 1 => finProd (fun i : Fin m => a i.castSucc) * (a (Fin.last m) : Int)

/-- Product of `a k` over all `k ≠ i`. -/
def prodExcept {n : Nat} (a : Fin n → Nat) (i : Fin n) : Int :=
  match n with
  | 0 => Fin.elim0 i
  | m + 1 =>
    if hi : i.val < m then
      prodExcept (fun j : Fin m => a j.castSucc) ⟨i.val, hi⟩ * (a (Fin.last m) : Int)
    else
      finProd (fun j : Fin m => a j.castSucc)

/-- Self-intersection `Z^2 = ∑_i ∑_j w_{ij} z_i z_j` of a divisor `Z = ∑ z_i C_i` supported on a fiber. -/
def fibSelf {n : Nat} (w : Fin n → Fin n → Int) (z : Fin n → Int) : Int :=
  finSum (fun i => finSum (fun j => w i j * z i * z j))

/-- Scaled Zariski energy `∑_i ∑_j w_{ij} a_i a_j (u_i - u_j)^2` where `u_i = (∏_{k ≠ i} a_k) z_i`. -/
def fibEnergy {n : Nat} (w : Fin n → Fin n → Int) (a : Fin n → Nat) (z : Fin n → Int) : Int :=
  finSum (fun i => finSum (fun j =>
    w i j * (a i : Int) * (a j : Int) *
      (prodExcept a i * z i - prodExcept a j * z j) *
      (prodExcept a i * z i - prodExcept a j * z j)))

/--
**Main Theorem (MathOverflow 287146 — Basepoint-Freeness of `|2K + 2D + 2D'|` & Zariski's Lemma)**:
1. **Nefness & Self-Intersection of `Δ = 2K + 2D + 2D'`**:
   - `Δ` is nef (`IsNef S (deltaDiv S C)`), `Δ^2 = 0`, `Δ · D = 0`, and `Δ · D' = 0`.
2. **Basepoint-Freeness of `|M|` & Fiber Contraction**:
   - For any `Dmf : MovingFixedDecomp S`, `M^2 = 0`, `Δ · Φ = 0`, `M · Φ = 0`, `Φ^2 = 0`, and
     every basepoint multiplicity vanishes (`∀ m ∈ Dmf.mults, m = 0`), so `φ_{|Δ|} = φ_{|M|}`
     is a globally defined **morphism**.
   - Moreover, for any curve/divisor `D` with `D · Δ = 0`, `0 ≤ D · M`, and `0 ≤ D · Φ`, we have
     `D · M = 0` (`D` is contracted to a point by `φ_{|M|}`).
3. **Constructive Zariski's Lemma**:
   - For any fiber intersection matrix `w` (`w i j = w j i`, `0 ≤ w i j` for `i ≠ j`), positive
     multiplicities `a` (`∀ i, 0 < a i`), and fiber condition `∀ i, ∑_j w i j * a j = 0`:
     (a) Exact identity `2 * (finProd a) * (finProd a) * fibSelf w z = -(fibEnergy w a z)`;
     (b) Non-positivity `fibSelf w z ≤ 0`;
     (c) Equality characterization: if `fibSelf w z = 0`, then for every adjacent pair `(i, j)`
         with `0 < w i j`, `a j * z i = a i * z j` (`Z` is proportional to the fiber `F₀`).
-/
theorem main :
    -- Part 1: Nefness and self-intersection of Δ = 2K + 2D + 2D'
    (∀ (S : SurfaceDivisorRing) (C : CanonicalTypeSetup S),
      IsNef S (deltaDiv S C) ∧
      S.intPair (deltaDiv S C) (deltaDiv S C) = 0 ∧
      S.intPair (deltaDiv S C) C.D = 0 ∧
      S.intPair (deltaDiv S C) C.D' = 0) ∧
    -- Part 2: Basepoint-freeness of |M|, Φ^2 = 0, and contraction of D
    (∀ (S : SurfaceDivisorRing) (Dmf : MovingFixedDecomp S),
      S.intPair Dmf.M Dmf.M = 0 ∧
      S.intPair Dmf.Delta Dmf.Phi = 0 ∧
      S.intPair Dmf.M Dmf.Phi = 0 ∧
      S.intPair Dmf.Phi Dmf.Phi = 0 ∧
      (∀ m ∈ Dmf.mults, m = 0) ∧
      (∀ D : S.Div,
        S.intPair D Dmf.Delta = 0 →
        0 ≤ S.intPair D Dmf.M →
        0 ≤ S.intPair D Dmf.Phi →
        S.intPair D Dmf.M = 0)) ∧
    -- Part 3: Constructive Zariski's Lemma
    (∀ (n : Nat) (w : Fin n → Fin n → Int) (a : Fin n → Nat) (z : Fin n → Int),
      (∀ i j, w i j = w j i) →
      (∀ i j, i ≠ j → 0 ≤ w i j) →
      (∀ i, 0 < a i) →
      (∀ i, finSum (fun j => w i j * (a j : Int)) = 0) →
      2 * finProd a * finProd a * fibSelf w z = -(fibEnergy w a z) ∧
      fibSelf w z ≤ 0 ∧
      (fibSelf w z = 0 → ∀ i j, i ≠ j → 0 < w i j →
        (a j : Int) * z i = (a i : Int) * z j)) := by
  sorry

end OMA.S_mo_287146
