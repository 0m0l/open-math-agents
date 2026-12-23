import Mathlib.Logic.Basic

namespace OMA.S_mo_210945

/-!
# Thom and Euler Classes of Tensor Products and Symmetric Squares (MO 210945)

Given oriented real vector bundles `xi` and `eta` over a CW-complex `B`, can
the integral Thom class of `xi (x) eta` or `Sym^2(xi)` be expressed solely in
terms of the integral Thom classes of `xi` and `eta`?

Pulling back the integral Thom class `u(V) in H^r(E(V), E(V) \ B; Z)` along the
zero section `B -> E(V)` yields the integral Euler class `e(V) in H^r(B; Z)`.
Even for split even-rank oriented bundles (direct sums of oriented rank-2 real
bundles, i.e., complex line bundles, where the splitting principle applies with
oriented summands and every summand admits an integral Thom/Euler class), we
characterize exactly when the Euler class of a tensor product or symmetric
square is determined by the Euler classes of the factors:

1. **Orientability (`w_1`)**: If `w_1(xi) = 0` and `w_1(eta) = 0`, then
   `w_1(xi (x) eta) = rk(eta) w_1(xi) + rk(xi) w_1(eta) = 0` and
   `w_1(Sym^2 xi) = (rk(xi) + 1) w_1(xi) = 0`, so both `xi (x) eta` and
   `Sym^2 xi` are orientable and admit integral Thom classes.
2. **Lowest-rank positive cases**: For a single oriented rank-2 bundle (complex
   line bundle) `L_x` and `L_y`, the Euler classes of `L_x (x)_R L_y`,
   `L_x (x)_C L_y`, and `Sym^2_C(L_x)` are functions of `e(L_x)` and `e(L_y)`.
3. **Real symmetric square**: For any split oriented bundle `xi` of positive
   even rank, `Sym^2_R(xi)` contains a trivial real line summand (corresponding
   to a Riemannian metric), so `e(Sym^2_R(xi)) = 0` identically.
4. **Higher-rank impossibility**: For every `m >= 2` and `n >= 1`, neither
   `e(xi (x)_R eta)` nor `e(xi (x)_C eta)` is a function of `(e(xi), e(eta))`
   alone on split oriented bundles of complex ranks `m` and `n`; and for every
   `m >= 2`, `e(Sym^2_C(xi))` is not a function of `e(xi)` alone (for `m = 2`,
   `e(Sym^2_C(xi)) = 4 * e(xi) * c_1(xi)` depends nontrivially on `c_1(xi)`).
-/

/-- First Stiefel-Whitney class `w_1(xi (x) eta) = s * w_1(xi) + r * w_1(eta) (mod 2)`
    for vector bundles of ranks `r, s` with `w_1` values in `Z/2Z` (encoded as `Bool`). -/
def w1Tensor (r s : Nat) (w₁ w₂ : Bool) : Bool :=
  xor (decide (s % 2 = 1) && w₁) (decide (r % 2 = 1) && w₂)

/-- First Stiefel-Whitney class `w_1(Sym^2 xi) = (r + 1) * w_1(xi) (mod 2)`
    for a vector bundle of rank `r` with `w_1` value in `Z/2Z`. -/
def w1Sym2 (r : Nat) (w₁ : Bool) : Bool :=
  decide ((r + 1) % 2 = 1) && w₁

/-- Product of a list of integers (empty product is `1`). -/
def listProd : List Int → Int
  | [] => 1
  | x :: xs => x * listProd xs

/-- Integral Euler class of a split oriented bundle `L_{x_1} (+) ... (+) L_{x_m}`
    (represented by its list of degree-2 Euler/Chern roots `x_i in Z`). -/
def eulerClass (xs : List Int) : Int :=
  listProd xs

/-- First Chern class `c_1 = x_1 + ... + x_m` of a split complex bundle. -/
def c1 : List Int → Int
  | [] => 0
  | x :: xs => x + c1 xs

/-- Summand Euler classes of the real tensor product
    `(L_{x_1} (+) ... (+) L_{x_m}) (x)_R (L_{y_1} (+) ... (+) L_{y_n})`,
    where `e(L_x (x)_R L_y) = y^2 - x^2`. -/
def realTensorSummands : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, ys => (ys.map (fun y => y * y - x * x)) ++ realTensorSummands xs ys

/-- Integral Euler class of the real tensor product `xi (x)_R eta`. -/
def eulerRealTensor (xs ys : List Int) : Int :=
  listProd (realTensorSummands xs ys)

/-- Summand Euler classes of the complex tensor product
    `(L_{x_1} (+) ... (+) L_{x_m}) (x)_C (L_{y_1} (+) ... (+) L_{y_n})`,
    where `e(L_x (x)_C L_y) = x + y`. -/
def complexTensorSummands : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, ys => (ys.map (fun y => x + y)) ++ complexTensorSummands xs ys

/-- Integral Euler class of the complex tensor product `xi (x)_C eta`. -/
def eulerComplexTensor (xs ys : List Int) : Int :=
  listProd (complexTensorSummands xs ys)

/-- Summand Euler classes of the complex symmetric square `Sym^2_C(xi)`:
    for `xi = L_x (+) xi'`, `Sym^2_C(xi) = L_{2x} (+) (L_x (x)_C xi') (+) Sym^2_C(xi')`. -/
def complexSym2Summands : List Int → List Int
  | [] => []
  | x :: xs => (2 * x) :: (xs.map (fun y => x + y)) ++ complexSym2Summands xs

/-- Integral Euler class of the complex symmetric square `Sym^2_C(xi)`. -/
def eulerComplexSym2 (xs : List Int) : Int :=
  listProd (complexSym2Summands xs)

/-- Summand Euler classes of the real symmetric square `Sym^2_R(xi)`:
    for `xi = L_x (+) xi'`, `Sym^2_R(L_x) = R (+) L_{2x}` contributes the trivial
    real line summand (Euler class `0`) and `L_{2x}` (Euler class `2x`), together
    with `L_x (x)_R xi'` and `Sym^2_R(xi')`. -/
def realSym2Summands : List Int → List Int
  | [] => []
  | x :: xs => 0 :: (2 * x) :: (xs.map (fun y => y * y - x * x)) ++ realSym2Summands xs

/-- Integral Euler class of the real symmetric square `Sym^2_R(xi)`. -/
def eulerRealSym2 (xs : List Int) : Int :=
  listProd (realSym2Summands xs)

/-- Main theorem for MO 210945:
    (1) Oriented bundles yield orientable tensor products and symmetric squares.
    (2) In the lowest rank (`m = n = 1`), `e(xi (x)_R eta)`, `e(xi (x)_C eta)`,
        and `e(Sym^2_C(xi))` are expressible as functions of `e(xi)` and `e(eta)`.
    (3) For any positive even rank, `e(Sym^2_R(xi)) = 0` identically.
    (4) For `m = 2`, `e(Sym^2_C(xi)) = 4 * e(xi) * c_1(xi)`.
    (5) For every `m >= 2` and `n >= 1`, neither `e(xi (x)_R eta)` nor
        `e(xi (x)_C eta)` is a function of `(e(xi), e(eta))`, and for every
        `m >= 2`, `e(Sym^2_C(xi))` is not a function of `e(xi)`. -/
theorem main :
    (∀ r s : Nat, w1Tensor r s false false = false ∧ w1Sym2 r false = false) ∧
    (∃ f : Int → Int → Int, ∀ x y : Int,
        eulerRealTensor [x] [y] = f (eulerClass [x]) (eulerClass [y])) ∧
    (∃ f : Int → Int → Int, ∀ x y : Int,
        eulerComplexTensor [x] [y] = f (eulerClass [x]) (eulerClass [y])) ∧
    (∃ f : Int → Int, ∀ x : Int,
        eulerComplexSym2 [x] = f (eulerClass [x])) ∧
    (∀ xs : List Int, xs ≠ [] → eulerRealSym2 xs = 0) ∧
    (∀ x₁ x₂ : Int,
        eulerComplexSym2 [x₁, x₂] = 4 * eulerClass [x₁, x₂] * c1 [x₁, x₂]) ∧
    (∀ m n : Nat, m ≥ 2 → n ≥ 1 →
        ¬ ∃ f : Int → Int → Int, ∀ xs ys : List Int,
            xs.length = m → ys.length = n →
            eulerRealTensor xs ys = f (eulerClass xs) (eulerClass ys)) ∧
    (∀ m n : Nat, m ≥ 2 → n ≥ 1 →
        ¬ ∃ f : Int → Int → Int, ∀ xs ys : List Int,
            xs.length = m → ys.length = n →
            eulerComplexTensor xs ys = f (eulerClass xs) (eulerClass ys)) ∧
    (∀ m : Nat, m ≥ 2 →
        ¬ ∃ f : Int → Int, ∀ xs : List Int,
            xs.length = m →
            eulerComplexSym2 xs = f (eulerClass xs)) := by
  sorry

end OMA.S_mo_210945
