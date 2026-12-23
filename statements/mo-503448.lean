import Mathlib.Data.Int.Basic

/-!
# Killing the Idempotent Algebra A⟨1/f⟩ vs. Algebraic f-Adic Completion

Source: https://mathoverflow.net/questions/503448

For a base ring A = ℤ[1/p][f] (with p ≥ 2), killing the algebraic idempotent
localization A[1/f] yields the formal f-adic completion A^∧_f = ℤ[1/p][[f]],
characterized via the shift operator S_f(y)_n = y_n - f · y_{n+1} (representing
RHom_A(A[1/f], M) via the standard 2-term resolution of A[1/f]).
Killing the completed/Tate localization A⟨1/f⟩ (bounded f-divisible sequences)
instead yields the strictly smaller open-disk analytic ring 𝒪({|f| < 1}) of
formal power series ∑ c_n f^n whose p-adic valuation satisfies k · v_p(c_n) + n → ∞
for every k ≥ 1. We formalize:
1. Ring-law compatibility and ultrametric valuation properties on ℤ[1/p] and
   formal power series A^∧_f = ℤ[1/p][[f]].
2. Closure of both the Tate algebra A⟨f⟩ (closed disk {|f| ≤ 1}) and the
   open-disk analytic algebra 𝒪({|f| < 1}) under addition, negation, and
   Cauchy multiplication.
3. The strict containment hierarchy A ⊊ A⟨f⟩ ⊊ 𝒪({|f| < 1}) ⊊ A^∧_f.
4. Derived f-completeness of A^∧_f (bijectivity of S_f up to ℤ[1/p]-equivalence)
   and bounded orthogonality of 𝒪({|f| < 1}) to A⟨1/f⟩ (bijectivity of S_f on
   uniformly bounded open-disk sequences), contrasted with nontrivial bounded
   kernel of S_f on the Laurent localization A[1/f] ⊂ A⟨1/f⟩.
-/

namespace OMA.S_mo_503448

/-- An element `(a, e)` representing `a / p^e ∈ ℤ[1/p]`. -/
abbrev ZP := Int × Nat

/-- Zero in `ℤ[1/p]`. -/
def zpZero : ZP := (0, 0)

/-- Exact equality of represented elements in `ℤ[1/p]`: `a₁ * p^{e₂} = a₂ * p^{e₁}`. -/
def zpEq (p : Nat) (x y : ZP) : Prop :=
  x.1 * ((p ^ y.2 : Nat) : Int) = y.1 * ((p ^ x.2 : Nat) : Int)

/-- Addition on `ℤ[1/p]`. -/
def zpAdd (p : Nat) (x y : ZP) : ZP :=
  (x.1 * ((p ^ y.2 : Nat) : Int) + y.1 * ((p ^ x.2 : Nat) : Int), x.2 + y.2)

/-- Negation on `ℤ[1/p]`. -/
def zpNeg (x : ZP) : ZP := (-x.1, x.2)

/-- Subtraction on `ℤ[1/p]`. -/
def zpSub (p : Nat) (x y : ZP) : ZP := zpAdd p x (zpNeg y)

/-- Multiplication on `ℤ[1/p]`. -/
def zpMul (x y : ZP) : ZP := (x.1 * y.1, x.2 + y.2)

/-- `v_p(x) ≥ v` for `x = a / p^e ∈ ℤ[1/p]`, meaning `a = 0` or `p^m ∣ a` for some `m ≥ v + e`. -/
def PadicValGe (p : Nat) (x : ZP) (v : Int) : Prop :=
  x.1 = 0 ∨ ∃ m : Nat, v + (x.2 : Int) ≤ (m : Int) ∧ ((p ^ m : Nat) : Int) ∣ x.1

/-- Formal power series in `f` over `ℤ[1/p]`, representing `A^∧_f = ℤ[1/p][[f]]`. -/
abbrev FSeries := Nat → ZP

/-- Coefficientwise equivalence of formal power series over `ℤ[1/p]`. -/
def fsEq (p : Nat) (F G : FSeries) : Prop :=
  ∀ n : Nat, zpEq p (F n) (G n)

/-- Coefficientwise addition of formal power series. -/
def fsAdd (p : Nat) (F G : FSeries) : FSeries :=
  fun n => zpAdd p (F n) (G n)

/-- Coefficientwise negation of formal power series. -/
def fsNeg (F : FSeries) : FSeries :=
  fun n => zpNeg (F n)

/-- Finite sum of `k` terms `g 0 + ... + g (k - 1)` in `ℤ[1/p]`. -/
def zpSum (p : Nat) (g : Nat → ZP) : Nat → ZP
  | 0 => zpZero
  | n + 1 => zpAdd p (zpSum p g n) (g n)

/-- Cauchy product of formal power series over `ℤ[1/p]`. -/
def fsMul (p : Nat) (F G : FSeries) : FSeries :=
  fun n => zpSum p (fun i => zpMul (F i) (G (n - i))) (n + 1)

/-- Multiplication by the indeterminate `f` on `FSeries`. -/
def fsShift (F : FSeries) : FSeries
  | 0 => zpZero
  | n + 1 => F n

/-- Polynomials `A = ℤ[1/p][f] ⊂ A^∧_f` (eventually zero coefficients). -/
def IsPoly (p : Nat) (F : FSeries) : Prop :=
  ∃ N : Nat, ∀ n : Nat, N ≤ n → zpEq p (F n) zpZero

/-- Tate algebra `A⟨f⟩` (closed disk `{|f| ≤ 1}`): `v_p(F n) → +∞`. -/
def IsTate (p : Nat) (F : FSeries) : Prop :=
  ∀ B : Int, ∃ N : Nat, ∀ n : Nat, N ≤ n → PadicValGe p (F n) B

/-- Open-disk analytic algebra `𝒪({|f| < 1})`: for every `k ≥ 1`, `k · v_p(F n) + n → +∞`. -/
def IsOpenDisk (p : Nat) (F : FSeries) : Prop :=
  ∀ k : Nat, 1 ≤ k → ∀ B : Int, ∃ N : Nat, ∀ n : Nat, N ≤ n →
    ∃ v : Int, PadicValGe p (F n) v ∧ B ≤ (k : Int) * v + (n : Int)

/-- Uniformly bounded family of open-disk power series (bounded sequences in `𝒪({|f| < 1})`). -/
def IsBoundedOpenDiskSeq (p : Nat) (z : Nat → FSeries) : Prop :=
  ∀ k : Nat, 1 ≤ k →
    (∃ M : Int, ∀ n m : Nat, ∃ v : Int, PadicValGe p (z n m) v ∧ M ≤ (k : Int) * v + (m : Int)) ∧
    (∀ B : Int, ∃ N : Nat, ∀ n m : Nat, N ≤ m →
      ∃ v : Int, PadicValGe p (z n m) v ∧ B ≤ (k : Int) * v + (m : Int))

/-- The shift operator `S_f(y)_n = y_n - f · y_{n+1}` representing `RHom_A(A[1/f], -)`. -/
def shiftOp (p : Nat) (y : Nat → FSeries) : Nat → FSeries :=
  fun n m => zpSub p (y n m) (fsShift (y (n + 1)) m)

/-- Laurent series `ℤ[1/p]((f))` indexed by `ℤ` (modeling `A[1/f] ⊂ A⟨1/f⟩`). -/
abbrev LSeries := Int → ZP

/-- Multiplication by `f` on `LSeries`: `(f · L)_i = L_{i - 1}`. -/
def lsShift (L : LSeries) : LSeries :=
  fun i => L (i - 1)

/-- Shift operator `S_f(y)_n = y_n - f · y_{n+1}` on Laurent series sequences. -/
def laurentShiftOp (p : Nat) (y : Nat → LSeries) : Nat → LSeries :=
  fun n i => zpSub p (y n i) (lsShift (y (n + 1)) i)

theorem main :
    ∀ p : Nat, 2 ≤ p →
      -- 1. Subring closure of Tate algebra A⟨f⟩ and open-disk algebra 𝒪({|f| < 1}).
      (∀ F G : FSeries, IsTate p F → IsTate p G →
        IsTate p (fsAdd p F G) ∧ IsTate p (fsNeg F) ∧ IsTate p (fsMul p F G)) ∧
      (∀ F G : FSeries, IsOpenDisk p F → IsOpenDisk p G →
        IsOpenDisk p (fsAdd p F G) ∧ IsOpenDisk p (fsNeg F) ∧ IsOpenDisk p (fsMul p F G)) ∧
      -- 2. Strict containment chain: A ⊊ A⟨f⟩ ⊊ 𝒪({|f| < 1}) ⊊ A^∧_f.
      (∀ F : FSeries, IsPoly p F → IsTate p F) ∧
      (∀ F : FSeries, IsTate p F → IsOpenDisk p F) ∧
      (∃ F : FSeries, IsTate p F ∧ ¬ IsPoly p F) ∧
      (∃ F : FSeries, IsOpenDisk p F ∧ ¬ IsTate p F) ∧
      (∃ F : FSeries, ¬ IsOpenDisk p F) ∧
      -- 3. Derived f-completeness of A^∧_f: S_f has trivial kernel and is surjective.
      (∀ y : Nat → FSeries,
        (∀ n : Nat, fsEq p (shiftOp p y n) (fun _ => zpZero)) →
        ∀ n : Nat, fsEq p (y n) (fun _ => zpZero)) ∧
      (∀ z : Nat → FSeries, ∃ y : Nat → FSeries,
        ∀ n : Nat, fsEq p (shiftOp p y n) (z n)) ∧
      -- 4. Bounded orthogonality of 𝒪({|f| < 1}) to A⟨1/f⟩: S_f is surjective on
      --    uniformly bounded open-disk sequences, whereas on A[1/f] ⊂ A⟨1/f⟩ it has
      --    a nontrivial bounded kernel element y_n = f^{-n}.
      (∀ z : Nat → FSeries, IsBoundedOpenDiskSeq p z →
        ∃ y : Nat → FSeries, IsBoundedOpenDiskSeq p y ∧
          ∀ n : Nat, fsEq p (shiftOp p y n) (z n)) ∧
      (∃ y : Nat → LSeries,
        (∀ n : Nat, ∀ i : Int, PadicValGe p (y n i) 0) ∧
        (∀ n : Nat, ∀ i : Int, zpEq p (laurentShiftOp p y n i) zpZero) ∧
        ¬ zpEq p (y 0 0) zpZero) := by
  sorry

end OMA.S_mo_503448
