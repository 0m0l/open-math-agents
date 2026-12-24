import Mathlib

/-!
# Optimal PRGs for read-once branching programs

Source: N. Nisan, Pseudorandom generators for space-bounded computation, Combinatorica 12 (1992);
R. Impagliazzo, N. Nisan and A. Wigderson, Pseudorandomness for network algorithms, STOC 1994;
S. Vadhan, Pseudorandomness, Found. Trends Theor. Comput. Sci. 7 (2012).
Problem: https://lefttosolve.com/cs/p/prg-robp-log-seed
Credit: @nlhoahiep

Is there an explicit generator that fools every read-once branching program of length `n` and
width `w` with error `2^{-p}` using seed length `O(log n + log w + p)`?

Conventions:
* A read-once branching program of length `n` and width `w` (in the standard order) has a start
  state in `{0, …, w-1}`, at step `i < n` a transition `T i : state → bit → state` reading `xᵢ`,
  and a set of accepting states; it accepts `x ∈ {0,1}ⁿ` when the state reached is accepting.
* The seed length is `s(n, w, p) = c · (⌈log₂ (n + 1)⌉ + ⌈log₂ (w + 1)⌉ + p + 1)` for a constant
  `c`. The generator gets `n`, `w`, `p` in unary (each followed by `false`) and a seed of length
  `s(n, w, p)`, and outputs `n` bits. Explicit means computable in deterministic polynomial time
  (Mathlib's `Turing.TM2ComputableInPolyTime`, finite stack alphabets).
* It fools a program `B` with error `2^{-p}` when the probabilities that `B` accepts a uniformly
  random `x` and the output on a uniformly random seed differ by at most `2^{-p}`.
* `main` states that such a generator exists. Its negation answers the question too.
-/

namespace OMA.S_prg_robp_log_seed

/-- `g : List Bool → List Bool` is computable in deterministic polynomial time by a
finite-alphabet TM2 machine. -/
def PolyTimeFun (g : List Bool → List Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) g,
    ∀ k, Finite (machine.tm.Γ k)

/-- A read-once branching program of length `n` and width `w`. -/
structure ROBP (n w : ℕ) where
  start : Fin w
  trans : Fin n → Fin w → Bool → Fin w
  accept : Fin w → Bool

/-- Run the program on a bit list (bit `i` read at step `i`; missing bits read as `false`). -/
def ROBP.eval {n w : ℕ} (B : ROBP n w) (x : List Bool) : Bool :=
  B.accept ((List.finRange n).foldl (fun q i => B.trans i q (x.getD i false)) B.start)

/-- `k` in unary, followed by `false`. -/
def unary (k : ℕ) : List Bool :=
  List.replicate k true ++ [false]

/-- The fraction of `r ∈ {0,1}^t` with `P r`. -/
noncomputable def frac {t : ℕ} (P : (Fin t → Bool) → Bool) : ℝ :=
  ((Finset.univ.filter fun r => P r = true).card : ℝ) / 2 ^ t

/-- An explicit generator with seed length `O(log n + log w + p)` fools every read-once branching
program of length `n` and width `w` with error `2^{-p}`. (A proof of the negation answers the
question too.) -/
theorem main : ∃ (G : List Bool → List Bool) (c : ℕ), PolyTimeFun G ∧
    ∀ (n w p : ℕ),
      let s := c * (Nat.clog 2 (n + 1) + Nat.clog 2 (w + 1) + p + 1)
      (∀ r : Fin s → Bool, (G (unary n ++ unary w ++ unary p ++ List.ofFn r)).length = n) ∧
      ∀ B : ROBP n w,
        |frac (fun r : Fin s → Bool => B.eval (G (unary n ++ unary w ++ unary p ++ List.ofFn r))) -
            frac (fun x : Fin n → Bool => B.eval (List.ofFn x))| ≤ (2 : ℝ)⁻¹ ^ p := by
  sorry

end OMA.S_prg_robp_log_seed
