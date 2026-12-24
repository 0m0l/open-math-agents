import Mathlib

/-!
# Alternative to the parity vector to describe the iterations in the $3\cdot x+1$ problem

Source: https://mathoverflow.net/questions/504279
Credit: @asieke

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.

## The question

`s` is the `3x+1` map (`s n = n / 2` for even `n`, `3 n + 1` for odd `n`), and the stopping time of `n` is the
least `k` with `s^(k)(n) < n`. The asker gives a PARI/GP algorithm `row(m)` and claims (the printed line
`m=mi - stopping time=km+mi - if n(mod 2^km)== row(mi)`, with `km = floor(1 + m log 3 / log 2)`) that `row(m)`
generates the residue classes modulo `2^km` of the numbers with stopping time `km + m`; they ask whether their proof
of the validity of this algorithm is accurate (the further request for references is bibliographic).

Below, `row` is a line-by-line transliteration of the PARI code (`peel` is the inner `for(j=1, mi-1, ...)` loop,
`children` the `vector(dm-1, j, 3*r[i]+2^(km-dm+j))`, `incr` the value `c`, `stage` the outer loop over `mi`, and the
final map `x ↦ ((-x) * lift(Mod(1/3^m, 2^km))) % 2^km` is computed in `ZMod (2^km)`, then sorted).

`main` states the validity of the algorithm:
1. `a ∈ row m` exactly when `a` is a residue modulo `2^km` such that the numbers `n ≡ a (mod 2^km)` have stopping
   time `km + m` (for all `n` beyond some bound): `row m` lists every such class and no other.
2. No positive number in a listed class drops below itself before step `km + m`.

The bound in 1 cannot be removed: `n = 1 ≡ 1 (mod 4)` (row `m = 1`) never drops below `1`, and the assertion that
every `n ≥ 2` of a listed class stops exactly at `km + m` is Terras' open coefficient stopping time conjecture
(it would rule out nontrivial cycles). This class-level statement is the result obtained from parity vectors,
which the asker says their result is identical to.
-/

namespace OMA.S_mo_504279

/-- The `3x+1` map: `s n = n / 2` if `n` is even, `s n = 3 n + 1` if `n` is odd. -/
def s (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- `k` is the stopping time of `n`: the least `k` such that `s^(k)(n) < n`. -/
def IsStoppingTime (n k : ℕ) : Prop := s^[k] n < n ∧ ∀ j < k, ¬ s^[j] n < n

/-- `km = floor(1 + m * log(3) / log(2))`, as in the PARI code. -/
noncomputable def km (m : ℕ) : ℕ := ⌊1 + (m : ℝ) * Real.log 3 / Real.log 2⌋₊

/-- The inner loop `for(j=1, mi-1, rtemp-=3^(mi-j); dtemp=valuation(rtemp,2); rtemp/=2^dtemp; dm-=dtemp)`:
`peel t rtemp dm` runs the last `t` iterations, the next of which subtracts `3^t`; it returns the final `dm`. -/
def peel : ℕ → ℕ → ℕ → ℕ
  | 0, _, dm => dm
  | t + 1, rtemp, dm =>
      peel t ((rtemp - 3 ^ (t + 1)) / 2 ^ padicValNat 2 (rtemp - 3 ^ (t + 1)))
        (dm - padicValNat 2 (rtemp - 3 ^ (t + 1)))

/-- For one value `r = r[i]` at step `mi` with current `km`: `dm` from the inner loop, then
`vector(dm-1, j, 3*r[i]+2^(km-dm+j))`. -/
def children (mi kmv r : ℕ) : List ℕ :=
  (List.range' 1 (peel (mi - 1) r kmv - 1)).map (fun j => 3 * r + 2 ^ (kmv - peel (mi - 1) r kmv + j))

/-- `c = if(3^(mi+1) < 2^(km+1), 1, 2)`. -/
def incr (mi kmv : ℕ) : ℕ := if 3 ^ (mi + 1) < 2 ^ (kmv + 1) then 1 else 2

/-- The pair `(r, km)` after the iterations `mi = 1, ..., t` of the outer loop, starting from `r = [1]`, `km = 2`. -/
def stage : ℕ → List ℕ × ℕ
  | 0 => ([1], 2)
  | t + 1 =>
      ((stage t).1.flatMap (children (t + 1) (stage t).2),
        (stage t).2 + incr (t + 1) (stage t).2)

/-- `row(m)`: `[0]` if `m < 1`; otherwise run the outer loop for `mi = 1, ..., m-1` and return the sorted residues
`((-x) * 3^(-m)) mod 2^km` of the values `x` in the final list `r`. -/
def row (m : ℕ) : List ℕ :=
  if m < 1 then [0] else
    ((stage (m - 1)).1.map (fun x : ℕ =>
        ((-(x : ZMod (2 ^ (stage (m - 1)).2))) * ((3 : ZMod (2 ^ (stage (m - 1)).2)) ^ m)⁻¹).val)).mergeSort
      (fun a b => decide (a ≤ b))

theorem main :
    (∀ m a : ℕ, a ∈ row m ↔
      (a < 2 ^ km m ∧
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n % 2 ^ km m = a → IsStoppingTime n (km m + m))) ∧
    (∀ m n : ℕ, 0 < n → n % 2 ^ km m ∈ row m → ∀ j : ℕ, 0 < j → j < km m + m → n < s^[j] n) := by
  sorry

end OMA.S_mo_504279
