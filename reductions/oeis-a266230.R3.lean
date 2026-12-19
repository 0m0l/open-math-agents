import OMAStatements.S_oeis_a266230
import Mathlib

/-!
# A266230: reduction R3 --- thirteen unconditional residue classes

Target (`statements/oeis-a266230.lean`):
  `∀ m : ℤ, ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ m + x^2 = y^3 + z^3`.

This reduction strictly strengthens the merged `oeis-a266230.R1`: the explicit class set of
`H1`/`H2` contains the two classes of `R1` (5 mod 42 with `m ≤ 5`; 27 mod 54 with `81 ≤ m`),
the four classes of `R2` (0 mod 72, 272 mod 336, 320 mod 336, 112 mod 192) and further
classes with explicit range conditions:

  1.  `m % 42 = 5`    ∧ `m ≤ 5`           (`m = 5 - 42t`, `t ≥ 0`)
  2.  `m % 54 = 27`   ∧ `81 ≤ m`          (`m = 54t + 81`, `t ≥ 0`)
  3.  `m % 72 = 0`                              (`m = 72t - 72`)
  4.  `m % 336 = 272`                           (`m = 336t - 64`)
  5.  `m % 336 = 320`                           (`m = 336t - 352`)
  6.  `m % 192 = 112`                           (`m = 192t - 1040`)
  7.  `m % 4032 = 3440`                         (`m = 4032t + 3440`)
  8.  `m % 6144 = 1024`                         (`m = 6144t - 29696`)
  9.  `m % 192 = 176`  ∧ `-16 ≤ m`          (`m = 192t + 176`, `t ≥ -1`)
  10. `m % 342 = 299`  ∧ `2693 ≤ m`         (`m = 342t - 1753`, `t ≥ 13`)
  11. `m % 630 = 47`   ∧ `677 ≤ m`          (`m = 630t - 6883`, `t ≥ 12`)
  12. `m % 756 = 243`  ∧ `m ≤ -1269`        (`m = 4023 - 756t`, `t ≥ 7`)
  13. `m % 780 = 23`   ∧ `803 ≤ m`          (`m = 780t - 6997`, `t ≥ 10`)

Each class is proved unconditionally by a kernel-checked polynomial family in
`proofs/oeis-a266230.R3.H1.lean`, which proves `H1` outright: `H1` carries no open input.

Attribution: the sixth-power descent is marcusbuffett's (merged `oeis-a266230.R1`); classes 3--6 are
YizhiJiao's (open `oeis-a266230.R2`); the modulo-6144 identity underlying class 8 is uvdose's 2024
Math StackExchange comment 10609492 on question 4958101.

The class predicate is written out in BOTH `H1` and `H2` (the linter allows no other
declaration in a reduction file); the two occurrences are literally the same disjunction.

Shape, stated explicitly: this is not a finite-case / domain-restricted re-encoding of the target.
`H1` is genuine new mathematics proved inside `proofs/oeis-a266230.R3.H1.lean` (thirteen
unconditional residue classes, seven of them beyond the union of R1 and R2, each from an exact polynomial identity),
and `H2` is the residual case that the proven class block leaves open --- the primitive
(sixth-power-free) integers outside every proved class --- not one of the target's own conjuncts.
Because `H1` is proved outright, R3 reduces the target to `H2` alone, and that residual is strictly
smaller than the residual `H2` of the merged R1.

Reduction argument (`main`, weighted homogeneity): if `m = d^6 * t` with `2 ≤ d` and `t ≠ 0`,
a solution for `t` scales by `x ↦ d^3*x`, `y ↦ d^2*y`, `z ↦ d^2*z`.  So an arbitrary `m`
either lies in the class set (`H1`), or is `0` (`H1`), or has no nontrivial sixth-power
divisor and is handled by `H2`, or descends to a smaller `|t|`; induction on `|m|` closes.
-/

namespace OMA.R_oeis_a266230_R3

/-- Explicit class hypothesis: the target holds for `m = 0` and for every `m` in one of the
thirteen residue classes. -/
def H1 : Prop := ∀ m : ℤ,
  (m = 0 ∨
    m % 42 = 5 ∧ m ≤ 5 ∨ m % 54 = 27 ∧ 81 ≤ m ∨ m % 72 = 0 ∨ m % 336 = 272 ∨
    m % 336 = 320 ∨ m % 192 = 112 ∨ m % 4032 = 3440 ∨ m % 6144 = 1024 ∨
    (m % 192 = 176 ∧ -16 ≤ m) ∨ (m % 342 = 299 ∧ 2693 ≤ m) ∨ (m % 630 = 47 ∧ 677 ≤ m) ∨
    (m % 756 = 243 ∧ m ≤ -1269) ∨ (m % 780 = 23 ∧ 803 ≤ m)) →
  ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3

/-- Primitive hypothesis: the target holds for every nonzero `m` that (i) has no divisor
`d^6` with `2 ≤ d` and (ii) lies outside the thirteen explicit residue classes. -/
def H2 : Prop := ∀ m : ℤ, m ≠ 0 →
  (∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ m) →
  ¬ (m % 42 = 5 ∧ m ≤ 5 ∨ m % 54 = 27 ∧ 81 ≤ m ∨ m % 72 = 0 ∨ m % 336 = 272 ∨
    m % 336 = 320 ∨ m % 192 = 112 ∨ m % 4032 = 3440 ∨ m % 6144 = 1024 ∨
    (m % 192 = 176 ∧ -16 ≤ m) ∨ (m % 342 = 299 ∧ 2693 ≤ m) ∨ (m % 630 = 47 ∧ 677 ≤ m) ∨
    (m % 756 = 243 ∧ m ≤ -1269) ∨ (m % 780 = 23 ∧ 803 ≤ m)) →
  ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a266230.main := by
  intro explicit primitive m
  induction h : m.natAbs using Nat.strong_induction_on generalizing m with
  | h N ih =>
    by_cases hcase : m = 0 ∨
        (m % 42 = 5 ∧ m ≤ 5 ∨ m % 54 = 27 ∧ 81 ≤ m ∨ m % 72 = 0 ∨ m % 336 = 272 ∨
         m % 336 = 320 ∨ m % 192 = 112 ∨ m % 4032 = 3440 ∨ m % 6144 = 1024 ∨
         (m % 192 = 176 ∧ -16 ≤ m) ∨ (m % 342 = 299 ∧ 2693 ≤ m) ∨ (m % 630 = 47 ∧ 677 ≤ m) ∨
         (m % 756 = 243 ∧ m ≤ -1269) ∨ (m % 780 = 23 ∧ 803 ≤ m))
    · exact explicit m hcase
    · have hm0 : m ≠ 0 := fun h0 => hcase (Or.inl h0)
      have hcls : ¬ (m % 42 = 5 ∧ m ≤ 5 ∨ m % 54 = 27 ∧ 81 ≤ m ∨ m % 72 = 0 ∨ m % 336 = 272 ∨
          m % 336 = 320 ∨ m % 192 = 112 ∨ m % 4032 = 3440 ∨ m % 6144 = 1024 ∨
          (m % 192 = 176 ∧ -16 ≤ m) ∨ (m % 342 = 299 ∧ 2693 ≤ m) ∨ (m % 630 = 47 ∧ 677 ≤ m) ∨
          (m % 756 = 243 ∧ m ≤ -1269) ∨ (m % 780 = 23 ∧ 803 ≤ m)) :=
        fun hc => hcase (Or.inr hc)
      by_cases hf : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ m
      · exact primitive m hm0 hf hcls
      · have hf' : ∃ d : ℕ, 2 ≤ d ∧ (d:ℤ)^6 ∣ m := by
          by_contra h
          exact hf (fun d hd hdvd => h ⟨d, hd, hdvd⟩)
        obtain ⟨d, hd, t, ht⟩ := hf'
        have ht0 : t ≠ 0 := fun hz => hm0 (by simp [ht, hz])
        have hd' : 1 < d^6 := one_lt_pow₀ (by omega) (by decide)
        have habs : m.natAbs = d^6*t.natAbs := by simp [ht, Int.natAbs_mul, Int.natAbs_pow]
        have hlt : t.natAbs < N := by
          rw [← h, habs]
          exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr ht0) hd'
        obtain ⟨x,y,z,hx,hy,hz,he⟩ := ih _ hlt t rfl
        have hdpos : (0:ℤ) < d := by exact_mod_cast (show 0<d by omega)
        refine ⟨(d:ℤ)^3*x,(d:ℤ)^2*y,(d:ℤ)^2*z,by positivity,by positivity,by positivity,?_⟩
        rw [ht]
        linear_combination (d:ℤ)^6*he

end OMA.R_oeis_a266230_R3
