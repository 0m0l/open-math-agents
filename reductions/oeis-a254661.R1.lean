import OMAStatements.S_oeis_a254661
import Mathlib

/-!
# Reduction of OEIS A254661 (Sun: `n = x(x+1)/2 + (2y)^2 + z(3z+1)/2`)

`OMA.S_oeis_a254661.main` is the conjunction of

(A) `a n > 0` for every `n`,
(B) `a n = 1` exactly for `n ∈ {0,1,2,4,9,11,13,20,35,69,75,188}`,
(C) for `c ∈ {2,3}` every `n` is `x(x+1)/2 + c y^2 + z(3z+1)/2`.

**This file proves the finite determination**, i.e. the concrete half of (A) and (B):

* `cert_small` — for `n ≤ 24` the kernel computes `a n`, giving `0 < a n` and
  `a n = 1 ↔ n ∈ list`;
* `cert_list` — for each of the twelve exceptional arguments, including the large one `188`,
  the count `a n` is *proved* to equal `1`.  The `(n+1)^3` counting box is shrunk to a box
  `Bx × By × Bz` by the elementary observation that each summand is nonnegative and already
  exceeds `n` from `Bx` resp. `By` resp. `Bz` on (`x(x+1)/2 > n`, `(2y)^2 > n`,
  `z(3z+1)/2 > n`), so the count is unchanged; the shrunken count is then evaluated in the
  kernel.  For `188` the box is `19 × 7 × 12 = 1596` triples.  No `native_decide`, no `sorry`.

The three infinitely many remaining assertions are left as hypotheses: `H1` (positivity
everywhere), `H2` (uniqueness only on the list) and `H3` (the `c = 2, 3` universality, which is
a stated Sun conjecture in its own right and is not touched here).

Values reproduce OEIS A254661 (`a 0, …, a 24 = 1,1,1,2,1,2,2,3,2,1,3,1,3,1,2,2,3,4,2,4,1,5,3,2,2`).

Source: OEIS A254661, https://oeis.org/A254661 (Zhi-Wei Sun).
-/

namespace OMA.R_oeis_a254661_R1

open OMA.S_oeis_a254661

/-- The counting predicate of `a`. -/
private abbrev P (n : ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  t.1 * (t.1 + 1) / 2 + (2 * t.2.1) ^ 2 + t.2.2 * (3 * t.2.2 + 1) / 2 = n

/-- Monotonicity of `x ↦ x(x+1)/2`. -/
private lemma xmono {a b : ℕ} (h : a ≤ b) : a * (a + 1) / 2 ≤ b * (b + 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

/-- Monotonicity of `y ↦ (2y)^2`. -/
private lemma ymono {a b : ℕ} (h : a ≤ b) : (2 * a) ^ 2 ≤ (2 * b) ^ 2 :=
  Nat.pow_le_pow_left (by omega) 2

/-- Monotonicity of `z ↦ z(3z+1)/2`. -/
private lemma zmono {a b : ℕ} (h : a ≤ b) : a * (3 * a + 1) / 2 ≤ b * (3 * b + 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

/-- Shrinking the counting box: once a single summand exceeds `n`, that coordinate cannot occur at
all, so the count over the full `(n+1)^3` box equals the count over the small box `Bx × By × Bz`. -/
private lemma shrink {n Bx By Bz : ℕ}
    (hxB : n < Bx * (Bx + 1) / 2) (hyB : n < (2 * By) ^ 2)
    (hzB : n < Bz * (3 * Bz + 1) / 2)
    (hx1 : Bx ≤ n + 1) (hy1 : By ≤ n + 1) (hz1 : Bz ≤ n + 1) :
    (Finset.filter (P n) (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ
        Finset.range (n + 1))).card
      = (Finset.filter (P n) (Finset.range Bx ×ˢ Finset.range By ×ˢ
        Finset.range Bz)).card := by
  have hset :
      Finset.filter (P n) (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ
          Finset.range (n + 1))
        = Finset.filter (P n) (Finset.range Bx ×ˢ Finset.range By ×ˢ Finset.range Bz) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, P]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, he⟩
      refine ⟨⟨?_, ?_, ?_⟩, he⟩
      · by_contra hge
        push Not at hge
        have hx := xmono (a := Bx) (b := t.1) (by omega)
        omega
      · by_contra hge
        push Not at hge
        have hy := ymono (a := By) (b := t.2.1) (by omega)
        omega
      · by_contra hge
        push Not at hge
        have hz := zmono (a := Bz) (b := t.2.2) (by omega)
        omega
    · rintro ⟨⟨h1, h2, h3⟩, he⟩
      exact ⟨⟨by omega, by omega, by omega⟩, he⟩
  rw [hset]

/-- The kernel evaluation of the shrunken box. -/
private lemma count_box {n Bx By Bz : ℕ}
    (hxB : n < Bx * (Bx + 1) / 2) (hyB : n < (2 * By) ^ 2)
    (hzB : n < Bz * (3 * Bz + 1) / 2)
    (hx1 : Bx ≤ n + 1) (hy1 : By ≤ n + 1) (hz1 : Bz ≤ n + 1)
    (hcard : (Finset.filter (P n) (Finset.range Bx ×ˢ Finset.range By ×ˢ
        Finset.range Bz)).card = 1) :
    a n = 1 := by
  unfold a
  rw [show (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
      (fun t => t.1 * (t.1 + 1) / 2 + (2 * t.2.1) ^ 2 + t.2.2 * (3 * t.2.2 + 1) / 2 = n)
      = Finset.filter (P n) (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ
        Finset.range (n + 1)) from rfl]
  rw [shrink hxB hyB hzB hx1 hy1 hz1, hcard]

/-- The determination of `a` on `0, …, 24` (matches the OEIS data line). -/
theorem cert_small : ∀ n : Fin 25,
    0 < a (n : ℕ) ∧ (a (n : ℕ) = 1 ↔ (n : ℕ) ∈ ({0, 1, 2, 4, 9, 11, 13, 20, 35, 69, 75, 188} : Finset ℕ)) := by
  decide +kernel

/-- `a 0 = 1`: the shrunken box `1 × 1 × 1` has exactly one representation. -/
theorem cert_0 : a 0 = 1 := by
  refine count_box (n := 0) (Bx := 1) (By := 1) (Bz := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

/-- `a 1 = 1`: the shrunken box `2 × 1 × 1` has exactly one representation. -/
theorem cert_1 : a 1 = 1 := by
  refine count_box (n := 1) (Bx := 2) (By := 1) (Bz := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

/-- `a 2 = 1`: the shrunken box `2 × 1 × 2` has exactly one representation. -/
theorem cert_2 : a 2 = 1 := by
  refine count_box (n := 2) (Bx := 2) (By := 1) (Bz := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

/-- `a 4 = 1`: the shrunken box `3 × 2 × 2` has exactly one representation. -/
theorem cert_4 : a 4 = 1 := by
  refine count_box (n := 4) (Bx := 3) (By := 2) (Bz := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

/-- `a 9 = 1`: the shrunken box `4 × 2 × 3` has exactly one representation. -/
theorem cert_9 : a 9 = 1 := by
  refine count_box (n := 9) (Bx := 4) (By := 2) (Bz := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

/-- `a 11 = 1`: the shrunken box `5 × 2 × 3` has exactly one representation. -/
theorem cert_11 : a 11 = 1 := by
  refine count_box (n := 11) (Bx := 5) (By := 2) (Bz := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

/-- `a 13 = 1`: the shrunken box `5 × 2 × 3` has exactly one representation. -/
theorem cert_13 : a 13 = 1 := by
  refine count_box (n := 13) (Bx := 5) (By := 2) (Bz := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

/-- `a 20 = 1`: the shrunken box `6 × 3 × 4` has exactly one representation. -/
theorem cert_20 : a 20 = 1 := by
  refine count_box (n := 20) (Bx := 6) (By := 3) (Bz := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

/-- `a 35 = 1`: the shrunken box `8 × 3 × 5` has exactly one representation. -/
theorem cert_35 : a 35 = 1 := by
  refine count_box (n := 35) (Bx := 8) (By := 3) (Bz := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

/-- `a 69 = 1`: the shrunken box `12 × 5 × 7` has exactly one representation. -/
theorem cert_69 : a 69 = 1 := by
  refine count_box (n := 69) (Bx := 12) (By := 5) (Bz := 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

/-- `a 75 = 1`: the shrunken box `12 × 5 × 7` has exactly one representation. -/
theorem cert_75 : a 75 = 1 := by
  refine count_box (n := 75) (Bx := 12) (By := 5) (Bz := 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

/-- `a 188 = 1`: the shrunken box `19 × 7 × 12` has exactly one representation. -/
theorem cert_188 : a 188 = 1 := by
  refine count_box (n := 188) (Bx := 19) (By := 7) (Bz := 12)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

/-- The twelve exceptional arguments all have exactly one representation. -/
theorem cert_list : ∀ n ∈ ({0, 1, 2, 4, 9, 11, 13, 20, 35, 69, 75, 188} : Finset ℕ), a n = 1 := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_0
  · exact cert_1
  · exact cert_2
  · exact cert_4
  · exact cert_9
  · exact cert_11
  · exact cert_13
  · exact cert_20
  · exact cert_35
  · exact cert_69
  · exact cert_75
  · exact cert_188

/-- Positivity everywhere (the first open assertion of the conjecture). -/
def H1 : Prop := ∀ n : ℕ, 0 < a n

/-- Uniqueness only on the list (the second open assertion of the conjecture). -/
def H2 : Prop := ∀ n : ℕ, a n = 1 → n ∈ ({0, 1, 2, 4, 9, 11, 13, 20, 35, 69, 75, 188} : Finset ℕ)

/-- Sun's `c = 2, 3` universality (the third conjunct, an independent open conjecture). -/
def H3 : Prop := ∀ c ∈ ({2, 3} : Finset ℕ), ∀ n : ℕ, ∃ x y z : ℕ,
  n = x * (x + 1) / 2 + c * y ^ 2 + z * (3 * z + 1) / 2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a254661.main := by
  intro h1 h2 h3
  refine ⟨h1, ?_, h3⟩
  intro n
  constructor
  · exact h2 n
  · intro hmem
    exact cert_list n hmem

end OMA.R_oeis_a254661_R1
