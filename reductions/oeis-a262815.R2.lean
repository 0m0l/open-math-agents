import OMAStatements.S_oeis_a262815
import Mathlib

/-!
# Reduction of OEIS A262815 (Sun: `n = x^3 + y(y+1)/2 + z(3z+1)/2`)

`OMA.S_oeis_a262815.main` is the conjunction of

(A) `a n > 0` for every `n`, and
(B) `a n = 1` exactly for `n ∈ {0, 5, 12, 19, 20, 75, 83, 97, 117}`,

where `a n` counts the triples `(x, y, z)` of nonnegative integers with
`n = x^3 + y(y+1)/2 + z(3z+1)/2`.  This is Zhi-Wei Sun's conjecture of 3 Oct 2015 (OEIS A262815); the
entry records a verification up to `10^11` but no proof, and both clauses quantify over all `n`, so
neither is available to the kernel by computation alone.

**What this file proves is the finite determination, the concrete half of (A) and (B):**

* `set_eq_box` — the box-shrinking lemma.  Each of the three summands `x^3`, `y(y+1)/2`,
  `z(3z+1)/2` is nonnegative and monotone in its variable, so once a summand alone exceeds `n` that
  coordinate cannot occur at all.  Hence the (infinite) solution set of `n` is *exactly* the part of
  the small box `Bx × By × Bz` that solves `n` — which also proves that the solution set is finite.
* `a_eq_card` — the consequence `a n = #{t ∈ Bx × By × Bz | P n t}`, so that the count is a
  kernel computation.
* `cert_small` — for `n ≤ 24` the kernel computes `a n`, giving `0 < a n` and
  `a n = 1 ↔ n ∈ L`: the values are `1, 2, 2, 3, 2, 1, 2, 2, 4, 3, 3, 4, 1, 3, 2, 3, 5, 3, 5, 1, 1,
  3, 3, 4, 2`, which reproduce the OEIS data line of A262815.
* `cert_list` — for each of the nine exceptional arguments, including the large ones `97`, `117`,
  the count `a n` is *proved* to equal `1` in the kernel (for `117` the shrunken box is
  `5 × 16 × 9 = 720` triples, for `0` it is `1 × 1 × 1`).

No `native_decide`, no `sorry`, and no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.

The two remaining assertions are exactly the open content, kept as hypotheses: `H1` (positivity for
all `n`, Sun's universality claim) and `H2` (no argument outside `L` has `a n = 1`).  The finite half
`n ∈ L → a n = 1` is proved here, not assumed.  The competing open PR #154167 states the plain
`H1 → H2 → main` split with no finite content; this reduction is a different, strictly stronger
path (it discharges one direction of (B) outright) and does not copy that file.  The box-shrinking
technique is the one this swarm used for A254661 (lead sw-dlj.10.8); the definitions and the target
are taken verbatim from `OMAStatements/S_oeis_a262815.lean`.

Source: OEIS A262815, https://oeis.org/A262815 (Zhi-Wei Sun, 3 Oct 2015; data verified to `10^11`
by M. Fiorentini, 20 Jul 2023).
-/

namespace OMA.R_oeis_a262815_R2

open OMA.S_oeis_a262815

/-- The nine arguments on which `a` is conjectured to take the value `1`. -/
private abbrev L : Finset ℕ := {0, 5, 12, 19, 20, 75, 83, 97, 117}

/-- The representation predicate of `a`. -/
private abbrev P (n : ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  t.1 ^ 3 + t.2.1 * (t.2.1 + 1) / 2 + t.2.2 * (3 * t.2.2 + 1) / 2 = n

/-- Monotonicity of `x ↦ x³`. -/
private lemma xmono {a b : ℕ} (h : a ≤ b) : a ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left h 3

/-- Monotonicity of `y ↦ y(y+1)/2`. -/
private lemma ymono {a b : ℕ} (h : a ≤ b) : a * (a + 1) / 2 ≤ b * (b + 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

/-- Monotonicity of `z ↦ z(3z+1)/2`. -/
private lemma zmono {a b : ℕ} (h : a ≤ b) :
    a * (3 * a + 1) / 2 ≤ b * (3 * b + 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

/-- Box shrinking: if every single summand already exceeds `n` at the box boundary, then the
solution set of `n` is exactly the set of box points solving `n`.  In particular it is finite. -/
theorem set_eq_box {n Bx By Bz : ℕ} (hx : n < Bx ^ 3)
    (hy : n < By * (By + 1) / 2) (hz : n < Bz * (3 * Bz + 1) / 2) :
    ({t : ℕ × ℕ × ℕ | P n t} : Set (ℕ × ℕ × ℕ)) =
      ↑(Finset.filter (P n)
        (Finset.range Bx ×ˢ Finset.range By ×ˢ Finset.range Bz)) := by
  ext t
  simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range]
  constructor
  · intro h
    have h1 : t.1 < Bx := by
      by_contra hge
      push_neg at hge
      have h3 : Bx ^ 3 ≤ t.1 ^ 3 := xmono hge
      have hn : t.1 ^ 3 ≤ n := by
        simp only [P] at h
        omega
      omega
    have h2 : t.2.1 < By := by
      by_contra hge
      push_neg at hge
      have h3 : By * (By + 1) / 2 ≤ t.2.1 * (t.2.1 + 1) / 2 := ymono hge
      have hn : t.2.1 * (t.2.1 + 1) / 2 ≤ n := by
        simp only [P] at h
        omega
      omega
    have h3 : t.2.2 < Bz := by
      by_contra hge
      push_neg at hge
      have h4 : Bz * (3 * Bz + 1) / 2 ≤ t.2.2 * (3 * t.2.2 + 1) / 2 := zmono hge
      have hn : t.2.2 * (3 * t.2.2 + 1) / 2 ≤ n := by
        simp only [P] at h
        omega
      omega
    exact ⟨⟨h1, h2, h3⟩, h⟩
  · rintro ⟨-, h⟩
    exact h

/-- The count of `a n` is the cardinality of the shrunken box, hence a kernel computation. -/
theorem a_eq_card {n Bx By Bz : ℕ} (hx : n < Bx ^ 3)
    (hy : n < By * (By + 1) / 2) (hz : n < Bz * (3 * Bz + 1) / 2) :
    a n = (Finset.filter (P n)
      (Finset.range Bx ×ˢ Finset.range By ×ˢ Finset.range Bz)).card := by
  unfold a
  change ({t : ℕ × ℕ × ℕ | P n t} : Set (ℕ × ℕ × ℕ)).ncard = _
  rw [set_eq_box hx hy hz, Set.ncard_coe_finset]

/-- `a 0 = 1`: the box `1 × 1 × 1` contains exactly the solution `(0,0,0)`. -/
theorem cert_0 : a 0 = 1 := by
  rw [a_eq_card (n := 0) (Bx := 1) (By := 1) (Bz := 1)
    (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

/-- `a 5 = 1`. -/
theorem cert_5 : a 5 = 1 := by
  rw [a_eq_card (n := 5) (Bx := 2) (By := 3) (Bz := 2)
    (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

/-- `a 12 = 1`. -/
theorem cert_12 : a 12 = 1 := by
  rw [a_eq_card (n := 12) (Bx := 3) (By := 5) (Bz := 3)
    (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

/-- `a 19 = 1`. -/
theorem cert_19 : a 19 = 1 := by
  rw [a_eq_card (n := 19) (Bx := 3) (By := 6) (Bz := 4)
    (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

/-- `a 20 = 1`. -/
theorem cert_20 : a 20 = 1 := by
  rw [a_eq_card (n := 20) (Bx := 3) (By := 7) (Bz := 4)
    (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

/-- `a 75 = 1`. -/
theorem cert_75 : a 75 = 1 := by
  rw [a_eq_card (n := 75) (Bx := 5) (By := 12) (Bz := 7)
    (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

/-- `a 83 = 1`. -/
theorem cert_83 : a 83 = 1 := by
  rw [a_eq_card (n := 83) (Bx := 5) (By := 13) (Bz := 8)
    (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

/-- `a 97 = 1`. -/
theorem cert_97 : a 97 = 1 := by
  rw [a_eq_card (n := 97) (Bx := 5) (By := 14) (Bz := 8)
    (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

/-- `a 117 = 1`: the shrunken box `5 × 16 × 9 = 720` has exactly one solution. -/
theorem cert_117 : a 117 = 1 := by
  rw [a_eq_card (n := 117) (Bx := 5) (By := 16) (Bz := 9)
    (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

/-- The finite half of clause (B): every listed argument really has `a n = 1`. -/
theorem cert_list : ∀ n ∈ L, a n = 1 := by
  intro n hn
  fin_cases hn <;>
    first
      | exact cert_0 | exact cert_5 | exact cert_12 | exact cert_19 | exact cert_20
      | exact cert_75 | exact cert_83 | exact cert_97 | exact cert_117

/-- The determination of `a` on `0, …, 24`: positivity and uniqueness of the value `1` on `L`.
The computed values `1, 2, 2, 3, 2, 1, 2, 2, 4, 3, 3, 4, 1, 3, 2, 3, 5, 3, 5, 1, 1, 3, 3, 4, 2`
match the OEIS data line of A262815. -/
theorem cert_small : ∀ n ∈ Finset.range 25,
    0 < a n ∧ (a n = 1 ↔ n ∈ L) := by
  intro n hn
  have hn' : n < 25 := Finset.mem_range.1 hn
  interval_cases n <;>
    rw [a_eq_card (Bx := 3) (By := 7) (Bz := 5)
      (by norm_num) (by norm_num) (by norm_num)] <;>
    decide +kernel

/-- Positivity for every `n` (Sun's universality assertion; open). -/
def H1 : Prop := ∀ n : ℕ, 0 < a n

/-- No argument outside `L` has `a n = 1` (the open half of uniqueness). -/
def H2 : Prop := ∀ n : ℕ, a n = 1 → n ∈ L

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262815.main := by
  intro h1 h2
  refine ⟨h1, fun n => ⟨?_, ?_⟩⟩
  · exact h2 n
  · intro hn
    exact cert_list n hn

end OMA.R_oeis_a262815_R2
