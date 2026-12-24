import OMAReductions.R_oeis_a300356_R1

-- Step H1 of reductions/oeis-a300356.R1.lean (reduction PR #303194 by @ddanila).

/-! Proof of `H1` (own argument, proverW46). Every representation has `x + 63 y = 2^(2k+1)` with
`k < 8` (as `n < 317`), and `y ≤ x` puts `y` in a window of length about `n / 63` for each `k`; `x` is
determined by `(k, y)`, and `w` is the integer square root of `n^2 - x^2 - y^2 - z^2`. This gives a finite
search set `T n` equal to the solution set; its size is computed by the kernel, one `decide +kernel` per
`n`. For `1 < a (4 m)`, two explicit representations are checked by `decide`. -/

namespace OMA.W46A300356

open S_oeis_a300356

def X (k y : ℕ) := 2 ^ (2 * k + 1) - 63 * y

def R (n x y z : ℕ) := n ^ 2 - x ^ 2 - y ^ 2 - z ^ 2

/-- Integer square root, bit by bit from `2 ^ 8` down (structural, so the kernel evaluates it fast);
it is only used on numbers below `317 ^ 2`, and `sq_eq` checks it on all squares there. -/
def sq (r : ℕ) :=
  (List.range 9).foldr (fun f w => if (w + 2 ^ f) ^ 2 ≤ r then w + 2 ^ f else w) 0

theorem sq_eq : ∀ w < 317, sq (w ^ 2) = w := by decide +kernel

def zs (n x y : ℕ) :=
  (Finset.range (n + 1)).filter fun z =>
    x ^ 2 + y ^ 2 + 2 * z ^ 2 ≤ n ^ 2 ∧ sq (R n x y z) ^ 2 = R n x y z ∧ z ≤ sq (R n x y z)

def T (n : ℕ) :=
  (Finset.range 8).biUnion fun k =>
    (Finset.Icc ((2 ^ (2 * k + 1) - n) / 63) (2 ^ (2 * k + 1) / 64)).biUnion fun y =>
      (zs n (X k y) y).image fun z => (X k y, y, z, sq (R n (X k y) y z))

theorem a_eq (n : ℕ) (hn : n < 317) : a n = (T n).card := by
  rw [a, ← Set.ncard_coe_finset]
  congr 1
  ext ⟨x, y, z, w⟩
  simp [T, zs]
  constructor
  · rintro ⟨_, _, e, k, _⟩
    have : x ≤ n := by nlinarith
    have : z ≤ n := by nlinarith
    have : w ≤ n := by nlinarith
    have := Nat.pow_le_pow_left e 2
    have := (Nat.pow_lt_pow_iff_right (by omega)).1 (show 2 ^ (2 * k + 1) < 2 ^ 17 by omega)
    obtain rfl : X k y = x := by rw [X]; omega
    have d : R n (X k y) y z = w ^ 2 := by rw [R]; omega
    use k
    and_intros <;> (try rw [d, sq_eq w (by omega)]) <;> omega
  · rintro ⟨k, ⟨-, _, e, f⟩, rfl, _, -, -, rfl⟩
    exact ⟨by rw [e, R]; omega, by rw [X]; omega, f, k, by rw [X]; omega⟩

abbrev Q (n x y z w : ℕ) :=
  x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ^ 2 ∧ y ≤ x ∧ z ≤ w ∧ ∃ k < 8, x + 63 * y = 2 ^ (2 * k + 1)

theorem two_le {n : ℕ} (x y z w p q r s : ℕ)
    (h : Q n x y z w ∧ Q n p q r s ∧ (x, y, z, w) ≠ (p, q, r, s) := by decide) : 1 < a n :=
  let ⟨⟨b, c, d, k, _, e⟩, ⟨f, g, i, j, _, l⟩, m⟩ := h
  (Set.one_lt_ncard (R_oeis_a300356_R1.finite_reps n)).2
    ⟨_, ⟨b, c, d, k, e⟩, _, ⟨f, g, i, j, l⟩, m⟩

end OMA.W46A300356

theorem OMA.solution : OMA.R_oeis_a300356_R1.H1 :=
  ⟨by simp [OMA.W46A300356.a_eq]; and_intros <;> decide +kernel, by
    simp
    exact ⟨OMA.W46A300356.two_le 2 2 14 14 8 8 4 16, OMA.W46A300356.two_le 2 2 14 50 32 32 16 20,
      OMA.W46A300356.two_le 2 2 34 94 8 8 64 76, OMA.W46A300356.two_le 2 2 62 98 2 2 82 82,
      OMA.W46A300356.two_le 2 2 122 202 128 128 32 148,
      OMA.W46A300356.two_le 134 6 138 150 32 32 112 212,
      OMA.W46A300356.two_le 2 2 38 362 8 8 92 352,
      OMA.W46A300356.two_le 2 2 214 314 128 128 176 284,
      OMA.W46A300356.two_le 386 2 46 110 134 6 210 318,
      OMA.W46A300356.two_le 2 2 70 406 386 2 62 130,
      OMA.W46A300356.two_le 2 2 58 842 758 118 98 338,
      OMA.W46A300356.two_le 386 2 290 862 8 8 304 940⟩⟩
