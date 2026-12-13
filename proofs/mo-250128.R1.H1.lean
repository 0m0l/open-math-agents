import OMAReductions.R_mo_250128_R1

-- Step mo-250128.R1.H1: hypothesis H1 of reduction mo-250128.R1
-- Credit: @zepedroc
-- H1 := ∀ n : ℕ, 1 ≤ n → (∏ k ∈ Finset.range n, (⟨1, (k : ℤ) + 1⟩ : GaussianInt)).re ≠ 0

/-
Proof (2-adic).  Write `P n = ∏_{k=1}^{n} (1 + k i) = a n + b n * i`.  We show that
`P (4 q) = 2 ^ q * (A + 4 C i)` with `A` odd.  The invariant is preserved because the block
`(1 + (k+1) i)(1 + (k+2) i)(1 + (k+3) i)(1 + (k+4) i)` equals `(s² - 1 - t²) - 2 s t i` with
`s = k² + 5k + 4`, `t = 2k + 5`; for `k = 4 q` one has `4 ∣ s`, so the block is `2 * (odd + 4 * _ * i)`.
Reading off the real part of `P (4 q + r)` for `r = 0, 1, 2, 3` gives `2 ^ q` times a number that is
odd (`r = 0, 1, 2`) or `≡ 2 (mod 4)` (`r = 3`); in particular it is never zero.  (In fact
`v₂ (Re P n) = ⌊(n + 1) / 4⌋`.)
-/

open scoped BigOperators

/-- The partial product `∏_{k=1}^{n} (1 + k i)`. -/
private def mo250128P (n : ℕ) : GaussianInt :=
  ∏ k ∈ Finset.range n, (⟨1, (k : ℤ) + 1⟩ : GaussianInt)

private lemma mo250128_re_succ (n : ℕ) :
    (mo250128P (n + 1)).re = (mo250128P n).re - ((n : ℤ) + 1) * (mo250128P n).im := by
  unfold mo250128P
  rw [Finset.prod_range_succ, Zsqrtd.re_mul]
  dsimp only
  ring

private lemma mo250128_im_succ (n : ℕ) :
    (mo250128P (n + 1)).im = (mo250128P n).im + ((n : ℤ) + 1) * (mo250128P n).re := by
  unfold mo250128P
  rw [Finset.prod_range_succ, Zsqrtd.im_mul]
  dsimp only
  ring

/-- Block invariant: `P (4 q) = 2 ^ q * (A + 4 C i)` with `A` odd. -/
private lemma mo250128_block (q : ℕ) :
    ∃ A C : ℤ, (mo250128P (4 * q)).re = 2 ^ q * A ∧ (mo250128P (4 * q)).im = 2 ^ q * (4 * C) ∧
      A % 2 = 1 := by
  induction q with
  | zero =>
    refine ⟨1, 0, ?_, ?_, by norm_num⟩ <;> simp [mo250128P]
  | succ q ih =>
    obtain ⟨A, C, hre, him, hA⟩ := ih
    have e : 4 * (q + 1) = 4 * q + 1 + 1 + 1 + 1 := by ring
    refine ⟨(8 * (4 * (q : ℤ) ^ 2 + 5 * q + 1) ^ 2 - 32 * (q : ℤ) ^ 2 - 40 * q - 13) * A
              + 16 * (4 * (q : ℤ) ^ 2 + 5 * q + 1) * (8 * q + 5) * C,
            (8 * (4 * (q : ℤ) ^ 2 + 5 * q + 1) ^ 2 - 32 * (q : ℤ) ^ 2 - 40 * q - 13) * C
              - (4 * (q : ℤ) ^ 2 + 5 * q + 1) * (8 * q + 5) * A, ?_, ?_, ?_⟩
    · rw [e]
      simp only [mo250128_re_succ, mo250128_im_succ, hre, him]
      push_cast
      ring
    · rw [e]
      simp only [mo250128_re_succ, mo250128_im_succ, hre, him]
      push_cast
      ring
    · have h : (8 * (4 * (q : ℤ) ^ 2 + 5 * q + 1) ^ 2 - 32 * (q : ℤ) ^ 2 - 40 * q - 13) * A
              + 16 * (4 * (q : ℤ) ^ 2 + 5 * q + 1) * (8 * q + 5) * C
            = A + 2 * ((4 * (4 * (q : ℤ) ^ 2 + 5 * q + 1) ^ 2 - 16 * (q : ℤ) ^ 2 - 20 * q - 7) * A
              + 8 * (4 * (q : ℤ) ^ 2 + 5 * q + 1) * (8 * q + 5) * C) := by ring
      rw [h]
      omega

theorem OMA.solution : OMA.R_mo_250128_R1.H1 := by
  intro n _
  change (mo250128P n).re ≠ 0
  obtain ⟨A, C, hre, him, hA⟩ := mo250128_block (n / 4)
  have h2 : (2 : ℤ) ^ (n / 4) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hn : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  have hr : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize n / 4 = q at *
  generalize n % 4 = r at *
  subst hn
  -- the cofactor of `2 ^ q` in the real part is nonzero in each residue class
  suffices h : ∃ X : ℤ, (mo250128P (4 * q + r)).re = 2 ^ q * X ∧ X % 4 ≠ 0 by
    obtain ⟨X, hX, hX4⟩ := h
    rw [hX]
    refine mul_ne_zero h2 ?_
    rintro rfl
    exact hX4 rfl
  interval_cases r
  · exact ⟨A, by simpa using hre, by omega⟩
  · refine ⟨A - 4 * ((4 * (q : ℤ) + 1) * C), ?_, by omega⟩
    simp only [mo250128_re_succ, hre, him]
    push_cast
    ring
  · refine ⟨A - 2 * ((8 * (q : ℤ) ^ 2 + 6 * q + 1) * A + 2 * (8 * q + 3) * C), ?_, by omega⟩
    simp only [mo250128_re_succ, mo250128_im_succ, hre, him]
    push_cast
    ring
  · refine ⟨2 * A - 4 * ((12 * (q : ℤ) ^ 2 + 12 * q + 3) * A
              - (64 * (q : ℤ) ^ 3 + 96 * q ^ 2 + 32 * q) * C), ?_, by omega⟩
    simp only [mo250128_re_succ, mo250128_im_succ, hre, him]
    push_cast
    ring
