import OMAReductions.R_oeis_a350523_R1

-- Step oeis-a350523.R1.H1: hypothesis H1 of reduction oeis-a350523.R1
-- Credit: @mkahugu
-- H1 := ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ 50000 → ¬ p ∣ OMA.S_oeis_a350523.leftFactorial p

/-! The range `3 ≤ n < 50003` is cut into 25 chunks of 2000. For a chunk `[a, a + 2000)`, let
`M = lcm(a, …, a + 1999)`; a first pass computes `a! % M` and `!a % M`, then a second pass carries
`f = i! % M` and `s = !i % M` across the chunk and tests `s % i ≠ 0`; since `i ∣ M`,
`s % i = !i % i`. The numbers stay below `M` (a few KB), and the kernel uses its GMP-accelerated
arithmetic on them. The single-pass loop and its correctness lemma are adapted from
proofs/Kurepa.kurepa_conjecture.R1.H1.lean (credit Michael Siebert and @wispiANt). Each chunk is a
separate `def … : PLift … := ⟨by decide +kernel⟩`, so the chunks are checked one at a time and
memory stays flat; that trick is from proofs/OeisA111291.colton_conjecture.R1.H1.lean (credit
@Genbox). -/

namespace OMA.OeisA350523H1

open OMA.S_oeis_a350523

/-- `lcmR a k = lcm(a, …, a + k - 1)`. -/
def lcmR (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => Nat.lcm (a + k) (lcmR a k)

lemma dvd_lcmR (a k : ℕ) : ∀ n, a ≤ n → n < a + k → n ∣ lcmR a k := by
  induction k with
  | zero => omega
  | succ k ih =>
    intro n h1 h2
    rcases (show n = a + k ∨ n < a + k by omega) with rfl | h3
    · exact Nat.dvd_lcm_left _ _
    · exact (ih n h1 h3).trans (Nat.dvd_lcm_right _ _)

lemma step_f (M i : ℕ) : i.factorial % M * (i + 1) % M = (i + 1).factorial % M := by
  rw [Nat.mod_mul_mod, Nat.factorial_succ, mul_comm]

lemma step_s (M i : ℕ) :
    (leftFactorial i % M + i.factorial % M) % M = leftFactorial (i + 1) % M := by
  rw [← Nat.add_mod, leftFactorial, leftFactorial, Finset.sum_range_succ]

/-- `pre M k i f s` runs `k` steps of `(i, f, s) ↦ (i + 1, f * (i + 1) % M, (s + f) % M)`. -/
def pre (M : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, f, s => (f, s)
  | k + 1, i, f, s => pre M k (i + 1) (f * (i + 1) % M) ((s + f) % M)

lemma pre_spec (M k : ℕ) : ∀ i, pre M k i (i.factorial % M) (leftFactorial i % M) =
    ((i + k).factorial % M, leftFactorial (i + k) % M) := by
  induction k with
  | zero => intro i; rfl
  | succ k ih =>
    intro i
    rw [pre, step_f, step_s, ih, show i + 1 + k = i + (k + 1) by omega]

/-- `loop M k i f s`: with `f = i! % M` and `s = !i % M`, checks `!j % j ≠ 0` for `i ≤ j < i + k`. -/
def loop (M : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k + 1, i, f, s => !(s % i).beq 0 && loop M k (i + 1) (f * (i + 1) % M) ((s + f) % M)

lemma loop_spec (M k : ℕ) : ∀ i, loop M k i (i.factorial % M) (leftFactorial i % M) →
    ∀ n, i ≤ n → n < i + k → n ∣ M → leftFactorial n % n ≠ 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    intro i h n h1 h2 hM
    simp only [loop, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h1.eq_or_lt with rfl | h3
    · rw [← Nat.mod_mod_of_dvd _ hM]
      exact Nat.ne_of_beq_eq_false h.1
    · refine ih _ ?_ n h3 (by omega) hM
      rw [← step_f, ← step_s]
      exact h.2

/-- The check of the chunk `[a, a + k)`. -/
def chunk (a k : ℕ) : Bool :=
  let M := lcmR a k
  let fs := pre M a 0 (1 % M) (0 % M)
  loop M k a fs.1 fs.2

lemma chunk_spec (a k : ℕ) (h : chunk a k = true) :
    ∀ n, a ≤ n → n < a + k → leftFactorial n % n ≠ 0 := by
  intro n h1 h2
  have e := pre_spec (lcmR a k) a 0
  rw [Nat.factorial_zero, show leftFactorial 0 = 0 by simp [leftFactorial], Nat.zero_add] at e
  dsimp only [chunk] at h
  rw [e] at h
  exact loop_spec _ k a h n h1 h2 (dvd_lcmR a k n h1 h2)

def c0 : PLift (chunk 3 2000 = true) := ⟨by decide +kernel⟩
def c1 : PLift (chunk 2003 2000 = true) := ⟨by decide +kernel⟩
def c2 : PLift (chunk 4003 2000 = true) := ⟨by decide +kernel⟩
def c3 : PLift (chunk 6003 2000 = true) := ⟨by decide +kernel⟩
def c4 : PLift (chunk 8003 2000 = true) := ⟨by decide +kernel⟩
def c5 : PLift (chunk 10003 2000 = true) := ⟨by decide +kernel⟩
def c6 : PLift (chunk 12003 2000 = true) := ⟨by decide +kernel⟩
def c7 : PLift (chunk 14003 2000 = true) := ⟨by decide +kernel⟩
def c8 : PLift (chunk 16003 2000 = true) := ⟨by decide +kernel⟩
def c9 : PLift (chunk 18003 2000 = true) := ⟨by decide +kernel⟩
def c10 : PLift (chunk 20003 2000 = true) := ⟨by decide +kernel⟩
def c11 : PLift (chunk 22003 2000 = true) := ⟨by decide +kernel⟩
def c12 : PLift (chunk 24003 2000 = true) := ⟨by decide +kernel⟩
def c13 : PLift (chunk 26003 2000 = true) := ⟨by decide +kernel⟩
def c14 : PLift (chunk 28003 2000 = true) := ⟨by decide +kernel⟩
def c15 : PLift (chunk 30003 2000 = true) := ⟨by decide +kernel⟩
def c16 : PLift (chunk 32003 2000 = true) := ⟨by decide +kernel⟩
def c17 : PLift (chunk 34003 2000 = true) := ⟨by decide +kernel⟩
def c18 : PLift (chunk 36003 2000 = true) := ⟨by decide +kernel⟩
def c19 : PLift (chunk 38003 2000 = true) := ⟨by decide +kernel⟩
def c20 : PLift (chunk 40003 2000 = true) := ⟨by decide +kernel⟩
def c21 : PLift (chunk 42003 2000 = true) := ⟨by decide +kernel⟩
def c22 : PLift (chunk 44003 2000 = true) := ⟨by decide +kernel⟩
def c23 : PLift (chunk 46003 2000 = true) := ⟨by decide +kernel⟩
def c24 : PLift (chunk 48003 2000 = true) := ⟨by decide +kernel⟩

lemma all (j : ℕ) (hj : j < 25) : chunk (3 + 2000 * j) 2000 = true := by
  interval_cases j
  · exact c0.down
  · exact c1.down
  · exact c2.down
  · exact c3.down
  · exact c4.down
  · exact c5.down
  · exact c6.down
  · exact c7.down
  · exact c8.down
  · exact c9.down
  · exact c10.down
  · exact c11.down
  · exact c12.down
  · exact c13.down
  · exact c14.down
  · exact c15.down
  · exact c16.down
  · exact c17.down
  · exact c18.down
  · exact c19.down
  · exact c20.down
  · exact c21.down
  · exact c22.down
  · exact c23.down
  · exact c24.down

end OMA.OeisA350523H1

theorem OMA.solution : OMA.R_oeis_a350523_R1.H1 := by
  intro p hp _ hle hdvd
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  exact OMA.OeisA350523H1.chunk_spec _ 2000 (OMA.OeisA350523H1.all ((p - 3) / 2000) (by omega))
    p (by omega) (by omega) (Nat.mod_eq_zero_of_dvd hdvd)
