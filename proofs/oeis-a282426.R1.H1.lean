import OMAReductions.R_oeis_a282426_R1

-- Credit: @ToshikiShimizu
-- Shorter proof: @qwe75983

/-!
# A282426, positivity up to 10000

Only soundness of the bitset is needed. Each set bit yields a representation.
The kernel checks that shifting away bit zero leaves the required run of ones.
-/

open OMA.S_oeis_a282426

namespace A282426

/-- Each allowed translation of a set of natural numbers is a shift of its bitset. -/
private def shifts (b : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => shifts b f m ||| (b <<< f m)

private theorem read_shift {b n m : ℕ} {f : ℕ → ℕ}
    (h : (shifts b f m).testBit n = true) :
    ∃ i < m, ∃ j, b.testBit j = true ∧ n = j + f i := by
  induction m with
  | zero => simp [shifts] at h
  | succ m ih =>
    simp only [shifts, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with prev | last
    · obtain ⟨i, hi, rest⟩ := ih prev
      exact ⟨i, Nat.lt_succ_of_lt hi, rest⟩
    · simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at last
      exact ⟨m, Nat.lt_succ_self _, n - f m, last.2, (Nat.sub_add_cancel last.1).symm⟩

private def sums : ℕ :=
  let fourths := shifts 1 (fun x => x ^ 4) 11
  let pairs := shifts fourths (fun y => 4 * y ^ 2) 51
  let triples := shifts pairs (fun z => z ^ 2) 101
  shifts triples (fun k => 3 ^ k) 5

private theorem covered (n : ℕ) (hn : 0 < n) (hu : n ≤ 10000) :
    sums.testBit n = true := by
  have check : (sums >>> 1) % 2 ^ 10000 = 2 ^ 10000 - 1 := by decide +kernel
  have bit := congrArg (fun b : ℕ => b.testBit (n - 1)) check
  have lt : n - 1 < 10000 := by omega
  simpa only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    show 1 + (n - 1) = n by omega, lt, decide_true, Bool.true_and] using bit

private theorem finiteReps (n : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  apply ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod
    ((Set.finite_Iic n).prod (Set.finite_Iic 4)))).subset
  rintro ⟨x, y, z, k⟩ ⟨hk, he⟩
  change x ^ 4 + 4 * y ^ 2 + z ^ 2 + 3 ^ k = n at he
  have bound : x ^ 4 + 4 * y ^ 2 + z ^ 2 ≤ n := (Nat.le_add_right _ _).trans he.le
  have hx : x ≤ x ^ 4 := Nat.le_pow (by decide)
  have hy : y ≤ y ^ 2 := Nat.le_pow (by decide)
  have hz : z ≤ z ^ 2 := Nat.le_pow (by decide)
  exact ⟨show x ≤ n by omega, show y ≤ n by omega, show z ≤ n by omega, hk⟩

end A282426

open A282426

theorem OMA.solution : OMA.R_oeis_a282426_R1.H1 := by
  intro n hn hu
  apply (Set.ncard_pos (finiteReps n)).mpr
  obtain ⟨k, hk, r, hr, h₁⟩ := read_shift (covered n hn hu)
  obtain ⟨z, _, s, hs, h₂⟩ := read_shift hr
  obtain ⟨y, _, t, ht, h₃⟩ := read_shift hs
  obtain ⟨x, _, u, h, h₄⟩ := read_shift ht
  have hu0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
  exact ⟨(x, y, z, k), Nat.le_of_lt_succ hk, by
    change x ^ 4 + 4 * y ^ 2 + z ^ 2 + 3 ^ k = n
    rw [h₁, h₂, h₃, h₄, hu0, zero_add]⟩
