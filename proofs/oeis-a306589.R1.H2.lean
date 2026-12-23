import OMAReductions.R_oeis_a306589_R1

/-!
# `a 6 = 27438` (step `oeis-a306589.R1.H2`)

The reduction `oeis-a306589.R1` splits the merged problem `oeis-a306589` into its two
conjuncts. This file adapts the merged proof of the whole problem
(`proofs/oeis-a306589.lean`, by @my-other-github-account; replay at
https://github.com/my-other-github-account/oeis-a306589-proof) to the conjunct `a 6 = 27438`:
a bitset search shows every `i < 27438` is a sum of exactly 5 terms and `27438` of exactly 6,
and the modular sieve of the merged proof shows `27438` is no sum of fewer than 6 terms.
-/
-- Credit: @my-other-github-account. Conjecture: Eric Rowland. Statement: @max-otc.
-- Proof and replay: https://github.com/my-other-github-account/oeis-a306589-proof
open OMA.S_oeis_a306589

def foldBits (xs : List ℕ) : ℕ := xs.foldr (· ||| ·) 0

lemma bitFold (xs : List ℕ) (i : ℕ) : (foldBits xs).testBit i ↔ ∃ x ∈ xs, x.testBit i := by
  induction xs <;> simp_all [foldBits]

def posTerms := (List.range 17).flatMap fun e => [2^e,3^e] |>.filter (· ≤ 65536)

lemma goodTerm (t : ℕ) (h : t ∈ posTerms) : IsTerm t ∧ IsTerm (-t) := by
  simp [posTerms] at h
  obtain ⟨e, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := h <;> exact ⟨⟨e, by simp⟩, e, by simp⟩

-- bit `i` of `up k` is set only if `i` is a sum of exactly `k` signed terms from `posTerms`
def up : ℕ → ℕ
| 0 => 1
| k+1 => let u := up k; foldBits (posTerms.map fun t => u <<< t ||| u >>> t)

lemma up_ok (k i : ℕ) (h : (up k).testBit i) : Reach k i := by
  induction k generalizing i with
  | zero => cases Nat.testBit_one_eq_true_iff_self_eq_zero.1 h; exact rfl
  | succ k ih =>
    obtain ⟨_, hs, hb⟩ := (bitFold _ i).1 h
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    simp at hb
    rcases hb with ⟨_, hb⟩ | hb
    · exact ⟨t, (goodTerm t ht).1, by convert ih _ hb using 2; omega⟩
    · exact ⟨-t, (goodTerm t ht).2, by convert ih _ hb using 2; omega⟩

lemma interval {k n : ℕ} (hc : up k &&& 1 <<< n - 1 = 1 <<< n - 1) {i : ℕ} (hi : i < n) : Reach k i :=
  up_ok k i (by simpa [hi, Nat.one_shiftLeft] using congrArg (Nat.testBit · i) hc)

def M : ℤ := 10087262640
def orb (b : ℤ) := (List.range 42).flatMap fun i => [b^i % M, -b^i % M]

lemma inOrb (b c : ℤ) (h : c % M ∈ orb b ∧ ∀ x ∈ orb b, x * b % M ∈ orb b) (e : ℕ) : c * b^e % M ∈ orb b := by
  induction e with
  | zero => simpa using h.1
  | succ e ih => rw [pow_succ, ← mul_assoc, ← ((Int.mod_modEq _ M).mul_right b).eq]; exact h.2 _ ih

def rs := 0 :: orb 2 ++ orb 3

set_option maxRecDepth 9999 in
lemma inRs {t : ℤ} (h : IsTerm t) : t % M ∈ rs := by
  have := inOrb 2 1 (by decide_cbv)
  have := inOrb 2 (-1) (by decide_cbv)
  have := inOrb 3 1 (by decide_cbv)
  have := inOrb 3 (-1) (by decide_cbv)
  obtain ⟨e, h|h|h|h⟩ := h <;> simp_all [rs]

def ix (m : ℕ) (z : ℤ) := (z % m).toNat
def rot (m u r : ℕ) := (u <<< r ||| u >>> (m - r)) &&& 1 <<< m - 1
def bits (m : ℕ) : ℕ → ℕ
| 0 => 1
| k+1 => let u := bits m k; foldBits (rs.map fun r => rot m u (ix m r))

lemma roll {m u : ℕ} (hm : 0 < m) {x t : ℤ} (h : u.testBit (ix m x)) : (rot m u (ix m t)).testBit (ix m (x + t)) := by
  have p : (0:ℤ) < m := by omega
  have b (z : ℤ) := And.intro (Int.emod_nonneg z p.ne') (Int.emod_lt_of_pos z p)
  have := b x
  have := b t
  have := b (x + t)
  have e : (x + t) % m = x % m + t % m ∨ (x + t) % m = x % m + t % m - m := by
    rw [Int.add_emod]
    by_cases c : x % m + t % m < m
    · exact .inl (Int.emod_eq_of_lt (by omega) c)
    · exact .inr (by rw [Int.emod_eq_sub_self_emod]; exact Int.emod_eq_of_lt (by omega) (by omega))
  simp [rot, Nat.one_shiftLeft]
  unfold ix at *
  rcases e with e | e
  · exact ⟨by omega, .inl ⟨by omega, by convert h using 2; omega⟩⟩
  · exact ⟨by omega, .inr (by convert h using 2; omega)⟩

lemma peel {k : ℕ} {z : ℤ} : ∀ {j}, j ≤ k + 1 → Reach j z → ∃ t, t % M ∈ rs ∧ ∃ l ≤ k, Reach l (z - t)
| 0, _, h => ⟨0, by simp [rs], 0, by omega, by simpa⟩
| j+1, _, ⟨t, ht, h⟩ => ⟨t, inRs ht, j, by omega, h⟩

lemma bitsOk {m : ℕ} (hm : 0 < m) (hd : (m:ℤ) ∣ M) (k : ℕ) {j : ℕ} (hj : j ≤ k) {z : ℤ} (hz : Reach j z) : (bits m k).testBit (ix m z) := by
  induction k generalizing j z with
  | zero => cases Nat.le_zero.1 hj; cases hz; simp [bits, ix]
  | succ k ih =>
    obtain ⟨t, ht, l, hl, hr⟩ := peel hj hz
    exact (bitFold _ _).2 ⟨_, List.mem_map.2 ⟨_, ht, rfl⟩, by simpa [ix, Int.emod_emod_of_dvd _ hd] using roll hm (ih hl hr) (t := t)⟩

def mods : List ℕ := [32760,24528,21840,55188,177156,65520,199290,58254,75924,49932,8208,106288,132867]
def okrow (x : ℤ) := rs.all fun y => mods.any fun m => decide (0 < m ∧ M % m = 0) && !(bits m 3).testBit (ix m (27438 - x - y))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma key : a 6 = 27438 := by
  refine IsLeast.csInf_eq ⟨⟨by decide, up_ok 6 27438 (by rfl), fun j hj h => ?_⟩, fun m h => not_lt.1 fun hm => h.2.2 5 (by decide) (interval (by rfl) hm)⟩
  obtain ⟨x, hx, l, hl, h⟩ := peel (k := 4) (by omega) h
  obtain ⟨y, hy, l, hl, h⟩ := peel (k := 3) hl h
  have : rs.all okrow := by rfl
  obtain ⟨m, -, hm⟩ := List.any_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 this _ hx) _ hy)
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hm
  have hd := Int.dvd_of_emod_eq_zero hm.1.2
  have := bitsOk hm.1.1 hd 3 hl h
  rw [ix, ((((Int.mod_modEq x M).sub_left 27438).sub (Int.mod_modEq y M)).of_dvd hd).eq] at hm
  simp_all [ix]

theorem OMA.solution : OMA.R_oeis_a306589_R1.H2 := key
