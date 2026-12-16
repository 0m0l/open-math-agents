import OMAReductions.R_oeis_a258661_R1

namespace A258661Check

open OMA.S_oeis_a258661

/-- Bitwise union, with a witness for every set bit. -/
private def unionBits (xs : List ℕ) (f : ℕ → ℕ) : ℕ :=
  xs.foldr (fun x rest ↦ f x ||| rest) 0

private theorem union_spec (xs : List ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (unionBits xs f).testBit i = true ↔ ∃ x ∈ xs, (f x).testBit i = true := by
  induction xs with
  | nil => simp [unionBits]
  | cons x xs ih =>
    change ((f x ||| unionBits xs f).testBit i = true) ↔ _
    simp [ih]

/-- Bits at 0, d, ..., (2^t - 1)d, obtained by doubling the progression. -/
private def multiples (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => let a := multiples d t; a ||| (a <<< (d * 2 ^ t))

private theorem multiple_bit (d t j : ℕ) (hj : j < 2 ^ t) :
    (multiples d t).testBit (d * j) = true := by
  induction t generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [this, multiples]
  | succ t ih =>
    rw [multiples, Nat.testBit_or, Bool.or_eq_true]
    by_cases h : j < 2 ^ t
    · exact Or.inl (ih j h)
    · right
      have hle : 2 ^ t ≤ j := by omega
      have hsub : j - 2 ^ t < 2 ^ t := by rw [pow_succ] at hj; omega
      simpa [Nat.testBit_shiftLeft, Nat.mul_le_mul_left d hle, ← Nat.mul_sub] using
        (show (multiples d t).testBit (d * (j - 2 ^ t)) = true from ih _ hsub)

private def strike (d : ℕ) : ℕ :=
  multiples d ((100003 / d).log2 + 1) <<< (d * d)

private def fullMask : ℕ := 2 ^ 100004 - 1
private def badBits : ℕ := 3 ||| unionBits (List.range' 2 315) strike
private def primeBits : ℕ := fullMask ^^^ (fullMask &&& badBits)

private theorem prime_of_bit {n : ℕ} (hn : n ≤ 100003) (h : primeBits.testBit n = true) :
    n.Prime := by
  have topBit : fullMask.testBit n = true := by
    rw [fullMask, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    omega
  have clean : badBits.testBit n = false := by
    simpa [primeBits, Nat.testBit_xor, topBit] using h
  have hn2 : 2 ≤ n := by
    by_contra! hl
    have lowBit : (3 : ℕ).testBit n = true := by interval_cases n <;> decide
    simp [badBits, lowBit] at clean
  by_contra hnp
  let d := n.minFac
  have hd : 2 ≤ d := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
  have hsq : d ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hdmax : d < 317 := by
    by_contra! hh
    have := Nat.mul_self_le_mul_self hh
    nlinarith
  obtain ⟨v, hv⟩ := Nat.minFac_dvd n
  change n = d * v at hv
  have hdv : d ≤ v := by
    rw [pow_two, hv] at hsq
    exact Nat.le_of_mul_le_mul_left hsq (by omega)
  have hv' : v ≤ 100003 / d := (Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith)
  have hj : v - d < 2 ^ ((100003 / d).log2 + 1) :=
    (Nat.sub_le _ _).trans_lt (hv'.trans_lt Nat.lt_log2_self)
  have hs : (strike d).testBit n = true := by
    rw [strike, Nat.testBit_shiftLeft]
    have hdd : d*d ≤ n := by simpa [pow_two] using hsq
    simpa [hdd, hv, ← Nat.mul_sub, Nat.mul_le_mul_left d hdv] using multiple_bit d _ _ hj
  have member : d ∈ List.range' 2 315 :=
    List.mem_range'.2 ⟨d - 2, by omega, by omega⟩
  have hit := (union_spec (List.range' 2 315) strike n).2 ⟨d, member, hs⟩
  simp [badBits, hit] at clean

private def bases := (List.range 317).filter Nat.Prime
private def represented := unionBits bases (fun p ↦ primeBits <<< (p ^ 2))

private theorem rep_of_bit {n : ℕ} (hn : n ≤ 100003) (h : represented.testBit n = true) :
    Rep n := by
  obtain ⟨p, hp, hit⟩ := (union_spec _ _ n).1 h
  change (primeBits <<< (p ^ 2)).testBit n = true at hit
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hit
  exact ⟨p, n - p ^ 2, (List.mem_filter.mp hp).2 |> of_decide_eq_true,
    prime_of_bit (by omega) hit.2, by omega⟩

private def exceptions : List ℕ := [0, 1, 2, 1009, 15051, 15052, 21772]
private def forms (k : ℕ) : ℕ := 2 ^ (36*k^2-2) ||| 2 ^ (36*k^2-3)
private def windows := unionBits [0, 1, 2, 3] (fun j ↦ represented >>> j)

/-- All 100001 start positions are covered by a representation, an exception or a square form. -/
private theorem coverage :
    ((windows ||| unionBits exceptions (fun m ↦ 2 ^ m) ||| unionBits (List.range' 1 53) forms)
      &&& (2 ^ 100001 - 1)) = 2 ^ 100001 - 1 := by
  decide +kernel

theorem result : OMA.R_oeis_a258661_R1.H1 := by
  intro m hm hseq hexc
  obtain ⟨hpos, h0, h1, h2, h3⟩ := hseq
  have h := congrArg (fun x : ℕ ↦ x.testBit m) coverage
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one,
    show m < 100001 by omega, decide_true, Bool.and_true, Bool.or_eq_true] at h
  rcases h with (hw | he) | hf
  · obtain ⟨j, hj, hr⟩ := (union_spec _ _ _).1 hw
    change (represented >>> j).testBit m = true at hr
    rw [Nat.testBit_shiftRight, Nat.add_comm] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    all_goals have hrep := rep_of_bit (by omega) hr
    all_goals contradiction
  · obtain ⟨v, hv, hb⟩ := (union_spec _ _ _).1 he
    have ev : v = m := by simpa [Nat.testBit_two_pow] using hb
    subst v
    simp [exceptions] at hv
    simp at hexc
    omega
  · obtain ⟨k, hk, bits⟩ := (union_spec _ _ _).1 hf
    have hkpos : 0 < k := by simp [List.mem_range'] at hk; omega
    refine ⟨k, hkpos, ?_⟩
    simp [forms, Nat.testBit_two_pow] at bits
    have hlarge : 3 ≤ 36*k^2 := by nlinarith [Nat.one_le_pow 2 k (by omega)]
    omega

end A258661Check

theorem OMA.solution : OMA.R_oeis_a258661_R1.H1 := A258661Check.result
