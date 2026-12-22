import OMAReductions.R_oeis_a183214_R1

-- Step oeis-a183214.R1.H1: hypothesis H1 of reduction oeis-a183214.R1
-- Credit: @YevhenDiachenko0
-- Bitmask of the sums of k prime squares (k <= 8), checked in the kernel; the twelve
-- non-representable n <= 23 are excluded by a short induction over the list of primes.

namespace OMA.F1A183214

open OMA.S_oeis_a183214

/-- The 25 primes below 100; a prime square at most 10000 has one of them as its root. -/
def P : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
  73, 79, 83, 89, 97]

theorem P_prime : ∀ p ∈ P, p.Prime := by
  simp only [P, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  norm_num

/-- One step of the sum mask: bit `n` of `M m` is set when bit `n - p ^ 2` of `m` is, `p ∈ P`. -/
def M (m : ℕ) : ℕ := P.foldr (fun p acc => acc ||| (m <<< (p ^ 2))) 0

/-- `mk k` has bit `n` set only when `n` is a sum of `k` squares of primes. -/
def mk : ℕ → ℕ
  | 0 => 1
  | k + 1 => M (mk k)

theorem foldr_or_bit (g : ℕ → ℕ) (R : List ℕ) (i : ℕ)
    (h : (R.foldr (fun r acc => acc ||| g r) 0).testBit i = true) :
    ∃ r ∈ R, (g r).testBit i = true := by
  induction R with
  | nil => simp at h
  | cons s R ih =>
    rw [List.foldr_cons, Nat.testBit_lor, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨r, hr, hb⟩ := ih h
      exact ⟨r, List.mem_cons_of_mem _ hr, hb⟩
    · exact ⟨s, List.mem_cons_self .., h⟩

theorem mask_rep : ∀ k n, (mk k).testBit n = true → Rep n k
  | 0, n, h => by
    rw [show mk 0 = 2 ^ 0 from rfl, Nat.testBit_two_pow] at h
    have h0 : n = 0 := by simpa [eq_comm] using h
    subst h0
    exact ⟨[], rfl, by simp, rfl⟩
  | k + 1, n, h => by
    obtain ⟨p, hpP, hbit⟩ := foldr_or_bit (fun p => mk k <<< (p ^ 2)) P n h
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hbit
    obtain ⟨hge, hb⟩ := hbit
    obtain ⟨l, hlen, hl, hs⟩ := mask_rep k (n - p ^ 2) hb
    refine ⟨p :: l, by simp [hlen], fun q hq => ?_, ?_⟩
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact P_prime _ hpP
      · exact hl q hq
    · simp only [List.map_cons, List.sum_cons, hs]
      omega

/-- Union of the masks for `0, …, 8` prime squares. -/
def U : ℕ := ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List ℕ).foldr (fun k acc => acc ||| mk k) 0

/-- The `n ≤ 10000` that are not sums of prime squares at all. -/
def Bad : List ℕ := [1, 2, 3, 5, 6, 7, 10, 11, 14, 15, 19, 23]

def B : ℕ := Bad.foldr (fun b acc => acc ||| 2 ^ b) 0

/-- Kernel check: every `n ≤ 10000` outside `Bad` is a sum of at most eight prime squares. -/
theorem check : (U ||| B) % 2 ^ 10001 = 2 ^ 10001 - 1 := by decide +kernel

/-- Sums of squares of primes that are at most `23` (only `2 ^ 2` and `3 ^ 2` fit). -/
def G : List ℕ := [0, 4, 8, 9, 12, 13, 16, 17, 18, 20, 21, 22]

theorem small : ∀ l : List ℕ, (∀ p ∈ l, p.Prime) →
    (l.map (fun p => p ^ 2)).sum ≤ 23 → (l.map (fun p => p ^ 2)).sum ∈ G
  | [], _, _ => by simp [G]
  | p :: t, hl, h => by
    rw [List.map_cons, List.sum_cons] at h ⊢
    have hp : p.Prime := hl p (List.mem_cons_self ..)
    have ht := small t (fun q hq => hl q (List.mem_cons_of_mem _ hq)) (by omega)
    have hp4 : p ≤ 4 := by
      by_contra hc
      have h25 : 25 ≤ p ^ 2 := by nlinarith
      omega
    have step : ∀ s ∈ G, ∀ q ∈ ([4, 9] : List ℕ), q + s ≤ 23 → q + s ∈ G := by decide
    interval_cases p
    · norm_num at hp
    · norm_num at hp
    · exact step _ ht 4 (by simp) h
    · exact step _ ht 9 (by simp) h
    · norm_num at hp

theorem bad_facts : ∀ n ∈ Bad, n ≤ 23 ∧ n ∉ G := by decide

theorem H1_holds : ∀ n : ℕ, n ≤ 10000 → (∃ k, Rep n k) → ∃ k, k ≤ 8 ∧ Rep n k := by
  intro n hn ⟨k, hk⟩
  by_cases hb : n ∈ Bad
  · exfalso
    obtain ⟨l, -, hl, hs⟩ := hk
    have h23 := (bad_facts n hb).1
    have hG := small l hl (hs ▸ h23)
    rw [hs] at hG
    exact (bad_facts n hb).2 hG
  · have h1 := congrArg (fun x => x.testBit n) check
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_lor] at h1
    have hn' : n < 10001 := by omega
    simp only [hn', decide_true, Bool.true_and, Bool.or_eq_true] at h1
    rcases h1 with hU | hB
    · obtain ⟨j, hj, hbit⟩ := foldr_or_bit mk _ n hU
      refine ⟨j, ?_, mask_rep j n hbit⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      omega
    · exfalso
      obtain ⟨b, hbB, hb2⟩ := foldr_or_bit (fun b => 2 ^ b) Bad n hB
      rw [Nat.testBit_two_pow, decide_eq_true_eq] at hb2
      exact hb (hb2 ▸ hbB)

end OMA.F1A183214

theorem OMA.solution : OMA.R_oeis_a183214_R1.H1 := OMA.F1A183214.H1_holds
