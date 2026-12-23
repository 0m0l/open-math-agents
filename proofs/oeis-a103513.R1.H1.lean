import OMAReductions.R_oeis_a103513_R1

namespace OMA.OeisA103513Bounded

-- A certificate for the zero-based prime index, the primorial difference, and its primality.
private theorem witness {k p e q : ℕ} (hp : p.Prime)
    (hindex : Nat.count Nat.Prime p = k - 1)
    (hvalue : primorial p / 2 - 2 ^ e = q) (hq : q.Prime) :
    ∃ n : ℕ, (primorial (Nat.nth Nat.Prime (k - 1)) / 2 - 2 ^ n).Prime := by
  have hnth := Nat.nth_count hp
  rw [hindex] at hnth
  exact ⟨e, by rwa [hnth, hvalue]⟩

-- The listed factors account for every prime divisor of p - 1.
private theorem lucas_certificate (p g : ℕ) (factors : List ℕ)
    (hproduct : factors.prod = p - 1)
    (hprime : ∀ q ∈ factors, Nat.Prime q)
    (hpower : (g : ZMod p) ^ (p - 1) = 1)
    (hproper : ∀ q ∈ factors, (g : ZMod p) ^ ((p - 1) / q) ≠ 1) : p.Prime := by
  apply lucas_primality p (g : ZMod p) hpower
  intro q hq hdiv
  apply hproper q
  exact mem_list_primes_of_dvd_prod hq.prime (fun q' hq' => (hprime q' hq').prime)
    (by simpa only [hproduct] using hdiv)

private theorem factor_prime : Nat.Prime 539141101 := by
  refine lucas_certificate 539141101 2 [2, 2, 3, 5, 5, 241, 7457] (by decide) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char
    all_goals decide +kernel

private theorem next_prime : Nat.Prime 3234846607 := by
  refine lucas_certificate 3234846607 3 [2, 3, 539141101] (by decide) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · decide
    · decide
    · exact factor_prime
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> reduce_mod_char
    all_goals decide +kernel

private theorem largest_prime : Nat.Prime 100280245063 := by
  refine lucas_certificate 100280245063 3 [2, 3, 3371, 4957987] (by decide) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> reduce_mod_char
    all_goals decide +kernel

end OMA.OeisA103513Bounded

open OMA.OeisA103513Bounded in
theorem OMA.solution : OMA.R_oeis_a103513_R1.H1 := by
  intro k hk hk'
  interval_cases k
  · exact witness (k := 2) (p := 3) (e := 0) (q := 2) (by decide) (by decide) (by decide) (by decide)
  · exact witness (k := 3) (p := 5) (e := 1) (q := 13) (by decide) (by decide) (by decide) (by decide)
  · exact witness (k := 4) (p := 7) (e := 1) (q := 103) (by decide) (by decide) (by decide) (by decide)
  · exact witness (k := 5) (p := 11) (e := 1) (q := 1153) (by decide) (by decide) (by decide) (by norm_num)
  · exact witness (k := 6) (p := 13) (e := 1) (q := 15013) (by decide) (by decide) (by decide) (by norm_num)
  · exact witness (k := 7) (p := 17) (e := 1) (q := 255253) (by decide) (by decide) (by decide) (by norm_num)
  · exact witness (k := 8) (p := 19) (e := 1) (q := 4849843) (by decide) (by decide) (by decide) (by norm_num)
  · exact witness (k := 9) (p := 23) (e := 1) (q := 111546433) (by decide) (by decide) (by decide) (by norm_num)
  · exact witness (k := 10) (p := 29) (e := 3) (q := 3234846607) (by decide) (by decide) (by decide) next_prime
  · exact witness (k := 11) (p := 31) (e := 1) (q := 100280245063) (by decide) (by decide) (by decide) largest_prime
