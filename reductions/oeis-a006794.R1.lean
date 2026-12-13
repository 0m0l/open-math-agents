import OMAStatements.S_oeis_a006794

-- Credit: @JosephCarmichael
-- Prime offsets as suggested by @perturbedmuffin in desk notes 859534 and 860216.
-- Separate the search by modular exponentiation from a divisor obstruction.
-- Neither input asks for primality of the candidate. The second is a
-- sufficient condition and is not claimed to follow from the conjecture.

namespace OMA.R_oeis_a006794_R1

/-- Find a prime offset passing a simultaneous Fermat test at all bases
up to the square of the primorial index. -/
def H1 : Prop :=
  ∀ p : ℕ, 7 ≤ p → p.Prime → (primorial p - 1).Prime →
    ∃ k : ℕ, k.Prime ∧ p < k ∧ (k : ℝ) < Real.exp 1 * p ∧
      2 ≤ primorial p - k ∧
      ∀ a : ℕ, 1 ≤ a → a ≤ p ^ 2 →
        (a : ZMod (primorial p - k)) ^ (primorial p - k - 1) = 1

/-- Exclude composite offsets for which every prime divisor has a large
common predecessor divisor with the candidate. Only integer divisibility
and gcd calculations are needed after choosing the offset. -/
def H2 : Prop :=
  ∀ p : ℕ, 7 ≤ p → p.Prime → (primorial p - 1).Prime →
    ∀ k : ℕ, k.Prime → p < k → (k : ℝ) < Real.exp 1 * p →
      ∀ u v : ℕ, 2 ≤ u → 2 ≤ v → u * v = primorial p - k →
        ∃ r : ℕ, r.Prime ∧ r ∣ u * v ∧ Nat.gcd (r - 1) (u * v - 1) < p ^ 2

/-- For any modulus passing the tests, each prime factor must support
at least B distinct roots of unity of order dividing gcd(r-1,n-1). -/
lemma many_roots {n B r : ℕ} (hn : 2 ≤ n) (hr : r.Prime) (hd : r ∣ n)
    (test : ∀ a : ℕ, 1 ≤ a → a ≤ B → (a : ZMod n) ^ (n - 1) = 1) :
    B ≤ Nat.gcd (r - 1) (n - 1) := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  have pass (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ B) :
      (a : ZMod r) ^ (n - 1) = 1 := by
    simpa only [map_pow, map_natCast, map_one] using
      congrArg (ZMod.castHom hd (ZMod r)) (test a ha hb)
  have nonzero (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ B) : (a : ZMod r) ≠ 0 := by
    intro he
    have h := pass a ha hb
    rw [he, zero_pow (by omega : n - 1 ≠ 0)] at h
    exact zero_ne_one h
  have hB : B < r := lt_of_not_ge fun h =>
    nonzero r hr.pos h (ZMod.natCast_self r)
  let g := Nat.gcd (r - 1) (n - 1)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt hr.one_lt)
  let roots := Polynomial.nthRoots g (1 : ZMod r)
  calc
    B = (Finset.Icc 1 B).card := by rw [Nat.card_Icc]; omega
    _ ≤ roots.toFinset.card := by
      apply Finset.card_le_card_of_injOn (fun a : ℕ => (a : ZMod r))
      · intro a ha
        obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp ha
        apply Multiset.mem_toFinset.mpr
        apply (Polynomial.mem_nthRoots hg).mpr
        exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd
          (ZMod.orderOf_dvd_card_sub_one (nonzero a ha hb))
          (orderOf_dvd_of_pow_eq_one (pass a ha hb)))
      · intro a ha b hb he
        have eq := congrArg ZMod.val he
        rwa [ZMod.val_natCast_of_lt ((Finset.mem_Icc.mp ha).2.trans_lt hB),
          ZMod.val_natCast_of_lt ((Finset.mem_Icc.mp hb).2.trans_lt hB)] at eq
    _ ≤ roots.card := roots.toFinset_card_le
    _ ≤ g := Polynomial.card_nthRoots _ _

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a006794.main := by
  intro search bound p hp hP
  by_cases h : 7 ≤ p
  · obtain ⟨k, hk, hlo, hhi, hn, ht⟩ := search p h hp hP
    refine ⟨primorial p - k, ?_, by have := hp.two_le; omega, ?_⟩
    · apply Nat.prime_iff_not_exists_mul_eq.mpr
      refine ⟨hn, ?_⟩
      rintro ⟨u, v, hu, hv, he⟩
      have hu' : 2 ≤ u := by
        by_contra! hsmall
        interval_cases u <;> simp at he <;> omega
      have hv' : 2 ≤ v := by
        by_contra! hsmall
        interval_cases v <;> simp at he <;> omega
      obtain ⟨r, hr, hd, hg⟩ := bound p h hp hP k hk hlo hhi u v hu' hv' he
      rw [he] at hd hg
      exact (many_roots hn hr hd ht).not_gt hg
    · rw [Nat.cast_sub (show k ≤ primorial p by omega)]
      linarith
  · have h2 := hp.two_le
    have h6 : p ≤ 6 := by omega
    interval_cases p
    · exact absurd hP (by decide)
    · refine ⟨3, by decide, by decide, ?_⟩
      rw [show primorial 3 = 6 by decide]
      norm_num
      linarith [Real.exp_one_gt_two]
    · exact absurd hp (by decide)
    · refine ⟨23, by decide, by decide, ?_⟩
      rw [show primorial 5 = 30 by decide]
      norm_num
      linarith [Real.exp_one_gt_two]
    · exact absurd hp (by decide)

end OMA.R_oeis_a006794_R1
