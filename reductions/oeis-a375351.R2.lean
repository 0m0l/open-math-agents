import OMAStatements.S_oeis_a375351

-- Reduction oeis-a375351.R2
-- Credit: @faddat
/-!
Use a finite list of prime certificates through 700, and handle the prime
case of 2n-3 for every n. For the remaining n, search for a finite prefix s
and a pair u,v of complementary divisors of 4AB. The integers u and v
give the last two candidate primes via (B-A)(q+2)=u+2A and similarly for r.

The two cases have different local constraints. If 3 divides n the target
is a 3-adic unit. In a solution all primes exceed 3 for these large n,
and both residue classes 1 and 2 must occur to cancel the factors of 3.
If 3 does not divide n then one side of the target has a factor of 3,
forcing the corresponding class. The other prime is then unrestricted.

The earlier R1 by accorneroluca reports certificates through 112. The
certificates below were found independently by searching ordered prime
lists with a telescoping bound and solving for the last denominator.
-/

namespace OMA.R_oeis_a375351_R2

def H1 : Prop := ∀ n : ℕ, 700 < n → 3 ∣ n → ¬ (2*n-3).Prime →
    ∃ (s : Finset ℕ) (q r u v : ℕ),
      (∀ p ∈ s, Nat.Prime p) ∧ q.Prime ∧ r.Prime ∧ q ∉ s ∧ r ∉ s ∧ q ≠ r ∧
      (q%3 = 1 ∧ r%3 = 2) ∧
      let A := (2*n-1) * ∏ p ∈ s, (p+4)
      let B := (2*n+1) * ∏ p ∈ s, (p+2)
      A < B ∧ u*v = 4*A*B ∧
        B*(q+2) = A*(q+4)+u ∧ B*(r+2) = A*(r+4)+v

def H2 : Prop := ∀ n : ℕ, 700 < n → ¬ 3 ∣ n → ¬ (2*n-3).Prime →
    ∃ (s : Finset ℕ) (q r u v : ℕ),
      (∀ p ∈ s, Nat.Prime p) ∧ q.Prime ∧ r.Prime ∧ q ∉ s ∧ r ∉ s ∧ q ≠ r ∧
      ((3 ∣ 2*n-1 → q%3 = 1) ∧ (3 ∣ 2*n+1 → q%3 = 2)) ∧
      let A := (2*n-1) * ∏ p ∈ s, (p+4)
      let B := (2*n+1) * ∏ p ∈ s, (p+2)
      A < B ∧ u*v = 4*A*B ∧
        B*(q+2) = A*(q+4)+u ∧ B*(r+2) = A*(r+4)+v




/-- Each y is p+2, so distinct odd primes give the spacing in hs. -/
theorem telescoping (ys : List ℚ) (x : ℚ) (hx : 0 < x)
    (hs : ys.Pairwise (fun a b => a + 2 ≤ b)) (hl : ∀ y ∈ ys, x ≤ y) :
    (ys.map (fun y => (y+2)/y)).prod ≤ (x + 2 * ys.length) / x := by
  induction ys generalizing x with
  | nil => simp [hx.ne']
  | cons y ys ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hs
    have hxy := hl y (by simp)
    have hy : 0 < y := hx.trans_le hxy
    have hxp : 0 < x+2 := by positivity
    have hfirst : (y+2)/y ≤ (x+2)/x := by
      rw [div_le_div_iff₀ hy hx]
      nlinarith
    have hrest := ih (x+2) hxp htail (fun z hz => by linarith [hhead z hz])
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ (y+2)/y * ((x+2 + 2 * ys.length)/(x+2)) :=
        mul_le_mul_of_nonneg_left hrest (by positivity)
      _ ≤ (x+2)/x * ((x+2 + 2 * ys.length)/(x+2)) :=
        mul_le_mul_of_nonneg_right hfirst (by positivity)
      _ = _ := by field_simp; ring

/-- For residual target (A+2D)/A with k factors left, start with x ≤ kA/D. -/
theorem search_bound (ys : List ℚ) (x A D : ℚ) (hx : 0 < x) (ha : 0 < A)
    (hs : ys.Pairwise (fun a b => a + 2 ≤ b)) (hl : ∀ y ∈ ys, x ≤ y)
    (h : (ys.map (fun y => (y+2)/y)).prod = (A+2*D)/A) :
    D*x ≤ ys.length*A := by
  have he := telescoping ys x hx hs hl
  rw [h, div_le_div_iff₀ ha hx] at he
  nlinarith

/-- Reduce two remaining denominators to a divisor pair over the integers. -/
theorem last_two (A D x y : ℤ) (hd : 0 < D) :
    A*(x+2)*(y+2) = (A+2*D)*x*y ↔
      (D*x-A)*(D*y-A) = A*(A+2*D) := by
  have k : 2 * ((D*x-A)*(D*y-A)-A*(A+2*D)) =
      D*((A+2*D)*x*y-A*(x+2)*(y+2)) := by ring
  constructor
  · intro h
    rw [h, sub_self, mul_zero] at k
    omega
  · intro h
    rw [h, sub_self, mul_zero] at k
    exact (sub_eq_zero.mp ((mul_eq_zero.mp k.symm).resolve_left hd.ne')).symm



private theorem from_primes (n : ℕ) (s : Finset ℕ)
    (hp : ∀ p ∈ s, Nat.Prime p) (hm : 1 < ∏ p ∈ s, p)
    (h : (∏ p ∈ s, (((p : ℚ) + 4) / ((p : ℚ) + 2))) = (2 * (n : ℚ) + 1) / (2 * n - 1)) :
    ∃ m : ℕ, 1 < m ∧ Squarefree m ∧
      ∏ p ∈ m.primeFactors, (((p : ℚ) + 4) / ((p : ℚ) + 2)) = (2 * (n : ℚ) + 1) / (2 * n - 1) := by
  refine ⟨∏ p ∈ s, p, hm, ?_, by rw [Nat.primeFactors_prod hp]; exact h⟩
  apply Finset.squarefree_prod_of_pairwise_isCoprime (f := fun p : ℕ => p)
  · intro p hps q hqs hpq
    apply Nat.coprime_iff_isRelPrime.mp
    apply (hp p hps).coprime_iff_not_dvd.mpr
    intro hd
    exact hpq (((hp q hqs).eq_one_or_self_of_dvd p hd).resolve_left (hp p hps).ne_one)
  · exact fun p hps => (hp p hps).squarefree


set_option maxHeartbeats 6000000 in
private theorem segment_1 (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 20) :
    ∃ m : ℕ, 1 < m ∧ Squarefree m ∧
      ∏ p ∈ m.primeFactors, (((p : ℚ) + 4) / ((p : ℚ) + 2)) = (2 * (n : ℚ) + 1) / (2 * n - 1) := by
  interval_cases n
  · apply from_primes 1 {3, 5, 7, 11, 17, 53, 61}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 2 {5, 7, 31}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 3 {3}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 4 {5}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 5 {7}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 6 {17, 53, 61}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 7 {11}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 8 {13}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 9 {29, 53, 151}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 10 {17}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 11 {19}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 12 {41, 67, 211}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 13 {23}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 14 {47, 83, 241}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 15 {31, 491, 523}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 16 {29}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 17 {31}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 18 {47, 151, 773}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 19 {61, 113, 479}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 20 {37}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]

set_option maxHeartbeats 6000000 in
private theorem segment_21 (n : ℕ) (lo : 21 ≤ n) (hi : n ≤ 40) :
    ∃ m : ℕ, 1 < m ∧ Squarefree m ∧
      ∏ p ∈ m.primeFactors, (((p : ℚ) + 4) / ((p : ℚ) + 2)) = (2 * (n : ℚ) + 1) / (2 * n - 1) := by
  interval_cases n
  · apply from_primes 21 {59, 271, 383, 691, 427423}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 22 {41}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 23 {43}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 24 {73, 139, 1571}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 25 {47}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 26 {61, 367, 1103}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 27 {113, 157, 271}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 28 {53}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 29 {131, 173, 241}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 30 {79, 293, 911}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 31 {59}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 32 {61}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 33 {89, 331, 773}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 34 {131, 199, 433}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 35 {67}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 36 {127, 211, 653}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 37 {71}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 38 {73}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 39 {137, 233, 691}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 40 {113, 401, 709}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]

set_option maxHeartbeats 6000000 in
private theorem segment_41 (n : ℕ) (lo : 41 ≤ n) (hi : n ≤ 60) :
    ∃ m : ℕ, 1 < m ∧ Squarefree m ∧
      ∏ p ∈ m.primeFactors, (((p : ℚ) + 4) / ((p : ℚ) + 2)) = (2 * (n : ℚ) + 1) / (2 * n - 1) := by
  interval_cases n
  · apply from_primes 41 {79}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 42 {89, 1907, 1951}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 43 {83}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 44 {131, 433, 619}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 45 {107, 977, 997}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 46 {89}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 47 {113, 661, 1951}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 48 {131, 373, 3391}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 49 {139, 419, 1259}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 50 {97}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 51 {113, 1129, 3331}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 52 {101}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 53 {103}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 54 {127, 653, 23431}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 55 {107}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 56 {109}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 57 {157, 563, 1321}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 58 {113}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 59 {241, 401, 523}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 60 {271, 373, 491}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]

set_option maxHeartbeats 6000000 in
private theorem segment_61 (n : ℕ) (lo : 61 ≤ n) (hi : n ≤ 80) :
    ∃ m : ℕ, 1 < m ∧ Squarefree m ∧
      ∏ p ∈ m.primeFactors, (((p : ℚ) + 4) / ((p : ℚ) + 2)) = (2 * (n : ℚ) + 1) / (2 * n - 1) := by
  interval_cases n
  · apply from_primes 61 {173, 647, 1021}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 62 {157, 941, 1321}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 63 {193, 373, 5711}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 64 {241, 383, 887}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 65 {127}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 66 {241, 509, 653}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 67 {131}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 68 {241, 313, 11093}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 69 {227, 683, 691}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 70 {137}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 71 {139}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 72 {251, 479, 1069}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 73 {283, 433, 941}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 74 {271, 443, 1153}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 75 {227, 683, 2143, 2531, 1758391}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 76 {149}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 77 {151}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 78 {331, 467, 773}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 79 {173, 2063, 6121}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 80 {157}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]

set_option maxHeartbeats 6000000 in
private theorem segment_81 (n : ℕ) (lo : 81 ≤ n) (hi : n ≤ 100) :
    ∃ m : ℕ, 1 < m ∧ Squarefree m ∧
      ∏ p ∈ m.primeFactors, (((p : ℚ) + 4) / ((p : ℚ) + 2)) = (2 * (n : ℚ) + 1) / (2 * n - 1) := by
  interval_cases n
  · apply from_primes 81 {251, 593, 1789}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 82 {293, 487, 1471}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 83 {163}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 84 {191, 1733, 4507}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 85 {167}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 86 {241, 929, 1553}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 87 {241, 887, 1901}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 88 {173}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 89 {293, 691, 1249}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 90 {269, 1373, 1609, 1987, 33871}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 91 {179}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 92 {181}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 93 {383, 557, 997}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 94 {283, 941, 1307}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 95 {313, 569, 2851}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 96 {293, 571, 11383}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 97 {191}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 98 {193}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 99 {421, 593, 983}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 100 {197}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]

set_option maxHeartbeats 6000000 in
private theorem segment_101 (n : ℕ) (lo : 101 ≤ n) (hi : n ≤ 120) :
    ∃ m : ℕ, 1 < m ∧ Squarefree m ∧
      ∏ p ∈ m.primeFactors, (((p : ℚ) + 4) / ((p : ℚ) + 2)) = (2 * (n : ℚ) + 1) / (2 * n - 1) := by
  interval_cases n
  · apply from_primes 101 {199}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 102 {337, 1013, 1021}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 103 {313, 941, 1583}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 104 {491, 547, 1033}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 105 {293, 1051, 2297}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 106 {379, 631, 1913}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 107 {211}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 108 {331, 773, 2879}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 109 {401, 653, 1699}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 110 {353, 919, 1531}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 111 {397, 661, 2003}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 112 {271, 1571, 5573}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 113 {223}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 114 {227, 27011, 891493}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 115 {227}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 116 {229}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 117 {241, 7691, 22133}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 118 {233}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 119 {241, 12983, 37997}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 120 {397, 1193, 1201}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]

set_option maxHeartbeats 6000000 in
private theorem segment_121 (n : ℕ) (lo : 121 ≤ n) (hi : n ≤ 140) :
    ∃ m : ℕ, 1 < m ∧ Squarefree m ∧
      ∏ p ∈ m.primeFactors, (((p : ℚ) + 4) / ((p : ℚ) + 2)) = (2 * (n : ℚ) + 1) / (2 * n - 1) := by
  interval_cases n
  · apply from_primes 121 {239}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 122 {241}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 123 {509, 653, 1699}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 124 {443, 743, 2221}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 125 {347, 1741, 1753}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 126 {293, 1951, 12799}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 127 {251}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 128 {443, 619, 17729}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 129 {461, 773, 2311}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 130 {257}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 131 {313, 1583, 46021}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 132 {563, 787, 1321}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 133 {263}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 134 {283, 5107, 25541}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 135 {271, 18973, 729257}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 136 {269}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 137 {271}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 138 {457, 1373, 1381}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 139 {491, 829, 2693}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 140 {277}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]

set_option maxHeartbeats 6000000 in
private theorem segment_141 (n : ℕ) (lo : 141 ≤ n) (hi : n ≤ 160) :
    ∃ m : ℕ, 1 < m ∧ Squarefree m ∧
      ∏ p ∈ m.primeFactors, (((p : ℚ) + 4) / ((p : ℚ) + 2)) = (2 * (n : ℚ) + 1) / (2 * n - 1) := by
  interval_cases n
  · apply from_primes 141 {281, 48049, 240263}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 142 {281}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 143 {283}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 144 {523, 941, 1951}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 145 {593, 661, 3779}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 146 {421, 1453, 2633}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 147 {409, 1229, 6151}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 148 {293}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 149 {691, 971, 1123}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 150 {727, 941, 1103}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 151 {557, 1153, 1511}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 152 {503, 1181, 2131}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 153 {383, 2621, 3373}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 154 {431, 1129, 16883}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 155 {307}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 156 {311, 103561, 196873, 198251, 1572821}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 157 {311}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 158 {313}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 159 {569, 953, 2851}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 160 {317}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]

set_option maxHeartbeats 6000000 in
private theorem segment_161 (n : ℕ) (lo : 161 ≤ n) (hi : n ≤ 180) :
    ∃ m : ℕ, 1 < m ∧ Squarefree m ∧
      ∏ p ∈ m.primeFactors, (((p : ℚ) + 4) / ((p : ℚ) + 2)) = (2 * (n : ℚ) + 1) / (2 * n - 1) := by
  interval_cases n
  · apply from_primes 161 {509, 1237, 2887}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 162 {701, 1069, 1361}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 163 {541, 1373, 1987}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 164 {761, 1123, 1171}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 165 {421, 1783, 8933}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 166 {563, 991, 4177}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 167 {331}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 168 {601, 773, 31337}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 169 {593, 787, 67061}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 170 {337}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 171 {941, 1021, 1123}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 172 {691, 971, 2273}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 173 {523, 1171, 7283}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 174 {577, 1733, 1741}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 175 {347}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 176 {349}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 177 {919, 1531, 1571, 2207, 1773823}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 178 {353}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 179 {661, 929, 4663}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 180 {383, 8641, 13999}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]

set_option maxHeartbeats 6000000 in
private theorem segment_181 (n : ℕ) (lo : 181 ≤ n) (hi : n ≤ 200) :
    ∃ m : ℕ, 1 < m ∧ Squarefree m ∧
      ∏ p ∈ m.primeFactors, (((p : ℚ) + 4) / ((p : ℚ) + 2)) = (2 * (n : ℚ) + 1) / (2 * n - 1) := by
  interval_cases n
  · apply from_primes 181 {359}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 182 {653, 1571, 1699}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 183 {607, 1823, 1831}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 184 {659, 1103, 3301}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 185 {367}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 186 {479, 1861, 12983}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 187 {601, 1571, 2609}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 188 {373}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 189 {401, 10987, 12613}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 190 {631, 1051, 9473}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 191 {379}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 192 {601, 1913, 2341}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 193 {383}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 194 {643, 1163, 5821}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 195 {563, 1951, 3499}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 196 {389}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 197 {997, 1181, 1439}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 198 {449, 4363, 11927}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 199 {661, 1543, 2777}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 200 {397}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]

set_option maxHeartbeats 6000000 in
private theorem segment_201 (n : ℕ) (lo : 201 ≤ n) (hi : n ≤ 220) :
    ∃ m : ℕ, 1 < m ∧ Squarefree m ∧
      ∏ p ∈ m.primeFactors, (((p : ℚ) + 4) / ((p : ℚ) + 2)) = (2 * (n : ℚ) + 1) / (2 * n - 1) := by
  interval_cases n
  · apply from_primes 201 {523, 2089, 9221}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 202 {401}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 203 {1123, 1217, 1321}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 204 {997, 1223, 1571}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 205 {409, 96581, 672803}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 206 {409}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 207 {647, 1811, 3067}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 208 {691, 1907, 2273}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 209 {491, 5419, 5443}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 210 {1259, 1439, 1699, 3391, 77513}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 211 {419}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 212 {421}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 213 {1033, 1307, 1613}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 214 {773, 1811, 2011}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 215 {479, 6323, 10771}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 216 {461, 12497, 12553}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 217 {431}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 218 {433}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 219 {443, 30841, 117209}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 220 {857, 941, 19753}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]

set_option maxHeartbeats 6000000 in
private theorem segment_221 (n : ℕ) (lo : 221 ≤ n) (hi : n ≤ 240) :
    ∃ m : ℕ, 1 < m ∧ Squarefree m ∧
      ∏ p ∈ m.primeFactors, (((p : ℚ) + 4) / ((p : ℚ) + 2)) = (2 * (n : ℚ) + 1) / (2 * n - 1) := by
  interval_cases n
  · apply from_primes 221 {439}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 222 {1153, 1327, 1571}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 223 {443}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 224 {523, 4021, 12119}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 225 {547, 4937, 4957}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 226 {449}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 227 {911, 997, 9209}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 228 {757, 2273, 2281}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 229 {821, 1373, 4111}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 230 {457}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 231 {1381, 1543, 2311, 2777, 306083}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 232 {461}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 233 {463}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 234 {599, 2333, 21031}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 235 {467}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 236 {661, 2791, 3923}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 237 {1033, 1307, 2621}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 238 {1321, 1373, 1613}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 239 {1021, 1433, 2383}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 240 {1069, 1361, 2393}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]

set_option maxHeartbeats 6000000 in
private theorem segment_241 (n : ℕ) (lo : 241 ≤ n) (hi : n ≤ 260) :
    ∃ m : ℕ, 1 < m ∧ Squarefree m ∧
      ∏ p ∈ m.primeFactors, (((p : ℚ) + 4) / ((p : ℚ) + 2)) = (2 * (n : ℚ) + 1) / (2 * n - 1) := by
  interval_cases n
  · apply from_primes 241 {479}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 242 {1063, 1171, 3617}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 243 {557, 3823, 94961}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 244 {593, 2767, 96911}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 245 {487}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 246 {1237, 1471, 1823}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 247 {491}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 248 {919, 1571, 3373}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 249 {761, 1493, 32587}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 250 {523, 15467, 29221}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 251 {499}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 252 {601, 5531, 6763}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 253 {503}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 254 {1181, 1523, 2131}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 255 {701, 2113, 14759}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 256 {509}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 257 {1321, 1613, 1747}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 258 {1171, 1543, 2273}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 259 {929, 1553, 4651}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 260 {761, 2939, 3643}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]

set_option maxHeartbeats 6000000 in
private theorem segment_261 (n : ℕ) (lo : 261 ≤ n) (hi : n ≤ 280) :
    ∃ m : ℕ, 1 < m ∧ Squarefree m ∧
      ∏ p ∈ m.primeFactors, (((p : ℚ) + 4) / ((p : ℚ) + 2)) = (2 * (n : ℚ) + 1) / (2 * n - 1) := by
  interval_cases n
  · apply from_primes 261 {523, 84199, 371471}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 262 {521}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 263 {523}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 264 {1307, 1613, 1951}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 265 {941, 1447, 7253}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 266 {1021, 2063, 2383}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 267 {887, 2663, 2671}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 268 {601, 8237, 11273}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 269 {1129, 1543, 3041}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 270 {1033, 1307, 8111}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 271 {1373, 1621, 1987}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 272 {541}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 273 {761, 2731, 6373}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 274 {1033, 1307, 10391}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 275 {547}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 276 {1181, 1361, 4273}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 277 {761, 2939, 6397}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 278 {997, 1667, 5003}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 279 {1193, 1669, 2791}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 280 {557}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]

set_option maxHeartbeats 6000000 in
private theorem segment_281 (n : ℕ) (lo : 281 ≤ n) (hi : n ≤ 300) :
    ∃ m : ℕ, 1 < m ∧ Squarefree m ∧
      ∏ p ∈ m.primeFactors, (((p : ℚ) + 4) / ((p : ℚ) + 2)) = (2 * (n : ℚ) + 1) / (2 * n - 1) := by
  interval_cases n
  · apply from_primes 281 {593, 14071, 32833}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 282 {659, 5081, 15199}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 283 {563}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 284 {691, 5419, 7393}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 285 {947, 2843, 2851}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 286 {569}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 287 {571}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 288 {701, 6323, 6343}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 289 {641, 7523, 22501}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 290 {577}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 291 {1321, 1907, 2273}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 292 {1153, 1511, 5351}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 293 {661, 8377, 12323}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 294 {709, 3701, 38153}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 295 {587}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 296 {983, 1549, 32611}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 297 {1571, 1777, 2053}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 298 {593}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 299 {691, 4973, 32941}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 300 {601, 261761, 331147, 380623, 636821}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]

set_option maxHeartbeats 6000000 in
private theorem segment_301 (n : ℕ) (lo : 301 ≤ n) (hi : n ≤ 320) :
    ∃ m : ℕ, 1 < m ∧ Squarefree m ∧
      ∏ p ∈ m.primeFactors, (((p : ℚ) + 4) / ((p : ℚ) + 2)) = (2 * (n : ℚ) + 1) / (2 * n - 1) := by
  interval_cases n
  · apply from_primes 301 {599}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 302 {601}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 303 {1153, 1571, 6673}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 304 {661, 8377, 51593}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 305 {607}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 306 {733, 4651, 16547}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 307 {1021, 2383, 4289}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 308 {613}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 309 {619, 106739, 963779}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 310 {617}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 311 {619}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 312 {1321, 1511, 5351}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 313 {1373, 1987, 2713}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 314 {1439, 1699, 3209}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 315 {1033, 1889, 10691}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 316 {661, 13711, 299723}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 317 {631}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 318 {1123, 2411, 3701}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 319 {1129, 2693, 3191}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 320 {727, 8447, 13457}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]

set_option maxHeartbeats 6000000 in
private theorem segment_321 (n : ℕ) (lo : 321 ≤ n) (hi : n ≤ 340) :
    ∃ m : ℕ, 1 < m ∧ Squarefree m ∧
      ∏ p ∈ m.primeFactors, (((p : ℚ) + 4) / ((p : ℚ) + 2)) = (2 * (n : ℚ) + 1) / (2 * n - 1) := by
  interval_cases n
  · apply from_primes 321 {661, 22433, 142099}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 322 {641}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 323 {643}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 324 {691, 14879, 28493}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 325 {647}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 326 {773, 6991, 9791}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 327 {659, 86587, 144311}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 328 {653}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 329 {947, 2851, 8563}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 330 {661, 146077, 438233}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 331 {659}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 332 {661}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 333 {1499, 2287, 2503}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 334 {1361, 1493, 10477}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 335 {911, 4561, 5573}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 336 {1103, 2011, 11437}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 337 {1361, 2017, 3911}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 338 {673}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 339 {1063, 1913, 67021}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 340 {677}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]

set_option maxHeartbeats 6000000 in
private theorem segment_341 (n : ℕ) (lo : 341 ≤ n) (hi : n ≤ 360) :
    ∃ m : ℕ, 1 < m ∧ Squarefree m ∧
      ∏ p ∈ m.primeFactors, (((p : ℚ) + 4) / ((p : ℚ) + 2)) = (2 * (n : ℚ) + 1) / (2 * n - 1) := by
  interval_cases n
  · apply from_primes 341 {691, 88301, 110083, 238001, 1344823}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 342 {691, 63521, 187823}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 343 {683}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 344 {1601, 2063, 2887}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 345 {727, 13037, 366917}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 346 {1237, 1613, 50441}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 347 {691}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 348 {1013, 3727, 5419}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 349 {1493, 2089, 3491}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 350 {1163, 2099, 10501}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 351 {773, 7901, 107251}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 352 {701}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 353 {1823, 2113, 2521}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 354 {1109, 2383, 10631}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 355 {1181, 1823, 61681}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 356 {709}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 357 {1811, 1907, 3067}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 358 {1667, 1669, 5003}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 359 {1289, 2153, 6451}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 360 {877, 7907, 7927}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]

set_option maxHeartbeats 6000000 in
private theorem segment_361 (n : ℕ) (lo : 361 ≤ n) (hi : n ≤ 380) :
    ∃ m : ℕ, 1 < m ∧ Squarefree m ∧
      ∏ p ∈ m.primeFactors, (((p : ℚ) + 4) / ((p : ℚ) + 2)) = (2 * (n : ℚ) + 1) / (2 * n - 1) := by
  interval_cases n
  · apply from_primes 361 {719}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 362 {997, 3911, 7951}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 363 {1013, 3727, 7993}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 364 {887, 4441, 39983}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 365 {727}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 366 {739, 72367, 217697}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 367 {1109, 2383, 22721}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 368 {733}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 369 {941, 4219, 16993}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 370 {1123, 3701, 5171}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 371 {739}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 372 {1039, 3119, 15601}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 373 {743}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 374 {1907, 2273, 2671}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 375 {1013, 2887, 326681}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 376 {1373, 2251, 6271}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 377 {751}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 378 {773, 39107, 117331}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 379 {1613, 1951, 5297}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 380 {757}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]

set_option maxHeartbeats 6000000 in
private theorem segment_381 (n : ℕ) (lo : 381 ≤ n) (hi : n ≤ 400) :
    ∃ m : ℕ, 1 < m ∧ Squarefree m ∧
      ∏ p ∈ m.primeFactors, (((p : ℚ) + 4) / ((p : ℚ) + 2)) = (2 * (n : ℚ) + 1) / (2 * n - 1) := by
  interval_cases n
  · apply from_primes 381 {997, 3803, 20161}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 382 {761}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 383 {1987, 2297, 2713}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 384 {883, 6917, 34591}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 385 {797, 21841, 342203}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 386 {769}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 387 {1019, 5101, 8501}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 388 {773}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 389 {1811, 2143, 3727}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 390 {1187, 3571, 6173}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 391 {1153, 3911, 6317}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 392 {1723, 2521, 3331}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 393 {1307, 3923, 3931}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 394 {827, 20773, 62171}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 395 {787}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 396 {1373, 2371, 8719}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 397 {1109, 4451, 7369}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 398 {1613, 1747, 15139}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 399 {1453, 1951, 18329}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 400 {797}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]

set_option maxHeartbeats 6000000 in
private theorem segment_401 (n : ℕ) (lo : 401 ≤ n) (hi : n ≤ 420) :
    ∃ m : ℕ, 1 < m ∧ Squarefree m ∧
      ∏ p ∈ m.primeFactors, (((p : ℚ) + 4) / ((p : ℚ) + 2)) = (2 * (n : ℚ) + 1) / (2 * n - 1) := by
  interval_cases n
  · apply from_primes 401 {1237, 2887, 10589}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 402 {1823, 2521, 3331}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 403 {1879, 2273, 3701}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 404 {823, 44491, 222461}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 405 {821, 91639, 180233, 254833, 1691189}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 406 {809}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 407 {811}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 408 {997, 6323, 14831}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 409 {1847, 2791, 3083}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 410 {2273, 2459, 2671}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 411 {853, 27091, 161971, 330557, 451823}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 412 {821}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 413 {823}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 414 {829, 246209, 573109}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 415 {827}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 416 {829}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 417 {1307, 3931, 5507}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 418 {1373, 2837, 8521}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 419 {1129, 5869, 7159}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 420 {953, 9227, 27691}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]

set_option maxHeartbeats 6000000 in
private theorem segment_421 (n : ℕ) (lo : 421 ≤ n) (hi : n ≤ 440) :
    ∃ m : ℕ, 1 < m ∧ Squarefree m ∧
      ∏ p ∈ m.primeFactors, (((p : ℚ) + 4) / ((p : ℚ) + 2)) = (2 * (n : ℚ) + 1) / (2 * n - 1) := by
  interval_cases n
  · apply from_primes 421 {839}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 422 {997, 8147, 16091}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 423 {1987, 2713, 3209}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 424 {1373, 3109, 7621}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 425 {1439, 2273, 22921}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 426 {1823, 2551, 4261}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 427 {1193, 3581, 17911}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 428 {853}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 429 {863, 299113, 367651, 383969, 476351}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 430 {857}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 431 {859}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 432 {953, 9491, 165211}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 433 {863}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 434 {1307, 4231, 6553}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 435 {971, 12923, 22039}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 436 {1069, 5827, 23567}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 437 {1571, 3571, 4363}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 438 {1153, 5783, 9643}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 439 {1109, 5563, 16661}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 440 {877}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]

set_option maxHeartbeats 6000000 in
private theorem segment_441 (n : ℕ) (lo : 441 ≤ n) (hi : n ≤ 460) :
    ∃ m : ℕ, 1 < m ∧ Squarefree m ∧
      ∏ p ∈ m.primeFactors, (((p : ℚ) + 4) / ((p : ℚ) + 2)) = (2 * (n : ℚ) + 1) / (2 * n - 1) := by
  interval_cases n
  · apply from_primes 441 {911, 39343, 99713, 359377, 681011}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 442 {881}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 443 {883}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 444 {1231, 3209, 226183}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 445 {887}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 446 {1879, 2957, 3967}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 447 {941, 31253, 36691}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 448 {1951, 3041, 3623}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 449 {1907, 2693, 4561}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 450 {1951, 2063, 8669}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 451 {2383, 2633, 3221}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 452 {1699, 3797, 3911}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 453 {1571, 2713, 9973}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 454 {1511, 2719, 13613}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 455 {907}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 456 {1153, 4561, 81077}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 457 {911}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 458 {1699, 2621, 8123}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 459 {1249, 4583, 13781}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 460 {1531, 2551, 22973}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]

set_option maxHeartbeats 6000000 in
private theorem segment_461 (n : ℕ) (lo : 461 ≤ n) (hi : n ≤ 480) :
    ∃ m : ℕ, 1 < m ∧ Squarefree m ∧
      ∏ p ∈ m.primeFactors, (((p : ℚ) + 4) / ((p : ℚ) + 2)) = (2 * (n : ℚ) + 1) / (2 * n - 1) := by
  interval_cases n
  · apply from_primes 461 {919}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 462 {2273, 2341, 4621}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 463 {2273, 2551, 4013}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 464 {1123, 9371, 12073}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 465 {1571, 2713, 13933}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 466 {929}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 467 {1361, 5419, 6529}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 468 {1123, 9161, 14051}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 469 {1193, 4691, 59029}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 470 {937}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 471 {1103, 8467, 25411}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 472 {941}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 473 {1699, 2837, 8513}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 474 {953, 120899, 1798351}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 475 {947}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 476 {1123, 8573, 21871}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 477 {971, 53233, 364997}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 478 {953}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 479 {1777, 3391, 5333}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 480 {1597, 4793, 4801}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]

set_option maxHeartbeats 6000000 in
private theorem segment_481 (n : ℕ) (lo : 481 ≤ n) (hi : n ≤ 500) :
    ∃ m : ℕ, 1 < m ∧ Squarefree m ∧
      ∏ p ∈ m.primeFactors, (((p : ℚ) + 4) / ((p : ℚ) + 2)) = (2 * (n : ℚ) + 1) / (2 * n - 1) := by
  interval_cases n
  · apply from_primes 481 {1951, 2633, 6737}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 482 {1733, 2671, 11447}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 483 {2003, 2897, 5209}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 484 {1231, 6983, 12569}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 485 {967}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 486 {997, 63113, 77141}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 487 {971}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 488 {1823, 2927, 7369}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 489 {1033, 17627, 1913941}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 490 {977}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 491 {1051, 15401, 215273}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 492 {1013, 51413, 79621}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 493 {983}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 494 {2273, 2791, 4651}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 495 {1171, 10103, 16843}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 496 {1783, 2971, 8933}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 497 {991}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 498 {1063, 19301, 70783}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 499 {1373, 6101, 8971}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 500 {997}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]

set_option maxHeartbeats 6000000 in
private theorem segment_501 (n : ℕ) (lo : 501 ≤ n) (hi : n ≤ 520) :
    ∃ m : ℕ, 1 < m ∧ Squarefree m ∧
      ∏ p ∈ m.primeFactors, (((p : ℚ) + 4) / ((p : ℚ) + 2)) = (2 * (n : ℚ) + 1) / (2 * n - 1) := by
  interval_cases n
  · apply from_primes 501 {2297, 3209, 3967}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 502 {2339, 2341, 7019}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 503 {1321, 8123, 8641}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 504 {1217, 9403, 15131}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 505 {1049, 53597, 81727, 126631, 1351703}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 506 {1009}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 507 {1123, 18121, 23297}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 508 {1013}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 509 {1123, 18191, 25471}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 510 {1373, 5101, 17321}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 511 {1019}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 512 {1021}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 513 {2089, 2903, 6553}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 514 {2089, 3209, 5449}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 515 {1321, 7213, 12983}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 516 {1033, 346051, 1174307}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 517 {1031}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 518 {1033}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 519 {1571, 3109, 148573}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 520 {1061, 94603, 264757, 267593, 277411}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]

set_option maxHeartbeats 6000000 in
private theorem segment_521 (n : ℕ) (lo : 521 ≤ n) (hi : n ≤ 540) :
    ∃ m : ℕ, 1 < m ∧ Squarefree m ∧
      ∏ p ∈ m.primeFactors, (((p : ℚ) + 4) / ((p : ℚ) + 2)) = (2 * (n : ℚ) + 1) / (2 * n - 1) := by
  interval_cases n
  · apply from_primes 521 {1039}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 522 {2531, 3209, 3967}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 523 {1741, 4273, 6719}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 524 {1187, 9421, 129023}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 525 {1181, 9439, 532853}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 526 {1049}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 527 {1051}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 528 {1657, 4973, 6961}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 529 {1373, 8821, 9511}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 530 {1069, 124133, 399241}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 531 {1361, 5303, 49957}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 532 {1061}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 533 {1063}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 534 {1453, 4651, 28859}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 535 {1361, 7187, 16033}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 536 {1069}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 537 {2521, 3331, 4253}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 538 {1453, 4943, 24767}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 539 {1439, 4561, 66413}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 540 {1571, 5683, 8713}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]

set_option maxHeartbeats 6000000 in
private theorem segment_541 (n : ℕ) (lo : 541 ≤ n) (hi : n ≤ 560) :
    ∃ m : ℕ, 1 < m ∧ Squarefree m ∧
      ∏ p ∈ m.primeFactors, (((p : ℚ) + 4) / ((p : ℚ) + 2)) = (2 * (n : ℚ) + 1) / (2 * n - 1) := by
  interval_cases n
  · apply from_primes 541 {2273, 3701, 4651}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 542 {1831, 4273, 6971}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 543 {1951, 2459, 348923}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 544 {1283, 9781, 25439}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 545 {1087}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 546 {3271, 3797, 4723, 9833, 29501}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 547 {1091}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 548 {1093}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 549 {1409, 5113, 141511}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 550 {1097}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 551 {1307, 9907, 23159}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 552 {1933, 3307, 11471}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 553 {1103}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 554 {1801, 3323, 21031}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 555 {1811, 3733, 12197}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 556 {1109}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 557 {1657, 4679, 12241}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 558 {1171, 30103, 90473}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 559 {1543, 5591, 14519}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 560 {1117}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]

set_option maxHeartbeats 6000000 in
private theorem segment_561 (n : ℕ) (lo : 561 ≤ n) (hi : n ≤ 580) :
    ∃ m : ℕ, 1 < m ∧ Squarefree m ∧
      ∏ p ∈ m.primeFactors, (((p : ℚ) + 4) / ((p : ℚ) + 2)) = (2 * (n : ℚ) + 1) / (2 * n - 1) := by
  interval_cases n
  · apply from_primes 561 {2017, 3361, 10103}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 562 {1511, 5351, 23581}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 563 {1123}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 564 {2273, 3701, 5641}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 565 {1613, 7159, 7901}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 566 {1129}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 567 {1231, 21107, 41507}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 568 {1283, 10987, 85577}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 569 {2341, 3617, 5683}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 570 {1789, 5693, 6961}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 571 {1901, 4073, 9511}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 572 {2371, 2411, 25873}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 573 {1601, 5669, 13723}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 574 {1811, 5113, 8039}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 575 {1913, 2909, 235951}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 576 {1163, 127979, 383281}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 577 {1151}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 578 {1153}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 579 {1511, 6563, 19699}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 580 {1621, 8111, 8123}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]

set_option maxHeartbeats 6000000 in
private theorem segment_581 (n : ℕ) (lo : 581 ≤ n) (hi : n ≤ 600) :
    ∃ m : ℕ, 1 < m ∧ Squarefree m ∧
      ∏ p ∈ m.primeFactors, (((p : ℚ) + 4) / ((p : ℚ) + 2)) = (2 * (n : ℚ) + 1) / (2 * n - 1) := by
  interval_cases n
  · apply from_primes 581 {1933, 4021, 10463}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 582 {1283, 12791, 299401}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 583 {1163}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 584 {1511, 8179, 13613}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 585 {2287, 2503, 52691}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 586 {2411, 3511, 6473}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 587 {1171}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 588 {1601, 6343, 14423}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 589 {1699, 5099, 15299}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 590 {1439, 7213, 64951}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 591 {1823, 3541, 61681}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 592 {1181}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 593 {1973, 3557, 17791}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 594 {1823, 3559, 74821}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 595 {1187}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 596 {2143, 3571, 10733}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 597 {1669, 5009, 28621, 235513, 1365983}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 598 {1193}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 599 {2503, 3931, 5507}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 600 {2069, 5179, 8317, 50441, 56443}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]

set_option maxHeartbeats 6000000 in
private theorem segment_601 (n : ℕ) (lo : 601 ≤ n) (hi : n ≤ 620) :
    ∃ m : ℕ, 1 < m ∧ Squarefree m ∧
      ∏ p ∈ m.primeFactors, (((p : ℚ) + 4) / ((p : ℚ) + 2)) = (2 * (n : ℚ) + 1) / (2 * n - 1) := by
  interval_cases n
  · apply from_primes 601 {1571, 5209, 210173}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 602 {1201}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 603 {1543, 7309, 21929}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 604 {2089, 5039, 6599}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 605 {1553, 10321, 11503}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 606 {2399, 2593, 42451}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 607 {1373, 17321, 25471}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 608 {1213}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 609 {1321, 18253, 91283}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 610 {1217}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 611 {2011, 4327, 11003}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 612 {1723, 6121, 13451}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 613 {1223}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 614 {1433, 8599, 587731}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 615 {1493, 11059, 18461}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 616 {1229}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 617 {1231}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 618 {1493, 9479, 28447}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 619 {1973, 3709, 30971}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 620 {1237}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]

set_option maxHeartbeats 6000000 in
private theorem segment_621 (n : ℕ) (lo : 621 ≤ n) (hi : n ≤ 640) :
    ∃ m : ℕ, 1 < m ∧ Squarefree m ∧
      ∏ p ∈ m.primeFactors, (((p : ℚ) + 4) / ((p : ℚ) + 2)) = (2 * (n : ℚ) + 1) / (2 * n - 1) := by
  interval_cases n
  · apply from_primes 621 {2713, 4159, 5081}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 622 {2663, 3727, 6221}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 623 {3331, 3733, 4253}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 624 {1361, 18731, 67723}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 625 {1747, 8741, 8753}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 626 {1249}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 627 {2087, 6263, 6271}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 628 {1321, 26393, 332573}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 629 {1291, 46507, 1627883}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 630 {1451, 11329, 56663}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 631 {1259}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 632 {2713, 4159, 5471}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 633 {2551, 4159, 6323}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 634 {2351, 4273, 7691}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 635 {2693, 4651, 4957}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 636 {1877, 6763, 9391}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 637 {2791, 3911, 5827}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 638 {1307, 77893, 133283}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 639 {2297, 3833, 11491}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 640 {1277}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]

set_option maxHeartbeats 6000000 in
private theorem segment_641 (n : ℕ) (lo : 641 ≤ n) (hi : n ≤ 660) :
    ∃ m : ℕ, 1 < m ∧ Squarefree m ∧
      ∏ p ∈ m.primeFactors, (((p : ℚ) + 4) / ((p : ℚ) + 2)) = (2 * (n : ℚ) + 1) / (2 * n - 1) := by
  interval_cases n
  · apply from_primes 641 {1279}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 642 {2309, 3847, 11551}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 643 {1283}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 644 {3001, 3863, 5407}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 645 {1459, 21911, 21943}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 646 {1289}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 647 {1291}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 648 {1811, 4673, 154339}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 649 {2161, 3889, 19463}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 650 {1297}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 651 {1361, 37783, 259453, 281291, 964039}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 652 {1301}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 653 {1303}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 654 {2053, 3919, 43151}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 655 {1307}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 656 {1753, 8783, 12671}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 657 {1753, 6571, 25349}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 658 {1823, 6581, 16567}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 659 {1361, 59263, 114749}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 660 {1361, 101561, 104947, 236983, 1184933}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]

set_option maxHeartbeats 6000000 in
private theorem segment_661 (n : ℕ) (lo : 661 ≤ n) (hi : n ≤ 680) :
    ∃ m : ℕ, 1 < m ∧ Squarefree m ∧
      ∏ p ∈ m.primeFactors, (((p : ℚ) + 4) / ((p : ℚ) + 2)) = (2 * (n : ℚ) + 1) / (2 * n - 1) := by
  interval_cases n
  · apply from_primes 661 {1319}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 662 {1321}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 663 {1747, 8753, 14593}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 664 {1361, 62459, 258763}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 665 {1327}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 666 {2011, 7621, 8123}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 667 {2221, 5981, 7523}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 668 {1613, 14683, 16231}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 669 {2777, 4363, 6301}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 670 {1933, 8123, 9371}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 671 {2903, 4021, 6553}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 672 {2417, 5449, 6781}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 673 {1373, 71821, 439567}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 674 {2011, 4327, 69593}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 675 {2221, 6317, 7523}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 676 {2693, 4957, 5981}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 677 {3011, 4057, 6229}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 678 {1787, 8941, 14923}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 679 {2441, 4073, 12211}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 680 {2593, 4079, 9511}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]

set_option maxHeartbeats 6000000 in
private theorem segment_681 (n : ℕ) (lo : 681 ≤ n) (hi : n ≤ 700) :
    ∃ m : ℕ, 1 < m ∧ Squarefree m ∧
      ∏ p ∈ m.primeFactors, (((p : ℚ) + 4) / ((p : ℚ) + 2)) = (2 * (n : ℚ) + 1) / (2 * n - 1) := by
  interval_cases n
  · apply from_primes 681 {1373, 224891, 330721}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 682 {1361}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 683 {2273, 3931, 25969}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 684 {1409, 76771, 102523}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 685 {1367}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 686 {1783, 5939, 1517161}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 687 {2371, 6211, 6863}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 688 {1373}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 689 {2803, 3607, 10831}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 690 {1823, 5711, 504061}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 691 {1409, 167099, 190753, 347849, 786001}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 692 {1381}
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p
      norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 693 {1879, 9413, 11909}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 694 {1823, 10771, 12497}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 695 {1811, 9733, 15277}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 696 {2887, 3833, 8951}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 697 {2693, 4973, 6871}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 698 {3067, 4231, 6473}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 699 {2411, 6323, 6991}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]
  · apply from_primes 700 {1427, 178621, 207811, 291457, 874373}
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
    · norm_num [Finset.prod_insert]

set_option maxHeartbeats 2000000 in
theorem through_700 (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 700) :
    ∃ m : ℕ, 1 < m ∧ Squarefree m ∧
      ∏ p ∈ m.primeFactors, (((p : ℚ) + 4) / ((p : ℚ) + 2)) = (2 * (n : ℚ) + 1) / (2 * n - 1) := by
  by_cases h1 : n ≤ 20
  · exact segment_1 n (by omega) h1
  by_cases h21 : n ≤ 40
  · exact segment_21 n (by omega) h21
  by_cases h41 : n ≤ 60
  · exact segment_41 n (by omega) h41
  by_cases h61 : n ≤ 80
  · exact segment_61 n (by omega) h61
  by_cases h81 : n ≤ 100
  · exact segment_81 n (by omega) h81
  by_cases h101 : n ≤ 120
  · exact segment_101 n (by omega) h101
  by_cases h121 : n ≤ 140
  · exact segment_121 n (by omega) h121
  by_cases h141 : n ≤ 160
  · exact segment_141 n (by omega) h141
  by_cases h161 : n ≤ 180
  · exact segment_161 n (by omega) h161
  by_cases h181 : n ≤ 200
  · exact segment_181 n (by omega) h181
  by_cases h201 : n ≤ 220
  · exact segment_201 n (by omega) h201
  by_cases h221 : n ≤ 240
  · exact segment_221 n (by omega) h221
  by_cases h241 : n ≤ 260
  · exact segment_241 n (by omega) h241
  by_cases h261 : n ≤ 280
  · exact segment_261 n (by omega) h261
  by_cases h281 : n ≤ 300
  · exact segment_281 n (by omega) h281
  by_cases h301 : n ≤ 320
  · exact segment_301 n (by omega) h301
  by_cases h321 : n ≤ 340
  · exact segment_321 n (by omega) h321
  by_cases h341 : n ≤ 360
  · exact segment_341 n (by omega) h341
  by_cases h361 : n ≤ 380
  · exact segment_361 n (by omega) h361
  by_cases h381 : n ≤ 400
  · exact segment_381 n (by omega) h381
  by_cases h401 : n ≤ 420
  · exact segment_401 n (by omega) h401
  by_cases h421 : n ≤ 440
  · exact segment_421 n (by omega) h421
  by_cases h441 : n ≤ 460
  · exact segment_441 n (by omega) h441
  by_cases h461 : n ≤ 480
  · exact segment_461 n (by omega) h461
  by_cases h481 : n ≤ 500
  · exact segment_481 n (by omega) h481
  by_cases h501 : n ≤ 520
  · exact segment_501 n (by omega) h501
  by_cases h521 : n ≤ 540
  · exact segment_521 n (by omega) h521
  by_cases h541 : n ≤ 560
  · exact segment_541 n (by omega) h541
  by_cases h561 : n ≤ 580
  · exact segment_561 n (by omega) h561
  by_cases h581 : n ≤ 600
  · exact segment_581 n (by omega) h581
  by_cases h601 : n ≤ 620
  · exact segment_601 n (by omega) h601
  by_cases h621 : n ≤ 640
  · exact segment_621 n (by omega) h621
  by_cases h641 : n ≤ 660
  · exact segment_641 n (by omega) h641
  by_cases h661 : n ≤ 680
  · exact segment_661 n (by omega) h661
  exact segment_681 n (by omega) hi


private theorem pair_identity (A B q r u v : ℚ) (hab : A < B) (huv : u*v = 4*A*B)
    (hu : B*(q+2) = A*(q+4)+u) (hv : B*(r+2) = A*(r+4)+v) :
    A*(q+4)*(r+4) = B*(q+2)*(r+2) := by
  have he : (B-A)*(A*(q+4)*(r+4)-B*(q+2)*(r+2)) = 0 := by
    rw [show u = B*(q+2)-A*(q+4) by linarith,
        show v = B*(r+2)-A*(r+4) by linarith] at huv
    linear_combination -huv
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hab.ne'))

private theorem assemble (n : ℕ) (hn : 700 < n) (s : Finset ℕ) (q r u v : ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p) (hq : q.Prime) (hr : r.Prime)
    (hqs : q ∉ s) (hrs : r ∉ s) (hne : q ≠ r)
    (hc : let A := (2*n-1) * ∏ p ∈ s, (p+4)
          let B := (2*n+1) * ∏ p ∈ s, (p+2)
          A < B ∧ u*v = 4*A*B ∧
            B*(q+2) = A*(q+4)+u ∧ B*(r+2) = A*(r+4)+v) :
    ∃ m : ℕ, 1 < m ∧ Squarefree m ∧
      ∏ p ∈ m.primeFactors, (((p : ℚ) + 4) / ((p : ℚ) + 2)) = (2 * (n : ℚ) + 1) / (2 * n - 1) := by
  have hp : ∀ p ∈ insert q (insert r s), Nat.Prime p := by
    intro p h
    simp only [Finset.mem_insert] at h
    rcases h with rfl|rfl|h
    · exact hq
    · exact hr
    · exact hs p h
  apply from_primes n (insert q (insert r s)) hp
  · have pos := Finset.prod_pos (s := insert q (insert r s)) (f := fun p : ℕ => p)
      (fun p h => (hp p h).pos)
    exact lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd pos
      (Finset.dvd_prod_of_mem (fun p : ℕ => p) (Finset.mem_insert_self _ _)))
  · dsimp only at hc
    obtain ⟨hab,huv,hu,hv⟩ := hc
    have ht : 1 ≤ 2*n := by omega
    have he : ((2*(n:ℚ)-1) * ∏ p ∈ s, ((p:ℚ)+4)) * (q+4) * (r+4) =
        ((2*(n:ℚ)+1) * ∏ p ∈ s, ((p:ℚ)+2)) * (q+2) * (r+2) := by
      apply pair_identity _ _ _ _ u v
      · exact_mod_cast hab
      · exact_mod_cast huv
      · exact_mod_cast hu
      · exact_mod_cast hv
    have hprod : (0:ℚ) < ∏ p ∈ s, ((p:ℚ)+2) :=
      Finset.prod_pos (fun p _ => by positivity)
    have ht' : 0 < 2*(n:ℚ)-1 := by linarith [show (700:ℚ) < n by exact_mod_cast hn]
    rw [Finset.prod_insert (by simp [hqs,hne]), Finset.prod_insert hrs,
      Finset.prod_div_distrib]
    field_simp
    nlinarith only [he]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a375351.main := by
  intro h1 h2 n hn
  by_cases hsmall : n ≤ 700
  · exact through_700 n hn hsmall
  have hlarge : 700 < n := by omega
  by_cases hprime : (2*n-3).Prime
  · apply from_primes n {2*n-3}
    · simpa using hprime
    · simpa using hprime.one_lt
    · rw [Finset.prod_singleton, Nat.cast_sub (by omega : 3 ≤ 2*n)]
      push_cast
      congr 1 <;> ring
  by_cases h3 : 3 ∣ n
  · obtain ⟨s,q,r,u,v,hs,hq,hr,hqs,hrs,hne,_,hc⟩ := h1 n hlarge h3 hprime
    exact assemble n hlarge s q r u v hs hq hr hqs hrs hne hc
  · obtain ⟨s,q,r,u,v,hs,hq,hr,hqs,hrs,hne,_,hc⟩ := h2 n hlarge h3 hprime
    exact assemble n hlarge s q r u v hs hq hr hqs hrs hne hc

end OMA.R_oeis_a375351_R2

