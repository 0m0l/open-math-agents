import OMAStatements.S_oeis_a005563

/-!
Wilson's theorem gives two tests for ruling out further solutions.

When the successor of the factorial index is prime, it must be a Wilson prime.
Dividing out its square leaves a smaller integer that would still be square.

For a composite successor, a prime above the index can certify a nonsquare
using the factorial of the gap. The midpoint prime test first rules out
infinitely many indices without computing either factorial. To prove
unboundedness, quadratic reciprocity produces arbitrarily large primes
dividing x^4 + 1 at which x^2 + 1 is a nonresidue.

The finite check through index 563 handles the small solutions and the
Wilson primes 5, 13 and 563. The converse uses quadratic reciprocity to
show that every remaining nonsquare has a prime certificate.
-/

namespace OMA.R_oeis_a005563_R2

/-- At Wilson primes beyond the known solutions, the normalized quotient is a nonsquare. -/
def H1 : Prop := ∀ p : ℕ, 563 < p → p.Prime → p ^ 2 ∣ (p - 1).factorial + 1 →
  ¬ IsSquare (((p - 1).factorial + 1) / p ^ 2)

/-- At each surviving composite successor, a prime and its offset give a nonresidue. -/
def H2 : Prop := ∀ k : ℕ, 563 < k → ¬ (k + 1).Prime →
  ((2 * k + 1).Prime → (2 * k + 1) % 8 = 1 →
    (-4 : ZMod (2 * k + 1)) ^ (k / 4) = 1) →
  ∃ p d : ℕ, p.Prime ∧ k + d + 1 = p ∧
    ¬ IsSquare ((d.factorial : ZMod p) * (d.factorial + (-1) ^ (d + 1)))

theorem wilson_quotient_square {k n p : ℕ} (hp : p.Prime)
    (hoff : k + 1 = p) (heq : n ^ 2 = k.factorial + 1) :
    p ^ 2 ∣ k.factorial + 1 ∧ IsSquare ((k.factorial + 1) / p ^ 2) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hw := ZMod.wilsons_lemma p
  rw [show p - 1 = k by omega] at hw
  have hdiv : p ∣ n ^ 2 := by
    rw [heq, ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, hw, neg_add_cancel]
  obtain ⟨m, hm⟩ := hp.dvd_of_dvd_pow hdiv
  rw [← heq, hm, mul_pow]
  exact ⟨dvd_mul_right _ _, ⟨m, by simp [pow_two, hp.pos]⟩⟩

theorem complementary_factorial_square_iff {k p d : ℕ} (hp : p.Prime)
    (hoff : k + d + 1 = p) :
    IsSquare ((k.factorial : ZMod p) + 1) ↔
      IsSquare ((d.factorial : ZMod p) * (d.factorial + (-1) ^ (d + 1))) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hf := Nat.factorial_mul_descFactorial (n := p - 1) (k := d) (by omega)
  rw [show p - 1 - d = k by omega] at hf
  have hw : (k.factorial : ZMod p) * ((-1) ^ d * d.factorial) = -1 := by
    simpa [Nat.cast_mul, ZMod.cast_descFactorial (show d ≤ p by omega), ZMod.wilsons_lemma p]
      using congrArg (fun a : ℕ => (a : ZMod p)) hf
  have hsign : ((-1 : ZMod p) ^ d) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hkd : (k.factorial : ZMod p) * d.factorial = (-1) ^ (d + 1) := calc
    _ = k.factorial * d.factorial * ((-1 : ZMod p) ^ d) ^ 2 := by rw [hsign, mul_one]
    _ = k.factorial * ((-1) ^ d * d.factorial) * (-1) ^ d := by ring
    _ = _ := by rw [hw, pow_succ]; ring
  have hdn : (d.factorial : ZMod p) ≠ 0 := by
    intro hz
    simp [hz] at hw
  rw [show (d.factorial : ZMod p) * (d.factorial + (-1) ^ (d + 1)) =
    (d.factorial : ZMod p) ^ 2 * (k.factorial + 1) by rw [← hkd]; ring]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨(d.factorial : ZMod p) * y, by rw [hy]; ring⟩
  · rintro ⟨y, hy⟩
    refine ⟨y / d.factorial, ?_⟩
    field_simp
    linear_combination hy

theorem complementary_factorial_square {k n p d : ℕ} (hp : p.Prime)
    (hoff : k + d + 1 = p) (heq : n ^ 2 = k.factorial + 1) :
    IsSquare ((d.factorial : ZMod p) * (d.factorial + (-1) ^ (d + 1))) := by
  apply (complementary_factorial_square_iff hp hoff).mp
  refine ⟨n, ?_⟩
  simpa [sq] using congrArg (fun a : ℕ => (a : ZMod p)) heq.symm

theorem complementary_nonsquare_witness {k p : ℕ} (hp : p.Prime)
    (h : ¬ IsSquare ((k.factorial : ZMod p) + 1)) :
    ∃ d, k + d + 1 = p ∧
      ¬ IsSquare ((d.factorial : ZMod p) * (d.factorial + (-1) ^ (d + 1))) := by
  have hlt : k < p := by
    by_contra! hle
    apply h
    rw [(ZMod.natCast_eq_zero_iff ..).mpr (Nat.dvd_factorial hp.pos hle), zero_add]
    exact ⟨1, by simp⟩
  have heq : k + (p - 1 - k) + 1 = p := by omega
  exact ⟨_, heq, fun hs => h ((complementary_factorial_square_iff hp heq).mpr hs)⟩

/-- If the prime `p` is one more than twice the factorial index, Wilson's
theorem pairs `1, …, k` with their negatives. When `k` is even, this
makes `k!` a square root of `-1`. -/
theorem half_factorial_square {k p : ℕ} (hp : p.Prime)
    (hpk : p = 2 * k + 1) (hk : Even k) :
    (k.factorial : ZMod p) ^ 2 = -1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hprod := Nat.factorial_mul_descFactorial (n := p - 1) (k := k) (by omega)
  rw [show p - 1 - k = k by omega] at hprod
  have hz := congrArg (fun x : ℕ => (x : ZMod p)) hprod
  simpa [Nat.cast_mul, ZMod.cast_descFactorial (show k ≤ p by omega),
    hk.neg_one_pow, ZMod.wilsons_lemma p, pow_two] using hz

/-- A Brown pair at the midpoint of a prime congruent to one modulo eight
forces `-4` to pass an eighth-power residue test. -/
theorem midpoint_eighth_power {n k p : ℕ} (hp : p.Prime)
    (hpk : p = 2 * k + 1) (hp8 : p % 8 = 1)
    (heq : n ^ 2 = k.factorial + 1) :
    (n : ZMod p) ^ 8 = -4 ∧ (-4 : ZMod p) ^ ((p - 1) / 8) = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hk : Even k := ⟨k / 2, by omega⟩
  have hw := half_factorial_square hp hpk hk
  have hn : (n : ZMod p) ^ 2 = (k.factorial : ZMod p) + 1 := by
    simpa using congrArg (fun x : ℕ => (x : ZMod p)) heq
  have hfour : (n : ZMod p) ^ 4 = 2 * k.factorial := by
    rw [show 4 = 2 * 2 by decide, pow_mul, hn]
    linear_combination hw
  have height : (n : ZMod p) ^ 8 = -4 := by
    rw [show 8 = 4 * 2 by decide, pow_mul, hfour]
    linear_combination 4 * hw
  refine ⟨height, ?_⟩
  have hnz : (n : ZMod p) ≠ 0 := by
    intro h
    rw [h] at height
    have hz : ((4 : ℕ) : ZMod p) = 0 := by simpa using height
    have hle := Nat.le_of_dvd (by decide : 0 < 4) ((ZMod.natCast_eq_zero_iff ..).mp hz)
    have := hp.two_le
    omega
  rw [← height, ← pow_mul, show 8 * ((p - 1) / 8) = p - 1 by omega]
  exact ZMod.pow_card_sub_one_eq_one hnz

private theorem binary_power {G : Type*} [Monoid G] (a : G) (m : ℕ) :
    a ^ m = npowBinRec m a := by
  induction m with
  | zero => simp [npowBinRec_zero]
  | succ m ih => rw [pow_succ, ih, npowBinRec_succ]

/-- A single large factorial index excluded via modular powers. The primality
certificate uses that the predecessor of the modulus is `2^49 * 5 * 7`. -/
theorem excluded_midpoint_example (n : ℕ) :
    n ^ 2 ≠ Nat.factorial 9851624184872960 + 1 := by
  have hp : Nat.Prime 19703248369745921 := by
    apply lucas_primality _ 3 (by rw [binary_power]; decide +kernel)
    intro q hq hd
    change q ∣ 2 ^ 49 * 5 * 7 at hd
    have hcases : q = 2 ∨ q = 5 ∨ q = 7 := by
      rcases hq.dvd_mul.mp hd with hd | hd
      · rcases hq.dvd_mul.mp hd with hd | hd
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 2)).mp
            (hq.dvd_of_dvd_pow hd))
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp hd))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).mp hd))
    rcases hcases with rfl | rfl | rfl <;> rw [binary_power] <;> decide +kernel
  intro heq
  have h := (midpoint_eighth_power hp (by decide) (by decide) heq).2
  exact (by rw [binary_power]; decide +kernel : (-4 : ZMod 19703248369745921) ^
    ((19703248369745921 - 1) / 8 : ℕ) ≠ 1) h

/-- Quadratic reciprocity detects a nonsquare at some prime dividing `x^4+1`. -/
theorem jacobi_obstruction (x : ℕ) (hx : x % 4 = 2) :
    jacobiSym (↑(x ^ 2 + 1 : ℕ)) (x ^ 4 + 1) = -1 := by
  have hx' : x = 4 * (x / 4) + 2 := by omega
  have ha : (x ^ 2 + 1) % 8 = 5 := by
    conv_lhs => rw [hx']
    ring_nf
    omega
  have hn : Odd (x ^ 4 + 1) := by
    apply Nat.odd_iff.mpr
    conv_lhs => rw [hx']
    ring_nf
    omega
  rw [jacobiSym.quadratic_reciprocity_one_mod_four (by omega) hn]
  have hmod : (((x ^ 4 + 1 : ℕ) : ℤ) % (x ^ 2 + 1 : ℕ)) =
      2 % ((x ^ 2 + 1 : ℕ) : ℤ) := by
    push_cast
    have hident : (x : ℤ) ^ 4 + 1 = (x ^ 2 + 1) * (x ^ 2 - 1) + 2 := by ring
    rw [hident, Int.add_emod]
    simp
  rw [jacobiSym.mod_left' hmod, jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),
    ZMod.χ₈_nat_eq_if_mod_eight]
  simp [ha, show (x ^ 2 + 1) % 2 = 1 by omega]

/-- For every bound a larger prime witnesses the half-factorial obstruction. -/
theorem euclidean_witness (B : ℕ) :
    ∃ x p : ℕ, B < p ∧ p.Prime ∧ p ∣ x ^ 4 + 1 ∧ ¬ IsSquare ((x : ZMod p) ^ 2 + 1) := by
  let m := ∏ i ∈ Finset.range (B + 1), (2 * i + 1)
  have hm : Odd m := by
    apply Finset.prod_induction _ Odd (fun _ _ => Odd.mul) (by decide : Odd (1 : ℕ))
    exact fun i _ => ⟨i, rfl⟩
  let x := 2 * m
  have hx : x % 4 = 2 := by obtain ⟨t, ht⟩ := hm; dsimp [x]; omega
  obtain ⟨p, hp, hd, hj⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one
    (jacobi_obstruction x hx)
  have hodd : Odd p := by
    rcases hp.eq_two_or_odd' with rfl | h
    · have he : x % 2 = 0 := by omega
      have := Nat.mod_eq_zero_of_dvd hd
      simp [Nat.add_mod, Nat.pow_mod, he] at this
    · exact h
  have hb : B < p := by
    by_contra! hsmall
    obtain ⟨i, hi⟩ := hodd
    have hmem : i ∈ Finset.range (B + 1) := Finset.mem_range.mpr (by omega)
    have hpm : p ∣ m := hi ▸ Finset.dvd_prod_of_mem (fun i : ℕ => 2 * i + 1) hmem
    have hpx : p ∣ x := dvd_mul_of_dvd_right hpm 2
    have hone : p ∣ 1 := (Nat.dvd_add_iff_right (dvd_pow hpx (by decide : 4 ≠ 0))).mpr hd
    exact hp.not_dvd_one hone
  refine ⟨x, p, hb, hp, hd, ?_⟩
  simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one hj

/-- At every odd prime divisor of `x^4+1`, the residue of `x` has order eight. -/
theorem fourth_power_prime_mod_eight {x p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hd : p ∣ x ^ 4 + 1) : p % 8 = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (2 < p) := ⟨hp2⟩
  have hzero := (ZMod.natCast_eq_zero_iff (x ^ 4 + 1) p).mpr hd
  push_cast at hzero
  have hfour : (x : ZMod p) ^ 4 = -1 := eq_neg_of_add_eq_zero_left hzero
  have height : (x : ZMod p) ^ 8 = 1 := by
    rw [show 8 = 4 * 2 by decide, pow_mul, hfour]; norm_num
  have horder : orderOf (x : ZMod p) = 8 :=
    orderOf_eq_prime_pow (p := 2) (n := 2) (by simpa [hfour] using (ZMod.neg_one_ne_one (n := p))) height
  have hnz : (x : ZMod p) ≠ 0 := by intro h; simp [h] at height
  have hdvd := ZMod.orderOf_dvd_card_sub_one hnz
  rw [horder] at hdvd
  omega

theorem midpoint_power_obstruction {x p : ℕ} (hp : p.Prime) (hmod : p % 8 = 1)
    (hd : p ∣ x ^ 4 + 1) (hs : ¬ IsSquare ((x : ZMod p) ^ 2 + 1)) :
    (-4 : ZMod p) ^ ((p - 1) / 8) ≠ 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hzero := (ZMod.natCast_eq_zero_iff (x ^ 4 + 1) p).mpr hd
  push_cast at hzero
  have hfour : ((x : ZMod p) ^ 2 + 1) ^ 4 = -4 := by
    linear_combination ((x : ZMod p) ^ 4 + 4 * x ^ 2 + 5) * hzero
  have hnz : (x : ZMod p) ^ 2 + 1 ≠ 0 := by
    intro hz
    exact hs (hz ▸ ⟨0, by simp⟩)
  intro h
  rw [← hfour, ← pow_mul, show 4 * ((p - 1) / 8) = p / 2 by omega] at h
  exact hs ((ZMod.euler_criterion p hnz).mpr h)

theorem unbounded_midpoint_obstruction (B : ℕ) :
    ∃ k > B, (2 * k + 1).Prime ∧ (2 * k + 1) % 8 = 1 ∧
      (-4 : ZMod (2 * k + 1)) ^ (k / 4) ≠ 1 := by
  obtain ⟨x, p, hB, hp, hd, hs⟩ := euclidean_witness (2 * B + 3)
  have hmod := fourth_power_prime_mod_eight hp (by omega) hd
  let k := (p - 1) / 2
  have hk : 2 * k + 1 = p := by dsimp [k]; omega
  refine ⟨k, by dsimp [k]; omega, ?_⟩
  rw [hk]
  exact ⟨hp, hmod, (show k / 4 = (p - 1) / 8 by dsimp [k]; omega) ▸
    midpoint_power_obstruction hp hmod hd hs⟩

/-- The prime midpoint test unconditionally excludes an unbounded set of indices. -/
theorem arbitrarily_large_excluded_midpoints (B : ℕ) :
    ∃ k : ℕ, B < k ∧ (2 * k + 1).Prime ∧ (2 * k + 1) % 8 = 1 ∧
      ∀ n : ℕ, n ^ 2 ≠ k.factorial + 1 := by
  obtain ⟨k, hk, hp, hr, hnon⟩ := unbounded_midpoint_obstruction B
  refine ⟨k, hk, hp, hr, fun n heq => hnon ?_⟩
  have test := (midpoint_eighth_power hp rfl hr heq).2
  rwa [show (2 * k + 1 - 1) / 8 = k / 4 by omega] at test

set_option maxRecDepth 12000 in
private theorem checked_indices :
    ∀ b : Fin 12, ∀ r : Fin 47, let k := (b : ℕ) * 47 + r
      (Nat.sqrt (k.factorial + 1)) ^ 2 = k.factorial + 1 → k = 4 ∨ k = 5 ∨ k = 7 := by
  intro b
  fin_cases b <;> decide +kernel

/-- Classification of factorial-square solutions through index 563. -/
theorem small_range {n k : ℕ} (hk : k ≤ 563) (heq : n ^ 2 = k.factorial + 1) :
    n = 5 ∧ k = 4 ∨ n = 11 ∧ k = 5 ∨ n = 71 ∧ k = 7 := by
  have hs : Nat.sqrt (k.factorial + 1) = n := by rw [← heq, Nat.sqrt_eq']
  have h := checked_indices ⟨k / 47, by omega⟩ ⟨k % 47, by omega⟩
  dsimp only at h
  rw [show k / 47 * 47 + k % 47 = k by omega] at h
  specialize h (by simpa [hs] using heq)
  rcases h with rfl | rfl | rfl <;> norm_num [Nat.factorial] at hs <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005563.main := by
  intro h1 h2 n k
  constructor
  · intro heq
    by_cases hk : 563 < k
    · exfalso
      by_cases hp : (k + 1).Prime
      · obtain ⟨hd, hs⟩ := wilson_quotient_square hp rfl heq
        exact (h1 (k + 1) (by omega) hp (by simpa using hd)) (by simpa using hs)
      · have hmid (hq : (2 * k + 1).Prime) (hr : (2 * k + 1) % 8 = 1) :
            (-4 : ZMod (2 * k + 1)) ^ (k / 4) = 1 := by
          have test := (midpoint_eighth_power hq rfl hr heq).2
          rwa [show (2 * k + 1 - 1) / 8 = k / 4 by omega] at test
        obtain ⟨p, d, hprime, hoff, hnon⟩ := h2 k hk hp hmid
        exact hnon (complementary_factorial_square hprime hoff heq)
    · exact small_range (by omega) heq
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide +kernel

theorem prime_witness_of_nonsquare {N : ℕ} (hn : N % 4 = 1) (hns : ¬ IsSquare N) :
    ∃ p : ℕ, p.Prime ∧ jacobiSym (N : ℤ) p = -1 := by
  have hn0 : N ≠ 0 := by omega
  have hex : ∃ q ∈ N.primeFactors, Odd (N.factorization q) := by
    by_contra! hall
    apply hns
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨∏ q ∈ N.primeFactors, q ^ (N.factorization q / 2), ?_⟩
    rw [← Finset.prod_pow]
    calc
      N = ∏ q ∈ N.primeFactors, q ^ N.factorization q := Nat.prod_primeFactors_pow_factorization hn0
      _ = _ := by
        apply Finset.prod_congr rfl
        intro q hq
        rw [← pow_mul]
        have hqeven := hall q hq
        rw [Nat.odd_iff] at hqeven
        congr 1
        omega
  obtain ⟨q, hq, he⟩ := hex
  have hqp := Nat.prime_of_mem_primeFactors hq
  let _ : Fact q.Prime := ⟨hqp⟩
  have hq2 : q ≠ 2 := by
    rintro rfl
    have := Nat.dvd_of_mem_primeFactors hq
    omega
  let m := N / q ^ N.factorization q
  have hm : m ≠ 0 := (Nat.ordCompl_pos q hn0).ne'
  have hc : q.Coprime (2*m) := ((Nat.coprime_primes hqp Nat.prime_two).mpr hq2).mul_right
    (Nat.coprime_ordCompl hqp hn0)
  obtain ⟨u, hu⟩ := FiniteField.exists_nonsquare (F := ZMod q) (by simpa only [ZMod.ringChar_zmod_n] using hq2)
  obtain ⟨a, haq, ha2m⟩ := Nat.chineseRemainder hc u.val 1
  have ham : a ≡ 1 [MOD m] := ha2m.of_dvd (dvd_mul_left m 2)
  have ha2 : a ≡ 1 [MOD 2] := ha2m.of_dvd (dvd_mul_right 2 m)
  have hau : jacobiSym (a : ℤ) q = -1 := by
    apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
    have hcq := (ZMod.natCast_eq_natCast_iff a u.val q).mpr haq
    rw [ZMod.natCast_zmod_val] at hcq
    simpa only [Int.cast_natCast, hcq] using hu
  have han : jacobiSym (a : ℤ) N = -1 := by
    have ham' : jacobiSym (a : ℤ) m = 1 := by
      calc
        _ = jacobiSym ((1 : ℕ) : ℤ) m := jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr ham)
        _ = 1 := by simp
    calc
      _ = jacobiSym (a : ℤ) (q ^ N.factorization q * m) := by rw [Nat.ordProj_mul_ordCompl_eq_self]
      _ = -1 := by rw [jacobiSym.mul_right' _ (pow_ne_zero _ hqp.ne_zero) hm,
                        jacobiSym.pow_right, hau, ham', mul_one, he.neg_one_pow]
  have hrev : jacobiSym (N : ℤ) a = -1 := by
    rwa [jacobiSym.quadratic_reciprocity_one_mod_four hn (Nat.odd_iff.mpr ha2)]
  obtain ⟨p, hp, _, h⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hrev
  exact ⟨p, hp, h⟩

/-- Each of the two remaining arithmetic problems follows from the classification. -/
theorem converse (hall : type_of% @OMA.S_oeis_a005563.main) : H1 ∧ H2 := by
  have hlarge {n k : ℕ} (hk : 7 < k) (heq : n ^ 2 = k.factorial + 1) : False := by
    rcases (hall n k).mp heq with h | h | h <;> omega
  constructor
  · intro p hp _ hd
    rintro ⟨m, hm⟩
    have hcancel := Nat.div_mul_cancel hd
    rw [hm] at hcancel
    apply hlarge (n := m * p) (k := p - 1) (by omega)
    rw [← hcancel]
    ring
  · intro k hk _ _
    have hns : ¬ IsSquare (k.factorial + 1) := by
      rintro ⟨n, hn⟩
      exact hlarge (by omega : 7 < k) (by simpa [sq] using hn.symm)
    have hd : 4 ∣ k.factorial := Nat.dvd_factorial (by decide) (by omega)
    obtain ⟨p, hp, hj⟩ := prime_witness_of_nonsquare (by omega : (k.factorial + 1) % 4 = 1) hns
    have hw : ¬ IsSquare ((k.factorial : ZMod p) + 1) := by
      simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one hj
    obtain ⟨d, hoff, hnon⟩ := complementary_nonsquare_witness hp hw
    exact ⟨p, d, hp, hoff, hnon⟩

end OMA.R_oeis_a005563_R2
