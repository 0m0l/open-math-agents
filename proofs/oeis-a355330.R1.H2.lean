import OMAReductions.R_oeis_a355330_R1

/-!
For the complement question in J. Sándor, *On Vandiver's arithmetical function – I*
(2021), Conjecture 2, it suffices to consider exponents that are powers of two. A persistent
Vandiver inequality would force the divisor count of consecutive products of
Fermat numbers to grow by squaring at each step. The prime factors of the next
Fermat number are too large to sustain this growth.
-/

namespace SandorComplement

open Finset OMA.S_oeis_a355330

private def tau (n : ℕ) : ℕ := n.divisors.card

private theorem lower (n : ℕ) : n ^ tau n ≤ vandiver n ^ 2 := by
  calc
    _ = ∏ _d ∈ n.divisors, n := by simp [tau]
    _ = ∏ d ∈ n.divisors, d * (n / d) := by
      apply prod_congr rfl
      intro d hd
      exact (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)).symm
    _ ≤ ∏ d ∈ n.divisors, (d + 1) * (n / d + 1) := by
      exact prod_le_prod' fun _ _ => Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
    _ = _ := by rw [prod_mul_distrib, Nat.prod_div_divisors n (fun d => d+1), pow_two]; rfl

private theorem upper (n : ℕ) : vandiver n ≤ (n+1) ^ tau n := by
  calc
    vandiver n ≤ ∏ _d ∈ n.divisors, (n+1) :=
      prod_le_prod' fun _ hd => Nat.succ_le_succ
        (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd))
    _ = _ := by simp [tau]

private theorem compare_counts {a b : ℕ} (ha : 3 ≤ a) (hb : b = a+2)
    (h : vandiver a ≤ vandiver b) : tau a ≤ 4 * tau b := by
  apply (Nat.pow_le_pow_iff_right (by omega : 1 < a)).mp
  calc
    _ ≤ vandiver a ^ 2 := lower a
    _ ≤ vandiver b ^ 2 := Nat.pow_le_pow_left h _
    _ ≤ ((b+1) ^ tau b) ^ 2 := Nat.pow_le_pow_left (upper b) _
    _ ≤ ((a^2) ^ tau b) ^ 2 := by
      exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (by nlinarith : b+1 ≤ a^2) _) _
    _ = _ := by simp only [← pow_mul]; congr 1; ring

private def minus (r : ℕ) := ∏ i ∈ range r, Nat.fermatNumber i

private theorem pair_eq (r : ℕ) : Nat.fermatNumber r = minus r + 2 :=
  Nat.fermatNumber_eq_prod_add_two r

private theorem counts_succ (r : ℕ) :
    tau (minus (r+1)) = tau (minus r) * tau (Nat.fermatNumber r) := by
  have cop : (minus r).Coprime (Nat.fermatNumber r) :=
    Nat.Coprime.prod_left fun i hi => Nat.coprime_fermatNumber_fermatNumber
      (Nat.ne_of_lt (mem_range.mp hi))
  simpa [tau,minus,prod_range_succ] using cop.card_divisors_mul

private theorem start_count {s : ℕ} (hs : 3 ≤ s) : 8 ≤ tau (minus s) := by
  induction s, hs using Nat.le_induction with
  | base => decide +kernel
  | succ r _ ih =>
    have hn := Nat.three_le_fermatNumber r
    have hpos : 1 ≤ tau (Nat.fermatNumber r) :=
      Finset.one_le_card.mpr ⟨_, Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩⟩
    rw [counts_succ]
    exact ih.trans (by simpa using Nat.mul_le_mul_left (tau (minus r)) hpos)

private theorem fermat_count (r : ℕ) (hr : 1 < r) :
    tau (Nat.fermatNumber r) ^ r ≤ Nat.fermatNumber r := by
  let n := Nat.fermatNumber r
  have hn : n ≠ 0 := (Nat.zero_lt_of_lt (Nat.two_lt_fermatNumber r)).ne'
  change n.divisors.card ^ r ≤ n
  rw [Nat.card_divisors hn, ← prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      apply prod_le_prod'
      intro p hp
      have pp := Nat.prime_of_mem_primeFactors hp
      obtain ⟨k, hk⟩ := Nat.fermat_primeFactors_one_lt r p hr pp (Nat.dvd_of_mem_primeFactors hp)
      have hk0 : 0 < k := by
        by_contra! hz
        have := pp.two_le
        simp [show k = 0 by omega] at hk
        omega
      have factor : 2^r ≤ p := calc
        2^r ≤ 2^(r+2) := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ k * 2^(r+2) := by simpa using Nat.mul_le_mul_right (2^(r+2)) hk0
        _ ≤ p := by omega
      let e := n.factorization p
      calc
        (e+1)^r ≤ (2^e)^r := Nat.pow_le_pow_left Nat.lt_two_pow_self _
        _ = (2^r)^e := by rw [← pow_mul, ← pow_mul, Nat.mul_comm e r]
        _ ≤ p^e := Nat.pow_le_pow_left factor _
    _ = _ := (Nat.prod_primeFactors_pow_factorization hn).symm

private theorem dips (S : ℕ) : ∃ r ≥ S, vandiver (Nat.fermatNumber r) < vandiver (minus r) := by
  by_contra! h
  let s := max S 3
  have hs : 3 ≤ s := le_max_right _ _
  have hS : S ≤ s := le_max_left _ _
  have ratio (j : ℕ) : tau (minus (s+j)) ≤ 4 * tau (Nat.fermatNumber (s+j)) := by
    have hm : Nat.fermatNumber 3 ≤ Nat.fermatNumber (s+j) :=
      Nat.fermatNumber_mono (by omega)
    have h3 : Nat.fermatNumber 3 = 257 := by decide
    have pair := pair_eq (s+j)
    exact compare_counts (by omega) pair (h (s+j) (by omega))
  have growth (j : ℕ) : 4 * 2 ^ (2 ^ j) ≤ tau (minus (s+j)) := by
    induction j with
    | zero => simpa using start_count hs
    | succ j ih =>
      have next : 2 ^ (2 ^ j) ≤ tau (Nat.fermatNumber (s+j)) := by
        have := ratio j
        omega
      have prod := Nat.mul_le_mul ih next
      rw [← Nat.add_assoc, counts_succ]
      convert! prod using 1
      rw [pow_succ (2 : ℕ) j, Nat.mul_two, pow_add]
      ring
  let j := 2^s + 1
  have below : 2^(2^j) ≤ tau (Nat.fermatNumber (s+j)) := by
    have := growth j
    have := ratio j
    omega
  have hr : 1 < s+j := (show 1 < 3 by decide).trans_le (hs.trans (Nat.le_add_right _ _))
  have bound := (Nat.pow_le_pow_left below (s+j)).trans (fermat_count (s+j) hr)
  have big : 2^(s+j) + 1 ≤ 2^j * (s+j) := by
    rw [pow_add]
    have hp : 0 < 2^j := Nat.two_pow_pos _
    have hj : 2^s < s+j := by dsimp [j]; omega
    nlinarith [Nat.mul_le_mul_left (2^j) hj]
  have impossible := (Nat.pow_le_pow_right (n := 2) (by decide) big).trans
    (by simpa only [← pow_mul] using bound)
  change 2^(2^(s+j)+1) ≤ 2^(2^(s+j))+1 at impossible
  rw [pow_succ] at impossible
  have hp : 1 < 2^(2^(s+j)) := Nat.one_lt_two_pow (Nat.two_pow_pos _).ne'
  omega

/-- The strict reverse Vandiver inequality occurs at arbitrarily late dyadic exponents. -/
theorem dyadic (S : ℕ) : ∃ r ≥ S,
    vandiver (2 ^ (2 ^ r) + 1) < vandiver (2 ^ (2 ^ r) - 1) := by
  obtain ⟨r, hr, h⟩ := dips S
  have pair := pair_eq r
  change 2 ^ (2 ^ r) + 1 = _ at pair
  exact ⟨r, hr, by rwa [show 2 ^ (2 ^ r) - 1 = minus r by omega]⟩

end SandorComplement

theorem OMA.solution : OMA.R_oeis_a355330_R1.H2 := by
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨r, hr, h⟩ := SandorComplement.dyadic N
  refine ⟨2^r, ⟨Nat.two_pow_pos _, ?_⟩, lt_of_le_of_lt hr Nat.lt_two_pow_self⟩
  exact (le_of_lt h).not_gt
