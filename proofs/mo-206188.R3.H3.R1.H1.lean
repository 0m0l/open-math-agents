import OMAReductions.R_mo_206188_R3_H3_R1

/-!
For every distinct prime p the geometric factor is p/(p-1).
Use the union with divisors up to 10 of the cube of the squarefree
small-prime part. Bounding the sum over that union removes the small
denominators even when they do not occur in the original integer.
If some denominator is at most 10, use the 240 divisors of 10!/2.
-/

namespace ShortDenominators
open Finset
open OMA.R_mo_206188_R3_H3_R1

def factor (p : ℕ) : ℚ := p / ((p : ℚ) - 1)

lemma factor_pos {p : ℕ} (h : 2 ≤ p) : 0 < factor p := by
  have hp : (2 : ℚ) ≤ p := by exact_mod_cast h
  exact div_pos (by linarith) (by linarith)

lemma geom {p : ℕ} (h : Nat.Prime p) (e : ℕ) :
    (∑ k ∈ range (e + 1), (p : ℚ) ^ k) ≤ factor p * (p : ℚ) ^ e := by
  have hp : (2 : ℚ) ≤ p := by exact_mod_cast h.two_le
  rw [geom_sum_eq (by linarith : (p : ℚ) ≠ 1), factor, div_mul_eq_mul_div,
    pow_succ', div_le_div_iff_of_pos_right (by linarith : 0 < (p : ℚ) - 1)]
  linarith

lemma total {n : ℕ} (hn : 0 < n) :
    (∑ d ∈ n.divisors, (d : ℚ)) ≤ (∏ p ∈ n.primeFactors, factor p) * n := by
  have e := congrArg (Nat.cast : ℕ → ℚ) (Nat.sum_divisors hn.ne')
  push_cast at e
  have t := congrArg (Nat.cast : ℕ → ℚ) (Nat.prod_primeFactors_pow_factorization hn.ne')
  push_cast at t
  rw [e]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, factor p * (p : ℚ) ^ n.factorization p :=
      Finset.prod_le_prod (fun p _ => by positivity)
        (fun p hp => geom (Nat.prime_of_mem_primeFactors hp) _)
    _ = _ := by rw [Finset.prod_mul_distrib, ← t]

lemma scale {m : ℕ} (hm : 0 < m) (A : Finset ℕ) (dv : ∀ d ∈ A, d ∣ m) :
    (∑ d ∈ A, (1 : ℚ) / d) * m = (∑ d ∈ A, ((m/d : ℕ) : ℚ)) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h := dv d hd
  have pos : 0 < d := Nat.pos_of_dvd_of_pos h hm
  rw [Nat.cast_div h (by positivity), div_mul_eq_mul_div, one_mul]

lemma majorant {m : ℕ} (hm : 0 < m) (A : Finset ℕ) (dv : ∀ d ∈ A, d ∣ m) :
    (∑ d ∈ A, (1 : ℚ) / d) ≤ ∏ p ∈ m.primeFactors, factor p := by
  have inj : Set.InjOn (fun d => m/d) (A : Set ℕ) := by
    intro x hx y hy he
    exact (Nat.div_div_self (dv x hx) hm.ne').symm.trans
      ((congrArg (m / ·) he).trans (Nat.div_div_self (dv y hy) hm.ne'))
  have sub : A.image (fun d => m/d) ⊆ m.divisors := by
    intro d hd
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (dv k hk), hm.ne'⟩
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (m : ℚ))
  rw [scale hm A dv]
  apply le_trans _ (total hm)
  rw [← Finset.sum_image (f := fun d : ℕ => (d : ℚ)) inj]
  exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)

def smallPrimes : Finset ℕ := {2,3,5,7}

def short (S : Finset ℕ) : Finset ℕ :=
  (range 11).filter (fun d => d ∣ (∏ p ∈ S, p)^3)

/- Check the geometric tails for the 15 choices of small primes. -/
set_option maxHeartbeats 1500000 in
lemma patterns : ∀ S ∈ smallPrimes.powerset, S.card ≤ 3 →
    (11/10 : ℚ) ^ (3-S.card) * (∏ p ∈ S, factor p) <
      100/101 + ∑ d ∈ short S, (1 : ℚ)/d := by
  decide +kernel

lemma end_bound {m : ℕ} (h : m.primeFactors.card ≤ 3) :
    (∏ p ∈ m.primeFactors, factor p) <
      100/101 + ∑ d ∈ short (m.primeFactors ∩ smallPrimes), (1 : ℚ)/d := by
  let S := m.primeFactors ∩ smallPrimes
  have sub : S ⊆ m.primeFactors := inter_subset_left
  have test := patterns S (mem_powerset.mpr inter_subset_right) ((card_le_card sub).trans h)
  apply lt_of_le_of_lt _ test
  rw [← prod_sdiff sub]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg (fun p hp =>
    (factor_pos (Nat.prime_of_mem_primeFactors (sub hp)).two_le).le))
  have large : ∀ p ∈ m.primeFactors \ S, 11 ≤ p := by
    intro p hp
    obtain ⟨hp, hsp⟩ := mem_sdiff.mp hp
    have pr := Nat.prime_of_mem_primeFactors hp
    by_contra! hlt
    have ht : ∀ i : Fin 11, Nat.Prime i.val → i.val ∈ smallPrimes := by decide +kernel
    exact hsp (mem_inter.mpr ⟨hp, ht ⟨p,hlt⟩ pr⟩)
  calc
    _ ≤ ∏ _p ∈ m.primeFactors \ S, (11/10 : ℚ) := by
      apply Finset.prod_le_prod
      · intro p hp
        exact (factor_pos ((by decide : 2 ≤ 11).trans (large p hp))).le
      · intro p hp
        have h11 : (11 : ℚ) ≤ p := by exact_mod_cast large p hp
        rw [factor, div_le_iff₀ (by linarith : 0 < (p : ℚ)-1)]
        linarith
    _ ≤ _ := by
      rw [prod_const, card_sdiff_of_subset sub]
      exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le_sub_right h _)

lemma tail {m : ℕ} (hm : 0 < m) (few : m.primeFactors.card ≤ 3)
    (A : Finset ℕ) (divs : ∀ d ∈ A, d ∣ m) (large : ∀ d ∈ A, 10 < d) :
    (∑ d ∈ A, (1 : ℚ)/d) < 100/101 := by
  let S := m.primeFactors ∩ smallPrimes
  have shortDv : ∀ d ∈ short S, d ∣ m^3 := by
    intro d hd
    have h := (mem_filter.mp hd).2
    exact h.trans (pow_dvd_pow_of_dvd ((prod_dvd_prod_of_subset S m.primeFactors
      (fun p => p) inter_subset_left).trans (Nat.prod_primeFactors_dvd m)) 3)
  have both : ∀ d ∈ A ∪ short S, d ∣ m^3 := by
    intro d hd
    rcases mem_union.mp hd with ha | hs
    · exact dvd_trans (divs d ha) (dvd_pow_self m (by decide : (3 : ℕ) ≠ 0))
    · exact shortDv d hs
  have dis : Disjoint A (short S) := by
    apply disjoint_left.mpr
    intro d hd hs
    have h1 := large d hd
    have h2 := mem_range.mp (mem_filter.mp hs).1
    omega
  have v := majorant (pow_pos hm 3) _ both
  rw [sum_union dis, Nat.primeFactors_pow_succ m 2] at v
  exact lt_of_add_lt_add_right (v.trans_lt (end_bound few))

/-- All 240 divisors of 10!/2. -/
def pool : Finset ℕ :=
  (((range 8) ×ˢ (range 5)) ×ˢ ((range 3) ×ˢ (range 2))).image
    (fun p => (2^p.1.1 * 3^p.1.2) * (5^p.2.1 * 7^p.2.2))

set_option maxHeartbeats 1500000 in
lemma pool_eq : pool = Nat.divisors 1814400 := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    have test : ∀ a ∈ pool, a ∣ 1814400 := by decide +kernel
    exact Nat.mem_divisors.mpr ⟨test x hx, by decide⟩
  · have size : pool.card = 240 := by decide +kernel
    rw [size, show 1814400 = (2^7*3^4)*(5^2*7^1) by decide,
      Nat.Coprime.card_divisors_mul (by decide : Nat.Coprime (2^7*3^4) (5^2*7^1)),
      Nat.Coprime.card_divisors_mul (by decide : Nat.Coprime (2^7) (3^4)),
      Nat.Coprime.card_divisors_mul (by decide : Nat.Coprime (5^2) (7^1)),
      Nat.divisors_prime_pow Nat.prime_two, Nat.divisors_prime_pow Nat.prime_three,
      Nat.divisors_prime_pow (by decide : Nat.Prime 5),
      Nat.divisors_prime_pow (by decide : Nat.Prime 7)]
    simp

def filterPool (m : ℕ) : Finset ℕ :=
  pool.filter (fun d => d ∣ m ∧ (10 < d ∨ 2*m ∣ d.factorial) ∧ (m = 259200 → d ≠ 10))

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
lemma finite_cases : ∀ a ∈ pool, 100 < a → ¬ 210 ∣ a →
    101 * (∑ d ∈ filterPool a, a/d) < 100*a := by
  decide +kernel

theorem estimate : H1 := by
  intro m hm few A divs
  by_cases many : ∀ d ∈ A, 10 < d
  · exact rescale m hm A (fun d hd => (divs d hd).2.1)
      (tail (by omega) few A (fun d hd => (divs d hd).2.1) many)
  push Not at many
  obtain ⟨d,hd,le⟩ := many
  have mainDv : m ∣ 1814400 := by
    have t : 2*m ∣ Nat.factorial 10 :=
      ((divs d hd).2.2.1).trans (Nat.factorial_dvd_factorial le)
    exact (Nat.dvd_div_iff_mul_dvd (show 2 ∣ Nat.factorial 10 by decide)).mpr t
  have inPool : m ∈ pool := by
    rw [pool_eq]
    exact Nat.mem_divisors.mpr ⟨mainDv, by decide⟩
  have notFour : ¬ 210 ∣ m := by
    intro ht
    have four : (210 : ℕ).primeFactors.card = 4 := by decide +kernel
    have le := card_le_card (Nat.primeFactors_mono ht (by omega))
    omega
  have sub : A ⊆ filterPool m := by
    intro x hx
    have dv := (divs x hx).2.1
    refine mem_filter.mpr ⟨?_, dv, Or.inr (divs x hx).2.2.1, (divs x hx).2.2.2⟩
    rw [pool_eq]
    exact Nat.mem_divisors.mpr ⟨dv.trans mainDv, by decide⟩
  apply lt_of_le_of_lt _ (finite_cases m inPool hm notFour)
  exact Nat.mul_le_mul_left 101
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))

end ShortDenominators

theorem OMA.solution : OMA.R_mo_206188_R3_H3_R1.H1 := ShortDenominators.estimate
