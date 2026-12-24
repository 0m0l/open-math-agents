import OMAReductions.R_mo_499750_R3
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.ZMod.Basic

/-! Residue coverage of Fermat predecessors and the composite case with at most three prime factors. -/

-- Credit: @JJYYY-JJY
-- The local cofactor calculation follows @Pixelstorm44's R3.

namespace OMA.R_mo_499750_R3_H2_R1

open Function

private theorem square_iterate_mod (p s : ℕ) :
    ((fun x : ℕ => x * x % (p * p))^[s]) (2 % (p * p)) =
      (2 : ℕ) ^ (2 ^ s) % (p * p) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ (2 : ℕ) s, pow_mul, pow_two]
    exact (Nat.mul_mod _ _ _).symm

private theorem reduce_iterate {α : Type*} (f : α → α) (x : α) {T : ℕ}
    (h : f^[T] x = x) (r : ℕ) : f^[r] x = f^[r % T] x := by
  have hm (j : ℕ) : f^[T * j] x = x := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ, Function.iterate_add_apply, h, ih]
  nth_rw 1 [← Nat.mod_add_div r T]
  rw [Function.iterate_add_apply, hm]

private theorem cycle_check : ∀ p ∈ ({13, 41, 151, 241} : Finset ℕ),
    ((fun x : ℕ => x * x % (p * p))^[124]) (2 % (p * p)) =
      ((fun x : ℕ => x * x % (p * p))^[4]) (2 % (p * p)) := by
  decide +kernel

private theorem primes_check : ∀ p ∈ ({13, 41, 151, 241} : Finset ℕ), p.Prime ∧ p ≠ 2 := by
  decide +kernel

private theorem coverage_check : ∀ r : Fin 120, ∃ p ∈ ({13, 41, 151, 241} : Finset ℕ),
    let v := ((fun x : ℕ => x * x % (p * p))^[4 + (r : ℕ)]) (2 % (p * p)) - 1
    p ≤ v % p + v / p % p := by
  decide +kernel

private theorem carry_after_four (s : ℕ) (hs : 4 ≤ s) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≤
      (2 ^ (2 ^ s) - 1) % p + (2 ^ (2 ^ s) - 1) / p % p := by
  let r := s - 4
  obtain ⟨p, hp, hc⟩ := coverage_check ⟨r % 120, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hpprime, hp2⟩ := primes_check p hp
  let f : ℕ → ℕ := fun x => x * x % (p * p)
  let x : ℕ := 2 % (p * p)
  have hcycle : f^[120] (f^[4] x) = f^[4] x := by
    rw [← Function.iterate_add_apply]
    exact cycle_check p hp
  have hshift : s = r + 4 := by omega
  have hstate : f^[s] x = f^[4 + r % 120] x := by
    rw [hshift, Function.iterate_add_apply, reduce_iterate f _ hcycle,
      ← Function.iterate_add_apply, Nat.add_comm (r % 120) 4]
  let k : ℕ := 2 ^ (2 ^ s)
  let y : ℕ := k % (p * p)
  have hypos : 0 < y := by
    by_contra! h
    have hdvd : p * p ∣ k := Nat.dvd_iff_mod_eq_zero.mpr (Nat.eq_zero_of_le_zero h)
    have hd : p ∣ 2 := hpprime.dvd_of_dvd_pow ((dvd_mul_right p p).trans hdvd)
    exact (Nat.dvd_prime Nat.prime_two).mp hd |>.elim hpprime.ne_one hp2
  have hrep : k - 1 = (y - 1) + p * p * (k / (p * p)) := by
    have h := Nat.mod_add_div k (p * p)
    change y + p * p * (k / (p * p)) = k at h
    omega
  have hrep' : k - 1 = (y - 1) + p * (p * (k / (p * p))) := by rw [hrep, mul_assoc]
  have hmod : (k - 1) % p = (y - 1) % p := by
    rw [hrep', Nat.add_mul_mod_self_left]
  have hdiv : (k - 1) / p % p = (y - 1) / p % p := by
    rw [hrep', Nat.add_mul_div_left _ _ hpprime.pos, Nat.add_mul_mod_self_left]
  have hy : y = f^[4 + r % 120] x := by
    rw [← hstate]
    exact (square_iterate_mod p s).symm
  refine ⟨p, hpprime, hp2, ?_⟩
  change p ≤ (k - 1) % p + (k - 1) / p % p
  rw [hmod, hdiv, hy]
  exact hc

/-- All predecessors of powers occurring in Fermat numbers, beyond the stated cutoff. -/
private theorem fermat_predecessor_carry (s : ℕ) (hs : 3 ≤ s) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≤
      (2 ^ (2 ^ s) - 1) % p + (2 ^ (2 ^ s) - 1) / p % p := by
  by_cases h : s = 3
  · subst s
    exact ⟨13, by decide, by decide, by decide⟩
  · exact carry_after_four s (by omega)

private theorem exponent_of_prime_power_add_one (r : ℕ) (hr : 0 < r)
    (b : ℕ) (hb : 2 ≤ b) (hprime : (b ^ r + 1).Prime) : ∃ s : ℕ, r = 2 ^ s := by
  induction r using Nat.strong_induction_on generalizing b with
  | h r ih =>
    rcases Nat.even_or_odd r with he | ho
    · obtain ⟨q, hq⟩ := he
      have hq' : r = 2 * q := by omega
      have hqpos : 0 < q := by omega
      have hqprime : ((b ^ 2) ^ q + 1).Prime := by rwa [← pow_mul, ← hq']
      have hb2 : 2 ≤ b ^ 2 := hb.trans (by nlinarith)
      obtain ⟨s, hs⟩ := ih q (by omega) hqpos (b ^ 2) hb2 hqprime
      exact ⟨s + 1, by rw [hq', hs, pow_succ']⟩
    · have hd : b + 1 ∣ b ^ r + 1 := by simpa using ho.nat_add_dvd_pow_add_pow (x := b) (y := 1)
      have heq : b + 1 = b ^ r + 1 := ((Nat.dvd_prime hprime).mp hd).resolve_left (by omega)
      have hr1 : r = 1 := by
        by_contra hn
        have hlt := pow_lt_pow_right₀ (show 1 < b by omega) (show 1 < r by omega)
        rw [pow_one] at hlt
        omega
      exact ⟨0, by simpa using hr1⟩

/-- The prime-top, power-of-two-successor branch of the digit-carry problem. -/
private theorem prime_top_power_two_successor {k : ℕ} (hk : 78 < k) (hp : (k + 2).Prime)
    (hpow : ∃ r : ℕ, k + 1 = 2 ^ r) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≤ k % p + k / p % p := by
  obtain ⟨r, hr⟩ := hpow
  have hpos : 0 < r := by
    by_contra! hn
    have heq : r = 0 := by omega
    simp [heq] at hr
    omega
  have hF : (2 ^ r + 1).Prime := by rw [← hr]; simpa [Nat.add_assoc] using hp
  obtain ⟨s, hs⟩ := exponent_of_prime_power_add_one r hpos 2 le_rfl hF
  rw [hs] at hr
  have hkF : k = 2 ^ (2 ^ s) - 1 := by omega
  have hs3 : 3 ≤ s := by
    by_contra! h
    interval_cases s <;> norm_num at hkF <;> omega
  rw [hkF]
  exact fermat_predecessor_carry s hs3

private theorem local_cofactor {p n : ℕ} (hp : p ∈ n.primeFactors) :
    (∑ q ∈ n.primeFactors, n / q) ≡ n / p [MOD p] := by
  apply Nat.sum_modEq_single (by simp [hp])
  intro q hq hnq
  apply Nat.modEq_zero_iff_dvd.mpr
  have pp := Nat.prime_of_mem_primeFactors hp
  have qp := Nat.prime_of_mem_primeFactors hq
  have hc := (Nat.coprime_primes pp qp).mpr hnq.symm
  obtain ⟨t, ht⟩ := hc.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hq)
  exact ⟨t, by rw [ht, Nat.mul_comm p q, Nat.mul_assoc, Nat.mul_div_cancel_left _ qp.pos]⟩

private theorem odd_prime_factor_not_two {p n : ℕ} (ho : Odd n) (hp : p ∈ n.primeFactors) : p ≠ 2 := by
  rintro rfl
  have he := Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_of_mem_primeFactors hp)
  have h := Nat.odd_iff.mp ho
  omega

private theorem prime_le_cofactor {p n : ℕ} (ho : Odd n) (hn : ¬ n.Prime)
    (hp : p ∈ n.primeFactors)
    (hS : (∑ q ∈ n.primeFactors, n / q) ^ 2 + 2 ≡ 3 * (∑ q ∈ n.primeFactors, n / q) [MOD n]) :
    p ≤ n / p := by
  let _ : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  let S := ∑ q ∈ n.primeFactors, n / q
  have hp3 : 2 < p := lt_of_le_of_ne (Nat.prime_of_mem_primeFactors hp).two_le
    (odd_prime_factor_not_two ho hp).symm
  have hlocal := (ZMod.natCast_eq_natCast_iff S (n / p) p).mpr (local_cofactor hp)
  have hpoly' := (ZMod.natCast_eq_natCast_iff (S ^ 2 + 2) (3 * S) p).mpr
    (hS.of_dvd (Nat.dvd_of_mem_primeFactors hp))
  have hpoly : (S : ZMod p) ^ 2 + 2 = 3 * (S : ZMod p) := by exact_mod_cast hpoly'
  have hfac : ((S : ZMod p) - 1) * ((S : ZMod p) - 2) = 0 := by linear_combination hpoly
  rw [hlocal] at hfac
  have hdiv := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp)
  by_contra! hlt
  rcases mul_eq_zero.mp hfac with h | h
  · have hz := sub_eq_zero.mp h
    have h1 : n / p ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using hz)
    have heq : n / p = 1 := by
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (show 1 < p by omega)] using h1
    rw [heq, one_mul] at hdiv
    exact hn (hdiv ▸ Nat.prime_of_mem_primeFactors hp)
  · have hz := sub_eq_zero.mp h
    have h2 : n / p ≡ 2 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using hz)
    have heq : n / p = 2 := by
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hp3] using h2
    rw [heq] at hdiv
    have hmod := Nat.odd_iff.mp ho
    omega

private theorem reciprocal_large {n : ℕ}
    (hS : n + 2 ≤ 2 * (∑ p ∈ n.primeFactors, n / p)) :
    (1 / 2 : ℚ) < ∑ p ∈ n.primeFactors, (1 : ℚ) / p := by
  let S := ∑ p ∈ n.primeFactors, n / p
  have hR : (S : ℚ) = (n : ℚ) * ∑ p ∈ n.primeFactors, (1 : ℚ) / p := by
    dsimp [S]
    rw [Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Nat.cast_div_charZero (Nat.dvd_of_mem_primeFactors hp)]
    simp [div_eq_mul_inv]
  have hs : (n : ℚ) + 2 ≤ 2 * (S : ℚ) := by exact_mod_cast hS
  rw [hR] at hs
  by_contra! h
  have hh := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n : (0 : ℚ) ≤ n)
  linarith

private theorem reciprocal_sum_bound (A : Finset ℕ) (d : ℕ) (hd : 0 < d)
    (hA : ∀ p ∈ A, d ≤ p) (t : ℕ) (ht : A.card ≤ t) :
    (∑ p ∈ A, (1 : ℚ) / p) ≤ (t : ℚ) / d := by
  have hR : (0 : ℚ) < d := by exact_mod_cast hd
  have hterm (p : ℕ) (hp : p ∈ A) : (1 : ℚ) / p ≤ 1 / d := by
    exact div_le_div_of_nonneg_left zero_le_one hR (by exact_mod_cast hA p hp)
  calc _ ≤ ∑ _p ∈ A, (1 : ℚ) / d := Finset.sum_le_sum hterm
    _ = (A.card : ℚ) / d := by simp [nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast ht) hR.le

private theorem two_small_factors {n : ℕ} (ho : Odd n) (hcard : n.primeFactors.card ≤ 3)
    (hR : (1 / 2 : ℚ) < ∑ p ∈ n.primeFactors, (1 : ℚ) / p) :
    3 ∈ n.primeFactors ∧ ∃ q ∈ n.primeFactors, q ≠ 3 ∧ q ≤ 11 := by
  let A := n.primeFactors
  change A.card ≤ 3 at hcard
  change (1 / 2 : ℚ) < ∑ p ∈ A, (1 : ℚ) / p at hR
  have h3 : 3 ∈ A := by
    by_contra h3
    have hsep (p : ℕ) (hp : p ∈ A) (h5 : p ≠ 5) : 7 ≤ p := by
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hlo := hprime.two_le
      have hne2 := odd_prime_factor_not_two ho hp
      have hne3 : p ≠ 3 := by rintro rfl; contradiction
      by_contra! hhi
      interval_cases p <;> contradiction
    by_cases h5 : 5 ∈ A
    · have he : (A.erase 5).card ≤ 2 := by rw [Finset.card_erase_of_mem h5]; omega
      have hs := reciprocal_sum_bound (A.erase 5) 7 (by decide)
        (fun p hp => hsep p (Finset.mem_erase.mp hp).2 (Finset.mem_erase.mp hp).1) 2 he
      rw [← Finset.sum_erase_add A _ h5] at hR
      norm_num at hs hR
      linarith
    · have hs := reciprocal_sum_bound A 7 (by decide) (fun p hp =>
        hsep p hp (by rintro rfl; contradiction)) 3 hcard
      norm_num at hs hR
      linarith
  refine ⟨h3, ?_⟩
  by_contra! h
  have he : (A.erase 3).card ≤ 2 := by rw [Finset.card_erase_of_mem h3]; omega
  have hs := reciprocal_sum_bound (A.erase 3) 12 (by decide) (fun p hp =>
    Nat.succ_le_of_lt (h p (Finset.mem_erase.mp hp).2 (Finset.mem_erase.mp hp).1)) 2 he
  rw [← Finset.sum_erase_add A _ h3] at hR
  norm_num at hs hR
  linarith

private theorem composite_bound {n : ℕ} (ho : Odd n) (hsq : Squarefree n)
    (hn : ¬ n.Prime) (hcard : n.primeFactors.card ≤ 3)
    (hsize : n + 2 ≤ 2 * (∑ p ∈ n.primeFactors, n / p))
    (hS : (∑ q ∈ n.primeFactors, n / q) ^ 2 + 2 ≡ 3 * (∑ q ∈ n.primeFactors, n / q) [MOD n]) :
    n ≤ 1089 := by
  obtain ⟨h3, q, hq, hq3, hqle⟩ := two_small_factors ho hcard (reciprocal_large hsize)
  let U := n.primeFactors \ {3, q}
  have hpair : ({3, q} : Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset_iff.mpr ⟨h3, Finset.singleton_subset_iff.mpr hq⟩
  have hUcard : U.card ≤ 1 := by
    dsimp [U]
    rw [Finset.card_sdiff_of_subset hpair, Finset.card_pair hq3.symm]
    omega
  have hnrep : (∏ p ∈ U, p) * (3 * q) = n := by
    have hpProd : (∏ p ∈ ({3, q} : Finset ℕ), p) = 3 * q := by
      rw [Finset.prod_insert (by simp [hq3.symm]), Finset.prod_singleton]
    rw [← hpProd]
    change (∏ p ∈ n.primeFactors \ {3,q}, p) * (∏ p ∈ ({3,q} : Finset ℕ), p) = n
    rw [Finset.prod_sdiff hpair, Nat.prod_primeFactors_of_squarefree hsq]
  by_cases hU : U.Nonempty
  · obtain ⟨c, hc⟩ := hU
    have hUc : U = {c} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hc) (by simpa using hUcard)).symm
    have hcF := (Finset.mem_sdiff.mp hc).1
    have hcpos := (Nat.prime_of_mem_primeFactors hcF).pos
    rw [hUc, Finset.prod_singleton] at hnrep
    have hcle := prime_le_cofactor ho hn hcF hS
    rw [← hnrep, Nat.mul_div_cancel_left _ hcpos] at hcle
    rw [← hnrep]
    calc c * (3 * q) ≤ 33 * 33 := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by decide
  · rw [Finset.not_nonempty_iff_eq_empty.mp hU, Finset.prod_empty, one_mul] at hnrep
    omega

private theorem small_primes_check : ∀ p ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 31} : Finset ℕ),
    p.Prime ∧ p ≠ 2 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private theorem small_carry_table : ∀ j : Fin 1009, ∃ p ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 31} : Finset ℕ),
    p ≤ (79 + (j : ℕ)) % p + (79 + (j : ℕ)) / p % p := by decide +kernel

private theorem composite_at_most_three {k : ℕ} (hk : 78 < k) (ho : Odd (k + 2))
    (hsq : Squarefree (k + 2)) (hn : ¬(k + 2).Prime) (hcard : (k + 2).primeFactors.card ≤ 3)
    (hsize : k + 2 + 2 ≤ 2 * (∑ p ∈ (k + 2).primeFactors, (k + 2) / p))
    (hS : (∑ q ∈ (k + 2).primeFactors, (k + 2) / q) ^ 2 + 2 ≡
      3 * (∑ q ∈ (k + 2).primeFactors, (k + 2) / q) [MOD k + 2]) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≤ k % p + k / p % p := by
  have hb := composite_bound ho hsq hn hcard hsize hS
  obtain ⟨p, hp, hc⟩ := small_carry_table ⟨k - 79, by omega⟩
  obtain ⟨hpprime, hp2⟩ := small_primes_check p hp
  refine ⟨p, hpprime, hp2, ?_⟩
  have he : 79 + (k - 79) = k := by omega
  simpa only [he] using hc


/-- The prime-top case in which the intervening even number is not a power of two. -/
def H1 : Prop := ∀ k : ℕ, 78 < k → (k + 2).Prime →
  (¬ ∃ r : ℕ, k + 1 = 2 ^ r) →
  (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ k + 1 → (k + 1) / p % p = 1) →
  ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≤ k % p + k / p % p

/-- A composite top with at least four prime factors retains the original reciprocal-sum condition. -/
def H2 : Prop := ∀ k : ℕ, 78 < k →
  let n := k + 2
  let S := ∑ p ∈ n.primeFactors, n / p
  Odd n → Squarefree n → ¬n.Prime → 4 ≤ n.primeFactors.card →
  S ^ 2 + 2 ≡ 3 * S [MOD n] → n + 2 ≤ 2 * S →
  (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ k + 1 → (k + 1) / p % p = 1) →
  ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≤ k % p + k / p % p

theorem main : H1 → H2 → OMA.R_mo_499750_R3.H2 := by
  intro hprime hcomposite
  unfold OMA.R_mo_499750_R3.H2
  intro k hk
  dsimp only
  intro hodd hsq hcong hsize hcofactor
  by_cases hp : (k + 2).Prime
  · by_cases hpow : ∃ r : ℕ, k + 1 = 2 ^ r
    · exact prime_top_power_two_successor hk hp hpow
    · exact hprime k hk hp hpow hcofactor
  · have hS := hsize.resolve_left hp
    by_cases hsmall : (k + 2).primeFactors.card ≤ 3
    · exact composite_at_most_three hk hodd hsq hp hsmall hS hcong
    · exact hcomposite k hk hodd hsq hp (by omega) hcong hS hcofactor

end OMA.R_mo_499750_R3_H2_R1
