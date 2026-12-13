-- Credit: @MBimrose
import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H1_R2_H2_R1_H2_R2

/-!
# A63880 step `R1.H1.R2.H2.R1.H2.R2.H1`: the 2-adic valuation balance

For every odd `d`,
`v₂(σ 1 d) + ω(d) = v₂(usigma d) + ∑_{p ∣ d} v₂(e_p + 1)` (`e_p` = exponent of `p` in `d`).

Reduction `reductions/OeisA63880.mod_216_of_a.R1.H1.R2.H2.R1.H2.R2.lean` derives it from the
per-prime balance `v₂(σ(p^e)) + 1 = v₂(p^e + 1) + v₂(e + 1)` together with the multiplicative
factorisations of `σ` and `usigma` over prime powers.

The per-prime balance is proved elementarily: for even `e`, `σ(p^e)` is a sum of `e + 1` odd terms
and `p^e + 1 ≡ 2 (mod 8)`; for odd `e`, `p^e + 1 = (p + 1) * odd` and
`(p - 1) * σ(p^e) = p^(e+1) - 1` is handled by the `2`-adic lifting-the-exponent lemma
`padicValNat.pow_two_sub_one` (Mathlib, `Mathlib/NumberTheory/Multiplicity.lean`).
-/

open OeisA63880 Finset
open scoped ArithmeticFunction.sigma BigOperators

namespace OMA.A63880H1


open Finset


/-- The unitary divisors of `n ≠ 0` are the full prime-power products over subsets of
`n.primeFactors`. -/
theorem unitaryDivisors_eq_image {n : ℕ} (hn : n ≠ 0) :
    OeisA63880.unitaryDivisors n =
      n.primeFactors.powerset.image (fun s => ∏ p ∈ s, p ^ n.factorization p) := by
  ext d
  rw [OeisA63880.unitaryDivisors, Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
  constructor
  · rintro ⟨⟨hdvd, -⟩, hcop⟩
    have hd0 : d ≠ 0 := fun h => by
      rw [h] at hdvd
      exact hn (Nat.eq_zero_of_zero_dvd hdvd)
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr ?_, ?_⟩
    · intro p hp
      rw [Nat.mem_primeFactors] at hp ⊢
      exact ⟨hp.1, hp.2.1.trans hdvd, hn⟩
    · have hfac : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
        intro p hp
        rw [Nat.mem_primeFactors] at hp
        have hpd : p ∣ d := hp.2.1
        have hn_eq : n = d * (n / d) := (Nat.mul_div_cancel' hdvd).symm
        have hnd0 : n / d ≠ 0 := by
          rintro h
          rw [h, mul_zero] at hn_eq
          exact hn hn_eq
        have hnotdvd : ¬ p ∣ n / d := by
          intro h
          have hg : p ∣ Nat.gcd d (n / d) := Nat.dvd_gcd hpd h
          rw [hcop.gcd_eq_one] at hg
          exact hp.1.ne_one (Nat.dvd_one.mp hg)
        conv_lhs => rw [hn_eq]
        rw [Nat.factorization_mul hd0 hnd0]
        simp only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnotdvd, add_zero]
      calc ∏ p ∈ d.primeFactors, p ^ n.factorization p
          = ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
            Finset.prod_congr rfl (fun p hp => by rw [hfac p hp])
        _ = d := (Nat.prod_primeFactors_pow_factorization hd0).symm
  · rintro ⟨s, hs, rfl⟩
    have hsub : s ⊆ n.primeFactors := Finset.mem_powerset.mp hs
    have hsp : ∀ p ∈ s, p.Prime := fun p hp => (Nat.mem_primeFactors.mp (hsub hp)).1
    have hpos : 0 < ∏ p ∈ s, p ^ n.factorization p :=
      Finset.prod_pos (fun p hp => pow_pos (hsp p hp).pos _)
    have hsplit : (∏ x ∈ n.primeFactors \ s, x ^ n.factorization x) *
        ∏ x ∈ s, x ^ n.factorization x = n := by
      rw [Finset.prod_sdiff hsub]
      exact (Nat.prod_primeFactors_pow_factorization hn).symm
    have hD : n = (∏ x ∈ s, x ^ n.factorization x) *
        ∏ x ∈ n.primeFactors \ s, x ^ n.factorization x := by
      rw [mul_comm, hsplit]
    have hdiv : n / (∏ p ∈ s, p ^ n.factorization p)
        = ∏ x ∈ n.primeFactors \ s, x ^ n.factorization x := by
      nth_rewrite 1 [hD]
      rw [Nat.mul_div_cancel_left _ hpos]
    refine ⟨⟨?_, hn⟩, ?_⟩
    · refine ⟨∏ x ∈ n.primeFactors \ s, x ^ n.factorization x, ?_⟩
      rw [mul_comm, hsplit]
    · rw [hdiv]
      refine Nat.Coprime.prod_left ?_
      intro p hp
      refine Nat.Coprime.prod_right ?_
      intro q hq
      obtain ⟨hqt, hqs⟩ := Finset.mem_sdiff.mp hq
      have hpne : p ≠ q := fun h => hqs (h ▸ hp)
      have hpq : Nat.Coprime p q :=
        (Nat.coprime_primes (hsp p hp) ((Nat.mem_primeFactors.mp hqt).1)).mpr hpne
      exact (hpq.pow_right (n.factorization q)).pow_left (n.factorization p)

/-- The sum of the unitary divisors is the product of `p ^ k + 1` over the prime factors. -/
theorem usigma_eq_prod_factorization {d : ℕ} (hd : d ≠ 0) :
    OeisA63880.usigma d = ∏ p ∈ d.primeFactors, (p ^ d.factorization p + 1) := by
  unfold OeisA63880.usigma
  rw [unitaryDivisors_eq_image hd]
  have hinj : Set.InjOn (fun s => ∏ p ∈ s, p ^ d.factorization p)
      ↑d.primeFactors.powerset := by
    intro s hs t ht hst
    have hst' : ∏ p ∈ s, p ^ d.factorization p = ∏ p ∈ t, p ^ d.factorization p := hst
    have hs' : s ⊆ d.primeFactors := Finset.mem_powerset.mp hs
    have ht' : t ⊆ d.primeFactors := Finset.mem_powerset.mp ht
    have key : ∀ p ∈ d.primeFactors, p ∈ s ↔ p ∈ t := by
      intro p hp
      have hpp : p.Prime := (Nat.mem_primeFactors.mp hp).1
      have he : 1 ≤ d.factorization p :=
        (hpp.dvd_iff_one_le_factorization hd).mp (Nat.mem_primeFactors.mp hp).2.1
      have step : ∀ u : Finset ℕ, u ⊆ d.primeFactors → p ∈ u →
          p ∣ ∏ q ∈ u, q ^ d.factorization q := by
        intro u _ hpu
        exact (dvd_pow_self p (by omega : d.factorization p ≠ 0)).trans
          (Finset.dvd_prod_of_mem (fun q => q ^ d.factorization q) hpu)
      constructor
      · intro hps
        have h1 : p ∣ ∏ q ∈ s, q ^ d.factorization q := step s hs' hps
        rw [hst'] at h1
        obtain ⟨q, hqt, hq⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp h1
        have hqp : p = q := by
          have hpq : p ∣ q := hpp.dvd_of_dvd_pow hq
          rcases (Nat.dvd_prime (Nat.mem_primeFactors.mp (ht' hqt)).1).mp hpq with h | h
          · exact absurd h hpp.ne_one
          · exact h
        exact hqp ▸ hqt
      · intro hpt
        have h1 : p ∣ ∏ q ∈ t, q ^ d.factorization q := step t ht' hpt
        rw [← hst'] at h1
        obtain ⟨q, hqs, hq⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp h1
        have hqp : p = q := by
          have hpq : p ∣ q := hpp.dvd_of_dvd_pow hq
          rcases (Nat.dvd_prime (Nat.mem_primeFactors.mp (hs' hqs)).1).mp hpq with h | h
          · exact absurd h hpp.ne_one
          · exact h
        exact hqp ▸ hqs
    ext p
    by_cases hp : p ∈ d.primeFactors
    · exact key p hp
    · have hns : p ∉ s := fun h => hp (hs' h)
      have hnt : p ∉ t := fun h => hp (ht' h)
      simp [hns, hnt]
  rw [Finset.sum_image hinj]
  have hprod := Finset.prod_add (fun p => p ^ d.factorization p) (fun _ => (1 : ℕ)) d.primeFactors
  simp only [Finset.prod_const_one, mul_one] at hprod
  exact hprod.symm


/- Plumbing: `padicValNat 2` of a finite product -/

/-- `padicValNat 2` of a finite product of nonzero naturals is the sum of the valuations. -/
private theorem padicValNat_two_prod_sigma {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ s, f i ≠ 0) :
    padicValNat 2 (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat 2 (f i) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      padicValNat.mul (h a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr (fun i hi => h i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))]

/- The `σ` side -/

/-- `σ 1 d` factorises over the prime powers of `d`. -/
theorem sigma_eq_prod_factorization {d : ℕ} (hd : d ≠ 0) :
    σ 1 d = ∏ p ∈ d.primeFactors, σ 1 (p ^ d.factorization p) := by
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hd]
  refine Finset.prod_congr rfl ?_
  intro p hp
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (Nat.mem_primeFactors.mp hp).1]
  simp

/-- The `2`-adic valuation of `σ 1 d` is the sum of the valuations of its prime-power
components. -/
theorem padicValNat_two_sigma {d : ℕ} (hd : d ≠ 0) :
    padicValNat 2 (σ 1 d) = ∑ p ∈ d.primeFactors, padicValNat 2 (σ 1 (p ^ d.factorization p)) := by
  rw [sigma_eq_prod_factorization hd]
  refine padicValNat_two_prod_sigma d.primeFactors _ ?_
  intro p hp
  exact ne_of_gt
    (ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ (Nat.mem_primeFactors.mp hp).1.ne_zero))

/- Parity of the geometric sum -/

/-- For odd `x` and `n ≥ 1`, the geometric sum `1 + x + ⋯ + x^{n-1}` is odd iff `n` is odd. -/
theorem odd_geom_sum {x n : ℕ} (hx : Odd x) (hn : 0 < n) :
    Odd (∑ i ∈ range n, x ^ i) ↔ Odd n := by
  rw [Finset.odd_sum_iff_odd_card_odd]
  have h : (range n).filter (fun i => Odd (x ^ i)) = range n :=
    Finset.filter_true_of_mem fun i _ => hx.pow
  rw [h, Finset.card_range]

/-- `v₂(1 + x + ⋯ + x^{n-1}) = 0` for odd `x` and odd `n`. -/
theorem padicValNat_two_geom_sum_odd {x n : ℕ} (hx : Odd x) (hn : Odd n) :
    padicValNat 2 (∑ i ∈ range n, x ^ i) = 0 := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => by subst h; exact (by decide : ¬ Odd 0) hn
  have hs : Odd (∑ i ∈ range n, x ^ i) := (odd_geom_sum hx hn0).mpr hn
  apply padicValNat.eq_zero_of_not_dvd
  rw [Nat.odd_iff] at hs
  intro hdvd
  rw [Nat.dvd_iff_mod_eq_zero] at hdvd
  omega



/-- The `2`-adic valuation of `usigma d` splits over the prime factors. -/
theorem padicValNat_two_usigma {d : ℕ} (hd : d ≠ 0) :
    padicValNat 2 (OeisA63880.usigma d) =
      ∑ p ∈ d.primeFactors, padicValNat 2 (p ^ d.factorization p + 1) := by
  rw [usigma_eq_prod_factorization hd]
  exact padicValNat_two_prod_sigma d.primeFactors _ (fun p hp => Nat.succ_ne_zero _)



/-- `(x - 1) * ∑ i ∈ range n, x ^ i = x ^ n - 1` in `ℕ` (semiring version of `mul_geom_sum`). -/
lemma geom_mul_sub_nat {x n : ℕ} (hx : 1 ≤ x) :
    (x - 1) * (∑ i ∈ range n, x ^ i) = x ^ n - 1 := by
  have h := geom_sum_mul_add (x - 1) n
  rw [Nat.sub_add_cancel hx] at h
  have hxn : 1 ≤ x ^ n := Nat.one_le_pow n x (by omega)
  have hcomm : (x - 1) * (∑ i ∈ range n, x ^ i) =
      (∑ i ∈ range n, x ^ i) * (x - 1) := Nat.mul_comm _ _
  omega

/-- A geometric sum of an odd number of odd terms is odd (and conversely). -/
lemma odd_geom_sum_aux {x n : ℕ} (hx : Odd x) :
    Odd (∑ i ∈ range n, x ^ i) ↔ Odd n := by
  rw [← ZMod.natCast_eq_one_iff_odd, ← ZMod.natCast_eq_one_iff_odd]
  push_cast
  rw [Finset.sum_congr rfl (fun i _ => by rw [hx.natCast_zmod_two, one_pow]),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- `σ 1 (p ^ e) = 1 + p + ⋯ + p ^ e`. -/
lemma sigma_prime_pow_geom {p e : ℕ} (hp : p.Prime) :
    σ 1 (p ^ e) = ∑ i ∈ range (e + 1), p ^ i := by
  simpa using ArithmeticFunction.sigma_one_apply_prime_pow hp

/-- `v₂` of an odd number is `0`. -/
lemma padicValNat_two_eq_zero_of_odd {m : ℕ} (hm : Odd m) : padicValNat 2 m = 0 := by
  apply padicValNat.eq_zero_of_not_dvd
  rintro ⟨k, hk⟩
  rcases hm with ⟨t, rfl⟩
  omega


/-- `x ^ (2 * m) = 8 * r + 1` for odd `x`. -/
lemma pow_even_mod_eight_of_odd {x m : ℕ} (hx : Odd x) : ∃ r, x ^ (2 * m) = 8 * r + 1 := by
  obtain ⟨q, hq⟩ := Nat.eight_dvd_sq_sub_one_of_odd hx
  have h1x : 1 ≤ x := by rcases hx with ⟨k, rfl⟩; omega
  have hx2 : x ^ 2 = 8 * q + 1 := by
    have h1 : 1 ≤ x ^ 2 := Nat.one_le_pow 2 x (by omega)
    omega
  rw [pow_mul, hx2]
  clear hx2 hq hx
  induction m with
  | zero => exact ⟨0, by norm_num⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨8 * r * q + r + q, by rw [pow_succ, hr]; ring⟩

/-- `v₂(x ^ n + 1) = 1` for odd `x` and even `n > 0`. -/
lemma padicValNat_two_pow_add_one_even {x n : ℕ} (hx : Odd x) (hn : Even n) (hn0 : 0 < n) :
    padicValNat 2 (x ^ n + 1) = 1 := by
  obtain ⟨m, rfl⟩ := hn
  have hm : 0 < m := by omega
  obtain ⟨r, hr⟩ := pow_even_mod_eight_of_odd (m := m) hx
  rw [show m + m = 2 * m from by ring, hr]
  have htwo : 8 * r + 1 + 1 = 2 * (4 * r + 1) := by ring
  rw [htwo]
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h4r : Odd (4 * r + 1) := by
    refine ⟨2 * r, by ring⟩
  rw [padicValNat.mul (by norm_num) (by omega), padicValNat_self,
    padicValNat_two_eq_zero_of_odd h4r]

/-- `v₂(x ^ n - 1) = v₂(x - 1)` for odd `x` and odd `n`. -/
lemma padicValNat_two_pow_sub_one_odd {x n : ℕ} (hx : Odd x) (hn : Odd n) :
    padicValNat 2 (x ^ n - 1) = padicValNat 2 (x - 1) := by
  have hx1 : 1 ≤ x := by rcases hx with ⟨k, rfl⟩; omega
  rcases eq_or_lt_of_le hx1 with h1 | h1
  · rw [← h1]
    simp
  · have hSodd : Odd (∑ i ∈ range n, x ^ i) := (odd_geom_sum_aux hx).mpr hn
    have hSpos : 0 < ∑ i ∈ range n, x ^ i := by
      have hmem : 0 ∈ range n := Finset.mem_range.mpr (Odd.pos hn)
      have hle := Finset.single_le_sum (f := fun i => x ^ i) (fun i _ => Nat.zero_le _) hmem
      exact lt_of_lt_of_le (pow_pos (by omega : 0 < x) 0) hle
    have hgeom := geom_mul_sub_nat (n := n) hx1
    have hmul := padicValNat.mul (p := 2) (by omega : x - 1 ≠ 0) hSpos.ne'
    rw [hgeom] at hmul
    rw [padicValNat_two_eq_zero_of_odd hSodd] at hmul
    omega

/-- The per-prime 2-adic balance `v₂(σ(p^e)) + 1 = v₂(p^e + 1) + v₂(e + 1)`. -/
theorem prime_power_balance {p e : ℕ} (hp : p.Prime) (hodd : Odd p) (he : 0 < e) :
    padicValNat 2 (σ 1 (p ^ e)) + 1 =
      padicValNat 2 (p ^ e + 1) + padicValNat 2 (e + 1) := by
  have hp1 : 1 < p := hp.one_lt
  have hpodd : ¬ 2 ∣ p := by rintro ⟨k, hk⟩; rcases hodd with ⟨t, ht⟩; omega
  have hσpos : 0 < σ 1 (p ^ e) := by
    rw [ArithmeticFunction.sigma_pos_iff]
    exact pow_pos (by omega) e
  have hmulσ : (p - 1) * (σ 1 (p ^ e)) = p ^ (e + 1) - 1 := by
    rw [sigma_prime_pow_geom hp]
    exact geom_mul_sub_nat (x := p) (n := e + 1) (by omega)
  rcases Nat.even_or_odd e with hev | hod
  · -- `e` even
    have hσodd : Odd (σ 1 (p ^ e)) := by
      rw [sigma_prime_pow_geom hp]
      exact (odd_geom_sum_aux hodd).mpr (Even.add_one hev)
    have he1 : padicValNat 2 (e + 1) = 0 := padicValNat_two_eq_zero_of_odd (Even.add_one hev)
    have hpe : padicValNat 2 (p ^ e + 1) = 1 :=
      padicValNat_two_pow_add_one_even hodd hev he
    have hσ : padicValNat 2 (σ 1 (p ^ e)) = 0 := padicValNat_two_eq_zero_of_odd hσodd
    omega
  · -- `e` odd
    have he1even : Even (e + 1) := Odd.add_one hod
    have hσbal : padicValNat 2 (σ 1 (p ^ e)) + 1 =
        padicValNat 2 (p + 1) + padicValNat 2 (e + 1) := by
      have hLTE := padicValNat.pow_two_sub_one (x := p) (n := e + 1) hp1 hpodd (by omega) he1even
      have hv : padicValNat 2 (p ^ (e + 1) - 1) =
          padicValNat 2 (p - 1) + padicValNat 2 (σ 1 (p ^ e)) := by
        rw [← hmulσ]
        exact padicValNat.mul (p := 2) (by omega) hσpos.ne'
      omega
    have hpe : padicValNat 2 (p ^ e + 1) = padicValNat 2 (p + 1) := by
      have h2eeven : Even (2 * e) := ⟨e, by ring⟩
      have hLTE2 := padicValNat.pow_two_sub_one (x := p) (n := 2 * e) hp1 hpodd
        (by omega) h2eeven
      have hfac : p ^ (2 * e) - 1 = (p ^ e - 1) * (p ^ e + 1) := by
        rw [show p ^ (2 * e) = (p ^ e) ^ 2 by rw [two_mul, pow_add]; ring]
        rw [show (1 : ℕ) = 1 ^ 2 from (one_pow 2).symm, Nat.sq_sub_sq]
        ring
      have hvfac : padicValNat 2 (p ^ (2 * e) - 1) =
          padicValNat 2 (p ^ e - 1) + padicValNat 2 (p ^ e + 1) := by
        rw [hfac]
        exact padicValNat.mul (p := 2) (by
          have : 1 < p ^ e := Nat.one_lt_pow (by omega) hp.one_lt
          omega) (by omega)
      have hsub : padicValNat 2 (p ^ e - 1) = padicValNat 2 (p - 1) :=
        padicValNat_two_pow_sub_one_odd hodd hod
      have h2e : padicValNat 2 (2 * e) = 1 := by
        haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        rw [padicValNat.mul (by norm_num) (by omega), padicValNat_self,
          padicValNat_two_eq_zero_of_odd hod]
      omega
    omega


end OMA.A63880H1

/-- The step `OeisA63880.mod_216_of_a.R1.H1.R2.H2.R1.H2.R2.H1`, from the merged reduction
`reductions/OeisA63880.mod_216_of_a.R1.H1.R2.H2.R1.H2.R2.lean`. -/
theorem OMA.solution :
    OMA.R_OeisA63880_mod_216_of_a_R1_H1_R2_H2_R1_H2_R2.H1 := by
  intro d hd
  have hd0 : d ≠ 0 := by
    rintro rfl
    rcases hd with ⟨k, hk⟩
    omega
  rw [OMA.A63880H1.padicValNat_two_sigma hd0, OMA.A63880H1.padicValNat_two_usigma hd0]
  have hstep : ∀ p ∈ d.primeFactors,
      padicValNat 2 (σ 1 (p ^ d.factorization p)) + 1 =
        padicValNat 2 (p ^ d.factorization p + 1) +
          padicValNat 2 (d.factorization p + 1) := by
    intro p hp
    have hfac : d.factorization p ≠ 0 := by
      intro h0
      rw [Nat.factorization_eq_zero_iff] at h0
      have h1 := (Nat.mem_primeFactors.mp hp).1
      have h2 := (Nat.mem_primeFactors.mp hp).2.1
      tauto
    exact OMA.A63880H1.prime_power_balance (Nat.prime_of_mem_primeFactors hp)
      (Odd.of_dvd_nat hd (Nat.dvd_of_mem_primeFactors hp)) (by omega)
  have hsum := Finset.sum_congr rfl hstep
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, smul_eq_mul, mul_one] at hsum
  linarith
