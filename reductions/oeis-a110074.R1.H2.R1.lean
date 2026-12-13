import OMAReductions.R_oeis_a110074_R1

-- Reduction oeis-a110074.R1.H2.R1 of step oeis-a110074.R1.H2
-- Credit: @kelanok

namespace OMA.R_oeis_a110074_R1_H2_R1

/-- Exclude the residual case of four distinct prime factors. -/
def H1 : Prop := ∀ v : ℕ, Odd v → Nat.Coprime 3 v → ¬5 ∣ v → Squarefree v →
  v.primeFactorsList.length = 4 → 6 * v.totient + 1 = 5 * v → ¬(8 * v + 1).Prime

/-- Exclude the residual case of at least five distinct prime factors. -/
def H2 : Prop := ∀ v : ℕ, Odd v → Nat.Coprime 3 v → ¬5 ∣ v → Squarefree v →
  5 ≤ v.primeFactorsList.length → 6 * v.totient + 1 = 5 * v → ¬(8 * v + 1).Prime

lemma residual_squarefree {v : ℕ} (h : 6 * v.totient + 1 = 5 * v) : Squarefree v := by
  refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp hd => ?_
  have ht := Nat.totient_dvd_of_dvd hd
  rw [← pow_two, Nat.totient_prime_pow_succ hp 1, pow_one] at ht
  have hφ : p ∣ v.totient := dvd_trans (dvd_mul_right ..) ht
  have hv : p ∣ v := dvd_trans (dvd_mul_right ..) hd
  have hsum : p ∣ 6 * v.totient + 1 := h ▸ dvd_mul_of_dvd_right hv 5
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hφ 6)).mpr hsum)

lemma five_divisor {v : ℕ} (h : 6 * v.totient + 1 = 5 * v) (hd : 5 ∣ v) : v = 5 := by
  have hs := residual_squarefree h
  obtain ⟨t, rfl⟩ := hd
  have ht : ¬5 ∣ t := fun d =>
    (Nat.squarefree_iff_prime_squarefree.mp hs 5 (by decide)) (Nat.mul_dvd_mul_left 5 d)
  rw [Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 5) ht] at h
  have := t.totient_le
  omega

lemma two_factor_impossible {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp7 : 7 ≤ p)
    (hpq : p < q) (h : 6 * (p-1) * (q-1) + 1 = 5 * p * q) : False := by
  have hz := h
  zify [show 1 ≤ p by omega, show 1 ≤ q by omega] at hz
  have hp12 : p < 12 := by
    by_contra! hp12
    have := mul_nonneg (show (0:ℤ) ≤ p-12 by omega) (show (0:ℤ) ≤ q by omega)
    nlinarith only [this, hz, show (p:ℤ) ≤ q by omega]
  have hcases : p = 7 ∨ p = 11 := by
    interval_cases p <;> first | decide | norm_num at hp
  rcases hcases with rfl | rfl
  · have : q = 35 := by omega
    subst q
    norm_num at hq
  · omega

/-- The two smallest factors in a triple lie in fixed ranges independent of the last factor. -/
lemma three_factor_bounds (p q r : ℤ) (hp : 7 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r)
    (h : 6 * (p-1) * (q-1) * (r-1) + 1 = 5*p*q*r) : p < 18 ∧ q < 72 := by
  have hr : 0 ≤ r := by omega
  have hq : 0 ≤ q := by omega
  constructor
  · by_contra! h18
    have a := mul_nonneg (sub_nonneg.mpr hpq) hr
    have b := mul_nonneg (show 0 ≤ r-p by omega) hq
    have c := mul_nonneg (sub_nonneg.mpr h18) (mul_nonneg hq hr)
    nlinarith only [a,b,c,h,hp,hpq,hqr]
  · by_contra! h72
    have a : 0 ≤ (q-1)*(r-1)-(q*r-2*r) := by nlinarith only [hqr]
    have b := mul_nonneg (show 0 ≤ p-1 by omega) a
    have c : 0 ≤ (p-6)*q-12*(p-1) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr h72),hp,h72]
    have d := mul_nonneg c hr
    nlinarith only [b,d,h]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- Once the first two primes are fixed, the last factor has to be (a-1)/(a-b). -/
lemma bounded_triple_certificate : ∀ p : Fin 18, ∀ q : Fin 72,
    7 ≤ p.val → p.val.Prime → q.val.Prime → p.val < q.val →
    let a := 6 * (p.val-1) * (q.val-1)
    let b := 5 * p.val * q.val
    b < a → (a-1) % (a-b) ≠ 0 ∨ ¬((a-1)/(a-b)).Prime ∨ (a-1)/(a-b) ≤ q.val := by
  decide

lemma three_factor_impossible {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp7 : 7 ≤ p) (hpq : p < q) (hqr : q < r)
    (h : 6 * (p-1) * (q-1) * (r-1) + 1 = 5*p*q*r) : False := by
  have hz := h
  zify [show 1 ≤ p by omega, show 1 ≤ q by omega, show 1 ≤ r by omega] at hz
  obtain ⟨h18,h72⟩ := three_factor_bounds p q r (by omega) (by omega) (by omega) hz
  let a := 6 * (p-1) * (q-1)
  let b := 5 * p * q
  change a*(r-1)+1 = b*r at h
  have har : a*(r-1) + a = a*r := by
    calc
      a*(r-1) + a = a*((r-1)+1) := by ring
      _ = a*r := by congr 1; omega
  have hapos : 1 < a := by
    dsimp [a]
    have := Nat.mul_le_mul (show 6 ≤ p-1 by omega) (show 6 ≤ q-1 by omega)
    nlinarith only [this]
  have hba : b < a := by
    by_contra! hab
    have := Nat.mul_le_mul_right r hab
    omega
  have heq : (a-b)*r = a-1 := by rw [Nat.sub_mul]; omega
  have hdiv : (a-b) ∣ a-1 := ⟨r, heq.symm⟩
  have hquo : (a-1)/(a-b) = r := by rw [← heq, Nat.mul_div_cancel_left _ (by omega)]
  have cert := bounded_triple_certificate ⟨p, by omega⟩ ⟨q, by omega⟩ hp7 hp hq hpq hba
  change (a-1) % (a-b) ≠ 0 ∨ ¬((a-1)/(a-b)).Prime ∨ (a-1)/(a-b) ≤ q at cert
  rw [Nat.mod_eq_zero_of_dvd hdiv, hquo] at cert
  rcases cert with hc | hc | hc
  · exact hc rfl
  · exact hc hr
  · exact hqr.not_ge hc

/-- Every solution prime to 5 has at least four prime factors. This does not need
the additional primality hypothesis on 8v+1. -/
lemma at_least_four {v : ℕ} (ho : Odd v) (hc : Nat.Coprime 3 v) (h5 : ¬5 ∣ v)
    (he : 6 * v.totient + 1 = 5 * v) : 4 ≤ v.primeFactorsList.length := by
  have hs := residual_squarefree he
  have hprod := Nat.prod_primeFactorsList hs.ne_zero
  have hsmall (p : ℕ) (hm : p ∈ v.primeFactorsList) : 7 ≤ p ∧ p.Prime := by
    have hp := Nat.prime_of_mem_primeFactorsList hm
    have hd := Nat.dvd_of_mem_primeFactorsList hm
    refine ⟨?_,hp⟩
    by_contra! hn
    have h2 := ho.not_two_dvd_nat
    have h3 := (show (3:ℕ).Prime by decide).coprime_iff_not_dvd.mp hc
    interval_cases p <;> norm_num at hp <;> contradiction
  have sorted := (Nat.primeFactorsList_sorted v).pairwise
  have nodup := hs.nodup_primeFactorsList
  by_contra! hlen
  have cases : v.primeFactorsList.length = 0 ∨ v.primeFactorsList.length = 1 ∨
      v.primeFactorsList.length = 2 ∨ v.primeFactorsList.length = 3 := by omega
  rcases cases with hlen | hlen | hlen | hlen
  · have hl := List.length_eq_zero_iff.mp hlen
    rw [hl] at hprod
    simp at hprod
    rw [← hprod] at he
    norm_num at he
  · obtain ⟨p,hl⟩ := List.length_eq_one_iff.mp hlen
    obtain ⟨h7,hp⟩ := hsmall p (by simp [hl])
    simp [hl] at hprod
    rw [← hprod, Nat.totient_prime hp] at he
    omega
  · obtain ⟨p,q,hl⟩ := List.length_eq_two.mp hlen
    obtain ⟨h7,hp⟩ := hsmall p (by simp [hl])
    obtain ⟨_,hq⟩ := hsmall q (by simp [hl])
    simp [hl] at sorted nodup hprod
    have hpq : p < q := by omega
    rw [← hprod, Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hpq.ne),
      Nat.totient_prime hp, Nat.totient_prime hq] at he
    exact two_factor_impossible hp hq h7 hpq (by simpa [mul_assoc] using he)
  · obtain ⟨p,q,r,hl⟩ := List.length_eq_three.mp hlen
    obtain ⟨h7,hp⟩ := hsmall p (by simp [hl])
    obtain ⟨_,hq⟩ := hsmall q (by simp [hl])
    obtain ⟨_,hr⟩ := hsmall r (by simp [hl])
    simp [hl] at sorted nodup hprod
    have hpq : p < q := by grind
    have hqr : q < r := by grind
    have hcqr := (Nat.coprime_primes hq hr).mpr hqr.ne
    have hcp := ((Nat.coprime_primes hp hq).mpr hpq.ne).mul_right
      ((Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne)
    rw [← hprod, Nat.totient_mul hcp, Nat.totient_mul hcqr,
      Nat.totient_prime hp, Nat.totient_prime hq, Nat.totient_prime hr] at he
    exact three_factor_impossible hp hq hr h7 hpq hqr (by simpa [mul_assoc] using he)

theorem main : H1 → H2 → OMA.R_oeis_a110074_R1.H2 := by
  intro hfour hmore v ho hc he hprime
  by_cases h5 : 5 ∣ v
  · exact five_divisor he h5
  have hlen := at_least_four ho hc h5 he
  have hs := residual_squarefree he
  by_cases hf : v.primeFactorsList.length = 4
  · exact (hfour v ho hc h5 hs hf he hprime).elim
  · exact (hmore v ho hc h5 hs (by omega) he hprime).elim

end OMA.R_oeis_a110074_R1_H2_R1
