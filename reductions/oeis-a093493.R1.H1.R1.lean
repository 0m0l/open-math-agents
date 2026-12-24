import OMAReductions.R_oeis_a093493_R1

/-!
Any equal-divisor pair at a divisor of n scales to n when the multiplier
is coprime to both endpoints. In addition, a primitive pair at the
product of the distinct odd primes dividing n automatically scales.
The product at most 1024 is handled by certified distinct prime pairs,
with separate explicit pairs for centers supported only on 2 and 3.
The residuals split the uncovered indices by their odd prime support.
-/

open Finset
open scoped BigOperators
open UniqueFactorizationMonoid

namespace DivisorSymmetry

open OMA.S_oeis_a093493


theorem positive_of_pair {n x y : ℕ} (hx : 0 < x) (hxy : x < y)
    (hs : x+y = 2*n) (hcount : x.divisors.card = y.divisors.card) : 0 < a n := by
  unfold a
  rw [Set.ncard_pos ((Set.finite_lt_nat n).subset (fun _ h => h.2.1))]
  refine ⟨n-x, by omega, by omega, ?_⟩
  rwa [show n-(n-x) = x by omega, show n+(n-x) = y by omega]

/-- Unlike the supported-center construction, the pair here need not be primitive. -/
theorem scale_coprime_multiplier {n m x y : ℕ} (hn : 0 < n) (hm : m ∣ n)
    (hx : 0 < x) (hxy : x < y) (hs : x+y = 2*m)
    (hcount : x.divisors.card = y.divisors.card) (hc : (n/m).Coprime (x*y)) : 0 < a n := by
  have hm0 : 0 < m := by omega
  have hp := Nat.div_mul_cancel hm
  have ht : 0 < n/m := Nat.div_pos (Nat.le_of_dvd hn hm) hm0
  obtain ⟨hl,hr⟩ := Nat.coprime_mul_iff_right.mp hc
  refine positive_of_pair (Nat.mul_pos ht hx) (Nat.mul_lt_mul_of_pos_left hxy ht) ?_ ?_
  · rw [← Nat.mul_add, hs, mul_left_comm, hp]
  · rw [hl.card_divisors_mul, hr.card_divisors_mul, hcount]

private theorem scale_pair {n m x y : ℕ} (hn : 0 < n) (hm : m ∣ n) (hx : 0 < x) (hxy : x < y)
    (hs : x+y = 2*m) (hc : x.divisors.card = y.divisors.card)
    (hcx : n.Coprime x) (hcy : n.Coprime y) : 0 < a n :=
  scale_coprime_multiplier hn hm hx hxy hs hc (Nat.coprime_mul_iff_right.mpr
    ⟨hcx.of_dvd_left (Nat.div_dvd_of_dvd hm), hcy.of_dvd_left (Nat.div_dvd_of_dvd hm)⟩)

theorem pair_coprime_center {m x y : ℕ}
    (hxy : x.Coprime y) (hs : x+y = 2*m) : (2*m).Coprime x ∧ (2*m).Coprime y := by
  constructor
  · by_contra h
    obtain ⟨p,hp,hm,hpx⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    rw [← hs] at hm
    exact (hp.coprime_iff_not_dvd.mp (hxy.of_dvd_left hpx)) ((Nat.dvd_add_iff_right hpx).mpr hm)
  · by_contra h
    obtain ⟨p,hp,hm,hpy⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    rw [← hs] at hm
    exact (hp.coprime_iff_not_dvd.mp (hxy.symm.of_dvd_left hpy)) ((Nat.dvd_add_iff_left hpy).mpr hm)

/-- A primitive pair at a divisor supported on all odd prime factors scales to n. -/
theorem scale_of_supported_center {n m x y : ℕ} (hn : 0 < n) (hm : m ∣ n)
    (hP : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ 2*m) (hx : 0 < x)
    (hxy : x < y) (hc : x.Coprime y) (hs : x+y = 2*m)
    (hcount : x.divisors.card = y.divisors.card) : 0 < a n := by
  obtain ⟨hl,hr⟩ := pair_coprime_center hc hs
  have transfer {k : ℕ} (h : (2*m).Coprime k) : n.Coprime k := by
    by_contra hh
    obtain ⟨p,hp,hpn,hpk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
    exact (hp.coprime_iff_not_dvd.mp (h.of_dvd_left (hP p hp hpn))) hpk
  exact scale_pair hn hm hx hxy hs hcount (transfer hl) (transfer hr)


private theorem small_support {n m : ℕ} (hn : 3 < n) (hm : m = 1 ∨ m = 3)
    (hd : m ∣ n) (hs : ∀ p : ℕ, p.Prime → p ∣ n → p ≠ 2 → p ∣ m) : 0 < a n := by
  by_cases he : 2 ∣ n
  · rcases hm with rfl | rfl
    · have h4 : 4 ∣ n := by
        obtain ⟨k,hk⟩ := he
        have hk1 : k ≠ 1 := by omega
        have hp := Nat.minFac_prime hk1
        have hpd : k.minFac ∣ n := (Nat.minFac_dvd k).trans (hk ▸ dvd_mul_left k 2)
        have hp2 : k.minFac = 2 := by
          by_contra h
          exact hp.ne_one (Nat.dvd_one.mp (hs _ hp hpd h))
        have hk2 : 2 ∣ k := hp2 ▸ Nat.minFac_dvd k
        rw [hk, show (4:ℕ) = 2*2 by decide]
        exact mul_dvd_mul_left 2 hk2
      refine scale_of_supported_center (by omega) h4 ?_ (x := 3) (y := 5)
        (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      intro p hp hpn
      by_cases h : p = 2
      · simp [h]
      · exact (hp.ne_one (Nat.dvd_one.mp (hs p hp hpn h))).elim
    · have h6 : 6 ∣ n := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd he hd
      refine scale_of_supported_center (by omega) h6 ?_ (x := 5) (y := 7)
        (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      intro p hp hpn
      by_cases h : p = 2
      · simp [h]
      · exact (hs p hp hpn h).trans (by decide)
  · rcases hm with rfl | rfl
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpd : p ∣ n := Nat.minFac_dvd _
      have hp2 : p ≠ 2 := fun h => he (h ▸ hpd)
      exact (hp.ne_one (Nat.dvd_one.mp (hs p hp hpd hp2))).elim
    · have h9 : 9 ∣ n := by
        obtain ⟨k,hk⟩ := hd
        have hp := Nat.minFac_prime (n := k) (by omega)
        have hpd : k.minFac ∣ n := (Nat.minFac_dvd k).trans (hk ▸ dvd_mul_left k 3)
        have hp2 : k.minFac ≠ 2 := fun h => he (h ▸ hpd)
        have hp3 : k.minFac = 3 :=
          (((by decide : Nat.Prime 3).dvd_iff_eq hp.ne_one).mp (hs _ hp hpd hp2)).symm
        have hk3 : 3 ∣ k := hp3 ▸ Nat.minFac_dvd k
        rw [hk, show (9:ℕ) = 3*3 by decide]
        exact mul_dvd_mul_left 3 hk3
      refine scale_of_supported_center (by omega) h9 ?_ (x := 5) (y := 13)
        (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      intro p hp hpn
      have hp2 : p ≠ 2 := fun h => he (h ▸ hpn)
      exact (hs p hp hpn hp2).trans (by decide)

/-- It suffices to find primitive equal-divisor pairs at odd squarefree centers. -/
theorem positive_from_odd_squarefree {n : ℕ} (hn : 3 < n)
    (h : ∀ m : ℕ, m = ∏ p ∈ n.primeFactors.erase 2, p → m ∣ n → 3 < m → Squarefree m → ¬ 2 ∣ m →
      (∀ p : ℕ, p.Prime → p ∣ n → p ≠ 2 → p ∣ m) →
      ∃ x y : ℕ, 0 < x ∧ x < y ∧ x+y = 2*m ∧ x.Coprime y ∧
        x.divisors.card = y.divisors.card) : 0 < a n := by
  let S := n.primeFactors.erase 2
  let m := ∏ p ∈ S, p
  have hd : m ∣ n :=
    (Finset.prod_dvd_prod_of_subset _ _ _ (erase_subset 2 n.primeFactors)).trans (Nat.prod_primeFactors_dvd n)
  have hf : Squarefree m := by
    have hrad : m ∣ radical n := by
      rw [Nat.radical_eq_prod_primeFactors]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (erase_subset 2 n.primeFactors)
    exact squarefree_radical.squarefree_of_dvd hrad
  have hmf : m.primeFactors = S :=
    Nat.primeFactors_prod (fun p hp => (Nat.mem_primeFactors.mp (mem_of_mem_erase hp)).1)
  have ho : ¬ 2 ∣ m := by
    intro h2
    have H := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hf.ne_zero⟩
    rw [hmf] at H
    exact (mem_erase.mp H).1 rfl
  have hs : ∀ p : ℕ, p.Prime → p ∣ n → p ≠ 2 → p ∣ m := by
    intro p hp hpn hp2
    apply Nat.dvd_of_mem_primeFactors
    rw [hmf]
    exact mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp,hpn,by omega⟩⟩
  by_cases h3 : 3 < m
  · obtain ⟨x,y,hx,hxy,hadd,hcop,hcount⟩ := h m rfl hd h3 hf ho hs
    refine scale_of_supported_center (by omega) hd ?_ hx hxy hcop hadd hcount
    intro p hp hpn
    by_cases h2 : p=2
    · simp [h2]
    · exact (hs p hp hpn h2).trans (dvd_mul_left m 2)
  · have hm : m = 1 ∨ m = 3 := by
      have hzero := hf.ne_zero
      by_contra! h13
      have h2 : m = 2 := by omega
      exact ho (h2 ▸ dvd_rfl)
    exact small_support hn hm hd hs

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem finite_prime_pairs {m : ℕ} (hm : 3 < m) (hm' : m ≤ 1024) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p+q = 2*m := by
  let candidates : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,61,67,73]
  let test (n : ℕ) := candidates.any (fun p => decide (p < n) && (2*n-p).minFac == 2*n-p)
  have primes : candidates.all (fun p => decide p.Prime) = true := by
    simp only [candidates]
    decide +kernel
  have all : (List.range' 4 1021).all test = true := by
    simp only [test,candidates]
    decide +kernel
  have htest := List.all_eq_true.mp all m (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  obtain ⟨p,hp,ht⟩ := List.any_eq_true.mp htest
  change (decide (p < m) && ((2*m-p).minFac == 2*m-p)) = true at ht
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
  obtain ⟨hpm,hfac⟩ := ht
  have hprime := of_decide_eq_true (List.all_eq_true.mp primes p hp)
  have hprime' := Nat.prime_def_minFac.mpr ⟨by omega, hfac⟩
  exact ⟨p,2*m-p,hprime,hprime',by omega,by omega⟩

end DivisorSymmetry

namespace OMA.R_oeis_a093493_R1_H1_R1

open DivisorSymmetry OMA.S_oeis_a093493
open Finset
open scoped BigOperators

/-- The remaining transitions whose odd prime support is a single prime. -/
def H1 : Prop := ∀ n : ℕ, 3 < n → (∏ p ∈ n.primeFactors.erase 2, p).Prime →
  1024 < (∏ p ∈ n.primeFactors.erase 2, p) →
  (∀ m x y : ℕ, 4 ≤ m → m ≤ 128 → m ∣ n → 0 < x → x < y → x+y = 2*m →
    x.divisors.card = y.divisors.card → ¬ (n/m).Coprime (x*y)) →
  0 < a (n+1) →
  ∃ x y : ℕ, 0 < x ∧ x < y ∧ x+y = 2*n ∧ x.divisors.card = y.divisors.card

/-- The remaining transitions whose odd prime support has at least two primes. -/
def H2 : Prop := ∀ n : ℕ, 3 < n → ¬ (∏ p ∈ n.primeFactors.erase 2, p).Prime →
  1024 < (∏ p ∈ n.primeFactors.erase 2, p) →
  (∀ m x y : ℕ, 4 ≤ m → m ≤ 128 → m ∣ n → 0 < x → x < y → x+y = 2*m →
    x.divisors.card = y.divisors.card → ¬ (n/m).Coprime (x*y)) →
  0 < a (n+1) →
  ∃ x y : ℕ, 0 < x ∧ x < y ∧ x+y = 2*n ∧ x.divisors.card = y.divisors.card

theorem main : H1 → H2 → OMA.R_oeis_a093493_R1.H1 := by
  intro hPrime hComposite n hn hnext
  by_cases hs : 1024 < (∏ p ∈ n.primeFactors.erase 2, p)
  · by_cases ht : ∀ m x y : ℕ, 4 ≤ m → m ≤ 128 → m ∣ n → 0 < x → x < y →
        x+y = 2*m → x.divisors.card = y.divisors.card → ¬ (n/m).Coprime (x*y)
    · have hpair := if hp : (∏ p ∈ n.primeFactors.erase 2, p).Prime then
        hPrime n hn hp hs ht hnext else hComposite n hn hp hs ht hnext
      obtain ⟨x,y,hx,hxy,hsum,hcount⟩ := hpair
      exact positive_of_pair hx hxy hsum hcount
    · push Not at ht
      obtain ⟨m,x,y,_,_,hm,hx,hxy,hsum,hcount,hcop⟩ := ht
      exact scale_coprime_multiplier (by omega) hm hx hxy hsum hcount hcop
  · apply positive_from_odd_squarefree hn
    intro m hm _ hm3 _ _ _
    have hb : m ≤ 1024 := by rw [hm]; omega
    obtain ⟨p,q,hp,hq,hlt,hadd⟩ := finite_prime_pairs hm3 hb
    have hc := (Nat.coprime_primes hp hq).mpr hlt.ne
    have hcount : p.divisors.card = q.divisors.card := by
      simp [hp.divisors,hq.divisors,hp.ne_one.symm,hq.ne_one.symm]
    exact ⟨p,q,hp.pos,hlt,hadd,hc,hcount⟩

end OMA.R_oeis_a093493_R1_H1_R1
