import OMAReductions.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1

-- Reduction UntouchableNumber.unique_odd_untouchable_conjecture.R1.H2.R2 of step UntouchableNumber.unique_odd_untouchable_conjecture.R1.H2
-- Credit: @AlAntonov

/-!
# Odd aliquot values via bounded preimages and distinct-prime sums

Any preimage of an odd value m >= 9 whose square exceeds (m-1)^3 is a product
of distinct primes. This leaves the distinct-prime Goldbach conditions only at
values outside a bounded search for preimages. The finite prefix m < 129 is
verified by Lean's decision procedure.
-/

namespace OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R2

private abbrev aliquot (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d

private theorem factor_pair_bound {n a b : ℕ} (h : n = a*b)
    (ha : 1 < a) (hb : 1 < b) (hab : a ≠ b) : 1 + a + b ≤ aliquot n := by
  have ha' : a < n := by rw [h]; nlinarith
  have hb' : b < n := by rw [h]; nlinarith
  have sub : ({1, a, b} : Finset ℕ) ⊆ n.properDivisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.one_mem_properDivisors_iff_one_lt.mpr (ha.trans ha')
    · exact Nat.mem_properDivisors.mpr ⟨⟨b,h⟩,ha'⟩
    · exact Nat.mem_properDivisors.mpr ⟨⟨a,by rw [h,Nat.mul_comm]⟩,hb'⟩
  have hsum : ∑ d ∈ ({1,a,b} : Finset ℕ), d = 1+a+b := by
    simp [ha.ne, hb.ne, hab, add_assoc]
  rw [← hsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun d _ _ => Nat.zero_le d)

private theorem aliquot_factor_pair {n m : ℕ} (hm : 9 ≤ m) (odd : Odd m)
    (hs : aliquot n = m) :
    (∃ q, n = 2*q ∧ q+3 ≤ m) ∨
      ∃ p q, p = n.minFac ∧ p.Prime ∧ Odd p ∧ Odd q ∧ p < q ∧
        n = p*q ∧ 1+p+q ≤ m := by
  have hn : 4 < n := by
    by_contra! hsmall
    have h : aliquot n ≤ 3 := by interval_cases n <;> decide
    omega
  have nonprime : ¬ n.Prime := by
    intro hp
    have h := Nat.sum_properDivisors_eq_one_iff_prime.mpr hp
    change aliquot n = 1 at h
    omega
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨b,hb⟩ := he
    have prod : n=2*b := by omega
    have h := factor_pair_bound prod (by decide) (by omega) (by omega)
    rw [hs] at h
    exact Or.inl ⟨b,prod,by omega⟩
  · let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    obtain ⟨q,hq⟩ := Nat.minFac_dvd n
    change n=p*q at hq
    have hp1 := hp.one_lt
    have hq1 : 1 < q := by
      by_contra! h
      interval_cases q
      · simp at hq
        omega
      · exact nonprime (by simpa only [hq, Nat.mul_one] using hp)
    have hmul : Odd (p*q) := hq ▸ ho
    obtain ⟨pop,qop⟩ := Nat.odd_mul.mp hmul
    have hpq : p ≤ q := Nat.minFac_le_of_dvd hq1 ⟨p,by rw [hq,Nat.mul_comm]⟩
    have hpneq : p ≠ q := by
      intro heq
      have nsq : n=p^2 := by rw [hq, ← heq,pow_two]
      have hsum : aliquot (p^2) = 1+p := by
        unfold aliquot
        rw [Nat.properDivisors_prime_pow hp 2, Finset.sum_map]
        simp [Finset.sum_range_succ, Nat.add_comm]
      rw [nsq,hsum] at hs
      obtain ⟨a,ha⟩ := pop
      obtain ⟨b,hb⟩ := odd
      omega
    have h := factor_pair_bound hq hp1 hq1 hpneq
    rw [hs] at h
    exact Or.inr ⟨p,q,rfl,hp,pop,qop,lt_of_le_of_ne hpq hpneq,hq,h⟩

private theorem prime_divisor_sum {p : ℕ} (hp : p.Prime) :
    ∑ d ∈ p.divisors, d = 1+p := by
  rw [hp.divisors, Finset.sum_insert, Finset.sum_singleton]
  simpa using hp.ne_one.symm

private theorem aliquot_prime_product {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) : aliquot (p*q) = 1+p+q := by
  have cop : p.Coprime q := hp.coprime_iff_not_dvd.mpr fun h =>
    hne (((Nat.dvd_prime hq).mp h).resolve_left hp.ne_one)
  have σ := cop.sum_divisors_mul
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self, prime_divisor_sum hp,
    prime_divisor_sum hq] at σ
  change aliquot (p*q) + p*q = (1+p)*(1+q) at σ
  nlinarith

/-- Aliquot preimages outside the cubic bound are products of distinct primes. -/
private theorem odd_aliquot_preimage_small_or_goldbach {n m : ℕ} (hm : 9 ≤ m) (odd : Odd m)
    (hs : aliquot n = m) :
    n^2 ≤ (m-1)^3 ∨
      ∃ p q, p.Prime ∧ q.Prime ∧ p < q ∧ n = p*q ∧ m = 1+p+q := by
  rcases aliquot_factor_pair hm odd hs with ⟨q,hq,h⟩ | ⟨p,q,hpmin,hp,_,_,hlt,hq,h⟩
  · left
    calc
      n^2 ≤ (2*(m-1))^2 := Nat.pow_le_pow_left (by omega) 2
      _ = (m-1)^2 * 4 := by ring
      _ ≤ (m-1)^2 * (m-1) := Nat.mul_le_mul_left _ (by omega)
      _ = (m-1)^3 := by ring
  · by_cases hqp : q.Prime
    · exact Or.inr ⟨p,q,hp,hqp,hlt,hq,hs.symm.trans (hq ▸ aliquot_prime_product hp hqp hlt.ne)⟩
    · left
      have hq2 : 2 ≤ q := hp.two_le.trans hlt.le
      let r := q.minFac
      have hr : r.Prime := Nat.minFac_prime (by omega)
      obtain ⟨t,ht⟩ := Nat.minFac_dvd q
      change q=r*t at ht
      have ht2 : 2 ≤ t := by
        by_contra! hsmall
        interval_cases t
        · simp at ht
          omega
        · exact hqp (by simpa only [ht,Nat.mul_one] using hr)
      have hdvd (a : ℕ) (ha : a ∣ q) : a ∣ n :=
        ha.trans ⟨p, by rw [hq,Nat.mul_comm]⟩
      have hpr : p ≤ r := hpmin.symm ▸ Nat.minFac_le_of_dvd hr.two_le (hdvd r ⟨t,ht⟩)
      have hpt : p ≤ t := hpmin.symm ▸
        Nat.minFac_le_of_dvd ht2 (hdvd t ⟨r,by rw [ht,Nat.mul_comm]⟩)
      have hprod : p^2 ≤ q := by
        rw [pow_two,ht]
        exact Nat.mul_le_mul hpr hpt
      calc
        n^2 = p^2 * q^2 := by rw [hq,mul_pow]
        _ ≤ q*q^2 := Nat.mul_le_mul_right _ hprod
        _ = q^3 := by ring
        _ ≤ (m-1)^3 := Nat.pow_le_pow_left (by omega) 3

/-- An exact alternative to Goldbach for the odd aliquot inverse problem. -/
private theorem odd_touchable_iff_small_or_goldbach {m : ℕ} (hm : 9 ≤ m) (ho : Odd m) :
    ¬ m.IsUntouchable ↔ (∃ n, n^2 ≤ (m-1)^3 ∧ aliquot n = m) ∨
      ∃ p q, p.Prime ∧ q.Prime ∧ p < q ∧ m = 1+p+q := by
  classical
  change ¬ (¬ ∃ n, aliquot n = m) ↔ _
  rw [not_not]
  constructor
  · rintro ⟨n,hs⟩
    rcases odd_aliquot_preimage_small_or_goldbach hm ho hs with h | ⟨p,q,hp,hq,hlt,_,he⟩
    · exact Or.inl ⟨n,h,hs⟩
    · exact Or.inr ⟨p,q,hp,hq,hlt,he⟩
  · rintro (⟨n,_,hs⟩ | ⟨p,q,hp,hq,hlt,he⟩)
    · exact ⟨n,hs⟩
    · exact ⟨p*q,(aliquot_prime_product hp hq hlt.ne).trans he.symm⟩


/-- Distinct-prime Goldbach on the remaining inputs with m ≡ 1 (mod 4). -/
def H1 : Prop :=
  ∀ m : ℕ, 129 ≤ m → m % 4 = 1 → (¬ ∃ n, n^2 ≤ (m-1)^3 ∧ ∑ d ∈ n.properDivisors, d = m) →
    ∃ p q, p.Prime ∧ q.Prime ∧ p < q ∧ m = 1+p+q

/-- Distinct-prime Goldbach on the remaining inputs with m ≡ 3 (mod 4). -/
def H2 : Prop :=
  ∀ m : ℕ, 129 ≤ m → m % 4 = 3 → (¬ ∃ n, n^2 ≤ (m-1)^3 ∧ ∑ d ∈ n.properDivisors, d = m) →
    ∃ p q, p.Prime ∧ q.Prime ∧ p < q ∧ m = 1+p+q

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem finite_goldbach_check :
    ∀ i : Fin 60, ∃ p : Fin 32, p.val.Prime ∧
      (2*i.val+8-p.val).Prime ∧ p.val < 2*i.val+8-p.val := by decide

private theorem touchable_small_odd {m : ℕ} (hm : m < 129) (ho : Odd m) (hne : m ≠ 5) :
    ¬ m.IsUntouchable := by
  by_cases h : 9 ≤ m
  · obtain ⟨k,hk⟩ := ho
    let i : Fin 60 := ⟨k-4,by omega⟩
    obtain ⟨p,hp,hq,hlt⟩ := finite_goldbach_check i
    refine fun hu => hu ⟨p.val*(2*i.val+8-p.val),?_⟩
    have hs := aliquot_prime_product hp hq hlt.ne
    change aliquot (p.val*(2*i.val+8-p.val)) = m
    rw [hs]
    have hi : i.val=k-4 := rfl
    omega
  · obtain ⟨k,rfl⟩ := ho
    have hk : k ≤ 3 := by omega
    interval_cases k
    · exact UntouchableNumber.not_isUntouchable_small_values.2.1
    · exact UntouchableNumber.not_isUntouchable_small_values.2.2.1
    · exact (hne rfl).elim
    · exact UntouchableNumber.not_isUntouchable_small_values.2.2.2.2

theorem main : H1 → H2 → OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1.H2 := by
  intro h1 h2 m ho hu
  by_contra hne
  by_cases hm : m < 129
  · exact touchable_small_odd hm ho hne hu
  · have hsmall : (¬ ∃ n, n^2 ≤ (m-1)^3 ∧ ∑ d ∈ n.properDivisors, d = m) := fun ⟨n,_,hs⟩ => hu ⟨n,hs⟩
    have hmod : m % 4 = 1 ∨ m % 4 = 3 := by obtain ⟨k,hk⟩ := ho; omega
    have hpair := hmod.elim (fun h => h1 m (by omega) h hsmall)
      (fun h => h2 m (by omega) h hsmall)
    exact (odd_touchable_iff_small_or_goldbach (by omega) ho).mpr (Or.inr hpair) hu

/-- The two remaining hypotheses together are equivalent to the original step. -/
theorem converse (h : OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1.H2) :
    H1 ∧ H2 := by
  have core (m : ℕ) (hm : 129 ≤ m) (ho : Odd m) (hs : (¬ ∃ n, n^2 ≤ (m-1)^3 ∧ ∑ d ∈ n.properDivisors, d = m)) :
      ∃ p q, p.Prime ∧ q.Prime ∧ p < q ∧ m = 1+p+q := by
    have ht : ¬ m.IsUntouchable := fun hu => (show m ≠ 5 by omega) (h m ho hu)
    exact ((odd_touchable_iff_small_or_goldbach (by omega) ho).mp ht).resolve_left hs
  exact ⟨fun m hm hmod hs => core m hm (by exact ⟨m/2, by omega⟩) hs,
    fun m hm hmod hs => core m hm (by exact ⟨m/2, by omega⟩) hs⟩

end OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R2
