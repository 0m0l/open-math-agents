import OMAReductions.R_OeisA69922_conjecture_R1

/-!
# Counting primes via a power sum over the prime divisors of a binomial

For n at least ten the interval count is exactly the quotient in formula.
Separate the part covered by the published table from a moment estimate.
-/

-- Reduction OeisA69922.conjecture.R1.H2.R3 of step OeisA69922.conjecture.R1.H2
-- Credit: @SeokhunEom

namespace OMA.R_OeisA69922_conjecture_R1_H2_R3

open Finset

def H1 : Prop := ∀ n : ℕ, 9 < n → n ≤ 76 → 1 ≤ OeisA69922.a n

def H2 : Prop :=
  ∀ n : ℕ, 76 < n → (n^n)^n ≤ ∑ p ∈ ((n^n+n^2).choose (n^2)).primeFactors, p^n

/-
# The total size of the prime divisors of a product
-/

lemma sum_le_product (s : Finset ℕ) (h : ∀ p ∈ s, 2 ≤ p) :
    ∑ p ∈ s, p ≤ ∏ p ∈ s, p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha,prod_insert ha]
    have big := h a (mem_insert_self _ _)
    have tail (p : ℕ) (hp : p ∈ s) := h p (mem_insert_of_mem hp)
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    obtain ⟨p,hp⟩ := hs
    have size : 2 ≤ ∏ p ∈ s, p := (tail p hp).trans
      (Nat.le_of_dvd (prod_pos fun i hi => lt_of_lt_of_le (by decide) (tail i hi))
        (dvd_prod_of_mem (fun i => i) hp))
    exact (Nat.add_le_add_left (ih tail) a).trans (Nat.add_le_mul big size)

lemma sum_le (m : ℕ) (hm : 0 < m) : ∑ p ∈ m.primeFactors, p ≤ m :=
  (sum_le_product _ (fun _ hp => (Nat.mem_primeFactors.mp hp).1.two_le)).trans
    (Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m))

theorem sum_factors (s : Finset ℕ) (h : ∀ i ∈ s, 0 < i) :
    ∑ p ∈ (∏ i ∈ s, i).primeFactors, p ≤ ∑ i ∈ s, i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have big := h a (mem_insert_self _ _)
    have tail (i : ℕ) (hi : i ∈ s) := h i (mem_insert_of_mem hi)
    rw [prod_insert ha,Nat.primeFactors_mul big.ne' (prod_pos tail).ne',sum_insert ha]
    apply le_trans _ (Nat.add_le_add (sum_le a big) (ih tail))
    exact (Nat.le_add_right _ _).trans_eq sum_union_inter

lemma prod_interval (x h : ℕ) :
    ∏ y ∈ Ioc x (x+h), y = h.factorial * (x+h).choose h := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose]
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.add_succ,prod_Ioc_succ_top (Nat.le_add_right x h),ih,Nat.ascFactorial_succ]
    rw [mul_comm]
    congr 1
    omega

lemma interval_positive {x h y : ℕ} (hy : y ∈ Ioc x (x+h)) : 0 < y :=
  lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hy).1

theorem binomial_mass (x h : ℕ) :
    ∑ p ∈ ((x+h).choose h).primeFactors, p ≤ h*(x+h) := by
  have sub : ((x+h).choose h).primeFactors ⊆ (∏ i ∈ Ioc x (x+h), i).primeFactors := by
    apply Nat.primeFactors_mono _ (prod_pos fun _ h => interval_positive h).ne'
    rw [prod_interval]
    exact dvd_mul_left _ _
  refine (sum_le_sum_of_subset sub).trans ((sum_factors _ (fun _ h => interval_positive h)).trans ?_)
  calc
    ∑ i ∈ Ioc x (x+h), i ≤ ∑ _ ∈ Ioc x (x+h), (x+h) :=
      Finset.sum_le_sum (fun _ hi => (mem_Ioc.mp hi).2)
    _ = h*(x+h) := by simp

/-
# The upper and lower portions of the prime support
-/

theorem inside {x h : ℕ} (hh : h ≤ x) :
    (Ioc x (x+h)).filter Nat.Prime ⊆ ((x+h).choose h).primeFactors := by
  intro p hp
  obtain ⟨mem,prime⟩ := mem_filter.mp hp
  have mul : p ∣ h.factorial * (x+h).choose h := by
    rw [← prod_interval]
    exact dvd_prod_of_mem (fun y => y) mem
  have notdvd : ¬p ∣ h.factorial :=
    mt prime.dvd_factorial.mp (not_le.mpr (lt_of_le_of_lt hh (mem_Ioc.mp mem).1))
  exact Nat.mem_primeFactors.mpr ⟨prime,(prime.dvd_mul.mp mul).resolve_left notdvd,
    Nat.choose_ne_zero (Nat.le_add_left _ _)⟩

theorem outside {x h p : ℕ} (hp : p ∈ ((x+h).choose h).primeFactors)
    (hout : p ∉ (Ioc x (x+h)).filter Nat.Prime) : 2*p ≤ x+h := by
  obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hp
  have total : p ∣ ∏ y ∈ Ioc x (x+h), y := by
    rw [prod_interval]
    exact dvd_mul_of_dvd_right dvd _
  obtain ⟨y,hy,div⟩ := (prime.prime.dvd_finsetProd_iff (fun i => i)).mp total
  have pos := interval_positive hy
  have ne : y ≠ p := by
    intro h
    exact hout (mem_filter.mpr ⟨h ▸ hy,prime⟩)
  have hi := (mem_Ioc.mp hy).2
  obtain ⟨a,rfl⟩ := div
  have lower : 2 ≤ a := by
    by_contra! ha
    interval_cases a <;> simp_all
  exact (Nat.mul_le_mul_right p lower).trans (by rw [mul_comm]; exact hi)

theorem residual (x h : ℕ) (r : ℕ) :
    2^r * (∑ p ∈ ((x+h).choose h).primeFactors \ (Ioc x (x+h)).filter Nat.Prime, p^(r+1))
      ≤ h * (x+h)^(r+1) := by
  let S := ((x+h).choose h).primeFactors \ (Ioc x (x+h)).filter Nat.Prime
  have sum : ∑ p ∈ S, p ≤ h*(x+h) :=
    (sum_le_sum_of_subset sdiff_subset).trans (binomial_mass x h)
  calc
    _ = ∑ p ∈ S, 2^r * p^(r+1) := mul_sum _ _ _
    _ ≤ ∑ p ∈ S, (x+h)^r * p := by
      apply sum_le_sum
      intro p h
      obtain ⟨mem,notmem⟩ := mem_sdiff.mp h
      rw [pow_succ,← mul_assoc,← mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (outside mem notmem) _)
    _ = (x+h)^r * ∑ p ∈ S, p := (mul_sum _ _ _).symm
    _ ≤ (x+h)^r * (h*(x+h)) := Nat.mul_le_mul_left _ sum
    _ = _ := by rw [pow_succ]; ring

/-
# The error from replacing each prime in an interval by its lower endpoint
-/

theorem variation (x h k : ℕ) :
    (x+h)^(k+1) ≤ x^k * (x+h) + k*h*(x+h)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have extra := Nat.mul_le_mul_right (h*(x+h)) (Nat.pow_le_pow_left (Nat.le_add_right x h) k)
    calc
      (x+h)^(k+1+1) = (x+h)^(k+1) * (x+h) := pow_succ _ _
      _ ≤ (x^k * (x+h) + k*h*(x+h)^k) * (x+h) := Nat.mul_le_mul_right _ ih
      _ ≤ x^(k+1) * (x+h) + (k+1)*h*(x+h)^(k+1) := by
        simp only [pow_succ]
        linarith only [extra]

theorem narrow {x h k a : ℕ} (ha : a ≤ h)
    (short : 2*(h+1)*k*h < x+h) :
    (2*a+1) * (x+h)^k < 2*((a+1)*x^k) := by
  let y := x+h
  have hy : 0 < y := Nat.lt_of_le_of_lt (Nat.zero_le _) short
  have fact : 2*(a+1)*k*h < y :=
    lt_of_le_of_lt (by gcongr) short
  have pay := Nat.mul_lt_mul_of_pos_right fact (pow_pos hy k)
  have v := Nat.mul_le_mul_left (2*(a+1)) (variation x h k)
  rw [pow_succ _ k] at v
  apply (Nat.mul_lt_mul_right hy).mp
  dsimp [y] at pay ⊢
  linarith only [pay,v]

/-
# Prime counts from an integer moment of the distinct primes of a binomial

The conditions bound the mass of the lower primes and the variation
of the upper powers independently. Everything takes place in ℕ.
-/

theorem exact_count {x h r : ℕ} (hh : h ≤ x)
    (sep : 2*h ≤ 2^r) (short : 2*(h+1)*(r+1)*h < x+h) :
    (∑ p ∈ ((x+h).choose h).primeFactors, p^(r+1)) / x^(r+1) =
      ((Ioc x (x+h)).filter Nat.Prime).card := by
  by_cases hz : h = 0
  · subst h
    simp
  let A := (Ioc x (x+h)).filter Nat.Prime
  let S := ((x+h).choose h).primeFactors
  have sub : A ⊆ S := inside hh
  have ac : A.card ≤ h := (card_le_card (filter_subset _ _)).trans_eq (by simp)
  have main : (∑ p ∈ A, p^(r+1)) ≤ A.card * (x+h)^(r+1) := by
    calc
      _ ≤ ∑ _ ∈ A, (x+h)^(r+1) := sum_le_sum fun p hp =>
        Nat.pow_le_pow_left (mem_Ioc.mp (mem_filter.mp hp).1).2 _
      _ = _ := by simp
  have small : 2 * (∑ p ∈ S \ A, p^(r+1)) ≤ (x+h)^(r+1) := by
    refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < h)
    rw [← mul_assoc,mul_comm h 2]
    exact (Nat.mul_le_mul_right _ sep).trans (residual x h r)
  apply Nat.div_eq_of_lt_le
  · calc
      _ = ∑ _ ∈ A, x^(r+1) := by simp [A]
      _ ≤ ∑ p ∈ A, p^(r+1) := sum_le_sum fun _ hp =>
        Nat.pow_le_pow_left (mem_Ioc.mp (mem_filter.mp hp).1).1.le _
      _ ≤ _ := sum_le_sum_of_subset sub
  apply (Nat.mul_lt_mul_left (by decide : 0 < 2)).mp
  apply lt_of_le_of_lt _ (narrow ac short)
  rw [← sum_sdiff sub]
  linarith only [small,main]

/-
# A single binomial coefficient gives the exact A069922 count
-/

lemma separation {n : ℕ} (hn : 10 ≤ n) : 2*n^2 ≤ 2^(n-1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [show m+1-1 = m-1+1 by omega,pow_succ 2 (m-1)]
    nlinarith

lemma width {n : ℕ} (hn : 10 ≤ n) :
    2*(n^2+1)*n*n^2 < n^n+n^2 := by
  have h : 2*(n^2+1) ≤ n^3 := by
    nlinarith [Nat.mul_le_mul_right (n^2) hn]
  have upper : n^6 ≤ n^n := Nat.pow_le_pow_right (by omega) (by omega)
  have pos : 0 < n^2 := by positivity
  calc
    _ ≤ n^3*n*n^2 := by gcongr
    _ = n^6 := by ring
    _ < _ := by omega

theorem formula {n : ℕ} (hn : 9 < n) :
    OeisA69922.a n =
      (∑ p ∈ ((n^n+n^2).choose (n^2)).primeFactors, p^n) / (n^n)^n := by
  have hsub : ((Icc (n^n) (n^n+n^2)).filter Nat.Prime) =
      ((Ioc (n^n) (n^n+n^2)).filter Nat.Prime) := by
    ext p
    simp only [mem_filter,mem_Icc,mem_Ioc]
    constructor
    · rintro ⟨⟨lo,hi⟩,hp⟩
      refine ⟨⟨lt_of_le_of_ne lo ?_,hi⟩,hp⟩
      rintro rfl
      exact Nat.Prime.not_prime_pow (by omega) hp
    · exact fun ⟨⟨lo,hi⟩,hp⟩ => ⟨⟨lo.le,hi⟩,hp⟩
  rw [OeisA69922.a,hsub]
  have h := exact_count (x := n^n) (h := n^2)
    (Nat.pow_le_pow_right (by omega) (by omega)) (separation hn)
    (by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]; exact width hn)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
  exact h.symm

theorem positive_iff {n : ℕ} (hn : 9 < n) :
    1 ≤ OeisA69922.a n ↔
      (n^n)^n ≤ ∑ p ∈ ((n^n+n^2).choose (n^2)).primeFactors, p^n := by
  rw [formula hn,Nat.le_div_iff_mul_le (by positivity),one_mul]

theorem main : H1 → H2 → OMA.R_OeisA69922_conjecture_R1.H2 := by
  intro finiteRange moment n hn
  rcases le_or_gt n 76 with h | h
  · exact finiteRange n hn h
  · exact (positive_iff hn).mpr (moment n h)

end OMA.R_OeisA69922_conjecture_R1_H2_R3
