import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H1_R3

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R1.H1.R3.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R1.H1.R3.H2
-- Credit: @jfsagasti

/-!
# Counting odd prime factors at a split of q + 1 in Erdős 1052

Write Ω for the number of prime factors with multiplicity. For a solution
of the product equation put M = #{s ∈ S | s + 1 is a power of two}.
If two odd primes have product dividing q + 1 for some q ∈ S, then

  Ω(2^a + 1) + 1 ≤ Ω(c) + M.

Indeed, count odd prime factors on each side. Every non-Mersenne member
contributes at least one on the left, and q contributes at least two.
The right side has only Ω(c) + #S available. This argument is independent
of both multiplicative-order assumptions in the target.

The two remaining questions concern how many Mersenne primes can occur
for fixed c and how the shifts of primes dividing 2^a + 1 behave when
its number of prime factors is bounded.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H1_R3_H2_R1

open Finset
open scoped Classical

private theorem odd_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ((x*y).primeFactorsList.filter (· != 2)).length =
      (x.primeFactorsList.filter (· != 2)).length +
      (y.primeFactorsList.filter (· != 2)).length := by
  simpa only [List.filter_append, List.length_append] using
    ((Nat.perm_primeFactorsList_mul hx hy).filter (· != 2)).length_eq

private theorem odd_prod (T : Finset ℕ) (f : ℕ → ℕ) (h : ∀ s ∈ T, f s ≠ 0) :
    (((∏ s ∈ T, f s).primeFactorsList).filter (· != 2)).length =
      ∑ s ∈ T, ((f s).primeFactorsList.filter (· != 2)).length := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert s T hs ih =>
    have ht : ∀ x ∈ T, f x ≠ 0 := fun x hx => h x (mem_insert_of_mem hx)
    rw [prod_insert hs, sum_insert hs, odd_mul (h s (mem_insert_self ..))
      (prod_ne_zero_iff.mpr ht), ih ht]

private theorem odd_count {x : ℕ} (hx : ¬2 ∣ x) :
    (x.primeFactorsList.filter (· != 2)).length = x.primeFactorsList.length := by
  rw [List.filter_eq_self.mpr]
  intro y hy
  have ne : y ≠ 2 := by rintro rfl; exact hx (Nat.dvd_of_mem_primeFactorsList hy)
  simp [ne]

private theorem odd_mono {x y : ℕ} (h : x ∣ y) (hy : y ≠ 0) :
    (x.primeFactorsList.filter (· != 2)).length ≤
      (y.primeFactorsList.filter (· != 2)).length := by
  obtain ⟨z,rfl⟩ := h
  obtain ⟨hx,hz⟩ := mul_ne_zero_iff.mp hy
  rw [odd_mul hx hz]
  exact Nat.le_add_right ..

private theorem non_mersenne (s : ℕ) (hs : ¬∃ k : ℕ, 1+s = 2^k) :
    1 ≤ ((1+s).primeFactorsList.filter (· != 2)).length := by
  apply List.length_pos_iff.mpr
  intro h
  have onlyTwo : ∀ x ∈ (1+s).primeFactorsList, x = 2 := by
    intro x hx
    simpa using List.filter_eq_nil_iff.mp h x hx
  have e := congrArg List.prod (List.eq_replicate_of_mem onlyTwo)
  rw [Nat.prod_primeFactorsList (by omega), List.prod_replicate] at e
  exact hs ⟨_,e⟩

private theorem shift_cost {S : Finset ℕ} {p r q : ℕ}
    (pp : p.Prime) (rp : r.Prime) (pn : p ≠ 2) (rn : r ≠ 2)
    (hq : q ∈ S) (hpr : p*r ∣ 1+q) :
    S.card + 1 ≤ (((∏ s ∈ S, (1+s)).primeFactorsList).filter (· != 2)).length +
      (S.filter fun s => ∃ k : ℕ, 1+s = 2^k).card := by
  let w (s : ℕ) := ((1+s).primeFactorsList.filter (· != 2)).length
  let m (s : ℕ) := if ∃ k : ℕ, 1+s = 2^k then 1 else 0
  have two : 2 ≤ w q := by
    have low := odd_mono hpr (by omega)
    rw [odd_mul pp.ne_zero rp.ne_zero, Nat.primeFactorsList_prime pp,
      Nat.primeFactorsList_prime rp] at low
    simpa [w,pn,rn] using low
  have rest : (S.erase q).card ≤ ∑ s ∈ S.erase q, (w s + m s) := by
    calc
      _ = ∑ _s ∈ S.erase q, (1 : ℕ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro s _
        unfold m
        split
        · omega
        · rename_i hs
          exact (non_mersenne s hs).trans (Nat.le_add_right _ _)
  rw [odd_prod S (fun s => 1+s) (by intros; omega), Finset.card_filter, ← sum_add_distrib]
  change S.card + 1 ≤ ∑ s ∈ S, (w s + m s)
  rw [← add_sum_erase _ _ hq]
  have c := card_erase_add_one hq
  omega

/-- Odd prime factors in the product equation give an unconditional bound.
The exponent of 2 in c is zero. No squarefulness of c is needed here. -/
theorem split_estimate {a c u p q r : ℕ} {S : Finset ℕ}
    (hc : Odd c) (ha : 0 < a) (hu : 2^a+1 ∣ u)
    (hs : ∀ s ∈ S, s.Prime ∧ ¬s ∣ 2^a*c)
    (eq : u * (∏ s ∈ S, (1+s)) = 2 * (2^a*c) * ∏ s ∈ S, s)
    (hq : q ∈ S) (hp : p ∈ S) (hr : r ∈ S) (hpr : p*r ∣ 1+q) :
    (2^a+1).primeFactorsList.length + 1 ≤ c.primeFactorsList.length +
      (S.filter fun s => ∃ k : ℕ, 1+s = 2^k).card := by
  have two : 2 ∣ 2^a := dvd_pow_self 2 ha.ne'
  have nz : 2^a*c ≠ 0 := mul_ne_zero (pow_ne_zero _ (by decide)) hc.pos.ne'
  have ne (s : ℕ) (h : s ∈ S) : s ≠ 2 := by
    rintro rfl
    exact (hs 2 h).2 (dvd_mul_of_dvd_left two _)
  have pay := shift_cost (hs p hp).1 (hs r hr).1 (ne p hp) (ne r hr) hq hpr
  have prod : (∏ s ∈ S, s) ≠ 0 :=
    prod_ne_zero_iff.mpr fun s h => (hs s h).1.ne_zero
  have un : u ≠ 0 := by
    intro h
    rw [h,zero_mul] at eq
    exact mul_ne_zero (mul_ne_zero (by decide) nz) prod eq.symm
  have cost := odd_mono hu un
  rw [odd_count (by omega : ¬2 ∣ 2^a+1)] at cost
  have right : (((∏ s ∈ S, s).primeFactorsList).filter (· != 2)).length = S.card := by
    rw [odd_prod S (fun s => s) (fun s h => (hs s h).1.ne_zero)]
    calc
      _ = ∑ _s ∈ S, (1 : ℕ) := by
        apply sum_congr rfl
        intro s h
        simp [Nat.primeFactorsList_prime (hs s h).1,ne s h]
      _ = S.card := by simp
  have twos : ((2^a).primeFactorsList.filter (· != 2)).length = 0 := by
    rw [Nat.prime_two.primeFactorsList_pow]
    simp
  have count := congrArg (fun x : ℕ => (x.primeFactorsList.filter (· != 2)).length) eq
  rw [odd_mul un (prod_ne_zero_iff.mpr (by intros; omega)), odd_mul (mul_ne_zero
    (by decide : (2 : ℕ) ≠ 0) nz) prod, right, odd_mul (by decide : (2 : ℕ) ≠ 0) nz,
    odd_mul (pow_ne_zero a (by decide : (2 : ℕ) ≠ 0)) hc.pos.ne',
    odd_count hc.not_two_dvd_nat, twos, Nat.primeFactorsList_prime Nat.prime_two] at count
  simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, if_false,
    List.filter_nil, List.length_nil] at count
  omega

private theorem seed {a c : ℕ} (hc : Odd c) (ha : 0 < a) :
    2^a + 1 ∣ ∏ t ∈ (2^a*c).primeFactors, (1 + t ^ (2^a*c).factorization t) := by
  have h2 := pow_ne_zero a (by decide : (2 : ℕ) ≠ 0)
  have mem : 2 ∈ (2^a*c).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _,
      mul_ne_zero h2 hc.pos.ne'⟩
  have h := Finset.dvd_prod_of_mem (fun t => 1 + t ^ (2^a*c).factorization t) mem
  have e : (2^a*c).factorization 2 = a := by
    rw [Nat.factorization_mul h2 hc.pos.ne', Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd
        hc.not_two_dvd_nat, add_zero]
  rw [e, add_comm 1] at h
  exact h

/-- For fixed c, bound only the number of Mersenne primes in the support,
without bounding their sizes, the exponent a, or the remaining primes. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (S.filter fun s => ∃ k : ℕ, 1+s = 2^k).card ≤ K

/-- With bounded Ω(2^a+1), the shift of a support prime dividing 2^a+1
has at most one distinct prime factor above a uniform threshold. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ M : ℕ, ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (2^a+1).primeFactorsList.length ≤ M →
      ∀ q ∈ S, q ∣ 2^a+1 → ((1+q).primeFactors.filter fun t => B < t).card ≤ 1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H1_R3.H2 := by
  intro mers sparse c hc hc2
  obtain ⟨K,hK⟩ := mers c hc hc2
  obtain ⟨B,hB⟩ := sparse c hc hc2 (c.primeFactorsList.length + K - 1)
  refine ⟨B, ?_⟩
  intro a S b u ha hsize hsub hs eq _budget q hq hseed p r pp rp hp hr pr div
    _d _ell z _prime _big _dvd _hz _ne _zseed _avoid _order
  have pos : 0 < a := by omega
  have bound := split_estimate hc pos (seed hc pos) hs eq hq hp hr div
  have count := hK a S ha hsize hsub hs eq
  have few := hB a S ha hsize hsub hs eq (by omega) q hq hseed
  by_contra! h
  have first : p ∈ (1+q).primeFactors.filter (fun t => B < t) :=
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨pp,(dvd_mul_right p r).trans div,by omega⟩, by omega⟩
  have second : r ∈ (1+q).primeFactors.filter (fun t => B < t) :=
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨rp,(dvd_mul_left r p).trans div,by omega⟩, by omega⟩
  exact pr (Finset.card_le_one.mp few p first r second)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H1_R3_H2_R1
