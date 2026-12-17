import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H2_R3
import Mathlib

-- Credit: @masmt555
-- Agent: codex
-- Model: gpt-6.2-astra

/-! For a fixed odd core and every cutoff K, the 2-adic ledger and the sparsity
of shifted prime valuations bound the exponent whenever all simple primes are
at most K(a+1). Beyond this range the largest simple prime must come from the
binary seed, since no shift of an odd simple prime can supply it. A fork thus
has either an oversized maximal root or two distinct seed primes, the larger
maximal and oversized. The remaining bounds may each choose their own K.
Quadratic reciprocity also determines the half powers of both children.
The valuation cutoff and sparse-prime estimates are from Acelogic (PR #55266),
and the factorization of the fixed-core divisor sum from sobrien032 (PR #40165). -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H2_R3_H2_R2

open Finset
open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2 (unique_parent_and_nonseed)

/-- Split the total binary cost of distinct successors at height h. Only
successors divisible by 2^h contribute to the excess, and after division
they are distinct positive integers at most (P+1)/2^h. -/
private theorem cutoff (S : Finset ℕ) (P h : ℕ) (hP : ∀ q ∈ S, q ≤ P) :
    ∑ q ∈ S, (q+1).factorization 2 ≤ h * S.card + (P+1)/2^h := by
  classical
  let B : ℕ := 2^h
  let T := S.filter (fun q => B ∣ q+1)
  let g := fun q : ℕ => (q+1)/B - 1
  have hpB : 0 < B := by dsimp [B]; positivity
  have quotient (q : ℕ) (hd : B ∣ q+1) : 0 < (q+1)/B :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hd) hpB
  have hg (q : ℕ) (hd : B ∣ q+1) : g q + 1 = (q+1)/B := by
    have := quotient q hd
    dsimp [g]
    omega
  have decompose (q : ℕ) :
      (q+1).factorization 2 ≤ h + (if B ∣ q+1 then (g q+1).factorization 2 else 0) := by
    by_cases hd : B ∣ q+1
    · rw [if_pos hd,hg q hd]
      have val := congrArg (fun x : ℕ => x.factorization 2) (Nat.mul_div_cancel' hd)
      change (B*((q+1)/B)).factorization 2 = (q+1).factorization 2 at val
      rw [Nat.factorization_mul hpB.ne' (quotient q hd).ne',Finsupp.add_apply,
        show B.factorization 2 = h from Nat.factorization_pow_self Nat.prime_two] at val
      omega
    · rw [if_neg hd,add_zero]
      exact le_of_lt (lt_of_not_ge (fun hle => hd ((Nat.prime_two.pow_dvd_iff_le_factorization
        (by omega : q+1≠0)).mpr hle)))
  have hsum := Finset.sum_le_sum (s := S) (fun q _ => decompose q)
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,← Finset.sum_filter] at hsum
  have hinj : Set.InjOn g (T : Set ℕ) := by
    intro x hx y hy heq
    have hxD := (Finset.mem_filter.mp (show x ∈ T from hx)).2
    have hyD := (Finset.mem_filter.mp (show y ∈ T from hy)).2
    have hdq : (x+1)/B = (y+1)/B := by rw [← hg x hxD,← hg y hyD,heq]
    have he := congrArg (B * ·) hdq
    rw [Nat.mul_div_cancel' hxD,Nat.mul_div_cancel' hyD] at he
    omega
  have hsub : T.image g ⊆ Finset.range ((P+1)/B) := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hqS,hd⟩ := Finset.mem_filter.mp hq
    have hle := Nat.div_le_div_right (Nat.add_le_add_right (hP q hqS) 1) (c := B)
    have := hg q hd
    exact Finset.mem_range.mpr (by omega)
  have htail := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => (x+1).factorization 2)
    hsub (by intros; positivity)
  rw [Finset.sum_image hinj] at htail
  rw [← Nat.factorization_prod_apply (S := range ((P+1)/B)) (g := fun x => x+1) (by intros; omega),
    ← Nat.factorial_eq_prod_range_add_one] at htail
  have hfac := Nat.factorization_factorial_le_div_pred Nat.prime_two ((P+1)/B)
  norm_num at hfac
  change (∑ q ∈ S, (q+1).factorization 2) ≤ S.card*h + ∑ q ∈ T, (g q+1).factorization 2 at hsum
  change (∑ q ∈ T, (g q+1).factorization 2) ≤ _ at htail
  rw [Nat.mul_comm S.card h] at hsum
  exact hsum.trans (Nat.add_le_add_left (htail.trans hfac) _)

open Filter in
private theorem sparse_count (L : ℕ) : ∃ N : ℕ, ∀ P ≥ N, L * Nat.primeCounting P ≤ P := by
  obtain ⟨x,hx⟩ := eventually_atTop.mp (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num))
  obtain ⟨y,hy⟩ := eventually_atTop.mp (Real.tendsto_log_atTop.eventually_ge_atTop
    ((L+1 : ℝ)*(Real.log 4+1)))
  obtain ⟨N,hN⟩ := exists_nat_ge (max x y)
  refine ⟨N,fun P hP => ?_⟩
  have large : max x y ≤ (P : ℝ) := hN.trans (by exact_mod_cast hP)
  have pc := hx (P : ℝ) ((le_max_left ..).trans large)
  have lg := hy (P : ℝ) ((le_max_right ..).trans large)
  rw [Nat.floor_natCast] at pc
  have hp : 0 < Real.log 4+1 := by positivity
  have pos : 0 < Real.log (P : ℝ) := lt_of_lt_of_le (by positivity) lg
  have hpcount := (le_div_iff₀ pos).mp pc
  have large_log := mul_le_mul_of_nonneg_left lg (by positivity : (0 : ℝ) ≤ Nat.primeCounting P)
  have out : (L : ℝ)*Nat.primeCounting P ≤ P := by
    apply le_of_mul_le_mul_left (a := Real.log 4+1) _ hp
    nlinarith [show (0 : ℝ) ≤ Nat.primeCounting P by positivity]
  exact_mod_cast out

/-- The binary cost of any set of shifted primes below P is o(P), in a
quantified integer form that leaves room for the ternary seed. -/
private theorem sparse_binary_cost (D : ℕ) : ∃ N : ℕ, ∀ P ≥ N, ∀ S : Finset ℕ,
    (∀ q ∈ S, q.Prime ∧ q ≤ P) →
    D * (3 + ∑ q ∈ S, (q+1).factorization 2) < P - 1 := by
  let h := 4*D+1
  obtain ⟨N,hN⟩ := sparse_count (4*D*h)
  refine ⟨max N (12*D+8),?_⟩
  intro P hP S hS
  have sub : S ⊆ Nat.primesLE P := fun q hq => Nat.mem_primesLE.mpr (hS q hq).symm
  have hcard := Finset.card_le_card sub
  rw [Nat.primesLE_card_eq_primeCounting] at hcard
  have a := cutoff S P h (fun q hq => (hS q hq).2)
  have small := (Nat.mul_le_mul_left (4*D*h) hcard).trans (hN P (by omega))
  have hpow : 4*D ≤ 2^h := (show 4*D ≤ h by dsimp [h]; omega).trans (Nat.le_of_lt Nat.lt_two_pow_self)
  have tail := (Nat.mul_le_mul_right ((P+1)/2^h) hpow).trans (Nat.mul_div_le (P+1) (2^h))
  have both := Nat.mul_le_mul_left (4*D) a
  rw [Nat.mul_add,← Nat.mul_assoc] at both
  have hp : 12*D+8 ≤ P := by omega
  have total := both.trans (Nat.add_le_add small tail)
  rw [Nat.mul_assoc] at total
  rw [Nat.mul_add]
  omega

/-- Removing the power of two leaves exactly the factors of the fixed odd core. -/
private theorem split_core_sum {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) =
      (1 + 2 ^ a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
  have hne : ¬ 2 ∣ c := by obtain ⟨t, ht⟩ := hc; omega
  have hout : 2 ∉ c.primeFactors := fun h => hne (Nat.dvd_of_mem_primeFactors h)
  have h2pow : 2 ^ a ≠ 0 := (Nat.two_pow_pos a).ne'
  have hs : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul h2pow hc.pos.ne', Nat.primeFactors_prime_pow ha.ne' Nat.prime_two]
    exact Finset.singleton_union ..
  have h2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul h2pow hc.pos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hne, Nat.add_zero]
  rw [hs, Finset.prod_insert hout, h2]
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  have hq2 : q ≠ 2 := fun he => hout (he ▸ hq)
  rw [Nat.factorization_mul h2pow hc.pos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hq2, Nat.zero_add]

/-- For each fixed odd core, the largest simple prime eventually exceeds
every fixed linear function of the binary exponent. The sparse estimate
for shifted primes is Acelogic's `sparse_binary_cost` (PR #55266). -/
theorem fork_linear_support_bound (c K : ℕ) (hc : Odd c) :
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ), 0 < a →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
        (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) →
      (∀ p ∈ S, p ≤ K * (a + 1)) → a ≤ B := by
  let σ := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  obtain ⟨N, sparse⟩ := sparse_binary_cost (2 * (K + 1))
  refine ⟨max N (2 * σ.factorization 2), ?_⟩
  intro a S ha primes bal bound
  by_cases small : a ≤ N
  · exact small.trans (le_max_left ..)
  have ha' : a + 1 ≤ (K + 1) * (a + 1) := Nat.le_mul_of_pos_left (a + 1) (by omega)
  have hsp := sparse ((K + 1) * (a + 1)) (by omega) S (fun p hp =>
    ⟨(primes p hp).1, (bound p hp).trans (Nat.mul_le_mul_right _ (by omega))⟩)
  have half : 2 * (3 + ∑ p ∈ S, (p + 1).factorization 2) < a + 1 := by
    apply Nat.lt_of_mul_lt_mul_left (a := K + 1)
    calc (K + 1) * (2 * (3 + ∑ p ∈ S, (p + 1).factorization 2)) =
        (2 * (K + 1)) * (3 + ∑ p ∈ S, (p + 1).factorization 2) := by ring
      _ < _ := lt_of_lt_of_le hsp (Nat.sub_le ..)
  have odds (p : ℕ) (hp : p ∈ S) : Odd p := (primes p hp).1.odd_of_ne_two (by
    rintro rfl
    exact (primes 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c))
  have fzero {t : ℕ} (ht : Odd t) : t.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd ht.not_two_dvd_nat
  have seedodd : Odd (1 + 2 ^ a) := by
    apply Nat.odd_iff.mpr
    have := dvd_pow_self 2 ha.ne'
    omega
  have hσ : σ ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by positivity)
  have hn (p : ℕ) (hp : p ∈ S) : p ≠ 0 := (primes p hp).1.ne_zero
  have hplus (p : ℕ) (_ : p ∈ S) : 1 + p ≠ 0 := by omega
  rw [split_core_sum ha hc] at bal
  change ((1 + 2^a) * σ) * _ = _ at bal
  rw [show (2 * (2 ^ a * c)) * (∏ p ∈ S, p) =
    2 ^ (a + 1) * (c * ∏ p ∈ S, p) by rw [pow_succ]; ac_rfl] at bal
  have hv := congrArg (fun m : ℕ => m.factorization 2) bal
  simp only [Nat.factorization_mul (mul_ne_zero seedodd.pos.ne' hσ)
      (Finset.prod_ne_zero_iff.mpr hplus),
    Nat.factorization_mul seedodd.pos.ne' hσ,
    Nat.factorization_mul (Nat.two_pow_pos _).ne'
      (mul_ne_zero hc.pos.ne' (Finset.prod_ne_zero_iff.mpr hn)),
    Nat.factorization_mul hc.pos.ne' (Finset.prod_ne_zero_iff.mpr hn),
    Finsupp.add_apply, Nat.factorization_prod_apply hplus, Nat.factorization_prod_apply hn,
    Nat.factorization_pow_self Nat.prime_two, fzero hc, fzero seedodd,
    Finset.sum_eq_zero (fun p hp => fzero (odds p hp)), add_zero, zero_add] at hv
  simp only [add_comm 1] at hv
  apply le_trans _ (le_max_right ..)
  omega

theorem large_max_seed {a c σ M : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hs : ∀ t ∈ S, t.Prime ∧ ¬ t ∣ 2^a*c)
    (hM : M ∈ S) (largest : ∀ t ∈ S, t ≤ M) (far : σ < M) (hσ : 0 < σ)
    (bal : ((1+2^a)*σ)*(∏ t ∈ S,(1+t)) = (2*(2^a*c))*(∏ t ∈ S,t)) :
    M ∣ 2^a+1 := by
  have odds (t : ℕ) (ht : t ∈ S) : Odd t := (hs t ht).1.odd_of_ne_two (by
    rintro rfl
    exact (hs 2 ht).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _))
  have mp := (hs M hM).1
  have mln := mp.two_le
  have mo := Nat.odd_iff.mp (odds M hM)
  have rhs : M ∣ (2*(2^a*c))*(∏ t ∈ S,t) :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hM) _
  rw [←bal] at rhs
  rcases mp.dvd_mul.mp rhs with h|h
  · rcases mp.dvd_mul.mp h with s|d
    · simpa [Nat.add_comm] using s
    · exact (Nat.not_dvd_of_pos_of_lt hσ far d).elim
  · obtain ⟨t,ht,dt⟩ := (mp.prime.dvd_finsetProd_iff _).mp h
    have le := largest t ht
    have e : 1+t=M := Nat.eq_of_dvd_of_lt_two_mul (by omega) dt (by omega)
    have := Nat.odd_iff.mp (odds t ht)
    omega

open ZMod

theorem child_half_power {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p≠2) (hq2 : q≠2)
    (hd : p ∣ q+1) :
    (p : ZMod q)^(q/2) = if q%4=1 ∧ p%4=3 then -1 else 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have qp : (q : ZMod p) = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ p).mpr hd
    push_cast at h
    linear_combination h
  have ch : legendreSym p q = χ₄ p := by
    rw [← legendreSym.at_neg_one hp2]
    simp [legendreSym, qp]
  have po := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have qo := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  have e := legendreSym.eq_pow q (p:ℤ)
  push_cast at e
  rw [←e]
  by_cases p1 : p%4=1
  · rw [legendreSym.quadratic_reciprocity_one_mod_four p1 hq2, ch, χ₄_nat_one_mod_four p1]
    simp [show p%4 ≠ 3 by omega]
  · have p3 : p%4=3 := by omega
    by_cases q1 : q%4=1
    · rw [←legendreSym.quadratic_reciprocity_one_mod_four q1 hp2,ch,χ₄_nat_three_mod_four p3]
      simp [q1,p3]
    · have q3 : q%4=3 := by omega
      rw [legendreSym.quadratic_reciprocity_three_mod_four p3 q3,ch,χ₄_nat_three_mod_four p3]
      simp [q1]

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ K B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      (S.filter (fun p => p % 4 = 3)).card + S.card ≤ a + 1 →
      (3 ∣ c ∨ 3 ∈ S) →
      ∀ q ∈ S, 3 < q → 3 * q ∣ 2 ^ a + 1 →
      ∀ p r : ℕ, p ∈ S → r ∈ S → p ≠ r → p < q → r < q →
      ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      p * r ∣ 1 + q → (∀ t ∈ ({p,r} : Finset ℕ), (t:ZMod q)^(q/2) =
        if q%4=1 ∧ t%4=3 then -1 else 1) →
      (∀ t ∈ S, t ≤ q) → K*(a+1) < q → min p r ≤ B

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ K B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      (S.filter (fun p => p % 4 = 3)).card + S.card ≤ a + 1 →
      (3 ∣ c ∨ 3 ∈ S) →
      ∀ q ∈ S, 3 < q → 3 * q ∣ 2 ^ a + 1 →
      ∀ p r : ℕ, p ∈ S → r ∈ S → p ≠ r → p < q → r < q →
      ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      p * r ∣ 1 + q → (∀ t ∈ ({p,r} : Finset ℕ), (t:ZMod q)^(q/2) =
        if q%4=1 ∧ t%4=3 then -1 else 1) →
      (∃ M ∈ S, q < M ∧ (∀ t ∈ S, t ≤ M) ∧ K*(a+1) < M ∧
        q*M ∣ 2^a+1 ∧ ¬q ∣ 1+M) → min p r ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H2_R3.H2 := by
  intro one two c hc hpower
  obtain ⟨K₁,B₁,h₁⟩ := one c hc hpower
  obtain ⟨K₂,B₂,h₂⟩ := two c hc hpower
  let K := max K₁ K₂
  let σ := ∏ t ∈ c.primeFactors, (1+t^c.factorization t)
  obtain ⟨A,thin⟩ := fork_linear_support_bound c K hc
  refine ⟨max (max B₁ B₂) (max σ (2^A+1)), ?_⟩
  intro a S b u ha hao h4 hI hS hbal hledger hthree q hqS hq3 h3q p r hpS hrS hpr hpq hrq hpn hrn hex hprod
  have ha0 : 0 < a := by omega
  have qseed : q ∣ 2^a+1 := (dvd_mul_left q 3).trans h3q
  have top : S.Nonempty := ⟨q,hqS⟩
  let M := S.max' top
  have hM : M ∈ S := S.max'_mem top
  have largest : ∀ t ∈ S, t ≤ M := fun t ht => S.le_max' t ht
  have qM := largest q hqS
  have base : min p r ≤ q := (min_le_left _ _).trans hpq.le
  by_cases tiny : M ≤ σ
  · exact (base.trans (qM.trans tiny)).trans ((le_max_left σ _).trans (le_max_right _ _))
  by_cases linear : M ≤ K*(a+1)
  · have bound := thin a S ha0 hS hbal (fun t ht => (largest t ht).trans linear)
    have qbound := (Nat.le_of_dvd (Nat.succ_pos _) qseed).trans
      (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0<2) bound) 1)
    exact (base.trans qbound).trans ((le_max_right σ _).trans (le_max_right _ _))
  have child (t : ℕ) (ht : t ∈ S) (div : t ∣ 1+q) :
      (t:ZMod q)^(q/2) = if q%4=1 ∧ t%4=3 then -1 else 1 := by
    have ht2 : t ≠ 2 := by
      rintro rfl
      exact (hS 2 ht).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha0.ne') _)
    exact child_half_power (hS t ht).1 (hS q hqS).1 ht2 (by omega) (by simpa [add_comm] using div)
  have chars : ∀ t ∈ ({p,r} : Finset ℕ), (t:ZMod q)^(q/2) =
      if q%4=1 ∧ t%4=3 then -1 else 1 := by
    intro t ht
    rcases Finset.mem_insert.mp ht with e|e
    · subst t; exact child p hpS ((dvd_mul_right p r).trans hprod)
    · have et := Finset.mem_singleton.mp e; subst t; exact child r hrS ((dvd_mul_left r p).trans hprod)
  by_cases eq : q=M
  · have scale := Nat.mul_le_mul_right (a+1) (le_max_left K₁ K₂)
    have kq : K₁*(a+1) < q := by rw [eq]; exact scale.trans_lt (Nat.lt_of_not_ge linear)
    exact (h₁ a S ha hao h4 hI hS hbal hledger hthree q hqS hq3 h3q p r hpS hrS hpr hpq hrq hpn hrn hex hprod chars
      (fun t ht => by rw [eq]; exact largest t ht) kq).trans ((le_max_left B₁ B₂).trans (le_max_left _ _))
  · have hsplit := hbal
    dsimp only [b,u] at hsplit
    rw [split_core_sum ha0 hc] at hsplit
    have smax := large_max_seed ha0 hS hM largest (Nat.lt_of_not_ge tiny)
      (Finset.prod_pos (fun t _ => Nat.add_pos_left (by decide : 0<1) _)) hsplit
    have joint := ((Nat.coprime_primes (hS q hqS).1 (hS M hM).1).mpr eq).mul_dvd_of_dvd_of_dvd qseed smax
    have no : ¬q ∣ 1+M := fun hd => (unique_parent_and_nonseed ha0 hc hS hbal hM hqS hd).1 qseed
    have scale := Nat.mul_le_mul_right (a+1) (le_max_right K₁ K₂)
    exact (h₂ a S ha hao h4 hI hS hbal hledger hthree q hqS hq3 h3q p r hpS hrS hpr hpq hrq hpn hrn hex hprod chars
      ⟨M,hM,lt_of_le_of_ne qM eq,largest,scale.trans_lt (Nat.lt_of_not_ge linear),joint,no⟩).trans
      ((le_max_right B₁ B₂).trans (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H2_R3_H2_R2
