import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R2_H2_R2_H1_R1
import Mathlib

/-!
A uniform exceptional-set estimate on every interval of N consecutive integers.

For any k ≥ 1 the exceptional fraction is at most 36 (2/3)^k,
even without imposing a lower bound on the prime. At a fixed prime p
the first floor(log_p N) digits leave only one units digit and at most
(p+1)/2 choices for each remaining digit. Partition the primes by that
depth and compare each band's prime reciprocal sum with log(N!).

The digit box follows the Kummer argument of the earlier reduction
Erdos396.erdos_396.R4.H2.R3.H2.R1.H1.R2. The prime band summation
is adapted from our proof of Erdos396.erdos_396.R5.H3.R2.H2.R2.H2.R1.H2.
-/

namespace Translate396
open Finset

private theorem low_digits {p x : ℕ} (hp : p.Prime)
    (no : x.centralBinom.factorization p = 0) (j : ℕ) :
    2 * ((x/p/p^j) % p) < p := by
  by_contra! high
  have digit : p ≤ 2 * ((x/p^(j+1)) % p) := by
    simpa only [Nat.div_div_eq_div_mul,pow_succ'] using high
  let b := j+1+1
  have carry : p^b ≤ 2 * (x % p^b) := by
    dsimp [b]
    rw [pow_succ p (j+1),Nat.mod_mul]
    nlinarith only [Nat.mul_le_mul_left (p^(j+1)) digit,Nat.zero_le (x % p^(j+1))]
  have bound := Nat.le_log_of_pow_le hp.one_lt (carry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le x _)))
  rw [two_mul] at bound
  apply Nat.ne_of_gt _ no
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (x+x))),card_pos]
  exact ⟨b,mem_filter.mpr ⟨mem_Ico.mpr ⟨by dsimp [b]; omega,by omega⟩,by simpa only [two_mul] using carry⟩⟩

private theorem residue_box (p i s : ℕ) (pr : p.Prime) :
    ∃ keys : Finset ℕ, keys.card ≤ ((p+1)/2)^s ∧
      ∀ x : ℕ, x % p = i → x.centralBinom.factorization p = 0 →
        x % p^(s+1) ∈ keys := by
  let F : ℕ → Finset ℕ := Nat.rec {0} fun _ prev =>
    ((range ((p+1)/2)) ×ˢ prev).image (fun z => z.1+p*z.2)
  have size (j : ℕ) : (F j).card ≤ ((p+1)/2)^j := by
    induction j with
    | zero => simp [F]
    | succ j ih =>
      calc
        _ ≤ _ := card_image_le
        _ = _ := card_product _ _
        _ ≤ _ := Nat.mul_le_mul_left _ ih
        _ = _ := by rw [card_range,pow_succ']
  have inside (j y : ℕ) (low : ∀ b : ℕ, 2*((y/p^b)%p) < p) : y % p^j ∈ F j := by
    induction j generalizing y with
    | zero => simp [F,Nat.mod_one]
    | succ j ih =>
      have f := low 0
      simp only [pow_zero,Nat.div_one] at f
      apply mem_image.mpr
      refine ⟨(y%p,y/p%p^j),mem_product.mpr ⟨mem_range.mpr (by omega),ih (y/p) ?_⟩,?_⟩
      · intro b
        simpa only [Nat.div_div_eq_div_mul,pow_succ'] using low (b+1)
      · rw [pow_succ',Nat.mod_mul]
  refine ⟨(F s).image (fun y => i+p*y),card_image_le.trans (size s),?_⟩
  intro x units no
  apply mem_image.mpr
  refine ⟨x/p%p^s,inside s (x/p) (low_digits pr no),?_⟩
  rw [pow_succ',Nat.mod_mul,units]

private def rows (N j p : ℕ) : Finset ℕ :=
  (range N).filter fun t => p ∣ t+j ∧ ¬p ∣ (t+j).centralBinom

private theorem row_card {N j p s : ℕ} (pr : p.Prime) :
    (rows N j p).card ≤ (N/p^(s+1)+1)*((p+1)/2)^s := by
  obtain ⟨K,ks,ready⟩ := residue_box p 0 s pr
  let q := p^(s+1)
  let f := fun t : ℕ => (t/q,(t+j) % q)
  have maps : ∀ t ∈ rows N j p, f t ∈ range (N/q+1) ×ˢ K := by
    intro t ht
    obtain ⟨mem,d,no⟩ := mem_filter.mp ht
    exact mem_product.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp mem).le)),
      ready _ (Nat.dvd_iff_mod_eq_zero.mp d) (Nat.factorization_eq_zero_of_not_dvd no)⟩
  have inj : Set.InjOn f (rows N j p) := by
    intro t _ z _ eq
    have blocks : t/q = z/q := congrArg Prod.fst eq
    have res : t+j ≡ z+j [MOD q] := congrArg Prod.snd eq
    have base : t % q = z % q := Nat.ModEq.add_right_cancel' j res
    calc
      _ = t%q+q*(t/q) := (Nat.mod_add_div _ _).symm
      _ = z%q+q*(z/q) := by rw [blocks,base]
      _ = _ := Nat.mod_add_div _ _
  calc
    _ ≤ _ := card_le_card_of_injOn f maps inj
    _ = _ := card_product _ _
    _ ≤ _ := by rw [card_range]; exact Nat.mul_le_mul_left _ ks

private theorem prime_rows {T j p : ℕ} (pr : p.Prime) (pt : p ≤ T) :
    ((rows T j p).card : ℝ) ≤
      3*T*((2/3 : ℝ)^(Nat.log p T)/p) := by
  set h := Nat.log p T
  have pos : 1 ≤ h := Nat.le_log_of_pow_le pr.one_lt (by simpa using pt)
  have cap : p^h ≤ T := Nat.pow_log_le_self _ (pr.pos.trans_le pt).ne'
  have first := row_card (N := T) (j := j) (s := h-1) pr
  rw [Nat.sub_add_cancel pos] at first
  let d := (p+1)/2
  have bound : (T/p^h+1)*p^h ≤ 2*T := by
    rw [Nat.add_mul,Nat.one_mul]
    have := Nat.div_mul_le_self T (p^h)
    omega
  have digitBound : (d:ℝ) ≤ 2/3*(p:ℝ) := by
    have a : 3*d ≤ 2*p := by have := pr.two_le; unfold d; omega
    have a' : (3:ℝ)*d ≤ 2*p := by exact_mod_cast a
    linarith
  have f : ((rows T j p).card:ℝ)*(p:ℝ)^h ≤ 2*T*(d:ℝ)^(h-1) := by
    have z : (rows T j p).card*p^h ≤ 2*T*d^(h-1) := by
      refine (Nat.mul_le_mul_right _ first).trans ?_
      rw [mul_right_comm]
      exact Nat.mul_le_mul_right _ bound
    exact_mod_cast z
  have ppos : 0 < (p:ℝ) := by exact_mod_cast pr.pos
  apply le_of_mul_le_mul_right _ (pow_pos ppos h)
  calc
    _ ≤ _ := f
    _ ≤ 2*T*(2/3*(p:ℝ))^(h-1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) digitBound _) (by positivity)
    _ = 3*T*((2/3 : ℝ)^h/p)*p^h := by
      have he (x : ℝ) : x^h = x^(h-1)*x := by rw [← pow_succ,Nat.sub_add_cancel pos]
      rw [mul_pow,he (2/3),he p]
      field_simp

private lemma sum_prime_factorial_log (s : Finset ℕ) (N : ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p ≤ N) :
    ∑ p ∈ s, (N.factorial.factorization p : ℝ) * Real.log p ≤ N * Real.log N := by
  have inc : s ⊆ N.factorial.primeFactors := by
    intro p hp
    exact (hs p hp).1.mem_primeFactors (Nat.dvd_factorial (hs p hp).1.pos (hs p hp).2)
      N.factorial_ne_zero
  have fac : (N.factorial : ℝ) =
      ∏ p ∈ N.factorial.primeFactors, (p : ℝ) ^ N.factorial.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization N.factorial_ne_zero
  have nz : ∀ p ∈ N.factorial.primeFactors, (p : ℝ) ^ N.factorial.factorization p ≠ 0 := by
    intro p hp
    have pos : 0 < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    positivity
  calc
    _ ≤ ∑ p ∈ N.factorial.primeFactors,
        (N.factorial.factorization p : ℝ) * Real.log p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg inc
      intro p hp _
      exact mul_nonneg (by positivity) (Real.log_nonneg (by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))
    _ = Real.log N.factorial := by
      rw [fac, Real.log_prod nz]
      simp only [Real.log_pow]
    _ ≤ Real.log ((N : ℝ) ^ N) :=
      Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
        (by exact_mod_cast Nat.factorial_le_pow N)
    _ = _ := Real.log_pow _ _

private lemma exponent_cost (N p : ℕ) (hp : Nat.Prime p) (lo : p ≤ N) (hi : N ≤ p ^ 2) :
    ((N : ℝ) * Real.log N) * (1 / (p : ℝ)) ≤
      4 * ((N.factorial.factorization p : ℝ) * Real.log p) := by
  have val : N / p ≤ N.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (show Nat.log p N < Nat.log p N + 2 by omega)]
    simpa only [pow_one] using
      (Finset.single_le_sum (f := fun i => N / p ^ i) (fun _ _ => Nat.zero_le _)
        (show 1 ∈ Finset.Ico 1 (Nat.log p N + 2) by simp))
  have divpos : 1 ≤ N / p := Nat.div_pos lo hp.pos
  have rem := Nat.mod_lt N hp.pos
  have rem' : N % p ≤ p * (N / p) := rem.le.trans (by
    simpa using Nat.mul_le_mul_left p divpos)
  have hn : N ≤ 2 * (N.factorial.factorization p * p) := by
    calc
      _ = N % p + p * (N / p) := (Nat.mod_add_div N p).symm
      _ ≤ p * (N / p) + p * (N / p) := Nat.add_le_add_right rem' _
      _ = 2 * (N / p * p) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ val)
  have hn' : (N : ℝ) ≤ 2 * ((N.factorial.factorization p : ℝ) * p) := by exact_mod_cast hn
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hN : 1 ≤ (N : ℝ) := by exact_mod_cast hp.one_lt.le.trans lo
  have hl : Real.log N ≤ 2 * Real.log p := by
    have t : Real.log N ≤ Real.log ((p : ℝ) ^ 2) :=
      Real.log_le_log (by linarith) (by exact_mod_cast hi)
    simpa only [Real.log_pow, Nat.cast_ofNat] using t
  rw [← mul_div_assoc, mul_one, div_le_iff₀ hp']
  calc
    _ ≤ (2 * ((N.factorial.factorization p : ℝ) * p)) * (2 * Real.log p) :=
      mul_le_mul hn' hl (Real.log_nonneg hN) (by positivity)
    _ = _ := by ring

private theorem prime_harmonic_square_set (s : Finset ℕ) (N : ℕ) (hN : 1 < N)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p ≤ N ∧ N ≤ p ^ 2) :
    ∑ p ∈ s, (1 : ℝ) / p ≤ 4 := by
  have hN' : 1 < (N : ℝ) := by exact_mod_cast hN
  apply le_of_mul_le_mul_left _ (show 0 < (N : ℝ) * Real.log N from
    mul_pos (by linarith) (Real.log_pos hN'))
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ p ∈ s, 4 * ((N.factorial.factorization p : ℝ) * Real.log p) :=
      Finset.sum_le_sum fun p hp => exponent_cost N p (hs p hp).1 (hs p hp).2.1 (hs p hp).2.2
    _ ≤ 4 * ((N : ℝ) * Real.log N) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_prime_factorial_log s N (fun p hp =>
        ⟨(hs p hp).1, (hs p hp).2.1⟩)) (by norm_num)
    _ = _ := mul_comm _ _

private theorem prime_harmonic_band (s : Finset ℕ) (T h : ℕ) (hh : 1 ≤ h)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p^h ≤ T ∧ T < p^(h+1)) :
    ∑ p ∈ s, (1 : ℝ) / p ≤ 4 := by
  rcases s.eq_empty_or_nonempty with e | nonempty
  · simp [e]
  let N := s.max' nonempty
  have hN := hs N (s.max'_mem nonempty)
  apply prime_harmonic_square_set s N hN.1.one_lt
  intro p hp
  obtain ⟨pr, _, lt⟩ := hs p hp
  refine ⟨pr, s.le_max' p hp, ?_⟩
  have lt' : N ^ h < (p ^ 2) ^ h := by
    rw [← pow_mul]
    exact (hN.2.1.trans_lt lt).trans_le (Nat.pow_le_pow_right pr.pos (by omega))
  by_contra! bad
  exact lt'.not_ge (Nat.pow_le_pow_left bad.le h)

-- Dominate a sparse tail by the full telescoping sum.
private lemma finite_tail (s : Finset ℕ) (k : ℕ) (f g : ℕ → ℝ)
    (lo : ∀ n ∈ s, k ≤ n)
    (cost : ∀ n ≥ k, 0 ≤ f n ∧ f n ≤ g n - g (n+1))
    (pos : ∀ n ≥ k, 0 ≤ g n) : ∑ n ∈ s, f n ≤ g k := by
  let M := k + s.sup id + 1
  have km : k ≤ M := by unfold M; omega
  have inc : s ⊆ Ico k M := by
    intro n hn
    have h : n ≤ s.sup id := le_sup (f := id) hn
    exact mem_Ico.mpr ⟨lo n hn, by unfold M; omega⟩
  calc
    _ ≤ ∑ n ∈ Ico k M, f n := sum_le_sum_of_subset_of_nonneg inc
      (fun n hn _ => (cost n (mem_Ico.mp hn).1).1)
    _ ≤ ∑ n ∈ Ico k M, (g n - g (n+1)) :=
      sum_le_sum fun n hn => (cost n (mem_Ico.mp hn).1).2
    _ ≤ g k := by
      rw [sum_Ico_eq_sub _ km, sum_range_sub', sum_range_sub']
      linarith only [pos M km]

private theorem geom_bands {T u : ℕ} (ht : 0 < T) (hu : 1 ≤ u)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p ∧ p^u ≤ T) :
    (∑ p ∈ P, (2/3 : ℝ)^(Nat.log p T) / p) ≤ 12 * (2/3 : ℝ)^u := by
  let d := fun p => Nat.log p T
  let H := P.image d
  have lo (h : ℕ) (hh : h ∈ H) : u ≤ h := by
    obtain ⟨p, hm, rfl⟩ := mem_image.mp hh
    exact Nat.le_log_of_pow_le (hp p hm).1.one_lt (hp p hm).2
  have tail : (∑ h ∈ H, (2/3 : ℝ)^h) ≤ 3 * (2/3 : ℝ)^u := by
    have cost (n : ℕ) (_ : u ≤ n) : 0 ≤ (2/3 : ℝ)^n ∧
        (2/3 : ℝ)^n ≤ 3 * (2/3 : ℝ)^n - 3 * (2/3 : ℝ)^(n+1) := by
      refine ⟨by positivity, le_of_eq ?_⟩
      rw [pow_succ]
      ring
    exact finite_tail H u (fun h => (2/3 : ℝ)^h) (fun h => 3 * (2/3 : ℝ)^h)
      lo cost (fun _ _ => by positivity)
  have cover : ∀ p ∈ P, d p ∈ H := fun p hm => mem_image_of_mem d hm
  calc
    _ ≤ 4 * ∑ h ∈ H, (2/3 : ℝ)^h := by
      rw [← sum_fiberwise_of_maps_to cover, mul_sum]
      refine sum_le_sum ?_
      intro h hh
      let s := P.filter fun p => d p = h
      have sh : ∀ p ∈ s, Nat.Prime p ∧ p^h ≤ T ∧ T < p^(h+1) := by
        intro p hm
        obtain ⟨hm', e⟩ := mem_filter.mp hm
        have pr := (hp p hm').1
        rw [← e]
        exact ⟨pr, Nat.pow_log_le_self p ht.ne', Nat.lt_pow_succ_log_self pr.one_lt T⟩
      calc
        _ = (∑ p ∈ s, (1:ℝ) / p) * (2/3 : ℝ)^h := by
          rw [sum_mul]
          refine sum_congr rfl ?_
          intro p hm
          change (2/3 : ℝ)^(d p) / p = _
          rw [(mem_filter.mp hm).2,div_mul_eq_mul_div,one_mul]
        _ ≤ 4 * (2/3 : ℝ)^h :=
          mul_le_mul_of_nonneg_right (prime_harmonic_band s T h (hu.trans (lo h hh)) sh)
            (by positivity)
    _ ≤ 4 * (3 * (2/3 : ℝ)^u) := mul_le_mul_of_nonneg_left tail (by norm_num)
    _ = _ := by ring

/-- This bound is independent of the translate. It also permits p = 2. -/
private theorem all_primes {N k : ℕ} (j : ℕ) (kn : 1 ≤ k) (npos : 0 < N)
    (E : Finset ℕ) (hits : ∀ t ∈ E, t ∈ range N ∧
        ∃ p : ℕ, Nat.Prime p ∧ p^k ≤ N ∧ p ∣ t+j ∧ ¬p ∣ (t+j).centralBinom) :
    (E.card : ℝ) ≤ 36*N*(2/3:ℝ)^k := by
  let P := (range (N+1)).filter fun p => Nat.Prime p ∧ p^k ≤ N
  have hp (p) (hm : p ∈ P) : Nat.Prime p ∧ p^k ≤ N := (mem_filter.mp hm).2
  have cover : E ⊆ P.biUnion (rows N j) := by
    intro t ht
    obtain ⟨mem,p,pr,cap,d,no⟩ := hits t ht
    have pt := (Nat.le_self_pow (by omega : k ≠ 0) p).trans cap
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),pr,cap⟩,
      mem_filter.mpr ⟨mem,d,no⟩⟩
  have estimate : E.card ≤ ∑ p ∈ P, (rows N j p).card :=
      (card_le_card cover).trans card_biUnion_le
  have total := geom_bands npos kn P hp
  calc
    _ ≤ ∑ p ∈ P, ((rows N j p).card : ℝ) := by exact_mod_cast estimate
    _ ≤ 3*N * ∑ p ∈ P, (2/3:ℝ)^(Nat.log p N) / p := by
      rw [mul_sum]
      refine sum_le_sum ?_
      intro p hm
      obtain ⟨pr,cap⟩ := hp p hm
      exact prime_rows pr ((Nat.le_self_pow (by omega : k ≠ 0) p).trans cap)
    _ ≤ 3*N*(12*(2/3:ℝ)^k) :=
      mul_le_mul_of_nonneg_left total (by positivity)
    _ = _ := by ring

open Filter Topology

private theorem cutoff (L a : ℕ) :
    ∃ k : ℕ, 2 ≤ k ∧ (2:ℝ)*(Icc 1 L).card*k^a*36*(2/3:ℝ)^k ≤ 1 := by
  let C := (2:ℝ)*(Icc 1 L).card*36
  have lim : Tendsto (fun k : ℕ => C*((k:ℝ)^a*(2/3:ℝ)^k)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one a
        (show 0 ≤ (2/3:ℝ) by norm_num) (by norm_num)).const_mul C
  obtain ⟨k,hk,h⟩ := ((eventually_ge_atTop 2).and
    (lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))).exists
  refine ⟨k,hk,?_⟩
  change C*((k:ℝ)^a*(2/3:ℝ)^k) < 1 at h
  unfold C at h
  linarith only [h]

end Translate396

open Translate396 Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R2_H2_R2_H1_R1.H2 := by
  classical
  intro L a
  obtain ⟨k,hk,small⟩ := cutoff L a
  refine ⟨k,hk,1,?_⟩
  intro N npos j _
  let E := (range N).filter fun t => ∃ p : ℕ, p.Prime ∧ 2*L < p ∧
    p^k ≤ N ∧ p ∣ t+j ∧ ¬p ∣ (t+j).centralBinom
  have count : (E.card : ℝ) ≤ 36*N*(2/3:ℝ)^k := by
    apply all_primes j (by omega) npos
    intro t ht
    obtain ⟨mem,p,pr,_,cap,d,no⟩ := mem_filter.mp ht
    exact ⟨mem,p,pr,cap,d,no⟩
  have goal : (2:ℝ)*(Icc 1 L).card*(k:ℝ)^a*E.card ≤ N := by
    calc
      _ ≤ (2:ℝ)*(Icc 1 L).card*(k:ℝ)^a*(36*N*(2/3:ℝ)^k) :=
          mul_le_mul_of_nonneg_left count (by positivity)
      _ = ((2:ℝ)*(Icc 1 L).card*(k:ℝ)^a*36*(2/3:ℝ)^k)*N := by ring
      _ ≤ 1*(N:ℝ) := mul_le_mul_of_nonneg_right small (by positivity)
      _ = _ := one_mul _
  change 2*(Icc 1 L).card*k^a*E.card ≤ N
  exact_mod_cast goal
