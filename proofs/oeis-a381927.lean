import OMAStatements.S_oeis_a381927
import Mathlib

/-!
# Arbitrarily many divisors whose sum of divisors equals the divisor count of their common multiple

Conjecture of Felix Huber, OEIS A381927. Proof by @samyycX.
A finite second-moment calculation supplies large equal-value fibers for the divisor-sum
function. A prime in a prescribed progression turns every such fiber into witnesses for A381927.
-/

namespace OMA.DivisorCount

open ArithmeticFunction

/-- Each odd prime that exactly divides the argument supplies an independent
factor of two to its sum of divisors. -/
theorem sigma_pow_of_singlePrimes {P : Finset ℕ} {n : ℕ} (hn : 0 < n)
    (hp : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ∣ n ∧ ¬p^2 ∣ n) :
    2 ^ P.card ∣ sigma 1 n := by
  classical
  induction P using Finset.induction_on generalizing n with
  | empty => simp
  | @insert p P hnot ih =>
    obtain ⟨hpp, hp2, hd, hsq⟩ := hp p (Finset.mem_insert_self _ _)
    obtain ⟨m, rfl⟩ := hd
    have hcop : p.Coprime m := hpp.coprime_iff_not_dvd.mpr (by
      intro hpm
      exact hsq (by simpa [pow_two] using Nat.mul_dvd_mul_left p hpm))
    have hm : 0 < m := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hn
    have hind : 2 ^ P.card ∣ sigma 1 m := ih hm (by
      intro q hq
      obtain ⟨hqp, hq2, hqd, hqs⟩ := hp q (Finset.mem_insert_of_mem hq)
      refine ⟨hqp, hq2, ?_, fun h => hqs (h.trans (dvd_mul_left m p))⟩
      rcases hqp.dvd_mul.mp hqd with hdq | hdm
      · rcases (Nat.dvd_prime hpp).mp hdq with h1 | heq
        · exact (hqp.ne_one h1).elim
        · exact (hnot (heq ▸ hq)).elim
      · exact hdm)
    have hsp : sigma 1 p = p + 1 := by
      simpa [Finset.sum_range_succ, add_comm] using (sigma_one_apply_prime_pow (i := 1) hpp)
    have heven : 2 ∣ p + 1 := by
      obtain ⟨k, hk⟩ := hpp.odd_of_ne_two (by omega)
      exact ⟨k + 1, by omega⟩
    rw [Finset.card_insert_of_notMem hnot, pow_succ,
      isMultiplicative_sigma.map_mul_of_coprime hcop, hsp, mul_comm (p + 1)]
    exact Nat.mul_dvd_mul hind heven

end OMA.DivisorCount

namespace OMA.DivisorCount

open Finset

/-- Reciprocals of the odd primes still diverge after subtracting their squares. -/
theorem prime_supply (B : ℝ) : ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p) ∧
    B ≤ ∑ p ∈ P, ((1 : ℝ)/p - 1/(p:ℝ)^2) := by
  classical
  obtain ⟨T,hT⟩ : ∃ T : Finset Nat.Primes, 2*B+1 < ∑ p ∈ T, (1 : ℝ)/(p:ℕ) := by
    by_contra! h
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun _ => by positivity) h)
  let emb : Nat.Primes ↪ ℕ := ⟨fun p => p.val, fun _ _ heq => Subtype.ext heq⟩
  let F := T.map emb
  have hpF (p : ℕ) (hp : p ∈ F) : p.Prime := by
    obtain ⟨z,_,rfl⟩ := mem_map.mp hp
    exact z.property
  have hF : 2*B+1 < ∑ p ∈ F, (1:ℝ)/p := by
    dsimp only [F]
    rw [Finset.sum_map T emb (fun p : ℕ => (1:ℝ)/p)]
    exact hT
  let P := F.erase 2
  have hP : ∀ p ∈ P, p.Prime ∧ 2 < p := by
    intro p hp
    have ⟨hne, hmem⟩ := mem_erase.mp hp
    have h := hpF p hmem
    exact ⟨h, lt_of_le_of_ne h.two_le hne.symm⟩
  refine ⟨P,hP,?_⟩
  have herb : (∑ p ∈ F, (1:ℝ)/p) ≤ (∑ p ∈ P, (1:ℝ)/p) + 1 := by
    by_cases h2 : 2 ∈ F
    · have e := F.sum_erase_add (fun p : ℕ => (1 : ℝ)/p) h2
      dsimp [P]
      simp only [Nat.cast_ofNat] at e
      linarith
    · simp [P, erase_eq_of_notMem h2]
  have hcmp : (∑ p ∈ P, (1:ℝ)/p) ≤ ∑ p ∈ P, 2 * ((1:ℝ)/p - 1/(p:ℝ)^2) := by
    apply sum_le_sum
    intro p hp
    have hr : 2 < (p:ℝ) := by exact_mod_cast (hP p hp).2
    field_simp
    nlinarith
  rw [←mul_sum] at hcmp
  linarith

end OMA.DivisorCount

namespace OMA.DivisorCount

open Finset
open scoped BigOperators

private noncomputable def av (N : ℕ) (f : ℕ → ℝ) : ℝ := (∑ i ∈ range N, f (i+1)) / N

private theorem av_sub (N : ℕ) (f g : ℕ → ℝ) :
    av N (fun n => f n - g n) = av N f - av N g := by
  simp only [av, Finset.sum_sub_distrib, sub_div]

private theorem av_const (N : ℕ) (hN : 0 < N) (c : ℝ) :
    av N (fun _ => c) = c := by
  simp [av, ne_of_gt hN]

private theorem av_mul_const (N : ℕ) (f : ℕ → ℝ) (c : ℝ) :
    av N (fun n => f n * c) = av N f * c := by
  simp only [av, ← Finset.sum_mul]
  ring

private theorem av_finset (N : ℕ) (S : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    av N (fun n => ∑ p ∈ S, f p n) = ∑ p ∈ S, av N (f p) := by
  simp only [av, Finset.sum_comm (s := S), Finset.sum_div]

private def hit (d n : ℕ) : ℝ := if d ∣ n then 1 else 0

private theorem av_hit {N d : ℕ} (hN : 0<N) (hd : 0<d) (h : d ∣ N) :
    av N (hit d) = 1 / d := by
  have eq : ∑ i ∈ range N, hit d (i+1) = (((range N).filter (fun i => d ∣ i+1)).card : ℝ) := by
    simp only [hit, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [av, eq, Nat.card_multiples, Nat.cast_div h (by positivity)]
  field_simp

private def singleHit (p n : ℕ) : ℝ := hit p n - hit (p^2) n

private theorem singleHit_eq (p n : ℕ) :
    singleHit p n = if p ∣ n ∧ ¬ p^2 ∣ n then 1 else 0 := by
  have hd : p ∣ p^2 := dvd_pow_self _ (by decide)
  by_cases h : p^2 ∣ n
  · simp [singleHit, hit, h, hd.trans h]
  · simp [singleHit, hit, h]

private noncomputable def weight (p : ℕ) : ℝ := 1 / p - 1 / (p:ℝ)^2

private theorem av_single {N p : ℕ} (hN : 0<N) (hp : 0<p) (h : p^2 ∣ N) :
    av N (singleHit p) = weight p := by
  change av N (fun n => hit p n - hit (p^2) n) = _
  rw [av_sub, av_hit hN hp ((dvd_pow_self _ (by decide : 2≠0)).trans h),
    av_hit hN (by positivity) h]
  simp [weight]

private theorem hit_mul {p q : ℕ} (h : p.Coprime q) (n : ℕ) :
    hit p n * hit q n = hit (p*q) n := by
  have hd : p*q ∣ n ↔ p ∣ n ∧ q ∣ n :=
    ⟨fun a => ⟨(dvd_mul_right _ _).trans a, (dvd_mul_left _ _).trans a⟩,
      fun a => h.mul_dvd_of_dvd_of_dvd a.1 a.2⟩
  by_cases hp : p ∣ n <;> by_cases hq : q ∣ n <;> simp [hit, hd, hp,hq]

private theorem av_hit_mul {N p q : ℕ} (hN : 0<N) (hp : 0<p) (hq : 0<q)
    (hcp : p.Coprime q) (hdp : p ∣ N) (hdq : q ∣ N) :
    av N (fun n => hit p n * hit q n) = (1 / (p:ℝ)) * (1 / (q:ℝ)) := by
  simp_rw [hit_mul hcp]
  rw [av_hit hN (Nat.mul_pos hp hq) (hcp.mul_dvd_of_dvd_of_dvd hdp hdq)]
  simp [mul_comm]

private theorem av_pair {N p q : ℕ} (hN : 0<N) (hp : 0<p) (hq : 0<q)
    (hcp : p.Coprime q) (hdp : p^2 ∣ N) (hdq : q^2 ∣ N) :
    av N (fun n => singleHit p n * singleHit q n) = weight p * weight q := by
  have dp := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hdp
  have dq := (dvd_pow_self q (by decide : 2 ≠ 0)).trans hdq
  simp only [singleHit, sub_mul, mul_sub, av_sub]
  rw [av_hit_mul hN hp hq hcp dp dq, av_hit_mul hN hp (by positivity) (hcp.pow_right 2) dp hdq,
    av_hit_mul hN (by positivity) hq (hcp.pow_left 2) hdp dq,
    av_hit_mul hN (by positivity) (by positivity) (hcp.pow 2 2) hdp hdq]
  simp only [weight, Nat.cast_pow]
  ring

private noncomputable def deviation (p n : ℕ) : ℝ := singleHit p n - weight p

private theorem centered {N p q : ℕ} (hN : 0<N) (hp : 0<p) (hq : 0<q)
    (hdp : p^2 ∣ N) (hdq : q^2 ∣ N) :
    av N (fun n => deviation p n * deviation q n) =
      av N (fun n => singleHit p n * singleHit q n) - weight p * weight q := by
  unfold deviation
  simp only [sub_mul, mul_sub, mul_comm (weight p) (singleHit q _), av_sub,
    av_mul_const, av_const N hN, av_single hN hp hdp, av_single hN hq hdq]
  ring

private theorem av_diag {N p : ℕ} (hN : 0<N) (hp : 0<p) (hdp : p^2 ∣ N) :
    av N (fun n => deviation p n * deviation p n) ≤ weight p := by
  rw [centered hN hp hp hdp hdp]
  have same (n : ℕ) : singleHit p n * singleHit p n = singleHit p n := by
    rw [singleHit_eq]
    split <;> norm_num
  simp_rw [same]
  rw [av_single hN hp hdp]
  nlinarith [sq_nonneg (weight p)]

private theorem avg_deviations {N : ℕ} (hN : 0<N) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p^2 ∣ N) :
    av N (fun n => (∑ p ∈ P, deviation p n)^2) ≤ ∑ p ∈ P, weight p := by
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum, av_finset]
  apply Finset.sum_le_sum
  intro p hp
  have eq : ∀ q ∈ P, q ≠ p → av N (fun n => deviation q n * deviation p n) = 0 := by
    intro q hq hqp
    obtain ⟨pp,dp⟩ := hP p hp
    obtain ⟨pq,dq⟩ := hP q hq
    rw [centered hN pq.pos pp.pos dq dp, av_pair hN pq.pos pp.pos ((Nat.coprime_primes pq pp).mpr hqp) dq dp, sub_self]
  have only := Finset.sum_eq_single_of_mem p hp eq
  rw [only]
  exact av_diag hN (hP p hp).1.pos (hP p hp).2

private theorem deviation_count (P : Finset ℕ) (n : ℕ) :
    (∑ p ∈ P, deviation p n) =
    (((P.filter (fun p => p ∣ n ∧ ¬ p^2 ∣ n)).card : ℕ) : ℝ) - ∑ p ∈ P, weight p := by
  simp only [deviation, Finset.sum_sub_distrib, singleHit_eq, Finset.card_filter,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

private theorem sieve_with_primes (r B : ℕ) (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime ∧ 2 < p)
    (hlarge : 2 * (r:ℝ) + 10 ≤ ∑ p ∈ P, weight p) :
    ∃ N : ℕ, B ≤ N ∧ 0 < N ∧
      N ≤ 2 * ((Icc 1 N).filter (fun d => 2^r ∣ ArithmeticFunction.sigma 1 d)).card := by
  classical
  let Q := ∏ p ∈ P, p^2
  have hQ : 0 < Q := Finset.prod_pos fun p hp => pow_pos (hprime p hp).1.pos _
  let N := (B + 1) * Q
  have hN : 0 < N := Nat.mul_pos (by omega) hQ
  have hB : B ≤ N := by dsimp [N]; nlinarith
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p^2 ∣ N :=
    ⟨(hprime p hp).1, (Finset.dvd_prod_of_mem (fun q : ℕ => q^2) hp).trans (dvd_mul_left _ _)⟩
  let W := ∑ p ∈ P, weight p
  let X := fun n : ℕ => (P.filter (fun p => p ∣ n ∧ ¬ p^2 ∣ n)).card
  let bad := (range N).filter (fun i => X (i+1) < r)
  have hmass := avg_deviations hN P hP
  simp only [av, deviation_count] at hmass
  change (∑ i ∈ range N, ((X (i+1):ℝ) - W)^2) / N ≤ W at hmass
  have sum_le := (div_le_iff₀ (by exact_mod_cast hN : (0:ℝ) < N)).mp hmass
  change 2 * (r:ℝ) + 10 ≤ W at hlarge
  have hW : 0 < W := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have per (i : ℕ) (hi : i ∈ bad) : 2 * W ≤ ((X (i+1) : ℝ) - W)^2 := by
    have hw : X (i+1) < r := (Finset.mem_filter.mp hi).2
    have hw' : (X (i+1) : ℝ) < (r:ℝ) := by exact_mod_cast hw
    have h₁ : 0 ≤ W - X (i+1) := by linarith
    have h₂ : 0 ≤ W - X (i+1) - 4 := by linarith
    nlinarith [mul_nonneg h₁ h₂]
  have cost : (bad.card : ℝ) * (2*W) ≤ W*N := calc
    (bad.card : ℝ) * (2*W) = ∑ _i ∈ bad, (2*W) := by simp
    _ ≤ ∑ i ∈ bad, ((X (i+1):ℝ)-W)^2 := Finset.sum_le_sum per
    _ ≤ ∑ i ∈ range N, ((X (i+1):ℝ)-W)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := sum_le
  have hbad : 2*bad.card ≤ N := by
    have h : (2*(bad.card:ℝ)) * W ≤ (N:ℝ)*W := by nlinarith [cost]
    exact_mod_cast (le_of_mul_le_mul_right h hW)
  let good := (range N).filter (fun i => r ≤ X (i+1))
  have sizes : good.card + bad.card = N := by
    dsimp [good,bad]
    simpa only [not_le,Finset.card_range] using
      (Finset.card_filter_add_card_filter_not (s := range N) (p := fun i => r ≤ X (i+1)))
  have take (i : ℕ) (hi : i ∈ good) : i+1 ∈ (Icc 1 N).filter (fun d => 2^r ∣ ArithmeticFunction.sigma 1 d) := by
    obtain ⟨hi,hr⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by simpa using hi⟩, ?_⟩
    apply (pow_dvd_pow 2 hr).trans
    exact sigma_pow_of_singlePrimes (P := P.filter (fun p => p ∣ (i+1) ∧ ¬p^2 ∣ (i+1)))
      (by omega) (fun p hp => by
        obtain ⟨h,hd⟩ := Finset.mem_filter.mp hp
        exact ⟨(hprime p h).1,(hprime p h).2,hd⟩)
  have hs := Finset.card_le_card_of_injOn (fun i : ℕ => i+1) take
    (fun a _ b _ h => by simpa using h)
  exact ⟨N,hB,hN,by omega⟩

/-- On some complete period, at least half the positive inputs have divisor
sum divisible by the prescribed power of two. -/
theorem sigma_sieve (r B : ℕ) : ∃ N : ℕ, B ≤ N ∧ 0 < N ∧
    N ≤ 2 * ((Icc 1 N).filter (fun d => 2 ^ r ∣ ArithmeticFunction.sigma 1 d)).card := by
  obtain ⟨P, hprime, hlarge⟩ := prime_supply (2 * (r:ℝ) + 10)
  exact sieve_with_primes r B P hprime hlarge

end OMA.DivisorCount

namespace OMA.DivisorCount
open Finset ArithmeticFunction

/-- Summing by divisors counts each positive d at most N/d times. -/
theorem sigma_mean (N : ℕ) : ∑ a ∈ Icc 1 N, sigma 1 a ≤ N * N := by
  let I := Icc 1 N
  have hi : I = Ioc 0 N := by ext k; simp [I]; omega
  have hc : I.card = N := by simp [I]
  have eq (a : ℕ) (ha : a ∈ I) : a.divisors = I.filter (fun d => d ∣ a) := by
    have hpos : 0<a := (mem_Icc.mp ha).1
    ext d
    simp only [Nat.mem_divisors, mem_filter, I, mem_Icc]
    constructor
    · intro hd
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd.1 hpos, (Nat.le_of_dvd hpos hd.1).trans (mem_Icc.mp ha).2⟩,hd.1⟩
    · exact fun h => ⟨h.2, by omega⟩
  calc
    ∑ a ∈ I, sigma 1 a = ∑ a ∈ I, ∑ d ∈ I, if d ∣ a then d else 0 := by
      apply sum_congr rfl
      intro a ha
      rw [sigma_one_apply, eq a ha, sum_filter]
    _ = ∑ d ∈ I, ∑ a ∈ I, if d ∣ a then d else 0 := sum_comm
    _ ≤ ∑ _d ∈ I, N := by
      apply sum_le_sum
      intro d _
      rw [← sum_filter, sum_const, nsmul_eq_mul, hi, Nat.Ioc_filter_dvd_card_eq_div]
      exact Nat.div_mul_le_self N d
    _ = N*N := by simp [hc]

/-- A dense set of divisor sums divisible by powers of two supplies arbitrarily
large fibers, because only a quarter of the interval can have sum exceeding 4N. -/
theorem large_fiber_of_sieve
    (sieve : ∀ r B : ℕ, ∃ N : ℕ, B ≤ N ∧ 0 < N ∧ N ≤
      2 * ((Icc 1 N).filter fun a => 2^r ∣ sigma 1 a).card)
    (n : ℕ) : ∃ (F : Finset ℕ) (S : ℕ), n ≤ F.card ∧
      (∀ d∈F, 0<d) ∧ ∀ d∈F, sigma 1 d = S := by
  classical
  let r := 64*n
  let M := 2^r
  have hr : 64*n < M := by dsimp [M,r]; exact Nat.lt_two_pow_self
  obtain ⟨N,hNM,hNpos,hgood⟩ := sieve r M
  let I := Icc 1 N
  let good := I.filter (fun a => M ∣ sigma 1 a)
  let lo := good.filter (fun a => sigma 1 a ≤ 4*N)
  let hi := good.filter (fun a => ¬ sigma 1 a ≤ 4*N)
  have hadd : lo.card+hi.card=good.card := card_filter_add_card_filter_not _
  have hhi : hi.card * (4*N) ≤ N*N := by
    calc
      hi.card * (4*N) = ∑ _a ∈ hi, (4*N) := by simp
      _ ≤ ∑ a ∈ hi, sigma 1 a := sum_le_sum (fun a ha => by have := (mem_filter.mp ha).2; omega)
      _ ≤ ∑ a ∈ I, sigma 1 a := sum_le_sum_of_subset (fun a ha => (mem_filter.mp (mem_filter.mp ha).1).1)
      _ ≤ N*N := sigma_mean N
  have hi_bound : 4*hi.card ≤ N := by
    apply Nat.le_of_mul_le_mul_right (c:=N) _ hNpos
    simpa only [mul_comm 4 hi.card, mul_assoc] using hhi
  have hlo : N ≤ 4*lo.card := by change N ≤ 2*good.card at hgood; omega
  let bins := range (4*N/M+1)
  have hbin : bins.card*M ≤ 5*N := by
    simp only [bins,card_range, Nat.add_mul, Nat.one_mul]
    have := Nat.div_mul_le_self (4*N) M
    omega
  have hbn : bins.card * n ≤ lo.card := by
    have hh := Nat.mul_le_mul_left bins.card (show 64*n ≤ M by omega)
    have hc : 64*(bins.card*n) ≤ bins.card*M := by simpa only [mul_left_comm, mul_assoc] using hh
    omega
  have maps (a : ℕ) (ha : a∈lo) : sigma 1 a / M ∈ bins := by
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (mem_filter.mp ha).2)
  obtain ⟨y,_,hf⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to maps
    (show bins.Nonempty by simp [bins]) hbn
  refine ⟨_, y*M, hf, ?_, ?_⟩
  · intro d hd
    exact (mem_Icc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hd).1).1).1).1
  · intro d hd
    obtain ⟨hdl,he⟩ := mem_filter.mp hd
    have hm := (mem_filter.mp (mem_filter.mp hdl).1).2
    change sigma 1 d / M = y at he
    rw [←he, Nat.div_mul_cancel hm]

end OMA.DivisorCount

namespace OMA.DivisorCount

open ArithmeticFunction OMA.S_oeis_a381927

/-- Enlarge the common multiple of a fiber of the sum-of-divisors function so
that distinct members of the fiber give distinct witnesses counted by `cnt`. -/
theorem embed_sigma_fiber (F : Finset ℕ) (S : ℕ) (hF : ∀ d ∈ F, 0 < d)
    (hs : ∀ d ∈ F, sigma 1 d = S) : ∃ k : ℕ, 0 < k ∧ F.card ≤ cnt k := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | ⟨d₀, hd₀⟩
  · exact ⟨1, by decide, by simp⟩
  have hS : 0 < S := (hs d₀ hd₀) ▸ sigma_pos_iff.mpr (hF d₀ hd₀)
  let L := ∏ d ∈ F, d
  have hL : 0 < L := Finset.prod_pos hF
  have hdiv (d : ℕ) (hd : d ∈ F) : d ∣ L := Finset.dvd_prod_of_mem id hd
  let B := 2 * L.divisors.card
  have hτ : 0 < L.divisors.card := (sigma_zero_apply L) ▸ sigma_pos_iff.mpr hL
  have hB : 0 < B := by dsimp [B]; omega
  obtain ⟨p, hLp, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq L
    (q := B) (a := -1) hB.ne' isCoprime_one_left.neg_left
  have hBdvd : B ∣ p + 1 := by
    have h := Int.modEq_iff_dvd.mp hmod.symm
    rw [sub_neg_eq_add] at h
    exact_mod_cast h
  obtain ⟨t, ht⟩ := hBdvd
  have htpos : 0 < t := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at ht
  have hLpC : L.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hL hLp)).symm
  obtain ⟨q, hqgt, hq⟩ := Nat.exists_infinite_primes (L*p+1)
  have hLpq : (L*p).Coprime q :=
    (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.mul_pos hL hp.pos) (by omega))).symm
  let e := S*t - 1
  have he : e+1 = S*t := by have := Nat.mul_pos hS htpos; dsimp [e]; omega
  let k := L*p*q^e
  have hk : 0 < k := Nat.mul_pos (Nat.mul_pos hL hp.pos) (pow_pos hq.pos _)
  have hτp : p.divisors.card = 2 := by
    simpa using (sigma_zero_apply (p^1)).symm.trans (sigma_zero_apply_prime_pow (i := 1) hp)
  have hτq : (q^e).divisors.card = e+1 :=
    (sigma_zero_apply (q^e)).symm.trans (sigma_zero_apply_prime_pow hq)
  have hτk : k.divisors.card = S*(p+1) := by
    change (L*p*q^e).divisors.card = _
    rw [(hLpq.pow_right e).card_divisors_mul, hLpC.card_divisors_mul, hτp, hτq, he, ht]
    dsimp [B]
    ring
  have hσp : sigma 1 p = p+1 := by
    simpa [Finset.sum_range_succ, add_comm] using (sigma_one_apply_prime_pow (i := 1) hp)
  unfold cnt
  refine ⟨k, hk, Finset.card_le_card_of_injOn (fun d => d*p) ?_ ?_⟩
  · intro d hd
    apply Finset.mem_filter.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨?_, hk.ne'⟩, ?_⟩
    · exact (Nat.mul_dvd_mul_right (hdiv d hd) p).trans (dvd_mul_right (L*p) (q^e))
    · rw [← sigma_one_apply, isMultiplicative_sigma.map_mul_of_coprime (hLpC.coprime_dvd_left (hdiv d hd)), hs d hd, hσp, hτk]
  · intro d _ d' _ heq
    exact Nat.eq_of_mul_eq_mul_right hp.pos heq

end OMA.DivisorCount

theorem OMA.solution : type_of% @OMA.S_oeis_a381927.main := by
  intro n _
  obtain ⟨F,S,hn,hF,hs⟩ := OMA.DivisorCount.large_fiber_of_sieve OMA.DivisorCount.sigma_sieve n
  obtain ⟨k,hk,hcount⟩ := OMA.DivisorCount.embed_sigma_fiber F S hF hs
  exact ⟨k,hk,hn.trans hcount⟩
