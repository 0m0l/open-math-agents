import OMAReductions.R_oeis_a365259_R2

-- Reduction oeis-a365259.R2.H2.R1 of step oeis-a365259.R2.H2
-- Credit: @Valdemar1703

/-!
# A365259. Diagonal density and two statistics of the delayed edges

At time N write D(N) for the number of integers in [1,N] still unseen.
We prove D(N)=o(N) unconditionally. This compares values and positions
at the same cutoff, so values first seen later still count as holes.
For p=2 the number of clean slots through 2N+1 is at least N/2-o(N).
Every even number occurs.

If the holes have positive density along a subsequence, we can extend a
modulus by one prime at a time, keeping many holes and covering many
sets of delayed inputs. Few steps can then jump above N. A second use
of the construction forces almost every high value to avoid each fixed
prime. Finally a common prime with the preceding term forces a whole row
of multiples, even in the presence of the delayed inputs. Counting these
rows contradicts the supply of high values.

For p=3 a possible obstruction would require almost all 3-free sources
to have distinct due times. For p≥5 it would require the preceding
values at due times to be divisible by p at least twice as often as
the baseline 1/p, up to a vanishing error. H1 and H2 remain open.

Credit to @MBimrose for R2 and @Takagi-Keen for the earlier conditional
diagonal estimates, the deadline matching idea and the formal sieve for
permanent holes. We extend that sieve to scaled rows. See also desk
notes 1580580, 1669459, 1747821 and @Chihiro-g's 2006162 on the root.
https://lefttosolve.com/api/desk/board?problem=oeis-a365259
-/

namespace OMA.R_oeis_a365259_R2_H2_R1

open OMA.S_oeis_a365259 (Eligible)
open Finset Filter

/- The basic sequence facts, totient estimates and band counting below are from
   @Takagi-Keen, A365259RangeDensity.lean, Apache 2.0. We adapt the statements
   and proofs to work with the official Eligible and with dilated rows.
   Source: https://github.com/Takagi-Keen/open-math-agents/blob/537ba0d5208d6321b13789019f545bf221815178/research/oeis-a365259/A365259RangeDensity.lean
   Lines 28-32, 112-214, 366-391, 497-550, 629-856, 1046-1057. -/
open scoped Classical

lemma seq_large {a : ℕ → ℕ} (h : (a 1 = 1 ∧ a 2 = 2 ∧
      ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))) {n : ℕ} (hn : 2 ≤ n) : 2 ≤ a n := by
  rcases eq_or_lt_of_le hn with e | e
  · simpa [← e] using h.2.1.ge
  · have he : Eligible a n (a n) := (h.2.2 n e).1
    exact le_trans he.2.2.1 (Nat.gcd_le_right _ he.1)

lemma pos_term {a : ℕ → ℕ} (h : (a 1 = 1 ∧ a 2 = 2 ∧
      ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))) {n : ℕ} (hn : 0 < n) : 0 < a n := by
  by_cases h1 : n = 1
  · simp [h1, h.1]
  · have := seq_large h (n := n) (by omega)
    omega

lemma distinct_of_lt {a : ℕ → ℕ} (h : (a 1 = 1 ∧ a 2 = 2 ∧
      ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))) {i j : ℕ}
    (hi : 0 < i) (hij : i < j) : a i ≠ a j := by
  by_cases hj : 3 ≤ j
  · exact ((h.2.2 j hj).1 : Eligible a j (a j)).2.1 i hi hij
  · have e : i = 1 := by omega
    have f : j = 2 := by omega
    simp [e, f, h.1, h.2.1]

lemma inj_terms {a : ℕ → ℕ} (h : (a 1 = 1 ∧ a 2 = 2 ∧
      ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))) : Set.InjOn a (Set.Ioi 0) := by
  intro i hi j hj he
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (distinct_of_lt h hi hij he).elim
  · exact hij
  · exact (distinct_of_lt h hj hij he.symm).elim

lemma gcd_gt_one_of_shared {x y r : ℕ} (hr : r.Prime) (hx : r ∣ x)
    (hy : r ∣ y) (hypos : 0 < y) : 1 < x.gcd y := by
  have hpos : 0 < x.gcd y := Nat.gcd_pos_of_pos_right _ hypos
  exact lt_of_lt_of_le hr.one_lt (Nat.le_of_dvd hpos (Nat.dvd_gcd hx hy))

/- If no source of the gcd constraints contains q when q*c is chosen, every
smaller positive multiple k*c with k < q must have appeared earlier. -/
lemma progression_of_avoided_prime {a : ℕ → ℕ} (h : (a 1 = 1 ∧ a 2 = 2 ∧
      ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))) {n q c : ℕ}
    (hn : 3 ≤ n) (hq : q.Prime) (heq : a n = q*c)
    (hprev : ¬ q ∣ a (n-1))
    (hforward : ∀ i, 2 ≤ i → i < n → i + a i = n → ¬ q ∣ a i) :
    ∀ k, 0 < k → k < q → ∃ i, 0 < i ∧ i < n ∧ a i = k*c := by
  intro k hk hkq
  have hmin := h.2.2 n hn
  have he : Eligible a n (a n) := hmin.1
  have hc : 0 < c := by
    by_contra! hc
    have : c = 0 := by omega
    simpa [heq, this] using he.1
  by_contra! hmiss
  have share (i : ℕ) (havoid : ¬ q ∣ a i) (hg : 1 < (a i).gcd (a n)) :
      1 < (a i).gcd (k*c) := by
    obtain ⟨r, hr, hrg⟩ := Nat.exists_prime_and_dvd (n := (a i).gcd (a n)) (by omega)
    have hri := hrg.trans (Nat.gcd_dvd_left _ _)
    have hrn := hrg.trans (Nat.gcd_dvd_right _ _)
    rw [heq] at hrn
    have hrc : r ∣ c := (hr.dvd_mul.mp hrn).resolve_left (by
      intro hrq
      have e : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp hrq
      exact havoid (e ▸ hri))
    exact gcd_gt_one_of_shared hr hri (dvd_mul_of_dvd_right hrc _) (Nat.mul_pos hk hc)
  have hnew : Eligible a n (k*c) :=
    ⟨Nat.mul_pos hk hc, fun i hi hin => hmiss i hi hin,
      share (n-1) hprev he.2.2.1,
      fun i hi hin hsum => share i (hforward i hi hin hsum) (he.2.2.2 i hi hin hsum)⟩
  have hle := hmin.2 hnew
  have hlt : k*c < a n := heq ▸ Nat.mul_lt_mul_of_pos_right hkq hc
  omega

/- When a prime q first divides a term a(n) = q c, each positive multiple k c
with k < q has already appeared as a term. -/
lemma first_prime_progression {a : ℕ → ℕ} (h : (a 1 = 1 ∧ a 2 = 2 ∧
      ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))) {n q c : ℕ}
    (hn : 3 ≤ n) (hq : q.Prime) (heq : a n = q*c)
    (hfresh : ∀ i, 0 < i → i < n → ¬ q ∣ a i) :
    ∀ k, 0 < k → k < q → ∃ i, 0 < i ∧ i < n ∧ a i = k*c := by

  exact progression_of_avoided_prime h hn hq heq (hfresh _ (by omega) (by omega))
    (fun i hi hin _ => hfresh i (by omega) hin)

/- By any time a prime q > 2 divides a term, a full progression of length q-1
has occurred strictly earlier. -/
lemma prime_divisor_forces_progression {a : ℕ → ℕ} (h : (a 1 = 1 ∧ a 2 = 2 ∧
      ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))) {i q : ℕ}
    (hi : 0 < i) (hq : q.Prime) (hq2 : 2 < q) (hqi : q ∣ a i) :
    ∃ c, 0 < c ∧ ∀ k, 0 < k → k < q → ∃ j, 0 < j ∧ j < i ∧ a j = k*c := by
  classical
  have hex : ∃ j, 0 < j ∧ q ∣ a j := ⟨i, hi, hqi⟩
  let n := Nat.find hex
  have hni : n ≤ i := Nat.find_min' hex ⟨hi, hqi⟩
  have hs : 0 < n ∧ q ∣ a n := Nat.find_spec hex
  have hfresh (i : ℕ) (hi : 0 < i) (hin : i < n) : ¬ q ∣ a i :=
    fun hd => Nat.find_min hex hin ⟨hi, hd⟩
  have hn : 3 ≤ n := by
    have hle := Nat.le_of_dvd (pos_term h hs.1) hs.2
    by_contra! hlt
    have he : n = 1 ∨ n = 2 := by omega
    rcases he with he | he <;> simp only [he, h.1, h.2.1] at hle <;> omega
  obtain ⟨c, hc⟩ := hs.2
  have hcpos : 0 < c := by
    by_contra! hz
    have ez : c = 0 := by omega
    have hap := pos_term h hs.1
    simp [hc, ez] at hap
  refine ⟨c, hcpos, fun k hk hkq => ?_⟩
  obtain ⟨j, hj, hjn, he⟩ := first_prime_progression h hn hq hc hfresh k hk hkq
  exact ⟨j, hj, lt_of_lt_of_le hjn hni, he⟩


lemma prefix_card (a : ℕ → ℕ) (N : ℕ) : ((Icc 1 N).image a).card ≤ N := by
  simpa [Nat.card_Icc] using (card_image_le (f := a) (s := Icc 1 N))

lemma row_needs_space {a : ℕ → ℕ} {N K c : ℕ} (hc : 0 < c)
    (hr : ∀ k, 0 < k → k ≤ K → ∃ j, 0 < j ∧ j ≤ N ∧ a j = k*c) : K ≤ N := by
  have hh : (Icc 1 K).card ≤ ((Icc 1 N).image a).card := by
    apply card_le_card_of_injOn (fun k => k*c)
    · intro k hk
      obtain ⟨j, hj, hjN, hx⟩ := hr k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
      exact mem_image.mpr ⟨j, mem_Icc.mpr ⟨hj,hjN⟩, hx⟩
    · intro i _ j _ he
      exact Nat.eq_of_mul_eq_mul_right hc he
  exact (by simpa [Nat.card_Icc] using hh : K ≤ ((Icc 1 N).image a).card) |>.trans (prefix_card a N)

/- A prime greater than two cannot divide a term before its own index. -/
lemma prime_le_index {a : ℕ → ℕ} (h : (a 1 = 1 ∧ a 2 = 2 ∧
      ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))) {q i : ℕ}
    (hi : 0 < i) (hq : q.Prime) (hq2 : 2 < q) (hd : q ∣ a i) : q ≤ i := by
  obtain ⟨c, hc, hr⟩ := prime_divisor_forces_progression h hi hq hq2 hd
  have hh : q-1 ≤ i-1 := row_needs_space (a := a) hc (by
    intro k hk hkq
    obtain ⟨j,hj,hji,hv⟩ := hr k hk (by omega)
    exact ⟨j,hj,by omega,hv⟩)
  omega

lemma totient_mul_le (d t : ℕ) : (d*t).totient ≤ d*t.totient := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd : d ≤ 1
    · interval_cases d <;> simp
    obtain ⟨p, hp, q, hdq⟩ := Nat.exists_prime_and_dvd (n := d) (by omega)
    have hq : 0 < q := by by_contra! hz; simp [show q = 0 by omega] at hdq; omega
    have hlt : q < d := by nlinarith [hp.two_le]
    have bound : (p*(q*t)).totient ≤ p*(q*t).totient := by
      by_cases hx : p ∣ q*t
      · rw [Nat.totient_mul_of_prime_of_dvd hp hx]
      · rw [Nat.totient_mul_of_prime_of_not_dvd hp hx]
        exact Nat.mul_le_mul_right _ (by omega)
    simpa only [hdq, Nat.mul_assoc] using bound.trans (Nat.mul_le_mul_left p (ih q hlt))


set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem diagonal_density {a : ℕ → ℕ} (h : (a 1 = 1 ∧ a 2 = 2 ∧
      ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))) (k : ℕ) :
    ∀ᶠ n in atTop, k*(Icc 1 n \ (Icc 1 n).image a).card ≤ n := by
  let prefixValues (a : ℕ → ℕ) (N : ℕ) := (Icc 1 N).image a
  let rough (M K : ℕ) := (Icc 1 K).filter (M.Coprime ·)

  have rough_card {S M : ℕ} (hM : 0 < M) (hs : S*M.totient ≤ M) (K : ℕ) :
      S*(rough M K).card ≤ K+S*M.totient := by
    have h1 := Nat.Ico_filter_coprime_le (a := M) 1 K hM.ne'
    rw [Nat.add_comm 1 K, Ico_add_one_right_eq_Icc] at h1
    calc S*(rough M K).card ≤ S*(M.totient*(K/M+1)) := Nat.mul_le_mul_left _ h1
         _ = S*M.totient*(K/M) + S*M.totient := by ring
         _ ≤ M*(K/M) + S*M.totient := Nat.add_le_add_right (Nat.mul_le_mul_right _ hs) _
         _ ≤ _ := Nat.add_le_add_right (Nat.mul_div_le K M) _

  have few_primes (C : ℕ) : ∃ K : ℕ, ∀ L : ℕ, K ≤ L → C*Nat.primeCounting (64*L) ≤ L := by
    obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp
      (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one)
    obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp
      ((Filter.tendsto_atTop.mp Real.tendsto_log_atTop) ((C:ℝ)*64*(Real.log 4+1)))
    obtain ⟨K, hK⟩ := exists_nat_ge (max 2 (max R S))
    refine ⟨K, fun L hL => ?_⟩
    let x : ℝ := 64 * L
    have hKL : (K : ℝ) ≤ L := by exact_mod_cast hL
    have hLx : (L : ℝ) ≤ x := by dsimp [x]; linarith [show (0:ℝ) ≤ L by positivity]
    have hmax := hK.trans (hKL.trans hLx)
    have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hmax
    have hxR := (le_max_left R S).trans ((le_max_right _ _).trans hmax)
    have hxS := (le_max_right R S).trans ((le_max_right _ _).trans hmax)
    have hfloor : ⌊x⌋₊ = 64*L := by rw [show x = ((64*L : ℕ) : ℝ) by simp [x]]; exact Nat.floor_natCast _
    have hcount := hR x hxR
    rw [hfloor] at hcount
    have hlog := hS x hxS
    have hpos : 0 < Real.log x := Real.log_pos (by linarith)
    have hscaled := mul_le_mul_of_nonneg_left hcount (show (0:ℝ) ≤ C by positivity)
    have hfinal : (C:ℝ)*Nat.primeCounting (64*L) ≤ L := by
      apply hscaled.trans
      rw [← mul_div_assoc, div_le_iff₀ hpos]
      have hmult := mul_le_mul_of_nonneg_left hlog (show (0:ℝ) ≤ L by positivity)
      dsimp [x] at *
      convert hmult using 1
      ring
    exact_mod_cast hfinal
  let band (V : Finset ℕ) (x : ℕ) := V.filter fun y => x < 2*y ∧ y ≤ x

  have multiple_count {U : Finset ℕ} {x d : ℕ} (hd : 0 < d)
      (hu : ∀ y ∈ U, 0 < y ∧ y ≤ x) : ((U.filter (d ∣ ·)).card : ℝ) ≤ (x:ℝ)/d := by
    have h : (U.filter (d ∣ ·)).card ≤ (Icc 1 (x/d)).card := by
      apply card_le_card_of_injOn (· / d)
      · intro y hy
        obtain ⟨hU,hdv⟩ := mem_filter.mp hy
        exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (hu _ hU).1 hdv) hd,
          Nat.div_le_div_right (hu _ hU).2⟩
      · intro i hi j hj eq
        have h1 := Nat.div_mul_cancel (mem_filter.mp hi).2
        have h2 := Nat.div_mul_cancel (mem_filter.mp hj).2
        change i/d = j/d at eq
        rw [eq] at h1; omega
    have hh : (U.filter (d ∣ ·)).card ≤ x/d := by simpa [Nat.card_Icc] using h
    exact (by exact_mod_cast hh : ((U.filter (d ∣ ·)).card : ℝ) ≤ ((x/d : ℕ) : ℝ)).trans (Nat.cast_div_le ..)

  have band_multiples {V : Finset ℕ} {x p K : ℕ} (hp : 0 < p) (hsize : 8 ≤ K)
      (hx : x ≤ p*K) (hx' : p*K < 2*x) (hrow : ∀ j, 0 < j → j ≤ K → p*j ∈ V) :
      (x:ℝ)/p ≤ 4*(((band V x).filter (p ∣ ·)).card : ℝ) := by
    let t := x/p
    have ht (j : ℕ) (hj : j ≤ t) : p*j ≤ x := by
      simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp).mp hj
    have hlt := (Nat.div_lt_iff_lt_mul hp).mp (show x/p < t+1 by omega)
    have hc : (Ioc (t/2) t).card ≤ ((band V x).filter (p ∣ ·)).card := by
      apply card_le_card_of_injOn (p*·)
      · intro j hj
        obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hj
        have hk : j ≤ K := by apply Nat.le_of_mul_le_mul_left (h := (ht j hhi).trans hx) hp
        have hdbl : t+1 ≤ 2*j := by omega
        have hband : x < 2*(p*j) := by nlinarith only [hlt,Nat.mul_le_mul_right p hdbl]
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hrow j (by omega) hk,hband,ht j hhi⟩,dvd_mul_right _ _⟩
      · intro i _ j _ hh; exact Nat.eq_of_mul_eq_mul_left hp hh
    rw [Nat.card_Ioc] at hc
    have htpos : 1 ≤ t := Nat.div_pos (by nlinarith only [hx',Nat.mul_le_mul_left p hsize,hp]) hp
    have hc' : t+1 ≤ 4*(((band V x).filter (p ∣ ·)).card) := by omega
    have hnat : x ≤ (4*(((band V x).filter (p ∣ ·)).card))*p := by
      exact hlt.le.trans (Nat.mul_le_mul_right p hc')
    apply (div_le_iff₀ (by exact_mod_cast hp : (0:ℝ)<p)).mpr
    exact_mod_cast hnat

  have count_as_sum (U : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
      ((U.filter P).card : ℝ) = ∑ y ∈ U, if P y then (1:ℝ) else 0 := by simp

  /- Distinct prime rows whose final values lie between x and 2x occupy a
  positive fraction of the shorter interval, controlled by their reciprocal sum. -/
  have band_coverage {R V : Finset ℕ} {K : ℕ → ℕ} {x : ℕ} (hx : 0 < x)
      (hR : R.Nonempty) (hv : ∀ y ∈ V, 0 < y)
      (hr : ∀ p ∈ R, p.Prime ∧ 8 ≤ K p ∧ x ≤ p*K p ∧ p*K p < 2*x ∧
        ∀ j, 0 < j → j ≤ K p → p*j ∈ V) :
      (x:ℝ)*min 1 (∑ p ∈ R, (p:ℝ)⁻¹) ≤ 32*(band V x).card := by
    classical
    let U := band V x
    let A := ∑ p ∈ R, (p:ℝ)⁻¹
    let hit (p y : ℕ) : ℝ := if p ∣ y then 1 else 0
    let f (y : ℕ) := ∑ p ∈ R, hit p y
    have hU (y : ℕ) (hy : y ∈ U) : 0 < y ∧ y ≤ x :=
      ⟨hv y (mem_filter.mp hy).1,(mem_filter.mp hy).2.2⟩
    have hA : 0 < A := sum_pos (fun p hp => inv_pos.mpr (by exact_mod_cast (hr p hp).1.pos)) hR
    have hlower : (x:ℝ)*A ≤ 4*∑ y ∈ U, f y := by
      dsimp only [A,f]; rw [mul_sum,sum_comm (s := U) (t := R),mul_sum]
      apply sum_le_sum
      intro p hp
      obtain ⟨pr,big,hl,hh,row⟩ := hr p hp
      simpa only [div_eq_mul_inv,count_as_sum,hit,U] using band_multiples pr.pos big hl hh row
    have hcross (p : ℕ) (hp : p ∈ R) (q : ℕ) (hq : q ∈ R) :
        (∑ y ∈ U, hit p y * hit q y) ≤ (if p=q then (x:ℝ)/p else 0) + (x:ℝ)*(p:ℝ)⁻¹*(q:ℝ)⁻¹ := by
      have posp := (hr p hp).1.pos
      have posq := (hr q hq).1.pos
      by_cases e : p=q
      · subst q
        have hh : (∑ y ∈ U, hit p y*hit p y) = ((U.filter (p ∣ ·)).card : ℝ) := by
          rw [count_as_sum]; apply sum_congr rfl; intro y _; by_cases he : p ∣ y <;> simp [hit,he]
        rw [hh,if_pos rfl]; exact (multiple_count posp hU).trans (le_add_of_nonneg_right (by positivity))
      · have cp := (Nat.coprime_primes (hr p hp).1 (hr q hq).1).mpr e
        have hh : (∑ y ∈ U, hit p y*hit q y) = ((U.filter (p*q ∣ ·)).card : ℝ) := by
          rw [count_as_sum]; apply sum_congr rfl; intro y _
          by_cases h1 : p ∣ y <;> by_cases h2 : q ∣ y
          · simp [hit,h1,h2,cp.mul_dvd_of_dvd_of_dvd h1 h2]
          all_goals have hh : ¬ p*q ∣ y := fun hd => by
                      first | exact h1 ((dvd_mul_right _ _).trans hd) | exact h2 ((dvd_mul_left _ _).trans hd)
                    simp [hit,h1,h2,hh]
        rw [hh,if_neg e,zero_add]
        simpa only [Nat.cast_mul,div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_comm,mul_left_comm] using
          multiple_count (Nat.mul_pos posp posq) hU
    have hupper : (∑ y ∈ U, (f y)^2) ≤ (x:ℝ)*(A+A^2) := by
      calc _ = ∑ p ∈ R, ∑ q ∈ R, ∑ y ∈ U, hit p y*hit q y := by
                 simp only [f,sq,sum_mul,mul_sum]
                 rw [sum_comm (s := U) (t := R)]
                 apply sum_congr rfl; intro p _; rw [sum_comm]; simp only [mul_comm]
           _ ≤ ∑ p ∈ R, ∑ q ∈ R, ((if p=q then (x:ℝ)/p else 0)+(x:ℝ)*(p:ℝ)⁻¹*(q:ℝ)⁻¹) :=
                 sum_le_sum (fun p hp => sum_le_sum (fun q hq => hcross p hp q hq))
           _ = _ := by
                 simp only [sum_add_distrib,← mul_sum]
                 simp [A,sq,div_eq_mul_inv,← mul_sum,← sum_mul,mul_add,mul_assoc]
    have hcs := (sq_sum_le_card_mul_sum_sq (s := U) (f := f)).trans
      (mul_le_mul_of_nonneg_left hupper (by positivity))
    have hsq := pow_le_pow_left₀ (show (0:ℝ) ≤ x*A by positivity) hlower 2
    have hxR : (0:ℝ) < x := by exact_mod_cast hx
    have hcancel : (x:ℝ)*A ≤ 16*(U.card:ℝ)*(1+A) := by
      apply le_of_mul_le_mul_right (a := (x:ℝ)*A) _ (by positivity)
      nlinarith only [hsq,hcs]
    change (x:ℝ)*min 1 A ≤ 32*(U.card:ℝ)
    rcases le_total A 1 with ha | ha
    · rw [min_eq_right ha]; nlinarith only [hcancel,mul_le_mul_of_nonneg_left ha (show (0:ℝ) ≤ U.card by positivity)]
    · rw [min_eq_left ha,mul_one]
      apply le_of_mul_le_mul_right (a := A) _ hA
      nlinarith only [hcancel,mul_le_mul_of_nonneg_left ha (show (0:ℝ) ≤ U.card by positivity)]

  let rowOutputs (M p K : ℕ) := ((Icc 1 K).image (p*·)).filter (M.Coprime ·)

  have group_card {R V : Finset ℕ} {K : ℕ → ℕ} {x S M B : ℕ}
      (hx : 0 < x) (hR : R.Nonempty) (hM : 0 < M) (hs : S*M.totient ≤ M)
      (hv : ∀ y ∈ V, 0 < y)
      (hr : ∀ p ∈ R, p.Prime ∧ 8 ≤ K p ∧ x ≤ p*K p ∧ p*K p < 2*x ∧
        ∀ j, 0 < j → j ≤ K p → p*j ∈ V) :
      S*(R.biUnion (fun p => rowOutputs M p (B*(K p+1)))).card ≤ 128*B*(band V x).card + S*M.totient*R.card := by
    classical
    let Q := R.biUnion fun p => rowOutputs M p (B*(K p+1))
    let A : ℝ := ∑ p ∈ R, (p:ℝ)⁻¹
    have cov : Q ⊆ rough M (4*B*x) := by
      intro y hy
      obtain ⟨p,hp,hm⟩ := mem_biUnion.mp hy
      obtain ⟨hi,hcp⟩ := mem_filter.mp hm
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      have hs' := hr p hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hs'.1.pos (mem_Icc.mp hj).1,
        (Nat.mul_le_mul_left p (mem_Icc.mp hj).2).trans (by
          have hK := hs'.2.1
          have hh : p*(K p+1) ≤ 4*x := by nlinarith [hs'.2.2.2.1]
          nlinarith only [Nat.mul_le_mul_left B hh])⟩,hcp⟩
    have absbound := (Nat.mul_le_mul_left S (card_le_card cov)).trans (rough_card hM hs (4*B*x))
    have each (p : ℕ) : (rowOutputs M p (B*(K p+1))).card ≤ (rough M (B*(K p+1))).card := by
      have hc : rowOutputs M p (B*(K p+1)) ⊆ (rough M (B*(K p+1))).image (p*·) := by
        intro y hy; obtain ⟨hi,hcp⟩ := mem_filter.mp hy
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
        exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) hcp⟩,rfl⟩
      exact (card_le_card hc).trans card_image_le
    have cnt : S*Q.card ≤ (∑ p ∈ R, B*(K p+1)) + S*M.totient*R.card := by
      calc _ ≤ S*∑ p ∈ R, (rowOutputs M p (B*(K p+1))).card := Nat.mul_le_mul_left _ card_biUnion_le
           _ = ∑ p ∈ R, S*(rowOutputs M p (B*(K p+1))).card := mul_sum ..
           _ ≤ ∑ p ∈ R, (B*(K p+1)+S*M.totient) := sum_le_sum (fun p _ =>
             (Nat.mul_le_mul_left S (each p)).trans (rough_card hM hs (B*(K p+1))))
           _ = _ := by simp [sum_add_distrib,Nat.mul_comm]
    have len : (∑ p ∈ R, ((B:ℝ)*((K p:ℝ)+1))) ≤ 4*B*(x:ℝ)*A := by
      rw [show A = ∑ p ∈ R, (p:ℝ)⁻¹ by rfl,mul_sum]
      apply sum_le_sum; intro p hp
      rw [← div_eq_mul_inv,le_div_iff₀ (by exact_mod_cast (hr p hp).1.pos : (0:ℝ)<p)]
      have hk := (hr p hp).2.1
      have hh : p*(K p+1) ≤ 4*x := by nlinarith [(hr p hp).2.2.2.1]
      exact_mod_cast (by nlinarith only [Nat.mul_le_mul_left B hh] : B*(K p+1)*p ≤ 4*B*x)
    have hu : (S:ℝ)*Q.card ≤ 4*B*(x:ℝ)*min 1 A + (S:ℝ)*M.totient*R.card := by
      rcases le_total A 1 with ha | ha
      · rw [min_eq_right ha]
        have hcnt : (S:ℝ)*Q.card ≤ (∑ p ∈ R, ((B:ℝ)*((K p:ℝ)+1))) + (S:ℝ)*M.totient*R.card := by exact_mod_cast cnt
        linarith
      · rw [min_eq_left ha,mul_one]
        have hab : (S:ℝ)*Q.card ≤ 4*B*(x:ℝ)+(S:ℝ)*M.totient := by exact_mod_cast absbound
        have hc : (1:ℝ) ≤ R.card := by exact_mod_cast card_pos.mpr hR
        nlinarith only [hab,mul_le_mul_of_nonneg_left hc (show 0 ≤ (S:ℝ)*M.totient by positivity)]
    have bl := band_coverage hx hR hv hr
    change (x:ℝ)*min 1 A ≤ 32*(band V x).card at bl
    change S*Q.card ≤ _
    exact_mod_cast (by linarith only [mul_le_mul_of_nonneg_left bl (show 0 ≤ (B:ℝ) by positivity),hu] : (S:ℝ)*Q.card ≤ 128*B*((band V x).card:ℝ) + (S:ℝ)*M.totient*R.card)

  have rough_rows_bound {P V : Finset ℕ} {K : ℕ → ℕ} {S M B : ℕ}
      (hM : 0 < M) (hs : S*M.totient ≤ M) (hv : ∀ y ∈ V, 0 < y)
      (hp : ∀ p ∈ P, p.Prime) (row : ∀ p ∈ P, ∀ j, 0 < j → j ≤ K p → p*j ∈ V) :
      S*(P.biUnion (fun p => rowOutputs M p (B*(K p+1)))).card ≤ 128*B*V.card + S*(M.totient+8*B)*P.card := by
    classical
    let big := P.filter fun p => 8 ≤ K p
    let small := P \ big
    let size (p : ℕ) := Nat.log 2 (p*K p)
    let D := big.image size
    let R (d : ℕ) := big.filter fun p => size p = d
    let outputs (p : ℕ) := rowOutputs M p (B*(K p+1))
    have group (d : ℕ) (hd : d ∈ D) : S*((R d).biUnion outputs).card ≤
        128*B*(band V (2^d)).card + S*M.totient*(R d).card := by
      obtain ⟨p,hp',rfl⟩ := mem_image.mp hd
      apply group_card (B := B) (R := R (size p)) (x := 2^(size p)) (K := K) (pow_pos (by decide) _) ⟨p,mem_filter.mpr ⟨hp',rfl⟩⟩ hM hs hv
      intro q hq
      obtain ⟨hb,he⟩ := mem_filter.mp hq
      obtain ⟨hP,hk⟩ := mem_filter.mp hb
      have hpos : 0 < q*K q := Nat.mul_pos (hp q hP).pos (by omega)
      rw [← he]
      exact ⟨hp q hP,hk,Nat.pow_log_le_self 2 hpos.ne',by
        simpa only [size,pow_succ,Nat.mul_comm] using Nat.lt_pow_succ_log_self (b := 2) (by decide) (q*K q),row q hP⟩
    have fiber : (∑ d ∈ D, (R d).card) = big.card :=
      (card_eq_sum_card_fiberwise (fun _ h => mem_image_of_mem size h)).symm
    have bandDis (i j : ℕ) (hij : i < j) : Disjoint (band V (2^i)) (band V (2^j)) := by
      apply disjoint_left.mpr; intro y h1 h2
      have hi := (mem_filter.mp h1).2.2
      have hj := (mem_filter.mp h2).2.1
      have hx := Nat.pow_le_pow_right (n := 2) (by decide) (show i+1 ≤ j by omega)
      rw [pow_succ] at hx; omega
    have bd : (D : Set ℕ).PairwiseDisjoint (fun d => band V (2^d)) := by
      intro i _ j _ hij
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact bandDis i j hlt
      · exact (bandDis j i hlt).symm
    have bands : (∑ d ∈ D, (band V (2^d)).card) ≤ V.card := by
      rw [← card_biUnion bd]; apply card_le_card
      intro v hm; obtain ⟨d,_,hd⟩ := mem_biUnion.mp hm; exact (mem_filter.mp hd).1
    have cover : big.biUnion outputs ⊆ D.biUnion (fun d => (R d).biUnion outputs) := by
      intro v hv'; obtain ⟨p,hp',hm⟩ := mem_biUnion.mp hv'
      exact mem_biUnion.mpr ⟨size p,mem_image_of_mem size hp',mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp',rfl⟩,hm⟩⟩
    have upper : S*(big.biUnion outputs).card ≤ 128*B*V.card + S*M.totient*big.card := by
      calc _ ≤ S*∑ d ∈ D, ((R d).biUnion outputs).card := Nat.mul_le_mul_left _ ((card_le_card cover).trans card_biUnion_le)
           _ = ∑ d ∈ D, S*((R d).biUnion outputs).card := mul_sum ..
           _ ≤ _ := sum_le_sum group
           _ = 128*B*(∑ d ∈ D, (band V (2^d)).card) + S*M.totient*big.card := by rw [sum_add_distrib,← mul_sum,← mul_sum,fiber]
           _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ bands) _
    have shorts : (small.biUnion outputs).card ≤ small.card*(B*8) := by
      calc _ ≤ ∑ p ∈ small, (outputs p).card := card_biUnion_le
           _ ≤ ∑ _p ∈ small, B*8 := by
                 apply sum_le_sum; intro p hp'
                 have hk : K p < 8 := by by_contra! hh; exact (mem_sdiff.mp hp').2 (mem_filter.mpr ⟨(mem_sdiff.mp hp').1,hh⟩)
                 exact (card_filter_le ..).trans (card_image_le.trans (by simpa [Nat.card_Icc] using Nat.mul_le_mul_left B (show K p+1 ≤ 8 by omega)))
           _ = _ := by simp
    have allcov : P.biUnion outputs ⊆ big.biUnion outputs ∪ small.biUnion outputs := by
      intro v hv'; obtain ⟨p,ht,hv'⟩ := mem_biUnion.mp hv'
      by_cases hh : p ∈ big
      · exact mem_union_left _ (mem_biUnion.mpr ⟨p,hh,hv'⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_sdiff.mpr ⟨ht,hh⟩,hv'⟩)
    have all := Nat.mul_le_mul_left S ((card_le_card allcov).trans (card_union_le _ _))
    have hb := card_le_card (show big ⊆ P from filter_subset _ _)
    have hsm := card_le_card (show small ⊆ P from sdiff_subset)
    change S*(P.biUnion outputs).card ≤ _
    nlinarith only [all,upper,Nat.mul_le_mul_left S shorts,Nat.mul_le_mul_left (S*M.totient) hb,
      Nat.mul_le_mul_left (8*B*S) hsm]

  /- From here our argument uses the moving set of holes, at the same
     cutoff for positions and values. The one exceptional-set filter lets
     us make a succession of fixed choices without changing those cutoffs. -/

  let Sparse (l : Ultrafilter ℕ) (u : (ℕ → Finset ℕ)) : Prop :=
    ∀ k : ℕ, ∀ᶠ n in (l : Filter ℕ), k * (u n).card ≤ n


  have witness {l : Ultrafilter ℕ} {u : (ℕ → Finset ℕ)} (h : ¬ Sparse l u) :
      ∃ k : ℕ, ∀ᶠ n in (l : Filter ℕ), n < k * (u n).card := by
    unfold Sparse at h
    obtain ⟨k,hk⟩ := not_forall.mp h
    have hor : ∀ᶠ n in (l : Filter ℕ), k*(u n).card ≤ n ∨ n < k*(u n).card :=
      Eventually.of_forall fun _ => le_or_gt _ _
    exact ⟨k,(Ultrafilter.eventually_or.mp hor).resolve_left hk⟩

  have sparse_mono {l : Ultrafilter ℕ} {u v : (ℕ → Finset ℕ)} (h : Sparse l u)
      (hv : ∀ᶠ n in (l : Filter ℕ), (v n).card ≤ (u n).card) : Sparse l v := by
    intro k
    filter_upwards [h k,hv] with n hn hvn using (Nat.mul_le_mul_left k hvn).trans hn

  have sparse_sub {l : Ultrafilter ℕ} {u v : (ℕ → Finset ℕ)} (h : Sparse l u)
      (hv : ∀ n, v n ⊆ u n) : Sparse l v :=
    sparse_mono h (Eventually.of_forall fun n => card_le_card (hv n))

  have sparse_add {l : Ultrafilter ℕ} {u v w : (ℕ → Finset ℕ)} (h : Sparse l u) (g : Sparse l v)
      (hw : ∀ᶠ n in (l : Filter ℕ), (w n).card ≤ (u n).card + (v n).card) :
      Sparse l w := by
    intro k
    filter_upwards [h (2*k),g (2*k),hw] with n h1 h2 h3
    have ht := Nat.mul_le_mul_left k h3
    rw [mul_add] at ht
    rw [mul_assoc] at h1 h2
    omega

  have sparse_union {l : Ultrafilter ℕ} {u v : (ℕ → Finset ℕ)} (h : Sparse l u) (g : Sparse l v) :
      Sparse l (fun n => u n ∪ v n) :=
    sparse_add h g (Eventually.of_forall fun _ => card_union_le _ _)

  have sparse_fixed {l : Ultrafilter ℕ} {u : (ℕ → Finset ℕ)} (hl : (l : Filter ℕ) ≤ atTop) {C : ℕ} (h : ∀ n, (u n).card ≤ C) :
      Sparse l u := by
    intro k
    filter_upwards [(eventually_ge_atTop (k*C)).filter_mono hl] with n hn
    exact (Nat.mul_le_mul_left k (h n)).trans hn

  have sparse_eventually_nonempty {l : Ultrafilter ℕ} {u : (ℕ → Finset ℕ)} (h : ¬ Sparse l u) :
      ∀ᶠ n in (l : Filter ℕ), (u n).Nonempty := by
    obtain ⟨k,hk⟩ := witness h
    filter_upwards [hk] with n hn
    apply card_pos.mp
    by_contra! hzero
    simp [Nat.eq_zero_of_le_zero hzero] at hn

  have thin_many {l : Ultrafilter ℕ} (hl : (l : Filter ℕ) ≤ atTop) (s : Finset ℕ)
      (b : ℕ → (ℕ → Finset ℕ)) (hb : ∀ p ∈ s, Sparse l (b p)) :
      Sparse l (fun n => s.biUnion fun p => b p n) := by
    induction s using Finset.induction_on with
    | empty => exact sparse_fixed hl (C := 0) (by simp)
    | @insert p s hp ih =>
      simp only [biUnion_insert]
      exact sparse_union (hb p (mem_insert_self ..)) (ih fun q hq => hb q (mem_insert_of_mem hq))

  let multiples (u : (ℕ → Finset ℕ)) (d : ℕ) : (ℕ → Finset ℕ) :=
    fun n => (u n).filter (d ∣ ·)

  let Ordinary (u : (ℕ → Finset ℕ)) := ∀ n, u n ⊆ Icc 1 n

  have totient_mass (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime) (S : ℕ)
      (h : (∏ p ∈ F, p) < S * (∏ p ∈ F, p).totient) :
      (∑ p ∈ F, (p:ℝ)⁻¹) ≤ S := by
    let M := ∏ m ∈ F, m
    have hm : 0 < M := prod_pos fun p hp => (hF p hp).pos
    have sub : F ⊆ M.divisors := fun m hd => Nat.mem_divisors.mpr ⟨dvd_prod_of_mem id hd,hm.ne'⟩
    have point (m : ℕ) (hd : m ∈ F) : (M.totient : ℝ)*(m:ℝ)⁻¹ ≤ (M/m).totient := by
      have hh := totient_mul_le m (M/m)
      rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp (sub hd)).1] at hh
      rw [← div_eq_mul_inv,div_le_iff₀ (by exact_mod_cast (hF m hd).pos : (0:ℝ) < m)]
      exact_mod_cast (by simpa only [Nat.mul_comm] using hh : M.totient ≤ (M/m).totient*m)
    have htot : (∑ m ∈ F, (M/m).totient) ≤ M := by
      calc _ ≤ ∑ m ∈ M.divisors, (M/m).totient := sum_le_sum_of_subset_of_nonneg sub (by simp)
           _ = M := (Nat.sum_div_divisors M Nat.totient).trans (Nat.sum_totient M)
    have hsum : (M.totient:ℝ)*(∑ m ∈ F, (m:ℝ)⁻¹) ≤ M := by
      rw [mul_sum]
      exact (sum_le_sum point).trans (by exact_mod_cast htot)
    have hphi : (0:ℝ) < M.totient := by exact_mod_cast Nat.totient_pos.mpr hm
    have hr : (M:ℝ) < S*(M.totient:ℝ) := by exact_mod_cast h
    exact le_of_mul_le_mul_left (hsum.trans (by linarith : (M:ℝ) ≤ (M.totient:ℝ)*S)) hphi

  have big_mass (S : ℕ) : ∃ F : Finset ℕ, (∀ p ∈ F, p.Prime) ∧
      (S:ℝ) < ∑ p ∈ F, (p:ℝ)⁻¹ := by
    by_contra! h
    apply Nat.Primes.not_summable_one_div
    apply summable_of_sum_le (c := (S:ℝ)) (by intro i; positivity)
    intro F
    have all := h (F.image (fun p : Nat.Primes => (p:ℕ))) (by
      intro m hm
      obtain ⟨p,_,rfl⟩ := mem_image.mp hm
      exact p.property)
    rw [sum_image (fun (p : Nat.Primes) (_ : p ∈ F) (q : Nat.Primes) (_ : q ∈ F)
      (he : (p:ℕ) = (q:ℕ)) => Subtype.ext he)] at all
    simpa only [one_div] using all

  have modulus (S : ℕ) : ∃ M : ℕ, 0 < M ∧ S*M.totient ≤ M := by
    obtain ⟨F,hF,h⟩ := big_mass S
    refine ⟨∏ p ∈ F, p, prod_pos fun p hp => (hF p hp).pos, ?_⟩
    exact le_of_not_gt fun h' => h.not_ge (totient_mass F hF S h')

  have bad_mass {l : Ultrafilter ℕ} {u : (ℕ → Finset ℕ)} (hl : (l : Filter ℕ) ≤ atTop) (hu : Ordinary u)
      {k : ℕ} (hk : ∀ᶠ n in (l : Filter ℕ), n < k*(u n).card)
      (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime) (hb : ∀ p ∈ F, Sparse l (multiples u p)) :
      (∑ p ∈ F, (p:ℝ)⁻¹) ≤ ((2*k : ℕ):ℝ) := by
    apply totient_mass F hF
    let M := ∏ p ∈ F, p
    have hM : 0 < M := prod_pos fun p hp => (hF p hp).pos
    by_contra! h
    change 2*k*M.totient ≤ M at h
    have ht := thin_many hl F (multiples u) hb
    obtain ⟨n,hn,hs,hc⟩ := (hk.and ((ht (4*k)).and
      ((eventually_ge_atTop (4*k*M.totient)).filter_mono hl))).exists
    have sub : u n ⊆ rough M n ∪ F.biUnion (fun p => multiples u p n) := by
      intro v hv
      by_cases hcp : M.Coprime v
      · exact mem_union_left _ (mem_filter.mpr ⟨hu n hv,hcp⟩)
      obtain ⟨p,hp,hd,hv'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcp
      obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hd
      have e : p = q := (Nat.prime_dvd_prime_iff_eq hp (hF q hq)).mp hpq
      exact mem_union_right _ (mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨hv,e ▸ hv'⟩⟩)
    have hc' := Nat.mul_le_mul_left (4*k) ((card_le_card sub).trans (card_union_le _ _))
    have hr := rough_card hM h n
    rw [mul_add] at hc'
    simp only [Nat.mul_assoc] at hc' hs hr hc
    omega

  have common_prime {l : Ultrafilter ℕ} {u v : (ℕ → Finset ℕ)} (hl : (l : Filter ℕ) ≤ atTop) (hu : Ordinary u) (hv : Ordinary v)
      (hs : ¬ Sparse l u) (ht : ¬ Sparse l v) :
      ∃ p, p.Prime ∧ ¬ Sparse l (multiples u p) ∧ ¬ Sparse l (multiples v p) := by
    obtain ⟨k,hk⟩ := witness hs
    obtain ⟨j,hj⟩ := witness ht
    obtain ⟨F,hF,h⟩ := big_mass (2*k+2*j)
    by_contra! hbad
    let T := F.filter fun p => Sparse l (multiples u p)
    have st : T ⊆ F := filter_subset ..
    have hu' := bad_mass hl hu hk T (fun p hp => hF p (st hp))
      (fun p hp => (mem_filter.mp hp).2)
    have hv' := bad_mass hl hv hj (F \ T) (fun p hp => hF p (mem_sdiff.mp hp).1) (by
      intro p hp
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
      exact hbad p (hF p h1) (fun he => h2 (mem_filter.mpr ⟨h1,he⟩)))
    have he := sum_sdiff (f := fun m : ℕ => (m:ℝ)⁻¹) st
    rw [Nat.cast_add] at h
    linarith

  have sparse_factor {l : Ultrafilter ℕ} {u v : (ℕ → Finset ℕ)} (hs : Sparse l u) (k : ℕ)
      (h : ∀ n, (v n).card ≤ (u n).card*k) : Sparse l v := by
    intro b
    filter_upwards [hs (b*k)] with n hn
    exact (Nat.mul_le_mul_left b (h n)).trans (by simpa only [mul_assoc,mul_comm,mul_left_comm] using hn)

  have sparse_delete {l : Ultrafilter ℕ} {u v : (ℕ → Finset ℕ)} (h : Sparse l v) (hu : ¬ Sparse l u) :
      ¬ Sparse l (fun n => u n \ v n) := by
    intro hr
    apply hu
    exact sparse_sub (sparse_union hr h) fun n j hi => by
      by_cases he : j ∈ v n
      · exact mem_union_right _ he
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,he⟩)

  let inputs (a : ℕ → ℕ) (j : ℕ) : Finset ℕ :=
    (Ico 2 j).filter fun i => i + a i = j

  let rest (a : ℕ → ℕ) (d j : ℕ) : Finset ℕ :=
    (inputs a j).filter fun i => (a i).Coprime d


  have input_bound {a : ℕ → ℕ} {j i n : ℕ} (hm : i ∈ inputs a j) (hj : j ≤ n) :
      0 < i ∧ i ≤ n ∧ a i ≤ n := by
    simp only [inputs,mem_filter,mem_Ico] at hm
    omega

  have sum_inputs (a : ℕ → ℕ) {n : ℕ} {S : Finset ℕ} (h : S ⊆ Icc 1 n) :
      (∑ j ∈ S, (inputs a j).card) ≤ n := by
    have hd : (S : Set ℕ).PairwiseDisjoint (inputs a) := by
      intro i _ j _ hij
      apply disjoint_left.mpr
      intro x h1 h2
      exact hij ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [← card_biUnion hd]
    have sub : S.biUnion (inputs a) ⊆ Icc 1 n := by
      intro i hi
      obtain ⟨j,hj,hij⟩ := mem_biUnion.mp hi
      obtain ⟨h1,h2,_⟩ := input_bound hij (mem_Icc.mp (h hj)).2
      exact mem_Icc.mpr ⟨h1,h2⟩
    simpa [Nat.card_Icc] using card_le_card sub

  have trim_inputs {l : Ultrafilter ℕ} {u : (ℕ → Finset ℕ)} (a : ℕ → ℕ) (hu : Ordinary u) (h : ¬ Sparse l u) :
      ∃ k : ℕ, ∃ t : (ℕ → Finset ℕ), ¬ Sparse l t ∧ ∀ n, t n ⊆ u n ∧
        ∀ j ∈ t n, (inputs a j).card ≤ k := by
    obtain ⟨b,hb⟩ := witness h
    let t (n : ℕ) := (u n).filter fun j => (inputs a j).card ≤ 2*b
    refine ⟨2*b,t,?_,fun n => ⟨filter_subset ..,fun j hj => (mem_filter.mp hj).2⟩⟩
    intro hs
    obtain ⟨n,hn,ht⟩ := (hb.and (hs (2*b))).exists
    have hi : (u n \ t n).card*(2*b) ≤ n := by
      apply le_trans _ (sum_inputs a ((show u n \ t n ⊆ u n from sdiff_subset).trans (hu n)))
      rw [← Nat.nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro j hj
      obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
      exact le_of_not_gt fun hh => hj' (mem_filter.mpr ⟨hj,hh.le⟩)
    have he := card_sdiff_add_card_eq_card (show t n ⊆ u n from filter_subset ..)
    rw [mul_comm] at hi
    rw [← he,mul_add] at hn
    rw [mul_assoc] at hi ht
    omega

  let pulled (a : ℕ → ℕ) (d : ℕ) (u : (ℕ → Finset ℕ)) : (ℕ → Finset ℕ) :=
    fun n => ((u n).biUnion (rest a d)).image a

  have pulled_ord {a : ℕ → ℕ} {u : (ℕ → Finset ℕ)} (h : (a 1 = 1 ∧ a 2 = 2 ∧
        ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))) {d : ℕ} (hu : Ordinary u) :
      Ordinary (pulled a d u) := by
    intro n v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨j,hj,hij⟩ := mem_biUnion.mp hi
    obtain ⟨hi',_,hb⟩ := input_bound (mem_filter.mp hij).1 (mem_Icc.mp (hu n hj)).2
    exact mem_Icc.mpr ⟨pos_term h hi',hb⟩

  have pulled_many {a : ℕ → ℕ} {l : Ultrafilter ℕ} {u : (ℕ → Finset ℕ)} (h : (a 1 = 1 ∧ a 2 = 2 ∧
        ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))) {d : ℕ} (hu : ¬ Sparse l u)
      (ha : ∀ n j, j ∈ u n → (rest a d j).Nonempty) :
      ¬ Sparse l (pulled a d u) := by
    intro hs
    apply hu
    apply sparse_mono hs
    apply Eventually.of_forall
    intro n
    let V := (u n).biUnion (rest a d)
    have he : (pulled a d u n).card = V.card := by
      apply card_image_of_injOn
      apply (inj_terms h).mono
      intro i hi
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hi
      exact (input_bound (mem_filter.mp hj).1 le_rfl).1
    rw [he]
    apply card_le_card_of_surjOn (fun i => i + a i)
    intro j hj
    obtain ⟨i,hi⟩ := ha n j hj
    exact ⟨i,mem_biUnion.mpr ⟨j,hj,hi⟩,(mem_filter.mp (mem_filter.mp hi).1).2⟩

  have descend {l : Ultrafilter ℕ} {u : (ℕ → Finset ℕ)} (a : ℕ → ℕ) {d p k : ℕ} (hp : p.Prime)
      (hk : ∀ n j, j ∈ u n → (rest a d j).card ≤ k+1)
      (hs : ¬ Sparse l (multiples (pulled a d u) p)) :
      ∃ t : (ℕ → Finset ℕ), ¬ Sparse l t ∧ ∀ n, t n ⊆ u n ∧
        ∀ j ∈ t n, (rest a (d.lcm p) j).card ≤ k := by
    let t (n : ℕ) := (u n).filter fun j => ∃ i ∈ rest a d j, p ∣ a i
    refine ⟨t,?_,?_⟩
    · intro ht
      apply hs
      apply sparse_factor ht (k+1)
      intro n
      have sub : multiples (pulled a d u) p n ⊆ pulled a d t n := by
        intro x hx
        obtain ⟨hm,hx⟩ := mem_filter.mp hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
        obtain ⟨j,hj,hij⟩ := mem_biUnion.mp hi
        exact mem_image.mpr ⟨i,mem_biUnion.mpr
          ⟨j,mem_filter.mpr ⟨hj,i,hij,hx⟩,hij⟩,rfl⟩
      refine (card_le_card sub).trans (card_image_le.trans (card_biUnion_le.trans ?_))
      calc
        _ ≤ ∑ _j ∈ t n, (k+1) := sum_le_sum fun j hj => hk n j (mem_filter.mp hj).1
        _ = _ := by simp
    · intro n
      refine ⟨filter_subset ..,?_⟩
      intro j hj
      obtain ⟨hu,i,hi,hd⟩ := mem_filter.mp hj
      have sub : rest a (d.lcm p) j ⊂ rest a d j := by
        refine ⟨?_,fun hsub => ?_⟩
        · intro w hw
          obtain ⟨hw,hc⟩ := mem_filter.mp hw
          exact mem_filter.mpr ⟨hw,Nat.Coprime.coprime_dvd_right (Nat.dvd_lcm_left ..) hc⟩
        · have ho := (mem_filter.mp (hsub hi)).2
          exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hd,Nat.dvd_lcm_right ..⟩) ho
      exact Nat.le_of_lt_succ ((card_lt_card sub).trans_le (hk n j hu))

  let Covered (a : ℕ → ℕ) (d j : ℕ) : Prop :=
    ∀ i ∈ inputs a j, ¬ (a i).Coprime d

  have capture_core {a : ℕ → ℕ} {l : Ultrafilter ℕ} {u v : (ℕ → Finset ℕ)} (h : (a 1 = 1 ∧ a 2 = 2 ∧
        ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))) (hl : (l : Filter ℕ) ≤ atTop)
      (hv : Ordinary v) {k : ℕ} {d : ℕ}
      (hu : Ordinary u) (hs : ¬ Sparse l u) (hd : ¬ Sparse l (multiples v d))
      (hk : ∀ n j, j ∈ u n → (rest a d j).card ≤ k) :
      ∃ B, d ∣ B ∧ ¬ Sparse l (multiples v B) ∧
        ∃ t : (ℕ → Finset ℕ), ¬ Sparse l t ∧ ∀ n, t n ⊆ u n ∧ ∀ j ∈ t n, Covered a B j := by
    induction k generalizing d u with
    | zero =>
      refine ⟨d,dvd_refl d,hd,u,hs,fun n => ⟨Subset.rfl,?_⟩⟩
      intro j hj i hi hc
      exact (not_lt_of_ge (hk n j hj)) (card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,hc⟩⟩)
    | succ k ih =>
      let done : (ℕ → Finset ℕ) := fun n => (u n).filter (Covered a d)
      by_cases hz : Sparse l done
      · let r : (ℕ → Finset ℕ) := fun n => u n \ done n
        have rs : ¬ Sparse l r := sparse_delete hz hs
        have sub (n) : r n ⊆ u n := sdiff_subset
        have ro : Ordinary r := fun n => (sub n).trans (hu n)
        have hd' : Ordinary (multiples v d) := fun n => (filter_subset _ _).trans (hv n)
        have rp : ¬ Sparse l (pulled a d r) := pulled_many h rs (by
          intro n j hj
          have hn : ¬ Covered a d j := fun hh =>
            (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨sub n hj,hh⟩)
          unfold Covered at hn
          push Not at hn
          obtain ⟨i,hi,hc⟩ := hn
          exact ⟨i,mem_filter.mpr ⟨hi,hc⟩⟩)
        obtain ⟨p,hp,hm,hq⟩ := common_prime hl hd' (pulled_ord h ro) hd rp
        have hdp : ¬ Sparse l (multiples v (d.lcm p)) := by
          intro he
          apply hm
          apply sparse_sub he
          intro n m hmn
          obtain ⟨hi,hpm⟩ := mem_filter.mp hmn
          obtain ⟨ht,hdm⟩ := mem_filter.mp hi
          exact mem_filter.mpr ⟨ht,Nat.lcm_dvd hdm hpm⟩
        obtain ⟨t,ht,ht'⟩ := descend a hp (k := k) (fun n j hj => hk n j (sub n hj)) hq
        have stu (n) : t n ⊆ u n := (ht' n).1.trans (sub n)
        obtain ⟨B,hB,hb',w,hw,hw'⟩ := ih (fun n => (stu n).trans (hu n)) ht hdp
          (fun n => (ht' n).2)
        exact ⟨B,(Nat.dvd_lcm_left ..).trans hB,hb',w,hw,
          fun n => ⟨(hw' n).1.trans (stu n),(hw' n).2⟩⟩
      · exact ⟨d,dvd_refl d,hd,done,hz,fun n => ⟨filter_subset ..,fun _ hj => (mem_filter.mp hj).2⟩⟩

  have capture {a : ℕ → ℕ} {l : Ultrafilter ℕ} {u v : (ℕ → Finset ℕ)} (h : (a 1 = 1 ∧ a 2 = 2 ∧
        ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))) (hl : (l : Filter ℕ) ≤ atTop)
      (hv : Ordinary v) {d : ℕ} (hu : Ordinary u) (hs : ¬ Sparse l u)
      (hd : ¬ Sparse l (multiples v d)) :
      ∃ B, d ∣ B ∧ ¬ Sparse l (multiples v B) ∧
        ∃ t : (ℕ → Finset ℕ), ¬ Sparse l t ∧ ∀ n, t n ⊆ u n ∧ ∀ j ∈ t n, Covered a B j := by
    obtain ⟨k,w,hw,he⟩ := trim_inputs a hu hs
    obtain ⟨B,hB,hb,t,ht,hf⟩ := capture_core h hl hv (fun n => (he n).1.trans (hu n))
      hw hd (k := k) (fun n j hj => (card_filter_le ..).trans ((he n).2 _ hj))
    exact ⟨B,hB,hb,t,ht,fun n => ⟨(hf n).1.trans (he n).1,(hf n).2⟩⟩

  let high (a : ℕ → ℕ) : (ℕ → Finset ℕ) := fun n => (Icc 1 n).filter fun j => n < a j
  let hole (a : ℕ → ℕ) : (ℕ → Finset ℕ) := fun n => Icc 1 n \ prefixValues a n

  have high_ord (a : ℕ → ℕ) : Ordinary (high a) := fun _ => filter_subset ..
  have hole_ord (a : ℕ → ℕ) : Ordinary (hole a) := fun _ => sdiff_subset

  have high_large {a : ℕ → ℕ} (h : (a 1 = 1 ∧ a 2 = 2 ∧
        ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))) {j n : ℕ} (hj : j ∈ high a n) :
      3 ≤ j ∧ j ≤ n ∧ n < a j := by
    obtain ⟨hj,hv⟩ := mem_filter.mp hj
    obtain ⟨h0,h1⟩ := mem_Icc.mp hj
    refine ⟨?_,h1,hv⟩
    by_contra! h2
    interval_cases j
    · rw [h.1] at hv; omega
    · rw [h.2.1] at hv; omega

  have subset_image_card {a : ℕ → ℕ} (h : (a 1 = 1 ∧ a 2 = 2 ∧
        ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))) {n : ℕ} {S : Finset ℕ} (hs : S ⊆ Icc 1 n) :
      (S.image a).card = S.card :=
    card_image_of_injOn ((inj_terms h).mono (by intro i hi; exact (mem_Icc.mp (hs hi)).1))

  have holes_eq {a : ℕ → ℕ} (h : (a 1 = 1 ∧ a 2 = 2 ∧
        ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))) (n : ℕ) : (hole a n).card = (high a n).card := by
    have hc : (prefixValues a n).card = n := by
      unfold prefixValues
      rw [subset_image_card h (n := n) Subset.rfl]
      simp [Nat.card_Icc]
    have hid : (high a n).image a = prefixValues a n \ Icc 1 n := by
      ext x
      constructor
      · intro hx
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
        obtain ⟨hu,hv⟩ := mem_filter.mp hj
        exact mem_sdiff.mpr ⟨mem_image.mpr ⟨j,hu,rfl⟩,fun ht => hv.not_ge (mem_Icc.mp ht).2⟩
      · intro hx
        obtain ⟨hu,hv⟩ := mem_sdiff.mp hx
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
        exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,lt_of_not_ge
          (fun ht => hv (mem_Icc.mpr ⟨pos_term h (mem_Icc.mp hj).1,ht⟩))⟩,rfl⟩
    unfold hole
    rw [← subset_image_card h (high_ord a n),hid,card_sdiff,card_sdiff,inter_comm,hc]
    simp [Nat.card_Icc]

  have uses {a : ℕ → ℕ} (h : (a 1 = 1 ∧ a 2 = 2 ∧
        ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))) {j m n : ℕ} (hj : j ∈ high a n)
      (hp : 0 < m) (hm : m < a j) (hprev : ¬ (a (j-1)).Coprime m) (hdue : Covered a m j) :
      m ∈ prefixValues a n := by
    obtain ⟨ht,hjn,_⟩ := high_large h hj
    have shared (x : ℕ) (hx : ¬ x.Coprime m) : 1 < x.gcd m := by
      obtain ⟨r,hr,h1,h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hx
      exact gcd_gt_one_of_shared hr h1 h2 hp
    by_contra hn
    apply hm.not_ge
    apply (h.2.2 j ht).2
    refine ⟨hp,?_,shared _ hprev,?_⟩
    · intro i hi hij he
      exact hn (mem_image.mpr ⟨i,mem_Icc.mpr ⟨hi,hij.le.trans hjn⟩,he⟩)
    · intro i hi hij he
      exact shared _ (hdue i (mem_filter.mpr ⟨mem_Ico.mpr ⟨hi,hij⟩,he⟩))

  have covered_up {a : ℕ → ℕ} {B m j : ℕ} (h : Covered a B j) (hB : B ∣ m) : Covered a m j :=
    fun i hi hc => h i hi (Nat.Coprime.coprime_dvd_right hB hc)

  let afterFactor (a : ℕ → ℕ) (p : ℕ) : (ℕ → Finset ℕ) := fun n =>
    (high a n).filter fun j => p ∣ a (j-1)

  have no_factor {a : ℕ → ℕ} {l : Ultrafilter ℕ} (h : (a 1 = 1 ∧ a 2 = 2 ∧
        ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))) (hl : (l : Filter ℕ) ≤ atTop) {p : ℕ}
      (hp : p.Prime) (hm : ¬ Sparse l (multiples (hole a) p)) :
      Sparse l (afterFactor a p) := by
    by_contra hs
    have ho : Ordinary (afterFactor a p) := fun n => (filter_subset _ _).trans (high_ord a n)
    obtain ⟨B,hB,hb,t,ht,hf⟩ := capture h hl (hole_ord a) ho hs hm
    obtain ⟨n,⟨j,hj⟩,⟨m,hmm⟩⟩ := ((sparse_eventually_nonempty ht).and
      (sparse_eventually_nonempty hb)).exists
    obtain ⟨hi,hpj⟩ := mem_filter.mp ((hf n).1 hj)
    obtain ⟨hmn,hBm⟩ := mem_filter.mp hmm
    obtain ⟨hn,hnot⟩ := mem_sdiff.mp hmn
    obtain ⟨hm0,hmn⟩ := mem_Icc.mp hn
    exact hnot (uses h hi hm0 (hmn.trans_lt (high_large h hi).2.2)
      (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpj,hB.trans hBm⟩) (covered_up ((hf n).2 j hj) hBm))

  let starts (a : ℕ → ℕ) : (ℕ → Finset ℕ) :=
    fun n => (high a n).filter fun j => a (j-1) ≤ n

  have sparse_starts {a : ℕ → ℕ} {l : Ultrafilter ℕ} (h : (a 1 = 1 ∧ a 2 = 2 ∧
        ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))) (hl : (l : Filter ℕ) ≤ atTop)
      (hh : ¬ Sparse l (hole a)) : Sparse l (starts a) := by
    let f (j : ℕ) := a (j-1)
    let r : (ℕ → Finset ℕ) := fun n => (starts a n).image f
    have ro : Ordinary r := by
      intro n x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      obtain ⟨hi,hb⟩ := mem_filter.mp hj
      have := (high_large h hi).1
      exact mem_Icc.mpr ⟨pos_term h (by omega : 0 < j-1),hb⟩
    have inj (n) : Set.InjOn f (↑(starts a n)) := by
      intro i hi j hj he
      have hi' := (high_large h (mem_filter.mp hi).1).1
      have hj' := (high_large h (mem_filter.mp hj).1).1
      have he' : i-1 = j-1 := inj_terms h (show 0 < i-1 by omega) (show 0 < j-1 by omega) he
      omega
    by_contra ht
    have hs : ¬ Sparse l r := fun hs => ht (sparse_mono hs (Eventually.of_forall fun n =>
      (card_image_of_injOn (inj n)).ge))
    obtain ⟨p,hp,hm,hu⟩ := common_prime hl (hole_ord a) ro hh hs
    apply hu
    apply sparse_mono (no_factor h hl hp hm)
    apply Eventually.of_forall
    intro n
    apply le_trans _ (card_image_le (s := afterFactor a p n) (f := f))
    apply card_le_card
    intro x hx
    obtain ⟨hv,hd⟩ := mem_filter.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨(mem_filter.mp hj).1,hd⟩,rfl⟩

  let highWith (a : ℕ → ℕ) (p : ℕ) : (ℕ → Finset ℕ) :=
    fun n => (high a n).filter fun j => p ∣ a j

  have shift_sparse {a : ℕ → ℕ} {l : Ultrafilter ℕ} (h : (a 1 = 1 ∧ a 2 = 2 ∧
        ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))) (hs : Sparse l (starts a)) {p : ℕ}
      (ht : Sparse l (afterFactor a p)) : Sparse l (highWith a p) := by
    apply sparse_add hs ht
    apply Eventually.of_forall
    intro n
    let P := (high a n).image fun j => j-1
    have hP : P.card = (high a n).card := by
      apply card_image_of_injOn
      intro i hi j hj he
      have h1 := (high_large h hi).1
      have h2 := (high_large h hj).1
      dsimp at he
      omega
    have hb : (high a n \ P).card ≤ (starts a n).card := by
      have he : (high a n \ P).card = (P \ high a n).card := by
        rw [card_sdiff,card_sdiff,hP,inter_comm]
      rw [he]
      apply le_trans _ (card_image_le (s := starts a n) (f := fun j => j-1))
      apply card_le_card
      intro x hx
      obtain ⟨hv,hd⟩ := mem_sdiff.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      obtain ⟨ht,hjn,_⟩ := high_large h hj
      refine mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,le_of_not_gt (fun hm => hd ?_)⟩,rfl⟩
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hm⟩
    have sub : highWith a p n ⊆ (high a n \ P) ∪
        (afterFactor a p n).image (fun j => j-1) := by
      intro i hi
      obtain ⟨hi,hdi⟩ := mem_filter.mp hi
      by_cases hm : i ∈ P
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
        exact mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,hdi⟩,rfl⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,hm⟩)
    exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add hb card_image_le))

  have one_multiple (u : (ℕ → Finset ℕ)) : multiples u 1 = u := by
    ext n x
    simp [multiples]

  have good_high {a : ℕ → ℕ} {l : Ultrafilter ℕ} (h : (a 1 = 1 ∧ a 2 = 2 ∧
        ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))) (hl : (l : Filter ℕ) ≤ atTop)
      (hh : ¬ Sparse l (hole a)) : ∃ p, p.Prime ∧ Sparse l (highWith a p) := by
    obtain ⟨p,hp,hm,_⟩ := common_prime hl (hole_ord a) (hole_ord a) hh hh
    exact ⟨p,hp,shift_sparse h (sparse_starts h hl hh) (no_factor h hl hp hm)⟩

  have forced {a : ℕ → ℕ} (h : (a 1 = 1 ∧ a 2 = 2 ∧
        ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))) {j n p B m : ℕ} (hj : j ∈ high a n)
      (hp : p.Prime) (hd : p ∣ a (j-1)) (hb : Covered a B j)
      (hm : 0 < m) (hm' : m ≤ a j) (hpm : p ∣ m) (hbm : B ∣ m) :
      m ∈ prefixValues a n := by
    rcases hm'.eq_or_lt with he|hlt
    · exact mem_image.mpr ⟨j,high_ord a n hj,he.symm⟩
    exact uses h hj hm hlt (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hd,hpm⟩) (covered_up hb hbm)

  have modulus_pos {l : Ultrafilter ℕ} {v : (ℕ → Finset ℕ)} {B : ℕ} (hv : Ordinary v) (hs : ¬ Sparse l (multiples v B)) :
      0 < B := by
    obtain ⟨n,m,hm⟩ := (sparse_eventually_nonempty hs).exists
    obtain ⟨ht,hd⟩ := mem_filter.mp hm
    exact Nat.pos_of_dvd_of_pos hd (mem_Icc.mp (hv n ht)).1

  have grid_count {a : ℕ → ℕ} (h : (a 1 = 1 ∧ a 2 = 2 ∧
        ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))) {n q d : ℕ} (hd : 0 < d) (hq : q ∣ d)
      {t : Finset ℕ} (ht : t ⊆ high a n)
      (hf : ∀ j ∈ t, ∀ m, 0 < m → m ≤ a j → d ∣ m → m ∈ prefixValues a n) :
      t.card ≤ ((highWith a q n).card+1)*d := by
    by_cases hn : t.Nonempty
    · obtain ⟨j,hj,hmax⟩ := exists_max_image t a hn
      have hh : t.card ≤ a j - n := by
        have sub : t.image a ⊆ Ioc n (a j) := by
          intro x hx
          obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
          exact mem_Ioc.mpr ⟨(mem_filter.mp (ht hi)).2,hmax i hi⟩
        simpa only [subset_image_card h (ht.trans (high_ord a n)),Nat.card_Ioc] using card_le_card sub
      have lim : t.card/d ≤ (highWith a q n).card := by
        let g (i : ℕ) := (n/d+i)*d
        have hb : (Icc 1 (t.card/d)).card ≤ ((highWith a q n).image a).card := by
          apply card_le_card_of_injOn g
          · intro i hi
            obtain ⟨hl,hu⟩ := mem_Icc.mp hi
            have hg : n < g i := (Nat.lt_div_mul_add hd).trans_le (by
              dsimp [g]; rw [add_mul]; exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_right d hl) _)
            have hu' : g i ≤ a j := by
              have he := (mem_filter.mp (ht hj)).2
              dsimp [g]; rw [add_mul]
              have h1 := (Nat.mul_le_mul_right d hu).trans (Nat.div_mul_le_self t.card d)
              have h2 := Nat.div_mul_le_self n d
              omega
            have hdg : d ∣ g i := dvd_mul_left d _
            obtain ⟨k,hk,hv⟩ := mem_image.mp (hf j hj (g i) (by omega) hu' hdg)
            exact mem_image.mpr ⟨k,mem_filter.mpr
              ⟨mem_filter.mpr ⟨hk,by rwa [hv]⟩,by rw [hv]; exact hq.trans hdg⟩,hv⟩
          · intro i _ k _ he
            exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_right hd he)
        simpa [Nat.card_Icc] using hb.trans card_image_le
      exact (Nat.lt_mul_div_succ t.card hd).le.trans (by
        rw [mul_comm]
        exact Nat.mul_le_mul_right d (Nat.add_le_add_right lim 1))
    · simp [not_nonempty_iff_eq_empty.mp hn]

  have every_factor {a : ℕ → ℕ} {l : Ultrafilter ℕ} (h : (a 1 = 1 ∧ a 2 = 2 ∧
        ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))) (hl : (l : Filter ℕ) ≤ atTop)
      (hh : ¬ Sparse l (hole a)) {p : ℕ} (hp : p.Prime) :
      Sparse l (afterFactor a p) := by
    by_contra ht
    have hu : Ordinary (afterFactor a p) := fun n => (filter_subset _ _).trans (high_ord a n)
    obtain ⟨B,_,hb,t,hs,hw⟩ := capture h hl (hole_ord a) hu ht (d := 1) (by rwa [one_multiple])
    obtain ⟨q,hq,hq'⟩ := good_high h hl hh
    have hB := modulus_pos (hole_ord a) hb
    let d := p*B*q
    have hd : 0 < d := Nat.mul_pos (Nat.mul_pos hp.pos hB) hq.pos
    have h1 : Sparse l (fun _ => {0}) := sparse_fixed hl (C := 1) (by simp)
    have he : Sparse l (fun n => insert 0 (highWith a q n)) := by
      simpa using sparse_union h1 hq'
    apply hs
    apply sparse_factor he d
    intro n
    have hz : 0 ∉ highWith a q n := by simp [highWith,high]
    rw [card_insert_of_notMem hz]
    apply grid_count h hd (dvd_mul_left q _) ((hw n).1.trans (filter_subset _ _))
    intro j hj m hm hle hdm
    obtain ⟨hj',hdiv⟩ := mem_filter.mp ((hw n).1 hj)
    exact forced h hj' hp hdiv ((hw n).2 j hj) hm hle
      ((dvd_mul_of_dvd_left (dvd_mul_right p B) q).trans hdm)
      ((dvd_mul_of_dvd_left (dvd_mul_left B p) q).trans hdm)

  /- The selected multiples have a whole factor B. Divide it out before
      applying the band count. The joint output bound needs dilated rows. -/
  let divided (a : ℕ → ℕ) (B N : ℕ) : Finset ℕ :=
    ((prefixValues a N).image (· / B)).filter (0 < ·)

  -- Row endpoints and the first part of the proof are adapted from
  -- @Takagi-Keen, A365259RangeDensity.lean, lines 864-906, cited above.
  let lengths (V : Finset ℕ) (p : ℕ) :=
    (range (V.card+1)).filter fun k => ∀ j, 0 < j → j ≤ k → p*j ∈ V

  have lengths_ne (V : Finset ℕ) (p : ℕ) : (lengths V p).Nonempty := by
    classical
    exact ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),by intro j hj h0; omega⟩⟩

  let Krow (V : Finset ℕ) (p : ℕ) := (lengths V p).max' (lengths_ne V p)

  have row_full (V : Finset ℕ) (p : ℕ) : ∀ j, 0 < j → j ≤ Krow V p → p*j ∈ V := by
    classical
    exact (mem_filter.mp (max'_mem (lengths V p) (lengths_ne V p))).2


  have in_row {a : ℕ → ℕ} (h : (a 1 = 1 ∧ a 2 = 2 ∧
        ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))) {M n N B : ℕ}
      (hj : n ∈ high a N) (hB : 0 < B) (ok : Covered a B n)
      (cop : M.Coprime (a n)) :
      a n ∈ (Nat.primesLE N).biUnion fun p => rowOutputs M p (B*(Krow (divided a B N) p+1)) := by
    obtain ⟨hn,hnN,_⟩ := high_large h hj
    have hel : Eligible a n (a n) := (h.2.2 n hn).1
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (n := (a (n-1)).gcd (a n)) (by have := hel.2.2.1; omega)
    have hprev := hd.trans (Nat.gcd_dvd_left _ _)
    have hdiv := hd.trans (Nat.gcd_dvd_right _ _)
    have hpN : p ≤ N := by
      by_cases hb : 2 < p
      · exact (prime_le_index h (by omega : 0 < n) hp hb hdiv).trans hnN
      · omega
    obtain ⟨k,hk⟩ := hdiv
    have hkp : 0 < k := Nat.pos_of_mul_pos_left (show 0 < p*k from hk ▸ hel.1)
    let V := divided a B N
    have row (j : ℕ) (ht : 0 < j) (hjk : j ≤ k/B) : p*j ∈ V := by
      have le : p*j*B ≤ a n := by
        rw [hk,mul_assoc]
        exact Nat.mul_le_mul_left p ((Nat.le_div_iff_mul_le hB).mp hjk)
      have hm := Nat.mul_pos hp.pos ht
      have use := forced h hj hp hprev ok (Nat.mul_pos hm hB) le
        (dvd_mul_of_dvd_left (dvd_mul_right ..) B) (dvd_mul_left ..)
      exact mem_filter.mpr ⟨mem_image.mpr ⟨_,use,Nat.mul_div_cancel _ hB⟩,hm⟩
    have size : (Icc 1 (k/B)).card ≤ V.card := by
      apply card_le_card_of_injOn (p*·)
      · intro j hd; exact row j (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
      · intro i _ j _ hh; exact Nat.eq_of_mul_eq_mul_left hp.pos hh
    have ksize : k/B ≤ V.card := by simpa [Nat.card_Icc] using size
    have kle : k/B ≤ Krow V p := le_max' (lengths V p) (k/B)
      (mem_filter.mpr ⟨mem_range.mpr (by omega),row⟩)
    have kl : k ≤ B*(Krow V p+1) :=
      (Nat.lt_mul_div_succ k hB).le.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right kle 1))
    exact mem_biUnion.mpr ⟨p,Nat.mem_primesLE.mpr ⟨hpN,hp⟩,
      mem_filter.mpr ⟨mem_image.mpr ⟨k,mem_Icc.mpr ⟨hkp,kl⟩,hk.symm⟩,cop⟩⟩

  have rough_bound {a : ℕ → ℕ} (h : (a 1 = 1 ∧ a 2 = 2 ∧
        ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))) {B S M N : ℕ} (hB : 0 < B) (hM : 0 < M)
      (hs : S*M.totient ≤ M) {t : Finset ℕ} (ht : t ⊆ high a N)
      (hw : ∀ j ∈ t, Covered a B j ∧ M.Coprime (a j)) :
      S*t.card ≤ 128*B*N + S*(M.totient+8*B)*Nat.primeCounting (64*N) := by
    have hV : (divided a B N).card ≤ N :=
      (card_filter_le ..).trans (card_image_le.trans (prefix_card _ _))
    have sub : t.image a ⊆ (Nat.primesLE (64*N)).biUnion fun p =>
        rowOutputs M p (B*(Krow (divided a B N) p+1)) := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      obtain ⟨p,hp,hm⟩ := mem_biUnion.mp (in_row h (ht hj) hB (hw j hj).1 (hw j hj).2)
      obtain ⟨hp1,hp2⟩ := Nat.mem_primesLE.mp hp
      exact mem_biUnion.mpr ⟨p,Nat.mem_primesLE.mpr ⟨by omega,hp2⟩,hm⟩
    have hv : ∀ y ∈ divided a B N, 0 < y := fun _ hy => (mem_filter.mp hy).2
    have hc := (Nat.mul_le_mul_left S (card_le_card sub)).trans
      (rough_rows_bound (B := B) hM hs hv (fun _ hp => (Nat.mem_primesLE.mp hp).2)
        (fun p _ => row_full (divided a B N) p))
    rw [subset_image_card h (ht.trans (high_ord a N)),Nat.primesLE_card_eq_primeCounting] at hc
    exact hc.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hV) _)

  have sparse_covered {a : ℕ → ℕ} {l : Ultrafilter ℕ} {u : (ℕ → Finset ℕ)} (h : (a 1 = 1 ∧ a 2 = 2 ∧
        ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))) (hl : (l : Filter ℕ) ≤ atTop)
      (hh : ¬ Sparse l (hole a)) {B : ℕ} (hB : 0 < B)
      (hw : ∀ n, u n ⊆ high a n ∧ ∀ j ∈ u n, Covered a B j) : Sparse l u := by
    intro k
    let S := (128*B)*(4*k)
    obtain ⟨M,hM,hs⟩ := modulus S
    let bad : (ℕ → Finset ℕ) := fun n => M.primeFactors.biUnion fun p => highWith a p n
    have hb : Sparse l bad := thin_many hl M.primeFactors (highWith a) fun _ hp =>
      shift_sparse h (sparse_starts h hl hh) (every_factor h hl hh (Nat.mem_primeFactors.mp hp).1)
    obtain ⟨K,hK⟩ := few_primes (S*(M.totient+8*B))
    filter_upwards [hb (2*k),(eventually_ge_atTop K).filter_mono hl] with n hn hn'
    let t := u n \ bad n
    have sub : t ⊆ high a n := (show t ⊆ u n from sdiff_subset).trans (hw n).1
    have ht : ∀ j ∈ t, Covered a B j ∧ M.Coprime (a j) := by
      intro j hj
      refine ⟨(hw n).2 j (mem_sdiff.mp hj).1,?_⟩
      by_contra he
      obtain ⟨p,hp,hd,hd'⟩ := Nat.Prime.not_coprime_iff_dvd.mp he
      exact (mem_sdiff.mp hj).2 (mem_biUnion.mpr ⟨p,Nat.mem_primeFactors.mpr
        ⟨hp,hd,hM.ne'⟩,mem_filter.mpr ⟨sub hj,hd'⟩⟩)
    have he := (rough_bound h hB hM hs sub ht).trans (Nat.add_le_add_left (hK n hn') _)
    have hsmall : 2*k*t.card ≤ n := by
      have hc : n ≤ 128*B*n := by nlinarith
      apply le_of_mul_le_mul_left _ (show 0 < 128*B by positivity)
      dsimp [S] at he
      nlinarith only [he,hc]
    have sub' : u n ⊆ t ∪ bad n := by
      intro j hj
      by_cases hz : j ∈ bad n
      · exact mem_union_right _ hz
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hj,hz⟩)
    have key := Nat.mul_le_mul_left k ((card_le_card sub').trans (card_union_le ..))
    rw [mul_add] at key
    rw [mul_assoc] at hsmall hn
    omega

  have along {a : ℕ → ℕ} {l : Ultrafilter ℕ} (h : (a 1 = 1 ∧ a 2 = 2 ∧
        ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))) (hl : (l : Filter ℕ) ≤ atTop) : Sparse l (hole a) := by
    by_contra hh
    have hs : ¬ Sparse l (high a) := fun hs =>
      hh (sparse_mono hs (Eventually.of_forall fun n => (holes_eq h n).le))
    obtain ⟨B,_,hb,t,ht,hw⟩ := capture h hl (hole_ord a) (high_ord a) hs (d := 1)
      (by rwa [one_multiple])
    exact ht (sparse_covered h hl hh (modulus_pos (hole_ord a) hb) hw)

  /- Diagonal density one. At position N itself, fewer than any fixed
      positive proportion of the first N values are still outstanding. -/

  change ∀ᶠ n in atTop, k*(hole a n).card ≤ n
  by_contra hn
  let r := (atTop : Filter ℕ) ⊓ principal {n | ¬ k*(hole a n).card ≤ n}
  have : r.NeBot := frequently_iff_neBot.mp (not_eventually.mp hn)
  have ht : (Ultrafilter.of r : Filter ℕ) ≤ atTop := (Ultrafilter.of_le r).trans inf_le_left
  have hc : ∀ᶠ n in (Ultrafilter.of r : Filter ℕ), ¬ k*(hole a n).card ≤ n :=
    ((show ∀ᶠ n in principal {n | ¬ k*(hole a n).card ≤ n}, ¬ k*(hole a n).card ≤ n from
      eventually_principal.mpr fun _ h' => h').filter_mono ((Ultrafilter.of_le r).trans inf_le_right))
  obtain ⟨_,hno,hy⟩ := (hc.and (along h ht k)).exists
  exact hno hy

/-- Along arbitrarily large prefixes, a positive fraction of sources
    coprime to 3 repeat an already used deadline of such a source. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, (a 1 = 1 ∧ a 2 = 2 ∧
      ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n)) →
    ∃ k : ℕ, ∀ b : ℕ, ∃ n : ℕ, b ≤ n ∧
      let F := (Icc 2 n).filter fun i => ¬ 3 ∣ a i
      n ≤ k*(F.card - (F.image fun i => i + a i - 1).card)

/-- For every larger prime a two-term correlation stays strictly below
    2/p along some unbounded sequence of cutoffs. All sources are counted,
    even if divisible by p or sharing a deadline. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, (a 1 = 1 ∧ a 2 = 2 ∧
      ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n)) →
    ∀ p : ℕ, p.Prime → 5 ≤ p →
    ∃ k : ℕ, ∀ b : ℕ, ∃ n : ℕ, b ≤ n ∧
      let F := (Icc 2 n).filter fun i => i + a i - 1 ≤ 2*n ∧ p ∣ a (i + a i - 1)
      k*p*F.card+n ≤ 2*k*n

open Finset Filter

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 4096 in
theorem consequences :
  (∀ a : ℕ → ℕ, (a 1 = 1 ∧ a 2 = 2 ∧
      ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n)) →
    (∀ m, 0 < m → 2 ∣ m → ∃ i, 0 < i ∧ a i = m) ∧
    ∀ k : ℕ, ∀ᶠ n in atTop,
      k*n ≤ 2*k*((Icc 2 (2*n)).filter fun j => 2 ∣ a j ∧
        ∀ i ∈ (Ico 2 (j+1)).filter (fun i => i + a i = j+1), 2 ∣ a i).card + n) ∧
  (H1 → H2 → OMA.R_oeis_a365259_R2.H2) := by
  let prefixValues (a : ℕ → ℕ) (N : ℕ) := (Icc 1 N).image a

  let inputs (a : ℕ → ℕ) (j : ℕ) : Finset ℕ :=
    (Ico 2 j).filter fun i => i + a i = j

  let high (a : ℕ → ℕ) : (ℕ → Finset ℕ) := fun n => (Icc 1 n).filter fun j => n < a j
  let hole (a : ℕ → ℕ) : (ℕ → Finset ℕ) := fun n => Icc 1 n \ prefixValues a n

  have high_ord (a : ℕ → ℕ) (n : ℕ) : high a n ⊆ Icc 1 n := filter_subset ..

  have subset_image_card {a : ℕ → ℕ} (h : (a 1 = 1 ∧ a 2 = 2 ∧
        ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))) {n : ℕ} {S : Finset ℕ} (hs : S ⊆ Icc 1 n) :
      (S.image a).card = S.card :=
    card_image_of_injOn ((inj_terms h).mono (by intro i hi; exact (mem_Icc.mp (hs hi)).1))

  have holes_eq {a : ℕ → ℕ} (h : (a 1 = 1 ∧ a 2 = 2 ∧
        ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))) (n : ℕ) : (hole a n).card = (high a n).card := by
    have hc : (prefixValues a n).card = n := by
      unfold prefixValues
      rw [subset_image_card h (n := n) Subset.rfl]
      simp [Nat.card_Icc]
    have hid : (high a n).image a = prefixValues a n \ Icc 1 n := by
      ext x
      constructor
      · intro hx
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
        obtain ⟨hu,hv⟩ := mem_filter.mp hj
        exact mem_sdiff.mpr ⟨mem_image.mpr ⟨j,hu,rfl⟩,fun ht => hv.not_ge (mem_Icc.mp ht).2⟩
      · intro hx
        obtain ⟨hu,hv⟩ := mem_sdiff.mp hx
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
        exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,lt_of_not_ge
          (fun ht => hv (mem_Icc.mpr ⟨pos_term h (mem_Icc.mp hj).1,ht⟩))⟩,rfl⟩
    unfold hole
    rw [← subset_image_card h (high_ord a n),hid,card_sdiff,card_sdiff,inter_comm,hc]
    simp [Nat.card_Icc]

  /- In the following counts the delayed edge from i points at slot
     i+a(i). It can obstruct the prime p only if p does not divide a(i).
     We index that edge by the slot immediately preceding its destination. -/

  let predSlot (a : ℕ → ℕ) (i : ℕ) : ℕ := i+a i-1

  let freeSources (a : ℕ → ℕ) (p n : ℕ) : Finset ℕ :=
    (Icc 2 n).filter fun i => ¬ p ∣ a i

  let strikes (a : ℕ → ℕ) (p n : ℕ) : Finset ℕ :=
    ((freeSources a p n).image (predSlot a)).filter fun j => p ∣ a j

  let clean (a : ℕ → ℕ) (p n : ℕ) : Finset ℕ :=
    (Icc 2 (2*n)).filter fun j => p ∣ a j ∧ ∀ i ∈ inputs a (j+1), p ∣ a i

  let carriers (a : ℕ → ℕ) (p n : ℕ) : Finset ℕ :=
    (Icc 1 n).filter fun i => p ∣ a i

  have interval_multiples (p n : ℕ) : ((Icc 1 n).filter (p ∣ ·)).card = n/p := by
    rw [← Nat.card_multiples']
    congr 1
    ext i
    simp only [mem_filter,mem_Icc,mem_range]
    omega

  have carriers_lower (a : ℕ → ℕ) (p n : ℕ) :
      n/p ≤ (carriers a p n).card + (hole a n).card := by
    have sub : (Icc 1 n).filter (p ∣ ·) ⊆ (carriers a p n).image a ∪ hole a n := by
      intro x hx
      obtain ⟨hx,hd⟩ := mem_filter.mp hx
      by_cases hm : x ∈ prefixValues a n
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
        exact mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hd⟩,rfl⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,hm⟩)
    rw [← interval_multiples]
    exact (card_le_card sub).trans
      ((card_union_le ..).trans (Nat.add_le_add_right card_image_le _))

  have free_upper (a : ℕ → ℕ) (p n : ℕ) :
      (freeSources a p n).card+n/p ≤ n+(hole a n).card := by
    have hh : freeSources a p n ∪ carriers a p n ⊆ Icc 1 n := by
      intro i hi
      rcases mem_union.mp hi with hl|hr
      · obtain ⟨hi,hj⟩ := mem_Icc.mp (mem_filter.mp hl).1
        exact mem_Icc.mpr ⟨by omega,hj⟩
      · exact (mem_filter.mp hr).1
    have dis : Disjoint (freeSources a p n) (carriers a p n) :=
      disjoint_left.mpr fun _ h1 h2 => (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have he := card_le_card hh
    rw [card_union_of_disjoint dis,Nat.card_Icc] at he
    have hm := carriers_lower a p n
    omega

  let late (a : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
    (Ioc n (2*n+1)).filter fun i => a i ≤ n

  have late_bound {a : ℕ → ℕ} (h : (a 1 = 1 ∧ a 2 = 2 ∧
        ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))) (n : ℕ) : (late a n).card ≤ (hole a n).card := by
    apply card_le_card_of_injOn a
    · intro i hi
      obtain ⟨hi,hv⟩ := mem_filter.mp hi
      obtain ⟨hn,_⟩ := mem_Ioc.mp hi
      have ip : 0 < i := by omega
      refine mem_sdiff.mpr ⟨mem_Icc.mpr ⟨pos_term h ip,hv⟩,?_⟩
      intro he
      obtain ⟨j,hj,hij⟩ := mem_image.mp he
      exact hn.not_ge ((inj_terms h (mem_Icc.mp hj).1 ip hij) ▸ (mem_Icc.mp hj).2)
    · apply (inj_terms h).mono
      intro i hi
      exact (Nat.zero_le n).trans_lt (mem_Ioc.mp (mem_filter.mp hi).1).1

  have clean_lower {a : ℕ → ℕ} (h : (a 1 = 1 ∧ a 2 = 2 ∧
        ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))) {p : ℕ} (hp : p.Prime) (n : ℕ) :
      2*n/p ≤ (clean a p n).card + (strikes a p n).card +
        (hole a n).card + (hole a (2*n)).card := by
    have sub : carriers a p (2*n) ⊆ clean a p n ∪ strikes a p n ∪ (late a n).image (predSlot a) := by
      intro j hj
      obtain ⟨hb,hd⟩ := mem_filter.mp hj
      obtain ⟨hlo,hhi⟩ := mem_Icc.mp hb
      have hj2 : 2 ≤ j := by
        by_contra! hsmall
        rw [show j = 1 by omega,h.1] at hd
        exact hp.not_dvd_one hd
      by_cases hall : ∀ i ∈ inputs a (j+1), p ∣ a i
      · refine mem_union_left _ (mem_union_left _ ?_)
        simp only [clean,mem_filter,mem_Icc]
        exact ⟨⟨hj2,hhi⟩,hd,hall⟩
      push Not at hall
      obtain ⟨i,hi,hnd⟩ := hall
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      obtain ⟨hi2,hij⟩ := mem_Ico.mp hi
      have eq : predSlot a i = j := by unfold predSlot; omega
      by_cases hle : i ≤ n
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
          ⟨mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_Icc.mpr ⟨hi2,hle⟩,hnd⟩,eq⟩,hd⟩))
      · exact mem_union_right _ (mem_image.mpr
          ⟨i,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,by omega⟩,eq⟩)
    have hc := (card_le_card sub).trans ((card_union_le ..).trans
      (Nat.add_le_add (card_union_le ..) (card_image_le.trans (late_bound h n))))
    exact (carriers_lower a p (2*n)).trans (Nat.add_le_add_right hc _)

  have to_infinite {p : ℕ} (a : ℕ → ℕ)
      (hi : ∀ L : ℕ, ∃ n, L < (clean a p n).card) (N : ℕ) :
      ∃ n, N < n ∧ 3 ≤ n ∧ p ∣ a (n - 1) ∧
        ∀ i, 2 ≤ i → i < n → i + a i = n → p ∣ a i := by
    obtain ⟨n,hn⟩ := hi N
    by_contra ht
    have sub : clean a p n ⊆ Icc 1 N := by
      intro j hj
      simp only [clean,mem_filter,mem_Icc] at hj
      obtain ⟨⟨hj,_⟩,hd,hgood⟩ := hj
      apply mem_Icc.mpr
      refine ⟨by omega,le_of_not_gt fun hlt => ?_⟩
      exact ht ⟨j+1,by omega,by omega,hd,
        fun i hi hij he => hgood i (mem_filter.mpr ⟨mem_Ico.mpr ⟨hi,hij⟩,he⟩)⟩
    exact hn.not_ge ((card_le_card sub).trans (by simp [Nat.card_Icc]))

  have diagonal_pair {a : ℕ → ℕ} (h : (a 1 = 1 ∧ a 2 = 2 ∧
        ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))) (k : ℕ) :
      ∀ᶠ n in atTop, k*(hole a n).card ≤ n ∧ k*(hole a (2*n)).card ≤ 2*n := by
    obtain ⟨b,hb⟩ := eventually_atTop.mp (diagonal_density h k)
    exact eventually_atTop.mpr ⟨b,fun n hn => ⟨hb n hn,hb (2*n) (by omega)⟩⟩

  have free_bound (a : ℕ → ℕ) (p n : ℕ) :
      (strikes a p n).card ≤ (freeSources a p n).card :=
    (card_filter_le ..).trans card_image_le

  have two_density {a : ℕ → ℕ} (h : (a 1 = 1 ∧ a 2 = 2 ∧
        ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))) (k : ℕ) :
      ∀ᶠ n in atTop, k*n ≤ 2*k*(clean a 2 n).card+n := by
    filter_upwards [diagonal_pair h (16*k),eventually_ge_atTop (4*k)] with n hd hn
    have h1 := clean_lower h Nat.prime_two n
    have h2 := free_upper a 2 n
    have h3 := free_bound a 2 n
    have he : n ≤ 2*(clean a 2 n).card+4*(hole a n).card+2*(hole a (2*n)).card+1 := by omega
    have hz := Nat.mul_le_mul_left k he
    obtain ⟨hn1,hn2⟩ := hd
    rw [mul_assoc] at hn1 hn2
    simp only [mul_add,mul_one] at hz
    nlinarith only [hz,hn,hn1,hn2]

  /- Two distinct 3-free sources can have the same due time. Count the
      excess sources, retaining just one at each different time. -/
  let collisions (a : ℕ → ℕ) (n : ℕ) : ℕ :=
    (freeSources a 3 n).card - ((freeSources a 3 n).image (predSlot a)).card

  /- Count all sources through n landing by slot 2*n+1 whose predecessor
      is a multiple of p. Duplicates count, regardless of the source value. -/
  let contacts (a : ℕ → ℕ) (p n : ℕ) :=
    ((Icc 2 n).filter fun i => predSlot a i ≤ 2*n ∧ p ∣ a (predSlot a i)).card

  have strikes_le (a : ℕ → ℕ) (p n : ℕ) :
      (strikes a p n).card ≤ contacts a p n + (high a n).card := by
    let G := (Icc 2 n).filter fun i => predSlot a i ≤ 2*n ∧ p ∣ a (predSlot a i)
    have sub : strikes a p n ⊆ (G ∪ high a n).image (predSlot a) := by
      intro x hx
      obtain ⟨hm,hd⟩ := mem_filter.mp hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
      have hh := (mem_filter.mp hi).1
      obtain ⟨hi',hb⟩ := mem_Icc.mp hh
      refine mem_image.mpr ⟨i,?_,rfl⟩
      by_cases hz : n < a i
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hb⟩,hz⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hh,by unfold predSlot; omega,hd⟩)
    exact (card_le_card sub).trans (card_image_le.trans (card_union_le ..))

  have collisions_le {a : ℕ → ℕ} (h : (a 1 = 1 ∧ a 2 = 2 ∧
        ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))) (n : ℕ) :
      collisions a n ≤ (clean a 3 n).card+2*(hole a n).card+(hole a (2*n)).card+1 := by
    have hc := clean_lower h Nat.prime_three n
    have he := free_upper a 3 n
    have hf : (strikes a 3 n).card ≤ ((freeSources a 3 n).image (predSlot a)).card :=
      card_filter_le ..
    unfold collisions
    omega

  have contact_bound {a : ℕ → ℕ} (h : (a 1 = 1 ∧ a 2 = 2 ∧
        ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))) {p : ℕ} (hp : p.Prime) (n : ℕ) :
      2*n ≤ p*(contacts a p n + (clean a p n).card +
        2*(hole a n).card + (hole a (2*n)).card + 1) := by
    have hb := strikes_le a p n
    rw [← holes_eq h] at hb
    have hc := clean_lower h hp n
    exact (Nat.lt_mul_div_succ (2*n) hp.pos).le.trans (Nat.mul_le_mul_left _ (by omega))

  /- If the p-clean positions are bounded, the number of these contacts
      cannot be smaller than (2/p-o(1))*n. -/
  have contact_pressure {a : ℕ → ℕ} (h : (a 1 = 1 ∧ a 2 = 2 ∧
        ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))) {p : ℕ} (hp : p.Prime) {L : ℕ}
      (hL : ∀ n, (clean a p n).card ≤ L) (k : ℕ) :
      ∀ᶠ n in atTop, 2*k*n < k*p*contacts a p n + n := by
    filter_upwards [diagonal_pair h (16*(k*p)),eventually_gt_atTop (4*(k*p)*(L+1))]
      with n hd hn
    obtain ⟨he,hf⟩ := hd
    have hc := Nat.mul_le_mul_left k (contact_bound h hp n)
    have hl := Nat.mul_le_mul_left (k*p) (hL n)
    nlinarith only [he,hf,hc,hl,hn]

  have collision_pressure {a : ℕ → ℕ} (h : (a 1 = 1 ∧ a 2 = 2 ∧
        ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))) {L : ℕ}
      (hL : ∀ n, (clean a 3 n).card ≤ L) (k : ℕ) :
      ∀ᶠ n in atTop, k*collisions a n < n := by
    filter_upwards [diagonal_pair h (16*k),eventually_gt_atTop (4*k*(L+1))]
      with n hd hn
    obtain ⟨he,hf⟩ := hd
    have hc := Nat.mul_le_mul_left k (collisions_le h n)
    have hl := Nat.mul_le_mul_left k (hL n)
    nlinarith only [he,hf,hc,hl,hn]

  have two_unbounded {a : ℕ → ℕ} (h : (a 1 = 1 ∧ a 2 = 2 ∧
        ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))) (L : ℕ) : ∃ n, L < (clean a 2 n).card := by
    obtain ⟨n,hn,hc⟩ := ((two_density h 2).and (eventually_gt_atTop (4*L))).exists
    exact ⟨n,by omega⟩

  /- Every even value occurs. The density estimate also gives a linear
      lower bound for the number of opportunities. -/
  have every_even {a : ℕ → ℕ} (h : (a 1 = 1 ∧ a 2 = 2 ∧
        ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))) {m : ℕ} (hm : 0 < m) (he : 2 ∣ m) :
      ∃ i, 0 < i ∧ a i = m := by
    by_contra ht
    obtain ⟨n,hn⟩ := two_unbounded h m
    have sub : (clean a 2 n).image (fun j => a (j+1)) ⊆ Icc 1 m := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      simp only [clean,mem_filter,mem_Icc] at hj
      obtain ⟨⟨hj,_⟩,hd,hq⟩ := hj
      refine mem_Icc.mpr ⟨pos_term h (by omega),?_⟩
      apply (h.2.2 (j+1) (by omega)).2
      exact ⟨hm,fun i hi _ eq => ht ⟨i,hi,eq⟩,gcd_gt_one_of_shared Nat.prime_two hd he hm,
        fun i hi hij eq => gcd_gt_one_of_shared Nat.prime_two
          (hq i (mem_filter.mpr ⟨mem_Ico.mpr ⟨hi,hij⟩,eq⟩)) he hm⟩
    have hi : Set.InjOn (fun j => a (j+1)) (↑(clean a 2 n)) := by
      intro i _ j _ eq
      exact Nat.add_right_cancel (inj_terms h (show 0 < i+1 by omega) (show 0 < j+1 by omega) eq)
    have hc := card_le_card sub
    rw [card_image_of_injOn hi,Nat.card_Icc] at hc
    omega
  constructor
  · intro a h
    exact ⟨fun _ hm he => every_even h hm he,two_density h⟩
  ·
    intro h1 h2 a ha hb hc p hp
    have h : (a 1 = 1 ∧ a 2 = 2 ∧
        ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n)) := ⟨ha,hb,hc⟩
    apply to_infinite a
    intro L
    by_contra! hL
    by_cases htwo : p = 2
    · subst p
      obtain ⟨n,hn⟩ := two_unbounded h L
      exact hn.not_ge (hL n)
    by_cases hthree : p = 3
    · subst p
      obtain ⟨k,hk⟩ := h1 a h
      obtain ⟨b,hb'⟩ := Filter.eventually_atTop.mp (collision_pressure h hL k)
      obtain ⟨n,hn,hle⟩ := hk b
      exact (hb' n hn).not_ge hle
    have hf : 5 ≤ p := by
      have := hp.two_le
      have hne : p ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ hp)
      omega
    obtain ⟨k,hk⟩ := h2 a h p hp hf
    obtain ⟨b,hb'⟩ := Filter.eventually_atTop.mp (contact_pressure h hp hL k)
    obtain ⟨n,hn,hle⟩ := hk b
    exact (hb' n hn).not_ge hle

theorem main : H1 → H2 → OMA.R_oeis_a365259_R2.H2 := consequences.2

end OMA.R_oeis_a365259_R2_H2_R1
