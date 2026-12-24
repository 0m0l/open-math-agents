import OMAStatements.S_oeis_a194184

/-!
# A194184 and the multiplicities of future minima at doubled primes

The two cutoffs in the sequence can be arbitrarily far apart. A prime
congruent to one modulo a factorial gives a long composite interval after
its double. The least count on the entire following tail identifies a level
whose ordinary and prime-only cutoffs straddle the interval.

For the density question, compute the minimum of the same count on the
finite window [2p,4p] for each prime p. Count ordered pairs of primes
with equal window minima. A linear upper bound on this count forces a
positive proportion of distinct minima by Cauchy–Schwarz. A tail
comparison identifies each sufficiently late minimum with one yielding
a positive term. The proof also establishes the prime-counting doubling
bound it uses from Chebyshev estimates.

An earlier account derives unboundedness from Sunay Venkat's work on
runs of non-Ramanujan primes and gives quantitative estimates. See
https://github.com/lefttosolve2/open-math-agents/issues/269305 .
-/

namespace OMA.R_oeis_a194184_R2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/oeis-a214926.R1.H1.lean (via LTS Wiki)
open Finset Nat Filter Real
open scoped BigOperators Topology

private theorem lowBound (n : ℕ) :
    (∏ p ∈ Nat.primesLE (2*n/3), p ^ n.centralBinom.factorization p) ≤
      (2*n) ^ Nat.sqrt (2*n) * 4 ^ (2*n/3) := by
  by_cases hn : n = 0
  · subst n
    simp [Nat.primesLE_eq_filter_range]
  have h2 : 1 ≤ 2*n := by omega
  let S := Nat.primesLE (2*n/3)
  let f := fun p : ℕ => p ^ n.centralBinom.factorization p
  change (∏ p ∈ S, f p) ≤ _
  rw [← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2*n))]
  apply mul_le_mul'
  · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2*n)).trans ?_
    · exact Nat.pow_factorization_choose_le (by omega)
    have hb : (S.filter (· ≤ Nat.sqrt (2*n))).card ≤ Nat.sqrt (2*n) := by
      calc
        _ ≤ (Finset.Icc 1 (Nat.sqrt (2*n))).card := by
          apply Finset.card_le_card
          intro p hp
          obtain ⟨hp, hps⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_le, hps⟩
        _ = _ := by simp
    rw [Finset.prod_const]
    exact pow_right_mono₀ h2 hb
  · refine le_trans ?_ (primorial_le_four_pow (2*n/3))
    rw [primorial_eq_prod_primesLE]
    change (∏ p ∈ S.filter (fun p => ¬p ≤ Nat.sqrt (2*n)), f p) ≤ ∏ p ∈ S, p
    refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨hp, hs⟩ := Finset.mem_filter.mp hp
      refine (pow_right_mono₀ (Nat.prime_of_mem_primesLE hp).one_le ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp hs))
    exact Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
      (fun p hp _ => (Nat.prime_of_mem_primesLE hp).one_le)

private theorem fullBound (n : ℕ) (hn : 2 < n) (k : ℕ)
    (hk : Nat.primeCounting (2*n) - Nat.primeCounting n ≤ k) :
    n.centralBinom ≤ (2*n)^k * ((2*n)^Nat.sqrt (2*n) * 4^(2*n/3)) := by
  let A := Nat.primesLE (2*n/3)
  let B := Nat.primesLE n
  let C := Nat.primesLE (2*n)
  let f := fun p : ℕ => p ^ n.centralBinom.factorization p
  have hAB : A ⊆ B := Nat.primesLE_mono (by omega)
  have hBC : B ⊆ C := Nat.primesLE_mono (by omega)
  have hprod : (∏ p ∈ C, f p) = n.centralBinom := by
    change (∏ p ∈ (Finset.range (2*n+1)).filter Nat.Prime, f p) = _
    rw [Finset.prod_filter_of_ne (fun p _ hf => Classical.byContradiction fun hp => hf (by
      simp [f, Nat.factorization_eq_zero_of_not_prime _ hp]))]
    exact Nat.prod_pow_factorization_centralBinom n
  have hB : (∏ p ∈ B, f p) = ∏ p ∈ A, f p := by
    refine (Finset.prod_subset hAB ?_).symm
    intro p hp hna
    have hb := Nat.mem_primesLE.mp hp
    have hl : 2*n < 3*p := by
      by_contra hh
      exact hna (Nat.mem_primesLE.mpr ⟨by omega, hb.2⟩)
    rw [show f p = p ^ n.centralBinom.factorization p from rfl,
      Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hb.1 hl, pow_zero]
  have hcard : (C \ B).card ≤ k := by
    rw [Finset.card_sdiff_of_subset hBC]
    exact_mod_cast (show (Nat.primesLE (2*n)).card - (Nat.primesLE n).card ≤ k by
      simpa only [Nat.primesLE_card_eq_primeCounting] using hk)
  have hC : (∏ p ∈ C \ B, f p) ≤ (2*n)^k := by
    refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2*n)).trans ?_
    · exact Nat.pow_factorization_choose_le (by omega)
    rw [Finset.prod_const]
    exact pow_right_mono₀ (by omega) hcard
  rw [← hprod, ← Finset.prod_sdiff hBC, hB]
  exact mul_le_mul' hC (lowBound n)

private theorem gapEventually (k : ℕ) : ∀ᶠ n : ℕ in atTop,
    k ≤ Nat.primeCounting (2*n) - Nat.primeCounting n := by
  let L := Real.log 4
  have hL : 0 < L := Real.log_pos (by norm_num)
  let c : ℝ := max 1 (max ((k : ℝ)+1) (48/L))
  have hu : Tendsto (fun n : ℕ => Real.sqrt (Real.sqrt ((2*n : ℕ) : ℝ))) atTop atTop := by
    have ht : Tendsto (fun n : ℕ => ((2*n : ℕ) : ℝ)) atTop atTop := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
    exact Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp ht)
  filter_upwards [hu.eventually_ge_atTop c, eventually_ge_atTop 4] with n hn h4n
  by_contra hgoal
  have hb := fullBound n (by omega) k (by omega)
  have hN : n * ((2*n)^k * ((2*n)^Nat.sqrt (2*n) * 4^(2*n/3))) > 4^n :=
    (Nat.four_pow_lt_mul_centralBinom n h4n).trans_le (Nat.mul_le_mul_left n hb)
  let t : ℝ := ((2*n : ℕ) : ℝ)
  let u := Real.sqrt (Real.sqrt t)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : 1 ≤ t := by dsimp [t]; exact_mod_cast (show 1 ≤ 2*n by omega)
  have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hn
  have huk : (k : ℝ)+1 ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hul : 48/L ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hsu : u ^ 2 = Real.sqrt t := Real.sq_sqrt (Real.sqrt_nonneg t)
  have htu : u ^ 4 = t := by rw [show (4:ℕ) = 2*2 from rfl, pow_mul, hsu, Real.sq_sqrt ht.le]
  have hlog : Real.log t ≤ 4*u := by
    have h := Real.log_le_sub_one_of_pos (show 0 < u by linarith)
    rw [← htu, Real.log_pow]
    norm_num
    linarith
  have hlt : 0 ≤ Real.log t := Real.log_nonneg ht1
  have hs : (Nat.sqrt (2*n) : ℝ) ≤ u^2 := by
    rw [hsu]
    exact Real.nat_sqrt_le_real_sqrt
  have hsmall : ((k : ℝ)+1 + (Nat.sqrt (2*n) : ℝ)) * Real.log t ≤ (L/6)*t := by
    have hku : (k : ℝ)+1 + (Nat.sqrt (2*n) : ℝ) ≤ 2*u^2 := by nlinarith [mul_nonneg (show 0 ≤ u by linarith) (show 0 ≤ u - 1 by linarith)]
    have h8 : 8 ≤ (L/6)*u := by have := (div_le_iff₀ hL).mp hul; nlinarith
    calc
      _ ≤ (2*u^2)*(4*u) := mul_le_mul hku hlog hlt (by positivity)
      _ = 8*u^3 := by ring
      _ ≤ ((L/6)*u)*u^3 := mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = _ := by rw [← htu]; ring
  have hh : (4 : ℝ)^n < (n : ℝ) * (t^k * (t^Nat.sqrt (2*n) * 4^(2*n/3 : ℕ))) := by
    dsimp [t]
    exact_mod_cast hN
  have hlogN := Real.log_lt_log (by positivity) hh
  rw [Real.log_pow, Real.log_mul hnp.ne' (by positivity),
    Real.log_mul (by positivity : t^k ≠ 0) (by positivity),
    Real.log_mul (by positivity : t^Nat.sqrt (2*n) ≠ 0) (by positivity)] at hlogN
  simp only [Real.log_pow] at hlogN
  change (↑n : ℝ)*L < Real.log n + (↑k * Real.log t + (↑(Nat.sqrt (2*n)) * Real.log t + ↑(2*n/3 : ℕ) * L)) at hlogN
  have hlogn : Real.log n ≤ Real.log t := Real.log_le_log hnp (by dsimp [t]; exact_mod_cast (show n ≤ 2*n by omega))
  have hthird : (↑(2*n/3 : ℕ) : ℝ) * L ≤ t/3 * L := by
    apply mul_le_mul_of_nonneg_right _ hL.le
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<3)).mpr
    dsimp [t]
    exact_mod_cast (show 2*n/3*3 ≤ 2*n by omega)
  have hteq : t = 2*(n : ℝ) := by simp [t]
  apply (not_lt_of_ge ?_) hlogN
  calc
    _ ≤ Real.log t + (↑k * Real.log t + (↑(Nat.sqrt (2*n)) * Real.log t + (t/3)*L)) :=
      add_le_add hlogn (add_le_add_right (add_le_add_right hthird _) _)
    _ = ((k : ℝ)+1 + (Nat.sqrt (2*n) : ℝ)) * Real.log t + (t/3)*L := by ring
    _ ≤ (L/6)*t + (t/3)*L := add_le_add_left hsmall _
    _ = (n : ℝ)*L := by rw [hteq]; ring

set_option maxHeartbeats 1500000 in
theorem dyadic_growth : ∀ n : ℕ, ∃ r : ℕ, ∀ x : ℕ, r ≤ x → n ≤ OMA.S_oeis_a194184.f x := by
  intro k
  unfold OMA.S_oeis_a194184.f
  obtain ⟨N, hN⟩ := eventually_atTop.mp (gapEventually k)
  refine ⟨2*N, fun x hx => ?_⟩
  have h := hN (x/2) (by omega)
  have hm := Nat.monotone_primeCounting (show 2*(x/2) ≤ x by omega)
  omega

open OMA.S_oeis_a194184

/-- A prime congruent to one modulo the factorial creates a composite block
immediately after its double. -/
theorem gap_after_double (B : ℕ) :
    ∃ p : ℕ, p.Prime ∧ ∀ i : ℕ, 1 ≤ i → i ≤ B → ¬ (2*p+i).Prime := by
  obtain ⟨p, hp, hpB, hc⟩ := Nat.exists_prime_gt_modEq_one (B+2) (Nat.factorial_ne_zero (B+2))
  refine ⟨p, hp, fun i hi hiB hprime => ?_⟩
  have hm := hc.of_dvd (Nat.dvd_factorial (show 0 < i+2 by omega) (show i+2 ≤ B+2 by omega))
  have he : 2*p+i ≡ i+2 [MOD i+2] := by simpa [Nat.add_comm] using (hm.mul_left 2).add_right i
  have hd := Nat.modEq_zero_iff_dvd.mp (he.trans (Nat.modulus_modEq_zero (n := i+2)))
  rcases hprime.eq_one_or_self_of_dvd _ hd with h | h <;> omega

private theorem count_step (x : ℕ) : Nat.primeCounting (x+1) = Nat.primeCounting x +
    if (x+1).Prime then 1 else 0 := Nat.count_succ Nat.Prime (x+1)

private theorem count_constant {u v : ℕ} (huv : u ≤ v)
    (h : ∀ t : ℕ, u < t → t ≤ v → ¬t.Prime) : Nat.primeCounting v = Nat.primeCounting u := by
  induction v, huv using Nat.le_induction with
  | base => rfl
  | succ v hv ih =>
    rw [count_step, if_neg (h _ (by omega) le_rfl), Nat.add_zero]
    exact ih (fun t ht htv => h t ht (by omega))

private theorem f_rises_at_prime {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) : f q = f (q-1) + 1 := by
  obtain ⟨k, hk⟩ := hq.odd_of_ne_two (by omega)
  have hsplit : q = (q-1)+1 := by omega
  have hcount := count_step (q-1)
  rw [← hsplit, if_pos hq] at hcount
  have hhalf : (q-1)/2 = q/2 := by omega
  have hle := Nat.monotone_primeCounting (show q/2 ≤ q-1 by omega)
  unfold f
  rw [hhalf, hcount]
  omega

/-- Between a doubled prime and the next prime the count can only fall. The
least value on the entire tail therefore occurs at or beyond the block, while
all prime observations starting at the preceding prime stand above it. -/
theorem gap_separates {p B : ℕ} (hp : p.Prime)
    (hblock : ∀ i : ℕ, 1 ≤ i → i ≤ B → ¬ (2*p+i).Prime)
    (growth : ∀ n : ℕ, ∃ r : ℕ, ∀ x : ℕ, r ≤ x → n ≤ f x) :
    (B : ℤ) < a (sInf {v : ℕ | ∃ x ≥ 2*p, f x = v} + 1) := by
  classical
  let T := {y : ℕ | ∃ x ≥ 2*p, f x = y}
  have hT : T.Nonempty := ⟨f (2*p), 2*p, le_rfl, rfl⟩
  let m := sInf T
  obtain ⟨y, hyp, hy⟩ : ∃ y ≥ 2*p, f y = m := Nat.sInf_mem hT
  have lower (t : ℕ) (ht : 2*p ≤ t) : m ≤ f t := Nat.sInf_le ⟨t, ht, rfl⟩
  have hw : ∃ t ≥ 2*p+B, f t = m := by
    by_cases hbound : 2*p+B ≤ y
    · exact ⟨y, hbound, hy⟩
    refine ⟨2*p+B, le_rfl, le_antisymm ?_ (lower _ (by omega))⟩
    have hc := count_constant (show y ≤ 2*p+B by omega) (fun t ht htb htp =>
      hblock (t-2*p) (by omega) (by omega) (by simpa [Nat.add_sub_of_le (show 2*p ≤ t by omega)] using htp))
    have hm := Nat.monotone_primeCounting (show y/2 ≤ (2*p+B)/2 by omega)
    unfold f at hy ⊢
    omega
  obtain ⟨t, ht, htm⟩ := hw
  obtain ⟨r, hr⟩ := growth (m+1)
  have permanent : ∀ x : ℕ, R (m+1) ≤ x → m+1 ≤ f x :=
    Nat.sInf_mem (show {r : ℕ | ∀ x : ℕ, r ≤ x → m+1 ≤ f x}.Nonempty from ⟨r, hr⟩)
  have hR : 2*p+B < R (m+1) := by
    by_contra! h
    have := permanent t (by omega)
    omega
  let Q := (2*p-1).primesLE
  have hp2 := hp.two_le
  have hQ : Q.Nonempty := ⟨2, Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩⟩
  let q := Q.max' hQ
  obtain ⟨hqp, hq⟩ := Nat.mem_primesLE.mp (Finset.max'_mem Q hQ)
  have lastp (z : ℕ) (hz : z.Prime) (hzt : z < 2*p) : z ≤ q :=
    Finset.le_max' Q z (Nat.mem_primesLE.mpr ⟨by omega, hz⟩)
  have hd : ¬ (2*p).Prime := Nat.not_prime_mul (by decide) hp.ne_one
  have hπ := count_constant (show q ≤ 2*p by omega) (fun z hz hzt hprime => by
    by_cases he : z = 2*p
    · exact hd (he ▸ hprime)
    · have := lastp z hprime (by omega); omega)
  have hpc := count_step (p-1)
  have hpred : p-1+1=p := by omega
  rw [hpred, if_pos hp] at hpc
  have hqh := Nat.monotone_primeCounting (show q/2 ≤ p-1 by omega)
  have hle := Nat.monotone_primeCounting (show p ≤ 2*p by omega)
  have hqf : m+1 ≤ f q := by
    have h := lower (2*p) le_rfl
    unfold f at h ⊢
    rw [show 2*p/2=p by omega] at h
    omega
  have hR2 : R2 (m+1) ≤ q := Nat.sInf_le (show q ∈ {v : ℕ | v.Prime ∧
      ∀ z : ℕ, z.Prime → v ≤ z → m+1 ≤ f z} from ⟨hq, fun z hz hqz => by
    by_cases he : z=q
    · exact he ▸ hqf
    have hzp : 2*p < z := by
      by_contra! h
      by_cases he : z=2*p
      · exact hd (he ▸ hz)
      · have := lastp z hz (by omega); omega
    rw [f_rises_at_prime hz (by omega)]
    have := lower (z-1) (by omega)
    omega⟩)
  change (B : ℤ) < a (m+1)
  unfold a
  omega

/-- Eventually the half-interval prime count beyond the window is at least
its value at the left endpoint. This is the tail comparison supplied by the
prime number theorem. -/
def H1 : Prop := ∃ i₀ : ℕ, ∀ i ≥ i₀, ∀ x : ℕ, 4 * Nat.nth Nat.Prime i ≤ x →
  f (2 * Nat.nth Nat.Prime i) ≤ f x

/-- Count ordered pairs among the first n primes for which the minima of f
on their respective finite intervals [2p,4p] agree. -/
def H2 : Prop :=
  let level := fun i : ℕ =>
    let p := Nat.nth Nat.Prime i
    ((Finset.Icc (2*p) (4*p)).inf' (Finset.nonempty_Icc.mpr (by omega)) f) + 1
  ∃ K : ℕ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    (∑ v ∈ (Finset.range n).image level, ((Finset.range n).filter (fun i => level i = v)).card ^ 2)
      ≤ K*n

theorem window_minimum {p : ℕ} (h : ∀ x : ℕ, 4*p ≤ x → f (2*p) ≤ f x) :
    (Finset.Icc (2*p) (4*p)).inf' (Finset.nonempty_Icc.mpr (by omega)) f =
      sInf {v : ℕ | ∃ x ≥ 2*p, f x = v} := by
  let W := Finset.Icc (2*p) (4*p)
  have hstart : 2*p ∈ W := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hw : W.Nonempty := ⟨_, hstart⟩
  let S := {v : ℕ | ∃ x ≥ 2*p, f x = v}
  have hs : S.Nonempty := ⟨f (2*p), 2*p, le_rfl, rfl⟩
  change W.inf' hw f = sInf S
  apply le_antisymm
  · obtain ⟨x, hx, he⟩ : ∃ x ≥ 2*p, f x = sInf S := Nat.sInf_mem hs
    rw [← he]
    by_cases hb : x ≤ 4*p
    · exact Finset.inf'_le f (Finset.mem_Icc.mpr ⟨hx,hb⟩)
    · exact (Finset.inf'_le f hstart).trans (h x (by omega))
  · apply Finset.le_inf'
    intro x hx
    exact Nat.sInf_le ⟨x, (Finset.mem_Icc.mp hx).1, rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/Erdos394.erdos_394.variants.hall_bound.lean#L3899-L3925 (via LTS Wiki)
theorem eventually_log_two_half_mul_div_log_le_primeCounting :
    ∀ᶠ x : ℝ in atTop,
      (Real.log 2 / 2) * x / Real.log x ≤ (⌊x⌋₊.primeCounting : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < Real.log 2 / 8 := div_pos hlog2 (by norm_num)
  have hsmall := Real.isLittleO_log_id_atTop.bound hc
  filter_upwards [eventually_ge_atTop (16 : ℝ), hsmall] with x hx hlog
  have hxpos : 0 < x := by linarith
  have hlogxpos : 0 < Real.log x := Real.log_pos (by linarith)
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg hxpos.le,
    abs_of_nonneg hlogxpos.le] at hlog
  have hx2pos : 0 < x + 2 := by linarith
  have h2xpos : 0 < 2 * x := mul_pos (by norm_num) hxpos
  have hlogadd : Real.log (x + 2) ≤ Real.log (2 * x) :=
    Real.strictMonoOn_log.monotoneOn hx2pos h2xpos (by linarith)
  have hlogmul : Real.log (2 * x) = Real.log 2 + Real.log x := by
    rw [Real.log_mul (by norm_num) hxpos.ne']
  have hconst : 2 * Real.log 2 ≤ (Real.log 2 / 8) * x := by
    nlinarith
  have hnum : (Real.log 2 / 2) * x ≤
      (x - 1) * Real.log 2 - Real.log (x + 2) := by
    nlinarith
  calc
    (Real.log 2 / 2) * x / Real.log x ≤
        ((x - 1) * Real.log 2 - Real.log (x + 2)) / Real.log x :=
      (div_le_div_iff_of_pos_right hlogxpos).2 hnum
    _ ≤ (⌊x⌋₊.primeCounting : ℝ) := Chebyshev.pi_ge' (by linarith)

/-- Chebyshev's upper and lower estimates give an absolute doubling bound. -/
theorem doubling_bound : ∃ C : ℕ, 0 < C ∧ ∀ i : ℕ,
    Nat.primeCounting (2 * Nat.nth Nat.Prime i) ≤ C * (i+1) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdouble : Tendsto (fun n : ℕ => 2 * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have hlim : ∀ᶠ n : ℕ in atTop, Nat.primeCounting (2*n) ≤ 12 * Nat.primeCounting n := by
    filter_upwards [eventually_ge_atTop 2,
      hdouble.eventually (Chebyshev.eventually_primeCounting_le hlog),
      tendsto_natCast_atTop_atTop.eventually eventually_log_two_half_mul_div_log_le_primeCounting]
      with n hn hu hl
    have hx : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hnpos : (0 : ℝ) < n := by linarith
    have hln := Real.log_pos hx
    have hlogmul : Real.log (2*(n : ℝ)) = Real.log 2 + Real.log n :=
      Real.log_mul (by norm_num) hnpos.ne'
    have hfour : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
    have hc : (Nat.primeCounting (2*n) : ℝ) ≤
        (3*Real.log 2)*(2*n)/(Real.log 2 + Real.log n) := by
      have hfloor : ⌊2*(n : ℝ)⌋₊ = 2*n := by
        rw [show 2*(n : ℝ) = ((2*n : ℕ) : ℝ) by norm_num, Nat.floor_natCast]
      change (Nat.primeCounting ⌊2*(n : ℝ)⌋₊ : ℝ) ≤
        (Real.log 4 + Real.log 2)*(2*(n : ℝ))/Real.log (2*(n : ℝ)) at hu
      rw [hfloor, hlogmul, hfour, show 2*Real.log 2 + Real.log 2 = 3*Real.log 2 by ring] at hu
      exact hu
    have hl' : (Real.log 2 / 2) * n / Real.log n ≤ (Nat.primeCounting n : ℝ) := by simpa using hl
    have hu' := (le_div_iff₀ (show 0 < Real.log 2 + Real.log n by positivity)).mp hc
    have hl'' := (div_le_iff₀ hln).mp hl'
    have hnonneg : 0 ≤ (Nat.primeCounting (2*n) : ℝ) * Real.log 2 := by positivity
    have hbound : (Nat.primeCounting (2*n) : ℝ)*Real.log n ≤
        (12 * (Nat.primeCounting n : ℝ))*Real.log n := by nlinarith
    exact_mod_cast (le_of_mul_le_mul_right hbound hln)
  obtain ⟨n₀, h₀⟩ := eventually_atTop.mp hlim
  refine ⟨12 + Nat.primeCounting (2*n₀), by omega, fun i => ?_⟩
  let p := Nat.nth Nat.Prime i
  have hπ : Nat.primeCounting p = i+1 := by
    change Nat.count Nat.Prime (p+1) = i+1
    rw [Nat.count_succ, if_pos (Nat.prime_nth_prime i)]
    exact congrArg (· + 1) (Nat.primeCounting'_nth_eq i)
  by_cases h : n₀ ≤ p
  · exact (h₀ p h).trans (by rw [hπ]; gcongr; omega)
  · have hp := Nat.monotone_primeCounting (show 2*p ≤ 2*n₀ by omega)
    exact hp.trans (by nlinarith [Nat.zero_le (Nat.primeCounting (2*n₀) * i)])

/-- Cauchy–Schwarz bounds the number of occupied levels in a finite sample. -/
theorem sample_size_le {g : ℕ → ℕ} {n K : ℕ} (hn : 0 < n)
    (h : (∑ v ∈ (Finset.range n).image g,
      ((Finset.range n).filter (fun i => g i = v)).card ^ 2) ≤ K*n) :
    n ≤ K * ((Finset.range n).image g).card := by
  let S := (Finset.range n).image g
  let w := fun v => ((Finset.range n).filter (fun i => g i = v)).card
  have hw : (∑ v ∈ S, w v) = n := by
    have total := Finset.card_eq_sum_card_fiberwise (s := Finset.range n) (t := S)
      (f := g) (fun i hi => Finset.mem_image_of_mem g hi)
    simpa [w] using total.symm
  have hsq : (∑ v ∈ S, w v)^2 ≤ S.card * ∑ v ∈ S, w v^2 :=
    sq_sum_le_card_mul_sum_sq
  rw [hw, sq] at hsq
  have hn2 : n*n ≤ (K*S.card)*n := calc
    n*n ≤ S.card * ∑ v ∈ S, w v^2 := hsq
    _ ≤ S.card * (K*n) := Nat.mul_le_mul_left _ h
    _ = (K*S.card)*n := by ring
  exact Nat.le_of_mul_le_mul_right hn2 hn

/-- Unboundedness holds independently of the two density inputs. -/
theorem unbounded : ∀ M : ℤ, ∃ n : ℕ, 1 ≤ n ∧ M < a n := by
  intro M
  obtain ⟨p, hp, hblock⟩ := gap_after_double M.toNat
  have h := gap_separates hp hblock dyadic_growth
  exact ⟨_, by omega, lt_of_le_of_lt (Int.self_le_toNat M) h⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a194184.main := by
  rintro ⟨i₀, hwindow⟩ ⟨K, hK, n₀, hm⟩
  obtain ⟨C, hC, hπ⟩ := doubling_bound
  refine ⟨unbounded, ?_⟩
  let level := fun i : ℕ =>
    let p := Nat.nth Nat.Prime i
    ((Finset.Icc (2*p) (4*p)).inf' (Finset.nonempty_Icc.mpr (by omega)) f) + 1
  let D := C+1
  have hD : 0 < D := by dsimp [D]; omega
  have hDK : (0 : ℝ) < (4*D*K : ℕ) := by exact_mod_cast (show 0 < 4*D*K by positivity)
  refine ⟨1 / (4*D*K : ℕ), by positivity, D*(n₀+2*(K*i₀)+1), ?_⟩
  intro N hN
  let n := N/D
  have hn : n₀+2*(K*i₀)+1 ≤ n := (Nat.le_div_iff_mul_le hD).mpr (by simpa [Nat.mul_comm] using hN)
  have hcut : n*D ≤ N := Nat.div_mul_le_self N D
  have hrem : N < D*(n+1) := Nat.lt_mul_div_succ N hD
  have ht : n ≤ K * ((Finset.range n).image level).card :=
    sample_size_le (by omega) (hm n (by omega))
  let good := (Finset.Icc 1 N).filter (fun i => a i ≠ 0)
  let early := (Finset.range i₀).image level
  have himage : (Finset.range n).image level ⊆ good ∪ early := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    rw [Finset.mem_range] at hi
    by_cases hi' : i < i₀
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi'))
    apply Finset.mem_union_left
    let p := Nat.nth Nat.Prime i
    have hp : p.Prime := Nat.prime_nth_prime i
    have hstart : 2*p ∈ Finset.Icc (2*p) (4*p) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hsize := hπ i
    change Nat.primeCounting (2*p) ≤ C*(i+1) at hsize
    have hf : f (2*p) ≤ Nat.primeCounting (2*p) := Nat.sub_le _ _
    have hlevel : level i ≤ f (2*p) + 1 := Nat.add_le_add_right (Finset.inf'_le f hstart) 1
    have hscale : f (2*p) + 1 ≤ D*(i+1) := by
      dsimp [D]
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hN' := (hlevel.trans hscale).trans ((Nat.mul_le_mul_left D hi).trans (by simpa [Nat.mul_comm] using hcut))
    have he := window_minimum (p := p) (hwindow i (by omega))
    have hpos := gap_separates (B := 0) hp (fun i h₁ h₂ => by omega) dyadic_growth
    have hwpos : 0 < a (level i) := by
      change 0 < a ((Finset.Icc (2*p) (4*p)).inf' _ f + 1)
      rw [he]
      exact hpos
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [level]; omega, hN'⟩, ne_of_gt hwpos⟩
  have hearly : early.card ≤ i₀ := by
    simpa [early] using (Finset.card_image_le (f := level) (s := Finset.range i₀))
  have hcount : ((Finset.range n).image level).card ≤ good.card + i₀ :=
    (Finset.card_le_card himage).trans ((Finset.card_union_le good early).trans
      (Nat.add_le_add_left hearly _))
  have hsum := ht.trans (Nat.mul_le_mul_left K hcount)
  rw [Nat.mul_add] at hsum
  have hnk : n ≤ 2*(K*good.card) := by omega
  have hsmall : n+1 ≤ 2*n := by omega
  have hmul : N ≤ (4*D*K)*good.card := calc
    N ≤ D*(n+1) := hrem.le
    _ ≤ D*(2*n) := Nat.mul_le_mul_left _ hsmall
    _ = (2*D)*n := by ring
    _ ≤ (2*D)*(2*(K*good.card)) := Nat.mul_le_mul_left _ hnk
    _ = (4*D*K)*good.card := by ring
  have hc : (N : ℝ) ≤ ((4*D*K : ℕ) : ℝ) * (good.card : ℝ) := by exact_mod_cast hmul
  change 1 / ((4*D*K : ℕ) : ℝ) * (N : ℝ) ≤ (good.card : ℝ)
  rw [one_div, ← div_eq_inv_mul]
  exact (div_le_iff₀ hDK).mpr (by simpa [mul_comm] using hc)

end OMA.R_oeis_a194184_R2
