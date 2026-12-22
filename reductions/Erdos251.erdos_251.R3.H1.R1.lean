import OMAReductions.R_Erdos251_erdos_251_R3

-- Reduction of Erdos251.erdos_251.R3.H1 to two tests of short windows.
-- Credit: @signozian
--
-- Write N = 2^j. The k in the definitions is asymptotic to log2(log N).
-- For a word w and Q = 2^k, use the distance r to the NEXT multiple of Q.
-- In particular, an exact multiple gives r = Q. The two tests can use
-- unrelated bands. Neither has a lag or a candidate denominator parameter.
--
-- Let B be the measured prime span p(4N) - p(N) + 1. The sum of the N
-- discarded tails t is at most B. If the underlying height x is an
-- integer then r ≤ t. If d*x is an integer and x is not, Q ≤ d*(r+t).
-- Thus an eventually integral orbit violates H1, and a rational orbit
-- avoiding the integers violates H2, since its reciprocal sum is ≤ 2d.
-- Both distribution problems for the actual primes remain open.
--
-- The fold identity and uniform dyadic error estimate adapt the parent
-- reduction, including the bounded-gap iteration from perturbedmuffin's R2.
-- The prime growth estimate in R3 follows Ico-NLE's R1 and OrangeHeadz.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c9629e0795124f9b80be6239d42bf7e285a05fa2/reductions/Erdos251.erdos_251.R3.lean (via LTS Wiki)

namespace OMA.R_Erdos251_erdos_251_R3_H1_R1

/-- On arbitrarily late bands the sum of the positive residues exceeds
the indicated span of primes, with a one-unit allowance at its right end. -/
def H1 : Prop := ∀ s : ℕ, ∃ j ≥ max s 8,
  let N := 2^j
  let k := j.log2 + (j.log2+1).log2 + 4
  let Q : ℕ := 2^k
  let p := Nat.nth Nat.Prime
  let g (i : ℕ) := p (i+1) - p i
  let w (n : ℕ) := ∑ i ∈ Finset.range k, 2^(k-1-i) * g (n+i)
  p (4*N) - p N + 1 < ∑ i ∈ Finset.range N, (Q - w (N+i) % Q)

/-- The reciprocal sums, regularized by the observed mean span, are unbounded. -/
def H2 : Prop := ∀ C : ℕ, ∃ j : ℕ, 8 ≤ j ∧
  let N := 2^j
  let k := j.log2 + (j.log2+1).log2 + 4
  let Q : ℕ := 2^k
  let p := Nat.nth Nat.Prime
  let g (i : ℕ) := p (i+1) - p i
  let w (n : ℕ) := ∑ i ∈ Finset.range k, 2^(k-1-i) * g (n+i)
  let B := p (4*N) - p N + 1
  (C : ℝ) < ∑ i ∈ Finset.range N, (Q : ℝ) / ((N * (Q - w (N+i) % Q) + B : ℕ) : ℝ)

/-- Construct the positive weighted tails of the prime gaps without using
the value of the original series. -/
theorem tails :
    let p := Nat.nth Nat.Prime
    let g (n : ℕ) := p (n+1) - p n
    ∃ G : ℕ → ℝ, (∀ n, 0 < G n) ∧ (∀ n, G (n+1) = 2*G n - (g n:ℝ)) ∧
      ∀ n, G n ≤ 17*((n:ℝ)+4)^2+34 := by
  let p := Nat.nth Nat.Prime
  let g (n : ℕ) := p (n+1) - p n
  let U (n : ℕ) := 17*((n:ℝ)+4)^2+34
  let f (n i : ℕ) := (g (n+i):ℝ) / 2^(i+1)
  let G (n : ℕ) := ∑' i, f n i
  have gp (n : ℕ) : 0 < g n := Nat.sub_pos_of_lt
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n))
  have step (n : ℕ) : (g n:ℝ) + U (n+1) ≤ 2*U n := by
    have hg : (g n:ℝ) ≤ p (n+1) := by exact_mod_cast Nat.sub_le (p (n+1)) (p n)
    have h := hg.trans (OMA.R_Erdos251_erdos_251_R3.nth_prime_le (n+1))
    dsimp [U]
    push_cast at h ⊢
    linarith
  have prefixBound (n b : ℕ) :
      (∑ i ∈ Finset.range b, f n i) + U (n+b)/2^b ≤ U n := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Finset.sum_range_succ, ← Nat.add_assoc, add_assoc]
      refine le_trans (add_le_add_right ?_ _) ih
      dsimp only [f]
      rw [← add_div, pow_succ, div_mul_eq_div_div_swap]
      exact div_le_div_of_nonneg_right (by linarith only [step (n+b)]) (by positivity)
  have nonneg (n i : ℕ) : 0 ≤ f n i := by dsimp [f]; positivity
  have bound (n b : ℕ) : (∑ i ∈ Finset.range b, f n i) ≤ U n :=
    (le_add_of_nonneg_right (show 0 ≤ U (n+b)/2^b by dsimp [U]; positivity)).trans (prefixBound n b)
  have conv (n : ℕ) : Summable (f n) :=
    summable_of_sum_range_le (c := U n) (nonneg n) (bound n)
  have recG (n : ℕ) : G (n+1) = 2*G n - (g n:ℝ) := by
    have split := (conv n).tsum_eq_zero_add
    have shift : (∑' i, f n (i+1)) = G (n+1) / 2 := by
      unfold G
      rw [← tsum_div_const]
      congr 1
      funext i
      unfold f
      rw [show n+(i+1) = n+1+i by omega, pow_succ, div_div]
    rw [shift, show f n 0 = (g n:ℝ)/2 by simp [f]] at split
    change G n = _ at split
    linarith
  refine ⟨G, ?_, recG, fun n => Real.tsum_le_of_sum_range_le (nonneg n) (bound n)⟩
  intro n
  have gn : (0:ℝ) < g n := by exact_mod_cast gp n
  have hn : 0 ≤ G (n+1) := tsum_nonneg (nonneg (n+1))
  linarith only [recG n,gn,hn]

private theorem short_gap_run (T : ℕ → ℝ) (g : ℕ → ℕ)
    (hrec : ∀ n, T (n+1) = 2*T n - g n)
    (i r M : ℕ) (h : ∀ k < r, g (i+k) ≤ M) :
    (2:ℝ)^r*(T i-M) ≤ T (i+r)-M := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hlim := ih (fun k hk => h k (by omega))
    have hg : (g (i+r) : ℝ) ≤ M := by exact_mod_cast h r (by omega)
    rw [show i+(r+1) = (i+r)+1 by omega, hrec (i+r), pow_succ]
    linarith

private theorem room (j:ℕ) (hj:8≤j) : 8*j+62≤2^j := by
  induction j,hj using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ];omega

/-- An integer gap word is obtained by iterating the tail recurrence. -/
private theorem fold_identity (G : ℕ→ℝ) (g : ℕ→ℕ) (n b : ℕ)
    (st : ∀ i, G (i+1)=2*G i-(g i:ℝ)) :
    (2:ℝ)^b*G n-G (n+b)=((∑ i ∈ Finset.range b, 2^(b-1-i)*g (n+i):ℕ):ℝ) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have split : (∑ i ∈ Finset.range (b+1), 2^(b+1-1-i)*g (n+i)) =
        2*(∑ i ∈ Finset.range b, 2^(b-1-i)*g (n+i))+g (n+b) := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      simp only [show b+1-1-b=0 by omega, pow_zero, one_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      have h := Finset.mem_range.mp hi
      rw [show b+1-1-i=(b-1-i)+1 by omega,pow_succ]
      ring
    rw [split,←Nat.add_assoc,st,pow_succ]
    push_cast at ih ⊢
    linear_combination 2*ih

/-- Bound the terminal carry in both windows, uniformly on the enlarged dyad. -/
private theorem terminal_control (G : ℕ→ℝ) (g : ℕ→ℕ) (j s : ℕ)
    (pos : ∀ n, 0<G n) (st : ∀ n, G (n+1)=2*G n-(g n:ℝ))
    (bound : ∀ n, G n ≤ 17*((n:ℝ)+4)^2+34)
    (hj : 8≤j) (low : 2^j ≤ s) (high : 2*s ≤ 7*2^j) :
    let D := (Finset.Ico (2^j) (4*2^j)).sup g
    let b := 6+(D.log2+1)
    G (s+b) ≤ (2:ℝ)^b/64 := by
  let N : ℕ := 2^j
  let D := (Finset.Ico N (4*N)).sup g
  let b := 6+(D.log2+1)
  let T := 2*j+12
  let U (i : ℕ) := 17*((i:ℝ)+4)^2+34
  have umono {i v:ℕ} (h:i≤v) : U i≤U v := by dsimp [U];gcongr
  have poly : 2*U (4*N) ≤ (2:ℝ)^T := by
    dsimp [U,N,T];push_cast
    rw [pow_add,Nat.mul_comm 2 j,pow_mul]
    norm_num
    have h : (1:ℝ)≤2^j := one_le_pow₀ (by norm_num)
    nlinarith only [sq_nonneg ((2:ℝ)^j-1),h]
  have Dbound : D≤2^T := by
    apply Finset.sup_le
    intro i hi
    have ub : G i≤U (4*N) := (bound i).trans (umono (Finset.mem_Ico.mp hi).2.le)
    exact_mod_cast (show (g i:ℝ)≤(2:ℝ)^T by linarith only [st i,(pos (i+1)).le,ub,poly])
  have lg : D.log2≤T := by
    by_contra! ht
    by_cases z:D=0
    · simp [z] at ht
    · have p := Nat.log2_self_le z
      have bad := Nat.pow_lt_pow_right (by decide : 1<2) ht
      omega
  have end_le : s+b+T≤4*N := by
    have space := room j hj
    dsimp [N,b,T] at *
    omega
  have last : G (s+b+T)≤(2:ℝ)^T := by
    have cap : G (s+b+T)≤U (4*N) := (bound _).trans (umono end_le)
    have nn : 0≤U (4*N) := by dsimp [U];positivity
    linarith only [cap,nn,poly]
  have run := short_gap_run G g st (s+b) T D (fun i hi => Finset.le_sup (Finset.mem_Ico.mpr
    (show N ≤ s+b+i ∧ s+b+i<4*N by change N ≤ s at low;omega)))
  have cap : G (s+b)≤(D:ℝ)+1 := by
    have d0 : (0:ℝ)≤D := Nat.cast_nonneg _
    have sc : G (s+b)-(D:ℝ)≤1 := le_of_mul_le_mul_left
      (show (2:ℝ)^T*(G (s+b)-D)≤(2:ℝ)^T*1 by linarith only [run,last,d0]) (by positivity)
    linarith only [sc]
  have db : D+1 ≤ (2:ℕ)^(D.log2+1) := Nat.lt_log2_self
  have budget : (64:ℝ)*(D+1)≤(2:ℝ)^b := by
    change (64:ℝ)*(D+1)≤2^(6+(D.log2+1))
    rw [pow_add]; norm_num
    exact_mod_cast db
  change G (s+b)≤(2:ℝ)^b/64
  linarith only [budget,cap]

/-- The measured span suffices to bound the sum of ALL discarded tails.
No bound on the largest gap in the input band is needed for either test. -/
theorem band_budget (j k : ℕ) (hj : 8 ≤ j) (hk : k ≤ 2^j)
    (G : ℕ → ℝ) (pos : ∀ n, 0 < G n)
    (st : ∀ n, G (n+1) = 2*G n - ((Nat.nth Nat.Prime (n+1)-Nat.nth Nat.Prime n : ℕ) : ℝ))
    (bound : ∀ n, G n ≤ 17*((n:ℝ)+4)^2+34) :
    let N := 2^j
    let p := Nat.nth Nat.Prime
    (∑ i ∈ Finset.range N, G (N+i+k)) ≤ ((p (4*N)-p N+1 : ℕ):ℝ) := by
  let N := 2^j
  let p := Nat.nth Nat.Prime
  let Y (n : ℕ) := (p n:ℝ) + G n
  let T := 2*j+12
  let U (i : ℕ) := 17*((i:ℝ)+4)^2+34
  have hp : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have step (n : ℕ) : Y (n+1) = 2*Y n - p n := by
    dsimp only [Y]
    rw [st, Nat.cast_sub (hp.monotone (Nat.le_succ n))]
    unfold p
    ring
  have sum (m : ℕ) : (∑ i ∈ Finset.range m, G (N+i+k)) + Y (N+k) = Y (N+m+k) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, show N+(m+1)+k=N+m+k+1 by omega, step]
      have h : Y (N+m+k) = (p (N+m+k):ℝ) + G (N+m+k) := rfl
      linarith only [ih,h]
  have room' : N+N+k+T ≤ 4*N := by
    have := room j hj
    dsimp [N,T]
    omega
  have poly : 2*U (4*N) ≤ (2:ℝ)^T := by
    dsimp [U,N,T]
    push_cast
    rw [pow_add,Nat.mul_comm 2 j,pow_mul]
    norm_num
    have h : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
    nlinarith only [sq_nonneg ((2:ℝ)^j-1),h]
  have gy : G (N+N+k+T) ≤ U (4*N) :=
    (bound _).trans (by dsimp only [U]; gcongr)
  have last : Y (N+N+k+T) - p (4*N) ≤ (2:ℝ)^T := by
    have a : (p (N+N+k+T):ℝ) ≤ p (4*N) := by exact_mod_cast hp.monotone room'
    have h : 0 ≤ U (4*N) := by dsimp [U]; positivity
    dsimp only [Y]
    linarith only [a,h,poly,gy]
  have run := short_gap_run Y p step (N+N+k) T (p (4*N))
    (fun i hi => hp.monotone (by omega))
  have small : Y (N+N+k) - p (4*N) ≤ 1 :=
    le_of_mul_le_mul_left ((run.trans last).trans (mul_one ((2:ℝ)^T)).symm.le) (by positivity)
  have first : (p N:ℝ) ≤ Y (N+k) := by
    have a : (p N:ℝ) ≤ p (N+k) := by exact_mod_cast hp.monotone (Nat.le_add_right _ _)
    exact a.trans (le_add_of_nonneg_right (pos _).le)
  change (∑ i ∈ Finset.range N, G (N+i+k)) ≤ ((p (4*N)-p N+1 : ℕ):ℝ)
  rw [Nat.cast_add,Nat.cast_sub (hp.monotone (by omega : N ≤ 4*N)),Nat.cast_one]
  linarith only [sum N,small,first]

/-- If Q x = w + t, the difference between the positive residue and t
measures the distance from x to an integer, with its sign retained. -/
private theorem residue_eq {Q w : ℕ} {x t : ℝ} (hQ : 0 < Q)
    (hw : (Q:ℝ)*x-t = w) :
    ((Q-w%Q:ℕ):ℝ)-t = (Q:ℝ)*(((w/Q:ℕ):ℝ)+1-x) := by
  have div : ((w%Q:ℕ):ℝ) + (Q:ℝ)*((w/Q:ℕ):ℝ) = w := by
    exact_mod_cast Nat.mod_add_div w Q
  rw [Nat.cast_sub (Nat.mod_lt _ hQ).le]
  linarith only [div,hw]

theorem integer_cost {Q w : ℕ} {x t : ℝ} (hQ : 0 < Q) (ht : 0 < t)
    (hw : (Q:ℝ)*x-t = w) (hx : ∃ z : ℤ, x = z) : ((Q-w%Q:ℕ):ℝ) ≤ t := by
  obtain ⟨z,rfl⟩ := hx
  have q : (0:ℝ) < Q := by exact_mod_cast hQ
  have hdiv : (Q:ℝ)*((w/Q:ℕ):ℝ) ≤ w := by
    exact_mod_cast Nat.mul_div_le w Q
  have below : ((w/Q:ℕ):ℝ) < z := lt_of_mul_lt_mul_left
    (show (Q:ℝ)*((w/Q:ℕ):ℝ) < (Q:ℝ)*z by linarith) q.le
  have int_step (v : ℕ) (h : (v:ℝ) < z) : (v:ℝ)+1 ≤ z := by
    have e : (v:ℤ) < z := by exact_mod_cast h
    exact_mod_cast (show (v:ℤ)+1 ≤ z by omega)
  have next := int_step _ below
  have cut := mul_nonpos_of_nonneg_of_nonpos q.le (sub_nonpos.mpr next)
  exact sub_nonpos.mp ((residue_eq hQ hw).le.trans cut)

theorem lattice_cost {d Q w : ℕ} {x t : ℝ} (hd : 0 < d)
    (hQ : 0 < Q) (ht : 0 < t) (hw : (Q:ℝ)*x-t = w)
    (hx : ∃ u : ℤ, (d:ℝ)*x = u) (hn : ∀ z : ℤ, x ≠ z) :
    (Q:ℝ) ≤ (d:ℝ)*(((Q-w%Q:ℕ):ℝ)+t) := by
  obtain ⟨u,hu⟩ := hx
  let z : ℤ := ((w/Q:ℕ):ℤ)+1
  let b : ℤ := (d:ℤ)*z-u
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have bne : b ≠ 0 := by
    intro he
    have same : (d:ℝ)*z = u := by exact_mod_cast (sub_eq_zero.mp he : (d:ℤ)*z = u)
    exact hn z (mul_left_cancel₀ hp.ne' (hu.trans same.symm))
  have eq : (d:ℝ)*(((Q-w%Q:ℕ):ℝ)-t) = (Q:ℝ)*b := by
    rw [residue_eq hQ hw]
    simp only [b,z,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_add,Int.cast_one]
    linear_combination -(Q:ℝ)*hu
  have positive : (0:ℤ) < |b| := abs_pos.mpr bne
  have ab : (1:ℝ) ≤ |(b:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |b| by omega)
  calc
    (Q:ℝ) ≤ (Q:ℝ)*|(b:ℝ)| := by simpa using mul_le_mul_of_nonneg_left ab (Nat.cast_nonneg (α := ℝ) Q)
    _ = (d:ℝ)*|((Q-w%Q:ℕ):ℝ)-t| := by
      have h := congrArg (fun y : ℝ => |y|) eq.symm
      simpa only [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) Q), abs_of_pos hp] using h
    _ ≤ _ := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (Q-w%Q)], by linarith⟩) hp.le

/-- A bound for the reciprocal statistic on any finite collection of words,
provided the missing terminal heights have total mass at most B. -/
theorem reciprocal_bound (N Q B d : ℕ) (r : ℕ → ℕ) (t : ℕ → ℝ)
    (hN : 0 < N) (hB : 0 < B) (ht : ∀ i, 0 < t i)
    (hcost : ∀ i, (Q:ℝ) ≤ (d:ℝ)*((r i:ℝ)+t i))
    (hbudget : (∑ i ∈ Finset.range N, t i) ≤ (B:ℝ)) :
    (∑ i ∈ Finset.range N, (Q:ℝ)/((N*r i+B:ℕ):ℝ)) ≤ ((2*d:ℕ):ℝ) := by
  have posN : (0:ℝ) < N := by exact_mod_cast hN
  have posB : (0:ℝ) < B := by exact_mod_cast hB
  have each (i : ℕ) :
      (Q:ℝ)/((N*r i+B:ℕ):ℝ) ≤ (d:ℝ)*(1/(N:ℝ)+t i/B) := by
    push_cast
    refine le_trans (div_le_div_of_nonneg_right (hcost i) (by positivity)) ?_
    have extra : 0 ≤ (B:ℝ)^2 + (N:ℝ)^2*r i*t i := by
      have := ht i
      positivity
    field_simp
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) extra]
  refine le_trans (Finset.sum_le_sum (fun i _ => each i)) ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← Finset.sum_div]
  have tr : (∑ i ∈ Finset.range N, t i)/(B:ℝ) ≤ 1 := (div_le_one posB).mpr hbudget
  rw [mul_one_div_cancel posN.ne']
  push_cast
  linarith only [mul_le_mul_of_nonneg_left tr (Nat.cast_nonneg (α := ℝ) d)]

private theorem test_length (j : ℕ) (hj : 8 ≤ j) :
    j.log2 + (j.log2+1).log2 + 4 ≤ 2^j := by
  have := room j hj
  have hh := Nat.log2_le_self j
  have hhh := Nat.log2_le_self (j.log2+1)
  omega

/-- An integer height would propagate forever. The ordinary sum test
excludes this even if that first integer height occurs very late. -/
theorem no_integer (large : H1) (G : ℕ → ℝ) (pos : ∀ n, 0 < G n)
    (st : ∀ n, G (n+1) = 2*G n - ((Nat.nth Nat.Prime (n+1)-Nat.nth Nat.Prime n : ℕ) : ℝ))
    (bound : ∀ n, G n ≤ 17*((n:ℝ)+4)^2+34) :
    ∀ n : ℕ, ∀ z : ℤ, G n ≠ z := by
  intro n z hz
  let p := Nat.nth Nat.Prime
  let g (i : ℕ) := p (i+1)-p i
  have late (u : ℕ) (hu : n ≤ u) : ∃ v : ℤ, G u = v := by
    induction u,hu using Nat.le_induction with
    | base => exact ⟨z,hz⟩
    | succ i _ ih =>
      obtain ⟨v,hv⟩ := ih
      refine ⟨2*v-(g i:ℤ), ?_⟩
      rw [st,hv]
      push_cast
      rfl
  obtain ⟨j,hj,hbig⟩ := large n
  let N := 2^j
  let k := j.log2 + (j.log2+1).log2 + 4
  let Q : ℕ := 2^k
  let w (a : ℕ) := ∑ i ∈ Finset.range k, 2^(k-1-i)*g (a+i)
  let r (i : ℕ) := Q - w (N+i) % Q
  let B := p (4*N)-p N+1
  have hn : n ≤ N := (le_trans (le_max_left _ _) hj).trans Nat.lt_two_pow_self.le
  have hj8 : 8 ≤ j := le_trans (le_max_right _ _) hj
  have cost (i : ℕ) : (r i:ℝ) ≤ G (N+i+k) := by
    have eq : (Q:ℝ)*G (N+i)-G (N+i+k) = w (N+i) := by
      simpa only [Q,Nat.cast_pow,Nat.cast_ofNat,w] using fold_identity G g (N+i) k st
    exact integer_cost (by dsimp [Q]; positivity) (pos _) eq (late _ (by omega))
  have small : (∑ i ∈ Finset.range N, (r i:ℝ)) ≤ (B:ℝ) :=
    (Finset.sum_le_sum (fun i _ => cost i)).trans
      (band_budget j k hj8 (test_length j hj8) G pos st bound)
  change B < ∑ i ∈ Finset.range N, r i at hbig
  exact (not_lt_of_ge small) (by exact_mod_cast hbig)

/-- On a rational orbit that avoids the integers, the numerator of every
nonzero displacement from an integer is at least one in absolute value.
The reciprocal test contradicts the resulting uniform bound. -/
theorem irrational_initial (large : H1) (diverges : H2)
    (G : ℕ → ℝ) (pos : ∀ n, 0 < G n)
    (st : ∀ n, G (n+1) = 2*G n - ((Nat.nth Nat.Prime (n+1)-Nat.nth Nat.Prime n : ℕ) : ℝ))
    (bound : ∀ n, G n ≤ 17*((n:ℝ)+4)^2+34) : Irrational (G 0) := by
  have nonint := no_integer large G pos st bound
  by_contra rational
  obtain ⟨x,hx⟩ := exists_rat_of_not_irrational rational
  let p := Nat.nth Nat.Prime
  let g (i : ℕ) := p (i+1)-p i
  let d := x.den
  have hd : 0 < d := x.den_pos
  have lattice (n : ℕ) : ∃ v : ℤ, (d:ℝ)*G n = v := by
    induction n with
    | zero =>
      refine ⟨x.num,?_⟩
      rw [hx,Rat.cast_def]
      unfold d
      field_simp [show (x.den:ℝ) ≠ 0 by exact_mod_cast x.den_nz]
    | succ n ih =>
      obtain ⟨v,hv⟩ := ih
      refine ⟨2*v-(d:ℤ)*(g n:ℤ),?_⟩
      rw [show G (n+1)=2*G n-(g n:ℝ) from st n]
      push_cast
      linear_combination 2*hv
  obtain ⟨j,hj,hit⟩ := diverges (2*d)
  let N := 2^j
  let k := j.log2 + (j.log2+1).log2 + 4
  let Q : ℕ := 2^k
  let w (a : ℕ) := ∑ i ∈ Finset.range k, 2^(k-1-i)*g (a+i)
  let r (i : ℕ) := Q - w (N+i) % Q
  let B := p (4*N)-p N+1
  let t (i : ℕ) := G (N+i+k)
  have cost (i : ℕ) : (Q:ℝ) ≤ (d:ℝ)*((r i:ℝ)+t i) := by
    have eq : (Q:ℝ)*G (N+i)-G (N+i+k) = w (N+i) := by
      simpa only [Q,Nat.cast_pow,Nat.cast_ofNat,w] using fold_identity G g (N+i) k st
    exact lattice_cost hd (by dsimp [Q]; positivity) (pos _) eq (lattice _) (nonint _)
  have upper := reciprocal_bound N Q B d r t (by dsimp [N]; positivity)
    (by dsimp [B]; omega) (fun _ => pos _) cost
    (band_budget j k hj (test_length j hj) G pos st bound)
  exact (not_lt_of_ge upper) hit

/-- A discrepancy at most 5/16 at successive doublings forces the nearest
integer to double, since 3 * (5/16) is strictly less than one. -/
private theorem doubles (y:ℝ) (a b:ℤ) (one:|y-a|≤(5/16)) (two:|2*y-b|≤(5/16)) : b=2*a := by
  obtain ⟨o₁,o₂⟩ := abs_le.mp one
  obtain ⟨t₁,t₂⟩ := abs_le.mp two
  have lb : 2*a-1<b := by exact_mod_cast (show 2*(a:ℝ)-1<(b:ℝ) by linarith)
  have ub : b<2*a+1 := by exact_mod_cast (show (b:ℝ)<2*(a:ℝ)+1 by linarith)
  omega

private theorem quiet_tightens (y:ℝ) (l:ℕ)
    (h : ∀ k≤l, ∃ z:ℤ, |(2:ℝ)^k*y-z|≤5/16) :
    ∃ p:ℤ, (2:ℝ)^l*|y-p|≤(5/16) := by
  obtain ⟨p,hp⟩ := h 0 (by omega)
  have base : |y-p|≤(5/16) := by simpa using hp
  have run (k:ℕ) (hk:k≤l) : |(2:ℝ)^k*y-(((2:ℤ)^k*p:ℤ):ℝ)|≤(5/16) := by
    induction k with
    | zero => simpa using base
    | succ k ih =>
      obtain ⟨b,hb⟩ := h (k+1) hk
      have near : |2*((2:ℝ)^k*y)-b|≤(5/16) := by
        convert hb using 2
        rw [pow_succ];ring
      have hit := doubles ((2:ℝ)^k*y) ((2:ℤ)^k*p) b (ih (by omega)) near
      rw [show (2:ℤ)^(k+1)*p=2*((2:ℤ)^k*p) by rw [pow_succ];ring,←hit]
      exact hb
  refine ⟨p,?_⟩
  have e := run l (le_refl _)
  push_cast at e
  rw [←mul_sub,abs_mul,abs_of_pos (show 0<(2:ℝ)^l by positivity)] at e
  exact e

/-- The real denominators q_j need not divide each other. Common scaling
u*q_j=v*q_{j+1} suffices with u and v bounded by the two block lengths' powers. -/
private theorem rational_of_blocks (x:ℝ) (q l:ℕ→ℕ) (pos : ∀ j,0<q j)
    (align : ∀ j, ∃ u v:ℕ, 0<u ∧ 0<v ∧ u*q j=v*q (j+1) ∧ u≤2^(l j) ∧ v≤2^(l (j+1)))
    (unbounded : ∀ B:ℕ, ∃ j, B≤q j*2^(l j))
    (small : ∀ j, ∀ k≤l j, ∃ z:ℤ, |(2:ℝ)^k*((q j:ℝ)*x)-z|≤5/16) : ∃ r:ℚ, x=(r:ℝ) := by
  choose p hp using fun j => quiet_tightens ((q j:ℝ)*x) (l j) (small j)
  let r : ℚ := (p 0:ℚ)/(q 0:ℚ)
  have glued (j:ℕ) : (q j:ℝ)*(r:ℝ)=(p j:ℝ) := by
    induction j with
    | zero =>
      dsimp [r]; push_cast
      field_simp [show (q 0:ℝ)≠0 by exact_mod_cast (pos 0).ne']
    | succ j ih =>
      obtain ⟨u,v,_,vpos,eq,ule,vle⟩ := align j
      have qr : (u:ℝ)*q j=(v:ℝ)*q (j+1) := by exact_mod_cast eq
      have err (k a:ℕ) (ha:a≤2^(l k)) : |(a:ℝ)*((q k:ℝ)*x-p k)|≤(5/16) := by
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg a)]
        exact (mul_le_mul_of_nonneg_right (show (a:ℝ)≤(2:ℝ)^(l k) by exact_mod_cast ha) (abs_nonneg _)).trans (hp k)
      have e1 := err j u ule
      have e2 := err (j+1) v vle
      have dd : |(u:ℝ)*p j-(v:ℝ)*p (j+1)|≤5/8 := by
        rw [show (u:ℝ)*p j-(v:ℝ)*p (j+1)=(v:ℝ)*((q (j+1):ℝ)*x-p (j+1))-(u:ℝ)*((q j:ℝ)*x-p j) by
          linear_combination x*qr]
        linarith only [abs_sub ((v:ℝ)*((q (j+1):ℝ)*x-p (j+1))) ((u:ℝ)*((q j:ℝ)*x-p j)),e1,e2]
      have ig : |(u:ℤ)*p j-(v:ℤ)*p (j+1)|<1 := by
        exact_mod_cast (show |(u:ℝ)*p j-(v:ℝ)*p (j+1)|<1 by linarith only [dd])
      have equal : (u:ℤ)*p j=(v:ℤ)*p (j+1) := by
        apply sub_eq_zero.mp
        apply abs_eq_zero.mp
        exact le_antisymm (by omega) (abs_nonneg _)
      have er : (u:ℝ)*p j=(v:ℝ)*p (j+1) := by exact_mod_cast equal
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr vpos.ne' : (v:ℝ)≠0)
      rw [←mul_assoc,←qr,mul_assoc,ih,er]
  refine ⟨r,?_⟩
  by_contra ne
  have ep : 0 < |x-(r:ℝ)| := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨B,big⟩ := exists_nat_gt (1/|x-(r:ℝ)|)
  obtain ⟨j,scale⟩ := unbounded B
  have strict := (div_lt_iff₀ ep).mp big
  have hscale : (B:ℝ) ≤ (q j:ℝ)*(2:ℝ)^(l j) := by exact_mod_cast scale
  have pay := mul_le_mul_of_nonneg_right hscale ep.le
  have bound := hp j
  rw [←glued j,←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (q j))] at bound
  linarith only [strict,pay,bound]


theorem rational_of_lag_blocks (x:ℝ) (N H : ℕ→ℕ)
    (grow : ∀ j, N (j+1)=2*N j) (large : ∀ B:ℕ, ∃ j, B≤N j)
    (pos : ∀ j,0<H j) (localSize : ∀ j, H j≤N j ∧ H (j+1)≤N j)
    (observed : ∀ j, ∀ n : ℕ, N j ≤ n → n ≤ 3*N j →
      ∃ z:ℤ, |(2:ℝ)^n*((2:ℝ)^(H j)-1)*x-z|≤5/16) : ∃ r:ℚ,x=(r:ℝ) := by
  let D (j:ℕ) := (2:ℕ)^(H j)-1
  let q (j:ℕ) := (2:ℕ)^(N j)*D j
  have Dpos (j:ℕ) : 0<D j := Nat.sub_pos_of_lt (by
    have h := Nat.pow_lt_pow_right (by decide : 1<2) (pos j)
    simpa using h)
  apply rational_of_blocks x q (fun j => 2*N j) (fun j => Nat.mul_pos (by positivity) (Dpos j))
  · intro j
    refine ⟨(2:ℕ)^(N j)*D (j+1),D j,Nat.mul_pos (by positivity) (Dpos _),Dpos j,?_,?_,?_⟩
    · dsimp [q];rw [grow, two_mul (N j),pow_add];ring
    · have e : D (j+1)≤2^(N j) := (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (localSize j).2)
      simpa only [two_mul (N j),pow_add] using Nat.mul_le_mul_left (2^(N j)) e
    · have e := (localSize j).1
      have g := grow j
      apply (Nat.sub_le _ _).trans
      exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro B
    obtain ⟨j,hj⟩ := large B
    refine ⟨j,hj.trans ?_⟩
    have one := Dpos j
    have h1 : N j ≤ (2:ℕ)^(N j) := (Nat.lt_two_pow_self).le
    have h2 : (2:ℕ)^(N j) ≤ q j := Nat.le_mul_of_pos_right _ one
    exact (h1.trans h2).trans (Nat.le_mul_of_pos_right _ (by positivity))
  · intro j k hk
    have h := observed j (N j+k) (by omega) (by omega)
    obtain ⟨z,hz⟩ := h
    refine ⟨z,?_⟩
    have Dlow : 1≤(2:ℕ)^(H j) := Nat.succ_le_of_lt (by positivity)
    dsimp [q,D]
    push_cast [Nat.cast_sub Dlow]
    rw [pow_add] at hz
    convert hz using 2
    ring

/-- If a lag never fires in a band, every exact probe in the band
is within 5/16 of an integer. The two truncation errors have the same sign. -/
theorem quiet_band (G : ℕ → ℝ) (g : ℕ → ℕ)
    (pos : ∀ n, 0 < G n) (st : ∀ n, G (n+1)=2*G n-(g n:ℝ))
    (bound : ∀ n, G n ≤ 17*((n:ℝ)+4)^2+34)
    (j h : ℕ) (hj : 8 ≤ j) (hs : 2*h ≤ 2^j)
    (quiet :
      let N := 2^j
      let b := 6 + (((Finset.Ico N (4*N)).sup g).log2 + 1)
      let Q : ℕ := 2^b
      let w (n : ℕ) := ∑ i ∈ Finset.range b, 2^(b-1-i)*g (n+i)
      ∀ n : ℕ, N ≤ n → n ≤ 3*N →
        let r : ℤ := ((w n:ℤ) - w (n+h)) % (Q:ℤ)
        4*min r ((Q:ℤ)-r) ≤ (Q:ℤ)) :
    ∀ n : ℕ, 2^j ≤ n → n ≤ 3*2^j →
      ∃ z : ℤ, |(2:ℝ)^n*((2:ℝ)^h-1)*G 0-z| ≤ 5/16 := by
  intro n hn hu
  let N := 2^j
  let b := 6 + (((Finset.Ico N (4*N)).sup g).log2 + 1)
  let Q : ℕ := 2^b
  let w (a : ℕ) := ∑ i ∈ Finset.range b, 2^(b-1-i)*g (a+i)
  let v : ℤ := (w n:ℤ) - w (n+h)
  have hp : (0:ℤ) < Q := by dsimp [Q]; positivity
  have qp : (0:ℝ) < Q := by exact_mod_cast hp
  have small : 4*min (v%(Q:ℤ)) ((Q:ℤ)-v%(Q:ℤ)) ≤ (Q:ℤ) := quiet n hn hu
  have rem := Int.emod_add_mul_ediv v (Q:ℤ)
  have lo : 0 ≤ v%(Q:ℤ) := Int.emod_nonneg _ hp.ne'
  have hi : v%(Q:ℤ) < (Q:ℤ) := Int.emod_lt_of_pos _ hp
  obtain ⟨a,ha⟩ : ∃ a : ℤ, 4*|v-(Q:ℤ)*a| ≤ (Q:ℤ) := by
    rcases le_total (v%(Q:ℤ)) ((Q:ℤ)-v%(Q:ℤ)) with hl | hr
    · rw [min_eq_left hl] at small
      refine ⟨v/(Q:ℤ),?_⟩
      rw [show v-(Q:ℤ)*(v/(Q:ℤ))=v%(Q:ℤ) by omega,abs_of_nonneg lo]
      exact small
    · rw [min_eq_right hr] at small
      refine ⟨v/(Q:ℤ)+1,?_⟩
      rw [mul_add,mul_one,abs_of_nonpos (by omega)]
      omega
  have close : 4*|(w n:ℝ)-w (n+h)-(Q:ℝ)*a| ≤ Q := by
    have e : 4*|(v:ℝ)-(Q:ℝ)*a| ≤ Q := by exact_mod_cast ha
    simpa only [v,Int.cast_sub,Int.cast_natCast] using e
  have eq (s : ℕ) : (Q:ℝ)*G s-G (s+b)=w s := by
    simpa only [Q,Nat.cast_pow,Nat.cast_ofNat,w] using fold_identity G g s b st
  have end₁ : G (n+b) ≤ (Q:ℝ)/64 := by
    simpa [Q,b,N] using terminal_control G g j n pos st bound hj hn (by omega)
  have end₂ : G (n+h+b) ≤ (Q:ℝ)/64 := by
    simpa [Q,b,N] using terminal_control G g j (n+h) pos st bound hj (by omega) (by omega)
  have near : |G n-G (n+h)-a| ≤ 5/16 := by
    apply le_of_mul_le_mul_left _ qp
    rw [← abs_of_pos qp,← abs_mul,abs_of_pos qp]
    apply abs_le.mpr
    constructor <;> linarith only [close,eq n,eq (n+h),end₁,end₂,pos (n+b),pos (n+h+b),
      le_abs_self ((w n:ℝ)-w (n+h)-(Q:ℝ)*a),neg_le_abs ((w n:ℝ)-w (n+h)-(Q:ℝ)*a)]
  let A (s : ℕ) := ∑ i ∈ Finset.range s, 2^(s-1-i)*g i
  have init (s : ℕ) : (2:ℝ)^s*G 0-G s = A s := by
    simpa only [A,Nat.zero_add] using fold_identity G g 0 s st
  refine ⟨(A (n+h):ℤ)-A n-a,?_⟩
  have rewritePhase :
      (2:ℝ)^n*(2^h-1)*G 0-(((A (n+h):ℤ)-A n-a:ℤ):ℝ) =
        -(G n-G (n+h)-a) := by
    have hh := init (n+h)
    rw [pow_add] at hh
    push_cast
    linear_combination hh - init n
  rw [rewritePhase,abs_neg]
  exact near

theorem main : H1 → H2 → OMA.R_Erdos251_erdos_251_R3.H1 := by
  intro large diverges
  obtain ⟨G,pos,st,bound⟩ := tails
  have irr := irrational_initial large diverges G pos st bound
  let p := Nat.nth Nat.Prime
  let g (i : ℕ) := p (i+1)-p i
  by_contra fail
  unfold OMA.R_Erdos251_erdos_251_R3.H1 at fail
  push Not at fail
  obtain ⟨s,all⟩ := fail
  let a := max s 8
  have family (j : ℕ) : ∃ h : ℕ, 0 < h ∧ 2*h ≤ 2^(a+j) ∧
        ∀ n : ℕ, 2^(a+j) ≤ n → n ≤ 3*2^(a+j) →
          ∃ z : ℤ, |(2:ℝ)^n*(2^h-1)*G 0-z| ≤ 5/16 := by
    have miss := all (a+j) (by dsimp [a]; omega)
    dsimp only at miss
    push Not at miss
    obtain ⟨h,hpos,hs,quiet⟩ := miss
    exact ⟨h,hpos,hs,quiet_band G g pos st bound (a+j) h (by dsimp [a]; omega) hs quiet⟩
  choose lag spec using family
  obtain ⟨r,eq⟩ := rational_of_lag_blocks (G 0) (fun j => 2^(a+j)) lag
    (fun j => by rw [← Nat.add_assoc,pow_succ,mul_comm])
    (fun B => ⟨B,(Nat.le_add_left B a).trans Nat.lt_two_pow_self.le⟩)
    (fun j => (spec j).1) (fun j => by
      have u := (spec j).2.1
      have v := (spec (j+1)).2.1
      rw [← Nat.add_assoc,pow_succ] at v
      omega)
    (fun j => (spec j).2.2)
  exact irr.ne_rat r eq

end OMA.R_Erdos251_erdos_251_R3_H1_R1
