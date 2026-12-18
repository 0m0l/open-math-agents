import OMAStatements.S_oeis_a246780

/-! Chebyshev’s elementary lower bound for the prime-counting function removes the separate Dusart density assumption. The only infinite hypothesis is the short-interval prime-gap estimate from Dusart, Proposition 6.8. All first sixteen records are certified here. The finite hypothesis between prime indices 31 and 33609 has a reproducible integer certificate. -/

namespace PrimeRecordR3Combinatorics
open OMA.S_oeis_a246780

/- Later integer prime-root values can rise by at most one in a single step. -/


/- The starting point of the consecutive records, including the preceding prefix. -/


lemma nth_bound : ∀ n : ℕ, n+1 ≤ Nat.nth Nat.Prime n := by
  intro n
  induction n with
  | zero => simp
  | succ i ih =>
    have h : Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i+1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
    exact (Nat.succ_le_succ ih).trans h

lemma unbounded (v i : ℕ) : ∃ n : ℕ, i < n ∧ v < b n := by
  obtain ⟨m,hm⟩ := exists_nat_gt (Real.exp ((v:ℝ)+2))
  let n := max m i + 1
  let P := Nat.nth Nat.Prime (n-1)
  have hn : 0 < n := by dsimp [n]; omega
  have hnP : n ≤ P := by
    have h := nth_bound (n-1)
    dsimp only [P]; omega
  have hP : (0:ℝ) < P := Nat.cast_pos.mpr (by omega)
  have hnr : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hnl : (n:ℝ) ≤ P := by exact_mod_cast hnP
  have hmi : m < n := by dsimp [n]; omega
  have hl : (v:ℝ)+2 < Real.log P := by
    apply (Real.lt_log_iff_exp_lt hP).mpr
    exact hm.trans_le (by exact_mod_cast (show m ≤ P by omega))
  have hpow : (P:ℝ) + Real.log P ≤ (P:ℝ)^(1+1/(n:ℝ)) := by
    rw [Real.rpow_add hP,Real.rpow_one,Real.rpow_def_of_pos hP]
    have e := Real.add_one_le_exp (Real.log (P:ℝ)*(1/(n:ℝ)))
    have hlog : 0 ≤ Real.log P := by linarith
    have hmul := mul_le_mul_of_nonneg_left e hP.le
    have hnle : Real.log P ≤ (P:ℝ)*(Real.log P*(1/(n:ℝ))) := by
      rw [show (P:ℝ)*(Real.log P*(1/(n:ℝ))) = ((P:ℝ)*Real.log P)/(n:ℝ) by ring]
      apply (le_div_iff₀ hnr).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hnl hlog]
    linarith
  have hc : P+v+1 ≤ ⌊(P:ℝ)^(1+1/(n:ℝ))⌋₊ := by
    apply (Nat.le_floor_iff (Real.rpow_nonneg hP.le _)).mpr
    push_cast
    linarith
  refine ⟨n,by dsimp [n]; omega,?_⟩
  change v < ⌊(P:ℝ)^(1+1/(n:ℝ))⌋₊ - P
  omega

lemma next_record (jump : (∀ n : ℕ, 31 ≤ n → b (n+1) ≤ b n + 1)) (early : ∀ i : ℕ, 1 ≤ i → i < 31 → b i ≤ 20)
    {v : ℕ} (hv : 21 ≤ v) (seen : ∃ i : ℕ, 1 ≤ i ∧ b i = v) :
    nextVal v = v+1 ∧ ∃ i : ℕ, 1 ≤ i ∧ b i=v+1 := by
  classical
  have mem : firstPos v ∈ {n : ℕ | 1 ≤ n ∧ b n=v} := Nat.sInf_mem seen
  obtain ⟨hpos,hval⟩ := mem
  have hlate : 31 ≤ firstPos v := by
    by_contra! h
    have hsmall := early _ hpos h
    omega
  let S := {n : ℕ | firstPos v < n ∧ v < b n}
  have hne : S.Nonempty := unbounded v (firstPos v)
  let j := sInf S
  have hj : firstPos v < j ∧ v < b j := Nat.sInf_mem hne
  have hj1 : j-1+1=j := by omega
  have hprev : b (j-1) ≤ v := by
    by_contra! h
    by_cases he : j-1=firstPos v
    · rw [he,hval] at h
      omega
    · have hprevMem : j-1 ∈ S := ⟨by omega,h⟩
      have hl : j ≤ j-1 := Nat.sInf_le hprevMem
      omega
  have hunit := jump (j-1) (by omega)
  rw [hj1] at hunit
  have eq : b j=v+1 := by omega
  exact ⟨eq, j, by omega, eq⟩

theorem record_formula : (∀ n : ℕ, 31 ≤ n → b (n+1) ≤ b n + 1) → (a 16 = 21 ∧ b 31 = 21 ∧ ∀ n : ℕ, 1 ≤ n → n < 31 → b n ≤ 20) → type_of% @OMA.S_oeis_a246780.main := by
  intro h1 h2 n hn
  obtain ⟨base,at31,early⟩ := h2
  have step : ∀ k : ℕ, a (16+k)=21+k ∧ ∃ i : ℕ, 1 ≤ i ∧ b i=21+k := by
    intro k
    induction k with
    | zero => exact ⟨base,31,by decide,at31⟩
    | succ k ih =>
      obtain ⟨nx,seen⟩ := next_record h1 early (show 21 ≤ 21+k by omega) ih.2
      have hchange : a (16+(k+1)) = nextVal (a (16+k)) := by
        unfold a
        rw [show 16+(k+1)-1=(16+k-1)+1 by omega]
        rfl
      rw [hchange,ih.1,nx]
      exact ⟨rfl,seen⟩
  obtain ⟨k,hk⟩ : ∃ k, n=16+k := ⟨n-16,by omega⟩
  rw [hk,(step k).1]
  omega

end PrimeRecordR3Combinatorics
namespace PrimeRecordR3Prefix
open OMA.S_oeis_a246780

lemma val_of_powers (n p v : ℕ) (hn : 0 < n) (hp : p.Prime) (hc : Nat.count Nat.Prime p=n-1)
    (lo : (p+v)^n ≤ p^(n+1)) (hi : p^(n+1) < (p+v+1)^n) : b n=v := by
  have hp0 : (0:ℝ)<p := Nat.cast_pos.mpr hp.pos
  have hn0 : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have hroot : ((p:ℝ)^(1+1/(n:ℝ)))^n = (p:ℝ)^(n+1) := by
    rw [← Real.rpow_natCast ((p:ℝ)^(1+1/(n:ℝ))) n,← Real.rpow_mul hp0.le,
      add_mul,one_mul,one_div_mul_cancel hn0.ne',← Nat.cast_add_one,Real.rpow_natCast]
  have flo : ⌊(p:ℝ)^(1+1/(n:ℝ))⌋₊=p+v := by
    apply (Nat.floor_eq_iff (Real.rpow_nonneg hp0.le _)).2
    constructor
    · by_contra! h
      have hlt := pow_lt_pow_left₀ h (Real.rpow_nonneg hp0.le _) hn.ne'
      rw [hroot] at hlt
      exact (not_lt_of_ge lo) (by exact_mod_cast hlt)
    · by_contra! h
      have hle := pow_le_pow_left₀ (show 0 ≤ ((p+v:ℕ):ℝ)+1 by positivity) h n
      rw [hroot] at hle
      exact (not_le_of_gt hi) (by exact_mod_cast hle)
  unfold b
  rw [← hc,Nat.nth_count hp,flo]
  omega



set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma table (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 31) : b n=([0, 2, 2, 3, 4, 6, 6, 8, 8, 9, 11, 11, 12, 13, 13, 13, 14, 15, 15, 16, 16, 16, 17, 17, 18, 19, 19, 19, 19, 19, 19, 21] : List ℕ).getD n 0 := by
  interval_cases n
  · change b 1=2
    exact val_of_powers 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 2=2
    exact val_of_powers 2 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 3=3
    exact val_of_powers 3 5 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 4=4
    exact val_of_powers 4 7 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 5=6
    exact val_of_powers 5 11 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 6=6
    exact val_of_powers 6 13 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 7=8
    exact val_of_powers 7 17 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 8=8
    exact val_of_powers 8 19 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 9=9
    exact val_of_powers 9 23 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 10=11
    exact val_of_powers 10 29 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 11=11
    exact val_of_powers 11 31 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 12=12
    exact val_of_powers 12 37 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 13=13
    exact val_of_powers 13 41 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 14=13
    exact val_of_powers 14 43 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 15=13
    exact val_of_powers 15 47 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 16=14
    exact val_of_powers 16 53 14 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 17=15
    exact val_of_powers 17 59 15 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 18=15
    exact val_of_powers 18 61 15 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 19=16
    exact val_of_powers 19 67 16 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 20=16
    exact val_of_powers 20 71 16 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 21=16
    exact val_of_powers 21 73 16 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 22=17
    exact val_of_powers 22 79 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 23=17
    exact val_of_powers 23 83 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 24=18
    exact val_of_powers 24 89 18 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 25=19
    exact val_of_powers 25 97 19 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 26=19
    exact val_of_powers 26 101 19 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 27=19
    exact val_of_powers 27 103 19 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 28=19
    exact val_of_powers 28 107 19 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 29=19
    exact val_of_powers 29 109 19 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 30=19
    exact val_of_powers 30 113 19 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 31=21
    exact val_of_powers 31 127 21 (by decide) (by decide) (by decide) (by decide) (by decide)

lemma next_table (v j k w : ℕ) (hj : 1 ≤ j) (hjk : j<k) (hk : k≤31)
    (valj : ([0, 2, 2, 3, 4, 6, 6, 8, 8, 9, 11, 11, 12, 13, 13, 13, 14, 15, 15, 16, 16, 16, 17, 17, 18, 19, 19, 19, 19, 19, 19, 21] : List ℕ).getD j 0=v) (valk : ([0, 2, 2, 3, 4, 6, 6, 8, 8, 9, 11, 11, 12, 13, 13, 13, 14, 15, 15, 16, 16, 16, 17, 17, 18, 19, 19, 19, 19, 19, 19, 21] : List ℕ).getD k 0=w) (hvw : v<w)
    (hfirst : ∀ i : ℕ, i < j → 1 ≤ i → ([0, 2, 2, 3, 4, 6, 6, 8, 8, 9, 11, 11, 12, 13, 13, 13, 14, 15, 15, 16, 16, 16, 17, 17, 18, 19, 19, 19, 19, 19, 19, 21] : List ℕ).getD i 0 ≠ v)
    (hwait : ∀ i : ℕ, i < k → j < i → ([0, 2, 2, 3, 4, 6, 6, 8, 8, 9, 11, 11, 12, 13, 13, 13, 14, 15, 15, 16, 16, 16, 17, 17, 18, 19, 19, 19, 19, 19, 19, 21] : List ℕ).getD i 0 ≤ v) : nextVal v=w := by
  have atj := (table j hj (by omega)).trans valj
  have atk := (table k (by omega) hk).trans valk
  have low : firstPos v ≤ j := Nat.sInf_le (show j ∈ {i : ℕ | 1 ≤ i ∧ b i = v} from ⟨hj,atj⟩)
  have firstpos : firstPos v=j := by
    have m : 1 ≤ firstPos v ∧ b (firstPos v)=v :=
      Nat.sInf_mem (show Set.Nonempty {i : ℕ | 1 ≤ i ∧ b i = v} from ⟨j,hj,atj⟩)
    by_contra ne
    exact hfirst _ (by omega) m.1 ((table _ m.1 (by omega)).symm.trans m.2)
  unfold nextVal
  rw [firstpos]
  let S := {i : ℕ | j < i ∧ v < b i}
  have memk : k ∈ S := ⟨hjk,by rwa [atk]⟩
  have leq : sInf S ≤ k := Nat.sInf_le memk
  have hx : j<sInf S ∧ v<b (sInf S) := Nat.sInf_mem ⟨k,memk⟩
  have eq : sInf S=k := by
    by_contra ne
    have t := table (sInf S) (by omega) (by omega)
    have h := hwait (sInf S) (by omega) hx.1
    omega
  change b (sInf S)=w
  rwa [eq]

theorem initial : (a 16 = 21 ∧ b 31 = 21 ∧ ∀ n : ℕ, 1 ≤ n → n < 31 → b n ≤ 20) := by
  constructor
  · change seq 15=21
    have hb : b 1=2 := table 1 (by decide) (by decide)
    have h2 : nextVal 2=3 := next_table 2 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h3 : nextVal 3=4 := next_table 3 3 4 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h4 : nextVal 4=6 := next_table 4 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h6 : nextVal 6=8 := next_table 6 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h8 : nextVal 8=9 := next_table 8 7 9 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h9 : nextVal 9=11 := next_table 9 9 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h11 : nextVal 11=12 := next_table 11 10 12 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h12 : nextVal 12=13 := next_table 12 12 13 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h13 : nextVal 13=14 := next_table 13 13 16 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h14 : nextVal 14=15 := next_table 14 16 17 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h15 : nextVal 15=16 := next_table 15 17 19 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h16 : nextVal 16=17 := next_table 16 19 22 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h17 : nextVal 17=18 := next_table 17 22 24 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h18 : nextVal 18=19 := next_table 18 24 25 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h19 : nextVal 19=21 := next_table 19 25 31 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [seq,hb,h2,h3,h4,h6,h8,h9,h11,h12,h13,h14,h15,h16,h17,h18,h19]
  · refine ⟨table 31 (by decide) (by decide),?_⟩
    intro i hi hi'
    rw [table i hi (by omega)]
    have bound : ∀ i < 31, ([0, 2, 2, 3, 4, 6, 6, 8, 8, 9, 11, 11, 12, 13, 13, 13, 14, 15, 15, 16, 16, 16, 17, 17, 18, 19, 19, 19, 19, 19, 19, 21] : List ℕ).getD i 0 ≤ 20 := by decide
    exact bound i hi'

end PrimeRecordR3Prefix
namespace PrimeRecordDensity
open Real

theorem log_bound (p : ℝ) (hp : 16384≤p) : log p ≤ sqrt p / 8 := by
  have hp0 : 0<p := by linarith
  have hs : 128 ≤ sqrt p := by
    have he := sq_sqrt hp0.le
    nlinarith only [he,hp,sqrt_nonneg p]
  have h32 : log 32 < 5 := by
    have h : (32:ℝ) = 2^5 := by norm_num
    rw [h,log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [log_two_lt_d9]
  have h := log_le_sub_one_of_pos (show 0 < sqrt p / 32 by positivity)
  rw [log_div (by positivity) (by norm_num),log_sqrt hp0.le] at h
  linarith

theorem count_density (p : ℕ) (hp : 16384≤p) : (p:ℝ) ≤ 3*(p.primeCounting:ℝ)*log p := by
  have hpr : (16384:ℝ)≤p := by exact_mod_cast hp
  have hp0 : (0:ℝ)<p := by linarith
  have hs : 128 ≤ sqrt p := by
    have he := sq_sqrt hp0.le
    nlinarith only [he,hpr,sqrt_nonneg (p:ℝ)]
  have hl := log_bound (p:ℝ) hpr
  have hb : 2*sqrt p * log p ≤ (p:ℝ)/4 := by
    nlinarith only [mul_le_mul_of_nonneg_left hl (sqrt_nonneg (p:ℝ)),sq_sqrt hp0.le]
  have h1 := log_le_sub_one_of_pos (show 0 < ((p:ℝ)+1)/(p:ℝ) by positivity)
  rw [log_div (by positivity) hp0.ne'] at h1
  have h2 : ((p:ℝ)+1)/(p:ℝ)≤2 := (div_le_iff₀ hp0).2 (by linarith)
  have hadd : log ((p:ℝ)+1) ≤ (p:ℝ)/16 := by
    nlinarith only [h1,h2,hl,hs,sq_sqrt hp0.le,sq_nonneg (sqrt p - 2)]
  have hθ := Chebyshev.theta_ge p
  have hπ := Chebyshev.theta_le_pi_mul_log p
  have h69 : (69/100:ℝ) ≤ log 2 := by linarith only [log_two_gt_d9]
  nlinarith only [hθ,hπ,mul_le_mul_of_nonneg_right h69 hp0.le,hadd,hb]
end PrimeRecordDensity

namespace PrimeRecordR3Analysis
open Real

lemma exp_increment {x y : ℝ} (h : x≤y) (hy : exp y≤2) : exp y-exp x ≤ 2*(y-x) := by
  have t := mul_le_mul_of_nonneg_left (add_one_le_exp (x-y)) (exp_pos y).le
  rw [← exp_add,show y+(x-y)=x by ring] at t
  have t2 := mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr h)
  nlinarith

lemma analytic_step (n p q : ℝ) (hn : 0<n) (hp : 16384≤p) (hord : p≤q)
    (hc : p≤3*n*log p) (hg : q-p≤p/(25*log p^2)) :
    q^(1+1/(n+1))-q < p^(1+1/n)-p+1 := by
  have hp0 : 0<p := by linarith
  have hq0 : 0<q := hp0.trans_le hord
  have hL : 1≤log p := (le_log_iff_exp_le hp0).mpr (by linarith only [exp_one_lt_three,hp])
  have hgap : (q-p)*(25*log p^2)≤p := (le_div_iff₀ (by positivity)).mp hg
  have hq2 : q≤2*p := by
    have L2 : 1≤25*log p^2 := by nlinarith only [hL,sq_nonneg (log p-1)]
    nlinarith only [hgap,mul_le_mul_of_nonneg_left L2 (sub_nonneg.mpr hord)]
  have lq : log q ≤ 2*log p := by
    have t := log_le_log hq0 hq2
    rw [log_mul (by norm_num) hp0.ne'] at t
    exact t.trans (by linarith only [hL,Real.log_two_lt_d9])
  have hsq : 12*log p^2 ≤ p := by
    have lb := PrimeRecordDensity.log_bound p hp
    have hh := sq_le_sq' (show -(sqrt p/8) ≤ log p by linarith [sqrt_nonneg p]) lb
    nlinarith only [hh,sq_sqrt hp0.le,sq_nonneg (log p)]
  have hsmall : log q / n ≤ 1/2 := by
    apply (div_le_iff₀ hn).mpr
    have hpL : (4*log p)*log p ≤ n*log p := by nlinarith only [hsq,hc]
    have := (mul_le_mul_iff_left₀ (show 0<log p by linarith)).mp hpL
    linarith
  have hy2 : exp (log q/n) ≤ 2 := by
    rw [← Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<2)]
    linarith only [hsmall,Real.log_two_gt_d9]
  have hpos : 0≤log q := log_nonneg (by linarith)
  have h1 := exp_increment (show 0≤log q/n by positivity) hy2
  rw [exp_zero] at h1
  have h2 := exp_increment (div_le_div_of_nonneg_right (log_le_log hp0 hord) hn.le) hy2
  have h3 : p*(log q-log p)≤q-p := by
    have t := log_le_sub_one_of_pos (div_pos hq0 hp0)
    rw [log_div hq0.ne' hp0.ne'] at t
    have := (le_div_iff₀ hp0).mp (show log q-log p+1≤q/p by linarith)
    nlinarith
  have h4 : (q-p)*(exp (log q/n)-1)≤(q-p)*(2*log q/n) := by
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hord)
    calc
      _ ≤ 2*(log q/n-0) := h1
      _ = _ := by ring
  have h5 : p*(exp (log q/n)-exp (log p/n))≤2*(q-p)/n := by
    have th := mul_le_mul_of_nonneg_left h2 hp0.le
    calc
      _ ≤ p*(2*(log q/n-log p/n)) := th
      _ = 2*(p*(log q-log p))/n := by ring
      _ ≤ _ := by gcongr
  have hm : q*(exp (log q/n)-1)-p*(exp (log p/n)-1) ≤ (q-p)*(6*log p)/n := by
    calc
      _ ≤ (q-p)*(2*log q/n)+2*(q-p)/n := by nlinarith only [h4,h5]
      _ = (q-p)*(2*log q+2)/n := by ring
      _ ≤ _ := by gcongr <;> linarith
  have hb : (q-p)*(6*log p)/n < 1 := by
    apply (div_lt_iff₀ hn).mpr
    have scaled : ((q-p)*(6*log p))*log p ≤ (18/25*n)*log p := by nlinarith only [hgap,hc]
    have := (mul_le_mul_iff_left₀ (show 0<log p by linarith)).mp scaled
    linarith
  have comp : exp (log q/(n+1))≤exp (log q/n) := by
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_left hpos hn (by linarith)
  rw [rpow_add hq0,rpow_one,rpow_def_of_pos hq0,rpow_add hp0,rpow_one,rpow_def_of_pos hp0]
  simp only [← div_eq_mul_one_div]
  nlinarith only [hm,hb,mul_le_mul_of_nonneg_left comp hq0.le]

end PrimeRecordR3Analysis
namespace OMA.R_oeis_a246780_R3
open OMA.S_oeis_a246780

def H1 : Prop := ∀ n : ℕ, 31 ≤ n → n < 33609 → b (n+1) ≤ b n+1

def H2 : Prop := ∀ n : ℕ, 33609 ≤ n →
  let p : ℝ := Nat.nth Nat.Prime (n-1)
  let q : ℝ := Nat.nth Nat.Prime n
  q-p ≤ p/(25*Real.log p^2)

theorem unit_steps : H1 → H2 → (∀ n : ℕ, 31 ≤ n → b (n+1) ≤ b n + 1) := by
  intro finite dusart n hn
  by_cases hcut : n<33609
  · exact finite _ hn hcut
  let P := Nat.nth Nat.Prime (n-1)
  let Q := Nat.nth Nat.Prime n
  have h := dusart n (by omega)
  change (Q:ℝ)-(P:ℝ) ≤ (P:ℝ)/(25*Real.log P^2) at h
  have hnP : n≤P := by
    have t := PrimeRecordR3Combinatorics.nth_bound (n-1)
    dsimp only [P]
    omega
  have hPbound : 16384≤P := by omega
  have hcnt : Nat.primeCounting P=n := by
    change Nat.count Nat.Prime (Nat.nth Nat.Prime (n-1)+1)=n
    rw [Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime]
    omega
  have hnum := PrimeRecordDensity.count_density P hPbound
  rw [hcnt] at hnum
  have ord : P≤Q := Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.sub_le _ _)
  have step := PrimeRecordR3Analysis.analytic_step (n:ℝ) P Q (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hPbound) (by exact_mod_cast ord) hnum h
  let hi := (Q:ℝ)^(1+1/((n:ℝ)+1))
  let lo := (P:ℝ)^(1+1/(n:ℝ))
  change hi-(Q:ℝ)<lo-(P:ℝ)+1 at step
  have hi0 : 0≤hi := Real.rpow_nonneg (Nat.cast_nonneg Q) _
  have bound : (⌊hi⌋₊:ℝ)+(P:ℝ)<(⌊lo⌋₊:ℝ)+(Q:ℝ)+2 := by
    linarith only [step,Nat.floor_le hi0,Nat.lt_floor_add_one lo]
  have bnd : ⌊hi⌋₊+P < ⌊lo⌋₊+Q+2 := by exact_mod_cast bound
  unfold b
  rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  change ⌊hi⌋₊-Q≤⌊lo⌋₊-P+1
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a246780.main :=
  fun finite gaps => PrimeRecordR3Combinatorics.record_formula (unit_steps finite gaps) PrimeRecordR3Prefix.initial

end OMA.R_oeis_a246780_R3
