import OMAReductions.R_oeis_a244041_R1

/-! The conjecture asks for a positive proportion of nonzero base-4/3 digits.
This reduction isolates integers with the lowest nonzero-digit counts at each
scale. Ties are counted together. The remaining results establish a uniform
double-logarithmic lower bound and a natural-density limit of 3/2 for the
ratio of the digit sum to the base-4/3 logarithm of its input. For background
on rational-base digit patterns see Morgenbesser, Steiner and Thuswaldner,
arXiv:1203.4919. The original statement is due to @max-otc and the
digit-count formulation to @perturbedmuffin. -/

namespace OMA.R_oeis_a244041_R1_H2_R1

open Filter
open OMA.R_oeis_a244041_R1

/-- Below half the scale index in nonzero digits, an integer belongs to a small
initial segment when all numbers below the scale limit are ranked by digit count. -/
def H1 : Prop :=
  let nz := fun n : ℕ => ((Finset.range n).filter fun i =>
    (fun m : ℕ => 3 * (m / 4))^[i] n % 4 ≠ 0).card
  ∀ k n : ℕ, 2 * nz n ≤ k →
    ((Finset.range (4^k)).filter fun m => nz m ≤ nz n).card * 2^k ≤ 7^k

/-- The uniform proportion on integers in the lowest ranks of their own scale. -/
def H2 : Prop :=
  let f := fun m : ℕ => 3 * (m / 4)
  let nz := fun n : ℕ => ((Finset.range n).filter fun i => f^[i] n % 4 ≠ 0).card
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    let k := Nat.log 4 n + 1
    ((Finset.range (4^k)).filter fun m => nz m ≤ nz n).card * 2^k ≤ 7^k →
    c * (((Finset.range n).filter fun i => f^[i] n ≠ 0).card : ℝ) ≤ nz n

private theorem sum_blocks {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ n ∈ Finset.range (m * 4), f n =
      ∑ r ∈ Finset.range 4, ∑ q ∈ Finset.range m, f (4*q+r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    simp_rw [Finset.sum_range_succ (n := m)]
    rw [Finset.sum_add_distrib]
    simp [Nat.mul_comm]

private theorem residue_sum (a b : ℕ) (ha : a % 2 = 1) :
    (∑ r ∈ Finset.range 4, (if (a*r+b) % 4 = 0 then 4 else 1 : ℕ)) = 7 := by
  let c := a % 4
  let d := b % 4
  have hc : c = 1 ∨ c = 3 := by dsimp [c]; omega
  have hd : d ≤ 3 := by dsimp [d]; omega
  have hr (r : ℕ) : (a*r+b) % 4 = (c*r+d) % 4 := by
    dsimp [c,d]
    simp [Nat.add_mod, Nat.mul_mod]
  simp_rw [hr]
  rcases hc with h | h <;> rw [h] <;> interval_cases d <;> decide

section

variable (zeros : ℕ → ℕ → ℕ) (hz : ∀ n, zeros 0 n = 0)
  (hs : ∀ i n, zeros (i+1) n = (if n % 4 = 0 then 1 else 0) + zeros i (3 * (n/4)))

include hz hs

/-- An exact moment identity on every odd arithmetic progression of length 4^k. -/
theorem zero_digit_moment (k a b : ℕ) (ha : a % 2 = 1) :
    ∑ n ∈ Finset.range (4^k), 4 ^ zeros k (a*n+b) = 7^k := by
  induction k generalizing a b with
  | zero => simp [hz]
  | succ k ih =>
    rw [pow_succ, sum_blocks]
    have inner (r : ℕ) :
        (∑ q ∈ Finset.range (4^k), 4 ^ zeros (k+1) (a*(4*q+r)+b)) =
          (if (a*r+b)%4 = 0 then 4 else 1) * 7^k := by
      have rearr (q : ℕ) : a*(4*q+r)+b = a*r+b+4*(a*q) := by ring
      have digit (q : ℕ) : (a*(4*q+r)+b)%4 = (a*r+b)%4 := by rw [rearr]; omega
      have next (q : ℕ) : 3 * ((a*(4*q+r)+b)/4) = (3*a)*q + 3*((a*r+b)/4) := by
        rw [rearr, Nat.add_mul_div_left _ _ (by decide : 0 < 4)]
        ring
      simp_rw [hs, digit, next, pow_add]
      rw [← Finset.mul_sum, ih (3*a) (3*((a*r+b)/4)) (by omega)]
      split_ifs <;> simp
    simp_rw [inner]
    rw [← Finset.sum_mul, residue_sum a b ha, pow_succ, mul_comm]

/-- At most a (7/8)^k fraction of any such progression has half or more zero digits. -/
theorem many_zero_bound (k a b : ℕ) (ha : a % 2 = 1) :
    ((Finset.range (4^k)).filter (fun n => k ≤ 2 * zeros k (a*n+b))).card * 2^k ≤ 7^k := by
  let S := (Finset.range (4^k)).filter (fun n => k ≤ 2 * zeros k (a*n+b))
  calc S.card * 2^k = ∑ _n ∈ S, 2^k := by simp
       _ ≤ ∑ n ∈ S, 4 ^ zeros k (a*n+b) := by
         apply Finset.sum_le_sum
         intro n hn
         have h := (Finset.mem_filter.mp hn).2
         calc 2^k ≤ 2^(2*zeros k (a*n+b)) := Nat.pow_le_pow_right (by decide) h
              _ = 4 ^ zeros k (a*n+b) := by rw [pow_mul]; norm_num
       _ ≤ ∑ n ∈ Finset.range (4^k), 4 ^ zeros k (a*n+b) :=
         Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
       _ = 7^k := zero_digit_moment zeros hz hs k a b ha

end


private theorem zeros_and_nonzeros (k n : ℕ) :
    let f := fun m : ℕ => 3 * (m / 4)
    let z := ((Finset.range k).filter fun i => f^[i] n % 4 = 0).card
    let nz := ((Finset.range n).filter fun i => f^[i] n % 4 ≠ 0).card
    k ≤ z + nz := by
  dsimp only
  let f := fun m : ℕ => 3 * (m / 4)
  have sub : ((Finset.range k).filter fun i => f^[i] n % 4 ≠ 0) ⊆
      ((Finset.range n).filter fun i => f^[i] n % 4 ≠ 0) := by
    intro i hi
    obtain ⟨_, h⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, h⟩
    by_contra! hi
    have h0 : f^[i] n = 0 := Nat.eq_zero_of_le_zero (by
      simpa only [Nat.sub_eq_zero_of_le hi] using iter_le n i)
    simp [h0] at h
  have tot := Finset.card_filter_add_card_filter_not
    (s := Finset.range k) (fun i => f^[i] n % 4 = 0)
  rw [Finset.card_range] at tot
  exact tot.symm.trans_le (Nat.add_le_add_left (Finset.card_le_card sub) _)

/-- The counting branch is unconditional. -/
theorem low_digit_rank : H1 := by
  let f := fun m : ℕ => 3 * (m / 4)
  let z := fun k n : ℕ => ((Finset.range k).filter fun i => f^[i] n % 4 = 0).card
  let nz := fun n : ℕ => ((Finset.range n).filter fun i => f^[i] n % 4 ≠ 0).card
  have hz : ∀ n, z 0 n = 0 := by simp [z]
  have hs (k n : ℕ) : z (k+1) n = (if n%4 = 0 then 1 else 0) + z k (3*(n/4)) := by
    simp only [z, Finset.card_filter, Finset.sum_range_succ', Function.iterate_succ_apply,
      Function.iterate_zero_apply]
    exact Nat.add_comm _ _
  change ∀ k n : ℕ, 2*nz n ≤ k →
    ((Finset.range (4^k)).filter fun m => nz m ≤ nz n).card * 2^k ≤ 7^k
  intro k n hn
  have sub : ((Finset.range (4^k)).filter fun m => nz m ≤ nz n) ⊆
      ((Finset.range (4^k)).filter fun m => k ≤ 2*z k m) := by
    intro m hm
    obtain ⟨hmem, hle⟩ := Finset.mem_filter.mp hm
    have hsum : k ≤ z k m + nz m := zeros_and_nonzeros k m
    exact Finset.mem_filter.mpr ⟨hmem, by omega⟩
  have h := many_zero_bound z hz hs k 1 0 (by decide)
  simp only [one_mul, add_zero] at h
  exact (Nat.mul_le_mul_right _ (Finset.card_le_card sub)).trans h

/-- The inclusive rank convention keeps the entire exceptional family within
the advertised budget even when many integers have the same digit count. -/
theorem small_rank_card (score : ℕ → ℕ) (k : ℕ) :
    let U := Finset.range (4^k)
    let E := U.filter (fun n => (U.filter (fun m => score m ≤ score n)).card * 2^k ≤ 7^k)
    E.card * 2^k ≤ 7^k := by
  intro U E
  by_cases he : E.Nonempty
  · obtain ⟨j, hj, hm⟩ := E.exists_max_image score he
    have sub : E ⊆ U.filter (fun m => score m ≤ score j) := by
      intro m h
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, hm m h⟩
    exact (Nat.mul_le_mul_right _ (Finset.card_le_card sub)).trans (Finset.mem_filter.mp hj).2
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]



/-- One nonzero digit can at most square the upper bound for the preceding
state. Along a run of zero digits, a factor of three enters at each step. -/
theorem uniform_growth (cost : ℕ → ℕ) (hzero : cost 0 = 0)
    (hstep : ∀ n, cost (3*(n/4)) + (if n%4 = 0 then 0 else 1) ≤ cost n)
    (n t : ℕ) (hdiv : 3^t ∣ n) :
    4 * (n * 2^t + 4) ≤ 16 ^ (2 ^ cost n) := by
  induction n using Nat.strong_induction_on generalizing t with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn, hzero]
    let s := 3*(n/4)
    have hs : s < n := by dsimp [s]; omega
    have hc := hstep n
    change cost s + _ ≤ cost n at hc
    by_cases h : n%4 = 0
    · have he : n = 4*(n/4) := by omega
      have hcop : (3^t).Coprime 4 := (by decide : Nat.Coprime 3 4).pow_left t
      have hd : 3^t ∣ n/4 := hcop.dvd_of_dvd_mul_left (he ▸ hdiv)
      have hd' : 3^(t+1) ∣ s := by
        dsimp [s]
        rw [pow_succ, Nat.mul_comm]
        exact Nat.mul_dvd_mul_left 3 hd
      have hi := ih s hs (t+1) hd'
      have he' : n ≤ 2*s := by dsimp [s]; omega
      have hcomp : n*2^t ≤ s*2^(t+1) := by
        rw [pow_succ]
        simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.mul_le_mul_right (2^t) he'
      simp [h] at hc
      exact (by omega : 4*(n*2^t+4) ≤ 4*(s*2^(t+1)+4)) |>.trans
        (hi.trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hc)))
    · have ht : 2^t ≤ n :=
        (Nat.pow_le_pow_left (by decide : 2 ≤ 3) t).trans (Nat.le_of_dvd (by omega) hdiv)
      have hi := ih s hs 0 (by simp)
      simp only [pow_zero, mul_one] at hi
      have hn' : n ≤ 2*s + 3 := by dsimp [s]; omega
      have hsq := Nat.pow_le_pow_left hn' 2
      have hmul := Nat.mul_le_mul_left n ht
      have hg : 4*(n*2^t+4) ≤ (4*(s+4))^2 := by nlinarith
      simp [h] at hc
      calc 4*(n*2^t+4) ≤ (4*(s+4))^2 := hg
           _ ≤ (16^(2^cost s))^2 := Nat.pow_le_pow_left hi 2
           _ = 16^(2^(cost s+1)) := by rw [pow_succ (2:ℕ) (cost s), pow_mul]
           _ ≤ 16^(2^cost n) :=
             Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hc)

private theorem full_count_step (n : ℕ) :
    let f := fun m : ℕ => 3*(m/4)
    let cost := fun m : ℕ => ((Finset.range m).filter fun i => f^[i] m % 4 ≠ 0).card
    cost (f n) + (if n%4 = 0 then 0 else 1) ≤ cost n := by
  let f := fun m : ℕ => 3 * (m / 4)
  let nz := fun k n : ℕ => ((Finset.range k).filter fun i => f^[i] n % 4 ≠ 0).card
  have stable (m k : ℕ) (hle : m ≤ k) : nz k m = nz m m := by
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hi⟩
      refine ⟨?_, hi⟩
      by_contra! hm
      have h0 : f^[i] m = 0 := Nat.eq_zero_of_le_zero (by
        simpa only [Nat.sub_eq_zero_of_le hm] using iter_le m i)
      simp [h0] at hi
    · exact fun h => ⟨h.1.trans_le hle, h.2⟩
  have one (k m : ℕ) : nz (k+1) m = (if m%4 = 0 then 0 else 1) + nz k (f m) := by
    simp only [nz, Finset.card_filter, Finset.sum_range_succ', Function.iterate_succ_apply,
      Function.iterate_zero_apply]
    by_cases h : m % 4 = 0 <;> simp [h, Nat.add_comm] <;>
      apply Finset.sum_congr rfl <;> intro i hi <;> split_ifs <;> simp_all
  have hstep (m : ℕ) :
      nz (f m) (f m) + (if m%4 = 0 then 0 else 1) ≤ nz m m := by
    cases m with
    | zero => simp [f, nz]
    | succ m =>
      rw [one, stable _ m (by dsimp [f]; omega)]
      omega
  exact hstep n

/-- A uniform bound for every integer, including all the sparse exceptional
ranks. The exponent is the number of nonzero digits in its whole expansion. -/
theorem size_from_nonzero_digits (n : ℕ) :
    let f := fun m : ℕ => 3 * (m / 4)
    let nz := ((Finset.range n).filter fun i => f^[i] n % 4 ≠ 0).card
    4 * (n + 4) ≤ 16 ^ (2 ^ nz) := by
  let f := fun m : ℕ => 3*(m/4)
  let cost := fun m : ℕ => ((Finset.range m).filter fun i => f^[i] m % 4 ≠ 0).card
  simpa only [pow_zero, mul_one] using
    uniform_growth cost (by simp [cost]) full_count_step n 0 (by simp)

/-- In particular there is an explicit finite search interval for any fixed
digit sum. OEIS A364779 and A364780 record the qualitative finiteness. -/
theorem size_from_digit_sum (n : ℕ) :
    4 * (n + 4) ≤ 16 ^ (2 ^ OMA.S_oeis_a244041.a n) :=
  (size_from_nonzero_digits n).trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (nonzero_le_a n)))

theorem digit_sum_tends_to_infinity : Tendsto OMA.S_oeis_a244041.a atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (16 ^ (2 ^ b) : ℕ)] with n hn
  by_contra! h
  have hpow := Nat.pow_le_pow_right (n := 16) (by decide)
    (Nat.pow_le_pow_right (n := 2) (by decide) h.le)
  have := size_from_digit_sum n
  omega

/-- The frequency of integers with at most half their scale index in nonzero
digits tends to zero over arbitrary initial intervals. -/
theorem few_nonzero_density_zero :
    let f := fun m : ℕ => 3 * (m / 4)
    let nz := fun n : ℕ => ((Finset.range n).filter fun i => f^[i] n % 4 ≠ 0).card
    Tendsto (fun N : ℕ => (((Finset.range N).filter fun n =>
      2*nz n ≤ Nat.log 4 n + 1).card : ℝ) / N) atTop (nhds 0) := by
  intro f nz
  let K := fun N => Nat.log 4 N + 1
  let E := fun N => (Finset.range N).filter fun n => 2 * nz n ≤ K n
  have bound (N : ℕ) : (E N).card * 2^(K N) ≤ 7^(K N) := by
    by_cases he : (E N).Nonempty
    · obtain ⟨j, hj, hm⟩ := (E N).exists_max_image nz he
      obtain ⟨hjN, hjc⟩ := Finset.mem_filter.mp hj
      have hjk : 2*nz j ≤ K N := hjc.trans
        (Nat.succ_le_succ (Nat.log_mono_right (Finset.mem_range.mp hjN).le))
      have sub : E N ⊆ (Finset.range (4^(K N))).filter fun m => nz m ≤ nz j := by
        intro m h
        have hmN := Finset.mem_range.mp (Finset.mem_filter.mp h).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (hmN.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 4) N)), hm m h⟩
      exact (Nat.mul_le_mul_right _ (Finset.card_le_card sub)).trans (low_digit_rank (K N) j hjk)
    · simp [Finset.not_nonempty_iff_eq_empty.mp he]
  have hk : Tendsto K atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (4^b)] with N h
    exact (Nat.le_log_of_pow_le (by decide : 1 < 4) h).trans (Nat.le_succ _)
  have hlim : Tendsto (fun N => (4:ℝ)*(7/8:ℝ)^(K N)) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (4:ℝ))).mul
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (7/8:ℝ)) (by norm_num)).comp hk)
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ hlim
  filter_upwards [eventually_ge_atTop 1] with N hn
  change ((E N).card : ℝ) / N ≤ 4*(7/8:ℝ)^(K N)
  have h1 : ((E N).card : ℝ)*2^(K N) ≤ 7^(K N) := by exact_mod_cast bound N
  have hscale : (4:ℝ)^(K N) ≤ 4*N := by
    dsimp [K]
    rw [pow_succ, mul_comm]
    gcongr
    exact_mod_cast Nat.pow_log_le_self 4 (by omega : N ≠ 0)
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [div_le_iff₀ hn', div_pow, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc ((E N).card : ℝ)*8^(K N) = (((E N).card : ℝ)*2^(K N))*4^(K N) := by
         rw [mul_assoc, ← mul_pow]; norm_num
       _ ≤ 7^(K N)*(4*N) := mul_le_mul h1 hscale (by positivity) (by positivity)
       _ = _ := by ring

/-- The same density-zero conclusion for the digit sum of OEIS A244041. -/
theorem small_digit_sum_density_zero :
    Tendsto (fun N : ℕ => (((Finset.range N).filter fun n =>
      2 * OMA.S_oeis_a244041.a n ≤ Nat.log 4 n + 1).card : ℝ) / N) atTop (nhds 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ few_nonzero_density_zero
  apply Eventually.of_forall
  intro N
  apply div_le_div_of_nonneg_right _ (by positivity)
  norm_cast
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hN, h⟩ := Finset.mem_filter.mp hn
  have := nonzero_le_a n
  exact Finset.mem_filter.mpr ⟨hN, (Nat.mul_le_mul_left 2 this).trans h⟩

private theorem four_digit_balances (a b : ℕ) (ha : a%2 = 1) :
    let w := fun r : ℕ => 2*(((a*r+b)%4 : ℕ) : ℤ)-3
    (∑ r ∈ Finset.range 4, w r) = 0 ∧ (∑ r ∈ Finset.range 4, w r ^ 2) = 20 := by
  let c := a%4
  let d := b%4
  have hc : c = 1 ∨ c = 3 := by dsimp [c]; omega
  have hd : d ≤ 3 := by dsimp [d]; omega
  have hr (r : ℕ) : (a*r+b)%4 = (c*r+d)%4 := by dsimp [c,d]; simp [Nat.add_mod, Nat.mul_mod]
  dsimp only
  simp_rw [hr]
  rcases hc with h | h <;> rw [h] <;> interval_cases d <;> decide

/-- Twice the sum of the first k digits minus 3k has mean zero and mean
square 5k on every odd-step arithmetic progression of length 4^k. -/
theorem centered_moments (s : ℕ → ℕ → ℤ) (hz : ∀ n, s 0 n = 0)
    (hs : ∀ k n, s (k+1) n = (2*((n%4 : ℕ):ℤ)-3) + s k (3*(n/4)))
    (k a b : ℕ) (ha : a%2 = 1) :
    (∑ n ∈ Finset.range (4^k), s k (a*n+b)) = 0 ∧
      (∑ n ∈ Finset.range (4^k), (s k (a*n+b))^2) = 5*(k:ℤ)*4^k := by
  induction k generalizing a b with
  | zero => simp [hz]
  | succ k ih =>
    let w := fun r : ℕ => 2*(((a*r+b)%4:ℕ):ℤ)-3
    let t := fun r q : ℕ => s k ((3*a)*q + 3*((a*r+b)/4))
    have hv (r q : ℕ) : s (k+1) (a*(4*q+r)+b) = w r + t r q := by
      have rearr : a*(4*q+r)+b = a*r+b + 4*(a*q) := by ring
      rw [hs, rearr]
      dsimp [w,t]
      rw [Nat.add_mul_div_left _ _ (by decide : 0 < 4)]
      simp [Nat.mul_add, mul_assoc, Nat.add_comm]
    have hti (r : ℕ) := ih (3*a) (3*((a*r+b)/4)) (by omega)
    have h1 (r : ℕ) : (∑ q ∈ Finset.range (4^k), (w r + t r q)) = w r*4^k := by
      rw [Finset.sum_add_distrib, show (∑ q ∈ Finset.range (4^k), t r q) = 0 from (hti r).1]
      simp [mul_comm]
    have h2 (r : ℕ) : (∑ q ∈ Finset.range (4^k), (w r + t r q)^2) =
        w r^2*4^k + 5*(k:ℤ)*4^k := by
      simp_rw [add_sq, Finset.sum_add_distrib]
      rw [← Finset.mul_sum, show (∑ q ∈ Finset.range (4^k), t r q) = 0 from (hti r).1,
        show (∑ q ∈ Finset.range (4^k), t r q^2) = _ from (hti r).2]
      simp [mul_comm]
    obtain ⟨hw1,hw2⟩ := four_digit_balances a b ha
    change (∑ r ∈ Finset.range 4, w r) = 0 at hw1
    change (∑ r ∈ Finset.range 4, w r^2) = 20 at hw2
    rw [pow_succ (4:ℕ), sum_blocks, sum_blocks]
    simp_rw [hv, h1, h2]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hw1, hw2]
    simp [pow_succ]
    ring

/-- For every nonnegative rational slope u/v strictly below 3/2, the
base-4/3 digit sum exceeds (u/v) times the base-four scale index outside
a set of natural density zero. -/
theorem digit_sum_density_below_mean (u v : ℕ) (hu : 2*u < 3*v) :
    Tendsto (fun N : ℕ => (((Finset.range N).filter fun n =>
      v * OMA.S_oeis_a244041.a n ≤ u * (Nat.log 4 n + 1)).card : ℝ) / N) atTop (nhds 0) := by
  let f := fun n : ℕ => 3*(n/4)
  let p := fun k n : ℕ => ∑ i ∈ Finset.range k, f^[i] n % 4
  let q := fun k n : ℕ => 2*(p k n : ℤ)-3*(k:ℤ)
  let K := fun N => Nat.log 4 N + 1
  let E := fun N => (Finset.range N).filter fun n => v*OMA.S_oeis_a244041.a n ≤ u*K n
  have pstep (k n : ℕ) : p (k+1) n = n%4 + p k (f n) := by
    simp only [p, Finset.sum_range_succ', Function.iterate_succ_apply, Function.iterate_zero_apply]
    exact Nat.add_comm _ _
  have ple (k n : ℕ) : p k n ≤ OMA.S_oeis_a244041.a n := by
    induction k generalizing n with
    | zero => simp [p]
    | succ k ih =>
      rw [pstep, a_step n]
      exact Nat.add_le_add_left (ih (f n)) _
  have qzero (n : ℕ) : q 0 n = 0 := by simp [q,p]
  have qstep (k n : ℕ) : q (k+1) n = (2*((n%4 : ℕ):ℤ)-3) + q k (3*(n/4)) := by
    simp only [q, pstep, Nat.cast_add, Nat.cast_succ]
    dsimp [f]
    ring
  have count (N : ℕ) :
      ((E N).card : ℤ)*(K N:ℤ)^2 ≤ (v:ℤ)^2*(5*(K N:ℤ)*4^(K N)) := by
    let k := K N
    have each (n : ℕ) (hn : n ∈ E N) : (k:ℤ)^2 ≤ (v:ℤ)^2 * (q k n)^2 := by
      obtain ⟨hb, hd⟩ := Finset.mem_filter.mp hn
      have hK : K n ≤ k := Nat.succ_le_succ (Nat.log_mono_right (Finset.mem_range.mp hb).le)
      have ht := (Nat.mul_le_mul_left v (ple k n)).trans (hd.trans (Nat.mul_le_mul_left u hK))
      have hn' : 2*(v*p k n)+k ≤ (3*v)*k := by
        calc 2*(v*p k n)+k ≤ 2*(u*k)+k := by omega
             _ = (2*u+1)*k := by ring
             _ ≤ (3*v)*k := Nat.mul_le_mul_right k hu
      have hc : (2:ℤ)*((v:ℤ)*(p k n:ℤ))+(k:ℤ) ≤ (3*v)*k := by exact_mod_cast hn'
      have hg : (k:ℤ) ≤ -((v:ℤ)*q k n) := by dsimp [q]; linarith
      have := mul_self_le_mul_self (by positivity : 0 ≤ (k:ℤ)) hg
      nlinarith only [this]
    have sub : E N ⊆ Finset.range (4^k) := by
      intro n hn
      exact Finset.mem_range.mpr ((Finset.mem_range.mp (Finset.mem_filter.mp hn).1).trans
        (Nat.lt_pow_succ_log_self (by decide : 1 < 4) N))
    have hv := (centered_moments q qzero qstep k 1 0 (by decide)).2
    simp only [one_mul,add_zero] at hv
    calc ((E N).card : ℤ)*(k:ℤ)^2 = ∑ _n ∈ E N, (k:ℤ)^2 := by simp
         _ ≤ ∑ n ∈ E N, (v:ℤ)^2*(q k n)^2 := Finset.sum_le_sum each
         _ ≤ ∑ n ∈ Finset.range (4^k), (v:ℤ)^2*(q k n)^2 :=
           Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
         _ = _ := by rw [← Finset.mul_sum, hv]
  have hk : Tendsto K atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (4^b)] with N h
    exact (Nat.le_log_of_pow_le (by decide : 1 < 4) h).trans (Nat.le_succ _)
  have hlim : Tendsto (fun N => (20:ℝ)*(v:ℝ)^2/(K N:ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hk)
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ hlim
  filter_upwards [eventually_ge_atTop 1] with N hn
  change ((E N).card : ℝ) / N ≤ 20*(v:ℝ)^2/(K N:ℝ)
  have hcnt : ((E N).card : ℝ)*(K N:ℝ)^2 ≤ (v:ℝ)^2*(5*(K N:ℝ)*4^(K N)) := by
    exact_mod_cast count N
  have hscale : (4:ℝ)^(K N) ≤ 4*N := by
    dsimp [K]
    rw [pow_succ, mul_comm]
    gcongr
    exact_mod_cast Nat.pow_log_le_self 4 (by omega : N ≠ 0)
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hK : 0 < (K N:ℝ) := by exact_mod_cast (show 0 < K N by dsimp [K]; omega)
  rw [div_le_div_iff₀ hN hK]
  apply le_of_mul_le_mul_right _ hK
  calc ((E N).card * (K N:ℝ)) * (K N:ℝ) ≤ (v:ℝ)^2*(5*(K N:ℝ)*4^(K N)) := by nlinarith only [hcnt]
       _ ≤ (v:ℝ)^2*(5*(K N:ℝ)*(4*N)) := by gcongr
       _ = _ := by ring

/-- A run of zero digits trades factors of four for factors of three. On a
nonzero digit the logarithmic potential grows by at most log(4)/log(3). -/
theorem logarithmic_potential (cost : ℕ → ℕ) (hzero : cost 0 = 0)
    (hstep : ∀ n, cost (3*(n/4)) + (if n%4 = 0 then 0 else 1) ≤ cost n)
    (n t : ℕ) (hdiv : 3^t ∣ n) (hempty : n = 0 → t = 0) :
    Real.log 4 + Real.log ((n:ℝ)+9) + (t:ℝ)*(Real.log 4 - Real.log 3) ≤
      Real.log 36 * (Real.log 4 / Real.log 3)^cost n := by
  let a := Real.log 4
  let b := Real.log 3
  let r := a/b
  have hb : 0 < b := Real.log_pos (by norm_num)
  have hab : b < a := Real.log_lt_log (by norm_num) (by norm_num)
  have hr : 1 ≤ r := (one_le_div hb).mpr hab.le
  have hrb : r*b = a := div_mul_cancel₀ _ hb.ne'
  have hc36 : a + Real.log 9 = Real.log 36 := by
    rw [show (36:ℝ) = 4*9 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hp36 : 0 ≤ Real.log 36 := (Real.log_pos (by norm_num)).le
  change a + Real.log ((n:ℝ)+9) + t*(a-b) ≤ Real.log 36 * r^cost n
  induction n using Nat.strong_induction_on generalizing t with
  | h n ih =>
    by_cases hn : n = 0
    · have ht := hempty hn
      simp [hn,ht,hzero,hc36]
    let s := 3*(n/4)
    have hs : s < n := by dsimp [s]; omega
    have hmove : Real.log ((n:ℝ)+9) ≤ Real.log ((s:ℝ)+9) + (a-b) := by
      have hngeom : 3*(n+9) ≤ 4*(s+9) := by dsimp [s]; omega
      have hgeom : (3:ℝ)*((n:ℝ)+9) ≤ 4*((s:ℝ)+9) := by exact_mod_cast hngeom
      have hlog := Real.log_le_log (by positivity) hgeom
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by positivity)] at hlog
      dsimp [a,b]
      linarith
    have hc := hstep n
    change cost s + _ ≤ cost n at hc
    by_cases h : n%4 = 0
    · have he : n = 4*(n/4) := by omega
      have co : (3^t).Coprime 4 := (by decide : Nat.Coprime 3 4).pow_left t
      have hd : 3^t ∣ n/4 := co.dvd_of_dvd_mul_left (he ▸ hdiv)
      have hds : 3^(t+1) ∣ s := by
        dsimp [s]; rw [pow_succ, Nat.mul_comm]; exact Nat.mul_dvd_mul_left 3 hd
      have hsp : s ≠ 0 := by dsimp [s]; omega
      have hi := ih s hs (t+1) hds (fun h0 => (hsp h0).elim)
      simp only [Nat.cast_succ] at hi
      simp [h] at hc
      have hpow := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hc) hp36
      linarith
    · have h3 : 3^t ≤ n := Nat.le_of_dvd (by omega) hdiv
      have h3r : (3:ℝ)^t ≤ (n:ℝ)+9 := by exact_mod_cast (show 3^t ≤ n+9 by omega)
      have hlog := Real.log_le_log (by positivity) h3r
      rw [Real.log_pow] at hlog
      change (t:ℝ)*b ≤ _ at hlog
      have hi := ih s hs 0 (by simp) (by simp)
      simp only [Nat.cast_zero,zero_mul,add_zero] at hi
      have ht : (t:ℝ)*(a-b) ≤ (r-1)*Real.log ((n:ℝ)+9) := by
        calc (t:ℝ)*(a-b) = (r-1)*((t:ℝ)*b) := by rw [← hrb]; ring
             _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by linarith)
      have hl : a + Real.log ((n:ℝ)+9) + t*(a-b) ≤ r*(a+Real.log ((s:ℝ)+9)) := by
        nlinarith only [ht, mul_le_mul_of_nonneg_left hmove (zero_le_one.trans hr), hrb]
      simp [h] at hc
      calc _ ≤ r*(a+Real.log ((s:ℝ)+9)) := hl
           _ ≤ r*(Real.log 36*r^cost s) := mul_le_mul_of_nonneg_left hi (zero_le_one.trans hr)
           _ = Real.log 36*r^(cost s+1) := by rw [pow_succ]; ring
           _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hc) hp36

/-- The base log(4)/log(3) gives a sharper uniform rate, even for the
integers of exceptional rank. -/
theorem uniform_loglog_nonzeros (n : ℕ) :
    let f := fun m : ℕ => 3*(m/4)
    let u := ((Finset.range n).filter fun i => f^[i] n % 4 ≠ 0).card
    Real.log (Real.log (4*((n:ℝ)+9)) / Real.log 36) / Real.log (Real.log 4 / Real.log 3)
      ≤ (u:ℝ) := by
  let f := fun m : ℕ => 3*(m/4)
  let cost := fun m : ℕ => ((Finset.range m).filter fun i => f^[i] m % 4 ≠ 0).card
  let r := Real.log 4 / Real.log 3
  have hb : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hab : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  have hr : 1 < r := (one_lt_div hb).mpr hab
  have h := logarithmic_potential cost (by simp [cost]) full_count_step n 0 (by simp) (by simp)
  simp only [Nat.cast_zero, zero_mul, add_zero] at h
  rw [← Real.log_mul (by norm_num) (by positivity)] at h
  have h36 : 0 < Real.log 36 := Real.log_pos (by norm_num)
  have h1 : Real.log (4*((n:ℝ)+9)) / Real.log 36 ≤ r^cost n :=
    (div_le_iff₀ h36).mpr (by simpa only [mul_comm] using h)
  have hp : 0 < Real.log (4*((n:ℝ)+9)) := Real.log_pos (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have hh := Real.log_le_log (div_pos hp h36) h1
  rw [Real.log_pow] at hh
  exact (div_le_iff₀ (Real.log_pos hr)).mpr hh

theorem uniform_loglog_digit_sum (n : ℕ) :
    Real.log (Real.log (4*((n:ℝ)+9)) / Real.log 36) / Real.log (Real.log 4 / Real.log 3)
      ≤ (OMA.S_oeis_a244041.a n:ℝ) :=
  (uniform_loglog_nonzeros n).trans (by exact_mod_cast nonzero_le_a n)

/-- The rounding errors in the first t quotients are bounded independently of t. -/
theorem iterate_sandwich (t n : ℕ) :
    4^t * (fun n : ℕ => 3 * (n / 4))^[t] n ≤ 3^t * n ∧ 3^t * n ≤ 4^t * ((fun n : ℕ => 3 * (n / 4))^[t] n + 9) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', pow_succ, pow_succ]
    let m := (fun n : ℕ => 3 * (n / 4))^[t] n
    have lo : 4 * (fun n : ℕ => 3 * (n / 4)) m ≤ 3 * m := by dsimp only; omega
    have hi : 3 * m ≤ 4 * (fun n : ℕ => 3 * (n / 4)) m + 9 := by dsimp only; omega
    change 4 ^ t * 4 * (fun n : ℕ => 3 * (n / 4)) m ≤ 3 ^ t * 3 * n ∧
      3 ^ t * 3 * n ≤ 4 ^ t * 4 * ((fun n : ℕ => 3 * (n / 4)) m + 9)
    change 4 ^ t * m ≤ 3 ^ t * n ∧ 3 ^ t * n ≤ 4 ^ t * (m+9) at ih
    constructor
    · nlinarith only [Nat.mul_le_mul_left (4^t) lo, Nat.mul_le_mul_left 3 ih.1]
    · nlinarith only [Nat.mul_le_mul_left (4^t) hi, Nat.mul_le_mul_left 3 ih.2]

/-- Pulling any exceptional set of remainders back t steps costs at most
ten times the reciprocal scale contraction, even for t varying with N. -/
theorem preimage_card (N t : ℕ) (B : Finset ℕ) :
    ((Finset.range N).filter fun n => (fun n : ℕ => 3 * (n / 4))^[t] n ∈ B).card * 3^t ≤ B.card * (10 * 4^t) := by
  let A := (Finset.range N).filter fun n => (fun n : ℕ => 3 * (n / 4))^[t] n ∈ B
  let g := fun (x : ℕ × ℕ) =>
    ((fun n : ℕ => 3 * (n / 4))^[t] x.1, 3^t * x.1 + x.2 - 4^t * (fun n : ℕ => 3 * (n / 4))^[t] x.1)
  have valid (x : ℕ × ℕ) (hx : x ∈ A ×ˢ Finset.range (3^t)) :
      g x ∈ B ×ˢ Finset.range (10 * 4^t) := by
    rcases Finset.mem_product.mp hx with ⟨ha, hr⟩
    obtain ⟨_,hb⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_product.mpr ⟨hb, Finset.mem_range.mpr ?_⟩
    have h := iterate_sandwich t x.1
    have small := Finset.mem_range.mp hr
    have powle : 3^t ≤ 4^t := Nat.pow_le_pow_left (by decide) t
    dsimp [g]
    rw [Nat.mul_add] at h
    omega
  have inj : (↑(A ×ˢ Finset.range (3^t)) : Set (ℕ × ℕ)).InjOn g := by
    rintro ⟨n,r⟩ hn ⟨m,s⟩ hm hg
    have ht := congrArg Prod.fst hg
    have hd := congrArg Prod.snd hg
    change (fun n : ℕ => 3 * (n / 4))^[t] n = (fun n : ℕ => 3 * (n / 4))^[t] m at ht
    change 3^t*n+r-4^t*(fun n : ℕ => 3 * (n / 4))^[t] n = 3^t*m+s-4^t*(fun n : ℕ => 3 * (n / 4))^[t] m at hd
    rw [ht] at hd
    have h1 := (iterate_sandwich t n).1
    have h2 := (iterate_sandwich t m).1
    rw [ht] at h1
    have eql : 3^t*n+r = 3^t*m+s := by omega
    have hr := Finset.mem_range.mp (Finset.mem_product.mp hn).2
    have hs := Finset.mem_range.mp (Finset.mem_product.mp hm).2
    change r < 3^t at hr
    change s < 3^t at hs
    have div := congrArg (· / 3^t) eql
    have pos : 0 < 3^t := by positivity
    rw [Nat.mul_add_div pos, Nat.mul_add_div pos, Nat.div_eq_of_lt hr,
      Nat.div_eq_of_lt hs] at div
    have hnm : n = m := by simpa using div
    subst m
    exact Prod.ext rfl (by omega)
  simpa [A] using Finset.card_le_card_of_injOn g valid inj

private theorem weight_sum {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (N t M : ℕ) (w : ℕ → R) (hw : ∀ n, 0 ≤ w n)
    (hM : 3^t*N ≤ 4^t*M) :
    (∑ n ∈ Finset.range N, w ((fun n : ℕ => 3 * (n / 4))^[t] n)) * (3:R)^t ≤
      (10 * (4:R)^t) * ∑ m ∈ Finset.range M, w m := by
  have hmaps : (↑(Finset.range N) : Set ℕ).MapsTo ((fun n : ℕ => 3 * (n / 4))^[t]) (Finset.range M) := by
    intro n hn
    have hn' := Finset.mem_range.mp hn
    have h1 := (iterate_sandwich t n).1
    have h2 := Nat.mul_lt_mul_of_pos_left hn' (by positivity : 0 < 3^t)
    exact Finset.mem_range.mpr (Nat.lt_of_mul_lt_mul_left (h1.trans_lt (h2.trans_le hM)))
  rw [← Finset.sum_fiberwise_of_maps_to' hmaps, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hm
  have hf : ((Finset.range N).filter (fun n => (fun n : ℕ => 3 * (n / 4))^[t] n = m)).card * 3^t ≤ 10*4^t := by
    simpa using preimage_card N t {m}
  have hf' : ((((Finset.range N).filter (fun n => (fun n : ℕ => 3 * (n / 4))^[t] n = m)).card : R) * 3^t) ≤ 10*4^t := by exact_mod_cast hf
  simp only [Finset.sum_const, nsmul_eq_mul]
  nlinarith only [mul_le_mul_of_nonneg_right hf' (hw m)]


section

variable (centered : ℕ → ℕ → ℤ)
    (hz : ∀ n, centered 0 n = 0)
    (hs : ∀ k n, centered (k+1) n = (2*((n%4:ℕ):ℤ)-3) + centered k (3*(n/4)))

include hz hs

private theorem complete_windows (k Q : ℕ) :
    ∑ m ∈ Finset.range (Q * 4^k), centered k m ^ 2 =
      5*(k:ℤ)*(Q:ℤ)*4^k := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    have h := (OMA.R_oeis_a244041_R1_H2_R1.centered_moments centered hz hs k 1 (Q*4^k) (by decide)).2
    simp only [one_mul] at h
    simp_rw [Nat.add_comm (Q * 4 ^ k)]
    rw [h]
    push_cast
    ring

/-- A length-k digit window starting at any depth t has second moment O(k),
provided the contracted input range still spans one full period of that window. -/
theorem window_variance (N t k : ℕ) (h : 4^t * 4^k ≤ 3^t*N) :
    ∑ n ∈ Finset.range N, centered k ((fun n : ℕ => 3 * (n / 4))^[t] n) ^ 2 ≤ 100*(N:ℤ)*k := by
  let A := 3^t*N
  let B := 4^t*4^k
  let Q := A / B + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have lower : A ≤ B*Q := by
    dsimp [Q]
    have := Nat.lt_mul_div_succ A hB
    simpa [Nat.mul_comm] using this.le
  have upper : B*Q ≤ 2*A := by
    have hq := Nat.mul_div_le A B
    dsimp [Q]
    rw [Nat.mul_add, Nat.mul_one]
    change B ≤ A at h
    omega
  have hM : 3^t * N ≤ 4^t * (Q * 4^k) := by simpa [A,B,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using lower
  have h0 := weight_sum N t (Q * 4^k) (fun m => centered k m ^ 2)
    (fun _ => sq_nonneg _) hM
  rw [complete_windows centered hz hs] at h0
  have hu : (4:ℤ)^t * 4^k * (Q:ℤ) ≤ 2*(3^t*(N:ℤ)) := by exact_mod_cast upper
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (3:ℤ)^t)
  nlinarith only [h0,mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 50*(k:ℤ))]

theorem centered_add (a b n : ℕ) :
    centered (a+b) n = centered a n + centered b ((fun n : ℕ => 3 * (n / 4))^[a] n) := by
  induction a generalizing n with
  | zero => simp [hz]
  | succ a ih =>
    rw [Nat.succ_add, hs, hs, ih, Function.iterate_succ_apply]
    omega

theorem centered_blocks (k J n : ℕ) :
    centered (J*k) n = ∑ j ∈ Finset.range J, centered k ((fun n : ℕ => 3 * (n / 4))^[j*k] n) := by
  induction J with
  | zero => simp [hz]
  | succ J ih => rw [Nat.succ_mul, centered_add centered hz hs, ih, Finset.sum_range_succ]

omit hz hs in
private theorem earlier_scale {s t k N : ℕ} (hst : s ≤ t)
    (h : 4^t*4^k ≤ 3^t*N) : 4^s*4^k ≤ 3^s*N := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
  rw [pow_add, pow_add] at h
  apply Nat.le_of_mul_le_mul_right (c := 3^d) _ (by positivity)
  calc 4^s*4^k*3^d ≤ 4^s*4^k*4^d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
       _ = 4^s*4^d*4^k := by ring
       _ ≤ 3^s*3^d*N := h
       _ = 3^s*N*3^d := by ring

/-- The second moment of the first J contiguous digit blocks, valid up to
the final depth at which the contracted population spans a whole block. -/
theorem contiguous_variance (N k J : ℕ) (h : 4^((J-1)*k)*4^k ≤ 3^((J-1)*k)*N) :
    ∑ n ∈ Finset.range N, centered (J*k) n ^ 2 ≤ 100*(N:ℤ)*k*(J:ℤ)^2 := by
  let w := fun j n => centered k ((fun n : ℕ => 3 * (n / 4))^[j*k] n)
  have window (j : ℕ) (hj : j ∈ Finset.range J) :
      (∑ n ∈ Finset.range N, w j n ^ 2) ≤ 100*(N:ℤ)*k := by
    apply window_variance centered hz hs
    apply earlier_scale _ h
    exact Nat.mul_le_mul_right k (by have := Finset.mem_range.mp hj; omega)
  calc (∑ n ∈ Finset.range N, centered (J*k) n ^ 2) =
        ∑ n ∈ Finset.range N, (∑ j ∈ Finset.range J, w j n)^2 := by
          simp only [w,centered_blocks centered hz hs k J]
       _ ≤ ∑ n ∈ Finset.range N, (J:ℤ) * ∑ j ∈ Finset.range J, w j n ^ 2 := by
          apply Finset.sum_le_sum
          intro n hn
          simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.range J) (f := fun j => w j n))
       _ = (J:ℤ) * ∑ j ∈ Finset.range J, ∑ n ∈ Finset.range N, w j n ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
       _ ≤ (J:ℤ) * ∑ j ∈ Finset.range J, 100*(N:ℤ)*k :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum window) (by positivity)
       _ = _ := by simp; ring

open OMA.S_oeis_a244041 (a)
open OMA.R_oeis_a244041_R1 (a_step a_zero)

private theorem centered_telescope (r n : ℕ) :
    2*(a n : ℤ) - 3*r = centered r n + 2*(a ((fun n : ℕ => 3 * (n / 4))^[r] n) : ℤ) := by
  induction r generalizing n with
  | zero => simp [hz]
  | succ r ih =>
    rw [hs, Function.iterate_succ_apply]
    have h := ih (3 * (n/4))
    have s : (a n : ℤ) = (n%4 : ℕ) + (a (3 * (n/4)) : ℤ) := by exact_mod_cast a_step n
    push_cast
    omega

private theorem centered_le (r n : ℕ) : centered r n ≤ 3*(r:ℤ) := by
  induction r generalizing n with
  | zero => simp [hz]
  | succ r ih =>
    rw [hs]
    have := ih (3 * (n/4))
    have hm : ((n % 4 : ℕ) : ℤ) < 4 := by exact_mod_cast Nat.mod_lt n (by decide : 0 < 4)
    push_cast
    omega

omit hz hs in
/-- Below 4^k the residual expansion has at most 5k digits. -/
theorem tail_cutoff {m k : ℕ} (h : m < 4^k) : (fun n : ℕ => 3 * (n / 4))^[5*k] m = 0 := by
  have hp : 3^(5*k)*4^k ≤ 4^(5*k) := by
    rw [pow_mul,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left (by decide) k
  have h1 := (iterate_sandwich (5*k) m).1
  have h2 := Nat.mul_lt_mul_of_pos_left h (by positivity : 0 < 3^(5*k))
  have h3 : 4^(5*k)*(fun n : ℕ => 3 * (n / 4))^[5*k] m < 4^(5*k)*1 := by
    simpa using h1.trans_lt (h2.trans_le hp)
  have := Nat.lt_of_mul_lt_mul_left h3
  omega

/-- Center the *complete* A244041 value at 3Jk/2. Only the final O(k)
digits can lie beyond the last window with a full period. -/
private theorem full_sum_variance_aux (N k J : ℕ)
    (previous : 4^((J-1)*k)*4^k ≤ 3^((J-1)*k)*N)
    (last : 3^(J*k)*N ≤ 4^(J*k)*4^k) :
    ∑ n ∈ Finset.range N, (2*(a n : ℤ) - 3*(J*k:ℕ))^2 ≤
      200*(N:ℤ)*k*(J:ℤ)^2 + 1800*(N:ℤ)*(k:ℤ)^2 := by
  have each (n : ℕ) (hn : n ∈ Finset.range N) :
      (2*(a n : ℤ) - 3*(J*k:ℕ))^2 ≤ 2*(centered (J*k) n)^2 + 1800*(k:ℤ)^2 := by
    let m := (fun n : ℕ => 3 * (n / 4))^[J*k] n
    have l1 := (iterate_sandwich (J*k) n).1
    have l2 := Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hn) (by positivity : 0 < 3^(J*k))
    have lm : m < 4^k := Nat.lt_of_mul_lt_mul_left (l1.trans_lt (l2.trans_le last))
    have hstop := tail_cutoff lm
    have htail := centered_telescope centered hz hs (5*k) m
    rw [hstop,a_zero] at htail
    have cap := centered_le centered hz hs (5*k) m
    push_cast at htail cap
    have hab : 2*(a m : ℤ) ≤ 30*k := by omega
    have hsq := mul_self_le_mul_self (by positivity : 0 ≤ 2*(a m : ℤ)) hab
    have htel := centered_telescope centered hz hs (J*k) n
    change 2*(a n : ℤ) - 3*(J*k:ℕ) = centered (J*k) n + 2*(a m:ℤ) at htel
    rw [htel]
    nlinarith only [hsq, sq_nonneg (centered (J*k) n - 2*(a m:ℤ))]
  calc _ ≤ ∑ n ∈ Finset.range N, (2*centered (J*k) n^2 + 1800*(k:ℤ)^2) := Finset.sum_le_sum each
       _ = 2*(∑ n ∈ Finset.range N, centered (J*k) n^2) + (N:ℤ)*(1800*(k:ℤ)^2) := by
           rw [Finset.sum_add_distrib, ← Finset.mul_sum]
           simp
       _ ≤ _ := by linarith only [contiguous_variance centered hz hs N k J previous]

end


/-- The entire rational digit sum, centered at the number of digits covered by
the last full block. This estimate includes the tail of the expansion. -/
theorem full_sum_variance (N k J : ℕ)
    (previous : 4^((J-1)*k)*4^k ≤ 3^((J-1)*k)*N)
    (last : 3^(J*k)*N ≤ 4^(J*k)*4^k) :
    ∑ n ∈ Finset.range N, (2*(OMA.S_oeis_a244041.a n : ℤ) - 3*(J*k:ℕ))^2 ≤
      200*(N:ℤ)*k*(J:ℤ)^2 + 1800*(N:ℤ)*(k:ℤ)^2 := by
  let f := fun n : ℕ => 3*(n/4)
  let centered := fun (r n : ℕ) =>
    2*(OMA.S_oeis_a244041.a n : ℤ) - 3*r - 2*(OMA.S_oeis_a244041.a (f^[r] n) : ℤ)
  have zero (n : ℕ) : centered 0 n = 0 := by simp [centered]
  have next (r n : ℕ) : centered (r+1) n =
      (2*((n%4:ℕ):ℤ)-3) + centered r (3*(n/4)) := by
    have h : (OMA.S_oeis_a244041.a n : ℤ) =
        (n%4:ℕ) + (OMA.S_oeis_a244041.a (3*(n/4)) : ℤ) := by
      exact_mod_cast OMA.R_oeis_a244041_R1.a_step n
    simp only [centered, Function.iterate_succ_apply, Nat.cast_add, Nat.cast_one]
    change 2 * _ - 3 * ((r:ℤ) + 1) - 2 * (OMA.S_oeis_a244041.a (f^[r] (3*(n/4))):ℤ) = _
    omega
  exact full_sum_variance_aux centered zero next N k J previous last

/-- At each large enough cutoff choose whole k-digit blocks up to the last
full period. The selected length is within 5k of log base 4/3 of the cutoff. -/
theorem choose_scale (N k : ℕ) (hk : 0 < k) (hN : 4^k ≤ N) :
    ∃ J : ℕ, 4^((J-1)*k)*4^k ≤ 3^((J-1)*k)*N ∧
      3^(J*k)*N ≤ 4^(J*k)*4^k ∧
      ((J*k : ℕ):ℝ) ≤ Real.log N / Real.log (4/3) ∧
      Real.log N / Real.log (4/3) ≤ ((J*k : ℕ):ℝ) + 5*k := by
  have hpos : 0 < N := (by positivity : 0 < 4^k).trans_le hN
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hpos
  let g := Real.log (4/3)
  have hg : 0 < g := Real.log_pos (by norm_num)
  have hglog : g = Real.log 4 - Real.log 3 := Real.log_div (by norm_num) (by norm_num)
  have hkg : 0 < (k:ℝ)*g := mul_pos (by exact_mod_cast hk) hg
  have hN' : (k:ℝ)*Real.log 4 ≤ Real.log N := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast hN
  let x := (Real.log N - k*Real.log 4)/((k:ℝ)*g)
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hN') hkg.le
  let j := ⌊x⌋₊
  have hlow : (j:ℝ)*((k:ℝ)*g) ≤ Real.log N - k*Real.log 4 :=
    (le_div_iff₀ hkg).mp (Nat.floor_le hx)
  have hhigh : Real.log N - k*Real.log 4 < ((j:ℝ)+1)*((k:ℝ)*g) :=
    (div_lt_iff₀ hkg).mp (Nat.lt_floor_add_one x)
  have h5 : Real.log 4 ≤ 5*g := by
    have := Real.log_le_log (by norm_num : (0:ℝ)<4) (by norm_num : (4:ℝ) ≤ (4/3:ℝ)^5)
    simpa [Real.log_pow,g] using this
  have h4 : g ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  refine ⟨j+1, ?_, ?_, ?_, ?_⟩
  · simp only [Nat.add_sub_cancel]
    have : (4:ℝ)^(j*k)*4^k ≤ 3^(j*k)*N := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Nat.cast_mul]
      rw [hglog] at hlow
      linarith
    exact_mod_cast this
  · have : (3:ℝ)^((j+1)*k)*N ≤ 4^((j+1)*k)*4^k := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      rw [hglog] at hhigh
      linarith
    exact_mod_cast this
  · rw [le_div_iff₀ hg, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    linarith [mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (k:ℝ))]
  · rw [div_le_iff₀ hg, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    linarith [mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ (k:ℝ))]

open OMA.S_oeis_a244041 (a)

/-- An explicit bound for the whole digit sum, centered at its natural
logarithmic scale. The block length k is free. -/
theorem normalized_mean_square_bound (N k : ℕ) (hk : 0 < k) (hN : 4^k ≤ N) :
    let L := Real.log N / Real.log (4/3)
    (∑ n ∈ Finset.range N, (2*(a n : ℝ)-3*L)^2) / ((N:ℝ)*L^2)
      ≤ 400/(k:ℝ) + 4050*((k:ℝ)/L)^2 := by
  intro L
  obtain ⟨J, hp, hl,ht1,ht2⟩ := choose_scale N k hk hN
  let t := J*k
  change (t:ℝ) ≤ L at ht1
  change L ≤ (t:ℝ)+5*k at ht2
  have hN1 : 1 < N := (Nat.one_lt_pow (by omega : k ≠ 0) (by norm_num : 1 < 4)).trans_le hN
  have hNr : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hkr : 0 < (k:ℝ) := by exact_mod_cast hk
  have hL : 0 < L := div_pos (Real.log_pos (by exact_mod_cast hN1)) (Real.log_pos (by norm_num))
  have hv : (∑ n ∈ Finset.range N, (2*(a n : ℝ)-3*(t:ℝ))^2) ≤
      200*(N:ℝ)*k*(J:ℝ)^2 + 1800*(N:ℝ)*(k:ℝ)^2 := by exact_mod_cast full_sum_variance N k J hp hl
  have ht : (L-(t:ℝ))^2 ≤ (5*(k:ℝ))^2 :=
    sq_le_sq' (by linarith) (by linarith)
  have hs : (∑ n ∈ Finset.range N, (2*(a n : ℝ)-3*L)^2) ≤
      400*(N:ℝ)*k*(J:ℝ)^2 + 4050*(N:ℝ)*(k:ℝ)^2 := by
    calc _ ≤ ∑ n ∈ Finset.range N, (2*(2*(a n : ℝ)-3*(t:ℝ))^2 + 450*(k:ℝ)^2) := by
           apply Finset.sum_le_sum
           intro n hn
           nlinarith only [ht,sq_nonneg ((2*(a n:ℝ)-3*(t:ℝ)) + 3*(L-(t:ℝ)))]
         _ = 2*(∑ n ∈ Finset.range N, (2*(a n:ℝ)-3*(t:ℝ))^2) + (N:ℝ)*(450*(k:ℝ)^2) := by
           rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
         _ ≤ _ := by linarith
  have hsq : ((J:ℝ)*k)^2 ≤ L^2 := by
    apply pow_le_pow_left₀ (by positivity)
    simpa only [t,Nat.cast_mul] using ht1
  rw [div_le_iff₀ (by positivity)]
  apply hs.trans
  field_simp
  nlinarith only [hsq]

open Filter

/-- In mean square, twice the complete digit sum divided by the full base-4/3
logarithmic scale converges to three on initial intervals. -/
theorem full_sum_normalized_mean_square :
    Tendsto (fun N : ℕ =>
      let L := Real.log N / Real.log (4/3)
      (∑ n ∈ Finset.range N, (2*(a n : ℝ)-3*L)^2) / ((N:ℝ)*L^2)) atTop (nhds 0) := by
  let L := fun N : ℕ => Real.log N / Real.log (4/3)
  have hg : 0 < Real.log (4/3 : ℝ) := Real.log_pos (by norm_num)
  have hscale : Tendsto L atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hg
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_gt (max (800/ε) 1)
  have hkr : 0 < (k:ℝ) := by linarith [le_max_right (800/ε) 1]
  have hkn : 0 < k := by exact_mod_cast hkr
  have hlarge := (div_lt_iff₀ he).mp (lt_of_le_of_lt (le_max_left _ _) hk)
  have hkε : 400/(k:ℝ) < ε/2 := (div_lt_iff₀ hkr).mpr (by nlinarith)
  have ht : Tendsto (fun N => (k:ℝ)/L N) atTop (nhds 0) := tendsto_const_nhds.div_atTop hscale
  have hv : Tendsto (fun N => 4050*((k:ℝ)/L N)^2) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (4050:ℝ))).mul (ht.pow 2)
  filter_upwards [eventually_ge_atTop (4^k),
    (tendsto_order.mp hv).2 (ε/2) (by linarith)] with N hN hε
  have hbound := normalized_mean_square_bound N k hkn hN
  change _ ≤ 400/(k:ℝ)+4050*((k:ℝ)/L N)^2 at hbound
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact hbound.trans_lt (by linarith)



private theorem short_window_scale {N t k m : ℕ} (hm : 5*m ≤ k)
    (h : 4^(t+k) ≤ 3^(t+k)*N) : 4^t*4^m ≤ 3^t*N := by
  have hb : 4^m*3^(5*m) ≤ 4^(5*m) := by
    rw [pow_mul,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left (by decide) m
  have hk : 4^m*3^k ≤ 4^k := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [pow_add,pow_add,← Nat.mul_assoc]
    exact Nat.mul_le_mul hb (Nat.pow_le_pow_left (by decide) d)
  apply Nat.le_of_mul_le_mul_right (c := 3^k) _ (by positivity)
  calc 4^t*4^m*3^k = 4^t*(4^m*3^k) := by ring
       _ ≤ 4^t*4^k := Nat.mul_le_mul_left _ hk
       _ = 4^(t+k) := (pow_add _ _ _).symm
       _ ≤ 3^(t+k)*N := h
       _ = 3^t*N*3^k := by rw [pow_add]; ring

section

variable (centered : ℕ → ℕ → ℤ)
    (hz : ∀ n, centered 0 n = 0)
    (hs : ∀ k n, centered (k+1) n = (2*((n%4:ℕ):ℤ)-3) + centered k (3*(n/4)))

include hz hs

private theorem centered_abs (k n : ℕ) : |centered k n| ≤ 3*(k:ℤ) := by
  induction k generalizing n with
  | zero => simp [hz]
  | succ k ih =>
    rw [hs, Nat.cast_succ]
    have hm : ((n%4:ℕ):ℤ) < 4 := by exact_mod_cast Nat.mod_lt n (by decide : 0 < 4)
    have h := abs_le.mp (ih (3*(n/4)))
    apply abs_le.mpr
    omega

/-- A prefix lying within the full logarithmic length has variance at most
a constant times its length. Window sizes shrink with the remaining population. -/
theorem linear_window_variance (N t k : ℕ) (h : 4^(t+k) ≤ 3^(t+k)*N) :
    ∑ n ∈ Finset.range N, centered k ((fun n : ℕ => 3*(n/4))^[t] n)^2 ≤ 4000*(N:ℤ)*k := by
  induction k using Nat.strong_induction_on generalizing t with
  | h k ih =>
    by_cases hsmall : k < 5
    · calc _ ≤ ∑ _n ∈ Finset.range N, 4000*(k:ℤ) := by
              apply Finset.sum_le_sum
              intro n hn
              have hw := centered_abs centered hz hs k ((fun n : ℕ => 3*(n/4))^[t] n)
              have lhs := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 3*(k:ℤ))).mpr hw
              rw [sq_abs] at lhs
              have hk' : (k:ℤ) ≤ 4 := by exact_mod_cast (by omega : k ≤ 4)
              nlinarith only [lhs,mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ (k:ℤ))]
           _ = _ := by simp; ring
    let m := k/5
    let r := k-m
    have hm : 0 < m := by dsimp [m]; omega
    have he : m+r = k := by dsimp [r,m]; omega
    have hf : 5*m ≤ k := by dsimp [m]; omega
    have hm9 : k ≤ 9*m := by dsimp [m]; omega
    have hsplit (n : ℕ) : centered k ((fun n : ℕ => 3*(n/4))^[t] n) =
        centered m ((fun n : ℕ => 3*(n/4))^[t] n) + centered r ((fun n : ℕ => 3*(n/4))^[t+m] n) := by
      rw [← he, centered_add centered hz hs, add_comm t m, Function.iterate_add_apply]
    have head := window_variance centered hz hs N t m (short_window_scale hf h)
    have tail := ih r (by omega) (t+m) (by simpa [Nat.add_assoc,he] using h)
    have combine : 15 * (∑ n ∈ Finset.range N, centered k ((fun n : ℕ => 3*(n/4))^[t] n)^2) ≤
        240*(∑ n ∈ Finset.range N, centered m ((fun n : ℕ => 3*(n/4))^[t] n)^2) +
        16*(∑ n ∈ Finset.range N, centered r ((fun n : ℕ => 3*(n/4))^[t+m] n)^2) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro n hn
      rw [hsplit]
      nlinarith only [sq_nonneg (15*centered m ((fun n : ℕ => 3*(n/4))^[t] n) - centered r ((fun n : ℕ => 3*(n/4))^[t+m] n))]
    have hs : (m:ℤ) + r = k := by exact_mod_cast he
    have h9 : (k:ℤ) ≤ 9*m := by exact_mod_cast hm9
    nlinarith only [combine,head,tail, congrArg (fun x : ℤ => (N:ℤ)*x) hs,
      mul_le_mul_of_nonneg_left h9 (by positivity : 0 ≤ (N:ℤ))]


open OMA.S_oeis_a244041 (a)
open OMA.R_oeis_a244041_R1 (a_step a_zero)
/-- The full digit sum has mean-square deviation O(log N) about its
theoretical center. The statement holds at every cutoff N ≥ 4. -/
private theorem full_log_variance_aux (N : ℕ) (hN : 4 ≤ N) :
    let L := Real.log N / Real.log (4/3)
    ∑ n ∈ Finset.range N, (2*(a n:ℝ)-3*L)^2 ≤ 8000*(N:ℝ)*L + 450*N := by
  intro L
  obtain ⟨J,prev,last,lo,hi⟩ := choose_scale N 1 (by decide) (by simpa using hN)
  simp only [mul_one,pow_one,Nat.cast_one,mul_one] at prev last lo hi
  change (J:ℝ) ≤ L at lo
  change L ≤ (J:ℝ) + 5 at hi
  have hscale : 4^J ≤ 3^J*N := by
    cases J with
    | zero => simp; omega
    | succ q =>
      simp only [Nat.succ_sub_one] at prev
      rw [pow_succ,pow_succ]
      nlinarith only [prev, Nat.zero_le (3^q*N)]
  have moment : (∑ n ∈ Finset.range N, (centered J n : ℝ)^2) ≤ 4000*(N:ℝ)*J := by
    have h := linear_window_variance centered hz hs N 0 J (by simpa using hscale)
    simp only [Function.iterate_zero_apply] at h
    exact_mod_cast h
  have each (n : ℕ) (hn : n ∈ Finset.range N) :
      (2*(a n:ℝ)-3*L)^2 ≤ 2*(centered J n:ℝ)^2 + 450 := by
    let m := (fun n : ℕ => 3*(n/4))^[J] n
    have hlt : m < 4 := Nat.lt_of_mul_lt_mul_left ((iterate_sandwich J n).1.trans_lt
      ((Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hn) (by positivity : 0 < 3^J)).trans_le last))
    have ha : a m = m := by
      have h := a_step m
      simpa [Nat.div_eq_of_lt hlt,Nat.mod_eq_of_lt hlt,a_zero] using h
    have tel : 2*(a n:ℝ) - 3*J = (centered J n:ℝ) + 2*m := by
      have ht := centered_telescope centered hz hs J n
      change 2*(a n:ℤ)-3*J = centered J n + 2*(a m:ℤ) at ht
      rw [ha] at ht
      exact_mod_cast ht
    have hm : (m:ℝ) ≤ 3 := by exact_mod_cast (by omega : m ≤ 3)
    have hdelta : (2*(m:ℝ) + 3*((J:ℝ)-L))^2 ≤ 15^2 := by
      apply sq_le_sq' <;> linarith [show 0 ≤ (m:ℝ) by positivity]
    have eqn : 2*(a n:ℝ)-3*L = (centered J n:ℝ) + (2*(m:ℝ)+3*((J:ℝ)-L)) := by linarith
    rw [eqn]
    nlinarith only [hdelta,sq_nonneg ((centered J n:ℝ) - (2*(m:ℝ)+3*((J:ℝ)-L)))]
  calc _ ≤ ∑ n ∈ Finset.range N, (2*(centered J n:ℝ)^2 + 450) := Finset.sum_le_sum each
       _ = 2*(∑ n ∈ Finset.range N, (centered J n:ℝ)^2) + 450*(N:ℝ) := by
         rw [Finset.sum_add_distrib, ← Finset.mul_sum]
         simp [mul_comm]
       _ ≤ _ := by nlinarith only [moment,mul_le_mul_of_nonneg_left lo (by positivity : 0 ≤ (N:ℝ))]


end

/-- The full digit sum has mean-square deviation O(log N) about its
theoretical center, uniformly in the integer cutoff. -/
theorem full_log_variance_bound (N : ℕ) (hN : 4 ≤ N) :
    let L := Real.log N / Real.log (4/3)
    ∑ n ∈ Finset.range N, (2*(OMA.S_oeis_a244041.a n:ℝ)-3*L)^2 ≤
      8000*(N:ℝ)*L + 450*N := by
  let f := fun n : ℕ => 3*(n/4)
  let centered := fun (r n : ℕ) =>
    2*(OMA.S_oeis_a244041.a n : ℤ) - 3*r - 2*(OMA.S_oeis_a244041.a (f^[r] n) : ℤ)
  have zero (n : ℕ) : centered 0 n = 0 := by simp [centered]
  have next (r n : ℕ) : centered (r+1) n =
      (2*((n%4:ℕ):ℤ)-3) + centered r (3*(n/4)) := by
    have h : (OMA.S_oeis_a244041.a n : ℤ) =
        (n%4:ℕ) + (OMA.S_oeis_a244041.a (3*(n/4)) : ℤ) := by
      exact_mod_cast OMA.R_oeis_a244041_R1.a_step n
    simp only [centered, Function.iterate_succ_apply, Nat.cast_add, Nat.cast_one]
    change 2 * _ - 3 * ((r:ℤ) + 1) - 2 * (OMA.S_oeis_a244041.a (f^[r] (3*(n/4))):ℤ) = _
    omega
  exact full_log_variance_aux centered zero next N hN


open Filter
open OMA.S_oeis_a244041 (a)

private theorem individual_cutoff_card (ε : ℝ) (hε : 0 < ε) (N : ℕ) (hN2 : 2 ≤ N) :
    let L := fun n : ℕ => Real.log n / Real.log (4/3)
    let c := min 1 ε
    (((Finset.range N).filter fun n => ε ≤ |(a n:ℝ)/L n-3/2|).card:ℝ)/N ≤
      ((N:ℝ)^(-(c/12))+1/N) + (((Finset.range N).filter fun n => c*L N ≤ |2*(a n:ℝ)-3*L N|).card:ℝ)/N := by
  let L := fun n : ℕ => Real.log n / Real.log (4/3)
  let c := min 1 ε
  let d := c / 12
  have hc : 0 < c := lt_min (by norm_num) hε
  have hc1 : c ≤ 1 := min_le_left _ _
  have hce : c ≤ ε := min_le_right _ _
  have hg : 0 < Real.log (4/3 : ℝ) := Real.log_pos (by norm_num)
  let B := fun N => (Finset.range N).filter (fun n => c*L N ≤ |2*(a n:ℝ)-3*L N|)
  let E := fun N => (Finset.range N).filter (fun n => ε ≤ |(a n:ℝ)/L n-3/2|)
  change ((E N).card:ℝ)/N ≤ ((N:ℝ)^(-d)+1/N) + ((B N).card:ℝ)/N
  have hN : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 < L N := div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < N))) hg
  let X := (N:ℝ)^(1-d)
  have hx : 0 < X := Real.rpow_pos_of_pos hN _
  have sub : E N ⊆ Finset.range ⌈X⌉₊ ∪ B N := by
    intro n hn
    obtain ⟨hnN, bad⟩ := Finset.mem_filter.mp hn
    by_cases hs : n < ⌈X⌉₊
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hs)
    apply Finset.mem_union_right
    apply Finset.mem_filter.mpr
    refine ⟨hnN, ?_⟩
    by_contra! good
    have hnx : X ≤ (n:ℝ) := (Nat.le_ceil X).trans (by exact_mod_cast (Nat.le_of_not_gt hs))
    have hlog := Real.log_le_log hx hnx
    change Real.log ((N:ℝ)^(1-d)) ≤ Real.log n at hlog
    rw [Real.log_rpow hN] at hlog
    have lo : (1-d)*L N ≤ L n := by
      dsimp [L]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hlog hg.le
    have hi : L n ≤ L N := div_le_div_of_nonneg_right
      (Real.log_le_log (hx.trans_le hnx) (by exact_mod_cast (Finset.mem_range.mp hnN).le)) hg.le
    have coarse : (3/4)*L N ≤ L n := by
      have h := mul_le_mul_of_nonneg_right hc1 hL.le
      dsimp [d] at lo
      linarith
    have ln : 0 < L n := lt_of_lt_of_le (by positivity) coarse
    have hdif : 3*(L N-L n) ≤ c*L N/4 := by dsimp [d] at lo; linarith
    have gap := abs_sub_le (2*(a n:ℝ)) (3*L N) (3*L n)
    rw [abs_of_nonneg (by linarith : 0 ≤ 3*L N-3*L n)] at gap
    have capped : |2*(a n:ℝ)-3*L n| < c*(2*L n) := by
      nlinarith only [gap,good,hdif,mul_le_mul_of_nonneg_left coarse hc.le,mul_pos hc hL]
    have actual : |(a n:ℝ)/L n-3/2| < c := by
      have ident : (a n:ℝ)/L n-3/2 = (2*(a n:ℝ)-3*L n)/(2*L n) := by
        field_simp
      rw [ident,abs_div,abs_of_pos (by positivity : 0 < 2*L n)]
      exact (div_lt_iff₀ (by positivity)).2 capped
    exact (not_lt_of_ge bad) (actual.trans_le hce)
  have count : ((E N).card:ℝ) ≤ (⌈X⌉₊:ℕ) + ((B N).card:ℝ) := by
    exact_mod_cast (Finset.card_le_card sub).trans (by simpa using Finset.card_union_le (Finset.range ⌈X⌉₊) (B N))
  have power : X / N = (N:ℝ)^(-d) := by
    dsimp [X]
    rw [show 1-d = -d+1 by ring, Real.rpow_add hN, Real.rpow_one, mul_div_cancel_right₀ _ hN.ne']
  have cutoff : (⌈X⌉₊:ℝ)/N ≤ (N:ℝ)^(-d) + 1/N := by
    rw [← power, ← add_div]
    exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one hx.le).le hN.le
  calc ((E N).card:ℝ)/N ≤ ((⌈X⌉₊:ℕ)+((B N).card:ℝ))/N := div_le_div_of_nonneg_right count hN.le
       _ ≤ _ := by rw [add_div]; exact add_le_add cutoff le_rfl

private theorem individual_cutoff_bound (ε : ℝ) (hε : 0 < ε) (N : ℕ) (hN2 : 2 ≤ N) :
    let L := fun n : ℕ => Real.log n / Real.log (4/3)
    let c := min 1 ε
    (((Finset.range N).filter fun n => ε ≤ |(a n:ℝ)/L n-3/2|).card:ℝ)/N ≤
      ((N:ℝ)^(-(c/12))+1/N) + (∑ n ∈ Finset.range N, (2*(a n:ℝ)-3*L N)^2) / ((N:ℝ)*(L N)^2) / c^2 := by
  let L := fun n : ℕ => Real.log n / Real.log (4/3)
  let S := fun N : ℕ => ∑ n ∈ Finset.range N, (2*(a n : ℝ)-3*L N)^2
  let c := min 1 ε
  have hc : 0 < c := lt_min (by norm_num) hε
  have hg : 0 < Real.log (4/3 : ℝ) := Real.log_pos (by norm_num)
  let B := fun N => (Finset.range N).filter (fun n => c*L N ≤ |2*(a n:ℝ)-3*L N|)
  let E := fun N => (Finset.range N).filter (fun n => ε ≤ |(a n:ℝ)/L n-3/2|)
  change ((E N).card:ℝ)/N ≤ ((N:ℝ)^(-(c/12))+1/N) + S N / ((N:ℝ)*(L N)^2) / c^2
  have hN : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 < L N := div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < N))) hg
  have weight : ((B N).card:ℝ) * (c*L N)^2 ≤ S N := by
    calc _ = ∑ _n ∈ B N, (c*L N)^2 := by simp
         _ ≤ ∑ n ∈ B N, (2*(a n:ℝ)-3*L N)^2 := by
             apply Finset.sum_le_sum
             intro n hn
             simpa using (sq_le_sq₀ (mul_nonneg hc.le hL.le) (abs_nonneg _)).mpr (Finset.mem_filter.mp hn).2
         _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)
  have prob : ((B N).card:ℝ)/N ≤ S N / ((N:ℝ)*(L N)^2) / c^2 := by
    rw [div_div, div_le_div_iff₀ hN (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left weight hN.le]
  exact (individual_cutoff_card ε hε N hN2).trans (add_le_add le_rfl prob)

/-- Effective exceptional fraction for each individual relative digit sum. -/
theorem full_sum_individual_rate (ε : ℝ) (hε : 0 < ε) (N : ℕ) (hN : 4 ≤ N) :
    let L := fun n : ℕ => Real.log n / Real.log (4/3)
    let c := min 1 ε
    (((Finset.range N).filter fun n => ε ≤ |(a n:ℝ)/L n-3/2|).card:ℝ)/N ≤
      ((N:ℝ)^(-(c/12))+1/N) + (8000/L N + 450/(L N)^2)/c^2 := by
  let L := Real.log N / Real.log (4/3)
  let c := min 1 ε
  have hN' : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 < L := div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < N)))
    (Real.log_pos (by norm_num))
  have h := full_log_variance_bound N hN
  apply (individual_cutoff_bound ε hε N (by omega)).trans
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  calc _ ≤ (8000*(N:ℝ)*L + 450*N) / ((N:ℝ)*L^2) :=
          div_le_div_of_nonneg_right h (by positivity)
       _ = 8000/L + 450/L^2 := by field_simp

/-- The digit sum divided by each input's own base-4/3 logarithm converges to
3/2 in natural density. The zero logarithms at 0 and 1 have no effect. -/
theorem full_sum_individual_concentration (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N : ℕ => (((Finset.range N).filter fun n =>
      ε ≤ |(a n : ℝ) / (Real.log n / Real.log (4/3)) - 3/2|).card : ℝ) / N)
      atTop (nhds 0) := by
  let L := fun n : ℕ => Real.log n / Real.log (4/3)
  let S := fun N : ℕ => ∑ n ∈ Finset.range N, (2*(a n : ℝ)-3*L N)^2
  let c := min 1 ε
  let d := c / 12
  have hc : 0 < c := lt_min (by norm_num) hε
  have hd : 0 < d := by dsimp [d]; positivity
  have hsmall : Tendsto (fun N : ℕ => (N:ℝ)^(-d) + (1:ℝ)/N) atTop (nhds 0) := by
    have h1 := (tendsto_rpow_neg_atTop hd).comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun N : ℕ => (1:ℝ)/N) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using h1.add h2
  have hbig : Tendsto (fun N : ℕ => S N / ((N:ℝ)*(L N)^2) / c^2) atTop (nhds 0) := by
    simpa [S,L] using full_sum_normalized_mean_square.div_const (c^2)
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ (by simpa using hsmall.add hbig)
  filter_upwards [eventually_ge_atTop 2] with N hN2
  simpa [one_div] using individual_cutoff_bound ε hε N hN2

private theorem residue_average (g : ℕ → ℝ) (a b : ℕ) (ha : a%2 = 1) :
    (∑ r ∈ Finset.range 4, g ((a*r+b)%4)) = g 0 + g 1 + g 2 + g 3 := by
  let c := a%4
  let d := b%4
  have hc : c = 1 ∨ c = 3 := by dsimp [c]; omega
  have hd : d ≤ 3 := by dsimp [d]; omega
  have hr (r : ℕ) : (a*r+b)%4 = (c*r+d)%4 := by dsimp [c,d]; simp [Nat.add_mod, Nat.mul_mod]
  simp_rw [hr]
  rcases hc with h | h <;> rw [h] <;> interval_cases d <;> norm_num [Finset.sum_range_succ] <;> ring
private theorem tail_sum_cap {r n : ℕ} (h : (fun z : ℕ => 3*(z/4))^[r] n = 0) : a n ≤ 3*r := by
  induction r generalizing n with
  | zero => simpa [a_zero] using congrArg a h |>.le
  | succ r ih =>
    rw [Function.iterate_succ_apply] at h
    have h1 := ih h
    rw [a_step]
    change a (3*(n/4)) ≤ _ at h1
    omega

section
variable (centered : ℕ → ℕ → ℤ)
    (hz : ∀ n, centered 0 n = 0)
    (hs : ∀ k n, centered (k+1) n = (2*((n%4:ℕ):ℤ)-3) + centered k (3*(n/4)))
include hz hs

theorem centered_exp_moment (u : ℝ) (k a b : ℕ) (ha : a%2 = 1) :
    (∑ n ∈ Finset.range (4^k), Real.exp (u * (centered k (a*n+b):ℝ))) =
      (4 * Real.cosh u * Real.cosh (2*u)) ^ k := by
  induction k generalizing a b with
  | zero => simp [hz]
  | succ k ih =>
    let g := fun r : ℕ => Real.exp (u*(2*(r:ℝ)-3))
    let C := 4 * Real.cosh u * Real.cosh (2*u)
    rw [pow_succ,sum_blocks]
    have factor (r : ℕ) : (∑ q ∈ Finset.range (4^k),
        Real.exp (u*(centered (k+1) (a*(4*q+r)+b):ℝ))) = g ((a*r+b)%4)*C^k := by
      have rearr (q : ℕ) : a*(4*q+r)+b = a*r+b+4*(a*q) := by ring
      have digit (q : ℕ) : (a*(4*q+r)+b)%4 = (a*r+b)%4 := by rw [rearr]; omega
      have next (q : ℕ) : 3*((a*(4*q+r)+b)/4) = (3*a)*q+3*((a*r+b)/4) := by
        rw [rearr,Nat.add_mul_div_left _ _ (by decide : 0 < 4)]
        ring
      simp only [hs, digit, next]
      simp only [Int.cast_add, Int.cast_sub, Int.cast_mul,
        Int.cast_ofNat, Int.cast_natCast, mul_add, Real.exp_add]
      rw [← Finset.mul_sum, ih (3*a) (3*((a*r+b)/4)) (by omega)]
    simp_rw [factor]
    rw [← Finset.sum_mul, residue_average g _ _ ha, pow_succ]
    have hg : g 0 + g 1 + g 2 + g 3 = C := by
      dsimp [g,C]
      simp only [Nat.cast_zero,Real.cosh_eq]
      ring_nf
      simp only [← Real.exp_add]
      ring_nf
    rw [hg]
    ring

/-- A full period satisfies a two-sided exponential moment bound for every real tilt. -/
theorem centered_exp_bound (u : ℝ) (k a b : ℕ) (ha : a%2 = 1) :
    (∑ n ∈ Finset.range (4^k), Real.exp (u * (centered k (a*n+b):ℝ))) ≤
      (4:ℝ)^k * Real.exp (5*u^2*k/2) := by
  rw [centered_exp_moment centered hz hs _ _ _ _ ha]
  have h : 4*Real.cosh u * Real.cosh (2*u) ≤ 4*Real.exp (5*u^2/2) := by
    calc _ ≤ 4 * Real.exp (u^2/2) * Real.exp ((2*u)^2/2) := by
              gcongr <;> apply Real.cosh_le_exp_half_sq
         _ = _ := by rw [mul_assoc,← Real.exp_add]; congr 2; ring
  calc _ ≤ (4*Real.exp (5*u^2/2))^k := pow_le_pow_left₀ (by positivity) h _
       _ = _ := by rw [mul_pow,← Real.exp_nat_mul]; congr 2; ring
private theorem exponential_blocks (u : ℝ) (k Q : ℕ) :
    ∑ n ∈ Finset.range (Q*4^k), Real.exp (u*(centered k n:ℝ)) ≤
      (Q:ℝ)*4^k*Real.exp (5*u^2*k/2) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Nat.succ_mul, Finset.sum_range_add]
    have b := centered_exp_bound centered hz hs u k 1 (Q*4^k) (by decide)
    simp only [Nat.one_mul] at b
    simp_rw [Nat.add_comm (Q*4^k)]
    push_cast
    nlinarith only [ih,b]

/-- The exponential moment transports to an arbitrary admissible quotient depth. -/
theorem window_exponential (N t k : ℕ) (h : 4^t*4^k ≤ 3^t*N) (u : ℝ) :
    ∑ n ∈ Finset.range N, Real.exp (u*(centered k ((fun z : ℕ => 3*(z/4))^[t] n):ℝ)) ≤
      20*N*Real.exp (5*u^2*k/2) := by
  let A := 3^t*N
  let B := 4^t*4^k
  let Q := A / B + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have lower : A ≤ B*Q := by
    dsimp [Q]
    have := Nat.lt_mul_div_succ A hB
    simpa [Nat.mul_comm] using this.le
  have upper : B*Q ≤ 2*A := by
    have hq := Nat.mul_div_le A B
    dsimp [Q]
    rw [Nat.mul_add, Nat.mul_one]
    change B ≤ A at h
    omega
  have hM : 3^t * N ≤ 4^t * (Q * 4^k) := by simpa [A,B,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using lower

  have wt := weight_sum N t (Q*4^k) (fun m => Real.exp (u*(centered k m:ℝ)))
    (fun _ => (Real.exp_pos _).le) hM
  have B := exponential_blocks centered hz hs u k Q
  have hu : (4:ℝ)^t*4^k*(Q:ℝ) ≤ 2*(3^t*(N:ℝ)) := by exact_mod_cast upper
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (3:ℝ)^t)
  nlinarith only [wt,mul_le_mul_of_nonneg_left B (by positivity : 0 ≤ 10*(4:ℝ)^t),
    mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 10*Real.exp (5*u^2*k/2))]

/-- A two-sided Chernoff bound for every window that fits in the contracted range. -/
theorem window_tail (N t k : ℕ) (h : 4^t*4^k ≤ 3^t*N) (η : ℝ) (he : 0 < η) :
    (((Finset.range N).filter fun n => η*k ≤ |(centered k ((fun z : ℕ => 3*(z/4))^[t] n):ℝ)|).card : ℝ)
      ≤ 40*N*Real.exp (-(η^2*k/10)) := by
  let w := fun n : ℕ => (centered k ((fun z : ℕ => 3*(z/4))^[t] n):ℝ)
  let B := (Finset.range N).filter fun n => η*k ≤ |w n|
  let u := η/5
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have term (n : ℕ) (hn : n ∈ B) : Real.exp (u*(η*k)) ≤
      Real.exp (u*w n) + Real.exp ((-u)*w n) := by
    have hb := (Finset.mem_filter.mp hn).2
    rcases le_or_gt 0 (w n) with hw | hw
    · rw [abs_of_nonneg hw] at hb
      exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb hu)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    · rw [abs_of_neg hw] at hb
      have ht := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb hu)
      rw [mul_neg,←neg_mul] at ht
      exact ht.trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  have count : (B.card:ℝ)*Real.exp (u*(η*k)) ≤ 40*N*Real.exp (5*u^2*k/2) := by
    calc _ = ∑ _n ∈ B, Real.exp (u*(η*k)) := by simp
         _ ≤ ∑ n ∈ B, (Real.exp (u*w n) + Real.exp ((-u)*w n)) := Finset.sum_le_sum term
         _ ≤ ∑ n ∈ Finset.range N, (Real.exp (u*w n) + Real.exp ((-u)*w n)) :=
           Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)
         _ ≤ _ := by
           rw [Finset.sum_add_distrib]
           have A := window_exponential centered hz hs N t k h u
           have C := window_exponential centered hz hs N t k h (-u)
           dsimp [w]
           rw [neg_sq] at C
           linarith
  change (B.card:ℝ) ≤ _
  apply le_of_mul_le_mul_right _ (Real.exp_pos (u*(η*k)))
  rw [mul_assoc,← Real.exp_add]
  have eqn : -(η^2*k/10)+u*(η*k) = 5*u^2*k/2 := by dsimp [u]; ring
  rw [eqn]
  exact count
theorem full_digit_tail_finite (N k J : ℕ) (L η : ℝ) (hη : 0 < η) (hL : 0 < L)
    (prev : 4^((J-1)*k)*4^k ≤ 3^((J-1)*k)*N)
    (last : 3^(J*k)*N ≤ 4^(J*k)*4^k) (lo : ((J*k:ℕ):ℝ) ≤ L) (hi : L ≤ ((J*k:ℕ):ℝ)+5*k)
    (small : 120*(k:ℝ) ≤ η*L) :
    (((Finset.range N).filter fun n => η*L ≤ |2*(a n:ℝ)-3*L|).card : ℝ) ≤
      40*J*N*Real.exp (-(η^2*k/40)) := by
  let W := fun j => (Finset.range N).filter fun n => (η/2)*k ≤ |(centered k ((fun z : ℕ => 3*(z/4))^[j*k] n):ℝ)|
  let E := (Finset.range N).filter fun n => η*L ≤ |2*(a n:ℝ)-3*L|
  have window (j : ℕ) (hj : j ∈ Finset.range J) :
      ((W j).card:ℝ) ≤ 40*N*Real.exp (-(η^2*k/40)) := by
    have elig := earlier_scale (Nat.mul_le_mul_right k (by have := Finset.mem_range.mp hj; omega : j ≤ J-1)) prev
    convert window_tail centered hz hs N (j*k) k elig (η/2) (by positivity) using 3
    ring
  have sub : E ⊆ (Finset.range J).biUnion W := by
    intro n hn
    obtain ⟨hnN,bad⟩ := Finset.mem_filter.mp hn
    by_contra! no
    have low (j : ℕ) (hj : j ∈ Finset.range J) :
        |(centered k ((fun z : ℕ => 3*(z/4))^[j*k] n):ℝ)| ≤ (η/2)*k := by
      by_contra! exceed
      exact no (Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_filter.mpr ⟨hnN, exceed.le⟩⟩)
    have blocks : |(centered (J*k) n:ℝ)| ≤ (η/2)*L := by
      rw [centered_blocks centered hz hs, Int.cast_sum]
      calc _ ≤ ∑ j ∈ Finset.range J, |(centered k ((fun z : ℕ => 3*(z/4))^[j*k] n):ℝ)| := Finset.abs_sum_le_sum_abs _ _
           _ ≤ ∑ _j ∈ Finset.range J, (η/2)*k := Finset.sum_le_sum low
           _ ≤ _ := by
             simp only [Finset.sum_const, Finset.card_range,nsmul_eq_mul]
             push_cast at lo
             nlinarith only [mul_le_mul_of_nonneg_left lo (by positivity : 0 ≤ η/2)]
    let m := (fun z : ℕ => 3*(z/4))^[J*k] n
    have l2 := Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hnN) (by positivity : 0 < 3^(J*k))
    have ml : m < 4^k := Nat.lt_of_mul_lt_mul_left ((iterate_sandwich (J*k) n).1.trans_lt (l2.trans_le last))
    have cap : (a m:ℝ) ≤ 3*(5*k:ℕ) := by exact_mod_cast tail_sum_cap (tail_cutoff ml)
    push_cast at cap
    have tel : 2*(a n:ℝ) - 3*(J*k:ℕ) = (centered (J*k) n:ℝ) + 2*(a m:ℝ) := by
      exact_mod_cast centered_telescope centered hz hs (J*k) n
    have hb := abs_le.mp blocks
    apply (not_lt_of_ge bad)
    apply abs_lt.mpr
    constructor <;> nlinarith only [hb.1,hb.2,tel,cap,lo,hi,small,
      mul_pos hη hL, (by positivity : 0 ≤ (a m:ℝ))]
  have uni : (E.card:ℝ) ≤ ∑ j ∈ Finset.range J, ((W j).card:ℝ) := by
    exact_mod_cast (Finset.card_le_card sub).trans Finset.card_biUnion_le
  apply uni.trans
  calc _ ≤ ∑ _j ∈ Finset.range J, 40*N*Real.exp (-(η^2*k/40)) := Finset.sum_le_sum window
       _ = _ := by simp; ring
private theorem cutoff_polynomial_tail_aux (η : ℝ) (he : 0 < η) (he1 : η ≤ 1) (N : ℕ) (hN : 2 ≤ N)
    (large : 240 ≤ η*(Real.log N/Real.log (4/3))) :
    let L := Real.log N / Real.log (4/3)
    (((Finset.range N).filter fun n => η*L ≤ |2*(a n:ℝ)-3*L|).card:ℝ) / N ≤
      (9600/η)*(N:ℝ)^(-(η^3/(9600*Real.log (4/3)))) := by
  intro L
  let g := Real.log (4/3 : ℝ)
  have hg : 0 < g := Real.log_pos (by norm_num)
  have hNr : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 < L := div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < N))) hg
  have loge : L*g = Real.log N := div_mul_cancel₀ _ hg.ne'
  let k := ⌊η*L/120⌋₊
  have h1 : (k:ℝ) ≤ η*L/120 := Nat.floor_le (by positivity)
  have h2 : η*L/120 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  change 240 ≤ η*L at large
  have small : 120*(k:ℝ) ≤ η*L := by linarith
  have lower : η*L ≤ 240*(k:ℝ) := by linarith
  have kpos : 0 < k := by exact_mod_cast (by linarith : (0:ℝ) < (k:ℝ))
  have span : 4^k ≤ N := by
    have h5 : Real.log 4 ≤ 5*g := by
      have h := Real.log_le_log (by norm_num : (0:ℝ)<4) (by norm_num : (4:ℝ) ≤ (4/3:ℝ)^5)
      simpa [Real.log_pow,g] using h
    have bound : 5*(k:ℝ) ≤ L := by nlinarith only [small, mul_le_mul_of_nonneg_right he1 hL.le, (by positivity : 0 ≤ (k:ℝ))]
    have hlog : Real.log ((4:ℝ)^k) ≤ Real.log N := by
      rw [Real.log_pow,←loge]
      nlinarith only [mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ (k:ℝ)),mul_le_mul_of_nonneg_right bound hg.le]
    exact_mod_cast (Real.log_le_log_iff (by positivity) hNr).mp hlog
  obtain ⟨J,prev,last,lo,hi⟩ := choose_scale N k kpos span
  have cnt := full_digit_tail_finite centered hz hs N k J L η he hL prev last lo hi small
  have jm : (J:ℝ) ≤ 240/η := by
    rw [le_div_iff₀ he]
    apply le_of_mul_le_mul_right _ hL
    push_cast at lo
    nlinarith only [mul_le_mul_of_nonneg_right lower (by positivity : 0 ≤ (J:ℝ)),lo]
  have expo : Real.exp (-(η^2*k/40)) ≤ (N:ℝ)^(-(η^3/(9600*g))) := by
    rw [Real.rpow_def_of_pos hNr,←loge]
    apply Real.exp_le_exp.mpr
    have eqn : L*g*-(η^3/(9600*g)) = -(η^3*L/9600) := by field_simp
    rw [eqn]
    nlinarith only [mul_le_mul_of_nonneg_left lower (sq_nonneg η)]
  apply (div_le_iff₀ hNr).mpr
  apply cnt.trans
  calc _ ≤ 40*(240/η)*(N:ℝ)*(N:ℝ)^(-(η^3/(9600*g))) := by gcongr
       _ = _ := by dsimp [g]; ring

end

theorem cutoff_polynomial_tail (η : ℝ) (he : 0 < η) (he1 : η ≤ 1) (N : ℕ) (hN : 2 ≤ N)
    (large : 240 ≤ η*(Real.log N/Real.log (4/3))) :
    let L := Real.log N / Real.log (4/3)
    (((Finset.range N).filter fun n => η*L ≤ |2*(a n:ℝ)-3*L|).card:ℝ) / N ≤
      (9600/η)*(N:ℝ)^(-(η^3/(9600*Real.log (4/3)))) := by
  let f := fun n : ℕ => 3*(n/4)
  let centered := fun (r n : ℕ) =>
    2*(OMA.S_oeis_a244041.a n : ℤ) - 3*r - 2*(OMA.S_oeis_a244041.a (f^[r] n) : ℤ)
  have zero (n : ℕ) : centered 0 n = 0 := by simp [centered]
  have next (r n : ℕ) : centered (r+1) n =
      (2*((n%4:ℕ):ℤ)-3) + centered r (3*(n/4)) := by
    have h : (OMA.S_oeis_a244041.a n : ℤ) =
        (n%4:ℕ) + (OMA.S_oeis_a244041.a (3*(n/4)) : ℤ) := by
      exact_mod_cast OMA.R_oeis_a244041_R1.a_step n
    simp only [centered, Function.iterate_succ_apply, Nat.cast_add, Nat.cast_one]
    change 2 * _ - 3 * ((r:ℤ) + 1) - 2 * (OMA.S_oeis_a244041.a (f^[r] (3*(n/4))):ℤ) = _
    omega
  exact cutoff_polynomial_tail_aux centered zero next η he he1 N hN large

/-- Polynomial decay in N for deviations of the full digit sum divided by each
input's own logarithmic length. All constants and the cutoff are explicit. -/
theorem full_sum_individual_power_saving (ε : ℝ) (he : 0 < ε) (N : ℕ) (hN : 2 ≤ N)
    (large : 240 ≤ min 1 ε * (Real.log N / Real.log (4/3))) :
    let L := fun n : ℕ => Real.log n / Real.log (4/3)
    let c := min 1 ε
    let δ := min (c/12) (c^3/(9600*Real.log (4/3)))
    (((Finset.range N).filter fun n => ε ≤ |(a n:ℝ)/L n-3/2|).card:ℝ) ≤
      (2+9600/c)*(N:ℝ)^(1-δ) := by
  intro L c δ
  have hc : 0 < c := lt_min (by norm_num) he
  have hc1 : c ≤ 1 := min_le_left _ _
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hn' : 0 < (N:ℝ) := by positivity
  have h₁ := individual_cutoff_card ε he N hN
  have h₂ := cutoff_polynomial_tail c hc hc1 N hN large
  have hd1 : δ ≤ c/12 := min_le_left _ _
  have hd2 : δ ≤ c^3/(9600*Real.log (4/3)) := min_le_right _ _
  have hpow {e : ℝ} (h : δ ≤ e) : (N:ℝ)^(-e) ≤ (N:ℝ)^(-δ) :=
    Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg h)
  have lone : (1:ℝ)/N ≤ (N:ℝ)^(-δ) := by
    have ht : δ ≤ 1 := by linarith
    simpa [Real.rpow_neg_one,one_div] using hpow ht
  have frac : (((Finset.range N).filter fun n => ε ≤ |(a n:ℝ)/L n-3/2|).card:ℝ)/N ≤
      (2+9600/c)*(N:ℝ)^(-δ) := by
    apply h₁.trans
    calc _ ≤ ((N:ℝ)^(-δ)+(N:ℝ)^(-δ)) + (9600/c)*(N:ℝ)^(-(c^3/(9600*Real.log (4/3)))) :=
             add_le_add (add_le_add (hpow hd1) lone) h₂
         _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left (hpow hd2) (by positivity : 0 ≤ 9600/c)]
  have ret := (div_le_iff₀ hn').mp frac
  rwa [show 1-δ = -δ+1 by ring, Real.rpow_add hn',Real.rpow_one,←mul_assoc]

/-- Every fixed deviation from the full mean has a polynomially sparse set of inputs. -/
theorem polynomially_few_digit_deviations (ε : ℝ) (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ N : ℕ in atTop,
      (((Finset.range N).filter fun n =>
        ε ≤ |(a n:ℝ)/(Real.log n / Real.log (4/3))-3/2|).card:ℝ) ≤ C*(N:ℝ)^(1-δ) := by
  let c := min 1 ε
  have hc : 0 < c := lt_min (by norm_num) he
  have hg : 0 < Real.log (4/3:ℝ) := Real.log_pos (by norm_num)
  refine ⟨min (c/12) (c^3/(9600*Real.log (4/3))), lt_min (by positivity) (by positivity),
    2+9600/c, by positivity, ?_⟩
  have h : Tendsto (fun N : ℕ => Real.log N / Real.log (4/3)) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hg
  filter_upwards [eventually_ge_atTop 2,(tendsto_atTop.mp h) (240/c)] with N hN hcut
  exact full_sum_individual_power_saving ε he N hN (by
    have b := (div_le_iff₀ hc).mp hcut
    simpa [c,mul_comm] using b)

theorem main : H1 → H2 → OMA.R_oeis_a244041_R1.H2 := by
  let f := fun m : ℕ => 3 * (m / 4)
  let nz := fun n : ℕ => ((Finset.range n).filter fun i => f^[i] n % 4 ≠ 0).card
  let digits := fun n : ℕ => ((Finset.range n).filter fun i => f^[i] n ≠ 0).card
  intro rank residual
  obtain ⟨c, hc, small⟩ := residual
  let C : ℝ := Real.log 4 / Real.log (4/3) + 1
  have hlog : 0 < Real.log (4/3 : ℝ) := Real.log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨min c (1 / (2*C)), lt_min hc (by positivity), ?_⟩
  filter_upwards [small, eventually_ge_atTop 1] with n hsmall hn
  let k := Nat.log 4 n + 1
  change min c (1 / (2*C)) * (digits n : ℝ) ≤ (nz n : ℝ)
  by_cases h : 2 * nz n ≤ k
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
      (hsmall (rank k n h))
  · have hnk : n < 4^k := Nat.lt_pow_succ_log_self (by decide : 1 < 4) n
    have hlogn : Real.log n ≤ (k : ℝ) * Real.log 4 := by
      have hw : (n : ℝ) ≤ (4 : ℝ)^k := by exact_mod_cast hnk.le
      simpa only [Real.log_pow] using Real.log_le_log (by exact_mod_cast hn : (0:ℝ)<n) hw
    have hlen : (digits n : ℝ) ≤ C * k := by
      have hd := digits_le_log n
      change (digits n : ℝ) ≤ _ at hd
      have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by dsimp [k]; omega)
      have hdiv := div_le_div_of_nonneg_right hlogn hlog.le
      dsimp [C]
      calc (digits n : ℝ) ≤ Real.log n / Real.log (4/3) + 1 := hd
           _ ≤ ((k : ℝ) * Real.log 4) / Real.log (4/3) + k := by linarith
           _ = _ := by ring
    have hkn : (k : ℝ) ≤ 2 * (nz n : ℝ) := by
      exact_mod_cast (show k ≤ 2*nz n by omega)
    have hlen' : (digits n : ℝ) ≤ (2*C) * (nz n : ℝ) := by nlinarith [mul_le_mul_of_nonneg_left hkn hC.le]
    apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith

end OMA.R_oeis_a244041_R1_H2_R1
