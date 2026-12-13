import OMAStatements.S_oeis_a214948

/-!
# Ratio limit for OEIS A214948

Source: https://oeis.org/A214948 (Bill McEachen’s ratio conjecture).
Credit: @ThatServerGuy

Let `p n` count partitions, and choose `r` so that `∑' n ≥ 1, p n * r^n = 1`.
Removing one copy of a part gives a convolution equation for the coefficients
`a n * r^n`. The tail series `H` of the weights `p n * r^n` turns this equation
into `H * (1 - X) * B = F`, with an absolutely summable forcing series `F`.
The coefficients of `1 - (1 - 3*X/5)*H` have absolute sum less than `1/2`.
A bound on finite convolution sums then gives absolute summability of the
first differences of `a n * r^n`; their sum is `F(1)/H(1) > 0`.

The numerical parts use rational arithmetic: bounded-part counts through 140
for the root enclosure, 30 coefficients and a geometric tail for the
contraction, and a Taylor bound for the logarithmic interval.
-/


/-! ## Partition bounds and removal of one occurrence of a part -/

namespace A214948Probe

private def occurrences (n i : ℕ) : ℕ :=
  ∑ p : Nat.Partition n, p.parts.count i

theorem partition_bound (n : ℕ) : Fintype.card (Nat.Partition n) ≤ 2 ^ (n - 1) := by
  rw [← composition_card]
  exact Fintype.card_le_of_surjective _ Nat.Partition.ofComposition_surj

theorem occurrences_remove_one {n i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    occurrences n i = occurrences (n - i) i + Fintype.card (Nat.Partition (n - i)) := by
  classical
  let e := Nat.Partition.partitionWithPartEquiv hi hin
  unfold occurrences
  calc
    ∑ p : Nat.Partition n, p.parts.count i =
        ∑ p : {p : Nat.Partition n // i ∈ p.parts}, p.val.parts.count i := by
      have h := Fintype.sum_subtype_add_sum_subtype
        (fun p : Nat.Partition n => i ∈ p.parts) (fun p => p.parts.count i)
      have hz : ∀ p : {p : Nat.Partition n // i ∉ p.parts}, p.val.parts.count i = 0 :=
        fun p => Multiset.count_eq_zero.mpr p.property
      simpa only [hz, Finset.sum_const_zero, add_zero] using h.symm
    _ = ∑ q : Nat.Partition (n - i), (q.parts.count i + 1) := by
      rw [← e.symm.sum_comp (fun p => p.val.parts.count i)]
      simp [e]
    _ = _ := by simp [Finset.sum_add_distrib]

end A214948Probe

/-! ## The convolution recurrence for the sequence in the statement -/

namespace A214948Renewal

open Finset OMA.S_oeis_a214948

def p (n : ℕ) := Fintype.card (Nat.Partition n)

def countPart (n i : ℕ) := ∑ v : Nat.Partition n, v.parts.count i

def repeats (n : ℕ) := ∑ i ∈ range n, a i * countPart (n-i) i

theorem start_zero : a 0 = 0 := by rw [a, Nat.strongRec_eq]; simp
theorem start_one : a 1 = 1 := by rw [a, Nat.strongRec_eq]; simp

theorem count_remove {n i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    countPart n i = countPart (n-i) i + p (n-i) :=
  A214948Probe.occurrences_remove_one hi hin

theorem count_of_lt {n i : ℕ} (hn : n < i) : countPart n i = 0 := by
  apply sum_eq_zero
  intro v _
  exact Multiset.count_eq_zero.mpr (fun h => hn.not_ge (Nat.Partition.le_of_mem_parts h))

theorem partition_weight {n : ℕ} (v : Nat.Partition n) :
    (v.parts.map fun i => if i < n then a i else 0).sum =
      ∑ i ∈ range n, a i * v.parts.count i := by
  classical
  let w := fun i => if i < n then a i else 0
  calc
    _ = ∑ i ∈ v.parts.toFinset, w i * v.parts.count i := by
      rw [sum_multiset_map_count]; simp [w, Nat.mul_comm]
    _ = ∑ i ∈ range (n+1), w i * v.parts.count i := by
      apply sum_subset
      · intro i hi
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.Partition.le_of_mem_parts (by simpa using hi)))
      · intro i _ hi
        simp [Multiset.count_eq_zero.mpr (by simpa using hi : i ∉ v.parts)]
    _ = _ := by
      rw [sum_range_succ]; simp only [w, lt_irrefl, if_false, zero_mul, add_zero]
      exact sum_congr rfl (fun i hi => by rw [if_pos (mem_range.mp hi)])

theorem recurrence_count {n : ℕ} (hn : 2 ≤ n) :
    a n = ∑ i ∈ range n, a i * countPart n i := by
  classical
  let w := fun v : Nat.Partition n => (v.parts.map fun i => if i < n then a i else 0).sum
  have unfold_a : a n = ∑ v ∈ univ.filter (fun v : Nat.Partition n => v.parts ≠ {n}), w v := by
    conv_lhs => rw [a, Nat.strongRec_eq]
    simp only [show n ≠ 0 by omega, show n ≠ 1 by omega, if_false]
    rfl
  rw [unfold_a, sum_filter_of_ne]
  · simp_rw [show ∀ v, w v = ∑ i ∈ range n, a i * v.parts.count i from partition_weight]
    rw [sum_comm]; simp [countPart, mul_sum]
  · intro v _ h heq
    exact h (by simp [w, heq])

theorem recurrence (n : ℕ) :
    a n = (if n = 1 then 1 else 0) + (∑ i ∈ range n, a i * p (n-i)) + repeats n := by
  rcases n with _ | n
  · simp [start_zero, repeats]
  rcases n with _ | n
  · simp [start_one, start_zero, repeats]
  rw [recurrence_count (by omega), if_neg (by omega), zero_add, repeats, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  by_cases hi0 : i = 0
  · simp [hi0, start_zero]
  rw [count_remove (by omega) (Nat.le_of_lt (mem_range.mp hi)), Nat.mul_add, Nat.add_comm]

end A214948Renewal

/-! ## Absolute summability by contraction and the renewal limit -/

namespace A214948Renewal

open PowerSeries Finset Filter
open scoped Topology

noncomputable def mass (u : PowerSeries ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ range N, |coeff n u|

def AbsSummable (u : PowerSeries ℝ) : Prop := Summable fun n => |coeff n u|

noncomputable def total (u : PowerSeries ℝ) : ℝ := ∑' n, coeff n u

theorem mass_nonneg (u : PowerSeries ℝ) (N : ℕ) : 0 ≤ mass u N :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem mass_le_tsum {u : PowerSeries ℝ} (h : AbsSummable u) (N : ℕ) :
    mass u N ≤ ∑' n, |coeff n u| := h.sum_le_tsum _ (fun _ _ => abs_nonneg _)

theorem mass_add_le (u v : PowerSeries ℝ) (N : ℕ) :
    mass (u + v) N ≤ mass u N + mass v N := by
  unfold mass
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by simpa only [map_add] using abs_add_le (coeff i u) (coeff i v)

theorem mass_mul_le (u v : PowerSeries ℝ) (N : ℕ) :
    mass (u * v) N ≤ mass u N * mass v N := by
  unfold mass
  calc
    _ ≤ ∑ n ∈ range N, ∑ k ∈ range (n+1), |coeff k u| * |coeff (n-k) v| := by
      apply sum_le_sum
      intro n _
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simpa [Real.norm_eq_abs, abs_mul] using
        (norm_sum_le (range (n+1)) (fun k => coeff k u * coeff (n-k) v))
    _ = ∑ i ∈ range N, ∑ j ∈ range (N-i), |coeff i u| * |coeff j v| := by
      simpa using sum_range_diag_flip N (fun i j => |coeff i u| * |coeff j v|)
    _ ≤ ∑ i ∈ range N, ∑ j ∈ range N, |coeff i u| * |coeff j v| := by
      apply sum_le_sum
      intro i _
      exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le N i))
        (fun _ _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = _ := by simp only [sum_mul, mul_sum]; exact sum_comm

theorem summable_of_contraction {d f k : PowerSeries ℝ} (eqn : d = f + k*d)
    (hf : AbsSummable f) (hk : AbsSummable k) (hc : (∑' n, |coeff n k|) < 1) :
    AbsSummable d := by
  apply summable_of_sum_range_le (fun _ => abs_nonneg _)
    (c := (∑' n, |coeff n f|)/(1 - ∑' n, |coeff n k|))
  intro N
  change mass d N ≤ _
  have h := calc
    mass d N = mass (f + k*d) N := congrArg (fun p => mass p N) eqn
    _ ≤ mass f N + mass (k*d) N := mass_add_le _ _ _
    _ ≤ (∑' n, |coeff n f|) + (∑' n, |coeff n k|) * mass d N :=
      add_le_add (mass_le_tsum hf N) ((mass_mul_le _ _ _).trans
        (mul_le_mul_of_nonneg_right (mass_le_tsum hk N) (mass_nonneg _ _)))
  apply (le_div_iff₀ (sub_pos.mpr hc)).mpr
  linarith

theorem AbsSummable.mul {u v : PowerSeries ℝ} (hu : AbsSummable u) (hv : AbsSummable v) :
    AbsSummable (u*v) := by
  simpa only [AbsSummable, coeff_mul, Real.norm_eq_abs] using
    (summable_norm_sum_mul_antidiagonal_of_summable_norm (f := fun n => coeff n u)
      (g := fun n => coeff n v) (by simpa [AbsSummable, Real.norm_eq_abs] using hu)
      (by simpa [AbsSummable, Real.norm_eq_abs] using hv))

theorem total_mul {u v : PowerSeries ℝ} (hu : AbsSummable u) (hv : AbsSummable v) :
    total (u*v) = total u * total v := by
  simpa only [total, coeff_mul] using
    (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (f := fun n => coeff n u)
      (g := fun n => coeff n v) (by simpa [AbsSummable, Real.norm_eq_abs] using hu)
      (by simpa [AbsSummable, Real.norm_eq_abs] using hv)).symm

theorem telescope (b : PowerSeries ℝ) (n : ℕ) :
    ∑ i ∈ range (n+1), coeff i ((1-X)*b) = coeff n b := by
  induction n with
  | zero => simp [sub_mul]
  | succ n ih => rw [sum_range_succ, ih]; simp [sub_mul, coeff_succ_X_mul]

theorem renewal_limit {b h f m : PowerSeries ℝ} (eqn : h*((1-X)*b) = f)
    (hh : AbsSummable h) (hh0 : total h ≠ 0) (hf : AbsSummable f) (hm : AbsSummable m)
    (hk : AbsSummable (1-m*h)) (hc : (∑' n, |coeff n (1-m*h)|) < 1) :
    Tendsto (fun n => coeff n b) atTop (𝓝 (total f / total h)) := by
  let d := (1-X)*b
  have hd : AbsSummable d := summable_of_contraction (f := m*f) (k := 1-m*h) (by
    rw [← eqn]; dsimp [d]; ring) (hm.mul hf) hk hc
  have hs : Summable fun i => coeff i d := (by simpa [AbsSummable, Real.norm_eq_abs] using hd :
    Summable fun i => ‖coeff i d‖).of_norm
  have hval : total d = total f / total h := (eq_div_iff hh0).2 (by
    rw [mul_comm, ← total_mul hh hd]; exact congrArg total eqn)
  have hp := hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  rw [← hval]
  simpa only [Function.comp_def, d, telescope, total] using hp

end A214948Renewal

/-! ## The exact identity for the normalized power series -/

namespace A214948Renewal

open PowerSeries Finset OMA.S_oeis_a214948

noncomputable def bSeries (r : ℝ) : PowerSeries ℝ := mk fun n => (a n : ℝ) * r^n
noncomputable def qSeries (r : ℝ) : PowerSeries ℝ :=
  mk fun n => if n = 0 then 0 else (p n : ℝ) * r^n
noncomputable def fSeries (r : ℝ) : PowerSeries ℝ :=
  mk fun n => ((if n = 1 then 1 else 0) + (repeats n : ℝ)) * r^n

theorem normalized_product (r : ℝ) (n : ℕ) :
    coeff n (bSeries r * qSeries r) = (∑ i ∈ range n, (a i : ℝ) * p (n-i)) * r^n := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ]
  simp only [bSeries, qSeries, coeff_mk, Nat.sub_self, if_true, mul_zero, add_zero, sum_mul]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  rw [if_neg (by omega : n-i ≠ 0)]
  calc
    _ = ((a i : ℝ) * p (n-i)) * (r^i * r^(n-i)) := by ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le h.le]

theorem normalized_equation (r : ℝ) :
    (1-qSeries r) * bSeries r = fSeries r := by
  ext n
  rw [sub_mul, one_mul, mul_comm (qSeries r), map_sub, normalized_product]
  simp only [bSeries, fSeries, coeff_mk]
  have h := congrArg (fun m : ℕ => (m : ℝ)) (recurrence n)
  push_cast at h
  linear_combination (r^n)*h

noncomputable def hSeries (r : ℝ) : PowerSeries ℝ :=
  mk fun n => 1 - ∑ i ∈ range (n+1), coeff i (qSeries r)

theorem factor (r : ℝ) : (1-X) * hSeries r = 1-qSeries r := by
  ext n
  cases n with
  | zero => simp [sub_mul, qSeries, hSeries]
  | succ n =>
    simp only [sub_mul, one_mul, map_sub, coeff_succ_X_mul, hSeries, coeff_mk, coeff_one,
      Nat.succ_ne_zero, if_false, zero_sub]
    rw [sum_range_succ]; ring

theorem particular_renewal (r : ℝ) : hSeries r * ((1-X) * bSeries r) = fSeries r := by
  rw [← mul_assoc, mul_comm (hSeries r), factor, normalized_equation]

end A214948Renewal

/-! ## Bounds for the sequence and for the forcing term -/

namespace A214948Renewal

open Finset OMA.S_oeis_a214948 PowerSeries

theorem count_zero (n : ℕ) : countPart n 0 = 0 := by
  apply sum_eq_zero
  intro v _
  exact Multiset.count_eq_zero.mpr (fun h => (v.parts_pos h).false)

theorem count_bound (n i : ℕ) : countPart n i ≤ 2^(n-i) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases i with _ | i
    · simp [count_zero]
    by_cases hi : i+1 ≤ n
    · rw [count_remove (by omega) hi]
      generalize hd : n-(i+1) = d
      have hrec := ih d (by omega)
      have hp : p d ≤ 2^(d-1) := A214948Probe.partition_bound d
      cases d with
      | zero => simp [count_of_lt (Nat.succ_pos i)] at *; omega
      | succ j =>
        have hmono : (2 : ℕ)^(j+1-(i+1)) ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
        rw [pow_succ]; simp only [Nat.add_sub_cancel] at hp; omega
    · rw [count_of_lt (by omega)]; exact Nat.zero_le _

theorem convolution_bound (n : ℕ) :
    ∑ i ∈ range n, 4^i * 2^(n-i) ≤ (4 : ℕ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h : ∑ i ∈ range n, 4^i * 2^(n+1-i) = (∑ i ∈ range n, 4^i * 2^(n-i)) * 2 := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i hi
      rw [show n+1-i = n-i+1 by have := mem_range.mp hi; omega, pow_succ, mul_assoc]
    rw [h, show n+1-n=1 by omega, pow_one, pow_succ]; omega

theorem a_bound (n : ℕ) : a n ≤ 4^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n = 0
    · simp [h0, start_zero]
    by_cases h1 : n = 1
    · simp [h1, start_one]
    rw [recurrence_count (by omega)]
    exact (sum_le_sum fun i hi => Nat.mul_le_mul (ih i (mem_range.mp hi)) (count_bound n i)).trans
      (convolution_bound n)

theorem repeat_bound (n : ℕ) : repeats n ≤ n * 2^n := by
  unfold repeats
  calc
    _ ≤ ∑ i ∈ range n, 2^n := by
      apply sum_le_sum
      intro i hi
      by_cases hm : i ≤ n-i
      · calc
          _ ≤ 4^i * 2^(n-i-i) := Nat.mul_le_mul (a_bound i) (count_bound _ _)
          _ = 2^n := by
            rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul, ← pow_add]
            congr 1; omega
      · simp [count_of_lt (Nat.lt_of_not_ge hm)]
    _ = _ := by simp

theorem forcing_summable {r : ℝ} (hr : 0 ≤ r) (hrt : 2*r < 1) : AbsSummable (fSeries r) := by
  have hgeo : Summable fun n : ℕ => (n : ℝ) * (2*r)^n := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖2*r‖ < 1 by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hrt)
  have hfirst := (hasSum_ite_eq (1 : ℕ) r).summable
  apply (hfirst.add hgeo).of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_)
  simp only [fSeries, coeff_mk]
  change |((if n=1 then 1 else 0) + (repeats n : ℝ))*r^n| ≤
    (if n=1 then r else 0) + (n : ℝ)*(2*r)^n
  rw [abs_of_nonneg (by positivity), add_mul, mul_pow]
  have hx : (repeats n : ℝ) ≤ (n : ℝ)*2^n := by exact_mod_cast repeat_bound n
  have hmul := mul_le_mul_of_nonneg_right hx (pow_nonneg hr n)
  by_cases h : n=1 <;> simp [h, mul_assoc] at * <;> linarith

end A214948Renewal

/-! ## Geometric tail bounds and continuity of the partition series -/

namespace A214948Renewal

open PowerSeries Finset

theorem q_nonneg {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : 0 ≤ coeff n (qSeries r) := by
  simp only [qSeries, coeff_mk]; split_ifs <;> positivity

theorem q_bound {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : coeff n (qSeries r) ≤ (2*r)^n := by
  have hp : (p n : ℝ) ≤ 2^n := by
    exact_mod_cast (A214948Probe.partition_bound n).trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  simp only [qSeries, coeff_mk, mul_pow]; split_ifs
  · positivity
  · exact mul_le_mul_of_nonneg_right hp (pow_nonneg hr n)

theorem q_summable {r : ℝ} (hr : 0 ≤ r) (hrt : 2*r < 1) : Summable fun n => coeff n (qSeries r) :=
  (summable_geometric_of_lt_one (by positivity : 0 ≤ 2*r) hrt).of_nonneg_of_le (q_nonneg hr) (q_bound hr)

theorem qtail_bound {r t : ℝ} (hr : 0 ≤ r) (hrt : 2*r ≤ t) (ht : t < 1) (N : ℕ) :
    (∑' j, coeff (j+N) (qSeries r)) ≤ t^N * (1-t)⁻¹ := by
  have ht0 : 0 ≤ t := le_trans (by positivity : 0 ≤ 2*r) hrt
  have hg := summable_geometric_of_lt_one ht0 ht
  have hq := (summable_nat_add_iff N).2 (q_summable hr (hrt.trans_lt ht))
  calc
    _ ≤ ∑' j : ℕ, t^N * t^j := hq.tsum_le_tsum (fun j => calc
      _ ≤ (2*r)^(j+N) := q_bound hr _
      _ ≤ t^(j+N) := pow_le_pow_left₀ (by positivity) hrt _
      _ = _ := by rw [pow_add, mul_comm]) (hg.mul_left _)
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one ht0 ht]

theorem h_tail {r : ℝ} (hr : 0 ≤ r) (hrt : 2*r < 1) (hroot : total (qSeries r) = 1) (n : ℕ) :
    coeff n (hSeries r) = ∑' j, coeff (j+(n+1)) (qSeries r) := by
  have h := (q_summable hr hrt).sum_add_tsum_nat_add (n+1)
  simp only [hSeries, coeff_mk]; unfold total at hroot; linarith

theorem h_nonneg {r : ℝ} (hr : 0 ≤ r) (hrt : 2*r < 1) (hroot : total (qSeries r) = 1) (n : ℕ) :
    0 ≤ coeff n (hSeries r) := by
  rw [h_tail hr hrt hroot]; exact tsum_nonneg (fun _ => q_nonneg hr _)

theorem h_summable {r : ℝ} (hr : 0 ≤ r) (hrt : 2*r < 1) (hroot : total (qSeries r) = 1) :
    AbsSummable (hSeries r) := by
  have ht0 : 0 ≤ 2*r := by positivity
  have hg := (summable_geometric_of_lt_one ht0 hrt).mul_right ((2*r)*(1-2*r)⁻¹)
  apply hg.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_)
  rw [abs_of_nonneg (h_nonneg hr hrt hroot n), h_tail hr hrt hroot]
  simpa only [pow_succ, mul_assoc] using qtail_bound hr (le_refl (2*r)) hrt (n+1)

theorem root_continuous {l u : ℝ} (hl : 0 ≤ l) (hu : 2*u < 1) (hlu : l ≤ u) :
    ContinuousOn (fun x => total (qSeries x)) (Set.Icc l u) := by
  have hu0 := hl.trans hlu
  apply continuousOn_tsum (u := fun n : ℕ => (2*u)^n)
  · intro n; simp only [qSeries, coeff_mk]; split_ifs <;> fun_prop
  · exact summable_geometric_of_lt_one (by positivity) hu
  · intro n x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (q_nonneg (hl.trans hx.1) n)]
    exact (q_bound (hl.trans hx.1) n).trans (pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2]) n)

end A214948Renewal

/-! ## Counting partitions with bounded parts -/

namespace A214948Renewal

abbrev BoundedPart (k n : ℕ) := {v : Nat.Partition n // ∀ i ∈ v.parts, i ≤ k}

def boundedSplit (k n : ℕ) (h : k+1 ≤ n) : BoundedPart (k+1) n ≃
    BoundedPart k n ⊕ BoundedPart (k+1) (n-(k+1)) where
  toFun v := if hm : k+1 ∈ v.val.parts then
    .inr ⟨Nat.Partition.partitionWithPartEquiv (by omega) h ⟨v.val, hm⟩,
      fun i hi => v.property i ((v.val.parts.erase_subset (k+1)) (by simpa using hi))⟩
    else .inl ⟨v.val, fun i hi => by
      have := v.property i hi
      have : i ≠ k+1 := fun he => hm (he ▸ hi)
      omega⟩
  invFun v := match v with
    | .inl u => ⟨u.val, fun i hi => (u.property i hi).trans (Nat.le_succ _)⟩
    | .inr w => ⟨((Nat.Partition.partitionWithPartEquiv (by omega) h).symm w.val).val,
        fun i hi => by
          simp only [Nat.Partition.partitionWithPartEquiv_symm_apply_parts, Multiset.mem_cons] at hi
          rcases hi with rfl | hi
          · rfl
          · exact w.property _ hi⟩
  left_inv v := by
    dsimp only
    split_ifs with hm
    · apply Subtype.ext
      dsimp only
      exact congrArg (fun t : {u : Nat.Partition n // k+1 ∈ u.parts} => t.val)
        ((Nat.Partition.partitionWithPartEquiv (by omega) h).symm_apply_apply ⟨v.val, hm⟩)
    · rfl
  right_inv v := by
    cases v with
    | inl u =>
      have hnot : k+1 ∉ u.val.parts := by intro hm; have := u.property _ hm; omega
      simp [hnot]
    | inr w =>
      let e := Nat.Partition.partitionWithPartEquiv (by omega) h
      have hm := (e.symm w.val).property
      dsimp only
      rw [dif_pos hm]
      exact congrArg Sum.inr (Subtype.ext (e.apply_symm_apply w.val))

theorem count_big (k n : ℕ) (h : n ≤ k) : Fintype.card (BoundedPart k n) = p n := by
  apply Fintype.card_congr
  exact { toFun := Subtype.val, invFun := fun v => ⟨v,fun _ hi => (Nat.Partition.le_of_mem_parts hi).trans h⟩,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }

theorem count_none (n : ℕ) : Fintype.card (BoundedPart 0 (n+1)) = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun v => ?_⟩
  have hempty : v.val.parts = 0 := Multiset.eq_zero_of_forall_notMem (fun i hi => by
    have := v.property i hi; have := v.val.parts_pos hi; omega)
  have := v.val.parts_sum
  simp [hempty] at this

def extendRow (k : ℕ) (old : List ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => let prev := extendRow k old n
           prev ++ [old[n]?.getD 0 + if k ≤ n then prev[n-k]?.getD 0 else 0]

def table (N : ℕ) : ℕ → List ℕ
  | 0 => 1 :: List.replicate N 0
  | k+1 => extendRow (k+1) (table N k) (N+1)

theorem extend_length (k : ℕ) (old : List ℕ) (n : ℕ) : (extendRow k old n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [extendRow, ih]

theorem extend_correct (k N : ℕ) (old : List ℕ)
    (ho : ∀ i ≤ N, old[i]? = some (Fintype.card (BoundedPart k i))) :
    ∀ n ≤ N+1, ∀ i < n, (extendRow (k+1) old n)[i]? = some (Fintype.card (BoundedPart (k+1) i)) := by
  intro n
  induction n with
  | zero => intro _ i hi; omega
  | succ n ih =>
    intro hn i hi
    simp only [extendRow]
    by_cases h : i < n
    · rw [List.getElem?_append_left (by simpa [extend_length] using h)]
      exact ih (by omega) _ h
    · have hin : i = n := by omega
      subst i
      rw [List.getElem?_append_right (by simp [extend_length]), extend_length]
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, ho n (by omega), Option.getD_some]
      by_cases hkn : k+1 ≤ n
      · rw [if_pos hkn, ih (by omega) (n-(k+1)) (by omega)]
        simpa using (Fintype.card_congr (boundedSplit k n hkn)).symm
      · rw [if_neg hkn, Nat.add_zero, count_big _ _ (by omega), count_big _ _ (by omega)]

theorem table_correct (N k : ℕ) (i : ℕ) (hi : i ≤ N) :
    (table N k)[i]? = some (Fintype.card (BoundedPart k i)) := by
  induction k generalizing i with
  | zero =>
    cases i with
    | zero => simp [table, count_big, p]
    | succ n => simp [table, count_none, Nat.lt_of_succ_le hi]
  | succ k ih => exact extend_correct k N _ ih _ (le_refl _) i (by omega)

theorem lookup (N i : ℕ) (hi : i ≤ N) : (table N N)[i]? = some (p i) := by
  rw [table_correct N N i hi, count_big _ _ hi]


end A214948Renewal

/-! ## Evaluation of a finite prefix at rational endpoints -/

namespace A214948Renewal

open PowerSeries Finset

def rLo : ℚ := 37059971580214554 / 10^17
def rHi : ℚ := 37059971580214555 / 10^17

def evalCoeffs (x : ℚ) (v : List ℕ) : ℚ := v.foldr (fun a y => a + x*y) 0

theorem eval_formula (x : ℚ) (v : List ℕ) :
    evalCoeffs x v = ∑ i ∈ range v.length, (v[i]?.getD 0 : ℚ) * x^i := by
  induction v with
  | nil => simp [evalCoeffs]
  | cons a v ih =>
    rw [List.length_cons, sum_range_succ']
    change (a : ℚ) + x * evalCoeffs x v = _
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, pow_zero, mul_one]
    rw [ih, mul_sum, add_comm]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [pow_succ]; ring

theorem table_length (N k : ℕ) : (table N k).length = N+1 := by
  cases k <;> simp [table, extend_length]

def qPrefix (x : ℚ) (N : ℕ) := evalCoeffs x (table N N) - 1

theorem prefix_eq (x : ℚ) (N : ℕ) :
    (qPrefix x N : ℝ) = ∑ i ∈ range (N+1), coeff i (qSeries (x : ℝ)) := by
  rw [qPrefix, eval_formula, table_length]
  push_cast
  simp only [qSeries, coeff_mk, sum_range_succ']
  simp only [lookup N 0 (Nat.zero_le _), Option.getD_some, pow_zero, mul_one, p, Fintype.card_unique,
    Nat.cast_one, if_true, Nat.succ_ne_zero, if_false, add_zero]
  rw [add_sub_cancel_right]
  apply sum_congr rfl
  intro i hi
  rw [lookup N (i+1) (mem_range.mp hi)]; simp [p]

end A214948Renewal

/-! ## Checking successive rows of the partition table -/

namespace A214948Renewal

def rowCheck : List ℕ → List ℕ → List ℕ → Bool
  | [], [], _ => true
  | a :: as, b :: bs, c :: cs => (a+c == b) && rowCheck as bs cs
  | _, _, _ => false

theorem rowCheck_entry {xs ys zs : List ℕ} (h : rowCheck xs ys zs = true) (i : ℕ)
    (hi : i < ys.length) : ys[i]?.getD 0 = xs[i]?.getD 0 + zs[i]?.getD 0 := by
  induction xs generalizing ys zs i with
  | nil => cases ys <;> simp_all [rowCheck]
  | cons a xs ih =>
    cases ys with
    | nil => simp at hi
    | cons b ys =>
      cases zs with
      | nil => simp [rowCheck] at h
      | cons c zs =>
        simp only [rowCheck, Bool.and_eq_true, beq_iff_eq] at h
        cases i with
        | zero => simpa using h.1.symm
        | succ i => simpa using ih h.2 i (by simpa using hi)

theorem rowCheck_proves {N k : ℕ} {old new : List ℕ} (ho : old = table N k)
    (hl : new.length = N+1)
    (hc : rowCheck old new (List.replicate (k+1) 0 ++ new) = true) : table N (k+1) = new := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i ≤ N
  · rw [table_correct _ _ _ hi]
    have hcorrect : ∀ i ≤ N, new[i]?.getD 0 = Fintype.card (BoundedPart (k+1) i) := by
      intro j
      induction j using Nat.strong_induction_on with
      | h j ih =>
        intro hj
        have he := rowCheck_entry hc j (by omega)
        rw [ho, table_correct _ _ _ hj, Option.getD_some] at he
        by_cases hkj : k+1 ≤ j
        · rw [List.getElem?_append_right (by simpa using hkj), List.length_replicate,
            ih (j-(k+1)) (by omega) (by omega)] at he
          rwa [Fintype.card_congr (boundedSplit k j hkj), Fintype.card_sum]
        · rw [List.getElem?_append_left (by simpa using Nat.lt_of_not_ge hkj)] at he
          simp [Nat.lt_of_not_ge hkj] at he
          rwa [count_big _ _ (by omega), ← count_big k j (by omega)]
    rw [List.getElem?_eq_getElem (by omega), ← hcorrect i hi, List.getElem?_eq_getElem (by omega)]
    rfl
  · simp [List.getElem?_eq_none (by rw [table_length]; omega : (table N (k+1)).length ≤ i),
      List.getElem?_eq_none (by omega : new.length ≤ i)]

end A214948Renewal

/-! ## The finite partition-count certificate -/

namespace A214948Renewal
def row0 : List ℕ := 1 :: List.replicate 140 0
theorem row0_ok : table 140 0 = row0 := rfl
def row1 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 4096 in
theorem row1_ok : table 140 1 = row1 := by
  apply rowCheck_proves row0_ok.symm (by decide +kernel)
  decide +kernel
def row2 : List ℕ := [1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71]
set_option maxRecDepth 4096 in
theorem row2_ok : table 140 2 = row2 := by
  apply rowCheck_proves row1_ok.symm (by decide +kernel)
  decide +kernel
def row3 : List ℕ := [1, 1, 2, 3, 4, 5, 7, 8, 10, 12, 14, 16, 19, 21, 24, 27, 30, 33, 37, 40, 44, 48, 52, 56, 61, 65, 70, 75, 80, 85, 91, 96, 102, 108, 114, 120, 127, 133, 140, 147, 154, 161, 169, 176, 184, 192, 200, 208, 217, 225, 234, 243, 252, 261, 271, 280, 290, 300, 310, 320, 331, 341, 352, 363, 374, 385, 397, 408, 420, 432, 444, 456, 469, 481, 494, 507, 520, 533, 547, 560, 574, 588, 602, 616, 631, 645, 660, 675, 690, 705, 721, 736, 752, 768, 784, 800, 817, 833, 850, 867, 884, 901, 919, 936, 954, 972, 990, 1008, 1027, 1045, 1064, 1083, 1102, 1121, 1141, 1160, 1180, 1200, 1220, 1240, 1261, 1281, 1302, 1323, 1344, 1365, 1387, 1408, 1430, 1452, 1474, 1496, 1519, 1541, 1564, 1587, 1610, 1633, 1657, 1680, 1704]
set_option maxRecDepth 4096 in
theorem row3_ok : table 140 3 = row3 := by
  apply rowCheck_proves row2_ok.symm (by decide +kernel)
  decide +kernel
def row4 : List ℕ := [1, 1, 2, 3, 5, 6, 9, 11, 15, 18, 23, 27, 34, 39, 47, 54, 64, 72, 84, 94, 108, 120, 136, 150, 169, 185, 206, 225, 249, 270, 297, 321, 351, 378, 411, 441, 478, 511, 551, 588, 632, 672, 720, 764, 816, 864, 920, 972, 1033, 1089, 1154, 1215, 1285, 1350, 1425, 1495, 1575, 1650, 1735, 1815, 1906, 1991, 2087, 2178, 2280, 2376, 2484, 2586, 2700, 2808, 2928, 3042, 3169, 3289, 3422, 3549, 3689, 3822, 3969, 4109, 4263, 4410, 4571, 4725, 4894, 5055, 5231, 5400, 5584, 5760, 5952, 6136, 6336, 6528, 6736, 6936, 7153, 7361, 7586, 7803, 8037, 8262, 8505, 8739, 8991, 9234, 9495, 9747, 10018, 10279, 10559, 10830, 11120, 11400, 11700, 11990, 12300, 12600, 12920, 13230, 13561, 13881, 14222, 14553, 14905, 15246, 15609, 15961, 16335, 16698, 17083, 17457, 17854, 18239, 18647, 19044, 19464, 19872, 20304, 20724, 21168]
set_option maxRecDepth 4096 in
theorem row4_ok : table 140 4 = row4 := by
  apply rowCheck_proves row3_ok.symm (by decide +kernel)
  decide +kernel
def row5 : List ℕ := [1, 1, 2, 3, 5, 7, 10, 13, 18, 23, 30, 37, 47, 57, 70, 84, 101, 119, 141, 164, 192, 221, 255, 291, 333, 377, 427, 480, 540, 603, 674, 748, 831, 918, 1014, 1115, 1226, 1342, 1469, 1602, 1747, 1898, 2062, 2233, 2418, 2611, 2818, 3034, 3266, 3507, 3765, 4033, 4319, 4616, 4932, 5260, 5608, 5969, 6351, 6747, 7166, 7599, 8056, 8529, 9027, 9542, 10083, 10642, 11229, 11835, 12470, 13125, 13811, 14518, 15257, 16019, 16814, 17633, 18487, 19366, 20282, 21224, 22204, 23212, 24260, 25337, 26455, 27604, 28796, 30020, 31289, 32591, 33940, 35324, 36756, 38225, 39744, 41301, 42910, 44559, 46262, 48006, 49806, 51649, 53550, 55496, 57501, 59553, 61667, 63829, 66055, 68331, 70673, 73067, 75529, 78045, 80631, 83273, 85987, 88759, 91606, 94512, 97495, 100540, 103664, 106852, 110121, 113456, 116875, 120362, 123935, 127578, 131310, 135114, 139009, 142979, 147042, 151182, 155418, 159733, 164147]
set_option maxRecDepth 4096 in
theorem row5_ok : table 140 5 = row5 := by
  apply rowCheck_proves row4_ok.symm (by decide +kernel)
  decide +kernel
def row6 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 14, 20, 26, 35, 44, 58, 71, 90, 110, 136, 163, 199, 235, 282, 331, 391, 454, 532, 612, 709, 811, 931, 1057, 1206, 1360, 1540, 1729, 1945, 2172, 2432, 2702, 3009, 3331, 3692, 4070, 4494, 4935, 5427, 5942, 6510, 7104, 7760, 8442, 9192, 9975, 10829, 11720, 12692, 13702, 14800, 15944, 17180, 18467, 19858, 21301, 22856, 24473, 26207, 28009, 29941, 31943, 34085, 36308, 38677, 41134, 43752, 46461, 49342, 52327, 55491, 58767, 62239, 65827, 69624, 73551, 77695, 81979, 86499, 91164, 96079, 101155, 106491, 111999, 117788, 123755, 130019, 136479, 143247, 150224, 157532, 165056, 172929, 181038, 189509, 198230, 207338, 216705, 226479, 236534, 247010, 257783, 269005, 280534, 292534, 304865, 317683, 330850, 344534, 358579, 373165, 388138, 403670, 419609, 436140, 453091, 470660, 488678, 507334, 526461, 546261, 566547, 587535, 609040, 631269, 654039, 677571, 701661, 726544, 752019, 778311, 805221, 832989, 861394, 890691]
set_option maxRecDepth 4096 in
theorem row6_ok : table 140 6 = row6 := by
  apply rowCheck_proves row5_ok.symm (by decide +kernel)
  decide +kernel
def row7 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 21, 28, 38, 49, 65, 82, 105, 131, 164, 201, 248, 300, 364, 436, 522, 618, 733, 860, 1009, 1175, 1367, 1579, 1824, 2093, 2400, 2738, 3120, 3539, 4011, 4526, 5102, 5731, 6430, 7190, 8033, 8946, 9953, 11044, 12241, 13534, 14950, 16475, 18138, 19928, 21873, 23961, 26226, 28652, 31275, 34082, 37108, 40340, 43819, 47527, 51508, 55748, 60289, 65117, 70281, 75762, 81612, 87816, 94425, 101423, 108869, 116742, 125104, 133939, 143307, 153192, 163662, 174696, 186366, 198655, 211634, 225286, 239691, 254826, 270775, 287521, 305146, 323633, 343074, 363446, 384845, 407254, 430768, 455370, 481165, 508130, 536375, 565883, 596763, 628998, 662708, 697870, 734609, 772909, 812893, 854546, 898003, 943242, 990404, 1039474, 1090592, 1143743, 1199080, 1256582, 1316407, 1378542, 1443144, 1510201, 1579883, 1652171, 1727242, 1805085, 1885876, 1969605, 2056462, 2146430, 2239706, 2336282, 2436354, 2539915, 2647176, 2758123, 2872974, 2991725, 3114593, 3241575, 3372904, 3508570, 3648814]
set_option maxRecDepth 4096 in
theorem row7_ok : table 140 7 = row7 := by
  apply rowCheck_proves row6_ok.symm (by decide +kernel)
  decide +kernel
def row8 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 29, 40, 52, 70, 89, 116, 146, 186, 230, 288, 352, 434, 525, 638, 764, 919, 1090, 1297, 1527, 1801, 2104, 2462, 2857, 3319, 3828, 4417, 5066, 5812, 6630, 7564, 8588, 9749, 11018, 12450, 14012, 15765, 17674, 19805, 22122, 24699, 27493, 30588, 33940, 37638, 41635, 46031, 50774, 55974, 61575, 67696, 74280, 81457, 89162, 97539, 106522, 116263, 126692, 137977, 150042, 163069, 176978, 191964, 207945, 225132, 243434, 263081, 283981, 306376, 330170, 355626, 382641, 411498, 442089, 474715, 509267, 546067, 584996, 626401, 670162, 716644, 765722, 817789, 872713, 930912, 992250, 1057169, 1125532, 1197809, 1273852, 1354164, 1438596, 1527675, 1621248, 1719877, 1823402, 1932418, 2046761, 2167057, 2293142, 2425678, 2564490, 2710281, 2862876, 3023010, 3190504, 3366137, 3549724, 3742085, 3943032, 4153425, 4373077, 4602893, 4842675, 5093379, 5354809, 5627961, 5912637, 6209887, 6519507, 6842599, 7178957, 7529733, 7894724, 8275137, 8670760, 9082861, 9511232, 9957192, 10420532, 10902637, 11403294, 11923951]
set_option maxRecDepth 4096 in
theorem row8_ok : table 140 8 = row8 := by
  apply rowCheck_proves row7_ok.symm (by decide +kernel)
  decide +kernel
def row9 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 41, 54, 73, 94, 123, 157, 201, 252, 318, 393, 488, 598, 732, 887, 1076, 1291, 1549, 1845, 2194, 2592, 3060, 3589, 4206, 4904, 5708, 6615, 7657, 8824, 10156, 11648, 13338, 15224, 17354, 19720, 22380, 25331, 28629, 32278, 36347, 40831, 45812, 51294, 57358, 64015, 71362, 79403, 88252, 97922, 108527, 120092, 132751, 146520, 161554, 177884, 195666, 214944, 235899, 258569, 283161, 309729, 338484, 369499, 403016, 439100, 478025, 519880, 564945, 613331, 665355, 721125, 780997, 845105, 913815, 987292, 1065947, 1149941, 1239732, 1335517, 1437769, 1546719, 1662894, 1786528, 1918204, 2058197, 2207110, 2365264, 2533326, 2711621, 2900883, 3101490, 3314203, 3539452, 3778074, 4030512, 4297682, 4580087, 4878678, 5194025, 5527168, 5878693, 6249733, 6640950, 7053522, 7488186, 7946224, 8428402, 8936110, 9470200, 10032118, 10622810, 11243843, 11896197, 12581565, 13301033, 14056363, 14848747, 15680087, 16551625, 17465409, 18422800, 19425930, 20476289, 21576170, 22727123, 23931608, 25191319, 26508817, 27885941, 29325437, 30829224, 32400240]
set_option maxRecDepth 4096 in
theorem row9_ok : table 140 9 = row9 := by
  apply rowCheck_proves row8_ok.symm (by decide +kernel)
  decide +kernel
def row10 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 55, 75, 97, 128, 164, 212, 267, 340, 423, 530, 653, 807, 984, 1204, 1455, 1761, 2112, 2534, 3015, 3590, 4242, 5013, 5888, 6912, 8070, 9418, 10936, 12690, 14663, 16928, 19466, 22367, 25608, 29292, 33401, 38047, 43214, 49037, 55494, 62740, 70760, 79725, 89623, 100654, 112804, 126299, 141136, 157564, 175586, 195491, 217280, 241279, 267507, 296320, 327748, 362198, 399705, 440725, 485315, 533975, 586779, 644295, 706607, 774345, 847628, 927143, 1013036, 1106080, 1206440, 1314972, 1431884, 1558110, 1693899, 1840292, 1997569, 2166875, 2348553, 2543849, 2753159, 2977866, 3218412, 3476314, 3752096, 4047402, 4362833, 4700201, 5060174, 5444732, 5854649, 6292069, 6757864, 7254388, 7782608, 8345084, 8942920, 9578879, 10254199, 10971900, 11733342, 12541802, 13398814, 14307910, 15270794, 16291308, 17371322, 18514989, 19724399, 21004018, 22356152, 23785645, 25295011, 26889475, 28571827, 30347671, 32220069, 34195076, 36276024, 38469427, 40778952, 43211575, 45771300, 48465645, 51298950, 54279279, 57411388, 60703893, 64161965, 67794864, 71608176, 75611815]
set_option maxRecDepth 4096 in
theorem row10_ok : table 140 10 = row10 := by
  apply rowCheck_proves row9_ok.symm (by decide +kernel)
  decide +kernel
def row11 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 76, 99, 131, 169, 219, 278, 355, 445, 560, 695, 863, 1060, 1303, 1586, 1930, 2331, 2812, 3370, 4035, 4802, 5708, 6751, 7972, 9373, 11004, 12866, 15021, 17475, 20298, 23501, 27169, 31316, 36043, 41373, 47420, 54218, 61903, 70515, 80215, 91058, 103226, 116792, 131970, 148847, 167672, 188556, 211782, 237489, 266006, 297495, 332337, 370733, 413112, 459718, 511045, 567377, 629281, 697097, 771464, 852785, 941790, 1038944, 1145078, 1260740, 1386861, 1524081, 1673457, 1835721, 2012069, 2203348, 2410895, 2635689, 2879236, 3142647, 3427615, 3735414, 4067930, 4426616, 4813587, 5230481, 5679662, 6162991, 6683091, 7242069, 7842848, 8487789, 9180146, 9922579, 10718685, 11571451, 12484869, 13462270, 14508075, 15626011, 16820948, 18097047, 19459689, 20913488, 22464381, 24117499, 25879361, 27755663, 29753578, 31879397, 34141000, 36545347, 39101065, 41815841, 44699133, 47759392, 51006974, 54451188, 58103334, 61973647, 66074473, 70417024, 75014774, 79880017, 85027416, 90470433, 96225037, 102305924, 108730467, 115514722, 122677540, 130236438, 138211888, 146622950, 155491832]
set_option maxRecDepth 4096 in
theorem row11_ok : table 140 11 = row11 := by
  apply rowCheck_proves row10_ok.symm (by decide +kernel)
  decide +kernel
def row12 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 100, 133, 172, 224, 285, 366, 460, 582, 725, 905, 1116, 1380, 1686, 2063, 2503, 3036, 3655, 4401, 5262, 6290, 7476, 8877, 10489, 12384, 14552, 17084, 19978, 23334, 27156, 31570, 36578, 42333, 48849, 56297, 64707, 74287, 85067, 97299, 111036, 126560, 143948, 163540, 185425, 210005, 237405, 268079, 302196, 340293, 382562, 429636, 481769, 539672, 603666, 674585, 752802, 839286, 934502, 1039543, 1154981, 1282083, 1421506, 1574714, 1742509, 1926533, 2127747, 2348042, 2588523, 2851355, 3137850, 3450438, 3790670, 4161319, 4564153, 5002329, 5477923, 5994463, 6554363, 7161629, 7819004, 8531017, 9300841, 10133529, 11032739, 12004167, 13051942, 14182475, 15400502, 16713148, 18125814, 19646498, 21281274, 23039092, 24926852, 26954477, 29129786, 31463856, 33965430, 36646856, 39518001, 42592509, 45881477, 49400076, 53160671, 57180092, 61472199, 66055542, 70945627, 76162989, 81724822, 87653830, 93969189, 100695843, 107855124, 115474549, 123577695, 132194866, 141352216, 151082958, 161416060, 172388026, 184030746, 196384297, 209483911, 223373383, 238091562, 253686437, 270200645, 287686698]
set_option maxRecDepth 4096 in
theorem row12_ok : table 140 12 = row12 := by
  apply rowCheck_proves row11_ok.symm (by decide +kernel)
  decide +kernel
def row13 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 134, 174, 227, 290, 373, 471, 597, 747, 935, 1158, 1436, 1763, 2164, 2637, 3210, 3882, 4691, 5635, 6761, 8073, 9624, 11424, 13542, 15988, 18847, 22142, 25971, 30366, 35452, 41269, 47968, 55610, 64370, 74331, 85711, 98609, 113287, 129883, 148702, 169919, 193906, 220877, 251274, 285373, 323689, 366566, 414624, 468273, 528245, 595056, 669555, 752368, 844504, 946708, 1060163, 1185776, 1324916, 1478670, 1648649, 1836130, 2042987, 2270754, 2521589, 2797302, 3100410, 3433027, 3798063, 4198013, 4636214, 5115586, 5639989, 6212802, 6838459, 7520910, 8265217, 9075952, 9958931, 10919414, 11964044, 13098904, 14331542, 15668953, 17119753, 18691931, 20395277, 22238961, 24234058, 26391031, 28722450, 31240205, 33958506, 36890896, 40053381, 43461328, 47132809, 51085183, 55338787, 59913278, 64831470, 70115535, 75791107, 81883121, 88420297, 95430705, 102946438, 110999008, 119624317, 128857631, 138739013, 149307976, 160609121, 172686594, 185590084, 199368802, 214077987, 229772513, 246513663, 264362498, 283387034, 303655063, 325241928, 348222924, 372681359, 398700683, 426373031, 455790729, 487055500]
set_option maxRecDepth 4096 in
theorem row13_ok : table 140 13 = row13 := by
  apply rowCheck_proves row12_ok.symm (by decide +kernel)
  decide +kernel
def row14 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 175, 229, 293, 378, 478, 608, 762, 957, 1188, 1478, 1819, 2241, 2738, 3345, 4057, 4920, 5928, 7139, 8551, 10232, 12186, 14499, 17176, 20325, 23961, 28212, 33104, 38797, 45326, 52888, 61538, 71509, 82882, 95943, 110795, 127786, 147059, 169027, 193880, 222118, 253981, 290071, 330699, 376577, 428104, 486133, 551155, 624188, 705851, 797341, 899427, 1013531, 1140588, 1282281, 1439757, 1614987, 1809369, 2025226, 2264234, 2529120, 2821909, 3145777, 3503153, 3897751, 4332454, 4811594, 5338601, 5918495, 6555343, 7254976, 8022171, 8863685, 9785144, 10794337, 11897861, 13104708, 14422567, 15861795, 17431358, 19143136, 21007554, 23038248, 25247274, 27650253, 30261132, 33097743, 36176175, 39516787, 43138066, 47063214, 51313463, 55915176, 60892686, 66275945, 72092737, 78377035, 85160552, 92481723, 100376667, 108888850, 118059296, 127937084, 138568771, 150009652, 162312471, 175539493, 189750317, 205014958, 221400713, 238986156, 257847146, 278071807, 299745469, 322966837, 347831809, 374450747, 402931269, 433396686, 465967534, 500781421, 537973241, 577696317, 620101396, 665359187, 713637875, 765127307]
set_option maxRecDepth 4096 in
theorem row14_ok : table 140 14 = row14 := by
  apply rowCheck_proves row13_ok.symm (by decide +kernel)
  decide +kernel
def row15 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 230, 295, 381, 483, 615, 773, 972, 1210, 1508, 1861, 2297, 2815, 3446, 4192, 5096, 6158, 7434, 8932, 10715, 12801, 15272, 18148, 21535, 25469, 30073, 35401, 41612, 48772, 57080, 66634, 77667, 90316, 104875, 121510, 140587, 162331, 187175, 215415, 247587, 284054, 325472, 372311, 425349, 485184, 552767, 628822, 714504, 810726, 918851, 1040014, 1175862, 1327763, 1497696, 1687344, 1899041, 2134841, 2397537, 2689583, 3014304, 3374676, 3774599, 4217657, 4708477, 5251305, 5851608, 6514463, 7246258, 8053039, 8942320, 9921212, 10998526, 12182681, 13483920, 14912165, 16479384, 18197166, 20079452, 22139835, 24394441, 26859162, 29552711, 32493532, 35703292, 39203452, 43018955, 47174701, 51699468, 56621986, 61975379, 67792847, 74112342, 80972138, 88415780, 96487178, 105236197, 114713263, 124975255, 136079959, 148092302, 161078251, 175111785, 190268239, 206631638, 224287850, 243332340, 263862659, 285987096, 309816493, 335473334, 363083343, 392785070, 424720724, 459046796, 495924111, 535528998, 578043054, 623664925, 672599172, 725069271, 781305581, 841558976, 906088492, 975175680, 1049111209, 1128210650]
set_option maxRecDepth 4096 in
theorem row15_ok : table 140 15 = row15 := by
  apply rowCheck_proves row14_ok.symm (by decide +kernel)
  decide +kernel
def row16 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 296, 383, 486, 620, 780, 983, 1225, 1530, 1891, 2339, 2871, 3523, 4293, 5231, 6334, 7665, 9228, 11098, 13287, 15892, 18928, 22518, 26694, 31603, 37292, 43951, 51643, 60603, 70927, 82898, 96650, 112540, 130738, 151685, 175618, 203067, 234343, 270105, 310748, 357075, 409603, 469300, 536827, 613370, 699749, 797402, 907376, 1031391, 1170752, 1327547, 1503381, 1700763, 1921687, 2169146, 2445589, 2754612, 3099186, 3483604, 3911503, 4387969, 4917406, 5505879, 6158681, 6882999, 7685215, 8573805, 9556420, 10643083, 11842899, 13167672, 14628270, 16238532, 18011351, 19962988, 22108669, 24467421, 27057241, 29900320, 33017843, 36435710, 40178747, 44277097, 48759872, 53662038, 59017600, 64867140, 71250256, 78213911, 85804198, 94075330, 103080807, 112883201, 123544419, 135136517, 147731106, 161410965, 176258706, 192369399, 209838123, 228773823, 249285839, 271498778, 295538106, 321546251, 349666857, 380062426, 412897300, 448356535, 486627762, 527921587, 572451830, 620457761, 672182817, 727898397, 787881177, 852438748, 921885011, 996568049, 1076843687, 1163105227, 1255755349, 1355238106, 1462008509, 1576567185]
set_option maxRecDepth 4096 in
theorem row16_ok : table 140 16 = row16 := by
  apply rowCheck_proves row15_ok.symm (by decide +kernel)
  decide +kernel
def row17 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 384, 488, 623, 785, 990, 1236, 1545, 1913, 2369, 2913, 3579, 4370, 5332, 6469, 7841, 9459, 11395, 13671, 16380, 19551, 23303, 27684, 32839, 38837, 45864, 54012, 63516, 74506, 87268, 101982, 119009, 138579, 161144, 187013, 216738, 250723, 289656, 334051, 384759, 442442, 508137, 582691, 667382, 763265, 871908, 994644, 1133373, 1289761, 1466126, 1664525, 1887776, 2138425, 2419869, 2735245, 3088663, 3483945, 3926046, 4419640, 4970660, 5584788, 6269144, 7030589, 7877643, 8818588, 9863566, 11022546, 12307608, 13730675, 15306097, 17048139, 18973777, 21100014, 23446933, 26034715, 28887061, 32027901, 35485108, 39286987, 43466299, 48056390, 53095685, 58623438, 64684584, 71325208, 78597815, 86556353, 95262050, 104777975, 115175344, 126527740, 138917916, 152431480, 167164418, 183216214, 200697952, 219725005, 240425789, 262933808, 287397261, 313970423, 342823986, 374135921, 408102604, 444928907, 484840401, 528072644, 574884275, 625545678, 680353067, 739616248, 803673975, 872880769, 947623402, 1028306966, 1115372556, 1209282272, 1310538472, 1419667673, 1537241148, 1663857953, 1800167013, 1946848910, 2104639829]
set_option maxRecDepth 4096 in
theorem row17_ok : table 140 17 = row17 := by
  apply rowCheck_proves row16_ok.symm (by decide +kernel)
  decide +kernel
def row18 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 489, 625, 788, 995, 1243, 1556, 1928, 2391, 2943, 3621, 4426, 5409, 6570, 7976, 9635, 11626, 13968, 16765, 20040, 23928, 28472, 33834, 40080, 47420, 55940, 65907, 77449, 90889, 106408, 124418, 145149, 169120, 196648, 228364, 264691, 306421, 354091, 408687, 470914, 541971, 622771, 714802, 819205, 937815, 1072093, 1224262, 1396169, 1590544, 1809674, 2056896, 2335073, 2648233, 2999936, 3395084, 3838036, 4334733, 4890554, 5512631, 6207559, 6983946, 7849794, 8815458, 9890681, 11087828, 12418715, 13898152, 15540349, 17362993, 19383212, 21622010, 24099950, 26842017, 29872751, 33221794, 36918455, 40997739, 45494546, 50450245, 55906184, 61911143, 68514119, 75772412, 83743923, 92495967, 102096702, 112625043, 124161187, 136797354, 150627690, 165759933, 182304231, 200386212, 220134669, 241695691, 265219551, 290876034, 318839992, 349308404, 382484542, 418596398, 457879844, 500598571, 547025609, 597465444, 652233831, 711681629, 776173368, 846113000, 921920479, 1004060187, 1093015438, 1189319093, 1293526517, 1406248590, 1528122264, 1659846876, 1802152215, 1955837546, 2121737797, 2300765584, 2493874519, 2702105273]
set_option maxRecDepth 4096 in
theorem row18_ok : table 140 18 = row18 := by
  apply rowCheck_proves row17_ok.symm (by decide +kernel)
  decide +kernel
def row19 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 626, 790, 998, 1248, 1563, 1939, 2406, 2965, 3651, 4468, 5465, 6647, 8077, 9770, 11802, 14199, 17062, 20425, 24418, 29098, 34624, 41078, 48668, 57503, 67846, 79855, 93854, 110059, 128886, 150614, 175767, 204725, 238134, 276493, 320620, 371153, 429112, 495332, 571069, 657395, 755880, 867873, 995318, 1139939, 1304117, 1490023, 1700603, 1938560, 2207510, 2510840, 2852958, 3238070, 3671577, 4158656, 4705886, 5319666, 6007963, 6778628, 7641341, 8605674, 9683331, 10885999, 12227767, 13722832, 15388175, 17240952, 19301553, 21590722, 24132850, 26952908, 30080087, 33544328, 37380450, 41624341, 46317405, 51502509, 57228873, 63547525, 70516817, 78197450, 86658411, 95971690, 106218799, 117484877, 129865995, 143462740, 158388076, 174760540, 192712841, 212384318, 233930540, 257515119, 283320032, 311536956, 342378543, 376068865, 412855929, 453001359, 496793848, 544538255, 596570261, 653244408, 714950321, 782099826, 855144369, 934561444, 1020873540, 1114633320, 1216444505, 1326945978, 1446834212, 1576846549, 1717785546, 1870500807, 2035915741, 2215008144, 2408838905, 2618531645, 2845303839, 3090444780, 3355349681]
set_option maxRecDepth 4096 in
theorem row19_ok : table 140 19 = row19 := by
  apply rowCheck_proves row18_ok.symm (by decide +kernel)
  decide +kernel
def row20 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 791, 1000, 1251, 1568, 1946, 2417, 2980, 3673, 4498, 5507, 6703, 8154, 9871, 11937, 14375, 17293, 20722, 24803, 29588, 35251, 41869, 49668, 58754, 69414, 81801, 96271, 113039, 132559, 155112, 181274, 211428, 246288, 286364, 332557, 385528, 446405, 516054, 595872, 686983, 791131, 909742, 1044986, 1198693, 1373531, 1571824, 1796874, 2051599, 2340069, 2665952, 3034232, 3449498, 3917865, 4445020, 5038443, 5705194, 6454368, 7294682, 8237213, 9292657, 10474462, 11795741, 13272753, 14921525, 16761706, 18812776, 21098427, 23642321, 26472919, 29618860, 33114319, 36993826, 41298315, 46069361, 51355848, 57207703, 63683241, 70842207, 78754030, 87490107, 97132873, 107767431, 119491552, 132406402, 146627701, 162275516, 179486503, 198402861, 219185760, 242003178, 267044859, 294508945, 324618347, 357606317, 393734391, 433276568, 476539170, 523843566, 575547878, 632028362, 693703134, 761011839, 834441873, 914506228, 1001772070, 1096836960, 1200360043, 1313036181, 1435630265, 1568949156, 1713879071, 1871355494, 2042403893, 2228107124, 2429650132, 2648284712, 2885378075, 3142375211, 3420851717, 3722473142, 4049052815]
set_option maxRecDepth 4096 in
theorem row20_ok : table 140 20 = row20 := by
  apply rowCheck_proves row19_ok.symm (by decide +kernel)
  decide +kernel
def row21 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1001, 1253, 1571, 1951, 2424, 2991, 3688, 4520, 5537, 6745, 8210, 9948, 12038, 14510, 17469, 20953, 25100, 29973, 35741, 42496, 50460, 59755, 70667, 83372, 98222, 115463, 135550, 158800, 185794, 216965, 253033, 294574, 342505, 397566, 460915, 533523, 616825, 712083, 821104, 945483, 1087482, 1249153, 1433286, 1642491, 1880246, 2149821, 2455532, 2801502, 3193032, 3635292, 4134830, 4698053, 5333017, 6047699, 6851934, 7755597, 8770736, 9909482, 11186545, 12616845, 14218236, 16009007, 18010859, 20246062, 22740918, 25522567, 28622740, 32074392, 35915821, 40186858, 44933607, 50204191, 56053901, 62540720, 69730940, 77694141, 86509627, 96260843, 107042355, 118953976, 132108397, 146624638, 162636708, 180286375, 199732565, 221143779, 244708327, 270625918, 299119251, 330424766, 364805205, 402539924, 443938582, 489330469, 539079890, 593574506, 653242019, 718537989, 789963977, 868054194, 953395849, 1046614625, 1148396708, 1259473668, 1380646418, 1512768746, 1656774044, 1813657483, 1984504989, 2170474745, 2372828659, 2592912329, 2832190056, 3092223294, 3374708544, 3681455101, 4014426223, 4375715161, 4767590804]
set_option maxRecDepth 4096 in
theorem row21_ok : table 140 21 = row21 := by
  apply rowCheck_proves row20_ok.symm (by decide +kernel)
  decide +kernel
def row22 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1254, 1573, 1954, 2429, 2998, 3699, 4535, 5559, 6775, 8252, 10004, 12115, 14611, 17604, 21129, 25331, 30270, 36126, 42986, 51087, 60547, 71669, 84626, 99795, 117417, 137979, 161798, 189493, 221500, 258592, 301349, 350757, 407570, 473030, 548134, 634429, 733212, 846435, 975753, 1123608, 1292139, 1484373, 1703038, 1951915, 2234447, 2555327, 2918919, 3331011, 3797090, 4324323, 4919553, 5591609, 6349048, 7202691, 8163167, 9243766, 10457616, 11820974, 13350057, 15064671, 16984760, 19134467, 21538201, 24225291, 27225605, 30574655, 34308839, 38471148, 43105777, 48264618, 54001281, 60378224, 67460273, 75322549, 84043189, 93712318, 104424010, 116286121, 129411592, 143929371, 159974695, 177701379, 197271135, 218867032, 242681980, 268933618, 297851523, 329693906, 364733605, 403276353, 445645701, 492203200, 543331750, 599458114, 661034779, 728564568, 802581178, 883676295, 972478204, 1069681970, 1176026217, 1292326079, 1419448363, 1558347797, 1710039881, 1875641076, 2056339463, 2253438607, 2468326268, 2702522565, 2957645934, 3235466409, 3537868995, 3866911744, 4224786851, 4613884337, 5036749940, 5496155372]
set_option maxRecDepth 4096 in
theorem row22_ok : table 140 22 = row22 := by
  apply rowCheck_proves row21_ok.symm (by decide +kernel)
  decide +kernel
def row23 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1574, 1956, 2432, 3003, 3706, 4546, 5574, 6797, 8282, 10046, 12171, 14688, 17705, 21264, 25507, 30501, 36423, 43371, 51577, 61174, 72461, 85628, 101050, 118991, 139935, 164230, 192496, 225206, 263138, 306923, 357554, 415852, 483076, 560305, 649117, 750917, 867699, 1001260, 1154109, 1328562, 1527744, 1754615, 2013089, 2306908, 2640955, 3019969, 3450002, 3937025, 4488553, 5112049, 5816815, 6612186, 7509614, 8520721, 9659618, 10940692, 12381279, 13999174, 15815588, 17852459, 20135727, 22692310, 25553853, 28753349, 32329270, 36321928, 40778056, 45746732, 51284587, 57451283, 64315249, 71948826, 80434598, 89860004, 100324504, 111933624, 124806842, 139071210, 154870063, 172355974, 191700553, 213086723, 236719491, 262817707, 291625928, 323405376, 358447255, 397062875, 439598281, 486423757, 537949932, 594616337, 656909397, 725350028, 800513394, 883015776, 973536299, 1072802708, 1181615594, 1300833059, 1431397289, 1574318426, 1730703771, 1901740434, 2088727799, 2293058954, 2516256314, 2759952196, 3025927941, 3316093189, 3632529284, 3977467276, 4353335501, 4762736783, 5208500674, 5693659337, 6221505400]
set_option maxRecDepth 4096 in
theorem row23_ok : table 140 23 = row23 := by
  apply rowCheck_proves row22_ok.symm (by decide +kernel)
  decide +kernel
def row24 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1957, 2434, 3006, 3711, 4553, 5585, 6812, 8304, 10076, 12213, 14744, 17782, 21365, 25642, 30677, 36654, 43668, 51962, 61664, 73088, 86420, 102052, 120246, 141510, 166187, 194930, 228212, 266849, 311476, 363139, 422664, 491380, 570381, 661330, 765661, 885481, 1022625, 1179751, 1359239, 1564398, 1798283, 2065051, 2368572, 2714043, 3106389, 3552054, 4057271, 4630063, 5278236, 6011745, 6840398, 7776463, 8832197, 10022757, 11363356, 12872659, 14569555, 16476918, 18618120, 21021208, 23714935, 26733604, 30112588, 33893668, 38120211, 42843107, 48115304, 53998630, 60557672, 67867303, 76006097, 85064661, 95138240, 106336249, 118774022, 132583305, 147903407, 164892820, 183719330, 204573212, 227656278, 253196409, 281435827, 312647136, 347120311, 385180859, 427175463, 473491949, 524543968, 580793039, 642731641, 710908027, 785907700, 868380697, 959021873, 1058600960, 1167940948, 1287951843, 1419607081, 1563980594, 1722221833, 1895596591, 2085459764, 2293301011, 2520715232, 2769452723, 3041388023, 3338575077, 3663213500, 4017710143, 4404642739, 4826827450, 5287280751, 5789293713, 6336390978, 6932413427]
set_option maxRecDepth 4096 in
theorem row24_ok : table 140 24 = row24 := by
  apply rowCheck_proves row23_ok.symm (by decide +kernel)
  decide +kernel
def row25 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2435, 3008, 3714, 4558, 5592, 6823, 8319, 10098, 12243, 14786, 17838, 21442, 25743, 30812, 36830, 43899, 52259, 62049, 73578, 87047, 102844, 121248, 142765, 167762, 196888, 230647, 269857, 315190, 367697, 428256, 498203, 578700, 671428, 777904, 900267, 1040463, 1201193, 1384982, 1595210, 1835113, 2108950, 2420831, 2776092, 3179967, 3639101, 4160115, 4751311, 5421001, 6179507, 7037286, 8007110, 9102054, 10337947, 11731053, 13300915, 15067758, 17055618, 19289548, 21799112, 24615202, 27774067, 31313781, 35278650, 39715421, 44678220, 50224254, 56419461, 63333764, 71047270, 79645198, 89224776, 99889551, 111757250, 124953529, 139620591, 155910517, 173994874, 194057277, 216304265, 240957193, 268264167, 298491445, 331936684, 368919423, 409796061, 454949530, 504805730, 559822618, 620508460, 687409861, 761132281, 842327161, 931714461, 1030069143, 1138246158, 1257165724, 1387841394, 1531364331, 1688934123, 1861842424, 2051507108, 2259454638, 2487358288, 2737019497, 3010409916, 3309652190, 3637066522, 3995150184, 4386629566, 4814438800, 5281776980, 5792086481, 6349116331, 6956899438, 7619823288]
set_option maxRecDepth 4096 in
theorem row25_ok : table 140 25 = row25 := by
  apply rowCheck_proves row24_ok.symm (by decide +kernel)
  decide +kernel
def row26 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3009, 3716, 4561, 5597, 6830, 8330, 10113, 12265, 14816, 17880, 21498, 25820, 30913, 36965, 44075, 52490, 62346, 73963, 87537, 103471, 122040, 143767, 169017, 198463, 232605, 272293, 318199, 371413, 432817, 503800, 585530, 679758, 788017, 912532, 1055279, 1219073, 1406480, 1621030, 1866026, 2145915, 2464906, 2828582, 3242313, 3713064, 4247652, 4854782, 5543041, 6323274, 7206303, 8205573, 9334659, 10610240, 12049252, 13672328, 15500575, 17559418, 19875078, 22478870, 25403219, 28686599, 32369060, 36497723, 41121901, 46299250, 52090280, 58565376, 65798670, 73875852, 82887511, 92937840, 104137203, 116612032, 130496570, 145943865, 163116820, 182200447, 203391936, 226914505, 253006445, 281936495, 313992020, 349496102, 388794501, 432274931, 480352749, 533492329, 592191678, 657006183, 728531762, 807431531, 894417441, 990279837, 1095867813, 1212122010, 1340053235, 1480779234, 1635501534, 1805546155, 1992338994, 2197450973, 2422571458, 2669558735, 2940411433, 3237324421, 3562658635, 3919003017, 4309142204, 4736125668, 5203233301, 5714051911, 6272439230, 6882608660, 7549091116, 8276829471]
set_option maxRecDepth 4096 in
theorem row26_ok : table 140 26 = row26 := by
  apply rowCheck_proves row25_ok.symm (by decide +kernel)
  decide +kernel
def row27 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3717, 4563, 5600, 6835, 8337, 10124, 12280, 14838, 17910, 21540, 25876, 30990, 37066, 44210, 52666, 62577, 74260, 87922, 103961, 122667, 144559, 170019, 199718, 234180, 274251, 320635, 374423, 436534, 508363, 591130, 686593, 796354, 922656, 1067559, 1233911, 1424390, 1642570, 1891902, 2176905, 2501972, 2872792, 3294979, 3775641, 4321912, 4942704, 5647002, 6445941, 7350862, 8375592, 9534377, 10844420, 12323503, 13992963, 15874998, 17995952, 20383441, 23070000, 26089812, 29482953, 33291716, 37565282, 42355812, 47723640, 53732850, 60457278, 67975575, 76377824, 85760303, 96232819, 107912844, 120933944, 135439274, 151590867, 169562761, 189551309, 211767528, 236448882, 263850865, 294259998, 327984983, 365371100, 406790453, 452658372, 503422749, 559582141, 621674631, 690297899, 766097044, 849787343, 942141081, 1044012687, 1156325091, 1280097585, 1416431059, 1566539537, 1731734353, 1913458999, 2113272938, 2332890247, 2574162325, 2839121496, 3129962742, 3449091949, 3799107517, 4182853882, 4603402202, 5064110651, 5568604401, 6120842364, 6725097602, 7386031409, 8108673257, 8898504102]
set_option maxRecDepth 4096 in
theorem row27_ok : table 140 27 = row27 := by
  apply rowCheck_proves row26_ok.symm (by decide +kernel)
  decide +kernel
def row28 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4564, 5602, 6838, 8342, 10131, 12291, 14853, 17932, 21570, 25918, 31046, 37143, 44311, 52801, 62753, 74491, 88219, 104346, 123157, 145186, 170811, 200720, 235435, 275826, 322593, 376859, 439544, 512081, 595694, 692195, 803192, 930998, 1077690, 1246202, 1439243, 1660502, 1913472, 2202823, 2533018, 2909935, 3339290, 3828442, 4384665, 5017195, 5735221, 6550287, 7474019, 8520778, 9705188, 11045140, 12558938, 14268789, 16197591, 18372811, 20822985, 23582081, 26685506, 30175148, 34094908, 38496280, 43433502, 48969842, 55172093, 62117780, 69889047, 78580647, 88293321, 99142754, 111252134, 124762386, 139823939, 156608062, 175297982, 196101596, 219241547, 244969660, 273556053, 305305138, 340543921, 379639889, 422988044, 471031183, 524245734, 583164222, 648360137, 720473047, 800191952, 888283623, 985574583, 1092982529, 1211497184, 1342215365, 1486320106, 1645120184, 1820027674, 2012601753, 2224525072, 2457652633, 2713986264, 2995729558, 3305260724, 3645193545, 4018349064, 4427823542, 4876958255, 5369415789, 5909148322, 6500482253, 7148085646, 7857062592, 8632918991, 9481668324]
set_option maxRecDepth 4096 in
theorem row28_ok : table 140 28 = row28 := by
  apply rowCheck_proves row27_ok.symm (by decide +kernel)
  decide +kernel
def row29 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5603, 6840, 8345, 10136, 12298, 14864, 17947, 21592, 25948, 31088, 37199, 44388, 52902, 62888, 74667, 88450, 104643, 123542, 145676, 171438, 201512, 236437, 277081, 324168, 378817, 441980, 515091, 599412, 696760, 808795, 937838, 1086035, 1256338, 1451541, 1675366, 1931419, 2224415, 2558966, 2941023, 3376489, 3872830, 4437567, 5080083, 5809888, 6638737, 7578662, 8644320, 9850864, 11216578, 12760450, 14505226, 16474672, 18696979, 21201802, 24024061, 27200597, 30774560, 34791668, 39305075, 44371340, 50055877, 56428431, 63569321, 71564413, 80512066, 90517736, 101701720, 114193157, 128138875, 143696769, 161045629, 180378065, 201911484, 225880284, 252548322, 282200373, 315156002, 351760499, 392400339, 437493270, 487505855, 542942713, 604366024, 672384198, 747673644, 830966512, 923075291, 1024879658, 1137353869, 1261553061, 1398643796, 1549889427, 1716684597, 1900539740, 2103119489, 2326226792, 2571845790, 2842125139, 3139426327, 3466306353, 3825571610, 4220260548, 4653703826, 5129506577, 5651616162, 6224304324, 6852242752, 7540485985, 8294555862, 9120424846, 10024611037]
set_option maxRecDepth 4096 in
theorem row29_ok : table 140 29 = row29 := by
  apply rowCheck_proves row28_ok.symm (by decide +kernel)
  decide +kernel
def row30 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6841, 8347, 10139, 12303, 14871, 17958, 21607, 25970, 31118, 37241, 44444, 52979, 62989, 74802, 88626, 104874, 123839, 146061, 171928, 202139, 237229, 278083, 325423, 380392, 443938, 517527, 602422, 700478, 813360, 943442, 1092876, 1264685, 1461680, 1687669, 1946290, 2242373, 2580573, 2966993, 3407607, 3910071, 4482011, 5133062, 5872877, 6713539, 7667288, 8749194, 9974703, 11362639, 12932378, 14707365, 16711901, 18975062, 21527225, 24404453, 27644535, 31292087, 35394090, 40005553, 45184700, 50999319, 57521307, 64834006, 73026093, 82199735, 92464026, 103944093, 116773730, 131105868, 147104376, 164955700, 184860076, 207044546, 231753161, 259261861, 289867661, 323905196, 361735202, 403762978, 450425648, 502213220, 559654614, 623341086, 693911423, 772078097, 858611047, 954367378, 1060273748, 1177359422, 1306737761, 1449643115, 1607410734, 1781518603, 1973565833, 2185319224, 2418690818, 2675789883, 2958898869, 3270532195, 3613410729, 3990527310, 4405120624, 4860748372, 5361259738, 5910878023, 6514171985, 7176147948, 7902221187, 8698318840, 9570850494, 10526824257]
set_option maxRecDepth 4096 in
theorem row30_ok : table 140 30 = row30 := by
  apply rowCheck_proves row29_ok.symm (by decide +kernel)
  decide +kernel
def row31 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8348, 10141, 12306, 14876, 17965, 21618, 25985, 31140, 37271, 44486, 53035, 63066, 74903, 88761, 105050, 124070, 146358, 172313, 202629, 237856, 278875, 326425, 381647, 445513, 519485, 604858, 703488, 817078, 948007, 1098480, 1271527, 1470028, 1697810, 1958596, 2257249, 2598538, 2988611, 3433592, 3941211, 4519282, 5177548, 5925912, 6776605, 7742191, 8837955, 10079753, 11486709, 13078736, 14879678, 16914530, 19212918, 21806100, 24730878, 28026182, 31737600, 35913575, 40610411, 45888188, 51816397, 58469314, 65932486, 74297620, 83669763, 94161836, 105902689, 119030979, 133704406, 150092987, 168389292, 188801287, 211563828, 236930709, 265187773, 296644266, 331647387, 370573157, 413842731, 461912357, 515291956, 574534292, 640255616, 713124341, 793884197, 883341925, 982393560, 1092011348, 1213272997, 1347348172, 1495531303, 1659227131, 1839987917, 2039498319, 2259616844, 2502360581, 2769951719, 3064801558, 3389563174, 3747115135, 4140620297, 4573509916, 5049549659, 5572823566, 6147808732, 6779359758, 7472792214, 8233868574, 9068891997, 9984693225, 10988736614]
set_option maxRecDepth 4096 in
theorem row31_ok : table 140 31 = row31 := by
  apply rowCheck_proves row30_ok.symm (by decide +kernel)
  decide +kernel
def row32 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10142, 12308, 14879, 17970, 21625, 25996, 31155, 37293, 44516, 53077, 63122, 74980, 88862, 105185, 124246, 146589, 172610, 203014, 238346, 279502, 327217, 382649, 446768, 521060, 606816, 705924, 820088, 951725, 1103045, 1277131, 1476870, 1706159, 1968738, 2269557, 2613417, 3006581, 3455217, 3967207, 4550437, 5214841, 5970428, 6829682, 7805313, 8912935, 10168615, 11591894, 13202982, 15026267, 17087140, 19415932, 22044446, 25010380, 28353399, 32120249, 36360343, 41131471, 46495004, 52522321, 59289402, 66884211, 75400665, 84946894, 95638706, 107608848, 120999717, 135973963, 152706404, 171395873, 192256504, 215531035, 241481146, 270402614, 302614694, 338477069, 378378470, 422755666, 472080972, 526883850, 587737274, 655281883, 730211481, 813300129, 905386371, 1007403940, 1120364747, 1245393246, 1383708515, 1536662774, 1705722135, 1892510238, 2098787721, 2326501055, 2577761246, 2854898613, 3160440264, 3497172022, 3868114852, 4276594260, 4726216320, 5220945532, 5765080070, 6363339767, 7020840904, 7743194828, 8536483268, 9407369066, 10363071695, 11411492280]
set_option maxRecDepth 4096 in
theorem row32_ok : table 140 32 = row32 := by
  apply rowCheck_proves row31_ok.symm (by decide +kernel)
  decide +kernel
def row33 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12309, 14881, 17973, 21630, 26003, 31166, 37308, 44538, 53107, 63164, 75036, 88939, 105286, 124381, 146765, 172841, 203311, 238731, 279992, 327844, 383441, 447770, 522315, 608391, 707882, 822524, 954735, 1106763, 1281696, 1482474, 1713001, 1977087, 2279700, 2625726, 3021462, 3473190, 3988837, 4576440, 5246007, 6007736, 6874220, 7858420, 8976099, 10243651, 11680833, 13308268, 15150648, 17233905, 19588773, 22247757, 25249111, 28633391, 32448093, 36743784, 41579241, 47017319, 53130712, 59997284, 67706735, 76355400, 86053657, 96920402, 109091322, 122712718, 137951050, 154986104, 174021599, 195277966, 219004225, 245469983, 274979054, 307860701, 344484805, 385252690, 430614086, 481057071, 537127501, 599418107, 668590151, 745362129, 830534034, 924975144, 1029651697, 1145613858, 1274026637, 1416156608, 1573406558, 1747301376, 1939527557, 2151918433, 2386498339, 2645467981, 2931254013, 3246493921, 3594092424, 3977206174, 4399306978, 4864167370, 5375931636, 5939101669, 6558617733, 7239845129, 7988664811, 8811462322, 9715229767, 10707556500, 11796744970]
set_option maxRecDepth 4096 in
theorem row33_ok : table 140 33 = row33 := by
  apply rowCheck_proves row32_ok.symm (by decide +kernel)
  decide +kernel
def row34 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14882, 17975, 21633, 26008, 31173, 37319, 44553, 53129, 63194, 75078, 88995, 105363, 124482, 146900, 173017, 203542, 239028, 280377, 328334, 384068, 448562, 523317, 609646, 709457, 824482, 957171, 1109773, 1285414, 1487039, 1718605, 1983929, 2288049, 2635869, 3033772, 3488072, 4006812, 4598073, 5272015, 6038909, 6911539, 7902973, 9029228, 10306845, 11755911, 13397263, 15256011, 17358387, 19735673, 22420774, 25452653, 28872419, 32728470, 37072118, 41963309, 47465881, 53654029, 60606930, 68416192, 77179882, 87010828, 98030175, 110376736, 124199757, 139669655, 156970033, 176309648, 197913835, 222037997, 248958055, 278985866, 312458774, 349756820, 391291599, 437525625, 488960044, 546156729, 609724952, 680346062, 758759392, 845790045, 942333531, 1049387370, 1168034632, 1299479290, 1445029027, 1606135028, 1784373494, 1981490866, 2199384314, 2440152368, 2706074911, 2999670205, 3323673803, 3681103252, 4075236349, 4509683714, 4988367127, 5515601291, 6096071702, 6734927381, 7437758964, 8210702808, 9060420377, 9994215633, 11020015274, 12146501790]
set_option maxRecDepth 4096 in
theorem row34_ok : table 140 34 = row34 := by
  apply rowCheck_proves row33_ok.symm (by decide +kernel)
  decide +kernel
def row35 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17976, 21635, 26011, 31178, 37326, 44564, 53144, 63216, 75108, 89037, 105419, 124559, 147001, 173152, 203718, 239259, 280674, 328719, 384558, 449189, 524109, 610648, 710712, 826057, 959129, 1112209, 1288424, 1490757, 1723170, 1989533, 2294891, 2644218, 3043915, 3500382, 4021695, 4616049, 5293650, 6064920, 6942717, 7940299, 9073792, 10359989, 11819127, 13472371, 15345048, 17463806, 19860232, 22567775, 25625805, 29076137, 32967729, 37352792, 42292028, 47850439, 54103218, 61131039, 69026840, 77890594, 87836885, 98989304, 111488945, 125488181, 141160412, 158693203, 178299181, 200208726, 224682215, 252001970, 282486248, 316480469, 354372869, 396585249, 443590545, 495902761, 554097028, 618798744, 690706051, 770578519, 859262416, 957678579, 1066851176, 1187894864, 1322047065, 1470654832, 1635211165, 1817341223, 2018843658, 2241676342, 2488002807, 2760178129, 3060801244, 3392700643, 3758993846, 4163073234, 4608673018, 5099856072, 5641089472, 6237232114, 6893620584, 7616058145, 8410911534, 9285102592, 10246217603, 11302501522, 12462982259]
set_option maxRecDepth 4096 in
theorem row35_ok : table 140 35 = row35 := by
  apply rowCheck_proves row34_ok.symm (by decide +kernel)
  decide +kernel
def row36 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21636, 26013, 31181, 37331, 44571, 53155, 63231, 75130, 89067, 105461, 124615, 147078, 173253, 203853, 239435, 280905, 329016, 384943, 449679, 524736, 611440, 711714, 827312, 960704, 1114167, 1290860, 1493767, 1726888, 1994098, 2300495, 2651060, 3052264, 3510525, 4034005, 4630932, 5311627, 6086556, 6968730, 7971480, 9111123, 10404560, 11872282, 13535602, 15420178, 17552873, 19965693, 22692390, 25772883, 29249390, 33171582, 37592227, 42572933, 48179455, 54488161, 61580718, 69551576, 78502034, 88548599, 99816616, 112449649, 126602348, 142451272, 160186970, 180026069, 202202824, 226982710, 254653030, 285538512, 319990994, 358406874, 401216181, 448902172, 501989317, 561065758, 626770224, 699817174, 780983079, 871134698, 971214181, 1082271354, 1205447737, 1342012758, 1493347222, 1660984048, 1846590613, 2052015240, 2279268569, 2530575740, 2808357584, 3115289405, 3454281361, 3828545422, 4241575268, 4697221617, 5199672688, 5753539121, 6363834462, 7036071856, 7776245115, 8590937603, 9487305416, 10473200313, 11557154552, 12748520771]
set_option maxRecDepth 4096 in
theorem row36_ok : table 140 36 = row36 := by
  apply rowCheck_proves row35_ok.symm (by decide +kernel)
  decide +kernel
def row37 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26014, 31183, 37334, 44576, 53162, 63242, 75145, 89089, 105491, 124657, 147134, 173330, 203954, 239570, 281081, 329247, 385240, 450064, 525226, 612067, 712506, 828314, 961959, 1115742, 1292818, 1496203, 1729898, 1997816, 2305060, 2656664, 3059106, 3518874, 4044148, 4643242, 5326510, 6104533, 6990367, 7997494, 9142306, 10441894, 11916858, 13588764, 15483420, 17628018, 20054782, 22797881, 25897540, 29396524, 33344912, 37796181, 42812503, 48460536, 54817408, 61965958, 70001640, 79027260, 89160666, 100529122, 113277963, 127564307, 143567014, 161479788, 181522272, 203932722, 228980526, 256958090, 288195176, 323050100, 361925748, 405260329, 453545414, 507315827, 567170291, 633760591, 707814668, 790125385, 881576592, 983131039, 1095860118, 1220931157, 1359640776, 1513402004, 1683781929, 1872488153, 2081411764, 2312613481, 2568371921, 2851170087, 3163749941, 3509098769, 3890511380, 4311576908, 4776248877, 5288833354, 5854068243, 6477112425, 7163636163, 7919812129, 8752417391, 9668827688, 10677133035, 11786135078, 13005478861]
set_option maxRecDepth 4096 in
theorem row37_ok : table 140 37 = row37 := by
  apply rowCheck_proves row36_ok.symm (by decide +kernel)
  decide +kernel
def row38 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31184, 37336, 44579, 53167, 63249, 75156, 89104, 105513, 124687, 147176, 173386, 204031, 239671, 281216, 329423, 385471, 450361, 525611, 612557, 713133, 829106, 962961, 1116997, 1294393, 1498161, 1732334, 2000826, 2308778, 2661229, 3064710, 3525716, 4052497, 4653385, 5338820, 6119416, 7008344, 8019131, 9168321, 10473078, 11954194, 13633343, 15536587, 17691267, 20129938, 22886985, 26003053, 29521211, 33492088, 37969567, 43016534, 48700207, 55098624, 62295381, 70387111, 79477621, 89686277, 101141679, 113991096, 128393413, 144529975, 162596785, 182816665, 205430883, 230712860, 258958916, 290503954, 325711329, 364990458, 408786045, 457597911, 511969212, 572509111, 639880007, 714823012, 798144516, 890744913, 993604117, 1107814312, 1234564500, 1375177363, 1531093271, 1703911867, 1895375138, 2107414817, 2342134692, 2601864009, 2889139654, 3206766475, 3557798976, 3945610004, 4373872289, 4846635988, 5368310975, 5943754520, 6578254104, 7277627259, 8048205542, 8896947366, 9831424473, 10859949700, 11991565961, 13236191721]
set_option maxRecDepth 4096 in
theorem row38_ok : table 140 38 = row38 := by
  apply rowCheck_proves row37_ok.symm (by decide +kernel)
  decide +kernel
def row39 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37337, 44581, 53170, 63254, 75163, 89115, 105528, 124709, 147206, 173428, 204087, 239748, 281317, 329558, 385647, 450592, 525908, 612942, 713623, 829733, 963753, 1117999, 1295648, 1499736, 1734292, 2003262, 2311788, 2664947, 3069275, 3531320, 4059339, 4661734, 5348963, 6131726, 7023227, 8037108, 9189958, 10499093, 11985379, 13670680, 15581168, 17744437, 20193192, 22962148, 26092168, 29626739, 33616797, 38116773, 43189962, 48904294, 55338372, 62576698, 70716669, 79863268, 90136869, 101667587, 114604038, 129107036, 145359708, 163560538, 183934664, 206726531, 232212596, 260693208, 292507216, 328023117, 367655405, 411855320, 461129231, 516028551, 577170845, 645228970, 720954738, 805167743, 898782021, 1002794075, 1118313405, 1246549879, 1388848043, 1546674439, 1721656304, 1915568330, 2130376965, 2368226860, 2631490748, 2922756451, 3244883248, 3600988938, 3994514298, 4429210661, 4909212686, 5439027644, 6023617788, 6668390973, 7379294846, 8162809580, 9026054402, 9976784181, 11023510238, 12175500625, 13442918252]
set_option maxRecDepth 4096 in
theorem row39_ok : table 140 39 = row39 := by
  apply rowCheck_proves row38_ok.symm (by decide +kernel)
  decide +kernel
def row40 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44582, 53172, 63257, 75168, 89122, 105539, 124724, 147228, 173458, 204129, 239804, 281394, 329659, 385782, 450768, 526139, 613239, 714008, 830223, 964380, 1118791, 1296650, 1500991, 1735867, 2005220, 2314224, 2667957, 3072993, 3535885, 4064943, 4668576, 5357312, 6141869, 7035537, 8051991, 9207935, 10520730, 12011394, 13701865, 15618506, 17789019, 20246364, 23025405, 26167336, 29715861, 33722336, 38241497, 43337190, 49077752, 55542501, 62816502, 70998063, 80192927, 90522651, 102118355, 115130177, 129720275, 146073716, 164390761, 184899044, 207845322, 233509246, 262194199, 294243083, 330028337, 369969629, 414523277, 464202224, 519564436, 581235788, 649897546, 726312050, 811309612, 905817558, 1010846066, 1127521340, 1257070609, 1400859437, 1560376304, 1737274810, 1933357349, 2150623329, 2391252265, 2657658084, 2952472312, 3278605584, 3639230435, 4037851488, 4478288413, 4964755187, 5501844146, 6094615851, 6748583900, 7469817497, 8264927935, 9141184579, 10106504456, 11169583954, 12339891386, 13627817296]
set_option maxRecDepth 4096 in
theorem row40_ok : table 140 40 = row40 := by
  apply rowCheck_proves row39_ok.symm (by decide +kernel)
  decide +kernel
def row41 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53173, 63259, 75171, 89127, 105546, 124735, 147243, 173480, 204159, 239846, 281450, 329736, 385883, 450903, 526315, 613470, 714305, 830608, 964870, 1119418, 1297442, 1501993, 1737122, 2006795, 2316182, 2670393, 3076003, 3539603, 4069508, 4674180, 5364154, 6150218, 7045680, 8064301, 9222818, 10538707, 12033031, 13727880, 15649691, 17826357, 20290947, 23078578, 26230595, 29791032, 33811463, 38347043, 43461925, 49224995, 55715981, 63020661, 71237909, 80474377, 90852387, 102504238, 115581080, 130246590, 146687186, 165105066, 185729652, 208810192, 234628664, 263491641, 295745076, 331765459, 371976424, 416839459, 466872617, 522640439, 584775391, 653967054, 730986230, 816673766, 911967776, 1017891746, 1135585641, 1266293427, 1411398144, 1572409335, 1751002690, 1949007040, 2168449686, 2411543212, 2680736662, 2978702907, 3308396616, 3673041898, 4076198531, 4521750338, 5013980182, 5557560127, 6157636512, 6819821809, 7550291874, 8355780322, 9243688817, 10222085536, 11299830544, 12486578572, 13792922362]
set_option maxRecDepth 4096 in
theorem row41_ok : table 140 41 = row41 := by
  apply rowCheck_proves row40_ok.symm (by decide +kernel)
  decide +kernel
def row42 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63260, 75173, 89130, 105551, 124742, 147254, 173495, 204181, 239876, 281492, 329792, 385960, 451004, 526450, 613646, 714536, 830905, 965255, 1119908, 1298069, 1502785, 1738124, 2008050, 2317757, 2672351, 3078439, 3542613, 4073226, 4678745, 5369758, 6157060, 7054029, 8074444, 9235128, 10553590, 12051008, 13749517, 15675706, 17857542, 20328285, 23123161, 26283769, 29854292, 33886636, 38436173, 43567476, 49349737, 55863235, 63194156, 71442090, 80714253, 91133879, 102834030, 115967040, 130697594, 147213636, 165718712, 186444188, 209641097, 235593919, 264611549, 297043145, 333268244, 373714548, 418847509, 469190374, 525312790, 587853830, 657509667, 735059456, 821352511, 917337534, 1024048806, 1142639670, 1274367871, 1420633272, 1582962925, 1763053698, 1962756557, 2184125392, 2429400754, 2701064947, 3001826068, 3334680385, 3702896190, 4110085167, 4560186511, 5057547658, 5606909864, 6213499747, 6883015965, 7621733964, 8436494575, 9334822696, 10324919566, 11415797584, 12617276166, 13940135998]
set_option maxRecDepth 4096 in
theorem row42_ok : table 140 42 = row42 := by
  apply rowCheck_proves row41_ok.symm (by decide +kernel)
  decide +kernel
def row43 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75174, 89132, 105554, 124747, 147261, 173506, 204196, 239898, 281522, 329834, 386016, 451081, 526551, 613781, 714712, 831136, 965552, 1120293, 1298559, 1503412, 1738916, 2009052, 2319012, 2673926, 3080397, 3545049, 4076236, 4682463, 5374323, 6162664, 7060871, 8082793, 9245271, 10565900, 12065891, 13767494, 15697343, 17883557, 20359470, 23160499, 26328352, 29907466, 33949897, 38511347, 43656608, 49455291, 55987982, 63341417, 71615596, 80918449, 91373777, 103115552, 116296874, 131083610, 147664717, 166245263, 187057969, 210355809, 236425055, 265577101, 298163438, 334566803, 375217960, 420586425, 471199426, 527631802, 590527756, 660590064, 738604505, 825428747, 922019997, 1029423129, 1148802334, 1281428742, 1428716065, 1592208196, 1773619598, 1974822448, 2197892886, 2445098097, 2718948504, 3022185538, 3357840884, 3729224542, 4139992633, 4594136408, 5096059005, 5650566472, 6262955038, 6939003947, 7685075381, 8508110171, 9415741145, 10416293343, 11518913136, 12733573040, 14071219608]
set_option maxRecDepth 4096 in
theorem row43_ok : table 140 43 = row43 := by
  apply rowCheck_proves row42_ok.symm (by decide +kernel)
  decide +kernel
def row44 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89133, 105556, 124750, 147266, 173513, 204207, 239913, 281544, 329864, 386058, 451137, 526628, 613882, 714847, 831312, 965783, 1120590, 1298944, 1503902, 1739543, 2009844, 2320014, 2675181, 3081972, 3547007, 4078672, 4685473, 5378041, 6167229, 7066475, 8089635, 9253620, 10576043, 12078201, 13782377, 15715320, 17905194, 20385485, 23191684, 26365690, 29952049, 34003071, 38574608, 43731783, 49544424, 56093538, 63466167, 71762862, 81091962, 91577984, 103355465, 116578418, 131413474, 148050775, 166696400, 187584597, 210969691, 237139902, 266408413, 299129221, 335687393, 376516904, 422090327, 472938969, 529641646, 592847770, 663265245, 741686477, 828975754, 926098669, 1034108602, 1154180375, 1287595971, 1435782540, 1600297831, 1782873218, 1985398491, 2209971087, 2458880474, 2734663824, 3040090732, 3378226369, 3752416226, 4166358323, 4624088457, 5130062076, 5689141080, 6306686821, 6988548371, 7741168919, 8571576338, 9487504007, 10497385305, 11610491120, 12836928505, 14187798026]
set_option maxRecDepth 4096 in
theorem row44_ok : table 140 44 = row44 := by
  apply rowCheck_proves row43_ok.symm (by decide +kernel)
  decide +kernel
def row45 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105557, 124752, 147269, 173518, 204214, 239924, 281559, 329886, 386088, 451179, 526684, 613959, 714948, 831447, 965959, 1120821, 1299241, 1504287, 1740033, 2010471, 2320806, 2676183, 3083227, 3548582, 4080630, 4687909, 5381051, 6170947, 7071040, 8095239, 9260462, 10584392, 12088344, 13794687, 15730203, 17923171, 20407122, 23217699, 26396875, 29989387, 34047654, 38627782, 43795044, 49619599, 56182672, 63571724, 71887614, 81239231, 91751502, 103559679, 116818342, 131695033, 148380661, 167082488, 188035776, 211496375, 237753861, 267123361, 299960668, 336653352, 377637725, 423389568, 474443256, 531381679, 594858241, 665586051, 744362660, 832058981, 929647251, 1038189232, 1158868284, 1292977022, 1441953487, 1607368871, 1790968457, 1994658953, 2220555479, 2470968818, 2748458511, 3055820935, 3396149540, 3772823348, 4189576022, 4650485332, 5160051463, 5723188734, 6345314603, 7032343415, 7790788518, 8627759010, 9551075731, 10569272919, 11691730351, 12928680007, 14291357705]
set_option maxRecDepth 4096 in
theorem row45_ok : table 140 45 = row45 := by
  apply rowCheck_proves row44_ok.symm (by decide +kernel)
  decide +kernel
def row46 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124753, 147271, 173521, 204219, 239931, 281570, 329901, 386110, 451209, 526726, 614015, 715025, 831548, 966094, 1120997, 1299472, 1504584, 1740418, 2010961, 2321433, 2676975, 3084229, 3549837, 4082205, 4689867, 5383487, 6173957, 7074758, 8099804, 9266066, 10591234, 12096693, 13804830, 15742513, 17938054, 20425099, 23239336, 26422890, 30020572, 34084992, 38672365, 43848218, 49682860, 56257847, 63660858, 71993172, 81363984, 91898773, 103733200, 117022561, 131934964, 148662231, 167412389, 188421886, 211947584, 238280587, 267737376, 300675693, 337484900, 378603819, 424510565, 475742728, 532886263, 596598659, 667597012, 746684093, 834735956, 932731480, 1041739069, 1162950489, 1297666889, 1447336974, 1613542828, 1798043215, 2002758757, 2229821545, 2481560052, 2760555204, 3069625765, 3411892053, 3790761402, 4210001121, 4673724668, 5186474353, 5753209306, 6379399595, 7071015780, 7834636736, 8677441870, 9607333578, 10632933777, 11763723523, 13010043991, 14383256478]
set_option maxRecDepth 4096 in
theorem row46_ok : table 140 46 = row46 := by
  apply rowCheck_proves row45_ok.symm (by decide +kernel)
  decide +kernel
def row47 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147272, 173523, 204222, 239936, 281577, 329912, 386125, 451231, 526756, 614057, 715081, 831625, 966195, 1121132, 1299648, 1504815, 1740715, 2011346, 2321923, 2677602, 3085021, 3550839, 4083460, 4691442, 5385445, 6176393, 7077768, 8103522, 9270631, 10596838, 12103535, 13813179, 15752656, 17950364, 20439982, 23257313, 26444527, 30046587, 34116177, 38709703, 43892801, 49736034, 56321108, 63736033, 72082306, 81469542, 92023527, 103880472, 117196084, 132139186, 148902167, 167693966, 188751798, 212333709, 238731818, 268264132, 301289750, 338199981, 379435444, 425476760, 476863860, 534185911, 598103474, 669337727, 748695439, 837057879, 935409082, 1044824090, 1166501328, 1301750349, 1452028416, 1618928273, 1804219608, 2009836525, 2237925067, 2490830683, 2771152042, 3081729300, 3425705232, 3806514058, 4227951485, 4694164650, 5209731666, 5779653833, 6409446182, 7105131957, 7873346439, 8721334671, 9657069612, 10689254885, 11827459556, 13082126297, 14464726020]
set_option maxRecDepth 4096 in
theorem row47_ok : table 140 47 = row47 := by
  apply rowCheck_proves row46_ok.symm (by decide +kernel)
  decide +kernel
def row48 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173524, 204224, 239939, 281582, 329919, 386136, 451246, 526778, 614087, 715123, 831681, 966272, 1121233, 1299783, 1504991, 1740946, 2011643, 2322308, 2678092, 3085648, 3551631, 4084462, 4692697, 5387020, 6178351, 7080204, 8106532, 9274349, 10601403, 12109139, 13820021, 15761005, 17960507, 20452292, 23272196, 26462504, 30068224, 34142192, 38740888, 43930139, 49780617, 56374282, 63799294, 72157481, 81558676, 92129085, 104005226, 117343357, 132312710, 149106391, 167933905, 189033380, 212663628, 239117954, 268715378, 301816528, 338814068, 380150567, 426308441, 477830132, 535307144, 599403257, 670842718, 750436385, 839069522, 937731390, 1047502182, 1169586976, 1305301980, 1456112878, 1623620970, 1809606628, 2016014876, 2245005271, 2498937215, 2780426391, 3092330703, 3437814371, 3820334079, 4243712490, 4712125157, 5230183958, 5802926029, 6435908686, 7135200181, 7907488631, 8760075559, 9700999751, 10739035502, 11883833838, 13145925591, 14536883501]
set_option maxRecDepth 4096 in
theorem row48_ok : table 140 48 = row48 := by
  apply rowCheck_proves row47_ok.symm (by decide +kernel)
  decide +kernel
def row49 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204225, 239941, 281585, 329924, 386143, 451257, 526793, 614109, 715153, 831723, 966328, 1121310, 1299884, 1505126, 1741122, 2011874, 2322605, 2678477, 3086138, 3552258, 4085254, 4693699, 5388275, 6179926, 7082162, 8108968, 9277359, 10605121, 12113704, 13825625, 15767847, 17968856, 20462435, 23284506, 26477387, 30086201, 34163829, 38766903, 43961324, 49817955, 56418865, 63852468, 72220742, 81633851, 92218219, 104110784, 117468111, 132459983, 149279916, 168138130, 189273321, 212945213, 239447878, 269101521, 302267785, 339340861, 380764676, 427023594, 478661855, 536273472, 600524567, 672142602, 751941511, 840810644, 939743264, 1049824787, 1172265453, 1308388118, 1459665136, 1627706224, 1814300327, 2021403151, 2251185197, 2506019377, 2788535359, 3101608062, 3448419492, 3832447783, 4257538115, 4727893004, 5248152814, 5823388464, 6459193192, 7161677568, 7937574832, 8794239388, 9739766654, 10782996826, 11933651793, 13202344456, 14600735969]
set_option maxRecDepth 4096 in
theorem row49_ok : table 140 49 = row49 := by
  apply rowCheck_proves row48_ok.symm (by decide +kernel)
  decide +kernel
def row50 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239942, 281587, 329927, 386148, 451264, 526804, 614124, 715175, 831753, 966370, 1121366, 1299961, 1505227, 1741257, 2012050, 2322836, 2678774, 3086523, 3552748, 4085881, 4694491, 5389277, 6181181, 7083737, 8110926, 9279795, 10608131, 12117422, 13830190, 15773451, 17975698, 20470784, 23294649, 26489697, 30101084, 34181806, 38788540, 43987339, 49849140, 56456203, 63897051, 72273916, 81697112, 92293394, 104199918, 117573669, 132584737, 149427189, 168311655, 189477547, 213185155, 239729465, 269431448, 302653933, 339792125, 381291480, 427637718, 479377030, 537105225, 601490937, 673263968, 753241472, 842315871, 941484521, 1051836837, 1174588289, 1311066892, 1462751659, 1631258972, 1818386208, 2026097642, 2256574474, 2512200558, 2795619096, 3109718988, 3457699287, 3843055914, 4269655537, 4741723194, 5263926265, 5841364162, 6479663976, 7184972217, 7964064529, 8824340472, 9773948460, 10821785366, 11977639132, 13252193596, 14657192172]
set_option maxRecDepth 4096 in
theorem row50_ok : table 140 50 = row50 := by
  apply rowCheck_proves row49_ok.symm (by decide +kernel)
  decide +kernel
def row51 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281588, 329929, 386151, 451269, 526811, 614135, 715190, 831775, 966400, 1121408, 1300017, 1505304, 1741358, 2012185, 2323012, 2679005, 3086820, 3553133, 4086371, 4695118, 5390069, 6182183, 7084992, 8112501, 9281753, 10610567, 12120432, 13833908, 15778016, 17981302, 20477626, 23302998, 26499840, 30113394, 34196689, 38806517, 44008976, 49875155, 56487388, 63934389, 72318499, 81750286, 92356655, 104275093, 117662803, 132690295, 149551943, 168458928, 189651072, 213389381, 239969408, 269713036, 302983862, 340178276, 381742749, 428164529, 479991165, 537820415, 602322712, 674230368, 754362880, 843615888, 942989825, 1053578195, 1176600474, 1313389904, 1465430664, 1634345792, 1821939341, 2030184013, 2261269592, 2517590627, 2801801279, 3116803980, 3465811788, 3852337667, 4280266104, 4753843626, 5277760173, 5857142178, 6497645278, 7205449843, 7987367527, 8850840312, 9804061854, 10855982055, 12016445649, 13296202572, 14707067327]
set_option maxRecDepth 4096 in
theorem row51_ok : table 140 51 = row51 := by
  apply rowCheck_proves row50_ok.symm (by decide +kernel)
  decide +kernel
def row52 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329930, 386153, 451272, 526816, 614142, 715201, 831790, 966422, 1121438, 1300059, 1505360, 1741435, 2012286, 2323147, 2679181, 3087051, 3553430, 4086756, 4695608, 5390696, 6182975, 7085994, 8113756, 9283328, 10612525, 12122868, 13836918, 15781734, 17985867, 20483230, 23309840, 26508189, 30123537, 34208999, 38821400, 44026953, 49896792, 56513403, 63965574, 72355837, 81794869, 92409829, 104338354, 117737978, 132779429, 149657501, 168583682, 189798345, 213562906, 240173634, 269952979, 303265451, 340508206, 382128902, 428615801, 480517981, 538434557, 603037913, 675062158, 755329302, 844737326, 944289884, 1055083555, 1178341909, 1315402190, 1467753811, 1637024973, 1825026392, 2033737443, 2265356348, 2522286235, 2807191975, 3122986955, 3472897782, 3860451423, 4289549432, 4764456151, 5289883041, 5870979096, 6513427012, 7223435710, 8007850757, 8874150152, 9830570043, 10886105592, 12050654648, 13335023972, 14751094280]
set_option maxRecDepth 4096 in
theorem row52_ok : table 140 52 = row52 := by
  apply rowCheck_proves row51_ok.symm (by decide +kernel)
  decide +kernel
def row53 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386154, 451274, 526819, 614147, 715208, 831801, 966437, 1121460, 1300089, 1505402, 1741491, 2012363, 2323248, 2679316, 3087227, 3553661, 4087053, 4695993, 5391186, 6183602, 7086786, 8114758, 9284583, 10614100, 12124826, 13839354, 15784744, 17989585, 20487795, 23315444, 26515031, 30131886, 34219142, 38833710, 44041836, 49914769, 56535040, 63991589, 72387022, 81832207, 92454412, 104391528, 117801239, 132854604, 149746635, 168689240, 189923099, 213710179, 240347159, 270157205, 303505394, 340789795, 382458833, 429001955, 480969255, 538961376, 603652060, 675777366, 756161103, 845703763, 945411344, 1056383644, 1179847311, 1317143681, 1469766174, 1639348221, 1827705708, 2036824670, 2268910009, 2526373288, 2811887968, 3128378141, 3479081384, 3867538209, 4297664190, 4773740734, 5300497141, 5883103922, 6527266366, 7239220454, 8025840342, 8894637947, 9853885487, 10912620623, 12080786534, 13369243114, 14789927990]
set_option maxRecDepth 4096 in
theorem row53_ok : table 140 53 = row53 := by
  apply rowCheck_proves row52_ok.symm (by decide +kernel)
  decide +kernel
def row54 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451275, 526821, 614150, 715213, 831808, 966448, 1121475, 1300111, 1505432, 1741533, 2012419, 2323325, 2679417, 3087362, 3553837, 4087284, 4696290, 5391571, 6184092, 7087413, 8115550, 9285585, 10615355, 12126401, 13841312, 15787180, 17992595, 20491513, 23320009, 26520635, 30138728, 34227491, 38843853, 44054146, 49929652, 56553017, 64013226, 72413037, 81863392, 92491750, 104436111, 117854413, 132917865, 149821810, 168778374, 190028657, 213834933, 240494432, 270330730, 303709620, 341029738, 382740422, 429331886, 481355410, 539412651, 604178881, 676391516, 756876316, 846535571, 946377792, 1057505119, 1181147422, 1318649113, 1471507707, 1641360640, 1830029033, 2039504087, 2271997371, 2529927125, 2815975252, 3133074431, 3484472955, 3873722301, 4304751603, 4781856284, 5309782726, 5893719277, 6539392767, 7253061766, 8041627522, 8912630542, 9874377000, 10935940632, 12107307169, 13399381842, 14824155481]
set_option maxRecDepth 4096 in
theorem row54_ok : table 140 54 = row54 := by
  apply rowCheck_proves row53_ok.symm (by decide +kernel)
  decide +kernel
def row55 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526822, 614152, 715216, 831813, 966455, 1121486, 1300126, 1505454, 1741563, 2012461, 2323381, 2679494, 3087463, 3553972, 4087460, 4696521, 5391868, 6184477, 7087903, 8116177, 9286377, 10616357, 12127656, 13842887, 15789138, 17995031, 20494523, 23323727, 26525200, 30144332, 34234333, 38852202, 44064289, 49941962, 56567900, 64031203, 72434674, 81889407, 92522935, 104473449, 117898996, 132971039, 149885071, 168853549, 190117791, 213940491, 240619186, 270478003, 303883145, 341233964, 382980365, 429613475, 481685341, 539798806, 604630157, 676918338, 757490468, 847250787, 947209605, 1058471574, 1182268908, 1319949239, 1473013161, 1643102203, 1832041494, 2041827468, 2274676865, 2533014588, 2819529224, 3137161891, 3489169476, 3879114169, 4310936080, 4788944187, 5317898903, 5903005654, 6550009124, 7265189422, 8055470409, 8928419680, 9892372031, 10956435155, 12130630896, 13425907042, 14854299813]
set_option maxRecDepth 4096 in
theorem row55_ok : table 140 55 = row55 := by
  apply rowCheck_proves row54_ok.symm (by decide +kernel)
  decide +kernel
def row56 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614153, 715218, 831816, 966460, 1121493, 1300137, 1505469, 1741585, 2012491, 2323423, 2679550, 3087540, 3554073, 4087595, 4696697, 5392099, 6184774, 7088288, 8116667, 9287004, 10617149, 12128658, 13844142, 15790713, 17996989, 20496959, 23326737, 26528918, 30148897, 34239937, 38859044, 44072638, 49952105, 56580210, 64046086, 72452651, 81911044, 92548950, 104504634, 117936334, 133015622, 149938245, 168916810, 190192966, 214029625, 240724744, 270602757, 304030418, 341407489, 383184591, 429853418, 481966930, 540128737, 605016312, 677369614, 758017291, 847864940, 947924823, 1059303390, 1183235368, 1321070732, 1474313298, 1644607672, 1833783079, 2043839959, 2277000288, 2535694138, 2822616764, 3140715964, 3493257071, 3883810866, 4316328179, 4795128961, 5324987191, 5911122321, 6559296128, 7275806571, 8067599067, 8942263822, 9908162744, 10974432144, 12151127855, 13449233779, 14880828731]
set_option maxRecDepth 4096 in
theorem row56_ok : table 140 56 = row56 := by
  apply rowCheck_proves row55_ok.symm (by decide +kernel)
  decide +kernel
def row57 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715219, 831818, 966463, 1121498, 1300144, 1505480, 1741600, 2012513, 2323453, 2679592, 3087596, 3554150, 4087696, 4696832, 5392275, 6185005, 7088585, 8117052, 9287494, 10617776, 12129450, 13845144, 15791968, 17998564, 20498917, 23329173, 26531928, 30152615, 34244502, 38864648, 44079480, 49960454, 56590353, 64058396, 72467534, 81929021, 92570587, 104530649, 117967519, 133052960, 149982828, 168969984, 190256227, 214104800, 240813878, 270708315, 304155172, 341554762, 383358116, 430057644, 482206873, 540410326, 605346243, 677755769, 758468567, 848391763, 948538977, 1060018609, 1184067186, 1322037195, 1475434796, 1645907816, 1835288559, 2045581559, 2279012801, 2538017591, 2825296356, 3143803560, 3496811221, 3887898562, 4321025011, 4800521236, 5331172196, 5918210906, 6567413180, 7285094065, 8078216843, 8954393272, 9922007888, 10990224112, 12169126419, 13469732696, 14904157904]
set_option maxRecDepth 4096 in
theorem row57_ok : table 140 57 = row57 := by
  apply rowCheck_proves row56_ok.symm (by decide +kernel)
  decide +kernel
def row58 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831819, 966465, 1121501, 1300149, 1505487, 1741611, 2012528, 2323475, 2679622, 3087638, 3554206, 4087773, 4696933, 5392410, 6185181, 7088816, 8117349, 9287879, 10618266, 12130077, 13845936, 15792970, 17999819, 20500492, 23331131, 26534364, 30155625, 34248220, 38869213, 44085084, 49967296, 56598702, 64068539, 72479844, 81943904, 92588564, 104552286, 117993534, 133084145, 150020166, 169014567, 190309401, 214168061, 240889053, 270797449, 304260730, 341679516, 383505389, 430231169, 482411099, 540650269, 605627832, 678085700, 758854722, 848843039, 949065800, 1060632763, 1184782406, 1322869014, 1476401261, 1647029317, 1836588708, 2047087046, 2280754412, 2540030119, 2827619831, 3146483182, 3499898859, 3891452768, 4325112784, 4805218169, 5336564606, 5924396087, 6574501996, 7293211414, 8087504722, 8965011538, 9934137965, 11004070048, 12184919389, 13487732515, 14924658396]
set_option maxRecDepth 4096 in
theorem row58_ok : table 140 58 = row58 := by
  apply rowCheck_proves row57_ok.symm (by decide +kernel)
  decide +kernel
def row59 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966466, 1121503, 1300152, 1505492, 1741618, 2012539, 2323490, 2679644, 3087668, 3554248, 4087829, 4697010, 5392511, 6185316, 7088992, 8117580, 9288176, 10618651, 12130567, 13846563, 15793762, 18000821, 20501747, 23332706, 26536322, 30158061, 34251230, 38872931, 44089649, 49972900, 56605544, 64076888, 72489987, 81956214, 92603447, 104570263, 118015171, 133110160, 150051351, 169051905, 190353984, 214221235, 240952314, 270872624, 304349864, 341785074, 383630143, 430378442, 482584624, 540854495, 605867775, 678367289, 759184653, 849229194, 949517076, 1061159586, 1185396560, 1323584234, 1477233081, 1647995783, 1837710211, 2048387198, 2282259904, 2541771737, 2829632370, 3148806672, 3502578503, 3894540436, 4328667032, 4809305998, 5341261616, 5929788598, 6580687312, 7300300406, 8095622302, 8974299714, 9944756616, 11016200615, 12198765952, 13503526277, 14942659217]
set_option maxRecDepth 4096 in
theorem row59_ok : table 140 59 = row59 := by
  apply rowCheck_proves row58_ok.symm (by decide +kernel)
  decide +kernel
def row60 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121504, 1300154, 1505495, 1741623, 2012546, 2323501, 2679659, 3087690, 3554278, 4087871, 4697066, 5392588, 6185417, 7089127, 8117756, 9288407, 10618948, 12130952, 13847053, 15794389, 18001613, 20502749, 23333961, 26537897, 30160019, 34253666, 38875941, 44093367, 49977465, 56611148, 64083730, 72498336, 81966357, 92615757, 104585146, 118033148, 133131797, 150077366, 169083090, 190391322, 214265818, 241005488, 270935885, 304425039, 341874208, 383735701, 430503196, 482731897, 541028020, 606072001, 678607232, 759466242, 849559125, 949903231, 1061610862, 1185923383, 1324198388, 1477948301, 1648827603, 1838676678, 2049508702, 2283560058, 2543277232, 2831373993, 3150819218, 3504902004, 3897220095, 4331754722, 4812860276, 5345349487, 5934485664, 6586079900, 7306485823, 8102711429, 8982417470, 9954045023, 11026819563, 12210896904, 13517373330, 14958453606]
set_option maxRecDepth 4096 in
theorem row60_ok : table 140 60 = row60 := by
  apply rowCheck_proves row59_ok.symm (by decide +kernel)
  decide +kernel
def row61 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300155, 1505497, 1741626, 2012551, 2323508, 2679670, 3087705, 3554300, 4087901, 4697108, 5392644, 6185494, 7089228, 8117891, 9288583, 10619179, 12131249, 13847438, 15794879, 18002240, 20503541, 23334963, 26539152, 30161594, 34255624, 38878377, 44096377, 49981183, 56615713, 64089334, 72505178, 81974706, 92625900, 104597456, 118048031, 133149774, 150099003, 169109105, 190422507, 214303156, 241050071, 270989059, 304488300, 341949383, 383824835, 430608754, 482856651, 541175293, 606245526, 678811458, 759706185, 849840714, 950233162, 1061997017, 1186374659, 1324725211, 1478562455, 1649542823, 1839508498, 2050475169, 2284681563, 2544577387, 2832879490, 3152560844, 3506914555, 3899543603, 4334434392, 4815947981, 5348903787, 5938573565, 6590777008, 7311878467, 8108896923, 8989506698, 9962162914, 11036108146, 12221516083, 13529504579, 14972301044]
set_option maxRecDepth 4096 in
theorem row61_ok : table 140 61 = row61 := by
  apply rowCheck_proves row60_ok.symm (by decide +kernel)
  decide +kernel
def row62 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505498, 1741628, 2012554, 2323513, 2679677, 3087716, 3554315, 4087923, 4697138, 5392686, 6185550, 7089305, 8117992, 9288718, 10619355, 12131480, 13847735, 15795264, 18002730, 20504168, 23335755, 26540154, 30162849, 34257199, 38880335, 44098813, 49984193, 56619431, 64093899, 72510782, 81981548, 92634249, 104607599, 118060341, 133164657, 150116980, 169130742, 190448522, 214334341, 241087409, 271033642, 304541474, 342012644, 383900010, 430697888, 482962209, 541300047, 606392799, 678984983, 759910411, 850080657, 950514751, 1062326948, 1186760814, 1325176487, 1479089278, 1650156977, 1840223718, 2051306989, 2285648030, 2545698892, 2834179646, 3154066342, 3508656183, 3901556157, 4336757905, 4818627658, 5351991503, 5942127880, 6594864931, 7316575605, 8114289609, 8995692248, 9969252219, 11044226138, 12230804801, 13540123934, 14984432524]
set_option maxRecDepth 4096 in
theorem row62_ok : table 140 62 = row62 := by
  apply rowCheck_proves row61_ok.symm (by decide +kernel)
  decide +kernel
def row63 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741629, 2012556, 2323516, 2679682, 3087723, 3554326, 4087938, 4697160, 5392716, 6185592, 7089361, 8118069, 9288819, 10619490, 12131656, 13847966, 15795561, 18003115, 20504658, 23336382, 26540946, 30163851, 34258454, 38881910, 44100771, 49986629, 56622441, 64097617, 72515347, 81987152, 92641091, 104615948, 118070484, 133176967, 150131863, 169148719, 190470159, 214360356, 241118594, 271070980, 304586057, 342065818, 383963271, 430773063, 483051343, 541405605, 606517553, 679132256, 760083936, 850284883, 950754694, 1062608537, 1187090745, 1325562642, 1479540554, 1650683800, 1840837872, 2052022209, 2286479850, 2546665359, 2835301151, 3155366498, 3510161682, 3903297786, 4338770461, 4820951174, 5354671185, 5945215603, 6598419257, 7320663543, 8118986769, 9001084964, 9975437811, 11051315499, 12238922870, 13549412753, 14995052014]
set_option maxRecDepth 4096 in
theorem row63_ok : table 140 63 = row63 := by
  apply rowCheck_proves row62_ok.symm (by decide +kernel)
  decide +kernel
def row64 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012557, 2323518, 2679685, 3087728, 3554333, 4087949, 4697175, 5392738, 6185622, 7089403, 8118125, 9288896, 10619591, 12131791, 13848142, 15795792, 18003412, 20505043, 23336872, 26541573, 30164643, 34259456, 38883165, 44102346, 49988587, 56624877, 64100627, 72519065, 81991717, 92646695, 104622790, 118078833, 133187110, 150144173, 169163602, 190488136, 214381993, 241144609, 271102165, 304623395, 342110401, 384016445, 430836324, 483126518, 541494739, 606623111, 679257010, 760231209, 850458408, 950958920, 1062848480, 1187372334, 1325892573, 1479926709, 1651135076, 1841364695, 2052636363, 2287195070, 2547497179, 2836267618, 3156488003, 3511461838, 3904803285, 4340512091, 4822963731, 5356994703, 5947895288, 6601506985, 7324217876, 8123074718, 9005782139, 9980830549, 11057501121, 12246012273, 13557530878, 15004340910]
set_option maxRecDepth 4096 in
theorem row64_ok : table 140 64 = row64 := by
  apply rowCheck_proves row63_ok.symm (by decide +kernel)
  decide +kernel
def row65 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323519, 2679687, 3087731, 3554338, 4087956, 4697186, 5392753, 6185644, 7089433, 8118167, 9288952, 10619668, 12131892, 13848277, 15795968, 18003643, 20505340, 23337257, 26542063, 30165270, 34260248, 38884167, 44103601, 49990162, 56626835, 64103063, 72522075, 81995435, 92651260, 104628394, 118085675, 133195459, 150154316, 169175912, 190503019, 214399970, 241166246, 271128180, 304654580, 342147739, 384061028, 430889498, 483189779, 541569914, 606712245, 679362568, 760355963, 850605681, 951132445, 1063052706, 1187612277, 1326174162, 1480256640, 1651521231, 1841815971, 2053163186, 2287809224, 2548212399, 2837099438, 3157454470, 3512583343, 3906103441, 4342017590, 4824705361, 5359007261, 5950218807, 6604186672, 7327305607, 8126629056, 9009870095, 9985527735, 11062893874, 12252197917, 13564620311, 15012459077]
set_option maxRecDepth 4096 in
theorem row65_ok : table 140 65 = row65 := by
  apply rowCheck_proves row64_ok.symm (by decide +kernel)
  decide +kernel
def row66 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679688, 3087733, 3554341, 4087961, 4697193, 5392764, 6185659, 7089455, 8118197, 9288994, 10619724, 12131969, 13848378, 15796103, 18003819, 20505571, 23337554, 26542448, 30165760, 34260875, 38884959, 44104603, 49991417, 56628410, 64105021, 72524511, 81998445, 92654978, 104632959, 118091279, 133202301, 150162665, 169186055, 190515329, 214414853, 241184223, 271149817, 304680595, 342178924, 384098366, 430934081, 483242953, 541633175, 606787420, 679451702, 760461521, 850730435, 951279718, 1063226231, 1187816503, 1326414105, 1480538229, 1651851162, 1842202126, 2053614462, 2288336047, 2548826553, 2837814658, 3158286290, 3513549810, 3907224946, 4343317746, 4826210860, 5360748891, 5952231365, 6606510192, 7329985295, 8129716789, 9013424436, 9989615696, 11067591067, 12257590681, 13570805970, 15019548532]
set_option maxRecDepth 4096 in
theorem row66_ok : table 140 66 = row66 := by
  apply rowCheck_proves row65_ok.symm (by decide +kernel)
  decide +kernel
def row67 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087734, 3554343, 4087964, 4697198, 5392771, 6185670, 7089470, 8118219, 9289024, 10619766, 12132025, 13848455, 15796204, 18003954, 20505747, 23337785, 26542745, 30166145, 34261365, 38885586, 44105395, 49992419, 56629665, 64106596, 72526469, 82000881, 92657988, 104636677, 118095844, 133207905, 150169507, 169194404, 190525472, 214427163, 241199106, 271167794, 304702232, 342204939, 384129551, 430971419, 483287536, 541686349, 606850681, 679526877, 760550655, 850835993, 951404472, 1063373504, 1187990028, 1326618331, 1480778172, 1652132751, 1842532057, 2054000617, 2288787323, 2549353376, 2838428812, 3159001510, 3514381630, 3908191413, 4344439251, 4827511016, 5362254390, 5953972995, 6608522750, 7332308815, 8132396478, 9016512170, 9993170039, 11071679031, 12262287879, 13576198741, 15025734202]
set_option maxRecDepth 4096 in
theorem row67_ok : table 140 67 = row67 := by
  apply rowCheck_proves row66_ok.symm (by decide +kernel)
  decide +kernel
def row68 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554344, 4087966, 4697201, 5392776, 6185677, 7089481, 8118234, 9289046, 10619796, 12132067, 13848511, 15796281, 18004055, 20505882, 23337961, 26542976, 30166442, 34261750, 38886076, 44106022, 49993211, 56630667, 64107851, 72528044, 82002839, 92660424, 104639687, 118099562, 133212470, 150175111, 169201246, 190533821, 214437306, 241211416, 271182677, 304720209, 342226576, 384155566, 431002604, 483324874, 541730932, 606903855, 679590138, 760625830, 850925127, 951510030, 1063498258, 1188137301, 1326791856, 1480982398, 1652372694, 1842813646, 2054330548, 2289173478, 2549804652, 2838955635, 3159615664, 3515096850, 3909023233, 4345405718, 4828632521, 5363554546, 5955478494, 6610264380, 7334321373, 8134719998, 9019191859, 9996257774, 11075233375, 12266375845, 13580895942, 15031126978]
set_option maxRecDepth 4096 in
theorem row68_ok : table 140 68 = row68 := by
  apply rowCheck_proves row67_ok.symm (by decide +kernel)
  decide +kernel
def row69 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087967, 4697203, 5392779, 6185682, 7089488, 8118245, 9289061, 10619818, 12132097, 13848553, 15796337, 18004132, 20505983, 23338096, 26543152, 30166673, 34262047, 38886461, 44106512, 49993838, 56631459, 64108853, 72529299, 82004414, 92662382, 104642123, 118102572, 133216188, 150179676, 169206850, 190540663, 214445655, 241221559, 271194987, 304735092, 342244553, 384177203, 431028619, 483356059, 541768270, 606948438, 679643312, 760689091, 851000302, 951599164, 1063603816, 1188262055, 1326939129, 1481155923, 1652576920, 1843053589, 2054612137, 2289503409, 2550190807, 2839406911, 3160142487, 3515711004, 3909738453, 4346237538, 4829598988, 5364676051, 5956778650, 6611769879, 7336063003, 8136732556, 9021515379, 9998937463, 11078321110, 12269930190, 13584983909, 15035824181]
set_option maxRecDepth 4096 in
theorem row69_ok : table 140 69 = row69 := by
  apply rowCheck_proves row68_ok.symm (by decide +kernel)
  decide +kernel
def row70 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697204, 5392781, 6185685, 7089493, 8118252, 9289072, 10619833, 12132119, 13848583, 15796379, 18004188, 20506060, 23338197, 26543287, 30166849, 34262278, 38886758, 44106897, 49994328, 56632086, 64109645, 72530301, 82005669, 92663957, 104644081, 118105008, 133219198, 150183394, 169211415, 190546267, 214452497, 241229908, 271205130, 304747402, 342259436, 384195180, 431050256, 483382074, 541799455, 606985776, 679687895, 760742265, 851063563, 951674339, 1063692950, 1188367613, 1327063883, 1481303196, 1652750445, 1843257815, 2054852080, 2289784998, 2550520738, 2839793066, 3160593763, 3516237827, 3910352607, 4346952758, 4830430808, 5365642518, 5957900155, 6613070035, 7337568502, 8138474186, 9023527937, 10001260983, 11081000799, 12273017925, 13588538254, 15039912149]
set_option maxRecDepth 4096 in
theorem row70_ok : table 140 70 = row70 := by
  apply rowCheck_proves row69_ok.symm (by decide +kernel)
  decide +kernel
def row71 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392782, 6185687, 7089496, 8118257, 9289079, 10619844, 12132134, 13848605, 15796409, 18004230, 20506116, 23338274, 26543388, 30166984, 34262454, 38886989, 44107194, 49994713, 56632576, 64110272, 72531093, 82006671, 92665212, 104645656, 118106966, 133221634, 150186404, 169215133, 190550832, 214458101, 241236750, 271213479, 304757545, 342271746, 384210063, 431068233, 483403711, 541825470, 607016961, 679725233, 760786848, 851116737, 951737600, 1063768125, 1188456747, 1327169441, 1481427950, 1652897718, 1843431340, 2055056306, 2290024941, 2550802327, 2840122997, 3160979918, 3516689103, 3910879430, 4347566912, 4831146028, 5366474338, 5958866622, 6614191540, 7338868658, 8139979685, 9025269567, 10003273541, 11083324319, 12275697614, 13591625989, 15043466494]
set_option maxRecDepth 4096 in
theorem row71_ok : table 140 71 = row71 := by
  apply rowCheck_proves row70_ok.symm (by decide +kernel)
  decide +kernel
def row72 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185688, 7089498, 8118260, 9289084, 10619851, 12132145, 13848620, 15796431, 18004260, 20506158, 23338330, 26543465, 30167085, 34262589, 38887165, 44107425, 49995010, 56632961, 64110762, 72531720, 82007463, 92666214, 104646911, 118108541, 133223592, 150188840, 169218143, 190554550, 214462666, 241242354, 271220321, 304765894, 342281889, 384222373, 431083116, 483421688, 541847107, 607042976, 679756418, 760824186, 851161320, 951790774, 1063831386, 1188531922, 1327258575, 1481533508, 1653022472, 1843578613, 2055229831, 2290229167, 2551042270, 2840404586, 3161309849, 3517075258, 3911330706, 4348093735, 4831760182, 5367189558, 5959698442, 6615158007, 7339990163, 8141279841, 9026775066, 10005015171, 11085336877, 12278021134, 13594305678, 15046554229]
set_option maxRecDepth 4096 in
theorem row72_ok : table 140 72 = row72 := by
  apply rowCheck_proves row71_ok.symm (by decide +kernel)
  decide +kernel
def row73 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089499, 8118262, 9289087, 10619856, 12132152, 13848631, 15796446, 18004282, 20506188, 23338372, 26543521, 30167162, 34262690, 38887300, 44107601, 49995241, 56633258, 64111147, 72532210, 82008090, 92667006, 104647913, 118109796, 133225167, 150190798, 169220579, 190557560, 214466384, 241246919, 271225925, 304772736, 342290238, 384232516, 431095426, 483436571, 541865084, 607064613, 679782433, 760855371, 851198658, 951835357, 1063884560, 1188595183, 1327333750, 1481622642, 1653128030, 1843703367, 2055377104, 2290402692, 2551246496, 2840644529, 3161591438, 3517405189, 3911716861, 4348545011, 4832287005, 5367803712, 5960413662, 6615989827, 7340956630, 8142401346, 9028075222, 10006520670, 11087078507, 12280033692, 13596629198, 15049233918]
set_option maxRecDepth 4096 in
theorem row73_ok : table 140 73 = row73 := by
  apply rowCheck_proves row72_ok.symm (by decide +kernel)
  decide +kernel
def row74 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118263, 9289089, 10619859, 12132157, 13848638, 15796457, 18004297, 20506210, 23338402, 26543563, 30167218, 34262767, 38887401, 44107736, 49995417, 56633489, 64111444, 72532595, 82008580, 92667633, 104648705, 118110798, 133226422, 150192373, 169222537, 190559996, 214469394, 241250637, 271230490, 304778340, 342297080, 384240865, 431105569, 483448881, 541879967, 607082590, 679804070, 760881386, 851229843, 951872695, 1063929143, 1188648357, 1327397011, 1481697817, 1653217164, 1843808925, 2055501858, 2290549965, 2551420021, 2840848755, 3161831381, 3517686778, 3912046792, 4348931166, 4832738281, 5368330535, 5961027816, 6616705047, 7341788450, 8143367813, 9029196727, 10007820826, 11088584006, 12281775322, 13598641756, 15051557438]
set_option maxRecDepth 4096 in
theorem row74_ok : table 140 74 = row74 := by
  apply rowCheck_proves row73_ok.symm (by decide +kernel)
  decide +kernel
def row75 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289090, 10619861, 12132160, 13848643, 15796464, 18004308, 20506225, 23338424, 26543593, 30167260, 34262823, 38887478, 44107837, 49995552, 56633665, 64111675, 72532892, 82008965, 92668123, 104649332, 118111590, 133227424, 150193628, 169224112, 190561954, 214471830, 241253647, 271234208, 304782905, 342302684, 384247707, 431113918, 483459024, 541892277, 607097473, 679822047, 760903023, 851255858, 951903880, 1063966481, 1188692940, 1327450185, 1481761078, 1653292339, 1843898059, 2055607416, 2290674719, 2551567294, 2841022280, 3162035607, 3517926721, 3912328381, 4349261097, 4833124436, 5368781811, 5961554639, 6617319201, 7342503670, 8144199633, 9030163194, 10008942331, 11089884162, 12283280821, 13600383386, 15053569996]
set_option maxRecDepth 4096 in
theorem row75_ok : table 140 75 = row75 := by
  apply rowCheck_proves row74_ok.symm (by decide +kernel)
  decide +kernel
def row76 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619862, 12132162, 13848646, 15796469, 18004315, 20506236, 23338439, 26543615, 30167290, 34262865, 38887534, 44107914, 49995653, 56633800, 64111851, 72533123, 82009262, 92668508, 104649822, 118112217, 133228216, 150194630, 169225367, 190563529, 214473788, 241256083, 271237218, 304786623, 342307249, 384253311, 431120760, 483467373, 541902420, 607109783, 679836930, 760921000, 851277495, 951929895, 1063997666, 1188730278, 1327494768, 1481814252, 1653355600, 1843973234, 2055696550, 2290780277, 2551692048, 2841169553, 3162209132, 3518130947, 3912568324, 4349542686, 4833454367, 5369167966, 5962005915, 6617846024, 7343117824, 8144914853, 9030995014, 10009908798, 11091005667, 12284580977, 13601888885, 15055311626]
set_option maxRecDepth 4096 in
theorem row76_ok : table 140 76 = row76 := by
  apply rowCheck_proves row75_ok.symm (by decide +kernel)
  decide +kernel
def row77 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132163, 13848648, 15796472, 18004320, 20506243, 23338450, 26543630, 30167312, 34262895, 38887576, 44107970, 49995730, 56633901, 64111986, 72533299, 82009493, 92668805, 104650207, 118112707, 133228843, 150195422, 169226369, 190564784, 214475363, 241258041, 271239654, 304789633, 342310967, 384257876, 431126364, 483474215, 541910769, 607119926, 679849240, 760935883, 851295472, 951951532, 1064023681, 1188761463, 1327532106, 1481858835, 1653408774, 1844036495, 2055771725, 2290869411, 2551797606, 2841294307, 3162356405, 3518304472, 3912772550, 4349782629, 4833735956, 5369497897, 5962392070, 6618297300, 7343644647, 8145529007, 9031710234, 10010740618, 11091972134, 12285702482, 13603189041, 15056817125]
set_option maxRecDepth 4096 in
theorem row77_ok : table 140 77 = row77 := by
  apply rowCheck_proves row76_ok.symm (by decide +kernel)
  decide +kernel
def row78 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848649, 15796474, 18004323, 20506248, 23338457, 26543641, 30167327, 34262917, 38887606, 44108012, 49995786, 56633978, 64112087, 72533434, 82009669, 92669036, 104650504, 118113092, 133229333, 150196049, 169227161, 190565786, 214476618, 241259616, 271241612, 304792069, 342313977, 384261594, 431130929, 483479819, 541917611, 607128275, 679859383, 760948193, 851310355, 951969509, 1064045318, 1188787478, 1327563291, 1481896173, 1653453357, 1844089669, 2055834986, 2290944586, 2551886740, 2841399865, 3162481159, 3518451745, 3912946075, 4349986855, 4833975899, 5369779486, 5962722001, 6618683455, 7344095923, 8146055830, 9032324388, 10011455838, 11092803954, 12286668949, 13604310546, 15058117281]
set_option maxRecDepth 4096 in
theorem row78_ok : table 140 78 = row78 := by
  apply rowCheck_proves row77_ok.symm (by decide +kernel)
  decide +kernel
def row79 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796475, 18004325, 20506251, 23338462, 26543648, 30167338, 34262932, 38887628, 44108042, 49995828, 56634034, 64112164, 72533535, 82009804, 92669212, 104650735, 118113389, 133229718, 150196539, 169227788, 190566578, 214477620, 241260871, 271243187, 304794027, 342316413, 384264604, 431134647, 483484384, 541923215, 607135117, 679867732, 760958336, 851322665, 951984392, 1064063295, 1188809115, 1327589306, 1481927358, 1653490695, 1844134252, 2055888160, 2291007847, 2551961915, 2841488999, 3162586717, 3518576499, 3913093348, 4350160380, 4834180125, 5370019429, 5963003590, 6619013386, 7344482078, 8146507106, 9032851211, 10012069992, 11093519174, 12287500769, 13605277013, 15059238786]
set_option maxRecDepth 4096 in
theorem row79_ok : table 140 79 = row79 := by
  apply rowCheck_proves row78_ok.symm (by decide +kernel)
  decide +kernel
def row80 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004326, 20506253, 23338465, 26543653, 30167345, 34262943, 38887643, 44108064, 49995858, 56634076, 64112220, 72533612, 82009905, 92669347, 104650911, 118113620, 133230015, 150196924, 169228278, 190567205, 214478412, 241261873, 271244442, 304795602, 342318371, 384267040, 431137657, 483488102, 541927780, 607140721, 679874574, 760966685, 851332808, 951996702, 1064078178, 1188827092, 1327610943, 1481953373, 1653521880, 1844171590, 2055932743, 2291061021, 2552025176, 2841564174, 3162675851, 3518682057, 3913218102, 4350307653, 4834353650, 5370223655, 5963243533, 6619294975, 7344812009, 8146893261, 9033302487, 10012596815, 11094133328, 12288215989, 13606108833, 15060205253]
set_option maxRecDepth 4096 in
theorem row80_ok : table 140 80 = row80 := by
  apply rowCheck_proves row79_ok.symm (by decide +kernel)
  decide +kernel
def row81 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506254, 23338467, 26543656, 30167350, 34262950, 38887654, 44108079, 49995880, 56634106, 64112262, 72533668, 82009982, 92669448, 104651046, 118113796, 133230246, 150197221, 169228663, 190567695, 214479039, 241262665, 271245444, 304796857, 342319946, 384268998, 431140093, 483491112, 541931498, 607145286, 679880178, 760973527, 851341157, 952006845, 1064090488, 1188841975, 1327628920, 1481975010, 1653547895, 1844202775, 2055970081, 2291105604, 2552078350, 2841627435, 3162751026, 3518771191, 3913323660, 4350432407, 4834500923, 5370397180, 5963447759, 6619534918, 7345093598, 8147223192, 9033688642, 10013048091, 11094660151, 12288830143, 13606824053, 15061037073]
set_option maxRecDepth 4096 in
theorem row81_ok : table 140 81 = row81 := by
  apply rowCheck_proves row80_ok.symm (by decide +kernel)
  decide +kernel
def row82 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338468, 26543658, 30167353, 34262955, 38887661, 44108090, 49995895, 56634128, 64112292, 72533710, 82010038, 92669525, 104651147, 118113931, 133230422, 150197452, 169228960, 190568080, 214479529, 241263292, 271246236, 304797859, 342321201, 384270573, 431142051, 483493548, 541934508, 607149004, 679884743, 760979131, 851347999, 952015194, 1064100631, 1188854285, 1327643803, 1481992987, 1653569532, 1844228790, 2056001266, 2291142942, 2552122933, 2841680609, 3162814287, 3518846366, 3913412794, 4350537965, 4834625677, 5370544453, 5963621284, 6619739144, 7345333541, 8147504781, 9034018573, 10013434246, 11095111427, 12289356966, 13607438207, 15061752293]
set_option maxRecDepth 4096 in
theorem row82_ok : table 140 82 = row82 := by
  apply rowCheck_proves row81_ok.symm (by decide +kernel)
  decide +kernel
def row83 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543659, 30167355, 34262958, 38887666, 44108097, 49995906, 56634143, 64112314, 72533740, 82010080, 92669581, 104651224, 118114032, 133230557, 150197628, 169229191, 190568377, 214479914, 241263782, 271246863, 304798651, 342322203, 384271828, 431143626, 483495506, 541936944, 607152014, 679888461, 760983696, 851353603, 952022036, 1064108980, 1188864428, 1327656113, 1482007870, 1653587509, 1844250427, 2056027281, 2291174127, 2552160271, 2841725192, 3162867461, 3518909627, 3913487969, 4350627099, 4834731235, 5370669207, 5963768557, 6619912669, 7345537767, 8147744724, 9034300162, 10013764177, 11095497582, 12289808242, 13607965030, 15062366447]
set_option maxRecDepth 4096 in
theorem row83_ok : table 140 83 = row83 := by
  apply rowCheck_proves row82_ok.symm (by decide +kernel)
  decide +kernel
def row84 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167356, 34262960, 38887669, 44108102, 49995913, 56634154, 64112329, 72533762, 82010110, 92669623, 104651280, 118114109, 133230658, 150197763, 169229367, 190568608, 214480211, 241264167, 271247353, 304799278, 342322995, 384272830, 431144881, 483497081, 541938902, 607154450, 679891471, 760987414, 851358168, 952027640, 1064115822, 1188872777, 1327666256, 1482020180, 1653602392, 1844268404, 2056048918, 2291200142, 2552191456, 2841762530, 3162912044, 3518962801, 3913551230, 4350702274, 4834820369, 5370774765, 5963893311, 6620059942, 7345711292, 8147948950, 9034540105, 10014045766, 11095827513, 12290194397, 13608416306, 15062893270]
set_option maxRecDepth 4096 in
theorem row84_ok : table 140 84 = row84 := by
  apply rowCheck_proves row83_ok.symm (by decide +kernel)
  decide +kernel
def row85 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262961, 38887671, 44108105, 49995918, 56634161, 64112340, 72533777, 82010132, 92669653, 104651322, 118114165, 133230735, 150197864, 169229502, 190568784, 214480442, 241264464, 271247738, 304799768, 342323622, 384273622, 431145883, 483498336, 541940477, 607156408, 679893907, 760990424, 851361886, 952032205, 1064121426, 1188879619, 1327674605, 1482030323, 1653614702, 1844283287, 2056066895, 2291221779, 2552217471, 2841793715, 3162949382, 3519007384, 3913604404, 4350765535, 4834895544, 5370863899, 5963998869, 6620184696, 7345858565, 8148122475, 9034744331, 10014285709, 11096109102, 12290524328, 13608802461, 15063344546]
set_option maxRecDepth 4096 in
theorem row85_ok : table 140 85 = row85 := by
  apply rowCheck_proves row84_ok.symm (by decide +kernel)
  decide +kernel
def row86 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887672, 44108107, 49995921, 56634166, 64112347, 72533788, 82010147, 92669675, 104651352, 118114207, 133230791, 150197941, 169229603, 190568919, 214480618, 241264695, 271248035, 304800153, 342324112, 384274249, 431146675, 483499338, 541941732, 607157983, 679895865, 760992860, 851364896, 952035923, 1064125991, 1188885223, 1327681447, 1482038672, 1653624845, 1844295597, 2056081778, 2291239756, 2552239108, 2841819730, 3162980567, 3519044722, 3913648987, 4350818709, 4834958805, 5370939074, 5964088003, 6620290254, 7345983319, 8148269748, 9034917856, 10014489935, 11096349045, 12290805917, 13609132392, 15063730701]
set_option maxRecDepth 4096 in
theorem row86_ok : table 140 86 = row86 := by
  apply rowCheck_proves row85_ok.symm (by decide +kernel)
  decide +kernel
def row87 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108108, 49995923, 56634169, 64112352, 72533795, 82010158, 92669690, 104651374, 118114237, 133230833, 150197997, 169229680, 190569020, 214480753, 241264871, 271248266, 304800450, 342324497, 384274739, 431147302, 483500130, 541942734, 607159238, 679897440, 760994818, 851367332, 952038933, 1064129709, 1188889788, 1327687051, 1482045514, 1653633194, 1844305740, 2056094088, 2291254639, 2552257085, 2841841367, 3163006582, 3519075907, 3913686325, 4350863292, 4835011979, 5371002335, 5964163178, 6620379388, 7346088877, 8148394502, 9035065129, 10014663460, 11096553271, 12291045860, 13609413981, 15064060632]
set_option maxRecDepth 4096 in
theorem row87_ok : table 140 87 = row87 := by
  apply rowCheck_proves row86_ok.symm (by decide +kernel)
  decide +kernel
def row88 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995924, 56634171, 64112355, 72533800, 82010165, 92669701, 104651389, 118114259, 133230863, 150198039, 169229736, 190569097, 214480854, 241265006, 271248442, 304800681, 342324794, 384275124, 431147792, 483500757, 541943526, 607160240, 679898695, 760996393, 851369290, 952041369, 1064132719, 1188893506, 1327691616, 1482051118, 1653640036, 1844314089, 2056104231, 2291266949, 2552271968, 2841859344, 3163028219, 3519101922, 3913717510, 4350900630, 4835056562, 5371055509, 5964226439, 6620454563, 7346178011, 8148500060, 9035189883, 10014810733, 11096726796, 12291250086, 13609653924, 15064342221]
set_option maxRecDepth 4096 in
theorem row88_ok : table 140 88 = row88 := by
  apply rowCheck_proves row87_ok.symm (by decide +kernel)
  decide +kernel
def row89 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634172, 64112357, 72533803, 82010170, 92669708, 104651400, 118114274, 133230885, 150198069, 169229778, 190569153, 214480931, 241265107, 271248577, 304800857, 342325025, 384275421, 431148177, 483501247, 541944153, 607161032, 679899697, 760997648, 851370865, 952043327, 1064135155, 1188896516, 1327695334, 1482055683, 1653645640, 1844320931, 2056112580, 2291277092, 2552284278, 2841874227, 3163046196, 3519123559, 3913743525, 4350931815, 4835093900, 5371100092, 5964279613, 6620517824, 7346253186, 8148589194, 9035295441, 10014935487, 11096874069, 12291423611, 13609858150, 15064582164]
set_option maxRecDepth 4096 in
theorem row89_ok : table 140 89 = row89 := by
  apply rowCheck_proves row88_ok.symm (by decide +kernel)
  decide +kernel
def row90 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112358, 72533805, 82010173, 92669713, 104651407, 118114285, 133230900, 150198091, 169229808, 190569195, 214480987, 241265184, 271248678, 304800992, 342325201, 384275652, 431148474, 483501632, 541944643, 607161659, 679900489, 760998650, 851372120, 952044902, 1064137113, 1188898952, 1327698344, 1482059401, 1653650205, 1844326535, 2056119422, 2291285441, 2552294421, 2841886537, 3163061079, 3519141536, 3913765162, 4350957830, 4835125085, 5371137430, 5964324196, 6620570998, 7346316447, 8148664369, 9035384575, 10015041045, 11096998823, 12291570884, 13610031675, 15064786390]
set_option maxRecDepth 4096 in
theorem row90_ok : table 140 90 = row90 := by
  apply rowCheck_proves row89_ok.symm (by decide +kernel)
  decide +kernel
def row91 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533806, 82010175, 92669716, 104651412, 118114292, 133230911, 150198106, 169229830, 190569225, 214481029, 241265240, 271248755, 304801093, 342325336, 384275828, 431148705, 483501929, 541945028, 607162149, 679901116, 760999442, 851373122, 952046157, 1064138688, 1188900910, 1327700780, 1482062411, 1653653923, 1844331100, 2056125026, 2291292283, 2552302770, 2841896680, 3163073389, 3519156419, 3913783139, 4350979467, 4835151100, 5371168615, 5964361534, 6620615581, 7346369621, 8148727630, 9035459750, 10015130179, 11097104381, 12291695638, 13610178948, 15064959915]
set_option maxRecDepth 4096 in
theorem row91_ok : table 140 91 = row91 := by
  apply rowCheck_proves row90_ok.symm (by decide +kernel)
  decide +kernel
def row92 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010176, 92669718, 104651415, 118114297, 133230918, 150198117, 169229845, 190569247, 214481059, 241265282, 271248811, 304801170, 342325437, 384275963, 431148881, 483502160, 541945325, 607162534, 679901606, 761000069, 851373914, 952047159, 1064139943, 1188902485, 1327702738, 1482064847, 1653656933, 1844334818, 2056129591, 2291297887, 2552309612, 2841905029, 3163083532, 3519168729, 3913798022, 4350997444, 4835172737, 5371194630, 5964392719, 6620652919, 7346414204, 8148780804, 9035523011, 10015205354, 11097193515, 12291801196, 13610303702, 15065107188]
set_option maxRecDepth 4096 in
theorem row92_ok : table 140 92 = row92 := by
  apply rowCheck_proves row91_ok.symm (by decide +kernel)
  decide +kernel
def row93 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669719, 104651417, 118114300, 133230923, 150198124, 169229856, 190569262, 214481081, 241265312, 271248853, 304801226, 342325514, 384276064, 431149016, 483502336, 541945556, 607162831, 679901991, 761000559, 851374541, 952047951, 1064140945, 1188903740, 1327704313, 1482066805, 1653659369, 1844337828, 2056133309, 2291302452, 2552315216, 2841911871, 3163091881, 3519178872, 3913810332, 4351012327, 4835190714, 5371216267, 5964418734, 6620684104, 7346451542, 8148825387, 9035576185, 10015268615, 11097268690, 12291890330, 13610409260, 15065231942]
set_option maxRecDepth 4096 in
theorem row93_ok : table 140 93 = row93 := by
  apply rowCheck_proves row92_ok.symm (by decide +kernel)
  decide +kernel
def row94 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651418, 118114302, 133230926, 150198129, 169229863, 190569273, 214481096, 241265334, 271248883, 304801268, 342325570, 384276141, 431149117, 483502471, 541945732, 607163062, 679902288, 761000944, 851375031, 952048578, 1064141737, 1188904742, 1327705568, 1482068380, 1653661327, 1844340264, 2056136319, 2291306170, 2552319781, 2841917475, 3163098723, 3519187221, 3913820475, 4351024637, 4835205597, 5371234244, 5964440371, 6620710119, 7346482727, 8148862725, 9035620768, 10015321789, 11097331951, 12291965505, 13610498394, 15065337500]
set_option maxRecDepth 4096 in
theorem row94_ok : table 140 94 = row94 := by
  apply rowCheck_proves row93_ok.symm (by decide +kernel)
  decide +kernel
def row95 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114303, 133230928, 150198132, 169229868, 190569280, 214481107, 241265349, 271248905, 304801298, 342325612, 384276197, 431149194, 483502572, 541945867, 607163238, 679902519, 761001241, 851375416, 952049068, 1064142364, 1188905534, 1327706570, 1482069635, 1653662902, 1844342222, 2056138755, 2291309180, 2552323499, 2841922040, 3163104327, 3519194063, 3913828824, 4351034780, 4835217907, 5371249127, 5964458348, 6620731756, 7346508742, 8148893910, 9035658106, 10015366372, 11097385125, 12292028766, 13610573569, 15065426634]
set_option maxRecDepth 4096 in
theorem row95_ok : table 140 95 = row95 := by
  apply rowCheck_proves row94_ok.symm (by decide +kernel)
  decide +kernel
def row96 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230929, 150198134, 169229871, 190569285, 214481114, 241265360, 271248920, 304801320, 342325642, 384276239, 431149250, 483502649, 541945968, 607163373, 679902695, 761001472, 851375713, 952049453, 1064142854, 1188906161, 1327707362, 1482070637, 1653664157, 1844343797, 2056140713, 2291311616, 2552326509, 2841925758, 3163108892, 3519199667, 3913835666, 4351043129, 4835228050, 5371261437, 5964473231, 6620749733, 7346530379, 8148919925, 9035689291, 10015403710, 11097429708, 12292081940, 13610636830, 15065501809]
set_option maxRecDepth 4096 in
theorem row96_ok : table 140 96 = row96 := by
  apply rowCheck_proves row95_ok.symm (by decide +kernel)
  decide +kernel
def row97 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198135, 169229873, 190569288, 214481119, 241265367, 271248931, 304801335, 342325664, 384276269, 431149292, 483502705, 541946045, 607163474, 679902830, 761001648, 851375944, 952049750, 1064143239, 1188906651, 1327707989, 1482071429, 1653665159, 1844345052, 2056142288, 2291313574, 2552328945, 2841928768, 3163112610, 3519204232, 3913841270, 4351049971, 4835236399, 5371271580, 5964485541, 6620764616, 7346548356, 8148941562, 9035715306, 10015434895, 11097467046, 12292126523, 13610690004, 15065565070]
set_option maxRecDepth 4096 in
theorem row97_ok : table 140 97 = row97 := by
  apply rowCheck_proves row96_ok.symm (by decide +kernel)
  decide +kernel
def row98 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229874, 190569290, 214481122, 241265372, 271248938, 304801346, 342325679, 384276291, 431149322, 483502747, 541946101, 607163551, 679902931, 761001783, 851376120, 952049981, 1064143536, 1188907036, 1327708479, 1482072056, 1653665951, 1844346054, 2056143543, 2291315149, 2552330903, 2841931204, 3163115620, 3519207950, 3913845835, 4351055575, 4835243241, 5371279929, 5964495684, 6620776926, 7346563239, 8148959539, 9035736943, 10015460910, 11097498231, 12292163861, 13610734587, 15065618244]
set_option maxRecDepth 4096 in
theorem row98_ok : table 140 98 = row98 := by
  apply rowCheck_proves row97_ok.symm (by decide +kernel)
  decide +kernel
def row99 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569291, 214481124, 241265375, 271248943, 304801353, 342325690, 384276306, 431149344, 483502777, 541946143, 607163607, 679903008, 761001884, 851376255, 952050157, 1064143767, 1188907333, 1327708864, 1482072546, 1653666578, 1844346846, 2056144545, 2291316404, 2552332478, 2841933162, 3163118056, 3519210960, 3913849553, 4351060140, 4835248845, 5371286771, 5964504033, 6620787069, 7346575549, 8148974422, 9035754920, 10015482547, 11097524246, 12292195046, 13610771925, 15065662827]
set_option maxRecDepth 4096 in
theorem row99_ok : table 140 99 = row99 := by
  apply rowCheck_proves row98_ok.symm (by decide +kernel)
  decide +kernel
def row100 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481125, 241265377, 271248946, 304801358, 342325697, 384276317, 431149359, 483502799, 541946173, 607163649, 679903064, 761001961, 851376356, 952050292, 1064143943, 1188907564, 1327709161, 1482072931, 1653667068, 1844347473, 2056145337, 2291317406, 2552333733, 2841934737, 3163120014, 3519213396, 3913852563, 4351063858, 4835253410, 5371292375, 5964510875, 6620795418, 7346585692, 8148986732, 9035769803, 10015500524, 11097545883, 12292221061, 13610803110, 15065700165]
set_option maxRecDepth 4096 in
theorem row100_ok : table 140 100 = row100 := by
  apply rowCheck_proves row99_ok.symm (by decide +kernel)
  decide +kernel
def row101 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265378, 271248948, 304801361, 342325702, 384276324, 431149370, 483502814, 541946195, 607163679, 679903106, 761002017, 851376433, 952050393, 1064144078, 1188907740, 1327709392, 1482073228, 1653667453, 1844347963, 2056145964, 2291318198, 2552334735, 2841935992, 3163121589, 3519215354, 3913854999, 4351066868, 4835257128, 5371296940, 5964516479, 6620802260, 7346594041, 8148996875, 9035782113, 10015515407, 11097563860, 12292242698, 13610829125, 15065731350]
set_option maxRecDepth 4096 in
theorem row101_ok : table 140 101 = row101 := by
  apply rowCheck_proves row100_ok.symm (by decide +kernel)
  decide +kernel
def row102 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248949, 304801363, 342325705, 384276329, 431149377, 483502825, 541946210, 607163701, 679903136, 761002059, 851376489, 952050470, 1064144179, 1188907875, 1327709568, 1482073459, 1653667750, 1844348348, 2056146454, 2291318825, 2552335527, 2841936994, 3163122844, 3519216929, 3913856957, 4351069304, 4835260138, 5371300658, 5964521044, 6620807864, 7346600883, 8149005224, 9035792256, 10015527717, 11097578743, 12292260675, 13610850762, 15065757365]
set_option maxRecDepth 4096 in
theorem row102_ok : table 140 102 = row102 := by
  apply rowCheck_proves row101_ok.symm (by decide +kernel)
  decide +kernel
def row103 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801364, 342325707, 384276332, 431149382, 483502832, 541946221, 607163716, 679903158, 761002089, 851376531, 952050526, 1064144256, 1188907976, 1327709703, 1482073635, 1653667981, 1844348645, 2056146839, 2291319315, 2552336154, 2841937786, 3163123846, 3519218184, 3913858532, 4351071262, 4835262574, 5371303668, 5964524762, 6620812429, 7346606487, 8149012066, 9035800605, 10015537860, 11097591053, 12292275558, 13610868739, 15065779002]
set_option maxRecDepth 4096 in
theorem row103_ok : table 140 103 = row103 := by
  apply rowCheck_proves row102_ok.symm (by decide +kernel)
  decide +kernel
def row104 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325708, 384276334, 431149385, 483502837, 541946228, 607163727, 679903173, 761002111, 851376561, 952050568, 1064144312, 1188908053, 1327709804, 1482073770, 1653668157, 1844348876, 2056147136, 2291319700, 2552336644, 2841938413, 3163124638, 3519219186, 3913859787, 4351072837, 4835264532, 5371306104, 5964527772, 6620816147, 7346611052, 8149017670, 9035807447, 10015546209, 11097601196, 12292287868, 13610883622, 15065796979]
set_option maxRecDepth 4096 in
theorem row104_ok : table 140 104 = row104 := by
  apply rowCheck_proves row103_ok.symm (by decide +kernel)
  decide +kernel
def row105 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276335, 431149387, 483502840, 541946233, 607163734, 679903184, 761002126, 851376583, 952050598, 1064144354, 1188908109, 1327709881, 1482073871, 1653668292, 1844349052, 2056147367, 2291319997, 2552337029, 2841938903, 3163125265, 3519219978, 3913860789, 4351074092, 4835266107, 5371308062, 5964530208, 6620819157, 7346614770, 8149022235, 9035813051, 10015553051, 11097609545, 12292298011, 13610895932, 15065811862]
set_option maxRecDepth 4096 in
theorem row105_ok : table 140 105 = row105 := by
  apply rowCheck_proves row104_ok.symm (by decide +kernel)
  decide +kernel
def row106 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149388, 483502842, 541946236, 607163739, 679903191, 761002137, 851376598, 952050620, 1064144384, 1188908151, 1327709937, 1482073948, 1653668393, 1844349187, 2056147543, 2291320228, 2552337326, 2841939288, 3163125755, 3519220605, 3913861581, 4351075094, 4835267362, 5371309637, 5964532166, 6620821593, 7346617780, 8149025953, 9035817616, 10015558655, 11097616387, 12292306360, 13610906075, 15065824172]
set_option maxRecDepth 4096 in
theorem row106_ok : table 140 106 = row106 := by
  apply rowCheck_proves row105_ok.symm (by decide +kernel)
  decide +kernel
def row107 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389, 483502843, 541946238, 607163742, 679903196, 761002144, 851376609, 952050635, 1064144406, 1188908181, 1327709979, 1482074004, 1653668470, 1844349288, 2056147678, 2291320404, 2552337557, 2841939585, 3163126140, 3519221095, 3913862208, 4351075886, 4835268364, 5371310892, 5964533741, 6620823551, 7346620216, 8149028963, 9035821334, 10015563220, 11097621991, 12292313202, 13610914424, 15065834315]
set_option maxRecDepth 4096 in
theorem row107_ok : table 140 107 = row107 := by
  apply rowCheck_proves row106_ok.symm (by decide +kernel)
  decide +kernel
def row108 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389, 483502844, 541946239, 607163744, 679903199, 761002149, 851376616, 952050646, 1064144421, 1188908203, 1327710009, 1482074046, 1653668526, 1844349365, 2056147779, 2291320539, 2552337733, 2841939816, 3163126437, 3519221480, 3913862698, 4351076513, 4835269156, 5371311894, 5964534996, 6620825126, 7346622174, 8149031399, 9035824344, 10015566938, 11097626556, 12292318806, 13610921266, 15065842664]
set_option maxRecDepth 4096 in
theorem row108_ok : table 140 108 = row108 := by
  apply rowCheck_proves row107_ok.symm (by decide +kernel)
  decide +kernel
def row109 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389, 483502844, 541946240, 607163745, 679903201, 761002152, 851376621, 952050653, 1064144432, 1188908218, 1327710031, 1482074076, 1653668568, 1844349421, 2056147856, 2291320640, 2552337868, 2841939992, 3163126668, 3519221777, 3913863083, 4351077003, 4835269783, 5371312686, 5964535998, 6620826381, 7346623749, 8149033357, 9035826780, 10015569948, 11097630274, 12292323371, 13610926870, 15065849506]
set_option maxRecDepth 4096 in
theorem row109_ok : table 140 109 = row109 := by
  apply rowCheck_proves row108_ok.symm (by decide +kernel)
  decide +kernel
def row110 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389, 483502844, 541946240, 607163746, 679903202, 761002154, 851376624, 952050658, 1064144439, 1188908229, 1327710046, 1482074098, 1653668598, 1844349463, 2056147912, 2291320717, 2552337969, 2841940127, 3163126844, 3519222008, 3913863380, 4351077388, 4835270273, 5371313313, 5964536790, 6620827383, 7346625004, 8149034932, 9035828738, 10015572384, 11097633284, 12292327089, 13610931435, 15065855110]
set_option maxRecDepth 4096 in
theorem row110_ok : table 140 110 = row110 := by
  apply rowCheck_proves row109_ok.symm (by decide +kernel)
  decide +kernel
def row111 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389, 483502844, 541946240, 607163746, 679903203, 761002155, 851376626, 952050661, 1064144444, 1188908236, 1327710057, 1482074113, 1653668620, 1844349493, 2056147954, 2291320773, 2552338046, 2841940228, 3163126979, 3519222184, 3913863611, 4351077685, 4835270658, 5371313803, 5964537417, 6620828175, 7346626006, 8149036187, 9035830313, 10015574342, 11097635720, 12292330099, 13610935153, 15065859675]
set_option maxRecDepth 4096 in
theorem row111_ok : table 140 111 = row111 := by
  apply rowCheck_proves row110_ok.symm (by decide +kernel)
  decide +kernel
def row112 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389, 483502844, 541946240, 607163746, 679903203, 761002156, 851376627, 952050663, 1064144447, 1188908241, 1327710064, 1482074124, 1653668635, 1844349515, 2056147984, 2291320815, 2552338102, 2841940305, 3163127080, 3519222319, 3913863787, 4351077916, 4835270955, 5371314188, 5964537907, 6620828802, 7346626798, 8149037189, 9035831568, 10015575917, 11097637678, 12292332535, 13610938163, 15065863393]
set_option maxRecDepth 4096 in
theorem row112_ok : table 140 112 = row112 := by
  apply rowCheck_proves row111_ok.symm (by decide +kernel)
  decide +kernel
def row113 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389, 483502844, 541946240, 607163746, 679903203, 761002156, 851376628, 952050664, 1064144449, 1188908244, 1327710069, 1482074131, 1653668646, 1844349530, 2056148006, 2291320845, 2552338144, 2841940361, 3163127157, 3519222420, 3913863922, 4351078092, 4835271186, 5371314485, 5964538292, 6620829292, 7346627425, 8149037981, 9035832570, 10015577172, 11097639253, 12292334493, 13610940599, 15065866403]
set_option maxRecDepth 4096 in
theorem row113_ok : table 140 113 = row113 := by
  apply rowCheck_proves row112_ok.symm (by decide +kernel)
  decide +kernel
def row114 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389, 483502844, 541946240, 607163746, 679903203, 761002156, 851376628, 952050665, 1064144450, 1188908246, 1327710072, 1482074136, 1653668653, 1844349541, 2056148021, 2291320867, 2552338174, 2841940403, 3163127213, 3519222497, 3913864023, 4351078227, 4835271362, 5371314716, 5964538589, 6620829677, 7346627915, 8149038608, 9035833362, 10015578174, 11097640508, 12292336068, 13610942557, 15065868839]
set_option maxRecDepth 4096 in
theorem row114_ok : table 140 114 = row114 := by
  apply rowCheck_proves row113_ok.symm (by decide +kernel)
  decide +kernel
def row115 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389, 483502844, 541946240, 607163746, 679903203, 761002156, 851376628, 952050665, 1064144451, 1188908247, 1327710074, 1482074139, 1653668658, 1844349548, 2056148032, 2291320882, 2552338196, 2841940433, 3163127255, 3519222553, 3913864100, 4351078328, 4835271497, 5371314892, 5964538820, 6620829974, 7346628300, 8149039098, 9035833989, 10015578966, 11097641510, 12292337323, 13610944132, 15065870797]
set_option maxRecDepth 4096 in
theorem row115_ok : table 140 115 = row115 := by
  apply rowCheck_proves row114_ok.symm (by decide +kernel)
  decide +kernel
def row116 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389, 483502844, 541946240, 607163746, 679903203, 761002156, 851376628, 952050665, 1064144451, 1188908248, 1327710075, 1482074141, 1653668661, 1844349553, 2056148039, 2291320893, 2552338211, 2841940455, 3163127285, 3519222595, 3913864156, 4351078405, 4835271598, 5371315027, 5964538996, 6620830205, 7346628597, 8149039483, 9035834479, 10015579593, 11097642302, 12292338325, 13610945387, 15065872372]
set_option maxRecDepth 4096 in
theorem row116_ok : table 140 116 = row116 := by
  apply rowCheck_proves row115_ok.symm (by decide +kernel)
  decide +kernel
def row117 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389, 483502844, 541946240, 607163746, 679903203, 761002156, 851376628, 952050665, 1064144451, 1188908248, 1327710076, 1482074142, 1653668663, 1844349556, 2056148044, 2291320900, 2552338222, 2841940470, 3163127307, 3519222625, 3913864198, 4351078461, 4835271675, 5371315128, 5964539131, 6620830381, 7346628828, 8149039780, 9035834864, 10015580083, 11097642929, 12292339117, 13610946389, 15065873627]
set_option maxRecDepth 4096 in
theorem row117_ok : table 140 117 = row117 := by
  apply rowCheck_proves row116_ok.symm (by decide +kernel)
  decide +kernel
def row118 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389, 483502844, 541946240, 607163746, 679903203, 761002156, 851376628, 952050665, 1064144451, 1188908248, 1327710076, 1482074143, 1653668664, 1844349558, 2056148047, 2291320905, 2552338229, 2841940481, 3163127322, 3519222647, 3913864228, 4351078503, 4835271731, 5371315205, 5964539232, 6620830516, 7346629004, 8149040011, 9035835161, 10015580468, 11097643419, 12292339744, 13610947181, 15065874629]
set_option maxRecDepth 4096 in
theorem row118_ok : table 140 118 = row118 := by
  apply rowCheck_proves row117_ok.symm (by decide +kernel)
  decide +kernel
def row119 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389, 483502844, 541946240, 607163746, 679903203, 761002156, 851376628, 952050665, 1064144451, 1188908248, 1327710076, 1482074143, 1653668665, 1844349559, 2056148049, 2291320908, 2552338234, 2841940488, 3163127333, 3519222662, 3913864250, 4351078533, 4835271773, 5371315261, 5964539309, 6620830617, 7346629139, 8149040187, 9035835392, 10015580765, 11097643804, 12292340234, 13610947808, 15065875421]
set_option maxRecDepth 4096 in
theorem row119_ok : table 140 119 = row119 := by
  apply rowCheck_proves row118_ok.symm (by decide +kernel)
  decide +kernel
def row120 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389, 483502844, 541946240, 607163746, 679903203, 761002156, 851376628, 952050665, 1064144451, 1188908248, 1327710076, 1482074143, 1653668665, 1844349560, 2056148050, 2291320910, 2552338237, 2841940493, 3163127340, 3519222673, 3913864265, 4351078555, 4835271803, 5371315303, 5964539365, 6620830694, 7346629240, 8149040322, 9035835568, 10015580996, 11097644101, 12292340619, 13610948298, 15065876048]
set_option maxRecDepth 4096 in
theorem row120_ok : table 140 120 = row120 := by
  apply rowCheck_proves row119_ok.symm (by decide +kernel)
  decide +kernel
def row121 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389, 483502844, 541946240, 607163746, 679903203, 761002156, 851376628, 952050665, 1064144451, 1188908248, 1327710076, 1482074143, 1653668665, 1844349560, 2056148051, 2291320911, 2552338239, 2841940496, 3163127345, 3519222680, 3913864276, 4351078570, 4835271825, 5371315333, 5964539407, 6620830750, 7346629317, 8149040423, 9035835703, 10015581172, 11097644332, 12292340916, 13610948683, 15065876538]
set_option maxRecDepth 4096 in
theorem row121_ok : table 140 121 = row121 := by
  apply rowCheck_proves row120_ok.symm (by decide +kernel)
  decide +kernel
def row122 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389, 483502844, 541946240, 607163746, 679903203, 761002156, 851376628, 952050665, 1064144451, 1188908248, 1327710076, 1482074143, 1653668665, 1844349560, 2056148051, 2291320912, 2552338240, 2841940498, 3163127348, 3519222685, 3913864283, 4351078581, 4835271840, 5371315355, 5964539437, 6620830792, 7346629373, 8149040500, 9035835804, 10015581307, 11097644508, 12292341147, 13610948980, 15065876923]
set_option maxRecDepth 4096 in
theorem row122_ok : table 140 122 = row122 := by
  apply rowCheck_proves row121_ok.symm (by decide +kernel)
  decide +kernel
def row123 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389, 483502844, 541946240, 607163746, 679903203, 761002156, 851376628, 952050665, 1064144451, 1188908248, 1327710076, 1482074143, 1653668665, 1844349560, 2056148051, 2291320912, 2552338241, 2841940499, 3163127350, 3519222688, 3913864288, 4351078588, 4835271851, 5371315370, 5964539459, 6620830822, 7346629415, 8149040556, 9035835881, 10015581408, 11097644643, 12292341323, 13610949211, 15065877220]
set_option maxRecDepth 4096 in
theorem row123_ok : table 140 123 = row123 := by
  apply rowCheck_proves row122_ok.symm (by decide +kernel)
  decide +kernel
def row124 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389, 483502844, 541946240, 607163746, 679903203, 761002156, 851376628, 952050665, 1064144451, 1188908248, 1327710076, 1482074143, 1653668665, 1844349560, 2056148051, 2291320912, 2552338241, 2841940500, 3163127351, 3519222690, 3913864291, 4351078593, 4835271858, 5371315381, 5964539474, 6620830844, 7346629445, 8149040598, 9035835937, 10015581485, 11097644744, 12292341458, 13610949387, 15065877451]
set_option maxRecDepth 4096 in
theorem row124_ok : table 140 124 = row124 := by
  apply rowCheck_proves row123_ok.symm (by decide +kernel)
  decide +kernel
def row125 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389, 483502844, 541946240, 607163746, 679903203, 761002156, 851376628, 952050665, 1064144451, 1188908248, 1327710076, 1482074143, 1653668665, 1844349560, 2056148051, 2291320912, 2552338241, 2841940500, 3163127352, 3519222691, 3913864293, 4351078596, 4835271863, 5371315388, 5964539485, 6620830859, 7346629467, 8149040628, 9035835979, 10015581541, 11097644821, 12292341559, 13610949522, 15065877627]
set_option maxRecDepth 4096 in
theorem row125_ok : table 140 125 = row125 := by
  apply rowCheck_proves row124_ok.symm (by decide +kernel)
  decide +kernel
def row126 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389, 483502844, 541946240, 607163746, 679903203, 761002156, 851376628, 952050665, 1064144451, 1188908248, 1327710076, 1482074143, 1653668665, 1844349560, 2056148051, 2291320912, 2552338241, 2841940500, 3163127352, 3519222692, 3913864294, 4351078598, 4835271866, 5371315393, 5964539492, 6620830870, 7346629482, 8149040650, 9035836009, 10015581583, 11097644877, 12292341636, 13610949623, 15065877762]
set_option maxRecDepth 4096 in
theorem row126_ok : table 140 126 = row126 := by
  apply rowCheck_proves row125_ok.symm (by decide +kernel)
  decide +kernel
def row127 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389, 483502844, 541946240, 607163746, 679903203, 761002156, 851376628, 952050665, 1064144451, 1188908248, 1327710076, 1482074143, 1653668665, 1844349560, 2056148051, 2291320912, 2552338241, 2841940500, 3163127352, 3519222692, 3913864295, 4351078599, 4835271868, 5371315396, 5964539497, 6620830877, 7346629493, 8149040665, 9035836031, 10015581613, 11097644919, 12292341692, 13610949700, 15065877863]
set_option maxRecDepth 4096 in
theorem row127_ok : table 140 127 = row127 := by
  apply rowCheck_proves row126_ok.symm (by decide +kernel)
  decide +kernel
def row128 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389, 483502844, 541946240, 607163746, 679903203, 761002156, 851376628, 952050665, 1064144451, 1188908248, 1327710076, 1482074143, 1653668665, 1844349560, 2056148051, 2291320912, 2552338241, 2841940500, 3163127352, 3519222692, 3913864295, 4351078600, 4835271869, 5371315398, 5964539500, 6620830882, 7346629500, 8149040676, 9035836046, 10015581635, 11097644949, 12292341734, 13610949756, 15065877940]
set_option maxRecDepth 4096 in
theorem row128_ok : table 140 128 = row128 := by
  apply rowCheck_proves row127_ok.symm (by decide +kernel)
  decide +kernel
def row129 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389, 483502844, 541946240, 607163746, 679903203, 761002156, 851376628, 952050665, 1064144451, 1188908248, 1327710076, 1482074143, 1653668665, 1844349560, 2056148051, 2291320912, 2552338241, 2841940500, 3163127352, 3519222692, 3913864295, 4351078600, 4835271870, 5371315399, 5964539502, 6620830885, 7346629505, 8149040683, 9035836057, 10015581650, 11097644971, 12292341764, 13610949798, 15065877996]
set_option maxRecDepth 4096 in
theorem row129_ok : table 140 129 = row129 := by
  apply rowCheck_proves row128_ok.symm (by decide +kernel)
  decide +kernel
def row130 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389, 483502844, 541946240, 607163746, 679903203, 761002156, 851376628, 952050665, 1064144451, 1188908248, 1327710076, 1482074143, 1653668665, 1844349560, 2056148051, 2291320912, 2552338241, 2841940500, 3163127352, 3519222692, 3913864295, 4351078600, 4835271870, 5371315400, 5964539503, 6620830887, 7346629508, 8149040688, 9035836064, 10015581661, 11097644986, 12292341786, 13610949828, 15065878038]
set_option maxRecDepth 4096 in
theorem row130_ok : table 140 130 = row130 := by
  apply rowCheck_proves row129_ok.symm (by decide +kernel)
  decide +kernel
def row131 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389, 483502844, 541946240, 607163746, 679903203, 761002156, 851376628, 952050665, 1064144451, 1188908248, 1327710076, 1482074143, 1653668665, 1844349560, 2056148051, 2291320912, 2552338241, 2841940500, 3163127352, 3519222692, 3913864295, 4351078600, 4835271870, 5371315400, 5964539504, 6620830888, 7346629510, 8149040691, 9035836069, 10015581668, 11097644997, 12292341801, 13610949850, 15065878068]
set_option maxRecDepth 4096 in
theorem row131_ok : table 140 131 = row131 := by
  apply rowCheck_proves row130_ok.symm (by decide +kernel)
  decide +kernel
def row132 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389, 483502844, 541946240, 607163746, 679903203, 761002156, 851376628, 952050665, 1064144451, 1188908248, 1327710076, 1482074143, 1653668665, 1844349560, 2056148051, 2291320912, 2552338241, 2841940500, 3163127352, 3519222692, 3913864295, 4351078600, 4835271870, 5371315400, 5964539504, 6620830889, 7346629511, 8149040693, 9035836072, 10015581673, 11097645004, 12292341812, 13610949865, 15065878090]
set_option maxRecDepth 4096 in
theorem row132_ok : table 140 132 = row132 := by
  apply rowCheck_proves row131_ok.symm (by decide +kernel)
  decide +kernel
def row133 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389, 483502844, 541946240, 607163746, 679903203, 761002156, 851376628, 952050665, 1064144451, 1188908248, 1327710076, 1482074143, 1653668665, 1844349560, 2056148051, 2291320912, 2552338241, 2841940500, 3163127352, 3519222692, 3913864295, 4351078600, 4835271870, 5371315400, 5964539504, 6620830889, 7346629512, 8149040694, 9035836074, 10015581676, 11097645009, 12292341819, 13610949876, 15065878105]
set_option maxRecDepth 4096 in
theorem row133_ok : table 140 133 = row133 := by
  apply rowCheck_proves row132_ok.symm (by decide +kernel)
  decide +kernel
def row134 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389, 483502844, 541946240, 607163746, 679903203, 761002156, 851376628, 952050665, 1064144451, 1188908248, 1327710076, 1482074143, 1653668665, 1844349560, 2056148051, 2291320912, 2552338241, 2841940500, 3163127352, 3519222692, 3913864295, 4351078600, 4835271870, 5371315400, 5964539504, 6620830889, 7346629512, 8149040695, 9035836075, 10015581678, 11097645012, 12292341824, 13610949883, 15065878116]
set_option maxRecDepth 4096 in
theorem row134_ok : table 140 134 = row134 := by
  apply rowCheck_proves row133_ok.symm (by decide +kernel)
  decide +kernel
def row135 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389, 483502844, 541946240, 607163746, 679903203, 761002156, 851376628, 952050665, 1064144451, 1188908248, 1327710076, 1482074143, 1653668665, 1844349560, 2056148051, 2291320912, 2552338241, 2841940500, 3163127352, 3519222692, 3913864295, 4351078600, 4835271870, 5371315400, 5964539504, 6620830889, 7346629512, 8149040695, 9035836076, 10015581679, 11097645014, 12292341827, 13610949888, 15065878123]
set_option maxRecDepth 4096 in
theorem row135_ok : table 140 135 = row135 := by
  apply rowCheck_proves row134_ok.symm (by decide +kernel)
  decide +kernel
def row136 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389, 483502844, 541946240, 607163746, 679903203, 761002156, 851376628, 952050665, 1064144451, 1188908248, 1327710076, 1482074143, 1653668665, 1844349560, 2056148051, 2291320912, 2552338241, 2841940500, 3163127352, 3519222692, 3913864295, 4351078600, 4835271870, 5371315400, 5964539504, 6620830889, 7346629512, 8149040695, 9035836076, 10015581680, 11097645015, 12292341829, 13610949891, 15065878128]
set_option maxRecDepth 4096 in
theorem row136_ok : table 140 136 = row136 := by
  apply rowCheck_proves row135_ok.symm (by decide +kernel)
  decide +kernel
def row137 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389, 483502844, 541946240, 607163746, 679903203, 761002156, 851376628, 952050665, 1064144451, 1188908248, 1327710076, 1482074143, 1653668665, 1844349560, 2056148051, 2291320912, 2552338241, 2841940500, 3163127352, 3519222692, 3913864295, 4351078600, 4835271870, 5371315400, 5964539504, 6620830889, 7346629512, 8149040695, 9035836076, 10015581680, 11097645016, 12292341830, 13610949893, 15065878131]
set_option maxRecDepth 4096 in
theorem row137_ok : table 140 137 = row137 := by
  apply rowCheck_proves row136_ok.symm (by decide +kernel)
  decide +kernel
def row138 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389, 483502844, 541946240, 607163746, 679903203, 761002156, 851376628, 952050665, 1064144451, 1188908248, 1327710076, 1482074143, 1653668665, 1844349560, 2056148051, 2291320912, 2552338241, 2841940500, 3163127352, 3519222692, 3913864295, 4351078600, 4835271870, 5371315400, 5964539504, 6620830889, 7346629512, 8149040695, 9035836076, 10015581680, 11097645016, 12292341831, 13610949894, 15065878133]
set_option maxRecDepth 4096 in
theorem row138_ok : table 140 138 = row138 := by
  apply rowCheck_proves row137_ok.symm (by decide +kernel)
  decide +kernel
def row139 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389, 483502844, 541946240, 607163746, 679903203, 761002156, 851376628, 952050665, 1064144451, 1188908248, 1327710076, 1482074143, 1653668665, 1844349560, 2056148051, 2291320912, 2552338241, 2841940500, 3163127352, 3519222692, 3913864295, 4351078600, 4835271870, 5371315400, 5964539504, 6620830889, 7346629512, 8149040695, 9035836076, 10015581680, 11097645016, 12292341831, 13610949895, 15065878134]
set_option maxRecDepth 4096 in
theorem row139_ok : table 140 139 = row139 := by
  apply rowCheck_proves row138_ok.symm (by decide +kernel)
  decide +kernel
def row140 : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389, 483502844, 541946240, 607163746, 679903203, 761002156, 851376628, 952050665, 1064144451, 1188908248, 1327710076, 1482074143, 1653668665, 1844349560, 2056148051, 2291320912, 2552338241, 2841940500, 3163127352, 3519222692, 3913864295, 4351078600, 4835271870, 5371315400, 5964539504, 6620830889, 7346629512, 8149040695, 9035836076, 10015581680, 11097645016, 12292341831, 13610949895, 15065878135]
set_option maxRecDepth 4096 in
theorem row140_ok : table 140 140 = row140 := by
  apply rowCheck_proves row139_ok.symm (by decide +kernel)
  decide +kernel
end A214948Renewal

/-! ## A root of the partition series in the certified interval -/

namespace A214948Renewal
open PowerSeries Finset

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem root_low_numeric : qPrefix rLo 140 + (2*rHi)^141 / (1-2*rHi) < 1 := by
  rw [qPrefix, row140_ok]; decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem root_high_numeric : 1 < qPrefix rHi 140 := by
  rw [qPrefix, row140_ok]; decide +kernel

theorem exists_root : ∃ r ∈ Set.Icc (rLo : ℝ) (rHi : ℝ), total (qSeries r) = 1 := by
  have hl : 0 ≤ (rLo : ℝ) := by norm_num [rLo]
  have hlu : (rLo : ℝ) ≤ (rHi : ℝ) := by norm_num [rLo,rHi]
  have ht : 2*(rHi : ℝ) < 1 := by norm_num [rHi]
  apply intermediate_value_Icc hlu (root_continuous hl ht hlu)
  constructor
  · have hsplit := (q_summable hl (by linarith)).sum_add_tsum_nat_add 141
    have htail := qtail_bound hl (show 2*(rLo : ℝ) ≤ 2*(rHi : ℝ) by linarith) ht 141
    have hnum : (qPrefix rLo 140 : ℝ) + (2*(rHi : ℝ))^141 / (1-2*(rHi : ℝ)) < 1 := by
      exact_mod_cast root_low_numeric
    rw [prefix_eq, div_eq_mul_inv] at hnum
    unfold total; linarith
  · have hle := (q_summable (hl.trans hlu) ht).sum_le_tsum (range 141) (fun i _ => q_nonneg (hl.trans hlu) i)
    have hnum : 1 < (qPrefix rHi 140 : ℝ) := by exact_mod_cast root_high_numeric
    rw [prefix_eq] at hnum
    unfold total; exact hnum.le.trans hle

end A214948Renewal

/-! ## The contraction bound for the normalized equation -/

namespace A214948Renewal
open PowerSeries Finset

noncomputable def multiplier : PowerSeries ℝ := 1 - C (3/5 : ℝ)*X
noncomputable def errorSeries (r : ℝ) := 1 - multiplier * hSeries r

theorem error_zero (r : ℝ) : coeff 0 (errorSeries r) = 0 := by
  simp [errorSeries, multiplier, sub_mul, mul_assoc, hSeries, qSeries]

theorem error_succ (r : ℝ) (n : ℕ) : coeff (n+1) (errorSeries r) =
    (3/5)*coeff n (hSeries r) - coeff (n+1) (hSeries r) := by
  simp only [errorSeries, multiplier, sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul,
    coeff_succ_X_mul, coeff_one, Nat.succ_ne_zero, if_false]; ring

theorem h_antitone {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (n : ℕ) :
    coeff n (hSeries y) ≤ coeff n (hSeries x) := by
  simp only [hSeries, coeff_mk, sub_le_sub_iff_left]
  apply sum_le_sum
  intro i _
  simp only [qSeries, coeff_mk]; split_ifs
  · rfl
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy i) (by positivity)

theorem row_take (n : ℕ) (hn : n ≤ 140) : row140.take (n+1) = table n n := by
  rw [← row140_ok]
  apply List.ext_getElem?; intro i
  by_cases hi : i ≤ n
  · simp [show i<n+1 by omega, lookup 140 i (by omega), lookup n i hi]
  · apply Eq.trans (List.getElem?_eq_none (by simp [table_length]; omega))
    symm; apply List.getElem?_eq_none; rw [table_length]; omega

def approxH (x : ℚ) (n : ℕ) : ℚ := 2 - evalCoeffs x (row140.take (n+1))

theorem approxH_eq (x : ℚ) (n : ℕ) (hn : n ≤ 140) :
    (approxH x n : ℝ) = coeff n (hSeries x) := by
  rw [approxH, row_take n hn]
  simp only [hSeries, coeff_mk, ← prefix_eq, qPrefix]
  push_cast; ring

def errorBound (n : ℕ) : ℚ :=
  max (3/5 * approxH rLo n - approxH rHi (n+1))
      (approxH rLo (n+1) - 3/5 * approxH rHi n)

theorem small_error {r : ℝ} (hr : r ∈ Set.Icc (rLo : ℝ) (rHi : ℝ))
    (n : ℕ) (hn : n < 30) : |coeff (n+1) (errorSeries r)| ≤ (errorBound n : ℝ) := by
  have h0 : 0 ≤ (rLo : ℝ) := by norm_num [rLo]
  have hr0 := h0.trans hr.1
  have h1 := h_antitone h0 hr.1 n
  have h2 := h_antitone hr0 hr.2 n
  have h3 := h_antitone h0 hr.1 (n+1)
  have h4 := h_antitone hr0 hr.2 (n+1)
  rw [error_succ, errorBound, Rat.cast_max]
  push_cast
  simp only [approxH_eq _ n (by omega), approxH_eq _ (n+1) (by omega)]
  apply abs_le.mpr; constructor
  · have := le_max_right ((3/5:ℝ)*coeff n (hSeries rLo) - coeff (n+1) (hSeries rHi))
        (coeff (n+1) (hSeries rLo) - (3/5)*coeff n (hSeries rHi)); linarith
  · apply le_trans _ (le_max_left _ _); linarith

set_option maxRecDepth 10000 in
theorem finite_contraction : ∑ n ∈ range 30, errorBound n < (1/10 : ℚ) := by decide +kernel

theorem all_error {r : ℝ} (hr : r ∈ Set.Icc (rLo : ℝ) (rHi : ℝ)) (hroot : total (qSeries r) = 1) (n : ℕ) :
    |coeff (n+1) (errorSeries r)| ≤ 8*(3/4 : ℝ)^(n+1) := by
  have h0 : 0 ≤ r := (by norm_num [rLo] : 0 ≤ (rLo : ℝ)).trans hr.1
  have ht : 2*r ≤ (3/4 : ℝ) := by have := hr.2; norm_num [rHi] at this; linarith
  have ht' : 2*r < 1 := by linarith
  have hb (j : ℕ) : coeff j (hSeries r) ≤ (3/4 : ℝ)^(j+1)*4 := by
    rw [h_tail h0 ht' hroot]; convert qtail_bound h0 ht (by norm_num) (j+1) using 1; norm_num
  have h1 := hb n; have h2 := hb (n+1)
  have h3 := h_nonneg h0 ht' hroot n; have h4 := h_nonneg h0 ht' hroot (n+1)
  rw [pow_succ (3/4 : ℝ) (n+1)] at h2
  rw [error_succ, abs_le]; constructor <;> linarith

theorem error_summable {r : ℝ} (hr : r ∈ Set.Icc (rLo : ℝ) (rHi : ℝ)) (hroot : total (qSeries r) = 1) :
    AbsSummable (errorSeries r) := by
  apply (summable_nat_add_iff 1).1
  have hg := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (3/4 : ℝ)) (by norm_num)).mul_left (8:ℝ)
  exact ((summable_nat_add_iff 1).2 hg).of_nonneg_of_le (fun _ => abs_nonneg _) (all_error hr hroot)

theorem contraction {r : ℝ} (hr : r ∈ Set.Icc (rLo : ℝ) (rHi : ℝ)) (hroot : total (qSeries r) = 1) :
    (∑' n, |coeff n (errorSeries r)|) < 1/2 := by
  have hs := error_summable hr hroot
  have split := hs.sum_add_tsum_nat_add 31
  have hfin : ∑ n ∈ range 31, |coeff n (errorSeries r)| < 1/10 := by
    rw [sum_range_succ']; simp only [error_zero, abs_zero, add_zero]
    apply lt_of_le_of_lt (sum_le_sum (fun n h => small_error hr n (mem_range.mp h)))
    have h := (Rat.cast_lt (K := ℝ)).2 finite_contraction
    push_cast at h
    exact h
  have hg := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (3/4 : ℝ)) (by norm_num)).mul_right
    (8*(3/4 : ℝ)^31)
  have htail := ((summable_nat_add_iff 31).2 hs).tsum_le_tsum (g := fun j : ℕ => (3/4 : ℝ)^j * (8*(3/4)^31))
    (fun j => calc
      _ ≤ 8*(3/4 : ℝ)^(j+31) := all_error hr hroot (j+30)
      _ = _ := by rw [pow_add]; ring) hg
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at htail
  norm_num at htail
  linarith

end A214948Renewal

/-! ## Bounds for the logarithm of the root -/

namespace A214948Renewal
open Finset

def expPartial (x : ℚ) := ∑ m ∈ range 18, x^m / m.factorial

theorem exp_estimate (x : ℚ) (hx : |(x : ℝ)| ≤ 1) :
    |Real.exp (x : ℝ) - (expPartial x : ℝ)| ≤ 1/10^14 := by
  have he := Real.exp_bound hx (n := 18) (by decide)
  have hp : |(x : ℝ)|^18 ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
  norm_num [Nat.factorial] at he
  rw [expPartial]; push_cast
  linarith

def kLo : ℚ := 992632731 / 10^9
def kHi : ℚ := 992632732 / 10^9

theorem expLo_numeric : rHi < expPartial (-kLo) - 1/10^14 := by decide +kernel
theorem expHi_numeric : expPartial (-kHi) + 1/10^14 < rLo := by decide +kernel

theorem log_bound {r : ℝ} (hr : r ∈ Set.Icc (rLo : ℝ) (rHi : ℝ)) :
    0.992632731 ≤ -Real.log r ∧ -Real.log r < 0.992632732 := by
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num [rLo]) hr.1
  have hl := exp_estimate (-kLo) (by norm_num [kLo])
  have hu := exp_estimate (-kHi) (by norm_num [kHi])
  have h1 := (Rat.cast_lt (K := ℝ)).2 expLo_numeric
  have h2 := (Rat.cast_lt (K := ℝ)).2 expHi_numeric
  push_cast at hl hu h1 h2
  have ha : r < Real.exp (-(kLo : ℝ)) := by linarith [(abs_le.mp hl).1, hr.2]
  have hb : Real.exp (-(kHi : ℝ)) < r := by linarith [(abs_le.mp hu).2,hr.1]
  have hc := (Real.log_lt_iff_lt_exp hr0).2 ha
  have hd := (Real.lt_log_iff_exp_lt hr0).2 hb
  norm_num [kLo,kHi] at hc hd
  constructor <;> linarith

end A214948Renewal

/-! ## The positive normalized limit and the ratio limit -/

namespace A214948Renewal
open PowerSeries Filter OMA.S_oeis_a214948
open scoped Topology

theorem multiplier_summable : AbsSummable multiplier := by
  apply (summable_nat_add_iff 2).1
  have hz (n : ℕ) : coeff (n+2) multiplier = 0 := by
    simp [multiplier, coeff_one]
  simp only [hz, abs_zero, summable_zero]

theorem coefficients_summable {u : PowerSeries ℝ} (h : AbsSummable u) : Summable fun i => coeff i u :=
  (by simpa [AbsSummable, Real.norm_eq_abs] using h : Summable fun i => ‖coeff i u‖).of_norm

theorem positive_limit {r : ℝ} (hr : r ∈ Set.Icc (rLo : ℝ) (rHi : ℝ)) (hroot : total (qSeries r) = 1) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun n => (a n : ℝ)*r^n) atTop (𝓝 L) := by
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num [rLo]) hr.1
  have hrt : 2*r < 1 := by have := hr.2; norm_num [rHi] at this; linarith
  have hh := h_summable hr0.le hrt hroot
  have hf := forcing_summable hr0.le hrt
  have hpos : 0 < total (hSeries r) := (coefficients_summable hh).tsum_pos (h_nonneg hr0.le hrt hroot) 0
    (by simp [hSeries, qSeries])
  have fpos : 0 < total (fSeries r) := (coefficients_summable hf).tsum_pos (fun n => by
    simp only [fSeries, coeff_mk]; positivity) 1 (by simp [fSeries, repeats, start_zero, hr0])
  refine ⟨_, div_pos fpos hpos, ?_⟩
  have hlim := renewal_limit (m := multiplier) (particular_renewal r) hh hpos.ne' hf
    multiplier_summable (error_summable hr hroot) ((contraction hr hroot).trans (by norm_num))
  simpa only [bSeries, coeff_mk] using hlim

theorem ratio_limit {r L : ℝ} (hr : 0 < r) (hL : 0 < L)
    (hb : Tendsto (fun n => (a n : ℝ)*r^n) atTop (𝓝 L)) :
    Tendsto (fun n => (a (n+1) : ℝ) / (a n : ℝ)) atTop (𝓝 (Real.exp (-Real.log r))) := by
  have hn := hb.comp (tendsto_add_atTop_nat 1)
  have h := (hn.div hb hL.ne').div_const r
  rw [div_self hL.ne'] at h
  rw [Real.exp_neg, Real.exp_log hr, ← one_div]
  apply h.congr
  intro n
  change ((a (n+1) : ℝ)*r^(n+1)) / ((a n : ℝ)*r^n) / r = _
  rw [pow_succ]
  simp [div_eq_mul_inv, mul_inv_rev, hr.ne', mul_assoc, mul_left_comm, mul_comm]

end A214948Renewal

open A214948Renewal in
theorem OMA.solution : type_of% @OMA.S_oeis_a214948.main := by
  obtain ⟨r, hr, hroot⟩ := exists_root
  obtain ⟨L, hL, hlim⟩ := positive_limit hr hroot
  exact ⟨-Real.log r, (log_bound hr).1, (log_bound hr).2,
    ratio_limit (lt_of_lt_of_le (by norm_num [rLo]) hr.1) hL hlim⟩
