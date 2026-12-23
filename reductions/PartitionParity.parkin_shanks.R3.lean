import FormalConjectures.Paper.PartitionParity

/-! A reduction of Parkin–Shanks to parity transitions on edges from n to 2n and
2n+1. A sign of +1 denotes an even partition number. On an edge to j the product
of its endpoint signs records agreement. H1 asks that the parent sign and the
agreement become uncorrelated. For odd cutoffs the centering mean omits one
unpaired child, which affects the covariance by at most two over the cutoff.
H2 asks that both agreement and disagreement stay uniformly frequent. -/

namespace OMA.R_PartitionParity_parkin_shanks_R3
open Filter Finset

def H1 : Prop :=
  let s (i : ℕ) : ℝ := if Even (Nat.partitionNumber i) then 1 else -1
  let mean (n : ℕ) := (∑ i ∈ range n, s i) / (n : ℝ)
  Tendsto (fun n : ℕ =>
    (∑ j ∈ range n, (s (j/2) - mean (n/2)) * (s (j/2) * s j)) / (n : ℝ))
    atTop (nhds 0)

def H2 : Prop :=
  let s (i : ℕ) : ℝ := if Even (Nat.partitionNumber i) then 1 else -1
  ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ᶠ n : ℕ in atTop,
    |(∑ j ∈ range n, s (j/2) * s j) / (n : ℝ)| ≤ c

lemma contract (u v : ℕ → ℝ) (bound : ∀ n, |u n| ≤ 1)
    {c : ℝ} (c0 : 0 ≤ c) (c1 : c < 1) (hv : ∀ᶠ n in atTop, |v n| ≤ c)
    (drift : Tendsto (fun n => u n - v n * u (n/2)) atTop (nhds 0)) :
    Tendsto u atTop (nhds 0) := by
  let L := limsup (fun n => |u n|) atTop
  have bounded : atTop.IsBoundedUnder (· ≤ ·) (fun n => |u n|) :=
    isBoundedUnder_of ⟨1,bound⟩
  have cobounded : atTop.IsCoboundedUnder (· ≤ ·) (fun n => |u n|) :=
    isCoboundedUnder_le_of_le atTop (fun n => abs_nonneg (u n))
  have nonpos : L ≤ 0 := by
    by_contra! hp
    let e := (1-c)*L/4
    have ep : 0 < e := by dsimp [e]; positivity
    have near : ∀ᶠ n in atTop, |u n| < L+e :=
      eventually_lt_of_limsup_lt (lt_add_of_pos_right L ep) bounded
    have small : ∀ᶠ n in atTop, |u n - v n * u (n/2)| < e := by
      simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp drift e ep)
    have contraction : L ≤ c*(L+e)+e := by
      apply limsup_le_of_le cobounded
      filter_upwards [hv, small, (Nat.tendsto_div_const_atTop (by decide : 2≠0)).eventually near] with n h1 h2 h3
      have tri := abs_add_le (u n-v n*u (n/2)) (v n*u (n/2))
      rw [sub_add_cancel, abs_mul] at tri
      have prod := mul_le_mul h1 h3.le (abs_nonneg _) c0
      linarith
    have ce := mul_le_mul_of_nonneg_right c1.le ep.le
    dsimp [e] at ce contraction
    nlinarith [mul_pos (sub_pos.mpr c1) hp]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  simpa [Real.dist_eq] using eventually_lt_of_limsup_lt (nonpos.trans_lt hε) bounded

lemma density_of_sign (P : ℕ → Prop) [DecidablePred P]
    (h : Tendsto (fun n : ℕ => (∑ i ∈ range n, if P i then (1:ℝ) else -1) / n)
      atTop (nhds 0)) : {i | P i}.HasDensity (1/2) := by
  have count (n : ℕ) : (∑ i ∈ range n, if P i then (1:ℝ) else -1) =
      2 * (((range n).filter P).card : ℝ) - n := by
    simp_rw [show ∀ i, (if P i then (1:ℝ) else -1) = 2*(if P i then 1 else 0)-1 by
      intro i; split <;> norm_num]
    rw [sum_sub_distrib, ← mul_sum]
    simp
  have ratio := (h.add (tendsto_const_nhds (x := (1:ℝ)))).div_const 2
  change Tendsto _ atTop (nhds (1/2))
  apply (show Tendsto _ atTop (nhds (1/2 : ℝ)) by simpa using ratio).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have seteq : {i | P i} ∩ Set.Iio n = (↑((range n).filter P) : Set ℕ) := by
    ext i; simp [and_comm]
  simp only [count, Set.partialDensity, Set.inter_univ, Set.univ_inter,
    seteq, Set.ncard_coe_finset, Nat.ncard_Iio]
  have nz : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n≠0)
  field_simp
  ring

theorem main : H1 → H2 → type_of% @PartitionParity.parkin_shanks := by
  intro h1 h2
  let s (i : ℕ) : ℝ := if Even (Nat.partitionNumber i) then 1 else -1
  let m (n : ℕ) := (∑ i ∈ range n, s i) / (n:ℝ)
  let v (n : ℕ) := (∑ i ∈ range n, s (i/2) * s i) / (n:ℝ)
  change ∃ c : ℝ, 0 ≤ c ∧ c<1 ∧ ∀ᶠ n in atTop, |v n| ≤ c at h2
  obtain ⟨c,c0,c1,hv⟩ := h2
  have one (i : ℕ) : |s i| = 1 := by dsimp [s]; split <;> norm_num
  have bound (n : ℕ) : |m n| ≤ 1 := by
    by_cases hn : n=0
    · simp [m,hn]
    · have pos : (0:ℝ)<n := by exact_mod_cast (Nat.pos_of_ne_zero hn)
      rw [show |m n| = |∑ i ∈ range n, s i| / (n:ℝ) by simp [m,abs_div]]
      apply (div_le_iff₀ pos).mpr
      simpa [one] using (Finset.abs_sum_le_sum_abs s (range n))
  have drift : Tendsto (fun n => m n-v n*m (n/2)) atTop (nhds 0) := by
    apply h1.congr
    intro n
    have term (i : ℕ) : (s (i/2)-m (n/2))*(s (i/2)*s i) =
        s i - m (n/2)*(s (i/2)*s i) := by
      dsimp only [s]; split <;> ring
    change (∑ i ∈ range n, (s (i/2)-m (n/2))*(s (i/2)*s i))/(n:ℝ) = _
    simp only [term,sum_sub_distrib,← mul_sum]
    dsimp only [m,v]
    ring
  have he := contract m v bound c0 c1 hv drift
  constructor
  · exact density_of_sign (fun i => Even (Nat.partitionNumber i)) he
  · apply density_of_sign
    apply (show Tendsto (fun n => -m n) atTop (nhds 0) by simpa using he.neg).congr
    intro n
    have term (i : ℕ) : (if Odd (Nat.partitionNumber i) then (1:ℝ) else -1) = -s i := by
      by_cases hi : Even (Nat.partitionNumber i) <;> simp [s, ← Nat.not_even_iff_odd, hi]
    simp [m,term,Finset.sum_neg_distrib,neg_div]

end OMA.R_PartitionParity_parkin_shanks_R3
