-- Credit: @MBimrose
import FormalConjectures.ErdosProblems.«145»
import Mathlib

-- Builds on proofs/Erdos145.erdos_145.variants.le_three.lean (lefttosolve main).
-- Builds on reductions/Erdos145.erdos_145.variants.lt_eleven_thirds.R1.lean (lefttosolve main).
-- Builds on reductions/Erdos145.erdos_145.R1.lean (lefttosolve main).
-- The truncated-moment argument with a higher moment is from
-- reductions/Erdos145.erdos_145.variants.lt_eleven_thirds.R1.lean; here the moment exponent is
-- freed from `q < 11/3` to arbitrary `q > α`, which is what the root needs.

/-!
# Erdős 145 — reduction: fixed-gap densities + all-order gap-moment bounds

Target (`Erdos145.erdos_145`): for every real `α ≥ 0` the normalized `α`-th moment of the gaps
between consecutive squarefree numbers converges.

This split isolates the two ingredients that every known proof of the problem uses:

* `H1` — for each fixed gap `k`, the density of indices `n` with `s (n+1) - s n = k` exists
  (Mirsky's theorem / Euler product; a *true* statement about squarefree numbers, and the
  `H1` of the merged reduction `Erdos145.erdos_145.variants.lt_eleven_thirds.R1`).
* `H2` — for every `q > 0` the normalized `q`-th gap moment is eventually bounded.
  This is `q`-moment bound form of the literature: Erdős (1951) `q ≤ 2`, Hooley (1973) `q ≤ 3`,
  Greaves–Harman–Huxley (1997) `q < 11/3`, Huxley (2000) `q < 59/16`, Chan (2023)
  `q < 15/4`; for general `q` it is exactly the ABC-conditional theorem of Granville,
  "ABC allows us to count squarefrees", IMRN 1998 no. 19, 991-1009: Theorem 3 gives
  `∑_{T ≤ t < 2T} S(x;t) ≪_A x/T^{A+1}` under abc, whence Theorem 4 gives
  `∑_{s_n ≤ x} (s_{n+1} - s_n)^A ∼ β_A x` for every fixed `A > 0`.
  There is **no** restriction `q < 15/4` in `H2`: it quantifies over all `q > 0`.
  Jiang, arXiv:2609.09221 (2026), Remark 1.2: the uniform-in-`x` run bound is still open —
  density asymptotics for `α(h)` are no longer the obstruction.

`main` converts `H1` and `H2` into the target: truncate the gaps at `K`, pass the truncated sums
(the `k < K` densities are convergent by `H1`) to the limit, and discard the tail `k ≥ K` using
the `(α+1)`-th moment from `H2` by Markov's inequality; the truncation error is bounded by
`B K^{-1}` uniformly in `x`, so a Cauchy argument gives the limit.

`momentBounds_of_root` certifies the *weakness* direction: the target itself already implies `H2`
(a convergent sequence is eventually bounded). So `H2` is implied by the target,
and `H1` is a known theorem. This reduction differs from the merged `Erdos145.erdos_145.R1`,
which splits at `α = 11/3` and keeps limit existence in both halves: here the
tail hypothesis is weakened from a *limit* to a *boundedness* statement, at the price of keeping
the (true) fixed-gap densities as an explicit hypothesis.

Credit: the truncated-moment argument with a higher moment is from the merged
reduction `reductions/Erdos145.erdos_145.variants.lt_eleven_thirds.R1.lean`, where the moment
exponent was tied to `q < 11/3`; here it is freed to arbitrary `q > α`, which is what the root
(no upper bound on `α`) needs.
-/

namespace OMA.R_Erdos145_erdos_145_R2

open Filter Finset Erdos145
open scoped Topology BigOperators

/-- Fixed-gap densities: for each `k` the frequency per unit length of the gap `= k` exists.
Mirsky-type Euler product; the `H1` of `Erdos145.erdos_145.variants.lt_eleven_thirds.R1`. -/
def H1 : Prop := ∀ k : ℕ, ∃ d : ℝ,
  Tendsto (fun x : ℝ => 1/x * ((A x).filter fun n => s (n+1) - s n = k).card) atTop (𝓝 d)

/-- All-order gap-moment bounds: for every `q > 0` the normalized `q`-th moment of the
squarefree gaps is eventually bounded.  Known for `q < 15/4` (Chan 2023), open in general. -/
def H2 : Prop := ∀ q : ℝ, 0 < q → ∃ B : ℝ, ∀ᶠ x : ℝ in atTop,
  (1/x) * (∑ n ∈ A x, (s (n+1) - s n : ℝ)^q) ≤ B

/-- `H2` is implied by the target: a convergent sequence is eventually bounded.  So `H2` is
implied by the target and the split does not smuggle in the statement. -/
theorem momentBounds_of_root (h : type_of% @Erdos145.erdos_145) : H2 := by
  intro q hq
  obtain ⟨β, hβ⟩ := h q (le_of_lt hq)
  refine ⟨max β 0 + 1, ?_⟩
  exact hβ.eventually (eventually_le_nhds
    (lt_of_le_of_lt (le_max_left β 0) (lt_add_of_pos_right _ zero_lt_one)))

/-- Splitting a sum over a finite set by the value of an integer function. -/
private lemma truncated (D : Finset ℕ) (g : ℕ → ℕ) (a : ℝ) (K : ℕ) :
    (∑ k ∈ range K, ((D.filter fun n => g n=k).card : ℝ) * (k:ℝ)^a) =
    ∑ n ∈ D.filter (fun n => g n < K), (g n:ℝ)^a := by
  calc
    _ = ∑ k ∈ range K, ∑ n ∈ D.filter (fun n => g n=k), (g n:ℝ)^a := by
      apply sum_congr rfl
      intro k _
      rw [← nsmul_eq_mul,← sum_const]
      apply sum_congr rfl
      intro n hn
      rw [(mem_filter.mp hn).2]
    _ = _ := by simpa only [mem_range] using sum_fiberwise_eq_sum_filter D (range K) g (fun n => (g n:ℝ)^a)

/-- The reduction: fixed-gap densities plus all-order moment bounds give the target. -/
theorem main : H1 → H2 → type_of% @Erdos145.erdos_145 := by
  classical
  intro freq bounded a ha
  let g (n : ℕ) := s (n+1) - s n
  have hg (n : ℕ) : ((g n : ℕ) : ℝ) = (s (n+1) : ℝ) - s n :=
    Nat.cast_sub ((Nat.nth_strictMono Nat.squarefree_infinite).monotone (Nat.le_succ n))
  let f (x : ℝ) := (1/x) * ∑ n ∈ A x, (g n:ℝ)^a
  suffices h : ∃ β, Tendsto f atTop (𝓝 β) by simpa only [f,hg] using h
  have hq : (0:ℝ) < a + 1 := by linarith [ha]
  obtain ⟨B,hB⟩ := bounded (a + 1) hq
  have hB' : ∀ᶠ x : ℝ in atTop, (1/x) * (∑ n ∈ A x, (g n:ℝ)^(a+1)) ≤ B := by
    filter_upwards [hB] with x hx
    simpa only [hg] using hx
  choose d hd using freq
  let T (K : ℕ) (x : ℝ) := ∑ k ∈ range K, (1/x * ((A x).filter fun n => g n=k).card) * (k:ℝ)^a
  have tend (K : ℕ) : Tendsto (T K) atTop (𝓝 (∑ k ∈ range K,d k*(k:ℝ)^a)) :=
    tendsto_finsetSum _ (fun k _ => (hd k).mul_const _)
  have terr (K : ℕ) (hK : 0 < K) : ∀ᶠ x : ℝ in atTop,
      |f x - T K x| ≤ B * (K:ℝ)^(a-(a+1)) := by
    filter_upwards [hB',eventually_gt_atTop (0:ℝ)] with x hb hx
    have te : T K x = (1/x) * ∑ n ∈ (A x).filter (fun n => g n < K), (g n:ℝ)^a := by
      unfold T
      rw [← truncated (A x) g a K,mul_sum]
      exact sum_congr rfl (fun k _ => by ring)
    let D := (A x).filter (fun n => ¬ g n < K)
    have split := sum_filter_add_sum_filter_not (A x) (fun n => g n < K) (fun n => (g n:ℝ)^a)
    have diff : f x - T K x = (1/x) * ∑ n ∈ D, (g n:ℝ)^a := by
      rw [te]
      unfold f
      dsimp [D]
      rw [← split,mul_add]
      ring
    rw [diff, abs_of_nonneg (by positivity)]
    have hKr : (0:ℝ) < K := by exact_mod_cast hK
    have sumBound : ∑ n ∈ D, (g n:ℝ)^a ≤ (∑ n ∈ A x, (g n:ℝ)^(a+1)) * (K:ℝ)^(a-(a+1)) := by
      rw [sum_mul]
      apply (sum_le_sum (g := fun n => (g n:ℝ)^(a+1)*(K:ℝ)^(a-(a+1))) ?_).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity))
      intro n hn
      have h : (K:ℝ) ≤ g n := by exact_mod_cast (le_of_not_gt (mem_filter.mp hn).2 : K ≤ g n)
      have pos := hKr.trans_le h
      calc
        (g n:ℝ)^a = (g n:ℝ)^(a+1) * (g n:ℝ)^(a-(a+1)) := by rw [← Real.rpow_add pos]; ring_nf
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hKr h (by linarith)) (by positivity)
    change 1/x * (∑ n ∈ A x, (g n:ℝ)^(a+1)) ≤ B at hb
    calc
      _ ≤ (1/x) * ((∑ n ∈ A x, (g n:ℝ)^(a+1)) * (K:ℝ)^(a-(a+1))) :=
        mul_le_mul_of_nonneg_left sumBound (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hb (by positivity)
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have lim : Tendsto (fun K : ℕ => B*(K:ℝ)^(a-(a+1))) atTop (𝓝 0) := by
    have h1 : (0:ℝ) < (a+1)-a := by linarith
    have := (tendsto_const_nhds (x := B)).mul
      ((tendsto_rpow_neg_atTop h1).comp tendsto_natCast_atTop_atTop)
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
  obtain ⟨K,hK,hsmall⟩ := ((eventually_gt_atTop 0).and (lim.eventually_lt_const (by linarith : 0 < ε/4))).exists
  have cauch := Metric.cauchySeq_iff.mp (tend K).cauchySeq (ε/4) (by linarith)
  obtain ⟨N,hN⟩ := cauch
  obtain ⟨M,hM⟩ := eventually_atTop.mp (terr K hK)
  refine ⟨max N M,?_⟩
  intro x hx y hy
  have ht := hN x (le_trans (le_max_left _ _) hx) y (le_trans (le_max_left _ _) hy)
  have h₁ := hM x (le_trans (le_max_right _ _) hx)
  have h₂ := hM y (le_trans (le_max_right _ _) hy)
  rw [Real.dist_eq] at ht ⊢
  rw [abs_le] at h₁ h₂
  rw [abs_lt] at ht ⊢
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2,ht.1,ht.2]

end OMA.R_Erdos145_erdos_145_R2
