import OMAReductions.R_arxiv_2506_17118_R1
import Mathlib

/-!
Prescribe the joint type of the two membership bits using a deterministic
cover by at most n(n+1) row permutations. The remaining analytic input
is for just one empirical measure at each size, as in Chen, Ho and Issa,
arXiv 2610.18744, equation (5.15), with Gaussian concentration.
-/

namespace OMA.R_arxiv_2506_17118_R1_H3_R1
open OMA.S_arxiv_2506_17118 Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Topology Classical

/-- Cyclic averaging and interpolation by transpositions. -/
def H1 : Prop := ∀ n k : ℕ, 0 < n → k ≤ n →
    ∃ P : Finset (Equiv.Perm (Fin n)), P.card ≤ n * (n+1) ∧
      ∀ I J : Finset (Fin n), I.card = k → J.card = k →
      ∃ σ ∈ P, (I.image σ ∩ J).card = k * k / n

/-- For positive weights, some translated slice captures a polynomial fraction of the sum. -/
def H2 : Prop := ∀ n k : ℕ, 0 < n → k ≤ n → ∀ T : ℝ, 0 < T →
    ∀ P : Finset (Equiv.Perm (Fin n)), P.card ≤ n * (n+1) →
    (∀ I J : Finset (Fin n), I.card = k → J.card = k →
      ∃ σ ∈ P, (I.image σ ∩ J).card = k * k / n) →
    ∀ W : Finset (Fin n) → Finset (Fin n) → ℝ, (∀ I J, 0 < W I J) →
    let S := (Finset.univ : Finset (Fin n)).powersetCard k
    ∃ σ ∈ P, |(T / (n : ℝ)) * Real.log (∑ I ∈ S, ∑ J ∈ S, W I J) -
      (T / (n : ℝ)) * Real.log (∑ I ∈ S, ∑ J ∈ S,
      if (I.image σ ∩ J).card = k * k / n then W I J else 0)| ≤
      T / (n : ℝ) * Real.log ((n : ℝ) * (n+1))

/-- The probability of a deviation for a translated slice is unchanged. -/
def H3 : Prop := ∀ n k : ℕ, ∀ T d ε : ℝ, ∀ σ : Equiv.Perm (Fin n),
    let S := (Finset.univ : Finset (Fin n)).powersetCard k
    standardLaw n {A | ε ≤ |(T / (n : ℝ)) * Real.log (∑ I ∈ S, ∑ J ∈ S,
      if (I.image σ ∩ J).card = k * k / n then Real.exp (((n : ℝ) / T) * (Real.sqrt (n : ℝ) *
        ((∑ i ∈ I, ∑ j ∈ J, A (i,j)) / (k : ℝ)^2))) else 0) - d|} =
      standardLaw n {A | ε ≤ |(T / (n : ℝ)) * Real.log (∑ I ∈ S, ∑ J ∈ S,
      if (I ∩ J).card = k * k / n then Real.exp (((n : ℝ) / T) * (Real.sqrt (n : ℝ) *
        ((∑ i ∈ I, ∑ j ∈ J, A (i,j)) / (k : ℝ)^2))) else 0) - d|}

/-- Fixed-type free energy with a tail probability of order o(1/n²). -/
def H4 : Prop := ∀ α : ℝ, 0 < α → α < 1 → ∀ T : ℝ, 0 < T →
    ∃ d : ℝ, ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ =>
      let k := ⌊α * (n : ℝ)⌋₊
      let S := (Finset.univ : Finset (Fin n)).powersetCard k
      (↑(n * (n+1)) : ℝ≥0∞) * standardLaw n {A | ε ≤ |(T / (n : ℝ)) * Real.log (∑ I ∈ S, ∑ J ∈ S,
      if (I ∩ J).card = k * k / n then Real.exp (((n : ℝ) / T) * (Real.sqrt (n : ℝ) *
        ((∑ i ∈ I, ∑ j ∈ J, A (i,j)) / (k : ℝ)^2))) else 0) - d|}) atTop (𝓝 0)

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2506_17118_R1.H3 := by
  intro cover entropy symmetry slice α ha hb T hT
  obtain ⟨d,hd⟩ := slice α ha hb T hT
  refine ⟨d,fun ε he => ?_⟩
  have lg : Tendsto (fun n : ℕ => Real.log (n : ℝ) / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have gap := Real.tendsto_log_nat_add_one_sub_log.div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have small : Tendsto (fun n : ℕ => T / (n : ℝ) * Real.log ((n : ℝ) * (n+1)))
      atTop (𝓝 0) := by
    have hh := (((lg.add lg).add gap).const_mul T)
    simp only [zero_add,mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Real.log_mul (by positivity) (by positivity)]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hd (ε/2) (half_pos he)) (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0,small.eventually (gt_mem_nhds (half_pos he))]
    with n hn hsmall
  let k := ⌊α * (n : ℝ)⌋₊
  have hk : k ≤ n := Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) hb.le)
  obtain ⟨P,hP,hc⟩ := cover n k hn hk
  let S := (Finset.univ : Finset (Fin n)).powersetCard k
  let W (A : GaussianMatrix n) (I J : Finset (Fin n)) :=
    Real.exp (((n : ℝ) / T) * (Real.sqrt (n : ℝ) *
        ((∑ i ∈ I, ∑ j ∈ J, A (i,j)) / (k : ℝ)^2)))
  let bad (σ : Equiv.Perm (Fin n)) : Set (GaussianMatrix n) :=
    {A | ε/2 ≤ |(T / (n : ℝ)) * Real.log (∑ I ∈ S, ∑ J ∈ S,
      if (I.image σ ∩ J).card = k * k / n then Real.exp (((n : ℝ) / T) * (Real.sqrt (n : ℝ) *
        ((∑ i ∈ I, ∑ j ∈ J, A (i,j)) / (k : ℝ)^2))) else 0) - d|}
  let E : Set (GaussianMatrix n) :=
    {A | ε/2 ≤ |(T / (n : ℝ)) * Real.log (∑ I ∈ S, ∑ J ∈ S,
      if (I ∩ J).card = k * k / n then Real.exp (((n : ℝ) / T) * (Real.sqrt (n : ℝ) *
        ((∑ i ∈ I, ∑ j ∈ J, A (i,j)) / (k : ℝ)^2))) else 0) - d|}
  refine le_trans ?_ (show standardLaw n (⋃ σ ∈ P, bad σ) ≤
    (↑(n*(n+1)) : ℝ≥0∞) * standardLaw n E from ?_)
  · apply measure_mono
    intro A h
    obtain ⟨σ,hσ,hs⟩ := entropy n k hn hk T hT P hP hc (W A) (fun _ _ => Real.exp_pos _)
    refine Set.mem_iUnion₂.mpr ⟨σ,hσ,?_⟩
    exact le_of_not_gt fun h' => (not_lt_of_ge h) ((abs_sub_le _ _ _).trans_lt
      ((add_lt_add (hs.trans_lt hsmall) h').trans_le (add_halves ε).le))
  · apply (measure_biUnion_finset_le P bad).trans
    have eq (σ) : standardLaw n (bad σ) = standardLaw n E := symmetry n k T d (ε/2) σ
    simp only [eq,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hP) bot_le

end OMA.R_arxiv_2506_17118_R1_H3_R1
