import OMAReductions.R_arxiv_2210_00027_R1
import Mathlib

/-!
Transfer the ordered Schur inequality to the half-shift transform by
testing on two orthogonal Fourier systems. The signed matrix sum has
a geometric-series formula. See Zhouyu Long, arXiv 2610.10158, §4.
-/

namespace OMA.R_arxiv_2210_00027_R1_H2_R1
open OMA.S_arxiv_2210_00027 Finset Filter
open scoped ComplexConjugate Topology

/-- Finite Fourier columns are eventually orthogonal for any fixed shift. -/
def H1 : Prop := ∀ S : Finset ℤ, ∀ b : ℝ, ∀ᶠ N : ℕ in atTop,
    let u (j : ℤ) := Complex.exp (2 * Real.pi * Complex.I * ((j:ℂ) + (b:ℂ)) / N)
    ∀ j ∈ S, ∀ k ∈ S, (∑ r ∈ range N, (u j * conj (u k)) ^ r) =
      if j = k then (N:ℂ) else 0

/-- Entrywise limit for interlaced frequency grids. -/
def H2 : Prop := ∀ n j : ℤ, Tendsto (fun N : ℕ =>
    let z := Complex.exp (2 * Real.pi * Complex.I * ((n:ℂ) + ((1/2:ℝ):ℂ)) / N) *
      conj (Complex.exp (2 * Real.pi * Complex.I * ((j:ℂ) + ((0:ℝ):ℂ)) / N))
    ((∑ r ∈ range N, ∑ s ∈ range N,
          (if s ≤ r then (1:ℂ) else -1) * z^r * (conj z)^s) / (N:ℂ)^2).im) atTop
    (𝓝 (1 / Real.pi * (1 / (((n:ℝ) - (j:ℝ)) + 1/2))))

/-- Finite ordered Hilbert Schur bound tested on two orthogonal systems.
The real weights are the nonzero diagonal entries in the first system.
Take signed Schur multiplication with diagonal +1 and read the imaginary
parts of the diagonal entries in the second system. -/
def H3 : Prop := ∀ p : ℝ, 2 < p → ∀ N : ℕ, 0 < N → ∀ a : ℤ →₀ ℝ, ∀ T : Finset ℤ,
    ∀ u v : ℤ → ℂ, (∀ j ∈ a.support, ∀ k ∈ a.support, (∑ r ∈ range N, (u j * conj (u k)) ^ r) =
      if j = k then (N:ℂ) else 0) →
    (∀ j ∈ T, ∀ k ∈ T, (∑ r ∈ range N, (v j * conj (v k)) ^ r) =
      if j = k then (N:ℂ) else 0) →
    (∑ n ∈ T, |∑ j ∈ a.support, a j *
      (let z := v n * conj (u j)
       ((∑ r ∈ range N, ∑ s ∈ range N,
          (if s ≤ r then (1:ℂ) else -1) * z^r * (conj z)^s) / (N:ℂ)^2).im)| ^ p) ≤
      hilbertNorm p ^ p * a.sum (fun _ x => |x| ^ p)

/-- Sharpness of the half-shift constant. -/
def H4 : Prop := ∀ p : ℝ, 2 < p → ∀ C ∈ boundConstants p, hilbertNorm p ≤ C

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2210_00027_R1.H2 := by
  intro ortho entry schur sharp p hp
  have hp0 : 0 < p := by linarith
  have hnn : 0 ≤ hilbertNorm p := by
    rw [hilbertNorm,if_neg (not_le.mpr hp)]
    have hi : Real.pi / (2*p) < Real.pi / 2 := by
      exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
    exact (one_div_pos.mpr (Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) hi)).le
  refine ⟨⟨hnn,?_⟩,fun C hc => sharp p hp C hc⟩
  intro a
  have hs := OMA.R_arxiv_2210_00027_R1.summable_R_rpow a (show 1 < p by linarith)
  refine ⟨hs,le_of_tendsto hs.hasSum (Eventually.of_forall fun T => ?_)⟩
  let f (N : ℕ) (b : ℝ) (j : ℤ) := Complex.exp (2 * Real.pi * Complex.I * ((j:ℂ) + (b:ℂ)) / N)
  let K (N : ℕ) (n j : ℤ) :=
    let z := f N (1/2) n * conj (f N 0 j)
    ((∑ r ∈ range N, ∑ s ∈ range N,
          (if s ≤ r then (1:ℂ) else -1) * z^r * (conj z)^s) / (N:ℂ)^2).im
  have lim (n : ℤ) : Tendsto (fun N => ∑ j ∈ a.support, a j * K N n j) atTop (𝓝 (R a n)) := by
    rw [R,Finsupp.sum,mul_sum]
    apply tendsto_finsetSum
    intro j _
    have h := (entry n j).const_mul (a j)
    convert h using 2
    ring
  have ht : Tendsto (fun N => ∑ n ∈ T, |∑ j ∈ a.support, a j * K N n j| ^ p)
      atTop (𝓝 (∑ n ∈ T, |R a n| ^ p)) :=
    tendsto_finsetSum T fun n _ => (lim n).abs.rpow_const (Or.inr hp0.le)
  apply le_of_tendsto ht
  filter_upwards [ortho a.support 0,ortho T (1/2),eventually_gt_atTop 0] with N hu hv hn
  exact schur p hp N hn a T (f N 0) (f N (1/2)) hu hv

end OMA.R_arxiv_2210_00027_R1_H2_R1
