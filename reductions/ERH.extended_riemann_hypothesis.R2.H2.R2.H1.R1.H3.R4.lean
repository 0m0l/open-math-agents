import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1
import Mathlib

/-!
# A one-sided test on blocks of odd logarithmic moments

At center c = 2 + it, take the odd coefficients of the logarithmic derivative
expanded in c - s, with the sign chosen for positive prime-power weights.
Scale order j by (3/2)^(j+1) and cut the sum off at 2^(16*(j+1)).
The first input is a bounded remainder after extracting the poles in the
closed disc of radius 3/2, repeated according to multiplicity. The second
asks for arbitrarily long late blocks with a common lower bound on the
real parts. Only rational heights occur in either input.

We prove a bounded-gap simultaneous phase return lemma. After squaring
the normalized reciprocal displacements, some exponent in each sufficiently
long block puts every power in the right half-plane with real part at least
half its modulus. Thus even one interior pole precludes the block estimate.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H3_R4

open Finset Filter Metric
open scoped Classical

/-- A finite net taken from the orbit gives a uniform bound on the wait
for all phases to return to the half-unit ball about one. -/
private lemma phase_returns {d : ℕ} (u : Fin d → ℂ) (hu : ∀ i, ‖u i‖ = 1) :
    ∃ B : ℕ, ∀ a : ℕ, ∃ n ∈ Icc a (a+B), ∀ i, 1/2 ≤ (u i ^ n).re := by
  let f : ℕ → Fin d → ℂ := fun m i => u i ^ m
  have sub : Set.range f ⊆ closedBall 0 1 := by
    rintro _ ⟨m, rfl⟩
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    simp [f, norm_pow, hu]
  obtain ⟨T, hs, ht, cover⟩ := finite_approx_of_totallyBounded
    ((isCompact_closedBall (0 : Fin d → ℂ) 1).totallyBounded.subset sub)
    (1/2) (by norm_num)
  have reps : ∀ y : ↥T, ∃ m, f m = y.val := fun y => hs y.property
  choose g hg using reps
  let _ : Fintype ↥T := ht.fintype
  let B := univ.sup g
  refine ⟨B, fun a => ?_⟩
  obtain ⟨y, hy, close⟩ := Set.mem_iUnion₂.mp (cover (Set.mem_range_self (f := f) (a+B)))
  let m := g ⟨y, hy⟩
  have mb : m ≤ B := le_sup (f := g) (mem_univ (⟨y, hy⟩ : ↥T))
  let n := a+B-m
  have hn : n+m = a+B := by omega
  refine ⟨n, mem_Icc.mpr ⟨by omega, by omega⟩, fun i => ?_⟩
  have eq : f m = y := hg ⟨y, hy⟩
  have h : dist (f (a+B) i) (f m i) < 1/2 :=
    (dist_le_pi_dist _ _ i).trans_lt (by rw [eq]; exact mem_ball.mp close)
  have hnorm : ‖u i ^ n - 1‖ < 1/2 := by
    rw [dist_eq_norm, ← hn] at h
    change ‖u i ^ (n+m) - u i ^ m‖ < 1/2 at h
    rw [pow_add, ← sub_one_mul, norm_mul, norm_pow, hu, one_pow, mul_one] at h
    exact h
  have hr := (Complex.re_le_norm (1 - u i ^ n)).trans_lt
    (by rw [norm_sub_rev]; exact hnorm : ‖1 - u i ^ n‖ < 1/2)
  rw [Complex.sub_re, Complex.one_re] at hr
  linarith

/-- A single expanding term forces large real power sums with bounded gaps. -/
private lemma large_sums {d : ℕ} (z : Fin d → ℂ) (j : Fin d) (hj : 1 < ‖z j‖)
    (C : ℝ) : ∃ B N : ℕ, ∀ a ≥ N, ∃ n ∈ Icc a (a+B), C < (∑ i, z i ^ (n+1)).re := by
  let u := fun i => if z i = 0 then (1 : ℂ) else z i / (‖z i‖ : ℂ)
  have unit : ∀ i, ‖u i‖ = 1 := by
    intro i
    by_cases h : z i = 0
    · simp [u, h]
    · simp [u, h, norm_ne_zero_iff.mpr h]
  have splitZ (i) : z i = (‖z i‖ : ℂ) * u i := by
    by_cases h : z i = 0
    · simp [h]
    · have nz : (‖z i‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
      simp only [u, if_neg h, mul_div_cancel₀ _ nz]
  obtain ⟨B, hb⟩ := phase_returns u unit
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2*C) hj
  refine ⟨B, N, fun a ha => ?_⟩
  obtain ⟨m, hm, good⟩ := hb (a+1)
  rw [mem_Icc] at hm
  have lower (i) : ‖z i‖ ^ m * (1/2) ≤ (z i ^ m).re := by
    calc
      _ ≤ ‖z i‖ ^ m * (u i ^ m).re := mul_le_mul_of_nonneg_left (good i) (by positivity)
      _ = (z i ^ m).re := by
        conv_rhs => rw [splitZ i, mul_pow, ← Complex.ofReal_pow]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have pos (i) (_ : i ∈ univ) : 0 ≤ (z i ^ m).re := le_trans (by positivity) (lower i)
  refine ⟨m-1, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  rw [show m-1+1 = m by omega, Complex.re_sum]
  apply lt_of_lt_of_le _ (single_le_sum pos (mem_univ j))
  apply lt_of_lt_of_le _ (lower j)
  have big := hN.trans_le (pow_le_pow_right₀ hj.le (show N ≤ m by omega))
  linarith

/-- Local pole extraction for the truncated moments. The indexing of zeros
allows repetitions. Poles on the boundary may be absorbed into the error. -/
def H1 : Prop :=
  ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
    ∀ t : ℚ, let c : ℂ := ⟨2, t⟩
    let M := fun n : ℕ =>
      let j := 2*n+1
      ((3/2 : ℂ) ^ (j+1) / (j.factorial : ℂ)) *
        ∑ k ∈ Icc 1 (2 ^ (16*(j+1)) : ℕ),
          χ (k : ZMod q) * (ArithmeticFunction.vonMangoldt k : ℂ) *
            (Real.log (k : ℝ) : ℂ) ^ j / (k : ℂ) ^ c
    ∃ (d : ℕ) (ρ : Fin d → ℂ) (C : ℝ),
      (∀ i, χ.LFunction (ρ i) = 0 ∧ ‖c - ρ i‖ ≤ 3/2) ∧
      (∀ s : ℂ, χ.LFunction s = 0 → ‖c - s‖ < 3/2 → ∃ i, ρ i = s) ∧
      ∀ n : ℕ, ‖M n + ∑ i, (((3/2 : ℂ) / (c - ρ i)) ^ 2) ^ (n+1)‖ ≤ C

/-- The bound is one-sided, uniform in block length, and need only hold on
one block beyond each prescribed starting index. -/
def H2 : Prop :=
  ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
    ∀ t : ℚ, let c : ℂ := ⟨2, t⟩
    let M := fun n : ℕ =>
      let j := 2*n+1
      ((3/2 : ℂ) ^ (j+1) / (j.factorial : ℂ)) *
        ∑ k ∈ Icc 1 (2 ^ (16*(j+1)) : ℕ),
          χ (k : ZMod q) * (ArithmeticFunction.vonMangoldt k : ℂ) *
            (Real.log (k : ℝ) : ℂ) ^ j / (k : ℂ) ^ c
    ∃ D : ℝ, ∀ B N : ℕ, ∃ a ≥ N, ∀ n ∈ Icc a (a+B), -D ≤ (M n).re

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1.H3 := by
  intro extract blocks q _ hq χ hχ s hs hlt zero
  obtain ⟨t, ht, ht'⟩ := exists_rat_btwn (show s.im < s.im + (s.re - 1/2) by linarith)
  let c : ℂ := ⟨2, t⟩
  have hdist : ‖c - s‖ < 3/2 := by
    apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
    change |2 - s.re| + |(t : ℝ) - s.im| < 3/2
    rw [abs_of_pos (by linarith : 0 < 2 - s.re), abs_of_pos (sub_pos.mpr ht)]
    linarith
  have pos : 0 < ‖c - s‖ := by
    apply norm_pos_iff.mpr
    intro h
    have he : (2 : ℝ) = s.re := congrArg Complex.re (sub_eq_zero.mp h)
    linarith
  obtain ⟨d, ρ, C, _, contains, bound⟩ := extract q hq χ hχ t
  obtain ⟨i, hi⟩ := contains s zero hdist
  let z := fun j : Fin d => ((3/2 : ℂ) / (c - ρ j)) ^ 2
  have big : 1 < ‖z i‖ := by
    dsimp only [z]
    rw [hi, norm_pow, norm_div]
    apply one_lt_pow₀ _ (by decide)
    rw [one_lt_div pos]
    norm_num
    exact hdist
  obtain ⟨D, late⟩ := blocks q hq χ hχ t
  obtain ⟨B, N, forced⟩ := large_sums z i big (C+D)
  obtain ⟨a, ha, good⟩ := late B N
  obtain ⟨n, hn, peak⟩ := forced a ha
  have upper := (Complex.re_le_norm _).trans (bound n)
  rw [Complex.add_re] at upper
  dsimp only [z, c] at peak
  linarith only [upper, good n hn, peak]

end OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H3_R4
