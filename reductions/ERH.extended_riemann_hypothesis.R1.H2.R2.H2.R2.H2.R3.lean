import OMAReductions.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R2
import Mathlib

/-!
A finite convolution test for the two coefficient majorants.

Only the forward coefficients enter the test. The approximating vectors
may change at every successful truncation. A residual of one half in
weighted absolute sum is allowed, including an error at the constant term.
The proof absorbs this error at a maximal weighted reciprocal coefficient.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R2_H2_R3

open Finset NumberField Metric Filter
open scoped Topology

private lemma geometric {r s C : ℝ} (hr : 0 ≤ r) (hrs : r < s)
    (a : ℕ → ℂ) (ha : ∀ j, ‖a j‖ * s^j ≤ C) :
    Summable (fun j => ‖a j‖ * r^j) := by
  have hs := hr.trans_lt hrs
  have h := summable_geometric_of_lt_one (div_nonneg hr hs.le) ((div_lt_one hs).mpr hrs)
  refine (h.mul_left C).of_nonneg_of_le (fun j => by positivity) ?_
  intro j
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc
    _ = ‖a j‖ * s^j * r^j := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (ha j) (pow_nonneg hr _)

private lemma forward_bound {G F : ℂ → ℂ} (hd : DifferentiableOn ℂ G (ball 0 1))
    (he : G =ᶠ[𝓝 0] F) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, ∀ j : ℕ, ‖iteratedDeriv j F 0 / (j.factorial : ℂ)‖ * s^j ≤ C := by
  have dc := hd.mono (closedBall_subset_ball hs1)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : ℂ) s).exists_bound_of_continuousOn dc.continuousOn
  have diff : DiffContOnCl ℂ G (ball 0 s) :=
    (dc.mono closure_ball_subset_closedBall).diffContOnCl
  refine ⟨C, fun j => ?_⟩
  have b := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hs diff
    (fun z hz => hC z (sphere_subset_closedBall hz))
  rw [← he.iteratedDeriv_eq j, norm_div, Complex.norm_natCast, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity), mul_comm C]
  exact (le_div_iff₀ (by positivity)).mp b

private lemma mul_coeff (A B : PowerSeries ℂ) (n : ℕ) :
    PowerSeries.coeff n (A*B) =
      ∑ i ∈ range (n+1), PowerSeries.coeff i A * PowerSeries.coeff (n-i) B := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i A * PowerSeries.coeff j B) n

/-- The local product is constant near the origin, so its normalized
derivatives give a formal inverse before any convergence argument. -/
private lemma inverse_series {F : ℂ → ℂ} (hf : AnalyticAt ℂ F 0) (h0 : F 0 ≠ 0) :
    PowerSeries.mk (fun j => iteratedDeriv j F 0 / j.factorial) *
      PowerSeries.mk (fun j => iteratedDeriv j (fun w => (F w)⁻¹) 0 / j.factorial) = 1 := by
  let G := fun w => (F w)⁻¹
  have hg : AnalyticAt ℂ G 0 := hf.inv h0
  have he : F * G =ᶠ[𝓝 0] fun _ => (1 : ℂ) := by
    filter_upwards [hf.continuousAt.eventually_ne h0] with w hw
    exact mul_inv_cancel₀ hw
  apply PowerSeries.ext
  intro n
  rw [mul_coeff, PowerSeries.coeff_one]
  simp only [PowerSeries.coeff_mk]
  trans iteratedDeriv n (F * G) 0 / (n.factorial : ℂ)
  · rw [iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, sum_div]
    apply sum_congr rfl
    intro i hi
    have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    rw [Nat.cast_choose ℂ (Nat.le_of_lt_succ (mem_range.mp hi))]
    dsimp only [G]
    field_simp
  · rw [he.iteratedDeriv_eq n, iteratedDeriv_const]
    cases n <;> simp

/-- A single finite fit bounds every exact inverse coefficient up to
the same cutoff. No consistency between different fits is required. -/
private lemma finite_bound {A B U : PowerSeries ℂ} (hi : A*B = 1)
    {s C : ℝ} (hs : 0 < s) {N : ℕ}
    (hu : ∀ j ≤ N, ‖PowerSeries.coeff j U‖ * s^j ≤ C)
    (hr : (∑ j ∈ range (N+1), ‖PowerSeries.coeff j (1 - A*U)‖ * s^j) ≤ 1/2) :
    ∀ j ≤ N, ‖PowerSeries.coeff j B‖ * s^j ≤ 2*C := by
  let R := 1 - A*U
  let w := fun j : ℕ => ‖PowerSeries.coeff j B‖ * s^j
  obtain ⟨k,hk,hm⟩ := exists_max_image (range (N+1)) w ⟨0, mem_range.mpr (by omega)⟩
  have hkN := Nat.le_of_lt_succ (mem_range.mp hk)
  have hw : 0 ≤ w k := by unfold w; positivity
  have he : B = U + R*B := by
    dsimp only [R]
    rw [sub_mul, one_mul, mul_comm A U, mul_assoc U A B, hi, mul_one]
    abel
  have hR : (∑ i ∈ range (k+1), ‖PowerSeries.coeff i R‖ * s^i) ≤ 1/2 := by
    refine le_trans ?_ hr
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => by positivity)
  have hb : ‖PowerSeries.coeff k (R*B)‖ * s^k ≤ (1/2) * w k := by
    rw [mul_coeff]
    refine le_trans (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hs.le k)) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hR hw)
    rw [sum_mul, sum_mul]
    apply sum_le_sum
    intro i hmem
    have hik := Nat.le_of_lt_succ (mem_range.mp hmem)
    have hm' := hm (k-i) (mem_range.mpr (by omega))
    rw [norm_mul]
    calc
      _ = (‖PowerSeries.coeff i R‖ * s^i) * w (k-i) := by
        unfold w
        rw [show s^k = s^i * s^(k-i) by rw [← pow_add, Nat.add_sub_of_le hik]]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm' (by positivity)
  have hpeak : w k ≤ C + 1/2 * w k := by
    unfold w at *
    conv_lhs => rw [he, map_add]
    refine le_trans (mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hs.le k)) ?_
    rw [add_mul]
    exact add_le_add (hu k hkN) hb
  intro j hj
  exact (hm j (mem_range.mpr (by omega))).trans (by linarith only [hpeak])

/-- Continue the forward germ, with no restriction on its zeros. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    let T := fun w : ℂ => (2+w)/(1-w)
    let d := Module.finrank ℚ K + 5
    let F := fun w : ℂ => (1-w)^d*((T w-1)*dedekindZeta K (T w))
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧ G =ᶠ[𝓝 0] F

/-- Approximate the first coordinate vector on arbitrarily large finite
lower triangular sections. Only entries up to N of the witness are read. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (s : ℝ), 0 < s → s < 1 →
    let T := fun w : ℂ => (2+w)/(1-w)
    let d := Module.finrank ℚ K + 5
    let F := fun w : ℂ => (1-w)^d*((T w-1)*dedekindZeta K (T w))
    let a := fun j : ℕ => iteratedDeriv j F 0 / j.factorial
    ∃ C : ℝ, ∀ L : ℕ, ∃ N ≥ L, ∃ u : ℕ → ℂ,
      (∀ j ≤ N, ‖u j‖ * s^j ≤ C) ∧
      (∑ j ∈ range (N+1), ‖(if j = 0 then (1 : ℂ) else 0) -
        ∑ i ∈ range (j+1), a i * u (j-i)‖ * s^j) ≤ 1/2

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R2.H2 := by
  intro extend fit K _ _ r hr hr1 T d F a b
  obtain ⟨G,hd,he⟩ := extend K
  change G =ᶠ[𝓝 0] F at he
  obtain ⟨s,hrs,hs1⟩ := exists_between hr1
  have hs := hr.trans_lt hrs
  obtain ⟨D,hD⟩ := forward_bound hd he hs hs1
  refine ⟨geometric hr hrs a hD, ?_⟩
  obtain ⟨C,hC⟩ := fit K s hs hs1
  apply geometric (C := 2*C) hr hrs b
  intro j
  obtain ⟨N,hj,u,hu,herr⟩ := hC j
  let A := PowerSeries.mk a
  let U := PowerSeries.mk u
  have hres : (∑ i ∈ range (N+1), ‖PowerSeries.coeff i (1 - A*U)‖ * s^i) ≤ 1/2 := by
    simp only [A, U, map_sub, PowerSeries.coeff_one, mul_coeff, PowerSeries.coeff_mk]
    exact herr
  have h0 : F 0 ≠ 0 := by
    intro hz
    have low := single_le_sum (f := fun i => ‖PowerSeries.coeff i (1 - A*U)‖ * s^i)
      (fun i _ => by positivity) (mem_range.mpr (Nat.zero_lt_succ N))
    have bad := low.trans hres
    norm_num [A, U, map_sub, PowerSeries.coeff_one, mul_coeff, PowerSeries.coeff_mk,
      a, hz] at bad
  have hf : AnalyticAt ℂ F 0 := (hd.analyticAt (ball_mem_nhds _ zero_lt_one)).congr he
  have hi : A * PowerSeries.mk b = 1 := inverse_series hf h0
  have hu' : ∀ i ≤ N, ‖PowerSeries.coeff i U‖ * s^i ≤ C := by
    simpa only [U, PowerSeries.coeff_mk] using hu
  simpa only [PowerSeries.coeff_mk] using finite_bound hi hs hu' hres j hj

end OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R2_H2_R3
