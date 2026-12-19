import OMAReductions.R_Mandelbrot_MLC_general_exponent_R1_H2_R1
import Mathlib

/-!
# Rotational sector and frontier reduction for Multibrot local connectivity

Reduces `Mandelbrot.MLC_general_exponent.R1.H2.R1.H2`, the small preconnected
neighbourhood property at every point of `multibrotSet n` (`n ≥ 2`) in the closed upper
half-plane, by using two facts.

1. Interior points need no work. If `c` lies in the interior of `multibrotSet n`, a small
   ball around `c` is the required preconnected set. Only frontier points remain.
2. Rotational symmetry. If `ω ^ (n - 1) = 1`, then `(ω z) ^ n + ω c = ω (z ^ n + c)`, so the
   critical orbit of `ω c` is `ω` times the critical orbit of `c`. Hence `multibrotSet n` is
   invariant under rotation by the `(n - 1)`-th roots of unity, as well as under complex
   conjugation. Together these generate a dihedral group of order `2 (n - 1)` acting by
   isometries, and the sector `0 ≤ arg c ≤ π / (n - 1)` is a fundamental domain. The
   neighbourhood property transfers along any isometry preserving the set.

For `n = 2` the rotation group is trivial, so the remaining case is the frontier of the
Mandelbrot set in the upper half-plane (H1). For `n ≥ 3` it is the frontier of
`multibrotSet n` in the sector of opening `π / (n - 1)` (H2). That sector is `n - 1`
times thinner than the upper half-plane.
-/

namespace OMA.R_Mandelbrot_MLC_general_exponent_R1_H2_R1_H2_R1

open Mandelbrot Metric Set Complex Real

/-- The Mandelbrot set (`n = 2`): small preconnected neighbourhoods at frontier points
of the closed upper half-plane. -/
def H1 : Prop :=
  ∀ c : ℂ, c ∈ frontier (Mandelbrot.multibrotSet 2) → 0 ≤ c.im →
    ∀ m : ℕ, ∃ (U : Set ℂ) (δ : ℝ), 0 < δ ∧
      IsPreconnected U ∧
      Mandelbrot.multibrotSet 2 ∩ Metric.ball c δ ⊆ U ∧
      U ⊆ Mandelbrot.multibrotSet 2 ∩ Metric.ball c (1 / ((m : ℝ) + 1))

/-- The Multibrot sets with `n ≥ 3`: small preconnected neighbourhoods at frontier points
in the fundamental sector `0 ≤ arg c ≤ π / (n - 1)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ c : ℂ, c ∈ frontier (Mandelbrot.multibrotSet n) →
    ∀ θ : ℝ, 0 ≤ θ → θ ≤ Real.pi / ((n : ℝ) - 1) →
    c = (‖c‖ : ℂ) * Complex.exp (θ * Complex.I) →
    ∀ m : ℕ, ∃ (U : Set ℂ) (δ : ℝ), 0 < δ ∧
      IsPreconnected U ∧
      Mandelbrot.multibrotSet n ∩ Metric.ball c δ ⊆ U ∧
      U ⊆ Mandelbrot.multibrotSet n ∩ Metric.ball c (1 / ((m : ℝ) + 1))

/-- The neighbourhood property at a point. -/
private def Sandwich (n : ℕ) (c : ℂ) : Prop :=
  ∀ m : ℕ, ∃ (U : Set ℂ) (δ : ℝ), 0 < δ ∧
    IsPreconnected U ∧
    multibrotSet n ∩ ball c δ ⊆ U ∧
    U ⊆ multibrotSet n ∩ ball c (1 / ((m : ℝ) + 1))

/-- Rotating the parameter by an `(n - 1)`-th root of unity rotates the critical orbit. -/
theorem orbit_rot {n : ℕ} (hn : 1 ≤ n) {ω : ℂ} (hω : ω ^ (n - 1) = 1) (c : ℂ) (k : ℕ) :
    (fun z : ℂ => z ^ n + ω * c)^[k] 0 = ω * (fun z : ℂ => z ^ n + c)^[k] 0 := by
  have hωn : ω ^ n = ω := by
    rw [← Nat.sub_add_cancel hn, pow_succ, hω, one_mul]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, mul_pow, hωn]
    ring

/-- Conjugating the parameter conjugates the critical orbit. -/
theorem orbit_conj (n : ℕ) (c : ℂ) (k : ℕ) :
    (fun z : ℂ => z ^ n + (starRingEnd ℂ) c)^[k] 0 =
      (starRingEnd ℂ) ((fun z : ℂ => z ^ n + c)^[k] 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_add, map_pow]

theorem mem_rot {n : ℕ} (hn : 2 ≤ n) {ω : ℂ} (hω1 : ‖ω‖ = 1) (hω : ω ^ (n - 1) = 1)
    (c : ℂ) : ω * c ∈ multibrotSet n ↔ c ∈ multibrotSet n := by
  simp only [multibrotSet_eq hn, mem_ofPred_eq, orbit_rot (by omega) hω, norm_mul, hω1,
    one_mul]

theorem mem_conj {n : ℕ} (hn : 2 ≤ n) (c : ℂ) :
    (starRingEnd ℂ) c ∈ multibrotSet n ↔ c ∈ multibrotSet n := by
  simp only [multibrotSet_eq hn, mem_ofPred_eq, orbit_conj, Complex.norm_conj]

/-- The neighbourhood property moves along a surjective isometry preserving the set. -/
private theorem transfer {n : ℕ} {g : ℂ → ℂ} (hd : ∀ x y, dist (g x) (g y) = dist x y)
    (hs : Function.Surjective g) (hM : ∀ z, g z ∈ multibrotSet n ↔ z ∈ multibrotSet n)
    {c : ℂ} (h : Sandwich n c) : Sandwich n (g c) := by
  intro m
  obtain ⟨U, δ, hδ, hU, hlo, hhi⟩ := h m
  refine ⟨g '' U, δ, hδ, hU.image g (Isometry.of_dist_eq hd).continuous.continuousOn, ?_, ?_⟩
  · rintro w ⟨hwM, hwb⟩
    obtain ⟨z, rfl⟩ := hs w
    refine ⟨z, hlo ⟨(hM z).mp hwM, ?_⟩, rfl⟩
    rw [mem_ball, ← hd]
    exact hwb
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hzM, hzb⟩ := hhi hz
    refine ⟨(hM z).mpr hzM, ?_⟩
    rw [mem_ball, hd]
    exact hzb

private theorem transfer_rot {n : ℕ} (hn : 2 ≤ n) {ω : ℂ} (hω1 : ‖ω‖ = 1)
    (hω : ω ^ (n - 1) = 1) {c : ℂ} (h : Sandwich n c) : Sandwich n (ω * c) := by
  have hω0 : ω ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hω1
    exact zero_ne_one hω1
  refine transfer (g := fun z => ω * z) ?_ ?_ (mem_rot hn hω1 hω) h
  · intro x y
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, hω1, one_mul]
  · intro w
    exact ⟨ω⁻¹ * w, show ω * (ω⁻¹ * w) = w by rw [← mul_assoc, mul_inv_cancel₀ hω0, one_mul]⟩

private theorem transfer_conj {n : ℕ} (hn : 2 ≤ n) {c : ℂ} (h : Sandwich n c) :
    Sandwich n ((starRingEnd ℂ) c) := by
  refine transfer (g := fun z => (starRingEnd ℂ) z) ?_ ?_ (mem_conj hn) h
  · intro x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, Complex.norm_conj]
  · intro w
    exact ⟨(starRingEnd ℂ) w, Complex.conj_conj w⟩

/-- Interior points have arbitrarily small ball neighbourhoods inside the set. -/
private theorem sandwich_of_interior {n : ℕ} {c : ℂ}
    (hc : c ∈ interior (multibrotSet n)) : Sandwich n c := by
  intro m
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  have hr : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  refine ⟨ball c (min ε (1 / ((m : ℝ) + 1))), min ε (1 / ((m : ℝ) + 1)), lt_min hε hr,
    (convex_ball c _).isPreconnected, inter_subset_right, ?_⟩
  exact subset_inter ((ball_subset_ball (min_le_left _ _)).trans hball)
    (ball_subset_ball (min_le_right _ _))

private theorem interior_or_frontier {M : Set ℂ} {c : ℂ} (hc : c ∈ M) :
    c ∈ interior M ∨ c ∈ frontier M := by
  by_cases hi : c ∈ interior M
  · exact Or.inl hi
  · exact Or.inr ⟨subset_closure hc, hi⟩

private theorem exp_mul_polar (a b r : ℝ) :
    Complex.exp ((a : ℂ) * I) * ((r : ℂ) * Complex.exp ((b : ℂ) * I)) =
      (r : ℂ) * Complex.exp (((a + b : ℝ) : ℂ) * I) := by
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Every parameter is the image of a point of the fundamental sector under a rotation by
an `(n - 1)`-th root of unity, possibly composed with complex conjugation. -/
private theorem sector {n : ℕ} (hn : 3 ≤ n) (c : ℂ) :
    ∃ s : ℂ, (∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ π / ((n : ℝ) - 1) ∧
        s = (‖s‖ : ℂ) * Complex.exp (θ * I)) ∧
      ((∃ ω : ℂ, ‖ω‖ = 1 ∧ ω ^ (n - 1) = 1 ∧ c = ω * s) ∨
        (∃ ω : ℂ, ‖ω‖ = 1 ∧ ω ^ (n - 1) = 1 ∧ c = ω * (starRingEnd ℂ) s)) := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set α : ℝ := 2 * π / ((n : ℝ) - 1) with hα
  have hαpos : 0 < α := by positivity
  have hhalf : α / 2 = π / ((n : ℝ) - 1) := by rw [hα]; ring
  have hroot : ∀ j : ℤ, Complex.exp ((((j : ℝ) * α : ℝ) : ℂ) * I) ^ (n - 1) = 1 := by
    intro j
    rw [← Complex.exp_nat_mul]
    have hne : (n : ℂ) - 1 ≠ 0 := by
      have : ((n : ℝ) - 1 : ℝ) ≠ 0 := hn1.ne'
      exact_mod_cast this
    have : ((n - 1 : ℕ) : ℂ) * ((((j : ℝ) * α : ℝ) : ℂ) * I) = j * (2 * π * I) := by
      rw [hα]
      push_cast [Nat.cast_sub (show 1 ≤ n by omega)]
      have hcancel : ((n : ℂ) - 1) * (2 * (π : ℂ) / ((n : ℂ) - 1)) = 2 * π :=
        mul_div_cancel₀ _ hne
      linear_combination ((j : ℂ) * I) * hcancel
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  have hnorm : ∀ x : ℝ, ‖Complex.exp ((x : ℂ) * I)‖ = 1 := fun x =>
    Complex.norm_exp_ofReal_mul_I x
  set θ := Complex.arg c
  set k : ℤ := ⌊θ / α⌋
  set φ := θ - k * α with hφ
  have hφ0 : 0 ≤ φ := by
    have h1 : (k : ℝ) ≤ θ / α := Int.floor_le _
    have h2 : (k : ℝ) * α ≤ θ := by rwa [le_div_iff₀ hαpos] at h1
    linarith
  have hφ1 : φ < α := by
    have h1 : θ / α < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have h2 : θ < ((k : ℝ) + 1) * α := by rwa [div_lt_iff₀ hαpos] at h1
    linarith
  have hc : c = (‖c‖ : ℂ) * Complex.exp ((θ : ℂ) * I) :=
    (Complex.norm_mul_exp_arg_mul_I c).symm
  have hnormpolar : ∀ x : ℝ, ‖(‖c‖ : ℂ) * Complex.exp ((x : ℂ) * I)‖ = ‖c‖ := by
    intro x
    rw [norm_mul, hnorm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_norm]
  by_cases hcase : φ ≤ α / 2
  · refine ⟨(‖c‖ : ℂ) * Complex.exp ((φ : ℂ) * I), ⟨φ, hφ0, hhalf ▸ hcase, ?_⟩, Or.inl
      ⟨Complex.exp ((((k : ℝ) * α : ℝ) : ℂ) * I), hnorm _, hroot k, ?_⟩⟩
    · rw [hnormpolar]
    · rw [exp_mul_polar]
      convert hc using 4
      rw [hφ]
      push_cast
      ring
  · replace hcase := not_le.mp hcase
    refine ⟨(‖c‖ : ℂ) * Complex.exp (((α - φ : ℝ) : ℂ) * I),
      ⟨α - φ, by linarith, by rw [← hhalf]; linarith, ?_⟩, Or.inr
      ⟨Complex.exp (((((k + 1 : ℤ) : ℝ) * α : ℝ) : ℂ) * I), hnorm _, hroot (k + 1), ?_⟩⟩
    · rw [hnormpolar]
    · have hconj : (starRingEnd ℂ) ((‖c‖ : ℂ) * Complex.exp (((α - φ : ℝ) : ℂ) * I)) =
          (‖c‖ : ℂ) * Complex.exp (((φ - α : ℝ) : ℂ) * I) := by
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
          Complex.conj_I]
        congr 2
        push_cast
        ring
      rw [hconj, exp_mul_polar]
      convert hc using 4
      rw [hφ]
      push_cast
      ring

theorem main : H1 → H2 → OMA.R_Mandelbrot_MLC_general_exponent_R1_H2_R1.H2 := by
  intro h1 h2 n hn c hcM him
  suffices hS : Sandwich n c from hS
  rcases Nat.lt_or_ge n 3 with hlt | hn3
  · obtain rfl : n = 2 := by omega
    rcases interior_or_frontier hcM with hi | hf
    · exact sandwich_of_interior hi
    · exact h1 c hf him
  · obtain ⟨s, ⟨θ, hθ0, hθ1, hs⟩, hrel⟩ := sector hn3 c
    have hsM : s ∈ multibrotSet n := by
      rcases hrel with ⟨ω, hω1, hω, rfl⟩ | ⟨ω, hω1, hω, rfl⟩
      · exact (mem_rot hn hω1 hω s).mp hcM
      · exact (mem_conj hn s).mp ((mem_rot hn hω1 hω _).mp hcM)
    have hSs : Sandwich n s := by
      rcases interior_or_frontier hsM with hi | hf
      · exact sandwich_of_interior hi
      · exact h2 n hn3 s hf θ hθ0 hθ1 hs
    rcases hrel with ⟨ω, hω1, hω, rfl⟩ | ⟨ω, hω1, hω, rfl⟩
    · exact transfer_rot hn hω1 hω hSs
    · exact transfer_rot hn hω1 hω (transfer_conj hn hSs)

end OMA.R_Mandelbrot_MLC_general_exponent_R1_H2_R1_H2_R1
