import OMAReductions.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R1
import Mathlib

/-!
# Dihedral symmetry reduction for the area of the Multibrot frontier

Reduces `Mandelbrot.volume_frontier_multibrotSet_eq_zero.R1.H2`: for `n ≥ 2` the frontier of
`multibrotSet n` has Lebesgue measure zero.

If `ω ^ (n - 1) = 1` then `(ω z) ^ n + ω c = ω (z ^ n + c)`, so the critical orbit of `ω c`
is `ω` times the critical orbit of `c`. Likewise the critical orbit of `conj c` is the
conjugate of that of `c`. So rotations by `(n - 1)`-th roots of unity and complex
conjugation map `multibrotSet n` onto itself. Being homeomorphisms of `ℂ`, they also map
its frontier onto itself. Together they generate a dihedral group of order `2 (n - 1)`, and
the closed sector `0 ≤ arg x ≤ π / (n - 1)` is a fundamental domain.

Every frontier point is therefore the image of a frontier point of the sector under one of
countably many maps `s ↦ ω s` or `s ↦ ω conj s`. These maps are `ℝ`-linear, so they send
Lebesgue-null sets to Lebesgue-null sets. Hence it is enough to prove that the part of the
frontier lying in the fundamental domain is null:
* H1: the Mandelbrot set (`n = 2`), frontier in the closed upper half-plane;
* H2: `n ≥ 3`, frontier in the sector of opening `π / (n - 1)`, which is `n - 1` times
  thinner than the upper half-plane.
-/

namespace OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R1_H2_R2

open MeasureTheory Mandelbrot Metric Set Complex Real

/-- Rotation by the `k`-th power of the primitive `(n - 1)`-th root of unity. -/
private noncomputable def rotE (n : ℕ) (k : ℤ) : ℂ :=
  Complex.exp ((((k : ℝ) * (2 * π / ((n : ℝ) - 1)) : ℝ) : ℂ) * I)

private theorem rotE_norm (n : ℕ) (k : ℤ) : ‖rotE n k‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem rotE_pow {n : ℕ} (hn : 2 ≤ n) (k : ℤ) : rotE n k ^ (n - 1) = 1 := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  unfold rotE
  rw [← Complex.exp_nat_mul]
  have hne : (n : ℂ) - 1 ≠ 0 := by
    have : ((n : ℝ) - 1 : ℝ) ≠ 0 := hn1.ne'
    exact_mod_cast this
  have : ((n - 1 : ℕ) : ℂ) * ((((k : ℝ) * (2 * π / ((n : ℝ) - 1)) : ℝ) : ℂ) * I) =
      k * (2 * π * I) := by
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)]
    have hcancel : ((n : ℂ) - 1) * (2 * (π : ℂ) / ((n : ℂ) - 1)) = 2 * π :=
      mul_div_cancel₀ _ hne
    linear_combination ((k : ℂ) * I) * hcancel
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

/-- `ℝ`-linear images of Lebesgue-null sets are null. -/
private theorem image_null {A : Set ℂ} (hA : volume A = 0) (f : ℂ →ₗ[ℝ] ℂ) (g : ℂ → ℂ)
    (hg : ∀ z, g z = f z) : volume (g '' A) = 0 := by
  have : g = ⇑f := funext hg
  rw [this, MeasureTheory.Measure.addHaar_image_linearMap, hA, mul_zero]

private theorem null_rot {A : Set ℂ} (hA : volume A = 0) (e : ℂ) :
    volume ((fun s => e * s) '' A) = 0 :=
  image_null hA (e • LinearMap.id) _ (fun z => by simp)

private theorem null_rot_conj {A : Set ℂ} (hA : volume A = 0) (e : ℂ) :
    volume ((fun s => e * (starRingEnd ℂ) s) '' A) = 0 :=
  image_null hA (e • Complex.conjAe.toLinearMap) _ (fun z => by simp)

/-- Rotating the parameter by an `(n - 1)`-th root of unity rotates the critical orbit. -/
private theorem orbit_rot {n : ℕ} (hn : 1 ≤ n) {ω : ℂ} (hω : ω ^ (n - 1) = 1) (c : ℂ) (k : ℕ) :
    (fun z : ℂ => z ^ n + ω * c)^[k] 0 = ω * (fun z : ℂ => z ^ n + c)^[k] 0 := by
  have hωn : ω ^ n = ω := by
    rw [← Nat.sub_add_cancel hn, pow_succ, hω, one_mul]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, mul_pow, hωn]
    ring

/-- Conjugating the parameter conjugates the critical orbit. -/
private theorem orbit_conj (n : ℕ) (c : ℂ) (k : ℕ) :
    (fun z : ℂ => z ^ n + (starRingEnd ℂ) c)^[k] 0 =
      (starRingEnd ℂ) ((fun z : ℂ => z ^ n + c)^[k] 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_add, map_pow]

private theorem mem_rot {n : ℕ} (hn : 2 ≤ n) {ω : ℂ} (hω1 : ‖ω‖ = 1) (hω : ω ^ (n - 1) = 1)
    (c : ℂ) : ω * c ∈ multibrotSet n ↔ c ∈ multibrotSet n := by
  simp only [multibrotSet_eq hn, mem_ofPred_eq, orbit_rot (by omega) hω, norm_mul, hω1,
    one_mul]

private theorem mem_conj {n : ℕ} (hn : 2 ≤ n) (c : ℂ) :
    (starRingEnd ℂ) c ∈ multibrotSet n ↔ c ∈ multibrotSet n := by
  simp only [multibrotSet_eq hn, mem_ofPred_eq, orbit_conj, Complex.norm_conj]

/-- The frontier is invariant under the rotations. -/
private theorem frontier_rot {n : ℕ} (hn : 2 ≤ n) {ω : ℂ} (hω1 : ‖ω‖ = 1)
    (hω : ω ^ (n - 1) = 1) {s : ℂ} (h : ω * s ∈ frontier (multibrotSet n)) :
    s ∈ frontier (multibrotSet n) := by
  have hω0 : ω ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hω1
    exact zero_ne_one hω1
  let g : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ ω hω0
  have hpre : g ⁻¹' multibrotSet n = multibrotSet n := by
    ext z
    exact mem_rot hn hω1 hω z
  have hs : s ∈ g ⁻¹' frontier (multibrotSet n) := h
  rwa [g.preimage_frontier, hpre] at hs

/-- The frontier is invariant under complex conjugation. -/
private theorem frontier_conj {n : ℕ} (hn : 2 ≤ n) {s : ℂ}
    (h : (starRingEnd ℂ) s ∈ frontier (multibrotSet n)) :
    s ∈ frontier (multibrotSet n) := by
  let g : ℂ ≃ₜ ℂ := Complex.conjCLE.toHomeomorph
  have hpre : g ⁻¹' multibrotSet n = multibrotSet n := by
    ext z
    exact mem_conj hn z
  have hs : s ∈ g ⁻¹' frontier (multibrotSet n) := h
  rwa [g.preimage_frontier, hpre] at hs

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
      ∃ k : ℤ, (c = rotE n k * s ∨ c = rotE n k * (starRingEnd ℂ) s) := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set α : ℝ := 2 * π / ((n : ℝ) - 1) with hα
  have hαpos : 0 < α := by positivity
  have hhalf : α / 2 = π / ((n : ℝ) - 1) := by rw [hα]; ring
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
  · refine ⟨(‖c‖ : ℂ) * Complex.exp ((φ : ℂ) * I), ⟨φ, hφ0, hhalf ▸ hcase, ?_⟩, k, Or.inl ?_⟩
    · rw [hnormpolar]
    · show c = Complex.exp ((((k : ℝ) * α : ℝ) : ℂ) * I) * _
      rw [exp_mul_polar]
      convert hc using 4
      rw [hφ]
      push_cast
      ring
  · replace hcase := not_le.mp hcase
    refine ⟨(‖c‖ : ℂ) * Complex.exp (((α - φ : ℝ) : ℂ) * I),
      ⟨α - φ, by linarith, by rw [← hhalf]; linarith, ?_⟩, k + 1, Or.inr ?_⟩
    · rw [hnormpolar]
    · show c = Complex.exp (((((k + 1 : ℤ) : ℝ) * α : ℝ) : ℂ) * I) * _
      have hconj : (starRingEnd ℂ) ((‖c‖ : ℂ) * Complex.exp (((α - φ : ℝ) : ℂ) * I)) =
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

/-- The Mandelbrot set: its frontier in the closed upper half-plane is null. -/
def H1 : Prop :=
  volume (frontier (multibrotSet 2) ∩ {x : ℂ | 0 ≤ x.im}) = 0

/-- The Multibrot sets with `n ≥ 3`: the frontier in the fundamental sector
`0 ≤ arg x ≤ π / (n - 1)` is null. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    volume (frontier (multibrotSet n) ∩
      {x : ℂ | ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ Real.pi / ((n : ℝ) - 1) ∧
        x = (‖x‖ : ℂ) * Complex.exp (θ * Complex.I)}) = 0

theorem main : H1 → H2 → OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 3 with hlt | hn3
  · obtain rfl : n = 2 := by omega
    set A := frontier (multibrotSet 2) ∩ {x : ℂ | 0 ≤ x.im} with hAdef
    have hsub : frontier (multibrotSet 2) ⊆ A ∪ (fun s => (1 : ℂ) * (starRingEnd ℂ) s) '' A := by
      intro x hx
      by_cases him : 0 ≤ x.im
      · exact Or.inl ⟨hx, him⟩
      · refine Or.inr ⟨(starRingEnd ℂ) x, ⟨frontier_conj le_rfl (by rwa [Complex.conj_conj]), ?_⟩,
          by simp⟩
        show 0 ≤ ((starRingEnd ℂ) x).im
        rw [Complex.conj_im]
        linarith
    exact measure_mono_null hsub (measure_union_null h1 (null_rot_conj h1 1))
  · set A := frontier (multibrotSet n) ∩
      {x : ℂ | ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ Real.pi / ((n : ℝ) - 1) ∧
        x = (‖x‖ : ℂ) * Complex.exp (θ * Complex.I)} with hAdef
    have hA : volume A = 0 := h2 n hn3
    have hsub : frontier (multibrotSet n) ⊆
        ⋃ k : ℤ, ((fun s => rotE n k * s) '' A ∪
          (fun s => rotE n k * (starRingEnd ℂ) s) '' A) := by
      intro x hx
      obtain ⟨s, hsec, k, hk⟩ := sector hn3 x
      refine mem_iUnion.mpr ⟨k, ?_⟩
      rcases hk with rfl | rfl
      · exact Or.inl ⟨s, ⟨frontier_rot hn (rotE_norm n k) (rotE_pow hn k) hx, hsec⟩, rfl⟩
      · exact Or.inr ⟨s, ⟨frontier_conj hn (frontier_rot hn (rotE_norm n k) (rotE_pow hn k) hx),
          hsec⟩, rfl⟩
    exact measure_mono_null hsub (measure_iUnion_null fun k =>
      measure_union_null (null_rot hA _) (null_rot_conj hA _))

end OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R1_H2_R2
