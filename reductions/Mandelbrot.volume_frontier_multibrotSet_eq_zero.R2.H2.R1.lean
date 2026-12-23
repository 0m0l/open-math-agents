import OMAReductions.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R2
import Mathlib

/-!
# Dihedral symmetry reduction for the non-recurrent part of the Multibrot frontier

Reduces `Mandelbrot.volume_frontier_multibrotSet_eq_zero.R2.H2`: for `n ≥ 2` the set of
frontier parameters `c` of `multibrotSet n` whose critical orbit does not return arbitrarily
late and arbitrarily close to `0` has Lebesgue measure zero.

If `ω ^ (n - 1) = 1` then `(ω z) ^ n + ω c = ω (z ^ n + c)`, so the critical orbit of `ω c`
is `ω` times the critical orbit of `c`. Likewise the critical orbit of `conj c` is the
conjugate of that of `c`. These maps preserve the norm of every orbit point. So rotations by
`(n - 1)`-th roots of unity and complex conjugation preserve `multibrotSet n`, its frontier
(they are homeomorphisms of `ℂ`), and the (non-)recurrence condition. Together they generate a
dihedral group of order `2 (n - 1)`, and the closed sector `0 ≤ arg x ≤ π / (n - 1)` is a
fundamental domain.

Every non-recurrent frontier parameter is therefore the image of a non-recurrent frontier
parameter in the sector under one of countably many maps `s ↦ ω s` or `s ↦ ω conj s`. These
maps are
`ℝ`-linear, so they send Lebesgue-null sets to Lebesgue-null sets. Hence it suffices to treat
the fundamental domain:
* H1: the Mandelbrot set (`n = 2`), non-recurrent frontier parameters in the closed upper
  half-plane;
* H2: `n ≥ 3`, non-recurrent frontier parameters in the sector of opening `π / (n - 1)`.
-/

namespace OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R2_H2_R1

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

/-- The recurrence condition is invariant under the rotations. -/
private theorem rec_rot {n : ℕ} (hn : 2 ≤ n) {ω : ℂ} (hω1 : ‖ω‖ = 1) (hω : ω ^ (n - 1) = 1)
    {s : ℂ} (h : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N,
      ‖(fun z : ℂ => z ^ n + ω * s)^[k] 0‖ < ε) :
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N, ‖(fun z : ℂ => z ^ n + s)^[k] 0‖ < ε := by
  intro ε hε N
  obtain ⟨k, hk, hlt⟩ := h ε hε N
  refine ⟨k, hk, ?_⟩
  rwa [orbit_rot (by omega) hω, norm_mul, hω1, one_mul] at hlt

/-- Converse direction of `rec_rot`. -/
private theorem rec_rot' {n : ℕ} (hn : 2 ≤ n) {ω : ℂ} (hω1 : ‖ω‖ = 1) (hω : ω ^ (n - 1) = 1)
    {s : ℂ} (h : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N, ‖(fun z : ℂ => z ^ n + s)^[k] 0‖ < ε) :
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N,
      ‖(fun z : ℂ => z ^ n + ω * s)^[k] 0‖ < ε := by
  intro ε hε N
  obtain ⟨k, hk, hlt⟩ := h ε hε N
  refine ⟨k, hk, ?_⟩
  rwa [orbit_rot (by omega) hω, norm_mul, hω1, one_mul]

/-- The recurrence condition is invariant under complex conjugation. -/
private theorem rec_conj {n : ℕ} {s : ℂ} (h : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N,
      ‖(fun z : ℂ => z ^ n + (starRingEnd ℂ) s)^[k] 0‖ < ε) :
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N, ‖(fun z : ℂ => z ^ n + s)^[k] 0‖ < ε := by
  intro ε hε N
  obtain ⟨k, hk, hlt⟩ := h ε hε N
  refine ⟨k, hk, ?_⟩
  rwa [orbit_conj, Complex.norm_conj] at hlt

/-- The Mandelbrot set: non-recurrent frontier parameters in the closed upper half-plane form
a null set. -/
def H1 : Prop :=
  volume {c : ℂ | c ∈ frontier (multibrotSet 2) ∧
    ¬ (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N, ‖(fun z : ℂ => z ^ 2 + c)^[k] 0‖ < ε) ∧
    0 ≤ c.im} = 0

/-- The Multibrot sets with `n ≥ 3`: non-recurrent frontier parameters in the fundamental sector
`0 ≤ arg c ≤ π / (n - 1)` form a null set. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    volume {c : ℂ | c ∈ frontier (multibrotSet n) ∧
      ¬ (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N, ‖(fun z : ℂ => z ^ n + c)^[k] 0‖ < ε) ∧
      ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ Real.pi / ((n : ℝ) - 1) ∧
        c = (‖c‖ : ℂ) * Complex.exp (θ * Complex.I)} = 0

theorem main : H1 → H2 → OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R2.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 3 with hlt | hn3
  · obtain rfl : n = 2 := by omega
    set A := {c : ℂ | c ∈ frontier (multibrotSet 2) ∧
      ¬ (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N, ‖(fun z : ℂ => z ^ 2 + c)^[k] 0‖ < ε) ∧
      0 ≤ c.im} with hAdef
    have hsub : {c : ℂ | c ∈ frontier (multibrotSet 2) ∧
        ¬ ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N, ‖(fun z : ℂ => z ^ 2 + c)^[k] 0‖ < ε} ⊆
        A ∪ (fun s => (1 : ℂ) * (starRingEnd ℂ) s) '' A := by
      rintro x ⟨hx, hrec⟩
      by_cases him : 0 ≤ x.im
      · exact Or.inl ⟨hx, hrec, him⟩
      · refine Or.inr ⟨(starRingEnd ℂ) x, ⟨frontier_conj le_rfl (by rwa [Complex.conj_conj]),
          fun h => hrec (rec_conj h), ?_⟩, by simp⟩
        rw [Complex.conj_im]
        linarith
    exact measure_mono_null hsub (measure_union_null h1 (null_rot_conj h1 1))
  · set A := {c : ℂ | c ∈ frontier (multibrotSet n) ∧
      ¬ (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N, ‖(fun z : ℂ => z ^ n + c)^[k] 0‖ < ε) ∧
      ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ Real.pi / ((n : ℝ) - 1) ∧
        c = (‖c‖ : ℂ) * Complex.exp (θ * Complex.I)} with hAdef
    have hA : volume A = 0 := h2 n hn3
    have hsub : {c : ℂ | c ∈ frontier (multibrotSet n) ∧
        ¬ ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N, ‖(fun z : ℂ => z ^ n + c)^[k] 0‖ < ε} ⊆
        ⋃ k : ℤ, ((fun s => rotE n k * s) '' A ∪
          (fun s => rotE n k * (starRingEnd ℂ) s) '' A) := by
      rintro x ⟨hx, hrec⟩
      obtain ⟨s, hsec, k, hk⟩ := sector hn3 x
      refine mem_iUnion.mpr ⟨k, ?_⟩
      rcases hk with rfl | rfl
      · exact Or.inl ⟨s, ⟨frontier_rot hn (rotE_norm n k) (rotE_pow hn k) hx,
          fun h => hrec (rec_rot' hn (rotE_norm n k) (rotE_pow hn k) h), hsec⟩, rfl⟩
      · exact Or.inr ⟨s, ⟨frontier_conj hn (frontier_rot hn (rotE_norm n k) (rotE_pow hn k) hx),
          fun h => hrec (rec_rot' hn (rotE_norm n k) (rotE_pow hn k)
            (rec_conj (by rwa [Complex.conj_conj]))), hsec⟩, rfl⟩
    exact measure_mono_null hsub (measure_iUnion_null fun k =>
      measure_union_null (null_rot hA _) (null_rot_conj hA _))

end OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R2_H2_R1
