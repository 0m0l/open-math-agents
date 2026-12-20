import OMAReductions.R_Mandelbrot_MLC_R1_H2_R1
import Mathlib

/-!
# Conjugation symmetry and one-sided landing for Mandelbrot local connectivity

Reduces `Mandelbrot.MLC.R1.H2.R1.H2`. That statement asks that the rational landing points
`p q` converge to a single point along the canonical dyadic intervals around each irrational
angle `θ ∈ (0, 1)`. The reduction uses two facts.

1. Two-sided convergence from one-sided limits. A dyadic interval `I_n(θ)` of length `2⁻ⁿ`
   around `θ` contains no rational equal to `θ`. So it suffices to have a left limit (along
   rationals in `(θ - δ, θ)`) and a right limit (along rationals in `(θ, θ + δ)`) that agree.
2. Complex conjugation symmetry. The Mandelbrot set is invariant under `c ↦ conj c`, since the
   critical orbit of `conj c` is the conjugate of the critical orbit of `c`. Hence
   `F' = conj ∘ F ∘ conj` is again a normalized conformal map from `{1 < ‖z‖}` onto the complement
   of the Mandelbrot set, and its rational landing points are `p' q = conj (p (1 - q))`. A
   left limit at the angle `1 - θ` for `(F', p')` is the conjugate of a right limit at `θ` for
   `(F, p)`. So right limits come for free from left limits.

What remains is the existence of left-sided limits of rational landing points at irrational
angles (H1), and the agreement of the left and right limits whenever both exist (H2, no jump
across an irrational angle).
-/

namespace OMA.R_Mandelbrot_MLC_R1_H2_R1_H2_R1

open Mandelbrot Set Metric Filter Topology ComplexConjugate

/-- Left-sided limits: at every irrational angle `θ ∈ (0, 1)`, the landing points of the rational
rays with angles in `(θ - δ, θ)` converge as `δ → 0`. -/
def H1 : Prop :=
  ∀ (F : ℂ → ℂ) (p : Set.Icc (0 : ℚ) 1 → ℂ),
    (DifferentiableOn ℂ F {z : ℂ | 1 < ‖z‖} ∧
      Set.BijOn F {z : ℂ | 1 < ‖z‖} Mandelbrot.mandelbrotSetᶜ ∧
      Filter.Tendsto (fun z : ℂ => F z / z) (Bornology.cobounded ℂ) (nhds 1)) →
    (∀ q : Set.Icc (0 : ℚ) 1,
      Filter.Tendsto
        (fun k : ℕ => F ((1 + 1 / ((k : ℂ) + 1)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((q : ℚ) : ℂ))))
        Filter.atTop (nhds (p q))) →
    ∀ θ ∈ Set.Ioo (0 : ℝ) 1, Irrational θ →
      ∃ c : ℂ, ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ q : Set.Icc (0 : ℚ) 1,
        ((q : ℚ) : ℝ) ∈ Set.Ioo (θ - δ) θ → dist (p q) c < 1 / ((k : ℝ) + 1)

/-- No jump: at an irrational angle `θ ∈ (0, 1)`, a left limit and a right limit of the rational
landing points coincide whenever both exist. -/
def H2 : Prop :=
  ∀ (F : ℂ → ℂ) (p : Set.Icc (0 : ℚ) 1 → ℂ),
    (DifferentiableOn ℂ F {z : ℂ | 1 < ‖z‖} ∧
      Set.BijOn F {z : ℂ | 1 < ‖z‖} Mandelbrot.mandelbrotSetᶜ ∧
      Filter.Tendsto (fun z : ℂ => F z / z) (Bornology.cobounded ℂ) (nhds 1)) →
    (∀ q : Set.Icc (0 : ℚ) 1,
      Filter.Tendsto
        (fun k : ℕ => F ((1 + 1 / ((k : ℂ) + 1)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((q : ℚ) : ℂ))))
        Filter.atTop (nhds (p q))) →
    ∀ θ ∈ Set.Ioo (0 : ℝ) 1, Irrational θ → ∀ c₁ c₂ : ℂ,
      (∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ q : Set.Icc (0 : ℚ) 1,
        ((q : ℚ) : ℝ) ∈ Set.Ioo (θ - δ) θ → dist (p q) c₁ < 1 / ((k : ℝ) + 1)) →
      (∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ q : Set.Icc (0 : ℚ) 1,
        ((q : ℚ) : ℝ) ∈ Set.Ioo θ (θ + δ) → dist (p q) c₂ < 1 / ((k : ℝ) + 1)) →
      c₁ = c₂

/-- The critical orbit of `conj c` is the conjugate of the critical orbit of `c`. -/
theorem orbit_conj (c : ℂ) (k : ℕ) :
    (fun z : ℂ => z ^ 2 + conj c)^[k] 0 = conj ((fun z : ℂ => z ^ 2 + c)^[k] 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp [map_add, map_pow]

/-- The Mandelbrot set is invariant under complex conjugation. -/
theorem conj_mem_iff (c : ℂ) : conj c ∈ mandelbrotSet ↔ c ∈ mandelbrotSet := by
  rw [mandelbrotSet_eq]
  simp only [Set.mem_ofPred_eq, orbit_conj, Complex.norm_conj]

/-- The angle reflection `q ↦ 1 - q` of `[0, 1] ∩ ℚ`. -/
private def refl (q : Set.Icc (0 : ℚ) 1) : Set.Icc (0 : ℚ) 1 :=
  ⟨1 - (q : ℚ), by constructor <;> linarith [q.2.1, q.2.2]⟩

private theorem refl_refl (q : Set.Icc (0 : ℚ) 1) : refl (refl q) = q :=
  Subtype.ext (by simp [refl])

private theorem refl_cast (q : Set.Icc (0 : ℚ) 1) :
    (((refl q : Set.Icc (0 : ℚ) 1) : ℚ) : ℝ) = 1 - ((q : ℚ) : ℝ) := by
  simp [refl]

/-- Conjugating a ray point at angle `q` gives the ray point at angle `1 - q`. -/
theorem conj_ray_point (k : ℕ) (q : ℚ) :
    conj ((1 + 1 / ((k : ℂ) + 1)) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (q : ℂ))) =
      (1 + 1 / ((k : ℂ) + 1)) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((1 - q : ℚ)) : ℂ)) := by
  rw [map_mul, ← Complex.exp_conj]
  have h1 : conj (1 + 1 / ((k : ℂ) + 1)) = 1 + 1 / ((k : ℂ) + 1) := by
    simp [map_add]
  have h2 : conj (2 * (Real.pi : ℂ) * Complex.I * (q : ℂ)) =
      -(2 * (Real.pi : ℂ) * Complex.I * (q : ℂ)) := by
    simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  have h3 : 2 * (Real.pi : ℂ) * Complex.I * (((1 - q : ℚ)) : ℂ) =
      -(2 * (Real.pi : ℂ) * Complex.I * (q : ℂ)) + 2 * (Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, h2, h3, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- The conjugated exterior map `conj ∘ F ∘ conj` satisfies the same normalization. -/
theorem conj_map_data {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {z : ℂ | 1 < ‖z‖} ∧
      Set.BijOn F {z : ℂ | 1 < ‖z‖} Mandelbrot.mandelbrotSetᶜ ∧
      Filter.Tendsto (fun z : ℂ => F z / z) (Bornology.cobounded ℂ) (nhds 1)) :
    DifferentiableOn ℂ (fun z => conj (F (conj z))) {z : ℂ | 1 < ‖z‖} ∧
      Set.BijOn (fun z => conj (F (conj z))) {z : ℂ | 1 < ‖z‖} Mandelbrot.mandelbrotSetᶜ ∧
      Filter.Tendsto (fun z : ℂ => conj (F (conj z)) / z) (Bornology.cobounded ℂ) (nhds 1) := by
  obtain ⟨hd, hb, ht⟩ := hF
  have hopen : IsOpen {z : ℂ | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro z hz
    have hz' : conj z ∈ {z : ℂ | 1 < ‖z‖} := by
      simpa [Complex.norm_conj] using hz
    have hda : DifferentiableAt ℂ F (conj z) := hd.differentiableAt (hopen.mem_nhds hz')
    have h := hda.conj_conj
    rw [Complex.conj_conj] at h
    exact h.differentiableWithinAt
  · intro z hz
    have hz' : conj z ∈ {z : ℂ | 1 < ‖z‖} := by
      simpa [Complex.norm_conj] using hz
    have hm := hb.mapsTo hz'
    simp only [Set.mem_compl_iff] at hm ⊢
    rwa [conj_mem_iff]
  · intro a ha b hb' hab
    have ha' : conj a ∈ {z : ℂ | 1 < ‖z‖} := by
      simpa [Complex.norm_conj] using ha
    have hb'' : conj b ∈ {z : ℂ | 1 < ‖z‖} := by
      simpa [Complex.norm_conj] using hb'
    have h1 : F (conj a) = F (conj b) := (starRingEnd ℂ).injective hab
    have h2 : conj a = conj b := hb.injOn ha' hb'' h1
    exact (starRingEnd ℂ).injective h2
  · intro w hw
    have hw' : conj w ∈ Mandelbrot.mandelbrotSetᶜ := by
      simp only [Set.mem_compl_iff] at hw ⊢
      rwa [conj_mem_iff]
    obtain ⟨z, hz, hFz⟩ := hb.surjOn hw'
    refine ⟨conj z, by simpa [Complex.norm_conj] using hz, ?_⟩
    simp only [Complex.conj_conj, hFz]
  · have hc : Tendsto (fun z : ℂ => conj z) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      simpa [Complex.norm_conj] using (tendsto_norm_cobounded_atTop (E := ℂ))
    have h1 := ((Complex.continuous_conj.tendsto 1).comp (ht.comp hc))
    rw [map_one] at h1
    refine h1.congr fun z => ?_
    simp [Function.comp_def, map_div₀]

theorem main : H1 → H2 → OMA.R_Mandelbrot_MLC_R1_H2_R1.H2 := by
  intro h1 h2 F p hF hland θ hθ hirr
  obtain ⟨c₁, hc₁⟩ := h1 F p hF hland θ hθ hirr
  -- the conjugated data
  have hF' := conj_map_data hF
  have hland' : ∀ q : Set.Icc (0 : ℚ) 1,
      Filter.Tendsto
        (fun k : ℕ => (fun z => conj (F (conj z))) ((1 + 1 / ((k : ℂ) + 1)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((q : ℚ) : ℂ))))
        Filter.atTop (nhds (conj (p (refl q)))) := by
    intro q
    have h := (Complex.continuous_conj.tendsto _).comp (hland (refl q))
    refine h.congr fun k => ?_
    simp only [Function.comp_apply]
    rw [conj_ray_point k (q : ℚ)]
    rfl
  have hθ' : 1 - θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hirr' : Irrational (1 - θ) := by
    rintro ⟨r, hr⟩
    exact hirr ⟨1 - r, by push_cast; linarith⟩
  obtain ⟨c', hc'⟩ := h1 _ _ hF' hland' (1 - θ) hθ' hirr'
  have hc₂ : ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ q : Set.Icc (0 : ℚ) 1,
      ((q : ℚ) : ℝ) ∈ Set.Ioo θ (θ + δ) → dist (p q) (conj c') < 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨δ, hδ, h⟩ := hc' k
    refine ⟨δ, hδ, fun q hq => ?_⟩
    have hmem : (((refl q : Set.Icc (0 : ℚ) 1) : ℚ) : ℝ) ∈ Set.Ioo (1 - θ - δ) (1 - θ) := by
      rw [refl_cast]
      exact ⟨by linarith [hq.2], by linarith [hq.1]⟩
    have h' := h (refl q) hmem
    rw [refl_refl, Complex.dist_conj_comm] at h'
    exact h'
  have heq : c₁ = conj c' := h2 F p hF hland θ hθ hirr c₁ (conj c') hc₁ hc₂
  refine ⟨c₁, fun k => ?_⟩
  obtain ⟨δ₁, hδ₁, hl⟩ := hc₁ k
  obtain ⟨δ₂, hδ₂, hr⟩ := hc₂ k
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (lt_min hδ₁ hδ₂) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨n, fun q hq => ?_⟩
  set a : ℕ := ⌊(2 : ℝ) ^ n * θ⌋₊
  have hD : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have ha_le : (a : ℝ) ≤ (2 : ℝ) ^ n * θ := Nat.floor_le (mul_nonneg hD.le hθ.1.le)
  have ha_lt : (2 : ℝ) ^ n * θ < (a : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlo : (a : ℝ) / 2 ^ n ≤ θ := by
    rw [div_le_iff₀ hD]; linarith
  have hhi : θ < ((a : ℝ) + 1) / 2 ^ n := by
    rw [lt_div_iff₀ hD]; linarith
  have hsplit : ((a : ℝ) + 1) / 2 ^ n = (a : ℝ) / 2 ^ n + (1 / 2 : ℝ) ^ n := by
    rw [add_div, div_pow, one_pow]
  have hm1 := min_le_left δ₁ δ₂
  have hm2 := min_le_right δ₁ δ₂
  have hne : ((q : ℚ) : ℝ) ≠ θ := fun h => hirr.ne_rat (q : ℚ) h.symm
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hl q ⟨by linarith [hq.1], hlt⟩
  · rw [heq]
    exact hr q ⟨hgt, by linarith [hq.2]⟩

end OMA.R_Mandelbrot_MLC_R1_H2_R1_H2_R1
