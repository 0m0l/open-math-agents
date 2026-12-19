import FormalConjectures.GreensOpenProblems.«41»
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Disk–exterior reduction for Green's pyjama problem

A finite angular grid covers the disk with the central strip. The remaining
hypothesis concerns a single family of full pyjama sets covering its exterior.
-/

namespace OMA.R_Green41_green_41_variants_polynomial_bound_R2

open Complex Set Pointwise Green41

-- Credit: @bigdegenenergy.

/-- The closed disk can be covered by rotating only the central strip. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ A : Finset ℝ, (A.card : ℝ) ≤ 9 / ε ^ (2 : ℕ) ∧
      {z : ℂ | ‖z‖ ≤ ε⁻¹} ⊆ ⋃ θ ∈ A, exp (θ * I) • {z : ℂ | |z.re| ≤ ε}

/-- The open remainder: one polynomial-size family covers the entire exterior at once. -/
def H2 : Prop :=
  ∃ C : ℝ, ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀,
    ∃ B : Finset ℝ, (B.card : ℝ) ≤ ε ^ (-C) ∧
      {z : ℂ | ε⁻¹ < ‖z‖} ⊆ ⋃ θ ∈ B, exp (θ * I) • pyjamaSet ε

/-- Round the argument down on a grid of mesh `ε²`, then offset by `π / 2` so
that undoing the selected rotation places the point near the imaginary axis. -/
theorem disk_cover : H1 := by
  classical
  intro ε hε hε₁
  let d : ℝ := ε ^ (2 : ℕ)
  have hd : 0 < d := pow_pos hε _
  have hd₁ : d ≤ 1 := by
    dsimp [d]
    nlinarith
  let N := ⌈2 * Real.pi / d⌉₊
  let angle (k : ℕ) : ℝ := -Real.pi + k * d - Real.pi / 2
  refine ⟨(Finset.range (N + 1)).image angle, ?_, ?_⟩
  · have hcard : ((Finset.range (N + 1)).image angle).card ≤ N + 1 :=
      Finset.card_image_le.trans_eq (Finset.card_range _)
    have hN : (N : ℝ) < 2 * Real.pi / d + 1 := Nat.ceil_lt_add_one (by positivity)
    have hbound : (N : ℝ) + 1 ≤ 9 / d := by
      have hNd := (lt_div_iff₀ hd).mp (show (N : ℝ) - 1 < 2 * Real.pi / d by linarith)
      apply (le_div_iff₀ hd).mpr
      linarith [Real.pi_lt_d2]
    exact (show (((Finset.range (N + 1)).image angle).card : ℝ) ≤ (N : ℝ) + 1 by
      exact_mod_cast hcard).trans hbound
  · intro z hz
    change ‖z‖ ≤ ε⁻¹ at hz
    let t : ℝ := (arg z + Real.pi) / d
    have ht : 0 ≤ t := div_nonneg (by linarith [neg_pi_lt_arg z]) hd.le
    let k := ⌊t⌋₊
    have hk : k ≤ N := by
      apply Nat.floor_le_of_le
      exact ((div_le_div_iff_of_pos_right hd).mpr (by linarith [arg_le_pi z])).trans
        (Nat.le_ceil (2 * Real.pi / d))
    let θ := angle k
    have hθ : θ ∈ (Finset.range (N + 1)).image angle :=
      Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩
    let q : ℝ := arg z - θ - Real.pi / 2
    have hf₁ := Nat.floor_le ht
    have hf₂ := Nat.lt_floor_add_one t
    change (k : ℝ) ≤ (arg z + Real.pi) / d at hf₁
    change (arg z + Real.pi) / d < (k : ℝ) + 1 at hf₂
    have hq₀ : 0 ≤ q := by
      have := (le_div_iff₀ hd).mp hf₁
      dsimp [q, θ, angle]
      linarith
    have hq₁ : q ≤ d := by
      have := (div_lt_iff₀ hd).mp hf₂
      dsimp [q, θ, angle]
      linarith
    let w : ℂ := (‖z‖ : ℂ) * exp ((↑(arg z - θ) : ℂ) * I)
    have hw : |w.re| ≤ ε := by
      have harg : arg z - θ = q + Real.pi / 2 := by dsimp [q]; ring
      have hsin : |Real.sin q| ≤ d := Real.abs_sin_le_abs.trans (by rwa [abs_of_nonneg hq₀])
      change |(((‖z‖ : ℝ) : ℂ) * exp ((↑(arg z - θ) : ℂ) * I)).re| ≤ ε
      rw [Complex.re_ofReal_mul, exp_ofReal_mul_I_re, harg, Real.cos_add_pi_div_two,
        abs_mul, abs_norm, abs_neg]
      calc
        ‖z‖ * |Real.sin q| ≤ ε⁻¹ * d :=
          mul_le_mul hz hsin (abs_nonneg _) (inv_nonneg.mpr hε.le)
        _ = ε := by dsimp [d]; field_simp
    have hwz : exp (θ * I) • w = z := by
      change exp (θ * I) * ((‖z‖ : ℂ) * exp ((↑(arg z - θ) : ℂ) * I)) = z
      rw [mul_left_comm, ← Complex.exp_add]
      have he : (θ : ℂ) * I + (↑(arg z - θ) : ℂ) * I = (arg z : ℂ) * I := by
        push_cast
        ring
      rw [he, norm_mul_exp_arg_mul_I]
    exact mem_iUnion.mpr ⟨θ, mem_iUnion.mpr ⟨hθ, mem_smul_set.mpr ⟨w, hw, hwz⟩⟩⟩

/-- Joining the two angle sets gives a candidate for the infimum. On `ε ≤ 1/10`,
increasing the larger exponent by one absorbs the total prefactor of ten. -/
theorem main : H1 → H2 → type_of% @Green41.green_41.variants.polynomial_bound := by
  classical
  intro disk exterior
  obtain ⟨C, ε₀, hε₀, hExterior⟩ := exterior
  let M : ℝ := max 2 C
  refine ⟨M + 1, min ε₀ (1 / 10), lt_min hε₀ (by norm_num), ?_⟩
  intro ε hε
  have hpos : 0 < ε := hε.1
  have hsmall : ε ≤ 1 / 10 := hε.2.trans (min_le_right _ _)
  have hone : ε ≤ 1 := hsmall.trans (by norm_num)
  obtain ⟨A, hA, hdisk⟩ := disk ε hpos hone
  obtain ⟨B, hB, hout⟩ := hExterior ε ⟨hpos, hε.2.trans (min_le_left _ _)⟩
  have hcover : (A ∪ B).card ∈ coveringCopies ε := by
    refine ⟨A ∪ B, rfl, eq_univ_of_forall ?_⟩
    intro z
    by_cases hz : ‖z‖ ≤ ε⁻¹
    · obtain ⟨θ, hθ⟩ := mem_iUnion.mp (hdisk hz)
      obtain ⟨hθA, hrot⟩ := mem_iUnion.mp hθ
      obtain ⟨w, hw, he⟩ := mem_smul_set.mp hrot
      have hwp : w ∈ pyjamaSet ε := ⟨0, by simpa using hw⟩
      exact mem_iUnion.mpr ⟨θ, mem_iUnion.mpr
        ⟨Finset.mem_union.mpr (Or.inl hθA), mem_smul_set.mpr ⟨w, hwp, he⟩⟩⟩
    · obtain ⟨θ, hθ⟩ := mem_iUnion.mp (hout (lt_of_not_ge hz))
      obtain ⟨hθB, hrot⟩ := mem_iUnion.mp hθ
      exact mem_iUnion.mpr ⟨θ, mem_iUnion.mpr ⟨Finset.mem_union.mpr (Or.inr hθB), hrot⟩⟩
  have hmin : minCopies ε ≤ (A ∪ B).card := Nat.sInf_le hcover
  have hcard : ((A ∪ B).card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast Finset.card_union_le A B
  have hpow₂ : (ε ^ (2 : ℕ))⁻¹ ≤ ε ^ (-M) := by
    rw [← Real.rpow_natCast ε 2, Nat.cast_ofNat, ← Real.rpow_neg hpos.le]
    exact Real.rpow_le_rpow_of_exponent_ge hpos hone (neg_le_neg (le_max_left 2 C))
  have hpowC : ε ^ (-C) ≤ ε ^ (-M) :=
    Real.rpow_le_rpow_of_exponent_ge hpos hone (neg_le_neg (le_max_right 2 C))
  have hinv : (10 : ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 10) hpos]
    norm_num
    exact hsmall
  calc
    (minCopies ε : ℝ) ≤ ((A ∪ B).card : ℝ) := by exact_mod_cast hmin
    _ ≤ (A.card : ℝ) + (B.card : ℝ) := hcard
    _ ≤ 9 / ε ^ (2 : ℕ) + ε ^ (-C) := add_le_add hA hB
    _ ≤ 10 * ε ^ (-M) := by
      rw [div_eq_mul_inv]
      linarith [mul_le_mul_of_nonneg_left hpow₂ (by norm_num : (0 : ℝ) ≤ 9)]
    _ ≤ ε ^ (-(M + 1)) := by
      rw [show -(M + 1) = -M + -(1 : ℝ) by ring, Real.rpow_add hpos,
        Real.rpow_neg hpos.le (1 : ℝ), Real.rpow_one, mul_comm (ε ^ (-M))]
      exact mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg hpos.le _)

end OMA.R_Green41_green_41_variants_polynomial_bound_R2
