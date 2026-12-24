import OMAStatements.S_mo_215685
import Mathlib
open Real
open MeasureTheory Filter Set OMA.S_mo_215685
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_215685.main := by
  intro f hf hc
  refine ⟨hf.continuous.memLp_of_hasCompactSupport hc, ?_⟩
  intro hn
  have scale (t : ℝ) (ht : 0 < t) : mass (dil f t) = √ t * mass f := by
    unfold mass dil
    simp only [abs_mul, abs_inv, abs_of_pos ht, sqrt_mul (inv_nonneg.mpr ht.le), sqrt_inv, integral_const_mul]
    rw [Measure.integral_comp_mul_left (fun y => √ |f y|)]
    simp only [inv_inv, abs_of_pos ht, smul_eq_mul]
    have hz := (sqrt_pos_of_pos ht).ne'
    field_simp
    ring_nf
    simp [sq_sqrt ht.le]
    ring
  have hg : Continuous (fun x => √ |f x|) := hf.continuous.abs.sqrt
  have hs : HasCompactSupport (fun x => √ |f x|) := hc.comp_left (g := fun y : ℝ => √ |y|) (by simp)
  have hex : ∃ x, f x ≠ 0 := by
    by_contra! h
    simp [h] at hn
  obtain ⟨x,hx⟩ := hex
  have hp : 0 < mass f := hg.integral_pos_of_hasCompactSupport_nonneg_nonzero hs (fun _ => sqrt_nonneg _) (sqrt_pos_of_pos (abs_pos.mpr hx)).ne'
  constructor
  · have hlim := (continuous_sqrt.continuousAt (x := 0)).mul_const (mass f)
    apply Tendsto.congr' _ ((by simpa using hlim.tendsto : Tendsto (fun t => √ t * mass f) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with t ht using (scale t ht).symm
  · rintro ⟨b,hb⟩
    let a := |b / mass f| + 1
    have ha : 0 < a := by dsimp [a]; positivity
    have hh := hb (Set.mem_range_self (⟨a^2, sq_pos_of_pos ha⟩ : {t : ℝ // 0 < t}))
    change mass (dil f (a^2)) ≤ b at hh
    rw [scale _ (sq_pos_of_pos ha), sqrt_sq ha.le] at hh
    have hl : b / mass f < a := by dsimp [a]; linarith [le_abs_self (b / mass f)]
    linarith [(div_lt_iff₀ hp).mp hl]
