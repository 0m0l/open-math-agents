import OMAReductions.R_oeis_a338423_R1
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Proof of `OMA.R_oeis_a338423_R1.H1`

For `n ≥ 1`, a ray `(j, k)` (`j : Fin 4`, `k : Fin n`) hits another starting point iff
`2 * k = n`, `8 * k = 3 * n`, or `8 * k = 5 * n`. In those cases `trace j k` is a closed segment
between two starting points; otherwise it is a closed half-line. Two distinct traces either
coincide (opposite directions along the same bounded segment) or meet only inside `vertices n`
(a finite set). Removing `vertices n` splits each trace into finitely many open intervals
(all bounded) and, for each unbounded ray, one unbounded open half-line.
-/

namespace OMA.P_oeis_a338423_R1_H1

open OMA.S_oeis_a338423

private def cross (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

private lemma norm_source (j : Fin 4) : ‖source j‖ = 1 := by
  fin_cases j <;> simp [source]

private lemma source_ne_zero (j : Fin 4) : source j ≠ 0 := by
  fin_cases j <;> simp [source]

private lemma source_inj : Function.Injective source := by
  intro a b h
  fin_cases a <;> fin_cases b
  all_goals (try rfl)
  all_goals norm_num [source, Complex.ext_iff] at h

private lemma norm_exp_I_ofReal (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_direction {n : ℕ} (j : Fin 4) (k : Fin n) : ‖direction j k‖ = 1 := by
  simp only [direction, norm_mul, norm_source, norm_exp_I_ofReal, one_mul]

private lemma direction_ne_zero {n : ℕ} (j : Fin 4) (k : Fin n) : direction j k ≠ 0 := by
  intro h
  have := norm_direction j k
  rw [h, norm_zero] at this
  norm_num at this

private lemma dir_re_sq_add_im_sq {n : ℕ} (j : Fin 4) (k : Fin n) :
    (direction j k).re ^ 2 + (direction j k).im ^ 2 = 1 := by
  have h := congrArg (fun x : ℝ => x ^ 2) (norm_direction j k)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
  linarith [sq (direction j k).re, sq (direction j k).im]

private lemma direction_inj {n : ℕ} (hn : 0 < n) (j : Fin 4) :
    Function.Injective (@direction n j) := by
  intro k₁ k₂ h
  simp only [direction] at h
  have hexp := mul_left_cancel₀ (source_ne_zero j) h
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him := congrArg Complex.im hm
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul, add_zero, zero_add, Complex.add_im, Complex.intCast_im,
    Complex.mul_re, Complex.intCast_re, Complex.re_ofNat, Complex.im_ofNat] at him
  have him' : 2 * Real.pi * (k₁.val : ℝ) / (n : ℝ) =
      2 * Real.pi * (k₂.val : ℝ) / (n : ℝ) + (m : ℝ) * (2 * Real.pi) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using him
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hdiv : (k₁.val : ℝ) / (n : ℝ) = (k₂.val : ℝ) / (n : ℝ) + (m : ℝ) := by
    have := congrArg (fun x : ℝ => x / (2 * Real.pi)) him'
    field_simp [h2pi.ne'] at this ⊢
    linarith
  have hk1 : (0 : ℝ) ≤ (k₁.val : ℝ) / (n : ℝ) ∧ (k₁.val : ℝ) / (n : ℝ) < 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by exact_mod_cast hn)]
    exact_mod_cast k₁.isLt
  have hk2 : (0 : ℝ) ≤ (k₂.val : ℝ) / (n : ℝ) ∧ (k₂.val : ℝ) / (n : ℝ) < 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by exact_mod_cast hn)]
    exact_mod_cast k₂.isLt
  have hm0 : m = 0 := by
    have hlt1 : (-1 : ℝ) < (m : ℝ) := by linarith
    have hlt2 : (m : ℝ) < 1 := by linarith
    have hm1 : (-1 : ℤ) < m := by exact_mod_cast hlt1
    have hm2 : m < (1 : ℤ) := by exact_mod_cast hlt2
    omega
  subst hm0
  simp only [Int.cast_zero, add_zero] at hdiv
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hkeq : (k₁.val : ℝ) = (k₂.val : ℝ) := by
    field_simp [hn0] at hdiv
    exact hdiv
  exact Fin.ext (by exact_mod_cast hkeq)

private lemma source_div_cases {i j : Fin 4} (hij : i ≠ j) :
    source i / source j = -1 ∨ source i / source j = Complex.I ∨
      source i / source j = -Complex.I := by
  fin_cases i <;> fin_cases j
  all_goals (try exact absurd rfl hij)
  all_goals norm_num [source, Complex.ext_iff, div_eq_mul_inv]

private lemma exists_source_ratio (j : Fin 4) {w : ℂ}
    (hw : w = -1 ∨ w = Complex.I ∨ w = -Complex.I) :
    ∃ i : Fin 4, i ≠ j ∧ source i / source j = w := by
  fin_cases j <;> rcases hw with rfl | rfl | rfl
  · exact ⟨2, by decide, by norm_num [source, Complex.ext_iff]⟩
  · exact ⟨1, by decide, by norm_num [source, Complex.ext_iff, div_eq_mul_inv]⟩
  · exact ⟨3, by decide, by norm_num [source, Complex.ext_iff]⟩
  · exact ⟨3, by decide, by norm_num [source, Complex.ext_iff, div_eq_mul_inv]⟩
  · exact ⟨2, by decide, by norm_num [source, Complex.ext_iff, div_eq_mul_inv]⟩
  · exact ⟨0, by decide, by norm_num [source, Complex.ext_iff, div_eq_mul_inv]⟩
  · exact ⟨0, by decide, by norm_num [source, Complex.ext_iff]⟩
  · exact ⟨3, by decide, by norm_num [source, Complex.ext_iff]⟩
  · exact ⟨1, by decide, by norm_num [source, Complex.ext_iff, div_eq_mul_inv]⟩
  · exact ⟨1, by decide, by norm_num [source, Complex.ext_iff, div_eq_mul_inv]⟩
  · exact ⟨0, by decide, by norm_num [source, Complex.ext_iff, div_eq_mul_inv]⟩
  · exact ⟨2, by decide, by norm_num [source, Complex.ext_iff, div_eq_mul_inv]⟩

private lemma exp_I_three_pi_div_four :
    Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) =
      (Complex.I - 1) / (Real.sqrt 2 : ℂ) := by
  rw [mul_comm, Complex.exp_ofReal_mul_I]
  have h3 : (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 := by ring
  rw [h3, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  apply Complex.ext <;> (simp [div_eq_mul_inv]; try ring)

private lemma exp_I_five_pi_div_four :
    Complex.exp (Complex.I * ((5 * Real.pi / 4 : ℝ) : ℂ)) =
      (-Complex.I - 1) / (Real.sqrt 2 : ℂ) := by
  rw [mul_comm, Complex.exp_ofReal_mul_I]
  have h5 : (5 * Real.pi / 4 : ℝ) = Real.pi / 4 + Real.pi := by ring
  rw [h5, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_four, Real.sin_pi_div_four]
  apply Complex.ext <;> (simp [div_eq_mul_inv]; try ring)

private lemma exp_eq_alpha_iff {n : ℕ} (hn : 0 < n) (k : Fin n) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 2 * Real.pi) :
    Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (α : ℂ)) ↔
      2 * Real.pi * (k.val : ℝ) / (n : ℝ) = α := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
    have him := congrArg Complex.im hm
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, add_zero, zero_add, Complex.add_im, Complex.intCast_im,
      Complex.mul_re, Complex.intCast_re, Complex.re_ofNat, Complex.im_ofNat] at him
    have him' : 2 * Real.pi * (k.val : ℝ) / (n : ℝ) = α + (m : ℝ) * (2 * Real.pi) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using him
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hlo : (0 : ℝ) ≤ 2 * Real.pi * (k.val : ℝ) / (n : ℝ) := by positivity
    have hhi : 2 * Real.pi * (k.val : ℝ) / (n : ℝ) < 2 * Real.pi := by
      rw [mul_div_assoc]
      have hkn : (k.val : ℝ) / (n : ℝ) < 1 := by
        rw [div_lt_one (by exact_mod_cast hn)]
        exact_mod_cast k.isLt
      nlinarith
    have hm0 : m = 0 := by
      have h1 : (-1 : ℝ) < (m : ℝ) := by nlinarith
      have h2 : (m : ℝ) < 1 := by nlinarith
      have hm1 : (-1 : ℤ) < m := by exact_mod_cast h1
      have hm2 : m < (1 : ℤ) := by exact_mod_cast h2
      omega
    subst hm0
    simpa using him'
  · intro h
    rw [h]

private def hitsTarget {n : ℕ} (_j : Fin 4) (k : Fin n) : Prop :=
  2 * k.val = n ∨ 8 * k.val = 3 * n ∨ 8 * k.val = 5 * n

private instance {n : ℕ} (j : Fin 4) (k : Fin n) : Decidable (hitsTarget j k) :=
  inferInstanceAs (Decidable (2 * k.val = n ∨ 8 * k.val = 3 * n ∨ 8 * k.val = 5 * n))

private lemma hit_iff {n : ℕ} (hn : 0 < n) (j i : Fin 4) (hij : i ≠ j)
    (k : Fin n) (u : ℝ) (hu : 0 < u) :
    source j + (u : ℂ) * direction j k = source i ↔
      ((source i / source j = -1 ∧ u = 2 ∧ 2 * k.val = n) ∨
       (source i / source j = Complex.I ∧ u = Real.sqrt 2 ∧ 8 * k.val = 3 * n) ∨
       (source i / source j = -Complex.I ∧ u = Real.sqrt 2 ∧ 8 * k.val = 5 * n)) := by
  have hsj := source_ne_zero j
  have heq : source j + (u : ℂ) * direction j k = source i ↔
      (u : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
        source i / source j - 1 := by
    simp only [direction]
    constructor
    · intro h
      have h1 : (u : ℂ) * (source j * Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ))) =
          source i - source j := by linear_combination h
      have h2 := congrArg (fun z : ℂ => z / source j) h1
      simp only [sub_div, div_self hsj] at h2
      rw [mul_div_assoc, mul_comm (source j), mul_div_cancel_right₀ _ hsj] at h2
      exact h2
    · intro h
      have h1 := congrArg (fun z : ℂ => z * source j) h
      field_simp [hsj] at h1
      linear_combination h1
  rw [heq]
  have hnorm_e : ‖Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ))‖ = 1 :=
    norm_exp_I_ofReal _
  have hnorm_u : ‖(u : ℂ)‖ = u := by simp [Complex.norm_real, abs_of_pos hu]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  constructor
  · intro h
    rcases source_div_cases hij with hw | hw | hw
    · left
      rw [hw] at h
      have hu2 : u = 2 := by
        have hnrm := congrArg norm h
        rw [norm_mul, hnorm_u, hnorm_e, mul_one] at hnrm
        have h2 : ‖(-1 - 1 : ℂ)‖ = 2 := by norm_num
        linarith
      subst hu2
      have hexp : Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (Real.pi : ℂ)) := by
        rw [mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
        have h2 : (2 : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ)) = -2 := by
          calc (2 : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ))
              = -1 - 1 := h
            _ = -2 := by norm_num
        linear_combination h2 / 2
      have hθ := (exp_eq_alpha_iff hn k hpi_pos.le (by linarith)).mp hexp
      have hkn : 2 * k.val = n := by
        have h' : 2 * (k.val : ℝ) = (n : ℝ) := by
          field_simp [hpi_pos.ne', hn_pos.ne'] at hθ ⊢
          nlinarith [hpi_pos]
        exact_mod_cast h'
      exact ⟨hw, rfl, hkn⟩
    · right; left
      rw [hw] at h
      have hu2 : u = Real.sqrt 2 := by
        have hnrm := congrArg (fun z : ℂ => ‖z‖ ^ 2) h
        rw [norm_mul, hnorm_u, hnorm_e, mul_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hnrm
        simp only [Complex.sub_re, Complex.I_re, Complex.one_re, zero_sub,
          Complex.sub_im, Complex.I_im, Complex.one_im, sub_zero] at hnrm
        have hu_sq : u ^ 2 = 2 := by linarith
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      subst hu2
      have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      have hexp : Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) := by
        rw [exp_I_three_pi_div_four]
        field_simp [hsq2]
        linear_combination h
      have hθ := (exp_eq_alpha_iff hn k (by positivity) (by linarith)).mp hexp
      have hkn : 8 * k.val = 3 * n := by
        have h' : 8 * (k.val : ℝ) = 3 * (n : ℝ) := by
          field_simp [hpi_pos.ne', hn_pos.ne'] at hθ ⊢
          nlinarith [hpi_pos]
        exact_mod_cast h'
      exact ⟨hw, rfl, hkn⟩
    · right; right
      rw [hw] at h
      have hu2 : u = Real.sqrt 2 := by
        have hnrm := congrArg (fun z : ℂ => ‖z‖ ^ 2) h
        rw [norm_mul, hnorm_u, hnorm_e, mul_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hnrm
        simp only [Complex.sub_re, Complex.neg_re, Complex.I_re, Complex.one_re, neg_zero, zero_sub,
          Complex.sub_im, Complex.neg_im, Complex.I_im, Complex.one_im, sub_zero] at hnrm
        have hu_sq : u ^ 2 = 2 := by linarith
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      subst hu2
      have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      have hexp : Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((5 * Real.pi / 4 : ℝ) : ℂ)) := by
        rw [exp_I_five_pi_div_four]
        field_simp [hsq2]
        linear_combination h
      have hθ := (exp_eq_alpha_iff hn k (by positivity) (by linarith)).mp hexp
      have hkn : 8 * k.val = 5 * n := by
        have h' : 8 * (k.val : ℝ) = 5 * (n : ℝ) := by
          field_simp [hpi_pos.ne', hn_pos.ne'] at hθ ⊢
          nlinarith [hpi_pos]
        exact_mod_cast h'
      exact ⟨hw, rfl, hkn⟩
  · rintro (⟨hw, rfl, hkn⟩ | ⟨hw, rfl, hkn⟩ | ⟨hw, rfl, hkn⟩)
    · rw [hw]
      have hθ : 2 * Real.pi * (k.val : ℝ) / (n : ℝ) = Real.pi := by
        have h' : 2 * (k.val : ℝ) = (n : ℝ) := by exact_mod_cast hkn
        field_simp [hn_pos.ne']
        nlinarith
      rw [hθ, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
      norm_num
    · rw [hw]
      have hθ : 2 * Real.pi * (k.val : ℝ) / (n : ℝ) = 3 * Real.pi / 4 := by
        have h' : 8 * (k.val : ℝ) = 3 * (n : ℝ) := by exact_mod_cast hkn
        field_simp [hn_pos.ne']
        nlinarith
      rw [hθ, exp_I_three_pi_div_four]
      have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      field_simp [hsq2]
    · rw [hw]
      have hθ : 2 * Real.pi * (k.val : ℝ) / (n : ℝ) = 5 * Real.pi / 4 := by
        have h' : 8 * (k.val : ℝ) = 5 * (n : ℝ) := by exact_mod_cast hkn
        field_simp [hn_pos.ne']
        nlinarith
      rw [hθ, exp_I_five_pi_div_four]
      have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      field_simp [hsq2]

private noncomputable def rayMap {n : ℕ} (j : Fin 4) (k : Fin n) (t : ℝ) : ℂ :=
  source j + (t : ℂ) * direction j k

private lemma rayMap_isometry {n : ℕ} (j : Fin 4) (k : Fin n) :
    Isometry (rayMap j k) := by
  intro t₁ t₂
  rw [edist_dist, edist_dist]
  congr 1
  simp only [rayMap, dist_eq_norm]
  have hsub : source j + (t₁ : ℂ) * direction j k - (source j + (t₂ : ℂ) * direction j k) =
      ((t₁ - t₂ : ℝ) : ℂ) * direction j k := by
    push_cast
    ring
  rw [hsub, norm_mul, norm_direction, mul_one, Complex.norm_real]

private lemma rayMap_inj {n : ℕ} (j : Fin 4) (k : Fin n) : Function.Injective (rayMap j k) :=
  (rayMap_isometry j k).injective

private lemma rayMap_closedEmbedding {n : ℕ} (j : Fin 4) (k : Fin n) :
    Topology.IsClosedEmbedding (rayMap j k) :=
  (rayMap_isometry j k).isClosedEmbedding

private noncomputable def rayEnd {n : ℕ} (k : Fin n) : ℝ :=
  if 2 * k.val = n then 2 else Real.sqrt 2

private lemma rayEnd_pos {n : ℕ} (k : Fin n) : 0 < rayEnd k := by
  unfold rayEnd
  split_ifs <;> positivity

private lemma trace_eq_of_hits {n : ℕ} (hn : 0 < n) (j : Fin 4) (k : Fin n)
    (hh : hitsTarget j k) :
    trace j k = rayMap j k '' Set.Icc 0 (rayEnd k) := by
  ext z
  simp only [trace, rayMap, Set.mem_setOf_eq, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨t, ht0, rfl, havoid⟩
    refine ⟨t, ⟨ht0, ?_⟩, rfl⟩
    by_contra hgt
    push Not at hgt
    rcases hh with h2 | h3 | h5
    · obtain ⟨i, hij, hiw⟩ := exists_source_ratio j (Or.inl rfl)
      have hhit := (hit_iff hn j i hij k 2 (by norm_num)).mpr (Or.inl ⟨hiw, rfl, h2⟩)
      have hrend : rayEnd k = 2 := by simp [rayEnd, h2]
      rw [hrend] at hgt
      exact havoid i 2 hij (by norm_num) hgt hhit
    · obtain ⟨i, hij, hiw⟩ := exists_source_ratio j (Or.inr (Or.inl rfl))
      have hhit := (hit_iff hn j i hij k (Real.sqrt 2) (by positivity)).mpr
        (Or.inr (Or.inl ⟨hiw, rfl, h3⟩))
      have h2ne : 2 * k.val ≠ n := by omega
      have hrend : rayEnd k = Real.sqrt 2 := by simp [rayEnd, h2ne]
      rw [hrend] at hgt
      exact havoid i (Real.sqrt 2) hij (by positivity) hgt hhit
    · obtain ⟨i, hij, hiw⟩ := exists_source_ratio j (Or.inr (Or.inr rfl))
      have hhit := (hit_iff hn j i hij k (Real.sqrt 2) (by positivity)).mpr
        (Or.inr (Or.inr ⟨hiw, rfl, h5⟩))
      have h2ne : 2 * k.val ≠ n := by omega
      have hrend : rayEnd k = Real.sqrt 2 := by simp [rayEnd, h2ne]
      rw [hrend] at hgt
      exact havoid i (Real.sqrt 2) hij (by positivity) hgt hhit
  · rintro ⟨t, ⟨ht0, htle⟩, rfl⟩
    refine ⟨t, ht0, rfl, ?_⟩
    intro i u hij hu0 hut hbad
    have hcases := (hit_iff hn j i hij k u hu0).mp hbad
    rcases hcases with ⟨_, rfl, h2⟩ | ⟨_, rfl, h3⟩ | ⟨_, rfl, h5⟩
    · have hrend : rayEnd k = 2 := by simp [rayEnd, h2]
      linarith
    · have h2ne : 2 * k.val ≠ n := by omega
      have hrend : rayEnd k = Real.sqrt 2 := by simp [rayEnd, h2ne]
      linarith
    · have h2ne : 2 * k.val ≠ n := by omega
      have hrend : rayEnd k = Real.sqrt 2 := by simp [rayEnd, h2ne]
      linarith

private lemma trace_eq_of_not_hits {n : ℕ} (hn : 0 < n) (j : Fin 4) (k : Fin n)
    (hh : ¬ hitsTarget j k) :
    trace j k = rayMap j k '' Set.Ici 0 := by
  ext z
  simp only [trace, rayMap, Set.mem_setOf_eq, Set.mem_image, Set.mem_Ici]
  constructor
  · rintro ⟨t, ht0, rfl, _⟩
    exact ⟨t, ht0, rfl⟩
  · rintro ⟨t, ht0, rfl⟩
    refine ⟨t, ht0, rfl, ?_⟩
    intro i u hij hu0 _ hbad
    have hcases := (hit_iff hn j i hij k u hu0).mp hbad
    rcases hcases with ⟨_, _, h2⟩ | ⟨_, _, h3⟩ | ⟨_, _, h5⟩
    · exact hh (Or.inl h2)
    · exact hh (Or.inr (Or.inl h3))
    · exact hh (Or.inr (Or.inr h5))

private lemma isClosed_trace {n : ℕ} (hn : 0 < n) (j : Fin 4) (k : Fin n) :
    IsClosed (trace j k) := by
  by_cases hh : hitsTarget j k
  · rw [trace_eq_of_hits hn j k hh]
    exact (rayMap_closedEmbedding j k).isClosed_iff_image_isClosed.mp isClosed_Icc
  · rw [trace_eq_of_not_hits hn j k hh]
    exact (rayMap_closedEmbedding j k).isClosed_iff_image_isClosed.mp isClosed_Ici

private lemma vertices_finite (n : ℕ) : (vertices n).Finite := by
  unfold vertices
  refine (Set.finite_range source).union ?_
  let pairSet : Fin 4 × Fin 4 × Fin n × Fin n → Set ℂ := fun p =>
    {z | z ∈ trace p.1 p.2.2.1 ∧ z ∈ trace p.2.1 p.2.2.2 ∧
      cross (direction p.1 p.2.2.1) (direction p.2.1 p.2.2.2) ≠ 0}
  have hsub :
      {z | ∃ (i j : Fin 4) (k l : Fin n), z ∈ trace i k ∧ z ∈ trace j l ∧
        let u := direction i k; let v := direction j l; u.re * v.im - u.im * v.re ≠ 0} =
      ⋃ p, pairSet p := by
    ext z
    simp only [Set.mem_iUnion, pairSet, cross, Prod.exists]
    rfl
  rw [hsub]
  refine Set.finite_iUnion fun ⟨i, j, k, l⟩ => ?_
  refine Set.Subsingleton.finite fun z₁ hz₁ z₂ hz₂ => ?_
  rcases hz₁ with ⟨⟨t₁, _, rfl, _⟩, ⟨s₁, _, hzs₁, _⟩, hcross⟩
  rcases hz₂ with ⟨⟨t₂, _, hzt₂, _⟩, ⟨s₂, _, hzs₂, _⟩, _⟩
  let u := direction i k
  let v := direction j l
  have hc : u.re * v.im - u.im * v.re ≠ 0 := hcross
  have huv : ((t₁ - t₂ : ℝ) : ℂ) * u = ((s₁ - s₂ : ℝ) : ℂ) * v := by
    have h12 : source i + (t₁ : ℂ) * u = source j + (s₁ : ℂ) * v := hzs₁
    have h22 : source i + (t₂ : ℂ) * u = source j + (s₂ : ℂ) * v := hzt₂.symm.trans hzs₂
    have hdiff : ((t₁ - t₂ : ℝ) : ℂ) * u - ((s₁ - s₂ : ℝ) : ℂ) * v =
        (source i + (t₁ : ℂ) * u - (source j + (s₁ : ℂ) * v)) -
        (source i + (t₂ : ℂ) * u - (source j + (s₂ : ℂ) * v)) := by
      push_cast; ring
    rw [h12, h22, sub_self, sub_self, sub_zero] at hdiff
    exact sub_eq_zero.mp hdiff
  have hre := congrArg Complex.re huv
  have him := congrArg Complex.im huv
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.mul_im, add_zero] at hre him
  have ht12 : t₁ - t₂ = 0 := by
    have heq0 : (t₁ - t₂) * (u.re * v.im - u.im * v.re) = 0 := by
      calc (t₁ - t₂) * (u.re * v.im - u.im * v.re)
          = ((t₁ - t₂) * u.re) * v.im - ((t₁ - t₂) * u.im) * v.re := by ring
        _ = ((s₁ - s₂) * v.re) * v.im - ((s₁ - s₂) * v.im) * v.re := by rw [hre, him]
        _ = 0 := by ring
    exact (mul_eq_zero.mp heq0).resolve_right hc
  have hteq : t₁ = t₂ := sub_eq_zero.mp ht12
  exact (congrArg (fun t : ℝ => source i + (t : ℂ) * direction i k) hteq).trans hzt₂.symm

private lemma cross_zero_dir_cases {n : ℕ} (j j' : Fin 4) (k k' : Fin n)
    (hc : cross (direction j k) (direction j' k') = 0) :
    direction j' k' = direction j k ∨ direction j' k' = -direction j k := by
  let u := direction j k
  let v := direction j' k'
  have hu := dir_re_sq_add_im_sq j k
  have hv := dir_re_sq_add_im_sq j' k'
  have hcr : u.re * v.im - u.im * v.re = 0 := hc
  have hdot : (u.re * v.re + u.im * v.im) ^ 2 = 1 := by
    calc (u.re * v.re + u.im * v.im) ^ 2
        = (u.re * v.re + u.im * v.im) ^ 2 + (u.re * v.im - u.im * v.re) ^ 2 := by rw [hcr]; ring
      _ = (u.re ^ 2 + u.im ^ 2) * (v.re ^ 2 + v.im ^ 2) := by ring
      _ = 1 := by rw [hu, hv]; ring
  have hpm : u.re * v.re + u.im * v.im = 1 ∨ u.re * v.re + u.im * v.im = -1 := by
    have : (u.re * v.re + u.im * v.im - 1) * (u.re * v.re + u.im * v.im + 1) = 0 := by
      linear_combination hdot
    rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
  rcases hpm with hd | hd
  · left
    apply Complex.ext <;>
    · have hsum : (v.re - u.re) ^ 2 + (v.im - u.im) ^ 2 = 0 := by
        calc (v.re - u.re) ^ 2 + (v.im - u.im) ^ 2
            = (v.re ^ 2 + v.im ^ 2) + (u.re ^ 2 + u.im ^ 2) - 2 * (u.re * v.re + u.im * v.im) := by ring
          _ = 0 := by rw [hv, hu, hd]; ring
      nlinarith [sq_nonneg (v.re - u.re), sq_nonneg (v.im - u.im)]
  · right
    apply Complex.ext <;>
    · have hsum : (v.re + u.re) ^ 2 + (v.im + u.im) ^ 2 = 0 := by
        calc (v.re + u.re) ^ 2 + (v.im + u.im) ^ 2
            = (v.re ^ 2 + v.im ^ 2) + (u.re ^ 2 + u.im ^ 2) + 2 * (u.re * v.re + u.im * v.im) := by ring
          _ = 0 := by rw [hv, hu, hd]; ring
      simp only [Complex.neg_re, Complex.neg_im]
      nlinarith [sq_nonneg (v.re + u.re), sq_nonneg (v.im + u.im)]

private lemma trace_eq_of_opposite_hit {n : ℕ} (hn : 0 < n) (j j' : Fin 4) (k k' : Fin n)
    (T : ℝ) (hT : 0 < T) (hdir : direction j' k' = -direction j k)
    (hend : source j + (T : ℂ) * direction j k = source j') :
    trace j k = trace j' k' := by
  have hjne : j ≠ j' := by
    rintro rfl
    have h0 : (T : ℂ) * direction j k = 0 := by linear_combination hend
    rcases mul_eq_zero.mp h0 with h | h
    · have : T = 0 := by exact_mod_cast h
      linarith
    · exact direction_ne_zero j k h
  have hhit1 := (hit_iff hn j j' hjne.symm k T hT).mp hend
  have hh1 : hitsTarget j k := by
    rcases hhit1 with ⟨_, _, h2⟩ | ⟨_, _, h3⟩ | ⟨_, _, h5⟩ <;> [exact Or.inl h2; exact Or.inr (Or.inl h3); exact Or.inr (Or.inr h5)]
  have hrend1 : rayEnd k = T := by
    rcases hhit1 with ⟨_, rfl, h2⟩ | ⟨_, rfl, h3⟩ | ⟨_, rfl, h5⟩
    · simp [rayEnd, h2]
    · have : 2 * k.val ≠ n := by omega
      simp [rayEnd, this]
    · have : 2 * k.val ≠ n := by omega
      simp [rayEnd, this]
  have hend2 : source j' + (T : ℂ) * direction j' k' = source j := by
    rw [hdir]
    linear_combination -hend
  have hhit2 := (hit_iff hn j' j hjne k' T hT).mp hend2
  have hh2 : hitsTarget j' k' := by
    rcases hhit2 with ⟨_, _, h2⟩ | ⟨_, _, h3⟩ | ⟨_, _, h5⟩ <;> [exact Or.inl h2; exact Or.inr (Or.inl h3); exact Or.inr (Or.inr h5)]
  have hrend2 : rayEnd k' = T := by
    rcases hhit2 with ⟨_, rfl, h2⟩ | ⟨_, rfl, h3⟩ | ⟨_, rfl, h5⟩
    · simp [rayEnd, h2]
    · have : 2 * k'.val ≠ n := by omega
      simp [rayEnd, this]
    · have : 2 * k'.val ≠ n := by omega
      simp [rayEnd, this]
  rw [trace_eq_of_hits hn j k hh1, trace_eq_of_hits hn j' k' hh2, hrend1, hrend2]
  ext z
  simp only [rayMap, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨t, ⟨ht0, htT⟩, rfl⟩
    refine ⟨T - t, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hdir]
    simp only [Complex.ofReal_sub]
    linear_combination -hend
  · rintro ⟨t, ⟨ht0, htT⟩, rfl⟩
    refine ⟨T - t, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hdir]
    simp only [Complex.ofReal_sub]
    linear_combination hend

private lemma trace_eq_of_inter_nonvertex {n : ℕ} (hn : 0 < n) (j j' : Fin 4) (k k' : Fin n)
    {z : ℂ} (hz1 : z ∈ trace j k) (hzv : z ∉ vertices n) (hz2 : z ∈ trace j' k') :
    trace j k = trace j' k' := by
  have hc : cross (direction j k) (direction j' k') = 0 := by
    by_contra hne
    exact hzv (Set.mem_union_right _ ⟨j, j', k, k', hz1, hz2, hne⟩)
  have hz_not_src : z ∉ Set.range source := fun h => hzv (Set.mem_union_left _ h)
  rcases hz1 with ⟨t, ht0, rfl, hav1⟩
  rcases hz2 with ⟨t', ht'0, hzt', hav2⟩
  have ht_pos : 0 < t := by
    rcases eq_or_lt_of_le ht0 with rfl | h
    · exact False.elim (hz_not_src ⟨j, by simp⟩)
    · exact h
  have ht'_pos : 0 < t' := by
    rcases eq_or_lt_of_le ht'0 with rfl | h
    · simp at hzt'
      exact False.elim (hz_not_src ⟨j', hzt'.symm⟩)
    · exact h
  rcases cross_zero_dir_cases j j' k k' hc with hdir | hdir
  · rw [hdir] at hzt'
    rcases lt_trichotomy t t' with hlt | rfl | hgt
    · have hjne : j' ≠ j := by
        intro hjj'
        have heq0 : ((t' - t : ℝ) : ℂ) * direction j k = 0 := by
          subst hjj'
          simp only [Complex.ofReal_sub]
          linear_combination -hzt'
        rcases mul_eq_zero.mp heq0 with h | h
        · have : t' - t = 0 := by exact_mod_cast h
          linarith
        · exact direction_ne_zero j k h
      exfalso
      refine hav2 j (t' - t) hjne.symm (by linarith) (by linarith) ?_
      rw [hdir]
      simp only [Complex.ofReal_sub]
      linear_combination -hzt'
    · have hs : source j = source j' := by linear_combination hzt'
      obtain rfl := source_inj hs
      obtain rfl := direction_inj hn j hdir.symm
      rfl
    · have hjne : j ≠ j' := by
        intro hjj'
        have heq0 : ((t - t' : ℝ) : ℂ) * direction j k = 0 := by
          subst hjj'
          simp only [Complex.ofReal_sub]
          linear_combination hzt'
        rcases mul_eq_zero.mp heq0 with h | h
        · have : t - t' = 0 := by exact_mod_cast h
          linarith
        · exact direction_ne_zero j k h
      exfalso
      refine hav1 j' (t - t') hjne.symm (by linarith) (by linarith) ?_
      simp only [Complex.ofReal_sub]
      linear_combination hzt'
  · have hend : source j + ((t + t' : ℝ) : ℂ) * direction j k = source j' := by
      rw [hdir] at hzt'
      push_cast
      linear_combination hzt'
    exact trace_eq_of_opposite_hit hn j j' k k' (t + t') (by linarith) hdir hend

private lemma mem_rayEdges_clopen_piece {s A : Set ℂ} (hAs : A ⊆ s)
    (hAopen : IsOpen ((Subtype.val ⁻¹' A) : Set s))
    (hAclosed : IsClosed ((Subtype.val ⁻¹' A) : Set s))
    {U : Set ℂ} (hUA : U ⊆ A) (hUconn : IsPreconnected U)
    (hUopen : IsOpen ((Subtype.val ⁻¹' U) : Set A))
    (hUclosed : IsClosed ((Subtype.val ⁻¹' U) : Set A))
    {x : ℂ} (hxU : x ∈ U) :
    connectedComponentIn s x = U := by
  have hxA : x ∈ A := hUA hxU
  have hxs : x ∈ s := hAs hxA
  have hUs : U ⊆ s := hUA.trans hAs
  apply le_antisymm
  · rw [isOpen_induced_iff] at hUopen hAopen
    rcases hUopen with ⟨V, hVopen, hVeq⟩
    rcases hAopen with ⟨W, hWopen, hWeq⟩
    have hVW : ∀ y ∈ s, y ∈ U ↔ y ∈ V ∩ W := by
      intro y hy
      constructor
      · intro hyU
        have hyA : y ∈ A := hUA hyU
        have h1 : (⟨y, hyA⟩ : A) ∈ (Subtype.val ⁻¹' U : Set A) := hyU
        rw [← hVeq] at h1
        have h2 : (⟨y, hy⟩ : s) ∈ (Subtype.val ⁻¹' A : Set s) := hyA
        rw [← hWeq] at h2
        exact ⟨h1, h2⟩
      · rintro ⟨hyV, hyW⟩
        have h2 : (⟨y, hy⟩ : s) ∈ (Subtype.val ⁻¹' W : Set s) := hyW
        rw [hWeq] at h2
        have h1 : (⟨y, h2⟩ : A) ∈ (Subtype.val ⁻¹' V : Set A) := hyV
        rw [hVeq] at h1
        exact h1
    rw [isClosed_induced_iff] at hUclosed hAclosed
    rcases hUclosed with ⟨Vc, hVc_closed, hVceq⟩
    rcases hAclosed with ⟨Wc, hWc_closed, hWceq⟩
    have hVWc : ∀ y ∈ s, y ∈ U ↔ y ∈ Vc ∩ Wc := by
      intro y hy
      constructor
      · intro hyU
        have hyA : y ∈ A := hUA hyU
        have h1 : (⟨y, hyA⟩ : A) ∈ (Subtype.val ⁻¹' U : Set A) := hyU
        rw [← hVceq] at h1
        have h2 : (⟨y, hy⟩ : s) ∈ (Subtype.val ⁻¹' A : Set s) := hyA
        rw [← hWceq] at h2
        exact ⟨h1, h2⟩
      · rintro ⟨hyV, hyW⟩
        have h2 : (⟨y, hy⟩ : s) ∈ (Subtype.val ⁻¹' Wc : Set s) := hyW
        rw [hWceq] at h2
        have h1 : (⟨y, h2⟩ : A) ∈ (Subtype.val ⁻¹' Vc : Set A) := hyV
        rw [hVceq] at h1
        exact h1
    let O1 : Set ℂ := V ∩ W
    let O2 : Set ℂ := (Vc ∩ Wc)ᶜ
    have hO1 : IsOpen O1 := hVopen.inter hWopen
    have hO2 : IsOpen O2 := (hVc_closed.inter hWc_closed).isOpen_compl
    have hcc_sub : connectedComponentIn s x ⊆ s := connectedComponentIn_subset s x
    have hcov : connectedComponentIn s x ⊆ O1 ∪ O2 := by
      intro y hy
      by_cases hyU : y ∈ U
      · left; exact (hVW y (hcc_sub hy)).mp hyU
      · right; exact fun hc => hyU ((hVWc y (hcc_sub hy)).mpr hc)
    have hxO1 : x ∈ O1 := (hVW x hxs).mp hxU
    have hx_cc : x ∈ connectedComponentIn s x := mem_connectedComponentIn hxs
    have hsub_O1 : connectedComponentIn s x ⊆ O1 := by
      by_contra hnot
      rw [Set.not_subset] at hnot
      rcases hnot with ⟨y, hy_cc, hyO1⟩
      have hyO2 : y ∈ O2 := by
        rcases hcov hy_cc with h | h
        · exact False.elim (hyO1 h)
        · exact h
      have hinter := isPreconnected_connectedComponentIn O1 O2 hO1 hO2 hcov
        ⟨x, hx_cc, hxO1⟩ ⟨y, hy_cc, hyO2⟩
      rcases hinter with ⟨z, hz_cc, hz1, hz2⟩
      have hzU : z ∈ U := (hVW z (hcc_sub hz_cc)).mpr hz1
      exact hz2 ((hVWc z (hcc_sub hz_cc)).mp hzU)
    intro y hy
    exact (hVW y (hcc_sub hy)).mpr (hsub_O1 hy)
  · exact hUconn.subset_connectedComponentIn hxU hUs

private lemma trace_clopen_in_s {n : ℕ} (hn : 0 < n) (j : Fin 4) (k : Fin n) :
    let s := drawing n \ vertices n
    let A := trace j k \ vertices n
    IsOpen ((Subtype.val ⁻¹' A) : Set s) ∧ IsClosed ((Subtype.val ⁻¹' A) : Set s) := by
  intro s A
  constructor
  · let B : Set ℂ := ⋃ (p : {p : Fin 4 × Fin n // trace p.1 p.2 ≠ trace j k}), trace p.1.1 p.1.2
    have hB_closed : IsClosed B := isClosed_iUnion_of_finite fun p => isClosed_trace hn p.1.1 p.1.2
    have hEq : (Subtype.val ⁻¹' A : Set s) = Subtype.val ⁻¹' Bᶜ := by
      ext ⟨z, hz⟩
      rcases hz with ⟨⟨j', k', hzj'⟩, hzv⟩
      simp only [Set.mem_preimage, Set.mem_compl_iff, B, Set.mem_iUnion, not_exists,
        A, Set.mem_sdiff]
      constructor
      · intro ⟨hzj, _⟩ ⟨p, hne⟩ hzp
        exact hne (trace_eq_of_inter_nonvertex hn p.1 j p.2 k hzp hzv hzj)
      · intro hnot
        refine ⟨?_, hzv⟩
        by_contra hnot_jk
        have hne : trace j' k' ≠ trace j k := fun h => hnot_jk (h ▸ hzj')
        exact hnot ⟨(j', k'), hne⟩ hzj'
    rw [hEq]
    exact hB_closed.isOpen_compl.preimage continuous_subtype_val
  · have hEq : (Subtype.val ⁻¹' A : Set s) = Subtype.val ⁻¹' trace j k := by
      ext ⟨z, hz⟩
      simp only [Set.mem_preimage, A, Set.mem_sdiff, s]
      exact ⟨fun h => h.1, fun h => ⟨h, hz.2⟩⟩
    rw [hEq]
    exact (isClosed_trace hn j k).preimage continuous_subtype_val

private lemma interval_open_closed_in_diff {I F U : Set ℝ} (_hU_sub : U ⊆ I \ F)
    (hU_open : IsOpen U) {C : Set ℝ} (hC_closed : IsClosed C)
    (hUC : (I \ F) ∩ U = (I \ F) ∩ C) :
    IsOpen ((Subtype.val ⁻¹' U) : Set ↥(I \ F)) ∧ IsClosed ((Subtype.val ⁻¹' U) : Set ↥(I \ F)) := by
  constructor
  · exact hU_open.preimage continuous_subtype_val
  · have hEq : (Subtype.val ⁻¹' U : Set ↥(I \ F)) = Subtype.val ⁻¹' C := by
      ext ⟨t, ht⟩
      have hmem := congrArg (t ∈ ·) hUC
      simp only [Set.mem_inter_iff, ht, true_and] at hmem
      exact iff_of_eq hmem
    rw [hEq]
    exact hC_closed.preimage continuous_subtype_val

private lemma image_open_closed_on_ray {n : ℕ} (j : Fin 4) (k : Fin n)
    {I F U : Set ℝ} (hIU : U ⊆ I \ F)
    (hUo : IsOpen ((Subtype.val ⁻¹' U) : Set ↥(I \ F)))
    (hUc : IsClosed ((Subtype.val ⁻¹' U) : Set ↥(I \ F))) :
    let A := rayMap j k '' (I \ F)
    let V := rayMap j k '' U
    IsOpen ((Subtype.val ⁻¹' V) : Set A) ∧ IsClosed ((Subtype.val ⁻¹' V) : Set A) := by
  intro A V
  let emb := rayMap_closedEmbedding j k
  let hhome : Homeomorph ↥(I \ F) A :=
    emb.toIsEmbedding.homeomorphImage (I \ F)
  have hpre : hhome.symm ⁻¹' (Subtype.val ⁻¹' U : Set ↥(I \ F)) = (Subtype.val ⁻¹' V : Set A) := by
    ext ⟨z, t, ht, rfl⟩
    simp only [Set.mem_preimage, V]
    have hinj := rayMap_inj j k
    have hval : (hhome.symm ⟨rayMap j k t, ⟨t, ht, rfl⟩⟩).1 = t := by
      have heq : hhome.symm ⟨rayMap j k t, ⟨t, ht, rfl⟩⟩ = ⟨t, ht⟩ := by
        rw [hhome.symm_apply_eq]
        exact Subtype.ext rfl
      exact congrArg Subtype.val heq
    rw [hval]
    constructor
    · intro htU
      exact ⟨t, htU, rfl⟩
    · rintro ⟨t', ht'U, heq⟩
      obtain rfl := hinj heq
      exact ht'U
  rw [← hpre]
  exact ⟨hUo.preimage hhome.symm.continuous, hUc.preimage hhome.symm.continuous⟩

private lemma finite_diff_component_Icc {T : ℝ} (hT : 0 < T) {F : Set ℝ} (hF : F.Finite)
    (h0F : (0 : ℝ) ∈ F) (hTF : T ∈ F) {t : ℝ} (ht : t ∈ Set.Icc 0 T \ F) :
    ∃ a ∈ F, ∃ b ∈ F, a < b ∧ t ∈ Set.Ioo a b ∧ Set.Ioo a b ⊆ Set.Icc 0 T \ F ∧
      IsOpen ((Subtype.val ⁻¹' Set.Ioo a b) : Set ↥(Set.Icc 0 T \ F)) ∧
      IsClosed ((Subtype.val ⁻¹' Set.Ioo a b) : Set ↥(Set.Icc 0 T \ F)) := by
  have ht0 : 0 < t := lt_of_le_of_ne ht.1.1 (fun h => ht.2 (h ▸ h0F))
  have htT : t < T := lt_of_le_of_ne ht.1.2 (fun h => ht.2 (h ▸ hTF))
  let L : Set ℝ := {x ∈ F | x < t}
  let R : Set ℝ := {x ∈ F | t < x}
  have hLfin : L.Finite := hF.subset fun _ h => h.1
  have hRfin : R.Finite := hF.subset fun _ h => h.1
  have hLne : L.Nonempty := ⟨0, h0F, ht0⟩
  have hRne : R.Nonempty := ⟨T, hTF, htT⟩
  let a : ℝ := hLfin.toFinset.max' (hLfin.toFinset_nonempty.mpr hLne)
  let b : ℝ := hRfin.toFinset.min' (hRfin.toFinset_nonempty.mpr hRne)
  have haL : a ∈ L := hLfin.mem_toFinset.mp (Finset.max'_mem _ _)
  have hbR : b ∈ R := hRfin.mem_toFinset.mp (Finset.min'_mem _ _)
  have haF : a ∈ F := haL.1
  have hbF : b ∈ F := hbR.1
  have ha0 : 0 ≤ a := by
    by_cases h : a = 0
    · linarith
    · exact le_trans (le_of_eq rfl) (Finset.le_max' _ 0 (hLfin.mem_toFinset.mpr ⟨h0F, ht0⟩))
  have hbT : b ≤ T := Finset.min'_le _ T (hRfin.mem_toFinset.mpr ⟨hTF, htT⟩)
  have hab : a < b := lt_trans haL.2 hbR.2
  have hsub : Set.Ioo a b ⊆ Set.Icc 0 T \ F := by
    intro r ⟨hra, hrb⟩
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    intro hrF
    rcases lt_trichotomy r t with hlt | rfl | hgt
    · have := Finset.le_max' _ r (hLfin.mem_toFinset.mpr ⟨hrF, hlt⟩)
      linarith
    · exact ht.2 hrF
    · have := Finset.min'_le _ r (hRfin.mem_toFinset.mpr ⟨hrF, hgt⟩)
      linarith
  have hUC : (Set.Icc 0 T \ F) ∩ Set.Ioo a b = (Set.Icc 0 T \ F) ∩ Set.Icc a b := by
    ext r
    simp only [Set.mem_inter_iff, Set.mem_diff, Set.mem_Ioo, Set.mem_Icc]
    constructor
    · rintro ⟨hr, ha, hb⟩; exact ⟨hr, ha.le, hb.le⟩
    · rintro ⟨⟨hrI, hrF⟩, ha, hb⟩
      refine ⟨⟨hrI, hrF⟩, ?_, ?_⟩
      · exact lt_of_le_of_ne ha (fun h => hrF (h ▸ haF))
      · exact lt_of_le_of_ne hb (fun h => hrF (h.symm ▸ hbF))
  have hoc := interval_open_closed_in_diff hsub isOpen_Ioo isClosed_Icc hUC
  exact ⟨a, haF, b, hbF, hab, ⟨haL.2, hbR.2⟩, hsub, hoc.1, hoc.2⟩

private lemma finite_diff_component_Ici {F : Set ℝ} (hF : F.Finite) (h0F : (0 : ℝ) ∈ F)
    {t : ℝ} (ht : t ∈ Set.Ici 0 \ F) :
    (∃ a ∈ F, ∃ b ∈ F, a < b ∧ t ∈ Set.Ioo a b ∧ Set.Ioo a b ⊆ Set.Ici 0 \ F ∧
      IsOpen ((Subtype.val ⁻¹' Set.Ioo a b) : Set ↥(Set.Ici 0 \ F)) ∧
      IsClosed ((Subtype.val ⁻¹' Set.Ioo a b) : Set ↥(Set.Ici 0 \ F))) ∨
    (t ∈ Set.Ioi (hF.toFinset.max' (hF.toFinset_nonempty.mpr ⟨0, h0F⟩)) ∧
      Set.Ioi (hF.toFinset.max' (hF.toFinset_nonempty.mpr ⟨0, h0F⟩)) ⊆ Set.Ici 0 \ F ∧
      IsOpen ((Subtype.val ⁻¹' Set.Ioi (hF.toFinset.max' (hF.toFinset_nonempty.mpr ⟨0, h0F⟩))) :
        Set ↥(Set.Ici 0 \ F)) ∧
      IsClosed ((Subtype.val ⁻¹' Set.Ioi (hF.toFinset.max' (hF.toFinset_nonempty.mpr ⟨0, h0F⟩))) :
        Set ↥(Set.Ici 0 \ F))) := by
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (fun h => ht.2 (h ▸ h0F))
  let L : Set ℝ := {x ∈ F | x < t}
  let R : Set ℝ := {x ∈ F | t < x}
  have hLfin : L.Finite := hF.subset fun _ h => h.1
  have hRfin : R.Finite := hF.subset fun _ h => h.1
  have hLne : L.Nonempty := ⟨0, h0F, ht0⟩
  by_cases hRne : R.Nonempty
  · left
    let a : ℝ := hLfin.toFinset.max' (hLfin.toFinset_nonempty.mpr hLne)
    let b : ℝ := hRfin.toFinset.min' (hRfin.toFinset_nonempty.mpr hRne)
    have haL : a ∈ L := hLfin.mem_toFinset.mp (Finset.max'_mem _ _)
    have hbR : b ∈ R := hRfin.mem_toFinset.mp (Finset.min'_mem _ _)
    have haF : a ∈ F := haL.1
    have hbF : b ∈ F := hbR.1
    have ha0 : 0 ≤ a := Finset.le_max' _ 0 (hLfin.mem_toFinset.mpr ⟨h0F, ht0⟩)
    have hab : a < b := lt_trans haL.2 hbR.2
    have hsub : Set.Ioo a b ⊆ Set.Ici 0 \ F := by
      intro r ⟨hra, hrb⟩
      refine ⟨ha0.trans hra.le, ?_⟩
      intro hrF
      rcases lt_trichotomy r t with hlt | rfl | hgt
      · have hle := Finset.le_max' _ r (hLfin.mem_toFinset.mpr ⟨hrF, hlt⟩)
        exact absurd hle (not_le_of_gt hra)
      · exact ht.2 hrF
      · have hle := Finset.min'_le _ r (hRfin.mem_toFinset.mpr ⟨hrF, hgt⟩)
        exact absurd hle (not_le_of_gt hrb)
    have hUC : (Set.Ici 0 \ F) ∩ Set.Ioo a b = (Set.Ici 0 \ F) ∩ Set.Icc a b := by
      ext r
      simp only [Set.mem_inter_iff, Set.mem_diff, Set.mem_Ioo, Set.mem_Icc]
      constructor
      · rintro ⟨hr, ha, hb⟩; exact ⟨hr, ha.le, hb.le⟩
      · rintro ⟨⟨hrI, hrF⟩, ha, hb⟩
        refine ⟨⟨hrI, hrF⟩, ?_, ?_⟩
        · exact lt_of_le_of_ne ha (fun h => hrF (h ▸ haF))
        · exact lt_of_le_of_ne hb (fun h => hrF (h.symm ▸ hbF))
    have hoc := interval_open_closed_in_diff hsub isOpen_Ioo isClosed_Icc hUC
    exact ⟨a, haF, b, hbF, hab, ⟨haL.2, hbR.2⟩, hsub, hoc.1, hoc.2⟩
  · right
    let M : ℝ := hF.toFinset.max' (hF.toFinset_nonempty.mpr ⟨0, h0F⟩)
    have hMF : M ∈ F := hF.mem_toFinset.mp (Finset.max'_mem _ _)
    have hM0 : 0 ≤ M := Finset.le_max' _ 0 (hF.mem_toFinset.mpr h0F)
    have hMt : M < t := by
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact ht.2 hMF
      · exact hRne ⟨M, hMF, hlt⟩
    have hsub : Set.Ioi M ⊆ Set.Ici 0 \ F := by
      intro r hr
      refine ⟨hM0.trans hr.le, ?_⟩
      intro hrF
      have hle := Finset.le_max' _ r (hF.mem_toFinset.mpr hrF)
      exact absurd hle (not_le_of_gt hr)
    have hUC : (Set.Ici 0 \ F) ∩ Set.Ioi M = (Set.Ici 0 \ F) ∩ Set.Ici M := by
      ext r
      simp only [Set.mem_inter_iff, Set.mem_diff, Set.mem_Ioi, Set.mem_Ici]
      constructor
      · rintro ⟨hr, h⟩; exact ⟨hr, h.le⟩
      · rintro ⟨⟨hrI, hrF⟩, h⟩
        exact ⟨⟨hrI, hrF⟩, lt_of_le_of_ne h (fun he => hrF (he ▸ hMF))⟩
    have hoc := interval_open_closed_in_diff hsub isOpen_Ioi isClosed_Ici hUC
    exact ⟨hMt, hsub, hoc.1, hoc.2⟩

private lemma isBounded_rayMap_Ioo {n : ℕ} (j : Fin 4) (k : Fin n) (a b : ℝ) :
    Bornology.IsBounded (rayMap j k '' Set.Ioo a b) := by
  exact (rayMap_isometry j k).lipschitz.isBounded_image (Metric.isBounded_Ioo a b)

private lemma not_isBounded_rayMap_Ioi {n : ℕ} (j : Fin 4) (k : Fin n) (M : ℝ) :
    ¬ Bornology.IsBounded (rayMap j k '' Set.Ioi M) := by
  intro hb
  rw [Metric.isBounded_iff] at hb
  rcases hb with ⟨C, hC⟩
  let x1 := rayMap j k (M + 1)
  let x2 := rayMap j k (M + 1 + (max C 0 + 1))
  have hx1 : x1 ∈ rayMap j k '' Set.Ioi M := ⟨M + 1, lt_add_one M, rfl⟩
  have hx2 : x2 ∈ rayMap j k '' Set.Ioi M :=
    ⟨M + 1 + (max C 0 + 1), show M < M + 1 + (max C 0 + 1) by linarith [le_max_right C 0], rfl⟩
  have hd := hC hx1 hx2
  rw [(rayMap_isometry j k).dist_eq] at hd
  have habs : dist (M + 1) (M + 1 + (max C 0 + 1)) = max C 0 + 1 := by
    rw [Real.dist_eq, abs_of_neg (by linarith [le_max_right C 0])]
    ring
  linarith [le_max_left C 0]

private noncomputable def rayVtx {n : ℕ} (j : Fin 4) (k : Fin n) : Set ℝ :=
  if hitsTarget j k then
    Set.Icc 0 (rayEnd k) ∩ (rayMap j k ⁻¹' vertices n)
  else
    Set.Ici 0 ∩ (rayMap j k ⁻¹' vertices n)

private lemma rayVtx_finite {n : ℕ} (j : Fin 4) (k : Fin n) : (rayVtx j k).Finite := by
  have hpre : (rayMap j k ⁻¹' vertices n).Finite :=
    (vertices_finite n).preimage (rayMap_inj j k).injOn
  unfold rayVtx
  split_ifs
  · exact hpre.subset Set.inter_subset_right
  · exact hpre.subset Set.inter_subset_right

private lemma zero_mem_rayVtx {n : ℕ} (j : Fin 4) (k : Fin n) : (0 : ℝ) ∈ rayVtx j k := by
  have h0v : rayMap j k 0 ∈ vertices n := by
    apply Set.mem_union_left
    exact ⟨j, by simp [rayMap]⟩
  unfold rayVtx
  split_ifs
  · exact ⟨⟨le_rfl, (rayEnd_pos k).le⟩, h0v⟩
  · exact ⟨show (0 : ℝ) ≤ 0 from le_rfl, h0v⟩

private lemma rayEnd_mem_rayVtx {n : ℕ} (hn : 0 < n) (j : Fin 4) (k : Fin n)
    (hh : hitsTarget j k) : rayEnd k ∈ rayVtx j k := by
  have hv : rayMap j k (rayEnd k) ∈ vertices n := by
    apply Set.mem_union_left
    rcases hh with h2 | h3 | h5
    · obtain ⟨i, hij, hiw⟩ := exists_source_ratio j (Or.inl rfl)
      have hhit := (hit_iff hn j i hij k 2 (by norm_num)).mpr (Or.inl ⟨hiw, rfl, h2⟩)
      have hrend : rayEnd k = 2 := by simp [rayEnd, h2]
      exact ⟨i, by simpa [rayMap, hrend] using hhit.symm⟩
    · obtain ⟨i, hij, hiw⟩ := exists_source_ratio j (Or.inr (Or.inl rfl))
      have hhit := (hit_iff hn j i hij k (Real.sqrt 2) (by positivity)).mpr
        (Or.inr (Or.inl ⟨hiw, rfl, h3⟩))
      have h2ne : 2 * k.val ≠ n := by omega
      have hrend : rayEnd k = Real.sqrt 2 := by simp [rayEnd, h2ne]
      exact ⟨i, by simpa [rayMap, hrend] using hhit.symm⟩
    · obtain ⟨i, hij, hiw⟩ := exists_source_ratio j (Or.inr (Or.inr rfl))
      have hhit := (hit_iff hn j i hij k (Real.sqrt 2) (by positivity)).mpr
        (Or.inr (Or.inr ⟨hiw, rfl, h5⟩))
      have h2ne : 2 * k.val ≠ n := by omega
      have hrend : rayEnd k = Real.sqrt 2 := by simp [rayEnd, h2ne]
      exact ⟨i, by simpa [rayMap, hrend] using hhit.symm⟩
  simp [rayVtx, hh, (rayEnd_pos k).le, hv]

private lemma trace_diff_eq_image {n : ℕ} (hn : 0 < n) (j : Fin 4) (k : Fin n) :
    trace j k \ vertices n =
      rayMap j k '' ((if hitsTarget j k then Set.Icc 0 (rayEnd k) else Set.Ici 0) \ rayVtx j k) := by
  by_cases hh : hitsTarget j k
  · simp only [hh, ↓reduceIte, rayVtx, trace_eq_of_hits hn j k hh]
    ext z
    simp only [Set.mem_diff, Set.mem_image]
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hzv⟩
      exact ⟨t, ⟨ht, fun h => hzv h.2⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hnt⟩, rfl⟩
      exact ⟨⟨t, ht, rfl⟩, fun hv => hnt ⟨ht, hv⟩⟩
  · simp only [hh, ↓reduceIte, rayVtx, trace_eq_of_not_hits hn j k hh]
    ext z
    simp only [Set.mem_diff, Set.mem_image]
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hzv⟩
      exact ⟨t, ⟨ht, fun h => hzv h.2⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hnt⟩, rfl⟩
      exact ⟨⟨t, ht, rfl⟩, fun hv => hnt ⟨ht, hv⟩⟩

private noncomputable def unboundedTail {n : ℕ} (j : Fin 4) (k : Fin n) : Set ℂ :=
  let hF := rayVtx_finite j k
  let M := hF.toFinset.max' (hF.toFinset_nonempty.mpr ⟨0, zero_mem_rayVtx j k⟩)
  rayMap j k '' Set.Ioi M

private lemma unboundedTail_mem {n : ℕ} (hn : 0 < n) (j : Fin 4) (k : Fin n)
    (hh : ¬ hitsTarget j k) :
    unboundedTail j k ∈ rayEdges n ∧ ¬ Bornology.IsBounded (unboundedTail j k) := by
  let hF := rayVtx_finite j k
  let M := hF.toFinset.max' (hF.toFinset_nonempty.mpr ⟨0, zero_mem_rayVtx j k⟩)
  have hMF : M ∈ rayVtx j k := hF.mem_toFinset.mp (Finset.max'_mem _ _)
  have hM0 : 0 ≤ M := Finset.le_max' _ 0 (hF.mem_toFinset.mpr (zero_mem_rayVtx j k))
  have hsub : Set.Ioi M ⊆ Set.Ici 0 \ rayVtx j k := by
    intro r hr
    have hMr : M < r := hr
    refine ⟨hM0.trans hMr.le, fun hrF => ?_⟩
    have hle : r ≤ M := Finset.le_max' _ r (hF.mem_toFinset.mpr hrF)
    exact not_lt_of_ge hle hMr
  have hUC : (Set.Ici 0 \ rayVtx j k) ∩ Set.Ioi M = (Set.Ici 0 \ rayVtx j k) ∩ Set.Ici M := by
    ext r
    simp only [Set.mem_inter_iff, Set.mem_diff, Set.mem_Ioi, Set.mem_Ici]
    constructor
    · rintro ⟨hr, h⟩; exact ⟨hr, h.le⟩
    · rintro ⟨⟨hrI, hrF⟩, h⟩
      exact ⟨⟨hrI, hrF⟩, lt_of_le_of_ne h (fun he => hrF (he ▸ hMF))⟩
  have hoc := interval_open_closed_in_diff hsub isOpen_Ioi isClosed_Ici hUC
  have hocA := image_open_closed_on_ray j k hsub hoc.1 hoc.2
  have hAeq : rayMap j k '' (Set.Ici 0 \ rayVtx j k) = trace j k \ vertices n := by
    rw [trace_diff_eq_image hn j k]
    simp [hh]
  rw [hAeq] at hocA
  have hUA : unboundedTail j k ⊆ trace j k \ vertices n := by
    rw [← hAeq]
    exact Set.image_mono hsub
  have hUconn : IsPreconnected (unboundedTail j k) :=
    isPreconnected_Ioi.image _ (rayMap_isometry j k).continuous.continuousOn
  have hclA := trace_clopen_in_s hn j k
  have hAs : trace j k \ vertices n ⊆ drawing n \ vertices n := by
    intro z ⟨hz, hzv⟩
    exact ⟨⟨j, k, hz⟩, hzv⟩
  let x := rayMap j k (M + 1)
  have hxU : x ∈ unboundedTail j k := ⟨M + 1, lt_add_one M, rfl⟩
  have hxs : x ∈ drawing n \ vertices n := hAs (hUA hxU)
  have hcc := mem_rayEdges_clopen_piece hAs hclA.1 hclA.2 hUA hUconn hocA.1 hocA.2 hxU
  refine ⟨⟨x, hxs, hcc⟩, not_isBounded_rayMap_Ioi j k M⟩

private lemma rayEdges_component_cases {n : ℕ} (hn : 0 < n) {e : Set ℂ} (he : e ∈ rayEdges n) :
    (∃ (j : Fin 4) (k : Fin n) (a b : ℝ), a ∈ rayVtx j k ∧ b ∈ rayVtx j k ∧ a < b ∧
      e = rayMap j k '' Set.Ioo a b) ∨
    (∃ (j : Fin 4) (k : Fin n), ¬ hitsTarget j k ∧ e = unboundedTail j k) := by
  rcases he with ⟨z, ⟨⟨j, k, hzj⟩, hzv⟩, rfl⟩
  have hzA : z ∈ trace j k \ vertices n := ⟨hzj, hzv⟩
  rw [trace_diff_eq_image hn j k] at hzA
  have hclA := trace_clopen_in_s hn j k
  have hAs : trace j k \ vertices n ⊆ drawing n \ vertices n := by
    intro w ⟨hw, hwv⟩
    exact ⟨⟨j, k, hw⟩, hwv⟩
  by_cases hh : hitsTarget j k
  · rw [if_pos hh] at hzA
    rcases hzA with ⟨t, ht, rfl⟩
    obtain ⟨a, haF, b, hbF, hab, htab, hsub, hoc1, hoc2⟩ :=
      finite_diff_component_Icc (rayEnd_pos k) (rayVtx_finite j k)
        (zero_mem_rayVtx j k) (rayEnd_mem_rayVtx hn j k hh) ht
    have hocA := image_open_closed_on_ray j k hsub hoc1 hoc2
    have hAeq : rayMap j k '' (Set.Icc 0 (rayEnd k) \ rayVtx j k) = trace j k \ vertices n := by
      rw [trace_diff_eq_image hn j k, if_pos hh]
    rw [hAeq] at hocA
    have hUA : rayMap j k '' Set.Ioo a b ⊆ trace j k \ vertices n := by
      rw [← hAeq]
      exact Set.image_mono hsub
    have hUconn : IsPreconnected (rayMap j k '' Set.Ioo a b) :=
      isPreconnected_Ioo.image _ (rayMap_isometry j k).continuous.continuousOn
    have hcc := mem_rayEdges_clopen_piece hAs hclA.1 hclA.2 hUA hUconn hocA.1 hocA.2
      ⟨t, htab, rfl⟩
    left
    exact ⟨j, k, a, b, haF, hbF, hab, hcc⟩
  · rw [if_neg hh] at hzA
    rcases hzA with ⟨t, ht, rfl⟩
    have hAeq : rayMap j k '' (Set.Ici 0 \ rayVtx j k) = trace j k \ vertices n := by
      rw [trace_diff_eq_image hn j k, if_neg hh]
    rcases finite_diff_component_Ici (rayVtx_finite j k) (zero_mem_rayVtx j k) ht with
      ⟨a, haF, b, hbF, hab, htab, hsub, hoc1, hoc2⟩ | ⟨htM, hsub, hoc1, hoc2⟩
    · have hocA := image_open_closed_on_ray j k hsub hoc1 hoc2
      rw [hAeq] at hocA
      have hUA : rayMap j k '' Set.Ioo a b ⊆ trace j k \ vertices n := by
        rw [← hAeq]
        exact Set.image_mono hsub
      have hUconn : IsPreconnected (rayMap j k '' Set.Ioo a b) :=
        isPreconnected_Ioo.image _ (rayMap_isometry j k).continuous.continuousOn
      have hcc := mem_rayEdges_clopen_piece hAs hclA.1 hclA.2 hUA hUconn hocA.1 hocA.2
        ⟨t, htab, rfl⟩
      left
      exact ⟨j, k, a, b, haF, hbF, hab, hcc⟩
    · have hocA := image_open_closed_on_ray j k hsub hoc1 hoc2
      rw [hAeq] at hocA
      have hUA : unboundedTail j k ⊆ trace j k \ vertices n := by
        rw [← hAeq]
        exact Set.image_mono hsub
      have hUconn : IsPreconnected (unboundedTail j k) :=
        isPreconnected_Ioi.image _ (rayMap_isometry j k).continuous.continuousOn
      have hcc := mem_rayEdges_clopen_piece hAs hclA.1 hclA.2 hUA hUconn hocA.1 hocA.2
        ⟨t, htM, rfl⟩
      right
      exact ⟨j, k, hh, hcc⟩

private lemma trace_not_hits_inj {n : ℕ} (hn : 0 < n) {j j' : Fin 4} {k k' : Fin n}
    (hh : ¬ hitsTarget j k) (ht : trace j k = trace j' k') : (j, k) = (j', k') := by
  have hF := rayVtx_finite j k
  let M := hF.toFinset.max' (hF.toFinset_nonempty.mpr ⟨0, zero_mem_rayVtx j k⟩)
  let z := rayMap j k (M + 1)
  have hz_mem : z ∈ trace j k \ vertices n := by
    rw [trace_diff_eq_image hn j k, if_neg hh]
    simp only [Set.mem_image, Set.mem_sdiff, Set.mem_Ici]
    have hM0 : 0 ≤ M := Finset.le_max' _ 0 (hF.mem_toFinset.mpr (zero_mem_rayVtx j k))
    refine ⟨M + 1, ⟨by linarith, fun hmem => ?_⟩, rfl⟩
    have hle : M + 1 ≤ M := Finset.le_max' _ (M + 1) (hF.mem_toFinset.mpr hmem)
    linarith
  have hz1 : z ∈ trace j k := hz_mem.1
  have hz2 : z ∈ trace j' k' := ht ▸ hz1
  rcases hz1 with ⟨t, ht0, hzt, hav1⟩
  rcases hz2 with ⟨t', ht'0, hzt', hav2⟩
  have hc : cross (direction j k) (direction j' k') = 0 := by
    by_contra hne
    exact hz_mem.2 (Set.mem_union_right _ ⟨j, j', k, k', ⟨t, ht0, hzt, hav1⟩, ⟨t', ht'0, hzt', hav2⟩, hne⟩)
  rcases cross_zero_dir_cases j j' k k' hc with hdir | hdir
  · have ht_pos : 0 < t := by
      rcases eq_or_lt_of_le ht0 with rfl | h
      · exact False.elim (hz_mem.2 (Set.mem_union_left _ ⟨j, by simpa using hzt.symm⟩))
      · exact h
    have ht'_pos : 0 < t' := by
      rcases eq_or_lt_of_le ht'0 with rfl | h
      · exact False.elim (hz_mem.2 (Set.mem_union_left _ ⟨j', by simpa using hzt'.symm⟩))
      · exact h
    have hzz' : source j + (t : ℂ) * direction j k = source j' + (t' : ℂ) * direction j' k' :=
      hzt.symm.trans hzt'
    rw [hdir] at hzz'
    rcases lt_trichotomy t t' with hlt | rfl | hgt
    · have hjne : j' ≠ j := by
        intro hjj'
        have hzz'' : source j + (t : ℂ) * direction j k = source j + (t' : ℂ) * direction j k := by
          simpa [hjj'] using hzz'
        have : ((t' - t : ℝ) : ℂ) * direction j k = 0 := by
          push_cast
          linear_combination -hzz''
        rcases mul_eq_zero.mp this with h | h
        · have : t' - t = 0 := by exact_mod_cast h
          linarith
        · exact direction_ne_zero j k h
      exfalso
      refine hav2 j (t' - t) hjne.symm (by linarith) (by linarith) ?_
      rw [hdir]; push_cast; linear_combination -hzz'
    · have hs : source j = source j' := by linear_combination hzz'
      obtain rfl := source_inj hs
      obtain rfl := direction_inj hn j hdir.symm
      rfl
    · have hjne : j ≠ j' := by
        rintro rfl
        have : ((t - t' : ℝ) : ℂ) * direction j k = 0 := by
          push_cast
          linear_combination hzz'
        rcases mul_eq_zero.mp this with h | h
        · have : t - t' = 0 := by exact_mod_cast h
          linarith
        · exact direction_ne_zero j k h
      exfalso
      refine hav1 j' (t - t') hjne.symm (by linarith) (by linarith) ?_
      push_cast; linear_combination hzz'
  · exfalso
    have hzz' : source j + (t : ℂ) * direction j k = source j' + (t' : ℂ) * direction j' k' :=
      hzt.symm.trans hzt'
    have hjne : j ≠ j' := by
      rintro rfl
      have h0 : ((t + t' : ℝ) : ℂ) * direction j k = 0 := by
        rw [hdir] at hzz'
        push_cast
        linear_combination hzz'
      have ht_pos : 0 < t := by
        rcases eq_or_lt_of_le ht0 with rfl | h
        · exact False.elim (hz_mem.2 (Set.mem_union_left _ ⟨j, by simpa using hzt.symm⟩))
        · exact h
      rcases mul_eq_zero.mp h0 with h | h
      · have : t + t' = 0 := by exact_mod_cast h
        linarith
      · exact direction_ne_zero j k h
    have hend : source j + ((t + t' : ℝ) : ℂ) * direction j k = source j' := by
      rw [hdir] at hzz'
      push_cast
      linear_combination hzz'
    have hhit := (hit_iff hn j j' hjne.symm k (t + t') (by
      rcases eq_or_lt_of_le ht0 with rfl | h
      · exact False.elim (hz_mem.2 (Set.mem_union_left _ ⟨j, by simpa using hzt.symm⟩))
      · linarith)).mp hend
    rcases hhit with ⟨_, _, h2⟩ | ⟨_, _, h3⟩ | ⟨_, _, h5⟩
    · exact hh (Or.inl h2)
    · exact hh (Or.inr (Or.inl h3))
    · exact hh (Or.inr (Or.inr h5))

theorem main_proof : OMA.R_oeis_a338423_R1.H1 := by
  intro n hn3 hn642
  have hn : 0 < n := by omega
  constructor
  · have hbound : rayEdges n ⊆
        (⋃ p : Fin 4 × Fin n,
          (fun q : ℝ × ℝ => rayMap p.1 p.2 '' Set.Ioo q.1 q.2) '' (rayVtx p.1 p.2 ×ˢ rayVtx p.1 p.2)) ∪
        Set.range (fun p : Fin 4 × Fin n => unboundedTail p.1 p.2) := by
      intro e he
      rcases rayEdges_component_cases hn he with ⟨j, k, a, b, ha, hb, _, rfl⟩ | ⟨j, k, _, rfl⟩
      · left
        refine Set.mem_iUnion.mpr ⟨(j, k), ⟨(a, b), ⟨ha, hb⟩, rfl⟩⟩
      · right
        exact ⟨(j, k), rfl⟩
    refine Set.Finite.subset (Set.Finite.union ?_ (Set.finite_range _)) hbound
    refine Set.finite_iUnion fun p => ?_
    exact ((rayVtx_finite p.1 p.2).prod (rayVtx_finite p.1 p.2)).image _
  · let good : Finset (Fin 4 × Fin n) :=
      Finset.univ.filter fun p => ¬ (2 * p.2.val = n ∨ 8 * p.2.val = 3 * n ∨ 8 * p.2.val = 5 * n)
    let U : Set (Set ℂ) := {e ∈ rayEdges n | ¬ Bornology.IsBounded e}
    have hU_eq : U = (fun p : Fin 4 × Fin n => unboundedTail p.1 p.2) '' (good : Set (Fin 4 × Fin n)) := by
      ext e
      simp only [U, Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe, good, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨he, hnb⟩
        rcases rayEdges_component_cases hn he with ⟨j, k, a, b, _, _, _, rfl⟩ | ⟨j, k, hh, rfl⟩
        · exact False.elim (hnb (isBounded_rayMap_Ioo j k a b))
        · exact ⟨(j, k), hh, rfl⟩
      · rintro ⟨⟨j, k⟩, hh, rfl⟩
        exact unboundedTail_mem hn j k hh
    have hinj : Set.InjOn (fun p : Fin 4 × Fin n => unboundedTail p.1 p.2) (good : Set (Fin 4 × Fin n)) := by
      intro p hp q hq heq
      simp only [Finset.mem_coe, good, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      have hF := rayVtx_finite p.1 p.2
      let M := hF.toFinset.max' (hF.toFinset_nonempty.mpr ⟨0, zero_mem_rayVtx p.1 p.2⟩)
      have hM0 : 0 ≤ M := Finset.le_max' _ 0 (hF.mem_toFinset.mpr (zero_mem_rayVtx p.1 p.2))
      let z := rayMap p.1 p.2 (M + 1)
      have hzU : z ∈ unboundedTail p.1 p.2 := ⟨M + 1, lt_add_one M, rfl⟩
      have hz_diff_p : z ∈ trace p.1 p.2 \ vertices n := by
        rw [trace_diff_eq_image hn p.1 p.2, if_neg (show ¬ hitsTarget p.1 p.2 from hp)]
        refine ⟨M + 1, ⟨add_nonneg hM0 zero_le_one, fun hm => ?_⟩, rfl⟩
        exact absurd (Finset.le_max' _ (M + 1) (hF.mem_toFinset.mpr hm)) (not_le_of_gt (lt_add_one M))
      have hz_in_q : z ∈ unboundedTail q.1 q.2 := by simpa [heq] using hzU
      rcases hz_in_q with ⟨t', ht', hzt'⟩
      have hFq := rayVtx_finite q.1 q.2
      have hz_diff_q : z ∈ trace q.1 q.2 := by
        have hM'0 : 0 ≤ hFq.toFinset.max' (hFq.toFinset_nonempty.mpr ⟨0, zero_mem_rayVtx q.1 q.2⟩) :=
          Finset.le_max' _ 0 (hFq.mem_toFinset.mpr (zero_mem_rayVtx q.1 q.2))
        have htrace_q : trace q.1 q.2 = rayMap q.1 q.2 '' Set.Ici 0 :=
          trace_eq_of_not_hits hn q.1 q.2 hq
        rw [htrace_q]
        exact ⟨t', hM'0.trans (le_of_lt ht'), hzt'⟩
      have htr := trace_eq_of_inter_nonvertex hn p.1 q.1 p.2 q.2 hz_diff_p.1 hz_diff_p.2 hz_diff_q
      exact trace_not_hits_inj hn hp htr
    change (U.ncard : ℤ) = _
    rw [hU_eq, hinj.ncard_image, Set.ncard_coe_finset]
    have hcount : (good.card : ℤ) =
        4 * (n : ℤ) - (if n % 2 = 0 then 4 else 0) - (if n % 8 = 0 then 8 else 0) := by
      let row : Finset (Fin n) :=
        Finset.univ.filter fun k => ¬ (2 * k.val = n ∨ 8 * k.val = 3 * n ∨ 8 * k.val = 5 * n)
      have hgood_prod : good = Finset.univ ×ˢ row := by
        ext ⟨j, k⟩
        simp [good, row]
      rw [hgood_prod, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      let bad : Finset (Fin n) :=
        Finset.univ.filter fun k => 2 * k.val = n ∨ 8 * k.val = 3 * n ∨ 8 * k.val = 5 * n
      have hrow_card : row.card + bad.card = n := by
        have hdisj : Disjoint row bad := Finset.disjoint_filter.mpr fun k _ h1 h2 => h1 h2
        have hun : row ∪ bad = Finset.univ := by
          ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
            row, bad]
          exact (Classical.em _).symm
        rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]
      let b2 : Finset (Fin n) := Finset.univ.filter fun k => 2 * k.val = n
      let b3 : Finset (Fin n) := Finset.univ.filter fun k => 8 * k.val = 3 * n
      let b5 : Finset (Fin n) := Finset.univ.filter fun k => 8 * k.val = 5 * n
      have hbad_eq : bad = b2 ∪ (b3 ∪ b5) := by
        ext k; simp [bad, b2, b3, b5]
      have hd23 : Disjoint b2 (b3 ∪ b5) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [b2, b3, b5, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
        rcases hk2 with h | h <;> omega
      have hd35 : Disjoint b3 b5 := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [b3, b5, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
        omega
      have hb2 : b2.card = if n % 2 = 0 then 1 else 0 := by
        split_ifs with h
        · have hk : ∃ k : Fin n, b2 = {k} := by
            refine ⟨⟨n / 2, by omega⟩, ?_⟩
            ext x; simp only [b2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff]
            omega
          rcases hk with ⟨k, hk⟩
          rw [hk, Finset.card_singleton]
        · have hk : b2 = ∅ := by
            ext x; simp only [b2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            omega
          rw [hk, Finset.card_empty]
      have hb3 : b3.card = if n % 8 = 0 then 1 else 0 := by
        split_ifs with h
        · have hk : ∃ k : Fin n, b3 = {k} := by
            refine ⟨⟨3 * n / 8, by omega⟩, ?_⟩
            ext x; simp only [b3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff]
            omega
          rcases hk with ⟨k, hk⟩
          rw [hk, Finset.card_singleton]
        · have hk : b3 = ∅ := by
            ext x; simp only [b3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            omega
          rw [hk, Finset.card_empty]
      have hb5 : b5.card = if n % 8 = 0 then 1 else 0 := by
        split_ifs with h
        · have hk : ∃ k : Fin n, b5 = {k} := by
            refine ⟨⟨5 * n / 8, by omega⟩, ?_⟩
            ext x; simp only [b5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff]
            omega
          rcases hk with ⟨k, hk⟩
          rw [hk, Finset.card_singleton]
        · have hk : b5 = ∅ := by
            ext x; simp only [b5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            omega
          rw [hk, Finset.card_empty]
      have hbad_card : bad.card = (if n % 2 = 0 then 1 else 0) + (if n % 8 = 0 then 2 else 0) := by
        rw [hbad_eq, Finset.card_union_of_disjoint hd23, Finset.card_union_of_disjoint hd35,
          hb2, hb3, hb5]
        split_ifs <;> omega
      have hbad_le : bad.card ≤ n := by omega
      have hrow_z : (row.card : ℤ) = (n : ℤ) - (if n % 2 = 0 then 1 else 0) - (if n % 8 = 0 then 2 else 0) := by
        split_ifs at hbad_card ⊢ <;> omega
      push_cast
      rw [hrow_z]
      split_ifs <;> ring
    exact hcount

end OMA.P_oeis_a338423_R1_H1

theorem OMA.solution : OMA.R_oeis_a338423_R1.H1 :=
  OMA.P_oeis_a338423_R1_H1.main_proof
