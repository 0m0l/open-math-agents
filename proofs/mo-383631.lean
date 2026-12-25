import OMAStatements.S_mo_383631

open OMA.S_mo_383631
open scoped BigOperators

private theorem frob_entries {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) :
    frobSq r M = ∑ i, ∑ j, ((M j i).re ^ 2 + (M j i).im ^ 2) := by
  unfold frobSq Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

private theorem frob_nonneg {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) :
    0 ≤ frobSq r M := by
  rw [frob_entries]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity

private theorem frob_eq_zero {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) :
    frobSq r M = 0 ↔ M = 0 := by
  constructor
  · intro h
    rw [frob_entries] at h
    ext j i
    have h₁ : (∑ j, ((M j i).re ^ 2 + (M j i).im ^ 2)) ≤ 0 := by
      rw [← h]
      exact Finset.single_le_sum (f := fun a : Fin r => ∑ b, ((M b a).re ^ 2 + (M b a).im ^ 2))
        (fun a _ => Finset.sum_nonneg fun b _ => by
        positivity) (Finset.mem_univ i)
    have h₂ : (M j i).re ^ 2 + (M j i).im ^ 2 ≤
        ∑ j, ((M j i).re ^ 2 + (M j i).im ^ 2) :=
      Finset.single_le_sum (f := fun a => (M a i).re ^ 2 + (M a i).im ^ 2)
        (fun a _ => by positivity) (Finset.mem_univ j)
    have h₃ := h₂.trans h₁
    apply Complex.ext
    · simp only [Matrix.zero_apply, Complex.zero_re]
      nlinarith [sq_nonneg (M j i).im]
    · simp only [Matrix.zero_apply, Complex.zero_im]
      nlinarith [sq_nonneg (M j i).re]
  · rintro rfl
    simp [frob_entries]

private theorem trace_real {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) :
    M.trace.re = ∑ i, (M i i).re := by
  simp [Matrix.trace, Complex.re_sum]

private theorem frob_shift {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) (c : ℝ) :
    frobSq r (M - (c : ℂ) • 1) = frobSq r M + ((r : ℝ) * c ^ 2 - 2 * c * M.trace.re) := by
  classical
  rw [frob_entries, frob_entries, trace_real]
  calc
    _ = ∑ i : Fin r, ((∑ j, ((M j i).re ^ 2 + (M j i).im ^ 2)) +
        (c ^ 2 - 2 * c * (M i i).re)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hs : (∑ j : Fin r, if j = i then c ^ 2 - 2 * c * (M j i).re else 0) =
          c ^ 2 - 2 * c * (M i i).re := by simp
      rw [← hs, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h : j = i
      · subst j
        simp [Matrix.one_apply]
        ring
      · simp [Matrix.one_apply, h, eq_comm]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp

theorem OMA.solution : type_of% @OMA.S_mo_383631.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r₁ r₂ d₁ d₂ hr₁ hr₂
    dsimp
    have hr := add_pos hr₁ hr₂
    have h₁ := div_mul_cancel₀ d₁ hr₁.ne'
    have h₂ := div_mul_cancel₀ d₂ hr₂.ne'
    constructor
    · rw [lt_div_iff₀ hr, div_lt_iff₀ hr]
      constructor <;> intro h
      · have hx : d₁ / r₁ < d₂ / r₂ := (lt_div_iff₀ hr₂).2 (by linarith)
        nlinarith [mul_pos (sub_pos.mpr hx) hr₁]
      · have hx : d₁ / r₁ < d₂ / r₂ := (div_lt_iff₀ hr₁).2 (by linarith)
        nlinarith [mul_pos (sub_pos.mpr hx) hr₂]
    constructor
    · rw [eq_div_iff hr.ne', div_eq_iff hr.ne']
      constructor <;> intro h
      · have hx : d₁ / r₁ = d₂ / r₂ := (eq_div_iff hr₂.ne').2 (by linarith)
        rw [← hx]
        linarith
      · have hx : d₁ / r₁ = d₂ / r₂ := (div_eq_iff hr₁.ne').2 (by linarith)
        rw [hx]
        linarith
    · rw [div_lt_iff₀ hr, lt_div_iff₀ hr]
      constructor <;> intro h
      · have hx : d₂ / r₂ < d₁ / r₁ := (div_lt_iff₀ hr₂).2 (by linarith)
        nlinarith [mul_pos (sub_pos.mpr hx) hr₁]
      · have hx : d₂ / r₂ < d₁ / r₁ := (lt_div_iff₀ hr₁).2 (by linarith)
        nlinarith [mul_pos (sub_pos.mpr hx) hr₂]
  · intro k r d c hk hr hd
    letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have hs : 0 < ∑ i, r i := Finset.sum_pos (fun i _ => hr i) Finset.univ_nonempty
    rw [div_eq_iff hs.ne', Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (div_eq_iff (hr i).ne').1 (hd i)
  · intro r A c hr hA
    have hn : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [hA, trace_real, eq_div_iff hn]
    simp [Matrix.one_apply, mul_comm]
  · intro r A hr hA
    dsimp
    have hn : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    have he : frobSq r A =
        frobSq r (A - ((A.trace.re / (r : ℝ) : ℝ) : ℂ) • 1) +
          A.trace.re ^ 2 / (r : ℝ) := by
      rw [frob_shift]
      field_simp
      <;> ring
    refine ⟨he, ?_, ?_⟩
    · have hp := frob_nonneg (A - ((A.trace.re / (r : ℝ) : ℝ) : ℂ) • 1)
      linarith
    · change frobSq r A = A.trace.re ^ 2 / (r : ℝ) ↔
        A = ((A.trace.re / (r : ℝ) : ℝ) : ℂ) • 1
      rw [he, add_eq_right, frob_eq_zero, sub_eq_zero]
