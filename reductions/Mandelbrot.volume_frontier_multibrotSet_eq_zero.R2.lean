import FormalConjectures.Wikipedia.Mandelbrot

/-!
# Critical orbit recurrence split

Avila, Lyubich and Shen (Parapuzzle of the Multibrot set and typical
dynamics of unimodal maps, arXiv:0804.2197) show that almost every
complex unicritical parameter is hyperbolic or infinitely renormalizable.
The non-recurrent part of the boundary can therefore be attacked via
the known typical-dynamics theory, separately from the recurrent part
which contains the outstanding infinitely renormalizable case.

The degenerate exponents are handled by explicit orbit computations.
-/

namespace OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R2

open MeasureTheory Mandelbrot Filter Bornology Metric Set Function

/-- The critical orbit returns arbitrarily late and arbitrarily close to
the critical point. This is the recurrent portion of the boundary. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    volume {c : ℂ | c ∈ frontier (multibrotSet n) ∧
      ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N,
        ‖(fun z : ℂ => z ^ n + c)^[k] 0‖ < ε} = 0

/-- The non-recurrent boundary portion. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    volume {c : ℂ | c ∈ frontier (multibrotSet n) ∧
      ¬ (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N,
        ‖(fun z : ℂ => z ^ n + c)^[k] 0‖ < ε)} = 0

lemma zero_exp : multibrotSet 0 = Set.univ := by
  ext c
  simp only [mem_univ, iff_true, multibrotSet, mem_setOf_eq]
  intro h
  rw [← tendsto_norm_atTop_iff_cobounded] at h
  obtain ⟨K,hK⟩ := eventually_atTop.mp (tendsto_atTop.1 h (‖(1 : ℂ) + c‖ + 1))
  have hh := hK (K + 1) (by omega)
  simp [Function.iterate_succ_apply'] at hh
  linarith

lemma one_exp : multibrotSet 1 = {0} := by
  ext c
  have horbit (k : ℕ) : (fun z : ℂ => z ^ (1 : ℕ) + c)^[k] 0 = k • c := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, pow_one, succ_nsmul]
  simp only [multibrotSet, Set.mem_setOf_eq, Set.mem_singleton_iff]
  rw [← tendsto_norm_atTop_iff_cobounded]
  simp_rw [horbit, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
  constructor
  · intro h
    by_contra hc
    apply h
    simpa [mul_comm] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (norm_pos_iff.mpr hc)
  · rintro rfl h
    have hh := (tendsto_atTop.1 h (1 : ℝ))
    simp at hh
    obtain ⟨a, ha⟩ := hh
    have := ha a le_rfl
    linarith

theorem main : H1 → H2 → type_of% @Mandelbrot.volume_frontier_multibrotSet_eq_zero := by
  intro h1 h2 n
  by_cases hn : 2 ≤ n
  · have heq : frontier (multibrotSet n) =
        {c : ℂ | c ∈ frontier (multibrotSet n) ∧
          ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N,
            ‖(fun z : ℂ => z ^ n + c)^[k] 0‖ < ε} ∪
        {c : ℂ | c ∈ frontier (multibrotSet n) ∧
          ¬ (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N,
            ‖(fun z : ℂ => z ^ n + c)^[k] 0‖ < ε)} := by
      ext c
      simp only [mem_union, mem_setOf_eq]
      tauto
    rw [heq]
    exact measure_union_null (h1 n hn) (h2 n hn)
  · interval_cases n
    · rw [zero_exp, frontier_univ, measure_empty]
    · rw [one_exp]
      exact measure_mono_null (isClosed_singleton.frontier_subset) (measure_singleton _)

end OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R2
