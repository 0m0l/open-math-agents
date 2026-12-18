import OMAReductions.R_Mandelbrot_density_of_hyperbolicity_R1
import Mathlib

-- Step Mandelbrot.density_of_hyperbolicity.R1.H1: conjugation symmetry, escape bound, main cardioid
-- and period-2 bulb discharge for the density of hyperbolicity.
-- Credit: @faddat

namespace OMA.MandelR1H1

open Mandelbrot ComplexConjugate

/-- Derivative of the iterates of `w ↦ w ^ 2 + c`: the product of `2 * z_k` along the orbit. -/
theorem hasDerivAt_iter (c z : ℂ) : ∀ m : ℕ,
    HasDerivAt ((fun w : ℂ ↦ w ^ 2 + c)^[m])
      (∏ k ∈ Finset.range m, (2 * (fun w : ℂ ↦ w ^ 2 + c)^[k] z)) z := by
  intro m
  induction m with
  | zero => simpa using hasDerivAt_id z
  | succ m ih =>
    have hf : HasDerivAt (fun w : ℂ ↦ w ^ 2 + c)
        (2 * (fun w : ℂ ↦ w ^ 2 + c)^[m] z) ((fun w : ℂ ↦ w ^ 2 + c)^[m] z) := by
      simpa using (hasDerivAt_pow 2 ((fun w : ℂ ↦ w ^ 2 + c)^[m] z)).add_const c
    rw [Function.iterate_succ', Finset.prod_range_succ, mul_comm]
    exact hf.comp z ih

theorem iter_conj (c z : ℂ) : ∀ k : ℕ,
    (fun w : ℂ ↦ w ^ 2 + conj c)^[k] (conj z) = conj ((fun w : ℂ ↦ w ^ 2 + c)^[k] z) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp [map_add, map_pow]

theorem attr_of_deriv {c z : ℂ} {m : ℕ} (hm : 0 < m)
    (hp : (fun w : ℂ ↦ w ^ 2 + c)^[m] z = z)
    (hd : ‖∏ k ∈ Finset.range m, (2 * (fun w : ℂ ↦ w ^ 2 + c)^[k] z)‖ < 1) :
    IsAttractingCycle (fun w ↦ w ^ 2 + c) m z := by
  refine ⟨hm, hp, (hasDerivAt_iter c z m).differentiableAt, ?_⟩
  rw [(hasDerivAt_iter c z m).deriv]
  exact hd

theorem attr_conj {c : ℂ} {m : ℕ} {z : ℂ} (h : IsAttractingCycle (fun w ↦ w ^ 2 + c) m z) :
    IsAttractingCycle (fun w ↦ w ^ 2 + conj c) m (conj z) := by
  obtain ⟨hm, hp, -, hd⟩ := h
  rw [(hasDerivAt_iter c z m).deriv] at hd
  refine attr_of_deriv hm ?_ ?_
  · rw [iter_conj]
    have : (fun w : ℂ ↦ w ^ 2 + c)^[m] z = z := hp
    rw [this]
  · have : (∏ k ∈ Finset.range m, (2 * (fun w : ℂ ↦ w ^ 2 + conj c)^[k] (conj z)))
        = conj (∏ k ∈ Finset.range m, (2 * (fun w : ℂ ↦ w ^ 2 + c)^[k] z)) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [iter_conj, map_mul, map_ofNat]
    rw [this, Complex.norm_conj]
    exact hd

theorem mem_conj {c : ℂ} (h : c ∈ mandelbrotSet) : conj c ∈ mandelbrotSet := by
  rw [mandelbrotSet_eq] at h ⊢
  intro k
  have := iter_conj c 0 k
  rw [map_zero] at this
  rw [this, Complex.norm_conj]
  exact h k

theorem norm_le_two {c : ℂ} (h : c ∈ mandelbrotSet) : ‖c‖ ≤ 2 := by
  rw [mandelbrotSet_eq] at h
  simpa using h 1

theorem cardioid {μ : ℂ} (hμ : ‖μ‖ < 1) :
    ∃ m z, IsAttractingCycle (fun w ↦ w ^ 2 + (μ / 2 - μ ^ 2 / 4)) m z := by
  refine ⟨1, μ / 2, attr_of_deriv one_pos ?_ ?_⟩
  · simp only [Function.iterate_one]
    ring
  · simp only [Finset.prod_range_one, Function.iterate_zero, id_eq]
    have : (2 : ℂ) * (μ / 2) = μ := by ring
    rw [this]
    exact hμ

theorem bulb {c : ℂ} (hc : ‖c + 1‖ < 1 / 4) :
    ∃ m z, IsAttractingCycle (fun w ↦ w ^ 2 + c) m z := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (-3 - 4 * c)
  have h1 : ((-1 + s) / 2) ^ 2 + c = (-1 - s) / 2 := by linear_combination (-1 / 4 : ℂ) * hs
  have h2 : ((-1 - s) / 2) ^ 2 + c = (-1 + s) / 2 := by linear_combination (-1 / 4 : ℂ) * hs
  refine ⟨2, (-1 + s) / 2, attr_of_deriv two_pos ?_ ?_⟩
  · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [h1, h2]
  · simp only [Finset.prod_range_succ, Finset.prod_range_zero, Function.iterate_succ,
      Function.iterate_zero, Function.comp_apply, id_eq, one_mul]
    rw [h1]
    have : 2 * ((-1 + s) / 2) * (2 * ((-1 - s) / 2)) = 4 * (c + 1) := by
      linear_combination hs
    rw [this, norm_mul]
    have h4 : ‖(4 : ℂ)‖ = 4 := by simp
    rw [h4]
    linarith

end OMA.MandelR1H1

open OMA.MandelR1H1 Mandelbrot ComplexConjugate in
theorem OMA.solution : OMA.R_Mandelbrot_density_of_hyperbolicity_R1.H1 := by
  intro P c hc
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases hcard : ∃ μ : ℂ, ‖μ‖ < 1 ∧ c = μ / 2 - μ ^ 2 / 4
  · obtain ⟨μ, hμ, rfl⟩ := hcard
    exact ⟨_, cardioid hμ, by simpa using hε⟩
  push_neg at hcard
  by_cases hb : ‖c + 1‖ < 1 / 4
  · exact ⟨c, bulb hb, by simpa using hε⟩
  by_cases him : 0 ≤ c.im
  · obtain ⟨c', hc', hat⟩ := P c hc him (norm_le_two hc) hcard hb ε hε
    exact ⟨c', hat, by rw [dist_eq_norm, norm_sub_rev]; exact hc'⟩
  · have hc1 : conj c ∈ mandelbrotSet := mem_conj hc
    have him1 : 0 ≤ (conj c).im := by
      rw [Complex.conj_im]; linarith
    have hcard1 : ∀ μ : ℂ, ‖μ‖ < 1 → conj c ≠ μ / 2 - μ ^ 2 / 4 := by
      intro μ hμ heq
      apply hcard (conj μ) (by rwa [Complex.norm_conj])
      have := congrArg conj heq
      simp only [Complex.conj_conj, map_sub, map_div₀, map_pow, map_ofNat] at this
      exact this
    have hb1 : ¬ ‖conj c + 1‖ < 1 / 4 := by
      have : conj c + 1 = conj (c + 1) := by simp
      rw [this, Complex.norm_conj]; exact hb
    obtain ⟨c', hc', m, z, hat⟩ := P (conj c) hc1 him1 (norm_le_two hc1) hcard1 hb1 ε hε
    refine ⟨conj c', ⟨m, conj z, ?_⟩, ?_⟩
    · have := attr_conj hat
      simpa using this
    · rw [dist_eq_norm, ← Complex.norm_conj]
      simpa [map_sub, norm_sub_rev] using hc'
