import OMAStatements.S_mo_129288
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_129288.main := by
  intro Γ _ ⟨v, hv⟩
  have osc : ∀ (a : ℕ → ℝ) (α β : ℝ), α ≠ β → (∀ k, a (2 * k) = α) → (∀ k, a (2 * k + 1) = β) →
      ∀ L, ¬ Tendsto a atTop (𝓝 L) := by
    intro a α β hab he ho L h
    have t1 : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
      tendsto_atTop_mono (fun k => by simp only [id]; omega) tendsto_id
    have t2 : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
      tendsto_atTop_mono (fun k => by simp only [id]; omega) tendsto_id
    have h1 := h.comp t1
    have h2 := h.comp t2
    have e1 : a ∘ (fun k : ℕ => 2 * k) = fun _ => α := funext he
    have e2 : a ∘ (fun k : ℕ => 2 * k + 1) = fun _ => β := funext ho
    rw [e1] at h1
    rw [e2] at h2
    exact hab ((tendsto_nhds_unique tendsto_const_nhds h1).trans (tendsto_nhds_unique tendsto_const_nhds h2).symm)
  let f : ℕ → ℝ := fun _ => 1
  let g : ℕ → ℝ := fun n => 2 + (-1) ^ n
  have hf : ∀ n, 0 < f n := fun n => one_pos
  have hg : ∀ n, 0 < g n := fun n => by
    rcases neg_one_pow_eq_or ℝ n with h | h <;> simp [g, h] <;> norm_num
  have A := osc (fun n => f n / g n) (1/3) 1 (by norm_num) (fun k => by simp [f, g, pow_mul]; norm_num)
    (fun k => by simp [f, g, pow_succ, pow_mul]; norm_num)
  have B := osc (fun n => g n / f n) 3 1 (by norm_num) (fun k => by simp [f, g, pow_mul]; norm_num)
    (fun k => by simp [f, g, pow_succ, pow_mul]; norm_num)
  obtain ⟨h1, h2⟩ := hv f g hf hg
  obtain ⟨-, h3⟩ := hv g f hg hf
  rcases lt_trichotomy (v f) (v g) with h | h | h
  · exact A 0 (h2.1 h)
  · obtain ⟨c, -, hc⟩ := h1.1 h
    exact A c hc
  · exact B 0 (h3.1 h)
