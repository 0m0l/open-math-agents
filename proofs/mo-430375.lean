import OMAStatements.S_mo_430375
import Mathlib

open OMA.S_mo_430375 in
theorem OMA.solution : type_of% @OMA.S_mo_430375.main := by
  let g1 : A → ℕ := fun a => if a = some true then 1 else 0
  let g2 : A → ℕ := fun a => if a = some false then 1 else 0
  have hf : ∀ a, f a = (g1 a : ℝ) - Real.sqrt 2 * g2 a := by
    intro a; rcases a with _ | _ | _ <;> simp [f, g1, g2]
  have hsh : ∀ n δ, 0 < δ → shell n δ = {fun _ => none} := by
    intro n δ hδ
    ext x
    simp only [shell, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, mean, Set.mem_Icc]
    constructor
    · rintro ⟨⟨h1, -⟩, ⟨h2, -⟩⟩
      have hn : (0 : ℝ) < n + 1 := by positivity
      have e1 : 0 ≤ ∑ i, f (x i) := by
        have := mul_nonneg h1 hn.le; rwa [div_mul_cancel₀ _ hn.ne'] at this
      have e2 : 0 ≤ ∑ i, -f (x i) := by
        have := mul_nonneg h2 hn.le; rwa [div_mul_cancel₀ _ hn.ne'] at this
      rw [Finset.sum_neg_distrib] at e2
      have e : ∑ i, f (x i) = 0 := by linarith
      simp only [hf, Finset.sum_sub_distrib, ← Finset.mul_sum] at e
      set a := ∑ i, (g1 (x i) : ℝ)
      set b := ∑ i, (g2 (x i) : ℝ)
      have ha : a = ((∑ i, g1 (x i) : ℕ) : ℝ) := by simp [a]
      have hb : b = ((∑ i, g2 (x i) : ℕ) : ℝ) := by simp [b]
      have hb0 : (∑ i, g2 (x i)) = 0 := by
        by_contra hne
        have hirr := Irrational.ne_nat (irrational_sqrt_two.mul_natCast hne) (∑ i, g1 (x i))
        apply hirr
        rw [← hb, ← ha]; linarith
      have ha0 : (∑ i, g1 (x i)) = 0 := by
        rw [hb0] at hb
        have : a = 0 := by rw [hb] at e; simpa using e
        rw [ha] at this; exact_mod_cast this
      rw [Finset.sum_eq_zero_iff] at ha0 hb0
      funext i
      have u := ha0 i (Finset.mem_univ _)
      have v := hb0 i (Finset.mem_univ _)
      rcases hxi : x i with _ | _ | _ <;> simp_all [g1, g2]
    · rintro rfl
      simp [f, hδ.le]
  have hs : ∀ t : ℝ, 0 < ∑ b : A, Real.exp (t * f b) := fun t =>
    Finset.sum_pos (fun b _ => Real.exp_pos _) Finset.univ_nonempty
  have hm : ∀ n δ, 0 < δ → mass n δ = 0 := by
    intro n δ hδ
    simp only [mass, hsh n δ hδ]
    simp
  refine ⟨hsh, ?_, hm, ⟨fun _ => 0, fun δ hδ => ?_, tendsto_const_nhds⟩, ?_⟩
  · set t := Real.log (Real.sqrt 2) / (1 + Real.sqrt 2)
    have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
    have key : Real.exp t = Real.sqrt 2 * Real.exp (-(Real.sqrt 2) * t) := by
      have : t = Real.log (Real.sqrt 2) + (-(Real.sqrt 2) * t) := by
        simp only [t]; field_simp; ring
      conv_lhs => rw [this]
      rw [Real.exp_add, Real.exp_log h2]
    have hz : ∑ a : A, p t a * f a = 0 := by
      simp only [p, div_mul_eq_mul_div, ← Finset.sum_div]
      rw [div_eq_zero_iff]; left
      simp [Fintype.sum_option, f]
      rw [key]; ring
    refine ⟨t, hz, ?_⟩
    simp only [mul_neg, Finset.sum_neg_distrib, hz, neg_zero]
  · have : (fun n => mass n δ) = fun _ => 0 := funext fun n => hm n δ hδ
    rw [this]; exact tendsto_const_nhds
  · intro t
    exact div_pos (Real.exp_pos _) (hs t)
