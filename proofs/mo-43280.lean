import OMAStatements.S_mo_43280
import Mathlib

namespace OMA.MO43280

open OMA.S_mo_43280

open OMA.S_mo_43280

theorem main' : 
    (∀ {R S M : Type*} [Ring R] [Ring S] [AddCommGroup M] [Module S M]
        (ρ : R →+* S) {ι : Type*} [DecidableEq ι] (s : Finset ι) (e : ι → R),
        (∀ i ∈ s, e i * e i = e i) →
        (∀ i ∈ s, ∀ j ∈ s, i ≠ j → e i * e j = 0) →
        ∑ i ∈ s, e i = 1 →
        (∀ i ∈ s, ρ (e i) * ρ (e i) = ρ (e i)) ∧
        (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ρ (e i) * ρ (e j) = 0) ∧
        (∑ i ∈ s, ρ (e i) = 1) ∧
        (∀ m : M, ∑ i ∈ s, ρ (e i) • m = m)) ∧
    (∀ (H : ℕ → Type*) [∀ k, AddCommGroup (H k)]
        (β : ∀ i, H i → H (i + 1))
        (B : (∀ k, H k) → (∀ k, H k))
        (_hB : ∀ (x : ∀ k, H k) (i : ℕ), B x (i + 1) = β i (x i))
        (P : ℕ → (∀ k, H k) → (∀ k, H k))
        (_hP_same : ∀ (i : ℕ) (x : ∀ k, H k), P i x i = x i)
        (_hP_diff : ∀ (i k : ℕ) (x : ∀ k, H k), k ≠ i → P i x k = 0)
        (_hcomm : ∀ (i : ℕ) (x : ∀ k, H k), B (P i x) = P i (B x)),
        ∀ (i : ℕ) (v : H i), β i v = 0) ∧
    (∀ {R : Type*} [Ring R] (deg₁ : R →+ ℤ),
        (∀ r : R, ∃ k : ℤ, deg₁ r = 2 * k) →
        (¬ ∃ e₀ : R, deg₁ e₀ = 1) ∧
        (∀ (x : R), deg₁ x = 2 → (1 / 2 : ℚ) * (deg₁ x : ℚ) = 1)) ∧
    ((∀ (a b : ℤ) (p : Polynomial ℤ),
        p.eval a = 1 → p.eval b = 0 → (a - b) ∣ 1) ∧
      (¬ ∃ p : Polynomial ℤ, p.eval 2 = 1 ∧ p.eval 4 = 0) ∧
      (∃ e₀ e₁ e₂ : Polynomial ℚ,
        e₀ + e₁ + e₂ = 1 ∧
        e₀.eval 1 = 1 ∧ e₀.eval 2 = 0 ∧ e₀.eval 4 = 0 ∧
        e₁.eval 1 = 0 ∧ e₁.eval 2 = 1 ∧ e₁.eval 4 = 0 ∧
        e₂.eval 1 = 0 ∧ e₂.eval 2 = 0 ∧ e₂.eval 4 = 1))
    := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R S M _ _ _ _ ρ ι _ s e h1 h2 h3
    have hs : ∑ i ∈ s, ρ (e i) = 1 := by rw [← map_sum ρ e s, h3, map_one]
    refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_, hs, fun m => ?_⟩
    · rw [← map_mul, h1 i hi]
    · rw [← map_mul, h2 i hi j hj hij, map_zero]
    · rw [← Finset.sum_smul, hs, one_smul]
  · intro H _ β B hB P hP_same hP_diff hcomm i v
    have h := congrFun (hcomm i (Function.update (0 : ∀ k, H k) i v)) (i + 1)
    rw [hB, hP_same, Function.update_self, hP_diff i (i + 1) _ (by omega)] at h
    exact h
  · intro R _ deg₁ h
    refine ⟨fun ⟨e₀, he⟩ => ?_, fun x hx => ?_⟩
    · obtain ⟨k, hk⟩ := h e₀
      omega
    · rw [hx]
      norm_num
  · intro a b p ha hb
    have h := Polynomial.sub_dvd_eval_sub a b p
    rwa [ha, hb, sub_zero] at h
  · rintro ⟨p, h2, h4⟩
    have h := Polynomial.sub_dvd_eval_sub (2 : ℤ) 4 p
    rw [h2, h4, sub_zero] at h
    obtain ⟨c, hc⟩ := h
    omega
  · refine ⟨Polynomial.C (1 / 3) * (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 4),
      Polynomial.C (-1 / 2) * (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 4),
      Polynomial.C (1 / 6) * (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 2),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine Polynomial.funext fun r => ?_
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_one]
      ring
    all_goals
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
      norm_num

end OMA.MO43280

theorem OMA.solution : type_of% @OMA.S_mo_43280.main := by
  exact OMA.MO43280.main'
