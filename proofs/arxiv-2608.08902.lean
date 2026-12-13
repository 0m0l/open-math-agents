import OMAStatements.S_arxiv_2608_08902
import Mathlib

namespace OMA.P_arxiv_2608_08902

open OMA.S_arxiv_2608_08902

lemma inv_apply_unit {N : ℕ} (χ : DirichletCharacter ℂ N) {b : ZMod N} (hb : IsUnit b) :
    χ⁻¹ b = χ b⁻¹ := by
  rw [MulChar.inv_apply_eq_inv']
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul, ZMod.inv_mul_of_unit b hb, map_one]

lemma inversion {N : ℕ} [NeZero N] (ω : ZMod N → ℂ) (hω : ∀ a, ¬ IsUnit a → ω a = 0)
    (a : ZMod N) :
    ω a = (N.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ N, coefficient ω χ * χ a := by
  have hφ : (N.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))).ne'
  by_cases ha : IsUnit a
  · have key : ∀ b : ZMod N, ω b * ∑ χ : DirichletCharacter ℂ N, χ⁻¹ b * χ a =
        if b = a then ω a * (N.totient : ℂ) else 0 := by
      intro b
      by_cases hb : IsUnit b
      · simp_rw [inv_apply_unit _ hb]
        rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb a]
        by_cases hba : b = a
        · subst hba; simp
        · simp [hba]
      · have hba : b ≠ a := fun h => hb (h ▸ ha)
        simp [hω b hb, hba]
    have hsum : ∑ χ : DirichletCharacter ℂ N, coefficient ω χ * χ a =
        ω a * (N.totient : ℂ) := by
      simp only [coefficient, Finset.sum_mul]
      rw [Finset.sum_comm]
      have : ∀ b : ZMod N, ∑ χ : DirichletCharacter ℂ N, ω b * χ⁻¹ b * χ a =
          ω b * ∑ χ : DirichletCharacter ℂ N, χ⁻¹ b * χ a := by
        intro b
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [this, key]
      simp
    rw [hsum]
    field_simp
  · rw [hω a ha]
    simp [MulChar.map_nonunit _ ha]

lemma term_lin {N : ℕ} [NeZero N] (c : ℕ → ℕ → ℂ) (s : ℂ) (f : ZMod N → ℂ) (K : ℂ)
    (k : DirichletCharacter ℂ N → ℂ)
    (h : ∀ a, f a = K * ∑ χ : DirichletCharacter ℂ N, k χ * χ a) (m : ℕ) :
    term c s f m = K * ∑ χ : DirichletCharacter ℂ N, k χ * term c s χ m := by
  simp only [term, h, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma coeff_zero_aux {N : ℕ} [NeZero N] (ω : ZMod N → ℂ) (ψ : ZMod N → ℂ)
    (h : ∀ a, ω (-a) * ψ (-a) = -(ω a * ψ a)) :
    ∑ a : ZMod N, ω a * ψ a = 0 := by
  have h1 : ∑ a : ZMod N, ω a * ψ a = ∑ a : ZMod N, ω (-a) * ψ (-a) :=
    (Equiv.sum_comp (Equiv.neg (ZMod N)) (fun a => ω a * ψ a)).symm
  simp only [h, Finset.sum_neg_distrib] at h1
  linear_combination h1 / 2

theorem solution_main : type_of% @OMA.S_arxiv_2608_08902.main := by
  intro N _ ω c s hω
  refine ⟨fun hs => ?_, fun χ hpar => ?_⟩
  · have hT : term c s ω = fun m => (N.totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ N, coefficient ω χ * term c s χ m :=
      funext (term_lin c s ω _ _ (inversion ω hω))
    have hS : Summable (fun m => ∑ χ : DirichletCharacter ℂ N,
        coefficient ω χ * term c s χ m) :=
      summable_sum fun χ _ => (hs χ).mul_left _
    refine ⟨?_, ?_⟩
    · rw [hT]; exact hS.mul_left _
    · rw [hT, tsum_mul_left, Summable.tsum_finsetSum fun χ _ => (hs χ).mul_left _]
      congr 1
      exact Finset.sum_congr rfl fun χ _ => tsum_mul_left
  · unfold coefficient
    apply coeff_zero_aux
    intro a
    rcases hpar with ⟨hω', hχ⟩ | ⟨hω', hχ⟩
    · have hψ : (χ⁻¹).Odd := by
        show χ⁻¹ (-1) = -1
        rw [MulChar.inv_apply_eq_inv', hχ]; norm_num
      rw [hω' a, hψ.eval_neg]; ring
    · have hψ : (χ⁻¹).Even := by
        show χ⁻¹ (-1) = 1
        rw [MulChar.inv_apply_eq_inv', hχ]; norm_num
      rw [hω' a, hψ.eval_neg]; ring

end OMA.P_arxiv_2608_08902

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_08902.main :=
  OMA.P_arxiv_2608_08902.solution_main
