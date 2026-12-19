import OMAStatements.S_mo_201269
import Mathlib
-- Credit: @pankajarm

namespace OMA.X212W1PV

open OMA.S_mo_201269 ComplexConjugate

theorem prim : IsPrimitiveRoot omega3 3 := by
  have := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  unfold omega3
  simpa using this

noncomputable def psi (a : ZMod 3) : ℂ := omega3 ^ a.val

theorem pow_mod3 (m : ℕ) : omega3 ^ (m % 3) = omega3 ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m 3, pow_add, pow_mul, prim.pow_eq_one, one_pow, one_mul]

theorem psi_add (a b : ZMod 3) : psi (a + b) = psi a * psi b := by
  unfold psi
  rw [ZMod.val_add, pow_mod3, pow_add]

theorem psi_zero : psi 0 = 1 := by simp [psi]

theorem psi_ne (a : ZMod 3) : psi a ≠ 0 := by
  unfold psi; exact pow_ne_zero _ (prim.ne_zero (by norm_num))

theorem psi_conj (a : ZMod 3) : conj (psi a) = psi (-a) := by
  have hn : ‖psi a‖ = 1 := by
    unfold psi; rw [norm_pow, prim.norm'_eq_one (by norm_num), one_pow]
  rw [← Complex.inv_eq_conj hn]
  have : psi (-a) * psi a = 1 := by rw [← psi_add, neg_add_cancel, psi_zero]
  exact (eq_inv_of_mul_eq_one_left this).symm

theorem psi_sum (d : ZMod 3) : ∑ g : ZMod 3, psi (g * d) = if d = 0 then 3 else 0 := by
  have hs : (1 : ℂ) + omega3 + omega3 ^ 2 = 0 := by
    have := prim.geom_sum_eq_zero (by norm_num)
    simpa [Finset.sum_range_succ, add_assoc] using this
  have sum3 : ∀ f : ZMod 3 → ℂ, ∑ g, f g = f 0 + f 1 + f 2 := fun f => Fin.sum_univ_three f
  have v0 : psi 0 = 1 := psi_zero
  have v1 : psi 1 = omega3 := by simp [psi, ZMod.val_one]
  have v2 : psi 2 = omega3 ^ 2 := by unfold psi; rfl
  have hd : d = 0 ∨ d = 1 ∨ d = 2 := by revert d; decide
  rw [sum3]
  rcases hd with rfl | rfl | rfl
  · simp [v0]; norm_num
  · simp only [mul_one, v0, v1, v2, if_neg (show (1 : ZMod 3) ≠ 0 by decide)]
    linear_combination hs
  · have : (2 : ZMod 3) * 2 = 1 := by decide
    simp only [zero_mul, one_mul, this, v0, v1, v2, if_neg (show (2 : ZMod 3) ≠ 0 by decide)]
    linear_combination hs

theorem char_mul {n : ℕ} (γ x y : Fin n → ZMod 3) :
    charF3 γ x * conj (charF3 γ y) = ∏ i, psi (γ i * (x i - y i)) := by
  have hc : ∀ z : Fin n → ZMod 3, charF3 γ z = ∏ i, psi (γ i * z i) := fun _ => rfl
  rw [hc, hc, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [psi_conj, ← psi_add, mul_sub, sub_eq_add_neg]

theorem char_orth {n : ℕ} (x y : Fin n → ZMod 3) :
    ∑ γ : Fin n → ZMod 3, charF3 γ x * conj (charF3 γ y) = if x = y then (3 : ℂ) ^ n else 0 := by
  simp_rw [char_mul]
  rw [← Fintype.prod_sum (fun i g => psi (g * (x i - y i)))]
  simp_rw [psi_sum, sub_eq_zero]
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem parseval_c {n : ℕ} (A : Finset (Fin n → ZMod 3)) :
    ∑ γ : Fin n → ZMod 3, fHat A γ * conj (fHat A γ) = ((A.card : ℝ) / (3 ^ n : ℝ) : ℝ) := by
  unfold fHat
  have h3 : ((3 ^ n : ℝ) : ℂ) ≠ 0 := by norm_num
  simp_rw [map_mul, map_inv₀, Complex.conj_ofReal, map_sum]
  have : ∀ γ : Fin n → ZMod 3,
      ((3 ^ n : ℝ) : ℂ)⁻¹ * (∑ x ∈ A, charF3 γ x) *
        (((3 ^ n : ℝ) : ℂ)⁻¹ * ∑ y ∈ A, conj (charF3 γ y)) =
      ((3 ^ n : ℝ) : ℂ)⁻¹ ^ 2 * ∑ x ∈ A, ∑ y ∈ A, charF3 γ x * conj (charF3 γ y) := by
    intro γ; rw [← Finset.sum_mul_sum]; ring
  simp_rw [this]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ)]
  simp_rw [char_orth]
  simp only [Finset.sum_ite_eq]
  rw [Finset.sum_ite_of_true (fun _ h => h), Finset.sum_const, nsmul_eq_mul]
  push_cast
  field_simp

theorem final {n : ℕ} (A : Finset (Fin n → ZMod 3)) (c : ℝ) (hA : 0 < A.card) (hc : 0 < c) :
    (∑ γ : Fin n → ZMod 3, ‖fHat A γ‖ ^ 2 = (A.card : ℝ) / (3 ^ n : ℝ)) ∧
      (((Finset.univ.filter (fun γ : Fin n → ZMod 3 =>
        c * ((A.card : ℝ) / (3 ^ n : ℝ)) ^ 2 ≤ ‖fHat A γ‖)).card : ℝ) ≤
        (c ^ 2 * ((A.card : ℝ) / (3 ^ n : ℝ)) ^ 3)⁻¹) := by
  have hP : ∑ γ : Fin n → ZMod 3, ‖fHat A γ‖ ^ 2 = (A.card : ℝ) / (3 ^ n : ℝ) := by
    have h := parseval_c A
    simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
    exact_mod_cast h
  refine ⟨hP, ?_⟩
  set α : ℝ := (A.card : ℝ) / (3 ^ n : ℝ) with hα
  have hα0 : 0 < α := by rw [hα]; positivity
  set Δ := Finset.univ.filter (fun γ : Fin n → ZMod 3 => c * α ^ 2 ≤ ‖fHat A γ‖)
  have h1 : (Δ.card : ℝ) * (c * α ^ 2) ^ 2 ≤ α := by
    calc (Δ.card : ℝ) * (c * α ^ 2) ^ 2 = ∑ γ ∈ Δ, (c * α ^ 2) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ γ ∈ Δ, ‖fHat A γ‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro γ hγ
          have := (Finset.mem_filter.mp hγ).2
          exact pow_le_pow_left₀ (by positivity) this 2
      _ ≤ ∑ γ : Fin n → ZMod 3, ‖fHat A γ‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
      _ = α := hP
  have e : (c ^ 2 * α ^ 3)⁻¹ = α / (c * α ^ 2) ^ 2 := by field_simp
  rw [e, le_div_iff₀ (by positivity)]
  exact h1

end OMA.X212W1PV

theorem OMA.solution : type_of% @OMA.S_mo_201269.main := by
  intro n A c hA hc
  exact OMA.X212W1PV.final A c hA hc
