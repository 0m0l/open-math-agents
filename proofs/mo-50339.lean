import OMAStatements.S_mo_50339
import Mathlib

open Polynomial Real

namespace MO50339

noncomputable def ab : ℕ → ℝ[X] × ℝ[X]
  | 0 => (1, 0)
  | n+1 => ((ab n).1 - X * (ab n).2, (ab n).2 + (ab n).1)

lemma trig (θ : ℝ) (hc : cos θ ≠ 0) (n : ℕ) :
    cos (n*θ) = cos θ ^ n * (ab n).1.eval (tan θ ^ 2) ∧
    sin (n*θ) = cos θ ^ n * tan θ * (ab n).2.eval (tan θ ^ 2) := by
  induction n with
  | zero => simp [ab]
  | succ n ih =>
    have ht : sin θ = tan θ * cos θ := by rw [tan_eq_sin_div_cos]; field_simp
    simp only [ab, eval_sub, eval_add, eval_mul, eval_X]
    push_cast
    rw [add_mul, one_mul, cos_add, sin_add, ih.1, ih.2, ht]
    constructor <;> ring

lemma coeffs (n j : ℕ) :
    (ab n).1.coeff j = (-1)^j * (n.choose (2*j) : ℝ) ∧
    (ab n).2.coeff j = (-1)^j * (n.choose (2*j+1) : ℝ) := by
  induction n generalizing j with
  | zero => rcases j with _ | j <;> simp [ab, coeff_one, Nat.choose_eq_zero_of_lt]
  | succ n ih =>
    simp only [ab, coeff_sub, coeff_add]
    constructor
    · rcases j with _ | j
      · simp [(ih 0).1]
      · rw [coeff_X_mul, (ih (j+1)).1, (ih j).2,
          show 2*(j+1) = (2*j+1)+1 by ring, Nat.choose_succ_succ' n (2*j+1)]
        push_cast; ring
    · rw [(ih j).1, (ih j).2, Nat.choose_succ_succ' n (2*j)]
      push_cast; ring

lemma esymm_one' (M : Multiset ℝ) : M.esymm 1 = M.sum := by
  simp [Multiset.esymm, Multiset.powersetCard_one]

lemma esymm_two' (M : Multiset ℝ) : (M.map (· ^ 2)).sum = M.sum ^ 2 - 2 * M.esymm 2 := by
  induction M using Multiset.induction_on with
  | empty => rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (by simp)]; simp
  | cons a M ih =>
    have : (a ::ₘ M).esymm 2 = M.esymm 2 + a * M.esymm 1 := by
      simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.sum_map_mul_left]
    rw [this, esymm_one', Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, ih]; ring

lemma vieta (p : ℝ[X]) (m : ℕ) (f : ℕ → ℝ) (hinj : Set.InjOn f (Finset.Icc 1 m))
    (hroot : ∀ k ∈ Finset.Icc 1 m, p.eval (f k) = 0)
    (hhigh : ∀ j, m < j → p.coeff j = 0) (hlead : p.coeff m ≠ 0) :
    ∀ j ≤ m, p.coeff j = p.coeff m * (-1) ^ (m - j) *
      ((Finset.Icc 1 m).val.map f).esymm (m - j) := by
  have hnd : p.natDegree = m := by
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]; exact hhigh
    · exact le_natDegree_of_ne_zero hlead
  have hp0 : p ≠ 0 := by rintro rfl; simp at hlead
  have hcard : ((Finset.Icc 1 m).image f).card = m := by
    rw [Finset.card_image_of_injOn hinj]; simp
  have hroots : p.roots = ((Finset.Icc 1 m).image f).val := by
    apply roots_eq_of_degree_eq_card
    · intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      exact hroot k hk
    · rw [hcard, degree_eq_natDegree hp0, hnd]
  have hval : ((Finset.Icc 1 m).image f).val = (Finset.Icc 1 m).val.map f :=
    Finset.image_val_of_injOn hinj
  intro j hj
  have hc : Multiset.card p.roots = p.natDegree := by
    rw [hroots, hnd, Finset.card_val, hcard]
  rw [coeff_eq_esymm_roots_of_card hc (by omega)]
  simp only [leadingCoeff, hnd, hroots, hval]


lemma tan_sq_injOn (θ : ℕ → ℝ) (S : Finset ℕ) (hθ : ∀ k ∈ S, 0 < θ k ∧ θ k < π / 2)
    (hinj : Set.InjOn θ S) : Set.InjOn (fun k => tan (θ k) ^ 2) S := by
  intro i hi j hj h
  have hi' := hθ i hi
  have hj' := hθ j hj
  have ti := tan_pos_of_pos_of_lt_pi_div_two hi'.1 hi'.2
  have tj := tan_pos_of_pos_of_lt_pi_div_two hj'.1 hj'.2
  have h2 : tan (θ i) = tan (θ j) := (pow_left_inj₀ ti.le tj.le (by norm_num)).mp h
  apply hinj hi hj
  exact injOn_tan ⟨by linarith, hi'.2⟩ ⟨by linarith, hj'.2⟩ h2

lemma V1 (m : ℕ) (hm : 1 ≤ m) : ∀ j ≤ m, (ab (2*m)).1.coeff j = (ab (2*m)).1.coeff m * (-1) ^ (m - j) *
      ((Finset.Icc 1 m).val.map
        (fun k : ℕ => tan (π * (2 * (k : ℝ) - 1) / (4 * (m : ℝ))) ^ 2)).esymm (m - j) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hθ : ∀ k ∈ Finset.Icc 1 m, 0 < π * (2 * (k : ℝ) - 1) / (4 * (m : ℝ)) ∧
      π * (2 * (k : ℝ) - 1) / (4 * (m : ℝ)) < π / 2 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
    have h2 : (k : ℝ) ≤ m := by exact_mod_cast hk.2
    constructor
    · apply div_pos (mul_pos pi_pos (by linarith)) (by linarith)
    · rw [div_lt_iff₀ (by linarith)]; nlinarith [pi_pos]
  apply vieta
  · apply tan_sq_injOn _ _ hθ
    intro i hi j hj h
    simp only at h
    have : (i : ℝ) = j := by
      field_simp at h
      have := pi_pos
      nlinarith [mul_comm π (i:ℝ), h]
    exact_mod_cast this
  · intro k hk
    have hc : cos (π * (2 * (k : ℝ) - 1) / (4 * (m : ℝ))) ≠ 0 :=
      (cos_pos_of_mem_Ioo ⟨by linarith [(hθ k hk).1, pi_pos], (hθ k hk).2⟩).ne'
    have := (trig _ hc (2*m)).1
    have hz : cos (((2*m : ℕ) : ℝ) * (π * (2 * (k : ℝ) - 1) / (4 * (m : ℝ)))) = 0 := by
      rw [cos_eq_zero_iff]
      refine ⟨(k : ℤ) - 1, ?_⟩
      push_cast
      field_simp
      ring
    rw [hz] at this
    rcases mul_eq_zero.mp this.symm with h | h
    · exact absurd (pow_eq_zero_iff (by omega) |>.mp h) hc
    · exact h
  · intro j hj
    rw [(coeffs _ _).1, Nat.choose_eq_zero_of_lt (by omega)]; simp
  · rw [(coeffs _ _).1, Nat.choose_self]; simp

lemma V2 (m : ℕ) : ∀ j ≤ m, (ab (2*m+1)).2.coeff j = (ab (2*m+1)).2.coeff m * (-1) ^ (m - j) *
      ((Finset.Icc 1 m).val.map
        (fun k : ℕ => tan (π * (k : ℝ) / (2 * (m : ℝ) + 1)) ^ 2)).esymm (m - j) := by
  have hθ : ∀ k ∈ Finset.Icc 1 m, 0 < π * (k : ℝ) / (2 * (m : ℝ) + 1) ∧
      π * (k : ℝ) / (2 * (m : ℝ) + 1) < π / 2 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
    have h2 : (k : ℝ) ≤ m := by exact_mod_cast hk.2
    constructor
    · apply div_pos (mul_pos pi_pos (by linarith)) (by linarith)
    · rw [div_lt_iff₀ (by linarith)]; nlinarith [pi_pos]
  apply vieta
  · apply tan_sq_injOn _ _ hθ
    intro i hi j hj h
    simp only at h
    have : (i : ℝ) = j := by
      field_simp at h
      have := pi_pos
      nlinarith [mul_comm π (i:ℝ), h]
    exact_mod_cast this
  · intro k hk
    have hc : cos (π * (k : ℝ) / (2 * (m : ℝ) + 1)) ≠ 0 :=
      (cos_pos_of_mem_Ioo ⟨by linarith [(hθ k hk).1, pi_pos], (hθ k hk).2⟩).ne'
    have ht : tan (π * (k : ℝ) / (2 * (m : ℝ) + 1)) ≠ 0 :=
      (tan_pos_of_pos_of_lt_pi_div_two (hθ k hk).1 (hθ k hk).2).ne'
    have := (trig _ hc (2*m+1)).2
    have hz : sin (((2*m+1 : ℕ) : ℝ) * (π * (k : ℝ) / (2 * (m : ℝ) + 1))) = 0 := by
      have : ((2*m+1 : ℕ) : ℝ) * (π * (k : ℝ) / (2 * (m : ℝ) + 1)) = (k : ℕ) * π := by
        push_cast
        field_simp
      rw [this, sin_nat_mul_pi]
    rw [hz] at this
    rcases mul_eq_zero.mp this.symm with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd (pow_eq_zero_iff (by omega) |>.mp h) hc
      · exact absurd h ht
    · exact h
  · intro j hj
    rw [(coeffs _ _).2, Nat.choose_eq_zero_of_lt (by omega)]; simp
  · rw [(coeffs _ _).2, Nat.choose_self]; simp

end MO50339

open MO50339 in
theorem OMA.solution : type_of% @OMA.S_mo_50339.main := by
  intro m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have c2 : ∀ a : ℕ, ((a.choose 2 : ℕ) : ℝ) = a * (a - 1) / 2 := fun a => Nat.cast_choose_two ℝ a
  -- part 1 sum
  have S1 : ∑ k ∈ Finset.Icc 1 (n+1), Real.tan (Real.pi * (2 * (k : ℝ) - 1) / (4 * ((n+1 : ℕ) : ℝ))) ^ 2
        = ((n+1 : ℕ) : ℝ) * (2 * ((n+1 : ℕ) : ℝ) - 1) := by
    have h := V1 (n+1) (by omega) n (by omega)
    rw [(coeffs _ _).1, (coeffs _ _).1, Nat.choose_self, show n + 1 - n = 1 by omega, esymm_one',
      ← Finset.sum_eq_multiset_sum] at h
    have hc : (2 * (n+1)).choose (2 * n) = (2*n+2).choose 2 := by
      rw [show 2 * (n+1) = 2*n+2 by ring, ← Nat.choose_symm (show 2 ≤ 2*n+2 by omega)]
      congr 1
    rw [hc, c2] at h
    push_cast at h ⊢
    have hs : ((-1 : ℝ) ^ (n+1)) = - (-1) ^ n := by ring
    rw [hs] at h
    have hne : ((-1 : ℝ) ^ n) ≠ 0 := by simp
    apply mul_left_cancel₀ hne
    linear_combination -h
  have S2 : ∑ k ∈ Finset.Icc 1 (n+1), Real.tan (Real.pi * (k : ℝ) / (2 * ((n+1 : ℕ) : ℝ) + 1)) ^ 2
        = ((n+1 : ℕ) : ℝ) * (2 * ((n+1 : ℕ) : ℝ) + 1) := by
    have h := V2 (n+1) n (by omega)
    rw [(coeffs _ _).2, (coeffs _ _).2, Nat.choose_self, show n + 1 - n = 1 by omega, esymm_one',
      ← Finset.sum_eq_multiset_sum] at h
    have hc : (2 * (n+1) + 1).choose (2 * n + 1) = (2*n+3).choose 2 := by
      rw [show 2 * (n+1) + 1 = 2*n+3 by ring, ← Nat.choose_symm (show 2 ≤ 2*n+3 by omega)]
      congr 1
    rw [hc, c2] at h
    push_cast at h ⊢
    have hs : ((-1 : ℝ) ^ (n+1)) = - (-1) ^ n := by ring
    rw [hs] at h
    have hne : ((-1 : ℝ) ^ n) ≠ 0 := by simp
    apply mul_left_cancel₀ hne
    linear_combination -h
  have S3 : ∑ k ∈ Finset.Icc 1 (n+1), Real.tan (Real.pi * (2 * (k : ℝ) - 1) / (4 * ((n+1 : ℕ) : ℝ))) ^ 4
        = ((n+1 : ℕ) : ℝ) * (2 * ((n+1 : ℕ) : ℝ) - 1) *
          (4 * ((n+1 : ℕ) : ℝ) ^ 2 + 2 * ((n+1 : ℕ) : ℝ) - 3) / 3 := by
    rcases n with _ | n
    · norm_num [tan_pi_div_four]
    · have h := V1 (n+1+1) (by omega) n (by omega)
      rw [(coeffs _ _).1, (coeffs _ _).1, Nat.choose_self, show n + 1 + 1 - n = 2 by omega] at h
      have e := esymm_two' ((Finset.Icc 1 (n+1+1)).val.map
        (fun k : ℕ => tan (π * (2 * (k : ℝ) - 1) / (4 * (((n+1+1 : ℕ) : ℝ)))) ^ 2))
      rw [Multiset.map_map, ← Finset.sum_eq_multiset_sum, ← Finset.sum_eq_multiset_sum] at e
      have hsum : ∑ k ∈ Finset.Icc 1 (n+1+1),
          tan (π * (2 * (k : ℝ) - 1) / (4 * (((n+1+1 : ℕ) : ℝ)))) ^ 4 =
          ∑ k ∈ Finset.Icc 1 (n+1+1),
          ((fun x => x ^ 2) ∘ (fun k : ℕ => tan (π * (2 * (k : ℝ) - 1) / (4 * (((n+1+1 : ℕ) : ℝ)))) ^ 2)) k := by
        apply Finset.sum_congr rfl; intro k _; simp only [Function.comp]; ring
      rw [hsum, e, S1]
      have hc4 : (((2 * (n+1+1)).choose (2 * n) : ℕ) : ℝ) =
          (2*n+4)*(2*n+3)*(2*n+2)*(2*n+1)/24 := by
        have h4 : (2*n+4).choose (2*n) = (2*n+4).choose 4 := by
          rw [← Nat.choose_symm (show 4 ≤ 2*n+4 by omega)]
          congr 1
        rw [show 2 * (n+1+1) = 2*n+4 by ring, h4, Nat.cast_choose ℝ (show 4 ≤ 2*n+4 by omega),
          show 2*n+4-4 = 2*n by omega]
        rw [show 2*n+4 = (2*n)+1+1+1+1 by ring]
        simp only [Nat.factorial_succ]
        push_cast
        field_simp
        ring
      rw [hc4] at h
      have hne : ((-1 : ℝ) ^ n) ≠ 0 := by simp
      have hE : ((Finset.Icc 1 (n+1+1)).val.map
          (fun k : ℕ => tan (π * (2 * (k : ℝ) - 1) / (4 * (((n+1+1 : ℕ) : ℝ)))) ^ 2)).esymm 2
          = (2*n+4)*(2*n+3)*(2*n+2)*(2*n+1)/24 := by
        apply mul_left_cancel₀ hne
        have hs : ((-1 : ℝ) ^ (n+1+1)) = (-1) ^ n := by ring
        rw [hs] at h
        linear_combination -h
      rw [hE]
      push_cast
      ring
  exact ⟨S1, S2, S3⟩
