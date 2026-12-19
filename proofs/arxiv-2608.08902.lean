import OMAStatements.S_arxiv_2608_08902

open OMA.S_arxiv_2608_08902 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_08902.main := by
  intro N _ ω c s hω
  have hφ : (N.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))).ne'
  have hinv : ∀ (χ : DirichletCharacter ℂ N) (a : ZMod N), IsUnit a → χ⁻¹ a = χ a⁻¹ := by
    intro χ a ha
    rw [MulChar.inv_apply_eq_inv']
    have : χ a * χ a⁻¹ = 1 := by rw [← map_mul, ZMod.mul_inv_of_unit a ha, map_one]
    exact inv_eq_of_mul_eq_one_right this
  have hdecomp : ∀ b, ω b =
      (N.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ N, coefficient ω χ * χ b := by
    intro b
    have hs : ∑ χ : DirichletCharacter ℂ N, coefficient ω χ * χ b = N.totient * ω b := by
      simp only [coefficient, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hrow : ∀ a, ∑ χ : DirichletCharacter ℂ N, ω a * χ⁻¹ a * χ b =
          if a = b then (N.totient : ℂ) * ω b else 0 := by
        intro a
        by_cases ha : IsUnit a
        · simp_rw [mul_assoc, ← Finset.mul_sum]
          rw [Finset.sum_congr rfl (fun χ _ => by rw [hinv χ a ha]),
            DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha b]
          by_cases hab : a = b
          · subst hab; simp [mul_comm]
          · simp [hab]
        · by_cases hab : a = b
          · subst hab; simp [hω _ ha]
          · simp [hω a ha, hab]
      rw [Finset.sum_congr rfl (fun a _ => hrow a)]
      simp
    rw [hs, ← mul_assoc, inv_mul_cancel₀ hφ, one_mul]
  have hterm : ∀ m, term c s ω m = (N.totient : ℂ)⁻¹ *
      ∑ χ : DirichletCharacter ℂ N, coefficient ω χ * term c s χ m := by
    intro m
    simp only [term]
    conv_lhs => rw [Finset.sum_congr rfl (fun d _ => by rw [hdecomp (d : ZMod N)])]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun χ _ => Finset.sum_congr rfl (fun d _ => by ring))
  refine ⟨fun hsum => ?_, fun χ h => ?_⟩
  · have hfun : term c s ω = fun m => (N.totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ N, coefficient ω χ * term c s χ m := funext hterm
    rw [hfun]
    refine ⟨(summable_sum (fun χ _ => (hsum χ).mul_left _)).mul_left _, ?_⟩
    rw [tsum_mul_left, Summable.tsum_finsetSum (fun χ _ => (hsum χ).mul_left _)]
    congr 1
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    rw [tsum_mul_left]
  · unfold coefficient
    have key : ∀ a, ω (-a) * χ⁻¹ (-a) = -(ω a * χ⁻¹ a) := by
      intro a
      rcases h with ⟨hωe, hχo⟩ | ⟨hωo, hχe⟩
      · rw [hωe a, MulChar.inv_apply_eq_inv', MulChar.inv_apply_eq_inv', hχo.eval_neg, inv_neg,
          mul_neg]
      · rw [hωo a, MulChar.inv_apply_eq_inv', MulChar.inv_apply_eq_inv', hχe.eval_neg, neg_mul]
    have hS := Equiv.sum_comp (Equiv.neg (ZMod N)) (fun a => ω a * χ⁻¹ a)
    simp only [Equiv.neg_apply, key, Finset.sum_neg_distrib] at hS
    have h2 : (2 : ℂ) * ∑ a : ZMod N, ω a * χ⁻¹ a = 0 := by linear_combination -hS
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
