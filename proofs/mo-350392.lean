import OMAStatements.S_mo_350392
open OMA.S_mo_350392

lemma spectral_summable_basis {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (b : HilbertBasis ℕ 𝕜 E) (c : ℕ → 𝕜) :
    Summable (fun n => c n • b n) ↔ Summable (fun n => ‖c n‖ ^ 2) := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h
    have hc (i : ℕ) : inner 𝕜 (b i) v = c i := by
      have hh := (innerSL 𝕜 (b i)).hasSum hv
      have hh' : HasSum (fun n : ℕ => if n = i then c i else 0) (c i) :=
        hasSum_ite_eq i (c i)
      change HasSum (fun n => inner 𝕜 (b i) (c n • b n)) (inner 𝕜 (b i) v) at hh
      apply HasSum.unique _ hh'
      convert hh using 1
      ext n
      simp only [inner_smul_right]
      by_cases hn : n = i
      · subst n
        simp [b.orthonormal.norm_eq_one i]
      · simp [hn, b.orthonormal.inner_eq_zero (Ne.symm hn)]
    have hm : Summable (fun n => ‖b.repr v n‖ ^ (2 : ENNReal).toReal) := by
      first
      | exact lp.summable_norm_rpow (b.repr v)
      | exact lp.summable_norm_rpow (by norm_num) (b.repr v)
      | exact lp.summable_norm_rpow (b.repr v) (by norm_num)
      | exact (b.repr v).property.summable (by norm_num)
      | exact?
    simpa [HilbertBasis.repr_apply_apply, hc, Real.rpow_two] using hm
  · intro h
    have hm : Memℓp c 2 := by
      apply memℓp_gen
      simpa [Real.rpow_two] using h
    let x : lp (fun _ : ℕ => 𝕜) 2 := ⟨c, hm⟩
    refine ⟨b.repr.symm x, ?_⟩
    simpa [x] using b.hasSum_repr (b.repr.symm x)

theorem OMA.solution : type_of% @OMA.S_mo_350392.main := by
  intro 𝕜 E _ _ _ b eig heig α hα hα' u
  let c : ℕ → 𝕜 := fun n => ((eig n ^ α : ℝ) : 𝕜) * inner 𝕜 (b n) u
  have hc : (fun n => ‖c n‖ ^ 2) =
      fun n => eig n ^ (2 * α) * ‖inner 𝕜 (b n) u‖ ^ 2 := by
    funext n
    have hp : 0 ≤ eig n ^ α := Real.rpow_nonneg (heig n) _
    have hh : eig n ^ (2 * α) = (eig n ^ α) ^ (2 : ℕ) := by
      rw [mul_comm, Real.rpow_mul (heig n), Real.rpow_two]
    simp [c, norm_mul, abs_of_nonneg hp, mul_pow, hh]
  have h₁ : Summable (fun n : ℕ => ((eig n ^ α : ℝ) : 𝕜) •
        (inner 𝕜 (b n) u • b n)) ↔
      Summable (fun n : ℕ => eig n ^ (2 * α) * ‖inner 𝕜 (b n) u‖ ^ 2) := by
    rw [← hc]
    simpa [c, mul_smul] using spectral_summable_basis b c
  refine ⟨h₁, fun hd => h₁.trans ?_⟩
  have hf (n : ℕ) : eig n ^ (2 * α) =
      Real.pi ^ (4 * α) * (n + 1 : ℝ) ^ (4 * α) := by
    rw [hd n, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    rw [show (2 : ℝ) * (2 * α) = 4 * α by ring, Real.mul_rpow Real.pi_pos.le (by positivity)]
  simp_rw [hf, mul_assoc]
  exact summable_mul_left_iff (ne_of_gt (Real.rpow_pos_of_pos Real.pi_pos _))
