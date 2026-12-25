import OMAStatements.S_mo_431861
import Mathlib

open OMA.S_mo_431861

namespace OMA_H_S

theorem chi_add {K : Type} [CommRing K] {n : ℕ} (ζ : Fin (n+2) → Kˣ) (g : Fin (n+2) → ℕ) (i : Fin (n+2)) :
    fermatChar ζ (g + Pi.single i 1) = fermatChar ζ g * ζ i := by
  unfold fermatChar
  have : ∀ x, ζ x ^ ((g + Pi.single i 1 : Fin (n+2) → ℕ) x + 1) = ζ x ^ (g x + 1) * (Pi.mulSingle i (ζ i) : Fin (n+2) → Kˣ) x := by
    intro x
    by_cases h : x = i
    · subst h
      simp [pow_succ]
    · simp [h]
  simp only [this, Finset.prod_mul_distrib, Finset.prod_pi_mulSingle', Finset.mem_univ, if_true]

theorem sum_single {m : ℕ} (i : Fin m) (e : ℕ) : ∑ x, (Pi.single i e : Fin m → ℕ) x = e := by
  simp

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_431861.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X _ H _ act h f hf
    exact h _ _ hf
  · intro m u
    refine ⟨⟨fun t => Matrix.diagonal (fun i => Complex.exp (((t:ℝ):ℂ) * Complex.log (u i))), ?_⟩, ?_, ?_, ?_⟩
    · apply Continuous.matrix_diagonal
      fun_prop
    · simp
    · simp [diagGL, Matrix.GeneralLinearGroup.mkOfDetNeZero, Complex.exp_log]
      try rfl
    · intro t
      simp only [ContinuousMap.coe_mk, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => Complex.exp_ne_zero _
  · intro K _ n d hd hK
    have hp : ∀ i : Fin (n+2), MvPolynomial.pderiv i (fermatPoly K n d) = MvPolynomial.C (d:K) * MvPolynomial.X i ^ (d-1) := by
      intro i
      unfold fermatPoly
      rw [map_sum, Finset.sum_eq_single i]
      · rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one, map_natCast]
      · intro j _ hj
        rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne hj, mul_zero]
      · simp
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      dsimp only
      rw [hp]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have h1 : (MvPolynomial.X i : MvPolynomial (Fin (n+2)) K) ^ (d-1) = MvPolynomial.C ((d:K)⁻¹) * MvPolynomial.pderiv i (fermatPoly K n d) := by
        rw [hp, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hK, map_one, one_mul]
      dsimp only
      rw [h1]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · intro K _ n d p c hc a h
    unfold fermatChar
    rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, a.2.2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    rw [Nat.sub_add_cancel h, mul_comm, pow_mul, hc, one_pow]
  · intro K _ n d hn hd ζ σ hζ hf
    classical
    have key : ∀ b : jacBasis n d (d - (n+2)), actBasis ζ σ.symm.symm b = actBasis ζ σ b := fun b => rfl
    have hfix : ∀ b : jacBasis n d (d - (n+2)), actBasis ζ σ b = b := by
      intro b
      by_contra hne
      have h := congrFun (hf (fun x => if x = b then 1 else 0)) b
      have h' : actBasis ζ σ.symm b ≠ b := by
        intro hc
        apply hne
        have h2 := congrArg Subtype.val hc
        apply Subtype.ext
        funext i
        have h3 := congrFun h2 (σ.symm i)
        simp [actBasis] at h3 ⊢
        exact h3.symm
      simp [actLin, h'] at h
    have hmk : ∀ i k : Fin (n+2), ∃ b : jacBasis n d (d - (n+2)), b.1 = Pi.single k (d - (n+2) - 1) + Pi.single i 1 := by
      intro i k
      refine ⟨⟨_, ?_, ?_⟩, rfl⟩
      · intro x
        simp only [Pi.add_apply, Pi.single_apply]
        split <;> split <;> omega
      · simp only [Pi.add_apply, Finset.sum_add_distrib, OMA_H_S.sum_single]
        omega
    have hσ : σ = 1 := by
      ext1 i
      obtain ⟨b, hb⟩ := hmk i i
      have h := congrFun (congrArg Subtype.val (hfix b)) i
      change b.1 (σ.symm i) = b.1 i at h
      rw [hb] at h
      have : σ.symm i = i := by
        by_contra hne
        simp [hne] at h
        try omega
      have := congrArg σ this
      simpa using this.symm
    refine ⟨hσ, ?_⟩
    have hchi : ∀ b : jacBasis n d (d - (n+2)), fermatChar ζ b.1 = 1 := by
      intro b
      have h := congrFun (hf (fun _ => 1)) b
      simp [actLin, hσ] at h
      exact h
    intro i j
    obtain ⟨b, hb⟩ := hmk i i
    obtain ⟨c, hc⟩ := hmk j i
    have h1 := hchi b
    have h2 := hchi c
    rw [hb, OMA_H_S.chi_add] at h1
    rw [hc, OMA_H_S.chi_add] at h2
    exact mul_left_cancel (h1.trans h2.symm)
  · have hp := Complex.isPrimitiveRoot_exp 3 (by norm_num)
    have hu := hp.isUnit_unit (by norm_num)
    refine ⟨_, hu.pow_eq_one, hu.ne_one (by norm_num), ?_⟩
    generalize (hp.isUnit (by norm_num)).unit = ω at hu ⊢
    have h3 := hu.pow_eq_one
    intro ζ
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [ζ, h3, ← pow_mul, pow_mul']
      try (rw [show (6:ℕ) = 3 * 2 from rfl, pow_mul, h3, one_pow])
    · exact (hu.ne_one (by norm_num)).symm
    · intro a
      have h0 : ∀ i, a.1 i = 0 := fun i => by
        have := a.2.2
        exact Finset.sum_eq_zero_iff.1 this i (Finset.mem_univ _)
      unfold fermatChar
      rw [Fin.prod_univ_three]
      simp [h0, ζ]
      rw [← pow_succ']
      exact h3
    · intro a
      have h0 : ∀ i, a.1 i = 1 := fun i => by
        have h := a.2.2
        rw [Fin.sum_univ_three] at h
        have x := a.2.1 0
        have y := a.2.1 1
        have z := a.2.1 2
        fin_cases i <;> simp <;> omega
      unfold fermatChar
      rw [Fin.prod_univ_three]
      simp [h0, ζ, ← pow_mul]
      rw [← pow_add]
      change ω ^ (3 * 2) = 1
      rw [pow_mul, h3, one_pow]
  · refine ⟨![1,-1,1,-1], ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp <;> exact Even.neg_one_pow (by decide)
    · intro h
      have := congrArg Units.val h
      norm_num at this
    · intro a
      have h0 : ∀ i, a.1 i = 0 := fun i => by
        have := a.2.2
        exact Finset.sum_eq_zero_iff.1 this i (Finset.mem_univ _)
      unfold fermatChar
      rw [Fin.prod_univ_four]
      simp [h0]
  · intro ζ _ h i j
    by_cases hij : i = j
    · rw [hij]
    let g : Fin 4 → ℕ := fun x => if x = i then 0 else 1
    have e1 : g + Pi.single i 1 = fun _ => 1 := by
      funext x
      by_cases hx : x = i <;> simp [g, hx]
    have s1 : ∑ x, (g + Pi.single i 1 : Fin 4 → ℕ) x = 4 := by
      rw [e1]; simp
    have s2 : ∑ x, (g + Pi.single j 1 : Fin 4 → ℕ) x = 4 := by
      simp only [Pi.add_apply, Finset.sum_add_distrib, OMA_H_S.sum_single] at s1 ⊢
      exact s1
    have h1 := h ⟨g + Pi.single i 1, fun x => by rw [e1]; show 1 ≤ 4 - 2; omega, s1⟩
    have h2 := h ⟨g + Pi.single j 1, fun x => by
      simp only [Pi.add_apply, Pi.single_apply, g]
      split <;> split <;> omega, s2⟩
    change fermatChar (n := 2) ζ (g + Pi.single i 1) = 1 at h1
    change fermatChar (n := 2) ζ (g + Pi.single j 1) = 1 at h2
    rw [OMA_H_S.chi_add (n := 2)] at h1 h2
    exact mul_left_cancel (h1.trans h2.symm)
