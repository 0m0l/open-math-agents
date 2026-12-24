import OMAStatements.S_mo_202052

open OMA.S_mo_202052

private lemma proj_complex_eq_zero_or_one (p : Projections ℂ) : p.1 = 0 ∨ p.1 = 1 := by
  have h : p.1 * (p.1 - 1) = 0 := by
    rw [mul_sub, mul_one, p.2.1, sub_self]
  rcases mul_eq_zero.mp h with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

private lemma grassmannian_2_2_eq_one (P : Grassmannian 2 2) : P.1 = 1 := by
  have hP2 : P.1 * P.1 = P.1 := P.2.1
  have hPh : P.1.conjTranspose = P.1 := P.2.2.1
  have hPtr : P.1.trace = 2 := P.2.2.2
  set Q : Matrix (Fin 2) (Fin 2) ℂ := 1 - P.1
  have hQ2 : Q * Q = Q := by
    simp only [Q, sub_mul, mul_sub, one_mul, mul_one, hP2]
    abel
  have hQh : Q.conjTranspose = Q := by
    simp only [Q, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh]
  have hQtr : Q.trace = 0 := by
    simp only [Q, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, hPtr,
      sub_self]
  have hdiag : ∀ i : Fin 2, (Q.conjTranspose * Q) i i = Q i i := by
    intro i
    rw [hQh, hQ2]
  have hsum : ∑ i : Fin 2, ∑ j : Fin 2, Complex.normSq (Q j i) = 0 := by
    have hre : (Q.trace).re = 0 := by rw [hQtr]; rfl
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum] at hre
    have h1 : ∀ i : Fin 2, (Q i i).re = ∑ j : Fin 2, Complex.normSq (Q j i) := by
      intro i
      rw [← hdiag i, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, Complex.normSq_apply]
      ring
    simpa only [h1] using hre
  have hQzero : Q = 0 := by
    ext j i
    have hi : ∑ j' : Fin 2, Complex.normSq (Q j' i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
        Finset.sum_nonneg fun l _ => Complex.normSq_nonneg _).mp hsum i (Finset.mem_univ i)
    have hj : Complex.normSq (Q j i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
        Complex.normSq_nonneg _).mp hi j (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp hj
  exact (sub_eq_zero.mp hQzero).symm

private lemma projections_complex_discrete : DiscreteTopology (Projections ℂ) := by
  have : Finite (Projections ℂ) := by
    refine Finite.of_injective (fun p : Projections ℂ => (p.1 = 0 : Prop)) ?_
    intro a b hab
    apply Subtype.ext
    rcases proj_complex_eq_zero_or_one a with ha | ha <;>
    rcases proj_complex_eq_zero_or_one b with hb | hb
    · rw [ha, hb]
    · exfalso
      have : (a.1 = 0) ↔ (b.1 = 0) := eq_iff_iff.mp hab
      rw [ha, hb] at this
      exact one_ne_zero (this.mp rfl)
    · exfalso
      have : (a.1 = 0) ↔ (b.1 = 0) := eq_iff_iff.mp hab
      rw [ha, hb] at this
      exact one_ne_zero (this.mpr rfl)
    · rw [ha, hb]
  exact Finite.instDiscreteTopology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_202052.main) := by
  intro hmain
  let p0 : Projections ℂ := ⟨0, by simp, by simp⟩
  have h22 : ∃ p : Projections ℂ, Nonempty (connectedComponent p ≃ₜ Grassmannian 2 2) := by
    refine ⟨p0, ?_⟩
    have : DiscreteTopology (Projections ℂ) := projections_complex_discrete
    have : Unique (connectedComponent p0) := {
      default := ⟨p0, mem_connectedComponent⟩
      uniq := by
        rintro ⟨x, hx⟩
        apply Subtype.ext
        rw [connectedComponent_eq_singleton] at hx
        exact hx
    }
    have : Unique (Grassmannian 2 2) := {
      default := ⟨1, by simp, by simp, by simp [Matrix.trace_one]⟩
      uniq := by
        intro P
        apply Subtype.ext
        exact grassmannian_2_2_eq_one P
    }
    exact ⟨{
      toFun := fun _ => default
      invFun := fun _ => default
      left_inv := fun x => Subsingleton.elim _ _
      right_inv := fun y => Subsingleton.elim _ _
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const
    }⟩
  obtain ⟨q, ⟨e⟩⟩ := hmain ℂ 2 2 (le_refl 2) h22 1 (by omega)
  let P1 : Grassmannian 1 2 := ⟨!![1, 0; 0, 0], by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp, by simp [Matrix.trace, Fin.sum_univ_two]⟩
  let P2 : Grassmannian 1 2 := ⟨!![0, 0; 0, 1], by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp, by simp [Matrix.trace, Fin.sum_univ_two]⟩
  have : DiscreteTopology (Projections ℂ) := projections_complex_discrete
  have hsub : Subsingleton (connectedComponent q) := by
    refine ⟨fun a b => ?_⟩
    rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    apply Subtype.ext
    dsimp only
    rw [connectedComponent_eq_singleton, Set.mem_singleton_iff] at ha hb
    rw [ha, hb]
  have hPeq : P1 = P2 := by
    have := Subsingleton.elim (e.symm P1) (e.symm P2)
    exact e.symm.injective this
  have h00 : P1.1 0 0 = P2.1 0 0 := congrArg (fun M : Grassmannian 1 2 => M.1 0 0) hPeq
  simp [P1, P2] at h00
