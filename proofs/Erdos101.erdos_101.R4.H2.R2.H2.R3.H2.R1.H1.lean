import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H2_R3_H2_R1

open EuclideanGeometry MvPolynomial

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R3_H2_R1.H1 := by
  classical
  intro d F G hF hd
  let facs := UniqueFactorizationMonoid.factors F
  have h_irr : ∀ Q ∈ facs, Irreducible Q :=
    fun Q hQ => UniqueFactorizationMonoid.irreducible_of_factor Q hQ
  have h_prod : Associated facs.prod F :=
    UniqueFactorizationMonoid.factors_prod hF
  have h_deg_pos : ∀ Q : MvPolynomial (Fin 2) ℝ, Irreducible Q → 1 ≤ Q.totalDegree := by
    intro Q hQ
    by_contra hlt
    have h0 : Q.totalDegree = 0 := by omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
    have hc0 : Q.coeff 0 ≠ 0 := fun hc => hQ.ne_zero (by rw [h0, hc, map_zero])
    have hunit : IsUnit Q := by
      rw [h0]
      exact (Ne.isUnit hc0).map MvPolynomial.C
    exact hQ.not_isUnit hunit
  have h_card_le : ∀ s : Multiset (MvPolynomial (Fin 2) ℝ),
      (∀ Q ∈ s, 1 ≤ Q.totalDegree ∧ Q ≠ 0) →
      s.prod ≠ 0 ∧ s.card ≤ s.prod.totalDegree := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro _
      simp
    | @cons a s ih =>
      intro hs
      have ha : 1 ≤ a.totalDegree ∧ a ≠ 0 := hs a (Multiset.mem_cons_self a s)
      have ih' := ih (fun q hq => hs q (Multiset.mem_cons_of_mem hq))
      constructor
      · rw [Multiset.prod_cons]
        exact mul_ne_zero ha.2 ih'.1
      · rw [Multiset.card_cons, Multiset.prod_cons,
          MvPolynomial.totalDegree_mul_of_isDomain ha.2 ih'.1]
        omega
  have h_facs_info : facs.prod ≠ 0 ∧ facs.card ≤ facs.prod.totalDegree :=
    h_card_le facs (fun Q hQ => ⟨h_deg_pos Q (h_irr Q hQ), (h_irr Q hQ).ne_zero⟩)
  have h_facs_deg : facs.prod.totalDegree ≤ F.totalDegree :=
    MvPolynomial.totalDegree_le_of_dvd_of_isDomain h_prod.dvd hF
  let C : Finset (MvPolynomial (Fin 2) ℝ) := facs.toFinset.filter (fun Q => ¬ Q ∣ G)
  refine ⟨C, ?_, ?_, ?_⟩
  · calc
      C.card ≤ facs.toFinset.card := Finset.card_filter_le _ _
      _ ≤ facs.card := Multiset.toFinset_card_le facs
      _ ≤ facs.prod.totalDegree := h_facs_info.2
      _ ≤ F.totalDegree := h_facs_deg
      _ ≤ d := hd
  · intro Q hQ
    obtain ⟨hQ_mem, hQ_ndvd⟩ := Finset.mem_filter.mp hQ
    have hQ_facs : Q ∈ facs := Multiset.mem_toFinset.mp hQ_mem
    have hQ_dvd_F : Q ∣ F := (Multiset.dvd_prod hQ_facs).trans h_prod.dvd
    have hQ_deg : Q.totalDegree ≤ d :=
      (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hQ_dvd_F hF).trans hd
    exact ⟨h_irr Q hQ_facs, hQ_deg, hQ_ndvd⟩
  · intro p hpF hpG
    obtain ⟨u, hu⟩ := h_prod
    have hu_ne : eval (fun i => p i) (u : MvPolynomial (Fin 2) ℝ) ≠ 0 := by
      intro h0
      have h1 : eval (fun i => p i) ((u : MvPolynomial (Fin 2) ℝ) * ((u⁻¹ : (MvPolynomial (Fin 2) ℝ)ˣ) : MvPolynomial (Fin 2) ℝ)) = 1 := by
        simp
      rw [MvPolynomial.eval_mul, h0, zero_mul] at h1
      exact zero_ne_one h1
    have h_ev_prod : eval (fun i => p i) facs.prod = 0 := by
      have h_eq : eval (fun i => p i) facs.prod * eval (fun i => p i) (u : MvPolynomial (Fin 2) ℝ) = 0 := by
        rw [← MvPolynomial.eval_mul, hu, hpF]
      exact (mul_eq_zero.mp h_eq).resolve_right hu_ne
    have h_exists_fac : ∀ s : Multiset (MvPolynomial (Fin 2) ℝ),
        eval (fun i => p i) s.prod = 0 → ∃ Q ∈ s, eval (fun i => p i) Q = 0 := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty =>
        simp at hs
      | @cons a s ih =>
        rw [Multiset.prod_cons, MvPolynomial.eval_mul, mul_eq_zero] at hs
        rcases hs with ha | hs'
        · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
        · obtain ⟨Q, hQ, hQp⟩ := ih hs'
          exact ⟨Q, Multiset.mem_cons_of_mem hQ, hQp⟩
    obtain ⟨Q, hQ_facs, hQp⟩ := h_exists_fac facs h_ev_prod
    have hQ_ndvd : ¬ Q ∣ G := by
      rintro ⟨H, rfl⟩
      rw [MvPolynomial.eval_mul, hQp, zero_mul] at hpG
      exact hpG rfl
    exact ⟨Q, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hQ_facs, hQ_ndvd⟩, hQp⟩
