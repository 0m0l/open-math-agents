import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2

open EuclideanGeometry MvPolynomial

private lemma totalDegree_eq_zero_of_unit {A : MvPolynomial (Fin 2) ℝ} (hu : IsUnit A) :
    A.totalDegree = 0 := by
  obtain ⟨B, hAB⟩ := hu.exists_right_inv
  have hAne : A ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hAB
    exact zero_ne_one hAB
  have hBne : B ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hAB
    exact zero_ne_one hAB
  have hdeg : (A * B).totalDegree = A.totalDegree + B.totalDegree :=
    totalDegree_mul_of_isDomain hAne hBne
  rw [hAB, totalDegree_one] at hdeg
  omega

private lemma isUnit_of_totalDegree_zero {A : MvPolynomial (Fin 2) ℝ} (hA : A ≠ 0)
    (hdeg : A.totalDegree = 0) : IsUnit A := by
  rw [totalDegree_eq_zero_iff] at hdeg
  have hC : A = C (A.coeff 0) := by
    ext s
    by_cases hs : s = 0
    · subst hs; simp
    · rw [coeff_C, if_neg (Ne.symm hs)]
      by_contra hcoeff
      have hmem : s ∈ A.support := mem_support_iff.mpr hcoeff
      have h0 := hdeg s hmem
      apply hs
      ext i
      exact h0 i
  have hc : A.coeff 0 ≠ 0 := by
    intro h0
    apply hA
    rw [hC, h0, map_zero]
  rw [hC]
  exact hc.isUnit.map C

private lemma h1_aux : ∀ k : ℕ, ∀ F : MvPolynomial (Fin 2) ℝ,
    F ≠ 0 → 1 ≤ F.totalDegree → F.totalDegree ≤ k →
    ∃ C : Finset (MvPolynomial (Fin 2) ℝ), C.card ≤ F.totalDegree ∧
      (∀ G ∈ C, Irreducible G ∧ 1 ≤ G.totalDegree ∧ G.totalDegree ≤ F.totalDegree ∧ G ∣ F) ∧
      (∀ p : ℝ², eval (fun i => p i) F = 0 → ∃ G ∈ C, eval (fun i => p i) G = 0) := by
  intro k
  induction k with
  | zero =>
    intro F _ h1 h0
    omega
  | succ k ih =>
    intro F hFne hF1 hFk
    by_cases hIrr : Irreducible F
    · refine ⟨{F}, by simp [hF1], ?_, ?_⟩
      · intro G hG
        rw [Finset.mem_singleton] at hG
        subst hG
        exact ⟨hIrr, hF1, le_rfl, dvd_refl _⟩
      · intro p hp
        exact ⟨F, Finset.mem_singleton_self _, hp⟩
    · have hnotunit : ¬ IsUnit F := by
        intro hu
        have h0 : F.totalDegree = 0 := totalDegree_eq_zero_of_unit hu
        omega
      rw [irreducible_iff] at hIrr
      push Not at hIrr
      obtain ⟨A, B, hFAB, hAu, hBu⟩ := hIrr hnotunit
      have hAne : A ≠ 0 := by
        intro hA0
        apply hFne
        rw [hFAB, hA0, zero_mul]
      have hBne : B ≠ 0 := by
        intro hB0
        apply hFne
        rw [hFAB, hB0, mul_zero]
      have hA1 : 1 ≤ A.totalDegree := by
        by_contra hlt
        have h0 : A.totalDegree = 0 := by omega
        exact hAu (isUnit_of_totalDegree_zero hAne h0)
      have hB1 : 1 ≤ B.totalDegree := by
        by_contra hlt
        have h0 : B.totalDegree = 0 := by omega
        exact hBu (isUnit_of_totalDegree_zero hBne h0)
      have hdeg : F.totalDegree = A.totalDegree + B.totalDegree := by
        rw [hFAB]
        exact totalDegree_mul_of_isDomain hAne hBne
      have hAk : A.totalDegree ≤ k := by omega
      have hBk : B.totalDegree ≤ k := by omega
      obtain ⟨CA, hCAcard, hCAprop, hCAcov⟩ := ih A hAne hA1 hAk
      obtain ⟨CB, hCBcard, hCBprop, hCBcov⟩ := ih B hBne hB1 hBk
      classical
      refine ⟨CA ∪ CB, ?_, ?_, ?_⟩
      · calc (CA ∪ CB).card ≤ CA.card + CB.card := Finset.card_union_le _ _
          _ ≤ A.totalDegree + B.totalDegree := Nat.add_le_add hCAcard hCBcard
          _ = F.totalDegree := hdeg.symm
      · intro G hG
        rcases Finset.mem_union.mp hG with hGA | hGB
        · obtain ⟨hirr, h1, hd, hdvd⟩ := hCAprop G hGA
          exact ⟨hirr, h1, by omega, dvd_trans hdvd ⟨B, hFAB⟩⟩
        · obtain ⟨hirr, h1, hd, hdvd⟩ := hCBprop G hGB
          exact ⟨hirr, h1, by omega, dvd_trans hdvd ⟨A, by rw [hFAB, mul_comm]⟩⟩
      · intro p hp
        rw [hFAB, map_mul, mul_eq_zero] at hp
        rcases hp with hpA | hpB
        · obtain ⟨G, hGA, hGp⟩ := hCAcov p hpA
          exact ⟨G, Finset.mem_union_left _ hGA, hGp⟩
        · obtain ⟨G, hGB, hGp⟩ := hCBcov p hpB
          exact ⟨G, Finset.mem_union_right _ hGB, hGp⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2.H1 := by
  intro d F hFne hdeg4 hdegd
  obtain ⟨C, hCcard, hCprop, hCcov⟩ := h1_aux F.totalDegree F hFne (by omega) le_rfl
  refine ⟨C, le_trans hCcard hdegd, ?_, hCcov⟩
  intro G hG
  obtain ⟨hirr, h1, hd, hdvd⟩ := hCprop G hG
  exact ⟨hirr, h1, le_trans hd hdegd, hdvd⟩
