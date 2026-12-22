import OMAStatements.S_mo_136858

open OMA.S_mo_136858

namespace OMA.P_mo_136858

open MvPolynomial

lemma uniq {σ k A : Type} [Field k] [CommRing A] [Algebra k A] (v : σ → A)
    (m : MonomialOrder σ) (r1 r2 : MvPolynomial σ k) (h : aeval v r1 = aeval v r2)
    (h1 : Reduced v m r1) (h2 : Reduced v m r2) : r1 = r2 := by
  classical
  by_contra hne
  have hp : r1 - r2 ≠ 0 := sub_ne_zero.mpr hne
  have hz : aeval v (r1 - r2) = 0 := by rw [map_sub, h, sub_self]
  have hd := (m.degree_mem_support_iff (r1 - r2)).mpr hp
  rcases Finset.mem_union.mp (MvPolynomial.support_sub _ r1 r2 hd) with h' | h'
  · exact h1 _ h' _ hp hz le_rfl
  · exact h2 _ h' _ hp hz le_rfl

lemma exist {σ k A : Type} [Field k] [CommRing A] [Algebra k A] (v : σ → A)
    (m : MonomialOrder σ) (g : MvPolynomial σ k) :
    ∃ r : MvPolynomial σ k, aeval v r = aeval v g ∧ Reduced v m r ∧
      m.toSyn (m.degree r) ≤ m.toSyn (m.degree g) := by
  classical
  let B : Set (MvPolynomial σ k) := {p | p ≠ 0 ∧ aeval v p = 0}
  have hB : ∀ b ∈ B, IsUnit (m.leadingCoeff b) := fun b hb =>
    (m.leadingCoeff_ne_zero_iff.mpr hb.1).isUnit
  obtain ⟨c, r, hf, hdeg, hr⟩ := m.div_set hB g
  set L := Finsupp.linearCombination (MvPolynomial σ k)
    (fun b : B => (b : MvPolynomial σ k)) c with hL
  have hL0 : aeval v L = 0 := by
    rw [hL, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    apply Finset.sum_eq_zero
    intro b _
    rw [smul_eq_mul, map_mul, b.2.2, mul_zero]
  have hrL : r = g - L := by rw [hf]; abel
  have hLd : m.toSyn (m.degree L) ≤ m.toSyn (m.degree g) := by
    rw [hL, Finsupp.linearCombination_apply, Finsupp.sum]
    refine le_trans m.degree_sum_le (Finset.sup_le fun b _ => ?_)
    rw [smul_eq_mul, mul_comm]
    exact hdeg b
  refine ⟨r, ?_, ?_, ?_⟩
  · rw [hrL, map_sub, hL0, sub_zero]
  · intro d hd p hp0 hpz hle
    exact hr d hd p ⟨hp0, hpz⟩ hle
  · rw [hrL]
    exact le_trans m.degree_sub_le (sup_le le_rfl hLd)

end OMA.P_mo_136858

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_136858.main := by
  intro σ k A _ _ _ v m s f hE
  classical
  obtain ⟨r, hr1, hr2, -⟩ := OMA.P_mo_136858.exist v m f
  refine ⟨r, ⟨hr1, hr2, ?_⟩, ?_⟩
  · constructor
    · intro hmem
      rw [Set.image_eq_range, Algebra.adjoin_range_eq_range_aeval] at hmem
      obtain ⟨g0, hg0⟩ := hmem
      have hg : aeval v (rename (Subtype.val : s → σ) g0) = aeval v f := by
        rw [aeval_rename]
        exact hg0
      obtain ⟨r', h1, h2, h3⟩ := OMA.P_mo_136858.exist v m (rename (Subtype.val : s → σ) g0)
      have hrr : r' = r := OMA.P_mo_136858.uniq v m r' r (h1.trans (hg.trans hr1.symm)) h2 hr2
      subst hrr
      have hgv : ∀ d ∈ (rename (Subtype.val : s → σ) g0).support,
          (↑d.support : Set σ) ⊆ s := by
        intro d hd i hi
        have hiv : i ∈ (rename (Subtype.val : s → σ) g0).vars :=
          (mem_vars_iff_mem_support i).mpr ⟨d, hd, hi⟩
        obtain ⟨j, -, rfl⟩ := mem_vars_rename _ g0 hiv
        exact j.2
      have hE' : (↑(m.degree (rename (Subtype.val : s → σ) g0)).support : Set σ) ⊆ s := by
        by_cases hgz : rename (Subtype.val : s → σ) g0 = 0
        · rw [hgz, m.degree_zero]
          simp
        · exact hgv _ ((m.degree_mem_support_iff _).mpr hgz)
      intro i hi
      obtain ⟨d, hd, hid⟩ := (mem_vars_iff_mem_support i).mp hi
      exact hE d _ (le_trans (m.le_degree hd) h3) hE' hid
    · intro hvars
      obtain ⟨q, hq⟩ := exists_rename_eq_of_vars_subset_range r (Subtype.val : s → σ)
        Subtype.val_injective (by rwa [Subtype.range_coe])
      rw [← hr1, ← hq, aeval_rename, Set.image_eq_range, Algebra.adjoin_range_eq_range_aeval]
      exact ⟨q, rfl⟩
  · rintro y ⟨hy1, hy2, -⟩
    exact OMA.P_mo_136858.uniq v m y r (hy1.trans hr1.symm) hy2 hr2
