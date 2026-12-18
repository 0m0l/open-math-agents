import OMAStatements.S_arxiv_2203_10237
import Mathlib

open OMA.S_arxiv_2203_10237 MvPolynomial
open scoped Classical

namespace ArxivMatchLemmas

variable {R ι κ : Type*} [CommRing R]

lemma ev_exists (s : Finset (ι × κ)) (hs : IsMatching s) :
    ∃ ψ : (MvPolynomial (ι × κ) R ⧸ matchingIdeal R ι κ) →ₐ[R] R,
      ∀ s' : Finset (ι × κ),
        ψ (matchingMonomial (R := R) s') = if s' ⊆ s then 1 else 0 := by
  let c : ι × κ → R := fun e => if e ∈ s then 1 else 0
  let φ : MvPolynomial (ι × κ) R →ₐ[R] R := aeval c
  have hker : ∀ a ∈ matchingIdeal R ι κ, φ a = 0 := by
    intro a ha
    unfold matchingIdeal at ha
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro p (⟨e, rfl⟩ | ⟨e, f, hef, hrc, rfl⟩)
      · simp only [map_sub, map_pow, aeval_X, φ]
        by_cases h : e ∈ s <;> simp [c, h]
      · simp only [map_mul, aeval_X, φ]
        by_cases h1 : e ∈ s
        · by_cases h2 : f ∈ s
          · exfalso
            have := hs e h1 f h2 hef
            rcases hrc with h | h
            · exact this.1 h
            · exact this.2 h
          · simp [c, h2]
        · simp [c, h1]
    · simp
    · intro x y _ _ hx hy
      simp [hx, hy]
    · intro a x _ hx
      simp [hx]
  refine ⟨Ideal.Quotient.liftₐ (matchingIdeal R ι κ) φ hker, ?_⟩
  intro s'
  unfold matchingMonomial
  have hl : ∀ p, (Ideal.Quotient.liftₐ (matchingIdeal R ι κ) φ hker)
      (Ideal.Quotient.mk (matchingIdeal R ι κ) p) = φ p := fun p => rfl
  rw [hl]
  simp only [map_prod, aeval_X, φ]
  by_cases h : s' ⊆ s
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro e he
    simp [c, h he]
  · rw [if_neg h]
    obtain ⟨e, he, hes⟩ := Finset.not_subset.mp h
    apply Finset.prod_eq_zero he
    simp [c, hes]

lemma indep [Nontrivial R] (t : ℕ) :
    LinearIndependent R (fun s : {s : Finset (ι × κ) // IsMatching s ∧ s.card ≤ t} =>
      matchingMonomial (R := R) s.val) := by
  rw [linearIndependent_iff]
  intro l hl
  by_contra hne
  have hne' : l.support.Nonempty := Finsupp.support_nonempty_iff.2 hne
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image l.support (fun x => x.val.card) hne'
  obtain ⟨ψ, hψ⟩ := ev_exists (R := R) a.val a.2.1
  have h0 := congrArg ψ hl
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_zero] at h0
  have key : ∑ b ∈ l.support, ψ (l b • matchingMonomial (R := R) b.val) = l a := by
    rw [Finset.sum_eq_single a]
    · rw [map_smul, hψ, if_pos (Finset.Subset.refl _)]
      simp
    · intro b hb hba
      rw [map_smul, hψ]
      by_cases hsub : b.val ⊆ a.val
      · exfalso
        have hle : a.val.card ≤ b.val.card := hmin b hb
        exact hba (Subtype.ext (Finset.eq_of_subset_of_card_le hsub hle))
      · simp [hsub]
    · intro h
      exact absurd ha h
  rw [key] at h0
  exact (Finsupp.mem_support_iff.1 ha) h0

lemma mk_sq (e : ι × κ) :
    (Ideal.Quotient.mk (matchingIdeal R ι κ) (X e)) ^ 2
      = Ideal.Quotient.mk (matchingIdeal R ι κ) (X e) := by
  rw [← map_pow, Ideal.Quotient.eq]
  exact Ideal.subset_span (Or.inl ⟨e, rfl⟩)

lemma mk_pow_pos (e : ι × κ) (k : ℕ) (hk : 0 < k) :
    (Ideal.Quotient.mk (matchingIdeal R ι κ) (X e)) ^ k
      = Ideal.Quotient.mk (matchingIdeal R ι κ) (X e) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [pow_succ, ih, ← pow_two, mk_sq]

lemma mk_monomial (m : (ι × κ) →₀ ℕ) :
    Ideal.Quotient.mk (matchingIdeal R ι κ) (monomial m (1 : R))
      = matchingMonomial (R := R) m.support := by
  unfold matchingMonomial
  rw [monomial_eq, C_1, one_mul, Finsupp.prod, map_prod, map_prod]
  apply Finset.prod_congr rfl
  intro e he
  rw [map_pow]
  exact mk_pow_pos e (m e) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 he))

lemma mk_nonmatching (s : Finset (ι × κ)) (hs : ¬ IsMatching s) :
    matchingMonomial (R := R) s = 0 := by
  unfold IsMatching at hs
  push_neg at hs
  obtain ⟨e, he, f, hf, hef, hrc⟩ := hs
  have hrc' : e.1 = f.1 ∨ e.2 = f.2 := by
    by_cases hh : e.1 = f.1
    · exact Or.inl hh
    · exact Or.inr (hrc hh)
  unfold matchingMonomial
  rw [← Finset.mul_prod_erase s _ he]
  have hf' : f ∈ s.erase e := Finset.mem_erase.2 ⟨Ne.symm hef, hf⟩
  rw [← Finset.mul_prod_erase _ _ hf']
  rw [Ideal.Quotient.eq_zero_iff_mem]
  have hmem : (X e * X f : MvPolynomial (ι × κ) R) ∈ matchingIdeal R ι κ :=
    Ideal.subset_span (Or.inr ⟨e, f, hef, hrc', rfl⟩)
  rw [← mul_assoc]
  exact Ideal.mul_mem_right _ _ hmem

end ArxivMatchLemmas

open ArxivMatchLemmas in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_10237.main := by
  intro R ι κ _ _ _ _ t v
  refine ⟨indep t, ?_⟩
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro _ ⟨s, rfl⟩
    refine ⟨∏ e ∈ s.val, X e, ?_, rfl⟩
    rw [SetLike.mem_coe, mem_restrictTotalDegree]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ e ∈ s.val, (X e : MvPolynomial (ι × κ) R).totalDegree
        ≤ ∑ e ∈ s.val, 1 := Finset.sum_le_sum (fun e _ => le_of_eq (totalDegree_X e))
      _ = s.val.card := by simp
      _ ≤ t := s.2.2
  · rintro _ ⟨p, hp, rfl⟩
    rw [SetLike.mem_coe, mem_restrictTotalDegree] at hp
    have hmap : (Ideal.Quotient.mkₐ R (matchingIdeal R ι κ)).toLinearMap p
        = Ideal.Quotient.mk (matchingIdeal R ι κ) p := rfl
    rw [hmap, p.as_sum, map_sum]
    refine Submodule.sum_mem _ (fun m hm => ?_)
    have hmono : monomial m (coeff m p) = coeff m p • monomial m (1 : R) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    have hsm : ∀ (c : R) (q : MvPolynomial (ι × κ) R),
        Ideal.Quotient.mk (matchingIdeal R ι κ) (c • q)
          = c • Ideal.Quotient.mk (matchingIdeal R ι κ) q :=
      fun c q => map_smul (Ideal.Quotient.mkₐ R (matchingIdeal R ι κ)) c q
    rw [hmono, hsm, mk_monomial]
    refine Submodule.smul_mem _ _ ?_
    by_cases hmat : IsMatching m.support
    · have hcard : m.support.card ≤ t := by
        have h1 := le_totalDegree hm
        have h2 : m.support.card ≤ (m.sum fun _ e => e) := by
          calc m.support.card = ∑ _e ∈ m.support, 1 := by simp
            _ ≤ ∑ e ∈ m.support, m e :=
                Finset.sum_le_sum (fun e he => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 he))
        exact h2.trans (h1.trans hp)
      exact Submodule.subset_span ⟨⟨m.support, hmat, hcard⟩, rfl⟩
    · rw [mk_nonmatching _ hmat]
      exact Submodule.zero_mem _
