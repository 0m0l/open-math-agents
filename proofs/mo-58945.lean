import OMAStatements.S_mo_58945

namespace OMA.S_mo_58945.Helper
open MvPolynomial
open scoped BigOperators

lemma hom {K : Type} [Field K]
    (b : Module.Basis (Fin 4) K (V K)) {f : ProjectivePolynomial K} {d : ℕ}
    (hf : f.IsHomogeneous d) : (inBasis b f).IsHomogeneous d := by
  have hg : ∀ j : Fin 4, (∑ k : Fin 4, C (b k j) * X k : MvPolynomial (Fin 4) K).IsHomogeneous 1 := by
    intro j
    apply IsHomogeneous.sum
    intro k _
    simpa using (isHomogeneous_C (Fin 4) (b k j)).mul (isHomogeneous_X K k)
  have := hf.aeval (fun j => ∑ k, C (b k j) * X k) hg
  rw [one_mul] at this
  exact this

lemma inj {K : Type} [Field K]
    (b : Module.Basis (Fin 4) K (V K)) (f : ProjectivePolynomial K) (h : inBasis b f = 0) : f = 0 := by
  let ψ : ProjectivePolynomial K →ₐ[K] ProjectivePolynomial K :=
    aeval fun k => ∑ l, C (b.repr (Pi.single l 1) k) * X l
  have key : ψ.comp (inBasis b) = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, inBasis, aeval_X, map_sum, map_mul, algHom_C, AlgHom.id_apply, ψ]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have e : ∀ y : Fin 4, ∑ x, (algebraMap K (ProjectivePolynomial K)) (b x j) * (C ((b.repr (Pi.single y 1)) x) * X y)
        = C ((Pi.single y (1:K) : V K) j) * X y := by
      intro y
      have hs := b.sum_repr (Pi.single y (1:K))
      have hj := congrFun hs j
      rw [Finset.sum_apply] at hj
      simp only [Pi.smul_apply, smul_eq_mul] at hj
      rw [← hj, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [MvPolynomial.algebraMap_eq, map_mul]
      ring
    rw [Finset.sum_congr rfl fun y _ => e y]
    rw [Finset.sum_eq_single j]
    · simp
    · intro y _ hy
      simp [Pi.single_apply, Ne.symm hy]
    · simp
  have := congrArg (fun φ => φ f) key
  simp only [AlgHom.comp_apply, h, map_zero, AlgHom.id_apply] at this
  exact this.symm

end OMA.S_mo_58945.Helper

open MvPolynomial OMA.S_mo_58945 in
theorem OMA.solution : type_of% @OMA.S_mo_58945.main := by
  intro K _ p hp0 hdist
  constructor
  · intro hspan
    obtain ⟨L, hL0, hle⟩ := (Submodule.span K (Set.range p)).exists_le_ker_of_lt_top
      (lt_top_iff_ne_top.2 hspan)
    let c : Fin 4 → K := fun k => L (fun j => if k = j then 1 else 0)
    have hLv : ∀ v, L v = ∑ k, v k * c k := by
      intro v
      rw [LinearMap.pi_apply_eq_sum_univ L v]
      simp [smul_eq_mul, c]
    refine ⟨1, fun _ => 1, Or.inl one_ne_zero, ⟨∑ k, C (c k) * X k, ?_, ?_, ?_⟩, ?_⟩
    · intro h0
      apply hL0
      apply LinearMap.ext
      intro v
      rw [hLv]
      simp only [LinearMap.zero_apply]
      apply Finset.sum_eq_zero
      intro k _
      have := congrArg (coeff (Finsupp.single k 1)) h0
      simp [coeff_sum, coeff_C_mul, coeff_X', Finsupp.single_left_inj] at this
      simp [this]
    · apply IsHomogeneous.sum
      intro k _
      simpa using (isHomogeneous_C (Fin 4) (c k)).mul (isHomogeneous_X K k)
    · intro b i j hbj a ha
      have hLp : L (b j) = 0 := by
        rw [hbj]
        exact hle (Submodule.subset_span ⟨i, rfl⟩)
      show (1:ℤ) + (a j : ℤ) ≤ 1
      by_contra hcon
      have haj : a j ≠ 0 := by omega
      apply (mem_support_iff.1 ha)
      have h1 : coeff a (inBasis b (∑ k, C (c k) * X k)) = ∑ k, c k * ∑ l, b l k * coeff a (X l) := by
        simp [inBasis, coeff_sum, coeff_C_mul]
      rw [h1]
      have h2 : ∀ k, ∑ l, b l k * coeff a (X l : MvPolynomial (Fin 4) K) = b j k * coeff a (X j) := by
        intro k
        apply Finset.sum_eq_single j
        · intro l _ hl
          rw [coeff_X']
          split_ifs with hsl
          · exfalso; apply haj; rw [← hsl]; simp [Finsupp.single_apply, hl]
          · simp
        · simp
      simp only [h2]
      have h3 : ∑ k, c k * (b j k * coeff a (X j : MvPolynomial (Fin 4) K)) = L (b j) * coeff a (X j) := by
        rw [hLv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [h3, hLp, zero_mul]
    · simp [anticanonicalSquarePairing]
  · rintro ⟨d, m, hne, ⟨f, hf0, hfh, hcond⟩, hpair⟩ hspan
    have hcard : Fintype.card (Fin 4) = Module.finrank K (V K) := by simp
    let b := basisOfTopLeSpanOfCardEqFinrank p (le_of_eq hspan.symm) hcard
    have hb : ∀ i, b i = p i := by
      intro i
      simp [b, coe_basisOfTopLeSpanOfCardEqFinrank]
    have hg0 : inBasis b f ≠ 0 := fun h => hf0 (Helper.inj b f h)
    obtain ⟨a, ha⟩ : ∃ a, a ∈ (inBasis b f).support := by
      obtain ⟨a, ha⟩ := exists_coeff_ne_zero hg0
      exact ⟨a, mem_support_iff.2 ha⟩
    have hdeg := (Helper.hom b hfh).degree_eq_sum_deg_support ha
    rw [Finset.sum_subset (Finset.subset_univ _) (by intro x _ hx; simpa using hx)] at hdeg
    have hc : ∀ i, m i + (a i : ℤ) ≤ (d : ℤ) := fun i => hcond b i i (hb i) a ha
    simp only [anticanonicalSquarePairing, Fin.sum_univ_four] at hpair
    rw [Fin.sum_univ_four] at hdeg
    have h0 := hc 0
    have h1 := hc 1
    have h2 := hc 2
    have h3 := hc 3
    apply hne.elim
    · omega
    · intro hm
      apply hm
      funext i
      fin_cases i <;> simp <;> omega
