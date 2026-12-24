import OMAReductions.R_mo_428599_R1

/-!
# Step H1 of reduction R1 of mo-428599

Credit: @bigdegenenergy

For a noetherian ring `R` and `t : R`, the `(t)`-adic completion of `R` is a quotient of
`R[[X]]` (realised as the completion of `R[X]` at `(X)`, `X ↦ t`), hence noetherian, hence
coherent.
-/

namespace OMA.H1Aux

open AdicCompletion

variable {R : Type} [CommRing R] (t : R)

noncomputable abbrev P (R : Type) [CommRing R] := MvPolynomial Unit R

noncomputable abbrev J (R : Type) [CommRing R] : Ideal (P R) := MvPolynomial.idealOfVars Unit R

noncomputable abbrev ψ : P R →+* R := MvPolynomial.eval (fun _ => t)

theorem J_le : J R ≤ (Ideal.span {t}).comap (ψ t) := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨u, rfl⟩
  simp [Ideal.mem_span_singleton_self]

theorem Jpow_le (n : ℕ) : J R ^ n ≤ (Ideal.span {t} ^ n).comap (ψ t) :=
  le_trans (Ideal.pow_right_mono (J_le t) n) (Ideal.le_comap_pow _ n)

theorem smul_top_eq (I : Ideal R) (n : ℕ) : (I ^ n • ⊤ : Submodule R R) = I ^ n := by
  rw [smul_eq_mul, Ideal.mul_top]

noncomputable def fam (n : ℕ) : AdicCompletion (J R) (P R) →+* R ⧸ (Ideal.span {t}) ^ n :=
  (Ideal.quotientMap _ (ψ t) (Jpow_le t n)).comp (evalₐ (J R) n).toRingHom

theorem fam_compat {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (Ideal.span {t}) hle).comp (fam t n) = fam t m := by
  ext x
  obtain ⟨x, rfl⟩ := AdicCompletion.mk_surjective (J R) (P R) x
  simp only [fam, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evalₐ_mk,
    Ideal.quotientMap_mk, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk]
  rw [Ideal.Quotient.eq]
  have h := x.property hle
  rw [SModEq.sub_mem, smul_top_eq] at h
  have := Jpow_le t m h
  rw [Ideal.mem_comap, map_sub] at this
  rw [← neg_sub, Ideal.neg_mem_iff]
  exact this

noncomputable def Φ : AdicCompletion (J R) (P R) →+* AdicCompletion (Ideal.span {t}) R :=
  AdicCompletion.liftRingHom (Ideal.span {t}) (fam t) (fun hle => fam_compat t hle)

theorem Φ_surj : Function.Surjective (Φ t) := by
  intro y
  obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective (Ideal.span {t}) R y
  have hc : ∀ k, ∃ c : R, c * t ^ k = a.val (k + 1) - a.val k := by
    intro k
    have h := a.property (Nat.le_succ k)
    rw [SModEq.sub_mem, smul_top_eq, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton'] at h
    obtain ⟨c, hc⟩ := h
    exact ⟨-c, by rw [neg_mul, hc, neg_sub]⟩
  choose c hc using hc
  let b : ℕ → P R := fun n =>
    MvPolynomial.C (a.val 0) +
      ∑ k ∈ Finset.range n, MvPolynomial.C (c k) * MvPolynomial.X () ^ k
  have hb : ∀ n, ψ t (b n) = a.val n := by
    intro n
    induction n with
    | zero => simp [b]
    | succ n ih =>
      have : b (n + 1) = b n + MvPolynomial.C (c n) * MvPolynomial.X () ^ n := by
        simp only [b, Finset.sum_range_succ]; ring
      rw [this, map_add, ih]
      simp [hc]
  let bs : AdicCauchySequence (J R) (P R) := AdicCauchySequence.mk (J R) (P R) b (by
    intro n
    rw [SModEq.sub_mem, smul_top_eq]
    have : b n - b (n + 1) = -(MvPolynomial.C (c n) * MvPolynomial.X () ^ n) := by
      simp only [b, Finset.sum_range_succ]; ring
    rw [this, Ideal.neg_mem_iff]
    refine Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow ?_ n)
    exact Ideal.subset_span ⟨(), rfl⟩)
  refine ⟨AdicCompletion.mk (J R) (P R) bs, ?_⟩
  apply AdicCompletion.ext_evalₐ
  intro n
  simp only [Φ, evalₐ_liftRingHom, fam, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, evalₐ_mk, Ideal.quotientMap_mk]
  simp only [bs, AdicCauchySequence.mk_coe, hb]

instance (R : Type) [CommRing R] [IsNoetherianRing R] :
    IsNoetherianRing (AdicCompletion (J R) (P R)) :=
  isNoetherianRing_of_ringEquiv _ (MvPowerSeries.toAdicCompletionAlgEquiv Unit R).toRingEquiv

end OMA.H1Aux

theorem OMA.solution : OMA.R_mo_428599_R1.H1 := by
  intro R _ _ t J _
  haveI : IsNoetherianRing (AdicCompletion (Ideal.span {t}) R) :=
    isNoetherianRing_of_surjective _ _ (OMA.H1Aux.Φ t) (OMA.H1Aux.Φ_surj t)
  exact Module.finitePresentation_of_finite _ _
