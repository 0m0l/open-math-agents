import OMAStatements.S_mo_43826
import Mathlib

namespace Mo43826Proof

open Polynomial PowerSeries

private lemma zmod2_monic_of_ne_zero {f : Polynomial (ZMod 2)} (hf : f ≠ 0) : f.Monic := by
  rw [Polynomial.Monic]
  have hlc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  generalize h : f.leadingCoeff = c at hlc ⊢
  fin_cases c
  · exact absurd rfl hlc
  · rfl

private lemma poly_prod_derivative {ι : Type*} [DecidableEq ι] {E : Type*} [CommRing E]
    (s : Finset ι) (g : ι → Polynomial E) :
    Polynomial.derivative (∏ i ∈ s, g i) =
      ∑ i ∈ s, Polynomial.derivative (g i) * ∏ j ∈ s.erase i, g j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, ih, Finset.sum_insert ha,
        Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hne : i ≠ a := ne_of_mem_of_not_mem hi ha
    rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (by simp [ha])]
    ring

private lemma poly_reverse_prod_linear {ι : Type*} [DecidableEq ι] {E : Type*} [CommRing E]
    [IsDomain E] (s : Finset ι) (β : ι → E) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (β i))).reverse =
      ∏ i ∈ s, (1 - Polynomial.C (β i) * Polynomial.X) := by
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.reverse]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hrev_mul :
        ((Polynomial.X - Polynomial.C (β a)) * ∏ i ∈ s, (Polynomial.X - Polynomial.C (β i))).reverse =
          (Polynomial.X - Polynomial.C (β a)).reverse *
            (∏ i ∈ s, (Polynomial.X - Polynomial.C (β i))).reverse :=
      Polynomial.reverse_mul_of_domain _ _
    rw [hrev_mul, ih]
    congr 1
    ext k
    have hdeg : (Polynomial.X - Polynomial.C (β a)).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C (β a)
    rw [Polynomial.coeff_reverse, hdeg]
    cases k with
    | zero => simp [Polynomial.coeff_X, Polynomial.coeff_C]
    | succ m =>
      cases m with
      | zero => simp [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one]
      | succ r =>
        have hgt : 1 < r + 2 := by omega
        rw [Polynomial.revAt_eq_self_of_lt hgt]
        simp [Polynomial.coeff_X, Polynomial.coeff_one]

private lemma geom_mul_one_sub {E : Type*} [CommRing E] (β : E) :
    PowerSeries.mk (fun i => β ^ i) * (1 - PowerSeries.C β * PowerSeries.X) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub]
  cases n with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ k =>
    have hcomm : PowerSeries.mk (fun i => β ^ i) * (PowerSeries.C β * PowerSeries.X) =
        PowerSeries.C β * (PowerSeries.X * PowerSeries.mk (fun i => β ^ i)) := by ring
    have h1 : PowerSeries.coeff (k + 1) (PowerSeries.mk (fun i => β ^ i) * (PowerSeries.C β * PowerSeries.X)) =
        β ^ (k + 1) := by
      rw [hcomm, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
      ring
    rw [PowerSeries.coeff_mk, h1, PowerSeries.coeff_one]
    simp

private lemma powerSeries_coeff_mul_eq_of_eq_lt {R : Type*} [CommRing R] {N : ℕ}
    {P₁ P₂ Q₁ Q₂ : PowerSeries R}
    (hP : ∀ k < N, PowerSeries.coeff k P₁ = PowerSeries.coeff k P₂)
    (hQ : ∀ k < N, PowerSeries.coeff k Q₁ = PowerSeries.coeff k Q₂) :
    ∀ k < N, PowerSeries.coeff k (P₁ * Q₁) = PowerSeries.coeff k (P₂ * Q₂) := by
  intro k hk
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hsum : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hP p.1 (by omega), hQ p.2 (by omega)]

private lemma powerSeries_coeff_inv_eq_of_eq_lt {K : Type*} [Field K] {N : ℕ}
    {U₁ U₂ : PowerSeries K}
    (hU1 : PowerSeries.constantCoeff U₁ = 1) (hU2 : PowerSeries.constantCoeff U₂ = 1)
    (hU : ∀ k < N, PowerSeries.coeff k U₁ = PowerSeries.coeff k U₂) :
    ∀ k < N, PowerSeries.coeff k U₁⁻¹ = PowerSeries.coeff k U₂⁻¹ := by
  have hmul1 : U₁ * U₁⁻¹ = 1 := PowerSeries.mul_inv_cancel U₁ (by rw [hU1]; exact one_ne_zero)
  have hmul2 : U₂ * U₂⁻¹ = 1 := PowerSeries.mul_inv_cancel U₂ (by rw [hU2]; exact one_ne_zero)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hcoeff1 := congr_arg (PowerSeries.coeff k) hmul1
    have hcoeff2 := congr_arg (PowerSeries.coeff k) hmul2
    have heq : PowerSeries.coeff k (U₁ * U₁⁻¹) = PowerSeries.coeff k (U₂ * U₂⁻¹) := by
      rw [hcoeff1, hcoeff2]
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at heq
    have hmem : (0, k) ∈ Finset.HasAntidiagonal.antidiagonal k := by simp
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem] at heq
    have hrest : ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal k).erase (0, k),
          PowerSeries.coeff x.1 U₁ * PowerSeries.coeff x.2 U₁⁻¹ =
        ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal k).erase (0, k),
          PowerSeries.coeff x.1 U₂ * PowerSeries.coeff x.2 U₂⁻¹ := by
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have hne : x ≠ (0, k) := (Finset.mem_erase.mp hx).1
      have hsum : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
      have hx1 : x.1 < N := by omega
      have hx2 : x.2 < k := by
        by_contra h
        have hx2ge : k ≤ x.2 := Nat.le_of_not_lt h
        have hx1zero : x.1 = 0 := by omega
        have hx2eq : x.2 = k := by omega
        exact hne (Prod.ext hx1zero hx2eq)
      rw [hU x.1 hx1, ih x.2 hx2 (lt_trans hx2 hk)]
    rw [hrest] at heq
    have h0 := add_right_cancel heq
    simp only [PowerSeries.coeff_zero_eq_constantCoeff, hU1, hU2, one_mul] at h0
    exact h0

private lemma trace_pow_eq_series_coeff (f : Polynomial (ZMod 2)) (hf : Irreducible f) :
    PowerSeries.mk (fun i => Algebra.trace (ZMod 2) (AdjoinRoot f) (AdjoinRoot.root f ^ i)) =
      PowerSeries.C (f.natDegree : ZMod 2) -
        PowerSeries.X * (f.reverse.derivative : PowerSeries (ZMod 2)) *
          (f.reverse : PowerSeries (ZMod 2))⁻¹ := by
  classical
  have : Fact (Irreducible f) := ⟨hf⟩
  have hmonic : f.Monic := zmod2_monic_of_ne_zero hf.ne_zero
  let pb : PowerBasis (ZMod 2) (AdjoinRoot f) := AdjoinRoot.powerBasis hf.ne_zero
  have : FiniteDimensional (ZMod 2) (AdjoinRoot f) := Module.Finite.of_basis pb.basis
  let E := AlgebraicClosure (ZMod 2)
  let ι : ZMod 2 →+* E := algebraMap (ZMod 2) E
  have hR_const : PowerSeries.constantCoeff (f.reverse : PowerSeries (ZMod 2)) = 1 := by
    rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_reverse, hmonic.leadingCoeff]
  have hR_unit : (f.reverse : PowerSeries (ZMod 2)) * (f.reverse : PowerSeries (ZMod 2))⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [hR_const]; exact one_ne_zero)
  suffices hmul :
      PowerSeries.mk (fun i => Algebra.trace (ZMod 2) (AdjoinRoot f) (AdjoinRoot.root f ^ i)) *
        (f.reverse : PowerSeries (ZMod 2)) =
      PowerSeries.C (f.natDegree : ZMod 2) * (f.reverse : PowerSeries (ZMod 2)) -
        PowerSeries.X * (f.reverse.derivative : PowerSeries (ZMod 2)) by
    have h1 := congr_arg (· * (f.reverse : PowerSeries (ZMod 2))⁻¹) hmul
    simp only [mul_assoc, hR_unit, mul_one, sub_mul] at h1
    rw [← mul_assoc] at h1
    exact h1
  have hinj : Function.Injective (PowerSeries.map ι) := PowerSeries.map_injective ι ι.injective
  apply hinj
  have hminpoly : minpoly (ZMod 2) (AdjoinRoot.root f) = f := by
    have h1 := AdjoinRoot.minpoly_root hf.ne_zero
    rw [hmonic.leadingCoeff, inv_one, map_one, mul_one] at h1
    exact h1
  have hpb_gen : pb.gen = AdjoinRoot.root f := AdjoinRoot.powerBasis_gen hf.ne_zero
  have hsep : f.Separable := PerfectField.separable_iff_squarefree.mpr hf.squarefree
  have hsepE : (f.map ι).Separable := hsep.map
  have hnodup : (f.map ι).roots.Nodup := Polynomial.nodup_roots hsepE
  have hsplits : (f.map ι).Splits := IsAlgClosed.splits _
  have hmonicE : (f.map ι).Monic := hmonic.map ι
  have hcard_roots : (f.map ι).roots.card = f.natDegree := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsplits, hmonic.natDegree_map ι]
  let e : (AdjoinRoot f →ₐ[ZMod 2] E) ≃ {x : E // x ∈ (f.map ι).roots} :=
    (pb.liftEquiv').trans
      (Equiv.subtypeEquivRight (fun x => by rw [hpb_gen, hminpoly, Polynomial.aroots_def]))
  have he_apply : ∀ σ : AdjoinRoot f →ₐ[ZMod 2] E, (e σ : E) = σ (AdjoinRoot.root f) := fun σ => by
    simp [e, hpb_gen, PowerBasis.liftEquiv']
  have hcard_emb : Fintype.card (AdjoinRoot f →ₐ[ZMod 2] E) = f.natDegree := by
    rw [Fintype.card_congr e]
    have h1 : Fintype.card {x : E // x ∈ (f.map ι).roots} = (f.map ι).roots.toFinset.card := by
      rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun x => Multiset.mem_toFinset.symm)),
          Fintype.card_coe]
    rw [h1, Multiset.toFinset_card_of_nodup hnodup, hcard_roots]
  have hf_prod : f.map ι =
      ∏ σ : AdjoinRoot f →ₐ[ZMod 2] E, (Polynomial.X - Polynomial.C (σ (AdjoinRoot.root f))) := by
    have hprod_roots := Polynomial.Splits.eq_prod_roots_of_monic hsplits hmonicE
    rw [hprod_roots]
    have hfinset : (f.map ι).roots = ((f.map ι).roots.toFinset).val := by
      rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
    conv_lhs => rw [hfinset]
    change ∏ x ∈ (f.map ι).roots.toFinset, (Polynomial.X - Polynomial.C x) = _
    symm
    refine Finset.prod_bij (fun σ _ => σ (AdjoinRoot.root f)) ?_ ?_ ?_ ?_
    · intro σ _
      rw [Multiset.mem_toFinset]
      have := (e σ).2
      rwa [he_apply] at this
    · intro σ₁ _ σ₂ _ h
      apply e.injective
      apply Subtype.ext
      rw [he_apply, he_apply]
      exact h
    · intro x hx
      rw [Multiset.mem_toFinset] at hx
      refine ⟨e.symm ⟨x, hx⟩, Finset.mem_univ _, ?_⟩
      have h1 := he_apply (e.symm ⟨x, hx⟩)
      simp at h1
      exact h1.symm
    · intro σ _
      rfl
  have hrev_map : f.reverse.map ι = (f.map ι).reverse := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_reverse, Polynomial.coeff_reverse,
        hmonic.natDegree_map ι, Polynomial.coeff_map]
  have hrev_prod : f.reverse.map ι =
      ∏ σ : AdjoinRoot f →ₐ[ZMod 2] E, (1 - Polynomial.C (σ (AdjoinRoot.root f)) * Polynomial.X) := by
    rw [hrev_map, hf_prod, poly_reverse_prod_linear]
  have hS_map : PowerSeries.map ι
        (PowerSeries.mk (fun i => Algebra.trace (ZMod 2) (AdjoinRoot f) (AdjoinRoot.root f ^ i))) =
      ∑ σ : AdjoinRoot f →ₐ[ZMod 2] E, PowerSeries.mk (fun i => (σ (AdjoinRoot.root f)) ^ i) := by
    ext i
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, map_sum]
    have htr := trace_eq_sum_embeddings (K := ZMod 2) E (x := AdjoinRoot.root f ^ i)
    rw [htr]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [PowerSeries.coeff_mk, map_pow]
  have hcoe_hom : ∀ p : Polynomial E, (p : PowerSeries E) = Polynomial.coeToPowerSeries.ringHom p :=
    fun _ => rfl
  have hR_map : PowerSeries.map ι (f.reverse : PowerSeries (ZMod 2)) =
      ∏ σ : AdjoinRoot f →ₐ[ZMod 2] E, (1 - PowerSeries.C (σ (AdjoinRoot.root f)) * PowerSeries.X) := by
    have h1 : PowerSeries.map ι (f.reverse : PowerSeries (ZMod 2)) =
        ((f.reverse.map ι : Polynomial E) : PowerSeries E) := by
      ext k; simp
    rw [h1, hrev_prod, hcoe_hom, map_prod]
    refine Finset.prod_congr rfl (fun σ _ => ?_)
    simp
  have hR'_map : PowerSeries.map ι (f.reverse.derivative : PowerSeries (ZMod 2)) =
      ∑ σ : AdjoinRoot f →ₐ[ZMod 2] E,
        (-PowerSeries.C (σ (AdjoinRoot.root f))) *
          ∏ τ ∈ Finset.univ.erase σ, (1 - PowerSeries.C (τ (AdjoinRoot.root f)) * PowerSeries.X) := by
    have h1 : PowerSeries.map ι (f.reverse.derivative : PowerSeries (ZMod 2)) =
        (((f.reverse.map ι).derivative : Polynomial E) : PowerSeries E) := by
      ext k
      simp [Polynomial.coeff_derivative]
    rw [h1, hrev_prod, poly_prod_derivative, hcoe_hom, map_sum]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    have hderiv_lin : Polynomial.derivative (1 - Polynomial.C (σ (AdjoinRoot.root f)) * Polynomial.X) =
        -Polynomial.C (σ (AdjoinRoot.root f)) := by
      simp [Polynomial.derivative_sub, Polynomial.derivative_mul]
    rw [hderiv_lin, map_mul, map_neg, map_prod]
    congr 1
    · simp
    · refine Finset.prod_congr rfl (fun τ _ => by simp)
  rw [map_mul, map_sub, map_mul, map_mul, PowerSeries.map_C, PowerSeries.map_X,
      hS_map, hR_map, hR'_map]
  have hd_cast : ι (f.natDegree : ZMod 2) = (Fintype.card (AdjoinRoot f →ₐ[ZMod 2] E) : E) := by
    rw [hcard_emb, map_natCast]
  rw [hd_cast]
  have hLHS :
      (∑ σ : AdjoinRoot f →ₐ[ZMod 2] E, PowerSeries.mk (fun i => (σ (AdjoinRoot.root f)) ^ i)) *
        (∏ τ : AdjoinRoot f →ₐ[ZMod 2] E, (1 - PowerSeries.C (τ (AdjoinRoot.root f)) * PowerSeries.X)) =
      ∑ σ : AdjoinRoot f →ₐ[ZMod 2] E,
        ∏ τ ∈ Finset.univ.erase σ, (1 - PowerSeries.C (τ (AdjoinRoot.root f)) * PowerSeries.X) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ σ), ← mul_assoc,
        geom_mul_one_sub, one_mul]
  have hRHS :
      PowerSeries.C (Fintype.card (AdjoinRoot f →ₐ[ZMod 2] E) : E) *
        (∏ τ : AdjoinRoot f →ₐ[ZMod 2] E, (1 - PowerSeries.C (τ (AdjoinRoot.root f)) * PowerSeries.X)) -
      PowerSeries.X *
        (∑ σ : AdjoinRoot f →ₐ[ZMod 2] E,
          (-PowerSeries.C (σ (AdjoinRoot.root f))) *
            ∏ τ ∈ Finset.univ.erase σ, (1 - PowerSeries.C (τ (AdjoinRoot.root f)) * PowerSeries.X)) =
      ∑ σ : AdjoinRoot f →ₐ[ZMod 2] E,
        ∏ τ ∈ Finset.univ.erase σ, (1 - PowerSeries.C (τ (AdjoinRoot.root f)) * PowerSeries.X) := by
    have hcard_sum :
        PowerSeries.C (Fintype.card (AdjoinRoot f →ₐ[ZMod 2] E) : E) *
          (∏ τ : AdjoinRoot f →ₐ[ZMod 2] E, (1 - PowerSeries.C (τ (AdjoinRoot.root f)) * PowerSeries.X)) =
        ∑ σ : AdjoinRoot f →ₐ[ZMod 2] E,
          (1 - PowerSeries.C (σ (AdjoinRoot.root f)) * PowerSeries.X) *
            ∏ τ ∈ Finset.univ.erase σ, (1 - PowerSeries.C (τ (AdjoinRoot.root f)) * PowerSeries.X) := by
      have hconst : ∑ _σ : AdjoinRoot f →ₐ[ZMod 2] E,
            (∏ τ : AdjoinRoot f →ₐ[ZMod 2] E, (1 - PowerSeries.C (τ (AdjoinRoot.root f)) * PowerSeries.X)) =
          PowerSeries.C (Fintype.card (AdjoinRoot f →ₐ[ZMod 2] E) : E) *
            (∏ τ : AdjoinRoot f →ₐ[ZMod 2] E, (1 - PowerSeries.C (τ (AdjoinRoot.root f)) * PowerSeries.X)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, map_natCast]
      rw [← hconst]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ σ)).symm
    rw [hcard_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    ring
  rw [hLHS, hRHS]

end Mo43826Proof

theorem OMA.solution : type_of% @OMA.S_mo_43826.main := by
  intro a f hf
  have hmonic : f.Monic := Mo43826Proof.zmod2_monic_of_ne_zero hf.ne_zero
  have ha_eq : AdjoinRoot.mk f a =
      ∑ i ∈ Finset.range (a.natDegree + 1), a.coeff i • (AdjoinRoot.root f) ^ i := by
    conv_lhs => rw [Polynomial.as_sum_range a]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
        Algebra.smul_def]
    rfl
  rw [ha_eq, map_sum]
  unfold OMA.S_mo_43826.traceFromReciprocal
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [LinearMap.map_smul, smul_eq_mul]
  congr 1
  have hi_lt : i < a.natDegree + 1 := Finset.mem_range.mp hi
  set N := a.natDegree + 1
  set R : PowerSeries (ZMod 2) := (f.reverse : PowerSeries (ZMod 2))
  set r : Polynomial (ZMod 2) := PowerSeries.trunc N R
  have hr_coeff : ∀ k < N, PowerSeries.coeff k (r : PowerSeries (ZMod 2)) = PowerSeries.coeff k R := by
    intro k hk
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    simp [hk]
  have hR_const : PowerSeries.constantCoeff R = 1 := by
    rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_reverse, hmonic.leadingCoeff]
  have hr_const : PowerSeries.constantCoeff (r : PowerSeries (ZMod 2)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, hr_coeff 0 (Nat.zero_lt_succ _),
        PowerSeries.coeff_zero_eq_constantCoeff, hR_const]
  have hinv_eq : ∀ k < N, PowerSeries.coeff k (r : PowerSeries (ZMod 2))⁻¹ = PowerSeries.coeff k R⁻¹ :=
    Mo43826Proof.powerSeries_coeff_inv_eq_of_eq_lt hr_const hR_const hr_coeff
  have hderiv_eq : ∀ k < N,
      PowerSeries.coeff k (PowerSeries.X * (r.derivative : PowerSeries (ZMod 2))) =
      PowerSeries.coeff k (PowerSeries.X * (f.reverse.derivative : PowerSeries (ZMod 2))) := by
    intro k hk
    cases k with
    | zero => simp
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
          Polynomial.coeff_coe, Polynomial.coeff_coe,
          Polynomial.coeff_derivative, Polynomial.coeff_derivative]
      have hm : m + 1 < N := hk
      have h1 := hr_coeff (m + 1) hm
      rw [Polynomial.coeff_coe, Polynomial.coeff_coe] at h1
      rw [h1]
  have hprod_eq := Mo43826Proof.powerSeries_coeff_mul_eq_of_eq_lt hderiv_eq hinv_eq i hi_lt
  have hseries_eq :
      PowerSeries.coeff i
        (PowerSeries.C (f.natDegree : ZMod 2) -
          PowerSeries.X * (r.derivative : PowerSeries (ZMod 2)) * (r : PowerSeries (ZMod 2))⁻¹) =
      PowerSeries.coeff i
        (PowerSeries.C (f.natDegree : ZMod 2) -
          PowerSeries.X * (f.reverse.derivative : PowerSeries (ZMod 2)) * R⁻¹) := by
    rw [map_sub, map_sub, hprod_eq]
  rw [hseries_eq, ← Mo43826Proof.trace_pow_eq_series_coeff f hf, PowerSeries.coeff_mk]
