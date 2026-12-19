import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R3.H2.R1.H2.R1.H2`

For a number field `K` and a nonzero prime ideal `p : HeightOneSpectrum (𝓞 K)`, the canonical
ring homomorphism `𝓞 K →+* IsLocalRing.ResidueField (p.adicCompletionIntegers K)` has kernel
`p.asIdeal` and is surjective (by density of `K` in `p.adicCompletion K` and approximation of
elements of the localization at `p` modulo `p`). Hence `𝓞 K ⧸ p.asIdeal` is isomorphic to the
residue field of `p.adicCompletionIntegers K`, so their cardinalities both equal `p.asIdeal.absNorm`.
-/

open IsDedekindDomain NumberField
open scoped Topology

private lemma mem_maxIdeal_iff_val_lt_one {K : Type} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) (x : p.adicCompletionIntegers K) :
    x ∈ IsLocalRing.maximalIdeal (p.adicCompletionIntegers K) ↔
      Valued.v (x : p.adicCompletion K) < 1 := by
  have hx_le : Valued.v (x : p.adicCompletion K) ≤ 1 := x.2
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, lt_iff_le_and_ne]
  simp only [hx_le, true_and, ne_eq]
  apply not_congr
  constructor
  · rintro ⟨u, hu⟩
    have hmul : Valued.v ((u : p.adicCompletionIntegers K) : p.adicCompletion K) *
        Valued.v (((u⁻¹ : (p.adicCompletionIntegers K)ˣ) : p.adicCompletionIntegers K) :
          p.adicCompletion K) = 1 := by
      rw [← map_mul]
      have h1 : (((u : p.adicCompletionIntegers K) : p.adicCompletion K) *
          (((u⁻¹ : (p.adicCompletionIntegers K)ˣ) : p.adicCompletionIntegers K) :
            p.adicCompletion K)) = 1 := by
        exact_mod_cast congrArg (fun z : p.adicCompletionIntegers K => (z : p.adicCompletion K))
          (Units.mul_inv u)
      rw [h1, map_one]
    have hle1 : Valued.v ((u : p.adicCompletionIntegers K) : p.adicCompletion K) ≤ 1 := u.1.2
    have hle2 : Valued.v (((u⁻¹ : (p.adicCompletionIntegers K)ˣ) : p.adicCompletionIntegers K) :
        p.adicCompletion K) ≤ 1 := (u⁻¹).1.2
    rw [← hu]
    by_contra hne
    have hlt : Valued.v ((u : p.adicCompletionIntegers K) : p.adicCompletion K) < 1 :=
      lt_of_le_of_ne hle1 hne
    have hprod_lt : Valued.v ((u : p.adicCompletionIntegers K) : p.adicCompletion K) *
        Valued.v (((u⁻¹ : (p.adicCompletionIntegers K)ˣ) : p.adicCompletionIntegers K) :
          p.adicCompletion K) < 1 := by
      calc _ ≤ Valued.v ((u : p.adicCompletionIntegers K) : p.adicCompletion K) * 1 :=
              mul_le_mul_of_nonneg_left hle2 zero_le
        _ = Valued.v ((u : p.adicCompletionIntegers K) : p.adicCompletion K) := mul_one _
        _ < 1 := hlt
    exact (ne_of_lt hprod_lt) hmul
  · intro hv1
    have hx_ne : (x : p.adicCompletion K) ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hv1
      exact zero_ne_one hv1
    have hinv_mem : (x : p.adicCompletion K)⁻¹ ∈ p.adicCompletionIntegers K := by
      change Valued.v (x : p.adicCompletion K)⁻¹ ≤ 1
      rw [map_inv₀, hv1, inv_one]
    let y : p.adicCompletionIntegers K := ⟨(x : p.adicCompletion K)⁻¹, hinv_mem⟩
    refine ⟨⟨x, y, Subtype.ext (mul_inv_cancel₀ hx_ne), Subtype.ext (inv_mul_cancel₀ hx_ne)⟩, rfl⟩

theorem oma_aux_46f0a406bc :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H2_R1.H2 := by
  intro K _ _ p
  let R := p.adicCompletionIntegers K
  have hvalK : ∀ z : K, Valued.v (algebraMap K (p.adicCompletion K) z) = p.valuation K z :=
    fun z => HeightOneSpectrum.valuedAdicCompletion_eq_valuation' p z
  let φ : 𝓞 K →+* IsLocalRing.ResidueField R :=
    (IsLocalRing.residue R).comp (algebraMap (𝓞 K) R)
  have hker : RingHom.ker φ = p.asIdeal := by
    ext r
    simp only [RingHom.mem_ker, φ, RingHom.coe_comp, Function.comp_apply,
      IsLocalRing.residue_eq_zero_iff]
    rw [mem_maxIdeal_iff_val_lt_one]
    have hval : Valued.v ((algebraMap (𝓞 K) R r : p.adicCompletion K)) = p.intValuation r := by
      change Valued.v (algebraMap K (p.adicCompletion K) (algebraMap (𝓞 K) K r)) = p.intValuation r
      rw [hvalK, HeightOneSpectrum.valuation_of_algebraMap]
    rw [hval, HeightOneSpectrum.intValuation_lt_one_iff_mem]
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective q
    have hball_nhds : {z : p.adicCompletion K | Valued.v (z - (x : p.adicCompletion K)) < 1} ∈
        𝓝 (x : p.adicCompletion K) := by
      rw [Valued.mem_nhds]
      refine ⟨1, fun z hz => ?_⟩
      simpa only [Set.mem_ofPred_eq, Units.val_one, Valuation.restrict_lt_iff_lt_embedding,
        map_one] using hz
    have hdense := p.denseRange_algebraMap (K := K)
    obtain ⟨y, hy_ball⟩ :=
      DenseRange.exists_mem_open hdense isOpen_interior
        ⟨(x : p.adicCompletion K), mem_interior_iff_mem_nhds.mpr hball_nhds⟩
    have hy_close : Valued.v (algebraMap K (p.adicCompletion K) y - (x : p.adicCompletion K)) < 1 := by
      have hmem := interior_subset hy_ball
      exact hmem
    have hy_le : p.valuation K y ≤ 1 := by
      rw [← hvalK y]
      have htri : Valued.v (algebraMap K (p.adicCompletion K) y) ≤
          max (Valued.v (algebraMap K (p.adicCompletion K) y - (x : p.adicCompletion K)))
            (Valued.v (x : p.adicCompletion K)) := by
        have h := map_add_le_max Valued.v
          (algebraMap K (p.adicCompletion K) y - (x : p.adicCompletion K)) (x : p.adicCompletion K)
        simpa [sub_add_cancel] using h
      exact htri.trans (max_le hy_close.le x.2)
    obtain ⟨a, b, habK⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer p y hy_le
    have : p.asIdeal.IsMaximal := p.isMaximal
    letI : Field (𝓞 K ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
    have hb_ne : Ideal.Quotient.mk p.asIdeal b.1 ≠ 0 := by
      rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
      exact b.2
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk p.asIdeal b.1)⁻¹
    have hm_mem : 1 - b.1 * c ∈ p.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul, hc,
        mul_inv_cancel₀ hb_ne, sub_self]
    have hdiff_val : p.valuation K (algebraMap (𝓞 K) K (a * c) - y) < 1 := by
      have hdiff_eq : algebraMap (𝓞 K) K (a * c) - y = -(y * algebraMap (𝓞 K) K (1 - b.1 * c)) := by
        rw [map_mul, ← habK, map_sub, map_one, map_mul]
        ring
      rw [hdiff_eq, Valuation.map_neg, map_mul, HeightOneSpectrum.valuation_of_algebraMap]
      have hm_lt : p.intValuation (1 - b.1 * c) < 1 :=
        (HeightOneSpectrum.intValuation_lt_one_iff_mem p _).mpr hm_mem
      calc p.valuation K y * p.intValuation (1 - b.1 * c)
          ≤ 1 * p.intValuation (1 - b.1 * c) := mul_le_mul_of_nonneg_right hy_le zero_le
        _ = p.intValuation (1 - b.1 * c) := one_mul _
        _ < 1 := hm_lt
    refine ⟨a * c, ?_⟩
    have hsub_val : Valued.v ((algebraMap (𝓞 K) R (a * c) - x : R) : p.adicCompletion K) < 1 := by
      have hcoe : ((algebraMap (𝓞 K) R (a * c) - x : R) : p.adicCompletion K) =
          algebraMap K (p.adicCompletion K) (algebraMap (𝓞 K) K (a * c) - y) +
            (algebraMap K (p.adicCompletion K) y - (x : p.adicCompletion K)) := by
        simp only [AddSubgroupClass.coe_sub, map_sub]
        change algebraMap K (p.adicCompletion K) (algebraMap (𝓞 K) K (a * c)) -
            (x : p.adicCompletion K) = _
        ring
      rw [hcoe]
      have htri := map_add_le_max Valued.v
        (algebraMap K (p.adicCompletion K) (algebraMap (𝓞 K) K (a * c) - y))
        (algebraMap K (p.adicCompletion K) y - (x : p.adicCompletion K))
      rw [hvalK] at htri
      exact htri.trans_lt (max_lt hdiff_val hy_close)
    have hsub_max : algebraMap (𝓞 K) R (a * c) - x ∈ IsLocalRing.maximalIdeal R :=
      (mem_maxIdeal_iff_val_lt_one p _).mpr hsub_val
    have hres_zero : IsLocalRing.residue R (algebraMap (𝓞 K) R (a * c) - x) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr hsub_max
    rw [map_sub, sub_eq_zero] at hres_zero
    exact hres_zero
  have hequiv : (𝓞 K ⧸ p.asIdeal) ≃+* IsLocalRing.ResidueField R :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  rw [← Nat.card_congr hequiv.toEquiv]
  rfl

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H2_R1_H2_R1.H1 := by
  dsimp only [OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H2_R1_H2_R1.H1]
  intros
  have aux2 := oma_aux_46f0a406bc
  dsimp only [OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H2_R1.H2] at aux2
  apply aux2
  all_goals assumption
