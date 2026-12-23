import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H2_R1
import Mathlib

/-!
Proof of `WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R3.H2.R1.H2.R1.H2`:
The natural ring homomorphism `𝓞 K →+* IsLocalRing.ResidueField (p.adicCompletionIntegers K)`
is surjective (by density of `K` in `p.adicCompletion K` and `exists_primeCompl_mul_eq_of_integer`)
with kernel `p.asIdeal`, yielding `𝓞 K ⧸ p.asIdeal ≃+* ResidueField (p.adicCompletionIntegers K)`
and hence equal cardinalities.
-/

-- Step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R3.H2.R1.H2.R1.H2
-- Credit: @pankajarm

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped Topology

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H2_R1.H2 := by
  intro K _ _ p
  let O := p.adicCompletionIntegers K
  let κ := IsLocalRing.ResidueField O
  let φ : 𝓞 K →+* κ := (IsLocalRing.residue O).comp (algebraMap (𝓞 K) O)
  have hmem_max : ∀ a : O, a ∈ IsLocalRing.maximalIdeal O ↔ Valued.v (a.1 : p.adicCompletion K) < 1 := by
    intro a
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      adicCompletionIntegers.isUnit_iff_valued_eq_one]
    have hle : Valued.v (a.1 : p.adicCompletion K) ≤ 1 := a.2
    exact ⟨fun hne => lt_of_le_of_ne hle hne, fun hlt => ne_of_lt hlt⟩
  have hker : RingHom.ker φ = p.asIdeal := by
    ext r
    rw [RingHom.mem_ker]
    change IsLocalRing.residue O (algebraMap (𝓞 K) O r) = 0 ↔ r ∈ p.asIdeal
    rw [IsLocalRing.residue_eq_zero_iff, hmem_max,
      algebraMap_adicCompletionIntegers_apply, adicCompletion.valued_coe,
      valuation_of_algebraMap, intValuation_lt_one_iff_mem]
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective y
    let w : (p.valuation K).Completion := z.1.toCompletion
    let U : Set (p.valuation K).Completion := {t | Valued.v (t - w) < (1 : WithZero (Multiplicative ℤ))}
    have hU : U ∈ 𝓝 w := Valued.mem_nhds.mpr ⟨1, fun y hy => by
      rw [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding, Units.val_one, map_one] at hy
      exact hy⟩
    have hcl : w ∈ closure (Set.range ((↑) : WithVal (p.valuation K) → (p.valuation K).Completion)) :=
      UniformSpace.Completion.denseRange_coe w
    obtain ⟨_, htU, x0, rfl⟩ := mem_closure_iff_nhds.mp hcl U hU
    let x : K := WithVal.equiv (p.valuation K) x0
    have hx_coe : (x : p.adicCompletion K).toCompletion = (x0 : (p.valuation K).Completion) := by
      change ((WithVal.equiv (p.valuation K)).symm (WithVal.equiv (p.valuation K) x0) :
        (p.valuation K).Completion) = _
      rw [RingEquiv.symm_apply_apply]
    have hxz : Valued.v ((x : p.adicCompletion K) - z.1) < 1 := by
      have hsub : ((x : p.adicCompletion K) - z.1).toCompletion =
          (x0 : (p.valuation K).Completion) - w := by
        have hadd : (((x : p.adicCompletion K) - z.1) + z.1).toCompletion =
            ((x : p.adicCompletion K) - z.1).toCompletion + z.1.toCompletion :=
          adicCompletion.toCompletion_add K p _ _
        rw [sub_add_cancel, hx_coe] at hadd
        exact eq_sub_of_add_eq hadd.symm
      rw [← adicCompletion.valued_toCompletion, hsub]
      exact htU
    have hx_le : p.valuation K x ≤ 1 := by
      rw [← adicCompletion.valued_coe]
      have hsum : (x : p.adicCompletion K) = ((x : p.adicCompletion K) - z.1) + z.1 := by ring
      rw [hsum]
      exact (Valuation.map_add_le_max' Valued.v _ _).trans (max_le hxz.le z.2)
    obtain ⟨a, d, hxd⟩ := exists_primeCompl_mul_eq_of_integer p x hx_le
    have hd_notMem : (d : 𝓞 K) ∉ p.asIdeal := d.2
    have hsup : Ideal.span {(d : 𝓞 K)} ⊔ p.asIdeal = ⊤ := by
      by_contra hne
      have heq : p.asIdeal = Ideal.span {(d : 𝓞 K)} ⊔ p.asIdeal :=
        p.isMaximal.eq_of_le hne le_sup_right
      have hdmem : (d : 𝓞 K) ∈ Ideal.span {(d : 𝓞 K)} ⊔ p.asIdeal :=
        Ideal.mem_sup_left (Ideal.subset_span rfl)
      exact hd_notMem ((SetLike.ext_iff.mp heq (d : 𝓞 K)).mpr hdmem)
    have h1mem : (1 : 𝓞 K) ∈ Ideal.span {(d : 𝓞 K)} ⊔ p.asIdeal := by rw [hsup]; trivial
    obtain ⟨t, ht, c, hc, htc⟩ := Submodule.mem_sup.mp h1mem
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp ht
    have hdiff_mul : (x - algebraMap (𝓞 K) K (a * u)) * algebraMap (𝓞 K) K d =
        algebraMap (𝓞 K) K (a * c) := by
      calc (x - algebraMap (𝓞 K) K (a * u)) * algebraMap (𝓞 K) K d
          = x * algebraMap (𝓞 K) K d - algebraMap (𝓞 K) K (a * (d * u)) := by
            rw [sub_mul, ← map_mul]
            ring_nf
        _ = algebraMap (𝓞 K) K a - algebraMap (𝓞 K) K (a * (d * u)) := by rw [hxd]
        _ = algebraMap (𝓞 K) K (a * (1 - d * u)) := by rw [← map_sub]; congr 1; ring
        _ = algebraMap (𝓞 K) K (a * c) := by
            congr 2
            have : (d : 𝓞 K) * u + c = 1 := htc
            calc 1 - (d : 𝓞 K) * u = ((d : 𝓞 K) * u + c) - (d : 𝓞 K) * u := by rw [this]
              _ = c := by ring
    have hd_val : p.valuation K (algebraMap (𝓞 K) K d) = 1 := by
      rw [valuation_of_algebraMap, intValuation_eq_one_iff.mpr hd_notMem]
    have hxa_lt : p.valuation K (x - algebraMap (𝓞 K) K (a * u)) < 1 := by
      have h1 : p.valuation K ((x - algebraMap (𝓞 K) K (a * u)) * algebraMap (𝓞 K) K d) =
          p.valuation K (x - algebraMap (𝓞 K) K (a * u)) := by
        rw [map_mul, hd_val, mul_one]
      rw [← h1, hdiff_mul, valuation_of_algebraMap, map_mul]
      have ha_le : p.intValuation a ≤ 1 := intValuation_le_one p a
      have hc_lt : p.intValuation c < 1 := (intValuation_lt_one_iff_mem p c).mpr hc
      calc p.intValuation a * p.intValuation c ≤ 1 * p.intValuation c := by gcongr
        _ = p.intValuation c := one_mul _
        _ < 1 := hc_lt
    have hza_lt : Valued.v ((algebraMap (𝓞 K) O (a * u) - z).1 : p.adicCompletion K) < 1 := by
      have hcoe : ((algebraMap (𝓞 K) O (a * u) - z).1 : p.adicCompletion K) =
          ((algebraMap (𝓞 K) K (a * u) - x : K) : p.adicCompletion K) + ((x : p.adicCompletion K) - z.1) := by
        change (algebraMap (𝓞 K) O (a * u)).1 - z.1 = _
        rw [algebraMap_adicCompletionIntegers_apply]
        have hsub : ((algebraMap (𝓞 K) K (a * u) - x : K) : p.adicCompletion K) =
            ((algebraMap (𝓞 K) K (a * u) : K) : p.adicCompletion K) - (x : p.adicCompletion K) := by
          have := adicCompletion.coe_add (K := K) (v := p) (algebraMap (𝓞 K) K (a * u) - x) x
          rw [sub_add_cancel] at this
          exact eq_sub_of_add_eq this.symm
        rw [hsub]
        ring
      rw [hcoe]
      have hneg : Valued.v (((algebraMap (𝓞 K) K (a * u) - x : K) : p.adicCompletion K)) < 1 := by
        rw [adicCompletion.valued_coe, ← neg_sub, Valuation.map_neg]
        exact hxa_lt
      exact (Valuation.map_add_le_max' Valued.v _ _).trans_lt (max_lt hneg hxz)
    refine ⟨a * u, ?_⟩
    change IsLocalRing.residue O (algebraMap (𝓞 K) O (a * u)) = IsLocalRing.residue O z
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, hmem_max]
    exact hza_lt
  have eQuot : (𝓞 K ⧸ p.asIdeal) ≃+* κ :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  rw [← Nat.card_congr eQuot.toEquiv, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
