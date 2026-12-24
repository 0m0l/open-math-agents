import OMAReductions.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_ii_R1_H3_R1_H2_R1
import Mathlib

open Polynomial NumberField
open scoped Pointwise

namespace ArtinH2

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
lemma roots_mod (f : ℤ[X]) (hf : f.Monic) (p : ℕ) [Fact p.Prime]
    (hs : (f.map (Int.castRingHom (ZMod p))).Splits)
    (hn : (f.map (Int.castRingHom (ZMod p))).roots.Nodup)
    (P : Ideal (𝓞 K)) [P.IsMaximal] (hp : ((p : ℤ) : 𝓞 K) ∈ P)
    (hL : (f.map (algebraMap ℤ (𝓞 K))).Splits) :
    (∀ α ∈ (f.map (algebraMap ℤ (𝓞 K))).roots, ∃ n : ℤ, α - (n : 𝓞 K) ∈ P) ∧
    (∀ α ∈ (f.map (algebraMap ℤ (𝓞 K))).roots, ∀ β ∈ (f.map (algebraMap ℤ (𝓞 K))).roots,
      α - β ∈ P → α = β) := by
  let F := 𝓞 K ⧸ P
  let π : 𝓞 K →+* F := Ideal.Quotient.mk P
  have hpF : ((p : ℤ) : F) = 0 := by
    have : π ((p : ℤ) : 𝓞 K) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hp
    simpa [π] using this
  have : CharP F p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by exact_mod_cast hpF)
  let ι : ZMod p →+* F := ZMod.castHom (dvd_refl p) F
  have hι : Function.Injective ι := ι.injective
  have hcomp : ι.comp (Int.castRingHom (ZMod p)) = π.comp (algebraMap ℤ (𝓞 K)) :=
    RingHom.ext_int _ _
  have hmapF : (f.map (algebraMap ℤ (𝓞 K))).map π = (f.map (Int.castRingHom (ZMod p))).map ι := by
    rw [Polynomial.map_map, Polynomial.map_map, hcomp]
  have hne : (f.map (algebraMap ℤ (𝓞 K))).map π ≠ 0 :=
    ((hf.map _).map π).ne_zero
  have hr1 := hL.roots_map_of_ne_zero hne
  have hr2 := hs.roots_map_of_ne_zero (hmapF ▸ hne)
  rw [← hmapF, hr1] at hr2
  -- hr2 : (fL.roots.map π) = g.roots.map ι
  have hnd : ((f.map (algebraMap ℤ (𝓞 K))).roots.map π).Nodup := by
    rw [hr2]; exact hn.map hι
  refine ⟨fun α hα => ?_, fun α hα β hβ hαβ => ?_⟩
  · have : π α ∈ (f.map (Int.castRingHom (ZMod p))).roots.map ι := by
      rw [← hr2]; exact Multiset.mem_map_of_mem _ hα
    obtain ⟨r, -, hr⟩ := Multiset.mem_map.mp this
    refine ⟨(r.val : ℤ), ?_⟩
    rw [← Ideal.Quotient.eq]
    change π α = π _
    rw [← hr]
    calc ι r = (ι.comp (Int.castRingHom (ZMod p))) (r.val : ℤ) := by
          rw [RingHom.comp_apply, eq_intCast, Int.cast_natCast, ZMod.natCast_zmod_val]
      _ = (π.comp (algebraMap ℤ (𝓞 K))) (r.val : ℤ) := by rw [hcomp]
      _ = π ((r.val : ℤ) : 𝓞 K) := by rw [RingHom.comp_apply, eq_intCast]
  · apply Multiset.inj_on_of_nodup_map hnd α hα β hβ
    exact Ideal.Quotient.eq.mpr hαβ

lemma root_lift (f : ℤ[X]) (hf : f.Monic) (x : K)
    (hx : x ∈ (f.map (Int.castRingHom ℚ)).rootSet K) :
    ∃ α ∈ (f.map (algebraMap ℤ (𝓞 K))).roots, (α : K) = x := by
  rw [Polynomial.mem_rootSet] at hx
  obtain ⟨-, hx⟩ := hx
  have hx' : aeval x f = 0 := by
    rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from (algebraMap_int_eq ℚ).symm,
      Polynomial.aeval_map_algebraMap] at hx
    exact hx
  have hint : IsIntegral ℤ x := ⟨f, hf, by rwa [← Polynomial.aeval_def]⟩
  let α : 𝓞 K := ⟨x, (mem_integralClosure_iff ℤ K).mpr hint⟩
  refine ⟨α, ?_, rfl⟩
  rw [Polynomial.mem_roots (hf.map _).ne_zero, Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
  have : (algebraMap (𝓞 K) K) (aeval α f) = 0 := by
    rw [← Polynomial.aeval_algebraMap_apply]; exact hx'
  exact (map_eq_zero_iff _ RingOfIntegers.coe_injective).mp this

end ArtinH2

open ArtinH2 in
theorem ArtinH2.main : ∀ (f : ℤ[X]), f.Monic → ∀ (p : ℕ) [Fact p.Prime],
    let g := f.map (Int.castRingHom (ZMod p))
    g.Splits → g.roots.Nodup →
    let K := (f.map (Int.castRingHom ℚ)).SplittingField
    letI : NumberField K := NumberField.of_module_finite ℚ K
    ∃ S : Finset (Ideal (𝓞 K)), S.card = Module.finrank ℚ K ∧
      ∀ I ∈ S, I.IsPrime ∧ Ideal.absNorm I = p := by
  intro f hf p hpf g hs hn K
  letI : NumberField K := NumberField.of_module_finite ℚ K
  have : Normal ℚ K := Normal.of_isSplittingField (p := f.map (Int.castRingHom ℚ))
    (hFEp := Polynomial.IsSplittingField.splittingField _)
  have : IsGalois ℚ K := IsGalois.mk
  have hp : p.Prime := hpf.out
  let G := K ≃ₐ[ℚ] K
  let pI : Ideal ℤ := Ideal.span {(p:ℤ)}
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  haveI hpI : pI.IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr hpZ
  haveI hpM : pI.IsMaximal := by
    exact Ideal.IsPrime.isMaximal hpI (by simpa [pI] using hp.ne_zero)
  obtain ⟨⟨P, hPprime, hPlies⟩⟩ := (inferInstance : Nonempty (pI.primesOver (𝓞 K)))
  haveI : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P pI
  have hpP : ((p : ℤ) : 𝓞 K) ∈ P := by
    have : (p : ℤ) ∈ P.under ℤ := by
      rw [← hPlies.over]; exact Ideal.subset_span rfl
    simpa using this
  have hL : (f.map (algebraMap ℤ (𝓞 K))).Splits := by
    have hK : ((f.map (Int.castRingHom ℚ)).map (algebraMap ℚ K)).Splits :=
      SplittingField.splits _
    have e : (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ K) =
        (f.map (algebraMap ℤ (𝓞 K))).map (algebraMap (𝓞 K) K) := by
      rw [Polynomial.map_map, Polynomial.map_map]; congr 1
    rw [e] at hK
    refine Splits.of_splits_map_of_injective (i := algebraMap (𝓞 K) K)
      RingOfIntegers.coe_injective hK ?_
    intro a ha
    have ha' : a ∈ (f.map (Int.castRingHom ℚ)).rootSet K := by
      rw [Polynomial.rootSet, Polynomial.aroots, e]
      simpa using ha
    obtain ⟨α, -, hα⟩ := root_lift (K := K) f hf a ha'
    exact ⟨α, hα⟩
  obtain ⟨h1, h2⟩ := roots_mod (K := K) f hf p hs hn P hpP hL
  have hstab : MulAction.stabilizer G P = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro σ hσ
    have hσ' : σ • P = P := hσ
    have hfix : ∀ α ∈ (f.map (algebraMap ℤ (𝓞 K))).roots, σ • α = α := by
      intro α hα
      obtain ⟨n, hn⟩ := h1 α hα
      have hσr : σ • α ∈ (f.map (algebraMap ℤ (𝓞 K))).roots := by
        have hα' := hα
        rw [Polynomial.mem_roots (hf.map _).ne_zero, Polynomial.IsRoot,
          Polynomial.eval_map_algebraMap] at hα' ⊢
        have e := Polynomial.aeval_algHom_apply (MulSemiringAction.toAlgHom ℤ (𝓞 K) σ) α f
        rw [hα', map_zero] at e
        exact e
      apply h2 _ hσr _ hα
      have e1 : σ • (α - (n : 𝓞 K)) ∈ P := by
        rw [← hσ']; exact Ideal.smul_mem_pointwise_smul _ _ _ hn
      have e2 : σ • (α - (n : 𝓞 K)) = σ • α - n := by
        rw [smul_sub]
        congr 1
        exact map_intCast (MulSemiringAction.toRingHom G (𝓞 K) σ) n
      rw [e2] at e1
      have := P.sub_mem e1 hn
      simpa using this
    apply AlgEquiv.ext
    intro x
    have key := AlgHom.ext_of_adjoin_eq_top
      (SplittingField.adjoin_rootSet (f.map (Int.castRingHom ℚ)))
      (φ₁ := (σ : K →ₐ[ℚ] K)) (φ₂ := AlgHom.id ℚ K) (by
        intro y hy
        obtain ⟨α, hα, rfl⟩ := root_lift (K := K) f hf y hy
        have := congrArg (fun z : 𝓞 K => (z : K)) (hfix α hα)
        exact this)
    exact DFunLike.congr_fun key x
  have hcardG : Nat.card G = Module.finrank ℚ K := IsGalois.card_aut_eq_finrank ℚ K
  have horb := Algebra.IsInvariant.orbit_eq_primesOver ℤ (𝓞 K) G pI P
  have hidx := MulAction.index_stabilizer G P
  rw [hstab, Subgroup.index_bot, horb] at hidx
  have hnc : (pI.primesOver (𝓞 K)).ncard = Module.finrank ℚ K := by
    rw [← hcardG, hidx]
  have hfund := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn pI (𝓞 K) G
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hef : Ideal.ramificationIdxIn pI (𝓞 K) * Ideal.inertiaDegIn pI (𝓞 K) = 1 := by
    rw [hnc, ← hcardG] at hfund
    have : 0 < Nat.card G := hcardG ▸ hpos
    exact (Nat.mul_eq_left this.ne').mp hfund
  have hf1 : Ideal.inertiaDegIn pI (𝓞 K) = 1 := Nat.eq_one_of_mul_eq_one_left hef
  have hfin : (pI.primesOver (𝓞 K)).Finite := Set.finite_of_ncard_ne_zero (by omega)
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ hfin, hnc]
  · intro I hI
    rw [Set.Finite.mem_toFinset] at hI
    obtain ⟨hIp, hIl⟩ := hI
    refine ⟨hIp, ?_⟩
    haveI : I.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal I pI
    rw [Ideal.absNorm_eq_pow_inertiaDeg' I hp, Ideal.inertiaDeg'_eq_inertiaDeg,
      ← Ideal.inertiaDegIn_eq_inertiaDeg pI I G, hf1, pow_one]

theorem OMA.solution :
    OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_ii_R1_H3_R1_H2_R1.H2 :=
  ArtinH2.main
