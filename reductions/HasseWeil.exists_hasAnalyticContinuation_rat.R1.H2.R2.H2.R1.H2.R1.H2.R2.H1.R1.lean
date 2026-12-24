import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H2_R2
import Mathlib

/-!
# From ideal counting to arithmetic Frobenius lifts

The finite argument follows the architecture of Chris Birkbeck's AINTLIB
Chebotarev development, revision abff531704dcd2ab3c4b1b1a946240b4dacae8e5.
The quantifiers on fields are restricted to universe zero. This suffices
for the finite Galois extensions of ℚ required by the Krull topology.
-/

open IsDedekindDomain NumberField Rat.HeightOneSpectrum
open scoped Classical Topology
namespace HasseKrull

lemma closure_galois : IsGalois ℚ (AlgebraicClosure ℚ) where
  to_isSeparable := (AlgebraicClosure.isAlgebraic ℚ).isSeparable_of_perfectField
  to_normal := by
    have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := ⟨AlgebraicClosure.isAlgClosed ℚ, AlgebraicClosure.isAlgebraic ℚ⟩
    exact IsAlgClosure.normal ℚ (AlgebraicClosure ℚ)

lemma under_eq (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal.under ℤ = Ideal.span {((primesEquiv v).val : ℤ)} := by
  let e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  have he : algebraMap ℤ (𝓞 ℚ) = e.symm.toRingHom := by apply RingHom.ext_int
  change Ideal.comap (algebraMap ℤ (𝓞 ℚ)) v.asIdeal = Ideal.span {(natGenerator v : ℤ)}
  rw [he, span_natGenerator]
  exact Ideal.comap_symm e

lemma card_eq (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card ((𝓞 ℚ) ⧸ v.asIdeal) = (primesEquiv v).val := by
  let e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  let E := Ideal.quotientEquiv v.asIdeal (Ideal.span {(natGenerator v : ℤ)}) e (span_natGenerator v)
  rw [Nat.card_congr E.toEquiv]
  rw [Nat.card_congr (Int.quotientSpanNatEquivZMod (natGenerator v)).toEquiv, Nat.card_zmod]
  rfl

lemma restrict_on (K : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ)) [Normal ℚ K] (σ : Gal((AlgebraicClosure ℚ)/ℚ)) (x : 𝓞 K) :
    algebraMap (𝓞 K) (𝓞 (AlgebraicClosure ℚ)) ((σ.restrictNormal K) • x) =
      σ • (algebraMap (𝓞 K) (𝓞 (AlgebraicClosure ℚ)) x) := by
  apply RingOfIntegers.ext
  exact AlgEquiv.restrictNormal_commutes σ K (x : K)

set_option maxHeartbeats 1000000 in
lemma conditions_eq (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) (p : ℕ) (K : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ)) [Normal ℚ K] :
    {σ : Gal((AlgebraicClosure ℚ)/ℚ) | ∀ x : 𝓞 (AlgebraicClosure ℚ), (x : (AlgebraicClosure ℚ)) ∈ K.toIntermediateField → σ • x - x ^ p ∈ Q} = (AlgEquiv.restrictNormalHom K) ⁻¹'
      {τ : Gal(K/ℚ) | ∀ x : 𝓞 K, τ • x - x ^ p ∈ Q.under (𝓞 K)} := by
  ext σ
  constructor
  · intro h x
    change algebraMap (𝓞 K) (𝓞 (AlgebraicClosure ℚ)) (σ.restrictNormal K • x - x ^ p) ∈ Q
    rw [map_sub, map_pow, restrict_on]
    exact h _ (x : K).property
  · intro h x hx
    let y : K := ⟨(x : (AlgebraicClosure ℚ)), hx⟩
    let z : 𝓞 K := ⟨y, (isIntegral_algebraMap_iff (algebraMap K (AlgebraicClosure ℚ)).injective).mp
      (show IsIntegral ℤ (algebraMap K (AlgebraicClosure ℚ) y) from x.property)⟩
    have hz : algebraMap (𝓞 K) (𝓞 (AlgebraicClosure ℚ)) (σ.restrictNormal K • z - z ^ p) ∈ Q := h z
    rw [map_sub, map_pow, restrict_on] at hz
    exact hz

set_option maxHeartbeats 1000000 in
lemma conditions_closed (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) (p : ℕ) (K : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ)) :
    IsClosed ({σ : Gal((AlgebraicClosure ℚ)/ℚ) | ∀ x : 𝓞 (AlgebraicClosure ℚ), (x : (AlgebraicClosure ℚ)) ∈ K.toIntermediateField → σ • x - x ^ p ∈ Q}) := by
  have : FiniteDimensional ℚ K := K.finiteDimensional
  have : Normal ℚ K := K.isGalois.to_normal
  rw [conditions_eq]
  exact (Set.toFinite _).isClosed.preimage
    (InfiniteGalois.restrictNormalHom_continuous K.toIntermediateField)

set_option maxHeartbeats 1000000 in
lemma conditions_nonempty (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
    [Q.LiesOver v.asIdeal] (K : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ)) : ({σ : Gal((AlgebraicClosure ℚ)/ℚ) | ∀ x : 𝓞 (AlgebraicClosure ℚ), (x : (AlgebraicClosure ℚ)) ∈ K.toIntermediateField → σ • x - x ^ (primesEquiv v).val ∈ Q}).Nonempty := by
  have : IsGalois ℚ K := K.isGalois
  have : FiniteDimensional ℚ K := K.finiteDimensional
  let : NumberField K := NumberField.of_module_finite ℚ K
  let P := Q.under (𝓞 K)
  have : P.IsPrime := inferInstanceAs (Q.under (𝓞 K)).IsPrime
  have : P.LiesOver v.asIdeal := inferInstanceAs ((Q.under (𝓞 K)).LiesOver v.asIdeal)
  have : Finite ((𝓞 K) ⧸ P) :=
    Ideal.finiteQuotientOfFreeOfNeBot P (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P)
  obtain ⟨τ, hτ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 ℚ) Gal(K/ℚ) P
  have : IsGalois ℚ (AlgebraicClosure ℚ) := closure_galois
  obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := K) (AlgebraicClosure ℚ) τ
  rw [conditions_eq]
  refine ⟨σ, ?_⟩
  rw [Set.mem_preimage, hσ]
  intro x
  have h := hτ x
  rw [← P.over_def v.asIdeal, card_eq] at h
  exact h

set_option maxHeartbeats 1000000 in
lemma lift_frobenius (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
    [Q.LiesOver v.asIdeal] :
    ∃ σ : Gal((AlgebraicClosure ℚ)/ℚ), ∀ x : 𝓞 (AlgebraicClosure ℚ), σ • x - x ^ (primesEquiv v).val ∈ Q := by
  have : IsGalois ℚ (AlgebraicClosure ℚ) := closure_galois
  let t := fun K : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ) =>
    {σ : Gal((AlgebraicClosure ℚ)/ℚ) | ∀ x : 𝓞 (AlgebraicClosure ℚ), (x : (AlgebraicClosure ℚ)) ∈ K.toIntermediateField → σ • x - x ^ (primesEquiv v).val ∈ Q}
  have hd : Directed (· ⊇ ·) t := by
    intro K L
    refine ⟨K ⊔ L, ?_, ?_⟩
    · intro σ h x hx
      exact h x ((FiniteGaloisIntermediateField.le_iff K (K ⊔ L)).mp le_sup_left hx)
    · intro σ h x hx
      exact h x ((FiniteGaloisIntermediateField.le_iff L (K ⊔ L)).mp le_sup_right hx)
  obtain ⟨σ,hσ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t
    hd (conditions_nonempty v Q) (fun K => (conditions_closed Q _ K).isCompact)
    (conditions_closed Q _)
  refine ⟨σ, fun x => ?_⟩
  exact (Set.mem_iInter.mp hσ (FiniteGaloisIntermediateField.adjoin ℚ {(x : (AlgebraicClosure ℚ))})) x
    (FiniteGaloisIntermediateField.subset_adjoin ℚ {(x : (AlgebraicClosure ℚ))} (Set.mem_singleton _))

set_option maxHeartbeats 1000000 in
lemma restrict_of_unramified (K : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ)) [IsGalois ℚ K] [NumberField K] (v : HeightOneSpectrum (𝓞 ℚ)) (P : Ideal (𝓞 K))
    [P.IsPrime] [P.LiesOver v.asIdeal] [Algebra.IsUnramifiedAt (𝓞 ℚ) P]
    (τ : Gal(K/ℚ)) (hτ : IsArithFrobAt (𝓞 ℚ) τ P)
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.LiesOver P]
    (σ : Gal((AlgebraicClosure ℚ)/ℚ)) (hσ : ∀ x : 𝓞 (AlgebraicClosure ℚ), σ • x - x ^ (primesEquiv v).val ∈ Q) :
    AlgEquiv.restrictNormalHom K σ = τ := by
  have : FaithfulSMul Gal(K/ℚ) (𝓞 K) := IsGaloisGroup.faithful (𝓞 ℚ)
  have h : IsArithFrobAt (𝓞 ℚ) (AlgEquiv.restrictNormalHom K σ) P := by
    intro x
    change σ.restrictNormal K • x - x ^ Nat.card ((𝓞 ℚ) ⧸ P.under (𝓞 ℚ)) ∈ P
    rw [← P.over_def v.asIdeal, card_eq, Ideal.mem_of_liesOver Q P, map_sub, map_pow, restrict_on]
    exact hσ _
  exact MulSemiringAction.toAlgHom_injective (𝓞 ℚ) (𝓞 K) <|
    AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt h hτ P.primeCompl_le_nonZeroDivisors

set_option maxHeartbeats 1000000 in
theorem bridge (cheb :
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (τ : Gal(L/ℚ)) (B : ℕ), 0 < B →
    ∃ (v : HeightOneSpectrum (𝓞 ℚ)) (P : Ideal (𝓞 L)), ¬ (primesEquiv v).val ∣ B ∧
      ∃ _h : P.IsPrime, P.LiesOver v.asIdeal ∧ Algebra.IsUnramifiedAt (𝓞 ℚ) P ∧ IsArithFrobAt (𝓞 ℚ) τ P) :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H2_R2.H1 := by
  have : IsGalois ℚ (AlgebraicClosure ℚ) := closure_galois
  intro B hB U hU hne
  obtain ⟨g,hg⟩ := hne
  have hnh : (fun a : Gal((AlgebraicClosure ℚ)/ℚ) => g * a) ⁻¹' U ∈ 𝓝 1 :=
    (hU.preimage (continuous_const.mul continuous_id)).mem_nhds (by simpa using hg)
  obtain ⟨K,hK⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois _).mp hnh
  have : IsGalois ℚ K := K.isGalois
  have : FiniteDimensional ℚ K := K.finiteDimensional
  let : NumberField K := NumberField.of_module_finite ℚ K
  obtain ⟨v,P,hv,hP,hPv,hun,hf⟩ := cheb K (g.restrictNormal K) B hB
  obtain ⟨Q,hQ,hQP⟩ := P.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 (AlgebraicClosure ℚ))
    (by rw [RingOfIntegers.ker_algebraMap_eq_bot]; exact bot_le)
  have : Q.LiesOver P := ⟨hQP.symm⟩
  have : Q.LiesOver v.asIdeal := Ideal.LiesOver.trans Q P v.asIdeal
  obtain ⟨σ,hσ⟩ := lift_frobenius v Q
  have he := restrict_of_unramified K v P (g.restrictNormal K) hf Q σ hσ
  refine ⟨v, Q, σ, hv, hQ, ?_, ?_, ?_⟩
  · change Q.LiesOver (Ideal.span {((primesEquiv v).val : ℤ)})
    rw [← under_eq]
    infer_instance
  · intro x y hxy
    have hy : (y : 𝓞 (AlgebraicClosure ℚ)) = σ • (x : 𝓞 (AlgebraicClosure ℚ)) := RingOfIntegers.ext hxy.symm
    exact hy.symm ▸ hσ x
  · have hm : g⁻¹ * σ ∈ K.fixingSubgroup := by
      rw [FiniteGaloisIntermediateField.mem_fixingSubgroup_iff, map_mul, map_inv]
      change _ * (AlgEquiv.restrictNormalHom K σ) = 1
      rw [he]
      exact inv_mul_cancel _
    have h := hK hm
    change g * (g⁻¹ * σ) ∈ U at h
    simpa only [mul_inv_cancel_left] using h

end HasseKrull

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H2_R2_H1_R1
open IsDedekindDomain NumberField Rat.HeightOneSpectrum Filter
open scoped Classical Topology nonZeroDivisors

/-- Uniform effective counting of ideals in realised norm classes. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (c : ℕ) [NeZero c] (S : Subgroup (ZMod c)ˣ),
    (∀ a ∈ S, ∃ I : (Ideal (𝓞 K))⁰,
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c) = (a : ZMod c)) →
    ∃ κ C : ℝ, ∀ a ∈ S, ∀ N : ℕ, 1 ≤ N →
      |(Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N ∧
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c) = (a : ZMod c)} : ℝ) - κ * N| ≤
          C * (N : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹)

/-- From uniform ideal counts to cyclotomic Chebotarev. -/
def H2 : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] (c : ℕ) [NeZero c] (S : Subgroup (ZMod c)ˣ),
    (∀ a ∈ S, ∃ I : (Ideal (𝓞 K))⁰,
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c) = (a : ZMod c)) →
    ∃ κ C : ℝ, ∀ a ∈ S, ∀ N : ℕ, 1 ≤ N →
      |(Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N ∧
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c) = (a : ZMod c)} : ℝ) - κ * N| ≤
          C * (N : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹)) →
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
      [Algebra K L] [IsGalois K L] (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} K L],
    m % 4 ≠ 2 → ∀ σ : Gal(L/K),
    let Z := fun (S : Set (Ideal (𝓞 K))) (s : ℝ) =>
      ∑' p : {p : Ideal (𝓞 K) // p ∈ S ∧ p.IsPrime ∧ p ≠ ⊥}, (Ideal.absNorm p.1 : ℝ) ^ (-s)
    let T := {p : Ideal (𝓞 K) | p.IsPrime ∧ p ≠ ⊥ ∧
      (∀ (P : Ideal (𝓞 L)) (_ : P.IsMaximal), P.LiesOver p → Algebra.IsUnramifiedAt (𝓞 K) P) ∧
      ∃ (P : Ideal (𝓞 L)) (_ : P.IsPrime), P.LiesOver p ∧ IsArithFrobAt (𝓞 K) σ P}
    Tendsto (fun s => Z T s / Z Set.univ s) (𝓝[>] 1) (𝓝 ((Nat.card Gal(L/K) : ℝ)⁻¹))

/-- From cyclotomic Chebotarev to a prescribed finite Frobenius outside B. -/
def H3 : Prop :=
  (∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
      [Algebra K L] [IsGalois K L] (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} K L],
    m % 4 ≠ 2 → ∀ σ : Gal(L/K),
    let Z := fun (S : Set (Ideal (𝓞 K))) (s : ℝ) =>
      ∑' p : {p : Ideal (𝓞 K) // p ∈ S ∧ p.IsPrime ∧ p ≠ ⊥}, (Ideal.absNorm p.1 : ℝ) ^ (-s)
    let T := {p : Ideal (𝓞 K) | p.IsPrime ∧ p ≠ ⊥ ∧
      (∀ (P : Ideal (𝓞 L)) (_ : P.IsMaximal), P.LiesOver p → Algebra.IsUnramifiedAt (𝓞 K) P) ∧
      ∃ (P : Ideal (𝓞 L)) (_ : P.IsPrime), P.LiesOver p ∧ IsArithFrobAt (𝓞 K) σ P}
    Tendsto (fun s => Z T s / Z Set.univ s) (𝓝[>] 1) (𝓝 ((Nat.card Gal(L/K) : ℝ)⁻¹))) →
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (τ : Gal(L/ℚ)) (B : ℕ), 0 < B →
    ∃ (v : HeightOneSpectrum (𝓞 ℚ)) (P : Ideal (𝓞 L)), ¬ (primesEquiv v).val ∣ B ∧
      ∃ _h : P.IsPrime, P.LiesOver v.asIdeal ∧ Algebra.IsUnramifiedAt (𝓞 ℚ) P ∧ IsArithFrobAt (𝓞 ℚ) τ P

/-- Pass from uniform ideal counting to cyclotomic density, obtain a
prescribed finite Frobenius, then lift it in a Krull neighbourhood. -/
theorem main : H1 → H2 → H3 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H2_R2.H1 := by
  intro count cyclotomic transfer
  exact HasseKrull.bridge (transfer (cyclotomic count))

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H2_R2_H1_R1
