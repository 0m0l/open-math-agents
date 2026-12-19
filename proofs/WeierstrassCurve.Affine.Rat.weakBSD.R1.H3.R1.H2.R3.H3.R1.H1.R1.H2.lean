import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H3_R1_H1_R1
import Mathlib

/-! Dedekind cycle types for integral quartics with good reduction at two primes. -/

namespace QuarticFrobenius

open Polynomial FiniteField

/-- The powers of Frobenius fixing a root of an irreducible polynomial over a finite
field are exactly the multiples of the degree, even in an infinite ambient field. -/
theorem root_pow_card_iff {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L]
    {f : K[X]} (hf : Irreducible f) {x : L} (hx : aeval x f = 0) (n : ℕ) :
    x ^ (Fintype.card K ^ n) = x ↔ f.natDegree ∣ n := by
  classical
  let : Fact (Irreducible f) := ⟨hf⟩
  let : Module.Finite K (AdjoinRoot f) := (AdjoinRoot.powerBasis hf.ne_zero).finite
  let : Finite (AdjoinRoot f) := Finite.of_injective _ (AdjoinRoot.powerBasis hf.ne_zero).basis.equivFun.injective
  let e := AdjoinRoot.liftAlgHom f (Algebra.ofId K L) x hx
  have he : e (AdjoinRoot.root f) = x := AdjoinRoot.liftAlgHom_root _ _ _ _
  rw [← AdjoinRoot.powerBasis_dim hf.ne_zero, ← (AdjoinRoot.powerBasis hf.ne_zero).finrank,
    ← orderOf_frobeniusAlgHom K (AdjoinRoot f), orderOf_dvd_iff_pow_eq_one]
  have hpow (a : AdjoinRoot f) : (frobeniusAlgHom K (AdjoinRoot f) ^ n) a =
      a ^ (Fintype.card K ^ n) := by
    rw [AlgHom.coe_pow, coe_frobeniusAlgHom, pow_iterate]
  constructor
  · intro h
    apply AdjoinRoot.algHom_ext
    apply e.injective
    simpa [hpow, he] using h
  · intro h
    have hh := DFunLike.congr_fun h (AdjoinRoot.root f)
    simpa [hpow, he] using congrArg e hh

end QuarticFrobenius

namespace QuarticFrobenius
open NumberField
open scoped NumberField
/-- A Frobenius element at a rational prime, expressed directly on algebraic integers. -/
theorem exists_number_frob (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (p : ℕ) [Fact p.Prime] :
    ∃ (Q : Ideal (𝓞 L)), Q.IsMaximal ∧ Q.LiesOver (Ideal.span {(p : ℤ)}) ∧
    ∃ σ : Gal(L/ℚ), ∀ a : 𝓞 L, Ideal.Quotient.mk Q (galRestrict ℤ ℚ L (𝓞 L) σ a) =
      Ideal.Quotient.mk Q a ^ p := by
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  obtain ⟨Q, hQ, hP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  let := Algebra.isInvariant_of_isGalois' ℤ ℚ L (𝓞 L)
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ ((𝓞 L) ≃ₐ[ℤ] (𝓞 L)) Q
  refine ⟨Q, hQ, hP, (galRestrict ℤ ℚ L (𝓞 L)).symm σ, fun a ↦ ?_⟩
  have hcard : Nat.card (ℤ ⧸ Q.under ℤ) = p := by
    rw [← Q.over_def P]
    exact Int.card_ideal_quot p
  rw [MulEquiv.apply_symm_apply]
  have h := hσ a
  change σ a - a ^ Nat.card (ℤ ⧸ Q.under ℤ) ∈ Q at h
  rw [hcard] at h
  rw [← map_pow, Ideal.Quotient.eq]
  exact h
end QuarticFrobenius

namespace QuarticFrobenius
open Polynomial NumberField
open scoped NumberField
/-- If a monic integral polynomial splits in a number field, it already splits in its ring of integers. -/
theorem splits_ringOfIntegers {L : Type*} [Field L] [NumberField L] {f : ℤ[X]}
    (hm : f.Monic) (hs : (f.map (Int.castRingHom L)).Splits) :
    (f.map (Int.castRingHom (𝓞 L))).Splits := by
  let e := algebraMap (𝓞 L) L
  have he : (f.map (Int.castRingHom (𝓞 L))).map e = f.map (Int.castRingHom L) := by
    rw [map_map]
    congr 1
  apply Splits.of_splits_map_of_injective (FaithfulSMul.algebraMap_injective (𝓞 L) L)
  · rwa [he]
  · intro a ha
    rw [he, mem_roots (hm.map _).ne_zero] at ha
    refine ⟨⟨a, f, hm, ?_⟩, rfl⟩
    simpa [IsRoot, eval_map, aeval_def] using ha

/-- At a prime of separable reduction, reduction bijects the two sets of roots. -/
theorem reduction_root_bijection {A B : Type*} [CommRing A] [IsDomain A]
    [Field B] (π : A →+* B) {g : A[X]} (hs : g.Splits) (h0 : g.map π ≠ 0)
    (hsep : (g.map π).Separable) :
    Set.BijOn π {a | a ∈ g.roots} {b | b ∈ (g.map π).roots} := by
  classical
  rw [hs.roots_map_of_ne_zero h0] at *
  have hn := nodup_roots hsep
  rw [hs.roots_map_of_ne_zero h0] at hn
  refine ⟨fun x hx ↦ Multiset.mem_map_of_mem π hx, ?_, ?_⟩
  · exact Multiset.inj_on_of_nodup_map hn
  · intro b hb
    obtain ⟨x, hx, he⟩ := Multiset.mem_map.mp hb
    exact ⟨x, hx, he⟩
end QuarticFrobenius

namespace QuarticFrobenius
open Polynomial
/-- Clearing the denominators in a root of an integral polynomial preserves the full
root set over a field extension where the leading coefficient stays nonzero. -/
noncomputable def normalizedRootEquiv {K L : Type*} [Field K] [Field L] [Algebra K L]
    (f : K[X]) (hd : 0 < f.natDegree) : f.rootSet L ≃ f.integralNormalization.rootSet L := by
  let c := algebraMap K L f.leadingCoeff
  have hf : f ≠ 0 := by rintro rfl; simp at hd
  have hc : c ≠ 0 := (map_ne_zero (algebraMap K L)).mpr (leadingCoeff_ne_zero.mpr hf)
  have hn := (monic_integralNormalization hf).ne_zero
  have h (x : L) : c * x ∈ f.integralNormalization.rootSet L ↔ x ∈ f.rootSet L := by
    rw [mem_rootSet_of_ne hn, mem_rootSet_of_ne hf, aeval_def, aeval_def,
      integralNormalization_eval₂_leadingCoeff_mul hd]
    exact mul_eq_zero.trans (or_iff_right (pow_ne_zero _ hc))
  refine ⟨fun x ↦ ⟨c*x, (h x).mpr x.2⟩, fun y ↦ ⟨(y:L)/c, (h _).mp ?_⟩, ?_, ?_⟩
  · simpa [mul_div_cancel₀ _ hc, mul_comm c] using y.2
  · intro x
    apply Subtype.ext
    exact mul_div_cancel_left₀ _ hc
  · intro y
    apply Subtype.ext
    change c * ((y : L) / c) = y
    field_simp

theorem normalized_separable_iff {K : Type*} [Field K] (f : K[X]) (hd : 0 < f.natDegree) :
    f.integralNormalization.Separable ↔ f.Separable := by
  have hf : f ≠ 0 := by rintro rfl; simp at hd
  let L := AlgebraicClosure K
  rw [← card_rootSet_eq_natDegree_iff_of_splits (K := L) (monic_integralNormalization hf).ne_zero
    (IsAlgClosed.splits _), ← card_rootSet_eq_natDegree_iff_of_splits (K := L) hf
    (IsAlgClosed.splits _), natDegree_integralNormalization,
    Fintype.card_congr (normalizedRootEquiv (L := L) f hd).symm]
end QuarticFrobenius

namespace QuarticFrobenius
open Polynomial FiniteField

/-- The square of Frobenius fixes exactly the linear root of a linear-times-cubic
polynomial over a finite field. This works in any extension containing the root. -/
theorem cubic_linear_fixed {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L]
    {c : K[X]} (hc : Irreducible c) (hd : c.natDegree = 3) (u : K) {x : L}
    (hx : aeval x ((X - C u) * c) = 0) :
    x ^ (Fintype.card K ^ 2) = x ↔ x = algebraMap K L u := by
  simp only [map_mul, map_sub, aeval_X, aeval_C, mul_eq_zero, sub_eq_zero] at hx
  rcases hx with rfl | hx
  · simp [pow_two, pow_mul, ← map_pow, FiniteField.pow_card]
  · have h := root_pow_card_iff hc hx 2
    rw [hd] at h
    constructor
    · intro hfix
      have := h.mp hfix
      omega
    · rintro rfl
      simp [pow_two, pow_mul, ← map_pow, FiniteField.pow_card]

/-- Every root of a degree-four irreducible has exact Frobenius period four. -/
theorem quartic_period {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L]
    {f : K[X]} (hf : Irreducible f) (hd : f.natDegree = 4) {x : L}
    (hx : aeval x f = 0) (n : ℕ) :
    x ^ (Fintype.card K ^ n) = x ↔ 4 ∣ n := hd ▸ root_pow_card_iff hf hx n
/-- With four roots, absence of fixed points for the square forces a single four-cycle.
The equivalence gives the labels used for the characteristic-zero roots. -/
theorem label_four_cycle (s : Equiv.Perm (Fin 4)) (hs : ∀ i, s (s i) ≠ i) :
    ∃ e : Equiv.Perm (Fin 4), ∀ i, s (e i) = e (i + 1) := by
  decide +revert

/-- A four-cycle and a permutation whose square fixes exactly one point admit the
simultaneous labeling used in the projective torsion argument. -/
theorem simultaneous_labels {A : Type*} [Fintype A] (hA : Fintype.card A = 4)
    (s t : Equiv.Perm A) (hs : ∀ a, s (s a) ≠ a) (ht : ∃! a, t (t a) = a) :
    ∃ (z : Fin 4 ≃ A) (θ : Fin 4 → Fin 4), (∃! i, θ (θ i) = i) ∧
      ∀ i, s (z i) = z (i+1) ∧ t (z i) = z (θ i) := by
  classical
  let e : Fin 4 ≃ A := (Fintype.equivFinOfCardEq hA).symm
  let u := (e.trans s).trans e.symm
  have hu (i : Fin 4) : u (u i) ≠ i := by
    intro hi
    apply hs (e i)
    simpa [u] using congrArg e hi
  obtain ⟨v, hv⟩ := label_four_cycle u hu
  let z := v.trans e
  let θ (i : Fin 4) := z.symm (t (z i))
  refine ⟨z, θ, ?_, fun i ↦ ⟨?_, by simp [θ]⟩⟩
  · obtain ⟨a, ha, huniq⟩ := ht
    refine ⟨z.symm a, by simp [θ, ha], fun i hi ↦ ?_⟩
    apply z.injective
    rw [z.apply_symm_apply]
    apply huniq
    simpa [θ] using congrArg z hi
  · simpa [u, z] using congrArg e (hv i)

end QuarticFrobenius

namespace QuarticFrobenius
open Polynomial FiniteField

/-- Scaling all roots by the leading coefficient preserves Frobenius periods. -/
theorem normalized_fixed_iff {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L]
    {f : K[X]} (hd : 0 < f.natDegree) (x : f.rootSet L) (n : ℕ) :
    let y : L := (normalizedRootEquiv (L := L) f hd x : L)
    y ^ (Fintype.card K ^ n) = y ↔ (x : L) ^ (Fintype.card K ^ n) = x := by
  have hf : f ≠ 0 := by rintro rfl; simp at hd
  have hc := (map_ne_zero (algebraMap K L)).mpr (leadingCoeff_ne_zero.mpr hf)
  have fixed (a : K) : a ^ (Fintype.card K ^ n) = a := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_mul, ih, FiniteField.pow_card]
  change (algebraMap K L f.leadingCoeff * x) ^ _ = _ ↔ _
  rw [mul_pow, ← map_pow, fixed]
  exact mul_right_inj' hc

theorem normalized_quartic_period {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L]
    {f : K[X]} (hf : Irreducible f) (hd : f.natDegree = 4)
    (y : f.integralNormalization.rootSet L) (n : ℕ) :
    (y : L) ^ (Fintype.card K ^ n) = y ↔ 4 ∣ n := by
  have hpos : 0 < f.natDegree := by omega
  obtain ⟨x,rfl⟩ := (normalizedRootEquiv (L := L) f hpos).surjective y
  exact (normalized_fixed_iff hpos x n).trans (quartic_period hf hd (mem_rootSet.mp x.2).2 n)

theorem normalized_cubic_linear {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L]
    {c f : K[X]} (hc : Irreducible c) (hd : c.natDegree = 3) (u : K)
    (h : f = (X - C u) * c) :
    ∃! y : f.integralNormalization.rootSet L, (y : L) ^ (Fintype.card K ^ 2) = y := by
  have hd' : f.natDegree = 4 := by rw [h, natDegree_mul (X_sub_C_ne_zero u) hc.ne_zero, natDegree_X_sub_C, hd]
  have hp : 0 < f.natDegree := by omega
  have hf : f ≠ 0 := by rintro rfl; simp at hp
  let x : f.rootSet L := ⟨algebraMap K L u, (mem_rootSet_of_ne hf).mpr (by simp [h])⟩
  let e := normalizedRootEquiv (L := L) f hp
  have he (b : f.rootSet L) : ((e b : L) ^ (Fintype.card K ^ 2) = e b) ↔ b = x := by
    refine (normalized_fixed_iff hp b 2).trans ?_
    rw [← Subtype.val_inj]
    apply cubic_linear_fixed hc hd u
    simpa [← h] using (mem_rootSet.mp b.2).2
  refine ⟨e x, (he x).mpr rfl, ?_⟩
  intro y hy
  obtain ⟨b,rfl⟩ := e.surjective y
  exact congrArg e ((he b).mp hy)
end QuarticFrobenius

namespace QuarticFrobenius
open Polynomial
/-- Transfer a simultaneous labeling of four roots in a number field to the
absolute Galois group, allowing the number field to be an abstract splitting field. -/
private theorem normal_closure_aux (K : Type*) [Field K] : Normal K (AlgebraicClosure K) := inferInstance

private theorem normal_splitting_aux {K : Type*} [Field K] (g : Polynomial K) : Normal K g.SplittingField := inferInstance

private theorem transport_normal {M : Type*} [Field M] {a b : Algebra ℚ M}
    (h : @Normal ℚ M _ _ a) : @Normal ℚ M _ _ b := by
  cases Subsingleton.elim a b
  exact h

theorem lift_four_roots {L A : Type*} [Field L] [NumberField L] [Fintype A]
    (f : ℚ[X]) (hA : Fintype.card A = 4) (x : A → L) (hi : Function.Injective x)
    (hr : ∀ a, aeval (x a) f = 0) (s t : Gal(L/ℚ)) (u v : Equiv.Perm A)
    (hu : ∀ a, s (x a) = x (u a)) (hv : ∀ a, t (x a) = x (v a))
    (hs : ∀ a, u (u a) ≠ a) (ht : ∃! a, v (v a) = a) :
    ∃ z : Fin 4 → AlgebraicClosure ℚ, Function.Injective z ∧ (∀ i, aeval (z i) f = 0) ∧
      ∃ (s' t' : Field.absoluteGaloisGroup ℚ) (θ : Fin 4 → Fin 4),
        (∃! i, θ (θ i) = i) ∧ ∀ i, s'.toAlgHom (z i) = z (i+1) ∧
          t'.toAlgHom (z i) = z (θ i) := by
  classical
  let F := AlgebraicClosure ℚ
  let : Normal ℚ F := transport_normal (normal_closure_aux ℚ)
  let j : L →ₐ[ℚ] F := IsAlgClosed.lift
  let : Algebra L F := j.toRingHom.toAlgebra
  let : IsScalarTower ℚ L F := IsScalarTower.of_algebraMap_eq' j.comp_algebraMap.symm
  obtain ⟨e, θ, hθ, he⟩ := simultaneous_labels hA u v hs ht
  refine ⟨fun i ↦ j (x (e i)), j.injective.comp (hi.comp e.injective), ?_,
    s.liftNormal F, t.liftNormal F, θ, hθ, ?_⟩
  · intro i
    rw [aeval_algHom_apply, hr, map_zero]
  · intro i
    change s.liftNormal F (algebraMap L F _) = _ ∧ t.liftNormal F (algebraMap L F _) = _
    simp only [AlgEquiv.liftNormal_commutes, hu, hv, (he i).1, (he i).2]
    exact ⟨rfl, rfl⟩
theorem lift_rootSet_cycles {L : Type*} [Field L] [NumberField L] (f : ℚ[X])
    (hA : Fintype.card (f.rootSet L) = 4) (s t : Gal(L/ℚ))
    (hs : ∀ x ∈ f.rootSet L, s (s x) ≠ x)
    (ht : ∃! a : f.rootSet L, t (t (a : L)) = a) :
    ∃ z : Fin 4 → AlgebraicClosure ℚ, Function.Injective z ∧ (∀ i, aeval (z i) f = 0) ∧
      ∃ (s' t' : Field.absoluteGaloisGroup ℚ) (θ : Fin 4 → Fin 4),
        (∃! i, θ (θ i) = i) ∧ ∀ i, s'.toAlgHom (z i) = z (i+1) ∧
          t'.toAlgHom (z i) = z (θ i) := by
  let act (g : Gal(L/ℚ)) := MulAction.toPermHom Gal(L/ℚ) (f.rootSet L) g
  apply lift_four_roots f hA Subtype.val Subtype.val_injective
    (fun a ↦ (mem_rootSet.mp a.2).2) s t (act s) (act t)
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  · intro a he
    exact hs a a.2 (congrArg Subtype.val he)
  · obtain ⟨a, ha, huniq⟩ := ht
    exact ⟨a, Subtype.ext ha, fun b hb ↦ huniq b (congrArg Subtype.val hb)⟩

end QuarticFrobenius

namespace QuarticFrobenius
open Polynomial NumberField
open scoped NumberField
universe u
/-- A single good prime realizes the residue Frobenius on the entire characteristic-zero root set. -/
theorem specialize_roots (L : Type u) [Field L] [NumberField L] [IsGalois ℚ L]
    (f : ℤ[X]) (hm : f.Monic) (hs : (f.map (Int.castRingHom L)).Splits)
    (p : ℕ) [hp : Fact p.Prime] (hsf : (f.map (Int.castRingHom (ZMod p))).Separable) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra (ZMod p) F) (σ : Gal(L/ℚ))
      (e : f.rootSet L ≃ (f.map (Int.castRingHom (ZMod p))).rootSet F),
      ((f.map (Int.castRingHom (ZMod p))).map (algebraMap (ZMod p) F)).Splits ∧
      ∀ a b : f.rootSet L, σ a = (b : L) → (e b : F) = (e a : F)^p := by
  classical
  obtain ⟨Q, hQ, hP, σ, hσ⟩ := exists_number_frob L p
  let := Ideal.Quotient.field Q
  let : CharP (𝓞 L ⧸ Q) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk Q) p, Ideal.Quotient.eq_zero_iff_mem]
    simpa using (Q.mem_of_liesOver (Ideal.span {(p : ℤ)}) p).mp (Ideal.subset_span (by simp)))
  let := ZMod.algebra (𝓞 L ⧸ Q) p
  let j := algebraMap (ZMod p) (𝓞 L ⧸ Q)
  let π := Ideal.Quotient.mk Q
  let g := f.map (Int.castRingHom (𝓞 L))
  have hmap : g.map π = (f.map (Int.castRingHom (ZMod p))).map j := by
    simp only [g, map_map]
    congr 1
    apply RingHom.ext_int
  have hb := reduction_root_bijection π (splits_ringOfIntegers hm hs)
    (((hm.map _).map π).ne_zero) (hmap ▸ hsf.map)
  let O (x : f.rootSet L) : 𝓞 L := ⟨x, f, hm, (mem_rootSet.mp x.2).2⟩
  have castEq : (algebraMap (𝓞 L) L).comp (Int.castRingHom (𝓞 L)) = Int.castRingHom L := RingHom.ext_int _ _
  have hO (x : f.rootSet L) : O x ∈ g.roots := by
    rw [mem_roots (hm.map _).ne_zero]
    rw [IsRoot, eval_map]
    apply (FaithfulSMul.algebraMap_injective (𝓞 L) L)
    rw [map_zero, Polynomial.hom_eval₂, castEq]
    exact (mem_rootSet.mp x.2).2
  let R := (f.map (Int.castRingHom (ZMod p))).rootSet (𝓞 L ⧸ Q)
  have hR (b : 𝓞 L ⧸ Q) : b ∈ (g.map π).roots ↔ b ∈ R := by
    rw [hmap]
    classical
    simp [R, rootSet, aroots, j]
  let red (x : f.rootSet L) : R := ⟨π (O x), (hR _).mp (hb.mapsTo (hO x))⟩
  have hi : Function.Injective red := by
    intro x y he
    have h := hb.injOn (hO x) (hO y) (congrArg Subtype.val he)
    exact Subtype.ext (congrArg (fun a : 𝓞 L ↦ (a : L)) h)
  have sur : Function.Surjective red := by
    intro y
    obtain ⟨a, ha, he⟩ := hb.surjOn ((hR _).mpr y.2)
    have hroot : aeval (a : L) f = 0 := by
      have ha' := (mem_roots (hm.map _).ne_zero).mp ha
      simpa [IsRoot, g, eval_map, Polynomial.hom_eval₂, aeval_def, castEq] using congrArg (algebraMap (𝓞 L) L) ha'
    exact ⟨⟨a, (mem_rootSet_of_ne hm.ne_zero).mpr hroot⟩, Subtype.ext he⟩
  refine ⟨_, _, _, σ, Equiv.ofBijective red ⟨hi,sur⟩, hmap ▸ (splits_ringOfIntegers hm hs).map π, ?_⟩
  intro a b he
  change π (O b) = π (O a)^p
  rw [← hσ]
  apply congrArg π
  apply (FaithfulSMul.algebraMap_injective (𝓞 L) L)
  exact he.symm.trans (algebraMap_galRestrict_apply ℤ σ (O a)).symm
end QuarticFrobenius

namespace QuarticFrobenius
open Polynomial NumberField
universe u
theorem prime_action (L : Type u) [Field L] [NumberField L] [IsGalois ℚ L]
    (f : ℤ[X]) (hf : 0 < f.natDegree)
    (hs : (f.integralNormalization.map (Int.castRingHom L)).Splits)
    (p : ℕ) [Fact p.Prime] (hd : (f.map (Int.castRingHom (ZMod p))).natDegree = f.natDegree)
    (hsep : (f.map (Int.castRingHom (ZMod p))).Separable) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra (ZMod p) F) (σ : Gal(L/ℚ))
      (e : f.integralNormalization.rootSet L ≃ (f.map (Int.castRingHom (ZMod p))).integralNormalization.rootSet F),
      Fintype.card (f.integralNormalization.rootSet L) = f.natDegree ∧
      ∀ a : f.integralNormalization.rootSet L, σ (σ (a:L)) = a ↔
        (e a : F) ^ (Fintype.card (ZMod p) ^ 2) = e a := by
  classical
  have h0 : f ≠ 0 := by rintro rfl; simp at hf
  have hlead := (natDegree_map_eq_iff.mp hd).resolve_right hf.ne'
  have heq := integralNormalization_map (Int.castRingHom (ZMod p)) f hlead
  have hn : (f.integralNormalization.map (Int.castRingHom (ZMod p))).Separable := by
    rw [← heq]
    exact (normalized_separable_iff _ (hd.symm ▸ hf)).mpr hsep
  have H := specialize_roots L _ (monic_integralNormalization h0) hs p hn
  rw [← heq] at H
  obtain ⟨F, _, _, σ, e, hsplit, he⟩ := H
  refine ⟨F, _, _, σ, e, ?_, fun a ↦ ?_⟩
  · rw [Fintype.card_congr e, card_rootSet_eq_natDegree (heq.symm ▸ hn) hsplit, natDegree_integralNormalization, hd]
  let τ := MulAction.toPermHom Gal(L/ℚ) (f.integralNormalization.rootSet L) σ
  have h (a : f.integralNormalization.rootSet L) := he a (τ a) rfl
  have hh := h (τ a)
  rw [h a, ← pow_mul, ← pow_two] at hh
  rw [ZMod.card, ← hh]
  change ((τ (τ a) : f.integralNormalization.rootSet L) : L) = a ↔ _
  exact Subtype.val_inj.trans (e.injective.eq_iff.symm.trans Subtype.val_inj.symm)
end QuarticFrobenius

namespace QuarticFrobenius
open Polynomial NumberField
theorem both_primes (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (f : ℤ[X]) (hd : f.natDegree = 4)
    (hs : (f.integralNormalization.map (Int.castRingHom L)).Splits)
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp : (f.map (Int.castRingHom (ZMod p))).natDegree = 4)
    (hi : Irreducible (f.map (Int.castRingHom (ZMod p))))
    (u : ZMod q) (c : (ZMod q)[X]) (hc : c.natDegree = 3) (hir : Irreducible c)
    (hq : f.map (Int.castRingHom (ZMod q)) = (X - C u) * c) :
    Fintype.card (f.integralNormalization.rootSet L) = 4 ∧
    ∃ s t : Gal(L/ℚ), (∀ a : f.integralNormalization.rootSet L, s (s (a:L)) ≠ a) ∧
      ∃! a : f.integralNormalization.rootSet L, t (t (a:L)) = a := by
  have hpos : 0 < f.natDegree := by omega
  obtain ⟨F, _, _, s, e, hcard, he⟩ := prime_action L f hpos hs p (hp.trans hd.symm)
    (PerfectField.separable_of_irreducible hi)
  have hqd : (f.map (Int.castRingHom (ZMod q))).natDegree = f.natDegree := by
    rw [hq, natDegree_mul (X_sub_C_ne_zero u) hir.ne_zero, natDegree_X_sub_C, hc, hd]
  have hcop : IsCoprime (X - C u) c := by
    apply IsCoprime.symm
    apply (hir.isCoprime_or_dvd _).resolve_right
    intro h
    have hh := natDegree_le_of_dvd h (X_sub_C_ne_zero u)
    rw [natDegree_X_sub_C, hc] at hh
    omega
  have hsep : (f.map (Int.castRingHom (ZMod q))).Separable := by
    rw [hq]
    exact separable_X_sub_C.mul (PerfectField.separable_of_irreducible hir) hcop
  obtain ⟨G, _, _, t, d, _, ht⟩ := prime_action L f hpos hs q hqd hsep
  refine ⟨hcard.trans hd, s,t, ?_, ?_⟩
  · intro a ha
    have h := (normalized_quartic_period hi hp (e a) 2).mp ((he a).mp ha)
    omega
  · obtain ⟨y,hy,hu⟩ := normalized_cubic_linear (L := G) hir hc u hq
    refine ⟨d.symm y, (ht _).mpr (by simpa using hy), fun b hb ↦ d.injective ?_⟩
    rw [d.apply_symm_apply]
    exact hu _ ((ht b).mp hb)
end QuarticFrobenius

namespace QuarticFrobenius
open Polynomial NumberField
theorem quartic_cycle_criterion :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H3_R1_H1_R1.H2 := by
  classical
  intro f p q hd pp pq H
  let : Fact p.Prime := ⟨pp⟩
  let : Fact q.Prime := ⟨pq⟩
  obtain ⟨hp,hi,u,c,hc,hir,hq⟩ := H
  let g := f.integralNormalization.map (Int.castRingHom ℚ)
  let L := g.SplittingField
  let : NumberField L := {}
  let : IsGalois ℚ L := { to_normal := transport_normal (normal_splitting_aux g) }
  have hs : (f.integralNormalization.map (Int.castRingHom L)).Splits := by
    have h : (g.map (algebraMap ℚ L)).Splits := SplittingField.splits g
    change ((f.integralNormalization.map (Int.castRingHom ℚ)).map (algebraMap ℚ L)).Splits at h
    rwa [map_map, RingHom.ext_int ((algebraMap ℚ L).comp (Int.castRingHom ℚ)) (Int.castRingHom L)] at h
  obtain ⟨hcard,s,t,hss,htt⟩ := both_primes L f hd hs p q hp hi u c hc hir hq
  let A := f.integralNormalization.rootSet L
  let k : L := f.leadingCoeff
  have hf : f ≠ 0 := by rintro rfl; simp at hd
  have hk : k ≠ 0 := Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf)
  let x (a : A) : L := a.val / k
  let act (v : Gal(L/ℚ)) := MulAction.toPermHom Gal(L/ℚ) A v
  have he (v : Gal(L/ℚ)) (a : A) : v (x a) = x (act v a) := by
    change v ((a:L) / (f.leadingCoeff : L)) = v a / (f.leadingCoeff : L)
    exact (map_div₀ v (a:L) (f.leadingCoeff : L)).trans (congrArg (fun b : L ↦ v a / b) (map_intCast v f.leadingCoeff))
  apply lift_four_roots _ hcard x (fun a b h ↦ Subtype.ext ((div_left_inj' hk).mp h)) ?_ s t
    (act s) (act t) (he s) (he t) (fun a h ↦ hss a (congrArg Subtype.val h))
  · obtain ⟨a,ha,hu⟩ := htt
    exact ⟨a, Subtype.ext ha, fun b hb ↦ hu b (congrArg Subtype.val hb)⟩
  · intro a
    rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ by rfl, aeval_map_algebraMap]
    have hr := (mem_rootSet.mp a.2).2
    have heq := integralNormalization_eval₂_leadingCoeff_mul (p := f) (by omega) (Int.castRingHom L) (x a)
    have hcancel : (Int.castRingHom L) f.leadingCoeff * x a = a := by change k * ((a:L)/k) = a; rw [mul_comm, div_mul_cancel₀ _ hk]
    rw [hcancel, show eval₂ (Int.castRingHom L) (a:L) f.integralNormalization = 0 from hr] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_left (pow_ne_zero _ hk)
end QuarticFrobenius

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H3_R1_H1_R1.H2 := QuarticFrobenius.quartic_cycle_criterion
