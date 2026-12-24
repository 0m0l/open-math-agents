import OMAStatements.S_mo_375948
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic

open OMA.S_mo_375948
open Polynomial PrimeSpectrum
open scoped TensorProduct

namespace OMA.P_mo_375948

lemma map_univ {R S : Type} [CommRing R] [CommRing S] {n : ℕ}
    (f : MvPolynomial (Fin n) R →+* S) :
    (univSpecPoly R n).map f = evalSpecPoly (fun i => f (MvPolynomial.X i)) := by
  simp [univSpecPoly, evalSpecPoly, Polynomial.map_sum]

lemma coeff_eval {S : Type} [CommRing S] {n : ℕ} (s : Fin n → S) (j : ℕ) :
    (evalSpecPoly s).coeff j = if h : j < n then s ⟨j, h⟩ else if j = n then 1 else 0 := by
  classical
  simp only [evalSpecPoly, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul,
    mul_ite, mul_one, mul_zero]
  by_cases h : j < n
  · rw [Finset.sum_eq_single ⟨j, h⟩]
    · simp [h, h.ne]
    · intro b _ hb
      have : (b : ℕ) ≠ j := fun e => hb (Fin.ext e)
      simp [this, Ne.symm this]
    · simp
  · have hs : ∑ i : Fin n, (if j = (i : ℕ) then s i else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have : j ≠ (i : ℕ) := fun e => h (e ▸ i.isLt)
      simp [this]
    simp [h, hs]

lemma eval_coeffs {S : Type} [CommRing S] {p : Polynomial S} (hp : p.Monic)
    {n : ℕ} (hn : p.natDegree = n) :
    evalSpecPoly (fun i : Fin n => p.coeff i) = p := by
  ext j
  rw [coeff_eval]
  split_ifs with hj hj'
  · rfl
  · simpa [hj', ← hn, coeff_natDegree] using hp.symm
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

lemma factor_data (R : Type) [CommRing R] {a b n : ℕ} (h : a + b = n) :
    (factorRingHomEq R h).IsIntegral ∧
      (univSpecPoly R n).map (factorRingHomEq R h) =
        leftFactorPoly R a b * rightFactorPoly R a b := by
  let f := MvPolynomial.universalFactorizationMap R n a b h.symm
  let e := (MvPolynomial.tensorEquivSum R (Fin a) (Fin b) R).toAlgHom
  have hm : (univSpecPoly R n).map (e.comp f).toRingHom =
      leftFactorPoly R a b * rightFactorPoly R a b := by
    rw [show (e.comp f).toRingHom = e.toRingHom.comp f.toRingHom from rfl, ← Polynomial.map_map]
    change ((freeMonic R n).map f.toRingHom).map e.toRingHom = _
    have hf := MvPolynomial.universalFactorizationMap_freeMonic R n a b h.symm
    change (freeMonic R n).map f.toRingHom = _ at hf
    rw [hf, Polynomial.map_mul]
    simp [freeMonic, leftFactorPoly, rightFactorPoly, Polynomial.map_sum, e,
      Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.includeRight_apply]
  have he : factorRingHomEq R h = (e.comp f).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [factorRingHomEq, factorRingHom, f, e]
    · intro i
      have hi := congrArg (fun p : Polynomial _ => p.coeff i.val) hm
      rw [map_univ, coeff_eval, dif_pos i.isLt] at hi
      simpa [factorRingHomEq, factorRingHom] using hi.symm
  rw [he]
  refine ⟨?_, hm⟩
  exact RingHom.IsIntegral.trans f.toRingHom e.toRingHom
    (RingHom.Finite.to_isIntegral (MvPolynomial.finite_universalFactorizationMap R n a b h.symm))
    (RingHom.isIntegral_of_surjective _ (MvPolynomial.tensorEquivSum R (Fin a) (Fin b) R).surjective)

lemma fin_union (n : ℕ) : Finite {a : ℕ // 1 ≤ a ∧ a < n} :=
  Finite.of_injective (fun a => (⟨a.val, a.property.2⟩ : Fin n))
    (fun _ _ h => Subtype.ext (congrArg Fin.val h))

lemma nd_eval {S : Type} [CommRing S] [Nontrivial S] {n : ℕ} (s : Fin n → S) :
    (evalSpecPoly s).natDegree = n := by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    simp [coeff_eval, not_lt_of_gt hj, hj.ne']
  · apply le_natDegree_of_ne_zero
    simp [coeff_eval]

lemma over_X (k : Type) [Field k] (n : ℕ) (hn : 0 < n) :
    Irreducible (X ^ n - C (X : Polynomial k)) := by
  let I := Ideal.span ({X} : Set (Polynomial k))
  have hI : I.IsPrime := (Ideal.span_singleton_prime X_ne_zero).mpr prime_X
  have hm := monic_X_pow_sub_C (X : Polynomial k) hn.ne'
  apply IsEisensteinAt.irreducible _ hI hm.isPrimitive (by rwa [natDegree_X_pow_sub_C])
  apply hm.isEisensteinAt_of_mem_of_notMem hI.ne_top
  · intro j hj
    rw [natDegree_X_pow_sub_C] at hj
    simp only [coeff_sub, coeff_X_pow, if_neg hj.ne, zero_sub]
    apply I.neg_mem
    by_cases hz : j = 0
    · subst j
      rw [coeff_C_zero]
      exact Ideal.subset_span (Set.mem_singleton _)
    · simp [coeff_C, hz]
  · simp only [coeff_sub, coeff_X_pow, if_neg hn.ne, coeff_C_zero, zero_sub,
      I, Ideal.span_singleton_pow, Ideal.mem_span_singleton, dvd_neg]
    intro hd
    have := natDegree_le_of_dvd hd (X_ne_zero : (X : Polynomial k) ≠ 0)
    simp at this

end OMA.P_mo_375948

open OMA.P_mo_375948

theorem OMA.solution : type_of% @OMA.S_mo_375948.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ a b
    have h := (factor_data R (rfl : a + b = a + b)).1
    have hi : (factorRingHom R a b).IsIntegral := by
      convert h using 1
      ext i <;> simp [factorRingHomEq]
    exact ⟨hi, isClosedMap_comap_of_isIntegral _ hi⟩
  · intro R _ n
    haveI := fin_union n
    have hh : IsClosed (reducibleLocus R n) := by
      apply isClosed_iUnion_of_finite
      intro a
      have h := (factor_data R (Nat.add_sub_of_le (Nat.le_of_lt a.2.2))).1
      rw [← Set.image_univ]
      exact isClosedMap_comap_of_isIntegral _ h _ isClosed_univ
    exact ⟨hh.isOpen_compl, fun _ _ _ => hh.isOpen_compl.preimage (continuous_comap _)⟩
  · intro R K _ _ n φ f g hf hg hfa hgb hfg
    have hn : f.natDegree + g.natDegree = n := by
      rw [← hf.natDegree_mul hg, ← hfg, map_univ, nd_eval]
    let a : {a : ℕ // 1 ≤ a ∧ a < n} := ⟨f.natDegree, hfa, by omega⟩
    let h := Nat.add_sub_of_le (Nat.le_of_lt a.2.2)
    let ψ : MvPolynomial (Fin a.val ⊕ Fin (n - a.val)) R →+* K :=
      MvPolynomial.eval₂Hom (φ.comp MvPolynomial.C)
        (Sum.elim (fun i => f.coeff i.val) (fun i => g.coeff i.val))
    have hb : g.natDegree = n - a.val := by dsimp [a]; omega
    have hl : (leftFactorPoly R a.val (n - a.val)).map ψ = f := by
      simpa [leftFactorPoly, Polynomial.map_sum, ψ, evalSpecPoly] using eval_coeffs hf (rfl : f.natDegree = a.val)
    have hr : (rightFactorPoly R a.val (n - a.val)).map ψ = g := by
      simpa [rightFactorPoly, Polynomial.map_sum, ψ, evalSpecPoly] using eval_coeffs hg hb
    have hc : ψ.comp (factorRingHomEq R h) = φ := by
      ext i
      · simp [ψ, factorRingHomEq, factorRingHom]
      · have hh := congrArg (Polynomial.map ψ) (factor_data R h).2
        rw [Polynomial.map_map, Polynomial.map_mul, hl, hr, ← hfg] at hh
        have hi := congrArg (fun p : Polynomial K => p.coeff i.val) hh
        simpa [map_univ, coeff_eval, i.isLt] using hi
    refine Set.mem_iUnion.mpr ⟨a, comap ψ ⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
    rw [← comap_comp_apply, hc]
  · intro R _ n x hx
    obtain ⟨a, y, hy⟩ := Set.mem_iUnion.mp hx
    exact ⟨a.val, n - a.val, _, y, a.2.1, by have := a.2.2; omega, hy, (factor_data R _).2⟩
  · intro R _ n
    have hi : (specCoverHom R n).IsIntegral :=
      (monic_freeMonic R n).quotient_isIntegral (Ideal.subset_span (Set.mem_singleton _))
    have hc := @PrimeSpectrum.isClosedMap_comap_of_isIntegral (MvPolynomial (Fin n) R)
      (SpecCurveRing R n) inferInstance inferInstance (specCoverHom R n) hi
    exact ⟨hi, hc, fun _ => (hc _ (isClosed_zeroLocus _)).isOpen_compl,
      (hc _ (isClosed_zeroLocus _)).isOpen_compl⟩
  · exact fun _ _ _ _ _ _ h hz => Or.inl (h hz)
  · intro k _ n hn p hp z x
    have hn' : 0 < n := by
      by_contra! hh
      have : n = 0 := by omega
      simp [this] at hn
    let i : Fin n := ⟨0, hn'⟩
    have hx : ∀ (v : Polynomial k → k), v 0 = 0 →
        (∑ j : Fin n, v (if j.val = 0 then p else 0) * x ^ j.val) = v p := by
      intro v hv
      rw [Finset.sum_eq_single i]
      · simp [i]
      · intro j _ hj
        have : j.val ≠ 0 := fun H => hj (Fin.ext H)
        simp [this, hv]
      · simp
    have he : evalSpecPoly (fun j : Fin n => (if j.val = 0 then p else 0).eval z) =
        X ^ n + C (p.eval z) := by
      unfold evalSpecPoly
      congr 1
      rw [Finset.sum_eq_single i]
      · simp [i]
      · intro j _ hj
        have : j.val ≠ 0 := fun H => hj (Fin.ext H)
        simp [this]
      · simp
    intro hz
    rw [he] at hz ⊢
    rw [hx (fun q => q.derivative.eval z) (by simp)]
    by_cases h : x = 0
    · exact Or.inr (hp z (by simpa [h, hn'.ne'] using hz))
    · exact Or.inl (by simpa [derivative_X_pow] using mul_ne_zero hn (pow_ne_zero (n - 1) h))
  · intro k _ _ n hn
    have hh : ∀ p : Polynomial k, p.natDegree = n → ¬ Irreducible p := by
      intro p h hp
      have h1 : p.natDegree = 1 := natDegree_eq_of_degree_eq_some
        (IsAlgClosed.degree_eq_one_of_irreducible k hp)
      omega
    exact ⟨fun s => hh _ (nd_eval s), over_X k n (by omega),
      fun _ => hh _ natDegree_X_pow_sub_C⟩
