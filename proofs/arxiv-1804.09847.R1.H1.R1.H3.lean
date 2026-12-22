import OMAReductions.R_arxiv_1804_09847_R1_H1_R1
import Mathlib

-- Reference: google-deepmind/formal-papers-2018 (arxiv/1804.09847, PaperLib.NumberTheory.FunctionField.PowerResidue)
-- Credit: @Oceanswave

/-!
# Quadratic reciprocity in `𝔽_q[T]` for `q ≡ 1 (mod 4)`

We prove `OMA.R_arxiv_1804_09847_R1_H1_R1.H3`: for any finite field `K` with `|K| ≡ 1 (mod 4)`
and any monic polynomials `A, B : K[X]`, `chi A B = chi B A`.

Following the Schmidt–Carlitz resultant formula:
1. For monic irreducible `P : K[X]` and `D : K[X]`, `Algebra.norm K (AdjoinRoot.mk P D) = P.resultant D`,
   proved by embedding into `AlgebraicClosure K` and comparing `Algebra.norm_eq_prod_embeddings`
   with `Polynomial.resultant_eq_prod_eval`.
2. Combining `FiniteField.algebraMap_norm_eq_pow` and `FiniteField.isSquare_iff` gives
   `((residueSymbol D P : ℤ) : K) = (P.resultant D) ^ ((|K| - 1) / 2)`.
3. Multiplicativity of `chi` and `resultant` over `normalizedFactors B` extends this to
   `((chi A B : ℤ) : K) = (B.resultant A) ^ ((|K| - 1) / 2)` for every monic `B`.
4. By `Polynomial.resultant_comm` and the evenness of `(|K| - 1) / 2` when `|K| ≡ 1 (mod 4)`,
   `((chi A B : ℤ) : K) = ((chi B A : ℤ) : K)`, and since `chi` takes values in `{-1, 0, 1}`
   while `(2 : K) ≠ 0`, `chi A B = chi B A`.
-/

namespace OMA.Proof_arxiv_1804_09847_R1_H1_R1_H3

open Polynomial OMA.S_arxiv_1804_09847

private lemma two_ne_zero_of_odd_card (F : Type*) [Field F] [Fintype F]
    (hodd : Fintype.card F % 2 = 1) : (2 : F) ≠ 0 := by
  intro h2
  have hord : addOrderOf (1 : F) = 2 := by
    rw [addOrderOf_eq_iff (by decide)]
    refine ⟨by simpa [two_nsmul] using h2, fun m hm0 hm2 => ?_⟩
    interval_cases m
    simp
  have hdvd : 2 ∣ Fintype.card F := hord ▸ addOrderOf_dvd_card (x := (1 : F))
  omega

private lemma ringChar_ne_two_of_odd_card (F : Type*) [Field F] [Fintype F]
    (hodd : Fintype.card F % 2 = 1) : ringChar F ≠ 2 := by
  intro h2
  apply two_ne_zero_of_odd_card F hodd
  have h0 : ((ringChar F : ℕ) : F) = 0 := by
    exact_mod_cast (ringChar.spec F (ringChar F)).mpr dvd_rfl
  simpa [h2] using h0

private lemma norm_adjoinRoot_mk_eq_resultant {K : Type} [Field K] [Fintype K]
    {P : K[X]} (hPm : P.Monic) (hPi : Irreducible P) (D : K[X]) :
    letI : Fact (Irreducible P) := ⟨hPi⟩
    Algebra.norm K (AdjoinRoot.mk P D) = P.resultant D := by
  classical
  let _ : Fact (Irreducible P) := ⟨hPi⟩
  let pb := AdjoinRoot.powerBasis hPi.ne_zero
  have _ : FiniteDimensional K (AdjoinRoot P) := pb.finite
  have _ : Algebra.IsAlgebraic K (AdjoinRoot P) := Algebra.IsAlgebraic.of_finite K (AdjoinRoot P)
  let E := AlgebraicClosure K
  apply (algebraMap K E).injective
  rw [Algebra.norm_eq_prod_embeddings K E (AdjoinRoot.mk P D)]
  have hPsep : P.Separable := PerfectField.separable_of_irreducible hPi
  have hnodup : (P.aroots E).Nodup := Polynomial.nodup_roots hPsep.map
  let s : Finset E := (P.aroots E).toFinset
  let e : (AdjoinRoot P →ₐ[K] E) ≃ s :=
    (AdjoinRoot.equiv E K P hPi.ne_zero).trans
      (Equiv.subtypeEquivRight fun x => (Multiset.mem_toFinset).symm)
  have he_apply : ∀ σ : AdjoinRoot P →ₐ[K] E, (e σ : E) = σ (AdjoinRoot.root P) := fun σ => by
    simp [e, AdjoinRoot.equiv, AdjoinRoot.powerBasis_gen]
  have hσ_mk : ∀ σ : AdjoinRoot P →ₐ[K] E,
      σ (AdjoinRoot.mk P D) = (D.map (algebraMap K E)).eval (e σ : E) := fun σ => by
    rw [he_apply, ← AdjoinRoot.aeval_eq, ← Polynomial.aeval_algHom_apply, Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map]
  have hlhs : ∏ σ : AdjoinRoot P →ₐ[K] E, σ (AdjoinRoot.mk P D) =
      ((P.map (algebraMap K E)).roots.map (D.map (algebraMap K E)).eval).prod := by
    calc
      ∏ σ : AdjoinRoot P →ₐ[K] E, σ (AdjoinRoot.mk P D)
        = ∏ σ : AdjoinRoot P →ₐ[K] E, (D.map (algebraMap K E)).eval (e σ : E) := by
          refine Finset.prod_congr rfl fun σ _ => hσ_mk σ
      _ = ∏ r : s, (D.map (algebraMap K E)).eval (r : E) :=
          Fintype.prod_equiv e _ _ (fun _ => rfl)
      _ = ∏ r ∈ s, (D.map (algebraMap K E)).eval r :=
          Finset.prod_coe_sort s (fun r => (D.map (algebraMap K E)).eval r)
      _ = (s.val.map (D.map (algebraMap K E)).eval).prod := Finset.prod_eq_multiset_prod _ _
      _ = ((P.map (algebraMap K E)).roots.map (D.map (algebraMap K E)).eval).prod := by
          simp [s, Multiset.dedup_eq_self.mpr hnodup]
  rw [hlhs]
  change ((P.map (algebraMap K E)).roots.map (D.map (algebraMap K E)).eval).prod =
    algebraMap K E (P.resultant D P.natDegree D.natDegree)
  rw [← Polynomial.resultant_map_map,
    ← Polynomial.natDegree_map_eq_of_injective (algebraMap K E).injective (p := P),
    ← Polynomial.natDegree_map_eq_of_injective (algebraMap K E).injective (p := D),
    Polynomial.resultant_eq_prod_eval _ _ _ le_rfl (IsAlgClosed.splits _),
    (hPm.map (algebraMap K E)).leadingCoeff, one_pow, one_mul]

private lemma cast_residueSymbol_eq_resultant_pow {K : Type} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 1) {P : K[X]} (hPm : P.Monic) (hPi : Irreducible P) (D : K[X]) :
    ((residueSymbol D P : ℤ) : K) = (P.resultant D) ^ ((Fintype.card K - 1) / 2) := by
  classical
  have hq_gt : 1 < Fintype.card K := Fintype.one_lt_card
  have hq_ge5 : 5 ≤ Fintype.card K := by omega
  have h2dvd : 2 ∣ Fintype.card K - 1 := by omega
  let _ : Fact (Irreducible P) := ⟨hPi⟩
  let L := AdjoinRoot P
  let pb := AdjoinRoot.powerBasis hPi.ne_zero
  let _ : Fintype L := Fintype.ofEquiv (Fin pb.dim → K) pb.basis.equivFun.toEquiv.symm
  have hcardL : Fintype.card L = Fintype.card K ^ P.natDegree := by
    rw [Fintype.card_congr pb.basis.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin,
      AdjoinRoot.powerBasis_dim]
  have hdeg_pos : 0 < P.natDegree := by
    by_contra h0
    have hdeg0 : P.natDegree = 0 := by omega
    have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hPm hdeg0
    exact hPi.not_isUnit (hP1 ▸ isUnit_one)
  have hcardL_ge5 : 5 ≤ Fintype.card L := by
    rw [hcardL]
    exact le_trans hq_ge5 (Nat.le_self_pow hdeg_pos.ne' (Fintype.card K))
  have hcardL_odd : Fintype.card L % 2 = 1 := by
    rw [hcardL, Nat.pow_mod, show Fintype.card K % 2 = 1 by omega, one_pow]
    rfl
  have hcharL : ringChar L ≠ 2 := ringChar_ne_two_of_odd_card L hcardL_odd
  let x : L := AdjoinRoot.mk P D
  let r : K := (P.resultant D) ^ ((Fintype.card K - 1) / 2)
  have hexp :
      ((Nat.card L - 1) / (Nat.card K - 1)) * ((Fintype.card K - 1) / 2) =
        Fintype.card L / 2 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hdvd_pow : Fintype.card K - 1 ∣ Fintype.card L - 1 := by
      rw [hcardL]
      exact Nat.sub_one_dvd_pow_sub_one (Fintype.card K) P.natDegree
    have hmul : 2 * (((Fintype.card L - 1) / (Fintype.card K - 1)) *
        ((Fintype.card K - 1) / 2)) = Fintype.card L - 1 := by
      calc
        2 * (((Fintype.card L - 1) / (Fintype.card K - 1)) * ((Fintype.card K - 1) / 2))
          = ((Fintype.card L - 1) / (Fintype.card K - 1)) * (2 * ((Fintype.card K - 1) / 2)) := by
            ring
        _ = ((Fintype.card L - 1) / (Fintype.card K - 1)) * (Fintype.card K - 1) := by
            rw [Nat.mul_div_cancel' h2dvd]
        _ = Fintype.card L - 1 := Nat.div_mul_cancel hdvd_pow
    omega
  have hmap : algebraMap K L r = x ^ (Fintype.card L / 2) := by
    calc
      algebraMap K L r
        = (algebraMap K L (P.resultant D)) ^ ((Fintype.card K - 1) / 2) := map_pow _ _ _
      _ = (algebraMap K L (Algebra.norm K x)) ^ ((Fintype.card K - 1) / 2) := by
          rw [norm_adjoinRoot_mk_eq_resultant hPm hPi D]
      _ = (x ^ ((Nat.card L - 1) / (Nat.card K - 1))) ^ ((Fintype.card K - 1) / 2) := by
          rw [FiniteField.algebraMap_norm_eq_pow]
      _ = x ^ (((Nat.card L - 1) / (Nat.card K - 1)) * ((Fintype.card K - 1) / 2)) := by
          rw [← pow_mul]
      _ = x ^ (Fintype.card L / 2) := by rw [hexp]
  unfold residueSymbol
  by_cases hdvd : P ∣ D
  · rw [if_pos hdvd, Int.cast_zero]
    have hx0 : x = 0 := AdjoinRoot.mk_eq_zero.mpr hdvd
    apply (algebraMap K L).injective
    rw [map_zero, hmap, hx0, zero_pow (by omega)]
  · rw [if_neg hdvd]
    have hxne : x ≠ 0 := mt AdjoinRoot.mk_eq_zero.mp hdvd
    have hrsq : r ^ 2 = 1 := by
      apply (algebraMap K L).injective
      rw [map_pow, map_one, hmap, ← pow_mul, show Fintype.card L / 2 * 2 = Fintype.card L - 1 by omega]
      exact FiniteField.pow_card_sub_one_eq_one x hxne
    have hrcases : r = 1 ∨ r = -1 := sq_eq_one_iff.mp hrsq
    have hsq_iff : (∃ g : K[X], P ∣ g ^ 2 - D) ↔ IsSquare x := by
      constructor
      · rintro ⟨g, hg⟩
        refine ⟨AdjoinRoot.mk P g, ?_⟩
        have hsub : AdjoinRoot.mk P (g ^ 2 - D) = 0 := AdjoinRoot.mk_eq_zero.mpr hg
        rw [map_sub, map_pow, sub_eq_zero] at hsub
        simpa [x, sq] using hsub.symm
      · rintro ⟨u, hu⟩
        obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective u
        refine ⟨g, AdjoinRoot.mk_eq_zero.mp ?_⟩
        rw [map_sub, map_pow, sub_eq_zero]
        simpa [x, sq] using hu.symm
    by_cases hsq : ∃ g : K[X], P ∣ g ^ 2 - D
    · rw [if_pos hsq, Int.cast_one]
      have hxpow : x ^ (Fintype.card L / 2) = 1 :=
        (FiniteField.isSquare_iff hcharL hxne).mp (hsq_iff.mp hsq)
      apply (algebraMap K L).injective
      rw [map_one, hmap, hxpow]
    · rw [if_neg hsq, Int.cast_neg, Int.cast_one]
      have hxpow : x ^ (Fintype.card L / 2) ≠ 1 :=
        mt (FiniteField.isSquare_iff hcharL hxne).mpr (mt hsq_iff.mpr hsq)
      rcases hrcases with hr1 | hrm1
      · exfalso
        apply hxpow
        rw [← hmap, hr1, map_one]
      · exact hrm1.symm

private lemma cast_chi_eq_resultant_pow {K : Type} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 1) (A : K[X]) {B : K[X]} (hB : B.Monic) :
    ((chi A B : ℤ) : K) = (B.resultant A) ^ ((Fintype.card K - 1) / 2) := by
  classical
  have hprod : (UniqueFactorizationMonoid.normalizedFactors B).prod = B := by
    have h := Polynomial.leadingCoeff_mul_prod_normalizedFactors B
    rwa [hB.leadingCoeff, C_1, one_mul] at h
  have hmem : ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors B, P.Monic ∧ Irreducible P := by
    intro P hP
    have hiff := (Polynomial.mem_normalizedFactors_iff hB.ne_zero).mp hP
    exact ⟨hiff.2.1, hiff.1⟩
  have hind : ∀ s : Multiset K[X], (∀ P ∈ s, P.Monic ∧ Irreducible P) →
      (((s.map (residueSymbol A)).prod : ℤ) : K) =
        (s.prod.resultant A) ^ ((Fintype.card K - 1) / 2) := by
    intro s
    refine Multiset.induction_on s ?_ ?_
    · intro _
      change ((1 : ℤ) : K) =
        ((1 : K[X]).resultant A (1 : K[X]).natDegree A.natDegree) ^ ((Fintype.card K - 1) / 2)
      simp
    · intro P t ih hs
      have hP : P.Monic ∧ Irreducible P := hs P (Multiset.mem_cons_self P t)
      have ht : ∀ Q ∈ t, Q.Monic ∧ Irreducible Q :=
        fun Q hQ => hs Q (Multiset.mem_cons_of_mem hQ)
      have ht_monic : t.prod.Monic := by
        simpa using Polynomial.monic_multiset_prod_of_monic t id (fun Q hQ => (ht Q hQ).1)
      rw [Multiset.map_cons, Multiset.prod_cons, Int.cast_mul,
        cast_residueSymbol_eq_resultant_pow hq hP.1 hP.2 A, ih ht, ← mul_pow,
        Multiset.prod_cons]
      congr 1
      change P.resultant A P.natDegree A.natDegree * t.prod.resultant A t.prod.natDegree A.natDegree =
        (P * t.prod).resultant A (P * t.prod).natDegree A.natDegree
      rw [hP.1.natDegree_mul ht_monic]
      exact (Polynomial.resultant_mul_left P t.prod A A.natDegree le_rfl).symm
  unfold chi
  have h := hind (UniqueFactorizationMonoid.normalizedFactors B) hmem
  rw [hprod] at h
  exact h

private lemma chi_mem_values {K : Type} [Field K] (A B : K[X]) :
    chi A B = -1 ∨ chi A B = 0 ∨ chi A B = 1 := by
  classical
  unfold chi
  refine Multiset.induction_on (UniqueFactorizationMonoid.normalizedFactors B) ?_ ?_
  · exact Or.inr (Or.inr rfl)
  · intro P t ih
    rw [Multiset.map_cons, Multiset.prod_cons]
    have hP : residueSymbol A P = -1 ∨ residueSymbol A P = 0 ∨ residueSymbol A P = 1 := by
      unfold residueSymbol
      split_ifs <;> simp
    rcases hP with h1 | h1 | h1 <;> rcases ih with h2 | h2 | h2 <;> simp [h1, h2]

private lemma int_eq_of_cast_eq {K : Type} [Field K] [Fintype K]
    (hodd : Fintype.card K % 2 = 1) {x y : ℤ}
    (hx : x = -1 ∨ x = 0 ∨ x = 1) (hy : y = -1 ∨ y = 0 ∨ y = 1)
    (hcast : (x : K) = (y : K)) : x = y := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_odd_card K hodd
  have h1m1 : (1 : K) ≠ -1 := by
    intro h
    apply h2
    calc
      (2 : K) = 1 + 1 := by norm_num
      _ = 1 + -1 := by nth_rw 2 [h]
      _ = 0 := add_neg_cancel 1
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    simp_all [h1m1.symm]

private lemma quad_reciprocity (K : Type) [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 1) (A B : K[X]) (hA : A.Monic) (hB : B.Monic) :
    chi A B = chi B A := by
  refine int_eq_of_cast_eq (K := K) (by omega) (chi_mem_values A B) (chi_mem_values B A) ?_
  rw [cast_chi_eq_resultant_pow hq A hB, cast_chi_eq_resultant_pow hq B hA]
  change (B.resultant A B.natDegree A.natDegree) ^ ((Fintype.card K - 1) / 2) =
    (A.resultant B A.natDegree B.natDegree) ^ ((Fintype.card K - 1) / 2)
  rw [Polynomial.resultant_comm B A B.natDegree A.natDegree, mul_pow, ← pow_mul]
  have hdiv : (Fintype.card K - 1) / 2 = 2 * ((Fintype.card K - 1) / 4) := by omega
  rw [hdiv,
    show B.natDegree * A.natDegree * (2 * ((Fintype.card K - 1) / 4)) =
      2 * (B.natDegree * A.natDegree * ((Fintype.card K - 1) / 4)) by ring,
    pow_mul, neg_one_sq, one_pow, one_mul]

end OMA.Proof_arxiv_1804_09847_R1_H1_R1_H3

theorem OMA.solution : OMA.R_arxiv_1804_09847_R1_H1_R1.H3 :=
  fun K _ _ hq A B hA hB => OMA.Proof_arxiv_1804_09847_R1_H1_R1_H3.quad_reciprocity K hq A B hA hB
