import OMAStatements.S_mo_355979
import Mathlib

-- Problem: mo-355979
-- Upstream: https://mathoverflow.net/questions/355979
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_355979
open MvPolynomial
variable {K : Type*} [Field K] {n m : ℕ} {a : Fin n → ℕ} {b : Fin m → ℕ}

lemma graded (F : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin m) K)
    (h : ∀ i, IsWeightedHomogeneous b (F (X i)) (a i))
    {d : ℕ} {p : MvPolynomial (Fin n) K} (hp : IsWeightedHomogeneous a p d) :
    IsWeightedHomogeneous b (F p) d := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero _ _ _
  | add p q _ _ hp hq => rw [map_add]; exact hp.add hq
  | monomial e r he =>
    have hc : F (C r) = C r := F.commutes r
    rw [← he, monomial_eq, map_mul, hc, Finsupp.prod, map_prod, Finsupp.weight_apply,
      Finsupp.sum]
    apply IsWeightedHomogeneous.C_mul
    apply IsWeightedHomogeneous.prod
    intro i _
    rw [map_pow]
    exact (h i).pow _

lemma chain (G : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin n) K)
    (hz : ∀ j, constantCoeff (G (X j)) = 0)
    (p : MvPolynomial (Fin m) K) (i : Fin n) :
    constantCoeff (G p) = constantCoeff p ∧
    constantCoeff (pderiv i (G p)) =
      ∑ j, constantCoeff (pderiv j p) * constantCoeff (pderiv i (G (X j))) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    have hc : G (C r) = C r := G.commutes r
    simp [hc]
  | add p q hp hq =>
    simp [hp.1, hq.1, hp.2, hq.2, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp [Derivation.leibniz, smul_eq_mul, hz, hp.1, pderiv_X, Pi.single_apply,
      apply_ite, ite_mul]

lemma count (F : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin m) K)
    (G : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin n) K)
    (hf : ∀ i, IsWeightedHomogeneous b (F (X i)) (a i))
    (hg : ∀ j, IsWeightedHomogeneous a (G (X j)) (b j))
    (hb : ∀ j, 0 < b j) (inv : G.comp F = AlgHom.id K _) (d : ℕ) :
    (Finset.univ.filter fun i => a i = d).card ≤
    (Finset.univ.filter fun j => b j = d).card := by
  let A : Matrix {i // a i = d} {j // b j = d} K :=
    Matrix.of fun i j => constantCoeff (pderiv j.val (F (X i.val)))
  let B : Matrix {j // b j = d} {i // a i = d} K :=
    Matrix.of fun j i => constantCoeff (pderiv i.val (G (X j.val)))
  have hz : ∀ j, constantCoeff (G (X j)) = 0 := by
    intro j
    rw [constantCoeff_eq]
    exact (hg j).coeff_eq_zero _ (by rw [map_zero]; exact (hb j).ne)
  have h : A * B = 1 := by
    ext i k
    rw [Matrix.mul_apply]
    have eq := (chain G hz (F (X i.val)) k.val).2
    have e : G (F (X i.val)) = X i.val := DFunLike.congr_fun inv (X i.val)
    rw [e, ← Finset.sum_subset (Finset.filter_subset (fun j => b j = d) Finset.univ)
      (by
        intro j hj hn
        have ne : b j ≠ d := by simpa using hn
        rw [constantCoeff_eq, coeff_pderiv, zero_add,
          (hf i.val).coeff_eq_zero _ (by rw [Finsupp.weight_single, one_smul, i.property]; exact ne),
          zero_mul, zero_mul]),
      Finset.sum_subtype _ (p := fun j => b j = d) (by simp)] at eq
    change (∑ j : {j // b j = d}, constantCoeff (pderiv j.val (F (X i.val))) *
      constantCoeff (pderiv k.val (G (X j.val)))) = _
    rw [← eq, Matrix.one_apply, pderiv_X, Pi.single_apply]
    simp [apply_ite, Subtype.ext_iff]
  have r := (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width
  rw [h, Matrix.rank_one] at r
  simpa [Fintype.card_subtype] using r

variable {I : Ideal (MvPolynomial (Fin n) K)} {J : Ideal (MvPolynomial (Fin m) K)}

lemma liftMap (φ : (MvPolynomial (Fin n) K ⧸ I) ≃ₐ[K] (MvPolynomial (Fin m) K ⧸ J))
    (h : ∀ d p, IsWeightedHomogeneous a p d →
      ∃ q, IsWeightedHomogeneous b q d ∧
        φ (Ideal.Quotient.mkₐ K I p) = Ideal.Quotient.mkₐ K J q) :
    ∃ F : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin m) K,
      (∀ i, IsWeightedHomogeneous b (F (X i)) (a i)) ∧
      ∀ p, Ideal.Quotient.mkₐ K J (F p) = φ (Ideal.Quotient.mkₐ K I p) := by
  choose f hf he using fun i => h _ _ (isWeightedHomogeneous_X K a i)
  refine ⟨aeval f, fun i => by rw [aeval_X]; exact hf i, ?_⟩
  have e : (Ideal.Quotient.mkₐ K J).comp (aeval f) =
      φ.toAlgHom.comp (Ideal.Quotient.mkₐ K I) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X]
    exact (he i).symm
  exact fun p => DFunLike.congr_fun e p

lemma inverseMap
    (hi : ∀ p ∈ I, ∀ d, IsWeightedHomogeneous a p d → (∃ i, d ≤ a i) → p = 0)
    (F : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin m) K)
    (G : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin n) K)
    (hf : ∀ i, IsWeightedHomogeneous b (F (X i)) (a i))
    (hg : ∀ j, IsWeightedHomogeneous a (G (X j)) (b j))
    (e : ∀ p, Ideal.Quotient.mkₐ K I (G (F p)) = Ideal.Quotient.mkₐ K I p) :
    G.comp F = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  intro i
  change G (F (X i)) = X i
  apply sub_eq_zero.mp
  refine hi _ ?_ _ ((graded G hg (hf i)).sub (isWeightedHomogeneous_X K a i)) ⟨i, le_rfl⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change Ideal.Quotient.mkₐ K I _ = 0
  rw [map_sub, e, sub_self]

end OMA.Aux_mo_355979

open OMA.Aux_mo_355979 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_355979.main := by
  intro K inst n m a b I J φ ha hb hi hj h
  obtain ⟨F, hf, ef⟩ := liftMap φ h.1
  obtain ⟨G, hg, eg⟩ := liftMap φ.symm h.2
  have gf := inverseMap hi F G hf hg (fun p => by rw [eg, ef, φ.symm_apply_apply])
  have fg := inverseMap hj G F hg hf (fun p => by rw [ef, eg, φ.apply_symm_apply])
  refine ⟨fun d => le_antisymm (OMA.Aux_mo_355979.count F G hf hg hb gf d)
    (OMA.Aux_mo_355979.count G F hg hf ha fg d), ?_⟩
  let E := AlgEquiv.ofAlgHom F G fg gf
  refine ⟨E, ⟨fun _ _ hp => graded F hf hp, ef, ?_⟩, ?_⟩
  · intro p
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem]
    change Ideal.Quotient.mkₐ K I p = 0 ↔ Ideal.Quotient.mkₐ K J (F p) = 0
    rw [ef, map_eq_zero_iff φ φ.injective]
  · rintro H ⟨hh, eh, _⟩
    have gh := inverseMap hi H.toAlgHom G
      (fun i => hh _ _ (isWeightedHomogeneous_X K a i)) hg
      (fun p => by change Ideal.Quotient.mkₐ K I (G (H p)) = _
                   rw [eg, eh, φ.symm_apply_apply])
    apply AlgEquiv.ext
    intro p
    apply E.symm.injective
    rw [E.symm_apply_apply]
    exact DFunLike.congr_fun gh p
