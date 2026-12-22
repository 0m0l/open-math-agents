import OMAStatements.S_mo_391827

namespace DifferentialIndependenceProof
open MvPolynomial Finsupp KaehlerDifferential
variable {k K : Type} [Field k] [Field K] [Algebra k K] {d : ℕ}

private lemma chain (x : Fin d → K) (p : MvPolynomial (Fin d) k) :
    D k K (aeval x p) = ∑ i, aeval x (pderiv i p) • D k K (x i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => simp [map_add, ha, hb, add_smul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, map_add, pderiv_X,
      smul_eq_mul, add_smul, Finset.sum_add_distrib, smul_smul]
    rw [Finset.smul_sum]
    simp only [smul_smul]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · simp

private lemma derivative_lt (p : MvPolynomial (Fin d) k) (i : Fin d) (h : 0 < p.totalDegree) :
    (pderiv i p).totalDegree < p.totalDegree := by
  classical
  rw [totalDegree_eq, Finset.sup_lt_iff (by exact h)]
  intro m hm
  have hcoeff := MvPolynomial.mem_support_iff.mp hm
  rw [coeff_pderiv] at hcoeff
  have hh := le_totalDegree (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hcoeff))
  change (m + single i 1).sum (fun _ => id) ≤ p.totalDegree at hh
  rw [← Finsupp.card_toMultiset, Finsupp.toMultiset_add, Multiset.card_add,
    Finsupp.toMultiset_single] at hh
  simpa using hh

private lemma killed_exponents (p : MvPolynomial (Fin d) k) (h : ∀ i, pderiv i p = 0)
    (m : Fin d →₀ ℕ) (hm : m ∈ p.support) (i : Fin d) : (m i : k) = 0 := by
  classical
  by_cases hi : m i = 0
  · simp [hi]
  let z := m - Finsupp.single i 1
  have he : z + Finsupp.single i 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
  have hc := congrArg (coeff z) (h i)
  rw [coeff_pderiv, he, coeff_zero, mul_eq_zero] at hc
  have hh := hc.resolve_left (MvPolynomial.mem_support_iff.mp hm)
  have hz : z i + 1 = m i := by simpa using congrArg (fun q : Fin d →₀ ℕ => q i) he
  rw [← hz, Nat.cast_add, Nat.cast_one]
  exact hh

private lemma root_of_partials {pchar : ℕ} [Fact pchar.Prime] [CharP k pchar] [PerfectField k]
    (p : MvPolynomial (Fin d) k) (h : ∀ i, pderiv i p = 0) :
    ∃ q : MvPolynomial (Fin d) k, q^pchar=p ∧ p.totalDegree = q.totalDegree*pchar := by
  classical
  let divExp (m : Fin d →₀ ℕ) := Finsupp.equivFunOnFinite.symm (fun i => m i / pchar)
  have he (m) (hm : m ∈ p.support) : pchar • divExp m = m := by
    ext i
    have hdiv := (CharP.cast_eq_zero_iff k pchar (m i)).mp (killed_exponents p h m hm i)
    simpa [divExp, nsmul_eq_mul] using Nat.mul_div_cancel' hdiv
  let q := ∑ m ∈ p.support, monomial (divExp m) ((frobeniusEquiv k pchar).symm (coeff m p))
  have hq : q^pchar=p := by
    change (∑ m ∈ p.support, monomial (divExp m) ((frobeniusEquiv k pchar).symm (coeff m p)))^pchar=p
    rw [sum_pow_char]
    conv_rhs => rw [p.as_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [monomial_pow, he m hm]
    congr 1
    exact (frobeniusEquiv k pchar).apply_symm_apply _
  refine ⟨q,hq,?_⟩
  rw [← hq, ← map_frobenius_expand, ← totalDegree_expand (p := pchar) q]
  simp only [totalDegree, support_map_of_injective _ (frobenius_inj k pchar)]

private lemma independent [PerfectField k] (x : Fin d → K)
    (h : LinearIndependent K fun i => D k K (x i)) : AlgebraicIndependent k x := by
  classical
  apply algebraicIndependent_iff.mpr
  intro p
  induction hp : p.totalDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    intro hz
    by_cases hn : n = 0
    · rw [totalDegree_eq_zero_iff_eq_C.mp (hp.trans hn)] at hz ⊢
      simpa using hz
    have hd (i : Fin d) : aeval x (pderiv i p) = 0 :=
      linearIndependent_iff'.mp h _ _ ((chain x p).symm.trans (by rw [hz,map_zero])) i (Finset.mem_univ i)
    have hd' (i : Fin d) : pderiv i p = 0 :=
      ih _ ((derivative_lt p i (hp ▸ Nat.pos_of_ne_zero hn)).trans_eq hp) _ rfl (hd i)
    let c := ringChar k
    rcases CharP.char_is_prime_or_zero k c with hc|hc
    · letI : Fact c.Prime := ⟨hc⟩
      obtain ⟨q,hq,hdeg⟩ := root_of_partials (pchar := c) p hd'
      have hsmall : q.totalDegree < n := by
        rw [← hp,hdeg]
        have hq0 : q.totalDegree ≠ 0 := by intro h₀; simp [h₀] at hdeg; omega
        exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero hq0) hc.one_lt
      have hq0 : aeval x q = 0 := by
        rw [← hq, map_pow] at hz
        exact pow_eq_zero_iff (Nat.ne_of_gt hc.pos) |>.mp hz
      simpa [← hq, ih _ hsmall q rfl hq0, hc.ne_zero]
    · have hm (m : Fin d →₀ ℕ) (hm : m ∈ p.support) : m = 0 := by
        ext i
        have hb := (CharP.cast_eq_zero_iff k c (m i)).mp (killed_exponents p hd' m hm i)
        simpa [hc] using hb
      have hdeg : p.totalDegree = 0 := by
        apply Nat.eq_zero_of_le_zero
        apply Finset.sup_le
        intro m hm'
        simp [hm m hm']
      omega

end DifferentialIndependenceProof

open DifferentialIndependenceProof MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_391827.main := by
  intro k A K _ _ _ _ _ _ _ _ _ _ d x hd
  let y (i : Fin d) := algebraMap A K (x i)
  have hy := independent y hd
  have he (f : MvPolynomial (Fin d) k) : aeval y f = algebraMap A K (aeval x f) := by
    exact AlgHom.congr_fun (show (aeval y) = (IsScalarTower.toAlgHom k A K).comp (aeval x) by
      ext i; simp [y]) f
  refine ⟨algebraicIndependent_iff.mpr (fun f hf => hy.eq_zero_of_aeval_eq_zero _ (by rw [he,hf,map_zero])),?_⟩
  let e : FractionRing (MvPolynomial (Fin d) k) →ₐ[k] K := IsFractionRing.liftAlgHom hy
  have he' (f : MvPolynomial (Fin d) k) : e (algebraMap _ _ f) = algebraMap A K (aeval x f) := by
    rw [← he]
    exact IsFractionRing.lift_algebraMap (g := (aeval y : MvPolynomial (Fin d) k →ₐ[k] K).toRingHom) hy f
  refine ⟨e, he', fun z hz => ?_⟩
  have hring : z.toRingHom = e.toRingHom := IsFractionRing.ringHom_ext (A := MvPolynomial (Fin d) k) (fun f => (hz f).trans (he' f).symm)
  exact AlgHom.ext (fun t => RingHom.congr_fun hring t)
