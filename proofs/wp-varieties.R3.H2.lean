import OMAReductions.R_wp_varieties_R3

namespace OMA.Proof_wp_varieties_R3_H2

open OMA.S_wp_varieties

private lemma contDiff_monomial_eval {n : ℕ} (m : Fin n →₀ ℕ) (c : ℂ) (k : ℕ) :
    ContDiff ℂ k (fun z : Space n => MvPolynomial.eval z (MvPolynomial.monomial m c)) := by
  have hfun :
      (fun z : Space n => MvPolynomial.eval z (MvPolynomial.monomial m c)) =
        fun z : Space n => c * ∏ i ∈ m.support, z i ^ m i := by
    ext z
    simp [MvPolynomial.eval_monomial, Finsupp.prod]
  rw [hfun]
  exact contDiff_const.mul (contDiff_prod fun i _ => (contDiff_apply ℂ ℂ i).pow (m i))

private lemma eval_as_sum {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    (fun z : Space n => MvPolynomial.eval z P) =
      fun z : Space n => ∑ m ∈ P.support, MvPolynomial.eval z (MvPolynomial.monomial m (P.coeff m)) := by
  ext z
  conv_lhs => rw [P.as_sum]
  rw [map_sum]

private lemma contDiff_mvPoly_eval {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (k : ℕ) :
    ContDiff ℂ k (fun z : Space n => MvPolynomial.eval z P) := by
  rw [eval_as_sum]
  exact ContDiff.sum fun m _ => contDiff_monomial_eval m (P.coeff m) k

private lemma eval_smul_monomial {n : ℕ} (m : Fin n →₀ ℕ) (c t : ℂ) (z : Space n) :
    MvPolynomial.eval (t • z) (MvPolynomial.monomial m c) =
      t ^ (m.sum fun _ e => e) * MvPolynomial.eval z (MvPolynomial.monomial m c) := by
  simp only [MvPolynomial.eval_monomial, Finsupp.prod, Finsupp.sum, Pi.smul_apply, smul_eq_mul,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

private lemma iteratedFDeriv_monomial_zero_of_ne {n : ℕ} (m : Fin n →₀ ℕ) (c : ℂ) {k : ℕ}
    (hne : (m.sum fun _ e => e) ≠ k) :
    iteratedFDeriv ℂ k (fun z : Space n => MvPolynomial.eval z (MvPolynomial.monomial m c)) 0 = 0 := by
  set f : Space n → ℂ := fun z => MvPolynomial.eval z (MvPolynomial.monomial m c)
  set d : ℕ := m.sum fun _ e => e
  have hf : ContDiff ℂ k f := contDiff_monomial_eval m c k
  have h1 :
      iteratedFDeriv ℂ k (fun z : Space n => f ((2 : ℂ) • z)) 0 =
        (2 : ℂ) ^ k • iteratedFDeriv ℂ k f 0 := by
    simpa using congrArg (fun g => g (0 : Space n)) (iteratedFDeriv_comp_const_smul (2 : ℂ) hf)
  have hcomp : (fun z : Space n => f ((2 : ℂ) • z)) = fun z : Space n => (2 : ℂ) ^ d • f z := by
    ext z
    simpa [f, d, smul_eq_mul] using eval_smul_monomial m c (2 : ℂ) z
  have h2 :
      iteratedFDeriv ℂ k (fun z : Space n => f ((2 : ℂ) • z)) 0 =
        (2 : ℂ) ^ d • iteratedFDeriv ℂ k f 0 := by
    rw [hcomp]
    exact iteratedFDeriv_const_smul_apply' hf.contDiffAt
  have heq : (2 : ℂ) ^ k • iteratedFDeriv ℂ k f 0 = (2 : ℂ) ^ d • iteratedFDeriv ℂ k f 0 :=
    h1.symm.trans h2
  have hsub : ((2 : ℂ) ^ k - (2 : ℂ) ^ d) • iteratedFDeriv ℂ k f 0 = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact heq
  have hcoeff : (2 : ℂ) ^ k - (2 : ℂ) ^ d ≠ 0 := by
    intro h0
    have hpowC : ((2 ^ k : ℕ) : ℂ) = ((2 ^ d : ℕ) : ℂ) := by
      simpa [Nat.cast_pow, Nat.cast_ofNat] using sub_eq_zero.mp h0
    have hpowN : 2 ^ k = 2 ^ d := Nat.cast_injective hpowC
    have hkd : k = d := Nat.pow_right_injective le_rfl hpowN
    exact hne hkd.symm
  exact (smul_eq_zero.mp hsub).resolve_left hcoeff

private lemma iteratedFDeriv_eval_apply_const {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (k : ℕ)
    (v : Space n) :
    iteratedFDeriv ℂ k (fun z : Space n => MvPolynomial.eval z P) 0 (fun _ => v) =
      (k.factorial : ℂ) *
        MvPolynomial.eval v
          (∑ m ∈ P.support.filter (fun m => (m.sum fun _ e => e) = k),
            MvPolynomial.monomial m (P.coeff m)) := by
  let L : ℂ →L[ℂ] Space n := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  have hcomp := L.iteratedFDeriv_comp_right (contDiff_mvPoly_eval P k) (0 : ℂ) (i := k) le_rfl
  have hcomp_apply :
      iteratedDeriv k (fun t : ℂ => MvPolynomial.eval (t • v) P) 0 =
        iteratedFDeriv ℂ k (fun z : Space n => MvPolynomial.eval z P) 0 (fun _ => v) := by
    rw [iteratedDeriv_eq_iteratedFDeriv]
    have h1 := congrArg (fun M => M (fun _ : Fin k => (1 : ℂ))) hcomp
    simpa [L, Function.comp_def, ContinuousMultilinearMap.compContinuousLinearMap_apply] using h1
  rw [← hcomp_apply]
  have hline :
      (fun t : ℂ => MvPolynomial.eval (t • v) P) =
        fun t : ℂ =>
          ∑ m ∈ P.support,
            MvPolynomial.eval v (MvPolynomial.monomial m (P.coeff m)) *
              t ^ (m.sum fun _ e => e) := by
    ext t
    conv_lhs => rw [P.as_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [eval_smul_monomial, mul_comm]
  rw [hline]
  rw [iteratedDeriv_fun_sum fun m _ =>
    (contDiff_const.mul (contDiff_id.pow (m.sum fun _ e => e))).contDiffAt]
  simp_rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  rw [map_sum, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : (m.sum fun _ e => e) = k
  · simp [hm, mul_comm]
  · have hkm : k ≠ (m.sum fun _ e => e) := Ne.symm hm
    simp [hm, hkm]

private lemma iteratedFDeriv_eval_ne_zero_iff {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (k : ℕ) :
    iteratedFDeriv ℂ k (fun z : Space n => MvPolynomial.eval z P) 0 ≠ 0 ↔
      ∃ m ∈ P.support, (m.sum fun _ e => e) = k := by
  constructor
  · intro hne
    by_contra hno
    apply hne
    rw [eval_as_sum]
    rw [iteratedFDeriv_fun_sum_apply fun m _ => (contDiff_monomial_eval m (P.coeff m) k).contDiffAt]
    refine Finset.sum_eq_zero fun m hm => ?_
    exact iteratedFDeriv_monomial_zero_of_ne m (P.coeff m) fun hdeg => hno ⟨m, hm, hdeg⟩
  · rintro ⟨m₀, hm₀_supp, hm₀_deg⟩
    set Q : MvPolynomial (Fin n) ℂ :=
      ∑ m ∈ P.support.filter (fun m => (m.sum fun _ e => e) = k),
        MvPolynomial.monomial m (P.coeff m)
    have hQ_coeff : Q.coeff m₀ = P.coeff m₀ := by
      simp [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hm₀_supp, hm₀_deg]
    have hQ_ne : Q ≠ 0 := by
      intro hQ0
      have hP0 : P.coeff m₀ = 0 := by
        rw [← hQ_coeff, hQ0, MvPolynomial.coeff_zero]
      exact (MvPolynomial.mem_support_iff.mp hm₀_supp) hP0
    have hv_ex : ∃ v : Space n, MvPolynomial.eval v Q ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hQ_ne
      apply MvPolynomial.funext
      intro v
      simpa using hall v
    rcases hv_ex with ⟨v, hv⟩
    intro hzero
    have hval := iteratedFDeriv_eval_apply_const P k v
    rw [hzero, ContinuousMultilinearMap.zero_apply] at hval
    have hprod_ne : (k.factorial : ℂ) * MvPolynomial.eval v Q ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) hv
    exact hprod_ne hval.symm

end OMA.Proof_wp_varieties_R3_H2

theorem OMA.solution : OMA.R_wp_varieties_R3.H2 := by
  intro n P
  unfold OMA.S_wp_varieties.multiplicity
  congr 1
  ext k
  exact OMA.Proof_wp_varieties_R3_H2.iteratedFDeriv_eval_ne_zero_iff P k
