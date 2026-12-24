import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Generic products of blockwise relations

Proof of `Bugeaud32.adamczewski_faverjon.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H3`. Send each block of
variables into its own factor of the tensor product `⨂[K] i, ℂ`. Every blockwise relation
dies there. The images of the transcendental linear forms are pure tensors whose
monomials are distinct members of a tensor-product basis, built from bases of `ℂ`
over `K` that extend the powers of each transcendental number.
-/

namespace OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3

private abbrev K : Type := algebraicClosure ℚ ℂ

/-- Powers of a transcendental real number are linearly independent over the rationals. -/
theorem pow_linearIndependent {x : ℂ} (hx : Transcendental K x) :
    LinearIndependent K (fun k : ℕ => x ^ k) := by
  classical
  rw [linearIndependent_iff']
  intro s c hs k hk
  by_contra hne
  apply hx
  refine ⟨∑ j ∈ s, Polynomial.C (c j) * Polynomial.X ^ j, ?_, ?_⟩
  · intro h0
    apply hne
    have h1 := congrArg (fun f : Polynomial K => f.coeff k) h0
    simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hk]
      using h1
  · rw [map_sum]
    rw [← hs]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.smul_def]

theorem generic_products : OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
  classical
  intro ι _ n v w htr P hP
  let g : ι → ℂ := fun i => ∑ t : Fin (n i), algebraMap K ℂ (w i t) * v i t
  let sg : ∀ i : ι, ℂ →ₐ[K] PiTensorProduct K (fun _ : ι => ℂ) := fun i =>
    PiTensorProduct.singleAlgHom (R := K) (A := fun _ : ι => ℂ) i
  let Φ : MvPolynomial (Σ j : ι, Fin (n j)) K →ₐ[K] PiTensorProduct K (fun _ : ι => ℂ) :=
    MvPolynomial.aeval (fun p : Σ j : ι, Fin (n j) => sg p.1 (v p.1 p.2))
  have hker : ∀ S, (∃ (i : ι) (U : MvPolynomial (Fin (n i)) K),
      S = MvPolynomial.rename (Sigma.mk i) U ∧ MvPolynomial.aeval (v i) U = 0) → Φ S = 0 := by
    rintro _ ⟨i, U, rfl, hU⟩
    have h2 : sg i (MvPolynomial.aeval (v i) U) =
        MvPolynomial.aeval (fun t => sg i (v i t)) U := by
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    change MvPolynomial.aeval _ (MvPolynomial.rename _ U) = 0
    rw [MvPolynomial.aeval_rename]
    refine Eq.trans ?_ (h2.symm.trans (by rw [hU, map_zero]))
    rfl
  have h0 : Φ (MvPolynomial.bind₁
      (fun i => ∑ t : Fin (n i), MvPolynomial.C (w i t) *
        MvPolynomial.X (⟨i, t⟩ : Σ j : ι, Fin (n j))) P) = 0 :=
    (RingHom.mem_ker).mp ((Ideal.span_le (I := RingHom.ker Φ)).mpr
      (fun S hS => (RingHom.mem_ker).mpr (hker S hS)) hP)
  have hfun : (fun i => Φ (∑ t : Fin (n i), MvPolynomial.C (w i t) *
        MvPolynomial.X (⟨i, t⟩ : Σ j : ι, Fin (n j)))) = fun i => sg i (g i) := by
    funext i
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul, map_mul]
    have hc : Φ (MvPolynomial.C (w i t)) = sg i (algebraMap K ℂ (w i t)) := by
      rw [AlgHom.commutes, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    rw [hc]
    congr 1
    change MvPolynomial.aeval _ (MvPolynomial.X _) = _
    rw [MvPolynomial.aeval_X]
  have hΨ0 : MvPolynomial.aeval (fun i => sg i (g i)) P = 0 := by
    rw [← hfun, ← MvPolynomial.aeval_bind₁]
    exact h0
  -- the tensor-product basis
  have hli : ∀ i, LinearIndependent K (fun k : ℕ => g i ^ k) := fun i =>
    pow_linearIndependent (htr i)
  have hs : ∀ i, LinearIndepOn K id (Set.range (fun k : ℕ => g i ^ k)) := fun i =>
    (linearIndepOn_id_range_iff (hli i).injective).mpr (hli i)
  let b : ∀ i, Module.Basis ((hs i).extend (Set.subset_univ _)) K ℂ := fun i => Module.Basis.extend (hs i)
  let BT := Basis.piTensorProduct b
  let p : (ι →₀ ℕ) → (∀ i, (hs i).extend (Set.subset_univ _)) := fun e i =>
    ⟨g i ^ e i, Module.Basis.subset_extend (hs i) ⟨e i, rfl⟩⟩
  have hp : Function.Injective p := by
    intro e e' h
    ext i
    have h3 : g i ^ e i = g i ^ e' i := congrArg (fun f => ((f i : ℂ))) h
    exact (hli i).injective h3
  have hmon : ∀ e, BT (p e) = PiTensorProduct.tprod K (fun i => g i ^ e i) := by
    intro e
    rw [Basis.piTensorProduct_apply]
    congr 1
    funext i
    exact Module.Basis.extend_apply_self (hs i) _
  have hprod : ∀ e : ι →₀ ℕ, e.prod (fun i k => (sg i (g i)) ^ k) =
      PiTensorProduct.tprod K (fun i => g i ^ e i) := by
    intro e
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp_rw [← map_pow]
    simp only [sg, PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply]
    rw [← PiTensorProduct.tprod_prod, Finset.univ_prod_mulSingle]
  have hΨ : MvPolynomial.aeval (fun i => sg i (g i)) P =
      ∑ d ∈ P.support, MvPolynomial.coeff d P • (BT ∘ p) d := by
    conv_lhs => rw [MvPolynomial.as_sum P]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.aeval_monomial, hprod, Function.comp_apply, hmon]
    exact (Algebra.smul_def (MvPolynomial.coeff d P) _).symm
  by_contra hne
  obtain ⟨e, he⟩ := MvPolynomial.ne_zero_iff.mp hne
  rw [hΨ] at hΨ0
  exact he (linearIndependent_iff'.mp (BT.linearIndependent.comp p hp) P.support
    (fun d => MvPolynomial.coeff d P) hΨ0 e (MvPolynomial.mem_support_iff.mpr he))

end OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 :=
  OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3.generic_products
