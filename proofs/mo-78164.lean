import OMAStatements.S_mo_78164
import Mathlib.Tactic

-- Problem: quasinilpotence and finite spectrum II
-- Upstream: formal-conjectures statements/mo-78164.lean:0 (declaration OMA.S_mo_78164.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
--
-- Idea.  Put P = A + A*, Q = i (A* - A) and T t = P + t Q.  For real t the operator T t is
-- self-adjoint with finite spectrum, hence annihilated by a nonzero polynomial.  The reals are
-- uncountable, so one degree bound n works for infinitely many t.  Linear dependence of
-- 1, T t, ..., (T t)^n is the vanishing of determinants that are polynomials in t, so it holds
-- for every complex t, in particular for t = i, where T i = 2 A.  So A is algebraic, and an
-- algebraic element with spectrum inside {0} is nilpotent.

open Polynomial

namespace OMA78164

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- `1, T, ..., T^n` are linearly dependent, where `T = P + t Q`. -/
def Bad (P Q : R) (n : ℕ) (t : ℂ) : Prop :=
  ∃ c : Fin (n + 1) → ℂ, c ≠ 0 ∧ ∑ j, c j • (P + t • Q) ^ (j : ℕ) = 0

lemma exists_poly (P Q : R) (j : ℕ) :
    ∀ φ : R →ₗ[ℂ] ℂ, ∃ q : ℂ[X], ∀ t : ℂ, q.eval t = φ ((P + t • Q) ^ j) := by
  induction j with
  | zero => intro φ; exact ⟨C (φ 1), fun t => by simp⟩
  | succ j ih =>
    intro φ
    obtain ⟨q1, h1⟩ := ih (φ ∘ₗ LinearMap.mulRight ℂ P)
    obtain ⟨q2, h2⟩ := ih (φ ∘ₗ LinearMap.mulRight ℂ Q)
    refine ⟨q1 + Polynomial.X * q2, fun t => ?_⟩
    simp only [eval_add, eval_mul, eval_X, h1, h2, LinearMap.comp_apply,
      LinearMap.mulRight_apply]
    rw [pow_succ, mul_add, mul_smul_comm, map_add, map_smul, smul_eq_mul]

lemma bad_all (P Q : R) (n : ℕ) (hinf : {t : ℂ | Bad P Q n t}.Infinite) (t0 : ℂ) :
    Bad P Q n t0 := by
  by_contra hnb
  have hker : LinearMap.ker
      (Fintype.linearCombination ℂ (fun j : Fin (n + 1) => (P + t0 • Q) ^ (j : ℕ))) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    by_contra hc0
    exact hnb ⟨c, hc0, by simpa [Fintype.linearCombination_apply] using hc⟩
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  have hgv : ∀ i j : Fin (n + 1),
      g ((P + t0 • Q) ^ (j : ℕ)) i = if i = j then 1 else 0 := by
    intro i j
    have h := congrArg (fun f => f (Pi.single j 1) i) hg
    simpa [Fintype.linearCombination_apply_single, Pi.single_apply] using h
  choose q hq using fun (i : Fin (n + 1)) (j : Fin (n + 1)) =>
    exists_poly P Q (j : ℕ) ((LinearMap.proj i) ∘ₗ g)
  have hdet : ∀ t : ℂ, ((Matrix.of q).det).eval t =
      (Matrix.of fun i j : Fin (n + 1) => g ((P + t • Q) ^ (j : ℕ)) i).det := by
    intro t
    have h := RingHom.map_det (Polynomial.evalRingHom t) (Matrix.of q)
    rw [coe_evalRingHom] at h
    rw [h]
    congr 1
    ext i j
    simp [hq]
  have hne : (Matrix.of q).det ≠ 0 := by
    intro h0
    have h := hdet t0
    rw [h0, eval_zero] at h
    have h1 : (Matrix.of fun i j : Fin (n + 1) => g ((P + t0 • Q) ^ (j : ℕ)) i)
        = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
      ext i j
      simp [hgv i j, Matrix.one_apply]
    rw [h1, Matrix.det_one] at h
    exact zero_ne_one h
  apply hne
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine hinf.mono ?_
  rintro t ⟨c, hc0, hc⟩
  show IsRoot _ t
  rw [IsRoot, hdet, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨c, hc0, ?_⟩
  ext i
  have h := congrArg (fun x => g x i) hc
  simpa [Matrix.mulVec, dotProduct, map_sum, mul_comm] using h

lemma bad_of_poly (P Q : R) (t : ℂ) (p : ℂ[X]) (hp : p ≠ 0)
    (h : aeval (P + t • Q) p = 0) : Bad P Q p.natDegree t := by
  refine ⟨fun j => p.coeff j, ?_, ?_⟩
  · intro h0
    have h1 := congrFun h0 (Fin.last _)
    simp at h1
    exact hp h1
  · rw [Fin.sum_univ_eq_sum_range (fun j => p.coeff j • (P + t • Q) ^ j) (p.natDegree + 1),
      ← aeval_eq_sum_range' (Nat.lt_succ_self _)]
    exact h

lemma poly_of_sum (B : R) (n : ℕ) (c : Fin (n + 1) → ℂ) (hc : c ≠ 0)
    (h : ∑ j, c j • B ^ (j : ℕ) = 0) : ∃ p : ℂ[X], p ≠ 0 ∧ aeval B p = 0 := by
  refine ⟨∑ j : Fin (n + 1), monomial (j : ℕ) (c j), ?_, ?_⟩
  · intro hp
    obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hc
    apply hj0
    have h1 := congrArg (fun p => p.coeff (j0 : ℕ)) hp
    simpa [finsetSum_coeff, coeff_monomial, Fin.val_inj] using h1
  · simpa [map_sum, aeval_monomial, ← Algebra.smul_def] using h

lemma nilp (B : R) (hs : spectrum ℂ B ⊆ {0}) (p : ℂ[X]) (hp : p ≠ 0)
    (h : aeval B p = 0) : IsNilpotent B := by
  obtain ⟨q, hpq, hq⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  have hq0 : q.eval 0 ≠ 0 := fun h0 => hq (dvd_iff_isRoot.mpr h0)
  have hu : IsUnit (aeval B q) := by
    by_cases hd : 0 < q.degree
    · by_contra hnu
      have hmem : (0 : ℂ) ∈ spectrum ℂ (aeval B q) := (spectrum.zero_mem_iff ℂ).mpr hnu
      rw [spectrum.map_polynomial_aeval_of_degree_pos B q hd] at hmem
      obtain ⟨k, hk, hk0⟩ := hmem
      have hk' := hs hk
      simp only [Set.mem_singleton_iff] at hk'
      subst hk'
      exact hq0 hk0
    · have hC : q = C (q.coeff 0) := eq_C_of_degree_le_zero (not_lt.mp hd)
      rw [hC] at hq0 ⊢
      rw [eval_C] at hq0
      rw [aeval_C]
      exact (IsUnit.mk0 _ hq0).map (algebraMap ℂ R)
  refine ⟨p.rootMultiplicity 0, ?_⟩
  rw [hpq] at h
  simp only [map_mul, map_pow, aeval_X, map_zero, sub_zero] at h
  exact (hu.mul_left_eq_zero).mp h

end OMA78164

open OMA78164 in
theorem OMA.solution : type_of% @OMA.S_mo_78164.main := by
  intro H _ _ _ A hspec hfin
  have hAs : ContinuousLinearMap.adjoint A = star A := rfl
  rw [hAs] at hfin
  have hA : A ∈ NonUnitalAlgebra.adjoin ℂ ({A, star A} : Set (H →L[ℂ] H)) :=
    NonUnitalAlgebra.subset_adjoin ℂ (by simp)
  have hAs' : star A ∈ NonUnitalAlgebra.adjoin ℂ ({A, star A} : Set (H →L[ℂ] H)) :=
    NonUnitalAlgebra.subset_adjoin ℂ (by simp)
  -- step 1: every real parameter is bad for some degree
  have h1 : ∀ r : ℝ, ∃ n, Bad (A + star A) (Complex.I • (star A - A)) n (r : ℂ) := by
    intro r
    have hmem : (A + star A) + (r : ℂ) • (Complex.I • (star A - A)) ∈
        NonUnitalAlgebra.adjoin ℂ ({A, star A} : Set (H →L[ℂ] H)) :=
      add_mem (add_mem hA hAs')
        (SMulMemClass.smul_mem _ (SMulMemClass.smul_mem _ (sub_mem hAs' hA)))
    have hsa : IsSelfAdjoint ((A + star A) + (r : ℂ) • (Complex.I • (star A - A))) := by
      unfold IsSelfAdjoint
      simp only [star_add, star_smul, star_sub, star_star, RCLike.star_def, Complex.conj_ofReal,
        Complex.conj_I]
      module
    have hf := hfin _ hmem
    have hp0 : aeval ((A + star A) + (r : ℂ) • (Complex.I • (star A - A)))
        (∏ μ ∈ hf.toFinset, (X - C μ)) = 0 := by
      rw [← cfc_polynomial _ _ (ha := hsa.isStarNormal)]
      rw [cfc_congr (g := fun _ => (0 : ℂ))]
      · exact cfc_zero ℂ _
      · intro z hz
        simp only [eval_prod, eval_sub, eval_X, eval_C]
        exact Finset.prod_eq_zero (i := z) (by simpa using hz) (by simp)
    have hpne : (∏ μ ∈ hf.toFinset, (X - C μ) : ℂ[X]) ≠ 0 :=
      (monic_prod_of_monic _ _ (fun μ _ => monic_X_sub_C μ)).ne_zero
    exact ⟨_, bad_of_poly _ _ _ _ hpne hp0⟩
  -- step 2: one degree is bad for infinitely many parameters
  obtain ⟨n, hn⟩ : ∃ n, {t : ℂ | Bad (A + star A) (Complex.I • (star A - A)) n t}.Infinite := by
    by_contra hcon
    push Not at hcon
    apply Cardinal.not_countable_real
    have hsub : (Set.univ : Set ℝ) ⊆ ⋃ n : ℕ, (fun r : ℝ => (r : ℂ)) ⁻¹'
        {t : ℂ | Bad (A + star A) (Complex.I • (star A - A)) n t} := by
      intro r _
      obtain ⟨n, hn⟩ := h1 r
      exact Set.mem_iUnion.mpr ⟨n, hn⟩
    refine Set.Countable.mono hsub (Set.countable_iUnion fun n => ?_)
    exact (Set.Finite.preimage (Complex.ofReal_injective.injOn)
      (hcon n)).countable
  -- step 3: transfer to the parameter i, where the operator is 2 A
  obtain ⟨c, hc0, hc⟩ := bad_all _ _ n hn Complex.I
  have hT : (A + star A) + Complex.I • (Complex.I • (star A - A)) = (2 : ℂ) • A := by
    rw [smul_smul, Complex.I_mul_I]
    module
  rw [hT] at hc
  obtain ⟨p, hp, hpA⟩ := poly_of_sum A n (fun j => c j * 2 ^ (j : ℕ))
    (by
      intro h0
      apply hc0
      funext j
      have hj := congrFun h0 j
      simpa using hj)
    (by simpa [_root_.smul_pow, smul_smul] using hc)
  exact nilp A hspec p hp hpA
