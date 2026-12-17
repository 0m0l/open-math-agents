import OMAStatements.S_mo_402953
import Mathlib

-- Problem: mo-402953
-- Upstream: https://mathoverflow.net/questions/402953
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_402953
namespace OMA.Aux_mo_402953
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K] (F : FusionDatum I)

lemma rot (a b c : I) : F.coeff a b c = F.coeff b (F.dual c) (F.dual a) := by
  have h := F.assoc a b (F.dual c) F.unit
  have e (r : I) : a = F.dual r ↔ r = F.dual a := by
    constructor <;> intro t <;> rw [t, F.dual_dual]
  simpa [F.frobenius_unit, F.dual_dual, e] using h

lemma central (a k : I) :
    ∑ r, (∑ i, F.coeff i (F.dual i) r) * F.coeff a r k =
    ∑ r, (∑ i, F.coeff i (F.dual i) r) * F.coeff r a k := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun r i => F.coeff i (F.dual i) r * F.coeff r a k)]
  simp_rw [← F.assoc a, F.assoc _ _ a]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro r _
  apply Fintype.sum_equiv (show Function.Involutive F.dual from F.dual_dual).toPerm
  intro i
  change _ = F.coeff (F.dual r) a (F.dual i) * F.coeff r (F.dual i) k
  rw [rot F a i r, rot F i (F.dual r) (F.dual a), F.dual_dual]

lemma leftB (a : I) (x : I → K) (k : I) :
    fMul F (fBasis a) x k = ∑ j, x j * (F.coeff a j k : K) := by
  simp [fMul, fBasis, ite_mul]

lemma pair (a : I) (x : I → K) :
    fTrace F (fMul F (fBasis (F.dual a)) x) = x a := by
  have inj : Function.Injective F.dual := (show Function.Involutive F.dual from F.dual_dual).injective
  simp [fTrace, leftB, F.frobenius_unit, inj.eq_iff]

lemma cas (k : I) : (fCasimir F k : K) = ↑(∑ i, F.coeff i (F.dual i) k) := by
  simp [fCasimir, leftB, fBasis, ite_mul]

lemma comm (x : I → K) : fMul F x (fCasimir F) = fMul F (fCasimir F) x := by
  funext k
  unfold fMul
  rw [Finset.sum_comm (f := fun i j => fCasimir F i * x j * (F.coeff i j k : K))]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [mul_comm (fCasimir F _ : K) (x a), mul_assoc, ← Finset.mul_sum, cas]
  congr 1
  simpa using congrArg (Nat.cast : ℕ → K) (central F a k)

lemma oneD (χ : FusionChar F (K := K)) (E : Summand1D F χ) :
    formalCodegree1 F E = ∑ i, χ.val i * χ.val (F.dual i) := by
  have h (i : I) : E.idem i = χ.val (F.dual i) * fTrace F E.idem := by
    rw [← pair F i E.idem, E.absorb_left]
    simp [fTrace, fSmul, charEval, fBasis, ite_mul]
  apply inv_eq_of_mul_eq_one_right
  rw [Finset.mul_sum, ← E.eval_eq_one]
  unfold charEval
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h i]
  ring

lemma assocB (a : I) (x y : I → K) :
    fMul F (fMul F (fBasis a) x) y = fMul F (fBasis a) (fMul F x y) := by
  funext k
  rw [leftB]
  change (∑ r, ∑ t, fMul F (fBasis a) x r * y t * (F.coeff r t k : K)) = _
  simp_rw [leftB]
  simp only [fMul, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun r j => ∑ t, x j * y t * (F.coeff j t r : K) * F.coeff a r k)]
  conv_lhs =>
    arg 2
    ext t
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm (f := fun r t => x j * y t * (F.coeff j t r : K) * F.coeff a r k)]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp_rw [mul_right_comm (x j) (_ : K) (y t), mul_assoc, ← Finset.mul_sum]
  have h := congrArg (Nat.cast : ℕ → K) (F.assoc a j t k)
  push_cast at h
  rw [h]

variable {F} {d : ℕ} (B : MatrixBlock F d (K := K))

def rep : (I → K) →ₗ[K] Matrix (Fin d) (Fin d) K where
  toFun := B.rho
  map_add' := B.rho_add
  map_smul' := B.rho_smul

lemma expand (x : I → K) : B.rho x = ∑ i, x i • B.rho (fBasis i) := by
  have h : x = ∑ i, x i • (fBasis i : I → K) := by
    funext k
    simp [Finset.sum_apply, fBasis]
  change rep B x = ∑ i, x i • rep B (fBasis i)
  conv_lhs => rw [h, map_sum]
  simp

lemma entry (i : I) (s q : Fin d) :
    B.rho (fBasis (F.dual i)) q s = B.codegree * B.sigma (Matrix.single s q 1) i := by
  have h := B.trace_formula (fMul F (fBasis (F.dual i)) (B.sigma (Matrix.single s q 1)))
  rw [assocB, B.sigma_idem, pair, B.rho_mul, B.rho_sigma] at h
  simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, ite_and] using h.symm

lemma block : B.rho (fCasimir F) = ((d : K) * B.codegree) • (1 : Matrix (Fin d) (Fin d) K) := by
  have hc : B.rho (fCasimir F) =
      ∑ i, B.rho (fBasis i) * B.rho (fBasis (F.dual i)) := by
    have e : (fCasimir F : I → K) = ∑ i, fMul F (fBasis i) (fBasis (F.dual i)) := by
      funext k
      simp only [fCasimir, Finset.sum_apply]
    rw [e]
    change rep B _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => B.rho_mul _ _
  rw [hc]
  ext p s
  simp only [Matrix.sum_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  have h (q : Fin d) : (∑ i, B.rho (fBasis i) p q * B.rho (fBasis (F.dual i)) q s) =
      B.codegree * (1 : Matrix (Fin d) (Fin d) K) p s := by
    have e := B.rho_sigma (Matrix.single s q 1)
    rw [expand B] at e
    have v := congrArg (fun M : Matrix (Fin d) (Fin d) K => M p q) e
    simp [Matrix.sum_apply, Matrix.single_apply, eq_comm] at v
    simp_rw [entry B, mul_comm (B.rho (fBasis _) p q), mul_assoc, ← Finset.mul_sum]
    rw [← v]
    simp [Matrix.one_apply]
  simp_rw [h]
  simp [mul_assoc]

end OMA.Aux_mo_402953
open OMA.Aux_mo_402953

theorem OMA.solution : type_of% @OMA.S_mo_402953.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro I _ _ F K _ x
    exact comm F x
  · intro I _ _ F K _ χ E
    exact oneD F χ E
  · intro I _ _ F χ E hp
    constructor
    · exact Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _) ⟨F.unit,
        Finset.mem_univ _, by simp [χ.unit_eq]⟩
    · rw [oneD, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hp, Complex.normSq_eq_conj_mul_self]
      exact mul_comm _ _
  · intro I _ _ F K _ d B
    exact block B
  · intro G _ _ _ K _ _
    constructor
    · funext k
      rw [cas]
      simp [groupFusionDatum, fSmul, fBasis, eq_comm]
    · simp [formalCodegree1, fTrace, trivialGroupSummand]
