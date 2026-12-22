import OMAStatements.S_mo_405753
import Mathlib

namespace OMA.Pre405753
open OMA.S_mo_405753

/-- A vector supported on two coordinates. -/
def wv {n : ℕ} (i0 i1 : Fin n) (α β : ℝ) : Fin n → ℝ :=
  fun i => if i = i0 then α else if i = i1 then β else 0

theorem Q_wv {n : ℕ} (i0 i1 : Fin n) (h : i0 ≠ i1) (α β : ℝ) :
    Q n (wv i0 i1 α β) = α ^ 2 + β ^ 2 := by
  rw [Q, QuadraticMap.weightedSumSquares_apply, Fintype.sum_eq_add i0 i1 h]
  · simp [wv, h.symm]; ring
  · intro c hc
    simp [wv, hc.1, hc.2]

theorem polar_wv {n : ℕ} (i0 i1 : Fin n) (h : i0 ≠ i1) (α β : ℝ) (v : Fin n → ℝ) :
    QuadraticMap.polar (Q n) v (wv i0 i1 α β) = 2 * (v i0 * α + v i1 * β) := by
  rw [QuadraticMap.polar, Q, QuadraticMap.weightedSumSquares_apply,
    QuadraticMap.weightedSumSquares_apply, QuadraticMap.weightedSumSquares_apply,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Fintype.sum_eq_add i0 i1 h]
  · simp [wv, h.symm]; ring
  · intro c hc
    simp [wv, hc.1, hc.2]

theorem exists_w (n : ℕ) (hn : 3 ≤ n) (v : Fin n → ℝ) :
    ∃ w : Fin n → ℝ, QuadraticMap.polar (Q n) v w = 0 ∧ Q n w ≠ 0 := by
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  by_cases hv : v ⟨0, by omega⟩ = 0 ∧ v ⟨1, by omega⟩ = 0
  · refine ⟨wv ⟨0, by omega⟩ ⟨1, by omega⟩ 1 0, ?_, ?_⟩
    · rw [polar_wv _ _ h01, hv.1]; ring
    · rw [Q_wv _ _ h01]; norm_num
  · refine ⟨wv ⟨0, by omega⟩ ⟨1, by omega⟩ (v ⟨1, by omega⟩) (-v ⟨0, by omega⟩), ?_, ?_⟩
    · rw [polar_wv _ _ h01]; ring
    · rw [Q_wv _ _ h01]
      intro h
      apply hv
      constructor <;> nlinarith [sq_nonneg (v ⟨0, by omega⟩), sq_nonneg (v ⟨1, by omega⟩)]

/-- The linear-algebra core: an involution with an anticommuting injective partner has
eigenspaces of equal dimension. -/
theorem core (N : ℕ) (A B : Matrix (Fin N) (Fin N) ℂ) (hAA : A * A = 1)
    (hAB : A * B = -(B * A)) (hB : Function.Injective (Matrix.toLin' B)) :
    2 * Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (A - 1))) = N := by
  have hP : ∀ x, x ∈ LinearMap.ker (Matrix.toLin' (A - 1)) ↔ A.mulVec x = x := by
    intro x
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
  have hM : ∀ x, x ∈ LinearMap.ker (Matrix.toLin' (A + 1)) ↔ A.mulVec x = -x := by
    intro x
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.add_mulVec, Matrix.one_mulVec,
      add_eq_zero_iff_eq_neg]
  have hAAx : ∀ x, A.mulVec (A.mulVec x) = x := by
    intro x
    rw [Matrix.mulVec_mulVec, hAA, Matrix.one_mulVec]
  have hABx : ∀ x, A.mulVec (B.mulVec x) = -(B.mulVec (A.mulVec x)) := by
    intro x
    rw [Matrix.mulVec_mulVec, hAB, Matrix.neg_mulVec, Matrix.mulVec_mulVec]
  have hcompl : IsCompl (LinearMap.ker (Matrix.toLin' (A - 1)))
      (LinearMap.ker (Matrix.toLin' (A + 1))) := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · rw [eq_bot_iff]
      rintro x ⟨h1, h2⟩
      rw [SetLike.mem_coe, hP] at h1
      rw [SetLike.mem_coe, hM] at h2
      rw [Submodule.mem_bot]
      have h3 : x = -x := h1.symm.trans h2
      exact self_eq_neg.mp h3
    · rw [eq_top_iff]
      intro x _
      rw [Submodule.mem_sup]
      refine ⟨(1 / 2 : ℂ) • (x + A.mulVec x), ?_, (1 / 2 : ℂ) • (x - A.mulVec x), ?_, ?_⟩
      · rw [hP, Matrix.mulVec_smul, Matrix.mulVec_add, hAAx, add_comm]
      · rw [hM, Matrix.mulVec_smul, Matrix.mulVec_sub, hAAx, ← smul_neg, neg_sub]
      · rw [← smul_add]
        have : x + A.mulVec x + (x - A.mulVec x) = (2 : ℂ) • x := by rw [two_smul]; abel
        rw [this, smul_smul]
        norm_num
  have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
  rw [Module.finrank_fin_fun] at hsum
  have h1 : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (A - 1))) ≤
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (A + 1))) := by
    rw [(Submodule.equivMapOfInjective _ hB (LinearMap.ker (Matrix.toLin' (A - 1)))).finrank_eq]
    apply Submodule.finrank_mono
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, hP] at hx
    rw [hM, Matrix.toLin'_apply, hABx, hx]
  have h2 : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (A + 1))) ≤
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (A - 1))) := by
    rw [(Submodule.equivMapOfInjective _ hB (LinearMap.ker (Matrix.toLin' (A + 1)))).finrank_eq]
    apply Submodule.finrank_mono
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, hM] at hx
    rw [hP, Matrix.toLin'_apply, hABx, hx, Matrix.mulVec_neg, neg_neg]
  omega

end OMA.Pre405753

open OMA.S_mo_405753 OMA.Pre405753 in
theorem OMA.solution : type_of% @OMA.S_mo_405753.main := by
  intro n N hn ρ v hv
  obtain ⟨w, hpol, hQw⟩ := exists_w n hn v
  have hQv : Q n v = 1 := by
    calc Q n v = ∑ i, v i ^ 2 := by
          rw [Q, QuadraticMap.weightedSumSquares_apply]
          exact Finset.sum_congr rfl (fun i _ => by rw [one_smul, sq])
      _ = 1 := hv
  have hAA : ρ (CliffordAlgebra.ι (Q n) v) * ρ (CliffordAlgebra.ι (Q n) v) = 1 := by
    rw [← map_mul ρ, CliffordAlgebra.ι_sq_scalar, hQv, map_one, map_one]
  have hAB : ρ (CliffordAlgebra.ι (Q n) v) * ρ (CliffordAlgebra.ι (Q n) w) =
      -(ρ (CliffordAlgebra.ι (Q n) w) * ρ (CliffordAlgebra.ι (Q n) v)) := by
    rw [← map_mul ρ, ← map_mul ρ, ← map_neg ρ]
    congr 1
    rw [CliffordAlgebra.ι_mul_ι_comm, hpol, map_zero, zero_sub]
  have hBB : ρ (CliffordAlgebra.ι (Q n) w) * ρ (CliffordAlgebra.ι (Q n) w) =
      algebraMap ℝ _ (Q n w) := by
    rw [← map_mul ρ, CliffordAlgebra.ι_sq_scalar, AlgHom.commutes]
  have hB : Function.Injective (Matrix.toLin' (ρ (CliffordAlgebra.ι (Q n) w))) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [Matrix.toLin'_apply] at hx
    have h1 : (ρ (CliffordAlgebra.ι (Q n) w) * ρ (CliffordAlgebra.ι (Q n) w)).mulVec x = 0 := by
      rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
    rw [hBB, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
    exact (smul_eq_zero.mp h1).resolve_left hQw
  exact core N _ _ hAA hAB hB
