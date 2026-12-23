import OMAStatements.S_mo_490183
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

namespace SchattenApprox

open OMA.S_mo_490183

universe u v w

variable {E : Type u} {F : Type v} {G : Type w}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [InnerProductSpace ℂ G]

private def q34 (A : E →L[ℂ] F) (n : ℕ) : Set ℝ :=
  {r | ∃ B : E →L[ℂ] F, LinearMap.rank B.toLinearMap ≤ (n : Cardinal) ∧ r = ‖A - B‖}

private theorem q35 (A : E →L[ℂ] F) (n : ℕ) : (q34 A n).Nonempty := by
  refine ⟨‖A‖, 0, ?_, by simp⟩
  change LinearMap.rank (0 : E →ₗ[ℂ] F) ≤ (n : Cardinal)
  simp

private theorem q36 (A : E →L[ℂ] F) (n : ℕ) : BddBelow (q34 A n) :=
  ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr.symm ▸ norm_nonneg _⟩

theorem q37 (A : E →L[ℂ] F) (n : ℕ) :
    0 ≤ approximationNumber A n :=
  le_csInf (q35 A n) fun _ ⟨_, _, hr⟩ ↦ hr.symm ▸ norm_nonneg _

theorem q38 (A B : E →L[ℂ] F) {n : ℕ}
    (hB : LinearMap.rank B.toLinearMap ≤ (n : Cardinal)) :
    approximationNumber A n ≤ ‖A - B‖ :=
  csInf_le (q36 A n) ⟨B, hB, rfl⟩

theorem q39 (A : E →L[ℂ] F) (n : ℕ) (r : ℝ)
    (h : ∀ B : E →L[ℂ] F, LinearMap.rank B.toLinearMap ≤ (n : Cardinal) → r ≤ ‖A - B‖) :
    r ≤ approximationNumber A n :=
  le_csInf (q35 A n) fun _ ⟨B, hB, hr⟩ ↦ hr.symm ▸ h B hB

theorem q40 (A : E →L[ℂ] F) (n : ℕ) (r : ℝ)
    (h : approximationNumber A n < r) :
    ∃ B : E →L[ℂ] F, LinearMap.rank B.toLinearMap ≤ (n : Cardinal) ∧ ‖A - B‖ < r := by
  obtain ⟨s, ⟨B, hB, rfl⟩, hs⟩ := exists_lt_of_csInf_lt (q35 A n) h
  exact ⟨B, hB, hs⟩

theorem q41 (A B : E →L[ℂ] F) (n : ℕ) :
    approximationNumber A n ≤ approximationNumber B n + ‖A - B‖ := by
  apply (sub_le_iff_le_add).mp
  refine q39 B n _ fun C hC ↦ ?_
  have htri : ‖A - C‖ ≤ ‖A - B‖ + ‖B - C‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (A - B) (B - C)
  linarith [q38 A C hC]

theorem q42 (A B : E →L[ℂ] F) (n : ℕ) :
    |approximationNumber A n - approximationNumber B n| ≤ ‖A - B‖ := by
  have h₁ := q41 A B n
  have h₂ := q41 B A n
  rw [norm_sub_rev] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem q43 (n : ℕ) :
    LipschitzWith 1 (fun A : E →L[ℂ] F ↦ approximationNumber A n) := by
  refine LipschitzWith.of_dist_le_mul fun A B ↦ ?_
  simpa [Real.dist_eq, dist_eq_norm] using q42 A B n

theorem q44 (A : E →L[ℂ] F) (P : G →L[ℂ] E)
    (hP : ‖P‖ ≤ 1) (n : ℕ) :
    approximationNumber (A.comp P) n ≤ approximationNumber A n := by
  refine q39 A n _ fun B hB ↦ ?_
  have hBP : LinearMap.rank (B.comp P).toLinearMap ≤ (n : Cardinal) :=
    (LinearMap.rank_comp_le_left P.toLinearMap B.toLinearMap).trans hB
  calc
    approximationNumber (A.comp P) n ≤ ‖A.comp P - B.comp P‖ :=
      q38 _ _ hBP
    _ = ‖(A - B).comp P‖ := by congr 1
    _ ≤ ‖A - B‖ * ‖P‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖A - B‖ := by simpa using mul_le_mul_of_nonneg_left hP (norm_nonneg (A - B))

theorem q45 (A : E →L[ℂ] F) (P : F →L[ℂ] G)
    (hP : ‖P‖ ≤ 1) (n : ℕ) :
    approximationNumber (P.comp A) n ≤ approximationNumber A n := by
  refine q39 A n _ fun B hB ↦ ?_
  have hPB : LinearMap.rank (P.comp B).toLinearMap ≤ (n : Cardinal) := by
    apply Cardinal.lift_le_nat_iff.mp
    exact (LinearMap.lift_rank_comp_le_right B.toLinearMap P.toLinearMap).trans
      (Cardinal.lift_le_nat_iff.mpr hB)
  calc
    approximationNumber (P.comp A) n ≤ ‖P.comp A - P.comp B‖ :=
      q38 _ _ hPB
    _ = ‖P.comp (A - B)‖ := by rw [ContinuousLinearMap.comp_sub]
    _ ≤ ‖P‖ * ‖A - B‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖A - B‖ := by simpa using mul_le_mul_of_nonneg_right hP (norm_nonneg (A - B))

theorem q46 (A : E →L[ℂ] F)
    (j : F →L[ℂ] G) (P : G →L[ℂ] F) (hj : ‖j‖ ≤ 1) (hP : ‖P‖ ≤ 1)
    (hPj : P.comp j = ContinuousLinearMap.id ℂ F) (n : ℕ) :
    approximationNumber (j.comp A) n = approximationNumber A n := by
  refine le_antisymm (q45 A j hj n) ?_
  have h := q45 (j.comp A) P hP n
  simpa [← ContinuousLinearMap.comp_assoc, hPj] using h

theorem q47 (A : E →L[ℂ] F)
    (j : E →L[ℂ] G) (P : G →L[ℂ] E) (hj : ‖j‖ ≤ 1) (hP : ‖P‖ ≤ 1)
    (hPj : P.comp j = ContinuousLinearMap.id ℂ E) (n : ℕ) :
    approximationNumber (A.comp P) n = approximationNumber A n := by
  refine le_antisymm (q44 A P hP n) ?_
  have h := q44 (A.comp P) j hj n
  simpa [ContinuousLinearMap.comp_assoc, hPj] using h

theorem q48 (A : E →L[ℂ] F) (P : G →L[ℂ] E)
    (hP : ‖P‖ ≤ 1) {p : ℝ} (hp : 0 ≤ p) :
    schattenPower p (A.comp P) ≤ schattenPower p A :=
  ENNReal.tsum_le_tsum fun n ↦ ENNReal.ofReal_le_ofReal <|
    Real.rpow_le_rpow (q37 _ _) (q44 A P hP n) hp

theorem q49 (A : E →L[ℂ] F)
    (j : F →L[ℂ] G) (P : G →L[ℂ] F) (hj : ‖j‖ ≤ 1) (hP : ‖P‖ ≤ 1)
    (hPj : P.comp j = ContinuousLinearMap.id ℂ F) (p : ℝ) :
    schattenPower p (j.comp A) = schattenPower p A := by
  unfold schattenPower
  simp_rw [q46 A j P hj hP hPj]

theorem q50 (A : E →L[ℂ] F)
    (j : E →L[ℂ] G) (P : G →L[ℂ] E) (hj : ‖j‖ ≤ 1) (hP : ‖P‖ ≤ 1)
    (hPj : P.comp j = ContinuousLinearMap.id ℂ E) (p : ℝ) :
    schattenPower p (A.comp P) = schattenPower p A := by
  unfold schattenPower
  simp_rw [q47 A j P hj hP hPj]

theorem q51 (A : E →L[ℂ] F) {p ε : ℝ}
    (hp : 0 < p) (hε : 0 < ε) (hfinite : schattenPower p A ≠ ⊤) :
    ∃ (n : ℕ) (B : E →L[ℂ] F),
      LinearMap.rank B.toLinearMap ≤ (n : Cardinal) ∧ ‖A - B‖ < ε := by
  have hexists : ∃ n : ℕ, approximationNumber A n < ε := by
    by_contra! h
    have hc : ENNReal.ofReal (ε ^ p) ≠ 0 :=
      ne_of_gt (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hε _))
    have htop : ⊤ ≤ schattenPower p A := calc
      ⊤ = ∑' _ : ℕ, ENNReal.ofReal (ε ^ p) := (ENNReal.tsum_const_eq_top_of_ne_zero hc).symm
      _ ≤ schattenPower p A :=
        ENNReal.tsum_le_tsum fun n ↦ ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hε.le (h n) hp.le)
    exact hfinite (top_unique htop)
  obtain ⟨n, hn⟩ := hexists
  obtain ⟨B, hB, hnorm⟩ := q40 A n ε hn
  exact ⟨n, B, hB, hnorm⟩

end SchattenApprox

namespace SchattenApprox

open OMA.S_mo_490183 InnerProductSpace
open scoped InnerProductSpace

universe u v w

variable {E : Type u} {F : Type v} {ι : Type w}
  [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ E] [InnerProductSpace ℂ F]
  [CompleteSpace E] [CompleteSpace F]

private theorem q52 (B : E →L[ℂ] F) (n : ℕ)
    (hB : LinearMap.rank B.toLinearMap ≤ (n : Cardinal)) :
    FiniteDimensional ℂ (LinearMap.range B.adjoint.toLinearMap) := by
  let W := LinearMap.range B.toLinearMap
  letI : FiniteDimensional ℂ W := Module.rank_lt_aleph0_iff.mp
    (hB.trans_lt Cardinal.natCast_lt_aleph0)
  have hfac : W.subtypeL.comp B.rangeRestrict = B := rfl
  have hadj : B.adjoint = B.rangeRestrict.adjoint.comp W.orthogonalProjectionOnto := by
    conv_lhs => rw [← hfac]
    rw [ContinuousLinearMap.adjoint_comp, Submodule.adjoint_subtypeL]
  rw [hadj]
  apply Submodule.finiteDimensional_of_le
    (S₂ := LinearMap.range B.rangeRestrict.adjoint.toLinearMap)
  rintro _ ⟨y, rfl⟩
  exact ⟨W.orthogonalProjectionOnto y, rfl⟩

/-- All operators can share one finite-dimensional domain compression, with any
prescribed positive operator norm error. -/
theorem q53 [Finite ι] (A : ι → E →L[ℂ] F) {p ε : ℝ}
    (hp : 0 < p) (hε : 0 < ε) (hfinite : ∀ i, schattenPower p (A i) ≠ ⊤) :
    ∃ (U : Submodule ℂ E) (hU : FiniteDimensional ℂ U),
      letI := hU
      ∀ i, ‖A i - (A i).comp U.starProjection‖ < ε := by
  classical
  choose n B hBr hBA using fun i =>
    q51 (A i) hp (by linarith : 0 < ε/2) (hfinite i)
  let Ui (i : ι) := LinearMap.range (B i).adjoint.toLinearMap
  letI (i : ι) : FiniteDimensional ℂ (Ui i) := q52 _ _ (hBr i)
  let U := ⨆ i, Ui i
  have hU : FiniteDimensional ℂ U := Submodule.finiteDimensional_iSup _
  refine ⟨U, hU, ?_⟩
  letI := hU
  intro i
  have hfix : (B i).comp U.starProjection = B i := by
    ext x
    apply ext_inner_left ℂ
    intro z
    have hz : (B i).adjoint z ∈ U := (le_iSup Ui i) (LinearMap.mem_range_self _ z)
    have ho := Submodule.inner_right_of_mem_orthogonal hz (U.sub_starProjection_mem_orthogonal x)
    rw [inner_sub_right, (B i).adjoint_inner_left, (B i).adjoint_inner_left] at ho
    exact (sub_eq_zero.mp ho).symm
  have hnorm : ‖((A i) - (B i)).comp U.starProjection‖ ≤ ‖A i - B i‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by simpa using mul_le_mul_of_nonneg_left U.starProjection_norm_le (norm_nonneg (A i - B i)))
  have hc : A i - (A i).comp U.starProjection =
      (A i - B i) - (A i - B i).comp U.starProjection := by
    rw [ContinuousLinearMap.sub_comp, hfix]
    abel
  rw [hc]
  exact (norm_sub_le _ _).trans_lt (by linarith [hBA i])

/-- One common target space contains all images of a common domain subspace. -/
noncomputable def q54 (A : ι → E →L[ℂ] F) (U : Submodule ℂ E) : Submodule ℂ F :=
  ⨆ i, LinearMap.range ((A i).comp U.subtypeL).toLinearMap

instance finiteDimensional_finiteTarget [Finite ι] (A : ι → E →L[ℂ] F) (U : Submodule ℂ E)
    [FiniteDimensional ℂ U] : FiniteDimensional ℂ (q54 A U) := by
  unfold q54
  infer_instance

/-- The restriction to the common domain, taking values in its common target. -/
noncomputable def q55 (A : ι → E →L[ℂ] F) (U : Submodule ℂ E)
    (i : ι) : U →L[ℂ] q54 A U :=
  ((A i).comp U.subtypeL).codRestrict _ fun x ↦
    (le_iSup (fun j ↦ LinearMap.range ((A j).comp U.subtypeL).toLinearMap) i)
      (LinearMap.mem_range_self _ x)

theorem q56 (A : ι → E →L[ℂ] F) (U : Submodule ℂ E)
    (horth : ∀ i j, i ≠ j → ∀ x y, ⟪A i x, A j y⟫_ℂ = 0) :
    ∀ i j, i ≠ j → ∀ x y, ⟪q55 A U i x, q55 A U j y⟫_ℂ = 0 := by
  intro i j hij x y
  exact horth i j hij x y

/-- Embedding a compressed target and extending by zero on the domain
orthogonal complement preserve Schatten power. -/
theorem q57 (U : Submodule ℂ E) (V : Submodule ℂ F)
    [CompleteSpace U] [CompleteSpace V] (B : U →L[ℂ] V) (p : ℝ) :
    schattenPower p (V.subtypeL.comp (B.comp U.orthogonalProjectionOnto)) =
      schattenPower p B := by
  have hU : U.orthogonalProjectionOnto.comp U.subtypeL = ContinuousLinearMap.id ℂ U := by
    ext x
    simp
  have hV : V.orthogonalProjectionOnto.comp V.subtypeL = ContinuousLinearMap.id ℂ V := by
    ext x
    simp
  rw [q49 _ _ _ V.norm_subtypeL_le
    V.orthogonalProjectionOnto_norm_le hV,
    q50 B _ _ U.norm_subtypeL_le
    U.orthogonalProjectionOnto_norm_le hU]

theorem q58 [Finite ι] (A : ι → E →L[ℂ] F)
    (U : Submodule ℂ E) [FiniteDimensional ℂ U] {κ : Type*} (s : Finset κ) (index : κ → ι)
    (p : ℝ) :
    schattenPower p (∑ i ∈ s, (A (index i)).comp U.starProjection) =
      schattenPower p (∑ i ∈ s, q55 A U (index i)) := by
  rw [← q57 U (q54 A U) _ p]
  congr 1
  ext x
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sum_apply]
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

end SchattenApprox

namespace SchattenApprox

open OMA.S_mo_490183 InnerProductSpace
open scoped InnerProductSpace

universe u v

variable {E : Type u} {F : Type v}
  [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ E] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

private noncomputable def q59 (A : E →L[ℂ] F) :
    OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E :=
  A.toLinearMap.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl

private noncomputable def q60 (A : E →L[ℂ] F) :
    Fin (Module.finrank ℂ E) → ℝ :=
  A.toLinearMap.isSymmetric_adjoint_comp_self.eigenvalues rfl

private theorem q61 (A : E →L[ℂ] F) : Antitone (q60 A) :=
  A.toLinearMap.isSymmetric_adjoint_comp_self.eigenvalues_antitone rfl

private theorem q62 (A : E →L[ℂ] F) (x : E) :
    ‖A x‖ ^ 2 = ∑ i, q60 A i * ‖⟪q59 A i, x⟫_ℂ‖ ^ 2 := by
  have he (i : Fin (Module.finrank ℂ E)) :
      ⟪q59 A i, (A.adjoint.comp A) x⟫_ℂ =
        (q60 A i : ℂ) * ⟪q59 A i, x⟫_ℂ := by
    let T := A.toLinearMap.adjoint.comp A.toLinearMap
    have hT : (A.adjoint.comp A) x = T x := by
      unfold T
      rw [LinearMap.comp_apply, ContinuousLinearMap.adjoint_toLinearMap]
      rfl
    rw [hT, ← (q59 A).repr_apply_apply (T x) i, ← (q59 A).repr_apply_apply x i]
    unfold q59 q60 T
    exact A.toLinearMap.isSymmetric_adjoint_comp_self.eigenvectorBasis_apply_self_apply rfl x i
  rw [A.apply_norm_sq_eq_inner_adjoint_right]
  change (⟪x, (A.adjoint.comp A) x⟫_ℂ).re = _
  rw [← (q59 A).sum_inner_mul_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [he i]
  have hn : ‖⟪x, q59 A i⟫_ℂ‖ = ‖⟪q59 A i, x⟫_ℂ‖ := by
    rw [← inner_conj_symm x (q59 A i), RCLike.norm_conj]
  rw [mul_left_comm, Complex.re_ofReal_mul]
  change q60 A i * RCLike.re (⟪x, q59 A i⟫_ℂ * ⟪q59 A i, x⟫_ℂ) = _
  rw [inner_mul_symm_re_eq_norm, norm_mul, hn, pow_two]

private theorem q63 (A : E →L[ℂ] F) {n : ℕ}
    (hn : n < Module.finrank ℂ E) (x : E)
    (hx : ∀ i : Fin (Module.finrank ℂ E), i.val < n → ⟪q59 A i, x⟫_ℂ = 0) :
    ‖A x‖ ≤ A.toLinearMap.singularValues n * ‖x‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (A.toLinearMap.singularValues_nonneg _) (norm_nonneg _))
  rw [mul_pow, A.toLinearMap.sq_singularValues_of_lt rfl hn, q62,
    ← (q59 A).sum_sq_norm_inner_right x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : i.val < n
  · simp [hx i hi]
  · exact mul_le_mul_of_nonneg_right
      (q61 A (show (⟨n, hn⟩ : Fin (Module.finrank ℂ E)) ≤ i from
        Nat.le_of_not_gt hi)) (sq_nonneg _)

private theorem q64 (A : E →L[ℂ] F) {n : ℕ}
    (hn : n < Module.finrank ℂ E) (x : E)
    (hx : ∀ i : Fin (Module.finrank ℂ E), n < i.val → ⟪q59 A i, x⟫_ℂ = 0) :
    A.toLinearMap.singularValues n * ‖x‖ ≤ ‖A x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, A.toLinearMap.sq_singularValues_of_lt rfl hn, q62,
    ← (q59 A).sum_sq_norm_inner_right x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : n < i.val
  · simp [hx i hi]
  · exact mul_le_mul_of_nonneg_right
      (q61 A (show i ≤ (⟨n, hn⟩ : Fin (Module.finrank ℂ E)) from
        Nat.le_of_not_gt hi)) (sq_nonneg _)

private def q65 {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ E)
    {n : ℕ} (hn : n ≤ d) : Submodule ℂ E :=
  Submodule.span ℂ (Set.range fun i : Fin n ↦ b (Fin.castLE hn i))

omit [FiniteDimensional ℂ E] in
private theorem q66 {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ E)
    {n : ℕ} (hn : n ≤ d) : Module.finrank ℂ (q65 b hn) = n := by
  change Module.finrank ℂ (Submodule.span ℂ (Set.range (⇑b ∘ Fin.castLE hn))) = n
  rw [finrank_span_eq_card (b.orthonormal.linearIndependent.comp _ (Fin.castLE_injective hn)),
    Fintype.card_fin]

omit [FiniteDimensional ℂ E] in
private theorem q67 {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ E)
    {n : ℕ} (hn : n ≤ d) (i : Fin d) (hi : i.val < n) : b i ∈ q65 b hn := by
  apply Submodule.subset_span
  exact ⟨⟨i.val, hi⟩, by congr⟩

omit [FiniteDimensional ℂ E] in
private theorem q68 {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ E)
    {n : ℕ} (hn : n ≤ d) (i : Fin d) (hi : n ≤ i.val) {x : E}
    (hx : x ∈ q65 b hn) : ⟪b i, x⟫_ℂ = 0 := by
  have hS : q65 b hn ≤ (ℂ ∙ b i)ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change b (Fin.castLE hn j) ∈ (ℂ ∙ b i)ᗮ
    exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mpr
      (b.orthonormal.inner_eq_zero (fun he ↦ by
        have hvals : i.val = j.val := congrArg Fin.val he
        exact (not_lt_of_ge hi) (hvals.symm ▸ j.isLt)))
  exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (hS hx)

private theorem q69 {D : Type*}
    [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D]
    (T : D →L[ℂ] F) : LinearMap.rank T.toLinearMap ≤ (Module.finrank ℂ D : Cardinal) := by
  apply Cardinal.lift_le_nat_iff.mp
  have h := lift_rank_range_le T.toLinearMap
  have heq : (Module.finrank ℂ D : Cardinal) = Module.rank ℂ D := Module.finrank_eq_rank ℂ D
  simpa only [← heq, Cardinal.lift_natCast] using h

/-- The exact upstream approximation number agrees with the finite
dimensional singular value, with zero-based indexing. -/
theorem q70 (A : E →L[ℂ] F) (n : ℕ) :
    approximationNumber A n = A.toLinearMap.singularValues n := by
  by_cases hn : n < Module.finrank ℂ E
  · apply le_antisymm
    · let W := q65 (q59 A) hn.le
      let B : E →L[ℂ] F := (A.comp W.subtypeL).comp W.orthogonalProjectionOnto
      have hW : Module.finrank ℂ W = n := q66 _ _
      have hR : LinearMap.rank (A.comp W.subtypeL).toLinearMap ≤ (n : Cardinal) := by
        rw [← hW]
        exact q69 _
      have hB : LinearMap.rank B.toLinearMap ≤ (n : Cardinal) :=
        (LinearMap.rank_comp_le_left W.orthogonalProjectionOnto.toLinearMap
          (A.comp W.subtypeL).toLinearMap).trans hR
      refine (q38 A B hB).trans
        (ContinuousLinearMap.opNorm_le_bound _ (A.toLinearMap.singularValues_nonneg _) ?_)
      intro x
      let y := x - W.starProjection x
      have hy (i : Fin (Module.finrank ℂ E)) (hi : i.val < n) : ⟪q59 A i, y⟫_ℂ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (q67 _ _ i hi)
          (W.sub_starProjection_mem_orthogonal x)
      have hnorm : ‖y‖ ≤ ‖x‖ := by
        change ‖x - W.starProjection x‖ ≤ ‖x‖
        rw [← W.starProjection_orthogonal_val]
        exact Wᗮ.norm_starProjection_apply_le x
      calc
        ‖(A - B) x‖ = ‖A y‖ := by
          congr 1
          simp only [ContinuousLinearMap.sub_apply, B, ContinuousLinearMap.comp_apply,
            y, map_sub, Submodule.starProjection_apply]
          rfl
        _ ≤ A.toLinearMap.singularValues n * ‖y‖ := q63 A hn y hy
        _ ≤ A.toLinearMap.singularValues n * ‖x‖ :=
          mul_le_mul_of_nonneg_left hnorm (A.toLinearMap.singularValues_nonneg _)
    · refine q39 A n _ fun B hB ↦ ?_
      let W := q65 (q59 A) (Nat.succ_le_of_lt hn)
      let C := B.toLinearMap.comp W.subtype
      have hW : Module.finrank ℂ W = n + 1 := q66 _ _
      have hRC : LinearMap.rank C ≤ (n : Cardinal) :=
        (LinearMap.rank_comp_le_left W.subtype B.toLinearMap).trans hB
      have hC : Module.finrank ℂ C.range ≤ n := by
        have heq : (Module.finrank ℂ C.range : Cardinal) = LinearMap.rank C :=
          Module.finrank_eq_rank ℂ C.range
        rw [← heq] at hRC
        exact_mod_cast hRC
      have hker : 0 < Module.finrank ℂ C.ker := by
        have he := C.finrank_range_add_finrank_ker
        rw [hW] at he
        omega
      obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker
      let x : E := ((v : W) : E)
      have hx : x ≠ 0 := fun he ↦ hv (Subtype.ext (Subtype.ext he))
      have hxB : B x = 0 := LinearMap.mem_ker.mp v.property
      have hcoef (i : Fin (Module.finrank ℂ E)) (hi : n < i.val) :
          ⟪q59 A i, x⟫_ℂ = 0 :=
        q68 _ _ i hi v.val.property
      apply (mul_le_mul_iff_of_pos_right (norm_pos_iff.mpr hx)).mp
      calc
        _ ≤ ‖A x‖ := q64 A hn x hcoef
        _ = ‖(A - B) x‖ := by simp [hxB]
        _ ≤ _ := (A - B).le_opNorm x
  · have hd : Module.finrank ℂ E ≤ n := Nat.le_of_not_gt hn
    have hr : LinearMap.rank A.toLinearMap ≤ (n : Cardinal) :=
      (q69 A).trans (by exact_mod_cast hd)
    rw [A.toLinearMap.singularValues_of_finrank_le hd]
    exact le_antisymm (by simpa using q38 A A hr)
      (q37 A n)

theorem q71 (A : E →L[ℂ] F) (p : ℝ) :
    schattenPower p A = ∑' n : ℕ, ENNReal.ofReal ((A.toLinearMap.singularValues n) ^ p) := by
  unfold schattenPower
  simp_rw [q70]

end SchattenApprox

open scoped BigOperators ComplexOrder Matrix

namespace SchattenPrefixes

variable {ι : Type*} [DecidableEq ι]

/-- A cost that can always be decreased by one deletion admits compatible optimal-bound
prefixes at every cardinality. The extension beyond the initial cardinality is constant. -/
theorem q72 (cost : Finset ι → ℝ) (s : Finset ι)
    (step : ∀ u : Finset ι, 1 < u.card →
      ∃ i ∈ u, cost (u.erase i) ≤ cost u) :
    ∃ J : ℕ → Finset ι, J s.card = s ∧
      (∀ k, (J k).card = min k s.card) ∧
      (∀ k, J k ⊆ J (k + 1)) ∧
      (∀ k, 0 < k → k ≤ s.card → cost (J k) ≤ cost s) := by
  refine Finset.strongInductionOn s ?_
  · intro s ih
    by_cases hs : 1 < s.card
    · obtain ⟨i, hi, hcost⟩ := step s hs
      have herase := Finset.card_erase_of_mem hi
      obtain ⟨J, htop, hcard, hnest, hbound⟩ :=
        ih (s.erase i) (Finset.erase_ssubset hi)
      refine ⟨fun k ↦ if k < s.card then J k else s, by simp, ?_, ?_, ?_⟩
      · intro k
        by_cases hk : k < s.card
        · have hk' : k ≤ (s.erase i).card := by omega
          simp [hk, hcard, min_eq_left hk', min_eq_left hk.le]
        · simp [hk, min_eq_right (Nat.le_of_not_gt hk)]
      · intro k
        by_cases hk : k < s.card
        · by_cases hk' : k + 1 < s.card
          · simpa [hk, hk'] using hnest k
          · have hk0 : k = (s.erase i).card := by omega
            simp only [if_pos hk, if_neg hk']
            rw [hk0, htop]
            exact Finset.erase_subset i s
        · have hk' : ¬ k + 1 < s.card := by omega
          simp [hk, hk']
      · intro k hk0 hks
        by_cases hk : k < s.card
        · have hk' : k ≤ (s.erase i).card := by omega
          simpa [hk] using (hbound k hk0 hk').trans hcost
        · simp [hk]
    · refine ⟨fun k ↦ if k = 0 then ∅ else s, ?_, ?_, ?_, ?_⟩
      · by_cases h0 : s.card = 0
        · simp [Finset.card_eq_zero.mp h0]
        · simp [h0]
      · intro k
        by_cases hk : k = 0
        · simp [hk]
        · have hks : s.card ≤ k := by omega
          simp [hk, min_eq_right hks]
      · intro k
        by_cases hk : k = 0 <;> simp [hk]
      · intro k hk _
        simp [hk.ne']


end SchattenPrefixes


open scoped BigOperators ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator

namespace SchattenTracePower

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

abbrev q73 (n : Type*) := Matrix n n ℂ

/-- Real part of the trace, as a real linear functional. -/
noncomputable def q74 : q73 n →ₗ[ℝ] ℝ where
  toFun A := A.trace.re
  map_add' A B := by simp [Matrix.trace_add, Complex.add_re]
  map_smul' r A := by simp [Matrix.trace_smul]

@[simp] theorem traceR_apply (A : q73 n) : q74 A = A.trace.re := rfl

theorem q75 {A : q73 n} (hA : 0 ≤ A) : 0 ≤ q74 A :=
  (RCLike.nonneg_iff.mp hA.posSemidef.trace_nonneg).1

theorem q76 : Monotone (q74 : q73 n → ℝ) := by
  intro A B h
  rw [← sub_nonneg, ← map_sub]
  exact q75 (Matrix.nonneg_iff_posSemidef.mpr h)

theorem q77 {A B : q73 n} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ q74 (A * B) := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA
  have hC := hB.posSemidef.conjTranspose_mul_mul_same Cᴴ
  have H := q75 hC.nonneg
  rw [Matrix.conjTranspose_conjTranspose, ← Matrix.star_eq_conjTranspose] at H
  simpa [mul_assoc, Matrix.trace_mul_comm C (B * star C),
    Matrix.trace_mul_comm B (star C * C)] using H

/-- Operator concavity composed with the positive real trace. -/
theorem q78 {ι : Type*} (s : Finset ι) (w : ι → ℝ) (A : ι → q73 n)
    {q : ℝ} (hq : q ∈ Set.Icc 0 1)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
    (hA : ∀ i ∈ s, 0 ≤ A i) :
    (∑ i ∈ s, w i * q74 (A i ^ q)) ≤ q74 ((∑ i ∈ s, w i • A i) ^ q) := by
  have h := (CFC.concaveOn_rpow (A := q73 n) hq).le_map_sum hw hs hA
  simpa only [map_sum, map_smul, smul_eq_mul] using q76 h

/-- The spectral decomposition of the continuous-functional-calculus real power. -/
theorem q79 {A : q73 n} (hA : 0 ≤ A) (q : ℝ) :
    A ^ q = Unitary.conjStarAlgAut ℂ (q73 n) hA.posSemidef.isHermitian.eigenvectorUnitary
      (Matrix.diagonal fun j => ((hA.posSemidef.isHermitian.eigenvalues j ^ q : ℝ) : ℂ)) := by
  rw [CFC.rpow_eq_cfc_real hA, hA.posSemidef.isHermitian.cfc_eq]
  rfl

/-- Multiplication by a positive matrix absorbs one real power. -/
theorem q80 {A : q73 n} (hA : 0 ≤ A) {q : ℝ} (hq : 1 ≤ q) :
    A * A ^ (q - 1) = A ^ q := by
  rw [q79 hA (q - 1), q79 hA q]
  conv_lhs => arg 1; rw [hA.posSemidef.isHermitian.spectral_theorem]
  rw [← map_mul, Matrix.diagonal_mul_diagonal]
  apply congrArg (Unitary.conjStarAlgAut ℂ (q73 n) hA.posSemidef.isHermitian.eigenvectorUnitary)
  apply congrArg (Matrix.diagonal : (n → ℂ) → q73 n)
  funext j
  let x := hA.posSemidef.isHermitian.eigenvalues j
  change (x : ℂ) * (x ^ (q - 1) : ℝ) = (x ^ q : ℝ)
  rw [← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  have h := Real.rpow_add_one' (hA.posSemidef.eigenvalues_nonneg j)
    (y := q - 1) (by linarith)
  symm
  simpa only [sub_add_cancel, mul_comm] using h

theorem q81 {X Y : q73 n} (hY : 0 ≤ Y) (hYX : Y ≤ X)
    {q : ℝ} (h₁ : 1 ≤ q) (h₂ : q ≤ 2) :
    q74 (Y ^ q) ≤ q74 (Y * X ^ (q - 1)) := by
  rw [← q80 hY h₁, ← sub_nonneg, ← map_sub, ← mul_sub]
  exact q77 hY (sub_nonneg.mpr (CFC.rpow_le_rpow (by constructor <;> linarith) hYX))

/-- Conjugation into the basis whose coordinate columns are U. -/
noncomputable def q82 (U : unitary (q73 n)) : q73 n ≃⋆ₐ[ℂ] q73 n :=
  Unitary.conjStarAlgAut ℂ (q73 n) (star U)

/-- The real diagonal entries after a unitary change of basis. -/
noncomputable def q83 (U : unitary (q73 n)) (A : q73 n) (i : n) : ℝ :=
  (q82 U A i i).re

theorem q84 (U : unitary (q73 n)) {A B : q73 n} (hAB : A ≤ B) (i : n) :
    q83 U A i ≤ q83 U B i := by
  have hp := (Matrix.le_iff.mp hAB).conjTranspose_mul_mul_same (U : q73 n)
  have hD : (q82 U (B-A)).PosSemidef := by
    simpa only [q82, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] using hp
  have h := (RCLike.nonneg_iff.mp (hD.diag_nonneg (i := i))).1
  simpa [q83, map_sub, Matrix.sub_apply, Complex.sub_re, sub_nonneg] using h

theorem q85 {A : q73 n} (hA : 0 ≤ A) (q : ℝ) :
    q82 hA.posSemidef.isHermitian.eigenvectorUnitary (A ^ q) =
      Matrix.diagonal fun j => ((hA.posSemidef.isHermitian.eigenvalues j ^ q : ℝ) : ℂ) := by
  rw [q79 hA q, q82, ← Unitary.conjStarAlgAut_mul_apply]
  simp

theorem q86 {A : q73 n} (hA : 0 ≤ A) :
    q82 hA.posSemidef.isHermitian.eigenvectorUnitary A =
      Matrix.diagonal fun j => (hA.posSemidef.isHermitian.eigenvalues j : ℂ) :=
  hA.posSemidef.isHermitian.conjStarAlgAut_star_eigenvectorUnitary

theorem q87 (U : unitary (q73 n)) (A : q73 n) :
    q74 (q82 U A) = q74 A := by
  simp only [traceR_apply, q82, Unitary.conjStarAlgAut_star_apply]
  rw [mul_assoc, Matrix.trace_mul_comm, mul_assoc, ← Unitary.coe_star, Unitary.coe_mul_star_self, mul_one]

theorem q88 {A : q73 n} (hA : 0 ≤ A) (q : ℝ) :
    q74 (A ^ q) = ∑ j, hA.posSemidef.isHermitian.eigenvalues j ^ q := by
  rw [← q87 hA.posSemidef.isHermitian.eigenvectorUnitary (A ^ q), q85 hA]
  simp [Matrix.trace, Complex.re_sum]

theorem q89 {A : q73 n} (hA : 0 ≤ A) (B : q73 n) :
    q74 (A * B) = ∑ j, hA.posSemidef.isHermitian.eigenvalues j *
      q83 hA.posSemidef.isHermitian.eigenvectorUnitary B j := by
  rw [← q87 hA.posSemidef.isHermitian.eigenvectorUnitary (A * B),
    map_mul, q86 hA]
  simp [Matrix.trace, Complex.re_sum, Matrix.diagonal_mul, q83]

theorem q90 {A : q73 n} (hA : 0 ≤ A) (i : n) :
    q83 hA.posSemidef.isHermitian.eigenvectorUnitary A i =
      hA.posSemidef.isHermitian.eigenvalues i := by
  simp [q83, q86 hA]

private theorem q91 (V : unitary (q73 n)) (z : n → ℝ) (i : n) :
    (Unitary.conjStarAlgAut ℂ (q73 n) V (Matrix.diagonal fun j => (z j : ℂ)) i i).re =
      ∑ j, Complex.normSq ((V : q73 n) i j) * z j := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Matrix.mul_diagonal]
  change (((V : q73 n) i j * (z j : ℂ)) * star ((V : q73 n) i j)).re = _
  rw [mul_right_comm, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem q92 (V : unitary (q73 n)) (i : n) :
    (∑ j, Complex.normSq ((V : q73 n) i j)) = 1 := by
  simpa using q91 V (fun _ => 1) i |>.symm

private theorem q93 {A : q73 n} (hA : 0 ≤ A) (U : unitary (q73 n)) (i : n)
    {r : ℝ} (hr : 1 ≤ r) :
    (q83 U A i) ^ r ≤ q83 U (A ^ r) i := by
  let V := star U * hA.posSemidef.isHermitian.eigenvectorUnitary
  have hd : q83 U A i =
      ∑ j, Complex.normSq ((V : q73 n) i j) * hA.posSemidef.isHermitian.eigenvalues j := by
    let D : q73 n := Matrix.diagonal fun j => (hA.posSemidef.isHermitian.eigenvalues j : ℂ)
    have h : A = Unitary.conjStarAlgAut ℂ (q73 n)
        hA.posSemidef.isHermitian.eigenvectorUnitary D := hA.posSemidef.isHermitian.spectral_theorem
    calc
      _ = q83 U (Unitary.conjStarAlgAut ℂ (q73 n)
          hA.posSemidef.isHermitian.eigenvectorUnitary D) i := congrArg (fun B => q83 U B i) h
      _ = _ := by
        unfold q83 q82
        rw [← Unitary.conjStarAlgAut_mul_apply]
        exact q91 V _ i
  have hd' : q83 U (A ^ r) i =
      ∑ j, Complex.normSq ((V : q73 n) i j) *
        (hA.posSemidef.isHermitian.eigenvalues j ^ r) := by
    unfold q83 q82
    rw [q79 hA r, ← Unitary.conjStarAlgAut_mul_apply]
    exact q91 V _ i
  rw [hd, hd']
  simpa only [smul_eq_mul] using
    (convexOn_rpow hr).map_sum_le
      (t := Finset.univ) (w := fun j => Complex.normSq ((V : q73 n) i j))
      (p := hA.posSemidef.isHermitian.eigenvalues) (fun j _ => Complex.normSq_nonneg _)
      (q92 V i) (fun j _ => hA.posSemidef.eigenvalues_nonneg j)

/-- Trace compression estimate for every real q at least one. -/
theorem q94 {X Y : q73 n} (hY : 0 ≤ Y) (hYX : Y ≤ X)
    {q : ℝ} (hq : 1 ≤ q) :
    q74 (Y ^ q) ≤ q74 (Y * X ^ (q - 1)) := by
  by_cases h₂ : q ≤ 2
  · exact q81 hY hYX hq h₂
  have hX := hY.trans hYX
  let U := hY.posSemidef.isHermitian.eigenvectorUnitary
  rw [q88 hY, q89 hY]
  refine Finset.sum_le_sum (fun i _ => ?_)
  let y := hY.posSemidef.isHermitian.eigenvalues i
  have hy : 0 ≤ y := hY.posSemidef.eigenvalues_nonneg i
  have hdiag : y ≤ q83 U X i := by
    change hY.posSemidef.isHermitian.eigenvalues i ≤ q83 U X i
    rw [← q90 hY i]
    exact q84 U hYX i
  have hmono : y ^ (q - 1) ≤ (q83 U X i) ^ (q - 1) :=
    Real.rpow_le_rpow hy hdiag (by linarith)
  have hJ := q93 hX U i (r := q-1) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left (hmono.trans hJ) hy
  have heq : y * y ^ (q-1) = y ^ q := by
    simpa [sub_add_cancel, mul_comm] using
      (Real.rpow_add_one' hy (y := q-1) (by linarith)).symm
  change y ^ q ≤ y * q83 U (X ^ (q - 1)) i
  rw [← heq]
  exact hmul

end SchattenTracePower



open scoped BigOperators ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator

namespace SchattenTracePower

open Matrix

variable {ι m n : Type*} [DecidableEq ι] [Fintype m] [Fintype n] [DecidableEq n]

/-- Nonnegative scalar multiplication commutes with real matrix powers. -/
theorem q95 {A : q73 n} (hA : 0 ≤ A) {c q : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q) :
    (c • A) ^ q = c ^ q • A ^ q := by
  have hcA : 0 ≤ c • A := smul_nonneg hc hA
  let f : ℝ → ℝ := fun x => x ^ q
  have hf : Continuous f := Real.continuous_rpow_const hq
  rw [CFC.rpow_eq_cfc_real hcA, CFC.rpow_eq_cfc_real hA]
  change cfc f (c • A) = c ^ q • cfc f A
  rw [← cfc_comp_const_mul c f A hf.continuousOn hA.posSemidef.isHermitian.isSelfAdjoint,
    ← cfc_const_mul (c ^ q) f A hf.continuousOn]
  apply cfc_congr
  intro x hx
  exact Real.mul_rpow hc (spectrum_nonneg_of_nonneg hA hx)

/-- Deleting one Gram term can meet the sharp average bound for every real exponent. -/
private theorem q96 (B : ι → q73 n) (hB : ∀ i, 0 ≤ B i)
    (s : Finset ι) (hs : 1 < s.card) {q : ℝ} (hq : 0 ≤ q) :
    ∃ i ∈ s, q74 ((∑ j ∈ s.erase i, B j) ^ q) ≤
      (((s.erase i).card : ℝ) / s.card) ^ min q 1 *
        q74 ((∑ j ∈ s, B j) ^ q) := by
  let X := ∑ i ∈ s, B i
  let Y (i : ι) := ∑ j ∈ s.erase i, B j
  let N : ℝ := s.card
  let t := (N - 1) / N
  have hN : 1 < N := by
    change 1 < (s.card : ℝ)
    exact_mod_cast hs
  have hN₀ : 0 < N := by linarith
  have ht : 0 ≤ t := div_nonneg (by linarith) hN₀.le
  have hiN : 0 < N⁻¹ := inv_pos.mpr hN₀
  have hX : 0 ≤ X := Finset.sum_nonneg fun i _ => hB i
  have hY (i : ι) : 0 ≤ Y i := Finset.sum_nonneg fun j _ => hB j
  have hsplit (i : ι) (hi : i ∈ s) : Y i + B i = X :=
    Finset.sum_erase_add _ _ hi
  have hYX (i : ι) (hi : i ∈ s) : Y i ≤ X := by
    rw [← hsplit i hi]
    exact le_add_of_nonneg_right (hB i)
  have hsum : (∑ i ∈ s, Y i) = (N - 1) • X := by
    rw [sub_smul, one_smul]
    apply (eq_sub_iff_add_eq).mpr
    change (∑ i ∈ s, Y i) + (∑ i ∈ s, B i) = N • X
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _i ∈ s, X := Finset.sum_congr rfl hsplit
      _ = _ := by rw [Finset.sum_const, Nat.cast_smul_eq_nsmul]
  have hmean : (∑ i ∈ s, N⁻¹ • Y i) = t • X := by
    rw [← Finset.smul_sum, hsum, smul_smul, mul_comm, ← div_eq_mul_inv]
  have hw : (∑ _i ∈ s, N⁻¹) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hN₀.ne']
  have havg : (∑ i ∈ s, N⁻¹ * q74 (Y i ^ q)) ≤ t ^ min q 1 * q74 (X ^ q) := by
    by_cases hq₁ : q ≤ 1
    · have h := q78 s (fun _i => N⁻¹) Y ⟨hq, hq₁⟩
          (fun _ _ => hiN.le) hw (fun i _ => hY i)
      rw [hmean, q95 hX ht hq, map_smul, smul_eq_mul] at h
      simpa only [min_eq_left hq₁] using h
    · have hq₂ : 1 ≤ q := (lt_of_not_ge hq₁).le
      rw [min_eq_right hq₂, Real.rpow_one]
      calc
        _ ≤ ∑ i ∈ s, N⁻¹ * q74 (Y i * X ^ (q - 1)) :=
          Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
            (q94 (hY i) (hYX i hi) hq₂) hiN.le)
        _ = q74 ((∑ i ∈ s, N⁻¹ • Y i) * X ^ (q - 1)) := by
          simp only [Matrix.sum_mul, Matrix.smul_mul, map_sum, map_smul, smul_eq_mul]
        _ = _ := by
          rw [hmean, Matrix.smul_mul, q80 hX hq₂, map_smul, smul_eq_mul]
  let T := t ^ min q 1 * q74 (X ^ q)
  have hchoose : ∃ i ∈ s, q74 (Y i ^ q) ≤ T := by
    by_contra! h
    have hst : (∑ _i ∈ s, N⁻¹ * T) < ∑ i ∈ s, N⁻¹ * q74 (Y i ^ q) :=
      Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega))
        (fun i hi => mul_lt_mul_of_pos_left (h i hi) hiN)
    rw [← Finset.sum_mul, hw, one_mul] at hst
    exact not_lt_of_ge havg hst
  obtain ⟨i, hi, hle⟩ := hchoose
  refine ⟨i, hi, ?_⟩
  have hcard : ((s.erase i).card : ℝ) + 1 = N := by
    change ((s.erase i).card : ℝ) + 1 = (s.card : ℝ)
    exact_mod_cast Finset.card_erase_add_one hi
  have heq : ((s.erase i).card : ℝ) / (s.card : ℝ) = t := by
    change ((s.erase i).card : ℝ) / N = (N - 1) / N
    congr 1
    linarith
  simpa only [heq] using hle

private theorem q97 (B : ι → q73 n) (hB : ∀ i, 0 ≤ B i)
    (s : Finset ι) (hs : 1 < s.card) {q : ℝ} (hq : 0 ≤ q) :
    ∃ i ∈ s, q74 ((∑ j ∈ s.erase i, B j) ^ q) / ((s.erase i).card : ℝ) ^ min q 1 ≤
      q74 ((∑ j ∈ s, B j) ^ q) / (s.card : ℝ) ^ min q 1 := by
  obtain ⟨i, hi, h⟩ := q96 B hB s hs hq
  refine ⟨i, hi, ?_⟩
  have hsc : 0 < (s.card : ℝ) := by exact_mod_cast (show 0 < s.card by omega)
  have htc : 0 < ((s.erase i).card : ℝ) := by
    exact_mod_cast (show 0 < (s.erase i).card by rw [Finset.card_erase_of_mem hi]; omega)
  rw [Real.div_rpow htc.le hsc.le] at h
  apply (div_le_iff₀ (Real.rpow_pos_of_pos htc _)).mpr
  exact h.trans_eq (by ring)

/-- Simultaneous trace-power upper bound along all prefixes for arbitrary
finite positive semidefinite matrix families. -/
theorem q98 (B : ι → q73 n) (hB : ∀ i, 0 ≤ B i) (s : Finset ι)
    {q : ℝ} (hq : 0 ≤ q) :
    ∃ J : ℕ → Finset ι, J s.card = s ∧
      (∀ k, (J k).card = min k s.card) ∧
      (∀ k, J k ⊆ J (k + 1)) ∧
      (∀ k, 0 < k → k ≤ s.card →
        q74 ((∑ i ∈ J k, B i) ^ q) ≤
          ((k : ℝ) / s.card) ^ min q 1 * q74 ((∑ i ∈ s, B i) ^ q)) := by
  let cost (u : Finset ι) := q74 ((∑ j ∈ u, B j) ^ q) / (u.card : ℝ) ^ min q 1
  obtain ⟨J, htop, hcard, hnest, hcost⟩ := SchattenPrefixes.q72 cost s
    (fun u h => q97 B hB u h hq)
  refine ⟨J, htop, hcard, hnest, ?_⟩
  intro k hk hks
  have hc := hcost k hk hks
  have hcardk := (hcard k).trans (min_eq_left hks)
  have hkr : 0 < (k : ℝ) := by exact_mod_cast hk
  have hsr : 0 ≤ (s.card : ℝ) := Nat.cast_nonneg _
  dsimp only [cost] at hc
  rw [hcardk] at hc
  have h := (div_le_iff₀ (Real.rpow_pos_of_pos hkr _)).mp hc
  rw [Real.div_rpow hkr.le hsr]
  exact h.trans_eq (by ring)

/-- The first k zero-based indices of an N-term family. -/
def q99 (N k : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun j => j.val < k)

private theorem q100 {N k : ℕ} (hk : k ≤ N) :
    (q99 N k).card = k := by
  have H : q99 N k = (Finset.univ : Finset (Fin k)).map (Fin.castLEEmb hk) := by
    ext j
    simp only [q99, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hj
      exact ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
    · rintro ⟨i, hi⟩
      exact Fin.ext_iff.mp hi ▸ i.isLt
  rw [H, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem q101 {N : ℕ} (J : ℕ → Finset (Fin N))
    (hcard : ∀ k, (J k).card = min k N) (hnest : ∀ k, J k ⊆ J (k+1)) :
    ∃ σ : Equiv.Perm (Fin N), ∀ k ≤ N, (q99 N k).image σ = J k := by
  classical
  have hpick (j : Fin N) : ∃ i ∈ J (j.val + 1), i ∉ J j.val := by
    apply Finset.exists_mem_notMem_of_card_lt_card
    rw [hcard, hcard, min_eq_left (Nat.le_of_lt j.isLt), min_eq_left (Nat.succ_le_of_lt j.isLt)]
    omega
  choose f hf using hpick
  have hmono : Monotone J := monotone_nat_of_le_succ hnest
  have hsep (a b : Fin N) (hab : a < b) : f a ≠ f b := by
    intro heq
    apply (hf b).2
    rw [← heq]
    exact hmono (Nat.succ_le_of_lt hab) (hf a).1
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact hsep a b hlt hab
    · exact hsep b a hgt hab.symm
  let σ := Equiv.ofBijective f hinj.bijective_of_finite
  refine ⟨σ, ?_⟩
  intro k hk
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    have hjk : j.val < k := (Finset.mem_filter.mp hj).2
    exact hmono (Nat.succ_le_of_lt hjk) (hf j).1
  · rw [Finset.card_image_of_injective _ σ.injective, q100 hk,
      hcard, min_eq_left hk]

end SchattenTracePower




open scoped BigOperators ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator

namespace SchattenTracePower

open Matrix

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private theorem q102 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {L K : E →ₗ[ℂ] E}
    (hLK : L = K) (hL : L.IsSymmetric) (hK : K.IsSymmetric) {d : ℕ}
    (hd : Module.finrank ℂ E = d) :
    hL.eigenvalues hd = hK.eigenvalues hd := by
  subst K
  rfl

/-- Finite CFC Gram trace is the sum of the real p-th powers of the singular values. -/
theorem q103 (A : Matrix m n ℂ) (p : ℝ) :
    q74 ((Aᴴ * A) ^ (p / 2)) =
      ∑ j : Fin (Fintype.card n), (A.toEuclideanLin.singularValues j) ^ p := by
  let G := Aᴴ * A
  let T := A.toEuclideanLin
  let hG := Matrix.posSemidef_conjTranspose_mul_self A
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hGT : G.toEuclideanLin = T.adjoint ∘ₗ T := by
    change Matrix.toLpLin 2 2 (Aᴴ * A) = _
    rw [Matrix.toLpLin_mul_same]
    change Aᴴ.toEuclideanLin ∘ₗ A.toEuclideanLin = _
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [q88 hG.nonneg]
  calc
    _ = ∑ j : Fin (Fintype.card n), hG.isHermitian.eigenvalues₀ j ^ (p / 2) :=
      Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
    _ = _ := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hEig : hG.isHermitian.eigenvalues₀ j = (T.singularValues j) ^ 2 := by
        unfold Matrix.IsHermitian.eigenvalues₀
        have H := q102 hGT
          (Matrix.isSymmetric_toEuclideanLin_iff.mpr hG.isHermitian)
          T.isSymmetric_adjoint_comp_self finrank_euclideanSpace
        exact (congrFun H j).trans (T.sq_singularValues_fin finrank_euclideanSpace j).symm
      rw [hEig, ← Real.rpow_natCast, ← Real.rpow_mul (T.singularValues_nonneg _)]
      congr 1
      ring

/-- The exact ENNReal series used to express Schatten power in the upstream statement. -/
theorem q104 (A : Matrix m n ℂ) {p : ℝ} (hp : 0 < p) :
    ENNReal.ofReal (q74 ((Aᴴ * A) ^ (p / 2))) =
      ∑' j : ℕ, ENNReal.ofReal ((A.toEuclideanLin.singularValues j) ^ p) := by
  rw [q103 A p,
    ENNReal.ofReal_sum_of_nonneg (fun j _ => Real.rpow_nonneg
      (A.toEuclideanLin.singularValues_nonneg _) _)]
  calc
    _ = ∑ j ∈ Finset.range (Fintype.card n),
        ENNReal.ofReal ((A.toEuclideanLin.singularValues j) ^ p) := by
      rw [Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [dif_pos (Finset.mem_range.mp hj)]
    _ = _ := by
      symm
      apply tsum_eq_sum
      intro j hj
      rw [A.toEuclideanLin.singularValues_of_finrank_le]
      · simp [Real.zero_rpow hp.ne']
      · have h := Nat.le_of_not_gt (show ¬ j < Fintype.card n from fun h =>
          hj (Finset.mem_range.mpr h))
        simpa only [finrank_euclideanSpace] using h

theorem q105 {ι : Type*} [DecidableEq ι] (A : ι → Matrix m n ℂ)
    (horth : ∀ i j, i ≠ j → (A i)ᴴ * A j = 0) (u : Finset ι) :
    (∑ i ∈ u, A i)ᴴ * (∑ i ∈ u, A i) = ∑ i ∈ u, (A i)ᴴ * A i := by
  rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Matrix.mul_sum]
  exact Finset.sum_eq_single_of_mem i hi (fun j _ hj => horth i j hj.symm)

private theorem q106 {N k : ℕ} (hk : k ≤ N) {R : Type*} [AddCommMonoid R]
    (F : Fin N → R) :
    (∑ j ∈ q99 N k, F j) = ∑ j : Fin k, F (Fin.castLE hk j) := by
  have H : q99 N k = (Finset.univ : Finset (Fin k)).map (Fin.castLEEmb hk) := by
    ext j
    simp only [q99, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hj
      exact ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
    · rintro ⟨i, hi⟩
      exact Fin.ext_iff.mp hi ▸ i.isLt
  rw [H, Finset.sum_map]
  rfl

/-- Powered permutation estimate in exactly the indexing of the upstream problem. -/
theorem q107 {N : ℕ} (A : Fin N → Matrix m n ℂ)
    (horth : ∀ i j, i ≠ j → (A i)ᴴ * A j = 0) {q : ℝ} (hq : 0 ≤ q) :
    ∃ σ : Equiv.Perm (Fin N), ∀ (k : ℕ) (hk : k ≤ N), 0 < k →
      q74 (((∑ j : Fin k, A (σ (Fin.castLE hk j)))ᴴ *
        (∑ j : Fin k, A (σ (Fin.castLE hk j)))) ^ q) ≤
      ((k : ℝ) / N) ^ min q 1 * q74 (((∑ j : Fin N, A j)ᴴ *
        (∑ j : Fin N, A j)) ^ q) := by
  let B (i : Fin N) := (A i)ᴴ * A i
  have hB (i : Fin N) : 0 ≤ B i := (Matrix.posSemidef_conjTranspose_mul_self (A i)).nonneg
  obtain ⟨J, _, hcard, hnest, hbound⟩ := q98 B hB Finset.univ hq
  simp only [Finset.card_univ, Fintype.card_fin] at hcard hbound
  obtain ⟨σ, hσ⟩ := q101 J hcard hnest
  refine ⟨σ, fun k hk hpos => ?_⟩
  rw [← q106 hk (fun j => A (σ j)),
    ← Finset.sum_image (fun i (_ : i ∈ q99 N k) j _ eq => σ.injective eq), hσ k hk,
    q105 A horth, q105 A horth]
  exact hbound k hpos hk

end SchattenTracePower



open scoped BigOperators InnerProductSpace ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator

namespace SchattenFiniteOperator

open SchattenTracePower

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ E] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

open OMA.S_mo_490183

abbrev q108 (G : Type*) [NormedAddCommGroup G] [InnerProductSpace ℂ G] :=
  EuclideanSpace ℂ (Fin (Module.finrank ℂ G))

noncomputable def q109 (G : Type*) [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] : G ≃ₗᵢ[ℂ] q108 G := (stdOrthonormalBasis ℂ G).repr

noncomputable def q110 (A : E →L[ℂ] F) : q108 E →L[ℂ] q108 F :=
  (q109 F).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (A.comp (q109 E).symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem q111 (A : E →L[ℂ] F) (x : q108 E) :
    q110 A x = q109 F (A ((q109 E).symm x)) := rfl

theorem q112 {G H : Type*} [NormedAddCommGroup G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ G] [InnerProductSpace ℂ H] (u : G ≃ₗᵢ[ℂ] H) :
    ‖u.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simp

theorem q113 (A : E →L[ℂ] F) (p : ℝ) :
    schattenPower p (q110 A) = schattenPower p A := by
  let e := q109 E
  let f := q109 F
  let jE := e.toContinuousLinearEquiv.toContinuousLinearMap
  let pE := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let jF := f.toContinuousLinearEquiv.toContinuousLinearMap
  let pF := f.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hE : pE.comp jE = ContinuousLinearMap.id ℂ E := by
    apply ContinuousLinearMap.ext
    intro x
    exact e.symm_apply_apply x
  have hF : pF.comp jF = ContinuousLinearMap.id ℂ F := by
    apply ContinuousLinearMap.ext
    intro x
    exact f.symm_apply_apply x
  exact (SchattenApprox.q49 (A.comp pE) jF pF
    (q112 f) (q112 f.symm) hF p).trans
    (SchattenApprox.q50 A jE pE
      (q112 e) (q112 e.symm) hE p)

noncomputable def q114 (A : E →L[ℂ] F) :
    Matrix (Fin (Module.finrank ℂ F)) (Fin (Module.finrank ℂ E)) ℂ :=
  (Matrix.toLpLin 2 2).symm (q110 A).toLinearMap

@[simp] theorem q8 (A : E →L[ℂ] F) :
    (q114 A).toEuclideanLin = (q110 A).toLinearMap :=
  (Matrix.toLpLin 2 2).apply_symm_apply _

theorem q115 {ι : Type*} (A : ι → E →L[ℂ] F) (s : Finset ι) :
    q114 (∑ i ∈ s, A i) = ∑ i ∈ s, q114 (A i) := by
  apply (Matrix.toLpLin 2 2).injective
  rw [map_sum]
  change (q114 (∑ i ∈ s, A i)).toEuclideanLin = ∑ i ∈ s, (q114 (A i)).toEuclideanLin
  simp only [q8]
  apply LinearMap.ext
  intro x
  simp only [ContinuousLinearMap.coe_coe, LinearMap.sum_apply, q111,
    sum_apply, map_sum]

theorem q116 {A B : E →L[ℂ] F}
    (h : ∀ x y, ⟪A x, B y⟫_ℂ = 0) :
    (q114 A)ᴴ * q114 B = 0 := by
  apply (Matrix.toLpLin 2 2).injective
  rw [Matrix.toLpLin_mul_same, map_zero]
  change (q114 A)ᴴ.toEuclideanLin ∘ₗ (q114 B).toEuclideanLin = 0
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, q8, q8]
  apply LinearMap.ext
  intro x
  let v := (LinearMap.adjoint (q110 A).toLinearMap) (q110 B x)
  change v = 0
  rw [← inner_self_eq_zero (𝕜 := ℂ)]
  have hinner : ⟪v, v⟫_ℂ = ⟪q110 A v, q110 B x⟫_ℂ :=
    LinearMap.adjoint_inner_right (q110 A).toLinearMap v (q110 B x)
  rw [hinner, q111, q111, LinearIsometryEquiv.inner_map_map]
  exact h _ _

theorem q117 (A : E →L[ℂ] F) {p : ℝ} (hp : 0 < p) :
    schattenPower p A = ENNReal.ofReal (q74 (((q114 A)ᴴ * q114 A) ^ (p/2))) := by
  rw [← q113 A p, SchattenApprox.q71,
    ← q8]
  exact (q104 (q114 A) hp).symm

/-- The exact upstream p-power prefix estimate for arbitrary finite-dimensional complex
Hilbert spaces, including the zero prefix. -/
theorem q118 (p : ℝ) (N : ℕ) (A : Fin N → E →L[ℂ] F)
    (hp : 1 ≤ p) (horth : ∀ i j, i ≠ j → ∀ x y, ⟪A i x, A j y⟫_ℂ = 0) :
    ∃ σ : Equiv.Perm (Fin N), ∀ (k : ℕ) (hk : k ≤ N),
      schattenPower p (∑ i : Fin k, A (σ (Fin.castLE hk i))) ≤
        ENNReal.ofReal (Real.rpow (k / (N : ℝ)) (min (p / 2) 1)) *
          schattenPower p (∑ i : Fin N, A i) := by
  have hp₀ : 0 < p := by linarith
  let M (i : Fin N) := q114 (A i)
  have hM : ∀ i j, i ≠ j → (M i)ᴴ * M j = 0 := fun i j hi =>
    q116 (horth i j hi)
  obtain ⟨σ, hσ⟩ := q107 M hM (q := p/2) (by linarith)
  refine ⟨σ, fun k hk => ?_⟩
  by_cases hpos : 0 < k
  · have h := hσ k hk hpos
    dsimp only [M] at h
    simp only [← q115] at h
    rw [q117 _ hp₀, q117 _ hp₀]
    exact (ENNReal.ofReal_le_ofReal h).trans_eq
      (ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _))
  · have hk₀ : k = 0 := by omega
    subst k
    have h0 : schattenPower p (0 : E →L[ℂ] F) = 0 := by
      rw [SchattenApprox.q71]
      simp [LinearMap.singularValues_zero, Real.zero_rpow hp₀.ne']
    simp [h0]

end SchattenFiniteOperator

/-! Passing all simultaneous Schatten prefix bounds through the closure of
families that satisfy them, using a finite union over the permutations.
-/

namespace SchattenLimit

open OMA.S_mo_490183 SchattenApprox
open scoped BigOperators ENNReal InnerProductSpace

universe u v

variable {E : Type u} {F : Type v}
  [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ E] [InnerProductSpace ℂ F]

theorem q119 (p : ℝ) (hp : 0 ≤ p) :
    LowerSemicontinuous (schattenPower p : (E →L[ℂ] F) → ℝ≥0∞) := by
  unfold schattenPower
  apply lowerSemicontinuous_tsum
  intro n
  exact (ENNReal.continuous_ofReal.comp
    ((Real.continuous_rpow_const hp).comp (q43 n).continuous)
    ).lowerSemicontinuous

theorem q120 (p : ℝ) (hp : 0 ≤ p) (C : ℝ≥0∞) :
    IsClosed {A : E →L[ℂ] F | schattenPower p A ≤ C} :=
  (q119 p hp).isClosed_preimage C

def q121 {N : ℕ} (A : Fin N → E →L[ℂ] F) (σ : Equiv.Perm (Fin N))
    {k : ℕ} (hk : k ≤ N) : E →L[ℂ] F :=
  ∑ i : Fin k, A (σ (Fin.castLE hk i))

noncomputable def q122 (p : ℝ) (N k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.rpow (k / (N : ℝ)) (min (p / 2) 1))

def q123 {N : ℕ} (p : ℝ) (C : ℝ≥0∞) (σ : Equiv.Perm (Fin N)) :
    Set (Fin N → E →L[ℂ] F) :=
  {A | ∀ (k : ℕ) (hk : k ≤ N),
    schattenPower p (q121 A σ hk) ≤ q122 p N k * C}

theorem q124 {N : ℕ} (p : ℝ) (hp : 0 ≤ p) (C : ℝ≥0∞) (σ : Equiv.Perm (Fin N)) :
    IsClosed (q123 (E := E) (F := F) p C σ) := by
  have hset : q123 (E := E) (F := F) p C σ =
      ⋂ k : ℕ, ⋂ hk : k ≤ N,
        {A | schattenPower p (q121 A σ hk) ≤ q122 p N k * C} := by
    ext A
    simp [q123]
  rw [hset]
  apply isClosed_iInter
  intro k
  apply isClosed_iInter
  intro hk
  have hcont : Continuous (fun A : Fin N → E →L[ℂ] F => q121 A σ hk) := by
    unfold q121
    fun_prop
  exact (q120 p hp _).preimage hcont

/-- The finite permutation choice survives arbitrary operator-norm
approximation, as long as the approximants' total Schatten power is bounded
by that of the original family. -/
theorem q125 {N : ℕ} (p : ℝ) (hp : 0 ≤ p) (A : Fin N → E →L[ℂ] F)
    (hApprox : ∀ ε : ℝ, 0 < ε → ∃ B : Fin N → E →L[ℂ] F,
      dist A B < ε ∧
      schattenPower p (∑ i, B i) ≤ schattenPower p (∑ i, A i) ∧
      (∃ σ, ∀ (k : ℕ) (hk : k ≤ N),
        schattenPower p (q121 B σ hk) ≤ q122 p N k * schattenPower p (∑ i, B i))) :
    ∃ σ : Equiv.Perm (Fin N), ∀ (k : ℕ) (hk : k ≤ N),
      schattenPower p (q121 A σ hk) ≤ q122 p N k * schattenPower p (∑ i, A i) := by
  let C := schattenPower p (∑ i, A i)
  let S := ⋃ σ : Equiv.Perm (Fin N), q123 (E := E) (F := F) p C σ
  have hc : IsClosed S := isClosed_iUnion_of_finite (fun σ => q124 p hp C σ)
  have ha : A ∈ closure S := Metric.mem_closure_iff.2 (fun ε hε => by
    obtain ⟨B, hdist, hpow, σ, hs⟩ := hApprox ε hε
    refine ⟨B, Set.mem_iUnion.mpr ⟨σ, ?_⟩, hdist⟩
    intro k hk
    exact (hs k hk).trans (by gcongr))
  rw [hc.closure_eq] at ha
  exact Set.mem_iUnion.mp ha

/-- It suffices to establish the same statement on finite-dimensional
complex Hilbert spaces, in the original approximation-number convention. -/
def q126 : Prop :=
  ∀ {E' : Type u} {F' : Type v} [NormedAddCommGroup E'] [NormedAddCommGroup F']
    [InnerProductSpace ℂ E'] [InnerProductSpace ℂ F'] [FiniteDimensional ℂ E']
    [FiniteDimensional ℂ F'],
    ∀ (p : ℝ) (N : ℕ) (A : Fin N → E' →L[ℂ] F'),
      1 ≤ p → 0 < N →
      (∀ i, schattenPower p (A i) ≠ ⊤) →
      (∀ i j, i ≠ j → ∀ x y, ⟪A i x, A j y⟫_ℂ = 0) →
      ∃ σ : Equiv.Perm (Fin N), ∀ (k : ℕ) (hk : k ≤ N),
        schattenPower p (q121 A σ hk) ≤ q122 p N k * schattenPower p (∑ i, A i)

theorem q127 (hFin : q126.{u,v})
    [CompleteSpace E] [CompleteSpace F]
    (p : ℝ) (N : ℕ) (A : Fin N → E →L[ℂ] F)
    (hp : 1 ≤ p) (hN : 0 < N)
    (hfinite : ∀ i, schattenPower p (A i) ≠ ⊤)
    (horth : ∀ i j, i ≠ j → ∀ x y, ⟪A i x, A j y⟫_ℂ = 0) :
    ∃ σ : Equiv.Perm (Fin N), ∀ (k : ℕ) (hk : k ≤ N),
      schattenPower p (q121 A σ hk) ≤ q122 p N k * schattenPower p (∑ i, A i) := by
  classical
  have hp0 : 0 < p := by linarith
  apply q125 p hp0.le A
  intro ε hε
  obtain ⟨U, hU, hnear⟩ := q53 A hp0 hε hfinite
  let := hU
  let B := fun i => (A i).comp U.starProjection
  let C := q55 A U
  have hdist : dist A B < ε := (dist_pi_lt_iff hε).2 (fun i => by
    simpa [B, dist_eq_norm] using hnear i)
  have hsum : schattenPower p (∑ i, B i) ≤ schattenPower p (∑ i, A i) := by
    have heq : ∑ i, B i = (∑ i, A i).comp U.starProjection := by
      ext x
      simp [B]
    rw [heq]
    exact q48 _ _ U.starProjection_norm_le hp0.le
  have hfc (i : Fin N) : schattenPower p (C i) ≠ ⊤ := by
    have heq : schattenPower p (B i) = schattenPower p (C i) := by
      simpa [B, C] using q58 A U ({i} : Finset (Fin N)) id p
    rw [← heq]
    exact ne_top_of_le_ne_top (hfinite i)
      (q48 _ _ U.starProjection_norm_le hp0.le)
  obtain ⟨σ, hprefix⟩ := hFin p N C hp hN hfc (q56 A U horth)
  have htotal : schattenPower p (∑ i, B i) = schattenPower p (∑ i, C i) := by
    simpa [B, C] using
      q58 A U Finset.univ (id : Fin N → Fin N) p
  refine ⟨B, hdist, hsum, σ, ?_⟩
  intro k hk
  rw [q121, show schattenPower p (∑ i : Fin k, B (σ (Fin.castLE hk i))) =
      schattenPower p (q121 C σ hk) from
        q58 A U Finset.univ (fun i => σ (Fin.castLE hk i)) p,
    htotal]
  exact hprefix k hk

end SchattenLimit

theorem OMA.solution : type_of% @OMA.S_mo_490183.main := by
  intro E F _ _ _ _ _ _ p N A hp hN hfinite horth
  apply SchattenLimit.q127 _ p N A hp hN hfinite horth
  intro E' F' _ _ _ _ _ _ p' N' A' hp' _ _ horth'
  exact SchattenFiniteOperator.q118 p' N' A' hp' horth'
