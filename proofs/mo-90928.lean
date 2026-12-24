import OMAStatements.S_mo_90928
import Mathlib

open OMA.S_mo_90928 Matrix
open scoped Matrix ComplexOrder

private lemma comm_irrep_rank_one (G : Type) [CommGroup G] (r : ℕ)
    (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ) (hirr : IsIrrep r G ρ) : r = 1 := by
  rcases hirr with ⟨hr1, hinv⟩
  have hscalar : ∀ g : G, ∃ c : ℂ, (ρ g).1 = c • (1 : Matrix (Fin r) (Fin r) ℂ) := fun g => by
    have : Nontrivial (Fin r → ℂ) := by
      refine ⟨0, Pi.single ⟨0, by omega⟩ 1, ?_⟩
      intro h; have := congrFun h ⟨0, by omega⟩; simp at this
    let T : Module.End ℂ (Fin r → ℂ) := Matrix.toLin' (ρ g).1
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
    let E : Submodule ℂ (Fin r → ℂ) := Module.End.eigenspace T c
    have hE_ne : E ≠ ⊥ := by
      intro hbot
      exact hc (by rwa [Module.End.hasEigenvalue_iff] at *)
    have hE_inv : ∀ h : G, ∀ v ∈ E, (ρ h).1.mulVec v ∈ E := fun h v hv => by
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      change (ρ g).1.mulVec ((ρ h).1.mulVec v) = c • (ρ h).1.mulVec v
      rw [Matrix.mulVec_mulVec,
        show (ρ g).1 * (ρ h).1 = (ρ h).1 * (ρ g).1 from by
          have := congrArg Subtype.val (show ρ g * ρ h = ρ h * ρ g by rw [← map_mul, mul_comm, map_mul])
          exact this,
        ← Matrix.mulVec_mulVec]
      change (ρ h).1.mulVec (T v) = _
      rw [hv, Matrix.mulVec_smul]
    have hE_top : E = ⊤ := (hinv E hE_inv).resolve_left hE_ne
    refine ⟨c, ?_⟩
    ext i j
    have hv : Pi.single j (1 : ℂ) ∈ E := by rw [hE_top]; trivial
    rw [Module.End.mem_eigenspace_iff] at hv
    have := congrFun hv i
    simpa [T, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
      Matrix.one_apply, smul_eq_mul] using this
  let e0 : Fin r → ℂ := Pi.single ⟨0, by omega⟩ 1
  let L : Submodule ℂ (Fin r → ℂ) := Submodule.span ℂ {e0}
  have hL_ne : L ≠ ⊥ := by
    intro hbot
    have hmem : e0 ∈ L := Submodule.subset_span (Set.mem_singleton e0)
    rw [hbot, Submodule.mem_bot] at hmem
    have := congrFun hmem ⟨0, by omega⟩
    simp [e0] at this
  have hL_inv : ∀ g : G, ∀ v ∈ L, (ρ g).1.mulVec v ∈ L := fun g v hv => by
    obtain ⟨c, hc⟩ := hscalar g
    rw [hc, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact L.smul_mem c hv
  have hL_top : L = ⊤ := (hinv L hL_inv).resolve_left hL_ne
  by_contra hr_ne
  have h1lt : 1 < r := by omega
  let e1 : Fin r → ℂ := Pi.single ⟨1, h1lt⟩ 1
  have he1 : e1 ∈ L := by rw [hL_top]; trivial
  rcases Submodule.mem_span_singleton.mp he1 with ⟨c, hc⟩
  have := congrFun hc ⟨1, h1lt⟩
  simp [e0, e1] at this

private lemma unitary_eigenvalue_norm_one {r : ℕ} (A : Matrix.unitaryGroup (Fin r) ℂ)
    (c : ℂ) (v : Fin r → ℂ) (hv : v ≠ 0) (heig : A.1.mulVec v = c • v) : ‖c‖ = 1 := by
  have hAA : A.1ᴴ * A.1 = 1 := (Matrix.mem_unitaryGroup_iff'.mp A.2)
  have hinner : star (A.1.mulVec v) ⬝ᵥ A.1.mulVec v = star v ⬝ᵥ v := by
    calc star (A.1.mulVec v) ⬝ᵥ A.1.mulVec v
        = (star v ᵥ* A.1ᴴ) ⬝ᵥ A.1.mulVec v := by rw [Matrix.star_mulVec]
      _ = star v ⬝ᵥ (A.1ᴴ * A.1).mulVec v := by rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = star v ⬝ᵥ v := by rw [hAA, Matrix.one_mulVec]
  rw [heig] at hinner
  have hscale : star (c • v) ⬝ᵥ (c • v) = (star c * c) * (star v ⬝ᵥ v) := by
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hscale] at hinner
  have hpos : (star v ⬝ᵥ v).re > 0 := by
    have hre : (star v ⬝ᵥ v).re = ∑ j : Fin r, ((v j).re * (v j).re + (v j).im * (v j).im) := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hre]
    have hne : ∃ i : Fin r, v i ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    rcases hne with ⟨i, hi⟩
    refine Finset.sum_pos' (fun j _ => by nlinarith [sq_nonneg (v j).re, sq_nonneg (v j).im]) ?_
    refine ⟨i, Finset.mem_univ i, ?_⟩
    by_contra hle; push Not at hle
    have hre0 : (v i).re = 0 := by nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im]
    have him0 : (v i).im = 0 := by nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im]
    exact hi (Complex.ext hre0 him0)
  have hv_ne : star v ⬝ᵥ v ≠ 0 := fun h0 => by rw [h0] at hpos; simp at hpos
  have hcc : star c * c = 1 := mul_right_cancel₀ hv_ne (by simpa using hinner)
  have hnsq : Complex.normSq c = 1 := by
    have := congrArg Complex.re hcc
    simp [Complex.mul_re] at this
    rw [Complex.normSq_apply]; linarith
  rw [Complex.norm_def, hnsq, Real.sqrt_one]

private lemma unitary_mulVec_inner {r : ℕ} (A : Matrix.unitaryGroup (Fin r) ℂ)
    (u v : Fin r → ℂ) : star (A.1.mulVec u) ⬝ᵥ A.1.mulVec v = star u ⬝ᵥ v := by
  have hAA : A.1ᴴ * A.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp A.2
  calc star (A.1.mulVec u) ⬝ᵥ A.1.mulVec v
      = (star u ᵥ* A.1ᴴ) ⬝ᵥ A.1.mulVec v := by rw [Matrix.star_mulVec]
    _ = star u ⬝ᵥ (A.1ᴴ * A.1).mulVec v := by rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    _ = star u ⬝ᵥ v := by rw [hAA, Matrix.one_mulVec]

private lemma exists_common_orthonormal_eigenvectors :
    ∀ (r : ℕ) (A B : Matrix.unitaryGroup (Fin r) ℂ),
      A * B = B * A →
      ∃ (U : Matrix.unitaryGroup (Fin r) ℂ) (a b : Fin r → ℂ),
        (∀ i, ‖a i‖ = 1 ∧ ‖b i‖ = 1) ∧
        U.1ᴴ * A.1 * U.1 = Matrix.diagonal a ∧
        U.1ᴴ * B.1 * U.1 = Matrix.diagonal b
  | 0, _, _, _ => by
      refine ⟨1, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, ?_, ?_⟩ <;>
        (ext i j; exact Fin.elim0 i)
  | r + 1, A, B, hAB => by
      have hAB1 : A.1 * B.1 = B.1 * A.1 := congrArg Subtype.val hAB
      let TA : Module.End ℂ (Fin (r + 1) → ℂ) := Matrix.toLin' A.1
      let TB : Module.End ℂ (Fin (r + 1) → ℂ) := Matrix.toLin' B.1
      obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue TA
      let E : Submodule ℂ (Fin (r + 1) → ℂ) := Module.End.eigenspace TA lam
      have hE_ne : E ≠ ⊥ := by rwa [Module.End.hasEigenvalue_iff] at hlam
      have hE_inv : ∀ v ∈ E, B.1.mulVec v ∈ E := fun v hv => by
        rw [Module.End.mem_eigenspace_iff] at hv ⊢
        change A.1.mulVec (B.1.mulVec v) = lam • B.1.mulVec v
        rw [Matrix.mulVec_mulVec, hAB1, ← Matrix.mulVec_mulVec]
        change B.1.mulVec (TA v) = _
        rw [hv, Matrix.mulVec_smul]
      have : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hE_ne
      let TB_E : Module.End ℂ E :=
        { toFun := fun ⟨v, hv⟩ => ⟨B.1.mulVec v, hE_inv v hv⟩
          map_add' := fun ⟨u, _⟩ ⟨v, _⟩ => Subtype.ext (by
            change B.1.mulVec (u + v) = B.1.mulVec u + B.1.mulVec v
            exact Matrix.mulVec_add _ _ _)
          map_smul' := fun c ⟨v, _⟩ => Subtype.ext (by
            change B.1.mulVec (c • v) = c • B.1.mulVec v
            exact Matrix.mulVec_smul _ _ _) }
      obtain ⟨mu, hmu⟩ := Module.End.exists_eigenvalue TB_E
      obtain ⟨⟨u0, hu0E⟩, hu0_eig⟩ := hmu.exists_hasEigenvector
      have hu0_ne' : u0 ≠ 0 := fun h0 => hu0_eig.2 (Subtype.ext h0)
      have hu0A : A.1.mulVec u0 = lam • u0 := Module.End.mem_eigenspace_iff.mp hu0E
      have hu0B' : B.1.mulVec u0 = mu • u0 := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hu0_eig.1)
      have hlam_norm : ‖lam‖ = 1 := unitary_eigenvalue_norm_one A lam u0 hu0_ne' hu0A
      have hmu_norm : ‖mu‖ = 1 := unitary_eigenvalue_norm_one B mu u0 hu0_ne' hu0B'
      have hlam_ne : lam ≠ 0 := fun h0 => by rw [h0, norm_zero] at hlam_norm; norm_num at hlam_norm
      have hmu_ne : mu ≠ 0 := fun h0 => by rw [h0, norm_zero] at hmu_norm; norm_num at hmu_norm
      -- Normalize u0 to a unit vector u1 in EuclideanSpace
      let e_u0 : EuclideanSpace ℂ (Fin (r + 1)) := (EuclideanSpace.equiv (Fin (r + 1)) ℂ).symm u0
      have he0_ne : e_u0 ≠ 0 := fun h0 => hu0_ne' (by simpa [e_u0] using congrArg (EuclideanSpace.equiv _ _) h0)
      have hn_pos : 0 < ‖e_u0‖ := norm_pos_iff.mpr he0_ne
      let u1 : Fin (r + 1) → ℂ := (‖e_u0‖⁻¹ : ℝ) • u0
      have hu1_A : A.1.mulVec u1 = lam • u1 := by
        change A.1.mulVec ((‖e_u0‖⁻¹ : ℝ) • u0) = lam • ((‖e_u0‖⁻¹ : ℝ) • u0)
        rw [Matrix.mulVec_smul, hu0A, smul_comm]
      have hu1_B : B.1.mulVec u1 = mu • u1 := by
        change B.1.mulVec ((‖e_u0‖⁻¹ : ℝ) • u0) = mu • ((‖e_u0‖⁻¹ : ℝ) • u0)
        rw [Matrix.mulVec_smul, hu0B', smul_comm]
      have hu1_inner : star u1 ⬝ᵥ u1 = 1 := by
        have hterm : ∀ i : Fin (r + 1), star (u1 i) * u1 i = ((‖e_u0‖⁻¹ ^ 2 * ‖u0 i‖ ^ 2 : ℝ) : ℂ) := fun i => by
          have hui : u1 i = ((‖e_u0‖⁻¹ : ℝ) : ℂ) * u0 i := Complex.real_smul
          rw [hui, Complex.star_def, map_mul, Complex.conj_ofReal]
          have hzz : (starRingEnd ℂ) (u0 i) * u0 i = ((‖u0 i‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          calc (((‖e_u0‖⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (u0 i)) * (((‖e_u0‖⁻¹ : ℝ) : ℂ) * u0 i)
              = (((‖e_u0‖⁻¹ : ℝ) : ℂ) ^ 2) * ((starRingEnd ℂ) (u0 i) * u0 i) := by ring
            _ = (((‖e_u0‖⁻¹ : ℝ) : ℂ) ^ 2) * ((‖u0 i‖ ^ 2 : ℝ) : ℂ) := by rw [hzz]
            _ = ((‖e_u0‖⁻¹ ^ 2 * ‖u0 i‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        have hsum_norm : ∑ i : Fin (r + 1), ‖u0 i‖ ^ 2 = ‖e_u0‖ ^ 2 := by
          simpa [e_u0] using (EuclideanSpace.norm_sq_eq e_u0).symm
        calc star u1 ⬝ᵥ u1 = ∑ i : Fin (r + 1), star (u1 i) * u1 i := rfl
          _ = ∑ i : Fin (r + 1), ((‖e_u0‖⁻¹ ^ 2 * ‖u0 i‖ ^ 2 : ℝ) : ℂ) := Finset.sum_congr rfl fun i _ => hterm i
          _ = ((‖e_u0‖⁻¹ ^ 2 * ∑ i : Fin (r + 1), ‖u0 i‖ ^ 2 : ℝ) : ℂ) := by push_cast; rw [← Finset.mul_sum]
          _ = ((‖e_u0‖⁻¹ ^ 2 * ‖e_u0‖ ^ 2 : ℝ) : ℂ) := by rw [hsum_norm]
          _ = 1 := by
                have h1 : ‖e_u0‖⁻¹ ^ 2 * ‖e_u0‖ ^ 2 = 1 := by field_simp [hn_pos.ne']
                rw [h1]; norm_num
      -- Orthogonal complement W of u1
      let e1 : EuclideanSpace ℂ (Fin (r + 1)) := (EuclideanSpace.equiv (Fin (r + 1)) ℂ).symm u1
      let L : Submodule ℂ (EuclideanSpace ℂ (Fin (r + 1))) := Submodule.span ℂ {e1}
      let W : Submodule ℂ (EuclideanSpace ℂ (Fin (r + 1))) := Lᗮ
      have hdim_L : Module.finrank ℂ L = 1 := by
        refine finrank_span_singleton fun h0 => ?_
        have hzero : u1 = 0 := by simpa [e1] using congrArg (EuclideanSpace.equiv _ _) h0
        rw [hzero] at hu1_inner; simp at hu1_inner
      have hdim_W : Module.finrank ℂ W = r := by
        have hsum := Submodule.finrank_add_finrank_orthogonal L
        rw [hdim_L, finrank_euclideanSpace_fin] at hsum
        change Module.finrank ℂ Lᗮ = r
        omega
      let bw : OrthonormalBasis (Fin r) ℂ W :=
        (stdOrthonormalBasis ℂ W).reindex (Fintype.equivFinOfCardEq (by rw [Fintype.card_fin, hdim_W]))
      let v : Fin r → (Fin (r + 1) → ℂ) := fun j => (bw j : EuclideanSpace ℂ (Fin (r + 1))).ofLp
      have hdot_eq : ∀ x y : EuclideanSpace ℂ (Fin (r + 1)),
          star x.ofLp ⬝ᵥ y.ofLp = @inner ℂ _ _ x y := fun x y => by
        simp [dotProduct, EuclideanSpace.inner_eq_star_dotProduct, mul_comm]
      have hu1_orth_v : ∀ j : Fin r, star u1 ⬝ᵥ v j = 0 := fun j => by
        have hmem : (bw j : EuclideanSpace ℂ (Fin (r + 1))) ∈ W := (bw j).2
        have h : @inner ℂ _ _ e1 (bw j : EuclideanSpace ℂ (Fin (r + 1))) = 0 :=
          hmem e1 (Submodule.subset_span (Set.mem_singleton e1))
        rw [show star u1 ⬝ᵥ v j = star e1.ofLp ⬝ᵥ (bw j).1.ofLp from rfl, hdot_eq e1 (bw j).1, h]
      have hv_orth : ∀ i j : Fin r, star (v i) ⬝ᵥ v j = if i = j then 1 else 0 := fun i j => by
        have h := bw.orthonormal
        rw [orthonormal_iff_ite] at h
        have hij := h i j
        have heq : @inner ℂ _ _ (bw i : EuclideanSpace ℂ (Fin (r + 1))) (bw j : EuclideanSpace ℂ (Fin (r + 1))) =
            @inner ℂ _ _ (bw i) (bw j) := rfl
        rw [hdot_eq (bw i).1 (bw j).1, heq, hij]
      -- Build the full (r+1) x (r+1) unitary matrix Q = [u1, v 0, ..., v (r-1)]
      let qcol : Fin (r + 1) → (Fin (r + 1) → ℂ) := Fin.cons u1 v
      have hq_orth : ∀ i j : Fin (r + 1), star (qcol i) ⬝ᵥ qcol j = if i = j then 1 else 0 := fun i j => by
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => simpa [qcol] using hu1_inner
          | succ j => simp [qcol, (Fin.succ_ne_zero j).symm, hu1_orth_v j]
        | succ i =>
          cases j using Fin.cases with
          | zero =>
            simp only [qcol, Fin.cons_succ, Fin.cons_zero, Fin.succ_ne_zero, ↓reduceIte]
            have h := congrArg star (hu1_orth_v i)
            simpa [dotProduct, star_sum, star_mul', star_star, mul_comm] using h
          | succ j =>
            simpa [qcol, Fin.succ_inj] using hv_orth i j
      let Q : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := Matrix.of fun row col => qcol col row
      have hQ_unit : Q ∈ Matrix.unitaryGroup (Fin (r + 1)) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff']
        ext i j
        simpa [Q, Matrix.mul_apply, conjTranspose_apply, dotProduct, Matrix.one_apply] using hq_orth i j
      have hQ_mul_inv : Q * Qᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hQ_unit
      -- Conjugating A, B by Q yields block-diagonal matrices [lam, A'; 0] and [mu, B'; 0]
      let A'mat : Matrix (Fin r) (Fin r) ℂ := (Qᴴ * A.1 * Q).submatrix Fin.succ Fin.succ
      let B'mat : Matrix (Fin r) (Fin r) ℂ := (Qᴴ * B.1 * Q).submatrix Fin.succ Fin.succ
      have hQ_entry : ∀ (M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (i j : Fin (r + 1)),
          (Qᴴ * M * Q) i j = star (qcol i) ⬝ᵥ M.mulVec (qcol j) := fun M i j => by
        simp only [Q, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.mulVec, dotProduct,
          Pi.star_apply, Complex.star_def, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      have hA_col0 : ∀ i : Fin (r + 1), (Qᴴ * A.1 * Q) i 0 = if i = 0 then lam else 0 := fun i => by
        rw [hQ_entry, show qcol 0 = u1 from rfl, hu1_A,
          dotProduct_smul, smul_eq_mul, show u1 = qcol 0 from rfl, hq_orth i 0]
        split_ifs <;> simp
      have hA_row0 : ∀ j : Fin (r + 1), (Qᴴ * A.1 * Q) 0 j = if j = 0 then lam else 0 := fun j => by
        rw [hQ_entry, show qcol 0 = u1 from rfl]
        have hAu1_star : star u1 ᵥ* A.1 = lam • star u1 := by
          have hAA : A.1 * A.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp A.2
          have hAstar : A.1ᴴ.mulVec u1 = lam⁻¹ • u1 := by
            have h1 := congrArg (fun x => A.1ᴴ.mulVec x) hu1_A
            rw [Matrix.mulVec_mulVec, show A.1ᴴ * A.1 = 1 from Matrix.mem_unitaryGroup_iff'.mp A.2,
              Matrix.one_mulVec, Matrix.mulVec_smul] at h1
            have h2 := congrArg (fun x => lam⁻¹ • x) h1
            simpa [smul_smul, inv_mul_cancel₀ hlam_ne] using h2.symm
          have hconj : star lam⁻¹ = lam := by
            have hnsq : star lam * lam = 1 := by
              rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hlam_norm]
              norm_num
            have hinv : lam⁻¹ = star lam := inv_eq_of_mul_eq_one_left hnsq
            simpa [hinv] using (star_star lam)
          have h := congrArg star hAstar
          rw [Matrix.star_mulVec] at h
          have : (A.1ᴴ)ᴴ = A.1 := Matrix.conjTranspose_conjTranspose A.1
          simpa [this, hconj, star_smul] using h
        rw [Matrix.dotProduct_mulVec, hAu1_star, smul_dotProduct, smul_eq_mul, show u1 = qcol 0 from rfl, hq_orth 0 j]
        by_cases hj : j = 0 <;> simp [hj, eq_comm]
      have hB_col0 : ∀ i : Fin (r + 1), (Qᴴ * B.1 * Q) i 0 = if i = 0 then mu else 0 := fun i => by
        rw [hQ_entry, show qcol 0 = u1 from rfl, hu1_B,
          dotProduct_smul, smul_eq_mul, show u1 = qcol 0 from rfl, hq_orth i 0]
        split_ifs <;> simp
      have hB_row0 : ∀ j : Fin (r + 1), (Qᴴ * B.1 * Q) 0 j = if j = 0 then mu else 0 := fun j => by
        rw [hQ_entry, show qcol 0 = u1 from rfl]
        have hBu1_star : star u1 ᵥ* B.1 = mu • star u1 := by
          have hBstar : B.1ᴴ.mulVec u1 = mu⁻¹ • u1 := by
            have h1 := congrArg (fun x => B.1ᴴ.mulVec x) hu1_B
            rw [Matrix.mulVec_mulVec, show B.1ᴴ * B.1 = 1 from Matrix.mem_unitaryGroup_iff'.mp B.2,
              Matrix.one_mulVec, Matrix.mulVec_smul] at h1
            have h2 := congrArg (fun x => mu⁻¹ • x) h1
            simpa [smul_smul, inv_mul_cancel₀ hmu_ne] using h2.symm
          have hconj : star mu⁻¹ = mu := by
            have hnsq : star mu * mu = 1 := by
              rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hmu_norm]
              norm_num
            have hinv : mu⁻¹ = star mu := inv_eq_of_mul_eq_one_left hnsq
            simpa [hinv] using (star_star mu)
          have h := congrArg star hBstar
          rw [Matrix.star_mulVec] at h
          have : (B.1ᴴ)ᴴ = B.1 := Matrix.conjTranspose_conjTranspose B.1
          simpa [this, hconj, star_smul] using h
        rw [Matrix.dotProduct_mulVec, hBu1_star, smul_dotProduct, smul_eq_mul, show u1 = qcol 0 from rfl, hq_orth 0 j]
        by_cases hj : j = 0 <;> simp [hj, eq_comm]
      -- Show A'mat, B'mat are unitary and commute
      have hQh_unit : Qᴴ ∈ Matrix.unitaryGroup (Fin (r + 1)) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff']
        have h1 : Q * Qᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hQ_unit
        simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] using h1
      have hQAQ_unit : Qᴴ * A.1 * Q ∈ Matrix.unitaryGroup (Fin (r + 1)) ℂ :=
        mul_mem (mul_mem hQh_unit A.2) hQ_unit
      have hQBQ_unit : Qᴴ * B.1 * Q ∈ Matrix.unitaryGroup (Fin (r + 1)) ℂ :=
        mul_mem (mul_mem hQh_unit B.2) hQ_unit
      have hblock_mul : ∀ (X Y : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ),
          (∀ i : Fin r, X i.succ 0 = 0) → (∀ j : Fin r, Y 0 j.succ = 0) →
          (X * Y).submatrix Fin.succ Fin.succ =
            X.submatrix Fin.succ Fin.succ * Y.submatrix Fin.succ Fin.succ := fun X Y hX hY => by
        ext i j
        simp only [Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_succ, hX i, zero_mul, zero_add]
      have hblock_mul_r : ∀ (X Y : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ),
          (∀ i : Fin r, X i.succ 0 = 0) →
          (X * Y).submatrix Fin.succ Fin.succ =
            X.submatrix Fin.succ Fin.succ * Y.submatrix Fin.succ Fin.succ := fun X Y hX => by
        ext i j
        simp only [Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_succ, hX i, zero_mul, zero_add]
      have hA'_unit : A'mat ∈ Matrix.unitaryGroup (Fin r) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
        have h1 : (Qᴴ * A.1 * Q)ᴴ * (Qᴴ * A.1 * Q) = 1 := Matrix.mem_unitaryGroup_iff'.mp hQAQ_unit
        have hcol0 : ∀ i : Fin r, (Qᴴ * A.1 * Q)ᴴ i.succ 0 = 0 := fun i => by
          simp [conjTranspose_apply, hA_row0 i.succ]
        have hsub := hblock_mul_r (Qᴴ * A.1 * Q)ᴴ (Qᴴ * A.1 * Q) hcol0
        rw [h1] at hsub
        have hch : A'matᴴ = (Qᴴ * A.1 * Q)ᴴ.submatrix Fin.succ Fin.succ := by
          ext i j; simp only [A'mat, Matrix.submatrix_apply, conjTranspose_apply]
        rw [hch, ← hsub]
        ext i j; rw [Matrix.submatrix_apply, Matrix.one_apply, Matrix.one_apply]; simp [Fin.succ_inj]
      have hB'_unit : B'mat ∈ Matrix.unitaryGroup (Fin r) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
        have h1 : (Qᴴ * B.1 * Q)ᴴ * (Qᴴ * B.1 * Q) = 1 := Matrix.mem_unitaryGroup_iff'.mp hQBQ_unit
        have hcol0 : ∀ i : Fin r, (Qᴴ * B.1 * Q)ᴴ i.succ 0 = 0 := fun i => by
          simp [conjTranspose_apply, hB_row0 i.succ]
        have hsub := hblock_mul_r (Qᴴ * B.1 * Q)ᴴ (Qᴴ * B.1 * Q) hcol0
        rw [h1] at hsub
        have hch : B'matᴴ = (Qᴴ * B.1 * Q)ᴴ.submatrix Fin.succ Fin.succ := by
          ext i j; simp only [B'mat, Matrix.submatrix_apply, conjTranspose_apply]
        rw [hch, ← hsub]
        ext i j; rw [Matrix.submatrix_apply, Matrix.one_apply, Matrix.one_apply]; simp [Fin.succ_inj]
      have hAB'_comm : (⟨A'mat, hA'_unit⟩ : Matrix.unitaryGroup (Fin r) ℂ) * ⟨B'mat, hB'_unit⟩ =
          ⟨B'mat, hB'_unit⟩ * ⟨A'mat, hA'_unit⟩ := by
        apply Subtype.ext
        have hcomm : (Qᴴ * A.1 * Q) * (Qᴴ * B.1 * Q) = (Qᴴ * B.1 * Q) * (Qᴴ * A.1 * Q) := by
          calc (Qᴴ * A.1 * Q) * (Qᴴ * B.1 * Q)
              = Qᴴ * A.1 * (Q * Qᴴ) * B.1 * Q := by simp [Matrix.mul_assoc]
            _ = Qᴴ * (A.1 * B.1) * Q := by rw [hQ_mul_inv]; simp [Matrix.mul_assoc]
            _ = Qᴴ * (B.1 * A.1) * Q := by rw [hAB1]
            _ = Qᴴ * B.1 * (Q * Qᴴ) * A.1 * Q := by rw [hQ_mul_inv]; simp [Matrix.mul_assoc]
            _ = (Qᴴ * B.1 * Q) * (Qᴴ * A.1 * Q) := by simp [Matrix.mul_assoc]
        have hs1 := hblock_mul_r (Qᴴ * A.1 * Q) (Qᴴ * B.1 * Q) (fun i => by simp [hA_col0 i.succ])
        have hs2 := hblock_mul_r (Qᴴ * B.1 * Q) (Qᴴ * A.1 * Q) (fun i => by simp [hB_col0 i.succ])
        change A'mat * B'mat = B'mat * A'mat
        rw [show A'mat = (Qᴴ * A.1 * Q).submatrix Fin.succ Fin.succ from rfl,
            show B'mat = (Qᴴ * B.1 * Q).submatrix Fin.succ Fin.succ from rfl,
            ← hs1, hcomm, hs2]
      obtain ⟨U', a', b', hn', hUA', hUB'⟩ :=
        exists_common_orthonormal_eigenvectors r ⟨A'mat, hA'_unit⟩ ⟨B'mat, hB'_unit⟩ hAB'_comm
      let Ublk : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
        Matrix.of fun i j =>
          Fin.cases (Fin.cases 1 (fun _ => 0) j)
            (fun i' => Fin.cases 0 (fun j' => U'.1 i' j') j) i
      have hUblk_unit : Ublk ∈ Matrix.unitaryGroup (Fin (r + 1)) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff']
        have hU' := Matrix.mem_unitaryGroup_iff'.mp U'.2
        ext i j
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => simp [Ublk, Matrix.mul_apply, Fin.sum_univ_succ]
          | succ j => simp [Ublk, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, (Fin.succ_ne_zero j).symm]
        | succ i =>
          cases j using Fin.cases with
          | zero => simp [Ublk, Matrix.mul_apply, Fin.sum_univ_succ]
          | succ j =>
            have hij := congrFun (congrFun hU' i) j
            simpa [Ublk, Matrix.mul_apply, Fin.sum_univ_succ, conjTranspose_apply,
              Matrix.one_apply, Fin.succ_inj] using hij
      let U : Matrix.unitaryGroup (Fin (r + 1)) ℂ := ⟨Q * Ublk, mul_mem hQ_unit hUblk_unit⟩
      refine ⟨U, Fin.cons lam a', Fin.cons mu b', ?_, ?_, ?_⟩
      · intro i; cases i using Fin.cases with
        | zero => exact ⟨hlam_norm, hmu_norm⟩
        | succ i => exact hn' i
      · have hconj_blk : ∀ (M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (μ : ℂ) (d' : Fin r → ℂ),
            (∀ k, M k 0 = if k = 0 then μ else 0) →
            (∀ k, M 0 k = if k = 0 then μ else 0) →
            U'.1ᴴ * (M.submatrix Fin.succ Fin.succ) * U'.1 = Matrix.diagonal d' →
            Ublkᴴ * M * Ublk = Matrix.diagonal (Fin.cons μ d') := fun M μ d' hMc hMr hMd => by
          have hL : ∀ i k : Fin (r + 1), (Ublkᴴ * M) i k =
              Fin.cases (M 0 k) (fun i' => Fin.cases 0 (fun k' => (U'.1ᴴ * M.submatrix Fin.succ Fin.succ) i' k') k) i := by
            intro i k
            cases i using Fin.cases with
            | zero =>
              simp [Ublk, Matrix.mul_apply, Fin.sum_univ_succ, conjTranspose_apply]
            | succ i' =>
              cases k using Fin.cases with
              | zero =>
                simp [Ublk, Matrix.mul_apply, Fin.sum_univ_succ, conjTranspose_apply, hMc]
              | succ k' =>
                simp [Ublk, Matrix.mul_apply, Fin.sum_univ_succ, conjTranspose_apply, Matrix.submatrix_apply]
          ext i j
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          cases i using Fin.cases with
          | zero =>
            cases j using Fin.cases with
            | zero =>
              simp [hL, Ublk, hMc]
            | succ j' =>
              have hsum0 : ∑ k : Fin r, M 0 k.succ * U'.1 k j' = 0 :=
                Finset.sum_eq_zero fun k _ => by simp [hMr k.succ]
              simp [hL, Ublk, hsum0, Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero j').symm]
          | succ i' =>
            cases j using Fin.cases with
            | zero =>
              simp [hL, Ublk, Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero i')]
            | succ j' =>
              have hij := congrFun (congrFun hMd i') j'
              simpa [hL, Ublk, Matrix.mul_apply, Matrix.diagonal_apply, Fin.succ_inj] using hij
        have heq : U.1ᴴ * A.1 * U.1 = Ublkᴴ * (Qᴴ * A.1 * Q) * Ublk := by
          simp [U, conjTranspose_mul, Matrix.mul_assoc]
        rw [heq]
        exact hconj_blk (Qᴴ * A.1 * Q) lam a' hA_col0 hA_row0 hUA'
      · have hconj_blk : ∀ (M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (μ : ℂ) (d' : Fin r → ℂ),
            (∀ k, M k 0 = if k = 0 then μ else 0) →
            (∀ k, M 0 k = if k = 0 then μ else 0) →
            U'.1ᴴ * (M.submatrix Fin.succ Fin.succ) * U'.1 = Matrix.diagonal d' →
            Ublkᴴ * M * Ublk = Matrix.diagonal (Fin.cons μ d') := fun M μ d' hMc hMr hMd => by
          have hL : ∀ i k : Fin (r + 1), (Ublkᴴ * M) i k =
              Fin.cases (M 0 k) (fun i' => Fin.cases 0 (fun k' => (U'.1ᴴ * M.submatrix Fin.succ Fin.succ) i' k') k) i := by
            intro i k
            cases i using Fin.cases with
            | zero =>
              simp [Ublk, Matrix.mul_apply, Fin.sum_univ_succ, conjTranspose_apply]
            | succ i' =>
              cases k using Fin.cases with
              | zero =>
                simp [Ublk, Matrix.mul_apply, Fin.sum_univ_succ, conjTranspose_apply, hMc]
              | succ k' =>
                simp [Ublk, Matrix.mul_apply, Fin.sum_univ_succ, conjTranspose_apply, Matrix.submatrix_apply]
          ext i j
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          cases i using Fin.cases with
          | zero =>
            cases j using Fin.cases with
            | zero =>
              simp [hL, Ublk, hMc]
            | succ j' =>
              have hsum0 : ∑ k : Fin r, M 0 k.succ * U'.1 k j' = 0 :=
                Finset.sum_eq_zero fun k _ => by simp [hMr k.succ]
              simp [hL, Ublk, hsum0, Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero j').symm]
          | succ i' =>
            cases j using Fin.cases with
            | zero =>
              simp [hL, Ublk, Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero i')]
            | succ j' =>
              have hij := congrFun (congrFun hMd i') j'
              simpa [hL, Ublk, Matrix.mul_apply, Matrix.diagonal_apply, Fin.succ_inj] using hij
        have heq : U.1ᴴ * B.1 * U.1 = Ublkᴴ * (Qᴴ * B.1 * Q) * Ublk := by
          simp [U, conjTranspose_mul, Matrix.mul_assoc]
        rw [heq]
        exact hconj_blk (Qᴴ * B.1 * Q) mu b' hB_col0 hB_row0 hUB'

private lemma unitary_conj_zpow {r : ℕ} (U A : Matrix.unitaryGroup (Fin r) ℂ) (d : Fin r → ℂ)
    (hd : ∀ i, d i ≠ 0) (hA : U.1ᴴ * A.1 * U.1 = Matrix.diagonal d) (k : ℤ) :
    U.1ᴴ * (A ^ k).1 * U.1 = Matrix.diagonal (fun i => d i ^ k) := by
  have hU1 : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hU2 : U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  have hpow_nat : ∀ n : ℕ, U.1ᴴ * (A ^ n).1 * U.1 = Matrix.diagonal (fun i => d i ^ n) := fun n => by
    induction n with
    | zero =>
      simp only [pow_zero, Submonoid.coe_one, Matrix.mul_one, hU1]
      ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
    | succ n ih =>
      rw [pow_succ, Submonoid.coe_mul]
      calc U.1ᴴ * ((A ^ n).1 * A.1) * U.1
          = (U.1ᴴ * (A ^ n).1 * U.1) * (U.1ᴴ * A.1 * U.1) := by
              simp only [Matrix.mul_assoc]
              have : U.1 * (U.1ᴴ * (A.1 * U.1)) = A.1 * U.1 := by
                rw [← Matrix.mul_assoc U.1 U.1ᴴ, hU2, Matrix.one_mul]
              rw [this]
        _ = Matrix.diagonal (fun i => d i ^ n) * Matrix.diagonal d := by rw [ih, hA]
        _ = Matrix.diagonal (fun i => d i ^ (n + 1)) := by
              simp [Matrix.diagonal_mul_diagonal, pow_succ]
  cases k with
  | ofNat n => simpa using hpow_nat n
  | negSucc n =>
    have hinv_diag : U.1ᴴ * (A⁻¹).1 * U.1 = Matrix.diagonal (fun i => (d i)⁻¹) := by
      have hmul : (U.1ᴴ * A.1 * U.1) * (U.1ᴴ * (A⁻¹).1 * U.1) = 1 := by
        calc (U.1ᴴ * A.1 * U.1) * (U.1ᴴ * (A⁻¹).1 * U.1)
            = U.1ᴴ * A.1 * (U.1 * U.1ᴴ) * (A⁻¹).1 * U.1 := by simp [Matrix.mul_assoc]
          _ = U.1ᴴ * (A.1 * (A⁻¹).1) * U.1 := by rw [hU2]; simp [Matrix.mul_assoc]
          _ = 1 := by
                rw [show A.1 * (A⁻¹).1 = 1 from congrArg Subtype.val (mul_inv_cancel A),
                  Matrix.mul_one, hU1]
      rw [hA] at hmul
      have hdiag_inv : Matrix.diagonal (fun i => (d i)⁻¹) * Matrix.diagonal d = 1 := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, hd i]
      calc U.1ᴴ * (A⁻¹).1 * U.1
          = Matrix.diagonal (fun i => (d i)⁻¹) * Matrix.diagonal d * (U.1ᴴ * (A⁻¹).1 * U.1) := by
              rw [hdiag_inv, Matrix.one_mul]
        _ = Matrix.diagonal (fun i => (d i)⁻¹) * (Matrix.diagonal d * (U.1ᴴ * (A⁻¹).1 * U.1)) := by
              rw [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i => (d i)⁻¹) := by rw [hmul, Matrix.mul_one]
    have hAinv_pow : ∀ m : ℕ, U.1ᴴ * ((A⁻¹) ^ m).1 * U.1 = Matrix.diagonal (fun i => (d i)⁻¹ ^ m) := fun m => by
      induction m with
      | zero =>
        simp only [pow_zero, Submonoid.coe_one, Matrix.mul_one, hU1]
        ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
      | succ m ih =>
        rw [pow_succ, Submonoid.coe_mul]
        calc U.1ᴴ * (((A⁻¹) ^ m).1 * (A⁻¹).1) * U.1
            = (U.1ᴴ * ((A⁻¹) ^ m).1 * U.1) * (U.1ᴴ * (A⁻¹).1 * U.1) := by
                simp only [Matrix.mul_assoc]
                have : U.1 * (U.1ᴴ * ((A⁻¹).1 * U.1)) = (A⁻¹).1 * U.1 := by
                  rw [← Matrix.mul_assoc U.1 U.1ᴴ, hU2, Matrix.one_mul]
                rw [this]
          _ = Matrix.diagonal (fun i => (d i)⁻¹ ^ m) * Matrix.diagonal (fun i => (d i)⁻¹) := by
                rw [ih, hinv_diag]
          _ = Matrix.diagonal (fun i => (d i)⁻¹ ^ (m + 1)) := by
                simp [Matrix.diagonal_mul_diagonal, pow_succ]
    have hneg_eq : (A ^ Int.negSucc n) = A⁻¹ ^ (n + 1) := by
      rw [zpow_negSucc, ← inv_pow]
    rw [hneg_eq, hAinv_pow (n + 1)]
    congr 1; ext i; rw [zpow_negSucc, inv_pow]

theorem OMA.solution : type_of% @OMA.S_mo_90928.main := by
  refine ⟨comm_irrep_rank_one, ?_, exists_common_orthonormal_eigenvectors, ?_⟩
  · intro r hr
    exact ⟨fun ρ h => by have := comm_irrep_rank_one PUnit r ρ h; omega,
           fun ρ h => by have := comm_irrep_rank_one (Multiplicative (ℤ × ℤ)) r ρ h; omega⟩
  · intro r ρ
    let A := ρ (Multiplicative.ofAdd (1, 0))
    let B := ρ (Multiplicative.ofAdd (0, 1))
    have hAB : A * B = B * A := by rw [← map_mul, mul_comm, map_mul]
    obtain ⟨U, a, b, hnorm, hUA, hUB⟩ := exists_common_orthonormal_eigenvectors r A B hAB
    refine ⟨U, a, b, hnorm, fun m n => ?_⟩
    have ha_ne : ∀ i, a i ≠ 0 := fun i h0 => by have := (hnorm i).1; rw [h0, norm_zero] at this; norm_num at this
    have hb_ne : ∀ i, b i ≠ 0 := fun i h0 => by have := (hnorm i).2; rw [h0, norm_zero] at this; norm_num at this
    have hdecomp : Multiplicative.ofAdd (m, n) =
        Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) ^ m *
        Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ)) ^ n := by
      simp [← ofAdd_zsmul, ← ofAdd_add]
    rw [hdecomp, map_mul, map_zpow, map_zpow, Submonoid.coe_mul]
    have hU2 : U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
    calc U.1ᴴ * ((A ^ m).1 * (B ^ n).1) * U.1
        = (U.1ᴴ * (A ^ m).1 * U.1) * (U.1ᴴ * (B ^ n).1 * U.1) := by
            simp only [Matrix.mul_assoc]
            have : U.1 * (U.1ᴴ * ((B ^ n).1 * U.1)) = (B ^ n).1 * U.1 := by
              rw [← Matrix.mul_assoc U.1 U.1ᴴ, hU2, Matrix.one_mul]
            rw [this]
      _ = Matrix.diagonal (fun i => a i ^ m) * Matrix.diagonal (fun i => b i ^ n) := by
            rw [unitary_conj_zpow U A a ha_ne hUA m, unitary_conj_zpow U B b hb_ne hUB n]
      _ = Matrix.diagonal (fun i => a i ^ m * b i ^ n) := Matrix.diagonal_mul_diagonal _ _
