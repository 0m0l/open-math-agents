import OMAStatements.S_mo_232412

namespace OMA.P_mo_232412

open Matrix Complex

/-- Any isometry of a finite-dimensional complex inner product space admits an orthonormal
eigenbasis whose eigenvalues all lie on the unit circle. -/
private lemma unitary_orthonormal_eigenbasis :
    ∀ (m : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [FiniteDimensional ℂ E] (_ : Module.finrank ℂ E = m)
      (T : E →ₗ[ℂ] E) (_ : ∀ x y : E, inner ℂ (T x) (T y) = inner ℂ x y),
      ∃ (v : Fin m → E) (lam : Fin m → ℂ),
        Orthonormal ℂ v ∧ (∀ k, T (v k) = lam k • v k) ∧ (∀ k, ‖lam k‖ = 1)
  | 0, _, _, _, _, _, _, _ =>
    ⟨Fin.elim0, Fin.elim0, ⟨fun k => k.elim0, fun k => k.elim0⟩, fun k => k.elim0, fun k => k.elim0⟩
  | m + 1, E, _, _, _, hm, T, hT => by
    have hnorm : ∀ x : E, ‖T x‖ = ‖x‖ := fun x => by
      have hsq : (‖T x‖ : ℝ) ^ 2 = (‖x‖ : ℝ) ^ 2 := by
        have := hT x x
        rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
        exact_mod_cast this
      nlinarith [norm_nonneg (T x), norm_nonneg x]
    have : Nontrivial E := (Module.finrank_pos_iff (R := ℂ)).mp (by omega)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
    obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
    have hw_norm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw.2
    let v0 : E := ((‖w‖ : ℂ)⁻¹) • w
    have hv0_norm : ‖v0‖ = 1 := by simp [v0, norm_smul, inv_mul_cancel₀ hw_norm]
    have hv0_ne : v0 ≠ 0 := fun h => by rw [h, norm_zero] at hv0_norm; exact zero_ne_one hv0_norm
    have hv0_eig : T v0 = μ • v0 := by
      dsimp only [v0]; rw [map_smul, hw.apply_eq_smul, smul_comm]
    have hμ_norm : ‖μ‖ = 1 := by
      have h1 := hnorm v0
      rw [hv0_eig, norm_smul, hv0_norm, mul_one] at h1
      exact h1
    have hμ_ne : μ ≠ 0 := fun h => by rw [h, norm_zero] at hμ_norm; exact zero_ne_one hμ_norm
    let L : Submodule ℂ E := Submodule.span ℂ {v0}
    let W : Submodule ℂ E := Lᗮ
    have hW_finrank : Module.finrank ℂ W = m := by
      have hsum := Submodule.finrank_add_finrank_orthogonal L
      have hL : Module.finrank ℂ L = 1 := finrank_span_singleton hv0_ne
      dsimp only [W]; omega
    have hTW : ∀ x ∈ W, T x ∈ W := by
      intro x hx
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hx ⊢
      have h0 : inner ℂ (T v0) (T x) = 0 := by rw [hT, hx]
      rw [hv0_eig, inner_smul_left] at h0
      exact (mul_eq_zero.mp h0).resolve_left (star_ne_zero.mpr hμ_ne)
    let TW : W →ₗ[ℂ] W := T.restrict hTW
    have hTW_iso : ∀ x y : W, inner ℂ (TW x) (TW y) = inner ℂ x y := fun x y => hT x.1 y.1
    obtain ⟨vW, lamW, hvW_on, hvW_eig, hlamW_norm⟩ :=
      unitary_orthonormal_eigenbasis m hW_finrank TW hTW_iso
    refine ⟨Fin.cons v0 (fun k => (vW k : E)), Fin.cons μ lamW, ?_, ?_, ?_⟩
    · rw [orthonormal_iff_ite]
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [inner_self_eq_norm_sq_to_K, hv0_norm]
      · simp only [Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero j').symm, ↓reduceIte]
        exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (vW j').2
      · simp only [Fin.cons_succ, Fin.cons_zero, Fin.succ_ne_zero, ↓reduceIte]
        exact (Submodule.mem_orthogonal_singleton_iff_inner_left).mp (vW i').2
      · simp only [Fin.cons_succ, Fin.succ_inj]
        exact (orthonormal_iff_ite.mp hvW_on) i' j'
    · intro k
      refine Fin.cases hv0_eig (fun k' => ?_) k
      simpa [Fin.cons_succ, TW] using congrArg Subtype.val (hvW_eig k')
    · intro k
      exact Fin.cases hμ_norm hlamW_norm k

/-- Every unitary matrix `A ∈ U(n)` admits a unitary diagonalization `A = V * diag(λ) * Vᴴ`
with `‖λ k‖ = 1`. -/
private lemma unitary_diag {n : ℕ} (A : Matrix.unitaryGroup (Fin n) ℂ) :
    ∃ (V : Matrix.unitaryGroup (Fin n) ℂ) (lam : Fin n → ℂ),
      A.1 = V.1 * Matrix.diagonal lam * star V.1 ∧ ∀ k, ‖lam k‖ = 1 := by
  let T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) := Matrix.toLpLin 2 2 A.1
  have hT : ∀ x y : EuclideanSpace ℂ (Fin n), inner ℂ (T x) (T y) = inner ℂ x y := by
    intro x y
    have hA' : star A.1 * A.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp A.2
    have h1 : inner ℂ (T x) (T y) = (star (A.1 *ᵥ x.ofLp)) ⬝ᵥ (A.1 *ᵥ y.ofLp) := by
      simp [T, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct_comm]
    have h2 : inner ℂ x y = (star x.ofLp) ⬝ᵥ y.ofLp := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [h1, h2, Matrix.star_mulVec, ← Matrix.star_eq_conjTranspose, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, hA', Matrix.vecMul_one]
  obtain ⟨v, lam, hv_on, hv_eig, hlam_norm⟩ :=
    unitary_orthonormal_eigenbasis n (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := n)) T hT
  let Vmat : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => (v j).ofLp i
  have hV_mem : Vmat ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext j k
    have hjk := (orthonormal_iff_ite.mp hv_on) j k
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hjk
    simpa [Vmat, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      dotProduct, Matrix.one_apply, mul_comm, eq_comm] using hjk
  let V : Matrix.unitaryGroup (Fin n) ℂ := ⟨Vmat, hV_mem⟩
  have hAV : A.1 * V.1 = V.1 * Matrix.diagonal lam := by
    ext i k
    rw [Matrix.mul_diagonal]
    have hk := congrFun (congrArg WithLp.ofLp (hv_eig k)) i
    simpa [T, V, Vmat, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      mul_comm] using hk
  have hVmul : V.1 * star V.1 = 1 := Matrix.mem_unitaryGroup_iff.mp V.2
  refine ⟨V, lam, ?_, hlam_norm⟩
  calc A.1 = A.1 * (V.1 * star V.1) := by rw [hVmul, Matrix.mul_one]
    _ = (A.1 * V.1) * star V.1 := (Matrix.mul_assoc _ _ _).symm
    _ = V.1 * Matrix.diagonal lam * star V.1 := by rw [hAV]

end OMA.P_mo_232412

theorem OMA.solution : type_of% @OMA.S_mo_232412.main := by
  intro n u
  open OMA.P_mo_232412 in
  have hpath : IsPathConnected
      (Subgroup.centralizer ({u} : Set (Matrix.unitaryGroup (Fin n) ℂ)) :
        Set (Matrix.unitaryGroup (Fin n) ℂ)) := by
    refine ⟨1, Subgroup.one_mem _, fun A hA => ?_⟩
    obtain ⟨V, lam, hAeq, hlam⟩ := unitary_diag A
    have hV : V.1 * star V.1 = 1 := Matrix.mem_unitaryGroup_iff.mp V.2
    have hV' : star V.1 * V.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp V.2
    have hAu : A.1 * u.1 = u.1 * A.1 := by
      have := Subgroup.mem_centralizer_iff.mp hA u rfl
      exact (congrArg Subtype.val this).symm
    let W : Matrix (Fin n) (Fin n) ℂ := star V.1 * u.1 * V.1
    have hWcomm : Matrix.diagonal lam * W = W * Matrix.diagonal lam := by
      calc Matrix.diagonal lam * W
          = (star V.1 * V.1) * Matrix.diagonal lam * (star V.1 * u.1 * V.1) := by
            rw [hV', Matrix.one_mul]
        _ = star V.1 * (V.1 * Matrix.diagonal lam * star V.1) * u.1 * V.1 := by
            simp only [Matrix.mul_assoc]
        _ = star V.1 * (A.1 * u.1) * V.1 := by rw [← hAeq]; simp only [Matrix.mul_assoc]
        _ = star V.1 * (u.1 * A.1) * V.1 := by rw [hAu]
        _ = (star V.1 * u.1 * V.1) * Matrix.diagonal lam * (star V.1 * V.1) := by
            rw [hAeq]; simp only [Matrix.mul_assoc]
        _ = W * Matrix.diagonal lam := by rw [hV', Matrix.mul_one]
    have hWzero : ∀ j k : Fin n, lam j ≠ lam k → W j k = 0 := by
      intro j k hne
      have he := congrFun (congrFun hWcomm j) k
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at he
      have hsub : (lam j - lam k) * W j k = 0 := by linear_combination he
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
    let diagPath (t : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.diagonal (fun k => Complex.exp (((t * Complex.arg (lam k) : ℝ) : ℂ) * Complex.I))
    have hdiag_unitary : ∀ t : ℝ, star (diagPath t) * diagPath t = 1 := by
      intro t
      ext j k
      simp only [diagPath, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with hjk
      · subst hjk
        have hconj : star (Complex.exp (((t * Complex.arg (lam j) : ℝ) : ℂ) * Complex.I)) =
            Complex.exp (-(((t * Complex.arg (lam j) : ℝ) : ℂ) * Complex.I)) := by
          simp [← Complex.exp_conj]
        rw [Pi.star_apply, hconj, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      · rfl
    let γval (t : ℝ) : Matrix (Fin n) (Fin n) ℂ := V.1 * diagPath t * star V.1
    have hγ_mem : ∀ t : ℝ, γval t ∈ Matrix.unitaryGroup (Fin n) ℂ := fun t => by
      rw [Matrix.mem_unitaryGroup_iff']
      dsimp only [γval]
      rw [StarMul.star_mul, StarMul.star_mul, star_star]
      calc V.1 * (star (diagPath t) * star V.1) * (V.1 * diagPath t * star V.1)
          = V.1 * star (diagPath t) * (star V.1 * V.1) * diagPath t * star V.1 := by
            simp only [Matrix.mul_assoc]
        _ = V.1 * (star (diagPath t) * diagPath t) * star V.1 := by
            rw [hV', Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hdiag_unitary t, Matrix.mul_one, hV]
    let γ : Path (1 : Matrix.unitaryGroup (Fin n) ℂ) A :=
      { toFun := fun t => ⟨γval t.1, hγ_mem t.1⟩
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          refine continuous_pi fun i => continuous_pi fun j => ?_
          simp only [γval, diagPath, Matrix.mul_apply]
          fun_prop
        source' := by
          apply Subtype.ext
          have hd0 : diagPath 0 = 1 := by
            ext j k; simp [diagPath, Matrix.diagonal_apply, Matrix.one_apply]
          simp [γval, hd0, hV]
        target' := by
          apply Subtype.ext
          have hd1 : diagPath 1 = Matrix.diagonal lam := by
            ext j k; simp only [diagPath, Matrix.diagonal_apply, one_mul]
            split_ifs with hjk
            · subst hjk
              have := Complex.norm_mul_exp_arg_mul_I (lam j)
              rwa [hlam j, Complex.ofReal_one, one_mul] at this
            · rfl
          simp [γval, hd1, hAeq] }
    refine ⟨γ, fun t => ?_⟩
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]; intro v hv; rw [Set.mem_singleton_iff.mp hv]
    apply Subtype.ext
    change u.1 * γval t.1 = γval t.1 * u.1
    have hDcomm : diagPath t.1 * W = W * diagPath t.1 := by
      ext j k
      simp only [diagPath, Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hjk : lam j = lam k
      · rw [hjk, mul_comm]
      · rw [hWzero j k hjk, mul_zero, zero_mul]
    have hu_eq : u.1 = V.1 * W * star V.1 := by
      calc u.1 = (V.1 * star V.1) * u.1 * (V.1 * star V.1) := by
            rw [hV, Matrix.one_mul, Matrix.mul_one]
        _ = V.1 * W * star V.1 := by simp only [W, Matrix.mul_assoc]
    calc u.1 * γval t.1
        = V.1 * W * (star V.1 * V.1) * diagPath t.1 * star V.1 := by
          rw [hu_eq]; simp only [γval, Matrix.mul_assoc]
      _ = V.1 * (W * diagPath t.1) * star V.1 := by
          rw [hV', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V.1 * (diagPath t.1 * W) * star V.1 := by rw [hDcomm]
      _ = V.1 * diagPath t.1 * (star V.1 * V.1) * W * star V.1 := by
          rw [hV', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = γval t.1 * u.1 := by
          rw [hu_eq]; simp only [γval, Matrix.mul_assoc]
  exact hpath.isConnected
