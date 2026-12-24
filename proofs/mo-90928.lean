import OMAStatements.S_mo_90928
import Mathlib

open scoped Matrix

namespace OMA.S_mo_90928_Proof

private def cdot (r : ℕ) (x y : Fin r → ℂ) : ℂ :=
  ∑ k : Fin r, star (x k) * y k

private lemma cdot_smul_left (r : ℕ) (c : ℂ) (x y : Fin r → ℂ) :
    cdot r (c • x) y = star c * cdot r x y := by
  simp only [cdot, Pi.smul_apply, smul_eq_mul, star_mul', mul_assoc, Finset.mul_sum]

private lemma cdot_smul_right (r : ℕ) (c : ℂ) (x y : Fin r → ℂ) :
    cdot r x (c • y) = c * cdot r x y := by
  simp only [cdot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma cdot_mulVec_right (r : ℕ) (M : Matrix (Fin r) (Fin r) ℂ) (x y : Fin r → ℂ) :
    cdot r x (M.mulVec y) = cdot r (M.conjTranspose.mulVec x) y := by
  simp only [cdot, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Finset.mul_sum,
    Finset.sum_mul, star_sum, star_mul', star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma cdot_unitary_mulVec (r : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) (x y : Fin r → ℂ) :
    cdot r (U.1.mulVec x) (U.1.mulVec y) = cdot r x y := by
  rw [cdot_mulVec_right, Matrix.mulVec_mulVec]
  have h : U.1.conjTranspose * U.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp U.2
  rw [h, Matrix.one_mulVec]

private lemma norm_eq_one_of_star_mul_self (a : ℂ) (h : star a * a = 1) : ‖a‖ = 1 := by
  have hsq : Complex.normSq a = 1 := by
    have : (Complex.normSq a : ℂ) = 1 := by
      rw [Complex.normSq_eq_conj_mul_self]
      simpa using h
    exact_mod_cast this
  rw [Complex.norm_def, hsq, Real.sqrt_one]

private lemma star_mul_self_of_norm_eq_one (a : ℂ) (h : ‖a‖ = 1) : star a * a = 1 := by
  have hsq : Complex.normSq a = 1 := by
    rw [← Complex.sq_norm, h, one_pow]
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, hsq, Complex.ofReal_one]

private lemma inv_eq_star_of_norm_eq_one (a : ℂ) (h : ‖a‖ = 1) : a⁻¹ = star a := by
  have h1 : star a * a = 1 := star_mul_self_of_norm_eq_one a h
  have hne : a ≠ 0 := by
    intro ha
    simp [ha] at h1
  exact inv_eq_of_mul_eq_one_left h1

private lemma eigenvalue_unit_norm (r : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ)
    (v : Fin r → ℂ) (a : ℂ) (hv : cdot r v v = 1) (heig : U.1.mulVec v = a • v) :
    ‖a‖ = 1 := by
  have h : cdot r (U.1.mulVec v) (U.1.mulVec v) = cdot r v v := cdot_unitary_mulVec r U v v
  rw [heig, cdot_smul_left, cdot_smul_right, hv] at h
  simp only [mul_one] at h
  exact norm_eq_one_of_star_mul_self a h

private lemma conjTranspose_eigenvector (r : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ)
    (v : Fin r → ℂ) (a : ℂ) (ha : ‖a‖ = 1) (heig : U.1.mulVec v = a • v) :
    U.1.conjTranspose.mulVec v = star a • v := by
  have h1 : U.1.conjTranspose * U.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp U.2
  have h2 : U.1.conjTranspose.mulVec (a • v) = v := by
    rw [← heig, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  rw [Matrix.mulVec_smul] at h2
  calc U.1.conjTranspose.mulVec v
      = (star a * a) • U.1.conjTranspose.mulVec v := by
          rw [star_mul_self_of_norm_eq_one a ha, one_smul]
    _ = star a • (a • U.1.conjTranspose.mulVec v) := by rw [smul_smul]
    _ = star a • v := by rw [h2]

private lemma exists_unit_vec (r : ℕ) (u : Fin r → ℂ) (hu : u ≠ 0) :
    ∃ c : ℂ, cdot r (c • u) (c • u) = 1 := by
  set s : ℝ := ∑ k : Fin r, Complex.normSq (u k)
  have hs_pos : 0 < s := by
    have ⟨k, hk⟩ : ∃ k : Fin r, u k ≠ 0 := by
      by_contra h
      push Not at h
      exact hu (funext h)
    exact Finset.sum_pos' (fun i _ => Complex.normSq_nonneg (u i))
      ⟨k, Finset.mem_univ k, Complex.normSq_pos.mpr hk⟩
  refine ⟨((Real.sqrt s)⁻¹ : ℝ), ?_⟩
  have hdot : cdot r u u = (s : ℂ) := by
    simp only [cdot, s, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.star_def, Complex.normSq_eq_conj_mul_self]
  rw [cdot_smul_left, cdot_smul_right, hdot]
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hsqrt : (Real.sqrt s : ℂ) * (Real.sqrt s : ℂ) = (s : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (le_of_lt hs_pos)
  have hsqrt_ne : (Real.sqrt s : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr hs_pos
  simp only [Complex.star_def, Complex.ofReal_inv, map_inv₀, Complex.conj_ofReal]
  field_simp [hsqrt_ne]
  rw [sq]
  exact hsqrt.symm

private lemma cdot_self_eq_zero_iff (r : ℕ) (v : Fin r → ℂ) :
    cdot r v v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hsum : (∑ k : Fin r, Complex.normSq (v k) : ℝ) = 0 := by
      have : ((∑ k : Fin r, Complex.normSq (v k) : ℝ) : ℂ) = 0 := by
        rw [Complex.ofReal_sum, ← h]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Complex.star_def, Complex.normSq_eq_conj_mul_self]
      exact_mod_cast this
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg (v k))).mp hsum
    funext k
    exact Complex.normSq_eq_zero.mp (hall k (Finset.mem_univ k))
  · rintro rfl
    simp [cdot]

private lemma exists_joint_orthonormal (r : ℕ) (A B : Matrix.unitaryGroup (Fin r) ℂ)
    (hcomm : A * B = B * A) :
    ∀ (n : ℕ) (W : Submodule ℂ (Fin r → ℂ)),
      Module.finrank ℂ W = n →
      (∀ w ∈ W, A.1.mulVec w ∈ W) →
      (∀ w ∈ W, B.1.mulVec w ∈ W) →
      ∃ (v : Fin n → Fin r → ℂ) (a b : Fin n → ℂ),
        (∀ i, ‖a i‖ = 1 ∧ ‖b i‖ = 1) ∧
        (∀ i j, cdot r (v i) (v j) = if i = j then 1 else 0) ∧
        (∀ i, A.1.mulVec (v i) = a i • v i) ∧
        (∀ i, B.1.mulVec (v i) = b i • v i) ∧
        (∀ i, v i ∈ W) := by
  intro n
  induction n with
  | zero =>
    intro W _ _ _
    exact ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    intro W hdim hAW hBW
    have : Nontrivial W := by
      have hpos : 0 < Module.finrank ℂ W := by omega
      exact Module.nontrivial_of_finrank_pos hpos
    -- Restrict A and B to W
    let fA : W →ₗ[ℂ] W := A.1.mulVecLin.restrict (fun x hx => hAW x hx)
    let fB : W →ₗ[ℂ] W := B.1.mulVecLin.restrict (fun x hx => hBW x hx)
    have hfcomm : ∀ x : W, fA (fB x) = fB (fA x) := by
      intro x
      ext i
      have hM : A.1 * B.1 = B.1 * A.1 := congrArg Subtype.val hcomm
      have hvec := congrFun (congrArg (fun M : Matrix (Fin r) (Fin r) ℂ => M.mulVec x.1) hM) i
      change (A.1.mulVec (B.1.mulVec x.1)) i = (B.1.mulVec (A.1.mulVec x.1)) i
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      exact hvec
    -- Find eigenvalue μ of fA on W
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue fA
    let Eμ : Submodule ℂ (Fin r → ℂ) := W ⊓ Module.End.eigenspace A.1.mulVecLin μ
    have hEμ_ne : Eμ ≠ ⊥ := by
      have hne : Module.End.eigenspace fA μ ≠ ⊥ := hμ
      obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      intro hbot
      have hx_in : x.1 ∈ Eμ := by
        refine ⟨x.2, ?_⟩
        rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff]
        have := Module.End.mem_eigenspace_iff.mp hx_mem
        exact congrArg Subtype.val this
      have hx0 : x.1 = 0 := by
        simpa [hbot] using hx_in
      exact hx_ne (Subtype.ext hx0)
    have : Nontrivial Eμ := Submodule.nontrivial_iff_ne_bot.mpr hEμ_ne
    -- Eμ is invariant under B
    have hBEμ : ∀ x ∈ Eμ, B.1.mulVec x ∈ Eμ := by
      intro x ⟨hxW, hxE⟩
      refine ⟨hBW x hxW, ?_⟩
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at hxE ⊢
      have hM : A.1 * B.1 = B.1 * A.1 := congrArg Subtype.val hcomm
      change A.1.mulVec (B.1.mulVec x) = μ • B.1.mulVec x
      rw [Matrix.mulVec_mulVec, hM, ← Matrix.mulVec_mulVec]
      have hxA : A.1.mulVec x = μ • x := hxE
      rw [hxA, Matrix.mulVec_smul]
    -- Find eigenvalue ν of B restricted to Eμ
    let gB : Eμ →ₗ[ℂ] Eμ := B.1.mulVecLin.restrict hBEμ
    obtain ⟨ν, hν⟩ := Module.End.exists_eigenvalue gB
    have h_exists_ev : ∃ u : Eμ, u ≠ 0 ∧ gB u = ν • u := by
      have hne : Module.End.eigenspace gB ν ≠ ⊥ := hν
      obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      exact ⟨u, hu_ne, (Module.End.mem_eigenspace_iff.mp hu_mem)⟩
    obtain ⟨⟨u, huW, huEμ⟩, hu_ne, hgu⟩ := h_exists_ev
    have hu_vec_ne : u ≠ 0 := by
      intro h0
      apply hu_ne
      ext i
      exact congrFun h0 i
    -- Normalize u to unit vector v₀
    obtain ⟨c, hc⟩ := exists_unit_vec r u hu_vec_ne
    let v₀ : Fin r → ℂ := c • u
    have hv₀W : v₀ ∈ W := W.smul_mem c huW
    have hv₀_unit : cdot r v₀ v₀ = 1 := hc
    have hv₀A : A.1.mulVec v₀ = μ • v₀ := by
      have huA : A.1.mulVec u = μ • u := Module.End.mem_eigenspace_iff.mp huEμ
      simp only [v₀, Matrix.mulVec_smul, huA, smul_comm c μ]
    have hv₀B : B.1.mulVec v₀ = ν • v₀ := by
      have huB : B.1.mulVec u = ν • u := congrArg Subtype.val hgu
      simp only [v₀, Matrix.mulVec_smul, huB, smul_comm c ν]
    have hμ_norm : ‖μ‖ = 1 := eigenvalue_unit_norm r A v₀ μ hv₀_unit hv₀A
    have hν_norm : ‖ν‖ = 1 := eigenvalue_unit_norm r B v₀ ν hv₀_unit hv₀B
    -- Orthogonal complement of v₀ inside W
    let φ : (Fin r → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun w => cdot r v₀ w
        map_add' := fun x y => by simp [cdot, mul_add, Finset.sum_add_distrib]
        map_smul' := fun s x => by simp [cdot_smul_right] }
    let W' : Submodule ℂ (Fin r → ℂ) := W ⊓ LinearMap.ker φ
    have hAW' : ∀ w ∈ W', A.1.mulVec w ∈ W' := by
      intro w ⟨hwW, hwφ⟩
      refine ⟨hAW w hwW, ?_⟩
      change cdot r v₀ (A.1.mulVec w) = 0
      rw [cdot_mulVec_right, conjTranspose_eigenvector r A v₀ μ hμ_norm hv₀A, cdot_smul_left]
      have hw0 : cdot r v₀ w = 0 := hwφ
      rw [hw0, mul_zero]
    have hBW' : ∀ w ∈ W', B.1.mulVec w ∈ W' := by
      intro w ⟨hwW, hwφ⟩
      refine ⟨hBW w hwW, ?_⟩
      change cdot r v₀ (B.1.mulVec w) = 0
      rw [cdot_mulVec_right, conjTranspose_eigenvector r B v₀ ν hν_norm hv₀B, cdot_smul_left]
      have hw0 : cdot r v₀ w = 0 := hwφ
      rw [hw0, mul_zero]
    -- Compute finrank W' = k
    let φW : W →ₗ[ℂ] ℂ := φ.comp W.subtype
    have hφW_surj : Function.Surjective φW := by
      intro z
      refine ⟨⟨z • v₀, W.smul_mem z hv₀W⟩, ?_⟩
      change cdot r v₀ (z • v₀) = z
      rw [cdot_smul_right, hv₀_unit, mul_one]
    have hrange_dim : Module.finrank ℂ (LinearMap.range φW) = 1 := by
      rw [LinearMap.range_eq_top.mpr hφW_surj, finrank_top, Module.finrank_self]
    have hker_equiv : LinearMap.ker φW ≃ₗ[ℂ] W' :=
      { toFun := fun x => ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
        invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hdimW' : Module.finrank ℂ W' = k := by
      have hrn := LinearMap.finrank_range_add_finrank_ker φW
      rw [hrange_dim, hker_equiv.finrank_eq, hdim] at hrn
      omega
    -- Apply induction hypothesis to W'
    obtain ⟨v', a', b', hnorms', horth', hAv', hBv', hv'W'⟩ := ih W' hdimW' hAW' hBW'
    refine ⟨Fin.cons v₀ v', Fin.cons μ a', Fin.cons ν b', ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact ⟨hμ_norm, hν_norm⟩
      · intro j; exact hnorms' j
    · intro i j
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases ?_ ?_ j
        · simpa using hv₀_unit
        · intro j'
          simp only [Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero j').symm, ↓reduceIte]
          exact (hv'W' j').2
      · intro i'
        refine Fin.cases ?_ ?_ j
        · simp only [Fin.cons_succ, Fin.cons_zero, Fin.succ_ne_zero, ↓reduceIte]
          have h0 : cdot r v₀ (v' i') = 0 := (hv'W' i').2
          have hsym : cdot r (v' i') v₀ = star (cdot r v₀ (v' i')) := by
            simp only [cdot, star_sum, star_mul', star_star, mul_comm]
          rw [hsym, h0, star_zero]
        · intro j'
          simpa using horth' i' j'
    · intro i
      refine Fin.cases ?_ ?_ i
      · simpa using hv₀A
      · intro j; simpa using hAv' j
    · intro i
      refine Fin.cases ?_ ?_ i
      · simpa using hv₀B
      · intro j; simpa using hBv' j
    · intro i
      refine Fin.cases ?_ ?_ i
      · simpa using hv₀W
      · intro j; exact (hv'W' j).1

private lemma diag_zpow_conj (r : ℕ) (U M : Matrix.unitaryGroup (Fin r) ℂ)
    (d : Fin r → ℂ) (hd : ∀ i, ‖d i‖ = 1)
    (hM : U.1.conjTranspose * M.1 * U.1 = Matrix.diagonal d) :
    ∀ k : ℤ, U.1.conjTranspose * (M ^ k).1 * U.1 = Matrix.diagonal (fun i => d i ^ k) := by
  have hU1 : U.1.conjTranspose * U.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp U.2
  have hU2 : U.1 * U.1.conjTranspose = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp U.2
  have hmul : ∀ X Y : Matrix (Fin r) (Fin r) ℂ,
      U.1.conjTranspose * (X * Y) * U.1 =
      (U.1.conjTranspose * X * U.1) * (U.1.conjTranspose * Y * U.1) := by
    intro X Y
    calc U.1.conjTranspose * (X * Y) * U.1
        = U.1.conjTranspose * X * (U.1 * U.1.conjTranspose) * Y * U.1 := by
            rw [hU2]; simp [Matrix.mul_assoc]
      _ = (U.1.conjTranspose * X * U.1) * (U.1.conjTranspose * Y * U.1) := by
            simp [Matrix.mul_assoc]
  have hpow : ∀ (N : Matrix.unitaryGroup (Fin r) ℂ) (e : Fin r → ℂ),
      U.1.conjTranspose * N.1 * U.1 = Matrix.diagonal e →
      ∀ n : ℕ, U.1.conjTranspose * (N ^ n).1 * U.1 = Matrix.diagonal (fun i => e i ^ n) := by
    intro N e hN n
    induction n with
    | zero =>
      simp only [pow_zero, OneMemClass.coe_one, Matrix.mul_one, hU1, Matrix.diagonal_one]
    | succ n ih =>
      rw [pow_succ, Submonoid.coe_mul, hmul, ih, hN, Matrix.diagonal_mul_diagonal]
      exact congrArg Matrix.diagonal (funext fun i => (pow_succ (e i) n).symm)
  have hMinv : U.1.conjTranspose * (M⁻¹).1 * U.1 = Matrix.diagonal (fun i => (d i)⁻¹) := by
    have hinv_eq : (M⁻¹).1 = M.1.conjTranspose := by
      have : (M⁻¹).1 = star M.1 := rfl
      rw [this, Matrix.star_eq_conjTranspose]
    rw [hinv_eq]
    have hct : (U.1.conjTranspose * M.1 * U.1).conjTranspose =
        U.1.conjTranspose * M.1.conjTranspose * U.1 := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← hct, hM, Matrix.diagonal_conjTranspose]
    congr 1; funext i
    exact (inv_eq_star_of_norm_eq_one (d i) (hd i)).symm
  intro k
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact hpow M d hM n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    have := hpow M⁻¹ (fun i => (d i)⁻¹) hMinv (n + 1)
    rw [this]
    congr 1; funext i
    rw [zpow_negSucc, ← inv_pow]

private lemma irrep_dim_one :
    ∀ (G : Type) [CommGroup G] (r : ℕ) (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ),
      OMA.S_mo_90928.IsIrrep r G ρ → r = 1 := by
  intro G _ r ρ ⟨hr, hirr⟩
  -- First show every ρ g acts as a scalar
  have hscalar : ∀ g : G, ∃ μ : ℂ, ∀ v : Fin r → ℂ, (ρ g).1.mulVec v = μ • v := by
    intro g
    have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    have : Nontrivial (Fin r → ℂ) := inferInstance
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (ρ g).1.mulVecLin
    let W : Submodule ℂ (Fin r → ℂ) := Module.End.eigenspace (ρ g).1.mulVecLin μ
    have hW_ne : W ≠ ⊥ := hμ
    have hWinv : ∀ h : G, ∀ v ∈ W, (ρ h).1.mulVec v ∈ W := by
      intro h v hv
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      have hcomm : (ρ g).1 * (ρ h).1 = (ρ h).1 * (ρ g).1 := by
        have := congrArg (fun x => (ρ x).1) (mul_comm g h)
        simpa [map_mul] using this
      change (ρ g).1.mulVec ((ρ h).1.mulVec v) = μ • (ρ h).1.mulVec v
      rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec]
      change (ρ h).1.mulVec ((ρ g).1.mulVecLin v) = μ • (ρ h).1.mulVec v
      rw [hv, Matrix.mulVec_smul]
    have hW_top : W = ⊤ := (hirr W hWinv).resolve_left hW_ne
    refine ⟨μ, fun v => ?_⟩
    have hv : v ∈ W := hW_top.symm ▸ Submodule.mem_top
    exact Module.End.mem_eigenspace_iff.mp hv
  -- Now take the 1D span of e₀
  let e₀ : Fin r → ℂ := Pi.single ⟨0, hr⟩ 1
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, hr⟩
    simp [e₀] at this
  let L : Submodule ℂ (Fin r → ℂ) := Submodule.span ℂ {e₀}
  have hL_ne : L ≠ ⊥ := by
    intro hbot
    have : e₀ ∈ (⊥ : Submodule ℂ (Fin r → ℂ)) := hbot ▸ Submodule.subset_span (by simp)
    exact he₀_ne this
  have hLinv : ∀ g : G, ∀ v ∈ L, (ρ g).1.mulVec v ∈ L := by
    intro g v hv
    obtain ⟨μ, hμ⟩ := hscalar g
    rw [hμ v]
    exact L.smul_mem μ hv
  have hL_top : L = ⊤ := (hirr L hLinv).resolve_left hL_ne
  by_contra hrne
  have hr2 : 1 < r := by omega
  let e₁ : Fin r → ℂ := Pi.single ⟨1, hr2⟩ 1
  have he₁_mem : e₁ ∈ L := hL_top.symm ▸ Submodule.mem_top
  rw [Submodule.mem_span_singleton] at he₁_mem
  obtain ⟨c, hc⟩ := he₁_mem
  have := congrFun hc ⟨1, hr2⟩
  simp [e₀, e₁] at this

private lemma sim_diag_comm :
    ∀ (r : ℕ) (A B : Matrix.unitaryGroup (Fin r) ℂ),
      A * B = B * A →
      ∃ (U : Matrix.unitaryGroup (Fin r) ℂ) (a b : Fin r → ℂ),
        (∀ i, ‖a i‖ = 1 ∧ ‖b i‖ = 1) ∧
        U.1.conjTranspose * A.1 * U.1 = Matrix.diagonal a ∧
        U.1.conjTranspose * B.1 * U.1 = Matrix.diagonal b := by
  intro r A B hcomm
  have htop_dim : Module.finrank ℂ (⊤ : Submodule ℂ (Fin r → ℂ)) = r := by
    rw [finrank_top, Module.finrank_fin_fun]
  obtain ⟨v, a, b, hnorms, horth, hAv, hBv, _⟩ :=
    exists_joint_orthonormal r A B hcomm r ⊤ htop_dim (fun _ _ => trivial) (fun _ _ => trivial)
  let Umat : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j => v j i
  have hU_mem : Umat ∈ Matrix.unitaryGroup (Fin r) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [Umat, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, cdot] using horth i j
  let U : Matrix.unitaryGroup (Fin r) ℂ := ⟨Umat, hU_mem⟩
  have hU_left : U.1.conjTranspose * U.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp U.2
  have hdiag : ∀ (M : Matrix (Fin r) (Fin r) ℂ) (d : Fin r → ℂ),
      (∀ j, M.mulVec (v j) = d j • v j) →
      U.1.conjTranspose * M * U.1 = Matrix.diagonal d := by
    intro M d hd
    have hMU : M * U.1 = U.1 * Matrix.diagonal d := by
      ext i j
      have h1 : (M * U.1) i j = (M.mulVec (v j)) i := by
        simp [U, Umat, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      have h2 : (U.1 * Matrix.diagonal d) i j = (d j • v j) i := by
        simp [U, Umat, Matrix.mul_diagonal, mul_comm]
      rw [h1, h2, hd j]
    calc U.1.conjTranspose * M * U.1
        = U.1.conjTranspose * (M * U.1) := by rw [Matrix.mul_assoc]
      _ = U.1.conjTranspose * (U.1 * Matrix.diagonal d) := by rw [hMU]
      _ = (U.1.conjTranspose * U.1) * Matrix.diagonal d := by rw [Matrix.mul_assoc]
      _ = Matrix.diagonal d := by rw [hU_left, Matrix.one_mul]
  exact ⟨U, a, b, hnorms, hdiag A.1 a hAv, hdiag B.1 b hBv⟩

end OMA.S_mo_90928_Proof

theorem OMA.solution : type_of% @OMA.S_mo_90928.main := by
  refine ⟨OMA.S_mo_90928_Proof.irrep_dim_one, ?_, OMA.S_mo_90928_Proof.sim_diag_comm, ?_⟩
  · intro r hr
    refine ⟨?_, ?_⟩
    · intro ρ hirr
      have := OMA.S_mo_90928_Proof.irrep_dim_one PUnit r ρ hirr
      omega
    · intro ρ hirr
      have := OMA.S_mo_90928_Proof.irrep_dim_one (Multiplicative (ℤ × ℤ)) r ρ hirr
      omega
  · intro r ρ
    let g1 : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd (1, 0)
    let g2 : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd (0, 1)
    let A : Matrix.unitaryGroup (Fin r) ℂ := ρ g1
    let B : Matrix.unitaryGroup (Fin r) ℂ := ρ g2
    have hcomm : A * B = B * A := by
      have h1 : A * B = ρ (g1 * g2) := (map_mul ρ g1 g2).symm
      have h2 : B * A = ρ (g2 * g1) := (map_mul ρ g2 g1).symm
      rw [h1, h2, mul_comm]
    obtain ⟨U, a, b, hnorms, hA, hB⟩ := OMA.S_mo_90928_Proof.sim_diag_comm r A B hcomm
    refine ⟨U, a, b, hnorms, ?_⟩
    intro m n
    have hgen : Multiplicative.ofAdd (m, n) = g1 ^ m * g2 ^ n := by
      change Multiplicative.ofAdd (m, n) =
        Multiplicative.ofAdd (m • ((1 : ℤ), (0 : ℤ)) + n • ((0 : ℤ), (1 : ℤ)))
      congr 1
      ext <;> simp
    have hU2 : U.1 * U.1.conjTranspose = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp U.2
    rw [hgen, map_mul, map_zpow, map_zpow, Submonoid.coe_mul]
    calc U.1.conjTranspose * ((A ^ m).1 * (B ^ n).1) * U.1
        = U.1.conjTranspose * (A ^ m).1 * (U.1 * U.1.conjTranspose) * (B ^ n).1 * U.1 := by
            rw [hU2]; simp [Matrix.mul_assoc]
      _ = (U.1.conjTranspose * (A ^ m).1 * U.1) * (U.1.conjTranspose * (B ^ n).1 * U.1) := by
            simp [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => a i ^ m) * Matrix.diagonal (fun i => b i ^ n) := by
            rw [OMA.S_mo_90928_Proof.diag_zpow_conj r U A a (fun i => (hnorms i).1) hA m,
                OMA.S_mo_90928_Proof.diag_zpow_conj r U B b (fun i => (hnorms i).2) hB n]
      _ = Matrix.diagonal (fun i => a i ^ m * b i ^ n) := Matrix.diagonal_mul_diagonal _ _
