import OMAStatements.S_mo_217798

/-!
# Proof for mo-217798: Relation between complex Clifford algebras and Azumaya algebras

We classify when `CliffordAlgebra Q` and `CliffordAlgebra.even Q` for a
finite-dimensional complex quadratic form `Q : QuadraticForm ℂ V` are Azumaya
algebras over `ℂ` and over their center.
-/

namespace OMA.P_mo_217798

open scoped TensorProduct Matrix
open QuadraticMap CliffordAlgebra

section GeneralAzumaya

lemma not_isAzumaya_prod {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    ¬ IsAzumaya ℂ (Matrix n n ℂ × Matrix n n ℂ) := by
  intro hAz
  have hcent : Algebra.IsCentral ℂ (Matrix n n ℂ × Matrix n n ℂ) := inferInstance
  have hmem : ((1, 0) : Matrix n n ℂ × Matrix n n ℂ) ∈
      Subalgebra.center ℂ (Matrix n n ℂ × Matrix n n ℂ) := by
    rw [Subalgebra.mem_center_iff]
    intro y
    ext <;> simp
  obtain ⟨z, hz⟩ :=
    (Algebra.IsCentral.mem_center_iff ℂ (x := ((1, 0) : Matrix n n ℂ × Matrix n n ℂ))).mp hmem
  rw [Algebra.algebraMap_eq_smul_one] at hz
  have h1 : (1 : Matrix n n ℂ) = z • (1 : Matrix n n ℂ) := congrArg Prod.fst hz
  have h2 : (0 : Matrix n n ℂ) = z • (1 : Matrix n n ℂ) := congrArg Prod.snd hz
  have h10 : (1 : Matrix n n ℂ) = 0 := h1.trans h2.symm
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hcontra := congrArg (fun M : Matrix n n ℂ => M i₀ i₀) h10
  simp at hcontra

lemma not_isAzumaya_of_algHom_ne_zero {A B : Type*} [Ring A] [Algebra ℂ A]
    [Ring B] [Nontrivial B] [Algebra ℂ B]
    (f : A →ₐ[ℂ] B) (x : A) (hx0 : x ≠ 0) (hfx : f x = 0) :
    ¬ IsAzumaya ℂ A := by
  intro hAz
  have hsurj := hAz.bij.2
  have hex : ∃ φ : Module.Dual ℂ A, φ x ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hx0 ((Module.forall_dual_apply_eq_zero_iff ℂ x).mp hnone)
  obtain ⟨φ, hφ⟩ := hex
  let ψ : Module.Dual ℂ A := (φ x)⁻¹ • φ
  have hψ : ψ x = 1 := by simp [ψ, inv_mul_cancel₀ hφ]
  let T : Module.End ℂ A := ψ.smulRight (1 : A)
  obtain ⟨t, ht⟩ := hsurj T
  have hkill : ∀ s : A ⊗[ℂ] Aᵐᵒᵖ, f (AlgHom.mulLeftRight ℂ A s x) = 0 := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [AlgHom.mulLeftRight_apply, hfx]
    | add u v hu hv => simp [map_add, hu, hv]
  have hTx : AlgHom.mulLeftRight ℂ A t x = 1 := by
    rw [ht]
    simp [T, hψ]
  have h0 : f 1 = 0 := by
    rw [← hTx]
    exact hkill t
  rw [map_one] at h0
  exact one_ne_zero h0

lemma matrix_center_eq_scalar {R k : Type*} [CommRing R] [Fintype k] [DecidableEq k]
    {M : Matrix k k R} (hM : M ∈ Subring.center (Matrix k k R)) :
    ∃ r : R, Matrix.scalar k r = M :=
  Matrix.mem_range_scalar_iff_commute_single'.mpr fun i j =>
    Subring.mem_center_iff.mp hM (Matrix.single i j 1)

lemma isAzumaya_center_of_equiv_matrix {R A k : Type*} [CommRing R] [Nontrivial R] [Algebra ℂ R]
    [Ring A] [Algebra ℂ A] [Fintype k] [DecidableEq k] [Nonempty k]
    (e : A ≃ₐ[ℂ] Matrix k k R) :
    IsAzumaya (Subring.center A) A ∧ Nonempty (Subalgebra.center ℂ A ≃ₐ[ℂ] R) := by
  let S := Subring.center A
  have hmem_scalar : ∀ r : R, e.symm (Matrix.scalar k r) ∈ S := by
    intro r
    rw [Subring.mem_center_iff]
    intro a
    apply e.injective
    simp only [map_mul, e.apply_symm_apply]
    exact (Matrix.scalar_comm r (fun _ => mul_comm r _) (e a)).symm
  let eR : R ≃+* S :=
    { toFun := fun r => ⟨e.symm (Matrix.scalar k r), hmem_scalar r⟩
      invFun := fun s => (e s.1) (Classical.arbitrary k) (Classical.arbitrary k)
      left_inv := fun r => by simp [e.apply_symm_apply, Matrix.scalar_apply]
      right_inv := fun s => by
        ext1
        have hs : e s.1 ∈ Subring.center (Matrix k k R) := by
          rw [Subring.mem_center_iff]
          intro M
          have h := congrArg e (Subring.mem_center_iff.mp s.2 (e.symm M))
          simpa using h
        obtain ⟨r, hr⟩ := matrix_center_eq_scalar hs
        have hdiag : (e s.1) (Classical.arbitrary k) (Classical.arbitrary k) = r := by
          rw [← hr]
          simp [Matrix.scalar_apply]
        change e.symm (Matrix.scalar k ((e s.1) (Classical.arbitrary k) (Classical.arbitrary k))) = s.1
        rw [hdiag, hr, e.symm_apply_apply]
      map_mul' := fun r₁ r₂ => by
        ext1
        change e.symm (Matrix.scalar k (r₁ * r₂)) =
          e.symm (Matrix.scalar k r₁) * e.symm (Matrix.scalar k r₂)
        rw [map_mul (Matrix.scalar k), map_mul e.symm]
      map_add' := fun r₁ r₂ => by
        ext1
        change e.symm (Matrix.scalar k (r₁ + r₂)) =
          e.symm (Matrix.scalar k r₁) + e.symm (Matrix.scalar k r₂)
        rw [map_add (Matrix.scalar k), map_add e.symm] }
  have heR_alg : Nonempty (Subalgebra.center ℂ A ≃ₐ[ℂ] R) := by
    refine ⟨{
      toFun := fun s => (e s.1) (Classical.arbitrary k) (Classical.arbitrary k)
      invFun := fun r => ⟨e.symm (Matrix.scalar k r), by
        rw [Subalgebra.mem_center_iff]
        intro a
        exact Subring.mem_center_iff.mp (hmem_scalar r) a⟩
      left_inv := fun s => by
        ext1
        exact congrArg Subtype.val
          (eR.right_inv ⟨s.1, Subring.mem_center_iff.mpr fun a => Subalgebra.mem_center_iff.mp s.2 a⟩)
      right_inv := fun r => eR.left_inv r
      map_mul' := fun s₁ s₂ =>
        eR.symm.map_mul
          ⟨s₁.1, Subring.mem_center_iff.mpr fun a => Subalgebra.mem_center_iff.mp s₁.2 a⟩
          ⟨s₂.1, Subring.mem_center_iff.mpr fun a => Subalgebra.mem_center_iff.mp s₂.2 a⟩
      map_add' := fun s₁ s₂ =>
        eR.symm.map_add
          ⟨s₁.1, Subring.mem_center_iff.mpr fun a => Subalgebra.mem_center_iff.mp s₁.2 a⟩
          ⟨s₂.1, Subring.mem_center_iff.mpr fun a => Subalgebra.mem_center_iff.mp s₂.2 a⟩
      commutes' := fun z => by
        change (e (algebraMap ℂ A z)) (Classical.arbitrary k) (Classical.arbitrary k) =
          algebraMap ℂ R z
        rw [AlgEquiv.commutes]
        simp [Matrix.algebraMap_eq_diagonal] }⟩
  let eS : Matrix k k S ≃ₐ[S] A :=
    { toFun := fun M => e.symm (M.map eR.symm)
      invFun := fun a => (e a).map eR
      left_inv := fun M => by
        ext i j
        simp [e.apply_symm_apply]
      right_inv := fun a => by
        apply e.injective
        simp only [e.apply_symm_apply]
        ext i j
        simp
      map_mul' := fun M N => by
        apply e.injective
        simp only [map_mul, e.apply_symm_apply]
        ext i j
        simp [Matrix.mul_apply, map_sum, map_mul]
      map_add' := fun M N => by
        apply e.injective
        simp only [map_add, e.apply_symm_apply]
        ext i j
        simp [map_add]
      commutes' := fun s => by
        have hmap : (algebraMap S (Matrix k k S) s).map (eR.symm : S → R) =
            Matrix.scalar k (eR.symm s) := by
          ext i j
          simp only [Matrix.map_apply, Matrix.algebraMap_matrix_apply, Matrix.scalar_apply,
            Matrix.diagonal_apply]
          split_ifs <;> simp
        rw [hmap]
        change (eR (eR.symm s)).1 = s.1
        rw [eR.apply_symm_apply] }
  have : IsAzumaya S (Matrix k k S) := IsAzumaya.matrix S k
  exact ⟨IsAzumaya.of_AlgEquiv S (Matrix k k S) A eS, heR_alg⟩

end GeneralAzumaya

section CliffordPeriodicity

noncomputable def Q_std (n : ℕ) : QuadraticForm ℂ (Fin n → ℂ) :=
  QuadraticMap.weightedSumSquares ℂ (1 : Fin n → ℂ)

lemma Q_std_apply (n : ℕ) (v : Fin n → ℂ) : Q_std n v = ∑ i : Fin n, v i * v i := by
  simp [Q_std, QuadraticMap.weightedSumSquares_apply]

noncomputable def algEquivCMatrix1 : ℂ ≃ₐ[ℂ] Matrix (Fin 1) (Fin 1) ℂ where
  toFun z := Matrix.of fun _ _ => z
  invFun M := M 0 0
  left_inv _ := rfl
  right_inv M := by ext i j; fin_cases i; fin_cases j; rfl
  map_mul' _ _ := by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  map_add' _ _ := by ext; simp
  commutes' _ := by ext i j; fin_cases i; fin_cases j; simp [Matrix.algebraMap_eq_diagonal]

noncomputable def cliffordQ0 : CliffordAlgebra (Q_std 0) ≃ₐ[ℂ] Matrix (Fin 1) (Fin 1) ℂ :=
  let F : CliffordAlgebra (Q_std 0) →ₐ[ℂ] ℂ :=
    CliffordAlgebra.lift (Q_std 0) ⟨0, fun v => by
      rw [Subsingleton.elim v 0]
      simp [Q_std_apply]⟩
  let G : ℂ →ₐ[ℂ] CliffordAlgebra (Q_std 0) := Algebra.ofId ℂ _
  have hFG : F.comp G = AlgHom.id ℂ ℂ := by ext1
  have hGF : G.comp F = AlgHom.id ℂ (CliffordAlgebra (Q_std 0)) := by
    apply CliffordAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    change G (F (ι (Q_std 0) v)) = ι (Q_std 0) v
    rw [Subsingleton.elim v 0, map_zero, map_zero, map_zero]
  (AlgEquiv.ofAlgHom F G hFG hGF).trans algEquivCMatrix1

noncomputable def cliffordQ1Prod : CliffordAlgebra (Q_std 1) ≃ₐ[ℂ] ℂ × ℂ :=
  let F_lin : (Fin 1 → ℂ) →ₗ[ℂ] ℂ × ℂ :=
    { toFun := fun v => (v 0, -v 0)
      map_add' := fun _ _ => Prod.ext (by simp) (by simp; ring)
      map_smul' := fun _ _ => Prod.ext (by simp) (by simp) }
  let F : CliffordAlgebra (Q_std 1) →ₐ[ℂ] ℂ × ℂ :=
    CliffordAlgebra.lift (Q_std 1) ⟨F_lin, fun v => by ext <;> simp [F_lin, Q_std_apply]⟩
  let e : CliffordAlgebra (Q_std 1) := ι (Q_std 1) ![1]
  have he2 : e * e = 1 := by
    dsimp only [e]
    rw [ι_sq_scalar, Q_std_apply]
    simp
  have hFe : F e = (1, -1) := by
    dsimp only [F, e]
    rw [lift_ι_apply]
    simp [F_lin]
  have hmul : ∀ p₁ q₁ p₂ q₂ : ℂ,
      (p₁ • (1 : CliffordAlgebra (Q_std 1)) + q₁ • e) * (p₂ • 1 + q₂ • e) =
        (p₁ * p₂ + q₁ * q₂) • 1 + (p₁ * q₂ + q₁ * p₂) • e := by
    intro p₁ q₁ p₂ q₂
    rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm,
      smul_mul_smul_comm, smul_mul_smul_comm, one_mul, mul_one, one_mul, he2]
    simp only [add_smul]
    abel
  let G : ℂ × ℂ →ₐ[ℂ] CliffordAlgebra (Q_std 1) :=
    { toFun := fun ab => (2⁻¹ * (ab.1 + ab.2)) • 1 + (2⁻¹ * (ab.1 - ab.2)) • e
      map_one' := by
        change (2⁻¹ * (1 + 1)) • (1 : CliffordAlgebra (Q_std 1)) + (2⁻¹ * (1 - 1)) • e = 1
        norm_num
      map_mul' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => by
        dsimp only
        simp only [Prod.fst_mul, Prod.snd_mul]
        rw [hmul]
        congr 1 <;> congr 1 <;> ring
      map_zero' := by simp
      map_add' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => by
        simp only [Prod.fst_add, Prod.snd_add]
        rw [show 2⁻¹ * (a₁ + a₂ + (b₁ + b₂)) = 2⁻¹ * (a₁ + b₁) + 2⁻¹ * (a₂ + b₂) by ring,
          show 2⁻¹ * (a₁ + a₂ - (b₁ + b₂)) = 2⁻¹ * (a₁ - b₁) + 2⁻¹ * (a₂ - b₂) by ring,
          add_smul, add_smul]
        abel
      commutes' := fun z => by
        change (2⁻¹ * (z + z)) • (1 : CliffordAlgebra (Q_std 1)) + (2⁻¹ * (z - z)) • e =
          algebraMap ℂ _ z
        rw [sub_self, mul_zero, zero_smul, add_zero, show 2⁻¹ * (z + z) = z by ring,
          Algebra.algebraMap_eq_smul_one] }
  have hFG : F.comp G = AlgHom.id ℂ (ℂ × ℂ) := by
    apply AlgHom.ext
    rintro ⟨a, b⟩
    change F ((2⁻¹ * (a + b)) • (1 : CliffordAlgebra (Q_std 1)) + (2⁻¹ * (a - b)) • e) = (a, b)
    rw [map_add, map_smul, map_smul, map_one, hFe]
    exact Prod.ext (by simp; ring) (by simp; ring)
  have hGF : G.comp F = AlgHom.id ℂ (CliffordAlgebra (Q_std 1)) := by
    apply CliffordAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    have hv : v = v 0 • ![1] := by
      ext i
      fin_cases i
      simp
    change G (F (ι (Q_std 1) v)) = ι (Q_std 1) v
    have hGe : G (F e) = e := by
      rw [hFe]
      change ((2⁻¹ : ℂ) * (1 + -1)) • (1 : CliffordAlgebra (Q_std 1)) +
          ((2⁻¹ : ℂ) * (1 - -1)) • e = e
      rw [show (2⁻¹ : ℂ) * (1 + -1) = 0 by norm_num,
        show (2⁻¹ : ℂ) * (1 - -1) = 1 by norm_num, zero_smul, zero_add, one_smul]
    calc
      G (F (ι (Q_std 1) v)) = G (F (ι (Q_std 1) (v 0 • ![1]))) := by rw [← hv]
      _ = v 0 • G (F e) := by dsimp only [e]; rw [map_smul, map_smul, map_smul]
      _ = v 0 • e := by rw [hGe]
      _ = ι (Q_std 1) (v 0 • ![1]) := by dsimp only [e]; rw [map_smul]
      _ = ι (Q_std 1) v := by rw [← hv]
  AlgEquiv.ofAlgHom F G hFG hGF

noncomputable def cliffordQ1 :
    CliffordAlgebra (Q_std 1) ≃ₐ[ℂ] Matrix (Fin 1) (Fin 1) ℂ × Matrix (Fin 1) (Fin 1) ℂ :=
  cliffordQ1Prod.trans (AlgEquiv.prodCongr algEquivCMatrix1 algEquivCMatrix1)

noncomputable def isometryProd2 (n : ℕ) :
    (Q_std (n + 2)).IsometryEquiv ((Q_std n).prod (Q_std 2)) where
  toFun v := (fun i => v (finSumFinEquiv (Sum.inl i)), fun j => v (finSumFinEquiv (Sum.inr j)))
  invFun uw k := Sum.elim uw.1 uw.2 (finSumFinEquiv.symm k)
  left_inv v := by
    ext k
    cases h : finSumFinEquiv.symm k with
    | inl i =>
      have hk : k = finSumFinEquiv (Sum.inl i) := by rw [← h, Equiv.apply_symm_apply]
      simp [hk]
    | inr j =>
      have hk : k = finSumFinEquiv (Sum.inr j) := by rw [← h, Equiv.apply_symm_apply]
      simp [hk]
  right_inv uw := by ext <;> simp
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl
  map_app' v := by
    simp only [QuadraticMap.prod_apply, Q_std_apply]
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]

private noncomputable def step2PhiLin (n : ℕ) :
    (Fin n → ℂ) × (Fin 2 → ℂ) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) (CliffordAlgebra (Q_std n)) where
  toFun uw :=
    !![algebraMap ℂ _ (uw.2 0), algebraMap ℂ _ (uw.2 1) - Complex.I • ι (Q_std n) uw.1;
       algebraMap ℂ _ (uw.2 1) + Complex.I • ι (Q_std n) uw.1, -algebraMap ℂ _ (uw.2 0)]
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [map_add, smul_add] <;> abel
  map_smul' k x := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [map_mul, map_smul, smul_comm Complex.I k, ← Algebra.smul_def, smul_sub, smul_add,
        smul_neg]

private noncomputable def step2Phi (n : ℕ) :
    CliffordAlgebra ((Q_std n).prod (Q_std 2)) →ₐ[ℂ]
      Matrix (Fin 2) (Fin 2) (CliffordAlgebra (Q_std n)) :=
  CliffordAlgebra.lift ((Q_std n).prod (Q_std 2)) ⟨step2PhiLin n, fun ⟨u, w⟩ => by
    let A := CliffordAlgebra (Q_std n)
    have hc2 : (Complex.I • ι (Q_std n) u) * (Complex.I • ι (Q_std n) u) =
        -algebraMap ℂ A (Q_std n u) := by
      rw [smul_mul_smul_comm, Complex.I_mul_I, ι_sq_scalar, neg_one_smul]
    have hbc : algebraMap ℂ A (w 1) * (Complex.I • ι (Q_std n) u) =
        (Complex.I • ι (Q_std n) u) * algebraMap ℂ A (w 1) := Algebra.commutes _ _
    have hdiag :
        algebraMap ℂ A (w 0) * algebraMap ℂ A (w 0) +
          (algebraMap ℂ A (w 1) - Complex.I • ι (Q_std n) u) *
            (algebraMap ℂ A (w 1) + Complex.I • ι (Q_std n) u) =
          algebraMap ℂ A (Q_std n u + (w 0 * w 0 + w 1 * w 1)) := by
      rw [sub_mul, mul_add, mul_add, hbc,
        show algebraMap ℂ A (w 1) * algebraMap ℂ A (w 1) +
            (Complex.I • ι (Q_std n) u) * algebraMap ℂ A (w 1) -
            ((Complex.I • ι (Q_std n) u) * algebraMap ℂ A (w 1) +
              (Complex.I • ι (Q_std n) u) * (Complex.I • ι (Q_std n) u)) =
            algebraMap ℂ A (w 1) * algebraMap ℂ A (w 1) -
              (Complex.I • ι (Q_std n) u) * (Complex.I • ι (Q_std n) u) by abel,
        hc2, sub_neg_eq_add]
      simp only [← map_mul, ← map_add]
      congr 1
      ring
    have hdiag2 :
        (algebraMap ℂ A (w 1) + Complex.I • ι (Q_std n) u) *
            (algebraMap ℂ A (w 1) - Complex.I • ι (Q_std n) u) +
          (-algebraMap ℂ A (w 0)) * (-algebraMap ℂ A (w 0)) =
          algebraMap ℂ A (Q_std n u + (w 0 * w 0 + w 1 * w 1)) := by
      rw [add_mul, mul_sub, mul_sub, hbc, neg_mul_neg, add_comm]
      rw [show algebraMap ℂ A (w 0) * algebraMap ℂ A (w 0) +
            (algebraMap ℂ A (w 1) * algebraMap ℂ A (w 1) -
              (Complex.I • ι (Q_std n) u) * algebraMap ℂ A (w 1) +
              ((Complex.I • ι (Q_std n) u) * algebraMap ℂ A (w 1) -
                (Complex.I • ι (Q_std n) u) * (Complex.I • ι (Q_std n) u))) =
            algebraMap ℂ A (w 0) * algebraMap ℂ A (w 0) +
              (algebraMap ℂ A (w 1) * algebraMap ℂ A (w 1) -
                (Complex.I • ι (Q_std n) u) * (Complex.I • ι (Q_std n) u)) by abel,
        hc2, sub_neg_eq_add]
      simp only [← map_mul, ← map_add]
      congr 1
      ring
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, step2PhiLin, Matrix.algebraMap_matrix_apply,
        QuadraticMap.prod_apply, Q_std_apply 2]
    · conv_rhs => rw [← map_mul, ← map_mul, ← map_add, ← map_add]
      exact hdiag
    · rw [Algebra.commutes (w 0), add_neg_cancel]
    · rw [Algebra.commutes (w 0), add_neg_cancel]
    · conv_rhs => rw [← map_mul, ← map_mul, ← map_add, ← map_add]
      conv_lhs => rhs; rw [← neg_mul_neg]
      exact hdiag2⟩

private noncomputable def step2E0 (n : ℕ) : CliffordAlgebra ((Q_std n).prod (Q_std 2)) :=
  ι ((Q_std n).prod (Q_std 2)) (0, ![1, 0])

private noncomputable def step2E1 (n : ℕ) : CliffordAlgebra ((Q_std n).prod (Q_std 2)) :=
  ι ((Q_std n).prod (Q_std 2)) (0, ![0, 1])

private lemma step2E0_sq (n : ℕ) : step2E0 n * step2E0 n = 1 := by
  dsimp only [step2E0]
  rw [ι_sq_scalar, QuadraticMap.prod_apply, map_zero, zero_add, Q_std_apply, Fin.sum_univ_two]
  simp

private lemma step2E1_sq (n : ℕ) : step2E1 n * step2E1 n = 1 := by
  dsimp only [step2E1]
  rw [ι_sq_scalar, QuadraticMap.prod_apply, map_zero, zero_add, Q_std_apply, Fin.sum_univ_two]
  simp

private lemma step2E01_add (n : ℕ) : step2E0 n * step2E1 n + step2E1 n * step2E0 n = 0 := by
  have hsum : (step2E0 n + step2E1 n) * (step2E0 n + step2E1 n) = 2 := by
    have hvec : step2E0 n + step2E1 n = ι ((Q_std n).prod (Q_std 2)) (0, ![1, 1]) := by
      dsimp only [step2E0, step2E1]
      rw [← map_add]
      congr 1
      apply Prod.ext
      · simp
      · ext i; fin_cases i <;> simp
    rw [hvec, ι_sq_scalar, QuadraticMap.prod_apply, map_zero, zero_add, Q_std_apply,
      Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, map_add, map_one]
    exact one_add_one_eq_two
  rw [add_mul, mul_add, mul_add, step2E0_sq, step2E1_sq] at hsum
  have h2 : (2 : CliffordAlgebra ((Q_std n).prod (Q_std 2))) +
      (step2E0 n * step2E1 n + step2E1 n * step2E0 n) =
      1 + step2E0 n * step2E1 n + (step2E1 n * step2E0 n + 1) := by
    rw [← one_add_one_eq_two (R := CliffordAlgebra ((Q_std n).prod (Q_std 2)))]
    abel
  exact add_left_cancel ((h2.trans hsum).trans (add_zero 2).symm)

private lemma step2E01 (n : ℕ) : step2E0 n * step2E1 n = -(step2E1 n * step2E0 n) :=
  eq_neg_of_add_eq_zero_left (step2E01_add n)

private lemma step2V_e0 (n : ℕ) (u : Fin n → ℂ) :
    ι ((Q_std n).prod (Q_std 2)) (u, 0) * step2E0 n =
      -(step2E0 n * ι ((Q_std n).prod (Q_std 2)) (u, 0)) := by
  have hsum : (ι ((Q_std n).prod (Q_std 2)) (u, 0) + step2E0 n) *
      (ι ((Q_std n).prod (Q_std 2)) (u, 0) + step2E0 n) =
      algebraMap ℂ _ (Q_std n u) + 1 := by
    have hvec : ι ((Q_std n).prod (Q_std 2)) (u, 0) + step2E0 n =
        ι ((Q_std n).prod (Q_std 2)) (u, ![1, 0]) := by
      dsimp only [step2E0]
      rw [← map_add]
      congr 1
      simp
    rw [hvec, ι_sq_scalar, QuadraticMap.prod_apply, Q_std_apply 2, Fin.sum_univ_two]
    simp [map_add]
  rw [add_mul, mul_add, mul_add, ι_sq_scalar, QuadraticMap.prod_apply, map_zero, add_zero,
    step2E0_sq] at hsum
  apply eq_neg_of_add_eq_zero_left
  have h2 : algebraMap ℂ (CliffordAlgebra ((Q_std n).prod (Q_std 2))) (Q_std n u) +
      ι ((Q_std n).prod (Q_std 2)) (u, 0) * step2E0 n +
      (step2E0 n * ι ((Q_std n).prod (Q_std 2)) (u, 0) + 1) =
      (algebraMap ℂ _ (Q_std n u) + 1) +
        (ι ((Q_std n).prod (Q_std 2)) (u, 0) * step2E0 n +
          step2E0 n * ι ((Q_std n).prod (Q_std 2)) (u, 0)) := by abel
  rw [h2] at hsum
  exact add_left_cancel (hsum.trans (add_zero _).symm)

private lemma step2V_e1 (n : ℕ) (u : Fin n → ℂ) :
    ι ((Q_std n).prod (Q_std 2)) (u, 0) * step2E1 n =
      -(step2E1 n * ι ((Q_std n).prod (Q_std 2)) (u, 0)) := by
  have hsum : (ι ((Q_std n).prod (Q_std 2)) (u, 0) + step2E1 n) *
      (ι ((Q_std n).prod (Q_std 2)) (u, 0) + step2E1 n) =
      algebraMap ℂ _ (Q_std n u) + 1 := by
    have hvec : ι ((Q_std n).prod (Q_std 2)) (u, 0) + step2E1 n =
        ι ((Q_std n).prod (Q_std 2)) (u, ![0, 1]) := by
      dsimp only [step2E1]
      rw [← map_add]
      congr 1
      simp
    rw [hvec, ι_sq_scalar, QuadraticMap.prod_apply, Q_std_apply 2, Fin.sum_univ_two]
    simp [map_add]
  rw [add_mul, mul_add, mul_add, ι_sq_scalar, QuadraticMap.prod_apply, map_zero, add_zero,
    step2E1_sq] at hsum
  apply eq_neg_of_add_eq_zero_left
  have h2 : algebraMap ℂ (CliffordAlgebra ((Q_std n).prod (Q_std 2))) (Q_std n u) +
      ι ((Q_std n).prod (Q_std 2)) (u, 0) * step2E1 n +
      (step2E1 n * ι ((Q_std n).prod (Q_std 2)) (u, 0) + 1) =
      (algebraMap ℂ _ (Q_std n u) + 1) +
        (ι ((Q_std n).prod (Q_std 2)) (u, 0) * step2E1 n +
          step2E1 n * ι ((Q_std n).prod (Q_std 2)) (u, 0)) := by abel
  rw [h2] at hsum
  exact add_left_cancel (hsum.trans (add_zero _).symm)

private noncomputable def step2J (n : ℕ) : CliffordAlgebra ((Q_std n).prod (Q_std 2)) :=
  Complex.I • (step2E1 n * step2E0 n)

private lemma step2J_sq (n : ℕ) : step2J n * step2J n = 1 := by
  dsimp only [step2J]
  rw [smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul]
  have hprod : (step2E1 n * step2E0 n) * (step2E1 n * step2E0 n) = -1 := by
    calc
      (step2E1 n * step2E0 n) * (step2E1 n * step2E0 n)
          = step2E1 n * (step2E0 n * step2E1 n) * step2E0 n := by simp only [mul_assoc]
      _ = step2E1 n * (-(step2E1 n * step2E0 n)) * step2E0 n := by rw [step2E01]
      _ = -(step2E1 n * step2E1 n * (step2E0 n * step2E0 n)) := by
        simp only [neg_mul, mul_neg, mul_assoc]
      _ = -1 := by rw [step2E1_sq, step2E0_sq, mul_one]
  rw [hprod, neg_neg]

private lemma step2J_e0 (n : ℕ) : step2J n * step2E0 n = -(step2E0 n * step2J n) := by
  dsimp only [step2J]
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_neg, mul_assoc, step2E0_sq, mul_one,
    ← mul_assoc, step2E01, neg_mul, neg_neg, mul_assoc, step2E0_sq, mul_one]

private lemma step2J_e1 (n : ℕ) : step2J n * step2E1 n = -(step2E1 n * step2J n) := by
  dsimp only [step2J]
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_neg, mul_assoc, step2E01, mul_neg,
    ← mul_assoc, step2E1_sq, one_mul]

private lemma step2J_v (n : ℕ) (u : Fin n → ℂ) :
    step2J n * ι ((Q_std n).prod (Q_std 2)) (u, 0) =
      ι ((Q_std n).prod (Q_std 2)) (u, 0) * step2J n := by
  have he0_v : step2E0 n * ι ((Q_std n).prod (Q_std 2)) (u, 0) =
      -(ι ((Q_std n).prod (Q_std 2)) (u, 0) * step2E0 n) :=
    (neg_eq_iff_eq_neg.mpr (step2V_e0 n u)).symm
  have he1_v : step2E1 n * ι ((Q_std n).prod (Q_std 2)) (u, 0) =
      -(ι ((Q_std n).prod (Q_std 2)) (u, 0) * step2E1 n) :=
    (neg_eq_iff_eq_neg.mpr (step2V_e1 n u)).symm
  dsimp only [step2J]
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_assoc, he0_v, mul_neg,
    ← mul_assoc, he1_v, neg_mul, neg_neg, mul_assoc]

private noncomputable def step2TauLin (n : ℕ) :
    (Fin n → ℂ) →ₗ[ℂ] CliffordAlgebra ((Q_std n).prod (Q_std 2)) where
  toFun u := step2J n * ι ((Q_std n).prod (Q_std 2)) (u, 0)
  map_add' u v := by
    rw [show (u + v, (0 : Fin 2 → ℂ)) = (u, 0) + (v, 0) by simp, map_add, mul_add]
  map_smul' k u := by
    rw [show (k • u, (0 : Fin 2 → ℂ)) = k • (u, 0) by simp, map_smul, Algebra.mul_smul_comm]
    rfl

private noncomputable def step2Tau (n : ℕ) :
    CliffordAlgebra (Q_std n) →ₐ[ℂ] CliffordAlgebra ((Q_std n).prod (Q_std 2)) :=
  CliffordAlgebra.lift (Q_std n)
    ⟨step2TauLin n, fun u => by
      dsimp only [step2TauLin, LinearMap.coe_mk, AddHom.coe_mk]
      calc
        step2J n * ι ((Q_std n).prod (Q_std 2)) (u, 0) *
            (step2J n * ι ((Q_std n).prod (Q_std 2)) (u, 0))
            = step2J n * (ι ((Q_std n).prod (Q_std 2)) (u, 0) * step2J n) *
                ι ((Q_std n).prod (Q_std 2)) (u, 0) := by simp only [mul_assoc]
        _ = step2J n * (step2J n * ι ((Q_std n).prod (Q_std 2)) (u, 0)) *
              ι ((Q_std n).prod (Q_std 2)) (u, 0) := by rw [← step2J_v n u]
        _ = (step2J n * step2J n) *
              (ι ((Q_std n).prod (Q_std 2)) (u, 0) * ι ((Q_std n).prod (Q_std 2)) (u, 0)) := by
          simp only [mul_assoc]
        _ = algebraMap ℂ _ (Q_std n u) := by
          rw [step2J_sq, one_mul, ι_sq_scalar]
          simp [QuadraticMap.prod_apply]⟩

private lemma step2Tau_e0 (n : ℕ) (a : CliffordAlgebra (Q_std n)) :
    step2Tau n a * step2E0 n = step2E0 n * step2Tau n a := by
  induction a using CliffordAlgebra.induction with
  | algebraMap k => rw [AlgHom.commutes, Algebra.commutes]
  | ι u =>
    dsimp only [step2Tau]
    rw [lift_ι_apply]
    change (step2J n * ι ((Q_std n).prod (Q_std 2)) (u, 0)) * step2E0 n =
      step2E0 n * (step2J n * ι ((Q_std n).prod (Q_std 2)) (u, 0))
    rw [mul_assoc, step2V_e0, mul_neg, ← mul_assoc, step2J_e0, neg_mul, neg_neg, mul_assoc]
  | mul x y hx hy => rw [map_mul, mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
  | add x y hx hy => rw [map_add, add_mul, mul_add, hx, hy]

private lemma step2Tau_e1 (n : ℕ) (a : CliffordAlgebra (Q_std n)) :
    step2Tau n a * step2E1 n = step2E1 n * step2Tau n a := by
  induction a using CliffordAlgebra.induction with
  | algebraMap k => rw [AlgHom.commutes, Algebra.commutes]
  | ι u =>
    dsimp only [step2Tau]
    rw [lift_ι_apply]
    change (step2J n * ι ((Q_std n).prod (Q_std 2)) (u, 0)) * step2E1 n =
      step2E1 n * (step2J n * ι ((Q_std n).prod (Q_std 2)) (u, 0))
    rw [mul_assoc, step2V_e1, mul_neg, ← mul_assoc, step2J_e1, neg_mul, neg_neg, mul_assoc]
  | mul x y hx hy => rw [map_mul, mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
  | add x y hx hy => rw [map_add, add_mul, mul_add, hx, hy]

private noncomputable def step2P (n : ℕ) : CliffordAlgebra ((Q_std n).prod (Q_std 2)) :=
  (2⁻¹ : ℂ) • (1 + step2E0 n)

private noncomputable def step2M (n : ℕ) : CliffordAlgebra ((Q_std n).prod (Q_std 2)) :=
  (2⁻¹ : ℂ) • (1 - step2E0 n)

private lemma step2P_sq (n : ℕ) : step2P n * step2P n = step2P n := by
  have hp2 : (1 + step2E0 n) * (1 + step2E0 n) = (2 : ℂ) • (1 + step2E0 n) := by
    simp only [add_mul, mul_add, one_mul, mul_one, step2E0_sq, two_smul ℂ]
    abel
  dsimp only [step2P]
  rw [smul_mul_smul_comm, hp2, smul_smul, show (2⁻¹ : ℂ) * 2⁻¹ * 2 = 2⁻¹ by norm_num]

private lemma step2M_sq (n : ℕ) : step2M n * step2M n = step2M n := by
  have hm2 : (1 - step2E0 n) * (1 - step2E0 n) = (2 : ℂ) • (1 - step2E0 n) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, step2E0_sq, two_smul ℂ]
    abel
  dsimp only [step2M]
  rw [smul_mul_smul_comm, hm2, smul_smul, show (2⁻¹ : ℂ) * 2⁻¹ * 2 = 2⁻¹ by norm_num]

private lemma step2P_mul_M (n : ℕ) : step2P n * step2M n = 0 := by
  have hpm : (1 + step2E0 n) * (1 - step2E0 n) = 0 := by
    simp only [add_mul, mul_sub, one_mul, mul_one, step2E0_sq]
    abel
  dsimp only [step2P, step2M]
  rw [smul_mul_smul_comm, hpm, smul_zero]

private lemma step2M_mul_P (n : ℕ) : step2M n * step2P n = 0 := by
  have hmp : (1 - step2E0 n) * (1 + step2E0 n) = 0 := by
    simp only [sub_mul, mul_add, one_mul, mul_one, step2E0_sq]
    abel
  dsimp only [step2P, step2M]
  rw [smul_mul_smul_comm, hmp, smul_zero]

private lemma step2E1_mul_P (n : ℕ) : step2E1 n * step2P n = step2M n * step2E1 n := by
  dsimp only [step2P, step2M]
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  congr 1
  rw [mul_add, sub_mul, one_mul, mul_one, step2E01]
  abel

private lemma step2E1_mul_M (n : ℕ) : step2E1 n * step2M n = step2P n * step2E1 n := by
  dsimp only [step2P, step2M]
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  congr 1
  rw [mul_sub, add_mul, one_mul, mul_one, step2E01]
  abel

private noncomputable def step2Unit (n : ℕ) (i j : Fin 2) :
    CliffordAlgebra ((Q_std n).prod (Q_std 2)) :=
  match i, j with
  | 0, 0 => step2P n
  | 0, 1 => step2P n * step2E1 n
  | 1, 0 => step2M n * step2E1 n
  | 1, 1 => step2M n

private lemma step2Unit_mul (n : ℕ) (i j k l : Fin 2) :
    step2Unit n i j * step2Unit n k l = if j = k then step2Unit n i l else 0 := by
  have hPe1P : (step2P n * step2E1 n) * step2P n = 0 := by
    rw [mul_assoc, step2E1_mul_P, ← mul_assoc, step2P_mul_M, zero_mul]
  have hPe1M : (step2P n * step2E1 n) * step2M n = step2P n * step2E1 n := by
    rw [mul_assoc, step2E1_mul_M, ← mul_assoc, step2P_sq]
  have hMe1P : (step2M n * step2E1 n) * step2P n = step2M n * step2E1 n := by
    rw [mul_assoc, step2E1_mul_P, ← mul_assoc, step2M_sq]
  have hMe1M : (step2M n * step2E1 n) * step2M n = 0 := by
    rw [mul_assoc, step2E1_mul_M, ← mul_assoc, step2M_mul_P, zero_mul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    dsimp [step2Unit]
  · exact step2P_sq n
  · rw [← mul_assoc, step2P_sq]
  · rw [← mul_assoc, step2P_mul_M, zero_mul]
  · exact step2P_mul_M n
  · exact hPe1P
  · rw [← mul_assoc, hPe1P, zero_mul]
  · rw [← mul_assoc, hPe1M, mul_assoc, step2E1_sq, mul_one]
  · exact hPe1M
  · exact hMe1P
  · rw [← mul_assoc, hMe1P, mul_assoc, step2E1_sq, mul_one]
  · rw [← mul_assoc, hMe1M, zero_mul]
  · exact hMe1M
  · exact step2M_mul_P n
  · rw [← mul_assoc, step2M_mul_P, zero_mul]
  · rw [← mul_assoc, step2M_sq]
  · exact step2M_sq n

private lemma step2Unit_comm (n : ℕ) (a : CliffordAlgebra (Q_std n)) (i j : Fin 2) :
    step2Tau n a * step2Unit n i j = step2Unit n i j * step2Tau n a := by
  have hP : step2Tau n a * step2P n = step2P n * step2Tau n a := by
    dsimp only [step2P]
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_add, add_mul, mul_one, one_mul,
      step2Tau_e0]
  have hM : step2Tau n a * step2M n = step2M n * step2Tau n a := by
    dsimp only [step2M]
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_sub, sub_mul, mul_one, one_mul,
      step2Tau_e0]
  fin_cases i <;> fin_cases j <;> dsimp [step2Unit]
  · exact hP
  · rw [← mul_assoc, hP, mul_assoc, step2Tau_e1, ← mul_assoc]
  · rw [← mul_assoc, hM, mul_assoc, step2Tau_e1, ← mul_assoc]
  · exact hM

private lemma step2Unit_one (n : ℕ) : step2Unit n 0 0 + step2Unit n 1 1 = 1 := by
  dsimp only [step2Unit, step2P, step2M]
  rw [← smul_add,
    show (1 + step2E0 n) + (1 - step2E0 n) =
        (2 : ℂ) • (1 : CliffordAlgebra ((Q_std n).prod (Q_std 2))) by
      rw [two_smul ℂ]; abel,
    smul_smul, show (2⁻¹ : ℂ) * 2 = 1 by norm_num, one_smul]

private noncomputable def step2Psi (n : ℕ) :
    Matrix (Fin 2) (Fin 2) (CliffordAlgebra (Q_std n)) →ₐ[ℂ]
      CliffordAlgebra ((Q_std n).prod (Q_std 2)) where
  toFun M := ∑ i : Fin 2, ∑ j : Fin 2, step2Tau n (M i j) * step2Unit n i j
  map_one' := by simp [Matrix.one_apply, Fin.sum_univ_two, step2Unit_one]
  map_mul' M N := by
    have hterm : ∀ i j k l : Fin 2,
        (step2Tau n (M i j) * step2Unit n i j) * (step2Tau n (N k l) * step2Unit n k l) =
          if j = k then step2Tau n (M i j * N k l) * step2Unit n i l else 0 := fun i j k l => by
      rw [mul_assoc (step2Tau n (M i j)), ← mul_assoc (step2Unit n i j), ← step2Unit_comm,
        mul_assoc (step2Tau n (N k l)), ← mul_assoc (step2Tau n (M i j)), ← map_mul, step2Unit_mul]
      split_ifs with h
      · rfl
      · simp
    have hsum_ite : ∀ (p : Prop) [Decidable p] (g : Fin 2 → CliffordAlgebra ((Q_std n).prod (Q_std 2))),
        (∑ l : Fin 2, if p then g l else 0) = if p then ∑ l : Fin 2, g l else 0 := fun p _ g => by
      split_ifs <;> simp
    have hpick : ∀ (j : Fin 2) (g : Fin 2 → CliffordAlgebra ((Q_std n).prod (Q_std 2))),
        g j = ∑ k : Fin 2, if j = k then g k else 0 := fun j g => by simp
    calc
      ∑ i : Fin 2, ∑ j : Fin 2, step2Tau n ((M * N) i j) * step2Unit n i j
          = ∑ i : Fin 2, ∑ l : Fin 2, ∑ j : Fin 2,
              step2Tau n (M i j * N j l) * step2Unit n i l := by
            refine Finset.sum_congr rfl fun i _ => ?_
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
      _ = ∑ i : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2,
            step2Tau n (M i j * N j l) * step2Unit n i l := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact Finset.sum_comm
      _ = ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
            (step2Tau n (M i j) * step2Unit n i j) * (step2Tau n (N k l) * step2Unit n k l) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hpick j (fun k => ∑ l : Fin 2, step2Tau n (M i j * N k l) * step2Unit n i l)]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← hsum_ite]
          refine Finset.sum_congr rfl fun l _ => ?_
          exact (hterm i j k l).symm
      _ = (∑ i : Fin 2, ∑ j : Fin 2, step2Tau n (M i j) * step2Unit n i j) *
            (∑ k : Fin 2, ∑ l : Fin 2, step2Tau n (N k l) * step2Unit n k l) := by
          simp_rw [← Finset.mul_sum]
          simp_rw [← Finset.sum_mul]
  map_zero' := by simp
  map_add' _ _ := by simp only [Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  commutes' z := by
    simp only [Matrix.algebraMap_matrix_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, map_zero, zero_mul, add_zero, zero_add, AlgHom.commutes]
    rw [← mul_add, step2Unit_one, mul_one]

private lemma step2Psi_apply (n : ℕ) (M : Matrix (Fin 2) (Fin 2) (CliffordAlgebra (Q_std n))) :
    step2Psi n M = ∑ i : Fin 2, ∑ j : Fin 2, step2Tau n (M i j) * step2Unit n i j :=
  rfl

noncomputable def cliffordStep2 (n : ℕ) :
    CliffordAlgebra ((Q_std n).prod (Q_std 2)) ≃ₐ[ℂ]
      Matrix (Fin 2) (Fin 2) (CliffordAlgebra (Q_std n)) := by
  have hΦe0 : step2Phi n (step2E0 n) = !![1, 0; 0, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [step2Phi, step2E0, step2PhiLin]
  have hΦe1 : step2Phi n (step2E1 n) = !![0, 1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [step2Phi, step2E1, step2PhiLin]
  have hΦJ : step2Phi n (step2J n) = !![0, -(Complex.I • 1); Complex.I • 1, 0] := by
    dsimp only [step2J]
    rw [map_smul, map_mul, hΦe1, hΦe0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hΦτ : ∀ a : CliffordAlgebra (Q_std n),
      step2Phi n (step2Tau n a) = Matrix.scalar (Fin 2) a := by
    intro a
    induction a using CliffordAlgebra.induction with
    | algebraMap k =>
      rw [AlgHom.commutes]
      ext i j
      simp [Matrix.algebraMap_matrix_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
    | ι u =>
      dsimp only [step2Tau]
      rw [lift_ι_apply]
      change step2Phi n (step2J n * ι ((Q_std n).prod (Q_std 2)) (u, 0)) = _
      rw [map_mul, hΦJ]
      have hΦu : step2Phi n (ι ((Q_std n).prod (Q_std 2)) (u, 0)) =
          !![0, -(Complex.I • ι (Q_std n) u); Complex.I • ι (Q_std n) u, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [step2Phi, step2PhiLin]
      rw [hΦu]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, smul_smul]
    | mul x y hx hy => rw [map_mul, map_mul, hx, hy, ← map_mul (Matrix.scalar (Fin 2))]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add (Matrix.scalar (Fin 2))]
  have hΦE : ∀ i j : Fin 2, step2Phi n (step2Unit n i j) = Matrix.single i j 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp [step2Unit, step2P, step2M]
    · simp only [map_smul, map_add, map_one, hΦe0]
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [Matrix.single, smul_add, ← add_smul]
      rw [show (2⁻¹ : ℂ) + 2⁻¹ = 1 by norm_num, one_smul]
    · simp only [map_mul, map_smul, map_add, map_one, hΦe0, hΦe1]
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [Matrix.single, Matrix.mul_apply, Fin.sum_univ_two, smul_add, ← add_smul]
      rw [show (2⁻¹ : ℂ) + 2⁻¹ = 1 by norm_num, one_smul]
    · simp only [map_mul, map_smul, map_sub, map_one, hΦe0, hΦe1]
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [Matrix.single, Matrix.mul_apply, Fin.sum_univ_two, smul_sub, ← add_smul]
      rw [show (2⁻¹ : ℂ) + 2⁻¹ = 1 by norm_num, one_smul]
    · simp only [map_smul, map_sub, map_one, hΦe0]
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [Matrix.single, ← add_smul]
      rw [show (2⁻¹ : ℂ) + 2⁻¹ = 1 by norm_num, one_smul]
  have hΦΨ : (step2Phi n).comp (step2Psi n) = AlgHom.id ℂ _ := by
    ext1 M
    rw [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, step2Psi_apply, map_sum]
    simp only [Fin.sum_univ_two, map_add, map_mul, hΦτ, hΦE]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.scalar_apply, Matrix.single]
  have hΨΦ : (step2Psi n).comp (step2Phi n) = AlgHom.id ℂ _ := by
    apply CliffordAlgebra.hom_ext
    apply LinearMap.ext
    rintro ⟨u, w⟩
    have huw : (u, w) = (u, 0) + w 0 • (0, ![1, 0]) + w 1 • (0, ![0, 1]) := by
      apply Prod.ext
      · simp
      · ext i; fin_cases i <;> simp
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      AlgHom.coe_comp, AlgHom.id_apply]
    conv_lhs => rw [huw, map_add, map_add, map_smul, map_smul, map_add, map_add, map_smul,
      map_smul, map_add, map_add, map_smul, map_smul]
    conv_rhs => rw [huw, map_add, map_add, map_smul, map_smul]
    congr 1
    · congr 1
      · have hΦu : step2Phi n (ι ((Q_std n).prod (Q_std 2)) (u, 0)) =
            !![0, -(Complex.I • ι (Q_std n) u); Complex.I • ι (Q_std n) u, 0] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [step2Phi, step2PhiLin]
        rw [hΦu, step2Psi_apply]
        simp only [Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, map_zero, zero_mul, zero_add, add_zero,
          map_neg, map_smul, neg_mul]
        have hτu : step2Tau n (ι (Q_std n) u) =
            step2J n * ι ((Q_std n).prod (Q_std 2)) (u, 0) := by
          dsimp only [step2Tau]
          rw [lift_ι_apply]
          rfl
        rw [hτu]
        have hE_diff : step2Unit n 1 0 - step2Unit n 0 1 = -(step2E0 n * step2E1 n) := by
          dsimp only [step2Unit, step2P, step2M]
          rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, ← smul_sub, sub_mul, add_mul,
            one_mul]
          have hsub : (step2E1 n - step2E0 n * step2E1 n) -
              (step2E1 n + step2E0 n * step2E1 n) =
              (2 : ℂ) • (-(step2E0 n * step2E1 n)) := by
            rw [two_smul ℂ]; abel
          rw [hsub, smul_smul, show (2⁻¹ : ℂ) * 2 = 1 by norm_num, one_smul]
        rw [add_comm, ← sub_eq_add_neg, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
          ← smul_sub, ← mul_sub, hE_diff, mul_neg, smul_neg, step2J_v]
        dsimp only [step2J]
        rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, Complex.I_mul_I,
          neg_one_smul, neg_neg, mul_assoc, mul_assoc (step2E1 n) (step2E0 n),
          ← mul_assoc (step2E0 n) (step2E0 n), step2E0_sq, one_mul, step2E1_sq, mul_one]
      · change w 0 • step2Psi n (step2Phi n (step2E0 n)) = w 0 • step2E0 n
        congr 1
        rw [hΦe0, step2Psi_apply]
        simp only [Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, map_one, one_mul, map_zero, zero_mul,
          add_zero, map_neg, neg_mul, zero_add]
        dsimp only [step2Unit, step2P, step2M]
        rw [← sub_eq_add_neg, ← smul_sub,
          show (1 + step2E0 n) - (1 - step2E0 n) = (2 : ℂ) • step2E0 n by
            rw [two_smul ℂ]; abel,
          smul_smul, show (2⁻¹ : ℂ) * 2 = 1 by norm_num, one_smul]
    · change w 1 • step2Psi n (step2Phi n (step2E1 n)) = w 1 • step2E1 n
      congr 1
      rw [hΦe1, step2Psi_apply]
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, map_zero, zero_mul, zero_add, map_one,
        one_mul, add_zero]
      dsimp only [step2Unit, step2P, step2M]
      rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, ← smul_add, add_mul, sub_mul, one_mul,
        show (step2E1 n + step2E0 n * step2E1 n) + (step2E1 n - step2E0 n * step2E1 n) =
            (2 : ℂ) • step2E1 n by rw [two_smul ℂ]; abel,
        smul_smul, show (2⁻¹ : ℂ) * 2 = 1 by norm_num, one_smul]
  exact AlgEquiv.ofAlgHom (step2Phi n) (step2Psi n) hΦΨ hΨΦ

noncomputable def matrixTwoPow {R : Type*} [Ring R] [Algebra ℂ R] (m : ℕ) :
    Matrix (Fin 2) (Fin 2) (Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R) ≃ₐ[ℂ]
      Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) R :=
  let e1 : Matrix (Fin 2) (Fin 2) (Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R) ≃ₐ[ℂ]
      Matrix (Fin 2 × Fin (2 ^ m)) (Fin 2 × Fin (2 ^ m)) R :=
    Matrix.compAlgEquiv (Fin 2) (Fin (2 ^ m)) R ℂ
  let eIdx : Fin 2 × Fin (2 ^ m) ≃ Fin (2 ^ (m + 1)) :=
    finProdFinEquiv.trans (Equiv.cast (by rw [Nat.pow_succ']))
  e1.trans (Matrix.reindexAlgEquiv ℂ R eIdx)

noncomputable def matrixCongrAlg {A B k : Type*} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    [Fintype k] [DecidableEq k] (e : A ≃ₐ[ℂ] B) :
    Matrix k k A ≃ₐ[ℂ] Matrix k k B where
  toFun M := M.map e
  invFun N := N.map e.symm
  left_inv M := by ext i j; simp
  right_inv N := by ext i j; simp
  map_mul' M N := by ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
  map_add' M N := by ext i j; simp
  commutes' z := by
    ext i j
    simp only [Matrix.map_apply, Matrix.algebraMap_matrix_apply]
    split_ifs <;> simp [AlgEquiv.commutes]

noncomputable def matrixProdAlg {A B k : Type*} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    [Fintype k] [DecidableEq k] :
    Matrix k k (A × B) ≃ₐ[ℂ] (Matrix k k A × Matrix k k B) where
  toFun M := (M.map Prod.fst, M.map Prod.snd)
  invFun MN := Matrix.of fun i j => (MN.1 i j, MN.2 i j)
  left_inv _ := by ext i j <;> rfl
  right_inv _ := by ext i j <;> rfl
  map_mul' M N := by
    ext i j
    · simp only [Matrix.map_apply, Matrix.mul_apply]
      exact map_sum (AddMonoidHom.fst A B) _ _
    · simp only [Matrix.map_apply, Matrix.mul_apply]
      exact map_sum (AddMonoidHom.snd A B) _ _
  map_add' _ _ := by ext i j <;> rfl
  commutes' z := by
    ext i j
    · change ((algebraMap ℂ (Matrix k k (A × B)) z) i j).1 = (algebraMap ℂ (Matrix k k A) z) i j
      simp [Matrix.algebraMap_matrix_apply]
      split_ifs <;> rfl
    · change ((algebraMap ℂ (Matrix k k (A × B)) z) i j).2 = (algebraMap ℂ (Matrix k k B) z) i j
      simp [Matrix.algebraMap_matrix_apply]
      split_ifs <;> rfl

lemma clifford_even_dim : ∀ m : ℕ,
    Nonempty (CliffordAlgebra (Q_std (2 * m)) ≃ₐ[ℂ] Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
  | 0 => ⟨cliffordQ0⟩
  | m + 1 => by
    obtain ⟨ih⟩ := clifford_even_dim m
    have eProd : CliffordAlgebra (Q_std (2 * (m + 1))) ≃ₐ[ℂ]
        Matrix (Fin 2) (Fin 2) (CliffordAlgebra (Q_std (2 * m))) :=
      (equivOfIsometry (isometryProd2 (2 * m))).trans (cliffordStep2 (2 * m))
    exact ⟨eProd.trans ((matrixCongrAlg ih).trans (matrixTwoPow m))⟩

private noncomputable def algEquivCMatrix1_gen :
    (ℂ × ℂ) ≃ₐ[ℂ] Matrix (Fin 1) (Fin 1) (ℂ × ℂ) where
  toFun z := Matrix.of fun _ _ => z
  invFun M := M 0 0
  left_inv _ := rfl
  right_inv M := by ext i j <;> fin_cases i <;> fin_cases j <;> rfl
  map_mul' _ _ := by ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  map_add' _ _ := by ext i j <;> simp
  commutes' _ := by ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal]

lemma clifford_odd_dim : ∀ m : ℕ,
    Nonempty (CliffordAlgebra (Q_std (2 * m + 1)) ≃ₐ[ℂ] Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) (ℂ × ℂ))
  | 0 => ⟨cliffordQ1Prod.trans algEquivCMatrix1_gen⟩
  | m + 1 => by
    obtain ⟨ih⟩ := clifford_odd_dim m
    have eProd : CliffordAlgebra (Q_std (2 * (m + 1) + 1)) ≃ₐ[ℂ]
        Matrix (Fin 2) (Fin 2) (CliffordAlgebra (Q_std (2 * m + 1))) :=
      (equivOfIsometry (isometryProd2 (2 * m + 1))).trans (cliffordStep2 (2 * m + 1))
    exact ⟨eProd.trans ((matrixCongrAlg ih).trans (matrixTwoPow m))⟩

end CliffordPeriodicity

section EvenSubalgebra

noncomputable def evenMap {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂]
    {Q₁ : QuadraticForm ℂ M₁} {Q₂ : QuadraticForm ℂ M₂} (f : Q₁ →qᵢ Q₂) :
    CliffordAlgebra.even Q₁ →ₐ[ℂ] CliffordAlgebra.even Q₂ :=
  CliffordAlgebra.even.lift Q₁
    { bilin := (CliffordAlgebra.even.ι Q₂).bilin.compl₁₂ f.toLinearMap f.toLinearMap
      contract := fun m => by
        change (CliffordAlgebra.even.ι Q₂).bilin (f m) (f m) = algebraMap ℂ _ (Q₁ m)
        rw [(CliffordAlgebra.even.ι Q₂).contract (f m), f.map_app]
      contract_mid := fun m₁ m₂ m₃ => by
        change (CliffordAlgebra.even.ι Q₂).bilin (f m₁) (f m₂) *
            (CliffordAlgebra.even.ι Q₂).bilin (f m₂) (f m₃) =
          Q₁ m₂ • (CliffordAlgebra.even.ι Q₂).bilin (f m₁) (f m₃)
        rw [(CliffordAlgebra.even.ι Q₂).contract_mid (f m₁) (f m₂) (f m₃), f.map_app] }

noncomputable def evenEquivOfIsometry {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂]
    {Q₁ : QuadraticForm ℂ M₁} {Q₂ : QuadraticForm ℂ M₂} (e : Q₁.IsometryEquiv Q₂) :
    CliffordAlgebra.even Q₁ ≃ₐ[ℂ] CliffordAlgebra.even Q₂ := by
  refine AlgEquiv.ofAlgHom (evenMap e.toIsometry) (evenMap e.symm.toIsometry) ?_ ?_
  · apply CliffordAlgebra.even.algHom_ext
    apply CliffordAlgebra.EvenHom.ext
    apply LinearMap.ext₂
    intro m₁ m₂
    simp [evenMap]
  · apply CliffordAlgebra.even.algHom_ext
    apply CliffordAlgebra.EvenHom.ext
    apply LinearMap.ext₂
    intro m₁ m₂
    simp [evenMap]

noncomputable def isometryProdNegSqStd (n : ℕ) :
    ((Q_std n).prod (-QuadraticMap.sq (R := ℂ))).IsometryEquiv (Q_std (n + 1)) where
  toFun uz := Fin.snoc uz.1 (Complex.I * uz.2)
  invFun v := (Fin.init v, -Complex.I * v (Fin.last n))
  left_inv uz := by
    ext i
    · simp [Fin.init_snoc]
    · simp only [Fin.snoc_last]
      calc
        -Complex.I * (Complex.I * uz.2) = -(Complex.I * Complex.I) * uz.2 := by ring
        _ = -(-1) * uz.2 := by rw [Complex.I_mul_I]
        _ = uz.2 := by ring
  right_inv v := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp only [Fin.snoc_last]
      calc
        Complex.I * (-Complex.I * v (Fin.last n)) = -(Complex.I * Complex.I) * v (Fin.last n) := by ring
        _ = -(-1) * v (Fin.last n) := by rw [Complex.I_mul_I]
        _ = v (Fin.last n) := by ring
    · intro j
      simp [Fin.snoc_castSucc, Fin.init]
  map_add' _ _ := by
    ext i
    refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc_castSucc, mul_add]
  map_smul' _ _ := by
    ext i
    refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc_castSucc, mul_left_comm]
  map_app' uz := by
    simp only [QuadraticMap.prod_apply, neg_apply, QuadraticMap.sq_apply,
      Q_std_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    congr 1
    calc
      Complex.I * uz.2 * (Complex.I * uz.2) = (Complex.I * Complex.I) * (uz.2 * uz.2) := by ring
      _ = -(uz.2 * uz.2) := by rw [Complex.I_mul_I]; ring

noncomputable def cliffordEvenSucc (n : ℕ) :
    CliffordAlgebra.even (Q_std (n + 1)) ≃ₐ[ℂ] CliffordAlgebra (Q_std n) :=
  (evenEquivOfIsometry (isometryProdNegSqStd n).symm).trans
    (CliffordAlgebra.equivEven (Q_std n)).symm

noncomputable def cliffordEvenQ0 : CliffordAlgebra.even (Q_std 0) ≃ₐ[ℂ] ℂ :=
  let F : CliffordAlgebra.even (Q_std 0) →ₐ[ℂ] ℂ :=
    CliffordAlgebra.even.lift (Q_std 0)
      { bilin := 0
        contract := fun v => by rw [Subsingleton.elim v 0]; simp [Q_std_apply]
        contract_mid := fun _ _ _ => by simp }
  let G : ℂ →ₐ[ℂ] CliffordAlgebra.even (Q_std 0) := Algebra.ofId ℂ _
  AlgEquiv.ofAlgHom F G (by ext1) (by
    apply CliffordAlgebra.even.algHom_ext
    apply CliffordAlgebra.EvenHom.ext
    apply LinearMap.ext₂
    intro m₁ m₂
    have h0 : (CliffordAlgebra.even.ι (Q_std 0)).bilin m₁ m₂ = 0 := by
      rw [Subsingleton.elim m₁ 0, map_zero, LinearMap.zero_apply]
    change (G.comp F) ((CliffordAlgebra.even.ι (Q_std 0)).bilin m₁ m₂) =
      (AlgHom.id ℂ _) ((CliffordAlgebra.even.ι (Q_std 0)).bilin m₁ m₂)
    rw [h0, map_zero, map_zero])

noncomputable def cliffordQStdCongr {m n : ℕ} (h : m = n) :
    CliffordAlgebra (Q_std m) ≃ₐ[ℂ] CliffordAlgebra (Q_std n) :=
  h ▸ AlgEquiv.refl

noncomputable def evenQStdCongr {m n : ℕ} (h : m = n) :
    CliffordAlgebra.even (Q_std m) ≃ₐ[ℂ] CliffordAlgebra.even (Q_std n) :=
  h ▸ AlgEquiv.refl

end EvenSubalgebra

section DegenerateCase

lemma not_isAzumaya_of_not_separating {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (Q : QuadraticForm ℂ V)
    (hdeg : ¬ (QuadraticMap.associated Q).SeparatingLeft) :
    ¬ IsAzumaya ℂ (CliffordAlgebra Q) := by
  let n := Module.finrank ℂ V
  obtain ⟨w, ⟨ew⟩⟩ := Q.equivalent_weightedSumSquares
  intro hAz
  have hAzW : IsAzumaya ℂ (CliffordAlgebra (weightedSumSquares ℂ w)) :=
    IsAzumaya.of_AlgEquiv ℂ _ _ (equivOfIsometry ew)
  have hnot : ¬ (associated (weightedSumSquares ℂ w)).SeparatingLeft := by
    intro hsep
    apply hdeg
    intro x hxy
    have hsep' : ∀ z, associated (weightedSumSquares ℂ w) (ew x) z = 0 := by
      intro z
      have hz := hxy (ew.symm z)
      have hiso : associated (weightedSumSquares ℂ w) (ew x) z = associated Q x (ew.symm z) := by
        rw [QuadraticMap.associated_apply, QuadraticMap.associated_apply]
        conv_lhs => rw [← ew.apply_symm_apply z, ← map_add, ew.map_app, ew.map_app, ew.map_app]
      rw [hiso, hz]
    exact ew.injective (by simpa using hsep (ew x) hsep')
  have hex0 : ∃ i₀ : Fin n, w i₀ = 0 := by
    by_contra hnone
    push Not at hnone
    apply hnot
    intro v hv
    ext i
    have hi := hv (Pi.single i (1 : ℂ))
    rw [QuadraticMap.associated_apply, invOf_smul_eq_iff, smul_zero] at hi
    have hsum :
        weightedSumSquares ℂ w (v + Pi.single i (1 : ℂ)) - weightedSumSquares ℂ w v -
            weightedSumSquares ℂ w (Pi.single i (1 : ℂ)) =
          w i * (2 * v i) := by
      simp only [weightedSumSquares_apply, Pi.add_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i]
      · simp
        ring
      · intro j _ hj
        simp [hj]
      · intro hi_mem
        exact absurd (Finset.mem_univ i) hi_mem
    rw [hsum] at hi
    rcases mul_eq_zero.mp hi with hwi | h2v
    · exact absurd hwi (hnone i)
    · exact (mul_eq_zero.mp h2v).resolve_left two_ne_zero
  obtain ⟨i₀, hi₀⟩ := hex0
  let W' := { j : Fin n // j ≠ i₀ }
  let w' : W' → ℂ := fun j => w j.1
  let Q' : QuadraticForm ℂ (W' → ℂ) := weightedSumSquares ℂ w'
  let f : CliffordAlgebra (weightedSumSquares ℂ w) →ₐ[ℂ] CliffordAlgebra Q' :=
    CliffordAlgebra.lift (weightedSumSquares ℂ w)
      ⟨{ toFun := fun v => ι Q' fun j => v j.1
         map_add' := fun u v => by
           show ι Q' ((fun j : W' => u j.1) + (fun j : W' => v j.1)) = _
           exact map_add _ _ _
         map_smul' := fun k v => by
           show ι Q' (k • (fun j : W' => v j.1)) = _
           exact map_smul _ _ _ },
       fun v => by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [ι_sq_scalar]
        congr 1
        simp only [Q', weightedSumSquares_apply]
        rw [← Fintype.sum_subtype_add_sum_subtype (p := fun i => i ≠ i₀)]
        have h0 : ∑ i : { x : Fin n // ¬x ≠ i₀ }, w i.1 • (v i.1 * v i.1) = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          have hx : x.1 = i₀ := not_not.mp x.2
          simp [hx, hi₀]
        rw [h0, add_zero]⟩
  let v0 : Fin n → ℂ := Pi.single i₀ (1 : ℂ)
  let x := ι (weightedSumSquares ℂ w) v0
  have hfx : f x = 0 := by
    simp only [x, f, lift_ι_apply, LinearMap.coe_mk, AddHom.coe_mk]
    have hzero : (fun j : W' => v0 j.1) = 0 := by
      ext j
      simp [v0, j.2]
    rw [hzero, map_zero]
  have hx0 : x ≠ 0 := by
    intro hx
    have h1 := congrArg (CliffordAlgebra.equivExterior (weightedSumSquares ℂ w)) hx
    simp only [map_zero] at h1
    have h2 : CliffordAlgebra.equivExterior (weightedSumSquares ℂ w) x =
        ExteriorAlgebra.ι ℂ v0 := changeForm_ι changeForm.associated_neg_proof v0
    rw [h2, ExteriorAlgebra.ι_eq_zero_iff] at h1
    exact Pi.single_ne_zero_iff.2 one_ne_zero h1
  exact not_isAzumaya_of_algHom_ne_zero f x hx0 hfx hAzW

end DegenerateCase

end OMA.P_mo_217798

open QuadraticMap CliffordAlgebra OMA.P_mo_217798
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_217798.main := by
  intro V _ _ _ Q
  let n := Module.finrank ℂ V
  have hnondeg_res :
      (QuadraticMap.associated Q).SeparatingLeft →
        IsAzumaya (Subring.center (CliffordAlgebra Q)) (CliffordAlgebra Q) ∧
        (IsAzumaya ℂ (CliffordAlgebra.even Q) ↔ n = 0 ∨ Odd n) ∧
        (Even n →
          Nonempty (CliffordAlgebra Q ≃ₐ[ℂ] Matrix (Fin (2 ^ (n / 2))) (Fin (2 ^ (n / 2))) ℂ) ∧
          (2 ≤ n →
            Nonempty (CliffordAlgebra.even Q ≃ₐ[ℂ]
              Matrix (Fin (2 ^ (n / 2 - 1))) (Fin (2 ^ (n / 2 - 1))) ℂ ×
              Matrix (Fin (2 ^ (n / 2 - 1))) (Fin (2 ^ (n / 2 - 1))) ℂ))) ∧
        (Odd n →
          Nonempty (CliffordAlgebra Q ≃ₐ[ℂ]
            Matrix (Fin (2 ^ (n / 2))) (Fin (2 ^ (n / 2))) ℂ ×
            Matrix (Fin (2 ^ (n / 2))) (Fin (2 ^ (n / 2))) ℂ) ∧
          Nonempty (Subalgebra.center ℂ (CliffordAlgebra Q) ≃ₐ[ℂ] ℂ × ℂ) ∧
          Nonempty (CliffordAlgebra.even Q ≃ₐ[ℂ]
            Matrix (Fin (2 ^ (n / 2))) (Fin (2 ^ (n / 2))) ℂ)) := by
    intro hsep
    obtain ⟨eQ⟩ := QuadraticForm.equivalent_weightedSumSquares_of_isAlgClosed Q hsep
    have eCl : CliffordAlgebra Q ≃ₐ[ℂ] CliffordAlgebra (Q_std n) := equivOfIsometry eQ
    have eEven : CliffordAlgebra.even Q ≃ₐ[ℂ] CliffordAlgebra.even (Q_std n) :=
      evenEquivOfIsometry eQ
    have heven : Even n →
        Nonempty (CliffordAlgebra Q ≃ₐ[ℂ] Matrix (Fin (2 ^ (n / 2))) (Fin (2 ^ (n / 2))) ℂ) ∧
        (2 ≤ n →
          Nonempty (CliffordAlgebra.even Q ≃ₐ[ℂ]
            Matrix (Fin (2 ^ (n / 2 - 1))) (Fin (2 ^ (n / 2 - 1))) ℂ ×
            Matrix (Fin (2 ^ (n / 2 - 1))) (Fin (2 ^ (n / 2 - 1))) ℂ)) := by
      rintro ⟨m, hm⟩
      have hm_eq : n = 2 * m := by omega
      have hdiv : m = n / 2 := by omega
      obtain ⟨eM⟩ := clifford_even_dim m
      refine ⟨⟨eCl.trans ((cliffordQStdCongr hm_eq).trans (eM.trans
        (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.cast (by rw [hdiv])))))⟩, ?_⟩
      intro hn2
      rcases m with _ | k
      · omega
      · obtain ⟨eOdd⟩ := clifford_odd_dim k
        have hk_dim : n = 2 * k + 2 := by omega
        have hstep : CliffordAlgebra.even (Q_std (2 * k + 2)) ≃ₐ[ℂ]
            CliffordAlgebra (Q_std (2 * k + 1)) := cliffordEvenSucc (2 * k + 1)
        have hprod : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (ℂ × ℂ) ≃ₐ[ℂ]
            Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ × Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ :=
          matrixProdAlg
        have hk_eq : k = n / 2 - 1 := by omega
        have eRe := AlgEquiv.prodCongr
          (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.cast (congrArg (fun t => Fin (2 ^ t)) hk_eq)))
          (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.cast (congrArg (fun t => Fin (2 ^ t)) hk_eq)))
        exact ⟨eEven.trans ((evenQStdCongr hk_dim).trans (hstep.trans (eOdd.trans (hprod.trans eRe))))⟩
    have hodd : Odd n →
        Nonempty (CliffordAlgebra Q ≃ₐ[ℂ]
          Matrix (Fin (2 ^ (n / 2))) (Fin (2 ^ (n / 2))) ℂ ×
          Matrix (Fin (2 ^ (n / 2))) (Fin (2 ^ (n / 2))) ℂ) ∧
        Nonempty (Subalgebra.center ℂ (CliffordAlgebra Q) ≃ₐ[ℂ] ℂ × ℂ) ∧
        Nonempty (CliffordAlgebra.even Q ≃ₐ[ℂ]
          Matrix (Fin (2 ^ (n / 2))) (Fin (2 ^ (n / 2))) ℂ) := by
      rintro ⟨m, hm⟩
      have hdiv : m = n / 2 := by omega
      obtain ⟨eM⟩ := clifford_odd_dim m
      have eMat : CliffordAlgebra Q ≃ₐ[ℂ] Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) (ℂ × ℂ) :=
        eCl.trans ((cliffordQStdCongr hm).trans eM)
      have hcent := (isAzumaya_center_of_equiv_matrix eMat).2
      have hprod : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) (ℂ × ℂ) ≃ₐ[ℂ]
          Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ × Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
        matrixProdAlg
      have eRe := AlgEquiv.prodCongr
        (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.cast (congrArg (fun t => Fin (2 ^ t)) hdiv)))
        (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.cast (congrArg (fun t => Fin (2 ^ t)) hdiv)))
      obtain ⟨eEvMat⟩ := clifford_even_dim m
      have hEv : CliffordAlgebra.even (Q_std (2 * m + 1)) ≃ₐ[ℂ]
          CliffordAlgebra (Q_std (2 * m)) := cliffordEvenSucc (2 * m)
      exact ⟨⟨eMat.trans (hprod.trans eRe)⟩, hcent,
        ⟨eEven.trans ((evenQStdCongr hm).trans (hEv.trans (eEvMat.trans
          (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.cast (congrArg (fun t => Fin (2 ^ t)) hdiv))))))⟩⟩
    have hcentAll : IsAzumaya (Subring.center (CliffordAlgebra Q)) (CliffordAlgebra Q) := by
      rcases Nat.even_or_odd n with he | ho
      · obtain ⟨⟨eM⟩, _⟩ := heven he
        exact (isAzumaya_center_of_equiv_matrix eM).1
      · rcases ho with ⟨m, hm⟩
        obtain ⟨eM⟩ := clifford_odd_dim m
        exact (isAzumaya_center_of_equiv_matrix (eCl.trans ((cliffordQStdCongr hm).trans eM))).1
    have hEvIff : IsAzumaya ℂ (CliffordAlgebra.even Q) ↔ n = 0 ∨ Odd n := by
      constructor
      · intro hAz
        by_contra hnot
        push Not at hnot
        have he : Even n := Nat.not_odd_iff_even.mp hnot.2
        have hn2 : 2 ≤ n := by
          rcases he with ⟨m, hm⟩
          omega
        obtain ⟨_, hEvProd⟩ := heven he
        obtain ⟨eP⟩ := hEvProd hn2
        have hAzP : IsAzumaya ℂ _ := IsAzumaya.of_AlgEquiv ℂ _ _ eP
        exact not_isAzumaya_prod hAzP
      · intro h
        rcases h with h0 | ho
        · have eC : CliffordAlgebra.even Q ≃ₐ[ℂ] ℂ :=
            eEven.trans ((evenQStdCongr h0).trans cliffordEvenQ0)
          exact IsAzumaya.of_AlgEquiv ℂ _ _ eC.symm
        · obtain ⟨_, _, ⟨eM⟩⟩ := hodd ho
          have : IsAzumaya ℂ (Matrix (Fin (2 ^ (n / 2))) (Fin (2 ^ (n / 2))) ℂ) :=
            IsAzumaya.matrix ℂ (Fin (2 ^ (n / 2)))
          exact IsAzumaya.of_AlgEquiv ℂ _ _ eM.symm
    exact ⟨hcentAll, hEvIff, heven, hodd⟩
  refine ⟨?_, hnondeg_res⟩
  constructor
  · intro hAz
    have hsep : (QuadraticMap.associated Q).SeparatingLeft := by
      by_contra hnot
      exact not_isAzumaya_of_not_separating Q hnot hAz
    refine ⟨hsep, ?_⟩
    by_contra hnotEven
    have ho : Odd n := Nat.not_even_iff_odd.mp hnotEven
    obtain ⟨_, _, _, hodd⟩ := hnondeg_res hsep
    obtain ⟨⟨eP⟩, _, _⟩ := hodd ho
    have hAzP : IsAzumaya ℂ _ := IsAzumaya.of_AlgEquiv ℂ _ _ eP
    exact not_isAzumaya_prod hAzP
  · rintro ⟨hsep, heven⟩
    obtain ⟨_, _, hevenFn, _⟩ := hnondeg_res hsep
    obtain ⟨⟨eM⟩, _⟩ := hevenFn heven
    have : IsAzumaya ℂ (Matrix (Fin (2 ^ (n / 2))) (Fin (2 ^ (n / 2))) ℂ) :=
      IsAzumaya.matrix ℂ (Fin (2 ^ (n / 2)))
    exact IsAzumaya.of_AlgEquiv ℂ _ _ eM.symm
