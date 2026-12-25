import OMAStatements.S_mo_295384
import Mathlib

open OMA.S_mo_295384

namespace OMAMo295384Proof

private lemma adjInv_eq_gl {k : Type} [Field k] [IsAlgClosed k] (n : ℕ) (hn : 1 ≤ n) :
    adjInv k n = glAdjInv k n := by
  ext P; constructor
  · intro hP g A
    have hdet : g.val.det ≠ 0 := by
      have := Matrix.isUnit_iff_isUnit_det g.val |>.mp g.isUnit
      exact this.ne_zero
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq g.val.det (by omega : 0 < n)
    have hc_ne : c ≠ 0 := by intro h0; rw [h0, zero_pow (by omega)] at hc; exact hdet hc.symm
    let hmat : Matrix (Fin n) (Fin n) k := c⁻¹ • g.val
    have hhdet : hmat.det = 1 := by
      rw [Matrix.det_smul, Fintype.card_fin, inv_pow, hc, inv_mul_cancel₀ hdet]
    let h : Matrix.SpecialLinearGroup (Fin n) k := ⟨hmat, hhdet⟩
    have hconj : conjEval g.val A = conjEval h.val A := by
      funext ⟨i, j⟩
      have hinv : h.val⁻¹ = c • g.val⁻¹ := by
        show (c⁻¹ • g.val)⁻¹ = c • g.val⁻¹
        have h1 : (c⁻¹ • g.val) * (c • g.val⁻¹) = 1 := by
          rw [smul_mul_smul_comm, inv_mul_cancel₀ hc_ne, one_smul, Matrix.mul_nonsing_inv g.val (isUnit_iff_ne_zero.mpr hdet)]
        have h2 : (c • g.val⁻¹) * (c⁻¹ • g.val) = 1 := by
          rw [smul_mul_smul_comm, mul_inv_cancel₀ hc_ne, one_smul, Matrix.nonsing_inv_mul g.val (isUnit_iff_ne_zero.mpr hdet)]
        exact Matrix.inv_eq_right_inv h1
      change (g.val * A * g.val⁻¹) i j = (h.val * A * h.val⁻¹) i j
      rw [hinv]
      show (g.val * A * g.val⁻¹) i j = ((c⁻¹ • g.val) * A * (c • g.val⁻¹)) i j
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
    rw [hconj]; exact hP h A
  · intro hP g A
    have hgu : IsUnit g.val := (Matrix.isUnit_iff_isUnit_det g.val).mpr (by rw [g.prop]; exact isUnit_one)
    exact hP hgu.unit A

private lemma eval_charPolyGen {k : Type} [Field k] {n : ℕ} (A : Matrix (Fin n) (Fin n) k) (r : Fin n) :
    MvPolynomial.eval (fun p => A p.1 p.2) (charPolyGen k n r) =
      (-1 : k) ^ (r.val + 1) * A.charpoly.coeff (n - 1 - r.val) := by
  unfold charPolyGen
  rw [map_mul, map_pow, map_neg, map_one]
  congr 1
  have hmap : (genMat k n).map (MvPolynomial.eval (fun p => A p.1 p.2)) = A := by
    ext i j; simp [genMat]
  have hcp := Matrix.charpoly_map (genMat k n) (MvPolynomial.eval (fun p => A p.1 p.2))
  rw [hmap] at hcp
  rw [← Polynomial.coeff_map, hcp]

private lemma charPolyGen_mem_adjInv {k : Type} [Field k] {n : ℕ} (r : Fin n) :
    charPolyGen k n r ∈ adjInv k n := by
  intro g A
  unfold conjEval
  rw [eval_charPolyGen, eval_charPolyGen]
  have hgu : IsUnit g.val := (Matrix.isUnit_iff_isUnit_det g.val).mpr (by rw [g.prop]; exact isUnit_one)
  have hcp : (g.val * A * g.val⁻¹).charpoly = A.charpoly := by
    have := Matrix.charpoly_units_conj hgu.unit A
    simpa [conjEval, Matrix.nonsing_inv_eq_ringInverse] using this
  change (-1 : k) ^ (r.val + 1) * (g.val * A * g.val⁻¹).charpoly.coeff (n - 1 - r.val) = _
  rw [hcp]

private lemma eval_diag_charPolyGen {k : Type} [Field k] {n : ℕ} (d : Fin n → k) (r : Fin n) :
    MvPolynomial.eval (fun p => Matrix.diagonal d p.1 p.2) (charPolyGen k n r) =
      MvPolynomial.eval d (MvPolynomial.esymm (Fin n) k (r.val + 1)) := by
  rw [eval_charPolyGen, Matrix.charpoly_diagonal]
  have hprod : (∏ i : Fin n, (Polynomial.X - Polynomial.C (d i))).coeff (n - 1 - r.val) =
      (-1 : k) ^ (r.val + 1) * (Finset.univ.val.map d).esymm (r.val + 1) := by
    have hle : n - 1 - r.val ≤ (Finset.univ.val.map d).card := by simp; omega
    have h := Multiset.prod_X_sub_C_coeff (Finset.univ.val.map d) hle
    have hcard : (Finset.univ.val.map d).card = n := by simp
    rw [hcard, show n - (n - 1 - r.val) = r.val + 1 by omega] at h
    simpa [Finset.prod, Multiset.map_map, Function.comp_def] using h
  rw [hprod, ← mul_assoc, ← pow_add, show (r.val + 1) + (r.val + 1) = 2 * (r.val + 1) by omega,
    pow_mul, neg_one_sq, one_pow, one_mul]
  have := MvPolynomial.aeval_esymm_eq_multiset_esymm (R := k) (S := k) (σ := Fin n) (r.val + 1) d
  simpa [MvPolynomial.aeval_eq_eval] using this.symm

private lemma diag_algHom_charPolyGen {k : Type} [Field k] {n : ℕ} (r : Fin n) :
    MvPolynomial.aeval (fun p : Fin n × Fin n => if p.1 = p.2 then MvPolynomial.X p.1 else 0) (charPolyGen k n r) =
      MvPolynomial.esymm (Fin n) k (r.val + 1) := by
  unfold charPolyGen
  rw [map_mul, map_pow, map_neg, map_one]
  set φ := MvPolynomial.aeval (R := k) (fun p : Fin n × Fin n => if p.1 = p.2 then (MvPolynomial.X p.1 : MvPolynomial (Fin n) k) else 0)
  have hmap : (genMat k n).map φ.toRingHom = Matrix.diagonal (fun i : Fin n => MvPolynomial.X i) := by
    ext i j; simp [genMat, φ, Matrix.diagonal_apply]
  have hcp := Matrix.charpoly_map (genMat k n) φ.toRingHom
  rw [hmap, Matrix.charpoly_diagonal] at hcp
  change (-1 : MvPolynomial (Fin n) k) ^ (r.val + 1) * (φ.toRingHom ((genMat k n).charpoly.coeff (n - 1 - r.val))) = _
  rw [← Polynomial.coeff_map, ← hcp]
  have hprod : (∏ i : Fin n, (Polynomial.X - Polynomial.C (MvPolynomial.X i : MvPolynomial (Fin n) k))).coeff (n - 1 - r.val) =
      (-1 : MvPolynomial (Fin n) k) ^ (r.val + 1) * (Finset.univ.val.map MvPolynomial.X).esymm (r.val + 1) := by
    have hle : n - 1 - r.val ≤ (Finset.univ.val.map (MvPolynomial.X (R := k) (σ := Fin n))).card := by simp; omega
    have h := Multiset.prod_X_sub_C_coeff (Finset.univ.val.map (MvPolynomial.X (R := k) (σ := Fin n))) hle
    have hcard : (Finset.univ.val.map (MvPolynomial.X (R := k) (σ := Fin n))).card = n := by simp
    rw [hcard, show n - (n - 1 - r.val) = r.val + 1 by omega] at h
    simpa [Finset.prod, Multiset.map_map, Function.comp_def] using h
  rw [hprod, ← mul_assoc, ← pow_add, show (r.val + 1) + (r.val + 1) = 2 * (r.val + 1) by omega,
    pow_mul, neg_one_sq, one_pow, one_mul, MvPolynomial.esymm_eq_multiset_esymm]

private lemma isDiagonalizable_of_resultant_ne_zero {k : Type} [Field k] [IsAlgClosed k] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) k)
    (hres : Polynomial.resultant M.charpoly M.charpoly.derivative n (n - 1) ≠ 0) :
    ∃ (g : Matrix.GeneralLinearGroup (Fin n) k) (d : Fin n → k),
      M = g.val * Matrix.diagonal d * g.val⁻¹ := by
  by_cases hn0 : n = 0
  · subst hn0; refine ⟨1, fun i => i.elim0, ?_⟩; ext i; exact i.elim0
  classical
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hsplits : M.charpoly.Splits := IsAlgClosed.splits M.charpoly
  have hdeg : M.charpoly.natDegree = n := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hdd : M.charpoly.derivative.natDegree ≤ n - 1 :=
    (Polynomial.natDegree_derivative_le _).trans (by rw [hdeg])
  have hnodup : M.charpoly.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro r; by_contra hgt; push Not at hgt
    have hprod := Polynomial.resultant_eq_prod_eval M.charpoly M.charpoly.derivative (n - 1) hdd hsplits
    rw [hdeg] at hprod
    have hrmem : r ∈ M.charpoly.roots := Multiset.count_pos.mp (by omega)
    have hder0 : M.charpoly.derivative.eval r = 0 := by
      have hmul : 2 ≤ Polynomial.rootMultiplicity r M.charpoly := by
        rw [← Polynomial.count_roots M.charpoly]; omega
      have hdiv : (Polynomial.X - Polynomial.C r) ^ 2 ∣ M.charpoly := by
        exact (Polynomial.le_rootMultiplicity_iff (Matrix.charpoly_monic M).ne_zero).mp hmul
      obtain ⟨q, hq⟩ := hdiv
      rw [hq, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
      simp
    have h0mem : (0 : k) ∈ M.charpoly.roots.map M.charpoly.derivative.eval :=
      Multiset.mem_map.mpr ⟨r, hrmem, hder0⟩
    rw [Multiset.prod_eq_zero h0mem, mul_zero] at hprod
    exact hres hprod
  have hcard : M.charpoly.roots.card = n := hsplits.natDegree_eq_card_roots.symm.trans hdeg
  let d : Fin n → k := fun i => (M.charpoly.roots.toList.get (i.cast (by rw [Multiset.length_toList, hcard])))
  have hdinj : Function.Injective d := by
    intro i j hij
    have hnd : M.charpoly.roots.toList.Nodup := Multiset.coe_nodup.mp (by rwa [Multiset.coe_toList])
    have := List.Nodup.get_inj_iff hnd |>.mp hij
    exact Fin.ext (by simpa using congrArg Fin.val this)
  have heig : ∀ i : Fin n, ∃ v : Fin n → k, v ≠ 0 ∧ M.mulVec v = d i • v := by
    intro i
    have hmem : d i ∈ M.charpoly.roots := Multiset.mem_toList.mp (List.get_mem _ _)
    have hroot : M.charpoly.eval (d i) = 0 := (Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero).mp hmem
    have hdet0 : (M - d i • (1 : Matrix (Fin n) (Fin n) k)).det = 0 := by
      rw [Matrix.eval_charpoly] at hroot
      have hneg : M - d i • (1 : Matrix (Fin n) (Fin n) k) = -(Matrix.scalar (Fin n) (d i) - M) := by
        ext p q; by_cases hpq : p = q <;> simp [hpq, Matrix.scalar_apply]
      rw [hneg, Matrix.det_neg, hroot, mul_zero]
    obtain ⟨v, hv_ne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    refine ⟨v, hv_ne, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
    exact hv
  choose v hv_ne hv_eq using heig
  have hli : LinearIndependent k v := by
    have hEnd : ∀ i : Fin n, M.mulVecLin (v i) = d i • v i := hv_eq
    have hEndEig : ∀ i : Fin n, Module.End.HasEigenvector M.mulVecLin (d i) (v i) := by
      intro i; exact ⟨Module.End.mem_eigenspace_iff.mpr (hEnd i), hv_ne i⟩
    exact Module.End.eigenvectors_linearIndependent' M.mulVecLin d hdinj v hEndEig
  let P : Matrix (Fin n) (Fin n) k := Matrix.of fun i j => v j i
  have hPunit : IsUnit P := by
    let b : Module.Basis (Fin n) k (Fin n → k) := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
    have hPmat : P = (Pi.basisFun k (Fin n)).toMatrix b := by
      ext i j; simp [P, b, Module.Basis.toMatrix_apply, Pi.basisFun_repr]
    rw [hPmat]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr
      (Matrix.isUnit_det_of_right_inverse (Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun k (Fin n)) b))
  have hMP : M * P = P * Matrix.diagonal d := by
    ext i j
    have hcol : (M * P) i j = (M.mulVec (v j)) i := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, P]
    rw [hcol, hv_eq j, Pi.smul_apply, smul_eq_mul, Matrix.mul_diagonal]
    simp [P, mul_comm]
  refine ⟨hPunit.unit, d, ?_⟩
  have hPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P (Matrix.isUnit_iff_isUnit_det P |>.mp hPunit)
  calc M = M * (P * P⁻¹) := by rw [hPinv, Matrix.mul_one]
    _ = (M * P) * P⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = P * Matrix.diagonal d * P⁻¹ := by rw [hMP]

private lemma vanish_of_vanish_diag {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {n : ℕ}
    (R : MvPolynomial (Fin n × Fin n) k) (hR : R ∈ adjInv k n)
    (hdiag : ∀ d : Fin n → k, MvPolynomial.eval (fun p => Matrix.diagonal d p.1 p.2) R = 0) :
    R = 0 := by
  classical
  have hgl : R ∈ glAdjInv k n := by
    by_cases hn0 : n = 0
    · subst hn0; intro g A
      have : conjEval g.val A = fun p => A p.1 p.2 := funext fun p => p.1.elim0
      rw [this]
    · rw [← adjInv_eq_gl n (by omega)]; exact hR
  apply MvPolynomial.funext
  intro a
  let A : Matrix (Fin n) (Fin n) k := Matrix.of fun i j => a (i, j)
  let d0 : Fin n → k := fun i => (i.val : k)
  let D : Matrix (Fin n) (Fin n) k := Matrix.diagonal d0
  let Mt : Matrix (Fin n) (Fin n) (Polynomial k) :=
    A.map Polynomial.C + (Polynomial.X : Polynomial k) • (D - A).map Polynomial.C
  let f : Polynomial (Polynomial k) := Mt.charpoly
  let resP : Polynomial k := Polynomial.resultant f f.derivative n (n - 1)
  have hres_eval : ∀ t : k, resP.eval t =
      Polynomial.resultant (A + t • (D - A)).charpoly (A + t • (D - A)).charpoly.derivative n (n - 1) := by
    intro t
    have hMt : Mt.map (Polynomial.evalRingHom t) = A + t • (D - A) := by
      ext i j; simp [Mt, Matrix.smul_apply, smul_eq_mul, mul_comm]
    have hf_map : f.map (Polynomial.evalRingHom t) = (A + t • (D - A)).charpoly := by
      rw [← hMt, Matrix.charpoly_map]
    change Polynomial.evalRingHom t (Polynomial.resultant f f.derivative n (n - 1)) = _
    rw [← Polynomial.resultant_map_map, hf_map, ← Polynomial.derivative_map, hf_map]
  have hres_ne : resP ≠ 0 := by
    intro h0
    have h1 := hres_eval 1
    rw [h0, Polynomial.eval_zero, one_smul, add_sub_cancel] at h1
    have hDcp : D.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (d0 i)) := Matrix.charpoly_diagonal d0
    have hDsep : D.charpoly.Separable := by
      rw [hDcp]
      refine Polynomial.separable_prod_X_sub_C_iff.mpr ?_
      intro i j hij; exact Fin.ext (Nat.cast_injective (R := k) hij)
    have hdeg : D.charpoly.natDegree = n := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hne : Polynomial.resultant D.charpoly D.charpoly.derivative n (n - 1) ≠ 0 := by
      by_cases hn0 : n = 0
      · subst hn0; simp [Matrix.charpoly_isEmpty]
      · have hdd : D.charpoly.derivative.natDegree ≤ n - 1 :=
          (Polynomial.natDegree_derivative_le _).trans (by rw [hdeg])
        have hres_eq := Polynomial.resultant_eq_prod_eval D.charpoly D.charpoly.derivative (n - 1) hdd (IsAlgClosed.splits _)
        rw [hdeg] at hres_eq; rw [hres_eq]
        simp only [(Matrix.charpoly_monic D).leadingCoeff, one_pow, one_mul]
        apply Multiset.prod_ne_zero
        intro hmem; obtain ⟨r, hr, hder0⟩ := Multiset.mem_map.mp hmem
        have hre : D.charpoly.eval r = 0 := (Polynomial.mem_roots (Matrix.charpoly_monic D).ne_zero).mp hr
        obtain ⟨u, v, huv⟩ := hDsep
        have := congrArg (Polynomial.eval r) huv
        simp [hre, hder0] at this
    exact hne h1.symm
  let pR : Polynomial k := MvPolynomial.aeval (fun p : Fin n × Fin n => Mt p.1 p.2) R
  have hpR_eval : ∀ t : k, pR.eval t = MvPolynomial.eval (fun p => (A + t • (D - A)) p.1 p.2) R := by
    intro t
    change Polynomial.aeval t (MvPolynomial.aeval (fun p => Mt p.1 p.2) R) = _
    have hcomp : (Polynomial.aeval t).comp (MvPolynomial.aeval (R := k) (fun p : Fin n × Fin n => Mt p.1 p.2)) =
        MvPolynomial.aeval (R := k) (fun p => (A + t • (D - A)) p.1 p.2) := by
      apply MvPolynomial.algHom_ext; intro ⟨i, j⟩
      simp [Mt, mul_comm]
    rw [← AlgHom.comp_apply, hcomp, MvPolynomial.aeval_eq_eval]
  have hpR_zero : pR = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.infinite_univ.diff (resP.roots.toFinset.finite_toSet))
    intro t ht
    have hrt : resP.eval t ≠ 0 := by
      intro h0
      exact ht.2 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hres_ne).mpr h0))
    rw [hres_eval t] at hrt
    obtain ⟨g, d, hgd⟩ := isDiagonalizable_of_resultant_ne_zero (A + t • (D - A)) hrt
    change pR.eval t = 0
    rw [hpR_eval t, hgd]
    have h := hgl g (Matrix.diagonal d)
    have hce : conjEval g.val (Matrix.diagonal d) = fun p => (g.val * Matrix.diagonal d * g.val⁻¹) p.1 p.2 := by
      funext ⟨i, j⟩; rfl
    rw [hce] at h; exact h.trans (hdiag d)
  have h0 := hpR_eval 0
  rw [hpR_zero, Polynomial.eval_zero, zero_smul, add_zero] at h0
  simpa [A] using h0.symm

private lemma chevalley_Mn (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (n : ℕ) (hn : 1 ≤ n) :
    adjInv k n = glAdjInv k n ∧
    ∃ φ : MvPolynomial (Fin n) k ≃ₐ[k] adjInv k n,
      ∀ r : Fin n, ((φ (MvPolynomial.X r) : adjInv k n) : MvPolynomial (Fin n × Fin n) k) = charPolyGen k n r := by
  classical
  refine ⟨adjInv_eq_gl n hn, ?_⟩
  let φ0 : MvPolynomial (Fin n) k →ₐ[k] adjInv k n :=
    MvPolynomial.aeval fun r : Fin n => ⟨charPolyGen k n r, charPolyGen_mem_adjInv r⟩
  have hφ0_val : ∀ Q : MvPolynomial (Fin n) k,
      ((φ0 Q : adjInv k n) : MvPolynomial (Fin n × Fin n) k) =
        MvPolynomial.aeval (charPolyGen k n) Q := by
    intro Q
    change (adjInv k n).val (φ0 Q) = _
    rw [← AlgHom.comp_apply]
    congr 1; apply MvPolynomial.algHom_ext; intro r; simp [φ0]
  let diagHom : MvPolynomial (Fin n × Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
    MvPolynomial.aeval fun p => if p.1 = p.2 then MvPolynomial.X p.1 else 0
  have hcomp_diag : ∀ Q : MvPolynomial (Fin n) k,
      diagHom ((φ0 Q : adjInv k n) : MvPolynomial (Fin n × Fin n) k) =
        (MvPolynomial.esymmAlgHom (Fin n) k n Q).val := by
    intro Q
    rw [hφ0_val Q, MvPolynomial.esymmAlgHom_apply, ← AlgHom.comp_apply]
    congr 1; apply MvPolynomial.algHom_ext; intro r
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, diagHom]
    exact diag_algHom_charPolyGen r
  have hinj : Function.Injective φ0 := by
    intro Q₁ Q₂ hQ
    have hd : diagHom ((φ0 Q₁ : adjInv k n) : _) = diagHom ((φ0 Q₂ : adjInv k n) : _) := by rw [hQ]
    rw [hcomp_diag Q₁, hcomp_diag Q₂] at hd
    have hsub : MvPolynomial.esymmAlgHom (Fin n) k n Q₁ = MvPolynomial.esymmAlgHom (Fin n) k n Q₂ :=
      Subtype.ext hd
    exact (MvPolynomial.esymmAlgHom_fin_bijective k n).1 hsub
  have hsurj : Function.Surjective φ0 := by
    intro ⟨P, hP⟩
    have hsym : (diagHom P).IsSymmetric := by
      intro σ
      apply MvPolynomial.funext; intro d
      let Pσ : Matrix (Fin n) (Fin n) k := Matrix.of fun i j => if i = σ j then 1 else 0
      have hdet_ne : Pσ.det ≠ 0 := by
        have hinv : Pσ * Matrix.of (fun i j => if σ i = j then (1 : k) else 0) = 1 := by
          ext i j; simp only [Pσ, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
          rw [Finset.sum_eq_single (σ⁻¹ i)]
          · simp [Equiv.apply_symm_apply]
          · intro x _ hx; rw [if_neg (fun h => hx (by rw [h]; exact (σ.symm_apply_apply x).symm)), zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        exact (Matrix.isUnit_det_of_right_inverse hinv).ne_zero
      let g : Matrix.GeneralLinearGroup (Fin n) k :=
        (Matrix.isUnit_iff_isUnit_det Pσ |>.mpr (isUnit_iff_ne_zero.mpr hdet_ne)).unit
      have hPgl : P ∈ glAdjInv k n := by rw [← adjInv_eq_gl n hn]; exact hP
      have hg_inv : g.val⁻¹ = Matrix.of fun i j => if σ i = j then (1 : k) else 0 := by
        apply Matrix.inv_eq_right_inv
        ext i j
        have hgv : g.val = Pσ := rfl
        rw [hgv]; simp only [Pσ, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single (σ⁻¹ i)]
        · simp [Equiv.apply_symm_apply]
        · intro x _ hx
          have hne : i ≠ σ x := fun h => hx (by rw [h]; exact (σ.symm_apply_apply x).symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hconj : g.val * Matrix.diagonal d * g.val⁻¹ = Matrix.diagonal (d ∘ (σ.symm : Fin n → Fin n)) := by
        have hgv : g.val = Pσ := rfl
        ext i j
        have h1 : (g.val * Matrix.diagonal d) i (σ⁻¹ j) = if i = j then d (σ⁻¹ i) else 0 := by
          rw [hgv]; simp only [Pσ, Matrix.mul_apply, Matrix.diagonal_apply]
          rw [Finset.sum_eq_single (σ⁻¹ i)]
          · by_cases hij : i = j
            · subst hij; simp [Equiv.apply_symm_apply]
            · simp only [Matrix.of_apply, Equiv.apply_symm_apply, ite_true, one_mul]
              have hne : σ⁻¹ i ≠ σ⁻¹ j := fun h => hij (by simpa using congrArg σ h)
              rw [if_neg hne, if_neg hij, mul_zero]
          · intro x _ hx
            have hne : i ≠ σ x := fun h => hx (by rw [h]; exact (σ.symm_apply_apply x).symm)
            simp only [Matrix.of_apply, if_neg hne, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [Matrix.mul_apply, Finset.sum_eq_single (σ⁻¹ j)]
        · rw [hg_inv, Matrix.of_apply, if_pos (by simpa using σ.apply_symm_apply j), mul_one, h1, Matrix.diagonal_apply]; rfl
        · intro x _ hx; rw [hg_inv, Matrix.of_apply]
          rw [if_neg (fun h => hx (by rw [← h]; exact (σ.symm_apply_apply x).symm)), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have heval_eq := hPgl g (Matrix.diagonal d)
      unfold conjEval at heval_eq; rw [hconj] at heval_eq
      have hL : MvPolynomial.eval d (MvPolynomial.rename σ (diagHom P)) =
          MvPolynomial.eval (fun p => Matrix.diagonal (d ∘ σ) p.1 p.2) P := by
        rw [MvPolynomial.eval_rename]
        change MvPolynomial.eval (d ∘ σ) (diagHom P) = _
        rw [← MvPolynomial.aeval_eq_eval, ← MvPolynomial.aeval_eq_eval, ← AlgHom.comp_apply]
        congr 1; apply MvPolynomial.algHom_ext; intro ⟨i, j⟩
        by_cases h : i = j <;> simp [diagHom, Matrix.diagonal_apply, h]
      have hR : MvPolynomial.eval d (diagHom P) =
          MvPolynomial.eval (fun p => Matrix.diagonal d p.1 p.2) P := by
        rw [← MvPolynomial.aeval_eq_eval, ← MvPolynomial.aeval_eq_eval, ← AlgHom.comp_apply]
        congr 1; apply MvPolynomial.algHom_ext; intro ⟨i, j⟩
        by_cases h : i = j <;> simp [diagHom, Matrix.diagonal_apply, h]
      rw [hL, hR]
      have hev2 := hPgl g⁻¹ (Matrix.diagonal d)
      have hconj2 : g⁻¹.val * Matrix.diagonal d * g⁻¹.val⁻¹ = Matrix.diagonal (d ∘ σ) := by
        have hg_inv2 : g⁻¹.val = Matrix.of fun i j => if σ i = j then (1 : k) else 0 := by
          rw [← hg_inv]; exact (Matrix.inv_eq_left_inv g.inv_mul).symm
        have hg_inv_inv : g⁻¹.val⁻¹ = g.val := by
          apply Matrix.inv_eq_right_inv; rw [hg_inv2, ← hg_inv]
          exact Matrix.nonsing_inv_mul g.val (Matrix.isUnit_iff_isUnit_det _ |>.mp g.isUnit)
        rw [hg_inv_inv, hg_inv2]
        ext i j
        have h1 : (Matrix.of (fun r c : Fin n => if σ r = c then (1 : k) else 0) * Matrix.diagonal d) i (σ j) =
            if i = j then d (σ i) else 0 := by
          simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply]
          rw [Finset.sum_eq_single (σ i)]
          · by_cases hij : i = j
            · subst hij; simp
            · simp [hij, σ.injective.ne hij]
          · intro x _ hx; rw [if_neg hx.symm, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)]
        · show _ * Pσ (σ j) j = _; simp [Pσ, h1, Matrix.diagonal_apply]
        · intro x _ hx; show _ * Pσ x j = 0; simp [Pσ, hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hce2 : conjEval g⁻¹.val (Matrix.diagonal d) = fun p => Matrix.diagonal (d ∘ σ) p.1 p.2 := by
        funext ⟨i, j⟩; exact congrFun (congrFun hconj2 i) j
      rw [hce2] at hev2; exact hev2
    obtain ⟨Q, hQ⟩ := (MvPolynomial.esymmAlgHom_fin_bijective k n).2 ⟨diagHom P, hsym⟩
    refine ⟨Q, Subtype.ext ?_⟩
    have hdiff_mem : P - ((φ0 Q : adjInv k n) : MvPolynomial (Fin n × Fin n) k) ∈ adjInv k n :=
      (adjInv k n).sub_mem hP (φ0 Q).2
    have hdiff_diag : ∀ d : Fin n → k,
        MvPolynomial.eval (fun p : Fin n × Fin n => Matrix.diagonal d p.1 p.2)
          (P - ((φ0 Q : adjInv k n) : MvPolynomial (Fin n × Fin n) k)) = 0 := by
      intro d
      rw [map_sub, sub_eq_zero]
      have hd1 : MvPolynomial.eval (fun p : Fin n × Fin n => Matrix.diagonal d p.1 p.2) P =
          MvPolynomial.eval d (diagHom P) := by
        rw [← MvPolynomial.aeval_eq_eval, ← MvPolynomial.aeval_eq_eval, ← AlgHom.comp_apply]
        congr 1; apply MvPolynomial.algHom_ext; intro ⟨i, j⟩
        by_cases h : i = j <;> simp [diagHom, Matrix.diagonal_apply, h]
      have hd2 : MvPolynomial.eval (fun p : Fin n × Fin n => Matrix.diagonal d p.1 p.2) ((φ0 Q : adjInv k n) : MvPolynomial (Fin n × Fin n) k) =
          MvPolynomial.eval d (diagHom ((φ0 Q : adjInv k n) : MvPolynomial (Fin n × Fin n) k)) := by
        rw [← MvPolynomial.aeval_eq_eval, ← MvPolynomial.aeval_eq_eval, ← AlgHom.comp_apply]
        congr 1; apply MvPolynomial.algHom_ext; intro ⟨i, j⟩
        by_cases h : i = j <;> simp [diagHom, Matrix.diagonal_apply, h]
      rw [hd1, hd2, hcomp_diag Q]
      have hQv : (MvPolynomial.esymmAlgHom (Fin n) k n Q : MvPolynomial (Fin n) k) = diagHom P :=
        congrArg Subtype.val hQ
      rw [hQv]
    exact (sub_eq_zero.mp (vanish_of_vanish_diag _ hdiff_mem hdiff_diag)).symm
  refine ⟨AlgEquiv.ofBijective φ0 ⟨hinj, hsurj⟩, ?_⟩
  intro r; change ((φ0 (MvPolynomial.X r) : adjInv k n) : MvPolynomial (Fin n × Fin n) k) = charPolyGen k n r
  rw [hφ0_val, MvPolynomial.aeval_X]

set_option maxHeartbeats 800000 in
private lemma chevalley_sln (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (n : ℕ) (hn : 2 ≤ n) :
    ∃ ψ : MvPolynomial (Fin (n - 1)) k ≃ₐ[k] slAdjInv k n,
      ∀ j : Fin (n - 1),
        ((ψ (MvPolynomial.X j) : slAdjInv k n) : slQuot k n) =
          Ideal.Quotient.mk (Ideal.span {trPoly k n}) (charPolyGen k n ⟨j.val + 1, by omega⟩) := by
  classical
  have hn1 : 1 ≤ n := by omega
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨_, φ, hφ⟩ := chevalley_Mn k n hn1
  let mkQ : MvPolynomial (Fin n × Fin n) k →ₐ[k] slQuot k n :=
    Ideal.Quotient.mkₐ k (Ideal.span {trPoly k n})
  have hmem_sl : ∀ r : Fin n, mkQ (charPolyGen k n r) ∈ slAdjInv k n := by
    intro r g
    change mkQ (conjAlgHom g (charPolyGen k n r)) = mkQ (charPolyGen k n r)
    congr 1
    apply MvPolynomial.funext; intro a
    let A : Matrix (Fin n) (Fin n) k := Matrix.of fun i j => a (i, j)
    have hL : MvPolynomial.eval a (conjAlgHom g (charPolyGen k n r)) =
        MvPolynomial.eval (conjEval g.val A) (charPolyGen k n r) := by
      rw [← MvPolynomial.aeval_eq_eval, ← MvPolynomial.aeval_eq_eval, ← AlgHom.comp_apply]
      congr 1; apply MvPolynomial.algHom_ext; intro ⟨i, j⟩
      simp [conjAlgHom, conjEval, genMat, A, Matrix.mul_apply]
    rw [hL]; exact charPolyGen_mem_adjInv r g A
  let ψ0 : MvPolynomial (Fin (n - 1)) k →ₐ[k] slAdjInv k n :=
    MvPolynomial.aeval fun j : Fin (n - 1) =>
      ⟨mkQ (charPolyGen k n ⟨j.val + 1, by omega⟩), hmem_sl ⟨j.val + 1, by omega⟩⟩
  have hψ0_val : ∀ Q : MvPolynomial (Fin (n - 1)) k,
      ((ψ0 Q : slAdjInv k n) : slQuot k n) =
        mkQ (MvPolynomial.aeval (fun j : Fin (n - 1) => charPolyGen k n ⟨j.val + 1, by omega⟩) Q) := by
    intro Q
    change (slAdjInv k n).val (ψ0 Q) = (mkQ.comp (MvPolynomial.aeval _)) Q
    rw [← AlgHom.comp_apply]
    congr 1; apply MvPolynomial.algHom_ext; intro j; simp [ψ0]
  have hchar0_tr : charPolyGen k n ⟨0, by omega⟩ = trPoly k n := by
    apply MvPolynomial.funext; intro a
    let A : Matrix (Fin n) (Fin n) k := Matrix.of fun i j => a (i, j)
    have hL := eval_charPolyGen A ⟨0, by omega⟩
    have hR : MvPolynomial.eval a (trPoly k n) = A.trace := by
      simp [trPoly, Matrix.trace, Matrix.diag_apply, A]
    rw [show MvPolynomial.eval a (charPolyGen k n ⟨0, by omega⟩) = _ from hL, hR]
    simp only [pow_one, neg_one_mul, Nat.sub_zero]
    rw [Matrix.trace_eq_neg_charpoly_coeff]
    have : n - 1 = Fintype.card (Fin n) - 1 := by simp
    simp [this]
  have hinj : Function.Injective ψ0 := by
    intro Q₁ Q₂ hQ
    have hsub : ψ0 (Q₁ - Q₂) = 0 := by rw [map_sub, hQ, sub_self]
    have hmk0 : mkQ (MvPolynomial.aeval (fun j : Fin (n - 1) => charPolyGen k n ⟨j.val + 1, by omega⟩) (Q₁ - Q₂)) = 0 := by
      rw [← hψ0_val]; exact congrArg Subtype.val hsub
    have hmem : MvPolynomial.aeval (fun j : Fin (n - 1) => charPolyGen k n ⟨j.val + 1, by omega⟩) (Q₁ - Q₂) ∈
        Ideal.span {trPoly k n} := Ideal.Quotient.eq_zero_iff_mem.mp hmk0
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    suffices h0 : Q₁ - Q₂ = 0 from sub_eq_zero.mp h0
    apply MvPolynomial.funext; intro b
    -- Construct monic polynomial X^n + ∑_{j=0}^{n-2} (-1)^(j+2) b_j X^(n-2-j)
    let p : Polynomial k :=
      Polynomial.X ^ n + ∑ j : Fin (n - 1),
        Polynomial.C ((-1 : k) ^ (j.val + 2) * b j) * Polynomial.X ^ (n - 2 - j.val)
    have hpmonic : p.Monic := by
      apply Polynomial.monic_X_pow_add
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      have hsup : ∀ s : Finset (Fin (n - 1)),
          s.sup (fun j => (Polynomial.C ((-1 : k) ^ (j.val + 2) * b j) * Polynomial.X ^ (n - 2 - j.val)).degree) < (n : WithBot ℕ) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp [WithBot.bot_lt_coe]
        | insert a s ha ih =>
          rw [Finset.sup_insert]
          have hlt : n - 2 - a.val < n := by have := a.isLt; omega
          exact sup_lt_iff.mpr ⟨lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.mpr hlt), ih⟩
      exact hsup Finset.univ
    have hsplits : p.Splits := IsAlgClosed.splits p
    have hdeg : p.natDegree = n := by
      rw [show p = Polynomial.X ^ n + _ from rfl, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · simp
      · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
        have hsup : ∀ s : Finset (Fin (n - 1)),
            s.fold max 0 (Polynomial.natDegree ∘ fun j => Polynomial.C ((-1 : k) ^ (j.val + 2) * b j) * Polynomial.X ^ (n - 2 - j.val)) < n := by
          intro s; induction s using Finset.induction_on with
          | empty => simp; omega
          | insert a s ha ih =>
            rw [Finset.fold_insert ha]
            exact max_lt (lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _) (by omega)) ih
        simpa [Polynomial.natDegree_X_pow] using hsup Finset.univ
    have hcard : p.roots.card = n := by rw [← hdeg]; exact hsplits.natDegree_eq_card_roots.symm
    let d : Fin n → k := fun i => p.roots.toList.get (i.cast (by rw [Multiset.length_toList, hcard]))
    have hprod_eq : ∏ i : Fin n, (Polynomial.X - Polynomial.C (d i)) = p := by
      have hm : p.roots.map (fun r => Polynomial.X - Polynomial.C r) =
          (Finset.univ : Finset (Fin n)).val.map (fun i => Polynomial.X - Polynomial.C (d i)) := by
        have hlist : p.roots.toList = List.ofFn d := by
          apply List.ext_getElem
          · simp [hcard]
          · intro i h1 h2; simp [d]
        calc p.roots.map (fun r => Polynomial.X - Polynomial.C r)
            = (p.roots.toList : Multiset k).map _ := by rw [Multiset.coe_toList]
          _ = ((List.ofFn d : Multiset k)).map _ := by rw [hlist]
          _ = (Finset.univ : Finset (Fin n)).val.map _ := by
              rw [show (Finset.univ : Finset (Fin n)).val = ((List.finRange n) : Multiset (Fin n)) from rfl]
              simp [List.ofFn_eq_map, Multiset.map_coe, List.map_map, Function.comp_def]
      calc ∏ i : Fin n, (Polynomial.X - Polynomial.C (d i))
          = ((Finset.univ : Finset (Fin n)).val.map (fun i => Polynomial.X - Polynomial.C (d i))).prod := rfl
        _ = (p.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod := by rw [← hm]
        _ = p := by have := hsplits.eq_prod_roots; simpa [hpmonic.leadingCoeff] using this.symm
    have htr0 : MvPolynomial.eval (fun q => Matrix.diagonal d q.1 q.2) (trPoly k n) = 0 := by
      have hc1 : p.coeff (n - 1) = 0 := by
        dsimp only [p]
        rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (by omega), zero_add, Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
      have hcp := congrArg (fun f : Polynomial k => f.coeff (n - 1)) hprod_eq
      rw [hc1] at hcp
      have h0 := eval_charPolyGen (Matrix.diagonal d) ⟨0, by omega⟩
      simp only [Nat.sub_zero] at h0
      rw [Matrix.charpoly_diagonal, hcp] at h0
      simp only [mul_zero] at h0
      rw [← hchar0_tr]; exact h0
    have hcj : ∀ j : Fin (n - 1),
        MvPolynomial.eval (fun q => Matrix.diagonal d q.1 q.2) (charPolyGen k n ⟨j.val + 1, by omega⟩) = b j := by
      intro j
      rw [eval_charPolyGen, Matrix.charpoly_diagonal, hprod_eq]
      have hpc : p.coeff (n - 1 - (j.val + 1)) = (-1 : k) ^ (j.val + 2) * b j := by
        dsimp only [p]
        rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (by omega), zero_add, Polynomial.finsetSum_coeff]
        rw [Finset.sum_eq_single j]
        · rw [Polynomial.coeff_C_mul_X_pow, if_pos (by omega)]
        · intro j' _ hj'; rw [Polynomial.coeff_C_mul_X_pow, if_neg (by intro he; apply hj'; exact Fin.ext (by omega))]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hpc, ← mul_assoc, ← pow_add, show (j.val + 1 + 1) + (j.val + 2) = 2 * (j.val + 2) by omega,
        pow_mul, neg_one_sq, one_pow, one_mul]
    have hev := congrArg (MvPolynomial.eval (fun q => Matrix.diagonal d q.1 q.2)) hc
    rw [map_mul, htr0, zero_mul] at hev
    rw [← MvPolynomial.aeval_eq_eval, ← AlgHom.comp_apply] at hev
    have hcomp : (MvPolynomial.aeval (R := k) (fun q => Matrix.diagonal d q.1 q.2)).comp
        (MvPolynomial.aeval (fun j : Fin (n - 1) => charPolyGen k n ⟨j.val + 1, by omega⟩)) =
        MvPolynomial.aeval b := by
      apply MvPolynomial.algHom_ext; intro j
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_eq_eval, hcj j]
    rw [hcomp, MvPolynomial.aeval_eq_eval] at hev
    exact hev
  have hsurj : Function.Surjective ψ0 := by
    intro ⟨q, hq⟩
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective q
    let proj : MvPolynomial (Fin n × Fin n) k →ₐ[k] MvPolynomial (Fin n × Fin n) k :=
      MvPolynomial.aeval fun p =>
        MvPolynomial.X p - if p.1 = p.2 then MvPolynomial.C ((n : k)⁻¹) * trPoly k n else 0
    have hproj_eval : ∀ (A : Matrix (Fin n) (Fin n) k) (R : MvPolynomial (Fin n × Fin n) k),
        MvPolynomial.eval (fun p => A p.1 p.2) (proj R) =
          MvPolynomial.eval (fun p => (A - ((n : k)⁻¹ * A.trace) • (1 : Matrix (Fin n) (Fin n) k)) p.1 p.2) R := by
      intro A R
      rw [← MvPolynomial.aeval_eq_eval, ← MvPolynomial.aeval_eq_eval, ← AlgHom.comp_apply]
      congr 1; apply MvPolynomial.algHom_ext; intro ⟨i, j⟩
      simp [proj, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, trPoly, Matrix.trace, Matrix.diag_apply, smul_eq_mul]
      by_cases h : i = j <;> simp [h]
    have hproj_tr : ∀ A : Matrix (Fin n) (Fin n) k,
        (A - ((n : k)⁻¹ * A.trace) • (1 : Matrix (Fin n) (Fin n) k)).trace = 0 := by
      intro A
      rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      have hn0 : (n : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp; ring
    have hproj_inv : proj P ∈ adjInv k n := by
      intro g A
      have hgu : IsUnit g.val := (Matrix.isUnit_iff_isUnit_det g.val).mpr (by rw [g.prop]; exact isUnit_one)
      let B : Matrix (Fin n) (Fin n) k := A - ((n : k)⁻¹ * A.trace) • 1
      have htrB : B.trace = 0 := hproj_tr A
      have htr_conj : (g.val * A * g.val⁻¹).trace = A.trace := by
        have h1 : g.val⁻¹ * g.val = 1 := Matrix.nonsing_inv_mul g.val (Matrix.isUnit_iff_isUnit_det _ |>.mp hgu)
        rw [Matrix.trace_mul_cycle, h1, Matrix.one_mul]
      have hBconj : g.val * A * g.val⁻¹ - ((n : k)⁻¹ * (g.val * A * g.val⁻¹).trace) • (1 : Matrix (Fin n) (Fin n) k) =
          g.val * B * g.val⁻¹ := by
        rw [htr_conj]; dsimp only [B]
        rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one,
          Matrix.mul_nonsing_inv g.val (Matrix.isUnit_iff_isUnit_det _ |>.mp hgu)]
      unfold conjEval
      rw [hproj_eval (g.val * A * g.val⁻¹) P, hproj_eval A P, hBconj]
      have hqg := hq g
      change mkQ (conjAlgHom g P) = mkQ P at hqg
      have hmem : conjAlgHom g P - P ∈ Ideal.span {trPoly k n} :=
        Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub]; exact sub_eq_zero.mpr hqg)
      rw [Ideal.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hevB := congrArg (MvPolynomial.eval (fun p => B p.1 p.2)) hc
      have htr_ev : MvPolynomial.eval (fun p => B p.1 p.2) (trPoly k n) = 0 := by
        simpa [trPoly, Matrix.trace, Matrix.diag_apply] using htrB
      rw [map_sub, map_mul, htr_ev, zero_mul, sub_eq_zero] at hevB
      have hconj_ev : MvPolynomial.eval (fun p => B p.1 p.2) (conjAlgHom g P) =
          MvPolynomial.eval (fun p => (g.val * B * g.val⁻¹) p.1 p.2) P := by
        rw [← MvPolynomial.aeval_eq_eval, ← MvPolynomial.aeval_eq_eval, ← AlgHom.comp_apply]
        congr 1; apply MvPolynomial.algHom_ext; intro ⟨i, j⟩
        simp [conjAlgHom, genMat, Matrix.mul_apply]
      rw [← hconj_ev]; exact hevB
    let Q := φ.symm ⟨proj P, hproj_inv⟩
    have hQeq : MvPolynomial.aeval (charPolyGen k n) Q = proj P := by
      have h1 : ((φ Q : adjInv k n) : MvPolynomial (Fin n × Fin n) k) = proj P :=
        congrArg Subtype.val (φ.apply_symm_apply ⟨proj P, hproj_inv⟩)
      have h2 : ((φ Q : adjInv k n) : MvPolynomial (Fin n × Fin n) k) =
          MvPolynomial.aeval (charPolyGen k n) Q := by
        change ((adjInv k n).val.comp φ.toAlgHom) Q = _
        congr 1; apply MvPolynomial.algHom_ext; intro r; simp [hφ r]
      rw [← h2, h1]
    let drop0 : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin (n - 1)) k :=
      MvPolynomial.aeval fun r : Fin n =>
        if h : r.val = 0 then 0 else MvPolynomial.X ⟨r.val - 1, by omega⟩
    refine ⟨drop0 Q, Subtype.ext ?_⟩
    rw [hψ0_val (drop0 Q)]
    have hmk_proj : mkQ (proj P) = mkQ P := by
      change mkQ (proj P) = mkQ P
      have hcomp : mkQ.comp proj = mkQ := by
        apply MvPolynomial.algHom_ext; intro ⟨i, j⟩
        simp only [AlgHom.comp_apply, proj, MvPolynomial.aeval_X, map_sub]
        by_cases hij : i = j
        · rw [if_pos hij, map_mul, show mkQ (trPoly k n) = 0 from
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), mul_zero, sub_zero]
        · rw [if_neg hij, map_zero, sub_zero]
      exact congrArg (fun f => f P) hcomp
    change (mkQ.comp ((MvPolynomial.aeval fun j => charPolyGen k n ⟨j.val + 1, by omega⟩).comp drop0)) Q = mkQ P
    rw [← hmk_proj, ← hQeq]
    change _ = (mkQ.comp (MvPolynomial.aeval (charPolyGen k n))) Q
    congr 1; apply MvPolynomial.algHom_ext; intro r
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, drop0]
    by_cases hr : r.val = 0
    · rw [dif_pos hr, map_zero]
      have hreq : r = ⟨0, by omega⟩ := Fin.ext hr
      rw [hreq, hchar0_tr]
      symm
      exact (Ideal.Quotient.eq_zero_iff_mem (I := Ideal.span {trPoly k n})).mpr (Ideal.subset_span (Set.mem_singleton _))
    · rw [dif_neg hr, MvPolynomial.aeval_X]
      congr 1; exact congrArg (charPolyGen k n) (Fin.ext (by dsimp only; omega))
  refine ⟨AlgEquiv.ofBijective ψ0 ⟨hinj, hsurj⟩, ?_⟩
  intro j
  change ((ψ0 (MvPolynomial.X j) : slAdjInv k n) : slQuot k n) = _
  rw [hψ0_val, MvPolynomial.aeval_X]; rfl

end OMAMo295384Proof

theorem OMA.solution : type_of% @OMA.S_mo_295384.main :=
  fun k _ _ _ => ⟨OMAMo295384Proof.chevalley_Mn k, OMAMo295384Proof.chevalley_sln k⟩
