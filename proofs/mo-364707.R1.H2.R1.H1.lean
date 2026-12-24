import OMAReductions.R_mo_364707_R1_H2_R1

open OMA.S_mo_364707 (simpleNorm mass IsPVectorOf)

section ExteriorTools

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The grade involution on `ExteriorAlgebra ℝ V`, sending `ι x ↦ -ι x`. -/
private noncomputable def gradeInv : ExteriorAlgebra ℝ V →ₐ[ℝ] ExteriorAlgebra ℝ V :=
  ExteriorAlgebra.lift ℝ
    ⟨-(ExteriorAlgebra.ι ℝ : V →ₗ[ℝ] ExteriorAlgebra ℝ V), fun x => by
      simp [ExteriorAlgebra.ι_sq_zero]⟩

private lemma gradeInv_ι (x : V) :
    gradeInv (ExteriorAlgebra.ι ℝ x) = -(ExteriorAlgebra.ι ℝ x) := by
  simp [gradeInv]

private lemma gradeInv_ιMulti (p : ℕ) (v : Fin p → V) :
    gradeInv (ExteriorAlgebra.ιMulti ℝ p v) = (-1 : ℝ) ^ p • ExteriorAlgebra.ιMulti ℝ p v := by
  induction p with
  | zero => simp [ExteriorAlgebra.ιMulti_zero_apply]
  | succ p ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, map_mul, gradeInv_ι, ih]
    rw [pow_succ']
    simp [mul_smul, smul_mul_assoc]

/-- Twisted dual numbers over `ExteriorAlgebra ℝ V` for defining the interior product. -/
private structure GradeDual (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  fst : ExteriorAlgebra ℝ V
  snd : ExteriorAlgebra ℝ V

private lemma GradeDual.ext' {a b : GradeDual V} (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) :
    a = b := by
  cases a; cases b; simp_all

private noncomputable instance : Zero (GradeDual V) := ⟨⟨0, 0⟩⟩
private noncomputable instance : One (GradeDual V) := ⟨⟨1, 0⟩⟩
private noncomputable instance : Add (GradeDual V) := ⟨fun a b => ⟨a.fst + b.fst, a.snd + b.snd⟩⟩
private noncomputable instance : Neg (GradeDual V) := ⟨fun a => ⟨-a.fst, -a.snd⟩⟩
private noncomputable instance : Sub (GradeDual V) := ⟨fun a b => ⟨a.fst - b.fst, a.snd - b.snd⟩⟩
private noncomputable instance : Mul (GradeDual V) :=
  ⟨fun a b => ⟨a.fst * b.fst, a.snd * b.fst + gradeInv a.fst * b.snd⟩⟩
private noncomputable instance : SMul ℝ (GradeDual V) :=
  ⟨fun r a => ⟨r • a.fst, r • a.snd⟩⟩

private noncomputable instance : Ring (GradeDual V) where
  add_assoc a b c := GradeDual.ext' (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := GradeDual.ext' (zero_add _) (zero_add _)
  add_zero a := GradeDual.ext' (add_zero _) (add_zero _)
  add_comm a b := GradeDual.ext' (add_comm _ _) (add_comm _ _)
  neg_add_cancel a := GradeDual.ext' (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg a b := GradeDual.ext' (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  left_distrib a b c := GradeDual.ext' (mul_add _ _ _) (by
    show a.snd * (b.fst + c.fst) + gradeInv a.fst * (b.snd + c.snd) = _
    rw [mul_add, mul_add]
    show _ = (a.snd * b.fst + gradeInv a.fst * b.snd) + (a.snd * c.fst + gradeInv a.fst * c.snd)
    abel)
  right_distrib a b c := GradeDual.ext' (add_mul _ _ _) (by
    show (a.snd + b.snd) * c.fst + gradeInv (a.fst + b.fst) * c.snd = _
    rw [add_mul, map_add, add_mul]
    show _ = (a.snd * c.fst + gradeInv a.fst * c.snd) + (b.snd * c.fst + gradeInv b.fst * c.snd)
    abel)
  zero_mul a := GradeDual.ext' (zero_mul _) (by
    show 0 * a.fst + gradeInv 0 * a.snd = 0
    simp)
  mul_zero a := GradeDual.ext' (mul_zero _) (by
    show a.snd * 0 + gradeInv a.fst * 0 = 0
    simp)
  mul_assoc a b c := GradeDual.ext' (mul_assoc _ _ _) (by
    show (a.snd * b.fst + gradeInv a.fst * b.snd) * c.fst + gradeInv (a.fst * b.fst) * c.snd =
      a.snd * (b.fst * c.fst) + gradeInv a.fst * (b.snd * c.fst + gradeInv b.fst * c.snd)
    rw [add_mul, map_mul, mul_add, mul_assoc, mul_assoc, mul_assoc, add_assoc])
  one_mul a := GradeDual.ext' (one_mul _) (by
    show 0 * a.fst + gradeInv 1 * a.snd = a.snd
    simp)
  mul_one a := GradeDual.ext' (mul_one _) (by
    show a.snd * 1 + gradeInv a.fst * 0 = a.snd
    simp)

private noncomputable instance : Module ℝ (GradeDual V) where
  one_smul a := GradeDual.ext' (one_smul _ _) (one_smul _ _)
  mul_smul r s a := GradeDual.ext' (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero r := GradeDual.ext' (smul_zero _) (smul_zero _)
  smul_add r a b := GradeDual.ext' (smul_add _ _ _) (smul_add _ _ _)
  add_smul r s a := GradeDual.ext' (add_smul _ _ _) (add_smul _ _ _)
  zero_smul a := GradeDual.ext' (zero_smul _ _) (zero_smul _ _)

private noncomputable instance : Algebra ℝ (GradeDual V) where
  algebraMap :=
    { toFun := fun r => ⟨r • 1, 0⟩
      map_one' := GradeDual.ext' (one_smul _ _) rfl
      map_mul' := fun r s => GradeDual.ext' (by
        show (r * s) • (1 : ExteriorAlgebra ℝ V) = (r • 1) * (s • 1)
        simp [smul_smul, mul_comm]) (by
        show (0 : ExteriorAlgebra ℝ V) = 0 * (s • 1) + gradeInv (r • 1) * 0
        simp)
      map_zero' := GradeDual.ext' (zero_smul _ _) rfl
      map_add' := fun r s => GradeDual.ext' (add_smul _ _ _) (add_zero _).symm }
  commutes' r a := GradeDual.ext' (by
    show (r • 1) * a.fst = a.fst * (r • 1)
    simp [smul_mul_assoc, mul_smul_comm]) (by
    show 0 * a.fst + gradeInv (r • 1) * a.snd = a.snd * (r • 1) + gradeInv a.fst * 0
    simp [map_smul, smul_mul_assoc, mul_smul_comm])
  smul_def' r a := GradeDual.ext' (by
    show r • a.fst = (r • 1) * a.fst
    simp [smul_mul_assoc]) (by
    show r • a.snd = 0 * a.fst + gradeInv (r • 1) * a.snd
    simp [map_smul, smul_mul_assoc])

/-- The algebra hom `ExteriorAlgebra ℝ V →ₐ[ℝ] GradeDual V` whose second component is
contraction (interior product) by `e`. -/
private noncomputable def contractAlgHom (e : V) : ExteriorAlgebra ℝ V →ₐ[ℝ] GradeDual V :=
  ExteriorAlgebra.lift ℝ
    ⟨{ toFun := fun x => ⟨ExteriorAlgebra.ι ℝ x, inner ℝ e x • 1⟩
       map_add' := fun x y => GradeDual.ext' (by
         show ExteriorAlgebra.ι ℝ (x + y) = ExteriorAlgebra.ι ℝ x + ExteriorAlgebra.ι ℝ y
         simp) (by
         show inner ℝ e (x + y) • (1 : ExteriorAlgebra ℝ V) =
           inner ℝ e x • 1 + inner ℝ e y • 1
         rw [inner_add_right, add_smul])
       map_smul' := fun r x => GradeDual.ext' (by
         show ExteriorAlgebra.ι ℝ (r • x) = r • ExteriorAlgebra.ι ℝ x
         simp) (by
         show inner ℝ e (r • x) • (1 : ExteriorAlgebra ℝ V) =
           r • (inner ℝ e x • 1)
         rw [inner_smul_right, mul_smul]) },
     fun x => GradeDual.ext' (by
       show ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ x = 0
       exact ExteriorAlgebra.ι_sq_zero x) (by
       show (inner ℝ e x • 1) * ExteriorAlgebra.ι ℝ x +
         gradeInv (ExteriorAlgebra.ι ℝ x) * (inner ℝ e x • 1) = 0
       rw [gradeInv_ι, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_neg,
         add_neg_cancel])⟩

private noncomputable def contract (e : V) (ξ : ExteriorAlgebra ℝ V) : ExteriorAlgebra ℝ V :=
  (contractAlgHom e ξ).snd

private lemma contractAlgHom_fst (e : V) (ξ : ExteriorAlgebra ℝ V) :
    (contractAlgHom e ξ).fst = ξ := by
  let f : ExteriorAlgebra ℝ V →ₐ[ℝ] ExteriorAlgebra ℝ V :=
    { toFun := fun x => (contractAlgHom e x).fst
      map_one' := by simp [map_one]; rfl
      map_mul' := fun x y => by rw [map_mul]; rfl
      map_zero' := by simp [map_zero]; rfl
      map_add' := fun x y => by rw [map_add]; rfl
      commutes' := fun r => by
        show (contractAlgHom e (algebraMap ℝ (ExteriorAlgebra ℝ V) r)).fst =
          algebraMap ℝ (ExteriorAlgebra ℝ V) r
        rw [(contractAlgHom e).commutes]
        show r • (1 : ExteriorAlgebra ℝ V) = algebraMap ℝ (ExteriorAlgebra ℝ V) r
        rw [Algebra.algebraMap_eq_smul_one] }
  have hf : f = AlgHom.id ℝ (ExteriorAlgebra ℝ V) := by
    apply ExteriorAlgebra.hom_ext
    ext x
    simp [f, contractAlgHom]
  exact congrArg (fun g => g ξ) hf

private lemma contract_add (e : V) (a b : ExteriorAlgebra ℝ V) :
    contract e (a + b) = contract e a + contract e b := by
  unfold contract; rw [map_add]; rfl

private lemma contract_smul (e : V) (r : ℝ) (a : ExteriorAlgebra ℝ V) :
    contract e (r • a) = r • contract e a := by
  unfold contract
  rw [Algebra.smul_def, map_mul, (contractAlgHom e).commutes]
  change (0 : ExteriorAlgebra ℝ V) * (contractAlgHom e a).fst +
    gradeInv (r • (1 : ExteriorAlgebra ℝ V)) * (contractAlgHom e a).snd = r • (contractAlgHom e a).snd
  simp [map_smul]

private lemma contract_zero (e : V) : contract e 0 = 0 := by
  unfold contract; rw [map_zero]; rfl

private lemma contract_one (e : V) : contract e 1 = 0 := by
  unfold contract; rw [map_one]; rfl

private lemma contract_ι (e x : V) :
    contract e (ExteriorAlgebra.ι ℝ x) = inner ℝ e x • 1 := by
  simp [contract, contractAlgHom]

private lemma contract_mul (e : V) (a b : ExteriorAlgebra ℝ V) :
    contract e (a * b) = contract e a * b + gradeInv a * contract e b := by
  unfold contract
  rw [map_mul]
  change (contractAlgHom e a).snd * (contractAlgHom e b).fst +
    gradeInv (contractAlgHom e a).fst * (contractAlgHom e b).snd = _
  rw [contractAlgHom_fst, contractAlgHom_fst]

private lemma contract_sum {ι : Type*} (s : Finset ι) (e : V) (f : ι → ExteriorAlgebra ℝ V) :
    contract e (∑ i ∈ s, f i) = ∑ i ∈ s, contract e (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [contract_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, contract_add, ih, Finset.sum_insert ha]

private lemma contract_ιMulti_eq_zero (e : V) (p : ℕ) (v : Fin p → V)
    (h : ∀ i, inner ℝ e (v i) = 0) :
    contract e (ExteriorAlgebra.ιMulti ℝ p v) = 0 := by
  induction p with
  | zero => simp [ExteriorAlgebra.ιMulti_zero_apply, contract_one]
  | succ p ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, contract_mul, contract_ι, h 0, zero_smul, zero_mul,
      zero_add, ih (Matrix.vecTail v) (fun i => h i.succ), mul_zero]

private lemma contract_ι_mul_of_orth (e : V) (he : ‖e‖ = 1) (η : ExteriorAlgebra ℝ V)
    (hη : contract e η = 0) :
    contract e (ExteriorAlgebra.ι ℝ e * η) = η := by
  rw [contract_mul, contract_ι, hη, mul_zero, add_zero,
    real_inner_self_eq_norm_sq, he, one_pow, one_smul, one_mul]

private lemma contract_ιMulti_succ (e : V) (p : ℕ) (u : Fin (p + 1) → V) :
    contract e (ExteriorAlgebra.ιMulti ℝ (p + 1) u) =
      inner ℝ e (u 0) • ExteriorAlgebra.ιMulti ℝ p (fun i => u i.succ) -
      ExteriorAlgebra.ι ℝ (u 0) * contract e (ExteriorAlgebra.ιMulti ℝ p (fun i => u i.succ)) := by
  rw [ExteriorAlgebra.ιMulti_succ_apply, contract_mul, contract_ι, gradeInv_ι,
    smul_mul_assoc, one_mul, neg_mul, sub_eq_add_neg]
  rfl

private lemma ιMulti_congr {n m : ℕ} (h : n = m) (f : Fin n → V) (g : Fin m → V)
    (hfg : ∀ i : Fin n, f i = g (i.cast h)) :
    ExteriorAlgebra.ιMulti ℝ n f = ExteriorAlgebra.ιMulti ℝ m g := by
  subst h
  congr 1
  funext i
  exact hfg i

private lemma ιMulti_mul_ιMulti (p q : ℕ) (v : Fin p → V) (w : Fin q → V) :
    ExteriorAlgebra.ιMulti ℝ p v * ExteriorAlgebra.ιMulti ℝ q w =
      ExteriorAlgebra.ιMulti ℝ (p + q) (Fin.append v w) := by
  induction p with
  | zero =>
    simp only [ExteriorAlgebra.ιMulti_zero_apply, one_mul]
    exact (ιMulti_congr (Nat.zero_add q) (Fin.append v w) w (fun i => by
      simp [Fin.append, Fin.addCases])).symm
  | succ p ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, mul_assoc, ih (Matrix.vecTail v)]
    have heq : (p + q) + 1 = (p + 1) + q := by omega
    have hstep : ExteriorAlgebra.ι ℝ (v 0) *
        ExteriorAlgebra.ιMulti ℝ (p + q) (Fin.append (Matrix.vecTail v) w) =
        ExteriorAlgebra.ιMulti ℝ ((p + q) + 1)
          (Fin.cons (v 0) (Fin.append (Matrix.vecTail v) w)) := by
      rw [ExteriorAlgebra.ιMulti_succ_apply]
      rfl
    rw [hstep]
    refine ιMulti_congr heq (Fin.cons (v 0) (Fin.append (Matrix.vecTail v) w)) (Fin.append v w) ?_
    intro i
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero, Fin.append, Fin.addCases]
      have hlt : (0 : ℕ) < p + 1 := Nat.succ_pos p
      simp [Fin.cast, hlt]
      rfl
    | succ j =>
      simp only [Fin.cons_succ]
      induction j using Fin.addCases with
      | left j' =>
        simp only [Fin.append_left, Matrix.vecTail]
        have hlt : (j' : ℕ) + 1 < p + 1 := Nat.succ_lt_succ j'.isLt
        simp [Fin.append, Fin.addCases, Fin.cast, hlt]
        rfl
      | right j' =>
        simp only [Fin.append_right]
        have hge : ¬ ((p + j' : ℕ) + 1 < p + 1) := by omega
        simp [Fin.append, Fin.addCases, Fin.cast, hge]

private lemma ι_mul_ι (x y : V) :
    ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ y =
      -(ExteriorAlgebra.ι ℝ y * ExteriorAlgebra.ι ℝ x) := by
  have h := ExteriorAlgebra.ι_sq_zero (R := ℝ) (x + y)
  rw [map_add, add_mul, mul_add, mul_add,
    ExteriorAlgebra.ι_sq_zero (R := ℝ) x, ExteriorAlgebra.ι_sq_zero (R := ℝ) y,
    zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma ι_mul_ιMulti_comm (x : V) (q : ℕ) (w : Fin q → V) :
    ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ιMulti ℝ q w =
      (-1 : ℝ) ^ q • (ExteriorAlgebra.ιMulti ℝ q w * ExteriorAlgebra.ι ℝ x) := by
  induction q with
  | zero => simp [ExteriorAlgebra.ιMulti_zero_apply]
  | succ q ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, ← mul_assoc, ι_mul_ι, neg_mul, mul_assoc,
      ih (Matrix.vecTail w)]
    rw [pow_succ']
    simp [mul_assoc]

private lemma ιMulti_mul_comm (p q : ℕ) (v : Fin p → V) (w : Fin q → V) :
    ExteriorAlgebra.ιMulti ℝ p v * ExteriorAlgebra.ιMulti ℝ q w =
      (-1 : ℝ) ^ (p * q) • (ExteriorAlgebra.ιMulti ℝ q w * ExteriorAlgebra.ιMulti ℝ p v) := by
  induction p with
  | zero => simp [ExteriorAlgebra.ιMulti_zero_apply]
  | succ p ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, mul_assoc, ih (Matrix.vecTail v),
      mul_smul_comm, ← mul_assoc, ι_mul_ιMulti_comm (v 0) q w,
      smul_mul_assoc, smul_smul, mul_assoc, ← pow_add]
    congr 2
    ring

private lemma PVector_mul_comm {S T : Submodule ℝ V} {p q : ℕ}
    {ξ η : ExteriorAlgebra ℝ V} (hξ : IsPVectorOf S p ξ) (hη : IsPVectorOf T q η) :
    ξ * η = (-1 : ℝ) ^ (p * q) • (η * ξ) := by
  obtain ⟨m, c, v, _, rfl⟩ := hξ
  obtain ⟨n, d, w, _, rfl⟩ := hη
  rw [Finset.sum_mul, Finset.sum_mul, Finset.smul_sum]
  simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ιMulti_mul_comm p q (v i) (w j)]
  simp only [smul_smul]
  congr 1
  ring

end ExteriorTools

section GramTools

open scoped Matrix

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private noncomputable def gramMat {p : ℕ} (v : Fin p → V) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j => inner ℝ (v i) (v j)

private lemma gramMat_posSemidef {p : ℕ} (v : Fin p → V) : (gramMat v).PosSemidef := by
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp [gramMat, Matrix.conjTranspose_apply, real_inner_comm]
  · have h : star (x : Fin p → ℝ) ⬝ᵥ (gramMat v).mulVec (x : Fin p → ℝ) =
        ‖∑ i : Fin p, x i • v i‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp_rw [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      simp [dotProduct, Matrix.mulVec, gramMat, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have hsum : (x.sum fun i xi => x.sum fun j xj => star xi * gramMat v i j * xj) =
        star (x : Fin p → ℝ) ⬝ᵥ (gramMat v).mulVec (x : Fin p → ℝ) := by
      simp [Finsupp.sum_fintype, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rw [hsum, h]
    exact sq_nonneg _

private lemma det_gramMat_nonneg {p : ℕ} (v : Fin p → V) : 0 ≤ (gramMat v).det :=
  (gramMat_posSemidef v).det_nonneg

private lemma simpleNorm_nonneg {p : ℕ} (v : Fin p → V) : 0 ≤ simpleNorm v :=
  Real.sqrt_nonneg _

private lemma simpleNorm_eq_sqrt_det {p : ℕ} (v : Fin p → V) :
    simpleNorm v = Real.sqrt (gramMat v).det := rfl

private lemma simpleNorm_append_of_orth {S T : Submodule ℝ V} (hST : S ⟂ T)
    {p q : ℕ} (v : Fin p → V) (w : Fin q → V)
    (hv : ∀ i, v i ∈ S) (hw : ∀ j, w j ∈ T) :
    simpleNorm (Fin.append v w) = simpleNorm v * simpleNorm w := by
  rw [simpleNorm_eq_sqrt_det, simpleNorm_eq_sqrt_det, simpleNorm_eq_sqrt_det,
    ← Real.sqrt_mul (det_gramMat_nonneg v)]
  congr 1
  let e : Fin p ⊕ Fin q ≃ Fin (p + q) := finSumFinEquiv
  have hblk : Matrix.reindex e.symm e.symm (gramMat (Fin.append v w)) =
      Matrix.fromBlocks (gramMat v) 0 0 (gramMat w) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [Matrix.reindex_apply, e, gramMat, Fin.append, Fin.addCases]
      | inr j =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, e, gramMat, Matrix.of_apply,
          finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.append_left, Fin.append_right]
        rw [real_inner_comm]
        exact hST (hv i) (w j) (hw j)
    | inr i =>
      cases j with
      | inl j =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, e, gramMat, Matrix.of_apply,
          finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.append_left, Fin.append_right]
        rw [real_inner_comm]
        rw [real_inner_comm]
        exact hST (hv j) (w i) (hw i)
      | inr j => simp [Matrix.reindex_apply, e, gramMat, Fin.append, Fin.addCases]
  have hdet := congrArg Matrix.det hblk
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂] at hdet
  exact hdet

private lemma det_gramMat_perm {p : ℕ} (u : Fin p → V) (σ : Equiv.Perm (Fin p)) :
    (gramMat (u ∘ σ)).det = (gramMat u).det := by
  have h : gramMat (u ∘ σ) = Matrix.reindex σ.symm σ.symm (gramMat u) := by
    ext i j; simp [gramMat, Matrix.reindex_apply]
  rw [h, Matrix.det_reindex_self]

private lemma simpleNorm_perm {p : ℕ} (u : Fin p → V) (σ : Equiv.Perm (Fin p)) :
    simpleNorm (u ∘ σ) = simpleNorm u := by
  rw [simpleNorm_eq_sqrt_det, simpleNorm_eq_sqrt_det, det_gramMat_perm]

private lemma ιMulti_perm {p : ℕ} (u : Fin p → V) (σ : Equiv.Perm (Fin p)) :
    ExteriorAlgebra.ιMulti ℝ p (u ∘ σ) = (Equiv.Perm.sign σ : ℤ) • ExteriorAlgebra.ιMulti ℝ p u := by
  exact (ExteriorAlgebra.ιMulti ℝ p).map_perm u σ

/-- Elementary column elimination from index `0`: `u' j := if j = 0 then u 0 else u j - α j • u 0`
preserves both `ιMulti` and `det (gramMat)`. -/
private def elimZero {p : ℕ} (u : Fin (p + 1) → V) (α : Fin p → ℝ) : Fin (p + 1) → V :=
  Fin.cons (u 0) (fun j => u j.succ - α j • u 0)

private lemma ιMulti_elimZero {p : ℕ} (u : Fin (p + 1) → V) (α : Fin p → ℝ) :
    ExteriorAlgebra.ιMulti ℝ (p + 1) (elimZero u α) = ExteriorAlgebra.ιMulti ℝ (p + 1) u := by
  let E : Fin (p + 1) → V := elimZero u α
  have haux : ∀ (s : Finset (Fin p)),
      ExteriorAlgebra.ιMulti ℝ (p + 1)
        (Fin.cons (u 0) (fun j => if j ∈ s then u j.succ - α j • u 0 else u j.succ)) =
      ExteriorAlgebra.ιMulti ℝ (p + 1) u := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      have : Fin.cons (u 0) (fun j : Fin p => u j.succ) = u := by
        ext i; cases i using Fin.cases <;> simp
      simpa using congrArg (ExteriorAlgebra.ιMulti ℝ (p + 1)) this
    | @insert a s ha ih =>
      let w : Fin (p + 1) → V :=
        Fin.cons (u 0) (fun j => if j ∈ s then u j.succ - α j • u 0 else u j.succ)
      have hupd : Fin.cons (u 0) (fun j => if j ∈ insert a s then u j.succ - α j • u 0 else u j.succ) =
          Function.update w a.succ (w a.succ - α a • w 0) := by
        ext i
        cases i using Fin.cases with
        | zero => simp [w, Function.update_of_ne (Fin.succ_ne_zero a).symm]
        | succ j =>
          by_cases hja : j = a
          · subst hja; simp [w, ha]
          · simp [w, hja]
      let f : AlternatingMap ℝ V (ExteriorAlgebra ℝ V) (Fin (p + 1)) :=
        ExteriorAlgebra.ιMulti ℝ (p + 1)
      change f (Fin.cons (u 0) (fun j => if j ∈ insert a s then u j.succ - α j • u 0 else u j.succ)) =
        f u
      rw [hupd, f.map_update_sub, f.map_update_smul,
        f.map_eq_zero_of_eq (v := Function.update w a.succ (w 0))
          (by
            simp [Function.update_of_ne (Fin.succ_ne_zero a).symm] :
            Function.update w a.succ (w 0) a.succ = Function.update w a.succ (w 0) 0)
          (Fin.succ_ne_zero a),
        smul_zero, sub_zero]
      rw [Function.update_eq_self]
      exact ih
  simpa [elimZero] using haux Finset.univ

private lemma det_gramMat_elimZero {p : ℕ} (u : Fin (p + 1) → V) (α : Fin p → ℝ) :
    (gramMat (elimZero u α)).det = (gramMat u).det := by
  let E : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
    Matrix.of fun i j =>
      Fin.cases (Fin.cases 1 (fun j' => -α j') j)
        (fun i' => Fin.cases 0 (fun j' => if i' = j' then 1 else 0) j) i
  have hE00 : E 0 0 = 1 := rfl
  have hE0s : ∀ j : Fin p, E 0 j.succ = -α j := fun _ => rfl
  have hEs0 : ∀ i : Fin p, E i.succ 0 = 0 := fun _ => rfl
  have hEss : ∀ i j : Fin p, E i.succ j.succ = if i = j then 1 else 0 := fun _ _ => rfl
  have hE_tri : E.BlockTriangular id := by
    intro i j hij
    cases i using Fin.cases with
    | zero => exact absurd hij (not_lt_of_ge (Fin.zero_le j))
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact hEs0 i'
      | succ j' =>
        rw [hEss]
        exact if_neg (ne_of_gt (Fin.succ_lt_succ_iff.mp hij))
  have hE_det : E.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hE_tri]
    apply Finset.prod_eq_one
    intro i _
    cases i using Fin.cases with
    | zero => exact hE00
    | succ i' => simp [hEss]
  have hvec_mul : ∀ (i j : Fin (p + 1)),
      (Eᵀ * gramMat u * E) i j = inner ℝ (elimZero u α i) (elimZero u α j) := by
    intro i j
    have hmul_row : ∀ (a b : Fin (p + 1)),
        (Eᵀ * gramMat u) a b = inner ℝ (elimZero u α a) (u b) := by
      intro a b
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp only [Matrix.transpose_apply, gramMat, Matrix.of_apply]
      cases a using Fin.cases with
      | zero =>
        simp [hE00, hEs0, elimZero]
      | succ a' =>
        rw [hE0s a', Finset.sum_eq_single a']
        · simp [hEss, elimZero, inner_sub_left, inner_smul_left]
          ring
        · intro k _ hk; simp [hEss, hk]
        · simp
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp_rw [hmul_row]
    cases j using Fin.cases with
    | zero =>
      simp [hE00, hEs0, elimZero]
    | succ j' =>
      rw [hE0s j', Finset.sum_eq_single j']
      · simp [hEss, elimZero, inner_sub_right, inner_smul_right]
        ring
      · intro k _ hk; simp [hEss, hk]
      · simp
  have hmul : gramMat (elimZero u α) = Eᵀ * gramMat u * E := by
    ext i j
    rw [hvec_mul i j]
    rfl
  rw [hmul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hE_det, one_mul, mul_one]

/-- Key Gram determinant inequality: decomposing `u0 = α • e + r` with `‖e‖ = 1` and `e ⟂ r, w`
gives `α^2 * det(Gram w) ≤ det(Gram (cons u0 w))`. -/
private lemma det_gramMat_proj_ge (e : V) (he : ‖e‖ = 1) {p : ℕ}
    (u0 : V) (w : Fin p → V) (hw : ∀ j, inner ℝ e (w j) = 0) :
    inner ℝ e u0 ^ 2 * (gramMat w).det ≤ (gramMat (Fin.cons u0 w)).det := by
  let α : ℝ := inner ℝ e u0
  let r : V := u0 - α • e
  have hre : inner ℝ e r = 0 := by
    simp only [r, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    ring
  have hrw : ∀ j : Fin p, inner ℝ u0 (w j) = inner ℝ r (w j) := by
    intro j
    simp only [r, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hw j, mul_zero, sub_zero]
  have hwr : ∀ j : Fin p, inner ℝ (w j) u0 = inner ℝ (w j) r := by
    intro j
    rw [real_inner_comm u0 (w j), hrw j, real_inner_comm r (w j)]
  have hnorm : inner ℝ u0 u0 = inner ℝ r r + α ^ 2 := by
    have her : inner ℝ r e = 0 := by rw [real_inner_comm]; exact hre
    have hee : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
    have : u0 = r + α • e := by simp [r]
    rw [this, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hre, her, hee]
    ring
  let M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := gramMat (Fin.cons r w)
  have hupd : gramMat (Fin.cons u0 w) =
      M.updateRow 0 (M 0 + α ^ 2 • Pi.single 0 1) := by
    ext i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero =>
        simp [M, gramMat]
        simpa only [real_inner_self_eq_norm_sq] using hnorm
      | succ j => simp [M, gramMat, hrw j]
    | succ i =>
      cases j using Fin.cases with
      | zero => simp [M, gramMat, hwr i]
      | succ j => simp [M, gramMat]
  have hdet_single : (M.updateRow 0 (Pi.single 0 1)).det = (gramMat w).det := by
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (p + 1))]
    · simp only [Fin.val_zero, pow_zero, one_mul, Matrix.updateRow_self, Pi.single_eq_same]
      rfl
    · intro j _ hj0
      simp [hj0]
    · intro h; exact absurd (Finset.mem_univ 0) h
  rw [hupd, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, hdet_single]
  have hM_nn : 0 ≤ M.det := det_gramMat_nonneg (Fin.cons r w)
  have hM_eq : M.updateRow 0 (M 0) = M := Matrix.updateRow_eq_self M 0
  rw [hM_eq]
  linarith

/-- Contracting a simple `(p + 1)`-vector by a unit vector produces a simple `p`-vector
without increasing the Euclidean norm. -/
private lemma contract_ιMulti_simple_bound (e : V) (he : ‖e‖ = 1) {p : ℕ}
    (u : Fin (p + 1) → V) :
    ∃ (d : ℝ) (w : Fin p → V),
      contract e (ExteriorAlgebra.ιMulti ℝ (p + 1) u) = d • ExteriorAlgebra.ιMulti ℝ p w ∧
      |d| * simpleNorm w ≤ simpleNorm u := by
  by_cases hzero : ∀ i : Fin (p + 1), inner ℝ e (u i) = 0
  · refine ⟨0, fun i => u i.succ, ?_, ?_⟩
    · rw [contract_ιMulti_eq_zero e (p + 1) u hzero, zero_smul]
    · simp [simpleNorm_nonneg]
  · push Not at hzero
    obtain ⟨i0, hi0⟩ := hzero
    let σ : Equiv.Perm (Fin (p + 1)) := Equiv.swap 0 i0
    let u1 : Fin (p + 1) → V := u ∘ σ
    have hu1_0 : inner ℝ e (u1 0) ≠ 0 := by simpa [u1, σ] using hi0
    let α : Fin p → ℝ := fun j => inner ℝ e (u1 j.succ) / inner ℝ e (u1 0)
    let u2 : Fin (p + 1) → V := elimZero u1 α
    let w : Fin p → V := fun j => u2 j.succ
    have hw_orth : ∀ j : Fin p, inner ℝ e (w j) = 0 := by
      intro j
      simp only [w, u2, elimZero, Fin.cons_succ, α, inner_sub_right, inner_smul_right]
      field_simp [hu1_0]
      ring
    have hcont_u2 : contract e (ExteriorAlgebra.ιMulti ℝ (p + 1) u2) =
        inner ℝ e (u1 0) • ExteriorAlgebra.ιMulti ℝ p w := by
      rw [contract_ιMulti_succ, contract_ιMulti_eq_zero e p w hw_orth, mul_zero, sub_zero]
      simp [u2, elimZero, w]
    have hsign_eq : ExteriorAlgebra.ιMulti ℝ (p + 1) u2 =
        (Equiv.Perm.sign σ : ℤ) • ExteriorAlgebra.ιMulti ℝ (p + 1) u := by
      rw [ιMulti_elimZero, ιMulti_perm]
    let sgn : ℝ := ((Equiv.Perm.sign σ : ℤ) : ℝ)
    have hsgn_abs : |sgn| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [sgn, hs]
    have hsgn_sq : sgn * sgn = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [sgn, hs]
    refine ⟨sgn * inner ℝ e (u1 0), w, ?_, ?_⟩
    · have h1 : sgn • contract e (ExteriorAlgebra.ιMulti ℝ (p + 1) u) =
          inner ℝ e (u1 0) • ExteriorAlgebra.ιMulti ℝ p w := by
        rw [← hcont_u2, hsign_eq]
        have hzs : (Equiv.Perm.sign σ : ℤ) • ExteriorAlgebra.ιMulti ℝ (p + 1) u =
            sgn • ExteriorAlgebra.ιMulti ℝ (p + 1) u := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [sgn, hs]
        rw [hzs]
        exact (contract_smul e sgn _).symm
      calc contract e (ExteriorAlgebra.ιMulti ℝ (p + 1) u)
          = (sgn * sgn) • contract e (ExteriorAlgebra.ιMulti ℝ (p + 1) u) := by
              rw [hsgn_sq, one_smul]
        _ = sgn • (sgn • contract e (ExteriorAlgebra.ιMulti ℝ (p + 1) u)) := by rw [mul_smul]
        _ = sgn • (inner ℝ e (u1 0) • ExteriorAlgebra.ιMulti ℝ p w) := by rw [h1]
        _ = (sgn * inner ℝ e (u1 0)) • ExteriorAlgebra.ιMulti ℝ p w := by rw [smul_smul]
    · rw [abs_mul, hsgn_abs, one_mul]
      have hnorm_eq : simpleNorm u2 = simpleNorm u := by
        rw [simpleNorm_eq_sqrt_det, simpleNorm_eq_sqrt_det, det_gramMat_elimZero, det_gramMat_perm]
      rw [← hnorm_eq, simpleNorm_eq_sqrt_det, simpleNorm_eq_sqrt_det]
      have hu2_cons : u2 = Fin.cons (u1 0) w := by
        ext i; cases i using Fin.cases <;> simp [u2, elimZero, w]
      rw [hu2_cons]
      have hdet_le := det_gramMat_proj_ge e he (u1 0) w hw_orth
      have := Real.sqrt_le_sqrt hdet_le
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs] at this
      exact this

end GramTools

section MassTools

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma mass_nonneg (p : ℕ) (ξ : ExteriorAlgebra ℝ V) : 0 ≤ mass p ξ := by
  unfold mass
  apply Real.sInf_nonneg
  rintro r ⟨m, c, v, _, rfl⟩
  exact Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (simpleNorm_nonneg _)

private lemma mass_le_of_decomp {p m : ℕ} {ξ : ExteriorAlgebra ℝ V}
    (c : Fin m → ℝ) (v : Fin m → Fin p → V)
    (hξ : ξ = ∑ k, c k • ExteriorAlgebra.ιMulti ℝ p (v k)) :
    mass p ξ ≤ ∑ k, |c k| * simpleNorm (v k) := by
  unfold mass
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨m', c', v', _, rfl⟩
    exact Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (simpleNorm_nonneg _)
  · exact ⟨m, c, v, hξ, rfl⟩

private lemma mass_zero (p : ℕ) : mass p (0 : ExteriorAlgebra ℝ V) = 0 := by
  apply le_antisymm _ (mass_nonneg p 0)
  have h := mass_le_of_decomp (V := V) (p := p) (m := 0) (ξ := 0) Fin.elim0 Fin.elim0 (by simp)
  exact h.trans (by simp)

private lemma mass_simple_le {p : ℕ} (c : ℝ) (v : Fin p → V) :
    mass p (c • ExteriorAlgebra.ιMulti ℝ p v) ≤ |c| * simpleNorm v := by
  have := mass_le_of_decomp (p := p) (m := 1) (ξ := c • ExteriorAlgebra.ιMulti ℝ p v)
    (fun _ => c) (fun _ => v) (by simp)
  simpa using this

private lemma mass_smul (p : ℕ) (a : ℝ) (ξ : ExteriorAlgebra ℝ V) :
    mass p (a • ξ) = |a| * mass p ξ := by
  by_cases ha : a = 0
  · subst ha; simp [mass_zero]
  have hle : ∀ (b : ℝ) (ζ : ExteriorAlgebra ℝ V), b ≠ 0 → mass p (b • ζ) ≤ |b| * mass p ζ := by
    intro b ζ hb
    by_cases hne : ({r : ℝ | ∃ (m : ℕ) (c : Fin m → ℝ) (v : Fin m → Fin p → V),
        ζ = ∑ k, c k • ExteriorAlgebra.ιMulti ℝ p (v k) ∧ r = ∑ k, |c k| * simpleNorm (v k)}).Nonempty
    · rw [← mul_inv_le_iff₀' (abs_pos.mpr hb)]
      apply le_csInf hne
      rintro r ⟨m, c, v, hζ, rfl⟩
      rw [mul_inv_le_iff₀' (abs_pos.mpr hb)]
      have hdecomp := mass_le_of_decomp (p := p) (m := m) (ξ := b • ζ)
        (fun k => b * c k) v (by rw [hζ, Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [mul_smul])
      refine hdecomp.trans ?_
      rw [Finset.mul_sum]
      refine le_of_eq (Finset.sum_congr rfl fun k _ => by rw [abs_mul, mul_assoc])
    · have h0 : mass p ζ = 0 := by
        unfold mass; rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]
      have hne_b : ¬ ({r : ℝ | ∃ (m : ℕ) (c : Fin m → ℝ) (v : Fin m → Fin p → V),
          b • ζ = ∑ k, c k • ExteriorAlgebra.ιMulti ℝ p (v k) ∧ r = ∑ k, |c k| * simpleNorm (v k)}).Nonempty := by
        rintro ⟨r, m, c, v, hbζ, _⟩
        apply hne
        refine ⟨∑ k, |b⁻¹ * c k| * simpleNorm (v k), m, fun k => b⁻¹ * c k, v, ?_, rfl⟩
        calc ζ = b⁻¹ • (b • ζ) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
          _ = ∑ k, (b⁻¹ * c k) • ExteriorAlgebra.ιMulti ℝ p (v k) := by
              rw [hbζ, Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [mul_smul]
      have h0b : mass p (b • ζ) = 0 := by
        unfold mass; rw [Set.not_nonempty_iff_eq_empty.mp hne_b, Real.sInf_empty]
      rw [h0, h0b, mul_zero]
  apply le_antisymm (hle a ξ ha)
  have := hle a⁻¹ (a • ξ) (inv_ne_zero ha)
  rw [smul_smul, inv_mul_cancel₀ ha, one_smul, abs_inv] at this
  have hpos : 0 < |a| := abs_pos.mpr ha
  calc |a| * mass p ξ ≤ |a| * (|a|⁻¹ * mass p (a • ξ)) := mul_le_mul_of_nonneg_left this hpos.le
    _ = mass p (a • ξ) := by rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

private lemma mass_contract_le (e : V) (he : ‖e‖ = 1) (p : ℕ) (ξ : ExteriorAlgebra ℝ V)
    (hne : ({r : ℝ | ∃ (m : ℕ) (c : Fin m → ℝ) (v : Fin m → Fin (p + 1) → V),
      ξ = ∑ k, c k • ExteriorAlgebra.ιMulti ℝ (p + 1) (v k) ∧
      r = ∑ k, |c k| * simpleNorm (v k)}).Nonempty) :
    mass p (contract e ξ) ≤ mass (p + 1) ξ := by
  unfold mass
  apply le_csInf hne
  rintro r ⟨m, c, v, hξ, rfl⟩
  have hstep : ∀ k : Fin m, ∃ (d : ℝ) (w : Fin p → V),
      contract e (ExteriorAlgebra.ιMulti ℝ (p + 1) (v k)) = d • ExteriorAlgebra.ιMulti ℝ p w ∧
      |d| * simpleNorm w ≤ simpleNorm (v k) :=
    fun k => contract_ιMulti_simple_bound e he (v k)
  choose d w hdw hnorm using hstep
  have hdec : contract e ξ = ∑ k, (c k * d k) • ExteriorAlgebra.ιMulti ℝ p (w k) := by
    rw [hξ, contract_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [contract_smul, hdw k, smul_smul]
  refine (mass_le_of_decomp (p := p) (fun k => c k * d k) w hdec).trans ?_
  refine Finset.sum_le_sum fun k _ => ?_
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hnorm k) (abs_nonneg _)

private lemma decomp_nonempty_mul {S T : Submodule ℝ V} {p q : ℕ}
    (c : ℝ) (v : Fin p → V) {η : ExteriorAlgebra ℝ V} (hη : IsPVectorOf T q η) :
    ({r : ℝ | ∃ (m : ℕ) (a : Fin m → ℝ) (u : Fin m → Fin (p + q) → V),
      (c • ExteriorAlgebra.ιMulti ℝ p v) * η = ∑ k, a k • ExteriorAlgebra.ιMulti ℝ (p + q) (u k) ∧
      r = ∑ k, |a k| * simpleNorm (u k)}).Nonempty := by
  obtain ⟨m, d, w, _, rfl⟩ := hη
  refine ⟨∑ k, |c * d k| * simpleNorm (Fin.append v (w k)), m, fun k => c * d k,
    fun k => Fin.append v (w k), ?_, rfl⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, ιMulti_mul_ιMulti]

private lemma map_ιMulti (f : V →ₗ[ℝ] V) (p : ℕ) (v : Fin p → V) :
    ExteriorAlgebra.map f (ExteriorAlgebra.ιMulti ℝ p v) =
      ExteriorAlgebra.ιMulti ℝ p (fun i => f (v i)) := by
  induction p with
  | zero => simp [ExteriorAlgebra.ιMulti_zero_apply]
  | succ p ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply,
      map_mul, ih]
    have hι : ExteriorAlgebra.map f (ExteriorAlgebra.ι ℝ (v 0)) = ExteriorAlgebra.ι ℝ (f (v 0)) := by
      simp [ExteriorAlgebra.map]; rfl
    rw [hι]
    rfl

/-- Orthogonal projection onto the hyperplane `{e}ᗮ` does not increase `simpleNorm`. -/
private lemma simpleNorm_proj_hyperplane_le (e : V) (he : ‖e‖ = 1) {q : ℕ} (u : Fin q → V) :
    simpleNorm (fun i => u i - inner ℝ e (u i) • e) ≤ simpleNorm u := by
  let w : Fin q → V := fun i => u i - inner ℝ e (u i) • e
  have hw_orth : ∀ i, inner ℝ e (w i) = 0 := by
    intro i
    simp only [w, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      he, one_pow, mul_one, sub_self]
  by_cases hz : ∀ i : Fin q, inner ℝ e (u i) = 0
  · have : w = u := by ext i; simp [w, hz i]
    exact le_of_eq (congrArg simpleNorm this)
  · push Not at hz
    obtain ⟨i0, hi0⟩ := hz
    cases q with
    | zero => simp [simpleNorm]
    | succ q =>
      let σ : Equiv.Perm (Fin (q + 1)) := Equiv.swap 0 i0
      let u1 : Fin (q + 1) → V := u ∘ σ
      have hu1_0 : inner ℝ e (u1 0) ≠ 0 := by simpa [u1, σ] using hi0
      let α : Fin q → ℝ := fun j => inner ℝ e (u1 j.succ) / inner ℝ e (u1 0)
      let u2 : Fin (q + 1) → V := elimZero u1 α
      have hdet_u : (gramMat u).det = (gramMat u2).det := by
        rw [det_gramMat_elimZero, det_gramMat_perm]
      let r : V := w (σ 0)
      have hre : inner ℝ e r = 0 := hw_orth (σ 0)
      have hw_elim : elimZero (w ∘ σ) α = Fin.cons r (fun j => u2 j.succ) := by
        ext i
        cases i using Fin.cases with
        | zero => simp [elimZero, r]
        | succ j =>
          simp only [elimZero, Fin.cons_succ, Function.comp_apply, w, u1, α, smul_sub, smul_smul]
          have hc : inner ℝ e (u (σ j.succ)) / inner ℝ e (u (σ 0)) * inner ℝ e (u (σ 0)) =
              inner ℝ e (u (σ j.succ)) := div_mul_cancel₀ _ hu1_0
          rw [hc]
          simp only [u2, elimZero, Fin.cons_succ, u1, α]
          abel
      let M : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ := gramMat (Fin.cons r (fun j => u2 j.succ))
      have hdet_w : (gramMat w).det = M.det := by
        rw [← det_gramMat_perm w σ, ← det_gramMat_elimZero (w ∘ σ) α, hw_elim]
      rw [simpleNorm_eq_sqrt_det, simpleNorm_eq_sqrt_det, hdet_w, hdet_u]
      apply Real.sqrt_le_sqrt
      have hu2_0 : u2 0 = r + inner ℝ e (u1 0) • e := by
        simp [u2, elimZero, r, w, u1]
      have hu2_succ_orth : ∀ j : Fin q, inner ℝ e (u2 j.succ) = 0 := by
        intro j
        simp only [u2, elimZero, Fin.cons_succ, α, inner_sub_right, inner_smul_right]
        field_simp [hu1_0]; ring
      have hnorm : inner ℝ (u2 0) (u2 0) = inner ℝ r r + inner ℝ e (u1 0) ^ 2 := by
        have her : inner ℝ r e = 0 := by rw [real_inner_comm]; exact hre
        have hee : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
        rw [hu2_0, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, hre, her, hee]
        ring
      have hupd : gramMat u2 = M.updateRow 0 (M 0 + inner ℝ e (u1 0) ^ 2 • Pi.single 0 1) := by
        ext i j
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero =>
            simp [M, gramMat]
            simpa only [real_inner_self_eq_norm_sq] using hnorm
          | succ j =>
            simp [M, gramMat, hu2_0, inner_add_left, inner_smul_left, hu2_succ_orth j]
        | succ i =>
          cases j using Fin.cases with
          | zero =>
            simp [M, gramMat, hu2_0, inner_add_right, inner_smul_right]
            right
            rw [real_inner_comm]
            exact hu2_succ_orth i
          | succ j => simp [M, gramMat]
      rw [hupd, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
      have hsub_nn : 0 ≤ (M.updateRow 0 (Pi.single 0 1)).det := by
        rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (q + 1))]
        · simp [M, gramMat]; exact det_gramMat_nonneg _
        · intro j _ hj0; simp [hj0]
        · simp
      linarith [mul_nonneg (sq_nonneg (inner ℝ e (u1 0))) hsub_nn]

/-- For a finite-dimensional subspace `T`, projecting any `q`-vector decomposition in `V` onto `T`
does not increase the total norm (by iterating hyperplane projections along an orthonormal basis of `Tᗮ`). -/
private lemma mass_simple_mul_le [FiniteDimensional ℝ V] {S T : Submodule ℝ V} (hST : S ⟂ T)
    {p q : ℕ} (c : ℝ) (v : Fin p → V) (hv : ∀ i, v i ∈ S)
    {η : ExteriorAlgebra ℝ V} (hη : IsPVectorOf T q η) :
    mass (p + q) ((c • ExteriorAlgebra.ιMulti ℝ p v) * η) ≤ |c| * simpleNorm v * mass q η := by
  have hne : ({r : ℝ | ∃ (m : ℕ) (a : Fin m → ℝ) (u : Fin m → Fin q → V),
      η = ∑ k, a k • ExteriorAlgebra.ιMulti ℝ q (u k) ∧
      r = ∑ k, |a k| * simpleNorm (u k)}).Nonempty := by
    obtain ⟨m, d, w, _, rfl⟩ := hη
    exact ⟨∑ k, |d k| * simpleNorm (w k), m, d, w, rfl, rfl⟩
  by_cases hcz : c = 0
  · subst hcz; simp [mass_zero]
  by_cases hvz : simpleNorm v = 0
  · obtain ⟨m, d, w, hw, rfl⟩ := hη
    have hdec : (c • ExteriorAlgebra.ιMulti ℝ p v) * (∑ k, d k • ExteriorAlgebra.ιMulti ℝ q (w k)) =
        ∑ k, (c * d k) • ExteriorAlgebra.ιMulti ℝ (p + q) (Fin.append v (w k)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, ιMulti_mul_ιMulti]
    have hle := mass_le_of_decomp (p := p + q) (fun k => c * d k) (fun k => Fin.append v (w k)) hdec
    have h0 : ∑ k, |c * d k| * simpleNorm (Fin.append v (w k)) = 0 := by
      apply Finset.sum_eq_zero; intro k _
      rw [simpleNorm_append_of_orth hST v (w k) hv (hw k), hvz, zero_mul, mul_zero]
    rw [h0] at hle; rw [hvz, mul_zero, zero_mul]; exact hle
  have hpos : 0 < |c| * simpleNorm v :=
    mul_pos (abs_pos.mpr hcz) (lt_of_le_of_ne (simpleNorm_nonneg v) (Ne.symm hvz))
  rw [← div_le_iff₀' hpos]
  unfold mass
  apply le_csInf hne
  rintro r ⟨m, a, u, hηu, rfl⟩
  rw [div_le_iff₀' hpos]
  -- Project each u k onto T by repeatedly projecting out an orthonormal basis of Tᗮ
  have hproj : ∀ (K : Submodule ℝ V) (hTK : T ≤ Kᗮ) (m' : ℕ) (a' : Fin m' → ℝ) (u' : Fin m' → Fin q → V),
      η = ∑ k, a' k • ExteriorAlgebra.ιMulti ℝ q (u' k) →
      ∃ (u'' : Fin m' → Fin q → V), (∀ k i, u'' k i ∈ Kᗮ) ∧
        η = ∑ k, a' k • ExteriorAlgebra.ιMulti ℝ q (u'' k) ∧
        ∑ k, |a' k| * simpleNorm (u'' k) ≤ ∑ k, |a' k| * simpleNorm (u' k) := by
    intro K
    -- Induction on finrank K
    have haux : ∀ (d : ℕ) (K : Submodule ℝ V), Module.finrank ℝ K = d → T ≤ Kᗮ →
        ∀ (m' : ℕ) (a' : Fin m' → ℝ) (u' : Fin m' → Fin q → V),
        η = ∑ k, a' k • ExteriorAlgebra.ιMulti ℝ q (u' k) →
        ∃ (u'' : Fin m' → Fin q → V), (∀ k i, u'' k i ∈ Kᗮ) ∧
          η = ∑ k, a' k • ExteriorAlgebra.ιMulti ℝ q (u'' k) ∧
          ∑ k, |a' k| * simpleNorm (u'' k) ≤ ∑ k, |a' k| * simpleNorm (u' k) := by
      intro d
      induction d with
      | zero =>
        intro K hK _ m' a' u' hηu'
        have hKbot : K = ⊥ := Submodule.finrank_eq_zero.mp hK
        refine ⟨u', fun k i => ?_, hηu', le_rfl⟩
        rw [hKbot]; simp
      | succ d ih =>
        intro K hK hTK m' a' u' hηu'
        have hK_nt : ∃ x ∈ K, x ≠ 0 := by
          by_contra hall; push Not at hall
          have hbot : K = ⊥ := eq_bot_iff.mpr (fun x hx => hall x hx)
          rw [hbot, finrank_bot] at hK; omega
        obtain ⟨x, hxK, hx0⟩ := hK_nt
        let e : V := ‖x‖⁻¹ • x
        have he_norm : ‖e‖ = 1 := by
          simp [e, norm_smul, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx0)),
            inv_mul_cancel₀ (norm_pos_iff.mpr hx0).ne']
        have he_K : e ∈ K := K.smul_mem _ hxK
        let π : V →ₗ[ℝ] V := LinearMap.id - (innerSL ℝ e).toLinearMap.smulRight e
        have hπ_apply : ∀ y : V, π y = y - inner ℝ e y • e := fun _ => rfl
        have hπ_fix_T : ∀ y ∈ T, π y = y := by
          intro y hy
          have h0 : inner ℝ e y = 0 := hTK hy e he_K
          simp [hπ_apply, h0]
        let K' : Submodule ℝ V := K ⊓ (Submodule.span ℝ {e})ᗮ
        have hK'_le : K' < K := by
          refine lt_of_le_of_ne inf_le_left ?_
          intro heq
          have : e ∈ (Submodule.span ℝ {e})ᗮ := (heq ▸ he_K).2
          have h0 : inner ℝ e e = 0 := this e (Submodule.mem_span_singleton_self e)
          rw [real_inner_self_eq_norm_sq, he_norm, one_pow] at h0
          norm_num at h0
        have hK_dim : Module.finrank ℝ K' = d := by
          have hlt : Module.finrank ℝ K' < Module.finrank ℝ K := Submodule.finrank_lt_finrank_of_lt hK'_le
          have hge : d ≤ Module.finrank ℝ K' := by
            have hsum : Module.finrank ℝ K' + Module.finrank ℝ (Submodule.span ℝ {e}) ≥ Module.finrank ℝ K := by
              have := Submodule.finrank_sup_add_finrank_inf_eq K (Submodule.span ℝ {e})ᗮ
              have hsup : K ⊔ (Submodule.span ℝ {e})ᗮ = ⊤ := by
                apply eq_top_iff.mpr
                intro y _
                have hy1 : inner ℝ e y • e ∈ K := K.smul_mem _ he_K
                have hy2 : y - inner ℝ e y • e ∈ (Submodule.span ℝ {e})ᗮ := by
                  intro z hz
                  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz
                  simp only [inner_smul_left, inner_sub_right, inner_smul_right,
                    real_inner_self_eq_norm_sq, he_norm, one_pow, mul_one]; ring
                rw [show y = inner ℝ e y • e + (y - inner ℝ e y • e) by abel]
                exact Submodule.add_mem_sup hy1 hy2
              have hcod : Module.finrank ℝ (Submodule.span ℝ {e})ᗮ +
                  Module.finrank ℝ (Submodule.span ℝ {e}) = Module.finrank ℝ V := by
                exact (Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {e})).trans rfl |> fun h => by linarith
              have htop : Module.finrank ℝ (⊤ : Submodule ℝ V) = Module.finrank ℝ V := finrank_top ℝ V
              rw [hsup, htop] at this
              linarith
            have hsp : Module.finrank ℝ (Submodule.span ℝ {e}) = 1 :=
              finrank_span_singleton (by intro h; rw [h, norm_zero] at he_norm; norm_num at he_norm)
            omega
          omega
        have hTK' : T ≤ K'ᗮ := fun y hy z hz => hTK hy z hz.1
        have hπ_η : ExteriorAlgebra.map π η = η := by
          obtain ⟨m0, d0, w0, hw0, rfl⟩ := hη
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_smul, map_ιMulti]
          congr 2; ext i; exact hπ_fix_T (w0 k i) (hw0 k i)
        have hη_proj : η = ∑ k, a' k • ExteriorAlgebra.ιMulti ℝ q (fun i => π (u' k i)) := by
          rw [← hπ_η, hηu', map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_smul, map_ιMulti]
        obtain ⟨u'', hu''_K', hη_u'', hnorm_u''⟩ := ih K' hK_dim hTK' m' a' (fun k i => π (u' k i)) hη_proj
        have hnorm_step : ∑ k, |a' k| * simpleNorm (fun i => π (u' k i)) ≤ ∑ k, |a' k| * simpleNorm (u' k) :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (simpleNorm_proj_hyperplane_le e he_norm (u' k)) (abs_nonneg _)
        -- Project u'' once more? No, u'' ∈ K'ᗮ = (K ∩ eᗮ)ᗮ, project out e to land in Kᗮ!
        let u''' : Fin m' → Fin q → V := fun k i => π (u'' k i)
        refine ⟨u''', fun k i => ?_, ?_, ?_⟩
        · intro z hz
          have hz_dec : z = inner ℝ e z • e + (z - inner ℝ e z • e) := by abel
          have hz' : z - inner ℝ e z • e ∈ K' := by
            refine ⟨K.sub_mem hz (K.smul_mem _ he_K), ?_⟩
            intro w hw
            obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hw
            simp [inner_smul_left, inner_sub_right, inner_smul_right,
              he_norm]; ring
          have h1 : inner ℝ e (π (u'' k i)) = 0 := by
            simp [hπ_apply, inner_sub_right, inner_smul_right,
              real_inner_self_eq_norm_sq, he_norm]
          have h2 : inner ℝ (z - inner ℝ e z • e) (π (u'' k i)) = 0 := by
            rw [hπ_apply, inner_sub_right, inner_smul_right,
              real_inner_comm e (z - inner ℝ e z • e),
              (by simp [inner_sub_right, inner_smul_right, he_norm] :
                inner ℝ e (z - inner ℝ e z • e) = 0),
              mul_zero, sub_zero]
            exact hu''_K' k i _ hz'
          rw [hz_dec, inner_add_left, inner_smul_left, RCLike.conj_to_real]
          dsimp only [u''']
          rw [h1, h2]; ring
        · rw [← hπ_η, hη_u'', map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_smul, map_ιMulti]
        · refine (Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (simpleNorm_proj_hyperplane_le e he_norm (u'' k)) (abs_nonneg _)).trans
            (hnorm_u''.trans hnorm_step)
    exact fun hTK m' a' u' hηu' => haux (Module.finrank ℝ K) K rfl hTK m' a' u' hηu'
  obtain ⟨uT, huT_orth, hη_uT, hnorm_uT⟩ := hproj Tᗮ (by
    intro y hy z hz; rw [real_inner_comm]; exact hz y hy) m a u hηu
  have huT : ∀ k i, uT k i ∈ T := fun k i => by
    have := huT_orth k i
    rwa [Submodule.orthogonal_orthogonal] at this
  have hdec : (c • ExteriorAlgebra.ιMulti ℝ p v) * η =
      ∑ k, (c * a k) • ExteriorAlgebra.ιMulti ℝ (p + q) (Fin.append v (uT k)) := by
    rw [hη_uT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ιMulti_mul_ιMulti]
  calc mass (p + q) ((c • ExteriorAlgebra.ιMulti ℝ p v) * η)
      ≤ ∑ k, |c * a k| * simpleNorm (Fin.append v (uT k)) :=
        mass_le_of_decomp (p := p + q) (fun k => c * a k) (fun k => Fin.append v (uT k)) hdec
    _ = |c| * simpleNorm v * ∑ k, |a k| * simpleNorm (uT k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [abs_mul, simpleNorm_append_of_orth hST v (uT k) hv (huT k)]; ring
    _ ≤ |c| * simpleNorm v * ∑ k, |a k| * simpleNorm (u k) :=
        mul_le_mul_of_nonneg_left hnorm_uT hpos.le

private lemma mass_simple_mul_ge {S T : Submodule ℝ V} (hST : S ⟂ T)
    {p q : ℕ} (c : ℝ) (v : Fin p → V) (hv : ∀ i, v i ∈ S)
    {η : ExteriorAlgebra ℝ V} (hη : IsPVectorOf T q η) :
    |c| * simpleNorm v * mass q η ≤ mass (p + q) ((c • ExteriorAlgebra.ιMulti ℝ p v) * η) := by
  induction p generalizing c η with
  | zero =>
    have h1 : ExteriorAlgebra.ιMulti ℝ 0 v = 1 := by simp [ExteriorAlgebra.ιMulti_zero_apply]
    have h2 : simpleNorm v = 1 := by simp [simpleNorm]
    rw [h1, h2, mul_one, smul_mul_assoc, one_mul, Nat.zero_add, mass_smul]
  | succ p ih =>
    by_cases hv0 : v 0 = 0
    · have hsn : simpleNorm v = 0 := by
        rw [simpleNorm_eq_sqrt_det]
        have hrow : gramMat v 0 = 0 := by ext j; simp [gramMat, hv0]
        rw [Matrix.det_eq_zero_of_row_eq_zero 0 (fun j => by simp [gramMat, hv0]), Real.sqrt_zero]
      rw [hsn, mul_zero, zero_mul]
      exact mass_nonneg _ _
    · have hnorm_pos : 0 < ‖v 0‖ := norm_pos_iff.mpr hv0
      let e : V := ‖v 0‖⁻¹ • v 0
      have he_norm : ‖e‖ = 1 := by
        simp [e, norm_smul, abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
      have he_S : e ∈ S := S.smul_mem _ (hv 0)
      let v' : Fin p → V := fun j => v j.succ - inner ℝ e (v j.succ) • e
      have hv'_S : ∀ j, v' j ∈ S := fun j => S.sub_mem (hv j.succ) (S.smul_mem _ he_S)
      have hv'_orth : ∀ j, inner ℝ e (v' j) = 0 := by
        intro j
        simp only [v', inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
          he_norm, one_pow, mul_one, sub_self]
      have hv_eq : ExteriorAlgebra.ιMulti ℝ (p + 1) v =
          ‖v 0‖ • (ExteriorAlgebra.ι ℝ e * ExteriorAlgebra.ιMulti ℝ p v') := by
        have hcons : ExteriorAlgebra.ιMulti ℝ (p + 1) (elimZero v (fun j => inner ℝ e (v j.succ) * ‖v 0‖⁻¹)) =
            ExteriorAlgebra.ιMulti ℝ (p + 1) v := ιMulti_elimZero v _
        rw [← hcons]
        have hfun : (fun j : Fin p => elimZero v (fun j => inner ℝ e (v j.succ) * ‖v 0‖⁻¹) j.succ) = v' := by
          ext j; simp [elimZero, v', e, mul_smul]
        rw [ExteriorAlgebra.ιMulti_succ_apply]
        have htail : Matrix.vecTail (elimZero v (fun j => inner ℝ e (v j.succ) * ‖v 0‖⁻¹)) = v' := hfun
        rw [htail]
        have hv0_eq : elimZero v (fun j => inner ℝ e (v j.succ) * ‖v 0‖⁻¹) 0 = ‖v 0‖ • e := by
          simp [elimZero, e, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
        rw [hv0_eq, map_smul, smul_mul_assoc]
      have hsn_eq : simpleNorm v = ‖v 0‖ * simpleNorm v' := by
        have hdet := det_gramMat_elimZero v (fun j => inner ℝ e (v j.succ) * ‖v 0‖⁻¹)
        rw [simpleNorm_eq_sqrt_det, simpleNorm_eq_sqrt_det, ← hdet]
        have hblk : gramMat (elimZero v (fun j => inner ℝ e (v j.succ) * ‖v 0‖⁻¹)) =
            gramMat (Fin.cons (‖v 0‖ • e) v') := by
          congr 1; ext i
          cases i using Fin.cases with
          | zero => simp [elimZero, e, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
          | succ i => simp [elimZero, v', e, mul_smul]
        rw [hblk]
        have hrow0 : ∀ j : Fin p, inner ℝ (‖v 0‖ • e) (v' j) = 0 := by
          intro j; simp [inner_smul_left, hv'_orth j]
        have hcol0 : ∀ j : Fin p, inner ℝ (v' j) (‖v 0‖ • e) = 0 := by
          intro j; rw [real_inner_comm]; exact hrow0 j
        have hdet_exp : (gramMat (Fin.cons (‖v 0‖ • e) v')).det = ‖v 0‖ ^ 2 * (gramMat v').det := by
          rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (p + 1))]
          · simp [gramMat, he_norm, norm_smul]
            left
            congr 1
          · intro j _ hj0
            cases j using Fin.cases with
            | zero => exact absurd rfl hj0
            | succ j => simp [gramMat, hrow0 j]
          · simp
        rw [hdet_exp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnorm_pos.le]
      have hcont_η : contract e η = 0 := by
        obtain ⟨m, d, w, hw, rfl⟩ := hη
        rw [contract_sum]
        apply Finset.sum_eq_zero
        intro k _
        rw [contract_smul, contract_ιMulti_eq_zero e q (w k)
          (fun j => by rw [real_inner_comm]; exact hST he_S (w k j) (hw k j)), smul_zero]
      have hcont_lhs : contract e ((c • ExteriorAlgebra.ιMulti ℝ (p + 1) v) * η) =
          ((c * ‖v 0‖) • ExteriorAlgebra.ιMulti ℝ p v') * η := by
        rw [hv_eq, smul_smul, smul_mul_assoc, contract_smul, mul_assoc]
        rw [contract_ι_mul_of_orth e he_norm (ExteriorAlgebra.ιMulti ℝ p v' * η) (by
          rw [contract_mul, contract_ιMulti_eq_zero e p v' hv'_orth, hcont_η,
            zero_mul, mul_zero, add_zero])]
        rw [smul_mul_assoc]
      have hne := decomp_nonempty_mul (S := S) c v hη
      have hne' : ({r : ℝ | ∃ (m : ℕ) (a : Fin m → ℝ) (u : Fin m → Fin (p + q + 1) → V),
          (c • ExteriorAlgebra.ιMulti ℝ (p + 1) v) * η =
            ∑ k, a k • ExteriorAlgebra.ιMulti ℝ (p + q + 1) (u k) ∧
          r = ∑ k, |a k| * simpleNorm (u k)}).Nonempty := by
        obtain ⟨r, m, a, u, heq, hr⟩ := hne
        have heq_n : p + 1 + q = p + q + 1 := Nat.succ_add p q
        let u' : Fin m → Fin (p + q + 1) → V := fun k i => u k (i.cast heq_n.symm)
        refine ⟨r, m, a, u', ?_, ?_⟩
        · rw [heq]
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          exact (by
            have hcast : ∀ (n1 n2 : ℕ) (hn : n1 = n2) (f : Fin n1 → V),
                ExteriorAlgebra.ιMulti ℝ n1 f =
                ExteriorAlgebra.ιMulti ℝ n2 (fun i => f (i.cast hn.symm)) := by
              rintro n _ rfl f; rfl
            exact hcast (p + 1 + q) (p + q + 1) heq_n (u k))
        · rw [hr]
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          have hcast : ∀ (n1 n2 : ℕ) (hn : n1 = n2) (f : Fin n1 → V),
              simpleNorm f = simpleNorm (fun i => f (i.cast hn.symm)) := by
            rintro n _ rfl f; rfl
          exact hcast (p + 1 + q) (p + q + 1) heq_n (u k)
      have hstep := mass_contract_le e he_norm (p + q) ((c • ExteriorAlgebra.ιMulti ℝ (p + 1) v) * η) hne'
      rw [hcont_lhs] at hstep
      have hih := ih (c * ‖v 0‖) v' hv'_S hη
      calc |c| * simpleNorm v * mass q η
          = |c * ‖v 0‖| * simpleNorm v' * mass q η := by
              rw [hsn_eq, abs_mul, abs_of_pos hnorm_pos]; ring
        _ ≤ mass (p + q) (((c * ‖v 0‖) • ExteriorAlgebra.ιMulti ℝ p v') * η) := hih
        _ ≤ mass ((p + q) + 1) ((c • ExteriorAlgebra.ιMulti ℝ (p + 1) v) * η) := hstep
        _ = mass (p + 1 + q) ((c • ExteriorAlgebra.ιMulti ℝ (p + 1) v) * η) := by
              congr 1; omega

private lemma mass_simple_eq {S : Submodule ℝ V} {p : ℕ}
    (c : ℝ) (v : Fin p → V) (hv : ∀ i, v i ∈ S) :
    mass p (c • ExteriorAlgebra.ιMulti ℝ p v) = |c| * simpleNorm v := by
  have hle : mass p (c • ExteriorAlgebra.ιMulti ℝ p v) ≤ |c| * simpleNorm v := mass_simple_le c v
  have h1 : IsPVectorOf (⊥ : Submodule ℝ V) 0 (1 : ExteriorAlgebra ℝ V) :=
    ⟨1, fun _ => 1, fun _ => Fin.elim0, fun _ i => Fin.elim0 i, by
      simp [ExteriorAlgebra.ιMulti_zero_apply]⟩
  have hge := mass_simple_mul_ge (V := V) (S := S) (T := ⊥) (by intro x _ y hy; rw [hy]; simp) c v hv h1
  have hm1 : mass 0 (1 : ExteriorAlgebra ℝ V) = 1 := by
    apply le_antisymm
    · simpa [simpleNorm] using mass_simple_le (V := V) (p := 0) (1 : ℝ) Fin.elim0
    · have h0 : ∀ (m : ℕ) (a : Fin m → ℝ) (u : Fin m → Fin 0 → V),
          (1 : ExteriorAlgebra ℝ V) = ∑ k, a k • ExteriorAlgebra.ιMulti ℝ 0 (u k) →
          1 ≤ ∑ k, |a k| * simpleNorm (u k) := by
        intro m a u hsum
        have heq : (1 : ℝ) = ∑ k, a k := by
          let ε : ExteriorAlgebra ℝ V →ₐ[ℝ] ℝ :=
            ExteriorAlgebra.lift ℝ ⟨0, fun _ => by simp⟩
          have h := congrArg ε hsum
          simp only [map_one, map_sum, map_smul, smul_eq_mul, ExteriorAlgebra.ιMulti_zero_apply, mul_one] at h
          exact h
        calc (1 : ℝ) = |∑ k, a k| := by rw [← heq]; simp
          _ ≤ ∑ k, |a k| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ k, |a k| * simpleNorm (u k) := by simp [simpleNorm]
      unfold mass
      apply le_csInf
      · exact ⟨1, 1, fun _ => 1, fun _ => Fin.elim0, by simp [ExteriorAlgebra.ιMulti_zero_apply], by simp [simpleNorm]⟩
      · rintro r ⟨m, a, u, hsum, rfl⟩
        exact h0 m a u hsum
  rw [hm1, mul_one, mul_one, Nat.add_zero] at hge
  exact le_antisymm hle hge

private lemma mass_simple_mul_eq [FiniteDimensional ℝ V] {S T : Submodule ℝ V} (hST : S ⟂ T)
    {p q : ℕ} (c : ℝ) (v : Fin p → V) (hv : ∀ i, v i ∈ S)
    {η : ExteriorAlgebra ℝ V} (hη : IsPVectorOf T q η) :
    mass (p + q) ((c • ExteriorAlgebra.ιMulti ℝ p v) * η) =
      mass p (c • ExteriorAlgebra.ιMulti ℝ p v) * mass q η := by
  rw [mass_simple_eq c v hv]
  exact le_antisymm (mass_simple_mul_le hST c v hv hη) (mass_simple_mul_ge hST c v hv hη)

end MassTools

theorem OMA.solution : OMA.R_mo_364707_R1_H2_R1.H1 := by
  intro V _ _ _ S T hST p q ξ η hξ hη hsimp _
  rcases hsimp with ⟨c, v, hv, rfl⟩ | ⟨d, w, hw, rfl⟩
  · exact mass_simple_mul_eq hST c v hv hη
  · have hcomm := PVector_mul_comm hξ hη
    have hsign_abs : |(-1 : ℝ) ^ (p * q)| = 1 := by
      simp [abs_pow]
    calc mass (p + q) (ξ * (d • ExteriorAlgebra.ιMulti ℝ q w))
        = mass (p + q) ((-1 : ℝ) ^ (p * q) • ((d • ExteriorAlgebra.ιMulti ℝ q w) * ξ)) := by
            rw [hcomm]
      _ = mass (q + p) ((d • ExteriorAlgebra.ιMulti ℝ q w) * ξ) := by
            rw [mass_smul, hsign_abs, one_mul, Nat.add_comm]
      _ = mass q (d • ExteriorAlgebra.ιMulti ℝ q w) * mass p ξ :=
            mass_simple_mul_eq hST.symm d w hw hξ
      _ = mass p ξ * mass q (d • ExteriorAlgebra.ιMulti ℝ q w) := mul_comm _ _
