import OMAStatements.S_mo_244249

open scoped Manifold ContDiff Bundle ComplexConjugate
open Bundle

noncomputable section

section

open scoped Manifold ContDiff Bundle ComplexConjugate
open Bundle

namespace P

/-! ### The even Grassmann ring -/

abbrev Lam (N : ℕ) := ExteriorAlgebra ℂ (Fin N → ℂ)

def gens (N : ℕ) : Set (Lam N) :=
  {x | ∃ u v : Fin N → ℂ, x = ExteriorAlgebra.ι ℂ u * ExteriorAlgebra.ι ℂ v}

theorem iota_swap {N : ℕ} (u v : Fin N → ℂ) :
    ExteriorAlgebra.ι ℂ u * ExteriorAlgebra.ι ℂ v
      = -(ExteriorAlgebra.ι ℂ v * ExteriorAlgebra.ι ℂ u) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap u v)

theorem gens_comm (N : ℕ) : ∀ a ∈ gens N, ∀ b ∈ gens N, a * b = b * a := by
  rintro _ ⟨u, v, rfl⟩ _ ⟨a, b, rfl⟩
  have h1 := iota_swap (N := N) v a
  have h2 := iota_swap (N := N) u a
  have h3 := iota_swap (N := N) v b
  have h4 := iota_swap (N := N) u b
  generalize ExteriorAlgebra.ι ℂ u = u at *
  generalize ExteriorAlgebra.ι ℂ v = v at *
  generalize ExteriorAlgebra.ι ℂ a = a at *
  generalize ExteriorAlgebra.ι ℂ b = b at *
  calc u * v * (a * b) = u * (v * a) * b := by simp only [mul_assoc]
    _ = -((u * a) * (v * b)) := by rw [h1]; simp only [mul_assoc, mul_neg, neg_mul]
    _ = -((a * u) * (b * v)) := by rw [h2, h3]; simp only [neg_mul_neg]
    _ = -(a * (u * b) * v) := by simp only [mul_assoc]
    _ = a * b * (u * v) := by rw [h4]; simp only [mul_assoc, mul_neg, neg_mul, neg_neg]

def GR (N : ℕ) : Type := ↥(Algebra.adjoin ℂ (gens N))

instance (N : ℕ) : CommRing (GR N) :=
  { (inferInstance : Ring ↥(Algebra.adjoin ℂ (gens N))) with
    mul_comm := (Algebra.isMulCommutative_adjoin ℂ (gens_comm N)).is_comm.comm }

instance (N : ℕ) : Algebra ℂ (GR N) := inferInstanceAs (Algebra ℂ ↥(Algebra.adjoin ℂ (gens N)))

def valL (N : ℕ) : GR N →ₐ[ℂ] Lam N := (Algebra.adjoin ℂ (gens N)).val

theorem valL_inj (N : ℕ) : Function.Injective (valL N) := Subtype.val_injective

def EE {N : ℕ} (u v : Fin N → ℂ) : GR N :=
  ⟨ExteriorAlgebra.ι ℂ u * ExteriorAlgebra.ι ℂ v, Algebra.subset_adjoin ⟨u, v, rfl⟩⟩

theorem valL_EE {N : ℕ} (u v : Fin N → ℂ) :
    valL N (EE u v) = ExteriorAlgebra.ι ℂ u * ExteriorAlgebra.ι ℂ v := rfl

def E {N : ℕ} (a b : Fin N) : GR N := EE (Pi.single a 1) (Pi.single b 1)

theorem E_anti {N : ℕ} (a b : Fin N) : E a b = -E b a := by
  apply valL_inj
  rw [map_neg, E, E, valL_EE, valL_EE, iota_swap]

theorem E_swap {N : ℕ} (a b c d : Fin N) : E a b * E c d = -(E a c * E b d) := by
  apply valL_inj
  have h1 := iota_swap (N := N) (Pi.single b 1) (Pi.single c 1)
  simp only [map_neg, map_mul, E, valL_EE]
  generalize ExteriorAlgebra.ι ℂ (Pi.single a 1 : Fin N → ℂ) = a at *
  generalize ExteriorAlgebra.ι ℂ (Pi.single b 1 : Fin N → ℂ) = b at *
  generalize ExteriorAlgebra.ι ℂ (Pi.single c 1 : Fin N → ℂ) = c at *
  generalize ExteriorAlgebra.ι ℂ (Pi.single d 1 : Fin N → ℂ) = d at *
  calc a * b * (c * d) = a * (b * c) * d := by simp only [mul_assoc]
    _ = _ := by rw [h1]; simp only [mul_assoc, mul_neg, neg_mul]

def topL (N : ℕ) : Lam N →ₗ[ℂ] ℂ :=
  ExteriorAlgebra.liftAlternating (R := ℂ) (M := Fin N → ℂ) (N := ℂ)
    fun i => if h : i = N then h ▸ (Matrix.detRowAlternating (R := ℂ) (n := Fin N)) else 0

theorem topL_mul {N : ℕ} (v : Fin N → Fin N → ℂ) :
    topL N (ExteriorAlgebra.ιMulti ℂ N v) = Matrix.det (Matrix.of v) := by
  rw [topL, ExteriorAlgebra.liftAlternating_apply_ιMulti]
  simp [Matrix.detRowAlternating]
  rfl

def top (N : ℕ) : GR N →ₗ[ℂ] ℂ := (topL N).comp (valL N).toLinearMap

theorem top_apply {N : ℕ} (x : GR N) : top N x = topL N (valL N x) := rfl

theorem prod_EE {N r : ℕ} (v : Fin (r * 2) → Fin N → ℂ) :
    valL N (∏ j : Fin r, EE (v (finProdFinEquiv (j, 0))) (v (finProdFinEquiv (j, 1))))
      = ExteriorAlgebra.ιMulti ℂ (r * 2) v := by
  rw [ExteriorAlgebra.ιMulti_apply, List.ofFn_mul, List.prod_flatten, ← List.prod_ofFn,
    map_list_prod, List.map_ofFn, List.map_ofFn]
  apply congrArg
  apply congrArg
  funext j
  simp only [Function.comp, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    valL_EE]
  congr 3
  · congr 1; ext; simp [finProdFinEquiv, mul_comm]
  · congr 1; ext; simp [finProdFinEquiv, mul_comm, add_comm]

theorem top_A {r : ℕ} (c : Fin (r * 2) → Fin (r * 2)) :
    top (r * 2) (∏ j : Fin r, E (c (finProdFinEquiv (j, 0))) (c (finProdFinEquiv (j, 1))))
      = ∑ σ : Equiv.Perm (Fin (r * 2)), (Equiv.Perm.sign σ : ℤ) * if c = σ then (1 : ℂ) else 0 := by
  have := prod_EE (N := r * 2) (r := r) (fun k => Pi.single (c k) 1)
  unfold E
  rw [top_apply, this, topL_mul, ← Matrix.det_transpose, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  simp only [Matrix.transpose_apply, Matrix.of_apply, Pi.single_apply, Finset.prod_ite_zero,
    Finset.prod_const_one]
  congr 1
  simp [funext_iff, eq_comm]

theorem top_B {r : ℕ} (i : Fin (r * 2 + 1)) (c : Fin (r * 2) → Fin (r * 2 + 1)) :
    top (r * 2 + 1 + 1) (E 0 i.succ *
      ∏ j : Fin r, E (c (finProdFinEquiv (j, 0))).succ (c (finProdFinEquiv (j, 1))).succ)
      = (-1) ^ (i : ℕ) * ∑ σ : Equiv.Perm (Fin (r * 2)), (Equiv.Perm.sign σ : ℤ) *
          if c = i.succAbove ∘ σ then (1 : ℂ) else 0 := by
  have h := prod_EE (N := r * 2 + 1 + 1) (r := r) (fun k => Pi.single (c k).succ 1)
  have h2 : valL _ (E 0 i.succ *
      ∏ j : Fin r, E (c (finProdFinEquiv (j, 0))).succ (c (finProdFinEquiv (j, 1))).succ)
      = ExteriorAlgebra.ιMulti ℂ (r * 2 + 1 + 1)
        (Fin.cons (Pi.single 0 1) (Fin.cons (Pi.single i.succ 1)
          (fun k => Pi.single (c k).succ 1))) := by
    rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply]
    simp only [Fin.cons_zero, Matrix.vecTail, Function.comp_def, Fin.cons_succ]
    rw [← h, ← mul_assoc, map_mul]
    rfl
  rw [top_apply, h2, topL_mul, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
  · rw [Matrix.det_succ_row_zero, Finset.sum_eq_single i]
    · rw [← Matrix.det_transpose, Matrix.det_apply']
      simp only [Matrix.of_apply, Fin.cons_zero, Pi.single_eq_same, Matrix.submatrix_apply,
        Fin.cons_succ, Fin.val_zero, pow_zero, one_mul, Fin.zero_succAbove, mul_one,
        Matrix.transpose_apply]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      congr 1
      simp only [Pi.single_apply, Finset.prod_ite_zero, Finset.prod_const_one, Fin.succ_inj]
      congr 1
      simp [funext_iff, eq_comm]
    · intro b _ hb
      simp [Fin.zero_succAbove, Pi.single_apply, hb]
    · simp
  · intro b _
    simp [Pi.single_apply]

/-- expansion of a product of sums over pairs -/
theorem prod_pairs {r n : ℕ} {R : Type*} [CommRing R] (f : Fin r → Fin n → Fin n → R) :
    ∏ j, ∑ a, ∑ b, f j a b = ∑ c : Fin (r * 2) → Fin n,
      ∏ j, f j (c (finProdFinEquiv (j, 0))) (c (finProdFinEquiv (j, 1))) := by
  have : ∀ j, ∑ a, ∑ b, f j a b = ∑ x : Fin 2 → Fin n, f j (x 0) (x 1) := by
    intro j
    rw [← (finTwoArrowEquiv (Fin n)).symm.sum_comp, Fintype.sum_prod_type]
    simp [finTwoArrowEquiv]
  simp_rw [this]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  symm
  refine Fintype.sum_equiv ((finProdFinEquiv.arrowCongr (Equiv.refl _)).symm.trans
    (Equiv.curry (Fin r) (Fin 2) (Fin n))) _ _ fun c => ?_
  rfl

theorem top_A' {r : ℕ} (β : Fin r → Fin (r * 2) → Fin (r * 2) → ℂ) :
    top (r * 2) (∏ j, ∑ a, ∑ b, β j a b • E a b)
      = ∑ σ : Equiv.Perm (Fin (r * 2)), (Equiv.Perm.sign σ : ℤ) *
        ∏ j, β j (σ (finProdFinEquiv (j, 0))) (σ (finProdFinEquiv (j, 1))) := by
  rw [prod_pairs, map_sum]
  simp_rw [Finset.prod_smul, map_smul, top_A, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single (σ : Fin (r * 2) → Fin (r * 2))]
  · simp; ring
  · intro b _ hb; simp [hb]
  · simp

theorem top_B' {r : ℕ} (i : Fin (r * 2 + 1)) (β : Fin r → Fin (r * 2 + 1) → Fin (r * 2 + 1) → ℂ) :
    top (r * 2 + 1 + 1) (E 0 i.succ * ∏ j, ∑ a, ∑ b, β j a b • E a.succ b.succ)
      = (-1) ^ (i : ℕ) * ∑ σ : Equiv.Perm (Fin (r * 2)), (Equiv.Perm.sign σ : ℤ) *
        ∏ j, β j (i.succAbove (σ (finProdFinEquiv (j, 0))))
          (i.succAbove (σ (finProdFinEquiv (j, 1)))) := by
  rw [prod_pairs]
  refine (congrArg _ (Finset.mul_sum _ _ _)).trans ?_
  rw [map_sum]
  have h : ∀ c : Fin (r * 2) → Fin (r * 2 + 1), top (r * 2 + 1 + 1) (E 0 i.succ *
      ∏ j, β j (c (finProdFinEquiv (j, 0))) (c (finProdFinEquiv (j, 1))) •
        E (c (finProdFinEquiv (j, 0))).succ (c (finProdFinEquiv (j, 1))).succ)
      = (∏ j, β j (c (finProdFinEquiv (j, 0))) (c (finProdFinEquiv (j, 1)))) *
        ((-1) ^ (i : ℕ) * ∑ σ : Equiv.Perm (Fin (r * 2)), (Equiv.Perm.sign σ : ℤ) *
          if c = i.succAbove ∘ σ then (1 : ℂ) else 0) := by
    intro c
    rw [Finset.prod_smul]
    refine (congrArg _ (mul_smul_comm _ _ _)).trans ?_
    rw [map_smul, top_B, smul_eq_mul]
  simp_rw [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single (i.succAbove ∘ σ : Fin (r * 2) → Fin (r * 2 + 1))]
  · simp; ring
  · intro b _ hb; simp [hb]
  · simp

end P

end

section

namespace P
open Polynomial Matrix

theorem prod_add_nil {ι S : Type*} [DecidableEq ι] [CommRing S] (s : Finset ι) (a d : ι → S)
    (hd : ∀ i j, d i * d j = 0) :
    ∏ i ∈ s, (a i + d i) = ∏ i ∈ s, a i + ∑ i ∈ s, d i * ∏ j ∈ s.erase i, a j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx, ih,
      Finset.erase_insert hx]
    have h1 : ∀ i ∈ s, d i * ∏ j ∈ (insert x s).erase i, a j
        = a x * (d i * ∏ j ∈ s.erase i, a j) := by
      intro i hi
      have hne : x ≠ i := fun h => hx (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [hx])]
      ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    have h2 : d x * ∑ i ∈ s, d i * ∏ j ∈ s.erase i, a j = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [← mul_assoc, hd, zero_mul]
    linear_combination h2

theorem sum_trace {r : ℕ} {S : Type*} [CommRing S] (M δ : Matrix (Fin r) (Fin r) S) :
    ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : S) *
      ∑ i, δ (σ i) i * ∏ j ∈ Finset.univ.erase i, M (σ j) j = trace (adjugate M * δ) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold trace
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (adjugate M * δ).diag i = (M.updateCol i (fun k => δ k i)).det := by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec]
    rfl
  rw [h, det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [updateCol_ne (Finset.ne_of_mem_erase hj)]

theorem det_add_nil {r : ℕ} {S : Type*} [CommRing S] (M δ : Matrix (Fin r) (Fin r) S)
    (hd : ∀ i j k l, δ i j * δ k l = 0) :
    (M + δ).det = M.det + trace (adjugate M * δ) := by
  rw [← sum_trace, det_apply', det_apply', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.add_apply]
  rw [prod_add_nil _ (fun i => M (σ i) i) (fun i => δ (σ i) i) fun i j => hd _ _ _ _]
  ring

/-- the pencil -/
def pen {r : ℕ} {R : Type*} [CommRing R] (W m : Matrix (Fin r) (Fin r) R) :
    Matrix (Fin r) (Fin r) R[X] := W.map C + (X : R[X]) • m.map C

theorem deriv_det {r : ℕ} {R : Type*} [CommRing R] (W m : Matrix (Fin r) (Fin r) R) :
    derivative (pen W m).det = trace (adjugate (pen W m) * m.map C) := by
  rw [← sum_trace, det_apply', derivative_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Polynomial.C_eq_intCast, derivative_C_mul, derivative_prod_finset]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]
  congr 1
  simp [pen]

theorem pen_coeff_deg {r : ℕ} {R : Type*} [CommRing R] (W m : Matrix (Fin r) (Fin r) R) :
    (pen W m).det.coeff (r + 1) = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  have := natDegree_det_X_add_C_le m W
  rw [Fintype.card_fin] at this
  rw [pen, add_comm]
  omega

theorem T1 {r : ℕ} {S : Type*} [CommRing S] (N M : Matrix (Fin r) (Fin r) S) (x : S)
    (q z : Fin r → S) (hq : ∀ i j k, M i j * q k = -(M i k * q j)) :
    trace (adjugate N * Matrix.of fun i j => ((N - x • M) *ᵥ z) i * q j)
      = (∑ i, z i * q i) * (N.det + x * trace (adjugate N * M)) := by
  have h0 : (Matrix.of fun i j => ((N - x • M) *ᵥ z) i * q j)
      = vecMulVec ((N - x • M) *ᵥ z) q := rfl
  have h1 : adjugate N *ᵥ (N *ᵥ z) = N.det • z := by
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  have h2 : ∀ j, ∀ i, (M *ᵥ z) j * q i = -(M j i * ∑ k, z k * q k) := by
    intro j i
    simp only [mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    linear_combination z k * hq j k i
  have h3 : trace (adjugate N * vecMulVec (M *ᵥ z) q)
      = -(trace (adjugate N * M) * ∑ k, z k * q k) := by
    have : vecMulVec (M *ᵥ z) q = -((∑ k, z k * q k) • M) := by
      ext j i
      simp only [vecMulVec_apply, h2, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [this, mul_neg, trace_neg, mul_smul_comm, trace_smul, smul_eq_mul]
    ring
  have h4 : trace (adjugate N * vecMulVec (N *ᵥ z) q) = N.det * ∑ k, z k * q k := by
    rw [mul_vecMulVec, h1, trace_vecMulVec]
    simp [dotProduct, Finset.mul_sum, mul_assoc]
  rw [h0, sub_mulVec, sub_vecMulVec, mul_sub, trace_sub, h4, smul_mulVec, smul_vecMulVec,
    mul_smul_comm, trace_smul, h3, smul_eq_mul]
  ring

theorem T2 {r : ℕ} {S : Type*} [CommRing S] (N M : Matrix (Fin r) (Fin r) S) (x : S)
    (p y : Fin r → S) (hp : ∀ i j k, M i j * p k = -(M k j * p i)) :
    trace (adjugate N * Matrix.of fun i j => p i * (y ᵥ* (N - x • M)) j)
      = (∑ i, y i * p i) * (N.det + x * trace (adjugate N * M)) := by
  have h := T1 Nᵀ Mᵀ x p y (fun i j k => by simpa using hp j i k)
  have e1 : trace (adjugate Nᵀ * Mᵀ) = trace (adjugate N * M) := by
    rw [← adjugate_transpose, ← transpose_mul, trace_transpose, trace_mul_comm]
  have e2 : (Matrix.of fun i j => ((Nᵀ - x • Mᵀ) *ᵥ y) i * p j)
      = (Matrix.of fun i j => p i * (y ᵥ* (N - x • M)) j)ᵀ := by
    ext i j
    rw [transpose_apply, of_apply, of_apply, ← transpose_smul, ← transpose_sub, mulVec_transpose,
      mul_comm]
  rw [e1, e2, det_transpose, ← adjugate_transpose, ← transpose_mul, trace_transpose,
    trace_mul_comm] at h
  exact h

theorem key_trace {r : ℕ} {R : Type*} [CommRing R] (W m : Matrix (Fin r) (Fin r) R)
    (p q y z : Fin r → R)
    (hmq : ∀ i j k, m i j * q k = -(m i k * q j)) (hmp : ∀ i j k, m i j * p k = -(m k j * p i)) :
    trace (adjugate (pen W m) *
      ((X : R[X]) • (Matrix.of fun i j => (W *ᵥ z) i * q j + p i * (y ᵥ* W) j).map C))
      = X * C (∑ i, z i * q i + ∑ i, y i * p i) *
        ((pen W m).det + X * derivative (pen W m).det) := by
  have hW : W.map C = pen W m - (X : R[X]) • m.map C := by simp [pen]
  have h1 := T1 (pen W m) (m.map C) X (fun i => C (q i)) (fun i => C (z i)) (fun i j k => by
    simp only [map_apply, ← C_mul, hmq i j k, C_neg])
  have h2 := T2 (pen W m) (m.map C) X (fun i => C (p i)) (fun i => C (y i)) (fun i j k => by
    simp only [map_apply, ← C_mul, hmp i j k, C_neg])
  rw [← hW, ← deriv_det] at h1 h2
  have h3 : (Matrix.of fun i j => (W *ᵥ z) i * q j + p i * (y ᵥ* W) j).map C
      = (Matrix.of fun i j => (W.map C *ᵥ (fun i => C (z i))) i * C (q j))
        + Matrix.of fun i j => C (p i) * ((fun i => C (y i)) ᵥ* W.map C) j := by
    ext1 i j
    simp [mulVec, vecMul, dotProduct]
  rw [mul_smul_comm, trace_smul, h3, mul_add, trace_add, h1, h2]
  simp only [map_add, map_sum, map_mul, smul_eq_mul]
  ring

/-- The algebraic form of closedness. -/
theorem algA {r : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R] (J : Ideal R)
    (hJ : ∀ x ∈ J, ∀ y ∈ J, x * y = 0)
    (W m a W' m' : Matrix (Fin r) (Fin r) R) (p q y z : Fin r → R) (d : R)
    (ha : ∀ i j, a i j ∈ J) (hpJ : ∀ i, p i ∈ J) (hqJ : ∀ i, q i ∈ J)
    (hd : d = ∑ i, z i * q i + ∑ i, y i * p i)
    (hmq : ∀ i j k, m i j * q k = -(m i k * q j)) (hmp : ∀ i j k, m i j * p k = -(m k j * p i))
    (hW : W' = W + (W * a - a * W))
    (hm : m' = m + (m * a - a * m)
      + Matrix.of fun i j => (W *ᵥ z) i * q j + p i * (y ᵥ* W) j)
    (g : ℕ → ℂ) :
    ∑ k ∈ Finset.range (r + 1), ((k.factorial : ℂ)⁻¹ •
        ((algebraMap ℂ R (g k) - algebraMap ℂ R (g (k + 1)) * d) * (pen W' m').det.coeff k))
      = ∑ k ∈ Finset.range (r + 1), ((k.factorial : ℂ)⁻¹ •
        (algebraMap ℂ R (g k) * (pen W m).det.coeff k)) := by
  set D := (pen W m).det with hD
  set u : Matrix (Fin r) (Fin r) R :=
    Matrix.of fun i j => (W *ᵥ z) i * q j + p i * (y ᵥ* W) j with hu
  have hdJ : d ∈ J := hd ▸ J.add_mem (J.sum_mem fun i _ => J.mul_mem_left _ (hqJ i))
    (J.sum_mem fun i _ => J.mul_mem_left _ (hpJ i))
  have hcJ : ∀ (v : Matrix (Fin r) (Fin r) R) i j, (v * a - a * v) i j ∈ J := fun v i j => by
    rw [Matrix.sub_apply, mul_apply, mul_apply]
    exact J.sub_mem (J.sum_mem fun k _ => J.mul_mem_left _ (ha k j))
      (J.sum_mem fun k _ => J.mul_mem_right _ (ha i k))
  have huJ : ∀ i j, u i j ∈ J := fun i j =>
    J.add_mem (J.mul_mem_left _ (hqJ j)) (J.mul_mem_right _ (hpJ i))
  set δ : Matrix (Fin r) (Fin r) R[X] :=
    (pen W m * a.map C - a.map C * pen W m) + (X : R[X]) • u.map C with hδ
  have hpen : pen W' m' = pen W m + δ := by
    rw [hδ, hW, hm]
    simp only [pen, Matrix.map_add C (fun _ _ => C_add), Matrix.map_sub C (fun _ _ => C_sub), Matrix.map_mul, add_mul,
      mul_add, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm]
    abel
  have hδ0 : ∀ i j k l, δ i j * δ k l = 0 := by
    have : ∀ i j, δ i j = C ((W * a - a * W) i j) + X * C ((m * a - a * m) i j + u i j) := by
      intro i j
      have h := congrFun (congrFun hpen i) j
      have h' : δ i j = pen W' m' i j - pen W m i j := by rw [h]; simp
      rw [h', hW, hm]
      simp only [pen, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, C_add]
      ring
    intro i j k l
    have hx := hcJ W i j
    have hx' := hcJ W k l
    have hy := J.add_mem (hcJ m i j) (huJ i j)
    have hy' := J.add_mem (hcJ m k l) (huJ k l)
    rw [this, this]
    generalize (W * a - a * W) i j = x1 at *
    generalize (W * a - a * W) k l = x2 at *
    generalize (m * a - a * m) i j + u i j = x3 at *
    generalize (m * a - a * m) k l + u k l = x4 at *
    calc _ = C (x1 * x2) + X * (C (x1 * x4) + C (x3 * x2)) + X * X * C (x3 * x4) := by
            simp only [C_mul]; ring
      _ = 0 := by
        rw [hJ _ hx _ hx', hJ _ hx _ hy', hJ _ hy _ hx', hJ _ hy _ hy']; simp
  have hdet : (pen W' m').det = D + X * C d * (D + X * derivative D) := by
    rw [hpen, det_add_nil _ _ hδ0, hδ, mul_add, trace_add, mul_sub, trace_sub, ← mul_assoc,
      adjugate_mul, trace_mul_comm (adjugate (pen W m)) (a.map C * pen W m), mul_assoc,
      mul_adjugate, key_trace W m p q y z hmq hmp, ← hd]
    simp [hD]
  have hc0 : (pen W' m').det.coeff 0 = D.coeff 0 := by
    rw [hdet, mul_assoc, coeff_add, coeff_X_mul_zero, add_zero]
  have hcs : ∀ k, (pen W' m').det.coeff (k + 1)
      = D.coeff (k + 1) + ((k : R) + 1) * (d * D.coeff k) := by
    intro k
    rw [hdet, mul_assoc, coeff_add, coeff_X_mul, coeff_C_mul, coeff_add]
    rcases k with _ | k
    · simp
    · rw [coeff_X_mul, coeff_derivative]; push_cast; ring
  have hs : ∀ (n : ℕ) (x : R), ((n : ℂ) + 1) • x = ((n : R) + 1) * x := fun n x => by
    rw [Algebra.smul_def, map_add, map_natCast, map_one]
  have htop : d * D.coeff r = 0 := by
    have h := hcs r
    rw [pen_coeff_deg, hD, pen_coeff_deg, zero_add, ← hD, ← hs] at h
    have hr : ((r : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero r
    calc _ = ((r : ℂ) + 1)⁻¹ • (((r : ℂ) + 1) • (d * D.coeff r)) := by
          rw [smul_smul, inv_mul_cancel₀ hr, one_smul]
      _ = 0 := by rw [← h, smul_zero]
  have hdd : d * d = 0 := hJ d hdJ d hdJ
  have main : ∀ n, ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℂ)⁻¹ •
        ((algebraMap ℂ R (g k) - algebraMap ℂ R (g (k + 1)) * d) * (pen W' m').det.coeff k))
      = ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℂ)⁻¹ •
        (algebraMap ℂ R (g k) * D.coeff k))
        - (n.factorial : ℂ)⁻¹ • (algebraMap ℂ R (g (n + 1)) * (d * D.coeff n)) := by
    intro n
    induction n with
    | zero =>
      simp only [zero_add, Finset.sum_range_one, hc0, Nat.factorial_zero, Nat.cast_one, inv_one,
        one_smul]
      ring
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (n + 1), hcs]
      have hf : ((n.factorial : ℂ))⁻¹ = ((n + 1).factorial : ℂ)⁻¹ * ((n : ℂ) + 1) := by
        rw [Nat.factorial_succ]; push_cast
        have h1 : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
        have h2 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
        field_simp
      rw [hf, mul_smul, hs]
      simp only [Algebra.smul_def]
      linear_combination (-(algebraMap ℂ R ((n + 1).factorial : ℂ)⁻¹)
        * (algebraMap ℂ R (g (n + 1 + 1))) * ((n : R) + 1) * D.coeff n) * hdd
  rw [main r, htop]
  simp

end P

end

section

open scoped ContDiff ComplexConjugate
namespace P
open Matrix

/-! ### Matrix calculus -/
section calc1
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]

def dM (M : V → Matrix m n ℂ) (p v : V) : Matrix m n ℂ :=
  Matrix.of fun i j => fderiv ℝ (fun q => M q i j) p v

def DM (M : V → Matrix m n ℂ) (p : V) : Prop := ∀ i j, DifferentiableAt ℝ (fun q => M q i j) p

def CM (k : ℕ∞ω) (M : V → Matrix m n ℂ) (p : V) : Prop := ∀ i j, ContDiffAt ℝ k (fun q => M q i j) p

omit [Fintype m] [Fintype n] in
theorem CM.DM {k : ℕ∞ω} {M : V → Matrix m n ℂ} {p : V} (h : CM k M p) (hk : k ≠ 0) : DM M p :=
  fun i j => (h i j).differentiableAt hk

omit [Fintype m] [Fintype n] in
theorem CM.of_le {k k' : ℕ∞ω} {M : V → Matrix m n ℂ} {p : V} (h : CM k M p) (hk : k' ≤ k) :
    CM k' M p := fun i j => (h i j).of_le hk

omit [Fintype l] [Fintype n] in
theorem CM.mul {k : ℕ∞ω} {M : V → Matrix l m ℂ} {N : V → Matrix m n ℂ} {p : V} (hM : CM k M p)
    (hN : CM k N p) : CM k (fun q => M q * N q) p := fun i j => by
  simp only [mul_apply]
  exact ContDiffAt.sum fun a _ => (hM i a).mul (hN a j)

omit [Fintype m] [Fintype n] in
theorem CM.add {k : ℕ∞ω} {M N : V → Matrix m n ℂ} {p : V} (hM : CM k M p)
    (hN : CM k N p) : CM k (fun q => M q + N q) p := fun i j => (hM i j).add (hN i j)

omit [Fintype m] [Fintype n] in
theorem CM.sub {k : ℕ∞ω} {M N : V → Matrix m n ℂ} {p : V} (hM : CM k M p)
    (hN : CM k N p) : CM k (fun q => M q - N q) p := fun i j => (hM i j).sub (hN i j)

theorem contDiffAt_conj {k : ℕ∞ω} {f : V → ℂ} {p : V} (h : ContDiffAt ℝ k f p) :
    ContDiffAt ℝ k (fun q => conj (f q)) p :=
  (Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt).comp p h

theorem fderiv_conj {f : V → ℂ} {p : V} (h : DifferentiableAt ℝ f p) (v : V) :
    fderiv ℝ (fun q => conj (f q)) p v = conj (fderiv ℝ f p v) := by
  have := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp p h.hasFDerivAt).fderiv
  have h2 : (fun q => conj (f q)) = Complex.conjCLE.toContinuousLinearMap ∘ f := rfl
  rw [h2, this]; rfl

omit [Fintype m] [Fintype n] in
theorem CM.star {k : ℕ∞ω} {M : V → Matrix m n ℂ} {p : V} (hM : CM k M p) :
    CM k (fun q => (M q)ᴴ) p := fun i j => contDiffAt_conj (hM j i)

omit [Fintype m] [Fintype n] in
theorem CM.dM {k k' : ℕ∞ω} {M : V → Matrix m n ℂ} {p : V} (hM : CM k M p) (hk : k' + 1 ≤ k)
    (v : V) : CM k' (fun q => dM M q v) p := fun i j =>
  ((hM i j).fderiv_right hk).clm_apply contDiffAt_const

omit [Fintype l] [Fintype n] in
theorem dM_mul {M : V → Matrix l m ℂ} {N : V → Matrix m n ℂ} {p : V} (hM : DM M p)
    (hN : DM N p) (v : V) :
    dM (fun q => M q * N q) p v = dM M p v * N p + M p * dM N p v := by
  ext i j
  simp only [dM, of_apply, mul_apply, Matrix.add_apply]
  have hs := fderiv_fun_sum (𝕜 := ℝ) (u := Finset.univ) (A := fun a q => M q i a * N q a j)
    (x := p) (fun a _ => (hM i a).fun_mul (hN a j))
  rw [hs, ContinuousLinearMap.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [fderiv_fun_mul (hM i a) (hN a j)]
  simp [mul_comm]
  ring

omit [Fintype m] [Fintype n] in
theorem dM_add {M N : V → Matrix m n ℂ} {p : V} (hM : DM M p) (hN : DM N p) (v : V) :
    dM (fun q => M q + N q) p v = dM M p v + dM N p v := by
  ext i j
  simp only [dM, of_apply, Matrix.add_apply]
  rw [fderiv_fun_add (hM i j) (hN i j)]; rfl

omit [Fintype m] [Fintype n] in
theorem dM_sub {M N : V → Matrix m n ℂ} {p : V} (hM : DM M p) (hN : DM N p) (v : V) :
    dM (fun q => M q - N q) p v = dM M p v - dM N p v := by
  ext i j
  simp only [dM, of_apply, Matrix.sub_apply]
  rw [fderiv_fun_sub (hM i j) (hN i j)]; rfl

omit [Fintype m] [Fintype n] in
theorem dM_star {M : V → Matrix m n ℂ} {p : V} (hM : DM M p) (v : V) :
    dM (fun q => (M q)ᴴ) p v = (dM M p v)ᴴ := by
  ext i j
  simp only [dM, of_apply, conjTranspose_apply]
  exact fderiv_conj (hM j i) v

omit [Fintype m] [Fintype n] in
theorem dM_symm {M : V → Matrix m n ℂ} {p : V} (hM : CM 2 M p) (v w : V) :
    dM (fun q => dM M q v) p w = dM (fun q => dM M q w) p v := by
  ext i j
  have h := (hM i j).isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ (fun q => M q i j)) p :=
    ((hM i j).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  simp only [dM, of_apply]
  rw [fderiv_clm_apply hd (differentiableAt_const _), fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using h w v

omit [Fintype m] [Fintype n] in
theorem dM_congr {M N : V → Matrix m n ℂ} {p : V} (h : ∀ᶠ q in nhds p, M q = N q) (v : V) :
    dM M p v = dM N p v := by
  ext i j
  simp only [dM, of_apply]
  have : (fun q => M q i j) =ᶠ[nhds p] fun q => N q i j := h.mono fun q hq => by
    change M q i j = N q i j
    rw [hq]
  rw [this.fderiv_eq]

end calc1

/-! ### Structure equations -/
section struct
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {r : ℕ}

/-- curvature of a matrix valued one-form -/
def cv (A : V → V → Matrix (Fin r) (Fin r) ℂ) (q v w : V) : Matrix (Fin r) (Fin r) ℂ :=
  (dM (fun q => A q w) q v - dM (fun q => A q v) q w) + (A q v * A q w - A q w * A q v)

/-- covariant derivative of the tautological section -/
def ph (A : V → V → Matrix (Fin r) (Fin r) ℂ) (z : V → Matrix (Fin r) Unit ℂ) (q v : V) :
    Matrix (Fin r) Unit ℂ := z v + A q v * z q

def ps (A : V → V → Matrix (Fin r) (Fin r) ℂ) (G : V → Matrix (Fin r) (Fin r) ℂ)
    (z : V → Matrix (Fin r) Unit ℂ) (q v : V) : Matrix Unit (Fin r) ℂ := (ph A z q v)ᴴ * G q

variable {A : V → V → Matrix (Fin r) (Fin r) ℂ} {G : V → Matrix (Fin r) (Fin r) ℂ}
  {z : V → Matrix (Fin r) Unit ℂ} {p : V}

theorem S1 (hA : ∀ v, CM 2 (fun q => A q v) p) (hz : DM z p) (hz' : ∀ v, dM z p v = z v) (c a : V) :
    dM (fun q => ph A z q a) p c - dM (fun q => ph A z q c) p a
      = cv A p c a * z p - A p c * ph A z p a + A p a * ph A z p c := by
  have hAd : ∀ v, DM (fun q => A q v) p := fun v => (hA v).DM (by simp)
  have key : ∀ a c, dM (fun q => ph A z q a) p c = dM (fun q => A q a) p c * z p + A p a * z c := by
    intro a c
    have h0 : dM (fun _ : V => z a) p c = 0 := by ext i j; simp [dM]
    have hm : DM (fun q => A q a * z q) p := fun i j => by
      simp only [mul_apply]
      exact DifferentiableAt.fun_sum fun k _ => (hAd a i k).mul (hz k j)
    unfold ph
    have hzc : DM (fun _ : V => z a) p := fun i j => differentiableAt_const _
    rw [dM_add hzc hm, h0, zero_add, dM_mul (hAd a) hz, hz']
  rw [key, key]
  simp only [cv, ph, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

theorem S3 (hA : ∀ v, CM 2 (fun q => A q v) p) (c a b : V) :
    dM (fun q => cv A q a b) p c + dM (fun q => cv A q b c) p a + dM (fun q => cv A q c a) p b
      = (cv A p a b * A p c - A p c * cv A p a b) + (cv A p b c * A p a - A p a * cv A p b c)
        + (cv A p c a * A p b - A p b * cv A p c a) := by
  have hAd : ∀ v, DM (fun q => A q v) p := fun v => (hA v).DM (by simp)
  have h1 : ∀ v, CM 1 (fun q => A q v) p := fun v => (hA v).of_le (by norm_num)
  have h2 : ∀ v w, CM 1 (fun q => dM (fun q => A q v) q w) p := fun v w =>
    (hA v).dM (by norm_num) w
  have key : ∀ a b c, dM (fun q => cv A q a b) p c
      = dM (fun q => dM (fun q => A q b) q a) p c - dM (fun q => dM (fun q => A q a) q b) p c
        + ((dM (fun q => A q a) p c * A p b + A p a * dM (fun q => A q b) p c)
          - (dM (fun q => A q b) p c * A p a + A p b * dM (fun q => A q a) p c)) := by
    intro a b c
    unfold cv
    rw [dM_add ((h2 b a).sub (h2 a b) |>.DM (by simp))
      (((h1 a).mul (h1 b)).sub ((h1 b).mul (h1 a)) |>.DM (by simp)),
      dM_sub ((h2 b a).DM (by simp)) ((h2 a b).DM (by simp)),
      dM_sub (((h1 a).mul (h1 b)).DM (by simp)) (((h1 b).mul (h1 a)).DM (by simp)),
      dM_mul (hAd a) (hAd b), dM_mul (hAd b) (hAd a)]
  rw [key, key, key, dM_symm (hA b) a c, dM_symm (hA a) b c, dM_symm (hA c) a b]
  simp only [cv]
  noncomm_ring

/-- metric compatibility near the point -/
def Compat (A : V → V → Matrix (Fin r) (Fin r) ℂ) (G : V → Matrix (Fin r) (Fin r) ℂ) (p : V) :=
  ∀ v, ∀ᶠ q in nhds p, dM G q v = (A q v)ᴴ * G q + G q * A q v

theorem cv_skew (hA : ∀ v, CM 2 (fun q => A q v) p) (hG : CM 2 G p) (hc : Compat A G p) (c a : V) :
    (cv A p c a)ᴴ * G p = -(G p * cv A p c a) := by
  have hAd : ∀ v, DM (fun q => A q v) p := fun v => (hA v).DM (by simp)
  have hGd : DM G p := hG.DM (by simp)
  have hG' : ∀ v, dM G p v = (A p v)ᴴ * G p + G p * A p v := fun v => (hc v).self_of_nhds
  have key : ∀ a c, dM (fun q => dM G q a) p c
      = ((dM (fun q => A q a) p c)ᴴ * G p + (A p a)ᴴ * ((A p c)ᴴ * G p + G p * A p c))
        + (((A p c)ᴴ * G p + G p * A p c) * A p a + G p * dM (fun q => A q a) p c) := by
    intro a c
    have h1 : CM 2 (fun q => (A q a)ᴴ) p := (hA a).star
    rw [dM_congr (hc a), dM_add ((h1.mul hG).DM (by simp)) ((hG.mul (hA a)).DM (by simp)),
      dM_mul (h1.DM (by simp)) hGd, dM_mul hGd (hAd a), dM_star (hAd a), hG']
  have h := dM_symm hG a c
  rw [key, key] at h
  have h' := sub_eq_zero.2 h
  rw [eq_neg_iff_add_eq_zero, ← h']
  simp only [cv, conjTranspose_add, conjTranspose_sub, conjTranspose_mul]
  noncomm_ring

theorem S2 (hA : ∀ v, CM 2 (fun q => A q v) p) (hG : CM 2 G p) (hc : Compat A G p)
    (hz : CM 2 z p) (hz' : ∀ v, dM z p v = z v) (c b : V) :
    dM (fun q => ps A G z q b) p c - dM (fun q => ps A G z q c) p b
      = -((z p)ᴴ * G p * cv A p c b) - ps A G z p c * A p b + ps A G z p b * A p c := by
  have hG' : ∀ v, dM G p v = (A p v)ᴴ * G p + G p * A p v := fun v => (hc v).self_of_nhds
  have hph : ∀ v, CM 2 (fun q => ph A z q v) p := fun v =>
    CM.add (fun i j => contDiffAt_const) ((hA v).mul hz)
  have key : ∀ b c, dM (fun q => ps A G z q b) p c
      = (dM (fun q => ph A z q b) p c)ᴴ * G p
        + (ph A z p b)ᴴ * ((A p c)ᴴ * G p + G p * A p c) := by
    intro b c
    unfold ps
    rw [dM_mul ((hph b).star.DM (by simp)) (hG.DM (by simp)), dM_star ((hph b).DM (by simp)), hG']
  have h1 := S1 hA (hz.DM (by simp)) hz' c b
  have h2 : (dM (fun q => ph A z q b) p c)ᴴ * G p - (dM (fun q => ph A z q c) p b)ᴴ * G p
      = (cv A p c b * z p - A p c * ph A z p b + A p b * ph A z p c)ᴴ * G p := by
    rw [← h1, conjTranspose_sub, Matrix.sub_mul]
  have h3 : (z p)ᴴ * G p * cv A p c b = -((z p)ᴴ * ((cv A p c b)ᴴ * G p)) := by
    rw [cv_skew hA hG hc]; simp [Matrix.mul_assoc]
  rw [key, key, h3]
  have h4 : ∀ X Y X' Y' : Matrix Unit (Fin r) ℂ, X + Y - (X' + Y') = (X - X') + (Y - Y') := by
    intros; abel
  rw [h4, h2]
  simp only [ps, conjTranspose_add, conjTranspose_sub, conjTranspose_mul, Matrix.add_mul,
    Matrix.sub_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

theorem S4 (hG : CM 2 G p) (hc : Compat A G p) (hz : CM 2 z p) (hz' : ∀ v, dM z p v = z v) (c : V) :
    dM (fun q => (z q)ᴴ * G q * z q) p c
      = ps A G z p c * z p + (z p)ᴴ * G p * ph A z p c := by
  have hG' : ∀ v, dM G p v = (A p v)ᴴ * G p + G p * A p v := fun v => (hc v).self_of_nhds
  rw [dM_mul ((hz.star.mul hG).DM (by simp)) (hz.DM (by simp)),
    dM_mul (hz.star.DM (by simp)) (hG.DM (by simp)), dM_star (hz.DM (by simp)), hG', hz']
  simp only [ps, ph, conjTranspose_add, conjTranspose_mul, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_assoc]
  abel

end struct
end P

end

namespace P
section

/-! ### Transfer to a Grassmann-type ring -/
section transfer
open scoped ContDiff ComplexConjugate
open Matrix

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {N : ℕ}
  {R : Type*} [CommRing R] [Algebra ℂ R]


def H1 (E0 : Fin N → R) (Y : Fin N → ℂ) : R := ∑ c, (algebraMap ℂ R) (Y c) * E0 c
def H2 (E' : Fin N → Fin N → R) (X : Fin N → Fin N → ℂ) : R := ∑ a, ∑ b, (algebraMap ℂ R) (X a b) * E' a b
def Q3 (E0 : Fin N → R) (E' : Fin N → Fin N → R) (T : Fin N → Fin N → Fin N → ℂ) : R :=
  ∑ c, ∑ a, ∑ b, (algebraMap ℂ R) (T c a b) * (E0 c * E' a b)
def Ph (E0 : Fin N → R) (p : V) (w : Fin N → V) (f : V → ℂ) : R :=
  (algebraMap ℂ R) (f p) + H1 E0 fun c => fderiv ℝ f p (w c)

variable {E0 : Fin N → R} {E' : Fin N → Fin N → R} {p : V} {w : Fin N → V}

theorem Q3_add (T T' : Fin N → Fin N → Fin N → ℂ) :
    Q3 E0 E' T + Q3 E0 E' T' = Q3 E0 E' fun c a b => T c a b + T' c a b := by
  simp only [Q3, map_add, add_mul, Finset.sum_add_distrib]

theorem Q3_sub (T T' : Fin N → Fin N → Fin N → ℂ) :
    Q3 E0 E' T - Q3 E0 E' T' = Q3 E0 E' fun c a b => T c a b - T' c a b := by
  simp only [Q3, map_sub, sub_mul, Finset.sum_sub_distrib]

theorem Q3_sum {ι : Type*} (s : Finset ι) (T : ι → Fin N → Fin N → Fin N → ℂ) :
    ∑ k ∈ s, Q3 E0 E' (T k) = Q3 E0 E' fun c a b => ∑ k ∈ s, T k c a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Q3]
  | insert x s hx ih => rw [Finset.sum_insert hx, ih, Q3_add]; simp only [Finset.sum_insert hx]

theorem H2_mul_H1 (X : Fin N → Fin N → ℂ) (Y : Fin N → ℂ) :
    H2 E' X * H1 E0 Y = Q3 E0 E' fun c a b => X a b * Y c := by
  simp only [H2, H1, Q3, Finset.sum_mul, Finset.mul_sum, map_mul]
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

theorem Q3_alt (hs1 : ∀ c a b, E0 c * E' a b = -(E0 a * E' c b)) (hs2 : ∀ a b, E' a b = -E' b a)
    (T : Fin N → Fin N → Fin N → ℂ)
    (hT : ∀ c a b, T c a b + T a b c + T b c a - T a c b - T c b a - T b a c = 0) :
    Q3 E0 E' T = 0 := by
  have e1 : ∀ T : Fin N → Fin N → Fin N → ℂ, Q3 E0 E' (fun c a b => T a c b) = -Q3 E0 E' T := by
    intro T
    unfold Q3
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hs1 b a c]; ring
  have e2 : ∀ T : Fin N → Fin N → Fin N → ℂ, Q3 E0 E' (fun c a b => T c b a) = -Q3 E0 E' T := by
    intro T
    unfold Q3
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hs2 c b]; ring
  have f1 : Q3 E0 E' (fun c a b => T a b c) = Q3 E0 E' T := by
    rw [e1 (fun c a b => T c b a), e2, neg_neg]
  have f2 : Q3 E0 E' (fun c a b => T b c a) = Q3 E0 E' T := by
    rw [e2 (fun c a b => T a c b), e1, neg_neg]
  have f3 : Q3 E0 E' (fun c a b => T b a c) = -Q3 E0 E' T := by
    rw [e1 (fun c a b => T b c a), f2]
  have h6 : Q3 E0 E' T + Q3 E0 E' (fun c a b => T a b c) + Q3 E0 E' (fun c a b => T b c a)
      - Q3 E0 E' (fun c a b => T a c b) - Q3 E0 E' (fun c a b => T c b a)
      - Q3 E0 E' (fun c a b => T b a c) = 0 := by
    rw [Q3_add, Q3_add, Q3_sub, Q3_sub, Q3_sub]
    simp only [hT]
    simp [Q3]
  rw [f1, f2, f3, e1 T, e2 T] at h6
  have h7 : (6 : ℂ) • Q3 E0 E' T = 0 := by
    rw [Algebra.smul_def, map_ofNat]
    linear_combination h6
  calc _ = (6 : ℂ)⁻¹ • ((6 : ℂ) • Q3 E0 E' T) := by rw [smul_smul]; norm_num
    _ = 0 := by rw [h7, smul_zero]

theorem Ph_const (x : ℂ) : Ph E0 p w (fun _ => x) = (algebraMap ℂ R) x := by simp [Ph, H1]

theorem Ph_add {f g : V → ℂ} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    Ph E0 p w (fun q => f q + g q) = Ph E0 p w f + Ph E0 p w g := by
  simp only [Ph, H1, fderiv_fun_add hf hg, ContinuousLinearMap.add_apply, map_add, add_mul,
    Finset.sum_add_distrib]
  ring

theorem Ph_mul (h00 : ∀ c d, E0 c * E0 d = 0) {f g : V → ℂ} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) :
    Ph E0 p w (fun q => f q * g q) = Ph E0 p w f * Ph E0 p w g := by
  have h0 : (H1 E0 fun c => fderiv ℝ f p (w c)) * (H1 E0 fun c => fderiv ℝ g p (w c)) = 0 := by
    simp only [H1, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    linear_combination ((algebraMap ℂ R) (fderiv ℝ f p (w b)) * (algebraMap ℂ R) (fderiv ℝ g p (w a))) * h00 b a
  have h1 : (H1 E0 fun c => fderiv ℝ (fun q => f q * g q) p (w c))
      = (algebraMap ℂ R) (f p) * (H1 E0 fun c => fderiv ℝ g p (w c))
        + (algebraMap ℂ R) (g p) * (H1 E0 fun c => fderiv ℝ f p (w c)) := by
    simp only [H1, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [fderiv_fun_mul hf hg]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, map_add,
      map_mul]
    ring
  unfold Ph
  rw [h1, map_mul]
  linear_combination -h0

theorem Ph_sum {ι : Type*} (s : Finset ι) {f : ι → V → ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) p) :
    Ph E0 p w (fun q => ∑ i ∈ s, f i q) = ∑ i ∈ s, Ph E0 p w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ph_const]
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    rw [Ph_add (hf x (by simp)) (DifferentiableAt.fun_sum fun i hi => hf i (by simp [hi])),
      ih fun i hi => hf i (by simp [hi])]

theorem diff_prod {ι : Type*} (s : Finset ι) {f : ι → V → ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) p) :
    DifferentiableAt ℝ (fun q => ∏ i ∈ s, f i q) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    simp only [Finset.prod_insert hx]
    exact (hf x (by simp)).fun_mul (ih fun i hi => hf i (by simp [hi]))

theorem Ph_prod (h00 : ∀ c d, E0 c * E0 d = 0) {ι : Type*} (s : Finset ι) {f : ι → V → ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) p) :
    Ph E0 p w (fun q => ∏ i ∈ s, f i q) = ∏ i ∈ s, Ph E0 p w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ph_const]
  | insert x s hx ih =>
    simp only [Finset.prod_insert hx]
    rw [Ph_mul h00 (hf x (by simp)) (diff_prod s fun i hi => hf i (by simp [hi])),
      ih fun i hi => hf i (by simp [hi])]

theorem H2Ph (F : Fin N → Fin N → V → ℂ) :
    ∑ a, ∑ b, Ph E0 p w (F a b) * E' a b
      = H2 E' (fun a b => F a b p) + Q3 E0 E' fun c a b => fderiv ℝ (F a b) p (w c) := by
  have : (Q3 E0 E' fun c a b => fderiv ℝ (F a b) p (w c))
      = ∑ a, ∑ b, (H1 E0 fun c => fderiv ℝ (F a b) p (w c)) * E' a b := by
    simp only [Q3, H1, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  rw [this, H2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Ph, add_mul]

theorem al_mul_H1 (x : ℂ) (Y : Fin N → ℂ) : (algebraMap ℂ R) x * H1 E0 Y = H1 E0 fun c => x * Y c := by
  simp only [H1, Finset.mul_sum, map_mul, mul_assoc]

theorem al_mul_H2 (x : ℂ) (X : Fin N → Fin N → ℂ) : (algebraMap ℂ R) x * H2 E' X = H2 E' fun a b => x * X a b := by
  simp only [H2, Finset.mul_sum, map_mul, mul_assoc]

theorem H1_sum {ι : Type*} (s : Finset ι) (T : ι → Fin N → ℂ) :
    ∑ k ∈ s, H1 E0 (T k) = H1 E0 fun c => ∑ k ∈ s, T k c := by
  simp only [H1, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

variable {r : ℕ} {A : V → V → Matrix (Fin r) (Fin r) ℂ} {G : V → Matrix (Fin r) (Fin r) ℂ}
  {z : V → Matrix (Fin r) Unit ℂ}

/-- hats of curvature and of the product term -/
def Wh (E' : Fin N → Fin N → R) (A : V → V → Matrix (Fin r) (Fin r) ℂ) (p : V) (w : Fin N → V) :
    Matrix (Fin r) (Fin r) R := Matrix.of fun i j => H2 E' fun a b => cv A p (w a) (w b) i j / 2

def mh (E' : Fin N → Fin N → R) (A : V → V → Matrix (Fin r) (Fin r) ℂ)
    (G : V → Matrix (Fin r) (Fin r) ℂ) (z : V → Matrix (Fin r) Unit ℂ) (p : V) (w : Fin N → V) :
    Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j => H2 E' fun a b => ph A z p (w a) i () * ps A G z p (w b) () j

theorem cv_anti (A : V → V → Matrix (Fin r) (Fin r) ℂ) (q v v' : V) : cv A q v v' = -cv A q v' v := by
  simp only [cv]; abel

theorem cv_CM {k k' : ℕ∞ω} (hk : k' + 1 ≤ k) (hA : ∀ v, CM k (fun q => A q v) p) (x y : V) :
    CM k' (fun q => cv A q x y) p := by
  have h1 : ∀ v, CM k' (fun q => A q v) p := fun v => (hA v).of_le (le_trans le_self_add hk)
  exact (((hA y).dM hk x).sub ((hA x).dM hk y)).add
    (((h1 x).mul (h1 y)).sub ((h1 y).mul (h1 x)))

open scoped Pointwise in
theorem core_alg
    (h00 : ∀ c d, E0 c * E0 d = 0)
    (hs1 : ∀ c a b, E0 c * E' a b = -(E0 a * E' c b)) (hs2 : ∀ a b, E' a b = -E' b a)
    (hA : ∀ v, CM 3 (fun q => A q v) p) (hG : CM 3 G p) (hc : Compat A G p)
    (hz : CM 3 z p) (hz' : ∀ v, dM z p v = z v)
    (hreal : ∀ᶠ q in nhds p, ((((z q)ᴴ * G q * z q) () ()).re : ℂ) = ((z q)ᴴ * G q * z q) () ())
    (g : ℕ → ℝ → ℝ) (hg : ∀ k ≤ r, ∀ t, HasDerivAt (g k) (-g (k + 1) t) t) :
    ∑ k ∈ Finset.range (r + 1), ((k.factorial : ℂ)⁻¹ •
        (Ph E0 p w (fun q => (g k (((z q)ᴴ * G q * z q) () ()).re : ℂ)) *
          (pen (Matrix.of fun i j => ∑ a, ∑ b,
              Ph E0 p w (fun q => cv A q (w a) (w b) i j / 2) * E' a b)
            (Matrix.of fun i j => ∑ a, ∑ b,
              Ph E0 p w (fun q => ph A z q (w a) i () * ps A G z q (w b) () j) * E' a b)).det.coeff k))
      = ∑ k ∈ Finset.range (r + 1), ((k.factorial : ℂ)⁻¹ •
        ((algebraMap ℂ R) (g k (((z p)ᴴ * G p * z p) () ()).re : ℂ) *
          (pen (Wh E' A p w) (mh E' A G z p w)).det.coeff k)) := by
  have hA2 : ∀ v, CM 2 (fun q => A q v) p := fun v => (hA v).of_le (by norm_num)
  have hG2 : CM 2 G p := hG.of_le (by norm_num)
  have hz2 : CM 2 z p := hz.of_le (by norm_num)
  have hph : ∀ v, CM 2 (fun q => ph A z q v) p := fun v =>
    CM.add (fun i j => contDiffAt_const) ((hA2 v).mul hz2)
  have hps : ∀ v, CM 2 (fun q => ps A G z q v) p := fun v => (hph v).star.mul hG2
  set J : Ideal R := Ideal.span (Set.range E0) with hJdef
  have hE0J : ∀ Y, H1 E0 Y ∈ J := fun Y => J.sum_mem fun c _ =>
    J.mul_mem_left _ (Ideal.subset_span ⟨c, rfl⟩)
  have hJ : ∀ x ∈ J, ∀ y ∈ J, x * y = 0 := by
    intro x hx y hy
    have h := Ideal.mul_mem_mul hx hy
    rw [hJdef, Ideal.span_mul_span'] at h
    have : (Set.range E0 * Set.range E0 : Set R) ⊆ {0} := by
      rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      exact h00 a b
    simpa using (Ideal.span_mono this) h
  set d : R := (∑ i, (algebraMap ℂ R) (z p i ()) * H1 E0 (fun c => ps A G z p (w c) () i))
    + ∑ i, (algebraMap ℂ R) (((z p)ᴴ * G p) () i) * H1 E0 (fun c => ph A z p (w c) i ()) with hd
  have hPg : ∀ k ≤ r, Ph E0 p w (fun q => (g k (((z q)ᴴ * G q * z q) () ()).re : ℂ))
      = (algebraMap ℂ R) (g k (((z p)ᴴ * G p * z p) () ()).re : ℂ)
        - (algebraMap ℂ R) (g (k + 1) (((z p)ᴴ * G p * z p) () ()).re : ℂ) * d := by
    intro k hk
    have hρ : CM 2 (fun q => (z q)ᴴ * G q * z q) p := (hz2.star.mul hG2).mul hz2
    have hρd := (hρ () ()).differentiableAt (by simp : (2 : ℕ∞ω) ≠ 0)
    set ρ : V → ℂ := fun q => ((z q)ᴴ * G q * z q) () () with hρdef
    have h1 : HasFDerivAt (fun q => (ρ q).re) (Complex.reCLM.comp (fderiv ℝ ρ p)) p :=
      Complex.reCLM.hasFDerivAt.comp p hρd.hasFDerivAt
    have h2 : HasFDerivAt (fun q => ((ρ q).re : ℂ))
        (Complex.ofRealCLM.comp (Complex.reCLM.comp (fderiv ℝ ρ p))) p :=
      Complex.ofRealCLM.hasFDerivAt.comp p h1
    have h3 : fderiv ℝ ρ p = Complex.ofRealCLM.comp (Complex.reCLM.comp (fderiv ℝ ρ p)) := by
      rw [← h2.fderiv]
      exact Filter.EventuallyEq.fderiv_eq (hreal.mono fun q hq => hq.symm)
    have h4 : HasFDerivAt (fun q => (g k (ρ q).re : ℂ))
        (Complex.ofRealCLM.comp ((-g (k + 1) (ρ p).re) • (Complex.reCLM.comp (fderiv ℝ ρ p)))) p :=
      Complex.ofRealCLM.hasFDerivAt.comp p ((hg k hk (ρ p).re).comp_hasFDerivAt p h1)
    have h5 : ∀ v, fderiv ℝ (fun q => (g k (ρ q).re : ℂ)) p v
        = -(g (k + 1) (ρ p).re : ℂ) * fderiv ℝ ρ p v := by
      intro v
      rw [h4.fderiv]
      conv_rhs => rw [h3]
      simp
    have h6 : ∀ v, fderiv ℝ ρ p v = (∑ i, z p i () * ps A G z p v () i)
        + ∑ i, ((z p)ᴴ * G p) () i * ph A z p v i () := by
      intro v
      have := congrFun (congrFun (S4 (A := A) hG2 hc hz2 hz' v) ()) ()
      simp only [dM, of_apply] at this
      rw [hρdef, this, Matrix.add_apply, mul_apply, mul_apply (M := (z p)ᴴ * G p)]
      congr 1
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [Ph, sub_eq_add_neg, ← neg_mul, ← map_neg, hd]
    simp only [al_mul_H1]
    rw [H1_sum, H1_sum]
    have h7 : ∀ X Y : Fin N → ℂ, H1 E0 X + H1 E0 Y = H1 E0 fun c => X c + Y c := by
      intro X Y; simp only [H1, map_add, add_mul, Finset.sum_add_distrib]
    rw [h7, al_mul_H1]
    congr 2
    funext c
    rw [h5, h6]
  have halg := algA J hJ (Wh E' A p w) (mh E' A G z p w)
    (Matrix.of fun i j => H1 E0 fun c => A p (w c) i j)
    (Matrix.of fun i j => ∑ a, ∑ b, Ph E0 p w (fun q => cv A q (w a) (w b) i j / 2) * E' a b)
    (Matrix.of fun i j => ∑ a, ∑ b,
      Ph E0 p w (fun q => ph A z q (w a) i () * ps A G z q (w b) () j) * E' a b)
    (fun i => H1 E0 fun c => ph A z p (w c) i ())
    (fun j => H1 E0 fun c => ps A G z p (w c) () j)
    (fun i => (algebraMap ℂ R) (((z p)ᴴ * G p) () i)) (fun i => (algebraMap ℂ R) (z p i ())) d
    (fun i j => hE0J _) (fun i => hE0J _) (fun i => hE0J _) hd ?_ ?_ ?_ ?_
    (fun k => (g k (((z p)ᴴ * G p * z p) () ()).re : ℂ))
  · rw [← halg]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hPg k (by simpa [Nat.lt_succ_iff] using hk)]
  · intro i j k
    rw [eq_neg_iff_add_eq_zero]
    simp only [mh, of_apply, H2_mul_H1, Q3_add]
    exact Q3_alt hs1 hs2 _ fun c a b => by ring
  · intro i j k
    rw [eq_neg_iff_add_eq_zero]
    simp only [mh, of_apply, H2_mul_H1, Q3_add]
    exact Q3_alt hs1 hs2 _ fun c a b => by ring
  · ext i j
    simp only [of_apply, Matrix.add_apply, Matrix.sub_apply, mul_apply, Wh, H2Ph]
    rw [add_right_inj, ← sub_eq_zero]
    simp only [mul_comm (H1 E0 _) (H2 E' _), H2_mul_H1, Q3_sum, Q3_sub]
    refine Q3_alt hs1 hs2 _ fun c a b => ?_
    have hdiv : ∀ x y v, fderiv ℝ (fun q => cv A q x y i j / 2) p v
        = dM (fun q => cv A q x y) p v i j / 2 := by
      intro x y v
      simp only [dM, of_apply, div_eq_mul_inv]
      rw [fderiv_mul_const (((cv_CM (k' := 1) (by norm_num) hA2 x y) i j).differentiableAt (by simp))]
      simp [mul_comm]
    have hanti : ∀ x y v, dM (fun q => cv A q x y) p v i j = -dM (fun q => cv A q y x) p v i j := by
      intro x y v
      have : (fun q => cv A q x y i j) = fun q => -cv A q y x i j := by
        funext q; rw [cv_anti]; rfl
      simp only [dM, of_apply]
      rw [this, fderiv_fun_neg]; rfl
    have h3 := congrFun (congrFun (S3 hA2 (w c) (w a) (w b)) i) j
    have e1 : ∀ x y v, ∑ k, cv A p x y i k / 2 * A p v k j = (cv A p x y * A p v) i j / 2 := by
      intro x y v; rw [mul_apply, Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
    have e2 : ∀ x y v, ∑ k, cv A p x y k j / 2 * A p v i k = (A p v * cv A p x y) i j / 2 := by
      intro x y v; rw [mul_apply, Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
    simp only [hdiv, e1, e2]
    simp only [Matrix.add_apply, Matrix.sub_apply] at h3
    have g1 : ∀ x y v, (cv A p x y * A p v) i j = -(cv A p y x * A p v) i j := by
      intro x y v; rw [cv_anti]; simp
    have g2 : ∀ x y v, (A p v * cv A p x y) i j = -(A p v * cv A p y x) i j := by
      intro x y v; rw [cv_anti]; simp
    rw [hanti (w c) (w b) (w a), hanti (w b) (w a) (w c), hanti (w a) (w c) (w b),
      g1 (w c) (w b), g1 (w b) (w a), g1 (w a) (w c), g2 (w c) (w b), g2 (w b) (w a),
      g2 (w a) (w c)]
    linear_combination h3
  · ext i j
    simp only [of_apply, Matrix.add_apply, Matrix.sub_apply, mul_apply, Wh, mh, H2Ph, mulVec,
      vecMul, dotProduct]
    rw [add_assoc, add_right_inj, ← sub_eq_zero]
    have c1 : ∀ x : Fin r, (H2 E' fun a b => cv A p (w a) (w b) i x / 2) * (algebraMap ℂ R) (z p x ())
        = H2 E' fun a b => z p x () * (cv A p (w a) (w b) i x / 2) := fun x => by
      rw [mul_comm, al_mul_H2]
    simp only [c1, al_mul_H2, Finset.sum_mul, Finset.mul_sum, mul_comm (H1 E0 _) (H2 E' _),
      H2_mul_H1, Q3_sum, Q3_sub, Q3_add]
    refine Q3_alt hs1 hs2 _ fun c a b => ?_
    have hD : ∀ x y v, fderiv ℝ (fun q => ph A z q x i () * ps A G z q y () j) p v
        = dM (fun q => ph A z q x) p v i () * ps A G z p y () j
          + ph A z p x i () * dM (fun q => ps A G z q y) p v () j := by
      intro x y v
      rw [fderiv_fun_mul ((hph x i ()).differentiableAt (by simp))
        ((hps y () j).differentiableAt (by simp))]
      simp only [dM, of_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        smul_eq_mul]
      ring
    have s1 : ∀ x y, _ := fun x y => congrFun (congrFun (S1 hA2 (hz2.DM (by simp)) hz' x y) i) ()
    have s2 : ∀ x y, _ := fun x y => congrFun (congrFun (S2 hA2 hG2 hc hz2 hz' x y) ()) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply] at s1 s2
    have e1 : ∀ x y v, ∑ k, z p k () * (cv A p x y i k / 2) * ps A G z p v () j
        = (cv A p x y * z p) i () / 2 * ps A G z p v () j := by
      intro x y v; rw [mul_apply, Finset.sum_div, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    have e2 : ∀ x y v, ∑ k, ((z p)ᴴ * G p) () k * (cv A p x y k j / 2) * ph A z p v i ()
        = ((z p)ᴴ * G p * cv A p x y) () j / 2 * ph A z p v i () := by
      intro x y v; rw [mul_apply (M := (z p)ᴴ * G p), Finset.sum_div, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    have e2' : ∀ x y v, ∑ k, ∑ i1, (z p)ᴴ () i1 * G p i1 k * (cv A p x y k j / 2) * ph A z p v i ()
        = ((z p)ᴴ * G p * cv A p x y) () j / 2 * ph A z p v i () := by
      intro x y v
      rw [← e2]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_apply, Finset.sum_mul, Finset.sum_mul]
    have e3 : ∀ x y v, ∑ k, ph A z p x i () * ps A G z p y () k * A p v k j
        = ph A z p x i () * (ps A G z p y * A p v) () j := by
      intro x y v; rw [mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have e4 : ∀ x y v, ∑ k, ph A z p x k () * ps A G z p y () j * A p v i k
        = (A p v * ph A z p x) i () * ps A G z p y () j := by
      intro x y v; rw [mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    have g1 : ∀ x y, (cv A p x y * z p) i () = -(cv A p y x * z p) i () := by
      intro x y; rw [cv_anti]; simp
    have g2 : ∀ x y, ((z p)ᴴ * G p * cv A p x y) () j = -((z p)ᴴ * G p * cv A p y x) () j := by
      intro x y; rw [cv_anti]; simp
    simp only [hD, e1, e2, e2', e3, e4]
    linear_combination (ps A G z p (w b) () j) * s1 (w c) (w a) + (ps A G z p (w c) () j) * s1 (w a) (w b)
      + (ps A G z p (w a) () j) * s1 (w b) (w c) + (ph A z p (w a) i ()) * s2 (w c) (w b)
      + (ph A z p (w b) i ()) * s2 (w a) (w c) + (ph A z p (w c) i ()) * s2 (w b) (w a)
      + (1 / 2 * ps A G z p (w b) () j) * g1 (w c) (w a)
      + (1 / 2 * ps A G z p (w c) () j) * g1 (w a) (w b)
      + (1 / 2 * ps A G z p (w a) () j) * g1 (w b) (w c)
      - (1 / 2 * ph A z p (w a) i ()) * g2 (w c) (w b)
      - (1 / 2 * ph A z p (w b) i ()) * g2 (w a) (w c)
      - (1 / 2 * ph A z p (w c) i ()) * g2 (w b) (w a)

end transfer

end
end P

namespace P
section

/-! ### The local form and its closedness -/
section localform
open scoped ContDiff ComplexConjugate
open Matrix Polynomial

/-- coefficients of the pencil determinant as sums over subsets and permutations -/
theorem detS {r : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R] (W m : Matrix (Fin r) (Fin r) R)
    (h : ℕ → R) :
    ∑ S : Finset (Fin r), (S.card.factorial : ℂ)⁻¹ • (h S.card *
        ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : R) *
          ∏ j, if j ∈ S then m (σ j) j else W (σ j) j)
      = ∑ k ∈ Finset.range (r + 1), (k.factorial : ℂ)⁻¹ • (h k * (pen W m).det.coeff k) := by
  have hdet : ∀ k, (pen W m).det.coeff k = ∑ S : Finset (Fin r), if S.card = k then
      ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : R) *
          ∏ j, (if j ∈ S then m (σ j) j else W (σ j) j) else 0 := by
    intro k
    rw [det_apply', finset_sum_coeff]
    have : ∀ σ : Equiv.Perm (Fin r), (((Equiv.Perm.sign σ : ℤ) : R[X]) *
        ∏ i, pen W m (σ i) i).coeff k = ∑ S : Finset (Fin r), if S.card = k then
          ((Equiv.Perm.sign σ : ℤ) : R) * ∏ j, (if j ∈ S then m (σ j) j else W (σ j) j) else 0 := by
      intro σ
      have h1 : ∀ i, pen W m (σ i) i = X * C (m (σ i) i) + C (W (σ i) i) := by
        intro i; simp [pen, add_comm]
      simp_rw [h1]
      rw [Finset.prod_add, Finset.powerset_univ, ← C_eq_intCast, coeff_C_mul, finset_sum_coeff,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, ← map_prod,
        mul_comm (X ^ _), mul_assoc, mul_comm (X ^ _), ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
      have h2 : ∏ j, (if j ∈ S then m (σ j) j else W (σ j) j)
          = (∏ i ∈ S, m (σ i) i) * ∏ i ∈ Finset.univ \ S, W (σ i) i := by
        rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.filter_not,
          Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [h2]
      by_cases hk : S.card = k
      · rw [if_pos hk, if_pos hk.symm]
      · rw [if_neg hk, if_neg (Ne.symm hk), mul_zero]
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs <;> simp
  simp_rw [hdet]
  conv_rhs =>
    simp only [Finset.mul_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_eq_single S.card]
  · rw [if_pos rfl]
  · intro k _ hk; simp [Ne.symm hk]
  · intro hS
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (by simpa using S.card_le_univ))) hS

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {r : ℕ}

/-- one scalar two-form factor -/
def lent (A : V → V → Matrix (Fin r) (Fin r) ℂ) (G : V → Matrix (Fin r) (Fin r) ℂ)
    (z : V → Matrix (Fin r) Unit ℂ) (s : Prop) [Decidable s] (i j : Fin r) (q v v' : V) : ℂ :=
  if s then ph A z q v i () * ps A G z q v' () j - ph A z q v' i () * ps A G z q v () j
  else cv A q v v' i j

def rho (G : V → Matrix (Fin r) (Fin r) ℂ) (z : V → Matrix (Fin r) Unit ℂ) (q : V) : ℝ :=
  (((z q)ᴴ * G q * z q) () ()).re

/-- the integrand before antisymmetrization -/
def lker (g : ℕ → ℝ → ℝ) (A : V → V → Matrix (Fin r) (Fin r) ℂ) (G : V → Matrix (Fin r) (Fin r) ℂ)
    (z : V → Matrix (Fin r) Unit ℂ) (q : V) (v : Fin (r * 2) → V) : ℂ :=
  ∑ S : Finset (Fin r), (S.card.factorial : ℂ)⁻¹ * ((g S.card (rho G z q) : ℂ) *
    ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∏ j, lent A G z (j ∈ S) (σ j) j q (v (finProdFinEquiv (j, 0))) (v (finProdFinEquiv (j, 1))) / 2)

/-- the local Mathai-Quillen type form -/
def lform (g : ℕ → ℝ → ℝ) (A : V → V → Matrix (Fin r) (Fin r) ℂ) (G : V → Matrix (Fin r) (Fin r) ℂ)
    (z : V → Matrix (Fin r) Unit ℂ) (q : V) (v : Fin (r * 2) → V) : ℂ :=
  ∑ τ : Equiv.Perm (Fin (r * 2)), ((Equiv.Perm.sign τ : ℤ) : ℂ) * lker g A G z q (v ∘ τ)

variable {A : V → V → Matrix (Fin r) (Fin r) ℂ} {G : V → Matrix (Fin r) (Fin r) ℂ}
  {z : V → Matrix (Fin r) Unit ℂ} {p : V}

theorem lent_CM {k : ℕ∞ω} (hA : ∀ v, CM (k + 1) (fun q => A q v) p) (hG : CM (k + 1) G p)
    (hz : CM (k + 1) z p) (s : Prop) [Decidable s] (i j : Fin r) (v v' : V) :
    ContDiffAt ℝ k (fun q => lent A G z s i j q v v') p := by
  have h1 : ∀ v, CM k (fun q => A q v) p := fun v => (hA v).of_le le_self_add
  have hph : ∀ v, CM k (fun q => ph A z q v) p := fun v =>
    CM.add (fun i j => contDiffAt_const) ((h1 v).mul (hz.of_le le_self_add))
  have hps : ∀ v, CM k (fun q => ps A G z q v) p := fun v =>
    (hph v).star.mul (hG.of_le le_self_add)
  unfold lent
  split_ifs
  · exact ((hph v i ()).mul (hps v' () j)).sub ((hph v' i ()).mul (hps v () j))
  · exact cv_CM le_rfl hA v v' i j

theorem rho_CM {k : ℕ∞ω} (hG : CM k G p) (hz : CM k z p) : ContDiffAt ℝ k (rho G z) p :=
  Complex.reCLM.contDiff.contDiffAt.comp p (((hz.star.mul hG).mul hz) () ())

theorem g_CM {k : ℕ∞ω} {g : ℝ → ℝ} (hg : ContDiff ℝ k g) (hG : CM k G p) (hz : CM k z p) :
    ContDiffAt ℝ k (fun q => (g (rho G z q) : ℂ)) p :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp p (hg.contDiffAt.comp p (rho_CM hG hz))

theorem lker_CM {k : ℕ∞ω} {g : ℕ → ℝ → ℝ} (hg : ∀ n ≤ r, ContDiff ℝ k (g n))
    (hA : ∀ v, CM (k + 1) (fun q => A q v) p) (hG : CM (k + 1) G p)
    (hz : CM (k + 1) z p) (v : Fin (r * 2) → V) :
    ContDiffAt ℝ k (fun q => lker g A G z q v) p := by
  unfold lker
  refine ContDiffAt.sum fun S _ => contDiffAt_const.mul (ContDiffAt.mul ?_ ?_)
  · exact g_CM (hg _ (by simpa using S.card_le_univ)) (hG.of_le le_self_add) (hz.of_le le_self_add)
  · refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun j _ => ?_)
    exact (lent_CM hA hG hz _ _ _ _ _).div_const _

theorem lform_CM {k : ℕ∞ω} {g : ℕ → ℝ → ℝ} (hg : ∀ n ≤ r, ContDiff ℝ k (g n))
    (hA : ∀ v, CM (k + 1) (fun q => A q v) p) (hG : CM (k + 1) G p)
    (hz : CM (k + 1) z p) (v : Fin (r * 2) → V) :
    ContDiffAt ℝ k (fun q => lform g A G z q v) p := by
  unfold lform
  exact ContDiffAt.sum fun τ _ => contDiffAt_const.mul (lker_CM hg hA hG hz _)

/-- pairing the antisymmetrized factor with antisymmetric generators -/
theorem hat_lent {N : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R] {E' : Fin N → Fin N → R}
    (hs2 : ∀ a b, E' a b = -E' b a) (w : Fin N → V) (s : Prop) [Decidable s] (i j : Fin r) :
    (H2 E' fun a b => lent A G z s i j p (w a) (w b) / 2)
      = if s then mh E' A G z p w i j else Wh E' A p w i j := by
  unfold lent
  split_ifs with h
  · simp only [mh, of_apply]
    have e : ∀ X : Fin N → Fin N → ℂ, (H2 E' fun a b => X b a) = -H2 E' X := by
      intro X
      unfold H2
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b _ => by rw [hs2 b a]; ring
    have h2 := e fun a b => ph A z p (w a) i () * ps A G z p (w b) () j / 2
    have h3 : (H2 E' fun a b => (ph A z p (w a) i () * ps A G z p (w b) () j
          - ph A z p (w b) i () * ps A G z p (w a) () j) / 2)
        = (H2 E' fun a b => ph A z p (w a) i () * ps A G z p (w b) () j / 2)
          - H2 E' fun a b => ph A z p (w b) i () * ps A G z p (w a) () j / 2 := by
      simp only [H2, sub_div, map_sub, sub_mul, Finset.sum_sub_distrib]
    have h4 : (H2 E' fun a b => ph A z p (w a) i () * ps A G z p (w b) () j)
        = (H2 E' fun a b => ph A z p (w a) i () * ps A G z p (w b) () j / 2)
          + H2 E' fun a b => ph A z p (w a) i () * ps A G z p (w b) () j / 2 := by
      simp only [H2, ← Finset.sum_add_distrib, ← add_mul, ← map_add, add_halves]
    rw [h3, h2, h4]; ring
  · rfl

theorem hat_Ph {N : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R] {E0 : Fin N → R}
    {E' : Fin N → Fin N → R} (h00 : ∀ c d, E0 c * E0 d = 0)
    (hs2 : ∀ a b, E' a b = -E' b a) (w : Fin N → V)
    (hph : ∀ v, CM 1 (fun q => ph A z q v) p) (hps : ∀ v, CM 1 (fun q => ps A G z q v) p)
    (s : Prop) [Decidable s] (i j : Fin r) :
    ∑ a, ∑ b, Ph E0 p w (fun q => lent A G z s i j q (w a) (w b) / 2) * E' a b
      = if s then ∑ a, ∑ b, Ph E0 p w (fun q => ph A z q (w a) i () * ps A G z q (w b) () j) * E' a b
        else ∑ a, ∑ b, Ph E0 p w (fun q => cv A q (w a) (w b) i j / 2) * E' a b := by
  unfold lent
  split_ifs with h
  · set F : Fin N → Fin N → V → ℂ := fun a b q => ph A z q (w a) i () * ps A G z q (w b) () j
    have hF : ∀ a b, DifferentiableAt ℝ (F a b) p := fun a b =>
      ((hph (w a) i ()).mul (hps (w b) () j)).differentiableAt (by simp)
    have h1 : ∀ a b, Ph E0 p w (fun q => (F a b q - F b a q) / 2)
        = algebraMap ℂ R (1 / 2) * Ph E0 p w (F a b) - algebraMap ℂ R (1 / 2) * Ph E0 p w (F b a) := by
      intro a b
      have e : (fun q => (F a b q - F b a q) / 2)
          = fun q => (fun _ => (1 / 2 : ℂ)) q * F a b q + (fun _ => (-(1 / 2) : ℂ)) q * F b a q := by
        funext q; ring
      rw [e, Ph_add ((differentiableAt_const _).fun_mul (hF a b))
        ((differentiableAt_const _).fun_mul (hF b a)),
        Ph_mul h00 (differentiableAt_const _) (hF a b),
        Ph_mul h00 (differentiableAt_const _) (hF b a), Ph_const, Ph_const, map_neg]
      ring
    have h2 : ∑ a, ∑ b, algebraMap ℂ R (1 / 2) * Ph E0 p w (F b a) * E' a b
        = -∑ a, ∑ b, algebraMap ℂ R (1 / 2) * Ph E0 p w (F a b) * E' a b := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b _ => by rw [hs2 b a]; ring
    have h3 : algebraMap ℂ R (1 / 2) + algebraMap ℂ R (1 / 2) = 1 := by
      rw [← map_add, add_halves, map_one]
    change ∑ a, ∑ b, Ph E0 p w (fun q => (F a b q - F b a q) / 2) * E' a b = _
    simp_rw [h1, sub_mul, Finset.sum_sub_distrib]
    rw [h2, sub_neg_eq_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    linear_combination (Ph E0 p w (F a b) * E' a b) * h3
  · rfl

/-- expansion of the total element -/
theorem expand {N : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R] {E0 : Fin N → R}
    {E' : Fin N → Fin N → R} (h00 : ∀ c d, E0 c * E0 d = 0)
    (hs2 : ∀ a b, E' a b = -E' b a) (w : Fin N → V)
    (hA : ∀ v, CM (1 + 1) (fun q => A q v) p) (hG : CM (1 + 1) G p) (hz : CM (1 + 1) z p)
    (g : ℕ → ℝ → ℝ) (hgs : ∀ k ≤ r, ContDiff ℝ 1 (g k)) :
    ∑ c : Fin (r * 2) → Fin N, Ph E0 p w (fun q => lker g A G z q (w ∘ c)) *
        ∏ j : Fin r, E' (c (finProdFinEquiv (j, 0))) (c (finProdFinEquiv (j, 1)))
      = ∑ k ∈ Finset.range (r + 1), ((k.factorial : ℂ)⁻¹ •
        (Ph E0 p w (fun q => (g k (((z q)ᴴ * G q * z q) () ()).re : ℂ)) *
          (pen (Matrix.of fun i j => ∑ a, ∑ b,
              Ph E0 p w (fun q => cv A q (w a) (w b) i j / 2) * E' a b)
            (Matrix.of fun i j => ∑ a, ∑ b,
              Ph E0 p w (fun q => ph A z q (w a) i () * ps A G z q (w b) () j) * E' a b)).det.coeff k)) := by
  have hph : ∀ v, CM 1 (fun q => ph A z q v) p := fun v =>
    CM.add (fun i j => contDiffAt_const) (((hA v).of_le le_self_add).mul (hz.of_le le_self_add))
  have hps : ∀ v, CM 1 (fun q => ps A G z q v) p := fun v =>
    (hph v).star.mul (hG.of_le le_self_add)
  have hl : ∀ (s : Prop) [Decidable s] (i j : Fin r) (v v' : V),
      DifferentiableAt ℝ (fun q => lent A G z s i j q v v' / 2) p := fun s _ i j v v' =>
    ((lent_CM hA hG hz s i j v v').div_const 2).differentiableAt (by simp)
  have hgd : ∀ k ≤ r, DifferentiableAt ℝ (fun q => (g k (rho G z q) : ℂ)) p := fun k hk =>
    (g_CM (hgs k hk) (hG.of_le le_self_add) (hz.of_le le_self_add)).differentiableAt (by simp)
  have hK : ∀ c : Fin (r * 2) → Fin N, Ph E0 p w (fun q => lker g A G z q (w ∘ c))
      = ∑ S : Finset (Fin r), algebraMap ℂ R (S.card.factorial : ℂ)⁻¹ *
        (Ph E0 p w (fun q => (g S.card (rho G z q) : ℂ)) *
          ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : R) *
            ∏ j, Ph E0 p w (fun q => lent A G z (j ∈ S) (σ j) j q (w (c (finProdFinEquiv (j, 0))))
              (w (c (finProdFinEquiv (j, 1)))) / 2)) := by
    intro c
    unfold lker
    have d1 : ∀ (S : Finset (Fin r)) (σ : Equiv.Perm (Fin r)), DifferentiableAt ℝ (fun q =>
        ∏ j, lent A G z (j ∈ S) (σ j) j q ((w ∘ c) (finProdFinEquiv (j, 0)))
          ((w ∘ c) (finProdFinEquiv (j, 1))) / 2) p := fun S σ =>
      diff_prod _ fun j _ => hl _ _ _ _ _
    have d2 : ∀ S : Finset (Fin r), DifferentiableAt ℝ (fun q =>
        ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ j, lent A G z (j ∈ S) (σ j) j q ((w ∘ c) (finProdFinEquiv (j, 0)))
            ((w ∘ c) (finProdFinEquiv (j, 1))) / 2) p := fun S =>
      DifferentiableAt.fun_sum fun σ _ => (d1 S σ).const_mul _
    have hS : ∀ S : Finset (Fin r), S.card ≤ r := fun S => by simpa using S.card_le_univ
    rw [Ph_sum _ fun S _ => ((hgd _ (hS S)).fun_mul (d2 S)).const_mul _]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Ph_mul h00 (differentiableAt_const _) ((hgd _ (hS S)).fun_mul (d2 S)), Ph_const,
      Ph_mul h00 (hgd _ (hS S)) (d2 S), Ph_sum _ fun σ _ => (d1 S σ).const_mul _]
    congr 2
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Ph_mul h00 (differentiableAt_const _) (d1 S σ), Ph_const, map_intCast,
      Ph_prod h00 _ fun j _ => hl _ _ _ _ _]
    rfl
  rw [← detS]
  have hprod : ∀ (S : Finset (Fin r)) (σ : Equiv.Perm (Fin r)),
      (∏ j, if j ∈ S then (Matrix.of fun i j => ∑ a, ∑ b,
              Ph E0 p w (fun q => ph A z q (w a) i () * ps A G z q (w b) () j) * E' a b) (σ j) j
            else (Matrix.of fun i j => ∑ a, ∑ b,
              Ph E0 p w (fun q => cv A q (w a) (w b) i j / 2) * E' a b) (σ j) j)
        = ∑ c : Fin (r * 2) → Fin N, (∏ j, Ph E0 p w (fun q => lent A G z (j ∈ S) (σ j) j q
            (w (c (finProdFinEquiv (j, 0)))) (w (c (finProdFinEquiv (j, 1)))) / 2)) *
          ∏ j : Fin r, E' (c (finProdFinEquiv (j, 0))) (c (finProdFinEquiv (j, 1))) := by
    intro S σ
    simp only [of_apply]
    rw [← Finset.prod_congr rfl fun j _ => hat_Ph h00 hs2 w hph hps (j ∈ S) (σ j) j, prod_pairs]
    exact Finset.sum_congr rfl fun c _ => Finset.prod_mul_distrib
  simp_rw [hprod, hK]
  simp only [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun c _ => ?_
  rw [Algebra.smul_def]
  simp only [rho]
  ring

theorem Ph_zero {N : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R] (w : Fin N → V) (f : V → ℂ) :
    Ph (fun _ => (0 : R)) p w f = algebraMap ℂ R (f p) := by simp [Ph, H1]

theorem expand0 {N : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]
    {E' : Fin N → Fin N → R} (hs2 : ∀ a b, E' a b = -E' b a) (w : Fin N → V)
    (hA : ∀ v, CM (1 + 1) (fun q => A q v) p) (hG : CM (1 + 1) G p) (hz : CM (1 + 1) z p)
    (g : ℕ → ℝ → ℝ) (hgs : ∀ k ≤ r, ContDiff ℝ 1 (g k)) :
    ∑ c : Fin (r * 2) → Fin N, algebraMap ℂ R (lker g A G z p (w ∘ c)) *
        ∏ j : Fin r, E' (c (finProdFinEquiv (j, 0))) (c (finProdFinEquiv (j, 1)))
      = ∑ k ∈ Finset.range (r + 1), ((k.factorial : ℂ)⁻¹ •
        (algebraMap ℂ R (g k (((z p)ᴴ * G p * z p) () ()).re : ℂ) *
          (pen (Wh E' A p w) (mh E' A G z p w)).det.coeff k)) := by
  have h := expand (E0 := fun _ : Fin N => (0 : R)) (by simp) hs2 w hA hG hz g hgs
  simp only [Ph_zero] at h
  exact h

theorem sum_sub_zero {ι R : Type*} [CommRing R] (s : Finset ι) (x y : ι → R)
    (h : ∑ c ∈ s, x c = ∑ c ∈ s, y c) : ∑ c ∈ s, (x c - y c) = 0 := by
  rw [Finset.sum_sub_distrib, h, sub_self]

theorem local_closed (hA : ∀ v, CM 3 (fun q => A q v) p) (hG : CM 3 G p) (hc : Compat A G p)
    (hz : CM 3 z p) (hz' : ∀ v, dM z p v = z v)
    (hreal : ∀ᶠ q in nhds p, ((((z q)ᴴ * G q * z q) () ()).re : ℂ) = ((z q)ᴴ * G q * z q) () ())
    (g : ℕ → ℝ → ℝ) (hg : ∀ k ≤ r, ∀ t, HasDerivAt (g k) (-g (k + 1) t) t)
    (hgs : ∀ k ≤ r, ContDiff ℝ 1 (g k)) (w : Fin (r * 2 + 1) → V) :
    ∑ i : Fin (r * 2 + 1), (-1 : ℂ) ^ (i : ℕ) *
      fderiv ℝ (fun q => lform g A G z q (fun k => w (i.succAbove k))) p (w i) = 0 := by
  have hA2 : ∀ v, CM (1 + 1) (fun q => A q v) p := fun v => (hA v).of_le (by norm_num)
  have hG2 : CM (1 + 1) G p := hG.of_le (by norm_num)
  have hz2 : CM (1 + 1) z p := hz.of_le (by norm_num)
  set E0 : Fin (r * 2 + 1) → GR (r * 2 + 1 + 1) := fun c => E 0 c.succ
  set E' : Fin (r * 2 + 1) → Fin (r * 2 + 1) → GR (r * 2 + 1 + 1) := fun a b => E a.succ b.succ
  have hs1 : ∀ c a b, E0 c * E' a b = -(E0 a * E' c b) := fun c a b => E_swap _ _ _ _
  have hs2 : ∀ a b, E' a b = -E' b a := fun a b => E_anti _ _
  have h00 : ∀ c d, E0 c * E0 d = 0 := by
    intro c d
    have h1 : (E 0 0 : GR (r * 2 + 1 + 1)) = 0 := by
      have h := E_anti (N := r * 2 + 1 + 1) 0 0
      have h2 : (2 : ℂ) • (E 0 0 : GR (r * 2 + 1 + 1)) = 0 := by
        rw [two_smul]; exact add_eq_zero_iff_eq_neg.2 h
      calc _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • (E 0 0 : GR (r * 2 + 1 + 1))) := by
            rw [smul_smul]; norm_num
        _ = 0 := by rw [h2, smul_zero]
    have h2 := E_swap (N := r * 2 + 1 + 1) 0 c.succ 0 d.succ
    rw [h1, zero_mul, neg_zero] at h2
    exact h2
  -- the shifted total element
  set K : (Fin (r * 2) → Fin (r * 2 + 1)) → V → ℂ := fun c q => lker g A G z q (w ∘ c)
  have hKd : ∀ c, DifferentiableAt ℝ (K c) p := fun c =>
    (lker_CM hgs hA2 hG2 hz2 _).differentiableAt (by simp)
  have total : ∑ c : Fin (r * 2) → Fin (r * 2 + 1), Ph E0 p w (K c) *
        ∏ j : Fin r, E' (c (finProdFinEquiv (j, 0))) (c (finProdFinEquiv (j, 1)))
      = ∑ c : Fin (r * 2) → Fin (r * 2 + 1), algebraMap ℂ (GR (r * 2 + 1 + 1)) (K c p) *
        ∏ j : Fin r, E' (c (finProdFinEquiv (j, 0))) (c (finProdFinEquiv (j, 1))) := by
    rw [expand h00 hs2 w hA2 hG2 hz2 g hgs, core_alg h00 hs1 hs2 hA hG hc hz hz' hreal g hg]
    exact (expand0 hs2 w hA2 hG2 hz2 g hgs).symm
  have h2 := congrArg (top (r * 2 + 1 + 1)) (sum_sub_zero _ _ _ total)
  rw [map_zero] at h2
  have h3 : ∀ c : Fin (r * 2) → Fin (r * 2 + 1), Ph E0 p w (K c) *
        (∏ j : Fin r, E' (c (finProdFinEquiv (j, 0))) (c (finProdFinEquiv (j, 1))))
      - algebraMap ℂ (GR (r * 2 + 1 + 1)) (K c p) *
        ∏ j : Fin r, E' (c (finProdFinEquiv (j, 0))) (c (finProdFinEquiv (j, 1)))
      = ∑ i, fderiv ℝ (K c) p (w i) • (E 0 i.succ *
        ∏ j : Fin r, E (c (finProdFinEquiv (j, 0))).succ (c (finProdFinEquiv (j, 1))).succ) := by
    intro c
    rw [← sub_mul, Ph, add_sub_cancel_left, H1]
    refine (Finset.sum_mul _ _ _).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, mul_assoc]
  simp_rw [h3] at h2
  rw [map_sum] at h2
  simp_rw [map_sum, map_smul, top_B, smul_eq_mul] at h2
  rw [Finset.sum_comm] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h4 : fderiv ℝ (fun q => lform g A G z q (fun k => w (i.succAbove k))) p (w i)
      = ∑ τ : Equiv.Perm (Fin (r * 2)), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        fderiv ℝ (K (i.succAbove ∘ τ)) p (w i) := by
    have h5 : (fun q => lform g A G z q (fun k => w (i.succAbove k)))
        = fun q => ∑ τ : Equiv.Perm (Fin (r * 2)), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          K (i.succAbove ∘ τ) q := rfl
    rw [h5, fderiv_fun_sum fun τ _ => (hKd _).const_mul _]
    simp only [ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [fderiv_const_mul (hKd _)]
    simp
  rw [h4]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_eq_single (i.succAbove ∘ τ)]
  · simp; ring
  · intro c _ hc; simp [hc]
  · simp

end localform

end
end P

namespace P
section

/-! ### The Chern connection of a Gram matrix -/
section chern
open scoped ContDiff ComplexConjugate
open Matrix

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {r : ℕ}

theorem two_le_inf : (2 : ℕ∞ω) ≤ ∞ := by
  change ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)
  exact WithTop.coe_le_coe.2 le_top

theorem CM.det {k : ℕ∞ω} {M : V → Matrix (Fin r) (Fin r) ℂ} {p : V} (hM : CM k M p) :
    ContDiffAt ℝ k (fun q => (M q).det) p := by
  simp only [det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun j _ => hM _ _)

theorem CM.inv {k : ℕ∞ω} {M : V → Matrix (Fin r) (Fin r) ℂ} {p : V} (hM : CM k M p)
    (hu : IsUnit (M p).det) : CM k (fun q => (M q)⁻¹) p := by
  intro i j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  refine (hM.det.inv hu.ne_zero).mul ?_
  simp only [adjugate_apply]
  refine CM.det fun a b => ?_
  simp only [updateRow_apply]
  split_ifs
  · exact contDiffAt_const
  · exact hM _ _

theorem CM.smul {k : ℕ∞ω} {m n : Type*} {M : V → Matrix m n ℂ} {p : V} (hM : CM k M p) (c : ℂ) :
    CM k (fun q => c • M q) p := fun i j => contDiffAt_const.mul (hM i j)

theorem dM_smul {m n : Type*} {M : V → Matrix m n ℂ} {p : V} (hM : DM M p) (c : ℂ) (v : V) :
    dM (fun q => c • M q) p v = c • dM M p v := by
  ext i j
  simp only [dM, of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [fderiv_const_mul (hM i j)]; simp

theorem dM_vadd {m n : Type*} (M : V → Matrix m n ℂ) (p v w : V) :
    dM M p (v + w) = dM M p v + dM M p w := by ext i j; simp [dM]

theorem dM_vsmul {m n : Type*} (M : V → Matrix m n ℂ) (p v : V) (a : ℝ) :
    dM M p (a • v) = (a : ℂ) • dM M p v := by ext i j; simp [dM]

/-- `∂` of a matrix valued function -/
def PP (G : V → Matrix (Fin r) (Fin r) ℂ) (q v : V) : Matrix (Fin r) (Fin r) ℂ :=
  (1 / 2 : ℂ) • (dM G q v - Complex.I • dM G q (Complex.I • v))

/-- Chern connection -/
def LA (G : V → Matrix (Fin r) (Fin r) ℂ) (q v : V) : Matrix (Fin r) (Fin r) ℂ := (G q)⁻¹ * PP G q v

structure Gd (G : V → Matrix (Fin r) (Fin r) ℂ) (U : Set V) : Prop where
  op : IsOpen U
  cm : ∀ q ∈ U, CM ∞ G q
  herm : ∀ q ∈ U, (G q)ᴴ = G q
  unit : ∀ q ∈ U, IsUnit (G q).det

variable {G : V → Matrix (Fin r) (Fin r) ℂ} {U : Set V} {p : V}

theorem dsmul (z : ℂ) (v : V) : z • v = z.re • v + z.im • (Complex.I • v) := by
  have h : z • v = ((z.re : ℂ) + (z.im : ℂ) * Complex.I) • v := by rw [Complex.re_add_im]
  rw [h, add_smul, mul_smul]
  rfl

theorem II (v : V) : Complex.I • (Complex.I • v) = -v := by
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

theorem PP_smul (G : V → Matrix (Fin r) (Fin r) ℂ) (q v : V) (c : ℂ) : PP G q (c • v) = c • PP G q v := by
  have h1 : Complex.I • (c • v) = c.re • (Complex.I • v) + (-c.im) • v := by
    rw [dsmul c v, smul_add, smul_comm Complex.I c.re, smul_comm Complex.I c.im, II, smul_neg,
      neg_smul]
  have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
  unfold PP
  rw [h1, dsmul c v, dM_vadd, dM_vadd, dM_vsmul, dM_vsmul, dM_vsmul, dM_vsmul]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul, Complex.ofReal_neg]
  conv_rhs => rw [hc]
  linear_combination ((1 / 2) * (c.im : ℂ) * dM G q (Complex.I • v) i j) * Complex.I_mul_I

theorem PP_add (G : V → Matrix (Fin r) (Fin r) ℂ) (q v w : V) :
    PP G q (v + w) = PP G q v + PP G q w := by
  unfold PP
  rw [smul_add, dM_vadd, dM_vadd]
  simp only [smul_add, smul_sub]
  abel

theorem LA_smul (G : V → Matrix (Fin r) (Fin r) ℂ) (q v : V) (c : ℂ) : LA G q (c • v) = c • LA G q v := by
  rw [LA, PP_smul, Matrix.mul_smul, LA]

theorem LA_add (G : V → Matrix (Fin r) (Fin r) ℂ) (q v w : V) :
    LA G q (v + w) = LA G q v + LA G q w := by
  rw [LA, PP_add, Matrix.mul_add, LA, LA]

theorem PP_CM (hG : Gd G U) (hp : p ∈ U) (v : V) : CM ∞ (fun q => PP G q v) p :=
  (((hG.cm p hp).dM (by simp) v).sub (((hG.cm p hp).dM (by simp) _).smul _)).smul _

theorem LA_CM (hG : Gd G U) (hp : p ∈ U) (v : V) : CM ∞ (fun q => LA G q v) p :=
  ((hG.cm p hp).inv (hG.unit p hp)).mul (PP_CM hG hp v)

theorem G_LA (hG : Gd G U) (hp : p ∈ U) (v : V) : G p * LA G p v = PP G p v := by
  rw [LA, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hG.unit p hp), Matrix.one_mul]

theorem dG_herm (hG : Gd G U) (hp : p ∈ U) (v : V) : (dM G p v)ᴴ = dM G p v := by
  rw [← dM_star ((hG.cm p hp).DM (by simp))]
  exact dM_congr (Filter.eventually_of_mem (hG.op.mem_nhds hp) hG.herm) v

theorem PP_star (hG : Gd G U) (hp : p ∈ U) (v : V) : (PP G p v)ᴴ + PP G p v = dM G p v := by
  unfold PP
  rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_smul, dG_herm hG hp, dG_herm hG hp]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul, star_div₀, star_one]
  simp
  ring

theorem LA_compat (hG : Gd G U) (hp : p ∈ U) : Compat (LA G) G p := by
  intro v
  refine Filter.eventually_of_mem (hG.op.mem_nhds hp) fun q hq => ?_
  have h : (LA G q v)ᴴ * G q = (PP G q v)ᴴ := by
    rw [← G_LA hG hq, conjTranspose_mul, hG.herm q hq]
  rw [h, G_LA hG hq, PP_star hG hq]

/-- the curvature multiplied by the metric -/
theorem G_cv (hG : Gd G U) (hp : p ∈ U) (v w : V) :
    G p * cv (LA G) p v w = (Complex.I / 2) • (dM (fun q => dM G q (Complex.I • v)) p w
      - dM (fun q => dM G q (Complex.I • w)) p v)
      - (dM G p v - PP G p v) * LA G p w + (dM G p w - PP G p w) * LA G p v := by
  have hGd : DM G p := (hG.cm p hp).DM (by simp)
  have hdd : ∀ v, DM (fun q => dM G q v) p := fun v =>
    ((hG.cm p hp).dM (k' := ∞) (by simp) v).DM (by simp)
  have hs : ∀ v w, dM (fun q => dM G q v) p w = dM (fun q => dM G q w) p v := fun v w =>
    dM_symm ((hG.cm p hp).of_le two_le_inf) v w
  have key : ∀ v w, G p * dM (fun q => LA G q w) p v = (1 / 2 : ℂ) • (dM (fun q => dM G q w) p v
      - Complex.I • dM (fun q => dM G q (Complex.I • w)) p v) - dM G p v * LA G p w := by
    intro v w
    have h1 : dM (fun q => G q * LA G q w) p v = dM (fun q => PP G q w) p v :=
      dM_congr (Filter.eventually_of_mem (hG.op.mem_nhds hp) fun q hq => G_LA hG hq w) v
    rw [dM_mul hGd ((LA_CM hG hp w).DM (by simp))] at h1
    have h2 : dM (fun q => PP G q w) p v = (1 / 2 : ℂ) • (dM (fun q => dM G q w) p v
      - Complex.I • dM (fun q => dM G q (Complex.I • w)) p v) := by
      unfold PP
      have h3 : DM (fun q => Complex.I • dM G q (Complex.I • w)) p := fun i j =>
        (hdd _ i j).const_mul _
      have h4 : DM (fun q => dM G q w - Complex.I • dM G q (Complex.I • w)) p := fun i j =>
        (hdd w i j).sub (h3 i j)
      rw [dM_smul h4, dM_sub (hdd w) h3, dM_smul (hdd _)]
    rw [← h2, ← h1]; abel
  unfold cv
  rw [Matrix.mul_add, Matrix.mul_sub, key, key, Matrix.mul_sub, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, G_LA hG hp, G_LA hG hp, hs w v]
  simp only [Matrix.sub_mul]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
  ring

theorem cv_smul (hG : Gd G U) (hp : p ∈ U) (v w : V) (c : ℂ) :
    cv (LA G) p (c • v) (c • w) = (c * conj c) • cv (LA G) p v w := by
  have hdd : ∀ v, DM (fun q => dM G q v) p := fun v =>
    ((hG.cm p hp).dM (k' := ∞) (by simp) v).DM (by simp)
  have hs : ∀ v w, dM (fun q => dM G q v) p w = dM (fun q => dM G q w) p v := fun v w =>
    dM_symm ((hG.cm p hp).of_le two_le_inf) v w
  have hP : ∀ v, dM G p (c • v) - PP G p (c • v) = conj c • (dM G p v - PP G p v) := by
    intro v
    rw [← PP_star hG hp, ← PP_star hG hp, add_sub_cancel_right, add_sub_cancel_right, PP_smul,
      conjTranspose_smul]; rfl
  have hD2 : ∀ x y (a : ℝ) u, dM (fun q => dM G q (x + a • y)) p u
      = dM (fun q => dM G q x) p u + (a : ℂ) • dM (fun q => dM G q y) p u := by
    intro x y a u
    rw [hs, dM_vadd, dM_vsmul, hs u x, hs u y]
  have h1 : ∀ v : V, Complex.I • (c • v) = (c.re • (Complex.I • v)) + (-c.im) • v := by
    intro v
    rw [dsmul c v, smul_add, smul_comm Complex.I c.re, smul_comm Complex.I c.im, II, smul_neg,
      neg_smul]
  have hD3 : ∀ y (a : ℝ) u, dM (fun q => dM G q (a • y)) p u
      = (a : ℂ) • dM (fun q => dM G q y) p u := by
    intro y a u
    rw [hs, dM_vsmul, hs u y]
  have key : G p * cv (LA G) p (c • v) (c • w) = G p * ((c * conj c) • cv (LA G) p v w) := by
    rw [Matrix.mul_smul, G_cv hG hp, G_cv hG hp, hP, hP, LA_smul, LA_smul, h1, h1, hD2, hD2, hD3,
      hD3, dsmul c w, dsmul c v]
    simp only [dM_vadd, dM_vsmul]
    rw [hs v w, hs (Complex.I • v) (Complex.I • w), hs w (Complex.I • v), hs v (Complex.I • w)]
    have hc : c * conj c = (c.re : ℂ) ^ 2 + (c.im : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_apply]; push_cast; ring
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hc]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul,
      Complex.ofReal_neg]
    ring
  have := congrArg (fun X => (G p)⁻¹ * X) key
  simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hG.unit p hp)] using this

/-! gauge transformation -/
variable {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']

theorem dM_comp {m n : Type*} {M : V' → Matrix m n ℂ} {Φ : V → V'} {p : V} (hM : DM M (Φ p))
    (hΦ : DifferentiableAt ℝ Φ p) (v : V) :
    dM (fun q => M (Φ q)) p v = dM M (Φ p) (fderiv ℝ Φ p v) := by
  ext i j
  simp only [dM, of_apply]
  have h := ((hM i j).hasFDerivAt.comp p hΦ.hasFDerivAt).fderiv
  have h2 : (fun q => M (Φ q) i j) = (fun q => M q i j) ∘ Φ := rfl
  rw [h2, h]; rfl

theorem LA_gauge {G' : V' → Matrix (Fin r) (Fin r) ℂ} {U' : Set V'} (hG : Gd G U) (hG' : Gd G' U')
    {Φ : V → V'} {M : V → Matrix (Fin r) (Fin r) ℂ} (hΦU : ∀ q ∈ U, Φ q ∈ U')
    (hΦ : ∀ q ∈ U, ContDiffAt ℝ ∞ Φ q) (hΦI : ∀ q ∈ U, ∀ v, fderiv ℝ Φ q (Complex.I • v) = Complex.I • fderiv ℝ Φ q v)
    (hM : ∀ q ∈ U, CM ∞ M q) (hMI : ∀ q ∈ U, ∀ v, dM M q (Complex.I • v) = Complex.I • dM M q v)
    (hGG : ∀ q ∈ U, G q = (M q)ᴴ * G' (Φ q) * M q) (hp : p ∈ U) (v : V) :
    M p * LA G p v = LA G' (Φ p) (fderiv ℝ Φ p v) * M p + dM M p v := by
  have hd := (hΦ p hp).differentiableAt (by simp)
  have hMd := (hM p hp).DM (by simp)
  have hG'd : DM G' (Φ p) := (hG'.cm _ (hΦU p hp)).DM (by simp)
  have hcomp : DM (fun q => G' (Φ q)) p := fun i j => (hG'd i j).comp p hd
  have e1 : ∀ v, dM G p v = ((dM M p v)ᴴ * G' (Φ p) + (M p)ᴴ * dM G' (Φ p) (fderiv ℝ Φ p v)) * M p
      + (M p)ᴴ * G' (Φ p) * dM M p v := by
    intro v
    rw [dM_congr (Filter.eventually_of_mem (hG.op.mem_nhds hp) hGG)]
    have hs : DM (fun q => (M q)ᴴ) p := ((hM p hp).star).DM (by simp)
    have hm : DM (fun q => (M q)ᴴ * G' (Φ q)) p := fun i j => by
      simp only [mul_apply]
      exact DifferentiableAt.fun_sum fun k _ => (hs i k).mul (hcomp k j)
    rw [dM_mul hm hMd, dM_mul hs hcomp, dM_star hMd, dM_comp hG'd hd]
  have e2 : PP G p v = (M p)ᴴ * PP G' (Φ p) (fderiv ℝ Φ p v) * M p + (M p)ᴴ * G' (Φ p) * dM M p v := by
    unfold PP
    rw [e1, e1, hMI p hp, hΦI p hp, conjTranspose_smul]
    simp only [Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul,
      Complex.star_def, Complex.conj_I]
    linear_combination (1 / 2 * ((dM M p v)ᴴ * (G' (Φ p) * M p)) i j
      - 1 / 2 * ((M p)ᴴ * (G' (Φ p) * dM M p v)) i j) * Complex.I_mul_I
  have hu := hG.unit p hp
  rw [hGG p hp, det_mul, det_mul] at hu
  have hMu : IsUnit (M p).det := isUnit_of_mul_isUnit_right hu
  have hMsu : IsUnit ((M p)ᴴ).det := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu)
  have e3 : (M p)ᴴ * G' (Φ p) * (M p * LA G p v)
      = (M p)ᴴ * G' (Φ p) * (LA G' (Φ p) (fderiv ℝ Φ p v) * M p + dM M p v) := by
    rw [← Matrix.mul_assoc, ← hGG p hp, G_LA hG hp, e2, Matrix.mul_add]
    congr 1
    rw [← G_LA hG' (hΦU p hp)]
    simp only [Matrix.mul_assoc]
  have hinv : IsUnit ((M p)ᴴ * G' (Φ p)).det := by
    rw [det_mul]; exact hMsu.mul (hG'.unit _ (hΦU p hp))
  have := congrArg (fun X => ((M p)ᴴ * G' (Φ p))⁻¹ * X) e3
  simpa only [← Matrix.mul_assoc _ ((M p)ᴴ * G' (Φ p)), Matrix.nonsing_inv_mul _ hinv, Matrix.one_mul] using this

end chern

end
end P

namespace P
section

/-! ### Gauge invariance of the local form -/
section gauge
open scoped ContDiff ComplexConjugate
open Matrix Polynomial

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {r : ℕ}
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']

def aL (G : V → Matrix (Fin r) (Fin r) ℂ) (i j : Fin r) (y : V) : V →L[ℝ] ℂ :=
  ∑ k, ((G y)⁻¹ i k) • ((1 / 2 : ℂ) • (fderiv ℝ (fun q => G q k j) y
    - Complex.I • (fderiv ℝ (fun q => G q k j) y).comp
      ((Complex.I • ContinuousLinearMap.id ℂ V).restrictScalars ℝ)))

theorem aL_apply (G : V → Matrix (Fin r) (Fin r) ℂ) (i j : Fin r) (y u : V) :
    aL G i j y u = LA G y u i j := by
  simp [aL, LA, PP, dM, mul_apply, ContinuousLinearMap.sum_apply]

theorem aL_diff {G : V → Matrix (Fin r) (Fin r) ℂ} {U : Set V} (hG : Gd G U) {p : V} (hp : p ∈ U)
    (i j : Fin r) : DifferentiableAt ℝ (aL G i j) p := by
  have h1 : ∀ k, DifferentiableAt ℝ (fderiv ℝ (fun q => G q k j)) p := fun k =>
    ((hG.cm p hp k j).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h2 := ((hG.cm p hp).inv (hG.unit p hp)).DM (by simp)
  unfold aL
  refine DifferentiableAt.fun_sum fun k _ => (h2 i k).fun_smul (DifferentiableAt.fun_const_smul ?_ _)
  refine (h1 k).fun_sub (DifferentiableAt.fun_const_smul ?_ _)
  exact (h1 k).clm_comp (differentiableAt_const _)

variable {G : V → Matrix (Fin r) (Fin r) ℂ} {U : Set V} {p : V}
  {G' : V' → Matrix (Fin r) (Fin r) ℂ} {U' : Set V'}

theorem cv_gauge (hG : Gd G U) (hG' : Gd G' U')
    {Φ : V → V'} {M : V → Matrix (Fin r) (Fin r) ℂ} (hΦU : ∀ q ∈ U, Φ q ∈ U')
    (hΦ : ∀ q ∈ U, ContDiffAt ℝ ∞ Φ q) (hΦI : ∀ q ∈ U, ∀ v, fderiv ℝ Φ q (Complex.I • v) = Complex.I • fderiv ℝ Φ q v)
    (hM : ∀ q ∈ U, CM ∞ M q) (hMI : ∀ q ∈ U, ∀ v, dM M q (Complex.I • v) = Complex.I • dM M q v)
    (hGG : ∀ q ∈ U, G q = (M q)ᴴ * G' (Φ q) * M q) (hp : p ∈ U) (v w : V) :
    M p * cv (LA G) p v w = cv (LA G') (Φ p) (fderiv ℝ Φ p v) (fderiv ℝ Φ p w) * M p := by
  have hd := (hΦ p hp).differentiableAt (by simp)
  have hMd := (hM p hp).DM (by simp)
  have hΦ2 : DifferentiableAt ℝ (fderiv ℝ Φ) p :=
    ((hΦ p hp).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have gl : ∀ q ∈ U, ∀ v, M q * LA G q v = LA G' (Φ q) (fderiv ℝ Φ q v) * M q + dM M q v :=
    fun q hq v => LA_gauge hG hG' hΦU hΦ hΦI hM hMI hGG hq v
  set N : V → V → Matrix (Fin r) (Fin r) ℂ := fun w q => LA G' (Φ q) (fderiv ℝ Φ q w) with hN
  have hNf : ∀ (_ w : V) (i j : Fin r), HasFDerivAt (fun q => N w q i j)
      ((aL G' i j (Φ p)).comp ((fderiv ℝ (fderiv ℝ Φ) p).flip w)
        + (((fderiv ℝ (aL G' i j) (Φ p)).comp (fderiv ℝ Φ p)).flip (fderiv ℝ Φ p w))) p := by
    intro v w i j
    have h1 : HasFDerivAt (fun q => aL G' i j (Φ q))
        ((fderiv ℝ (aL G' i j) (Φ p)).comp (fderiv ℝ Φ p)) p :=
      (aL_diff hG' (hΦU p hp) i j).hasFDerivAt.comp p hd.hasFDerivAt
    have h2 : HasFDerivAt (fun q => fderiv ℝ Φ q w) ((fderiv ℝ (fderiv ℝ Φ) p).flip w) p := by
      have := hΦ2.hasFDerivAt.clm_apply (hasFDerivAt_const w p)
      simpa using this
    have h3 := h1.clm_apply h2
    have h4 : (fun q => N w q i j) = fun q => (aL G' i j (Φ q)) (fderiv ℝ Φ q w) := by
      funext q; rw [aL_apply]
    rw [h4]; exact h3
  have hNd : ∀ w, DM (N w) p := fun w i j => (hNf 0 w i j).differentiableAt
  have hNv : ∀ v w, dM (N w) p v = dM (fun y => LA G' y (fderiv ℝ Φ p w)) (Φ p) (fderiv ℝ Φ p v)
      + LA G' (Φ p) (fderiv ℝ (fderiv ℝ Φ) p v w) := by
    intro v w
    ext i j
    simp only [dM, of_apply, Matrix.add_apply]
    rw [(hNf v w i j).fderiv]
    have h5 : HasFDerivAt (fun y => LA G' y (fderiv ℝ Φ p w) i j)
        ((fderiv ℝ (aL G' i j) (Φ p)).flip (fderiv ℝ Φ p w)) (Φ p) := by
      have := (aL_diff hG' (hΦU p hp) i j).hasFDerivAt.clm_apply
        (hasFDerivAt_const (fderiv ℝ Φ p w) (Φ p))
      simp only [aL_apply] at this
      simpa using this
    rw [h5.fderiv]
    simp [aL_apply, add_comm]
  have hsym : fderiv ℝ (fderiv ℝ Φ) p v w = fderiv ℝ (fderiv ℝ Φ) p w v :=
    ((hΦ p hp).isSymmSndFDerivAt (by simpa using two_le_inf)) v w
  have key : ∀ v w, M p * dM (fun q => LA G q w) p v
      = dM (N w) p v * M p + N w p * dM M p v + dM (fun q => dM M q w) p v
        - dM M p v * LA G p w := by
    intro v w
    have hMw : DM (fun q => dM M q w) p := ((hM p hp).dM (k' := ∞) (by simp) w).DM (by simp)
    have h1 := dM_congr (Filter.eventually_of_mem (hG.op.mem_nhds hp) fun q hq => gl q hq w) v
    have h2 : DM (fun q => N w q * M q) p := fun i j => by
      simp only [mul_apply]
      exact DifferentiableAt.fun_sum fun k _ => (hNd w i k).mul (hMd k j)
    have h3 : dM (fun q => N w q * M q + dM M q w) p v
        = dM (N w) p v * M p + N w p * dM M p v + dM (fun q => dM M q w) p v := by
      rw [dM_add h2 hMw, dM_mul (hNd w) hMd]
    rw [dM_mul hMd ((LA_CM hG hp w).DM (by simp))] at h1
    rw [eq_sub_iff_add_eq, add_comm, h1]
    exact h3
  have hs2 : dM (fun q => dM M q w) p v = dM (fun q => dM M q v) p w :=
    dM_symm ((hM p hp).of_le two_le_inf) w v
  have g1 : ∀ v, M p * LA G p v = N v p * M p + dM M p v := fun v => gl p hp v
  have g2 : ∀ v w, M p * (LA G p v * LA G p w)
      = N v p * (N w p * M p + dM M p w) + dM M p v * LA G p w := by
    intro v w
    rw [← Matrix.mul_assoc, g1, Matrix.add_mul, Matrix.mul_assoc, g1]
  unfold cv
  rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_sub, key, key, g2, g2, hNv, hNv, hs2, hsym]
  simp only [hN, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

/-- the local form through the Grassmann ring -/
theorem lform_top {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : W → W → Matrix (Fin r) (Fin r) ℂ} {G : W → Matrix (Fin r) (Fin r) ℂ}
    {z : W → Matrix (Fin r) Unit ℂ} {p : W}
    (hA : ∀ v, CM (1 + 1) (fun q => A q v) p) (hG : CM (1 + 1) G p) (hz : CM (1 + 1) z p)
    (g : ℕ → ℝ → ℝ) (hgs : ∀ k ≤ r, ContDiff ℝ 1 (g k)) (w : Fin (r * 2) → W) :
    lform g A G z p w = top (r * 2) (∑ k ∈ Finset.range (r + 1), ((k.factorial : ℂ)⁻¹ •
        (algebraMap ℂ (GR (r * 2)) (g k (((z p)ᴴ * G p * z p) () ()).re : ℂ) *
          (pen (Wh E A p w) (mh E A G z p w)).det.coeff k))) := by
  rw [← expand0 E_anti w hA hG hz g hgs, map_sum]
  simp_rw [← Algebra.smul_def, map_smul, top_A, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_eq_single (τ : Fin (r * 2) → Fin (r * 2))]
  · simp; ring
  · intro b _ hb; simp [hb]
  · simp

theorem H2_sum {R : Type*} [CommRing R] [Algebra ℂ R] {N : ℕ} {E' : Fin N → Fin N → R}
    (X : Fin r → Fin N → Fin N → ℂ) :
    ∑ k, H2 E' (X k) = H2 E' fun a b => ∑ k, X k a b := by
  simp only [H2, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

theorem pen_conj {R : Type*} [CommRing R] (M W m W' m' : Matrix (Fin r) (Fin r) R)
    (hu : IsUnit M.det) (h1 : M * W = W' * M) (h2 : M * m = m' * M) :
    (pen W m).det = (pen W' m').det := by
  have h : M.map C * pen W m = pen W' m' * M.map C := by
    unfold pen
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul,
      ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, h1, h2]
  have h3 := congrArg Matrix.det h
  rw [det_mul, det_mul, mul_comm] at h3
  have hu' : IsUnit (M.map (C : R → R[X])).det := by
    have : (M.map (C : R → R[X])).det = C M.det := by
      rw [RingHom.map_det]; rfl
    rw [this]; exact hu.map C
  exact hu'.mul_right_cancel h3

theorem lform_gauge (hG : Gd G U) (hG' : Gd G' U')
    {Φ : V → V'} {M : V → Matrix (Fin r) (Fin r) ℂ} (hΦU : ∀ q ∈ U, Φ q ∈ U')
    (hΦ : ∀ q ∈ U, ContDiffAt ℝ ∞ Φ q) (hΦI : ∀ q ∈ U, ∀ v, fderiv ℝ Φ q (Complex.I • v) = Complex.I • fderiv ℝ Φ q v)
    (hM : ∀ q ∈ U, CM ∞ M q) (hMI : ∀ q ∈ U, ∀ v, dM M q (Complex.I • v) = Complex.I • dM M q v)
    (hGG : ∀ q ∈ U, G q = (M q)ᴴ * G' (Φ q) * M q) (hp : p ∈ U)
    {z : V → Matrix (Fin r) Unit ℂ} {z' : V' → Matrix (Fin r) Unit ℂ}
    (hz : ∀ q, CM ∞ z q) (hzl : ∀ q v, dM z q v = z v)
    (hz' : ∀ q, CM ∞ z' q) (hzl' : ∀ q v, dM z' q v = z' v)
    (hzz : ∀ q ∈ U, z' (Φ q) = M q * z q)
    (g : ℕ → ℝ → ℝ) (hgs : ∀ k ≤ r, ContDiff ℝ 1 (g k)) (w : Fin (r * 2) → V) :
    lform g (LA G) G z p w = lform g (LA G') G' z' (Φ p) (fun k => fderiv ℝ Φ p (w k)) := by
  have h2 : ((1 : ℕ∞ω) + 1) ≤ ∞ := by rw [one_add_one_eq_two]; exact two_le_inf
  have hd := (hΦ p hp).differentiableAt (by simp)
  have hMd := (hM p hp).DM (by simp)
  rw [lform_top (fun v => (LA_CM hG hp v).of_le h2) ((hG.cm p hp).of_le h2) ((hz p).of_le h2) g hgs,
    lform_top (fun v => (LA_CM hG' (hΦU p hp) v).of_le h2) ((hG'.cm _ (hΦU p hp)).of_le h2)
      ((hz' _).of_le h2) g hgs]
  have hu := hG.unit p hp
  rw [hGG p hp, det_mul, det_mul] at hu
  have hMu : IsUnit (M p).det := isUnit_of_mul_isUnit_right hu
  have hph : ∀ v, ph (LA G') z' (Φ p) (fderiv ℝ Φ p v) = M p * ph (LA G) z p v := by
    intro v
    have e1 : z' (fderiv ℝ Φ p v) = dM M p v * z p + M p * z v := by
      rw [← hzl' (Φ p), ← dM_comp ((hz' _).DM (by simp)) hd,
        dM_congr (Filter.eventually_of_mem (hG.op.mem_nhds hp) hzz),
        dM_mul hMd ((hz p).DM (by simp)), hzl]
    unfold ph
    rw [e1, Matrix.mul_add, ← Matrix.mul_assoc, LA_gauge hG hG' hΦU hΦ hΦI hM hMI hGG hp, hzz p hp]
    simp only [Matrix.add_mul, Matrix.mul_assoc]
    abel
  have hps : ∀ v, ps (LA G) G z p v = ps (LA G') G' z' (Φ p) (fderiv ℝ Φ p v) * M p := by
    intro v
    unfold ps
    rw [hph, hGG p hp, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hrho : (z p)ᴴ * G p * z p = (z' (Φ p))ᴴ * G' (Φ p) * z' (Φ p) := by
    rw [hzz p hp, hGG p hp, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hrho]
  have hpen : (pen (Wh E (LA G) p w) (mh E (LA G) G z p w)).det
      = (pen (Wh E (LA G') (Φ p) fun k => fderiv ℝ Φ p (w k))
          (mh E (LA G') G' z' (Φ p) fun k => fderiv ℝ Φ p (w k))).det := by
    refine pen_conj ((M p).map (algebraMap ℂ (GR (r * 2)))) _ _ _ _ ?_ ?_ ?_
    · have : ((M p).map (algebraMap ℂ (GR (r * 2)))).det = algebraMap ℂ (GR (r * 2)) (M p).det := by
        rw [RingHom.map_det]; rfl
      rw [this]; exact hMu.map _
    · ext1 i j
      simp only [mul_apply, map_apply, Wh, of_apply]
      simp only [mul_comm (H2 E _) (algebraMap ℂ (GR (r * 2)) _), al_mul_H2]
      rw [H2_sum, H2_sum]
      congr 1
      funext a b
      have := congrFun (congrFun (cv_gauge hG hG' hΦU hΦ hΦI hM hMI hGG hp (w a) (w b)) i) j
      rw [mul_apply, mul_apply] at this
      calc _ = (∑ k, M p i k * cv (LA G) p (w a) (w b) k j) / 2 := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
        _ = _ := by
            rw [this, Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
    · ext1 i j
      simp only [mul_apply, map_apply, mh, of_apply]
      simp only [mul_comm (H2 E _) (algebraMap ℂ (GR (r * 2)) _), al_mul_H2]
      rw [H2_sum, H2_sum]
      congr 1
      funext a b
      have e1 := congrFun (congrFun (hph (w a)) i) ()
      have e2 := congrFun (congrFun (hps (w b)) ()) j
      rw [mul_apply] at e1 e2
      calc _ = (∑ k, M p i k * ph (LA G) z p (w a) k ()) * ps (LA G) G z p (w b) () j := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
        _ = _ := by
            rw [← e1, e2, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [hpen]

/-- type `(r, r)` of the local form -/
theorem lform_type (hG : Gd G U) (hp : p ∈ U) {z : V → Matrix (Fin r) Unit ℂ}
    (hzc : ∀ (c : ℂ) v, z (c • v) = c • z v) (g : ℕ → ℝ → ℝ) (w : Fin (r * 2) → V) (c : ℂ) :
    lform g (LA G) G z p (fun k => c • w k) = c ^ r * conj c ^ r * lform g (LA G) G z p w := by
  have hph : ∀ v, ph (LA G) z p (c • v) = c • ph (LA G) z p v := by
    intro v; unfold ph; rw [hzc, LA_smul, Matrix.smul_mul, smul_add]
  have hps : ∀ v, ps (LA G) G z p (c • v) = conj c • ps (LA G) G z p v := by
    intro v; unfold ps; rw [hph, conjTranspose_smul, Matrix.smul_mul]; rfl
  have hl : ∀ (s : Prop) [Decidable s] (i j : Fin r) (v v' : V),
      lent (LA G) G z s i j p (c • v) (c • v') = (c * conj c) * lent (LA G) G z s i j p v v' := by
    intro s _ i j v v'
    unfold lent
    split_ifs
    · rw [hph, hph, hps, hps]; simp only [Matrix.smul_apply, smul_eq_mul]; ring
    · rw [cv_smul hG hp]; simp only [Matrix.smul_apply, smul_eq_mul]
  unfold lform
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  unfold lker
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun σ _ => ?_
  simp only [Function.comp, hl, mul_div_assoc, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, mul_pow]
  ring

end gauge

end
end P

namespace P
section

/-! ### Bundling the local form -/
section bundling
open scoped ContDiff ComplexConjugate
open Matrix

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {r : ℕ}

def ofMlin {n : ℕ} (f : (Fin n → V) → ℂ)
    (h : ∀ v k, IsLinearMap ℝ fun x => f (Function.update v k x)) :
    MultilinearMap ℝ (fun _ : Fin n => V) ℂ where
  toFun := f
  map_update_add' := by
    intro inst v k x y
    have := (h v k).map_add x y
    convert this
  map_update_smul' := by
    intro inst v k c x
    have := (h v k).map_smul c x
    convert this

theorem lin_sum {ι : Type*} (s : Finset ι) {f : ι → V → ℂ} (h : ∀ i ∈ s, IsLinearMap ℝ (f i)) :
    IsLinearMap ℝ fun x => ∑ i ∈ s, f i x where
  map_add x y := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i hi => (h i hi).map_add x y
  map_smul c x := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i hi => (h i hi).map_smul c x

theorem lin_mul {f : V → ℂ} (h : IsLinearMap ℝ f) (a : ℂ) : IsLinearMap ℝ fun x => a * f x where
  map_add x y := by rw [h.map_add, mul_add]
  map_smul c x := by rw [h.map_smul, mul_smul_comm]

theorem lin_prod {β : Fin r → V → V → ℂ} (h1 : ∀ j y, IsLinearMap ℝ fun x => β j x y)
    (h2 : ∀ j x, IsLinearMap ℝ fun y => β j x y) (v : Fin (r * 2) → V) (k : Fin (r * 2)) :
    IsLinearMap ℝ fun x => ∏ j, β j (Function.update v k x (finProdFinEquiv (j, 0)))
      (Function.update v k x (finProdFinEquiv (j, 1))) := by
  obtain ⟨⟨j0, e⟩, rfl⟩ := finProdFinEquiv.surjective k
  have hne : ∀ j ∈ Finset.univ.erase j0, ∀ (e' : Fin 2) x,
      Function.update v (finProdFinEquiv (j0, e)) x (finProdFinEquiv (j, e'))
        = v (finProdFinEquiv (j, e')) := by
    intro j hj e' x
    apply Function.update_of_ne
    intro h
    exact (Finset.ne_of_mem_erase hj) (Prod.ext_iff.1 (finProdFinEquiv.injective h)).1
  have hsplit : (fun x => ∏ j, β j (Function.update v (finProdFinEquiv (j0, e)) x (finProdFinEquiv (j, 0)))
      (Function.update v (finProdFinEquiv (j0, e)) x (finProdFinEquiv (j, 1))))
      = fun x => (∏ j ∈ Finset.univ.erase j0, β j (v (finProdFinEquiv (j, 0)))
          (v (finProdFinEquiv (j, 1)))) *
        β j0 (Function.update v (finProdFinEquiv (j0, e)) x (finProdFinEquiv (j0, 0)))
          (Function.update v (finProdFinEquiv (j0, e)) x (finProdFinEquiv (j0, 1))) := by
    funext x
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0), mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [hne j hj, hne j hj]
  rw [hsplit]
  apply lin_mul
  have h01 : (finProdFinEquiv (j0, (0 : Fin 2))) ≠ finProdFinEquiv (j0, 1) := by
    intro h; simpa using finProdFinEquiv.injective h
  fin_cases e
  · have : (fun x => β j0 (Function.update v (finProdFinEquiv (j0, 0)) x (finProdFinEquiv (j0, 0)))
          (Function.update v (finProdFinEquiv (j0, 0)) x (finProdFinEquiv (j0, 1))))
        = fun x => β j0 x (v (finProdFinEquiv (j0, 1))) := by
      funext x; rw [Function.update_self, Function.update_of_ne h01.symm]
    exact this ▸ h1 j0 _
  · have : (fun x => β j0 (Function.update v (finProdFinEquiv (j0, 1)) x (finProdFinEquiv (j0, 0)))
          (Function.update v (finProdFinEquiv (j0, 1)) x (finProdFinEquiv (j0, 1))))
        = fun x => β j0 (v (finProdFinEquiv (j0, 0))) x := by
      funext x; rw [Function.update_self, Function.update_of_ne h01]
    exact this ▸ h2 j0 _

variable {G : V → Matrix (Fin r) (Fin r) ℂ} {U : Set V} {p : V}

theorem cv_lin (hG : Gd G U) (hp : p ∈ U) (i j : Fin r) (y : V) :
    IsLinearMap ℝ fun x => cv (LA G) p x y i j := by
  have hd : ∀ v, DM (fun q => LA G q v) p := fun v => (LA_CM hG hp v).DM (by simp)
  constructor
  · intro x x'
    have h1 : dM (fun q => LA G q (x + x')) p y = dM (fun q => LA G q x) p y
        + dM (fun q => LA G q x') p y := by
      rw [← dM_add (hd x) (hd x')]
      congr 1; funext q; exact LA_add G q x x'
    have h2 : cv (LA G) p (x + x') y = cv (LA G) p x y + cv (LA G) p x' y := by
      unfold cv
      rw [h1, dM_vadd, LA_add]
      simp only [Matrix.add_mul, Matrix.mul_add]
      abel
    change cv (LA G) p (x + x') y i j = cv (LA G) p x y i j + cv (LA G) p x' y i j
    rw [h2]; rfl
  · intro c x
    have h0 : ∀ q, LA G q (c • x) = (c : ℂ) • LA G q x := fun q => LA_smul G q x (c : ℂ)
    have h1 : dM (fun q => LA G q (c • x)) p y = (c : ℂ) • dM (fun q => LA G q x) p y := by
      rw [← dM_smul (hd x)]
      congr 1; funext q; exact h0 q
    have h2 : cv (LA G) p (c • x) y = (c : ℂ) • cv (LA G) p x y := by
      unfold cv
      rw [h1, dM_vsmul, h0]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub]
    change cv (LA G) p (c • x) y i j = c • cv (LA G) p x y i j
    rw [h2]; rfl

theorem lent_lin (hG : Gd G U) (hp : p ∈ U) {z : V → Matrix (Fin r) Unit ℂ}
    (hza : ∀ v w, z (v + w) = z v + z w) (hzc : ∀ (c : ℂ) v, z (c • v) = c • z v)
    (s : Prop) [Decidable s] (i j : Fin r) (y : V) :
    IsLinearMap ℝ fun x => lent (LA G) G z s i j p x y := by
  unfold lent
  split_ifs
  · have hpa : ∀ v w, ph (LA G) z p (v + w) = ph (LA G) z p v + ph (LA G) z p w := by
      intro v w; unfold ph; rw [hza, LA_add, Matrix.add_mul]; abel
    have hpc : ∀ (c : ℝ) v, ph (LA G) z p (c • v) = (c : ℂ) • ph (LA G) z p v := by
      intro c v
      have h1 : z (c • v) = (c : ℂ) • z v := hzc c v
      have h2 : LA G p (c • v) = (c : ℂ) • LA G p v := LA_smul G p v (c : ℂ)
      unfold ph; rw [h1, h2, Matrix.smul_mul, smul_add]
    have hsa : ∀ v w, ps (LA G) G z p (v + w) = ps (LA G) G z p v + ps (LA G) G z p w := by
      intro v w; unfold ps; rw [hpa, conjTranspose_add, Matrix.add_mul]
    have hsc : ∀ (c : ℝ) v, ps (LA G) G z p (c • v) = (c : ℂ) • ps (LA G) G z p v := by
      intro c v; unfold ps; rw [hpc, conjTranspose_smul, Matrix.smul_mul]; simp
    constructor
    · intro x x'; simp only [hpa, hsa, Matrix.add_apply]; ring
    · intro c x; simp only [hpc, hsc, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]; ring
  · exact cv_lin hG hp i j y

theorem lent_anti {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : W → W → Matrix (Fin r) (Fin r) ℂ) (G : W → Matrix (Fin r) (Fin r) ℂ)
    (z : W → Matrix (Fin r) Unit ℂ) (s : Prop) [Decidable s] (i j : Fin r) (q x y : W) :
    lent A G z s i j q x y = -lent A G z s i j q y x := by
  unfold lent
  split_ifs
  · ring
  · rw [cv_anti]; rfl

theorem lent_lin' (hG : Gd G U) (hp : p ∈ U) {z : V → Matrix (Fin r) Unit ℂ}
    (hza : ∀ v w, z (v + w) = z v + z w) (hzc : ∀ (c : ℂ) v, z (c • v) = c • z v)
    (s : Prop) [Decidable s] (i j : Fin r) (x : V) :
    IsLinearMap ℝ fun y => lent (LA G) G z s i j p x y := by
  have h := lin_mul (lent_lin hG hp hza hzc s i j x) (-1)
  have e : (fun y => lent (LA G) G z s i j p x y) = fun y => (-1) * lent (LA G) G z s i j p y x := by
    funext y; rw [lent_anti]; ring
  rw [e]; exact h

variable [FiniteDimensional ℂ V]

instance finR : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V

theorem mcont {n : ℕ} (f : MultilinearMap ℝ (fun _ : Fin n => V) ℂ) : Continuous f := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  set b := Module.finBasis ℝ V
  have : ∀ v, f v = ∑ c : Fin n → Fin (Module.finrank ℝ V),
      (∏ i, b.repr (v i) (c i)) • f fun i => b (c i) := by
    intro v
    conv_lhs => rw [show v = fun i => ∑ l, b.repr (v i) l • b l from
      funext fun i => (b.sum_repr (v i)).symm]
    rw [f.map_sum]
    exact Finset.sum_congr rfl fun c _ => f.map_smul_univ _ _
  rw [show (f : (Fin n → V) → ℂ) = _ from funext this]
  refine continuous_finset_sum _ fun c _ => ?_
  have h1 : Continuous fun x : Fin n → V => ∏ i, b.repr (x i) (c i) :=
    continuous_finset_prod _ fun i _ =>
      ((b.coord (c i)).continuous_of_finiteDimensional).comp (continuous_apply i)
  exact h1.smul continuous_const

theorem alt_exists (hG : Gd G U) (hp : p ∈ U) {z : V → Matrix (Fin r) Unit ℂ}
    (hza : ∀ v w, z (v + w) = z v + z w) (hzc : ∀ (c : ℂ) v, z (c • v) = c • z v)
    (g : ℕ → ℝ → ℝ) :
    ∃ θ : V [⋀^Fin (r * 2)]→L[ℝ] ℂ, ∀ w, θ w = lform g (LA G) G z p w := by
  have hl : ∀ v k, IsLinearMap ℝ fun x => lker g (LA G) G z p (Function.update v k x) := by
    intro v k
    unfold lker
    refine lin_sum _ fun S _ => lin_mul (lin_mul (lin_sum _ fun σ _ => lin_mul ?_ _) _) _
    refine lin_prod (β := fun j x y => lent (LA G) G z (j ∈ S) (σ j) j p x y / 2) ?_ ?_ v k
    · intro j y
      have := lin_mul (lent_lin hG hp hza hzc (j ∈ S) (σ j) j y) (1 / 2)
      convert this using 2; ring
    · intro j x
      have := lin_mul (lent_lin' hG hp hza hzc (j ∈ S) (σ j) j x) (1 / 2)
      convert this using 2; ring
  let K : ContinuousMultilinearMap ℝ (fun _ : Fin (r * 2) => V) ℂ := ⟨ofMlin _ hl, mcont _⟩
  refine ⟨ContinuousMultilinearMap.alternatization K, fun w => ?_⟩
  rw [ContinuousMultilinearMap.alternatization_apply_apply]
  unfold lform
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  rfl

theorem alt_smooth {n : ℕ} {k : ℕ∞ω} {f : V → V [⋀^Fin n]→L[ℝ] ℂ}
    (h : ∀ w, ContDiffAt ℝ k (fun q => f q w) p) : ContDiffAt ℝ k f p := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  set b := Module.finBasis ℝ V
  let ev : (V [⋀^Fin n]→L[ℝ] ℂ) →ₗ[ℝ] ((Fin n → Fin (Module.finrank ℝ V)) → ℂ) :=
    { toFun := fun θ c => θ fun i => b (c i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : LinearMap.ker ev = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro θ θ' hh
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    exact Module.Basis.ext_alternating b fun c _ => congrFun hh c
  obtain ⟨L, hL⟩ := ev.exists_leftInverse_of_injective hinj
  have hf : f = fun q => LinearMap.toContinuousLinearMap L (fun c => f q fun i => b (c i)) := by
    funext q
    exact (LinearMap.congr_fun hL (f q)).symm
  rw [hf]
  exact (LinearMap.toContinuousLinearMap L).contDiff.contDiffAt.comp p
    (contDiffAt_pi.2 fun c => h _)

theorem local_main (hG : Gd G U) {z : V → Matrix (Fin r) Unit ℂ}
    (hza : ∀ v w, z (v + w) = z v + z w) (hzc : ∀ (c : ℂ) v, z (c • v) = c • z v)
    (hz : ∀ q, CM ∞ z q) (hzl : ∀ q v, dM z q v = z v)
    (g : ℕ → ℝ → ℝ) (hg : ∀ k ≤ r, ∀ t, HasDerivAt (g k) (-g (k + 1) t) t)
    (hgs : ∀ k ≤ r, ContDiff ℝ ∞ (g k)) (Om : V → V [⋀^Fin (r * 2)]→L[ℝ] ℂ)
    (a : ℂ)
    (hOm : ∀ q ∈ U, ∀ w, Om q w = a * lform g (LA G) G z q w) :
    ∀ q ∈ U, ContDiffAt ℝ ∞ Om q ∧ extDeriv Om q = 0 := by
  intro q hq
  have hev : ∀ w, (fun q => Om q w) =ᶠ[nhds q] fun q => a * lform g (LA G) G z q w := fun w =>
    Filter.eventually_of_mem (hG.op.mem_nhds hq) fun q' hq' => hOm q' hq' w
  have hlf : ∀ w, ContDiffAt ℝ ∞ (fun q => lform g (LA G) G z q w) q := fun w =>
    lform_CM (k := ∞) hgs (fun v => (LA_CM hG hq v).of_le (by simp)) ((hG.cm q hq).of_le (by simp))
      ((hz q).of_le (by simp)) w
  have hsm : ContDiffAt ℝ ∞ Om q := alt_smooth fun w =>
    (contDiffAt_const.mul (hlf w)).congr_of_eventuallyEq (hev w)
  refine ⟨hsm, ?_⟩
  have h3 : (3 : ℕ∞ω) ≤ ∞ := by
    change ((3 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)
    exact WithTop.coe_le_coe.2 le_top
  have hreal : ∀ᶠ q in nhds q, ((((z q)ᴴ * G q * z q) () ()).re : ℂ) = ((z q)ᴴ * G q * z q) () () := by
    refine Filter.eventually_of_mem (hG.op.mem_nhds hq) fun q' hq' => ?_
    have h : ((z q')ᴴ * G q' * z q')ᴴ = (z q')ᴴ * G q' * z q' := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, hG.herm q' hq', Matrix.mul_assoc]
    exact Complex.conj_eq_iff_re.1 (congrFun (congrFun h ()) ())
  ext w
  rw [extDeriv_apply (hsm.differentiableAt (by simp))]
  have := local_closed (fun v => (LA_CM hG hq v).of_le h3) ((hG.cm q hq).of_le h3)
    (LA_compat hG hq) ((hz q).of_le h3) (hzl q) hreal g hg
    (fun k hk => (hgs k hk).of_le (by exact_mod_cast le_top)) w
  have this' := congrArg (fun t => a * t) this
  simp only [mul_zero, Finset.mul_sum] at this'
  refine Eq.trans ?_ this'
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hev _).fderiv_eq, fderiv_const_mul ((hlf _).differentiableAt (by simp))]
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  change (-1 : ℂ) ^ (i : ℕ) * (a * _) = a * ((-1 : ℂ) ^ (i : ℕ) * _)
  rw [mul_left_comm]
  rfl

end bundling

end
end P

namespace P
section

/-! ### Globalisation -/
section global
open scoped ContDiff ComplexConjugate Manifold Bundle
open Matrix OMA.S_mo_244249 Bundle

variable {B F : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {X : Type*} [TopologicalSpace X] [ChartedSpace B X] [IsManifold 𝓘(ℂ, B) ω X]
  {EB : X → Type*} [TopologicalSpace (TotalSpace F EB)]
  [∀ x, AddCommGroup (EB x)] [∀ x, Module ℂ (EB x)] [∀ x, TopologicalSpace (EB x)]
  [FiberBundle F EB] [VectorBundle ℂ F EB]

theorem cI {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
    [NormedSpace ℂ W] {f : V → W} {p : V} (hf : DifferentiableAt ℂ f p) (v : V) :
    fderiv ℝ f p (Complex.I • v) = Complex.I • fderiv ℝ f p v := by
  rw [hf.fderiv_restrictScalars ℝ]
  exact (fderiv ℂ f p).map_smul _ _

theorem trans_smooth {c c' : OpenPartialHomeomorph X B} (hc : c ∈ atlas B X) (hc' : c' ∈ atlas B X)
    {y : B} (hy : y ∈ c.target) (hy' : c.symm y ∈ c'.source) :
    ContDiffAt ℂ ω (fun y => c' (c.symm y)) y := by
  have h1 : ContMDiffOn 𝓘(ℂ, B) 𝓘(ℂ, B) ω c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  have h2 : ContMDiffOn 𝓘(ℂ, B) 𝓘(ℂ, B) ω c' c'.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')
  exact ((h2.contMDiffAt (c'.open_source.mem_nhds hy')).comp y
    (h1.contMDiffAt (c.open_target.mem_nhds hy))).contDiffAt

omit [IsManifold 𝓘(ℂ, B) ω X] in
theorem realM [IsManifold 𝓘(ℂ, B) ω X] : IsManifold 𝓘(ℝ, B) ∞ X := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  intro y hy
  have hy1 : y ∈ e.target ∧ e.symm y ∈ e'.source := by simpa using hy
  have h := (trans_smooth he he' hy1.1 hy1.2).restrict_scalars ℝ
  exact (h.of_le le_top).contDiffWithinAt

variable [ContMDiffVectorBundle ω F EB 𝓘(ℂ, B)]

/-- coordinate change in a chart -/
def gM (t t' : Trivialization F (π F EB)) [t.IsLinear ℂ] [t'.IsLinear ℂ]
    (c : OpenPartialHomeomorph X B) (y : B) : F →L[ℂ] F := (t.coordChangeL ℂ t' (c.symm y) : F →L[ℂ] F)

theorem gM_smooth (t t' : Trivialization F (π F EB)) [MemTrivializationAtlas t]
    [MemTrivializationAtlas t'] {c : OpenPartialHomeomorph X B} (hc : c ∈ atlas B X)
    {y : B} (hy : y ∈ c.target) (h : c.symm y ∈ t.baseSet) (h' : c.symm y ∈ t'.baseSet) :
    ContDiffAt ℂ ω (gM t t' c) y := by
  have h1 : ContMDiffOn 𝓘(ℂ, B) 𝓘(ℂ, B) ω c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  exact ((contMDiffAt_coordChangeL (IB := 𝓘(ℂ, B)) (n := ω) h h').comp y
    (h1.contMDiffAt (c.open_target.mem_nhds hy))).contDiffAt

/-- the transition map between two bundle charts -/
def Tr (t t' : Trivialization F (π F EB)) [t.IsLinear ℂ] [t'.IsLinear ℂ]
    (c c' : OpenPartialHomeomorph X B) (q : B × F) : B × F := (c' (c.symm q.1), gM t t' c q.1 q.2)

variable [FiniteDimensional ℂ F]


def zc (q : B × F) : Matrix (Fin (Module.finrank ℂ F)) Unit ℂ := Matrix.of fun i _ => (Module.finBasis ℂ F).repr q.2 i

def zL (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B] (i : Fin (Module.finrank ℂ F)) : (B × F) →L[ℂ] ℂ :=
  (LinearMap.toContinuousLinearMap ((Module.finBasis ℂ F).coord i)).comp (ContinuousLinearMap.snd ℂ B F)

theorem zc_add (v w : B × F) : zc (v + w) = zc v + zc w := by ext; simp [zc]
theorem zc_smul (c : ℂ) (v : B × F) : zc (c • v) = c • zc v := by ext; simp [zc]
theorem zc_CM (q : B × F) : CM ∞ (zc : B × F → Matrix (Fin (Module.finrank ℂ F)) Unit ℂ) q := fun i _ =>
  ((zL B i).restrictScalars ℝ).contDiff.contDiffAt
theorem zc_dM (q v : B × F) : dM (zc : B × F → Matrix (Fin (Module.finrank ℂ F)) Unit ℂ) q v = zc v := by
  ext i j
  have : (fun q : B × F => zc q i j) = (zL B i).restrictScalars ℝ := rfl
  simp only [dM, of_apply]
  rw [this, ContinuousLinearMap.fderiv]; rfl

def MM (t t' : Trivialization F (π F EB)) [t.IsLinear ℂ] [t'.IsLinear ℂ]
    (c : OpenPartialHomeomorph X B) (q : B × F) : Matrix (Fin (Module.finrank ℂ F)) (Fin (Module.finrank ℂ F)) ℂ :=
  Matrix.of fun k i => (Module.finBasis ℂ F).repr (gM t t' c q.1 ((Module.finBasis ℂ F) i)) k

omit [IsManifold 𝓘(ℂ, B) ω X] [ContMDiffVectorBundle ω F EB 𝓘(ℂ, B)] in
theorem MM_expand (t t' : Trivialization F (π F EB)) [t.IsLinear ℂ] [t'.IsLinear ℂ]
    (c : OpenPartialHomeomorph X B) (c' : OpenPartialHomeomorph X B) (q : B × F) :
    zc (Tr t t' c c' q) = MM t t' c q * zc q := by
  ext i j
  simp only [zc, Tr, MM, mul_apply, of_apply]
  conv_lhs => rw [← (Module.finBasis ℂ F).sum_repr q.2, map_sum, map_sum, Finsupp.finset_sum_apply]
  exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]

theorem MM_smooth (t t' : Trivialization F (π F EB)) [MemTrivializationAtlas t]
    [MemTrivializationAtlas t'] {c : OpenPartialHomeomorph X B} (hc : c ∈ atlas B X)
    {q : B × F} (hy : q.1 ∈ c.target) (h : c.symm q.1 ∈ t.baseSet) (h' : c.symm q.1 ∈ t'.baseSet)
    (k i : Fin (Module.finrank ℂ F)) : ContDiffAt ℂ ω (fun q => MM t t' c q k i) q := by
  have h1 : ContDiffAt ℂ ω (fun q : B × F => gM t t' c q.1 ((Module.finBasis ℂ F) i)) q :=
    ((gM_smooth t t' hc hy h h').comp q contDiffAt_fst).clm_apply contDiffAt_const
  exact (LinearMap.toContinuousLinearMap ((Module.finBasis ℂ F).coord k)).contDiff.contDiffAt.comp q h1

theorem Tr_smooth (t t' : Trivialization F (π F EB)) [MemTrivializationAtlas t]
    [MemTrivializationAtlas t'] {c c' : OpenPartialHomeomorph X B} (hc : c ∈ atlas B X)
    (hc' : c' ∈ atlas B X) {q : B × F} (hy : q.1 ∈ c.target) (h : c.symm q.1 ∈ t.baseSet)
    (h' : c.symm q.1 ∈ t'.baseSet) (hs : c.symm q.1 ∈ c'.source) :
    ContDiffAt ℂ ω (Tr t t' c c') q :=
  ((trans_smooth hc hc' hy hs).comp q contDiffAt_fst).prodMk
    (((gM_smooth t t' hc hy h h').comp q contDiffAt_fst).clm_apply contDiffAt_snd)

/-- Gram matrix in a bundle chart, as a function on the model of the total space -/
def Gt (h : HermitianMetric B F EB) (t : Trivialization F (π F EB)) (c : OpenPartialHomeomorph X B)
    (q : B × F) : Matrix (Fin (Module.finrank ℂ F)) (Fin (Module.finrank ℂ F)) ℂ :=
  Matrix.of fun i j => h.toFun (c.symm q.1) (t.symm (c.symm q.1) ((Module.finBasis ℂ F) i)) (t.symm (c.symm q.1) ((Module.finBasis ℂ F) j))

def Ut (t : Trivialization F (π F EB)) (c : OpenPartialHomeomorph X B) : Set (B × F) :=
  {q | q.1 ∈ c.target ∧ c.symm q.1 ∈ t.baseSet}

omit [IsManifold 𝓘(ℂ, B) ω X] [ContMDiffVectorBundle ω F EB 𝓘(ℂ, B)] [FiniteDimensional ℂ F]
  [∀ x, AddCommGroup (EB x)] [∀ x, Module ℂ (EB x)] [VectorBundle ℂ F EB] in
theorem Ut_open (t : Trivialization F (π F EB)) (c : OpenPartialHomeomorph X B) : IsOpen (Ut t c) :=
  (c.isOpen_inter_preimage_symm t.open_baseSet).preimage continuous_fst

omit [IsManifold 𝓘(ℂ, B) ω X] [ContMDiffVectorBundle ω F EB 𝓘(ℂ, B)] in
theorem symm_change (t t' : Trivialization F (π F EB)) [t.IsLinear ℂ] [t'.IsLinear ℂ] {x : X}
    (h : x ∈ t.baseSet) (h' : x ∈ t'.baseSet) (v : F) :
    t.symm x v = ∑ k, (Module.finBasis ℂ F).repr (t.coordChangeL ℂ t' x v) k • t'.symm x ((Module.finBasis ℂ F) k) := by
  have h1 : t.symm x v = t'.symm x (t.coordChangeL ℂ t' x v) := by
    rw [t.coordChangeL_apply t' ⟨h, h'⟩, t'.symm_apply_apply_mk h']
  have h2 : ∀ w, t'.symm x w = t'.symmₗ ℂ x w := fun w => by
    rw [Trivialization.coe_symmₗ (hb := h')]
  rw [h1]
  conv_lhs => rw [← (Module.finBasis ℂ F).sum_repr (t.coordChangeL ℂ t' x v)]
  rw [h2, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, h2]

omit [IsManifold 𝓘(ℂ, B) ω X] [ContMDiffVectorBundle ω F EB 𝓘(ℂ, B)] in
theorem Gt_change (h : HermitianMetric B F EB) (t t' : Trivialization F (π F EB)) [t.IsLinear ℂ]
    [t'.IsLinear ℂ] (c c' : OpenPartialHomeomorph X B) (q : B × F) (h1 : c.symm q.1 ∈ t.baseSet)
    (h2 : c.symm q.1 ∈ t'.baseSet) (h3 : c.symm q.1 ∈ c'.source) :
    Gt h t c q = (MM t t' c q)ᴴ * Gt h t' c' (Tr t t' c c' q) * MM t t' c q := by
  ext i j
  have hx : c'.symm (Tr t t' c c' q).1 = c.symm q.1 := c'.left_inv h3
  have hG' : ∀ i j, Gt h t' c' (Tr t t' c c' q) i j
      = h.toFun (c.symm q.1) (t'.symm (c.symm q.1) ((Module.finBasis ℂ F) i)) (t'.symm (c.symm q.1) ((Module.finBasis ℂ F) j)) :=
    fun i j => congrArg (fun x => h.toFun x (t'.symm x ((Module.finBasis ℂ F) i)) (t'.symm x ((Module.finBasis ℂ F) j))) hx
  simp only [mul_apply, conjTranspose_apply, hG']
  change h.toFun (c.symm q.1) (t.symm (c.symm q.1) ((Module.finBasis ℂ F) i)) (t.symm (c.symm q.1) ((Module.finBasis ℂ F) j)) = _
  rw [symm_change t t' h1 h2 ((Module.finBasis ℂ F) i), symm_change t t' h1 h2 ((Module.finBasis ℂ F) j)]
  simp only [map_sum, LinearMap.map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum, map_smul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [MM, gM, of_apply, Complex.star_def]
  simp only [ContinuousLinearEquiv.coe_coe]
  ring

theorem Gt_good (h : HermitianMetric B F EB) (t : Trivialization F (π F EB))
    [MemTrivializationAtlas t] {c : OpenPartialHomeomorph X B} (hc : c ∈ atlas B X) :
    Gd (Gt h t c) (Ut t c) := by
  refine ⟨Ut_open t c, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · -- smoothness
    set x := c.symm q.1 with hx
    set t' := trivializationAt F EB x
    have hx' : x ∈ t'.baseSet := mem_baseSet_trivializationAt F EB x
    have hreal : IsManifold 𝓘(ℝ, B) ∞ X := realM
    have hsm : CM ∞ (Gt h t' c) q := by
      intro i j
      have h1 : ContMDiffOn 𝓘(ℝ, B) 𝓘(ℝ, B) ∞ c.symm c.target :=
        contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
      have h2 := (h.smooth x ((Module.finBasis ℂ F) i) ((Module.finBasis ℂ F) j)).contMDiffAt (t'.open_baseSet.mem_nhds hx')
      have h3 := (h2.comp q.1 (h1.contMDiffAt (c.open_target.mem_nhds hq.1))).contDiffAt
      exact h3.comp q contDiffAt_fst
    have hM : CM ∞ (MM t t' c) q := fun i j =>
      ((MM_smooth t t' hc hq.1 hq.2 hx' i j).restrict_scalars ℝ).of_le le_top
    have h4 := (hM.star.mul hsm).mul hM
    intro i j
    refine (h4 i j).congr_of_eventuallyEq ?_
    filter_upwards [((Ut_open t c).inter (Ut_open t' c)).mem_nhds ⟨hq, hq.1, hx'⟩] with q' hq'
    have h5 : ∀ q', (Gt h t' c) (Tr t t' c c q') = Gt h t' c (c (c.symm q'.1), q'.2) := fun _ => rfl
    have h6 : c (c.symm q'.1) = q'.1 := c.right_inv hq'.1.1
    have := Gt_change h t t' c c q' hq'.1.2 hq'.2.2 (c.map_target hq'.1.1)
    rw [h5, h6] at this
    rw [this]
  · ext i j
    exact h.symm _ _ _
  · rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    set x := c.symm q.1
    have hlin : t.symmₗ ℂ x (∑ j, v j • (Module.finBasis ℂ F) j) = ∑ j, v j • t.symm x ((Module.finBasis ℂ F) j) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul, Trivialization.coe_symmₗ (hb := hq.2)]
    have h1 : h.toFun x (∑ i, v i • t.symm x ((Module.finBasis ℂ F) i)) (∑ j, v j • t.symm x ((Module.finBasis ℂ F) j)) = 0 := by
      have : h.toFun x (∑ i, v i • t.symm x ((Module.finBasis ℂ F) i)) (∑ j, v j • t.symm x ((Module.finBasis ℂ F) j))
          = ∑ i, conj (v i) * (Gt h t c q *ᵥ v) i := by
        simp only [map_sum, LinearMap.map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply,
          smul_eq_mul, map_smul, mulVec, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [Gt, of_apply]; ring
      rw [this, hv0]; simp
    have h2 : ∑ j, v j • t.symm x ((Module.finBasis ℂ F) j) = 0 := by
      by_contra hne
      have := h.pos x _ hne
      rw [h1] at this
      simp at this
    rw [← hlin] at h2
    have h3 : ∑ j, v j • (Module.finBasis ℂ F) j = 0 := by
      have h4 := congrArg (fun w => (t ⟨x, w⟩).2) h2
      have h5 : ∀ w, (t ⟨x, t.symmₗ ℂ x w⟩).2 = w := fun w => by
        rw [Trivialization.coe_symmₗ (hb := hq.2), t.apply_mk_symm hq.2]
      have h6 : (t ⟨x, (0 : EB x)⟩).2 = 0 := by
        have := h5 0; rwa [map_zero] at this
      simpa only [h5, h6] using h4
    apply hv
    funext j
    have := congrArg (fun w => (Module.finBasis ℂ F).repr w j) h3
    simpa [Finsupp.single_apply] using this

end global

end
end P

namespace P
section

/-! ### The global form -/
section globalform
open scoped ContDiff ComplexConjugate Manifold Bundle
open Matrix OMA.S_mo_244249 Bundle

variable {B F : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {X : Type*} [TopologicalSpace X] [ChartedSpace B X] [IsManifold 𝓘(ℂ, B) ω X]
  {EB : X → Type*} [TopologicalSpace (TotalSpace F EB)]
  [∀ x, AddCommGroup (EB x)] [∀ x, Module ℂ (EB x)] [∀ x, TopologicalSpace (EB x)]
  [FiberBundle F EB] [VectorBundle ℂ F EB] [ContMDiffVectorBundle ω F EB 𝓘(ℂ, B)]
  [FiniteDimensional ℂ F]


/-- coordinates of a point in the preferred chart at that point -/
def pt (p : TotalSpace F EB) : B × F := (chartAt B p.proj p.proj, (trivializationAt F EB p.proj p).2)

def Gp (h : HermitianMetric B F EB) (x : X) : B × F → Matrix (Fin (Module.finrank ℂ F)) (Fin (Module.finrank ℂ F)) ℂ :=
  Gt h (trivializationAt F EB x) (chartAt B x)

omit [IsManifold 𝓘(ℂ, B) ω X] [ContMDiffVectorBundle ω F EB 𝓘(ℂ, B)] [FiniteDimensional ℂ F]
  [∀ x, AddCommGroup (EB x)] [∀ x, Module ℂ (EB x)] [VectorBundle ℂ F EB] in
theorem pt_mem (p : TotalSpace F EB) : pt p ∈ Ut (trivializationAt F EB p.proj) (chartAt B p.proj) := by
  refine ⟨(chartAt B p.proj).map_source (mem_chart_source B p.proj), ?_⟩
  change (chartAt B p.proj).symm (chartAt B p.proj p.proj) ∈ _
  rw [(chartAt B p.proj).left_inv (mem_chart_source B p.proj)]
  exact mem_baseSet_trivializationAt F EB p.proj

/-- value of the global form -/
def gval (g : ℕ → ℝ → ℝ) (h : HermitianMetric B F EB) (p : TotalSpace F EB)
    (w : Fin ((Module.finrank ℂ F) * 2) → B × F) : ℂ :=
  lform g (LA (Gp h p.proj)) (Gp h p.proj) zc (pt p) w

variable [FiniteDimensional ℂ B]

theorem exists_form (g : ℕ → ℝ → ℝ) (h : HermitianMetric B F EB) (a : ℂ) :
    ∃ Θ : Form (J B F) (TotalSpace F EB) ((Module.finrank ℂ F) * 2), ∀ p w, Θ p w = a * gval g h p w := by
  have : ∀ p : TotalSpace F EB, ∃ θ : (B × F) [⋀^Fin ((Module.finrank ℂ F) * 2)]→L[ℝ] ℂ, ∀ w, θ w = gval g h p w :=
    fun p => alt_exists (Gt_good h (trivializationAt F EB p.proj) (chart_mem_atlas B p.proj))
      (pt_mem p) zc_add zc_smul g
  choose Θ hΘ using this
  refine ⟨fun p => a • Θ p, fun p w => ?_⟩
  exact congrArg (fun t => a * t) (hΘ p w)

theorem atlas_total {e : OpenPartialHomeomorph (TotalSpace F EB) (ModelProd B F)}
    (he : e ∈ atlas (ModelProd B F) (TotalSpace F EB)) :
    ∃ t : Trivialization F (π F EB), MemTrivializationAtlas t ∧ ∃ c ∈ atlas B X,
      e = t.toOpenPartialHomeomorph ≫ₕ c.prod (OpenPartialHomeomorph.refl F) := by
  obtain ⟨e1, he1, e2, he2, rfl⟩ := he
  obtain ⟨t, ht, rfl⟩ := he1
  obtain ⟨c, hc, c', hc', rfl⟩ := he2
  rw [chartedSpaceSelf_atlas] at hc'
  subst hc'
  exact ⟨t, ⟨ht⟩, c, hc, rfl⟩

theorem inChart_eq (g : ℕ → ℝ → ℝ) (hgs : ∀ k ≤ (Module.finrank ℂ F), ContDiff ℝ 1 (g k)) (h : HermitianMetric B F EB)
    (Θ : Form (J B F) (TotalSpace F EB) ((Module.finrank ℂ F) * 2)) (hΘ : ∀ p w, Θ p w = gval g h p w)
    (t : Trivialization F (π F EB)) [MemTrivializationAtlas t]
    {c : OpenPartialHomeomorph X B} (hc : c ∈ atlas B X)
    (he : t.toOpenPartialHomeomorph ≫ₕ c.prod (OpenPartialHomeomorph.refl F)
      ∈ atlas (ModelProd B F) (TotalSpace F EB))
    {y : B × F} (hy : y ∈ Ut t c) (w : Fin ((Module.finrank ℂ F) * 2) → B × F) :
    Θ.inChart (t.toOpenPartialHomeomorph ≫ₕ c.prod (OpenPartialHomeomorph.refl F)) y w
      = lform g (LA (Gt h t c)) (Gt h t c) zc y w := by
  set e := t.toOpenPartialHomeomorph ≫ₕ c.prod (OpenPartialHomeomorph.refl F) with hedef
  have hes : ∀ q ∈ Ut t c, (e.extend (J B F)).symm q = ⟨c.symm q.1, t.symm (c.symm q.1) q.2⟩ := by
    intro q hq
    rw [t.mk_symm hq.2]
    rfl
  set x := c.symm y.1 with hx
  set p : TotalSpace F EB := (e.extend (J B F)).symm y with hp
  have hpe : p = ⟨x, t.symm x y.2⟩ := hes y hy
  have hpx : p.proj = x := by rw [hpe]
  set t' := trivializationAt F EB p.proj with ht'
  set c' := chartAt B p.proj with hc'
  have hxt' : c.symm y.1 ∈ t'.baseSet := by
    rw [← hx, ← hpx]; exact mem_baseSet_trivializationAt F EB p.proj
  have hxc' : c.symm y.1 ∈ c'.source := by
    rw [← hx, ← hpx]; exact mem_chart_source B p.proj
  have hc'a : c' ∈ atlas B X := chart_mem_atlas B p.proj
  -- the open set where the transition map is defined
  set U : Set (B × F) := {q | q ∈ Ut t c ∧ (q ∈ Ut t' c ∧ c.symm q.1 ∈ c'.source)} with hU
  have hUo : IsOpen U := by
    have h1 : IsOpen {q : B × F | q.1 ∈ c.target ∧ c.symm q.1 ∈ c'.source} :=
      (c.isOpen_inter_preimage_symm c'.open_source).preimage continuous_fst
    have h2 : U = Ut t c ∩ (Ut t' c ∩ {q : B × F | q.1 ∈ c.target ∧ c.symm q.1 ∈ c'.source}) := by
      ext q; simp only [hU, Set.mem_setOf_eq, Set.mem_inter_iff, Ut]; tauto
    rw [h2]
    exact (Ut_open t c).inter ((Ut_open t' c).inter h1)
  have hyU : y ∈ U := ⟨hy, ⟨hy.1, hxt'⟩, hxc'⟩
  have hTr : ∀ q ∈ U, ContDiffAt ℂ ω (Tr t t' c c') q := fun q hq =>
    Tr_smooth t t' hc hc'a hq.1.1 hq.1.2 hq.2.1.2 hq.2.2
  -- the derivative of the inverse chart is that of the transition map
  have hD : ∀ v : B × F, (mfderivWithin 𝓘(ℂ, B × F) (J B F) (e.extend (J B F)).symm
      (Set.range (J B F)) y : B × F →L[ℂ] B × F) v = fderiv ℝ (Tr t t' c c') y v := by
    intro v
    have hmd : MDifferentiableWithinAt 𝓘(ℂ, B × F) (J B F) (e.extend (J B F)).symm
        (Set.range (J B F)) y := by
      have hman : IsManifold (J B F) ω (TotalSpace F EB) := inferInstance
      have h1 := contMDiffOn_extend_symm (I := J B F) (n := ω) (IsManifold.subset_maximalAtlas he)
      have hyt : y ∈ (J B F) '' e.target := by
        refine ⟨y, ?_, rfl⟩
        simp only [hedef, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.prod_target,
          OpenPartialHomeomorph.refl_target]
        refine ⟨⟨hy.1, trivial⟩, ?_⟩
        exact t.mem_target.2 hy.2
      have h2 : (J B F) '' e.target ∈ nhds y := by
        have : (J B F) '' e.target = e.target := by
          ext q; constructor
          · rintro ⟨q', hq', rfl⟩; exact hq'
          · intro hq; exact ⟨q, hq, rfl⟩
        rw [this] at hyt ⊢
        exact e.open_target.mem_nhds hyt
      exact ((h1.contMDiffAt h2).mdifferentiableAt (by simp)).mdifferentiableWithinAt
    have hmf : (mfderivWithin 𝓘(ℂ, B × F) (J B F) (e.extend (J B F)).symm
        (Set.range (J B F)) y : B × F →L[ℂ] B × F)
        = fderivWithin ℂ (writtenInExtChartAt 𝓘(ℂ, B × F) (J B F) y (e.extend (J B F)).symm)
          ((extChartAt 𝓘(ℂ, B × F) y).symm ⁻¹' Set.range (J B F) ∩ Set.range 𝓘(ℂ, B × F))
          (extChartAt 𝓘(ℂ, B × F) y y) := by
      unfold mfderivWithin
      exact if_pos hmd
    have hset : (extChartAt 𝓘(ℂ, B × F) y).symm ⁻¹' Set.range (J B F) ∩ Set.range 𝓘(ℂ, B × F)
        = Set.univ := by
      have hr : Set.range (J B F) = Set.univ := by simp
      rw [hr]; simp
    rw [hmf, hset, fderivWithin_univ]
    have hw : (writtenInExtChartAt 𝓘(ℂ, B × F) (J B F) y (e.extend (J B F)).symm)
        =ᶠ[nhds y] Tr t t' c c' := by
      filter_upwards [hUo.mem_nhds hyU] with q hq
      change extChartAt (J B F) p ((e.extend (J B F)).symm q) = _
      rw [hes q hq.1, FiberBundle.extChartAt]
      change ((extChartAt 𝓘(ℂ, B) p.proj) (t' ⟨c.symm q.1, t.symm (c.symm q.1) q.2⟩).1,
        (t' ⟨c.symm q.1, t.symm (c.symm q.1) q.2⟩).2) = _
      have h3 : (t' ⟨c.symm q.1, t.symm (c.symm q.1) q.2⟩).1 = c.symm q.1 :=
        t'.coe_fst' hq.2.1.2
      rw [h3, ← t.coordChangeL_apply t' ⟨hq.1.2, hq.2.1.2⟩ (R := ℂ)]
      simp [Tr, gM, hc']
    have h4 : fderiv ℂ (writtenInExtChartAt 𝓘(ℂ, B × F) (J B F) y (e.extend (J B F)).symm) y
        = fderiv ℂ (Tr t t' c c') y := hw.fderiv_eq
    rw [((hTr y hyU).differentiableAt (by simp)).fderiv_restrictScalars ℝ, ← h4]
    rfl
  have hval : Θ.inChart e y w = Θ p fun k => fderiv ℝ (Tr t t' c c') y (w k) := by
    change Θ p _ = _
    congr 1
    funext k
    exact hD (w k)
  rw [hval]
  refine (hΘ p _).trans ?_
  unfold gval
  have hpt : pt p = Tr t t' c c' y := by
    have h5 : (t' p).2 = gM t t' c y.1 y.2 := by
      rw [gM, ContinuousLinearEquiv.coe_coe, t.coordChangeL_apply t' ⟨hy.2, hxt'⟩, ← hx, ← hpe]
    refine Prod.ext ?_ h5
    change c' p.proj = c' (c.symm y.1)
    rw [hpx]
  rw [hpt]
  have hG := Gt_good h t hc
  have hGU : Gd (Gt h t c) U := ⟨hUo, fun q hq => hG.cm q hq.1, fun q hq => hG.herm q hq.1,
    fun q hq => hG.unit q hq.1⟩
  have hG' := Gt_good h t' hc'a
  symm
  refine lform_gauge (Φ := Tr t t' c c') (M := MM t t' c) hGU hG' ?_ ?_ ?_ ?_ ?_ ?_ hyU
    zc_CM zc_dM zc_CM zc_dM ?_ g hgs w
  · intro q hq
    refine ⟨c'.map_source hq.2.2, ?_⟩
    change c'.symm (c' (c.symm q.1)) ∈ t'.baseSet
    rw [c'.left_inv hq.2.2]; exact hq.2.1.2
  · exact fun q hq => ((hTr q hq).restrict_scalars ℝ).of_le le_top
  · exact fun q hq v => cI ((hTr q hq).differentiableAt (by simp)) v
  · exact fun q hq i j =>
      ((MM_smooth t t' hc hq.1.1 hq.1.2 hq.2.1.2 i j).restrict_scalars ℝ).of_le le_top
  · intro q hq v
    ext i j
    exact cI ((MM_smooth t t' hc hq.1.1 hq.1.2 hq.2.1.2 i j).differentiableAt (by simp)) v
  · exact fun q hq => Gt_change h t t' c c' q hq.1.2 hq.2.1.2 hq.2.2
  · exact fun q _ => MM_expand t t' c c' q

/-- smoothness, closedness and type of the global form -/
theorem global_main (g : ℕ → ℝ → ℝ) (hg : ∀ k ≤ (Module.finrank ℂ F), ∀ t, HasDerivAt (g k) (-g (k + 1) t) t)
    (hgs : ∀ k ≤ (Module.finrank ℂ F), ContDiff ℝ ∞ (g k)) (h : HermitianMetric B F EB)
    (a : ℂ)
    (Θ : Form (J B F) (TotalSpace F EB) ((Module.finrank ℂ F) * 2)) (hΘ : ∀ p w, Θ p w = a * gval g h p w) :
    Θ.IsSmooth ∧ Θ.IsClosed ∧ Θ.IsOfType (Module.finrank ℂ F) (Module.finrank ℂ F) := by
  obtain ⟨Θ0, hΘ0'⟩ := exists_form g h 1
  have hΘ0 : ∀ p w, Θ0 p w = gval g h p w := fun p w => by rw [hΘ0', one_mul]
  have key : ∀ e ∈ atlas (ModelProd B F) (TotalSpace F EB), ∀ y ∈ (e.extend (J B F)).target,
      ContDiffAt ℝ ∞ (Θ.inChart e) y ∧ extDeriv (Θ.inChart e) y = 0 := by
    intro e he y hy
    obtain ⟨t, ht, c, hc, rfl⟩ := atlas_total he
    have hyU : y ∈ Ut t c := by
      rw [OpenPartialHomeomorph.extend_target] at hy
      have hy1 := hy.1
      simp only [Set.mem_preimage, OpenPartialHomeomorph.trans_target,
        OpenPartialHomeomorph.prod_target, OpenPartialHomeomorph.refl_target] at hy1
      exact ⟨hy1.1.1, t.mem_target.1 hy1.2⟩
    exact local_main (Gt_good h t hc) zc_add zc_smul zc_CM zc_dM g hg hgs _ a
      (fun q hq w => by
        rw [← inChart_eq g (fun k hk => (hgs k hk).of_le (by exact_mod_cast le_top)) h Θ0 hΘ0
          t hc he hq w]
        refine (hΘ _ _).trans ?_
        exact congrArg (fun t => a * t) (hΘ0 _ _).symm) y hyU
  refine ⟨fun e he y hy => (key e he y hy).1.contDiffWithinAt, fun e he y hy => (key e he y hy).2, ?_⟩
  intro p c w
  rw [hΘ, hΘ, mul_left_comm]
  congr 1
  exact lform_type (Gt_good h (trivializationAt F EB p.proj) (chart_mem_atlas B p.proj)) (pt_mem p)
    zc_smul g w c

end globalform

end
end P

namespace P
section

/-! ### Top coefficient on a fibre -/
section fibrealg
open scoped ComplexConjugate
open Matrix

theorem EE_swap {N : ℕ} (a b c d : Fin N → ℂ) : EE a b * EE c d = -(EE a d * EE c b) := by
  apply valL_inj
  have h1 := iota_swap (N := N) b c
  have h2 := iota_swap (N := N) b d
  have h3 := iota_swap (N := N) c d
  simp only [map_neg, map_mul, valL_EE]
  generalize ExteriorAlgebra.ι ℂ a = a at *
  generalize ExteriorAlgebra.ι ℂ b = b at *
  generalize ExteriorAlgebra.ι ℂ c = c at *
  generalize ExteriorAlgebra.ι ℂ d = d at *
  calc a * b * (c * d) = a * (b * c) * d := by simp only [mul_assoc]
    _ = -(a * c * (b * d)) := by rw [h1]; simp only [mul_assoc, mul_neg, neg_mul]
    _ = a * (c * d) * b := by rw [h2]; simp only [mul_assoc, mul_neg, neg_neg]
    _ = -(a * d * (c * b)) := by rw [h3]; simp only [mul_assoc, mul_neg, neg_mul]

theorem EE_bilin {N r : ℕ} (P Q : Fin r → ℂ) (u v : Fin r → Fin N → ℂ) :
    EE (∑ j, P j • u j) (∑ k, Q k • v k)
      = ∑ k, (∑ j, algebraMap ℂ (GR N) (P j) * EE (u j) (v k)) * algebraMap ℂ (GR N) (Q k) := by
  apply valL_inj
  simp only [valL_EE, map_sum, map_mul, map_smul, AlgHom.commutes, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Algebra.commutes (Q k), ← Algebra.smul_def, ← Algebra.smul_def, smul_mul_assoc,
    mul_smul_comm, smul_comm]

theorem H2_EE {N : ℕ} (u v : Fin N → ℂ) : (H2 E fun a b => u a * v b) = EE u v := by
  have hu : ∀ u : Fin N → ℂ, u = ∑ a, u a • Pi.single a (1 : ℂ) := by
    intro u; ext i; simp [Finset.sum_apply, Pi.single_apply]
  apply valL_inj
  conv_rhs => rw [valL_EE, hu u, hu v]
  simp only [H2, E, valL_EE, map_sum, map_mul, map_smul, AlgHom.commutes, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← map_mul, ← Algebra.smul_def, smul_mul_assoc, mul_smul_comm, smul_smul]

def th {r : ℕ} (s : ℂ) (j : Fin r) : Fin (r * 2) → ℂ :=
  Pi.single (finProdFinEquiv (j, 0)) 1 + s • Pi.single (finProdFinEquiv (j, 1)) 1

theorem EE_self {N : ℕ} (a : Fin N → ℂ) : EE a a = 0 := by
  apply valL_inj
  rw [valL_EE, map_zero, ExteriorAlgebra.ι_sq_zero]

theorem th_diag {r : ℕ} (j : Fin r) :
    EE (th Complex.I j) (th (-Complex.I) j)
      = algebraMap ℂ (GR (r * 2)) (-2 * Complex.I) *
        E (finProdFinEquiv (j, 0)) (finProdFinEquiv (j, 1)) := by
  set a : Fin (r * 2) → ℂ := Pi.single (finProdFinEquiv (j, 0)) 1 with ha
  set b : Fin (r * 2) → ℂ := Pi.single (finProdFinEquiv (j, 1)) 1 with hb
  apply valL_inj
  have h1 := iota_swap b a
  have ha0 : ExteriorAlgebra.ι ℂ a * ExteriorAlgebra.ι ℂ a = 0 := ExteriorAlgebra.ι_sq_zero a
  have hb0 : ExteriorAlgebra.ι ℂ b * ExteriorAlgebra.ι ℂ b = 0 := ExteriorAlgebra.ι_sq_zero b
  rw [map_mul, AlgHom.commutes, ← Algebra.smul_def, E, valL_EE, valL_EE]
  simp only [th, ← ha, ← hb, map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    ha0, hb0, h1, smul_zero, zero_add, add_zero, smul_neg]
  module

theorem det_th {r : ℕ} : (Matrix.of fun j k : Fin r => EE (th Complex.I j) (th (-Complex.I) k)).det
      = (r.factorial : ℂ) • ∏ j, EE (th Complex.I j) (th (-Complex.I) j) := by
  set F : Equiv.Perm (Fin r) → GR (r * 2) := fun σ =>
    ∏ j, EE (th Complex.I (σ j)) (th (-Complex.I) j) with hF
  have hstep : ∀ (σ : Equiv.Perm (Fin r)) (a b : Fin r), a ≠ b → F (σ * Equiv.swap a b) = -F σ := by
    intro σ a b hab
    have hb : b ∈ Finset.univ.erase a := by simp [hab.symm]
    simp only [hF]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
      ← Finset.mul_prod_erase _ _ hb, ← Finset.mul_prod_erase Finset.univ
        (fun j => EE (th Complex.I (σ j)) (th (-Complex.I) j)) (Finset.mem_univ a),
      ← Finset.mul_prod_erase _ (fun j => EE (th Complex.I (σ j)) (th (-Complex.I) j)) hb,
      ← mul_assoc, ← mul_assoc, ← neg_mul]
    congr 1
    · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      rw [EE_swap]
      exact congrArg Neg.neg (mul_comm _ _)
    · refine Finset.prod_congr rfl fun j hj => ?_
      have h1 : j ≠ b := Finset.ne_of_mem_erase hj
      have h2 : j ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h2 h1]
  have hall : ∀ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : GR (r * 2)) * F σ = F 1 := by
    intro σ
    induction σ using Equiv.Perm.swap_induction_on' with
    | one => simp
    | mul_swap σ a b hab ih =>
      rw [hstep σ a b hab, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab, ← ih]
      push_cast; ring
  rw [det_apply']
  simp only [of_apply]
  rw [Finset.sum_congr rfl fun σ _ => hall σ, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  rfl

theorem top_flat {r : ℕ} (P Q : Matrix (Fin r) (Fin r) ℂ) :
    top (r * 2) (Matrix.of fun i j => EE (∑ j', P i j' • th Complex.I j')
        (∑ k, Q k j • th (-Complex.I) k)).det
      = r.factorial * (-2 * Complex.I) ^ r * (P.det * Q.det) := by
  have h : (Matrix.of fun i j => EE (∑ j', P i j' • th Complex.I j')
        (∑ k, Q k j • th (-Complex.I) k))
      = P.map (algebraMap ℂ (GR (r * 2))) *
        (Matrix.of fun j k : Fin r => EE (th Complex.I j) (th (-Complex.I) k)) *
        Q.map (algebraMap ℂ (GR (r * 2))) := by
    ext1 i j
    rw [of_apply, EE_bilin]
    simp only [mul_apply, map_apply, of_apply]
  have hd : ∀ M : Matrix (Fin r) (Fin r) ℂ,
      (M.map (algebraMap ℂ (GR (r * 2)))).det = algebraMap ℂ (GR (r * 2)) M.det := by
    intro M; rw [RingHom.map_det]; rfl
  rw [h, det_mul, det_mul, hd, hd, det_th]
  simp_rw [th_diag]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : top (r * 2) (∏ j : Fin r, E (finProdFinEquiv (j, 0)) (finProdFinEquiv (j, 1))) = 1 := by
    have := top_A (r := r) id
    simp only [id] at this
    rw [this, Finset.sum_eq_single 1]
    · simp
    · intro σ _ hσ
      rw [if_neg, mul_zero]
      intro h; apply hσ; ext i; simp [← h]
    · simp
  have h2 : algebraMap ℂ (GR (r * 2)) P.det * ((r.factorial : ℂ) •
      (algebraMap ℂ (GR (r * 2)) (-2 * Complex.I) ^ r *
        ∏ j : Fin r, E (finProdFinEquiv (j, 0)) (finProdFinEquiv (j, 1)))) *
      algebraMap ℂ (GR (r * 2)) Q.det
      = (r.factorial * (-2 * Complex.I) ^ r * (P.det * Q.det) : ℂ) •
        ∏ j : Fin r, E (finProdFinEquiv (j, 0)) (finProdFinEquiv (j, 1)) := by
    rw [Algebra.smul_def, Algebra.smul_def]
    simp only [map_mul, map_pow]
    ring
  rw [h2, map_smul, h1, smul_eq_mul, mul_one]

end fibrealg

end
end P

namespace P
section

/-! ### Fibre integral -/
section fibreint
open scoped ContDiff ComplexConjugate Manifold Bundle
open Matrix OMA.S_mo_244249 Bundle MeasureTheory

section cov
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

theorem factor {r : ℕ} (H : Matrix (Fin r) (Fin r) ℂ) (hH : H.PosDef) :
    ∃ D : Matrix (Fin r) (Fin r) ℂ, H = Dᴴ * D := by
  obtain ⟨D, hD⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hH.posSemidef.nonneg
  exact ⟨D, hD⟩

end cov

theorem cov {r : ℕ} (H : Matrix (Fin r) (Fin r) ℂ) (hH : ∃ D, H = Dᴴ * D) (hu : H.det ≠ 0)
    (f : ℝ → ℂ) :
    ∫ z : Fin r → ℂ, f (star z ⬝ᵥ H *ᵥ z).re * H.det = ∫ z : Fin r → ℂ, f (∑ i, ‖z i‖ ^ 2) := by
  obtain ⟨D, rfl⟩ := hH
  set T : (Fin r → ℂ) →ₗ[ℂ] (Fin r → ℂ) := Matrix.toLin' D
  set TR : (Fin r → ℂ) →L[ℝ] (Fin r → ℂ) := LinearMap.toContinuousLinearMap (T.restrictScalars ℝ)
  have hD0 : D.det ≠ 0 := by
    intro h; apply hu; rw [det_mul, h, mul_zero]
  have hdetT : TR.det = Complex.normSq D.det := by
    have : TR.det = LinearMap.det (T.restrictScalars ℝ) := rfl
    rw [this, LinearMap.det_restrictScalars, LinearMap.det_toLin', Algebra.norm_complex_apply]
  have hdetH : (Dᴴ * D).det = ((Complex.normSq D.det : ℝ) : ℂ) := by
    rw [det_mul, det_conjTranspose, Complex.normSq_eq_conj_mul_self]; rfl
  have hval : ∀ z, (star z ⬝ᵥ (Dᴴ * D) *ᵥ z).re = ∑ i, ‖(TR z) i‖ ^ 2 := by
    intro z
    have h1 : star z ⬝ᵥ (Dᴴ * D) *ᵥ z = star (D *ᵥ z) ⬝ᵥ (D *ᵥ z) := by
      rw [star_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
    have h2 : ∀ i, (TR z) i = (D *ᵥ z) i := fun i => rfl
    rw [h1, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h2, Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hinj : Function.Injective TR := by
    intro a b hab
    have hab' : D *ᵥ a = D *ᵥ b := hab
    have := congrArg (fun v => D⁻¹ *ᵥ v) hab'
    simpa [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hD0)] using this
  have hsurj : Function.Surjective TR := by
    have : Function.Surjective (T.restrictScalars ℝ) :=
      (LinearMap.injective_iff_surjective (f := T.restrictScalars ℝ)).1 hinj
    exact this
  have hint := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (Fin r → ℂ))
    MeasurableSet.univ (fun x _ => TR.hasFDerivAt.hasFDerivWithinAt) (hinj.injOn)
    (fun z : Fin r → ℂ => f (∑ i, ‖z i‖ ^ 2))
  rw [Set.image_univ, hsurj.range_eq, Measure.restrict_univ] at hint
  rw [hint]
  congr 1
  funext z
  rw [hval, hdetT, hdetH, abs_of_nonneg (Complex.normSq_nonneg _), Complex.real_smul, mul_comm]

variable {B F : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {X : Type*} [TopologicalSpace X] [ChartedSpace B X]
  {EB : X → Type*} [TopologicalSpace (TotalSpace F EB)]
  [∀ x, AddCommGroup (EB x)] [∀ x, Module ℂ (EB x)] [∀ x, TopologicalSpace (EB x)]
  [FiberBundle F EB] [VectorBundle ℂ F EB]

theorem fib_lin (x : X) : IsLinearMap ℂ fun v : EB x => (trivializationAt F EB x ⟨x, v⟩).2 :=
  (trivializationAt F EB x).linear ℂ (mem_baseSet_trivializationAt F EB x)

theorem vertical_eq (x : X) (v w : EB x) :
    (vertical F EB v w : B × F) = (0, (trivializationAt F EB x ⟨x, w⟩).2) := by
  set T := trivializationAt F EB x with hT
  have hl := fib_lin (F := F) (EB := EB) x
  have hline : ∀ t : ℂ, (T ⟨x, v + t • w⟩).2 = (T ⟨x, v⟩).2 + t • (T ⟨x, w⟩).2 := by
    intro t
    have := hl.map_add v (t • w)
    rw [hl.map_smul] at this
    exact this
  set γ : ℂ → TotalSpace F EB := fun t => ⟨x, v + t • w⟩ with hγ
  have hder : HasFDerivAt (fun t : ℂ => (chartAt B x x, (T ⟨x, v⟩).2 + t • (T ⟨x, w⟩).2))
      ((0 : ℂ →L[ℂ] B).prod ((1 : ℂ →L[ℂ] ℂ).smulRight (T ⟨x, w⟩).2)) 0 :=
    (hasFDerivAt_const _ _).prodMk (((hasFDerivAt_id (0 : ℂ)).smul_const _).const_add _)
  have hmd : MDifferentiableAt 𝓘(ℂ, ℂ) (J B F) γ (0 : ℂ) := by
    refine (mdifferentiableAt_totalSpace (IB := 𝓘(ℂ, B)) γ).2 ⟨?_, ?_⟩
    · exact mdifferentiableAt_const
    have h1 : (fun t : ℂ => (trivializationAt F EB (γ 0).proj (γ t)).2)
        = fun t : ℂ => (T ⟨x, v⟩).2 + t • (T ⟨x, w⟩).2 := funext hline
    rw [h1]
    exact (((hasFDerivAt_id (0 : ℂ)).smul_const _).const_add _).differentiableAt.mdifferentiableAt
  have hmf : (mfderiv 𝓘(ℂ, ℂ) (J B F) γ (0 : ℂ) : ℂ →L[ℂ] B × F)
      = fderivWithin ℂ (writtenInExtChartAt 𝓘(ℂ, ℂ) (J B F) (0 : ℂ) γ) (Set.range 𝓘(ℂ, ℂ))
          (extChartAt 𝓘(ℂ, ℂ) (0 : ℂ) (0 : ℂ)) := by
    exact hmd.mfderiv
  have hw : writtenInExtChartAt 𝓘(ℂ, ℂ) (J B F) (0 : ℂ) γ
      = fun t : ℂ => (chartAt B x x, (T ⟨x, v⟩).2 + t • (T ⟨x, w⟩).2) := by
    funext t
    change extChartAt (J B F) (γ 0) (γ t) = _
    rw [FiberBundle.extChartAt]
    change ((chartAt B x) (T ⟨x, v + t • w⟩).1, (T ⟨x, v + t • w⟩).2) = _
    rw [hline, T.coe_fst' (mem_baseSet_trivializationAt F EB x)]
  have hr : Set.range 𝓘(ℂ, ℂ) = Set.univ := by simp
  have hfin : (mfderiv 𝓘(ℂ, ℂ) (J B F) γ (0 : ℂ) : ℂ →L[ℂ] B × F)
      = (0 : ℂ →L[ℂ] B).prod ((1 : ℂ →L[ℂ] ℂ).smulRight (T ⟨x, w⟩).2) := by
    rw [hmf, hw, hr, fderivWithin_univ]
    exact hder.fderiv
  have hfin1 := congrArg (fun S : ℂ →L[ℂ] B × F => S (1 : ℂ)) hfin
  exact hfin1.trans (by simp)

variable [FiniteDimensional ℂ F]

/-- the metric in fibre coordinates -/
theorem gram_eq (h : HermitianMetric B F EB) (x : X) (q a b : B × F) (v w : EB x)
    (hq : q.1 = chartAt B x x) (ha : a.2 = (trivializationAt F EB x ⟨x, v⟩).2)
    (hb : b.2 = (trivializationAt F EB x ⟨x, w⟩).2) :
    ((zc a)ᴴ * Gp h x q * zc b) () () = h.toFun x v w := by
  set T := trivializationAt F EB x
  have hx : x ∈ T.baseSet := mem_baseSet_trivializationAt F EB x
  have hs : (chartAt B x).symm q.1 = x := by
    rw [hq]; exact (chartAt B x).left_inv (mem_chart_source B x)
  have hG : ∀ i j, Gp h x q i j = h.toFun x (T.symm x (Module.finBasis ℂ F i))
      (T.symm x (Module.finBasis ℂ F j)) := fun i j =>
    congrArg (fun y => h.toFun y (T.symm y (Module.finBasis ℂ F i))
      (T.symm y (Module.finBasis ℂ F j))) hs
  have hv : ∀ v : EB x, v = ∑ k, (Module.finBasis ℂ F).repr (T ⟨x, v⟩).2 k •
      T.symm x (Module.finBasis ℂ F k) := by
    intro v
    conv_lhs => rw [← T.symm_apply_apply_mk hx v, ← (Module.finBasis ℂ F).sum_repr (T ⟨x, v⟩).2,
      ← Trivialization.coe_symmₗ (R := ℂ) (hb := hx), map_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [map_smul, Trivialization.coe_symmₗ (hb := hx)]
  conv_rhs => rw [hv v, hv w]
  simp only [mul_apply, conjTranspose_apply, hG, zc, of_apply, ha, hb, map_sum,
    LinearMap.map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, map_smul,
    Finset.sum_mul, Finset.mul_sum, Complex.star_def]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  first | rfl | ring

/-- functions of the base variable do not vary in vertical directions -/
theorem dM_vert (G0 : B → Matrix (Fin (Module.finrank ℂ F)) (Fin (Module.finrank ℂ F)) ℂ) (q : B × F) (u : F) :
    dM (fun q : B × F => G0 q.1) q (0, u) = 0 := by
  ext i j
  simp only [dM, of_apply, Matrix.zero_apply]
  by_cases hd : DifferentiableAt ℝ (fun q : B × F => G0 q.1 i j) q
  · have h1 : HasDerivAt (fun t : ℝ => q + t • ((0, u) : B × F)) (0, u) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0, u) : B × F)).const_add q
    have h0 : q + (0 : ℝ) • ((0, u) : B × F) = q := by simp
    have h2 := (h0.symm ▸ hd.hasFDerivAt : HasFDerivAt (fun q : B × F => G0 q.1 i j)
      (fderiv ℝ (fun q : B × F => G0 q.1 i j) q) (q + (0 : ℝ) • ((0, u) : B × F))).comp_hasDerivAt 0 h1
    have h3 : ((fun q : B × F => G0 q.1 i j) ∘ fun t : ℝ => q + t • ((0, u) : B × F))
        = fun _ => G0 q.1 i j := by
      funext t; simp
    rw [h3] at h2
    exact (h2.unique (hasDerivAt_const _ _))
  · rw [fderiv_zero_of_not_differentiableAt hd]; rfl

theorem LA_vert (G0 : B → Matrix (Fin (Module.finrank ℂ F)) (Fin (Module.finrank ℂ F)) ℂ) (q : B × F) (u : F) :
    LA (fun q : B × F => G0 q.1) q (0, u) = 0 := by
  have : Complex.I • ((0, u) : B × F) = (0, Complex.I • u) := by simp
  rw [LA, PP, this, dM_vert, dM_vert]; simp

theorem cv_vert (G0 : B → Matrix (Fin (Module.finrank ℂ F)) (Fin (Module.finrank ℂ F)) ℂ) (q : B × F) (u u' : F) :
    cv (LA (fun q : B × F => G0 q.1)) q (0, u) (0, u') = 0 := by
  have h : ∀ v : B × F, dM (fun _ : B × F => (0 : Matrix (Fin (Module.finrank ℂ F)) (Fin (Module.finrank ℂ F)) ℂ)) q v = 0 := by
    intro v; ext i j; simp [dM]
  unfold cv
  simp only [LA_vert, h]
  simp

end fibreint

end
end P

namespace P
section

/-! ### Value on fibres -/
section fibreval
open scoped ContDiff ComplexConjugate Manifold Bundle
open Matrix OMA.S_mo_244249 Bundle MeasureTheory Polynomial

theorem th_apply {r : ℕ} (s : ℂ) (j j' : Fin r) (e : Fin 2) :
    th s j' (finProdFinEquiv (j, e)) = if j = j' then (if e = 0 then 1 else s) else 0 := by
  have h : ∀ e', (finProdFinEquiv (j, e) = finProdFinEquiv (j', e')) ↔ (j = j' ∧ e = e') := by
    intro e'; rw [finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
  simp only [th, Pi.add_apply, Pi.smul_apply, Pi.single_apply, h, smul_eq_mul]
  by_cases hj : j = j' <;> fin_cases e <;> simp [hj]

theorem coeff_pen_zero {r : ℕ} {R : Type*} [CommRing R] (m : Matrix (Fin r) (Fin r) R) (k : ℕ) :
    (pen 0 m).det.coeff k = if k = r then m.det else 0 := by
  have h : pen 0 m = (X : R[X]) • m.map C := by
    ext1 i j; simp [pen]
  have h2 : (m.map (C : R → R[X])).det = C m.det := by rw [RingHom.map_det]; rfl
  rw [h, det_smul, h2, Fintype.card_fin, mul_comm, coeff_C_mul_X_pow]

variable {B F : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {X : Type*} [TopologicalSpace X] [ChartedSpace B X] [IsManifold 𝓘(ℂ, B) ω X]
  {EB : X → Type*} [TopologicalSpace (TotalSpace F EB)]
  [∀ x, AddCommGroup (EB x)] [∀ x, Module ℂ (EB x)] [∀ x, TopologicalSpace (EB x)]
  [FiberBundle F EB] [VectorBundle ℂ F EB] [ContMDiffVectorBundle ω F EB 𝓘(ℂ, B)]
  [FiniteDimensional ℂ F]

theorem vert_smul (x : X) (v w : EB x) (e : ℂ) :
    (vertical F EB v (e • w) : B × F) = ((0 : B), e • (trivializationAt F EB x ⟨x, w⟩).2) := by
  rw [vertical_eq]
  exact congrArg (Prod.mk (0 : B)) ((fib_lin (F := F) (EB := EB) x).map_smul e w)

theorem cv_vert' (G : B × F → Matrix (Fin (Module.finrank ℂ F)) (Fin (Module.finrank ℂ F)) ℂ) (G0 : B → Matrix (Fin (Module.finrank ℂ F)) (Fin (Module.finrank ℂ F)) ℂ)
    (hG : G = fun q => G0 q.1) (q : B × F) (u u' : F) :
    cv (LA G) q ((0 : B), u) ((0 : B), u') = 0 := by
  subst hG; exact cv_vert G0 q u u'

theorem LA_vert' (G : B × F → Matrix (Fin (Module.finrank ℂ F)) (Fin (Module.finrank ℂ F)) ℂ) (G0 : B → Matrix (Fin (Module.finrank ℂ F)) (Fin (Module.finrank ℂ F)) ℂ)
    (hG : G = fun q => G0 q.1) (q : B × F) (u : F) : LA G q ((0 : B), u) = 0 := by
  subst hG; exact LA_vert G0 q u

theorem fib_alg0 (g : ℕ → ℝ → ℝ) (hgs : ∀ k ≤ (Module.finrank ℂ F), ContDiff ℝ 1 (g k))
    (G : B × F → Matrix (Fin (Module.finrank ℂ F)) (Fin (Module.finrank ℂ F)) ℂ) (q : B × F)
    (hcv : ∀ u u' : F, cv (LA G) q ((0 : B), u) ((0 : B), u') = 0)
    (hLA : ∀ u : F, LA G q ((0 : B), u) = 0)
    (hA1 : ∀ v, CM (1 + 1) (fun q => LA G q v) q) (hG1 : CM (1 + 1) G q)
    (hz1 : CM (1 + 1) (zc : B × F → Matrix (Fin (Module.finrank ℂ F)) Unit ℂ) q) (l : Fin (Module.finrank ℂ F) → F) :
    lform g (LA G) G zc q (fun k => ((0 : B),
      (if (finProdFinEquiv.symm k).2 = 0 then (1 : ℂ) else Complex.I) • l (finProdFinEquiv.symm k).1))
      = (g (Module.finrank ℂ F) (((zc q)ᴴ * G q * zc q) () ()).re : ℂ) * (-2 * Complex.I) ^ (Module.finrank ℂ F) *
        ((Matrix.of fun i j => (Module.finBasis ℂ F).repr (l j) i).det *
          ((Matrix.of fun i j => (Module.finBasis ℂ F).repr (l j) i)ᴴ * G q).det) := by
  generalize hP : (Matrix.of fun i j => (Module.finBasis ℂ F).repr (l j) i :
    Matrix (Fin (Module.finrank ℂ F)) (Fin (Module.finrank ℂ F)) ℂ) = P
  have hP' : ∀ i j, (Module.finBasis ℂ F).repr (l j) i = P i j := fun i j => by rw [← hP]; rfl
  generalize hu : (fun k : Fin ((Module.finrank ℂ F) * 2) =>
    (if (finProdFinEquiv.symm k).2 = 0 then (1 : ℂ) else Complex.I) • l (finProdFinEquiv.symm k).1) = u
  have hu' : ∀ j e, u (finProdFinEquiv (j, e)) = (if e = 0 then (1 : ℂ) else Complex.I) • l j := by
    intro j e; rw [← hu]; simp only [Equiv.symm_apply_apply]
  have hw : (fun k : Fin ((Module.finrank ℂ F) * 2) => ((0 : B), (if (finProdFinEquiv.symm k).2 = 0 then (1 : ℂ)
      else Complex.I) • l (finProdFinEquiv.symm k).1)) = fun k => ((0 : B), u k) := by
    rw [← hu]
  rw [hw, lform_top hA1 hG1 hz1 g hgs]
  have hW : Wh E (LA (G)) q (fun k => ((0 : B), u k)) = 0 := by
    ext1 i j
    have : ∀ a c, cv (LA (G)) q ((0 : B), u a) ((0 : B), u c) = 0 := fun a c => hcv _ _
    simp [Wh, this, H2]
  have hph : ∀ a, ph (LA (G)) zc q ((0 : B), u a) = zc ((0 : B), u a) := by
    intro a
    have : LA (G) q ((0 : B), u a) = 0 := hLA _
    rw [ph, this]; simp
  have hm : mh E (LA (G)) (G) zc q (fun k => ((0 : B), u k))
      = Matrix.of fun i j => EE (∑ j', P i j' • th Complex.I j')
        (∑ k, (Pᴴ * G q) k j • th (-Complex.I) k) := by
    ext1 i j
    simp only [mh, of_apply, ps, hph]
    rw [H2_EE (fun a => zc ((0 : B), u a) i ()) (fun c => ((zc ((0 : B), u c))ᴴ * G q) () j)]
    congr 1
    · funext a
      obtain ⟨⟨ja, e⟩, rfl⟩ := finProdFinEquiv.surjective a
      simp only [Finset.sum_apply, Pi.smul_apply, th_apply, zc, of_apply, hu',
        map_smul, Finsupp.smul_apply, smul_eq_mul, hP', mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      split_ifs <;> ring
    · funext a
      obtain ⟨⟨ja, e⟩, rfl⟩ := finProdFinEquiv.surjective a
      simp only [Finset.sum_apply, Pi.smul_apply, th_apply, zc, of_apply, hu',
        map_smul, Finsupp.smul_apply, smul_eq_mul, hP', mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_apply, conjTranspose_apply,
        Complex.star_def, map_mul]
      by_cases he : e = 0
      · simp [he]
      · simp only [he, if_false, Complex.conj_I, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
  rw [hW, hm]
  simp only [coeff_pen_zero]
  rw [Finset.sum_eq_single (Module.finrank ℂ F) (fun k _ hk => by simp [hk]) (fun hk => absurd (by simp) hk),
    if_pos rfl, map_smul, ← Algebra.smul_def, map_smul, top_flat]
  have hf : ((Module.finrank ℂ F).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  simp only [smul_eq_mul]
  field_simp

theorem fib_alg (g : ℕ → ℝ → ℝ) (hgs : ∀ k ≤ (Module.finrank ℂ F), ContDiff ℝ 1 (g k)) (h : HermitianMetric B F EB)
    (x : X) (q : B × F) (hqU : q ∈ Ut (trivializationAt F EB x) (chartAt B x)) (l : Fin (Module.finrank ℂ F) → F) :
    lform g (LA (Gp h x)) (Gp h x) zc q (fun k => ((0 : B),
      (if (finProdFinEquiv.symm k).2 = 0 then (1 : ℂ) else Complex.I) • l (finProdFinEquiv.symm k).1))
      = (g (Module.finrank ℂ F) (((zc q)ᴴ * Gp h x q * zc q) () ()).re : ℂ) * (-2 * Complex.I) ^ (Module.finrank ℂ F) *
        ((Matrix.of fun i j => (Module.finBasis ℂ F).repr (l j) i).det *
          ((Matrix.of fun i j => (Module.finBasis ℂ F).repr (l j) i)ᴴ * Gp h x q).det) := by
  have hgood : Gd (Gp h x) (Ut (trivializationAt F EB x) (chartAt B x)) :=
    Gt_good h _ (chart_mem_atlas B x)
  have h2 : ((1 : ℕ∞ω) + 1) ≤ ∞ := by rw [one_add_one_eq_two]; exact two_le_inf
  exact fib_alg0 g hgs (Gp h x) q (cv_vert' (Gp h x) (fun y => Gp h x (y, 0)) rfl q)
    (LA_vert' (Gp h x) (fun y => Gp h x (y, 0)) rfl q) (fun v => (LA_CM hgood hqU v).of_le h2)
    ((hgood.cm q hqU).of_le h2) ((zc_CM q).of_le h2) l

theorem fibre_val (g : ℕ → ℝ → ℝ) (hgs : ∀ k ≤ (Module.finrank ℂ F), ContDiff ℝ 1 (g k)) (h : HermitianMetric B F EB)
    (x : X) (b : Module.Basis (Fin (Module.finrank ℂ F)) ℂ (EB x)) (v : EB x) :
    gval g h (⟨x, v⟩ : TotalSpace F EB) (fun k => vertical F EB v
      ((if (finProdFinEquiv.symm k).2 = 0 then (1 : ℂ) else Complex.I) •
        b (finProdFinEquiv.symm k).1))
      = (g (Module.finrank ℂ F) (h.toFun x v v).re : ℂ) * (-2 * Complex.I) ^ (Module.finrank ℂ F) *
        (Matrix.of fun i j => h.toFun x (b i) (b j)).det := by
  have hw : (fun k : Fin ((Module.finrank ℂ F) * 2) => (vertical F EB v ((if (finProdFinEquiv.symm k).2 = 0 then (1 : ℂ)
      else Complex.I) • b (finProdFinEquiv.symm k).1) : B × F))
      = fun k : Fin ((Module.finrank ℂ F) * 2) => ((0 : B), (if (finProdFinEquiv.symm k).2 = 0 then (1 : ℂ) else Complex.I) •
        (fun j => (trivializationAt F EB x ⟨x, b j⟩).2) (finProdFinEquiv.symm k).1) :=
    funext fun k => vert_smul x v _ _
  have key := fib_alg g hgs h x (pt (⟨x, v⟩ : TotalSpace F EB)) (pt_mem (⟨x, v⟩ : TotalSpace F EB))
    (fun j => (trivializationAt F EB x ⟨x, b j⟩).2)
  rw [gram_eq h x _ _ _ v v rfl rfl rfl] at key
  have hdet : ((Matrix.of fun i j => (Module.finBasis ℂ F).repr
        ((fun j => (trivializationAt F EB x ⟨x, b j⟩).2) j) i).det *
      ((Matrix.of fun i j => (Module.finBasis ℂ F).repr
        ((fun j => (trivializationAt F EB x ⟨x, b j⟩).2) j) i)ᴴ *
          Gp h x (pt (⟨x, v⟩ : TotalSpace F EB))).det)
      = (Matrix.of fun i j => h.toFun x (b i) (b j)).det := by
    rw [mul_comm, ← det_mul]
    congr 1
    ext1 i j
    rw [of_apply, ← gram_eq h x (pt (⟨x, v⟩ : TotalSpace F EB))
      ((0 : B), (trivializationAt F EB x ⟨x, b i⟩).2)
      ((0 : B), (trivializationAt F EB x ⟨x, b j⟩).2) (b i) (b j) rfl rfl rfl]
    rfl
  rw [hdet, ← hw] at key
  exact key

theorem gram_basis (h : HermitianMetric B F EB) (x : X) (b : Module.Basis (Fin (Module.finrank ℂ F)) ℂ (EB x))
    (z : Fin (Module.finrank ℂ F) → ℂ) :
    h.toFun x (∑ i, z i • b i) (∑ i, z i • b i)
      = star z ⬝ᵥ (Matrix.of fun i j => h.toFun x (b i) (b j)) *ᵥ z := by
  simp only [map_sum, LinearMap.map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    map_smul, dotProduct, mulVec, Finset.mul_sum, of_apply, Pi.star_apply, Complex.star_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

open scoped ComplexOrder in
theorem gram_pos (h : HermitianMetric B F EB) (x : X) (b : Module.Basis (Fin (Module.finrank ℂ F)) ℂ (EB x)) :
    (Matrix.of fun i j => h.toFun x (b i) (b j)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j; exact h.symm _ _ _
  · intro z hz
    rw [← gram_basis]
    have hne : ∑ i, z i • b i ≠ 0 := by
      intro h0
      apply hz
      funext i
      exact (Fintype.linearIndependent_iff.1 b.linearIndependent) z h0 i
    have h1 := h.pos x _ hne
    have h2 := Complex.conj_eq_iff_re.1 (h.symm x (∑ i, z i • b i) (∑ i, z i • b i))
    rw [← h2]
    exact_mod_cast h1

open scoped ComplexOrder in
theorem fibre_int (g : ℕ → ℝ → ℝ) (hgs : ∀ k ≤ (Module.finrank ℂ F), ContDiff ℝ 1 (g k)) (h : HermitianMetric B F EB)
    (c : ℂ) (Θ : Form (J B F) (TotalSpace F EB) ((Module.finrank ℂ F) * 2)) (hΘ : ∀ p w, Θ p w = c * gval g h p w)
    (x : X) (b : Module.Basis (Fin (Module.finrank ℂ F)) ℂ (EB x)) :
    Θ.fibreIntegral b = c * (-2 * Complex.I) ^ (Module.finrank ℂ F) *
      ((∫ z : Fin (Module.finrank ℂ F) → ℂ, g (Module.finrank ℂ F) (∑ i, ‖z i‖ ^ 2) : ℝ) : ℂ) := by
  have hpd := gram_pos h x b
  have key := cov _ (factor _ hpd) hpd.det_pos.ne' fun t => (g (Module.finrank ℂ F) t : ℂ) * (c * (-2 * Complex.I) ^ (Module.finrank ℂ F))
  unfold Form.fibreIntegral
  have e1 : ∀ z : Fin (Module.finrank ℂ F) → ℂ, (Θ ⟨x, ∑ i, z i • b i⟩ fun k => vertical F EB (∑ i, z i • b i)
      ((if (finProdFinEquiv.symm k).2 = 0 then (1 : ℂ) else Complex.I) •
        b (finProdFinEquiv.symm k).1))
      = (g (Module.finrank ℂ F) (star z ⬝ᵥ (Matrix.of fun i j => h.toFun x (b i) (b j)) *ᵥ z).re : ℂ)
        * (c * (-2 * Complex.I) ^ (Module.finrank ℂ F)) * (Matrix.of fun i j => h.toFun x (b i) (b j)).det := by
    intro z
    refine (hΘ _ _).trans ?_
    rw [← gram_basis]
    have := fibre_val g hgs h x b (∑ i, z i • b i)
    refine (congrArg (fun t => c * t) this).trans ?_
    ring
  simp_rw [e1]
  rw [key, integral_mul_const, integral_complex_ofReal]
  ring

end fibreval

end
end P

namespace P
section

/-! ### Existence of Hermitian metrics -/
section metric
open scoped ContDiff ComplexConjugate Manifold Bundle
open Matrix OMA.S_mo_244249 Bundle

variable {B F : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {X : Type*} [TopologicalSpace X] [ChartedSpace B X] [IsManifold 𝓘(ℂ, B) ω X]
  {EB : X → Type*} [TopologicalSpace (TotalSpace F EB)]
  [∀ x, AddCommGroup (EB x)] [∀ x, Module ℂ (EB x)] [∀ x, TopologicalSpace (EB x)]
  [FiberBundle F EB] [VectorBundle ℂ F EB] [ContMDiffVectorBundle ω F EB 𝓘(ℂ, B)]
  [FiniteDimensional ℂ F]

/-- standard sesquilinear form pulled back by a linear map -/
def Sf {W : Type*} [AddCommGroup W] [Module ℂ W] (L : W →ₗ[ℂ] F) : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun v w => ∑ k, conj ((Module.finBasis ℂ F).repr (L v) k) * (Module.finBasis ℂ F).repr (L w) k)
    (fun a b c => by simp [add_mul, Finset.sum_add_distrib])
    (fun a b c => by simp [Finset.mul_sum, mul_assoc])
    (fun a b c => by simp [mul_add, Finset.sum_add_distrib])
    (fun a b c => by simp [Finset.mul_sum, mul_left_comm])

theorem Sf_apply {W : Type*} [AddCommGroup W] [Module ℂ W] (L : W →ₗ[ℂ] F) (v w : W) :
    Sf L v w = ∑ k, conj ((Module.finBasis ℂ F).repr (L v) k) * (Module.finBasis ℂ F).repr (L w) k :=
  rfl

theorem Sf_self {W : Type*} [AddCommGroup W] [Module ℂ W] (L : W →ₗ[ℂ] F) (v : W) :
    (Sf L v v).re = ∑ k, Complex.normSq ((Module.finBasis ℂ F).repr (L v) k) := by
  rw [Sf_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

omit [IsManifold 𝓘(ℂ, B) ω X] [FiniteDimensional ℂ B] [FiniteDimensional ℂ F] in
theorem real_of_complex {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {f : X → W} {x : X}
    (hf : ContMDiffAt 𝓘(ℂ, B) 𝓘(ℂ, W) ω f x) : ContMDiffAt 𝓘(ℝ, B) 𝓘(ℝ, W) ∞ f x := by
  rw [_root_.contMDiffAt_iff] at hf ⊢
  refine ⟨hf.1, ?_⟩
  have h1 : ContDiffWithinAt ℝ ω (extChartAt 𝓘(ℂ, W) (f x) ∘ f ∘ (extChartAt 𝓘(ℂ, B) x).symm)
    (Set.range 𝓘(ℂ, B)) (extChartAt 𝓘(ℂ, B) x x) := hf.2.restrict_scalars ℝ
  exact h1.of_le le_top

theorem metric_exists [T2Space X] [SigmaCompactSpace X] : Nonempty (HermitianMetric B F EB) := by
  have hreal : IsManifold 𝓘(ℝ, B) ∞ X := realM
  have hfB : FiniteDimensional ℝ B := FiniteDimensional.complexToReal B
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, B) (isClosed_univ (X := X))
    (fun x : X => (trivializationAt F EB x).baseSet) (fun x => (trivializationAt F EB x).open_baseSet)
    (fun x _ => Set.mem_iUnion_of_mem x (mem_baseSet_trivializationAt F EB x))
  set L : ∀ (i x : X), EB x →ₗ[ℂ] F := fun i x => (trivializationAt F EB i).linearMapAt ℂ x with hL
  refine ⟨⟨fun x => ∑ i ∈ ρ.finsupport x, ((ρ i x : ℝ) : ℂ) • Sf (L i x), ?_, ?_, ?_⟩⟩
  · intro x v w
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, smul_eq_mul, map_mul,
      Complex.conj_ofReal, Sf_apply, Complex.conj_conj]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · intro x v hv
    have hre : ((∑ i ∈ ρ.finsupport x, ((ρ i x : ℝ) : ℂ) • Sf (L i x)) v v).re
        = ∑ i ∈ ρ.finsupport x, ρ i x * ∑ k, Complex.normSq ((Module.finBasis ℂ F).repr (L i x v) k) := by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Complex.re_sum,
        Complex.re_ofReal_mul, Sf_self]
    rw [hre]
    obtain ⟨i, hi⟩ := ρ.exists_pos_of_mem (Set.mem_univ x)
    have hxi : x ∈ (trivializationAt F EB i).baseSet := hρ i (subset_tsupport _ hi.ne')
    refine Finset.sum_pos' (fun j _ => mul_nonneg (ρ.nonneg j x)
      (Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _)) ⟨i, ?_, ?_⟩
    · rw [ρ.mem_finsupport]; exact hi.ne'
    · refine mul_pos hi ?_
      have hne : L i x v ≠ 0 := by
        intro h0
        apply hv
        have h1 := (trivializationAt F EB i).symm_apply_apply_mk hxi v
        have h2 : (trivializationAt F EB i ⟨x, v⟩).2 = L i x v := by
          rw [hL]; simp only [Trivialization.coe_linearMapAt_of_mem _ hxi]
        have h3 : (trivializationAt F EB i ⟨x, (0 : EB x)⟩).2 = L i x 0 := by
          rw [hL]; simp only [Trivialization.coe_linearMapAt_of_mem _ hxi]
        rw [← h1, h2, h0, ← map_zero (L i x), ← h3, (trivializationAt F EB i).symm_apply_apply_mk hxi]
      have : ∃ k, (Module.finBasis ℂ F).repr (L i x v) k ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        apply hne
        apply (Module.finBasis ℂ F).repr.injective
        ext k; simp [hcon k]
      obtain ⟨k, hk⟩ := this
      exact Finset.sum_pos' (fun k _ => Complex.normSq_nonneg _)
        ⟨k, Finset.mem_univ k, Complex.normSq_pos.2 hk⟩
  · intro x₀ v w
    set T := trivializationAt F EB x₀
    have heq : (fun x => (∑ i ∈ ρ.finsupport x, ((ρ i x : ℝ) : ℂ) • Sf (L i x)) (T.symm x v) (T.symm x w))
        = fun x => ∑ᶠ i, ρ i x • Sf (L i x) (T.symm x v) (T.symm x w) := by
      funext x
      rw [finsum_eq_sum_of_support_subset (s := ρ.finsupport x)]
      · simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Complex.real_smul]
      · intro i hi
        rw [ρ.coe_finsupport]
        intro h0
        apply hi
        simp only at h0 ⊢
        rw [h0, zero_smul]
    rw [heq]
    intro x hx
    refine ContMDiffAt.contMDiffWithinAt ?_
    refine ρ.contMDiffAt_finsum (n := ⊤) (g := fun i x => Sf (L i x) (T.symm x v) (T.symm x w)) fun i hi => ?_
    have hxi : x ∈ (trivializationAt F EB i).baseSet := hρ i hi
    have hco : ContMDiffAt 𝓘(ℝ, B) 𝓘(ℝ, F →L[ℂ] F) ∞
        (fun x => (T.coordChangeL ℂ (trivializationAt F EB i) x : F →L[ℂ] F)) x :=
      real_of_complex (contMDiffAt_coordChangeL (IB := 𝓘(ℂ, B)) (n := ω) hx hxi)
    have hcl : ∀ (u : F) (k : Fin (Module.finrank ℂ F)), ContMDiffAt 𝓘(ℝ, B) 𝓘(ℝ, ℂ) ∞
        (fun x => (Module.finBasis ℂ F).repr (T.coordChangeL ℂ (trivializationAt F EB i) x u) k) x := by
      intro u k
      have hd : ContDiff ℝ ∞ fun S : F →L[ℂ] F => (Module.finBasis ℂ F).repr (S u) k :=
        (((LinearMap.toContinuousLinearMap ((Module.finBasis ℂ F).coord k)).comp
          (ContinuousLinearMap.apply ℂ F u)).restrictScalars ℝ).contDiff
      exact hd.contDiffAt.contMDiffAt.comp x hco
    have hconj : ∀ (u : F) (k : Fin (Module.finrank ℂ F)), ContMDiffAt 𝓘(ℝ, B) 𝓘(ℝ, ℂ) ∞
        (fun x => conj ((Module.finBasis ℂ F).repr (T.coordChangeL ℂ (trivializationAt F EB i) x u) k)) x :=
      fun u k => (Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.contMDiffAt).comp x (hcl u k)
    have hsum : ContMDiffAt 𝓘(ℝ, B) 𝓘(ℝ, ℂ) ∞ (fun x => ∑ k,
        conj ((Module.finBasis ℂ F).repr (T.coordChangeL ℂ (trivializationAt F EB i) x v) k) *
          (Module.finBasis ℂ F).repr (T.coordChangeL ℂ (trivializationAt F EB i) x w) k) x := by
      have hmul : ContDiff ℝ ∞ fun q : (Fin (Module.finrank ℂ F) → ℂ) × (Fin (Module.finrank ℂ F) → ℂ) => ∑ k, q.1 k * q.2 k := by fun_prop
      have hp1 := contMDiffAt_pi_space.2 fun k => hconj v k
      have hp2 := contMDiffAt_pi_space.2 fun k => hcl w k
      exact (hmul.contDiffAt.contMDiffAt).comp x (hp1.prodMk_space hp2)
    refine hsum.congr_of_eventuallyEq ?_
    filter_upwards [T.open_baseSet.mem_nhds hx,
      (trivializationAt F EB i).open_baseSet.mem_nhds hxi] with y hy hyi
    have h2 : ∀ u : F, L i y (T.symm y u) = T.coordChangeL ℂ (trivializationAt F EB i) y u := by
      intro u
      rw [T.coordChangeL_apply _ ⟨hy, hyi⟩, hL]
      simp only [Trivialization.coe_linearMapAt_of_mem _ hyi]
    rw [Sf_apply]
    simp only [h2]

end metric

end
end P

namespace P
section

/-! ### Profiles and support -/
section profile
open scoped ContDiff ComplexConjugate Manifold Bundle
open Matrix OMA.S_mo_244249 Bundle MeasureTheory

theorem gauss_int (r : ℕ) : ∫ z : Fin r → ℂ, Real.exp (-(∑ i, ‖z i‖ ^ 2)) = Real.pi ^ r := by
  have h1 : ∫ v : ℂ, Real.exp (-1 * ‖v‖ ^ 2) = Real.pi := by
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (V := ℂ) one_pos, Complex.finrank_real_complex]
    simp
  have h2 : ∀ z : Fin r → ℂ, Real.exp (-(∑ i, ‖z i‖ ^ 2)) = ∏ i, Real.exp (-1 * ‖z i‖ ^ 2) := by
    intro z
    rw [← Real.exp_sum, ← Finset.mul_sum, neg_one_mul]
  simp_rw [h2]
  rw [integral_fintype_prod_volume_eq_pow (fun v : ℂ => Real.exp (-1 * ‖v‖ ^ 2)), h1, Fintype.card_fin]

theorem primitive_step (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (h0 : ∀ t, 2 ≤ t → a t = 0) :
    ∃ A : ℝ → ℝ, ContDiff ℝ ∞ A ∧ (∀ t, 2 ≤ t → A t = 0) ∧ ∀ t, HasDerivAt A (-a t) t := by
  have hd : ∀ t, HasDerivAt (fun t => -∫ s in (2 : ℝ)..t, a s) (-a t) t := fun t =>
    (intervalIntegral.integral_hasDerivAt_right (ha.continuous.intervalIntegrable _ _)
      ha.continuous.stronglyMeasurable.stronglyMeasurableAtFilter ha.continuous.continuousAt).neg
  refine ⟨_, ?_, ?_, hd⟩
  · rw [contDiff_infty_iff_deriv]
    refine ⟨fun t => (hd t).differentiableAt, ?_⟩
    have : deriv (fun t => -∫ s in (2 : ℝ)..t, a s) = fun t => -a t := funext fun t => (hd t).deriv
    rw [this]; exact ha.neg
  · intro t ht
    have : ∫ s in (2 : ℝ)..t, a s = ∫ s in (2 : ℝ)..t, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le ht] at hs
      exact h0 s hs.1
    simp only [this]; simp

theorem profile_chain (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) (h0 : ∀ t, 2 ≤ t → b t = 0) (n : ℕ) :
    ∃ g : ℕ → ℝ → ℝ, g n = b ∧ (∀ k ≤ n, ContDiff ℝ ∞ (g k)) ∧ (∀ k ≤ n, ∀ t, 2 ≤ t → g k t = 0) ∧
      ∀ k ≤ n, ∀ t, HasDerivAt (g k) (-g (k + 1) t) t := by
  induction n with
  | zero =>
    refine ⟨fun k => if k = 0 then b else fun t => -deriv b t, by simp, ?_, ?_, ?_⟩
    · intro k hk; obtain rfl : k = 0 := by omega
      simpa using hb
    · intro k hk; obtain rfl : k = 0 := by omega
      simpa using h0
    · intro k hk t; obtain rfl : k = 0 := by omega
      simpa using ((hb.differentiable (by simp)) t).hasDerivAt
  | succ n ih =>
    obtain ⟨g, h1, h2, h3, h4⟩ := ih
    obtain ⟨A, hA1, hA2, hA3⟩ := primitive_step (g 0) (h2 0 (Nat.zero_le _)) (h3 0 (Nat.zero_le _))
    refine ⟨fun k => Nat.casesOn k A g, h1, ?_, ?_, ?_⟩
    · intro k hk
      cases k with
      | zero => exact hA1
      | succ k => exact h2 k (by omega)
    · intro k hk
      cases k with
      | zero => exact hA2
      | succ k => exact h3 k (by omega)
    · intro k hk
      cases k with
      | zero => exact hA3
      | succ k => exact h4 k (by omega)

theorem compact_profile (r : ℕ) : ∃ g : ℕ → ℝ → ℝ, (∀ k ≤ r, ContDiff ℝ ∞ (g k)) ∧
    (∀ k ≤ r, ∀ t, 2 ≤ t → g k t = 0) ∧ (∀ k ≤ r, ∀ t, HasDerivAt (g k) (-g (k + 1) t) t) ∧
    ∫ z : Fin r → ℂ, g r (∑ i, ‖z i‖ ^ 2) = Real.pi ^ r := by
  obtain ⟨b, hb1, -, hb3, hb4, hb5⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num))
  have hz : ∀ t, 1 ≤ t → b t = 0 := by
    intro t ht
    by_contra hne
    exact absurd (hb1 (subset_tsupport _ hne)).2 (not_lt.2 ht)
  have hnn : ∀ t, 0 ≤ b t := fun t => (hb4 ⟨t, rfl⟩).1
  set f : (Fin r → ℂ) → ℝ := fun z => b (∑ i, ‖z i‖ ^ 2) with hf
  have hfc : Continuous f := hb3.continuous.comp (by fun_prop)
  have hfs : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Fin r → ℂ) 1) fun z hzb => ?_
    apply hz
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one] at hzb
    push_neg at hzb
    obtain ⟨i, hi⟩ := hzb
    calc (1 : ℝ) ≤ ‖z i‖ ^ 2 := by nlinarith
      _ ≤ _ := Finset.single_le_sum (f := fun i => ‖z i‖ ^ 2) (fun j _ => by positivity)
        (Finset.mem_univ i)
  have hpos : 0 < ∫ z, f z := by
    refine hfc.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0) hfs (fun z => hnn _) ?_
    simp [hf, hb5]
  set c := Real.pi ^ r / ∫ z, f z with hc
  obtain ⟨g, h1, h2, h3, h4⟩ := profile_chain b hb3 (fun t ht => hz t (by linarith)) r
  refine ⟨fun k t => c * g k t, fun k hk => contDiff_const.mul (h2 k hk),
    fun k hk t ht => by simp only [h3 k hk t ht, mul_zero], fun k hk t => ?_, ?_⟩
  · have := (h4 k hk t).const_mul c
    rwa [mul_neg] at this
  · simp only [h1]
    rw [integral_const_mul, hc]
    exact div_mul_cancel₀ _ hpos.ne'

variable {B F : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {X : Type*} [TopologicalSpace X] [ChartedSpace B X]
  {EB : X → Type*} [TopologicalSpace (TotalSpace F EB)]
  [∀ x, AddCommGroup (EB x)] [∀ x, Module ℂ (EB x)] [∀ x, TopologicalSpace (EB x)]
  [FiberBundle F EB] [VectorBundle ℂ F EB]
  [FiniteDimensional ℂ F]

/-- vanishing of the global form where the squared norm is at least two -/
theorem gval_zero (g : ℕ → ℝ → ℝ) (h3 : ∀ k ≤ (Module.finrank ℂ F), ∀ t, 2 ≤ t → g k t = 0)
    (h : HermitianMetric B F EB) (p : TotalSpace F EB) (hp : 2 ≤ (h.toFun p.proj p.2 p.2).re)
    (w : Fin ((Module.finrank ℂ F) * 2) → B × F) : gval g h p w = 0 := by
  have hr : rho (Gp h p.proj) zc (pt p) = (h.toFun p.proj p.2 p.2).re :=
    congrArg Complex.re (gram_eq h p.proj (pt p) (pt p) (pt p) p.2 p.2 rfl rfl rfl)
  unfold gval lform
  refine Finset.sum_eq_zero fun τ _ => ?_
  unfold lker
  rw [Finset.sum_eq_zero, mul_zero]
  intro S _
  rw [hr, h3 _ (by simpa using S.card_le_univ) _ hp]
  simp

/-- on a compact subset of a trivializing set, large vectors have large norm -/
theorem bound_local (h : HermitianMetric B F EB) (x₀ : X) {N : Set X} (hN : IsCompact N)
    (hNs : N ⊆ (trivializationAt F EB x₀).baseSet) :
    ∃ R : ℝ, ∀ p : TotalSpace F EB, p.proj ∈ N → R < ‖(trivializationAt F EB x₀ p).2‖ →
      2 ≤ (h.toFun p.proj p.2 p.2).re := by
  set T := trivializationAt F EB x₀
  have hpF : ProperSpace F := FiniteDimensional.proper ℂ F
  set f : X × F → ℝ := fun q => (h.toFun q.1 (T.symm q.1 q.2) (T.symm q.1 q.2)).re with hf
  have hsum : ∀ x ∈ T.baseSet, ∀ u : F, T.symm x u
      = ∑ i, (Module.finBasis ℂ F).repr u i • T.symm x (Module.finBasis ℂ F i) := by
    intro x hx u
    rw [← Trivialization.coe_symmₗ (R := ℂ) (hb := hx)]
    conv_lhs => rw [← (Module.finBasis ℂ F).sum_repr u, map_sum]
    exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
  have hfc : ContinuousOn f (N ×ˢ Metric.sphere (0 : F) 1) := by
    have h1 : ContinuousOn (fun q : X × F => (∑ i, ∑ j,
        conj ((Module.finBasis ℂ F).repr q.2 i) * ((Module.finBasis ℂ F).repr q.2 j *
          h.toFun q.1 (T.symm q.1 (Module.finBasis ℂ F i)) (T.symm q.1 (Module.finBasis ℂ F j)))).re)
        (N ×ˢ Metric.sphere (0 : F) 1) := by
      have hco : ∀ i, Continuous fun u : F => (Module.finBasis ℂ F).repr u i := fun i =>
        ((Module.finBasis ℂ F).coord i).continuous_of_finiteDimensional
      refine Complex.continuous_re.comp_continuousOn (continuousOn_finset_sum _ fun i _ =>
        continuousOn_finset_sum _ fun j _ => ?_)
      refine ((Complex.continuous_conj.comp ((hco i).comp continuous_snd)).continuousOn).mul
        ((((hco j).comp continuous_snd).continuousOn).mul ?_)
      exact ((h.smooth x₀ _ _).continuousOn.comp continuousOn_fst fun q hq => hNs hq.1)
    refine h1.congr fun q hq => ?_
    simp only [hf]
    rw [hsum q.1 (hNs hq.1) q.2]
    simp only [map_sum, LinearMap.map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      map_smul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hinj : ∀ x ∈ T.baseSet, ∀ u : F, T.symm x u = 0 → u = 0 := by
    intro x hx u hu
    have h1 := T.apply_mk_symm hx u
    have h2 := T.apply_mk_symm hx (0 : F)
    have h3 : T.symm x (0 : F) = 0 := by
      rw [← Trivialization.coe_symmₗ (R := ℂ) (hb := hx), map_zero]
    rw [hu] at h1
    rw [h3, h1] at h2
    exact (Prod.ext_iff.1 h2).2
  have hfp : ∀ q ∈ N ×ˢ Metric.sphere (0 : F) 1, 0 < f q := by
    intro q hq
    apply h.pos
    intro h0
    have := hinj q.1 (hNs hq.1) q.2 h0
    have h1 : ‖q.2‖ = 1 := by simpa using hq.2
    rw [this, norm_zero] at h1
    exact zero_ne_one h1
  obtain ⟨M, hM⟩ := (hN.prod (isCompact_sphere (0 : F) 1)).bddAbove_image
    (hfc.inv₀ fun q hq => (hfp q hq).ne')
  set M' := max M 1
  have hM1 : (1 : ℝ) ≤ M' := le_max_right _ _
  refine ⟨2 * M', fun p hp hR => ?_⟩
  set u := (T p).2
  have hu0 : 0 < ‖u‖ := by linarith
  have hx := hNs hp
  have hpu : T.symm p.proj u = p.2 := T.symm_proj_apply p hx
  set s : ℂ := ((‖u‖ : ℝ) : ℂ)
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.2 hu0.ne'
  have hmem : (p.proj, s⁻¹ • u) ∈ N ×ˢ Metric.sphere (0 : F) 1 := by
    refine ⟨hp, ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ hu0.ne']
  have h1 : (f (p.proj, s⁻¹ • u))⁻¹ ≤ M' := (hM ⟨_, hmem, rfl⟩).trans (le_max_left _ _)
  have h2 := hfp _ hmem
  have h3 : 1 / M' ≤ f (p.proj, s⁻¹ • u) := by
    rw [one_div]; exact inv_le_of_inv_le₀ h2 h1
  have h4 : (h.toFun p.proj p.2 p.2).re = ‖u‖ ^ 2 * f (p.proj, s⁻¹ • u) := by
    have h5 : p.2 = s • T.symm p.proj (s⁻¹ • u) := by
      rw [← hpu, ← Trivialization.coe_symmₗ (R := ℂ) (hb := hx), map_smul, smul_smul,
        mul_inv_cancel₀ hs, one_smul]
    rw [h5]
    simp only [hf, LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_smul, smul_eq_mul, s,
      Complex.conj_ofReal, Complex.re_ofReal_mul]
    ring
  rw [h4]
  have hM0 : 0 < M' := by linarith
  calc (2 : ℝ) ≤ (2 * M') ^ 2 * (1 / M') := by
        have : (2 * M') ^ 2 * (1 / M') = 4 * M' := by field_simp; ring
        rw [this]; linarith
    _ ≤ ‖u‖ ^ 2 * f (p.proj, s⁻¹ • u) := by
        apply mul_le_mul _ h3 (by positivity) (by positivity)
        exact pow_le_pow_left₀ (by positivity) hR.le 2

theorem compact_support [T2Space X] (h : HermitianMetric B F EB) (K : Set X) (hK : IsCompact K) :
    ∃ L : Set (TotalSpace F EB), IsCompact L ∧
      ∀ p : TotalSpace F EB, p.proj ∈ K → p ∉ L → 2 ≤ (h.toFun p.proj p.2 p.2).re := by
  have hpB : ProperSpace B := FiniteDimensional.proper ℂ B
  have hlc : LocallyCompactSpace B := inferInstance
  have hlX : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace B X
  have hpF : ProperSpace F := FiniteDimensional.proper ℂ F
  have h1 : ∀ x : X, ∃ N : Set X, N ∈ nhds x ∧ N ⊆ (trivializationAt F EB x).baseSet ∧ IsCompact N :=
    fun x => local_compact_nhds ((trivializationAt F EB x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F EB x))
  choose N hN1 hN2 hN3 using h1
  choose R hR using fun x => bound_local h x (hN3 x) (hN2 x)
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover N fun x _ => hN1 x
  refine ⟨⋃ x ∈ t, (fun q : X × F => (⟨q.1, (trivializationAt F EB x).symm q.1 q.2⟩ : TotalSpace F EB)) ''
    (N x ×ˢ Metric.closedBall (0 : F) (R x)), ?_, ?_⟩
  · refine t.isCompact_biUnion fun x _ => ?_
    refine ((hN3 x).prod (isCompact_closedBall _ _)).image_of_continuousOn ?_
    exact ((trivializationAt F EB x).continuousOn_symm).mono
      (Set.prod_mono (hN2 x) (Set.subset_univ _))
  · intro p hp hpL
    obtain ⟨x, hx, hpx⟩ := Set.mem_iUnion₂.1 (ht hp)
    apply hR x p hpx
    by_contra hle
    apply hpL
    refine Set.mem_iUnion₂.2 ⟨x, hx, (p.proj, (trivializationAt F EB x p).2), ⟨hpx, ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff]; exact not_lt.1 hle
    · have := (trivializationAt F EB x).symm_proj_apply p (hN2 x hpx)
      simp only [this]

end profile

end
end P

namespace P
section

/-! ### Comparison with the explicit formula, and assembly -/
section final
open scoped ContDiff ComplexConjugate Manifold Bundle
open Matrix OMA.S_mo_244249 Bundle MeasureTheory

theorem sums_swap {T S P : Type*} [Fintype T] [Fintype S] [Fintype P] (c e k : ℂ) (a : S → ℂ)
    (s : P → ℂ) (t : T → ℂ) (Y : S → P → T → ℂ) :
    c * e * ∑ x, a x * ∑ y, s y * (k * ∑ z, t z * Y x y z)
      = c * ∑ z, t z * ∑ x, a x * (e * ∑ y, s y * (k * Y x y z)) := by
  simp only [Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring

section
variable {B F : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem fd_fst (f0 : B → ℂ) (q v : B × F) :
    fderiv ℝ (fun q : B × F => f0 q.1) q v = fderiv ℝ f0 q.1 v.1 := by
  by_cases hd : DifferentiableAt ℝ f0 q.1
  · have h1 : HasFDerivAt (fun q : B × F => f0 q.1)
        ((fderiv ℝ f0 q.1).comp (ContinuousLinearMap.fst ℝ B F)) q :=
      hd.hasFDerivAt.comp q (hasFDerivAt_fst (𝕜 := ℝ))
    rw [h1.fderiv]; rfl
  · have h2 : ¬ DifferentiableAt ℝ (fun q : B × F => f0 q.1) q := by
      intro h
      apply hd
      have h3 : DifferentiableAt ℝ (fun y : B => (y, q.2)) q.1 := by fun_prop
      exact DifferentiableAt.comp (g := fun q : B × F => f0 q.1) (f := fun y : B => (y, q.2)) q.1 h h3
    rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt h2]; rfl

end

section mqlocal
variable {B F : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- a Gram matrix on the base as a function on the total space -/
def Gf (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (G0 : B → Matrix (Fin (Module.finrank ℂ F)) (Fin (Module.finrank ℂ F)) ℂ) (q : B × F) :
    Matrix (Fin (Module.finrank ℂ F)) (Fin (Module.finrank ℂ F)) ℂ := G0 q.1

variable (G0 : B → Matrix (Fin (Module.finrank ℂ F)) (Fin (Module.finrank ℂ F)) ℂ)

theorem PP_gram (q w : B × F) :
    PP (Gf F G0) q w = Matrix.of fun i j => del (fun y' => G0 y' i j) q.1 w.1 := by
  ext1 i j
  have h1 : ∀ v : B × F, dM (Gf F G0) q v i j = fderiv ℝ (fun y' => G0 y' i j) q.1 v.1 :=
    fun v => fd_fst (fun y' => G0 y' i j) q v
  simp only [PP, Matrix.smul_apply, Matrix.sub_apply, h1, of_apply, del, smul_eq_mul, Prod.smul_fst]
  ring

theorem LA_conn (q w : B × F) : LA (Gf F G0) q w = conn G0 q.1 w.1 := by
  unfold LA conn
  rw [PP_gram]
  rfl

theorem cv_curv (q w w' : B × F) :
    cv (LA (Gf F G0)) q w w' = curv G0 q.1 w.1 w'.1 := by
  have h1 : ∀ v v' : B × F, dM (fun q => LA (Gf F G0) q v) q v'
      = Matrix.of fun i j => fderiv ℝ (fun y' => conn G0 y' v.1 i j) q.1 v'.1 := by
    intro v v'
    ext1 i j
    have : (fun q => LA (Gf F G0) q v) = fun q => conn G0 q.1 v.1 :=
      funext fun q => LA_conn G0 q v
    rw [this]
    exact fd_fst (fun y' => conn G0 y' v.1 i j) q v'
  unfold cv curv
  rw [h1, h1, LA_conn, LA_conn]
  rfl

theorem ph_eq (q w : B × F) (i : Fin (Module.finrank ℂ F)) :
    ph (LA (Gf F G0)) zc q w i () = nablaTaut G0 q w i := by
  unfold ph
  rw [LA_conn]
  rfl

theorem ps_eq (q w : B × F) (j : Fin (Module.finrank ℂ F)) :
    ps (LA (Gf F G0)) (Gf F G0) zc q w () j = nablaTautDual G0 q w j := by
  simp only [ps, mul_apply, conjTranspose_apply, ph_eq, Complex.star_def, nablaTautDual]
  rfl

theorem lent_entry (q : B × F) (s : Prop) [Decidable s]
    (i j : Fin (Module.finrank ℂ F)) (w w' : B × F) :
    entry G0 q s i j w w' = lent (LA (Gf F G0)) (Gf F G0) zc s i j q w w' := by
  unfold lent entry
  rw [ph_eq, ph_eq, ps_eq, ps_eq, cv_curv]

theorem mq_loc (ρ : ℝ) (q : B × F) (hr : rho (Gf F G0) zc q = ρ)
    (w : Fin ((Module.finrank ℂ F) * 2) → B × F) :
    localMathaiQuillen G0 ρ q w = (Complex.I / (2 * Real.pi)) ^ (Module.finrank ℂ F) *
      lform (fun _ t => Real.exp (-t)) (LA (Gf F G0)) (Gf F G0) zc q w := by
  unfold localMathaiQuillen
  simp only [lent_entry]
  rw [sums_swap]
  unfold lform lker
  rw [hr]
  refine congrArg _ (Finset.sum_congr rfl fun τ _ => congrArg _ (Finset.sum_congr rfl fun S _ =>
    congrArg _ (congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _ ?_))))
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_mul_eq_div]
  rfl

end mqlocal

variable {B F : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {X : Type*} [TopologicalSpace X] [ChartedSpace B X]
  {EB : X → Type*} [TopologicalSpace (TotalSpace F EB)]
  [∀ x, AddCommGroup (EB x)] [∀ x, Module ℂ (EB x)] [∀ x, TopologicalSpace (EB x)]
  [FiberBundle F EB] [VectorBundle ℂ F EB]
  [FiniteDimensional ℂ F]

theorem mq_eq (h : HermitianMetric B F EB) (p : TotalSpace F EB) (w : Fin ((Module.finrank ℂ F) * 2) → B × F) :
    mathaiQuillen h p w = (Complex.I / (2 * Real.pi)) ^ (Module.finrank ℂ F) *
      gval (fun _ t => Real.exp (-t)) h p w := by
  have hr : rho (Gp h p.proj) zc (pt p) = (h.toFun p.proj p.2 p.2).re :=
    congrArg Complex.re (gram_eq h p.proj (pt p) (pt p) (pt p) p.2 p.2 rfl rfl rfl)
  exact mq_loc (gram h p.proj) _ (pt p) hr w

theorem const_eq (r : ℕ) :
    (Complex.I / (2 * Real.pi)) ^ r * (-2 * Complex.I) ^ r * ((Real.pi ^ r : ℝ) : ℂ) = 1 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have h : Complex.I / (2 * Real.pi) * (-2 * Complex.I) * Real.pi = 1 := by
    have : Complex.I / (2 * Real.pi) * (-2 * Complex.I) * Real.pi
        = -(Complex.I * Complex.I) * ((2 * Real.pi) / (2 * Real.pi)) := by ring
    rw [this, Complex.I_mul_I, div_self (mul_ne_zero two_ne_zero hpi)]; norm_num
  rw [Complex.ofReal_pow, ← mul_pow, ← mul_pow, h, one_pow]

variable [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ, B) ω X] [ContMDiffVectorBundle ω F EB 𝓘(ℂ, B)]

theorem normalized (g : ℕ → ℝ → ℝ) (h1 : ∀ k ≤ (Module.finrank ℂ F), ContDiff ℝ ∞ (g k))
    (h4 : ∀ k ≤ (Module.finrank ℂ F), ∀ t, HasDerivAt (g k) (-g (k + 1) t) t)
    (hint : ∫ z : Fin (Module.finrank ℂ F) → ℂ, g (Module.finrank ℂ F) (∑ i, ‖z i‖ ^ 2) = Real.pi ^ (Module.finrank ℂ F)) (h : HermitianMetric B F EB)
    (Θ : Form (J B F) (TotalSpace F EB) ((Module.finrank ℂ F) * 2))
    (hΘ : ∀ p w, Θ p w = (Complex.I / (2 * Real.pi)) ^ (Module.finrank ℂ F) * gval g h p w) :
    Θ.IsNormalizedClosed ∧ Θ.IsOfType (Module.finrank ℂ F) (Module.finrank ℂ F) := by
  obtain ⟨s1, s2, s3⟩ := global_main g h4 h1 h _ Θ hΘ
  refine ⟨⟨s1, s2, fun x b => ?_⟩, s3⟩
  rw [fibre_int g (fun k hk => (h1 k hk).of_le (by simp)) h _ Θ hΘ x b, hint]
  exact const_eq (Module.finrank ℂ F)

end final

end
end P


section
namespace P

/-! ### Rapid decrease along the fibres -/
section decay
open Matrix OMA.S_mo_244249

variable {B F : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {W W' W'' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [NormedAddCommGroup W''] [NormedSpace ℝ W'']

/-- the derivative of order `n` has polynomial growth along the fibres -/
def TmO (S : Set B) (f : B × F → W) (n : ℕ) : Prop :=
  ∀ N ⊆ S, IsCompact N → ∃ (l : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ y ∈ N, ∀ v : F,
    ‖iteratedFDeriv ℝ n f (y, v)‖ ≤ C * (1 + ‖v‖) ^ l

/-- the derivative of order `n` decays rapidly along the fibres -/
def RdO (S : Set B) (f : B × F → W) (n : ℕ) : Prop :=
  ∀ N ⊆ S, IsCompact N → ∀ l : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ N, ∀ v : F,
    (1 + ‖v‖) ^ l * ‖iteratedFDeriv ℝ n f (y, v)‖ ≤ C

structure Tm (S : Set B) (f : B × F → W) : Prop where
  sm : ContDiffOn ℝ ∞ f (S ×ˢ Set.univ)
  bd : ∀ n, TmO S f n

structure Rd (S : Set B) (f : B × F → W) : Prop where
  sm : ContDiffOn ℝ ∞ f (S ×ˢ Set.univ)
  bd : ∀ n, RdO S f n

variable {S : Set B}

theorem bil_bound (hS : IsOpen S) (L : W →L[ℝ] W' →L[ℝ] W'') {f : B × F → W} {g : B × F → W'}
    (hf : ContDiffOn ℝ ∞ f (S ×ˢ Set.univ)) (hg : ContDiffOn ℝ ∞ g (S ×ˢ Set.univ)) (n : ℕ)
    {y : B} (hy : y ∈ S) (v : F) :
    ‖iteratedFDeriv ℝ n (fun q => L (f q) (g q)) (y, v)‖ ≤ ‖L‖ * ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f (y, v)‖ * ‖iteratedFDeriv ℝ (n - i) g (y, v)‖ := by
  have ho : IsOpen (S ×ˢ (Set.univ : Set F)) := hS.prod isOpen_univ
  have hm : (y, v) ∈ S ×ˢ (Set.univ : Set F) := ⟨hy, trivial⟩
  have := L.norm_iteratedFDerivWithin_le_of_bilinear hf hg ho.uniqueDiffOn hm (n := n)
    (by exact_mod_cast le_top)
  simpa only [iteratedFDerivWithin_of_isOpen _ ho hm] using this

theorem RdO.bilin (hS : IsOpen S) (L : W →L[ℝ] W' →L[ℝ] W'') {f : B × F → W} {g : B × F → W'}
    (hf : ContDiffOn ℝ ∞ f (S ×ˢ Set.univ)) (hg : Tm S g) {n : ℕ} (h : ∀ i ≤ n, RdO S f i) :
    RdO S (fun q => L (f q) (g q)) n := by
  intro N hN hNc l
  have h1 : ∀ i : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ N, ∀ v : F, i ≤ n → (1 + ‖v‖) ^ l *
      (‖iteratedFDeriv ℝ i f (y, v)‖ * ‖iteratedFDeriv ℝ (n - i) g (y, v)‖) ≤ C := by
    intro i
    by_cases hi : i ≤ n
    · obtain ⟨l', C', hC', hb'⟩ := hg.bd (n - i) N hN hNc
      obtain ⟨C, hC, hb⟩ := h i hi N hN hNc (l + l')
      refine ⟨C * C', by positivity, fun y hy v _ => ?_⟩
      calc _ ≤ (1 + ‖v‖) ^ l * (‖iteratedFDeriv ℝ i f (y, v)‖ * (C' * (1 + ‖v‖) ^ l')) := by
            gcongr; exact hb' y hy v
        _ = ((1 + ‖v‖) ^ (l + l') * ‖iteratedFDeriv ℝ i f (y, v)‖) * C' := by ring
        _ ≤ _ := by gcongr; exact hb y hy v
    · exact ⟨0, le_rfl, fun _ _ _ h => absurd h hi⟩
  choose C hC hb using h1
  have hL : 0 ≤ ‖L‖ := norm_nonneg L
  refine ⟨‖L‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C i,
    mul_nonneg hL (Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hC i)),
    fun y hy v => ?_⟩
  calc _ ≤ (1 + ‖v‖) ^ l * (‖L‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i f (y, v)‖ * ‖iteratedFDeriv ℝ (n - i) g (y, v)‖) := by
        gcongr; exact bil_bound hS L hf hg.sm n (hN hy) v
    _ = ‖L‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ((1 + ‖v‖) ^ l *
          (‖iteratedFDeriv ℝ i f (y, v)‖ * ‖iteratedFDeriv ℝ (n - i) g (y, v)‖)) := by
        rw [mul_left_comm, Finset.mul_sum]
        exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
    _ ≤ _ := by
        gcongr with i hi
        exact hb i y hy v (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))

theorem Tm.bilin (hS : IsOpen S) (L : W →L[ℝ] W' →L[ℝ] W'') {f : B × F → W} {g : B × F → W'}
    (hf : Tm S f) (hg : Tm S g) : Tm S (fun q => L (f q) (g q)) := by
  refine ⟨L.isBoundedBilinearMap.contDiff.comp_contDiffOn (hf.sm.prodMk hg.sm), fun n N hN hNc => ?_⟩
  choose l C hC hb using fun i => hf.bd i N hN hNc
  choose l' C' hC' hb' using fun i => hg.bd i N hN hNc
  set M := ∑ i ∈ Finset.range (n + 1), (l i + l' (n - i)) with hM
  have hL : 0 ≤ ‖L‖ := norm_nonneg L
  refine ⟨M, ‖L‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (C i * C' (n - i)),
    mul_nonneg hL (Finset.sum_nonneg fun i _ => mul_nonneg (by positivity)
      (mul_nonneg (hC i) (hC' _))), fun y hy v => ?_⟩
  refine (bil_bound hS L hf.sm hg.sm n (hN hy) v).trans ?_
  rw [mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) hL
  have h1 : (1 : ℝ) ≤ 1 + ‖v‖ := by linarith [norm_nonneg v]
  have hle : l i + l' (n - i) ≤ M :=
    Finset.single_le_sum (f := fun i => l i + l' (n - i)) (fun _ _ => Nat.zero_le _) hi
  calc _ ≤ (n.choose i : ℝ) * (C i * (1 + ‖v‖) ^ l i) * (C' (n - i) * (1 + ‖v‖) ^ l' (n - i)) := by
        have h3 := hC i
        have h4 := hb i y hy v
        have h5 := hb' (n - i) y hy v
        refine mul_le_mul (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)) h5 (norm_nonneg _) ?_
        positivity
    _ = (n.choose i : ℝ) * (C i * C' (n - i)) * (1 + ‖v‖) ^ (l i + l' (n - i)) := by ring
    _ ≤ _ := by
        have := mul_nonneg (hC i) (hC' (n - i))
        refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hle) ?_
        exact mul_nonneg (Nat.cast_nonneg _) this

/-- functions of the base variable have bounded derivatives along the fibres -/
theorem Tm.base (hS : IsOpen S) {f : B × F → W} (hf : ContDiffOn ℝ ∞ f (S ×ˢ Set.univ))
    (h : ∀ q, f q = f (q.1, 0)) : Tm S f := by
  refine ⟨hf, fun n N hN hNc => ?_⟩
  have ho : IsOpen (S ×ˢ (Set.univ : Set F)) := hS.prod isOpen_univ
  have hc : ContinuousOn (iteratedFDeriv ℝ n f) (S ×ˢ Set.univ) :=
    ContinuousOn.continuousOn_iteratedFDeriv hf ho (by exact_mod_cast le_top)
  obtain ⟨C, hC⟩ := (hNc.prod (isCompact_singleton (x := (0 : F)))).exists_bound_of_continuousOn
    (hc.mono (Set.prod_mono hN (Set.subset_univ _)))
  refine ⟨0, max C 0, le_max_right _ _, fun y hy v => ?_⟩
  have h1 : (fun q => f (q + (0, v))) = f := by
    funext q; rw [h, h q]; simp
  have h2 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := f) n ((0 : B), v) (y, 0)
  rw [h1] at h2
  have h3 : ((y, 0) : B × F) + (0, v) = (y, v) := by simp
  rw [h3] at h2
  rw [← h2, pow_zero, mul_one]
  exact (hC _ ⟨hy, Set.mem_singleton _⟩).trans (le_max_left _ _)

theorem Tm.const (hS : IsOpen S) (c : W) : Tm S (fun _ : B × F => c) :=
  Tm.base hS contDiffOn_const fun _ => rfl

theorem Tm.clm (hS : IsOpen S) (L : B × F →L[ℝ] W) : Tm S (fun q => L q) := by
  refine ⟨L.contDiff.contDiffOn, fun n => ?_⟩
  cases n with
  | zero =>
    intro N hN hNc
    obtain ⟨R, hR⟩ := hNc.isBounded.exists_norm_le
    refine ⟨1, ‖L‖ * (|R| + 1), by positivity, fun y hy v => ?_⟩
    rw [norm_iteratedFDeriv_zero, pow_one]
    refine (L.le_opNorm _).trans ?_
    rw [mul_assoc]
    gcongr
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · have h1 := (hR y hy).trans (le_abs_self R)
      change ‖y‖ ≤ _
      nlinarith [norm_nonneg v, abs_nonneg R]
    · change ‖v‖ ≤ _
      nlinarith [norm_nonneg v, abs_nonneg R]
  | succ n =>
    intro N hN hNc
    obtain ⟨l, C, hC, hb⟩ := (Tm.const (F := F) hS L).bd n N hN hNc
    refine ⟨l, C, hC, fun y hy v => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv]
    have : fderiv ℝ (fun q => L q) = fun _ => L := funext fun q => L.fderiv
    rw [this]; exact hb y hy v

theorem Tm.fderiv (hS : IsOpen S) {f : B × F → W} (hf : Tm S f) : Tm S (fderiv ℝ f) := by
  have ho : IsOpen (S ×ˢ (Set.univ : Set F)) := hS.prod isOpen_univ
  refine ⟨hf.sm.fderiv_of_isOpen ho (by simp), fun n N hN hNc => ?_⟩
  obtain ⟨l, C, hC, hb⟩ := hf.bd (n + 1) N hN hNc
  exact ⟨l, C, hC, fun y hy v => by rw [norm_iteratedFDeriv_fderiv]; exact hb y hy v⟩

/-- the constant bilinear map used to treat composition with a linear map as a product -/
def postL (L : W →L[ℝ] W') : W →L[ℝ] ℝ →L[ℝ] W' :=
  ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] W' →L[ℝ] W').flip).comp L

theorem Tm.post (hS : IsOpen S) (L : W →L[ℝ] W') {f : B × F → W} (hf : Tm S f) :
    Tm S (fun q => L (f q)) := by
  have := Tm.bilin hS (postL L) hf (Tm.const hS (1 : ℝ))
  simpa [postL] using this

theorem Rd.bilin (hS : IsOpen S) (L : W →L[ℝ] W' →L[ℝ] W'') {f : B × F → W} {g : B × F → W'}
    (hf : Rd S f) (hg : Tm S g) : Rd S (fun q => L (f q) (g q)) :=
  ⟨L.isBoundedBilinearMap.contDiff.comp_contDiffOn (hf.sm.prodMk hg.sm),
    fun _ => RdO.bilin hS L hf.sm hg fun i _ => hf.bd i⟩

theorem Rd.post (hS : IsOpen S) (L : W →L[ℝ] W') {f : B × F → W} (hf : Rd S f) :
    Rd S (fun q => L (f q)) := by
  have := Rd.bilin hS (postL L) hf (Tm.const hS (1 : ℝ))
  simpa [postL] using this

theorem Tm.add (hS : IsOpen S) {f g : B × F → W} (hf : Tm S f) (hg : Tm S g) :
    Tm S (fun q => f q + g q) := by
  have ho : IsOpen (S ×ˢ (Set.univ : Set F)) := hS.prod isOpen_univ
  refine ⟨hf.sm.add hg.sm, fun n N hN hNc => ?_⟩
  obtain ⟨l, C, hC, hb⟩ := hf.bd n N hN hNc
  obtain ⟨l', C', hC', hb'⟩ := hg.bd n N hN hNc
  refine ⟨l + l', C + C', by positivity, fun y hy v => ?_⟩
  have hm : S ×ˢ (Set.univ : Set F) ∈ nhds (y, v) := ho.mem_nhds ⟨hN hy, trivial⟩
  have h1 : (1 : ℝ) ≤ 1 + ‖v‖ := by linarith [norm_nonneg v]
  have he := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := n)
    ((hf.sm.contDiffAt hm).of_le (by exact_mod_cast le_top))
    ((hg.sm.contDiffAt hm).of_le (by exact_mod_cast le_top))
  change ‖iteratedFDeriv ℝ n (f + g) (y, v)‖ ≤ _
  rw [he, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((hb y hy v).trans ?_) ((hb' y hy v).trans ?_))
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) hC
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) hC'

theorem Rd.add (hS : IsOpen S) {f g : B × F → W} (hf : Rd S f) (hg : Rd S g) :
    Rd S (fun q => f q + g q) := by
  have ho : IsOpen (S ×ˢ (Set.univ : Set F)) := hS.prod isOpen_univ
  refine ⟨hf.sm.add hg.sm, fun n N hN hNc l => ?_⟩
  obtain ⟨C, hC, hb⟩ := hf.bd n N hN hNc l
  obtain ⟨C', hC', hb'⟩ := hg.bd n N hN hNc l
  refine ⟨C + C', by positivity, fun y hy v => ?_⟩
  have hm : S ×ˢ (Set.univ : Set F) ∈ nhds (y, v) := ho.mem_nhds ⟨hN hy, trivial⟩
  have he := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := n)
    ((hf.sm.contDiffAt hm).of_le (by exact_mod_cast le_top))
    ((hg.sm.contDiffAt hm).of_le (by exact_mod_cast le_top))
  change (1 + ‖v‖) ^ l * ‖iteratedFDeriv ℝ n (f + g) (y, v)‖ ≤ _
  rw [he]
  calc _ ≤ (1 + ‖v‖) ^ l * (‖iteratedFDeriv ℝ n f (y, v)‖ + ‖iteratedFDeriv ℝ n g (y, v)‖) := by
        gcongr; exact norm_add_le _ _
    _ = _ := mul_add _ _ _
    _ ≤ _ := add_le_add (hb y hy v) (hb' y hy v)

theorem Tm.sum (hS : IsOpen S) {ι : Type*} (s : Finset ι) {f : ι → B × F → W}
    (h : ∀ i ∈ s, Tm S (f i)) : Tm S (fun q => ∑ i ∈ s, f i q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Tm.const hS (0 : W)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact Tm.add hS (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Rd.zero : Rd S (fun _ : B × F => (0 : W)) := by
  refine ⟨contDiffOn_const, fun n N _ _ l => ⟨0, le_rfl, fun y _ v => ?_⟩⟩
  have : iteratedFDeriv ℝ n (fun _ : B × F => (0 : W)) (y, v) = 0 := by
    have := congrFun (iteratedFDeriv_fun_zero (𝕜 := ℝ) (E := B × F) (F := W) (n := n)) (y, v)
    exact this
  rw [this, norm_zero, mul_zero]

theorem Rd.sum (hS : IsOpen S) {ι : Type*} (s : Finset ι) {f : ι → B × F → W}
    (h : ∀ i ∈ s, Rd S (f i)) : Rd S (fun q => ∑ i ∈ s, f i q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Rd.zero (W := W)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact Rd.add hS (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Tm.mul (hS : IsOpen S) {f g : B × F → ℂ} (hf : Tm S f) (hg : Tm S g) :
    Tm S (fun q => f q * g q) := Tm.bilin hS (ContinuousLinearMap.mul ℝ ℂ) hf hg

theorem Tm.prod (hS : IsOpen S) {ι : Type*} (s : Finset ι) {f : ι → B × F → ℂ}
    (h : ∀ i ∈ s, Tm S (f i)) : Tm S (fun q => ∏ i ∈ s, f i q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Tm.const hS (1 : ℂ)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact Tm.mul hS (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Tm.conj (hS : IsOpen S) {f : B × F → ℂ} (hf : Tm S f) :
    Tm S (fun q => (starRingEnd ℂ) (f q)) :=
  Tm.post hS Complex.conjCLE.toContinuousLinearMap hf

theorem Rd.congr (hS : IsOpen S) {f g : B × F → W} (hf : Rd S f)
    (h : ∀ q ∈ S ×ˢ (Set.univ : Set F), g q = f q) : Rd S g := by
  have ho : IsOpen (S ×ˢ (Set.univ : Set F)) := hS.prod isOpen_univ
  refine ⟨hf.sm.congr h, fun n N hN hNc l => ?_⟩
  obtain ⟨C, hC, hb⟩ := hf.bd n N hN hNc l
  refine ⟨C, hC, fun y hy v => ?_⟩
  have he : g =ᶠ[nhds (y, v)] f :=
    Filter.eventually_of_mem (ho.mem_nhds ⟨hN hy, trivial⟩) h
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
  exact hb y hy v

theorem Rd.rapid {f : B × F → W} (hf : Rd S f) : RapidlyDecreasingOn f S := by
  intro N hN hNc n l
  obtain ⟨C, -, hb⟩ := hf.bd n N hN hNc l
  refine ⟨C, fun y hy v => le_trans ?_ (hb y hy v)⟩
  gcongr
  linarith

/-- a decaying exponential of a tempered function decays with all derivatives -/
theorem Rd.exp (hS : IsOpen S) {ρ : B × F → ℝ} (hρ : Tm S ρ)
    (h0 : RdO S (fun q => Real.exp (-ρ q)) 0) : Rd S (fun q => Real.exp (-ρ q)) := by
  have ho : IsOpen (S ×ˢ (Set.univ : Set F)) := hS.prod isOpen_univ
  have hsm : ContDiffOn ℝ ∞ (fun q => Real.exp (-ρ q)) (S ×ˢ Set.univ) :=
    Real.contDiff_exp.comp_contDiffOn hρ.sm.neg
  refine ⟨hsm, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => exact h0
    | succ n =>
      set L : ℝ →L[ℝ] (B × F →L[ℝ] ℝ) →L[ℝ] (B × F →L[ℝ] ℝ) := ContinuousLinearMap.lsmul ℝ ℝ
      have hρ' : Tm S (fun q => -ρ q) := by
        have := Tm.post hS (-ContinuousLinearMap.id ℝ ℝ) hρ
        simpa using this
      have key := RdO.bilin hS L hsm (Tm.fderiv hS hρ') (n := n) fun i hi => ih i (by omega)
      intro N hN hNc l
      obtain ⟨C, hC, hb⟩ := key N hN hNc l
      refine ⟨C, hC, fun y hy v => ?_⟩
      rw [← norm_iteratedFDeriv_fderiv]
      have he : fderiv ℝ (fun q => Real.exp (-ρ q)) =ᶠ[nhds (y, v)]
          fun q => L (Real.exp (-ρ q)) (_root_.fderiv ℝ (fun q => -ρ q) q) := by
        refine Filter.eventually_of_mem (ho.mem_nhds ⟨hN hy, trivial⟩) fun q hq => ?_
        have hd : DifferentiableAt ℝ (fun q => -ρ q) q :=
          (hρ'.sm.contDiffAt (ho.mem_nhds hq)).differentiableAt (by simp)
        have : HasFDerivAt (fun q => Real.exp (-ρ q)) (Real.exp (-ρ q) • _root_.fderiv ℝ (fun q => -ρ q) q) q :=
          hd.hasFDerivAt.exp
        change _root_.fderiv ℝ (fun q => Real.exp (-ρ q)) q = _
        rw [this.fderiv]
        rfl
      rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
      exact hb y hy v

theorem poly_exp (l : ℕ) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
    (1 + t) ^ l * Real.exp (-(c * t ^ 2)) ≤ C := by
  refine ⟨(2 / c) ^ l * l.factorial * Real.exp c, by positivity, fun t ht => ?_⟩
  set x := c * (1 + t) ^ 2 / 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have h1 : x ^ l / l.factorial ≤ Real.exp x := Real.pow_div_factorial_le_exp x hx0 l
  have hf : (0 : ℝ) < l.factorial := by exact_mod_cast l.factorial_pos
  rw [div_le_iff₀ hf] at h1
  have h2 : (1 + t) ^ l ≤ (2 / c) ^ l * x ^ l := by
    rw [← mul_pow]
    have : 2 / c * x = (1 + t) ^ 2 := by rw [hx]; field_simp
    rw [this]
    gcongr
    nlinarith
  have h3 : Real.exp x * Real.exp (-(c * t ^ 2)) ≤ Real.exp c := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    rw [hx]; nlinarith [mul_nonneg hc.le (sq_nonneg (1 - t))]
  calc _ ≤ ((2 / c) ^ l * (Real.exp x * l.factorial)) * Real.exp (-(c * t ^ 2)) := by
        gcongr; exact h2.trans (by gcongr)
    _ = (2 / c) ^ l * l.factorial * (Real.exp x * Real.exp (-(c * t ^ 2))) := by ring
    _ ≤ _ := by gcongr

end decay
end P
end

section
namespace P

/-! ### Positive Gram matrices on an open subset of the base -/
section gramlocal
open Matrix OMA.S_mo_244249 MeasureTheory

variable {B F : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- the sesquilinear form with a given matrix -/
def Mf (M : Matrix (Fin (Module.finrank ℂ F)) (Fin (Module.finrank ℂ F)) ℂ) :
    F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun v w => ∑ i, ∑ j, conj ((Module.finBasis ℂ F).repr v i) * M i j * (Module.finBasis ℂ F).repr w j)
    (fun a b c => by simp [add_mul, Finset.sum_add_distrib])
    (fun a b c => by simp [Finset.mul_sum, mul_assoc])
    (fun a b c => by simp [mul_add, Finset.sum_add_distrib])
    (fun a b c => by simp [Finset.mul_sum, mul_left_comm])

variable (M : Matrix (Fin (Module.finrank ℂ F)) (Fin (Module.finrank ℂ F)) ℂ)

theorem Mf_apply (v w : F) : Mf M v w = ∑ i, ∑ j,
    conj ((Module.finBasis ℂ F).repr v i) * M i j * (Module.finBasis ℂ F).repr w j := rfl

theorem zc_Mf (p q : B × F) : ((zc p)ᴴ * M * zc q) () () = Mf M p.2 q.2 := by
  simp only [mul_apply, conjTranspose_apply, zc, of_apply, Mf_apply, Finset.sum_mul,
    Complex.star_def]
  exact Finset.sum_comm

theorem Mf_basis (i j : Fin (Module.finrank ℂ F)) :
    Mf M (Module.finBasis ℂ F i) (Module.finBasis ℂ F j) = M i j := by
  simp [Mf_apply, Finsupp.single_apply]

theorem rho_Mf (G0 : B → Matrix (Fin (Module.finrank ℂ F)) (Fin (Module.finrank ℂ F)) ℂ) (q : B × F) :
    rho (Gf F G0) zc q = (Mf (G0 q.1) q.2 q.2).re := congrArg Complex.re (zc_Mf (G0 q.1) q q)

/-- every sesquilinear form is the one of its matrix -/
theorem Mf_of (s : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ) :
    Mf (Matrix.of fun i j => s (Module.finBasis ℂ F i) (Module.finBasis ℂ F j)) = s := by
  refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
  rw [Mf_apply]
  conv_rhs => rw [← (Module.finBasis ℂ F).sum_repr v, ← (Module.finBasis ℂ F).sum_repr w]
  simp only [map_sum, LinearMap.map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    map_smul, Finset.mul_sum, of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  first | rfl | ring

/-- a smooth family of positive Hermitian matrices over an open set -/
structure GG (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (G0 : B → Matrix (Fin (Module.finrank ℂ F)) (Fin (Module.finrank ℂ F)) ℂ) (S : Set B) : Prop where
  op : IsOpen S
  sm : ∀ i j, ContDiffOn ℝ ∞ (fun y => G0 y i j) S
  herm : ∀ y ∈ S, (G0 y)ᴴ = G0 y
  pos : ∀ y ∈ S, ∀ v : F, v ≠ 0 → 0 < (Mf (G0 y) v v).re

variable {G0 : B → Matrix (Fin (Module.finrank ℂ F)) (Fin (Module.finrank ℂ F)) ℂ} {S : Set B}

theorem Mf_symm (hM : Mᴴ = M) (v w : F) : conj (Mf M v w) = Mf M w v := by
  rw [Mf_apply, Mf_apply]
  simp only [map_sum, map_mul, Complex.conj_conj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : conj (M j i) = M i j := congrFun (congrFun hM i) j
  rw [this]; ring

theorem Mf_quad (b : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F) (z : Fin (Module.finrank ℂ F) → ℂ) :
    Mf M (∑ i, z i • b i) (∑ i, z i • b i)
      = star z ⬝ᵥ (Matrix.of fun i j => Mf M (b i) (b j)) *ᵥ z := by
  simp only [map_sum, LinearMap.map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    map_smul, dotProduct, mulVec, Finset.mul_sum, of_apply, Pi.star_apply, Complex.star_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

open scoped ComplexOrder in
theorem GG.posdef (h : GG F G0 S) {y : B} (hy : y ∈ S)
    (b : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F) :
    (Matrix.of fun i j => Mf (G0 y) (b i) (b j)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j; exact Mf_symm _ (h.herm y hy) _ _
  · intro z hz
    rw [← Mf_quad]
    have hne : ∑ i, z i • b i ≠ 0 := by
      intro h0
      apply hz
      funext i
      exact (Fintype.linearIndependent_iff.1 b.linearIndependent) z h0 i
    have h1 := h.pos y hy _ hne
    have h2 := Complex.conj_eq_iff_re.1 (Mf_symm _ (h.herm y hy) (∑ i, z i • b i) (∑ i, z i • b i))
    rw [← h2]
    exact_mod_cast h1

open scoped ComplexOrder in
theorem GG.gd (h : GG F G0 S) : Gd (Gf F G0) (S ×ˢ (Set.univ : Set F)) := by
  refine ⟨h.op.prod isOpen_univ, fun q hq i j => ?_, fun q hq => h.herm _ hq.1, fun q hq => ?_⟩
  · exact ((h.sm i j).contDiffAt (h.op.mem_nhds hq.1)).comp q contDiffAt_fst
  · have h1 := (h.posdef hq.1 (Module.finBasis ℂ F)).det_pos.ne'
    have h2 : (Matrix.of fun i j => Mf (G0 q.1) (Module.finBasis ℂ F i) (Module.finBasis ℂ F j))
        = G0 q.1 := by ext i j; exact Mf_basis _ i j
    rw [h2] at h1
    exact isUnit_iff_ne_zero.2 h1

/-- value on a vertical frame -/
theorem GG.fib_val (h : GG F G0 S) (g : ℕ → ℝ → ℝ) (hgs : ∀ k ≤ (Module.finrank ℂ F), ContDiff ℝ 1 (g k))
    {y : B} (hy : y ∈ S) (v : F) (b : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F) :
    lform g (LA (Gf F G0)) (Gf F G0) zc (y, v) (fun k => ((0 : B),
      (if (finProdFinEquiv.symm k).2 = 0 then (1 : ℂ) else Complex.I) • b (finProdFinEquiv.symm k).1))
      = (g (Module.finrank ℂ F) (Mf (G0 y) v v).re : ℂ) * (-2 * Complex.I) ^ (Module.finrank ℂ F) *
        (Matrix.of fun i j => Mf (G0 y) (b i) (b j)).det := by
  have hq : ((y, v) : B × F) ∈ S ×ˢ (Set.univ : Set F) := ⟨hy, trivial⟩
  have h2 : ((1 : ℕ∞ω) + 1) ≤ ∞ := by rw [one_add_one_eq_two]; exact two_le_inf
  have key := fib_alg0 g hgs (Gf F G0) (y, v) (cv_vert' (Gf F G0) G0 rfl (y, v))
    (LA_vert' (Gf F G0) G0 rfl (y, v)) (fun w => (LA_CM h.gd hq w).of_le h2)
    ((h.gd.cm _ hq).of_le h2) ((zc_CM (y, v)).of_le h2) b
  refine key.trans ?_
  rw [mul_comm (Matrix.det _) (Matrix.det _), ← det_mul]
  congr 2
  · exact congrArg (fun t : ℝ => ((g (Module.finrank ℂ F) t : ℝ) : ℂ)) (rho_Mf G0 (y, v))
  · ext1 i j
    exact zc_Mf (G0 y) ((0 : B), b i) ((0 : B), b j)

open scoped ComplexOrder in
theorem GG.fib_int (h : GG F G0 S) (g : ℕ → ℝ → ℝ) (hgs : ∀ k ≤ (Module.finrank ℂ F), ContDiff ℝ 1 (g k))
    (c : ℂ) {y : B} (hy : y ∈ S) (b : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F) :
    ∫ z : Fin (Module.finrank ℂ F) → ℂ, c * lform g (LA (Gf F G0)) (Gf F G0) zc (y, ∑ a, z a • b a)
      (fun k => ((0 : B), (if (finProdFinEquiv.symm k).2 = 0 then (1 : ℂ) else Complex.I) •
        b (finProdFinEquiv.symm k).1))
      = c * (-2 * Complex.I) ^ (Module.finrank ℂ F) *
      ((∫ z : Fin (Module.finrank ℂ F) → ℂ, g (Module.finrank ℂ F) (∑ i, ‖z i‖ ^ 2) : ℝ) : ℂ) := by
  have hpd := h.posdef hy b
  have key := cov _ (factor _ hpd) hpd.det_pos.ne' fun t => (g (Module.finrank ℂ F) t : ℂ) * (c * (-2 * Complex.I) ^ (Module.finrank ℂ F))
  have e1 : ∀ z : Fin (Module.finrank ℂ F) → ℂ,
      c * lform g (LA (Gf F G0)) (Gf F G0) zc (y, ∑ a, z a • b a)
        (fun k => ((0 : B), (if (finProdFinEquiv.symm k).2 = 0 then (1 : ℂ) else Complex.I) •
          b (finProdFinEquiv.symm k).1))
      = (g (Module.finrank ℂ F) (star z ⬝ᵥ (Matrix.of fun i j => Mf (G0 y) (b i) (b j)) *ᵥ z).re : ℂ)
        * (c * (-2 * Complex.I) ^ (Module.finrank ℂ F)) * (Matrix.of fun i j => Mf (G0 y) (b i) (b j)).det := by
    intro z
    rw [h.fib_val g hgs hy, ← Mf_quad]
    ring
  simp_rw [e1]
  rw [key, integral_mul_const, integral_complex_ofReal]
  ring

/-! ### Decay of the Gaussian form -/

theorem Tm.zc (hS : IsOpen S) (i : Fin (Module.finrank ℂ F)) (j : Unit) :
    Tm S (fun q : B × F => P.zc q i j) :=
  Tm.clm hS ((zL B i).restrictScalars ℝ)

theorem GG.tmLA (h : GG F G0 S) (v : B × F) (i j : Fin (Module.finrank ℂ F)) :
    Tm S (fun q : B × F => LA (Gf F G0) q v i j) := by
  refine Tm.base h.op (fun q hq => (LA_CM h.gd hq v i j).contDiffWithinAt) fun q => ?_
  rw [LA_conn, LA_conn]

theorem GG.tmG (h : GG F G0 S) (i j : Fin (Module.finrank ℂ F)) :
    Tm S (fun q : B × F => Gf F G0 q i j) :=
  Tm.base h.op (fun q hq => (h.gd.cm q hq i j).contDiffWithinAt) fun _ => rfl

theorem GG.tmcv (h : GG F G0 S) (v w : B × F) (i j : Fin (Module.finrank ℂ F)) :
    Tm S (fun q : B × F => cv (LA (Gf F G0)) q v w i j) := by
  refine Tm.base h.op (fun q hq => (cv_CM (k := ∞) (k' := ∞) (by simp) (fun v => LA_CM h.gd hq v)
    v w i j).contDiffWithinAt) fun q => ?_
  rw [cv_curv, cv_curv]

theorem GG.tmph (h : GG F G0 S) (v : B × F) (i : Fin (Module.finrank ℂ F)) (j : Unit) :
    Tm S (fun q : B × F => ph (LA (Gf F G0)) P.zc q v i j) := by
  have : (fun q : B × F => ph (LA (Gf F G0)) P.zc q v i j)
      = fun q => P.zc v i j + ∑ k, LA (Gf F G0) q v i k * P.zc q k j := rfl
  rw [this]
  exact Tm.add h.op (Tm.const h.op _) (Tm.sum h.op _ fun k _ =>
    Tm.mul h.op (h.tmLA v i k) (Tm.zc h.op k j))

theorem GG.tmps (h : GG F G0 S) (v : B × F) (i : Unit) (j : Fin (Module.finrank ℂ F)) :
    Tm S (fun q : B × F => ps (LA (Gf F G0)) (Gf F G0) P.zc q v i j) := by
  have : (fun q : B × F => ps (LA (Gf F G0)) (Gf F G0) P.zc q v i j)
      = fun q => ∑ k, conj (ph (LA (Gf F G0)) P.zc q v k i) * Gf F G0 q k j := rfl
  rw [this]
  exact Tm.sum h.op _ fun k _ => Tm.mul h.op (Tm.conj h.op (h.tmph v k i)) (h.tmG k j)

theorem GG.tmlent (h : GG F G0 S) (s : Prop) [Decidable s] (i j : Fin (Module.finrank ℂ F))
    (v w : B × F) : Tm S (fun q : B × F => lent (LA (Gf F G0)) (Gf F G0) P.zc s i j q v w) := by
  unfold lent
  by_cases hs : s
  · simp only [hs, if_true]
    have := Tm.add h.op (Tm.mul h.op (h.tmph v i ()) (h.tmps w () j))
      (Tm.mul h.op (Tm.const h.op (-1 : ℂ)) (Tm.mul h.op (h.tmph w i ()) (h.tmps v () j)))
    simpa only [neg_one_mul, ← sub_eq_add_neg] using this
  · simp only [hs, if_false]
    exact h.tmcv v w i j

theorem GG.tmrho (h : GG F G0 S) : Tm S (rho (Gf F G0) (P.zc : B × F → _)) := by
  have h1 : Tm S (fun q : B × F => ∑ j, (∑ i, conj (P.zc q i ()) * Gf F G0 q i j) * P.zc q j ()) :=
    Tm.sum h.op _ fun j _ => Tm.mul h.op (Tm.sum h.op _ fun i _ =>
      Tm.mul h.op (Tm.conj h.op (Tm.zc h.op i ())) (h.tmG i j)) (Tm.zc h.op j ())
  exact Tm.post h.op Complex.reCLM h1

theorem rho_smul (y : B) (s : ℝ) (v : F) :
    rho (Gf F G0) zc (y, (s : ℂ) • v) = s ^ 2 * rho (Gf F G0) zc (y, v) := by
  rw [rho_Mf, rho_Mf]
  simp only [LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_smul, smul_eq_mul,
    Complex.conj_ofReal, Complex.re_ofReal_mul]
  ring

/-- the squared norm is coercive, uniformly over compact subsets of the base -/
theorem GG.coercive (h : GG F G0 S) {N : Set B} (hN : N ⊆ S) (hNc : IsCompact N) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ N, ∀ v : F, c * ‖v‖ ^ 2 ≤ rho (Gf F G0) zc (y, v) := by
  have hpF : ProperSpace F := FiniteDimensional.proper ℂ F
  have hc : ContinuousOn (rho (Gf F G0) (zc : B × F → _)) (N ×ˢ Metric.sphere (0 : F) 1) :=
    h.tmrho.sm.continuousOn.mono (Set.prod_mono hN (Set.subset_univ _))
  have hp : ∀ q ∈ N ×ˢ Metric.sphere (0 : F) 1, 0 < rho (Gf F G0) zc q := by
    intro q hq
    rw [rho_Mf]
    refine h.pos q.1 (hN hq.1) q.2 fun h0 => ?_
    have h1 : ‖q.2‖ = 1 := by simpa using hq.2
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  obtain ⟨M, hM⟩ := (hNc.prod (isCompact_sphere (0 : F) 1)).bddAbove_image
    (hc.inv₀ fun q hq => (hp q hq).ne')
  have hM1 : (1 : ℝ) ≤ max M 1 := le_max_right _ _
  have hM0 : 0 < max M 1 := by linarith
  refine ⟨(max M 1)⁻¹, inv_pos.2 hM0, fun y hy v => ?_⟩
  by_cases hv : v = 0
  · subst hv
    rw [rho_Mf]; simp
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hs : ((‖v‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn.ne'
  set u := (((‖v‖)⁻¹ : ℝ) : ℂ) • v with hu
  have hmem : (y, u) ∈ N ×ˢ Metric.sphere (0 : F) 1 := by
    refine ⟨hy, ?_⟩
    rw [mem_sphere_zero_iff_norm, hu, norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ hn.ne']
  have h1 : (rho (Gf F G0) zc (y, u))⁻¹ ≤ max M 1 := (hM ⟨_, hmem, rfl⟩).trans (le_max_left _ _)
  have h2 := inv_le_of_inv_le₀ (hp _ hmem) h1
  have h3 : v = ((‖v‖ : ℝ) : ℂ) • u := by
    rw [hu, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hn.ne', Complex.ofReal_one, one_smul]
  conv_rhs => rw [h3]
  rw [rho_smul, mul_comm]
  gcongr

theorem GG.rdexp (h : GG F G0 S) : Rd S (fun q : B × F => Real.exp (-rho (Gf F G0) zc q)) := by
  refine Rd.exp h.op h.tmrho fun N hN hNc l => ?_
  obtain ⟨c, hc, hb⟩ := h.coercive hN hNc
  obtain ⟨C, hC, hb'⟩ := poly_exp l hc
  refine ⟨C, hC, fun y hy v => ?_⟩
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine le_trans ?_ (hb' ‖v‖ (norm_nonneg v))
  gcongr
  exact hb y hy v

/-- the Gaussian form, evaluated on fixed vectors, decays rapidly -/
theorem GG.rdform (h : GG F G0 S) (a : ℂ) (w : Fin ((Module.finrank ℂ F) * 2) → B × F) :
    Rd S (fun q : B × F => a * lform (fun _ t => Real.exp (-t)) (LA (Gf F G0)) (Gf F G0) zc q w) := by
  set Q : B × F → ℂ := fun q => ∑ τ : Equiv.Perm (Fin ((Module.finrank ℂ F) * 2)),
    ∑ S : Finset (Fin (Module.finrank ℂ F)), ∑ σ : Equiv.Perm (Fin (Module.finrank ℂ F)),
      (a * ((Equiv.Perm.sign τ : ℤ) : ℂ) * (S.card.factorial : ℂ)⁻¹ * ((Equiv.Perm.sign σ : ℤ) : ℂ)) *
      ∏ j, (1 / 2 : ℂ) * lent (LA (Gf F G0)) (Gf F G0) zc (j ∈ S) (σ j) j q
        ((w ∘ τ) (finProdFinEquiv (j, 0))) ((w ∘ τ) (finProdFinEquiv (j, 1))) with hQ
  have hQT : Tm S Q := by
    refine Tm.sum h.op _ fun τ _ => Tm.sum h.op _ fun T _ => Tm.sum h.op _ fun σ _ => ?_
    exact Tm.mul h.op (Tm.const h.op _) (Tm.prod h.op _ fun j _ =>
      Tm.mul h.op (Tm.const h.op _) (h.tmlent _ _ _ _ _))
  have key := Rd.bilin h.op (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ) h.rdexp hQT
  refine key.congr h.op fun q _ => ?_
  simp only [ContinuousLinearMap.lsmul_apply, hQ, lform, lker, Finset.smul_sum, Finset.mul_sum,
    Complex.real_smul]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun T _ =>
    Finset.sum_congr rfl fun σ _ => ?_
  have : (∏ j, lent (LA (Gf F G0)) (Gf F G0) zc (j ∈ T) (σ j) j q
        ((w ∘ τ) (finProdFinEquiv (j, 0))) ((w ∘ τ) (finProdFinEquiv (j, 1))) / 2)
      = ∏ j, (1 / 2 : ℂ) * lent (LA (Gf F G0)) (Gf F G0) zc (j ∈ T) (σ j) j q
        ((w ∘ τ) (finProdFinEquiv (j, 0))) ((w ∘ τ) (finProdFinEquiv (j, 1))) :=
    Finset.prod_congr rfl fun j _ => by ring
  rw [this]
  ring

variable [FiniteDimensional ℂ B]

/-- decay of alternating maps from decay of their coefficients -/
theorem rd_alt (hS : IsOpen S) {n : ℕ} {f : B × F → (B × F) [⋀^Fin n]→L[ℝ] ℂ}
    (h : ∀ w, Rd S (fun q => f q w)) : Rd S f := by
  have hfin : FiniteDimensional ℝ (B × F) := FiniteDimensional.complexToReal (B × F)
  set b := Module.finBasis ℝ (B × F)
  let ev : ((B × F) [⋀^Fin n]→L[ℝ] ℂ) →ₗ[ℝ] ((Fin n → Fin (Module.finrank ℝ (B × F))) → ℂ) :=
    { toFun := fun θ c => θ fun i => b (c i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : LinearMap.ker ev = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro θ θ' hh
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    exact Module.Basis.ext_alternating b fun c _ => congrFun hh c
  obtain ⟨L, hL⟩ := ev.exists_leftInverse_of_injective hinj
  have hf : f = fun q => ∑ c, LinearMap.toContinuousLinearMap
      (L ∘ₗ LinearMap.single ℝ (fun _ => ℂ) c) (f q fun i => b (c i)) := by
    funext q
    refine (LinearMap.congr_fun hL (f q)).symm.trans ?_
    change L (ev (f q)) = _
    have hs : ev (f q) = ∑ c, LinearMap.single ℝ (fun _ => ℂ) c (ev (f q) c) :=
      (Finset.univ_sum_single (ev (f q))).symm
    conv_lhs => rw [hs, map_sum]
    rfl
  rw [hf]
  exact Rd.sum hS _ fun c _ => Rd.post hS _ (h _)

theorem GG.rapid (h : GG F G0 S) (a : ℂ)
    {Om : B × F → (B × F) [⋀^Fin ((Module.finrank ℂ F) * 2)]→L[ℝ] ℂ}
    (hOm : ∀ q ∈ S ×ˢ (Set.univ : Set F), ∀ w, Om q w
      = a * lform (fun _ t => Real.exp (-t)) (LA (Gf F G0)) (Gf F G0) zc q w) :
    RapidlyDecreasingOn Om S :=
  (rd_alt h.op fun w => (h.rdform a w).congr h.op fun q hq => hOm q hq w).rapid

end gramlocal
end P
end

section
namespace P

/-! ### Manifolds: rapid decay, no zeros, and the support criterion -/
section mfd
open Matrix OMA.S_mo_244249 MeasureTheory

theorem exp_smooth (k : ℕ∞ω) : ContDiff ℝ k (fun t : ℝ => Real.exp (-t)) :=
  Real.contDiff_exp.comp contDiff_neg

theorem exp_deriv (t : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
  have := (hasDerivAt_neg t).exp
  rwa [mul_neg_one] at this

theorem ipi_ne (r : ℕ) : (Complex.I / (2 * Real.pi)) ^ r * (-2 * Complex.I) ^ r ≠ 0 := by
  have h := const_eq r
  intro h0
  rw [h0, zero_mul] at h
  exact zero_ne_one h

theorem nontriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (h : Module.finrank ℂ F ≠ 0) : NoncompactSpace F := by
  have : Nontrivial F := Module.nontrivial_of_finrank_pos (R := ℂ) (Nat.pos_of_ne_zero h)
  exact NormedSpace.noncompactSpace ℂ F

variable {F W : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [AddCommGroup W] [Module ℂ W]

/-- pullback of a sesquilinear form by a linear map -/
def pullS (s : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (L : F →ₗ[ℂ] W) : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun v w => s (L v) (L w))
    (fun a b c => by simp) (fun a b c => by simp) (fun a b c => by simp) (fun a b c => by simp)

theorem pullS_apply (s : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (L : F →ₗ[ℂ] W) (v w : F) :
    pullS s L v w = s (L v) (L w) := rfl

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {X : Type*} [TopologicalSpace X] [ChartedSpace B X] [IsManifold 𝓘(ℂ, B) ω X]
  {EB : X → Type*} [TopologicalSpace (TotalSpace F EB)]
  [∀ x, AddCommGroup (EB x)] [∀ x, Module ℂ (EB x)] [∀ x, TopologicalSpace (EB x)]
  [FiberBundle F EB] [VectorBundle ℂ F EB] [ContMDiffVectorBundle ω F EB 𝓘(ℂ, B)]
  [FiniteDimensional ℂ F]

theorem Gt_GG (h : HermitianMetric B F EB) (t : Trivialization F (π F EB))
    [MemTrivializationAtlas t] {c : OpenPartialHomeomorph X B} (hc : c ∈ atlas B X) :
    GG F (fun y => Gt h t c (y, 0)) {y | y ∈ c.target ∧ c.symm y ∈ t.baseSet} := by
  have hG := Gt_good h t hc
  refine ⟨c.isOpen_inter_preimage_symm t.open_baseSet, fun i j y hy => ?_, fun y hy => ?_,
    fun y hy v hv => ?_⟩
  · have hm : ((y, 0) : B × F) ∈ Ut t c := hy
    have h1 : ContDiffAt ℝ ∞ (fun y : B => ((y, 0) : B × F)) y := contDiffAt_id.prodMk contDiffAt_const
    exact (ContDiffAt.comp (g := fun q : B × F => Gt h t c q i j) y (hG.cm _ hm i j) h1).contDiffWithinAt
  · exact hG.herm (y, 0) hy
  · have h1 : Gt h t c (y, 0) = Matrix.of fun i j => pullS (h.toFun (c.symm y))
        (t.symmₗ ℂ (c.symm y)) (Module.finBasis ℂ F i) (Module.finBasis ℂ F j) := by
      ext i j
      simp only [of_apply, pullS_apply, Trivialization.coe_symmₗ (hb := hy.2)]
      rfl
    change 0 < (Mf (Gt h t c (y, 0)) v v).re
    rw [h1, Mf_of, pullS_apply]
    refine h.pos _ _ fun h0 => hv ?_
    have h2 := t.apply_mk_symm hy.2 v
    have h3 := t.apply_mk_symm hy.2 (0 : F)
    rw [← Trivialization.coe_symmₗ (R := ℂ) (hb := hy.2), h0] at h2
    rw [← Trivialization.coe_symmₗ (R := ℂ) (hb := hy.2), map_zero, h2] at h3
    exact (Prod.ext_iff.1 h3).2

variable [FiniteDimensional ℂ B]

theorem mfd_rapid (h : HermitianMetric B F EB) (a : ℂ)
    (Θ : Form (J B F) (TotalSpace F EB) ((Module.finrank ℂ F) * 2))
    (hΘ : ∀ p w, Θ p w = a * gval (fun _ t => Real.exp (-t)) h p w) : Θ.IsRapidlyDecreasing := by
  obtain ⟨Θ0, hΘ0'⟩ := exists_form (fun _ t => Real.exp (-t)) h 1
  have hΘ0 : ∀ p w, Θ0 p w = gval (fun _ t => Real.exp (-t)) h p w := fun p w => by
    rw [hΘ0', one_mul]
  intro e he
  obtain ⟨t, ht, c, hc, rfl⟩ := atlas_total he
  have key : RapidlyDecreasingOn (Θ.inChart (t.toOpenPartialHomeomorph ≫ₕ
      c.prod (OpenPartialHomeomorph.refl F))) {y | y ∈ c.target ∧ c.symm y ∈ t.baseSet} := by
    refine (Gt_GG h t hc).rapid a fun q hq w => ?_
    change _ = a * lform (fun _ t => Real.exp (-t)) (LA (Gt h t c)) (Gt h t c) zc q w
    rw [← inChart_eq _ (fun k _ => exp_smooth 1) h Θ0 hΘ0 t hc he hq.1 w]
    refine (hΘ _ _).trans ?_
    exact congrArg (fun t => a * t) (hΘ0 _ _).symm
  intro N hN
  refine key N fun y hy => ?_
  have hy0 := hN hy 0
  rw [OpenPartialHomeomorph.extend_target] at hy0
  have hy1 := hy0.1
  simp only [Set.mem_preimage, OpenPartialHomeomorph.trans_target,
    OpenPartialHomeomorph.prod_target, OpenPartialHomeomorph.refl_target] at hy1
  exact ⟨hy1.1.1, t.mem_target.1 hy1.2⟩

open scoped ComplexOrder in
omit [IsManifold 𝓘(ℂ, B) ω X] [FiniteDimensional ℂ B] in
theorem mfd_ne [IsManifold 𝓘(ℂ, B) ω X] (h : HermitianMetric B F EB)
    (Θ : Form (J B F) (TotalSpace F EB) ((Module.finrank ℂ F) * 2))
    (hΘ : ∀ p w, Θ p w = (Complex.I / (2 * Real.pi)) ^ (Module.finrank ℂ F) *
      gval (fun _ t => Real.exp (-t)) h p w) (p : TotalSpace F EB) : Θ p ≠ 0 := by
  obtain ⟨x, v⟩ := p
  intro h0
  set b : Module.Basis (Fin (Module.finrank ℂ F)) ℂ (EB x) := (Module.finBasis ℂ F).map
    ((trivializationAt F EB x).linearEquivAt ℂ x (mem_baseSet_trivializationAt F EB x)).symm
  have h1 := fibre_val (fun _ t => Real.exp (-t)) (fun k _ => exp_smooth 1) h x b v
  have h2 := (hΘ ⟨x, v⟩ _).trans (congrArg (fun t => (Complex.I / (2 * Real.pi)) ^
    (Module.finrank ℂ F) * t) h1)
  rw [h0] at h2
  have h3 := (gram_pos h x b).det_pos.ne'
  have h4 : (Real.exp (-(h.toFun x v v).re) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  refine mul_ne_zero (mul_ne_zero (ipi_ne (Module.finrank ℂ F)) h4) h3 ?_
  refine Eq.trans ?_ h2.symm
  ring

/-- Manifolds, everything that is proved: pure Thom forms with compact vertical support, existence
of metrics, and for EVERY metric all properties of the Mathai-Quillen form. This is stronger than
the first half of `main`. -/
theorem mfd_final [T2Space X] [SigmaCompactSpace X] :
    (∃ Θ : Form (J B F) (TotalSpace F EB) ((Module.finrank ℂ F) * 2),
      Θ.IsThom ∧ Θ.IsOfType (Module.finrank ℂ F) (Module.finrank ℂ F)) ∧
    Nonempty (HermitianMetric B F EB) ∧
    ∀ h : HermitianMetric B F EB, ∃ Θ : Form (J B F) (TotalSpace F EB) ((Module.finrank ℂ F) * 2),
        (∀ p w, Θ p w = mathaiQuillen h p w) ∧ Θ.IsNormalizedClosed ∧
        Θ.IsOfType (Module.finrank ℂ F) (Module.finrank ℂ F) ∧
        Θ.IsRapidlyDecreasing ∧ (∀ p, Θ p ≠ 0) ∧
        (Θ.IsThom ↔ Module.finrank ℂ F = 0 ∨ IsEmpty X) := by
  refine ⟨?_, metric_exists, ?_⟩
  · obtain ⟨g, h1, h2, h4, hint⟩ := compact_profile (Module.finrank ℂ F)
    obtain ⟨h⟩ := metric_exists (B := B) (F := F) (EB := EB)
    obtain ⟨Θ, hΘ⟩ := exists_form g h ((Complex.I / (2 * Real.pi)) ^ (Module.finrank ℂ F))
    obtain ⟨n, t⟩ := normalized g h1 h4 hint h Θ hΘ
    refine ⟨Θ, ⟨n, fun K hK => ?_⟩, t⟩
    obtain ⟨L, hL, hL'⟩ := compact_support h K hK
    refine ⟨L, hL, fun p hp hpL => ?_⟩
    ext w
    refine (hΘ p w).trans ?_
    rw [gval_zero g h2 h p (hL' p hp hpL) w, mul_zero]
    rfl
  · intro h
    obtain ⟨Θ, hΘ⟩ := exists_form (fun _ t => Real.exp (-t)) h ((Complex.I / (2 * Real.pi)) ^ (Module.finrank ℂ F))
    obtain ⟨n, t⟩ := normalized _ (fun k _ => exp_smooth ∞) (fun k _ t => exp_deriv t)
      (gauss_int _) h Θ hΘ
    have hne := mfd_ne h Θ hΘ
    refine ⟨Θ, fun p w => (hΘ p w).trans (mq_eq h p w).symm, n, t, mfd_rapid h _ Θ hΘ, hne, ?_, ?_⟩
    · intro hT
      by_contra hcon
      push_neg at hcon
      obtain ⟨hm, hX⟩ := hcon
      obtain ⟨x⟩ : Nonempty X := by simpa using hX
      obtain ⟨L, hL, hL'⟩ := hT.support {x} isCompact_singleton
      set T := trivializationAt F EB x
      have hx : x ∈ T.baseSet := mem_baseSet_trivializationAt F EB x
      have hsub : (π F EB) ⁻¹' {x} ⊆ L := fun p hp => by
        by_contra hpL
        exact hne p (hL' p hp hpL)
      have hcl : IsClosed ((π F EB) ⁻¹' {x}) :=
        isClosed_singleton.preimage (FiberBundle.continuous_proj F EB)
      have hcomp : IsCompact ((π F EB) ⁻¹' {x}) := hL.of_isClosed_subset hcl hsub
      have hcont : ContinuousOn (fun p => (T p).2) ((π F EB) ⁻¹' {x}) := by
        refine continuous_snd.comp_continuousOn (T.continuousOn.mono fun p hp => ?_)
        rw [T.mem_source]
        have : p.proj = x := hp
        rw [this]; exact hx
      have him := hcomp.image_of_continuousOn hcont
      have hun : (fun p => (T p).2) '' ((π F EB) ⁻¹' {x}) = Set.univ := by
        refine Set.eq_univ_of_forall fun v => ⟨⟨x, T.symm x v⟩, rfl, ?_⟩
        change (T ⟨x, T.symm x v⟩).2 = v
        rw [T.apply_mk_symm hx]
      rw [hun] at him
      exact (nontriv hm).noncompact_univ him
    · intro hcase
      refine ⟨n, fun K hK => ?_⟩
      rcases hcase with hm | hX
      · obtain ⟨L, hL, hL'⟩ := compact_support h K hK
        refine ⟨L, hL, fun p hp hpL => ?_⟩
        exfalso
        have h1 := hL' p hp hpL
        have hF : Subsingleton F := Module.finrank_zero_iff.1 hm
        have h2 : p.2 = 0 := by
          apply ((trivializationAt F EB p.proj).linearEquivAt ℂ p.proj
            (mem_baseSet_trivializationAt F EB p.proj)).injective
          exact Subsingleton.elim _ _
        rw [h2] at h1
        simp at h1
        linarith
      · exact ⟨∅, isCompact_empty, fun p _ _ => (hX.false p.proj).elim⟩

end mfd
end P
end

section
namespace P

/-! ### Orbifolds: the form of a given invariant metric -/
section orb
open Matrix OMA.S_mo_244249 MeasureTheory

variable {ι : Type*} {Γ : ι → Type*} [∀ i, Group (Γ i)] [∀ i, Finite (Γ i)]

section atlasfacts
variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace Y]
  (O : OrbifoldAtlas Γ V Y)

theorem tr_smooth {i j : ι} {ψ : OpenPartialHomeomorph V V} (hψ : ψ ∈ O.trans i j) {x : V}
    (hx : x ∈ ψ.source) : ContDiffAt ℂ ω ψ x :=
  (O.trans_holomorphic i j ψ hψ).1.contDiffAt (ψ.open_source.mem_nhds hx)

theorem act_smooth (i : ι) (γ : Γ i) {x : V} (hx : x ∈ O.dom i) : ContDiffAt ℂ ω (O.act i γ) x :=
  tr_smooth O (O.act_mem i γ) (by rwa [O.act_source])

theorem act_dom (i : ι) (γ : Γ i) {x : V} (hx : x ∈ O.dom i) : O.act i γ x ∈ O.dom i := by
  have := (O.act i γ).map_source (x := x) (by rwa [O.act_source])
  rwa [O.act_target] at this

theorem act_chart (i : ι) (γ : Γ i) {x : V} (hx : x ∈ O.dom i) :
    O.chart i (O.act i γ x) = O.chart i x :=
  ((O.chart_eq_iff i x hx _ (act_dom O i γ hx)).2 ⟨γ, rfl⟩).symm

theorem isOpen_img (i : ι) : IsOpen (O.chart i '' O.dom i) :=
  O.isOpen_image i _ subset_rfl (O.isOpen_dom i)

theorem cpt_nhd [FiniteDimensional ℂ V] (y : Y) : ∃ (a : ι) (N : Set V), N ⊆ O.dom a ∧ IsCompact N ∧
    O.chart a '' N ∈ nhds y := by
  have hp : ProperSpace V := FiniteDimensional.proper ℂ V
  obtain ⟨a, x, hx, rfl⟩ := O.cover y
  obtain ⟨N, hN1, hN2, hN3⟩ := local_compact_nhds ((O.isOpen_dom a).mem_nhds hx)
  refine ⟨a, N, hN2, hN3, ?_⟩
  exact Filter.mem_of_superset ((O.isOpen_image a (interior N) (interior_subset.trans hN2)
    isOpen_interior).mem_nhds ⟨x, mem_interior_iff_mem_nhds.2 hN1, rfl⟩)
    (Set.image_mono interior_subset)

end atlasfacts

variable {B F X T : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace X] [TopologicalSpace T]
  {O : OrbifoldAtlas Γ B X} (Eb : OrbiBundleAtlas O F T)

theorem mem_tot {i : ι} {p : B × F} : p ∈ Eb.total.dom i ↔ p.1 ∈ O.dom i := by
  rw [Eb.dom_eq]; simp

theorem proj_cont : Continuous Eb.proj := by
  refine continuous_def.2 fun W hW => ?_
  have : Eb.proj ⁻¹' W = ⋃ i, Eb.total.chart i ''
      (Eb.total.dom i ∩ (fun p : B × F => O.chart i p.1) ⁻¹' W) := by
    ext e
    simp only [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · intro he
      obtain ⟨i, p, hp, rfl⟩ := Eb.total.cover e
      refine ⟨i, p, ⟨hp, ?_⟩, rfl⟩
      rw [Eb.proj_chart i p hp] at he; exact he
    · rintro ⟨i, p, ⟨hp, hpW⟩, rfl⟩
      rw [Eb.proj_chart i p hp]; exact hpW
  rw [this]
  refine isOpen_iUnion fun i => Eb.total.isOpen_image i _ Set.inter_subset_left ?_
  have hc : ContinuousOn (fun p : B × F => O.chart i p.1) (Eb.total.dom i) :=
    (O.continuousOn_chart i).comp continuousOn_fst fun p hp => (mem_tot Eb).1 hp
  exact hc.isOpen_inter_preimage (Eb.total.isOpen_dom i) hW

/-- points of the bundle over a point of another chart -/
theorem lift_pt {i a : ι} {p : B × F} (hp : p ∈ Eb.total.dom i) {u : B} (hu : u ∈ O.dom a)
    (h : O.chart a u = O.chart i p.1) : ∃ v : F, Eb.total.chart a (u, v) = Eb.total.chart i p := by
  obtain ⟨p', hp', he⟩ := Eb.full a (Eb.total.chart i p)
    ⟨u, hu, by rw [Eb.proj_chart i p hp, h]⟩
  have h1 : O.chart a p'.1 = O.chart a u := by
    rw [h, ← Eb.proj_chart i p hp, ← he, Eb.proj_chart a p' hp']
  obtain ⟨γ, hγ⟩ := (O.chart_eq_iff a _ ((mem_tot Eb).1 hp') u hu).1 h1
  obtain ⟨-, g, hg⟩ := Eb.act_lift a γ
  have h2 := hg p'.1 (by rw [O.act_source]; exact (mem_tot Eb).1 hp') p'.2
  refine ⟨g p'.1 p'.2, ?_⟩
  rw [← hγ, ← h2, act_chart Eb.total a γ hp', he]

variable {Eb} (h : OrbiBundleAtlas.HermitianMetric Eb)

/-- the squared norm is a function on the total space of the orbifold bundle -/
theorem orb_rho {i j : ι} {p p' : B × F} (hp : p ∈ Eb.total.dom i) (hp' : p' ∈ Eb.total.dom j)
    (he : Eb.total.chart i p = Eb.total.chart j p') :
    h.toFun j p'.1 p'.2 p'.2 = h.toFun i p.1 p.2 p.2 := by
  obtain ⟨Ψ, hΨ, hs, rfl⟩ := Eb.total.exists_trans i j p hp p' hp' he
  exact h.compat i j Ψ hΨ p.1 p.2 p.2 hs

variable [FiniteDimensional ℂ F]

theorem Mf_gram (i : ι) (y : B) : Mf (h.gram i y) = h.toFun i y := Mf_of (h.toFun i y)

theorem orb_GG (i : ι) : GG F (h.gram i) (O.dom i) := by
  refine ⟨O.isOpen_dom i, fun a b => h.smooth i _ _, fun y hy => ?_, fun y hy v hv => ?_⟩
  · ext a b; exact h.symm i y hy _ _
  · rw [Mf_gram]; exact h.pos i y hy v hv

/-- matrix of the linear part of a transition map -/
def TM (Ψ : OpenPartialHomeomorph (B × F) (B × F)) (q : B × F) :
    Matrix (Fin (Module.finrank ℂ F)) (Fin (Module.finrank ℂ F)) ℂ :=
  Matrix.of fun k l => (Module.finBasis ℂ F).repr (Ψ (q.1, Module.finBasis ℂ F l)).2 k

theorem orb_gauge {i j : ι} {Ψ : OpenPartialHomeomorph (B × F) (B × F)}
    (hΨ : Ψ ∈ Eb.total.trans i j) {q : B × F} (hq : q ∈ Ψ.source)
    (g : ℕ → ℝ → ℝ) (hgs : ∀ k ≤ (Module.finrank ℂ F), ContDiff ℝ 1 (g k))
    (w : Fin ((Module.finrank ℂ F) * 2) → B × F) :
    lform g (LA (Gf F (h.gram i))) (Gf F (h.gram i)) zc q w
      = lform g (LA (Gf F (h.gram j))) (Gf F (h.gram j)) zc (Ψ q) (fun k => fderiv ℝ Ψ q (w k)) := by
  obtain ⟨ψ, hψ, hsrc, g0, hg0⟩ := Eb.trans_lift i j Ψ hΨ
  have hsub := Eb.total.trans_subset i j Ψ hΨ
  have hs : ∀ q ∈ Ψ.source, ∀ v : F, (q.1, v) ∈ Ψ.source := by
    intro q hq v
    rw [hsrc] at hq ⊢
    exact ⟨hq.1, trivial⟩
  have hΨv : ∀ q ∈ Ψ.source, ∀ v : F, Ψ (q.1, v) = (ψ q.1, g0 q.1 v) := by
    intro q hq v
    rw [hsrc] at hq
    exact hg0 q.1 hq.1 v
  have hG := (orb_GG h i).gd
  have hG1 : Gd (Gf F (h.gram i)) Ψ.source := by
    have hs' : ∀ q ∈ Ψ.source, q ∈ O.dom i ×ˢ (Set.univ : Set F) := fun q hq =>
      ⟨(mem_tot Eb).1 (hsub.1 hq), trivial⟩
    exact ⟨Ψ.open_source, fun q hq => hG.cm q (hs' q hq), fun q hq => hG.herm q (hs' q hq),
      fun q hq => hG.unit q (hs' q hq)⟩
  have hMs : ∀ q ∈ Ψ.source, ∀ k l, ContDiffAt ℂ ω (fun q => TM Ψ q k l) q := by
    intro q hq k l
    have h1 : ContDiffAt ℂ ω (fun q : B × F => (q.1, Module.finBasis ℂ F l)) q :=
      contDiffAt_fst.prodMk contDiffAt_const
    have h2 := (tr_smooth Eb.total hΨ (hs q hq (Module.finBasis ℂ F l))).comp q h1
    exact (LinearMap.toContinuousLinearMap ((Module.finBasis ℂ F).coord k)).contDiff.contDiffAt.comp q
      (contDiffAt_snd.comp q h2)
  refine lform_gauge (Φ := Ψ) (M := TM Ψ) hG1 (orb_GG h j).gd ?_ ?_ ?_ ?_ ?_ ?_ hq
    zc_CM zc_dM zc_CM zc_dM ?_ g hgs w
  · exact fun q hq => ⟨(mem_tot Eb).1 (hsub.2 (Ψ.map_source hq)), trivial⟩
  · exact fun q hq => ((tr_smooth Eb.total hΨ hq).restrict_scalars ℝ).of_le le_top
  · exact fun q hq v => cI ((tr_smooth Eb.total hΨ hq).differentiableAt (by simp)) v
  · exact fun q hq k l => ((hMs q hq k l).restrict_scalars ℝ).of_le le_top
  · intro q hq v
    ext k l
    exact cI ((hMs q hq k l).differentiableAt (by simp)) v
  · intro q hq
    ext a b
    have h1 := h.compat i j Ψ hΨ q.1 (Module.finBasis ℂ F a) (Module.finBasis ℂ F b) (hs q hq _)
    have h2 : (Ψ (q.1, Module.finBasis ℂ F a)).1 = (Ψ q).1 := by
      rw [hΨv q hq]; exact (congrArg Prod.fst (hΨv q hq q.2)).symm
    rw [h2, ← Mf_gram] at h1
    refine h1.symm.trans ?_
    exact (zc_Mf (h.gram j (Ψ q).1) (Ψ (q.1, Module.finBasis ℂ F a))
      (Ψ (q.1, Module.finBasis ℂ F b))).symm
  · intro q hq
    ext k u
    have h1 : (Ψ q).2 = g0 q.1 q.2 := congrArg Prod.snd (hΨv q hq q.2)
    simp only [zc, mul_apply, of_apply, TM, hΨv q hq, h1]
    conv_lhs => rw [← (Module.finBasis ℂ F).sum_repr q.2, map_sum, map_sum, Finsupp.finset_sum_apply]
    exact Finset.sum_congr rfl fun l _ => by simp [mul_comm]

theorem orb_form [FiniteDimensional ℂ B] (g : ℕ → ℝ → ℝ)
    (hgs : ∀ k ≤ (Module.finrank ℂ F), ContDiff ℝ 1 (g k)) (a : ℂ) :
    ∃ Θ : Eb.total.Form ((Module.finrank ℂ F) * 2), ∀ i, ∀ p ∈ Eb.total.dom i, ∀ w,
      Θ.toFun i p w = a * lform g (LA (Gf F (h.gram i))) (Gf F (h.gram i)) zc p w := by
  classical
  have : ∀ i (p : B × F), ∃ θ : (B × F) [⋀^Fin ((Module.finrank ℂ F) * 2)]→L[ℝ] ℂ,
      p ∈ Eb.total.dom i → ∀ w, θ w = lform g (LA (Gf F (h.gram i))) (Gf F (h.gram i)) zc p w := by
    intro i p
    by_cases hp : p ∈ Eb.total.dom i
    · obtain ⟨θ, hθ⟩ := alt_exists (orb_GG h i).gd (p := p) ⟨(mem_tot Eb).1 hp, trivial⟩
        zc_add zc_smul g
      exact ⟨θ, fun _ => hθ⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose θ hθ using this
  refine ⟨⟨fun i p => a • θ i p, fun i j Ψ hΨ q hq => ?_⟩, fun i p hp w => ?_⟩
  · have hsub := Eb.total.trans_subset i j Ψ hΨ
    have hd : (fderiv ℂ Ψ q).restrictScalars ℝ = fderiv ℝ Ψ q :=
      (((tr_smooth Eb.total hΨ hq).differentiableAt (by simp)).fderiv_restrictScalars ℝ).symm
    ext w
    rw [hd]
    have e1 := hθ j (Ψ q) (hsub.2 (Ψ.map_source hq)) (fun k => fderiv ℝ Ψ q (w k))
    have e2 := hθ i q (hsub.1 hq) w
    have e3 := orb_gauge h hΨ hq g hgs w
    have e4 := e1.trans (e3.symm.trans e2.symm)
    have e5 : ∀ (θ' : (B × F) [⋀^Fin ((Module.finrank ℂ F) * 2)]→L[ℝ] ℂ) (u), (a • θ') u = a * θ' u :=
      fun _ _ => rfl
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    refine (e5 _ _).trans (Eq.trans ?_ (e5 _ _).symm)
    exact congrArg (fun t => a * t) e4
  · exact congrArg (fun t => a * t) (hθ i p hp w)

theorem orb_normalized [FiniteDimensional ℂ B] (g : ℕ → ℝ → ℝ)
    (h1 : ∀ k ≤ (Module.finrank ℂ F), ContDiff ℝ ∞ (g k))
    (h4 : ∀ k ≤ (Module.finrank ℂ F), ∀ t, HasDerivAt (g k) (-g (k + 1) t) t)
    (hint : ∫ z : Fin (Module.finrank ℂ F) → ℂ, g (Module.finrank ℂ F) (∑ i, ‖z i‖ ^ 2)
      = Real.pi ^ (Module.finrank ℂ F))
    (Θ : Eb.total.Form ((Module.finrank ℂ F) * 2))
    (hΘ : ∀ i, ∀ p ∈ Eb.total.dom i, ∀ w, Θ.toFun i p w = (Complex.I / (2 * Real.pi)) ^
      (Module.finrank ℂ F) * lform g (LA (Gf F (h.gram i))) (Gf F (h.gram i)) zc p w) :
    OrbiBundleAtlas.IsNormalizedClosed Θ ∧ Θ.IsOfType (Module.finrank ℂ F) (Module.finrank ℂ F) := by
  have hgs : ∀ k ≤ (Module.finrank ℂ F), ContDiff ℝ 1 (g k) := fun k hk => (h1 k hk).of_le (by simp)
  have key : ∀ i, ∀ p ∈ Eb.total.dom i, ContDiffAt ℝ ∞ (Θ.toFun i) p ∧
      extDeriv (Θ.toFun i) p = 0 := fun i p hp =>
    local_main (orb_GG h i).gd zc_add zc_smul zc_CM zc_dM g h4 h1 _ _
      (fun q hq w => hΘ i q ((mem_tot Eb).2 hq.1) w) p ⟨(mem_tot Eb).1 hp, trivial⟩
  refine ⟨⟨fun i p hp => (key i p hp).1.contDiffWithinAt, fun i p hp => (key i p hp).2,
    fun i y hy b => ?_⟩, fun i p hp c w => ?_⟩
  · unfold OrbiBundleAtlas.fibreIntegral
    have := (orb_GG h i).fib_int g hgs ((Complex.I / (2 * Real.pi)) ^ (Module.finrank ℂ F)) hy b
    rw [hint, const_eq] at this
    refine Eq.trans ?_ this
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    exact hΘ i (y, ∑ a, z a • b a) ((mem_tot Eb).2 hy) _
  · rw [hΘ i p hp, hΘ i p hp, mul_left_comm]
    congr 1
    exact lform_type (orb_GG h i).gd ⟨(mem_tot Eb).1 hp, trivial⟩ zc_smul g w c

theorem orb_zero (g : ℕ → ℝ → ℝ) (h3 : ∀ k ≤ (Module.finrank ℂ F), ∀ t, 2 ≤ t → g k t = 0)
    {i : ι} {p : B × F} (hp : 2 ≤ (h.toFun i p.1 p.2 p.2).re)
    (w : Fin ((Module.finrank ℂ F) * 2) → B × F) :
    lform g (LA (Gf F (h.gram i))) (Gf F (h.gram i)) zc p w = 0 := by
  have hr : rho (Gf F (h.gram i)) zc p = (h.toFun i p.1 p.2 p.2).re := by
    rw [rho_Mf, Mf_gram]
  unfold lform
  refine Finset.sum_eq_zero fun τ _ => ?_
  unfold lker
  rw [Finset.sum_eq_zero, mul_zero]
  intro S _
  rw [hr, h3 _ (by simpa using S.card_le_univ) _ hp]
  simp

theorem orb_compact [FiniteDimensional ℂ B] (K : Set X) (hK : IsCompact K) :
    ∃ L : Set T, IsCompact L ∧ ∀ i, ∀ p ∈ Eb.total.dom i, O.chart i p.1 ∈ K →
      Eb.total.chart i p ∉ L → 2 ≤ (h.toFun i p.1 p.2 p.2).re := by
  have hpF : ProperSpace F := FiniteDimensional.proper ℂ F
  choose a N hN1 hN2 hN3 using cpt_nhd O
  have h1 : ∀ x, ∃ R : ℝ, ∀ y ∈ N x, ∀ v : F, R < ‖v‖ → 2 ≤ (h.toFun (a x) y v v).re := by
    intro x
    obtain ⟨c, hc, hb⟩ := (orb_GG h (a x)).coercive (hN1 x) (hN2 x)
    refine ⟨2 / c + 1, fun y hy v hv => ?_⟩
    have h2 := hb y hy v
    rw [rho_Mf, Mf_gram] at h2
    refine le_trans ?_ h2
    have h3 : 0 < 2 / c := by positivity
    have h4 : 2 / c ≤ ‖v‖ ^ 2 := by nlinarith
    calc (2 : ℝ) = c * (2 / c) := by field_simp
      _ ≤ _ := by gcongr
  choose R hR using h1
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun x => O.chart (a x) '' N x) fun x _ => hN3 x
  refine ⟨⋃ x ∈ t, Eb.total.chart (a x) '' (N x ×ˢ Metric.closedBall (0 : F) (R x)), ?_, ?_⟩
  · refine t.isCompact_biUnion fun x _ => ?_
    refine ((hN2 x).prod (isCompact_closedBall _ _)).image_of_continuousOn ?_
    exact (Eb.total.continuousOn_chart (a x)).mono fun p hp => (mem_tot Eb).2 (hN1 x hp.1)
  · intro i p hp hpK hpL
    obtain ⟨x, hx, u, hu, hux⟩ := Set.mem_iUnion₂.1 (ht hpK)
    obtain ⟨v, hv⟩ := lift_pt Eb hp (hN1 x hu) hux
    have h2 := orb_rho h hp ((mem_tot Eb).2 (hN1 x hu) : (u, v) ∈ Eb.total.dom (a x)) hv.symm
    rw [← h2]
    apply hR x u hu
    by_contra hle
    apply hpL
    refine Set.mem_iUnion₂.2 ⟨x, hx, (u, v), ⟨hu, ?_⟩, hv⟩
    rw [mem_closedBall_zero_iff]; exact not_lt.1 hle

open scoped ComplexOrder in
theorem orb_ne (Θ : Eb.total.Form ((Module.finrank ℂ F) * 2))
    (hΘ : ∀ i, ∀ p ∈ Eb.total.dom i, ∀ w, Θ.toFun i p w = (Complex.I / (2 * Real.pi)) ^
      (Module.finrank ℂ F) * lform (fun _ t => Real.exp (-t)) (LA (Gf F (h.gram i)))
        (Gf F (h.gram i)) zc p w) (i : ι) (p : B × F) (hp : p ∈ Eb.total.dom i) :
    Θ.toFun i p ≠ 0 := by
  obtain ⟨y, v⟩ := p
  intro h0
  have hy : y ∈ O.dom i := (mem_tot Eb).1 hp
  have h1 := (orb_GG h i).fib_val (fun _ t => Real.exp (-t)) (fun k _ => exp_smooth 1) hy v
    (Module.finBasis ℂ F)
  have h2 := (hΘ i (y, v) hp _).trans (congrArg (fun t => (Complex.I / (2 * Real.pi)) ^
    (Module.finrank ℂ F) * t) h1)
  rw [h0] at h2
  have h3 := ((orb_GG h i).posdef hy (Module.finBasis ℂ F)).det_pos.ne'
  have h4 : (Real.exp (-(Mf (h.gram i y) v v).re) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  refine mul_ne_zero (mul_ne_zero (ipi_ne (Module.finrank ℂ F)) h4) h3 ?_
  refine Eq.trans ?_ h2.symm
  ring

include h in
theorem orb_noncompact [T1Space X] (hm : Module.finrank ℂ F ≠ 0) (x : X) (L : Set T)
    (hL : IsCompact L) : ∃ i, ∃ p ∈ Eb.total.dom i, O.chart i p.1 = x ∧ Eb.total.chart i p ∉ L := by
  obtain ⟨i, y, hy, rfl⟩ := O.cover x
  refine ⟨i, ?_⟩
  by_contra hcon
  push Not at hcon
  set f : B × F → ℝ := fun p => (h.toFun i p.1 p.2 p.2).re with hf
  have hfc : ContinuousOn f (Eb.total.dom i) := by
    rw [Eb.dom_eq]
    refine (orb_GG h i).tmrho.sm.continuousOn.congr fun q _ => ?_
    rw [rho_Mf, Mf_gram]
  set W : ℕ → Set T := fun n => Eb.total.chart i '' (Eb.total.dom i ∩ f ⁻¹' Set.Iio (n : ℝ)) ∪
    Eb.proj ⁻¹' {O.chart i y}ᶜ with hW
  have hWo : ∀ n, IsOpen (W n) := fun n =>
    (Eb.total.isOpen_image i _ Set.inter_subset_left
      (hfc.isOpen_inter_preimage (Eb.total.isOpen_dom i) isOpen_Iio)).union
      (isOpen_compl_singleton.preimage (proj_cont Eb))
  have hWm : Monotone W := by
    intro n m hnm
    refine Set.union_subset_union_left _ (Set.image_mono (Set.inter_subset_inter_right _ ?_))
    intro q hq
    have hq' : f q < n := hq
    exact lt_of_lt_of_le hq' (by exact_mod_cast hnm)
  have hcov : L ⊆ ⋃ n, W n := by
    intro e _
    by_cases he : Eb.proj e = O.chart i y
    · obtain ⟨p, hp, rfl⟩ := Eb.full i e ⟨y, hy, he.symm⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (f p)
      exact Set.mem_iUnion.2 ⟨n, Or.inl ⟨p, ⟨hp, hn⟩, rfl⟩⟩
    · exact Set.mem_iUnion.2 ⟨0, Or.inr he⟩
  obtain ⟨n, hn⟩ := hL.elim_directed_cover W hWo hcov (hWm.directed_le)
  have : Nontrivial F := Module.nontrivial_of_finrank_pos (R := ℂ) (Nat.pos_of_ne_zero hm)
  obtain ⟨v0, hv0⟩ := exists_ne (0 : F)
  have hpos : 0 < f (y, v0) := h.pos i y hy v0 hv0
  set s : ℝ := n / f (y, v0) + 1 with hs
  have hs1 : 1 ≤ s := by
    have : 0 ≤ (n : ℝ) / f (y, v0) := by positivity
    linarith
  have hfs : f (y, (s : ℂ) • v0) = s ^ 2 * f (y, v0) := by
    simp only [hf, LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_smul, smul_eq_mul,
      Complex.conj_ofReal, Complex.re_ofReal_mul]
    ring
  have hge : (n : ℝ) ≤ f (y, (s : ℂ) • v0) := by
    rw [hfs]
    have h1 : (n : ℝ) ≤ s * f (y, v0) := by
      rw [hs, add_mul, div_mul_cancel₀ _ hpos.ne']; linarith
    have h2 : s * f (y, v0) ≤ s ^ 2 * f (y, v0) := by
      gcongr; nlinarith
    linarith
  have hmem : ((y, (s : ℂ) • v0) : B × F) ∈ Eb.total.dom i := (mem_tot Eb).2 hy
  rcases hn (hcon _ hmem rfl) with ⟨p', ⟨hp', hlt⟩, he⟩ | hmem'
  · have h1 := orb_rho h hp' hmem he
    have h2 : f (y, (s : ℂ) • v0) = f p' := congrArg Complex.re h1
    have h3 : f p' < n := hlt
    linarith
  · exact hmem' (Eb.proj_chart i _ hmem)

end orb
end P
end

section
namespace P

/-! ### Orbifolds: existence of an invariant metric -/
section orbmetric
open Matrix OMA.S_mo_244249

section sesq
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- polarization -/
theorem sesq_ext (S S' : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ) (h : ∀ v, S v v = S' v v) : S = S' := by
  refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
  have h1 := h (v + w)
  have h2 := h (v + Complex.I • w)
  have hv := h v
  have hw := h w
  simp only [map_add, LinearMap.add_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_smul,
    smul_eq_mul, Complex.conj_I] at h1 h2
  have h3 : S v w + S w v = S' v w + S' w v := by linear_combination h1 - hv - hw
  have h4 : Complex.I * (S v w - S w v) = Complex.I * (S' v w - S' w v) := by
    linear_combination h2 - hv + Complex.I * Complex.I * hw
  have h5 := mul_left_cancel₀ Complex.I_ne_zero h4
  linear_combination (h3 + h5) / 2

variable [FiniteDimensional ℂ F]

theorem Mf_one_pos (v : F) (hv : v ≠ 0) : 0 < (Mf 1 v v).re := by
  have h1 : (Mf 1 v v).re = ∑ k, Complex.normSq ((Module.finBasis ℂ F).repr v k) := by
    rw [Mf_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k (fun j _ hj => by simp [Matrix.one_apply_ne' hj]) (by simp)]
    rw [Matrix.one_apply_eq, mul_one, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  rw [h1]
  have : ∃ k, (Module.finBasis ℂ F).repr v k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hv
    apply (Module.finBasis ℂ F).repr.injective
    ext k; simp [hcon k]
  obtain ⟨k, hk⟩ := this
  exact Finset.sum_pos' (fun k _ => Complex.normSq_nonneg _)
    ⟨k, Finset.mem_univ k, Complex.normSq_pos.2 hk⟩

theorem Mf_smooth {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (M : Matrix (Fin (Module.finrank ℂ F)) (Fin (Module.finrank ℂ F)) ℂ) {u u' : B → F} {y : B}
    (hu : ContDiffAt ℝ ∞ u y) (hu' : ContDiffAt ℝ ∞ u' y) :
    ContDiffAt ℝ ∞ (fun y => Mf M (u y) (u' y)) y := by
  have hc : ∀ {u : B → F} (_ : ContDiffAt ℝ ∞ u y) (k : Fin (Module.finrank ℂ F)),
      ContDiffAt ℝ ∞ (fun y => (Module.finBasis ℂ F).repr (u y) k) y := fun {u} hu k =>
    ((LinearMap.toContinuousLinearMap ((Module.finBasis ℂ F).coord k)).restrictScalars
      ℝ).contDiff.contDiffAt.comp y hu
  simp only [Mf_apply]
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ((contDiffAt_conj (hc hu i)).mul contDiffAt_const).mul (hc hu' j)

end sesq

variable {ι : Type*} {Γ : ι → Type*} [∀ i, Group (Γ i)] [∀ i, Fintype (Γ i)]
  {B F X T : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace X] [TopologicalSpace T]

section bump
variable (O : OrbifoldAtlas Γ B X)

/-- smooth nonnegative functions on the orbifold with compact support inside a chart -/
structure GB (f : X → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  cpt : ∃ (a : ι) (K : Set X), IsCompact K ∧ K ⊆ O.chart a '' O.dom a ∧ ∀ x, x ∉ K → f x = 0
  sm : ∀ i, ContDiffOn ℝ ∞ (fun u => f (O.chart i u)) (O.dom i)

theorem GB.isOpen {f : X → ℝ} (hf : GB O f) : IsOpen (Function.support f) := by
  have : Function.support f = ⋃ i, O.chart i ''
      (O.dom i ∩ (fun u => f (O.chart i u)) ⁻¹' {0}ᶜ) := by
    ext x
    simp only [Set.mem_iUnion, Function.mem_support]
    constructor
    · intro hx
      obtain ⟨i, u, hu, rfl⟩ := O.cover x
      exact ⟨i, u, ⟨hu, hx⟩, rfl⟩
    · rintro ⟨i, u, ⟨-, hu⟩, rfl⟩
      exact hu
  rw [this]
  exact isOpen_iUnion fun i => O.isOpen_image i _ Set.inter_subset_left
    ((hf.sm i).continuousOn.isOpen_inter_preimage (O.isOpen_dom i) isOpen_compl_singleton)

theorem bump_exists [T2Space X] [FiniteDimensional ℂ B] {x : X} {V : Set X} (hV : V ∈ nhds x) :
    ∃ f : X → ℝ, (GB O f ∧ f x ≠ 0) ∧ Function.support f ⊆ V := by
  classical
  obtain ⟨a, u0, hu0, rfl⟩ := O.cover x
  have hfB : FiniteDimensional ℝ B := FiniteDimensional.complexToReal B
  have hW : O.dom a ∩ O.chart a ⁻¹' interior V ∈ nhds u0 :=
    ((O.continuousOn_chart a).isOpen_inter_preimage (O.isOpen_dom a) isOpen_interior).mem_nhds
      ⟨hu0, mem_interior_iff_mem_nhds.2 hV⟩
  obtain ⟨b, hb1, hb2, hb3, hb4, hb5⟩ := exists_contDiff_tsupport_subset (n := ⊤) hW
  have hnn : ∀ t, 0 ≤ b t := fun t => (hb4 ⟨t, rfl⟩).1
  set bb : B → ℝ := fun u => ∑ γ, b (O.act a γ u) with hbb
  have hbinv : ∀ u ∈ O.dom a, ∀ u' ∈ O.dom a, O.chart a u = O.chart a u' → bb u = bb u' := by
    intro u hu u' hu' he
    obtain ⟨δ, rfl⟩ := (O.chart_eq_iff a u hu u' hu').1 he
    symm
    refine Fintype.sum_equiv (Equiv.mulRight δ) _ _ fun γ => ?_
    rw [Equiv.coe_mulRight, O.act_mul a γ δ u hu]
  set f : X → ℝ := fun x => if h : ∃ u ∈ O.dom a, O.chart a u = x then bb h.choose else 0 with hfdef
  have hf : ∀ u ∈ O.dom a, f (O.chart a u) = bb u := by
    intro u hu
    have h : ∃ u' ∈ O.dom a, O.chart a u' = O.chart a u := ⟨u, hu, rfl⟩
    simp only [hfdef, dif_pos h]
    exact hbinv _ h.choose_spec.1 _ hu h.choose_spec.2
  have hKd : tsupport b ⊆ O.dom a := hb1.trans Set.inter_subset_left
  have hKc : IsCompact (O.chart a '' tsupport b) :=
    hb2.isCompact.image_of_continuousOn ((O.continuousOn_chart a).mono hKd)
  have hK0 : ∀ x, x ∉ O.chart a '' tsupport b → f x = 0 := by
    intro x hx
    by_cases h : ∃ u ∈ O.dom a, O.chart a u = x
    · obtain ⟨u, hu, rfl⟩ := h
      rw [hf u hu]
      refine Finset.sum_eq_zero fun γ _ => ?_
      by_contra hne
      exact hx ⟨O.act a γ u, subset_tsupport _ hne, act_chart O a γ hu⟩
    · simp only [hfdef, dif_neg h]
  refine ⟨f, ⟨⟨?_, ⟨a, _, hKc, Set.image_mono hKd, hK0⟩, ?_⟩, ?_⟩, ?_⟩
  · intro x
    simp only [hfdef]
    split_ifs
    · exact Finset.sum_nonneg fun γ _ => hnn _
    · exact le_rfl
  · intro i u hu
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hxK : O.chart i u ∈ O.chart a '' tsupport b
    · obtain ⟨u', hu', he⟩ := hxK
      obtain ⟨ψ, hψ, hs, -⟩ := O.exists_trans i a u hu u' (hKd hu') he.symm
      have hsub := O.trans_subset i a ψ hψ
      have h1 : ContDiffAt ℝ ∞ (fun u => bb (ψ u)) u := by
        refine ContDiffAt.sum fun γ _ => ?_
        have h2 : ContDiffAt ℝ ∞ ψ u := ((tr_smooth O hψ hs).restrict_scalars ℝ).of_le le_top
        have h3 : ContDiffAt ℝ ∞ (O.act a γ) (ψ u) :=
          ((act_smooth O a γ (hsub.2 (ψ.map_source hs))).restrict_scalars ℝ).of_le le_top
        exact hb3.contDiffAt.comp u (h3.comp u h2)
      refine h1.congr_of_eventuallyEq
        (Filter.eventually_of_mem (ψ.open_source.mem_nhds hs) fun q hq => ?_)
      change f (O.chart i q) = bb (ψ q)
      rw [← O.trans_chart i a ψ hψ q hq, hf _ (hsub.2 (ψ.map_source hq))]
    · have h1 : ∀ᶠ q in nhds u, f (O.chart i q) = 0 :=
        (((O.continuousOn_chart i).continuousAt ((O.isOpen_dom i).mem_nhds hu)).eventually
          (hKc.isClosed.isOpen_compl.mem_nhds hxK)).mono fun q hq => hK0 _ hq
      exact contDiffAt_const.congr_of_eventuallyEq h1
  · rw [hf u0 hu0]
    have h1 : b (O.act a 1 u0) = 1 := by rw [O.act_one a u0 hu0, hb5]
    have h2 : b (O.act a 1 u0) ≤ bb u0 :=
      Finset.single_le_sum (f := fun γ => b (O.act a γ u0)) (fun γ _ => hnn _) (Finset.mem_univ 1)
    rw [h1] at h2
    exact (lt_of_lt_of_le one_pos h2).ne'
  · intro x hx
    have hxK : x ∈ O.chart a '' tsupport b := by
      by_contra hcon
      exact hx (hK0 x hcon)
    obtain ⟨u, hu, rfl⟩ := hxK
    exact interior_subset (hb1 hu).2

end bump

variable {O : OrbifoldAtlas Γ B X} (Eb : OrbiBundleAtlas O F T) [FiniteDimensional ℂ F]

/-- the averaged squared norm on the chart `a` -/
def nq (a : ι) (p : B × F) : ℂ :=
  ∑ γ : Γ a, Mf 1 (Eb.total.act a γ p).2 (Eb.total.act a γ p).2

theorem nq_act (a : ι) {p : B × F} (hp : p ∈ Eb.total.dom a) (δ : Γ a) :
    nq Eb a (Eb.total.act a δ p) = nq Eb a p := by
  unfold nq
  refine Fintype.sum_equiv (Equiv.mulRight δ) _ _ fun γ => ?_
  rw [Equiv.coe_mulRight, Eb.total.act_mul a γ δ p hp]

/-- `S` is the metric of the chart `a`, seen in the chart `i` at the point `y` -/
def IsD (i a : ι) (y : B) (S : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ) : Prop :=
  ∀ v, ∀ p ∈ Eb.total.dom a, Eb.total.chart a p = Eb.total.chart i (y, v) → S v v = nq Eb a p

theorem isD_unique {i a : ι} {y : B} (hy : y ∈ O.dom i)
    (hU : O.chart i y ∈ O.chart a '' O.dom a) {S S' : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ}
    (h : IsD Eb i a y S) (h' : IsD Eb i a y S') : S = S' := by
  refine sesq_ext S S' fun v => ?_
  obtain ⟨p, hp, he⟩ := Eb.full a (Eb.total.chart i (y, v))
    (by rw [Eb.proj_chart i (y, v) ((mem_tot Eb).2 hy)]; exact hU)
  rw [h v p hp he, h' v p hp he]

theorem local_sesq {i a : ι} {y0 : B} (hy0 : y0 ∈ O.dom i)
    (hU : O.chart i y0 ∈ O.chart a '' O.dom a) :
    ∃ W : Set B, IsOpen W ∧ y0 ∈ W ∧ W ⊆ O.dom i ∧
      (∀ y ∈ W, O.chart i y ∈ O.chart a '' O.dom a) ∧ ∃ Sy : B → F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ,
        (∀ y ∈ W, IsD Eb i a y (Sy y)) ∧ (∀ y v w, conj (Sy y v w) = Sy y w v) ∧
        (∀ y v, v ≠ 0 → 0 < (Sy y v v).re) ∧
        ∀ v w, ∀ y ∈ W, ContDiffAt ℝ ∞ (fun y => Sy y v w) y := by
  have hm0 : ((y0, 0) : B × F) ∈ Eb.total.dom i := (mem_tot Eb).2 hy0
  obtain ⟨p', hp', he⟩ := Eb.full a (Eb.total.chart i (y0, 0))
    (by rw [Eb.proj_chart i (y0, 0) hm0]; exact hU)
  obtain ⟨Ψ, hΨ, hs, -⟩ := Eb.total.exists_trans i a (y0, 0) hm0 p' hp' he.symm
  obtain ⟨ψ, hψ, hsrc, g, hg⟩ := Eb.trans_lift i a Ψ hΨ
  have hsub := O.trans_subset i a ψ hψ
  choose hsr g' hg' using fun γ => Eb.act_lift a γ
  set ℓ : Γ a → B → F →ₗ[ℂ] F := fun γ y =>
    ((g' γ (ψ y)).toLinearEquiv : F →ₗ[ℂ] F) ∘ₗ ((g y).toLinearEquiv : F →ₗ[ℂ] F) with hℓdef
  have hℓ : ∀ γ, ∀ y ∈ ψ.source, ∀ v,
      Eb.total.act a γ (Ψ (y, v)) = (O.act a γ (ψ y), ℓ γ y v) := by
    intro γ y hy v
    rw [hg y hy v, hg' γ (ψ y) (by rw [O.act_source]; exact hsub.2 (ψ.map_source hy)) _]
    rfl
  have hsrc' : ∀ y ∈ ψ.source, ∀ v : F, (y, v) ∈ Ψ.source := by
    intro y hy v; rw [hsrc]; exact ⟨hy, trivial⟩
  have hsub' := Eb.total.trans_subset i a Ψ hΨ
  refine ⟨ψ.source, ψ.open_source, ?_, hsub.1,
    fun y hy => ⟨ψ y, hsub.2 (ψ.map_source hy), O.trans_chart i a ψ hψ y hy⟩,
    fun y => ∑ γ, pullS (Mf 1) (ℓ γ y), ?_, ?_, ?_, ?_⟩
  · rw [hsrc] at hs; exact hs.1
  · intro y hy v p hp hpe
    have hd := Eb.total.trans_chart i a Ψ hΨ (y, v) (hsrc' y hy v)
    have hmem := hsub'.2 (Ψ.map_source (hsrc' y hy v))
    obtain ⟨δ, hδ⟩ := (Eb.total.chart_eq_iff a p hp _ hmem).1 (hpe.trans hd.symm)
    rw [← nq_act Eb a hp δ, hδ]
    unfold nq
    simp only [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [hℓ γ y hy v]
    rfl
  · intro y v w
    simp only [LinearMap.sum_apply, map_sum, pullS_apply]
    exact Finset.sum_congr rfl fun γ _ => Mf_symm _ (Matrix.conjTranspose_one) _ _
  · intro y v hv
    simp only [LinearMap.sum_apply, Complex.re_sum, pullS_apply]
    refine Finset.sum_pos (fun γ _ => Mf_one_pos _ fun h0 => hv ?_) ⟨1, Finset.mem_univ 1⟩
    have h1 : g' γ (ψ y) (g y v) = 0 := h0
    rw [ContinuousLinearEquiv.map_eq_zero_iff, ContinuousLinearEquiv.map_eq_zero_iff] at h1
    exact h1
  · intro v w y hy
    have hsm : ∀ (γ : Γ a) (v : F),
        ContDiffAt ℝ ∞ (fun y => (Eb.total.act a γ (Ψ (y, v))).2) y := by
      intro γ v
      have h1 : ContDiffAt ℝ ∞ (fun y : B => ((y, v) : B × F)) y :=
        contDiffAt_id.prodMk contDiffAt_const
      have h2 : ContDiffAt ℝ ∞ Ψ (y, v) :=
        ((tr_smooth Eb.total hΨ (hsrc' y hy v)).restrict_scalars ℝ).of_le le_top
      have h3 : ContDiffAt ℝ ∞ (Eb.total.act a γ) (Ψ (y, v)) :=
        ((act_smooth Eb.total a γ (hsub'.2 (Ψ.map_source (hsrc' y hy v)))).restrict_scalars
          ℝ).of_le le_top
      have h4 : ContDiffAt ℝ ∞ (fun y => Eb.total.act a γ (Ψ (y, v))) y :=
        h3.comp y (h2.comp y h1)
      exact contDiffAt_snd.comp y h4
    have h1 : ContDiffAt ℝ ∞ (fun y => ∑ γ : Γ a, Mf 1 (Eb.total.act a γ (Ψ (y, v))).2
        (Eb.total.act a γ (Ψ (y, w))).2) y :=
      ContDiffAt.sum fun γ _ => Mf_smooth 1 (hsm γ v) (hsm γ w)
    refine h1.congr_of_eventuallyEq
      (Filter.eventually_of_mem (ψ.open_source.mem_nhds hy) fun q hq => ?_)
    simp only [LinearMap.sum_apply, pullS_apply]
    exact Finset.sum_congr rfl fun γ _ => by rw [hℓ γ q hq v, hℓ γ q hq w]

open Classical in
/-- the metric of the chart `a`, seen in the chart `i` -/
def Sg (i a : ι) (y : B) : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ :=
  if h : ∃ S, IsD Eb i a y S then h.choose else 0

theorem Sg_eq {i a : ι} {y : B} (hy : y ∈ O.dom i) (hU : O.chart i y ∈ O.chart a '' O.dom a)
    {S : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ} (h : IsD Eb i a y S) : Sg Eb i a y = S := by
  have h' : ∃ S, IsD Eb i a y S := ⟨S, h⟩
  unfold Sg
  rw [dif_pos h']
  exact isD_unique Eb hy hU h'.choose_spec h

theorem Sg_facts {i a : ι} {y : B} (hy : y ∈ O.dom i) (hU : O.chart i y ∈ O.chart a '' O.dom a) :
    IsD Eb i a y (Sg Eb i a y) ∧ (∀ v w, conj (Sg Eb i a y v w) = Sg Eb i a y w v) ∧
      (∀ v, v ≠ 0 → 0 < (Sg Eb i a y v v).re) ∧
      ∀ v w, ContDiffAt ℝ ∞ (fun y => Sg Eb i a y v w) y := by
  obtain ⟨W, hWo, hyW, hWd, hWU, Sy, h1, h2, h3, h4⟩ := local_sesq Eb hy hU
  have he : ∀ q ∈ W, Sg Eb i a q = Sy q := fun q hq => Sg_eq Eb (hWd hq) (hWU q hq) (h1 q hq)
  refine ⟨?_, ?_, ?_, fun v w => (h4 v w y hyW).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hWo.mem_nhds hyW) fun q hq => by simp only [he q hq])⟩
  · rw [he y hyW]; exact h1 y hyW
  · rw [he y hyW]; exact h2 y
  · rw [he y hyW]; exact h3 y

theorem Sg_compat {i j a : ι} {Ψ : OpenPartialHomeomorph (B × F) (B × F)}
    (hΨ : Ψ ∈ Eb.total.trans i j) {y : B} {v w : F} (hs : (y, v) ∈ Ψ.source)
    (hU : O.chart i y ∈ O.chart a '' O.dom a) :
    Sg Eb j a (Ψ (y, v)).1 (Ψ (y, v)).2 (Ψ (y, w)).2 = Sg Eb i a y v w := by
  obtain ⟨ψ, hψ, hsrc, g, hg⟩ := Eb.trans_lift i j Ψ hΨ
  have hy : y ∈ ψ.source := by rw [hsrc] at hs; exact hs.1
  have hsub := O.trans_subset i j ψ hψ
  have hc := O.trans_chart i j ψ hψ y hy
  have h1 := (Sg_facts Eb (hsub.2 (ψ.map_source hy)) (a := a) (by rw [hc]; exact hU)).1
  have h2 : IsD Eb i a y (pullS (Sg Eb j a (ψ y)) ((g y).toLinearEquiv : F →ₗ[ℂ] F)) := by
    intro u p hp he
    refine h1 (g y u) p hp ?_
    rw [he, ← hg y hy u]
    exact (Eb.total.trans_chart i j Ψ hΨ (y, u) (by rw [hsrc]; exact ⟨hy, trivial⟩)).symm
  rw [Sg_eq Eb (hsub.1 hy) hU h2, hg y hy v, hg y hy w]
  rfl

theorem orb_metric [T2Space X] [SigmaCompactSpace X] [FiniteDimensional ℂ B] :
    Nonempty (OrbiBundleAtlas.HermitianMetric Eb) := by
  classical
  have hwl : WeaklyLocallyCompactSpace X := ⟨fun x => by
    obtain ⟨a, N, h1, h2, h3⟩ := cpt_nhd O x
    exact ⟨_, h2.image_of_continuousOn ((O.continuousOn_chart a).mono h1), h3⟩⟩
  have hB : ∀ x : X, (nhds x).HasBasis (fun f : X → ℝ => GB O f ∧ f x ≠ 0)
      (fun f => Function.support f) := by
    refine fun x => ⟨fun V => ⟨fun hV => bump_exists O hV, ?_⟩⟩
    rintro ⟨f, ⟨hf, hx⟩, hV⟩
    exact Filter.mem_of_superset (hf.isOpen.mem_nhds hx) hV
  obtain ⟨A, c, f, hf, hcov, hlf⟩ :=
    refinement_of_locallyCompact_sigmaCompact_of_nhds_basis hB
  choose a K hK1 hK2 hK3 using fun α => (hf α).1.cpt
  have hU : ∀ α x, f α x ≠ 0 → x ∈ O.chart (a α) '' O.dom (a α) := by
    intro α x hx
    by_contra hcon
    exact hx (hK3 α x fun h => hcon (hK2 α h))
  set H : ι → B → F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ := fun i y =>
    ∑ᶠ α, ((f α (O.chart i y) : ℝ) : ℂ) • Sg Eb i (a α) y with hHdef
  have hH : ∀ i y (s : Finset A), (∀ α, f α (O.chart i y) ≠ 0 → α ∈ s) → ∀ v w,
      H i y v w = ∑ α ∈ s, ((f α (O.chart i y) : ℝ) : ℂ) * Sg Eb i (a α) y v w := by
    intro i y s hs v w
    have : H i y = ∑ α ∈ s, ((f α (O.chart i y) : ℝ) : ℂ) • Sg Eb i (a α) y := by
      refine finsum_eq_sum_of_support_subset _ fun α hα => hs α fun h0 => hα ?_
      simp only [h0, Complex.ofReal_zero, zero_smul]
    rw [this]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have hfin : ∀ x, {α | f α x ≠ 0}.Finite := fun x => hlf.point_finite x
  refine ⟨⟨H, ?_, ?_, ?_, ?_⟩⟩
  · intro i y hy v w
    have hs : ∀ α, f α (O.chart i y) ≠ 0 → α ∈ (hfin (O.chart i y)).toFinset := fun α h => by
      simpa using h
    rw [hH i y _ hs, hH i y _ hs, map_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    have hα' : f α (O.chart i y) ≠ 0 := by simpa using hα
    rw [map_mul, Complex.conj_ofReal, (Sg_facts Eb hy (hU α _ hα')).2.1]
  · intro i y hy v hv
    have hs : ∀ α, f α (O.chart i y) ≠ 0 → α ∈ (hfin (O.chart i y)).toFinset := fun α h => by
      simpa using h
    rw [hH i y _ hs, Complex.re_sum]
    have hx : O.chart i y ∈ ⋃ α, Function.support (f α) := by rw [hcov]; trivial
    obtain ⟨α, hα⟩ := Set.mem_iUnion.1 hx
    refine Finset.sum_pos (fun β hβ => ?_) ⟨α, hs α hα⟩
    have hβ' : f β (O.chart i y) ≠ 0 := by simpa using hβ
    rw [Complex.re_ofReal_mul]
    exact mul_pos (lt_of_le_of_ne ((hf β).1.nonneg _) hβ'.symm)
      ((Sg_facts Eb hy (hU β _ hβ')).2.2.1 v hv)
  · intro i v w y0 hy0
    refine ContDiffAt.contDiffWithinAt ?_
    obtain ⟨t, ht, htf⟩ := hlf (O.chart i y0)
    have hcont := (O.continuousOn_chart i).continuousAt ((O.isOpen_dom i).mem_nhds hy0)
    have h1 : ContDiffAt ℝ ∞ (fun y => ∑ α ∈ htf.toFinset,
        ((f α (O.chart i y) : ℝ) : ℂ) * Sg Eb i (a α) y v w) y0 := by
      refine ContDiffAt.sum fun α _ => ?_
      by_cases hx : O.chart i y0 ∈ O.chart (a α) '' O.dom (a α)
      · have h2 : ContDiffAt ℝ ∞ (fun u => f α (O.chart i u)) y0 :=
          ((hf α).1.sm i).contDiffAt ((O.isOpen_dom i).mem_nhds hy0)
        exact (Complex.ofRealCLM.contDiff.contDiffAt.comp y0 h2).mul
          ((Sg_facts Eb hy0 hx).2.2.2 v w)
      · have hnK : O.chart i y0 ∉ K α := fun h => hx (hK2 α h)
        have h2 : ∀ᶠ q in nhds y0, ((f α (O.chart i q) : ℝ) : ℂ) * Sg Eb i (a α) q v w = 0 :=
          (hcont.eventually ((hK1 α).isClosed.isOpen_compl.mem_nhds hnK)).mono fun q hq => by
            rw [hK3 α _ hq, Complex.ofReal_zero, zero_mul]
        exact contDiffAt_const.congr_of_eventuallyEq h2
    refine h1.congr_of_eventuallyEq ((hcont.eventually ht).mono fun q hq => ?_)
    refine hH i q _ (fun α hα => ?_) v w
    rw [Set.Finite.mem_toFinset]
    exact ⟨O.chart i q, hα, hq⟩
  · intro i j Ψ hΨ y v w hs
    obtain ⟨ψ, hψ, hsrc, g, hg⟩ := Eb.trans_lift i j Ψ hΨ
    have hy : y ∈ ψ.source := by rw [hsrc] at hs; exact hs.1
    have hc : O.chart j (Ψ (y, v)).1 = O.chart i y := by
      rw [hg y hy v]; exact O.trans_chart i j ψ hψ y hy
    have hs1 : ∀ α, f α (O.chart i y) ≠ 0 → α ∈ (hfin (O.chart i y)).toFinset := fun α h => by
      simpa using h
    rw [hH i y _ hs1, hH j _ (hfin (O.chart i y)).toFinset (fun α h => hs1 α (by rwa [hc] at h))]
    refine Finset.sum_congr rfl fun α hα => ?_
    have hα' : f α (O.chart i y) ≠ 0 := by simpa using hα
    rw [hc, Sg_compat Eb hΨ hs (hU α _ hα')]

end orbmetric

/-! ### Orbifolds: assembly -/
section orbfinal
open Matrix OMA.S_mo_244249 MeasureTheory

variable {ι : Type*} {Γ : ι → Type*} [∀ i, Group (Γ i)] [∀ i, Finite (Γ i)]
  {B F X T : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [T2Space X] [SigmaCompactSpace X] [TopologicalSpace T]
  {O : OrbifoldAtlas Γ B X} (Eb : OrbiBundleAtlas O F T)

theorem orb_metric' : Nonempty (OrbiBundleAtlas.HermitianMetric Eb) := by
  let _ : ∀ i, Fintype (Γ i) := fun i => Fintype.ofFinite _
  exact orb_metric Eb

/-- Orbifolds, everything that is proved: pure Thom forms with compact vertical support, existence
of metrics, and for EVERY metric all properties of the Mathai-Quillen form. This is stronger than
the second half of `main`, and it holds for the broader class of chart data. -/
theorem orb_final :
    (∃ Θ : Eb.total.Form (Module.finrank ℂ F * 2),
      OrbiBundleAtlas.IsThom Θ ∧ Θ.IsOfType (Module.finrank ℂ F) (Module.finrank ℂ F)) ∧
    Nonempty (OrbiBundleAtlas.HermitianMetric Eb) ∧
    ∀ h : OrbiBundleAtlas.HermitianMetric Eb,
      ∃ Θ : Eb.total.Form (Module.finrank ℂ F * 2),
        (∀ i, ∀ p ∈ Eb.total.dom i, ∀ w, Θ.toFun i p w = h.mathaiQuillen i p w) ∧
        OrbiBundleAtlas.IsNormalizedClosed Θ ∧
        Θ.IsOfType (Module.finrank ℂ F) (Module.finrank ℂ F) ∧
        OrbiBundleAtlas.IsRapidlyDecreasing Θ ∧ (∀ i, ∀ p ∈ Eb.total.dom i, Θ.toFun i p ≠ 0) ∧
        (OrbiBundleAtlas.IsThom Θ ↔ Module.finrank ℂ F = 0 ∨ IsEmpty X) := by
  refine ⟨?_, orb_metric' Eb, fun h => ?_⟩
  · obtain ⟨g, h1, h2, h4, hint⟩ := compact_profile (Module.finrank ℂ F)
    obtain ⟨h⟩ := orb_metric' Eb
    obtain ⟨Θ, hΘ⟩ := orb_form h g (fun k hk => (h1 k hk).of_le (by simp))
      ((Complex.I / (2 * Real.pi)) ^ (Module.finrank ℂ F))
    obtain ⟨n, t⟩ := orb_normalized h g h1 h4 hint Θ hΘ
    refine ⟨Θ, ⟨n, fun K hK => ?_⟩, t⟩
    obtain ⟨L, hL, hL'⟩ := orb_compact h K hK
    refine ⟨L, hL, fun i p hp hpK hpL => ?_⟩
    ext w
    rw [hΘ i p hp, orb_zero h g h2 (hL' i p hp hpK hpL) w, mul_zero]
    rfl
  · obtain ⟨Θ, hΘ⟩ := orb_form h (fun _ t => Real.exp (-t)) (fun k _ => exp_smooth 1)
      ((Complex.I / (2 * Real.pi)) ^ (Module.finrank ℂ F))
    obtain ⟨n, t⟩ := orb_normalized h _ (fun k _ => exp_smooth ∞) (fun k _ t => exp_deriv t)
      (gauss_int _) Θ hΘ
    have hne := orb_ne h Θ hΘ
    refine ⟨Θ, fun i p hp w => ?_, n, t, fun i => ?_, hne, ?_, ?_⟩
    · refine (hΘ i p hp w).trans (mq_loc (h.gram i) _ p ?_ w).symm
      rw [rho_Mf, Mf_gram]
    · exact (orb_GG h i).rapid _ fun q hq w => hΘ i q ((mem_tot Eb).2 hq.1) w
    · intro hT
      by_contra hcon
      rw [not_or, not_isEmpty_iff] at hcon
      obtain ⟨hm, ⟨x⟩⟩ := hcon
      obtain ⟨L, hL, hL'⟩ := hT.support {x} isCompact_singleton
      obtain ⟨i, p, hp, hpx, hpL⟩ := orb_noncompact h hm x L hL
      exact hne i p hp (hL' i p hp hpx hpL)
    · intro hcase
      refine ⟨n, fun K hK => ?_⟩
      rcases hcase with hm | hX
      · obtain ⟨L, hL, hL'⟩ := orb_compact h K hK
        refine ⟨L, hL, fun i p hp hpK hpL => ?_⟩
        exfalso
        have h1 := hL' i p hp hpK hpL
        have hF : Subsingleton F := Module.finrank_zero_iff.1 hm
        rw [Subsingleton.elim p.2 0] at h1
        simp at h1
        linarith
      · exact ⟨∅, isCompact_empty, fun i p _ _ _ => (hX.false (O.chart i p.1)).elim⟩

end orbfinal
end P
end

section
namespace P

/-! ### Isotropy representations are compatible with arrows between charts -/
section isotropy
open OMA.S_mo_244249

variable {ι : Type*} {Γ : ι → Type*} [∀ i, Group (Γ i)] [∀ i, Finite (Γ i)]
  {A : ι → ι → Type*} [∀ i j, TopologicalSpace (A i j)]

section grpd
variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace Y]
  {O : OrbifoldAtlas Γ V Y} (𝒢 : O.Groupoid A)

theorem comp_congr {i j k : ι} {b b' : A j k} {a a' : A i j} (hb : b = b') (ha : a = a')
    (h : 𝒢.src j k b = 𝒢.tgt i j a) (h' : 𝒢.src j k b' = 𝒢.tgt i j a') :
    𝒢.comp i j k b a h = 𝒢.comp i j k b' a' h' := by
  subst hb; subst ha; rfl

theorem comp_right_cancel {i j k : ι} {b b' : A j k} {a : A i j}
    (h : 𝒢.src j k b = 𝒢.tgt i j a) (h' : 𝒢.src j k b' = 𝒢.tgt i j a)
    (he : 𝒢.comp i j k b a h = 𝒢.comp i j k b' a h') : b = b' := by
  have key : ∀ (c : A j k) (hc : 𝒢.src j k c = 𝒢.tgt i j a),
      𝒢.comp j i k (𝒢.comp i j k c a hc) (𝒢.inv i j a) (by rw [𝒢.src_comp, 𝒢.tgt_inv]) = c := by
    intro c hc
    rw [𝒢.assoc _ _ _ _ c a (𝒢.inv i j a) _ _ (by rw [𝒢.tgt_inv])
      (by rw [𝒢.tgt_comp]; exact hc)]
    refine Eq.trans (comp_congr 𝒢 rfl ((𝒢.comp_inv i j a _).trans ?_) _
      (by rw [𝒢.tgt_unit])) (𝒢.comp_unit j k c (by rw [𝒢.tgt_unit]))
    congr 1; exact Subtype.ext hc.symm
  rw [← key b h, ← key b' h']
  exact comp_congr 𝒢 he rfl _ _

theorem comp_left_cancel {i j k : ι} {b : A j k} {a a' : A i j}
    (h : 𝒢.src j k b = 𝒢.tgt i j a) (h' : 𝒢.src j k b = 𝒢.tgt i j a')
    (he : 𝒢.comp i j k b a h = 𝒢.comp i j k b a' h') : a = a' := by
  have key : ∀ (c : A i j) (hc : 𝒢.src j k b = 𝒢.tgt i j c),
      𝒢.comp i k j (𝒢.inv j k b) (𝒢.comp i j k b c hc) (by rw [𝒢.tgt_comp, 𝒢.src_inv]) = c := by
    intro c hc
    rw [← 𝒢.assoc _ _ _ _ (𝒢.inv j k b) b c (by rw [𝒢.src_inv])
      (by rw [𝒢.src_comp]; exact hc) hc _]
    refine Eq.trans (comp_congr 𝒢 ((𝒢.inv_comp j k b _).trans ?_) rfl _
      (by rw [𝒢.src_unit])) (𝒢.unit_comp i j c (by rw [𝒢.src_unit]))
    congr 1; exact Subtype.ext hc
  rw [← key a h, ← key a' h']
  exact comp_congr 𝒢 rfl he _ _

/-- an arrow of one chart is given by a group element -/
theorem exists_grp {i : ι} (g : A i i) (x : O.dom i) (hs : 𝒢.src i i g = x) :
    ∃ γ, 𝒢.grp i γ x = g ∧ O.act i γ x = 𝒢.tgt i i g := by
  obtain ⟨⟨γ, y⟩, hy⟩ := (𝒢.grp_bijective i).2 g
  have hy' : 𝒢.grp i γ y = g := hy
  have : y = x := Subtype.ext (by rw [← 𝒢.src_grp i γ y, hy', hs])
  subst this
  exact ⟨γ, hy', by rw [← hy', 𝒢.tgt_grp]⟩

theorem grp_inj {i : ι} {γ δ : Γ i} {x : O.dom i} (h : 𝒢.grp i γ x = 𝒢.grp i δ x) : γ = δ :=
  congrArg Prod.fst ((𝒢.grp_bijective i).1 (a₁ := (γ, x)) (a₂ := (δ, x)) h)

/-- `δ a = a γ` for an arrow `a : x → x'` and isotropy elements `γ` at `x` and `δ` at `x'` -/
def IRel {i j : ι} (x : O.dom i) (x' : O.dom j) (a : A i j) (γ : Γ i) (δ : Γ j) : Prop :=
  ∃ h h', 𝒢.comp i j j (𝒢.grp j δ x') a h = 𝒢.comp i i j a (𝒢.grp i γ x) h'

variable {i j : ι} {x : O.dom i} {x' : O.dom j} {a : A i j}

theorem irel_right (hs : 𝒢.src i j a = x) (ht : 𝒢.tgt i j a = x')
    (γ : {γ : Γ i // O.act i γ x = x}) :
    ∃ δ : {δ : Γ j // O.act j δ x' = x'}, IRel 𝒢 x x' a γ δ := by
  have h1 : 𝒢.src i j a = 𝒢.tgt i i (𝒢.grp i γ x) := by rw [𝒢.tgt_grp, γ.2, hs]
  have h2 : 𝒢.src i j (𝒢.comp i i j a (𝒢.grp i γ x) h1) = 𝒢.tgt j i (𝒢.inv i j a) := by
    rw [𝒢.src_comp, 𝒢.src_grp, 𝒢.tgt_inv, hs]
  obtain ⟨δ, h3, h4⟩ := exists_grp 𝒢 (𝒢.comp j i j _ _ h2) x' (by rw [𝒢.src_comp, 𝒢.src_inv, ht])
  rw [𝒢.tgt_comp, 𝒢.tgt_comp, ht] at h4
  have h5 : 𝒢.src j j (𝒢.grp j δ x') = 𝒢.tgt i j a := by rw [𝒢.src_grp, ht]
  refine ⟨⟨δ, h4⟩, h5, h1, comp_right_cancel 𝒢 (a := 𝒢.inv i j a)
    (by rw [𝒢.src_comp, 𝒢.tgt_inv]) h2 (Eq.trans ?_ h3)⟩
  rw [𝒢.assoc _ _ _ _ (𝒢.grp j δ x') a (𝒢.inv i j a) _ _ (by rw [𝒢.tgt_inv])
    (by rw [𝒢.tgt_comp]; exact h5)]
  refine Eq.trans (comp_congr 𝒢 rfl ((𝒢.comp_inv i j a _).trans ?_) _
    (by rw [𝒢.tgt_unit])) (𝒢.comp_unit j j _ (by rw [𝒢.tgt_unit]))
  congr 1; exact Subtype.ext h5.symm

theorem irel_left (hs : 𝒢.src i j a = x) (ht : 𝒢.tgt i j a = x')
    (δ : {δ : Γ j // O.act j δ x' = x'}) :
    ∃ γ : {γ : Γ i // O.act i γ x = x}, IRel 𝒢 x x' a γ δ := by
  have h1 : 𝒢.src j j (𝒢.grp j δ x') = 𝒢.tgt i j a := by rw [𝒢.src_grp, ht]
  have h2 : 𝒢.src j i (𝒢.inv i j a) = 𝒢.tgt i j (𝒢.comp i j j (𝒢.grp j δ x') a h1) := by
    rw [𝒢.tgt_comp, 𝒢.tgt_grp, δ.2, 𝒢.src_inv, ht]
  obtain ⟨γ, h3, h4⟩ := exists_grp 𝒢 (𝒢.comp i j i _ _ h2) x (by rw [𝒢.src_comp, 𝒢.src_comp, hs])
  rw [𝒢.tgt_comp, 𝒢.tgt_inv, hs] at h4
  have h5 : 𝒢.src i j a = 𝒢.tgt i i (𝒢.grp i γ x) := by rw [𝒢.tgt_grp, h4, hs]
  refine ⟨⟨γ, h4⟩, h1, h5, comp_left_cancel 𝒢 (b := 𝒢.inv i j a) h2
    (by rw [𝒢.tgt_comp, 𝒢.src_inv]) (Eq.trans h3.symm ?_)⟩
  rw [← 𝒢.assoc _ _ _ _ (𝒢.inv i j a) a (𝒢.grp i γ x) (by rw [𝒢.src_inv])
    (by rw [𝒢.src_comp]; exact h5) h5 _]
  refine (Eq.trans (comp_congr 𝒢 ((𝒢.inv_comp i j a _).trans ?_) rfl _
    (by rw [𝒢.src_unit])) (𝒢.unit_comp i i _ (by rw [𝒢.src_unit]))).symm
  congr 1; exact Subtype.ext h5

theorem irel_unique_right {γ : Γ i} {δ δ' : Γ j} (h : IRel 𝒢 x x' a γ δ) (h' : IRel 𝒢 x x' a γ δ') :
    δ = δ' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  exact grp_inj 𝒢 (comp_right_cancel 𝒢 h1 h1' (h3.trans h3'.symm))

theorem irel_unique_left {γ γ' : Γ i} {δ : Γ j} (h : IRel 𝒢 x x' a γ δ) (h' : IRel 𝒢 x x' a γ' δ) :
    γ = γ' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  exact grp_inj 𝒢 (comp_left_cancel 𝒢 h2 h2' (h3.symm.trans h3'))

theorem irel_mul {γ γ' : Γ i} {δ δ' : Γ j} (hγ : O.act i γ' x = x) (hδ : O.act j δ' x' = x')
    (h : IRel 𝒢 x x' a γ δ) (h' : IRel 𝒢 x x' a γ' δ') : IRel 𝒢 x x' a (γ * γ') (δ * δ') := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  have e1 : 𝒢.src j j (𝒢.grp j δ x') = 𝒢.tgt j j (𝒢.grp j δ' x') := by
    rw [𝒢.src_grp, 𝒢.tgt_grp, hδ]
  have e2 : 𝒢.src i i (𝒢.grp i γ x) = 𝒢.tgt i i (𝒢.grp i γ' x) := by
    rw [𝒢.src_grp, 𝒢.tgt_grp, hγ]
  have m1 := 𝒢.grp_mul j δ δ' x' x' e1 hδ.symm
  have m2 := 𝒢.grp_mul i γ γ' x x e2 hγ.symm
  have g1 : 𝒢.src j j (𝒢.grp j (δ * δ') x') = 𝒢.tgt i j a := by rw [𝒢.src_grp, ← h1', 𝒢.src_grp]
  have g2 : 𝒢.src i j a = 𝒢.tgt i i (𝒢.grp i (γ * γ') x) := by
    rw [← m2, 𝒢.tgt_comp]; exact h2
  refine ⟨g1, g2, ?_⟩
  have k1 : 𝒢.src j j (𝒢.grp j δ x') = 𝒢.tgt i j (𝒢.comp i j j (𝒢.grp j δ' x') a h1') := by
    rw [𝒢.tgt_comp]; exact e1
  have k2 : 𝒢.src i j (𝒢.comp i j j (𝒢.grp j δ x') a h1) = 𝒢.tgt i i (𝒢.grp i γ' x) := by
    rw [𝒢.src_comp, ← h2']
  calc 𝒢.comp i j j (𝒢.grp j (δ * δ') x') a g1
      = 𝒢.comp i j j (𝒢.comp j j j _ _ e1) a (by rw [𝒢.src_comp]; exact h1') :=
        comp_congr 𝒢 m1.symm rfl _ _
    _ = 𝒢.comp i j j (𝒢.grp j δ x') (𝒢.comp i j j (𝒢.grp j δ' x') a h1') k1 := 𝒢.assoc ..
    _ = 𝒢.comp i j j (𝒢.grp j δ x') (𝒢.comp i i j a (𝒢.grp i γ' x) h2')
          (by rw [← h3']; exact k1) := comp_congr 𝒢 rfl h3' _ _
    _ = 𝒢.comp i i j (𝒢.comp i j j (𝒢.grp j δ x') a h1) (𝒢.grp i γ' x) k2 := (𝒢.assoc ..).symm
    _ = 𝒢.comp i i j (𝒢.comp i i j a (𝒢.grp i γ x) h2) (𝒢.grp i γ' x) (by rw [← h3]; exact k2) :=
        comp_congr 𝒢 h3 rfl _ _
    _ = 𝒢.comp i i j a (𝒢.comp i i i _ _ e2) (by rw [𝒢.tgt_comp]; exact h2) := 𝒢.assoc ..
    _ = _ := comp_congr 𝒢 rfl m2 _ _

end grpd

/-- If two points of charts have the same image in `X`, their isotropy groups are isomorphic, by an
isomorphism which carries one representation on the fibre to the other. So charts with
nonisomorphic isotropy representations over the same point cannot occur in a bundle. -/
theorem isotropy_conj {B F X T : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace X] [TopologicalSpace T]
    {O : Orbifold Γ A B X} (E : OrbiBundle O F T) {i j : ι} (x : O.dom i) (x' : O.dom j)
    (h : O.chart i x = O.chart j x') :
    ∃ (φ : {γ : Γ i // O.act i γ x = x} ≃ {δ : Γ j // O.act j δ x' = x'}) (L : F ≃L[ℂ] F),
      (∀ γ δ ε : {γ : Γ i // O.act i γ x = x}, (ε : Γ i) = γ * δ → (φ ε : Γ j) = φ γ * φ δ) ∧
      ∀ (γ : {γ : Γ i // O.act i γ x = x}) (v : F), L (E.lin i i (O.groupoid.grp i γ x) v)
        = E.lin j j (O.groupoid.grp j (φ γ) x') (L v) := by
  obtain ⟨a, hs, ht⟩ := (O.groupoid.chart_eq_iff_arrow i j x x.2 x' x'.2).1 h
  choose f hf using irel_right O.groupoid hs ht
  choose g hg using irel_left O.groupoid hs ht
  refine ⟨⟨f, g, fun γ => Subtype.ext (irel_unique_left O.groupoid (hg _) (hf γ)),
    fun δ => Subtype.ext (irel_unique_right O.groupoid (hf _) (hg δ))⟩, E.lin i j a, ?_, ?_⟩
  · intro γ δ ε he
    refine irel_unique_right O.groupoid (hf ε) ?_
    rw [he]
    exact irel_mul O.groupoid δ.2 (f δ).2 (hf γ) (hf δ)
  · intro γ v
    obtain ⟨h1, h2, h3⟩ := hf γ
    rw [← E.lin_comp i i j _ _ h2, ← h3, E.lin_comp i j j _ _ h1]
    rfl

/-- The compatibility condition in the definition of Hermitian metrics, stated for the transition
maps in `trans`, is invariance under all arrows of the groupoid. -/
theorem metric_arrow {B F X T : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace X] [TopologicalSpace T]
    {O : Orbifold Γ A B X} (E : OrbiBundle O F T) (S : ι → B → F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ) :
    (∀ i j, ∀ Ψ ∈ E.total.trans i j, ∀ y v w, (y, v) ∈ Ψ.source →
      S j (Ψ (y, v)).1 (Ψ (y, v)).2 (Ψ (y, w)).2 = S i y v w) ↔
    ∀ i j (a : A i j) v w, S j (O.groupoid.tgt i j a) (E.lin i j a v) (E.lin i j a w)
      = S i (O.groupoid.src i j a) v w := by
  constructor
  · intro H i j a v w
    have key : pullS (S j (O.groupoid.tgt i j a)) ((E.lin i j a).toLinearEquiv : F →ₗ[ℂ] F)
        = S i (O.groupoid.src i j a) := by
      refine sesq_ext _ _ fun u => ?_
      obtain ⟨Ψ, hΨ, s, -, hs, p, hp⟩ := E.totalGroupoid.section_trans i j (a, u)
      obtain ⟨h1, h2⟩ := hs p
      rw [hp, E.src_total] at h1
      rw [hp, E.tgt_total, ← h1] at h2
      have h3 := H i j Ψ hΨ (O.groupoid.src i j a) u u (by rw [h1]; exact p.2)
      rw [← h2] at h3
      exact h3
    rw [← key]; rfl
  · intro H i j Ψ hΨ y v w hy
    obtain ⟨ψ, -, hsrc, g, hg⟩ := E.trans_lift i j Ψ hΨ
    have hyψ : y ∈ ψ.source := by rw [hsrc] at hy; exact hy.1
    obtain ⟨s, -, hs⟩ := E.totalGroupoid.trans_section i j Ψ hΨ
    have key : pullS (S j (ψ y)) ((g y).toLinearEquiv : F →ₗ[ℂ] F) = S i y := by
      refine sesq_ext _ _ fun u => ?_
      obtain ⟨h1, h2⟩ := hs ⟨(y, u), by rw [hsrc]; exact ⟨hyψ, trivial⟩⟩
      generalize s ⟨(y, u), _⟩ = q at h1 h2
      obtain ⟨a, u'⟩ := q
      rw [E.src_total] at h1
      rw [E.tgt_total] at h2
      have h2' := h2.trans (hg y hyψ u)
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h1
      obtain ⟨e3, e4⟩ := Prod.ext_iff.1 h2'
      simp only at e1 e2 e3 e4
      have h3 := H i j a u' u'
      rw [e1, e3, e4, e2] at h3
      exact h3
    rw [hg y hyψ v, hg y hyψ w, ← key]; rfl

end isotropy
end P
end

section
namespace P

/-! ### Check of the orbifold definitions: quotients by finite linear groups -/
section quotients
open OMA.S_mo_244249

variable {G : Type*} [Group G] [Finite G]

section one
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (ρ : G →* (V ≃L[ℂ] V))

/-- orbit relation of a linear representation -/
def qS : Setoid V where
  r x y := ∃ γ, ρ γ x = y
  iseqv := by
    refine ⟨fun x => ⟨1, by rw [map_one]; rfl⟩, ?_, ?_⟩
    · rintro x y ⟨γ, rfl⟩
      refine ⟨γ⁻¹, ?_⟩
      change (ρ γ⁻¹ * ρ γ) x = x
      rw [← map_mul, inv_mul_cancel, map_one]; rfl
    · rintro x y z ⟨γ, rfl⟩ ⟨δ, rfl⟩
      exact ⟨δ * γ, by rw [map_mul]; rfl⟩

theorem qS_open (W : Set V) (hW : IsOpen W) :
    IsOpen ((Quotient.mk (qS ρ)) '' W) := by
  refine isOpen_coinduced.2 ?_
  have : Quotient.mk (qS ρ) ⁻¹' (Quotient.mk (qS ρ) '' W) = ⋃ γ : G, (ρ γ) '' W := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨y, hy, he⟩
      obtain ⟨γ, hγ⟩ := Quotient.exact he
      exact ⟨γ, y, hy, hγ⟩
    · rintro ⟨γ, y, hy, he⟩
      exact ⟨y, hy, Quotient.sound ⟨γ, he⟩⟩
  change IsOpen (Quotient.mk (qS ρ) ⁻¹' (Quotient.mk (qS ρ) '' W))
  rw [this]
  exact isOpen_iUnion fun γ => (ρ γ).toHomeomorph.isOpenMap W hW

/-- the quotient of a vector space by a finite linear group, with charts indexed by any nonempty
type, each of them the whole space -/
def qAtlas (ι : Type*) [Nonempty ι] : OrbifoldAtlas (fun _ : ι => G) V (Quotient (qS ρ)) where
  dom _ := Set.univ
  isOpen_dom _ := isOpen_univ
  chart _ := Quotient.mk (qS ρ)
  continuousOn_chart _ := continuous_quotient_mk'.continuousOn
  isOpen_image _ W _ hW := qS_open ρ W hW
  cover y := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep y
    exact ⟨Classical.arbitrary ι, x, trivial, rfl⟩
  act _ γ := (ρ γ).toHomeomorph.toOpenPartialHomeomorph
  act_source _ _ := rfl
  act_target _ _ := rfl
  act_one _ x _ := by change ρ 1 x = x; rw [map_one]; rfl
  act_mul _ γ δ x _ := by change ρ (γ * δ) x = ρ γ (ρ δ x); rw [map_mul]; rfl
  chart_eq_iff _ x _ x' _ := ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
  trans _ _ := Set.range fun γ => (ρ γ).toHomeomorph.toOpenPartialHomeomorph
  trans_holomorphic := by
    rintro _ _ _ ⟨γ, rfl⟩
    exact ⟨(ρ γ).contDiff.contDiffOn, (ρ γ).symm.contDiff.contDiffOn⟩
  trans_subset := by
    rintro _ _ _ ⟨γ, rfl⟩
    exact ⟨subset_rfl, subset_rfl⟩
  trans_chart := by
    rintro _ _ _ ⟨γ, rfl⟩ x _
    exact (Quotient.sound ⟨γ, rfl⟩ : Quotient.mk (qS ρ) x = Quotient.mk (qS ρ) (ρ γ x)).symm
  act_mem _ γ := ⟨γ, rfl⟩
  exists_trans _ _ x _ x' _ h := by
    obtain ⟨γ, hγ⟩ := Quotient.exact h
    exact ⟨_, ⟨γ, rfl⟩, trivial, hγ⟩

theorem qS_sigma [FiniteDimensional ℂ V] : SigmaCompactSpace (Quotient (qS ρ)) := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  have h := (isSigmaCompact_univ (X := V)).image
    (continuous_quotient_mk' : Continuous (Quotient.mk (qS ρ)))
  rw [Set.image_univ] at h
  have h' : IsSigmaCompact (Set.range (Quotient.mk (qS ρ))) := h
  rw [Quotient.mk_surjective.range_eq] at h'
  exact isSigmaCompact_univ_iff.1 h'

theorem qS_t2 : T2Space (Quotient (qS ρ)) := by
  have : Fintype G := Fintype.ofFinite G
  refine ⟨fun a b hab => ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep a
  obtain ⟨y, rfl⟩ := Quotient.exists_rep b
  have hne : ∀ γ, ρ γ x ≠ y := fun γ h => hab (Quotient.sound ⟨γ, h⟩)
  choose U W hU hW hxU hyW hd using fun γ => t2_separation (hne γ)
  refine ⟨_, _, qS_open ρ (⋂ γ, ρ γ ⁻¹' U γ)
      (isOpen_iInter_of_finite fun γ => (hU γ).preimage (ρ γ).continuous),
    qS_open ρ (⋂ γ, W γ) (isOpen_iInter_of_finite hW),
    ⟨x, Set.mem_iInter.2 hxU, rfl⟩, ⟨y, Set.mem_iInter.2 hyW, rfl⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ ⟨w, hw, he⟩
  obtain ⟨γ, hγ⟩ := Quotient.exact he.symm
  have h1 : ρ γ u ∈ U γ := Set.mem_iInter.1 hu γ
  rw [show ρ γ u = w from hγ] at h1
  exact Set.disjoint_left.1 (hd γ) h1 (Set.mem_iInter.1 hw γ)

section arrows
variable [TopologicalSpace G] [DiscreteTopology G]

omit [Finite G] in
theorem qact_cont : Continuous fun p : G × V => ρ p.1 p.2 :=
  continuous_prod_of_discrete_left.2 fun γ => (ρ γ).continuous

omit [Finite G] in
theorem qact_etale : IsLocalHomeomorph fun p : G × V => ρ p.1 p.2 := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun p => ?_
  have hU : IsOpen (({p.1} : Set G) ×ˢ (Set.univ : Set V)) := (isOpen_discrete _).prod isOpen_univ
  refine ⟨_, hU.mem_nhds ⟨rfl, trivial⟩, ?_⟩
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((qact_cont ρ).comp continuous_subtype_val) ?_ (IsOpenMap.domRestrict ?_ hU)
  · rintro ⟨⟨γ, x⟩, hγ, _⟩ ⟨⟨δ, y⟩, hδ, _⟩ h
    have hγ' : γ = p.1 := hγ
    have hδ' : δ = p.1 := hδ
    have h' : ρ γ x = ρ δ y := h
    rw [hγ', hδ'] at h'
    exact Subtype.ext (Prod.ext (hγ'.trans hδ'.symm) ((ρ p.1).injective h'))
  · refine IsOpenMap.of_nhds_le fun q => ?_
    obtain ⟨γ, x⟩ := q
    rw [nhds_prod_eq, nhds_discrete G,Filter.pure_prod, Filter.map_map]
    exact ((ρ γ).toHomeomorph.map_nhds_eq x).ge

variable {A : Type*} [TopologicalSpace A] (h : A ≃ₜ G × V) (ι : Type*) [Nonempty ι]

/-- The translation groupoid of a finite linear group; the arrows between any two charts are the
pairs `(γ, x) : x → γ x`. The space of arrows is given up to a homeomorphism `h`. -/
def qGroupoid : (qAtlas ρ ι).Groupoid (fun _ _ => A) where
  t2 _ _ := h.symm.t2Space
  src _ _ a := (h a).2
  tgt _ _ a := ρ (h a).1 (h a).2
  src_mem _ _ _ := trivial
  tgt_mem _ _ _ := trivial
  src_etale _ _ := (qact_etale (1 : G →* (V ≃L[ℂ] V))).comp h.isLocalHomeomorph
  tgt_etale _ _ := (qact_etale ρ).comp h.isLocalHomeomorph
  proper _ _ K _ hK := by
    have hc : Continuous fun a : A => ((h a).2, ρ (h a).1 (h a).2) :=
      (continuous_snd.comp h.continuous).prodMk ((qact_cont ρ).comp h.continuous)
    have hL : IsCompact (h ⁻¹' ((Set.univ : Set G) ×ˢ (Prod.fst '' K))) :=
      h.isCompact_preimage.2 (Set.finite_univ.isCompact.prod (hK.image continuous_fst))
    exact hL.of_isClosed_subset (hK.isClosed.preimage hc) fun a ha => ⟨trivial, _, ha, rfl⟩
  unit _ x := h.symm (1, x)
  continuous_unit _ := h.symm.continuous.comp (continuous_const.prodMk continuous_subtype_val)
  src_unit _ x := by simp
  tgt_unit _ x := by
    simp only [Homeomorph.apply_symm_apply, map_one]; rfl
  inv _ _ a := h.symm ((h a).1⁻¹, ρ (h a).1 (h a).2)
  continuous_inv _ _ := h.symm.continuous.comp
    ((continuous_of_discreteTopology.comp (continuous_fst.comp h.continuous)).prodMk
      ((qact_cont ρ).comp h.continuous))
  src_inv _ _ a := by simp
  tgt_inv _ _ a := by
    simp only [Homeomorph.apply_symm_apply]
    change (ρ (h a).1⁻¹ * ρ (h a).1) (h a).2 = (h a).2
    rw [← map_mul, inv_mul_cancel, map_one]; rfl
  comp _ _ _ b a _ := h.symm ((h b).1 * (h a).1, (h a).2)
  continuous_comp _ _ _ := by
    have h1 : Continuous fun p : A × A => ((h p.1).1, (h p.2).1) :=
      (continuous_fst.comp (h.continuous.comp continuous_fst)).prodMk
        (continuous_fst.comp (h.continuous.comp continuous_snd))
    have h2 : Continuous fun p : G × G => p.1 * p.2 := continuous_of_discreteTopology
    exact h.symm.continuous.comp (((h2.comp h1).prodMk
      (continuous_snd.comp (h.continuous.comp continuous_snd))).comp continuous_subtype_val)
  src_comp _ _ _ b a _ := by simp
  tgt_comp _ _ _ b a hab := by
    have hab' : (h b).2 = ρ (h a).1 (h a).2 := hab
    simp only [Homeomorph.apply_symm_apply, map_mul, hab']; rfl
  comp_unit _ _ a _ := by simp
  unit_comp _ _ a _ := by simp
  inv_comp _ _ a _ := by simp
  comp_inv _ _ a _ := by simp
  assoc _ _ _ _ c b a _ _ _ _ := by simp [mul_assoc]
  chart_eq_iff_arrow _ _ x _ x' _ := by
    constructor
    · intro hx
      obtain ⟨γ, hγ⟩ := Quotient.exact hx
      exact ⟨h.symm (γ, x), by simp, by simpa using hγ⟩
    · rintro ⟨a, rfl, rfl⟩
      exact Quotient.sound ⟨(h a).1, rfl⟩
  grp _ γ x := h.symm (γ, x)
  continuous_grp _ γ := h.symm.continuous.comp (continuous_const.prodMk continuous_subtype_val)
  grp_bijective _ := by
    constructor
    · rintro ⟨γ, x⟩ ⟨δ, y⟩ he
      have he' : (γ, (x : V)) = (δ, (y : V)) := h.symm.injective he
      exact Prod.ext (Prod.ext_iff.1 he').1 (Subtype.ext (Prod.ext_iff.1 he').2)
    · intro a
      exact ⟨((h a).1, ⟨(h a).2, trivial⟩), h.symm_apply_apply a⟩
  src_grp _ γ x := by simp
  tgt_grp _ γ x := by
    simp only [Homeomorph.apply_symm_apply]; rfl
  grp_mul _ γ δ x y _ _ := by simp
  trans_section := by
    rintro _ _ _ ⟨γ, rfl⟩
    exact ⟨fun x => h.symm (γ, x),
      h.symm.continuous.comp (continuous_const.prodMk continuous_subtype_val),
      fun x => ⟨by simp, by simp only [Homeomorph.apply_symm_apply]; rfl⟩⟩
  section_trans _ _ a := by
    refine ⟨_, ⟨(h a).1, rfl⟩, fun x => h.symm ((h a).1, x),
      h.symm.continuous.comp (continuous_const.prodMk continuous_subtype_val),
      fun x => ⟨by simp, by simp only [Homeomorph.apply_symm_apply]; rfl⟩,
      ⟨(h a).2, trivial⟩, h.symm_apply_apply a⟩

/-- the quotient of a vector space by a finite linear group, as an orbifold -/
def qOrbifold : Orbifold (fun _ : ι => G) (fun _ _ => G × V) V (Quotient (qS ρ)) where
  toOrbifoldAtlas := qAtlas ρ ι
  groupoid := qGroupoid ρ (Homeomorph.refl _) ι

end arrows

end one

variable {B F : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup F] [NormedSpace ℂ F] (ρ : G →* (B ≃L[ℂ] B)) (σ : G →* (F ≃L[ℂ] F))

/-- diagonal representation -/
def qD : G →* ((B × F) ≃L[ℂ] (B × F)) where
  toFun γ := (ρ γ).prodCongr (σ γ)
  map_one' := by ext p <;> simp only [map_one] <;> rfl
  map_mul' γ δ := by ext p <;> simp only [map_mul] <;> rfl

/-- the charts of `(B × F) / G → B / G` -/
def qBundleAtlas (ι : Type*) [Nonempty ι] :
    OrbiBundleAtlas (qAtlas ρ ι) F (Quotient (qS (qD ρ σ))) where
  total := qAtlas (qD ρ σ) ι
  proj := Quotient.lift (fun p : B × F => Quotient.mk (qS ρ) p.1) (by
    rintro p _ ⟨γ, rfl⟩
    exact Quotient.sound ⟨γ, rfl⟩)
  dom_eq _ := Set.univ_prod_univ.symm
  proj_chart _ _ _ := rfl
  full _ e _ := by
    obtain ⟨p, rfl⟩ := Quotient.exists_rep e
    exact ⟨p, trivial, rfl⟩
  act_lift _ γ := ⟨Set.univ_prod_univ.symm, fun _ => σ γ, fun _ _ _ => rfl⟩
  trans_lift := by
    rintro _ _ _ ⟨γ, rfl⟩
    exact ⟨_, ⟨γ, rfl⟩, Set.univ_prod_univ.symm, fun _ => σ γ, fun _ _ _ => rfl⟩

variable [TopologicalSpace G] [DiscreteTopology G]

/-- `(B × F) / G → B / G` is a holomorphic orbifold bundle; the arrow `(γ, x)` acts on the fibre
by `σ γ` -/
def qBundle (ι : Type*) [Nonempty ι] :
    OrbiBundle (qOrbifold ρ ι) F (Quotient (qS (qD ρ σ))) where
  toOrbiBundleAtlas := qBundleAtlas ρ σ ι
  lin _ _ a := σ a.1
  lin_unit _ x v := by change σ 1 v = v; rw [map_one]; rfl
  lin_comp _ _ _ b a _ v := by change σ (b.1 * a.1) v = σ b.1 (σ a.1 v); rw [map_mul]; rfl
  lin_holomorphic _ _ e _ := by
    intro x hx
    have hc : ContinuousAt (fun y => (e.symm y).1) x :=
      continuous_fst.continuousAt.comp (e.symm.continuousAt hx)
    have hev : ∀ᶠ y in nhds x, (e.symm y).1 = (e.symm x).1 :=
      hc.eventually ((isOpen_discrete {(e.symm x).1}).mem_nhds rfl)
    refine ContDiffAt.contDiffWithinAt ?_
    refine (contDiffAt_const (c := (σ (e.symm x).1 : F →L[ℂ] F))).congr_of_eventuallyEq ?_
    filter_upwards [hev] with y hy
    rw [hy]
  totalGroupoid := qGroupoid (qD ρ σ) (Homeomorph.prodAssoc G B F) ι
  src_total _ _ _ _ := rfl
  tgt_total _ _ _ _ := rfl
  unit_total _ _ _ _ := rfl
  inv_total _ _ _ _ := rfl
  comp_total _ _ _ _ _ _ _ _ := rfl
  grp_total _ _ _ _ _ := rfl

/-- all hypotheses of the orbifold theorem hold for quotients by finite linear groups -/
theorem quotient_example [FiniteDimensional ℂ B] [FiniteDimensional ℂ F]
    (ι : Type*) [Nonempty ι] :
    ∃ Θ : (qBundle ρ σ ι).total.Form (Module.finrank ℂ F * 2),
      OrbiBundleAtlas.IsThom Θ ∧ Θ.IsOfType (Module.finrank ℂ F) (Module.finrank ℂ F) := by
  have := qS_t2 ρ
  have := qS_sigma ρ
  exact (orb_final (qBundle ρ σ ι).toOrbiBundleAtlas).1

/-- the group `{1, -1}` acting on `ℂ` by signs -/
def sgn : ℤˣ →* (ℂ ≃L[ℂ] ℂ) := ContinuousLinearEquiv.smulLeft

/-- A noneffective example with two charts: `{1, -1}` acts trivially on the base `ℂ` and by signs on
the fibre `ℂ`. All hypotheses of the second part of `main` hold, the group is nontrivial, it acts
nontrivially on the fibre, and the rank is one. -/
theorem sign_example :
    ∃ (X T : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace T) (_ : T2Space X)
      (_ : SigmaCompactSpace X) (_ : Nonempty X)
      (O : Orbifold (fun _ : Bool => ℤˣ) (fun _ _ => ℤˣ × ℂ) ℂ X) (E : OrbiBundle O ℂ T),
      Nontrivial ℤˣ ∧ Module.finrank ℂ ℂ = 1 ∧
      (∀ i γ, ∀ x ∈ O.dom i, O.act i γ x = x) ∧
      (∀ i (x : O.dom i) v, E.lin i i (O.groupoid.grp i (-1) x) v = -v) ∧
      ∃ Θ : E.total.Form (Module.finrank ℂ ℂ * 2),
        OrbiBundleAtlas.IsThom Θ ∧ Θ.IsOfType (Module.finrank ℂ ℂ) (Module.finrank ℂ ℂ) := by
  refine ⟨_, _, inferInstance, inferInstance, qS_t2 (1 : ℤˣ →* (ℂ ≃L[ℂ] ℂ)), qS_sigma _,
    ⟨Quotient.mk _ 0⟩, qOrbifold 1 Bool, qBundle 1 sgn Bool, ⟨1, -1, by decide⟩,
    Module.finrank_self ℂ, fun _ _ _ _ => rfl, fun _ _ v => ?_, quotient_example 1 sgn Bool⟩
  change (-1 : ℤˣ) • v = -v
  rw [Units.neg_smul, one_smul]

end quotients
end P
end

/-! ### Refinements which the source does not ask for

`main` contains only the questions of the source. The theorems here record the additional
information, for every Hermitian metric. -/
section
namespace P
section refinements
open OMA.S_mo_244249

/-- The refined statement: in addition to `main`, Hermitian metrics exist, the Mathai-Quillen form
vanishes nowhere, and it has compact vertical support exactly if the rank is zero or the base is
empty. `main` is a weakening of this. -/
theorem main_refined :
    (∀ {B F X : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
      [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
      [TopologicalSpace X] [ChartedSpace B X] [IsManifold 𝓘(ℂ, B) ω X]
      [T2Space X] [SigmaCompactSpace X]
      (E : X → Type*) [TopologicalSpace (TotalSpace F E)]
      [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)]
      [FiberBundle F E] [VectorBundle ℂ F E] [ContMDiffVectorBundle ω F E 𝓘(ℂ, B)],
      (∃ Θ : Form (J B F) (TotalSpace F E) (Module.finrank ℂ F * 2),
        Θ.IsThom ∧ Θ.IsOfType (Module.finrank ℂ F) (Module.finrank ℂ F)) ∧
      Nonempty (HermitianMetric B F E) ∧
      ∀ h : HermitianMetric B F E,
        ∃ Θ : Form (J B F) (TotalSpace F E) (Module.finrank ℂ F * 2),
          (∀ p w, Θ p w = mathaiQuillen h p w) ∧ Θ.IsNormalizedClosed ∧
          Θ.IsOfType (Module.finrank ℂ F) (Module.finrank ℂ F) ∧
          Θ.IsRapidlyDecreasing ∧ (∀ p, Θ p ≠ 0) ∧
          (Θ.IsThom ↔ Module.finrank ℂ F = 0 ∨ IsEmpty X)) ∧
    (∀ {ι : Type*} {Γ : ι → Type*} [∀ i, Group (Γ i)] [∀ i, Finite (Γ i)]
      {A : ι → ι → Type*} [∀ i j, TopologicalSpace (A i j)]
      {B F X T : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
      [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
      [TopologicalSpace X] [T2Space X] [SigmaCompactSpace X] [TopologicalSpace T]
      (O : Orbifold Γ A B X) (E : OrbiBundle O F T),
      (∃ Θ : E.total.Form (Module.finrank ℂ F * 2),
        OrbiBundleAtlas.IsThom Θ ∧ Θ.IsOfType (Module.finrank ℂ F) (Module.finrank ℂ F)) ∧
      Nonempty (OrbiBundleAtlas.HermitianMetric E.toOrbiBundleAtlas) ∧
      ∀ h : OrbiBundleAtlas.HermitianMetric E.toOrbiBundleAtlas,
        ∃ Θ : E.total.Form (Module.finrank ℂ F * 2),
          (∀ i, ∀ p ∈ E.total.dom i, ∀ w, Θ.toFun i p w = h.mathaiQuillen i p w) ∧
          OrbiBundleAtlas.IsNormalizedClosed Θ ∧
          Θ.IsOfType (Module.finrank ℂ F) (Module.finrank ℂ F) ∧
          OrbiBundleAtlas.IsRapidlyDecreasing Θ ∧ (∀ i, ∀ p ∈ E.total.dom i, Θ.toFun i p ≠ 0) ∧
          (OrbiBundleAtlas.IsThom Θ ↔ Module.finrank ℂ F = 0 ∨ IsEmpty X)) := by
  refine ⟨?_, ?_⟩
  · intro B F X _ _ _ _ _ _ _ _ _ _ _ E _ _ _ _ _ _ _
    exact mfd_final
  · intro ι Γ _ _ A _ B F X T _ _ _ _ _ _ _ _ _ _ O E
    exact orb_final E.toOrbiBundleAtlas

section mfd
variable {B F X : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace B X] [IsManifold 𝓘(ℂ, B) ω X]
  [T2Space X] [SigmaCompactSpace X]
  {E : X → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle ℂ F E] [ContMDiffVectorBundle ω F E 𝓘(ℂ, B)]

/-- all properties, for any form given by the Mathai-Quillen formula -/
theorem mfd_all (h : HermitianMetric B F E)
    (Θ : Form (J B F) (TotalSpace F E) (Module.finrank ℂ F * 2))
    (hΘ : ∀ p w, Θ p w = mathaiQuillen h p w) :
    Θ.IsRapidThom ∧ Θ.IsOfType (Module.finrank ℂ F) (Module.finrank ℂ F) ∧ (∀ p, Θ p ≠ 0) ∧
      (Θ.IsThom ↔ Module.finrank ℂ F = 0 ∨ IsEmpty X) := by
  obtain ⟨Θ', h1, n, t, r, z, c⟩ := mfd_final.2.2 h
  have he : Θ' = Θ := by
    funext p
    ext w
    exact (h1 p w).trans (hΘ p w).symm
  rw [← he]
  exact ⟨⟨n, r⟩, t, z, c⟩

/-- the Mathai-Quillen form of any Hermitian metric vanishes at no point -/
theorem mfd_nonvanishing (h : HermitianMetric B F E)
    (Θ : Form (J B F) (TotalSpace F E) (Module.finrank ℂ F * 2))
    (hΘ : ∀ p w, Θ p w = mathaiQuillen h p w) (p : TotalSpace F E) : Θ p ≠ 0 :=
  (mfd_all h Θ hΘ).2.2.1 p

/-- the Mathai-Quillen form of any Hermitian metric has compact vertical support if and only if
the rank is zero or the base is empty -/
theorem mfd_support_iff (h : HermitianMetric B F E)
    (Θ : Form (J B F) (TotalSpace F E) (Module.finrank ℂ F * 2))
    (hΘ : ∀ p w, Θ p w = mathaiQuillen h p w) :
    Θ.IsThom ↔ Module.finrank ℂ F = 0 ∨ IsEmpty X :=
  (mfd_all h Θ hΘ).2.2.2

variable (B F E) in
/-- the weaker reading of the metric quantifier, "for some Hermitian metric" -/
theorem mfd_some_metric : ∃ (h : HermitianMetric B F E)
    (Θ : Form (J B F) (TotalSpace F E) (Module.finrank ℂ F * 2)),
    (∀ p w, Θ p w = mathaiQuillen h p w) ∧ Θ.IsRapidThom ∧
      Θ.IsOfType (Module.finrank ℂ F) (Module.finrank ℂ F) := by
  obtain ⟨-, ⟨h⟩, H⟩ := mfd_final (B := B) (F := F) (EB := E)
  obtain ⟨Θ, h1, n, t, r, -⟩ := H h
  exact ⟨h, Θ, h1, ⟨n, r⟩, t⟩

end mfd

section orb
variable {ι : Type*} {Γ : ι → Type*} [∀ i, Group (Γ i)] [∀ i, Finite (Γ i)]
  {B F X T : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [T2Space X] [SigmaCompactSpace X] [TopologicalSpace T]
  {O : OrbifoldAtlas Γ B X} {E : OrbiBundleAtlas O F T}

/-- all properties, for any form given on the charts by the Mathai-Quillen formula -/
theorem orb_all (h : OrbiBundleAtlas.HermitianMetric E)
    (Θ : E.total.Form (Module.finrank ℂ F * 2))
    (hΘ : ∀ i, ∀ p ∈ E.total.dom i, ∀ w, Θ.toFun i p w = h.mathaiQuillen i p w) :
    OrbiBundleAtlas.IsRapidThom Θ ∧ Θ.IsOfType (Module.finrank ℂ F) (Module.finrank ℂ F) ∧
      (∀ i, ∀ p ∈ E.total.dom i, Θ.toFun i p ≠ 0) ∧
      (OrbiBundleAtlas.IsThom Θ ↔ Module.finrank ℂ F = 0 ∨ IsEmpty X) := by
  obtain ⟨Θ', h1, n, t, r, z, c⟩ := (orb_final E).2.2 h
  -- replace the values outside the charts, which play no role
  have he : ∀ i, ∀ p ∈ E.total.dom i, Θ'.toFun i p = Θ.toFun i p := by
    intro i p hp
    ext w
    exact (h1 i p hp w).trans (hΘ i p hp w).symm
  have hfib : ∀ i, ∀ y ∈ O.dom i, ∀ v : F, (y, v) ∈ E.total.dom i := by
    intro i y hy v
    rw [E.dom_eq]
    exact ⟨hy, trivial⟩
  have hev : ∀ i, ∀ p ∈ E.total.dom i, Θ.toFun i =ᶠ[nhds p] Θ'.toFun i := by
    intro i p hp
    filter_upwards [(E.total.isOpen_dom i).mem_nhds hp] with q hq using (he i q hq).symm
  have n' : OrbiBundleAtlas.IsNormalizedClosed Θ := by
    refine ⟨fun i => (n.smooth i).congr fun p hp => (he i p hp).symm, fun i p hp => ?_, ?_⟩
    · rw [extDeriv, (hev i p hp).fderiv_eq]
      exact n.closed i p hp
    · intro i y hy b
      refine Eq.trans ?_ (n.integral i y hy b)
      unfold OrbiBundleAtlas.fibreIntegral
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      exact (DFunLike.congr_fun (he i _ (hfib i y hy _)) _).symm
  refine ⟨⟨n', ?_⟩, ?_, ?_, ?_⟩
  · intro i N hN hc a l
    obtain ⟨C, hC⟩ := r i N hN hc a l
    refine ⟨C, fun y hy v => ?_⟩
    rw [((hev i (y, v) (hfib i y (hN hy) v)).iteratedFDeriv ℝ a).eq_of_nhds]
    exact hC y hy v
  · intro i p hp a w
    rw [← he i p hp]
    exact t i p hp a w
  · intro i p hp
    rw [← he i p hp]
    exact z i p hp
  · rw [← c]
    constructor
    · intro H
      refine ⟨n, fun K hK => ?_⟩
      obtain ⟨L, hL, hL'⟩ := H.support K hK
      exact ⟨L, hL, fun i p hp h2 h3 => (he i p hp).trans (hL' i p hp h2 h3)⟩
    · intro H
      refine ⟨n', fun K hK => ?_⟩
      obtain ⟨L, hL, hL'⟩ := H.support K hK
      exact ⟨L, hL, fun i p hp h2 h3 => (he i p hp).symm.trans (hL' i p hp h2 h3)⟩

/-- the Mathai-Quillen form of any Hermitian metric on an orbifold bundle vanishes at no point -/
theorem orb_nonvanishing (h : OrbiBundleAtlas.HermitianMetric E)
    (Θ : E.total.Form (Module.finrank ℂ F * 2))
    (hΘ : ∀ i, ∀ p ∈ E.total.dom i, ∀ w, Θ.toFun i p w = h.mathaiQuillen i p w) :
    ∀ i, ∀ p ∈ E.total.dom i, Θ.toFun i p ≠ 0 :=
  (orb_all h Θ hΘ).2.2.1

/-- the Mathai-Quillen form of any Hermitian metric on an orbifold bundle has compact vertical
support if and only if the rank is zero or the base is empty -/
theorem orb_support_iff (h : OrbiBundleAtlas.HermitianMetric E)
    (Θ : E.total.Form (Module.finrank ℂ F * 2))
    (hΘ : ∀ i, ∀ p ∈ E.total.dom i, ∀ w, Θ.toFun i p w = h.mathaiQuillen i p w) :
    OrbiBundleAtlas.IsThom Θ ↔ Module.finrank ℂ F = 0 ∨ IsEmpty X :=
  (orb_all h Θ hΘ).2.2.2

variable (E) in
/-- the weaker reading of the metric quantifier, "for some Hermitian metric", on orbifolds -/
theorem orb_some_metric : ∃ (h : OrbiBundleAtlas.HermitianMetric E)
    (Θ : E.total.Form (Module.finrank ℂ F * 2)),
    (∀ i, ∀ p ∈ E.total.dom i, ∀ w, Θ.toFun i p w = h.mathaiQuillen i p w) ∧
      OrbiBundleAtlas.IsRapidThom Θ ∧
      Θ.IsOfType (Module.finrank ℂ F) (Module.finrank ℂ F) := by
  obtain ⟨-, ⟨h⟩, H⟩ := orb_final E
  obtain ⟨Θ, h1, n, t, r, -⟩ := H h
  exact ⟨h, Θ, h1, ⟨n, r⟩, t⟩

end orb
end refinements
end P
end

end

open OMA.S_mo_244249

/-- The questions of the source, a weakening of the refined statement
`P.main_refined`, deduced from the same two theorems `P.mfd_final` and `P.orb_final`. -/
theorem OMA.solution : type_of% @OMA.S_mo_244249.main := by
  refine ⟨?_, ?_⟩
  · intro B F X _ _ _ _ _ _ _ _ _ _ _ E _ _ _ _ _ _ _
    refine ⟨(P.mfd_final (F := F) (EB := E)).1, fun h => ?_⟩
    obtain ⟨Θ, h1, n, t, r, -, -⟩ := (P.mfd_final (F := F) (EB := E)).2.2 h
    exact ⟨Θ, h1, ⟨n, r⟩, t⟩
  · intro ι Γ _ _ A _ B F X T _ _ _ _ _ _ _ _ _ _ O E
    refine ⟨(P.orb_final E.toOrbiBundleAtlas).1, fun h => ?_⟩
    obtain ⟨Θ, h1, n, t, r, -, -⟩ := (P.orb_final E.toOrbiBundleAtlas).2.2 h
    exact ⟨Θ, h1, ⟨n, r⟩, t⟩
