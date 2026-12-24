import OMAStatements.S_mo_476796

open OMA.S_mo_476796

namespace OMA.P_mo_476796

abbrev E := gen .e
abbrev F := gen .f
abbrev K := gen .k
abbrev L := gen .kinv
abbrev X := E * L
abbrev Z := E * F - (1 / 9 : ℚ) • (F * E)

lemma kl : K * L = 1 := by
  simpa only [gen, map_mul, map_one] using RingQuot.mkAlgHom_rel ℚ Relations.k_kinv
lemma lk : L * K = 1 := by
  simpa only [gen, map_mul, map_one] using RingQuot.mkAlgHom_rel ℚ Relations.kinv_k
lemma ke : K * E = (9 : ℚ) • (E * K) := by
  simpa only [gen, map_mul, map_smul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat] using
    RingQuot.mkAlgHom_rel ℚ Relations.k_e
lemma kf : K * F = (1 / 9 : ℚ) • (F * K) := by
  simpa only [gen, map_mul, map_smul] using RingQuot.mkAlgHom_rel ℚ Relations.k_f
lemma ef : E * F = F * E + (3 / 8 : ℚ) • (K - L) := by
  have h : E * F - F * E = (3 / 8 : ℚ) • (K - L) := by
    simpa only [gen, map_mul, map_sub, map_smul] using RingQuot.mkAlgHom_rel ℚ Relations.e_f
  rw [← h]
  abel

lemma le : L * E = (1 / 9 : ℚ) • (E * L) := by
  have h := congrArg (fun q : QuantumGroup => L * q * L) ke
  simp only [← mul_assoc, lk, one_mul, mul_smul_comm, smul_mul_assoc] at h
  have h' : E * L = (9 : ℚ) • (L * E) := by
    simpa only [mul_assoc, kl, mul_one] using h
  rw [h', smul_smul]
  norm_num
lemma lf : L * F = (9 : ℚ) • (F * L) := by
  have h := congrArg (fun q : QuantumGroup => L * q * L) kf
  simp only [← mul_assoc, lk, one_mul, mul_smul_comm, smul_mul_assoc] at h
  have h' : F * L = (1 / 9 : ℚ) • (L * F) := by
    simpa only [mul_assoc, kl, mul_one] using h
  rw [h', smul_smul]
  norm_num

lemma kl' (q : QuantumGroup) : K * (L * q) = q := by rw [← mul_assoc, kl, one_mul]
lemma lk' (q : QuantumGroup) : L * (K * q) = q := by rw [← mul_assoc, lk, one_mul]
lemma ke' (q : QuantumGroup) : K * (E * q) = (9 : ℚ) • (E * (K * q)) := by
  rw [← mul_assoc, ke, smul_mul_assoc, mul_assoc]
lemma kf' (q : QuantumGroup) : K * (F * q) = (1 / 9 : ℚ) • (F * (K * q)) := by
  rw [← mul_assoc, kf, smul_mul_assoc, mul_assoc]
lemma le' (q : QuantumGroup) : L * (E * q) = (1 / 9 : ℚ) • (E * (L * q)) := by
  rw [← mul_assoc, le, smul_mul_assoc, mul_assoc]
lemma lf' (q : QuantumGroup) : L * (F * q) = (9 : ℚ) • (F * (L * q)) := by
  rw [← mul_assoc, lf, smul_mul_assoc, mul_assoc]
lemma ef' (q : QuantumGroup) : E * (F * q) = F * (E * q) + (3 / 8 : ℚ) • (K * q - L * q) := by
  rw [← mul_assoc, ef, add_mul, smul_mul_assoc, sub_mul, mul_assoc]

lemma normRules :
    (K * L = 1) ∧ (L * K = 1) ∧
    (K * E = (9 : ℚ) • (E * K)) ∧ (K * F = (1 / 9 : ℚ) • (F * K)) ∧
    (L * E = (1 / 9 : ℚ) • (E * L)) ∧ (L * F = (9 : ℚ) • (F * L)) ∧
    (E * F = F * E + (3 / 8 : ℚ) • (K - L)) ∧
    (∀ q, K * (L * q) = q) ∧ (∀ q, L * (K * q) = q) ∧
    (∀ q, K * (E * q) = (9 : ℚ) • (E * (K * q))) ∧
    (∀ q, K * (F * q) = (1 / 9 : ℚ) • (F * (K * q))) ∧
    (∀ q, L * (E * q) = (1 / 9 : ℚ) • (E * (L * q))) ∧
    (∀ q, L * (F * q) = (9 : ℚ) • (F * (L * q))) ∧
    (∀ q, E * (F * q) = F * (E * q) + (3 / 8 : ℚ) • (K * q - L * q)) :=
  ⟨kl, lk, ke, kf, le, lf, ef, kl', lk', ke', kf', le', lf', ef'⟩

lemma adjL (g : Generator) : adj g L =
    match g with
    | .e => (8 / 9 : ℚ) • X
    | .f => (-8 : ℚ) • F
    | _ => L := by
  cases g <;> change _ = _ <;>
    simp only [adj, X, mul_assoc, mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc,
      mul_smul_comm, normRules, one_mul, mul_one] <;> module

lemma adjX (g : Generator) : adj g X =
    match g with
    | .e => 0
    | .f => (-9 : ℚ) • Z
    | .k => (9 : ℚ) • X
    | .kinv => (1 / 9 : ℚ) • X := by
  cases g <;>
    simp only [adj, X, Z, mul_assoc, mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc,
      mul_smul_comm, normRules,
      one_mul, mul_one] <;> module

lemma adjF (g : Generator) : adj g F =
    match g with
    | .e => Z
    | .f => 0
    | .k => (1 / 9 : ℚ) • F
    | .kinv => (9 : ℚ) • F := by
  cases g <;>
    simp only [adj, Z, mul_assoc, mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc,
      mul_smul_comm, normRules,
      one_mul, mul_one] <;> module

lemma adjZ (g : Generator) : adj g Z =
    match g with
    | .e => (-10 / 27 : ℚ) • X
    | .f => (10 / 3 : ℚ) • F
    | _ => Z := by
  cases g <;>
    simp only [adj, Z, X, mul_assoc, mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc,
      mul_smul_comm, normRules,
      one_mul, mul_one, smul_sub, smul_add] <;> module

def gens : Set QuantumGroup := {L, X, F, Z}
abbrev V := Submodule.span ℚ gens

lemma stable (g : Generator) (x : QuantumGroup) (hx : x ∈ V) : adj g x ∈ V := by
  have hL : L ∈ V := Submodule.subset_span (by simp [gens])
  have hX : X ∈ V := Submodule.subset_span (by simp [gens])
  have hF : F ∈ V := Submodule.subset_span (by simp [gens])
  have hZ : Z ∈ V := Submodule.subset_span (by simp [gens])
  induction hx using Submodule.span_induction with
  | mem x hx =>
    simp only [gens, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> cases g <;>
      simp only [adjL, adjX, adjF, adjZ] <;>
      first | assumption | exact Submodule.zero_mem _ | apply Submodule.smul_mem <;> assumption
  | zero => cases g <;> simp [adj]
  | add x y hx hy ihx ihy =>
    have h : adj g (x + y) = adj g x + adj g y := by
      cases g <;> simp only [adj, mul_add, add_mul, mul_sub, sub_mul] <;> abel
    rw [h]
    exact Submodule.add_mem _ ihx ihy
  | smul a x hx ih =>
    have h : adj g (a • x) = a • adj g x := by
      cases g <;> simp only [adj, mul_smul_comm, smul_mul_assoc, smul_sub, sub_mul]
    rw [h]
    exact Submodule.smul_mem _ _ ih

def mats : Generator → Matrix (Fin 3) (Fin 3) ℚ
  | .e => !![0,1,0; 0,0,0; 0,0,0]
  | .f => !![0,0,0; 1,0,0; 0,0,0]
  | .k => !![3,0,0; 0,1/3,0; 0,0,1]
  | .kinv => !![1/3,0,0; 0,3,0; 0,0,1]

def repr : QuantumGroup →ₐ[ℚ] Matrix (Fin 3) (Fin 3) ℚ :=
  RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ mats, by
    intro a b h
    cases h <;> simp only [freeGen, map_mul, map_one, map_sub, map_smul,
      map_nsmul, FreeAlgebra.lift_ι_apply] <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [mats, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]⟩

@[simp] lemma repr_gen (g : Generator) : repr (gen g) = mats g := by
  simp [repr, gen, freeGen]

def test (x : QuantumGroup) : ℚ :=
  repr x 0 0 + 9 * repr x 1 1 - (82 / 3) * repr x 2 2

lemma testV (x : QuantumGroup) (hx : x ∈ V) : test x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    simp only [gens, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      norm_num [test, X, Z, mats, Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  | zero => simp [test]
  | add x y hx hy ihx ihy =>
    simp only [test, map_add, Matrix.add_apply] at *
    linarith
  | smul a x hx ih =>
    simp only [test, map_smul, Matrix.smul_apply, smul_eq_mul] at *
    linear_combination a * ih

end OMA.P_mo_476796

open OMA.P_mo_476796

theorem OMA.solution : type_of% @OMA.S_mo_476796.main := by
  have h : Cyclic ≤ V := sInf_le ⟨Submodule.subset_span (by simp [gens]), stable⟩
  haveI : Module.Finite ℚ V := Module.Finite.span_of_finite ℚ (by simp [gens])
  refine ⟨Submodule.finiteDimensional_of_le h, fun hk => ?_⟩
  have ht := testV K (h hk)
  norm_num [test, mats, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at ht
