import OMAStatements.S_mo_259162

open OMA.S_mo_259162 Matrix

namespace OMA.Cex

noncomputable section

abbrev P := poincare 1
abbrev M3 := Matrix (Idx 1) (Idx 1) ℝ
abbrev iS : Idx 1 := Sum.inl (Sum.inl 0)
abbrev iT : Idx 1 := Sum.inl (Sum.inr 0)
abbrev iA : Idx 1 := Sum.inr ()

lemma facts (A : M3) (h : A ∈ poincare 1) :
    (∀ j, A iA j = 0) ∧ A iS iS = 0 ∧ A iT iT = 0 ∧ A iT iS = A iS iT := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_⟩
  change A.toBlocks₁₁ ∈ skewAdjointMatricesLieSubalgebra _ at h2
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at h2
  have e := fun i j => congrFun (congrFun h2 i) j
  have a := e (Sum.inl 0) (Sum.inl 0)
  have b := e (Sum.inr 0) (Sum.inr 0)
  have c := e (Sum.inl 0) (Sum.inr 0)
  simp [LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.mul_apply, Fintype.sum_sum_type,
    Matrix.toBlocks₁₁, Matrix.diagonal] at a b c
  refine ⟨by linarith, by linarith, by linarith⟩

def bst (A : P) : ℝ := (A : M3) iS iT
def tu (A : P) : ℝ := ((A : M3) iS iA + (A : M3) iT iA) / 2
def tv (A : P) : ℝ := ((A : M3) iS iA - (A : M3) iT iA) / 2

lemma mulE (A B : P) (i j : Idx 1) : ((A : M3) * (B : M3)) i j =
    (A : M3) i iS * (B : M3) iS j + (A : M3) i iT * (B : M3) iT j + (A : M3) i iA * (B : M3) iA j := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

lemma bst_lie (A B : P) : bst ⁅A, B⁆ = 0 := by
  obtain ⟨a1, a2, a3, a4⟩ := facts A A.2
  obtain ⟨b1, b2, b3, b4⟩ := facts B B.2
  simp only [bst, LieSubalgebra.coe_bracket]
  change ((A : M3) * B - B * A) iS iT = 0
  rw [Matrix.sub_apply, mulE, mulE]; simp [a1, a2, a3, b1, b2, b3]

lemma tu_lie (A B : P) : tu ⁅A, B⁆ = bst A * tu B - bst B * tu A := by
  obtain ⟨a1, a2, a3, a4⟩ := facts A A.2
  obtain ⟨b1, b2, b3, b4⟩ := facts B B.2
  simp only [tu, bst, LieSubalgebra.coe_bracket]
  change (((A : M3) * B - B * A) iS iA + ((A : M3) * B - B * A) iT iA) / 2 = _
  rw [Matrix.sub_apply, Matrix.sub_apply, mulE, mulE, mulE, mulE]
  simp [a1, a2, a3, a4, b1, b2, b3, b4]; ring

lemma tv_lie (A B : P) : tv ⁅A, B⁆ = -(bst A * tv B - bst B * tv A) := by
  obtain ⟨a1, a2, a3, a4⟩ := facts A A.2
  obtain ⟨b1, b2, b3, b4⟩ := facts B B.2
  simp only [tv, bst, LieSubalgebra.coe_bracket]
  change (((A : M3) * B - B * A) iS iA - ((A : M3) * B - B * A) iT iA) / 2 = _
  rw [Matrix.sub_apply, Matrix.sub_apply, mulE, mulE, mulE, mulE]
  simp [a1, a2, a3, a4, b1, b2, b3, b4]; ring

def S3 : Type := Fin 3 → ℝ
instance : AddCommGroup S3 := Pi.addCommGroup
instance : Module ℝ S3 := Pi.module _ _ _
instance : FiniteDimensional ℝ S3 := inferInstanceAs (FiniteDimensional ℝ (Fin 3 → ℝ))

lemma S3add (s t : S3) (i : Fin 3) : (s + t) i = s i + t i := rfl
lemma S3zero (i : Fin 3) : (0 : S3) i = 0 := rfl
lemma S3smul (c : ℝ) (s : S3) (i : Fin 3) : (c • s) i = c * s i := rfl

lemma bst_add (A B : P) : bst (A + B) = bst A + bst B := rfl
lemma tu_add (A B : P) : tu (A + B) = tu A + tu B := by simp [tu]; ring
lemma tv_add (A B : P) : tv (A + B) = tv A + tv B := by simp [tv]; ring
lemma bst_smul (c : ℝ) (A : P) : bst (c • A) = c * bst A := rfl
lemma tu_smul (c : ℝ) (A : P) : tu (c • A) = c * tu A := by simp [tu]; ring
lemma tv_smul (c : ℝ) (A : P) : tv (c • A) = c * tv A := by simp [tv]; ring

def act (A : P) (s : S3) : S3 :=
  (![bst A / 2 * s 0, -(3/2) * bst A * s 1,
    -(bst A / 2) * s 2 + 2 * tu A * s 1 - tv A * s 0] : Fin 3 → ℝ)

lemma act0 (A : P) (s : S3) : act A s 0 = bst A / 2 * s 0 := rfl
lemma act1 (A : P) (s : S3) : act A s 1 = -(3/2) * bst A * s 1 := rfl
lemma act2 (A : P) (s : S3) : act A s 2 =
  -(bst A / 2) * s 2 + 2 * tu A * s 1 - tv A * s 0 := rfl

lemma S3ext (s t : S3) (h0 : s 0 = t 0) (h1 : s 1 = t 1) (h2 : s 2 = t 2) : s = t := by
  funext i; fin_cases i <;> assumption

instance modI : LieRingModule P S3 where
  bracket := act
  add_lie A B s := by
    show act _ _ = act _ _ + act _ _
    apply S3ext <;> simp only [S3add, act0, act1, act2, bst_add, tu_add, tv_add] <;> ring
  lie_add A s t := by
    show act _ _ = act _ _ + act _ _
    apply S3ext <;> simp only [S3add, act0, act1, act2] <;> ring
  leibniz_lie A B s := by
    show act A (act B s) = act ⁅A, B⁆ s + act B (act A s)
    apply S3ext <;> simp only [S3add, act0, act1, act2, bst_lie, tu_lie, tv_lie] <;> ring

instance modL : LieModule ℝ P S3 where
  smul_lie c A s := by
    show act _ _ = c • act _ _
    apply S3ext <;> simp only [S3smul, act0, act1, act2, bst_smul, tu_smul, tv_smul] <;> ring
  lie_smul c A s := by
    show act _ _ = c • act _ _
    apply S3ext <;> simp only [S3smul, act0, act1, act2] <;> ring

def em (x t : ℝ) : M3 := fun i j =>
  if j = iA then (if i = iS then x else if i = iT then t else 0) else 0

lemma em_mem (x t : ℝ) : em x t ∈ poincare 1 := by
  refine ⟨fun j => by simp [em], ?_⟩
  have : (em x t).toBlocks₁₁ = 0 := by
    ext i j; simp [Matrix.toBlocks₁₁, em]
  rw [this]; exact zero_mem _

def tr (x t : ℝ) : P := ⟨em x t, em_mem x t⟩

lemma bst_tr (x t : ℝ) : bst (tr x t) = 0 := by simp [bst, tr, em]
lemma tu_tr (x t : ℝ) : tu (tr x t) = (x + t) / 2 := by simp [tu, tr, em]
lemma tv_tr (x t : ℝ) : tv (tr x t) = (x - t) / 2 := by simp [tv, tr, em]

lemma tr_add (a b c d : ℝ) : tr a b + tr c d = tr (a + c) (b + d) := by
  apply Subtype.ext
  change em a b + em c d = em (a + c) (b + d)
  ext i j; simp only [em, Matrix.add_apply]; split_ifs <;> simp

lemma tr_smul (r a b : ℝ) : r • tr a b = tr (r * a) (r * b) := by
  apply Subtype.ext
  change r • em a b = em (r * a) (r * b)
  ext i j; simp only [em, Matrix.smul_apply]; split_ifs <;> simp

lemma tr_congr (a b c d : ℝ) (h1 : a = c) (h2 : b = d) : tr a b = tr c d := by rw [h1, h2]

lemma lie_tr (A : P) (x t : ℝ) : ⁅A, tr x t⁆ = tr (bst A * t) (bst A * x) := by
  obtain ⟨a1, a2, a3, a4⟩ := facts A A.2
  apply Subtype.ext
  change (A : M3) * em x t - em x t * A = em (bst A * t) (bst A * x)
  ext i j
  rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, em, bst, a1, a2, a3, a4, Fin.fin_one_eq_zero]

def gam (s u : S3) : P := tr (s 0 * u 0 + (s 0 * u 1 + s 1 * u 0)) (s 0 * u 0 - (s 0 * u 1 + s 1 * u 0))

def Γ : S3 →ₗ[ℝ] S3 →ₗ[ℝ] P :=
  LinearMap.mk₂ ℝ gam
    (fun a b c => by simp only [gam, tr_add]; apply tr_congr <;> simp only [S3add] <;> ring)
    (fun r a b => by
      simp only [gam, tr_smul]; apply tr_congr <;> simp only [S3smul] <;> ring)
    (fun a b c => by simp only [gam, tr_add]; apply tr_congr <;> simp only [S3add] <;> ring)
    (fun r a b => by
      simp only [gam, tr_smul]; apply tr_congr <;> simp only [S3smul] <;> ring)

lemma sym (a b : S3) : Γ a b = Γ b a := by
  show gam a b = gam b a
  simp only [gam]; apply tr_congr <;> ring

lemma equi (x : P) (a b : S3) : ⁅x, Γ a b⁆ = Γ ⁅x, a⁆ b + Γ a ⁅x, b⁆ := by
  show ⁅x, gam a b⁆ = gam (act x a) b + gam a (act x b)
  simp only [gam, lie_tr, tr_add, act0, act1]
  apply tr_congr <;> ring

lemma jac (a b c : S3) : ⁅Γ a b, c⁆ + ⁅Γ b c, a⁆ + ⁅Γ c a, b⁆ = 0 := by
  show act (gam a b) c + act (gam b c) a + act (gam c a) b = 0
  apply S3ext <;>
    simp only [gam, S3add, act0, act1, act2, bst_tr, tu_tr, tv_tr, S3zero] <;> ring

def e0 : S3 := (![1, 0, 0] : Fin 3 → ℝ)
def e1 : S3 := (![0, 1, 0] : Fin 3 → ℝ)

lemma bad : ⁅Γ e0 e0, e1⁆ ≠ 0 := by
  intro h2
  have h3 := congrFun h2 2
  change act (gam e0 e0) e1 2 = 0 at h3
  rw [act2] at h3
  simp only [gam, bst_tr, tu_tr, tv_tr, S3zero] at h3
  norm_num [e0, e1] at h3

lemma isSE : IsSuperExtension Γ := ⟨sym, equi, jac⟩

end

end OMA.Cex

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_259162.main) := by
  intro h
  exact OMA.Cex.bad (h 1 OMA.Cex.S3 OMA.Cex.Γ OMA.Cex.isSE _ _ _)
