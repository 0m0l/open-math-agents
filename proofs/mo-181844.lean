import OMAStatements.S_mo_181844
import Mathlib

open OMA.S_mo_181844
open scoped Matrix

universe u

section IdempAlgebra

variable {R : Type u} [CommRing R]

private lemma add_mat_apply (P Q : IdempProj R) (i j : Fin (IdempProj.add P Q).n) :
    (IdempProj.add P Q).mat i j =
      Matrix.fromBlocks P.mat 0 0 Q.mat (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := rfl

private lemma mul_mat_apply (P Q : IdempProj R) (i j : Fin (IdempProj.mul P Q).n) :
    (IdempProj.mul P Q).mat i j =
      Matrix.kronecker P.mat Q.mat (finProdFinEquiv.symm i) (finProdFinEquiv.symm j) := rfl

private lemma reindex_mul_eq {a b c a' b' c' : Type*} [Fintype b] [Fintype b']
    (ea : a ≃ a') (eb : b ≃ b') (ec : c ≃ c')
    (A : Matrix a b R) (B : Matrix b c R) :
    Matrix.reindex ea eb A * Matrix.reindex eb ec B = Matrix.reindex ea ec (A * B) := by
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

private lemma mul_kron_eq {a b c d e f : Type*} [Fintype b] [Fintype e]
    (A : Matrix a b R) (B : Matrix b c R) (C : Matrix d e R) (D : Matrix e f R) :
    Matrix.kronecker A C * Matrix.kronecker B D = Matrix.kronecker (A * B) (C * D) := by
  dsimp only [Matrix.kronecker]
  exact (Matrix.mul_kronecker_mul A B C D).symm

private lemma add_kron_eq {a b c d : Type*}
    (A B : Matrix a b R) (C : Matrix c d R) :
    Matrix.kronecker A C + Matrix.kronecker B C = Matrix.kronecker (A + B) C := by
  ext i j; simp [add_mul]

private lemma smul_kron_eq {a b c d : Type*} (r : R)
    (A : Matrix a b R) (C : Matrix c d R) :
    Matrix.kronecker (r • A) C = r • Matrix.kronecker A C := by
  ext i j; simp [mul_assoc]

private lemma kron_smul_eq {a b c d : Type*} (r : R)
    (A : Matrix a b R) (C : Matrix c d R) :
    Matrix.kronecker A (r • C) = r • Matrix.kronecker A C := by
  ext i j; simp [mul_left_comm]

private lemma neg_kron_eq {a b c d : Type*}
    (A : Matrix a b R) (C : Matrix c d R) :
    Matrix.kronecker (-A) C = -Matrix.kronecker A C := by
  ext i j; simp []

private lemma zero_kron_eq {a b c d : Type*}
    (C : Matrix c d R) :
    Matrix.kronecker (0 : Matrix a b R) C = 0 := by
  ext i j; simp []

private lemma proj_equiv_refl (P : IdempProj R) : IdempProj.Equiv P P :=
  ⟨P.mat, P.mat, P.idem, P.idem, P.idem, P.idem, P.idem, P.idem⟩

private lemma proj_equiv_symm {P Q : IdempProj R} (h : IdempProj.Equiv P Q) :
    IdempProj.Equiv Q P := by
  obtain ⟨U, V, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨V, U, h3, h4, h1, h2, h6, h5⟩

private lemma proj_equiv_trans {P Q S : IdempProj R}
    (h1 : IdempProj.Equiv P Q) (h2 : IdempProj.Equiv Q S) :
    IdempProj.Equiv P S := by
  obtain ⟨U₁, V₁, a1, a2, a3, a4, a5, a6⟩ := h1
  obtain ⟨U₂, V₂, b1, b2, b3, b4, b5, b6⟩ := h2
  refine ⟨U₂ * U₁, V₁ * V₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, b1]
  · rw [Matrix.mul_assoc, a2]
  · rw [← Matrix.mul_assoc, a3]
  · rw [Matrix.mul_assoc, b4]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc V₂, b5, a1, a5]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc U₁, a6, b3, b6]

private lemma proj_equiv_of_reindex {P Q : IdempProj R} (σ : Fin P.n ≃ Fin Q.n)
    (h : Q.mat = Matrix.reindex σ σ P.mat) : IdempProj.Equiv P Q := by
  let U : Matrix (Fin Q.n) (Fin P.n) R := Matrix.submatrix P.mat σ.symm id
  let V : Matrix (Fin P.n) (Fin Q.n) R := Matrix.submatrix P.mat id σ.symm
  have hQU : Q.mat * U = U := by
    rw [h, Matrix.reindex_apply]
    ext i j
    simp only [U, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    have := Equiv.sum_comp σ.symm (fun k => P.mat (σ.symm i) k * P.mat k j)
    rw [this]
    simpa [Matrix.mul_apply] using congrFun (congrFun P.idem (σ.symm i)) j
  have hUP : U * P.mat = U := by
    ext i j
    simpa [U, Matrix.mul_apply, Matrix.submatrix_apply] using
      congrFun (congrFun P.idem (σ.symm i)) j
  have hPV : P.mat * V = V := by
    ext i j
    simpa [V, Matrix.mul_apply, Matrix.submatrix_apply] using
      congrFun (congrFun P.idem i) (σ.symm j)
  have hVQ : V * Q.mat = V := by
    rw [h, Matrix.reindex_apply]
    ext i j
    simp only [V, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    have := Equiv.sum_comp σ.symm (fun k => P.mat i k * P.mat k (σ.symm j))
    rw [this]
    simpa [Matrix.mul_apply] using congrFun (congrFun P.idem i) (σ.symm j)
  have hVU : V * U = P.mat := by
    ext i j
    simp only [U, V, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    have := Equiv.sum_comp σ.symm (fun k => P.mat i k * P.mat k j)
    rw [this]
    simpa [Matrix.mul_apply] using congrFun (congrFun P.idem i) j
  have hUV : U * V = Q.mat := by
    rw [h, Matrix.reindex_apply]
    ext i j
    simpa [U, V, Matrix.mul_apply, Matrix.submatrix_apply] using
      congrFun (congrFun P.idem (σ.symm i)) (σ.symm j)
  exact ⟨U, V, hQU, hUP, hPV, hVQ, hVU, hUV⟩

private lemma proj_equiv_add {P₁ P₂ Q₁ Q₂ : IdempProj R}
    (h1 : IdempProj.Equiv P₁ Q₁) (h2 : IdempProj.Equiv P₂ Q₂) :
    IdempProj.Equiv (IdempProj.add P₁ P₂) (IdempProj.add Q₁ Q₂) := by
  obtain ⟨U₁, V₁, a1, a2, a3, a4, a5, a6⟩ := h1
  obtain ⟨U₂, V₂, b1, b2, b3, b4, b5, b6⟩ := h2
  refine ⟨Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks U₁ 0 0 U₂),
          Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks V₁ 0 0 V₂),
          ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    refine (reindex_mul_eq finSumFinEquiv finSumFinEquiv finSumFinEquiv _ _).trans ?_
    congr 1
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, b6]

private lemma proj_equiv_mul {P₁ P₂ Q₁ Q₂ : IdempProj R}
    (h1 : IdempProj.Equiv P₁ Q₁) (h2 : IdempProj.Equiv P₂ Q₂) :
    IdempProj.Equiv (IdempProj.mul P₁ P₂) (IdempProj.mul Q₁ Q₂) := by
  obtain ⟨U₁, V₁, a1, a2, a3, a4, a5, a6⟩ := h1
  obtain ⟨U₂, V₂, b1, b2, b3, b4, b5, b6⟩ := h2
  refine ⟨Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kronecker U₁ U₂),
          Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kronecker V₁ V₂),
          ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    refine (reindex_mul_eq finProdFinEquiv finProdFinEquiv finProdFinEquiv _ _).trans ?_
    congr 1
    rw [mul_kron_eq]
    simp only [a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, b6]

private lemma proj_equiv_of_reindex_eq {P Q : IdempProj R} {α β : Type*}
    (e₁ : α ≃ Fin P.n) (e₂ : β ≃ Fin Q.n) (F : Matrix α α R) (G : Matrix β β R)
    (hP : P.mat = Matrix.reindex e₁ e₁ F) (hQ : Q.mat = Matrix.reindex e₂ e₂ G)
    (τ : α ≃ β) (h : ∀ x y, G x y = F (τ.symm x) (τ.symm y)) : IdempProj.Equiv P Q := by
  refine proj_equiv_of_reindex (e₁.symm.trans (τ.trans e₂)) ?_
  ext i j
  rw [hQ, hP]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_trans_apply,
    Equiv.symm_symm, Equiv.symm_apply_apply]
  exact h (e₂.symm i) (e₂.symm j)

private lemma proj_equiv_add_comm (P Q : IdempProj R) :
    IdempProj.Equiv (IdempProj.add P Q) (IdempProj.add Q P) :=
  proj_equiv_of_reindex_eq finSumFinEquiv finSumFinEquiv _ _ rfl rfl (Equiv.sumComm _ _)
    fun x y => by cases x <;> cases y <;> simp

private lemma proj_equiv_add_assoc (P Q S : IdempProj R) :
    IdempProj.Equiv (IdempProj.add (IdempProj.add P Q) S)
      (IdempProj.add P (IdempProj.add Q S)) := by
  let e1 : (Fin P.n ⊕ Fin Q.n) ⊕ Fin S.n ≃ Fin (IdempProj.add (IdempProj.add P Q) S).n :=
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv
  let e2 : Fin P.n ⊕ (Fin Q.n ⊕ Fin S.n) ≃ Fin (IdempProj.add P (IdempProj.add Q S)).n :=
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
  let F : Matrix ((Fin P.n ⊕ Fin Q.n) ⊕ Fin S.n) ((Fin P.n ⊕ Fin Q.n) ⊕ Fin S.n) R :=
    Matrix.fromBlocks (Matrix.fromBlocks P.mat 0 0 Q.mat) 0 0 S.mat
  let G : Matrix (Fin P.n ⊕ (Fin Q.n ⊕ Fin S.n)) (Fin P.n ⊕ (Fin Q.n ⊕ Fin S.n)) R :=
    Matrix.fromBlocks P.mat 0 0 (Matrix.fromBlocks Q.mat 0 0 S.mat)
  refine proj_equiv_of_reindex_eq e1 e2 F G ?_ ?_ (Equiv.sumAssoc _ _ _) ?_
  · ext i j; rw [add_mat_apply]
    have h : ∀ x y : Fin (IdempProj.add P Q).n ⊕ Fin S.n,
        Matrix.fromBlocks (IdempProj.add P Q).mat 0 0 S.mat x y =
          F (Sum.map finSumFinEquiv.symm id x) (Sum.map finSumFinEquiv.symm id y) := by
      rintro (x | x) (y | y) <;> rfl
    exact h _ _
  · ext i j; rw [add_mat_apply]
    have h : ∀ x y : Fin P.n ⊕ Fin (IdempProj.add Q S).n,
        Matrix.fromBlocks P.mat 0 0 (IdempProj.add Q S).mat x y =
          G (Sum.map id finSumFinEquiv.symm x) (Sum.map id finSumFinEquiv.symm y) := by
      rintro (x | x) (y | y) <;> rfl
    exact h _ _
  · intro x y
    rcases x with x | (x | x) <;> rcases y with y | (y | y) <;>
      simp [F, G, Equiv.sumAssoc]

private lemma proj_equiv_add_zero (P : IdempProj R) :
    IdempProj.Equiv (IdempProj.add P IdempProj.zero) P := by
  have : IsEmpty (Fin (IdempProj.zero : IdempProj R).n) := by change IsEmpty (Fin 0); infer_instance
  exact proj_equiv_of_reindex_eq finSumFinEquiv (Equiv.refl _)
    (Matrix.fromBlocks P.mat 0 0 (IdempProj.zero : IdempProj R).mat) P.mat
    rfl (by ext i j; simp)
    (Equiv.sumEmpty (Fin P.n) (Fin (IdempProj.zero : IdempProj R).n)) fun x y => by simp

private lemma proj_equiv_mul_comm (P Q : IdempProj R) :
    IdempProj.Equiv (IdempProj.mul P Q) (IdempProj.mul Q P) :=
  proj_equiv_of_reindex_eq finProdFinEquiv finProdFinEquiv _ _ rfl rfl (Equiv.prodComm _ _)
    fun x y => by simp [mul_comm]

private lemma proj_equiv_mul_assoc (P Q S : IdempProj R) :
    IdempProj.Equiv (IdempProj.mul (IdempProj.mul P Q) S)
      (IdempProj.mul P (IdempProj.mul Q S)) := by
  let e1 : (Fin P.n × Fin Q.n) × Fin S.n ≃ Fin (IdempProj.mul (IdempProj.mul P Q) S).n :=
    (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv
  let e2 : Fin P.n × (Fin Q.n × Fin S.n) ≃ Fin (IdempProj.mul P (IdempProj.mul Q S)).n :=
    (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv
  let F : Matrix ((Fin P.n × Fin Q.n) × Fin S.n) ((Fin P.n × Fin Q.n) × Fin S.n) R :=
    fun a b => P.mat a.1.1 b.1.1 * Q.mat a.1.2 b.1.2 * S.mat a.2 b.2
  let G : Matrix (Fin P.n × (Fin Q.n × Fin S.n)) (Fin P.n × (Fin Q.n × Fin S.n)) R :=
    fun a b => P.mat a.1 b.1 * (Q.mat a.2.1 b.2.1 * S.mat a.2.2 b.2.2)
  refine proj_equiv_of_reindex_eq e1 e2 F G ?_ ?_ (Equiv.prodAssoc _ _ _) ?_
  · ext i j; rfl
  · ext i j; rfl
  · intro ⟨a, b, c⟩ ⟨d, e, f⟩; simp [F, G, mul_assoc]

private lemma proj_equiv_mul_one (P : IdempProj R) :
    IdempProj.Equiv (IdempProj.mul P IdempProj.one) P := by
  let τ : Fin P.n × Fin 1 ≃ Fin P.n :=
    { toFun := fun x => x.1
      invFun := fun i => (i, 0)
      left_inv := fun ⟨i, j⟩ => Prod.ext rfl (by fin_cases j; rfl)
      right_inv := fun _ => rfl }
  exact proj_equiv_of_reindex_eq (P := IdempProj.mul P IdempProj.one) (Q := P)
    finProdFinEquiv (Equiv.refl _)
    (Matrix.kronecker P.mat (IdempProj.one : IdempProj R).mat) P.mat rfl (by ext i j; simp)
    τ fun x y => by
      change P.mat x y = P.mat (τ.symm x).1 (τ.symm y).1 * (1 : Matrix (Fin 1) (Fin 1) R) (τ.symm x).2 (τ.symm y).2
      change P.mat x y = P.mat x y * (1 : Matrix (Fin 1) (Fin 1) R) 0 0
      simp [Matrix.one_apply]

private lemma proj_equiv_mul_zero (P : IdempProj R) :
    IdempProj.Equiv (IdempProj.mul P IdempProj.zero) IdempProj.zero :=
  ⟨0, 0, by ext i; exact Fin.elim0 i, by ext i; exact Fin.elim0 i,
         by ext _ j; exact Fin.elim0 j, by ext _ j; exact Fin.elim0 j,
         by ext i j; exact Fin.elim0 (finProdFinEquiv.symm i).2,
         by ext i; exact Fin.elim0 i⟩

private lemma proj_equiv_left_distrib (P Q S : IdempProj R) :
    IdempProj.Equiv (IdempProj.mul P (IdempProj.add Q S))
      (IdempProj.add (IdempProj.mul P Q) (IdempProj.mul P S)) := by
  let e1 : Fin P.n × (Fin Q.n ⊕ Fin S.n) ≃ Fin (IdempProj.mul P (IdempProj.add Q S)).n :=
    (Equiv.prodCongr (Equiv.refl _) finSumFinEquiv).trans finProdFinEquiv
  let e2 : (Fin P.n × Fin Q.n) ⊕ (Fin P.n × Fin S.n) ≃
           Fin (IdempProj.add (IdempProj.mul P Q) (IdempProj.mul P S)).n :=
    (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv
  let F : Matrix (Fin P.n × (Fin Q.n ⊕ Fin S.n)) (Fin P.n × (Fin Q.n ⊕ Fin S.n)) R :=
    fun a b => P.mat a.1 b.1 * Matrix.fromBlocks Q.mat 0 0 S.mat a.2 b.2
  let G : Matrix ((Fin P.n × Fin Q.n) ⊕ (Fin P.n × Fin S.n))
                 ((Fin P.n × Fin Q.n) ⊕ (Fin P.n × Fin S.n)) R :=
    Matrix.fromBlocks (Matrix.kronecker P.mat Q.mat) 0 0 (Matrix.kronecker P.mat S.mat)
  refine proj_equiv_of_reindex_eq e1 e2 F G ?_ ?_ (Equiv.prodSumDistrib _ _ _) ?_
  · ext i j; rfl
  · ext i j; rw [add_mat_apply]
    have h : ∀ x y : Fin (IdempProj.mul P Q).n ⊕ Fin (IdempProj.mul P S).n,
        Matrix.fromBlocks (IdempProj.mul P Q).mat 0 0 (IdempProj.mul P S).mat x y =
          G (Sum.map finProdFinEquiv.symm finProdFinEquiv.symm x)
            (Sum.map finProdFinEquiv.symm finProdFinEquiv.symm y) := by
      rintro (x | x) (y | y) <;> rfl
    exact h _ _
  · intro x y
    rcases x with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases y with ⟨c, d⟩ | ⟨c, d⟩ <;>
      simp [F, G, Matrix.kronecker_apply]

private lemma proj_equiv_cancel {P Q S : IdempProj R}
    (h : IdempProj.Equiv (IdempProj.add P S) (IdempProj.add Q S)) :
    k0Rel R (P, Q) (IdempProj.zero, IdempProj.zero) := by
  refine ⟨S, ?_⟩
  have h1 := proj_equiv_add (proj_equiv_add_zero P) (proj_equiv_refl S)
  have h2 := proj_equiv_add
    (proj_equiv_trans (proj_equiv_add_comm IdempProj.zero Q) (proj_equiv_add_zero Q))
    (proj_equiv_refl S)
  exact proj_equiv_trans h1 (proj_equiv_trans h (proj_equiv_symm h2))

private lemma k0Rel_refl (a : IdempProj R × IdempProj R) : k0Rel R a a :=
  ⟨IdempProj.zero, proj_equiv_refl _⟩

private lemma k0Rel_symm {a b : IdempProj R × IdempProj R} (h : k0Rel R a b) : k0Rel R b a := by
  obtain ⟨S, hS⟩ := h
  exact ⟨S, proj_equiv_symm hS⟩

private lemma proj_equiv_swap4 (u1 u2 u3 u4 : IdempProj R) :
    IdempProj.Equiv (IdempProj.add (IdempProj.add u1 u2) (IdempProj.add u3 u4))
      (IdempProj.add (IdempProj.add u1 u3) (IdempProj.add u2 u4)) := by
  let e1 : (Fin u1.n ⊕ Fin u2.n) ⊕ (Fin u3.n ⊕ Fin u4.n) ≃
           Fin (IdempProj.add (IdempProj.add u1 u2) (IdempProj.add u3 u4)).n :=
    (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv
  let e2 : (Fin u1.n ⊕ Fin u3.n) ⊕ (Fin u2.n ⊕ Fin u4.n) ≃
           Fin (IdempProj.add (IdempProj.add u1 u3) (IdempProj.add u2 u4)).n :=
    (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv
  let F := Matrix.fromBlocks (Matrix.fromBlocks u1.mat 0 0 u2.mat) 0 0
             (Matrix.fromBlocks u3.mat 0 0 u4.mat)
  let G := Matrix.fromBlocks (Matrix.fromBlocks u1.mat 0 0 u3.mat) 0 0
             (Matrix.fromBlocks u2.mat 0 0 u4.mat)
  let τ : ((Fin u1.n ⊕ Fin u2.n) ⊕ (Fin u3.n ⊕ Fin u4.n)) ≃
          ((Fin u1.n ⊕ Fin u3.n) ⊕ (Fin u2.n ⊕ Fin u4.n)) :=
    { toFun := fun
        | .inl (.inl v) => .inl (.inl v)
        | .inl (.inr v) => .inr (.inl v)
        | .inr (.inl v) => .inl (.inr v)
        | .inr (.inr v) => .inr (.inr v)
      invFun := fun
        | .inl (.inl v) => .inl (.inl v)
        | .inl (.inr v) => .inr (.inl v)
        | .inr (.inl v) => .inl (.inr v)
        | .inr (.inr v) => .inr (.inr v)
      left_inv := fun v => by rcases v with (v|v)|(v|v) <;> rfl
      right_inv := fun v => by rcases v with (v|v)|(v|v) <;> rfl }
  refine proj_equiv_of_reindex_eq e1 e2 F G ?_ ?_ τ ?_
  · ext i j; rw [add_mat_apply]
    have h : ∀ x y : Fin (IdempProj.add u1 u2).n ⊕ Fin (IdempProj.add u3 u4).n,
        Matrix.fromBlocks (IdempProj.add u1 u2).mat 0 0 (IdempProj.add u3 u4).mat x y =
          F (Sum.map finSumFinEquiv.symm finSumFinEquiv.symm x)
            (Sum.map finSumFinEquiv.symm finSumFinEquiv.symm y) := by
      rintro (x | x) (y | y) <;> rfl
    exact h _ _
  · ext i j; rw [add_mat_apply]
    have h : ∀ x y : Fin (IdempProj.add u1 u3).n ⊕ Fin (IdempProj.add u2 u4).n,
        Matrix.fromBlocks (IdempProj.add u1 u3).mat 0 0 (IdempProj.add u2 u4).mat x y =
          G (Sum.map finSumFinEquiv.symm finSumFinEquiv.symm x)
            (Sum.map finSumFinEquiv.symm finSumFinEquiv.symm y) := by
      rintro (x | x) (y | y) <;> rfl
    exact h _ _
  · intro x y; rcases x with (x|x)|(x|x) <;> rcases y with (y|y)|(y|y) <;> simp [F, G, τ]

private lemma k0Rel_trans {a b c : IdempProj R × IdempProj R}
    (h1 : k0Rel R a b) (h2 : k0Rel R b c) : k0Rel R a c := by
  obtain ⟨S₁, hS₁⟩ := h1
  obtain ⟨S₂, hS₂⟩ := h2
  refine ⟨IdempProj.add (IdempProj.add b.1 b.2) (IdempProj.add S₁ S₂), ?_⟩
  have lhs_eq : IdempProj.Equiv
      (IdempProj.add (IdempProj.add a.1 c.2) (IdempProj.add (IdempProj.add b.1 b.2) (IdempProj.add S₁ S₂)))
      (IdempProj.add (IdempProj.add (IdempProj.add a.1 b.2) S₁) (IdempProj.add (IdempProj.add b.1 c.2) S₂)) :=
    proj_equiv_trans (proj_equiv_symm (proj_equiv_add_assoc _ _ _))
      (proj_equiv_trans (proj_equiv_add (proj_equiv_swap4 a.1 c.2 b.1 b.2) (proj_equiv_refl _))
        (proj_equiv_trans (proj_equiv_add (proj_equiv_add (proj_equiv_refl _) (proj_equiv_add_comm c.2 b.2)) (proj_equiv_refl _))
          (proj_equiv_trans (proj_equiv_add (proj_equiv_swap4 a.1 b.1 b.2 c.2) (proj_equiv_refl _))
            (proj_equiv_swap4 (IdempProj.add a.1 b.2) (IdempProj.add b.1 c.2) S₁ S₂))))
  have rhs_eq : IdempProj.Equiv
      (IdempProj.add (IdempProj.add (IdempProj.add b.1 a.2) S₁) (IdempProj.add (IdempProj.add c.1 b.2) S₂))
      (IdempProj.add (IdempProj.add c.1 a.2) (IdempProj.add (IdempProj.add b.1 b.2) (IdempProj.add S₁ S₂))) :=
    proj_equiv_trans (proj_equiv_swap4 (IdempProj.add b.1 a.2) S₁ (IdempProj.add c.1 b.2) S₂)
      (proj_equiv_trans (proj_equiv_add (proj_equiv_swap4 b.1 a.2 c.1 b.2) (proj_equiv_refl _))
        (proj_equiv_trans (proj_equiv_add (proj_equiv_add (proj_equiv_add_comm b.1 c.1) (proj_equiv_refl _)) (proj_equiv_refl _))
          (proj_equiv_trans (proj_equiv_add (proj_equiv_swap4 c.1 b.1 a.2 b.2) (proj_equiv_refl _))
            (proj_equiv_add_assoc (IdempProj.add c.1 a.2) (IdempProj.add b.1 b.2) (IdempProj.add S₁ S₂)))))
  exact proj_equiv_trans lhs_eq (proj_equiv_trans (proj_equiv_add hS₁ hS₂) rhs_eq)

private def k0Rel_setoid (R : Type u) [CommRing R] : Setoid (IdempProj R × IdempProj R) where
  r := k0Rel R
  iseqv := ⟨k0Rel_refl, k0Rel_symm, k0Rel_trans⟩

private lemma k0Rel_of_equiv {P₁ Q₁ P₂ Q₂ : IdempProj R}
    (h1 : IdempProj.Equiv P₁ P₂) (h2 : IdempProj.Equiv Q₁ Q₂) :
    k0Rel R (P₁, Q₁) (P₂, Q₂) :=
  ⟨IdempProj.zero, proj_equiv_add (proj_equiv_add h1 (proj_equiv_symm h2)) (proj_equiv_refl _)⟩

private lemma k0Rel_add_congr {a₁ a₂ b₁ b₂ : IdempProj R × IdempProj R}
    (h1 : k0Rel R a₁ a₂) (h2 : k0Rel R b₁ b₂) :
    k0Rel R (IdempProj.add a₁.1 b₁.1, IdempProj.add a₁.2 b₁.2)
      (IdempProj.add a₂.1 b₂.1, IdempProj.add a₂.2 b₂.2) := by
  obtain ⟨S₁, hS₁⟩ := h1
  obtain ⟨S₂, hS₂⟩ := h2
  refine ⟨IdempProj.add S₁ S₂, ?_⟩
  have reorg : ∀ (x y z w t u : IdempProj R),
      IdempProj.Equiv
        (IdempProj.add (IdempProj.add (IdempProj.add x y) (IdempProj.add z w)) (IdempProj.add t u))
        (IdempProj.add (IdempProj.add (IdempProj.add x z) t) (IdempProj.add (IdempProj.add y w) u)) :=
    fun x y z w t u =>
      proj_equiv_trans (proj_equiv_add (proj_equiv_swap4 x y z w) (proj_equiv_refl _))
        (proj_equiv_swap4 (IdempProj.add x z) (IdempProj.add y w) t u)
  exact proj_equiv_trans (reorg a₁.1 b₁.1 a₂.2 b₂.2 S₁ S₂)
    (proj_equiv_trans (proj_equiv_add hS₁ hS₂)
      (proj_equiv_symm (reorg a₂.1 b₂.1 a₁.2 b₁.2 S₁ S₂)))

private lemma k0Rel_mul_left_congr {a₁ a₂ b : IdempProj R × IdempProj R}
    (h : k0Rel R a₁ a₂) :
    k0Rel R (k0MulPair a₁ b) (k0MulPair a₂ b) := by
  obtain ⟨S, hS⟩ := h
  refine ⟨IdempProj.add (IdempProj.mul S b.1) (IdempProj.mul S b.2), ?_⟩
  have h1 := proj_equiv_mul hS (proj_equiv_refl b.1)
  have h2 := proj_equiv_mul (proj_equiv_symm hS) (proj_equiv_refl b.2)
  have hsum := proj_equiv_add h1 h2
  have distr_r : ∀ (p q s : IdempProj R),
      IdempProj.Equiv (IdempProj.mul (IdempProj.add p q) s)
        (IdempProj.add (IdempProj.mul p s) (IdempProj.mul q s)) := fun p q s =>
    proj_equiv_trans (proj_equiv_mul_comm _ _)
      (proj_equiv_trans (proj_equiv_left_distrib _ _ _)
        (proj_equiv_add (proj_equiv_mul_comm _ _) (proj_equiv_mul_comm _ _)))
  have d3 : ∀ (x y z w : IdempProj R),
      IdempProj.Equiv (IdempProj.mul (IdempProj.add (IdempProj.add x y) z) w)
        (IdempProj.add (IdempProj.add (IdempProj.mul x w) (IdempProj.mul y w)) (IdempProj.mul z w)) :=
    fun x y z w =>
      proj_equiv_trans (distr_r (IdempProj.add x y) z w)
        (proj_equiv_add (distr_r x y w) (proj_equiv_refl _))
  have shuf : ∀ (x₁ x₂ x₃ y₁ y₂ y₃ : IdempProj R),
      IdempProj.Equiv
        (IdempProj.add (IdempProj.add (IdempProj.add x₁ x₂) x₃)
          (IdempProj.add (IdempProj.add y₁ y₂) y₃))
        (IdempProj.add (IdempProj.add (IdempProj.add x₁ y₁) (IdempProj.add x₂ y₂))
          (IdempProj.add x₃ y₃)) :=
    fun x₁ x₂ x₃ y₁ y₂ y₃ =>
      proj_equiv_trans (proj_equiv_swap4 (IdempProj.add x₁ x₂) x₃ (IdempProj.add y₁ y₂) y₃)
        (proj_equiv_add (proj_equiv_swap4 x₁ x₂ y₁ y₂) (proj_equiv_refl _))
  have side' : ∀ (p₁ p₂ q₁ q₂ r₁ r₂ : IdempProj R),
      IdempProj.Equiv
        (IdempProj.add (IdempProj.add (IdempProj.mul p₁ r₁) (IdempProj.mul p₂ r₂))
          (IdempProj.add (IdempProj.add (IdempProj.mul q₁ r₂) (IdempProj.mul q₂ r₁))
            (IdempProj.add (IdempProj.mul S r₁) (IdempProj.mul S r₂))))
        (IdempProj.add (IdempProj.mul (IdempProj.add (IdempProj.add p₁ q₂) S) r₁)
          (IdempProj.mul (IdempProj.add (IdempProj.add q₁ p₂) S) r₂)) :=
    fun p₁ p₂ q₁ q₂ r₁ r₂ =>
      proj_equiv_trans
        (proj_equiv_symm (proj_equiv_add_assoc _ _ _))
        (proj_equiv_trans
          (proj_equiv_add
            (proj_equiv_trans
              (proj_equiv_add (proj_equiv_refl _) (proj_equiv_add_comm _ _))
              (proj_equiv_swap4 _ _ _ _))
            (proj_equiv_refl _))
          (proj_equiv_symm
            (proj_equiv_trans
              (proj_equiv_add (d3 p₁ q₂ S r₁)
                (proj_equiv_trans
                  (proj_equiv_mul (proj_equiv_add (proj_equiv_add_comm q₁ p₂) (proj_equiv_refl S))
                    (proj_equiv_refl r₂))
                  (d3 p₂ q₁ S r₂)))
              (proj_equiv_trans
                (proj_equiv_add_assoc _ _ _)
                (proj_equiv_trans
                  (proj_equiv_add (proj_equiv_refl _)
                    (proj_equiv_trans
                      (proj_equiv_symm (proj_equiv_add_assoc _ _ _))
                      (proj_equiv_trans
                        (proj_equiv_add (proj_equiv_add_comm _ _) (proj_equiv_refl _))
                        (proj_equiv_add_assoc _ _ _))))
                  (proj_equiv_symm (proj_equiv_add_assoc _ _ _)))))))
  exact proj_equiv_trans (proj_equiv_add_assoc _ _ _)
    (proj_equiv_trans (side' a₁.1 a₁.2 a₂.1 a₂.2 b.1 b.2)
      (proj_equiv_trans hsum
        (proj_equiv_trans (proj_equiv_symm (side' a₂.1 a₂.2 a₁.1 a₁.2 b.1 b.2))
          (proj_equiv_symm (proj_equiv_add_assoc _ _ _)))))

private lemma k0MulPair_comm (a b : IdempProj R × IdempProj R) :
    k0Rel R (k0MulPair a b) (k0MulPair b a) := by
  refine k0Rel_of_equiv ?_ ?_
  · exact proj_equiv_add (proj_equiv_mul_comm a.1 b.1) (proj_equiv_mul_comm a.2 b.2)
  · exact proj_equiv_trans (proj_equiv_add_comm _ _)
      (proj_equiv_add (proj_equiv_mul_comm a.2 b.1) (proj_equiv_mul_comm a.1 b.2))

private lemma k0Rel_mul_congr {a₁ a₂ b₁ b₂ : IdempProj R × IdempProj R}
    (h1 : k0Rel R a₁ a₂) (h2 : k0Rel R b₁ b₂) :
    k0Rel R (k0MulPair a₁ b₁) (k0MulPair a₂ b₂) :=
  k0Rel_trans (k0Rel_mul_left_congr h1)
    (k0Rel_trans (k0MulPair_comm a₂ b₁)
      (k0Rel_trans (k0Rel_mul_left_congr h2) (k0MulPair_comm b₂ a₂)))

end IdempAlgebra

section K0Ring

variable {R : Type u} [CommRing R]

private lemma k0_eq_iff (a b : IdempProj R × IdempProj R) :
    Quot.mk (k0Rel R) a = Quot.mk (k0Rel R) b ↔ k0Rel R a b :=
  Quot.eq.trans (by
    constructor
    · intro h
      induction h with
      | rel _ _ hr => exact hr
      | refl _ => exact k0Rel_refl _
      | symm _ _ _ ih => exact k0Rel_symm ih
      | trans _ _ _ _ _ ih1 ih2 => exact k0Rel_trans ih1 ih2
    · exact fun h => Relation.EqvGen.rel _ _ h)

private lemma mkK0_eq_iff (P Q P' Q' : IdempProj R) :
    mkK0 P Q = mkK0 P' Q' ↔ k0Rel R (P, Q) (P', Q') :=
  k0_eq_iff (P, Q) (P', Q')

private lemma mkK0_of_equiv {P Q : IdempProj R} (h : IdempProj.Equiv P Q) :
    mkK0 P Q = mkK0 (IdempProj.zero : IdempProj R) IdempProj.zero := by
  rw [mkK0_eq_iff]
  refine ⟨IdempProj.zero, ?_⟩
  exact proj_equiv_trans (proj_equiv_add (proj_equiv_add_zero P) (proj_equiv_refl _))
    (proj_equiv_trans (proj_equiv_add h (proj_equiv_refl _))
      (proj_equiv_symm (proj_equiv_add
        (proj_equiv_trans (proj_equiv_add_comm IdempProj.zero Q) (proj_equiv_add_zero Q))
        (proj_equiv_refl _))))

private def k0Add : K0 R → K0 R → K0 R :=
  Quot.lift₂ (fun a b => Quot.mk (k0Rel R) (IdempProj.add a.1 b.1, IdempProj.add a.2 b.2))
    (fun _ _ _ h => (k0_eq_iff _ _).mpr (k0Rel_add_congr (k0Rel_refl _) h))
    (fun _ _ _ h => (k0_eq_iff _ _).mpr (k0Rel_add_congr h (k0Rel_refl _)))

private def k0Neg : K0 R → K0 R :=
  Quot.lift (fun a => Quot.mk (k0Rel R) (a.2, a.1))
    (fun a b h => by
      obtain ⟨S, hS⟩ := h
      exact (k0_eq_iff _ _).mpr ⟨S, proj_equiv_trans
        (proj_equiv_add (proj_equiv_add_comm a.2 b.1) (proj_equiv_refl S))
        (proj_equiv_trans (proj_equiv_symm hS)
          (proj_equiv_add (proj_equiv_add_comm a.1 b.2) (proj_equiv_refl S)))⟩)

private def k0Mul : K0 R → K0 R → K0 R :=
  Quot.lift₂ (fun a b => Quot.mk (k0Rel R) (k0MulPair a b))
    (fun _ _ _ h => (k0_eq_iff _ _).mpr (k0Rel_mul_congr (k0Rel_refl _) h))
    (fun _ _ _ h => (k0_eq_iff _ _).mpr (k0Rel_mul_congr h (k0Rel_refl _)))

private def k0CommRing (R : Type u) [CommRing R] : CommRing (K0 R) where
  add := k0Add
  zero := mkK0 IdempProj.zero IdempProj.zero
  neg := k0Neg
  sub a b := k0Add a (k0Neg b)
  sub_eq_add_neg _ _ := rfl
  mul := k0Mul
  one := mkK0 IdempProj.one IdempProj.zero
  nsmul := @nsmulRec (K0 R) ⟨mkK0 IdempProj.zero IdempProj.zero⟩ ⟨k0Add⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := @zsmulRec (K0 R) ⟨mkK0 IdempProj.zero IdempProj.zero⟩ ⟨k0Add⟩ ⟨k0Neg⟩
    (@nsmulRec (K0 R) ⟨mkK0 IdempProj.zero IdempProj.zero⟩ ⟨k0Add⟩)
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  add_assoc a b c := by
    refine Quot.inductionOn a fun x => Quot.inductionOn b fun y => Quot.inductionOn c fun z => ?_
    exact (k0_eq_iff _ _).mpr (k0Rel_of_equiv
      (proj_equiv_add_assoc x.1 y.1 z.1) (proj_equiv_add_assoc x.2 y.2 z.2))
  zero_add a := by
    refine Quot.inductionOn a fun x => ?_
    exact (k0_eq_iff _ _).mpr (k0Rel_of_equiv
      (proj_equiv_trans (proj_equiv_add_comm _ _) (proj_equiv_add_zero x.1))
      (proj_equiv_trans (proj_equiv_add_comm _ _) (proj_equiv_add_zero x.2)))
  add_zero a := by
    refine Quot.inductionOn a fun x => ?_
    exact (k0_eq_iff _ _).mpr (k0Rel_of_equiv
      (proj_equiv_add_zero x.1) (proj_equiv_add_zero x.2))
  add_comm a b := by
    refine Quot.inductionOn a fun x => Quot.inductionOn b fun y => ?_
    exact (k0_eq_iff _ _).mpr (k0Rel_of_equiv
      (proj_equiv_add_comm x.1 y.1) (proj_equiv_add_comm x.2 y.2))
  neg_add_cancel a := by
    refine Quot.inductionOn a fun x => ?_
    exact (k0_eq_iff _ _).mpr ⟨IdempProj.zero,
      proj_equiv_add (proj_equiv_trans (proj_equiv_add_zero _)
        (proj_equiv_trans (proj_equiv_add_comm x.2 x.1)
          (proj_equiv_symm (proj_equiv_trans (proj_equiv_add_comm _ _) (proj_equiv_add_zero _))))) (proj_equiv_refl _)⟩
  mul_assoc a b c := by
    refine Quot.inductionOn a fun ⟨x1, x2⟩ => Quot.inductionOn b fun ⟨y1, y2⟩ => Quot.inductionOn c fun ⟨z1, z2⟩ => ?_
    have distr_r : ∀ (p q s : IdempProj R),
        IdempProj.Equiv (IdempProj.mul (IdempProj.add p q) s)
          (IdempProj.add (IdempProj.mul p s) (IdempProj.mul q s)) := fun p q s =>
      proj_equiv_trans (proj_equiv_mul_comm _ _)
        (proj_equiv_trans (proj_equiv_left_distrib _ _ _)
          (proj_equiv_add (proj_equiv_mul_comm _ _) (proj_equiv_mul_comm _ _)))
    refine (k0_eq_iff _ _).mpr (k0Rel_of_equiv ?_ ?_)
    · exact proj_equiv_trans
        (proj_equiv_add (distr_r _ _ _) (distr_r _ _ _))
        (proj_equiv_trans (proj_equiv_add
          (proj_equiv_add (proj_equiv_mul_assoc _ _ _) (proj_equiv_mul_assoc _ _ _))
          (proj_equiv_add (proj_equiv_mul_assoc _ _ _) (proj_equiv_mul_assoc _ _ _)))
          (proj_equiv_trans (proj_equiv_swap4 _ _ _ _)
            (proj_equiv_trans
              (proj_equiv_add (proj_equiv_refl _) (proj_equiv_add_comm _ _))
              (proj_equiv_symm (proj_equiv_add
                (proj_equiv_left_distrib _ _ _) (proj_equiv_left_distrib _ _ _))))))
    · exact proj_equiv_trans
        (proj_equiv_add (distr_r _ _ _) (distr_r _ _ _))
        (proj_equiv_trans (proj_equiv_add
          (proj_equiv_add (proj_equiv_mul_assoc _ _ _) (proj_equiv_mul_assoc _ _ _))
          (proj_equiv_add (proj_equiv_mul_assoc _ _ _) (proj_equiv_mul_assoc _ _ _)))
          (proj_equiv_trans (proj_equiv_swap4 _ _ _ _)
            (proj_equiv_trans
              (proj_equiv_add (proj_equiv_refl _) (proj_equiv_add_comm _ _))
              (proj_equiv_symm (proj_equiv_add
                (proj_equiv_left_distrib _ _ _) (proj_equiv_left_distrib _ _ _))))))
  mul_comm a b := by
    refine Quot.inductionOn a fun x => Quot.inductionOn b fun y => (k0_eq_iff _ _).mpr (k0MulPair_comm x y)
  one_mul a := by
    refine Quot.inductionOn a fun ⟨p, q⟩ => (k0_eq_iff _ _).mpr <| k0Rel_of_equiv ?_ ?_
    · exact proj_equiv_trans
        (proj_equiv_add
          (proj_equiv_trans (proj_equiv_mul_comm _ _) (proj_equiv_mul_one p))
          (proj_equiv_trans (proj_equiv_mul_comm _ _) (proj_equiv_mul_zero q)))
        (proj_equiv_add_zero p)
    · exact proj_equiv_trans
        (proj_equiv_add
          (proj_equiv_trans (proj_equiv_mul_comm _ _) (proj_equiv_mul_one q))
          (proj_equiv_trans (proj_equiv_mul_comm _ _) (proj_equiv_mul_zero p)))
        (proj_equiv_add_zero q)
  mul_one a := by
    refine Quot.inductionOn a fun ⟨p, q⟩ => (k0_eq_iff _ _).mpr <| k0Rel_of_equiv ?_ ?_
    · exact proj_equiv_trans
        (proj_equiv_add (proj_equiv_mul_one p) (proj_equiv_mul_zero q))
        (proj_equiv_add_zero p)
    · exact proj_equiv_trans
        (proj_equiv_add (proj_equiv_mul_zero p) (proj_equiv_mul_one q))
        (proj_equiv_trans (proj_equiv_add_comm _ _) (proj_equiv_add_zero q))
  left_distrib a b c := by
    refine Quot.inductionOn a fun ⟨x1, x2⟩ => Quot.inductionOn b fun ⟨y1, y2⟩ => Quot.inductionOn c fun ⟨z1, z2⟩ => ?_
    refine (k0_eq_iff _ _).mpr (k0Rel_of_equiv ?_ ?_)
    · exact proj_equiv_trans
        (proj_equiv_add (proj_equiv_left_distrib _ _ _) (proj_equiv_left_distrib _ _ _))
        (proj_equiv_swap4 _ _ _ _)
    · exact proj_equiv_trans
        (proj_equiv_add (proj_equiv_left_distrib _ _ _) (proj_equiv_left_distrib _ _ _))
        (proj_equiv_swap4 _ _ _ _)
  right_distrib a b c := by
    refine Quot.inductionOn a fun ⟨x1, x2⟩ => Quot.inductionOn b fun ⟨y1, y2⟩ => Quot.inductionOn c fun ⟨z1, z2⟩ => ?_
    have distr_r : ∀ (p q s : IdempProj R),
        IdempProj.Equiv (IdempProj.mul (IdempProj.add p q) s)
          (IdempProj.add (IdempProj.mul p s) (IdempProj.mul q s)) := fun p q s =>
      proj_equiv_trans (proj_equiv_mul_comm _ _)
        (proj_equiv_trans (proj_equiv_left_distrib _ _ _)
          (proj_equiv_add (proj_equiv_mul_comm _ _) (proj_equiv_mul_comm _ _)))
    refine (k0_eq_iff _ _).mpr (k0Rel_of_equiv ?_ ?_)
    · exact proj_equiv_trans
        (proj_equiv_add (distr_r _ _ _) (distr_r _ _ _)) (proj_equiv_swap4 _ _ _ _)
    · exact proj_equiv_trans
        (proj_equiv_add (distr_r _ _ _) (distr_r _ _ _)) (proj_equiv_swap4 _ _ _ _)
  zero_mul a := by
    refine Quot.inductionOn a fun ⟨p, q⟩ => (k0_eq_iff _ _).mpr <| k0Rel_of_equiv ?_ ?_
    · exact proj_equiv_trans
        (proj_equiv_add
          (proj_equiv_trans (proj_equiv_mul_comm _ _) (proj_equiv_mul_zero p))
          (proj_equiv_trans (proj_equiv_mul_comm _ _) (proj_equiv_mul_zero q)))
        (proj_equiv_add_zero _)
    · exact proj_equiv_trans
        (proj_equiv_add
          (proj_equiv_trans (proj_equiv_mul_comm _ _) (proj_equiv_mul_zero q))
          (proj_equiv_trans (proj_equiv_mul_comm _ _) (proj_equiv_mul_zero p)))
        (proj_equiv_add_zero _)
  mul_zero a := by
    refine Quot.inductionOn a fun ⟨p, q⟩ => (k0_eq_iff _ _).mpr <| k0Rel_of_equiv ?_ ?_
    · exact proj_equiv_trans
        (proj_equiv_add (proj_equiv_mul_zero p) (proj_equiv_mul_zero q))
        (proj_equiv_add_zero _)
    · exact proj_equiv_trans
        (proj_equiv_add (proj_equiv_mul_zero p) (proj_equiv_mul_zero q))
        (proj_equiv_add_zero _)

end K0Ring

section ModuleEquivAndRank

variable {R : Type u} [CommRing R]

private lemma matrix_eq_of_mulVec {a b : ℕ} {A B : Matrix (Fin a) (Fin b) R}
    (h : ∀ v : Fin b → R, A *ᵥ v = B *ᵥ v) : A = B := by
  ext i j
  simpa [Matrix.mulVec_single] using congrFun (h (Pi.single j 1)) i

private lemma mem_range_idem_iff {n : ℕ} (e : Matrix (Fin n) (Fin n) R) (he : e * e = e)
    (v : Fin n → R) : v ∈ LinearMap.range e.mulVecLin ↔ e *ᵥ v = v := by
  constructor
  · rintro ⟨w, rfl⟩
    change e *ᵥ (e *ᵥ w) = e *ᵥ w
    rw [Matrix.mulVec_mulVec, he]
  · intro hv; exact ⟨v, hv⟩

private lemma proj_equiv_iff_linearEquiv (P Q : IdempProj R) :
    IdempProj.Equiv P Q ↔
      Nonempty (LinearMap.range P.mat.mulVecLin ≃ₗ[R] LinearMap.range Q.mat.mulVecLin) := by
  constructor
  · rintro ⟨U, V, hQU, hUP, hPV, hVQ, hVU, hUV⟩
    refine ⟨{
      toFun := fun x => ⟨U *ᵥ x.1, (mem_range_idem_iff Q.mat Q.idem _).mpr
        (by rw [Matrix.mulVec_mulVec, hQU])⟩
      map_add' := fun x y => Subtype.ext (Matrix.mulVec_add U x.1 y.1)
      map_smul' := fun r x => Subtype.ext (by simp [Matrix.mulVec_smul])
      invFun := fun y => ⟨V *ᵥ y.1, (mem_range_idem_iff P.mat P.idem _).mpr
        (by rw [Matrix.mulVec_mulVec, hPV])⟩
      left_inv := fun x => Subtype.ext (by
        change V *ᵥ (U *ᵥ x.1) = x.1
        rw [Matrix.mulVec_mulVec, hVU]
        exact (mem_range_idem_iff P.mat P.idem x.1).mp x.2)
      right_inv := fun y => Subtype.ext (by
        change U *ᵥ (V *ᵥ y.1) = y.1
        rw [Matrix.mulVec_mulVec, hUV]
        exact (mem_range_idem_iff Q.mat Q.idem y.1).mp y.2) }⟩
  · rintro ⟨e⟩
    let iP : LinearMap.range P.mat.mulVecLin →ₗ[R] (Fin P.n → R) := Submodule.subtype _
    let pP : (Fin P.n → R) →ₗ[R] LinearMap.range P.mat.mulVecLin :=
      { toFun := fun v => ⟨P.mat *ᵥ v, ⟨v, rfl⟩⟩
        map_add' := fun u v => Subtype.ext (by simp [Matrix.mulVec_add])
        map_smul' := fun r v => Subtype.ext (by simp [Matrix.mulVec_smul]) }
    let iQ : LinearMap.range Q.mat.mulVecLin →ₗ[R] (Fin Q.n → R) := Submodule.subtype _
    let pQ : (Fin Q.n → R) →ₗ[R] LinearMap.range Q.mat.mulVecLin :=
      { toFun := fun v => ⟨Q.mat *ᵥ v, ⟨v, rfl⟩⟩
        map_add' := fun u v => Subtype.ext (by simp [Matrix.mulVec_add])
        map_smul' := fun r v => Subtype.ext (by simp [Matrix.mulVec_smul]) }
    let φ : (Fin P.n → R) →ₗ[R] (Fin Q.n → R) := iQ.comp (e.toLinearMap.comp pP)
    let ψ : (Fin Q.n → R) →ₗ[R] (Fin P.n → R) := iP.comp (e.symm.toLinearMap.comp pQ)
    let U : Matrix (Fin Q.n) (Fin P.n) R := LinearMap.toMatrix' φ
    let V : Matrix (Fin P.n) (Fin Q.n) R := LinearMap.toMatrix' ψ
    have hmul : ∀ {a b : ℕ} (f : (Fin a → R) →ₗ[R] (Fin b → R)) (v : Fin a → R),
        LinearMap.toMatrix' f *ᵥ v = f v := LinearMap.toMatrix'_mulVec
    have hpP_eq : ∀ x : LinearMap.range P.mat.mulVecLin, pP x.1 = x := fun x =>
      Subtype.ext ((mem_range_idem_iff P.mat P.idem x.1).mp x.2)
    have hpQ_eq : ∀ y : LinearMap.range Q.mat.mulVecLin, pQ y.1 = y := fun y =>
      Subtype.ext ((mem_range_idem_iff Q.mat Q.idem y.1).mp y.2)
    refine ⟨U, V, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      apply matrix_eq_of_mulVec; intro v
      simp only [← Matrix.mulVec_mulVec, U, V, hmul, φ, ψ, iP, iQ, pP, pQ,
        LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.coe_subtype,
        LinearMap.coe_mk, AddHom.coe_mk]
    · exact (mem_range_idem_iff Q.mat Q.idem _).mp (e _).2
    · have h1 : (⟨P.mat *ᵥ (P.mat *ᵥ v), ⟨P.mat *ᵥ v, rfl⟩⟩ : LinearMap.range P.mat.mulVecLin) =
          ⟨P.mat *ᵥ v, ⟨v, rfl⟩⟩ := Subtype.ext (by dsimp only; rw [Matrix.mulVec_mulVec, P.idem])
      exact congrArg (fun x => (e x).1) h1
    · exact (mem_range_idem_iff P.mat P.idem _).mp (e.symm _).2
    · have h1 : (⟨Q.mat *ᵥ (Q.mat *ᵥ v), ⟨Q.mat *ᵥ v, rfl⟩⟩ : LinearMap.range Q.mat.mulVecLin) =
          ⟨Q.mat *ᵥ v, ⟨v, rfl⟩⟩ := Subtype.ext (by dsimp only; rw [Matrix.mulVec_mulVec, Q.idem])
      exact congrArg (fun y => (e.symm y).1) h1
    · change (e.symm (pQ (e ⟨P.mat *ᵥ v, ⟨v, rfl⟩⟩).1)).1 = P.mat *ᵥ v
      rw [hpQ_eq, e.symm_apply_apply]
    · change (e (pP (e.symm ⟨Q.mat *ᵥ v, ⟨v, rfl⟩⟩).1)).1 = Q.mat *ᵥ v
      rw [hpP_eq, e.apply_symm_apply]

private lemma exists_idemp_of_fin_proj (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] :
    ∃ P : IdempProj R, Nonempty (M ≃ₗ[R] LinearMap.range P.mat.mulVecLin) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f LinearMap.id hf
  let π : (Fin n → R) →ₗ[R] (Fin n → R) := g.comp f
  let e : Matrix (Fin n) (Fin n) R := LinearMap.toMatrix' π
  have hπ_sq : π.comp π = π := by
    apply LinearMap.ext; intro v; simp only [π, LinearMap.comp_apply]
    have : f (g (f v)) = f v := congrFun (congrArg DFunLike.coe hg) (f v)
    rw [this]
  have he : e * e = e := by
    change LinearMap.toMatrix' π * LinearMap.toMatrix' π = LinearMap.toMatrix' π
    rw [← LinearMap.toMatrix'_comp, hπ_sq]
  refine ⟨⟨n, e, he⟩, ⟨{
    toFun := fun m => ⟨g m, ⟨g m, by
      change LinearMap.toMatrix' π *ᵥ g m = g m
      rw [LinearMap.toMatrix'_mulVec]
      simp only [π, LinearMap.comp_apply]
      rw [show f (g m) = m from congrFun (congrArg DFunLike.coe hg) m]⟩⟩
    map_add' := fun x y => Subtype.ext (map_add g x y)
    map_smul' := fun r x => Subtype.ext (map_smul g r x)
    invFun := fun y => f y.1
    left_inv := fun m => congrFun (congrArg DFunLike.coe hg) m
    right_inv := fun y => Subtype.ext (by
      have hy := (mem_range_idem_iff e he y.1).mp y.2
      change g (f y.1) = y.1
      rwa [show e *ᵥ y.1 = g (f y.1) by
        change LinearMap.toMatrix' π *ᵥ y.1 = g (f y.1)
        exact LinearMap.toMatrix'_mulVec π y.1] at hy) }⟩⟩

private lemma rankAt_equiv_of_ringHom {S : Type*} [CommRing S] (φ : R →+* S)
    {P Q : IdempProj R} (h : IdempProj.Equiv P Q) :
    IdempProj.Equiv ⟨P.n, P.mat.map φ, by rw [← Matrix.map_mul, P.idem]⟩
      ⟨Q.n, Q.mat.map φ, by rw [← Matrix.map_mul, Q.idem]⟩ := by
  obtain ⟨U, V, hQU, hUP, hPV, hVQ, hVU, hUV⟩ := h
  refine ⟨U.map φ, V.map φ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [← Matrix.map_mul, hQU, hUP, hPV, hVQ, hVU, hUV]

private lemma rankAt_congr_equiv (p : PrimeSpectrum R) {P Q : IdempProj R}
    (h : IdempProj.Equiv P Q) : rankAt p P = rankAt p Q := by
  have hK := rankAt_equiv_of_ringHom (algebraMap R p.asIdeal.ResidueField) h
  obtain ⟨e⟩ := (proj_equiv_iff_linearEquiv _ _).mp hK
  exact e.finrank_eq

private lemma rankAt_add (p : PrimeSpectrum R) (P Q : IdempProj R) :
    rankAt p (IdempProj.add P Q) = rankAt p P + rankAt p Q := by
  let K := p.asIdeal.ResidueField
  let φ := algebraMap R K
  let PK : IdempProj K := ⟨P.n, P.mat.map φ, by rw [← Matrix.map_mul, P.idem]⟩
  let QK : IdempProj K := ⟨Q.n, Q.mat.map φ, by rw [← Matrix.map_mul, Q.idem]⟩
  have heq : (IdempProj.add P Q).mat.map φ = (IdempProj.add PK QK).mat := by
    ext i j
    change φ ((Matrix.fromBlocks P.mat 0 0 Q.mat) (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)) =
      (Matrix.fromBlocks PK.mat 0 0 QK.mat) (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp [PK, QK, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.of_apply, Matrix.submatrix_apply, Matrix.reindex_apply, Equiv.sumAssoc, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  have hlin : LinearMap.range (IdempProj.add PK QK).mat.mulVecLin ≃ₗ[K]
      (LinearMap.range PK.mat.mulVecLin × LinearMap.range QK.mat.mulVecLin) :=
    { toFun := fun x =>
        (⟨fun i => x.1 (finSumFinEquiv (Sum.inl i)),
          (mem_range_idem_iff PK.mat PK.idem _).mpr (by
            have hx := (mem_range_idem_iff _ (IdempProj.add PK QK).idem x.1).mp x.2
            ext i
            have hi := congrFun hx (finSumFinEquiv (Sum.inl i))
            simp only [IdempProj.add, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
              Matrix.submatrix_apply, Equiv.symm_apply_apply] at hi ⊢
            have hi' : (∑ k : Fin PK.n ⊕ Fin QK.n, Matrix.fromBlocks PK.mat 0 0 QK.mat (Sum.inl i) k * x.1 (finSumFinEquiv k)) =
                x.1 (finSumFinEquiv (Sum.inl i)) :=
              (Fintype.sum_equiv finSumFinEquiv _ _ fun k => by simp only [Equiv.symm_apply_apply]).trans hi
            simpa [Fintype.sum_sum_type, Matrix.mulVec, dotProduct, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
              Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
              Equiv.symm_apply_apply] using hi')⟩,
         ⟨fun j => x.1 (finSumFinEquiv (Sum.inr j)),
          (mem_range_idem_iff QK.mat QK.idem _).mpr (by
            have hx := (mem_range_idem_iff _ (IdempProj.add PK QK).idem x.1).mp x.2
            ext j
            have hj := congrFun hx (finSumFinEquiv (Sum.inr j))
            simp only [IdempProj.add, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
              Matrix.submatrix_apply, Equiv.symm_apply_apply] at hj ⊢
            have hj' : (∑ k : Fin PK.n ⊕ Fin QK.n, Matrix.fromBlocks PK.mat 0 0 QK.mat (Sum.inr j) k * x.1 (finSumFinEquiv k)) =
                x.1 (finSumFinEquiv (Sum.inr j)) :=
              (Fintype.sum_equiv finSumFinEquiv _ _ fun k => by simp only [Equiv.symm_apply_apply]).trans hj
            simpa [Fintype.sum_sum_type, Matrix.mulVec, dotProduct, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
              Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
              Equiv.symm_apply_apply] using hj')⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y =>
        ⟨fun i => match finSumFinEquiv.symm i with
            | Sum.inl a => y.1.1 a
            | Sum.inr b => y.2.1 b,
          (mem_range_idem_iff _ (IdempProj.add PK QK).idem _).mpr (by
            have h1 := (mem_range_idem_iff PK.mat PK.idem y.1.1).mp y.1.2
            have h2 := (mem_range_idem_iff QK.mat QK.idem y.2.1).mp y.2.2
            ext i
            simp only [IdempProj.add, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
              Matrix.submatrix_apply]
            refine (Fintype.sum_equiv finSumFinEquiv.symm _ (fun k : Fin PK.n ⊕ Fin QK.n =>
                Matrix.fromBlocks PK.mat 0 0 QK.mat (finSumFinEquiv.symm i) k *
                  (match k with
                    | Sum.inl a => y.1.1 a
                    | Sum.inr b => y.2.1 b)) fun k => by rfl).trans ?_
            cases hi : finSumFinEquiv.symm i with
            | inl a => simpa [Fintype.sum_sum_type, Matrix.mulVec, dotProduct, Matrix.fromBlocks_apply₁₁,
                Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
                Matrix.zero_apply, Equiv.symm_apply_apply] using congrFun h1 a
            | inr b => simpa [Fintype.sum_sum_type, Matrix.mulVec, dotProduct, Matrix.fromBlocks_apply₁₁,
                Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
                Matrix.zero_apply, Equiv.symm_apply_apply] using congrFun h2 b)⟩
      left_inv := fun x => Subtype.ext (funext fun i => by
        dsimp only; cases hi : finSumFinEquiv.symm i with
        | inl a => exact congrArg x.1 (by rw [← hi]; exact finSumFinEquiv.apply_symm_apply i)
        | inr b => exact congrArg x.1 (by rw [← hi]; exact finSumFinEquiv.apply_symm_apply i))
      right_inv := fun ⟨_, _⟩ => Prod.ext (Subtype.ext (by ext i; simp)) (Subtype.ext (by ext j; simp)) }
  change Module.finrank K (LinearMap.range ((IdempProj.add P Q).mat.map φ).mulVecLin) =
    Module.finrank K (LinearMap.range PK.mat.mulVecLin) +
    Module.finrank K (LinearMap.range QK.mat.mulVecLin)
  rw [heq]
  exact hlin.finrank_eq.trans Module.finrank_prod

private lemma rankAt_mul (p : PrimeSpectrum R) (P Q : IdempProj R) :
    rankAt p (IdempProj.mul P Q) = rankAt p P * rankAt p Q := by
  let K := p.asIdeal.ResidueField
  let φ := algebraMap R K
  -- Over a field K, every idempotent matrix of rank r is equivalent to diag(I_r, 0),
  -- so its Kronecker product has rank r₁ * r₂!
  have exists_diag : ∀ (A : IdempProj K),
      IdempProj.Equiv A
        ⟨Module.finrank K (LinearMap.range A.mat.mulVecLin), 1, by simp⟩ := by
    intro A
    let r := Module.finrank K (LinearMap.range A.mat.mulVecLin)
    let b : Module.Basis (Fin r) K (LinearMap.range A.mat.mulVecLin) :=
      Module.finBasis K (LinearMap.range A.mat.mulVecLin)
    let e : LinearMap.range A.mat.mulVecLin ≃ₗ[K]
        LinearMap.range (1 : Matrix (Fin r) (Fin r) K).mulVecLin :=
      b.equivFun.trans
        { toFun := fun v => ⟨v, ⟨v, by simp⟩⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun y => y.1
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    exact (proj_equiv_iff_linearEquiv A ⟨r, 1, by simp⟩).mpr ⟨e⟩
  let PK : IdempProj K := ⟨P.n, P.mat.map φ, by rw [← Matrix.map_mul, P.idem]⟩
  let QK : IdempProj K := ⟨Q.n, Q.mat.map φ, by rw [← Matrix.map_mul, Q.idem]⟩
  have heq : (IdempProj.mul P Q).mat.map φ = (IdempProj.mul PK QK).mat := by
    ext i j
    change φ ((Matrix.kronecker P.mat Q.mat) (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)) =
      (Matrix.kronecker PK.mat QK.mat) (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)
    simp [PK, QK, Matrix.kronecker_apply, map_mul]
  have hmul_eq : IdempProj.Equiv (IdempProj.mul PK QK)
      (IdempProj.mul ⟨rankAt p P, 1, by simp⟩ ⟨rankAt p Q, 1, by simp⟩) :=
    proj_equiv_mul (exists_diag PK) (exists_diag QK)
  have hone : ∀ i j, (IdempProj.mul (⟨rankAt p P, 1, by simp⟩ : IdempProj K)
      ⟨rankAt p Q, 1, by simp⟩).mat i j = if i = j then (1 : K) else 0 := by
    intro i j
    change (1 : Matrix (Fin (rankAt p P)) (Fin (rankAt p P)) K) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
           (1 : Matrix (Fin (rankAt p Q)) (Fin (rankAt p Q)) K) (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 =
           if i = j then 1 else 0
    by_cases hij : i = j
    · subst hij; rw [Matrix.one_apply_eq, Matrix.one_apply_eq, mul_one, if_pos rfl]
    · have hne : finProdFinEquiv.symm i ≠ finProdFinEquiv.symm j :=
        fun h => hij (finProdFinEquiv.symm.injective h)
      have hpair : (finProdFinEquiv.symm i).1 ≠ (finProdFinEquiv.symm j).1 ∨
             (finProdFinEquiv.symm i).2 ≠ (finProdFinEquiv.symm j).2 := by
        by_contra hc; push Not at hc; exact hne (Prod.ext hc.1 hc.2)
      rcases hpair with h1 | h2
      · rw [Matrix.one_apply_ne h1, zero_mul, if_neg hij]
      · rw [Matrix.one_apply_ne h2, mul_zero, if_neg hij]
  obtain ⟨eqv⟩ := (proj_equiv_iff_linearEquiv _ _).mp hmul_eq
  change Module.finrank K (LinearMap.range ((IdempProj.mul P Q).mat.map φ).mulVecLin) =
    rankAt p P * rankAt p Q
  have hone' : (IdempProj.mul (⟨rankAt p P, 1, by simp⟩ : IdempProj K) ⟨rankAt p Q, 1, by simp⟩).mat =
      (1 : Matrix (Fin (rankAt p P * rankAt p Q)) (Fin (rankAt p P * rankAt p Q)) K) := by
    ext i j; rw [hone]; exact (Matrix.one_apply).symm
  rw [heq]
  refine eqv.finrank_eq.trans ?_
  change Module.finrank K (LinearMap.range ((IdempProj.mul (⟨rankAt p P, 1, by simp⟩ : IdempProj K) ⟨rankAt p Q, 1, by simp⟩).mat).mulVecLin) = _
  rw [hone']
  have htop : LinearMap.range (1 : Matrix (Fin (rankAt p P * rankAt p Q)) (Fin (rankAt p P * rankAt p Q)) K).mulVecLin = ⊤ := by
    ext v; simp [mem_range_idem_iff]
  refine (congrArg (fun S : Submodule K (Fin (rankAt p P * rankAt p Q) → K) => Module.finrank K S) htop).trans ?_
  rw [finrank_top, Module.finrank_pi, Fintype.card_fin]

private lemma rankAt_zero (p : PrimeSpectrum R) :
    rankAt p (IdempProj.zero : IdempProj R) = 0 := by
  let K := p.asIdeal.ResidueField
  haveI : Subsingleton (LinearMap.range ((IdempProj.zero : IdempProj R).mat.map (algebraMap R K)).mulVecLin) :=
    ⟨fun x y => Subtype.ext (funext fun i => Fin.elim0 i)⟩
  exact Module.finrank_zero_of_subsingleton

private lemma rankAt_one (p : PrimeSpectrum R) :
    rankAt p (IdempProj.one : IdempProj R) = 1 := by
  let K := p.asIdeal.ResidueField
  have heq : (IdempProj.one : IdempProj R).mat.map (algebraMap R K) =
      (1 : Matrix (Fin 1) (Fin 1) K) := by
    ext i j; simp [IdempProj.one, Matrix.one_apply, Matrix.map_apply]
  change Module.finrank K (LinearMap.range ((IdempProj.one : IdempProj R).mat.map (algebraMap R K)).mulVecLin) = 1
  rw [heq]
  have htop : LinearMap.range (1 : Matrix (Fin 1) (Fin 1) K).mulVecLin = ⊤ := by
    ext v; simp [mem_range_idem_iff]
  refine (congrArg (fun S : Submodule K (Fin 1 → K) => Module.finrank K S) htop).trans ?_
  rw [finrank_top, Module.finrank_pi, Fintype.card_fin]

private noncomputable def rankRingHom (R : Type u) [CommRing R] (p : PrimeSpectrum R) :
    @RingHom (K0 R) ℤ (k0CommRing R).toNonAssocSemiring _ := by
  letI := k0CommRing R
  refine {
    toFun := Quot.lift (rankPair p) (fun a b h => by
      obtain ⟨S, hS⟩ := h
      have heq := rankAt_congr_equiv p hS
      simp only [rankAt_add] at heq
      dsimp only [rankPair]
      omega)
    map_one' := by
      change (rankAt p IdempProj.one : ℤ) - (rankAt p IdempProj.zero : ℤ) = 1
      rw [rankAt_one, rankAt_zero]; norm_num
    map_mul' := fun a b => by
      refine Quot.inductionOn a fun ⟨p1, q1⟩ => Quot.inductionOn b fun ⟨p2, q2⟩ => ?_
      change (rankAt p (IdempProj.add (IdempProj.mul p1 p2) (IdempProj.mul q1 q2)) : ℤ) -
        (rankAt p (IdempProj.add (IdempProj.mul p1 q2) (IdempProj.mul q1 p2)) : ℤ) =
        ((rankAt p p1 : ℤ) - (rankAt p q1 : ℤ)) * ((rankAt p p2 : ℤ) - (rankAt p q2 : ℤ))
      simp only [rankAt_add, rankAt_mul, Nat.cast_add, Nat.cast_mul]; ring
    map_zero' := by
      change (rankAt p IdempProj.zero : ℤ) - (rankAt p IdempProj.zero : ℤ) = 0
      ring
    map_add' := fun a b => by
      refine Quot.inductionOn a fun ⟨p1, q1⟩ => Quot.inductionOn b fun ⟨p2, q2⟩ => ?_
      change (rankAt p (IdempProj.add p1 p2) : ℤ) - (rankAt p (IdempProj.add q1 q2) : ℤ) =
        ((rankAt p p1 : ℤ) - (rankAt p q1 : ℤ)) + ((rankAt p p2 : ℤ) - (rankAt p q2 : ℤ))
      simp only [rankAt_add, Nat.cast_add]; ring }

end ModuleEquivAndRank

section LocalFreeAndLift

variable {R : Type u} [CommRing R]

private lemma exists_local_free_matrix (p : PrimeSpectrum R) (P : IdempProj R) :
    ∃ (g : R) (_ : g ∉ p.asIdeal)
      (U : Matrix (Fin (rankAt p P)) (Fin P.n) R)
      (V : Matrix (Fin P.n) (Fin (rankAt p P)) R),
      U * P.mat = U ∧ P.mat * V = V ∧
      V * U = g • P.mat ∧ U * V = g • (1 : Matrix (Fin (rankAt p P)) (Fin (rankAt p P)) R) := by
  let Rp := Localization.AtPrime p.asIdeal
  let φ : R →+* Rp := algebraMap R Rp
  let ep : Matrix (Fin P.n) (Fin P.n) Rp := P.mat.map φ
  have hep : ep * ep = ep := by rw [← Matrix.map_mul, P.idem]
  let Mp := LinearMap.range ep.mulVecLin
  -- Mp is a direct summand of Fin P.n → Rp, hence Finite, Projective, Flat, and Free over local Rp!
  let iM : Mp →ₗ[Rp] (Fin P.n → Rp) := Submodule.subtype _
  let pM : (Fin P.n → Rp) →ₗ[Rp] Mp :=
    { toFun := fun v => ⟨ep *ᵥ v, ⟨v, rfl⟩⟩
      map_add' := fun u v => Subtype.ext (by simp [Matrix.mulVec_add])
      map_smul' := fun r v => Subtype.ext (by simp [Matrix.mulVec_smul]) }
  have hpM_iM : pM.comp iM = LinearMap.id := by
    apply LinearMap.ext; intro x; exact Subtype.ext <| (mem_range_idem_iff ep hep x.1).mp x.2
  haveI : Module.Finite Rp Mp := Module.Finite.of_surjective pM fun x => ⟨x.1, by
    exact Subtype.ext ((mem_range_idem_iff ep hep x.1).mp x.2)⟩
  haveI : Module.Projective Rp Mp :=
    Module.Projective.of_split iM pM hpM_iM
  haveI : Module.Free Rp Mp := Module.free_of_flat_of_isLocalRing
  -- Pick a finite basis b : Basis ι Rp Mp, and compute card ι = rankAt p P!
  let b_all := Module.Free.chooseBasis Rp Mp
  haveI : Finite (Module.Free.ChooseBasisIndex Rp Mp) :=
    Module.Finite.finite_basis b_all
  haveI : Fintype (Module.Free.ChooseBasisIndex Rp Mp) := Fintype.ofFinite _
  let r := Fintype.card (Module.Free.ChooseBasisIndex Rp Mp)
  let b : Module.Basis (Fin r) Rp Mp := b_all.reindex (Fintype.equivFin _)
  let U0 : Matrix (Fin r) (Fin P.n) Rp := LinearMap.toMatrix' (b.equivFun.toLinearMap.comp pM)
  let V0 : Matrix (Fin P.n) (Fin r) Rp := LinearMap.toMatrix' (iM.comp b.equivFun.symm.toLinearMap)
  have h1 : U0 * ep = U0 := by
    apply matrix_eq_of_mulVec; intro v
    simp only [← Matrix.mulVec_mulVec, U0, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply,
      LinearEquiv.coe_coe, pM, LinearMap.coe_mk, AddHom.coe_mk]
    have : (⟨ep *ᵥ (ep *ᵥ v), ⟨_, rfl⟩⟩ : Mp) = ⟨ep *ᵥ v, ⟨v, rfl⟩⟩ :=
      Subtype.ext (show ep *ᵥ (ep *ᵥ v) = ep *ᵥ v by rw [Matrix.mulVec_mulVec, hep])
    exact congrArg b.equivFun this
  have h2 : ep * V0 = V0 := by
    apply matrix_eq_of_mulVec; intro v
    simp only [← Matrix.mulVec_mulVec, V0, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply,
      LinearEquiv.coe_coe, iM, Submodule.coe_subtype]
    exact (mem_range_idem_iff ep hep _).mp (b.equivFun.symm v).2
  have h3 : V0 * U0 = ep := by
    apply matrix_eq_of_mulVec; intro v
    simp only [← Matrix.mulVec_mulVec, U0, V0, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply,
      LinearEquiv.coe_coe, iM, pM, Submodule.coe_subtype, LinearMap.coe_mk, AddHom.coe_mk,
      LinearEquiv.symm_apply_apply]
  have h4 : U0 * V0 = (1 : Matrix (Fin r) (Fin r) Rp) := by
    apply matrix_eq_of_mulVec; intro v
    simp only [← Matrix.mulVec_mulVec, U0, V0, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply,
      LinearEquiv.coe_coe, iM, pM, Submodule.coe_subtype, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.one_mulVec]
    have : (⟨ep *ᵥ (b.equivFun.symm v).1, ⟨_, rfl⟩⟩ : Mp) = b.equivFun.symm v :=
      Subtype.ext ((mem_range_idem_iff ep hep _).mp (b.equivFun.symm v).2)
    rw [this, b.equivFun.apply_symm_apply]
  -- Map to ResidueField to prove r = rankAt p P!
  have hr : r = rankAt p P := by
    let ψ : Rp →+* p.asIdeal.ResidueField := IsLocalRing.residue Rp
    have hcomp : ψ.comp φ = algebraMap R p.asIdeal.ResidueField := rfl
    have heqK : ep.map ψ = P.mat.map (algebraMap R p.asIdeal.ResidueField) := by
      ext i j; rfl
    have hE : IdempProj.Equiv ⟨r, 1, by simp⟩
        ⟨P.n, P.mat.map (algebraMap R p.asIdeal.ResidueField), by rw [← Matrix.map_mul, P.idem]⟩ := by
      refine ⟨V0.map ψ, U0.map ψ, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change P.mat.map (algebraMap R p.asIdeal.ResidueField) * V0.map ψ = V0.map ψ
        rw [← heqK, ← Matrix.map_mul, h2]
      · change V0.map ψ * (1 : Matrix (Fin r) (Fin r) p.asIdeal.ResidueField) = V0.map ψ; simp
      · change (1 : Matrix (Fin r) (Fin r) p.asIdeal.ResidueField) * U0.map ψ = U0.map ψ; simp
      · change U0.map ψ * P.mat.map (algebraMap R p.asIdeal.ResidueField) = U0.map ψ
        rw [← heqK, ← Matrix.map_mul, h1]
      · change U0.map ψ * V0.map ψ = (1 : Matrix (Fin r) (Fin r) p.asIdeal.ResidueField)
        rw [← Matrix.map_mul, h4]; ext i j; simp [Matrix.one_apply, apply_ite ψ]
      · change V0.map ψ * U0.map ψ = P.mat.map (algebraMap R p.asIdeal.ResidueField)
        rw [← heqK, ← Matrix.map_mul, h3]
    obtain ⟨eqv⟩ := (proj_equiv_iff_linearEquiv _ _).mp hE
    have htop : LinearMap.range (1 : Matrix (Fin r) (Fin r) p.asIdeal.ResidueField).mulVecLin = ⊤ := by
      ext v; simp [mem_range_idem_iff]
    change r = Module.finrank p.asIdeal.ResidueField _
    rw [← eqv.finrank_eq, htop, finrank_top, Module.finrank_pi]; exact (Fintype.card_fin r).symm
  have hr_eq := hr
  -- Keep r and reindex U1, V1 via finCongr hr at the end.
  -- Clear denominators from Rp = Localization.AtPrime p.asIdeal to R!
  have clear_mat : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) Rp),
      ∃ (s : p.asIdeal.primeCompl) (N : Matrix (Fin a) (Fin b) R),
        ∀ i j, φ (N i j) = φ s.1 * M i j := by
    classical
    intro a b M
    let S : Finset Rp := Finset.univ.image fun ij : Fin a × Fin b => M ij.1 ij.2
    obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finset p.asIdeal.primeCompl S
    refine ⟨s, fun i j => Classical.choose (hs (M i j) (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)), ?_⟩
    intro i j
    have := Classical.choose_spec (hs (M i j) (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩))
    simpa [Algebra.smul_def, φ] using this
  obtain ⟨sU, U_raw, hU_raw⟩ := clear_mat U0
  obtain ⟨sV, V_raw, hV_raw⟩ := clear_mat V0
  let s : p.asIdeal.primeCompl := sU * sV
  let U1 : Matrix (Fin r) (Fin P.n) R := sV.1 • U_raw
  let V1 : Matrix (Fin P.n) (Fin r) R := sU.1 • V_raw
  have hU1 : U1.map φ = φ s.1 • U0 := by
    ext i j; simp only [U1, s, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
      Submonoid.coe_mul, hU_raw]; ring
  have hV1 : V1.map φ = φ s.1 • V0 := by
    ext i j; simp only [V1, s, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
      Submonoid.coe_mul, hV_raw]; ring
  have heq1 : (U1 * P.mat - U1).map φ = 0 := by
    ext i j
    have := congrFun (congrFun (by rw [Matrix.map_mul, hU1, Matrix.smul_mul, show P.mat.map φ = ep from rfl, h1] : (U1 * P.mat).map φ = φ s.1 • U0) i) j
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub, Matrix.zero_apply] at this ⊢
    rw [this, show φ (U1 i j) = (U1.map φ) i j from rfl, hU1, Matrix.smul_apply, smul_eq_mul, sub_self]
  have heq2 : (P.mat * V1 - V1).map φ = 0 := by
    ext i j
    have := congrFun (congrFun (by rw [Matrix.map_mul, hV1, Matrix.mul_smul, show P.mat.map φ = ep from rfl, h2] : (P.mat * V1).map φ = φ s.1 • V0) i) j
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub, Matrix.zero_apply] at this ⊢
    rw [this, show φ (V1 i j) = (V1.map φ) i j from rfl, hV1, Matrix.smul_apply, smul_eq_mul, sub_self]
  have heq3 : (V1 * U1 - (s.1 * s.1) • P.mat).map φ = 0 := by
    ext i j
    have := congrFun (congrFun (by
      rw [Matrix.map_mul, hV1, hU1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h3] :
        (V1 * U1).map φ = (φ s.1 * φ s.1) • ep) i) j
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub,
      map_mul, Matrix.zero_apply] at this ⊢
    rw [this]; simp [ep]
  have heq4 : (U1 * V1 - (s.1 * s.1) • (1 : Matrix (Fin r) (Fin r) R)).map φ = 0 := by
    ext i j
    have := congrFun (congrFun (by
      rw [Matrix.map_mul, hU1, hV1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h4] :
        (U1 * V1).map φ = (φ s.1 * φ s.1) • (1 : Matrix (Fin r) (Fin r) Rp)) i) j
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub,
      map_mul, Matrix.zero_apply, Matrix.one_apply] at this ⊢
    rw [this]; by_cases hij : i = j <;> simp [hij]
  -- Find a single t ∉ p annihilating all entries of all 4 error matrices!
  have ann_mat : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) R), M.map φ = 0 →
      ∃ t : p.asIdeal.primeCompl, t.1 • M = 0 := by
    intro a b M hM
    have hkill : ∀ ij : Fin a × Fin b, ∃ t : p.asIdeal.primeCompl, t.1 * M ij.1 ij.2 = 0 := by
      intro ij
      have h0 : φ (M ij.1 ij.2) = φ 0 := by simpa using congrFun (congrFun hM ij.1) ij.2
      obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists p.asIdeal.primeCompl Rp).mp h0
      exact ⟨t, by simpa using ht⟩
    let tf : Fin a × Fin b → p.asIdeal.primeCompl := fun ij => Classical.choose (hkill ij)
    refine ⟨∏ ij : Fin a × Fin b, tf ij, ?_⟩
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, Submonoid.coe_finset_prod]
    have hdvd : (tf (i, j)).1 ∣ ∏ ij : Fin a × Fin b, (tf ij).1 :=
      Finset.dvd_prod_of_mem (fun ij => (tf ij).1) (Finset.mem_univ (i, j))
    obtain ⟨c, hc⟩ := hdvd
    rw [hc, mul_right_comm, Classical.choose_spec (hkill (i, j)), zero_mul]
  obtain ⟨t1, ht1⟩ := ann_mat _ heq1
  obtain ⟨t2, ht2⟩ := ann_mat _ heq2
  obtain ⟨t3, ht3⟩ := ann_mat _ heq3
  obtain ⟨t4, ht4⟩ := ann_mat _ heq4
  let t : p.asIdeal.primeCompl := t1 * t2 * t3 * t4
  let g : R := (t.1 * s.1) * (t.1 * s.1)
  have hg : g ∉ p.asIdeal := (t * s * (t * s)).2 |> fun h => by
    simpa [g, Submonoid.coe_mul, mul_assoc] using h
  refine ⟨g, hg, (t.1 • U1).submatrix (finCongr hr_eq).symm id, (t.1 • V1).submatrix id (finCongr hr_eq).symm, ?_, ?_, ?_, ?_⟩
  · have h : t.1 • (U1 * P.mat - U1) = 0 := by
      have : t.1 = (t2.1 * t3.1 * t4.1) * t1.1 := by simp [t]; ring
      rw [this, mul_smul, ht1, smul_zero]
    have hU : (t.1 • U1) * P.mat = t.1 • U1 := by
      rw [Matrix.smul_mul]
      exact sub_eq_zero.mp (by simpa [smul_sub] using h)
    simpa using (Matrix.submatrix_mul_equiv (t.1 • U1) P.mat (finCongr hr_eq).symm (Equiv.refl _) id).trans
      (by simp [hU])
  · have h : t.1 • (P.mat * V1 - V1) = 0 := by
      have : t.1 = (t1.1 * t3.1 * t4.1) * t2.1 := by simp [t]; ring
      rw [this, mul_smul, ht2, smul_zero]
    have hV : P.mat * (t.1 • V1) = t.1 • V1 := by
      rw [Matrix.mul_smul]
      exact sub_eq_zero.mp (by simpa [smul_sub] using h)
    simpa using (Matrix.submatrix_mul_equiv P.mat (t.1 • V1) id (Equiv.refl _) (finCongr hr_eq).symm).trans
      (by simp [hV])
  · have h : t.1 • (t.1 • (V1 * U1 - (s.1 * s.1) • P.mat)) = 0 := by
      have h1' : t.1 • (V1 * U1 - (s.1 * s.1) • P.mat) = 0 := by
        have : t.1 = (t1.1 * t2.1 * t4.1) * t3.1 := by simp [t]; ring
        rw [this, mul_smul, ht3, smul_zero]
      rw [h1', smul_zero]
    have hVU : (t.1 • V1) * (t.1 • U1) = g • P.mat := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hg' : g = t.1 * t.1 * (s.1 * s.1) := by dsimp [g]; ring
      rw [hg', mul_smul]
      exact sub_eq_zero.mp (by simpa [smul_sub, smul_smul, mul_assoc] using h)
    exact (Matrix.submatrix_mul_equiv (t.1 • V1) (t.1 • U1) id (finCongr hr_eq).symm id).trans
      (by simpa [hVU])
  · have h : t.1 • (t.1 • (U1 * V1 - (s.1 * s.1) • (1 : Matrix (Fin r) (Fin r) R))) = 0 := by
      have h1' : t.1 • (U1 * V1 - (s.1 * s.1) • (1 : Matrix (Fin r) (Fin r) R)) = 0 := by
        have : t.1 = (t1.1 * t2.1 * t3.1) * t4.1 := by simp [t]
        rw [this, mul_smul, ht4, smul_zero]
      rw [h1', smul_zero]
    have hUV : (t.1 • U1) * (t.1 • V1) = g • (1 : Matrix (Fin r) (Fin r) R) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hg' : g = t.1 * t.1 * (s.1 * s.1) := by dsimp [g]; ring
      rw [hg', mul_smul]
      exact sub_eq_zero.mp (by simpa [smul_sub, smul_smul, mul_assoc] using h)
    have := Matrix.submatrix_mul_equiv (t.1 • U1) (t.1 • V1) (finCongr hr_eq).symm (Equiv.refl _) (finCongr hr_eq).symm
    ext i j
    simpa [Matrix.one_apply, Fin.ext_iff, hUV] using congrFun (congrFun this i) j

private lemma exists_local_iso (p : PrimeSpectrum R) (P Q : IdempProj R)
    (hr : rankAt p P = rankAt p Q) :
    ∃ (g : R) (_ : g ∉ p.asIdeal)
      (U : Matrix (Fin Q.n) (Fin P.n) R) (V : Matrix (Fin P.n) (Fin Q.n) R),
      Q.mat * U = U ∧ U * P.mat = U ∧ P.mat * V = V ∧ V * Q.mat = V ∧
      V * U = g • P.mat ∧ U * V = g • Q.mat := by
  obtain ⟨gP, hgP, UP, VP, hUP1, hVP1, hVUP, hUVP⟩ := exists_local_free_matrix p P
  obtain ⟨gQ, hgQ, UQ, VQ, hUQ1, hVQ1, hVUQ, hUVQ⟩ := exists_local_free_matrix p Q
  let UQ' : Matrix (Fin (rankAt p P)) (Fin Q.n) R := UQ.submatrix (finCongr hr) id
  let VQ' : Matrix (Fin Q.n) (Fin (rankAt p P)) R := VQ.submatrix id (finCongr hr)
  have hUQ'1 : UQ' * Q.mat = UQ' := by
    simpa [UQ'] using Matrix.submatrix_mul_equiv UQ Q.mat (finCongr hr) (Equiv.refl _) id
      |>.trans (by simp [hUQ1])
  have hVQ'1 : Q.mat * VQ' = VQ' := by
    simpa [VQ'] using Matrix.submatrix_mul_equiv Q.mat VQ id (Equiv.refl _) (finCongr hr)
      |>.trans (by simp [hVQ1])
  have hVUQ' : VQ' * UQ' = gQ • Q.mat := by
    have := Matrix.submatrix_mul_equiv VQ UQ id (finCongr hr) id
    simpa [UQ', VQ', hVUQ] using this
  have hUVQ' : UQ' * VQ' = gQ • (1 : Matrix (Fin (rankAt p P)) (Fin (rankAt p P)) R) := by
    have := Matrix.submatrix_mul_equiv UQ VQ (finCongr hr) (Equiv.refl _) (finCongr hr)
    ext i j
    simpa [UQ', VQ', Matrix.one_apply, Fin.ext_iff, hUVQ] using congrFun (congrFun this i) j
  let U : Matrix (Fin Q.n) (Fin P.n) R := VQ' * UP
  let V : Matrix (Fin P.n) (Fin Q.n) R := VP * UQ'
  have hg : gP * gQ ∉ p.asIdeal := fun h => by
    rcases p.isPrime.mem_or_mem h with h1 | h2
    · exact hgP h1
    · exact hgQ h2
  refine ⟨gP * gQ, hg, U, V, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [U]; rw [← Matrix.mul_assoc, hVQ'1]
  · dsimp only [U]; rw [Matrix.mul_assoc, hUP1]
  · dsimp only [V]; rw [← Matrix.mul_assoc, hVP1]
  · dsimp only [V]; rw [Matrix.mul_assoc, hUQ'1]
  · dsimp only [U, V]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc UQ', hUVQ', Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, hVUP, smul_smul, mul_comm]
  · dsimp only [U, V]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc UP, hUVP, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, hVUQ', smul_smul]

private lemma rankAt_locally_const (P : IdempProj R) (p : PrimeSpectrum R) :
    ∃ g : R, g ∉ p.asIdeal ∧ ∀ q : PrimeSpectrum R, g ∉ q.asIdeal → rankAt q P = rankAt p P := by
  obtain ⟨g, hg, U, V, hU, hV, hVU, hUV⟩ := exists_local_free_matrix p P
  refine ⟨g, hg, fun q hq => ?_⟩
  let K := q.asIdeal.ResidueField
  let φ := algebraMap R K
  have hg_ne : φ g ≠ 0 := by
    intro h0
    have : g ∈ q.asIdeal := by
      have hm : g ∈ RingHom.ker φ := h0
      rwa [Ideal.ker_algebraMap_residueField] at hm
    exact hq this
  let r := rankAt p P
  have hE : IdempProj.Equiv ⟨P.n, P.mat.map φ, by rw [← Matrix.map_mul, P.idem]⟩
      ⟨r, 1, by simp⟩ := by
    refine ⟨(φ g)⁻¹ • U.map φ, V.map φ, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · change (φ g)⁻¹ • U.map φ * P.mat.map φ = (φ g)⁻¹ • U.map φ
      rw [Matrix.smul_mul, ← Matrix.map_mul, hU]
    · change P.mat.map φ * V.map φ = V.map φ
      rw [← Matrix.map_mul, hV]
    · simp
    · change V.map φ * ((φ g)⁻¹ • U.map φ) = P.mat.map φ
      rw [Matrix.mul_smul, ← Matrix.map_mul, hVU,
        show (g • P.mat).map φ = φ g • P.mat.map φ by ext i j; simp [map_mul],
        smul_smul, inv_mul_cancel₀ hg_ne, one_smul]
    · change (φ g)⁻¹ • U.map φ * V.map φ = (1 : Matrix (Fin r) (Fin r) K)
      rw [Matrix.smul_mul, ← Matrix.map_mul, hUV,
        show (g • (1 : Matrix (Fin r) (Fin r) R)).map φ =
          φ g • (1 : Matrix (Fin r) (Fin r) K) by ext i j; simp [Matrix.one_apply, apply_ite φ],
        smul_smul, inv_mul_cancel₀ hg_ne, one_smul]
  obtain ⟨eqv⟩ := (proj_equiv_iff_linearEquiv _ _).mp hE
  have htop : LinearMap.range (1 : Matrix (Fin r) (Fin r) K).mulVecLin = ⊤ := by
    ext v; simp [mem_range_idem_iff]
  change Module.finrank K _ = r
  rw [eqv.finrank_eq, htop, finrank_top, Module.finrank_pi, Fintype.card_fin]

end LocalFreeAndLift

section KoszulContraction

variable {R : Type u} [CommRing R]

/-- Bounded chain complex of finitely generated projective `R`-modules (idempotent matrices). -/
private structure ChainCx (R : Type u) [CommRing R] where
  len : ℕ
  obj : ℕ → IdempProj R
  obj_gt : ∀ j, len < j → (obj j).n = 0
  diff : ∀ j, Matrix (Fin (obj j).n) (Fin (obj (j + 1)).n) R
  diff_left : ∀ j, (obj j).mat * diff j = diff j
  diff_right : ∀ j, diff j * (obj (j + 1)).mat = diff j
  diff_sq : ∀ j, diff j * diff (j + 1) = 0

private def ChainCx.isNullBy (g : R) (C : ChainCx R) : Prop :=
  ∃ h : ∀ j, Matrix (Fin (C.obj (j + 1)).n) (Fin (C.obj j).n) R,
    (∀ j, (C.obj (j + 1)).mat * h j = h j) ∧
    (∀ j, h j * (C.obj j).mat = h j) ∧
    C.diff 0 * h 0 = g • (C.obj 0).mat ∧
    (∀ j, C.diff (j + 1) * h (j + 1) + h j * C.diff j = g • (C.obj (j + 1)).mat)

private def ChainCx.unit : ChainCx R where
  len := 0
  obj := fun | 0 => IdempProj.one | _ + 1 => IdempProj.zero
  obj_gt := fun | 0, h => by omega | _ + 1, _ => rfl
  diff := fun _ => 0
  diff_left := fun _ => by simp
  diff_right := fun _ => by simp
  diff_sq := fun _ => by simp

private lemma reindex_eq_sub {a b c d : Type*} (e1 : a ≃ c) (e2 : b ≃ d) (M : Matrix a b R) :
    Matrix.reindex e1 e2 M = M.submatrix e1.symm e2.symm := rfl

private lemma mul_fromCols_eq {a b c d : Type*} [Fintype b]
    (A : Matrix a b R) (B : Matrix b c R) (C : Matrix b d R) :
    A * Matrix.fromCols B C = Matrix.fromCols (A * B) (A * C) := by
  ext i (j | j) <;> simp [Matrix.mul_apply, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]

private lemma fromCols_mul_fromBlocks_eq {a b c d e : Type*} [Fintype b] [Fintype c]
    (A : Matrix a b R) (B : Matrix a c R)
    (M11 : Matrix b d R) (M12 : Matrix b e R) (M21 : Matrix c d R) (M22 : Matrix c e R) :
    Matrix.fromCols A B * Matrix.fromBlocks M11 M12 M21 M22 =
      Matrix.fromCols (A * M11 + B * M21) (A * M12 + B * M22) := by
  ext i (j | j) <;> simp [Matrix.mul_apply, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Fintype.sum_sum_type]

private lemma fromRows_mul_eq {a b c d : Type*} [Fintype c]
    (A : Matrix a c R) (B : Matrix b c R) (C : Matrix c d R) :
    Matrix.fromRows A B * C = Matrix.fromRows (A * C) (B * C) := by
  ext (i | i) j <;> simp [Matrix.mul_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]

private lemma fromBlocks_mul_fromRows_eq {a b c d e : Type*} [Fintype c] [Fintype d]
    (M11 : Matrix a c R) (M12 : Matrix a d R) (M21 : Matrix b c R) (M22 : Matrix b d R)
    (A : Matrix c e R) (B : Matrix d e R) :
    Matrix.fromBlocks M11 M12 M21 M22 * Matrix.fromRows A B =
      Matrix.fromRows (M11 * A + M12 * B) (M21 * A + M22 * B) := by
  ext (i | i) j <;> simp [Matrix.mul_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Fintype.sum_sum_type]

private lemma fromCols_mul_fromRows_eq {a b c d : Type*} [Fintype b] [Fintype c]
    (A : Matrix a b R) (B : Matrix a c R) (C : Matrix b d R) (D : Matrix c d R) :
    Matrix.fromCols A B * Matrix.fromRows C D = A * C + B * D := by
  ext i j; simp [Matrix.mul_apply, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
    Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Fintype.sum_sum_type]

private lemma fromRows_mul_fromCols_eq {a b c d e : Type*} [Fintype c]
    (A : Matrix a c R) (B : Matrix b c R) (C : Matrix c d R) (D : Matrix c e R) :
    Matrix.fromRows A B * Matrix.fromCols C D =
      Matrix.fromBlocks (A * C) (A * D) (B * C) (B * D) := by
  ext (i | i) (j | j) <;> simp [Matrix.mul_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
    Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]

private lemma sub_mul_sub {a b c a' b' c' : Type*} [Fintype b] [Fintype b']
    (ea : a' ≃ a) (eb : b' ≃ b) (ec : c' ≃ c) (A : Matrix a b R) (B : Matrix b c R) :
    A.submatrix ea eb * B.submatrix eb ec = (A * B).submatrix ea ec :=
  Matrix.submatrix_mul_equiv A B ea eb ec

private lemma sub_smul_eq {a b c d : Type*} (f : c → a) (g : d → b) (r : R) (M : Matrix a b R) :
    r • M.submatrix f g = (r • M).submatrix f g := rfl

private lemma sub_zero_eq {a b c d : Type*} (f : c → a) (g : d → b) :
    (0 : Matrix a b R).submatrix f g = 0 := rfl

private lemma sub_add_eq {a b c d : Type*} (f : c → a) (g : d → b) (A B : Matrix a b R) :
    A.submatrix f g + B.submatrix f g = (A + B).submatrix f g := rfl

private lemma mul_sub_id {a b c d : Type*} [Fintype b] (A : Matrix a b R) (B : Matrix b c R) (e : d → c) :
    A * B.submatrix id e = (A * B).submatrix id e := by ext i j; simp [Matrix.mul_apply]

private lemma sub_id_mul {a b c d : Type*} [Fintype b] (A : Matrix a b R) (B : Matrix b c R) (e : d → a) :
    A.submatrix e id * B = (A * B).submatrix e id := by ext i j; simp [Matrix.mul_apply]

private lemma mat_mul_zero_eq {a b c : Type*} [Fintype b] (A : Matrix a b R) :
    A * (0 : Matrix b c R) = 0 := by ext i j; simp [Matrix.mul_apply]

private lemma mat_add_zero_eq {a b : Type*} (A : Matrix a b R) : A + 0 = A := add_zero A
private lemma mat_zero_add_eq {a b : Type*} (A : Matrix a b R) : 0 + A = A := zero_add A

private lemma mat_zero_mul_eq {a b c : Type*} [Fintype b] (A : Matrix b c R) :
    (0 : Matrix a b R) * A = 0 := by ext i j; simp [Matrix.mul_apply]

private lemma sub_mul_sub_any {a b c a' b' c' : Type*} [Fintype b] [Fintype b']
    (ea : a' → a) (eb : b' ≃ b) (ec : c' → c) (A : Matrix a b R) (B : Matrix b c R) :
    A.submatrix ea eb * B.submatrix eb ec = (A * B).submatrix ea ec := by
  ext i k; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv eb _ _ fun _ => rfl

private lemma sub_fromBlocks_zero_zero {a b c d : Type*}
    (e1 : a ≃ c) (e2 : b ≃ d)
    (M11 : Matrix a a R) (M12 : Matrix a b R) (M21 : Matrix b a R) (M22 : Matrix b b R) :
    Matrix.fromBlocks M11 M12 M21 M22 = 0 ↔ M11 = 0 ∧ M12 = 0 ∧ M21 = 0 ∧ M22 = 0 := by
  constructor
  · intro h; refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j; exact congrFun (congrFun h (Sum.inl i)) (Sum.inl j)
    · ext i j; exact congrFun (congrFun h (Sum.inl i)) (Sum.inr j)
    · ext i j; exact congrFun (congrFun h (Sum.inr i)) (Sum.inl j)
    · ext i j; exact congrFun (congrFun h (Sum.inr i)) (Sum.inr j)
  · rintro ⟨rfl, rfl, rfl, rfl⟩; ext (i | i) (j | j) <;> rfl

private lemma sub_fromBlocks_eq {a b c d : Type*}
    (A11 B11 : Matrix a c R) (A12 B12 : Matrix a d R)
    (A21 B21 : Matrix b c R) (A22 B22 : Matrix b d R)
    (h11 : A11 = B11) (h12 : A12 = B12) (h21 : A21 = B21) (h22 : A22 = B22) :
    Matrix.fromBlocks A11 A12 A21 A22 = Matrix.fromBlocks B11 B12 B21 B22 := by
  subst h11; subst h12; subst h21; subst h22; rfl

private lemma smul_fromBlocks_eq {a b c d : Type*} (g : R)
    (A : Matrix a c R) (B : Matrix b d R) :
    g • Matrix.fromBlocks A 0 0 B = Matrix.fromBlocks (g • A) 0 0 (g • B) := by
  ext (i | i) (k | k) <;> simp

private lemma sub_mul_sub_fin_sum {a b c d : ℕ} {α : Type*} [Fintype α]
    (ea : α → Fin a ⊕ Fin b) (ec : Type*) (f : ec → Fin c ⊕ Fin d)
    (M : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) R)
    (N : Matrix (Fin a ⊕ Fin b) (Fin c ⊕ Fin d) R) :
    M.submatrix ea finSumFinEquiv.symm * N.submatrix finSumFinEquiv.symm f =
      (M * N).submatrix ea f := by
  ext i k; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv finSumFinEquiv.symm _ _ fun _ => rfl

private lemma sub_sum_mul_sub_sum {a b c d e f : ℕ}
    (M : Matrix (Fin a ⊕ Fin b) (Fin c ⊕ Fin d) R)
    (N : Matrix (Fin c ⊕ Fin d) (Fin e ⊕ Fin f) R) :
    M.submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
      N.submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
      (M * N).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  ext i k; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv finSumFinEquiv.symm _ _ fun _ => rfl

private lemma sub_sum_mul_sub_prod {a b c d e f : ℕ}
    (M : Matrix (Fin a ⊕ Fin b) (Fin c ⊕ Fin d) R)
    (N : Matrix (Fin c ⊕ Fin d) (Fin e × Fin f) R) :
    M.submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
      N.submatrix finSumFinEquiv.symm finProdFinEquiv.symm =
      (M * N).submatrix finSumFinEquiv.symm finProdFinEquiv.symm := by
  ext i k; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv finSumFinEquiv.symm _ _ fun _ => rfl

private lemma sub_prod_mul_sub_sum {a b c d e f : ℕ}
    (M : Matrix (Fin a × Fin b) (Fin c ⊕ Fin d) R)
    (N : Matrix (Fin c ⊕ Fin d) (Fin e ⊕ Fin f) R) :
    M.submatrix finProdFinEquiv.symm finSumFinEquiv.symm *
      N.submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
      (M * N).submatrix finProdFinEquiv.symm finSumFinEquiv.symm := by
  ext i k; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv finSumFinEquiv.symm _ _ fun _ => rfl

private lemma sub_sum_prod_mul_sub_prod_prod {a b c d e f : ℕ}
    (M : Matrix (Fin a ⊕ Fin b) (Fin c × Fin d) R)
    (N : Matrix (Fin c × Fin d) (Fin e × Fin f) R) :
    M.submatrix finSumFinEquiv.symm finProdFinEquiv.symm *
      N.submatrix finProdFinEquiv.symm finProdFinEquiv.symm =
      (M * N).submatrix finSumFinEquiv.symm finProdFinEquiv.symm := by
  ext i k; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl

private lemma sub_sum_mul_sub_prod_sum {a b c d e f : ℕ}
    (M : Matrix (Fin a ⊕ Fin b) (Fin c × Fin d) R)
    (N : Matrix (Fin c × Fin d) (Fin e ⊕ Fin f) R) :
    M.submatrix finSumFinEquiv.symm finProdFinEquiv.symm *
      N.submatrix finProdFinEquiv.symm finSumFinEquiv.symm =
      (M * N).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  ext i k; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl

private lemma sub_prod_mul_sub_prod_sum {a b c d e f : ℕ}
    (M : Matrix (Fin a × Fin b) (Fin c × Fin d) R)
    (N : Matrix (Fin c × Fin d) (Fin e ⊕ Fin f) R) :
    M.submatrix finProdFinEquiv.symm finProdFinEquiv.symm *
      N.submatrix finProdFinEquiv.symm finSumFinEquiv.symm =
      (M * N).submatrix finProdFinEquiv.symm finSumFinEquiv.symm := by
  ext i k; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl

private lemma sub_id_prod_mul_sub_prod {a b c d e f : ℕ}
    (M : Matrix (Fin a × Fin b) (Fin c × Fin d) R)
    (N : Matrix (Fin c × Fin d) (Fin e × Fin f) R) :
    M.submatrix id finProdFinEquiv.symm *
      N.submatrix finProdFinEquiv.symm finProdFinEquiv.symm =
      (M * N).submatrix id finProdFinEquiv.symm := by
  ext i k; simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl

private lemma sub_prod_sum_mul_sub_sum_prod {a b c d e f : ℕ}
    (M : Matrix (Fin a × Fin b) (Fin c ⊕ Fin d) R)
    (N : Matrix (Fin c ⊕ Fin d) (Fin e × Fin f) R) :
    M.submatrix finProdFinEquiv.symm finSumFinEquiv.symm *
      N.submatrix finSumFinEquiv.symm finProdFinEquiv.symm =
      (M * N).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
  ext i k; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv finSumFinEquiv.symm _ _ fun _ => rfl

private lemma sub_prod_id_mul_sub_id {a b c d e f : ℕ}
    (M : Matrix (Fin a × Fin b) (Fin c × Fin d) R)
    (N : Matrix (Fin c × Fin d) (Fin e × Fin f) R) :
    M.submatrix finProdFinEquiv.symm id * N = (M * N).submatrix finProdFinEquiv.symm id := by
  ext i k; simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]

private lemma sub_add_eq_any {a b c d : Type*} (f : c → a) (g : d → b) (A B : Matrix a b R) :
    A.submatrix f g + B.submatrix f g = (A + B).submatrix f g := rfl

private lemma sub_prod_mul_sub_prod {a b c d e f : ℕ}
    (M : Matrix (Fin a × Fin b) (Fin c × Fin d) R)
    (N : Matrix (Fin c × Fin d) (Fin e × Fin f) R) :
    M.submatrix finProdFinEquiv.symm finProdFinEquiv.symm *
      N.submatrix finProdFinEquiv.symm finProdFinEquiv.symm =
      (M * N).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
  ext i k; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl

private lemma sub_id_prod_mul_sub_prod_id {a b c d e f : ℕ}
    (M : Matrix (Fin a × Fin b) (Fin c × Fin d) R)
    (N : Matrix (Fin c × Fin d) (Fin e × Fin f) R) :
    M.submatrix id finProdFinEquiv.symm * N.submatrix finProdFinEquiv.symm id = M * N := by
  ext i k; simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl

private lemma sub_prod_mul_sub_prod_id {a b c d e f : ℕ}
    (M : Matrix (Fin a × Fin b) (Fin c × Fin d) R)
    (N : Matrix (Fin c × Fin d) (Fin e × Fin f) R) :
    M.submatrix finProdFinEquiv.symm finProdFinEquiv.symm *
      N.submatrix finProdFinEquiv.symm id =
      (M * N).submatrix finProdFinEquiv.symm id := by
  ext i k; simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl

private lemma sub_prod_id_mul_sub_id_prod {a b c d e f : ℕ}
    (M : Matrix (Fin a × Fin b) (Fin c × Fin d) R)
    (N : Matrix (Fin c × Fin d) (Fin e × Fin f) R) :
    M.submatrix finProdFinEquiv.symm id * N.submatrix id finProdFinEquiv.symm =
      (M * N).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
  ext i k; simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]

private def ChainCx.cone (P Q : IdempProj R) (U : Matrix (Fin Q.n) (Fin P.n) R)
    (hQU : Q.mat * U = U) (hUP : U * P.mat = U) (C : ChainCx R) : ChainCx R where
  len := C.len + 1
  obj := fun
    | 0 => IdempProj.mul (C.obj 0) Q
    | j + 1 => IdempProj.add (IdempProj.mul (C.obj (j + 1)) Q) (IdempProj.mul (C.obj j) P)
  obj_gt := fun j hj => by
    cases j with
    | zero => omega
    | succ j =>
      have h1 : (C.obj (j + 1)).n = 0 := C.obj_gt (j + 1) (by omega)
      have h2 : (C.obj j).n = 0 := C.obj_gt j (by omega)
      simp [IdempProj.add, IdempProj.mul, h1, h2]
  diff := fun
    | 0 => (Matrix.fromCols
          ((Matrix.kronecker (C.diff 0) Q.mat).submatrix id finProdFinEquiv.symm)
          ((Matrix.kronecker (C.obj 0).mat U).submatrix id finProdFinEquiv.symm)).submatrix
        finProdFinEquiv.symm finSumFinEquiv.symm
    | j + 1 => (Matrix.fromBlocks
          ((Matrix.kronecker (C.diff (j + 1)) Q.mat).submatrix finProdFinEquiv.symm finProdFinEquiv.symm)
          ((Matrix.kronecker (C.obj (j + 1)).mat U).submatrix finProdFinEquiv.symm finProdFinEquiv.symm)
          0
          ((Matrix.kronecker (-(C.diff j)) P.mat).submatrix finProdFinEquiv.symm finProdFinEquiv.symm)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm
  diff_left := fun j => by
    cases j with
    | zero =>
      change ((Matrix.kronecker (C.obj 0).mat Q.mat).submatrix finProdFinEquiv.symm finProdFinEquiv.symm) *
          (Matrix.fromCols
            ((Matrix.kronecker (C.diff 0) Q.mat).submatrix id finProdFinEquiv.symm)
            ((Matrix.kronecker (C.obj 0).mat U).submatrix id finProdFinEquiv.symm)).submatrix
          finProdFinEquiv.symm finSumFinEquiv.symm = _
      rw [sub_prod_mul_sub_prod_sum, mul_fromCols_eq]
      congr 1; congr 1
      · change (Matrix.kronecker (C.obj 0).mat Q.mat).submatrix id id *
            (Matrix.kronecker (C.diff 0) Q.mat).submatrix id finProdFinEquiv.symm = _
        rw [Matrix.submatrix_id_id, mul_sub_id, mul_kron_eq,
          C.diff_left 0, Q.idem]
      · change (Matrix.kronecker (C.obj 0).mat Q.mat).submatrix id id *
            (Matrix.kronecker (C.obj 0).mat U).submatrix id finProdFinEquiv.symm = _
        rw [Matrix.submatrix_id_id, mul_sub_id, mul_kron_eq,
          (C.obj 0).idem, hQU]
    | succ j =>
      change (Matrix.fromBlocks
            ((Matrix.kronecker (C.obj (j + 1)).mat Q.mat).submatrix finProdFinEquiv.symm finProdFinEquiv.symm) 0 0
            ((Matrix.kronecker (C.obj j).mat P.mat).submatrix finProdFinEquiv.symm finProdFinEquiv.symm)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm *
        (Matrix.fromBlocks
            ((Matrix.kronecker (C.diff (j + 1)) Q.mat).submatrix finProdFinEquiv.symm finProdFinEquiv.symm)
            ((Matrix.kronecker (C.obj (j + 1)).mat U).submatrix finProdFinEquiv.symm finProdFinEquiv.symm) 0
            ((Matrix.kronecker (-(C.diff j)) P.mat).submatrix finProdFinEquiv.symm finProdFinEquiv.symm)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm = _
      erw [sub_sum_mul_sub_sum, Matrix.fromBlocks_multiply]
      congr 1; apply sub_fromBlocks_eq <;>
        simp only [mat_mul_zero_eq, mat_zero_mul_eq, add_zero, zero_add, sub_prod_mul_sub_prod,
          mul_kron_eq, C.diff_left, (C.obj (j + 1)).idem, hQU, Q.idem, P.idem, Matrix.mul_neg]
  diff_right := fun j => by
    cases j with
    | zero =>
      change (Matrix.fromCols
            ((Matrix.kronecker (C.diff 0) Q.mat).submatrix id finProdFinEquiv.symm)
            ((Matrix.kronecker (C.obj 0).mat U).submatrix id finProdFinEquiv.symm)).submatrix
          finProdFinEquiv.symm finSumFinEquiv.symm *
        (Matrix.fromBlocks
            ((Matrix.kronecker (C.obj 1).mat Q.mat).submatrix finProdFinEquiv.symm finProdFinEquiv.symm) 0 0
            ((Matrix.kronecker (C.obj 0).mat P.mat).submatrix finProdFinEquiv.symm finProdFinEquiv.symm)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm = _
      rw [sub_prod_mul_sub_sum, fromCols_mul_fromBlocks_eq]
      congr 1; congr 1
      · rw [mat_mul_zero_eq, add_zero, sub_id_prod_mul_sub_prod, mul_kron_eq, C.diff_right 0, Q.idem]
      · rw [mat_mul_zero_eq, zero_add, sub_id_prod_mul_sub_prod, mul_kron_eq, (C.obj 0).idem, hUP]
    | succ j =>
      change (Matrix.fromBlocks
            ((Matrix.kronecker (C.diff (j + 1)) Q.mat).submatrix finProdFinEquiv.symm finProdFinEquiv.symm)
            ((Matrix.kronecker (C.obj (j + 1)).mat U).submatrix finProdFinEquiv.symm finProdFinEquiv.symm) 0
            ((Matrix.kronecker (-(C.diff j)) P.mat).submatrix finProdFinEquiv.symm finProdFinEquiv.symm)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm *
        (Matrix.fromBlocks
            ((Matrix.kronecker (C.obj (j + 2)).mat Q.mat).submatrix finProdFinEquiv.symm finProdFinEquiv.symm) 0 0
            ((Matrix.kronecker (C.obj (j + 1)).mat P.mat).submatrix finProdFinEquiv.symm finProdFinEquiv.symm)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm = _
      erw [sub_sum_mul_sub_sum, Matrix.fromBlocks_multiply]
      congr 1; apply sub_fromBlocks_eq <;>
        simp only [mat_mul_zero_eq, mat_zero_mul_eq, add_zero, zero_add, sub_prod_mul_sub_prod,
          mul_kron_eq, C.diff_right, (C.obj (j + 1)).idem, hUP, Q.idem, P.idem, Matrix.neg_mul]
  diff_sq := fun j => by
    cases j with
    | zero =>
      change (Matrix.fromCols
            ((Matrix.kronecker (C.diff 0) Q.mat).submatrix id finProdFinEquiv.symm)
            ((Matrix.kronecker (C.obj 0).mat U).submatrix id finProdFinEquiv.symm)).submatrix
          finProdFinEquiv.symm finSumFinEquiv.symm *
        (Matrix.fromBlocks
            ((Matrix.kronecker (C.diff 1) Q.mat).submatrix finProdFinEquiv.symm finProdFinEquiv.symm)
            ((Matrix.kronecker (C.obj 1).mat U).submatrix finProdFinEquiv.symm finProdFinEquiv.symm) 0
            ((Matrix.kronecker (-(C.diff 0)) P.mat).submatrix finProdFinEquiv.symm finProdFinEquiv.symm)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm = 0
      rw [sub_prod_mul_sub_sum, fromCols_mul_fromBlocks_eq]
      simp only [mat_mul_zero_eq, add_zero, sub_id_prod_mul_sub_prod, sub_add_eq,
        mul_kron_eq, C.diff_sq 0, zero_kron_eq, sub_zero_eq,
        C.diff_right 0, hQU, Matrix.mul_neg, C.diff_left 0, hUP,
        neg_kron_eq, add_neg_cancel]
      ext i k; dsimp only [Matrix.submatrix_apply]; cases finSumFinEquiv.symm k <;> rfl
    | succ j =>
      change (Matrix.fromBlocks
            ((Matrix.kronecker (C.diff (j + 1)) Q.mat).submatrix finProdFinEquiv.symm finProdFinEquiv.symm)
            ((Matrix.kronecker (C.obj (j + 1)).mat U).submatrix finProdFinEquiv.symm finProdFinEquiv.symm) 0
            ((Matrix.kronecker (-(C.diff j)) P.mat).submatrix finProdFinEquiv.symm finProdFinEquiv.symm)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm *
        (Matrix.fromBlocks
            ((Matrix.kronecker (C.diff (j + 2)) Q.mat).submatrix finProdFinEquiv.symm finProdFinEquiv.symm)
            ((Matrix.kronecker (C.obj (j + 2)).mat U).submatrix finProdFinEquiv.symm finProdFinEquiv.symm) 0
            ((Matrix.kronecker (-(C.diff (j + 1))) P.mat).submatrix finProdFinEquiv.symm finProdFinEquiv.symm)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm = 0
      erw [sub_sum_mul_sub_sum, Matrix.fromBlocks_multiply]
      simp only [mat_mul_zero_eq, mat_zero_mul_eq, add_zero, zero_add,
        sub_prod_mul_sub_prod, sub_add_eq, mul_kron_eq,
        C.diff_sq, zero_kron_eq, sub_zero_eq,
        C.diff_right, hQU, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
        C.diff_left, hUP, neg_kron_eq, add_neg_cancel]
      ext i k; dsimp only [Matrix.submatrix_apply]; cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm k <;> rfl

private lemma cone_null_left {P Q : IdempProj R} {U : Matrix (Fin Q.n) (Fin P.n) R}
    (hQU : Q.mat * U = U) (hUP : U * P.mat = U) {C : ChainCx R} {g : R}
    (hnull : C.isNullBy g) : (C.cone P Q U hQU hUP).isNullBy g := by
  obtain ⟨h, hl, hr, h0, hsucc⟩ := hnull
  refine ⟨fun
    | 0 => (Matrix.fromRows
          ((Matrix.kronecker (h 0) Q.mat).submatrix finProdFinEquiv.symm id) 0).submatrix
        finSumFinEquiv.symm finProdFinEquiv.symm
    | j + 1 => (Matrix.fromBlocks
          ((Matrix.kronecker (h (j + 1)) Q.mat).submatrix finProdFinEquiv.symm finProdFinEquiv.symm) 0 0
          ((Matrix.kronecker (-(h j)) P.mat).submatrix finProdFinEquiv.symm finProdFinEquiv.symm)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm,
    ?_, ?_, ?_, ?_⟩
  · intro j; cases j with
    | zero =>
      dsimp only [ChainCx.cone, IdempProj.add, IdempProj.mul, Matrix.reindex_apply]
      erw [sub_sum_mul_sub_prod, fromBlocks_mul_fromRows_eq]
      congr 1; congr 1
      · erw [mat_zero_mul_eq, mat_add_zero_eq, sub_prod_mul_sub_prod_id, mul_kron_eq, hl 0, Q.idem]
      · erw [mat_zero_mul_eq, mat_mul_zero_eq, mat_add_zero_eq]; rfl
    | succ j =>
      dsimp only [ChainCx.cone, IdempProj.add, IdempProj.mul, Matrix.reindex_apply]
      erw [sub_sum_mul_sub_sum, Matrix.fromBlocks_multiply]
      congr 1; apply sub_fromBlocks_eq
      · erw [mat_zero_mul_eq, mat_add_zero_eq, sub_prod_mul_sub_prod, mul_kron_eq, hl (j + 1), Q.idem]
      · erw [mat_mul_zero_eq, mat_zero_mul_eq, mat_add_zero_eq]
      · erw [mat_zero_mul_eq, mat_mul_zero_eq, mat_add_zero_eq]
      · erw [mat_zero_mul_eq, mat_zero_add_eq, sub_prod_mul_sub_prod, mul_kron_eq, Matrix.mul_neg, hl j, P.idem]
  · intro j; cases j with
    | zero =>
      dsimp only [ChainCx.cone, IdempProj.add, IdempProj.mul, Matrix.reindex_apply]
      erw [sub_sum_prod_mul_sub_prod_prod, fromRows_mul_eq]
      congr 1; congr 1
      · rw [sub_prod_id_mul_sub_id, mul_kron_eq, hr 0, Q.idem]
      · exact mat_zero_mul_eq _
    | succ j =>
      dsimp only [ChainCx.cone, IdempProj.add, IdempProj.mul, Matrix.reindex_apply]
      erw [sub_sum_mul_sub_sum, Matrix.fromBlocks_multiply]
      congr 1; apply sub_fromBlocks_eq
      · erw [mat_zero_mul_eq, mat_add_zero_eq, sub_prod_mul_sub_prod, mul_kron_eq, hr (j + 1), Q.idem]
      · erw [mat_mul_zero_eq, mat_zero_mul_eq, mat_add_zero_eq]
      · erw [mat_zero_mul_eq, mat_mul_zero_eq, mat_add_zero_eq]
      · erw [mat_zero_mul_eq, mat_zero_add_eq, sub_prod_mul_sub_prod, mul_kron_eq, Matrix.neg_mul, hr j, P.idem]
  · dsimp only [ChainCx.cone, IdempProj.add, IdempProj.mul, Matrix.reindex_apply]
    erw [sub_prod_sum_mul_sub_sum_prod, fromCols_mul_fromRows_eq, mat_mul_zero_eq]
    rw [add_zero]
    erw [sub_id_prod_mul_sub_prod_id, mul_kron_eq, h0, Q.idem, smul_kron_eq]; rfl
  · intro j; cases j with
    | zero =>
      dsimp only [ChainCx.cone, IdempProj.add, IdempProj.mul, Matrix.reindex_apply]
      erw [sub_sum_mul_sub_sum, sub_sum_mul_sub_prod_sum, sub_add_eq, sub_smul_eq]
      congr 1
      erw [Matrix.fromBlocks_multiply, fromRows_mul_fromCols_eq, Matrix.fromBlocks_add,
        smul_fromBlocks_eq]
      apply sub_fromBlocks_eq
      · erw [mat_mul_zero_eq, mat_add_zero_eq, sub_prod_mul_sub_prod, sub_prod_id_mul_sub_id_prod,
          sub_add_eq, mul_kron_eq, mul_kron_eq, add_kron_eq, hsucc 0, Q.idem, smul_kron_eq]; rfl
      · erw [mat_mul_zero_eq, mat_zero_add_eq, sub_prod_mul_sub_prod, sub_prod_id_mul_sub_id_prod,
          sub_add_eq, mul_kron_eq, mul_kron_eq, Matrix.mul_neg, hl 0, hr 0, hUP, hQU, neg_kron_eq,
          neg_add_cancel, sub_zero_eq]
      · erw [mat_zero_mul_eq, mat_mul_zero_eq, mat_zero_mul_eq, mat_add_zero_eq, mat_add_zero_eq]
      · erw [mat_zero_mul_eq, mat_zero_mul_eq, mat_zero_add_eq, mat_add_zero_eq,
          sub_prod_mul_sub_prod, mul_kron_eq, Matrix.neg_mul, Matrix.mul_neg, neg_neg, h0, P.idem,
          smul_kron_eq]; rfl
    | succ j =>
      dsimp only [ChainCx.cone, IdempProj.add, IdempProj.mul, Matrix.reindex_apply]
      erw [sub_sum_mul_sub_sum, sub_sum_mul_sub_sum, sub_add_eq, sub_smul_eq]
      congr 1
      erw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
        smul_fromBlocks_eq]
      apply sub_fromBlocks_eq
      · erw [mat_mul_zero_eq, mat_zero_mul_eq, mat_add_zero_eq, mat_add_zero_eq,
          sub_prod_mul_sub_prod, sub_prod_mul_sub_prod, sub_add_eq, mul_kron_eq, mul_kron_eq,
          add_kron_eq, hsucc (j + 1), Q.idem, smul_kron_eq]; rfl
      · erw [mat_mul_zero_eq, mat_zero_mul_eq, mat_zero_add_eq, mat_add_zero_eq,
          sub_prod_mul_sub_prod, sub_prod_mul_sub_prod, sub_add_eq, mul_kron_eq, mul_kron_eq,
          Matrix.mul_neg, hl (j + 1), hr (j + 1), hUP, hQU, neg_kron_eq, neg_add_cancel,
          sub_zero_eq]
      · erw [mat_zero_mul_eq, mat_mul_zero_eq, mat_zero_mul_eq, mat_mul_zero_eq,
          mat_add_zero_eq, mat_add_zero_eq]
      · erw [mat_zero_mul_eq, mat_zero_mul_eq, mat_zero_add_eq, mat_zero_add_eq,
          sub_prod_mul_sub_prod, sub_prod_mul_sub_prod, sub_add_eq, mul_kron_eq, mul_kron_eq]
        simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, add_kron_eq, hsucc j, P.idem,
          smul_kron_eq]; rfl

private lemma cone_null_right {P Q : IdempProj R}
    {U : Matrix (Fin Q.n) (Fin P.n) R} {V : Matrix (Fin P.n) (Fin Q.n) R}
    (hQU : Q.mat * U = U) (hUP : U * P.mat = U)
    (hPV : P.mat * V = V) (hVQ : V * Q.mat = V)
    {g : R} (hVU : V * U = g • P.mat) (hUV : U * V = g • Q.mat) (C : ChainCx R) :
    (C.cone P Q U hQU hUP).isNullBy g := by
  refine ⟨fun
    | 0 => (Matrix.fromRows 0
          ((Matrix.kronecker (C.obj 0).mat V).submatrix finProdFinEquiv.symm id)).submatrix
        finSumFinEquiv.symm finProdFinEquiv.symm
    | j + 1 => (Matrix.fromBlocks 0 0
          ((Matrix.kronecker (C.obj (j + 1)).mat V).submatrix finProdFinEquiv.symm finProdFinEquiv.symm)
          0).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm,
    ?_, ?_, ?_, ?_⟩
  · intro j; cases j with
    | zero =>
      dsimp only [ChainCx.cone, IdempProj.add, IdempProj.mul, Matrix.reindex_apply]
      erw [sub_sum_mul_sub_prod, fromBlocks_mul_fromRows_eq]
      congr 1; congr 1
      · erw [mat_mul_zero_eq, mat_zero_mul_eq, mat_add_zero_eq]; rfl
      · erw [mat_zero_mul_eq, mat_zero_add_eq, sub_prod_mul_sub_prod_id, mul_kron_eq, (C.obj 0).idem, hPV]
    | succ j =>
      dsimp only [ChainCx.cone, IdempProj.add, IdempProj.mul, Matrix.reindex_apply]
      erw [sub_sum_mul_sub_sum, Matrix.fromBlocks_multiply]
      congr 1; apply sub_fromBlocks_eq
      · erw [mat_mul_zero_eq, mat_zero_mul_eq, mat_add_zero_eq]; rfl
      · erw [mat_mul_zero_eq, mat_zero_mul_eq, mat_add_zero_eq]; rfl
      · erw [mat_zero_mul_eq, mat_zero_add_eq, sub_prod_mul_sub_prod, mul_kron_eq, (C.obj (j + 1)).idem, hPV]
      · erw [mat_zero_mul_eq, mat_mul_zero_eq, mat_add_zero_eq]
  · intro j; cases j with
    | zero =>
      dsimp only [ChainCx.cone, IdempProj.add, IdempProj.mul, Matrix.reindex_apply]
      erw [sub_sum_prod_mul_sub_prod_prod, fromRows_mul_eq]
      congr 1; congr 1
      · exact mat_zero_mul_eq _
      · rw [sub_prod_id_mul_sub_id, mul_kron_eq, (C.obj 0).idem, hVQ]
    | succ j =>
      dsimp only [ChainCx.cone, IdempProj.add, IdempProj.mul, Matrix.reindex_apply]
      erw [sub_sum_mul_sub_sum, Matrix.fromBlocks_multiply]
      congr 1; apply sub_fromBlocks_eq
      · erw [mat_zero_mul_eq, mat_zero_mul_eq, mat_add_zero_eq]
      · erw [mat_zero_mul_eq, mat_zero_mul_eq, mat_add_zero_eq]; rfl
      · erw [mat_mul_zero_eq, mat_add_zero_eq, sub_prod_mul_sub_prod, mul_kron_eq, (C.obj (j + 1)).idem, hVQ]
      · erw [mat_mul_zero_eq, mat_zero_mul_eq, mat_add_zero_eq]; rfl
  · dsimp only [ChainCx.cone, IdempProj.add, IdempProj.mul, Matrix.reindex_apply]
    erw [sub_prod_sum_mul_sub_sum_prod, fromCols_mul_fromRows_eq, mat_mul_zero_eq]
    rw [zero_add]
    erw [sub_id_prod_mul_sub_prod_id, mul_kron_eq, (C.obj 0).idem, hUV, kron_smul_eq]; rfl
  · intro j; cases j with
    | zero =>
      dsimp only [ChainCx.cone, IdempProj.add, IdempProj.mul, Matrix.reindex_apply]
      erw [sub_sum_mul_sub_sum, sub_sum_mul_sub_prod_sum, sub_add_eq, sub_smul_eq]
      congr 1
      erw [Matrix.fromBlocks_multiply, fromRows_mul_fromCols_eq, Matrix.fromBlocks_add,
        smul_fromBlocks_eq]
      apply sub_fromBlocks_eq
      · erw [mat_mul_zero_eq, mat_zero_mul_eq, mat_zero_add_eq, mat_add_zero_eq,
          sub_prod_mul_sub_prod, mul_kron_eq, (C.obj 1).idem, hUV, kron_smul_eq]; rfl
      · erw [mat_mul_zero_eq, mat_mul_zero_eq, mat_zero_mul_eq, mat_add_zero_eq, mat_add_zero_eq]; rfl
      · erw [mat_zero_mul_eq, mat_zero_add_eq, sub_prod_mul_sub_prod, sub_prod_id_mul_sub_id_prod,
          sub_add_eq, mul_kron_eq, mul_kron_eq, Matrix.neg_mul, C.diff_right 0, hPV,
          C.diff_left 0, hVQ, neg_kron_eq, neg_add_cancel, sub_zero_eq]
      · erw [mat_zero_mul_eq, mat_mul_zero_eq, mat_zero_add_eq, mat_zero_add_eq,
          sub_prod_id_mul_sub_id_prod, mul_kron_eq, (C.obj 0).idem, hVU, kron_smul_eq]; rfl
    | succ j =>
      dsimp only [ChainCx.cone, IdempProj.add, IdempProj.mul, Matrix.reindex_apply]
      erw [sub_sum_mul_sub_sum, sub_sum_mul_sub_sum, sub_add_eq, sub_smul_eq]
      congr 1
      erw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
        smul_fromBlocks_eq]
      apply sub_fromBlocks_eq
      · erw [mat_mul_zero_eq, mat_zero_mul_eq, mat_zero_mul_eq, mat_zero_add_eq, mat_add_zero_eq, mat_add_zero_eq,
          sub_prod_mul_sub_prod, mul_kron_eq, (C.obj (j + 2)).idem, hUV, kron_smul_eq]; rfl
      · erw [mat_mul_zero_eq, mat_mul_zero_eq, mat_zero_mul_eq, mat_zero_mul_eq,
          mat_add_zero_eq, mat_add_zero_eq]; rfl
      · erw [mat_zero_mul_eq, mat_zero_mul_eq, mat_zero_add_eq, mat_add_zero_eq,
          sub_prod_mul_sub_prod, sub_prod_mul_sub_prod, sub_add_eq, mul_kron_eq, mul_kron_eq,
          Matrix.neg_mul, C.diff_right (j + 1), hPV, C.diff_left (j + 1), hVQ,
          neg_kron_eq, neg_add_cancel, sub_zero_eq]
      · erw [mat_zero_mul_eq, mat_mul_zero_eq, mat_zero_mul_eq, mat_zero_add_eq, mat_add_zero_eq, mat_zero_add_eq,
          sub_prod_mul_sub_prod, mul_kron_eq, (C.obj (j + 1)).idem, hVU, kron_smul_eq]; rfl

private lemma nullBy_linear_comb {C : ChainCx R} {g₁ g₂ : R} (r₁ r₂ : R)
    (h1 : C.isNullBy g₁) (h2 : C.isNullBy g₂) :
    C.isNullBy (r₁ * g₁ + r₂ * g₂) := by
  obtain ⟨ha, hal, har, ha0, has⟩ := h1
  obtain ⟨hb, hbl, hbr, hb0, hbs⟩ := h2
  refine ⟨fun j => r₁ • ha j + r₂ • hb j, ?_, ?_, ?_, ?_⟩
  · intro j; rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hal j, hbl j]
  · intro j; rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, har j, hbr j]
  · rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, ha0, hb0, smul_smul, smul_smul, add_smul]
  · intro j
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul]
    have : r₁ • (C.diff (j + 1) * ha (j + 1)) + r₂ • (C.diff (j + 1) * hb (j + 1)) +
        (r₁ • (ha j * C.diff j) + r₂ • (hb j * C.diff j)) =
        r₁ • (C.diff (j + 1) * ha (j + 1) + ha j * C.diff j) +
        r₂ • (C.diff (j + 1) * hb (j + 1) + hb j * C.diff j) := by
      simp only [smul_add]; abel
    rw [this, has j, hbs j, smul_smul, smul_smul, add_smul]

private def ChainCx.euler (C : ChainCx R) : K0 R :=
  letI := k0CommRing R
  ∑ j ∈ Finset.range (C.len + 1),
    ((-1 : K0 R) ^ j) * mkK0 (C.obj j) IdempProj.zero

private lemma euler_unit : (ChainCx.unit : ChainCx R).euler = @One.one (K0 R) (k0CommRing R).toOne := by
  letI := k0CommRing R
  dsimp only [ChainCx.euler, ChainCx.unit]
  rw [Finset.sum_range_one, pow_zero, one_mul]
  rfl

private lemma euler_cone (P Q : IdempProj R) (U : Matrix (Fin Q.n) (Fin P.n) R)
    (hQU : Q.mat * U = U) (hUP : U * P.mat = U) (C : ChainCx R) :
    (C.cone P Q U hQU hUP).euler =
      @HMul.hMul (K0 R) (K0 R) (K0 R) (@instHMul _ (k0CommRing R).toMul)
        C.euler (mkK0 Q P) := by
  letI := k0CommRing R
  have hmk_add : ∀ A B : IdempProj R,
      mkK0 (IdempProj.add A B) IdempProj.zero = mkK0 A IdempProj.zero + mkK0 B IdempProj.zero :=
    fun A B => by
      change mkK0 (IdempProj.add A B) IdempProj.zero = mkK0 (IdempProj.add A B) (IdempProj.add IdempProj.zero IdempProj.zero)
      exact (mkK0_eq_iff _ _ _ _).mpr
        (k0Rel_of_equiv (proj_equiv_refl _) (proj_equiv_symm (proj_equiv_add_zero _)))
  have hmk_mul : ∀ A B : IdempProj R,
      mkK0 (IdempProj.mul A B) IdempProj.zero = mkK0 A IdempProj.zero * mkK0 B IdempProj.zero :=
    fun A B => (mkK0_eq_iff _ _ _ _).mpr
      (k0Rel_of_equiv
        (proj_equiv_symm (proj_equiv_trans
          (proj_equiv_add (proj_equiv_refl _) (proj_equiv_mul_zero _))
          (proj_equiv_add_zero _)))
        (proj_equiv_symm (proj_equiv_trans
          (proj_equiv_add (proj_equiv_mul_zero _)
            (proj_equiv_trans (proj_equiv_mul_comm _ _) (proj_equiv_mul_zero _)))
          (proj_equiv_add_zero _))))
  have hmk_sub : mkK0 Q P = mkK0 Q IdempProj.zero - mkK0 P IdempProj.zero := by
    rw [sub_eq_add_neg]
    change mkK0 Q P = mkK0 Q IdempProj.zero + mkK0 IdempProj.zero P
    exact (mkK0_eq_iff _ _ _ _).mpr (k0Rel_of_equiv
      (proj_equiv_symm (proj_equiv_add_zero Q))
      (proj_equiv_symm (proj_equiv_trans (proj_equiv_add_comm _ _) (proj_equiv_add_zero P))))
  dsimp only [ChainCx.euler, ChainCx.cone]
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_mul, hmk_mul]
  have hsplit : ∑ k ∈ Finset.range (C.len + 1),
      (-1 : K0 R) ^ (k + 1) * mkK0 (IdempProj.add (IdempProj.mul (C.obj (k + 1)) Q)
        (IdempProj.mul (C.obj k) P)) IdempProj.zero =
      (∑ k ∈ Finset.range (C.len + 1),
        (-1 : K0 R) ^ (k + 1) * (mkK0 (C.obj (k + 1)) IdempProj.zero * mkK0 Q IdempProj.zero)) +
      (∑ k ∈ Finset.range (C.len + 1),
        (-1 : K0 R) ^ (k + 1) * (mkK0 (C.obj k) IdempProj.zero * mkK0 P IdempProj.zero)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [hmk_add, hmk_mul, hmk_mul, mul_add]
  rw [hsplit]
  have hzero_top : mkK0 (C.obj (C.len + 1)) IdempProj.zero = 0 := by
    have hn : (C.obj (C.len + 1)).n = 0 := C.obj_gt (C.len + 1) (by omega)
    exact mkK0_of_equiv ⟨0, 0,
      by ext i; exact Fin.elim0 i, by ext i; exact Fin.elim0 i,
      by ext i; exact Fin.elim0 (hn ▸ i), by ext _ j; exact Fin.elim0 j,
      by ext i; exact Fin.elim0 (hn ▸ i), by ext i; exact Fin.elim0 i⟩
  have hshift :
      (∑ k ∈ Finset.range (C.len + 1),
        (-1 : K0 R) ^ (k + 1) * (mkK0 (C.obj (k + 1)) IdempProj.zero * mkK0 Q IdempProj.zero)) +
      mkK0 (C.obj 0) IdempProj.zero * mkK0 Q IdempProj.zero =
      (∑ k ∈ Finset.range (C.len + 1),
        (-1 : K0 R) ^ k * mkK0 (C.obj k) IdempProj.zero) * mkK0 Q IdempProj.zero := by
    have := Finset.sum_range_succ'
      (fun k => (-1 : K0 R) ^ k * (mkK0 (C.obj k) IdempProj.zero * mkK0 Q IdempProj.zero)) (C.len + 1)
    rw [Finset.sum_range_succ] at this
    rw [hzero_top] at this
    simp only [zero_mul, mul_zero, add_zero, pow_zero, one_mul] at this
    rw [← this, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _; ring
  rw [hmk_sub, mul_sub, add_right_comm, hshift, sub_eq_add_neg]
  congr 1
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _; rw [pow_succ]; ring

/-- Contractible bounded chain complex has zero Euler characteristic in `K0 R`. -/
private lemma euler_eq_zero_of_nullBy_one (C : ChainCx R) (hnull : C.isNullBy 1) :
    C.euler = @Zero.zero (K0 R) (k0CommRing R).toZero := by
  letI := k0CommRing R
  obtain ⟨h, hl, hr, h0, hsucc⟩ := hnull
  -- Collect all degrees `0 .. C.len` into a single graded direct sum split by parity.
  let degE := (Finset.range (C.len + 1)).filter (fun j => j % 2 = 0)
  let degO := (Finset.range (C.len + 1)).filter (fun j => j % 2 = 1)
  let ιE := Σ j : { j : ℕ // j ∈ degE }, Fin (C.obj j.1).n
  let ιO := Σ j : { j : ℕ // j ∈ degO }, Fin (C.obj j.1).n
  let eE : ιE ≃ Fin (Fintype.card ιE) := Fintype.equivFin ιE
  let eO : ιO ≃ Fin (Fintype.card ιO) := Fintype.equivFin ιO
  let matE : Matrix ιE ιE R := fun a b =>
    if he : a.1.1 = b.1.1 then (C.obj a.1.1).mat a.2 (he ▸ b.2) else 0
  let matO : Matrix ιO ιO R := fun a b =>
    if he : a.1.1 = b.1.1 then (C.obj a.1.1).mat a.2 (he ▸ b.2) else 0
  have hmatE_idem : matE * matE = matE := by
    ext ⟨⟨j1, hj1⟩, a⟩ ⟨⟨j2, hj2⟩, b⟩
    rw [Matrix.mul_apply, Fintype.sum_sigma]; dsimp only [matE]
    by_cases he : j1 = j2
    · subst he
      rw [Finset.sum_eq_single ⟨j1, hj1⟩]
      · simpa [Matrix.mul_apply] using congrFun (congrFun (C.obj j1).idem a) b
      · intro k _ hk; simp [show j1 ≠ k.1 from fun h => hk (Subtype.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [dif_neg he]
      apply Finset.sum_eq_zero; intro k _
      by_cases hk : j1 = k.1
      · simp [dif_neg (show k.1 ≠ j2 by omega)]
      · simp [dif_neg hk]
  have hmatO_idem : matO * matO = matO := by
    ext ⟨⟨j1, hj1⟩, a⟩ ⟨⟨j2, hj2⟩, b⟩
    rw [Matrix.mul_apply, Fintype.sum_sigma]; dsimp only [matO]
    by_cases he : j1 = j2
    · subst he
      rw [Finset.sum_eq_single ⟨j1, hj1⟩]
      · simpa [Matrix.mul_apply] using congrFun (congrFun (C.obj j1).idem a) b
      · intro k _ hk; simp [show j1 ≠ k.1 from fun h => hk (Subtype.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [dif_neg he]
      apply Finset.sum_eq_zero; intro k _
      by_cases hk : j1 = k.1
      · simp [dif_neg (show k.1 ≠ j2 by omega)]
      · simp [dif_neg hk]
  -- Define d + h as matrices between ιE and ιO (with explicit degree tracking!).
  let dEO : Matrix ιO ιE R := fun a b =>
    if he : a.1.1 + 1 = b.1.1 then C.diff a.1.1 a.2 (he ▸ b.2) else 0
  let dOE : Matrix ιE ιO R := fun a b =>
    if he : a.1.1 + 1 = b.1.1 then C.diff a.1.1 a.2 (he ▸ b.2) else 0
  let hEO : Matrix ιO ιE R := fun a b =>
    if he : b.1.1 + 1 = a.1.1 then h b.1.1 (he ▸ a.2) b.2 else 0
  let hOE : Matrix ιE ιO R := fun a b =>
    if he : b.1.1 + 1 = a.1.1 then h b.1.1 (he ▸ a.2) b.2 else 0
  -- Key nilpotent endomorphisms: NE := hOE * hEO raises degree by 2; NO := hEO * hOE raises degree by 2!
  let F : Matrix ιO ιE R := dEO + hEO
  let G0 : Matrix ιE ιO R := dOE + hOE
  let NE : Matrix ιE ιE R := hOE * hEO
  let NO : Matrix ιO ιO R := hEO * hOE
  have hNE_deg : ∀ (a b : ιE), NE a b ≠ 0 → a.1.1 = b.1.1 + 2 := by
    intro a b hne
    simp only [NE, Matrix.mul_apply, Fintype.sum_sigma] at hne
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have h1 : k.1.1 + 1 = a.1.1 := by
      by_contra hne1; exact left_ne_zero_of_mul hk (by simp [hOE, hne1])
    have h2 : b.1.1 + 1 = k.1.1 := by
      by_contra hne2; exact right_ne_zero_of_mul hk (by simp [hEO, hne2])
    omega
  have hNO_deg : ∀ (a b : ιO), NO a b ≠ 0 → a.1.1 = b.1.1 + 2 := by
    intro a b hne
    simp only [NO, Matrix.mul_apply, Fintype.sum_sigma] at hne
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have h1 : k.1.1 + 1 = a.1.1 := by
      by_contra hne1; exact left_ne_zero_of_mul hk (by simp [hEO, hne1])
    have h2 : b.1.1 + 1 = k.1.1 := by
      by_contra hne2; exact right_ne_zero_of_mul hk (by simp [hOE, hne2])
    omega
  -- Prove pow of degree-raising matrix is 0!
  have pow_zero_of_deg : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (deg : ι → ℕ) (B : ℕ)
      (M : Matrix ι ι R),
      (∀ a, deg a ≤ B) → (∀ a b, M a b ≠ 0 → deg a = deg b + 2) →
      ∀ m : ℕ, (∀ a b, (M ^ m) a b ≠ 0 → deg a = deg b + 2 * m) := by
    intro ι _ _ deg B M _ hdeg m
    induction m with
    | zero =>
      intro a b hne
      simp only [pow_zero, Matrix.one_apply] at hne
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab] at hne
    | succ m ih =>
      intro a b hne
      rw [pow_succ'] at hne
      simp only [Matrix.mul_apply] at hne
      obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have h1 := hdeg a c (left_ne_zero_of_mul hc)
      have h2 := ih c b (right_ne_zero_of_mul hc)
      omega
  have hNE_pow : NE ^ (C.len + 1) = 0 := by
    ext a b; by_contra hne
    have := pow_zero_of_deg (fun x : ιE => x.1.1) C.len NE
      (fun x => by have hx := (Finset.mem_filter.mp x.1.2).1; exact Nat.le_of_lt_succ (Finset.mem_range.mp hx))
      hNE_deg (C.len + 1) a b hne
    have ha := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp a.1.2).1)
    omega
  have hNO_pow : NO ^ (C.len + 1) = 0 := by
    ext a b; by_contra hne
    have := pow_zero_of_deg (fun x : ιO => x.1.1) C.len NO
      (fun x => by have hx := (Finset.mem_filter.mp x.1.2).1; exact Nat.le_of_lt_succ (Finset.mem_range.mp hx))
      hNO_deg (C.len + 1) a b hne
    have ha := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp a.1.2).1)
    omega
  -- Check boundary identities: d² = 0, dh + hd = mat, F*matE = F, matO*F = F, G0*matO = G0, matE*G0 = G0
  have hd_leftE : matE * dOE = dOE := by
    ext ⟨⟨j1, hj1⟩, a⟩ ⟨⟨j2, hj2⟩, b⟩
    rw [Matrix.mul_apply, Fintype.sum_sigma]; dsimp only [matE, dOE]
    rw [Finset.sum_eq_single ⟨j1, hj1⟩]
    · by_cases he : j1 + 1 = j2
      · subst he; simpa [Matrix.mul_apply] using congrFun (congrFun (C.diff_left j1) a) b
      · simp [he]
    · intro k _ hk; simp [show j1 ≠ k.1 from fun h => hk (Subtype.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hd_rightE : dOE * matO = dOE := by
    ext ⟨⟨j1, hj1⟩, a⟩ ⟨⟨j2, hj2⟩, b⟩
    rw [Matrix.mul_apply, Fintype.sum_sigma]; dsimp only [matO, dOE]
    rw [Finset.sum_eq_single ⟨j2, hj2⟩]
    · by_cases he : j1 + 1 = j2
      · subst he; simpa [Matrix.mul_apply] using congrFun (congrFun (C.diff_right j1) a) b
      · simp [he]
    · intro k _ hk; simp [show k.1 ≠ j2 from fun h => hk (Subtype.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hd_leftO : matO * dEO = dEO := by
    ext ⟨⟨j1, hj1⟩, a⟩ ⟨⟨j2, hj2⟩, b⟩
    rw [Matrix.mul_apply, Fintype.sum_sigma]; dsimp only [matO, dEO]
    rw [Finset.sum_eq_single ⟨j1, hj1⟩]
    · by_cases he : j1 + 1 = j2
      · subst he; simpa [Matrix.mul_apply] using congrFun (congrFun (C.diff_left j1) a) b
      · simp [he]
    · intro k _ hk; simp [show j1 ≠ k.1 from fun h => hk (Subtype.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hd_rightO : dEO * matE = dEO := by
    ext ⟨⟨j1, hj1⟩, a⟩ ⟨⟨j2, hj2⟩, b⟩
    rw [Matrix.mul_apply, Fintype.sum_sigma]; dsimp only [matE, dEO]
    rw [Finset.sum_eq_single ⟨j2, hj2⟩]
    · by_cases he : j1 + 1 = j2
      · subst he; simpa [Matrix.mul_apply] using congrFun (congrFun (C.diff_right j1) a) b
      · simp [he]
    · intro k _ hk; simp [show k.1 ≠ j2 from fun h => hk (Subtype.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hh_leftE : matE * hOE = hOE := by
    ext ⟨⟨j1, hj1⟩, a⟩ ⟨⟨j2, hj2⟩, b⟩
    rw [Matrix.mul_apply, Fintype.sum_sigma]; dsimp only [matE, hOE]
    rw [Finset.sum_eq_single ⟨j1, hj1⟩]
    · by_cases he : j2 + 1 = j1
      · subst he; simpa [Matrix.mul_apply] using congrFun (congrFun (hl j2) a) b
      · simp [he]
    · intro k _ hk; simp [show j1 ≠ k.1 from fun h => hk (Subtype.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hh_rightE : hOE * matO = hOE := by
    ext ⟨⟨j1, hj1⟩, a⟩ ⟨⟨j2, hj2⟩, b⟩
    rw [Matrix.mul_apply, Fintype.sum_sigma]; dsimp only [matO, hOE]
    rw [Finset.sum_eq_single ⟨j2, hj2⟩]
    · by_cases he : j2 + 1 = j1
      · subst he; simpa [Matrix.mul_apply] using congrFun (congrFun (hr j2) a) b
      · simp [he]
    · intro k _ hk; simp [show k.1 ≠ j2 from fun h => hk (Subtype.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hh_leftO : matO * hEO = hEO := by
    ext ⟨⟨j1, hj1⟩, a⟩ ⟨⟨j2, hj2⟩, b⟩
    rw [Matrix.mul_apply, Fintype.sum_sigma]; dsimp only [matO, hEO]
    rw [Finset.sum_eq_single ⟨j1, hj1⟩]
    · by_cases he : j2 + 1 = j1
      · subst he; simpa [Matrix.mul_apply] using congrFun (congrFun (hl j2) a) b
      · simp [he]
    · intro k _ hk; simp [show j1 ≠ k.1 from fun h => hk (Subtype.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hh_rightO : hEO * matE = hEO := by
    ext ⟨⟨j1, hj1⟩, a⟩ ⟨⟨j2, hj2⟩, b⟩
    rw [Matrix.mul_apply, Fintype.sum_sigma]; dsimp only [matE, hEO]
    rw [Finset.sum_eq_single ⟨j2, hj2⟩]
    · by_cases he : j2 + 1 = j1
      · subst he; simpa [Matrix.mul_apply] using congrFun (congrFun (hr j2) a) b
      · simp [he]
    · intro k _ hk; simp [show k.1 ≠ j2 from fun h => hk (Subtype.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hd_sqE : dOE * dEO = 0 := by
    ext ⟨⟨j1, hj1⟩, a⟩ ⟨⟨j2, hj2⟩, b⟩
    rw [Matrix.mul_apply, Fintype.sum_sigma, Matrix.zero_apply]; dsimp only [dOE, dEO]
    apply Finset.sum_eq_zero; intro ⟨k, hk⟩ _
    by_cases h1 : j1 + 1 = k
    · by_cases h2 : k + 1 = j2
      · subst h1; subst h2; simpa [Matrix.mul_apply] using congrFun (congrFun (C.diff_sq j1) a) b
      · simp [h2]
    · simp [h1]
  have hd_sqO : dEO * dOE = 0 := by
    ext ⟨⟨j1, hj1⟩, a⟩ ⟨⟨j2, hj2⟩, b⟩
    rw [Matrix.mul_apply, Fintype.sum_sigma, Matrix.zero_apply]; dsimp only [dEO, dOE]
    apply Finset.sum_eq_zero; intro ⟨k, hk⟩ _
    by_cases h1 : j1 + 1 = k
    · by_cases h2 : k + 1 = j2
      · subst h1; subst h2; simpa [Matrix.mul_apply] using congrFun (congrFun (C.diff_sq j1) a) b
      · simp [h2]
    · simp [h1]
  have hhtE : dOE * hEO + hOE * dEO = matE := by
    ext ⟨⟨j1, hj1⟩, a⟩ ⟨⟨j2, hj2⟩, b⟩
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_sigma]
    dsimp only [dOE, hEO, hOE, dEO, matE]
    by_cases he : j1 = j2
    · subst he
      rw [dif_pos rfl]
      have hj1_lt : j1 < C.len + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hj1).1
      have hj1_ev : j1 % 2 = 0 := (Finset.mem_filter.mp hj1).2
      have hterm1 : (∑ k : { j : ℕ // j ∈ degO }, ∑ x,
            (if he1 : j1 + 1 = k.1 then C.diff j1 a (he1 ▸ x) else 0) *
            (if he2 : j1 + 1 = k.1 then h j1 (he2 ▸ x) b else 0)) =
          (C.diff j1 * h j1) a b := by
        by_cases hmem : j1 + 1 ∈ degO
        · rw [Finset.sum_eq_single ⟨j1 + 1, hmem⟩]
          · simp [Matrix.mul_apply]
          · intro k _ hk; simp [show j1 + 1 ≠ k.1 from fun h => hk (Subtype.ext h.symm)]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hgt : C.len < j1 + 1 := by
            by_contra hc; apply hmem
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by first | (have := hj1_ev; omega) | (have := hj1_odd; omega)⟩
          have hn0 : (C.obj (j1 + 1)).n = 0 := C.obj_gt (j1 + 1) hgt
          simp only [Matrix.mul_apply]
          rw [Finset.sum_eq_zero (fun x _ => Fin.elim0 (hn0 ▸ x))]
          apply Finset.sum_eq_zero; intro k _
          have : j1 + 1 ≠ k.1 := fun h => hmem (h ▸ k.2)
          simp [this]
      cases j1 with
      | zero =>
        rw [hterm1]
        have hterm2 : (∑ k : { j : ℕ // j ∈ degO }, ∑ x,
              (if he1 : k.1 + 1 = 0 then h k.1 (he1 ▸ a) x else 0) *
              (if he2 : k.1 + 1 = 0 then C.diff k.1 x (he2 ▸ b) else 0)) = 0 := by
          apply Finset.sum_eq_zero; intro k _; simp
        rw [hterm2, add_zero]
        simpa [Matrix.mul_apply] using congrFun (congrFun h0 a) b
      | succ j =>
        rw [hterm1]
        have hmem_p : j ∈ degO := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by omega⟩
        have hterm2 : (∑ k : { j : ℕ // j ∈ degO }, ∑ x,
              (if he1 : k.1 + 1 = j + 1 then h k.1 (he1 ▸ a) x else 0) *
              (if he2 : k.1 + 1 = j + 1 then C.diff k.1 x (he2 ▸ b) else 0)) =
            (h j * C.diff j) a b := by
          rw [Finset.sum_eq_single ⟨j, hmem_p⟩]
          · simp [dif_pos rfl, Matrix.mul_apply]
          · intro k _ hk; apply Finset.sum_eq_zero; intro x _; rw [dif_neg (show k.1 + 1 ≠ j + 1 from fun h => hk (Subtype.ext (Nat.succ.inj h))), zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hterm2]
        simpa [Matrix.add_apply] using congrFun (congrFun (hsucc j) a) b
    · rw [dif_neg he]
      have hz1 : ∀ k : { j : ℕ // j ∈ degO }, ∀ x,
          (if he1 : j1 + 1 = k.1 then C.diff j1 a (he1 ▸ x) else 0) *
          (if he2 : j2 + 1 = k.1 then h j2 (he2 ▸ x) b else 0) = 0 := fun k _ => by
        by_cases h1 : j1 + 1 = k.1
        · simp [dif_neg (show j2 + 1 ≠ k.1 by intro h2; exact he (by omega))]
        · simp [dif_neg h1]
      have hz2 : ∀ k : { j : ℕ // j ∈ degO }, ∀ x,
          (if he1 : k.1 + 1 = j1 then h k.1 (he1 ▸ a) x else 0) *
          (if he2 : k.1 + 1 = j2 then C.diff k.1 x (he2 ▸ b) else 0) = 0 := fun k _ => by
        by_cases h1 : k.1 + 1 = j1
        · simp [dif_neg (show k.1 + 1 ≠ j2 by intro h2; exact he (by omega))]
        · simp [dif_neg h1]
      simp [hz1, hz2]
  have hhtO : dEO * hOE + hEO * dOE = matO := by
    ext ⟨⟨j1, hj1⟩, a⟩ ⟨⟨j2, hj2⟩, b⟩
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_sigma]
    dsimp only [dEO, hOE, hEO, dOE, matO]
    by_cases he : j1 = j2
    · subst he
      rw [dif_pos rfl]
      have hj1_lt : j1 < C.len + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hj1).1
      have hj1_odd : j1 % 2 = 1 := (Finset.mem_filter.mp hj1).2
      have hterm1 : (∑ k : { j : ℕ // j ∈ degE }, ∑ x,
            (if he1 : j1 + 1 = k.1 then C.diff j1 a (he1 ▸ x) else 0) *
            (if he2 : j1 + 1 = k.1 then h j1 (he2 ▸ x) b else 0)) =
          (C.diff j1 * h j1) a b := by
        by_cases hmem : j1 + 1 ∈ degE
        · rw [Finset.sum_eq_single ⟨j1 + 1, hmem⟩]
          · simp [Matrix.mul_apply]
          · intro k _ hk; simp [show j1 + 1 ≠ k.1 from fun h => hk (Subtype.ext h.symm)]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hgt : C.len < j1 + 1 := by
            by_contra hc; apply hmem
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by first | (have := hj1_ev; omega) | (have := hj1_odd; omega)⟩
          have hn0 : (C.obj (j1 + 1)).n = 0 := C.obj_gt (j1 + 1) hgt
          simp only [Matrix.mul_apply]
          rw [Finset.sum_eq_zero (fun x _ => Fin.elim0 (hn0 ▸ x))]
          apply Finset.sum_eq_zero; intro k _
          have : j1 + 1 ≠ k.1 := fun h => hmem (h ▸ k.2)
          simp [this]
      cases j1 with
      | zero => simp at hj1_odd
      | succ j =>
        rw [hterm1]
        have hmem_p : j ∈ degE := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by omega⟩
        have hterm2 : (∑ k : { j : ℕ // j ∈ degE }, ∑ x,
              (if he1 : k.1 + 1 = j + 1 then h k.1 (he1 ▸ a) x else 0) *
              (if he2 : k.1 + 1 = j + 1 then C.diff k.1 x (he2 ▸ b) else 0)) =
            (h j * C.diff j) a b := by
          rw [Finset.sum_eq_single ⟨j, hmem_p⟩]
          · simp [dif_pos rfl, Matrix.mul_apply]
          · intro k _ hk; apply Finset.sum_eq_zero; intro x _; rw [dif_neg (show k.1 + 1 ≠ j + 1 from fun h => hk (Subtype.ext (Nat.succ.inj h))), zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hterm2]
        simpa [Matrix.add_apply] using congrFun (congrFun (hsucc j) a) b
    · rw [dif_neg he]
      have hz1 : ∀ k : { j : ℕ // j ∈ degE }, ∀ x,
          (if he1 : j1 + 1 = k.1 then C.diff j1 a (he1 ▸ x) else 0) *
          (if he2 : j2 + 1 = k.1 then h j2 (he2 ▸ x) b else 0) = 0 := fun k _ => by
        by_cases h1 : j1 + 1 = k.1
        · simp [dif_neg (show j2 + 1 ≠ k.1 by intro h2; exact he (by omega))]
        · simp [dif_neg h1]
      have hz2 : ∀ k : { j : ℕ // j ∈ degE }, ∀ x,
          (if he1 : k.1 + 1 = j1 then h k.1 (he1 ▸ a) x else 0) *
          (if he2 : k.1 + 1 = j2 then C.diff k.1 x (he2 ▸ b) else 0) = 0 := fun k _ => by
        by_cases h1 : k.1 + 1 = j1
        · simp [dif_neg (show k.1 + 1 ≠ j2 by intro h2; exact he (by omega))]
        · simp [dif_neg h1]
      simp [hz1, hz2]
  have hGF : G0 * F = matE + NE := by
    simp only [G0, F, NE, Matrix.add_mul, Matrix.mul_add, hd_sqE, zero_add]
    rw [← add_assoc, add_comm (hOE * dEO), hhtE]
  have hFG : F * G0 = matO + NO := by
    simp only [F, G0, NO, Matrix.add_mul, Matrix.mul_add, hd_sqO, zero_add]
    rw [← add_assoc, add_comm (hEO * dOE), hhtO]
  have hF_NE : F * NE = NO * F := by
    have hd_NE : dEO * NE = NO * dEO := by
      calc dEO * (hOE * hEO) = (dEO * hOE) * hEO := (Matrix.mul_assoc _ _ _).symm
        _ = (matO - hEO * dOE) * hEO := by rw [eq_sub_of_add_eq hhtO]
        _ = hEO - hEO * (dOE * hEO) := by rw [Matrix.sub_mul, hh_leftO, Matrix.mul_assoc]
        _ = hEO - hEO * (matE - hOE * dEO) := by rw [eq_sub_of_add_eq hhtE]
        _ = hEO - hEO + (hEO * hOE) * dEO := by
              rw [Matrix.mul_sub, hh_rightO, sub_sub_eq_add_sub, add_sub_right_comm,
                Matrix.mul_assoc]
        _ = NO * dEO := by rw [sub_self, zero_add]
    calc (dEO + hEO) * NE = dEO * NE + hEO * (hOE * hEO) := by rw [Matrix.add_mul]
      _ = NO * dEO + (hEO * hOE) * hEO := by rw [hd_NE, ← Matrix.mul_assoc]
      _ = NO * (dEO + hEO) := by rw [Matrix.mul_add]
  have hF_NE_pow : ∀ m : ℕ, F * NE ^ m = NO ^ m * F := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hF_NE, ← Matrix.mul_assoc]
  let invE : Matrix ιE ιE R := ∑ m ∈ Finset.range (C.len + 1), ((-1 : R) ^ m) • (NE ^ m)
  let invO : Matrix ιO ιO R := ∑ m ∈ Finset.range (C.len + 1), ((-1 : R) ^ m) • (NO ^ m)
  have hinvE : invE * (matE + NE) = matE := by
    have hNE_l : matE * NE = NE := by rw [← Matrix.mul_assoc, hh_leftE]
    have hNE_r : NE * matE = NE := by rw [Matrix.mul_assoc, hh_rightO]
    have hgeom : (∑ m ∈ Finset.range (C.len + 1), ((-1 : R) ^ m) • (NE ^ m)) * (1 + NE) =
        1 - ((-1 : R) ^ (C.len + 1)) • (NE ^ (C.len + 1)) := by
      have hind : ∀ N : ℕ, (∑ m ∈ Finset.range N, ((-1 : R) ^ m) • (NE ^ m)) * (1 + NE) =
          1 - ((-1 : R) ^ N) • (NE ^ N) := fun N => by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, Matrix.add_mul, ih, Matrix.smul_mul, Matrix.mul_add,
            Matrix.mul_one, smul_add, pow_succ (-1 : R) N, mul_neg, mul_one, neg_smul]
          abel
      exact hind (C.len + 1)
    rw [hNE_pow, smul_zero, sub_zero] at hgeom
    calc invE * (matE + NE) = invE * ((1 + NE) * matE) := by
          rw [Matrix.add_mul, Matrix.one_mul, hNE_r]
      _ = (invE * (1 + NE)) * matE := (Matrix.mul_assoc _ _ _).symm
      _ = matE := by rw [hgeom, Matrix.one_mul]
  have hinvO : invO * (matO + NO) = matO := by
    have hNO_r : NO * matO = NO := by rw [Matrix.mul_assoc, hh_rightE]
    have hgeom : (∑ m ∈ Finset.range (C.len + 1), ((-1 : R) ^ m) • (NO ^ m)) * (1 + NO) =
        1 - ((-1 : R) ^ (C.len + 1)) • (NO ^ (C.len + 1)) := by
      have hind : ∀ N : ℕ, (∑ m ∈ Finset.range N, ((-1 : R) ^ m) • (NO ^ m)) * (1 + NO) =
          1 - ((-1 : R) ^ N) • (NO ^ N) := fun N => by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, Matrix.add_mul, ih, Matrix.smul_mul, Matrix.mul_add,
            Matrix.mul_one, smul_add, pow_succ (-1 : R) N, mul_neg, mul_one, neg_smul]
          abel
      exact hind (C.len + 1)
    rw [hNO_pow, smul_zero, sub_zero] at hgeom
    calc invO * (matO + NO) = invO * ((1 + NO) * matO) := by
          rw [Matrix.add_mul, Matrix.one_mul, hNO_r]
      _ = (invO * (1 + NO)) * matO := (Matrix.mul_assoc _ _ _).symm
      _ = matO := by rw [hgeom, Matrix.one_mul]
  let pE : IdempProj R := ⟨Fintype.card ιE, Matrix.reindex eE eE matE, by
    rw [reindex_mul_eq, hmatE_idem]⟩
  let pO : IdempProj R := ⟨Fintype.card ιO, Matrix.reindex eO eO matO, by
    rw [reindex_mul_eq, hmatO_idem]⟩
  have hF_l : matO * F = F := by rw [Matrix.mul_add, hd_leftO, hh_leftO]
  have hF_r : F * matE = F := by rw [Matrix.add_mul, hd_rightO, hh_rightO]
  have hG_l : matE * G0 = G0 := by rw [Matrix.mul_add, hd_leftE, hh_leftE]
  have hG_r : G0 * matO = G0 := by rw [Matrix.add_mul, hd_rightE, hh_rightE]
  have hinvE_G : matE * (invE * G0) = invE * G0 := by
    have hNE_l : matE * NE = NE := by rw [← Matrix.mul_assoc, hh_leftE]
    have : ∀ m : ℕ, matE * (NE ^ m * G0) = NE ^ m * G0 := fun m => by
      cases m with
      | zero => simpa using hG_l
      | succ m =>
        rw [pow_succ', Matrix.mul_assoc NE, ← Matrix.mul_assoc matE, hNE_l]
    simp only [invE, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, this]
  have hF_invE : F * invE = invO * F := by
    simp only [invE, invO, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      hF_NE_pow]
  have hEquivEO : IdempProj.Equiv pE pO := by
    refine ⟨Matrix.reindex eO eE F, Matrix.reindex eE eO (invE * G0), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change Matrix.reindex eO eO matO * Matrix.reindex eO eE F = Matrix.reindex eO eE F
      rw [reindex_mul_eq, hF_l]
    · change Matrix.reindex eO eE F * Matrix.reindex eE eE matE = Matrix.reindex eO eE F
      rw [reindex_mul_eq, hF_r]
    · change Matrix.reindex eE eE matE * Matrix.reindex eE eO (invE * G0) = Matrix.reindex eE eO (invE * G0)
      rw [reindex_mul_eq, hinvE_G]
    · change Matrix.reindex eE eO (invE * G0) * Matrix.reindex eO eO matO = Matrix.reindex eE eO (invE * G0)
      rw [reindex_mul_eq, Matrix.mul_assoc, hG_r]
    · change Matrix.reindex eE eO (invE * G0) * Matrix.reindex eO eE F = Matrix.reindex eE eE matE
      rw [reindex_mul_eq, Matrix.mul_assoc, hGF, hinvE]
    · change Matrix.reindex eO eE F * Matrix.reindex eE eO (invE * G0) = Matrix.reindex eO eO matO
      rw [reindex_mul_eq, ← Matrix.mul_assoc, hF_invE, Matrix.mul_assoc, hFG, hinvO]
  -- Finally, identify mkK0 pE pO with C.euler!
  let mkMat (S : Finset ℕ) :
      Matrix (Σ j : { j : ℕ // j ∈ S }, Fin (C.obj j.1).n)
             (Σ j : { j : ℕ // j ∈ S }, Fin (C.obj j.1).n) R :=
    fun a b => if he : a.1.1 = b.1.1 then (C.obj a.1.1).mat a.2 (he ▸ b.2) else 0
  have mkMat_idem : ∀ (S : Finset ℕ), mkMat S * mkMat S = mkMat S := fun S => by
    ext ⟨⟨j1, hj1⟩, a⟩ ⟨⟨j2, hj2⟩, b⟩
    rw [Matrix.mul_apply, Fintype.sum_sigma]
    dsimp only [mkMat]
    by_cases he : j1 = j2
    · subst he; rw [Finset.sum_eq_single ⟨j1, hj1⟩]
      · simpa [Matrix.mul_apply] using congrFun (congrFun (C.obj j1).idem a) b
      · intro k _ hk; simp [show j1 ≠ k.1 from fun h => hk (Subtype.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [dif_neg he]; apply Finset.sum_eq_zero; intro k _
      by_cases hk : j1 = k.1
      · simp [dif_neg (show k.1 ≠ j2 by omega)]
      · simp [dif_neg hk]
  have mkK0_sigma : ∀ (S : Finset ℕ)
      (eS : (Σ j : { j : ℕ // j ∈ S }, Fin (C.obj j.1).n) ≃ Fin (Fintype.card (Σ j : { j : ℕ // j ∈ S }, Fin (C.obj j.1).n))),
      mkK0 ⟨Fintype.card (Σ j : { j : ℕ // j ∈ S }, Fin (C.obj j.1).n),
            Matrix.reindex eS eS (mkMat S),
            by
              ext i k
              simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
              exact (eS.symm.sum_comp (fun x => mkMat S (eS.symm i) x * mkMat S x (eS.symm k))).trans
                (congrFun (congrFun (mkMat_idem S) (eS.symm i)) (eS.symm k))⟩ IdempProj.zero =
      ∑ j ∈ S, mkK0 (C.obj j) IdempProj.zero := fun S => by
    induction S using Finset.cons_induction with
    | empty =>
      intro eS
      exact mkK0_of_equiv ⟨0, 0,
        by ext i; exact Fin.elim0 i, by ext i; exact Fin.elim0 i,
        by ext i; exact Fin.elim0 i, by ext _ j; exact Fin.elim0 j,
        by ext i; exact absurd (eS.symm i).1.2 (Finset.notMem_empty _),
        by ext i; exact Fin.elim0 i⟩
    | cons a s has ih =>
      intro eCons
      have hmk_add : ∀ A B : IdempProj R,
          mkK0 (IdempProj.add A B) IdempProj.zero =
            mkK0 A IdempProj.zero + mkK0 B IdempProj.zero :=
        fun A B => by
          change mkK0 (IdempProj.add A B) IdempProj.zero = mkK0 (IdempProj.add A B) (IdempProj.add IdempProj.zero IdempProj.zero)
          exact (mkK0_eq_iff _ _ _ _).mpr
            (k0Rel_of_equiv (proj_equiv_refl _) (proj_equiv_symm (proj_equiv_add_zero _)))
      let eS := Fintype.equivFin (Σ j : { j : ℕ // j ∈ s }, Fin (C.obj j.1).n)
      rw [Finset.sum_cons, ← ih eS, ← hmk_add]
      let hsig :
          (Σ j : { j : ℕ // j ∈ Finset.cons a s has }, Fin (C.obj j.1).n) ≃
          Fin (C.obj a).n ⊕ (Σ j : { j : ℕ // j ∈ s }, Fin (C.obj j.1).n) :=
        { toFun := fun ⟨⟨j, hj⟩, x⟩ =>
            if hja : j = a then Sum.inl (hja ▸ x)
            else Sum.inr ⟨⟨j, by
              rcases Finset.mem_cons.mp hj with rfl | hs
              · exact absurd rfl hja
              · exact hs⟩, x⟩
          invFun := fun
            | Sum.inl x => ⟨⟨a, Finset.mem_cons_self a s⟩, x⟩
            | Sum.inr ⟨⟨j, hj⟩, x⟩ => ⟨⟨j, Finset.mem_cons_of_mem hj⟩, x⟩
          left_inv := fun ⟨⟨j, hj⟩, x⟩ => by
            by_cases hja : j = a
            · subst hja; simp
            · simp [hja]
          right_inv := fun x => by
            cases x with
            | inl x => simp
            | inr y =>
              have hne : y.1.1 ≠ a := fun h => has (h ▸ y.1.2)
              simp [hne] }
      let eAdd : (Fin (C.obj a).n ⊕ (Σ j : { j : ℕ // j ∈ s }, Fin (C.obj j.1).n)) ≃
          Fin (IdempProj.add (C.obj a) ⟨Fintype.card _, Matrix.reindex eS eS (mkMat s),
            by
              ext i k
              simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
              exact (eS.symm.sum_comp (fun x => mkMat s (eS.symm i) x * mkMat s x (eS.symm k))).trans
                (congrFun (congrFun (mkMat_idem s) (eS.symm i)) (eS.symm k))⟩).n :=
        (Equiv.sumCongr (Equiv.refl _) eS).trans finSumFinEquiv
      refine (mkK0_eq_iff _ _ _ _).mpr (k0Rel_of_equiv ?_ (proj_equiv_refl _))
      exact proj_equiv_of_reindex_eq eCons eAdd (mkMat (Finset.cons a s has))
        (Matrix.fromBlocks (C.obj a).mat 0 0 (mkMat s))
        rfl
        (by
          ext i j
          rw [add_mat_apply]
          change Matrix.fromBlocks (C.obj a).mat 0 0 ((mkMat s).submatrix eS.symm eS.symm)
              (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) =
            Matrix.fromBlocks (C.obj a).mat 0 0 (mkMat s)
              ((Equiv.sumCongr (Equiv.refl _) eS.symm) (finSumFinEquiv.symm i))
              ((Equiv.sumCongr (Equiv.refl _) eS.symm) (finSumFinEquiv.symm j))
          cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> rfl)
        hsig
        (fun x y => by
          rcases x with x1 | ⟨⟨j1, hj1⟩, x1⟩ <;> rcases y with y1 | ⟨⟨j2, hj2⟩, y1⟩
          · rw [Matrix.fromBlocks_apply₁₁]; simp [hsig, mkMat]
          · rw [Matrix.fromBlocks_apply₁₂]; have hne : a ≠ j2 := fun h => has (h ▸ hj2)
            simp [hsig, mkMat, hne]
          · rw [Matrix.fromBlocks_apply₂₁]; have hne : j1 ≠ a := fun h => has (h ▸ hj1)
            simp [hsig, mkMat, hne]
          · rw [Matrix.fromBlocks_apply₂₂]; simp [hsig, mkMat])

  have heuler_split : C.euler = mkK0 pE IdempProj.zero - mkK0 pO IdempProj.zero := by
    rw [mkK0_sigma degE eE, mkK0_sigma degO eO]
    dsimp only [ChainCx.euler]
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.range (C.len + 1))
      (fun j => j % 2 = 0) (fun j => (-1 : K0 R) ^ j * mkK0 (C.obj j) IdempProj.zero)).symm
    rw [hpart, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · apply Finset.sum_congr rfl; intro j hj
      have hev := (Finset.mem_filter.mp hj).2
      rw [show (-1 : K0 R) ^ j = 1 by
        obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hev; rw [ht, pow_mul]; norm_num]
      simp
    · have hfilt : (Finset.range (C.len + 1)).filter (fun j => ¬ j % 2 = 0) = degO := by
        ext j; simp only [Finset.mem_filter, degO]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
      rw [hfilt]
      apply Finset.sum_congr rfl; intro j hj
      have hodd := (Finset.mem_filter.mp hj).2
      rw [show (-1 : K0 R) ^ j = -1 by
        have hdm := Nat.div_add_mod j 2
        rw [show j = 2 * (j / 2) + 1 by omega, pow_succ, pow_mul]; norm_num]
      ring
  have hsub_eq : mkK0 pE IdempProj.zero - mkK0 pO IdempProj.zero = mkK0 pE pO := by
    rw [sub_eq_add_neg]
    change mkK0 pE IdempProj.zero + mkK0 IdempProj.zero pO = mkK0 pE pO
    exact (mkK0_eq_iff _ _ _ _).mpr (k0Rel_of_equiv
      (proj_equiv_add_zero pE)
      (proj_equiv_trans (proj_equiv_add_comm _ _) (proj_equiv_add_zero pO)))
  rw [heuler_split, hsub_eq, mkK0_of_equiv hEquivEO]; rfl

private lemma nilpotent_of_rank_eq (P Q : IdempProj R)
    (hr : ∀ p : PrimeSpectrum R, rankAt p Q = rankAt p P) :
    letI := k0CommRing R
    IsNilpotent (mkK0 Q P) := by
  letI := k0CommRing R
  -- Cover Spec R by finitely many g_i ∉ p_i with local isomorphisms between P and Q.
  have hloc : ∀ p : PrimeSpectrum R,
      ∃ (g : R) (_ : g ∉ p.asIdeal)
        (U : Matrix (Fin Q.n) (Fin P.n) R) (V : Matrix (Fin P.n) (Fin Q.n) R),
        Q.mat * U = U ∧ U * P.mat = U ∧ P.mat * V = V ∧ V * Q.mat = V ∧
        V * U = g • P.mat ∧ U * V = g • Q.mat :=
    fun p => exists_local_iso p P Q (hr p).symm
  let gp : PrimeSpectrum R → R := fun p => Classical.choose (hloc p)
  have hspan_top : Ideal.span (Set.range gp) = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    let p : PrimeSpectrum R := ⟨m, hm.isPrime⟩
    have hmem : gp p ∈ m := hle (Ideal.subset_span ⟨p, rfl⟩)
    exact (Classical.choose_spec (hloc p)).1 hmem
  have hone_mem : (1 : R) ∈ Ideal.span (Set.range gp) := hspan_top ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hone_mem
  -- Build iterated cone over c.support!
  have build : ∀ (L : List (PrimeSpectrum R)),
      ∃ C : ChainCx R,
        C.euler = (mkK0 Q P) ^ L.length ∧
        ∀ p ∈ L, C.isNullBy (gp p) := fun L => by
    induction L with
    | nil =>
      exact ⟨ChainCx.unit, by rw [euler_unit, List.length_nil, pow_zero]; rfl, fun _ h => absurd h (List.not_mem_nil)⟩
    | cons p ps ih =>
      obtain ⟨C, hCe, hCnull⟩ := ih
      obtain ⟨_, U, V, hQU, hUP, hPV, hVQ, hVU, hUV⟩ := Classical.choose_spec (hloc p)
      refine ⟨C.cone P Q U hQU hUP, ?_, ?_⟩
      · rw [euler_cone, hCe, List.length_cons, pow_succ]
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hmem
        · exact cone_null_right hQU hUP hPV hVQ hVU hUV C
        · exact cone_null_left hQU hUP (hCnull q hmem)
  let L : List (PrimeSpectrum R) := c.support.toList
  obtain ⟨C, hCe, hCnull⟩ := build L
  have hsum_null : ∀ (L' : List (PrimeSpectrum R)) (w : PrimeSpectrum R → R),
      (∀ p ∈ L', C.isNullBy (gp p)) →
      C.isNullBy (L'.map (fun p => w p * gp p)).sum := fun L' w hL' => by
    induction L' with
    | nil =>
      exact ⟨fun _ => 0, fun _ => by simp, fun _ => by simp, by simp, fun _ => by simp⟩
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := nullBy_linear_comb (w p) 1 (hL' p List.mem_cons_self)
        (ih (fun q hq => hL' q (List.mem_cons_of_mem _ hq)))
      simpa using h1
  have hnull_sum := hsum_null L (fun p => c p) hCnull
  have hsum_eq_one : (L.map (fun p => c p * gp p)).sum = 1 := by
    rw [show (L.map (fun p => c p * gp p)).sum = ∑ p ∈ c.support, c p * gp p by
      simp [L, Finset.sum_toList]]
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul] using hc
  rw [hsum_eq_one] at hnull_sum
  exact ⟨L.length, by rw [← hCe]; exact euler_eq_zero_of_nullBy_one C hnull_sum⟩

end KoszulContraction

theorem OMA.solution : type_of% @OMA.S_mo_181844.main := by
  intro R _
  refine ⟨fun P Q => proj_equiv_iff_linearEquiv P Q,
          fun M _ _ _ _ => exists_idemp_of_fin_proj M,
          k0CommRing R, rankRingHom R,
          fun _ _ _ _ => rfl,
          fun _ _ _ _ => rfl,
          fun _ _ => rfl,
          rfl, rfl,
          fun _ _ _ => rfl,
          ?_, ?_⟩
  · letI := k0CommRing R
    intro x
    constructor
    · rintro ⟨m, hm⟩ p
      have h0 : (rankRingHom R p x) ^ m = 0 := by rw [← map_pow, hm, map_zero]
      exact eq_zero_of_pow_eq_zero h0
    · refine Quot.inductionOn x fun ⟨Q, P⟩ h => ?_
      have hr : ∀ p : PrimeSpectrum R, rankAt p Q = rankAt p P := fun p => by
        have hp := h p
        change (rankAt p Q : ℤ) - (rankAt p P : ℤ) = 0 at hp
        omega
      exact nilpotent_of_rank_eq P Q hr
  · letI := k0CommRing R
    intro hconn p₀ x hx
    refine Quot.inductionOn x (fun ⟨Q, P⟩ hx => ?_) hx
    have hconst : ∀ (M : IdempProj R) (p : PrimeSpectrum R), rankAt p M = rankAt p₀ M := fun M p => by
      let S : Set (PrimeSpectrum R) := { q | rankAt q M = rankAt p₀ M }
      have hopen_eq : ∀ r : ℕ, IsOpen { q : PrimeSpectrum R | rankAt q M = r } := fun r => by
        rw [isOpen_iff_forall_mem_open]
        intro q hq
        obtain ⟨g, hg, hloc⟩ := rankAt_locally_const M q
        refine ⟨(PrimeSpectrum.basicOpen g : Set (PrimeSpectrum R)), ?_,
          (PrimeSpectrum.basicOpen g).isOpen, hg⟩
        intro q' hq'
        exact (hloc q' hq').trans hq
      have hclopen : IsClopen S := by
        refine ⟨?_, hopen_eq (rankAt p₀ M)⟩
        have hcomp : Sᶜ = ⋃ (r : ℕ) (_ : r ≠ rankAt p₀ M), { q : PrimeSpectrum R | rankAt q M = r } := by
          ext q; simp [S]
        rw [← isOpen_compl_iff, hcomp]
        exact isOpen_iUnion fun r => isOpen_iUnion fun _ => hopen_eq r
      have hne : S.Nonempty := ⟨p₀, rfl⟩
      have huniv : S = Set.univ := hclopen.eq_univ hne
      have : p ∈ S := huniv ▸ Set.mem_univ p
      exact this
    have hr : ∀ p : PrimeSpectrum R, rankAt p Q = rankAt p P := fun p => by
      rw [hconst Q p, hconst P p]
      change (rankAt p₀ Q : ℤ) - (rankAt p₀ P : ℤ) = 0 at hx
      omega
    exact nilpotent_of_rank_eq P Q hr

