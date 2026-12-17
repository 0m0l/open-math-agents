import OMAStatements.S_mo_258131
import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Counterexample for MathOverflow 258131

We construct an explicit small preadditive F_2-linear category `C0` whose objects are
pairs `(m, n)` representing `m P_1 (+) n P_2` over upper-triangular `2 x 2` matrices
over `ZMod 2`. Its homotopy category `K0 := HomotopyCategory C0 (ComplexShape.up ℤ)`
(and its universe lift `T := ULiftHom (ULift K0)`) is triangulated, yet admits a
triangulated endofunctor `S_T` and two natural transformations `f_T, f'_T : Id_T ⟶ S_T`
such that `f_T ≫ g = 0 → f'_T ≫ g = 0` for every morphism `g : S_T ⟶ W` in
`TriangulatedEndofunctor T`, whereas no `u : Id_T ⟶ Id_T` satisfies `u ≫ f_T = f'_T`.
This contradicts weak cokernel exactness (`coyoneda_exact₂`) for any triangulated
structure on `TriangulatedEndofunctor T`.
-/

noncomputable section

namespace MO258131Disproof

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated HomologicalComplex

section BaseCategory

structure Obj : Type where
  m : ℕ
  n : ℕ

lemma Obj.ext {X Y : Obj} (hm : X.m = Y.m) (hn : X.n = Y.n) : X = Y := by
  cases X
  cases Y
  subst hm
  subst hn
  rfl

structure Hom (X Y : Obj) : Type where
  a : Matrix (Fin Y.m) (Fin X.m) (ZMod 2)
  b : Matrix (Fin Y.n) (Fin X.m) (ZMod 2)
  c : Matrix (Fin Y.n) (Fin X.n) (ZMod 2)

lemma Hom.ext {X Y : Obj} {f g : Hom X Y}
    (ha : f.a = g.a) (hb : f.b = g.b) (hc : f.c = g.c) : f = g := by
  cases f
  cases g
  subst ha
  subst hb
  subst hc
  rfl

private instance : Category.{0} Obj where
  Hom := Hom
  id X := ⟨1, 0, 1⟩
  comp f g := ⟨g.a * f.a, g.b * f.a + g.c * f.b, g.c * f.c⟩
  id_comp f := by
    apply Hom.ext <;> simp
  comp_id f := by
    apply Hom.ext <;> simp
  assoc f g h := by
    apply Hom.ext <;> simp [Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, add_assoc]

private instance homAddCommGroup (X Y : Obj) : AddCommGroup (Hom X Y) where
  add f g := ⟨f.a + g.a, f.b + g.b, f.c + g.c⟩
  zero := ⟨0, 0, 0⟩
  neg f := ⟨-f.a, -f.b, -f.c⟩
  nsmul k f := ⟨k • f.a, k • f.b, k • f.c⟩
  zsmul k f := ⟨k • f.a, k • f.b, k • f.c⟩
  nsmul_zero f := Hom.ext (zero_nsmul f.a) (zero_nsmul f.b) (zero_nsmul f.c)
  nsmul_succ k f := Hom.ext (succ_nsmul f.a k) (succ_nsmul f.b k) (succ_nsmul f.c k)
  zsmul_zero' f := Hom.ext (zero_zsmul f.a) (zero_zsmul f.b) (zero_zsmul f.c)
  zsmul_succ' k f := Hom.ext (SubNegMonoid.zsmul_succ' k f.a) (SubNegMonoid.zsmul_succ' k f.b) (SubNegMonoid.zsmul_succ' k f.c)
  zsmul_neg' k f := Hom.ext (SubNegMonoid.zsmul_neg' k f.a) (SubNegMonoid.zsmul_neg' k f.b) (SubNegMonoid.zsmul_neg' k f.c)
  add_assoc f g h := Hom.ext (add_assoc f.a g.a h.a) (add_assoc f.b g.b h.b) (add_assoc f.c g.c h.c)
  zero_add f := Hom.ext (zero_add f.a) (zero_add f.b) (zero_add f.c)
  add_zero f := Hom.ext (add_zero f.a) (add_zero f.b) (add_zero f.c)
  neg_add_cancel f := Hom.ext (neg_add_cancel f.a) (neg_add_cancel f.b) (neg_add_cancel f.c)
  add_comm f g := Hom.ext (add_comm f.a g.a) (add_comm f.b g.b) (add_comm f.c g.c)

private instance : Preadditive Obj where
  homGroup X Y := homAddCommGroup X Y
  add_comp P Q R f f' g := by
    apply Hom.ext
    · change g.a * (f.a + f'.a) = g.a * f.a + g.a * f'.a
      exact Matrix.mul_add g.a f.a f'.a
    · change g.b * (f.a + f'.a) + g.c * (f.b + f'.b) = (g.b * f.a + g.c * f.b) + (g.b * f'.a + g.c * f'.b)
      rw [Matrix.mul_add, Matrix.mul_add]; abel
    · change g.c * (f.c + f'.c) = g.c * f.c + g.c * f'.c
      exact Matrix.mul_add g.c f.c f'.c
  comp_add P Q R f g g' := by
    apply Hom.ext
    · change (g.a + g'.a) * f.a = g.a * f.a + g'.a * f.a
      exact Matrix.add_mul g.a g'.a f.a
    · change (g.b + g'.b) * f.a + (g.c + g'.c) * f.b = (g.b * f.a + g.c * f.b) + (g'.b * f.a + g'.c * f.b)
      rw [Matrix.add_mul, Matrix.add_mul]; abel
    · change (g.c + g'.c) * f.c = g.c * f.c + g'.c * f.c
      exact Matrix.add_mul g.c g'.c f.c

@[simp]
lemma hom_id_a (X : Obj) : (𝟙 X : X ⟶ X).a = 1 := rfl
@[simp]
lemma hom_id_b (X : Obj) : (𝟙 X : X ⟶ X).b = 0 := rfl
@[simp]
lemma hom_id_c (X : Obj) : (𝟙 X : X ⟶ X).c = 1 := rfl
@[simp]
lemma hom_comp_a {X Y Z : Obj} (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).a = g.a * f.a := rfl
@[simp]
lemma hom_comp_b {X Y Z : Obj} (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).b = g.b * f.a + g.c * f.b := rfl
@[simp]
lemma hom_comp_c {X Y Z : Obj} (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).c = g.c * f.c := rfl
@[simp]
lemma hom_zero_a (X Y : Obj) : (0 : X ⟶ Y).a = 0 := rfl
@[simp]
lemma hom_zero_b (X Y : Obj) : (0 : X ⟶ Y).b = 0 := rfl
@[simp]
lemma hom_zero_c (X Y : Obj) : (0 : X ⟶ Y).c = 0 := rfl
@[simp]
lemma hom_add_a {X Y : Obj} (f g : X ⟶ Y) : (f + g).a = f.a + g.a := rfl
@[simp]
lemma hom_add_b {X Y : Obj} (f g : X ⟶ Y) : (f + g).b = f.b + g.b := rfl
@[simp]
lemma hom_add_c {X Y : Obj} (f g : X ⟶ Y) : (f + g).c = f.c + g.c := rfl
@[simp]
lemma hom_neg_a {X Y : Obj} (f : X ⟶ Y) : (-f).a = -f.a := rfl
@[simp]
lemma hom_neg_b {X Y : Obj} (f : X ⟶ Y) : (-f).b = -f.b := rfl
@[simp]
lemma hom_neg_c {X Y : Obj} (f : X ⟶ Y) : (-f).c = -f.c := rfl

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

lemma zmod2_neg_eq (x : ZMod 2) : -x = x := by
  fin_cases x <;> rfl

@[simp]
lemma mat_neg_eq {α β : Type} (M : Matrix α β (ZMod 2)) : -M = M := by
  ext i j
  exact zmod2_neg_eq (M i j)

@[simp]
lemma mat_add_self {α β : Type} (M : Matrix α β (ZMod 2)) : M + M = 0 := by
  ext i j
  exact zmod2_add_self (M i j)

@[simp]
lemma hom_neg_eq {X Y : Obj} (f : X ⟶ Y) : -f = f :=
  Hom.ext (mat_neg_eq f.a) (mat_neg_eq f.b) (mat_neg_eq f.c)

@[simp]
lemma hom_add_self {X Y : Obj} (f : X ⟶ Y) : f + f = 0 :=
  Hom.ext (mat_add_self f.a) (mat_add_self f.b) (mat_add_self f.c)

lemma zeroObj_isZero : IsZero (⟨0, 0⟩ : Obj) := by
  rw [IsZero.iff_id_eq_zero]
  apply Hom.ext <;> ext i <;> exact Fin.elim0 i

private instance : HasZeroObject Obj where
  zero := ⟨⟨0, 0⟩, zeroObj_isZero⟩

/-! Block matrix helpers for `Fin (m₁ + m₂)` -/

def injLeftMat (m₁ m₂ : ℕ) : Matrix (Fin (m₁ + m₂)) (Fin m₁) (ZMod 2) :=
  fun i j => if i.val = j.val then 1 else 0

def injRightMat (m₁ m₂ : ℕ) : Matrix (Fin (m₁ + m₂)) (Fin m₂) (ZMod 2) :=
  fun i j => if i.val = m₁ + j.val then 1 else 0

def projLeftMat (m₁ m₂ : ℕ) : Matrix (Fin m₁) (Fin (m₁ + m₂)) (ZMod 2) :=
  fun i j => if i.val = j.val then 1 else 0

def projRightMat (m₁ m₂ : ℕ) : Matrix (Fin m₂) (Fin (m₁ + m₂)) (ZMod 2) :=
  fun i j => if m₁ + i.val = j.val then 1 else 0

@[simp]
lemma projLeftMat_mul_injLeftMat (m₁ m₂ : ℕ) :
    projLeftMat m₁ m₂ * injLeftMat m₁ m₂ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hk : ∀ k ∈ (Finset.univ : Finset (Fin (m₁ + m₂))),
      k ≠ Fin.castAdd m₂ i → projLeftMat m₁ m₂ i k * injLeftMat m₁ m₂ k j = 0 := by
    intro k _ hne
    have hne' : i.val ≠ k.val := fun h => hne (Fin.ext h.symm)
    simp [projLeftMat, hne']
  rw [Finset.sum_eq_single (Fin.castAdd m₂ i) hk (by simp)]
  simp only [projLeftMat, injLeftMat, Fin.val_castAdd, ↓reduceIte, one_mul]
  by_cases h : i = j
  · subst h; simp
  · have h' : ¬ i.val = j.val := fun hv => h (Fin.ext hv)
    simp [h, h']

@[simp]
lemma projLeftMat_mul_injRightMat (m₁ m₂ : ℕ) :
    projLeftMat m₁ m₂ * injRightMat m₁ m₂ = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  simp only [projLeftMat, injRightMat]
  split_ifs with h1 h2
  · omega
  · simp
  · simp
  · simp

@[simp]
lemma projRightMat_mul_injLeftMat (m₁ m₂ : ℕ) :
    projRightMat m₁ m₂ * injLeftMat m₁ m₂ = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  simp only [projRightMat, injLeftMat]
  split_ifs with h1 h2
  · omega
  · simp
  · simp
  · simp

@[simp]
lemma projRightMat_mul_injRightMat (m₁ m₂ : ℕ) :
    projRightMat m₁ m₂ * injRightMat m₁ m₂ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hk : ∀ k ∈ (Finset.univ : Finset (Fin (m₁ + m₂))),
      k ≠ Fin.natAdd m₁ i → projRightMat m₁ m₂ i k * injRightMat m₁ m₂ k j = 0 := by
    intro k _ hne
    have hne' : m₁ + i.val ≠ k.val := fun h => hne (Fin.ext h.symm)
    simp [projRightMat, hne']
  rw [Finset.sum_eq_single (Fin.natAdd m₁ i) hk (by simp)]
  simp only [projRightMat, injRightMat, Fin.val_natAdd, ↓reduceIte, one_mul]
  by_cases h : i = j
  · subst h; simp
  · have h' : ¬ i.val = j.val := fun hv => h (Fin.ext hv)
    simp [h, h']

lemma injLeft_projLeft_add_injRight_projRight (m₁ m₂ : ℕ) :
    injLeftMat m₁ m₂ * projLeftMat m₁ m₂ + injRightMat m₁ m₂ * projRightMat m₁ m₂ = 1 := by
  ext i j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.one_apply]
  by_cases hi : i.val < m₁
  · let i₀ : Fin m₁ := ⟨i.val, hi⟩
    have h1 : ∀ k ∈ (Finset.univ : Finset (Fin m₁)),
        k ≠ i₀ → injLeftMat m₁ m₂ i k * projLeftMat m₁ m₂ k j = 0 := by
      intro k _ hne
      have hne' : i.val ≠ k.val := fun h => hne (Fin.ext h.symm)
      simp [injLeftMat, hne']
    have h2 : ∑ k : Fin m₂, injRightMat m₁ m₂ i k * projRightMat m₁ m₂ k j = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have : i.val ≠ m₁ + k.val := by omega
      simp [injRightMat, this]
    rw [Finset.sum_eq_single i₀ h1 (by simp), h2, add_zero]
    simp only [injLeftMat, projLeftMat, i₀, ↓reduceIte, one_mul]
    by_cases h : i = j
    · subst h; simp
    · have h' : ¬ i.val = j.val := fun hv => h (Fin.ext hv)
      simp [h, h']
  · have hi2 : i.val - m₁ < m₂ := by omega
    let i₁ : Fin m₂ := ⟨i.val - m₁, hi2⟩
    have h1 : ∑ k : Fin m₁, injLeftMat m₁ m₂ i k * projLeftMat m₁ m₂ k j = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have : i.val ≠ k.val := by omega
      simp [injLeftMat, this]
    have h2 : ∀ k ∈ (Finset.univ : Finset (Fin m₂)),
        k ≠ i₁ → injRightMat m₁ m₂ i k * projRightMat m₁ m₂ k j = 0 := by
      intro k _ hne
      have hkne : k.val ≠ i₁.val := fun hk => hne (Fin.ext hk)
      have hne' : i.val ≠ m₁ + k.val := by dsimp [i₁] at hkne; omega
      simp [injRightMat, hne']
    rw [h1, zero_add, Finset.sum_eq_single i₁ h2 (by simp)]
    have heq : m₁ + i₁.val = i.val := by dsimp [i₁]; omega
    simp only [injRightMat, projRightMat, heq, ↓reduceIte, one_mul]
    by_cases h : i = j
    · subst h; simp
    · have h' : ¬ i.val = j.val := fun hv => h (Fin.ext hv)
      simp [h, h']

def objBiprodCone (X Y : Obj) : BinaryBicone X Y where
  pt := ⟨X.m + Y.m, X.n + Y.n⟩
  fst := ⟨projLeftMat X.m Y.m, 0, projLeftMat X.n Y.n⟩
  snd := ⟨projRightMat X.m Y.m, 0, projRightMat X.n Y.n⟩
  inl := ⟨injLeftMat X.m Y.m, 0, injLeftMat X.n Y.n⟩
  inr := ⟨injRightMat X.m Y.m, 0, injRightMat X.n Y.n⟩
  inl_fst := by apply Hom.ext <;> simp
  inl_snd := by apply Hom.ext <;> simp
  inr_fst := by apply Hom.ext <;> simp
  inr_snd := by apply Hom.ext <;> simp

private instance : HasBinaryBiproducts Obj where
  has_binary_biproduct X Y := hasBinaryBiproduct_of_total (objBiprodCone X Y) (by
    apply Hom.ext
    · change injLeftMat X.m Y.m * projLeftMat X.m Y.m + injRightMat X.m Y.m * projRightMat X.m Y.m = 1
      exact injLeft_projLeft_add_injRight_projRight X.m Y.m
    · change (0 : Matrix (Fin (X.n + Y.n)) (Fin X.m) (ZMod 2)) * projLeftMat X.m Y.m +
          injLeftMat X.n Y.n * (0 : Matrix (Fin X.n) (Fin (X.m + Y.m)) (ZMod 2)) +
          ((0 : Matrix (Fin (X.n + Y.n)) (Fin Y.m) (ZMod 2)) * projRightMat X.m Y.m +
          injRightMat X.n Y.n * (0 : Matrix (Fin Y.n) (Fin (X.m + Y.m)) (ZMod 2))) = 0
      simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero]
    · change injLeftMat X.n Y.n * projLeftMat X.n Y.n + injRightMat X.n Y.n * projRightMat X.n Y.n = 1
      exact injLeft_projLeft_add_injRight_projRight X.n Y.n)

end BaseCategory

abbrev K0 : Type := HomotopyCategory Obj (ComplexShape.up ℤ)

section SerreAndF0

def block4Mat {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₂) (Fin m₁) (ZMod 2))
    (B : Matrix (Fin m₂) (Fin n₁) (ZMod 2))
    (C : Matrix (Fin n₂) (Fin m₁) (ZMod 2))
    (D : Matrix (Fin n₂) (Fin n₁) (ZMod 2)) :
    Matrix (Fin (m₂ + n₂)) (Fin (m₁ + n₁)) (ZMod 2) :=
  injLeftMat m₂ n₂ * A * projLeftMat m₁ n₁ +
  injLeftMat m₂ n₂ * B * projRightMat m₁ n₁ +
  injRightMat m₂ n₂ * C * projLeftMat m₁ n₁ +
  injRightMat m₂ n₂ * D * projRightMat m₁ n₁

lemma block4Mat_one (m n : ℕ) :
    block4Mat (1 : Matrix (Fin m) (Fin m) (ZMod 2)) 0 0 (1 : Matrix (Fin n) (Fin n) (ZMod 2)) = 1 := by
  simp [block4Mat, injLeft_projLeft_add_injRight_projRight]

lemma block4Mat_zero (m₁ n₁ m₂ n₂ : ℕ) :
    block4Mat (0 : Matrix (Fin m₂) (Fin m₁) (ZMod 2))
      (0 : Matrix (Fin m₂) (Fin n₁) (ZMod 2))
      (0 : Matrix (Fin n₂) (Fin m₁) (ZMod 2))
      (0 : Matrix (Fin n₂) (Fin n₁) (ZMod 2)) = 0 := by
  simp [block4Mat]

lemma block4Mat_add {m₁ n₁ m₂ n₂ : ℕ}
    (A₁ A₂ : Matrix (Fin m₂) (Fin m₁) (ZMod 2))
    (B₁ B₂ : Matrix (Fin m₂) (Fin n₁) (ZMod 2))
    (C₁ C₂ : Matrix (Fin n₂) (Fin m₁) (ZMod 2))
    (D₁ D₂ : Matrix (Fin n₂) (Fin n₁) (ZMod 2)) :
    block4Mat (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) =
      block4Mat A₁ B₁ C₁ D₁ + block4Mat A₂ B₂ C₂ D₂ := by
  simp only [block4Mat, Matrix.mul_add, Matrix.add_mul]
  abel

@[simp]
lemma block4Mat_mul_injLeft_full {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₂) (Fin m₁) (ZMod 2))
    (B : Matrix (Fin m₂) (Fin n₁) (ZMod 2))
    (C : Matrix (Fin n₂) (Fin m₁) (ZMod 2))
    (D : Matrix (Fin n₂) (Fin n₁) (ZMod 2)) :
    block4Mat A B C D * injLeftMat m₁ n₁ =
      injLeftMat m₂ n₂ * A + injRightMat m₂ n₂ * C := by
  dsimp [block4Mat]
  simp only [Matrix.add_mul, Matrix.mul_assoc,
    projLeftMat_mul_injLeftMat, projRightMat_mul_injLeftMat,
    Matrix.mul_one, Matrix.mul_zero, add_zero]

@[simp]
lemma block4Mat_mul_injRight_full {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₂) (Fin m₁) (ZMod 2))
    (B : Matrix (Fin m₂) (Fin n₁) (ZMod 2))
    (C : Matrix (Fin n₂) (Fin m₁) (ZMod 2))
    (D : Matrix (Fin n₂) (Fin n₁) (ZMod 2)) :
    block4Mat A B C D * injRightMat m₁ n₁ =
      injLeftMat m₂ n₂ * B + injRightMat m₂ n₂ * D := by
  dsimp [block4Mat]
  simp only [Matrix.add_mul, Matrix.mul_assoc,
    projLeftMat_mul_injRightMat, projRightMat_mul_injRightMat,
    Matrix.mul_one, Matrix.mul_zero, zero_add, add_zero]

lemma block4Mat_mul {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ}
    (A₂ : Matrix (Fin m₃) (Fin m₂) (ZMod 2))
    (B₂ : Matrix (Fin m₃) (Fin n₂) (ZMod 2))
    (C₂ : Matrix (Fin n₃) (Fin m₂) (ZMod 2))
    (D₂ : Matrix (Fin n₃) (Fin n₂) (ZMod 2))
    (A₁ : Matrix (Fin m₂) (Fin m₁) (ZMod 2))
    (B₁ : Matrix (Fin m₂) (Fin n₁) (ZMod 2))
    (C₁ : Matrix (Fin n₂) (Fin m₁) (ZMod 2))
    (D₁ : Matrix (Fin n₂) (Fin n₁) (ZMod 2)) :
    block4Mat A₂ B₂ C₂ D₂ * block4Mat A₁ B₁ C₁ D₁ =
      block4Mat (A₂ * A₁ + B₂ * C₁) (A₂ * B₁ + B₂ * D₁)
        (C₂ * A₁ + D₂ * C₁) (C₂ * B₁ + D₂ * D₁) := by
  have hL : (block4Mat A₂ B₂ C₂ D₂ * block4Mat A₁ B₁ C₁ D₁) * injLeftMat m₁ n₁ =
      block4Mat (A₂ * A₁ + B₂ * C₁) (A₂ * B₁ + B₂ * D₁)
        (C₂ * A₁ + D₂ * C₁) (C₂ * B₁ + D₂ * D₁) * injLeftMat m₁ n₁ := by
    rw [Matrix.mul_assoc, block4Mat_mul_injLeft_full, Matrix.mul_add, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, block4Mat_mul_injLeft_full, block4Mat_mul_injRight_full,
      block4Mat_mul_injLeft_full]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  have hR : (block4Mat A₂ B₂ C₂ D₂ * block4Mat A₁ B₁ C₁ D₁) * injRightMat m₁ n₁ =
      block4Mat (A₂ * A₁ + B₂ * C₁) (A₂ * B₁ + B₂ * D₁)
        (C₂ * A₁ + D₂ * C₁) (C₂ * B₁ + D₂ * D₁) * injRightMat m₁ n₁ := by
    rw [Matrix.mul_assoc, block4Mat_mul_injRight_full, Matrix.mul_add, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, block4Mat_mul_injLeft_full, block4Mat_mul_injRight_full,
      block4Mat_mul_injRight_full]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  rw [← Matrix.mul_one (block4Mat A₂ B₂ C₂ D₂ * block4Mat A₁ B₁ C₁ D₁),
    ← Matrix.mul_one (block4Mat (A₂ * A₁ + B₂ * C₁) (A₂ * B₁ + B₂ * D₁)
      (C₂ * A₁ + D₂ * C₁) (C₂ * B₁ + D₂ * D₁)),
    ← injLeft_projLeft_add_injRight_projRight m₁ n₁,
    Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hL, hR]

@[simp]
lemma block4Mat_mul_injLeft {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₂) (Fin m₁) (ZMod 2))
    (C : Matrix (Fin n₂) (Fin m₁) (ZMod 2))
    (D : Matrix (Fin n₂) (Fin n₁) (ZMod 2)) :
    block4Mat A 0 C D * injLeftMat m₁ n₁ =
      injLeftMat m₂ n₂ * A + injRightMat m₂ n₂ * C :=
  block4Mat_mul_injLeft_full A 0 C D

@[simp]
lemma block4Mat_mul_injRight {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₂) (Fin m₁) (ZMod 2))
    (C : Matrix (Fin n₂) (Fin m₁) (ZMod 2))
    (D : Matrix (Fin n₂) (Fin n₁) (ZMod 2)) :
    block4Mat A 0 C D * injRightMat m₁ n₁ = injRightMat m₂ n₂ * D := by
  simp [block4Mat_mul_injRight_full]

abbrev SObj (A₂ A₁ : Obj) : Obj := ⟨A₂.n, A₁.m + A₁.n⟩

def SHom {A₁ A₂ B₁ B₂ : Obj} (f₂ : A₂ ⟶ B₂) (f₁ : A₁ ⟶ B₁) :
    SObj A₂ A₁ ⟶ SObj B₂ B₁ :=
  ⟨f₂.c, 0, block4Mat f₁.a 0 f₁.b f₁.c⟩

@[simp]
lemma SHom_id (A₂ A₁ : Obj) : SHom (𝟙 A₂) (𝟙 A₁) = 𝟙 (SObj A₂ A₁) :=
  Hom.ext rfl rfl (block4Mat_one A₁.m A₁.n)

@[simp]
lemma SHom_zero (A₁ A₂ B₁ B₂ : Obj) :
    SHom (0 : A₂ ⟶ B₂) (0 : A₁ ⟶ B₁) = 0 :=
  Hom.ext rfl rfl (block4Mat_zero A₁.m A₁.n B₁.m B₁.n)

lemma SHom_add {A₁ A₂ B₁ B₂ : Obj} (f₂ g₂ : A₂ ⟶ B₂) (f₁ g₁ : A₁ ⟶ B₁) :
    SHom (f₂ + g₂) (f₁ + g₁) = SHom f₂ f₁ + SHom g₂ g₁ := by
  apply Hom.ext
  · rfl
  · change (0 : Matrix (Fin (B₁.m + B₁.n)) (Fin A₂.n) (ZMod 2)) = 0 + 0
    rw [add_zero]
  · exact block4Mat_add f₁.a g₁.a 0 0 f₁.b g₁.b f₁.c g₁.c

lemma SHom_comp {A₁ A₂ B₁ B₂ C₁ C₂ : Obj}
    (f₂ : A₂ ⟶ B₂) (f₁ : A₁ ⟶ B₁) (g₂ : B₂ ⟶ C₂) (g₁ : B₁ ⟶ C₁) :
    SHom f₂ f₁ ≫ SHom g₂ g₁ = SHom (f₂ ≫ g₂) (f₁ ≫ g₁) := by
  apply Hom.ext
  · rfl
  · simp [SHom, SObj, CategoryStruct.comp]
  · simp [SHom, SObj, CategoryStruct.comp, block4Mat_mul]

def injCross (A₁ A₂ A₃ : Obj) : SObj A₂ A₁ ⟶ SObj A₃ A₂ :=
  ⟨0, injRightMat A₂.m A₂.n, 0⟩

@[simp]
lemma injCross_comp_injCross (A₁ A₂ A₃ A₄ : Obj) :
    injCross A₁ A₂ A₃ ≫ injCross A₂ A₃ A₄ = 0 := by
  apply Hom.ext <;> dsimp [injCross, SObj, CategoryStruct.comp]
  · simp
  · simp
  · simp

lemma SHom_comp_injCross {A₁ A₂ B₁ B₂ : Obj} (B₃ : Obj)
    (f₂ : A₂ ⟶ B₂) (f₁ : A₁ ⟶ B₁) :
    SHom f₂ f₁ ≫ injCross B₁ B₂ B₃ =
      (⟨0, injRightMat B₂.m B₂.n * f₂.c, 0⟩ : SObj A₂ A₁ ⟶ SObj B₃ B₂) := by
  apply Hom.ext <;> dsimp [SHom, injCross, SObj, CategoryStruct.comp]
  · simp
  · simp only [Matrix.mul_zero, add_zero]
  · simp

lemma injCross_comp_SHom {A₁ A₂ A₃ B₁ B₂ : Obj}
    (g₃ : A₃ ⟶ B₂) (g₂ : A₂ ⟶ B₁) :
    injCross A₁ A₂ A₃ ≫ SHom g₃ g₂ =
      (⟨0, injRightMat B₁.m B₁.n * g₂.c, 0⟩ : SObj A₂ A₁ ⟶ SObj B₂ B₁) := by
  apply Hom.ext <;> dsimp [SHom, injCross, SObj, CategoryStruct.comp]
  · simp
  · simp only [Matrix.zero_mul, zero_add, block4Mat_mul_injRight]
  · simp

lemma SHom_injCross_comm {A₁ A₂ B₁ B₂ B₃ : Obj}
    (f₀ : A₁ ⟶ B₁) (f₁ : A₂ ⟶ B₂) (f₂ : B₂ ⟶ B₃) :
    SHom f₁ f₀ ≫ injCross B₁ B₂ B₃ =
      injCross A₁ A₂ B₂ ≫ SHom f₂ f₁ := by
  rw [SHom_comp_injCross, injCross_comp_SHom]

lemma SHom_injCross_homotopy {A₁ A₂ A₃ B₁ B₂ B₃ : Obj}
    (h₀ : A₁ ⟶ B₁) (h₁ : A₂ ⟶ B₂) (h₂ : A₃ ⟶ B₃) :
    injCross A₁ A₂ A₃ ≫ SHom h₂ h₁ =
      SHom h₁ h₀ ≫ injCross B₁ B₂ B₃ := by
  rw [injCross_comp_SHom, SHom_comp_injCross]

def S_cochain_obj (X : CochainComplex Obj ℤ) : CochainComplex Obj ℤ :=
  CochainComplex.of
    (fun k => SObj (X.X (k + 1)) (X.X k))
    (fun k => SHom (X.d (k + 1) (k + 1 + 1)) (X.d k (k + 1)) +
      injCross (X.X k) (X.X (k + 1)) (X.X (k + 1 + 1)))
    (fun k => by
      simp only [Preadditive.comp_add, Preadditive.add_comp]
      rw [SHom_comp, X.d_comp_d, X.d_comp_d, SHom_zero, zero_add]
      rw [SHom_injCross_comm (X.d k (k + 1)) (X.d (k + 1) (k + 1 + 1))
        (X.d (k + 1 + 1) (k + 1 + 1 + 1))]
      rw [injCross_comp_injCross, add_zero, hom_add_self])

def S_cochain_map {X Y : CochainComplex Obj ℤ} (φ : X ⟶ Y) :
    S_cochain_obj X ⟶ S_cochain_obj Y :=
  CochainComplex.ofHom
    (fun k => SHom (φ.f (k + 1)) (φ.f k))
    (fun k => by
      dsimp [S_cochain_obj]
      simp only [CochainComplex.of_d, Preadditive.comp_add, Preadditive.add_comp]
      rw [SHom_comp, SHom_comp, φ.comm, φ.comm]
      rw [SHom_injCross_homotopy (φ.f k) (φ.f (k + 1)) (φ.f (k + 1 + 1))])

def S_cochain : CochainComplex Obj ℤ ⥤ CochainComplex Obj ℤ where
  obj := S_cochain_obj
  map := S_cochain_map
  map_id X := by
    ext k
    exact SHom_id (X.X (k + 1)) (X.X k)
  map_comp f g := by
    ext k
    exact (SHom_comp (f.f (k + 1)) (f.f k) (g.f (k + 1)) (g.f k)).symm

private instance : S_cochain.Additive where
  map_add {X Y} f g := by
    ext k
    exact SHom_add (f.f (k + 1)) (g.f (k + 1)) (f.f k) (g.f k)

def S_homotopy {X Y : CochainComplex Obj ℤ} {φ₁ φ₂ : X ⟶ Y}
    (h : Homotopy φ₁ φ₂) : Homotopy (S_cochain.map φ₁) (S_cochain.map φ₂) where
  hom i j :=
    if hij : j + 1 = i then
      by subst hij; exact SHom (h.hom (j + 1 + 1) (j + 1)) (h.hom (j + 1) j)
    else 0
  zero i j hij := by
    change ¬ (j + 1 = i) at hij
    simp [hij]
  comm k := by
    obtain ⟨m, rfl⟩ : ∃ m : ℤ, k = m + 1 := ⟨k - 1, (Int.sub_add_cancel k 1).symm⟩
    have hc1 : φ₁.f (m + 1 + 1) =
        X.d (m + 1 + 1) (m + 1 + 1 + 1) ≫ h.hom (m + 1 + 1 + 1) (m + 1 + 1) +
        h.hom (m + 1 + 1) (m + 1) ≫ Y.d (m + 1) (m + 1 + 1) + φ₂.f (m + 1 + 1) := by
      have h1 := h.comm (m + 1 + 1)
      rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (m + 1 + 1) (m + 1 + 1 + 1) from rfl),
        prevD_eq _ (show (ComplexShape.up ℤ).Rel (m + 1) (m + 1 + 1) from rfl)] at h1
      exact h1
    have hc0 : φ₁.f (m + 1) =
        X.d (m + 1) (m + 1 + 1) ≫ h.hom (m + 1 + 1) (m + 1) +
        h.hom (m + 1) m ≫ Y.d m (m + 1) + φ₂.f (m + 1) := by
      have h0 := h.comm (m + 1)
      rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (m + 1) (m + 1 + 1) from rfl),
        prevD_eq _ (show (ComplexShape.up ℤ).Rel m (m + 1) from rfl)] at h0
      exact h0
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (m + 1) (m + 1 + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel m (m + 1) from rfl)]
    dsimp [S_cochain, S_cochain_obj, S_cochain_map]
    simp only [CochainComplex.of_d, ↓reduceDIte, Preadditive.add_comp, Preadditive.comp_add,
      SHom_comp]
    change SHom (φ₁.f (m + 1 + 1)) (φ₁.f (m + 1)) =
      (SHom (X.d (m + 1 + 1) (m + 1 + 1 + 1) ≫ h.hom (m + 1 + 1 + 1) (m + 1 + 1))
          (X.d (m + 1) (m + 1 + 1) ≫ h.hom (m + 1 + 1) (m + 1)) +
        injCross (X.X (m + 1)) (X.X (m + 1 + 1)) (X.X (m + 1 + 1 + 1)) ≫
          SHom (h.hom (m + 1 + 1 + 1) (m + 1 + 1)) (h.hom (m + 1 + 1) (m + 1))) +
      (SHom (h.hom (m + 1 + 1) (m + 1) ≫ Y.d (m + 1) (m + 1 + 1))
          (h.hom (m + 1) m ≫ Y.d m (m + 1)) +
        SHom (h.hom (m + 1 + 1) (m + 1)) (h.hom (m + 1) m) ≫
          injCross (Y.X m) (Y.X (m + 1)) (Y.X (m + 1 + 1))) +
      SHom (φ₂.f (m + 1 + 1)) (φ₂.f (m + 1))
    rw [SHom_injCross_homotopy (h.hom (m + 1) m) (h.hom (m + 1 + 1) (m + 1))
      (h.hom (m + 1 + 1 + 1) (m + 1 + 1))]
    rw [hc1, hc0, SHom_add, SHom_add]
    set u : SObj (X.X (m + 1 + 1)) (X.X (m + 1)) ⟶ SObj (Y.X (m + 1 + 1)) (Y.X (m + 1)) :=
      SHom (X.d (m + 1 + 1) (m + 1 + 1 + 1) ≫ h.hom (m + 1 + 1 + 1) (m + 1 + 1))
        (X.d (m + 1) (m + 1 + 1) ≫ h.hom (m + 1 + 1) (m + 1))
    set v : SObj (X.X (m + 1 + 1)) (X.X (m + 1)) ⟶ SObj (Y.X (m + 1 + 1)) (Y.X (m + 1)) :=
      SHom (h.hom (m + 1 + 1) (m + 1) ≫ Y.d (m + 1) (m + 1 + 1))
        (h.hom (m + 1) m ≫ Y.d m (m + 1))
    set z : SObj (X.X (m + 1 + 1)) (X.X (m + 1)) ⟶ SObj (Y.X (m + 1 + 1)) (Y.X (m + 1)) :=
      SHom (h.hom (m + 1 + 1) (m + 1)) (h.hom (m + 1) m) ≫
        injCross (Y.X m) (Y.X (m + 1)) (Y.X (m + 1 + 1))
    set w : SObj (X.X (m + 1 + 1)) (X.X (m + 1)) ⟶ SObj (Y.X (m + 1 + 1)) (Y.X (m + 1)) :=
      SHom (φ₂.f (m + 1 + 1)) (φ₂.f (m + 1))
    have hkill : (u + z) + (v + z) + w = u + v + w := by
      calc
        (u + z) + (v + z) + w = (u + v) + (z + z) + w := by abel
        _ = (u + v) + 0 + w := by rw [hom_add_self]
        _ = u + v + w := by rw [add_zero]
    rw [hkill]

def S0 : K0 ⥤ K0 :=
  CategoryTheory.Quotient.lift _
    (S_cochain ⋙ HomotopyCategory.quotient Obj (ComplexShape.up ℤ))
    (fun _ _ _ _ ⟨h⟩ => HomotopyCategory.eq_of_homotopy _ _ (S_homotopy h))

def S0_factors :
    HomotopyCategory.quotient Obj (ComplexShape.up ℤ) ⋙ S0 ≅
      S_cochain ⋙ HomotopyCategory.quotient Obj (ComplexShape.up ℤ) :=
  CategoryTheory.Quotient.lift.isLift _ _ _

@[simp]
lemma units_smul_hom_eq (ε : ℤˣ) {X Y : Obj} (f : X ⟶ Y) : ε • f = f := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp
  · simp

lemma S_commShift_d_aux {K : CochainComplex Obj ℤ} {c a b a' b' : ℤ}
    (ha : a = a') (hb : b = b')
    (e₁ : SObj (K.X a) (K.X c) = SObj (K.X a') (K.X c))
    (e₂ : SObj (K.X b) (K.X a) = SObj (K.X b') (K.X a')) :
    eqToHom e₁ ≫ (SHom (K.d a' b') (K.d c a') + injCross (K.X c) (K.X a') (K.X b')) =
      (SHom (K.d a b) (K.d c a) + injCross (K.X c) (K.X a) (K.X b)) ≫ eqToHom e₂ := by
  subst ha
  subst hb
  simp

lemma S_commShift_map_aux {X Y : CochainComplex Obj ℤ} (f : X ⟶ Y) {c a a' : ℤ}
    (ha : a = a')
    (e₁ : SObj (X.X a) (X.X c) = SObj (X.X a') (X.X c))
    (e₂ : SObj (Y.X a) (Y.X c) = SObj (Y.X a') (Y.X c)) :
    eqToHom e₁ ≫ SHom (f.f a') (f.f c) = SHom (f.f a) (f.f c) ≫ eqToHom e₂ := by
  subst ha
  simp

@[simp]
lemma SHom_eqToHom {A₁ A₂ B₁ B₂ : Obj} (h₂ : A₂ = B₂) (h₁ : A₁ = B₁) :
    SHom (eqToHom h₂) (eqToHom h₁) = eqToHom (by subst h₂; subst h₁; rfl) := by
  subst h₂
  subst h₁
  simp

def S_cochain_commShiftIso (n : ℤ) :
    shiftFunctor (CochainComplex Obj ℤ) n ⋙ S_cochain ≅
      S_cochain ⋙ shiftFunctor (CochainComplex Obj ℤ) n :=
  NatIso.ofComponents
    (fun K => HomologicalComplex.Hom.isoOfComponents
      (fun i => eqToIso (congrArg (fun k => SObj (K.X k) (K.X (i + n))) (add_right_comm i 1 n)))
      (fun i j hij => by
        change i + 1 = j at hij
        subst hij
        dsimp [S_cochain, S_cochain_obj]
        simp only [CochainComplex.of_d, units_smul_hom_eq]
        have hk : (i + n) + 1 = i + 1 + n := add_right_comm i n 1
        dsimp [CochainComplex.of.d]
        rw [dif_pos hk, ← Category.assoc,
          S_commShift_d_aux (K := K) (c := i + n)
            (a := i + 1 + n) (b := i + 1 + 1 + n)
            (a' := i + n + 1) (b' := i + n + 1 + 1)
            (add_right_comm i 1 n) (by lia) _ (by congr 1 <;> congr 1 <;> lia),
          Category.assoc, eqToHom_trans]
        rfl))
    (fun {X Y} f => by
      ext i
      dsimp [S_cochain, S_cochain_obj, S_cochain_map,
        HomologicalComplex.Hom.isoOfComponents, eqToIso]
      exact (S_commShift_map_aux f (add_right_comm i 1 n) _ _).symm)

private instance : S_cochain.CommShift ℤ where
  commShiftIso := S_cochain_commShiftIso
  commShiftIso_zero := by
    ext K i
    rw [Functor.CommShift.isoZero_hom_app]
    dsimp [S_cochain_commShiftIso, NatIso.ofComponents, HomologicalComplex.Hom.isoOfComponents,
      S_cochain, S_cochain_map]
    simp only [CochainComplex.shiftFunctorZero_eq, CochainComplex.shiftFunctorZero'_hom_app_f,
      CochainComplex.shiftFunctorZero'_inv_app_f, HomologicalComplex.XIsoOfEq, eqToIso,
      SHom_eqToHom]
    erw [eqToHom_trans]
  commShiftIso_add a b := by
    ext K i
    rw [Functor.CommShift.isoAdd_hom_app]
    dsimp [S_cochain_commShiftIso, NatIso.ofComponents, HomologicalComplex.Hom.isoOfComponents,
      S_cochain, S_cochain_map]
    simp only [CochainComplex.shiftFunctorAdd_eq, CochainComplex.shiftFunctorAdd'_hom_app_f,
      CochainComplex.shiftFunctorAdd'_inv_app_f, HomologicalComplex.XIsoOfEq, eqToIso,
      SHom_eqToHom]
    erw [eqToHom_trans, eqToHom_trans, eqToHom_trans]

private instance : S0.CommShift ℤ :=
  CategoryTheory.Quotient.liftCommShift _ _ _ _

private lemma S0_map_add_quot {X Y : CochainComplex Obj ℤ} (f g : X ⟶ Y) :
    S0.map ((HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map f +
      (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map g) =
      S0.map ((HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map f) +
      S0.map ((HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map g) := by
  rw [← (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map_add]
  change (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map (S_cochain.map (f + g)) =
    (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map (S_cochain.map f) +
    (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map (S_cochain.map g)
  rw [S_cochain.map_add, (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map_add]

private instance : S0.Additive where
  map_add {X Y} f g := by
    obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map_surjective f
    obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map_surjective g
    exact S0_map_add_quot f g

def fCochainApp (X : CochainComplex Obj ℤ) (k : ℤ) :
    X.X k ⟶ SObj (X.X (k + 1)) (X.X k) :=
  ⟨0, injLeftMat (X.X k).m (X.X k).n, injRightMat (X.X k).m (X.X k).n⟩

def f_cochain : 𝟭 (CochainComplex Obj ℤ) ⟶ S_cochain where
  app X := CochainComplex.ofHom (fCochainApp X) (fun k => by
    dsimp [S_cochain, S_cochain_obj]
    simp only [CochainComplex.of_d, Preadditive.comp_add]
    have h1 : fCochainApp X k ≫ SHom (X.d (k + 1) (k + 1 + 1)) (X.d k (k + 1)) =
        X.d k (k + 1) ≫ fCochainApp X (k + 1) := by
      apply Hom.ext <;> dsimp [fCochainApp, SHom, SObj, CategoryStruct.comp]
      · simp only [Matrix.zero_mul, Matrix.mul_zero]
      · simp only [Matrix.zero_mul, zero_add, block4Mat_mul_injLeft]
      · simp only [block4Mat_mul_injRight]
    have h2 : fCochainApp X k ≫ injCross (X.X k) (X.X (k + 1)) (X.X (k + 1 + 1)) = 0 := by
      apply Hom.ext <;> dsimp [fCochainApp, injCross, SObj, CategoryStruct.comp]
      · simp only [Matrix.zero_mul]
      · simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add]
      · simp only [Matrix.zero_mul]
    rw [h1, h2, add_zero])
  naturality {X Y} φ := by
    ext k
    dsimp [S_cochain, S_cochain_obj, S_cochain_map]
    apply Hom.ext <;> dsimp [fCochainApp, SHom, SObj, CategoryStruct.comp]
    · simp only [Matrix.zero_mul, Matrix.mul_zero]
    · simp only [Matrix.zero_mul, zero_add, block4Mat_mul_injLeft]
    · simp only [block4Mat_mul_injRight]

def f0 : 𝟭 K0 ⟶ S0 where
  app X := (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map (f_cochain.app X.as)
  naturality := by
    rintro ⟨X⟩ ⟨Y⟩ φ
    obtain ⟨φ, rfl⟩ := (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map_surjective φ
    dsimp
    change (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map φ ≫
        (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map (f_cochain.app Y) =
      (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map (f_cochain.app X) ≫
        (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map (S_cochain.map φ)
    exact congrArg (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map
      (f_cochain.naturality φ)

@[simp]
lemma S_cochain_map_f {K L : CochainComplex Obj ℤ} (φ : K ⟶ L) (k : ℤ) :
    (S_cochain.map φ).f k = SHom (φ.f (k + 1)) (φ.f k) := rfl

lemma S_cochain_obj_d (K : CochainComplex Obj ℤ) (k : ℤ) :
    (S_cochain.obj K).d k (k + 1) =
      SHom (K.d (k + 1) (k + 1 + 1)) (K.d k (k + 1)) +
        injCross (K.X k) (K.X (k + 1)) (K.X (k + 1 + 1)) := by
  dsimp [S_cochain, S_cochain_obj]
  simp only [CochainComplex.of_d]

@[simp]
lemma S_cochain_commShiftIso_hom_app_f (K : CochainComplex Obj ℤ) (n i : ℤ) :
    ((S_cochain.commShiftIso n).hom.app K).f i =
      eqToHom (congrArg (fun k => SObj (K.X k) (K.X (i + n))) (add_right_comm i 1 n)) :=
  rfl

private def mcFst {K L : CochainComplex Obj ℤ} (φ : K ⟶ L) (p q : ℤ) (hpq : p + 1 = q) :
    (CochainComplex.mappingCone φ).X p ⟶ K.X q :=
  (CochainComplex.mappingCone.fst φ :
    CochainComplex.HomComplex.Cochain (CochainComplex.mappingCone φ) K 1).v p q hpq

private lemma inl_v_mcFst {K L : CochainComplex Obj ℤ} (φ : K ⟶ L) (p q : ℤ)
    (hpq : q + 1 = p) :
    (CochainComplex.mappingCone.inl φ).v p q (by rw [← hpq, add_neg_cancel_right]) ≫
      mcFst φ q p hpq = 𝟙 _ :=
  CochainComplex.mappingCone.inl_v_fst_v φ p q hpq

private lemma inr_f_mcFst {K L : CochainComplex Obj ℤ} (φ : K ⟶ L) (p q : ℤ)
    (hpq : p + 1 = q) :
    (CochainComplex.mappingCone.inr φ).f p ≫ mcFst φ p q hpq = 0 :=
  CochainComplex.mappingCone.inr_f_fst_v φ p q hpq

private lemma d_mcFst {K L : CochainComplex Obj ℤ} (φ : K ⟶ L) (i j k : ℤ)
    (hij : i + 1 = j) (hjk : j + 1 = k) :
    (CochainComplex.mappingCone φ).d i j ≫ mcFst φ j k hjk =
      -mcFst φ i j hij ≫ K.d j k :=
  CochainComplex.mappingCone.d_fst_v φ i j k hij hjk

private lemma d_mcSnd {K L : CochainComplex Obj ℤ} (φ : K ⟶ L) (i j : ℤ)
    (hij : i + 1 = j) :
    (CochainComplex.mappingCone φ).d i j ≫
        (CochainComplex.mappingCone.snd φ).v j j (add_zero _) =
      mcFst φ i j hij ≫ φ.f j +
        (CochainComplex.mappingCone.snd φ).v i i (add_zero i) ≫ L.d i j :=
  CochainComplex.mappingCone.d_snd_v φ i j hij

private lemma mc_id_X {K L : CochainComplex Obj ℤ} (φ : K ⟶ L) (p q : ℤ) (hpq : p + 1 = q) :
    mcFst φ p q hpq ≫ (CochainComplex.mappingCone.inl φ).v q p (by lia) +
      (CochainComplex.mappingCone.snd φ).v p p (add_zero p) ≫
        (CochainComplex.mappingCone.inr φ).f p = 𝟙 ((CochainComplex.mappingCone φ).X p) :=
  CochainComplex.mappingCone.id_X φ p q hpq

private lemma mc_ext_to_iff {K L : CochainComplex Obj ℤ} (φ : K ⟶ L) (i j : ℤ)
    (hij : i + 1 = j) {A : Obj} (f g : A ⟶ (CochainComplex.mappingCone φ).X i) :
    f = g ↔ f ≫ mcFst φ i j hij = g ≫ mcFst φ i j hij ∧
      f ≫ (CochainComplex.mappingCone.snd φ).v i i (add_zero i) =
        g ≫ (CochainComplex.mappingCone.snd φ).v i i (add_zero i) :=
  CochainComplex.mappingCone.ext_to_iff φ i j hij f g

def S_cone_hom {K L : CochainComplex Obj ℤ} (φ : K ⟶ L) (p : ℤ) :
    (S_cochain.obj (CochainComplex.mappingCone φ)).X p ⟶
      (CochainComplex.mappingCone (S_cochain.map φ)).X p :=
  let t1 : (S_cochain.obj (CochainComplex.mappingCone φ)).X p ⟶
      (CochainComplex.mappingCone (S_cochain.map φ)).X p :=
    (SHom (mcFst φ (p + 1) (p + 1 + 1) rfl) (mcFst φ p (p + 1) rfl) :
        (S_cochain.obj (CochainComplex.mappingCone φ)).X p ⟶ (S_cochain.obj K).X (p + 1)) ≫
      (CochainComplex.mappingCone.inl (S_cochain.map φ)).v (p + 1) p (by lia)
  let t2 : (S_cochain.obj (CochainComplex.mappingCone φ)).X p ⟶
      (CochainComplex.mappingCone (S_cochain.map φ)).X p :=
    (SHom ((CochainComplex.mappingCone.snd φ).v (p + 1) (p + 1) (add_zero _))
        ((CochainComplex.mappingCone.snd φ).v p p (add_zero _)) :
        (S_cochain.obj (CochainComplex.mappingCone φ)).X p ⟶ (S_cochain.obj L).X p) ≫
      (CochainComplex.mappingCone.inr (S_cochain.map φ)).f p
  t1 + t2

def S_cone_inv {K L : CochainComplex Obj ℤ} (φ : K ⟶ L) (p : ℤ) :
    (CochainComplex.mappingCone (S_cochain.map φ)).X p ⟶
      (S_cochain.obj (CochainComplex.mappingCone φ)).X p :=
  let s1 : (CochainComplex.mappingCone (S_cochain.map φ)).X p ⟶
      (S_cochain.obj (CochainComplex.mappingCone φ)).X p :=
    mcFst (S_cochain.map φ) p (p + 1) rfl ≫
      (SHom ((CochainComplex.mappingCone.inl φ).v (p + 1 + 1) (p + 1) (by lia))
        ((CochainComplex.mappingCone.inl φ).v (p + 1) p (by lia)) :
        (S_cochain.obj K).X (p + 1) ⟶ (S_cochain.obj (CochainComplex.mappingCone φ)).X p)
  let s2 : (CochainComplex.mappingCone (S_cochain.map φ)).X p ⟶
      (S_cochain.obj (CochainComplex.mappingCone φ)).X p :=
    (CochainComplex.mappingCone.snd (S_cochain.map φ)).v p p (add_zero _) ≫
      (SHom ((CochainComplex.mappingCone.inr φ).f (p + 1))
        ((CochainComplex.mappingCone.inr φ).f p) :
        (S_cochain.obj L).X p ⟶ (S_cochain.obj (CochainComplex.mappingCone φ)).X p)
  s1 + s2

def S_cone_iso_X {K L : CochainComplex Obj ℤ} (φ : K ⟶ L) (p : ℤ) :
    (S_cochain.obj (CochainComplex.mappingCone φ)).X p ≅
      (CochainComplex.mappingCone (S_cochain.map φ)).X p where
  hom := S_cone_hom φ p
  inv := S_cone_inv φ p
  hom_inv_id := by
    let f1 : (S_cochain.obj (CochainComplex.mappingCone φ)).X p ⟶ (S_cochain.obj K).X (p + 1) :=
      SHom (mcFst φ (p + 1) (p + 1 + 1) rfl) (mcFst φ p (p + 1) rfl)
    let f2 : (S_cochain.obj (CochainComplex.mappingCone φ)).X p ⟶ (S_cochain.obj L).X p :=
      SHom ((CochainComplex.mappingCone.snd φ).v (p + 1) (p + 1) (add_zero _))
        ((CochainComplex.mappingCone.snd φ).v p p (add_zero _))
    let g1 : (S_cochain.obj K).X (p + 1) ⟶ (S_cochain.obj (CochainComplex.mappingCone φ)).X p :=
      SHom ((CochainComplex.mappingCone.inl φ).v (p + 1 + 1) (p + 1) (by lia))
        ((CochainComplex.mappingCone.inl φ).v (p + 1) p (by lia))
    let g2 : (S_cochain.obj L).X p ⟶ (S_cochain.obj (CochainComplex.mappingCone φ)).X p :=
      SHom ((CochainComplex.mappingCone.inr φ).f (p + 1)) ((CochainComplex.mappingCone.inr φ).f p)
    change (f1 ≫ (CochainComplex.mappingCone.inl (S_cochain.map φ)).v (p + 1) p (by lia) +
        f2 ≫ (CochainComplex.mappingCone.inr (S_cochain.map φ)).f p) ≫
      (mcFst (S_cochain.map φ) p (p + 1) rfl ≫ g1 +
        (CochainComplex.mappingCone.snd (S_cochain.map φ)).v p p (add_zero _) ≫ g2) =
      𝟙 ((S_cochain.obj (CochainComplex.mappingCone φ)).X p)
    rw [Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add]
    have h11 : (f1 ≫ (CochainComplex.mappingCone.inl (S_cochain.map φ)).v (p + 1) p (by lia)) ≫
        mcFst (S_cochain.map φ) p (p + 1) rfl ≫ g1 = f1 ≫ g1 := by
      rw [Category.assoc, ← Category.assoc ((CochainComplex.mappingCone.inl _).v _ _ _),
        inl_v_mcFst (S_cochain.map φ) (p + 1) p rfl, Category.id_comp]
    have h12 : (f1 ≫ (CochainComplex.mappingCone.inl (S_cochain.map φ)).v (p + 1) p (by lia)) ≫
        (CochainComplex.mappingCone.snd (S_cochain.map φ)).v p p (add_zero _) ≫ g2 = 0 := by
      rw [Category.assoc, ← Category.assoc ((CochainComplex.mappingCone.inl _).v _ _ _),
        CochainComplex.mappingCone.inl_v_snd_v, zero_comp, comp_zero]
    have h21 : (f2 ≫ (CochainComplex.mappingCone.inr (S_cochain.map φ)).f p) ≫
        mcFst (S_cochain.map φ) p (p + 1) rfl ≫ g1 = 0 := by
      rw [Category.assoc, ← Category.assoc ((CochainComplex.mappingCone.inr _).f p),
        inr_f_mcFst (S_cochain.map φ) p (p + 1) rfl, zero_comp, comp_zero]
    have h22 : (f2 ≫ (CochainComplex.mappingCone.inr (S_cochain.map φ)).f p) ≫
        (CochainComplex.mappingCone.snd (S_cochain.map φ)).v p p (add_zero _) ≫ g2 = f2 ≫ g2 := by
      rw [Category.assoc, ← Category.assoc ((CochainComplex.mappingCone.inr _).f p),
        CochainComplex.mappingCone.inr_f_snd_v, Category.id_comp]
    rw [h11, h12, h21, h22, add_zero, zero_add]
    erw [SHom_comp, SHom_comp, ← SHom_add, mc_id_X, mc_id_X, SHom_id]
    rfl
  inv_hom_id := by
    let f1 : (S_cochain.obj (CochainComplex.mappingCone φ)).X p ⟶ (S_cochain.obj K).X (p + 1) :=
      SHom (mcFst φ (p + 1) (p + 1 + 1) rfl) (mcFst φ p (p + 1) rfl)
    let f2 : (S_cochain.obj (CochainComplex.mappingCone φ)).X p ⟶ (S_cochain.obj L).X p :=
      SHom ((CochainComplex.mappingCone.snd φ).v (p + 1) (p + 1) (add_zero _))
        ((CochainComplex.mappingCone.snd φ).v p p (add_zero _))
    let g1 : (S_cochain.obj K).X (p + 1) ⟶ (S_cochain.obj (CochainComplex.mappingCone φ)).X p :=
      SHom ((CochainComplex.mappingCone.inl φ).v (p + 1 + 1) (p + 1) (by lia))
        ((CochainComplex.mappingCone.inl φ).v (p + 1) p (by lia))
    let g2 : (S_cochain.obj L).X p ⟶ (S_cochain.obj (CochainComplex.mappingCone φ)).X p :=
      SHom ((CochainComplex.mappingCone.inr φ).f (p + 1)) ((CochainComplex.mappingCone.inr φ).f p)
    have h11 : g1 ≫ f1 = 𝟙 ((S_cochain.obj K).X (p + 1)) := by
      change SHom ((CochainComplex.mappingCone.inl φ).v (p + 1 + 1) (p + 1) (by lia))
            ((CochainComplex.mappingCone.inl φ).v (p + 1) p (by lia)) ≫
          SHom (mcFst φ (p + 1) (p + 1 + 1) rfl) (mcFst φ p (p + 1) rfl) = _
      rw [SHom_comp, inl_v_mcFst, inl_v_mcFst, SHom_id]
      rfl
    have h12 : g1 ≫ f2 = 0 := by
      change SHom _ _ ≫ SHom _ _ = 0
      rw [SHom_comp, CochainComplex.mappingCone.inl_v_snd_v,
        CochainComplex.mappingCone.inl_v_snd_v, SHom_zero]
    have h21 : g2 ≫ f1 = 0 := by
      change SHom _ _ ≫ SHom _ _ = 0
      rw [SHom_comp, inr_f_mcFst, inr_f_mcFst, SHom_zero]
    have h22 : g2 ≫ f2 = 𝟙 ((S_cochain.obj L).X p) := by
      change SHom _ _ ≫ SHom _ _ = _
      rw [SHom_comp, CochainComplex.mappingCone.inr_f_snd_v,
        CochainComplex.mappingCone.inr_f_snd_v, SHom_id]
      rfl
    change (mcFst (S_cochain.map φ) p (p + 1) rfl ≫ g1 +
        (CochainComplex.mappingCone.snd (S_cochain.map φ)).v p p (add_zero _) ≫ g2) ≫
      (f1 ≫ (CochainComplex.mappingCone.inl (S_cochain.map φ)).v (p + 1) p (by lia) +
        f2 ≫ (CochainComplex.mappingCone.inr (S_cochain.map φ)).f p) =
      𝟙 ((CochainComplex.mappingCone (S_cochain.map φ)).X p)
    rw [Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add]
    simp only [Category.assoc]
    rw [← Category.assoc g1 f1, ← Category.assoc g2 f1, ← Category.assoc g1 f2,
      ← Category.assoc g2 f2, h11, h12, h21, h22]
    simp only [zero_comp, comp_zero, Category.id_comp, add_zero, zero_add]
    exact mc_id_X (S_cochain.map φ) p (p + 1) rfl

@[simp]
lemma S_cone_iso_X_hom_fst {K L : CochainComplex Obj ℤ} (φ : K ⟶ L) (p : ℤ) :
    (S_cone_iso_X φ p).hom ≫ mcFst (S_cochain.map φ) p (p + 1) rfl =
      SHom (mcFst φ (p + 1) (p + 1 + 1) rfl) (mcFst φ p (p + 1) rfl) := by
  let a : (S_cochain.obj (CochainComplex.mappingCone φ)).X p ⟶ (S_cochain.obj K).X (p + 1) :=
    SHom (mcFst φ (p + 1) (p + 1 + 1) rfl) (mcFst φ p (p + 1) rfl)
  let b : (S_cochain.obj (CochainComplex.mappingCone φ)).X p ⟶ (S_cochain.obj L).X p :=
    SHom ((CochainComplex.mappingCone.snd φ).v (p + 1) (p + 1) (add_zero _))
      ((CochainComplex.mappingCone.snd φ).v p p (add_zero _))
  change (a ≫ (CochainComplex.mappingCone.inl (S_cochain.map φ)).v (p + 1) p (by lia) +
      b ≫ (CochainComplex.mappingCone.inr (S_cochain.map φ)).f p) ≫ _ = a
  rw [Preadditive.add_comp, Category.assoc, Category.assoc,
    inl_v_mcFst (S_cochain.map φ) (p + 1) p rfl,
    inr_f_mcFst (S_cochain.map φ) p (p + 1) rfl,
    Category.comp_id, comp_zero, add_zero]

@[simp]
lemma S_cone_iso_X_hom_snd {K L : CochainComplex Obj ℤ} (φ : K ⟶ L) (p : ℤ) :
    (S_cone_iso_X φ p).hom ≫
        (CochainComplex.mappingCone.snd (S_cochain.map φ)).v p p (add_zero _) =
      SHom ((CochainComplex.mappingCone.snd φ).v (p + 1) (p + 1) (add_zero _))
        ((CochainComplex.mappingCone.snd φ).v p p (add_zero _)) := by
  let a : (S_cochain.obj (CochainComplex.mappingCone φ)).X p ⟶ (S_cochain.obj K).X (p + 1) :=
    SHom (mcFst φ (p + 1) (p + 1 + 1) rfl) (mcFst φ p (p + 1) rfl)
  let b : (S_cochain.obj (CochainComplex.mappingCone φ)).X p ⟶ (S_cochain.obj L).X p :=
    SHom ((CochainComplex.mappingCone.snd φ).v (p + 1) (p + 1) (add_zero _))
      ((CochainComplex.mappingCone.snd φ).v p p (add_zero _))
  change (a ≫ (CochainComplex.mappingCone.inl (S_cochain.map φ)).v (p + 1) p (by lia) +
      b ≫ (CochainComplex.mappingCone.inr (S_cochain.map φ)).f p) ≫ _ = b
  rw [Preadditive.add_comp, Category.assoc, Category.assoc,
    CochainComplex.mappingCone.inl_v_snd_v, CochainComplex.mappingCone.inr_f_snd_v,
    Category.comp_id, comp_zero, zero_add]

def S_cone_iso {K L : CochainComplex Obj ℤ} (φ : K ⟶ L) :
    S_cochain.obj (CochainComplex.mappingCone φ) ≅
      CochainComplex.mappingCone (S_cochain.map φ) :=
  HomologicalComplex.Hom.isoOfComponents (S_cone_iso_X φ) (fun p q hpq => by
    change p + 1 = q at hpq
    subst hpq
    rw [mc_ext_to_iff (S_cochain.map φ) (p + 1) (p + 1 + 1) rfl]
    constructor
    · rw [Category.assoc, d_mcFst (S_cochain.map φ) p (p + 1) (p + 1 + 1) rfl rfl,
        Preadditive.comp_neg, ← Category.assoc, S_cone_iso_X_hom_fst, hom_neg_eq]
      rw [Category.assoc, S_cone_iso_X_hom_fst, S_cochain_obj_d, S_cochain_obj_d]
      dsimp [S_cochain, S_cochain_obj]
      rw [Preadditive.comp_add, Preadditive.add_comp, SHom_comp, SHom_comp,
        d_mcFst φ p (p + 1) (p + 1 + 1) rfl rfl,
        d_mcFst φ (p + 1) (p + 1 + 1) (p + 1 + 1 + 1) rfl rfl, hom_neg_eq, hom_neg_eq]
      rw [SHom_injCross_homotopy (mcFst φ p (p + 1) rfl)
        (mcFst φ (p + 1) (p + 1 + 1) rfl) (mcFst φ (p + 1 + 1) (p + 1 + 1 + 1) rfl)]
    · rw [Category.assoc, d_mcSnd (S_cochain.map φ) p (p + 1) rfl,
        Preadditive.comp_add, ← Category.assoc, S_cone_iso_X_hom_fst,
        ← Category.assoc, S_cone_iso_X_hom_snd, S_cochain_map_f, S_cochain_obj_d]
      rw [Category.assoc, S_cone_iso_X_hom_snd, S_cochain_obj_d]
      dsimp [S_cochain, S_cochain_obj]
      rw [Preadditive.comp_add, Preadditive.add_comp, SHom_comp, SHom_comp, SHom_comp,
        d_mcSnd φ p (p + 1) rfl, d_mcSnd φ (p + 1) (p + 1 + 1) rfl]
      erw [SHom_add, SHom_injCross_homotopy
        ((CochainComplex.mappingCone.snd φ).v p p (add_zero _))
        ((CochainComplex.mappingCone.snd φ).v (p + 1) (p + 1) (add_zero _))
        ((CochainComplex.mappingCone.snd φ).v (p + 1 + 1) (p + 1 + 1) (add_zero _))]
      abel)

private lemma mc_triangle_mor3_f {K L : CochainComplex Obj ℤ} (φ : K ⟶ L) (p : ℤ) :
    (CochainComplex.mappingCone.triangle φ).mor₃.f p =
      (mcFst φ p (p + 1) rfl :
        (CochainComplex.mappingCone φ).X p ⟶ (K⟦(1 : ℤ)⟧).X p) := by
  apply CochainComplex.mappingCone.ext_from φ (p + 1) p rfl
  · rw [CochainComplex.mappingCone.inl_v_triangle_mor₃_f,
      CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl,
      Iso.refl_inv]
    erw [hom_neg_eq, inl_v_mcFst]
  · rw [CochainComplex.mappingCone.inr_f_triangle_mor₃_f]
    exact (inr_f_mcFst φ p (p + 1) rfl).symm

def S_mapTriangleIso {K L : CochainComplex Obj ℤ} (φ : K ⟶ L) :
    S_cochain.mapTriangle.obj (CochainComplex.mappingCone.triangle φ) ≅
      CochainComplex.mappingCone.triangle (S_cochain.map φ) := by
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (S_cone_iso φ) ?_ ?_ ?_
  · change S_cochain.map φ ≫ 𝟙 (S_cochain.obj L) = 𝟙 (S_cochain.obj K) ≫ S_cochain.map φ
    rw [Category.comp_id, Category.id_comp]
  · change S_cochain.map (CochainComplex.mappingCone.inr φ) ≫ (S_cone_iso φ).hom =
      𝟙 (S_cochain.obj L) ≫ CochainComplex.mappingCone.inr (S_cochain.map φ)
    rw [Category.id_comp]
    ext p
    change (S_cochain.map (CochainComplex.mappingCone.inr φ)).f p ≫ (S_cone_iso_X φ p).hom =
      (CochainComplex.mappingCone.inr (S_cochain.map φ)).f p
    rw [S_cochain_map_f, mc_ext_to_iff (S_cochain.map φ) p (p + 1) rfl]
    constructor
    · erw [Category.assoc, S_cone_iso_X_hom_fst, SHom_comp, inr_f_mcFst, inr_f_mcFst,
        SHom_zero, inr_f_mcFst]
      rfl
    · erw [Category.assoc, S_cone_iso_X_hom_snd, SHom_comp,
        CochainComplex.mappingCone.inr_f_snd_v, CochainComplex.mappingCone.inr_f_snd_v,
        SHom_id, CochainComplex.mappingCone.inr_f_snd_v]
      rfl
  · change (S_cochain.map (CochainComplex.mappingCone.triangle φ).mor₃ ≫
        (S_cochain.commShiftIso 1).hom.app K) ≫ (shiftFunctor (CochainComplex Obj ℤ) 1).map
          (𝟙 (S_cochain.obj K)) =
      (S_cone_iso φ).hom ≫ (CochainComplex.mappingCone.triangle (S_cochain.map φ)).mor₃
    rw [CategoryTheory.Functor.map_id]
    erw [Category.comp_id]
    ext p
    change (S_cochain.map (CochainComplex.mappingCone.triangle φ).mor₃).f p ≫
        ((S_cochain.commShiftIso 1).hom.app K).f p =
      (S_cone_iso_X φ p).hom ≫ (CochainComplex.mappingCone.triangle (S_cochain.map φ)).mor₃.f p
    rw [S_cochain_map_f, mc_triangle_mor3_f φ p, mc_triangle_mor3_f φ (p + 1),
      mc_triangle_mor3_f (S_cochain.map φ) p]
    erw [S_cone_iso_X_hom_fst]
    simp only [S_cochain_commShiftIso_hom_app_f, eqToHom_refl]
    erw [Category.comp_id]
    rfl

private instance : NatTrans.CommShift S0_factors.hom ℤ :=
  CategoryTheory.Quotient.liftCommShift_compatibility _ _ _ _

def S_mapTrianglehIso {K L : CochainComplex Obj ℤ} (φ : K ⟶ L) :
    S0.mapTriangle.obj (CochainComplex.mappingCone.triangleh φ) ≅
      CochainComplex.mappingCone.triangleh (S_cochain.map φ) :=
  (Functor.mapTriangleCompIso _ _).symm.app _ ≪≫
    (Functor.mapTriangleIso S0_factors).app _ ≪≫
    (Functor.mapTriangleCompIso _ _).app _ ≪≫
    (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).mapTriangle.mapIso
      (S_mapTriangleIso φ)

private instance : S0.IsTriangulated where
  map_distinguished := by
    rintro T ⟨K, L, φ, ⟨e⟩⟩
    exact ⟨_, _, _, ⟨S0.mapTriangle.mapIso e ≪≫ S_mapTrianglehIso φ⟩⟩

end SerreAndF0

section HPLDecomposition

def idCast {p q : ℕ} (h : p = q) : Matrix (Fin q) (Fin p) (ZMod 2) :=
  h ▸ (1 : Matrix (Fin p) (Fin p) (ZMod 2))

@[simp]
lemma idCast_rfl (p : ℕ) : idCast (rfl : p = p) = 1 := rfl

@[simp]
lemma idCast_mul_idCast {p q r : ℕ} (h₁ : q = r) (h₂ : p = q) :
    idCast h₁ * idCast h₂ = idCast (h₂.trans h₁) := by
  subst h₁
  subst h₂
  simp

@[simp]
lemma idCast_mul_symm {p q : ℕ} (h : p = q) :
    idCast h * idCast h.symm = 1 := by
  subst h
  simp

@[simp]
lemma idCast_symm_mul {p q : ℕ} (h : p = q) :
    idCast h.symm * idCast h = 1 := by
  subst h
  simp

lemma idCast_mul_apply {p q : ℕ} (h : p = q) (v : Fin p → ZMod 2) (i : Fin q) :
    Matrix.mulVec (idCast h) v i = v (Fin.cast h.symm i) := by
  subst h
  simp

structure ZMod2Split (r : ℤ → ℕ) (D : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) (ZMod 2)) where
  h : ℤ → ℕ
  P : ∀ k, Matrix (Fin (h k)) (Fin (r k)) (ZMod 2)
  I : ∀ k, Matrix (Fin (r k)) (Fin (h k)) (ZMod 2)
  S : ∀ k, Matrix (Fin (r k)) (Fin (r (k + 1))) (ZMod 2)
  P_mul_I : ∀ k, P k * I k = 1
  D_mul_I : ∀ k, D k * I k = 0
  P_mul_D : ∀ k, P (k + 1) * D k = 0
  P_mul_S : ∀ k, P k * S k = 0
  S_mul_I : ∀ k, S k * I (k + 1) = 0
  S_mul_S : ∀ k, S k * S (k + 1) = 0
  homotopy_eq : ∀ k, D k * S k + S (k + 1) * D (k + 1) = 1 + I (k + 1) * P (k + 1)

private def stepLin {r : ℤ → ℕ} (D : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) (ZMod 2))
    (j k : ℤ) (hj : j + 1 = k) :
    (Fin (r j) → ZMod 2) →ₗ[ZMod 2] (Fin (r k) → ZMod 2) :=
  hj ▸ Matrix.toLin' (D j)

private lemma stepLin_eq_cast {r : ℤ → ℕ}
    (D : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) (ZMod 2))
    {j j' k : ℤ} (hjj : j = j') (h1 : j + 1 = k) (h2 : j' + 1 = k)
    (x : Fin (r j) → ZMod 2) :
    stepLin D j k h1 x = stepLin D j' k h2 (hjj ▸ x) := by
  subst hjj
  rfl

private lemma stepLin_comp {r : ℤ → ℕ}
    (D : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) (ZMod 2))
    (hD : ∀ k, D (k + 1) * D k = 0)
    (j k l : ℤ) (h1 : j + 1 = k) (h2 : k + 1 = l) :
    (stepLin D k l h2).comp (stepLin D j k h1) = 0 := by
  subst h1
  subst h2
  dsimp [stepLin]
  rw [← Matrix.toLin'_mul, hD j, map_zero]

def split_zmod2_complex (r : ℤ → ℕ)
    (D : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) (ZMod 2))
    (hD : ∀ k, D (k + 1) * D k = 0) : ZMod2Split r D := by
  let B_sub : ∀ k : ℤ, Submodule (ZMod 2) (Fin (r k) → ZMod 2) :=
    fun k => LinearMap.range (stepLin D (k - 1) k (Int.sub_add_cancel k 1))
  let Z_sub : ∀ k : ℤ, Submodule (ZMod 2) (Fin (r k) → ZMod 2) :=
    fun k => LinearMap.ker (stepLin D k (k + 1) rfl)
  have hBZ : ∀ k, B_sub k ≤ Z_sub k := by
    intro k x ⟨y, hy⟩
    rw [LinearMap.mem_ker, ← hy]
    exact LinearMap.congr_fun
      (stepLin_comp D hD (k - 1) k (k + 1) (Int.sub_add_cancel k 1) rfl) y
  have hW_ex : ∀ k : ℤ, ∃ W' : Submodule (ZMod 2) (Fin (r k) → ZMod 2), IsCompl (Z_sub k) W' :=
    fun k => Submodule.exists_isCompl (Z_sub k)
  let W : ∀ k : ℤ, Submodule (ZMod 2) (Fin (r k) → ZMod 2) :=
    fun k => (hW_ex k).choose
  have hZW : ∀ k, IsCompl (Z_sub k) (W k) :=
    fun k => (hW_ex k).choose_spec
  let B' : ∀ k : ℤ, Submodule (ZMod 2) (Z_sub k) :=
    fun k => (B_sub k).comap (Z_sub k).subtype
  have hH'_ex : ∀ k : ℤ, ∃ H'' : Submodule (ZMod 2) (Z_sub k), IsCompl (B' k) H'' :=
    fun k => Submodule.exists_isCompl (B' k)
  let H' : ∀ k : ℤ, Submodule (ZMod 2) (Z_sub k) :=
    fun k => (hH'_ex k).choose
  have hBH : ∀ k, IsCompl (B' k) (H' k) :=
    fun k => (hH'_ex k).choose_spec
  let bH : ∀ k : ℤ, Module.Basis (Fin (Module.finrank (ZMod 2) (H' k))) (ZMod 2) (H' k) :=
    fun k => Module.finBasis (ZMod 2) (H' k)
  let h : ℤ → ℕ := fun k => Module.finrank (ZMod 2) (H' k)
  let B'_to_B : ∀ k, B' k →ₗ[ZMod 2] B_sub k := fun k =>
    { toFun := fun b => ⟨b.1.1, b.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f_d : ∀ k, W k →ₗ[ZMod 2] B_sub (k + 1) := fun k =>
    (stepLin D k (k + 1) rfl).comp (W k).subtype |>.codRestrict (B_sub (k + 1)) (fun w =>
      ⟨(Int.add_sub_cancel k 1).symm ▸ w.1,
        (stepLin_eq_cast D (Int.add_sub_cancel k 1).symm rfl
          (Int.sub_add_cancel (k + 1) 1) w.1).symm⟩)
  have hf_d_bij : ∀ k, Function.Bijective (f_d k) := by
    intro k
    constructor
    · intro w₁ w₂ hw
      have hsub : w₁.1 - w₂.1 ∈ Z_sub k := by
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
        exact congrArg Subtype.val hw
      have hwmem : w₁.1 - w₂.1 ∈ W k := (W k).sub_mem w₁.2 w₂.2
      have hbot : w₁.1 - w₂.1 ∈ Z_sub k ⊓ W k := ⟨hsub, hwmem⟩
      rw [(hZW k).inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hbot
      exact Subtype.ext hbot
    · rintro ⟨y, ⟨x, rfl⟩⟩
      let x' : Fin (r k) → ZMod 2 := (Int.add_sub_cancel k 1) ▸ x
      have hx' : stepLin D k (k + 1) rfl x' = stepLin D (k + 1 - 1) (k + 1)
          (Int.sub_add_cancel (k + 1) 1) x := by
        simpa [x'] using (stepLin_eq_cast D (Int.add_sub_cancel k 1)
          (Int.sub_add_cancel (k + 1) 1) rfl x).symm
      let w : W k := (W k).projectionOnto (Z_sub k) (hZW k).symm x'
      refine ⟨w, Subtype.ext ?_⟩
      change stepLin D k (k + 1) rfl w.1 = _
      have hdecomp := Submodule.projection_add_projection_eq_self (hZW k) x'
      have hzker : stepLin D k (k + 1) rfl
          ((Z_sub k).projection (W k) (hZW k) x') = 0 :=
        (LinearMap.mem_ker).mp ((Z_sub k).projectionOnto (W k) (hZW k) x').2
      calc
        stepLin D k (k + 1) rfl w.1
            = stepLin D k (k + 1) rfl ((Z_sub k).projection (W k) (hZW k) x') +
              stepLin D k (k + 1) rfl ((W k).projection (Z_sub k) (hZW k).symm x') := by
          rw [hzker, zero_add]; rfl
        _ = stepLin D k (k + 1) rfl x' := by rw [← map_add, hdecomp]
        _ = stepLin D (k + 1 - 1) (k + 1) (Int.sub_add_cancel (k + 1) 1) x := hx'
  let e_d : ∀ k, W k ≃ₗ[ZMod 2] B_sub (k + 1) :=
    fun k => LinearEquiv.ofBijective (f_d k) (hf_d_bij k)
  let p_lin : ∀ k, (Fin (r k) → ZMod 2) →ₗ[ZMod 2] (Fin (h k) → ZMod 2) := fun k =>
    (bH k).equivFun.toLinearMap ∘ₗ
      ((H' k).projectionOnto (B' k) (hBH k).symm) ∘ₗ
      ((Z_sub k).projectionOnto (W k) (hZW k))
  let i_lin : ∀ k, (Fin (h k) → ZMod 2) →ₗ[ZMod 2] (Fin (r k) → ZMod 2) := fun k =>
    (Z_sub k).subtype ∘ₗ (H' k).subtype ∘ₗ (bH k).equivFun.symm.toLinearMap
  let s_lin : ∀ k, (Fin (r (k + 1)) → ZMod 2) →ₗ[ZMod 2] (Fin (r k) → ZMod 2) := fun k =>
    (W k).subtype ∘ₗ (e_d k).symm.toLinearMap ∘ₗ B'_to_B (k + 1) ∘ₗ
      ((B' (k + 1)).projectionOnto (H' (k + 1)) (hBH (k + 1))) ∘ₗ
      ((Z_sub (k + 1)).projectionOnto (W (k + 1)) (hZW (k + 1)))
  have hDmat : ∀ j : ℤ, D j = LinearMap.toMatrix' (stepLin D j (j + 1) rfl) :=
    fun j => (LinearMap.toMatrix'_toLin' (D j)).symm
  refine ⟨h, fun k => LinearMap.toMatrix' (p_lin k), fun k => LinearMap.toMatrix' (i_lin k),
    fun k => LinearMap.toMatrix' (s_lin k), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [← LinearMap.toMatrix'_comp]
    have hpi : (p_lin k).comp (i_lin k) = LinearMap.id := by
      refine LinearMap.ext fun x => ?_
      change (bH k).equivFun ((H' k).projectionOnto (B' k) (hBH k).symm
        ((Z_sub k).projectionOnto (W k) (hZW k)
          ↑((H' k).subtype ((bH k).equivFun.symm x)))) = x
      rw [Submodule.projectionOnto_apply_left (hZW k) ((H' k).subtype ((bH k).equivFun.symm x))]
      change (bH k).equivFun ((H' k).projectionOnto (B' k) (hBH k).symm
        ↑((bH k).equivFun.symm x)) = x
      rw [Submodule.projectionOnto_apply_left (hBH k).symm ((bH k).equivFun.symm x)]
      exact (bH k).equivFun.apply_symm_apply x
    rw [hpi, LinearMap.toMatrix'_id]
  · intro k
    rw [hDmat k, ← LinearMap.toMatrix'_comp]
    have hdi : (stepLin D k (k + 1) rfl).comp (i_lin k) = 0 := by
      refine LinearMap.ext fun v => ?_
      change (stepLin D k (k + 1) rfl) ((Z_sub k).subtype ((H' k).subtype ((bH k).equivFun.symm v))) = 0
      exact (LinearMap.mem_ker).mp ((H' k).subtype ((bH k).equivFun.symm v)).2
    rw [hdi, map_zero]
  · intro k
    rw [hDmat k, ← LinearMap.toMatrix'_comp]
    have hpd : (p_lin (k + 1)).comp (stepLin D k (k + 1) rfl) = 0 := by
      refine LinearMap.ext fun x => ?_
      change (bH (k + 1)).equivFun ((H' (k + 1)).projectionOnto (B' (k + 1)) (hBH (k + 1)).symm
        ((Z_sub (k + 1)).projectionOnto (W (k + 1)) (hZW (k + 1))
          (stepLin D k (k + 1) rfl x))) = 0
      have hxB : stepLin D k (k + 1) rfl x ∈ B_sub (k + 1) :=
        ⟨(Int.add_sub_cancel k 1).symm ▸ x,
          (stepLin_eq_cast D (Int.add_sub_cancel k 1).symm rfl
            (Int.sub_add_cancel (k + 1) 1) x).symm⟩
      have hxZ : stepLin D k (k + 1) rfl x ∈ Z_sub (k + 1) := hBZ (k + 1) hxB
      rw [Submodule.projectionOnto_apply_left (hZW (k + 1)) ⟨_, hxZ⟩,
        Submodule.projectionOnto_apply_of_mem_right (hBH (k + 1)).symm hxB]
      simp
    rw [hpd, map_zero]
  · intro k
    rw [← LinearMap.toMatrix'_comp]
    have hps : (p_lin k).comp (s_lin k) = 0 := by
      ext y
      dsimp [p_lin, s_lin]
      rw [Submodule.projectionOnto_apply_right (hZW k)]
      simp
    rw [hps, map_zero]
  · intro k
    rw [← LinearMap.toMatrix'_comp]
    have hsi : (s_lin k).comp (i_lin (k + 1)) = 0 := by
      refine LinearMap.ext fun x => ?_
      change (W k).subtype ((e_d k).symm (B'_to_B (k + 1)
        ((B' (k + 1)).projectionOnto (H' (k + 1)) (hBH (k + 1))
          ((Z_sub (k + 1)).projectionOnto (W (k + 1)) (hZW (k + 1))
            ↑((H' (k + 1)).subtype ((bH (k + 1)).equivFun.symm x)))))) = 0
      rw [Submodule.projectionOnto_apply_left (hZW (k + 1))
          ((H' (k + 1)).subtype ((bH (k + 1)).equivFun.symm x))]
      change (W k).subtype ((e_d k).symm (B'_to_B (k + 1)
        ((B' (k + 1)).projectionOnto (H' (k + 1)) (hBH (k + 1))
          ↑((bH (k + 1)).equivFun.symm x)))) = 0
      rw [Submodule.projectionOnto_apply_right (hBH (k + 1))]
      simp
    rw [hsi, map_zero]
  · intro k
    rw [← LinearMap.toMatrix'_comp]
    have hss : (s_lin k).comp (s_lin (k + 1)) = 0 := by
      ext y
      dsimp [s_lin]
      rw [Submodule.projectionOnto_apply_right (hZW (k + 1))]
      simp
    rw [hss, map_zero]
  · intro k
    rw [hDmat k, hDmat (k + 1)]
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp,
      ← map_add, ← LinearMap.toMatrix'_id, ← map_add]
    congr 1
    refine LinearMap.ext fun y => funext fun i => ?_
    dsimp [s_lin, i_lin, p_lin]
    let z := (Z_sub (k + 1)).projectionOnto (W (k + 1)) (hZW (k + 1)) y
    let w := (W (k + 1)).projectionOnto (Z_sub (k + 1)) (hZW (k + 1)).symm y
    let b := (B' (k + 1)).projectionOnto (H' (k + 1)) (hBH (k + 1)) z
    let h0 := (H' (k + 1)).projectionOnto (B' (k + 1)) (hBH (k + 1)).symm z
    have hds : stepLin D k (k + 1) rfl ((W k).subtype ((e_d k).symm (B'_to_B (k + 1) b))) = b.1.1 := by
      change ((e_d k) ((e_d k).symm (B'_to_B (k + 1) b))).1 = _
      rw [(e_d k).apply_symm_apply]
      rfl
    have hsd : (W (k + 1)).subtype ((e_d (k + 1)).symm (B'_to_B (k + 1 + 1)
        ((B' (k + 1 + 1)).projectionOnto (H' (k + 1 + 1)) (hBH (k + 1 + 1))
          ((Z_sub (k + 1 + 1)).projectionOnto (W (k + 1 + 1)) (hZW (k + 1 + 1))
            (stepLin D (k + 1) (k + 1 + 1) rfl y))))) = w.1 := by
      have hyzw : z.1 + w.1 = y := Submodule.projection_add_projection_eq_self (hZW (k + 1)) y
      have hdz : stepLin D (k + 1) (k + 1 + 1) rfl z.1 = 0 := (LinearMap.mem_ker).mp z.2
      have hdy : stepLin D (k + 1) (k + 1 + 1) rfl y = (f_d (k + 1) w).1 := by
        rw [← hyzw, map_add, hdz, zero_add]
        rfl
      have hmemZ : stepLin D (k + 1) (k + 1 + 1) rfl y ∈ Z_sub (k + 1 + 1) :=
        hBZ (k + 1 + 1) (by rw [hdy]; exact (f_d (k + 1) w).2)
      have hzproj : (Z_sub (k + 1 + 1)).projectionOnto (W (k + 1 + 1)) (hZW (k + 1 + 1))
          (stepLin D (k + 1) (k + 1 + 1) rfl y) =
          ⟨stepLin D (k + 1) (k + 1 + 1) rfl y, hmemZ⟩ :=
        Submodule.projectionOnto_apply_left (hZW (k + 1 + 1)) ⟨_, hmemZ⟩
      have hmemB' : ⟨stepLin D (k + 1) (k + 1 + 1) rfl y, hmemZ⟩ ∈ B' (k + 1 + 1) := by
        change stepLin D (k + 1) (k + 1 + 1) rfl y ∈ B_sub (k + 1 + 1)
        rw [hdy]
        exact (f_d (k + 1) w).2
      have hbproj : (B' (k + 1 + 1)).projectionOnto (H' (k + 1 + 1)) (hBH (k + 1 + 1))
          ((Z_sub (k + 1 + 1)).projectionOnto (W (k + 1 + 1)) (hZW (k + 1 + 1))
            (stepLin D (k + 1) (k + 1 + 1) rfl y)) =
          ⟨⟨stepLin D (k + 1) (k + 1 + 1) rfl y, hmemZ⟩, hmemB'⟩ := by
        rw [hzproj]
        exact Submodule.projectionOnto_apply_left (hBH (k + 1 + 1)) ⟨_, hmemB'⟩
      have hBB : B'_to_B (k + 1 + 1)
          ((B' (k + 1 + 1)).projectionOnto (H' (k + 1 + 1)) (hBH (k + 1 + 1))
            ((Z_sub (k + 1 + 1)).projectionOnto (W (k + 1 + 1)) (hZW (k + 1 + 1))
              (stepLin D (k + 1) (k + 1 + 1) rfl y))) =
          e_d (k + 1) w := by
        rw [hbproj]
        exact Subtype.ext hdy
      rw [hBB]
      change ((e_d (k + 1)).symm (e_d (k + 1) w)).1 = w.1
      rw [(e_d (k + 1)).symm_apply_apply]
    have hip : (Z_sub (k + 1)).subtype ((H' (k + 1)).subtype
        ((bH (k + 1)).equivFun.symm ((bH (k + 1)).equivFun h0))) = h0.1.1 := by
      simp
    have hzw_eq : z.1 + w.1 = y := Submodule.projection_add_projection_eq_self (hZW (k + 1)) y
    have hbh_eq : b.1 + h0.1 = z := Submodule.projection_add_projection_eq_self (hBH (k + 1)) z
    change (stepLin D k (k + 1) rfl ((W k).subtype ((e_d k).symm (B'_to_B (k + 1) b)))) i +
        ((W (k + 1)).subtype ((e_d (k + 1)).symm (B'_to_B (k + 1 + 1)
          ((B' (k + 1 + 1)).projectionOnto (H' (k + 1 + 1)) (hBH (k + 1 + 1))
            ((Z_sub (k + 1 + 1)).projectionOnto (W (k + 1 + 1)) (hZW (k + 1 + 1))
              (stepLin D (k + 1) (k + 1 + 1) rfl y)))))) i =
      y i + ((Z_sub (k + 1)).subtype ((H' (k + 1)).subtype
        ((bH (k + 1)).equivFun.symm ((bH (k + 1)).equivFun h0)))) i
    rw [hds, hsd, hip, ← hzw_eq, ← hbh_eq]
    simp only [Submodule.coe_add, Pi.add_apply]
    have hk2 : h0.1.1 i + w.1 i + h0.1.1 i = w.1 i := by
      calc
        h0.1.1 i + w.1 i + h0.1.1 i = w.1 i + (h0.1.1 i + h0.1.1 i) := by ring
        _ = w.1 i + 0 := by rw [zmod2_add_self]
        _ = w.1 i := by rw [add_zero]
    calc
      b.1.1 i + w.1 i = b.1.1 i + (h0.1.1 i + w.1 i + h0.1.1 i) := by rw [hk2]
      _ = b.1.1 i + h0.1.1 i + w.1 i + h0.1.1 i := by ring

private lemma X_d_a_sq (X : CochainComplex Obj ℤ) (k : ℤ) :
    (X.d (k + 1) (k + 1 + 1)).a * (X.d k (k + 1)).a = 0 := by
  have h := congrArg Hom.a (X.d_comp_d k (k + 1) (k + 1 + 1))
  simpa [CategoryStruct.comp] using h

private lemma X_d_c_sq (X : CochainComplex Obj ℤ) (k : ℤ) :
    (X.d (k + 1) (k + 1 + 1)).c * (X.d k (k + 1)).c = 0 := by
  have h := congrArg Hom.c (X.d_comp_d k (k + 1) (k + 1 + 1))
  simpa [CategoryStruct.comp] using h

private lemma X_d_b_rel (X : CochainComplex Obj ℤ) (k : ℤ) :
    (X.d (k + 1) (k + 1 + 1)).b * (X.d k (k + 1)).a +
      (X.d (k + 1) (k + 1 + 1)).c * (X.d k (k + 1)).b = 0 := by
  have h := congrArg Hom.b (X.d_comp_d k (k + 1) (k + 1 + 1))
  simpa [CategoryStruct.comp] using h

noncomputable def sA_of (X : CochainComplex Obj ℤ) :
    ZMod2Split (fun k => (X.X k).m) (fun k => (X.d k (k + 1)).a) :=
  split_zmod2_complex _ _ (X_d_a_sq X)

noncomputable def sC_of (X : CochainComplex Obj ℤ) :
    ZMod2Split (fun k => (X.X k).n) (fun k => (X.d k (k + 1)).c) :=
  split_zmod2_complex _ _ (X_d_c_sq X)

def Bbar (X : CochainComplex Obj ℤ) (k : ℤ) :
    Matrix (Fin ((sC_of X).h (k + 1))) (Fin ((sA_of X).h k)) (ZMod 2) :=
  (sC_of X).P (k + 1) * (X.d k (k + 1)).b * (sA_of X).I k

def X_min (X : CochainComplex Obj ℤ) : CochainComplex Obj ℤ :=
  CochainComplex.of
    (fun k => ⟨(sA_of X).h k, (sC_of X).h k⟩)
    (fun k => ⟨0, Bbar X k, 0⟩)
    (fun k => by
      apply Hom.ext <;> dsimp [CategoryStruct.comp]
      · simp
      · simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
      · simp)

private def sStep {r : ℤ → ℕ} {D : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) (ZMod 2)}
    (sp : ZMod2Split r D) (j k : ℤ) (h : j + 1 = k) :
    Matrix (Fin (r j)) (Fin (r k)) (ZMod 2) :=
  h ▸ sp.S j

private lemma b_mul_sStep (X : CochainComplex Obj ℤ) {j j' k : ℤ}
    (hjj : j = j') (h1 : j + 1 = k) (h2 : j' + 1 = k) :
    (X.d j k).b * sStep (sA_of X) j k h1 =
      (X.d j' k).b * sStep (sA_of X) j' k h2 := by
  subst hjj
  rfl

private def pXB (X : CochainComplex Obj ℤ) (k : ℤ) :
    Matrix (Fin ((sC_of X).h k)) (Fin (X.X k).m) (ZMod 2) :=
  (sC_of X).P k * (X.d (k - 1) k).b * sStep (sA_of X) (k - 1) k (Int.sub_add_cancel k 1)

private lemma pXB_succ (X : CochainComplex Obj ℤ) (k : ℤ) :
    pXB X (k + 1) = (sC_of X).P (k + 1) * (X.d k (k + 1)).b * (sA_of X).S k := by
  dsimp [pXB]
  rw [Matrix.mul_assoc, b_mul_sStep X (Int.add_sub_cancel k 1) _ rfl, ← Matrix.mul_assoc]
  rfl

def p_X (X : CochainComplex Obj ℤ) : X ⟶ X_min X :=
  CochainComplex.ofHom
    (fun k => ⟨(sA_of X).P k, pXB X k, (sC_of X).P k⟩)
    (fun k => by
      obtain ⟨m, rfl⟩ : ∃ m : ℤ, k = m + 1 := ⟨k - 1, (Int.sub_add_cancel k 1).symm⟩
      dsimp [X_min]
      simp only [CochainComplex.of_d]
      rw [pXB_succ, pXB_succ]
      apply Hom.ext <;> dsimp [CategoryStruct.comp, Bbar]
      · simp [(sA_of X).P_mul_D (m + 1)]
      · have hrel := congrArg ((sC_of X).P (m + 1 + 1) * ·) (X_d_b_rel X m)
        simp only [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc,
          (sC_of X).P_mul_D (m + 1), Matrix.zero_mul, add_zero] at hrel
        have hba0 : (sC_of X).P (m + 1 + 1) * (X.d (m + 1) (m + 1 + 1)).b *
            (X.d m (m + 1)).a = 0 := hrel
        have hhom := congrArg
          (fun M => (sC_of X).P (m + 1 + 1) * (X.d (m + 1) (m + 1 + 1)).b * M)
          ((sA_of X).homotopy_eq m)
        simp only [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, hba0,
          Matrix.zero_mul, zero_add] at hhom
        have hadd := congrArg (· + (sC_of X).P (m + 1 + 1) * (X.d (m + 1) (m + 1 + 1)).b) hhom
        simp only [Matrix.zero_mul, add_zero, ← Matrix.mul_assoc]
        calc
          (sC_of X).P (m + 1 + 1) * (X.d (m + 1) (m + 1 + 1)).b * (sA_of X).I (m + 1) *
              (sA_of X).P (m + 1) =
            (sC_of X).P (m + 1 + 1) * (X.d (m + 1) (m + 1 + 1)).b * (sA_of X).I (m + 1) *
              (sA_of X).P (m + 1) +
            ((sC_of X).P (m + 1 + 1) * (X.d (m + 1) (m + 1 + 1)).b +
              (sC_of X).P (m + 1 + 1) * (X.d (m + 1) (m + 1 + 1)).b) := by
            rw [mat_add_self, add_zero]
          _ = ((sC_of X).P (m + 1 + 1) * (X.d (m + 1) (m + 1 + 1)).b +
              (sC_of X).P (m + 1 + 1) * (X.d (m + 1) (m + 1 + 1)).b * (sA_of X).I (m + 1) *
              (sA_of X).P (m + 1)) +
              (sC_of X).P (m + 1 + 1) * (X.d (m + 1) (m + 1 + 1)).b := by abel
          _ = (sC_of X).P (m + 1 + 1) * (X.d (m + 1) (m + 1 + 1)).b * (sA_of X).S (m + 1) *
              (X.d (m + 1) (m + 1 + 1)).a +
              (sC_of X).P (m + 1 + 1) * (X.d (m + 1) (m + 1 + 1)).b := by
            simpa only [← Matrix.mul_assoc] using hadd.symm
      · simp [(sC_of X).P_mul_D (m + 1)])

def i_X (X : CochainComplex Obj ℤ) : X_min X ⟶ X :=
  CochainComplex.ofHom
    (fun k => ⟨(sA_of X).I k, (sC_of X).S k * (X.d k (k + 1)).b * (sA_of X).I k, (sC_of X).I k⟩)
    (fun k => by
      dsimp [X_min]
      simp only [CochainComplex.of_d]
      apply Hom.ext <;> dsimp [CategoryStruct.comp, Bbar]
      · simp [(sA_of X).D_mul_I k]
      · have hrel := congrArg (· * (sA_of X).I k) (X_d_b_rel X k)
        simp only [Matrix.add_mul, Matrix.zero_mul, Matrix.mul_assoc,
          (sA_of X).D_mul_I k, Matrix.mul_zero, zero_add] at hrel
        have hcb0 : (X.d (k + 1) (k + 1 + 1)).c * ((X.d k (k + 1)).b * (sA_of X).I k) = 0 := hrel
        have hhom := congrArg
          (fun M => M * ((X.d k (k + 1)).b * (sA_of X).I k))
          ((sC_of X).homotopy_eq k)
        simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, hcb0,
          Matrix.mul_zero, add_zero] at hhom
        simp only [Matrix.mul_zero, zero_add, Matrix.mul_assoc]
        calc
          (X.d k (k + 1)).b * (sA_of X).I k +
              (X.d k (k + 1)).c * ((sC_of X).S k * ((X.d k (k + 1)).b * (sA_of X).I k)) =
            (X.d k (k + 1)).c * ((sC_of X).S k * ((X.d k (k + 1)).b * (sA_of X).I k)) +
              (X.d k (k + 1)).b * (sA_of X).I k := add_comm _ _
          _ = ((X.d k (k + 1)).b * (sA_of X).I k +
              (sC_of X).I (k + 1) * ((sC_of X).P (k + 1) * ((X.d k (k + 1)).b * (sA_of X).I k))) +
              (X.d k (k + 1)).b * (sA_of X).I k := by rw [hhom]
          _ = (sC_of X).I (k + 1) * ((sC_of X).P (k + 1) * ((X.d k (k + 1)).b * (sA_of X).I k)) +
              ((X.d k (k + 1)).b * (sA_of X).I k + (X.d k (k + 1)).b * (sA_of X).I k) := by abel
          _ = _ := by rw [mat_add_self, add_zero]
      · simp [(sC_of X).D_mul_I k])

def s_X (X : CochainComplex Obj ℤ) : Homotopy (𝟙 X) (p_X X ≫ i_X X) where
  hom i j :=
    if hij : j + 1 = i then
      by
        subst hij
        exact ⟨(sA_of X).S j,
          (sC_of X).S j * (X.d j (j + 1)).b * (sA_of X).S j, (sC_of X).S j⟩
    else 0
  zero i j hij := by
    change ¬ (j + 1 = i) at hij
    simp [hij]
  comm k := by
    obtain ⟨m, rfl⟩ : ∃ m : ℤ, k = m + 1 := ⟨k - 1, (Int.sub_add_cancel k 1).symm⟩
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (m + 1) (m + 1 + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel m (m + 1) from rfl)]
    dsimp [p_X, i_X, X_min]
    rw [if_pos rfl, if_pos rfl]
    rw [pXB_succ]
    apply Hom.ext <;>
      simp only [hom_id_a, hom_id_b, hom_id_c, hom_add_a, hom_add_b, hom_add_c,
        hom_comp_a, hom_comp_b, hom_comp_c]
    · have ha := (sA_of X).homotopy_eq m
      have hcomm : (X.d m (m + 1)).a * (sA_of X).S m +
          (sA_of X).S (m + 1) * (X.d (m + 1) (m + 1 + 1)).a =
          (sA_of X).S (m + 1) * (X.d (m + 1) (m + 1 + 1)).a +
            (X.d m (m + 1)).a * (sA_of X).S m := add_comm _ _
      rw [← hcomm, ha, add_assoc]
      calc
        1 = 1 + 0 := (add_zero 1).symm
        _ = 1 + ((sA_of X).I (m + 1) * (sA_of X).P (m + 1) +
            (sA_of X).I (m + 1) * (sA_of X).P (m + 1)) := by rw [mat_add_self]
    · have hrel := X_d_b_rel X m
      have hba : (X.d (m + 1) (m + 1 + 1)).b * (X.d m (m + 1)).a =
          (X.d (m + 1) (m + 1 + 1)).c * (X.d m (m + 1)).b := by
        have := congrArg (· + (X.d (m + 1) (m + 1 + 1)).c * (X.d m (m + 1)).b) hrel
        simp only [zero_add, add_assoc, mat_add_self, add_zero] at this
        exact this
      have ha := congrArg (fun M => (sC_of X).S (m + 1) * (X.d (m + 1) (m + 1 + 1)).b * M)
        ((sA_of X).homotopy_eq m)
      have hc := congrArg (fun M => M * ((X.d m (m + 1)).b * (sA_of X).S m))
        ((sC_of X).homotopy_eq m)
      simp only [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul,
        Matrix.mul_assoc] at ha hc ⊢
      have hm1 : (sC_of X).S (m + 1) * ((X.d (m + 1) (m + 1 + 1)).b *
          ((sA_of X).S (m + 1) * (X.d (m + 1) (m + 1 + 1)).a)) +
          (sC_of X).S (m + 1) * (X.d (m + 1) (m + 1 + 1)).b +
          (sC_of X).S (m + 1) * ((X.d (m + 1) (m + 1 + 1)).b *
            ((sA_of X).I (m + 1) * (sA_of X).P (m + 1))) =
          (sC_of X).S (m + 1) * ((X.d (m + 1) (m + 1 + 1)).b *
            ((X.d m (m + 1)).a * (sA_of X).S m)) := by
        calc
          (sC_of X).S (m + 1) * ((X.d (m + 1) (m + 1 + 1)).b *
              ((sA_of X).S (m + 1) * (X.d (m + 1) (m + 1 + 1)).a)) +
              (sC_of X).S (m + 1) * (X.d (m + 1) (m + 1 + 1)).b +
              (sC_of X).S (m + 1) * ((X.d (m + 1) (m + 1 + 1)).b *
                ((sA_of X).I (m + 1) * (sA_of X).P (m + 1))) =
            (sC_of X).S (m + 1) * ((X.d (m + 1) (m + 1 + 1)).b *
              ((sA_of X).S (m + 1) * (X.d (m + 1) (m + 1 + 1)).a)) +
            ((sC_of X).S (m + 1) * (X.d (m + 1) (m + 1 + 1)).b +
              (sC_of X).S (m + 1) * ((X.d (m + 1) (m + 1 + 1)).b *
                ((sA_of X).I (m + 1) * (sA_of X).P (m + 1)))) := add_assoc _ _ _
          _ = (sC_of X).S (m + 1) * ((X.d (m + 1) (m + 1 + 1)).b *
                ((sA_of X).S (m + 1) * (X.d (m + 1) (m + 1 + 1)).a)) +
              ((sC_of X).S (m + 1) * ((X.d (m + 1) (m + 1 + 1)).b *
                  ((X.d m (m + 1)).a * (sA_of X).S m)) +
                (sC_of X).S (m + 1) * ((X.d (m + 1) (m + 1 + 1)).b *
                  ((sA_of X).S (m + 1) * (X.d (m + 1) (m + 1 + 1)).a))) := by rw [← ha]
          _ = (sC_of X).S (m + 1) * ((X.d (m + 1) (m + 1 + 1)).b *
                  ((X.d m (m + 1)).a * (sA_of X).S m)) +
              ((sC_of X).S (m + 1) * ((X.d (m + 1) (m + 1 + 1)).b *
                  ((sA_of X).S (m + 1) * (X.d (m + 1) (m + 1 + 1)).a)) +
                (sC_of X).S (m + 1) * ((X.d (m + 1) (m + 1 + 1)).b *
                  ((sA_of X).S (m + 1) * (X.d (m + 1) (m + 1 + 1)).a))) := by
              rw [add_comm ((sC_of X).S (m + 1) * ((X.d (m + 1) (m + 1 + 1)).b *
                  ((X.d m (m + 1)).a * (sA_of X).S m))),
                ← add_assoc, add_comm _ ((sC_of X).S (m + 1) * _)]
          _ = _ := by rw [mat_add_self, add_zero]
      have hm0 : (X.d m (m + 1)).b * (sA_of X).S m +
          (X.d m (m + 1)).c * ((sC_of X).S m * ((X.d m (m + 1)).b * (sA_of X).S m)) +
          (sC_of X).I (m + 1) * ((sC_of X).P (m + 1) * ((X.d m (m + 1)).b * (sA_of X).S m)) =
          (sC_of X).S (m + 1) * ((X.d (m + 1) (m + 1 + 1)).c *
            ((X.d m (m + 1)).b * (sA_of X).S m)) := by
        calc
          _ = ((X.d m (m + 1)).b * (sA_of X).S m +
                (sC_of X).I (m + 1) * ((sC_of X).P (m + 1) * ((X.d m (m + 1)).b * (sA_of X).S m))) +
              (X.d m (m + 1)).c * ((sC_of X).S m * ((X.d m (m + 1)).b * (sA_of X).S m)) := by
            abel
          _ = ((X.d m (m + 1)).c * ((sC_of X).S m * ((X.d m (m + 1)).b * (sA_of X).S m)) +
                (sC_of X).S (m + 1) * ((X.d (m + 1) (m + 1 + 1)).c *
                  ((X.d m (m + 1)).b * (sA_of X).S m))) +
              (X.d m (m + 1)).c * ((sC_of X).S m * ((X.d m (m + 1)).b * (sA_of X).S m)) := by
            rw [hc]
          _ = (sC_of X).S (m + 1) * ((X.d (m + 1) (m + 1 + 1)).c *
                ((X.d m (m + 1)).b * (sA_of X).S m)) +
              ((X.d m (m + 1)).c * ((sC_of X).S m * ((X.d m (m + 1)).b * (sA_of X).S m)) +
                (X.d m (m + 1)).c * ((sC_of X).S m * ((X.d m (m + 1)).b * (sA_of X).S m))) := by
            abel
          _ = _ := by rw [mat_add_self, add_zero]
      have heq12 : (sC_of X).S (m + 1) * ((X.d (m + 1) (m + 1 + 1)).b *
            ((X.d m (m + 1)).a * (sA_of X).S m)) =
          (sC_of X).S (m + 1) * ((X.d (m + 1) (m + 1 + 1)).c *
            ((X.d m (m + 1)).b * (sA_of X).S m)) := by
        simp only [← Matrix.mul_assoc, hba]
      calc
        0 = ((sC_of X).S (m + 1) * ((X.d (m + 1) (m + 1 + 1)).c *
              ((X.d m (m + 1)).b * (sA_of X).S m))) +
            ((sC_of X).S (m + 1) * ((X.d (m + 1) (m + 1 + 1)).c *
              ((X.d m (m + 1)).b * (sA_of X).S m))) := (mat_add_self _).symm
        _ = (sC_of X).S (m + 1) * ((X.d (m + 1) (m + 1 + 1)).b *
              ((X.d m (m + 1)).a * (sA_of X).S m)) +
            (sC_of X).S (m + 1) * ((X.d (m + 1) (m + 1 + 1)).c *
              ((X.d m (m + 1)).b * (sA_of X).S m)) := by rw [heq12]
        _ = _ := by rw [← hm1, ← hm0]; abel
    · have hc := (sC_of X).homotopy_eq m
      have hcomm : (X.d m (m + 1)).c * (sC_of X).S m +
          (sC_of X).S (m + 1) * (X.d (m + 1) (m + 1 + 1)).c =
          (sC_of X).S (m + 1) * (X.d (m + 1) (m + 1 + 1)).c +
            (X.d m (m + 1)).c * (sC_of X).S m := add_comm _ _
      rw [← hcomm, hc, add_assoc]
      calc
        1 = 1 + 0 := (add_zero 1).symm
        _ = 1 + ((sC_of X).I (m + 1) * (sC_of X).P (m + 1) +
            (sC_of X).I (m + 1) * (sC_of X).P (m + 1)) := by rw [mat_add_self]

/-! Direct 3-way decomposition of `X_min X` into `X1_c`, `X2_c`, `X3_c` -/

def X1_c (a : ℤ → ℕ) : CochainComplex Obj ℤ :=
  CochainComplex.of (fun k => ⟨a k, 0⟩) (fun _ => 0) (fun _ => by simp)

def X2_c (b : ℤ → ℕ) : CochainComplex Obj ℤ :=
  CochainComplex.of (fun k => ⟨0, b k⟩) (fun _ => 0) (fun _ => by simp)

def X3_c (l : ℤ → ℕ) : CochainComplex Obj ℤ :=
  CochainComplex.of
    (fun k => ⟨l k, l (k - 1)⟩)
    (fun k => ⟨0, idCast (congrArg l (Int.add_sub_cancel k 1).symm), 0⟩)
    (fun k => by
      apply Hom.ext <;> dsimp [CategoryStruct.comp]
      · simp
      · simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
      · simp)

private def tStep {hA hC : ℤ → ℕ}
    (M : ∀ k, Matrix (Fin (hC (k + 1))) (Fin (hA k)) (ZMod 2))
    (j k : ℤ) (hj : j + 1 = k) :
    (Fin (hA j) → ZMod 2) →ₗ[ZMod 2] (Fin (hC k) → ZMod 2) :=
  hj ▸ Matrix.toLin' (M j)

private lemma tStep_eq_cast {hA hC : ℤ → ℕ}
    (M : ∀ k, Matrix (Fin (hC (k + 1))) (Fin (hA k)) (ZMod 2))
    {j j' k : ℤ} (hjj : j = j') (h1 : j + 1 = k) (h2 : j' + 1 = k)
    (x : Fin (hA j) → ZMod 2) :
    tStep M j k h1 x = tStep M j' k h2 (hjj ▸ x) := by
  subst hjj
  rfl

private lemma tStep_eq_zero_iff {hA hC : ℤ → ℕ}
    (M : ∀ k, Matrix (Fin (hC (k + 1))) (Fin (hA k)) (ZMod 2))
    {j k₁ k₂ : ℤ} (hkk : k₁ = k₂) (h1 : j + 1 = k₁) (h2 : j + 1 = k₂)
    (x : Fin (hA j) → ZMod 2) :
    tStep M j k₁ h1 x = 0 ↔ tStep M j k₂ h2 x = 0 := by
  subst hkk
  rfl

structure MatrixSeqSplit (hA hC : ℤ → ℕ)
    (M : ∀ k, Matrix (Fin (hC (k + 1))) (Fin (hA k)) (ZMod 2)) where
  a : ℤ → ℕ
  b : ℤ → ℕ
  l : ℤ → ℕ
  p1A : ∀ k, Matrix (Fin (a k)) (Fin (hA k)) (ZMod 2)
  i1A : ∀ k, Matrix (Fin (hA k)) (Fin (a k)) (ZMod 2)
  p3A : ∀ k, Matrix (Fin (l k)) (Fin (hA k)) (ZMod 2)
  i3A : ∀ k, Matrix (Fin (hA k)) (Fin (l k)) (ZMod 2)
  p2C : ∀ k, Matrix (Fin (b k)) (Fin (hC k)) (ZMod 2)
  i2C : ∀ k, Matrix (Fin (hC k)) (Fin (b k)) (ZMod 2)
  p3C : ∀ k, Matrix (Fin (l (k - 1))) (Fin (hC k)) (ZMod 2)
  i3C : ∀ k, Matrix (Fin (hC k)) (Fin (l (k - 1))) (ZMod 2)
  A_split : ∀ k, i1A k * p1A k + i3A k * p3A k = 1
  C_split : ∀ k, i2C k * p2C k + i3C k * p3C k = 1
  M_mul_i1A : ∀ k, M k * i1A k = 0
  p2C_mul_M : ∀ k, p2C (k + 1) * M k = 0
  p3C_mul_M : ∀ k, p3C (k + 1) * M k = idCast (congrArg l (Int.add_sub_cancel k 1).symm) * p3A k
  M_mul_i3A : ∀ k, M k * i3A k = i3C (k + 1) * idCast (congrArg l (Int.add_sub_cancel k 1).symm)

def split_matrix_seq (hA hC : ℤ → ℕ)
    (M : ∀ k, Matrix (Fin (hC (k + 1))) (Fin (hA k)) (ZMod 2)) :
    MatrixSeqSplit hA hC M := by
  let K1 : ∀ k : ℤ, Submodule (ZMod 2) (Fin (hA k) → ZMod 2) :=
    fun k => LinearMap.ker (tStep M k (k + 1) rfl)
  have hKU_ex : ∀ k : ℤ, ∃ U' : Submodule (ZMod 2) (Fin (hA k) → ZMod 2), IsCompl (K1 k) U' :=
    fun k => Submodule.exists_isCompl (K1 k)
  let U : ∀ k : ℤ, Submodule (ZMod 2) (Fin (hA k) → ZMod 2) :=
    fun k => (hKU_ex k).choose
  have hKU : ∀ k, IsCompl (K1 k) (U k) :=
    fun k => (hKU_ex k).choose_spec
  let R_C : ∀ k : ℤ, Submodule (ZMod 2) (Fin (hC k) → ZMod 2) :=
    fun k => LinearMap.range (tStep M (k - 1) k (Int.sub_add_cancel k 1))
  have hRQ_ex : ∀ k : ℤ, ∃ Q' : Submodule (ZMod 2) (Fin (hC k) → ZMod 2), IsCompl (R_C k) Q' :=
    fun k => Submodule.exists_isCompl (R_C k)
  let Q_C : ∀ k : ℤ, Submodule (ZMod 2) (Fin (hC k) → ZMod 2) :=
    fun k => (hRQ_ex k).choose
  have hRQ : ∀ k, IsCompl (R_C k) (Q_C k) :=
    fun k => (hRQ_ex k).choose_spec
  let bK : ∀ k : ℤ, Module.Basis (Fin (Module.finrank (ZMod 2) (K1 k))) (ZMod 2) (K1 k) :=
    fun k => Module.finBasis (ZMod 2) (K1 k)
  let bU : ∀ k : ℤ, Module.Basis (Fin (Module.finrank (ZMod 2) (U k))) (ZMod 2) (U k) :=
    fun k => Module.finBasis (ZMod 2) (U k)
  let bQ : ∀ k : ℤ, Module.Basis (Fin (Module.finrank (ZMod 2) (Q_C k))) (ZMod 2) (Q_C k) :=
    fun k => Module.finBasis (ZMod 2) (Q_C k)
  let a : ℤ → ℕ := fun k => Module.finrank (ZMod 2) (K1 k)
  let b : ℤ → ℕ := fun k => Module.finrank (ZMod 2) (Q_C k)
  let l : ℤ → ℕ := fun k => Module.finrank (ZMod 2) (U k)
  let f_pred : ∀ k : ℤ, U (k - 1) →ₗ[ZMod 2] R_C k := fun k =>
    (tStep M (k - 1) k (Int.sub_add_cancel k 1)).comp (U (k - 1)).subtype |>.codRestrict
      (R_C k) (fun u => ⟨u.1, rfl⟩)
  have hf_pred_bij : ∀ k, Function.Bijective (f_pred k) := by
    intro k
    constructor
    · intro u₁ u₂ hu
      have hker : u₁.1 - u₂.1 ∈ K1 (k - 1) := by
        have hstep := congrArg Subtype.val hu
        have hlin : tStep M (k - 1) k (Int.sub_add_cancel k 1) (u₁.1 - u₂.1) = 0 := by
          rw [map_sub, sub_eq_zero]
          exact hstep
        rw [LinearMap.mem_ker]
        exact (tStep_eq_zero_iff M (Int.sub_add_cancel k 1)
          rfl (Int.sub_add_cancel k 1) _).mpr hlin
      have hbot : u₁.1 - u₂.1 ∈ K1 (k - 1) ⊓ U (k - 1) := ⟨hker, (U (k - 1)).sub_mem u₁.2 u₂.2⟩
      rw [(hKU (k - 1)).inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hbot
      exact Subtype.ext hbot
    · rintro ⟨y, ⟨x, rfl⟩⟩
      let k1 := (K1 (k - 1)).projectionOnto (U (k - 1)) (hKU (k - 1)) x
      let u := (U (k - 1)).projectionOnto (K1 (k - 1)) (hKU (k - 1)).symm x
      have hdecomp : k1.1 + u.1 = x := Submodule.projection_add_projection_eq_self (hKU (k - 1)) x
      have hkzero : tStep M (k - 1) k (Int.sub_add_cancel k 1) k1.1 = 0 :=
        (tStep_eq_zero_iff M (Int.sub_add_cancel k 1) rfl (Int.sub_add_cancel k 1) _).mp
          ((LinearMap.mem_ker).mp k1.2)
      refine ⟨u, Subtype.ext ?_⟩
      change tStep M (k - 1) k (Int.sub_add_cancel k 1) u.1 = _
      calc
        tStep M (k - 1) k (Int.sub_add_cancel k 1) u.1
            = tStep M (k - 1) k (Int.sub_add_cancel k 1) k1.1 +
              tStep M (k - 1) k (Int.sub_add_cancel k 1) u.1 := by rw [hkzero, zero_add]
        _ = tStep M (k - 1) k (Int.sub_add_cancel k 1) x := by rw [← map_add, hdecomp]
  let e_pred : ∀ k : ℤ, U (k - 1) ≃ₗ[ZMod 2] R_C k :=
    fun k => LinearEquiv.ofBijective (f_pred k) (hf_pred_bij k)
  let bR : ∀ k : ℤ, Module.Basis (Fin (l (k - 1))) (ZMod 2) (R_C k) :=
    fun k => (bU (k - 1)).map (e_pred k)
  let p1A_lin : ∀ k, (Fin (hA k) → ZMod 2) →ₗ[ZMod 2] (Fin (a k) → ZMod 2) := fun k =>
    (bK k).equivFun.toLinearMap ∘ₗ ((K1 k).projectionOnto (U k) (hKU k))
  let i1A_lin : ∀ k, (Fin (a k) → ZMod 2) →ₗ[ZMod 2] (Fin (hA k) → ZMod 2) := fun k =>
    (K1 k).subtype ∘ₗ (bK k).equivFun.symm.toLinearMap
  let p3A_lin : ∀ k, (Fin (hA k) → ZMod 2) →ₗ[ZMod 2] (Fin (l k) → ZMod 2) := fun k =>
    (bU k).equivFun.toLinearMap ∘ₗ ((U k).projectionOnto (K1 k) (hKU k).symm)
  let i3A_lin : ∀ k, (Fin (l k) → ZMod 2) →ₗ[ZMod 2] (Fin (hA k) → ZMod 2) := fun k =>
    (U k).subtype ∘ₗ (bU k).equivFun.symm.toLinearMap
  let p2C_lin : ∀ k, (Fin (hC k) → ZMod 2) →ₗ[ZMod 2] (Fin (b k) → ZMod 2) := fun k =>
    (bQ k).equivFun.toLinearMap ∘ₗ ((Q_C k).projectionOnto (R_C k) (hRQ k).symm)
  let i2C_lin : ∀ k, (Fin (b k) → ZMod 2) →ₗ[ZMod 2] (Fin (hC k) → ZMod 2) := fun k =>
    (Q_C k).subtype ∘ₗ (bQ k).equivFun.symm.toLinearMap
  let p3C_lin : ∀ k, (Fin (hC k) → ZMod 2) →ₗ[ZMod 2] (Fin (l (k - 1)) → ZMod 2) := fun k =>
    (bR k).equivFun.toLinearMap ∘ₗ ((R_C k).projectionOnto (Q_C k) (hRQ k))
  let i3C_lin : ∀ k, (Fin (l (k - 1)) → ZMod 2) →ₗ[ZMod 2] (Fin (hC k) → ZMod 2) := fun k =>
    (R_C k).subtype ∘ₗ (bR k).equivFun.symm.toLinearMap
  have hMmat : ∀ j : ℤ, M j = LinearMap.toMatrix' (tStep M j (j + 1) rfl) :=
    fun j => (LinearMap.toMatrix'_toLin' (M j)).symm
  refine ⟨a, b, l,
    fun k => LinearMap.toMatrix' (p1A_lin k), fun k => LinearMap.toMatrix' (i1A_lin k),
    fun k => LinearMap.toMatrix' (p3A_lin k), fun k => LinearMap.toMatrix' (i3A_lin k),
    fun k => LinearMap.toMatrix' (p2C_lin k), fun k => LinearMap.toMatrix' (i2C_lin k),
    fun k => LinearMap.toMatrix' (p3C_lin k), fun k => LinearMap.toMatrix' (i3C_lin k),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp, ← map_add, ← LinearMap.toMatrix'_id]
    congr 1
    refine LinearMap.ext fun x => ?_
    change ((K1 k).subtype ((bK k).equivFun.symm ((bK k).equivFun
        ((K1 k).projectionOnto (U k) (hKU k) x))) +
      (U k).subtype ((bU k).equivFun.symm ((bU k).equivFun
        ((U k).projectionOnto (K1 k) (hKU k).symm x)))) = x
    simp only [LinearEquiv.symm_apply_apply]
    exact Submodule.projection_add_projection_eq_self (hKU k) x
  · intro k
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp, ← map_add, ← LinearMap.toMatrix'_id]
    congr 1
    refine LinearMap.ext fun x => ?_
    change ((Q_C k).subtype ((bQ k).equivFun.symm ((bQ k).equivFun
        ((Q_C k).projectionOnto (R_C k) (hRQ k).symm x))) +
      (R_C k).subtype ((bR k).equivFun.symm ((bR k).equivFun
        ((R_C k).projectionOnto (Q_C k) (hRQ k) x)))) = x
    simp only [LinearEquiv.symm_apply_apply]
    rw [add_comm]
    exact Submodule.projection_add_projection_eq_self (hRQ k) x
  · intro k
    rw [hMmat k, ← LinearMap.toMatrix'_comp]
    have h0 : (tStep M k (k + 1) rfl).comp (i1A_lin k) = 0 := by
      refine LinearMap.ext fun v => ?_
      change (tStep M k (k + 1) rfl) ((K1 k).subtype ((bK k).equivFun.symm v)) = 0
      exact (LinearMap.mem_ker).mp ((bK k).equivFun.symm v).2
    rw [h0, map_zero]
  · intro k
    rw [hMmat k, ← LinearMap.toMatrix'_comp]
    have h0 : (p2C_lin (k + 1)).comp (tStep M k (k + 1) rfl) = 0 := by
      refine LinearMap.ext fun x => ?_
      change (bQ (k + 1)).equivFun ((Q_C (k + 1)).projectionOnto (R_C (k + 1)) (hRQ (k + 1)).symm
        (tStep M k (k + 1) rfl x)) = 0
      have hxR : tStep M k (k + 1) rfl x ∈ R_C (k + 1) :=
        ⟨(Int.add_sub_cancel k 1).symm ▸ x,
          (tStep_eq_cast M (Int.add_sub_cancel k 1).symm rfl
            (Int.sub_add_cancel (k + 1) 1) x).symm⟩
      rw [Submodule.projectionOnto_apply_of_mem_right (hRQ (k + 1)).symm hxR]
      simp
    rw [h0, map_zero]
  · intro k
    have aux : ∀ (j : ℤ) (hjk : j = k) (hj1 : j + 1 = k + 1)
        (R : Submodule (ZMod 2) (Fin (hC (k + 1)) → ZMod 2))
        (Q : Submodule (ZMod 2) (Fin (hC (k + 1)) → ZMod 2))
        (hRQ' : IsCompl R Q)
        (e : U j ≃ₗ[ZMod 2] R)
        (he : ∀ u : U j, (e u).1 = tStep M j (k + 1) hj1 u.1)
        (hmem : ∀ x, tStep M k (k + 1) rfl x ∈ R),
        LinearMap.toMatrix' (((bU j).map e).equivFun.toLinearMap ∘ₗ
            (R.projectionOnto Q hRQ')) * M k =
          idCast (congrArg l hjk.symm) * LinearMap.toMatrix' (p3A_lin k) := by
      intro j hjk hj1 R Q hRQ' e he hmem
      subst hjk
      simp only [idCast_rfl, Matrix.one_mul]
      rw [hMmat j, ← LinearMap.toMatrix'_comp]
      congr 1
      refine LinearMap.ext fun x => funext fun i => ?_
      change (((bU j).map e).equivFun ((R.projectionOnto Q hRQ') (tStep M j (j + 1) rfl x))) i =
        ((bU j).equivFun ((U j).projectionOnto (K1 j) (hKU j).symm x)) i
      let k1 := (K1 j).projectionOnto (U j) (hKU j) x
      let u := (U j).projectionOnto (K1 j) (hKU j).symm x
      have hdecomp : k1.1 + u.1 = x := Submodule.projection_add_projection_eq_self (hKU j) x
      have hk0 : tStep M j (j + 1) rfl k1.1 = 0 := (LinearMap.mem_ker).mp k1.2
      have htx : tStep M j (j + 1) rfl x = (e u).1 := by
        rw [← hdecomp, map_add, hk0, zero_add, he u]
      have hproj : R.projectionOnto Q hRQ' (tStep M j (j + 1) rfl x) = e u := by
        have h1 := Submodule.projectionOnto_apply_left hRQ' ⟨tStep M j (j + 1) rfl x, hmem x⟩
        exact h1.trans (Subtype.ext htx)
      rw [hproj]
      simp [Module.Basis.equivFun_apply]
      rfl
    exact aux ((k + 1) - 1) (Int.add_sub_cancel k 1) (Int.sub_add_cancel (k + 1) 1)
      (R_C (k + 1)) (Q_C (k + 1)) (hRQ (k + 1)) (e_pred (k + 1))
      (fun _ => rfl)
      (fun x => ⟨(Int.add_sub_cancel k 1).symm ▸ x,
        (tStep_eq_cast M (Int.add_sub_cancel k 1).symm rfl
          (Int.sub_add_cancel (k + 1) 1) x).symm⟩)
  · intro k
    have aux : ∀ (j : ℤ) (hjk : j = k) (hj1 : j + 1 = k + 1)
        (R : Submodule (ZMod 2) (Fin (hC (k + 1)) → ZMod 2))
        (e : U j ≃ₗ[ZMod 2] R)
        (he : ∀ u : U j, (e u).1 = tStep M j (k + 1) hj1 u.1),
        M k * LinearMap.toMatrix' (i3A_lin k) =
          LinearMap.toMatrix' (R.subtype ∘ₗ ((bU j).map e).equivFun.symm.toLinearMap) *
            idCast (congrArg l hjk.symm) := by
      intro j hjk hj1 R e he
      subst hjk
      simp only [idCast_rfl, Matrix.mul_one]
      rw [hMmat j, ← LinearMap.toMatrix'_comp]
      congr 1
      refine LinearMap.ext fun v => funext fun i => ?_
      change (tStep M j (j + 1) rfl) ((U j).subtype ((bU j).equivFun.symm v)) i =
        ((R.subtype (((bU j).map e).equivFun.symm v)) i)
      have hsym : ((bU j).map e).equivFun.symm v = e ((bU j).equivFun.symm v) := by
        simp only [Module.Basis.equivFun_symm_apply, Module.Basis.map_apply, map_sum, map_smul]
      rw [hsym]
      exact congrArg (fun y => y i) (he ((bU j).equivFun.symm v)).symm
    exact aux ((k + 1) - 1) (Int.add_sub_cancel k 1) (Int.sub_add_cancel (k + 1) 1)
      (R_C (k + 1)) (e_pred (k + 1)) (fun _ => rfl)

noncomputable def splitB (X : CochainComplex Obj ℤ) :
    MatrixSeqSplit (fun k => (sA_of X).h k) (fun k => (sC_of X).h k) (Bbar X) :=
  split_matrix_seq _ _ (Bbar X)

def X1_of (X : CochainComplex Obj ℤ) : CochainComplex Obj ℤ := X1_c (splitB X).a
def X2_of (X : CochainComplex Obj ℤ) : CochainComplex Obj ℤ := X2_c (splitB X).b
def X3_of (X : CochainComplex Obj ℤ) : CochainComplex Obj ℤ := X3_c (splitB X).l

def π1_min (X : CochainComplex Obj ℤ) : X_min X ⟶ X1_of X :=
  CochainComplex.ofHom
    (fun k => (⟨(splitB X).p1A k, 0, 0⟩ :
      Hom ⟨(sA_of X).h k, (sC_of X).h k⟩ ⟨(splitB X).a k, 0⟩))
    (fun k => by
      dsimp [X_min, X1_of, X1_c]
      simp only [CochainComplex.of_d]
      apply Hom.ext <;> dsimp [CategoryStruct.comp]
      · simp only [Matrix.zero_mul, Matrix.mul_zero]
      · simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero]
      · simp only [Matrix.mul_zero])

def ι1_min (X : CochainComplex Obj ℤ) : X1_of X ⟶ X_min X :=
  CochainComplex.ofHom
    (fun k => (⟨(splitB X).i1A k, 0, 0⟩ :
      Hom ⟨(splitB X).a k, 0⟩ ⟨(sA_of X).h k, (sC_of X).h k⟩))
    (fun k => by
      dsimp [X_min, X1_of, X1_c]
      simp only [CochainComplex.of_d]
      apply Hom.ext <;> dsimp [CategoryStruct.comp]
      · simp only [Matrix.zero_mul, Matrix.mul_zero]
      · simp only [Matrix.mul_zero, add_zero, (splitB X).M_mul_i1A k]
      · simp only [Matrix.mul_zero])

def π2_min (X : CochainComplex Obj ℤ) : X_min X ⟶ X2_of X :=
  CochainComplex.ofHom
    (fun k => (⟨0, 0, (splitB X).p2C k⟩ :
      Hom ⟨(sA_of X).h k, (sC_of X).h k⟩ ⟨0, (splitB X).b k⟩))
    (fun k => by
      dsimp [X_min, X2_of, X2_c]
      simp only [CochainComplex.of_d]
      apply Hom.ext <;> dsimp [CategoryStruct.comp]
      · simp only [Matrix.mul_zero]
      · simp only [Matrix.mul_zero, zero_add, (splitB X).p2C_mul_M k]
      · simp only [Matrix.zero_mul, Matrix.mul_zero])

def ι2_min (X : CochainComplex Obj ℤ) : X2_of X ⟶ X_min X :=
  CochainComplex.ofHom
    (fun k => (⟨0, 0, (splitB X).i2C k⟩ :
      Hom ⟨0, (splitB X).b k⟩ ⟨(sA_of X).h k, (sC_of X).h k⟩))
    (fun k => by
      dsimp [X_min, X2_of, X2_c]
      simp only [CochainComplex.of_d]
      apply Hom.ext <;> dsimp [CategoryStruct.comp]
      · simp only [Matrix.mul_zero]
      · simp only [Matrix.mul_zero, zero_add]
      · simp only [Matrix.zero_mul, Matrix.mul_zero])

def π3_min (X : CochainComplex Obj ℤ) : X_min X ⟶ X3_of X :=
  CochainComplex.ofHom
    (fun k => (⟨(splitB X).p3A k, 0, (splitB X).p3C k⟩ :
      Hom ⟨(sA_of X).h k, (sC_of X).h k⟩ ⟨(splitB X).l k, (splitB X).l (k - 1)⟩))
    (fun k => by
      dsimp [X_min, X3_of, X3_c]
      simp only [CochainComplex.of_d]
      apply Hom.ext <;> dsimp [CategoryStruct.comp]
      · simp only [Matrix.zero_mul, Matrix.mul_zero]
      · simp only [Matrix.mul_zero, add_zero, zero_add]
        exact ((splitB X).p3C_mul_M k).symm
      · simp only [Matrix.zero_mul, Matrix.mul_zero])

def ι3_min (X : CochainComplex Obj ℤ) : X3_of X ⟶ X_min X :=
  CochainComplex.ofHom
    (fun k => (⟨(splitB X).i3A k, 0, (splitB X).i3C k⟩ :
      Hom ⟨(splitB X).l k, (splitB X).l (k - 1)⟩ ⟨(sA_of X).h k, (sC_of X).h k⟩))
    (fun k => by
      dsimp [X_min, X3_of, X3_c]
      simp only [CochainComplex.of_d]
      apply Hom.ext <;> dsimp [CategoryStruct.comp]
      · simp only [Matrix.zero_mul, Matrix.mul_zero]
      · simp only [Matrix.mul_zero, add_zero, zero_add]
        exact (splitB X).M_mul_i3A k
      · simp only [Matrix.zero_mul, Matrix.mul_zero])

private lemma min_decomp_at (X : CochainComplex Obj ℤ) (k : ℤ) :
    ((⟨(splitB X).p1A k, 0, 0⟩ :
        Hom ⟨(sA_of X).h k, (sC_of X).h k⟩ ⟨(splitB X).a k, 0⟩) ≫
      (⟨(splitB X).i1A k, 0, 0⟩ :
        Hom ⟨(splitB X).a k, 0⟩ ⟨(sA_of X).h k, (sC_of X).h k⟩)) +
    ((⟨0, 0, (splitB X).p2C k⟩ :
        Hom ⟨(sA_of X).h k, (sC_of X).h k⟩ ⟨0, (splitB X).b k⟩) ≫
      (⟨0, 0, (splitB X).i2C k⟩ :
        Hom ⟨0, (splitB X).b k⟩ ⟨(sA_of X).h k, (sC_of X).h k⟩)) +
    ((⟨(splitB X).p3A k, 0, (splitB X).p3C k⟩ :
        Hom ⟨(sA_of X).h k, (sC_of X).h k⟩ ⟨(splitB X).l k, (splitB X).l (k - 1)⟩) ≫
      (⟨(splitB X).i3A k, 0, (splitB X).i3C k⟩ :
        Hom ⟨(splitB X).l k, (splitB X).l (k - 1)⟩ ⟨(sA_of X).h k, (sC_of X).h k⟩)) =
    (𝟙 (⟨(sA_of X).h k, (sC_of X).h k⟩ : Obj)) := by
  apply Hom.ext <;>
    simp only [hom_id_a, hom_id_b, hom_id_c, hom_add_a, hom_add_b, hom_add_c,
      hom_comp_a, hom_comp_b, hom_comp_c]
  · simp only [Matrix.zero_mul, add_zero, (splitB X).A_split k]
  · simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero]
  · simp only [Matrix.zero_mul, zero_add, (splitB X).C_split k]

lemma min_decomp_id (X : CochainComplex Obj ℤ) :
    π1_min X ≫ ι1_min X + π2_min X ≫ ι2_min X + π3_min X ≫ ι3_min X = 𝟙 (X_min X) := by
  ext k
  exact min_decomp_at X k

def X1_K (X : K0) : K0 := (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).obj (X1_of X.as)
def X2_K (X : K0) : K0 := (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).obj (X2_of X.as)
def X3_K (X : K0) : K0 := (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).obj (X3_of X.as)

def π1 (X : K0) : X ⟶ X1_K X :=
  (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map (p_X X.as ≫ π1_min X.as)

def ι1 (X : K0) : X1_K X ⟶ X :=
  (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map (ι1_min X.as ≫ i_X X.as)

def π2 (X : K0) : X ⟶ X2_K X :=
  (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map (p_X X.as ≫ π2_min X.as)

def ι2 (X : K0) : X2_K X ⟶ X :=
  (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map (ι2_min X.as ≫ i_X X.as)

def π3 (X : K0) : X ⟶ X3_K X :=
  (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map (p_X X.as ≫ π3_min X.as)

def ι3 (X : K0) : X3_K X ⟶ X :=
  (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map (ι3_min X.as ≫ i_X X.as)

lemma decomp_id (X : K0) :
    π1 X ≫ ι1 X + π2 X ≫ ι2 X + π3 X ≫ ι3 X = 𝟙 X := by
  dsimp [π1, ι1, π2, ι2, π3, ι3]
  change (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map (p_X X.as ≫ π1_min X.as) ≫
        (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map (ι1_min X.as ≫ i_X X.as) +
      (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map (p_X X.as ≫ π2_min X.as) ≫
        (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map (ι2_min X.as ≫ i_X X.as) +
      (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map (p_X X.as ≫ π3_min X.as) ≫
        (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map (ι3_min X.as ≫ i_X X.as) =
    (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map (𝟙 X.as)
  simp only [← Functor.map_comp, ← Functor.map_add]
  have hco : (p_X X.as ≫ π1_min X.as) ≫ (ι1_min X.as ≫ i_X X.as) +
      (p_X X.as ≫ π2_min X.as) ≫ (ι2_min X.as ≫ i_X X.as) +
      (p_X X.as ≫ π3_min X.as) ≫ (ι3_min X.as ≫ i_X X.as) =
      p_X X.as ≫ i_X X.as := by
    calc
      _ = p_X X.as ≫ (π1_min X.as ≫ ι1_min X.as + π2_min X.as ≫ ι2_min X.as +
          π3_min X.as ≫ ι3_min X.as) ≫ i_X X.as := by
        simp only [Category.assoc, Preadditive.comp_add, Preadditive.add_comp]
      _ = p_X X.as ≫ 𝟙 (X_min X.as) ≫ i_X X.as := by rw [min_decomp_id]
      _ = p_X X.as ≫ i_X X.as := by rw [Category.id_comp]
  rw [hco]
  exact (HomotopyCategory.eq_of_homotopy _ _ (s_X X.as)).symm

end HPLDecomposition

section FPrimeAndLemmas

private lemma mat_eq_zero_left {n : ℕ} (M : Matrix (Fin 0) (Fin n) (ZMod 2)) : M = 0 := by
  ext i
  exact Fin.elim0 i

private lemma mat_eq_zero_right {m : ℕ} (M : Matrix (Fin m) (Fin 0) (ZMod 2)) : M = 0 := by
  ext _ j
  exact Fin.elim0 j

private lemma block21_zero {b a : ℤ → ℕ} (ψ : X2_c b ⟶ X1_c a) : ψ = 0 := by
  ext k
  change (ψ.f k : Hom ⟨0, b k⟩ ⟨a k, 0⟩) = 0
  apply Hom.ext
  · exact mat_eq_zero_right _
  · exact mat_eq_zero_left _
  · exact mat_eq_zero_left _

private lemma X1_c_d (a : ℤ → ℕ) (k : ℤ) : (X1_c a).d k (k + 1) = 0 := by
  dsimp [X1_c]
  simp only [CochainComplex.of_d]
  apply Hom.ext <;> rfl

private lemma X2_c_d (b : ℤ → ℕ) (k : ℤ) : (X2_c b).d k (k + 1) = 0 := by
  dsimp [X2_c]
  simp only [CochainComplex.of_d]
  apply Hom.ext <;> rfl

private lemma X3_c_d (l : ℤ → ℕ) (k : ℤ) :
    (X3_c l).d k (k + 1) =
      (⟨0, idCast (congrArg l (Int.add_sub_cancel k 1).symm), 0⟩ :
        Hom ⟨l k, l (k - 1)⟩ ⟨l (k + 1), l ((k + 1) - 1)⟩) := by
  dsimp [X3_c]
  simp only [CochainComplex.of_d]

private lemma S_X1_d_zero (a : ℤ → ℕ) (k : ℤ) :
    (S_cochain.obj (X1_c a)).d k (k + 1) = 0 := by
  rw [S_cochain_obj_d, X1_c_d, X1_c_d, SHom_zero, zero_add]
  apply Hom.ext <;> dsimp [injCross, SObj]
  · rfl
  · exact mat_eq_zero_right _
  · rfl

private def block31_null {l a : ℤ → ℕ} (ψ : X3_c l ⟶ X1_c a) :
    Homotopy (ψ ≫ f_cochain.app (X1_c a)) 0 := by
  let ψf : ∀ j : ℤ, Hom ⟨l j, l (j - 1)⟩ ⟨a j, 0⟩ := fun j => ψ.f j
  let hfun : ∀ j : ℤ, (X3_c l).X (j + 1) ⟶ (S_cochain.obj (X1_c a)).X j :=
    fun j => (⟨0, 0,
      injLeftMat (a j) 0 * (ψf j).a * idCast (congrArg l (Int.add_sub_cancel j 1))⟩ :
      Hom ⟨l (j + 1), l ((j + 1) - 1)⟩ ⟨0, a j + 0⟩)
  refine
    { hom := fun i j =>
        if hij : j + 1 = i then by subst hij; exact hfun j else 0
      zero := fun i j hij => by
        change ¬ (j + 1 = i) at hij
        simp [hij]
      comm := fun k => ?_ }
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, k = m + 1 := ⟨k - 1, (Int.sub_add_cancel k 1).symm⟩
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (m + 1) (m + 1 + 1) from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel m (m + 1) from rfl)]
  rw [S_X1_d_zero a m, comp_zero, add_zero, X3_c_d, dif_pos rfl]
  simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f, add_zero]
  apply Hom.ext
  · erw [hom_comp_a, hom_comp_a]
    dsimp [f_cochain, fCochainApp, hfun]
    erw [Matrix.zero_mul, Matrix.zero_mul]
    rfl
  · erw [hom_comp_b, hom_comp_b]
    dsimp [f_cochain, fCochainApp, hfun]
    have hfb : (ψ.f (m + 1)).b = 0 := mat_eq_zero_left _
    erw [hfb, Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add,
      Matrix.mul_assoc, Matrix.mul_assoc, idCast_mul_symm, Matrix.mul_one]
    rfl
  · erw [hom_comp_c, hom_comp_c]
    dsimp [f_cochain, fCochainApp, hfun]
    have hfc : (ψ.f (m + 1)).c = 0 := mat_eq_zero_left _
    erw [hfc, Matrix.mul_zero, Matrix.mul_zero]
    rfl

private lemma S_X2_d_eq (b : ℤ → ℕ) (k : ℤ) :
    (S_cochain.obj (X2_c b)).d k (k + 1) =
      (⟨0, injRightMat 0 (b (k + 1)), 0⟩ :
        Hom ⟨b (k + 1), 0 + b k⟩ ⟨b (k + 1 + 1), 0 + b (k + 1)⟩) := by
  rw [S_cochain_obj_d, X2_c_d, X2_c_d, SHom_zero, zero_add]
  apply Hom.ext <;> rfl

private def block12_null {a b : ℤ → ℕ} (ψ : X1_c a ⟶ X2_c b) :
    Homotopy (f_cochain.app (X1_c a) ≫ S_cochain.map ψ) 0 := by
  let ψf : ∀ j : ℤ, Hom ⟨a j, 0⟩ ⟨0, b j⟩ := fun j => ψ.f j
  let hfun : ∀ j : ℤ, (X1_c a).X (j + 1) ⟶ (S_cochain.obj (X2_c b)).X j :=
    fun j => (⟨(ψf (j + 1)).b, 0, 0⟩ : Hom ⟨a (j + 1), 0⟩ ⟨b (j + 1), 0 + b j⟩)
  refine
    { hom := fun i j =>
        if hij : j + 1 = i then by subst hij; exact hfun j else 0
      zero := fun i j hij => by
        change ¬ (j + 1 = i) at hij
        simp [hij]
      comm := fun k => ?_ }
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, k = m + 1 := ⟨k - 1, (Int.sub_add_cancel k 1).symm⟩
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (m + 1) (m + 1 + 1) from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel m (m + 1) from rfl)]
  dsimp only [Functor.id_obj]
  rw [X1_c_d, S_X2_d_eq b m, zero_comp, zero_add, dif_pos rfl]
  simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f, add_zero, S_cochain_map_f]
  apply Hom.ext
  · erw [hom_comp_a, hom_comp_a]
    dsimp [f_cochain, fCochainApp, SHom, hfun]
    erw [Matrix.mul_zero, Matrix.zero_mul]
    rfl
  · erw [hom_comp_b, hom_comp_b]
    dsimp [f_cochain, fCochainApp, SHom, hfun]
    have hfa : (ψ.f (m + 1)).a = 0 := mat_eq_zero_left _
    erw [Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero,
      block4Mat_mul_injLeft, hfa, Matrix.mul_zero, zero_add]
    rfl
  · erw [hom_comp_c, hom_comp_c]
    dsimp [f_cochain, fCochainApp, SHom, hfun]
    have hir : injRightMat ((X1_c a).X (m + 1)).m ((X1_c a).X (m + 1)).n = 0 :=
      mat_eq_zero_right _
    erw [hir, Matrix.mul_zero, Matrix.zero_mul]
    rfl

private lemma X13_hom_a_zero {a l : ℤ → ℕ} (ψ : X1_c a ⟶ X3_c l) (k : ℤ) :
    (ψ.f k).a = 0 := by
  let fk : Hom ⟨a k, 0⟩ ⟨l k, l (k - 1)⟩ := ψ.f k
  have hc := congrArg Hom.b (ψ.comm k (k + 1))
  rw [X1_c_d, X3_c_d, zero_comp] at hc
  erw [hom_comp_b, hom_zero_b, Matrix.zero_mul, add_zero] at hc
  dsimp only at hc
  have hc' : idCast (congrArg l (Int.add_sub_cancel k 1).symm) * fk.a = 0 := by
    exact hc
  have hm := congrArg (idCast (congrArg l (Int.add_sub_cancel k 1)) * ·) hc'
  rw [← Matrix.mul_assoc, idCast_mul_symm, Matrix.one_mul, Matrix.mul_zero] at hm
  exact hm

private def block13_null {a l : ℤ → ℕ} (ψ : X1_c a ⟶ X3_c l) :
    Homotopy ψ 0 := by
  let ψf : ∀ j : ℤ, Hom ⟨a j, 0⟩ ⟨l j, l (j - 1)⟩ := fun j => ψ.f j
  let hfun : ∀ j : ℤ, (X1_c a).X (j + 1) ⟶ (X3_c l).X j :=
    fun j => (⟨idCast (congrArg l (Int.add_sub_cancel j 1)) * (ψf (j + 1)).b, 0, 0⟩ :
      Hom ⟨a (j + 1), 0⟩ ⟨l j, l (j - 1)⟩)
  refine
    { hom := fun i j =>
        if hij : j + 1 = i then by subst hij; exact hfun j else 0
      zero := fun i j hij => by
        change ¬ (j + 1 = i) at hij
        simp [hij]
      comm := fun k => ?_ }
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, k = m + 1 := ⟨k - 1, (Int.sub_add_cancel k 1).symm⟩
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (m + 1) (m + 1 + 1) from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel m (m + 1) from rfl)]
  rw [X1_c_d, X3_c_d, zero_comp, zero_add, dif_pos rfl]
  simp only [HomologicalComplex.zero_f, add_zero]
  apply Hom.ext
  · erw [hom_comp_a]
    erw [X13_hom_a_zero ψ (m + 1), Matrix.zero_mul]
    rfl
  · erw [hom_comp_b]
    dsimp [hfun]
    erw [Matrix.zero_mul, add_zero, ← Matrix.mul_assoc, idCast_symm_mul, Matrix.one_mul]
  · erw [hom_comp_c]
    have hfc : (ψ.f (m + 1)).c = 0 := mat_eq_zero_right _
    erw [hfc, Matrix.zero_mul]
    rfl

private lemma K0_block21_zero {b a : ℤ → ℕ}
    (φ : (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).obj (X2_c b) ⟶
      (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).obj (X1_c a)) : φ = 0 := by
  obtain ⟨ψ, rfl⟩ := (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map_surjective φ
  rw [block21_zero ψ, Functor.map_zero]

private lemma K0_block31_f0_zero {l a : ℤ → ℕ}
    (φ : (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).obj (X3_c l) ⟶
      (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).obj (X1_c a)) :
    φ ≫ f0.app ((HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).obj (X1_c a)) = 0 := by
  obtain ⟨ψ, rfl⟩ := (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map_surjective φ
  change (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map ψ ≫
      (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map (f_cochain.app (X1_c a)) =
    (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map 0
  rw [← Functor.map_comp]
  exact HomotopyCategory.eq_of_homotopy _ _ (block31_null ψ)

private lemma K0_f0_block12_zero {a b : ℤ → ℕ}
    (φ : (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).obj (X1_c a) ⟶
      (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).obj (X2_c b)) :
    f0.app ((HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).obj (X1_c a)) ≫ S0.map φ = 0 := by
  obtain ⟨ψ, rfl⟩ := (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map_surjective φ
  change (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map (f_cochain.app (X1_c a)) ≫
      (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map (S_cochain.map ψ) =
    (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map 0
  rw [← Functor.map_comp]
  exact HomotopyCategory.eq_of_homotopy _ _ (block12_null ψ)

private lemma K0_block13_zero {a l : ℤ → ℕ}
    (φ : (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).obj (X1_c a) ⟶
      (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).obj (X3_c l)) : φ = 0 := by
  obtain ⟨ψ, rfl⟩ := (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map_surjective φ
  change (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map ψ =
    (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map 0
  exact HomotopyCategory.eq_of_homotopy _ _ (block13_null ψ)

private lemma K0_block21_K {X Y : K0} (φ : X2_K X ⟶ X1_K Y) : φ = 0 :=
  K0_block21_zero φ

private lemma K0_block31_f0_K {X Y : K0} (φ : X3_K X ⟶ X1_K Y) :
    φ ≫ f0.app (X1_K Y) = 0 :=
  K0_block31_f0_zero φ

private lemma K0_f0_block12_K {X Y : K0} (φ : X1_K X ⟶ X2_K Y) :
    f0.app (X1_K X) ≫ S0.map φ = 0 :=
  K0_f0_block12_zero φ

private lemma K0_block13_K {X Y : K0} (φ : X1_K X ⟶ X3_K Y) : φ = 0 :=
  K0_block13_zero φ

def f'0App (X : K0) : X ⟶ S0.obj X :=
  π1 X ≫ f0.app (X1_K X) ≫ S0.map (ι1 X)

lemma f'0_naturality {X Y : K0} (φ : X ⟶ Y) :
    φ ≫ f'0App Y = f'0App X ≫ S0.map φ := by
  have hL : φ ≫ f'0App Y =
      π1 X ≫ ((ι1 X ≫ φ ≫ π1 Y) ≫ f0.app (X1_K Y)) ≫ S0.map (ι1 Y) := by
    calc
      φ ≫ f'0App Y = (𝟙 X ≫ φ) ≫ f'0App Y := by rw [Category.id_comp]
      _ = ((π1 X ≫ ι1 X + π2 X ≫ ι2 X + π3 X ≫ ι3 X) ≫ φ) ≫ f'0App Y := by
          rw [decomp_id]
      _ = π1 X ≫ ((ι1 X ≫ φ ≫ π1 Y) ≫ f0.app (X1_K Y)) ≫ S0.map (ι1 Y) +
          π2 X ≫ (ι2 X ≫ φ ≫ π1 Y) ≫ f0.app (X1_K Y) ≫ S0.map (ι1 Y) +
          π3 X ≫ ((ι3 X ≫ φ ≫ π1 Y) ≫ f0.app (X1_K Y)) ≫ S0.map (ι1 Y) := by
          dsimp [f'0App]
          simp only [Preadditive.add_comp, Category.assoc]
      _ = π1 X ≫ ((ι1 X ≫ φ ≫ π1 Y) ≫ f0.app (X1_K Y)) ≫ S0.map (ι1 Y) := by
          rw [K0_block21_K (ι2 X ≫ φ ≫ π1 Y), K0_block31_f0_K (ι3 X ≫ φ ≫ π1 Y)]
          simp only [zero_comp, comp_zero, add_zero]
  have hR : f'0App X ≫ S0.map φ =
      π1 X ≫ (f0.app (X1_K X) ≫ S0.map (ι1 X ≫ φ ≫ π1 Y)) ≫ S0.map (ι1 Y) := by
    calc
      f'0App X ≫ S0.map φ = f'0App X ≫ S0.map (φ ≫ 𝟙 Y) := by rw [Category.comp_id]
      _ = f'0App X ≫ S0.map (φ ≫ (π1 Y ≫ ι1 Y + π2 Y ≫ ι2 Y + π3 Y ≫ ι3 Y)) := by
          rw [decomp_id]
      _ = π1 X ≫ (f0.app (X1_K X) ≫ S0.map (ι1 X ≫ φ ≫ π1 Y)) ≫ S0.map (ι1 Y) +
          π1 X ≫ (f0.app (X1_K X) ≫ S0.map (ι1 X ≫ φ ≫ π2 Y)) ≫ S0.map (ι2 Y) +
          π1 X ≫ f0.app (X1_K X) ≫ S0.map (ι1 X ≫ φ ≫ π3 Y) ≫ S0.map (ι3 Y) := by
          dsimp [f'0App]
          simp only [Preadditive.comp_add, S0.map_add, S0.map_comp, Category.assoc]
      _ = π1 X ≫ (f0.app (X1_K X) ≫ S0.map (ι1 X ≫ φ ≫ π1 Y)) ≫ S0.map (ι1 Y) := by
          rw [K0_f0_block12_K (ι1 X ≫ φ ≫ π2 Y), K0_block13_K (ι1 X ≫ φ ≫ π3 Y)]
          simp only [S0.map_zero, zero_comp, comp_zero, add_zero]
  rw [hL, hR]
  have hnat := f0.naturality (ι1 X ≫ φ ≫ π1 Y)
  dsimp at hnat
  rw [hnat]

def f'0 : 𝟭 K0 ⟶ S0 where
  app := f'0App
  naturality _ _ φ := f'0_naturality φ

lemma lemmaB {W : K0 ⥤ K0} (g : S0 ⟶ W)
    (hfg : ∀ X : K0, f0.app X ≫ g.app X = 0) :
    ∀ X : K0, f'0.app X ≫ g.app X = 0 := by
  intro X
  calc
    f'0.app X ≫ g.app X =
        π1 X ≫ f0.app (X1_K X) ≫ (S0.map (ι1 X) ≫ g.app X) := by
      dsimp [f'0, f'0App]
      simp only [Category.assoc]
    _ = π1 X ≫ (f0.app (X1_K X) ≫ g.app (X1_K X)) ≫ W.map (ι1 X) := by
      rw [g.naturality (ι1 X), Category.assoc]
    _ = 0 := by
      rw [hfg (X1_K X), zero_comp, comp_zero]

private def P1_dim (k : ℤ) : ℕ := if k = 0 then 1 else 0

private def P1_c : CochainComplex Obj ℤ := X1_c P1_dim

private def P2_c : CochainComplex Obj ℤ := X2_c P1_dim

private lemma P1_c_d (k : ℤ) : P1_c.d k (k + 1) = 0 := X1_c_d P1_dim k

private lemma P2_c_d (k : ℤ) : P2_c.d k (k + 1) = 0 := X2_c_d P1_dim k

private def i_c : P1_c ⟶ P2_c :=
  CochainComplex.ofHom
    (fun k => ((⟨0, (1 : Matrix (Fin (P1_dim k)) (Fin (P1_dim k)) (ZMod 2)), 0⟩ :
      Hom ⟨P1_dim k, 0⟩ ⟨0, P1_dim k⟩) : P1_c.X k ⟶ P2_c.X k))
    (fun k => by
      rw [P1_c_d k, P2_c_d k]
      erw [comp_zero, zero_comp])

private def P1_K : K0 := (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).obj P1_c
private def P2_K : K0 := (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).obj P2_c
private def i_K : P1_K ⟶ P2_K := (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map i_c

private lemma f'0_app_P2 : f'0.app P2_K = 0 := by
  have hpi : (π1 P2_K :
      (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).obj (X2_c P1_dim) ⟶
      X1_K P2_K) = 0 := K0_block21_zero _
  change π1 P2_K ≫ f0.app (X1_K P2_K) ≫ S0.map (ι1 P2_K) = 0
  rw [hpi, zero_comp]

private lemma f'0_app_P1 : f'0.app P1_K = f0.app P1_K := by
  symm
  have hi2 : ι2 P1_K = 0 := K0_block21_zero _
  have hi3 : ι3 P1_K ≫ f0.app P1_K = 0 := by
    change (ι3 P1_K :
      X3_K P1_K ⟶ (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).obj (X1_c P1_dim)) ≫
      f0.app ((HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).obj (X1_c P1_dim)) = 0
    exact K0_block31_f0_zero _
  calc
    f0.app P1_K = 𝟙 P1_K ≫ f0.app P1_K := (Category.id_comp _).symm
    _ = (π1 P1_K ≫ ι1 P1_K + π2 P1_K ≫ ι2 P1_K + π3 P1_K ≫ ι3 P1_K) ≫ f0.app P1_K := by
        rw [decomp_id]
    _ = π1 P1_K ≫ ι1 P1_K ≫ f0.app P1_K +
        π2 P1_K ≫ ι2 P1_K ≫ f0.app P1_K +
        π3 P1_K ≫ ι3 P1_K ≫ f0.app P1_K := by
        simp only [Preadditive.add_comp, Category.assoc]
    _ = π1 P1_K ≫ f0.app (X1_K P1_K) ≫ S0.map (ι1 P1_K) := by
        have hnat := f0.naturality (ι1 P1_K)
        dsimp at hnat
        rw [hnat, hi2, zero_comp, comp_zero, hi3, comp_zero, add_zero, add_zero]
    _ = f'0.app P1_K := rfl

private lemma injLeftMat_1_0_mul_00 (M : Matrix (Fin 1) (Fin 1) (ZMod 2)) :
    (injLeftMat 1 0 * M) 0 0 = M 0 0 := by
  simp [Matrix.mul_apply, injLeftMat]

private lemma injRightMat_0_1_mul_00 (M : Matrix (Fin 1) (Fin 1) (ZMod 2)) :
    (injRightMat 0 1 * M) 0 0 = M 0 0 := by
  simp [Matrix.mul_apply, injRightMat]

private lemma S_P1_d_neg1 : (S_cochain.obj P1_c).d (-1) 0 = 0 := by
  change (S_cochain.obj (X1_c P1_dim)).d (-1) (-1 + 1) = 0
  exact S_X1_d_zero P1_dim (-1)

private lemma zero_eq_one_false : (0 : ZMod 2) ≠ 1 := by decide

private lemma lemmaC_step1 (u1_0 : (⟨1, 0⟩ : Obj) ⟶ ⟨1, 0⟩)
    (hc1 : (u1_0 ≫ ((⟨0, injLeftMat 1 0, injRightMat 1 0⟩ : Hom ⟨1, 0⟩ ⟨0, 1⟩) :
        (⟨1, 0⟩ : Obj) ⟶ ⟨0, 1⟩)) =
      ((⟨0, injLeftMat 1 0, injRightMat 1 0⟩ : Hom ⟨1, 0⟩ ⟨0, 1⟩) :
        (⟨1, 0⟩ : Obj) ⟶ ⟨0, 1⟩)) :
    (u1_0 : Hom ⟨1, 0⟩ ⟨1, 0⟩).a 0 0 = 1 := by
  have hb := congrArg Hom.b hc1
  simp only [hom_comp_b] at hb
  have hbu1 : (u1_0 : Hom ⟨1, 0⟩ ⟨1, 0⟩).b = 0 := mat_eq_zero_left _
  rw [hbu1, Matrix.mul_zero, add_zero] at hb
  have hb00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) (ZMod 2) => M 0 0) hb
  rw [injLeftMat_1_0_mul_00] at hb00
  simpa [injLeftMat] using hb00

private lemma lemmaC_step2 (u2_0 : (⟨0, 1⟩ : Obj) ⟶ ⟨0, 1⟩)
    (hc2 : (u2_0 ≫ ((⟨0, injLeftMat 0 1, injRightMat 0 1⟩ : Hom ⟨0, 1⟩ ⟨0, 1⟩) :
        (⟨0, 1⟩ : Obj) ⟶ ⟨0, 1⟩)) = 0) :
    (u2_0 : Hom ⟨0, 1⟩ ⟨0, 1⟩).c 0 0 = 0 := by
  have hc := congrArg Hom.c hc2
  simp only [hom_comp_c, hom_zero_c] at hc
  have hc00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) (ZMod 2) => M 0 0) hc
  simp only [Matrix.zero_apply, injRightMat_0_1_mul_00] at hc00
  exact hc00

private lemma lemmaC_step3 (u1_0 : (⟨1, 0⟩ : Obj) ⟶ ⟨1, 0⟩) (u2_0 : (⟨0, 1⟩ : Obj) ⟶ ⟨0, 1⟩)
    (hc3 : (((⟨0, (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)), 0⟩ : Hom ⟨1, 0⟩ ⟨0, 1⟩) :
        (⟨1, 0⟩ : Obj) ⟶ ⟨0, 1⟩) ≫ u2_0) =
      u1_0 ≫ ((⟨0, (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)), 0⟩ : Hom ⟨1, 0⟩ ⟨0, 1⟩) :
        (⟨1, 0⟩ : Obj) ⟶ ⟨0, 1⟩)) :
    (u2_0 : Hom ⟨0, 1⟩ ⟨0, 1⟩).c 0 0 = (u1_0 : Hom ⟨1, 0⟩ ⟨1, 0⟩).a 0 0 := by
  have hb := congrArg Hom.b hc3
  simp only [hom_comp_b, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero,
    Matrix.mul_one, Matrix.one_mul] at hb
  exact congrArg (fun M : Matrix (Fin 1) (Fin 1) (ZMod 2) => M 0 0) hb

lemma lemmaC : ¬ ∃ u : 𝟭 K0 ⟶ 𝟭 K0, ∀ X : K0, u.app X ≫ f0.app X = f'0.app X := by
  rintro ⟨u, hu⟩
  obtain ⟨u1, hu1⟩ := (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map_surjective (u.app P1_K)
  obtain ⟨u2, hu2⟩ := (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map_surjective (u.app P2_K)
  have heq1 : (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map (u1 ≫ f_cochain.app P1_c) =
      (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map (f_cochain.app P1_c) := by
    rw [Functor.map_comp, hu1]
    change u.app P1_K ≫ f0.app P1_K = f0.app P1_K
    rw [hu P1_K, f'0_app_P1]
  have heq2 : (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map (u2 ≫ f_cochain.app P2_c) =
      (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map 0 := by
    rw [Functor.map_comp, hu2, Functor.map_zero]
    change u.app P2_K ≫ f0.app P2_K = 0
    rw [hu P2_K, f'0_app_P2]
  have heq3 : (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map (i_c ≫ u2) =
      (HomotopyCategory.quotient Obj (ComplexShape.up ℤ)).map (u1 ≫ i_c) := by
    rw [Functor.map_comp, Functor.map_comp, hu1, hu2]
    change i_K ≫ u.app P2_K = u.app P1_K ≫ i_K
    exact u.naturality i_K
  obtain ⟨h1⟩ := Nonempty.intro (HomotopyCategory.homotopyOfEq _ _ heq1)
  obtain ⟨h2⟩ := Nonempty.intro (HomotopyCategory.homotopyOfEq _ _ heq2)
  obtain ⟨h3⟩ := Nonempty.intro (HomotopyCategory.homotopyOfEq _ _ heq3)
  let u1_0 : Hom ⟨1, 0⟩ ⟨1, 0⟩ := u1.f 0
  let u2_0 : Hom ⟨0, 1⟩ ⟨0, 1⟩ := u2.f 0
  have hP1d0 : P1_c.d 0 1 = 0 := P1_c_d 0
  have hP2d0 : P2_c.d (-1) 0 = 0 := P2_c_d (-1)
  have hP2d01 : P2_c.d 0 1 = 0 := P2_c_d 0
  have hc1 := h1.comm 0
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)] at hc1
  rw [hP1d0, S_P1_d_neg1, zero_comp, comp_zero, add_zero, zero_add] at hc1
  simp only [HomologicalComplex.comp_f] at hc1
  have hb1 : u1_0.a 0 0 = 1 := lemmaC_step1 u1_0 (by exact hc1)
  have hc2 := h2.comm 0
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)] at hc2
  have hh2_zero : h2.hom 0 (-1) = 0 := by
    apply Hom.ext <;>
      dsimp [P2_c, X2_c, S_cochain, S_cochain_obj, SObj, P1_dim] <;>
      first | exact mat_eq_zero_right _ | exact mat_eq_zero_left _
  rw [hP2d01, hh2_zero, zero_comp, zero_comp, add_zero, zero_add] at hc2
  simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] at hc2
  have hc2_0 : u2_0.c 0 0 = 0 := lemmaC_step2 u2_0 (by exact hc2)
  have hc3 := h3.comm 0
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)] at hc3
  rw [hP1d0, hP2d0, zero_comp, comp_zero, add_zero, zero_add] at hc3
  simp only [HomologicalComplex.comp_f] at hc3
  have hiu : u2_0.c 0 0 = u1_0.a 0 0 := lemmaC_step3 u1_0 u2_0 (by exact hc3)
  rw [hc2_0, hb1] at hiu
  exact zero_eq_one_false hiu

end FPrimeAndLemmas

section UniverseLiftAndDisproof

universe v u

/-- Universe-lifted copy of `K0` in `Type u` with morphisms in `Type v`. -/
structure TCat : Type u where
  val : ULift.{u, 0} K0

theorem not_main :
    ¬ (∀ (T : Type u) [Category.{v} T] [HasShift T ℤ] [Preadditive T]
      [∀ n : ℤ, (shiftFunctor T n).Additive]
      [HasZeroObject T] [Pretriangulated T] [IsTriangulated T],
      ∃ (_ : HasShift (OMA.S_mo_258131.TriangulatedEndofunctor T) ℤ)
        (_ : Preadditive (OMA.S_mo_258131.TriangulatedEndofunctor T))
        (_ : HasZeroObject (OMA.S_mo_258131.TriangulatedEndofunctor T))
        (_ : ∀ n : ℤ, (shiftFunctor (C := OMA.S_mo_258131.TriangulatedEndofunctor T) n).Additive)
        (_ : Pretriangulated (OMA.S_mo_258131.TriangulatedEndofunctor T)),
        IsTriangulated (OMA.S_mo_258131.TriangulatedEndofunctor T)) := by
  intro h
  let instCat : Category.{v} TCat.{u} :=
    { Hom := fun X Y => ULift.{v, 0} (X.val.down ⟶ Y.val.down)
      id := fun X => ULift.up (𝟙 X.val.down)
      comp := fun f g => ULift.up (f.down ≫ g.down)
      id_comp := fun f => ULift.ext _ _ (Category.id_comp f.down)
      comp_id := fun f => ULift.ext _ _ (Category.comp_id f.down)
      assoc := fun f g h => ULift.ext _ _ (Category.assoc f.down g.down h.down) }
  let down : TCat.{u} ⥤ K0 :=
    { obj := fun X => X.val.down
      map := fun f => f.down }
  let up : K0 ⥤ TCat.{u} :=
    { obj := fun X => ⟨ULift.up X⟩
      map := fun f => ULift.up f }
  have instDownFull : down.Full :=
    { map_surjective := fun f => ⟨ULift.up f, rfl⟩ }
  have instDownFaithful : down.Faithful :=
    { map_injective := fun h => ULift.ext _ _ h }
  let instPreadd : Preadditive TCat.{u} :=
    { homGroup := fun _ _ =>
        { add := fun f g => ULift.up (f.down + g.down)
          zero := ULift.up 0
          neg := fun f => ULift.up (-f.down)
          sub := fun f g => ULift.up (f.down - g.down)
          nsmul := fun n f => ULift.up (n • f.down)
          zsmul := fun n f => ULift.up (n • f.down)
          add_assoc := fun _ _ _ => ULift.ext _ _ (add_assoc _ _ _)
          zero_add := fun _ => ULift.ext _ _ (zero_add _)
          add_zero := fun _ => ULift.ext _ _ (add_zero _)
          nsmul_zero := fun _ => ULift.ext _ _ (zero_nsmul _)
          nsmul_succ := fun _ _ => ULift.ext _ _ (succ_nsmul _ _)
          zsmul_zero' := fun _ => ULift.ext _ _ (zero_zsmul _)
          zsmul_succ' := fun _ _ => ULift.ext _ _ (SubNegMonoid.zsmul_succ' _ _)
          zsmul_neg' := fun _ _ => ULift.ext _ _ (SubNegMonoid.zsmul_neg' _ _)
          neg_add_cancel := fun _ => ULift.ext _ _ (neg_add_cancel _)
          add_comm := fun _ _ => ULift.ext _ _ (add_comm _ _)
          sub_eq_add_neg := fun _ _ => ULift.ext _ _ (sub_eq_add_neg _ _) }
      add_comp := fun _ _ _ f g h => ULift.ext _ _ (Preadditive.add_comp _ _ _ f.down g.down h.down)
      comp_add := fun _ _ _ f g h => ULift.ext _ _ (Preadditive.comp_add _ _ _ f.down g.down h.down) }
  have instDownAdd : down.Additive := { map_add := by intros; rfl }
  have instUpAdd : up.Additive := { map_add := by intros; rfl }
  let zeroK0 : K0 := (Limits.HasZeroObject.zero (C := K0)).choose
  have hzeroK0 : Limits.IsZero zeroK0 := (Limits.HasZeroObject.zero (C := K0)).choose_spec
  let zeroT : TCat.{u} := ⟨ULift.up zeroK0⟩
  have hzeroT : Limits.IsZero zeroT :=
    { unique_to := fun Y => ⟨{
        default := ULift.up (hzeroK0.to_ Y.val.down)
        uniq := fun _ => ULift.ext _ _ (hzeroK0.eq_of_src _ _)
      }⟩
      unique_from := fun Y => ⟨{
        default := ULift.up (hzeroK0.from_ Y.val.down)
        uniq := fun _ => ULift.ext _ _ (hzeroK0.eq_of_tgt _ _)
      }⟩ }
  have instZero : HasZeroObject TCat.{u} := ⟨⟨zeroT, hzeroT⟩⟩
  let core : ShiftMkCore TCat.{u} ℤ :=
    { F := fun n => down ⋙ shiftFunctor K0 n ⋙ up
      zero :=
        { hom :=
            { app := fun X => ULift.up ((shiftFunctorZero K0 ℤ).hom.app X.val.down)
              naturality := fun _ _ f => ULift.ext _ _ ((shiftFunctorZero K0 ℤ).hom.naturality f.down) }
          inv :=
            { app := fun X => ULift.up ((shiftFunctorZero K0 ℤ).inv.app X.val.down)
              naturality := fun _ _ f => ULift.ext _ _ ((shiftFunctorZero K0 ℤ).inv.naturality f.down) }
          hom_inv_id := by
            ext X
            exact ULift.ext _ _ ((shiftFunctorZero K0 ℤ).hom_inv_id_app X.val.down)
          inv_hom_id := by
            ext X
            exact ULift.ext _ _ ((shiftFunctorZero K0 ℤ).inv_hom_id_app X.val.down) }
      add := fun n m =>
        { hom :=
            { app := fun X => ULift.up ((shiftFunctorAdd K0 n m).hom.app X.val.down)
              naturality := fun _ _ f => ULift.ext _ _ ((shiftFunctorAdd K0 n m).hom.naturality f.down) }
          inv :=
            { app := fun X => ULift.up ((shiftFunctorAdd K0 n m).inv.app X.val.down)
              naturality := fun _ _ f => ULift.ext _ _ ((shiftFunctorAdd K0 n m).inv.naturality f.down) }
          hom_inv_id := by
            ext X
            exact ULift.ext _ _ ((shiftFunctorAdd K0 n m).hom_inv_id_app X.val.down)
          inv_hom_id := by
            ext X
            exact ULift.ext _ _ ((shiftFunctorAdd K0 n m).inv_hom_id_app X.val.down) }
      assoc_hom_app := fun m1 m2 m3 X => by
        apply down.map_injective
        have h0 := shiftFunctorAdd_assoc_hom_app m1 m2 m3 X.val.down
        dsimp [shiftFunctorAdd', eqToIso] at h0
        rw [eqToHom_app, Category.assoc] at h0
        simp only [CategoryTheory.Functor.map_comp, eqToHom_map]
        exact h0
      zero_add_hom_app := fun n X => by
        apply down.map_injective
        simp only [CategoryTheory.Functor.map_comp, eqToHom_map]
        exact shiftFunctorAdd_zero_add_hom_app n X.val.down
      add_zero_hom_app := fun n X => by
        apply down.map_injective
        simp only [CategoryTheory.Functor.map_comp, eqToHom_map]
        exact shiftFunctorAdd_add_zero_hom_app n X.val.down }
  let instShift : HasShift TCat.{u} ℤ := hasShiftMk TCat.{u} ℤ core
  have instShiftAdd : ∀ n : ℤ, (shiftFunctor TCat.{u} n).Additive := fun n => by
    change (down ⋙ shiftFunctor K0 n ⋙ up).Additive
    infer_instance
  let instDownComm : down.CommShift ℤ :=
    { commShiftIso := fun _ => Iso.refl _
      commShiftIso_zero := by
        ext X
        simp only [Iso.refl_hom, NatTrans.id_app, CategoryTheory.Functor.CommShift.isoZero_hom_app]
        erw [(shiftFunctorZero K0 ℤ).hom_inv_id_app X.val.down]
        rfl
      commShiftIso_add := fun a b => by
        ext X
        simp only [Iso.refl_hom, NatTrans.id_app, CategoryTheory.Functor.CommShift.isoAdd_hom_app]
        erw [Category.id_comp, CategoryTheory.Functor.map_id, Category.id_comp,
          (shiftFunctorAdd K0 a b).hom_inv_id_app X.val.down]
        rfl }
  let instUpComm : up.CommShift ℤ :=
    { commShiftIso := fun _ => Iso.refl _
      commShiftIso_zero := by
        ext X
        apply down.map_injective
        simp only [Iso.refl_hom, NatTrans.id_app, CategoryTheory.Functor.CommShift.isoZero_hom_app,
          CategoryTheory.Functor.map_comp]
        erw [(shiftFunctorZero K0 ℤ).hom_inv_id_app X]
        rfl
      commShiftIso_add := fun a b => by
        ext X
        apply down.map_injective
        simp only [Iso.refl_hom, NatTrans.id_app, CategoryTheory.Functor.CommShift.isoAdd_hom_app,
          CategoryTheory.Functor.map_comp]
        have hmid : (shiftFunctor TCat.{u} b).map (𝟙 ((shiftFunctor K0 a ⋙ up).obj X)) = 𝟙 _ :=
          CategoryTheory.Functor.map_id _ _
        rw [hmid]
        change 𝟙 ((shiftFunctor K0 (a + b)).obj X) =
          (shiftFunctorAdd K0 a b).hom.app X ≫ 𝟙 _ ≫ 𝟙 _ ≫ (shiftFunctorAdd K0 a b).inv.app X
        simp only [Category.id_comp, Iso.hom_inv_id_app] }
  have hdownIso (W : TCat.{u}) : (CategoryTheory.Functor.commShiftIso down (1 : ℤ)).hom.app W = 𝟙 _ := rfl
  have hupIso (W : K0) : (CategoryTheory.Functor.commShiftIso up (1 : ℤ)).hom.app W = 𝟙 _ := rfl
  let instPretri : Pretriangulated TCat.{u} :=
    { distinguishedTriangles := down.mapTriangle.obj ⁻¹' (distTriang K0)
      isomorphic_distinguished := fun _ hT1 _ e =>
        isomorphic_distinguished _ hT1 _ (down.mapTriangle.mapIso e)
      contractible_distinguished := fun X =>
        isomorphic_distinguished _ (contractible_distinguished (down.obj X)) _
          (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) down.mapZeroObject
            (by erw [Category.comp_id])
            (by
              change down.map (0 : X ⟶ _) ≫ down.mapZeroObject.hom = 𝟙 _ ≫ 0
              erw [down.map_zero, Limits.zero_comp, Limits.comp_zero])
            (by
              change (down.map (0 : _ ⟶ X⟦(1 : ℤ)⟧) ≫
                (CategoryTheory.Functor.commShiftIso down (1 : ℤ)).hom.app X) ≫
                (shiftFunctor K0 1).map (𝟙 _) = down.mapZeroObject.hom ≫ 0
              erw [down.map_zero, Limits.zero_comp, Limits.zero_comp, Limits.comp_zero]))
      distinguished_cocone_triangle := fun {X Y} f => by
        obtain ⟨Z', g', h', mem⟩ := distinguished_cocone_triangle (down.map f)
        refine ⟨up.obj Z', up.map g', up.map h', ?_⟩
        exact isomorphic_distinguished _ mem _
          (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
            (by erw [Category.comp_id, Category.id_comp]; rfl)
            (by erw [Category.comp_id, Category.id_comp]; rfl)
            (by
              change (down.map (up.map h') ≫
                (CategoryTheory.Functor.commShiftIso down (1 : ℤ)).hom.app X) ≫
                (shiftFunctor K0 1).map (𝟙 _) = 𝟙 _ ≫ h'
              rw [hdownIso]
              erw [Category.comp_id, CategoryTheory.Functor.map_id,
                Category.comp_id, Category.id_comp]))
      rotate_distinguished_triangle := fun T =>
        (rotate_distinguished_triangle (down.mapTriangle.obj T)).trans
          (distinguished_iff_of_iso (down.mapTriangleRotateIso.app T))
      complete_distinguished_triangle_morphism := fun T1 T2 hT1 hT2 a b comm => by
        obtain ⟨c, ⟨hc1, hc2⟩⟩ := complete_distinguished_triangle_morphism
          (down.mapTriangle.obj T1) (down.mapTriangle.obj T2)
          hT1 hT2 (down.map a) (down.map b)
          (by dsimp [CategoryTheory.Functor.mapTriangle]; exact down.congr_map comm)
        refine ⟨up.map c, ⟨ULift.ext _ _ (by dsimp [CategoryTheory.Functor.mapTriangle] at hc1; exact hc1), ?_⟩⟩
        apply down.map_injective
        have hc2' : (down.map T1.mor₃ ≫ (CategoryTheory.Functor.commShiftIso down (1 : ℤ)).hom.app T1.obj₁) ≫
            (shiftFunctor K0 1).map (down.map a) =
            c ≫ (down.map T2.mor₃ ≫ (CategoryTheory.Functor.commShiftIso down (1 : ℤ)).hom.app T2.obj₁) := hc2
        rw [hdownIso, hdownIso] at hc2'
        erw [Category.comp_id, Category.comp_id] at hc2'
        exact hc2' }
  have instDownTri : down.IsTriangulated := { map_distinguished := fun _ hT => hT }
  have instUpTri : up.IsTriangulated :=
    { map_distinguished := fun T hT =>
        isomorphic_distinguished _ hT _
          (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
            (by erw [Category.comp_id, Category.id_comp]; rfl)
            (by erw [Category.comp_id, Category.id_comp]; rfl)
            (by
              change (down.map (up.map T.mor₃ ≫
                (CategoryTheory.Functor.commShiftIso up (1 : ℤ)).hom.app T.obj₁) ≫
                (CategoryTheory.Functor.commShiftIso down (1 : ℤ)).hom.app _) ≫
                (shiftFunctor K0 1).map (𝟙 _) = 𝟙 _ ≫ T.mor₃
              rw [hdownIso]
              erw [Category.comp_id]
              rw [down.map_comp, hupIso]
              erw [Category.comp_id, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp])) }
  have instTri : IsTriangulated TCat.{u} :=
    IsTriangulated.of_fully_faithful_triangulated_functor down
  rcases h TCat.{u} with ⟨hS, hP, hZ, hSA, hPT, hT⟩
  let _ := hS
  let _ := hP
  have _ := hZ
  have _ := hSA
  let _ := hPT
  have _ := hT
  let S_T : TCat.{u} ⥤ TCat.{u} := down ⋙ S0 ⋙ up
  let idTE : OMA.S_mo_258131.TriangulatedEndofunctor TCat.{u} :=
    ⟨𝟭 TCat.{u}, inferInstance, inferInstance⟩
  let S_TE : OMA.S_mo_258131.TriangulatedEndofunctor TCat.{u} :=
    ⟨S_T, inferInstance, inferInstance⟩
  let f_T : idTE ⟶ S_TE :=
    { app := fun X => ULift.up (f0.app X.val.down)
      naturality := fun _ _ φ => ULift.ext _ _ (f0.naturality φ.down) }
  let f'_T : idTE ⟶ S_TE :=
    { app := fun X => ULift.up (f'0.app X.val.down)
      naturality := fun _ _ φ => ULift.ext _ _ (f'0.naturality φ.down) }
  let zeroEndo : TCat.{u} ⥤ TCat.{u} :=
    { obj := fun _ => zeroT
      map := fun _ => 𝟙 zeroT }
  let instZeroComm : zeroEndo.CommShift ℤ :=
    { commShiftIso := fun a =>
        { hom :=
            { app := fun _ => (hzeroT.iso ((shiftFunctor TCat.{u} a).map_isZero hzeroT)).hom
              naturality := fun _ _ _ => hzeroT.eq_of_src _ _ }
          inv :=
            { app := fun _ => (hzeroT.iso ((shiftFunctor TCat.{u} a).map_isZero hzeroT)).inv
              naturality := fun _ _ _ => hzeroT.eq_of_tgt _ _ }
          hom_inv_id := by
            ext X
            exact hzeroT.eq_of_src _ _
          inv_hom_id := by
            ext X
            exact ((shiftFunctor TCat.{u} a).map_isZero hzeroT).eq_of_src _ _ }
      commShiftIso_zero := by
        ext X
        exact hzeroT.eq_of_src _ _
      commShiftIso_add := fun a b => by
        ext X
        exact hzeroT.eq_of_src _ _ }
  have instZeroTri : zeroEndo.IsTriangulated :=
    { map_distinguished := fun T _ =>
        isomorphic_distinguished _ (contractible_distinguished zeroT) _
          (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
            (hzeroT.iso (Limits.isZero_zero TCat.{u}))
            (hzeroT.eq_of_src _ _) (hzeroT.eq_of_src _ _) (hzeroT.eq_of_src _ _)) }
  let zeroTE : OMA.S_mo_258131.TriangulatedEndofunctor TCat.{u} :=
    ⟨zeroEndo, instZeroComm, instZeroTri⟩
  have hZeroApp : ∀ {F G : OMA.S_mo_258131.TriangulatedEndofunctor TCat.{u}}
      (α : F ⟶ G), α = 0 → ∀ X : TCat.{u}, α.app X = 0 := by
    intro F G α hα X
    have hfact : α = (0 : F ⟶ zeroTE) ≫ (0 : zeroTE ⟶ G) := by
      rw [hα, Limits.zero_comp]
    have hcomp : α.app X = (0 : F ⟶ zeroTE).app X ≫ (0 : zeroTE ⟶ G).app X :=
      congrArg (fun (β : F.toFunctor ⟶ G.toFunctor) => β.app X) hfact
    have h1 : (0 : F ⟶ zeroTE).app X = 0 := hzeroT.eq_of_tgt _ 0
    rw [hcomp, h1, Limits.zero_comp]
  have hAppZero : ∀ {F G : OMA.S_mo_258131.TriangulatedEndofunctor TCat.{u}}
      (α : F ⟶ G), (∀ X : TCat.{u}, α.app X = 0) → α = 0 := by
    intro F G α hα
    have hfact : α = (0 : F ⟶ zeroTE) ≫ (0 : zeroTE ⟶ G) := by
      apply NatTrans.ext
      funext X
      rw [hα X]
      have h1 : (0 : F ⟶ zeroTE).app X = 0 := hzeroT.eq_of_tgt _ 0
      change 0 = (0 : F ⟶ zeroTE).app X ≫ (0 : zeroTE ⟶ G).app X
      rw [h1, Limits.zero_comp]
    rw [hfact, Limits.zero_comp]
  obtain ⟨Z, g, hmor, htri⟩ := Pretriangulated.distinguished_cocone_triangle f_T
  have hfg : f_T ≫ g = 0 := Pretriangulated.comp_distTriang_mor_zero₁₂ _ htri
  let G0 : K0 ⥤ K0 := up ⋙ Z.toFunctor ⋙ down
  let g0 : S0 ⟶ G0 :=
    { app := fun X => down.map (g.app (up.obj X))
      naturality := fun _ _ φ => congrArg ULift.down (g.naturality (up.map φ)) }
  have hfg0 : ∀ X : K0, f0.app X ≫ g0.app X = 0 := fun X =>
    congrArg ULift.down (hZeroApp (f_T ≫ g) hfg (up.obj X))
  have hf'g0 : ∀ X : K0, f'0.app X ≫ g0.app X = 0 := lemmaB g0 hfg0
  have hf'g : f'_T ≫ g = 0 := by
    apply hAppZero
    intro X
    apply down.map_injective
    exact hf'g0 X.val.down
  obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₂ _ htri f'_T hf'g
  let u0 : 𝟭 K0 ⟶ 𝟭 K0 :=
    { app := fun X => down.map (u.app (up.obj X))
      naturality := fun _ _ φ => congrArg ULift.down (u.naturality (up.map φ)) }
  refine lemmaC ⟨u0, fun X => ?_⟩
  have h1 := congrArg (fun (β : idTE.toFunctor ⟶ S_TE.toFunctor) =>
    down.map (β.app (up.obj X))) hu
  exact h1.symm

end UniverseLiftAndDisproof

end MO258131Disproof

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258131.main) :=
  MO258131Disproof.not_main
