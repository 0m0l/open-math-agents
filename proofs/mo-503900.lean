import OMAStatements.S_mo_503900
import Mathlib
-- Credit: @pankajarm

namespace OMA.X503

open OMA.S_mo_503900

variable {R : Type} [CommRing R] {Ob : Type} {Hom : Ob → Ob → ℤ → Type}
  [∀ X Y k, AddCommGroup (Hom X Y k)] [∀ X Y k, Module R (Hom X Y k)]
  (A : AInfCat R Ob Hom)

theorem S1' {X Y : Ob} {k m l : ℤ} (hm : m = k + 1) (hl : l = m + 1) (x : Hom X Y k) :
    A.μ₁ hl (A.μ₁ hm x) = 0 := by
  subst hm
  exact A.stasheff₁ (by omega) x

theorem S2' {X Y Z : Ob} {k₂ k₁ m l n₁ n₂ : ℤ} (hm : m = k₂ + k₁) (hl : l = m + 1)
    (x₂ : Hom Y Z k₂) (x₁ : Hom X Y k₁) (hn₁ : n₁ = k₁ + 1) (h2 : l = k₂ + n₁)
    (hn₂ : n₂ = k₂ + 1) (h3 : l = n₂ + k₁) :
    A.μ₁ hl (A.μ₂ hm x₂ x₁) + A.μ₂ h2 x₂ (A.μ₁ hn₁ x₁) +
      sgn R (k₁ - 1) • A.μ₂ h3 (A.μ₁ hn₂ x₂) x₁ = 0 := by
  subst hm hn₁ hn₂
  exact A.stasheff₂ (by omega) x₂ x₁

theorem μ₂_zero_left {X Y Z : Ob} {k₂ k₁ l : ℤ} (h : l = k₂ + k₁) (b : Hom X Y k₁) :
    A.μ₂ (Z := Z) h 0 b = 0 := by
  have := A.μ₂_smul_left (Z := Z) h 0 0 b
  rwa [zero_smul, zero_smul] at this

theorem μ₂_zero_right {X Y Z : Ob} {k₂ k₁ l : ℤ} (h : l = k₂ + k₁) (a : Hom Y Z k₂) :
    A.μ₂ (X := X) h a 0 = 0 := by
  have := A.μ₂_smul_right (X := X) h 0 a 0
  rwa [zero_smul, zero_smul] at this

theorem μ₁_zero {X Y : Ob} {k l : ℤ} (h : l = k + 1) : A.μ₁ (X := X) (Y := Y) h 0 = 0 := by
  have := A.μ₁_smul (X := X) (Y := Y) h 0 0
  rwa [zero_smul, zero_smul] at this

theorem part1_i (T : TriangleData A) (X : Ob) (k : ℤ) (c : ConeObj T X k) :
    coneDiff T (by omega : k + 2 = (k + 1) + 1) (coneDiff T rfl c) = (0, 0) := by
  obtain ⟨c1, c2⟩ := c
  simp only [coneDiff]
  refine Prod.ext ?_ ?_
  · exact S1' A _ _ c1
  · simp only
    rw [A.μ₁_add, S1' A _ _ c2, zero_add]
    have key := S2' A (X := X) (by omega : k + 1 = 0 + (k + 1)) (by omega : k + 2 = (k + 1) + 1)
      T.c₁ c1 (n₁ := k + 1 + 1) rfl (by omega) (n₂ := 0 + 1) rfl (by omega)
    rw [T.μ₁_c₁, μ₂_zero_left, smul_zero, add_zero] at key
    exact key


theorem S3' {W X Y Z : Ob} {k₃ k₂ k₁ m l n₁ n₂ n₃ p₁ p₂ : ℤ} (hm : m = k₃ + k₂ + k₁ - 1)
    (hl : l = m + 1) (x₃ : Hom Y Z k₃) (x₂ : Hom X Y k₂) (x₁ : Hom W X k₁)
    (hn₁ : n₁ = k₁ + 1) (h2 : l = k₃ + k₂ + n₁ - 1)
    (hn₂ : n₂ = k₂ + 1) (h3 : l = k₃ + n₂ + k₁ - 1)
    (hn₃ : n₃ = k₃ + 1) (h4 : l = n₃ + k₂ + k₁ - 1)
    (hp₁ : p₁ = k₂ + k₁) (h5 : l = k₃ + p₁)
    (hp₂ : p₂ = k₃ + k₂) (h6 : l = p₂ + k₁) :
    A.μ₁ hl (A.μ₃ hm x₃ x₂ x₁) + A.μ₃ h2 x₃ x₂ (A.μ₁ hn₁ x₁) +
      sgn R (k₁ - 1) • A.μ₃ h3 x₃ (A.μ₁ hn₂ x₂) x₁ +
      sgn R ((k₁ - 1) + (k₂ - 1)) • A.μ₃ h4 (A.μ₁ hn₃ x₃) x₂ x₁ +
      A.μ₂ h5 x₃ (A.μ₂ hp₁ x₂ x₁) +
      sgn R (k₁ - 1) • A.μ₂ h6 (A.μ₂ hp₂ x₃ x₂) x₁ = 0 := by
  subst hm hn₁ hn₂ hn₃ hp₁ hp₂
  exact A.stasheff₃ (by omega) x₃ x₂ x₁

theorem μ₃_zero₁ {W X Y Z : Ob} {k₃ k₂ k₁ l : ℤ} (h : l = k₃ + k₂ + k₁ - 1)
    (b : Hom X Y k₂) (c : Hom W X k₁) : A.μ₃ (Z := Z) h 0 b c = 0 := by
  have := A.μ₃_smul₁ (Z := Z) h 0 0 b c
  rwa [zero_smul, zero_smul] at this

theorem μ₃_zero₂ {W X Y Z : Ob} {k₃ k₂ k₁ l : ℤ} (h : l = k₃ + k₂ + k₁ - 1)
    (a : Hom Y Z k₃) (c : Hom W X k₁) : A.μ₃ (X := X) h a 0 c = 0 := by
  have := A.μ₃_smul₂ (X := X) h 0 a 0 c
  rwa [zero_smul, zero_smul] at this

theorem μ₃_zero₃ {W X Y Z : Ob} {k₃ k₂ k₁ l : ℤ} (h : l = k₃ + k₂ + k₁ - 1)
    (a : Hom Y Z k₃) (b : Hom X Y k₂) : A.μ₃ (W := W) h a b 0 = 0 := by
  have := A.μ₃_smul₃ (W := W) h 0 a b 0
  rwa [zero_smul, zero_smul] at this

theorem part1_ii (T : TriangleData A) (X : Ob) (k : ℤ) (c : ConeObj T X k) :
    A.μ₁ rfl (coneMap T c) + coneMap T (coneDiff T rfl c) = 0 := by
  obtain ⟨c1, c2⟩ := c
  simp only [coneMap, coneDiff]
  rw [A.μ₁_add, A.μ₁_add, A.μ₂_add_right]
  have e1 := S2' A (X := X) (by omega : k = 0 + k) (rfl : k + 1 = k + 1) T.c₂ c2 (n₁ := k + 1) rfl
    (by omega) (n₂ := 0 + 1) rfl (by omega)
  rw [T.μ₁_c₂, μ₂_zero_left, smul_zero, add_zero] at e1
  have e2 := S2' A (X := X) (by omega : k = -1 + (k + 1)) (rfl : k + 1 = k + 1) T.h₁ c1
    (n₁ := k + 1 + 1) rfl (by omega) (n₂ := 0) (by omega) (by omega)
  have e3 := S3' A (W := X) (by omega : k = 0 + 0 + (k + 1) - 1) (rfl : k + 1 = k + 1) T.c₂ T.c₁ c1
    (n₁ := k + 1 + 1) rfl (by omega) (n₂ := 0 + 1) rfl (by omega) (n₃ := 0 + 1) rfl (by omega)
    (p₁ := k + 1) (by omega) (by omega) (p₂ := 0) (by omega) (by omega)
  rw [T.μ₁_c₁, T.μ₁_c₂, μ₃_zero₂, μ₃_zero₁, smul_zero, smul_zero, add_zero, add_zero] at e3
  have e4 : A.μ₂ (by omega : k + 1 = 0 + (k + 1))
      (A.μ₁ (by omega : (0 : ℤ) = (-1) + 1) T.h₁ + A.μ₂ (by omega : (0 : ℤ) = 0 + 0) T.c₂ T.c₁) c1
      = 0 := by
    rw [T.dh₁, μ₂_zero_left]
  rw [A.μ₂_add_left] at e4
  linear_combination (norm := module) e1 + e2 + e3 - sgn R (k + 1 - 1) • e4


theorem part1_iii (T : TriangleData A) (X : Ob) (k : ℤ) (a₂ : Hom X T.Y₂ k) :
    (coneDiff T rfl (coneInv T a₂)).1 + (coneInv T (A.μ₁ rfl a₂)).1 = 0 ∧
    (coneDiff T rfl (coneInv T a₂)).2 + (coneInv T (A.μ₁ rfl a₂)).2 = 0 := by
  simp only [coneInv, coneDiff]
  constructor
  · have e1 := S2' A (X := X) (by omega : k + 1 = 1 + k) (rfl : k + 1 + 1 = k + 1 + 1) T.c₃ a₂
      (n₁ := k + 1) rfl (by omega) (n₂ := 1 + 1) rfl (by omega)
    rw [T.μ₁_c₃, μ₂_zero_left, smul_zero, add_zero] at e1
    exact e1
  · rw [A.μ₁_add]
    have e1 := S2' A (X := X) (by omega : k = 0 + k) (rfl : k + 1 = k + 1) T.h₂ a₂
      (n₁ := k + 1) rfl (by omega) (n₂ := 1) (by omega) (by omega)
    have e3 := S3' A (W := X) (by omega : k = 0 + 1 + k - 1) (rfl : k + 1 = k + 1) T.c₁ T.c₃ a₂
      (n₁ := k + 1) rfl (by omega) (n₂ := 1 + 1) rfl (by omega) (n₃ := 0 + 1) rfl (by omega)
      (p₁ := k + 1) (by omega) (by omega) (p₂ := 1) (by omega) (by omega)
    rw [T.μ₁_c₁, T.μ₁_c₃, μ₃_zero₂, μ₃_zero₁, smul_zero, smul_zero, add_zero, add_zero] at e3
    have e4 : A.μ₂ (by omega : k + 1 = 1 + k)
        (A.μ₁ (by omega : (1 : ℤ) = 0 + 1) T.h₂ + A.μ₂ (by omega : (1 : ℤ) = 0 + 1) T.c₁ T.c₃) a₂
        = 0 := by
      rw [T.dh₂, μ₂_zero_left]
    rw [A.μ₂_add_left] at e4
    linear_combination (norm := module) e1 + e3 - sgn R (k - 1) • e4

theorem massey0_cocycle (T : TriangleData A) : A.μ₁ rfl (massey0 T) = 0 := by
  simp only [massey0]
  rw [A.μ₁_add, A.μ₁_add]
  have e1 := S2' A (by omega : (0 : ℤ) = 1 + (-1)) (rfl : (0 : ℤ) + 1 = 0 + 1) T.c₃ T.h₁
    (n₁ := 0) (by omega) (by omega) (n₂ := 1 + 1) rfl (by omega)
  rw [T.μ₁_c₃, μ₂_zero_left, smul_zero, add_zero] at e1
  have e2 := S2' A (by omega : (0 : ℤ) = 0 + 0) (rfl : (0 : ℤ) + 1 = 0 + 1) T.h₃ T.c₁
    (n₁ := 0 + 1) rfl (by omega) (n₂ := 1) (by omega) (by omega)
  rw [T.μ₁_c₁, μ₂_zero_right, add_zero] at e2
  have e3 := S3' A (by omega : (0 : ℤ) = 1 + 0 + 0 - 1) (rfl : (0 : ℤ) + 1 = 0 + 1) T.c₃ T.c₂ T.c₁
    (n₁ := 0 + 1) rfl (by omega) (n₂ := 0 + 1) rfl (by omega) (n₃ := 1 + 1) rfl (by omega)
    (p₁ := 0) (by omega) (by omega) (p₂ := 1) (by omega) (by omega)
  rw [T.μ₁_c₁, T.μ₁_c₂, T.μ₁_c₃, μ₃_zero₃, μ₃_zero₂, μ₃_zero₁, smul_zero, smul_zero,
    add_zero, add_zero, add_zero] at e3
  have e4 : A.μ₂ (by omega : (0 + 1 : ℤ) = 1 + 0) T.c₃
      (A.μ₁ (by omega : (0 : ℤ) = (-1) + 1) T.h₁ + A.μ₂ (by omega : (0 : ℤ) = 0 + 0) T.c₂ T.c₁)
      = 0 := by
    rw [T.dh₁, μ₂_zero_right]
  have e5 : A.μ₂ (by omega : (0 + 1 : ℤ) = 1 + 0)
      (A.μ₁ (by omega : (1 : ℤ) = 0 + 1) T.h₃ + A.μ₂ (by omega : (1 : ℤ) = 1 + 0) T.c₃ T.c₂) T.c₁
      = 0 := by
    rw [T.dh₃, μ₂_zero_left]
  rw [A.μ₂_add_right] at e4
  rw [A.μ₂_add_left] at e5
  linear_combination (norm := module) e1 + e2 + e3 - e4 - sgn R (0 - 1) • e5


theorem massey1_cocycle (T : TriangleData A) : A.μ₁ rfl (massey1 T) = 0 := by
  simp only [massey1]
  rw [A.μ₁_add, A.μ₁_add]
  have e1 := S2' A (by omega : (0 : ℤ) = 0 + 0) (rfl : (0 : ℤ) + 1 = 0 + 1) T.c₁ T.h₃
    (n₁ := 1) (by omega) (by omega) (n₂ := 0 + 1) rfl (by omega)
  rw [T.μ₁_c₁, μ₂_zero_left, smul_zero, add_zero] at e1
  have e2 := S2' A (by omega : (0 : ℤ) = 0 + 0) (rfl : (0 : ℤ) + 1 = 0 + 1) T.h₂ T.c₂
    (n₁ := 0 + 1) rfl (by omega) (n₂ := 1) (by omega) (by omega)
  rw [T.μ₁_c₂, μ₂_zero_right, add_zero] at e2
  have e3 := S3' A (by omega : (0 : ℤ) = 0 + 1 + 0 - 1) (rfl : (0 : ℤ) + 1 = 0 + 1) T.c₁ T.c₃ T.c₂
    (n₁ := 0 + 1) rfl (by omega) (n₂ := 1 + 1) rfl (by omega) (n₃ := 0 + 1) rfl (by omega)
    (p₁ := 1) (by omega) (by omega) (p₂ := 1) (by omega) (by omega)
  rw [T.μ₁_c₁, T.μ₁_c₂, T.μ₁_c₃, μ₃_zero₃, μ₃_zero₂, μ₃_zero₁, smul_zero, smul_zero,
    add_zero, add_zero, add_zero] at e3
  have e4 : A.μ₂ (by omega : (0 + 1 : ℤ) = 0 + 1) T.c₁
      (A.μ₁ (by omega : (1 : ℤ) = 0 + 1) T.h₃ + A.μ₂ (by omega : (1 : ℤ) = 1 + 0) T.c₃ T.c₂)
      = 0 := by
    rw [T.dh₃, μ₂_zero_right]
  have e5 : A.μ₂ (by omega : (0 + 1 : ℤ) = 1 + 0)
      (A.μ₁ (by omega : (1 : ℤ) = 0 + 1) T.h₂ + A.μ₂ (by omega : (1 : ℤ) = 0 + 1) T.c₁ T.c₃) T.c₂
      = 0 := by
    rw [T.dh₂, μ₂_zero_left]
  rw [A.μ₂_add_right] at e4
  rw [A.μ₂_add_left] at e5
  linear_combination (norm := module) e1 + e2 + e3 - e4 - sgn R (0 - 1) • e5

theorem massey2_cocycle (T : TriangleData A) : A.μ₁ rfl (massey2 T) = 0 := by
  simp only [massey2]
  rw [A.μ₁_add, A.μ₁_add]
  have e1 := S2' A (by omega : (0 : ℤ) = 0 + 0) (rfl : (0 : ℤ) + 1 = 0 + 1) T.c₂ T.h₂
    (n₁ := 1) (by omega) (by omega) (n₂ := 0 + 1) rfl (by omega)
  rw [T.μ₁_c₂, μ₂_zero_left, smul_zero, add_zero] at e1
  have e2 := S2' A (by omega : (0 : ℤ) = -1 + 1) (rfl : (0 : ℤ) + 1 = 0 + 1) T.h₁ T.c₃
    (n₁ := 1 + 1) rfl (by omega) (n₂ := 0) (by omega) (by omega)
  rw [T.μ₁_c₃, μ₂_zero_right, add_zero] at e2
  have e3 := S3' A (by omega : (0 : ℤ) = 0 + 0 + 1 - 1) (rfl : (0 : ℤ) + 1 = 0 + 1) T.c₂ T.c₁ T.c₃
    (n₁ := 1 + 1) rfl (by omega) (n₂ := 0 + 1) rfl (by omega) (n₃ := 0 + 1) rfl (by omega)
    (p₁ := 1) (by omega) (by omega) (p₂ := 0) (by omega) (by omega)
  rw [T.μ₁_c₁, T.μ₁_c₂, T.μ₁_c₃, μ₃_zero₃, μ₃_zero₂, μ₃_zero₁, smul_zero, smul_zero,
    add_zero, add_zero, add_zero] at e3
  have e4 : A.μ₂ (by omega : (0 + 1 : ℤ) = 0 + 1) T.c₂
      (A.μ₁ (by omega : (1 : ℤ) = 0 + 1) T.h₂ + A.μ₂ (by omega : (1 : ℤ) = 0 + 1) T.c₁ T.c₃)
      = 0 := by
    rw [T.dh₂, μ₂_zero_right]
  have e5 : A.μ₂ (by omega : (0 + 1 : ℤ) = 0 + 1)
      (A.μ₁ (by omega : (0 : ℤ) = (-1) + 1) T.h₁ + A.μ₂ (by omega : (0 : ℤ) = 0 + 0) T.c₂ T.c₁) T.c₃
      = 0 := by
    rw [T.dh₁, μ₂_zero_left]
  rw [A.μ₂_add_right] at e4
  rw [A.μ₂_add_left] at e5
  linear_combination (norm := module) e1 + e2 + e3 - e4 - sgn R (1 - 1) • e5


theorem μ₄_zero₁ {V W X Y Z : Ob} {k₄ k₃ k₂ k₁ l : ℤ} (h : l = k₄ + k₃ + k₂ + k₁ - 2)
    (b : Hom X Y k₃) (c : Hom W X k₂) (d : Hom V W k₁) : A.μ₄ (Z := Z) h 0 b c d = 0 := by
  have := A.μ₄_smul₁ (Z := Z) h 0 0 b c d
  rwa [zero_smul, zero_smul] at this

theorem μ₄_zero₂ {V W X Y Z : Ob} {k₄ k₃ k₂ k₁ l : ℤ} (h : l = k₄ + k₃ + k₂ + k₁ - 2)
    (a : Hom Y Z k₄) (c : Hom W X k₂) (d : Hom V W k₁) : A.μ₄ (X := X) h a 0 c d = 0 := by
  have := A.μ₄_smul₂ (X := X) h 0 a 0 c d
  rwa [zero_smul, zero_smul] at this

theorem μ₄_zero₃ {V W X Y Z : Ob} {k₄ k₃ k₂ k₁ l : ℤ} (h : l = k₄ + k₃ + k₂ + k₁ - 2)
    (a : Hom Y Z k₄) (b : Hom X Y k₃) (d : Hom V W k₁) : A.μ₄ (W := W) h a b 0 d = 0 := by
  have := A.μ₄_smul₃ (W := W) h 0 a b 0 d
  rwa [zero_smul, zero_smul] at this

theorem μ₄_zero₄ {V W X Y Z : Ob} {k₄ k₃ k₂ k₁ l : ℤ} (h : l = k₄ + k₃ + k₂ + k₁ - 2)
    (a : Hom Y Z k₄) (b : Hom X Y k₃) (c : Hom W X k₂) : A.μ₄ (V := V) h a b c 0 = 0 := by
  have := A.μ₄_smul₄ (V := V) h 0 a b c 0
  rwa [zero_smul, zero_smul] at this

theorem μ₂_neg_left {X Y Z : Ob} {k₂ k₁ l : ℤ} (h : l = k₂ + k₁) (a : Hom Y Z k₂) (b : Hom X Y k₁) :
    A.μ₂ h (-a) b = -A.μ₂ h a b := by
  rw [← neg_one_smul R a, A.μ₂_smul_left, neg_one_smul]

theorem μ₂_neg_right {X Y Z : Ob} {k₂ k₁ l : ℤ} (h : l = k₂ + k₁) (a : Hom Y Z k₂) (b : Hom X Y k₁) :
    A.μ₂ h a (-b) = -A.μ₂ h a b := by
  rw [← neg_one_smul R b, A.μ₂_smul_right, neg_one_smul]

theorem μ₃_neg₁ {W X Y Z : Ob} {k₃ k₂ k₁ l : ℤ} (h : l = k₃ + k₂ + k₁ - 1)
    (a : Hom Y Z k₃) (b : Hom X Y k₂) (c : Hom W X k₁) : A.μ₃ h (-a) b c = -A.μ₃ h a b c := by
  rw [← neg_one_smul R a, A.μ₃_smul₁, neg_one_smul]

theorem μ₃_neg₂ {W X Y Z : Ob} {k₃ k₂ k₁ l : ℤ} (h : l = k₃ + k₂ + k₁ - 1)
    (a : Hom Y Z k₃) (b : Hom X Y k₂) (c : Hom W X k₁) : A.μ₃ h a (-b) c = -A.μ₃ h a b c := by
  rw [← neg_one_smul R b, A.μ₃_smul₂, neg_one_smul]

theorem μ₃_neg₃ {W X Y Z : Ob} {k₃ k₂ k₁ l : ℤ} (h : l = k₃ + k₂ + k₁ - 1)
    (a : Hom Y Z k₃) (b : Hom X Y k₂) (c : Hom W X k₁) : A.μ₃ h a b (-c) = -A.μ₃ h a b c := by
  rw [← neg_one_smul R c, A.μ₃_smul₃, neg_one_smul]

theorem μ₁_neg {X Y : Ob} {k l : ℤ} (h : l = k + 1) (a : Hom X Y k) :
    A.μ₁ h (-a) = -A.μ₁ h a := by
  rw [← neg_one_smul R a, A.μ₁_smul, neg_one_smul]

theorem μ₁_sub {X Y : Ob} {k l : ℤ} (h : l = k + 1) (a b : Hom X Y k) :
    A.μ₁ h (a - b) = A.μ₁ h a - A.μ₁ h b := by
  rw [sub_eq_add_neg, A.μ₁_add, μ₁_neg, ← sub_eq_add_neg]

theorem S4c {V W X Y Z : Ob} {k₄ k₃ k₂ k₁ m l p₁ p₂ p₃ q₁ q₂ : ℤ}
    (hm : m = k₄ + k₃ + k₂ + k₁ - 2) (hl : l = m + 1)
    (x₄ : Hom Y Z k₄) (x₃ : Hom X Y k₃) (x₂ : Hom W X k₂) (x₁ : Hom V W k₁)
    (d₁ : A.μ₁ (rfl : k₁ + 1 = k₁ + 1) x₁ = 0) (d₂ : A.μ₁ (rfl : k₂ + 1 = k₂ + 1) x₂ = 0)
    (d₃ : A.μ₁ (rfl : k₃ + 1 = k₃ + 1) x₃ = 0) (d₄ : A.μ₁ (rfl : k₄ + 1 = k₄ + 1) x₄ = 0)
    (hp₁ : p₁ = k₂ + k₁) (h1 : l = k₄ + k₃ + p₁ - 1)
    (hp₂ : p₂ = k₃ + k₂) (h2 : l = k₄ + p₂ + k₁ - 1)
    (hp₃ : p₃ = k₄ + k₃) (h3 : l = p₃ + k₂ + k₁ - 1)
    (hq₁ : q₁ = k₃ + k₂ + k₁ - 1) (h4 : l = k₄ + q₁)
    (hq₂ : q₂ = k₄ + k₃ + k₂ - 1) (h5 : l = q₂ + k₁) :
    A.μ₁ hl (A.μ₄ hm x₄ x₃ x₂ x₁) + A.μ₃ h1 x₄ x₃ (A.μ₂ hp₁ x₂ x₁) +
      sgn R (k₁ - 1) • A.μ₃ h2 x₄ (A.μ₂ hp₂ x₃ x₂) x₁ +
      sgn R ((k₁ - 1) + (k₂ - 1)) • A.μ₃ h3 (A.μ₂ hp₃ x₄ x₃) x₂ x₁ +
      A.μ₂ h4 x₄ (A.μ₃ hq₁ x₃ x₂ x₁) +
      sgn R (k₁ - 1) • A.μ₂ h5 (A.μ₃ hq₂ x₄ x₃ x₂) x₁ = 0 := by
  subst hm hp₁ hp₂ hp₃ hq₁ hq₂
  have := A.stasheff₄ (by omega : l = k₄ + k₃ + k₂ + k₁ - 1) x₄ x₃ x₂ x₁
  rw [d₁, d₂, d₃, d₄, μ₄_zero₁, μ₄_zero₂, μ₄_zero₃, μ₄_zero₄, smul_zero, smul_zero, smul_zero,
    add_zero, add_zero, add_zero, add_zero] at this
  exact this

theorem eUnit' {X Y : Ob} {k j : ℤ} (hk : k = j + 1) (a : Hom X Y k) (ha : A.μ₁ rfl a = 0) :
    ∃ u : Hom X Y j, A.μ₂ (by omega : k = 0 + k) (A.e Y) a + sgn R (k - 1) • a = A.μ₁ hk u := by
  obtain ⟨u, hu⟩ := A.e_left_unit a ha
  obtain rfl : j = k - 1 := by omega
  exact ⟨u, hu⟩

theorem sgn_even {a : ℤ} (h : a % 2 = 0) : sgn R a = 1 := by
  simp [sgn, h]

theorem sgn_odd {a : ℤ} (h : a % 2 = 1) : sgn R a = -1 := by
  simp [sgn, h]

theorem unitU {X Y : Ob} {k j : ℤ} (hk : k = j + 1) (M : Hom Y Y 0) (b : Hom Y Y (-1))
    (hM : M - A.e Y = A.μ₁ (by omega : (0 : ℤ) = -1 + 1) b) (a : Hom X Y k)
    (ha : A.μ₁ rfl a = 0) :
    ∃ v : Hom X Y j, sgn R k • A.μ₂ (by omega : k = 0 + k) M a = a + A.μ₁ hk v := by
  obtain ⟨u, hu⟩ := eUnit' A hk a ha
  have hS := S2' A (by omega : j = -1 + k) hk b a (n₁ := k + 1) rfl (by omega)
    (n₂ := 0) (by omega) (by omega)
  rw [ha, μ₂_zero_right, add_zero] at hS
  have hM' : M = A.e Y + A.μ₁ (by omega : (0 : ℤ) = -1 + 1) b := by
    rw [← hM]; abel
  refine ⟨sgn R k • u + A.μ₂ (by omega : j = -1 + k) b a, ?_⟩
  rw [A.μ₁_add, A.μ₁_smul, hM', A.μ₂_add_left]
  rcases Int.emod_two_eq_zero_or_one k with h | h
  · rw [sgn_even h, sgn_odd (by omega)] at *
    linear_combination (norm := module) hu - hS
  · rw [sgn_odd h, sgn_even (by omega)] at *
    linear_combination (norm := module) -hu - hS

theorem dh1' (T : TriangleData A) :
    A.μ₁ (by omega : (0 : ℤ) = (-1) + 1) T.h₁ = -A.μ₂ (by omega : (0 : ℤ) = 0 + 0) T.c₂ T.c₁ :=
  eq_neg_of_add_eq_zero_left T.dh₁

theorem dh2' (T : TriangleData A) :
    A.μ₁ (by omega : (1 : ℤ) = 0 + 1) T.h₂ = -A.μ₂ (by omega : (1 : ℤ) = 0 + 1) T.c₁ T.c₃ :=
  eq_neg_of_add_eq_zero_left T.dh₂

theorem dh3' (T : TriangleData A) :
    A.μ₁ (by omega : (1 : ℤ) = 0 + 1) T.h₃ = -A.μ₂ (by omega : (1 : ℤ) = 1 + 0) T.c₃ T.c₂ :=
  eq_neg_of_add_eq_zero_left T.dh₃

theorem surjΦ (T : TriangleData A)
    (hM2 : ∃ b₂ : Hom T.Y₂ T.Y₂ (-1), massey2 T - A.e T.Y₂ = A.μ₁ (by omega) b₂)
    (X : Ob) (k : ℤ) (a₂ : Hom X T.Y₂ k) (ha : A.μ₁ rfl a₂ = 0) :
    ∃ b : Hom X T.Y₂ (k - 1), coneMap T (coneInv T a₂) - a₂ = A.μ₁ (by omega) b := by
  obtain ⟨b2, hb2⟩ := hM2
  obtain ⟨v, hv⟩ := unitU A (k := k) (j := k - 1) (by omega) (massey2 T) b2 hb2 a₂ ha
  have hA := S3' A (W := X) (by omega : k - 1 = 0 + 0 + k - 1) (by omega : k = k - 1 + 1)
    T.c₂ T.h₂ a₂ (n₁ := k + 1) rfl (by omega) (n₂ := 1) (by omega) (by omega)
    (n₃ := 0 + 1) rfl (by omega) (p₁ := k) (by omega) (by omega) (p₂ := 0) (by omega) (by omega)
  have hB := S3' A (W := X) (by omega : k - 1 = -1 + 1 + k - 1) (by omega : k = k - 1 + 1)
    T.h₁ T.c₃ a₂ (n₁ := k + 1) rfl (by omega) (n₂ := 1 + 1) rfl (by omega)
    (n₃ := 0) (by omega) (by omega) (p₁ := k + 1) (by omega) (by omega) (p₂ := 0) (by omega)
    (by omega)
  have hC := S4c A (V := X) (by omega : k - 1 = 0 + 0 + 1 + k - 2) (by omega : k = k - 1 + 1)
    T.c₂ T.c₁ T.c₃ a₂ ha T.μ₁_c₃ T.μ₁_c₁ T.μ₁_c₂ (p₁ := k + 1) (by omega) (by omega)
    (p₂ := 1) (by omega) (by omega) (p₃ := 0) (by omega) (by omega)
    (q₁ := k) (by omega) (by omega) (q₂ := 0) (by omega) (by omega)
  simp only [ha, T.μ₁_c₂, T.μ₁_c₃, μ₃_zero₃, μ₃_zero₂, μ₃_zero₁, smul_zero, add_zero, dh1' A T,
    dh2' A T, μ₃_neg₁, μ₃_neg₂, smul_neg] at hA hB
  refine ⟨v - (A.μ₃ (by omega : k - 1 = 0 + 0 + k - 1) T.c₂ T.h₂ a₂ +
    A.μ₃ (by omega : k - 1 = -1 + 1 + k - 1) T.h₁ T.c₃ a₂ +
    A.μ₄ (by omega : k - 1 = 0 + 0 + 1 + k - 2) T.c₂ T.c₁ T.c₃ a₂), ?_⟩
  simp only [massey2, A.μ₂_add_left] at hv
  simp only [coneMap, coneInv, μ₁_sub, A.μ₁_add, A.μ₂_add_right]
  rcases Int.emod_two_eq_zero_or_one k with h | h <;>
    simp (disch := omega) only [sgn_even, sgn_odd] at hA hB hC hv ⊢ <;>
    linear_combination (norm := module) hA + hB + hC + hv

theorem stepA (T : TriangleData A)
    (hM0 : ∃ b₀ : Hom T.Y₀ T.Y₀ (-1), massey0 T - A.e T.Y₀ = A.μ₁ (by omega) b₀)
    {X : Ob} {j : ℤ} (a0 : Hom X T.Y₀ (j + 1 + 1)) (a1 : Hom X T.Y₁ (j + 1))
    (h0 : A.μ₁ rfl a0 = 0)
    (h1 : A.μ₁ rfl a1 + A.μ₂ (by omega : j + 1 + 1 = 0 + (j + 1 + 1)) T.c₁ a0 = 0)
    (b : Hom X T.Y₂ j) (hb : coneMap T ((a0, a1) : ConeObj T X (j + 1)) = A.μ₁ rfl b) :
    ∃ v0 : Hom X T.Y₀ (j + 1), A.μ₁ rfl v0 = a0 := by
  obtain ⟨b0, hb0⟩ := hM0
  obtain ⟨v, hv⟩ := unitU A (k := j + 1 + 1) (j := j + 1) rfl (massey0 T) b0 hb0 a0 h0
  have da1 : A.μ₁ rfl a1 = -A.μ₂ (by omega : j + 1 + 1 = 0 + (j + 1 + 1)) T.c₁ a0 :=
    eq_neg_of_add_eq_zero_left h1
  have hb' := congrArg (fun z => A.μ₂ (by omega : j + 1 + 1 = 1 + (j + 1)) T.c₃ z) hb
  simp only [coneMap, A.μ₂_add_right] at hb'
  have Eb := S2' A (X := X) (by omega : j + 1 = 1 + j) (rfl : j + 1 + 1 = j + 1 + 1) T.c₃ b
    (n₁ := j + 1) rfl (by omega) (n₂ := 1 + 1) rfl (by omega)
  have hT1 := S3' A (W := X) (by omega : j + 1 = 1 + 0 + (j + 1) - 1)
    (rfl : j + 1 + 1 = j + 1 + 1) T.c₃ T.c₂ a1 (n₁ := j + 1 + 1) rfl (by omega)
    (n₂ := 0 + 1) rfl (by omega) (n₃ := 1 + 1) rfl (by omega)
    (p₁ := j + 1) (by omega) (by omega) (p₂ := 1) (by omega) (by omega)
  have hT1b := S2' A (X := X) (by omega : j + 1 = 0 + (j + 1)) (rfl : j + 1 + 1 = j + 1 + 1)
    T.h₃ a1 (n₁ := j + 1 + 1) rfl (by omega) (n₂ := 1) (by omega) (by omega)
  have hT1c := S3' A (W := X) (by omega : j + 1 = 0 + 0 + (j + 1 + 1) - 1)
    (rfl : j + 1 + 1 = j + 1 + 1) T.h₃ T.c₁ a0 (n₁ := j + 1 + 1 + 1) rfl (by omega)
    (n₂ := 0 + 1) rfl (by omega) (n₃ := 1) (by omega) (by omega)
    (p₁ := j + 1 + 1) (by omega) (by omega) (p₂ := 0) (by omega) (by omega)
  have hT2 := S3' A (W := X) (by omega : j + 1 = 1 + (-1) + (j + 1 + 1) - 1)
    (rfl : j + 1 + 1 = j + 1 + 1) T.c₃ T.h₁ a0 (n₁ := j + 1 + 1 + 1) rfl (by omega)
    (n₂ := 0) (by omega) (by omega) (n₃ := 1 + 1) rfl (by omega)
    (p₁ := j + 1) (by omega) (by omega) (p₂ := 0) (by omega) (by omega)
  have hT3 := S4c A (V := X) (by omega : j + 1 = 1 + 0 + 0 + (j + 1 + 1) - 2)
    (rfl : j + 1 + 1 = j + 1 + 1) T.c₃ T.c₂ T.c₁ a0 h0 T.μ₁_c₁ T.μ₁_c₂ T.μ₁_c₃
    (p₁ := j + 1 + 1) (by omega) (by omega) (p₂ := 0) (by omega) (by omega)
    (p₃ := 1) (by omega) (by omega) (q₁ := j + 1) (by omega) (by omega) (q₂ := 0) (by omega)
    (by omega)
  simp only [h0, da1, T.μ₁_c₁, T.μ₁_c₂, T.μ₁_c₃, μ₃_zero₃, μ₃_zero₂, μ₃_zero₁, μ₂_zero_left,
    smul_zero, add_zero, dh1' A T, dh3' A T, μ₃_neg₁, μ₃_neg₂, μ₃_neg₃, μ₂_neg_left,
    μ₂_neg_right, smul_neg] at Eb hT1 hT1b hT1c hT2 hT3
  simp only [massey0, A.μ₂_add_left] at hv
  refine ⟨A.μ₂ (by omega : j + 1 = 0 + (j + 1)) T.h₃ a1 +
    A.μ₃ (by omega : j + 1 = 1 + 0 + (j + 1) - 1) T.c₃ T.c₂ a1 +
    A.μ₃ (by omega : j + 1 = 0 + 0 + (j + 1 + 1) - 1) T.h₃ T.c₁ a0 +
    A.μ₃ (by omega : j + 1 = 1 + (-1) + (j + 1 + 1) - 1) T.c₃ T.h₁ a0 +
    A.μ₄ (by omega : j + 1 = 1 + 0 + 0 + (j + 1 + 1) - 2) T.c₃ T.c₂ T.c₁ a0 - v -
    A.μ₂ (by omega : j + 1 = 1 + j) T.c₃ b, ?_⟩
  simp only [μ₁_sub, A.μ₁_add]
  rcases Int.emod_two_eq_zero_or_one j with h | h <;>
    simp (disch := omega) only [sgn_even, sgn_odd] at hT1 hT1b hT1c hT2 hT3 hv ⊢ <;>
    linear_combination (norm := module) hT1 + hT1b + hT1c + hT2 + hT3 + hv - Eb - hb'

theorem stepB (T : TriangleData A)
    (hM1 : ∃ b₁ : Hom T.Y₁ T.Y₁ (-1), massey1 T - A.e T.Y₁ = A.μ₁ (by omega) b₁)
    {X : Ob} {j : ℤ} (x : Hom X T.Y₁ (j + 1)) (hx : A.μ₁ rfl x = 0)
    (b' : Hom X T.Y₂ j) (hx2 : A.μ₂ (by omega : j + 1 = 0 + (j + 1)) T.c₂ x = A.μ₁ rfl b') :
    ∃ (y : Hom X T.Y₀ (j + 1)) (z : Hom X T.Y₁ j), A.μ₁ rfl y = 0 ∧
      x = A.μ₁ rfl z + A.μ₂ (by omega : j + 1 = 0 + (j + 1)) T.c₁ y := by
  obtain ⟨b1, hb1⟩ := hM1
  obtain ⟨v, hv⟩ := unitU A (k := j + 1) (j := j) rfl (massey1 T) b1 hb1 x hx
  have G1 := S2' A (X := X) (by omega : j + 1 = 0 + (j + 1)) (rfl : j + 1 + 1 = j + 1 + 1)
    T.h₃ x (n₁ := j + 1 + 1) rfl (by omega) (n₂ := 1) (by omega) (by omega)
  have G2 := S3' A (W := X) (by omega : j + 1 = 1 + 0 + (j + 1) - 1)
    (rfl : j + 1 + 1 = j + 1 + 1) T.c₃ T.c₂ x (n₁ := j + 1 + 1) rfl (by omega)
    (n₂ := 0 + 1) rfl (by omega) (n₃ := 1 + 1) rfl (by omega)
    (p₁ := j + 1) (by omega) (by omega) (p₂ := 1) (by omega) (by omega)
  have G3 := S2' A (X := X) (by omega : j + 1 = 1 + j) (rfl : j + 1 + 1 = j + 1 + 1) T.c₃ b'
    (n₁ := j + 1) rfl (by omega) (n₂ := 1 + 1) rfl (by omega)
  have F1 := S3' A (W := X) (by omega : j = 0 + 0 + (j + 1) - 1) (rfl : j + 1 = j + 1)
    T.c₁ T.h₃ x (n₁ := j + 1 + 1) rfl (by omega) (n₂ := 1) (by omega) (by omega)
    (n₃ := 0 + 1) rfl (by omega) (p₁ := j + 1) (by omega) (by omega) (p₂ := 0) (by omega)
    (by omega)
  have F2 := S3' A (W := X) (by omega : j = 0 + 1 + j - 1) (rfl : j + 1 = j + 1)
    T.c₁ T.c₃ b' (n₁ := j + 1) rfl (by omega) (n₂ := 1 + 1) rfl (by omega)
    (n₃ := 0 + 1) rfl (by omega) (p₁ := j + 1) (by omega) (by omega) (p₂ := 1) (by omega)
    (by omega)
  have F3 := S2' A (X := X) (by omega : j = 0 + j) (rfl : j + 1 = j + 1) T.h₂ b'
    (n₁ := j + 1) rfl (by omega) (n₂ := 1) (by omega) (by omega)
  have F4 := S4c A (V := X) (by omega : j = 0 + 1 + 0 + (j + 1) - 2) (rfl : j + 1 = j + 1)
    T.c₁ T.c₃ T.c₂ x hx T.μ₁_c₂ T.μ₁_c₃ T.μ₁_c₁
    (p₁ := j + 1) (by omega) (by omega) (p₂ := 1) (by omega) (by omega)
    (p₃ := 1) (by omega) (by omega) (q₁ := j + 1) (by omega) (by omega) (q₂ := 0) (by omega)
    (by omega)
  have F5 := S3' A (W := X) (by omega : j = 0 + 0 + (j + 1) - 1) (rfl : j + 1 = j + 1)
    T.h₂ T.c₂ x (n₁ := j + 1 + 1) rfl (by omega) (n₂ := 0 + 1) rfl (by omega)
    (n₃ := 1) (by omega) (by omega) (p₁ := j + 1) (by omega) (by omega) (p₂ := 0) (by omega)
    (by omega)
  simp only [hx, hx2, T.μ₁_c₁, T.μ₁_c₂, T.μ₁_c₃, μ₃_zero₃, μ₃_zero₂, μ₃_zero₁, μ₂_zero_left,
    μ₂_zero_right, smul_zero, add_zero, dh2' A T, dh3' A T, μ₃_neg₁, μ₃_neg₂, μ₃_neg₃,
    μ₂_neg_left, μ₂_neg_right, smul_neg] at G1 G2 G3 F1 F2 F3 F4 F5
  simp only [massey1, A.μ₂_add_left] at hv
  refine ⟨A.μ₂ (by omega : j + 1 = 0 + (j + 1)) T.h₃ x - A.μ₂ (by omega : j + 1 = 1 + j) T.c₃ b' +
    A.μ₃ (by omega : j + 1 = 1 + 0 + (j + 1) - 1) T.c₃ T.c₂ x,
    A.μ₃ (by omega : j = 0 + 0 + (j + 1) - 1) T.c₁ T.h₃ x -
    A.μ₃ (by omega : j = 0 + 1 + j - 1) T.c₁ T.c₃ b' +
    A.μ₄ (by omega : j = 0 + 1 + 0 + (j + 1) - 2) T.c₁ T.c₃ T.c₂ x -
    A.μ₂ (by omega : j = 0 + j) T.h₂ b' +
    A.μ₃ (by omega : j = 0 + 0 + (j + 1) - 1) T.h₂ T.c₂ x - v, ?_, ?_⟩
  · simp only [μ₁_sub, A.μ₁_add]
    rcases Int.emod_two_eq_zero_or_one j with h | h <;>
      simp (disch := omega) only [sgn_even, sgn_odd] at G1 G2 G3 ⊢ <;>
      linear_combination (norm := module) G1 + G2 - G3
  · simp only [μ₁_sub, A.μ₁_add, sub_eq_add_neg, μ₁_neg, A.μ₂_add_right, μ₂_neg_right]
    rcases Int.emod_two_eq_zero_or_one j with h | h <;>
      simp (disch := omega) only [sgn_even, sgn_odd] at F1 F2 F3 F4 F5 hv ⊢ <;>
      linear_combination (norm := module) -(F1 - F2 - F3 + F4 + F5) - hv

theorem inj' (T : TriangleData A)
    (hM0 : ∃ b₀ : Hom T.Y₀ T.Y₀ (-1), massey0 T - A.e T.Y₀ = A.μ₁ (by omega) b₀)
    (hM1 : ∃ b₁ : Hom T.Y₁ T.Y₁ (-1), massey1 T - A.e T.Y₁ = A.μ₁ (by omega) b₁)
    {X : Ob} {j n : ℤ} (hn : n = j + 1) (c : ConeObj T X n) (hc : coneDiff T rfl c = (0, 0))
    (b : Hom X T.Y₂ j) (hb : coneMap T c = A.μ₁ hn b) :
    ∃ u : ConeObj T X j, c = coneDiff T hn u := by
  subst hn
  obtain ⟨a0, a1⟩ := c
  have h0 : A.μ₁ rfl a0 = 0 := congrArg Prod.fst hc
  have h1 : A.μ₁ rfl a1 + A.μ₂ (by omega : j + 1 + 1 = 0 + (j + 1 + 1)) T.c₁ a0 = 0 :=
    congrArg Prod.snd hc
  obtain ⟨v0, hv0⟩ := stepA A T hM0 a0 a1 h0 h1 b hb
  have hS := S2' A (X := X) (by omega : j + 1 = 0 + (j + 1)) (rfl : j + 1 + 1 = j + 1 + 1)
    T.c₁ v0 (n₁ := j + 1 + 1) rfl (by omega) (n₂ := 0 + 1) rfl (by omega)
  rw [hv0, T.μ₁_c₁, μ₂_zero_left, smul_zero, add_zero] at hS
  have p1 := part1_ii A T X j ((v0, 0) : ConeObj T X j)
  simp only [coneMap, coneDiff, hv0, μ₁_zero, zero_add, μ₂_zero_right, add_zero, A.μ₁_add] at p1
  simp only [coneMap] at hb
  obtain ⟨y, z, hy, hxz⟩ := stepB A T hM1 (a1 - A.μ₂ (by omega : j + 1 = 0 + (j + 1)) T.c₁ v0)
    (by rw [μ₁_sub]; linear_combination (norm := module) h1 - hS)
    (b + (A.μ₂ (by omega : j = 0 + j) T.c₂ (0 : Hom X T.Y₁ j) +
      A.μ₂ (by omega : j = -1 + (j + 1)) T.h₁ v0 +
      A.μ₃ (by omega : j = 0 + 0 + (j + 1) - 1) T.c₂ T.c₁ v0))
    (by
      simp only [sub_eq_add_neg, A.μ₂_add_right, μ₂_neg_right, A.μ₁_add, μ₂_zero_right,
        zero_add]
      linear_combination (norm := module) hb - p1)
  refine ⟨(v0 + y, z), ?_⟩
  simp only [coneDiff, A.μ₁_add, A.μ₂_add_right, hv0, hy, add_zero]
  refine Prod.ext rfl ?_
  show a1 = _
  linear_combination (norm := module) hxz

namespace Ex

def allowedB (X Y : Fin 3) (k : ℤ) : Bool :=
  decide (X = Y ∧ k = 0) || decide (X = 0 ∧ Y = 1 ∧ k = 0) || decide (X = 1 ∧ Y = 2 ∧ k = 0) ||
    decide (X = 2 ∧ Y = 0 ∧ k = 1)

def arrow (X Y : Fin 3) : Prop := X = Y ∨ (X = 0 ∧ Y = 1) ∨ (X = 1 ∧ Y = 2) ∨ (X = 2 ∧ Y = 0)

def deg (X Y : Fin 3) : ℤ := if X = 2 ∧ Y = 0 then 1 else 0

theorem allowed_iff (X Y : Fin 3) (k : ℤ) : allowedB X Y k = true ↔ arrow X Y ∧ k = deg X Y := by
  fin_cases X <;> fin_cases Y <;> simp [allowedB, arrow, deg]

abbrev HomT (R : Type) (X Y : Fin 3) (k : ℤ) : Type := {_u : Unit // allowedB X Y k = true} → R

variable {R : Type} [CommRing R]

def get {X Y : Fin 3} {k : ℤ} (v : HomT R X Y k) : R :=
  if h : allowedB X Y k = true then v ⟨(), h⟩ else 0

def mk {X Y : Fin 3} {k : ℤ} (r : R) : HomT R X Y k := fun _ => r

theorem get_mk {X Y : Fin 3} {k : ℤ} (r : R) :
    get (mk r : HomT R X Y k) = if allowedB X Y k = true then r else 0 := by
  unfold get mk; split_ifs <;> rfl

theorem ext' {X Y : Fin 3} {k : ℤ} (v w : HomT R X Y k) (h : get v = get w) : v = w := by
  funext ⟨u, hu⟩
  cases u
  simpa [get, hu] using h

theorem get_add {X Y : Fin 3} {k : ℤ} (v w : HomT R X Y k) : get (v + w) = get v + get w := by
  unfold get; split_ifs <;> simp

theorem get_sub {X Y : Fin 3} {k : ℤ} (v w : HomT R X Y k) : get (v - w) = get v - get w := by
  unfold get; split_ifs <;> simp

theorem get_smul {X Y : Fin 3} {k : ℤ} (r : R) (v : HomT R X Y k) : get (r • v) = r * get v := by
  unfold get; split_ifs <;> simp

theorem get_zero {X Y : Fin 3} {k : ℤ} : get (0 : HomT R X Y k) = 0 := by
  unfold get; split_ifs <;> simp

theorem get_not {X Y : Fin 3} {k : ℤ} (v : HomT R X Y k) (h : ¬ allowedB X Y k = true) :
    get v = 0 := by
  unfold get; rw [dif_neg h]

def κ2 (R : Type) [CommRing R] (X Y Z : Fin 3) (k₂ k₁ : ℤ) : R :=
  if Y = Z ∧ k₂ = 0 then sgn R k₁ else if X = Y ∧ k₁ = 0 then 1 else 0

def κ3 (lam : R) (W X Y Z : Fin 3) (k₃ k₂ k₁ : ℤ) : R :=
  if (W = 0 ∧ X = 1 ∧ Y = 2 ∧ Z = 0 ∧ k₃ = 1 ∧ k₂ = 0 ∧ k₁ = 0) ∨
    (W = 1 ∧ X = 2 ∧ Y = 0 ∧ Z = 1 ∧ k₃ = 0 ∧ k₂ = 1 ∧ k₁ = 0) ∨
    (W = 2 ∧ X = 0 ∧ Y = 1 ∧ Z = 2 ∧ k₃ = 0 ∧ k₂ = 0 ∧ k₁ = 1) then lam else 0

def mu2 {X Y Z : Fin 3} {k₂ k₁ l : ℤ} (_ : l = k₂ + k₁) (x : HomT R Y Z k₂) (y : HomT R X Y k₁) :
    HomT R X Z l :=
  mk (κ2 R X Y Z k₂ k₁ * get x * get y)

def mu3 (lam : R) {W X Y Z : Fin 3} {k₃ k₂ k₁ l : ℤ} (_ : l = k₃ + k₂ + k₁ - 1)
    (x : HomT R Y Z k₃) (y : HomT R X Y k₂) (z : HomT R W X k₁) : HomT R W Z l :=
  mk (κ3 lam W X Y Z k₃ k₂ k₁ * get x * get y * get z)

theorem assoc {W X Y Z : Fin 3} {k₃ k₂ k₁ l : ℤ} (hl : l = k₃ + k₂ + k₁)
    (x₃ : HomT R Y Z k₃) (x₂ : HomT R X Y k₂) (x₁ : HomT R W X k₁) :
    mu2 (by omega : l = k₃ + (k₂ + k₁)) x₃ (mu2 rfl x₂ x₁) +
      sgn R (k₁ - 1) • mu2 (by omega : l = (k₃ + k₂) + k₁) (mu2 rfl x₃ x₂) x₁ = 0 := by
  apply ext'
  simp only [mu2, get_add, get_smul, get_mk, get_zero]
  by_cases h1 : allowedB W X k₁ = true
  swap
  · simp [get_not x₁ h1]
  by_cases h2 : allowedB X Y k₂ = true
  swap
  · simp [get_not x₂ h2]
  by_cases h3 : allowedB Y Z k₃ = true
  swap
  · simp [get_not x₃ h3]
  rw [allowed_iff] at h1 h2 h3
  obtain ⟨a1, rfl⟩ := h1
  obtain ⟨a2, rfl⟩ := h2
  obtain ⟨a3, rfl⟩ := h3
  subst hl
  fin_cases W <;> fin_cases X <;> fin_cases Y <;> fin_cases Z <;>
    simp_all [arrow, deg, allowedB, κ2, sgn] <;> ring

end Ex

namespace Ex

variable {R : Type} [CommRing R]

theorem quad (lam : R) {V W X Y Z : Fin 3} {k₄ k₃ k₂ k₁ l : ℤ} (hl : l = k₄ + k₃ + k₂ + k₁ - 1)
    (x₄ : HomT R Y Z k₄) (x₃ : HomT R X Y k₃) (x₂ : HomT R W X k₂) (x₁ : HomT R V W k₁) :
    mu3 lam (by omega : l = k₄ + k₃ + (k₂ + k₁) - 1) x₄ x₃ (mu2 rfl x₂ x₁) +
      sgn R (k₁ - 1) • mu3 lam (by omega : l = k₄ + (k₃ + k₂) + k₁ - 1) x₄ (mu2 rfl x₃ x₂) x₁ +
      sgn R ((k₁ - 1) + (k₂ - 1)) •
        mu3 lam (by omega : l = (k₄ + k₃) + k₂ + k₁ - 1) (mu2 rfl x₄ x₃) x₂ x₁ +
      mu2 (by omega : l = k₄ + (k₃ + k₂ + k₁ - 1)) x₄ (mu3 lam rfl x₃ x₂ x₁) +
      sgn R (k₁ - 1) • mu2 (by omega : l = (k₄ + k₃ + k₂ - 1) + k₁) (mu3 lam rfl x₄ x₃ x₂) x₁
      = 0 := by
  apply ext'
  simp only [mu2, mu3, get_add, get_smul, get_mk, get_zero]
  by_cases h1 : allowedB V W k₁ = true
  swap
  · simp [get_not x₁ h1]
  by_cases h2 : allowedB W X k₂ = true
  swap
  · simp [get_not x₂ h2]
  by_cases h3 : allowedB X Y k₃ = true
  swap
  · simp [get_not x₃ h3]
  by_cases h4 : allowedB Y Z k₄ = true
  swap
  · simp [get_not x₄ h4]
  rw [allowed_iff] at h1 h2 h3 h4
  obtain ⟨a1, rfl⟩ := h1
  obtain ⟨a2, rfl⟩ := h2
  obtain ⟨a3, rfl⟩ := h3
  obtain ⟨a4, rfl⟩ := h4
  subst hl
  fin_cases V <;> fin_cases W <;> fin_cases X <;> fin_cases Y <;> fin_cases Z <;>
    simp_all [arrow, deg, allowedB, κ2, κ3, sgn] <;> ring

theorem mu3_zero₁ (lam : R) {W X Y Z : Fin 3} {k₃ k₂ k₁ l : ℤ} (h : l = k₃ + k₂ + k₁ - 1)
    (y : HomT R X Y k₂) (z : HomT R W X k₁) : mu3 lam h (0 : HomT R Y Z k₃) y z = 0 := by
  apply ext'; simp [mu3, get_mk, get_zero]

theorem mu3_zero₂ (lam : R) {W X Y Z : Fin 3} {k₃ k₂ k₁ l : ℤ} (h : l = k₃ + k₂ + k₁ - 1)
    (x : HomT R Y Z k₃) (z : HomT R W X k₁) : mu3 lam h x (0 : HomT R X Y k₂) z = 0 := by
  apply ext'; simp [mu3, get_mk, get_zero]

theorem mu3_zero₃ (lam : R) {W X Y Z : Fin 3} {k₃ k₂ k₁ l : ℤ} (h : l = k₃ + k₂ + k₁ - 1)
    (x : HomT R Y Z k₃) (y : HomT R X Y k₂) : mu3 lam h x y (0 : HomT R W X k₁) = 0 := by
  apply ext'; simp [mu3, get_mk, get_zero]

theorem mu2_zero_left {X Y Z : Fin 3} {k₂ k₁ l : ℤ} (h : l = k₂ + k₁) (y : HomT R X Y k₁) :
    mu2 h (0 : HomT R Y Z k₂) y = 0 := by
  apply ext'; simp [mu2, get_mk, get_zero]

theorem mu2_zero_right {X Y Z : Fin 3} {k₂ k₁ l : ℤ} (h : l = k₂ + k₁) (x : HomT R Y Z k₂) :
    mu2 h x (0 : HomT R X Y k₁) = 0 := by
  apply ext'; simp [mu2, get_mk, get_zero]

theorem sgn_add_pred (k : ℤ) : sgn R k + sgn R (k - 1) = 0 := by
  unfold sgn; split_ifs <;> first | omega | simp

def mkCat (lam : R) : AInfCat R (Fin 3) (HomT R) where
  μ₁ := fun _ _ => 0
  μ₂ := fun h x y => mu2 h x y
  μ₃ := fun h x y z => mu3 lam h x y z
  μ₄ := fun _ _ _ _ _ => 0
  μ₁_add := by intros; simp
  μ₁_smul := by intros; simp
  μ₂_add_left := by intros; apply ext'; simp only [mu2, get_add, get_mk]; split_ifs <;> ring
  μ₂_add_right := by intros; apply ext'; simp only [mu2, get_add, get_mk]; split_ifs <;> ring
  μ₂_smul_left := by intros; apply ext'; simp only [mu2, get_smul, get_mk]; split_ifs <;> ring
  μ₂_smul_right := by intros; apply ext'; simp only [mu2, get_smul, get_mk]; split_ifs <;> ring
  μ₃_add₃ := by intros; apply ext'; simp only [mu3, get_add, get_mk]; split_ifs <;> ring
  μ₃_smul₁ := by intros; apply ext'; simp only [mu3, get_smul, get_mk]; split_ifs <;> ring
  μ₃_smul₂ := by intros; apply ext'; simp only [mu3, get_smul, get_mk]; split_ifs <;> ring
  μ₃_smul₃ := by intros; apply ext'; simp only [mu3, get_smul, get_mk]; split_ifs <;> ring
  μ₄_smul₁ := by intros; simp
  μ₄_smul₂ := by intros; simp
  μ₄_smul₃ := by intros; simp
  μ₄_smul₄ := by intros; simp
  μ₄_add₄ := by intros; simp
  stasheff₁ := by intros; rfl
  stasheff₂ := by intros; simp [mu2_zero_left, mu2_zero_right]
  stasheff₃ := by
    intro W X Y Z k₃ k₂ k₁ l hl x₃ x₂ x₁
    simp only [mu3_zero₁, mu3_zero₂, mu3_zero₃, smul_zero, zero_add]
    exact assoc hl x₃ x₂ x₁
  stasheff₄ := by
    intro V W X Y Z k₄ k₃ k₂ k₁ l hl x₄ x₃ x₂ x₁
    simp only [smul_zero, zero_add]
    exact quad lam hl x₄ x₃ x₂ x₁
  e := fun _ => mk 1
  μ₁_e := fun _ => rfl
  e_left_unit := by
    intro X Y k a _
    refine ⟨0, ?_⟩
    apply ext'
    simp only [mu2, get_add, get_smul, get_mk, get_zero, κ2, and_self, if_true]
    by_cases h : allowedB X Y k = true
    · have h' : allowedB Y Y 0 = true := by simp [allowedB]
      simp only [h, h', if_true]
      linear_combination get a * sgn_add_pred (R := R) k
    · simp [get_not a h]

end Ex

theorem part2_all (T : TriangleData A)
    (hM0 : ∃ b₀ : Hom T.Y₀ T.Y₀ (-1), massey0 T - A.e T.Y₀ = A.μ₁ (by omega) b₀)
    (hM1 : ∃ b₁ : Hom T.Y₁ T.Y₁ (-1), massey1 T - A.e T.Y₁ = A.μ₁ (by omega) b₁)
    (hM2 : ∃ b₂ : Hom T.Y₂ T.Y₂ (-1), massey2 T - A.e T.Y₂ = A.μ₁ (by omega) b₂) :
    IsQuasiIsoOnCone A T ∧
      (∀ (X : Ob) (k : ℤ) (a₁ : Hom X T.Y₁ k),
        coneMap T ((0 : Hom X T.Y₀ (k + 1)), a₁) = A.μ₂ (by omega) T.c₂ a₁) ∧
      (∀ (X : Ob) (k : ℤ) (a₂ : Hom X T.Y₂ k),
        (coneInv T a₂).1 = A.μ₂ (by omega) T.c₃ a₂) := by
  refine ⟨fun X k => ⟨fun a₂ ha => ⟨coneInv T a₂, ?_, surjΦ A T hM2 X k a₂ ha⟩,
    fun c hc hb => ?_⟩, fun X k a₁ => ?_, fun X k a₂ => rfl⟩
  · have h3 := part1_iii A T X k a₂
    rw [ha] at h3
    simp only [coneInv, μ₂_zero_right, μ₃_zero₃, add_zero] at h3
    exact Prod.ext h3.1 h3.2
  · obtain ⟨b, hb⟩ := hb
    exact inj' A T hM0 hM1 (j := k - 1) (by omega) c hc b hb
  · simp only [coneMap, μ₂_zero_right, μ₃_zero₃, add_zero]

end OMA.X503

namespace OMA.X503.Ex

open OMA.S_mo_503900

variable {R : Type} [CommRing R]

def tri (lam : R) : TriangleData (mkCat lam) where
  Y₀ := 0
  Y₁ := 1
  Y₂ := 2
  c₁ := mk 1
  c₂ := mk 1
  c₃ := mk 1
  h₁ := 0
  h₂ := 0
  h₃ := 0
  μ₁_c₁ := rfl
  μ₁_c₂ := rfl
  μ₁_c₃ := rfl
  dh₁ := by apply ext'; simp [mkCat, mu2, get_mk, get_add, get_zero, κ2]
  dh₂ := by apply ext'; simp [mkCat, mu2, get_mk, get_add, get_zero, κ2]
  dh₃ := by apply ext'; simp [mkCat, mu2, get_mk, get_add, get_zero, κ2]

theorem part3 (R : Type) [CommRing R] [Nontrivial R] :
    ∃ (Ob : Type) (Hom : Ob → Ob → ℤ → Type)
        (instG : ∀ X Y k, AddCommGroup (Hom X Y k))
        (instM : ∀ X Y k, Module R (Hom X Y k))
        (A₀ A₁ : AInfCat R Ob Hom) (T₀ : TriangleData A₀) (T₁ : TriangleData A₁),
        (∀ X Y k l hl x, A₀.μ₁ (X := X) (Y := Y) (k := k) (l := l) hl x = A₁.μ₁ hl x) ∧
        (∀ X Y Z k₂ k₁ l hl x y, A₀.μ₂ (X := X) (Y := Y) (Z := Z) (k₂ := k₂) (k₁ := k₁) (l := l) hl x y = A₁.μ₂ hl x y) ∧
        (∀ X, A₀.e X = A₁.e X) ∧
        (T₀.Y₀ = T₁.Y₀ ∧ T₀.Y₁ = T₁.Y₁ ∧ T₀.Y₂ = T₁.Y₂) ∧
        (∀ W X Y Z k₃ k₂ k₁ l hl x₃ x₂ x₁,
          A₀.μ₃ (W := W) (X := X) (Y := Y) (Z := Z) (k₃ := k₃) (k₂ := k₂) (k₁ := k₁) (l := l) hl x₃ x₂ x₁ = 0) ∧
        (∃ W X Y Z k₃ k₂ k₁ l hl x₃ x₂ x₁,
          A₁.μ₃ (W := W) (X := X) (Y := Y) (Z := Z) (k₃ := k₃) (k₂ := k₂) (k₁ := k₁) (l := l) hl x₃ x₂ x₁ ≠ 0) ∧
        ¬ IsQuasiIsoOnCone A₀ T₀ ∧
        IsQuasiIsoOnCone A₁ T₁ := by
  refine ⟨Fin 3, HomT R, fun _ _ _ => inferInstance, fun _ _ _ => inferInstance,
    mkCat 0, mkCat 1, tri 0, tri 1, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl,
    fun _ => rfl, ⟨rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intros
    apply ext'
    simp [mkCat, mu3, get_mk, get_zero, κ3]
  · refine ⟨0, 1, 2, 0, 1, 0, 0, 0, by norm_num, mk 1, mk 1, mk 1, ?_⟩
    intro h
    have := congrArg get h
    simp [mkCat, mu3, get_mk, get_zero, κ3, allowedB] at this
  · intro h
    obtain ⟨c, -, b, hb⟩ := (h 2 0).1 (mk 1) rfl
    have := congrArg get hb
    simp [coneMap, mkCat, mu2, mu3, get_mk, get_sub, get_add, get_zero, κ2, κ3, allowedB,
      tri] at this
    simp only [get] at this
    split_ifs at this with hh
    · have h2 : (0 : R) + 0 + 0 - 1 = 0 := this
      simp at h2
    · exact hh rfl
  · refine (part2_all (mkCat 1) (tri 1) ⟨0, ?_⟩ ⟨0, ?_⟩ ⟨0, ?_⟩).1 <;>
    · apply ext'
      simp [massey0, massey1, massey2, mkCat, mu2, mu3, get_mk, get_sub, get_add, get_zero,
        κ2, κ3, allowedB, tri]
      simp only [get]
      split_ifs
      · change (0 : R) + 0 + 1 - 1 = 0
        ring
      · rfl

end OMA.X503.Ex

theorem OMA.solution : type_of% @OMA.S_mo_503900.main := by
  refine ⟨?_, ?_, OMA.X503.Ex.part3⟩
  · intro R _ Ob Hom _ _ A T
    exact ⟨fun X k c => OMA.X503.part1_i A T X k c, fun X k c => OMA.X503.part1_ii A T X k c,
      fun X k a₂ => OMA.X503.part1_iii A T X k a₂, OMA.X503.massey0_cocycle A T,
      OMA.X503.massey1_cocycle A T, OMA.X503.massey2_cocycle A T⟩
  · intro R _ Ob Hom _ _ A T hM0 hM1 hM2
    exact OMA.X503.part2_all A T hM0 hM1 hM2
