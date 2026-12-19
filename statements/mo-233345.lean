import Mathlib

/-!
# Irreducible representations in BGG category O over a direct sum of gl(m|n)

Formalization of MathOverflow question 233345:
Let g = ⨁_{i=1}^k gl(m_i | n_i) be a finite direct sum of complex general linear
Lie superalgebras with standard Cartan subalgebra h = ⨁_{i=1}^k h_i.
We state that:
1. For any weights lambda_i in h_i* and irreducible highest-weight gl(m_i | n_i)-supermodules
   L(lambda_i), their outer super tensor product L(lambda_1) ⊗ ... ⊗ L(lambda_k) is
   irreducible (and lies in BGG category O with highest weight lambda).
2. Every irreducible object in BGG category O for g is isomorphic to such an outer
   super tensor product L(lambda_1) ⊗ ... ⊗ L(lambda_k).
-/

namespace OMA.S_mo_233345

/-- Index parity on Fin m ⊕ Fin n: even (0) on Fin m, odd (1) on Fin n. -/
def idxParity {m n : ℕ} : Fin m ⊕ Fin n → ZMod 2
  | Sum.inl _ => 0
  | Sum.inr _ => 1

/-- Standard total ordering position on Fin m ⊕ Fin n, placing Fin m before Fin n. -/
def idxPos {m n : ℕ} : Fin m ⊕ Fin n → ℕ
  | Sum.inl i => i.val
  | Sum.inr j => m + j.val

/-- Underlying complex vector space of the general linear Lie superalgebra gl(m|n). -/
abbrev gl (m n : ℕ) : Type :=
  Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ

/-- Projection onto the homogeneous part of parity p in ZMod 2 in gl(m|n). -/
def glPart {m n : ℕ} (p : ZMod 2) (A : gl m n) : gl m n :=
  Matrix.of fun i j => if idxParity i + idxParity j = p then A i j else 0

/-- The Lie superbracket on gl(m|n), extending [A, B] = A B - (-1)^(|A||B|) B A bilinearly. -/
def glBracket {m n : ℕ} (A B : gl m n) : gl m n :=
  (glPart 0 A * glPart 0 B - glPart 0 B * glPart 0 A) +
  (glPart 0 A * glPart 1 B - glPart 1 B * glPart 0 A) +
  (glPart 1 A * glPart 0 B - glPart 0 B * glPart 1 A) +
  (glPart 1 A * glPart 1 B + glPart 1 B * glPart 1 A)

/-- Standard Cartan subalgebra h of gl(m|n) consisting of diagonal matrices (purely even). -/
def glCartan (m n : ℕ) : Submodule ℂ (gl m n) where
  carrier := { A | ∀ i j, i ≠ j → A i j = 0 }
  add_mem' ha hb i j hij := by simp [ha i j hij, hb i j hij]
  zero_mem' _ _ _ := rfl
  smul_mem' _ _ ha i j hij := by simp [ha i j hij]

/-- Standard strictly upper triangular nilpotent subalgebra n+ of gl(m|n). -/
def glUpper (m n : ℕ) : Submodule ℂ (gl m n) where
  carrier := { A | ∀ i j, idxPos j ≤ idxPos i → A i j = 0 }
  add_mem' ha hb i j hij := by simp [ha i j hij, hb i j hij]
  zero_mem' _ _ _ := rfl
  smul_mem' _ _ ha i j hij := by simp [ha i j hij]

/-- Standard strictly lower triangular nilpotent subalgebra n- of gl(m|n). -/
def glLower (m n : ℕ) : Submodule ℂ (gl m n) where
  carrier := { A | ∀ i j, idxPos i ≤ idxPos j → A i j = 0 }
  add_mem' ha hb i j hij := by simp [ha i j hij, hb i j hij]
  zero_mem' _ _ _ := rfl
  smul_mem' _ _ ha i j hij := by simp [ha i j hij]

/-- Finite direct sum Lie superalgebra g = ⨁_{i : Fin k} gl(m i | n i). -/
abbrev DirectSumGL {k : ℕ} (m n : Fin k → ℕ) : Type :=
  ∀ i : Fin k, gl (m i) (n i)

/-- Homogeneous parity projection on the direct sum Lie superalgebra. -/
def dsPart {k : ℕ} {m n : Fin k → ℕ} (p : ZMod 2) (X : DirectSumGL m n) : DirectSumGL m n :=
  fun i => glPart p (X i)

/-- Componentwise Lie superbracket on the direct sum Lie superalgebra. -/
def dsBracket {k : ℕ} {m n : Fin k → ℕ} (X Y : DirectSumGL m n) : DirectSumGL m n :=
  fun i => glBracket (X i) (Y i)

/-- Cartan subalgebra h = ⨁_i h_i of the direct sum. -/
def dsCartan {k : ℕ} (m n : Fin k → ℕ) : Submodule ℂ (DirectSumGL m n) where
  carrier := { X | ∀ i, X i ∈ glCartan (m i) (n i) }
  add_mem' ha hb i := (glCartan (m i) (n i)).add_mem (ha i) (hb i)
  zero_mem' i := (glCartan (m i) (n i)).zero_mem
  smul_mem' c _ ha i := (glCartan (m i) (n i)).smul_mem c (ha i)

/-- Upper triangular nilpotent subalgebra n+ = ⨁_i n+_i of the direct sum. -/
def dsUpper {k : ℕ} (m n : Fin k → ℕ) : Submodule ℂ (DirectSumGL m n) where
  carrier := { X | ∀ i, X i ∈ glUpper (m i) (n i) }
  add_mem' ha hb i := (glUpper (m i) (n i)).add_mem (ha i) (hb i)
  zero_mem' i := (glUpper (m i) (n i)).zero_mem
  smul_mem' c _ ha i := (glUpper (m i) (n i)).smul_mem c (ha i)

/-- Combine weights lambda_i in h_i* into a weight lambda in h* on the direct sum Cartan. -/
def dsWeight {k : ℕ} {m n : Fin k → ℕ}
    (lam : ∀ i : Fin k, glCartan (m i) (n i) →ₗ[ℂ] ℂ) :
    dsCartan m n →ₗ[ℂ] ℂ where
  toFun H := ∑ i : Fin k, lam i ⟨H.1 i, H.2 i⟩
  map_add' H₁ H₂ := by
    have h : ∀ i : Fin k,
        lam i ⟨(H₁ + H₂).1 i, (H₁ + H₂).2 i⟩ =
        lam i ⟨H₁.1 i, H₁.2 i⟩ + lam i ⟨H₂.1 i, H₂.2 i⟩ := fun i => by
      have heq : (⟨(H₁ + H₂).1 i, (H₁ + H₂).2 i⟩ : glCartan (m i) (n i)) =
          ⟨H₁.1 i, H₁.2 i⟩ + ⟨H₂.1 i, H₂.2 i⟩ := rfl
      rw [heq, map_add]
    simp_rw [h, Finset.sum_add_distrib]
  map_smul' c H := by
    have h : ∀ i : Fin k,
        lam i ⟨(c • H).1 i, (c • H).2 i⟩ = c * lam i ⟨H.1 i, H.2 i⟩ := fun i => by
      have heq : (⟨(c • H).1 i, (c • H).2 i⟩ : glCartan (m i) (n i)) =
          c • ⟨H.1 i, H.2 i⟩ := rfl
      rw [heq, map_smul, smul_eq_mul]
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => h i

/-- A Z/2-graded representation (supermodule) of a complex Lie superalgebra
specified by (L, part, bracket). The Z/2-grading is encoded via the parity
involution gradeInv with gradeInv ∘ gradeInv = id (+1 on even, -1 on odd). -/
structure SuperMod {L : Type} [AddCommGroup L] [Module ℂ L]
    (part : ZMod 2 → L → L) (bracket : L → L → L) where
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [module : Module ℂ carrier]
  gradeInv : carrier →ₗ[ℂ] carrier
  gradeInv_comp : gradeInv.comp gradeInv = LinearMap.id
  act : L →ₗ[ℂ] (carrier →ₗ[ℂ] carrier)
  act_even_comm : ∀ X : L, (act (part 0 X)).comp gradeInv = gradeInv.comp (act (part 0 X))
  act_odd_anticomm : ∀ X : L, (act (part 1 X)).comp gradeInv = -(gradeInv.comp (act (part 1 X)))
  act_bracket : ∀ X Y : L, act (bracket X Y) =
    ((act (part 0 X)).comp (act (part 0 Y)) - (act (part 0 Y)).comp (act (part 0 X))) +
    ((act (part 0 X)).comp (act (part 1 Y)) - (act (part 1 Y)).comp (act (part 0 X))) +
    ((act (part 1 X)).comp (act (part 0 Y)) - (act (part 0 Y)).comp (act (part 1 X))) +
    ((act (part 1 X)).comp (act (part 1 Y)) + (act (part 1 Y)).comp (act (part 1 X)))

instance {L : Type} [AddCommGroup L] [Module ℂ L]
    {part : ZMod 2 → L → L} {bracket : L → L → L}
    (M : SuperMod part bracket) : AddCommGroup M.carrier := M.addCommGroup

instance {L : Type} [AddCommGroup L] [Module ℂ L]
    {part : ZMod 2 → L → L} {bracket : L → L → L}
    (M : SuperMod part bracket) : Module ℂ M.carrier := M.module

/-- Supermodule over gl(m|n). -/
abbrev GLSuperMod (m n : ℕ) : Type 1 :=
  SuperMod (@glPart m n) (@glBracket m n)

/-- Supermodule over the direct sum ⨁_{i : Fin k} gl(m i | n i). -/
abbrev DirectSumSuperMod {k : ℕ} (m n : Fin k → ℕ) : Type 1 :=
  SuperMod (@dsPart k m n) (@dsBracket k m n)

/-- A Z/2-graded L-invariant subspace (subsupermodule) of a supermodule. -/
def IsSuperSubmodule {L : Type} [AddCommGroup L] [Module ℂ L]
    {part : ZMod 2 → L → L} {bracket : L → L → L}
    (M : SuperMod part bracket) (W : Submodule ℂ M.carrier) : Prop :=
  (∀ v ∈ W, M.gradeInv v ∈ W) ∧ (∀ X : L, ∀ v ∈ W, M.act X v ∈ W)

/-- Irreducibility (simplicity) of a supermodule: nonzero with no proper nonzero subsupermodules. -/
def IsIrreducible {L : Type} [AddCommGroup L] [Module ℂ L]
    {part : ZMod 2 → L → L} {bracket : L → L → L}
    (M : SuperMod part bracket) : Prop :=
  Nontrivial M.carrier ∧ ∀ W : Submodule ℂ M.carrier, IsSuperSubmodule M W → W = ⊥ ∨ W = ⊤

/-- Even isomorphism of supermodules. -/
structure SuperModIso {L : Type} [AddCommGroup L] [Module ℂ L]
    {part : ZMod 2 → L → L} {bracket : L → L → L}
    (M N : SuperMod part bracket) where
  toLinearEquiv : M.carrier ≃ₗ[ℂ] N.carrier
  map_gradeInv : ∀ v : M.carrier, toLinearEquiv (M.gradeInv v) = N.gradeInv (toLinearEquiv v)
  map_act : ∀ (X : L) (v : M.carrier), toLinearEquiv (M.act X v) = N.act X (toLinearEquiv v)

/-- The h-weight space of weight mu in a supermodule M. -/
def weightSpace {L : Type} [AddCommGroup L] [Module ℂ L]
    {part : ZMod 2 → L → L} {bracket : L → L → L}
    (h : Submodule ℂ L) (M : SuperMod part bracket) (mu : h →ₗ[ℂ] ℂ) :
    Submodule ℂ M.carrier where
  carrier := { v | ∀ H : h, M.act H.1 v = mu H • v }
  add_mem' ha hb H := by rw [map_add, ha H, hb H, smul_add]
  zero_mem' H := by simp
  smul_mem' c v hv H := by rw [map_smul, hv H, smul_comm]

/-- Highest-weight supermodule of highest weight lam: generated by a nonzero homogeneous
weight vector of weight lam annihilated by n+. -/
def IsHighestWeight {L : Type} [AddCommGroup L] [Module ℂ L]
    {part : ZMod 2 → L → L} {bracket : L → L → L}
    (h nPlus : Submodule ℂ L) (M : SuperMod part bracket) (lam : h →ₗ[ℂ] ℂ) : Prop :=
  ∃ v : M.carrier, v ≠ 0 ∧ (M.gradeInv v = v ∨ M.gradeInv v = -v) ∧
    v ∈ weightSpace h M lam ∧
    (∀ X ∈ nPlus, M.act X v = 0) ∧
    (∀ W : Submodule ℂ M.carrier, IsSuperSubmodule M W → v ∈ W → W = ⊤)

/-- BGG category O for (L, h, n+): finitely generated as a supermodule, h-weight-semisimple,
and locally U(n+)-finite. -/
def InCategoryO {L : Type} [AddCommGroup L] [Module ℂ L]
    {part : ZMod 2 → L → L} {bracket : L → L → L}
    (h nPlus : Submodule ℂ L) (M : SuperMod part bracket) : Prop :=
  (∃ S : Finset M.carrier, ∀ W : Submodule ℂ M.carrier,
    IsSuperSubmodule M W → (S : Set M.carrier) ⊆ W → W = ⊤) ∧
  (⨆ mu : h →ₗ[ℂ] ℂ, weightSpace h M mu = ⊤) ∧
  (∀ v : M.carrier, ∃ F : Submodule ℂ M.carrier,
    Module.Finite ℂ F ∧ v ∈ F ∧ ∀ X ∈ nPlus, ∀ w ∈ F, M.act X w ∈ F)

/-- Helper action of the even part of summand i on the k-fold tensor product. -/
noncomputable def outerActEven {k : ℕ} {m n : Fin k → ℕ}
    (M : ∀ i : Fin k, GLSuperMod (m i) (n i)) (i : Fin k) (X : DirectSumGL m n) :
    (PiTensorProduct ℂ fun j : Fin k => (M j).carrier) →ₗ[ℂ]
    (PiTensorProduct ℂ fun j : Fin k => (M j).carrier) :=
  PiTensorProduct.map fun j =>
    if j = i then (M j).act (glPart 0 (X j)) else LinearMap.id

/-- Helper action of the odd part of summand i on the k-fold tensor product
with the super Koszul sign rule. -/
noncomputable def outerActOdd {k : ℕ} {m n : Fin k → ℕ}
    (M : ∀ i : Fin k, GLSuperMod (m i) (n i)) (i : Fin k) (X : DirectSumGL m n) :
    (PiTensorProduct ℂ fun j : Fin k => (M j).carrier) →ₗ[ℂ]
    (PiTensorProduct ℂ fun j : Fin k => (M j).carrier) :=
  PiTensorProduct.map fun j =>
    if j = i then (M j).act (glPart 1 (X j))
    else if j < i then (M j).gradeInv
    else LinearMap.id

/-- Linear action of the direct sum Lie superalgebra on the outer tensor product. -/
noncomputable def outerAct {k : ℕ} {m n : Fin k → ℕ}
    (M : ∀ i : Fin k, GLSuperMod (m i) (n i)) :
    DirectSumGL m n →ₗ[ℂ]
      ((PiTensorProduct ℂ fun j : Fin k => (M j).carrier) →ₗ[ℂ]
       (PiTensorProduct ℂ fun j : Fin k => (M j).carrier)) where
  toFun X := ∑ i : Fin k, (outerActEven M i X + outerActOdd M i X)
  map_add' X Y := by
    have hgl : ∀ {a b : ℕ} (p : ZMod 2) (A B : gl a b),
        glPart p (A + B) = glPart p A + glPart p B := fun p A B => by
      ext r s
      simp only [glPart, Matrix.of_apply, Matrix.add_apply]
      split_ifs <;> simp
    have hsum : ∀ (i : Fin k),
        outerActEven M i (X + Y) = outerActEven M i X + outerActEven M i Y ∧
        outerActOdd M i (X + Y) = outerActOdd M i X + outerActOdd M i Y := by
      intro i
      constructor
      · apply PiTensorProduct.ext
        ext f
        simp only [LinearMap.compMultilinearMap_apply, LinearMap.add_apply,
          outerActEven, PiTensorProduct.map_tprod]
        have h1 : (fun j : Fin k =>
            (if j = i then (M j).act (glPart 0 ((X + Y) j)) else LinearMap.id) (f j)) =
          Function.update (fun j : Fin k =>
            (if j = i then (M j).act (glPart 0 (X j)) else LinearMap.id) (f j))
            i ((M i).act (glPart 0 (X i)) (f i) + (M i).act (glPart 0 (Y i)) (f i)) := by
          funext j
          by_cases hj : j = i
          · subst hj
            simp only [Function.update_self, ↓reduceIte, Pi.add_apply, hgl, map_add,
              LinearMap.add_apply]
          · simp [hj]
        have h2 : Function.update (fun j : Fin k =>
            (if j = i then (M j).act (glPart 0 (X j)) else LinearMap.id) (f j))
            i ((M i).act (glPart 0 (X i)) (f i)) =
          (fun j : Fin k =>
            (if j = i then (M j).act (glPart 0 (X j)) else LinearMap.id) (f j)) := by
          funext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        have h3 : Function.update (fun j : Fin k =>
            (if j = i then (M j).act (glPart 0 (X j)) else LinearMap.id) (f j))
            i ((M i).act (glPart 0 (Y i)) (f i)) =
          (fun j : Fin k =>
            (if j = i then (M j).act (glPart 0 (Y j)) else LinearMap.id) (f j)) := by
          funext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        rw [h1, MultilinearMap.map_update_add, h2, h3]
      · apply PiTensorProduct.ext
        ext f
        simp only [LinearMap.compMultilinearMap_apply, LinearMap.add_apply,
          outerActOdd, PiTensorProduct.map_tprod]
        have h1 : (fun j : Fin k =>
            (if j = i then (M j).act (glPart 1 ((X + Y) j))
             else if j < i then (M j).gradeInv else LinearMap.id) (f j)) =
          Function.update (fun j : Fin k =>
            (if j = i then (M j).act (glPart 1 (X j))
             else if j < i then (M j).gradeInv else LinearMap.id) (f j))
            i ((M i).act (glPart 1 (X i)) (f i) + (M i).act (glPart 1 (Y i)) (f i)) := by
          funext j
          by_cases hj : j = i
          · subst hj
            simp only [Function.update_self, ↓reduceIte, Pi.add_apply, hgl, map_add,
              LinearMap.add_apply]
          · simp [hj]
        have h2 : Function.update (fun j : Fin k =>
            (if j = i then (M j).act (glPart 1 (X j))
             else if j < i then (M j).gradeInv else LinearMap.id) (f j))
            i ((M i).act (glPart 1 (X i)) (f i)) =
          (fun j : Fin k =>
            (if j = i then (M j).act (glPart 1 (X j))
             else if j < i then (M j).gradeInv else LinearMap.id) (f j)) := by
          funext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        have h3 : Function.update (fun j : Fin k =>
            (if j = i then (M j).act (glPart 1 (X j))
             else if j < i then (M j).gradeInv else LinearMap.id) (f j))
            i ((M i).act (glPart 1 (Y i)) (f i)) =
          (fun j : Fin k =>
            (if j = i then (M j).act (glPart 1 (Y j))
             else if j < i then (M j).gradeInv else LinearMap.id) (f j)) := by
          funext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        rw [h1, MultilinearMap.map_update_add, h2, h3]
    simp_rw [fun i => (hsum i).1, fun i => (hsum i).2, Finset.sum_add_distrib]
    abel
  map_smul' c X := by
    have hgl : ∀ {a b : ℕ} (p : ZMod 2) (A : gl a b),
        glPart p (c • A) = c • glPart p A := fun p A => by
      ext r s
      simp only [glPart, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    have hsmul : ∀ (i : Fin k),
        outerActEven M i (c • X) = c • outerActEven M i X ∧
        outerActOdd M i (c • X) = c • outerActOdd M i X := by
      intro i
      constructor
      · apply PiTensorProduct.ext
        ext f
        simp only [LinearMap.compMultilinearMap_apply, LinearMap.smul_apply,
          outerActEven, PiTensorProduct.map_tprod]
        have h1 : (fun j : Fin k =>
            (if j = i then (M j).act (glPart 0 ((c • X) j)) else LinearMap.id) (f j)) =
          Function.update (fun j : Fin k =>
            (if j = i then (M j).act (glPart 0 (X j)) else LinearMap.id) (f j))
            i (c • (M i).act (glPart 0 (X i)) (f i)) := by
          funext j
          by_cases hj : j = i
          · subst hj
            simp only [Function.update_self, ↓reduceIte, Pi.smul_apply, hgl, map_smul,
              LinearMap.smul_apply]
          · simp [hj]
        have h2 : Function.update (fun j : Fin k =>
            (if j = i then (M j).act (glPart 0 (X j)) else LinearMap.id) (f j))
            i ((M i).act (glPart 0 (X i)) (f i)) =
          (fun j : Fin k =>
            (if j = i then (M j).act (glPart 0 (X j)) else LinearMap.id) (f j)) := by
          funext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        rw [h1, MultilinearMap.map_update_smul, h2]
      · apply PiTensorProduct.ext
        ext f
        simp only [LinearMap.compMultilinearMap_apply, LinearMap.smul_apply,
          outerActOdd, PiTensorProduct.map_tprod]
        have h1 : (fun j : Fin k =>
            (if j = i then (M j).act (glPart 1 ((c • X) j))
             else if j < i then (M j).gradeInv else LinearMap.id) (f j)) =
          Function.update (fun j : Fin k =>
            (if j = i then (M j).act (glPart 1 (X j))
             else if j < i then (M j).gradeInv else LinearMap.id) (f j))
            i (c • (M i).act (glPart 1 (X i)) (f i)) := by
          funext j
          by_cases hj : j = i
          · subst hj
            simp only [Function.update_self, ↓reduceIte, Pi.smul_apply, hgl, map_smul,
              LinearMap.smul_apply]
          · simp [hj]
        have h2 : Function.update (fun j : Fin k =>
            (if j = i then (M j).act (glPart 1 (X j))
             else if j < i then (M j).gradeInv else LinearMap.id) (f j))
            i ((M i).act (glPart 1 (X i)) (f i)) =
          (fun j : Fin k =>
            (if j = i then (M j).act (glPart 1 (X j))
             else if j < i then (M j).gradeInv else LinearMap.id) (f j)) := by
          funext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        rw [h1, MultilinearMap.map_update_smul, h2]
    simp only [RingHom.id_apply]
    simp_rw [fun i => (hsmul i).1, fun i => (hsmul i).2, ← smul_add, ← Finset.smul_sum]

/-- Outer super tensor product L_1 ⊗ ... ⊗ L_k as a supermodule over ⨁_i gl(m_i | n_i),
with the super Koszul sign rule. -/
noncomputable def outerTensor {k : ℕ} {m n : Fin k → ℕ}
    (M : ∀ i : Fin k, GLSuperMod (m i) (n i)) : DirectSumSuperMod m n where
  carrier := PiTensorProduct ℂ fun i : Fin k => (M i).carrier
  addCommGroup := inferInstance
  module := inferInstance
  gradeInv := PiTensorProduct.map fun i => (M i).gradeInv
  gradeInv_comp := by
    rw [← PiTensorProduct.map_comp]
    apply PiTensorProduct.ext
    ext f
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.id_apply, PiTensorProduct.map_tprod]
    congr 1
    funext i
    exact LinearMap.ext_iff.mp (M i).gradeInv_comp (f i)
  act := outerAct M
  act_even_comm := by
    intro X
    have h00 : ∀ {a b : ℕ} (A : gl a b), glPart 0 (glPart 0 A) = glPart 0 A := fun A => by
      ext r s; simp only [glPart, Matrix.of_apply]; split_ifs <;> simp
    have h10 : ∀ {a b : ℕ} (A : gl a b), glPart 1 (glPart 0 A) = 0 := fun A => by
      ext r s
      simp only [glPart, Matrix.of_apply, Matrix.zero_apply]
      split_ifs with h1 h2
      · exfalso; rw [h1] at h2; exact absurd h2 (by decide)
      · rfl
      · rfl
    have hzero : ∀ (i : Fin k), outerActOdd M i (dsPart 0 X) = 0 := fun i => by
      apply PiTensorProduct.ext; ext f
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.zero_apply,
        outerActOdd, dsPart, PiTensorProduct.map_tprod]
      apply MultilinearMap.map_coord_zero _ i
      simp [h10]
    have hev : ∀ (i : Fin k), outerActEven M i (dsPart 0 X) = outerActEven M i X := fun i => by
      simp [outerActEven, dsPart, h00]
    have hsum_comp : ∀ (f : Fin k → (PiTensorProduct ℂ fun r : Fin k => (M r).carrier) →ₗ[ℂ]
        (PiTensorProduct ℂ fun r : Fin k => (M r).carrier))
        (g : (PiTensorProduct ℂ fun r : Fin k => (M r).carrier) →ₗ[ℂ]
        (PiTensorProduct ℂ fun r : Fin k => (M r).carrier)),
        (∑ i : Fin k, f i).comp g = ∑ i : Fin k, (f i).comp g := fun f g => by
      ext x; simp
    have hcomp_sum : ∀ (g : (PiTensorProduct ℂ fun r : Fin k => (M r).carrier) →ₗ[ℂ]
        (PiTensorProduct ℂ fun r : Fin k => (M r).carrier))
        (f : Fin k → (PiTensorProduct ℂ fun r : Fin k => (M r).carrier) →ₗ[ℂ]
        (PiTensorProduct ℂ fun r : Fin k => (M r).carrier)),
        g.comp (∑ i : Fin k, f i) = ∑ i : Fin k, g.comp (f i) := fun g f => by
      ext x; simp
    change (∑ i : Fin k, (outerActEven M i (dsPart 0 X) + outerActOdd M i (dsPart 0 X))).comp _ =
      (PiTensorProduct.map fun i => (M i).gradeInv).comp
        (∑ i : Fin k, (outerActEven M i (dsPart 0 X) + outerActOdd M i (dsPart 0 X)))
    simp_rw [hzero, add_zero, hev]
    rw [hsum_comp, hcomp_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [outerActEven, ← PiTensorProduct.map_comp]
    congr 1; funext j
    by_cases hj : j = i
    · subst hj; simp [(M j).act_even_comm (X j)]
    · simp [hj]
  act_odd_anticomm := by
    intro X
    have h11 : ∀ {a b : ℕ} (A : gl a b), glPart 1 (glPart 1 A) = glPart 1 A := fun A => by
      ext r s; simp only [glPart, Matrix.of_apply]; split_ifs <;> simp
    have h01 : ∀ {a b : ℕ} (A : gl a b), glPart 0 (glPart 1 A) = 0 := fun A => by
      ext r s
      simp only [glPart, Matrix.of_apply, Matrix.zero_apply]
      split_ifs with h1 h2
      · exfalso; rw [h1] at h2; exact absurd h2 (by decide)
      · rfl
      · rfl
    have hzero : ∀ (i : Fin k), outerActEven M i (dsPart 1 X) = 0 := fun i => by
      apply PiTensorProduct.ext; ext f
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.zero_apply,
        outerActEven, dsPart, PiTensorProduct.map_tprod]
      apply MultilinearMap.map_coord_zero _ i
      simp [h01]
    have hodd : ∀ (i : Fin k), outerActOdd M i (dsPart 1 X) = outerActOdd M i X := fun i => by
      simp [outerActOdd, dsPart, h11]
    have hsum_comp : ∀ (f : Fin k → (PiTensorProduct ℂ fun r : Fin k => (M r).carrier) →ₗ[ℂ]
        (PiTensorProduct ℂ fun r : Fin k => (M r).carrier))
        (g : (PiTensorProduct ℂ fun r : Fin k => (M r).carrier) →ₗ[ℂ]
        (PiTensorProduct ℂ fun r : Fin k => (M r).carrier)),
        (∑ i : Fin k, f i).comp g = ∑ i : Fin k, (f i).comp g := fun f g => by
      ext x; simp
    have hcomp_sum : ∀ (g : (PiTensorProduct ℂ fun r : Fin k => (M r).carrier) →ₗ[ℂ]
        (PiTensorProduct ℂ fun r : Fin k => (M r).carrier))
        (f : Fin k → (PiTensorProduct ℂ fun r : Fin k => (M r).carrier) →ₗ[ℂ]
        (PiTensorProduct ℂ fun r : Fin k => (M r).carrier)),
        g.comp (∑ i : Fin k, f i) = ∑ i : Fin k, g.comp (f i) := fun g f => by
      ext x; simp
    change (∑ i : Fin k, (outerActEven M i (dsPart 1 X) + outerActOdd M i (dsPart 1 X))).comp _ =
      -((PiTensorProduct.map fun i => (M i).gradeInv).comp
        (∑ i : Fin k, (outerActEven M i (dsPart 1 X) + outerActOdd M i (dsPart 1 X))))
    simp_rw [hzero, zero_add, hodd]
    rw [hsum_comp, hcomp_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply PiTensorProduct.ext; ext f
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.neg_apply,
      outerActOdd, PiTensorProduct.map_tprod]
    have h1 : (fun j : Fin k =>
        (if j = i then (M j).act (glPart 1 (X j))
         else if j < i then (M j).gradeInv else LinearMap.id) ((M j).gradeInv (f j))) =
      Function.update (fun j : Fin k =>
        (M j).gradeInv ((if j = i then (M j).act (glPart 1 (X j))
         else if j < i then (M j).gradeInv else LinearMap.id) (f j)))
        i (-((M i).gradeInv ((M i).act (glPart 1 (X i)) (f i)))) := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self, ↓reduceIte]
        exact LinearMap.ext_iff.mp ((M j).act_odd_anticomm (X j)) (f j)
      · simp only [Function.update_of_ne hj, hj, ↓reduceIte]
        split_ifs <;> simp
    have h2 : Function.update (fun j : Fin k =>
        (M j).gradeInv ((if j = i then (M j).act (glPart 1 (X j))
         else if j < i then (M j).gradeInv else LinearMap.id) (f j)))
        i ((M i).gradeInv ((M i).act (glPart 1 (X i)) (f i))) =
      (fun j : Fin k =>
        (M j).gradeInv ((if j = i then (M j).act (glPart 1 (X j))
         else if j < i then (M j).gradeInv else LinearMap.id) (f j))) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [h1, MultilinearMap.map_update_neg, h2]
  act_bracket := by
    intro X Y
    have h00 : ∀ {a b : ℕ} (A : gl a b), glPart 0 (glPart 0 A) = glPart 0 A := fun A => by
      ext r s; simp only [glPart, Matrix.of_apply]; split_ifs <;> simp
    have h11 : ∀ {a b : ℕ} (A : gl a b), glPart 1 (glPart 1 A) = glPart 1 A := fun A => by
      ext r s; simp only [glPart, Matrix.of_apply]; split_ifs <;> simp
    have h10 : ∀ {a b : ℕ} (A : gl a b), glPart 1 (glPart 0 A) = 0 := fun A => by
      ext r s
      simp only [glPart, Matrix.of_apply, Matrix.zero_apply]
      split_ifs with h1 h2
      · exfalso; rw [h1] at h2; exact absurd h2 (by decide)
      · rfl
      · rfl
    have h01 : ∀ {a b : ℕ} (A : gl a b), glPart 0 (glPart 1 A) = 0 := fun A => by
      ext r s
      simp only [glPart, Matrix.of_apply, Matrix.zero_apply]
      split_ifs with h1 h2
      · exfalso; rw [h1] at h2; exact absurd h2 (by decide)
      · rfl
      · rfl
    have hact0 : ∀ (Z : DirectSumGL m n),
        outerAct M (dsPart 0 Z) = ∑ i : Fin k, outerActEven M i Z := fun Z => by
      change (∑ i : Fin k, (outerActEven M i (dsPart 0 Z) + outerActOdd M i (dsPart 0 Z))) = _
      apply Finset.sum_congr rfl; intro i _
      have hz : outerActOdd M i (dsPart 0 Z) = 0 := by
        apply PiTensorProduct.ext; ext f
        simp only [LinearMap.compMultilinearMap_apply, LinearMap.zero_apply,
          outerActOdd, dsPart, PiTensorProduct.map_tprod]
        exact MultilinearMap.map_coord_zero _ i (by simp [h10])
      simp [hz, outerActEven, dsPart, h00]
    have hact1 : ∀ (Z : DirectSumGL m n),
        outerAct M (dsPart 1 Z) = ∑ i : Fin k, outerActOdd M i Z := fun Z => by
      change (∑ i : Fin k, (outerActEven M i (dsPart 1 Z) + outerActOdd M i (dsPart 1 Z))) = _
      apply Finset.sum_congr rfl; intro i _
      have hz : outerActEven M i (dsPart 1 Z) = 0 := by
        apply PiTensorProduct.ext; ext f
        simp only [LinearMap.compMultilinearMap_apply, LinearMap.zero_apply,
          outerActEven, dsPart, PiTensorProduct.map_tprod]
        exact MultilinearMap.map_coord_zero _ i (by simp [h01])
      simp [hz, outerActOdd, dsPart, h11]
    have hmul_par : ∀ {a b : ℕ} (p q r : ZMod 2) (A B : gl a b),
        p + q = r → glPart r (glPart p A * glPart q B) = glPart p A * glPart q B := fun p q r A B hpq => by
      ext u v
      simp only [glPart, Matrix.of_apply, Matrix.mul_apply]
      split_ifs with huv
      · rfl
      · symm
        apply Finset.sum_eq_zero
        intro t _
        split_ifs with hut htv
        · exfalso; apply huv
          have h2 : idxParity t + idxParity t = 0 := by cases t <;> (simp [idxParity]; try decide)
          have hsum : idxParity u + idxParity v = (idxParity u + idxParity t) + (idxParity t + idxParity v) := by
            calc idxParity u + idxParity v
                = idxParity u + 0 + idxParity v := by simp
              _ = idxParity u + (idxParity t + idxParity t) + idxParity v := by rw [h2]
              _ = (idxParity u + idxParity t) + (idxParity t + idxParity v) := by ring
          rw [hsum, hut, htv, hpq]
        · simp
        · simp
        · simp
    have hmul_other : ∀ {a b : ℕ} (p q r : ZMod 2) (A B : gl a b),
        p + q ≠ r → glPart r (glPart p A * glPart q B) = 0 := fun p q r A B hne => by
      ext u v
      simp only [glPart, Matrix.of_apply, Matrix.mul_apply, Matrix.zero_apply]
      split_ifs with huv
      · apply Finset.sum_eq_zero
        intro t _
        split_ifs with hut htv
        · exfalso; apply hne
          have h2 : idxParity t + idxParity t = 0 := by cases t <;> (simp [idxParity]; try decide)
          have hsum : idxParity u + idxParity v = (idxParity u + idxParity t) + (idxParity t + idxParity v) := by
            calc idxParity u + idxParity v
                = idxParity u + 0 + idxParity v := by simp
              _ = idxParity u + (idxParity t + idxParity t) + idxParity v := by rw [h2]
              _ = (idxParity u + idxParity t) + (idxParity t + idxParity v) := by ring
          rw [← hut, ← htv, ← hsum, huv]
        · simp
        · simp
        · simp
      · rfl
    have hgl_add : ∀ {a b : ℕ} (p : ZMod 2) (A B : gl a b),
        glPart p (A + B) = glPart p A + glPart p B := fun p A B => by
      ext r s; simp only [glPart, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
    have hgl_sub : ∀ {a b : ℕ} (p : ZMod 2) (A B : gl a b),
        glPart p (A - B) = glPart p A - glPart p B := fun p A B => by
      ext r s; simp only [glPart, Matrix.of_apply, Matrix.sub_apply]; split_ifs <;> simp
    have hbr0 : ∀ {a b : ℕ} (A B : gl a b),
        glPart 0 (glBracket A B) =
          (glPart 0 A * glPart 0 B - glPart 0 B * glPart 0 A) +
          (glPart 1 A * glPart 1 B + glPart 1 B * glPart 1 A) := fun A B => by
      simp only [glBracket, hgl_add, hgl_sub]
      rw [hmul_par 0 0 0 A B (by decide), hmul_par 0 0 0 B A (by decide),
          hmul_other 0 1 0 A B (by decide), hmul_other 1 0 0 B A (by decide),
          hmul_other 1 0 0 A B (by decide), hmul_other 0 1 0 B A (by decide),
          hmul_par 1 1 0 A B (by decide), hmul_par 1 1 0 B A (by decide)]
      simp
    have hbr1 : ∀ {a b : ℕ} (A B : gl a b),
        glPart 1 (glBracket A B) =
          (glPart 0 A * glPart 1 B - glPart 1 B * glPart 0 A) +
          (glPart 1 A * glPart 0 B - glPart 0 B * glPart 1 A) := fun A B => by
      simp only [glBracket, hgl_add, hgl_sub]
      rw [hmul_other 0 0 1 A B (by decide), hmul_other 0 0 1 B A (by decide),
          hmul_par 0 1 1 A B (by decide), hmul_par 1 0 1 B A (by decide),
          hmul_par 1 0 1 A B (by decide), hmul_par 0 1 1 B A (by decide),
          hmul_other 1 1 1 A B (by decide), hmul_other 1 1 1 B A (by decide)]
      simp
    have hMbr0 : ∀ (i : Fin k),
        (M i).act (glPart 0 (glBracket (X i) (Y i))) =
          ((M i).act (glPart 0 (X i))).comp ((M i).act (glPart 0 (Y i))) -
          ((M i).act (glPart 0 (Y i))).comp ((M i).act (glPart 0 (X i))) +
          (((M i).act (glPart 1 (X i))).comp ((M i).act (glPart 1 (Y i))) +
           ((M i).act (glPart 1 (Y i))).comp ((M i).act (glPart 1 (X i)))) := fun i => by
      have he : glPart 0 (glBracket (X i) (Y i)) =
          glBracket (glPart 0 (X i)) (glPart 0 (Y i)) +
          glBracket (glPart 1 (X i)) (glPart 1 (Y i)) := by
        rw [hbr0]; simp only [glBracket, h00, h11, h10, h01, zero_mul, mul_zero, sub_self,
          add_zero, zero_add]
      rw [he, map_add, (M i).act_bracket, (M i).act_bracket]
      simp [h00, h11, h10, h01]
    have hMbr1 : ∀ (i : Fin k),
        (M i).act (glPart 1 (glBracket (X i) (Y i))) =
          ((M i).act (glPart 0 (X i))).comp ((M i).act (glPart 1 (Y i))) -
          ((M i).act (glPart 1 (Y i))).comp ((M i).act (glPart 0 (X i))) +
          (((M i).act (glPart 1 (X i))).comp ((M i).act (glPart 0 (Y i))) -
           ((M i).act (glPart 0 (Y i))).comp ((M i).act (glPart 1 (X i)))) := fun i => by
      have ho : glPart 1 (glBracket (X i) (Y i)) =
          glBracket (glPart 0 (X i)) (glPart 1 (Y i)) +
          glBracket (glPart 1 (X i)) (glPart 0 (Y i)) := by
        rw [hbr1]; simp only [glBracket, h00, h11, h10, h01, zero_mul, mul_zero, sub_self,
          add_zero, zero_add]
      rw [ho, map_add, (M i).act_bracket, (M i).act_bracket]
      simp [h00, h11, h10, h01]
    have hee_ne : ∀ i j : Fin k, i ≠ j →
        (outerActEven M i X).comp (outerActEven M j Y) =
        (outerActEven M j Y).comp (outerActEven M i X) := fun i j hij => by
      simp only [outerActEven, ← PiTensorProduct.map_comp]
      congr 1; funext r
      by_cases hri : r = i <;> by_cases hrj : r = j
      · exact absurd (hri.symm.trans hrj) hij
      · subst hri; simp [hij]
      · subst hrj; simp [hij.symm]
      · simp [hri, hrj]
    have heo_ne : ∀ i j : Fin k, i ≠ j →
        (outerActEven M i X).comp (outerActOdd M j Y) =
        (outerActOdd M j Y).comp (outerActEven M i X) := fun i j hij => by
      simp only [outerActEven, outerActOdd, ← PiTensorProduct.map_comp]
      congr 1; funext r
      by_cases hri : r = i <;> by_cases hrj : r = j
      · exact absurd (hri.symm.trans hrj) hij
      · subst hri; simp only [↓reduceIte, hrj]
        split_ifs
        · exact (M r).act_even_comm (X r)
        · simp
      · subst hrj; simp [hij.symm]
      · simp [hri, hrj]
    have hoe_ne : ∀ i j : Fin k, i ≠ j →
        (outerActOdd M i X).comp (outerActEven M j Y) =
        (outerActEven M j Y).comp (outerActOdd M i X) := fun i j hij => by
      simp only [outerActEven, outerActOdd, ← PiTensorProduct.map_comp]
      congr 1; funext r
      by_cases hri : r = i <;> by_cases hrj : r = j
      · exact absurd (hri.symm.trans hrj) hij
      · subst hri; simp [hij]
      · subst hrj; simp only [hri, ↓reduceIte]
        split_ifs
        · exact ((M r).act_even_comm (Y r)).symm
        · simp
      · simp [hri, hrj]
    have hoo_lt : ∀ (i j : Fin k), i < j → ∀ (A B : DirectSumGL m n),
        (outerActOdd M i A).comp (outerActOdd M j B) +
        (outerActOdd M j B).comp (outerActOdd M i A) = 0 := fun i j hlt A B => by
      apply eq_neg_iff_add_eq_zero.mp
      apply PiTensorProduct.ext; ext f
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.neg_apply,
        outerActOdd, PiTensorProduct.map_tprod]
      have h1 : (fun r : Fin k =>
          (if r = i then (M r).act (glPart 1 (A r))
           else if r < i then (M r).gradeInv else LinearMap.id)
          ((if r = j then (M r).act (glPart 1 (B r))
            else if r < j then (M r).gradeInv else LinearMap.id) (f r))) =
        Function.update (fun r : Fin k =>
          (if r = j then (M r).act (glPart 1 (B r))
           else if r < j then (M r).gradeInv else LinearMap.id)
          ((if r = i then (M r).act (glPart 1 (A r))
            else if r < i then (M r).gradeInv else LinearMap.id) (f r)))
          i (-((M i).gradeInv ((M i).act (glPart 1 (A i)) (f i)))) := by
        funext r
        by_cases hri : r = i
        · subst hri
          simp only [Function.update_self, ↓reduceIte, ne_of_lt hlt, hlt]
          exact LinearMap.ext_iff.mp ((M r).act_odd_anticomm (A r)) (f r)
        · simp only [Function.update_of_ne hri, hri, ↓reduceIte]
          by_cases hrj : r = j
          · subst hrj; simp [not_lt.mpr (le_of_lt hlt)]
          · simp only [hrj, ↓reduceIte]
            split_ifs <;> simp
      have h2 : Function.update (fun r : Fin k =>
          (if r = j then (M r).act (glPart 1 (B r))
           else if r < j then (M r).gradeInv else LinearMap.id)
          ((if r = i then (M r).act (glPart 1 (A r))
            else if r < i then (M r).gradeInv else LinearMap.id) (f r)))
          i ((M i).gradeInv ((M i).act (glPart 1 (A i)) (f i))) =
        (fun r : Fin k =>
          (if r = j then (M r).act (glPart 1 (B r))
           else if r < j then (M r).gradeInv else LinearMap.id)
          ((if r = i then (M r).act (glPart 1 (A r))
            else if r < i then (M r).gradeInv else LinearMap.id) (f r))) := by
        funext r
        by_cases hri : r = i
        · subst hri; simp [ne_of_lt hlt, hlt]
        · simp [hri]
      rw [h1, MultilinearMap.map_update_neg, h2]
    have hoo_ne : ∀ i j : Fin k, i ≠ j →
        (outerActOdd M i X).comp (outerActOdd M j Y) +
        (outerActOdd M j Y).comp (outerActOdd M i X) = 0 := fun i j hij => by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hoo_lt i j hlt X Y
      · rw [add_comm]; exact hoo_lt j i hgt Y X
    have hcoord_add : ∀ (i : Fin k)
        (g a b : ∀ r : Fin k, (M r).carrier →ₗ[ℂ] (M r).carrier),
        PiTensorProduct.map (fun r => if r = i then a r + b r else g r) =
        PiTensorProduct.map (fun r => if r = i then a r else g r) +
        PiTensorProduct.map (fun r => if r = i then b r else g r) := fun i g a b => by
      apply PiTensorProduct.ext; ext f
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.add_apply, PiTensorProduct.map_tprod]
      have h1 : (fun r => (if r = i then a r + b r else g r) (f r)) =
          Function.update (fun r => g r (f r)) i (a i (f i) + b i (f i)) := by
        funext r; by_cases hr : r = i
        · subst hr; simp
        · simp [hr]
      have h2 : (fun r => (if r = i then a r else g r) (f r)) =
          Function.update (fun r => g r (f r)) i (a i (f i)) := by
        funext r; by_cases hr : r = i
        · subst hr; simp
        · simp [hr]
      have h3 : (fun r => (if r = i then b r else g r) (f r)) =
          Function.update (fun r => g r (f r)) i (b i (f i)) := by
        funext r; by_cases hr : r = i
        · subst hr; simp
        · simp [hr]
      rw [h1, h2, h3, MultilinearMap.map_update_add]
    have hcoord_sub : ∀ (i : Fin k)
        (g a b : ∀ r : Fin k, (M r).carrier →ₗ[ℂ] (M r).carrier),
        PiTensorProduct.map (fun r => if r = i then a r - b r else g r) =
        PiTensorProduct.map (fun r => if r = i then a r else g r) -
        PiTensorProduct.map (fun r => if r = i then b r else g r) := fun i g a b => by
      apply PiTensorProduct.ext; ext f
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.sub_apply, PiTensorProduct.map_tprod]
      have h1 : (fun r => (if r = i then a r - b r else g r) (f r)) =
          Function.update (fun r => g r (f r)) i (a i (f i) - b i (f i)) := by
        funext r; by_cases hr : r = i
        · subst hr; simp
        · simp [hr]
      have h2 : (fun r => (if r = i then a r else g r) (f r)) =
          Function.update (fun r => g r (f r)) i (a i (f i)) := by
        funext r; by_cases hr : r = i
        · subst hr; simp
        · simp [hr]
      have h3 : (fun r => (if r = i then b r else g r) (f r)) =
          Function.update (fun r => g r (f r)) i (b i (f i)) := by
        funext r; by_cases hr : r = i
        · subst hr; simp
        · simp [hr]
      rw [h1, h2, h3, MultilinearMap.map_update_sub]
    have hdiag0 : ∀ (i : Fin k),
        outerActEven M i (dsBracket X Y) =
          ((outerActEven M i X).comp (outerActEven M i Y) -
           (outerActEven M i Y).comp (outerActEven M i X)) +
          ((outerActOdd M i X).comp (outerActOdd M i Y) +
           (outerActOdd M i Y).comp (outerActOdd M i X)) := fun i => by
      let a1 : ∀ r : Fin k, (M r).carrier →ₗ[ℂ] (M r).carrier :=
        fun r => ((M r).act (glPart 0 (X r))).comp ((M r).act (glPart 0 (Y r)))
      let a2 : ∀ r : Fin k, (M r).carrier →ₗ[ℂ] (M r).carrier :=
        fun r => ((M r).act (glPart 0 (Y r))).comp ((M r).act (glPart 0 (X r)))
      let b1 : ∀ r : Fin k, (M r).carrier →ₗ[ℂ] (M r).carrier :=
        fun r => ((M r).act (glPart 1 (X r))).comp ((M r).act (glPart 1 (Y r)))
      let b2 : ∀ r : Fin k, (M r).carrier →ₗ[ℂ] (M r).carrier :=
        fun r => ((M r).act (glPart 1 (Y r))).comp ((M r).act (glPart 1 (X r)))
      have he : outerActEven M i (dsBracket X Y) =
          PiTensorProduct.map (fun r => if r = i then (a1 r - a2 r) + (b1 r + b2 r) else LinearMap.id) := by
        simp only [outerActEven, dsBracket, a1, a2, b1, b2]
        congr 1; funext r
        by_cases hr : r = i
        · subst hr; simp [hMbr0 r]
        · simp [hr]
      rw [he, hcoord_add i (fun _ => LinearMap.id) (fun r => a1 r - a2 r) (fun r => b1 r + b2 r),
          hcoord_sub i (fun _ => LinearMap.id) a1 a2,
          hcoord_add i (fun _ => LinearMap.id) b1 b2]
      congr 1
      · congr 1
        · simp only [outerActEven, ← PiTensorProduct.map_comp, a1]
          congr 1; funext r; by_cases hr : r = i
          · subst hr; simp
          · simp [hr]
        · simp only [outerActEven, ← PiTensorProduct.map_comp, a2]
          congr 1; funext r; by_cases hr : r = i
          · subst hr; simp
          · simp [hr]
      · congr 1
        · simp only [outerActOdd, ← PiTensorProduct.map_comp, b1]
          congr 1; funext r; by_cases hr : r = i
          · subst hr; simp
          · simp only [hr, ↓reduceIte]; split_ifs
            · exact (M r).gradeInv_comp.symm
            · simp
        · simp only [outerActOdd, ← PiTensorProduct.map_comp, b2]
          congr 1; funext r; by_cases hr : r = i
          · subst hr; simp
          · simp only [hr, ↓reduceIte]; split_ifs
            · exact (M r).gradeInv_comp.symm
            · simp
    have hdiag1 : ∀ (i : Fin k),
        outerActOdd M i (dsBracket X Y) =
          ((outerActEven M i X).comp (outerActOdd M i Y) -
           (outerActOdd M i Y).comp (outerActEven M i X)) +
          ((outerActOdd M i X).comp (outerActEven M i Y) -
           (outerActEven M i Y).comp (outerActOdd M i X)) := fun i => by
      let g : ∀ r : Fin k, (M r).carrier →ₗ[ℂ] (M r).carrier :=
        fun r => if r < i then (M r).gradeInv else LinearMap.id
      let a1 : ∀ r : Fin k, (M r).carrier →ₗ[ℂ] (M r).carrier :=
        fun r => ((M r).act (glPart 0 (X r))).comp ((M r).act (glPart 1 (Y r)))
      let a2 : ∀ r : Fin k, (M r).carrier →ₗ[ℂ] (M r).carrier :=
        fun r => ((M r).act (glPart 1 (Y r))).comp ((M r).act (glPart 0 (X r)))
      let b1 : ∀ r : Fin k, (M r).carrier →ₗ[ℂ] (M r).carrier :=
        fun r => ((M r).act (glPart 1 (X r))).comp ((M r).act (glPart 0 (Y r)))
      let b2 : ∀ r : Fin k, (M r).carrier →ₗ[ℂ] (M r).carrier :=
        fun r => ((M r).act (glPart 0 (Y r))).comp ((M r).act (glPart 1 (X r)))
      have ho : outerActOdd M i (dsBracket X Y) =
          PiTensorProduct.map (fun r => if r = i then (a1 r - a2 r) + (b1 r - b2 r) else g r) := by
        simp only [outerActOdd, dsBracket, g, a1, a2, b1, b2]
        congr 1; funext r
        by_cases hr : r = i
        · subst hr; simp [hMbr1 r]
        · simp [hr]
      rw [ho, hcoord_add i g (fun r => a1 r - a2 r) (fun r => b1 r - b2 r),
          hcoord_sub i g a1 a2, hcoord_sub i g b1 b2]
      congr 1
      · congr 1
        · simp only [outerActEven, outerActOdd, ← PiTensorProduct.map_comp, g, a1]
          congr 1; funext r; by_cases hr : r = i
          · subst hr; simp
          · simp only [hr, ↓reduceIte]; split_ifs <;> simp
        · simp only [outerActEven, outerActOdd, ← PiTensorProduct.map_comp, g, a2]
          congr 1; funext r; by_cases hr : r = i
          · subst hr; simp
          · simp only [hr, ↓reduceIte]; split_ifs <;> simp
      · congr 1
        · simp only [outerActEven, outerActOdd, ← PiTensorProduct.map_comp, g, b1]
          congr 1; funext r; by_cases hr : r = i
          · subst hr; simp
          · simp only [hr, ↓reduceIte]; split_ifs <;> simp
        · simp only [outerActEven, outerActOdd, ← PiTensorProduct.map_comp, g, b2]
          congr 1; funext r; by_cases hr : r = i
          · subst hr; simp
          · simp only [hr, ↓reduceIte]; split_ifs <;> simp
    have hsum_comp : ∀ (f : Fin k → (PiTensorProduct ℂ fun r : Fin k => (M r).carrier) →ₗ[ℂ]
        (PiTensorProduct ℂ fun r : Fin k => (M r).carrier))
        (g : (PiTensorProduct ℂ fun r : Fin k => (M r).carrier) →ₗ[ℂ]
        (PiTensorProduct ℂ fun r : Fin k => (M r).carrier)),
        (∑ i : Fin k, f i).comp g = ∑ i : Fin k, (f i).comp g := fun f g => by
      ext x; simp
    have hcomp_sum : ∀ (g : (PiTensorProduct ℂ fun r : Fin k => (M r).carrier) →ₗ[ℂ]
        (PiTensorProduct ℂ fun r : Fin k => (M r).carrier))
        (f : Fin k → (PiTensorProduct ℂ fun r : Fin k => (M r).carrier) →ₗ[ℂ]
        (PiTensorProduct ℂ fun r : Fin k => (M r).carrier)),
        g.comp (∑ i : Fin k, f i) = ∑ i : Fin k, g.comp (f i) := fun g f => by
      ext x; simp
    have hsum_comm : ∀ (f g : Fin k → (PiTensorProduct ℂ fun r : Fin k => (M r).carrier) →ₗ[ℂ]
        (PiTensorProduct ℂ fun r : Fin k => (M r).carrier)),
        (∀ i j, i ≠ j → (f i).comp (g j) = (g j).comp (f i)) →
        (∑ i : Fin k, f i).comp (∑ j : Fin k, g j) -
        (∑ j : Fin k, g j).comp (∑ i : Fin k, f i) =
        ∑ i : Fin k, ((f i).comp (g i) - (g i).comp (f i)) := fun f g hcomm => by
      rw [hsum_comp, hsum_comp]
      simp_rw [hcomp_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j i => (g j).comp (f i)),
          ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · intro j _ hji; rw [hcomm i j hji.symm, sub_self]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hsum_anti : ∀ (f g : Fin k → (PiTensorProduct ℂ fun r : Fin k => (M r).carrier) →ₗ[ℂ]
        (PiTensorProduct ℂ fun r : Fin k => (M r).carrier)),
        (∀ i j, i ≠ j → (f i).comp (g j) + (g j).comp (f i) = 0) →
        (∑ i : Fin k, f i).comp (∑ j : Fin k, g j) +
        (∑ j : Fin k, g j).comp (∑ i : Fin k, f i) =
        ∑ i : Fin k, ((f i).comp (g i) + (g i).comp (f i)) := fun f g hanti => by
      rw [hsum_comp, hsum_comp]
      simp_rw [hcomp_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j i => (g j).comp (f i)),
          ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
      · intro j _ hji; exact hanti i j hji.symm
      · intro hi; exact absurd (Finset.mem_univ i) hi
    change (∑ i : Fin k, (outerActEven M i (dsBracket X Y) + outerActOdd M i (dsBracket X Y))) = _
    simp only [hact0, hact1]
    rw [hsum_comm (fun i => outerActEven M i X) (fun j => outerActEven M j Y) hee_ne,
        hsum_comm (fun i => outerActEven M i X) (fun j => outerActOdd M j Y) heo_ne,
        hsum_comm (fun i => outerActOdd M i X) (fun j => outerActEven M j Y) hoe_ne,
        hsum_anti (fun i => outerActOdd M i X) (fun j => outerActOdd M j Y) hoo_ne]
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [hdiag0 i, hdiag1 i]
    abel

/-- Main theorem for MathOverflow 233345:
For a finite direct sum g = ⨁_{i=1}^k gl(m_i | n_i) (k > 0) with standard Cartan
subalgebra h = ⨁_{i=1}^k h_i and upper nilpotent subalgebra n+ = ⨁_{i=1}^k n+_i:
1. Every outer super tensor product L(lambda_1) ⊗ ... ⊗ L(lambda_k) of irreducible
   highest-weight gl(m_i | n_i)-supermodules is irreducible and lies in BGG category O
   with highest weight lambda.
2. Every irreducible object in BGG category O for g is isomorphic to such an outer
   super tensor product L(lambda_1) ⊗ ... ⊗ L(lambda_k). -/
theorem main :
    ∀ {k : ℕ}, 0 < k → ∀ (m n : Fin k → ℕ),
      (∀ (lam : ∀ i : Fin k, glCartan (m i) (n i) →ₗ[ℂ] ℂ)
         (L : ∀ i : Fin k, GLSuperMod (m i) (n i)),
         (∀ i, IsIrreducible (L i) ∧
               IsHighestWeight (glCartan (m i) (n i)) (glUpper (m i) (n i)) (L i) (lam i)) →
         IsIrreducible (outerTensor L) ∧
         InCategoryO (dsCartan m n) (dsUpper m n) (outerTensor L) ∧
         IsHighestWeight (dsCartan m n) (dsUpper m n) (outerTensor L) (dsWeight lam)) ∧
      (∀ (M : DirectSumSuperMod m n),
         InCategoryO (dsCartan m n) (dsUpper m n) M →
         IsIrreducible M →
         ∃ (lam : ∀ i : Fin k, glCartan (m i) (n i) →ₗ[ℂ] ℂ)
           (L : ∀ i : Fin k, GLSuperMod (m i) (n i)),
           (∀ i, IsIrreducible (L i) ∧
                 InCategoryO (glCartan (m i) (n i)) (glUpper (m i) (n i)) (L i) ∧
                 IsHighestWeight (glCartan (m i) (n i)) (glUpper (m i) (n i)) (L i) (lam i)) ∧
           Nonempty (SuperModIso M (outerTensor L))) := by
  sorry

end OMA.S_mo_233345
