import Mathlib

namespace OMA.S_mo_109620

def splitJ (F : Type*) [Field F] (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) F :=
  Matrix.of fun i j => if (i : ℕ) / 2 = (j : ℕ) / 2 ∧ (i : ℕ) ≠ (j : ℕ) then 1 else 0

def SO2n (F : Type*) [Field F] (n : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin (2 * n)) F) where
  carrier :=
    {M | Matrix.transpose (M : Matrix (Fin (2 * n)) (Fin (2 * n)) F) * splitJ F n *
        (M : Matrix (Fin (2 * n)) (Fin (2 * n)) F) = splitJ F n ∧
      (M : Matrix (Fin (2 * n)) (Fin (2 * n)) F).det = 1}
  one_mem' := by simp
  mul_mem' {A B} hA hB := by
    refine ⟨?_, ?_⟩
    · calc Matrix.transpose ((A * B : Matrix.GeneralLinearGroup (Fin (2 * n)) F) : Matrix _ _ _) *
            splitJ F n * ((A * B : Matrix.GeneralLinearGroup (Fin (2 * n)) F) : Matrix _ _ _)
          = Matrix.transpose (B : Matrix _ _ _) *
              (Matrix.transpose (A : Matrix _ _ _) * splitJ F n * (A : Matrix _ _ _)) *
              (B : Matrix _ _ _) := by
              simp only [Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Matrix.transpose (B : Matrix _ _ _) * splitJ F n * (B : Matrix _ _ _) := by rw [hA.1]
        _ = splitJ F n := hB.1
    · simp only [Units.val_mul, Matrix.det_mul, hA.2, hB.2, one_mul]
  inv_mem' {A} hA := by
    have hinv : (A⁻¹ : Matrix.GeneralLinearGroup (Fin (2 * n)) F).val * A.val = 1 := A.inv_mul
    have hinvT : Matrix.transpose A.val *
        Matrix.transpose (A⁻¹ : Matrix.GeneralLinearGroup (Fin (2 * n)) F).val = 1 := by
      rw [← Matrix.transpose_mul, hinv, Matrix.transpose_one]
    refine ⟨?_, ?_⟩
    · calc Matrix.transpose (A⁻¹ : Matrix.GeneralLinearGroup (Fin (2 * n)) F).val * splitJ F n *
            (A⁻¹ : Matrix.GeneralLinearGroup (Fin (2 * n)) F).val
          = Matrix.transpose (A⁻¹ : Matrix.GeneralLinearGroup (Fin (2 * n)) F).val *
              (Matrix.transpose A.val * splitJ F n * A.val) *
              (A⁻¹ : Matrix.GeneralLinearGroup (Fin (2 * n)) F).val := by rw [hA.1]
        _ = (Matrix.transpose (A⁻¹ : Matrix.GeneralLinearGroup (Fin (2 * n)) F).val *
              Matrix.transpose A.val) * splitJ F n *
              (A.val * (A⁻¹ : Matrix.GeneralLinearGroup (Fin (2 * n)) F).val) := by
              simp only [Matrix.mul_assoc]
        _ = 1 * splitJ F n * 1 := by
              rw [← Matrix.transpose_mul, A.mul_inv, Matrix.transpose_one]
        _ = splitJ F n := by simp
    · have hd : ((A⁻¹ : Matrix.GeneralLinearGroup (Fin (2 * n)) F)).val.det *
          A.val.det = 1 := by
        rw [← Matrix.det_mul, A.inv_mul, Matrix.det_one]
      rw [hA.2, mul_one] at hd; exact hd

instance (F : Type*) [Field F] [TopologicalSpace F] (n : ℕ) :
    TopologicalSpace (SO2n F n) :=
  TopologicalSpace.induced
    (fun M : SO2n F n => ((M.1 : Matrix (Fin (2 * n)) (Fin (2 * n)) F) :
      Fin (2 * n) → Fin (2 * n) → F))
    inferInstance

def ePlus (F : Type*) [Field F] (n : ℕ) (_hn : 1 ≤ n) : Fin (2 * n) → F :=
  fun i => if (i : ℕ) = 2 * n - 2 ∨ (i : ℕ) = 2 * n - 1 then 1 else 0

def SO2nSub (F : Type*) [Field F] (n : ℕ) (hn : 1 ≤ n) : Subgroup (SO2n F n) where
  carrier :=
    {M | Matrix.mulVec (M.1 : Matrix (Fin (2 * n)) (Fin (2 * n)) F) (ePlus F n hn) =
      ePlus F n hn}
  mul_mem' {A B} hA hB := by
    change Matrix.mulVec ((A * B : SO2n F n).1 : Matrix _ _ _) (ePlus F n hn) = ePlus F n hn
    change Matrix.mulVec (A.1 : Matrix _ _ _) (ePlus F n hn) = ePlus F n hn at hA
    change Matrix.mulVec (B.1 : Matrix _ _ _) (ePlus F n hn) = ePlus F n hn at hB
    rw [Subgroup.coe_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hB, hA]
  one_mem' := by
    change Matrix.mulVec ((1 : SO2n F n).1 : Matrix _ _ _) (ePlus F n hn) = ePlus F n hn
    simp
  inv_mem' {A} hA := by
    change Matrix.mulVec ((A⁻¹ : SO2n F n).1.val) (ePlus F n hn) = ePlus F n hn
    change Matrix.mulVec A.1.val (ePlus F n hn) = ePlus F n hn at hA
    have h1 := congrArg (fun v => Matrix.mulVec ((A⁻¹ : SO2n F n).1.val) v) hA
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel,
      Subgroup.coe_one, Units.val_one, Matrix.one_mulVec] at h1
    exact h1.symm

def fixedSubspace {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (K : Subgroup G) : Submodule ℂ V where
  carrier := {v | ∀ k ∈ K, ρ k v = v}
  add_mem' ha hb k hk := by simp [ha k hk, hb k hk]
  zero_mem' k _ := by simp
  smul_mem' c _ hx k hk := by simp [hx k hk]

def IsAdmissible {G : Type*} [Group G] [TopologicalSpace G]
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) : Prop :=
  (∀ v : V, IsOpen {g : G | ρ g v = v}) ∧
    ∀ K : Subgroup G, IsCompact (K : Set G) → IsOpen (K : Set G) →
      FiniteDimensional ℂ (fixedSubspace ρ K)

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [TopologicalSpace F]
      [IsTopologicalRing F] [T2Space F] [LocallyCompactSpace F]
      [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F] [ContinuousSMul ℚ_[p] F]
      (n : ℕ) (hn : 1 ≤ n)
      (V : Type) [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (SO2n F n) V),
      let H := SO2nSub F n hn
      let ρ' : Representation ℂ H V := ρ.comp H.subtype
      ρ.IsIrreducible →
      IsAdmissible ρ →
      ρ'.IsIrreducible →
      IsAdmissible ρ' →
      ∀ (K : Subgroup (SO2n F n)),
        IsCompact (K : Set (SO2n F n)) →
        IsOpen (K : Set (SO2n F n)) →
        Nontrivial (fixedSubspace ρ' (K.subgroupOf H)) →
        Nontrivial (fixedSubspace ρ K) := by
  sorry

end OMA.S_mo_109620
