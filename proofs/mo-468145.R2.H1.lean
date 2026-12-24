import OMAReductions.R_mo_468145_R2
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank

-- Step mo-468145.R2.H1: hypothesis H1 of reduction mo-468145.R2
-- Credit: @scipher888

namespace OMA.P_mo_468145_R2_H1

open scoped BigOperators Matrix

section Basic

variable {K : Type} [Field K]

abbrev M3 (K : Type) := Matrix (Fin 3) (Fin 3) K

/-- Commutator `[A, B] = A * B - B * A`. -/
def comm (A B : M3 K) : M3 K := A * B - B * A

lemma comm_self (A : M3 K) : comm A A = 0 := sub_self _
lemma comm_antisymm (A B : M3 K) : comm A B = -comm B A := by simp [comm]
lemma comm_one_left (B : M3 K) : comm (1 : M3 K) B = 0 := by simp [comm]
lemma comm_one_right (A : M3 K) : comm A (1 : M3 K) = 0 := by simp [comm]
lemma comm_add_left (A₁ A₂ B : M3 K) : comm (A₁ + A₂) B = comm A₁ B + comm A₂ B := by
  simp only [comm, add_mul, mul_add]; abel
lemma comm_add_right (A B₁ B₂ : M3 K) : comm A (B₁ + B₂) = comm A B₁ + comm A B₂ := by
  simp only [comm, add_mul, mul_add]; abel
lemma comm_sub_left (A₁ A₂ B : M3 K) : comm (A₁ - A₂) B = comm A₁ B - comm A₂ B := by
  simp only [comm, sub_mul, mul_sub]; abel
lemma comm_sub_right (A B₁ B₂ : M3 K) : comm A (B₁ - B₂) = comm A B₁ - comm A B₂ := by
  simp only [comm, sub_mul, mul_sub]; abel
lemma comm_smul_left (c : K) (A B : M3 K) : comm (c • A) B = c • comm A B := by
  simp only [comm, smul_mul_assoc, mul_smul_comm, smul_sub]
lemma comm_smul_right (c : K) (A B : M3 K) : comm A (c • B) = c • comm A B := by
  simp only [comm, smul_mul_assoc, mul_smul_comm, smul_sub]
lemma comm_add_scalar_left (c : K) (A B : M3 K) : comm (A + c • 1) B = comm A B := by
  rw [comm_add_left, comm_smul_left, comm_one_left, smul_zero, add_zero]
lemma comm_add_scalar_right (c : K) (A B : M3 K) : comm A (B + c • 1) = comm A B := by
  rw [comm_add_right, comm_smul_right, comm_one_right, smul_zero, add_zero]
lemma comm_anticomm_left (A B : M3 K) : comm A (A * B + B * A) = comm (A ^ 2) B := by
  simp only [comm, sq, mul_add, add_mul, mul_assoc]; abel
lemma comm_anticomm_right (A B : M3 K) : comm B (A * B + B * A) = comm (B ^ 2) A := by
  simp only [comm, sq, mul_add, add_mul, mul_assoc]; abel
lemma comm_sq_sub (A B : M3 K) (β : K) :
    comm A ((B - β • A) ^ 2) = comm A (B ^ 2) - β • comm (A ^ 2) B := by
  have h1 : (B - β • A) ^ 2 = B ^ 2 - β • (A * B + B * A) + (β * β) • A ^ 2 := by
    simp only [sq, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add, smul_smul]
    abel
  rw [h1, comm_add_right, comm_sub_right, comm_smul_right, comm_smul_right,
    comm_anticomm_left]
  have hA : comm A (A ^ 2) = 0 := by simp only [comm, sq, mul_assoc, sub_self]
  rw [hA, smul_zero, add_zero]

/-- The Manin linear fiber submodule at `(A, B)`. -/
def maninSub (A B : M3 K) : Submodule K (M3 K × M3 K) where
  carrier := {Y | A * Y.1 = Y.1 * A ∧ B * Y.2 = Y.2 * B ∧ A * Y.2 - Y.2 * A = Y.1 * B - B * Y.1}
  zero_mem' := by simp
  add_mem' := by
    rintro Y Z ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
    refine ⟨by simp [mul_add, add_mul, h1, k1], by simp [mul_add, add_mul, h2, k2], ?_⟩
    change A * (Y.2 + Z.2) - (Y.2 + Z.2) * A = (Y.1 + Z.1) * B - B * (Y.1 + Z.1)
    have hL : A * (Y.2 + Z.2) - (Y.2 + Z.2) * A = (A * Y.2 - Y.2 * A) + (A * Z.2 - Z.2 * A) := by
      simp only [mul_add, add_mul]; abel
    have hR : (Y.1 + Z.1) * B - B * (Y.1 + Z.1) = (Y.1 * B - B * Y.1) + (Z.1 * B - B * Z.1) := by
      simp only [mul_add, add_mul]; abel
    rw [hL, hR, h3, k3]
  smul_mem' := by
    rintro s Y ⟨h1, h2, h3⟩
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    change A * (s • Y.2) - (s • Y.2) * A = (s • Y.1) * B - B * (s • Y.1)
    rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← smul_sub, ← smul_sub, h3]

lemma span_eq_maninSub (A B : M3 K) :
    Submodule.span K {Y : M3 K × M3 K | A * Y.1 = Y.1 * A ∧ B * Y.2 = Y.2 * B ∧
      A * Y.2 - Y.2 * A = Y.1 * B - B * Y.1} = maninSub A B :=
  Submodule.span_eq (maninSub A B)

noncomputable def mdim (A B : M3 K) : ℕ := Module.finrank K (maninSub A B)

/-- Centralizer submodule of `A` in `M_3(K)`. -/
def cent (A : M3 K) : Submodule K (M3 K) where
  carrier := {C | A * C = C * A}
  zero_mem' := by simp
  add_mem' := by
    intro X Y hX hY
    change A * X = X * A at hX
    change A * Y = Y * A at hY
    change A * (X + Y) = (X + Y) * A
    rw [mul_add, add_mul, hX, hY]
  smul_mem' := by
    intro s X hX
    change A * X = X * A at hX
    change A * (s • X) = (s • X) * A
    rw [mul_smul_comm, smul_mul_assoc, hX]

/-- Polynomial subalgebra `K[A] = span {1, A, A^2}` in `M_3(K)`. -/
def polySub (A : M3 K) : Submodule K (M3 K) :=
  Submodule.span K ({(1 : M3 K), A, A ^ 2} : Set (M3 K))

lemma polySub_le_cent (A : M3 K) : polySub A ≤ cent A := by
  rw [polySub, Submodule.span_le]
  intro X hX
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
  rcases hX with rfl | rfl | rfl
  · simp [cent]
  · simp [cent]
  · simp [cent, sq, mul_assoc]

/-! ### Section 1: Symmetries of `mdim` -/

lemma mdim_symm (A B : M3 K) : mdim A B = mdim B A := by
  unfold mdim
  let e : maninSub A B ≃ₗ[K] maninSub B A :=
    { toFun := fun Y => ⟨(Y.1.2, Y.1.1), ⟨Y.2.2.1, Y.2.1, by
        have h := Y.2.2.2
        calc B * Y.1.1 - Y.1.1 * B = -(Y.1.1 * B - B * Y.1.1) := by abel
          _ = -(A * Y.1.2 - Y.1.2 * A) := by rw [h]
          _ = Y.1.2 * A - A * Y.1.2 := by abel⟩⟩
      invFun := fun Y => ⟨(Y.1.2, Y.1.1), ⟨Y.2.2.1, Y.2.1, by
        have h := Y.2.2.2
        calc A * Y.1.1 - Y.1.1 * A = -(Y.1.1 * A - A * Y.1.1) := by abel
          _ = -(B * Y.1.2 - Y.1.2 * B) := by rw [h]
          _ = Y.1.2 * B - B * Y.1.2 := by abel⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  exact e.finrank_eq

lemma maninSub_add_scalar_left (c : K) (A B : M3 K) :
    maninSub (A + c • 1) B = maninSub A B := by
  ext ⟨C, D⟩
  simp only [maninSub, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq]
  have h1 : (A + c • 1) * C = C * (A + c • 1) ↔ A * C = C * A := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    constructor <;> intro h <;> [exact add_right_cancel h; rw [h]]
  have h3 : (A + c • 1) * D - D * (A + c • 1) = A * D - D * A := comm_add_scalar_left c A D
  rw [h1, h3]

lemma mdim_add_scalar_left (c : K) (A B : M3 K) : mdim (A + c • 1) B = mdim A B := by
  unfold mdim; rw [maninSub_add_scalar_left]

lemma mdim_add_scalar_right (c : K) (A B : M3 K) : mdim A (B + c • 1) = mdim A B := by
  rw [mdim_symm, mdim_add_scalar_left, mdim_symm]

lemma mdim_smul_left {c : K} (hc : c ≠ 0) (A B : M3 K) : mdim (c • A) B = mdim A B := by
  unfold mdim
  let e : maninSub (c • A) B ≃ₗ[K] maninSub A B :=
    { toFun := fun Y => ⟨(Y.1.1, c • Y.1.2), by
        rcases Y with ⟨⟨C, D⟩, h1, h2, h3⟩
        refine ⟨?_, ?_, ?_⟩
        · have h' : c • (A * C) = c • (C * A) := by
            simpa only [smul_mul_assoc, mul_smul_comm] using h1
          exact smul_right_injective (M3 K) hc h'
        · simp only [mul_smul_comm, smul_mul_assoc, h2]
        · simpa only [mul_smul_comm, smul_mul_assoc] using h3⟩
      invFun := fun Y => ⟨(Y.1.1, c⁻¹ • Y.1.2), by
        rcases Y with ⟨⟨C, D⟩, h1, h2, h3⟩
        refine ⟨?_, ?_, ?_⟩
        · simp only [smul_mul_assoc, mul_smul_comm, h1]
        · simp only [mul_smul_comm, smul_mul_assoc, h2]
        · change (c • A) * (c⁻¹ • D) - (c⁻¹ • D) * (c • A) = C * B - B * C
          rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hc, one_smul,
            mul_smul_comm, smul_mul_assoc, smul_smul, mul_inv_cancel₀ hc, one_smul]
          exact h3⟩
      map_add' := fun _ _ => Subtype.ext (Prod.ext rfl (smul_add _ _ _))
      map_smul' := fun r _ => Subtype.ext (Prod.ext rfl (smul_comm _ _ _))
      left_inv := fun ⟨⟨C, D⟩, _⟩ => Subtype.ext (Prod.ext rfl (by simp [smul_smul, inv_mul_cancel₀ hc]))
      right_inv := fun ⟨⟨C, D⟩, _⟩ => Subtype.ext (Prod.ext rfl (by simp [smul_smul, mul_inv_cancel₀ hc])) }
  exact e.finrank_eq

lemma mdim_conj (g : GL (Fin 3) K) (A B : M3 K) :
    mdim (g.1 * A * g.2) (g.1 * B * g.2) = mdim A B := by
  unfold mdim
  have hg12 : g.1 * g.2 = 1 := g.val_inv
  have hg21 : g.2 * g.1 = 1 := g.inv_val
  have conj_mul (X Y : M3 K) : (g.1 * X * g.2) * (g.1 * Y * g.2) = g.1 * (X * Y) * g.2 := by
    calc g.1 * X * g.2 * (g.1 * Y * g.2) = g.1 * X * (g.2 * g.1) * Y * g.2 := by simp only [mul_assoc]
      _ = g.1 * (X * Y) * g.2 := by rw [hg21, mul_one]; simp only [mul_assoc]
  have unconj_mul (X Y : M3 K) : (g.2 * X * g.1) * (g.2 * Y * g.1) = g.2 * (X * Y) * g.1 := by
    calc g.2 * X * g.1 * (g.2 * Y * g.1) = g.2 * X * (g.1 * g.2) * Y * g.1 := by simp only [mul_assoc]
      _ = g.2 * (X * Y) * g.1 := by rw [hg12, mul_one]; simp only [mul_assoc]
  have unconj_conj (X : M3 K) : g.2 * (g.1 * X * g.2) * g.1 = X := by
    calc g.2 * (g.1 * X * g.2) * g.1 = (g.2 * g.1) * X * (g.2 * g.1) := by simp only [mul_assoc]
      _ = X := by rw [hg21, one_mul, mul_one]
  have conj_unconj (X : M3 K) : g.1 * (g.2 * X * g.1) * g.2 = X := by
    calc g.1 * (g.2 * X * g.1) * g.2 = (g.1 * g.2) * X * (g.1 * g.2) := by simp only [mul_assoc]
      _ = X := by rw [hg12, one_mul, mul_one]
  let e : maninSub A B ≃ₗ[K] maninSub (g.1 * A * g.2) (g.1 * B * g.2) :=
    { toFun := fun Y => ⟨(g.1 * Y.1.1 * g.2, g.1 * Y.1.2 * g.2), by
        have h1 : A * Y.1.1 = Y.1.1 * A := Y.2.1
        have h2 : B * Y.1.2 = Y.1.2 * B := Y.2.2.1
        have h3 : A * Y.1.2 - Y.1.2 * A = Y.1.1 * B - B * Y.1.1 := Y.2.2.2
        change (g.1 * A * g.2) * (g.1 * Y.1.1 * g.2) = (g.1 * Y.1.1 * g.2) * (g.1 * A * g.2) ∧
          (g.1 * B * g.2) * (g.1 * Y.1.2 * g.2) = (g.1 * Y.1.2 * g.2) * (g.1 * B * g.2) ∧
          (g.1 * A * g.2) * (g.1 * Y.1.2 * g.2) - (g.1 * Y.1.2 * g.2) * (g.1 * A * g.2) =
          (g.1 * Y.1.1 * g.2) * (g.1 * B * g.2) - (g.1 * B * g.2) * (g.1 * Y.1.1 * g.2)
        refine ⟨by rw [conj_mul, conj_mul, h1], by rw [conj_mul, conj_mul, h2], ?_⟩
        rw [conj_mul, conj_mul, conj_mul, conj_mul]
        calc g.1 * (A * Y.1.2) * g.2 - g.1 * (Y.1.2 * A) * g.2
            = g.1 * (A * Y.1.2 - Y.1.2 * A) * g.2 := by rw [mul_sub, sub_mul]
          _ = g.1 * (Y.1.1 * B - B * Y.1.1) * g.2 := by rw [h3]
          _ = g.1 * (Y.1.1 * B) * g.2 - g.1 * (B * Y.1.1) * g.2 := by rw [mul_sub, sub_mul]⟩
      invFun := fun Y => ⟨(g.2 * Y.1.1 * g.1, g.2 * Y.1.2 * g.1), by
        have h1 : (g.1 * A * g.2) * Y.1.1 = Y.1.1 * (g.1 * A * g.2) := Y.2.1
        have h2 : (g.1 * B * g.2) * Y.1.2 = Y.1.2 * (g.1 * B * g.2) := Y.2.2.1
        have h3 : (g.1 * A * g.2) * Y.1.2 - Y.1.2 * (g.1 * A * g.2) =
          Y.1.1 * (g.1 * B * g.2) - (g.1 * B * g.2) * Y.1.1 := Y.2.2.2
        change A * (g.2 * Y.1.1 * g.1) = (g.2 * Y.1.1 * g.1) * A ∧
          B * (g.2 * Y.1.2 * g.1) = (g.2 * Y.1.2 * g.1) * B ∧
          A * (g.2 * Y.1.2 * g.1) - (g.2 * Y.1.2 * g.1) * A =
          (g.2 * Y.1.1 * g.1) * B - B * (g.2 * Y.1.1 * g.1)
        refine ⟨?_, ?_, ?_⟩
        · calc A * (g.2 * Y.1.1 * g.1) = (g.2 * (g.1 * A * g.2) * g.1) * (g.2 * Y.1.1 * g.1) := by rw [unconj_conj]
            _ = g.2 * ((g.1 * A * g.2) * Y.1.1) * g.1 := unconj_mul _ _
            _ = g.2 * (Y.1.1 * (g.1 * A * g.2)) * g.1 := by rw [h1]
            _ = (g.2 * Y.1.1 * g.1) * (g.2 * (g.1 * A * g.2) * g.1) := (unconj_mul _ _).symm
            _ = (g.2 * Y.1.1 * g.1) * A := by rw [unconj_conj]
        · calc B * (g.2 * Y.1.2 * g.1) = (g.2 * (g.1 * B * g.2) * g.1) * (g.2 * Y.1.2 * g.1) := by rw [unconj_conj]
            _ = g.2 * ((g.1 * B * g.2) * Y.1.2) * g.1 := unconj_mul _ _
            _ = g.2 * (Y.1.2 * (g.1 * B * g.2)) * g.1 := by rw [h2]
            _ = (g.2 * Y.1.2 * g.1) * (g.2 * (g.1 * B * g.2) * g.1) := (unconj_mul _ _).symm
            _ = (g.2 * Y.1.2 * g.1) * B := by rw [unconj_conj]
        · have hL : A * (g.2 * Y.1.2 * g.1) - (g.2 * Y.1.2 * g.1) * A =
              g.2 * ((g.1 * A * g.2) * Y.1.2 - Y.1.2 * (g.1 * A * g.2)) * g.1 := by
            rw [mul_sub, sub_mul]
            congr 1
            · rw [← unconj_mul, unconj_conj]
            · rw [← unconj_mul, unconj_conj]
          have hR : (g.2 * Y.1.1 * g.1) * B - B * (g.2 * Y.1.1 * g.1) =
              g.2 * (Y.1.1 * (g.1 * B * g.2) - (g.1 * B * g.2) * Y.1.1) * g.1 := by
            rw [mul_sub, sub_mul]
            congr 1
            · rw [← unconj_mul, unconj_conj]
            · rw [← unconj_mul, unconj_conj]
          rw [hL, hR, h3]⟩
      map_add' := fun _ _ => Subtype.ext (Prod.ext (by simp [mul_add, add_mul])
        (by simp [mul_add, add_mul]))
      map_smul' := fun r _ => Subtype.ext (Prod.ext (by simp) (by simp))
      left_inv := fun ⟨⟨C, D⟩, _⟩ => Subtype.ext (Prod.ext (unconj_conj C) (unconj_conj D))
      right_inv := fun ⟨⟨C, D⟩, _⟩ => Subtype.ext (Prod.ext (conj_unconj C) (conj_unconj D)) }
  exact e.finrank_eq.symm

lemma mdim_scalar_left (c : K) (B : M3 K) : mdim (c • 1) B = 2 * Module.finrank K (cent B) := by
  have h0 : mdim (c • 1) B = mdim 0 B := by
    simpa only [zero_add] using mdim_add_scalar_left c (0 : M3 K) B
  rw [h0]
  unfold mdim
  let e : maninSub (0 : M3 K) B ≃ₗ[K] cent B × cent B :=
    { toFun := fun Y => (⟨Y.1.1, by
        have h := Y.2.2.2
        simp only [zero_mul, mul_zero, sub_self] at h
        exact (sub_eq_zero.mp h.symm).symm⟩, ⟨Y.1.2, Y.2.2.1⟩)
      invFun := fun Z => ⟨(Z.1.1, Z.2.1), ⟨by simp, Z.2.2, by
        simp only [zero_mul, mul_zero, sub_self, eq_comm, sub_eq_zero]
        exact Z.1.2⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  rw [e.finrank_eq, Module.finrank_prod, two_mul]

/-! ### Section 2: Rank-1 matrices and classification of `M_3(K)` -/

def rankOne (u v : Fin 3 → K) : M3 K := Matrix.of fun i j => u i * v j

def dot3 (v u : Fin 3 → K) : K := ∑ i : Fin 3, v i * u i

lemma rankOne_mul_vec (u v w : Fin 3 → K) :
    (rankOne u v).mulVec w = (dot3 v w) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, rankOne, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
    dot3, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma rankOne_mul_rankOne (u₁ v₁ u₂ v₂ : Fin 3 → K) :
    rankOne u₁ v₁ * rankOne u₂ v₂ = (dot3 v₁ u₂) • rankOne u₁ v₂ := by
  ext i j
  simp only [Matrix.mul_apply, rankOne, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    dot3, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma rankOne_sq (u v : Fin 3 → K) :
    rankOne u v ^ 2 = (dot3 v u) • rankOne u v := by
  rw [sq, rankOne_mul_rankOne]

lemma rankOne_ne_zero {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0) : rankOne u v ≠ 0 := by
  have ⟨i, hi⟩ : ∃ i, u i ≠ 0 := Function.ne_iff.mp hu
  have ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hv
  intro h
  have h0 := congrFun (congrFun h i) j
  simp only [rankOne, Matrix.of_apply, Matrix.zero_apply] at h0
  exact mul_ne_zero hi hj h0

lemma rankOne_eq_iff {u₁ v₁ u₂ v₂ : Fin 3 → K}
    (hu₁ : u₁ ≠ 0) (hv₁ : v₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hv₂ : v₂ ≠ 0) :
    rankOne u₁ v₁ = rankOne u₂ v₂ ↔ ∃ c : K, c ≠ 0 ∧ u₂ = c • u₁ ∧ v₂ = c⁻¹ • v₁ := by
  constructor
  · intro h
    have ⟨i, hi⟩ : ∃ i, u₁ i ≠ 0 := Function.ne_iff.mp hu₁
    have ⟨j, hj⟩ : ∃ j, v₁ j ≠ 0 := Function.ne_iff.mp hv₁
    have hij : u₂ i * v₂ j = u₁ i * v₁ j := by
      have := congrFun (congrFun h.symm i) j
      simpa only [rankOne, Matrix.of_apply] using this
    have hu₂i : u₂ i ≠ 0 := fun hz => mul_ne_zero hi hj (by rw [hz, zero_mul] at hij; exact hij.symm)
    have hv₂j : v₂ j ≠ 0 := fun hz => mul_ne_zero hi hj (by rw [hz, mul_zero] at hij; exact hij.symm)
    refine ⟨u₂ i * (u₁ i)⁻¹, mul_ne_zero hu₂i (inv_ne_zero hi), ?_, ?_⟩
    · ext k
      have hkj : u₂ k * v₂ j = u₁ k * v₁ j := by
        have := congrFun (congrFun h.symm k) j
        simpa only [rankOne, Matrix.of_apply] using this
      simp only [Pi.smul_apply, smul_eq_mul]
      apply mul_right_cancel₀ hv₂j
      calc u₂ k * v₂ j = u₁ k * v₁ j := hkj
        _ = u₂ i * (u₁ i)⁻¹ * u₁ k * v₂ j := by
          have hv : v₁ j = u₂ i * (u₁ i)⁻¹ * v₂ j := by
            field_simp [hi]
            linear_combination -hij
          rw [hv]; ring
    · ext k
      have hik : u₂ i * v₂ k = u₁ i * v₁ k := by
        have := congrFun (congrFun h.symm i) k
        simpa only [rankOne, Matrix.of_apply] using this
      simp only [Pi.smul_apply, smul_eq_mul]
      apply mul_left_cancel₀ hu₂i
      rw [hik]
      field_simp [hi, hu₂i]
  · rintro ⟨c, hc, rfl, rfl⟩
    ext i j
    simp only [rankOne, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hc]

/-- Three classification predicates on `M_3(K)`. -/
def IsScalar (A : M3 K) : Prop := ∃ c : K, A = c • 1

def IsDeg2 (A : M3 K) : Prop :=
  ∃ (c : K) (u v : Fin 3 → K), u ≠ 0 ∧ v ≠ 0 ∧ A = c • 1 + rankOne u v

def IsNilp1 (A : M3 K) : Prop :=
  ∃ (c : K) (u v : Fin 3 → K), u ≠ 0 ∧ v ≠ 0 ∧ dot3 v u = 0 ∧ A = c • 1 + rankOne u v

def IsIdem1 (A : M3 K) : Prop :=
  ∃ (c : K) (u v : Fin 3 → K), u ≠ 0 ∧ v ≠ 0 ∧ dot3 v u ≠ 0 ∧ A = c • 1 + rankOne u v

def IsRegular (A : M3 K) : Prop := ¬ IsScalar A ∧ ¬ IsDeg2 A

lemma rankOne_sub_rankOne_ne_scalar {u₁ v₁ u₂ v₂ : Fin 3 → K} {c : K} (hc : c ≠ 0) :
    rankOne u₂ v₂ - rankOne u₁ v₁ ≠ c • (1 : M3 K) := by
  intro h
  -- The image of `c • 1` is all of `Fin 3 → K` (dim 3), while `rankOne u₂ v₂ - rankOne u₁ v₁`
  -- maps into `span {u₁, u₂}` (dim ≤ 2).
  have hle : (⊤ : Submodule K (Fin 3 → K)) ≤ Submodule.span K ({u₁, u₂} : Set (Fin 3 → K)) := by
    intro w _
    have hw : (c • (1 : M3 K)).mulVec w = c • w := by
      simp [Matrix.smul_mulVec]
    have hmul : (rankOne u₂ v₂ - rankOne u₁ v₁).mulVec w =
        (dot3 v₂ w) • u₂ - (dot3 v₁ w) • u₁ := by
      rw [Matrix.sub_mulVec, rankOne_mul_vec, rankOne_mul_vec]
    rw [h, hw] at hmul
    have hw' : w = c⁻¹ • ((dot3 v₂ w) • u₂ - (dot3 v₁ w) • u₁) := by
      rw [← hmul, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [hw']
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
  have hfin := Submodule.finrank_mono hle
  rw [finrank_top, Module.finrank_pi_fintype K] at hfin
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hfin
  have hspan : Module.finrank K (Submodule.span K ({u₁, u₂} : Set (Fin 3 → K))) ≤ 2 := by
    classical
    have hcard : ({u₁, u₂} : Set (Fin 3 → K)).toFinset.card ≤ 2 := by
      have hsub : ({u₁, u₂} : Set (Fin 3 → K)).toFinset ⊆ ({u₁, u₂} : Finset (Fin 3 → K)) := by
        intro x hx; simp only [Set.mem_toFinset, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        simp [hx]
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    have hle2 := finrank_span_le_card (R := K) ({u₁, u₂} : Set (Fin 3 → K))
    exact hle2.trans hcard
  omega

lemma isDeg2_scalar_unique {c₁ c₂ : K} {u₁ v₁ u₂ v₂ : Fin 3 → K}
    (h : c₁ • (1 : M3 K) + rankOne u₁ v₁ = c₂ • 1 + rankOne u₂ v₂) :
    c₁ = c₂ ∧ rankOne u₁ v₁ = rankOne u₂ v₂ := by
  by_cases hc : c₁ = c₂
  · subst hc
    exact ⟨rfl, add_left_cancel h⟩
  · exfalso
    apply rankOne_sub_rankOne_ne_scalar (u₁ := u₁) (v₁ := v₁) (u₂ := u₂) (v₂ := v₂) (sub_ne_zero.mpr hc)
    rw [sub_smul]
    exact eq_sub_of_add_eq (by
      calc rankOne u₂ v₂ - rankOne u₁ v₁ + c₂ • (1 : M3 K)
          = (c₂ • 1 + rankOne u₂ v₂) - rankOne u₁ v₁ := by abel
        _ = (c₁ • 1 + rankOne u₁ v₁) - rankOne u₁ v₁ := by rw [← h]
        _ = c₁ • 1 := add_sub_cancel_right _ _)

lemma not_isScalar_of_isDeg2 {A : M3 K} (h : IsDeg2 A) : ¬ IsScalar A := by
  rintro ⟨c₂, rfl⟩
  rcases h with ⟨c₁, u, v, hu, hv, heq⟩
  have hr0 : rankOne (0 : Fin 3 → K) 0 = 0 := by ext i j; simp [rankOne]
  have h' : c₂ • (1 : M3 K) + rankOne 0 0 = c₁ • 1 + rankOne u v := by
    rw [hr0, add_zero]; exact heq
  have ⟨_, hR⟩ := isDeg2_scalar_unique h'
  exact rankOne_ne_zero hu hv (hr0 ▸ hR.symm)

lemma isDeg2_iff_nilp1_or_idem1 (A : M3 K) : IsDeg2 A ↔ IsNilp1 A ∨ IsIdem1 A := by
  constructor
  · rintro ⟨c, u, v, hu, hv, rfl⟩
    by_cases hd : dot3 v u = 0
    · exact Or.inl ⟨c, u, v, hu, hv, hd, rfl⟩
    · exact Or.inr ⟨c, u, v, hu, hv, hd, rfl⟩
  · rintro (⟨c, u, v, hu, hv, _, rfl⟩ | ⟨c, u, v, hu, hv, _, rfl⟩) <;>
      exact ⟨c, u, v, hu, hv, rfl⟩

lemma not_nilp1_and_idem1 {A : M3 K} (h1 : IsNilp1 A) (h2 : IsIdem1 A) : False := by
  rcases h1 with ⟨c₁, u₁, v₁, hu₁, hv₁, hd₁, rfl⟩
  rcases h2 with ⟨c₂, u₂, v₂, hu₂, hv₂, hd₂, heq⟩
  have ⟨_, hR⟩ := isDeg2_scalar_unique heq
  rw [rankOne_eq_iff hu₁ hv₁ hu₂ hv₂] at hR
  rcases hR with ⟨a, ha, rfl, rfl⟩
  apply hd₂
  have hdot : dot3 (a⁻¹ • v₁) (a • u₁) = dot3 v₁ u₁ := by
    simp only [dot3, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp [ha]
  rw [hdot, hd₁]

/-! ### Section 2b: Canonical forms `E00`, `E02`, `deg2_of_dep`, and `cent_eq_polySub_of_regular` -/

def E00 : M3 K := rankOne (Pi.single 0 1) (Pi.single 0 1)
def E02 : M3 K := rankOne (Pi.single 0 1) (Pi.single 2 1)

lemma dot3_linear (v : Fin 3 → K) :
    ∃ φ : (Fin 3 → K) →ₗ[K] K, ∀ w, φ w = dot3 v w := by
  refine ⟨{
    toFun := dot3 v
    map_add' := fun x y => by simp [dot3, mul_add, Finset.sum_add_distrib]
    map_smul' := fun c x => by
      simp only [dot3, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring }, fun _ => rfl⟩

lemma finrank_fin3 : Module.finrank K (Fin 3 → K) = 3 := by
  rw [Module.finrank_pi_fintype K]
  simp

lemma matrix_ext_mulVec {A B : M3 K} (h : ∀ x, A.mulVec x = B.mulVec x) : A = B := by
  ext i j
  have hij := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hij

lemma gl3_of_basis (b : Module.Basis (Fin 3) K (Fin 3 → K)) :
    ∃ g : GL (Fin 3) K, ∀ i : Fin 3, g.2.mulVec (Pi.single i 1) = b i := by
  let P : M3 K := Matrix.of fun r c => b c r
  have hPmul (i : Fin 3) : P.mulVec (Pi.single i 1) = b i := by
    ext r
    simp [P, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hPinj : Function.Injective P.mulVecLin := by
    rw [← LinearMap.ker_eq_bot]
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_bot, Matrix.mulVecLin_apply]
    constructor
    · intro hx
      have hsum : P.mulVec x = ∑ i : Fin 3, x i • b i := by
        have hx' : x = ∑ i : Fin 3, x i • (Pi.single i (1 : K) : Fin 3 → K) := by
          ext j; simp [Pi.single_apply]
        conv_lhs => rw [hx']
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mulVec_smul, hPmul]
      rw [hsum] at hx
      have hli := b.linearIndependent
      rw [Fintype.linearIndependent_iff] at hli
      ext i
      exact hli x hx i
    · rintro rfl; simp
  have hPunit : IsUnit P := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hsurj : Function.Surjective P.mulVecLin :=
      LinearMap.injective_iff_surjective.mp hPinj
    let e : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) := LinearEquiv.ofBijective P.mulVecLin ⟨hPinj, hsurj⟩
    let hQ := LinearMap.toMatrix' e.symm.toLinearMap
    have hPQ : P * hQ = 1 := by
      apply matrix_ext_mulVec
      intro x
      rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
      change P.mulVec (hQ.mulVec x) = x
      have hhQ : hQ.mulVec x = e.symm x := LinearMap.toMatrix'_mulVec e.symm.toLinearMap x
      rw [hhQ]
      exact e.apply_symm_apply x
    have hdet : P.det * hQ.det = 1 := by rw [← Matrix.det_mul, hPQ, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)
  let uP : GL (Fin 3) K := hPunit.unit
  refine ⟨uP⁻¹, fun i => ?_⟩
  change uP.1.mulVec (Pi.single i 1) = b i
  exact hPmul i

lemma exists_conj_E00 {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0) (hdot : dot3 v u ≠ 0) :
    ∃ g : GL (Fin 3) K, g.1 * rankOne u v * g.2 = (dot3 v u) • E00 := by
  classical
  obtain ⟨φ, hφ⟩ := dot3_linear v
  have hne : φ ≠ 0 := by
    intro h0
    have := hφ u
    rw [h0, LinearMap.zero_apply] at this
    exact hdot this.symm
  have hsurj : LinearMap.range φ = ⊤ := by
    have hle := Submodule.finrank_le (LinearMap.range φ)
    rw [Module.finrank_self] at hle
    have hpos : 0 < Module.finrank K (LinearMap.range φ) := by
      rw [Module.finrank_pos_iff]
      have ⟨x, hx⟩ : ∃ x, φ x ≠ 0 := by
        by_contra! hall; exact hne (LinearMap.ext hall)
      exact ⟨⟨φ x, x, rfl⟩, ⟨0, 0, map_zero φ⟩, fun heq => hx (congrArg Subtype.val heq)⟩
    exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_self]; omega)
  have hker_dim : Module.finrank K (LinearMap.ker φ) = 2 := by
    have hrt := LinearMap.finrank_range_add_finrank_ker φ
    rw [hsurj, finrank_top, Module.finrank_self, finrank_fin3] at hrt
    omega
  let bker : Module.Basis (Fin 2) K (LinearMap.ker φ) :=
    (Module.finBasisOfFinrankEq K (LinearMap.ker φ) hker_dim)
  let vecs : Fin 3 → (Fin 3 → K) := ![u, (bker 0).1, (bker 1).1]
  have hli : LinearIndependent K vecs := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hφc := congrArg φ hc
    rw [map_sum] at hφc
    simp only [Fin.sum_univ_three, map_smul, vecs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul, map_zero] at hφc
    have hb0 : φ (bker 0).1 = 0 := (bker 0).2
    have hb1 : φ (bker 1).1 = 0 := (bker 1).2
    rw [hb0, hb1, mul_zero, mul_zero, add_zero, add_zero, hφ u] at hφc
    have hc0 : c 0 = 0 := (mul_eq_zero.mp hφc).resolve_right hdot
    simp only [Fin.sum_univ_three, vecs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hc0, zero_smul, zero_add] at hc
    have hcomb : c 1 • bker 0 + c 2 • bker 1 = 0 := Subtype.ext hc
    have hli2 := bker.linearIndependent
    rw [Fintype.linearIndependent_iff] at hli2
    have hc12 := hli2 ![c 1, c 2] (by simpa [Fin.sum_univ_two] using hcomb)
    intro i
    fin_cases i
    · exact hc0
    · exact hc12 0
    · exact hc12 1
  let b : Module.Basis (Fin 3) K (Fin 3 → K) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, finrank_fin3])
  obtain ⟨g, hg⟩ := gl3_of_basis b
  refine ⟨g, ?_⟩
  apply matrix_ext_mulVec
  intro x
  have hbasis_eq : ∀ i : Fin 3,
      (g.1 * rankOne u v * g.2).mulVec (Pi.single i 1) =
        ((dot3 v u) • E00).mulVec (Pi.single i 1) := by
    intro i
    have hgi : g.2.mulVec (Pi.single i 1) = vecs i := by simpa [b] using hg i
    have hg12 (w : Fin 3 → K) : g.1.mulVec (g.2.mulVec w) = w := by
      rw [Matrix.mulVec_mulVec, g.val_inv, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hgi, rankOne_mul_vec, Matrix.mulVec_smul]
    fin_cases i
    · have hu0 : g.1.mulVec u = Pi.single 0 1 := by
        have h0 := congrArg g.1.mulVec (hg 0)
        rw [hg12] at h0
        simpa [b, vecs] using h0.symm
      change dot3 v u • g.1.mulVec u = ((dot3 v u) • E00).mulVec (Pi.single 0 1)
      rw [hu0]
      ext r
      simp [E00, rankOne, Matrix.mulVec, dotProduct, Pi.single_apply, dot3]
    · have h0 : dot3 v (bker 0).1 = 0 := by rw [← hφ]; exact (bker 0).2
      change dot3 v (bker 0).1 • g.1.mulVec u = ((dot3 v u) • E00).mulVec (Pi.single 1 1)
      rw [h0, zero_smul]
      ext r
      simp [E00, rankOne, Matrix.mulVec, dotProduct, Pi.single_apply]
    · have h0 : dot3 v (bker 1).1 = 0 := by rw [← hφ]; exact (bker 1).2
      change dot3 v (bker 1).1 • g.1.mulVec u = ((dot3 v u) • E00).mulVec (Pi.single 2 1)
      rw [h0, zero_smul]
      ext r
      simp [E00, rankOne, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hx : x = ∑ i : Fin 3, x i • (Pi.single i (1 : K) : Fin 3 → K) := by
    ext j; simp [Pi.single_apply]
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  rw [Matrix.mulVec_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hbasis_eq]

lemma exists_conj_E02 {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0) (hdot : dot3 v u = 0) :
    ∃ g : GL (Fin 3) K, g.1 * rankOne u v * g.2 = E02 := by
  classical
  obtain ⟨φ, hφ⟩ := dot3_linear v
  have hne : φ ≠ 0 := by
    intro h0
    have ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hv
    have := hφ (Pi.single j 1)
    rw [h0, LinearMap.zero_apply] at this
    simp [dot3, Pi.single_apply] at this
    exact hj this.symm
  have ⟨w2', hw2'⟩ : ∃ w, φ w ≠ 0 := by
    by_contra! hall; exact hne (LinearMap.ext hall)
  let w2 : Fin 3 → K := (φ w2')⁻¹ • w2'
  have hw2 : φ w2 = 1 := by simp [w2, map_smul, inv_mul_cancel₀ hw2']
  have hsurj : LinearMap.range φ = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y; exact ⟨y • w2, by simp [map_smul, hw2]⟩
  have hker_dim : Module.finrank K (LinearMap.ker φ) = 2 := by
    have hrt := LinearMap.finrank_range_add_finrank_ker φ
    rw [hsurj, finrank_top, Module.finrank_self, finrank_fin3] at hrt
    omega
  have hu_ker : u ∈ LinearMap.ker φ := by rw [LinearMap.mem_ker, hφ, hdot]
  -- Pick `w1 ∈ ker φ` not in `K • u`
  have ⟨w1, hw1_ker, hw1_not⟩ : ∃ w1 ∈ LinearMap.ker φ, ∀ c : K, w1 ≠ c • u := by
    by_contra! hall
    have hle : LinearMap.ker φ ≤ Submodule.span K {u} := by
      intro x hx
      obtain ⟨c, rfl⟩ := hall x hx
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hfin := Submodule.finrank_mono hle
    rw [hker_dim] at hfin
    have h1 : Module.finrank K (Submodule.span K ({u} : Set (Fin 3 → K))) ≤ 1 := by
      simpa using finrank_span_le_card ({u} : Set (Fin 3 → K))
    omega
  let vecs : Fin 3 → (Fin 3 → K) := ![u, w1, w2]
  have hli : LinearIndependent K vecs := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hφc := congrArg φ hc
    rw [map_sum] at hφc
    simp only [Fin.sum_univ_three, map_smul, vecs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul, map_zero,
      LinearMap.mem_ker.mp hu_ker, LinearMap.mem_ker.mp hw1_ker, hw2, mul_zero, zero_add,
      mul_one] at hφc
    simp only [Fin.sum_univ_three, vecs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hφc, zero_smul, add_zero] at hc
    have hc1 : c 1 = 0 := by
      by_contra h1
      apply hw1_not (-(c 1)⁻¹ * c 0)
      have h' : c 1 • w1 = -(c 0 • u) := eq_neg_of_add_eq_zero_right hc
      calc w1 = (c 1)⁻¹ • (c 1 • w1) := by rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
        _ = (c 1)⁻¹ • (-(c 0 • u)) := by rw [h']
        _ = (-(c 1)⁻¹ * c 0) • u := by rw [smul_neg, smul_smul]; simp [neg_mul]
    rw [hc1, zero_smul, add_zero] at hc
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hc).resolve_right hu
    intro i; fin_cases i <;> assumption
  let b : Module.Basis (Fin 3) K (Fin 3 → K) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, finrank_fin3])
  obtain ⟨g, hg⟩ := gl3_of_basis b
  refine ⟨g, ?_⟩
  apply matrix_ext_mulVec
  intro x
  have hbasis_eq : ∀ i : Fin 3,
      (g.1 * rankOne u v * g.2).mulVec (Pi.single i 1) = E02.mulVec (Pi.single i 1) := by
    intro i
    have hgi : g.2.mulVec (Pi.single i 1) = vecs i := by simpa [b] using hg i
    have hg12 (w : Fin 3 → K) : g.1.mulVec (g.2.mulVec w) = w := by
      rw [Matrix.mulVec_mulVec, g.val_inv, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hgi, rankOne_mul_vec, Matrix.mulVec_smul]
    fin_cases i
    · change dot3 v u • g.1.mulVec u = E02.mulVec (Pi.single 0 1)
      rw [hdot, zero_smul]
      ext r
      simp [E02, rankOne, Matrix.mulVec, dotProduct, Pi.single_apply]
    · have h0 : dot3 v w1 = 0 := by rw [← hφ]; exact LinearMap.mem_ker.mp hw1_ker
      change dot3 v w1 • g.1.mulVec u = E02.mulVec (Pi.single 1 1)
      rw [h0, zero_smul]
      ext r
      simp [E02, rankOne, Matrix.mulVec, dotProduct, Pi.single_apply]
    · have h1 : dot3 v w2 = 1 := by rw [← hφ]; exact hw2
      have hu0 : g.1.mulVec u = Pi.single 0 1 := by
        have h0 := congrArg g.1.mulVec (hg 0)
        rw [hg12] at h0
        simpa [b, vecs] using h0.symm
      change dot3 v w2 • g.1.mulVec u = E02.mulVec (Pi.single 2 1)
      rw [h1, one_smul, hu0]
      ext r
      simp [E02, rankOne, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hx : x = ∑ i : Fin 3, x i • (Pi.single i (1 : K) : Fin 3 → K) := by
    ext j; simp [Pi.single_apply]
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  rw [Matrix.mulVec_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hbasis_eq]

lemma exists_rankOne_of_finrank_range_eq_one {M : M3 K}
    (h : Module.finrank K (LinearMap.range M.mulVecLin) = 1) :
    ∃ u v : Fin 3 → K, u ≠ 0 ∧ v ≠ 0 ∧ M = rankOne u v := by
  classical
  have hpos : 0 < Module.finrank K (LinearMap.range M.mulVecLin) := by omega
  obtain ⟨⟨u, hu_mem⟩, hu_ne⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := K)).mp hpos
  have hu : u ≠ 0 := fun h0 => hu_ne (Subtype.ext h0)
  have hspan : Submodule.span K ({u} : Set (Fin 3 → K)) = LinearMap.range M.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_singleton_le_iff_mem]; exact hu_mem
    · rw [finrank_span_singleton hu, h]
  have hcol : ∀ j : Fin 3, ∃ c : K, M.mulVec (Pi.single j 1) = c • u := by
    intro j
    have hmem : M.mulVec (Pi.single j 1) ∈ Submodule.span K ({u} : Set (Fin 3 → K)) := by
      rw [hspan]; exact ⟨Pi.single j 1, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    exact ⟨c, hc.symm⟩
  choose v hv using hcol
  have hM : M = rankOne u v := by
    ext i j
    have h1 := congrFun (hv j) i
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul] at h1
    simp only [rankOne, Matrix.of_apply]
    rw [h1, mul_comm]
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hM0 : M = 0 := by rw [hM, hv0]; ext i j; simp [rankOne]
    rw [hM0] at h
    have h0 : LinearMap.range (0 : M3 K).mulVecLin = ⊥ := by
      ext x; simp
    rw [h0, finrank_bot] at h
    omega
  exact ⟨u, v, hu, hv_ne, hM⟩

/-- If `A` is non-scalar and `{1, A, A^2}` is linearly dependent, then `IsDeg2 A`. -/
lemma isDeg2_of_sq_mem_span {A : M3 K} (hns : ¬ IsScalar A) {t s : K}
    (hsq : A ^ 2 = t • A + s • 1) : IsDeg2 A := by
  classical
  -- First show `A` has an eigenvalue `λ ∈ K` (since dim K^3 = 3 is odd, a 2D A-invariant subspace
  -- and another 2D A-invariant subspace intersect in a 1D A-invariant subspace!).
  have heig : ∃ μ : K, ∃ w : Fin 3 → K, w ≠ 0 ∧ A.mulVec w = μ • w := by
    by_contra! hno
    have hinv (x : Fin 3 → K) : ∀ y ∈ Submodule.span K ({x, A.mulVec x} : Set (Fin 3 → K)),
        A.mulVec y ∈ Submodule.span K ({x, A.mulVec x} : Set (Fin 3 → K)) := by
      intro y hy
      rw [Submodule.mem_span_pair] at hy ⊢
      obtain ⟨a, b, rfl⟩ := hy
      refine ⟨b * s, a + b * t, ?_⟩
      have hA2 : A.mulVec (A.mulVec x) = (A ^ 2).mulVec x := by rw [sq, Matrix.mulVec_mulVec]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hA2, hsq,
        Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      ext i; simp; ring
    have hdim2 (x : Fin 3 → K) (hx : x ≠ 0) :
        Module.finrank K (Submodule.span K ({x, A.mulVec x} : Set (Fin 3 → K))) = 2 := by
      have hli : LinearIndependent K ![x, A.mulVec x] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
        have hc1 : c 1 = 0 := by
          by_contra h1
          apply hno (-(c 1)⁻¹ * c 0) x hx
          have h' : c 1 • A.mulVec x = -(c 0 • x) := eq_neg_of_add_eq_zero_right hc
          calc A.mulVec x = (c 1)⁻¹ • (c 1 • A.mulVec x) := by
                rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
            _ = (c 1)⁻¹ • (-(c 0 • x)) := by rw [h']
            _ = (-(c 1)⁻¹ * c 0) • x := by rw [smul_neg, smul_smul]; simp [neg_mul]
        rw [hc1, zero_smul, add_zero] at hc
        have hc0 : c 0 = 0 := (smul_eq_zero.mp hc).resolve_right hx
        intro i; fin_cases i <;> assumption
      have hset : ({x, A.mulVec x} : Set (Fin 3 → K)) = Set.range ![x, A.mulVec x] := by
        ext y; simp [Fin.exists_fin_two, or_comm]
      rw [hset, finrank_span_eq_card hli, Fintype.card_fin]
    let x1 : Fin 3 → K := Pi.single 0 1
    have hx1 : x1 ≠ 0 := by intro h; simpa [x1] using congrFun h 0
    let S1 := Submodule.span K ({x1, A.mulVec x1} : Set (Fin 3 → K))
    have hS1 : Module.finrank K S1 = 2 := hdim2 x1 hx1
    have hne_top : S1 ≠ ⊤ := by
      intro htop; rw [htop, finrank_top, finrank_fin3] at hS1; omega
    obtain ⟨x2, hx2_not⟩ : ∃ x2, x2 ∉ S1 := by
      by_contra! hall; exact hne_top (Submodule.eq_top_iff'.mpr hall)
    have hx2 : x2 ≠ 0 := fun h0 => hx2_not (h0 ▸ S1.zero_mem)
    let S2 := Submodule.span K ({x2, A.mulVec x2} : Set (Fin 3 → K))
    have hS2 : Module.finrank K S2 = 2 := hdim2 x2 hx2
    have hsup : Module.finrank K (S1 ⊔ S2 : Submodule K (Fin 3 → K)) ≤ 3 := by
      simpa [finrank_fin3] using Submodule.finrank_le (S1 ⊔ S2)
    have hinf := Submodule.finrank_sup_add_finrank_inf_eq S1 S2
    have hinf_pos : 0 < Module.finrank K (S1 ⊓ S2 : Submodule K (Fin 3 → K)) := by omega
    have hinf_le : Module.finrank K (S1 ⊓ S2 : Submodule K (Fin 3 → K)) ≤ 1 := by
      have hlt : S1 ⊓ S2 < S2 := lt_of_le_of_ne inf_le_right fun heq => by
        have hx2_S2 : x2 ∈ S2 := Submodule.subset_span (Set.mem_insert x2 _)
        have hx2_inf : x2 ∈ S1 ⊓ S2 := heq.symm ▸ hx2_S2
        exact hx2_not hx2_inf.1
      have hlt' := Submodule.finrank_lt_finrank_of_lt hlt
      omega
    obtain ⟨⟨w, hw⟩, hw_ne⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := K)).mp hinf_pos
    have hw0 : w ≠ 0 := fun h0 => hw_ne (Subtype.ext h0)
    have hAw : A.mulVec w ∈ S1 ⊓ S2 := ⟨hinv x1 w hw.1, hinv x2 w hw.2⟩
    have hspan_w : Submodule.span K ({w} : Set (Fin 3 → K)) = S1 ⊓ S2 := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_singleton_le_iff_mem]; exact hw
      · rw [finrank_span_singleton hw0]; omega
    have hmem : A.mulVec w ∈ Submodule.span K ({w} : Set (Fin 3 → K)) := hspan_w ▸ hAw
    obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp hmem
    exact hno μ w hw0 hμ.symm
  -- Now shift by eigenvalue `μ`: `B = A - μ • 1` satisfies `B * (B - (t - 2μ) • 1) = 0`.
  obtain ⟨μ, w, hw0, hAw⟩ := heig
  have hquad : μ ^ 2 = t * μ + s := by
    have h1 : (A ^ 2).mulVec w = (μ ^ 2) • w := by
      rw [sq, ← Matrix.mulVec_mulVec, hAw, Matrix.mulVec_smul, hAw, smul_smul, ← sq]
    have h2 : (A ^ 2).mulVec w = (t * μ + s) • w := by
      rw [hsq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        hAw, smul_smul, ← add_smul]
    have h3 : (μ ^ 2 - (t * μ + s)) • w = 0 := by
      rw [sub_smul, ← h1, ← h2, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right hw0)
  let B : M3 K := A - μ • 1
  let δ : K := t - (μ + μ)
  have hB_eq : B * (B - δ • 1) = 0 := by
    have hB2 : B ^ 2 = δ • B := by
      have hs : s = μ * μ - t * μ := by linear_combination -hquad
      ext i j
      have hsq_ij := congrFun (congrFun hsq i) j
      simp only [B, δ, sq, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul] at hsq_ij ⊢
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        mul_ite, ite_mul, mul_zero, zero_mul, mul_one, one_mul, Finset.sum_ite_eq,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsq_ij, hs]
      split_ifs <;> ring
    rw [mul_sub, ← sq, hB2, mul_smul_comm, mul_one, sub_self]
  have hB_ne : B ≠ 0 := fun h0 => hns ⟨μ, eq_of_sub_eq_zero h0⟩
  have hBδ_ne : B - δ • 1 ≠ 0 := fun h0 => hns ⟨μ + δ, by
    have : A = (μ + δ) • 1 := by
      have h1 : A - μ • 1 = δ • 1 := eq_of_sub_eq_zero h0
      rw [add_smul]; exact eq_add_of_sub_eq' (by simpa [sub_eq_add_neg, add_comm] using h1)
    exact this⟩
  have hrank_add : Module.finrank K (LinearMap.range B.mulVecLin) +
      Module.finrank K (LinearMap.range (B - δ • 1).mulVecLin) ≤ 3 := by
    have hle : LinearMap.range (B - δ • 1).mulVecLin ≤ LinearMap.ker B.mulVecLin := by
      rintro y ⟨x, rfl⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
        Matrix.mulVec_mulVec, hB_eq, Matrix.zero_mulVec]
    have hrt := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [finrank_fin3] at hrt
    have hmono := Submodule.finrank_mono hle
    omega
  have hpos1 : 0 < Module.finrank K (LinearMap.range B.mulVecLin) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    have ⟨x, hx⟩ : ∃ x, B.mulVec x ≠ 0 := by
      by_contra! hall; exact hB_ne (matrix_ext_mulVec fun x => by simp [hall x])
    exact ⟨⟨B.mulVec x, x, rfl⟩, fun h0 => hx (congrArg Subtype.val h0)⟩
  have hpos2 : 0 < Module.finrank K (LinearMap.range (B - δ • 1).mulVecLin) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    have ⟨x, hx⟩ : ∃ x, (B - δ • 1).mulVec x ≠ 0 := by
      by_contra! hall; exact hBδ_ne (matrix_ext_mulVec fun x => by simp [hall x])
    exact ⟨⟨(B - δ • 1).mulVec x, x, rfl⟩, fun h0 => hx (congrArg Subtype.val h0)⟩
  have hcases : Module.finrank K (LinearMap.range B.mulVecLin) = 1 ∨
      Module.finrank K (LinearMap.range (B - δ • 1).mulVecLin) = 1 := by omega
  rcases hcases with h1 | h2
  · obtain ⟨u, v, hu, hv, hBuv⟩ := exists_rankOne_of_finrank_range_eq_one h1
    exact ⟨μ, u, v, hu, hv, by rw [← hBuv]; simp [B]⟩
  · obtain ⟨u, v, hu, hv, hBuv⟩ := exists_rankOne_of_finrank_range_eq_one h2
    exact ⟨μ + δ, u, v, hu, hv, by
      rw [← hBuv, add_smul]
      simp only [B]; abel⟩

lemma linearIndependent_poly_of_regular {A : M3 K} (hreg : IsRegular A) :
    LinearIndependent K ![(1 : M3 K), A, A ^ 2] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hc
  have hc2 : c 2 = 0 := by
    by_contra h2
    apply hreg.2
    refine isDeg2_of_sq_mem_span hreg.1 (t := -(c 2)⁻¹ * c 1) (s := -(c 2)⁻¹ * c 0) ?_
    have h' : c 2 • A ^ 2 = -(c 0 • (1 : M3 K) + c 1 • A) := eq_neg_of_add_eq_zero_right hc
    calc A ^ 2 = (c 2)⁻¹ • (c 2 • A ^ 2) := by rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
      _ = (c 2)⁻¹ • (-(c 0 • (1 : M3 K) + c 1 • A)) := by rw [h']
      _ = (-(c 2)⁻¹ * c 1) • A + (-(c 2)⁻¹ * c 0) • (1 : M3 K) := by
          rw [smul_neg, smul_add, smul_smul, smul_smul]; simp only [neg_mul, neg_smul]; abel
  rw [hc2, zero_smul, add_zero] at hc
  have hc1 : c 1 = 0 := by
    by_contra h1
    apply hreg.1
    refine ⟨-(c 1)⁻¹ * c 0, ?_⟩
    have h' : c 1 • A = -(c 0 • (1 : M3 K)) := eq_neg_of_add_eq_zero_right hc
    calc A = (c 1)⁻¹ • (c 1 • A) := by rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
      _ = (c 1)⁻¹ • (-(c 0 • (1 : M3 K))) := by rw [h']
      _ = (-(c 1)⁻¹ * c 0) • (1 : M3 K) := by rw [smul_neg, smul_smul]; simp [neg_mul]
  rw [hc1, zero_smul, add_zero] at hc
  have hc0 : c 0 = 0 := by
    by_contra h0
    have h10 : (1 : M3 K) = 0 := (smul_eq_zero.mp hc).resolve_left h0
    exact one_ne_zero h10
  intro i; fin_cases i <;> assumption

lemma finrank_polySub_of_regular {A : M3 K} (hreg : IsRegular A) :
    Module.finrank K (polySub A) = 3 := by
  have hli := linearIndependent_poly_of_regular hreg
  have hset : ({(1 : M3 K), A, A ^ 2} : Set (M3 K)) = Set.range ![(1 : M3 K), A, A ^ 2] := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  rw [polySub, hset, finrank_span_eq_card hli, Fintype.card_fin]

/-- Every regular `3 × 3` matrix has a cyclic vector `v` (so `{v, A v, A^2 v}` is a basis). -/
lemma exists_cyclic_of_regular {A : M3 K} (hreg : IsRegular A) :
    ∃ v : Fin 3 → K, LinearIndependent K ![v, A.mulVec v, (A ^ 2).mulVec v] := by
  classical
  -- First check if `A` has an eigenvalue `μ`.
  by_cases heig : ∃ μ : K, ∃ u : Fin 3 → K, u ≠ 0 ∧ A.mulVec u = μ • u
  · obtain ⟨μ, u, hu0, hAu⟩ := heig
    -- Shift to `B = A - μ • 1` (which is still regular and has `B u = 0`).
    let B : M3 K := A - μ • 1
    have hBreg : IsRegular B := by
      refine ⟨fun ⟨c, hc⟩ => hreg.1 ⟨c + μ, by rw [add_smul]; exact eq_add_of_sub_eq hc⟩,
        fun ⟨c, x, y, hx, hy, hc⟩ => hreg.2 ⟨c + μ, x, y, hx, hy, by
          rw [add_smul]; calc A = B + μ • 1 := (sub_add_cancel A (μ • 1)).symm
            _ = (c • 1 + rankOne x y) + μ • 1 := by rw [hc]
            _ = c • 1 + μ • 1 + rankOne x y := by abel⟩⟩
    suffices ∃ v : Fin 3 → K, LinearIndependent K ![v, B.mulVec v, (B ^ 2).mulVec v] by
      obtain ⟨v, hli⟩ := this
      refine ⟨v, ?_⟩
      rw [Fintype.linearIndependent_iff] at hli ⊢
      intro c hc
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at hc
      have hAv : ∀ w, A.mulVec w = B.mulVec w + μ • w := fun w => by
        simp [B, Matrix.sub_mulVec, Matrix.smul_mulVec]
      have hA2v : (A ^ 2).mulVec v = (B ^ 2).mulVec v + (μ + μ) • B.mulVec v + (μ * μ) • v := by
        rw [sq, ← Matrix.mulVec_mulVec, hAv v, Matrix.mulVec_add, Matrix.mulVec_smul,
          hAv (B.mulVec v), hAv v, Matrix.mulVec_mulVec, ← sq, smul_add, smul_smul, add_smul]
        abel
      rw [hAv v, hA2v] at hc
      have hcomb : (c 0 + c 1 * μ + c 2 * (μ * μ)) • v +
          (c 1 + c 2 * (μ + μ)) • B.mulVec v + c 2 • (B ^ 2).mulVec v = 0 := by
        rw [← hc]
        simp only [smul_add, smul_smul, add_smul, mul_add]
        abel
      have h012 := hli ![c 0 + c 1 * μ + c 2 * (μ * μ), c 1 + c 2 * (μ + μ), c 2] (by
        simpa [Fin.sum_univ_three] using hcomb)
      have h2 : c 2 = 0 := h012 2
      have h1 : c 1 = 0 := by have := h012 1; simp [h2] at this; exact this
      have h0 : c 0 = 0 := by have := h012 0; simp [h1, h2] at this; exact this
      intro i; fin_cases i <;> assumption
    -- Now `B` is regular and `B.mulVec u = 0`, `u ≠ 0`.
    have hBu : B.mulVec u = 0 := by
      simp [B, Matrix.sub_mulVec, Matrix.smul_mulVec, hAu]
    have hker_pos : 0 < Module.finrank K (LinearMap.ker B.mulVecLin) :=
      (Module.finrank_pos_iff_exists_ne_zero (R := K)).mpr ⟨⟨u, hBu⟩, fun h => hu0 (congrArg Subtype.val h)⟩
    have hrank_lt3 : Module.finrank K (LinearMap.range B.mulVecLin) ≤ 2 := by
      have hrt := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
      rw [finrank_fin3] at hrt; omega
    have hrank_ne0 : Module.finrank K (LinearMap.range B.mulVecLin) ≠ 0 := by
      intro h0
      have hB0 : B = 0 := matrix_ext_mulVec fun x => by
        have hmem : B.mulVec x ∈ LinearMap.range B.mulVecLin := ⟨x, rfl⟩
        have hbot : LinearMap.range B.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h0
        rw [hbot, Submodule.mem_bot] at hmem; simpa using hmem
      exact hBreg.1 ⟨0, by simpa using hB0⟩
    have hrank_ne1 : Module.finrank K (LinearMap.range B.mulVecLin) ≠ 1 := by
      intro h1
      obtain ⟨x, y, hx, hy, hBxy⟩ := exists_rankOne_of_finrank_range_eq_one h1
      exact hBreg.2 ⟨0, x, y, hx, hy, by simpa using hBxy⟩
    have hrank2 : Module.finrank K (LinearMap.range B.mulVecLin) = 2 := by omega
    have hker1 : Module.finrank K (LinearMap.ker B.mulVecLin) = 1 := by
      have hrt := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
      rw [finrank_fin3, hrank2] at hrt; omega
    have hker_eq : LinearMap.ker B.mulVecLin = Submodule.span K ({u} : Set (Fin 3 → K)) := by
      apply (Submodule.eq_of_le_of_finrank_eq _ _).symm
      · rw [Submodule.span_singleton_le_iff_mem]; exact hBu
      · rw [finrank_span_singleton hu0, hker1]
    by_cases hu_mem : u ∈ LinearMap.range B.mulVecLin
    · -- Case 1: `ker B ⊆ im B`
      obtain ⟨z, hz⟩ := hu_mem
      change B.mulVec z = u at hz
      have hB2_ne : B ^ 2 ≠ 0 := by
        intro h0
        exact hBreg.2 (isDeg2_of_sq_mem_span hBreg.1 (t := 0) (s := 0) (by simpa using h0))
      -- Check if `B ^ 3 = 0`:
      by_cases hB3 : B * B ^ 2 = 0
      · obtain ⟨v, hv⟩ : ∃ v, (B ^ 2).mulVec v ≠ 0 := by
          by_contra! hall; exact hB2_ne (matrix_ext_mulVec fun x => by simp [hall x])
        refine ⟨v, ?_⟩
        rw [Fintype.linearIndependent_iff]
        intro c hc
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons] at hc
        have hB2_mul : (B ^ 2).mulVec (c 0 • v + c 1 • B.mulVec v + c 2 • (B ^ 2).mulVec v) = 0 := by
          rw [hc, Matrix.mulVec_zero]
        have hB3_0 : (B ^ 2 * B) = 0 := by rw [sq, mul_assoc, ← sq]; exact hB3
        have hB4_0 : (B ^ 2 * B ^ 2) = 0 := by
          calc B ^ 2 * B ^ 2 = (B ^ 2 * B) * B := by simp only [sq, mul_assoc]
            _ = 0 := by rw [hB3_0, zero_mul]
        have hB2B : (B ^ 2).mulVec (B.mulVec v) = 0 := by
          rw [Matrix.mulVec_mulVec, hB3_0, Matrix.zero_mulVec]
        have hB2B2 : (B ^ 2).mulVec ((B ^ 2).mulVec v) = 0 := by
          rw [Matrix.mulVec_mulVec, hB4_0, Matrix.zero_mulVec]
        rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
          Matrix.mulVec_smul, hB2B, hB2B2, smul_zero, smul_zero, add_zero, add_zero] at hB2_mul
        have hc0 : c 0 = 0 := (smul_eq_zero.mp hB2_mul).resolve_right hv
        rw [hc0, zero_smul, zero_add] at hc
        have hB1_mul : B.mulVec (c 1 • B.mulVec v + c 2 • (B ^ 2).mulVec v) = 0 := by
          rw [hc, Matrix.mulVec_zero]
        have hBB2 : B.mulVec ((B ^ 2).mulVec v) = 0 := by
          rw [Matrix.mulVec_mulVec, hB3, Matrix.zero_mulVec]
        have hBB : B.mulVec (B.mulVec v) = (B ^ 2).mulVec v := by rw [sq, Matrix.mulVec_mulVec]
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hBB, hBB2, smul_zero,
          add_zero] at hB1_mul
        have hc1 : c 1 = 0 := (smul_eq_zero.mp hB1_mul).resolve_right hv
        rw [hc1, zero_smul, zero_add] at hc
        have hc2 : c 2 = 0 := (smul_eq_zero.mp hc).resolve_right hv
        intro i; fin_cases i <;> assumption
      · -- `B * B^2 ≠ 0`: `im(B^2)` is 1D and `B` acts on it by a nonzero scalar `ν ≠ 0`!
        have hB2_rank : Module.finrank K (LinearMap.range (B ^ 2).mulVecLin) = 1 := by
          have hle : LinearMap.range (B ^ 2).mulVecLin ≤ LinearMap.range B.mulVecLin := by
            rintro y ⟨x, rfl⟩; exact ⟨B.mulVec x, by simp [sq, Matrix.mulVec_mulVec]⟩
          have hlt : LinearMap.range (B ^ 2).mulVecLin < LinearMap.range B.mulVecLin := by
            apply lt_of_le_of_ne hle
            intro heq
            have hker_eq2 : LinearMap.ker (B ^ 2).mulVecLin = LinearMap.ker B.mulVecLin := by
              apply (Submodule.eq_of_le_of_finrank_eq _ _).symm
              · intro x hx
                rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, sq, ← Matrix.mulVec_mulVec]
                change B.mulVec x = 0 at hx; rw [hx, Matrix.mulVec_zero]
              · have h1 := LinearMap.finrank_range_add_finrank_ker (B ^ 2).mulVecLin
                have h2 := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
                rw [heq] at h1; omega
            have hz_ker : z ∈ LinearMap.ker (B ^ 2).mulVecLin := by
              rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, sq, ← Matrix.mulVec_mulVec, hz, hBu]
            rw [hker_eq2] at hz_ker
            exact hu0 (hz.symm.trans hz_ker)
          have hpos : 0 < Module.finrank K (LinearMap.range (B ^ 2).mulVecLin) := by
            rw [Module.finrank_pos_iff_exists_ne_zero]
            have ⟨x, hx⟩ : ∃ x, (B ^ 2).mulVec x ≠ 0 := by
              by_contra! hall; exact hB2_ne (matrix_ext_mulVec fun x => by simp [hall x])
            exact ⟨⟨(B ^ 2).mulVec x, x, rfl⟩, fun h => hx (congrArg Subtype.val h)⟩
          have hlt' := Submodule.finrank_lt_finrank_of_lt hlt
          omega
        obtain ⟨⟨w, hw_mem⟩, hw_ne⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := K)).mp
          (show 0 < Module.finrank K (LinearMap.range (B ^ 2).mulVecLin) by omega)
        have hw0 : w ≠ 0 := fun h => hw_ne (Subtype.ext h)
        have hspan_w : Submodule.span K ({w} : Set (Fin 3 → K)) = LinearMap.range (B ^ 2).mulVecLin := by
          apply Submodule.eq_of_le_of_finrank_eq
          · rw [Submodule.span_singleton_le_iff_mem]; exact hw_mem
          · rw [finrank_span_singleton hw0, hB2_rank]
        have hBw_mem : B.mulVec w ∈ Submodule.span K ({w} : Set (Fin 3 → K)) := by
          rw [hspan_w]
          obtain ⟨x, rfl⟩ := hw_mem
          exact ⟨B.mulVec x, by simp [sq, Matrix.mulVec_mulVec]⟩
        obtain ⟨ν, hν⟩ := Submodule.mem_span_singleton.mp hBw_mem
        have hν0 : ν ≠ 0 := by
          intro h0
          apply hB3
          apply matrix_ext_mulVec
          intro x
          have hx : (B ^ 2).mulVec x ∈ Submodule.span K ({w} : Set (Fin 3 → K)) := by
            rw [hspan_w]; exact ⟨x, rfl⟩
          obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx
          rw [← Matrix.mulVec_mulVec, ← ha, Matrix.mulVec_smul, ← hν, h0, zero_smul, smul_zero,
            Matrix.zero_mulVec]
        -- Now `z + w` is cyclic: `B(z + w) = u + ν w`, `B^2(z + w) = ν^2 w`!
        refine ⟨z + w, ?_⟩
        rw [Fintype.linearIndependent_iff]
        intro c hc
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons] at hc
        have hBzw : B.mulVec (z + w) = u + ν • w := by
          rw [Matrix.mulVec_add, hz, ← hν]
        have hB2zw : (B ^ 2).mulVec (z + w) = (ν * ν) • w := by
          rw [sq, ← Matrix.mulVec_mulVec, hBzw, Matrix.mulVec_add, hBu, zero_add,
            Matrix.mulVec_smul, ← hν, smul_smul]
        rw [hBzw, hB2zw] at hc
        -- Apply `B` to `hc`: `c 0 • (u + ν w) + c 1 • (ν^2 w) + c 2 • (ν^3 w) = 0`,
        -- and `u, w` are linearly independent since `B u = 0` while `B w = ν w ≠ 0`!
        have huw_li : ∀ a b : K, a • u + b • w = 0 → a = 0 ∧ b = 0 := by
          intro a b hab
          have hB' := congrArg B.mulVec hab
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hBu, smul_zero,
            zero_add, ← hν, smul_smul, Matrix.mulVec_zero] at hB'
          have hb : b = 0 := by
            have := (smul_eq_zero.mp hB').resolve_right hw0
            exact (mul_eq_zero.mp this).resolve_right hν0
          rw [hb, zero_smul, add_zero] at hab
          exact ⟨(smul_eq_zero.mp hab).resolve_right hu0, hb⟩
        have hB_hc := congrArg B.mulVec hc
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hBzw, hBu, ← hν, smul_zero, zero_add,
          smul_smul, Matrix.mulVec_zero] at hB_hc
        have hB_hc' : c 0 • u + (c 0 * ν + c 1 * (ν * ν) + c 2 * (ν * ν * ν)) • w = 0 := by
          rw [← hB_hc]; simp only [smul_add, smul_smul, add_smul, mul_assoc]; abel
        have hc0 : c 0 = 0 := (huw_li _ _ hB_hc').1
        rw [hc0, zero_smul, zero_add] at hc
        have hc' : c 1 • u + (c 1 * ν + c 2 * (ν * ν)) • w = 0 := by
          rw [← hc]; simp only [smul_add, smul_smul, add_smul]; abel
        have ⟨hc1, h2⟩ := huw_li _ _ hc'
        have hc2 : c 2 = 0 := by
          rw [hc1, zero_mul, zero_add] at h2
          exact (mul_eq_zero.mp h2).resolve_right (mul_ne_zero hν0 hν0)
        intro i; fin_cases i <;> assumption
    · -- Case 2: `u ∉ im B`, so `K^3 = span{u} ⊕ im B` and `B` is injective on `im B`!
      have hB_inj_im : ∀ x ∈ LinearMap.range B.mulVecLin, B.mulVec x = 0 → x = 0 := by
        intro x hx hBx
        have hxker : x ∈ Submodule.span K ({u} : Set (Fin 3 → K)) := hker_eq ▸ hBx
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxker
        by_cases ha : a = 0
        · simp [ha]
        · exfalso; apply hu_mem
          have := Submodule.smul_mem _ a⁻¹ hx
          simpa [smul_smul, inv_mul_cancel₀ ha] using this
      -- If `B` is scalar on `im B`, then `B - μ' I` has rank 1, contradicting `IsRegular B`!
      have ⟨w, hw_im, hw_li⟩ : ∃ w ∈ LinearMap.range B.mulVecLin,
          LinearIndependent K ![w, B.mulVec w] := by
        by_contra! hall
        -- Every `w ∈ im B` is an eigenvector of `B`! Since `dim(im B) = 2`, `B` is scalar on `im B`!
        let bIm : Module.Basis (Fin 2) K (LinearMap.range B.mulVecLin) :=
          Module.finBasisOfFinrankEq K (LinearMap.range B.mulVecLin) hrank2
        have hscal (x : Fin 3 → K) (hx : x ∈ LinearMap.range B.mulVecLin) (hx0 : x ≠ 0) :
            ∃ ν : K, B.mulVec x = ν • x := by
          have hdep := hall x hx
          rw [Fintype.linearIndependent_iff] at hdep
          push_neg at hdep
          obtain ⟨c, hc, j, hj⟩ := hdep
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons] at hc
          have hc1 : c 1 ≠ 0 := by
            intro h1
            rw [h1, zero_smul, add_zero] at hc
            have hc0 : c 0 = 0 := (smul_eq_zero.mp hc).resolve_right hx0
            fin_cases j <;> contradiction
          refine ⟨-(c 1)⁻¹ * c 0, ?_⟩
          have h' : c 1 • B.mulVec x = -(c 0 • x) := eq_neg_of_add_eq_zero_right hc
          calc B.mulVec x = (c 1)⁻¹ • (c 1 • B.mulVec x) := by
                rw [smul_smul, inv_mul_cancel₀ hc1, one_smul]
            _ = (c 1)⁻¹ • (-(c 0 • x)) := by rw [h']
            _ = (-(c 1)⁻¹ * c 0) • x := by rw [smul_neg, smul_smul]; simp [neg_mul]
        have hb0_ne : (bIm 0).1 ≠ 0 := fun h => bIm.ne_zero 0 (Subtype.ext h)
        have hb1_ne : (bIm 1).1 ≠ 0 := fun h => bIm.ne_zero 1 (Subtype.ext h)
        have hb01_ne : (bIm 0).1 + (bIm 1).1 ≠ 0 := by
          intro h
          have h0 : bIm 0 + bIm 1 = 0 := Subtype.ext h
          have hli := bIm.linearIndependent
          rw [Fintype.linearIndependent_iff] at hli
          have := hli ![1, 1] (by simpa [Fin.sum_univ_two] using h0) 0
          exact one_ne_zero this
        obtain ⟨ν0, hν0⟩ := hscal (bIm 0).1 (bIm 0).2 hb0_ne
        obtain ⟨ν1, hν1⟩ := hscal (bIm 1).1 (bIm 1).2 hb1_ne
        obtain ⟨ν2, hν2⟩ := hscal ((bIm 0).1 + (bIm 1).1) (Submodule.add_mem _ (bIm 0).2 (bIm 1).2) hb01_ne
        have hν01 : ν0 = ν1 := by
          have h1 : (ν0 - ν2) • (bIm 0).1 + (ν1 - ν2) • (bIm 1).1 = 0 := by
            have hadd : B.mulVec ((bIm 0).1 + (bIm 1).1) = ν0 • (bIm 0).1 + ν1 • (bIm 1).1 := by
              rw [Matrix.mulVec_add, hν0, hν1]
            rw [hν2, smul_add] at hadd
            calc (ν0 - ν2) • (bIm 0).1 + (ν1 - ν2) • (bIm 1).1
                = (ν0 • (bIm 0).1 + ν1 • (bIm 1).1) - (ν2 • (bIm 0).1 + ν2 • (bIm 1).1) := by
                    simp only [sub_smul]; abel
              _ = 0 := sub_eq_zero.mpr hadd.symm
          have hli := bIm.linearIndependent
          rw [Fintype.linearIndependent_iff] at hli
          have h01 := hli ![ν0 - ν2, ν1 - ν2] (Subtype.ext (by simpa [Fin.sum_univ_two] using h1))
          have e0 : ν0 - ν2 = 0 := h01 0
          have e1 : ν1 - ν2 = 0 := h01 1
          exact (sub_eq_zero.mp e0).trans (sub_eq_zero.mp e1).symm
        -- Thus `B * (B - ν0 • 1) = 0`, contradicting `IsRegular B`!
        have hsq : B ^ 2 = ν0 • B + (0 : K) • (1 : M3 K) := by
          apply matrix_ext_mulVec
          intro x
          have hBx : B.mulVec x ∈ LinearMap.range B.mulVecLin := ⟨x, rfl⟩
          have hrepr := bIm.sum_repr ⟨B.mulVec x, hBx⟩
          let a0 := bIm.repr ⟨B.mulVec x, hBx⟩ 0
          let a1 := bIm.repr ⟨B.mulVec x, hBx⟩ 1
          have hBx_eq : B.mulVec x = a0 • (bIm 0).1 + a1 • (bIm 1).1 := by
            have := congrArg Subtype.val hrepr
            simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul] at this
            exact this.symm
          rw [sq, ← Matrix.mulVec_mulVec, hBx_eq, Matrix.mulVec_add, Matrix.mulVec_smul,
            Matrix.mulVec_smul, hν0, hν1, ← hν01, zero_smul, add_zero, Matrix.smul_mulVec,
            hBx_eq, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
            mul_comm a0 ν0, mul_comm a1 ν0]
        exact hBreg.2 (isDeg2_of_sq_mem_span hBreg.1 hsq)
      -- Now `v = u + w` is cyclic for `B`!
      refine ⟨u + w, ?_⟩
      rw [Fintype.linearIndependent_iff]
      intro c hc
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at hc
      have hBuw : B.mulVec (u + w) = B.mulVec w := by rw [Matrix.mulVec_add, hBu, zero_add]
      have hB2uw : (B ^ 2).mulVec (u + w) = (B ^ 2).mulVec w := by
        rw [sq, ← Matrix.mulVec_mulVec, hBuw, Matrix.mulVec_mulVec, ← sq]
      rw [hBuw, hB2uw] at hc
      have hcomb_im : c 0 • w + c 1 • B.mulVec w + c 2 • (B ^ 2).mulVec w ∈
          LinearMap.range B.mulVecLin := by
        refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hw_im)
          (Submodule.smul_mem _ _ ⟨w, rfl⟩)) (Submodule.smul_mem _ _ ⟨B.mulVec w, by simp [sq, Matrix.mulVec_mulVec]⟩)
      have hc0 : c 0 = 0 := by
        by_contra h0
        apply hu_mem
        have h1 : c 0 • u = -(c 0 • w + c 1 • B.mulVec w + c 2 • (B ^ 2).mulVec w) := by
          rw [smul_add] at hc
          exact eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hc)
        have hmem : c 0 • u ∈ LinearMap.range B.mulVecLin := h1 ▸ Submodule.neg_mem _ hcomb_im
        have := Submodule.smul_mem _ (c 0)⁻¹ hmem
        simpa [smul_smul, inv_mul_cancel₀ h0] using this
      rw [hc0, zero_smul, zero_add] at hc
      have hB_in : B.mulVec (c 1 • w + c 2 • B.mulVec w) = 0 := by
        simpa [Matrix.mulVec_add, Matrix.mulVec_smul, sq, Matrix.mulVec_mulVec] using hc
      have hzero : c 1 • w + c 2 • B.mulVec w = 0 :=
        hB_inj_im _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hw_im)
          (Submodule.smul_mem _ _ ⟨w, rfl⟩)) hB_in
      rw [Fintype.linearIndependent_iff] at hw_li
      have hc12 := hw_li ![c 1, c 2] (by simpa [Fin.sum_univ_two] using hzero)
      intro i
      fin_cases i
      · exact hc0
      · exact hc12 0
      · exact hc12 1
  · -- No eigenvalue in `K`: pick any `v ≠ 0`! If `v, A v, A^2 v` were dependent, then `span {v, A v}`
    -- is 2D and `A`-invariant; picking `w ∉ span {v, A v}` gives another 2D `A`-invariant subspace
    -- whose intersection with `span {v, A v}` is 1D and `A`-invariant → eigenvalue!
    push_neg at heig
    let v : Fin 3 → K := Pi.single 0 1
    have hv : v ≠ 0 := by intro h; simpa [v] using congrFun h 0
    refine ⟨v, ?_⟩
    by_contra hdep
    -- If `v, A v, A^2 v` are dependent, then since `v, A v` are independent (no eigenvalue!),
    -- `A^2 v ∈ span {v, A v}` so `S1 = span {v, A v}` is 2D and `A`-invariant!
    have hli2 (x : Fin 3 → K) (hx : x ≠ 0) : LinearIndependent K ![x, A.mulVec x] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons] at hc
      have hc1 : c 1 = 0 := by
        by_contra h1
        apply heig (-(c 1)⁻¹ * c 0) x hx
        have h' : c 1 • A.mulVec x = -(c 0 • x) := eq_neg_of_add_eq_zero_right hc
        calc A.mulVec x = (c 1)⁻¹ • (c 1 • A.mulVec x) := by
              rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
          _ = (c 1)⁻¹ • (-(c 0 • x)) := by rw [h']
          _ = (-(c 1)⁻¹ * c 0) • x := by rw [smul_neg, smul_smul]; simp [neg_mul]
      rw [hc1, zero_smul, add_zero] at hc
      have hc0 : c 0 = 0 := (smul_eq_zero.mp hc).resolve_right hx
      intro i; fin_cases i <;> assumption
    have hinv_of_dep (x : Fin 3 → K) (hx : x ≠ 0)
        (hd : ¬ LinearIndependent K ![x, A.mulVec x, (A ^ 2).mulVec x]) :
        ∀ y ∈ Submodule.span K ({x, A.mulVec x} : Set (Fin 3 → K)),
          A.mulVec y ∈ Submodule.span K ({x, A.mulVec x} : Set (Fin 3 → K)) := by
      rw [Fintype.linearIndependent_iff] at hd
      push_neg at hd
      obtain ⟨c, hc, j, hj⟩ := hd
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at hc
      have hc2 : c 2 ≠ 0 := by
        intro h2
        rw [h2, zero_smul, add_zero] at hc
        have h12 := (Fintype.linearIndependent_iff.mp (hli2 x hx)) ![c 0, c 1]
          (by simpa [Fin.sum_univ_two] using hc)
        fin_cases j
        · exact hj (h12 0)
        · exact hj (h12 1)
        · exact hj h2
      have hA2x : (A ^ 2).mulVec x ∈ Submodule.span K ({x, A.mulVec x} : Set (Fin 3 → K)) := by
        have h' : c 2 • (A ^ 2).mulVec x = -(c 0 • x + c 1 • A.mulVec x) :=
          eq_neg_of_add_eq_zero_right hc
        have h'' : (A ^ 2).mulVec x = (c 2)⁻¹ • (-(c 0 • x + c 1 • A.mulVec x)) := by
          rw [← h', smul_smul, inv_mul_cancel₀ hc2, one_smul]
        rw [h'']
        exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))))
      intro y hy
      rw [Submodule.mem_span_pair] at hy
      obtain ⟨a, b, rfl⟩ := hy
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← sq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ hA2x)
    have hdim2 (x : Fin 3 → K) (hx : x ≠ 0) :
        Module.finrank K (Submodule.span K ({x, A.mulVec x} : Set (Fin 3 → K))) = 2 := by
      have hset : ({x, A.mulVec x} : Set (Fin 3 → K)) = Set.range ![x, A.mulVec x] := by
        ext y; simp [Fin.exists_fin_two, or_comm]
      rw [hset, finrank_span_eq_card (hli2 x hx), Fintype.card_fin]
    let S1 := Submodule.span K ({v, A.mulVec v} : Set (Fin 3 → K))
    have hS1_dim : Module.finrank K S1 = 2 := hdim2 v hv
    have hS1_inv := hinv_of_dep v hv hdep
    have hne_top : S1 ≠ ⊤ := by intro ht; rw [ht, finrank_top, finrank_fin3] at hS1_dim; omega
    obtain ⟨w, hw_not⟩ : ∃ w, w ∉ S1 := by
      by_contra! hall; exact hne_top (Submodule.eq_top_iff'.mpr hall)
    have hw : w ≠ 0 := fun h0 => hw_not (h0 ▸ S1.zero_mem)
    have htop : S1 ⊔ Submodule.span K ({w} : Set (Fin 3 → K)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have hinf : S1 ⊓ Submodule.span K ({w} : Set (Fin 3 → K)) = ⊥ := by
        rw [eq_bot_iff]; intro y ⟨hy1, hy2⟩
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy2
        by_cases ha : a = 0
        · simp [ha]
        · exfalso; apply hw_not
          have := Submodule.smul_mem _ a⁻¹ hy1
          simpa [smul_smul, inv_mul_cancel₀ ha] using this
      have h := Submodule.finrank_sup_add_finrank_inf_eq S1 (Submodule.span K ({w} : Set (Fin 3 → K)))
      rw [hinf, finrank_bot, add_zero, hS1_dim, finrank_span_singleton hw] at h
      rw [finrank_fin3]; exact h
    have hAw_mem : A.mulVec w ∈ S1 ⊔ Submodule.span K ({w} : Set (Fin 3 → K)) := by
      rw [htop]; trivial
    obtain ⟨s, hs, t_vec, ht_vec, hAw_eq⟩ := Submodule.mem_sup.mp hAw_mem
    obtain ⟨μ, rfl⟩ := Submodule.mem_span_singleton.mp ht_vec
    have hrange_le : LinearMap.range (A - μ • 1).mulVecLin ≤ S1 := by
      rintro _ ⟨x, rfl⟩
      have hx_mem : x ∈ S1 ⊔ Submodule.span K ({w} : Set (Fin 3 → K)) := by rw [htop]; trivial
      obtain ⟨y, hy, z_vec, hz_vec, rfl⟩ := Submodule.mem_sup.mp hx_mem
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz_vec
      rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_add, Matrix.mulVec_smul, smul_add, ← hAw_eq]
      have h1 : A.mulVec y + a • (s + μ • w) - (μ • y + μ • (a • w)) =
          (A.mulVec y - μ • y) + a • s := by
        rw [smul_add, smul_smul, smul_smul, mul_comm a μ]; abel
      rw [h1]
      exact Submodule.add_mem _ (Submodule.sub_mem _ (hS1_inv y hy) (Submodule.smul_mem _ _ hy))
        (Submodule.smul_mem _ _ hs)
    have hker_pos : 0 < Module.finrank K (LinearMap.ker (A - μ • 1).mulVecLin) := by
      have hrt := LinearMap.finrank_range_add_finrank_ker (A - μ • 1).mulVecLin
      have hmono := Submodule.finrank_mono hrange_le
      rw [finrank_fin3] at hrt; omega
    obtain ⟨⟨z, hz⟩, hz_ne⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := K)).mp hker_pos
    have hz0 : z ≠ 0 := fun h => hz_ne (Subtype.ext h)
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_eq_zero] at hz
    exact heig μ z hz0 hz

/-- For every regular `3 × 3` matrix `A`, `cent A = polySub A`. -/
lemma cent_eq_polySub_of_regular {A : M3 K} (hreg : IsRegular A) : cent A = polySub A := by
  classical
  apply le_antisymm _ (polySub_le_cent A)
  obtain ⟨v, hli⟩ := exists_cyclic_of_regular hreg
  let b : Module.Basis (Fin 3) K (Fin 3 → K) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, finrank_fin3])
  intro C hC
  change A * C = C * A at hC
  let r := b.repr (C.mulVec v)
  have hCv : C.mulVec v = r 0 • v + r 1 • A.mulVec v + r 2 • (A ^ 2).mulVec v := by
    have h := b.sum_repr (C.mulVec v)
    simpa [r, b, Fin.sum_univ_three, add_assoc] using h.symm
  let P : M3 K := r 0 • 1 + r 1 • A + r 2 • A ^ 2
  have hP_mem : P ∈ polySub A := by
    refine Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hCP : C = P := by
    apply matrix_ext_mulVec
    intro x
    have hx := b.sum_repr x
    have hx' : x = b.repr x 0 • v + b.repr x 1 • A.mulVec v + b.repr x 2 • (A ^ 2).mulVec v := by
      simpa [b, Fin.sum_univ_three, add_assoc] using hx.symm
    have h0 : C.mulVec v = P.mulVec v := by
      simp [P, hCv, Matrix.add_mulVec, Matrix.smul_mulVec]
    have hPcomm : A * P = P * A := polySub_le_cent A hP_mem
    have h1 : C.mulVec (A.mulVec v) = P.mulVec (A.mulVec v) := by
      rw [Matrix.mulVec_mulVec, ← hC, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_mulVec,
        hPcomm, ← Matrix.mulVec_mulVec]
    have h2 : C.mulVec ((A ^ 2).mulVec v) = P.mulVec ((A ^ 2).mulVec v) := by
      rw [sq, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hC, ← Matrix.mulVec_mulVec, h1,
        Matrix.mulVec_mulVec, hPcomm, ← Matrix.mulVec_mulVec]
    rw [hx', Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, h0, h1, h2]
  rw [hCP]
  exact hP_mem

lemma finrank_cent_of_regular {A : M3 K} (hreg : IsRegular A) :
    Module.finrank K (cent A) = 3 := by
  rw [cent_eq_polySub_of_regular hreg, finrank_polySub_of_regular hreg]

/-! ### Section 3: Master formula for regular `A` -/

lemma mem_polySub_iff (A X : M3 K) :
    X ∈ polySub A ↔ ∃ c0 c1 c2 : K, X = c0 • 1 + c1 • A + c2 • A ^ 2 := by
  constructor
  · intro hX
    rw [polySub, Submodule.mem_span_insert] at hX
    obtain ⟨c0, Y, hY, rfl⟩ := hX
    rw [Submodule.mem_span_pair] at hY
    obtain ⟨c1, c2, rfl⟩ := hY
    exact ⟨c0, c1, c2, by abel⟩
  · rintro ⟨c0, c1, c2, rfl⟩
    refine Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

lemma cent_E00_entries {M : M3 K} (hM : M ∈ cent (E00 : M3 K)) :
    M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 1 0 = 0 ∧ M 2 0 = 0 := by
  change E00 * M = M * E00 at hM
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := congrFun (congrFun hM 0) 1
    simpa [E00, rankOne, Matrix.mul_apply, Fin.sum_univ_three, Pi.single_apply] using h
  · have h := congrFun (congrFun hM 0) 2
    simpa [E00, rankOne, Matrix.mul_apply, Fin.sum_univ_three, Pi.single_apply] using h
  · have h := congrFun (congrFun hM 1) 0
    simpa [E00, rankOne, Matrix.mul_apply, Fin.sum_univ_three, Pi.single_apply] using h.symm
  · have h := congrFun (congrFun hM 2) 0
    simpa [E00, rankOne, Matrix.mul_apply, Fin.sum_univ_three, Pi.single_apply] using h.symm

lemma cent_E02_entries {M : M3 K} (hM : M ∈ cent (E02 : M3 K)) :
    M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 0 0 = M 2 2 := by
  change E02 * M = M * E02 at hM
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := congrFun (congrFun hM 1) 2
    simpa [E02, rankOne, Matrix.mul_apply, Fin.sum_univ_three, Pi.single_apply] using h.symm
  · have h := congrFun (congrFun hM 0) 0
    simpa [E02, rankOne, Matrix.mul_apply, Fin.sum_univ_three, Pi.single_apply] using h
  · have h := congrFun (congrFun hM 0) 1
    simpa [E02, rankOne, Matrix.mul_apply, Fin.sum_univ_three, Pi.single_apply] using h
  · have h := congrFun (congrFun hM 0) 2
    simpa [E02, rankOne, Matrix.mul_apply, Fin.sum_univ_three, Pi.single_apply] using h.symm

lemma comm_sq_of_mem_cent_E00 {A B : M3 K} (hA : A ∈ cent (E00 : M3 K))
    (hB : B ∈ cent (E00 : M3 K)) :
    comm A (B ^ 2) = (B 1 1 + B 2 2) • comm A B := by
  obtain ⟨hA01, hA02, hA10, hA20⟩ := cent_E00_entries hA
  obtain ⟨hB01, hB02, hB10, hB20⟩ := cent_E00_entries hB
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [comm, sq, Matrix.mul_apply, Fin.sum_univ_three, hA01, hA02, hA10, hA20,
      hB01, hB02, hB10, hB20] <;> ring

lemma comm_sq_of_mem_cent_E02 {A B : M3 K} (hA : A ∈ cent (E02 : M3 K))
    (hB : B ∈ cent (E02 : M3 K)) :
    comm A (B ^ 2) = (B 0 0 + B 1 1) • comm A B := by
  obtain ⟨hA10, hA20, hA21, hA00⟩ := cent_E02_entries hA
  obtain ⟨hB10, hB20, hB21, hB00⟩ := cent_E02_entries hB
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [comm, sq, Matrix.mul_apply, Fin.sum_univ_three, hA10, hA20, hA21, hA00,
      hB10, hB20, hB21, hB00] <;> ring

lemma comm_sq_of_mem_cent_deg2 {P A B : M3 K} (hP : IsDeg2 P)
    (hA : A ∈ cent P) (hB : B ∈ cent P) :
    ∃ t : K, comm A (B ^ 2) = t • comm A B := by
  rcases hP with ⟨c, u, v, hu, hv, rfl⟩
  have hcomm_iff (X : M3 K) : X ∈ cent (c • 1 + rankOne u v) ↔ X ∈ cent (rankOne u v) := by
    change (c • 1 + rankOne u v) * X = X * (c • 1 + rankOne u v) ↔ rankOne u v * X = X * rankOne u v
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    constructor <;> intro h <;> [exact add_left_cancel h; rw [h]]
  rw [hcomm_iff] at hA hB
  have hconj (g : GL (Fin 3) K) (X Y : M3 K) :
      (g.1 * X * g.2) * (g.1 * Y * g.2) = g.1 * (X * Y) * g.2 := by
    calc g.1 * X * g.2 * (g.1 * Y * g.2) = g.1 * X * (g.2 * g.1) * Y * g.2 := by simp only [mul_assoc]
      _ = g.1 * (X * Y) * g.2 := by rw [g.inv_val, mul_one]; simp only [mul_assoc]
  have hconj_eq (g : GL (Fin 3) K) {X Y : M3 K} (h : g.1 * X * g.2 = g.1 * Y * g.2) : X = Y := by
    have h1 := congrArg (fun Z => g.2 * Z * g.1) h
    have hsimp (Z : M3 K) : g.2 * (g.1 * Z * g.2) * g.1 = Z := by
      calc g.2 * (g.1 * Z * g.2) * g.1 = (g.2 * g.1) * Z * (g.2 * g.1) := by simp only [mul_assoc]
        _ = Z := by rw [g.inv_val, one_mul, mul_one]
    simpa only [hsimp] using h1
  by_cases hdot : dot3 v u = 0
  · obtain ⟨g, hg⟩ := exists_conj_E02 hu hv hdot
    let A' := g.1 * A * g.2
    let B' := g.1 * B * g.2
    have hA' : A' ∈ cent (E02 : M3 K) := by
      change E02 * A' = A' * E02
      rw [← hg, hconj, hconj, hA]
    have hB' : B' ∈ cent (E02 : M3 K) := by
      change E02 * B' = B' * E02
      rw [← hg, hconj, hconj, hB]
    refine ⟨B' 0 0 + B' 1 1, ?_⟩
    have hc' := comm_sq_of_mem_cent_E02 hA' hB'
    apply hconj_eq g
    have hL : g.1 * comm A (B ^ 2) * g.2 = comm A' (B' ^ 2) := by
      simp only [comm, sq, A', B', hconj, mul_sub, sub_mul]
    have hR : g.1 * ((B' 0 0 + B' 1 1) • comm A B) * g.2 = (B' 0 0 + B' 1 1) • comm A' B' := by
      simp only [comm, A', B', hconj, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
    rw [hL, hR, hc']
  · obtain ⟨g, hg⟩ := exists_conj_E00 hu hv hdot
    let A' := g.1 * A * g.2
    let B' := g.1 * B * g.2
    have hA' : A' ∈ cent (E00 : M3 K) := by
      change E00 * A' = A' * E00
      have h1 : ((dot3 v u) • E00) * A' = A' * ((dot3 v u) • E00) := by
        rw [← hg, hconj, hconj, hA]
      simp only [smul_mul_assoc, mul_smul_comm] at h1
      exact smul_right_injective (M3 K) hdot h1
    have hB' : B' ∈ cent (E00 : M3 K) := by
      change E00 * B' = B' * E00
      have h1 : ((dot3 v u) • E00) * B' = B' * ((dot3 v u) • E00) := by
        rw [← hg, hconj, hconj, hB]
      simp only [smul_mul_assoc, mul_smul_comm] at h1
      exact smul_right_injective (M3 K) hdot h1
    refine ⟨B' 1 1 + B' 2 2, ?_⟩
    have hc' := comm_sq_of_mem_cent_E00 hA' hB'
    apply hconj_eq g
    have hL : g.1 * comm A (B ^ 2) * g.2 = comm A' (B' ^ 2) := by
      simp only [comm, sq, A', B', hconj, mul_sub, sub_mul]
    have hR : g.1 * ((B' 1 1 + B' 2 2) • comm A B) * g.2 = (B' 1 1 + B' 2 2) • comm A' B' := by
      simp only [comm, A', B', hconj, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
    rw [hL, hR, hc']

/-- Master dimension formula for regular `A`: `mdim A B + finrank span {[A,B], [A^2,B], [A,B^2]} = 6`. -/
theorem mdim_regular_add_finrank {A : M3 K} (hreg : IsRegular A) (B : M3 K) :
    mdim A B + Module.finrank K
      (Submodule.span K ({comm A B, comm (A ^ 2) B, comm A (B ^ 2)} : Set (M3 K))) = 6 := by
  classical
  let Φ : (Fin 6 → K) →ₗ[K] (M3 K × M3 K) :=
    { toFun := fun x =>
        (x 0 • 1 + x 1 • A + x 2 • A ^ 2,
         x 3 • 1 + x 4 • A + x 5 • A ^ 2 + x 1 • B + x 2 • (A * B + B * A))
      map_add' := fun x y => Prod.ext (by simp only [Prod.fst_add, Pi.add_apply, add_smul]; abel)
        (by simp only [Prod.snd_add, Pi.add_apply, add_smul]; abel)
      map_smul' := fun r x => by
        ext <;> simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_fst,
          Prod.smul_snd, smul_add, smul_smul] }
  let Ψ : (Fin 6 → K) →ₗ[K] M3 K :=
    { toFun := fun x => x 4 • comm A B + x 5 • comm (A ^ 2) B + x 2 • comm A (B ^ 2)
      map_add' := fun x y => by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }
  have hli := linearIndependent_poly_of_regular hreg
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot]
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_bot]
    constructor
    · intro hx
      have h1 : x 0 • (1 : M3 K) + x 1 • A + x 2 • A ^ 2 = 0 := congrArg Prod.fst hx
      have h012 := (Fintype.linearIndependent_iff.mp hli) ![x 0, x 1, x 2]
        (by simpa [Fin.sum_univ_three] using h1)
      have hx0 : x 0 = 0 := h012 0
      have hx1 : x 1 = 0 := h012 1
      have hx2 : x 2 = 0 := h012 2
      have h2 : x 3 • (1 : M3 K) + x 4 • A + x 5 • A ^ 2 = 0 := by
        have h2' := congrArg Prod.snd hx
        simpa [Φ, hx1, hx2] using h2'
      have h345 := (Fintype.linearIndependent_iff.mp hli) ![x 3, x 4, x 5]
        (by simpa [Fin.sum_univ_three] using h2)
      ext i
      fin_cases i
      · exact hx0
      · exact hx1
      · exact hx2
      · exact h345 0
      · exact h345 1
      · exact h345 2
    · rintro rfl; simp
  have hcomm_D (x : Fin 6 → K) :
      comm B (Φ x).2 = -Ψ x := by
    dsimp [Φ, Ψ]
    rw [comm_add_right, comm_add_right, comm_add_right, comm_add_right,
      comm_smul_right, comm_smul_right, comm_smul_right, comm_smul_right, comm_smul_right,
      comm_one_right, comm_self, comm_anticomm_right, smul_zero, smul_zero, zero_add, add_zero]
    rw [comm_antisymm B A, comm_antisymm B (A ^ 2), comm_antisymm (B ^ 2) A]
    simp only [smul_neg]; abel
  have hΦ_mem (x : Fin 6 → K) : Φ x ∈ maninSub A B ↔ x ∈ LinearMap.ker Ψ := by
    rw [LinearMap.mem_ker]
    constructor
    · intro hmem
      have hB : comm B (Φ x).2 = 0 := sub_eq_zero.mpr hmem.2.1
      rw [hcomm_D] at hB
      exact neg_eq_zero.mp hB
    · intro hΨ
      refine ⟨?_, ?_, ?_⟩
      · exact polySub_le_cent A ((mem_polySub_iff A _).mpr ⟨x 0, x 1, x 2, rfl⟩)
      · exact sub_eq_zero.mp (by rw [← comm, hcomm_D, hΨ, neg_zero])
      · change comm A (Φ x).2 = comm (Φ x).1 B
        rw [comm_antisymm (Φ x).1 B]
        dsimp [Φ]
        rw [comm_add_right, comm_add_right, comm_add_right, comm_add_right,
          comm_smul_right, comm_smul_right, comm_smul_right, comm_smul_right, comm_smul_right,
          comm_one_right, comm_self, show comm A (A ^ 2) = 0 by simp [comm, sq, mul_assoc],
          comm_anticomm_left, smul_zero, smul_zero, smul_zero, zero_add, zero_add, zero_add]
        rw [comm_add_right, comm_add_right, comm_smul_right, comm_smul_right, comm_smul_right,
          comm_one_right, smul_zero, zero_add, comm_antisymm B A, comm_antisymm B (A ^ 2)]
        simp only [smul_neg]; abel
  have hsurj : ∀ Y ∈ maninSub A B, ∃ x ∈ LinearMap.ker Ψ, Φ x = Y := by
    rintro ⟨C, D⟩ hmem
    have hC : C ∈ polySub A := cent_eq_polySub_of_regular hreg ▸ hmem.1
    obtain ⟨c0, c1, c2, rfl⟩ := (mem_polySub_iff A C).mp hC
    let R : M3 K := D - c1 • B - c2 • (A * B + B * A)
    have hR : R ∈ cent A := by
      change A * R = R * A
      apply sub_eq_zero.mp
      change comm A R = 0
      dsimp [R]
      rw [comm_sub_right, comm_sub_right, comm_smul_right, comm_smul_right, comm_anticomm_left]
      have h3 : comm A D = (c0 • 1 + c1 • A + c2 • A ^ 2) * B - B * (c0 • 1 + c1 • A + c2 • A ^ 2) :=
        hmem.2.2
      rw [h3]
      change comm (c0 • 1 + c1 • A + c2 • A ^ 2) B - c1 • comm A B - c2 • comm (A ^ 2) B = 0
      rw [comm_add_left, comm_add_left, comm_smul_left, comm_smul_left, comm_smul_left,
        comm_one_left, smul_zero, zero_add]
      abel
    have hRpoly : R ∈ polySub A := cent_eq_polySub_of_regular hreg ▸ hR
    obtain ⟨d0, d1, d2, hReq⟩ := (mem_polySub_iff A R).mp hRpoly
    let x : Fin 6 → K := ![c0, c1, c2, d0, d1, d2]
    have hΦx : Φ x = (c0 • 1 + c1 • A + c2 • A ^ 2, D) := by
      apply Prod.ext
      · rfl
      · change d0 • 1 + d1 • A + d2 • A ^ 2 + c1 • B + c2 • (A * B + B * A) = D
        rw [← hReq]; dsimp [R]; abel
    exact ⟨x, (hΦ_mem x).mp (hΦx.symm ▸ hmem), hΦx⟩
  have hker_eq : Module.finrank K (maninSub A B) = Module.finrank K (LinearMap.ker Ψ) := by
    let f : LinearMap.ker Ψ →ₗ[K] maninSub A B :=
      { toFun := fun x => ⟨Φ x.1, (hΦ_mem x.1).mpr x.2⟩
        map_add' := fun x y => Subtype.ext (map_add Φ x.1 y.1)
        map_smul' := fun r x => Subtype.ext (map_smul Φ r x.1) }
    let e : LinearMap.ker Ψ ≃ₗ[K] maninSub A B := LinearEquiv.ofBijective f
      ⟨fun x y h => Subtype.ext (hΦ_inj (congrArg Subtype.val h)),
       fun Y => let ⟨x, hx, hΦx⟩ := hsurj Y.1 Y.2; ⟨⟨x, hx⟩, Subtype.ext hΦx⟩⟩
    exact e.finrank_eq.symm
  have hrange_eq : LinearMap.range Ψ =
      Submodule.span K ({comm A B, comm (A ^ 2) B, comm A (B ^ 2)} : Set (M3 K)) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      refine Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · rw [Submodule.span_le]
      intro Y hY
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hY
      rcases hY with rfl | rfl | rfl
      · exact ⟨![0, 0, 0, 0, 1, 0], by simp [Ψ]⟩
      · exact ⟨![0, 0, 0, 0, 0, 1], by simp [Ψ]⟩
      · exact ⟨![0, 0, 1, 0, 0, 0], by simp [Ψ]⟩
  have hrt := LinearMap.finrank_range_add_finrank_ker Ψ
  have hfin6 : Module.finrank K (Fin 6 → K) = 6 := by
    rw [Module.finrank_pi_fintype K]; simp
  rw [hrange_eq, ← hker_eq, hfin6] at hrt
  unfold mdim
  omega

lemma mdim_regular_mem {A : M3 K} (hreg : IsRegular A) (B : M3 K) :
    mdim A B ∈ ({3, 4, 5, 6} : Finset ℕ) := by
  classical
  have h := mdim_regular_add_finrank hreg B
  have hle : Module.finrank K (Submodule.span K ({comm A B, comm (A ^ 2) B, comm A (B ^ 2)} : Set (M3 K))) ≤ 3 := by
    have hcard : ({comm A B, comm (A ^ 2) B, comm A (B ^ 2)} : Set (M3 K)).toFinset.card ≤ 3 := by
      have hsub : ({comm A B, comm (A ^ 2) B, comm A (B ^ 2)} : Set (M3 K)).toFinset ⊆
          ({comm A B, comm (A ^ 2) B, comm A (B ^ 2)} : Finset (M3 K)) := by
        intro x hx; simp only [Set.mem_toFinset, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        simp [hx]
      exact (Finset.card_le_card hsub).trans (by
        calc ({comm A B, comm (A ^ 2) B, comm A (B ^ 2)} : Finset (M3 K)).card
            ≤ ({comm (A ^ 2) B, comm A (B ^ 2)} : Finset (M3 K)).card + 1 := Finset.card_insert_le _ _
          _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
          _ = 3 := rfl)
    exact (finrank_span_le_card (R := K) _).trans hcard
  have hm : mdim A B = 3 ∨ mdim A B = 4 ∨ mdim A B = 5 ∨ mdim A B = 6 := by omega
  rcases hm with hm | hm | hm | hm <;> simp [hm]

lemma mdim_regular_eq_six_iff {A : M3 K} (hreg : IsRegular A) (B : M3 K) :
    mdim A B = 6 ↔ B ∈ polySub A := by
  have h := mdim_regular_add_finrank hreg B
  constructor
  · intro h6
    have h0 : Module.finrank K
        (Submodule.span K ({comm A B, comm (A ^ 2) B, comm A (B ^ 2)} : Set (M3 K))) = 0 := by omega
    have hbot : Submodule.span K ({comm A B, comm (A ^ 2) B, comm A (B ^ 2)} : Set (M3 K)) = ⊥ :=
      Submodule.finrank_eq_zero.mp h0
    have hcomm0 : comm A B = 0 := by
      have hmem : comm A B ∈ (⊥ : Submodule K (M3 K)) := hbot ▸ Submodule.subset_span (by simp)
      exact (Submodule.mem_bot K).mp hmem
    rw [← cent_eq_polySub_of_regular hreg]
    exact sub_eq_zero.mp hcomm0
  · intro hB
    have hAB : comm A B = 0 := sub_eq_zero.mpr (polySub_le_cent A hB)
    have hA2B : comm (A ^ 2) B = 0 := by
      have h1 : A * B = B * A := polySub_le_cent A hB
      change A ^ 2 * B - B * A ^ 2 = 0
      rw [sq, mul_assoc, h1, ← mul_assoc, h1, mul_assoc, sub_self]
    have hAB2 : comm A (B ^ 2) = 0 := by
      have h1 : A * B = B * A := polySub_le_cent A hB
      change A * B ^ 2 - B ^ 2 * A = 0
      rw [sq, ← mul_assoc, h1, mul_assoc, h1, ← mul_assoc, sub_self]
    have hbot : Submodule.span K ({comm A B, comm (A ^ 2) B, comm A (B ^ 2)} : Set (M3 K)) = ⊥ := by
      rw [hAB, hA2B, hAB2, Submodule.span_eq_bot]; simp
    rw [hbot, finrank_bot, add_zero] at h
    exact h

lemma mdim_regular_eq_five_iff {A : M3 K} (hreg : IsRegular A) (B : M3 K) :
    mdim A B = 5 ↔ B ∉ polySub A ∧ ∃ P ∈ polySub A, IsDeg2 P ∧ B ∈ cent P := by
  have h := mdim_regular_add_finrank hreg B
  constructor
  · intro h5
    have hB_not : B ∉ polySub A := fun hB => by
      have := (mdim_regular_eq_six_iff hreg B).mpr hB; omega
    refine ⟨hB_not, ?_⟩
    have h1 : Module.finrank K
        (Submodule.span K ({comm A B, comm (A ^ 2) B, comm A (B ^ 2)} : Set (M3 K))) = 1 := by omega
    have hAB_ne : comm A B ≠ 0 := fun h0 => hB_not (cent_eq_polySub_of_regular hreg ▸ sub_eq_zero.mp h0)
    have hspan_eq : Submodule.span K ({comm A B} : Set (M3 K)) =
        Submodule.span K ({comm A B, comm (A ^ 2) B, comm A (B ^ 2)} : Set (M3 K)) := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_singleton_le_iff_mem]; exact Submodule.subset_span (by simp)
      · rw [finrank_span_singleton hAB_ne, h1]
    have hA2B_mem : comm (A ^ 2) B ∈ Submodule.span K ({comm A B} : Set (M3 K)) :=
      hspan_eq.symm ▸ Submodule.subset_span (by simp)
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hA2B_mem
    let P : M3 K := A ^ 2 - t • A
    have hP_poly : P ∈ polySub A :=
      (mem_polySub_iff A P).mpr ⟨0, -t, 1, by simp [P]; abel⟩
    have hP_not_scal : ¬ IsScalar P := by
      rintro ⟨s, hs⟩
      have hli := linearIndependent_poly_of_regular hreg
      have hcomb : (-s) • (1 : M3 K) + (-t) • A + (1 : K) • A ^ 2 = 0 := by
        have h0 : A ^ 2 - t • A - s • (1 : M3 K) = 0 := sub_eq_zero.mpr hs
        calc (-s) • (1 : M3 K) + (-t) • A + (1 : K) • A ^ 2
            = A ^ 2 - t • A - s • (1 : M3 K) := by simp only [neg_smul, one_smul]; abel
          _ = 0 := h0
      have h2 := (Fintype.linearIndependent_iff.mp hli) ![-s, -t, 1]
        (by simpa [Fin.sum_univ_three] using hcomb) 2
      exact one_ne_zero h2
    have hPB : B ∈ cent P := by
      change P * B = B * P
      apply sub_eq_zero.mp
      change comm P B = 0
      dsimp [P]
      rw [comm_sub_left, comm_smul_left, ← ht, sub_self]
    have hP_deg2 : IsDeg2 P := by
      by_contra hP_ndeg2
      have hPreg : IsRegular P := ⟨hP_not_scal, hP_ndeg2⟩
      have hA_centP : A ∈ cent P := by
        have hPA : P ∈ cent A := polySub_le_cent A hP_poly
        exact hPA.symm
      have hA_in_polyP : A ∈ polySub P := cent_eq_polySub_of_regular hPreg ▸ hA_centP
      obtain ⟨a0, a1, a2, hAeq⟩ := (mem_polySub_iff P A).mp hA_in_polyP
      have hAB0 : A * B = B * A := by
        have hPB' : P * B = B * P := hPB
        have hP2B : P ^ 2 * B = B * P ^ 2 := by
          rw [sq, mul_assoc, hPB', ← mul_assoc, hPB', mul_assoc]
        rw [hAeq]
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hPB', hP2B]
      exact hB_not (cent_eq_polySub_of_regular hreg ▸ hAB0)
    exact ⟨P, hP_poly, hP_deg2, hPB⟩
  · rintro ⟨hB_not, P, hP_poly, hP_deg2, hPB⟩
    obtain ⟨c0, c1, c2, hPeq⟩ := (mem_polySub_iff A P).mp hP_poly
    have hAB_ne : comm A B ≠ 0 := fun h0 => hB_not (cent_eq_polySub_of_regular hreg ▸ sub_eq_zero.mp h0)
    have hc2 : c2 ≠ 0 := by
      intro h0
      rw [h0, zero_smul, add_zero] at hPeq
      have hc1 : c1 ≠ 0 := by
        intro h1
        rw [h1, zero_smul, add_zero] at hPeq
        exact not_isScalar_of_isDeg2 hP_deg2 ⟨c0, hPeq⟩
      have hPB0 : comm P B = 0 := sub_eq_zero.mpr hPB
      rw [hPeq, comm_add_left, comm_smul_left, comm_smul_left, comm_one_left, smul_zero, zero_add] at hPB0
      exact hAB_ne ((smul_eq_zero.mp hPB0).resolve_left hc1)
    have hA2B_mem : comm (A ^ 2) B ∈ Submodule.span K ({comm A B} : Set (M3 K)) := by
      have hPB0 : comm P B = 0 := sub_eq_zero.mpr hPB
      rw [hPeq, comm_add_left, comm_add_left, comm_smul_left, comm_smul_left, comm_smul_left,
        comm_one_left, smul_zero, zero_add] at hPB0
      have h' : comm (A ^ 2) B = (-(c2⁻¹ * c1)) • comm A B := by
        have h1 : c2 • comm (A ^ 2) B = -(c1 • comm A B) := eq_neg_of_add_eq_zero_right hPB0
        calc comm (A ^ 2) B = c2⁻¹ • (c2 • comm (A ^ 2) B) := by
              rw [smul_smul, inv_mul_cancel₀ hc2, one_smul]
          _ = c2⁻¹ • (-(c1 • comm A B)) := by rw [h1]
          _ = (-(c2⁻¹ * c1)) • comm A B := by rw [smul_neg, smul_smul, neg_smul]
      rw [h']; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hA_centP : A ∈ cent P := (polySub_le_cent A hP_poly).symm
    obtain ⟨t, ht⟩ := comm_sq_of_mem_cent_deg2 hP_deg2 hA_centP hPB
    have hAB2_mem : comm A (B ^ 2) ∈ Submodule.span K ({comm A B} : Set (M3 K)) := by
      rw [ht]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hspan_eq : Submodule.span K ({comm A B, comm (A ^ 2) B, comm A (B ^ 2)} : Set (M3 K)) =
        Submodule.span K ({comm A B} : Set (M3 K)) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        intro Y hY
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hY
        rcases hY with rfl | rfl | rfl
        · exact Submodule.subset_span rfl
        · exact hA2B_mem
        · exact hAB2_mem
      · rw [Submodule.span_singleton_le_iff_mem]; exact Submodule.subset_span (by simp)
    rw [hspan_eq, finrank_span_singleton hAB_ne] at h
    omega

lemma mdim_regular_eq_four_iff {A : M3 K} (hreg : IsRegular A) (B : M3 K) :
    mdim A B = 4 ↔ mdim A B ≤ 4 ∧ ∃! β : K, IsDeg2 (B - β • A) := by
  have h := mdim_regular_add_finrank hreg B
  have hdep_iff : ¬ LinearIndependent K ![comm A B, comm (A ^ 2) B] ↔ 5 ≤ mdim A B := by
    constructor
    · intro hdep
      rw [Fintype.linearIndependent_iff] at hdep
      push Not at hdep
      obtain ⟨c, hc, j, hj⟩ := hdep
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      by_cases hB : B ∈ polySub A
      · rw [(mdim_regular_eq_six_iff hreg B).mpr hB]; omega
      · have hAB_ne : comm A B ≠ 0 := fun h0 => hB (cent_eq_polySub_of_regular hreg ▸ sub_eq_zero.mp h0)
        have hc1 : c 1 ≠ 0 := by
          intro h1
          rw [h1, zero_smul, add_zero] at hc
          have hc0 : c 0 = 0 := (smul_eq_zero.mp hc).resolve_right hAB_ne
          fin_cases j <;> contradiction
        let P : M3 K := c 0 • A + c 1 • A ^ 2
        have hP_poly : P ∈ polySub A := (mem_polySub_iff A P).mpr ⟨0, c 0, c 1, by simp [P]⟩
        have hPB : B ∈ cent P := by
          change P * B = B * P
          apply sub_eq_zero.mp
          change comm P B = 0
          dsimp [P]; rw [comm_add_left, comm_smul_left, comm_smul_left]; exact hc
        have hP_nscal : ¬ IsScalar P := by
          rintro ⟨s, hs⟩
          have hli := linearIndependent_poly_of_regular hreg
          have hcomb : (-s) • (1 : M3 K) + c 0 • A + c 1 • A ^ 2 = 0 := by
            have h0 : c 0 • A + c 1 • A ^ 2 - s • (1 : M3 K) = 0 := sub_eq_zero.mpr hs
            calc (-s) • (1 : M3 K) + c 0 • A + c 1 • A ^ 2
                = c 0 • A + c 1 • A ^ 2 - s • (1 : M3 K) := by simp only [neg_smul]; abel
              _ = 0 := h0
          exact hc1 ((Fintype.linearIndependent_iff.mp hli) ![-s, c 0, c 1]
            (by simpa [Fin.sum_univ_three] using hcomb) 2)
        have hP_deg2 : IsDeg2 P := by
          by_contra hnd
          have hPreg : IsRegular P := ⟨hP_nscal, hnd⟩
          have hA_in : A ∈ polySub P := cent_eq_polySub_of_regular hPreg ▸ (polySub_le_cent A hP_poly).symm
          obtain ⟨a0, a1, a2, hAeq⟩ := (mem_polySub_iff P A).mp hA_in
          have hPB' : P * B = B * P := hPB
          have hP2B : P ^ 2 * B = B * P ^ 2 := by
            rw [sq, mul_assoc, hPB', ← mul_assoc, hPB', mul_assoc]
          exact hB (cent_eq_polySub_of_regular hreg ▸ by
            change A * B = B * A; rw [hAeq]
            simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hPB', hP2B])
        rw [(mdim_regular_eq_five_iff hreg B).mpr ⟨hB, P, hP_poly, hP_deg2, hPB⟩]
    · intro hge5 hli2
      have hspan2 : Module.finrank K (Submodule.span K ({comm A B, comm (A ^ 2) B} : Set (M3 K))) = 2 := by
        have hset : ({comm A B, comm (A ^ 2) B} : Set (M3 K)) = Set.range ![comm A B, comm (A ^ 2) B] := by
          ext x; simp [or_comm]
        rw [hset, finrank_span_eq_card hli2, Fintype.card_fin]
      have hmono : Module.finrank K (Submodule.span K ({comm A B, comm (A ^ 2) B} : Set (M3 K))) ≤
          Module.finrank K (Submodule.span K ({comm A B, comm (A ^ 2) B, comm A (B ^ 2)} : Set (M3 K))) :=
        Submodule.finrank_mono (Submodule.span_mono (by intro x hx; simp at hx ⊢; tauto))
      omega
  have hdeg2_rel (β : K) (hM : IsDeg2 (B - β • A)) :
      ∃ α : K, comm A (B ^ 2) = α • comm A B + β • comm (A ^ 2) B := by
    rcases hM with ⟨c, u, v, hu, hv, hMeq⟩
    let M := B - β • A
    have hMsq : M ^ 2 = (c + c + dot3 v u) • M + (-(c * c + c * dot3 v u)) • (1 : M3 K) := by
      have hR : M - c • 1 = rankOne u v := by dsimp [M]; rw [hMeq]; abel
      have hR2 : (M - c • 1) ^ 2 = (dot3 v u) • (M - c • 1) := by rw [hR, rankOne_sq]
      ext i j
      have h2 := congrFun (congrFun hR2 i) j
      simp only [sq, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul] at h2 ⊢
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, mul_ite, ite_mul, mul_zero, zero_mul,
        mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h2
      split_ifs at h2 ⊢ <;> linear_combination h2
    refine ⟨c + c + dot3 v u, ?_⟩
    have h1 := comm_sq_sub A B β
    change comm A (M ^ 2) = comm A (B ^ 2) - β • comm (A ^ 2) B at h1
    rw [hMsq, comm_add_right, comm_smul_right, comm_smul_right, comm_one_right, smul_zero, add_zero] at h1
    have hAM : comm A M = comm A B := by
      dsimp [M]; rw [comm_sub_right, comm_smul_right, comm_self, smul_zero, sub_zero]
    rw [hAM] at h1
    exact eq_add_of_sub_eq h1.symm
  constructor
  · intro h4
    refine ⟨by omega, ?_⟩
    have hli2 : LinearIndependent K ![comm A B, comm (A ^ 2) B] := by
      by_contra hdep; have := hdep_iff.mp hdep; omega
    have hspan2 : Module.finrank K (Submodule.span K ({comm A B, comm (A ^ 2) B} : Set (M3 K))) = 2 := by
      have hset : ({comm A B, comm (A ^ 2) B} : Set (M3 K)) = Set.range ![comm A B, comm (A ^ 2) B] := by
        ext x; simp [or_comm]
      rw [hset, finrank_span_eq_card hli2, Fintype.card_fin]
    have hspan_eq : Submodule.span K ({comm A B, comm (A ^ 2) B} : Set (M3 K)) =
        Submodule.span K ({comm A B, comm (A ^ 2) B, comm A (B ^ 2)} : Set (M3 K)) := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact Submodule.span_mono (by intro x hx; simp at hx ⊢; tauto)
      · omega
    have hAB2_mem : comm A (B ^ 2) ∈ Submodule.span K ({comm A B, comm (A ^ 2) B} : Set (M3 K)) :=
      hspan_eq.symm ▸ Submodule.subset_span (by simp)
    rw [Submodule.mem_span_pair] at hAB2_mem
    obtain ⟨α, β, hαβ⟩ := hAB2_mem
    let M : M3 K := B - β • A
    have hM_centA : M ^ 2 - α • M ∈ cent A := by
      change A * (M ^ 2 - α • M) = (M ^ 2 - α • M) * A
      apply sub_eq_zero.mp
      change comm A (M ^ 2 - α • M) = 0
      rw [comm_sub_right, comm_smul_right, comm_sq_sub]
      have hAM : comm A M = comm A B := by
        dsimp [M]; rw [comm_sub_right, comm_smul_right, comm_self, smul_zero, sub_zero]
      rw [hAM, ← hαβ]; abel
    have hM_polyA : M ^ 2 - α • M ∈ polySub A := cent_eq_polySub_of_regular hreg ▸ hM_centA
    have hM_scal : IsScalar (M ^ 2 - α • M) := by
      by_contra hns
      obtain ⟨c0, c1, c2, hQeq⟩ := (mem_polySub_iff A (M ^ 2 - α • M)).mp hM_polyA
      have hQ_comm_M : comm (M ^ 2 - α • M) M = 0 := by
        simp only [comm, sub_mul, mul_sub, sq, smul_mul_assoc, mul_smul_comm, mul_assoc]; abel
      have hQ_comm_B : comm (M ^ 2 - α • M) B = 0 := by
        have hQA : comm (M ^ 2 - α • M) A = 0 := (sub_eq_zero.mpr hM_centA.symm)
        have hB_eq : B = M + β • A := by dsimp [M]; abel
        rw [hB_eq, comm_add_right, comm_smul_right, hQ_comm_M, hQA, smul_zero, add_zero]
      rw [hQeq, comm_add_left, comm_add_left, comm_smul_left, comm_smul_left, comm_smul_left,
        comm_one_left, smul_zero, zero_add] at hQ_comm_B
      have hc12 := (Fintype.linearIndependent_iff.mp hli2) ![c1, c2]
        (by simpa [Fin.sum_univ_two] using hQ_comm_B)
      have hc1_0 : c1 = 0 := hc12 0
      have hc2_0 : c2 = 0 := hc12 1
      exact hns ⟨c0, by rw [hQeq, hc1_0, hc2_0, zero_smul, zero_smul, add_zero, add_zero]⟩
    obtain ⟨γ, hγ⟩ := hM_scal
    have hM_nscal : ¬ IsScalar M := by
      rintro ⟨s, hs⟩
      have hB_poly : B ∈ polySub A := (mem_polySub_iff A B).mpr ⟨s, β, 0, by
        have : B = M + β • A := by dsimp [M]; abel
        rw [this, hs, zero_smul, add_zero]⟩
      have := (mdim_regular_eq_six_iff hreg B).mpr hB_poly; omega
    have hM_deg2 : IsDeg2 M := isDeg2_of_sq_mem_span hM_nscal (t := α) (s := γ) (by
      calc M ^ 2 = (M ^ 2 - α • M) + α • M := (sub_add_cancel _ _).symm
        _ = γ • 1 + α • M := by rw [hγ]
        _ = α • M + γ • 1 := add_comm _ _)
    refine ⟨β, hM_deg2, fun β' hM' => ?_⟩
    obtain ⟨α', hα'β'⟩ := hdeg2_rel β' hM'
    have hdiff : (α - α') • comm A B + (β - β') • comm (A ^ 2) B = 0 := by
      simp only [sub_smul]
      calc α • comm A B - α' • comm A B + (β • comm (A ^ 2) B - β' • comm (A ^ 2) B)
          = (α • comm A B + β • comm (A ^ 2) B) - (α' • comm A B + β' • comm (A ^ 2) B) := by abel
        _ = comm A (B ^ 2) - comm A (B ^ 2) := by rw [hαβ, ← hα'β']
        _ = 0 := sub_self _
    have h01 := (Fintype.linearIndependent_iff.mp hli2) ![α - α', β - β']
      (by simpa [Fin.sum_univ_two] using hdiff)
    exact (sub_eq_zero.mp (h01 1)).symm
  · rintro ⟨hle4, β, hM, _⟩
    obtain ⟨α, hαβ⟩ := hdeg2_rel β hM
    have hspan_le : Submodule.span K ({comm A B, comm (A ^ 2) B, comm A (B ^ 2)} : Set (M3 K)) ≤
        Submodule.span K ({comm A B, comm (A ^ 2) B} : Set (M3 K)) := by
      rw [Submodule.span_le]
      intro Y hY
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hY
      rcases hY with rfl | rfl | rfl
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · rw [hαβ]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hle2 : Module.finrank K (Submodule.span K ({comm A B, comm (A ^ 2) B} : Set (M3 K))) ≤ 2 := by
      classical
      have hcard : ({comm A B, comm (A ^ 2) B} : Set (M3 K)).toFinset.card ≤ 2 := by
        have hsub : ({comm A B, comm (A ^ 2) B} : Set (M3 K)).toFinset ⊆
            ({comm A B, comm (A ^ 2) B} : Finset (M3 K)) := by
          intro x hx; simp only [Set.mem_toFinset, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          simp [hx]
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      exact (finrank_span_le_card (R := K) _).trans hcard
    have hmono := Submodule.finrank_mono hspan_le
    omega

/-! ### Section 4: Unified Region II classification (`mdim` of two rank-1 matrices) -/

def Parallel (x y : Fin 3 → K) : Prop := ∃ c : K, c ≠ 0 ∧ y = c • x

lemma dot3_mulVec (v : Fin 3 → K) (M : M3 K) (u : Fin 3 → K) :
    dot3 v (M.mulVec u) = dot3 (Mᵀ.mulVec v) u := by
  simp only [dot3, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma rankOne_mul_matrix (u v : Fin 3 → K) (M : M3 K) :
    rankOne u v * M = rankOne u (Mᵀ.mulVec v) := by
  ext i j
  simp only [Matrix.mul_apply, rankOne, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma matrix_mul_rankOne (M : M3 K) (u v : Fin 3 → K) :
    M * rankOne u v = rankOne (M.mulVec u) v := by
  ext i j
  simp only [Matrix.mul_apply, rankOne, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma mem_cent_rankOne_iff {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0) (C : M3 K) :
    C ∈ cent (rankOne u v) ↔ ∃ α : K, C.mulVec u = α • u ∧ Cᵀ.mulVec v = α • v := by
  change rankOne u v * C = C * rankOne u v ↔ _
  rw [rankOne_mul_matrix, matrix_mul_rankOne]
  constructor
  · intro h
    have ⟨i, hi⟩ : ∃ i, u i ≠ 0 := Function.ne_iff.mp hu
    have ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hv
    let α : K := (C.mulVec u) i * (u i)⁻¹
    refine ⟨α, ?_, ?_⟩
    · ext k
      have hkj : u k * (Cᵀ.mulVec v) j = (C.mulVec u) k * v j := by
        have := congrFun (congrFun h k) j
        simpa [rankOne] using this
      have hij : u i * (Cᵀ.mulVec v) j = (C.mulVec u) i * v j := by
        have := congrFun (congrFun h i) j
        simpa [rankOne] using this
      simp only [Pi.smul_apply, smul_eq_mul, α]
      apply mul_right_cancel₀ hj
      apply mul_left_cancel₀ hi
      calc u i * ((C.mulVec u) k * v j) = u i * (u k * (Cᵀ.mulVec v) j) := by rw [← hkj]
        _ = u k * (u i * (Cᵀ.mulVec v) j) := by ring
        _ = u k * ((C.mulVec u) i * v j) := by rw [hij]
        _ = u i * ((C.mulVec u) i * (u i)⁻¹ * u k * v j) := by field_simp [hi]
    · ext k
      have hik : u i * (Cᵀ.mulVec v) k = (C.mulVec u) i * v k := by
        have := congrFun (congrFun h i) k
        simpa [rankOne] using this
      simp only [Pi.smul_apply, smul_eq_mul, α]
      apply mul_left_cancel₀ hi
      rw [hik]; field_simp [hi]
  · rintro ⟨α, h1, h2⟩
    rw [h1, h2]
    ext i j
    simp only [rankOne, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    ring

lemma finrank_cent_E00 : Module.finrank K (cent (E00 : M3 K)) = 5 := by
  let e : cent (E00 : M3 K) ≃ₗ[K] (Fin 5 → K) :=
    { toFun := fun C => ![C.1 0 0, C.1 1 1, C.1 1 2, C.1 2 1, C.1 2 2]
      invFun := fun x => ⟨Matrix.of ![![x 0, 0, 0], ![0, x 1, x 2], ![0, x 3, x 4]], by
        change E00 * _ = _ * E00
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [E00, rankOne, Matrix.mul_apply, Fin.sum_univ_three, Pi.single_apply]⟩
      map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl
      left_inv := fun C => by
        obtain ⟨h01, h02, h10, h20⟩ := cent_E00_entries C.2
        apply Subtype.ext; ext i j
        fin_cases i <;> fin_cases j <;> simp [h01, h02, h10, h20]
      right_inv := fun x => by ext i; fin_cases i <;> rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype K]; simp

lemma finrank_cent_E02 : Module.finrank K (cent (E02 : M3 K)) = 5 := by
  let e : cent (E02 : M3 K) ≃ₗ[K] (Fin 5 → K) :=
    { toFun := fun C => ![C.1 0 0, C.1 0 1, C.1 0 2, C.1 1 1, C.1 1 2]
      invFun := fun x => ⟨Matrix.of ![![x 0, x 1, x 2], ![0, x 3, x 4], ![0, 0, x 0]], by
        change E02 * _ = _ * E02
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [E02, rankOne, Matrix.mul_apply, Fin.sum_univ_three, Pi.single_apply]⟩
      map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl
      left_inv := fun C => by
        obtain ⟨h10, h20, h21, h00⟩ := cent_E02_entries C.2
        apply Subtype.ext; ext i j
        fin_cases i <;> fin_cases j <;> simp [h10, h20, h21, h00]
      right_inv := fun x => by ext i; fin_cases i <;> rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype K]; simp

lemma finrank_cent_of_isScalar {A : M3 K} (h : IsScalar A) :
    Module.finrank K (cent A) = 9 := by
  rcases h with ⟨c, rfl⟩
  have htop : cent (c • (1 : M3 K)) = ⊤ := by
    ext X; simp [cent]
  rw [htop, finrank_top]
  have e : M3 K ≃ₗ[K] (Fin 3 × Fin 3 → K) :=
    { toFun := fun M p => M p.1 p.2
      invFun := fun f => Matrix.of fun i j => f (i, j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype K]; simp

lemma finrank_cent_of_isDeg2 {A : M3 K} (h : IsDeg2 A) :
    Module.finrank K (cent A) = 5 := by
  rcases h with ⟨c, u, v, hu, hv, rfl⟩
  have hshift : cent (c • 1 + rankOne u v) = cent (rankOne u v) := by
    ext X
    change (c • 1 + rankOne u v) * X = X * (c • 1 + rankOne u v) ↔ rankOne u v * X = X * rankOne u v
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    constructor <;> intro hX <;> [exact add_left_cancel hX; rw [hX]]
  rw [hshift]
  have hconj (g : GL (Fin 3) K) (X : M3 K) :
      Module.finrank K (cent (g.1 * X * g.2)) = Module.finrank K (cent X) := by
    have h1 := mdim_conj g (0 : M3 K) X
    have h0 : g.1 * (0 : M3 K) * g.2 = 0 := by simp
    rw [h0] at h1
    have hL := mdim_scalar_left (0 : K) (g.1 * X * g.2)
    have hR := mdim_scalar_left (0 : K) X
    simp only [zero_smul] at hL hR
    omega
  by_cases hdot : dot3 v u = 0
  · obtain ⟨g, hg⟩ := exists_conj_E02 hu hv hdot
    rw [← hconj g, hg, finrank_cent_E02]
  · obtain ⟨g, hg⟩ := exists_conj_E00 hu hv hdot
    have hsmul : cent ((dot3 v u) • (E00 : M3 K)) = cent E00 := by
      ext X
      change ((dot3 v u) • E00) * X = X * ((dot3 v u) • E00) ↔ E00 * X = X * E00
      simp only [smul_mul_assoc, mul_smul_comm]
      exact ⟨fun hX => smul_right_injective (M3 K) hdot hX, fun hX => by rw [hX]⟩
    rw [← hconj g, hg, hsmul, finrank_cent_E00]

lemma mdim_transpose (A B : M3 K) : mdim Aᵀ Bᵀ = mdim A B := by
  unfold mdim
  let e : maninSub A B ≃ₗ[K] maninSub Aᵀ Bᵀ :=
    { toFun := fun Y => ⟨(Y.1.1ᵀ, Y.1.2ᵀ), by
        rcases Y with ⟨⟨C, D⟩, h1, h2, h3⟩
        refine ⟨by change Aᵀ * Cᵀ = Cᵀ * Aᵀ; rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, h1],
          by change Bᵀ * Dᵀ = Dᵀ * Bᵀ; rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, h2], ?_⟩
        change Aᵀ * Dᵀ - Dᵀ * Aᵀ = Cᵀ * Bᵀ - Bᵀ * Cᵀ
        have h3' := congrArg Matrix.transpose h3
        simp only [Matrix.transpose_sub, Matrix.transpose_mul] at h3'
        calc Aᵀ * Dᵀ - Dᵀ * Aᵀ = -(Dᵀ * Aᵀ - Aᵀ * Dᵀ) := by abel
          _ = -(Bᵀ * Cᵀ - Cᵀ * Bᵀ) := by rw [← h3']
          _ = Cᵀ * Bᵀ - Bᵀ * Cᵀ := by abel⟩
      invFun := fun Y => ⟨(Y.1.1ᵀ, Y.1.2ᵀ), by
        rcases Y with ⟨⟨C, D⟩, h1, h2, h3⟩
        refine ⟨by
            have h1' := congrArg Matrix.transpose h1
            simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using h1'.symm,
          by
            have h2' := congrArg Matrix.transpose h2
            simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using h2'.symm,
          ?_⟩
        have h3' := congrArg Matrix.transpose h3
        simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose] at h3'
        change A * Dᵀ - Dᵀ * A = Cᵀ * B - B * Cᵀ
        calc A * Dᵀ - Dᵀ * A = -(Dᵀ * A - A * Dᵀ) := by abel
          _ = -(B * Cᵀ - Cᵀ * B) := by rw [← h3']
          _ = Cᵀ * B - B * Cᵀ := by abel⟩
      map_add' := fun _ _ => Subtype.ext (Prod.ext (Matrix.transpose_add _ _) (Matrix.transpose_add _ _))
      map_smul' := fun _ _ => Subtype.ext (Prod.ext (Matrix.transpose_smul _ _) (Matrix.transpose_smul _ _))
      left_inv := fun ⟨⟨C, D⟩, _⟩ => Subtype.ext (Prod.ext (Matrix.transpose_transpose C) (Matrix.transpose_transpose D))
      right_inv := fun ⟨⟨C, D⟩, _⟩ => Subtype.ext (Prod.ext (Matrix.transpose_transpose C) (Matrix.transpose_transpose D)) }
  exact e.finrank_eq.symm

/-- Case `d = 10` of Region II: `B = c • A` with `c ≠ 0` and `IsDeg2 A`. -/
lemma mdim_rankOne_parallel_both {u₁ v₁ u₂ v₂ : Fin 3 → K}
    (hu₁ : u₁ ≠ 0) (hv₁ : v₁ ≠ 0) (hpu : Parallel u₁ u₂) (hpv : Parallel v₁ v₂) :
    mdim (rankOne u₁ v₁) (rankOne u₂ v₂) = 10 := by
  rcases hpu with ⟨a, ha, rfl⟩
  rcases hpv with ⟨b, hb, rfl⟩
  have hB : rankOne (a • u₁) (b • v₁) = (a * b) • rankOne u₁ v₁ := by
    ext i j; simp [rankOne]; ring
  rw [hB, mdim_symm, mdim_smul_left (mul_ne_zero ha hb), mdim_symm]
  unfold mdim
  let A := rankOne u₁ v₁
  let e : maninSub A A ≃ₗ[K] cent A × cent A :=
    { toFun := fun Y => (⟨Y.1.1, Y.2.1⟩, ⟨Y.1.2, Y.2.2.1⟩)
      invFun := fun Z => ⟨(Z.1.1, Z.2.1), ⟨Z.1.2, Z.2.2, by
        have h1 : A * Z.2.1 = Z.2.1 * A := Z.2.2
        have h2 : A * Z.1.1 = Z.1.1 * A := Z.1.2
        rw [h1, sub_self, ← h2, sub_self]⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  rw [e.finrank_eq, Module.finrank_prod,
    finrank_cent_of_isDeg2 (show IsDeg2 A from ⟨0, u₁, v₁, hu₁, hv₁, by simp [A]⟩)]

/-- Case `d = 8` of Region II: `u₁ ∥ u₂` and `v₁ ∦ v₂` (or vice versa via transpose). -/
lemma mdim_rankOne_parallel_u {u v₁ v₂ : Fin 3 → K}
    (hu : u ≠ 0) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hnp : ¬ Parallel v₁ v₂) :
    mdim (rankOne u v₁) (rankOne u v₂) = 8 := by
  classical
  -- Map `(C, D) ∈ cent (u v₁^T) × cent (u v₂^T)` to `Cᵀ v₂ + Dᵀ v₁ - α v₂ - β v₁ ∈ u^⊥` (dim 2)!
  let A := rankOne u v₁
  let B := rankOne u v₂
  have hα_uniq (C : M3 K) (α₁ α₂ : K) (h1 : C.mulVec u = α₁ • u) (h2 : C.mulVec u = α₂ • u) : α₁ = α₂ :=
    smul_left_injective K hu (h1.symm.trans h2)
  have hα_fun : ∃ α : cent A →ₗ[K] K, ∀ C : cent A, C.1.mulVec u = α C • u ∧ C.1ᵀ.mulVec v₁ = α C • v₁ := by
    have hex : ∀ C : cent A, ∃ a : K, C.1.mulVec u = a • u ∧ C.1ᵀ.mulVec v₁ = a • v₁ :=
      fun C => (mem_cent_rankOne_iff hu hv₁ C.1).mp C.2
    choose f hf using hex
    refine ⟨{
      toFun := f
      map_add' := fun C₁ C₂ => hα_uniq (C₁.1 + C₂.1) _ _ (hf (C₁ + C₂)).1 (by
        change (C₁.1 + C₂.1).mulVec u = (f C₁ + f C₂) • u
        rw [Matrix.add_mulVec, (hf C₁).1, (hf C₂).1, add_smul])
      map_smul' := fun r C => hα_uniq (r • C.1) _ _ (hf (r • C)).1 (by
        change (r • C.1).mulVec u = (r * f C) • u
        rw [Matrix.smul_mulVec, (hf C).1, smul_smul]) }, hf⟩
  have hβ_fun : ∃ β : cent B →ₗ[K] K, ∀ D : cent B, D.1.mulVec u = β D • u ∧ D.1ᵀ.mulVec v₂ = β D • v₂ := by
    have hex : ∀ D : cent B, ∃ b : K, D.1.mulVec u = b • u ∧ D.1ᵀ.mulVec v₂ = b • v₂ :=
      fun D => (mem_cent_rankOne_iff hu hv₂ D.1).mp D.2
    choose f hf using hex
    refine ⟨{
      toFun := f
      map_add' := fun D₁ D₂ => hα_uniq (D₁.1 + D₂.1) _ _ (hf (D₁ + D₂)).1 (by
        change (D₁.1 + D₂.1).mulVec u = (f D₁ + f D₂) • u
        rw [Matrix.add_mulVec, (hf D₁).1, (hf D₂).1, add_smul])
      map_smul' := fun r D => hα_uniq (r • D.1) _ _ (hf (r • D)).1 (by
        change (r • D.1).mulVec u = (r * f D) • u
        rw [Matrix.smul_mulVec, (hf D).1, smul_smul]) }, hf⟩
  obtain ⟨α, hα⟩ := hα_fun
  obtain ⟨β, hβ⟩ := hβ_fun
  let L : (cent A × cent B) →ₗ[K] (Fin 3 → K) :=
    { toFun := fun Z => Z.1.1ᵀ.mulVec v₂ + Z.2.1ᵀ.mulVec v₁ - α Z.1 • v₂ - β Z.2 • v₁
      map_add' := fun Z₁ Z₂ => by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Matrix.transpose_add,
          Matrix.add_mulVec, map_add, add_smul]; abel
      map_smul' := fun r Z => by
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, Matrix.transpose_smul,
          Matrix.smul_mulVec, map_smul, smul_eq_mul, smul_smul, RingHom.id_apply, smul_sub,
          smul_add] }
  -- `maninSub A B` is linearly equivalent to `ker L`!
  have hker_eq : Module.finrank K (maninSub A B) = Module.finrank K (LinearMap.ker L) := by
    have hmem_iff (Z : cent A × cent B) :
        (Z.1.1, Z.2.1) ∈ maninSub A B ↔ Z ∈ LinearMap.ker L := by
      rw [LinearMap.mem_ker]
      have h3 : A * Z.2.1 - Z.2.1 * A = Z.1.1 * B - B * Z.1.1 ↔
          rankOne u (Z.2.1ᵀ.mulVec v₁ - β Z.2 • v₁) = rankOne u (α Z.1 • v₂ - Z.1.1ᵀ.mulVec v₂) := by
        dsimp [A, B]
        rw [rankOne_mul_matrix, matrix_mul_rankOne, (hβ Z.2).1,
          matrix_mul_rankOne, rankOne_mul_matrix, (hα Z.1).1]
        have hsub (w₁ w₂ : Fin 3 → K) : rankOne u w₁ - rankOne u w₂ = rankOne u (w₁ - w₂) := by
          ext i j; simp [rankOne, mul_sub]
        have hsmul (c : K) (w : Fin 3 → K) : rankOne (c • u) w = rankOne u (c • w) := by
          ext i j; simp [rankOne]; ring
        rw [hsmul, hsmul, hsub, hsub]
      have hcancel (w₁ w₂ : Fin 3 → K) : rankOne u w₁ = rankOne u w₂ ↔ w₁ = w₂ := by
        constructor
        · intro h
          have ⟨i, hi⟩ : ∃ i, u i ≠ 0 := Function.ne_iff.mp hu
          ext j
          have hij := congrFun (congrFun h i) j
          simp only [rankOne, Matrix.of_apply] at hij
          exact mul_left_cancel₀ hi hij
        · rintro rfl; rfl
      constructor
      · intro hm
        have := h3.mp hm.2.2
        rw [hcancel] at this
        change Z.1.1ᵀ.mulVec v₂ + Z.2.1ᵀ.mulVec v₁ - α Z.1 • v₂ - β Z.2 • v₁ = 0
        calc Z.1.1ᵀ.mulVec v₂ + Z.2.1ᵀ.mulVec v₁ - α Z.1 • v₂ - β Z.2 • v₁
            = (Z.2.1ᵀ.mulVec v₁ - β Z.2 • v₁) - (α Z.1 • v₂ - Z.1.1ᵀ.mulVec v₂) := by abel
          _ = 0 := sub_eq_zero.mpr this
      · intro hL
        refine ⟨Z.1.2, Z.2.2, h3.mpr ((hcancel _ _).mpr ?_)⟩
        change Z.1.1ᵀ.mulVec v₂ + Z.2.1ᵀ.mulVec v₁ - α Z.1 • v₂ - β Z.2 • v₁ = 0 at hL
        calc Z.2.1ᵀ.mulVec v₁ - β Z.2 • v₁
            = (Z.1.1ᵀ.mulVec v₂ + Z.2.1ᵀ.mulVec v₁ - α Z.1 • v₂ - β Z.2 • v₁) +
                (α Z.1 • v₂ - Z.1.1ᵀ.mulVec v₂) := by abel
          _ = α Z.1 • v₂ - Z.1.1ᵀ.mulVec v₂ := by rw [hL, zero_add]
    let f : maninSub A B →ₗ[K] LinearMap.ker L :=
      { toFun := fun Y => ⟨(⟨Y.1.1, Y.2.1⟩, ⟨Y.1.2, Y.2.2.1⟩), (hmem_iff _).mp Y.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let g : LinearMap.ker L →ₗ[K] maninSub A B :=
      { toFun := fun Z => ⟨(Z.1.1.1, Z.1.2.1), (hmem_iff Z.1).mpr Z.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let e : maninSub A B ≃ₗ[K] LinearMap.ker L := LinearEquiv.ofLinear f g
      (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl)
    exact e.finrank_eq
  -- Show `range L = ker (dot3 u)` (dimension 2)!
  obtain ⟨φ, hφ⟩ := dot3_linear u
  have hrange_eq : LinearMap.range L = LinearMap.ker φ := by
    apply le_antisymm
    · rintro _ ⟨⟨C, D⟩, rfl⟩
      rw [LinearMap.mem_ker, hφ]
      dsimp [L]
      have hdot_add (x y : Fin 3 → K) : dot3 u (x + y) = dot3 u x + dot3 u y := by
        simp [dot3, mul_add, Finset.sum_add_distrib]
      have hdot_sub (x y : Fin 3 → K) : dot3 u (x - y) = dot3 u x - dot3 u y := by
        simp [dot3, mul_sub, Finset.sum_sub_distrib]
      have hdot_smul (c : K) (x : Fin 3 → K) : dot3 u (c • x) = c * dot3 u x := by
        simp only [dot3, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hdot_smul_any (x y : Fin 3 → K) (c : K) : dot3 x (c • y) = c * dot3 x y := by
        simp only [dot3, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hdot_symm (x y : Fin 3 → K) : dot3 x y = dot3 y x := by
        simp only [dot3]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hdot_sub, hdot_sub, hdot_add, hdot_smul, hdot_smul]
      have h1 : dot3 u (C.1ᵀ.mulVec v₂) = α C * dot3 u v₂ := by
        rw [hdot_symm u, ← dot3_mulVec, (hα C).1, hdot_smul_any, hdot_symm v₂]
      have h2 : dot3 u (D.1ᵀ.mulVec v₁) = β D * dot3 u v₁ := by
        rw [hdot_symm u, ← dot3_mulVec, (hβ D).1, hdot_smul_any, hdot_symm v₁]
      rw [h1, h2]; ring
    · -- For any `w ∈ ker φ` (i.e. `dot3 u w = 0`), since `v₁, v₂` are linearly independent,
      -- there exists `z : Fin 3 → K` with `dot3 v₁ z = 0` and `dot3 v₂ z = 1`.
      -- Wait: `C = rankOne z w` satisfies `C u = (dot3 w u) z = 0` and `Cᵀ v₁ = (dot3 z v₁) w = 0`,
      -- so `C ∈ cent A` with `α C = 0`, and `Cᵀ v₂ = (dot3 z v₂) w = w`!!
      -- OH! THAT'S A 3-LINE PROOF THAT `L (C, 0) = w`!!
      intro w hw
      rw [LinearMap.mem_ker, hφ] at hw
      have ⟨z, hz1, hz2⟩ : ∃ z : Fin 3 → K, dot3 v₁ z = 0 ∧ dot3 v₂ z = 1 := by
        obtain ⟨φ₁, hφ₁⟩ := dot3_linear v₁
        obtain ⟨φ₂, hφ₂⟩ := dot3_linear v₂
        have ⟨z', hz'1, hz'2⟩ : ∃ z', φ₁ z' = 0 ∧ φ₂ z' ≠ 0 := by
          by_contra! hall
          -- Every `z ∈ ker φ₁` is in `ker φ₂`, so `ker φ₁ ≤ ker φ₂`, hence `v₂ ∥ v₁`!
          have hker_le : LinearMap.ker φ₁ ≤ LinearMap.ker φ₂ := fun x hx =>
            LinearMap.mem_ker.mpr (hall x (LinearMap.mem_ker.mp hx))
          -- Pick `x0` with `φ₁ x0 = 1`: then `φ₂ = (φ₂ x0) • φ₁`, so `v₂ = (φ₂ x0) • v₁`!
          have ⟨x0', hx0'⟩ : ∃ x, φ₁ x ≠ 0 := by
            have ⟨j, hj⟩ : ∃ j, v₁ j ≠ 0 := Function.ne_iff.mp hv₁
            refine ⟨Pi.single j 1, ?_⟩
            rw [hφ₁]; simpa [dot3, Pi.single_apply] using hj
          let x0 := (φ₁ x0')⁻¹ • x0'
          have hx0 : φ₁ x0 = 1 := by simp [x0, map_smul, inv_mul_cancel₀ hx0']
          have hveq : v₂ = (φ₂ x0) • v₁ := by
            ext j
            have hmem : Pi.single j 1 - φ₁ (Pi.single j 1) • x0 ∈ LinearMap.ker φ₁ := by
              rw [LinearMap.mem_ker, map_sub, map_smul, hx0, smul_eq_mul, mul_one, sub_self]
            have h0 := LinearMap.mem_ker.mp (hker_le hmem)
            rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero, hφ₂, hφ₁] at h0
            simpa [dot3, Pi.single_apply, mul_comm] using h0
          have hc0 : φ₂ x0 ≠ 0 := fun h0 => hv₂ (by rw [hveq, h0, zero_smul])
          exact hnp ⟨φ₂ x0, hc0, hveq⟩
        exact ⟨(φ₂ z')⁻¹ • z', by rw [← hφ₁, map_smul, hz'1, smul_zero],
          by rw [← hφ₂, map_smul, smul_eq_mul, inv_mul_cancel₀ hz'2]⟩
      let C : M3 K := rankOne z w
      have hCu : C.mulVec u = 0 := by
        rw [rankOne_mul_vec]
        have hwu : dot3 w u = 0 := by
          rw [← hw]; simp only [dot3]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [hwu, zero_smul]
      have hCv1 : Cᵀ.mulVec v₁ = 0 := by
        have hCt : Cᵀ = rankOne w z := by ext i j; simp [C, rankOne, mul_comm]
        have hzv1 : dot3 z v₁ = 0 := by
          rw [← hz1]; simp only [dot3]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [hCt, rankOne_mul_vec, hzv1, zero_smul]
      have hC_cent : C ∈ cent A :=
        (mem_cent_rankOne_iff hu hv₁ C).mpr ⟨0, by simp [hCu], by simp [hCv1]⟩
      have hαC : α ⟨C, hC_cent⟩ = 0 := hα_uniq C _ 0 (hα ⟨C, hC_cent⟩).1 (by simp [hCu])
      refine ⟨(⟨C, hC_cent⟩, 0), ?_⟩
      change Cᵀ.mulVec v₂ + (0 : M3 K)ᵀ.mulVec v₁ - α ⟨C, hC_cent⟩ • v₂ - β 0 • v₁ = w
      have hCt : Cᵀ = rankOne w z := by ext i j; simp [C, rankOne, mul_comm]
      have hzv2 : dot3 z v₂ = 1 := by
        rw [← hz2]; simp only [dot3]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hCt, rankOne_mul_vec, hzv2, one_smul, hαC, map_zero, Matrix.transpose_zero,
        Matrix.zero_mulVec, zero_smul, zero_smul, add_zero, sub_zero, sub_zero]
  have hker_phi : Module.finrank K (LinearMap.ker φ) = 2 := by
    have hsurj : LinearMap.range φ = ⊤ := by
      rw [Submodule.eq_top_iff']
      have ⟨j, hj⟩ : ∃ j, u j ≠ 0 := Function.ne_iff.mp hu
      intro y
      refine ⟨(y * (u j)⁻¹) • Pi.single j 1, ?_⟩
      rw [map_smul, hφ]; simp [dot3, Pi.single_apply, hj]
    have hrt := LinearMap.finrank_range_add_finrank_ker φ
    rw [hsurj, finrank_top, Module.finrank_self, finrank_fin3] at hrt
    omega
  have hrtL := LinearMap.finrank_range_add_finrank_ker L
  rw [hrange_eq, hker_phi, ← hker_eq, Module.finrank_prod,
    finrank_cent_of_isDeg2 (show IsDeg2 A from ⟨0, u, v₁, hu, hv₁, by simp [A]⟩),
    finrank_cent_of_isDeg2 (show IsDeg2 B from ⟨0, u, v₂, hu, hv₂, by simp [B]⟩)] at hrtL
  change Module.finrank K (maninSub A B) = 8
  omega

private def psiMap (g11 g12 g21 g22 : K) : (Fin 4 → K) →ₗ[K] (Fin 5 → K) :=
  { toFun := fun z =>
      ![z 0 * g12 + z 3 * g11,
        z 0 * g21 + z 2 * g11,
        z 1 * g12 + z 3 * g22,
        z 1 * g21 + z 2 * g22,
        z 3 * g21 - z 2 * g12]
    map_add' := fun a b => by ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun r a => by ext i; fin_cases i <;> simp <;> ring }

private lemma finrank_ker_psiMap [DecidableEq K] (g11 g12 g21 g22 : K)
    (h : g12 = 0 ∧ g21 = 0 → g11 ≠ 0 ∨ g22 ≠ 0) :
    Module.finrank K (LinearMap.ker (psiMap g11 g12 g21 g22)) =
      if g12 = 0 ∧ g21 = 0 then 2 else 1 := by
  split_ifs with h0
  · obtain ⟨hg12, hg21⟩ := h0
    have hg11_or_22 := h ⟨hg12, hg21⟩
    let e2 : LinearMap.ker (psiMap g11 g12 g21 g22) ≃ₗ[K] (Fin 2 → K) :=
      { toFun := fun z => ![z.1 0, z.1 1]
        invFun := fun a => ⟨![a 0, a 1, 0, 0], by
          rw [LinearMap.mem_ker]; ext i; fin_cases i <;> simp [psiMap, hg12, hg21]⟩
        map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
        map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl
        left_inv := fun z => by
          have hker := z.2; rw [LinearMap.mem_ker] at hker
          have h0' : z.1 3 * g11 = 0 := by simpa [psiMap, hg12] using congrFun hker 0
          have h1' : z.1 2 * g11 = 0 := by simpa [psiMap, hg21] using congrFun hker 1
          have h2' : z.1 3 * g22 = 0 := by simpa [psiMap, hg12] using congrFun hker 2
          have h3' : z.1 2 * g22 = 0 := by simpa [psiMap, hg21] using congrFun hker 3
          have hz23 : z.1 2 = 0 ∧ z.1 3 = 0 := by
            rcases hg11_or_22 with h11 | h22
            · exact ⟨(mul_eq_zero.mp h1').resolve_right h11, (mul_eq_zero.mp h0').resolve_right h11⟩
            · exact ⟨(mul_eq_zero.mp h3').resolve_right h22, (mul_eq_zero.mp h2').resolve_right h22⟩
          apply Subtype.ext; ext i; fin_cases i
          · rfl
          · rfl
          · exact hz23.1.symm
          · exact hz23.2.symm
        right_inv := fun a => by ext i; fin_cases i <;> rfl }
    rw [e2.finrank_eq, Module.finrank_pi_fintype K]; simp
  · have hor : g12 ≠ 0 ∨ g21 ≠ 0 := by tauto
    rcases hor with hg12 | hg21
    · let e1 : LinearMap.ker (psiMap g11 g12 g21 g22) ≃ₗ[K] K :=
        { toFun := fun z => z.1 3
          invFun := fun t => ⟨![-(t * g11) * g12⁻¹, -(t * g22) * g12⁻¹, t * g21 * g12⁻¹, t], by
            rw [LinearMap.mem_ker]; ext i; fin_cases i <;> simp [psiMap] <;> field_simp [hg12] <;> ring⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun z => by
            have hker := z.2; rw [LinearMap.mem_ker] at hker
            have h0' : z.1 0 * g12 + z.1 3 * g11 = 0 := congrFun hker 0
            have h2' : z.1 1 * g12 + z.1 3 * g22 = 0 := congrFun hker 2
            have h4' : z.1 3 * g21 - z.1 2 * g12 = 0 := congrFun hker 4
            apply Subtype.ext; ext i; fin_cases i
            · simp; field_simp [hg12]; linear_combination -h0'
            · simp; field_simp [hg12]; linear_combination -h2'
            · simp; field_simp [hg12]; linear_combination h4'
            · rfl
          right_inv := fun _ => rfl }
      rw [e1.finrank_eq, Module.finrank_self]
    · let e1 : LinearMap.ker (psiMap g11 g12 g21 g22) ≃ₗ[K] K :=
        { toFun := fun z => z.1 2
          invFun := fun t => ⟨![-(t * g11) * g21⁻¹, -(t * g22) * g21⁻¹, t, t * g12 * g21⁻¹], by
            rw [LinearMap.mem_ker]; ext i; fin_cases i <;> simp [psiMap] <;> field_simp [hg21] <;> ring⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun z => by
            have hker := z.2; rw [LinearMap.mem_ker] at hker
            have h1' : z.1 0 * g21 + z.1 2 * g11 = 0 := congrFun hker 1
            have h3' : z.1 1 * g21 + z.1 2 * g22 = 0 := congrFun hker 3
            have h4' : z.1 3 * g21 - z.1 2 * g12 = 0 := congrFun hker 4
            apply Subtype.ext; ext i; fin_cases i
            · simp; field_simp [hg21]; linear_combination -h1'
            · simp; field_simp [hg21]; linear_combination -h3'
            · rfl
            · simp; field_simp [hg21]; linear_combination -h4'
          right_inv := fun _ => rfl }
      rw [e1.finrank_eq, Module.finrank_self]

set_option maxHeartbeats 1200000 in
private lemma mdim_rankOne_nonparallel_core {u₁ v₁ u₂ v₂ : Fin 3 → K}
    (hu₁ : u₁ ≠ 0) (hv₁ : v₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hliV2 : LinearIndependent K ![v₁, v₂])
    (bU bV : Module.Basis (Fin 3) K (Fin 3 → K))
    (hbU0 : bU 0 = u₁) (hbU1 : bU 1 = u₂) (hbV0 : bV 0 = v₁) (hbV1 : bV 1 = v₂)
    (eCoord : M3 K ≃ₗ[K] M3 K)
    (heCoord : ∀ M i j, eCoord M i j = dot3 (bV i) (M.mulVec (bU j))) :
    mdim (rankOne u₁ v₁) (rankOne u₂ v₂) =
      4 + Module.finrank K (LinearMap.ker (psiMap (dot3 v₁ u₁) (dot3 v₁ u₂) (dot3 v₂ u₁) (dot3 v₂ u₂))) := by
  classical
  let g11 := dot3 v₁ u₁
  let g12 := dot3 v₁ u₂
  let g21 := dot3 v₂ u₁
  let g22 := dot3 v₂ u₂
  let A := rankOne u₁ v₁
  let B := rankOne u₂ v₂
  let Ψ := psiMap g11 g12 g21 g22
  let coord : M3 K → M3 K := fun M => eCoord M
  have hcoord_eq : ∀ M i j, coord M i j = dot3 (bV i) (M.mulVec (bU j)) := heCoord
  -- Show `maninSub A B ≃ₗ[K] (Fin 4 → K) × LinearMap.ker Ψ` (where `Fin 4 → K` is `(p₁, q₂, c33, d33)`)!
  let CmatFun : ((Fin 4 → K) × LinearMap.ker Ψ) → M3 K := fun w =>
    Matrix.of fun i j =>
      match i, j with
      | 0, j => (w.1 1 - w.2.1 0) * dot3 (bV 0) (bU j)
      | 1, j => w.2.1 2 * dot3 (bV 0) (bU j) + w.1 1 * dot3 (bV 1) (bU j)
      | 2, 0 => (w.1 1 - w.2.1 0) * dot3 (bV 2) (bU 0)
      | 2, 1 => w.2.1 3 * dot3 (bV 2) (bU 0) + w.1 1 * dot3 (bV 2) (bU 1)
      | 2, 2 => w.1 2
  let DmatFun : ((Fin 4 → K) × LinearMap.ker Ψ) → M3 K := fun w =>
    Matrix.of fun i j =>
      match i, j with
      | 0, j => w.1 0 * dot3 (bV 0) (bU j) + w.2.1 3 * dot3 (bV 1) (bU j)
      | 1, j => (w.1 0 - w.2.1 1) * dot3 (bV 1) (bU j)
      | 2, 0 => w.1 0 * dot3 (bV 2) (bU 0) + w.2.1 2 * dot3 (bV 2) (bU 1)
      | 2, 1 => (w.1 0 - w.2.1 1) * dot3 (bV 2) (bU 1)
      | 2, 2 => w.1 3
  let Φ : ((Fin 4 → K) × LinearMap.ker Ψ) →ₗ[K] (M3 K × M3 K) :=
    { toFun := fun w => (eCoord.symm (CmatFun w), eCoord.symm (DmatFun w))
      map_add' := fun w₁ w₂ => by
        apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> rw [← map_add] <;> congr 1 <;>
          ext i j <;> fin_cases i <;> fin_cases j <;>
          simp only [CmatFun, DmatFun, Matrix.add_apply, Matrix.of_apply, Prod.fst_add, Prod.snd_add,
            Pi.add_apply, Submodule.coe_add] <;> ring
      map_smul' := fun r w => by
        apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply] <;>
          rw [← map_smul] <;> congr 1 <;>
          ext i j <;> fin_cases i <;> fin_cases j <;>
          simp only [CmatFun, DmatFun, Matrix.smul_apply, Matrix.of_apply, Prod.smul_fst, Prod.smul_snd,
            Pi.smul_apply, Submodule.coe_smul_of_tower, smul_eq_mul] <;> ring }
  have hΦ1 (w) : eCoord (Φ w).1 = CmatFun w := eCoord.apply_symm_apply (CmatFun w)
  have hΦ2 (w) : eCoord (Φ w).2 = DmatFun w := eCoord.apply_symm_apply (DmatFun w)
  -- Helper: `M.mulVec (bU j) = w` iff `∀ i, coord M i j = dot3 (bV i) w`, and similarly for `Mᵀ.mulVec (bV i)`.
  have hmul_iff (M : M3 K) (j : Fin 3) (w : Fin 3 → K) :
      M.mulVec (bU j) = w ↔ ∀ i : Fin 3, coord M i j = dot3 (bV i) w := by
    constructor
    · rintro rfl i; exact hcoord_eq M i j
    · intro h
      ext r
      have hrepr := bV.sum_repr (Pi.single r (1 : K))
      have hdot_eq : dot3 (Pi.single r (1 : K)) (M.mulVec (bU j)) = dot3 (Pi.single r (1 : K)) w := by
        rw [← hrepr]
        have hlin (a b c : K) (z : Fin 3 → K) :
            dot3 (a • bV 0 + b • bV 1 + c • bV 2) z =
              a * dot3 (bV 0) z + b * dot3 (bV 1) z + c * dot3 (bV 2) z := by
          simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        simp only [Fin.sum_univ_three]
        rw [hlin, hlin, ← hcoord_eq M 0 j, ← hcoord_eq M 1 j, ← hcoord_eq M 2 j, h 0, h 1, h 2]
      simpa [dot3, Pi.single_apply] using hdot_eq
  have htmul_iff (M : M3 K) (i : Fin 3) (w : Fin 3 → K) :
      Mᵀ.mulVec (bV i) = w ↔ ∀ j : Fin 3, coord M i j = dot3 w (bU j) := by
    constructor
    · rintro rfl j; rw [hcoord_eq]; exact dot3_mulVec (bV i) M (bU j)
    · intro h
      ext r
      have hrepr := bU.sum_repr (Pi.single r (1 : K))
      have hdot_eq : dot3 (Mᵀ.mulVec (bV i)) (Pi.single r (1 : K)) = dot3 w (Pi.single r (1 : K)) := by
        rw [← hrepr]
        have hlin (a b c : K) (z : Fin 3 → K) :
            dot3 z (a • bU 0 + b • bU 1 + c • bU 2) =
              a * dot3 z (bU 0) + b * dot3 z (bU 1) + c * dot3 z (bU 2) := by
          simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        simp only [Fin.sum_univ_three]
        rw [hlin, hlin, ← dot3_mulVec, ← dot3_mulVec, ← dot3_mulVec,
          ← hcoord_eq M i 0, ← hcoord_eq M i 1, ← hcoord_eq M i 2, h 0, h 1, h 2]
      simpa [dot3, Pi.single_apply] using hdot_eq
  -- Check that `Φ` maps into `maninSub A B`
  have hΦ_mem (w : (Fin 4 → K) × LinearMap.ker Ψ) : Φ w ∈ maninSub A B := by
    have hker := w.2.2
    rw [LinearMap.mem_ker] at hker
    have he0 : w.2.1 0 * g12 + w.2.1 3 * g11 = 0 := congrFun hker 0
    have he1 : w.2.1 0 * g21 + w.2.1 2 * g11 = 0 := congrFun hker 1
    have he2 : w.2.1 1 * g12 + w.2.1 3 * g22 = 0 := congrFun hker 2
    have he3 : w.2.1 1 * g21 + w.2.1 2 * g22 = 0 := congrFun hker 3
    have he4 : w.2.1 3 * g21 - w.2.1 2 * g12 = 0 := congrFun hker 4
    let p₁ := w.1 0; let q₂ := w.1 1; let x := w.2.1 0; let y := w.2.1 1
    let p₂ := w.2.1 2; let q₁ := w.2.1 3; let α := q₂ - x; let β := p₁ - y
    have hCu1 : (Φ w).1.mulVec u₁ = α • u₁ := by
      rw [← hbU0, hmul_iff]
      intro i
      have h : coord (Φ w).1 i 0 = CmatFun w i 0 := congrFun (congrFun (hΦ1 w) i) 0
      rw [h, hbU0]
      have hlin (z : Fin 3 → K) (c : K) : dot3 z (c • u₁) = c * dot3 z u₁ := by
        simp only [dot3, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [hlin]
      fin_cases i
      · simp only [Fin.zero_eta, CmatFun, Matrix.of_apply, hbV0, hbU0, α, q₂, x]
      · simp only [Fin.mk_one, CmatFun, Matrix.of_apply, hbV0, hbV1, hbU0]
        dsimp [α, p₂, q₂, x, g11, g21] at he1 ⊢; linear_combination he1
      · change α * dot3 (bV 2) (bU 0) = α * dot3 (bV 2) u₁; rw [hbU0]
    have hCv1 : (Φ w).1ᵀ.mulVec v₁ = α • v₁ := by
      rw [← hbV0, htmul_iff]
      intro j
      have h : coord (Φ w).1 0 j = CmatFun w 0 j := congrFun (congrFun (hΦ1 w) 0) j
      rw [h, hbV0]
      simp only [CmatFun, Matrix.of_apply, hbV0, α, q₂, x, dot3, Pi.smul_apply, smul_eq_mul,
        Fin.sum_univ_three]; ring
    have hCu2 : (Φ w).1.mulVec u₂ = q₁ • u₁ + q₂ • u₂ := by
      rw [← hbU1, hmul_iff]
      intro i
      have h : coord (Φ w).1 i 1 = CmatFun w i 1 := congrFun (congrFun (hΦ1 w) i) 1
      rw [h, hbU1]
      have hlin (z : Fin 3 → K) : dot3 z (q₁ • u₁ + q₂ • u₂) = q₁ * dot3 z u₁ + q₂ * dot3 z u₂ := by
        simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [hlin]
      fin_cases i
      · simp only [Fin.zero_eta, CmatFun, Matrix.of_apply, hbV0, hbU1]
        dsimp [α, q₁, q₂, x, g11, g12] at he0 ⊢; linear_combination -he0
      · simp only [Fin.mk_one, CmatFun, Matrix.of_apply, hbV0, hbV1, hbU1]
        dsimp [p₂, q₁, q₂, g12, g21] at he4 ⊢; linear_combination -he4
      · change q₁ * dot3 (bV 2) (bU 0) + q₂ * dot3 (bV 2) (bU 1) = q₁ * dot3 (bV 2) u₁ + q₂ * dot3 (bV 2) u₂
        rw [hbU0, hbU1]
    have hCv2 : (Φ w).1ᵀ.mulVec v₂ = p₂ • v₁ + q₂ • v₂ := by
      rw [← hbV1, htmul_iff]
      intro j
      have h : coord (Φ w).1 1 j = CmatFun w 1 j := congrFun (congrFun (hΦ1 w) 1) j
      rw [h, hbV1]
      have hlin (z : Fin 3 → K) : dot3 (p₂ • v₁ + q₂ • v₂) z = p₂ * dot3 v₁ z + q₂ * dot3 v₂ z := by
        simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [hlin]; simp only [CmatFun, Matrix.of_apply, hbV0, hbV1, p₂, q₂]
    have hDu2 : (Φ w).2.mulVec u₂ = β • u₂ := by
      rw [← hbU1, hmul_iff]
      intro i
      have h : coord (Φ w).2 i 1 = DmatFun w i 1 := congrFun (congrFun (hΦ2 w) i) 1
      rw [h, hbU1]
      have hlin (z : Fin 3 → K) (c : K) : dot3 z (c • u₂) = c * dot3 z u₂ := by
        simp only [dot3, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [hlin]
      fin_cases i
      · simp only [Fin.zero_eta, DmatFun, Matrix.of_apply, hbV0, hbV1, hbU1]
        dsimp [β, p₁, q₁, y, g12, g22] at he2 ⊢; linear_combination he2
      · simp only [Fin.mk_one, DmatFun, Matrix.of_apply, hbV1, hbU1, β, p₁, y]
      · change β * dot3 (bV 2) (bU 1) = β * dot3 (bV 2) u₂; rw [hbU1]
    have hDv2 : (Φ w).2ᵀ.mulVec v₂ = β • v₂ := by
      rw [← hbV1, htmul_iff]
      intro j
      have h : coord (Φ w).2 1 j = DmatFun w 1 j := congrFun (congrFun (hΦ2 w) 1) j
      rw [h, hbV1]
      have hlin (z : Fin 3 → K) (c : K) : dot3 (c • v₂) z = c * dot3 v₂ z := by
        simp only [dot3, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [hlin]; simp only [DmatFun, Matrix.of_apply, hbV1, β, p₁, y]
    have hDu1 : (Φ w).2.mulVec u₁ = p₁ • u₁ + p₂ • u₂ := by
      rw [← hbU0, hmul_iff]
      intro i
      have h : coord (Φ w).2 i 0 = DmatFun w i 0 := congrFun (congrFun (hΦ2 w) i) 0
      rw [h, hbU0]
      have hlin (z : Fin 3 → K) : dot3 z (p₁ • u₁ + p₂ • u₂) = p₁ * dot3 z u₁ + p₂ * dot3 z u₂ := by
        simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [hlin]
      fin_cases i
      · simp only [Fin.zero_eta, DmatFun, Matrix.of_apply, hbV0, hbV1, hbU0]
        dsimp [p₁, p₂, q₁, g12, g21] at he4 ⊢; linear_combination he4
      · simp only [Fin.mk_one, DmatFun, Matrix.of_apply, hbV1, hbU0]
        dsimp [β, p₁, p₂, y, g21, g22] at he3 ⊢; linear_combination -he3
      · change p₁ * dot3 (bV 2) (bU 0) + p₂ * dot3 (bV 2) (bU 1) = p₁ * dot3 (bV 2) u₁ + p₂ * dot3 (bV 2) u₂
        rw [hbU0, hbU1]
    have hDv1 : (Φ w).2ᵀ.mulVec v₁ = p₁ • v₁ + q₁ • v₂ := by
      rw [← hbV0, htmul_iff]
      intro j
      have h : coord (Φ w).2 0 j = DmatFun w 0 j := congrFun (congrFun (hΦ2 w) 0) j
      rw [h, hbV0]
      have hlin (z : Fin 3 → K) : dot3 (p₁ • v₁ + q₁ • v₂) z = p₁ * dot3 v₁ z + q₁ * dot3 v₂ z := by
        simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [hlin]; simp only [DmatFun, Matrix.of_apply, hbV0, hbV1, p₁, q₁]
    refine ⟨(mem_cent_rankOne_iff hu₁ hv₁ _).mpr ⟨α, hCu1, hCv1⟩,
      (mem_cent_rankOne_iff hu₂ hv₂ _).mpr ⟨β, hDu2, hDv2⟩, ?_⟩
    dsimp [A, B]
    rw [rankOne_mul_matrix, matrix_mul_rankOne, matrix_mul_rankOne, rankOne_mul_matrix,
      hDv1, hDu1, hCu2, hCv2]
    ext i j
    simp only [Matrix.sub_apply, rankOne, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  -- Check `Φ` is injective
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot]
    ext w
    simp only [LinearMap.mem_ker, Submodule.mem_bot]
    constructor
    · intro hw
      have hC0 : (Φ w).1 = 0 := congrArg Prod.fst hw
      have hD0 : (Φ w).2 = 0 := congrArg Prod.snd hw
      have hCm : eCoord (Φ w).1 = 0 := by rw [hC0, map_zero]
      have hDm : eCoord (Φ w).2 = 0 := by rw [hD0, map_zero]
      -- From `hC0 = 0`, `c33 = 0` and `Cmat = 0`; from `hD0 = 0`, `d33 = 0` and `Dmat = 0`.
      have hCmat : ∀ i j, CmatFun w i j = 0 := fun i j => by
        rw [← hΦ1 w]; exact congrFun (congrFun hCm i) j
      have hDmat : ∀ i j, DmatFun w i j = 0 := fun i j => by
        rw [← hΦ2 w]; exact congrFun (congrFun hDm i) j
      have hα0 : w.1 1 - w.2.1 0 = 0 := by
        -- `α • v₁ = 0` since `∀ j, α * dot3 v₁ (bU j) = 0`!
        by_contra hne
        have hdot0 : ∀ j : Fin 3, dot3 v₁ (bU j) = 0 := fun j => by
          have := hCmat 0 j
          simp only [CmatFun, Matrix.of_apply, hbV0] at this
          exact (mul_eq_zero.mp this).resolve_left hne
        have ⟨r, hr⟩ : ∃ r, v₁ r ≠ 0 := Function.ne_iff.mp hv₁
        have h0 : dot3 v₁ (Pi.single r (1 : K)) = 0 := by
          rw [← bU.sum_repr (Pi.single r (1 : K))]
          have hlin (a b c : K) : dot3 v₁ (a • bU 0 + b • bU 1 + c • bU 2) =
              a * dot3 v₁ (bU 0) + b * dot3 v₁ (bU 1) + c * dot3 v₁ (bU 2) := by
            simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
          simp only [Fin.sum_univ_three]
          rw [hlin, hdot0 0, hdot0 1, hdot0 2]; ring
        exact hr (by simpa [dot3, Pi.single_apply] using h0)
      have hβ0 : w.1 0 - w.2.1 1 = 0 := by
        by_contra hne
        have hdot0 : ∀ j : Fin 3, dot3 v₂ (bU j) = 0 := fun j => by
          have := hDmat 1 j
          simp only [DmatFun, Matrix.of_apply, hbV1] at this
          exact (mul_eq_zero.mp this).resolve_left hne
        have ⟨r, hr⟩ : ∃ r, v₂ r ≠ 0 := Function.ne_iff.mp hv₂
        have h0 : dot3 v₂ (Pi.single r (1 : K)) = 0 := by
          rw [← bU.sum_repr (Pi.single r (1 : K))]
          have hlin (a b c : K) : dot3 v₂ (a • bU 0 + b • bU 1 + c • bU 2) =
              a * dot3 v₂ (bU 0) + b * dot3 v₂ (bU 1) + c * dot3 v₂ (bU 2) := by
            simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
          simp only [Fin.sum_univ_three]
          rw [hlin, hdot0 0, hdot0 1, hdot0 2]; ring
        exact hr (by simpa [dot3, Pi.single_apply] using h0)
      have hp2q2 : w.2.1 2 = 0 ∧ w.1 1 = 0 := by
        have hcomb : w.2.1 2 • v₁ + w.1 1 • v₂ = 0 := by
          ext r
          have hdot0 : ∀ j : Fin 3, dot3 (w.2.1 2 • v₁ + w.1 1 • v₂) (bU j) = 0 := fun j => by
            have := hCmat 1 j
            simp only [CmatFun, Matrix.of_apply, hbV0, hbV1] at this
            have hlin : dot3 (w.2.1 2 • v₁ + w.1 1 • v₂) (bU j) =
                w.2.1 2 * dot3 v₁ (bU j) + w.1 1 * dot3 v₂ (bU j) := by
              simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
            rw [hlin]; exact this
          have h0 : dot3 (w.2.1 2 • v₁ + w.1 1 • v₂) (Pi.single r (1 : K)) = 0 := by
            rw [← bU.sum_repr (Pi.single r (1 : K))]
            have hlin (a b c : K) (z : Fin 3 → K) : dot3 z (a • bU 0 + b • bU 1 + c • bU 2) =
                a * dot3 z (bU 0) + b * dot3 z (bU 1) + c * dot3 z (bU 2) := by
              simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
            simp only [Fin.sum_univ_three]
            rw [hlin, hdot0 0, hdot0 1, hdot0 2]; ring
          simpa [dot3, Pi.single_apply] using h0
        have h01 := (Fintype.linearIndependent_iff.mp hliV2) ![w.2.1 2, w.1 1]
          (by simpa [Fin.sum_univ_two] using hcomb)
        exact ⟨h01 0, h01 1⟩
      have hp1q1 : w.1 0 = 0 ∧ w.2.1 3 = 0 := by
        have hcomb : w.1 0 • v₁ + w.2.1 3 • v₂ = 0 := by
          ext r
          have hdot0 : ∀ j : Fin 3, dot3 (w.1 0 • v₁ + w.2.1 3 • v₂) (bU j) = 0 := fun j => by
            have := hDmat 0 j
            simp only [DmatFun, Matrix.of_apply, hbV0, hbV1] at this
            have hlin : dot3 (w.1 0 • v₁ + w.2.1 3 • v₂) (bU j) =
                w.1 0 * dot3 v₁ (bU j) + w.2.1 3 * dot3 v₂ (bU j) := by
              simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
            rw [hlin]; exact this
          have h0 : dot3 (w.1 0 • v₁ + w.2.1 3 • v₂) (Pi.single r (1 : K)) = 0 := by
            rw [← bU.sum_repr (Pi.single r (1 : K))]
            have hlin (a b c : K) (z : Fin 3 → K) : dot3 z (a • bU 0 + b • bU 1 + c • bU 2) =
                a * dot3 z (bU 0) + b * dot3 z (bU 1) + c * dot3 z (bU 2) := by
              simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
            simp only [Fin.sum_univ_three]
            rw [hlin, hdot0 0, hdot0 1, hdot0 2]; ring
          simpa [dot3, Pi.single_apply] using h0
        have h01 := (Fintype.linearIndependent_iff.mp hliV2) ![w.1 0, w.2.1 3]
          (by simpa [Fin.sum_univ_two] using hcomb)
        exact ⟨h01 0, h01 1⟩
      have hc33 : w.1 2 = 0 := hCmat 2 2
      have hd33 : w.1 3 = 0 := hDmat 2 2
      have hx0 : w.2.1 0 = 0 := by linear_combination -hα0 + hp2q2.2
      have hy0 : w.2.1 1 = 0 := by linear_combination -hβ0 + hp1q1.1
      apply Prod.ext
      · ext i; fin_cases i
        · exact hp1q1.1
        · exact hp2q2.2
        · exact hc33
        · exact hd33
      · apply Subtype.ext; ext i; fin_cases i
        · exact hx0
        · exact hy0
        · exact hp2q2.1
        · exact hp1q1.2
    · rintro rfl; simp
  -- Check `Φ` is surjective onto `maninSub A B`
  have hΦ_surj : ∀ Y ∈ maninSub A B, ∃ w, Φ w = Y := by
    rintro ⟨C, D⟩ ⟨hC, hD, h3⟩
    obtain ⟨α, hCu1, hCv1⟩ := (mem_cent_rankOne_iff hu₁ hv₁ C).mp hC
    obtain ⟨β, hDu2, hDv2⟩ := (mem_cent_rankOne_iff hu₂ hv₂ D).mp hD
    -- Expand `D u₁, C u₂` in `bU` and `Dᵀ v₁, Cᵀ v₂` in `bV`
    let rDu := bU.repr (D.mulVec u₁)
    let rCu := bU.repr (C.mulVec u₂)
    let rDv := bV.repr (Dᵀ.mulVec v₁)
    let rCv := bV.repr (Cᵀ.mulVec v₂)
    -- In `h3 : rankOne u₁ (Dᵀ v₁) - rankOne (D u₁) v₁ = rankOne (C u₂) v₂ - rankOne u₂ (Cᵀ v₂)`,
    -- apply `bU.repr` on left and `bV.repr` on right! Actually just compute `dot3 (bV_dual) ...`
    -- Even simpler: construct dual vectors `u_dual` and `v_dual` from `bU` and `bV`!
    -- Wait: `bU.coord k (M.mulVec w)` is linear! Even simpler: apply `M.mulVec` to `v_dual`!
    have hex_dual (b : Module.Basis (Fin 3) K (Fin 3 → K)) (k : Fin 3) :
        ∃ w : Fin 3 → K, ∀ i : Fin 3, dot3 w (b i) = if i = k then 1 else 0 := by
      let f : (Fin 3 → K) →ₗ[K] K := b.coord k
      refine ⟨fun r => f (Pi.single r 1), fun i => ?_⟩
      have hbi : b i = ∑ r : Fin 3, (b i r) • (Pi.single r (1 : K) : Fin 3 → K) := by
        ext s; simp [Pi.single_apply]
      have h1 : f (b i) = ∑ r : Fin 3, (b i r) * f (Pi.single r 1) := by
        conv_lhs => rw [hbi]
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ => by rw [map_smul, smul_eq_mul]
      have h2 : f (b i) = if i = k then 1 else 0 := by
        dsimp [f]; rw [b.coord_apply, b.repr_self, Finsupp.single_apply, eq_comm]
      rw [← h2, h1]
      simp only [dot3]
      refine Finset.sum_congr rfl fun r _ => mul_comm _ _
    obtain ⟨u'0, hu'0⟩ := hex_dual bU 0
    obtain ⟨u'1, hu'1⟩ := hex_dual bU 1
    obtain ⟨u'2, hu'2⟩ := hex_dual bU 2
    obtain ⟨v'0, hv'0⟩ := hex_dual bV 0
    obtain ⟨v'1, hv'1⟩ := hex_dual bV 1
    obtain ⟨v'2, hv'2⟩ := hex_dual bV 2
    -- For any `M = rankOne a b`, `dot3 w1 (M.mulVec w2) = (dot3 w1 a) * (dot3 b w2)`!
    have hpair (a b w1 w2 : Fin 3 → K) :
        dot3 w1 ((rankOne a b).mulVec w2) = dot3 w1 a * dot3 b w2 := by
      rw [rankOne_mul_vec]
      simp only [dot3, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hdot_symm (x y : Fin 3 → K) : dot3 x y = dot3 y x := by
      simp only [dot3]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have heval (w1 w2 : Fin 3 → K) :
        dot3 w1 u₁ * dot3 (Dᵀ.mulVec v₁) w2 - dot3 w1 (D.mulVec u₁) * dot3 v₁ w2 =
          dot3 w1 (C.mulVec u₂) * dot3 v₂ w2 - dot3 w1 u₂ * dot3 (Cᵀ.mulVec v₂) w2 := by
      have h3' : rankOne u₁ (Dᵀ.mulVec v₁) - rankOne (D.mulVec u₁) v₁ =
          rankOne (C.mulVec u₂) v₂ - rankOne u₂ (Cᵀ.mulVec v₂) := by
        simpa [A, B, rankOne_mul_matrix, matrix_mul_rankOne] using h3
      have h := congrArg (fun M : M3 K => dot3 w1 (M.mulVec w2)) h3'
      have hsub (M₁ M₂ : M3 K) : dot3 w1 ((M₁ - M₂).mulVec w2) =
          dot3 w1 (M₁.mulVec w2) - dot3 w1 (M₂.mulVec w2) := by
        simp [Matrix.sub_mulVec, dot3, mul_sub, Finset.sum_sub_distrib]
      rw [hsub, hsub, hpair, hpair, hpair, hpair] at h
      exact h
    -- Extract `rDu 2 = 0`, `rCu 2 = 0`, `rDv 2 = 0`, `rCv 2 = 0`, and the 4 tensor equations!
    have hdot_bU (w : Fin 3 → K) (k : Fin 3) (hk : ∀ i, dot3 w (bU i) = if i = k then 1 else 0)
        (x : Fin 3 → K) : dot3 w x = bU.repr x k := by
      rw [← bU.sum_repr x]
      have hlin (a b c : K) : dot3 w (a • bU 0 + b • bU 1 + c • bU 2) =
          a * dot3 w (bU 0) + b * dot3 w (bU 1) + c * dot3 w (bU 2) := by
        simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      simp only [Fin.sum_univ_three]
      rw [hlin, hk 0, hk 1, hk 2]
      fin_cases k <;> simp
    have hdot_bV (w : Fin 3 → K) (k : Fin 3) (hk : ∀ i, dot3 w (bV i) = if i = k then 1 else 0)
        (x : Fin 3 → K) : dot3 x w = bV.repr x k := by
      rw [hdot_symm, ← bV.sum_repr x]
      have hlin (a b c : K) : dot3 w (a • bV 0 + b • bV 1 + c • bV 2) =
          a * dot3 w (bV 0) + b * dot3 w (bV 1) + c * dot3 w (bV 2) := by
        simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      simp only [Fin.sum_univ_three]
      rw [hlin, hk 0, hk 1, hk 2]
      fin_cases k <;> simp
    have hrDu2 : rDu 2 = 0 := by
      have h := heval u'2 v'0
      simp only [hdot_bU u'2 2 hu'2, hdot_bV v'0 0 hv'0, ← hbU0, ← hbU1, ← hbV0, ← hbV1,
        bU.repr_self, bV.repr_self, Finsupp.single_apply] at h
      simpa [rDu, hbU0] using h
    have hrCu2 : rCu 2 = 0 := by
      have h := heval u'2 v'1
      simp only [hdot_bU u'2 2 hu'2, hdot_bV v'1 1 hv'1, ← hbU0, ← hbU1, ← hbV0, ← hbV1,
        bU.repr_self, bV.repr_self, Finsupp.single_apply] at h
      simpa [rCu, hbU1] using h.symm
    have hrDv2 : rDv 2 = 0 := by
      have h := heval u'0 v'2
      simp only [hdot_bU u'0 0 hu'0, hdot_bV v'2 2 hv'2, ← hbU0, ← hbU1, ← hbV0, ← hbV1,
        bU.repr_self, bV.repr_self, Finsupp.single_apply] at h
      simpa [rDv, hbV0] using h
    have hrCv2 : rCv 2 = 0 := by
      have h := heval u'1 v'2
      simp only [hdot_bU u'1 1 hu'1, hdot_bV v'2 2 hv'2, ← hbU0, ← hbU1, ← hbV0, ← hbV1,
        bU.repr_self, bV.repr_self, Finsupp.single_apply] at h
      simpa [rCv, hbV1] using h.symm
    have heq00 : rDv 0 = rDu 0 := by
      have h := heval u'0 v'0
      simp only [hdot_bU u'0 0 hu'0, hdot_bV v'0 0 hv'0, ← hbU0, ← hbU1, ← hbV0, ← hbV1,
        bU.repr_self, bV.repr_self, Finsupp.single_apply] at h
      simpa [rDv, rDu, hbU0, hbV0, sub_eq_zero] using h
    have heq01 : rDv 1 = rCu 0 := by
      have h := heval u'0 v'1
      simp only [hdot_bU u'0 0 hu'0, hdot_bV v'1 1 hv'1, ← hbU0, ← hbU1, ← hbV0, ← hbV1,
        bU.repr_self, bV.repr_self, Finsupp.single_apply] at h
      simpa [rDv, rCu, hbU1, hbV0] using h
    have heq10 : rCv 0 = rDu 1 := by
      have h := heval u'1 v'0
      simp only [hdot_bU u'1 1 hu'1, hdot_bV v'0 0 hv'0, ← hbU0, ← hbU1, ← hbV0, ← hbV1,
        bU.repr_self, bV.repr_self, Finsupp.single_apply] at h
      simpa [rCv, rDu, hbU0, hbV1] using h.symm
    have heq11 : rCv 1 = rCu 1 := by
      have h := heval u'1 v'1
      simp only [hdot_bU u'1 1 hu'1, hdot_bV v'1 1 hv'1, ← hbU0, ← hbU1, ← hbV0, ← hbV1,
        bU.repr_self, bV.repr_self, Finsupp.single_apply] at h
      have h' : 0 = rCu 1 - rCv 1 := by simpa [rCu, rCv, hbU1, hbV1] using h
      exact (sub_eq_zero.mp h'.symm).symm
    have hDu1 : D.mulVec u₁ = rDu 0 • u₁ + rDu 1 • u₂ := by
      have h := bU.sum_repr (D.mulVec u₁)
      rw [Fin.sum_univ_three] at h
      rw [← h, show bU.repr (D.mulVec u₁) 2 = 0 from hrDu2, zero_smul, add_zero, hbU0, hbU1]
    have hCu2 : C.mulVec u₂ = rCu 0 • u₁ + rCu 1 • u₂ := by
      have h := bU.sum_repr (C.mulVec u₂)
      rw [Fin.sum_univ_three] at h
      rw [← h, show bU.repr (C.mulVec u₂) 2 = 0 from hrCu2, zero_smul, add_zero, hbU0, hbU1]
    have hDv1 : Dᵀ.mulVec v₁ = rDu 0 • v₁ + rCu 0 • v₂ := by
      have h := bV.sum_repr (Dᵀ.mulVec v₁)
      rw [Fin.sum_univ_three] at h
      rw [← h, show bV.repr (Dᵀ.mulVec v₁) 2 = 0 from hrDv2, zero_smul, add_zero, hbV0, hbV1,
        show bV.repr (Dᵀ.mulVec v₁) 0 = rDu 0 from heq00,
        show bV.repr (Dᵀ.mulVec v₁) 1 = rCu 0 from heq01]
    have hCv2 : Cᵀ.mulVec v₂ = rDu 1 • v₁ + rCu 1 • v₂ := by
      have h := bV.sum_repr (Cᵀ.mulVec v₂)
      rw [Fin.sum_univ_three] at h
      rw [← h, show bV.repr (Cᵀ.mulVec v₂) 2 = 0 from hrCv2, zero_smul, add_zero, hbV0, hbV1,
        show bV.repr (Cᵀ.mulVec v₂) 0 = rDu 1 from heq10,
        show bV.repr (Cᵀ.mulVec v₂) 1 = rCu 1 from heq11]
    -- Now check `z = ![rCu 1 - α, rDu 0 - β, rDu 1, rCu 0] ∈ ker Ψ`!
    let z : Fin 4 → K := ![rCu 1 - α, rDu 0 - β, rDu 1, rCu 0]
    have hz_ker : z ∈ LinearMap.ker Ψ := by
      rw [LinearMap.mem_ker]
      have hlinR (a b : K) (w : Fin 3 → K) : dot3 w (a • u₁ + b • u₂) = a * dot3 w u₁ + b * dot3 w u₂ := by
        simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
          Finset.mul_sum]; congr 1 <;> refine Finset.sum_congr rfl fun k _ => by ring
      have hlinL (a b : K) (w : Fin 3 → K) : dot3 (a • v₁ + b • v₂) w = a * dot3 v₁ w + b * dot3 v₂ w := by
        simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
          Finset.mul_sum]; congr 1 <;> refine Finset.sum_congr rfl fun k _ => by ring
      have hlinS (c : K) (x y : Fin 3 → K) : dot3 (c • x) y = c * dot3 x y := by
        simp only [dot3, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hlinSR (c : K) (x y : Fin 3 → K) : dot3 x (c • y) = c * dot3 x y := by
        simp only [dot3, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hc12 : α * g12 = rCu 0 * g11 + rCu 1 * g12 := by
        have h := dot3_mulVec v₁ C u₂
        rw [hCu2, hCv1, hlinR, hlinS] at h; exact h.symm
      have hc21 : α * g21 = rDu 1 * g11 + rCu 1 * g21 := by
        have h := dot3_mulVec v₂ C u₁
        rw [hCu1, hCv2, hlinSR, hlinL] at h; exact h
      have hd12 : β * g12 = rDu 0 * g12 + rCu 0 * g22 := by
        have h := dot3_mulVec v₁ D u₂
        rw [hDu2, hDv1, hlinSR, hlinL] at h; exact h
      have hd21 : β * g21 = rDu 0 * g21 + rDu 1 * g22 := by
        have h := dot3_mulVec v₂ D u₁
        rw [hDu1, hDv2, hlinR, hlinS] at h; exact h.symm
      have hc22 : rCu 0 * g21 = rDu 1 * g12 := by
        have h := dot3_mulVec v₂ C u₂
        rw [hCu2, hCv2, hlinR, hlinL] at h; linear_combination h
      ext i; fin_cases i
      · change (rCu 1 - α) * g12 + rCu 0 * g11 = 0; linear_combination -hc12
      · change (rCu 1 - α) * g21 + rDu 1 * g11 = 0; linear_combination -hc21
      · change (rDu 0 - β) * g12 + rCu 0 * g22 = 0; linear_combination -hd12
      · change (rDu 0 - β) * g21 + rDu 1 * g22 = 0; linear_combination -hd21
      · change rCu 0 * g21 - rDu 1 * g12 = 0; linear_combination hc22
    refine ⟨(![rDu 0, rCu 1, coord C 2 2, coord D 2 2], ⟨z, hz_ker⟩), ?_⟩
    apply Prod.ext
    · apply eCoord.injective; rw [hΦ1]; ext i j
      rw [heCoord C i j]
      fin_cases i
      · change (rCu 1 - (rCu 1 - α)) * dot3 (bV 0) (bU j) = dot3 (bV 0) (C.mulVec (bU j))
        rw [hbV0, dot3_mulVec, hCv1]
        simp only [sub_sub_cancel, dot3, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      · change rDu 1 * dot3 (bV 0) (bU j) + rCu 1 * dot3 (bV 1) (bU j) = dot3 (bV 1) (C.mulVec (bU j))
        rw [hbV1, dot3_mulVec, hCv2]
        simp only [hbV0, hbV1, dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      · fin_cases j
        · change (rCu 1 - (rCu 1 - α)) * dot3 (bV 2) (bU 0) = dot3 (bV 2) (C.mulVec (bU 0))
          rw [hbU0, hCu1]
          simp only [sub_sub_cancel, dot3, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        · change rCu 0 * dot3 (bV 2) (bU 0) + rCu 1 * dot3 (bV 2) (bU 1) = dot3 (bV 2) (C.mulVec (bU 1))
          rw [hbU1, hCu2]
          simp only [hbU0, dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        · change coord C 2 2 = dot3 (bV 2) (C.mulVec (bU 2)); exact heCoord C 2 2
    · apply eCoord.injective; rw [hΦ2]; ext i j
      rw [heCoord D i j]
      fin_cases i
      · change rDu 0 * dot3 (bV 0) (bU j) + rCu 0 * dot3 (bV 1) (bU j) = dot3 (bV 0) (D.mulVec (bU j))
        rw [hbV0, dot3_mulVec, hDv1]
        simp only [hbV0, hbV1, dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      · change (rDu 0 - (rDu 0 - β)) * dot3 (bV 1) (bU j) = dot3 (bV 1) (D.mulVec (bU j))
        rw [hbV1, dot3_mulVec, hDv2]
        simp only [sub_sub_cancel, dot3, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      · fin_cases j
        · change rDu 0 * dot3 (bV 2) (bU 0) + rDu 1 * dot3 (bV 2) (bU 1) = dot3 (bV 2) (D.mulVec (bU 0))
          rw [hbU0, hDu1]
          simp only [hbU1, dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        · change (rDu 0 - (rDu 0 - β)) * dot3 (bV 2) (bU 1) = dot3 (bV 2) (D.mulVec (bU 1))
          rw [hbU1, hDu2]
          simp only [sub_sub_cancel, dot3, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        · change coord D 2 2 = dot3 (bV 2) (D.mulVec (bU 2)); exact heCoord D 2 2
  -- Hence `mdim A B = 4 + finrank (ker Ψ)`!
  let f : ((Fin 4 → K) × LinearMap.ker Ψ) →ₗ[K] maninSub A B :=
    { toFun := fun w => ⟨Φ w, hΦ_mem w⟩
      map_add' := fun w₁ w₂ => Subtype.ext (map_add Φ w₁ w₂)
      map_smul' := fun r w => Subtype.ext (map_smul Φ r w) }
  let e : ((Fin 4 → K) × LinearMap.ker Ψ) ≃ₗ[K] maninSub A B := LinearEquiv.ofBijective f
    ⟨fun w₁ w₂ h => hΦ_inj (congrArg Subtype.val h),
     fun Y => let ⟨w, hw⟩ := hΦ_surj Y.1 Y.2; ⟨w, Subtype.ext hw⟩⟩
  unfold mdim
  rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_pi_fintype K]; simp; rfl

/-- Unified proof of `d = 6` and `d = 5` in Region II (`u₁ ∦ u₂` and `v₁ ∦ v₂`). -/
lemma mdim_rankOne_nonparallel [DecidableEq K] {u₁ v₁ u₂ v₂ : Fin 3 → K}
    (hu₁ : u₁ ≠ 0) (hv₁ : v₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hnpu : ¬ Parallel u₁ u₂) (hnpv : ¬ Parallel v₁ v₂) :
    mdim (rankOne u₁ v₁) (rankOne u₂ v₂) = if dot3 v₁ u₂ = 0 ∧ dot3 v₂ u₁ = 0 then 6 else 5 := by
  classical
  have hli_pair (x₁ x₂ : Fin 3 → K) (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hnp : ¬ Parallel x₁ x₂) :
      LinearIndependent K ![x₁, x₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have hc1 : c 1 = 0 := by
      by_contra h1
      apply hnp ⟨-(c 1)⁻¹ * c 0, by
        intro h0
        have hc0 : c 0 = 0 := by
          have := mul_eq_zero.mp h0
          exact this.resolve_left (neg_ne_zero.mpr (inv_ne_zero h1))
        rw [hc0, zero_smul, zero_add] at hc
        exact h1 ((smul_eq_zero.mp hc).resolve_right hx₂), ?_⟩
      have h' : c 1 • x₂ = -(c 0 • x₁) := eq_neg_of_add_eq_zero_right hc
      calc x₂ = (c 1)⁻¹ • (c 1 • x₂) := by rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
        _ = (c 1)⁻¹ • (-(c 0 • x₁)) := by rw [h']
        _ = (-(c 1)⁻¹ * c 0) • x₁ := by rw [smul_neg, smul_smul]; simp [neg_mul]
    rw [hc1, zero_smul, add_zero] at hc
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hc).resolve_right hx₁
    intro i; fin_cases i <;> assumption
  have extend_pair (x₁ x₂ : Fin 3 → K) (hli : LinearIndependent K ![x₁, x₂]) :
      ∃ x₃ : Fin 3 → K, LinearIndependent K ![x₁, x₂, x₃] := by
    have hdim2 : Module.finrank K (Submodule.span K ({x₁, x₂} : Set (Fin 3 → K))) = 2 := by
      have hset : ({x₁, x₂} : Set (Fin 3 → K)) = Set.range ![x₁, x₂] := by ext y; simp [or_comm]
      rw [hset, finrank_span_eq_card hli, Fintype.card_fin]
    have hne : Submodule.span K ({x₁, x₂} : Set (Fin 3 → K)) ≠ ⊤ := by
      intro ht; rw [ht, finrank_top, finrank_fin3] at hdim2; omega
    obtain ⟨x₃, hx₃⟩ : ∃ x₃, x₃ ∉ Submodule.span K ({x₁, x₂} : Set (Fin 3 → K)) := by
      by_contra! hall; exact hne (Submodule.eq_top_iff'.mpr hall)
    refine ⟨x₃, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hc
    have hc2 : c 2 = 0 := by
      by_contra h2
      apply hx₃
      have h' : c 2 • x₃ = -(c 0 • x₁ + c 1 • x₂) := eq_neg_of_add_eq_zero_right hc
      have hx3' : x₃ = (c 2)⁻¹ • (-(c 0 • x₁ + c 1 • x₂)) := by
        rw [← h', smul_smul, inv_mul_cancel₀ h2, one_smul]
      rw [hx3']
      exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))))
    rw [hc2, zero_smul, add_zero] at hc
    have h01 := (Fintype.linearIndependent_iff.mp hli) ![c 0, c 1]
      (by simpa [Fin.sum_univ_two] using hc)
    intro i; fin_cases i
    · exact h01 0
    · exact h01 1
    · exact hc2
  have hliU2 := hli_pair u₁ u₂ hu₁ hu₂ hnpu
  have hliV2 := hli_pair v₁ v₂ hv₁ hv₂ hnpv
  obtain ⟨u₃, hliU⟩ := extend_pair u₁ u₂ hliU2
  obtain ⟨v₃, hliV⟩ := extend_pair v₁ v₂ hliV2
  let bU : Module.Basis (Fin 3) K (Fin 3 → K) :=
    basisOfLinearIndependentOfCardEqFinrank hliU (by rw [Fintype.card_fin, finrank_fin3])
  let bV : Module.Basis (Fin 3) K (Fin 3 → K) :=
    basisOfLinearIndependentOfCardEqFinrank hliV (by rw [Fintype.card_fin, finrank_fin3])
  let coord : M3 K →ₗ[K] M3 K :=
    { toFun := fun M => Matrix.of fun i j => dot3 (bV i) (M.mulVec (bU j))
      map_add' := fun M₁ M₂ => by
        ext i j; simp [Matrix.add_mulVec, dot3, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r M => by
        ext i j; simp only [Matrix.smul_mulVec, dot3, Pi.smul_apply, smul_eq_mul,
          Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring }
  have hcoord_bij : Function.Bijective coord := by
    have hinj : Function.Injective coord := by
      rw [← LinearMap.ker_eq_bot]
      ext M
      simp only [LinearMap.mem_ker, Submodule.mem_bot]
      constructor
      · intro hM
        have hdot0 (i j : Fin 3) : dot3 (bV i) (M.mulVec (bU j)) = 0 := congrFun (congrFun hM i) j
        have hmul0 (j : Fin 3) : M.mulVec (bU j) = 0 := by
          ext r
          have hrepr := bV.sum_repr (Pi.single r (1 : K))
          have h0 : dot3 (Pi.single r (1 : K)) (M.mulVec (bU j)) = 0 := by
            rw [← hrepr]
            have hlin (a b c : K) (w : Fin 3 → K) :
                dot3 (a • bV 0 + b • bV 1 + c • bV 2) w =
                  a * dot3 (bV 0) w + b * dot3 (bV 1) w + c * dot3 (bV 2) w := by
              simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
            simp only [Fin.sum_univ_three]
            rw [hlin, hdot0 0 j, hdot0 1 j, hdot0 2 j]; ring
          simpa [dot3, Pi.single_apply] using h0
        apply matrix_ext_mulVec
        intro x
        rw [← bU.sum_repr x, Matrix.mulVec_sum]
        simp [Matrix.mulVec_smul, hmul0]
      · rintro rfl; ext i j; simp [coord, dot3]
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let eCoord : M3 K ≃ₗ[K] M3 K := LinearEquiv.ofBijective coord hcoord_bij
  have hcore := mdim_rankOne_nonparallel_core hu₁ hv₁ hu₂ hv₂ hliV2 bU bV
    (by simp [bU]) (by simp [bU]) (by simp [bV]) (by simp [bV]) eCoord (fun _ _ _ => rfl)
  rw [hcore, finrank_ker_psiMap]
  · split_ifs <;> rfl
  · rintro ⟨hg12, hg21⟩
    by_contra! hall
    obtain ⟨hg11, hg22⟩ := hall
    obtain ⟨φ₁, hφ₁⟩ := dot3_linear v₁
    obtain ⟨φ₂, hφ₂⟩ := dot3_linear v₂
    have hle : Submodule.span K ({u₁, u₂} : Set (Fin 3 → K)) ≤ LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂ := by
      rw [Submodule.span_le]
      intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨by change φ₁ x = 0; rw [hφ₁]; exact hg11, by change φ₂ x = 0; rw [hφ₂]; exact hg21⟩
      · exact ⟨by change φ₁ x = 0; rw [hφ₁]; exact hg12, by change φ₂ x = 0; rw [hφ₂]; exact hg22⟩
    have hdim_span : Module.finrank K (Submodule.span K ({u₁, u₂} : Set (Fin 3 → K))) = 2 := by
      have hset : ({u₁, u₂} : Set (Fin 3 → K)) = Set.range ![u₁, u₂] := by ext y; simp [or_comm]
      rw [hset, finrank_span_eq_card hliU2, Fintype.card_fin]
    have hker1 : Module.finrank K (LinearMap.ker φ₁) = 2 := by
      have ⟨j, hj⟩ : ∃ j, v₁ j ≠ 0 := Function.ne_iff.mp hv₁
      have hsurj : LinearMap.range φ₁ = ⊤ := by
        rw [Submodule.eq_top_iff']; intro y; refine ⟨(y * (v₁ j)⁻¹) • Pi.single j 1, ?_⟩
        rw [map_smul, hφ₁]; simp [dot3, Pi.single_apply, hj]
      have hrt := LinearMap.finrank_range_add_finrank_ker φ₁
      rw [hsurj, finrank_top, Module.finrank_self, finrank_fin3] at hrt; omega
    have hker_ne : LinearMap.ker φ₁ ≠ LinearMap.ker φ₂ := by
      intro heq
      have ⟨j, hj⟩ : ∃ j, v₁ j ≠ 0 := Function.ne_iff.mp hv₁
      let x0 := (v₁ j)⁻¹ • (Pi.single j (1 : K) : Fin 3 → K)
      have hx0 : φ₁ x0 = 1 := by rw [map_smul, hφ₁]; simp [x0, dot3, Pi.single_apply, hj]
      have hveq : v₂ = (φ₂ x0) • v₁ := by
        ext r
        have hmem : Pi.single r 1 - φ₁ (Pi.single r 1) • x0 ∈ LinearMap.ker φ₁ := by
          rw [LinearMap.mem_ker, map_sub, map_smul, hx0, smul_eq_mul, mul_one, sub_self]
        rw [heq] at hmem
        have h0 := LinearMap.mem_ker.mp hmem
        rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero, hφ₂, hφ₁] at h0
        simpa [dot3, Pi.single_apply, mul_comm] using h0
      exact hnpv ⟨φ₂ x0, fun h0 => hv₂ (by rw [hveq, h0, zero_smul]), hveq⟩
    have hinf_lt : LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂ < LinearMap.ker φ₁ := by
      apply lt_of_le_of_ne inf_le_left
      intro heq
      have hle2 : LinearMap.ker φ₁ ≤ LinearMap.ker φ₂ := heq ▸ inf_le_right
      have hker2 : Module.finrank K (LinearMap.ker φ₂) = 2 := by
        have ⟨j, hj⟩ : ∃ j, v₂ j ≠ 0 := Function.ne_iff.mp hv₂
        have hsurj : LinearMap.range φ₂ = ⊤ := by
          rw [Submodule.eq_top_iff']; intro y; refine ⟨(y * (v₂ j)⁻¹) • Pi.single j 1, ?_⟩
          rw [map_smul, hφ₂]; simp [dot3, Pi.single_apply, hj]
        have hrt := LinearMap.finrank_range_add_finrank_ker φ₂
        rw [hsurj, finrank_top, Module.finrank_self, finrank_fin3] at hrt; omega
      exact hker_ne (Submodule.eq_of_le_of_finrank_eq hle2 (by omega))
    have h1 := Submodule.finrank_mono hle
    have h2 := Submodule.finrank_lt_finrank_of_lt hinf_lt
    omega

lemma mdim_rankOne_parallel_v {u₁ u₂ v : Fin 3 → K}
    (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hv : v ≠ 0) (hnp : ¬ Parallel u₁ u₂) :
    mdim (rankOne u₁ v) (rankOne u₂ v) = 8 := by
  have h1 : (rankOne u₁ v)ᵀ = rankOne v u₁ := by ext i j; simp [rankOne, mul_comm]
  have h2 : (rankOne u₂ v)ᵀ = rankOne v u₂ := by ext i j; simp [rankOne, mul_comm]
  rw [← mdim_transpose, h1, h2]
  exact mdim_rankOne_parallel_u hv hu₁ hu₂ hnp

/-- Complete support theorem: for ALL `A, B ∈ M_3(K)`, `mdim A B ∈ {3, 4, 5, 6, 8, 10, 18}`. -/
theorem mdim_mem_support (A B : M3 K) :
    mdim A B ∈ ({3, 4, 5, 6, 8, 10, 18} : Finset ℕ) := by
  classical
  by_cases hAs : IsScalar A
  · rcases hAs with ⟨c, rfl⟩
    rw [mdim_scalar_left]
    by_cases hBs : IsScalar B
    · rw [finrank_cent_of_isScalar hBs]; decide
    · by_cases hBd : IsDeg2 B
      · rw [finrank_cent_of_isDeg2 hBd]; decide
      · rw [finrank_cent_of_regular ⟨hBs, hBd⟩]; decide
  · by_cases hAd : IsDeg2 A
    · by_cases hBs : IsScalar B
      · rw [mdim_symm]; rcases hBs with ⟨c, rfl⟩
        rw [mdim_scalar_left, finrank_cent_of_isDeg2 hAd]; decide
      · by_cases hBd : IsDeg2 B
        · rcases hAd with ⟨c₁, u₁, v₁, hu₁, hv₁, rfl⟩
          rcases hBd with ⟨c₂, u₂, v₂, hu₂, hv₂, rfl⟩
          rw [add_comm (c₁ • 1), mdim_add_scalar_left, add_comm (c₂ • 1), mdim_add_scalar_right]
          by_cases hpu : Parallel u₁ u₂
          · by_cases hpv : Parallel v₁ v₂
            · rw [mdim_rankOne_parallel_both hu₁ hv₁ hpu hpv]; decide
            · rcases hpu with ⟨a, ha, rfl⟩
              have hB : rankOne (a • u₁) v₂ = a • rankOne u₁ v₂ := by ext i j; simp [rankOne]; ring
              rw [hB, mdim_symm, mdim_smul_left ha, mdim_symm,
                mdim_rankOne_parallel_u hu₁ hv₁ hv₂ hpv]; decide
          · by_cases hpv : Parallel v₁ v₂
            · rcases hpv with ⟨b, hb, rfl⟩
              have hB : rankOne u₂ (b • v₁) = b • rankOne u₂ v₁ := by ext i j; simp [rankOne]; ring
              rw [hB, mdim_symm, mdim_smul_left hb, mdim_symm,
                mdim_rankOne_parallel_v hu₁ hu₂ hv₁ hpu]; decide
            · rw [mdim_rankOne_nonparallel hu₁ hv₁ hu₂ hv₂ hpu hpv]
              split_ifs <;> decide
        · rw [mdim_symm]
          have h := mdim_regular_mem ⟨hBs, hBd⟩ A
          simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          tauto
    · have h := mdim_regular_mem ⟨hAs, hAd⟩ B
      simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      tauto

/-! ### Section 4B: Algebraic helpers for exact counting -/

lemma rankOne_eq_rankOne_iff {u₁ v₁ u₂ v₂ : Fin 3 → K}
    (hu₁ : u₁ ≠ 0) (hv₁ : v₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hv₂ : v₂ ≠ 0) :
    rankOne u₁ v₁ = rankOne u₂ v₂ ↔ ∃ c : K, c ≠ 0 ∧ u₂ = c • u₁ ∧ v₂ = c⁻¹ • v₁ := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ : ∃ i, u₁ i ≠ 0 := Function.ne_iff.mp hu₁
    obtain ⟨j, hj⟩ : ∃ j, v₁ j ≠ 0 := Function.ne_iff.mp hv₁
    have hij : u₁ i * v₁ j = u₂ i * v₂ j := congrFun (congrFun h i) j
    have hu2i : u₂ i ≠ 0 := fun h0 => mul_ne_zero hi hj (by rw [hij, h0, zero_mul])
    let c : K := u₂ i * (u₁ i)⁻¹
    have hc : c ≠ 0 := mul_ne_zero hu2i (inv_ne_zero hi)
    refine ⟨c, hc, ?_, ?_⟩
    · ext r
      have hrj : u₁ r * v₁ j = u₂ r * v₂ j := congrFun (congrFun h r) j
      have hv2j : v₂ j = c⁻¹ * v₁ j := by
        have h1 : c * v₂ j = v₁ j := by
          dsimp [c]; field_simp [hi]; linear_combination -hij
        rw [← h1, inv_mul_cancel_left₀ hc]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [hv2j] at hrj
      have h2 : u₂ r * v₁ j = (c * u₁ r) * v₁ j := by
        have := congrArg (c * ·) hrj
        have h3 : c * (u₂ r * (c⁻¹ * v₁ j)) = u₂ r * v₁ j := by field_simp [hc]
        rw [h3] at this; linear_combination -this
      exact mul_right_cancel₀ hj h2
    · ext s
      have his : u₁ i * v₁ s = u₂ i * v₂ s := congrFun (congrFun h i) s
      simp only [Pi.smul_apply, smul_eq_mul]
      dsimp [c]; field_simp [hi, hu2i]; linear_combination -his
  · rintro ⟨c, hc, rfl, rfl⟩
    ext i j; simp only [rankOne, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hc]

lemma isDeg2_iff_isNilp1_or_isIdem1 {A : M3 K} : IsDeg2 A ↔ IsNilp1 A ∨ IsIdem1 A := by
  constructor
  · rintro ⟨c, u, v, hu, hv, rfl⟩
    by_cases h : dot3 v u = 0
    · exact Or.inl ⟨c, u, v, hu, hv, h, rfl⟩
    · exact Or.inr ⟨c, u, v, hu, hv, h, rfl⟩
  · rintro (⟨c, u, v, hu, hv, _, rfl⟩ | ⟨c, u, v, hu, hv, _, rfl⟩) <;> exact ⟨c, u, v, hu, hv, rfl⟩

lemma isNilp1_disjoint_isIdem1 {A : M3 K} : ¬ (IsNilp1 A ∧ IsIdem1 A) := by
  rintro ⟨⟨c₁, u₁, v₁, hu₁, hv₁, h0, rfl⟩, ⟨c₂, u₂, v₂, hu₂, hv₂, hne, heq⟩⟩
  have hR := (isDeg2_scalar_unique heq).2
  obtain ⟨c, hc, rfl, rfl⟩ := (rankOne_eq_rankOne_iff hu₁ hv₁ hu₂ hv₂).mp hR
  apply hne
  have hdot : dot3 (c⁻¹ • v₁) (c • u₁) = dot3 v₁ u₁ := by
    simp only [dot3, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => by field_simp [hc]
  rw [hdot, h0]

lemma isScalar_disjoint_isDeg2 {A : M3 K} : ¬ (IsScalar A ∧ IsDeg2 A) := by
  rintro ⟨⟨c₁, rfl⟩, ⟨c₂, u, v, hu, hv, heq⟩⟩
  have h1 := (isDeg2_scalar_unique (c₁ := c₁) (c₂ := c₂) (u₁ := 0) (v₁ := 0) (u₂ := u) (v₂ := v)
    (by rw [heq]; ext i j; simp [rankOne])).2
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := Function.ne_iff.mp hu
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hv
  have hij := congrFun (congrFun h1 i) j
  simp [rankOne] at hij
  exact hij.elim hi hj

lemma isDeg2_conj (g : GL (Fin 3) K) {A : M3 K} (h : IsDeg2 A) :
    IsDeg2 (g.1 * A * g.2) := by
  rcases h with ⟨c, u, v, hu, hv, rfl⟩
  refine ⟨c, g.1.mulVec u, g.2ᵀ.mulVec v, ?_, ?_, ?_⟩
  · intro h0; apply hu
    calc u = (g.2 * g.1).mulVec u := by simp
      _ = g.2.mulVec (g.1.mulVec u) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  · intro h0; apply hv
    have hg : (g.1 * g.2)ᵀ = 1 := by simp
    calc v = (g.1ᵀ * g.2ᵀ).mulVec v := by rw [← Matrix.transpose_mul]; simp
      _ = g.1ᵀ.mulVec (g.2ᵀ.mulVec v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  · rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc, g.val_inv,
      ← mul_assoc, matrix_mul_rankOne, rankOne_mul_matrix]

lemma isNilp1_conj (g : GL (Fin 3) K) {A : M3 K} (h : IsNilp1 A) :
    IsNilp1 (g.1 * A * g.2) := by
  rcases h with ⟨c, u, v, hu, hv, hdot, rfl⟩
  refine ⟨c, g.1.mulVec u, g.2ᵀ.mulVec v, ?_, ?_, ?_, ?_⟩
  · intro h0; apply hu
    calc u = (g.2 * g.1).mulVec u := by simp
      _ = g.2.mulVec (g.1.mulVec u) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  · intro h0; apply hv
    calc v = (g.1ᵀ * g.2ᵀ).mulVec v := by rw [← Matrix.transpose_mul]; simp
      _ = g.1ᵀ.mulVec (g.2ᵀ.mulVec v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  · rw [← dot3_mulVec, Matrix.mulVec_mulVec, g.inv_val, Matrix.one_mulVec, hdot]
  · rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc, g.val_inv,
      ← mul_assoc, matrix_mul_rankOne, rankOne_mul_matrix]

lemma isIdem1_conj (g : GL (Fin 3) K) {A : M3 K} (h : IsIdem1 A) :
    IsIdem1 (g.1 * A * g.2) := by
  rcases h with ⟨c, u, v, hu, hv, hdot, rfl⟩
  refine ⟨c, g.1.mulVec u, g.2ᵀ.mulVec v, ?_, ?_, ?_, ?_⟩
  · intro h0; apply hu
    calc u = (g.2 * g.1).mulVec u := by simp
      _ = g.2.mulVec (g.1.mulVec u) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  · intro h0; apply hv
    calc v = (g.1ᵀ * g.2ᵀ).mulVec v := by rw [← Matrix.transpose_mul]; simp
      _ = g.1ᵀ.mulVec (g.2ᵀ.mulVec v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  · rw [← dot3_mulVec, Matrix.mulVec_mulVec, g.inv_val, Matrix.one_mulVec]; exact hdot
  · rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc, g.val_inv,
      ← mul_assoc, matrix_mul_rankOne, rankOne_mul_matrix]

lemma isScalar_conj (g : GL (Fin 3) K) {A : M3 K} (h : IsScalar A) :
    IsScalar (g.1 * A * g.2) := by
  rcases h with ⟨c, rfl⟩
  exact ⟨c, by rw [mul_smul_comm, smul_mul_assoc, mul_one, g.val_inv]⟩

lemma isRegular_conj (g : GL (Fin 3) K) {A : M3 K} (h : IsRegular A) :
    IsRegular (g.1 * A * g.2) := by
  refine ⟨fun hs => h.1 ?_, fun hd => h.2 ?_⟩
  · have := isScalar_conj g⁻¹ hs
    simpa [mul_assoc] using this
  · have := isDeg2_conj g⁻¹ hd
    simpa [mul_assoc] using this

/-- Shifting `B` by `β • A` preserves `mdim A B` whenever `A` is regular. -/
lemma mdim_regular_add_smul {A : M3 K} (hreg : IsRegular A) (B : M3 K) (β : K) :
    mdim A (B + β • A) = mdim A B := by
  have h1 := mdim_regular_add_finrank hreg (B + β • A)
  have h2 := mdim_regular_add_finrank hreg B
  have hc1 : comm A (B + β • A) = comm A B := by
    simp [comm, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  have hc2 : comm (A ^ 2) (B + β • A) = comm (A ^ 2) B := by
    simp only [comm, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, sq]
    rw [mul_assoc A A A]; abel
  have hc3 : comm A ((B + β • A) ^ 2) = comm A (B ^ 2) + β • comm (A ^ 2) B := by
    simp only [comm, sq, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_add,
      mul_assoc]
    abel
  have hspan : Submodule.span K ({comm A (B + β • A), comm (A ^ 2) (B + β • A),
        comm A ((B + β • A) ^ 2)} : Set (M3 K)) =
      Submodule.span K ({comm A B, comm (A ^ 2) B, comm A (B ^ 2)} : Set (M3 K)) := by
    rw [hc1, hc2, hc3]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x (rfl | rfl | rfl)
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · exact Submodule.add_mem _ (Submodule.subset_span (by simp))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · rw [Submodule.span_le]
      rintro x (rfl | rfl | rfl)
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · have heq : comm A (B ^ 2) = (comm A (B ^ 2) + β • comm (A ^ 2) B) - β • comm (A ^ 2) B := by
          abel
        rw [heq]
        exact Submodule.sub_mem _ (Submodule.subset_span (by simp))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  rw [hspan] at h1
  omega

/-- For any `IsDeg2 P`, `polySub P = span {1, P}` and every `Q ∈ polySub P` has the form `a • 1 + b • P`. -/
lemma mem_polySub_of_isDeg2 {P : M3 K} (hP : IsDeg2 P) (Q : M3 K) :
    Q ∈ polySub P ↔ ∃ a b : K, Q = a • 1 + b • P := by
  rcases hP with ⟨c, u, v, hu, hv, rfl⟩
  constructor
  · intro hQ
    rw [mem_polySub_iff] at hQ
    rcases hQ with ⟨a, b, d, rfl⟩
    have hsq : (c • (1 : M3 K) + rankOne u v) ^ 2 =
        (-(c * c + c * dot3 v u)) • (1 : M3 K) + (2 * c + dot3 v u) • (c • 1 + rankOne u v) := by
      have hR2 : rankOne u v * rankOne u v = dot3 v u • rankOne u v := rankOne_mul_rankOne u v u v
      simp only [sq, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hR2,
        smul_add, smul_smul]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    refine ⟨a + d * (-(c * c + c * dot3 v u)), b + d * (2 * c + dot3 v u), ?_⟩
    rw [hsq]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  · rintro ⟨a, b, rfl⟩
    rw [mem_polySub_iff]
    exact ⟨a, b, 0, by simp⟩

lemma cent_eq_of_mem_polySub {P₁ P₂ : M3 K} (hD1 : IsDeg2 P₁) (hD2 : IsDeg2 P₂)
    (hmem : P₂ ∈ polySub P₁) : cent P₂ = cent P₁ := by
  obtain ⟨a, b, rfl⟩ := (mem_polySub_of_isDeg2 hD1 P₂).mp hmem
  have hb : b ≠ 0 := by
    rintro rfl; simp only [zero_smul, add_zero] at hD2
    exact isScalar_disjoint_isDeg2 ⟨⟨a, rfl⟩, hD2⟩
  ext M
  change (a • 1 + b • P₁) * M = M * (a • 1 + b • P₁) ↔ P₁ * M = M * P₁
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, add_right_inj]
  exact ⟨fun h => smul_right_injective (M3 K) hb h, fun h => by rw [h]⟩

/-- Disjointness of `cent P \ polySub A` across distinct 2D subalgebras in `polySub A`! -/
lemma cent_inter_eq_polySub {A P₁ P₂ : M3 K} (hreg : IsRegular A)
    (hP1 : P₁ ∈ polySub A) (hP2 : P₂ ∈ polySub A) (hD1 : IsDeg2 P₁) (hD2 : IsDeg2 P₂)
    (hnot : P₂ ∉ polySub P₁) : cent P₁ ⊓ cent P₂ = polySub A := by
  classical
  have hli : LinearIndependent K ![(1 : M3 K), P₁, P₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hc
    have hc2 : c 2 = 0 := by
      by_contra h2
      apply hnot
      rw [mem_polySub_of_isDeg2 hD1]
      refine ⟨-(c 2)⁻¹ * c 0, -(c 2)⁻¹ * c 1, ?_⟩
      have h' : c 2 • P₂ = -(c 0 • 1 + c 1 • P₁) := eq_neg_of_add_eq_zero_right hc
      calc P₂ = (c 2)⁻¹ • (c 2 • P₂) := by rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
        _ = (c 2)⁻¹ • (-(c 0 • 1 + c 1 • P₁)) := by rw [h']
        _ = (-(c 2)⁻¹ * c 0) • 1 + (-(c 2)⁻¹ * c 1) • P₁ := by
            rw [smul_neg, smul_add, neg_add, smul_smul, smul_smul]; simp [neg_mul]
    rw [hc2, zero_smul, add_zero] at hc
    have hc1 : c 1 = 0 := by
      by_contra h1
      apply isScalar_disjoint_isDeg2 ⟨⟨-(c 1)⁻¹ * c 0, ?_⟩, hD1⟩
      have h' : c 1 • P₁ = -(c 0 • (1 : M3 K)) := eq_neg_of_add_eq_zero_right hc
      calc P₁ = (c 1)⁻¹ • (c 1 • P₁) := by rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
        _ = (c 1)⁻¹ • (-(c 0 • 1)) := by rw [h']
        _ = (-(c 1)⁻¹ * c 0) • 1 := by rw [smul_neg, smul_smul]; simp [neg_mul]
    rw [hc1, zero_smul, add_zero] at hc
    have hc0 : c 0 = 0 := by
      by_contra h0
      have h10 := congrFun (congrFun hc 0) 0
      simp [h0] at h10
    intro i; fin_cases i <;> assumption
  have hspan_le : Submodule.span K ({(1 : M3 K), P₁, P₂} : Set (M3 K)) ≤ polySub A := by
    rw [Submodule.span_le]
    rintro x (rfl | rfl | rfl)
    · change (1 : M3 K) ∈ polySub A; rw [mem_polySub_iff]; exact ⟨1, 0, 0, by simp⟩
    · exact hP1
    · exact hP2
  have hdim_span : Module.finrank K (Submodule.span K ({(1 : M3 K), P₁, P₂} : Set (M3 K))) = 3 := by
    have hset : ({(1 : M3 K), P₁, P₂} : Set (M3 K)) = Set.range ![(1 : M3 K), P₁, P₂] := by
      ext y; simp [Fin.exists_fin_succ, or_comm, or_left_comm, or_assoc]
    rw [hset, finrank_span_eq_card hli, Fintype.card_fin]
  have hdim_poly : Module.finrank K (polySub A) = 3 := by
    rw [← cent_eq_polySub_of_regular hreg, finrank_cent_of_regular hreg]
  have hspan_eq : Submodule.span K ({(1 : M3 K), P₁, P₂} : Set (M3 K)) = polySub A :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (by omega)
  apply le_antisymm
  · intro B ⟨hB1, hB2⟩
    rw [← cent_eq_polySub_of_regular hreg]
    have hA_mem : A ∈ Submodule.span K ({(1 : M3 K), P₁, P₂} : Set (M3 K)) := by
      rw [hspan_eq, mem_polySub_iff]; exact ⟨0, 1, 0, by simp⟩
    have hcomm_span : ∀ X ∈ Submodule.span K ({(1 : M3 K), P₁, P₂} : Set (M3 K)), X * B = B * X := by
      intro X hX
      refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by
        rw [add_mul, mul_add, hx, hy]) (fun r x _ hx => by
        rw [smul_mul_assoc, mul_smul_comm, hx]) hX
      rintro y (rfl | rfl | rfl)
      · simp
      · exact hB1
      · exact hB2
    exact hcomm_span A hA_mem
  · intro B hB
    rw [mem_polySub_iff] at hB hP1 hP2
    rcases hB with ⟨a, b, c, rfl⟩
    have hcomm_poly (X : M3 K) (hX : ∃ x y z : K, X = x • 1 + y • A + z • A ^ 2) :
        X * (a • 1 + b • A + c • A ^ 2) = (a • 1 + b • A + c • A ^ 2) * X := by
      rcases hX with ⟨x, y, z, rfl⟩
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, mul_one, one_mul, sq,
        mul_assoc, smul_smul]
      have hmc (r s : K) (M : M3 K) : (r * s) • M = (s * r) • M := by rw [mul_comm]
      rw [hmc x a, hmc x b, hmc x c, hmc y a, hmc y b, hmc y c, hmc z a, hmc z b, hmc z c]
      abel
    exact ⟨hcomm_poly P₁ hP1, hcomm_poly P₂ hP2⟩

def E11 : M3 K := rankOne (Pi.single 1 1) (Pi.single 1 1)
def E12 : M3 K := rankOne (Pi.single 1 1) (Pi.single 2 1)

/-- Explicit conjugation fixing `E00` and sending a bottom-right idempotent rank-1 matrix to `Δ • E11`. -/
lemma exists_conj_block2_E11 {u v : Fin 3 → K}
    (hu0 : u 0 = 0) (hv0 : v 0 = 0) (hdot : dot3 v u ≠ 0) :
    ∃ g : GL (Fin 3) K, g.1 * E00 * g.2 = E00 ∧ g.1 * rankOne u v * g.2 = dot3 v u • E11 := by
  let a := u 1; let b := u 2; let c := v 1; let d := v 2
  let Δ := dot3 v u
  have hΔ : Δ = a * c + b * d := by
    simp only [Δ, dot3, Fin.sum_univ_three, hu0, hv0, mul_zero, zero_add]; ring
  have hΔ0 : Δ ≠ 0 := hdot
  let M : M3 K := Matrix.of fun i j => match i, j with
    | 0, 0 => 1 | 1, 1 => c | 1, 2 => d | 2, 1 => -b | 2, 2 => a | _, _ => 0
  let N : M3 K := Matrix.of fun i j => match i, j with
    | 0, 0 => 1 | 1, 1 => a * Δ⁻¹ | 1, 2 => -d * Δ⁻¹ | 2, 1 => b * Δ⁻¹ | 2, 2 => c * Δ⁻¹ | _, _ => 0
  have hMN : M * N = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, N, Matrix.mul_apply, Fin.sum_univ_three] <;>
      (try (field_simp [hΔ0]; linear_combination -hΔ)) <;> (try ring)
  have hNM : N * M = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, N, Matrix.mul_apply, Fin.sum_univ_three] <;>
      (try (field_simp [hΔ0]; linear_combination -hΔ)) <;> (try ring)
  refine ⟨⟨M, N, hMN, hNM⟩, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, N, E00, rankOne, Matrix.mul_apply, Pi.single_apply]
  · have hMu : M.mulVec u = Δ • Pi.single 1 1 := by
      ext i; fin_cases i
      · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hu0]
      · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hu0]
        simp only [a, b, c, d] at hΔ; linear_combination -hΔ
      · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hu0, a, b]; ring
    have hNv : Nᵀ.mulVec v = Pi.single 1 1 := by
      ext i; fin_cases i
      · simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hv0]
      · simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hv0]
        field_simp [hΔ0]; simp only [a, b, c, d] at hΔ; linear_combination -hΔ
      · simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hv0, c, d]; ring
    rw [matrix_mul_rankOne, rankOne_mul_matrix, hMu, hNv]
    ext i j; simp [E11, rankOne, Δ, mul_assoc]

/-- Explicit conjugation fixing `E00` and sending a bottom-right nilpotent rank-1 matrix to `E12`. -/
lemma exists_conj_block2_E12 {u v : Fin 3 → K}
    (hu : u ≠ 0) (hv : v ≠ 0) (hu0 : u 0 = 0) (hv0 : v 0 = 0) (hdot : dot3 v u = 0) :
    ∃ g : GL (Fin 3) K, g.1 * E00 * g.2 = E00 ∧ g.1 * rankOne u v * g.2 = E12 := by
  have hrel : u 1 * v 1 + u 2 * v 2 = 0 := by
    have := hdot; simp only [dot3, Fin.sum_univ_three, hu0, hv0, mul_zero, zero_add] at this
    linear_combination this
  by_cases ha : u 1 = 0
  · have hb : u 2 ≠ 0 := by
      intro hb; apply hu; ext i; fin_cases i <;> assumption
    have hd : v 2 = 0 := by
      rw [ha, zero_mul, zero_add] at hrel; exact (mul_eq_zero.mp hrel).resolve_left hb
    have hc : v 1 ≠ 0 := by
      intro hc; apply hv; ext i; fin_cases i <;> assumption
    let M : M3 K := Matrix.of fun i j => match i, j with
      | 0, 0 => 1 | 1, 2 => (u 2)⁻¹ | 2, 1 => v 1 | _, _ => 0
    let N : M3 K := Matrix.of fun i j => match i, j with
      | 0, 0 => 1 | 1, 2 => (v 1)⁻¹ | 2, 1 => u 2 | _, _ => 0
    have hMN : M * N = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, N, Matrix.mul_apply, Fin.sum_univ_three, hb, hc]
    have hNM : N * M = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, N, Matrix.mul_apply, Fin.sum_univ_three, hb, hc]
    refine ⟨⟨M, N, hMN, hNM⟩, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, N, E00, rankOne, Matrix.mul_apply, Fin.sum_univ_three, Pi.single_apply]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, N, E12, rankOne, Matrix.mul_apply, Fin.sum_univ_three, Pi.single_apply,
          hu0, hv0, ha, hd, hb, hc]
  · have hd : v 2 ≠ 0 := by
      intro hd
      rw [hd, mul_zero, add_zero] at hrel
      have hc : v 1 = 0 := (mul_eq_zero.mp hrel).resolve_left ha
      apply hv; ext i; fin_cases i <;> assumption
    let M : M3 K := Matrix.of fun i j => match i, j with
      | 0, 0 => 1 | 1, 1 => (u 1)⁻¹ | 2, 1 => v 1 | 2, 2 => v 2 | _, _ => 0
    let N : M3 K := Matrix.of fun i j => match i, j with
      | 0, 0 => 1 | 1, 1 => u 1 | 2, 1 => -(u 1 * v 1 * (v 2)⁻¹) | 2, 2 => (v 2)⁻¹ | _, _ => 0
    have hMN : M * N = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, N, Matrix.mul_apply, Fin.sum_univ_three, ha, hd] <;>
        (try (field_simp [ha, hd]; ring))
    have hNM : N * M = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, N, Matrix.mul_apply, Fin.sum_univ_three, ha, hd] <;>
        (try (field_simp [ha, hd]; ring))
    refine ⟨⟨M, N, hMN, hNM⟩, ?_, ?_⟩
    · have hMe : M.mulVec (Pi.single 0 1) = Pi.single 0 1 := by
        ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have hNe : Nᵀ.mulVec (Pi.single 0 1) = Pi.single 0 1 := by
        ext i; fin_cases i <;> simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      change M * rankOne (Pi.single 0 1) (Pi.single 0 1) * N = rankOne (Pi.single 0 1) (Pi.single 0 1)
      rw [matrix_mul_rankOne, rankOne_mul_matrix, hMe, hNe]
    · have hMu : M.mulVec u = Pi.single 1 1 := by
        ext i; fin_cases i
        · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hu0]
        · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hu0, ha]
        · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hu0]
          linear_combination hrel
      have hNv : Nᵀ.mulVec v = Pi.single 2 1 := by
        ext i; fin_cases i
        · simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hv0]
        · simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hv0]
          field_simp [hd]; ring
        · simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hv0, hd]
      rw [matrix_mul_rankOne, rankOne_mul_matrix, hMu, hNv]; rfl

/-- No regular matrix commutes with both `E02` and a nilpotent `P₂ ∈ cent E02 \ polySub E02`. -/
lemma no_regular_in_cent_E02_nilp {P₂ : M3 K} (hP2c : P₂ ∈ cent (E02 : M3 K))
    (hP2n : IsNilp1 P₂) (hnot : P₂ ∉ polySub (E02 : M3 K))
    {A : M3 K} (hA1 : A ∈ cent (E02 : M3 K)) (hA2 : A ∈ cent P₂) : ¬ IsRegular A := by
  intro hreg
  rcases hP2n with ⟨c₂, u, v, hu, hv, hdot, rfl⟩
  have hR_cent : rankOne u v ∈ cent (E02 : M3 K) := by
    change E02 * rankOne u v = rankOne u v * E02
    have h := hP2c; change E02 * (c₂ • 1 + rankOne u v) = (c₂ • 1 + rankOne u v) * E02 at h
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
      add_right_inj] at h
    exact h
  have hE := cent_E02_entries hR_cent
  have h10 : u 1 * v 0 = 0 := hE.1
  have h20 : u 2 * v 0 = 0 := hE.2.1
  have h21 : u 2 * v 1 = 0 := hE.2.2.1
  have h0022 : u 0 * v 0 = u 2 * v 2 := hE.2.2.2
  have hdot' : v 0 * u 0 + v 1 * u 1 + v 2 * u 2 = 0 := by
    simpa [dot3, Fin.sum_univ_three] using hdot
  -- Show `u 2 = 0` and `v 0 = 0`
  have hv0 : v 0 = 0 := by
    by_contra hv0
    have hu1 : u 1 = 0 := (mul_eq_zero.mp h10).resolve_right hv0
    have hu2 : u 2 = 0 := (mul_eq_zero.mp h20).resolve_right hv0
    rw [hu2, zero_mul] at h0022
    have hu0 : u 0 = 0 := (mul_eq_zero.mp h0022).resolve_right hv0
    exact hu (by ext i; fin_cases i <;> assumption)
  have hu2 : u 2 = 0 := by
    by_contra hu2
    have hv1 : v 1 = 0 := (mul_eq_zero.mp h21).resolve_left hu2
    rw [hv0, mul_zero] at h0022
    have hv2 : v 2 = 0 := (mul_eq_zero.mp h0022.symm).resolve_left hu2
    exact hv (by ext i; fin_cases i <;> assumption)
  -- Now `v 1 * u 1 = 0`, so either `u 1 = 0` or `v 1 = 0`!
  rw [hv0, hu2, zero_mul, mul_zero, zero_add, add_zero] at hdot'
  have hA1E := cent_E02_entries hA1
  have hA_R : rankOne u v * A = A * rankOne u v := by
    have h := hA2; change (c₂ • 1 + rankOne u v) * A = A * (c₂ • 1 + rankOne u v) at h
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      add_right_inj] at h
    exact h
  rcases mul_eq_zero.mp hdot' with hv1 | hu1
  · -- `v 1 = 0`, so `v 2 ≠ 0` and `u 1 ≠ 0` (else `rankOne u v = (u 0 * v 2) • E02`)
    have hv2 : v 2 ≠ 0 := by
      intro hv2; apply hv; ext i; fin_cases i <;> assumption
    have hu1 : u 1 ≠ 0 := by
      intro hu1; apply hnot
      rw [mem_polySub_of_isDeg2 ⟨0, Pi.single 0 1, Pi.single 2 1, by simp, by simp, by simp [E02]⟩]
      refine ⟨c₂, u 0 * v 2, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [E02, rankOne, Pi.single_apply, hu1, hu2, hv0, hv1]
    have h01 := congrFun (congrFun hA_R 0) 2
    have h12 := congrFun (congrFun hA_R 1) 2
    simp only [Matrix.mul_apply, Fin.sum_univ_three, rankOne, Matrix.of_apply,
      hu2, hv0, hv1, hA1E.1, hA1E.2.1, hA1E.2.2.1, mul_zero, zero_mul, add_zero, zero_add] at h01 h12
    have hA01 : A 0 1 = 0 := by
      have h1 : A 0 1 * (u 1 * v 2) = 0 := by
        linear_combination -h01 - (u 0 * v 2) * hA1E.2.2.2
      exact (mul_eq_zero.mp h1).resolve_right (mul_ne_zero hu1 hv2)
    have hA11 : A 1 1 = A 0 0 := by
      have h1 : (A 1 1 - A 0 0) * (u 1 * v 2) = 0 := by
        linear_combination -h12 - (u 1 * v 2) * hA1E.2.2.2
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (mul_ne_zero hu1 hv2))
    -- Now `A = A 0 0 • 1 + rankOne ![A 0 2, A 1 2, 0] (Pi.single 2 1)`, so `IsScalar A ∨ IsDeg2 A`!
    by_cases h0 : A 0 2 = 0 ∧ A 1 2 = 0
    · apply hreg.1; refine ⟨A 0 0, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [hA1E.1, hA1E.2.1, hA1E.2.2.1, ← hA1E.2.2.2, hA01, hA11, h0.1, h0.2]
    · apply hreg.2; refine ⟨A 0 0, ![A 0 2, A 1 2, 0], Pi.single 2 1, ?_, by simp, ?_⟩
      · intro hvec; apply h0
        exact ⟨by simpa using congrFun hvec 0, by simpa using congrFun hvec 1⟩
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [rankOne, Pi.single_apply, hA1E.1, hA1E.2.1, hA1E.2.2.1, ← hA1E.2.2.2, hA01, hA11]
  · -- `u 1 = 0`, so `u 0 ≠ 0` and `v 1 ≠ 0`
    have hu0 : u 0 ≠ 0 := by
      intro hu0; apply hu; ext i; fin_cases i <;> assumption
    have hv1 : v 1 ≠ 0 := by
      intro hv1; apply hnot
      rw [mem_polySub_of_isDeg2 ⟨0, Pi.single 0 1, Pi.single 2 1, by simp, by simp, by simp [E02]⟩]
      refine ⟨c₂, u 0 * v 2, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [E02, rankOne, Pi.single_apply, hu1, hu2, hv0, hv1]
    have h01 := congrFun (congrFun hA_R 0) 1
    have h02 := congrFun (congrFun hA_R 0) 2
    simp only [Matrix.mul_apply, Fin.sum_univ_three, rankOne, Matrix.of_apply,
      hu1, hu2, hv0, hA1E.1, hA1E.2.1, hA1E.2.2.1, mul_zero, zero_mul, add_zero, zero_add] at h01 h02
    have hA11 : A 1 1 = A 0 0 := by
      have h1 : (A 1 1 - A 0 0) * (u 0 * v 1) = 0 := by linear_combination h01
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (mul_ne_zero hu0 hv1))
    have hA12 : A 1 2 = 0 := by
      have h1 : A 1 2 * (u 0 * v 1) = 0 := by
        linear_combination h02 + (u 0 * v 2) * hA1E.2.2.2
      exact (mul_eq_zero.mp h1).resolve_right (mul_ne_zero hu0 hv1)
    by_cases h0 : A 0 1 = 0 ∧ A 0 2 = 0
    · apply hreg.1; refine ⟨A 0 0, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [hA1E.1, hA1E.2.1, hA1E.2.2.1, ← hA1E.2.2.2, hA11, hA12, h0.1, h0.2]
    · apply hreg.2; refine ⟨A 0 0, Pi.single 0 1, ![0, A 0 1, A 0 2], by simp, ?_, ?_⟩
      · intro hvec; apply h0
        exact ⟨by simpa using congrFun hvec 1, by simpa using congrFun hvec 2⟩
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [rankOne, Pi.single_apply, hA1E.1, hA1E.2.1, hA1E.2.2.1, ← hA1E.2.2.2, hA11, hA12]

/-- Regular matrices in `cent E00 ∩ cent E11` are precisely `diag(a, b, c)` with `a, b, c` pairwise distinct. -/
lemma isRegular_mem_cent_E00_E11_iff (A : M3 K) :
    (A ∈ cent (E00 : M3 K) ∧ A ∈ cent (E11 : M3 K) ∧ IsRegular A) ↔
      ∃ a b c : K, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ A = Matrix.diagonal ![a, b, c] := by
  constructor
  · rintro ⟨h0, h1, hreg⟩
    have h0E := cent_E00_entries h0
    have h12 : A 1 2 = 0 := by
      have := congrFun (congrFun h1 1) 2
      simp [E11, rankOne, Matrix.mul_apply, Fin.sum_univ_three, Pi.single_apply] at this
      exact this
    have h21 : A 2 1 = 0 := by
      have := congrFun (congrFun h1 2) 1
      simp [E11, rankOne, Matrix.mul_apply, Fin.sum_univ_three, Pi.single_apply] at this
      exact this.symm
    have hdiag : A = Matrix.diagonal ![A 0 0, A 1 1, A 2 2] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.diagonal, h0E.1, h0E.2.1, h0E.2.2.1, h0E.2.2.2, h12, h21]
    refine ⟨A 0 0, A 1 1, A 2 2, ?_, ?_, ?_, hdiag⟩
    · intro hab
      by_cases hac : A 0 0 = A 2 2
      · apply hreg.1; refine ⟨A 0 0, ?_⟩
        rw [hdiag]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, ← hab, ← hac]
      · apply hreg.2; refine ⟨A 0 0, (A 2 2 - A 0 0) • Pi.single 2 1, Pi.single 2 1, ?_, by simp, ?_⟩
        · intro hvec; exact hac (sub_eq_zero.mp (by simpa using congrFun hvec 2)).symm
        · rw [hdiag]; ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.diagonal, rankOne, Pi.single_apply, ← hab]
    · intro hac
      by_cases hab : A 0 0 = A 1 1
      · apply hreg.1; refine ⟨A 0 0, ?_⟩
        rw [hdiag]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, ← hab, ← hac]
      · apply hreg.2; refine ⟨A 0 0, (A 1 1 - A 0 0) • Pi.single 1 1, Pi.single 1 1, ?_, by simp, ?_⟩
        · intro hvec; exact hab (sub_eq_zero.mp (by simpa using congrFun hvec 1)).symm
        · rw [hdiag]; ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.diagonal, rankOne, Pi.single_apply, ← hac]
    · intro hbc
      by_cases hab : A 0 0 = A 1 1
      · apply hreg.1; refine ⟨A 0 0, ?_⟩
        rw [hdiag]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, ← hab, ← hbc]
      · apply hreg.2; refine ⟨A 1 1, (A 0 0 - A 1 1) • Pi.single 0 1, Pi.single 0 1, ?_, by simp, ?_⟩
        · intro hvec; exact hab (sub_eq_zero.mp (by simpa using congrFun hvec 0))
        · rw [hdiag]; ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.diagonal, rankOne, Pi.single_apply, ← hbc]
  · rintro ⟨a, b, c, hab, hac, hbc, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · change E00 * _ = _ * E00
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [E00, rankOne, Matrix.mul_apply, Fin.sum_univ_three, Pi.single_apply, Matrix.diagonal]
    · change E11 * _ = _ * E11
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [E11, rankOne, Matrix.mul_apply, Fin.sum_univ_three, Pi.single_apply, Matrix.diagonal]
    · rintro ⟨s, hs⟩
      have h0 := congrFun (congrFun hs 0) 0
      have h1 := congrFun (congrFun hs 1) 1
      simp [Matrix.diagonal] at h0 h1
      exact hab (h0.trans h1.symm)
    · rintro ⟨s, u, v, _, _, hs⟩
      -- Diagonal entries `a - s, b - s, c - s` are `u 0 * v 0, u 1 * v 1, u 2 * v 2`;
      -- off-diagonal entries `u i * v j = 0` for `i ≠ j` implies at most ONE of `a-s, b-s, c-s` is nonzero!
      have hdiag : ∀ i : Fin 3, (![a, b, c] i) - s = u i * v i := fun i => by
        have := congrFun (congrFun hs i) i
        simp only [Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
          smul_eq_mul, mul_one, rankOne, Matrix.of_apply] at this
        linear_combination this
      have hoff : ∀ i j : Fin 3, i ≠ j → u i * v j = 0 := fun i j hij => by
        have := congrFun (congrFun hs i) j
        simp only [Matrix.diagonal_apply_ne _ hij, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply_ne hij, smul_zero, zero_add, rankOne, Matrix.of_apply] at this
        exact this.symm
      have h01 : (a - s) * (b - s) = 0 := by
        rw [show a - s = u 0 * v 0 from hdiag 0, show b - s = u 1 * v 1 from hdiag 1]
        have := hoff 0 1 (by decide)
        linear_combination (v 0 * u 1) * this
      have h02 : (a - s) * (c - s) = 0 := by
        rw [show a - s = u 0 * v 0 from hdiag 0, show c - s = u 2 * v 2 from hdiag 2]
        have := hoff 0 2 (by decide)
        linear_combination (v 0 * u 2) * this
      have h12 : (b - s) * (c - s) = 0 := by
        rw [show b - s = u 1 * v 1 from hdiag 1, show c - s = u 2 * v 2 from hdiag 2]
        have := hoff 1 2 (by decide)
        linear_combination (v 1 * u 2) * this
      rcases mul_eq_zero.mp h01 with ha' | hb'
      · rcases mul_eq_zero.mp h12 with hb'' | hc''
        · exact hab (sub_eq_zero.mp ha' |>.trans (sub_eq_zero.mp hb'').symm)
        · exact hac (sub_eq_zero.mp ha' |>.trans (sub_eq_zero.mp hc'').symm)
      · rcases mul_eq_zero.mp h02 with ha'' | hc''
        · exact hab (sub_eq_zero.mp ha'' |>.trans (sub_eq_zero.mp hb').symm)
        · exact hbc (sub_eq_zero.mp hb' |>.trans (sub_eq_zero.mp hc'').symm)

/-- Regular matrices in `cent E00 ∩ cent E12` are precisely `a • 1 + b • E00 + c • E12` with `b ≠ 0 ∧ c ≠ 0`. -/
lemma isRegular_mem_cent_E00_E12_iff (A : M3 K) :
    (A ∈ cent (E00 : M3 K) ∧ A ∈ cent (E12 : M3 K) ∧ IsRegular A) ↔
      ∃ a b c : K, b ≠ 0 ∧ c ≠ 0 ∧ A = a • 1 + b • E00 + c • E12 := by
  constructor
  · rintro ⟨h0, h1, hreg⟩
    have h0E := cent_E00_entries h0
    have h21 : A 2 1 = 0 := by
      have := congrFun (congrFun h1 1) 1
      simp [E12, rankOne, Matrix.mul_apply, Fin.sum_univ_three, Pi.single_apply] at this
      exact this
    have h1122 : A 1 1 = A 2 2 := by
      have := congrFun (congrFun h1 1) 2
      simp [E12, rankOne, Matrix.mul_apply, Fin.sum_univ_three, Pi.single_apply] at this
      exact this.symm
    have hAeq : A = A 1 1 • 1 + (A 0 0 - A 1 1) • E00 + A 1 2 • E12 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [E00, E12, rankOne, Pi.single_apply, h0E.1, h0E.2.1, h0E.2.2.1, h0E.2.2.2, h21, ← h1122]
    refine ⟨A 1 1, A 0 0 - A 1 1, A 1 2, ?_, ?_, hAeq⟩
    · intro hb
      by_cases hc : A 1 2 = 0
      · apply hreg.1; exact ⟨A 1 1, by rw [hAeq, hb, hc]; simp⟩
      · apply hreg.2; refine ⟨A 1 1, A 1 2 • Pi.single 1 1, Pi.single 2 1, ?_, by simp, ?_⟩
        · intro hvec; exact hc (by simpa using congrFun hvec 1)
        · rw [hAeq, hb]; ext i j; fin_cases i <;> fin_cases j <;> simp [E12, rankOne, Pi.single_apply]
    · intro hc
      by_cases hb : A 0 0 - A 1 1 = 0
      · apply hreg.1; exact ⟨A 1 1, by rw [hAeq, hb, hc]; simp⟩
      · apply hreg.2; refine ⟨A 1 1, (A 0 0 - A 1 1) • Pi.single 0 1, Pi.single 0 1, ?_, by simp, ?_⟩
        · intro hvec; exact hb (by simpa using congrFun hvec 0)
        · rw [hAeq, hc]; ext i j; fin_cases i <;> fin_cases j <;> simp [E00, rankOne, Pi.single_apply]
  · rintro ⟨a, b, c, hb, hc, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · change E00 * _ = _ * E00
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [E00, E12, rankOne, Matrix.mul_apply, Fin.sum_univ_three, Pi.single_apply]
    · change E12 * _ = _ * E12
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [E00, E12, rankOne, Matrix.mul_apply, Fin.sum_univ_three, Pi.single_apply]
    · rintro ⟨s, hs⟩
      have h12 := congrFun (congrFun hs 1) 2
      simp [E00, E12, rankOne, Pi.single_apply] at h12
      exact hc h12
    · rintro ⟨s, u, v, _, _, hs⟩
      have h00 : a + b = s + u 0 * v 0 := by
        simpa [E00, E12, rankOne, Pi.single_apply] using congrFun (congrFun hs 0) 0
      have h11 : a = s + u 1 * v 1 := by
        simpa [E00, E12, rankOne, Pi.single_apply] using congrFun (congrFun hs 1) 1
      have h22 : a = s + u 2 * v 2 := by
        simpa [E00, E12, rankOne, Pi.single_apply] using congrFun (congrFun hs 2) 2
      have h12 : c = u 1 * v 2 := by
        simpa [E00, E12, rankOne, Pi.single_apply] using congrFun (congrFun hs 1) 2
      have h02 : 0 = u 0 * v 2 := by
        simpa [E00, E12, rankOne, Pi.single_apply] using congrFun (congrFun hs 0) 2
      have h10 : 0 = u 1 * v 0 := by
        simpa [E00, E12, rankOne, Pi.single_apply] using congrFun (congrFun hs 1) 0
      have h21 : 0 = u 2 * v 1 := by
        simpa [E00, E12, rankOne, Pi.single_apply] using congrFun (congrFun hs 2) 1
      have hu1 : u 1 ≠ 0 := fun h => hc (by rw [h12, h, zero_mul])
      have hv2 : v 2 ≠ 0 := fun h => hc (by rw [h12, h, mul_zero])
      have hu0 : u 0 = 0 := (mul_eq_zero.mp h02.symm).resolve_right hv2
      have hv0 : v 0 = 0 := (mul_eq_zero.mp h10.symm).resolve_left hu1
      have h00' : a + b = s := by simpa [hu0, hv0] using h00
      -- Also `u 2 * v 1 = 0`, so `u 2 = 0` (then `a = s`, contradicting `b ≠ 0`!) or `v 1 = 0` (then `a = s`, contradicting `b ≠ 0`!)
      rcases mul_eq_zero.mp h21.symm with hu2 | hv1
      · have : a = s := by simpa [hu2] using h22
        exact hb (by linear_combination h00' - this)
      · have : a = s := by simpa [hv1] using h11
        exact hb (by linear_combination h00' - this)

end Basic

/-! ### Section 5: Exact strata counting and double-counting in `ℚ` -/

section Counting

open scoped Classical

variable {K : Type} [Field K] [Fintype K]

private abbrev Q (K : Type) [Fintype K] : ℚ := (Fintype.card K : ℚ)

private lemma Q_ge_two : (2 : ℚ) ≤ Q K := by
  have h : 1 < Fintype.card K := Fintype.one_lt_card_iff.mpr ⟨0, 1, zero_ne_one⟩
  exact_mod_cast h

private lemma Q_ne_zero : Q K ≠ 0 := by linarith [Q_ge_two (K := K)]
private lemma Q_sub_one_ne_zero : Q K - 1 ≠ 0 := by linarith [Q_ge_two (K := K)]

private lemma card_fin3 : (Fintype.card (Fin 3 → K) : ℚ) = (Q K) ^ 3 := by
  simp [Q, Fintype.card_pi, Finset.prod_const]

private lemma card_M3 : (Fintype.card (M3 K) : ℚ) = (Q K) ^ 9 := by
  change (Fintype.card (Fin 3 → Fin 3 → K) : ℚ) = (Q K) ^ 9
  simp [Q, Fintype.card_pi, Finset.prod_const]; ring

private lemma card_M3_prod : (Fintype.card (M3 K × M3 K) : ℚ) = (Q K) ^ 18 := by
  rw [Fintype.card_prod, Nat.cast_mul, card_M3]; ring

private lemma card_filter_submodule {V : Type} [AddCommGroup V] [Module K V] [Fintype V]
    (W : Submodule K V) :
    ((Finset.univ.filter fun x : V => x ∈ W).card : ℚ) = (Q K) ^ Module.finrank K W := by
  rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := K) (V := W), Nat.cast_pow]

private lemma card_ker_dot3 {v : Fin 3 → K} (hv : v ≠ 0) :
    ((Finset.univ.filter fun u : Fin 3 → K => dot3 v u = 0).card : ℚ) = (Q K) ^ 2 := by
  obtain ⟨φ, hφ⟩ := dot3_linear v
  have hker : Module.finrank K (LinearMap.ker φ) = 2 := by
    have ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hv
    have hsurj : LinearMap.range φ = ⊤ := by
      rw [Submodule.eq_top_iff']; intro y
      refine ⟨(y * (v j)⁻¹) • Pi.single j 1, ?_⟩
      rw [map_smul, hφ]; simp [dot3, Pi.single_apply, hj]
    have hrt := LinearMap.finrank_range_add_finrank_ker φ
    rw [hsurj, finrank_top, Module.finrank_self, finrank_fin3] at hrt; omega
  have hset : (Finset.univ.filter fun u : Fin 3 → K => dot3 v u = 0) =
      (Finset.univ.filter fun u : Fin 3 → K => u ∈ LinearMap.ker φ) := by
    ext u; simp [LinearMap.mem_ker, hφ]
  rw [hset, card_filter_submodule, hker]

private lemma card_ker_dot3_left {u : Fin 3 → K} (hu : u ≠ 0) :
    ((Finset.univ.filter fun v : Fin 3 → K => dot3 v u = 0).card : ℚ) = (Q K) ^ 2 := by
  have h : (Finset.univ.filter fun v : Fin 3 → K => dot3 v u = 0) =
      (Finset.univ.filter fun v : Fin 3 → K => dot3 u v = 0) := by
    ext v
    have hsym : dot3 v u = dot3 u v := by
      simp only [dot3]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    simp [hsym]
  rw [h, card_ker_dot3 hu]

private lemma card_nonzero_fin3 :
    ((Finset.univ.filter fun u : Fin 3 → K => u ≠ 0).card : ℚ) = (Q K) ^ 3 - 1 := by
  have h : (Finset.univ.filter fun u : Fin 3 → K => u ≠ 0) = Finset.univ.erase (0 : Fin 3 → K) := by
    ext u; simp
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hpos : 1 ≤ Fintype.card (Fin 3 → K) := Fintype.card_pos
  rw [Nat.cast_sub hpos, card_fin3, Nat.cast_one]

private lemma card_parallel_fin3 {u : Fin 3 → K} (hu : u ≠ 0) :
    ((Finset.univ.filter fun x : Fin 3 → K => Parallel u x).card : ℚ) = Q K - 1 := by
  have hbij : (Finset.univ.filter fun x : Fin 3 → K => Parallel u x).card =
      (Finset.univ.filter fun c : K => c ≠ 0).card := by
    symm
    refine Finset.card_bij (fun c _ => c • u) ?_ ?_ ?_
    · intro c hc; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact ⟨c, hc, rfl⟩
    · intro c₁ _ c₂ _ h; exact smul_left_injective K hu h
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨c, hc, rfl⟩; exact ⟨c, by simp [hc], rfl⟩
  rw [hbij]
  have h : (Finset.univ.filter fun c : K => c ≠ 0) = Finset.univ.erase (0 : K) := by ext c; simp
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hpos : 1 ≤ Fintype.card K := Fintype.card_pos
  rw [Nat.cast_sub hpos, Nat.cast_one]

/-- Fiber counting lemma: if `f : S → T` maps `S` onto `T` with every fiber of size `m`, then `|S| = m * |T|`. -/
private lemma card_eq_mul_of_fiber_card {α β : Type} [Fintype α] [Fintype β]
    (S : Finset α) (T : Finset β) (f : α → β) (m : ℕ)
    (hmaps : ∀ a ∈ S, f a ∈ T)
    (hfiber : ∀ b ∈ T, (S.filter fun a => f a = b).card = m) :
    S.card = T.card * m := by
  have h1 : S.filter (fun a => f a ∈ T) = S := Finset.filter_true_of_mem hmaps
  rw [← h1, ← Finset.sum_card_fiberwise_eq_card_filter (s := S) (t := T) (g := f)]
  have h2 : ∑ b ∈ T, (S.filter fun a => f a = b).card = ∑ _b ∈ T, m :=
    Finset.sum_congr rfl hfiber
  rw [h2, Finset.sum_const, smul_eq_mul]

/-- General rank-1 counting: for any `U, V : Finset (Fin 3 → K)` closed under nonzero scaling and excluding `0`,
    `{rankOne u v | u ∈ U, v ∈ V}` has cardinality `(|U| * |V|) / (q - 1)` in `ℚ`. -/
private lemma card_image_rankOne (U V : Finset (Fin 3 → K))
    (hU0 : ∀ u ∈ U, u ≠ 0) (hV0 : ∀ v ∈ V, v ≠ 0)
    (hUsc : ∀ c : K, c ≠ 0 → ∀ u ∈ U, c • u ∈ U)
    (hVsc : ∀ c : K, c ≠ 0 → ∀ v ∈ V, c • v ∈ V) :
    (((U ×ˢ V).image (fun p => rankOne p.1 p.2)).card : ℚ) * (Q K - 1) =
      (U.card : ℚ) * (V.card : ℚ) := by
  have hfib : (U ×ˢ V).card =
      ((U ×ˢ V).image (fun p => rankOne p.1 p.2)).card * (Fintype.card K - 1) := by
    refine card_eq_mul_of_fiber_card (U ×ˢ V) ((U ×ˢ V).image (fun p => rankOne p.1 p.2))
      (fun p => rankOne p.1 p.2) (Fintype.card K - 1) (fun p hp => Finset.mem_image_of_mem _ hp) ?_
    intro R hR
    rcases Finset.mem_image.mp hR with ⟨⟨u₀, v₀⟩, hp₀, rfl⟩
    have hu₀ : u₀ ∈ U := (Finset.mem_product.mp hp₀).1
    have hv₀ : v₀ ∈ V := (Finset.mem_product.mp hp₀).2
    have hbij : ((U ×ˢ V).filter fun p => rankOne p.1 p.2 = rankOne u₀ v₀).card =
        (Finset.univ.filter fun c : K => c ≠ 0).card := by
      symm
      refine Finset.card_bij (fun c _ => (c • u₀, c⁻¹ • v₀)) ?_ ?_ ?_
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hc ⊢
        refine ⟨⟨hUsc c hc u₀ hu₀, hVsc c⁻¹ (inv_ne_zero hc) v₀ hv₀⟩, ?_⟩
        exact ((rankOne_eq_rankOne_iff (hU0 u₀ hu₀) (hV0 v₀ hv₀)
          (hU0 _ (hUsc c hc u₀ hu₀)) (hV0 _ (hVsc c⁻¹ (inv_ne_zero hc) v₀ hv₀))).mpr
          ⟨c, hc, rfl, rfl⟩).symm
      · intro c₁ _ c₂ _ heq
        exact smul_left_injective K (hU0 u₀ hu₀) (congrArg Prod.fst heq)
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp
        obtain ⟨c, hc, hu_eq, hv_eq⟩ := (rankOne_eq_rankOne_iff (hU0 u₀ hu₀) (hV0 v₀ hv₀)
          (hU0 p.1 hp.1.1) (hV0 p.2 hp.1.2)).mp hp.2.symm
        exact ⟨c, by simp [hc], Prod.ext hu_eq.symm hv_eq.symm⟩
    convert hbij
    have h : (Finset.univ.filter fun c : K => c ≠ 0) = Finset.univ.erase (0 : K) := by ext c; simp
    rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hcast := congrArg (Nat.cast (R := ℚ)) hfib
  rw [Finset.card_product, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub (Fintype.card_pos : 1 ≤ Fintype.card K), Nat.cast_one] at hcast
  exact hcast.symm

/-- Matrix type counts in `M_3(K)`. -/
private lemma card_isScalar :
    ((Finset.univ.filter fun A : M3 K => IsScalar A).card : ℚ) = Q K := by
  have hbij : (Finset.univ.filter fun A : M3 K => IsScalar A).card = Fintype.card K := by
    rw [← Finset.card_univ]; symm
    refine Finset.card_bij (fun c _ => c • (1 : M3 K)) ?_ ?_ ?_
    · intro c _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, rfl⟩
    · intro c₁ _ c₂ _ h
      have h00 := congrFun (congrFun h 0) 0; simpa using h00
    · intro A hA; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
      rcases hA with ⟨c, rfl⟩; exact ⟨c, Finset.mem_univ _, rfl⟩
  rw [hbij]

private lemma card_isDeg2 :
    ((Finset.univ.filter fun A : M3 K => IsDeg2 A).card : ℚ) =
      Q K * ((Q K) ^ 3 - 1) * ((Q K) ^ 2 + Q K + 1) := by
  let U : Finset (Fin 3 → K) := Finset.univ.filter fun u => u ≠ 0
  let Rset : Finset (M3 K) := (U ×ˢ U).image (fun p => rankOne p.1 p.2)
  have hR : (Rset.card : ℚ) * (Q K - 1) = ((Q K) ^ 3 - 1) * ((Q K) ^ 3 - 1) := by
    have h := card_image_rankOne U U (fun u hu => (Finset.mem_filter.mp hu).2)
      (fun v hv => (Finset.mem_filter.mp hv).2)
      (fun c hc u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, smul_ne_zero hc (Finset.mem_filter.mp hu).2⟩)
      (fun c hc v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, smul_ne_zero hc (Finset.mem_filter.mp hv).2⟩)
    rw [card_nonzero_fin3] at h; exact h
  have hbij : (Finset.univ.filter fun A : M3 K => IsDeg2 A).card =
      ((Finset.univ : Finset K) ×ˢ Rset).card := by
    symm
    refine Finset.card_bij (fun p _ => p.1 • (1 : M3 K) + p.2) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_image, U, Rset] at hp
      rcases hp with ⟨⟨u, v⟩, huv, hR⟩
      rw [← hR]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at huv ⊢
      exact ⟨p.1, u, v, huv.1, huv.2, rfl⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_image, Rset] at hp₁ hp₂
      rcases hp₁ with ⟨⟨u₁, v₁⟩, _, hR1⟩
      rcases hp₂ with ⟨⟨u₂, v₂⟩, _, hR2⟩
      rw [← hR1, ← hR2] at heq
      obtain ⟨hc, hReq⟩ := isDeg2_scalar_unique heq
      exact Prod.ext hc (by rw [← hR1, ← hR2, hReq])
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
      rcases hA with ⟨c, u, v, hu, hv, rfl⟩
      refine ⟨(c, rankOne u v), Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩, rfl⟩
  rw [hbij, Finset.card_product, Finset.card_univ, Nat.cast_mul]
  have h1 : (Rset.card : ℚ) = ((Q K) ^ 3 - 1) * ((Q K) ^ 2 + Q K + 1) := by
    apply mul_right_cancel₀ (Q_sub_one_ne_zero (K := K))
    rw [hR]; ring
  rw [h1]; ring

private lemma card_isNilp1 :
    ((Finset.univ.filter fun A : M3 K => IsNilp1 A).card : ℚ) =
      Q K * ((Q K) ^ 3 - 1) * (Q K + 1) := by
  let S : Finset ((Fin 3 → K) × (Fin 3 → K)) :=
    Finset.univ.filter fun p => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ dot3 p.2 p.1 = 0
  let Rset : Finset (M3 K) := S.image (fun p => rankOne p.1 p.2)
  have hS : (S.card : ℚ) = ((Q K) ^ 3 - 1) * ((Q K) ^ 2 - 1) := by
    have hsum : S.card = ∑ v ∈ Finset.univ.filter (fun v : Fin 3 → K => v ≠ 0),
        (Finset.univ.filter fun u : Fin 3 → K => u ≠ 0 ∧ dot3 v u = 0).card := by
      have h1 : S.filter (fun p => p.2 ∈ Finset.univ.filter (fun v : Fin 3 → K => v ≠ 0)) = S :=
        Finset.filter_true_of_mem fun p hp => by simp [(Finset.mem_filter.mp hp).2.2.1]
      rw [← h1, ← Finset.sum_card_fiberwise_eq_card_filter (s := S)
        (t := Finset.univ.filter fun v : Fin 3 → K => v ≠ 0) (g := Prod.snd)]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv0 : v ≠ 0 := (Finset.mem_filter.mp hv).2
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hp ⊢
        exact ⟨hp.1.1, hp.2 ▸ hp.1.2.2⟩
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext h (hp₁.2.trans hp₂.2.symm)
      · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact ⟨(u, v), by simp [S, hu.1, hv0, hu.2], rfl⟩
    rw [hsum, Nat.cast_sum]
    have heach : ∀ v ∈ Finset.univ.filter (fun v : Fin 3 → K => v ≠ 0),
        ((Finset.univ.filter fun u : Fin 3 → K => u ≠ 0 ∧ dot3 v u = 0).card : ℚ) = (Q K) ^ 2 - 1 := by
      intro v hv
      have hv0 : v ≠ 0 := (Finset.mem_filter.mp hv).2
      have hset : (Finset.univ.filter fun u : Fin 3 → K => u ≠ 0 ∧ dot3 v u = 0) =
          (Finset.univ.filter fun u : Fin 3 → K => dot3 v u = 0).erase 0 := by
        ext u; simp [and_comm]
      have h0mem : (0 : Fin 3 → K) ∈ Finset.univ.filter (fun u : Fin 3 → K => dot3 v u = 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [dot3]⟩
      rw [hset, Finset.card_erase_of_mem h0mem,
        Nat.cast_sub (Finset.one_le_card.mpr ⟨0, h0mem⟩), card_ker_dot3 hv0, Nat.cast_one]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul, card_nonzero_fin3]
  have hfib : S.card = Rset.card * (Fintype.card K - 1) := by
    refine card_eq_mul_of_fiber_card S Rset (fun p => rankOne p.1 p.2) (Fintype.card K - 1)
      (fun p hp => Finset.mem_image_of_mem _ hp) ?_
    intro R hR
    rcases Finset.mem_image.mp hR with ⟨⟨u₀, v₀⟩, hp₀, rfl⟩
    have hp₀' := (Finset.mem_filter.mp hp₀).2
    have hbij : (S.filter fun p => rankOne p.1 p.2 = rankOne u₀ v₀).card =
        (Finset.univ.filter fun c : K => c ≠ 0).card := by
      symm
      refine Finset.card_bij (fun c _ => (c • u₀, c⁻¹ • v₀)) ?_ ?_ ?_
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hc ⊢
        have hdot : dot3 (c⁻¹ • v₀) (c • u₀) = 0 := by
          have : dot3 (c⁻¹ • v₀) (c • u₀) = dot3 v₀ u₀ := by
            simp only [dot3, Pi.smul_apply, smul_eq_mul]
            refine Finset.sum_congr rfl fun i _ => by field_simp [hc]
          rw [this, hp₀'.2.2]
        refine ⟨⟨smul_ne_zero hc hp₀'.1, smul_ne_zero (inv_ne_zero hc) hp₀'.2.1, hdot⟩, ?_⟩
        exact ((rankOne_eq_rankOne_iff hp₀'.1 hp₀'.2.1 (smul_ne_zero hc hp₀'.1)
          (smul_ne_zero (inv_ne_zero hc) hp₀'.2.1)).mpr ⟨c, hc, rfl, rfl⟩).symm
      · intro c₁ _ c₂ _ heq; exact smul_left_injective K hp₀'.1 (congrArg Prod.fst heq)
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hp
        obtain ⟨c, hc, hu_eq, hv_eq⟩ := (rankOne_eq_rankOne_iff hp₀'.1 hp₀'.2.1
          hp.1.1 hp.1.2.1).mp hp.2.symm
        exact ⟨c, by simp [hc], Prod.ext hu_eq.symm hv_eq.symm⟩
    convert hbij
    have h : (Finset.univ.filter fun c : K => c ≠ 0) = Finset.univ.erase (0 : K) := by ext c; simp
    rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hR : (Rset.card : ℚ) = ((Q K) ^ 3 - 1) * (Q K + 1) := by
    apply mul_right_cancel₀ (Q_sub_one_ne_zero (K := K))
    have hcast := congrArg (Nat.cast (R := ℚ)) hfib
    rw [Nat.cast_mul, Nat.cast_sub (Fintype.card_pos : 1 ≤ Fintype.card K), Nat.cast_one] at hcast
    rw [← hcast, hS]; ring
  have hbij : (Finset.univ.filter fun A : M3 K => IsNilp1 A).card =
      ((Finset.univ : Finset K) ×ˢ Rset).card := by
    symm
    refine Finset.card_bij (fun p _ => p.1 • (1 : M3 K) + p.2) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_image, S, Rset] at hp
      rcases hp with ⟨⟨u, v⟩, huv, hR⟩
      rw [← hR]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
      exact ⟨p.1, u, v, huv.1, huv.2.1, huv.2.2, rfl⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_image, Rset] at hp₁ hp₂
      rcases hp₁ with ⟨⟨u₁, v₁⟩, _, hR1⟩
      rcases hp₂ with ⟨⟨u₂, v₂⟩, _, hR2⟩
      rw [← hR1, ← hR2] at heq
      obtain ⟨hc, hReq⟩ := isDeg2_scalar_unique heq
      exact Prod.ext hc (by rw [← hR1, ← hR2, hReq])
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
      rcases hA with ⟨c, u, v, hu, hv, hdot, rfl⟩
      exact ⟨(c, rankOne u v), Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_image.mpr ⟨(u, v), by simp [S, hu, hv, hdot], rfl⟩⟩, rfl⟩
  rw [hbij, Finset.card_product, Finset.card_univ, Nat.cast_mul, hR]; ring

private lemma card_isIdem1 :
    ((Finset.univ.filter fun A : M3 K => IsIdem1 A).card : ℚ) =
      (Q K) ^ 3 * ((Q K) ^ 3 - 1) := by
  have hunion : (Finset.univ.filter fun A : M3 K => IsDeg2 A) =
      (Finset.univ.filter fun A : M3 K => IsNilp1 A) ∪
      (Finset.univ.filter fun A : M3 K => IsIdem1 A) := by
    ext A; simp [isDeg2_iff_isNilp1_or_isIdem1]
  have hdisj : Disjoint (Finset.univ.filter fun A : M3 K => IsNilp1 A)
      (Finset.univ.filter fun A : M3 K => IsIdem1 A) := by
    rw [Finset.disjoint_filter]
    intro A _ h1 h2; exact isNilp1_disjoint_isIdem1 ⟨h1, h2⟩
  have hcard := congrArg (fun s : Finset (M3 K) => (s.card : ℚ)) hunion
  rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add, card_isDeg2, card_isNilp1] at hcard
  linear_combination hcard.symm

private lemma card_isRegular :
    ((Finset.univ.filter fun A : M3 K => IsRegular A).card : ℚ) =
      (Q K) ^ 9 - Q K - Q K * ((Q K) ^ 3 - 1) * ((Q K) ^ 2 + Q K + 1) := by
  have hunion : (Finset.univ : Finset (M3 K)) =
      (Finset.univ.filter fun A : M3 K => IsScalar A) ∪
      ((Finset.univ.filter fun A : M3 K => IsDeg2 A) ∪
       (Finset.univ.filter fun A : M3 K => IsRegular A)) := by
    ext A; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]
    by_cases h1 : IsScalar A <;> by_cases h2 : IsDeg2 A <;> simp [IsRegular, h1, h2]
  have hdisj1 : Disjoint (Finset.univ.filter fun A : M3 K => IsScalar A)
      ((Finset.univ.filter fun A : M3 K => IsDeg2 A) ∪
       (Finset.univ.filter fun A : M3 K => IsRegular A)) := by
    rw [Finset.disjoint_union_right]
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_filter]; intro A _ h1 h2; exact isScalar_disjoint_isDeg2 ⟨h1, h2⟩
    · rw [Finset.disjoint_filter]; intro A _ h1 h2; exact h2.1 h1
  have hdisj2 : Disjoint (Finset.univ.filter fun A : M3 K => IsDeg2 A)
      (Finset.univ.filter fun A : M3 K => IsRegular A) := by
    rw [Finset.disjoint_filter]; intro A _ h1 h2; exact h2.2 h1
  have hcard := congrArg (fun s : Finset (M3 K) => (s.card : ℚ)) hunion
  rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
    Nat.cast_add, Nat.cast_add, Finset.card_univ, card_M3, card_isScalar, card_isDeg2] at hcard
  linear_combination hcard.symm

/-- For any `IsDeg2 A`, `#{B | IsDeg2 B ∧ B ∈ polySub A} = q * (q - 1)`. -/
private lemma card_deg2_in_polySub {A : M3 K} (hA : IsDeg2 A) :
    ((Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ B ∈ polySub A).card : ℚ) =
      Q K * (Q K - 1) := by
  have hbij : (Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ B ∈ polySub A).card =
      ((Finset.univ : Finset K) ×ˢ (Finset.univ.filter fun b : K => b ≠ 0)).card := by
    symm
    refine Finset.card_bij (fun p _ => p.1 • (1 : M3 K) + p.2 • A) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hp ⊢
      refine ⟨?_, (mem_polySub_of_isDeg2 hA _).mpr ⟨p.1, p.2, rfl⟩⟩
      rcases hA with ⟨c, u, v, hu, hv, rfl⟩
      refine ⟨p.1 + p.2 * c, p.2 • u, v, smul_ne_zero hp hu, hv, ?_⟩
      ext i j; simp [rankOne]; ring
    · intro p₁ _ p₂ _ heq
      rcases hA with ⟨c, u, v, hu, hv, rfl⟩
      have h1 : (p₁.1 + p₁.2 * c) • (1 : M3 K) + rankOne (p₁.2 • u) v =
          (p₂.1 + p₂.2 * c) • (1 : M3 K) + rankOne (p₂.2 • u) v := by
        calc _ = p₁.1 • 1 + p₁.2 • (c • 1 + rankOne u v) := by
                ext i j; simp [rankOne]; ring
          _ = p₂.1 • 1 + p₂.2 • (c • 1 + rankOne u v) := heq
          _ = _ := by ext i j; simp [rankOne]; ring
      obtain ⟨hsum, hR⟩ := isDeg2_scalar_unique h1
      obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := Function.ne_iff.mp hu
      obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hv
      have hij := congrFun (congrFun hR i) j
      simp only [rankOne, Matrix.of_apply, Pi.smul_apply, smul_eq_mul] at hij
      have hb : p₁.2 = p₂.2 := mul_right_cancel₀ (mul_ne_zero hi hj) (by linear_combination hij)
      have ha : p₁.1 = p₂.1 := by linear_combination hsum - c * hb
      exact Prod.ext ha hb
    · intro B hB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
      obtain ⟨a, b, rfl⟩ := (mem_polySub_of_isDeg2 hA B).mp hB.2
      have hb : b ≠ 0 := by
        rintro rfl; simp only [zero_smul, add_zero] at hB
        exact isScalar_disjoint_isDeg2 ⟨⟨a, rfl⟩, hB.1⟩
      exact ⟨(a, b), by simp [hb], rfl⟩
  rw [hbij, Finset.card_product, Finset.card_univ, Nat.cast_mul]
  have h : (Finset.univ.filter fun b : K => b ≠ 0) = Finset.univ.erase (0 : K) := by ext b; simp
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Nat.cast_sub (Fintype.card_pos : 1 ≤ Fintype.card K), Nat.cast_one]

/-- Exact characterization of `mdim` on two degree-2 matrices `A = c₁•1 + u₁v₁ᵀ`, `B = c₂•1 + u₂v₂ᵀ`. -/
private lemma mdim_deg2_eq_ten_iff {c₁ : K} {u₁ v₁ : Fin 3 → K} (hu₁ : u₁ ≠ 0) (hv₁ : v₁ ≠ 0)
    {B : M3 K} (hB : IsDeg2 B) :
    mdim (c₁ • 1 + rankOne u₁ v₁) B = 10 ↔ B ∈ polySub (c₁ • 1 + rankOne u₁ v₁) := by
  rcases hB with ⟨c₂, u₂, v₂, hu₂, hv₂, rfl⟩
  have hshift : mdim (c₁ • 1 + rankOne u₁ v₁) (c₂ • 1 + rankOne u₂ v₂) =
      mdim (rankOne u₁ v₁) (rankOne u₂ v₂) := by
    rw [add_comm (c₁ • 1), mdim_add_scalar_left, add_comm (c₂ • 1), mdim_add_scalar_right]
  rw [hshift, mem_polySub_of_isDeg2 ⟨c₁, u₁, v₁, hu₁, hv₁, rfl⟩]
  constructor
  · intro h10
    by_cases hpu : Parallel u₁ u₂
    · by_cases hpv : Parallel v₁ v₂
      · rcases hpu with ⟨a, ha, rfl⟩
        rcases hpv with ⟨b, hb, rfl⟩
        refine ⟨c₂ - a * b * c₁, a * b, ?_⟩
        ext i j; simp [rankOne]; ring
      · rcases hpu with ⟨a, ha, rfl⟩
        have hB' : rankOne (a • u₁) v₂ = a • rankOne u₁ v₂ := by ext i j; simp [rankOne]; ring
        rw [hB', mdim_symm, mdim_smul_left ha, mdim_symm,
          mdim_rankOne_parallel_u hu₁ hv₁ hv₂ hpv] at h10
        omega
    · by_cases hpv : Parallel v₁ v₂
      · rcases hpv with ⟨b, hb, rfl⟩
        have hB' : rankOne u₂ (b • v₁) = b • rankOne u₂ v₁ := by ext i j; simp [rankOne]; ring
        rw [hB', mdim_symm, mdim_smul_left hb, mdim_symm,
          mdim_rankOne_parallel_v hu₁ hu₂ hv₁ hpu] at h10
        omega
      · rw [mdim_rankOne_nonparallel hu₁ hv₁ hu₂ hv₂ hpu hpv] at h10
        split_ifs at h10 <;> omega
  · rintro ⟨a, b, heq⟩
    have h1 : c₂ • (1 : M3 K) + rankOne u₂ v₂ = (a + b * c₁) • (1 : M3 K) + rankOne (b • u₁) v₁ := by
      rw [heq]; ext i j; simp [rankOne]; ring
    have hR := (isDeg2_scalar_unique h1).2
    have hb : b ≠ 0 := by
      rintro rfl
      have h0 : rankOne u₂ v₂ = 0 := by
        ext i j; have := congrFun (congrFun hR i) j; simpa [rankOne] using this
      obtain ⟨i, hi⟩ : ∃ i, u₂ i ≠ 0 := Function.ne_iff.mp hu₂
      obtain ⟨j, hj⟩ : ∃ j, v₂ j ≠ 0 := Function.ne_iff.mp hv₂
      exact mul_ne_zero hi hj (congrFun (congrFun h0 i) j)
    rw [hR]
    exact mdim_rankOne_parallel_both hu₁ hv₁ ⟨b, hb, rfl⟩ ⟨1, one_ne_zero, by simp⟩

private lemma card_deg2_mdim8 {A : M3 K} (hA : IsDeg2 A) :
    ((Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ mdim A B = 8).card : ℚ) =
      2 * (Q K) ^ 2 * ((Q K) ^ 2 - 1) := by
  rcases hA with ⟨c₁, u₁, v₁, hu₁, hv₁, rfl⟩
  let S1 : Finset (M3 K) :=
    ((Finset.univ : Finset K) ×ˢ (Finset.univ.filter fun v₂ : Fin 3 → K => v₂ ≠ 0 ∧ ¬ Parallel v₁ v₂)).image
      (fun p => p.1 • (1 : M3 K) + rankOne u₁ p.2)
  let S2 : Finset (M3 K) :=
    ((Finset.univ : Finset K) ×ˢ (Finset.univ.filter fun u₂ : Fin 3 → K => u₂ ≠ 0 ∧ ¬ Parallel u₁ u₂)).image
      (fun p => p.1 • (1 : M3 K) + rankOne p.2 v₁)
  have hS1_eq : (Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ mdim (c₁ • 1 + rankOne u₁ v₁) B = 8) =
      S1 ∪ S2 := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
      Finset.mem_product, S1, S2]
    constructor
    · rintro ⟨⟨c₂, u₂, v₂, hu₂, hv₂, rfl⟩, h8⟩
      rw [add_comm (c₁ • 1), mdim_add_scalar_left, add_comm (c₂ • 1), mdim_add_scalar_right] at h8
      by_cases hpu : Parallel u₁ u₂
      · by_cases hpv : Parallel v₁ v₂
        · rw [mdim_rankOne_parallel_both hu₁ hv₁ hpu hpv] at h8; omega
        · left
          rcases hpu with ⟨a, ha, rfl⟩
          refine ⟨(c₂, a • v₂), ⟨smul_ne_zero ha hv₂, fun ⟨t, ht, htv⟩ => hpv ⟨a⁻¹ * t,
            mul_ne_zero (inv_ne_zero ha) ht, by
              dsimp only at htv
              calc v₂ = a⁻¹ • (a • v₂) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
                _ = a⁻¹ • (t • v₁) := by rw [htv]
                _ = (a⁻¹ * t) • v₁ := by rw [smul_smul]⟩⟩, ?_⟩
          ext i j; simp [rankOne]; ring
      · by_cases hpv : Parallel v₁ v₂
        · right
          rcases hpv with ⟨b, hb, rfl⟩
          refine ⟨(c₂, b • u₂), ⟨smul_ne_zero hb hu₂, fun ⟨t, ht, htu⟩ => hpu ⟨b⁻¹ * t,
            mul_ne_zero (inv_ne_zero hb) ht, by
              dsimp only at htu
              calc u₂ = b⁻¹ • (b • u₂) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
                _ = b⁻¹ • (t • u₁) := by rw [htu]
                _ = (b⁻¹ * t) • u₁ := by rw [smul_smul]⟩⟩, ?_⟩
          ext i j; simp [rankOne]; ring
        · rw [mdim_rankOne_nonparallel hu₁ hv₁ hu₂ hv₂ hpu hpv] at h8
          split_ifs at h8 <;> omega
    · rintro (⟨⟨c₂, v₂⟩, ⟨hv₂, hnpv⟩, rfl⟩ | ⟨⟨c₂, u₂⟩, ⟨hu₂, hnpu⟩, rfl⟩)
      · refine ⟨⟨c₂, u₁, v₂, hu₁, hv₂, rfl⟩, ?_⟩
        rw [add_comm (c₁ • 1), mdim_add_scalar_left, add_comm (c₂ • 1), mdim_add_scalar_right]
        exact mdim_rankOne_parallel_u hu₁ hv₁ hv₂ hnpv
      · refine ⟨⟨c₂, u₂, v₁, hu₂, hv₁, rfl⟩, ?_⟩
        rw [add_comm (c₁ • 1), mdim_add_scalar_left, add_comm (c₂ • 1), mdim_add_scalar_right]
        exact mdim_rankOne_parallel_v hu₁ hu₂ hv₁ hnpu
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro B h1 h2
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_filter, S1, S2] at h1 h2
    rcases h1 with ⟨⟨c₂, v₂⟩, ⟨hv₂, hnpv⟩, rfl⟩
    rcases h2 with ⟨⟨c₃, u₂⟩, ⟨hu₂, hnpu⟩, heq⟩
    have hR := (isDeg2_scalar_unique heq).2
    obtain ⟨t, ht, hu_eq, _⟩ := (rankOne_eq_rankOne_iff hu₂ hv₁ hu₁ hv₂).mp hR
    exact hnpu ⟨t⁻¹, inv_ne_zero ht, by rw [hu_eq, smul_smul, inv_mul_cancel₀ ht, one_smul]⟩
  have hS1_card : (S1.card : ℚ) = (Q K) ^ 2 * ((Q K) ^ 2 - 1) := by
    have hinj : Set.InjOn (fun p : K × (Fin 3 → K) => p.1 • (1 : M3 K) + rankOne u₁ p.2)
        ↑((Finset.univ : Finset K) ×ˢ (Finset.univ.filter fun v₂ : Fin 3 → K => v₂ ≠ 0 ∧ ¬ Parallel v₁ v₂)) := by
      intro p₁ _ p₂ _ heq
      obtain ⟨hc, hR⟩ := isDeg2_scalar_unique heq
      obtain ⟨i, hi⟩ : ∃ i, u₁ i ≠ 0 := Function.ne_iff.mp hu₁
      have hv : p₁.2 = p₂.2 := by
        ext j; exact mul_left_cancel₀ hi (congrFun (congrFun hR i) j)
      exact Prod.ext hc hv
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_univ, Nat.cast_mul]
    have hcomp : (Finset.univ.filter fun v₂ : Fin 3 → K => v₂ ≠ 0) =
        (Finset.univ.filter fun v₂ : Fin 3 → K => v₂ ≠ 0 ∧ ¬ Parallel v₁ v₂) ∪
        (Finset.univ.filter fun v₂ : Fin 3 → K => Parallel v₁ v₂) := by
      ext v₂; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro h; by_cases hp : Parallel v₁ v₂ <;> tauto
      · rintro (h | ⟨c, hc, rfl⟩); exact h.1; exact smul_ne_zero hc hv₁
    have hcd : Disjoint (Finset.univ.filter fun v₂ : Fin 3 → K => v₂ ≠ 0 ∧ ¬ Parallel v₁ v₂)
        (Finset.univ.filter fun v₂ : Fin 3 → K => Parallel v₁ v₂) := by
      rw [Finset.disjoint_filter]; intro v₂ _ h1 h2; exact h1.2 h2
    have hcard := congrArg (fun s : Finset (Fin 3 → K) => (s.card : ℚ)) hcomp
    rw [Finset.card_union_of_disjoint hcd, Nat.cast_add, card_nonzero_fin3, card_parallel_fin3 hv₁] at hcard
    have hsub : ((Finset.univ.filter fun v₂ : Fin 3 → K => v₂ ≠ 0 ∧ ¬ Parallel v₁ v₂).card : ℚ) =
        (Q K) ^ 3 - Q K := by linear_combination hcard.symm
    rw [hsub]; ring
  have hS2_card : (S2.card : ℚ) = (Q K) ^ 2 * ((Q K) ^ 2 - 1) := by
    have hinj : Set.InjOn (fun p : K × (Fin 3 → K) => p.1 • (1 : M3 K) + rankOne p.2 v₁)
        ↑((Finset.univ : Finset K) ×ˢ (Finset.univ.filter fun u₂ : Fin 3 → K => u₂ ≠ 0 ∧ ¬ Parallel u₁ u₂)) := by
      intro p₁ _ p₂ _ heq
      obtain ⟨hc, hR⟩ := isDeg2_scalar_unique heq
      obtain ⟨j, hj⟩ : ∃ j, v₁ j ≠ 0 := Function.ne_iff.mp hv₁
      have hu : p₁.2 = p₂.2 := by
        ext i; exact mul_right_cancel₀ hj (congrFun (congrFun hR i) j)
      exact Prod.ext hc hu
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_univ, Nat.cast_mul]
    have hcomp : (Finset.univ.filter fun u₂ : Fin 3 → K => u₂ ≠ 0) =
        (Finset.univ.filter fun u₂ : Fin 3 → K => u₂ ≠ 0 ∧ ¬ Parallel u₁ u₂) ∪
        (Finset.univ.filter fun u₂ : Fin 3 → K => Parallel u₁ u₂) := by
      ext u₂; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro h; by_cases hp : Parallel u₁ u₂ <;> tauto
      · rintro (h | ⟨c, hc, rfl⟩); exact h.1; exact smul_ne_zero hc hu₁
    have hcd : Disjoint (Finset.univ.filter fun u₂ : Fin 3 → K => u₂ ≠ 0 ∧ ¬ Parallel u₁ u₂)
        (Finset.univ.filter fun u₂ : Fin 3 → K => Parallel u₁ u₂) := by
      rw [Finset.disjoint_filter]; intro u₂ _ h1 h2; exact h1.2 h2
    have hcard := congrArg (fun s : Finset (Fin 3 → K) => (s.card : ℚ)) hcomp
    rw [Finset.card_union_of_disjoint hcd, Nat.cast_add, card_nonzero_fin3, card_parallel_fin3 hu₁] at hcard
    have hsub : ((Finset.univ.filter fun u₂ : Fin 3 → K => u₂ ≠ 0 ∧ ¬ Parallel u₁ u₂).card : ℚ) =
        (Q K) ^ 3 - Q K := by linear_combination hcard.symm
    rw [hsub]; ring
  rw [hS1_eq, Finset.card_union_of_disjoint hdisj, Nat.cast_add, hS1_card, hS2_card]; ring

/-- Helper: count of `B` with `IsDeg2 B` and `mdim A B = 6` for `IsNilp1 A` or `IsIdem1 A`. -/
private lemma card_deg2_mdim6_aux {c₁ : K} {u₁ v₁ : Fin 3 → K} (hu₁ : u₁ ≠ 0) (hv₁ : v₁ ≠ 0) :
    ((Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ mdim (c₁ • 1 + rankOne u₁ v₁) B = 6).card : ℚ) =
      if dot3 v₁ u₁ = 0 then (Q K) ^ 3 * (Q K - 1) else Q K * (Q K + 1) * ((Q K) ^ 2 - 1) := by
  let U : Finset (Fin 3 → K) := Finset.univ.filter fun u₂ => u₂ ≠ 0 ∧ ¬ Parallel u₁ u₂ ∧ dot3 v₁ u₂ = 0
  let V : Finset (Fin 3 → K) := Finset.univ.filter fun v₂ => v₂ ≠ 0 ∧ ¬ Parallel v₁ v₂ ∧ dot3 v₂ u₁ = 0
  let Rset : Finset (M3 K) := (U ×ˢ V).image (fun p => rankOne p.1 p.2)
  have hUsc : ∀ c : K, c ≠ 0 → ∀ u ∈ U, c • u ∈ U := by
    intro c hc u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, U] at hu ⊢
    refine ⟨smul_ne_zero hc hu.1, fun ⟨t, ht, htu⟩ => hu.2.1 ⟨c⁻¹ * t, mul_ne_zero (inv_ne_zero hc) ht, ?_⟩, ?_⟩
    · calc u = c⁻¹ • (c • u) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
        _ = c⁻¹ • (t • u₁) := by rw [htu]
        _ = (c⁻¹ * t) • u₁ := by rw [smul_smul]
    · have : dot3 v₁ (c • u) = c * dot3 v₁ u := by
        simp only [dot3, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, hu.2.2, mul_zero]
  have hVsc : ∀ c : K, c ≠ 0 → ∀ v ∈ V, c • v ∈ V := by
    intro c hc v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, V] at hv ⊢
    refine ⟨smul_ne_zero hc hv.1, fun ⟨t, ht, htv⟩ => hv.2.1 ⟨c⁻¹ * t, mul_ne_zero (inv_ne_zero hc) ht, ?_⟩, ?_⟩
    · calc v = c⁻¹ • (c • v) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
        _ = c⁻¹ • (t • v₁) := by rw [htv]
        _ = (c⁻¹ * t) • v₁ := by rw [smul_smul]
    · have : dot3 (c • v) u₁ = c * dot3 v u₁ := by
        simp only [dot3, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, hv.2.2, mul_zero]
  have hR := card_image_rankOne U V (fun u hu => (Finset.mem_filter.mp hu).2.1)
    (fun v hv => (Finset.mem_filter.mp hv).2.1) hUsc hVsc
  have hbij : (Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ mdim (c₁ • 1 + rankOne u₁ v₁) B = 6).card =
      ((Finset.univ : Finset K) ×ˢ Rset).card := by
    symm
    refine Finset.card_bij (fun p _ => p.1 • (1 : M3 K) + p.2) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_image, Rset] at hp
      rcases hp with ⟨⟨u₂, v₂⟩, huv, hR⟩
      rw [← hR]
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, U, V] at huv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨p.1, u₂, v₂, huv.1.1, huv.2.1, rfl⟩, ?_⟩
      rw [add_comm (c₁ • 1), mdim_add_scalar_left, add_comm (p.1 • 1), mdim_add_scalar_right,
        mdim_rankOne_nonparallel hu₁ hv₁ huv.1.1 huv.2.1 huv.1.2.1 huv.2.2.1]
      simp [huv.1.2.2, huv.2.2.2]
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_image, Rset] at hp₁ hp₂
      rcases hp₁ with ⟨⟨u₂, v₂⟩, _, hR1⟩
      rcases hp₂ with ⟨⟨u₃, v₃⟩, _, hR2⟩
      rw [← hR1, ← hR2] at heq
      obtain ⟨hc, hReq⟩ := isDeg2_scalar_unique heq
      exact Prod.ext hc (by rw [← hR1, ← hR2, hReq])
    · intro B hB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
      rcases hB with ⟨⟨c₂, u₂, v₂, hu₂, hv₂, rfl⟩, h6⟩
      rw [add_comm (c₁ • 1), mdim_add_scalar_left, add_comm (c₂ • 1), mdim_add_scalar_right] at h6
      have hpu : ¬ Parallel u₁ u₂ := by
        intro hpu
        by_cases hpv : Parallel v₁ v₂
        · rw [mdim_rankOne_parallel_both hu₁ hv₁ hpu hpv] at h6; omega
        · rcases hpu with ⟨a, ha, rfl⟩
          have hB' : rankOne (a • u₁) v₂ = a • rankOne u₁ v₂ := by ext i j; simp [rankOne]; ring
          rw [hB', mdim_symm, mdim_smul_left ha, mdim_symm,
            mdim_rankOne_parallel_u hu₁ hv₁ hv₂ hpv] at h6; omega
      have hpv : ¬ Parallel v₁ v₂ := by
        intro hpv
        rcases hpv with ⟨b, hb, rfl⟩
        have hB' : rankOne u₂ (b • v₁) = b • rankOne u₂ v₁ := by ext i j; simp [rankOne]; ring
        rw [hB', mdim_symm, mdim_smul_left hb, mdim_symm,
          mdim_rankOne_parallel_v hu₁ hu₂ hv₁ hpu] at h6; omega
      rw [mdim_rankOne_nonparallel hu₁ hv₁ hu₂ hv₂ hpu hpv] at h6
      have hdots : dot3 v₁ u₂ = 0 ∧ dot3 v₂ u₁ = 0 := by split_ifs at h6 with hd; exact hd; omega
      exact ⟨(c₂, rankOne u₂ v₂), Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_image.mpr ⟨(u₂, v₂), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₂, hpu, hdots.1⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₂, hpv, hdots.2⟩⟩, rfl⟩⟩, rfl⟩
  rw [hbij, Finset.card_product, Finset.card_univ, Nat.cast_mul]
  split_ifs with hdot
  · -- `dot3 v₁ u₁ = 0`: `|U| = q^2 - q`, `|V| = q^2 - q`
    have hU : (U.card : ℚ) = (Q K) ^ 2 - Q K := by
      have hpart : (Finset.univ.filter fun u₂ : Fin 3 → K => dot3 v₁ u₂ = 0) =
          U ∪ (Finset.univ.filter fun u₂ : Fin 3 → K => Parallel u₁ u₂) ∪ {0} := by
        ext u₂; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_singleton, U]
        constructor
        · intro h; by_cases h0 : u₂ = 0; · right; exact h0
          by_cases hp : Parallel u₁ u₂; · left; right; exact hp
          · left; left; exact ⟨h0, hp, h⟩
        · rintro ((⟨_, _, h⟩ | ⟨c, _, rfl⟩) | rfl)
          · exact h
          · have : dot3 v₁ (c • u₁) = c * dot3 v₁ u₁ := by
              simp only [dot3, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
            rw [this, hdot, mul_zero]
          · simp [dot3]
      have hd1 : Disjoint U (Finset.univ.filter fun u₂ : Fin 3 → K => Parallel u₁ u₂) := by
        rw [Finset.disjoint_filter]; intro u₂ _ h1 h2; exact h1.2.1 h2
      have hd2 : Disjoint (U ∪ Finset.univ.filter fun u₂ : Fin 3 → K => Parallel u₁ u₂) {0} := by
        rw [Finset.disjoint_singleton_right, Finset.mem_union, not_or]
        exact ⟨by simp [U], by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rintro ⟨c, hc, h0⟩; exact smul_ne_zero hc hu₁ h0.symm⟩
      have hcard := congrArg (fun s : Finset (Fin 3 → K) => (s.card : ℚ)) hpart
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, Finset.card_singleton,
        Nat.cast_add, Nat.cast_add, Nat.cast_one, card_ker_dot3 hv₁, card_parallel_fin3 hu₁] at hcard
      linear_combination hcard.symm
    have hV : (V.card : ℚ) = (Q K) ^ 2 - Q K := by
      have hpart : (Finset.univ.filter fun v₂ : Fin 3 → K => dot3 v₂ u₁ = 0) =
          V ∪ (Finset.univ.filter fun v₂ : Fin 3 → K => Parallel v₁ v₂) ∪ {0} := by
        ext v₂; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_singleton, V]
        constructor
        · intro h; by_cases h0 : v₂ = 0; · right; exact h0
          by_cases hp : Parallel v₁ v₂; · left; right; exact hp
          · left; left; exact ⟨h0, hp, h⟩
        · rintro ((⟨_, _, h⟩ | ⟨c, _, rfl⟩) | rfl)
          · exact h
          · have : dot3 (c • v₁) u₁ = c * dot3 v₁ u₁ := by
              simp only [dot3, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
            rw [this, hdot, mul_zero]
          · simp [dot3]
      have hd1 : Disjoint V (Finset.univ.filter fun v₂ : Fin 3 → K => Parallel v₁ v₂) := by
        rw [Finset.disjoint_filter]; intro v₂ _ h1 h2; exact h1.2.1 h2
      have hd2 : Disjoint (V ∪ Finset.univ.filter fun v₂ : Fin 3 → K => Parallel v₁ v₂) {0} := by
        rw [Finset.disjoint_singleton_right, Finset.mem_union, not_or]
        exact ⟨by simp [V], by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rintro ⟨c, hc, h0⟩; exact smul_ne_zero hc hv₁ h0.symm⟩
      have hcard := congrArg (fun s : Finset (Fin 3 → K) => (s.card : ℚ)) hpart
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, Finset.card_singleton,
        Nat.cast_add, Nat.cast_add, Nat.cast_one, card_ker_dot3_left hu₁, card_parallel_fin3 hv₁] at hcard
      linear_combination hcard.symm
    have hR' : (Rset.card : ℚ) = (Q K) ^ 2 * (Q K - 1) := by
      apply mul_right_cancel₀ (Q_sub_one_ne_zero (K := K))
      rw [hR, hU, hV]; ring
    rw [hR']; ring
  · -- `dot3 v₁ u₁ ≠ 0`: `|U| = q^2 - 1`, `|V| = q^2 - 1`
    have hU : (U.card : ℚ) = (Q K) ^ 2 - 1 := by
      have heq : U = (Finset.univ.filter fun u₂ : Fin 3 → K => dot3 v₁ u₂ = 0).erase 0 := by
        ext u₂; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, U]
        constructor
        · rintro ⟨h0, _, hd⟩; exact ⟨h0, hd⟩
        · rintro ⟨h0, hd⟩; refine ⟨h0, ?_, hd⟩
          rintro ⟨c, hc, rfl⟩
          have : dot3 v₁ (c • u₁) = c * dot3 v₁ u₁ := by
            simp only [dot3, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [this] at hd; exact mul_ne_zero hc hdot hd
      have h0mem : (0 : Fin 3 → K) ∈ Finset.univ.filter (fun u₂ : Fin 3 → K => dot3 v₁ u₂ = 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [dot3]⟩
      rw [heq, Finset.card_erase_of_mem h0mem,
        Nat.cast_sub (Finset.one_le_card.mpr ⟨0, h0mem⟩), card_ker_dot3 hv₁, Nat.cast_one]
    have hV : (V.card : ℚ) = (Q K) ^ 2 - 1 := by
      have heq : V = (Finset.univ.filter fun v₂ : Fin 3 → K => dot3 v₂ u₁ = 0).erase 0 := by
        ext v₂; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, V]
        constructor
        · rintro ⟨h0, _, hd⟩; exact ⟨h0, hd⟩
        · rintro ⟨h0, hd⟩; refine ⟨h0, ?_, hd⟩
          rintro ⟨c, hc, rfl⟩
          have : dot3 (c • v₁) u₁ = c * dot3 v₁ u₁ := by
            simp only [dot3, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [this] at hd; exact mul_ne_zero hc hdot hd
      have h0mem : (0 : Fin 3 → K) ∈ Finset.univ.filter (fun v₂ : Fin 3 → K => dot3 v₂ u₁ = 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [dot3]⟩
      rw [heq, Finset.card_erase_of_mem h0mem,
        Nat.cast_sub (Finset.one_le_card.mpr ⟨0, h0mem⟩), card_ker_dot3_left hu₁, Nat.cast_one]
    have hR' : (Rset.card : ℚ) = (Q K + 1) * ((Q K) ^ 2 - 1) := by
      apply mul_right_cancel₀ (Q_sub_one_ne_zero (K := K))
      rw [hR, hU, hV]; ring
    rw [hR']; ring

/-- Exact counts of `deg2` and `reg` matrices in `cent A` for `IsNilp1 A` and `IsIdem1 A`. -/
private lemma card_deg2_in_cent_E02 :
    ((Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ B ∈ cent (E02 : M3 K)).card : ℚ) =
      Q K * (Q K - 1) * (Q K + 1) ^ 2 := by
  -- Every `B = c•1 + rankOne u v ∈ cent E02` satisfies `u 2 = 0 ∧ v 0 = 0`!
  let U : Finset (Fin 3 → K) := Finset.univ.filter fun u => u ≠ 0 ∧ u 2 = 0
  let V : Finset (Fin 3 → K) := Finset.univ.filter fun v => v ≠ 0 ∧ v 0 = 0
  let Rset : Finset (M3 K) := (U ×ˢ V).image (fun p => rankOne p.1 p.2)
  have hUcard : (U.card : ℚ) = (Q K) ^ 2 - 1 := by
    have h1 : (Finset.univ.filter fun u : Fin 3 → K => u 2 = 0) =
        (Finset.univ.filter fun u : Fin 3 → K => dot3 (Pi.single 2 1) u = 0) := by
      ext u; simp [dot3, Pi.single_apply]
    have h2 : U = (Finset.univ.filter fun u : Fin 3 → K => u 2 = 0).erase 0 := by
      ext u; simp [U]
    have h0mem : (0 : Fin 3 → K) ∈ Finset.univ.filter (fun u : Fin 3 → K => u 2 = 0) := by simp
    rw [h2, Finset.card_erase_of_mem h0mem, Nat.cast_sub (Finset.one_le_card.mpr ⟨0, h0mem⟩),
      h1, card_ker_dot3 (by simp : (Pi.single 2 (1 : K) : Fin 3 → K) ≠ 0), Nat.cast_one]
  have hVcard : (V.card : ℚ) = (Q K) ^ 2 - 1 := by
    have h1 : (Finset.univ.filter fun v : Fin 3 → K => v 0 = 0) =
        (Finset.univ.filter fun v : Fin 3 → K => dot3 (Pi.single 0 1) v = 0) := by
      ext v; simp [dot3, Pi.single_apply]
    have h2 : V = (Finset.univ.filter fun v : Fin 3 → K => v 0 = 0).erase 0 := by
      ext v; simp [V]
    have h0mem : (0 : Fin 3 → K) ∈ Finset.univ.filter (fun v : Fin 3 → K => v 0 = 0) := by simp
    rw [h2, Finset.card_erase_of_mem h0mem, Nat.cast_sub (Finset.one_le_card.mpr ⟨0, h0mem⟩),
      h1, card_ker_dot3 (by simp : (Pi.single 0 (1 : K) : Fin 3 → K) ≠ 0), Nat.cast_one]
  have hR := card_image_rankOne U V (fun u hu => (Finset.mem_filter.mp hu).2.1)
    (fun v hv => (Finset.mem_filter.mp hv).2.1)
    (fun c hc u hu => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, U] at hu ⊢; exact ⟨smul_ne_zero hc hu.1, by simp [hu.2]⟩)
    (fun c hc v hv => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, V] at hv ⊢; exact ⟨smul_ne_zero hc hv.1, by simp [hv.2]⟩)
  have hR' : (Rset.card : ℚ) = (Q K - 1) * (Q K + 1) ^ 2 := by
    apply mul_right_cancel₀ (Q_sub_one_ne_zero (K := K))
    rw [hR, hUcard, hVcard]; ring
  have hbij : (Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ B ∈ cent (E02 : M3 K)).card =
      ((Finset.univ : Finset K) ×ˢ Rset).card := by
    symm
    refine Finset.card_bij (fun p _ => p.1 • (1 : M3 K) + p.2) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_image, Rset] at hp
      rcases hp with ⟨⟨u, v⟩, huv, hR⟩
      rw [← hR]
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, U, V] at huv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨p.1, u, v, huv.1.1, huv.2.1, rfl⟩, ?_⟩
      change E02 * (p.1 • 1 + rankOne u v) = (p.1 • 1 + rankOne u v) * E02
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [E02, rankOne, Matrix.mul_apply, Fin.sum_univ_three, Pi.single_apply, huv.1.2, huv.2.2]
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_image, Rset] at hp₁ hp₂
      rcases hp₁ with ⟨⟨u₁, v₁⟩, _, hR1⟩
      rcases hp₂ with ⟨⟨u₂, v₂⟩, _, hR2⟩
      rw [← hR1, ← hR2] at heq
      obtain ⟨hc, hReq⟩ := isDeg2_scalar_unique heq
      exact Prod.ext hc (by rw [← hR1, ← hR2, hReq])
    · intro B hB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
      rcases hB with ⟨⟨c, u, v, hu, hv, rfl⟩, hcent⟩
      have hRc : rankOne u v ∈ cent (E02 : M3 K) := by
        change E02 * rankOne u v = rankOne u v * E02
        have h := hcent; change E02 * (c • 1 + rankOne u v) = (c • 1 + rankOne u v) * E02 at h
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, add_right_inj] at h
        exact h
      have hE := cent_E02_entries hRc
      have hv0 : v 0 = 0 := by
        by_contra hv0
        have hu1 : u 1 = 0 := (mul_eq_zero.mp hE.1).resolve_right hv0
        have hu2 : u 2 = 0 := (mul_eq_zero.mp hE.2.1).resolve_right hv0
        have h0022 : u 0 * v 0 = u 2 * v 2 := hE.2.2.2
        rw [hu2, zero_mul] at h0022
        have hu0 : u 0 = 0 := (mul_eq_zero.mp h0022).resolve_right hv0
        exact hu (by ext i; fin_cases i <;> assumption)
      have hu2 : u 2 = 0 := by
        by_contra hu2
        have hv1 : v 1 = 0 := (mul_eq_zero.mp hE.2.2.1).resolve_left hu2
        have h0022 : u 0 * v 0 = u 2 * v 2 := hE.2.2.2
        rw [hv0, mul_zero] at h0022
        have hv2 : v 2 = 0 := (mul_eq_zero.mp h0022.symm).resolve_left hu2
        exact hv (by ext i; fin_cases i <;> assumption)
      exact ⟨(c, rankOne u v), Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hu2⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hv0⟩⟩, rfl⟩⟩, rfl⟩
  rw [hbij, Finset.card_product, Finset.card_univ, Nat.cast_mul, hR']; ring

private lemma card_deg2_in_cent_E00_not_poly :
    ((Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ B ∈ cent (E00 : M3 K) ∧ B ∉ polySub (E00 : M3 K)).card : ℚ) =
      Q K * (Q K + 1) * ((Q K) ^ 2 - 1) := by
  let U : Finset (Fin 3 → K) := Finset.univ.filter fun u => u ≠ 0 ∧ u 0 = 0
  let Rset : Finset (M3 K) := (U ×ˢ U).image (fun p => rankOne p.1 p.2)
  have hUcard : (U.card : ℚ) = (Q K) ^ 2 - 1 := by
    have h1 : (Finset.univ.filter fun u : Fin 3 → K => u 0 = 0) =
        (Finset.univ.filter fun u : Fin 3 → K => dot3 (Pi.single 0 1) u = 0) := by
      ext u; simp [dot3, Pi.single_apply]
    have h2 : U = (Finset.univ.filter fun u : Fin 3 → K => u 0 = 0).erase 0 := by ext u; simp [U]
    have h0mem : (0 : Fin 3 → K) ∈ Finset.univ.filter (fun u : Fin 3 → K => u 0 = 0) := by simp
    rw [h2, Finset.card_erase_of_mem h0mem, Nat.cast_sub (Finset.one_le_card.mpr ⟨0, h0mem⟩),
      h1, card_ker_dot3 (by simp : (Pi.single 0 (1 : K) : Fin 3 → K) ≠ 0), Nat.cast_one]
  have hR := card_image_rankOne U U (fun u hu => (Finset.mem_filter.mp hu).2.1)
    (fun v hv => (Finset.mem_filter.mp hv).2.1)
    (fun c hc u hu => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, U] at hu ⊢; exact ⟨smul_ne_zero hc hu.1, by simp [hu.2]⟩)
    (fun c hc v hv => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, U] at hv ⊢; exact ⟨smul_ne_zero hc hv.1, by simp [hv.2]⟩)
  have hR' : (Rset.card : ℚ) = (Q K + 1) * ((Q K) ^ 2 - 1) := by
    apply mul_right_cancel₀ (Q_sub_one_ne_zero (K := K))
    rw [hR, hUcard]; ring
  have hbij : (Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ B ∈ cent (E00 : M3 K) ∧ B ∉ polySub (E00 : M3 K)).card =
      ((Finset.univ : Finset K) ×ˢ Rset).card := by
    symm
    refine Finset.card_bij (fun p _ => p.1 • (1 : M3 K) + p.2) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_image, Rset] at hp
      rcases hp with ⟨⟨u, v⟩, huv, hR⟩
      rw [← hR]
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, U] at huv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨p.1, u, v, huv.1.1, huv.2.1, rfl⟩, ?_, ?_⟩
      · change E00 * (p.1 • 1 + rankOne u v) = (p.1 • 1 + rankOne u v) * E00
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [E00, rankOne, Matrix.mul_apply, Fin.sum_univ_three, Pi.single_apply, huv.1.2, huv.2.2]
      · intro hpoly
        obtain ⟨a, b, heq⟩ := (mem_polySub_of_isDeg2 ⟨0, Pi.single 0 1, Pi.single 0 1, by simp, by simp, by simp [E00]⟩ _).mp hpoly
        have h1 : p.1 • (1 : M3 K) + rankOne u v = a • (1 : M3 K) + rankOne (b • Pi.single 0 1) (Pi.single 0 1) := by
          rw [heq]; ext i j; simp [E00, rankOne, Pi.single_apply]
        have hR := (isDeg2_scalar_unique h1).2
        obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := Function.ne_iff.mp huv.1.1
        obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp huv.2.1
        have hi0 : i ≠ 0 := fun h => hi (h ▸ huv.1.2)
        have hij := congrFun (congrFun hR i) j
        simp [rankOne, Pi.single_apply, hi0] at hij
        exact hij.elim hi hj
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_image, Rset] at hp₁ hp₂
      rcases hp₁ with ⟨⟨u₁, v₁⟩, _, hR1⟩
      rcases hp₂ with ⟨⟨u₂, v₂⟩, _, hR2⟩
      rw [← hR1, ← hR2] at heq
      obtain ⟨hc, hReq⟩ := isDeg2_scalar_unique heq
      exact Prod.ext hc (by rw [← hR1, ← hR2, hReq])
    · intro B hB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
      rcases hB with ⟨⟨c, u, v, hu, hv, rfl⟩, hcent, hnot⟩
      have hRc : rankOne u v ∈ cent (E00 : M3 K) := by
        change E00 * rankOne u v = rankOne u v * E00
        have h := hcent; change E00 * (c • 1 + rankOne u v) = (c • 1 + rankOne u v) * E00 at h
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, add_right_inj] at h
        exact h
      have hE := cent_E00_entries hRc
      have hu0 : u 0 = 0 := by
        by_contra hu0
        have hv1 : v 1 = 0 := (mul_eq_zero.mp hE.1).resolve_left hu0
        have hv2 : v 2 = 0 := (mul_eq_zero.mp hE.2.1).resolve_left hu0
        have hv0 : v 0 ≠ 0 := fun hv0 => hv (by ext i; fin_cases i <;> assumption)
        have hu1 : u 1 = 0 := (mul_eq_zero.mp hE.2.2.1).resolve_right hv0
        have hu2 : u 2 = 0 := (mul_eq_zero.mp hE.2.2.2).resolve_right hv0
        apply hnot
        rw [mem_polySub_of_isDeg2 ⟨0, Pi.single 0 1, Pi.single 0 1, by simp, by simp, by simp [E00]⟩]
        refine ⟨c, u 0 * v 0, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [E00, rankOne, Pi.single_apply, hu1, hu2, hv1, hv2]
      have hv0 : v 0 = 0 := by
        by_contra hv0
        have hu1 : u 1 = 0 := (mul_eq_zero.mp hE.2.2.1).resolve_right hv0
        have hu2 : u 2 = 0 := (mul_eq_zero.mp hE.2.2.2).resolve_right hv0
        exact hu (by ext i; fin_cases i <;> assumption)
      exact ⟨(c, rankOne u v), Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hu0⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hv0⟩⟩, rfl⟩⟩, rfl⟩
  rw [hbij, Finset.card_product, Finset.card_univ, Nat.cast_mul, hR']; ring

private lemma card_nilp1_in_cent_E00_not_poly :
    ((Finset.univ.filter fun B : M3 K => IsNilp1 B ∧ B ∈ cent (E00 : M3 K) ∧ B ∉ polySub (E00 : M3 K)).card : ℚ) =
      Q K * ((Q K) ^ 2 - 1) := by
  let S : Finset ((Fin 3 → K) × (Fin 3 → K)) :=
    Finset.univ.filter fun p => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 0 = 0 ∧ p.2 0 = 0 ∧ dot3 p.2 p.1 = 0
  let Rset : Finset (M3 K) := S.image (fun p => rankOne p.1 p.2)
  have hS : (S.card : ℚ) = ((Q K) ^ 2 - 1) * (Q K - 1) := by
    let V0 : Finset (Fin 3 → K) := Finset.univ.filter fun v => v ≠ 0 ∧ v 0 = 0
    have hV0 : (V0.card : ℚ) = (Q K) ^ 2 - 1 := by
      have h1 : (Finset.univ.filter fun v : Fin 3 → K => v 0 = 0) =
          (Finset.univ.filter fun v : Fin 3 → K => dot3 (Pi.single 0 1) v = 0) := by
        ext v; simp [dot3, Pi.single_apply]
      have h2 : V0 = (Finset.univ.filter fun v : Fin 3 → K => v 0 = 0).erase 0 := by ext v; simp [V0]
      have h0mem : (0 : Fin 3 → K) ∈ Finset.univ.filter (fun v : Fin 3 → K => v 0 = 0) := by simp
      rw [h2, Finset.card_erase_of_mem h0mem, Nat.cast_sub (Finset.one_le_card.mpr ⟨0, h0mem⟩),
        h1, card_ker_dot3 (by simp : (Pi.single 0 (1 : K) : Fin 3 → K) ≠ 0), Nat.cast_one]
    have hsum : S.card = ∑ v ∈ V0, (Finset.univ.filter fun u : Fin 3 → K => u ≠ 0 ∧ u 0 = 0 ∧ dot3 v u = 0).card := by
      have h1 : S.filter (fun p => p.2 ∈ V0) = S :=
        Finset.filter_true_of_mem fun p hp => by
          have := (Finset.mem_filter.mp hp).2; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this.2.1, this.2.2.2.1⟩
      rw [← h1, ← Finset.sum_card_fiberwise_eq_card_filter (s := S) (t := V0) (g := Prod.snd)]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv' := (Finset.mem_filter.mp hv).2
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hp ⊢
        exact ⟨hp.1.1, hp.1.2.2.1, hp.2 ▸ hp.1.2.2.2.2⟩
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext h (hp₁.2.trans hp₂.2.symm)
      · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact ⟨(u, v), by simp [S, hu.1, hv'.1, hu.2.1, hv'.2, hu.2.2], rfl⟩
    rw [hsum, Nat.cast_sum]
    have heach : ∀ v ∈ V0,
        ((Finset.univ.filter fun u : Fin 3 → K => u ≠ 0 ∧ u 0 = 0 ∧ dot3 v u = 0).card : ℚ) = Q K - 1 := by
      intro v hv
      have hv' := (Finset.mem_filter.mp hv).2
      -- Explicit orthogonal vector `u₀ = ![0, -v 2, v 1] ≠ 0`: every `u` with `u 0 = 0 ∧ dot3 v u = 0` is `c • u₀`!
      let u₀ : Fin 3 → K := ![0, -v 2, v 1]
      have hu₀ : u₀ ≠ 0 := by
        intro h0; apply hv'.1; ext i; fin_cases i
        · exact hv'.2
        · simpa [u₀] using congrFun h0 2
        · have := congrFun h0 1; simp [u₀] at this; exact this
      have hset : (Finset.univ.filter fun u : Fin 3 → K => u ≠ 0 ∧ u 0 = 0 ∧ dot3 v u = 0) =
          (Finset.univ.filter fun u : Fin 3 → K => Parallel u₀ u) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hu, hu0, hdot⟩
          have hrel : v 1 * u 1 + v 2 * u 2 = 0 := by
            simpa [dot3, Fin.sum_univ_three, hu0, hv'.2] using hdot
          by_cases hv1 : v 1 = 0
          · have hv2 : v 2 ≠ 0 := fun h2 => hv'.1 (by ext i; fin_cases i <;> simp [hv'.2, hv1, h2])
            have hu2 : u 2 = 0 := by
              rw [hv1, zero_mul, zero_add] at hrel; exact (mul_eq_zero.mp hrel).resolve_left hv2
            have hu1 : u 1 ≠ 0 := fun h1 => hu (by ext i; fin_cases i <;> assumption)
            refine ⟨-(u 1 * (v 2)⁻¹), neg_ne_zero.mpr (mul_ne_zero hu1 (inv_ne_zero hv2)), ?_⟩
            ext i; fin_cases i <;> simp [u₀, hu0, hu2, hv1, hv2]
          · refine ⟨u 2 * (v 1)⁻¹, ?_, ?_⟩
            · intro h0
              have hu2 : u 2 = 0 := (mul_eq_zero.mp h0).resolve_right (inv_ne_zero hv1)
              have hu1 : u 1 = 0 := by
                rw [hu2, mul_zero, add_zero] at hrel; exact (mul_eq_zero.mp hrel).resolve_left hv1
              exact hu (by ext i; fin_cases i <;> assumption)
            · ext i; fin_cases i
              · simp [u₀, hu0]
              · change u 1 = (u 2 * (v 1)⁻¹) * (-v 2)
                field_simp [hv1]; linear_combination hrel
              · simp [u₀, hv1]
        · rintro ⟨c, hc, rfl⟩
          refine ⟨smul_ne_zero hc hu₀, by simp [u₀], ?_⟩
          simp [dot3, Fin.sum_univ_three, u₀, hv'.2]; ring
      rw [hset, card_parallel_fin3 hu₀]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul, hV0]
  have hfib : S.card = Rset.card * (Fintype.card K - 1) := by
    refine card_eq_mul_of_fiber_card S Rset (fun p => rankOne p.1 p.2) (Fintype.card K - 1)
      (fun p hp => Finset.mem_image_of_mem _ hp) ?_
    intro R hR
    rcases Finset.mem_image.mp hR with ⟨⟨u₀, v₀⟩, hp₀, rfl⟩
    have hp₀' := (Finset.mem_filter.mp hp₀).2
    have hbij : (S.filter fun p => rankOne p.1 p.2 = rankOne u₀ v₀).card =
        (Finset.univ.filter fun c : K => c ≠ 0).card := by
      symm
      refine Finset.card_bij (fun c _ => (c • u₀, c⁻¹ • v₀)) ?_ ?_ ?_
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hc ⊢
        have hdot : dot3 (c⁻¹ • v₀) (c • u₀) = 0 := by
          have : dot3 (c⁻¹ • v₀) (c • u₀) = dot3 v₀ u₀ := by
            simp only [dot3, Pi.smul_apply, smul_eq_mul]
            refine Finset.sum_congr rfl fun i _ => by field_simp [hc]
          rw [this, hp₀'.2.2.2.2]
        refine ⟨⟨smul_ne_zero hc hp₀'.1, smul_ne_zero (inv_ne_zero hc) hp₀'.2.1,
          by simp only [Pi.smul_apply, smul_eq_mul]; rw [show u₀ 0 = 0 from hp₀'.2.2.1, mul_zero],
          by simp only [Pi.smul_apply, smul_eq_mul]; rw [show v₀ 0 = 0 from hp₀'.2.2.2.1, mul_zero], hdot⟩, ?_⟩
        exact ((rankOne_eq_rankOne_iff hp₀'.1 hp₀'.2.1 (smul_ne_zero hc hp₀'.1)
          (smul_ne_zero (inv_ne_zero hc) hp₀'.2.1)).mpr ⟨c, hc, rfl, rfl⟩).symm
      · intro c₁ _ c₂ _ heq; exact smul_left_injective K hp₀'.1 (congrArg Prod.fst heq)
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hp
        obtain ⟨c, hc, hu_eq, hv_eq⟩ := (rankOne_eq_rankOne_iff hp₀'.1 hp₀'.2.1
          hp.1.1 hp.1.2.1).mp hp.2.symm
        exact ⟨c, by simp [hc], Prod.ext hu_eq.symm hv_eq.symm⟩
    convert hbij
    have h : (Finset.univ.filter fun c : K => c ≠ 0) = Finset.univ.erase (0 : K) := by ext c; simp
    rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hR' : (Rset.card : ℚ) = (Q K) ^ 2 - 1 := by
    apply mul_right_cancel₀ (Q_sub_one_ne_zero (K := K))
    have hcast := congrArg (Nat.cast (R := ℚ)) hfib
    rw [Nat.cast_mul, Nat.cast_sub (Fintype.card_pos : 1 ≤ Fintype.card K), Nat.cast_one] at hcast
    rw [← hcast, hS]
  have hbij : (Finset.univ.filter fun B : M3 K => IsNilp1 B ∧ B ∈ cent (E00 : M3 K) ∧ B ∉ polySub (E00 : M3 K)).card =
      ((Finset.univ : Finset K) ×ˢ Rset).card := by
    symm
    refine Finset.card_bij (fun p _ => p.1 • (1 : M3 K) + p.2) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_image, S, Rset] at hp
      rcases hp with ⟨⟨u, v⟩, huv, hR⟩
      rw [← hR]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
      refine ⟨⟨p.1, u, v, huv.1, huv.2.1, huv.2.2.2.2, rfl⟩, ?_, ?_⟩
      · change E00 * (p.1 • 1 + rankOne u v) = (p.1 • 1 + rankOne u v) * E00
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [E00, rankOne, Matrix.mul_apply, Fin.sum_univ_three, Pi.single_apply, huv.2.2.1, huv.2.2.2.1]
      · intro hpoly
        obtain ⟨a, b, heq⟩ := (mem_polySub_of_isDeg2 ⟨0, Pi.single 0 1, Pi.single 0 1, by simp, by simp, by simp [E00]⟩ _).mp hpoly
        have h1 : p.1 • (1 : M3 K) + rankOne u v = a • (1 : M3 K) + rankOne (b • Pi.single 0 1) (Pi.single 0 1) := by
          rw [heq]; ext i j; simp [E00, rankOne, Pi.single_apply]
        have hR := (isDeg2_scalar_unique h1).2
        obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := Function.ne_iff.mp huv.1
        obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp huv.2.1
        have hi0 : i ≠ 0 := fun h => hi (h ▸ huv.2.2.1)
        have hij := congrFun (congrFun hR i) j
        simp [rankOne, Pi.single_apply, hi0] at hij
        exact hij.elim hi hj
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_image, Rset] at hp₁ hp₂
      rcases hp₁ with ⟨⟨u₁, v₁⟩, _, hR1⟩
      rcases hp₂ with ⟨⟨u₂, v₂⟩, _, hR2⟩
      rw [← hR1, ← hR2] at heq
      obtain ⟨hc, hReq⟩ := isDeg2_scalar_unique heq
      exact Prod.ext hc (by rw [← hR1, ← hR2, hReq])
    · intro B hB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
      rcases hB with ⟨⟨c, u, v, hu, hv, hdot, rfl⟩, hcent, hnot⟩
      have hRc : rankOne u v ∈ cent (E00 : M3 K) := by
        change E00 * rankOne u v = rankOne u v * E00
        have h := hcent; change E00 * (c • 1 + rankOne u v) = (c • 1 + rankOne u v) * E00 at h
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, add_right_inj] at h
        exact h
      have hE := cent_E00_entries hRc
      have hu0 : u 0 = 0 := by
        by_contra hu0
        have hv1 : v 1 = 0 := (mul_eq_zero.mp hE.1).resolve_left hu0
        have hv2 : v 2 = 0 := (mul_eq_zero.mp hE.2.1).resolve_left hu0
        have hv0 : v 0 ≠ 0 := fun hv0 => hv (by ext i; fin_cases i <;> assumption)
        have hu1 : u 1 = 0 := (mul_eq_zero.mp hE.2.2.1).resolve_right hv0
        have hu2 : u 2 = 0 := (mul_eq_zero.mp hE.2.2.2).resolve_right hv0
        apply hnot
        rw [mem_polySub_of_isDeg2 ⟨0, Pi.single 0 1, Pi.single 0 1, by simp, by simp, by simp [E00]⟩]
        refine ⟨c, u 0 * v 0, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [E00, rankOne, Pi.single_apply, hu1, hu2, hv1, hv2]
      have hv0 : v 0 = 0 := by
        by_contra hv0
        have hu1 : u 1 = 0 := (mul_eq_zero.mp hE.2.2.1).resolve_right hv0
        have hu2 : u 2 = 0 := (mul_eq_zero.mp hE.2.2.2).resolve_right hv0
        exact hu (by ext i; fin_cases i <;> assumption)
      exact ⟨(c, rankOne u v), Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_image.mpr ⟨(u, v), by simp [S, hu, hv, hu0, hv0, hdot], rfl⟩⟩, rfl⟩
  rw [hbij, Finset.card_product, Finset.card_univ, Nat.cast_mul, hR']

private lemma card_idem1_in_cent_E00_not_poly :
    ((Finset.univ.filter fun B : M3 K => IsIdem1 B ∧ B ∈ cent (E00 : M3 K) ∧ B ∉ polySub (E00 : M3 K)).card : ℚ) =
      (Q K) ^ 2 * ((Q K) ^ 2 - 1) := by
  have hunion : (Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ B ∈ cent (E00 : M3 K) ∧ B ∉ polySub (E00 : M3 K)) =
      (Finset.univ.filter fun B : M3 K => IsNilp1 B ∧ B ∈ cent (E00 : M3 K) ∧ B ∉ polySub (E00 : M3 K)) ∪
      (Finset.univ.filter fun B : M3 K => IsIdem1 B ∧ B ∈ cent (E00 : M3 K) ∧ B ∉ polySub (E00 : M3 K)) := by
    ext B; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      isDeg2_iff_isNilp1_or_isIdem1]; tauto
  have hdisj : Disjoint
      (Finset.univ.filter fun B : M3 K => IsNilp1 B ∧ B ∈ cent (E00 : M3 K) ∧ B ∉ polySub (E00 : M3 K))
      (Finset.univ.filter fun B : M3 K => IsIdem1 B ∧ B ∈ cent (E00 : M3 K) ∧ B ∉ polySub (E00 : M3 K)) := by
    rw [Finset.disjoint_filter]; intro B _ h1 h2; exact isNilp1_disjoint_isIdem1 ⟨h1.1, h2.1⟩
  have hcard := congrArg (fun s : Finset (M3 K) => (s.card : ℚ)) hunion
  rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add, card_deg2_in_cent_E00_not_poly,
    card_nilp1_in_cent_E00_not_poly] at hcard
  linear_combination hcard.symm

private lemma card_deg2_in_cent_E00 :
    ((Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ B ∈ cent (E00 : M3 K)).card : ℚ) =
      Q K * (Q K - 1) + Q K * (Q K + 1) * ((Q K) ^ 2 - 1) := by
  have hunion : (Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ B ∈ cent (E00 : M3 K)) =
      (Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ B ∈ polySub (E00 : M3 K)) ∪
      (Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ B ∈ cent (E00 : M3 K) ∧ B ∉ polySub (E00 : M3 K)) := by
    ext B; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨hD, hC⟩; by_cases hp : B ∈ polySub (E00 : M3 K); exact Or.inl ⟨hD, hp⟩; exact Or.inr ⟨hD, hC, hp⟩
    · rintro (⟨hD, hp⟩ | ⟨hD, hC, _⟩)
      · refine ⟨hD, ?_⟩
        obtain ⟨a, b, rfl⟩ := (mem_polySub_of_isDeg2 ⟨0, Pi.single 0 1, Pi.single 0 1, by simp, by simp, by simp [E00]⟩ B).mp hp
        change E00 * (a • 1 + b • E00) = (a • 1 + b • E00) * E00
        simp [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
      · exact ⟨hD, hC⟩
  have hdisj : Disjoint
      (Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ B ∈ polySub (E00 : M3 K))
      (Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ B ∈ cent (E00 : M3 K) ∧ B ∉ polySub (E00 : M3 K)) := by
    rw [Finset.disjoint_filter]; intro B _ h1 h2; exact h2.2.2 h1.2
  rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add,
    card_deg2_in_polySub ⟨0, Pi.single 0 1, Pi.single 0 1, by simp, by simp, by simp [E00]⟩,
    card_deg2_in_cent_E00_not_poly]

/-- Conjugation bijection `M ↦ g.1 * M * g.2` transports `cent` and `polySub`. -/
private lemma cent_conj_iff (g : GL (Fin 3) K) (A M : M3 K) :
    g.1 * M * g.2 ∈ cent (g.1 * A * g.2) ↔ M ∈ cent A := by
  change (g.1 * A * g.2) * (g.1 * M * g.2) = (g.1 * M * g.2) * (g.1 * A * g.2) ↔ A * M = M * A
  have hL : (g.1 * A * g.2) * (g.1 * M * g.2) = g.1 * (A * M) * g.2 := by
    calc (g.1 * A * g.2) * (g.1 * M * g.2) = g.1 * A * (g.2 * g.1) * M * g.2 := by simp [mul_assoc]
      _ = g.1 * (A * M) * g.2 := by simp [mul_assoc]
  have hR : (g.1 * M * g.2) * (g.1 * A * g.2) = g.1 * (M * A) * g.2 := by
    calc (g.1 * M * g.2) * (g.1 * A * g.2) = g.1 * M * (g.2 * g.1) * A * g.2 := by simp [mul_assoc]
      _ = g.1 * (M * A) * g.2 := by simp [mul_assoc]
  rw [hL, hR]
  constructor
  · intro h
    have h' := congrArg (fun X => g.2 * X * g.1) h
    simpa [mul_assoc] using h'
  · intro h; rw [h]

private lemma polySub_conj_iff (g : GL (Fin 3) K) {A : M3 K} (hA : IsDeg2 A) (M : M3 K) :
    g.1 * M * g.2 ∈ polySub (g.1 * A * g.2) ↔ M ∈ polySub A := by
  rw [mem_polySub_of_isDeg2 (isDeg2_conj g hA), mem_polySub_of_isDeg2 hA]
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨a, b, ?_⟩
    have h' := congrArg (fun X => g.2 * X * g.1) h
    simpa [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc] using h'
  · rintro ⟨a, b, rfl⟩
    refine ⟨a, b, ?_⟩
    simp [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]

private lemma cent_add_scalar_smul (A : M3 K) (c t : K) (ht : t ≠ 0) :
    cent (c • (1 : M3 K) + t • A) = cent A := by
  ext M
  change (c • 1 + t • A) * M = M * (c • 1 + t • A) ↔ A * M = M * A
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, add_right_inj]
  exact ⟨fun h => smul_right_injective (M3 K) ht h, fun h => by rw [h]⟩

private lemma polySub_add_scalar_smul {A : M3 K} (hA : IsDeg2 A) (c t : K) (ht : t ≠ 0) :
    polySub (c • (1 : M3 K) + t • A) = polySub A := by
  have hA' : IsDeg2 (c • (1 : M3 K) + t • A) := by
    rcases hA with ⟨c₀, u, v, hu, hv, rfl⟩
    refine ⟨c + t * c₀, t • u, v, smul_ne_zero ht hu, hv, ?_⟩
    ext i j; simp [rankOne]; ring
  ext M
  rw [mem_polySub_of_isDeg2 hA', mem_polySub_of_isDeg2 hA]
  constructor
  · rintro ⟨a, b, rfl⟩; refine ⟨a + b * c, b * t, ?_⟩; ext i j; simp; ring
  · rintro ⟨a, b, rfl⟩; refine ⟨a - b * t⁻¹ * c, b * t⁻¹, ?_⟩
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; field_simp [ht]; ring

private lemma card_conj_filter (g : GL (Fin 3) K) (P Q : M3 K → Prop)
    (hPQ : ∀ M, P (g.1 * M * g.2) ↔ Q M) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
  symm
  refine Finset.card_bij (fun M _ => g.1 * M * g.2) ?_ ?_ ?_
  · intro M hM; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢; exact (hPQ M).mpr hM
  · intro M₁ _ M₂ _ h
    have h' := congrArg (fun X => g.2 * X * g.1) h
    simpa [mul_assoc] using h'
  · intro M hM
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM
    refine ⟨g.2 * M * g.1, ?_, by simp [mul_assoc]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hPQ]; simpa [mul_assoc] using hM

private lemma card_deg2_in_cent_nilp {P : M3 K} (hP : IsNilp1 P) :
    ((Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ B ∈ cent P).card : ℚ) =
      Q K * (Q K - 1) * (Q K + 1) ^ 2 := by
  rcases hP with ⟨c, u, v, hu, hv, hdot, rfl⟩
  obtain ⟨g, hg⟩ := exists_conj_E02 hu hv hdot
  have hconj : g.1 * (c • 1 + rankOne u v) * g.2 = c • 1 + E02 := by
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc, g.val_inv,
      ← mul_assoc, hg]
  have h := card_conj_filter g (fun B => IsDeg2 B ∧ B ∈ cent (E02 : M3 K))
    (fun B => IsDeg2 B ∧ B ∈ cent (c • 1 + rankOne u v)) (fun M => by
      have hc : g.1 * M * g.2 ∈ cent (E02 : M3 K) ↔ M ∈ cent (c • 1 + rankOne u v) := by
        rw [← cent_conj_iff g (c • 1 + rankOne u v) M, hconj]
        have := cent_add_scalar_smul (E02 : M3 K) c 1 one_ne_zero
        simp only [one_smul] at this; rw [this]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by simpa [mul_assoc] using isDeg2_conj g⁻¹ h1, hc.mp h2⟩,
        fun ⟨h1, h2⟩ => ⟨isDeg2_conj g h1, hc.mpr h2⟩⟩)
  have hq : ((Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ B ∈ cent (c • 1 + rankOne u v)).card : ℚ) =
      ((Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ B ∈ cent (E02 : M3 K)).card : ℚ) := by
    congr 1; convert h.symm
  rw [hq, card_deg2_in_cent_E02]

private lemma card_deg2_in_cent_idem {P : M3 K} (hP : IsIdem1 P) :
    ((Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ B ∈ cent P).card : ℚ) =
      Q K * (Q K - 1) + Q K * (Q K + 1) * ((Q K) ^ 2 - 1) := by
  rcases hP with ⟨c, u, v, hu, hv, hdot, rfl⟩
  obtain ⟨g, hg⟩ := exists_conj_E00 hu hv hdot
  have hconj : g.1 * (c • 1 + rankOne u v) * g.2 = c • 1 + dot3 v u • E00 := by
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc, g.val_inv,
      ← mul_assoc, hg]
  have h := card_conj_filter g (fun B => IsDeg2 B ∧ B ∈ cent (E00 : M3 K))
    (fun B => IsDeg2 B ∧ B ∈ cent (c • 1 + rankOne u v)) (fun M => by
      have hc : g.1 * M * g.2 ∈ cent (E00 : M3 K) ↔ M ∈ cent (c • 1 + rankOne u v) := by
        rw [← cent_conj_iff g (c • 1 + rankOne u v) M, hconj, cent_add_scalar_smul _ c (dot3 v u) hdot]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by simpa [mul_assoc] using isDeg2_conj g⁻¹ h1, hc.mp h2⟩,
        fun ⟨h1, h2⟩ => ⟨isDeg2_conj g h1, hc.mpr h2⟩⟩)
  have hq : ((Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ B ∈ cent (c • 1 + rankOne u v)).card : ℚ) =
      ((Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ B ∈ cent (E00 : M3 K)).card : ℚ) := by
    congr 1; convert h.symm
  rw [hq, card_deg2_in_cent_E00]

private lemma card_reg_in_cent_of_isDeg2 {P : M3 K} (hP : IsDeg2 P) :
    ((Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent P).card : ℚ) =
      (Q K) ^ 5 - Q K - ((Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ B ∈ cent P).card : ℚ) := by
  have hunion : (Finset.univ.filter fun A : M3 K => A ∈ cent P) =
      (Finset.univ.filter fun A : M3 K => IsScalar A) ∪
      ((Finset.univ.filter fun A : M3 K => IsDeg2 A ∧ A ∈ cent P) ∪
       (Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent P)) := by
    ext A; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hC; by_cases hs : IsScalar A; · exact Or.inl hs
      by_cases hd : IsDeg2 A; · exact Or.inr (Or.inl ⟨hd, hC⟩)
      · exact Or.inr (Or.inr ⟨⟨hs, hd⟩, hC⟩)
    · rintro (⟨c, rfl⟩ | ⟨_, hC⟩ | ⟨_, hC⟩)
      · change P * (c • 1) = (c • 1) * P; simp [mul_smul_comm, smul_mul_assoc]
      · exact hC
      · exact hC
  have hdisj1 : Disjoint (Finset.univ.filter fun A : M3 K => IsScalar A)
      ((Finset.univ.filter fun A : M3 K => IsDeg2 A ∧ A ∈ cent P) ∪
       (Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent P)) := by
    rw [Finset.disjoint_union_right]
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_filter]; intro A _ h1 h2; exact isScalar_disjoint_isDeg2 ⟨h1, h2.1⟩
    · rw [Finset.disjoint_filter]; intro A _ h1 h2; exact h2.1.1 h1
  have hdisj2 : Disjoint (Finset.univ.filter fun A : M3 K => IsDeg2 A ∧ A ∈ cent P)
      (Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent P) := by
    rw [Finset.disjoint_filter]; intro A _ h1 h2; exact h2.1.2 h1.1
  have hcard := congrArg (fun s : Finset (M3 K) => (s.card : ℚ)) hunion
  rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
    Nat.cast_add, Nat.cast_add, card_filter_submodule (cent P), finrank_cent_of_isDeg2 hP,
    card_isScalar] at hcard
  linear_combination hcard.symm

private lemma card_reg_in_cent_nilp {P : M3 K} (hP : IsNilp1 P) :
    ((Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent P).card : ℚ) =
      (Q K) ^ 5 - Q K - Q K * (Q K - 1) * (Q K + 1) ^ 2 := by
  rw [card_reg_in_cent_of_isDeg2 (isDeg2_iff_isNilp1_or_isIdem1.mpr (Or.inl hP)),
    card_deg2_in_cent_nilp hP]

private lemma card_reg_in_cent_idem {P : M3 K} (hP : IsIdem1 P) :
    ((Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent P).card : ℚ) =
      (Q K) ^ 5 - Q K - (Q K * (Q K - 1) + Q K * (Q K + 1) * ((Q K) ^ 2 - 1)) := by
  rw [card_reg_in_cent_of_isDeg2 (isDeg2_iff_isNilp1_or_isIdem1.mpr (Or.inr hP)),
    card_deg2_in_cent_idem hP]

private lemma card_nilp1_in_cent_idem_not_poly {P : M3 K} (hP : IsIdem1 P) :
    ((Finset.univ.filter fun B : M3 K => IsNilp1 B ∧ B ∈ cent P ∧ B ∉ polySub P).card : ℚ) =
      Q K * ((Q K) ^ 2 - 1) := by
  rcases hP with ⟨c, u, v, hu, hv, hdot, rfl⟩
  obtain ⟨g, hg⟩ := exists_conj_E00 hu hv hdot
  have hE00 : IsDeg2 (E00 : M3 K) := ⟨0, Pi.single 0 1, Pi.single 0 1, by simp, by simp, by simp [E00]⟩
  have hP0 : IsDeg2 (c • 1 + rankOne u v) := ⟨c, u, v, hu, hv, rfl⟩
  have hconj : g.1 * (c • 1 + rankOne u v) * g.2 = c • 1 + dot3 v u • E00 := by
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc, g.val_inv, ← mul_assoc, hg]
  have h := card_conj_filter g
    (fun B => IsNilp1 B ∧ B ∈ cent (E00 : M3 K) ∧ B ∉ polySub (E00 : M3 K))
    (fun B => IsNilp1 B ∧ B ∈ cent (c • 1 + rankOne u v) ∧ B ∉ polySub (c • 1 + rankOne u v))
    (fun M => by
      have hc : g.1 * M * g.2 ∈ cent (E00 : M3 K) ↔ M ∈ cent (c • 1 + rankOne u v) := by
        rw [← cent_conj_iff g (c • 1 + rankOne u v) M, hconj, cent_add_scalar_smul _ c (dot3 v u) hdot]
      have hp : g.1 * M * g.2 ∈ polySub (E00 : M3 K) ↔ M ∈ polySub (c • 1 + rankOne u v) := by
        rw [← polySub_conj_iff g hP0 M, hconj, polySub_add_scalar_smul hE00 c (dot3 v u) hdot]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨by simpa [mul_assoc] using isNilp1_conj g⁻¹ h1, hc.mp h2, mt hp.mpr h3⟩,
        fun ⟨h1, h2, h3⟩ => ⟨isNilp1_conj g h1, hc.mpr h2, mt hp.mp h3⟩⟩)
  have hq : ((Finset.univ.filter fun B : M3 K => IsNilp1 B ∧ B ∈ cent (c • 1 + rankOne u v) ∧ B ∉ polySub (c • 1 + rankOne u v)).card : ℚ) =
      ((Finset.univ.filter fun B : M3 K => IsNilp1 B ∧ B ∈ cent (E00 : M3 K) ∧ B ∉ polySub (E00 : M3 K)).card : ℚ) := by
    congr 1; convert h.symm
  rw [hq, card_nilp1_in_cent_E00_not_poly]

private lemma card_idem1_in_cent_idem_not_poly {P : M3 K} (hP : IsIdem1 P) :
    ((Finset.univ.filter fun B : M3 K => IsIdem1 B ∧ B ∈ cent P ∧ B ∉ polySub P).card : ℚ) =
      (Q K) ^ 2 * ((Q K) ^ 2 - 1) := by
  rcases hP with ⟨c, u, v, hu, hv, hdot, rfl⟩
  obtain ⟨g, hg⟩ := exists_conj_E00 hu hv hdot
  have hE00 : IsDeg2 (E00 : M3 K) := ⟨0, Pi.single 0 1, Pi.single 0 1, by simp, by simp, by simp [E00]⟩
  have hP0 : IsDeg2 (c • 1 + rankOne u v) := ⟨c, u, v, hu, hv, rfl⟩
  have hconj : g.1 * (c • 1 + rankOne u v) * g.2 = c • 1 + dot3 v u • E00 := by
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc, g.val_inv, ← mul_assoc, hg]
  have h := card_conj_filter g
    (fun B => IsIdem1 B ∧ B ∈ cent (E00 : M3 K) ∧ B ∉ polySub (E00 : M3 K))
    (fun B => IsIdem1 B ∧ B ∈ cent (c • 1 + rankOne u v) ∧ B ∉ polySub (c • 1 + rankOne u v))
    (fun M => by
      have hc : g.1 * M * g.2 ∈ cent (E00 : M3 K) ↔ M ∈ cent (c • 1 + rankOne u v) := by
        rw [← cent_conj_iff g (c • 1 + rankOne u v) M, hconj, cent_add_scalar_smul _ c (dot3 v u) hdot]
      have hp : g.1 * M * g.2 ∈ polySub (E00 : M3 K) ↔ M ∈ polySub (c • 1 + rankOne u v) := by
        rw [← polySub_conj_iff g hP0 M, hconj, polySub_add_scalar_smul hE00 c (dot3 v u) hdot]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨by simpa [mul_assoc] using isIdem1_conj g⁻¹ h1, hc.mp h2, mt hp.mpr h3⟩,
        fun ⟨h1, h2, h3⟩ => ⟨isIdem1_conj g h1, hc.mpr h2, mt hp.mp h3⟩⟩)
  have hq : ((Finset.univ.filter fun B : M3 K => IsIdem1 B ∧ B ∈ cent (c • 1 + rankOne u v) ∧ B ∉ polySub (c • 1 + rankOne u v)).card : ℚ) =
      ((Finset.univ.filter fun B : M3 K => IsIdem1 B ∧ B ∈ cent (E00 : M3 K) ∧ B ∉ polySub (E00 : M3 K)).card : ℚ) := by
    congr 1; convert h.symm
  rw [hq, card_idem1_in_cent_E00_not_poly]

/-- Counts of regular `A ∈ cent P₁ ∩ cent P₂` for commuting `P₁, P₂` with `P₂ ∉ polySub P₁`. -/
private lemma card_reg_in_cent_inter_nilp_nilp {P₁ P₂ : M3 K}
    (h1 : IsNilp1 P₁) (h2 : IsNilp1 P₂) (hcomm : P₂ ∈ cent P₁) (hnot : P₂ ∉ polySub P₁) :
    ((Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent P₁ ∧ A ∈ cent P₂).card : ℚ) = 0 := by
  have hempty : (Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent P₁ ∧ A ∈ cent P₂) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro A _ ⟨hreg, hA1, hA2⟩
    rcases h1 with ⟨c, u, v, hu, hv, hdot, rfl⟩
    obtain ⟨g, hg⟩ := exists_conj_E02 hu hv hdot
    have hE02 : IsDeg2 (E02 : M3 K) := ⟨0, Pi.single 0 1, Pi.single 2 1, by simp, by simp, by simp [E02]⟩
    have hP0 : IsDeg2 (c • 1 + rankOne u v) := ⟨c, u, v, hu, hv, rfl⟩
    have hconj : g.1 * (c • 1 + rankOne u v) * g.2 = c • 1 + E02 := by
      rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc, g.val_inv, ← mul_assoc, hg]
    have hP2c' : g.1 * P₂ * g.2 ∈ cent (E02 : M3 K) := by
      have := (cent_conj_iff g _ P₂).mpr hcomm
      rw [hconj] at this
      have hc := cent_add_scalar_smul (E02 : M3 K) c 1 one_ne_zero
      simp only [one_smul] at hc; rwa [hc] at this
    have hP2not' : g.1 * P₂ * g.2 ∉ polySub (E02 : M3 K) := by
      intro hp; apply hnot
      rw [← polySub_conj_iff g hP0, hconj]
      have hp' := polySub_add_scalar_smul hE02 c 1 one_ne_zero
      simp only [one_smul] at hp'; rwa [hp']
    have hA1' : g.1 * A * g.2 ∈ cent (E02 : M3 K) := by
      have := (cent_conj_iff g _ A).mpr hA1
      rw [hconj] at this
      have hc := cent_add_scalar_smul (E02 : M3 K) c 1 one_ne_zero
      simp only [one_smul] at hc; rwa [hc] at this
    have hA2' : g.1 * A * g.2 ∈ cent (g.1 * P₂ * g.2) := (cent_conj_iff g P₂ A).mpr hA2
    exact no_regular_in_cent_E02_nilp hP2c' (isNilp1_conj g h2) hP2not' hA1' hA2' (isRegular_conj g hreg)
  rw [hempty, Finset.card_empty, Nat.cast_zero]

private lemma card_reg_in_cent_E00_E11 :
    ((Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent (E00 : M3 K) ∧ A ∈ cent (E11 : M3 K)).card : ℚ) =
      Q K * (Q K - 1) * (Q K - 2) := by
  let T : Finset (K × K × K) := Finset.univ.filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
  have hbij : (Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent (E00 : M3 K) ∧ A ∈ cent (E11 : M3 K)).card =
      T.card := by
    symm
    refine Finset.card_bij (fun t _ => Matrix.diagonal ![t.1, t.2.1, t.2.2]) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, T] at ht ⊢
      have h := (isRegular_mem_cent_E00_E11_iff (Matrix.diagonal ![t.1, t.2.1, t.2.2])).mpr
        ⟨t.1, t.2.1, t.2.2, ht.1, ht.2.1, ht.2.2, rfl⟩
      exact ⟨h.2.2, h.1, h.2.1⟩
    · intro t₁ _ t₂ _ heq
      have h0 : t₁.1 = t₂.1 := by simpa [Matrix.diagonal] using congrFun (congrFun heq 0) 0
      have h1 : t₁.2.1 = t₂.2.1 := by simpa [Matrix.diagonal] using congrFun (congrFun heq 1) 1
      have h2 : t₁.2.2 = t₂.2.2 := by simpa [Matrix.diagonal] using congrFun (congrFun heq 2) 2
      exact Prod.ext h0 (Prod.ext h1 h2)
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := (isRegular_mem_cent_E00_E11_iff A).mp ⟨hA.2.1, hA.2.2, hA.1⟩
      exact ⟨(a, b, c), by simp [T, hab, hac, hbc], rfl⟩
  rw [hbij]
  have hT : (T.card : ℚ) = Q K * (Q K - 1) * (Q K - 2) := by
    have hsum : T.card = ∑ a : K, ∑ b ∈ Finset.univ.erase a, ((Finset.univ.erase a).erase b).card := by
      have h1 : T.card = ∑ a : K, (Finset.univ.filter fun p : K × K => a ≠ p.1 ∧ a ≠ p.2 ∧ p.1 ≠ p.2).card := by
        have ht : T.filter (fun t => t.1 ∈ (Finset.univ : Finset K)) = T := by simp
        rw [← ht, ← Finset.sum_card_fiberwise_eq_card_filter (s := T) (t := Finset.univ) (g := Prod.fst)]
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.card_bij (fun t _ => t.2) ?_ ?_ ?_
        · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and, T] at ht ⊢
          rw [← ht.2]; exact ht.1
        · intro t₁ ht₁ t₂ ht₂ h
          simp only [Finset.mem_filter] at ht₁ ht₂
          exact Prod.ext (ht₁.2.trans ht₂.2.symm) h
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact ⟨(a, p), by simp [T, hp], rfl⟩
      rw [h1]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h2 : (Finset.univ.filter fun p : K × K => a ≠ p.1 ∧ a ≠ p.2 ∧ p.1 ≠ p.2).filter
          (fun p => p.1 ∈ Finset.univ.erase a) =
          Finset.univ.filter fun p : K × K => a ≠ p.1 ∧ a ≠ p.2 ∧ p.1 ≠ p.2 :=
        Finset.filter_true_of_mem fun p hp => by simp [Ne.symm (Finset.mem_filter.mp hp).2.1]
      rw [← h2, ← Finset.sum_card_fiberwise_eq_card_filter
        (s := Finset.univ.filter fun p : K × K => a ≠ p.1 ∧ a ≠ p.2 ∧ p.1 ≠ p.2)
        (t := Finset.univ.erase a) (g := Prod.fst)]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hba : b ≠ a := (Finset.mem_erase.mp hb).1
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨Ne.symm (hp.2 ▸ hp.1.2.2), Ne.symm hp.1.2.1⟩
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) h
      · intro c hc; simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hc
        exact ⟨(b, c), by simp [Ne.symm hba, Ne.symm hc.1, Ne.symm hc.2], rfl⟩
    rw [hsum, Nat.cast_sum]
    have hinner : ∀ a : K, ((∑ b ∈ Finset.univ.erase a, ((Finset.univ.erase a).erase b).card : ℕ) : ℚ) =
        (Q K - 1) * (Q K - 2) := by
      intro a
      rw [Nat.cast_sum]
      have heach : ∀ b ∈ Finset.univ.erase a, (((Finset.univ.erase a).erase b).card : ℚ) = Q K - 2 := by
        intro b hb
        rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
        have h2 : 2 ≤ Fintype.card K := by exact_mod_cast (Q_ge_two (K := K))
        have h1 : 1 ≤ Fintype.card K - 1 := by omega
        rw [Nat.cast_sub h1, Nat.cast_sub (by omega : 1 ≤ Fintype.card K), Nat.cast_one]
        ring
      rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
        Nat.cast_sub (Fintype.card_pos : 1 ≤ Fintype.card K), Nat.cast_one]
    rw [Finset.sum_congr rfl (fun a _ => hinner a), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  exact hT

private lemma card_reg_in_cent_E00_E12 :
    ((Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent (E00 : M3 K) ∧ A ∈ cent (E12 : M3 K)).card : ℚ) =
      Q K * (Q K - 1) ^ 2 := by
  let S : Finset (K × K × K) := Finset.univ.filter fun t => t.2.1 ≠ 0 ∧ t.2.2 ≠ 0
  have hbij : (Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent (E00 : M3 K) ∧ A ∈ cent (E12 : M3 K)).card =
      S.card := by
    symm
    refine Finset.card_bij (fun t _ => t.1 • (1 : M3 K) + t.2.1 • E00 + t.2.2 • E12) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at ht ⊢
      have h := (isRegular_mem_cent_E00_E12_iff (t.1 • 1 + t.2.1 • E00 + t.2.2 • E12)).mpr
        ⟨t.1, t.2.1, t.2.2, ht.1, ht.2, rfl⟩
      exact ⟨h.2.2, h.1, h.2.1⟩
    · intro t₁ _ t₂ _ heq
      have h11 : t₁.1 = t₂.1 := by simpa [E00, E12, rankOne, Pi.single_apply] using congrFun (congrFun heq 1) 1
      have h00 : t₁.1 + t₁.2.1 = t₂.1 + t₂.2.1 := by
        simpa [E00, E12, rankOne, Pi.single_apply] using congrFun (congrFun heq 0) 0
      have h12 : t₁.2.2 = t₂.2.2 := by
        simpa [E00, E12, rankOne, Pi.single_apply] using congrFun (congrFun heq 1) 2
      exact Prod.ext h11 (Prod.ext (by linear_combination h00 - h11) h12)
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
      obtain ⟨a, b, c, hb, hc, rfl⟩ := (isRegular_mem_cent_E00_E12_iff A).mp ⟨hA.2.1, hA.2.2, hA.1⟩
      exact ⟨(a, b, c), by simp [S, hb, hc], rfl⟩
  rw [hbij]
  have hS : S = (Finset.univ : Finset K) ×ˢ ((Finset.univ.erase (0 : K)) ×ˢ (Finset.univ.erase (0 : K))) := by
    ext ⟨a, b, c⟩; simp [S]
  rw [hS, Finset.card_product, Finset.card_product, Finset.card_univ,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (Fintype.card_pos : 1 ≤ Fintype.card K), Nat.cast_one]
  ring

private lemma card_reg_in_cent_inter_idem_idem {P₁ P₂ : M3 K}
    (h1 : IsIdem1 P₁) (h2 : IsIdem1 P₂) (hcomm : P₂ ∈ cent P₁) (hnot : P₂ ∉ polySub P₁) :
    ((Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent P₁ ∧ A ∈ cent P₂).card : ℚ) =
      Q K * (Q K - 1) * (Q K - 2) := by
  rcases h1 with ⟨c₁, u₁, v₁, hu₁, hv₁, hdot₁, rfl⟩
  obtain ⟨g₁, hg₁⟩ := exists_conj_E00 hu₁ hv₁ hdot₁
  have hE00 : IsDeg2 (E00 : M3 K) := ⟨0, Pi.single 0 1, Pi.single 0 1, by simp, by simp, by simp [E00]⟩
  have hP0 : IsDeg2 (c₁ • 1 + rankOne u₁ v₁) := ⟨c₁, u₁, v₁, hu₁, hv₁, rfl⟩
  have hconj1 : g₁.1 * (c₁ • 1 + rankOne u₁ v₁) * g₁.2 = c₁ • 1 + dot3 v₁ u₁ • E00 := by
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc, g₁.val_inv, ← mul_assoc, hg₁]
  -- Conjugate `P₂` by `g₁`: it is `IsIdem1`, in `cent E00`, not in `polySub E00`!
  have hP2' : IsIdem1 (g₁.1 * P₂ * g₁.2) := isIdem1_conj g₁ h2
  have hP2c' : g₁.1 * P₂ * g₁.2 ∈ cent (E00 : M3 K) := by
    have := (cent_conj_iff g₁ _ P₂).mpr hcomm
    rw [hconj1, cent_add_scalar_smul _ c₁ (dot3 v₁ u₁) hdot₁] at this; exact this
  have hP2not' : g₁.1 * P₂ * g₁.2 ∉ polySub (E00 : M3 K) := by
    intro hp; apply hnot
    rw [← polySub_conj_iff g₁ hP0, hconj1, polySub_add_scalar_smul hE00 c₁ (dot3 v₁ u₁) hdot₁]; exact hp
  rcases hP2' with ⟨c₂, u₂, v₂, hu₂, hv₂, hdot₂, hP2eq⟩
  have hRc : rankOne u₂ v₂ ∈ cent (E00 : M3 K) := by
    change E00 * rankOne u₂ v₂ = rankOne u₂ v₂ * E00
    have h := hP2c'; rw [hP2eq] at h
    change E00 * (c₂ • 1 + rankOne u₂ v₂) = (c₂ • 1 + rankOne u₂ v₂) * E00 at h
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, add_right_inj] at h
    exact h
  have hE := cent_E00_entries hRc
  have hu₂0 : u₂ 0 = 0 := by
    by_contra hu0
    have hv1 : v₂ 1 = 0 := (mul_eq_zero.mp hE.1).resolve_left hu0
    have hv2 : v₂ 2 = 0 := (mul_eq_zero.mp hE.2.1).resolve_left hu0
    have hv0 : v₂ 0 ≠ 0 := fun hv0 => hv₂ (by ext i; fin_cases i <;> assumption)
    have hu1 : u₂ 1 = 0 := (mul_eq_zero.mp hE.2.2.1).resolve_right hv0
    have hu2 : u₂ 2 = 0 := (mul_eq_zero.mp hE.2.2.2).resolve_right hv0
    apply hP2not'; rw [hP2eq, mem_polySub_of_isDeg2 hE00]
    refine ⟨c₂, u₂ 0 * v₂ 0, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [E00, rankOne, Pi.single_apply, hu1, hu2, hv1, hv2]
  have hv₂0 : v₂ 0 = 0 := by
    by_contra hv0
    have hu1 : u₂ 1 = 0 := (mul_eq_zero.mp hE.2.2.1).resolve_right hv0
    have hu2 : u₂ 2 = 0 := (mul_eq_zero.mp hE.2.2.2).resolve_right hv0
    exact hu₂ (by ext i; fin_cases i <;> assumption)
  obtain ⟨g₂, hg₂0, hg₂1⟩ := exists_conj_block2_E11 hu₂0 hv₂0 hdot₂
  let g : GL (Fin 3) K := g₂ * g₁
  have hcard := card_conj_filter g
    (fun A => IsRegular A ∧ A ∈ cent (E00 : M3 K) ∧ A ∈ cent (E11 : M3 K))
    (fun A => IsRegular A ∧ A ∈ cent (c₁ • 1 + rankOne u₁ v₁) ∧ A ∈ cent P₂)
    (fun M => by
      have hM : g.1 * M * g.2 = g₂.1 * (g₁.1 * M * g₁.2) * g₂.2 := by
        simp [g, mul_assoc]
      have h1' : g.1 * M * g.2 ∈ cent (E00 : M3 K) ↔ M ∈ cent (c₁ • 1 + rankOne u₁ v₁) := by
        rw [hM, ← hg₂0, cent_conj_iff g₂, ← cent_conj_iff g₁ (c₁ • 1 + rankOne u₁ v₁) M, hconj1,
          cent_add_scalar_smul _ c₁ (dot3 v₁ u₁) hdot₁]
      have h2' : g.1 * M * g.2 ∈ cent (E11 : M3 K) ↔ M ∈ cent P₂ := by
        have hP2g2 : g₂.1 * (g₁.1 * P₂ * g₁.2) * g₂.2 = c₂ • 1 + dot3 v₂ u₂ • E11 := by
          rw [hP2eq, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc, g₂.val_inv,
            ← mul_assoc, hg₂1]
        rw [← cent_add_scalar_smul (E11 : M3 K) c₂ (dot3 v₂ u₂) hdot₂, ← hP2g2, hM,
          cent_conj_iff g₂, cent_conj_iff g₁]
      exact ⟨fun ⟨hr, hc1, hc2⟩ => ⟨by simpa [mul_assoc] using isRegular_conj g⁻¹ hr, h1'.mp hc1, h2'.mp hc2⟩,
        fun ⟨hr, hc1, hc2⟩ => ⟨isRegular_conj g hr, h1'.mpr hc1, h2'.mpr hc2⟩⟩)
  have hq : ((Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent (c₁ • 1 + rankOne u₁ v₁) ∧ A ∈ cent P₂).card : ℚ) =
      ((Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent (E00 : M3 K) ∧ A ∈ cent (E11 : M3 K)).card : ℚ) := by
    congr 1; convert hcard.symm
  rw [hq, card_reg_in_cent_E00_E11]

private lemma card_reg_in_cent_inter_idem_nilp {P₁ P₂ : M3 K}
    (h1 : IsIdem1 P₁) (h2 : IsNilp1 P₂) (hcomm : P₂ ∈ cent P₁) (hnot : P₂ ∉ polySub P₁) :
    ((Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent P₁ ∧ A ∈ cent P₂).card : ℚ) =
      Q K * (Q K - 1) ^ 2 := by
  rcases h1 with ⟨c₁, u₁, v₁, hu₁, hv₁, hdot₁, rfl⟩
  obtain ⟨g₁, hg₁⟩ := exists_conj_E00 hu₁ hv₁ hdot₁
  have hE00 : IsDeg2 (E00 : M3 K) := ⟨0, Pi.single 0 1, Pi.single 0 1, by simp, by simp, by simp [E00]⟩
  have hP0 : IsDeg2 (c₁ • 1 + rankOne u₁ v₁) := ⟨c₁, u₁, v₁, hu₁, hv₁, rfl⟩
  have hconj1 : g₁.1 * (c₁ • 1 + rankOne u₁ v₁) * g₁.2 = c₁ • 1 + dot3 v₁ u₁ • E00 := by
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc, g₁.val_inv, ← mul_assoc, hg₁]
  have hP2' : IsNilp1 (g₁.1 * P₂ * g₁.2) := isNilp1_conj g₁ h2
  have hP2c' : g₁.1 * P₂ * g₁.2 ∈ cent (E00 : M3 K) := by
    have := (cent_conj_iff g₁ _ P₂).mpr hcomm
    rw [hconj1, cent_add_scalar_smul _ c₁ (dot3 v₁ u₁) hdot₁] at this; exact this
  have hP2not' : g₁.1 * P₂ * g₁.2 ∉ polySub (E00 : M3 K) := by
    intro hp; apply hnot
    rw [← polySub_conj_iff g₁ hP0, hconj1, polySub_add_scalar_smul hE00 c₁ (dot3 v₁ u₁) hdot₁]; exact hp
  rcases hP2' with ⟨c₂, u₂, v₂, hu₂, hv₂, hdot₂, hP2eq⟩
  have hRc : rankOne u₂ v₂ ∈ cent (E00 : M3 K) := by
    change E00 * rankOne u₂ v₂ = rankOne u₂ v₂ * E00
    have h := hP2c'; rw [hP2eq] at h
    change E00 * (c₂ • 1 + rankOne u₂ v₂) = (c₂ • 1 + rankOne u₂ v₂) * E00 at h
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, add_right_inj] at h
    exact h
  have hE := cent_E00_entries hRc
  have hu₂0 : u₂ 0 = 0 := by
    by_contra hu0
    have hv1 : v₂ 1 = 0 := (mul_eq_zero.mp hE.1).resolve_left hu0
    have hv2 : v₂ 2 = 0 := (mul_eq_zero.mp hE.2.1).resolve_left hu0
    have hv0 : v₂ 0 ≠ 0 := fun hv0 => hv₂ (by ext i; fin_cases i <;> assumption)
    have hu1 : u₂ 1 = 0 := (mul_eq_zero.mp hE.2.2.1).resolve_right hv0
    have hu2 : u₂ 2 = 0 := (mul_eq_zero.mp hE.2.2.2).resolve_right hv0
    apply hP2not'; rw [hP2eq, mem_polySub_of_isDeg2 hE00]
    refine ⟨c₂, u₂ 0 * v₂ 0, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [E00, rankOne, Pi.single_apply, hu1, hu2, hv1, hv2]
  have hv₂0 : v₂ 0 = 0 := by
    by_contra hv0
    have hu1 : u₂ 1 = 0 := (mul_eq_zero.mp hE.2.2.1).resolve_right hv0
    have hu2 : u₂ 2 = 0 := (mul_eq_zero.mp hE.2.2.2).resolve_right hv0
    exact hu₂ (by ext i; fin_cases i <;> assumption)
  obtain ⟨g₂, hg₂0, hg₂1⟩ := exists_conj_block2_E12 hu₂ hv₂ hu₂0 hv₂0 hdot₂
  let g : GL (Fin 3) K := g₂ * g₁
  have hcard := card_conj_filter g
    (fun A => IsRegular A ∧ A ∈ cent (E00 : M3 K) ∧ A ∈ cent (E12 : M3 K))
    (fun A => IsRegular A ∧ A ∈ cent (c₁ • 1 + rankOne u₁ v₁) ∧ A ∈ cent P₂)
    (fun M => by
      have hM : g.1 * M * g.2 = g₂.1 * (g₁.1 * M * g₁.2) * g₂.2 := by
        simp [g, mul_assoc]
      have h1' : g.1 * M * g.2 ∈ cent (E00 : M3 K) ↔ M ∈ cent (c₁ • 1 + rankOne u₁ v₁) := by
        rw [hM, ← hg₂0, cent_conj_iff g₂, ← cent_conj_iff g₁ (c₁ • 1 + rankOne u₁ v₁) M, hconj1,
          cent_add_scalar_smul _ c₁ (dot3 v₁ u₁) hdot₁]
      have h2' : g.1 * M * g.2 ∈ cent (E12 : M3 K) ↔ M ∈ cent P₂ := by
        have hP2g2 : g₂.1 * (g₁.1 * P₂ * g₁.2) * g₂.2 = c₂ • 1 + E12 := by
          rw [hP2eq, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc, g₂.val_inv,
            ← mul_assoc, hg₂1]
        have hc1 := cent_add_scalar_smul (E12 : M3 K) c₂ 1 one_ne_zero
        simp only [one_smul] at hc1
        rw [← hc1, ← hP2g2, hM, cent_conj_iff g₂, cent_conj_iff g₁]
      exact ⟨fun ⟨hr, hc1, hc2⟩ => ⟨by simpa [mul_assoc] using isRegular_conj g⁻¹ hr, h1'.mp hc1, h2'.mp hc2⟩,
        fun ⟨hr, hc1, hc2⟩ => ⟨isRegular_conj g hr, h1'.mpr hc1, h2'.mpr hc2⟩⟩)
  have hq : ((Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent (c₁ • 1 + rankOne u₁ v₁) ∧ A ∈ cent P₂).card : ℚ) =
      ((Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent (E00 : M3 K) ∧ A ∈ cent (E12 : M3 K)).card : ℚ) := by
    congr 1; convert hcard.symm
  rw [hq, card_reg_in_cent_E00_E12]

/-- Double-counting sums `S1` and `S2` for `m(A) = #{P | IsDeg2 P ∧ P ∈ polySub A}` over regular `A`. -/
private lemma sum_m_reg :
    ∑ A ∈ Finset.univ.filter (fun A : M3 K => IsRegular A),
      ((Finset.univ.filter fun P : M3 K => IsDeg2 P ∧ P ∈ polySub A).card : ℚ) =
    Q K * ((Q K) ^ 3 - 1) * (Q K + 1) * ((Q K) ^ 5 - Q K - Q K * (Q K - 1) * (Q K + 1) ^ 2) +
    (Q K) ^ 3 * ((Q K) ^ 3 - 1) *
      ((Q K) ^ 5 - Q K - (Q K * (Q K - 1) + Q K * (Q K + 1) * ((Q K) ^ 2 - 1))) := by
  have hswap :
      ∑ A ∈ Finset.univ.filter (fun A : M3 K => IsRegular A),
        ((Finset.univ.filter fun P : M3 K => IsDeg2 P ∧ P ∈ polySub A).card : ℚ) =
      ∑ P ∈ Finset.univ.filter (fun P : M3 K => IsDeg2 P),
        ((Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent P).card : ℚ) := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_comm]
    have hL : ∀ A ∈ Finset.univ.filter (fun A : M3 K => IsRegular A),
        ∑ P : M3 K, (if IsDeg2 P ∧ P ∈ polySub A then (1 : ℚ) else 0) =
        ∑ P ∈ Finset.univ.filter (fun P : M3 K => IsDeg2 P), if A ∈ cent P then (1 : ℚ) else 0 := by
      intro A hA
      have hreg : IsRegular A := (Finset.mem_filter.mp hA).2
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun P _ => ?_
      have hiff : P ∈ polySub A ↔ A ∈ cent P := by
        rw [← cent_eq_polySub_of_regular hreg]
        change A * P = P * A ↔ P * A = A * P; exact eq_comm
      by_cases hD : IsDeg2 P <;> simp [hD, hiff]
    rw [Finset.sum_comm, Finset.sum_congr rfl hL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ => by by_cases hR : IsRegular A <;> simp [hR]
  rw [hswap]
  have hunion : (Finset.univ.filter fun P : M3 K => IsDeg2 P) =
      (Finset.univ.filter fun P : M3 K => IsNilp1 P) ∪
      (Finset.univ.filter fun P : M3 K => IsIdem1 P) := by
    ext P; simp [isDeg2_iff_isNilp1_or_isIdem1]
  have hdisj : Disjoint (Finset.univ.filter fun P : M3 K => IsNilp1 P)
      (Finset.univ.filter fun P : M3 K => IsIdem1 P) := by
    rw [Finset.disjoint_filter]; intro P _ h1 h2; exact isNilp1_disjoint_isIdem1 ⟨h1, h2⟩
  rw [hunion, Finset.sum_union hdisj]
  have h1 : ∑ P ∈ Finset.univ.filter (fun P : M3 K => IsNilp1 P),
      ((Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent P).card : ℚ) =
      Q K * ((Q K) ^ 3 - 1) * (Q K + 1) * ((Q K) ^ 5 - Q K - Q K * (Q K - 1) * (Q K + 1) ^ 2) := by
    rw [Finset.sum_congr rfl (fun P hP => card_reg_in_cent_nilp (Finset.mem_filter.mp hP).2),
      Finset.sum_const, nsmul_eq_mul, card_isNilp1]
  have h2 : ∑ P ∈ Finset.univ.filter (fun P : M3 K => IsIdem1 P),
      ((Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent P).card : ℚ) =
      (Q K) ^ 3 * ((Q K) ^ 3 - 1) *
        ((Q K) ^ 5 - Q K - (Q K * (Q K - 1) + Q K * (Q K + 1) * ((Q K) ^ 2 - 1))) := by
    rw [Finset.sum_congr rfl (fun P hP => card_reg_in_cent_idem (Finset.mem_filter.mp hP).2),
      Finset.sum_const, nsmul_eq_mul, card_isIdem1]
  rw [h1, h2]

private lemma sum_m_sq_reg :
    ∑ A ∈ Finset.univ.filter (fun A : M3 K => IsRegular A),
      (((Finset.univ.filter fun P : M3 K => IsDeg2 P ∧ P ∈ polySub A).card : ℚ) ^ 2) =
    Q K * (Q K - 1) *
      (Q K * ((Q K) ^ 3 - 1) * (Q K + 1) * ((Q K) ^ 5 - Q K - Q K * (Q K - 1) * (Q K + 1) ^ 2) +
       (Q K) ^ 3 * ((Q K) ^ 3 - 1) *
         ((Q K) ^ 5 - Q K - (Q K * (Q K - 1) + Q K * (Q K + 1) * ((Q K) ^ 2 - 1)))) +
    (Q K) ^ 3 * ((Q K) ^ 3 - 1) * ((Q K) ^ 2 * ((Q K) ^ 2 - 1)) * (Q K * (Q K - 1) * (Q K - 2)) +
    2 * ((Q K) ^ 3 * ((Q K) ^ 3 - 1) * (Q K * ((Q K) ^ 2 - 1)) * (Q K * (Q K - 1) ^ 2)) := by
  let Reg : Finset (M3 K) := Finset.univ.filter fun A => IsRegular A
  let Deg2 : Finset (M3 K) := Finset.univ.filter fun P => IsDeg2 P
  let Nilp : Finset (M3 K) := Finset.univ.filter fun P => IsNilp1 P
  let Idem : Finset (M3 K) := Finset.univ.filter fun P => IsIdem1 P
  -- Rewrite `∑_{A reg} m(A)^2 = ∑_{P₁ deg2} ∑_{P₂ deg2} #{A reg | A ∈ cent P₁ ∩ cent P₂}`
  have hswap :
      ∑ A ∈ Reg, (((Finset.univ.filter fun P : M3 K => IsDeg2 P ∧ P ∈ polySub A).card : ℚ) ^ 2) =
      ∑ P₁ ∈ Deg2, ∑ P₂ ∈ Deg2,
        ((Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent P₁ ∧ A ∈ cent P₂).card : ℚ) := by
    have hL : ∀ A ∈ Reg,
        (((Finset.univ.filter fun P : M3 K => IsDeg2 P ∧ P ∈ polySub A).card : ℚ) ^ 2) =
        ∑ P₁ ∈ Deg2, ∑ P₂ ∈ Deg2, if A ∈ cent P₁ ∧ A ∈ cent P₂ then (1 : ℚ) else 0 := by
      intro A hA
      have hreg : IsRegular A := (Finset.mem_filter.mp hA).2
      have hcard : ((Finset.univ.filter fun P : M3 K => IsDeg2 P ∧ P ∈ polySub A).card : ℚ) =
          ∑ P ∈ Deg2, if A ∈ cent P then (1 : ℚ) else 0 := by
        simp only [Deg2, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
          Finset.sum_filter]
        refine Finset.sum_congr rfl fun P _ => ?_
        have hiff : P ∈ polySub A ↔ A ∈ cent P := by
          rw [← cent_eq_polySub_of_regular hreg]
          change A * P = P * A ↔ P * A = A * P; exact eq_comm
        by_cases hD : IsDeg2 P <;> simp [hD, hiff]
      rw [hcard, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun P₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun P₂ _ => ?_
      by_cases h1 : A ∈ cent P₁ <;> by_cases h2 : A ∈ cent P₂ <;> simp [h1, h2]
    rw [Finset.sum_congr rfl hL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun P₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun P₂ _ => ?_
    simp only [Reg, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ => by by_cases hR : IsRegular A <;> simp [hR]
  rw [hswap]
  -- Split `P₂ ∈ Deg2` into `P₂ ∈ polySub P₁` vs `P₂ ∉ polySub P₁`!
  have hsplit : ∀ P₁ ∈ Deg2,
      ∑ P₂ ∈ Deg2, ((Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent P₁ ∧ A ∈ cent P₂).card : ℚ) =
      Q K * (Q K - 1) * ((Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent P₁).card : ℚ) +
      ∑ P₂ ∈ Deg2.filter (fun P₂ => P₂ ∈ cent P₁ ∧ P₂ ∉ polySub P₁),
        ((Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent P₁ ∧ A ∈ cent P₂).card : ℚ) := by
    intro P₁ hP1
    have hD1 : IsDeg2 P₁ := (Finset.mem_filter.mp hP1).2
    rw [← Finset.sum_filter_add_sum_filter_not Deg2 (fun P₂ => P₂ ∈ polySub P₁)]
    congr 1
    · have heq : Deg2.filter (fun P₂ => P₂ ∈ polySub P₁) =
          Finset.univ.filter (fun P₂ => IsDeg2 P₂ ∧ P₂ ∈ polySub P₁) := by
        ext P₂; simp [Deg2]
      rw [heq]
      have hconst : ∀ P₂ ∈ Finset.univ.filter (fun P₂ : M3 K => IsDeg2 P₂ ∧ P₂ ∈ polySub P₁),
          ((Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent P₁ ∧ A ∈ cent P₂).card : ℚ) =
          ((Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent P₁).card : ℚ) := by
        intro P₂ hP2
        have hP2' := (Finset.mem_filter.mp hP2).2
        have hc := cent_eq_of_mem_polySub hD1 hP2'.1 hP2'.2
        congr 2; ext A; simp [hc]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_deg2_in_polySub hD1]
    · -- For `P₂ ∉ cent P₁`, no regular `A` is in `cent P₁ ∩ cent P₂` (since `P₁, P₂ ∈ cent A = polySub A` commute!)
      rw [← Finset.sum_filter_add_sum_filter_not (Deg2.filter fun P₂ => P₂ ∉ polySub P₁) (fun P₂ => P₂ ∈ cent P₁)]
      have hzero : ∑ P₂ ∈ (Deg2.filter fun P₂ => P₂ ∉ polySub P₁).filter (fun P₂ => P₂ ∉ cent P₁),
          ((Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent P₁ ∧ A ∈ cent P₂).card : ℚ) = 0 := by
        refine Finset.sum_eq_zero fun P₂ hP2 => ?_
        have hnc : P₂ ∉ cent P₁ := (Finset.mem_filter.mp hP2).2
        have hempty : (Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent P₁ ∧ A ∈ cent P₂) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          rintro A _ ⟨hreg, hA1, hA2⟩
          apply hnc
          have hP1A : P₁ ∈ polySub A := by
            rw [← cent_eq_polySub_of_regular hreg]; exact hA1.symm
          have hP2A : P₂ ∈ polySub A := by
            rw [← cent_eq_polySub_of_regular hreg]; exact hA2.symm
          rw [mem_polySub_iff] at hP1A hP2A
          rcases hP1A with ⟨a₁, b₁, c₁, rfl⟩
          rcases hP2A with ⟨a₂, b₂, c₂, rfl⟩
          change (a₁ • 1 + b₁ • A + c₁ • A ^ 2) * (a₂ • 1 + b₂ • A + c₂ • A ^ 2) =
            (a₂ • 1 + b₂ • A + c₂ • A ^ 2) * (a₁ • 1 + b₁ • A + c₁ • A ^ 2)
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, mul_one, one_mul, sq,
            mul_assoc, smul_smul]
          have hmc (r s : K) (M : M3 K) : (r * s) • M = (s * r) • M := by rw [mul_comm]
          rw [hmc a₁ a₂, hmc a₁ b₂, hmc a₁ c₂, hmc b₁ a₂, hmc b₁ b₂, hmc b₁ c₂, hmc c₁ a₂, hmc c₁ b₂, hmc c₁ c₂]
          abel
        rw [hempty, Finset.card_empty, Nat.cast_zero]
      rw [hzero, add_zero]
      refine Finset.sum_congr (by ext P₂; simp [and_comm, and_left_comm]) (fun _ _ => rfl)
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Term 1: `q*(q-1) * ∑_{P₁ deg2} #{A reg | A ∈ cent P₁}`
  have hterm1 : ∑ P₁ ∈ Deg2, ((Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent P₁).card : ℚ) =
      Q K * ((Q K) ^ 3 - 1) * (Q K + 1) * ((Q K) ^ 5 - Q K - Q K * (Q K - 1) * (Q K + 1) ^ 2) +
      (Q K) ^ 3 * ((Q K) ^ 3 - 1) *
        ((Q K) ^ 5 - Q K - (Q K * (Q K - 1) + Q K * (Q K + 1) * ((Q K) ^ 2 - 1))) := by
    have hunion : Deg2 = Nilp ∪ Idem := by ext P; simp [Deg2, Nilp, Idem, isDeg2_iff_isNilp1_or_isIdem1]
    have hdisj : Disjoint Nilp Idem := by
      rw [Finset.disjoint_filter]; intro P _ h1 h2; exact isNilp1_disjoint_isIdem1 ⟨h1, h2⟩
    rw [hunion, Finset.sum_union hdisj,
      Finset.sum_congr rfl (fun P hP => card_reg_in_cent_nilp (Finset.mem_filter.mp hP).2),
      Finset.sum_congr rfl (fun P hP => card_reg_in_cent_idem (Finset.mem_filter.mp hP).2),
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, card_isNilp1, card_isIdem1]
  rw [hterm1]
  -- Term 2: split `(P₁, P₂)` into `(Nilp, Nilp)`, `(Nilp, Idem)`, `(Idem, Nilp)`, `(Idem, Idem)`!
  have hunion : Deg2 = Nilp ∪ Idem := by ext P; simp [Deg2, Nilp, Idem, isDeg2_iff_isNilp1_or_isIdem1]
  have hdisj : Disjoint Nilp Idem := by
    rw [Finset.disjoint_filter]; intro P _ h1 h2; exact isNilp1_disjoint_isIdem1 ⟨h1, h2⟩
  -- For `P₁ ∈ Idem`: split `P₂` into `Idem` and `Nilp`
  have hIdem_sum : ∑ P₁ ∈ Idem, ∑ P₂ ∈ Deg2.filter (fun P₂ => P₂ ∈ cent P₁ ∧ P₂ ∉ polySub P₁),
      ((Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent P₁ ∧ A ∈ cent P₂).card : ℚ) =
      (Q K) ^ 3 * ((Q K) ^ 3 - 1) * ((Q K) ^ 2 * ((Q K) ^ 2 - 1)) * (Q K * (Q K - 1) * (Q K - 2)) +
      (Q K) ^ 3 * ((Q K) ^ 3 - 1) * (Q K * ((Q K) ^ 2 - 1)) * (Q K * (Q K - 1) ^ 2) := by
    have heach : ∀ P₁ ∈ Idem,
        ∑ P₂ ∈ Deg2.filter (fun P₂ => P₂ ∈ cent P₁ ∧ P₂ ∉ polySub P₁),
          ((Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent P₁ ∧ A ∈ cent P₂).card : ℚ) =
        ((Q K) ^ 2 * ((Q K) ^ 2 - 1)) * (Q K * (Q K - 1) * (Q K - 2)) +
        (Q K * ((Q K) ^ 2 - 1)) * (Q K * (Q K - 1) ^ 2) := by
      intro P₁ hP1
      have hI1 : IsIdem1 P₁ := (Finset.mem_filter.mp hP1).2
      have hsp : Deg2.filter (fun P₂ => P₂ ∈ cent P₁ ∧ P₂ ∉ polySub P₁) =
          (Finset.univ.filter fun P₂ => IsIdem1 P₂ ∧ P₂ ∈ cent P₁ ∧ P₂ ∉ polySub P₁) ∪
          (Finset.univ.filter fun P₂ => IsNilp1 P₂ ∧ P₂ ∈ cent P₁ ∧ P₂ ∉ polySub P₁) := by
        ext P₂; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Deg2, isDeg2_iff_isNilp1_or_isIdem1]; tauto
      have hsp_d : Disjoint
          (Finset.univ.filter fun P₂ => IsIdem1 P₂ ∧ P₂ ∈ cent P₁ ∧ P₂ ∉ polySub P₁)
          (Finset.univ.filter fun P₂ => IsNilp1 P₂ ∧ P₂ ∈ cent P₁ ∧ P₂ ∉ polySub P₁) := by
        rw [Finset.disjoint_filter]; intro P₂ _ h1 h2; exact isNilp1_disjoint_isIdem1 ⟨h2.1, h1.1⟩
      rw [hsp, Finset.sum_union hsp_d]
      have hs1 : ∑ P₂ ∈ Finset.univ.filter (fun P₂ : M3 K => IsIdem1 P₂ ∧ P₂ ∈ cent P₁ ∧ P₂ ∉ polySub P₁),
          ((Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent P₁ ∧ A ∈ cent P₂).card : ℚ) =
          ((Q K) ^ 2 * ((Q K) ^ 2 - 1)) * (Q K * (Q K - 1) * (Q K - 2)) := by
        rw [Finset.sum_congr rfl (fun P₂ hP2 => by
              have h := (Finset.mem_filter.mp hP2).2
              exact card_reg_in_cent_inter_idem_idem hI1 h.1 h.2.1 h.2.2),
            Finset.sum_const, nsmul_eq_mul, card_idem1_in_cent_idem_not_poly hI1]
      have hs2 : ∑ P₂ ∈ Finset.univ.filter (fun P₂ : M3 K => IsNilp1 P₂ ∧ P₂ ∈ cent P₁ ∧ P₂ ∉ polySub P₁),
          ((Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent P₁ ∧ A ∈ cent P₂).card : ℚ) =
          (Q K * ((Q K) ^ 2 - 1)) * (Q K * (Q K - 1) ^ 2) := by
        rw [Finset.sum_congr rfl (fun P₂ hP2 => by
              have h := (Finset.mem_filter.mp hP2).2
              exact card_reg_in_cent_inter_idem_nilp hI1 h.1 h.2.1 h.2.2),
            Finset.sum_const, nsmul_eq_mul, card_nilp1_in_cent_idem_not_poly hI1]
      rw [hs1, hs2]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul, card_isIdem1]; ring
  -- For `P₁ ∈ Nilp`: `(Nilp, Nilp)` is 0, and `(Nilp, Idem)` equals `(Idem, Nilp)` by swapping `P₁, P₂`!
  have hNilp_sum : ∑ P₁ ∈ Nilp, ∑ P₂ ∈ Deg2.filter (fun P₂ => P₂ ∈ cent P₁ ∧ P₂ ∉ polySub P₁),
      ((Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent P₁ ∧ A ∈ cent P₂).card : ℚ) =
      (Q K) ^ 3 * ((Q K) ^ 3 - 1) * (Q K * ((Q K) ^ 2 - 1)) * (Q K * (Q K - 1) ^ 2) := by
    have h1 : ∑ P₁ ∈ Nilp, ∑ P₂ ∈ Deg2.filter (fun P₂ => P₂ ∈ cent P₁ ∧ P₂ ∉ polySub P₁),
        ((Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent P₁ ∧ A ∈ cent P₂).card : ℚ) =
        ∑ P₁ ∈ Nilp, ∑ P₂ ∈ Idem,
          if P₂ ∈ cent P₁ ∧ P₂ ∉ polySub P₁ then
            ((Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent P₁ ∧ A ∈ cent P₂).card : ℚ)
          else 0 := by
      refine Finset.sum_congr rfl fun P₁ hP1 => ?_
      have hN1 : IsNilp1 P₁ := (Finset.mem_filter.mp hP1).2
      have hsp : Deg2.filter (fun P₂ => P₂ ∈ cent P₁ ∧ P₂ ∉ polySub P₁) =
          (Finset.univ.filter fun P₂ => IsNilp1 P₂ ∧ P₂ ∈ cent P₁ ∧ P₂ ∉ polySub P₁) ∪
          (Finset.univ.filter fun P₂ => IsIdem1 P₂ ∧ P₂ ∈ cent P₁ ∧ P₂ ∉ polySub P₁) := by
        ext P₂; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Deg2, isDeg2_iff_isNilp1_or_isIdem1]; tauto
      have hsp_d : Disjoint
          (Finset.univ.filter fun P₂ => IsNilp1 P₂ ∧ P₂ ∈ cent P₁ ∧ P₂ ∉ polySub P₁)
          (Finset.univ.filter fun P₂ => IsIdem1 P₂ ∧ P₂ ∈ cent P₁ ∧ P₂ ∉ polySub P₁) := by
        rw [Finset.disjoint_filter]; intro P₂ _ h1 h2; exact isNilp1_disjoint_isIdem1 ⟨h1.1, h2.1⟩
      rw [hsp, Finset.sum_union hsp_d,
        Finset.sum_eq_zero (fun P₂ hP2 => by
          have h := (Finset.mem_filter.mp hP2).2
          exact card_reg_in_cent_inter_nilp_nilp hN1 h.1 h.2.1 h.2.2),
        zero_add, ← Finset.sum_filter]
      refine Finset.sum_congr (by ext P₂; simp [Idem]) (fun _ _ => rfl)
    rw [h1, Finset.sum_comm]
    have h2 : ∀ P₂ ∈ Idem,
        ∑ P₁ ∈ Nilp, (if P₂ ∈ cent P₁ ∧ P₂ ∉ polySub P₁ then
          ((Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent P₁ ∧ A ∈ cent P₂).card : ℚ) else 0) =
        (Q K * ((Q K) ^ 2 - 1)) * (Q K * (Q K - 1) ^ 2) := by
      intro P₂ hP2
      have hI2 : IsIdem1 P₂ := (Finset.mem_filter.mp hP2).2
      have hcond : ∀ P₁ ∈ Nilp, (P₂ ∈ cent P₁ ∧ P₂ ∉ polySub P₁) ↔ (P₁ ∈ cent P₂ ∧ P₁ ∉ polySub P₂) := by
        intro P₁ hP1
        have hN1 : IsNilp1 P₁ := (Finset.mem_filter.mp hP1).2
        have hcomm_iff : P₂ ∈ cent P₁ ↔ P₁ ∈ cent P₂ := by
          change P₁ * P₂ = P₂ * P₁ ↔ P₂ * P₁ = P₁ * P₂; exact eq_comm
        have hnot1 : P₂ ∉ polySub P₁ := by
          intro hmem
          obtain ⟨a, b, rfl⟩ := (mem_polySub_of_isDeg2 (isDeg2_iff_isNilp1_or_isIdem1.mpr (Or.inl hN1)) P₂).mp hmem
          rcases hN1 with ⟨c, u, v, hu, hv, hdot, rfl⟩
          have hb : b ≠ 0 := by
            rintro rfl; simp only [zero_smul, add_zero] at hI2
            exact isScalar_disjoint_isDeg2 ⟨⟨a, rfl⟩, isDeg2_iff_isNilp1_or_isIdem1.mpr (Or.inr hI2)⟩
          have hN2 : IsNilp1 (a • 1 + b • (c • 1 + rankOne u v)) := by
            refine ⟨a + b * c, b • u, v, smul_ne_zero hb hu, hv, ?_, ?_⟩
            · have : dot3 v (b • u) = b * dot3 v u := by
                simp only [dot3, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
              rw [this, hdot, mul_zero]
            · ext i j; simp [rankOne]; ring
          exact isNilp1_disjoint_isIdem1 ⟨hN2, hI2⟩
        have hnot2 : P₁ ∉ polySub P₂ := by
          intro hmem
          obtain ⟨a, b, rfl⟩ := (mem_polySub_of_isDeg2 (isDeg2_iff_isNilp1_or_isIdem1.mpr (Or.inr hI2)) P₁).mp hmem
          rcases hI2 with ⟨c, u, v, hu, hv, hdot, rfl⟩
          have hb : b ≠ 0 := by
            rintro rfl; simp only [zero_smul, add_zero] at hN1
            exact isScalar_disjoint_isDeg2 ⟨⟨a, rfl⟩, isDeg2_iff_isNilp1_or_isIdem1.mpr (Or.inl hN1)⟩
          have hI1 : IsIdem1 (a • 1 + b • (c • 1 + rankOne u v)) := by
            refine ⟨a + b * c, b • u, v, smul_ne_zero hb hu, hv, ?_, ?_⟩
            · have : dot3 v (b • u) = b * dot3 v u := by
                simp only [dot3, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
              rw [this]; exact mul_ne_zero hb hdot
            · ext i j; simp [rankOne]; ring
          exact isNilp1_disjoint_isIdem1 ⟨hN1, hI1⟩
        simp [hcomm_iff, hnot1, hnot2]
      rw [Finset.sum_congr rfl (fun P₁ hP1 => by
        rw [if_congr (hcond P₁ hP1) rfl rfl]), ← Finset.sum_filter]
      have hfilt : Nilp.filter (fun P₁ => P₁ ∈ cent P₂ ∧ P₁ ∉ polySub P₂) =
          Finset.univ.filter (fun P₁ => IsNilp1 P₁ ∧ P₁ ∈ cent P₂ ∧ P₁ ∉ polySub P₂) := by
        ext P₁; simp [Nilp]
      rw [hfilt]
      have heach : ∀ P₁ ∈ Finset.univ.filter (fun P₁ : M3 K => IsNilp1 P₁ ∧ P₁ ∈ cent P₂ ∧ P₁ ∉ polySub P₂),
          ((Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent P₁ ∧ A ∈ cent P₂).card : ℚ) =
          Q K * (Q K - 1) ^ 2 := by
        intro P₁ hP1
        have h := (Finset.mem_filter.mp hP1).2
        have hswapA : (Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent P₁ ∧ A ∈ cent P₂) =
            (Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent P₂ ∧ A ∈ cent P₁) := by
          ext A; simp [and_comm, and_left_comm]
        rw [hswapA, card_reg_in_cent_inter_idem_nilp hI2 h.1 h.2.1 h.2.2]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul, card_nilp1_in_cent_idem_not_poly hI2]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, card_isIdem1]; ring
  have houter := Finset.sum_union
    (f := fun P₁ => ∑ P₂ ∈ Deg2.filter (fun P₂ => P₂ ∈ cent P₁ ∧ P₂ ∉ polySub P₁),
      ((Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent P₁ ∧ A ∈ cent P₂).card : ℚ)) hdisj
  rw [← hunion] at houter
  rw [houter, hNilp_sum, hIdem_sum]; ring

/-- Helper: for regular `A` and `B ∉ polySub A`, the number of `P ∈ polySub A` with `IsDeg2 P ∧ B ∈ cent P`
    is `q * (q - 1)` if `mdim A B = 5`, and `0` otherwise. -/
private lemma card_deg2_witness_of_regular {A : M3 K} (hreg : IsRegular A) {B : M3 K}
    (hBnot : B ∉ polySub A) :
    ((Finset.univ.filter fun P : M3 K => IsDeg2 P ∧ P ∈ polySub A ∧ B ∈ cent P).card : ℚ) =
      if mdim A B = 5 then Q K * (Q K - 1) else 0 := by
  split_ifs with h5
  · obtain ⟨_, P₀, hP0_poly, hP0_deg, hB_P0⟩ := (mdim_regular_eq_five_iff hreg B).mp h5
    have hset : (Finset.univ.filter fun P : M3 K => IsDeg2 P ∧ P ∈ polySub A ∧ B ∈ cent P) =
        (Finset.univ.filter fun P : M3 K => IsDeg2 P ∧ P ∈ polySub P₀) := by
      ext P
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hD, hP_poly, hBP⟩
        refine ⟨hD, ?_⟩
        by_contra hnot
        have hinter := cent_inter_eq_polySub hreg hP0_poly hP_poly hP0_deg hD hnot
        have hmem : B ∈ cent P₀ ⊓ cent P := ⟨hB_P0, hBP⟩
        rw [hinter] at hmem
        exact hBnot hmem
      · rintro ⟨hD, hP_sub⟩
        refine ⟨hD, ?_, ?_⟩
        · obtain ⟨a, b, rfl⟩ := (mem_polySub_of_isDeg2 hP0_deg P).mp hP_sub
          have h1 : (1 : M3 K) ∈ polySub A := by rw [mem_polySub_iff]; exact ⟨1, 0, 0, by simp⟩
          exact (polySub A).add_mem ((polySub A).smul_mem a h1) ((polySub A).smul_mem b hP0_poly)
        · rw [cent_eq_of_mem_polySub hP0_deg hD hP_sub]; exact hB_P0
    rw [hset, card_deg2_in_polySub hP0_deg]
  · have hempty : (Finset.univ.filter fun P : M3 K => IsDeg2 P ∧ P ∈ polySub A ∧ B ∈ cent P) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro P _ ⟨hD, hP_poly, hBP⟩
      exact h5 ((mdim_regular_eq_five_iff hreg B).mpr ⟨hBnot, P, hP_poly, hD, hBP⟩)
    rw [hempty, Finset.card_empty, Nat.cast_zero]

/-- Exact count of pairs `(A reg, B)` with `mdim A B = 5`. -/
private lemma card_reg_d5 :
    ((Finset.univ.filter fun X : M3 K × M3 K => IsRegular X.1 ∧ mdim X.1 X.2 = 5).card : ℚ) *
      (Q K * (Q K - 1)) =
    (Q K * ((Q K) ^ 3 - 1) * (Q K + 1) * ((Q K) ^ 5 - Q K - Q K * (Q K - 1) * (Q K + 1) ^ 2) +
     (Q K) ^ 3 * ((Q K) ^ 3 - 1) *
       ((Q K) ^ 5 - Q K - (Q K * (Q K - 1) + Q K * (Q K + 1) * ((Q K) ^ 2 - 1)))) *
    ((Q K) ^ 5 - (Q K) ^ 3) := by
  let Reg : Finset (M3 K) := Finset.univ.filter fun A => IsRegular A
  have hL : ((Finset.univ.filter fun X : M3 K × M3 K => IsRegular X.1 ∧ mdim X.1 X.2 = 5).card : ℚ) =
      ∑ A ∈ Reg, ((Finset.univ.filter fun B : M3 K => mdim A B = 5).card : ℚ) := by
    have h1 : (Finset.univ.filter fun X : M3 K × M3 K => IsRegular X.1 ∧ mdim X.1 X.2 = 5).filter
        (fun X => X.1 ∈ Reg) =
        Finset.univ.filter fun X : M3 K × M3 K => IsRegular X.1 ∧ mdim X.1 X.2 = 5 :=
      Finset.filter_true_of_mem fun X hX => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hX).2.1⟩
    rw [← h1, ← Finset.sum_card_fiberwise_eq_card_filter
      (s := Finset.univ.filter fun X : M3 K × M3 K => IsRegular X.1 ∧ mdim X.1 X.2 = 5)
      (t := Reg) (g := Prod.fst), Nat.cast_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    congr 1
    refine Finset.card_bij (fun X _ => X.2) ?_ ?_ ?_
    · intro X hX; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢; rw [← hX.2]; exact hX.1.2
    · intro X₁ hX₁ X₂ hX₂ h; simp only [Finset.mem_filter] at hX₁ hX₂; exact Prod.ext (hX₁.2.trans hX₂.2.symm) h
    · intro B hB; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
      exact ⟨(A, B), by simp [(Finset.mem_filter.mp hA).2, hB], rfl⟩
  rw [hL, Finset.sum_mul]
  have heach : ∀ A ∈ Reg,
      ((Finset.univ.filter fun B : M3 K => mdim A B = 5).card : ℚ) * (Q K * (Q K - 1)) =
      ((Finset.univ.filter fun P : M3 K => IsDeg2 P ∧ P ∈ polySub A).card : ℚ) * ((Q K) ^ 5 - (Q K) ^ 3) := by
    intro A hA
    have hreg : IsRegular A := (Finset.mem_filter.mp hA).2
    -- Double-count pairs `(B, P)` with `B ∉ polySub A`, `IsDeg2 P`, `P ∈ polySub A`, `B ∈ cent P`!
    have h1 : ((Finset.univ.filter fun B : M3 K => mdim A B = 5).card : ℚ) * (Q K * (Q K - 1)) =
        ∑ B ∈ Finset.univ.filter (fun B : M3 K => B ∉ polySub A),
          ((Finset.univ.filter fun P : M3 K => IsDeg2 P ∧ P ∈ polySub A ∧ B ∈ cent P).card : ℚ) := by
      rw [Finset.sum_congr rfl (fun B hB => card_deg2_witness_of_regular hreg (Finset.mem_filter.mp hB).2),
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfeq : (Finset.univ.filter fun B : M3 K => mdim A B = 5) =
          (Finset.univ.filter fun B : M3 K => B ∉ polySub A).filter (fun B => mdim A B = 5) := by
        ext B; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h5 => ⟨fun hmem => by have := (mdim_regular_eq_six_iff hreg B).mpr hmem; omega, h5⟩, And.right⟩
      rw [hfeq]
    rw [h1]
    conv_lhs => simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_comm]
    have h2 : ∑ P : M3 K, ∑ B ∈ Finset.univ.filter (fun B : M3 K => B ∉ polySub A),
        (if IsDeg2 P ∧ P ∈ polySub A ∧ B ∈ cent P then (1 : ℚ) else 0) =
        ∑ P ∈ Finset.univ.filter (fun P : M3 K => IsDeg2 P ∧ P ∈ polySub A),
          ((Finset.univ.filter fun B : M3 K => B ∈ cent P ∧ B ∉ polySub A).card : ℚ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun P _ => ?_
      by_cases hP : IsDeg2 P ∧ P ∈ polySub A
      · simp only [hP, true_and, ↓reduceIte, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
          Nat.cast_one, Nat.cast_zero]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun B _ => by by_cases hB : B ∉ polySub A <;> simp [hB, and_comm]
      · simp only [hP, ↓reduceIte]
        exact Finset.sum_eq_zero fun B _ => by
          simp [show ¬ (IsDeg2 P ∧ P ∈ polySub A ∧ B ∈ cent P) from fun h => hP ⟨h.1, h.2.1⟩]
    rw [h2]
    have h3 : ∀ P ∈ Finset.univ.filter (fun P : M3 K => IsDeg2 P ∧ P ∈ polySub A),
        ((Finset.univ.filter fun B : M3 K => B ∈ cent P ∧ B ∉ polySub A).card : ℚ) =
        (Q K) ^ 5 - (Q K) ^ 3 := by
      intro P hP
      have hP' := (Finset.mem_filter.mp hP).2
      have hsub : polySub A ≤ cent P := by
        intro B hB
        rw [mem_polySub_iff] at hB
        have hP'' := hP'.2; rw [mem_polySub_iff] at hP''
        rcases hB with ⟨a₁, b₁, c₁, rfl⟩
        rcases hP'' with ⟨a₂, b₂, c₂, rfl⟩
        change (a₂ • 1 + b₂ • A + c₂ • A ^ 2) * (a₁ • 1 + b₁ • A + c₁ • A ^ 2) =
          (a₁ • 1 + b₁ • A + c₁ • A ^ 2) * (a₂ • 1 + b₂ • A + c₂ • A ^ 2)
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, mul_one, one_mul, sq,
          mul_assoc, smul_smul]
        have hmc (r s : K) (M : M3 K) : (r * s) • M = (s * r) • M := by rw [mul_comm]
        rw [hmc a₂ a₁, hmc a₂ b₁, hmc a₂ c₁, hmc b₂ a₁, hmc b₂ b₁, hmc b₂ c₁, hmc c₂ a₁, hmc c₂ b₁, hmc c₂ c₁]
        abel
      have hunion : (Finset.univ.filter fun B : M3 K => B ∈ cent P) =
          (Finset.univ.filter fun B : M3 K => B ∈ polySub A) ∪
          (Finset.univ.filter fun B : M3 K => B ∈ cent P ∧ B ∉ polySub A) := by
        ext B; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · intro hC; by_cases hB : B ∈ polySub A; exact Or.inl hB; exact Or.inr ⟨hC, hB⟩
        · rintro (hB | ⟨hC, _⟩); exact hsub hB; exact hC
      have hdisj : Disjoint (Finset.univ.filter fun B : M3 K => B ∈ polySub A)
          (Finset.univ.filter fun B : M3 K => B ∈ cent P ∧ B ∉ polySub A) := by
        rw [Finset.disjoint_filter]; intro B _ h1 h2; exact h2.2 h1
      have hcard := congrArg (fun s : Finset (M3 K) => (s.card : ℚ)) hunion
      have hfin : Module.finrank K (polySub A) = 3 := by
        rw [← cent_eq_polySub_of_regular hreg, finrank_cent_of_regular hreg]
      rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add, card_filter_submodule (cent P),
        finrank_cent_of_isDeg2 hP'.1, card_filter_submodule (polySub A), hfin] at hcard
      linear_combination hcard.symm
    rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl heach, ← Finset.sum_mul, sum_m_reg]

/-- Exact count of pairs `(A reg, B deg2)` with `mdim A B = 5`. -/
private lemma card_reg_d5_deg2 :
    ((Finset.univ.filter fun X : M3 K × M3 K => IsRegular X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 5).card : ℚ) *
      (Q K * (Q K - 1)) =
    Q K * ((Q K) ^ 3 - 1) * (Q K + 1) * ((Q K) ^ 5 - Q K - Q K * (Q K - 1) * (Q K + 1) ^ 2) *
      (Q K * (Q K - 1) * (Q K + 1) ^ 2) +
    (Q K) ^ 3 * ((Q K) ^ 3 - 1) *
      ((Q K) ^ 5 - Q K - (Q K * (Q K - 1) + Q K * (Q K + 1) * ((Q K) ^ 2 - 1))) *
      (Q K * (Q K - 1) + Q K * (Q K + 1) * ((Q K) ^ 2 - 1)) -
    (Q K * (Q K - 1) *
      (Q K * ((Q K) ^ 3 - 1) * (Q K + 1) * ((Q K) ^ 5 - Q K - Q K * (Q K - 1) * (Q K + 1) ^ 2) +
       (Q K) ^ 3 * ((Q K) ^ 3 - 1) *
         ((Q K) ^ 5 - Q K - (Q K * (Q K - 1) + Q K * (Q K + 1) * ((Q K) ^ 2 - 1)))) +
     (Q K) ^ 3 * ((Q K) ^ 3 - 1) * ((Q K) ^ 2 * ((Q K) ^ 2 - 1)) * (Q K * (Q K - 1) * (Q K - 2)) +
     2 * ((Q K) ^ 3 * ((Q K) ^ 3 - 1) * (Q K * ((Q K) ^ 2 - 1)) * (Q K * (Q K - 1) ^ 2))) := by
  let Reg : Finset (M3 K) := Finset.univ.filter fun A => IsRegular A
  have hL : ((Finset.univ.filter fun X : M3 K × M3 K => IsRegular X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 5).card : ℚ) =
      ∑ A ∈ Reg, ((Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ mdim A B = 5).card : ℚ) := by
    have h1 : (Finset.univ.filter fun X : M3 K × M3 K => IsRegular X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 5).filter
        (fun X => X.1 ∈ Reg) =
        Finset.univ.filter fun X : M3 K × M3 K => IsRegular X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 5 :=
      Finset.filter_true_of_mem fun X hX => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hX).2.1⟩
    rw [← h1, ← Finset.sum_card_fiberwise_eq_card_filter
      (s := Finset.univ.filter fun X : M3 K × M3 K => IsRegular X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 5)
      (t := Reg) (g := Prod.fst), Nat.cast_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    congr 1
    refine Finset.card_bij (fun X _ => X.2) ?_ ?_ ?_
    · intro X hX; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢; rw [← hX.2]; exact hX.1.2
    · intro X₁ hX₁ X₂ hX₂ h; simp only [Finset.mem_filter] at hX₁ hX₂; exact Prod.ext (hX₁.2.trans hX₂.2.symm) h
    · intro B hB; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
      exact ⟨(A, B), by simp [(Finset.mem_filter.mp hA).2, hB], rfl⟩
  rw [hL, Finset.sum_mul]
  have heach : ∀ A ∈ Reg,
      ((Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ mdim A B = 5).card : ℚ) * (Q K * (Q K - 1)) =
      (∑ P ∈ Finset.univ.filter (fun P : M3 K => IsDeg2 P ∧ P ∈ polySub A),
        ((Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ B ∈ cent P).card : ℚ)) -
      (((Finset.univ.filter fun P : M3 K => IsDeg2 P ∧ P ∈ polySub A).card : ℚ) ^ 2) := by
    intro A hA
    have hreg : IsRegular A := (Finset.mem_filter.mp hA).2
    have h1 : ((Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ mdim A B = 5).card : ℚ) * (Q K * (Q K - 1)) =
        ∑ B ∈ Finset.univ.filter (fun B : M3 K => IsDeg2 B ∧ B ∉ polySub A),
          ((Finset.univ.filter fun P : M3 K => IsDeg2 P ∧ P ∈ polySub A ∧ B ∈ cent P).card : ℚ) := by
      rw [Finset.sum_congr rfl (fun B hB => card_deg2_witness_of_regular hreg (Finset.mem_filter.mp hB).2.2),
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfeq : (Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ mdim A B = 5) =
          (Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ B ∉ polySub A).filter (fun B => mdim A B = 5) := by
        ext B; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hD, h5⟩ => ⟨⟨hD, fun hmem => by have := (mdim_regular_eq_six_iff hreg B).mpr hmem; omega⟩, h5⟩,
          fun ⟨⟨hD, _⟩, h5⟩ => ⟨hD, h5⟩⟩
      rw [hfeq]
    rw [h1]
    conv_lhs => simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_comm]
    have h2 : ∑ P : M3 K, ∑ B ∈ Finset.univ.filter (fun B : M3 K => IsDeg2 B ∧ B ∉ polySub A),
        (if IsDeg2 P ∧ P ∈ polySub A ∧ B ∈ cent P then (1 : ℚ) else 0) =
        ∑ P ∈ Finset.univ.filter (fun P : M3 K => IsDeg2 P ∧ P ∈ polySub A),
          ((Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ B ∈ cent P ∧ B ∉ polySub A).card : ℚ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun P _ => ?_
      by_cases hP : IsDeg2 P ∧ P ∈ polySub A
      · simp only [hP, true_and, ↓reduceIte, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
          Nat.cast_one, Nat.cast_zero]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun B _ => by
          by_cases hBd : IsDeg2 B <;> by_cases hBn : B ∉ polySub A <;> simp [hBd, hBn]
      · simp only [hP, ↓reduceIte]
        exact Finset.sum_eq_zero fun B _ => by
          simp [show ¬ (IsDeg2 P ∧ P ∈ polySub A ∧ B ∈ cent P) from fun h => hP ⟨h.1, h.2.1⟩]
    rw [h2]
    have h3 : ∀ P ∈ Finset.univ.filter (fun P : M3 K => IsDeg2 P ∧ P ∈ polySub A),
        ((Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ B ∈ cent P ∧ B ∉ polySub A).card : ℚ) =
        ((Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ B ∈ cent P).card : ℚ) -
        ((Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ B ∈ polySub A).card : ℚ) := by
      intro P hP
      have hP' := (Finset.mem_filter.mp hP).2
      have hsub : polySub A ≤ cent P := by
        intro B hB
        rw [mem_polySub_iff] at hB
        have hP'' := hP'.2; rw [mem_polySub_iff] at hP''
        rcases hB with ⟨a₁, b₁, c₁, rfl⟩
        rcases hP'' with ⟨a₂, b₂, c₂, rfl⟩
        change (a₂ • 1 + b₂ • A + c₂ • A ^ 2) * (a₁ • 1 + b₁ • A + c₁ • A ^ 2) =
          (a₁ • 1 + b₁ • A + c₁ • A ^ 2) * (a₂ • 1 + b₂ • A + c₂ • A ^ 2)
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, mul_one, one_mul, sq,
          mul_assoc, smul_smul]
        have hmc (r s : K) (M : M3 K) : (r * s) • M = (s * r) • M := by rw [mul_comm]
        rw [hmc a₂ a₁, hmc a₂ b₁, hmc a₂ c₁, hmc b₂ a₁, hmc b₂ b₁, hmc b₂ c₁, hmc c₂ a₁, hmc c₂ b₁, hmc c₂ c₁]
        abel
      have hunion : (Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ B ∈ cent P) =
          (Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ B ∈ polySub A) ∪
          (Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ B ∈ cent P ∧ B ∉ polySub A) := by
        ext B; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨hD, hC⟩; by_cases hB : B ∈ polySub A; exact Or.inl ⟨hD, hB⟩; exact Or.inr ⟨hD, hC, hB⟩
        · rintro (⟨hD, hB⟩ | ⟨hD, hC, _⟩); exact ⟨hD, hsub hB⟩; exact ⟨hD, hC⟩
      have hdisj : Disjoint (Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ B ∈ polySub A)
          (Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ B ∈ cent P ∧ B ∉ polySub A) := by
        rw [Finset.disjoint_filter]; intro B _ h1 h2; exact h2.2.2 h1.2
      have hcard := congrArg (fun s : Finset (M3 K) => (s.card : ℚ)) hunion
      rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add] at hcard
      linear_combination hcard.symm
    rw [Finset.sum_congr rfl h3, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sq]
  rw [Finset.sum_congr rfl heach, Finset.sum_sub_distrib, sum_m_sq_reg]
  congr 1
  -- Swap `∑_{A reg} ∑_{P deg2, P ∈ polySub A} deg2_in_Z(P) = ∑_{P deg2} reg_in_Z(P) * deg2_in_Z(P)`!
  have hswap :
      ∑ A ∈ Reg, ∑ P ∈ Finset.univ.filter (fun P : M3 K => IsDeg2 P ∧ P ∈ polySub A),
        ((Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ B ∈ cent P).card : ℚ) =
      ∑ P ∈ Finset.univ.filter (fun P : M3 K => IsDeg2 P),
        ((Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent P).card : ℚ) *
        ((Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ B ∈ cent P).card : ℚ) := by
    have hL' : ∀ A ∈ Reg,
        ∑ P ∈ Finset.univ.filter (fun P : M3 K => IsDeg2 P ∧ P ∈ polySub A),
          ((Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ B ∈ cent P).card : ℚ) =
        ∑ P ∈ Finset.univ.filter (fun P : M3 K => IsDeg2 P),
          if A ∈ cent P then ((Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ B ∈ cent P).card : ℚ) else 0 := by
      intro A hA
      have hreg : IsRegular A := (Finset.mem_filter.mp hA).2
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun P _ => ?_
      have hiff : P ∈ polySub A ↔ A ∈ cent P := by
        rw [← cent_eq_polySub_of_regular hreg]
        change A * P = P * A ↔ P * A = A * P; exact eq_comm
      by_cases hD : IsDeg2 P <;> simp [hD, hiff]
    rw [Finset.sum_congr rfl hL', Finset.sum_comm]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfeq : Reg.filter (fun A => A ∈ cent P) = Finset.univ.filter (fun A : M3 K => IsRegular A ∧ A ∈ cent P) := by
      ext A; simp [Reg]
    rw [hfeq]
  rw [hswap]
  have hunion : (Finset.univ.filter fun P : M3 K => IsDeg2 P) =
      (Finset.univ.filter fun P : M3 K => IsNilp1 P) ∪
      (Finset.univ.filter fun P : M3 K => IsIdem1 P) := by
    ext P; simp [isDeg2_iff_isNilp1_or_isIdem1]
  have hdisj : Disjoint (Finset.univ.filter fun P : M3 K => IsNilp1 P)
      (Finset.univ.filter fun P : M3 K => IsIdem1 P) := by
    rw [Finset.disjoint_filter]; intro P _ h1 h2; exact isNilp1_disjoint_isIdem1 ⟨h1, h2⟩
  rw [hunion, Finset.sum_union hdisj]
  have h1 : ∑ P ∈ Finset.univ.filter (fun P : M3 K => IsNilp1 P),
      ((Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent P).card : ℚ) *
      ((Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ B ∈ cent P).card : ℚ) =
      Q K * ((Q K) ^ 3 - 1) * (Q K + 1) * ((Q K) ^ 5 - Q K - Q K * (Q K - 1) * (Q K + 1) ^ 2) *
        (Q K * (Q K - 1) * (Q K + 1) ^ 2) := by
    rw [Finset.sum_congr rfl (fun P hP => by
      have h := (Finset.mem_filter.mp hP).2
      rw [card_reg_in_cent_nilp h, card_deg2_in_cent_nilp h]),
      Finset.sum_const, nsmul_eq_mul, card_isNilp1]; ring
  have h2 : ∑ P ∈ Finset.univ.filter (fun P : M3 K => IsIdem1 P),
      ((Finset.univ.filter fun A : M3 K => IsRegular A ∧ A ∈ cent P).card : ℚ) *
      ((Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ B ∈ cent P).card : ℚ) =
      (Q K) ^ 3 * ((Q K) ^ 3 - 1) *
        ((Q K) ^ 5 - Q K - (Q K * (Q K - 1) + Q K * (Q K + 1) * ((Q K) ^ 2 - 1))) *
        (Q K * (Q K - 1) + Q K * (Q K + 1) * ((Q K) ^ 2 - 1)) := by
    rw [Finset.sum_congr rfl (fun P hP => by
      have h := (Finset.mem_filter.mp hP).2
      rw [card_reg_in_cent_idem h, card_deg2_in_cent_idem h]),
      Finset.sum_const, nsmul_eq_mul, card_isIdem1]; ring
  rw [h1, h2]

/-- Exact `q`-to-1 bijection for `d = 4` when `A` is regular! -/
private lemma card_reg_d4_fiber {A : M3 K} (hreg : IsRegular A) :
    ((Finset.univ.filter fun B : M3 K => mdim A B = 4).card : ℚ) =
      Q K * ((Finset.univ.filter fun M : M3 K => IsDeg2 M ∧ mdim A M = 4).card : ℚ) := by
  have hbij : (Finset.univ.filter fun B : M3 K => mdim A B = 4).card =
      ((Finset.univ : Finset K) ×ˢ (Finset.univ.filter fun M : M3 K => IsDeg2 M ∧ mdim A M = 4)).card := by
    symm
    refine Finset.card_bij (fun p _ => p.2 + p.1 • A) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hp ⊢
      rw [mdim_regular_add_smul hreg, hp.2]
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hp₁ hp₂
      let B := p₁.2 + p₁.1 • A
      have hB4 : mdim A B = 4 := by dsimp [B]; rw [mdim_regular_add_smul hreg, hp₁.2]
      obtain ⟨_, β₀, _, huniq⟩ := (mdim_regular_eq_four_iff hreg B).mp hB4
      have hβ1 : p₁.1 = β₀ := huniq p₁.1 (by dsimp [B]; simpa using hp₁.1)
      have hβ2 : p₂.1 = β₀ := huniq p₂.1 (by
        dsimp only
        have : B - p₂.1 • A = p₂.2 := by dsimp [B]; rw [heq]; abel
        rw [this]; exact hp₂.1)
      have hβ : p₁.1 = p₂.1 := hβ1.trans hβ2.symm
      have hM : p₁.2 = p₂.2 := by
        rw [hβ] at heq; exact add_right_cancel heq
      exact Prod.ext hβ hM
    · intro B hB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
      obtain ⟨_, β, hM_deg, _⟩ := (mdim_regular_eq_four_iff hreg B).mp hB
      have hM4 : mdim A (B - β • A) = 4 := by
        have : B - β • A = B + (-β) • A := by rw [neg_smul, sub_eq_add_neg]
        rw [this, mdim_regular_add_smul hreg, hB]
      refine ⟨(β, B - β • A), ?_, by rw [sub_add_cancel]⟩
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨hM_deg, hM4⟩
  rw [hbij, Finset.card_product, Finset.card_univ, Nat.cast_mul]

/-- Now assemble all 7 exact strata counts in `ℚ`! -/
theorem strata_card_eq (k : ℕ) (hk : k ∈ ({3, 4, 5, 6, 8, 10, 18} : Finset ℕ)) :
    ((Finset.univ.filter fun X : M3 K × M3 K => mdim X.1 X.2 = k).card : ℚ) =
    match k with
    | 3 => (Q K)^18 - (Q K)^16 - 2*(Q K)^15 - 2*(Q K)^14 + 2*(Q K)^13 + 4*(Q K)^12 + 3*(Q K)^11 - 2*(Q K)^10 - 4*(Q K)^9 - (Q K)^8 + (Q K)^7 + (Q K)^6
    | 4 => (Q K)^16 + 2*(Q K)^15 + (Q K)^14 - 4*(Q K)^13 - 7*(Q K)^12 - (Q K)^11 + 6*(Q K)^10 + 6*(Q K)^9 - 3*(Q K)^7 - (Q K)^6
    | 5 => (Q K)^14 + 2*(Q K)^13 + 2*(Q K)^12 - 3*(Q K)^11 - 8*(Q K)^10 - 4*(Q K)^9 + 5*(Q K)^8 + 8*(Q K)^7 + 2*(Q K)^6 - 3*(Q K)^5 - 2*(Q K)^4
    | 6 => (Q K)^12 + (Q K)^11 + 2*(Q K)^10 - 5*(Q K)^8 - 4*(Q K)^7 + 3*(Q K)^5 + 2*(Q K)^4
    | 8 => 2*(Q K)^10 + 2*(Q K)^9 - 4*(Q K)^7 - 4*(Q K)^6 + 2*(Q K)^4 + 2*(Q K)^3
    | 10 => (Q K)^8 + 2*(Q K)^7 + 2*(Q K)^6 - 2*(Q K)^4 - 2*(Q K)^3 - (Q K)^2
    | 18 => (Q K)^2
    | _ => 0 := by
  let q : ℚ := Q K
  have hq0 : q ≠ 0 := Q_ne_zero (K := K)
  have hq1 : q - 1 ≠ 0 := Q_sub_one_ne_zero (K := K)
  have hq01 : q * (q - 1) ≠ 0 := mul_ne_zero hq0 hq1
  -- Partition helper: split `X : M3 K × M3 K` by `(A scalar, A deg2, A reg)`
  have hpartA (P : M3 K × M3 K → Prop) [DecidablePred P] :
      ((Finset.univ.filter P).card : ℚ) =
      ((Finset.univ.filter fun X : M3 K × M3 K => IsScalar X.1 ∧ P X).card : ℚ) +
      ((Finset.univ.filter fun X : M3 K × M3 K => IsDeg2 X.1 ∧ P X).card : ℚ) +
      ((Finset.univ.filter fun X : M3 K × M3 K => IsRegular X.1 ∧ P X).card : ℚ) := by
    have hunion : (Finset.univ.filter P) =
        (Finset.univ.filter fun X => IsScalar X.1 ∧ P X) ∪
        ((Finset.univ.filter fun X => IsDeg2 X.1 ∧ P X) ∪
         (Finset.univ.filter fun X => IsRegular X.1 ∧ P X)) := by
      ext X; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases h1 : IsScalar X.1 <;> by_cases h2 : IsDeg2 X.1 <;> simp [IsRegular, h1, h2]
    have hd1 : Disjoint (Finset.univ.filter fun X : M3 K × M3 K => IsScalar X.1 ∧ P X)
        ((Finset.univ.filter fun X : M3 K × M3 K => IsDeg2 X.1 ∧ P X) ∪
         (Finset.univ.filter fun X : M3 K × M3 K => IsRegular X.1 ∧ P X)) := by
      rw [Finset.disjoint_union_right]
      exact ⟨Finset.disjoint_filter.mpr fun X _ h1 h2 => isScalar_disjoint_isDeg2 ⟨h1.1, h2.1⟩,
        Finset.disjoint_filter.mpr fun X _ h1 h2 => h2.1.1 h1.1⟩
    have hd2 : Disjoint (Finset.univ.filter fun X : M3 K × M3 K => IsDeg2 X.1 ∧ P X)
        (Finset.univ.filter fun X : M3 K × M3 K => IsRegular X.1 ∧ P X) :=
      Finset.disjoint_filter.mpr fun X _ h1 h2 => h2.1.2 h1.1
    rw [hunion, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
      Nat.cast_add, Nat.cast_add]; ring
  -- Symmetry helper: `#{ (A, B) | P A ∧ Q B ∧ mdim A B = m } = #{ (A, B) | Q A ∧ P B ∧ mdim A B = m }`
  have hsymm (P Q : M3 K → Prop) (m : ℕ) :
      ((Finset.univ.filter fun X : M3 K × M3 K => P X.1 ∧ Q X.2 ∧ mdim X.1 X.2 = m).card : ℚ) =
      ((Finset.univ.filter fun X : M3 K × M3 K => Q X.1 ∧ P X.2 ∧ mdim X.1 X.2 = m).card : ℚ) := by
    congr 1
    refine Finset.card_bij (fun X _ => (X.2, X.1)) ?_ ?_ ?_
    · intro X hX; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
      exact ⟨hX.2.1, hX.1, by rw [mdim_symm]; exact hX.2.2⟩
    · intro X₁ _ X₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro X hX; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX
      exact ⟨(X.2, X.1), by simp [hX.2.1, hX.1, mdim_symm, hX.2.2], rfl⟩
  -- Fiber sum helper for product filters
  have hfib_sum (P : M3 K → Prop) (R : M3 K → M3 K → Prop) [DecidablePred P]
      [∀ A, DecidablePred (R A)] [DecidablePred fun X : M3 K × M3 K => P X.1 ∧ R X.1 X.2] :
      ((Finset.univ.filter fun X : M3 K × M3 K => P X.1 ∧ R X.1 X.2).card : ℚ) =
      ∑ A ∈ Finset.univ.filter P, ((Finset.univ.filter fun B : M3 K => R A B).card : ℚ) := by
    have h1 : (Finset.univ.filter fun X : M3 K × M3 K => P X.1 ∧ R X.1 X.2).filter
        (fun X => X.1 ∈ Finset.univ.filter P) =
        Finset.univ.filter fun X : M3 K × M3 K => P X.1 ∧ R X.1 X.2 :=
      Finset.filter_true_of_mem fun X hX => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hX).2.1⟩
    rw [← h1, ← Finset.sum_card_fiberwise_eq_card_filter
      (s := Finset.univ.filter fun X : M3 K × M3 K => P X.1 ∧ R X.1 X.2)
      (t := Finset.univ.filter P) (g := Prod.fst), Nat.cast_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    congr 1
    refine Finset.card_bij (fun X _ => X.2) ?_ ?_ ?_
    · intro X hX; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢; rw [← hX.2]; exact hX.1.2
    · intro X₁ hX₁ X₂ hX₂ h; simp only [Finset.mem_filter] at hX₁ hX₂; exact Prod.ext (hX₁.2.trans hX₂.2.symm) h
    · intro B hB; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
      exact ⟨(A, B), by simp [(Finset.mem_filter.mp hA).2, hB], rfl⟩
  -- Helper: for `IsScalar A`, `mdim A B = 18 ↔ IsScalar B`, `= 10 ↔ IsDeg2 B`, `= 6 ↔ IsRegular B`
  have hscal_mdim {A : M3 K} (hAs : IsScalar A) (B : M3 K) :
      (mdim A B = 18 ↔ IsScalar B) ∧ (mdim A B = 10 ↔ IsDeg2 B) ∧ (mdim A B = 6 ↔ IsRegular B) ∧
      mdim A B ≠ 8 ∧ mdim A B ≠ 5 ∧ mdim A B ≠ 4 := by
    rcases hAs with ⟨c, rfl⟩
    rw [mdim_scalar_left]
    by_cases hBs : IsScalar B
    · rw [finrank_cent_of_isScalar hBs]
      refine ⟨by simp [hBs], ⟨fun h => by omega, fun h => False.elim (isScalar_disjoint_isDeg2 ⟨hBs, h⟩)⟩,
        by simp [IsRegular, hBs], by decide, by decide, by decide⟩
    · by_cases hBd : IsDeg2 B
      · rw [finrank_cent_of_isDeg2 hBd]
        refine ⟨by simp [hBs], by simp [hBd], by simp [IsRegular, hBd], by decide, by decide, by decide⟩
      · have hBr : IsRegular B := ⟨hBs, hBd⟩
        rw [finrank_cent_of_regular hBr]
        refine ⟨by simp [hBs], by simp [hBd], by simp [hBr], by decide, by decide, by decide⟩
  -- Compute C18, C10, C8, C6, C5, C4 first, then C3 by subtraction from q^18!
  have hC18 : ((Finset.univ.filter fun X : M3 K × M3 K => mdim X.1 X.2 = 18).card : ℚ) = q ^ 2 := by
    have hset : (Finset.univ.filter fun X : M3 K × M3 K => mdim X.1 X.2 = 18) =
        (Finset.univ.filter fun A : M3 K => IsScalar A) ×ˢ (Finset.univ.filter fun B : M3 K => IsScalar B) := by
      ext ⟨A, B⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
      constructor
      · intro h18
        by_cases hAs : IsScalar A
        · exact ⟨hAs, (hscal_mdim hAs B).1.mp h18⟩
        · by_cases hAd : IsDeg2 A
          · by_cases hBs : IsScalar B
            · rw [mdim_symm] at h18; exact False.elim (isScalar_disjoint_isDeg2 ⟨(hscal_mdim hBs A).1.mp h18, hAd⟩)
            · by_cases hBd : IsDeg2 B
              · rcases hAd with ⟨c₁, u₁, v₁, hu₁, hv₁, rfl⟩
                rcases hBd with ⟨c₂, u₂, v₂, hu₂, hv₂, rfl⟩
                rw [add_comm (c₁ • 1), mdim_add_scalar_left, add_comm (c₂ • 1), mdim_add_scalar_right] at h18
                by_cases hpu : Parallel u₁ u₂
                · by_cases hpv : Parallel v₁ v₂
                  · rw [mdim_rankOne_parallel_both hu₁ hv₁ hpu hpv] at h18; omega
                  · rcases hpu with ⟨a, ha, rfl⟩
                    have hB' : rankOne (a • u₁) v₂ = a • rankOne u₁ v₂ := by ext i j; simp [rankOne]; ring
                    rw [hB', mdim_symm, mdim_smul_left ha, mdim_symm,
                      mdim_rankOne_parallel_u hu₁ hv₁ hv₂ hpv] at h18; omega
                · by_cases hpv : Parallel v₁ v₂
                  · rcases hpv with ⟨b, hb, rfl⟩
                    have hB' : rankOne u₂ (b • v₁) = b • rankOne u₂ v₁ := by ext i j; simp [rankOne]; ring
                    rw [hB', mdim_symm, mdim_smul_left hb, mdim_symm,
                      mdim_rankOne_parallel_v hu₁ hu₂ hv₁ hpu] at h18; omega
                  · rw [mdim_rankOne_nonparallel hu₁ hv₁ hu₂ hv₂ hpu hpv] at h18
                    split_ifs at h18 <;> omega
              · rw [mdim_symm] at h18
                have h := mdim_regular_mem ⟨hBs, hBd⟩ A
                simp only [Finset.mem_insert, Finset.mem_singleton] at h
                rcases h with h | h | h | h <;> omega
          · have h := mdim_regular_mem ⟨hAs, hAd⟩ B
            simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with h | h | h | h <;> omega
      · rintro ⟨hAs, hBs⟩; exact (hscal_mdim hAs B).1.mpr hBs
    rw [hset, Finset.card_product, Nat.cast_mul, card_isScalar]; ring
  have hC10 : ((Finset.univ.filter fun X : M3 K × M3 K => mdim X.1 X.2 = 10).card : ℚ) =
      q^8 + 2*q^7 + 2*q^6 - 2*q^4 - 2*q^3 - q^2 := by
    rw [hpartA]
    have h1 : ((Finset.univ.filter fun X : M3 K × M3 K => IsScalar X.1 ∧ mdim X.1 X.2 = 10).card : ℚ) =
        q * (q * (q ^ 3 - 1) * (q ^ 2 + q + 1)) := by
      rw [hfib_sum IsScalar (fun A B => mdim A B = 10)]
      have heach : ∀ A ∈ Finset.univ.filter (fun A : M3 K => IsScalar A),
          ((Finset.univ.filter fun B : M3 K => mdim A B = 10).card : ℚ) =
          q * (q ^ 3 - 1) * (q ^ 2 + q + 1) := fun A hA => by
        have hset : (Finset.univ.filter fun B : M3 K => mdim A B = 10) =
            Finset.univ.filter fun B : M3 K => IsDeg2 B := by
          ext B; simp [(hscal_mdim (Finset.mem_filter.mp hA).2 B).2.1]
        rw [hset, card_isDeg2]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul, card_isScalar]
    have h2 : ((Finset.univ.filter fun X : M3 K × M3 K => IsDeg2 X.1 ∧ mdim X.1 X.2 = 10).card : ℚ) =
        (q * (q ^ 3 - 1) * (q ^ 2 + q + 1)) * (q + q * (q - 1)) := by
      rw [hfib_sum IsDeg2 (fun A B => mdim A B = 10)]
      have heach : ∀ A ∈ Finset.univ.filter (fun A : M3 K => IsDeg2 A),
          ((Finset.univ.filter fun B : M3 K => mdim A B = 10).card : ℚ) = q + q * (q - 1) := by
        intro A hA
        have hAd : IsDeg2 A := (Finset.mem_filter.mp hA).2
        have hunion : (Finset.univ.filter fun B : M3 K => mdim A B = 10) =
            (Finset.univ.filter fun B : M3 K => IsScalar B) ∪
            (Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ B ∈ polySub A) := by
          ext B; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          constructor
          · intro h10
            by_cases hBs : IsScalar B; · exact Or.inl hBs
            by_cases hBd : IsDeg2 B
            · right; rcases hAd with ⟨c₁, u₁, v₁, hu₁, hv₁, rfl⟩
              exact ⟨hBd, (mdim_deg2_eq_ten_iff hu₁ hv₁ hBd).mp h10⟩
            · rw [mdim_symm] at h10
              have h := mdim_regular_mem ⟨hBs, hBd⟩ A
              simp only [Finset.mem_insert, Finset.mem_singleton] at h
              rcases h with h | h | h | h <;> omega
          · rintro (hBs | ⟨hBd, hpoly⟩)
            · rw [mdim_symm]; exact (hscal_mdim hBs A).2.1.mpr hAd
            · rcases hAd with ⟨c₁, u₁, v₁, hu₁, hv₁, rfl⟩
              exact (mdim_deg2_eq_ten_iff hu₁ hv₁ hBd).mpr hpoly
        have hdisj : Disjoint (Finset.univ.filter fun B : M3 K => IsScalar B)
            (Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ B ∈ polySub A) :=
          Finset.disjoint_filter.mpr fun B _ h1 h2 => isScalar_disjoint_isDeg2 ⟨h1, h2.1⟩
        rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add, card_isScalar,
          card_deg2_in_polySub hAd]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul, card_isDeg2]
    have h3 : ((Finset.univ.filter fun X : M3 K × M3 K => IsRegular X.1 ∧ mdim X.1 X.2 = 10).card : ℚ) = 0 := by
      have hempty : (Finset.univ.filter fun X : M3 K × M3 K => IsRegular X.1 ∧ mdim X.1 X.2 = 10) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro ⟨A, B⟩ _ ⟨hreg, h10⟩
        dsimp only at hreg h10
        have h := mdim_regular_mem hreg B
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h | h <;> omega
      rw [hempty, Finset.card_empty, Nat.cast_zero]
    rw [h1, h2, h3]; ring
  have hC8 : ((Finset.univ.filter fun X : M3 K × M3 K => mdim X.1 X.2 = 8).card : ℚ) =
      2*q^10 + 2*q^9 - 4*q^7 - 4*q^6 + 2*q^4 + 2*q^3 := by
    rw [hpartA]
    have h1 : ((Finset.univ.filter fun X : M3 K × M3 K => IsScalar X.1 ∧ mdim X.1 X.2 = 8).card : ℚ) = 0 := by
      have hempty : (Finset.univ.filter fun X : M3 K × M3 K => IsScalar X.1 ∧ mdim X.1 X.2 = 8) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun X _ ⟨hAs, h8⟩ => (hscal_mdim hAs X.2).2.2.2.1 h8
      rw [hempty, Finset.card_empty, Nat.cast_zero]
    have h2 : ((Finset.univ.filter fun X : M3 K × M3 K => IsDeg2 X.1 ∧ mdim X.1 X.2 = 8).card : ℚ) =
        (q * (q ^ 3 - 1) * (q ^ 2 + q + 1)) * (2 * q ^ 2 * (q ^ 2 - 1)) := by
      rw [hfib_sum IsDeg2 (fun A B => mdim A B = 8)]
      have heach : ∀ A ∈ Finset.univ.filter (fun A : M3 K => IsDeg2 A),
          ((Finset.univ.filter fun B : M3 K => mdim A B = 8).card : ℚ) = 2 * q ^ 2 * (q ^ 2 - 1) := by
        intro A hA
        have hset : (Finset.univ.filter fun B : M3 K => mdim A B = 8) =
            Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ mdim A B = 8 := by
          ext B; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h8; refine ⟨?_, h8⟩
            by_contra hnot
            by_cases hBs : IsScalar B
            · rw [mdim_symm] at h8; exact (hscal_mdim hBs A).2.2.2.1 h8
            · rw [mdim_symm] at h8
              have h := mdim_regular_mem ⟨hBs, hnot⟩ A
              simp only [Finset.mem_insert, Finset.mem_singleton] at h
              rcases h with h | h | h | h <;> omega
          · exact And.right
        rw [hset, card_deg2_mdim8 (Finset.mem_filter.mp hA).2]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul, card_isDeg2]
    have h3 : ((Finset.univ.filter fun X : M3 K × M3 K => IsRegular X.1 ∧ mdim X.1 X.2 = 8).card : ℚ) = 0 := by
      have hempty : (Finset.univ.filter fun X : M3 K × M3 K => IsRegular X.1 ∧ mdim X.1 X.2 = 8) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro ⟨A, B⟩ _ ⟨hreg, h8⟩
        dsimp only at hreg h8
        have h := mdim_regular_mem hreg B
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h | h <;> omega
      rw [hempty, Finset.card_empty, Nat.cast_zero]
    rw [h1, h2, h3]; ring
  have hC6 : ((Finset.univ.filter fun X : M3 K × M3 K => mdim X.1 X.2 = 6).card : ℚ) =
      q^12 + q^11 + 2*q^10 - 5*q^8 - 4*q^7 + 3*q^5 + 2*q^4 := by
    rw [hpartA]
    have h1 : ((Finset.univ.filter fun X : M3 K × M3 K => IsScalar X.1 ∧ mdim X.1 X.2 = 6).card : ℚ) =
        q * (q^9 - q - q * (q^3 - 1) * (q^2 + q + 1)) := by
      rw [hfib_sum IsScalar (fun A B => mdim A B = 6)]
      have heach : ∀ A ∈ Finset.univ.filter (fun A : M3 K => IsScalar A),
          ((Finset.univ.filter fun B : M3 K => mdim A B = 6).card : ℚ) =
          q^9 - q - q * (q^3 - 1) * (q^2 + q + 1) := fun A hA => by
        have hset : (Finset.univ.filter fun B : M3 K => mdim A B = 6) =
            Finset.univ.filter fun B : M3 K => IsRegular B := by
          ext B; simp [(hscal_mdim (Finset.mem_filter.mp hA).2 B).2.2.1]
        rw [hset, card_isRegular]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul, card_isScalar]
    have h2 : ((Finset.univ.filter fun X : M3 K × M3 K => IsDeg2 X.1 ∧ mdim X.1 X.2 = 6).card : ℚ) =
        q * (q^3 - 1) * (q + 1) * (q^3 * (q - 1) + (q^5 - q - q * (q - 1) * (q + 1)^2)) +
        q^3 * (q^3 - 1) * (q * (q + 1) * (q^2 - 1) + (q^5 - q - (q * (q - 1) + q * (q + 1) * (q^2 - 1)))) := by
      rw [hfib_sum IsDeg2 (fun A B => mdim A B = 6)]
      have hunion : (Finset.univ.filter fun A : M3 K => IsDeg2 A) =
          (Finset.univ.filter fun A : M3 K => IsNilp1 A) ∪
          (Finset.univ.filter fun A : M3 K => IsIdem1 A) := by
        ext A; simp [isDeg2_iff_isNilp1_or_isIdem1]
      have hdisj : Disjoint (Finset.univ.filter fun A : M3 K => IsNilp1 A)
          (Finset.univ.filter fun A : M3 K => IsIdem1 A) :=
        Finset.disjoint_filter.mpr fun A _ h1 h2 => isNilp1_disjoint_isIdem1 ⟨h1, h2⟩
      rw [hunion, Finset.sum_union hdisj]
      have hsplitB : ∀ A : M3 K, IsDeg2 A →
          ((Finset.univ.filter fun B : M3 K => mdim A B = 6).card : ℚ) =
          ((Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ mdim A B = 6).card : ℚ) +
          ((Finset.univ.filter fun B : M3 K => IsRegular B ∧ B ∈ cent A).card : ℚ) := by
        intro A hAd
        have hu : (Finset.univ.filter fun B : M3 K => mdim A B = 6) =
            (Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ mdim A B = 6) ∪
            (Finset.univ.filter fun B : M3 K => IsRegular B ∧ B ∈ cent A) := by
          ext B; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          constructor
          · intro h6
            by_cases hBs : IsScalar B
            · rw [mdim_symm] at h6; exact False.elim ((hscal_mdim hBs A).2.2.1.mp h6 |>.2 hAd)
            · by_cases hBd : IsDeg2 B
              · exact Or.inl ⟨hBd, h6⟩
              · right; refine ⟨⟨hBs, hBd⟩, ?_⟩
                rw [mdim_symm, mdim_regular_eq_six_iff ⟨hBs, hBd⟩ A, ← cent_eq_polySub_of_regular ⟨hBs, hBd⟩] at h6
                exact h6.symm
          · rintro (⟨_, h6⟩ | ⟨hBr, hBA⟩)
            · exact h6
            · rw [mdim_symm, mdim_regular_eq_six_iff hBr A, ← cent_eq_polySub_of_regular hBr]
              exact hBA.symm
        have hd : Disjoint (Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ mdim A B = 6)
            (Finset.univ.filter fun B : M3 K => IsRegular B ∧ B ∈ cent A) :=
          Finset.disjoint_filter.mpr fun B _ h1 h2 => h2.1.2 h1.1
        rw [hu, Finset.card_union_of_disjoint hd, Nat.cast_add]
      have hN : ∀ A ∈ Finset.univ.filter (fun A : M3 K => IsNilp1 A),
          ((Finset.univ.filter fun B : M3 K => mdim A B = 6).card : ℚ) =
          q^3 * (q - 1) + (q^5 - q - q * (q - 1) * (q + 1)^2) := by
        intro A hA
        have hAn : IsNilp1 A := (Finset.mem_filter.mp hA).2
        rw [hsplitB A (isDeg2_iff_isNilp1_or_isIdem1.mpr (Or.inl hAn)), card_reg_in_cent_nilp hAn]
        rcases hAn with ⟨c, u, v, hu, hv, hdot, rfl⟩
        rw [card_deg2_mdim6_aux hu hv]; simp [hdot, q]
      have hI : ∀ A ∈ Finset.univ.filter (fun A : M3 K => IsIdem1 A),
          ((Finset.univ.filter fun B : M3 K => mdim A B = 6).card : ℚ) =
          q * (q + 1) * (q^2 - 1) + (q^5 - q - (q * (q - 1) + q * (q + 1) * (q^2 - 1))) := by
        intro A hA
        have hAi : IsIdem1 A := (Finset.mem_filter.mp hA).2
        rw [hsplitB A (isDeg2_iff_isNilp1_or_isIdem1.mpr (Or.inr hAi)), card_reg_in_cent_idem hAi]
        rcases hAi with ⟨c, u, v, hu, hv, hdot, rfl⟩
        rw [card_deg2_mdim6_aux hu hv]; simp [hdot, q]
      rw [Finset.sum_congr rfl hN, Finset.sum_congr rfl hI,
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, card_isNilp1, card_isIdem1]
    have h3 : ((Finset.univ.filter fun X : M3 K × M3 K => IsRegular X.1 ∧ mdim X.1 X.2 = 6).card : ℚ) =
        (q^9 - q - q * (q^3 - 1) * (q^2 + q + 1)) * q^3 := by
      rw [hfib_sum IsRegular (fun A B => mdim A B = 6)]
      have heach : ∀ A ∈ Finset.univ.filter (fun A : M3 K => IsRegular A),
          ((Finset.univ.filter fun B : M3 K => mdim A B = 6).card : ℚ) = q^3 := by
        intro A hA
        have hreg : IsRegular A := (Finset.mem_filter.mp hA).2
        have hset : (Finset.univ.filter fun B : M3 K => mdim A B = 6) =
            Finset.univ.filter fun B : M3 K => B ∈ polySub A := by
          ext B; simp [mdim_regular_eq_six_iff hreg B]
        rw [hset, card_filter_submodule (polySub A), ← cent_eq_polySub_of_regular hreg,
          finrank_cent_of_regular hreg]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul, card_isRegular]
    rw [h1, h2, h3]; ring
  -- Helper: `reg_d5_deg2` explicit polynomial (from `card_reg_d5_deg2`)
  have hreg_d5_deg2 :
      ((Finset.univ.filter fun X : M3 K × M3 K => IsRegular X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 5).card : ℚ) =
      q^13 + 2*q^12 - q^11 - 6*q^10 - 3*q^9 + 4*q^8 + 6*q^7 + q^6 - 3*q^5 - q^4 := by
    apply mul_right_cancel₀ hq01
    rw [card_reg_d5_deg2]; ring
  -- Helper: `reg_d5` explicit polynomial (from `card_reg_d5`)
  have hreg_d5 :
      ((Finset.univ.filter fun X : M3 K × M3 K => IsRegular X.1 ∧ mdim X.1 X.2 = 5).card : ℚ) =
      q^14 + q^13 - q^12 - 4*q^11 - 2*q^10 + 3*q^9 + 4*q^8 + q^7 - 2*q^6 - q^5 := by
    apply mul_right_cancel₀ hq01
    rw [card_reg_d5]; ring
  have hC5 : ((Finset.univ.filter fun X : M3 K × M3 K => mdim X.1 X.2 = 5).card : ℚ) =
      q^14 + 2*q^13 + 2*q^12 - 3*q^11 - 8*q^10 - 4*q^9 + 5*q^8 + 8*q^7 + 2*q^6 - 3*q^5 - 2*q^4 := by
    rw [hpartA]
    have h1 : ((Finset.univ.filter fun X : M3 K × M3 K => IsScalar X.1 ∧ mdim X.1 X.2 = 5).card : ℚ) = 0 := by
      have hempty : (Finset.univ.filter fun X : M3 K × M3 K => IsScalar X.1 ∧ mdim X.1 X.2 = 5) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun X _ ⟨hAs, h5⟩ => (hscal_mdim hAs X.2).2.2.2.2.1 h5
      rw [hempty, Finset.card_empty, Nat.cast_zero]
    have h2 : ((Finset.univ.filter fun X : M3 K × M3 K => IsDeg2 X.1 ∧ mdim X.1 X.2 = 5).card : ℚ) =
        ((Finset.univ.filter fun X : M3 K × M3 K => IsDeg2 X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 5).card : ℚ) +
        ((Finset.univ.filter fun X : M3 K × M3 K => IsRegular X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 5).card : ℚ) := by
      have hu : (Finset.univ.filter fun X : M3 K × M3 K => IsDeg2 X.1 ∧ mdim X.1 X.2 = 5) =
          (Finset.univ.filter fun X : M3 K × M3 K => IsDeg2 X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 5) ∪
          (Finset.univ.filter fun X : M3 K × M3 K => IsDeg2 X.1 ∧ IsRegular X.2 ∧ mdim X.1 X.2 = 5) := by
        ext ⟨A, B⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨hAd, h5⟩
          by_cases hBs : IsScalar B
          · rw [mdim_symm] at h5; exact False.elim ((hscal_mdim hBs A).2.2.2.2.1 h5)
          · by_cases hBd : IsDeg2 B; exact Or.inl ⟨hAd, hBd, h5⟩; exact Or.inr ⟨hAd, ⟨hBs, hBd⟩, h5⟩
        · rintro (⟨hAd, _, h5⟩ | ⟨hAd, _, h5⟩) <;> exact ⟨hAd, h5⟩
      have hd : Disjoint
          (Finset.univ.filter fun X : M3 K × M3 K => IsDeg2 X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 5)
          (Finset.univ.filter fun X : M3 K × M3 K => IsDeg2 X.1 ∧ IsRegular X.2 ∧ mdim X.1 X.2 = 5) :=
        Finset.disjoint_filter.mpr fun X _ h1 h2 => h2.2.1.2 h1.2.1
      rw [hu, Finset.card_union_of_disjoint hd, Nat.cast_add, hsymm IsDeg2 IsRegular 5]
    -- Compute `#{ (A deg2, B deg2) | mdim A B = 5 }` by subtracting `10, 8, 6` from `N_deg2` for each `A`!
    have hdeg2_deg2_5 :
        ((Finset.univ.filter fun X : M3 K × M3 K => IsDeg2 X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 5).card : ℚ) =
        q * (q^3 - 1) * (q + 1) * (q * (q^3 - 1) * (q^2 + q + 1) - q * (q - 1) - 2 * q^2 * (q^2 - 1) - q^3 * (q - 1)) +
        q^3 * (q^3 - 1) * (q * (q^3 - 1) * (q^2 + q + 1) - q * (q - 1) - 2 * q^2 * (q^2 - 1) - q * (q + 1) * (q^2 - 1)) := by
      rw [hfib_sum IsDeg2 (fun A B => IsDeg2 B ∧ mdim A B = 5)]
      have hunion : (Finset.univ.filter fun A : M3 K => IsDeg2 A) =
          (Finset.univ.filter fun A : M3 K => IsNilp1 A) ∪
          (Finset.univ.filter fun A : M3 K => IsIdem1 A) := by
        ext A; simp [isDeg2_iff_isNilp1_or_isIdem1]
      have hdisj : Disjoint (Finset.univ.filter fun A : M3 K => IsNilp1 A)
          (Finset.univ.filter fun A : M3 K => IsIdem1 A) :=
        Finset.disjoint_filter.mpr fun A _ h1 h2 => isNilp1_disjoint_isIdem1 ⟨h1, h2⟩
      rw [hunion, Finset.sum_union hdisj]
      have hpart56810 : ∀ A : M3 K, IsDeg2 A →
          ((Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ mdim A B = 5).card : ℚ) =
          q * (q^3 - 1) * (q^2 + q + 1) - q * (q - 1) - 2 * q^2 * (q^2 - 1) -
          ((Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ mdim A B = 6).card : ℚ) := by
        intro A hAd
        have hu : (Finset.univ.filter fun B : M3 K => IsDeg2 B) =
            (Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ mdim A B = 10) ∪
            ((Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ mdim A B = 8) ∪
             ((Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ mdim A B = 6) ∪
              (Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ mdim A B = 5))) := by
          ext B; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          constructor
          · intro hBd
            rcases hAd with ⟨c₁, u₁, v₁, hu₁, hv₁, rfl⟩
            rcases hBd with ⟨c₂, u₂, v₂, hu₂, hv₂, rfl⟩
            have hshift : mdim (c₁ • 1 + rankOne u₁ v₁) (c₂ • 1 + rankOne u₂ v₂) =
                mdim (rankOne u₁ v₁) (rankOne u₂ v₂) := by
              rw [add_comm (c₁ • 1), mdim_add_scalar_left, add_comm (c₂ • 1), mdim_add_scalar_right]
            by_cases hpu : Parallel u₁ u₂
            · by_cases hpv : Parallel v₁ v₂
              · left; exact ⟨⟨c₂, u₂, v₂, hu₂, hv₂, rfl⟩, by rw [hshift, mdim_rankOne_parallel_both hu₁ hv₁ hpu hpv]⟩
              · right; left; rcases hpu with ⟨a, ha, rfl⟩
                have hB' : rankOne (a • u₁) v₂ = a • rankOne u₁ v₂ := by ext i j; simp [rankOne]; ring
                exact ⟨⟨c₂, a • u₁, v₂, hu₂, hv₂, rfl⟩, by
                  rw [hshift, hB', mdim_symm, mdim_smul_left ha, mdim_symm, mdim_rankOne_parallel_u hu₁ hv₁ hv₂ hpv]⟩
            · by_cases hpv : Parallel v₁ v₂
              · right; left; rcases hpv with ⟨b, hb, rfl⟩
                have hB' : rankOne u₂ (b • v₁) = b • rankOne u₂ v₁ := by ext i j; simp [rankOne]; ring
                exact ⟨⟨c₂, u₂, b • v₁, hu₂, hv₂, rfl⟩, by
                  rw [hshift, hB', mdim_symm, mdim_smul_left hb, mdim_symm, mdim_rankOne_parallel_v hu₁ hu₂ hv₁ hpu]⟩
              · have h := mdim_rankOne_nonparallel hu₁ hv₁ hu₂ hv₂ hpu hpv
                rw [← hshift] at h
                split_ifs at h
                · right; right; left; exact ⟨⟨c₂, u₂, v₂, hu₂, hv₂, rfl⟩, h⟩
                · right; right; right; exact ⟨⟨c₂, u₂, v₂, hu₂, hv₂, rfl⟩, h⟩
          · rintro (h | h | h | h) <;> exact h.1
        have hd1 : Disjoint (Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ mdim A B = 10)
            ((Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ mdim A B = 8) ∪
             ((Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ mdim A B = 6) ∪
              (Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ mdim A B = 5))) := by
          simp only [Finset.disjoint_union_right, Finset.disjoint_filter]
          exact ⟨fun _ _ h1 h2 => by omega, fun _ _ h1 h2 => by omega, fun _ _ h1 h2 => by omega⟩
        have hd2 : Disjoint (Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ mdim A B = 8)
            ((Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ mdim A B = 6) ∪
             (Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ mdim A B = 5)) := by
          simp only [Finset.disjoint_union_right, Finset.disjoint_filter]
          exact ⟨fun _ _ h1 h2 => by omega, fun _ _ h1 h2 => by omega⟩
        have hd3 : Disjoint (Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ mdim A B = 6)
            (Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ mdim A B = 5) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
        have hcard := congrArg (fun s : Finset (M3 K) => (s.card : ℚ)) hu
        have h10 : ((Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ mdim A B = 10).card : ℚ) = q * (q - 1) := by
          rcases hAd with ⟨c₁, u₁, v₁, hu₁, hv₁, rfl⟩
          have hset : (Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ mdim (c₁ • 1 + rankOne u₁ v₁) B = 10) =
              Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ B ∈ polySub (c₁ • 1 + rankOne u₁ v₁) := by
            ext B; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨hB, h10⟩ => ⟨hB, (mdim_deg2_eq_ten_iff hu₁ hv₁ hB).mp h10⟩,
              fun ⟨hB, hp⟩ => ⟨hB, (mdim_deg2_eq_ten_iff hu₁ hv₁ hB).mpr hp⟩⟩
          rw [hset, card_deg2_in_polySub ⟨c₁, u₁, v₁, hu₁, hv₁, rfl⟩]
        rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
          Finset.card_union_of_disjoint hd3, Nat.cast_add, Nat.cast_add, Nat.cast_add,
          card_isDeg2, h10, card_deg2_mdim8 hAd] at hcard
        linear_combination hcard.symm
      have hN : ∀ A ∈ Finset.univ.filter (fun A : M3 K => IsNilp1 A),
          ((Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ mdim A B = 5).card : ℚ) =
          q * (q^3 - 1) * (q^2 + q + 1) - q * (q - 1) - 2 * q^2 * (q^2 - 1) - q^3 * (q - 1) := by
        intro A hA
        have hAn := (Finset.mem_filter.mp hA).2
        rw [hpart56810 A (isDeg2_iff_isNilp1_or_isIdem1.mpr (Or.inl hAn))]
        rcases hAn with ⟨c, u, v, hu, hv, hdot, rfl⟩
        rw [card_deg2_mdim6_aux hu hv]; simp [hdot, q]
      have hI : ∀ A ∈ Finset.univ.filter (fun A : M3 K => IsIdem1 A),
          ((Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ mdim A B = 5).card : ℚ) =
          q * (q^3 - 1) * (q^2 + q + 1) - q * (q - 1) - 2 * q^2 * (q^2 - 1) - q * (q + 1) * (q^2 - 1) := by
        intro A hA
        have hAi := (Finset.mem_filter.mp hA).2
        rw [hpart56810 A (isDeg2_iff_isNilp1_or_isIdem1.mpr (Or.inr hAi))]
        rcases hAi with ⟨c, u, v, hu, hv, hdot, rfl⟩
        rw [card_deg2_mdim6_aux hu hv]; simp [hdot, q]
      rw [Finset.sum_congr rfl hN, Finset.sum_congr rfl hI,
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, card_isNilp1, card_isIdem1]
    rw [h1, h2, hdeg2_deg2_5, hreg_d5_deg2, hreg_d5]; ring
  -- Compute `reg_d4_deg2 = N_reg * N_deg2 - reg_d6_deg2 - reg_d5_deg2`!
  have hreg_d4_deg2 :
      ((Finset.univ.filter fun X : M3 K × M3 K => IsRegular X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 4).card : ℚ) =
      q^15 + q^14 - 4*q^12 - 3*q^11 + 2*q^10 + 4*q^9 + 2*q^8 - 2*q^7 - q^6 := by
    -- Wait: for `(A reg, B deg2)`, `mdim A B ∈ {4, 5, 6}` (since `β = 0` gives `IsDeg2 (B - 0 • A)` so `mdim ≥ 4`!)
    have hu : (Finset.univ.filter fun X : M3 K × M3 K => IsRegular X.1 ∧ IsDeg2 X.2) =
        (Finset.univ.filter fun X : M3 K × M3 K => IsRegular X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 6) ∪
        ((Finset.univ.filter fun X : M3 K × M3 K => IsRegular X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 5) ∪
         (Finset.univ.filter fun X : M3 K × M3 K => IsRegular X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 4)) := by
      ext ⟨A, B⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨hreg, hBd⟩
        have hmem := mdim_regular_mem hreg B
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h3 | h4 | h5 | h6
        · -- `mdim A B = 3` is impossible for `IsDeg2 B`!
          exfalso
          have hle4 : mdim A B ≤ 4 := by omega
          have hex : ∃! β : K, IsDeg2 (B - β • A) := by
            refine ⟨0, by simpa using hBd, fun β hβ => ?_⟩
            by_contra hβ0
            -- If `IsDeg2 (B - β • A)` with `β ≠ 0`, then `A = β⁻¹ • (B - (B - β • A))`? No!
            -- Wait: if `B` and `B - β • A` are BOTH `IsDeg2`, then `mdim A B ≥ 4` directly from `mdim_regular_add_finrank`!
            -- Even simpler: `[A, B^2] ∈ span {[A, B], [A^2, B]}`!
            -- Since `IsDeg2 B`, `B^2 = t • B + s • 1` so `[A, B^2] = t • [A, B]`!
            -- Thus `finrank span {[A,B], [A^2,B], [A,B^2]} ≤ 2`, so `mdim A B ≥ 4`!
            have hadd := mdim_regular_add_finrank hreg B
            rcases hBd with ⟨c, u, v, _, _, rfl⟩
            have hB2 : (c • (1 : M3 K) + rankOne u v) ^ 2 =
                (2 * c + dot3 v u) • (c • 1 + rankOne u v) + (-(c * c + c * dot3 v u)) • (1 : M3 K) := by
              have hR2 : rankOne u v * rankOne u v = dot3 v u • rankOne u v := rankOne_mul_rankOne u v u v
              simp only [sq, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hR2,
                smul_add, smul_smul]
              ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
            have hc3 : comm A ((c • 1 + rankOne u v) ^ 2) =
                (2 * c + dot3 v u) • comm A (c • 1 + rankOne u v) := by
              rw [hB2, comm_add_right, comm_smul_right, comm_smul_right, comm_one_right, smul_zero, add_zero]
            have hle_span : Submodule.span K ({comm A (c • 1 + rankOne u v), comm (A ^ 2) (c • 1 + rankOne u v),
                  comm A ((c • 1 + rankOne u v) ^ 2)} : Set (M3 K)) ≤
                Submodule.span K ({comm A (c • 1 + rankOne u v), comm (A ^ 2) (c • 1 + rankOne u v)} : Set (M3 K)) := by
              rw [Submodule.span_le]
              rintro x (rfl | rfl | rfl)
              · exact Submodule.subset_span (by simp)
              · exact Submodule.subset_span (by simp)
              · rw [hc3]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
            have hdim2 : Module.finrank K
                (Submodule.span K ({comm A (c • 1 + rankOne u v), comm (A ^ 2) (c • 1 + rankOne u v)} : Set (M3 K))) ≤ 2 := by
              have hset : ({comm A (c • 1 + rankOne u v), comm (A ^ 2) (c • 1 + rankOne u v)} : Set (M3 K)) =
                  Set.range ![comm A (c • 1 + rankOne u v), comm (A ^ 2) (c • 1 + rankOne u v)] := by
                ext y; simp [or_comm]
              rw [hset]
              calc Module.finrank K (Submodule.span K (Set.range ![comm A (c • 1 + rankOne u v), comm (A ^ 2) (c • 1 + rankOne u v)]))
                  ≤ (Set.range ![comm A (c • 1 + rankOne u v), comm (A ^ 2) (c • 1 + rankOne u v)]).toFinset.card :=
                    finrank_span_le_card _
                _ = (Finset.univ.image ![comm A (c • 1 + rankOne u v), comm (A ^ 2) (c • 1 + rankOne u v)]).card := by
                    rw [Set.toFinset_range]
                _ ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_image_le
                _ = 2 := by simp
            have := Submodule.finrank_mono hle_span
            omega
          have h4 := (mdim_regular_eq_four_iff hreg B).mpr ⟨hle4, hex⟩
          omega
        · exact Or.inr (Or.inr ⟨hreg, hBd, h4⟩)
        · exact Or.inr (Or.inl ⟨hreg, hBd, h5⟩)
        · exact Or.inl ⟨hreg, hBd, h6⟩
      · rintro (h | h | h) <;> exact ⟨h.1, h.2.1⟩
    have hd1 : Disjoint
        (Finset.univ.filter fun X : M3 K × M3 K => IsRegular X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 6)
        ((Finset.univ.filter fun X : M3 K × M3 K => IsRegular X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 5) ∪
         (Finset.univ.filter fun X : M3 K × M3 K => IsRegular X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 4)) := by
      simp only [Finset.disjoint_union_right, Finset.disjoint_filter]
      exact ⟨fun _ _ h1 h2 => by omega, fun _ _ h1 h2 => by omega⟩
    have hd2 : Disjoint
        (Finset.univ.filter fun X : M3 K × M3 K => IsRegular X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 5)
        (Finset.univ.filter fun X : M3 K × M3 K => IsRegular X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 4) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hprod : (Finset.univ.filter fun X : M3 K × M3 K => IsRegular X.1 ∧ IsDeg2 X.2) =
        (Finset.univ.filter fun A : M3 K => IsRegular A) ×ˢ (Finset.univ.filter fun B : M3 K => IsDeg2 B) := by
      ext ⟨A, B⟩; simp
    have hreg_d6_deg2 :
        ((Finset.univ.filter fun X : M3 K × M3 K => IsRegular X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 6).card : ℚ) =
        q * (q^3 - 1) * (q + 1) * (q^5 - q - q * (q - 1) * (q + 1)^2) +
        q^3 * (q^3 - 1) * (q^5 - q - (q * (q - 1) + q * (q + 1) * (q^2 - 1))) := by
      rw [hfib_sum IsRegular (fun A B => IsDeg2 B ∧ mdim A B = 6)]
      have hcongr : ∀ A ∈ Finset.univ.filter (fun A : M3 K => IsRegular A),
          ((Finset.univ.filter fun B : M3 K => IsDeg2 B ∧ mdim A B = 6).card : ℚ) =
          ((Finset.univ.filter fun P : M3 K => IsDeg2 P ∧ P ∈ polySub A).card : ℚ) := by
        intro A hA
        congr 2; ext B; simp [mdim_regular_eq_six_iff (Finset.mem_filter.mp hA).2 B]
      rw [Finset.sum_congr rfl hcongr, sum_m_reg]
    have hcard := congrArg (fun s : Finset (M3 K × M3 K) => (s.card : ℚ)) hu
    rw [hprod, Finset.card_product, Nat.cast_mul, card_isRegular, card_isDeg2,
      Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
      Nat.cast_add, Nat.cast_add, hreg_d6_deg2, hreg_d5_deg2] at hcard
    linear_combination hcard.symm
  have hC4 : ((Finset.univ.filter fun X : M3 K × M3 K => mdim X.1 X.2 = 4).card : ℚ) =
      q^16 + 2*q^15 + q^14 - 4*q^13 - 7*q^12 - q^11 + 6*q^10 + 6*q^9 - 3*q^7 - q^6 := by
    rw [hpartA]
    have h1 : ((Finset.univ.filter fun X : M3 K × M3 K => IsScalar X.1 ∧ mdim X.1 X.2 = 4).card : ℚ) = 0 := by
      have hempty : (Finset.univ.filter fun X : M3 K × M3 K => IsScalar X.1 ∧ mdim X.1 X.2 = 4) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun X _ ⟨hAs, h4⟩ => (hscal_mdim hAs X.2).2.2.2.2.2 h4
      rw [hempty, Finset.card_empty, Nat.cast_zero]
    have h2 : ((Finset.univ.filter fun X : M3 K × M3 K => IsDeg2 X.1 ∧ mdim X.1 X.2 = 4).card : ℚ) =
        ((Finset.univ.filter fun X : M3 K × M3 K => IsRegular X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 4).card : ℚ) := by
      rw [← hsymm IsDeg2 IsRegular 4]
      congr 2; ext ⟨A, B⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hAd, h4⟩; refine ⟨hAd, ?_, h4⟩
        refine ⟨fun hBs => (hscal_mdim hBs A).2.2.2.2.2 (by rwa [mdim_symm] at h4), fun hBd => ?_⟩
        rcases hAd with ⟨c₁, u₁, v₁, hu₁, hv₁, rfl⟩
        rcases hBd with ⟨c₂, u₂, v₂, hu₂, hv₂, rfl⟩
        rw [add_comm (c₁ • 1), mdim_add_scalar_left, add_comm (c₂ • 1), mdim_add_scalar_right] at h4
        by_cases hpu : Parallel u₁ u₂
        · by_cases hpv : Parallel v₁ v₂
          · rw [mdim_rankOne_parallel_both hu₁ hv₁ hpu hpv] at h4; omega
          · rcases hpu with ⟨a, ha, rfl⟩
            have hB' : rankOne (a • u₁) v₂ = a • rankOne u₁ v₂ := by ext i j; simp [rankOne]; ring
            rw [hB', mdim_symm, mdim_smul_left ha, mdim_symm,
              mdim_rankOne_parallel_u hu₁ hv₁ hv₂ hpv] at h4; omega
        · by_cases hpv : Parallel v₁ v₂
          · rcases hpv with ⟨b, hb, rfl⟩
            have hB' : rankOne u₂ (b • v₁) = b • rankOne u₂ v₁ := by ext i j; simp [rankOne]; ring
            rw [hB', mdim_symm, mdim_smul_left hb, mdim_symm,
              mdim_rankOne_parallel_v hu₁ hu₂ hv₁ hpu] at h4; omega
          · rw [mdim_rankOne_nonparallel hu₁ hv₁ hu₂ hv₂ hpu hpv] at h4; split_ifs at h4 <;> omega
      · rintro ⟨hAd, _, h4⟩; exact ⟨hAd, h4⟩
    have h3 : ((Finset.univ.filter fun X : M3 K × M3 K => IsRegular X.1 ∧ mdim X.1 X.2 = 4).card : ℚ) =
        q * ((Finset.univ.filter fun X : M3 K × M3 K => IsRegular X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 4).card : ℚ) := by
      rw [hfib_sum IsRegular (fun A B => mdim A B = 4),
        hfib_sum IsRegular (fun A B => IsDeg2 B ∧ mdim A B = 4), Finset.mul_sum]
      exact Finset.sum_congr rfl fun A hA => card_reg_d4_fiber (Finset.mem_filter.mp hA).2
    rw [h1, h2, h3, hreg_d4_deg2]; ring
  have hC3 : ((Finset.univ.filter fun X : M3 K × M3 K => mdim X.1 X.2 = 3).card : ℚ) =
      q^18 - q^16 - 2*q^15 - 2*q^14 + 2*q^13 + 4*q^12 + 3*q^11 - 2*q^10 - 4*q^9 - q^8 + q^7 + q^6 := by
    have hsum : (Fintype.card (M3 K × M3 K) : ℚ) =
        ∑ m ∈ ({3, 4, 5, 6, 8, 10, 18} : Finset ℕ),
          ((Finset.univ.filter fun X : M3 K × M3 K => mdim X.1 X.2 = m).card : ℚ) := by
      have hnat : Fintype.card (M3 K × M3 K) =
          ∑ m ∈ ({3, 4, 5, 6, 8, 10, 18} : Finset ℕ),
            (Finset.univ.filter fun X : M3 K × M3 K => mdim X.1 X.2 = m).card := by
        have hall : Finset.univ.filter (fun X : M3 K × M3 K => mdim X.1 X.2 ∈ ({3, 4, 5, 6, 8, 10, 18} : Finset ℕ)) =
            Finset.univ := Finset.filter_true_of_mem fun X _ => mdim_mem_support X.1 X.2
        calc Fintype.card (M3 K × M3 K)
            = (Finset.univ : Finset (M3 K × M3 K)).card := (Finset.card_univ).symm
          _ = (Finset.univ.filter (fun X : M3 K × M3 K => mdim X.1 X.2 ∈ ({3, 4, 5, 6, 8, 10, 18} : Finset ℕ))).card := by rw [hall]
          _ = ∑ m ∈ ({3, 4, 5, 6, 8, 10, 18} : Finset ℕ),
                (Finset.univ.filter fun X : M3 K × M3 K => mdim X.1 X.2 = m).card :=
              (Finset.sum_card_fiberwise_eq_card_filter
                (s := Finset.univ) (t := ({3, 4, 5, 6, 8, 10, 18} : Finset ℕ))
                (g := fun X : M3 K × M3 K => mdim X.1 X.2)).symm
      rw [hnat, Nat.cast_sum]
    have hsum7 : ∑ m ∈ ({3, 4, 5, 6, 8, 10, 18} : Finset ℕ),
        ((Finset.univ.filter fun X : M3 K × M3 K => mdim X.1 X.2 = m).card : ℚ) =
        ((Finset.univ.filter fun X : M3 K × M3 K => mdim X.1 X.2 = 3).card : ℚ) +
        ((Finset.univ.filter fun X : M3 K × M3 K => mdim X.1 X.2 = 4).card : ℚ) +
        ((Finset.univ.filter fun X : M3 K × M3 K => mdim X.1 X.2 = 5).card : ℚ) +
        ((Finset.univ.filter fun X : M3 K × M3 K => mdim X.1 X.2 = 6).card : ℚ) +
        ((Finset.univ.filter fun X : M3 K × M3 K => mdim X.1 X.2 = 8).card : ℚ) +
        ((Finset.univ.filter fun X : M3 K × M3 K => mdim X.1 X.2 = 10).card : ℚ) +
        ((Finset.univ.filter fun X : M3 K × M3 K => mdim X.1 X.2 = 18).card : ℚ) := by
      simp only [Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5, 6, 8, 10, 18} : Finset ℕ)),
        Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5, 6, 8, 10, 18} : Finset ℕ)),
        Finset.sum_insert (by decide : (5 : ℕ) ∉ ({6, 8, 10, 18} : Finset ℕ)),
        Finset.sum_insert (by decide : (6 : ℕ) ∉ ({8, 10, 18} : Finset ℕ)),
        Finset.sum_insert (by decide : (8 : ℕ) ∉ ({10, 18} : Finset ℕ)),
        Finset.sum_insert (by decide : (10 : ℕ) ∉ ({18} : Finset ℕ)),
        Finset.sum_singleton]
      ring
    rw [hsum7, card_M3_prod, hC4, hC5, hC6, hC8, hC10, hC18] at hsum
    linear_combination -hsum
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hC3
  · exact hC4
  · exact hC5
  · exact hC6
  · exact hC8
  · exact hC10
  · exact hC18

end Counting

end OMA.P_mo_468145_R2_H1

open Classical in
theorem OMA.solution : OMA.R_mo_468145_R2.H1 := by
  intro K _ _
  dsimp only
  have hdim_eq : ∀ X : Matrix (Fin 3) (Fin 3) K × Matrix (Fin 3) (Fin 3) K,
      Module.finrank K (Submodule.span K {Y : Matrix (Fin 3) (Fin 3) K × Matrix (Fin 3) (Fin 3) K |
        X.1 * Y.1 = Y.1 * X.1 ∧ X.2 * Y.2 = Y.2 * X.2 ∧ X.1 * Y.2 - Y.2 * X.1 = Y.1 * X.2 - X.2 * Y.1}) =
      OMA.P_mo_468145_R2_H1.mdim X.1 X.2 :=
    fun X => by rw [OMA.P_mo_468145_R2_H1.span_eq_maninSub X.1 X.2]; rfl
  refine ⟨fun X => by rw [hdim_eq X]; exact OMA.P_mo_468145_R2_H1.mdim_mem_support X.1 X.2,
    fun k hk => ?_⟩
  trans (((Finset.univ : Finset (OMA.P_mo_468145_R2_H1.M3 K × OMA.P_mo_468145_R2_H1.M3 K)).filter
      fun X => OMA.P_mo_468145_R2_H1.mdim X.1 X.2 = k).card : ℚ)
  · congr 1
    refine Finset.card_bij (fun X _ => X) ?_ ?_ ?_
    · intro X hX
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
      rwa [← hdim_eq X]
    · intro _ _ _ _ h; exact h
    · intro X hX
      refine ⟨X, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
      rwa [hdim_eq X]
  · have h := OMA.P_mo_468145_R2_H1.strata_card_eq (K := K) k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact h
