import OMAStatements.S_mo_365760

-- Problem: mo-365760
-- Statement: statements/mo-365760.lean (declaration OMA.S_mo_365760.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)
import Mathlib

open scoped Pointwise Matrix
namespace OMA.S_mo_365760
lemma A_smul (v : Fin 2 → ℤ) : (A • v) 0 = v 0 + 2 * v 1 ∧ (A • v) 1 = v 1 := by
  have : A • v = A.1 *ᵥ v := rfl
  rw [this]
  simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma B_smul (v : Fin 2 → ℤ) : (B • v) 0 = v 0 ∧ (B • v) 1 = v 1 + 2 * v 0 := by
  have : B • v = B.1 *ᵥ v := rfl
  rw [this]
  simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

lemma A_inv_smul (v : Fin 2 → ℤ) : (A⁻¹ • v) 0 = v 0 - 2 * v 1 ∧ (A⁻¹ • v) 1 = v 1 := by
  have h := A_smul (A⁻¹ • v)
  rw [smul_inv_smul] at h
  constructor <;> linarith [h.1, h.2]

lemma B_inv_smul (v : Fin 2 → ℤ) : (B⁻¹ • v) 0 = v 0 ∧ (B⁻¹ • v) 1 = v 1 - 2 * v 0 := by
  have h := B_smul (B⁻¹ • v)
  rw [smul_inv_smul] at h
  constructor <;> linarith [h.1, h.2]

lemma A_zpow_smul (n : ℤ) (v : Fin 2 → ℤ) :
    ((A ^ n) • v) 0 = v 0 + 2 * n * v 1 ∧ ((A ^ n) • v) 1 = v 1 := by
  induction n using Int.induction_on generalizing v with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, mul_smul]
    obtain ⟨h1, h2⟩ := ih (A • v)
    obtain ⟨g1, g2⟩ := A_smul v
    rw [h1, h2, g1, g2]; push_cast; constructor <;> ring
  | pred n ih =>
    rw [zpow_sub_one, mul_smul]
    obtain ⟨h1, h2⟩ := ih (A⁻¹ • v)
    obtain ⟨g1, g2⟩ := A_inv_smul v
    rw [h1, h2, g1, g2]; push_cast; constructor <;> ring

lemma B_zpow_smul (n : ℤ) (v : Fin 2 → ℤ) :
    ((B ^ n) • v) 0 = v 0 ∧ ((B ^ n) • v) 1 = v 1 + 2 * n * v 0 := by
  induction n using Int.induction_on generalizing v with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, mul_smul]
    obtain ⟨h1, h2⟩ := ih (B • v)
    obtain ⟨g1, g2⟩ := B_smul v
    rw [h1, h2, g1, g2]; push_cast; constructor <;> ring
  | pred n ih =>
    rw [zpow_sub_one, mul_smul]
    obtain ⟨h1, h2⟩ := ih (B⁻¹ • v)
    obtain ⟨g1, g2⟩ := B_inv_smul v
    rw [h1, h2, g1, g2]; push_cast; constructor <;> ring

lemma pp_free {G : Type} [Group G] (a : Fin 2 → G) {α : Type} [MulAction G α]
    (X : Fin 2 → Set α) (hne : ∀ i, (X i).Nonempty) (hd : Disjoint (X 0) (X 1))
    (hpp : ∀ i j, i ≠ j → ∀ n : ℤ, n ≠ 0 → a i ^ n • X j ⊆ X i) :
    Function.Injective (FreeGroup.lift a) := by
  have : FreeGroup.lift a =
      (Monoid.CoprodI.lift fun i => FreeGroup.lift fun _ => a i).comp
        (@freeGroupEquivCoprodI (Fin 2)).toMonoidHom := by
    ext i
    simp
  rw [this, MonoidHom.coe_comp]
  clear this
  refine Function.Injective.comp ?_ (MulEquiv.injective freeGroupEquivCoprodI)
  change Function.Injective (Monoid.CoprodI.lift fun i : Fin 2 => FreeGroup.lift fun _ => a i)
  let H : Fin 2 → Type _ := fun _i => FreeGroup Unit
  let f : ∀ i, H i →* G := fun i => FreeGroup.lift fun _ => a i
  apply Monoid.CoprodI.lift_injective_of_ping_pong f _ X hne
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hd
    · exact hd.symm
    · exact absurd rfl hij
  · intro i j hij
    refine FreeGroup.freeGroupUnitEquivInt.forall_congr_left.mpr ?_
    intro n hne1
    change FreeGroup.lift (fun _ => a i) (FreeGroup.of () ^ n) • X j ⊆ X i
    simp only [map_zpow, FreeGroup.lift_apply_of]
    change a i ^ n • X j ⊆ X i
    have hnne0 : n ≠ 0 := by
      rintro rfl
      apply hne1
      simp [H, FreeGroup.freeGroupUnitEquivInt]
    exact hpp i j hij n hnne0
  · right
    exact ⟨0, by
      simp only [H]
      rw [FreeGroup.freeGroupUnitEquivInt.cardinal_eq, Cardinal.mk_denumerable]
      exact Cardinal.natCast_le_aleph0⟩

theorem main_aux : Function.Injective (FreeGroup.lift ![A, B]) := by
  let X : Fin 2 → Set (Fin 2 → ℤ) := ![{v | |v 1| < |v 0|}, {v | |v 0| < |v 1|}]
  apply pp_free ![A, B] X
  · intro i
    fin_cases i
    · exact ⟨![1, 0], by simp [X]⟩
    · exact ⟨![0, 1], by simp [X]⟩
  · rw [Set.disjoint_left]
    intro v h1 h2
    simp only [X, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_setOf_eq] at h1 h2
    omega
  · intro i j hij n hn
    have hn1 : 1 ≤ |n| := Int.one_le_abs hn
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · intro w hw
      obtain ⟨v, hv, rfl⟩ := hw
      have hv' : |v 0| < |v 1| := hv
      show |(A ^ n • v) 1| < |(A ^ n • v) 0|
      obtain ⟨h1, h2⟩ := A_zpow_smul n v
      rw [h1, h2]
      have e1 : |2 * n * v 1| = 2 * |n| * |v 1| := by
        rw [abs_mul, abs_mul]; simp
      have e2 := abs_sub_abs_le_abs_sub (2 * n * v 1) (-(v 0))
      have e3 : |v 0 + 2 * n * v 1| ≥ |2 * n * v 1| - |v 0| := by
        have := abs_sub_abs_le_abs_sub (2 * n * v 1) (-(v 0))
        rw [abs_neg, sub_neg_eq_add, add_comm] at this
        exact this
      have e4 : 2 * |n| * |v 1| ≥ 2 * |v 1| := by nlinarith [abs_nonneg (v 1)]
      omega
    · intro w hw
      obtain ⟨v, hv, rfl⟩ := hw
      have hv' : |v 1| < |v 0| := hv
      show |(B ^ n • v) 0| < |(B ^ n • v) 1|
      obtain ⟨h1, h2⟩ := B_zpow_smul n v
      rw [h1, h2]
      have e1 : |2 * n * v 0| = 2 * |n| * |v 0| := by
        rw [abs_mul, abs_mul]; simp
      have e3 : |v 1 + 2 * n * v 0| ≥ |2 * n * v 0| - |v 1| := by
        have := abs_sub_abs_le_abs_sub (2 * n * v 0) (-(v 1))
        rw [abs_neg, sub_neg_eq_add, add_comm] at this
        exact this
      have e4 : 2 * |n| * |v 0| ≥ 2 * |v 0| := by nlinarith [abs_nonneg (v 0)]
      omega
    · exact absurd rfl hij
end OMA.S_mo_365760

theorem OMA.solution : type_of% @OMA.S_mo_365760.main := by
  exact OMA.S_mo_365760.main_aux
