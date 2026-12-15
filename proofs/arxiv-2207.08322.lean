import OMAStatements.S_arxiv_2207_08322
import Mathlib

open Finset

section
variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

theorem mcount (s : F) :
    (∑ y : F, ∑ z : F, (if y * z = s then (1:ℤ) else 0)) = (Fintype.card F : ℤ) - 1 + (if s = 0 then (Fintype.card F : ℤ) else 0) := by
  have h1 : ∀ y : F, (∑ z : F, (if y * z = s then (1:ℤ) else 0)) = if y = 0 then (if s = 0 then (Fintype.card F : ℤ) else 0) else 1 := by
    intro y
    by_cases hy : y = 0
    · subst hy
      by_cases hs : s = 0
      · simp [hs]
      · simp [hs, Ne.symm hs]
    · simp only [hy, if_false]
      have : ∀ z : F, (y * z = s) ↔ (z = y⁻¹ * s) := by
        intro z
        constructor
        · intro h; rw [← h]; field_simp
        · intro h; rw [h]; field_simp
      simp_rw [this]
      simp
  simp_rw [h1]
  have h2 : ∀ y : F, (if y = 0 then (if s = 0 then (Fintype.card F : ℤ) else 0) else 1)
      = 1 + (if y = 0 then ((if s = 0 then (Fintype.card F : ℤ) else 0) - 1) else 0) := by
    intro y; by_cases hy : y = 0 <;> simp [hy]
  simp_rw [h2]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp
  ring

theorem tcount (a : F) :
    (∑ x : F, ∑ y : F, ∑ z : F, ∑ w : F, (if x + w = a ∧ x * w - y * z ≠ 0 then (1:ℤ) else 0))
      = (Fintype.card F : ℤ)^3 - (Fintype.card F : ℤ)^2 + (Fintype.card F : ℤ)
        - (Fintype.card F : ℤ) * (if a = 0 then 1 else 2) := by
  have h1 : ∀ x y z : F, (∑ w : F, (if x + w = a ∧ x * w - y * z ≠ 0 then (1:ℤ) else 0))
      = if x * (a - x) - y * z ≠ 0 then 1 else 0 := by
    intro x y z
    rw [Finset.sum_eq_single (a - x)]
    · simp
    · intro w _ hw
      have : ¬ x + w = a := by
        intro h; apply hw; rw [← h]; ring
      simp [this]
    · simp
  simp_rw [h1]
  have h2 : ∀ x y z : F, (if x * (a - x) - y * z ≠ 0 then (1:ℤ) else 0)
      = 1 - (if y * z = x * (a - x) then 1 else 0) := by
    intro x y z
    by_cases h : y * z = x * (a - x)
    · simp [h]
    · have : x * (a - x) - y * z ≠ 0 := fun h' => h (by linear_combination -h')
      simp [h, this]
  simp_rw [h2]
  have h3 : ∀ x : F, (∑ y : F, ∑ z : F, (1 - (if y * z = x * (a - x) then (1:ℤ) else 0)))
      = (Fintype.card F : ℤ)^2 - ((Fintype.card F : ℤ) - 1 + (if x * (a - x) = 0 then (Fintype.card F : ℤ) else 0)) := by
    intro x
    rw [← mcount F (x * (a - x))]
    simp [Finset.sum_sub_distrib, sq]
  simp_rw [h3]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h4 : (∑ x : F, (if x * (a - x) = 0 then (Fintype.card F : ℤ) else 0))
      = (Fintype.card F : ℤ) * (if a = 0 then 1 else 2) := by
    rw [← Finset.sum_filter, Finset.sum_const]
    have : Finset.univ.filter (fun x : F => x * (a - x) = 0) = if a = 0 then {0} else {0, a} := by
      ext x
      by_cases ha : a = 0
      · subst ha; simp
      · simp [ha, sub_eq_zero, eq_comm]
    rw [this]
    by_cases ha : a = 0
    · simp [ha]; try ring
    · simp [ha, Ne.symm ha]; try ring
  rw [h4]
  simp
  ring

def eM : F × F × F × F ≃ Matrix (Fin 2) (Fin 2) F where
  toFun p := !![p.1, p.2.1; p.2.2.1, p.2.2.2]
  invFun M := (M 0 0, M 0 1, M 1 0, M 1 1)
  left_inv p := by rcases p with ⟨a, b, c, d⟩; simp
  right_inv M := by
    ext i j; fin_cases i <;> fin_cases j <;> simp

theorem glue (c : F) :
    (Nat.card {M : Matrix.GeneralLinearGroup (Fin 2) F //
        Matrix.trace (M : Matrix (Fin 2) (Fin 2) F) = c} : ℤ)
      = ∑ x : F, ∑ y : F, ∑ z : F, ∑ w : F, (if x + w = c ∧ x * w - y * z ≠ 0 then (1:ℤ) else 0) := by
  have e1 : {M : Matrix.GeneralLinearGroup (Fin 2) F // Matrix.trace (M : Matrix (Fin 2) (Fin 2) F) = c}
      ≃ {M : Matrix (Fin 2) (Fin 2) F // M.det ≠ 0 ∧ M.trace = c} :=
    { toFun := fun M => ⟨(M.1 : Matrix (Fin 2) (Fin 2) F),
        ((Matrix.isUnit_iff_isUnit_det _).mp M.1.isUnit).ne_zero, M.2⟩
      invFun := fun M => ⟨Matrix.nonsingInvUnit M.1 (isUnit_iff_ne_zero.mpr M.2.1), by
            have := M.2.2
            simpa [Matrix.nonsingInvUnit] using this⟩
      left_inv := fun M => by
        apply Subtype.ext
        apply Units.ext
        simp [Matrix.nonsingInvUnit]
      right_inv := fun M => by
        apply Subtype.ext
        simp [Matrix.nonsingInvUnit] }
  rw [Nat.card_congr e1, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  push_cast
  rw [← Fintype.sum_equiv (eM F) (fun p => if (!![p.1, p.2.1; p.2.2.1, p.2.2.2] : Matrix (Fin 2) (Fin 2) F).det ≠ 0 ∧ (!![p.1, p.2.1; p.2.2.1, p.2.2.2] : Matrix (Fin 2) (Fin 2) F).trace = c then (1:ℤ) else 0) _ (fun p => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  refine Finset.sum_congr rfl (fun w _ => ?_)
  simp [Matrix.det_fin_two_of, Matrix.trace_fin_two_of, and_comm]
end

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_08322.main := by
  intro l hl _ α
  haveI : Fact l.Prime := ⟨hl⟩
  have h := tcount (ZMod l) (α : ZMod l)
  rw [← glue (ZMod l) (α : ZMod l), ZMod.card] at h
  have hz := ZMod.intCast_zmod_eq_zero_iff_dvd α l
  constructor
  · intro hn
    rw [h, if_neg (by rwa [hz])]
    ring
  · intro hd
    rw [h, if_pos (by rwa [hz])]
    ring
