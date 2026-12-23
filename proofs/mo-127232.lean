import OMAStatements.S_mo_127232
import Mathlib
-- Credit: @pankajarm

namespace OMA.X127232

open OMA.S_mo_127232

theorem mul_eq {n : ℕ} (a b : Heis n) :
    a * b = ⟨a.x + b.x, a.y + b.y, a.z + b.z + ∑ i : Fin n, a.x i * b.y i⟩ := rfl

theorem inv_eq {n : ℕ} (a : Heis n) :
    a⁻¹ = ⟨-a.x, -a.y, -a.z + ∑ i : Fin n, a.x i * a.y i⟩ := rfl

theorem comm_eq {n : ℕ} (a b : Heis n) :
    a * b * a⁻¹ * b⁻¹ = ⟨0, 0, ∑ i : Fin n, (a.x i * b.y i - a.y i * b.x i)⟩ := by
  rcases a with ⟨ax, ay, az⟩
  rcases b with ⟨bx, by_, bz⟩
  simp only [mul_eq, inv_eq, Heis.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · abel
  · abel
  · simp only [Pi.add_apply, Pi.neg_apply, add_mul, mul_neg, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, Finset.sum_sub_distrib]
    have : ∑ i : Fin n, ay i * bx i = ∑ i : Fin n, bx i * ay i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [this]
    ring_nf
    simp only [Finset.sum_neg_distrib]
    ring

theorem center_iff {n : ℕ} (a : Heis n) : (∀ b : Heis n, a * b = b * a) ↔ a.x = 0 ∧ a.y = 0 := by
  constructor
  · intro h
    constructor
    · funext i
      have := congrArg Heis.z (h ⟨0, Pi.single i 1, 0⟩)
      simp only [mul_eq, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at this
      simp only [Pi.zero_apply]
      linarith
    · funext i
      have := congrArg Heis.z (h ⟨Pi.single i 1, 0, 0⟩)
      simp only [mul_eq, Pi.single_apply, ite_mul, one_mul, zero_mul, 
        Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero] at this
      simp only [Pi.zero_apply]
      linarith
  · rintro ⟨hx, hy⟩ b
    rcases a with ⟨ax, ay, az⟩
    simp only at hx hy
    subst hx hy
    simp only [mul_eq, Heis.mk.injEq, Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero]
    refine ⟨?_, ?_, ?_⟩ <;> abel

end OMA.X127232

theorem OMA.solution : type_of% @OMA.S_mo_127232.main := by
  intro n
  refine ⟨OMA.X127232.comm_eq, OMA.X127232.center_iff, ?_⟩
  intro a b c
  rw [OMA.X127232.comm_eq]
  exact ((OMA.X127232.center_iff _).2 ⟨rfl, rfl⟩ c)
