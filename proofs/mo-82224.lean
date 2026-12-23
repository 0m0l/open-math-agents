import OMAStatements.S_mo_82224
import Mathlib
-- Credit: @pankajarm

namespace OMA.X82224

open OMA.S_mo_82224

theorem card_pts_one (K : Type) [Field K] [Finite K] :
    Nat.card (points K 1) = 1 + Nat.card K := by
  have := Fintype.ofFinite K
  classical
  unfold points
  rw [Nat.card_sum, Nat.card_sum]
  have h1 : Nat.card {q : K × K // q.1 = 1 * q.2 ^ 2} = Nat.card K := by
    apply Nat.card_congr
    exact { toFun := fun q => q.1.2
            invFun := fun z => ⟨(z ^ 2, z), by simp⟩
            left_inv := by
              rintro ⟨⟨a, b⟩, h⟩
              simp only [one_mul] at h
              subst h; rfl
            right_inv := fun z => rfl }
  have h2 : Nat.card {z : K // 1 * z ^ 2 = 0} = 1 := by
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨0, by simp⟩, ?_⟩
    rintro ⟨z, hz⟩
    simp only [one_mul, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at hz
    subst hz; rfl
  have h3 : Nat.card {_pt : Unit // (1 : K) = 0} = 0 := by
    rw [Nat.card_eq_zero]
    left
    constructor
    rintro ⟨_, h⟩
    exact one_ne_zero h
  rw [h1, h2, h3]; ring

theorem card_pts_zero (K : Type) [Field K] [Finite K] :
    Nat.card (points K 0) = 1 + 2 * Nat.card K := by
  have := Fintype.ofFinite K
  classical
  unfold points
  rw [Nat.card_sum, Nat.card_sum]
  have h1 : Nat.card {q : K × K // q.1 = 0 * q.2 ^ 2} = Nat.card K := by
    apply Nat.card_congr
    exact { toFun := fun q => q.1.2
            invFun := fun z => ⟨(0, z), by simp⟩
            left_inv := by
              rintro ⟨⟨a, b⟩, h⟩
              simp only [zero_mul] at h
              subst h; rfl
            right_inv := fun z => rfl }
  have h2 : Nat.card {z : K // 0 * z ^ 2 = 0} = Nat.card K := by
    apply Nat.card_congr
    exact { toFun := fun q => q.1
            invFun := fun z => ⟨z, by simp⟩
            left_inv := fun q => rfl
            right_inv := fun z => rfl }
  have h3 : Nat.card {_pt : Unit // (0 : K) = 0} = 1 := by
    rw [Nat.card_eq_one_iff_exists]
    exact ⟨⟨(), rfl⟩, fun x => Subsingleton.elim _ _⟩
  rw [h1, h2, h3]; ring

theorem sol : type_of% @OMA.S_mo_82224.main := by
  intro p hp
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ⟨⟨hp0, ?_⟩, ?_, ?_, ?_⟩
  · intro x y z
    constructor
    · intro h
      calc x * (p * y) = p * (x * y) := by ring
        _ = p * z ^ 2 := by rw [h]
    · intro h
      have : (p : ℂ) * (x * y) = p * z ^ 2 := by rw [← h]; ring
      exact mul_left_cancel₀ hp0 this
  · rintro ⟨x, y, z, hne, -, hy, hx, hz⟩
    subst hx; subst hy
    have : z = 0 := by
      have h2 : (2 * (p : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hp0
      have : (2 * (p : ℂ)) * z = 0 := hz
      exact (mul_eq_zero.mp this).resolve_left h2
    subst this
    simp at hne
  · exact ⟨0, 0, 1, by simp, by simp, rfl, rfl, by simp⟩
  · intro r hr K _ _ _ hK
    have hpK : ((p : ℕ) : K) = 0 := CharP.cast_eq_zero K p
    have e : points K ((p : ℕ) : K) = points K 0 := by rw [hpK]
    refine ⟨?_, ?_, ?_, e⟩
    · rw [card_pts_one, hK]; unfold poleSum; ring
    · rw [e, card_pts_zero, hK]; unfold poleSum; ring
    · unfold poleSum
      have : 0 < p ^ r := pow_pos hp.pos r
      omega

end OMA.X82224

theorem OMA.solution : type_of% @OMA.S_mo_82224.main := OMA.X82224.sol
