import OMAReductions.R_mo_496608_R1_H2_R1
import Mathlib

-- Credit: @pankajarm

theorem OMA.solution : OMA.R_mo_496608_R1_H2_R1.H1 := by
  classical
  intro n m h
  choose K F hK using h
  let : ∀ N, Field (K N) := F
  choose x hx using fun N => (hK N).2
  let R := ∀ N, K N
  -- Quotient the product by a maximal ideal containing all eventually zero sequences.
  let I : Ideal R := {
    carrier := {f | ∃ b : ℕ, ∀ N ≥ b, f N = 0}
    zero_mem' := ⟨0, fun _ _ => rfl⟩
    add_mem' := by
      rintro f g ⟨b, hb⟩ ⟨c, hc⟩
      refine ⟨max b c, fun N hN => ?_⟩
      change f N + g N = 0
      rw [hb N (le_of_max_le_left hN), hc N (le_of_max_le_right hN), add_zero]
    smul_mem' := by
      rintro f g ⟨b, hb⟩
      refine ⟨b, fun N hN => ?_⟩
      change f N * g N = 0
      rw [hb N hN, mul_zero] }
  have hI : I ≠ ⊤ := by
    rw [Ideal.ne_top_iff_one]
    rintro ⟨b, hb⟩
    exact one_ne_zero (show (1 : K b) = 0 from hb b le_rfl)
  obtain ⟨J, hJ, hIJ⟩ := Ideal.exists_le_maximal I hI
  let : Field (R ⧸ J) := Ideal.Quotient.field J
  let π := Ideal.Quotient.mk J
  -- Each positive integer has an inverse in every sufficiently late coordinate.
  have hz : CharZero (R ⧸ J) := by
    apply charZero_of_inj_zero
    intro k hk
    by_contra hne
    let invk : R := fun N => (k : K N)⁻¹
    have hu : π ((k : R) * invk) = π 1 := by
      apply Ideal.Quotient.eq.mpr
      apply hIJ
      refine ⟨k, fun N hN => ?_⟩
      have hnk : (k : K N) ≠ 0 := by
        intro he
        have hd := (ringChar.spec (K N) k).mp he
        exact (not_lt_of_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd))
          (lt_of_le_of_lt hN (hK N).1)
      change (k : K N) * (k : K N)⁻¹ - 1 = 0
      rw [mul_inv_cancel₀ hnk, sub_self]
    rw [map_mul, map_natCast, hk, zero_mul, map_one] at hu
    exact zero_ne_one hu
  let v : Fin m → Fin n → R := fun i a N => x N i a
  refine ⟨R ⧸ J, inferInstance, hz, fun i a => π (v i a), ?_⟩
  intro i j hij
  have hp : (∏ a, (v i a - v j a)) ^ 2 = (1 : R) := by
    funext N
    let proj : R →+* K N := Pi.evalRingHom K N
    change proj ((∏ a, (v i a - v j a)) ^ 2) = proj 1
    simp only [map_pow, map_prod, map_sub, map_one]
    exact hx N i j hij
  simpa only [map_pow, map_prod, map_sub, map_one] using congrArg π hp
