import OMAStatements.S_mo_383341
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_383341.main := by
  intro p hp
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  refine ⟨fun x hx => ?_, fun f x hx => ?_, ?_⟩
  · rw [← ZMod.natCast_zmod_val x] at hx ⊢
    rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hx
    have hdvd : p ∣ x.val := by
      have hx' : p * p ∣ p * x.val := by rwa [← pow_two]
      exact Nat.dvd_of_mul_dvd_mul_left hp.pos hx'
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨(k : ℤ), ?_⟩
    show (k : ℤ) • (p : ZMod (p ^ 2)) = ((x.val : ℕ) : ZMod (p ^ 2))
    rw [hk, zsmul_eq_mul, Nat.cast_mul]
    push_cast
    ring
  · obtain ⟨k, rfl⟩ := hx
    rw [map_zsmul]
    have : f (p : ZMod (p ^ 2)) = 0 := by
      rw [← nsmul_one, map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [this, smul_zero]
  · refine ⟨(ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)).toAddMonoidHom, fun h => ?_⟩
    have := congrArg (fun g : ZMod (p ^ 2) →+ ZMod p => g 1) h
    simp at this
