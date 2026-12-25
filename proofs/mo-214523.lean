import OMAStatements.S_mo_214523
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_214523.main := by
  refine ⟨?_, ?_⟩
  · dsimp only
    haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
    refine ⟨by norm_num, by decide, by decide, by norm_num, ?_⟩
    have hval : (3 ^ 3 * 5 ^ 3 * 17 ^ 3 - -(3 ^ 3 * 5 ^ 3) : ℤ) = 2 * (3 ^ 6 * 5 ^ 3 * 7 * 13) := by norm_num
    have hself : padicValInt 2 (2 : ℤ) = 1 := by exact_mod_cast padicValNat.self (p := 2) (by decide : 1 < 2)
    rw [hval, padicValInt.mul (by norm_num) (by norm_num), hself]
    have hodd : padicValInt 2 (3 ^ 6 * 5 ^ 3 * 7 * 13 : ℤ) = 0 := by
      rw [padicValInt.eq_zero_iff]
      right; right; norm_num
    rw [hodd, add_zero]
  · intro p hp n ζ hζ
    have hpow : ‖ζ‖ ^ (p ^ n) = 1 := by rw [← norm_pow, hζ, norm_one]
    have hpos : p ^ n ≠ 0 := pow_ne_zero n hp.out.ne_zero
    have hnorm : ‖ζ‖ = 1 := by
      rcases lt_trichotomy ‖ζ‖ 1 with hlt | heq | hgt
      · exfalso; have := pow_lt_one₀ (norm_nonneg ζ) hlt hpos; linarith
      · exact heq
      · exfalso; have := one_lt_pow₀ hgt hpos; linarith
    have hmod : (PadicInt.toZMod ζ) ^ (p ^ n) = 1 := by
      rw [← map_pow, hζ, map_one]
    have hsub : PadicInt.toZMod (ζ - 1) = 0 := by
      have hfrob : ∀ m : ℕ, ∀ x : ZMod p, x ^ (p ^ m) = x := by
        intro m x
        induction m with
        | zero => simp
        | succ k ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
      rw [map_sub, map_one, ← hfrob n (PadicInt.toZMod ζ), hmod, sub_self]
    have hnu : ¬ IsUnit (ζ - 1) := by
      have hker : ζ - 1 ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := hsub
      rw [PadicInt.ker_toZMod] at hker
      exact (IsLocalRing.mem_maximalIdeal (ζ - 1)).mp hker
    have hlt1 : ‖ζ - 1‖ < 1 :=
      lt_of_le_of_ne (PadicInt.norm_le_one _) fun h1 ↦ hnu (PadicInt.isUnit_iff.mpr h1)
    exact ⟨hnorm, PadicInt.isUnit_iff.mpr hnorm, hlt1⟩
