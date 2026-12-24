import OMAStatements.S_mo_448009
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_448009.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Over finite field k, |k^*| = |k| - 1 != |k|
    intro k _ _
    haveI : DecidableEq k := Classical.decEq k
    have hcard : Nat.card kˣ = Nat.card k - 1 := by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units k]
    refine ⟨hcard, ⟨fun e ↦ ?_⟩⟩
    have heq : Nat.card kˣ = Nat.card k := by
      simpa [Nat.card_eq_fintype_card] using Fintype.card_congr e
    have hpos : 0 < Nat.card k := Nat.card_pos
    omega
  · -- 2. Over any char-p field k, G_m[p] = 1 != G_a[p] = G_a
    intro k _ p _ hp
    have : Fact (Nat.Prime p) := ⟨hp⟩
    have hgm : ∀ u : kˣ, u ^ p = 1 ↔ u = 1 := fun u ↦ by
      constructor
      · intro hup
        have hval : (u : k) ^ p = 1 := by rw [← Units.val_pow_eq_pow_val, hup, Units.val_one]
        have hfrob : ((u : k) - 1) ^ p = 0 := by
          rw [show ((u : k) - 1) ^ p = frobenius k p ((u : k) - 1) from rfl,
            map_sub, map_one]
          change (u : k) ^ p - 1 = 0
          rw [hval, sub_self]
        exact Units.ext (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hfrob))
      · rintro rfl; simp
    have hga : ∀ x : k, p • x = 0 := fun x ↦ by
      rw [nsmul_eq_mul, CharP.cast_eq_zero k p, zero_mul]
    refine ⟨hgm, hga, ⟨fun e ↦ ?_⟩⟩
    let y : Multiplicative k := Multiplicative.ofAdd (1 : k)
    have hy_ne : y ≠ 1 := by
      intro h0
      have : (1 : k) = 0 := congrArg Multiplicative.toAdd h0
      exact one_ne_zero this
    have hyp : y ^ p = 1 := by
      change Multiplicative.ofAdd (p • (1 : k)) = 1
      rw [hga 1]; rfl
    let u : kˣ := e.symm y
    have hup : u ^ p = 1 := by
      rw [← map_pow, hyp, map_one]
    have hu1 : u = 1 := (hgm u).mp hup
    have hy1 : y = 1 := by
      have := congrArg e hu1
      simpa [u] using this
    exact hy_ne hy1
  · -- 3. Bezout gcd = 1 condition
    intro r m ⟨a, ha⟩ d hd
    have hd1 : (d : ℤ) ∣ 1 := by
      rw [← ha]
      refine Finset.dvd_sum fun i _ ↦ ?_
      exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (hd i)) (a i)
    exact_mod_cast Int.eq_one_of_dvd_one (Int.natCast_nonneg d) hd1
  · -- 4. Inversion bijections on G_m and G_a
    intro k _
    exact ⟨Function.Involutive.bijective (fun u : kˣ ↦ inv_inv u),
      Function.Involutive.bijective (fun x : k ↦ neg_neg x)⟩
