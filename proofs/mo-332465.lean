import OMAStatements.S_mo_332465
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_332465.main := by
  have hcard : ∀ (p : ℕ) [Fact p.Prime], Nat.card (GaloisField p 2) = p ^ 2 := by
    intro p hp; exact GaloisField.card p 2 (by decide)
  have hfrob : ∀ (p : ℕ) [Fact p.Prime] (a : ZMod p),
      (algebraMap (ZMod p) (GaloisField p 2) a) ^ p = algebraMap (ZMod p) (GaloisField p 2) a := by
    intro p hp a
    rw [← map_pow, ZMod.pow_card]
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    refine ⟨hcard p, fun j ↦ ?_, hfrob p⟩
    have hj : j ^ (p ^ 2) = j := by
      letI : Fintype (GaloisField p 2) := Fintype.ofFinite _
      have := FiniteField.pow_card j
      rwa [← Nat.card_eq_fintype_card, hcard p] at this
    exact ⟨hj, by rw [← pow_mul, ← sq]; exact hj⟩
  · intro p hp a
    by_cases hp2 : p = 2
    · subst hp2
      refine ⟨algebraMap (ZMod 2) (GaloisField 2 2) a, ?_⟩
      rw [← map_pow]
      congr 1
      exact ZMod.pow_card a
    · by_cases ha : a = 0
      · subst ha; exact ⟨0, by simp⟩
      · haveI : Fact p.Prime := hp
        letI : Fintype (GaloisField p 2) := Fintype.ofFinite _
        let α : GaloisField p 2 := algebraMap (ZMod p) (GaloisField p 2) a
        have hα_ne : α ≠ 0 := by
          intro h0
          exact ha ((algebraMap (ZMod p) (GaloisField p 2)).injective (by simpa [α] using h0))
        have hpow_half : α ^ ((p ^ 2 - 1) / 2) = 1 := by
          have hp_odd : Odd p := hp.out.odd_of_ne_two hp2
          have hdiv : (p ^ 2 - 1) / 2 = (p - 1) * ((p + 1) / 2) := by
            obtain ⟨k, hk⟩ := hp_odd
            have h1 : (p ^ 2 - 1) / 2 = 2 * k * (k + 1) := by
              rw [hk]
              have hsq : (2 * k + 1) ^ 2 - 1 = 2 * (2 * k * (k + 1)) := by
                have hge : 1 ≤ (2 * k + 1) ^ 2 := by nlinarith
                zify [hge]; ring
              rw [hsq, Nat.mul_div_cancel_left _ (by decide)]
            rw [h1, hk, show 2 * k + 1 - 1 = 2 * k by omega,
              show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
              Nat.mul_div_cancel_left _ (by decide)]
          rw [hdiv, pow_mul]
          have h1 : α ^ (p - 1) = 1 := by
            dsimp only [α]
            rw [← map_pow, ZMod.pow_card_sub_one_eq_one ha, map_one]
          rw [h1, one_pow]
        have hsq : IsSquare α := by
          have hrc : ringChar (GaloisField p 2) = p := ringChar.eq (GaloisField p 2) p
          rw [FiniteField.isSquare_iff (by rw [hrc]; exact hp2) hα_ne]
          rw [← Nat.card_eq_fintype_card, hcard p,
            show p ^ 2 / 2 = (p ^ 2 - 1) / 2 by
              obtain ⟨k, hk⟩ := hp.out.odd_of_ne_two hp2
              rw [hk, show (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 by ring]
              omega]
          exact hpow_half
        obtain ⟨r, hr⟩ := hsq
        exact ⟨r, by rw [sq, ← hr]⟩
  · intro p hp b c j hj
    have hfp : ∀ x : GaloisField p 2, (x) ^ p = frobenius (GaloisField p 2) p x := fun _ ↦ rfl
    have hroot_p : (j ^ p) ^ 2 + algebraMap (ZMod p) (GaloisField p 2) b * (j ^ p) +
        algebraMap (ZMod p) (GaloisField p 2) c = 0 := by
      have h0 := congrArg (frobenius (GaloisField p 2) p) hj
      rw [map_zero, map_add, map_add, map_mul, map_pow] at h0
      change (j ^ p) ^ 2 + (algebraMap (ZMod p) (GaloisField p 2) b) ^ p * (j ^ p) +
        (algebraMap (ZMod p) (GaloisField p 2) c) ^ p = 0 at h0
      rwa [hfrob p b, hfrob p c] at h0
    refine ⟨hroot_p, fun hne ↦ ?_⟩
    have hdiff : (j - j ^ p) * (j + j ^ p + algebraMap (ZMod p) (GaloisField p 2) b) = 0 := by
      linear_combination hj - hroot_p
    have hsum0 : j + j ^ p + algebraMap (ZMod p) (GaloisField p 2) b = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne.symm)
    have hsum : j + j ^ p = -algebraMap (ZMod p) (GaloisField p 2) b := eq_neg_of_add_eq_zero_left hsum0
    have hprod : j * j ^ p = algebraMap (ZMod p) (GaloisField p 2) c := by
      linear_combination j * hsum0 - hj
    exact ⟨hsum, hprod⟩
