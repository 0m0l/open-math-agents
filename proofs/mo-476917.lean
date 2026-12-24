import OMAStatements.S_mo_476917
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

open OMA.S_mo_476917

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_476917.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G W _ _ R r g h
    unfold sklyaninCoboundary
    rw [R.ad_mul, sub_eq_add_neg (R.Ad h r), R.ad_add, R.ad_neg]
    abel
  · intro G W _ _ R c hc
    have hz : c 1 = 0 := by
      have e := hc 1 1
      rw [one_mul, R.ad_one] at e
      exact add_left_cancel (e.symm.trans (add_zero (c 1)).symm)
    refine ⟨hz, fun g => eq_neg_of_add_eq_zero_left ?_⟩
    rw [← hc, inv_mul_cancel, hz]
  · intro K _ u v w
    simp [bBracket, bDelta, bWedge, bAdLie]
    repeat' constructor
    all_goals ring
  · rintro K _ _ ⟨r, hr⟩
    have e := hr (0, 1)
    simp [bDelta, bAdLie] at e
  · intro K _ g h k u v w
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [bMul, BPlus.mk.injEq, mul_inv_rev]
      constructor <;> ring
    · simp [bMul, bOne]
    · simp [bMul, bOne]
    · simp [bMul, bInv, bOne, mul_inv_cancel₀ g.ha]
    · simp [bMul, bInv, bOne, inv_mul_cancel₀ g.ha]
    · simp only [bAd, bBracket, Prod.mk.injEq]
      exact ⟨trivial, by ring⟩
    · simp only [bWedge, bAd, bAdWedge]
      ring
    · simp only [bAdWedge, bMul]
      ring
    · simp only [bCocycle, bMul, bAdWedge]
      rw [mul_add, mul_assoc g.a h.a (h.a⁻¹ * g.b), mul_inv_cancel_left₀ h.ha]
      ring
  · intro K _ φ hc hd hu g
    have e : bMul (⟨1, g.a * g.b, one_ne_zero⟩ : BPlus K) ⟨g.a, 0, g.ha⟩ = g := by
      simp [bMul, inv_mul_cancel_left₀ g.ha]
    calc
      φ g = φ (bMul ⟨1, g.a * g.b, one_ne_zero⟩ ⟨g.a, 0, g.ha⟩) := congrArg φ e.symm
      _ = bCocycle g := by rw [hc, hu, hd]; simp [bAdWedge, bCocycle]
  · intro K _ a b f g h s t
    refine ⟨?_, ?_, ?_⟩ <;> simp only [poissonB, poissonJet1] <;> ring
  · intro K _ g h f j
    simp only [poissonProd, poissonB, bMul]
    ring
  · intro K _ a b
    simp [poissonB]
