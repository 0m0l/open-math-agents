import OMAStatements.S_mo_223752
import Mathlib

open OMA.S_mo_223752

namespace OMA.P_mo_223752

theorem tame_det (a b c d p q r s : Int) (h : p * s - q * r = 1) :
    tameExp a b c d p q r s = b * c - a * d := by
  calc
    tameExp a b c d p q r s = (b * c - a * d) * (p * s - q * r) := by
      unfold tameExp
      ring
    _ = b * c - a * d := by rw [h, mul_one]

theorem pullback_twice (h : RatFun5) (hz : h.deg = 0) :
    cremonaPullbackFun (cremonaPullbackFun h) = h := by
  cases h
  simp only [RatFun5.deg, cremonaPullbackFun] at *
  congr 1 <;> omega

end OMA.P_mo_223752

open OMA.P_mo_223752

theorem OMA.solution : type_of% @OMA.S_mo_223752.main := by
  constructor
  · refine ⟨tame_det, ?_, ?_, ?_, ?_⟩
    · intro m c d
      simp [TameRamified, tameExp]
    · intro m a b
      simp [TameRamified, tameExp]
    · intro m p q r s hm h
      unfold TameRamified
      rw [tame_det _ _ _ _ _ _ _ _ h]
      intro hd
      have hd' : (m : Int) ∣ (1 : Int) := by simpa using hd
      have hn : m ∣ 1 := by exact_mod_cast hd'
      have := Nat.le_of_dvd (by decide : 0 < 1) hn
      omega
    · intro m a b c d p q r s h hd
      unfold TameRamified
      rw [tame_det _ _ _ _ _ _ _ _ h]
      have he : b * c - a * d = -(a * d - b * c) := by ring
      rw [he]
      exact fun hn => hn (by simpa only [dvd_neg] using hd)
  · refine ⟨?_, by decide, ?_, by decide, by decide, ?_, ?_, ⟨rfl, by decide⟩⟩
    · intro h hz
      refine ⟨?_, pullback_twice h hz⟩
      simp only [RatFun5.deg, cremonaPullbackFun] at *
      omega
    · intro D
      cases D <;> decide
    · intro D
      cases D <;> decide
    · intro D
      cases D <;> decide
