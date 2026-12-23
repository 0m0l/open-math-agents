import OMAStatements.S_mo_359442

open OMA.S_mo_359442

namespace OMA.P_mo_359442

theorem key {G : Type*} [AddCommGroup G] (p : ℕ) [Fact p.Prime] (f g : G →+ ZMod p) (P Q : G)
    (hinj : Function.Injective (fun S : G => (p : ℤ) • S))
    (hdet : f P * g Q - f Q * g P ≠ 0) :
    ∀ n : ℕ, ∀ a b : ℤ, a.natAbs + b.natAbs = n → a • P + b • Q = 0 → a = 0 ∧ b = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b hn h
  have h1 : (a : ZMod p) * f P + (b : ZMod p) * f Q = 0 := by
    have := congrArg f h
    simpa [map_add, map_zsmul, zsmul_eq_mul] using this
  have h2 : (a : ZMod p) * g P + (b : ZMod p) * g Q = 0 := by
    have := congrArg g h
    simpa [map_add, map_zsmul, zsmul_eq_mul] using this
  have ha : (a : ZMod p) = 0 := by
    have : (a : ZMod p) * (f P * g Q - f Q * g P) = 0 := by
      linear_combination (g Q) * h1 - (f Q) * h2
    exact (mul_eq_zero.mp this).resolve_right hdet
  have hb : (b : ZMod p) = 0 := by
    have : (b : ZMod p) * (f P * g Q - f Q * g P) = 0 := by
      linear_combination (f P) * h2 - (g P) * h1
    exact (mul_eq_zero.mp this).resolve_right hdet
  obtain ⟨a', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha
  obtain ⟨b', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb
  have h' : a' • P + b' • Q = 0 := by
    apply hinj
    show (p : ℤ) • (a' • P + b' • Q) = (p : ℤ) • 0
    rw [smul_zero, smul_add, smul_smul, smul_smul]
    exact h
  have hp2 := (Fact.out : p.Prime).two_le
  by_cases hz : a'.natAbs + b'.natAbs = 0
  · have ha0 : a' = 0 := by omega
    have hb0 : b' = 0 := by omega
    subst ha0 hb0
    simp
  · have hlt : a'.natAbs + b'.natAbs < n := by
      rw [← hn, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
      have : 0 < a'.natAbs + b'.natAbs := Nat.pos_of_ne_zero hz
      nlinarith
    have := ih _ hlt a' b' rfl h'
    rw [this.1, this.2]
    simp

end OMA.P_mo_359442

theorem OMA.solution : type_of% @OMA.S_mo_359442.main := by
  intro F _ _ W V _ _ P Q p _ f g _ _ hinj hdet a b h
  exact OMA.P_mo_359442.key p f g P Q hinj hdet _ a b rfl h
