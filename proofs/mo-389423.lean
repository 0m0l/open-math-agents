import OMAStatements.S_mo_389423
import Mathlib

namespace OMA_H_S
lemma cop (p n : ℕ) (hp : 2 ≤ p) (hn : 1 ≤ n) : Nat.Coprime (p ^ n - 1) p := by
  have h1 : 1 ≤ p ^ n := Nat.one_le_pow _ _ (by omega)
  refine Nat.coprime_of_dvd' (fun k _ hk hkp => ?_)
  have h2 : k ∣ p ^ n := dvd_pow hkp (by omega)
  have := Nat.dvd_sub h2 hk
  rwa [Nat.sub_sub_self h1] at this
end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_389423.main := by
  refine ⟨OMA_H_S.cop, ?_, ?_, ?_⟩
  · intro p hp e
    have h4 : 4 ≤ p ^ 2 := by nlinarith
    have he : 3 ≤ e := by simp only [e]; omega
    have hc : Nat.Coprime e p := OMA_H_S.cop p 2 hp (by norm_num)
    refine ⟨he, hc, fun d hd => ?_, ?_⟩
    · have hd' : Nat.Coprime d p := Nat.Coprime.coprime_dvd_left hd hc
      refine ⟨hd', fun h => ?_⟩
      have := Nat.dvd_gcd h (dvd_refl p)
      rw [hd'] at this
      have := Nat.le_of_dvd one_pos this
      omega
    · have : (e:ℝ) ≠ 0 := by
        have : e ≠ 0 := by omega
        exact_mod_cast this
      field_simp
  · intro p a b ha hb
    exact Nat.Coprime.mul ha hb
  · intro p n hp hn
    have h1 : 1 ≤ p ^ n := Nat.one_le_pow _ _ (by omega)
    have key : (p : ZMod (p ^ n - 1)) * (p ^ (n - 1) : ZMod (p ^ n - 1)) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
      have := ZMod.natCast_self (p ^ n - 1)
      rw [Nat.cast_sub h1, sub_eq_zero] at this
      simpa using this
    exact ⟨IsUnit.of_mul_eq_one _ key, key⟩
