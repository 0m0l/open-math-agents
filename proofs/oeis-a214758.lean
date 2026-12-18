import OMAStatements.S_oeis_a214758
import Mathlib

open OMA.S_oeis_a214758

namespace OMA.P_oeis_a214758

/-- Every base coprime to `m` has `b ^ e ≡ 1 (mod m)`. -/
def P (m e : ℕ) : Prop := ∀ b : ℕ, Nat.Coprime b m → b ^ e ≡ 1 [MOD m]

theorem base {p e : ℕ} (hp : p.Prime) (he : p - 1 ∣ e) : P p e := by
  intro b hb
  obtain ⟨t, rfl⟩ := he
  simpa [pow_mul, Nat.totient_prime hp] using (Nat.ModEq.pow_totient hb).pow t

theorem mul {m k e : ℕ} (h1 : P m e) (h2 : P k e) (c : Nat.Coprime m k) : P (m * k) e :=
  fun b hb => (Nat.modEq_and_modEq_iff_modEq_mul c).1
    ⟨h1 b (hb.coprime_dvd_right (Dvd.intro _ rfl)), h2 b (hb.coprime_dvd_right (Dvd.intro_left _ rfl))⟩

/-- Korselt's criterion, in the direction needed here. -/
theorem car {n : ℕ} (h : P n (n - 1)) (h1 : 1 < n) (hn : ¬ n.Prime) : IsCarmichael n :=
  ⟨h1, hn, fun b hb => Eq.trans (h b hb) (Nat.mod_eq_of_lt h1)⟩

end OMA.P_oeis_a214758

open OMA.P_oeis_a214758 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a214758.main) := by
  intro h
  have k1 : IsCarmichael 46657 := car (n := 13 * 37 * 97)
    (mul (mul (base (by norm_num) (by norm_num)) (base (by norm_num) (by norm_num)) (by norm_num))
      (base (by norm_num) (by norm_num)) (by norm_num)) (by norm_num) (by norm_num)
  have k2 : IsCarmichael 29341 := car (n := 13 * 37 * 61)
    (mul (mul (base (by norm_num) (by norm_num)) (base (by norm_num) (by norm_num)) (by norm_num))
      (base (by norm_num) (by norm_num)) (by norm_num)) (by norm_num) (by norm_num)
  have k3 : IsCarmichael 63973 := car (n := 7 * 13 * 19 * 37)
    (mul (mul (mul (base (by norm_num) (by norm_num)) (base (by norm_num) (by norm_num))
      (by norm_num)) (base (by norm_num) (by norm_num)) (by norm_num))
      (base (by norm_num) (by norm_num)) (by norm_num)) (by norm_num) (by norm_num)
  have := (h 46657 29341 63973 k1 k2 k3 (by norm_num) (by norm_num) (by norm_num)).1
  norm_num at this
