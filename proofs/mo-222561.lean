import OMAStatements.S_mo_222561
import Mathlib

open OMA.S_mo_222561

namespace OMA.P_mo_222561

theorem c4_second (a b : Int) : c4E2 a b = 16 * (a * a + 12 * b) := by
  unfold c4E2 c4E1
  ring

theorem disc_second (a b : Int) :
    discE2 a b = 256 * b * (a * a - 4 * b) * (a * a - 4 * b) := by
  unfold discE2 discE1
  ring

theorem small_free {p r : Nat} (hr : 0 < r) (hlt : r < p) : ¬ (p : Int) ∣ (r : Int) := by
  intro h
  exact (Nat.not_le_of_lt hlt) (Nat.le_of_dvd hr (Int.natCast_dvd_natCast.mp h))

theorem mul_free {p : Nat} (hp : IsPrimeNat p) {a b : Int}
    (ha : ¬ (p : Int) ∣ a) (hb : ¬ (p : Int) ∣ b) : ¬ (p : Int) ∣ a * b := by
  intro h
  exact (hp.2 a b h).elim ha hb

theorem pow_free {p : Nat} (hp : IsPrimeNat p) (h1 : ¬ (p : Int) ∣ (1 : Int))
    {a : Int} (ha : ¬ (p : Int) ∣ a) (k : Nat) : ¬ (p : Int) ∣ a ^ k := by
  induction k with
  | zero => simpa using h1
  | succ k ih => simpa only [pow_succ] using mul_free hp ih ha

theorem residue_free {p n : Nat} (h1 : ¬ (p : Int) ∣ (1 : Int)) (hn : n ≠ 0)
    (a : Int) : ¬ (p : Int) ∣ 1 + a * (p : Int) ^ n := by
  intro h
  have hd : (p : Int) ∣ a * (p : Int) ^ n :=
    dvd_mul_of_dvd_right (dvd_pow_self (p : Int) hn) a
  exact h1 (by simpa using dvd_sub h hd)

theorem exact_factor {p k : Nat} {m u : Int} (hp : (p : Int) ≠ 0)
    (hu : ¬ (p : Int) ∣ u) (hm : m = (p : Int) ^ k * u) : HasExactVal p k m := by
  rw [HasExactVal, hm]
  simp only [Int.ofNat_eq_natCast, Nat.cast_pow, pow_succ]
  exact ⟨dvd_mul_right _ _, fun h => hu (Int.dvd_of_mul_dvd_mul_left (pow_ne_zero _ hp) h)⟩

theorem valuations : Part3PadicMinimalWitnesses := by
  intro p hp hp5
  have hp0 : (p : Int) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have h1 : ¬ (p : Int) ∣ (1 : Int) := small_free (r := 1) (by decide) (by omega)
  have h2 : ¬ (p : Int) ∣ (2 : Int) := small_free (r := 2) (by decide) (by omega)
  have h3 : ¬ (p : Int) ∣ (3 : Int) := small_free (r := 3) (by decide) (by omega)
  have h16 : ¬ (p : Int) ∣ (16 : Int) := by
    simpa using pow_free hp h1 h2 4
  have h256 : ¬ (p : Int) ∣ (256 : Int) := by
    simpa using pow_free hp h1 h2 8
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    dsimp only
    simp only [Int.ofNat_eq_natCast, Nat.cast_pow, c4E1, c4_second, discE1, disc_second]
    have hm := residue_free h1 (show n ≠ 0 by omega) (-3)
    have hp' := residue_free h1 (show n ≠ 0 by omega) 12
    have hd := residue_free h1 (show n ≠ 0 by omega) (-4)
    refine ⟨exact_factor hp0 (mul_free hp h16 hm) ?_,
      exact_factor hp0 (mul_free hp h16 hp') ?_,
      exact_factor hp0 (mul_free hp h16 hd) ?_,
      exact_factor hp0 (mul_free hp (mul_free hp h256 hd) hd) ?_⟩
    all_goals (try simp only [two_mul, pow_add]) <;> ring
  · intro n hn
    dsimp only
    simp only [Int.ofNat_eq_natCast, Nat.cast_pow, c4E1, c4_second, discE1, disc_second]
    have hm := residue_free h1 (show n ≠ 0 by omega) (-3)
    have hp' := residue_free h1 (show n ≠ 0 by omega) 12
    have hd := residue_free h1 (show n ≠ 0 by omega) (-4)
    refine ⟨exact_factor hp0 (mul_free hp h16 hm) ?_,
      exact_factor hp0 (mul_free hp h16 hp') ?_,
      exact_factor hp0 (mul_free hp h16 hd) ?_,
      exact_factor hp0 (mul_free hp (mul_free hp h256 hd) hd) ?_⟩
    all_goals (try simp only [two_mul, pow_add]) <;> ring
  · dsimp only
    simp only [Int.ofNat_eq_natCast, Nat.cast_pow, c4E1, c4_second, discE1, disc_second]
    have h48 : ¬ (p : Int) ∣ (-48 : Int) := by
      simpa [Int.dvd_neg] using mul_free hp h16 h3
    have h192 : ¬ (p : Int) ∣ (192 : Int) := by
      simpa using mul_free hp (pow_free hp h1 h2 6) h3
    have h64 : ¬ (p : Int) ∣ (-64 : Int) := by
      simpa [Int.dvd_neg] using pow_free hp h1 h2 6
    have h4096 : ¬ (p : Int) ∣ (4096 : Int) := by
      simpa using pow_free hp h1 h2 12
    exact ⟨exact_factor hp0 h48 (by ring), exact_factor hp0 h192 (by ring),
      exact_factor hp0 h64 (by ring), exact_factor hp0 h4096 (by ring)⟩

end OMA.P_mo_222561

open OMA.P_mo_222561

theorem OMA.solution : type_of% @OMA.S_mo_222561.main := by
  refine ⟨⟨?_, c4_second, disc_second, ?_⟩, valuations⟩
  · intro a b x y h
    calc
      (y * (x * x - b)) * (y * (x * x - b)) * (x * x) =
          (y * y) * (x * x - b)^2 * (x * x) := by ring
      _ = _ := by rw [h]; ring
  · intro a b
    unfold discE2 discE1
    ring
