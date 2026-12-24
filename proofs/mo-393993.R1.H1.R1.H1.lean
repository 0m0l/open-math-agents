import OMAReductions.R_mo_393993_R1_H1_R1

/-!
# The bounded-residue recurrence is the decimal suffix of the stripped factorial

Write `X = n! / 10^v` with `v` the `10`-adic valuation of `n!`. In `ZMod (5^256)` the recurrence
satisfies `r n = 2⁻¹^256 * C(n!)`, where `C(t) = (t / 5^(v₅ t)) * 2⁻¹^(v₅ t)` is the
multiplicative corrected factor of the parent reduction, and `C(n!) = X` there.
Hence `X ≡ 2^256 * r n` modulo `5^256`. For `n ≥ 1028` the number `X` is divisible by `2^256`,
so the congruence also holds modulo `2^256`, hence modulo `10^256`. Finally `r n < 5^256`,
so `2^256 * r n < 10^256` is the residue itself.
-/

open Fact393

namespace MO393993Suffix

private lemma inv_two_cast :
    ((((5 ^ 256 + 1) / 2 : ℕ)) : ZMod (5 ^ 256)) = (2 : ZMod (5 ^ 256))⁻¹ := by
  have hdvd : 2 ∣ 5 ^ 256 + 1 :=
    even_iff_two_dvd.mp (Odd.add_one (Odd.pow (by decide : Odd (5 : ℕ))))
  have e : 2 * ((5 ^ 256 + 1) / 2) = 5 ^ 256 + 1 := Nat.mul_div_cancel' hdvd
  have h : (2 : ZMod (5 ^ 256)) * ((((5 ^ 256 + 1) / 2 : ℕ)) : ZMod (5 ^ 256)) = 1 := by
    calc (2 : ZMod (5 ^ 256)) * ((((5 ^ 256 + 1) / 2 : ℕ)) : ZMod (5 ^ 256))
        = ((2 * ((5 ^ 256 + 1) / 2) : ℕ) : ZMod (5 ^ 256)) := by
          rw [Nat.cast_mul, Nat.cast_ofNat]
      _ = ((5 ^ 256 + 1 : ℕ) : ZMod (5 ^ 256)) := by rw [e]
      _ = 1 := by rw [Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  exact (ZMod.inv_eq_of_mul_eq_one (5 ^ 256) 2 _ h).symm

private lemma r_cast (r : ℕ → ℕ)
    (h0 : r 0 = ((5 ^ 256 + 1) / 2) ^ 256 % 5 ^ 256)
    (hs : ∀ i : ℕ, r (i + 1) = r i * ((i + 1) / 5 ^ padicValNat 5 (i + 1)) *
      (((5 ^ 256 + 1) / 2) ^ padicValNat 5 (i + 1) % 5 ^ 256) % 5 ^ 256) (n : ℕ) :
    ((r n : ℕ) : ZMod (5 ^ 256)) = (2 : ZMod (5 ^ 256))⁻¹ ^ 256 *
      (fun (k t : ℕ) => ((t / 5^(padicValNat 5 t) : ℕ) : ZMod (5^k)) *
        (2 : ZMod (5^k))⁻¹ ^ padicValNat 5 t) 256 n.factorial := by
  induction n with
  | zero =>
    rw [h0, ZMod.natCast_mod, Nat.cast_pow, inv_two_cast, Nat.factorial_zero, corrected_one, mul_one]
  | succ i ih =>
    rw [hs i, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow, inv_two_cast,
      ih, Nat.factorial_succ, corrected_mul _ (Nat.succ_ne_zero i) (Nat.factorial_ne_zero i)]
    dsimp only
    ring

end MO393993Suffix

open MO393993Suffix in
theorem OMA.solution : OMA.R_mo_393993_R1_H1_R1.H1 := by
  intro r h0 hstep n hn
  have h0' : r 0 = ((5 ^ 256 + 1) / 2) ^ 256 % 5 ^ 256 := h0
  have hs : ∀ i : ℕ, r (i + 1) = r i * ((i + 1) / 5 ^ padicValNat 5 (i + 1)) *
      (((5 ^ 256 + 1) / 2) ^ padicValNat 5 (i + 1) % 5 ^ 256) % 5 ^ 256 := hstep
  have hr := r_cast r h0' hs n
  have hX5 : ((n.factorial / 10 ^ padicValNat 10 n.factorial : ℕ) : ZMod (5 ^ 256)) =
      ((2 ^ 256 * r n : ℕ) : ZMod (5 ^ 256)) := by
    rw [← corrected_factorial_eq, Nat.cast_mul, hr, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← mul_pow,
      ZMod.mul_inv_of_unit _ (two_unit 256), one_pow, one_mul]
  have h5 : n.factorial / 10 ^ padicValNat 10 n.factorial ≡ 2 ^ 256 * r n [MOD 5 ^ 256] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp hX5
  have hd : 2 ^ 256 ∣ n.factorial / 10 ^ padicValNat 10 n.factorial :=
    stripped_divisible (by omega)
  have h2 : n.factorial / 10 ^ padicValNat 10 n.factorial ≡ 2 ^ 256 * r n [MOD 2 ^ 256] :=
    (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
  have hcop : Nat.Coprime (2 ^ 256) (5 ^ 256) := Nat.Coprime.pow _ _ (by decide)
  have h10 : n.factorial / 10 ^ padicValNat 10 n.factorial % (2 ^ 256 * 5 ^ 256) =
      2 ^ 256 * r n % (2 ^ 256 * 5 ^ 256) :=
    (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h2, h5⟩
  have hlt : r n < 5 ^ 256 := by
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
    rw [hs i]
    exact Nat.mod_lt _ (by positivity)
  have hten : (10 : ℕ) ^ 256 = 2 ^ 256 * 5 ^ 256 := by
    rw [← mul_pow]
    norm_num
  rw [hten, h10]
  exact Nat.mod_eq_of_lt (mul_lt_mul_of_pos_left hlt (by positivity))
