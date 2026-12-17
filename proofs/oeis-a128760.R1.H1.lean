import OMAReductions.R_oeis_a128760_R1
import Mathlib

namespace OMA.R_oeis_a128760_R1

private lemma pow_mod_period {m x p : ℕ} (h : x ^ p ≡ 1 [MOD m]) (n : ℕ) :
    x ^ n ≡ x ^ (n % p) [MOD m] := by
  conv_lhs => rw [← Nat.mod_add_div n p, pow_add, pow_mul]
  simpa only [one_pow, mul_one] using (Nat.ModEq.refl (x ^ (n % p))).mul (h.pow (n / p))

/- Write the two powers of 3 as `9^a` and `9^b`. Modulo 32, their sum can be 2
only if `a + b ≡ 0 [MOD 4]`. In particular they have the same parity. Modulo 5,
they must both be odd and the exponent of 2 must be a multiple of 4. Modulo 17
the only remaining pair is `a ≡ b ≡ 1 [MOD 8]`, which contradicts the condition
modulo 32. The finite check uses 85 for the congruences modulo 5 and 17. -/
private lemma residue_obstruction : ∀ a b r : Fin 8,
    (9 ^ a.val + 9 ^ b.val) % 32 = 2 →
    (9 ^ a.val + 9 ^ b.val) % 85 = (2 + 2 ^ r.val) % 85 → False := by
  decide

end OMA.R_oeis_a128760_R1

open OMA.R_oeis_a128760_R1 in
theorem OMA.solution : OMA.R_oeis_a128760_R1.H1 := by
  refine ⟨18, ?_⟩
  intro k j l _ hj hl heq
  by_cases hk : k ≤ 4
  · have h : 2 ^ k ≤ (2 : ℕ) ^ 4 := Nat.pow_le_pow_right (by decide) hk
    omega
  let a := j / 2
  let b := l / 2
  have hja : j = 2 * a := by omega
  have hlb : l = 2 * b := by omega
  have heq' : 2 + 2 ^ k = 9 ^ a + 9 ^ b := by
    simpa only [hja, hlb, pow_mul, show (3 : ℕ) ^ 2 = 9 by decide] using heq
  have ha := pow_mod_period (show (9 : ℕ) ^ 8 ≡ 1 [MOD 2720] by decide) a
  have hb := pow_mod_period (show (9 : ℕ) ^ 8 ≡ 1 [MOD 2720] by decide) b
  have hr := pow_mod_period (show (2 : ℕ) ^ 8 ≡ 1 [MOD 85] by decide) k
  have hdiv : 32 ∣ (2 : ℕ) ^ k := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show 5 ≤ k by omega)
    rw [hd, pow_add]
    exact dvd_mul_right 32 (2 ^ d)
  have h32 : 2 + 2 ^ k ≡ 2 [MOD 32] := by
    have hzero : (2 : ℕ) ^ k ≡ 0 [MOD 32] := by
      simpa only [Nat.ModEq, Nat.zero_mod] using Nat.mod_eq_zero_of_dvd hdiv
    simpa only [add_zero] using (Nat.ModEq.refl 2).add hzero
  have h85 : 2 + 2 ^ k ≡ 2 + 2 ^ (k % 8) [MOD 85] := (Nat.ModEq.refl 2).add hr
  rw [heq'] at h32 h85
  have hsum := ha.add hb
  have ha32 := (hsum.of_dvd (show 32 ∣ 2720 by decide)).symm.trans h32
  have ha85 := (hsum.of_dvd (show 85 ∣ 2720 by decide)).symm.trans h85
  exact (residue_obstruction ⟨a % 8, Nat.mod_lt _ (by decide)⟩
    ⟨b % 8, Nat.mod_lt _ (by decide)⟩ ⟨k % 8, Nat.mod_lt _ (by decide)⟩ ha32 ha85).elim
