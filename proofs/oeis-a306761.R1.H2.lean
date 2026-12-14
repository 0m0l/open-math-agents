import OMAReductions.R_oeis_a306761_R1
import Mathlib

namespace OeisA306761H2

theorem key_mod (k p : ℕ)
    (h : (Nat.digits 10 (k / p)).sum = (Nat.digits 10 k).sum) : k / p ≡ k [MOD 9] := by
  have h1 := Nat.modEq_nine_digits_sum (k / p)
  have h2 := Nat.modEq_nine_digits_sum k
  rw [h] at h1
  exact h1.trans h2.symm

end OeisA306761H2

theorem OMA.solution : OMA.R_oeis_a306761_R1.H2 := by
  intro n k hk hev
  obtain ⟨_, hdig⟩ := hk
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · simp [h0]
  have h2mem : 2 ∈ k.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp hev, hpos.ne'⟩
  have e2 := OeisA306761H2.key_mod k 2 (hdig 2 h2mem)
  have h3 : 3 ∣ k := by
    obtain ⟨m, hm⟩ := even_iff_two_dvd.mp hev
    rw [hm, Nat.mul_div_cancel_left m (by norm_num)] at e2
    unfold Nat.ModEq at e2
    omega
  have h3mem : 3 ∈ k.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hpos.ne'⟩
  have e3 := OeisA306761H2.key_mod k 3 (hdig 3 h3mem)
  obtain ⟨j, hj⟩ := h3
  rw [hj, Nat.mul_div_cancel_left j (by norm_num)] at e3
  unfold Nat.ModEq at e3
  omega
