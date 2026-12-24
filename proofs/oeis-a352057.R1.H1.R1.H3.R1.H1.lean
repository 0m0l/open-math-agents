import OMAReductions.R_oeis_a352057_R1_H1_R1_H3_R1

/-!
The seven-digit cores use digits zero and three, so one bit per decimal
position suffices. The 5-adic gap rules out all shifts k ≥ 21 at once.
The remaining square-root checks use exact natural-number arithmetic.
-/

namespace OMA.A352057SevenDigits

open OMA.S_oeis_a352057

def core : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, w => 3*(w%2) + 10*core d (w/2)

lemma encode (d u : ℕ) (hu : u < 10^d) (hd : NonzeroDigitsAre u 3) :
    ∃ w : ℕ, w < 2^d ∧ core d w = u := by
  induction d generalizing u with
  | zero =>
    refine ⟨0, by decide, ?_⟩
    simp at hu
    simp [core, hu]
  | succ d ih =>
    obtain ⟨⟨b, hb⟩, rest⟩ := OMA.R_oeis_a352057_R1.peel hd
    rw [pow_succ] at hu
    obtain ⟨w, hw, hc⟩ := ih (u/10) (by omega) rest
    have hb2 := b.isLt
    refine ⟨2*w+b.val, by rw [pow_succ]; omega, ?_⟩
    rw [core, show (2*w+b.val)%2 = b.val by omega,
      show (2*w+b.val)/2 = w by omega, hc]
    omega

lemma too_many_shifts (k : ℕ) (hk : 21 ≤ k) :
    3200000001 * 10^k < (5^(k+1)-1)^2 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ h =>
    have hscale : (5^(k+1)-1)*4 ≤ 5^((k+1)+1)-1 := by
      rw [pow_succ (5:ℕ) (k+1)]
      omega
    have hpow := Nat.pow_le_pow_left hscale 2
    rw [mul_pow] at hpow
    rw [pow_succ (10:ℕ) k]
    nlinarith only [h, hpow]

set_option maxHeartbeats 4000000 in
lemma table : ∀ w : Fin 128, ∀ e : Fin 21,
    let v := 10^e.val * core 7 w.val
    1000 ≤ v → (320*v+1).sqrt^2 ≠ 320*v+1 := by decide +kernel

end OMA.A352057SevenDigits

theorem OMA.solution : OMA.R_oeis_a352057_R1_H1_R1_H3_R1.H1 := by
  intro k u small unit digits large y hy
  have gap := OMA.R_oeis_a352057_R1_H1_R1_H3_R1.five_gap
    (show 0 < u by omega) hy
  have cap : k < 21 := by
    by_contra! h
    have growth := OMA.A352057SevenDigits.too_many_shifts k h
    have bound := Nat.mul_le_mul_left (10^k) (show u ≤ 9999999 by omega)
    have pos : 0 < (10:ℕ)^k := by positivity
    nlinarith only [growth, gap, bound, pos]
  obtain ⟨w, hw, hcode⟩ := OMA.A352057SevenDigits.encode 7 u small digits
  have check := OMA.A352057SevenDigits.table ⟨w, hw⟩ ⟨k, cap⟩
  dsimp only at check
  rw [hcode] at check
  apply check large
  rw [← hy, Nat.sqrt_eq' y]
