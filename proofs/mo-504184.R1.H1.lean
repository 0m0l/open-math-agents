import OMAReductions.R_mo_504184_R1
import Mathlib

/-! The witness `k = 30004`: it is not divisible by three and `30004 ^ 2 + 1 = 900240017` is
prime. Primality is checked by a trial-division function `noDiv` evaluated in the kernel,
together with its soundness lemma `prime_of_noDiv`. -/

namespace OMA.P_mo_504184_R1_H1

/-- Trial division by `d, d+1, …` while `d * d ≤ p`, for at most `fuel` steps. -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => if p < d * d then true else if p % d = 0 then false else noDiv p fuel (d + 1)

theorem noDiv_sound (p : ℕ) : ∀ fuel d, noDiv p fuel d = true →
    ∀ m, d ≤ m → m < d + fuel → m * m ≤ p → ¬ m ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro d _ m h1 h2; omega
  | succ n ih =>
    intro d h m hdm hmd hmm hdvd
    simp only [noDiv] at h
    split at h
    · rename_i hlt
      have := Nat.mul_le_mul hdm hdm
      omega
    · split at h
      · exact absurd h (by simp)
      · rename_i hmod
        rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
        · exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (d + 1) h m hlt (by omega) hmm hdvd

theorem prime_of_noDiv {p fuel : ℕ} (hp : 2 ≤ p) (hf : p < (2 + fuel) * (2 + fuel))
    (h : noDiv p fuel 2 = true) : p.Prime := by
  by_contra hnp
  have hm := Nat.minFac_sq_le_self (by omega) hnp
  have h2 : 2 ≤ p.minFac := (Nat.minFac_prime (by omega)).two_le
  have hlt : p.minFac < 2 + fuel := by
    by_contra hc
    have := Nat.mul_le_mul (not_lt.mp hc) (not_lt.mp hc)
    rw [sq] at hm
    omega
  exact noDiv_sound p fuel 2 h p.minFac h2 hlt (by rw [sq] at hm; exact hm) (Nat.minFac_dvd p)

end OMA.P_mo_504184_R1_H1

open OMA.P_mo_504184_R1_H1 in
theorem OMA.solution : OMA.R_mo_504184_R1.H1 :=
  ⟨30004, by norm_num, by norm_num, prime_of_noDiv (fuel := 30004) (by norm_num) (by norm_num) (by decide +kernel)⟩
