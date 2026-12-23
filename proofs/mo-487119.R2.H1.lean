import OMAReductions.R_mo_487119_R2
import Mathlib

/-! Credit: @bigdegenenergy. -/

private theorem gcd_prime_of_not_dvd {p t : ℕ} (hp : p.Prime) (h : ¬ p ∣ t) :
    Nat.gcd p t = 1 := by
  rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p t) with h₁ | h₂
  · exact h₁
  · exact False.elim (h (h₂ ▸ Nat.gcd_dvd_right p t))

private theorem gcd_prime_of_lt {p t : ℕ} (hp : p.Prime) (ht : 0 < t) (hlt : t < p) :
    Nat.gcd p t = 1 :=
  gcd_prime_of_not_dvd hp (fun h => (not_le_of_gt hlt) (Nat.le_of_dvd ht h))

private theorem gcd_sum (p t : ℕ) : Nat.gcd (p + t) t = Nat.gcd p t := by
  exact?

theorem OMA.solution : OMA.R_mo_487119_R2.H1 := by
  unfold OMA.R_mo_487119_R2.H1
  intro k hk hp hq hr j
  have hk3 : 3 ≤ k := by have := hp.two_le; omega
  induction j with
  | zero =>
      intro _
      have hm : 0 < (k + 1) / 2 := by omega
      simp [hm]
  | succ j ih =>
      intro hj
      have hj' : j ≤ k - 1 := by omega
      rw [List.range_succ, List.foldl_append, ih hj']
      by_cases he : j < (k + 1) / 2
      · rw [if_pos he]
        change
          (k + j + Nat.gcd (k + j + (j + 1)) (k + j - k + (j + 1)),
           j + 1 + Nat.gcd (k + j + k - (j + 1)) (j + 1 + (j + 1) - 1)) = _
        have ha : Nat.gcd (k + j + (j + 1)) (k + j - k + (j + 1)) =
            Nat.gcd k (2 * j + 1) := by
          rw [show k + j + (j + 1) = k + (2 * j + 1) by omega,
              show k + j - k + (j + 1) = 2 * j + 1 by omega, gcd_sum]
        have hb : Nat.gcd (k + j + k - (j + 1)) (j + 1 + (j + 1) - 1) = 1 := by
          rw [show k + j + k - (j + 1) = 2 * k - 1 by omega,
              show j + 1 + (j + 1) - 1 = 2 * j + 1 by omega]
          exact gcd_prime_of_lt hq (by omega) (by omega)
        rw [ha, hb]
        by_cases hbnd : j + 1 < (k + 1) / 2
        · rw [if_pos hbnd, gcd_prime_of_lt hp (by omega) (by omega)]
          congr 1 <;> omega
        · rw [if_neg hbnd, show 2 * j + 1 = k by omega, Nat.gcd_self]
          congr 1 <;> omega
      · rw [if_neg he, if_neg (show ¬ j + 1 < (k + 1) / 2 by omega)]
        change
          (2 * k + j - 1 + Nat.gcd (2 * k + j - 1 + (j + 1))
              (2 * k + j - 1 - k + (j + 1)),
           j + 1 + Nat.gcd (2 * k + j - 1 + k - (j + 1))
              (j + 1 + (j + 1) - 1)) = _
        have ha : Nat.gcd (2 * k + j - 1 + (j + 1))
            (2 * k + j - 1 - k + (j + 1)) = 1 := by
          rw [show 2 * k + j - 1 + (j + 1) = k + (k + 2 * j) by omega,
              show 2 * k + j - 1 - k + (j + 1) = k + 2 * j by omega,
              gcd_sum, Nat.gcd_comm k (k + 2 * j), show k + 2 * j = 2 * j + k by omega,
              gcd_sum, Nat.gcd_comm (2 * j) k]
          apply gcd_prime_of_not_dvd hp
          intro hd
          rcases hp.dvd_mul.mp hd with h₂ | hⱼ
          · have := Nat.le_of_dvd (by decide : 0 < 2) h₂
            omega
          · have := Nat.le_of_dvd (show 0 < j by omega) hⱼ
            omega
        have hb : Nat.gcd (2 * k + j - 1 + k - (j + 1)) (j + 1 + (j + 1) - 1) = 1 := by
          rw [show 2 * k + j - 1 + k - (j + 1) = 3 * k - 2 by omega,
              show j + 1 + (j + 1) - 1 = 2 * j + 1 by omega]
          exact gcd_prime_of_lt hr (by omega) (by omega)
        rw [ha, hb]
        congr 1 <;> omega
