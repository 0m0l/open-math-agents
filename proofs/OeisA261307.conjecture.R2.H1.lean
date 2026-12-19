import OMAReductions.R_OeisA261307_conjecture_R2
import Mathlib.Tactic

/-! The largest noncoprime countdown index gives a lower bound on the first jump remainder. -/

private theorem root_bound {q w : ℕ} (hq : 797 ≤ q) (hw : w ^ 2 ≤ 8 * q + 7) :
    10 * w ≤ q + 10 := by
  have hqq : 797 * q ≤ q * q := Nat.mul_le_mul_right q hq
  have hlarge : 100 * (8 * q + 7) < (q + 10) ^ 2 := by
    nlinarith only [hqq, hq]
  by_contra! h
  have hs := Nat.mul_le_mul h.le h.le
  nlinarith only [hw, hlarge, hs]

theorem OMA.solution : OMA.R_OeisA261307_conjecture_R2.H1 := by
  intro q x hq hx hxq hcop hg
  let B := 8 * q + 7
  let g := Nat.gcd x B
  change 1 < g at hg
  change ∀ p : ℕ, p ^ 2 ≤ B - 7 * (g - 1) → p ≤ x - g
  intro p hp
  have hB : 0 < B := by dsimp [B]; omega
  have hgx : g ≤ x := Nat.le_of_dvd hx (Nat.gcd_dvd_left x B)
  have hgB : g ∣ B := Nat.gcd_dvd_right x B
  have hcomp : ¬ B.Prime := by
    intro hprime
    rcases (Nat.dvd_prime hprime).mp hgB with h | h
    · omega
    · dsimp [B] at h
      omega
  let d := B.minFac
  have hd : 1 < d :=
    (Nat.minFac_prime (show B ≠ 1 by dsimp [B]; omega)).one_lt
  have hdB : d ∣ B := Nat.minFac_dvd B
  have hdb : 10 * d ≤ q + 10 := root_bound hq (Nat.minFac_sq_le_self hB hcomp)
  have hpb : 10 * p ≤ q + 10 := root_bound hq (hp.trans (Nat.sub_le _ _))

  -- The last multiple of d at most q cannot lie after x.
  let t := (q / d) * d
  have htq : t ≤ q := Nat.div_mul_le_self q d
  have hnear : q < t + d := by
    have hm := Nat.mod_lt q (show 0 < d by omega)
    have he := Nat.mod_add_div q d
    rw [Nat.mul_comm d (q / d)] at he
    change q % d + t = q at he
    omega
  have hxt : t ≤ x := by
    by_contra! ht
    have he := hcop t ht htq
    change Nat.gcd t B = 1 at he
    have hdt : d ∣ t := ⟨q / d, by simp [t, Nat.mul_comm]⟩
    have hdiv := Nat.dvd_gcd hdt hdB
    rw [he] at hdiv
    exact hd.ne' (Nat.dvd_one.mp hdiv)
  have hxnear : q < x + d := by omega

  -- If the gcd were x, the quotient B/x would be strictly between 8 and 9.
  have h8 : 8 * x < B := by dsimp [B]; omega
  have h9 : B < 9 * x := by dsimp [B]; omega
  have hglt : g < x := by
    by_contra! h
    have he : g = x := le_antisymm hgx h
    obtain ⟨c, hc⟩ := (show x ∣ B by simpa only [he] using hgB)
    by_cases hc8 : c ≤ 8
    · have hle := Nat.mul_le_mul_left x hc8
      rw [← hc, Nat.mul_comm x 8] at hle
      omega
    · have hle := Nat.mul_le_mul_left x (show 9 ≤ c by omega)
      rw [← hc, Nat.mul_comm x 9] at hle
      omega
  have hdouble : 2 * g ≤ x := by
    obtain ⟨c, hc⟩ := Nat.gcd_dvd_left x B
    change x = g * c at hc
    have hc2 : 2 ≤ c := by
      by_contra! h
      interval_cases c <;> simp_all
    rw [hc, Nat.mul_comm 2 g]
    exact Nat.mul_le_mul_left g hc2
  omega
