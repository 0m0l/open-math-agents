import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R2
import Mathlib.Tactic

/-!
# H2 of reduction `R1.H2.R1.H2.R1.H2.R2.H2.R2`: the quadratic-window sector equivalence

Let `c ≥ 1`, `p` prime, `r = N / p` prime, `p ∣ N`, and suppose `p ^ 2` sits in the quadratic window
`(2 c - 1) * N ≤ 2 c * p ^ 2` and `(2 c + 1) * p ^ 2 ≤ 2 c * N`. Then `(p, r)` is a balanced pair:
`p * r = N`, `p < r`, `c (r - p) < p`, `p ≤ 2 c (r - p)`, `2 c (r - p) ≤ r`. Dividing the two window
inequalities by `p > 0` gives `(2c - 1) r ≤ 2cp` and `(2c + 1) p ≤ 2cr`.
-/

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R2.H2 := by
  intro c N p hc hp hrp hpdvd h1 h2
  have hppos : 0 < p := hp.pos
  set r := N / p with hr
  have hpr : p * r = N := by
    rw [hr, Nat.mul_comm]
    exact Nat.div_mul_cancel hpdvd
  have hdiv1 : (2 * c - 1) * r ≤ 2 * c * p := by
    have h : (2 * c - 1) * r * p ≤ 2 * c * p * p := by
      calc (2 * c - 1) * r * p = (2 * c - 1) * (p * r) := by ring
        _ = (2 * c - 1) * N := by rw [hpr]
        _ ≤ 2 * c * p ^ 2 := h1
        _ = 2 * c * p * p := by ring
    exact Nat.le_of_mul_le_mul_right h hppos
  have hdiv2 : (2 * c + 1) * p ≤ 2 * c * r := by
    have h : (2 * c + 1) * p * p ≤ 2 * c * r * p := by
      calc (2 * c + 1) * p * p = (2 * c + 1) * p ^ 2 := by ring
        _ ≤ 2 * c * N := h2
        _ = 2 * c * (p * r) := by rw [hpr]
        _ = 2 * c * r * p := by ring
    exact Nat.le_of_mul_le_mul_right h hppos
  have hprlt : p < r := by
    have hlt : 2 * c * p < (2 * c + 1) * p :=
      Nat.mul_lt_mul_of_pos_right (by omega) hppos
    exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hlt hdiv2)
  have hiii : c * (r - p) < p := by
    rcases Nat.lt_or_ge 1 c with hc2 | hc1
    · -- `1 < c`: multiply `(2c-1) r ≤ 2cp` by `c` and compare `2c^2 < (2c-1)(c+1)`
      have hlt : (2 * c - 1) * (c * r) < (2 * c - 1) * ((c + 1) * p) := by
        have hmul : c * ((2 * c - 1) * r) ≤ c * (2 * c * p) := Nat.mul_le_mul_left c hdiv1
        have hcore : 2 * c * c * p < (2 * c - 1) * ((c + 1) * p) := by
          have hsub : 2 * c - 1 + 1 = 2 * c := Nat.sub_add_cancel (by omega)
          have hcoef : 2 * c * c < (2 * c - 1) * (c + 1) := by nlinarith
          have h := Nat.mul_lt_mul_of_pos_right hcoef hppos
          calc 2 * c * c * p < (2 * c - 1) * (c + 1) * p := h
            _ = (2 * c - 1) * ((c + 1) * p) := by ring
        calc (2 * c - 1) * (c * r) = c * ((2 * c - 1) * r) := by ring
          _ ≤ c * (2 * c * p) := hmul
          _ = 2 * c * c * p := by ring
          _ < (2 * c - 1) * ((c + 1) * p) := hcore
      have hcr : c * r < (c + 1) * p := Nat.lt_of_mul_lt_mul_left hlt
      have hcr' : c * r < c * p + p := by
        have h := hcr
        rwa [Nat.add_mul, one_mul] at h
      rw [Nat.mul_sub c r p]
      omega
    · -- `c = 1`: `r ≤ 2p`, and `r ≠ 2p` because `r` is prime while `2p` is composite
      have hce : c = 1 := by omega
      have hle : r ≤ 2 * p := by simpa [hce] using hdiv1
      have hne : r ≠ 2 * p := by
        intro h
        have h2dvd : 2 ∣ r := ⟨p, h⟩
        have hpge : 2 ≤ p := hp.two_le
        rcases hrp.eq_one_or_self_of_dvd 2 h2dvd with h2' | h2'
        · omega
        · omega
      have hlt : r < 2 * p := lt_of_le_of_ne hle hne
      have h2p : 2 * p = p + p := by ring
      rw [hce, Nat.mul_sub]
      omega
  have hm2 : 2 * (c * (r - p)) = 2 * c * r - 2 * c * p := by
    rw [Nat.mul_sub c r p, Nat.mul_sub 2 (c * r) (c * p)]
    ring
  have hiv : p ≤ 2 * (c * (r - p)) := by
    have h : 2 * c * p + p ≤ 2 * c * r := by
      have e : (2 * c + 1) * p = 2 * c * p + p := by ring
      omega
    rw [hm2]
    omega
  have hv : 2 * (c * (r - p)) ≤ r := by
    have e0 : r * (2 * c - 1) = 2 * c * r - r := by
      rw [Nat.mul_sub]
      ring
    have h : r * (2 * c - 1) ≤ 2 * c * p := by
      rw [Nat.mul_comm r (2 * c - 1)]
      exact hdiv1
    rw [hm2]
    omega
  exact ⟨hpr, hprlt, hiii, hiv, hv⟩
