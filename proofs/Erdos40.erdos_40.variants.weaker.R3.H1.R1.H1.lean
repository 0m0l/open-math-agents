import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R3_H1_R1
import Mathlib

/-!
# Erdos40.erdos_40.variants.weaker.R3.H1.R1.H1: a dyadic lower bound forces large increments

D = 2C + 2. If D (F(j+1) - F(j)) < 2^j for all j ≥ t' = max t J, then by induction
D F(t'+k) + 2^t' ≤ D F(t') + 2^(t'+k). With 2^j ≤ C F(j) at j = t'+k this gives
2^j ≤ D F(t'), false once k > D F(t').
-/

theorem OMA.solution : OMA.R_Erdos40_erdos_40_variants_weaker_R3_H1_R1.H1 := by
  intro F C J hF
  refine ⟨2 * C + 2, by omega, fun t => ?_⟩
  by_contra hcon
  push_neg at hcon
  set D := 2 * C + 2 with hD
  set s := max t J with hs
  have hstep : ∀ j, s ≤ j → D * F (j + 1) ≤ D * F j + 2 ^ j := by
    intro j hj
    have h1 := hcon j (le_trans (le_max_left _ _) hj)
    have h2 := Nat.mul_le_mul_left D (show F (j + 1) ≤ F j + (F (j + 1) - F j) by omega)
    rw [mul_add] at h2
    omega
  have hind : ∀ k, D * F (s + k) + 2 ^ s ≤ D * F s + 2 ^ (s + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hstep (s + k) (by omega)
      rw [show s + (k + 1) = s + k + 1 by omega, pow_succ]
      omega
  set k := D * F s + 1 with hk
  have hbig : D * F s < 2 ^ (s + k) := by
    have h1 : k < 2 ^ k := Nat.lt_two_pow_self
    have h2 : 2 ^ k ≤ 2 ^ (s + k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hlow := hF (s + k) (by omega)
  have hi := hind k
  have e : D * F (s + k) = 2 * (C * F (s + k)) + 2 * F (s + k) := by rw [hD]; ring
  rw [e] at hi
  clear_value k s D
  generalize C * F (s + k) = X at hlow hi
  generalize 2 ^ (s + k) = Y at hlow hi hbig
  generalize D * F s = Z at hi hbig
  have h2 : 2 * Y ≤ 2 * X := Nat.mul_le_mul_left 2 hlow
  have h3 : 2 * X ≤ Z + Y := le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hi)
  omega
