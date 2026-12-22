import OMAStatements.S_mo_370295
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Fin

open OMA.S_mo_370295

namespace OMA.ToricProof

lemma intPow_eq_pow (x : Int) (n : Nat) : intPow x n = x ^ n := by
  induction n with
  | zero => simp [intPow]
  | succ n ih => simp [intPow, ih, pow_succ, mul_comm]

lemma derivative_pair (a b : Nat) (x : Int) :
    dPow a x * intPow x b = (a : Int) * intPow x (a + b - 1) := by
  cases a with
  | zero => simp [dPow]
  | succ a =>
    have h : a + 1 + b - 1 = a + b := by omega
    simp [dPow, intPow_eq_pow, h, pow_add, mul_assoc]

lemma derivative_triple (a b c : Nat) (x : Int) :
    dPow a x * intPow x b * intPow x c = (a : Int) * intPow x (a + b + c - 1) := by
  have h : intPow x b * intPow x c = intPow x (b + c) := by
    simp [intPow_eq_pow, pow_add]
  rw [mul_assoc, h, derivative_pair, Nat.add_assoc]

lemma jacobian2 (a b c d : Nat) (u v : Int) :
    jac2 a b c d u v = det2 a b c d * intPow u (a + b - 1) * intPow v (c + d - 1) := by
  calc
    jac2 a b c d u v =
        (dPow a u * intPow u b) * (dPow d v * intPow v c) -
        (dPow b u * intPow u a) * (dPow c v * intPow v d) := by
      unfold jac2
      ring
    _ = _ := by
      simp only [derivative_pair, Nat.add_comm, det2]
      ring

lemma partial_product (M : Fin 3 → Fin 3 → Nat) (u : Fin 3 → Int) (i j k : Fin 3) :
    partial3 M u i 0 * partial3 M u j 1 * partial3 M u k 2 =
      (M i 0 : Int) * (M j 1 : Int) * (M k 2 : Int) *
      intPow (u 0) (M i 0 + M j 0 + M k 0 - 1) *
      intPow (u 1) (M j 1 + M i 1 + M k 1 - 1) *
      intPow (u 2) (M k 2 + M i 2 + M j 2 - 1) := by
  calc
    partial3 M u i 0 * partial3 M u j 1 * partial3 M u k 2 =
        (dPow (M i 0) (u 0) * intPow (u 0) (M j 0) * intPow (u 0) (M k 0)) *
        (dPow (M j 1) (u 1) * intPow (u 1) (M i 1) * intPow (u 1) (M k 1)) *
        (dPow (M k 2) (u 2) * intPow (u 2) (M i 2) * intPow (u 2) (M j 2)) := by
      change
        (dPow (M i 0) (u 0) * intPow (u 1) (M i 1) * intPow (u 2) (M i 2)) *
        (intPow (u 0) (M j 0) * dPow (M j 1) (u 1) * intPow (u 2) (M j 2)) *
        (intPow (u 0) (M k 0) * intPow (u 1) (M k 1) * dPow (M k 2) (u 2)) = _
      ring
    _ = _ := by
      simp only [derivative_triple]
      ring

lemma jacobian3 (M : Fin 3 → Fin 3 → Nat) (u : Fin 3 → Int) :
    jac3 M u =
      det3 M *
      intPow (u 0) (M 0 0 + M 1 0 + M 2 0 - 1) *
      intPow (u 1) (M 0 1 + M 1 1 + M 2 1 - 1) *
      intPow (u 2) (M 0 2 + M 1 2 + M 2 2 - 1) := by
  let J := partial3 M u
  calc
    jac3 M u =
        J 0 0 * J 1 1 * J 2 2 - J 0 0 * J 2 1 * J 1 2 -
        J 1 0 * J 0 1 * J 2 2 + J 2 0 * J 0 1 * J 1 2 +
        J 1 0 * J 2 1 * J 0 2 - J 2 0 * J 1 1 * J 0 2 := by
      change J 0 0 * (J 1 1 * J 2 2 - J 1 2 * J 2 1) -
        J 0 1 * (J 1 0 * J 2 2 - J 1 2 * J 2 0) +
        J 0 2 * (J 1 0 * J 2 1 - J 1 1 * J 2 0) = _
      ring
    _ = _ := by
      dsimp only [J]
      simp only [partial_product, det3, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      ring

lemma vecSum_eq (r : Nat) (v : Fin r → Nat) :
    vecSumNat r v = ∑ i, v i := by
  induction r with
  | zero => simp [vecSumNat]
  | succ r ih => simp [vecSumNat, Fin.sum_univ_succ, ih, Fin.succ]

lemma vecDot_eq (r : Nat) (m v : Fin r → Nat) :
    vecDotNat r m v = ∑ i, m i * v i := by
  induction r with
  | zero => simp [vecDotNat]
  | succ r ih => simp [vecDotNat, Fin.sum_univ_succ, ih, Fin.succ]

lemma vecDot_basis (r : Nat) (m : Fin r → Nat) (k : Fin r) :
    vecDotNat r m (basisVec r k) = m k := by
  simp [vecDot_eq, basisVec, mul_ite]

lemma vecSum_basis (r : Nat) (k : Fin r) : vecSumNat r (basisVec r k) = 1 := by
  simp [vecSum_eq, basisVec]

lemma le_finMin (N : Nat) (f : Fin (N + 1) → Nat) (c : Nat) :
    c ≤ finMinNat N f ↔ ∀ j, c ≤ f j := by
  induction N with
  | zero =>
    simp only [finMinNat]
    exact ⟨fun h j => Subsingleton.elim (0 : Fin 1) j ▸ h, fun h => h 0⟩
  | succ N ih =>
    rw [finMinNat, le_min_iff, ih]
    exact ⟨fun ⟨h0, hs⟩ j => Fin.cases h0 hs j,
      fun h => ⟨h 0, fun i => h i.succ⟩⟩

lemma edge (N : Nat) (m : Fin (N + 1) → Nat) (a b : Fin (N + 1))
    (ha : a.val < b.val) (hm : m b < m a)
    (hmin : ∀ j : Fin (N + 1),
      (b.val - a.val) * m a + (m a - m b) * a.val ≤
        (b.val - a.val) * m j + (m a - m b) * j.val) :
    let g := Nat.gcd (b.val - a.val) (m a - m b)
    let vx := (b.val - a.val) / g
    let vt := (m a - m b) / g
    Nat.gcd vx vt = 1 ∧
    1 ≤ vx ∧ 1 ≤ vt ∧
    flagSupportR1 N m vx vt = m a * vx + a.val * vt ∧
    flagSupportR1 N m vx vt = m b * vx + b.val * vt ∧
    ((vx + vt : Nat) : Int) - 1 = (((b.val - a.val) + (m a - m b)) / g : Nat) - 1 := by
  intro g vx vt
  have hp := Nat.sub_pos_of_lt ha
  have hq := Nat.sub_pos_of_lt hm
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hp
  have hx : g * vx = b.val - a.val := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have ht : g * vt = m a - m b := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hvx : 1 ≤ vx := Nat.pos_of_ne_zero fun hz =>
    (Nat.ne_of_gt hp) (by simpa only [hz, mul_zero] using hx.symm)
  have hvt : 1 ≤ vt := Nat.pos_of_ne_zero fun hz =>
    (Nat.ne_of_gt hq) (by simpa only [hz, mul_zero] using ht.symm)
  have scale (j : Fin (N + 1)) :
      g * (m j * vx + j.val * vt) =
        (b.val - a.val) * m j + (m a - m b) * j.val := by
    calc
      _ = (g * vx) * m j + (g * vt) * j.val := by ring
      _ = _ := by rw [hx, ht]
  have hbound (j : Fin (N + 1)) : m a * vx + a.val * vt ≤ m j * vx + j.val * vt := by
    apply Nat.le_of_mul_le_mul_left _ hg
    rw [scale a, scale j]
    exact hmin j
  have hsupport : flagSupportR1 N m vx vt = m a * vx + a.val * vt := by
    unfold flagSupportR1
    apply le_antisymm
    · exact (le_finMin _ _ _).mp le_rfl a
    · exact (le_finMin _ _ _).mpr hbound
  have hends : m a * vx + a.val * vt = m b * vx + b.val * vt := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [scale a, scale b]
    zify [ha.le, hm.le]
    ring
  have hsum : vx + vt = ((b.val - a.val) + (m a - m b)) / g := by
    rw [← hx, ← ht, ← mul_add, Nat.mul_div_cancel_left _ hg]
  exact ⟨Nat.gcd_div_gcd_div_gcd_of_pos_left hp, hvx, hvt, hsupport, hsupport.trans hends,
    congrArg (fun n : Nat => (n : Int) - 1) hsum⟩

end OMA.ToricProof

open OMA.ToricProof in
theorem OMA.solution : type_of% @OMA.S_mo_370295.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, edge, ?_, ?_, ?_⟩
  · intro a b c d u v _ _
    exact jacobian2 a b c d u v
  · intro M u _ _ _
    exact jacobian3 M u
  · intro r m k
    refine ⟨vecDot_basis r m k, ?_, ?_, ?_⟩
    · simp [flagSupportN1, vecDot_basis]
    · intro d hd _
      exact Nat.eq_one_of_dvd_one (by simpa [basisVec] using hd)
    · simp [toricDiscrepancy, vecSum_basis]
  · intro r k
    simp [toricDiscrepancy, vecSum_basis]
  · intro r m v vt h
    simp [flagSupportN1, toricDiscrepancy, h]
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    intro vx vy vt h1 h2
    omega
  · refine ⟨by decide, ?_⟩
    intro u
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [intPow_eq_pow, mul_assoc]
    · simp [intPow_eq_pow]
      ring
    · simp [intPow_eq_pow]
      ring
    · have h := jacobian3 chartR1 u
      change jac3 chartR1 u = (-1 : Int) * intPow (u 0) 0 *
        intPow (u 1) 1 * intPow (u 2) 3 at h
      simpa [intPow_eq_pow] using h
  · refine ⟨by decide, ?_⟩
    intro u
    refine ⟨rfl, ?_, ?_, ?_⟩
    · simp [intPow_eq_pow]
      ring
    · simp [intPow_eq_pow]
      ring
    · have h := jacobian3 chartR2 u
      change jac3 chartR2 u = (1 : Int) * intPow (u 0) 0 *
        intPow (u 1) 0 * intPow (u 2) 3 at h
      simpa [intPow_eq_pow] using h
