import OMAStatements.S_mo_370295
import Mathlib.Tactic.Ring

open OMA.S_mo_370295

namespace OMA.P_mo_370295

lemma ipow_add (x : Int) (a b : Nat) :
    intPow x a * intPow x b = intPow x (a + b) := by
  induction b with
  | zero => simp [intPow]
  | succ b ih =>
    change intPow x a * (x * intPow x b) = x * intPow x (a + b)
    rw [← ih]
    ring

lemma derivative (a b : Nat) (x : Int) :
    dPow a x * intPow x b = (a : Int) * intPow x (a + b - 1) := by
  cases a with
  | zero => simp [dPow]
  | succ a =>
    rw [show a + 1 + b - 1 = a + b by omega]
    simp only [dPow, mul_assoc, ipow_add]

lemma jacobian2 (a b c d : Nat) (u v : Int) :
    jac2 a b c d u v =
      det2 a b c d * intPow u (a + b - 1) * intPow v (c + d - 1) := by
  calc
    _ = (dPow a u * intPow u b) * (dPow d v * intPow v c) -
        (dPow b u * intPow u a) * (dPow c v * intPow v d) := by unfold jac2; ring
    _ = _ := by simp only [derivative, Nat.add_comm d c, Nat.add_comm b a, det2]; ring

lemma column (a b c : Nat) (x : Int) :
    (dPow a x * intPow x b * intPow x c =
      (a : Int) * intPow x (a + b + c - 1)) ∧
    (intPow x a * dPow b x * intPow x c =
      (b : Int) * intPow x (a + b + c - 1)) ∧
    (intPow x a * intPow x b * dPow c x =
      (c : Int) * intPow x (a + b + c - 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_assoc, ipow_add, derivative, Nat.add_assoc]
  · rw [mul_comm (intPow x a) (dPow b x), mul_assoc, ipow_add, derivative]
    congr 2 <;> omega
  · rw [mul_comm _ (dPow c x), ipow_add, derivative]
    congr 2 <;> omega

lemma jacobian3 (M : Fin 3 → Fin 3 → Nat) (u : Fin 3 → Int) :
    jac3 M u = det3 M *
      intPow (u 0) (M 0 0 + M 1 0 + M 2 0 - 1) *
      intPow (u 1) (M 0 1 + M 1 1 + M 2 1 - 1) *
      intPow (u 2) (M 0 2 + M 1 2 + M 2 2 - 1) := by
  let C (j i : Fin 3) :=
    (if i = 0 then dPow (M 0 j) (u j) else intPow (u j) (M 0 j)) *
    (if i = 1 then dPow (M 1 j) (u j) else intPow (u j) (M 1 j)) *
    (if i = 2 then dPow (M 2 j) (u j) else intPow (u j) (M 2 j))
  have h (j : Fin 3) :
      C j 0 = (M 0 j : Int) * intPow (u j) (M 0 j + M 1 j + M 2 j - 1) ∧
      C j 1 = (M 1 j : Int) * intPow (u j) (M 0 j + M 1 j + M 2 j - 1) ∧
      C j 2 = (M 2 j : Int) * intPow (u j) (M 0 j + M 1 j + M 2 j - 1) := by
    exact column _ _ _ _
  calc
    _ = C 0 0 * (C 1 1 * C 2 2 - C 1 2 * C 2 1) -
        C 1 0 * (C 0 1 * C 2 2 - C 0 2 * C 2 1) +
        C 2 0 * (C 0 1 * C 1 2 - C 0 2 * C 1 1) := by
      dsimp [C, jac3, partial3]
      simp only [sub_eq_add_neg]
      ring1!
    _ = _ := by simp only [(h _).1, (h _).2.1, (h _).2.2, det3]; ring

lemma dot_basis (r : Nat) (m : Fin r → Nat) (k : Fin r) :
    vecDotNat r m (basisVec r k) = m k := by
  induction r with
  | zero => exact Fin.elim0 k
  | succ r ih =>
    refine Fin.cases ?_ (fun k => ?_) k
    · have z : ∀ n (a : Fin n → Nat), vecDotNat n a (fun _ => 0) = 0 := by
        intro n
        induction n with
        | zero => intro a; rfl
        | succ n hz => intro a; simp [vecDotNat, hz]
      simpa [vecDotNat, basisVec, Fin.succ_ne_zero, ← Fin.val_succ] using
        congrArg (m 0 + ·) (z r (fun i => m i.succ))
    · change m 0 * basisVec (r + 1) k.succ 0 +
        vecDotNat r (fun i => m i.succ) (fun i => basisVec (r + 1) k.succ i.succ) = m k.succ
      simpa [basisVec, Ne.symm (Fin.succ_ne_zero k)] using
        (show vecDotNat r (fun i => m i.succ) (fun i => if i = k then 1 else 0) =
          m k.succ from ih (fun i => m i.succ) k)

lemma sum_dot (r : Nat) (v : Fin r → Nat) :
    vecSumNat r v = vecDotNat r (fun _ => 1) v := by
  induction r with
  | zero => rfl
  | succ r ih => simp [vecSumNat, vecDotNat, ih]

lemma min_spec (N : Nat) (f : Fin (N + 1) → Nat) (x : Nat) :
    x ≤ finMinNat N f ↔ ∀ i, x ≤ f i := by
  induction N with
  | zero =>
    rw [finMinNat]
    exact ⟨fun h i => Fin.cases h (fun j => Fin.elim0 j) i, fun h => h 0⟩
  | succ N ih =>
    change x ≤ min (f 0) (finMinNat N (fun i => f i.succ)) ↔ _
    rw [le_min_iff, ih]
    exact ⟨fun h i => Fin.cases h.1 h.2 i, fun h => ⟨h 0, fun i => h i.succ⟩⟩

lemma min_at (N : Nat) (f : Fin (N + 1) → Nat) (i : Fin (N + 1))
    (h : ∀ j, f i ≤ f j) : finMinNat N f = f i :=
  Nat.le_antisymm ((min_spec N f _).mp (Nat.le_refl _) i) ((min_spec N f _).mpr h)

end OMA.P_mo_370295

open OMA.P_mo_370295

theorem OMA.solution : type_of% @OMA.S_mo_370295.main := by
  refine ⟨fun a b c d u v _ _ => jacobian2 a b c d u v,
    fun M u _ _ _ => jacobian3 M u, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r m k
    refine ⟨dot_basis r m k, ?_, ?_, ?_⟩
    · simp [flagSupportN1, dot_basis]
    · simp [basisVec]
    · simp [toricDiscrepancy, sum_dot, dot_basis]
  · intro r k
    simp [toricDiscrepancy, sum_dot, dot_basis]
  · intro r m v vt h
    simp [flagSupportN1, toricDiscrepancy, h]
  · intro N m a b hab hm hmin
    dsimp only
    let dx := b.val - a.val
    let dt := m a - m b
    let g := Nat.gcd dx dt
    have hx : 0 < dx := by dsimp [dx]; omega
    have ht : 0 < dt := by dsimp [dt]; omega
    have hg : 0 < g := Nat.gcd_pos_of_pos_left dt hx
    have ex : dx / g * g = dx := Nat.div_mul_cancel (Nat.gcd_dvd_left dx dt)
    have et : dt / g * g = dt := Nat.div_mul_cancel (Nat.gcd_dvd_right dx dt)
    let f (j : Fin (N + 1)) := m j * (dx / g) + j.val * (dt / g)
    have hf (j : Fin (N + 1)) : f j * g = dx * m j + dt * j.val := by
      unfold f
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, ex, et]
      ring
    have hfa : ∀ j, f a ≤ f j := by
      intro j
      apply Nat.le_of_mul_le_mul_right _ hg
      rw [hf, hf]
      exact hmin j
    have hfb : f a = f b := by
      apply Nat.eq_of_mul_eq_mul_right hg
      rw [hf, hf]
      have hb : b.val = a.val + dx := by dsimp [dx]; omega
      have ha : m a = m b + dt := by dsimp [dt]; omega
      rw [hb, ha]
      ring
    have hadd : (dx + dt) / g = dx / g + dt / g := by
      calc
        _ = ((dx / g + dt / g) * g) / g := by rw [Nat.add_mul, ex, et]
        _ = _ := Nat.mul_div_cancel _ hg
    refine ⟨Nat.gcd_div_gcd_div_gcd_of_pos_left hx, Nat.div_gcd_pos_of_pos_left dt hx,
      Nat.div_gcd_pos_of_pos_right dx ht, min_at N f a hfa, ?_, ?_⟩
    · exact (min_at N f a hfa).trans hfb
    · change ((dx / g + dt / g : Nat) : Int) - 1 = ((dx + dt) / g : Nat) - 1
      rw [hadd]
  · exact ⟨rfl, rfl, rfl, rfl, by intro vx vy vt h₁ h₂; omega⟩
  · refine ⟨rfl, fun u => ?_⟩
    rw [jacobian3]
    change _ ∧ _ ∧ _ ∧
      (-1 : Int) * intPow (u 0) 0 * intPow (u 1) 1 * intPow (u 2) 3 =
        - (u 1 * intPow (u 2) 3)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [intPow] <;> ring
  · refine ⟨rfl, fun u => ?_⟩
    rw [jacobian3]
    change _ ∧ _ ∧ _ ∧
      (1 : Int) * intPow (u 0) 0 * intPow (u 1) 0 * intPow (u 2) 3 = intPow (u 2) 3
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [intPow] <;> ring
