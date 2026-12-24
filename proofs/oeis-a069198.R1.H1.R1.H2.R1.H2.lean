import OMAReductions.R_oeis_a069198_R1_H1_R1_H2_R1
import Mathlib

/-!
# Classification of weight-preserving jumps on the A069198 trajectory

The exceptional words 2222 and 3123 require the primitive pairs (1,1)
and (5,4). The finite list below is closed under all positive predecessors
satisfying the bound x ≤ 3*y. It misses (1,6). The third exceptional
word 3132 takes (17,13) to (11,17) and the next jump changes weight.

The three-digit and four-digit arguments split according to exact divisor
rules. The coprimality induction follows the idea in the parent reduction
of @TheBeems.
-/

open OMA.S_oeis_a069198 OMA.R_oeis_a069198_R1_H1_R1_H2_R1

private def forbidden : List (ℕ × ℕ) :=
  [(1,1),(1,2),(1,5),(2,1),(2,3),(2,7),(2,11),(2,22),(3,1),(3,5),(3,7),
   (3,13),(4,3),(4,12),(5,2),(5,4),(5,28),(6,8),(7,3),(7,5),(7,15),
   (8,7),(8,10),(10,6),(11,13),(12,8),(12,12),(12,24),(13,8),(15,11),
   (18,6),(18,15),(22,8),(24,12),(27,18),(27,27),(27,54),(28,11),(54,27)]

private theorem back_check :
    ∀ q ∈ forbidden, ∀ h ∈ [1,2,3],
      let x : ℕ := h*q.2-q.1
      0 < x → x ≤ 3*q.1 → step (q.1+x) = q.2 → (x,q.1) ∈ forbidden := by
  decide +kernel

private theorem factor (s : ℕ) : ∃ h ∈ [1,2,3], h*step s = s := by
  unfold step
  split_ifs with h k
  · exact ⟨3, by simp, Nat.mul_div_cancel' h⟩
  · exact ⟨2, by simp, Nat.mul_div_cancel' k⟩
  · exact ⟨1, by simp, by simp⟩

private theorem good (n : ℕ) :
    let x := a (n+1)
    let y := a (n+2)
    0 < x ∧ 0 < y ∧ x ≤ 3*y ∧ Nat.Coprime x y ∧ (x,y) ∉ forbidden := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    let x := a (n+1)
    let y := a (n+2)
    let z := step (y+x)
    change 0 < x ∧ 0 < y ∧ x ≤ 3*y ∧ Nat.Coprime x y ∧ (x,y) ∉ forbidden at ih
    obtain ⟨hx,hy,hxy,co,hf⟩ := ih
    change 0 < y ∧ 0 < z ∧ y ≤ 3*z ∧ Nat.Coprime y z ∧ (y,z) ∉ forbidden
    obtain ⟨h,hh,hs⟩ := factor (y+x)
    change h*z = y+x at hs
    have le : h*z ≤ 3*z := Nat.mul_le_mul_right z (by simp at hh; omega)
    refine ⟨hy,by omega,by omega,?_,?_⟩
    · have hco : Nat.Coprime y (y+x) := by simpa using co.symm
      rw [← hs] at hco
      exact hco.of_dvd_right (dvd_mul_left z h)
    · intro bad
      have hb := back_check (y,z) bad h hh
      change 0 < h*z-y → h*z-y ≤ 3*y → step (y+(h*z-y)) = z →
        (h*z-y,y) ∈ forbidden at hb
      rw [show h*z-y = x by omega] at hb
      exact hf (hb hx hxy rfl)

private theorem digits (x y : ℕ) :
    0 < x → 0 < y →
    let z := step (y+x)
    (3*z = x+y) ∨ (2*z = x+y ∧ (x+y)%3 ≠ 0) ∨
      (z = x+y ∧ (x+y)%3 ≠ 0 ∧ (x+y)%2 = 1) := by
  intro hx hy
  unfold step
  split_ifs <;> omega

set_option maxHeartbeats 1600000 in
private theorem class3 (x y u v z : ℕ)
    (hx : 0 < x) (hy : 0 < y)
    (a1 : 3*u = x+y ∨ (2*u = x+y ∧ (x+y)%3 ≠ 0) ∨
      (u = x+y ∧ (x+y)%3 ≠ 0 ∧ (x+y)%2 = 1))
    (a2 : 3*v = y+u)
    (a3 : 3*z = u+v ∨ (2*z = u+v ∧ (u+v)%3 ≠ 0) ∨
      (z = u+v ∧ (u+v)%3 ≠ 0 ∧ (u+v)%2 = 1))
    (hw : 2*v+3*z = 2*x+3*y) :
    (2*x+3*y)%3 ≠ 0 ∧ ((x : ℤ)-y)%2 = 1 ∧
      (x : ℤ)-y = -9*((v : ℤ)-z) := by
  rcases a1 with h|h|h <;> rcases a3 with k|k|k <;> omega

set_option maxHeartbeats 3200000 in
private theorem class4 (x y u v z r : ℕ)
    (hx : 0 < x) (hy : 0 < y)
    (a1 : 3*u = x+y ∨ (2*u = x+y ∧ (x+y)%3 ≠ 0) ∨
      (u = x+y ∧ (x+y)%3 ≠ 0 ∧ (x+y)%2 = 1))
    (a2 : (2*v = y+u ∧ (y+u)%3 ≠ 0) ∨
      (v = y+u ∧ (y+u)%3 ≠ 0 ∧ (y+u)%2 = 1))
    (a3 : 3*z = u+v ∨ (2*z = u+v ∧ (u+v)%3 ≠ 0) ∨
      (z = u+v ∧ (u+v)%3 ≠ 0 ∧ (u+v)%2 = 1))
    (a4 : 3*r = v+z ∨ (2*r = v+z ∧ (v+z)%3 ≠ 0) ∨
      (r = v+z ∧ (v+z)%3 ≠ 0 ∧ (v+z)%2 = 1))
    (hw : 2*z+3*r = 2*x+3*y) :
    x = y ∨ 4*x = 5*y ∨ (13*x = 17*y ∧ 17*z = 11*x ∧ r = x) ∨
    ((2*x+3*y)%3 ≠ 0 ∧ ((x : ℤ)-y)%2 = 1 ∧ (2*x+3*y)%2 = 1 ∧
      3*(x : ℤ)+2*y = 18*((z : ℤ)-r)) := by
  rcases a1 with h|h|h <;> rcases a2 with j|j <;>
    rcases a3 with k|k|k <;> rcases a4 with l|l|l <;>
    first | exfalso; omega | left; omega | right; left; omega |
      right; right; left; omega | right; right; right; omega

set_option maxHeartbeats 1300000 in
theorem OMA.solution : OMA.R_oeis_a069198_R1_H1_R1_H2_R1.H2 := by
  let F (q : ℕ × ℕ) : ℕ × ℕ := (q.2, step (q.2 + q.1))
  let divisor (q : ℕ × ℕ) : ℕ :=
    if 3 ∣ q.1 + q.2 then 3 else if 2 ∣ q.1 + q.2 then 2 else 1
  let G (q : ℕ × ℕ) : ℕ × ℕ :=
    if divisor (F q) = 3 then F (F (F q)) else F (F (F (F q)))
  let weight (q : ℕ × ℕ) : ℕ := 2 * q.1 + 3 * q.2
  let sub (q : ℕ × ℕ) : ℤ := (q.1 : ℤ) - q.2
  let state (n : ℕ) := (a (n+1), a (n+2))
  intro n
  let x := a (n+1)
  let y := a (n+2)
  let u := step (y+x)
  let v := step (u+y)
  let z := step (v+u)
  let r := step (z+v)
  change weight (G (x,y)) = weight (x,y) → weight (G (G (x,y))) = weight (x,y) →
    0 < (weight (x,y) : ℤ) ∧ (weight (x,y) : ℤ)%3 ≠ 0 ∧ sub (x,y)%2 = 1 ∧
    -(weight (x,y) : ℤ) ≤ sub (x,y) ∧ sub (x,y) ≤ (weight (x,y) : ℤ) ∧
    (sub (x,y) = -9*sub (G (x,y)) ∨
      ((weight (x,y) : ℤ)%2 = 1 ∧ (weight (x,y) : ℤ)+sub (x,y) = 18*sub (G (x,y))))
  intro eq more
  have iv := good n
  change 0 < x ∧ 0 < y ∧ x ≤ 3*y ∧ Nat.Coprime x y ∧ (x,y) ∉ forbidden at iv
  obtain ⟨hx,hy,_,co,hf⟩ := iv
  have hu : 0 < u := by unfold u step; split_ifs <;> omega
  have hv : 0 < v := by unfold v step; split_ifs <;> omega
  have hz : 0 < z := by unfold z step; split_ifs <;> omega
  have ha := digits x y hx hy
  have hc := digits u v hu hv
  by_cases hh : 3 ∣ y+u
  · have g : G (x,y) = (v,z) := by
      change (if (if 3 ∣ y+u then 3 else if 2 ∣ y+u then 2 else 1 : ℕ) = 3 then (v,z) else (z,r)) = _
      rw [if_pos hh, if_pos rfl]
    rw [g] at eq ⊢
    have d : 3*v = y+u := by
      unfold v step
      rw [Nat.add_comm u y, if_pos hh, Nat.mul_div_cancel' hh]
    have h := class3 x y u v z hx hy ha d hc eq
    dsimp only [weight, sub]
    omega
  · have g : G (x,y) = (z,r) := by
      change (if (if 3 ∣ y+u then 3 else if 2 ∣ y+u then 2 else 1 : ℕ) = 3 then (v,z) else (z,r)) = _
      rw [if_neg hh]
      split_ifs <;> first | rfl | omega
    rw [g] at more eq ⊢
    have hb := digits y u hy hu
    have hd := digits v z hv hz
    obtain h|h|h|h := class4 x y u v z r hx hy ha
      (hb.resolve_left (by intro h; exact hh ⟨v,h.symm⟩)) hc hd eq
    · have h1 : x = 1 := by rw [← h] at co; simpa using co
      rw [← h, h1] at hf
      exact False.elim (hf (by decide))
    · have h5 : x ∣ 5 := co.dvd_of_dvd_mul_right ⟨4,h.symm.trans (Nat.mul_comm _ _)⟩
      have hbnd := Nat.le_of_dvd (by decide : 0 < 5) h5
      rw [show x = 5 by omega, show y = 4 by omega] at hf
      exact False.elim (hf (by decide))
    · have h17 : x ∣ 17 := co.dvd_of_dvd_mul_right ⟨13,h.1.symm.trans (Nat.mul_comm _ _)⟩
      have hbnd := Nat.le_of_dvd (by decide : 0 < 17) h17
      rw [show z = 11 by omega, show r = 17 by omega, show x = 17 by omega,
          show y = 13 by omega] at more
      exact False.elim ((by decide : weight (G (11,17)) ≠ weight (17,13)) more)
    · dsimp only [weight, sub]
      omega
