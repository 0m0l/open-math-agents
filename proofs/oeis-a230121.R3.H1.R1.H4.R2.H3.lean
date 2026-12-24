import OMAReductions.R_oeis_a230121_R3_H1_R1_H4_R2
import Mathlib

-- Step oeis-a230121.R3.H1.R1.H4.R2.H3: take d = D, z = n - x - y, t = z + D with (x, y) = (X - 1, Y) in the first case and (X, Y - 1) in the second; e times the doubled triangular identity is a linear combination of the hypotheses
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_oeis_a230121_R3_H1_R1_H4_R2.H3 := by
  show ∀ n : ℕ, ∀ b e m a s : ℕ, (e = 1 ∨ e = 2) → 0 < s → let D := e*m*s*s; let X := m*a*s; let Y := X+b*D; let Q := 2*m*a*a + e*(2*(b+2)*X+(b*b+2*b)*D); 2 ≤ X → X+2*Y ≤ n+1 → (Q + e*b = e*(2*n+3+D) ∨ Q = e*(2*n+3+D+b)) → ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x+y+z = n ∧ x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2
  intro n b e m a s he hs D X Y Q hX hXY hQ
  have hD : D = e*m*s*s := rfl
  have hXd : X = m*a*s := rfl
  have hY : Y = X + b*D := rfl
  have hQd : Q = 2*m*a*a + e*(2*(b+2)*X+(b*b+2*b)*D) := rfl
  clear_value D X Y Q
  have he1 : 0 < e := by
    rcases he with h | h <;> omega
  have he0 : (e:ℤ) ≠ 0 := by
    have : (0:ℤ) < (e:ℤ) := by exact_mod_cast he1
    exact ne_of_gt this
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      rw [h] at hXd
      have hX0 : X = 0 := by rw [hXd]; simp
      omega
    · exact h
  have hD0 : 0 < D := by
    rw [hD]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos he1 hm) hs) hs
  have hXY' : X ≤ Y := by
    rw [hY]
    exact Nat.le_add_right X (b*D)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n + 1 = X + 2*Y + k := ⟨n + 1 - (X + 2*Y), by omega⟩
  have fin : ∀ x y z t : ℕ, x*(x+1) + y*(y+1) + z*(z+1) = t*(t+1) →
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2 := by
    intro x y z t h
    obtain ⟨c1, hc1⟩ := Nat.even_mul_succ_self x
    obtain ⟨c2, hc2⟩ := Nat.even_mul_succ_self y
    obtain ⟨c3, hc3⟩ := Nat.even_mul_succ_self z
    obtain ⟨c4, hc4⟩ := Nat.even_mul_succ_self t
    rw [hc1, hc2, hc3, hc4] at h ⊢
    omega
  have hkz : (n:ℤ) + 1 = X + 2*Y + k := by exact_mod_cast hk
  have hYz : (Y:ℤ) = X + b*D := by exact_mod_cast hY
  have hQz : (Q:ℤ) = 2*m*a*a + e*(2*(b+2)*X+(b*b+2*b)*D) := by exact_mod_cast hQd
  have hDz : (D:ℤ) = e*m*s*s := by exact_mod_cast hD
  have hXz : (X:ℤ) = m*a*s := by exact_mod_cast hXd
  have A : Q + e*b = e*(2*n+3+D) → ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x+y+z = n ∧ x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2 := by
    intro h
    obtain ⟨x, hx⟩ : ∃ x : ℕ, X = x + 1 := ⟨X - 1, by omega⟩
    refine ⟨x, Y, Y + k, Y + k + D, by omega, by omega, by omega, by omega, ?_⟩
    apply fin
    have hxz : (X:ℤ) = x + 1 := by exact_mod_cast hx
    have hz4 : (Q:ℤ) + e*b = e*(2*n+3+D) := by exact_mod_cast h
    have hmul : (e:ℤ) * ((x:ℤ)*(x+1) + Y*(Y+1) + (Y+k)*(Y+k+1)) = (e:ℤ) * (((Y:ℤ)+k+D)*(Y+k+D+1)) := by
      linear_combination (-(e:ℤ)*(x+X)) * hxz + (2*(e:ℤ)*D) * hkz + ((e:ℤ)*(Y+X+b*D+1+2*D)) * hYz + (D:ℤ) * hz4 - (D:ℤ) * hQz - (2*(m:ℤ)*a*a) * hDz + (2*(e:ℤ)*(X+m*a*s)) * hXz
    have hz : (x:ℤ)*(x+1) + Y*(Y+1) + (Y+k)*(Y+k+1) = ((Y:ℤ)+k+D)*(Y+k+D+1) := mul_left_cancel₀ he0 hmul
    exact_mod_cast hz
  rcases hQ with h | h
  · exact A h
  · rcases Nat.eq_zero_or_pos b with hb | hb
    · apply A
      rw [h, hb]
      simp
    · have hbD : 0 < b*D := Nat.mul_pos hb hD0
      obtain ⟨y, hy⟩ : ∃ y : ℕ, Y = y + 1 := ⟨Y - 1, by omega⟩
      refine ⟨X, y, y + 1 + k, y + 1 + k + D, by omega, by omega, by omega, by omega, ?_⟩
      apply fin
      have hyz : (Y:ℤ) = y + 1 := by exact_mod_cast hy
      have hz4 : (Q:ℤ) = e*(2*n+3+D+b) := by exact_mod_cast h
      have hmul : (e:ℤ) * ((X:ℤ)*(X+1) + y*(y+1) + (y+1+k)*(y+1+k+1)) = (e:ℤ) * (((y:ℤ)+1+k+D)*(y+1+k+D+1)) := by
        linear_combination ((e:ℤ)*(2*D-y-Y)) * hyz + (2*(e:ℤ)*D) * hkz + ((e:ℤ)*(Y+X+b*D-1+2*D)) * hYz + (D:ℤ) * hz4 - (D:ℤ) * hQz - (2*(m:ℤ)*a*a) * hDz + (2*(e:ℤ)*(X+m*a*s)) * hXz
      have hz : (X:ℤ)*(X+1) + y*(y+1) + (y+1+k)*(y+1+k+1) = ((y:ℤ)+1+k+D)*(y+1+k+D+1) := mul_left_cancel₀ he0 hmul
      exact_mod_cast hz
