import OMAReductions.R_oeis_a225057_R1

-- Credit: @TehCoesy
namespace OMA.R_oeis_a225057_R1_H2_R2

-- Search for a prime coefficient in a restricted range, allowing odd powers.
def H1 : Prop := ∀ n : ℕ, 50 < n → ∃ p x y e f : ℕ,
    p.Prime ∧ p*6^n+1 < (2^n-1)^3 ∧ x.Prime ∧ y.Prime ∧ Odd e ∧ Odd f ∧
    p*6^n = x^e+1 ∧ p*6^n+1 = y^f

-- Only a lower bound for the base is needed in either congruence class.
def H2 : Prop := ∀ n x e : ℕ, x.Prime → Odd e →
    (2^n ∣ x^e+1 ∨ 2^n ∣ x^e-1) → 2^n-1 ≤ x

lemma belowCube (h : H2) (n x e : ℕ) (hx : x.Prime) (he : Odd e)
    (hd : 2^n ∣ x^e+1 ∨ 2^n ∣ x^e-1) (lt : x^e < (2^n-1)^3) : e = 1 := by
  have le := Nat.pow_le_pow_left (h n x e hx he hd) 3
  by_contra ne
  have ge : 3 ≤ e := by obtain ⟨j,hj⟩ := he; omega
  exact lt.not_ge (le.trans (Nat.pow_le_pow_right hx.pos ge))

theorem main : H1 → H2 → OMA.R_oeis_a225057_R1.H2 := by
  intro a b n hn
  obtain ⟨p,x,y,e,f,hp,lt,hx,hy,he,hf,L,R⟩ := a n hn
  have dv : 2^n ∣ p*6^n := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (by decide : 2 ∣ 6) n) _
  have dl : 2^n ∣ x^e+1 := by rw [← L]; exact dv
  have dr : 2^n ∣ y^f-1 := by rw [← R,Nat.add_sub_cancel]; exact dv
  have E := belowCube b n x e hx he (.inl dl) (by omega)
  have F := belowCube b n y f hy hf (.inr dr) (by omega)
  exact ⟨p,hp,by rw [L,E,pow_one,Nat.add_sub_cancel]; exact hx,
    by rw [R,F,pow_one]; exact hy⟩

end OMA.R_oeis_a225057_R1_H2_R2
