import OMAReductions.R_mo_181683_R1_H2_R1

-- Two-sided Pell argument from @pmaster's reduction of Kieren MacMillan's MO 181683.
private theorem sizeWindow {a b u v A B d : ℕ}
    (e1 : d ^ 2 = 2 * a ^ 2 * (u * A) + 1)
    (e2 : d ^ 2 + 1 = 2 * b ^ 2 * (v * B))
    (e3 : a * b = u * v + d) (cone : 2 * d ≤ u * v)
    (hu : 0 < u) (hA : 0 < A) :
    18 * (u * A) < b ^ 2 ∧ 18 * (v * B) ≤ a ^ 2 := by
  have hab : 3 * d ≤ a * b := by omega
  have hsquare := Nat.pow_le_pow_left hab 2
  have hscaled : a ^ 2 * (18 * (u * A)) < a ^ 2 * b ^ 2 := by
    nlinarith only [hsquare, e1]
  have hfirst := Nat.lt_of_mul_lt_mul_left hscaled
  refine ⟨hfirst, ?_⟩
  have huA := Nat.mul_pos hu hA
  have hb9 : 9 < b ^ 2 := by omega
  by_contra! hlt
  have hstep : a ^ 2 + 1 ≤ 18 * (v * B) := by omega
  have hmul := Nat.mul_le_mul_left (b ^ 2) hstep
  nlinarith only [hsquare, e2, hmul, hb9]

private theorem normIdentities {a b u v A B d m n : ℕ} (hu : 0 < u) (hv : 0 < v)
    (e1 : d ^ 2 = 2 * a ^ 2 * (u * A) + 1) (e2 : d ^ 2 + 1 = 2 * b ^ 2 * (v * B))
    (e3 : a * b = u * v + d) (em : a ^ 2 = u * m + v * B) (en : b ^ 2 = v * n + u * A) :
    v ^ 2 * (n * B) = u ^ 2 * (m * A) + 1 ∧ m * n = u * v + 2 * d + A * B := by
  have hprod : (u * m + v * B) * (v * n + u * A) = (u * v + d) ^ 2 := by
    rw [← em, ← en, ← mul_pow, e3]
  rw [em] at e1
  rw [en] at e2
  constructor
  · nlinarith only [e1, e2]
  · apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hu hv)
    nlinarith only [hprod, e1, e2]

private theorem crossWitness {x y k : ℕ} (hy : 0 < y) (h : y < x)
    (hd : (k : ℤ) ∣ (x : ℤ) - (y : ℤ)) :
    k < x ∧ ∃ m : ℕ, x = k * m + y := by
  have hk : k ∣ x - y := by
    apply Int.natCast_dvd_natCast.mp
    simpa only [Nat.cast_sub h.le] using hd
  have hbound := Nat.le_of_dvd (Nat.sub_pos_of_lt h) hk
  obtain ⟨m, hm⟩ := hk
  exact ⟨by omega, m, by omega⟩

theorem OMA.solution : OMA.R_mo_181683_R1_H2_R1.H2 := by
  intro a b u v A B d hd e1 e2 e3 cone du dv
  have hd2 : 4 ≤ d^2 := by simpa using Nat.pow_le_pow_left hd 2
  have hn1 : 2*a^2*(u*A) ≠ 0 := by omega
  have hn2 : 2*b^2*(v*B) ≠ 0 := by omega
  have ⟨ha₀, hu₀, hA₀⟩ : a ≠ 0 ∧ u ≠ 0 ∧ A ≠ 0 := by
    simpa [mul_ne_zero_iff, and_assoc] using hn1
  have ⟨_, hv₀, hB₀⟩ : b ≠ 0 ∧ v ≠ 0 ∧ B ≠ 0 := by
    simpa [mul_ne_zero_iff, and_assoc] using hn2
  have ha := Nat.pos_of_ne_zero ha₀
  have hu := Nat.pos_of_ne_zero hu₀
  have hv := Nat.pos_of_ne_zero hv₀
  have hA := Nat.pos_of_ne_zero hA₀
  have hB := Nat.pos_of_ne_zero hB₀
  obtain ⟨s1,s2⟩ := sizeWindow e1 e2 e3 cone hu hA
  have pu := Nat.mul_pos hu hA
  have pv := Nat.mul_pos hv hB
  obtain ⟨ua,m,em⟩ := crossWitness pv (show v*B < a^2 by omega)
    (show (u : ℤ) ∣ (a^2 : ℕ) - ((v*B : ℕ) : ℤ) by push_cast; exact du)
  obtain ⟨vb,n,en⟩ := crossWitness pu (show u*A < b^2 by omega)
    (show (v : ℤ) ∣ (b^2 : ℕ) - ((u*A : ℕ) : ℤ) by push_cast; exact dv)
  have uv : 2*(a*b) ≤ 3*(u*v) := by omega
  have ub : 18*u < b^2 := by
    have := Nat.le_mul_of_pos_right u hA
    omega
  have va : 18*v ≤ a^2 := by
    have := Nat.le_mul_of_pos_right v hB
    omega
  refine ⟨⟨?_, ?_, ?_, ?_⟩, m, n, em, en, normIdentities hu hv e1 e2 e3 em en⟩
  · apply Nat.le_of_mul_le_mul_right _ ha
    nlinarith only [uv, Nat.mul_le_mul_left u va]
  · apply Nat.lt_of_mul_lt_mul_right (a := b)
    nlinarith only [uv, Nat.mul_lt_mul_of_pos_left vb hu]
  · apply Nat.lt_of_mul_lt_mul_right (a := b)
    nlinarith only [uv, Nat.mul_lt_mul_of_pos_left ub hv]
  · apply Nat.lt_of_mul_lt_mul_right (a := a)
    nlinarith only [uv, Nat.mul_lt_mul_of_pos_left ua hv]
