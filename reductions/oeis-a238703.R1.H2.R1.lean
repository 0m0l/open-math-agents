import OMAReductions.R_oeis_a238703_R1

/-!
# Prime witnesses on rational intervals for A238703

For each composite quotient q from 4 through 11, the table covers
all fourteen sixteenth-width cells in the fractional interval [1/8, 1).
A cell with index a and witness k must satisfy
16*p ≤ k*(16*q+a) and k*(16*q+a+1) ≤ 16*(p+1) for a prime p.
These arithmetic checks certify the floor for every ratio in the cell,
regardless of the size of its numerator or denominator.
-/

namespace OMA.R_oeis_a238703_R1_H2_R1

private def row : ℕ → Array ℕ
  | 4 => #[9, 7, 4, 4, 3, 3, 3, 3, 5, 5, 4, 4, 4, 4]
  | 6 => #[10, 6, 5, 5, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2]
  | 8 => #[9, 16, 5, 5, 8, 7, 2, 2, 2, 2, 2, 2, 2, 2]
  | 9 => #[8, 8, 4, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2]
  | 10 => #[10, 6, 4, 4, 3, 3, 3, 3, 5, 5, 4, 4, 4, 4]
  | _ => #[]

private def Checked (q a : ℕ) : Prop :=
  let k := (row q)[a - 2]?.getD 0
  let p := k * q + k * a / 16
  0 < k ∧ k < 3 * q ∧ 16 * p ≤ k * (16 * q + a) ∧
    k * (16 * q + a + 1) ≤ 16 * (p + 1) ∧ Nat.Prime p

private instance (q a : ℕ) : Decidable (Checked q a) := by
  unfold Checked
  infer_instance

private theorem row_4 : ∀ j : Fin 14, Checked 4 (j.val + 2) := by decide

private theorem row_6 : ∀ j : Fin 14, Checked 6 (j.val + 2) := by decide

private theorem row_8 : ∀ j : Fin 14, Checked 8 (j.val + 2) := by decide

private theorem row_9 : ∀ j : Fin 14, Checked 9 (j.val + 2) := by decide

private theorem row_10 : ∀ j : Fin 14, Checked 10 (j.val + 2) := by decide

private theorem table (q a : ℕ) (hq : 4 ≤ q) (hq' : q ≤ 11) (hnp : ¬q.Prime)
    (ha : 2 ≤ a) (ha' : a < 16) : Checked q a := by
  let j : Fin 14 := ⟨a - 2, by omega⟩
  have hj : j.val + 2 = a := by dsimp [j]; omega
  rw [← hj]
  interval_cases q
  · exact row_4 j
  · exact False.elim (hnp (by decide))
  · exact row_6 j
  · exact False.elim (hnp (by decide))
  · exact row_8 j
  · exact row_9 j
  · exact row_10 j
  · exact False.elim (hnp (by decide))

private theorem floor_cell {n m q r a k p : ℕ}
    (hn : m * q + r = n) (hk : 0 < k)
    (ha₀ : a * m ≤ 16 * r) (ha₁ : 16 * r < (a + 1) * m)
    (hp₀ : 16 * p ≤ k * (16 * q + a))
    (hp₁ : k * (16 * q + a + 1) ≤ 16 * (p + 1)) :
    k * n / m = p := by
  have hlow : m * (16 * q + a) ≤ 16 * n := calc
    m * (16 * q + a) = 16 * (m * q) + a * m := by ring
    _ ≤ 16 * (m * q) + 16 * r := Nat.add_le_add_left ha₀ _
    _ = 16 * n := by rw [← hn]; ring
  have hhigh : 16 * n < m * (16 * q + a + 1) := calc
    16 * n = 16 * (m * q) + 16 * r := by rw [← hn]; ring
    _ < 16 * (m * q) + (a + 1) * m := Nat.add_lt_add_left ha₁ _
    _ = m * (16 * q + a + 1) := by ring
  have low : 16 * (p * m) ≤ 16 * (k * n) := calc
    16 * (p * m) = m * (16 * p) := by ring
    _ ≤ m * (k * (16 * q + a)) := Nat.mul_le_mul_left _ hp₀
    _ = k * (m * (16 * q + a)) := by ring
    _ ≤ k * (16 * n) := Nat.mul_le_mul_left _ hlow
    _ = 16 * (k * n) := by ring
  have high : 16 * (k * n) < 16 * ((p + 1) * m) := calc
    16 * (k * n) = k * (16 * n) := by ring
    _ < k * (m * (16 * q + a + 1)) := Nat.mul_lt_mul_of_pos_left hhigh hk
    _ = m * (k * (16 * q + a + 1)) := by ring
    _ ≤ m * (16 * (p + 1)) := Nat.mul_le_mul_left _ hp₁
    _ = 16 * ((p + 1) * m) := by ring
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

/-- Residual ratios near their composite integer quotient. -/
def H1 : Prop :=
  ∀ n m : ℕ, 3 ≤ m → m < n → m.Coprime n → ¬ n.Prime →
    4 ≤ n / m → ¬ (n / m).Prime → n / m ≤ 11 → 8 * (n % m) < m →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (k * n / m)

/-- Residual ratios with a larger quotient. -/
def H2 : Prop :=
  ∀ n m : ℕ, 3 ≤ m → m < n → m.Coprime n → ¬ n.Prime →
    11 < n / m → ¬ (n / m).Prime →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (k * n / m)

theorem main : H1 → H2 → OMA.R_oeis_a238703_R1.H2 := by
  intro h1 h2 n m hm hmn hcop hnp hq₀ hqn
  by_cases hbig : 11 < n / m
  · exact h2 n m hm hmn hcop hnp hbig hqn
  by_cases hnear : 8 * (n % m) < m
  · exact h1 n m hm hmn hcop hnp hq₀ hqn (by omega) hnear
  let q := n / m
  let r := n % m
  let a := (16 * r) / m
  have mp : 0 < m := by omega
  have hn : m * q + r = n := Nat.div_add_mod n m
  have ha : 2 ≤ a := by
    change 2 ≤ 16 * r / m
    rw [Nat.le_div_iff_mul_le mp]
    change ¬8 * r < m at hnear
    omega
  have ha' : a < 16 := by
    change 16 * r / m < 16
    rw [Nat.div_lt_iff_lt_mul mp]
    have hr : r < m := Nat.mod_lt n mp
    omega
  have hlow : a * m ≤ 16 * r := (Nat.le_div_iff_mul_le mp).mp le_rfl
  have hhigh : 16 * r < (a + 1) * m :=
    (Nat.div_lt_iff_lt_mul mp).mp (Nat.lt_succ_self a)
  obtain ⟨hk, hkq, hp₀, hp₁, hp⟩ := table q a hq₀ (by exact Nat.le_of_not_gt hbig) hqn ha ha'
  let k := (row q)[a - 2]?.getD 0
  let p := k * q + k * a / 16
  have hmul : 3 * q ≤ m * q := Nat.mul_le_mul_right q hm
  have hkn : k < n := by
    change k < 3 * q at hkq
    omega
  have eqp : k * n / m = p := floor_cell hn hk hlow hhigh hp₀ hp₁
  exact ⟨k, hk, hkn, eqp.symm ▸ hp⟩

end OMA.R_oeis_a238703_R1_H2_R1
