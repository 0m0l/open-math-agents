import OMAReductions.R_mo_302465_R1_H2_R1

/-!
# Reduction of `mo-302465.R1.H2.R1.H2`

Reduces the ternary quadratic form `w ^ 2 + 32 * y ^ 2 + 32 * z ^ 2` on the progressions
`N(a, b) = 4 ^ a * (8 * b + 7) - 15` (`a ≥ 3`, `(a, b) ≠ (3, 0)`):
1. Proves the exact congruence equivalence: whenever `N % 32 = 17` and
   `N = w ^ 2 + 16 * (u ^ 2 + v ^ 2)` with `w % 16 = 7 ∨ w % 16 = 9`, then `u ≡ v (mod 2)`
   and setting `y = (u + v) / 2`, `z = (u - v) / 2` yields `N = w ^ 2 + 32 * y ^ 2 + 32 * z ^ 2`.
2. Directly verifies 58 concrete base cases by kernel arithmetic:
   - `a = 3, 1 ≤ b ≤ 32` (32 cases),
   - `a = 4, 0 ≤ b ≤ 16` (17 cases),
   - `a = 5, 0 ≤ b ≤ 8` (9 cases).
3. Splits the remaining open progressions into 3 disjoint hypotheses using the reduced
   form `w ^ 2 + 16 * (u ^ 2 + v ^ 2)` with `w % 16 = 7 ∨ w % 16 = 9`:
   - `H1`: `a = 3, 33 ≤ b`,
   - `H2`: even `a = 2 * k + 4` (`¬ (k = 0 ∧ b ≤ 16)`),
   - `H3`: odd `a = 2 * k + 5` (`¬ (k = 0 ∧ b ≤ 8)`).
-/

namespace OMA.R_mo_302465_R1_H2_R1_H2_R1

private theorem int_pow_two (a : Int) : a ^ 2 = a * a := by
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]

private theorem from_16_squares {N w u v : Int}
    (hN : N % 32 = 17) (hw : w % 16 = 7 ∨ w % 16 = 9)
    (heq : N = w ^ 2 + 16 * (u ^ 2 + v ^ 2)) :
    ∃ y z : Int, N = w ^ 2 + 32 * y ^ 2 + 32 * z ^ 2 := by
  have hw2_mod32 : (w ^ 2) % 32 = 17 := by
    have hm : w % 32 = 7 ∨ w % 32 = 9 ∨ w % 32 = 23 ∨ w % 32 = 25 := by omega
    rw [int_pow_two, Int.mul_emod]
    rcases hm with h | h | h | h <;> simp [h]
  have huv_even : (u ^ 2 + v ^ 2) % 2 = 0 := by
    have h16 : (16 * (u ^ 2 + v ^ 2)) % 32 = 0 := by
      have hmod : (w ^ 2 + 16 * (u ^ 2 + v ^ 2)) % 32 = 17 := heq ▸ hN
      rw [Int.add_emod, hw2_mod32] at hmod
      omega
    omega
  have hpar : (u + v) % 2 = 0 ∧ (u - v) % 2 = 0 := by
    have hu : u % 2 = 0 ∨ u % 2 = 1 := by omega
    have hv : v % 2 = 0 ∨ v % 2 = 1 := by omega
    rw [Int.add_emod, int_pow_two u, int_pow_two v, Int.mul_emod u u, Int.mul_emod v v] at huv_even
    rcases hu with hu0 | hu1 <;> rcases hv with hv0 | hv1
    · omega
    · simp [hu0, hv1] at huv_even
    · simp [hu1, hv0] at huv_even
    · omega
  let y := (u + v) / 2
  let z := (u - v) / 2
  have hy : u + v = 2 * y := by omega
  have hz : u - v = 2 * z := by omega
  have hu_eq : u = y + z := by omega
  have hv_eq : v = y - z := by omega
  refine ⟨y, z, ?_⟩
  have hid : u ^ 2 + v ^ 2 = 2 * y ^ 2 + 2 * z ^ 2 := by
    rw [hu_eq, hv_eq, int_pow_two, int_pow_two, int_pow_two, int_pow_two]
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    rw [Int.mul_comm z y]
    omega
  rw [heq, hid, Int.mul_add]
  have h1 : 16 * (2 * y ^ 2) = 32 * y ^ 2 := by rw [← Int.mul_assoc]; rfl
  have h2 : 16 * (2 * z ^ 2) = 32 * z ^ 2 := by rw [← Int.mul_assoc]; rfl
  rw [h1, h2, Int.add_assoc]

private theorem target_mod32 {a b : Nat} (ha : 3 ≤ a) :
    (((4 ^ a * (8 * b + 7) + 1 : Nat) : Int) - 16) % 32 = 17 := by
  have hpow : 4 ^ a = 64 * 4 ^ (a - 3) := by
    have h1 : 4 ^ (3 + (a - 3)) = 4 ^ 3 * 4 ^ (a - 3) := Nat.pow_add 4 3 (a - 3)
    have h2 : 3 + (a - 3) = a := by omega
    rw [h2] at h1
    exact h1
  rw [hpow, Nat.mul_assoc]
  omega

private def wit3 : Nat → Int × Int × Int
  | 1 => (23, 2, 3)
  | 2 => (23, 2, 5)
  | 3 => (23, 3, 6)
  | 4 => (23, 5, 6)
  | 5 => (25, 5, 7)
  | 6 => (25, 3, 9)
  | 7 => (23, 3, 10)
  | 8 => (23, 2, 11)
  | 9 => (71, 0, 0)
  | 10 => (23, 6, 11)
  | 11 => (23, 2, 13)
  | 12 => (41, 3, 12)
  | 13 => (23, 3, 14)
  | 14 => (23, 5, 14)
  | 15 => (25, 3, 15)
  | 16 => (25, 5, 15)
  | 17 => (23, 10, 13)
  | 18 => (57, 2, 14)
  | 19 => (25, 3, 17)
  | 20 => (23, 11, 14)
  | 21 => (23, 3, 18)
  | 22 => (23, 5, 18)
  | 23 => (23, 2, 19)
  | 24 => (57, 10, 14)
  | 25 => (23, 6, 19)
  | 26 => (25, 7, 19)
  | 27 => (71, 12, 12)
  | 28 => (23, 2, 21)
  | 29 => (23, 10, 19)
  | 30 => (23, 6, 21)
  | 31 => (23, 3, 22)
  | 32 => (23, 5, 22)
  | _ => (0, 0, 0)

private def wit4 : Nat → Int × Int × Int
  | 0 => (9, 2, 7)
  | 1 => (9, 6, 9)
  | 2 => (9, 9, 10)
  | 3 => (9, 7, 14)
  | 4 => (25, 6, 16)
  | 5 => (9, 7, 18)
  | 6 => (39, 14, 14)
  | 7 => (25, 0, 22)
  | 8 => (9, 6, 23)
  | 9 => (9, 2, 25)
  | 10 => (25, 0, 26)
  | 11 => (9, 9, 26)
  | 12 => (9, 14, 25)
  | 13 => (55, 3, 28)
  | 14 => (9, 7, 30)
  | 15 => (9, 22, 23)
  | 16 => (25, 6, 32)
  | _ => (0, 0, 0)

private def wit5 : Nat → Int × Int × Int
  | 0 => (9, 5, 14)
  | 1 => (9, 6, 21)
  | 2 => (9, 2, 27)
  | 3 => (57, 7, 29)
  | 4 => (55, 8, 33)
  | 5 => (55, 25, 28)
  | 6 => (55, 12, 39)
  | 7 => (55, 20, 39)
  | 8 => (9, 30, 37)
  | _ => (0, 0, 0)

private def check3 (b : Nat) : Bool :=
  let (w, y, z) := wit3 b
  (((4 ^ 3 * (8 * b + 7) + 1 : Nat) : Int) - 16) == w ^ 2 + 32 * y ^ 2 + 32 * z ^ 2

private def check4 (b : Nat) : Bool :=
  let (w, y, z) := wit4 b
  (((4 ^ 4 * (8 * b + 7) + 1 : Nat) : Int) - 16) == w ^ 2 + 32 * y ^ 2 + 32 * z ^ 2

private def check5 (b : Nat) : Bool :=
  let (w, y, z) := wit5 b
  (((4 ^ 5 * (8 * b + 7) + 1 : Nat) : Int) - 16) == w ^ 2 + 32 * y ^ 2 + 32 * z ^ 2

private def checkRange (f : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => f (lo + n) && checkRange f lo n

private theorem checkRange_true {f : Nat → Bool} {lo len b : Nat}
    (h : checkRange f lo len = true) (hlo : lo ≤ b) (hhi : b < lo + len) :
    f b = true := by
  induction len with
  | zero => omega
  | succ n ih =>
    unfold checkRange at h
    have h1 : f (lo + n) = true ∧ checkRange f lo n = true := by
      cases hf : f (lo + n) <;> cases hr : checkRange f lo n <;> simp [hf, hr] at h
      exact ⟨rfl, rfl⟩
    by_cases heq : b = lo + n
    · exact heq ▸ h1.1
    · exact ih h1.2 (by omega)

private theorem all_check3 : checkRange check3 1 32 = true := by decide
private theorem all_check4 : checkRange check4 0 17 = true := by decide
private theorem all_check5 : checkRange check5 0 9 = true := by decide

private theorem base_a3 {b : Nat} (hb1 : 1 ≤ b) (hb32 : b ≤ 32) :
    ∃ w y z : Int,
      ((4 ^ 3 * (8 * b + 7) + 1 : Nat) : Int) - 16 = w ^ 2 + 32 * y ^ 2 + 32 * z ^ 2 := by
  have hc := checkRange_true all_check3 hb1 (by omega)
  unfold check3 at hc
  rcases h : wit3 b with ⟨w, y, z⟩
  rw [h] at hc
  exact ⟨w, y, z, beq_iff_eq.mp hc⟩

private theorem base_a4 {b : Nat} (hb16 : b ≤ 16) :
    ∃ w y z : Int,
      ((4 ^ 4 * (8 * b + 7) + 1 : Nat) : Int) - 16 = w ^ 2 + 32 * y ^ 2 + 32 * z ^ 2 := by
  have hc := checkRange_true all_check4 (Nat.zero_le b) (by omega)
  unfold check4 at hc
  rcases h : wit4 b with ⟨w, y, z⟩
  rw [h] at hc
  exact ⟨w, y, z, beq_iff_eq.mp hc⟩

private theorem base_a5 {b : Nat} (hb8 : b ≤ 8) :
    ∃ w y z : Int,
      ((4 ^ 5 * (8 * b + 7) + 1 : Nat) : Int) - 16 = w ^ 2 + 32 * y ^ 2 + 32 * z ^ 2 := by
  have hc := checkRange_true all_check5 (Nat.zero_le b) (by omega)
  unfold check5 at hc
  rcases h : wit5 b with ⟨w, y, z⟩
  rw [h] at hc
  exact ⟨w, y, z, beq_iff_eq.mp hc⟩

/-- Remaining `a = 3` progression (`b ≥ 33`) in the reduced `w^2 + 16(u^2 + v^2)` form. -/
def H1 : Prop :=
  ∀ b : Nat, 33 ≤ b →
    ∃ w u v : Int, (w % 16 = 7 ∨ w % 16 = 9) ∧
      512 * (b : Int) + 433 = w ^ 2 + 16 * (u ^ 2 + v ^ 2)

/-- Remaining even `a = 2 * k + 4` progressions (`¬ (k = 0 ∧ b ≤ 16)`) in the reduced form. -/
def H2 : Prop :=
  ∀ k b : Nat, ¬ (k = 0 ∧ b ≤ 16) →
    ∃ w u v : Int, (w % 16 = 7 ∨ w % 16 = 9) ∧
      ((4 ^ (2 * k + 4) * (8 * b + 7) + 1 : Nat) : Int) - 16 = w ^ 2 + 16 * (u ^ 2 + v ^ 2)

/-- Remaining odd `a = 2 * k + 5` progressions (`¬ (k = 0 ∧ b ≤ 8)`) in the reduced form. -/
def H3 : Prop :=
  ∀ k b : Nat, ¬ (k = 0 ∧ b ≤ 8) →
    ∃ w u v : Int, (w % 16 = 7 ∨ w % 16 = 9) ∧
      ((4 ^ (2 * k + 5) * (8 * b + 7) + 1 : Nat) : Int) - 16 = w ^ 2 + 16 * (u ^ 2 + v ^ 2)

theorem main : H1 → H2 → H3 → OMA.R_mo_302465_R1_H2_R1.H2 := by
  intro h1 h2 h3 a b ha hne
  by_cases ha3 : a = 3
  · subst ha3
    have hb1 : 1 ≤ b := by
      by_cases hb0 : b = 0
      · subst hb0; exact False.elim (hne rfl)
      · omega
    by_cases hb32 : b ≤ 32
    · exact base_a3 hb1 hb32
    · obtain ⟨w, u, v, hw, heq⟩ := h1 b (by omega)
      have hN : ((4 ^ 3 * (8 * b + 7) + 1 : Nat) : Int) - 16 = 512 * (b : Int) + 433 := by
        have h64 : 4 ^ 3 = 64 := by decide
        rw [h64]; omega
      rw [hN]
      have hmod : (512 * (b : Int) + 433) % 32 = 17 := by omega
      obtain ⟨y, z, hyz⟩ := from_16_squares hmod hw heq
      exact ⟨w, y, z, hyz⟩
  · have ha4 : 4 ≤ a := by omega
    by_cases heven : a % 2 = 0
    · let k := (a - 4) / 2
      have ha_eq : a = 2 * k + 4 := by omega
      rw [ha_eq]
      by_cases hbase : k = 0 ∧ b ≤ 16
      · rcases hbase with ⟨hk0, hb16⟩
        rw [hk0]; exact base_a4 hb16
      · obtain ⟨w, u, v, hw, heq⟩ := h2 k b hbase
        obtain ⟨y, z, hyz⟩ := from_16_squares (target_mod32 (a := 2 * k + 4) (by omega)) hw heq
        exact ⟨w, y, z, hyz⟩
    · let k := (a - 5) / 2
      have ha_eq : a = 2 * k + 5 := by omega
      rw [ha_eq]
      by_cases hbase : k = 0 ∧ b ≤ 8
      · rcases hbase with ⟨hk0, hb8⟩
        rw [hk0]; exact base_a5 hb8
      · obtain ⟨w, u, v, hw, heq⟩ := h3 k b hbase
        obtain ⟨y, z, hyz⟩ := from_16_squares (target_mod32 (a := 2 * k + 5) (by omega)) hw heq
        exact ⟨w, y, z, hyz⟩

end OMA.R_mo_302465_R1_H2_R1_H2_R1
