import OMAStatements.S_mo_434911
import Mathlib

private def Qt : Array ℕ :=
  (List.range 241).foldl (fun r i => r.push (if i % 2 = 1 ∨ i = 0 then 0 else r[i / 2]! + 1)) #[]

private def At : Array ℕ := (List.range 241).foldl (fun r i => r.push (if i = 0 then 1 else
  if i % 2 = 1 then r[i / 2]! else r[i / 2]! + r[i / 2 - 2 ^ Qt[i / 2]!]! +
    r[i - 2 ^ Qt[i / 2]!]!)) #[]

private theorem chk : ∀ i < 241, (i % 2 = 1 → Qt[i]! = 0) ∧
    (i ≠ 0 → i % 2 = 0 → Qt[i]! = Qt[i / 2]! + 1) ∧ (i % 2 = 1 → At[i]! = At[i / 2]!) ∧
    (i ≠ 0 → i % 2 = 0 → At[i]! = At[i / 2]! + At[i / 2 - 2 ^ Qt[i / 2]!]! +
      At[i - 2 ^ Qt[i / 2]!]!) := by decide +kernel

private theorem chk2 : At[0]! = 1 ∧ ∀ m < 5, ∀ n < 5, 2 ^ m * (2 ^ n - 1) < 241 ∧
    ((At[2 ^ m * (2 ^ n - 1)]! : ℕ) : ℤ) = ∑ j ∈ Finset.range (n + 1),
      ((j + 1).factorial : ℤ) * ((j : ℤ) + 1) ^ m * (Nat.stirlingSecond (n + 1) (j + 1) : ℤ) *
        (-1) ^ (n - j) := by decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_434911.main := by
  intro q a hq1 hq2 a0 ha1 ha2 m hm n hn
  have hQ : ∀ i < 241, 1 ≤ i → q i = Qt[i]! := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi h1
      obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i
      · rw [hq2 k (by omega), ih k (by omega) (by omega) (by omega),
          (chk _ hi).2.1 (by omega) (by omega), show 2 * k / 2 = k by omega]
      · rw [hq1, (chk _ hi).1 (by omega)]
  have hA : ∀ i < 241, a i = At[i]! := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i
      · rcases Nat.eq_zero_or_pos k with rfl | hk
        · rw [Nat.mul_zero, a0, chk2.1]
        · have hp := Nat.two_pow_pos Qt[k]!
          rw [ha2 k hk, hQ k (by omega) hk, ih k (by omega) (by omega),
            ih (k - 2 ^ Qt[k]!) (by omega) (by omega),
            ih (2 * k - 2 ^ Qt[k]!) (by omega) (by omega),
            (chk _ hi).2.2.2 (by omega) (by omega), show 2 * k / 2 = k by omega]
      · rw [ha1, ih k (by omega) (by omega), (chk _ hi).2.2.1 (by omega),
          show (2 * k + 1) / 2 = k by omega]
  simp only [Finset.mem_range] at hm hn
  obtain ⟨h1, h2⟩ := chk2.2 m hm n hn
  rw [hA _ h1, h2]
