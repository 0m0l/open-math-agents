import OMAReductions.R_Erdos249_erdos_249_R1

namespace OMA.R_Erdos249_erdos_249_R1_H2_R2

open scoped Nat

/-- Split the prefix at a and reindex its last k terms. This follows by
Finset.sum_range_add and distributing the power of two over the first sum. -/
def H1 : Prop :=
  ∀ a k : ℕ,
    (∑ n ∈ Finset.range (a + k + 1), φ n * 2 ^ (a + k - n)) =
    (∑ n ∈ Finset.range (a + 1), φ n * 2 ^ (a - n)) * 2 ^ k +
    ∑ i ∈ Finset.range k, φ (a + 1 + i) * 2 ^ (k - 1 - i)

/-- Separate two shifted totient blocks modulo 2^k, allowing for the
maximum carry from each omitted tail. The offsets u,v represent all
possible lifts, so this test uses only the two blocks. -/
def H2 : Prop :=
  ∀ a b : ℕ, a ≠ b → ∃ k : ℕ, ∀ u v : ℕ,
    let x := u * 2 ^ k + ∑ i ∈ Finset.range k, φ (a + 1 + i) * 2 ^ (k - 1 - i)
    let y := v * 2 ^ k + ∑ i ∈ Finset.range k, φ (b + 1 + i) * 2 ^ (k - 1 - i)
    x + (a + k + 2) < y ∨ y + (b + k + 2) < x

theorem main : H1 → H2 → OMA.R_Erdos249_erdos_249_R1.H2 := by
  intro splitBlock sep p q hq
  let f : Fin (q + 1) → Fin q := fun i =>
    ⟨p * 2 ^ i.val % q, Nat.mod_lt _ hq⟩
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  let a := i.val
  let b := j.val
  have hr : p * 2 ^ a % q = p * 2 ^ b % q := congrArg Fin.val he
  obtain ⟨k, hk⟩ := sep a b (fun h => hij (Fin.ext h))
  let d := fun n : ℕ => p * 2 ^ n / q
  have eq : p * 2 ^ a + q * d b = p * 2 ^ b + q * d a := by
    have ha := Nat.mod_add_div (p * 2 ^ a) q
    have hb := Nat.mod_add_div (p * 2 ^ b) q
    dsimp [d]
    omega
  have scale := congrArg (fun z : ℕ => z * 2 ^ k) eq
  simp only [add_mul, mul_assoc, ← pow_add] at scale
  by_contra! bad
  have ha := bad (a + k)
  have hb := bad (b + k)
  rw [splitBlock] at ha hb
  let P := fun m : ℕ => ∑ n ∈ Finset.range (m + 1), φ n * 2 ^ (m - n)
  rcases hk (P a + d b) (P b + d a) with h | h <;>
    have ht := Nat.mul_lt_mul_of_pos_left h hq <;>
    simp only [P, add_mul, mul_add, mul_assoc] at ht ha hb <;>
    omega

end OMA.R_Erdos249_erdos_249_R1_H2_R2
