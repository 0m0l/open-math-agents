import OMAReductions.R_mse_5038841_R1_H2_R1_H2_R1

/-!
Eight infinite residue classes in the Collatz process with optional division by five
have uniform affine descent certificates. Writing `n = 5120 q + B`, a greedy run of moves on
the affine form `a q + b` (halve when `b` is even, divide by five when possible, otherwise
`3x+1` then halve) descends below `n` for every lift `B` of the eight classes.

The original Move relation is by @ymontenegro. The parent residue reduction is by
@aaddbda. The affine certificates are generated greedily and checked by `decide`.
-/

namespace OMA.R_mse_5038841_R1_H2_R1_H2_R1

open OMA.S_mse_5038841 Relation

private def nx (a b : ℕ) : ℕ × ℕ :=
  if b % 2 = 0 then (a / 2, b / 2) else if a % 5 = 0 ∧ b % 5 = 0 then (a / 5, b / 5)
  else (3 * a / 2, (3 * b + 1) / 2)

private def ok (B : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, a, b => (a ≤ 5120 ∧ b < B ∧ 0 < b) || (a % 2 = 0 && ok B f (nx a b).1 (nx a b).2)

private theorem stp (q : ℕ) {a b : ℕ} (h : a % 2 = 0) :
    ReflTransGen Move (a * q + b) ((nx a b).1 * q + (nx a b).2) := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
  unfold nx
  split_ifs with h1 h2
  · rw [show 2 * k / 2 = k by omega, Nat.mul_assoc]
    generalize k * q = X
    exact .single (by simp only [Move, Nat.even_iff, Nat.odd_iff]; omega)
  · obtain ⟨j, rfl⟩ : ∃ j, k = 5 * j := ⟨k / 5, by omega⟩
    rw [show 2 * (5 * j) / 5 = 2 * j by omega, show 2 * (5 * j) * q = 10 * (j * q) by ring,
      Nat.mul_assoc]
    generalize j * q = X
    exact .single (by simp only [Move, Nat.even_iff, Nat.odd_iff]; omega)
  · rw [show 3 * (2 * k) / 2 = 3 * k by omega, Nat.mul_assoc, Nat.mul_assoc]
    generalize k * q = X
    exact .trans (.single (show Move _ (3 * (2 * X + b) + 1) by simp only [Move, Nat.odd_iff, and_true]; omega))
      (.single (by simp only [Move, Nat.even_iff, Nat.odd_iff]; omega))

private theorem snd (B q : ℕ) : ∀ f a b, ok B f a b →
    ∃ m, 0 < m ∧ m < 5120 * q + B ∧ ReflTransGen Move (a * q + b) m
  | 0, _, _, h => by simp [ok] at h
  | f + 1, a, b, h => by
    simp only [ok, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨ha, hb, h0⟩ | ⟨ha, h⟩
    · have := Nat.mul_le_mul_right q ha
      exact ⟨a * q + b, by omega, by omega, .refl⟩
    · obtain ⟨m, h1, h2, h3⟩ := snd B q f _ _ h
      exact ⟨m, h1, h2, (stp q ha).trans h3⟩

end OMA.R_mse_5038841_R1_H2_R1_H2_R1

open OMA.R_mse_5038841_R1_H2_R1_H2_R1 in
theorem OMA.solution : OMA.R_mse_5038841_R1_H2_R1_H2_R1.H1 := by
  intro n _ hr
  have h : ∀ r ∈ ([199, 207, 219, 351, 431, 507, 551, 559] : List ℕ), ∀ j < 8,
      ok (r + 640 * j) 12 5120 (r + 640 * j) := by decide +kernel
  have e : n % 5120 = n % 640 + 640 * (n % 5120 / 640) := by omega
  have := snd _ (n / 5120) _ _ _ (h _ hr (n % 5120 / 640) (by omega))
  rwa [← e, Nat.div_add_mod] at this
