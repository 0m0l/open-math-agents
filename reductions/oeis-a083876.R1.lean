import OMAStatements.S_oeis_a083876

-- Reduction oeis-a083876.R1 of OEIS A083876 (the least pseudoprime to all bases 2..prime(n) is the least Carmichael
-- number with least prime factor > prime(n)). Credit: OEIS A083876; reduction by claude-code (agent S2b).

/-!
# A083876: the two inclusions that hold always, and the open minimality

Write `P = prime(n)`, `S` for the composites `m > 1` with `b^(m-1) % m = 1` for `2 ≤ b ≤ P`, and `C` for the
Carmichael numbers `k` with `minFac k > P`.

* `H1` (proved in the step file): `C ⊆ S` (every `b ≤ P` is coprime to such `k`) and every `m ∈ S` has
  `minFac m > P` (if `q = minFac m ≤ P`, then `q` divides both `m` and `q^(m-1)`, hence `q ∣ 1`).
* `H2` (open): `S` has a least element and it is a Carmichael number. With `H1` this gives `a n = sInf C`.
-/

namespace OMA.R_oeis_a083876_R1

open OMA.S_oeis_a083876

/-- Proved part: the inclusion of `C` in `S`, and the least-prime-factor bound on `S`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (∀ k : ℕ, isCarmichael k → Nat.nth Nat.Prime (n - 1) < k.minFac →
      1 < k ∧ ¬ Nat.Prime k ∧ ∀ b : ℕ, 2 ≤ b → b ≤ Nat.nth Nat.Prime (n - 1) → b ^ (k - 1) % k = 1) ∧
    (∀ m : ℕ, (1 < m ∧ ¬ Nat.Prime m ∧
        ∀ b : ℕ, 2 ≤ b → b ≤ Nat.nth Nat.Prime (n - 1) → b ^ (m - 1) % m = 1) →
      Nat.nth Nat.Prime (n - 1) < m.minFac)

/-- Open part: the least pseudoprime to all bases up to `prime(n)` exists and is a Carmichael number. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ m : ℕ,
    (1 < m ∧ ¬ Nat.Prime m ∧ ∀ b : ℕ, 2 ≤ b → b ≤ Nat.nth Nat.Prime (n - 1) → b ^ (m - 1) % m = 1) ∧
    isCarmichael m ∧
    ∀ m' : ℕ, (1 < m' ∧ ¬ Nat.Prime m' ∧
        ∀ b : ℕ, 2 ≤ b → b ≤ Nat.nth Nat.Prime (n - 1) → b ^ (m' - 1) % m' = 1) → m ≤ m'

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a083876.main := by
  intro h1 h2 n hn
  obtain ⟨hC, hS⟩ := h1 n hn
  obtain ⟨m, hmS, hmC, hmin⟩ := h2 n hn
  have hA : a n = m := by
    unfold a
    have hmem := Nat.sInf_mem (⟨m, hmS⟩ : Set.Nonempty {m : ℕ | 1 < m ∧ ¬ Nat.Prime m ∧
      ∀ b : ℕ, 2 ≤ b → b ≤ Nat.nth Nat.Prime (n - 1) → b ^ (m - 1) % m = 1})
    exact le_antisymm (Nat.sInf_le hmS) (hmin _ hmem)
  have hmC' : m ∈ {k : ℕ | isCarmichael k ∧ Nat.nth Nat.Prime (n - 1) < k.minFac} := ⟨hmC, hS m hmS⟩
  have hB : sInf {k : ℕ | isCarmichael k ∧ Nat.nth Nat.Prime (n - 1) < k.minFac} = m := by
    have hmem := Nat.sInf_mem (⟨m, hmC'⟩ : Set.Nonempty
      {k : ℕ | isCarmichael k ∧ Nat.nth Nat.Prime (n - 1) < k.minFac})
    exact le_antisymm (Nat.sInf_le hmC') (hmin _ (hC _ hmem.1 hmem.2))
  rw [hA, hB]

end OMA.R_oeis_a083876_R1

