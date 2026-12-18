import OMAStatements.S_oeis_a066023

/-!
# Reduction oeis-a066023.R2 (Mathar's conjecture `a n = n ^ 3`)

`a n` is the least `m` with `m ^ 7 + 1 = k * (n ^ 7 + 1)` for some `k > 1`.

Proved here, for every `n > 1`:
* `n ^ 3` is always admissible, since `(n ^ 3) ^ 7 + 1 = (n ^ 14 - n ^ 7 + 1) * (n ^ 7 + 1)`,
  so `a n ≤ n ^ 3`;
* every admissible `m` satisfies `n < m`;
* conversely, any `m > n` with `n ^ 7 + 1 ∣ m ^ 7 + 1` is admissible.

So the conjecture is exactly the divisibility statement: no `m` with `n < m < n ^ 3` has
`n ^ 7 + 1 ∣ m ^ 7 + 1`. It is split into a finite range and the open tail.

* `H1` (finite range, `2 ≤ n ≤ 50`): a finite computation; for each `n` a scan of
  `m = n + 1 .. n ^ 3 - 1`. (Checked numerically, by enumerating every root of
  `x ^ 7 ≡ -1 mod n ^ 7 + 1`, for all `n < 11000`: no exception.)
* `H2` (the open tail, `n > 50`): the whole difficulty. The roots of `x ^ 7 ≡ -1` modulo
  `n ^ 7 + 1` always include `-1, n, -n^2, n^3, -n^4, n^5, -n^6`, of which `n ^ 3` is the
  least above `n`; when `n ^ 7 + 1` has several prime factors `≡ 1 mod 7` the Chinese remainder
  theorem produces further roots, and nothing known keeps them above `n ^ 3`.
-/

namespace OMA.R_oeis_a066023_R2

/-- The finite range: for `2 ≤ n ≤ 50` no `m` strictly between `n` and `n ^ 3` has
`n ^ 7 + 1 ∣ m ^ 7 + 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 50 → ∀ m : ℕ, n < m → m < n ^ 3 → ¬ (n ^ 7 + 1 ∣ m ^ 7 + 1)

/-- The open tail: for `n > 50` no `m` strictly between `n` and `n ^ 3` has
`n ^ 7 + 1 ∣ m ^ 7 + 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 50 < n → ∀ m : ℕ, n < m → m < n ^ 3 → ¬ (n ^ 7 + 1 ∣ m ^ 7 + 1)

lemma cube_mem (n : ℕ) (hn : 1 < n) :
    n ^ 3 ∈ {m : ℕ | ∃ k : ℕ, 1 < k ∧ m ^ 7 + 1 = k * (n ^ 7 + 1)} := by
  have h7 : n ^ 7 < n ^ 14 := Nat.pow_lt_pow_right hn (by norm_num)
  refine ⟨n ^ 14 - n ^ 7 + 1, by omega, ?_⟩
  have hle : n ^ 7 ≤ n ^ 14 := h7.le
  zify [hle]
  ring

lemma lt_of_mem {n m : ℕ} (h : m ∈ {m : ℕ | ∃ k : ℕ, 1 < k ∧ m ^ 7 + 1 = k * (n ^ 7 + 1)}) :
    n < m := by
  obtain ⟨k, hk, he⟩ := h
  have h1 : n ^ 7 + 1 < m ^ 7 + 1 := by
    rw [he]
    have : 0 < n ^ 7 + 1 := by positivity
    nlinarith
  have h2 : n ^ 7 < m ^ 7 := by omega
  exact lt_of_pow_lt_pow_left₀ 7 (Nat.zero_le _) h2

lemma core_implies (hcore : ∀ n : ℕ, 1 < n → ∀ m : ℕ, n < m → m < n ^ 3 →
    ¬ (n ^ 7 + 1 ∣ m ^ 7 + 1)) (n : ℕ) (hn : 1 < n) : OMA.S_oeis_a066023.a n = n ^ 3 := by
  have hmem := Nat.sInf_mem (⟨_, cube_mem n hn⟩ :
    Set.Nonempty {m : ℕ | ∃ k : ℕ, 1 < k ∧ m ^ 7 + 1 = k * (n ^ 7 + 1)})
  have hle := Nat.sInf_le (cube_mem n hn)
  show sInf {m : ℕ | ∃ k : ℕ, 1 < k ∧ m ^ 7 + 1 = k * (n ^ 7 + 1)} = n ^ 3
  refine le_antisymm hle ?_
  by_contra hlt
  push Not at hlt
  have hgt := lt_of_mem hmem
  obtain ⟨k, _, he⟩ := hmem
  exact hcore n hn _ hgt hlt ⟨k, by rw [he, mul_comm]⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a066023.main := by
  intro h1 h2
  refine core_implies ?_
  intro n hn m hm1 hm2
  by_cases h : n ≤ 50
  · exact h1 n hn h m hm1 hm2
  · exact h2 n (by omega) m hm1 hm2

end OMA.R_oeis_a066023_R2
