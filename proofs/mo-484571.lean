import OMAStatements.S_mo_484571
import Mathlib

/-!
For `n ≤ 24` we have `n ^ 422 ≡ n ^ 2 [MOD 4900]` (checked by computation), so for exponents `m ≥ 2`
the sum `∑ n ^ m` modulo `4900` is unchanged when `420` is added to `m`. Hence the sum for the
exponent `2p` agrees modulo `4900` with the one for `2r`, where `r = p % 210`. For a prime `p > 3`,
`r` is odd and not divisible by `3`; all such residues are checked by computation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_484571.main := by
  have h1 : ∀ n, n < 25 → n ^ 422 % 4900 = n ^ 2 % 4900 := by decide +kernel
  have hterm : ∀ n m, n < 25 → 2 ≤ m → n ^ (m + 420) % 4900 = n ^ m % 4900 := by
    intro n m hn hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [show 2 + k + 420 = k + 422 by ring, pow_add, Nat.mul_mod, h1 n hn, ← Nat.mul_mod,
      ← pow_add, add_comm k 2]
  have hsum : ∀ s : Finset ℕ, (∀ n ∈ s, n < 25) → ∀ m, 2 ≤ m →
      (∑ n ∈ s, n ^ (m + 420)) % 4900 = (∑ n ∈ s, n ^ m) % 4900 := by
    intro s hs m hm
    rw [Finset.sum_nat_mod, Finset.sum_nat_mod s 4900 (fun n => n ^ m)]
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    exact hterm n m (hs n hn) hm
  have hper : ∀ s : Finset ℕ, (∀ n ∈ s, n < 25) → ∀ q m, 2 ≤ m →
      (∑ n ∈ s, n ^ (m + 420 * q)) % 4900 = (∑ n ∈ s, n ^ m) % 4900 := by
    intro s hs q
    induction q with
    | zero => intro m _; rfl
    | succ q ih =>
      intro m hm
      rw [show m + 420 * (q + 1) = (m + 420 * q) + 420 by ring, hsum s hs _ (by omega), ih m hm]
  have hfin : ∀ r, r < 210 → r % 2 = 1 → r % 3 ≠ 0 →
      (∑ n ∈ Finset.Icc 1 24, n ^ (2 * r)) % 4900 = 0 := by decide +kernel
  refine ⟨by decide +kernel, ?_⟩
  intro p hp hp3
  have h2 : p % 2 = 1 := by
    by_contra h
    have hd : 2 ∣ p := by omega
    rcases hp.eq_one_or_self_of_dvd 2 hd with h' | h' <;> omega
  have h3 : p % 3 ≠ 0 := by
    intro h
    have hd : 3 ∣ p := by omega
    rcases hp.eq_one_or_self_of_dvd 3 hd with h' | h' <;> omega
  have hs : ∀ n ∈ Finset.Icc 1 24, n < 25 := by
    intro n hn
    have := (Finset.mem_Icc.1 hn).2
    omega
  have key := hper _ hs (p / 210) (2 * (p % 210)) (by omega)
  rw [show 2 * (p % 210) + 420 * (p / 210) = 2 * p by omega] at key
  apply Nat.dvd_of_mod_eq_zero
  show (∑ n ∈ Finset.Icc 1 24, n ^ (2 * p)) % 4900 = 0
  rw [key]
  exact hfin (p % 210) (Nat.mod_lt _ (by norm_num)) (by omega) (by omega)
