import OMAStatements.S_oeis_a073883

open OMA.S_oeis_a073883 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a073883.main := by
  let tot (n : ℕ) := ∑ i : Fin n, a (i.val + 1)
  have ts (n : ℕ) : tot (n + 1) = tot n + a (n + 1) := Fin.sum_univ_castSucc _
  let alw (n m : ℕ) := 0 < m ∧ (∀ i : Fin (n + 1), a (i.val + 1) ≠ m) ∧ ∃ p : ℕ, p.Prime ∧ tot (n + 1) + m = (n + 2) * p
  have ch (n : ℕ) : alw n (a (n + 2)) := by
    rw [a]; apply Nat.sInf_mem (s := {m | alw n m})
    let s := tot (n + 1)
    obtain ⟨p, lrg, pr⟩ := Nat.exists_infinite_primes (s + 1)
    have : 2 * p ≤ (n + 2) * p := Nat.mul_le_mul_right p (by omega)
    exact ⟨(n + 2) * p - s, by omega, fun i => by
      have : a (i.val + 1) ≤ s := single_le_sum (f := fun i : Fin (n + 1) => a (i.val + 1)) (fun _ _ => Nat.zero_le _) (mem_univ i)
      omega, p, pr, by change s + ((n + 2) * p - s) = (n + 2) * p; omega⟩
  have lst {n m : ℕ} (hm : alw n m) : a (n + 2) ≤ m := by rw [a]; exact Nat.sInf_le hm
  have a1 : a 1 = 1 := by rw [a]
  have s1 : tot 1 = 1 := by simp [tot, a1]
  have a2 : a 2 = 3 := by
    have hi : a 2 ≤ 3 := lst ⟨by decide, fun i => by fin_cases i <;> norm_num [a1], 2, Nat.prime_two, by norm_num [s1]⟩
    obtain ⟨pos, fr, p, _, eq⟩ := ch 0
    have ne := fr 0; change a 1 ≠ a 2 at ne; rw [a1] at ne
    change tot 1 + a 2 = 2 * p at eq; rw [s1] at eq; change 0 < a 2 at pos; omega
  have s2 : tot 2 = 4 := by rw [ts 1, s1, a2]
  have a3 : a 3 = 2 := by
    have hi : a 3 ≤ 2 := lst ⟨by decide, fun i => by fin_cases i <;> norm_num [a1, a2], 2, Nat.prime_two, by norm_num [s2]⟩
    obtain ⟨pos, fr, _⟩ := ch 1
    have ne := fr 0; change a 1 ≠ a 3 at ne; rw [a1] at ne; change 0 < a 3 at pos; omega
  have s3 : tot 3 = 6 := by rw [ts 2, s2, a3]
  have a4 : a 4 = 6 := by
    have hi : a 4 ≤ 6 := lst ⟨by decide, fun i => by fin_cases i <;> norm_num [a1, a2, a3], 3, by decide, by norm_num [s3]⟩
    obtain ⟨pos, fr, p, _, eq⟩ := ch 2
    have ne := fr 2; change a 3 ≠ a 4 at ne; rw [a3] at ne
    change tot 3 + a 4 = 4 * p at eq; rw [s3] at eq; change 0 < a 4 at pos; omega
  have abv (j : ℕ) : 2 * (j + 4) < tot (j + 4) := by
    induction j with
    | zero => norm_num [ts 3, s3, a4]
    | succ j ih =>
      obtain ⟨pos, fr, _⟩ := ch (j + 3)
      have h1 := fr ⟨0, by omega⟩; have h2 := fr ⟨2, by omega⟩
      change a 1 ≠ a (j + 5) at h1; change a 3 ≠ a (j + 5) at h2; rw [a1] at h1; rw [a3] at h2
      change 0 < a (j + 5) at pos
      rw [show j + 1 + 4 = (j + 4) + 1 by omega, ts]; change 2 * (j + 4 + 1) < tot (j + 4) + a (j + 5); omega
  have spar (j : ℕ) : tot (j + 4) % 2 = (j + 4) % 2 := by
    obtain ⟨_, _, p, hp, eq⟩ := ch (j + 2)
    have h : tot (j + 4) = (j + 4) * p := (ts (j + 3)).trans eq
    have pne : p ≠ 2 := fun e => by have := abv j; rw [h, e] at this; omega
    rw [h, Nat.mul_mod, Nat.odd_iff.1 (hp.odd_of_ne_two pne), mul_one, Nat.mod_mod]
  refine ⟨4, by decide, fun n hn => ?_⟩
  by_cases h : n < 5
  · interval_cases n <;> norm_num [a1, a2, a3, a4]
  · have h1 := spar (n - 5); have h2 := spar (n - 5 + 1)
    rw [show n - 5 + 1 + 4 = (n - 5 + 4) + 1 by omega, ts] at h2
    change (tot (n - 5 + 4) + a (n - 5 + 5)) % 2 = (n - 5 + 5) % 2 at h2
    rw [show n - 5 + 5 = n by omega] at h2; omega
