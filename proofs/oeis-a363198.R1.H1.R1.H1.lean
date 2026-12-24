import OMAReductions.R_oeis_a363198_R1_H1_R1

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.S_oeis_a363198 OMA.R_oeis_a363198_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a363198_R1_H1_R1.H1 := by
  intro f _ N hN ho
  have hp : ∀ n, N ≤ n → f n % 2 = f (n - 3) % 2 := by
    intro n hn
    have h := ho n hn
    have h' := ho (n + 1) (by omega)
    have e1 : n + 1 - 1 = n := by omega
    have e2 : n + 1 - 2 = n - 1 := by omega
    have e3 : n + 1 - 3 = n - 2 := by omega
    rw [e1, e2, e3] at h'
    omega
  refine ⟨hp, ?_⟩
  let b := N - 3
  have hb : b + 3 = N := by dsimp [b]; omega
  have hs : (f b + f (b + 1) + f (b + 2)) % 2 = 1 := by
    have h := ho N (le_refl N)
    have e1 : N - 1 = b + 2 := by omega
    have e2 : N - 2 = b + 1 := by omega
    have e3 : N - 3 = b := rfl
    rw [e1, e2, e3] at h
    omega
  have hpat : ∀ k : ℕ, f (b + k) % 2 = f (b + k % 3) % 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k < 3
      · rw [Nat.mod_eq_of_lt hk]
      · have h1 := hp (b + k) (by omega)
        have he : b + k - 3 = b + (k - 3) := by omega
        rw [he, ih (k - 3) (by omega)] at h1
        have he' : (k - 3) % 3 = k % 3 := by omega
        rw [he'] at h1
        exact h1
  have hval : ∀ n, b ≤ n → f n % 2 = f (b + (n - b) % 3) % 2 := by
    intro n hn
    simpa only [Nat.add_sub_of_le hn] using hpat (n - b)
  have hcases :
      (f b % 2 = 1 ∧ f (b + 1) % 2 = 1 ∧ f (b + 2) % 2 = 1) ∨
      (f b % 2 = 1 ∧ f (b + 1) % 2 = 0 ∧ f (b + 2) % 2 = 0) ∨
      (f b % 2 = 0 ∧ f (b + 1) % 2 = 1 ∧ f (b + 2) % 2 = 0) ∨
      (f b % 2 = 0 ∧ f (b + 1) % 2 = 0 ∧ f (b + 2) % 2 = 1) := by omega
  rcases hcases with hall | h0 | h1 | h2
  · left
    intro n hn
    have h := hval n hn
    have hr : (n - b) % 3 < 3 := Nat.mod_lt _ (by decide)
    interval_cases e : (n - b) % 3 <;> (try simp at h) <;> omega
  · right
    refine ⟨b % 3, Nat.mod_lt _ (by decide), ?_⟩
    intro n hn
    have h := hval n hn
    have hr : (n - b) % 3 < 3 := Nat.mod_lt _ (by decide)
    interval_cases e : (n - b) % 3 <;> (try simp at h) <;> split_ifs <;> omega
  · right
    refine ⟨(b + 1) % 3, Nat.mod_lt _ (by decide), ?_⟩
    intro n hn
    have h := hval n hn
    have hr : (n - b) % 3 < 3 := Nat.mod_lt _ (by decide)
    interval_cases e : (n - b) % 3 <;> (try simp at h) <;> split_ifs <;> omega
  · right
    refine ⟨(b + 2) % 3, Nat.mod_lt _ (by decide), ?_⟩
    intro n hn
    have h := hval n hn
    have hr : (n - b) % 3 < 3 := Nat.mod_lt _ (by decide)
    interval_cases e : (n - b) % 3 <;> (try simp at h) <;> split_ifs <;> omega

