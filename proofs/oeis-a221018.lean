import OMAStatements.S_oeis_a221018

theorem OMA.solution : type_of% @OMA.S_oeis_a221018.main := by
  rintro k ⟨hk, -, h1, h2⟩
  have R b d (hb : 0 < b) (hd : d ∣ Nat.fib b) (s : ∀ g : Fin (b + 1), (g : ℕ) ∣ b → d ∣ Nat.fib g → (g : ℕ) = b)
      (h : d ∣ k + 1 ∨ d ∣ k - 1) : b ∣ k := by
    rw [← s ⟨_, Nat.lt_succ_of_le (Nat.gcd_le_left k hb)⟩ (Nat.gcd_dvd_left b k)
      (by rw [Nat.fib_gcd]; exact Nat.dvd_gcd hd (h.elim (·.trans h1) (·.trans h2)))]
    exact Nat.gcd_dvd_right b k
  have : 2 ∣ k := by
    by_contra
    by_cases 3 ∣ k
    · have := R 6 4 (by decide) (by decide) (by decide) (by omega)
      omega
    · have := R 4 3 (by decide) (by decide) (by decide)
        ((by omega : k % 3 = 2 ∨ k % 3 = 1).imp (fun _ => ⟨k / 3 + 1, by omega⟩) fun _ => ⟨k / 3, by omega⟩)
      omega
  by_contra
  have := R 5 5 (by decide) (by decide) (by decide)
    ((by omega : k % 10 = 4 ∨ k % 10 = 6).imp (fun _ => ⟨2 * (k / 10) + 1, by omega⟩) fun _ => ⟨2 * (k / 10) + 1, by omega⟩)
  omega
