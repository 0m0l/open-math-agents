import OMAReductions.R_oeis_a096659_R1

-- Step oeis-a096659.R1.H1: hypothesis H1 of reduction oeis-a096659.R1
-- Credit: @YevhenDiachenko0
-- Finite check: the smallest C for each n ≤ 20 (own search; n = 20 is x^2 + 39x + 421, a shift of
-- Euler's x^2 + x + 41). All values are below 1601 and pass a verified trial-division test,
-- checked in one `decide +kernel`.

namespace OMA.F1A096659

/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if p < d * d then true else if p % d = 0 then false else noDiv p f (d + 1)

theorem noDiv_sound (p : ℕ) : ∀ f d, noDiv p f d = true → ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p := by
  intro f
  induction f with
  | zero => intro d h; simp [noDiv] at h
  | succ f ih =>
    intro d h m hdm hmm hdvd
    unfold noDiv at h
    split_ifs at h with h1 h2
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
      · exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d + 1) h m hlt hmm hdvd

/-- Trial-division primality test with fuel `f`. -/
def isPrimeB (f p : ℕ) : Bool := 2 ≤ p && noDiv p f 2

theorem isPrimeB_sound (f p : ℕ) (h : isPrimeB f p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, hnd⟩ := h
  rw [Nat.prime_def_minFac]
  refine ⟨h2, ?_⟩
  by_contra hne
  have hmf : (Nat.minFac p) ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) (fun hp => hne (hp.minFac_eq))
  have h2m : 2 ≤ Nat.minFac p := (Nat.minFac_prime (by omega)).two_le
  exact noDiv_sound p f 2 hnd (Nat.minFac p) h2m (by nlinarith) (Nat.minFac_dvd p)

/-- The constant `C` for `n = i + 1`, `i < 20` (smallest ones, own search). -/
def Cs : List ℕ := [3, 3, 5, 23, 31, 47, 59, 13, 29, 17, 37, 23, 47, 73, 251, 281, 313, 347, 383, 421]

/-- All values `x ^ 2 + (2 n - 1) x + C`, `x ≤ n`, pass the primality test. -/
def chkN (n C : ℕ) : Bool := (List.range (n + 1)).all fun x => isPrimeB 60 (x ^ 2 + (2 * n - 1) * x + C)

theorem all_ok : (List.range 20).all (fun i => chkN (i + 1) (Cs.getD i 0)) = true := by decide +kernel

theorem H1_holds : ∀ n : ℕ, 1 ≤ n → n ≤ 20 → ∃ C : ℕ, ∀ x ≤ n, (x ^ 2 + (2 * n - 1) * x + C).Prime := by
  intro n h1 h2
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  have h := List.all_eq_true.1 all_ok i (List.mem_range.2 (by omega))
  refine ⟨Cs.getD i 0, fun x hx => isPrimeB_sound 60 _ ?_⟩
  exact List.all_eq_true.1 h x (List.mem_range.2 (by omega))

end OMA.F1A096659

theorem OMA.solution : OMA.R_oeis_a096659_R1.H1 := OMA.F1A096659.H1_holds
