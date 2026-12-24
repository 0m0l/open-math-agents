import OMAStatements.S_oeis_a290012

-- Reduction oeis-a290012.R1 of A290012: a(n) is the smallest prime number p satisfying p^2 >= Sum_{1 <= k <= n} prime(k)^2.
-- Credit: @EN1AK
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a290012_R1

open OMA.S_oeis_a290012

/-- The structural properties supplied by the defining infimum: every term is
prime and the sequence is nondecreasing. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → (a n).Prime ∧ a n ≤ a (n + 1)

/-- The analytic heart of the conjecture, for one consecutive twin jump. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → a (n + 1) = a n + 2 → a n = 5

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a290012.main := by
  intro hstruct hadj m n hm hn htwin
  let b : ℕ → ℕ := fun k => a (k + 1)
  have hbprime (k : ℕ) : (b k).Prime := (hstruct (k + 1) (by omega)).1
  have hbstep (k : ℕ) : b k ≤ b (k + 1) := by
    simpa only [b, Nat.add_assoc] using (hstruct (k + 1) (by omega)).2
  have hbmono : Monotone b := monotone_nat_of_le_succ hbstep
  have hconsecutive (k : ℕ) : b (k + 1) = b k + 2 → b k = 5 := by
    intro hk
    apply hadj (k + 1) (by omega)
    simpa only [b, Nat.add_assoc] using hk
  have no_middle {p : ℕ} (hp : p.Prime) (hp2 : (p + 2).Prime)
      (hp1 : (p + 1).Prime) : False := by
    have hpne : p ≠ 2 := by
      intro h
      rw [h] at hp2
      norm_num at hp2
    have hptwo := hp.two_le
    have hp1ne : p + 1 ≠ 2 := by omega
    rcases hp.odd_of_ne_two hpne with ⟨u, hu⟩
    rcases hp1.odd_of_ne_two hp1ne with ⟨v, hv⟩
    omega
  have adjacent_of (m n : ℕ) (hmn : m ≤ n) (htwin : b n = b m + 2) :
      ∃ k : ℕ, b k = b m ∧ b (k + 1) = b k + 2 := by
    induction n, hmn using Nat.le_induction with
    | base => simp at htwin
    | succ n hmn ih =>
      have hlo : b m ≤ b n := hbmono hmn
      have hhi : b n ≤ b (n + 1) := hbstep n
      have hcases : b n = b m ∨ b n = b m + 1 ∨ b n = b m + 2 := by omega
      rcases hcases with h | h | h
      · exact ⟨n, h, by omega⟩
      · exact (no_middle (hbprime m) (htwin ▸ hbprime (n + 1)) (h ▸ hbprime n)).elim
      · exact ih h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
  have htwin' : b n = b m + 2 := by
    simpa only [b, Nat.add_comm] using htwin
  have hmn : m ≤ n := by
    by_contra h
    have hnm : n ≤ m := by omega
    have := hbmono hnm
    omega
  obtain ⟨k, hk, hkjump⟩ := adjacent_of m n hmn htwin'
  have hk5 := hconsecutive k hkjump
  rw [hk] at hk5
  simpa only [b, Nat.add_comm] using hk5

end OMA.R_oeis_a290012_R1
