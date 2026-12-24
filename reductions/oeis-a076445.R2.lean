import OMAStatements.S_oeis_a076445

-- Reduction oeis-a076445.R2 of A076445: The smaller of a pair of powerful numbers (A001694) that differ by 2.
-- Credit: @nixhound
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a076445_R2

open OMA.S_oeis_a076445

/-- The middle term is a square. The product of its neighbors is a square times
a cube with squarefree base congruent to seven modulo eight. -/
def H1 : Prop := ∀ a b t : ℕ, Squarefree b → b % 8 = 7 →
  t ^ 4 ≠ a ^ 2 * b ^ 3 + 1

/-- For nonsquare middle terms the Pell coordinate is itself a square times
a nontrivial squarefree cube. -/
def H2 : Prop := ∀ a b t d : ℕ, Squarefree b → b % 8 = 7 →
  Squarefree d → 1 < d → (t ^ 2 * d ^ 3) ^ 2 ≠ a ^ 2 * b ^ 3 + 1

lemma square_cube_form {m : ℕ} (hm : Powerful m) :
    ∃ a b : ℕ, Squarefree b ∧ m = a ^ 2 * b ^ 3 := by
  obtain ⟨b, s, hb, hs, he, hf⟩ := Nat.sq_mul_squarefree_of_pos hm.1
  have div : b ∣ s := by
    rw [← Nat.prod_primeFactors_of_squarefree hf, Nat.prod_primeFactors_dvd_iff hs.ne']
    intro p hp
    obtain ⟨prime, pb, _⟩ := Nat.mem_primeFactors.mp hp
    apply Nat.mem_primeFactors.mpr
    refine ⟨prime, ?_, hs.ne'⟩
    by_contra pn
    have cp := ((prime.coprime_iff_not_dvd.mpr pn).pow_left 2).pow_right 2
    have pm : p ∣ m := he ▸ dvd_mul_of_dvd_right pb _
    have ps := hm.2 p prime pm
    rw [← he] at ps
    exact (Nat.squarefree_iff_prime_squarefree.mp hf p prime)
      (by simpa [pow_two] using cp.dvd_of_dvd_mul_left ps)
  obtain ⟨a, ha⟩ := div
  exact ⟨a, b, hf, by rw [← he, ha]; ring⟩

lemma powerful_product {u v : ℕ} (hu : Powerful u) (hv : Powerful v) :
    Powerful (u*v) := by
  refine ⟨Nat.mul_pos hu.1 hv.1, ?_⟩
  intro p hp hd
  rcases hp.dvd_mul.mp hd with h | h
  · exact dvd_mul_of_dvd_left (hu.2 p hp h) v
  · exact dvd_mul_of_dvd_right (hv.2 p hp h) u

lemma kernel_residue {a b x : ℕ} (hx : 4 ∣ x)
    (he : x ^ 2 = a ^ 2 * b ^ 3 + 1) : b % 8 = 7 := by
  obtain ⟨k, rfl⟩ := hx
  have h := congrArg (fun z : ℕ => z % 8) he
  have hl : (4*k)^2 % 8 = 0 := by
    rw [show (4*k)^2 = 8*(2*k^2) by ring]
    simp
  change (4*k)^2 % 8 = (a^2*b^3+1)%8 at h
  rw [hl, Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Nat.pow_mod b] at h
  have ha := Nat.mod_lt a (by decide : 0 < 8)
  have hb := Nat.mod_lt b (by decide : 0 < 8)
  interval_cases (a % 8) <;> interval_cases (b % 8) <;> norm_num at *

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a076445.main := by
  rintro h1 h2 ⟨n, hn, hm, hp⟩
  have four : 4 ∣ n + 1 := by
    by_cases h : 2 ∣ n + 1
    · exact hm.2 2 Nat.prime_two h
    · have h0 := hn.2 2 Nat.prime_two (by omega)
      have h2' := hp.2 2 Nat.prime_two (by omega)
      norm_num at h0 h2'
      omega
  obtain ⟨a, b, hb, he⟩ := square_cube_form (powerful_product hn hp)
  have pell : (n+1)^2 = a^2*b^3+1 := by nlinarith
  have res := kernel_residue four pell
  obtain ⟨t, d, hd, ht⟩ := square_cube_form hm
  by_cases h : d = 1
  · subst d
    simp at ht
    apply h1 a b t hb res
    rw [ht] at pell
    nlinarith only [pell]
  · apply h2 a b t d hb res hd (by have := hd.ne_zero; omega)
    rwa [← ht]

end OMA.R_oeis_a076445_R2
