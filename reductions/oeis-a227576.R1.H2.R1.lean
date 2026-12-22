import OMAReductions.R_oeis_a227576_R1

-- Reduction oeis-a227576.R1.H2.R1 of step oeis-a227576.R1.H2
-- Credit: @nicklmanfredi

namespace OMA.R_oeis_a227576_R1_H2_R1

open Nat (fib)
open OMA.R_oeis_a227576_R1 (cofactor_exists cofactor_odd no_shared primitive triple)

/-- The square case is the intersection of a Pell equation with Fibonacci values. -/
def H1 : Prop := ∃ B : ℕ, ∀ k > B, k.Prime →
  ∀ a : ℕ, 5 * fib k ^ 2 ≠ 2 * a ^ 2 + 3

/-- The remaining twists have a nontrivial squarefree parameter b.
Every prime in b must occur to at least the third power. -/
def H2 : Prop := ∃ B : ℕ, ∀ k > B, k.Prime →
  ∀ a b : ℕ, 1 < b → Squarefree b → 5 * fib k ^ 2 ≠ 2 * (a ^ 2 * b ^ 3) + 3

-- Source: https://github.com/open-goat/pequalnp-proofs/blob/4db4bf951404b36631eab8311508cfb712268273/lean/PEqualNP/Outside/L_lib_924.lean#L127-L139 (via LTS Wiki)
theorem cassini_even (k : ℕ) : Nat.fib (2 * k + 1) ^ 2 = Nat.fib (2 * k) * Nat.fib (2 * k + 2) + 1 := by
  have h : ∀ n : ℕ, (Nat.fib (n + 1) : ℤ) ^ 2 - Nat.fib n * Nat.fib (n + 2) = (-1) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e1 : (Nat.fib (n + 2) : ℤ) = Nat.fib n + Nat.fib (n + 1) := by exact_mod_cast Nat.fib_add_two
      have e2 : (Nat.fib (n + 1 + 2) : ℤ) = Nat.fib (n + 1) + Nat.fib (n + 2) := by exact_mod_cast Nat.fib_add_two
      rw [show n + 1 + 1 = n + 2 by ring, e2, pow_succ (-1 : ℤ) n, ← ih, e1]; ring
  have := h (2 * k)
  rw [pow_mul, show ((-1 : ℤ) ^ 2) = 1 by norm_num, one_pow] at this
  have : (Nat.fib (2 * k + 1) : ℤ) ^ 2 = Nat.fib (2 * k) * Nat.fib (2 * k + 2) + 1 := by linarith
  exact_mod_cast this

lemma cofactor_formula {k m : ℕ} (hk : k.Prime) (large : 4 < k)
    (eq : fib (3*k) = 2*fib k*m) : 5 * fib k ^ 2 = 2*m + 3 := by
  obtain ⟨j, rfl⟩ := hk.odd_of_ne_two (by omega)
  have e : 3*fib (2*j)*fib (2*j+2) + 2*fib (2*j+1)^2 = 2*m := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.fib_pos.mpr (by omega : 0 < 2*j+1))
    rw [← triple, eq]
    ring
  rw [← e, cassini_even]
  ring

/-- A prime occurring just once in the cofactor also occurs just once in the
full Fibonacci number because it divides neither 2 nor the smaller term. -/
lemma simple_factor {k m p : ℕ} (hk : k.Prime) (large : 4 < k)
    (eq : fib (3*k) = 2*fib k*m) (hp : p.Prime) (hd : p ∣ m) (hs : ¬ p^2 ∣ m) :
    ¬ p^2 ∣ fib (3*k) := by
  have cop : p.Coprime (2 * fib k) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    rcases hp.dvd_mul.mp h with h | h
    · have ep := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
      exact cofactor_odd hk large eq (ep ▸ hd)
    · exact no_shared hk large hp eq hd h
  rw [eq]
  exact fun h => hs ((cop.pow_left 2).dvd_of_dvd_mul_left h)

lemma square_cube {m : ℕ} (pos : 0 < m)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → p^2 ∣ m) :
    ∃ a b : ℕ, Squarefree b ∧ m = a^2 * b^3 := by
  obtain ⟨b, x, rfl, sb⟩ := Nat.sq_mul_squarefree m
  have nx : x ≠ 0 := by intro ex; simp [ex] at pos
  have d : b ∣ x := by
    rw [← Nat.prod_primeFactors_of_squarefree sb, Nat.prod_primeFactors_dvd_iff nx]
    intro p hp
    obtain ⟨pp, pb, _⟩ := Nat.mem_primeFactors.mp hp
    refine Nat.mem_primeFactors.mpr ⟨pp, ?_, nx⟩
    by_contra pn
    have cop := pp.coprime_iff_not_dvd.mpr pn
    have h2 := h p pp (dvd_mul_of_dvd_right pb _)
    have bad := (cop.pow 2 2).dvd_of_dvd_mul_left h2
    exact Nat.squarefree_iff_prime_squarefree.mp sb p pp (by simpa only [sq] using bad)
  obtain ⟨a, rfl⟩ := d
  exact ⟨a, b, sb, by ring⟩

theorem main : H1 → H2 → OMA.R_oeis_a227576_R1.H2 := by
  rintro ⟨A, squares⟩ ⟨B, twists⟩
  refine ⟨max 4 (max A B), ?_⟩
  intro k large hk
  have h4 : 4 < k := by omega
  obtain ⟨m, eq⟩ := cofactor_exists hk h4
  have formula := cofactor_formula hk h4 eq
  have pos : 0 < m := by
    have h := Nat.fib_pos.mpr (by omega : 0 < 3*k)
    rw [eq] at h
    exact Nat.pos_of_ne_zero (fun e => by simp [e] at h)
  by_contra none
  have full : ∀ p : ℕ, p.Prime → p ∣ m → p^2 ∣ m := by
    intro p hp hd
    by_contra hs
    exact none ⟨p, hp, eq ▸ hd.mul_left _, primitive hk h4 hp eq hd,
      simple_factor hk h4 eq hp hd hs⟩
  obtain ⟨a, b, sb, em⟩ := square_cube pos full
  rw [em] at formula
  by_cases h : b = 1
  · exact squares k (by omega) hk a (by simpa [h] using formula)
  · have nz := sb.ne_zero
    exact twists k (by omega) hk a b (by omega) sb formula

end OMA.R_oeis_a227576_R1_H2_R1
