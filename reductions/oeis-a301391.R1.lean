import OMAStatements.S_oeis_a301391

/-!
For positive even y, the two positive factors x − 6y and x + 6y must
be powers of two. Their ratio is a power of four and their difference
is divisible by 24. This determines all possible pairs (x,y).

For y = 0, the remaining norm is (n − 2^k)(n + 2^k). The binary
sum-of-squares theorem tests this norm by the parities of prime
exponents. Only odd inputs failing every such test remain in H3.
-/
namespace OMA.R_oeis_a301391_R1

/-- All solutions of the difference-of-squares condition with positive even y. -/
def H1 : Prop := ∀ x y : ℕ,
  (0 < y ∧ Even y ∧ ∃ k : ℕ, (x : ℤ)^2 - (6 * (y : ℤ))^2 = 4^k) ↔
    ∃ s r : ℕ, 0 < r ∧ x = 2^s * 4 * (4^r + 1) ∧ y = 2^s * 2 * ((4^r - 1) / 3)

/-- A positive difference of squares is a binary norm exactly when the two
factors have matching exponent parities at every prime three modulo four. -/
def H2 : Prop := ∀ n a : ℕ, a < n →
  ((∃ z w : ℕ, n^2 = a^2 + z^2 + w^2) ↔
    ∀ p : ℕ, p.Prime → p % 4 = 3 →
      (n - a).factorization p % 2 = (n + a).factorization p % 2)

/-- After the zero-y branch has been excluded, one of the explicit positive-y
costs must leave a binary norm. The inequality guards natural subtraction. -/
def H3 : Prop := ∀ n : ℕ, Odd n → 1 < n →
  (∀ k : ℕ, 2^k < n → ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧
    (n - 2^k).factorization p % 2 ≠ (n + 2^k).factorization p % 2) →
  ∃ s r : ℕ, 0 < r ∧
    let c := (2^s * 4 * (4^r + 1))^2 + (2^s * 2 * ((4^r - 1) / 3))^2
    c ≤ n^2 ∧ ∀ p ∈ (n^2 - c).primeFactors, p % 4 = 3 → Even (padicValNat p (n^2 - c))

lemma two_pow_sq (k : ℕ) : ((2 : ℤ)^k)^2 = 4^k := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

lemma odd_case (forms : H1) (shifts : H2) (remaining : H3) (n : ℕ) (hn : Odd n) :
    ∃ x y z w : ℕ, n^2 = x^2 + y^2 + z^2 + w^2 ∧ Even y ∧
      ∃ k : ℕ, (x : ℤ)^2 - (6 * (y : ℤ))^2 = 4^k := by
  classical
  by_cases hn' : 1 < n
  · by_cases h : ∃ k : ℕ, 2^k < n ∧ ∀ p : ℕ, p.Prime → p % 4 = 3 →
          (n - 2^k).factorization p % 2 = (n + 2^k).factorization p % 2
    · obtain ⟨k, hk, hp⟩ := h
      obtain ⟨z, w, hzw⟩ := (shifts n (2^k) hk).2 hp
      exact ⟨2^k, 0, z, w, by simpa using hzw, Even.zero, k, by simp [two_pow_sq]⟩
    · push Not at h
      obtain ⟨s, r, hr, hcost, hnorm⟩ := remaining n hn hn' h
      let x : ℕ := 2^s * 4 * (4^r + 1)
      let y : ℕ := 2^s * 2 * ((4^r - 1) / 3)
      obtain ⟨_, hy, hk⟩ := (forms x y).2 ⟨s, r, hr, rfl, rfl⟩
      change x^2 + y^2 ≤ n^2 at hcost
      obtain ⟨z, w, hzw⟩ := Nat.eq_sq_add_sq_iff.mpr hnorm
      change n^2 - (x^2 + y^2) = z^2 + w^2 at hzw
      exact ⟨x, y, z, w, by omega, hy, hk⟩
  · obtain ⟨t, ht⟩ := hn
    have : n = 1 := by omega
    rw [this]
    exact ⟨1, 0, 0, 0, by decide, Even.zero, 0, by decide⟩

/-- The outstanding arithmetic condition is also necessary. In particular,
restricting to the listed costs loses no positive-y representation. -/
theorem residual_necessary (forms : H1) (shifts : H2)
    (represent : type_of% @OMA.S_oeis_a301391.main) : H3 := by
  intro n hn hlarge hbad
  obtain ⟨x, y, z, w, hsum, hy, k, hk⟩ := represent n (by omega)
  rcases Nat.eq_zero_or_pos y with rfl | hypos
  · have hx : (x : ℤ)^2 = ((2 : ℤ)^k)^2 := by simpa [two_pow_sq] using hk
    have hnat : x^2 = (2^k)^2 := by exact_mod_cast hx
    have hx' := Nat.pow_left_injective (by decide : 2 ≠ 0) hnat
    subst x
    have hz : n^2 = (2^k)^2 + z^2 + w^2 := by simpa using hsum
    have hle : 2^k ≤ n := by
      by_contra! h
      have := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
      omega
    have hne : 2^k ≠ n := by
      rintro rfl
      obtain ⟨t, ht⟩ := hn
      cases k with
      | zero => norm_num at hlarge
      | succ k => rw [pow_succ] at ht; omega
    have hlt := lt_of_le_of_ne hle hne
    obtain ⟨p, hp, hmod, hmis⟩ := hbad k hlt
    exact (hmis ((shifts n (2^k) hlt).1 ⟨z, w, hz⟩ p hp hmod)).elim
  · obtain ⟨s, r, hr, hx, hY⟩ := (forms x y).1 ⟨hypos, hy, k, hk⟩
    refine ⟨s, r, hr, ?_⟩
    dsimp only
    rw [← hx, ← hY]
    exact ⟨by omega, Nat.eq_sq_add_sq_iff.mp ⟨z, w, by omega⟩⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a301391.main := by
  intro forms shifts remaining n hn
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  obtain ⟨x, y, z, w, hsum, hy, k, hk⟩ := odd_case forms shifts remaining m hm
  refine ⟨2^e*x, 2^e*y, 2^e*z, 2^e*w, ?_, hy.mul_left _, e+k, ?_⟩
  · rw [mul_pow, hsum]
    ring
  · push_cast
    rw [pow_add, ← two_pow_sq e, ← hk]
    ring

end OMA.R_oeis_a301391_R1
