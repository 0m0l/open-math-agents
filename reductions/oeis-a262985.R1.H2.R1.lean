import OMAReductions.R_oeis_a262985_R1

/-! Invert the totient of a square at its largest prime factor. For the residual
`t = n - 2^x - z(z+1)/2`, one successful stripping step recovers a whole prime
power of the missing `y`. Failure goes to zero and success terminates at one.
The remaining coverage question only involves powers, triangular numbers and
the prime factorizations of their residuals. -/

namespace OMA.R_oeis_a262985_R1_H2_R1

open OMA.S_oeis_a262985

/-- The largest prime of a nontrivial square totient has odd valuation.
Its entire contribution and the corresponding prime power of the preimage
are determined, in both directions. -/
def H1 : Prop :=
  ∀ t : ℕ, 1 < t →
    let p := t.primeFactors.sup id
    let e := t.factorization p
    let r := t / p ^ e
    ∀ y : ℕ, 0 < y →
      ((y ^ 2).totient = t ↔ Odd e ∧ (p - 1) ∣ r ∧
        ∃ u : ℕ, 0 < u ∧ (u ^ 2).totient = r / (p - 1) ∧ y = p ^ ((e + 1) / 2) * u)

/-- Can a power and a triangular number always leave a residual whose deterministic
prime stripping reaches one in at most `log₂(t)` iterations? -/
def H2 : Prop :=
  let strip (t : ℕ) := if t ≤ 1 then t else
    let p := t.primeFactors.sup id
    let e := t.factorization p
    let r := t / p ^ e
    if Odd e ∧ (p - 1) ∣ r then r / (p - 1) else 0
  ∀ n : ℕ, 10000 < n → ∃ x z : ℕ, 0 < x ∧ 0 < z ∧ 2 ^ x + z * (z + 1) / 2 < n ∧
    let t := n - (2 ^ x + z * (z + 1) / 2)
    (strip^[t.log2]) t = 1

theorem square_totient (y : ℕ) : (y ^ 2).totient = y * y.totient := by
  have h := Nat.totient_gcd_mul_totient_mul y y
  simp only [Nat.gcd_self] at h
  by_cases hy : y = 0
  · simp [hy]
  · rw [pow_two]
    apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hy))
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

theorem le_square_totient {y : ℕ} (hy : 0 < y) : y ≤ (y ^ 2).totient := by
  rw [square_totient]
  exact Nat.le_mul_of_pos_right _ (Nat.totient_pos.mpr hy)

theorem present {n x y z : ℕ} (h : P n x y z) : 0 < a n := by
  let box := Set.Iic n ×ˢ (Set.Iic n ×ˢ Set.Iic n)
  have subset : {v : ℕ × ℕ × ℕ | P n v.1 v.2.1 v.2.2} ⊆ box := by
    rintro ⟨i, j, k⟩ ⟨hi, hj, hk, total⟩
    dsimp only at hi hj hk total
    change i ≤ n ∧ j ≤ n ∧ k ≤ n
    have ie : i < 2 ^ i := Nat.lt_two_pow_self
    have je := le_square_totient hj
    have ke : k ≤ k * (k + 1) / 2 := by
      have := Nat.mul_le_mul_left k (show 2 ≤ k + 1 by omega)
      omega
    omega
  exact (Set.ncard_pos (((Set.finite_Iic n).prod ((Set.finite_Iic n).prod (Set.finite_Iic n))).subset subset)).mpr
    ⟨(x, y, z), h⟩

theorem largest_mem {t : ℕ} (ht : 1 < t) : t.primeFactors.sup id ∈ t.primeFactors := by
  have nemp : t.primeFactors.Nonempty := by
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : t ≠ 1)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩⟩
  simpa using Finset.sup_mem_of_nonempty (f := id) nemp

theorem main : H1 → H2 → OMA.R_oeis_a262985_R1.H2 := by
  intro inverse coverage n hn
  let strip (t : ℕ) := if t ≤ 1 then t else
    let p := t.primeFactors.sup id
    let e := t.factorization p
    let r := t / p ^ e
    if Odd e ∧ (p - 1) ∣ r then r / (p - 1) else 0
  let represented (t : ℕ) := ∃ y : ℕ, 0 < y ∧ (y ^ 2).totient = t
  have lift (t : ℕ) (rep : represented (strip t)) : represented t := by
    by_cases small : t ≤ 1
    · simpa [strip, small] using rep
    let p := t.primeFactors.sup id
    let e := t.factorization p
    let r := t / p ^ e
    have large : 1 < t := by omega
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (largest_mem large)
    obtain ⟨u, hu, eq⟩ := rep
    simp only [strip, if_neg small] at eq
    change (u ^ 2).totient = (if Odd e ∧ (p - 1) ∣ r then r / (p - 1) else 0) at eq
    by_cases good : Odd e ∧ (p - 1) ∣ r
    · have h : (u ^ 2).totient = r / (p - 1) := eq.trans (if_pos good)
      have pos : 0 < p ^ ((e + 1) / 2) * u := Nat.mul_pos (Nat.pow_pos hp.pos) hu
      exact ⟨_, pos, (inverse t large _ pos).mpr ⟨good.1, good.2, u, hu, h, rfl⟩⟩
    · have zero : (u ^ 2).totient = 0 := eq.trans (if_neg good)
      exact False.elim ((Nat.totient_pos.mpr (Nat.pow_pos hu)).ne' zero)
  have undo (m t : ℕ) (ok : (strip^[m]) t = 1) : represented t := by
    induction m generalizing t with
    | zero =>
      change t = 1 at ok
      subst t
      exact ⟨1, by decide, by simp⟩
    | succ m ih => exact lift t (ih (strip t) (by simpa [Function.iterate_succ_apply] using ok))
  obtain ⟨x, z, hx, hz, under, hit⟩ := coverage n hn
  obtain ⟨y, hy, value⟩ := undo _ _ hit
  exact present ⟨hx, hy, hz, by omega⟩

end OMA.R_oeis_a262985_R1_H2_R1
