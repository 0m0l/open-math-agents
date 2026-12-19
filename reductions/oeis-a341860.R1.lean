import OMAStatements.S_oeis_a341860

-- Reduction oeis-a341860.R1 of A341860: a(n) is the least k such that A341857(k) = psi(k^2)/k = n, or 0 if no such k exists.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The statement's `psi` is the Carmichael function. `m` is a universal exponent modulo `n` exactly
when the exponent of `(ZMod n)ˣ` divides `m`, so `psi n = ArithmeticFunction.carmichael n` for
`n ≥ 1`. Hence `a n > 0` as soon as `carmichael (k ^ 2) = n * k` for some `k ≥ 1`. `main` proves
this bridge, and the conjecture splits into a finite range and the tail.

* `H1` (provable): every `n ≤ 196` has such a `k`. The least witnesses are at most `98238`
  (`n = 167`). Mathlib's `carmichael_mul` and prime-power formulas evaluate `carmichael (k ^ 2)`.
* `H2` (open): every `n > 196` has such a `k`. The first hard case is `n = 197`, with no witness
  `k ≤ 3·10^5`. With `k = ∏ p ^ e`, the valuation `v_q (carmichael (k ^ 2))` is the larger of
  `2 e_q - 1` (`2 e_q - 2` for `q = 2`) and `max_{p ∣ k} v_q (p - 1)`. So every prime `p ∣ k`
  needs a nearly squarefree `p - 1`, and some primes `q ∣ n` must come from primes `p ≡ 1 (mod q)`
  of that special shape.
-/

namespace OMA.R_oeis_a341860_R1

open OMA.S_oeis_a341860 ArithmeticFunction

/-- Every `n ≤ 196` is `carmichael (k ^ 2) / k` for some `k ≥ 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 196 → ∃ k : ℕ, 0 < k ∧ carmichael (k ^ 2) = n * k

/-- Every `n > 196` is `carmichael (k ^ 2) / k` for some `k ≥ 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 196 < n → ∃ k : ℕ, 0 < k ∧ carmichael (k ^ 2) = n * k

theorem univ_iff (n m : ℕ) (hn : n ≠ 0) :
    (∀ a : ℕ, Nat.Coprime a n → a ^ m ≡ 1 [MOD n]) ↔ carmichael n ∣ m := by
  have : NeZero n := ⟨hn⟩
  rw [carmichael_eq_exponent hn, Monoid.exponent_dvd_iff_forall_pow_eq_one]
  constructor
  · intro h u
    have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).2 (h _ (ZMod.val_coe_unit_coprime u))
    push_cast at h2
    rw [ZMod.natCast_zmod_val] at h2
    ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact h2
  · intro h a ha
    have h3 := congrArg Units.val (h (ZMod.unitOfCoprime a ha))
    rw [Units.val_pow_eq_pow_val, Units.val_one, ZMod.coe_unitOfCoprime] at h3
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact h3

theorem psi_eq (n : ℕ) (hn : n ≠ 0) : psi n = carmichael n := by
  have : NeZero n := ⟨hn⟩
  have hpos : 0 < carmichael n := by
    rw [carmichael_eq_exponent hn]
    exact Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  have hmem : IsUniversalExponent n (carmichael n) := ⟨hpos, (univ_iff n _ hn).2 dvd_rfl⟩
  unfold psi
  apply le_antisymm (Nat.sInf_le hmem)
  refine le_csInf ⟨_, hmem⟩ (fun m hm' => ?_)
  obtain ⟨hm, hu⟩ := hm'
  exact Nat.le_of_dvd hm ((univ_iff n m hn).1 hu)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a341860.main := by
  intro h1 h2 n hn
  obtain ⟨k, hk, hc⟩ : ∃ k : ℕ, 0 < k ∧ carmichael (k ^ 2) = n * k := by
    by_cases h : n ≤ 196
    · exact h1 n hn h
    · exact h2 n (by omega)
  have hA : A341857 k = n := by
    rw [A341857, psi_eq _ (by positivity), hc, Nat.mul_div_cancel _ hk]
  have hne : {k : ℕ | 0 < k ∧ A341857 k = n}.Nonempty := ⟨k, hk, hA⟩
  exact (Nat.sInf_mem hne).1

end OMA.R_oeis_a341860_R1
