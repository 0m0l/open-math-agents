import OMAReductions.R_Erdos687_erdos_687_parts_iii_R5_H2_R1
import Mathlib

/-!
# Quadratic covering bound from Jacobsthal's quadratic bound and prime density zero

The step `R5.H2.R1.H1` asks that, for all large `x`, no covering of `[1, y]` by one residue
class modulo each prime `p ≤ x` has `y > x ^ 2`.

We prove unconditionally (`shift_of_covering`), by the Chinese remainder theorem, that any such
covering of `[1, y]` produces a shift `b` for which every integer of `[b + 1, b + y]` has a prime
factor `p ≤ x`, i.e. a gap of length `y` among integers coprime to the primorial of `x`.

The step then follows from two classical inputs:
- `H1`: Jacobsthal's quadratic bound `h(k) ≪ k ^ 2` (Erdős Problem 970), in prime-set form;
- `H2`: the primes have density zero, `π(x) = o(x)`.

Indeed `C * (π(x) + 1) ^ 2 ≤ x ^ 2` for large `x` by `H2`, so `H1` applied to the primes up to `x`
finds an integer coprime to all of them inside any window of length `x ^ 2`, contradicting the
gap produced by a covering with `y > x ^ 2`.
-/

namespace OMA.R_Erdos687_erdos_687_parts_iii_R5_H2_R1_H1_R1

/-- `H1` (Jacobsthal's quadratic bound, Erdős Problem 970, in prime-set form): there is a constant
`C` such that for every finite set `S` of primes and every shift `b`, the window
`[b + 1, b + C * (|S| + 1) ^ 2]` contains an integer divisible by no prime of `S`.
Taking `n = ∏ p ∈ S, p`, this is `h(k) ≪ k ^ 2` for Jacobsthal's function `h`. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∀ b : ℕ,
    ∃ i ∈ Finset.Icc 1 (C * (S.card + 1) ^ 2), ∀ p ∈ S, ¬ p ∣ b + i

/-- `H2` (primes have density zero): for every `c`, eventually `c * π(x) ≤ x`. -/
def H2 : Prop :=
  ∀ c : ℕ, ∃ X : ℕ, ∀ x : ℕ, X ≤ x → c * ((Finset.range (x + 1)).filter Nat.Prime).card ≤ x

/-- Chinese remaindering: a covering of `[1, y]` by one residue class `a p (mod p)` per prime
`p ≤ x` yields a shift `b` such that every `b + m`, `m ∈ [1, y]`, has a prime factor `p ≤ x`. -/
theorem shift_of_covering {x y : ℕ} {a : ℕ → ℕ}
    (ha : ∀ m ∈ Finset.Icc 1 y, ∃ p ≤ x, p.Prime ∧ m % p = a p % p) :
    ∃ b : ℕ, ∀ m ∈ Finset.Icc 1 y,
      ∃ p ∈ (Finset.range (x + 1)).filter Nat.Prime, p ∣ b + m := by
  let t := (Finset.range (x + 1)).filter Nat.Prime
  have hs : ∀ p ∈ t, (fun p : ℕ ↦ p) p ≠ 0 := fun p hp ↦ (Finset.mem_filter.1 hp).2.ne_zero
  have pp : Set.Pairwise (t : Set ℕ) (Function.onFun Nat.Coprime fun p : ℕ ↦ p) :=
    fun p hp q hq hpq ↦
      (Nat.coprime_primes (Finset.mem_filter.1 hp).2 (Finset.mem_filter.1 hq).2).2 hpq
  let k := Nat.chineseRemainderOfFinset (fun p ↦ p - a p % p) (fun p ↦ p) t hs pp
  refine ⟨k, fun m hm ↦ ?_⟩
  obtain ⟨p, hpx, hp, hpm⟩ := ha m hm
  have hpt : p ∈ t := Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hpx), hp⟩
  refine ⟨p, hpt, ?_⟩
  have hk : (k : ℕ) ≡ p - a p % p [MOD p] := k.2 p hpt
  have hlt : a p % p < p := Nat.mod_lt _ hp.pos
  have h1 : (k : ℕ) + m ≡ (p - a p % p) + m % p [MOD p] :=
    Nat.ModEq.add hk (Nat.mod_modEq m p).symm
  rw [hpm, Nat.sub_add_cancel hlt.le] at h1
  exact (Nat.modEq_zero_iff_dvd.1 (h1.trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl)))

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_parts_iii_R5_H2_R1.H1 := by
  rintro ⟨C, hC⟩ hpi
  obtain ⟨X, hX⟩ := hpi (2 * (C + 1))
  refine ⟨X + 2 * (C + 1), fun x _ hXx y _ hcov ↦ ?_⟩
  obtain ⟨a, -, ha, -⟩ := hcov
  refine Nat.le_of_not_lt fun hy ↦ ?_
  let S := (Finset.range (x + 1)).filter Nat.Prime
  have hk : 2 * (C + 1) * S.card ≤ x := hX x (by omega)
  have hbound : C * (S.card + 1) ^ 2 ≤ x ^ 2 := by
    have h1 : (C + 1) * (S.card + 1) ≤ x := by nlinarith
    have h2 : C ≤ (C + 1) ^ 2 := by nlinarith
    calc C * (S.card + 1) ^ 2 ≤ (C + 1) ^ 2 * (S.card + 1) ^ 2 :=
          Nat.mul_le_mul_right _ h2
      _ = ((C + 1) * (S.card + 1)) ^ 2 := by ring
      _ ≤ x ^ 2 := Nat.pow_le_pow_left h1 2
  obtain ⟨b, hb⟩ := shift_of_covering ha
  obtain ⟨i, hi, hcop⟩ := hC S (fun p hp ↦ (Finset.mem_filter.1 hp).2) b
  have hi' := Finset.mem_Icc.1 hi
  obtain ⟨p, hpS, hpd⟩ := hb i (Finset.mem_Icc.2 ⟨hi'.1, by omega⟩)
  exact hcop p hpS hpd

end OMA.R_Erdos687_erdos_687_parts_iii_R5_H2_R1_H1_R1
