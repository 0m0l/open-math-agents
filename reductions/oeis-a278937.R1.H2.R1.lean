import OMAReductions.R_oeis_a278937_R1

/-!
# A decimal suffix sieve for Chai Wah Wu's conjecture (OEIS A278937)

The original statement is by @bear20252026 and the preceding reduction
separates the two directions of Wu's conjecture. This reduction of its
converse is by @accorneroluca, with Codex.

Remove trailing zeros from the root, which removes triples of zeros from
its cube. Exactly 48 three-digit root suffixes survive the bound on the
last three cube digits, 16 each with units digit 1, 7, or 8. The remaining
hypotheses ask for a different conclusion in each family. Their digit
upper bound needs to be checked only above the three-digit suffix.
-/

namespace OMA.R_oeis_a278937_R1_H2_R1

private theorem peel {n : ℕ} (h : ∀ d ∈ Nat.digits 10 n, d ≤ 3) :
    n % 10 ≤ 3 ∧ ∀ d ∈ Nat.digits 10 (n / 10), d ≤ 3 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.digits_eq_cons_digits_div (by decide) hn.ne'] at h
    exact ⟨h _ (by simp), fun d hd => h _ (List.mem_cons_of_mem _ hd)⟩

set_option maxRecDepth 20000 in
theorem suffix_table : ∀ r : Fin 1000,
    (r.val % 10 ≠ 0 ∧ r.val^3 % 1000 % 10 ≤ 3 ∧ r.val^3 % 1000 / 10 % 10 ≤ 3 ∧
      r.val^3 % 1000 / 100 ≤ 3) ↔
    r.val ∈ [1, 11, 101, 141, 171, 311, 401, 441, 471, 611, 701, 741, 771, 841, 871, 911] ∨ r.val ∈ [177, 187, 217, 247, 317, 477, 487, 547, 577, 587, 617, 647, 877, 887, 917, 947] ∨ r.val ∈ [58, 118, 158, 218, 308, 368, 408, 468, 558, 618, 658, 718, 808, 868, 908, 968] := by
  decide +kernel

/-- Kernel-checked classification of primitive three-digit root suffixes. -/
theorem root_suffix {k : ℕ} (hk : k % 10 ≠ 0) (good : ∀ d ∈ Nat.digits 10 (k^3), d ≤ 3) :
    k % 1000 ∈ [1, 11, 101, 141, 171, 311, 401, 441, 471, 611, 701, 741, 771, 841, 871, 911] ∨ k % 1000 ∈ [177, 187, 217, 247, 317, 477, 487, 547, 577, 587, 617, 647, 877, 887, 917, 947] ∨ k % 1000 ∈ [58, 118, 158, 218, 308, 368, 408, 468, 558, 618, 658, 718, 808, 868, 908, 968] := by
  obtain ⟨a, g₁⟩ := peel good
  obtain ⟨b, g₂⟩ := peel g₁
  obtain ⟨c, _⟩ := peel g₂
  let r : Fin 1000 := ⟨k % 1000, Nat.mod_lt _ (by decide)⟩
  have e : r.val^3 % 1000 = k^3 % 1000 := (Nat.pow_mod ..).symm
  apply (suffix_table r).mp
  refine ⟨?_, ?_, ?_, ?_⟩
  · change k % (10*100) % 10 ≠ 0
    rwa [Nat.mod_mul_right_mod]
  · rw [e]
    change k^3 % (10*100) % 10 ≤ 3
    rwa [Nat.mod_mul_right_mod]
  · rw [e]
    change k^3 % (10*100) / 10 % 10 ≤ 3
    rw [Nat.mod_mul_right_div_self]
    change k^3 / 10 % (10*10) % 10 ≤ 3
    rwa [Nat.mod_mul_right_mod]
  · rw [e]
    change k^3 % (100*10) / 100 ≤ 3
    rw [Nat.mod_mul_right_div_self]
    simpa [Nat.div_div_eq_div_mul] using c

/-- A primitive solution in the units-digit 1 family is one plus a positive power of ten. -/
def H1 : Prop := ∀ k : ℕ, k % 1000 ∈ [1, 11, 101, 141, 171, 311, 401, 441, 471, 611, 701, 741, 771, 841, 871, 911] →
    (∀ d ∈ Nat.digits 10 (k^3 / 1000), d ≤ 3) → 3 ∈ Nat.digits 10 (k^3) →
    ∃ b : ℕ, 0 < b ∧ k = 1 + 10^b

/-- The units-digit 7 family contains only the exceptional root listed in A278937. -/
def H2 : Prop := ∀ k : ℕ, k % 1000 ∈ [177, 187, 217, 247, 317, 477, 487, 547, 577, 587, 617, 647, 877, 887, 917, 947] →
    (∀ d ∈ Nat.digits 10 (k^3 / 1000), d ≤ 3) → k = 684917

/-- No units-digit 8 suffix can extend to a cube with largest digit 3. -/
def H3 : Prop := ∀ k : ℕ, k % 1000 ∈ [58, 118, 158, 218, 308, 368, 408, 468, 558, 618, 658, 718, 808, 868, 908, 968] →
    (∀ d ∈ Nat.digits 10 (k^3 / 1000), d ≤ 3) → 3 ∉ Nat.digits 10 (k^3)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a278937_R1.H2 := by
  intro h₁ h₂ h₃ k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rintro ⟨good, d, hd, rfl⟩
    have pos : 0 < k := by
      by_contra! h
      have : k = 0 := by omega
      simp [this] at hd
    by_cases zero : k % 10 = 0
    · let t := k / 10
      have e : k = 10*t := by dsimp [t]; omega
      have ht : 0 < t := by omega
      have digs : Nat.digits 10 (k^3) = 0 :: 0 :: 0 :: Nat.digits 10 (t^3) := by
        rw [e, mul_pow, Nat.digits_base_pow_mul (by decide : 1 < 10) (by positivity)]
        rfl
      rw [digs] at good hd
      have present : 3 ∈ Nat.digits 10 (t^3) := by simpa using hd
      obtain ⟨a,b,hab,he⟩ | ⟨j,hj⟩ := ih t (by omega)
        ⟨fun d dh => good d (by simp [dh]), 3, present, rfl⟩
      · left
        refine ⟨a+1, b+1, by omega, ?_⟩
        rw [e, he, pow_succ, pow_succ]
        ring
      · right
        refine ⟨j+1, ?_⟩
        rw [e, hj, pow_succ]
        ring
    · have upper : ∀ d ∈ Nat.digits 10 (k^3 / 1000), d ≤ 3 := by
        simpa [Nat.div_div_eq_div_mul] using (peel (peel (peel good).2).2).2
      rcases root_suffix zero good with one | seven | eight
      · obtain ⟨b, hb, he⟩ := h₁ k one upper hd
        exact Or.inl ⟨0, b, hb, by simpa using he⟩
      · exact Or.inr ⟨0, by simpa using h₂ k seven upper⟩
      · exact False.elim (h₃ k eight upper hd)

end OMA.R_oeis_a278937_R1_H2_R1
