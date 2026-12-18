import OMAReductions.R_OeisA253187_conjecture_1_R2

/-!
# `OeisA253187.conjecture_1.R2.H1.R2` — local solubility, local-to-global representability, residue refinement

Reduction `R2` of step `OeisA253187.conjecture_1.R2.H1`; the number `R1` of that step is taken on
main by the merged prime/composite split (commit 53fa339990).

Target (step `OeisA253187.conjecture_1.R2.H1`):
`∀ d, Squarefree d → d % 24 = 7 → d ∉ {7,31,103,439,871,1615,1879,1951} →
  ∃ a b c : ℕ, a % 6 = 5 ∧ b % 6 = 1 ∧ 2a² + 2b² + 3c² = d`.

## What this file proves

`main : H1 → H2 → H3 → OMA.R_OeisA253187_conjecture_1_R2.H1` (no `sorry`, no new axiom), where

- `H1` is **modulo-`p` solubility away from `2` and `3`**: for squarefree `d ≡ 7 (mod 24)` outside
  the exceptional set and every prime `p ∤ 6` — the primes `p ∣ d` included — the congruence
  `2a² + 2b² + 3c² ≡ d (mod p)` has a solution over `ℤ`. The primes `p ∣ 6` are not part of `H1`;
  they are settled in this file by `solvable_mod_24`, where the single witness `(5,1,1)` works
  modulo `8` and modulo `3` because `d ≡ 7 (mod 24)`.
- `H2` is the **local-to-global (spinor-genus / class-number) input**: modulo-`p` solubility at the
  primes `p ∤ 6` of such a `d` forces a plain integral representation `2a² + 2b² + 3c² = d`, with
  no residue restriction on `a`, `b`; the eight exceptional values are excluded in its hypothesis.
  It is the classical statement that `{7,31,103,439,871,1615,1879,1951}` are exactly the spinor
  exceptions of the genus of `2x² + 2y² + 3z²` (Duke–Schulze-Pillot, *Representation of integers
  by positive definite forms of three variables*, for the local-to-global implication). It is not
  derived here, and nothing in this file claims it.
- `H3` is the **residue refinement**: if `d` has a representation with `a ≡ b (mod 6)`, then it has
  one with `a % 6 = 5 ∧ b % 6 = 1`. This is not a triviality: `d = 31` is excluded from the target
  and its only representation `31 = 2·1² + 2·1² + 3·3²` has `a % 6 = b % 6 = 1`.

Why the other residue patterns are automatic: `rep_shape_mod_six` (kernel-proved below) shows that
any representation of a number `≡ 7 (mod 24)` by `2a² + 2b² + 3c²` has `a`, `b`, `c` odd and
`3 ∤ a`, `3 ∤ b`, hence `a % 6, b % 6 ∈ {1,5}`; when `a % 6 ≠ b % 6` the two symmetric coordinates
can be swapped (`2a² + 2b²` is symmetric), so only `a % 6 = b % 6` needs `H3`.

Nothing above restates the target: `H2` takes local solubility as a hypothesis and concludes only
plain representability (no residue clause), and `H3` sees only the `a ≡ b (mod 6)` case.
-/

namespace OMA.R_OeisA253187_conjecture_1_R2_H1_R2


/-- **H3 (residue refinement).** If `d` has a representation whose first two coordinates are
congruent modulo `6`, then it has one with `a % 6 = 5` and `b % 6 = 1`. -/
def H3 : Prop :=
  ∀ d : ℕ, Squarefree d → d % 24 = 7 → d ∉ ({7, 31, 103, 439, 871, 1615, 1879, 1951} : Finset ℕ) →
    (∃ a b c : ℕ, a % 6 = b % 6 ∧ 2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 = d) →
    ∃ a b c : ℕ, a % 6 = 5 ∧ b % 6 = 1 ∧ 2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 = d
/-- Finite kernel check mod 8: a representation of a number `≡ 7 (mod 24)` has all three
variables odd. -/
lemma odd_of_mod_eight :
    ∀ r s t : Fin 8, (2 * (r : ℕ) ^ 2 + 2 * (s : ℕ) ^ 2 + 3 * (t : ℕ) ^ 2) % 8 = 7 →
      (r : ℕ) % 2 = 1 ∧ (s : ℕ) % 2 = 1 ∧ (t : ℕ) % 2 = 1 := by
  decide

/-- Finite kernel check mod 3: `a` and `b` are not divisible by `3`. -/
lemma coprime_three_of_mod_three :
    ∀ r s t : Fin 3, (2 * (r : ℕ) ^ 2 + 2 * (s : ℕ) ^ 2 + 3 * (t : ℕ) ^ 2) % 3 = 1 →
      (r : ℕ) ≠ 0 ∧ (s : ℕ) ≠ 0 := by
  decide

/-- Reduce a representation modulo `24` to the residues of `a`, `b`, `c` modulo `8`. -/
lemma reduce_mod_eight {a b c : ℕ} (h : (2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2) % 24 = 7) :
    (2 * (a % 8) ^ 2 + 2 * (b % 8) ^ 2 + 3 * (c % 8) ^ 2) % 8 = 7 := by
  have hm24 : (2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2) ≡ 7 [MOD 24] := h
  have h8 : (2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2) % 8 = 7 := by
    have hd := Nat.ModEq.of_dvd (by norm_num : 8 ∣ 24) hm24
    rw [Nat.ModEq] at hd
    omega
  have h1 : (a % 8) ^ 2 ≡ a ^ 2 [MOD 8] := (Nat.mod_modEq a 8).pow 2
  have h2 : (b % 8) ^ 2 ≡ b ^ 2 [MOD 8] := (Nat.mod_modEq b 8).pow 2
  have h3 : (c % 8) ^ 2 ≡ c ^ 2 [MOD 8] := (Nat.mod_modEq c 8).pow 2
  have hm : (2 * (a % 8) ^ 2 + 2 * (b % 8) ^ 2 + 3 * (c % 8) ^ 2)
      ≡ (2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2) [MOD 8] := by
    have t1 : 2 * (a % 8) ^ 2 ≡ 2 * a ^ 2 [MOD 8] := (Nat.ModEq.refl (n := 8) 2).mul h1
    have t2 : 2 * (b % 8) ^ 2 ≡ 2 * b ^ 2 [MOD 8] := (Nat.ModEq.refl (n := 8) 2).mul h2
    have t3 : 3 * (c % 8) ^ 2 ≡ 3 * c ^ 2 [MOD 8] := (Nat.ModEq.refl (n := 8) 3).mul h3
    exact (t1.add t2).add t3
  rw [Nat.ModEq] at hm
  omega

/-- Reduce a representation modulo `24` to the residues of `a`, `b`, `c` modulo `3`. -/
lemma reduce_mod_three {a b c : ℕ} (h : (2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2) % 24 = 7) :
    (2 * (a % 3) ^ 2 + 2 * (b % 3) ^ 2 + 3 * (c % 3) ^ 2) % 3 = 1 := by
  have hm24 : (2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2) ≡ 7 [MOD 24] := h
  have h3 : (2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2) % 3 = 1 := by
    have hd := Nat.ModEq.of_dvd (by norm_num : 3 ∣ 24) hm24
    rw [Nat.ModEq] at hd
    omega
  have h1 : (a % 3) ^ 2 ≡ a ^ 2 [MOD 3] := (Nat.mod_modEq a 3).pow 2
  have h2 : (b % 3) ^ 2 ≡ b ^ 2 [MOD 3] := (Nat.mod_modEq b 3).pow 2
  have h3' : (c % 3) ^ 2 ≡ c ^ 2 [MOD 3] := (Nat.mod_modEq c 3).pow 2
  have hm : (2 * (a % 3) ^ 2 + 2 * (b % 3) ^ 2 + 3 * (c % 3) ^ 2)
      ≡ (2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2) [MOD 3] := by
    have t1 : 2 * (a % 3) ^ 2 ≡ 2 * a ^ 2 [MOD 3] := (Nat.ModEq.refl (n := 3) 2).mul h1
    have t2 : 2 * (b % 3) ^ 2 ≡ 2 * b ^ 2 [MOD 3] := (Nat.ModEq.refl (n := 3) 2).mul h2
    have t3 : 3 * (c % 3) ^ 2 ≡ 3 * c ^ 2 [MOD 3] := (Nat.ModEq.refl (n := 3) 3).mul h3'
    exact (t1.add t2).add t3
  rw [Nat.ModEq] at hm
  omega

/-- The residue necessity: a representation of a number `≡ 7 (mod 24)` by `2a² + 2b² + 3c²`
has `a`, `b`, `c` odd and `3 ∤ a`, `3 ∤ b`. -/
theorem rep_shape {a b c : ℕ} (h : (2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2) % 24 = 7) :
    Odd a ∧ Odd b ∧ Odd c ∧ ¬ 3 ∣ a ∧ ¬ 3 ∣ b := by
  have h8 := reduce_mod_eight h
  have h3 := reduce_mod_three h
  clear h
  obtain ⟨ha2, hb2, hc2⟩ := odd_of_mod_eight ⟨a % 8, Nat.mod_lt a (by norm_num)⟩
    ⟨b % 8, Nat.mod_lt b (by norm_num)⟩ ⟨c % 8, Nat.mod_lt c (by norm_num)⟩ h8
  obtain ⟨ha3, hb3⟩ := coprime_three_of_mod_three ⟨a % 3, Nat.mod_lt a (by norm_num)⟩
    ⟨b % 3, Nat.mod_lt b (by norm_num)⟩ ⟨c % 3, Nat.mod_lt c (by norm_num)⟩ h3
  have ea : (a % 8) % 2 = a % 2 := by omega
  have eb : (b % 8) % 2 = b % 2 := by omega
  have ec : (c % 8) % 2 = c % 2 := by omega
  refine ⟨Nat.odd_iff.mpr ?_, Nat.odd_iff.mpr ?_, Nat.odd_iff.mpr ?_, ?_, ?_⟩
  · rw [← ea]; exact ha2
  · rw [← eb]; exact hb2
  · rw [← ec]; exact hc2
  · intro hdvd
    exact ha3 (Nat.mod_eq_zero_of_dvd hdvd)
  · intro hdvd
    exact hb3 (Nat.mod_eq_zero_of_dvd hdvd)

/-- Consequently the congruence clauses of `R2.H1` are automatic: any representation of a
number `≡ 7 (mod 24)` by `2a² + 2b² + 3c²` already has `a mod 6 ∈ {1,5}` and
`b mod 6 ∈ {1,5}`. -/
theorem rep_shape_mod_six {a b c : ℕ} (h : (2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2) % 24 = 7) :
    (a % 6 = 1 ∨ a % 6 = 5) ∧ (b % 6 = 1 ∨ b % 6 = 5) := by
  obtain ⟨ha, hb, _, h3a, h3b⟩ := rep_shape h
  have ha2 : a % 2 = 1 := Nat.odd_iff.mp ha
  have hb2 : b % 2 = 1 := Nat.odd_iff.mp hb
  have ha3 : a % 3 ≠ 0 := fun hc => h3a (Nat.dvd_of_mod_eq_zero hc)
  have hb3 : b % 3 ≠ 0 := fun hc => h3b (Nat.dvd_of_mod_eq_zero hc)
  constructor <;> omega

/-- The residue classes exist: `(5,1,1)` gives `55 = 2·5² + 2·1² + 3·1² ≡ 7 (mod 24)`, so the
congruence of the step is soluble with the required residue pattern modulo `8` and modulo `3` for
every `d ≡ 7 (mod 24)`. This is the finite (mod `24`) part of `H1`. -/
theorem solvable_mod_24 (d : ℕ) (_hd : d % 24 = 7) :
    ∃ a b c : ℕ, a % 6 = 5 ∧ b % 6 = 1 ∧ (2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2) % 24 = 7 :=
  ⟨5, 1, 1, rfl, rfl, by decide⟩

/-- **H1 (modulo-`p` solubility away from `2` and `3`).** For squarefree `d ≡ 7 (mod 24)` outside
the exceptional set, the congruence `2a² + 2b² + 3c² ≡ d (mod p)` is soluble at every prime
`p ∤ 6` (primes dividing `d` included). Primes `p ∣ 6` are excluded on purpose: `solvable_mod_24`
settles them in this file. -/
def H1 : Prop :=
  ∀ d : ℕ, Squarefree d → d % 24 = 7 → d ∉ ({7, 31, 103, 439, 871, 1615, 1879, 1951} : Finset ℕ) →
    ∀ p : ℕ, Nat.Prime p → ¬ p ∣ 6 →
      ∃ a b c : ℤ, (p : ℤ) ∣ (2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 - (d : ℤ))

/-- **H2 (local-to-global / spinor-genus input).** For squarefree `d ≡ 7 (mod 24)` outside the
exceptional set, modulo-`p` solubility at the primes `p ∤ 6` suffices for a plain integral
representation, with no residue restriction on the coordinates. -/
def H2 : Prop :=
  ∀ d : ℕ, Squarefree d → d % 24 = 7 → d ∉ ({7, 31, 103, 439, 871, 1615, 1879, 1951} : Finset ℕ) →
    (∀ p : ℕ, Nat.Prime p → ¬ p ∣ 6 →
      ∃ a b c : ℤ, (p : ℤ) ∣ (2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 - (d : ℤ))) →
    ∃ a b c : ℕ, 2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 = d

/-- **The reduction.** `H1`, `H2` and `H3` imply step `OeisA253187.conjecture_1.R2.H1`. -/
theorem main : H1 → H2 → H3 → OMA.R_OeisA253187_conjecture_1_R2.H1 := by
  intro hLocal hSpinor hResidue d hSq h24 hExc
  obtain ⟨a, b, c, habc⟩ := hSpinor d hSq h24 hExc (hLocal d hSq h24 hExc)
  have hval : (2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2) % 24 = 7 := by rw [habc]; exact h24
  obtain ⟨ha, hb⟩ := rep_shape_mod_six hval
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact hResidue d hSq h24 hExc ⟨a, b, c, by rw [ha, hb], habc⟩
  · exact ⟨b, a, c, hb, ha, by linarith⟩
  · exact ⟨a, b, c, ha, hb, habc⟩
  · exact hResidue d hSq h24 hExc ⟨a, b, c, by rw [ha, hb], habc⟩


/-- For `p ∣ 6` the local condition of `H1` holds unconditionally: `2·5² + 2·1² + 3·1² = 55` is
congruent to `d ≡ 7 (mod 24)` modulo `8` and modulo `3`. -/
theorem local_six {d : ℕ} (hd : d % 24 = 7) :
    (2 : ℤ) ∣ (2 * (5 : ℤ) ^ 2 + 2 * (1 : ℤ) ^ 2 + 3 * (1 : ℤ) ^ 2 - (d : ℤ)) ∧
    (3 : ℤ) ∣ (2 * (5 : ℤ) ^ 2 + 2 * (1 : ℤ) ^ 2 + 3 * (1 : ℤ) ^ 2 - (d : ℤ)) := by
  have h2 : d % 2 = 1 := by omega
  have h3 : d % 3 = 1 := by omega
  obtain ⟨k, hk⟩ : ∃ k, d = 2 * k + 1 := ⟨d / 2, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, d = 3 * m + 1 := ⟨d / 3, by omega⟩
  constructor
  · refine ⟨27 - (k : ℤ), ?_⟩
    rw [hk]; push_cast; ring
  · refine ⟨18 - (m : ℤ), ?_⟩
    rw [hm]; push_cast; ring

end OMA.R_OeisA253187_conjecture_1_R2_H1_R2
