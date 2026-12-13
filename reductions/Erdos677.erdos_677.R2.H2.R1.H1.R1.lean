import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1

-- Reduction Erdos677.erdos_677.R2.H2.R1.H1.R1 of step Erdos677.erdos_677.R2.H2.R1.H1
-- Credit: @T-Julsgaard

/-!
# Erdős 677, length five: the seven product ratios

This file is about blocks of length five only. Blocks of length six are in a separate reduction,
`Erdos677.erdos_677.R2.H2.R1.H2.R1`.

The parent step `H1` of reduction `R2.H2.R1` states `R(n+3) · P(m) ≠ R(m+3) · P(n)` for `m ≥ n + 5`. Here
`P(n) = (n+1)⋯(n+5)` and `R(y) = 2^e · 3^c` is the defect `P(n) / lcm(n+1, …, n+5)` at the centre `y = n + 3`.
The 2-part `2^e` is 2, 8 or 4 as `y` is odd, `≡ 2 (mod 4)` or `≡ 0 (mod 4)`, and the 3-part `3^c` is 1 or 3 as
`3 ∣ y` or not.

`P` is strictly increasing, so a solution needs `R(m+3) > R(n+3)`. The reduced ratio `R(m+3) / R(n+3)` is then one
of seven values:

* `2` and `4`, when both centres have the same 3-part (hypothesis `H1`);
* `3/2`, `6` and `12`, when `3 ∣ n+3` and `3 ∤ m+3` and the 2-parts differ (hypothesis `H2`);
* `3`, when `3 ∣ n+3`, `3 ∤ m+3` and the 2-parts agree (hypothesis `H3`);
* `4/3`, when `n+3` is odd and prime to 3 and `m+3 ≡ 6 (mod 12)` (hypothesis `H4`).

`H1` and `H2` are plain product equations. `H3` and `H4` keep the residue conditions on the centres that the
defects force, since the known proofs of those two ratios use them.

Equivalently, with `X = n + 3`, `Y = m + 3` and `f(z) = z(z²-1)(z²-4)`, each hypothesis excludes the integer points
with `Y ≥ X + 5` on the curves `s f(Y) = r f(X)` for its ratios `r/s`. These are the seven genus-two curves of
Danesh and Bianchetti, §6.4 (doi:10.14445/22315373/IJMTT-V72I9P101).
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H1_R1

/-- Length five, product ratios 2 and 4: the later block's product is not twice or four times the earlier one. -/
def H1 : Prop :=
  ∀ m n : ℕ, n + 5 ≤ m →
    (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) ≠ 2 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5)) ∧
    (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) ≠ 4 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5))

/-- Length five, product ratios 3/2, 6 and 12. -/
def H2 : Prop :=
  ∀ m n : ℕ, n + 5 ≤ m →
    2 * ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5)) ≠ 3 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5)) ∧
    (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) ≠ 6 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5)) ∧
    (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) ≠ 12 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5))

/-- Length five, product ratio 3, for centres with `3 ∣ n+3`, `3 ∤ m+3` and the same 2-part of the defect. -/
def H3 : Prop :=
  ∀ m n : ℕ, n + 5 ≤ m → (n + 3) % 3 = 0 → (m + 3) % 3 ≠ 0 →
    ((n + 3) % 2 = 1 ∧ (m + 3) % 2 = 1 ∨ (n + 3) % 4 = (m + 3) % 4) →
    (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) ≠ 3 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5))

/-- Length five, product ratio 4/3, for centres with `n+3` odd and prime to 3 and `m+3 ≡ 6 (mod 12)`. -/
def H4 : Prop :=
  ∀ m n : ℕ, n + 5 ≤ m → (n + 3) % 2 = 1 → (n + 3) % 3 ≠ 0 → (m + 3) % 4 = 2 → (m + 3) % 3 = 0 →
    3 * ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5)) ≠ 4 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5))

/-- The block product is strictly increasing. -/
lemma prod_lt {m n : ℕ} (h : n + 5 ≤ m) :
    (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) < (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) := by
  have h1 : n + 1 < m + 1 := by omega
  have h2 : n + 2 < m + 2 := by omega
  have h3 : n + 3 < m + 3 := by omega
  have h4 : n + 4 < m + 4 := by omega
  have h5 : n + 5 < m + 5 := by omega
  exact Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h1 h2) h3) h4) h5

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos677_erdos_677_R2_H2_R1.H1 := by
  intro h1 h2 h3 h4 m n hm heq
  have hlt := prod_lt hm
  obtain ⟨a1, a2⟩ := h1 m n hm
  obtain ⟨b1, b2, b3⟩ := h2 m n hm
  have c := h3 m n hm
  have d := h4 m n hm
  generalize (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) = A at *
  generalize (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) = B at *
  split_ifs at heq <;> omega

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H1_R1
